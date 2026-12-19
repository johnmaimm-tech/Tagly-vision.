
/* ============================================================
 TAGLY VISION ASSISTANT v1.6.2 WINDOWS-7 / 4-GB-PC STABLE TEXT ENGINE
 HYBRID COMPUTER VISION + NEURAL DETECTION + OCR + CONNECTED-COMPONENT GLYPH SEGMENTATION

 Engines:
 1. COCO-SSD / TensorFlow.js
 2. Tesseract.js OCR
 3. Foreground extraction
 4. Adaptive grayscale / connected components
 5. Multi-engine fusion and duplicate suppression

 Annotation:
 - Existing boxes excluded.
 - Manually grouped objects excluded after CAP.
 - Sequential drawing only.
 - Manual corrections captured.
 - No auto-label / auto-submit / auto-skip.
 ============================================================ */

(function () {
'use strict';

if (window.TaglyVision) {
  try {
    if (window.TaglyVision.setEnabled) window.TaglyVision.setEnabled(true);
    if (window.TaglyVision.show) window.TaglyVision.show();
    console.log('[Tagly Vision] Existing assistant re-enabled.');
    return;
  } catch(e) {}
}

var VERSION='1.6.3';
var STORE_KEY='taglyVisionStoreV1';
var PANEL_ID='tagly-vision-v1';

var area,sr,cont,overlay,raf,panel,launcher,selector,selectionRect;
var statusEl,countEl,dotEl;
var proposals=[];
var completedBoxes=[];
var knownMarkerKeys={};
var examples=[],groups=[],params={};

var busy=false;
var engineEnabled=true;
var currentTextMode='objects';
var lastOCRMode='objects';
var scanRegion=null;
var selectingRegion=false;
var modelsBusy=false;
var cocoModel=null;
var ocrWorker=null;
var ocrPromise=null;
var ocrError='';
var ocrReady=false;
var cvReady=false;
var cvPromise=null;
var cvError='';
var lastCVStats={used:0,failed:0,segmented:0};
var lastOCRStats={symbols:0,refined:0,unrefined:0};
var taskInstructionSource='';
var taskInstructionText='';
var cocoReady=false;
var currentImageKey='';
var currentTask='objects';
var lastImageSize=null;

var settings={
  useCOCO:true,
  useOCR:true,
  useShapes:true,
  minCOCOScore:0.30,
  minOCRConfidence:40,
  maxCandidates:180,
  duplicateIoU:0.68,
  groupCoverage:0.78
};

var COLORS={
  bg:'#0b0e14',
  surface:'#111621',
  text:'#e8ecf4',
  muted:'#96a0b4',
  cyan:'#4dd6ff',
  green:'#7cff8c',
  red:'#ff5ca8'
};

function el(tag,css,txt) {
  var n=document.createElement(tag);
  if(css)n.style.cssText=css;
  if(txt!=null)n.textContent=txt;
  return n;
}

function clamp(v,a,b) {
  return Math.max(a,Math.min(b,v));
}

function norm(s) {
  return String(s||'').replace(/\s+/g,' ').trim();
}

function status(s,err) {
  if(statusEl)statusEl.textContent=s;
  if(dotEl)dotEl.style.background=err?COLORS.red:COLORS.cyan;
}

function save() {
  try {
    localStorage.setItem(STORE_KEY,JSON.stringify({
      examples:examples.slice(-1200),
      groups:groups.slice(-500),
      params:params
    }));
  } catch(e) {
    status('Storage full. Export your corrections.',true);
  }
}

function load() {
  try {
    var d=JSON.parse(localStorage.getItem(STORE_KEY)||'{}');
    examples=Array.isArray(d.examples)?d.examples:[];
    groups=Array.isArray(d.groups)?d.groups:[];
    params=d.params||{};
  } catch(e) {
    examples=[];
    groups=[];
    params={};
  }
}

function findArea() {
  area=document.querySelector('mjs-marker-area');
  sr=area&&area.shadowRoot;
  cont=sr&&sr.querySelector('.canvas-container');
  return area;
}

function surface() {
  if(!area)return null;

  var img=area.targetImage||(sr&&sr.querySelector('img'));
  var svg=sr&&sr.querySelector('svg');

  var w=(img&&img.naturalWidth)||area.targetWidth||480;
  var h=(img&&img.naturalHeight)||area.targetHeight||330;

  var rectEl=null;

  if(svg) {
    var r=svg.getBoundingClientRect();
    if(r.width>0&&r.height>0)rectEl=svg;
  }

  if(!rectEl&&cont) {
    var r2=cont.getBoundingClientRect();
    if(r2.width>0&&r2.height>0)rectEl=cont;
  }

  if(!rectEl&&img) {
    var r3=img.getBoundingClientRect();
    if(r3.width>0&&r3.height>0)rectEl=img;
  }

  if(!rectEl)return null;

  return {
    img:img,
    svg:svg,
    rectEl:rectEl,
    w:w,
    h:h,
    target:svg||cont||img
  };
}

function geometry() {
  var s=surface();
  if(!s)return null;

  var r=s.rectEl.getBoundingClientRect();
  if(!r.width||!r.height)return null;

  return {
    left:r.left,
    top:r.top,
    width:r.width,
    height:r.height,
    sx:r.width/s.w,
    sy:r.height/s.h,
    w:s.w,
    h:s.h,
    target:s.target
  };
}

function getImageData() {
  var s=surface();
  if(!s||!s.img)return null;

  try {
    var c=document.createElement('canvas');
    c.width=s.w;
    c.height=s.h;

    var ctx=c.getContext('2d',{willReadFrequently:true});
    ctx.drawImage(s.img,0,0,s.w,s.h);

    return {
      canvas:c,
      ctx:ctx,
      data:ctx.getImageData(0,0,s.w,s.h).data,
      w:s.w,
      h:s.h,
      img:s.img
    };
  } catch(e) {
    return null;
  }
}

function getTaskInfo() {
  var raw='';
  var hints=[];
  var source='none';

  // Preferred source: the annotation site's task reader, when available.
  try {
    if(window.TaglyReader && typeof window.TaglyReader.getTask==='function') {
      var t=window.TaglyReader.getTask();
      if(t) {
        var task=(t.task&&typeof t.task==='object')?t.task:t;
        if(Array.isArray(task.typeHints)) hints=task.typeHints;
        if(Array.isArray(t.typeHints)) hints=hints.concat(t.typeHints);
        raw=String(
          task.instruction||task.prompt||task.description||
          task.title||t.instruction||t.prompt||''
        );
        if(!raw&&hints.length)raw=hints.join(' ');
        if(raw||hints.length)source='TaglyReader';
      }
    }
  } catch(e) {}

  // Fallback: read visible task/instruction/prompt elements from the page.
  if(!raw&&!hints.length) {
    var selectors=[
      '[class*="instruction" i]','[id*="instruction" i]',
      '[data-testid*="instruction" i]','[class*="prompt" i]',
      '[id*="prompt" i]','[data-testid*="prompt" i]',
      '[class*="task-description" i]','[class*="task-instruction" i]',
      '[aria-label*="instruction" i]','[aria-label*="task" i]'
    ];
    var found=[];
    try {
      document.querySelectorAll(selectors.join(',')).forEach(function(node) {
        if(!node||!node.getClientRects||!node.getClientRects().length)return;
        var style=window.getComputedStyle?getComputedStyle(node):null;
        if(style&&(style.display==='none'||style.visibility==='hidden'))return;
        var value=norm(node.innerText||node.textContent||node.getAttribute('aria-label')||'');
        if(value.length>=5&&value.length<=1200&&found.indexOf(value)<0)found.push(value);
      });
    } catch(e) {}
    if(found.length) {
      raw=found.sort(function(a,b){return b.length-a.length;})[0];
      source='visible task element';
    }
  }

  // Last fallback: extract instruction-like sentences from visible page text.
  if(!raw) {
    try {
      var body=String(document.body&&document.body.innerText||'');
      var sentences=body.split(/(?<=[.!?])\s+|\n+/);
      var matches=sentences.map(norm).filter(function(line) {
        return line.length>=8&&line.length<=500&&
          /\b(box|bounding|annotat|draw|mark|label|select|identify|find|outline|surround)\w*\b/i.test(line)&&
          /\b(text|letters?|characters?|words?|digits?|numbers?|numeric|numerals?|alphanumeric|objects?|shapes?)\b/i.test(line);
      });
      if(matches.length) {
        raw=matches.join(' ');
        source='visible page instruction';
      }
    } catch(e) {}
  }

  var text=(hints.join(' ')+' '+raw).toLowerCase();
  var asksWords=/\b(words?|whole words?|word[- ]level|each word)\b/.test(text);
  var asksChars=/\b(letters?|characters?|alphabets?|individual characters?|character[- ]level|digits?|numbers?|numeric|numerals?|alphanumeric)\b/.test(text);
  var mentionsText=/\b(text|writing|printed|handwritten|letters?|characters?|words?|digits?|numbers?|numeric|numerals?|alphanumeric)\b/.test(text);
  var mode=asksWords?'words':((asksChars||mentionsText)?'characters':'objects');

  taskInstructionSource=source;
  taskInstructionText=raw.slice(0,500);
  return {key:mode,textMode:mode,instruction:raw,source:source};
}

function getType() {
  return getTaskInfo().key;
}
function getScanInput(data) {
  if(!scanRegion) {
    return {
      canvas:data.canvas,data:data.data,w:data.w,h:data.h,
      offsetX:0,offsetY:0
    };
  }

  var x=Math.max(0,Math.floor(scanRegion.x));
  var y=Math.max(0,Math.floor(scanRegion.y));
  var right=Math.min(data.w,Math.ceil(scanRegion.x+scanRegion.w));
  var bottom=Math.min(data.h,Math.ceil(scanRegion.y+scanRegion.h));
  var w=right-x,h=bottom-y;

  if(w<3||h<3) {
    throw new Error('Selected scan area is too small.');
  }

  var c=document.createElement('canvas');
  c.width=w;c.height=h;
  var ctx=c.getContext('2d',{willReadFrequently:true});
  ctx.drawImage(data.canvas,x,y,w,h,0,0,w,h);

  return {
    canvas:c,
    data:ctx.getImageData(0,0,w,h).data,
    w:w,h:h,
    offsetX:x,offsetY:y
  };
}

function imageSignature(d,w,h) {
  var out='';
  var samples=[];

  for(var by=0;by<8;by++) {
    for(var bx=0;bx<8;bx++) {
      var sum=0,n=0;

      for(var y=Math.floor(by*h/8);
          y<Math.floor((by+1)*h/8);y++) {
        for(var x=Math.floor(bx*w/8);
            x<Math.floor((bx+1)*w/8);x++) {
          var p=(y*w+x)*4;
          sum+=d[p]+d[p+1]+d[p+2];
          n+=3;
        }
      }

      var v=n?sum/n:0;
      samples.push(Math.round(v/8));
      out+=v>382?'1':'0';
    }
  }

  return w+'x'+h+':'+out+':'+samples.join(',');
}

function iou(a,b) {
  if(!a||!b)return 0;

  var x=Math.max(a.x,b.x);
  var y=Math.max(a.y,b.y);

  var w=Math.max(0,Math.min(a.x+a.w,b.x+b.w)-x);
  var h=Math.max(0,Math.min(a.y+a.h,b.y+b.h)-y);

  var inter=w*h;
  var union=a.w*a.h+b.w*b.h-inter;

  return union>0?inter/union:0;
}

function coverage(a,b) {
  if(!a||!b)return 0;

  var x=Math.max(a.x,b.x);
  var y=Math.max(a.y,b.y);

  var w=Math.max(0,Math.min(a.x+a.w,b.x+b.w)-x);
  var h=Math.max(0,Math.min(a.y+a.h,b.y+b.h)-y);

  return a.w*a.h>0?(w*h)/(a.w*a.h):0;
}

function validBox(b) {
  return !!(
    b&&
    Number.isFinite(b.x)&&
    Number.isFinite(b.y)&&
    Number.isFinite(b.w)&&
    Number.isFinite(b.h)&&
    b.w>=2&&b.h>=2
  );
}

function copyBox(b) {
  return {x:b.x,y:b.y,w:b.w,h:b.h};
}

function markerBox(m) {
  if(!m)return null;

  if(typeof m.left==='number') {
    return {
      x:m.left,y:m.top,w:m.width,h:m.height
    };
  }

  if(typeof m.x==='number'&&typeof m.w==='number') {
    return {x:m.x,y:m.y,w:m.w,h:m.h};
  }

  if(m.position&&m.size) {
    return {
      x:m.position.x,
      y:m.position.y,
      w:m.size.width,
      h:m.size.height
    };
  }

  if(m.state)return markerBox(m.state);

  return null;
}

function getMarkers() {
  try {
    var s=area&&area.getState&&area.getState();
    return s&&s.markers||[];
  } catch(e) {
    return [];
  }
}

function markerSnapshot() {
  return getMarkers().map(markerBox).filter(validBox);
}

function markerKey(b) {
  if(!validBox(b))return '';

  return [
    Math.round(b.x*10),
    Math.round(b.y*10),
    Math.round(b.w*10),
    Math.round(b.h*10)
  ].join(':');
}

function rememberMarker(b) {
  var k=markerKey(b);
  if(k)knownMarkerKeys[k]=true;
}

function annotationCovers(a,b) {
  return (
    coverage(b,a)>=settings.groupCoverage||
    iou(a,b)>=0.55
  );
}

function isAlreadyAnnotated(b) {
  return completedBoxes.some(function(a) {
    return annotationCovers(a,b);
  });
}

/* ============================================================
   LIBRARY LOADING
   ============================================================ */

function loadScript(url) {
  return new Promise(function(resolve,reject) {
    var existing=Array.from(document.scripts).find(function(s) {
      return s.src===url;
    });

    if(existing) {
      if(existing.dataset.taglyLoaded==='yes') {
        resolve();
      } else {
        existing.addEventListener('load',function(){resolve();},{once:true});
        existing.addEventListener('error',reject,{once:true});
      }
      return;
    }

    var s=document.createElement('script');
    s.src=url;
    s.async=true;

    s.onload=function() {
      s.dataset.taglyLoaded='yes';
      resolve();
    };

    s.onerror=function() {
      reject(new Error('Could not load '+url));
    };

    document.head.appendChild(s);
  });
}

async function loadCOCO() {
  if(cocoModel)return cocoModel;

  if(modelsBusy) {
    while(modelsBusy&&!cocoModel) {
      await new Promise(function(r){setTimeout(r,250);});
    }
    if(cocoModel)return cocoModel;
  }

  modelsBusy=true;

  try {
    if(!window.tf) {
      await loadScript(
        'https://cdn.jsdelivr.net/npm/@tensorflow/tfjs@4.22.0/dist/tf.min.js'
      );
    }

    if(!window.cocoSsd) {
      await loadScript(
        'https://cdn.jsdelivr.net/npm/@tensorflow-models/coco-ssd@2.2.2/dist/coco-ssd.min.js'
      );
    }

    if(!window.tf||!window.cocoSsd) {
      throw new Error('TensorFlow or COCO-SSD unavailable');
    }

    try {
      await tf.ready();
    } catch(e) {}

    cocoModel=await cocoSsd.load({
      base:'lite_mobilenet_v2'
    });

    cocoReady=true;
    return cocoModel;

  } finally {
    modelsBusy=false;
  }
}

/* ============================================================
   OPENCV.JS ENGINE
   Optional acceleration/refinement engine. OCR remains the character
   identity and line-order anchor; OpenCV measures local ink boundaries.
   ============================================================ */
async function loadOpenCV() {
  if(window.cv && window.cv.Mat) { cvReady=true; return window.cv; }
  if(cvPromise) return cvPromise;
  cvError='';
  cvPromise=new Promise(function(resolve,reject) {
    var settled=false;
    var timer=setTimeout(function(){
      if(!settled){settled=true;cvError='OpenCV initialization timed out';reject(new Error(cvError));}
    },25000);
    function finish(){
      if(settled)return;
      if(window.cv && window.cv.Mat){settled=true;clearTimeout(timer);cvReady=true;resolve(window.cv);}
    }
    try {
      var existing=document.querySelector('script[data-tagly-opencv="1"]');
      if(existing){
        var check=setInterval(function(){if(window.cv&&window.cv.Mat){clearInterval(check);finish();}},250);
        return;
      }
      var script=document.createElement('script');
      script.async=true;script.dataset.taglyOpencv='1';
      script.src='https://docs.opencv.org/4.x/opencv.js';
      script.onload=function(){
        if(window.cv&&window.cv.Mat){finish();return;}
        if(window.cv){var prior=window.cv.onRuntimeInitialized;window.cv.onRuntimeInitialized=function(){try{if(typeof prior==='function')prior();}catch(e){}finish();};}
        var check=setInterval(function(){if(window.cv&&window.cv.Mat){clearInterval(check);finish();}},250);
      };
      script.onerror=function(){if(!settled){settled=true;clearTimeout(timer);cvError='OpenCV.js download failed';reject(new Error(cvError));}};
      document.head.appendChild(script);
    } catch(e){if(!settled){settled=true;clearTimeout(timer);cvError=String(e.message||e);reject(e);}}
  }).finally(function(){cvPromise=null;});
  return cvPromise;
}

/* Tighten a Tesseract character proposal using OpenCV adaptive thresholding
   and contours. The OCR symbol rectangle limits the search area, preventing
   paper edges, illustrations and page texture from becoming candidates. */
function refineWithOpenCV(canvas,box,cv) {
  var x0=clamp(Math.floor(box.x),0,canvas.width-1), y0=clamp(Math.floor(box.y),0,canvas.height-1);
  var x1=clamp(Math.ceil(box.x+box.w),x0+1,canvas.width), y1=clamp(Math.ceil(box.y+box.h),y0+1,canvas.height);
  var w=x1-x0,h=y1-y0;
  if(w<3||h<4||w*h>canvas.width*canvas.height*.12)return null;
  var src=null,gray=null,bin=null,kernel=null,contours=null,hier=null;
  try {
    var crop=document.createElement('canvas');crop.width=w;crop.height=h;
    crop.getContext('2d').drawImage(canvas,x0,y0,w,h,0,0,w,h);
    src=cv.imread(crop);gray=new cv.Mat();bin=new cv.Mat();
    cv.cvtColor(src,gray,cv.COLOR_RGBA2GRAY);
    var block=Math.max(3,Math.floor(Math.min(w,h)*.55)|1);if(block%2===0)block++;
    block=Math.min(block,31);if(block<3)block=3;
    cv.adaptiveThreshold(gray,bin,255,cv.ADAPTIVE_THRESH_GAUSSIAN_C,cv.THRESH_BINARY_INV,block,9);
    kernel=cv.Mat.ones(2,2,cv.CV_8U);
    cv.morphologyEx(bin,bin,cv.MORPH_CLOSE,kernel);
    contours=new cv.MatVector();hier=new cv.Mat();
    cv.findContours(bin,contours,hier,cv.RETR_EXTERNAL,cv.CHAIN_APPROX_SIMPLE);
    var parts=[];var totalInk=0;
    for(var i=0;i<contours.size();i++){
      var r=cv.boundingRect(contours.get(i));
      var area=r.width*r.height;
      if(area<2||r.width>w*.94||r.height>h*.98)continue;
      if(r.width<1||r.height<1)continue;
      parts.push({x:r.x,y:r.y,w:r.width,h:r.height,area:area});totalInk+=area;
    }
    if(!parts.length||totalInk>w*h*.82)return null;
    // Main glyph contour plus detached dot/diacritic aligned with the glyph.
    parts.sort(function(a,b){return b.area-a.area;});
    var main=parts[0],keep=[main];
    for(var j=1;j<parts.length;j++){
      var q=parts[j],cx=q.x+q.w/2,mc=main.x+main.w/2;
      var xNear=Math.abs(cx-mc)<=Math.max(2,main.w*.65);
      var gap=Math.max(0,Math.max(main.y-(q.y+q.h),q.y-(main.y+main.h)));
      if(xNear&&gap<=Math.max(3,h*.48)&&q.area<main.area*.85)keep.push(q);
    }
    var ax=w,ay=h,bx=0,by=0;
    keep.forEach(function(q){ax=Math.min(ax,q.x);ay=Math.min(ay,q.y);bx=Math.max(bx,q.x+q.w);by=Math.max(by,q.y+q.h);});
    var rw=bx-ax,rh=by-ay;
    if(rw<2||rh<3||rw>w*.96||rh>h*.99)return null;
    // Small safety margin keeps anti-aliased edge pixels inside the box.
    var px=Math.min(1,Math.max(0,(w-rw)*.035)),py=Math.min(1,Math.max(0,(h-rh)*.025));
    return {x:x0+ax-px,y:y0+ay-py,w:rw+2*px,h:rh+2*py};
  } catch(e){return null;}
  finally { [src,gray,bin,kernel,contours,hier].forEach(function(m){try{if(m)m.delete();}catch(e){}}); }
}

async function loadOCR() {
  if(ocrWorker)return ocrWorker;
  if(ocrPromise)return ocrPromise;

  ocrError='';
  ocrPromise=(async function() {
    try {
      if(!window.Tesseract) {
        await loadScript(
          'https://cdn.jsdelivr.net/npm/tesseract.js@5.1.1/dist/tesseract.min.js'
        );
      }
      if(!window.Tesseract||typeof Tesseract.createWorker!=='function') {
        throw new Error('Tesseract.js library did not expose createWorker');
      }

      // Explicit worker/core/language paths avoid relying on injected-script URL inference.
      var worker=await Tesseract.createWorker('eng',1,{
        workerPath:'https://cdn.jsdelivr.net/npm/tesseract.js@5.1.1/dist/worker.min.js',
        corePath:'https://cdn.jsdelivr.net/npm/tesseract.js-core@5.1.1',
        langPath:'https://tessdata.projectnaptha.com/4.0.0',
        cacheMethod:'write',
        logger:function(m) {
          if(!m)return;
          var pct=Number.isFinite(m.progress)?' '+Math.round(m.progress*100)+'%':'';
          if(m.status==='loading tesseract') {
            status('OCR: downloading Tesseract worker...'+pct);
          } else if(m.status==='loading tesseract core') {
            status('OCR: loading browser-compatible WebAssembly core...'+pct);
          } else if(m.status==='initializing tesseract') {
            status('OCR: starting recognition engine...'+pct);
          } else if(m.status==='loading language traineddata') {
            status('OCR: downloading English language data...'+pct+' (first run only)');
          } else if(m.status==='initializing api') {
            status('OCR: preparing English recognition model...'+pct+' (first start may take a little longer on older PCs)');
          } else if(m.status==='recognizing text') {
            status('OCR: recognizing characters...'+pct);
          }
        }
      });
      ocrWorker=worker;
      ocrReady=true;
      ocrError='';
      return worker;
    } catch(e) {
      ocrError=String(e&&e.message||e||'Unknown OCR initialization error');
      ocrReady=false;
      ocrWorker=null;
      throw new Error(ocrError);
    } finally {
      ocrPromise=null;
    }
  })();
  return ocrPromise;
}

/* ============================================================
   CLASSICAL COMPUTER VISION
   ============================================================ */

function median(a) {
  if(!a.length)return 0;
  a.sort(function(x,y){return x-y;});
  return a[a.length>>1];
}

function classicalDetect(d,w,h) {
  var bg=[];

  for(var x=0;x<w;x++) {
    var p=x*4;
    bg.push([d[p],d[p+1],d[p+2]]);

    p=((h-1)*w+x)*4;
    bg.push([d[p],d[p+1],d[p+2]]);
  }

  for(var y=0;y<h;y++) {
    var p=y*w*4;
    bg.push([d[p],d[p+1],d[p+2]]);

    p=(y*w+w-1)*4;
    bg.push([d[p],d[p+1],d[p+2]]);
  }

  var br=median(bg.map(function(v){return v[0];}));
  var bgc=median(bg.map(function(v){return v[1];}));
  var bb=median(bg.map(function(v){return v[2];}));

  var gray=new Uint8Array(w*h);
  var mask=new Uint8Array(w*h);
  var count=0;

  for(var i=0;i<w*h;i++) {
    var r=d[i*4],g=d[i*4+1],b=d[i*4+2];

    gray[i]=Math.round(r*.299+g*.587+b*.114);

    var diff=
      Math.abs(r-br)+
      Math.abs(g-bgc)+
      Math.abs(b-bb);

    if(diff>60) {
      mask[i]=1;
      count++;
    }
  }

  if(count/(w*h)>.65||count/(w*h)<.0005) {
    var hist=new Array(256).fill(0);

    for(i=0;i<w*h;i++)hist[gray[i]]++;

    var total=w*h,sum=0;

    for(i=0;i<256;i++)sum+=i*hist[i];

    var sb=0,wb=0,best=-1,th=127;

    for(i=0;i<256;i++) {
      wb+=hist[i];
      if(!wb)continue;

      var wf=total-wb;
      if(!wf)break;

      sb+=i*hist[i];

      var v1=sb/wb;
      var v2=(sum-sb)/wf;
      var score=wb*wf*(v1-v2)*(v1-v2);

      if(score>best) {
        best=score;
        th=i;
      }
    }

    var dark=0;

    for(i=0;i<w*h;i++) {
      if(gray[i]<th)dark++;
    }

    var useDark=dark<total/2;
    mask=new Uint8Array(w*h);

    for(i=0;i<w*h;i++) {
      mask[i]=useDark
        ?(gray[i]<th?1:0)
        :(gray[i]>th?1:0);
    }
  }

  var seen=new Uint8Array(w*h);
  var boxes=[];
  var minArea=Math.max(5,w*h*.0007);

  for(i=0;i<w*h;i++) {
    if(!mask[i]||seen[i])continue;

    var stack=[i];
    seen[i]=1;

    var x0=w,y0=h,x1=0,y1=0,n=0;

    while(stack.length) {
      var p=stack.pop();
      var px=p%w;
      var py=(p/w)|0;

      n++;

      if(px<x0)x0=px;
      if(px>x1)x1=px;
      if(py<y0)y0=py;
      if(py>y1)y1=py;

      var ns=[p-1,p+1,p-w,p+w];

      for(var k=0;k<4;k++) {
        var q=ns[k];

        if(q<0||q>=w*h)continue;
        if(Math.abs((q%w)-px)>1)continue;

        if(mask[q]&&!seen[q]) {
          seen[q]=1;
          stack.push(q);
        }
      }
    }

    if(n>=minArea&&x1-x0>=2&&y1-y0>=2) {
      boxes.push({
        x:x0,y:y0,
        w:x1-x0+1,
        h:y1-y0+1,
        score:0.48,
        source:'shape',
        label:'region'
      });
    }
  }

  boxes.sort(function(a,b){return b.w*b.h-a.w*a.h;});

  return boxes.slice(0,settings.maxCandidates);
}

/* ============================================================
   NEURAL OBJECT DETECTION
   ============================================================ */

async function neuralDetect(img,w,h) {
  var model=await loadCOCO();

  var predictions=await model.detect(
    img,
    100,
    settings.minCOCOScore
  );

  return predictions.map(function(p) {
    return {
      x:p.bbox[0],
      y:p.bbox[1],
      w:p.bbox[2],
      h:p.bbox[3],
      score:p.score,
      label:p.class,
      source:'COCO'
    };
  }).filter(validBox);
}

/* ============================================================
   OCR CHARACTER / WORD DETECTION
   Character mode is the default for text tasks. Word mode is
   selected only when the task instruction explicitly requests it.
   ============================================================ */

/*
 * Refine an OCR symbol rectangle against the original source pixels.
 * Tesseract supplies character identity/order; local thresholding supplies
 * the tighter ink bounds. Components are joined only when they plausibly
 * belong to the same glyph (e.g. the dot over i/j).
 */
function refineCharacterBox(canvas,box) {
  var W=canvas.width,H=canvas.height;
  var x0=clamp(Math.floor(box.x),0,W-1);
  var y0=clamp(Math.floor(box.y),0,H-1);
  var x1=clamp(Math.ceil(box.x+box.w),x0+1,W);
  var y1=clamp(Math.ceil(box.y+box.h),y0+1,H);
  var bw=x1-x0,bh=y1-y0;
  if(bw<2||bh<2||bw*bh>W*H*.35)return null;
  var ctx=canvas.getContext('2d',{willReadFrequently:true});
  var im;
  try { im=ctx.getImageData(x0,y0,bw,bh).data; } catch(e) { return null; }
  var n=bw*bh,gray=new Uint8Array(n),hist=new Uint32Array(256);
  for(var i=0;i<n;i++) {
    var q=i*4;
    gray[i]=Math.round(im[q]*.299+im[q+1]*.587+im[q+2]*.114);
    hist[gray[i]]++;
  }
  // Estimate local background from the crop perimeter, robust to either polarity.
  var edge=[];
  for(var x=0;x<bw;x++){edge.push(gray[x]);edge.push(gray[(bh-1)*bw+x]);}
  for(var y=1;y<bh-1;y++){edge.push(gray[y*bw]);edge.push(gray[y*bw+bw-1]);}
  edge.sort(function(a,b){return a-b;});
  var bg=edge.length?edge[edge.length>>1]:127;
  var deviations=edge.map(function(v){return Math.abs(v-bg);}).sort(function(a,b){return a-b;});
  var noise=deviations.length?deviations[deviations.length>>1]:0;
  var threshold=Math.max(20,Math.min(58,noise*2.8+12));
  var mask=new Uint8Array(n),count=0,dark=0,light=0;
  for(i=0;i<n;i++) {
    var delta=gray[i]-bg;
    if(Math.abs(delta)>=threshold){mask[i]=1;count++;if(delta<0)dark++;else light++;}
  }
  // If perimeter is contaminated, fall back to Otsu's split and choose minority ink.
  if(count<Math.max(3,n*.006)||count>n*.72) {
    var total=n,sum=0;
    for(i=0;i<256;i++)sum+=i*hist[i];
    var wb=0,sb=0,best=-1,th=127;
    for(i=0;i<256;i++) {
      wb+=hist[i]; if(!wb)continue;
      var wf=total-wb; if(!wf)break;
      sb+=i*hist[i];
      var d=sb/wb-(sum-sb)/wf;
      var score=wb*wf*d*d;
      if(score>best){best=score;th=i;}
    }
    dark=0;light=0;
    for(i=0;i<n;i++){if(gray[i]<=th)dark++;else light++;}
    var useDark=dark<=light;
    mask=new Uint8Array(n);count=0;
    for(i=0;i<n;i++)if(useDark?gray[i]<=th:gray[i]>th){mask[i]=1;count++;}
  }
  if(count<2||count>n*.72)return null;

  // 8-connected components. Keep the central glyph component plus small
  // vertically separated dots/diacritics aligned with that component.
  var seen=new Uint8Array(n),comps=[];
  for(i=0;i<n;i++) {
    if(!mask[i]||seen[i])continue;
    var stack=[i],pts=0,cx0=bw,cy0=bh,cx1=0,cy1=0,sx=0,sy=0;
    seen[i]=1;
    while(stack.length) {
      var at=stack.pop(),px=at%bw,py=(at/bw)|0;
      pts++;sx+=px;sy+=py;
      if(px<cx0)cx0=px;if(px>cx1)cx1=px;
      if(py<cy0)cy0=py;if(py>cy1)cy1=py;
      for(var dy=-1;dy<=1;dy++)for(var dx=-1;dx<=1;dx++) {
        if(!dx&&!dy)continue;
        var nx=px+dx,ny=py+dy;
        if(nx<0||ny<0||nx>=bw||ny>=bh)continue;
        var ni=ny*bw+nx;
        if(mask[ni]&&!seen[ni]){seen[ni]=1;stack.push(ni);}
      }
    }
    comps.push({n:pts,x0:cx0,y0:cy0,x1:cx1,y1:cy1,cx:sx/pts,cy:sy/pts});
  }
  if(!comps.length)return null;
  comps.sort(function(a,b){return b.n-a.n;});
  var main=comps[0],keep=[main];
  comps.slice(1).forEach(function(c) {
    var overlap=Math.max(0,Math.min(main.x1,c.x1)-Math.max(main.x0,c.x0)+1);
    var nearX=overlap>0 || Math.abs(c.cx-main.cx)<Math.max(2,bw*.22);
    var verticalGap=Math.max(0,Math.max(main.y0-c.y1,c.y0-main.y1));
    if(nearX&&verticalGap<=Math.max(2,bh*.42)&&c.n<=main.n*.9)keep.push(c);
  });
  var ax=bw,ay=bh,bx=0,by=0;
  keep.forEach(function(c){ax=Math.min(ax,c.x0);ay=Math.min(ay,c.y0);bx=Math.max(bx,c.x1);by=Math.max(by,c.y1);});
  var rw=bx-ax+1,rh=by-ay+1;
  // Reject a refinement that looks like a whole text strip or implausible blob.
  if(rw<2||rh<2||rw>Math.max(bw*.92,bh*2.8)||rh>bh*.98)return null;
  var padX=Math.min(1,Math.max(0,(box.w-rw)*.08));
  var padY=Math.min(1,Math.max(0,(box.h-rh)*.06));
  return {
    x:clamp(x0+ax-padX,0,W-1),y:clamp(y0+ay-padY,0,H-1),
    w:Math.min(W-(x0+ax-padX),rw+padX*2),
    h:Math.min(H-(y0+ay-padY),rh+padY*2)
  };
}

function makeOCRContrastVariant(source) {
  var w=source.width,h=source.height,ctx=source.getContext('2d',{willReadFrequently:true});
  var image=ctx.getImageData(0,0,w,h),d=image.data,hist=new Uint32Array(256),gray=new Uint8Array(w*h);
  var lo=255,hi=0;
  for(var i=0;i<w*h;i++){var q=i*4,v=Math.round(d[q]*.299+d[q+1]*.587+d[q+2]*.114);gray[i]=v;hist[v]++;if(v<lo)lo=v;if(v>hi)hi=v;}
  if(hi-lo<24)return null;
  var total=w*h,sum=0;for(i=0;i<256;i++)sum+=i*hist[i];
  var wb=0,sb=0,best=-1,threshold=127;
  for(i=0;i<256;i++){wb+=hist[i];if(!wb)continue;var wf=total-wb;if(!wf)break;sb+=i*hist[i];var delta=sb/wb-(sum-sb)/wf;var score=wb*wf*delta*delta;if(score>best){best=score;threshold=i;}}
  // Preserve grayscale with stronger local contrast rather than hard binary;
  // this keeps antialiased letter edges available to Tesseract.
  var out=document.createElement('canvas');out.width=w;out.height=h;var od=out.getContext('2d').createImageData(w,h),a=od.data;
  var span=Math.max(32,hi-lo);
  for(i=0;i<w*h;i++){var z=clamp(Math.round((gray[i]-lo)*255/span),0,255);z=z<threshold?Math.round(z*.72):Math.round(128+(z-threshold)*.82);var k=i*4;a[k]=a[k+1]=a[k+2]=z;a[k+3]=255;}
  out.getContext('2d').putImageData(od,0,0);return out;
}


/* ============================================================
   INDEPENDENT CHARACTER SEGMENTATION (OpenCV)
   Uses OCR word/line regions as safe text-area anchors, then segments
   glyph ink independently of Tesseract's symbol boxes. This reduces
   dependence on OCR symbol localization while avoiding whole-page
   texture and page-edge detection.
   ============================================================ */
function segmentWordWithOpenCV(canvas,word,scale,cv) {
  var b=word&&word.bbox;
  if(!b||!cv||!cv.Mat)return [];
  var W=canvas.width,H=canvas.height;
  var x0=clamp(Math.floor(b.x0/scale),0,W-1);
  var y0=clamp(Math.floor(b.y0/scale),0,H-1);
  var x1=clamp(Math.ceil(b.x1/scale),x0+1,W);
  var y1=clamp(Math.ceil(b.y1/scale),y0+1,H);
  var rw=x1-x0,rh=y1-y0;
  if(rw<5||rh<5||rw*rh>W*H*.18)return [];
  var crop=document.createElement('canvas');crop.width=rw;crop.height=rh;
  crop.getContext('2d').drawImage(canvas,x0,y0,rw,rh,0,0,rw,rh);
  var src=null,gray=null,bin=null,opened=null,kernel=null,labels=null,stats=null,centroids=null;
  try {
    src=cv.imread(crop);gray=new cv.Mat();bin=new cv.Mat();opened=new cv.Mat();
    cv.cvtColor(src,gray,cv.COLOR_RGBA2GRAY);
    var block=Math.max(3,Math.floor(Math.min(rw,rh)*.48)|1);
    if(block%2===0)block++;
    block=Math.min(31,block);
    cv.adaptiveThreshold(gray,bin,255,cv.ADAPTIVE_THRESH_GAUSSIAN_C,cv.THRESH_BINARY_INV,block,7);
    kernel=cv.Mat.ones(2,2,cv.CV_8U);
    cv.morphologyEx(bin,opened,cv.MORPH_OPEN,kernel);
    labels=new cv.Mat();stats=new cv.Mat();centroids=new cv.Mat();
    var count=cv.connectedComponentsWithStats(opened,labels,stats,centroids,8,cv.CV_32S);
    var raw=[],wordH=rh;
    for(var i=1;i<count;i++) {
      var x=stats.intAt(i,cv.CC_STAT_LEFT),y=stats.intAt(i,cv.CC_STAT_TOP);
      var w=stats.intAt(i,cv.CC_STAT_WIDTH),h=stats.intAt(i,cv.CC_STAT_HEIGHT);
      var area=stats.intAt(i,cv.CC_STAT_AREA);
      if(area<3||w<1||h<1)continue;
      if(w>rw*.88||h>rh*.96)continue;
      // Tiny detached marks are retained temporarily for dot/diacritic joining.
      if(h<Math.max(2,wordH*.16)&&w<Math.max(2,rw*.18)) {
        raw.push({x:x,y:y,w:w,h:h,area:area,small:true});continue;
      }
      if(h<Math.max(3,wordH*.23))continue;
      if(w>Math.max(wordH*1.55,rw*.42))continue;
      raw.push({x:x,y:y,w:w,h:h,area:area,small:false});
    }
    var bodies=raw.filter(function(q){return !q.small;});
    var marks=raw.filter(function(q){return q.small;});
    if(!bodies.length)return [];
    // Attach detached dots/accents to the nearest plausible glyph stem.
    marks.forEach(function(m) {
      var mc=m.x+m.w/2,best=-1,bestScore=Infinity;
      bodies.forEach(function(g,j) {
        var gx=g.x+g.w/2,dx=Math.abs(mc-gx);
        var gap=Math.max(0,g.y-(m.y+m.h),m.y-(g.y+g.h));
        var maxGap=Math.max(3,wordH*.62);
        if(dx<=Math.max(3,g.w*.72)&&gap<=maxGap) {
          var score=dx/Math.max(2,g.w)+gap/Math.max(2,wordH);
          if(score<bestScore){bestScore=score;best=j;}
        }
      });
      if(best>=0) {
        var g=bodies[best],ax=Math.min(g.x,m.x),ay=Math.min(g.y,m.y);
        var bx=Math.max(g.x+g.w,m.x+m.w),by=Math.max(g.y+g.h,m.y+m.h);
        g.x=ax;g.y=ay;g.w=bx-ax;g.h=by-ay;g.area+=m.area;
      }
    });
    bodies.sort(function(a,b){return a.x-b.x;});
    var symbols=(word.symbols||[]).filter(function(q){return q&&q.bbox;}).slice().sort(function(a,b){return a.bbox.x0-b.bbox.x0;});
    var centers=symbols.map(function(q){return ((q.bbox.x0+q.bbox.x1)/2/scale)-x0;});
    var typicalW=bodies.length?median(bodies.map(function(q){return q.w;})):Math.max(2,rw/Math.max(1,symbols.length));
    var pieces=[];
    bodies.forEach(function(g) {
      var cuts=[];
      if(symbols.length>1) {
        var inside=centers.filter(function(c){return c>g.x+g.w*.12&&c<g.x+g.w*.88;});
        // For a connected blob spanning multiple OCR characters, search for
        // a low-ink vertical valley between adjacent character centres.
        for(var k=0;k<inside.length-1;k++) {
          var mid=(inside[k]+inside[k+1])/2;
          if(g.w<typicalW*1.35)continue;
          var lo=Math.max(g.x+2,Math.floor(mid-typicalW*.28));
          var hi=Math.min(g.x+g.w-2,Math.ceil(mid+typicalW*.28));
          var bestX=-1,bestInk=Infinity;
          for(var xx=lo;xx<=hi;xx++) {
            var ink=0;
            for(var yy=g.y;yy<g.y+g.h;yy++) {
              if(opened.data[yy*opened.cols+xx]>0)ink++;
            }
            if(ink<bestInk){bestInk=ink;bestX=xx;}
          }
          if(bestX>g.x+2&&bestX<g.x+g.w-2&&bestInk<=Math.max(1,g.h*.20))cuts.push(bestX);
        }
      }
      cuts=cuts.sort(function(a,b){return a-b;}).filter(function(v,i,a){return !i||v-a[i-1]>2;});
      var edges=[g.x].concat(cuts,[g.x+g.w]);
      for(var z=0;z<edges.length-1;z++) {
        var left=edges[z],right=edges[z+1],pw=right-left;
        if(pw<2)continue;
        pieces.push({x:left,y:g.y,w:pw,h:g.h,area:g.area});
      }
    });
    // Watershed pass for touching glyphs. OCR symbol centres seed separate
    // regions; watershed follows local image gradients to divide joined ink.
    // It is accepted only when it returns a plausible number of glyph regions;
    // otherwise the conservative connected-component/valley result is kept.
    if(symbols.length>1 && typeof cv.watershed==='function') {
      var rgb=null,markers=null;
      try {
        rgb=new cv.Mat();cv.cvtColor(src,rgb,cv.COLOR_RGBA2RGB);
        markers=cv.Mat.zeros(rh,rw,cv.CV_32S);
        var md=markers.data32S,bd=opened.data;
        for(var yy=0;yy<rh;yy++)for(var xx=0;xx<rw;xx++) {
          if(bd[yy*opened.cols+xx]===0)md[yy*rw+xx]=1;
        }
        var seeded=0;
        symbols.forEach(function(sm,si) {
          var sb=sm.bbox;
          var sx0=clamp(Math.floor(sb.x0/scale)-x0,0,rw-1);
          var sy0=clamp(Math.floor(sb.y0/scale)-y0,0,rh-1);
          var sx1=clamp(Math.ceil(sb.x1/scale)-x0,sx0+1,rw);
          var sy1=clamp(Math.ceil(sb.y1/scale)-y0,sy0+1,rh);
          var labelId=si+2,foundSeed=0;
          for(var sy=sy0;sy<sy1;sy++)for(var sx=sx0;sx<sx1;sx++) {
            var pos=sy*rw+sx;
            if(bd[sy*opened.cols+sx]>0 && md[pos]===0) {md[pos]=labelId;foundSeed++;}
          }
          if(foundSeed)seeded++;
        });
        if(seeded>=2) {
          cv.watershed(rgb,markers);
          var bounds={};
          var resultData=markers.data32S;
          for(var py=0;py<rh;py++)for(var px=0;px<rw;px++) {
            var lab=resultData[py*rw+px];
            if(lab<2)continue;
            var z=bounds[lab]||(bounds[lab]={x0:rw,y0:rh,x1:0,y1:0,n:0});
            z.x0=Math.min(z.x0,px);z.y0=Math.min(z.y0,py);
            z.x1=Math.max(z.x1,px+1);z.y1=Math.max(z.y1,py+1);z.n++;
          }
          var ws=Object.keys(bounds).map(function(k) {
            var q=bounds[k];return {x:q.x0,y:q.y0,w:q.x1-q.x0,h:q.y1-q.y0,area:q.n};
          }).filter(function(q){return q.area>=3&&q.w>=2&&q.h>=Math.max(3,rh*.20)&&q.w<rw*.85&&q.h<rh*.98;});
          if(ws.length>=Math.max(1,Math.floor(symbols.length*.60))&&ws.length<=symbols.length+2)pieces=ws;
        }
      } catch(watershedError) {
        // Keep the connected-component/valley segmentation if watershed fails.
      } finally {
        try{if(rgb)rgb.delete();}catch(e){}
        try{if(markers)markers.delete();}catch(e){}
      }
    }
    // OCR symbols supply labels/confidence only; geometry comes from components.
    return pieces.map(function(q) {
      var cx=x0+q.x+q.w/2,nearest=null,dist=Infinity;
      symbols.forEach(function(sm) {
        var sc=((sm.bbox.x0+sm.bbox.x1)/2)/scale;
        var d=Math.abs(sc-cx);
        if(d<dist){dist=d;nearest=sm;}
      });
      var confidence=nearest?Number(nearest.confidence)||45:42;
      return {
        x:x0+q.x,y:y0+q.y,w:q.w,h:q.h,
        score:Math.max(.35,Math.min(.96,confidence/100)),
        label:nearest?norm(nearest.text||''):'?',
        source:'OCR-CHAR-SEGMENTED',
        segmented:true
      };
    }).filter(validBox);
  } catch(e) {
    return [];
  } finally {
    [src,gray,bin,opened,kernel,labels,stats,centroids].forEach(function(m){try{if(m)m.delete();}catch(e){}});
  }
}


/* Detect likely text-line bands when OCR returns no word boxes. This is a
   conservative fallback: horizontal grouping proposes regions, while a
   second component count rejects broad page edges and most isolated texture. */
function detectTextLineRegionsOpenCV(canvas,cv) {
  var src=null,gray=null,bin=null,joined=null,kernel=null,contours=null,hier=null;
  var out=[],W=canvas.width,H=canvas.height;
  try {
    src=cv.imread(canvas);gray=new cv.Mat();bin=new cv.Mat();joined=new cv.Mat();
    cv.cvtColor(src,gray,cv.COLOR_RGBA2GRAY);
    var block=Math.max(15,Math.floor(Math.min(W,H)*.035)|1);
    if(block%2===0)block++;
    block=Math.min(51,block);
    cv.adaptiveThreshold(gray,bin,255,cv.ADAPTIVE_THRESH_GAUSSIAN_C,cv.THRESH_BINARY_INV,block,9);
    var kw=clamp(Math.round(W*.012),5,35);
    kernel=cv.Mat.ones(1,kw,cv.CV_8U);
    cv.morphologyEx(bin,joined,cv.MORPH_CLOSE,kernel);
    contours=new cv.MatVector();hier=new cv.Mat();
    cv.findContours(joined,contours,hier,cv.RETR_EXTERNAL,cv.CHAIN_APPROX_SIMPLE);
    var candidates=[];
    for(var i=0;i<contours.size();i++) {
      var r=cv.boundingRect(contours.get(i));
      if(r.width<Math.max(24,W*.035)||r.height<5||r.height>H*.22)continue;
      if(r.width/r.height<1.45)continue;
      if(r.x<W*.012||r.y<H*.008||r.x+r.width>W*.988||r.y+r.height>H*.992)continue;
      if(r.width>W*.97||r.height>H*.25)continue;
      candidates.push(r);
    }
    candidates.sort(function(a,b){return a.y-b.y||a.x-b.x;});
    candidates.forEach(function(r) {
      var crop=bin.roi(new cv.Rect(r.x,r.y,r.width,r.height));
      var labels=null,stats=null,cent=null;
      try {
        labels=new cv.Mat();stats=new cv.Mat();cent=new cv.Mat();
        var n=cv.connectedComponentsWithStats(crop,labels,stats,cent,8,cv.CV_32S);
        var count=0;
        for(var j=1;j<n;j++) {
          var hh=stats.intAt(j,cv.CC_STAT_HEIGHT),ww=stats.intAt(j,cv.CC_STAT_WIDTH);
          var area=stats.intAt(j,cv.CC_STAT_AREA);
          if(area>=3&&hh>=Math.max(3,r.height*.20)&&ww<=r.height*3.2)count++;
        }
        if(count>=2)out.push({bbox:{x0:r.x,y0:r.y,x1:r.x+r.width,y1:r.y+r.height},symbols:[],text:'',_lineFallback:true});
      } finally {
        try{crop.delete();}catch(e){}
        [labels,stats,cent].forEach(function(m){try{if(m)m.delete();}catch(e){}});
      }
    });
  } catch(e) {
    return [];
  } finally {
    [src,gray,bin,joined,kernel,contours,hier].forEach(function(m){try{if(m)m.delete();}catch(e){}});
  }
  // Remove nested/overlapping proposals; keep the broader line region.
  return out.filter(function(q,i,a) {
    return !a.some(function(v,j){return j!==i&&iou(
      {x:q.bbox.x0,y:q.bbox.y0,w:q.bbox.x1-q.bbox.x0,h:q.bbox.y1-q.bbox.y0},
      {x:v.bbox.x0,y:v.bbox.y0,w:v.bbox.x1-v.bbox.x0,h:v.bbox.y1-v.bbox.y0}
    )>.55 && (v.bbox.x1-v.bbox.x0)>(q.bbox.x1-q.bbox.x0);});
  });
}

async function textDetect(canvas,mode) {
  var worker=await loadOCR();
  var originalW=canvas.width,originalH=canvas.height;
  // Low-memory PC profile: really downscale large source images before
  // passing pixels into WebAssembly. Permit only modest enlargement of tiny images.
  var longest=Math.max(originalW,originalH);
  var scale=Math.min(1.5,1100/Math.max(1,longest));
  var input=canvas;

  // Resize in either direction; this prevents multi-megapixel WASM allocations.
  if(Math.abs(scale-1)>0.01) {
    var enlarged=document.createElement('canvas');
    enlarged.width=Math.max(1,Math.round(originalW*scale));
    enlarged.height=Math.max(1,Math.round(originalH*scale));
    var ectx=enlarged.getContext('2d');
    ectx.imageSmoothingEnabled=true;
    ectx.imageSmoothingQuality='high';
    ectx.drawImage(canvas,0,0,enlarged.width,enlarged.height);
    input=enlarged;
  }

  var result=await worker.recognize(input,{}, {blocks:true});
  var data=result&&result.data||{};
  var out=[];
  var words=data.words||[];
  var refinedCount=0,unrefinedCount=0;
  var secondData=null;
  if(mode!=='words') {
    var syms=0,confTotal=0;
    (data.blocks||[]).forEach(function(bl){(bl.paragraphs||[]).forEach(function(pa){(pa.lines||[]).forEach(function(li){(li.words||[]).forEach(function(wo){(wo.symbols||[]).forEach(function(sm){if(sm&&sm.bbox){syms++;confTotal+=Number(sm.confidence)||0;}});});});});});
    // A second full OCR pass is expensive on mobile. Reserve it for small,
    // genuinely weak results; large images get one pass to protect the tab.
    var avgConf=syms?confTotal/syms:0;
    if((syms<2||avgConf<48) && input.width*input.height<=350000) {
      try {status('OCR: retrying a small low-confidence text region...');var variant=makeOCRContrastVariant(input);if(variant){var retry=await worker.recognize(variant,{}, {blocks:true});secondData=retry&&retry.data||null;}} catch(retryError) {}
    }
  }

  function addSymbol(symbol) {
    var b=symbol&&symbol.bbox;
    var confidence=Number(symbol&&symbol.confidence);
    if(!b||!Number.isFinite(confidence))return;
    if(confidence<settings.minOCRConfidence)return;
    var label=norm(symbol.text||symbol.symbol||'');
    if(!label)return;
    var box={
      x:b.x0/scale,y:b.y0/scale,
      w:(b.x1-b.x0)/scale,h:(b.y1-b.y0)/scale,
      score:confidence/100,label:label,source:'OCR-CHAR'
    };
    if(!validBox(box))return;
    var refined=refineCharacterBox(canvas,box);
    if(refined) {
      box.x=refined.x;box.y=refined.y;box.w=refined.w;box.h=refined.h;
      box.source='OCR-CHAR-REFINED';
      box.refined=true;
      refinedCount++;
    } else {
      box.source='OCR-CHAR';
      box.refined=false;
      unrefinedCount++;
    }
    out.push(box);
  }

  if(mode==='words') {
    words.forEach(function(word) {
      var b=word&&word.bbox;
      var confidence=Number(word&&word.confidence)||0;
      if(!b||confidence<settings.minOCRConfidence)return;
      var box={
        x:b.x0/scale,y:b.y0/scale,
        w:(b.x1-b.x0)/scale,h:(b.y1-b.y0)/scale,
        score:confidence/100,label:word.text||'word',source:'OCR-WORD'
      };
      if(validBox(box))out.push(box);
    });
    return out;
  }

  async function processSymbols(sourceData) {
    var symbols=[];
    (sourceData.blocks||[]).forEach(function(block) {
      (block.paragraphs||[]).forEach(function(paragraph) {
        (paragraph.lines||[]).forEach(function(line) {
          (line.words||[]).forEach(function(word) {
            (word.symbols||[]).forEach(function(symbol){symbols.push(symbol);});
          });
        });
      });
    });
    if(!symbols.length && sourceData===data) {
      words.forEach(function(word){(word.symbols||[]).forEach(function(symbol){symbols.push(symbol);});});
    }
    // Yield periodically so the annotation page remains responsive on 4 GB PCs.
    for(var si=0;si<symbols.length;si++) {
      addSymbol(symbols[si]);
      if(si>0 && si%12===0) await new Promise(function(resolve){setTimeout(resolve,0);});
    }
  }
  await processSymbols(data);
  if(secondData) {
    await processSymbols(secondData);
    // Collapse only near-identical OCR boxes; adjacent letters remain separate.
    var dedup=[];
    out.forEach(function(b){var match=null;for(var z=0;z<dedup.length;z++){if(iou(dedup[z],b)>.58){match=dedup[z];break;}}if(!match)dedup.push(b);else if((b.score||0)>(match.score||0))Object.assign(match,b);});
    out=dedup;
  }
  // OpenCV is retained for high-memory systems, but never downloaded or
  // initialized during character scans on low-memory/older browsers.
  lastCVStats={used:0,failed:0,segmented:0};
  var memoryGB=Number(navigator.deviceMemory||0);
  var cpuCores=Number(navigator.hardwareConcurrency||0);
  var allowHeavyCV=memoryGB>=8 && cpuCores>=6;
  if(allowHeavyCV) {
    try {
      if(!cvReady) loadOpenCV().catch(function(){});
      var cv=window.cv&&window.cv.Mat?window.cv:null;
      if(cv && out.length<=80) out.forEach(function(box){
        var tight=refineWithOpenCV(canvas,box,cv);
        if(tight){box.x=tight.x;box.y=tight.y;box.w=tight.w;box.h=tight.h;box.source='OCR-CHAR-OPENCV';box.refined=true;lastCVStats.used++;}
        else lastCVStats.failed++;
      });
    } catch(cvErr) { cvError=String(cvErr&&cvErr.message||cvErr); }
  }
  // Expensive whole-line/word connected-component recovery is deliberately
  // omitted from the low-memory scan path. Tesseract symbols plus pixel
  // refinement remain the primary character detector.
  if(allowHeavyCV && mode!=='words' && window.cv && window.cv.Mat && out.length<=80) {
    var cvWords=[];
    (data.words||[]).forEach(function(w){if(w&&w.bbox)cvWords.push(w);});
    (data.blocks||[]).forEach(function(bl){(bl.paragraphs||[]).forEach(function(pa){(pa.lines||[]).forEach(function(li){
      var lineWords=li.words||[];
      lineWords.forEach(function(w){if(w&&w.bbox)cvWords.push(w);});
      // If OCR found a text line but failed to return usable word regions,
      // segment the line itself. This is still bounded to OCR's text-line ROI.
      if(!lineWords.length&&li.bbox&&li.bbox.x1>li.bbox.x0&&li.bbox.y1>li.bbox.y0) {
        cvWords.push({bbox:li.bbox,symbols:[],text:li.text||''});
      }
    });});});
    if(secondData) {
      (secondData.words||[]).forEach(function(w){if(w&&w.bbox)cvWords.push(w);});
      (secondData.blocks||[]).forEach(function(bl){(bl.paragraphs||[]).forEach(function(pa){(pa.lines||[]).forEach(function(li){
        var lineWords=li.words||[];
        lineWords.forEach(function(w){if(w&&w.bbox)cvWords.push(w);});
        if(!lineWords.length&&li.bbox&&li.bbox.x1>li.bbox.x0&&li.bbox.y1>li.bbox.y0)cvWords.push({bbox:li.bbox,symbols:[],text:li.text||''});
      });});});
    }
    // Deduplicate repeated word regions from the flattened and block outputs.
    var uniqueWords=[];
    cvWords.forEach(function(w){
      var b=w.bbox,dup=uniqueWords.some(function(v){return Math.abs(v.bbox.x0-b.x0)<2&&Math.abs(v.bbox.y0-b.y0)<2&&Math.abs(v.bbox.x1-b.x1)<2&&Math.abs(v.bbox.y1-b.y1)<2;});
      if(!dup)uniqueWords.push(w);
    });
    // Add page-level line proposals as a recovery pass, including lines OCR
    // partially missed. Strongly covered lines are skipped; partially covered
    // lines can contribute missed glyphs, which are deduplicated below.
    var fallbackLines=detectTextLineRegionsOpenCV(canvas,window.cv);
    fallbackLines.forEach(function(line) {
      var lb=line.bbox,lw=lb.x1-lb.x0,lh=lb.y1-lb.y0,area=lw*lh,covered=0;
      uniqueWords.forEach(function(w) {
        var b=w.bbox,ix=Math.max(0,Math.min(lb.x1,b.x1)-Math.max(lb.x0,b.x0));
        var iy=Math.max(0,Math.min(lb.y1,b.y1)-Math.max(lb.y0,b.y0));
        covered+=ix*iy;
      });
      if(area>0&&Math.min(1,covered/area)<.62)uniqueWords.push(line);
    });
    var segmentedCount=0;
    uniqueWords.forEach(function(w){
      var pieces=segmentWordWithOpenCV(canvas,w,scale,window.cv);
      pieces.forEach(function(piece){
        // Prefer component-derived geometry when it overlaps a Tesseract
        // character proposal; preserve distinct neighbouring characters.
        var match=null,best=0;
        out.forEach(function(old){
          if(String(old.source||'').indexOf('OCR-CHAR')!==0)return;
          var ov=iou(old,piece);
          if(ov>best){best=ov;match=old;}
        });
        if(match && best>.28) {
          if(piece.w*piece.h < match.w*match.h*1.12) {
            piece.label=match.label||piece.label;
            piece.score=Math.max(piece.score||0,match.score||0);
            var idx=out.indexOf(match);if(idx>=0)out[idx]=piece;
          }
        } else {
          out.push(piece);segmentedCount++;
        }
      });
    });
    lastCVStats.segmented=segmentedCount;
  }
  // Stable reading order: cluster by visual line, then left-to-right.
  var orderedLines=[];
  var byY=out.slice().sort(function(a,b){return (a.y+a.h/2)-(b.y+b.h/2);});
  var typicalH=byY.length?median(byY.map(function(q){return Math.max(2,q.h); })):12;
  byY.forEach(function(q){
    var cy=q.y+q.h/2,bestLine=null,bestDist=Infinity;
    orderedLines.forEach(function(line){var dist=Math.abs(cy-line.center);if(dist<bestDist&&dist<=Math.max(3,typicalH*.58)){bestDist=dist;bestLine=line;}});
    if(!bestLine)orderedLines.push({center:cy,items:[q]});
    else {bestLine.items.push(q);bestLine.center=bestLine.items.reduce(function(sum,v){return sum+v.y+v.h/2;},0)/bestLine.items.length;}
  });
  orderedLines.sort(function(a,b){return a.center-b.center;});
  out=[];orderedLines.forEach(function(line){line.items.sort(function(a,b){return a.x-b.x;});out=out.concat(line.items);});
  lastOCRStats={symbols:out.length,refined:refinedCount,unrefined:unrefinedCount};
  return out;
}

/* ============================================================
   DETECTION FUSION
   ============================================================ */

function fuseCandidates(input) {
  var sorted=input.filter(validBox).sort(function(a,b) {
    return (b.score||0)-(a.score||0);
  });

  var fused=[];

  sorted.forEach(function(b) {
    var duplicate=null;

    for(var i=0;i<fused.length;i++) {
      var a=fused[i];

      var charPair=String(a.source||'').indexOf('OCR-CHAR')===0 &&
        String(b.source||'').indexOf('OCR-CHAR')===0;
      if(!charPair && iou(a,b)>=settings.duplicateIoU) {
        duplicate=a;
        break;
      }
    }

    if(duplicate) {
      duplicate.sources=duplicate.sources||[duplicate.source];

      if(duplicate.sources.indexOf(b.source)<0) {
        duplicate.sources.push(b.source);
      }

      duplicate.score=Math.max(
        duplicate.score||0,
        b.score||0
      );

      if(
        b.source==='COCO'&&
        (!duplicate.label||duplicate.label==='region')
      ) {
        duplicate.label=b.label;
      }

    } else {
      var c=copyBox(b);

      c.score=b.score||0.4;
      c.label=b.label||'object';
      c.source=b.source||'unknown';
      c.sources=[c.source];

      fused.push(c);
    }
  });

  fused.sort(function(a,b) {
    return a.y-b.y||a.x-b.x;
  });

  return fused.slice(0,settings.maxCandidates);
}

function applyLearned(boxes,type) {
  var m=params[type];

  if(!m||(m.samples||0)<3)return boxes;

  var cap=type==='characters'?.035:.06;
  var l=clamp(m.l||0,-cap,cap);
  var t=clamp(m.t||0,-cap,cap);
  var r=clamp(m.r||0,-cap,cap);
  var b=clamp(m.b||0,-cap,cap);

  return boxes.map(function(p) {
    return Object.assign({},p,{
      x:p.x+l*p.w,
      y:p.y+t*p.h,
      w:Math.max(2,p.w*(1-l-r)),
      h:Math.max(2,p.h*(1-t-b))
    });
  });
}

/* ============================================================
   SCAN
   ============================================================ */

async function scan() {
  if(!engineEnabled){status('Assistant is OFF. Press TAGLY ON.');return;}
  if(busy)return;

  if(!findArea()) {
    status('Tagly annotation area not found.',true);
    return;
  }

  var data=getImageData();

  if(!data) {
    status('Cannot read image pixels. Image access failed.',true);
    return;
  }

  busy=true;
  proposals=[];
  var taskInfo=getTaskInfo();
  currentTask=taskInfo.key;
  currentTextMode=taskInfo.textMode;

  var sig=imageSignature(data.data,data.w,data.h);
  if(scanRegion&&scanRegion.imageKey&&scanRegion.imageKey!==sig) {
    scanRegion=null;
    status('New image detected. Previous scan area cleared; scanning the full image.');
  }

  var scanInput;
  try {
    scanInput=getScanInput(data);
  } catch(e) {
    busy=false;
    status(e.message||'Invalid scan area.',true);
    return;
  }

  currentImageKey=sig;
  lastImageSize={w:data.w,h:data.h};

  completedBoxes=markerSnapshot().map(copyBox);
  knownMarkerKeys={};

  completedBoxes.forEach(rememberMarker);

  var all=[];
  var reports=[];
  var errors=[];

  status('Running foreground and shape detection...');

  try {
    if(settings.useShapes && currentTextMode==='objects') {
      var shapes=classicalDetect(
        scanInput.data,scanInput.w,scanInput.h
      );

      all=all.concat(shapes);
      reports.push('Shapes '+shapes.length);
    }

    render();
  } catch(e) {
    errors.push('Shape: '+e.message);
  }

  if(settings.useCOCO && currentTextMode==='objects') {
    try {
      status('Loading/running COCO-SSD neural detector...');

      var ai=await neuralDetect(
        scanInput.canvas,scanInput.w,scanInput.h
      );

      all=all.concat(ai);
      reports.push('COCO '+ai.length);
    } catch(e) {
      errors.push('COCO: '+e.message);
    }
  }

  // If the site does not expose its task instruction, do not assume
  // the image contains objects only. Run character OCR alongside the
  // object engines so mixed or text-only images are still examined.
  var instructionMissing=(taskInstructionSource==='none');
  var shouldRunOCR=settings.useOCR &&
    (currentTextMode!=='objects' || instructionMissing);
  var ocrMode=currentTextMode==='words'?'words':'characters';

  if(shouldRunOCR) {
    try {
      status(instructionMissing
        ?'Task instruction unavailable: checking image text with OCR...'
        :'Running OCR text detection...');

      var textBoxes=await textDetect(scanInput.canvas,ocrMode);

      all=all.concat(textBoxes);
      lastOCRMode=ocrMode;
      reports.push('OCR '+ocrMode+' '+textBoxes.length+
        (ocrMode==='characters'?' (tight '+lastOCRStats.refined+', OpenCV '+lastCVStats.used+', segmented '+(lastCVStats.segmented||0)+', fallback '+lastOCRStats.unrefined+')':'')+
        (instructionMissing?' (instruction fallback)':''));
      if(ocrMode==='characters'&&!textBoxes.length) {
        reports.push('OCR returned no character symbols');
      }
    } catch(e) {
      errors.push('OCR: '+e.message);
    }
  }

  var merged=fuseCandidates(all);
  if(scanInput.offsetX||scanInput.offsetY) {
    merged.forEach(function(p) {
      p.x+=scanInput.offsetX;
      p.y+=scanInput.offsetY;
    });
  }
  if(currentTextMode==='characters') {
    merged=merged.filter(function(p) {
      return String(p.source||'').indexOf('OCR-CHAR')===0;
    });
  } else if(currentTextMode==='words') {
    merged=merged.filter(function(p) {
      return String(p.source||'').indexOf('OCR-WORD')===0;
    });
  }
  merged=applyLearned(merged,currentTask);

  var skipped=0;

  proposals=merged.filter(function(p) {
    if(isAlreadyAnnotated(p)) {
      skipped++;
      return false;
    }
    p.done=false;
    return true;
  });

  busy=false;

  if(!engineEnabled)return;
  ensureOverlay();
  render();

  var message=
    'Found '+proposals.length+
    ' candidates. '+reports.join(' / ')+
    '. Excluded '+skipped+' existing annotations.';

  if(errors.length) {
    message+=' Some engines unavailable: '+errors.join(' | ');
  }

  status(message,errors.length>0);
}

/* ============================================================
   TAGLY DRAWING
   ============================================================ */

function findAdd() {
  var els=document.querySelectorAll(
    'button,[role="button"],.v-btn,i,span'
  );

  for(var i=0;i<els.length;i++) {
    var e=els[i];
    var t=norm(e.textContent).toLowerCase();

    var tip=(
      (e.getAttribute('aria-label')||'')+' '+
      (e.getAttribute('title')||'')
    ).toLowerCase();

    if(
      t==='add'||
      t==='add_box'||
      /add box|add marker|draw box/.test(tip)
    ) {
      return e.closest('button,[role="button"],.v-btn')||e;
    }
  }

  return null;
}

function arm() {
  var b=findAdd();

  if(!b) {
    status('Could not find Add. Press B manually.',true);
    return false;
  }

  try {
    b.click();
    return true;
  } catch(e) {
    status('Could not activate Add.',true);
    return false;
  }
}

function mouse(target,type,x,y,buttons) {
  target.dispatchEvent(new MouseEvent(type,{
    bubbles:true,
    cancelable:true,
    composed:true,
    view:window,
    clientX:x,
    clientY:y,
    button:0,
    buttons:buttons
  }));
}

function pointer(target,type,x,y,buttons) {
  try {
    target.dispatchEvent(new PointerEvent(type,{
      bubbles:true,
      cancelable:true,
      composed:true,
      view:window,
      clientX:x,
      clientY:y,
      pointerId:1,
      pointerType:'mouse',
      isPrimary:true,
      button:0,
      buttons:buttons,
      pressure:buttons?0.5:0
    }));
  } catch(e) {}
}

function dispatch(target,type,x,y,buttons) {
  pointer(target,type,x,y,buttons);

  var map={
    pointerover:'mouseover',
    pointerdown:'mousedown',
    pointermove:'mousemove',
    pointerup:'mouseup'
  };

  if(map[type])mouse(target,map[type],x,y,buttons);
}

function drawBox(box) {
  return new Promise(function(resolve) {
    var g=geometry();

    if(!g) {
      resolve(false);
      return;
    }

    var x1=g.left+box.x*g.sx;
    var y1=g.top+box.y*g.sy;
    var x2=g.left+(box.x+box.w)*g.sx;
    var y2=g.top+(box.y+box.h)*g.sy;

    var target=g.target;

    function move(x,y,b) {
      dispatch(target,'pointermove',x,y,b);
      mouse(document,'mousemove',x,y,b);
      mouse(window,'mousemove',x,y,b);
    }

    function down(x,y) {
      dispatch(target,'pointerover',x,y,0);
      dispatch(target,'pointerdown',x,y,1);
      mouse(document,'mousedown',x,y,1);
      mouse(window,'mousedown',x,y,1);
    }

    function up(x,y) {
      dispatch(target,'pointerup',x,y,0);
      mouse(document,'mouseup',x,y,0);
      mouse(window,'mouseup',x,y,0);
    }

    var steps=12,i=0;

    move(x1,y1,0);

    setTimeout(function() {
      down(x1,y1);

      function next() {
        i++;
        var f=i/steps;

        move(
          x1+(x2-x1)*f,
          y1+(y2-y1)*f,
          1
        );

        if(i<steps) {
          setTimeout(next,18);
        } else {
          setTimeout(function() {
            up(x2,y2);
            setTimeout(function(){resolve(true);},250);
          },40);
        }
      }

      setTimeout(next,40);
    },50);
  });
}

function nextIndex() {
  for(var i=0;i<proposals.length;i++) {
    if(!proposals[i].done)return i;
  }
  return -1;
}

function countDone() {
  return proposals.filter(function(p){return p.done;}).length;
}

function drawNext() {
  if(!engineEnabled){status('Assistant is OFF. Press TAGLY ON.');return;}
  if(busy)return;

  if(!proposals.length) {
    status('Press SCAN first.',true);
    return;
  }

  var index=nextIndex();

  if(index<0) {
    status('All candidates completed. Review and capture corrections.');
    return;
  }

  if(!findArea()) {
    status('Tagly area missing.',true);
    return;
  }

  busy=true;

  var before=markerSnapshot();
  var beforeKeys={};

  before.forEach(function(b) {
    beforeKeys[markerKey(b)]=true;
  });

  status(
    'Drawing candidate '+(index+1)+' of '+proposals.length+'...'
  );

  if(!arm()) {
    busy=false;
    return;
  }

  setTimeout(function() {
    drawBox(proposals[index]).then(function(sent) {
      setTimeout(function() {
        var after=markerSnapshot();

        var added=after.filter(function(b) {
          return !beforeKeys[markerKey(b)];
        });

        busy=false;

        if(sent&&added.length) {
          proposals[index].done=true;

          added.forEach(function(b) {
            rememberMarker(b);
            completedBoxes.push(copyBox(b));
          });

          completedBoxes.push(copyBox(proposals[index]));

          status(
            'Candidate drawn. Adjust and label it, then NEXT. '+
            'Use CAP after corrections or manual grouping.'
          );
        } else {
          status(
            'No new Tagly marker confirmed. Inspect the drawing.',
            true
          );
        }

        render();
      },350);
    });
  },250);
}

/* ============================================================
   CAPTURE MANUAL BOXES AND GROUPING
   ============================================================ */

function boxDifference(a,b) {
  return Math.max(
    Math.abs(a.x-b.x),
    Math.abs(a.y-b.y),
    Math.abs(a.x+a.w-b.x-b.w),
    Math.abs(a.y+a.h-b.y-b.h)
  );
}

function capture() {
  if(!engineEnabled){status('Assistant is OFF. Press TAGLY ON.');return;}
  if(!findArea()) {
    status('No Tagly area.',true);
    return;
  }

  if(!proposals.length) {
    status('SCAN first.',true);
    return;
  }

  var markers=markerSnapshot();

  if(!markers.length) {
    status('No markers to capture.',true);
    return;
  }

  var g=geometry();
  var added=0;
  var grouped=0;
  var newlyCompleted=0;
  var unchanged=0;
  var unmatched=0;

  markers.forEach(function(c) {
    var key=markerKey(c);

    if(!key||knownMarkerKeys[key]) {
      unchanged++;
      return;
    }

    knownMarkerKeys[key]=true;

    var covered=[];

    proposals.forEach(function(p,index) {
      if(annotationCovers(c,p))covered.push(index);
    });

    if(!covered.length) {
      var best=-1,score=0;

      proposals.forEach(function(p,index) {
        var s=iou(c,p);

        if(s>score) {
          score=s;
          best=index;
        }
      });

      if(best>=0&&score>=0.18)covered.push(best);
    }

    completedBoxes.push(copyBox(c));

    if(!covered.length) {
      unmatched++;
      return;
    }

    covered.forEach(function(index) {
      if(!proposals[index].done) {
        proposals[index].done=true;
        newlyCompleted++;
      }
    });

    if(covered.length>1) {
      grouped++;

      groups.push({
        imageKey:currentImageKey,
        corrected:copyBox(c),
        covered:covered.length,
        type:currentTask,
        width:g?g.w:0,
        height:g?g.h:0,
        time:Date.now()
      });

      added++;
      return;
    }

    var original=proposals[covered[0]];

    if(boxDifference(original,c)>=0.75) {
      examples.push({
        imageKey:currentImageKey,
        proposed:copyBox(original),
        corrected:copyBox(c),
        type:currentTask,
        width:g?g.w:0,
        height:g?g.h:0,
        time:Date.now()
      });

      added++;
    } else {
      unchanged++;
    }
  });

  save();
  render();

  status(
    'CAP: '+added+' records; '+grouped+
    ' manual groups; '+newlyCompleted+
    ' candidates completed; '+unchanged+
    ' unchanged; '+unmatched+' unmatched. '+
    'Remaining '+(proposals.length-countDone())+'.'
  );
}

/* ============================================================
   LEARNING
   ============================================================ */

function learn() {
  if(!examples.length) {
    status('No corrections captured yet.',true);
    return;
  }

  var byType={};

  examples.forEach(function(e) {
    (byType[e.type]=byType[e.type]||[]).push(e);
  });

  var report=[];

  Object.keys(byType).forEach(function(type) {
    var a=byType[type];
    var L=[],T=[],R=[],B=[];

    a.forEach(function(e) {
      var p=e.proposed,c=e.corrected;

      if(!p||!c||!p.w||!p.h)return;

      var l=(c.x-p.x)/p.w;
      var t=(c.y-p.y)/p.h;
      var r=(p.x+p.w-c.x-c.w)/p.w;
      var b=(p.y+p.h-c.y-c.h)/p.h;

      if(
        Math.abs(l)>.35||
        Math.abs(t)>.35||
        Math.abs(r)>.35||
        Math.abs(b)>.35
      )return;

      L.push(l);
      T.push(t);
      R.push(r);
      B.push(b);
    });

    function med(v) {
      if(!v.length)return 0;
      v.sort(function(a,b){return a-b;});
      var m=Math.floor(v.length/2);
      return v.length%2?v[m]:(v[m-1]+v[m])/2;
    }

    if(L.length) {
      params[type]={
        l:med(L),
        t:med(T),
        r:med(R),
        b:med(B),
        samples:L.length
      };

      report.push(type+' '+L.length);
    }
  });

  save();

  status(
    report.length
      ?'Learned conservative boundary corrections: '+report.join(', ')+
       '. Three or more examples required for use.'
      :'No usable examples.'
  );
}

/* ============================================================
   EXPORT
   ============================================================ */

function exportData() {
  if(!examples.length&&!groups.length) {
    status('Nothing to export.',true);
    return;
  }

  var lines=[];

  examples.forEach(function(e) {
    lines.push(JSON.stringify({kind:'correction',data:e}));
  });

  groups.forEach(function(e) {
    lines.push(JSON.stringify({kind:'group',data:e}));
  });

  var blob=new Blob(
    [lines.join('\n')],
    {type:'application/x-ndjson'}
  );

  var url=URL.createObjectURL(blob);
  var a=document.createElement('a');

  a.href=url;
  a.download='tagly-vision-training-data.jsonl';

  document.body.appendChild(a);
  a.click();
  a.remove();

  setTimeout(function() {
    URL.revokeObjectURL(url);
  },1500);

  status(
    'Exported '+examples.length+
    ' corrections and '+groups.length+' groups.'
  );
}

/* ============================================================
   ENGINE CONTROLS
   ============================================================ */

function toggleEngine(name) {
  settings[name]=!settings[name];

  status(
    name+' '+(settings[name]?'enabled':'disabled')+
    '. Press SCAN to use the new settings.'
  );

  render();
}

function engineStatus() {
  return {
    COCO: cocoReady?'loaded':'not loaded',
    OCR: ocrReady?'loaded':(ocrError?'error: '+ocrError:'not loaded yet'),
    shapes:settings.useShapes?'enabled':'disabled'
  };
}

/* ============================================================
   DIAGNOSTICS
   ============================================================ */

function recon() {
  findArea();

  var s=surface();
  var g=geometry();
  var state=null;

  try {
    state=area&&area.getState&&area.getState();
  } catch(e) {}

  return {
    version:VERSION,
    areaFound:!!area,
    state:state,
    image:s?{
      width:s.w,
      height:s.h
    }:null,
    geometry:g?{
      left:g.left,
      top:g.top,
      width:g.width,
      height:g.height,
      sx:g.sx,
      sy:g.sy
    }:null,
    engines:engineStatus(),
    settings:settings,
    candidates:proposals.length,
    completed:countDone(),
    remaining:proposals.length-countDone(),
    existingAnnotations:completedBoxes.length,
    corrections:examples.length,
    groups:groups.length,
    learned:params,
    taskMode:currentTask,
    textMode:currentTextMode,
    taskInstructionSource:taskInstructionSource,
    taskInstruction:taskInstructionText,
    ocrError:ocrError,
    ocrBoxRefinement:lastOCRStats,
    lastOCRMode:lastOCRMode,
    enabled:engineEnabled,
    scanRegion:scanRegion?Object.assign({},scanRegion):'full image'
  };
}

/* ============================================================
   VISUAL OVERLAY
   ============================================================ */

function ensureOverlay() {
  if(overlay)return;

  overlay=el(
    'canvas',
    'position:fixed;pointer-events:none;z-index:2147482999;'
  );

  document.body.appendChild(overlay);
  loop();
}

function loop() {
  if(!overlay || !engineEnabled)return;

  var g=geometry();

  if(g) {
    overlay.style.left=g.left+'px';
    overlay.style.top=g.top+'px';

    overlay.width=Math.max(1,Math.round(g.width));
    overlay.height=Math.max(1,Math.round(g.height));

    var c=overlay.getContext('2d');
    c.clearRect(0,0,overlay.width,overlay.height);

    var i=nextIndex();

    if(i>=0) {
      var b=proposals[i];

      c.strokeStyle=COLORS.cyan;
      c.lineWidth=2;
      c.setLineDash([5,3]);

      c.strokeRect(
        b.x*g.sx,
        b.y*g.sy,
        b.w*g.sx,
        b.h*g.sy
      );
    }
  }

  raf=requestAnimationFrame(loop);
}

/* ============================================================
   USER INTERFACE
   ============================================================ */

function render() {
  if(countEl) {
    countEl.textContent=
      'Scan: '+(scanRegion?'selected area':'full image')+
      ' | Candidates: '+proposals.length+
      ' | Done: '+countDone()+
      ' | Left: '+(proposals.length-countDone())+
      ' | Corrections: '+examples.length+
      ' | Groups: '+groups.length+
      ' | AI: '+(cocoReady?'ON':'-')+
      ' | OCR: '+(ocrReady?'ON':'-');
  }
}

function removeSelector() {
  if(selector)selector.remove();
  selector=null;
  selectionRect=null;
  selectingRegion=false;
}

function beginAreaSelection() {
  var g=geometry();
  if(!g) {
    status('Cannot select an area: image geometry unavailable.',true);
    return;
  }

  removeSelector();
  selectingRegion=true;

  selector=el('div',
    'position:fixed;left:'+g.left+'px;top:'+g.top+'px;'+
    'width:'+g.width+'px;height:'+g.height+'px;'+
    'z-index:2147483002;cursor:crosshair;touch-action:none;'+
    'background:rgba(30,190,255,.035);border:1px dashed #4dd6ff;'+
    'box-sizing:border-box;'
  );

  selectionRect=el('div',
    'position:absolute;display:none;border:2px solid #4dd6ff;'+
    'background:rgba(77,214,255,.16);box-sizing:border-box;'+
    'pointer-events:none;'
  );
  selector.appendChild(selectionRect);
  document.body.appendChild(selector);

  var start=null,dragging=false;

  function localPoint(e) {
    var r=selector.getBoundingClientRect();
    return {
      x:clamp(e.clientX-r.left,0,r.width),
      y:clamp(e.clientY-r.top,0,r.height)
    };
  }

  function update(e) {
    if(!dragging||!start)return;
    var q=localPoint(e);
    var left=Math.min(start.x,q.x);
    var top=Math.min(start.y,q.y);
    var width=Math.abs(q.x-start.x);
    var height=Math.abs(q.y-start.y);
    selectionRect.style.display='block';
    selectionRect.style.left=left+'px';
    selectionRect.style.top=top+'px';
    selectionRect.style.width=width+'px';
    selectionRect.style.height=height+'px';
  }

  selector.addEventListener('pointerdown',function(e) {
    if(e.button!==undefined&&e.button!==0)return;
    e.preventDefault();
    start=localPoint(e);
    dragging=true;
    try{selector.setPointerCapture(e.pointerId);}catch(err){}
    update(e);
  });

  selector.addEventListener('pointermove',function(e) {
    if(!dragging)return;
    e.preventDefault();
    update(e);
  });

  selector.addEventListener('pointerup',function(e) {
    if(!dragging)return;
    e.preventDefault();
    update(e);
    var q=localPoint(e);
    var left=Math.min(start.x,q.x);
    var top=Math.min(start.y,q.y);
    var width=Math.abs(q.x-start.x);
    var height=Math.abs(q.y-start.y);

    if(width<8||height<8) {
      removeSelector();
      status('Area too small. Press AREA and drag a larger rectangle.',true);
      return;
    }

    var sx=g.w/g.width;
    var sy=g.h/g.height;
    var currentData=getImageData();
    var imageKey=currentData
      ?imageSignature(currentData.data,currentData.w,currentData.h)
      :'';
    scanRegion={
      x:left*sx,y:top*sy,w:width*sx,h:height*sy,
      imageKey:imageKey
    };

    removeSelector();
    status('Scan area selected. SCAN will inspect only that rectangle. Press FULL to scan the whole image.');
    render();
  });

  selector.addEventListener('pointercancel',function() {
    removeSelector();
    status('Area selection cancelled.');
  });

  status('Drag across the image to select the area to scan.');
}

function clearAreaSelection() {
  scanRegion=null;
  removeSelector();
  status('Full-image scanning restored.');
  render();
}

function buildUI() {
  var old=document.getElementById(PANEL_ID);
  if(old)old.remove();

  panel=el(
    'div',
    'position:fixed;right:12px;bottom:12px;z-index:2147483000;'+
    'background:'+COLORS.surface+';color:'+COLORS.text+';'+
    'border:1px solid #344055;border-radius:12px;padding:7px;'+
    'font:11px Arial;box-shadow:0 5px 20px #0009;max-width:95vw;'
  );

  panel.id=PANEL_ID;

  var head=el(
    'div',
    'font-weight:bold;color:'+COLORS.cyan+';margin-bottom:6px;',
    'TAGLY VISION 1.4.0'
  );

  panel.appendChild(head);

  var row=el(
    'div',
    'display:flex;gap:4px;flex-wrap:wrap;'
  );

  function button(label,fn) {
    var b=el(
      'button',
      'background:#263247;color:#fff;border:0;border-radius:6px;'+
      'padding:6px 8px;font-size:10px;font-weight:bold;',
      label
    );

    b.addEventListener('click',fn);
    row.appendChild(b);
  }

  button('OFF',function(){setEnabled(false);});
  button('AREA',beginAreaSelection);
  button('FULL',clearAreaSelection);
  button('SCAN',scan);
  button('NEXT',drawNext);
  button('ARM',arm);
  button('CAP',capture);
  button('LEARN',learn);
  button('EXP',exportData);

  button('AI',function() {
    toggleEngine('useCOCO');
  });

  button('OCR',function() {
    toggleEngine('useOCR');
    if(settings.useOCR) {
      status('OCR enabled. Loading the OCR engine...');
      // Load the heavy optional OpenCV engine only after OCR is ready.
      // Starting both WASM engines together can freeze low-memory Android tabs.
      loadOCR().then(function(){
        status('OCR engine ready. OpenCV will load only when needed during scanning.');
      }).catch(function(e){
        status('OCR failed to load: '+e.message,true);
      });
    }
  });

  button('SHAPE',function() {
    toggleEngine('useShapes');
  });

  button('{}',function() {
    var s=JSON.stringify(recon(),null,2);

    if(navigator.clipboard&&navigator.clipboard.writeText) {
      navigator.clipboard.writeText(s).then(function() {
        status('Diagnostics copied.');
      }).catch(function(){fallbackCopy(s);});
    } else {
      fallbackCopy(s);
    }
  });

  function fallbackCopy(s) {
    var t=el('textarea');
    t.value=s;
    document.body.appendChild(t);
    t.select();
    document.execCommand('copy');
    t.remove();
    status('Diagnostics copied.');
  }

  button('RESET',function() {
    proposals=[];
    completedBoxes=markerSnapshot();
    knownMarkerKeys={};

    completedBoxes.forEach(rememberMarker);

    if(overlay) {
      overlay.remove();
      overlay=null;
    }

    status('Proposal queue cleared. Tagly boxes preserved.');
    render();
  });

  panel.appendChild(row);

  statusEl=el(
    'div',
    'margin-top:6px;max-width:320px;',
    'Ready.'
  );

  panel.appendChild(statusEl);

  countEl=el(
    'div',
    'color:'+COLORS.muted+';margin-top:4px;',
    ''
  );

  panel.appendChild(countEl);

  dotEl=el(
    'span',
    'display:inline-block;width:7px;height:7px;'+
    'border-radius:50%;background:'+COLORS.cyan+';margin-right:5px;'
  );

  head.insertBefore(dotEl,head.firstChild);
  document.body.appendChild(panel);

  if(!launcher) {
    launcher=el(
      'button',
      'position:fixed;right:12px;bottom:12px;z-index:2147483001;'+
      'display:none;background:#111621;color:#4dd6ff;'+
      'border:1px solid #344055;border-radius:9px;padding:8px 11px;'+
      'font:bold 11px Arial;box-shadow:0 4px 14px #0009;',
      'TAGLY ON'
    );
    launcher.addEventListener('click',function(){setEnabled(true);});
    document.body.appendChild(launcher);
  }
}

function setEnabled(on) {
  engineEnabled=!!on;
  if(panel)panel.style.display=engineEnabled?'block':'none';
  if(launcher)launcher.style.display=engineEnabled?'none':'block';

  if(!engineEnabled) {
    if(raf)cancelAnimationFrame(raf);
    raf=null;
    if(overlay)overlay.style.display='none';
    return false;
  }

  if(overlay) {
    overlay.style.display='block';
    if(!raf)loop();
  }
  status('Assistant ON. Saved corrections and learning are preserved.');
  render();
  return true;
}

/* ============================================================
   CLEANUP / PUBLIC API
   ============================================================ */

function destroy() {
  if(raf)cancelAnimationFrame(raf);
  if(ocrWorker&&typeof ocrWorker.terminate==='function') {
    try { ocrWorker.terminate(); } catch(e) {}
  }
  if(overlay)overlay.remove();
  if(panel)panel.remove();
  if(launcher)launcher.remove();
  removeSelector();

  delete window.TaglyVision;
}

if(!document.body) {
  console.warn('Run after page load.');
  return;
}

load();
findArea();
buildUI();

window.TaglyVision={
  version:VERSION,
  scan:scan,
  drawNext:drawNext,
  arm:arm,
  capture:capture,
  learn:learn,
  exportData:exportData,
  recon:recon,
  destroy:destroy,
  setEnabled:setEnabled,
  show:function(){setEnabled(true);},
  hide:function(){setEnabled(false);},
  selectArea:beginAreaSelection,
  clearArea:clearAreaSelection,

  settings:settings,
  engineStatus:engineStatus,
  loadOCR:loadOCR,
  loadOpenCV:loadOpenCV,
  getTaskInfo:getTaskInfo,

  reset:function() {
    proposals=[];
    completedBoxes=markerSnapshot();
    knownMarkerKeys={};
    completedBoxes.forEach(rememberMarker);
    render();
  },

  getCandidates:function() {
    return proposals.map(function(p) {
      return Object.assign({},p);
    });
  },

  _iou:iou,
  _coverage:coverage,
  _detect:classicalDetect
};

status(
  'Ready. Low-memory responsive OCR profile active. First scan downloads the English model; allow it time to initialize.'
);

render();

console.log('[Tagly Vision '+VERSION+'] Ready. Responsive low-memory OCR, chunked character refinement, optional high-memory OpenCV and existing annotation engines enabled.');

})();
