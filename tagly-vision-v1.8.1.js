/* ============================================================
 TAGLY VISION ASSISTANT v1.8.1 WINDOWS-7 / 4-GB-PC CHARACTER + OBJECT ISOLATION ENGINE
 HYBRID COMPUTER VISION + NEURAL DETECTION + OCR + CONNECTED-COMPONENT GLYPH SEGMENTATION

 v1.8.0 changes (optional YOLOv8n-seg engine added; Shape detector untouched):
 - Tiled full-image scanning (no more global 1100px downscale that erased small letters).
 - Explicit Tesseract page-segmentation modes (6/7/11/13/10) chosen per tile, with retry.
 - Active lightweight CV worker: Sauvola/Otsu binarization, connected components,
   line bands, dot/diacritic merge, projection-profile splitting of touching glyphs.
 - Missed-character recovery (PSM 10 re-OCR of unmatched ink components).
 - Tight native-resolution boundaries for every character; natural overlap preserved.
 - Active contrast-variant retry (was dead code), reading order preserved.
 - Source-aware learning (backward compatible with saved taglyVisionStoreV1 data).
 - YOLOv8n-seg ONNX engine: semantic COCO-class recognition + instance masks.
 - Model weights are downloaded once and stored in IndexedDB; refreshes reuse cache.
 - ONNX inference runs in a dedicated Web Worker using single-threaded WASM.
 - Object Size and Isolation Guard: rejects whole-image/oversized proposals,
   detects parent boxes swallowing multiple smaller candidates, and applies
   explicit task-category filters to supported COCO labels when unambiguous.
 - Instruction-aware filtering is conservative: it never invents target classes.
 - SCAN becomes STOP while scanning; cooperative cancel; time-budgeted yielding.
 - Shape detection (classicalDetect), COCO, AREA/FULL, SCAN/NEXT/ARM/CAP/LEARN/EXP,
   drawing, annotation exclusion and saved data: preserved.

 Engines:
 1. COCO-SSD / TensorFlow.js object recognition
 2. YOLOv8n-seg / ONNX Runtime Web instance segmentation (optional SEG)
 3. Tesseract.js OCR
 4. Foreground extraction (Shape - unchanged)
 5. Adaptive grayscale / connected components
 6. Multi-engine fusion and duplicate suppression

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

var VERSION='1.8.1';
var STORE_KEY='taglyVisionStoreV1';
var PANEL_ID='tagly-vision-v1';

var area,sr,cont,overlay,raf,panel,launcher,selector,selectionRect;
var statusEl,countEl,dotEl,scanBtn;
var proposals=[];
var completedBoxes=[];
var knownMarkerKeys={};
var examples=[],groups=[],params={};

var busy=false;
var scanning=false;
var scanCancelled=false;
var scanProgress='';
var engineEnabled=true;
var currentTextMode='objects';
var lastOCRMode='objects';
var scanRegion=null;
var selectingRegion=false;
var modelsBusy=false;
var cocoModel=null;
var segWorker=null,segWorkerUrl=null,segWorkerReady=false,segLoadPromise=null;
var segWorkerPending=null,segError='',segCacheState='not checked';
var instanceDestroyed=false;
var ocrWorker=null;
var ocrPromise=null;
var ocrError='';
var ocrReady=false;
var cvReady=false;
var cvPromise=null;
var cvError='';
var lastCVStats={used:0,failed:0,segmented:0};
var lastOCRStats={symbols:0,refined:0,unrefined:0,overlap:0};
var lastOCRRun=false;
var lastOCRCount=0;
var lastOCRTaskMode='';
var taskInstructionSource='';
var taskInstructionText='';
var cocoReady=false;
var currentImageKey='';
var currentTask='objects';
var lastImageSize=null;

var cvWorker=null,cvWorkerUrl=null,cvJobSeq=0,cvJobs={};
var ocrChain=Promise.resolve();
var lastEngineStats={tiles:0,psm:'',recovered:0,split:0,cv:0,unrefined:0,ms:0,cancelled:false,cvAvailable:true};

var settings={
  useCOCO:true,
  useOCR:true,
  useShapes:true,
  useSegmentation:false,
  minCOCOScore:0.30,
  minOCRConfidence:40,
  maxCandidates:180,
  duplicateIoU:0.68,
  groupCoverage:0.78,
  objectMaxAreaRatio:0.14,
  objectMaxWidthRatio:0.68,
  objectMaxHeightRatio:0.68
};

/* Remember only the optional SEG on/off choice. Model weights themselves
   live separately in IndexedDB and are never re-downloaded on normal refresh. */
try {
  settings.useSegmentation=localStorage.getItem('taglySegEnabledV1')==='1';
} catch(e) {}

var OCR_CFG={
  tileSize:1024,
  tileOverlap:64,
  maxTiles:24,
  targetCharH:40,
  maxRecDim:1600,
  maxScale:3,
  minScale:0.5,
  minConf:40,
  recoverConf:25,
  recoverPerTile:12,
  maxChars:600,
  budgetMs:24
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

function setProgress(s) {
  scanProgress=s||'';
  status(s);
  render();
}

function yieldNow() {
  return new Promise(function(r){setTimeout(r,0);});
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

  if(!raw&&!hints.length) {
    var selectors=[
      '[class*="instruction" i]','[id*="instruction" i]',
      '[data-testid*="instruction" i]','[class*="prompt" i]',
      '[id*="prompt" i]','[data-testid*="prompt" i]',
      '[class*="task-description" i]','[class*="task-instruction" i]',
      '[aria-label*="instruction" i]','[aria-label*="task" i]',
      '[aria-label*="image" i]'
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

  if(!raw) {
    try {
      var body=String(document.body&&document.body.innerText||'');
      var sentences=body.split(/(?<=[.!?])\s+|\n+/);
      var matches=sentences.map(norm).filter(function(line) {
        return line.length>=8&&line.length<=500&&
          /\b(box|bounding|annotat|draw|mark|label|select|identify|find|outline|surround)\w*\b/i.test(line)&&
          /\b(text|writing|printed|handwritten|letters?|characters?|words?|digits?|numbers?|numeric|numerals?|alphanumeric|objects?|shapes?)\b/i.test(line);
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

/* ============================================================
   OBJECT SIZE + ISOLATION GUARD (separate from classicalDetect)
   This layer filters proposals after detection/fusion. It does not
   modify the existing Shape detector or its pixel algorithms.
   ============================================================ */

var COCO_TASK_CLASSES=[
  'person','bicycle','car','motorcycle','airplane','bus','train','truck',
  'boat','traffic light','fire hydrant','stop sign','parking meter','bench',
  'bird','cat','dog','horse','sheep','cow','elephant','bear','zebra','giraffe',
  'backpack','umbrella','handbag','tie','suitcase','frisbee','skis','snowboard',
  'sports ball','kite','baseball bat','baseball glove','skateboard','surfboard',
  'tennis racket','bottle','wine glass','cup','fork','knife','spoon','bowl',
  'banana','apple','sandwich','orange','broccoli','carrot','hot dog','pizza',
  'donut','cake','chair','couch','potted plant','bed','dining table','toilet',
  'tv','laptop','mouse','remote','keyboard','cell phone','microwave','oven',
  'toaster','sink','refrigerator','book','clock','vase','scissors','teddy bear',
  'hair drier','toothbrush'
];

function instructionClassRules(info) {
  var t=String(info&&info.instruction||'').toLowerCase();
  var include=[],exclude=[];
  if(!t)return {include:include,exclude:exclude};
  COCO_TASK_CLASSES.forEach(function(label) {
    var escaped=label.replace(/[.*+?^${}()|[\]\\]/g,'\\$&').replace(/\s+/g,'\\s+');
    var noun=new RegExp('\\b'+escaped+'\\b','i');
    if(!noun.test(t))return;
    var before=t.slice(Math.max(0,t.search(noun)-55),t.search(noun));
    if(/\b(ignore|exclude|skip|do not box|dont box|don't box|leave out|not include)\b[^.!?]{0,45}$/i.test(before)) {
      exclude.push(label);
    } else if(/\b(box|annotate|label|mark|identify|find|select|each|every|all|objects?)\b[^.!?]{0,55}$/i.test(before)) {
      include.push(label);
    }
  });
  return {include:include,exclude:exclude};
}

function objectGuard(boxes,imageW,imageH,info) {
  if(!imageW||!imageH)return {boxes:boxes,stats:{rejectedSize:0,rejectedParent:0,rejectedClass:0}};
  var rules=instructionClassRules(info);
  var stats={rejectedSize:0,rejectedParent:0,rejectedClass:0};
  var candidates=boxes.filter(validBox);
  var kept=[];

  candidates.forEach(function(p) {
    var src=String(p.source||'');
    if(src.indexOf('OCR-CHAR')===0||src.indexOf('OCR-WORD')===0) {
      kept.push(p);return;
    }
    var areaRatio=(p.w*p.h)/(imageW*imageH);
    var wr=p.w/imageW,hr=p.h/imageH;
    if(areaRatio>settings.objectMaxAreaRatio||
       wr>settings.objectMaxWidthRatio||hr>settings.objectMaxHeightRatio||
       (wr>0.52&&hr>0.52)) {
      stats.rejectedSize++;return;
    }
    if((src==='COCO'||src==='SEG')&&rules.exclude.indexOf(String(p.label||'').toLowerCase())>=0) {
      stats.rejectedClass++;return;
    }
    if((src==='COCO'||src==='SEG')&&rules.include.length&&
       rules.include.indexOf(String(p.label||'').toLowerCase())<0) {
      stats.rejectedClass++;return;
    }
    kept.push(p);
  });

  // Reject a large parent proposal when it encloses at least two smaller,
  // independent candidates. Keep the smaller individual candidates instead.
  var rejected={};
  for(var i=0;i<kept.length;i++) {
    var parent=kept[i];
    if(String(parent.source||'').indexOf('OCR-')===0)continue;
    var children=[];
    for(var j=0;j<kept.length;j++) {
      if(i===j)continue;
      var child=kept[j];
      if(String(child.source||'').indexOf('OCR-')===0)continue;
      var ca=child.w*child.h,pa=parent.w*parent.h;
      if(ca>=pa*0.48)continue;
      var cx=child.x+child.w/2,cy=child.y+child.h/2;
      if(cx>=parent.x&&cx<=parent.x+parent.w&&cy>=parent.y&&cy<=parent.y+parent.h)children.push(child);
    }
    if(children.length>=2) {
      var distinct=[];
      children.forEach(function(c) {
        if(!distinct.some(function(d){return iou(c,d)>0.72;}))distinct.push(c);
      });
      if(distinct.length>=2)rejected[i]=true;
    }
  }
  var result=[];
  kept.forEach(function(p,i){if(rejected[i])stats.rejectedParent++;else result.push(p);});
  result.sort(function(a,b){return a.y-b.y||a.x-b.x;});
  return {boxes:result,stats:stats,rules:rules};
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
   OPTIONAL INSTANCE SEGMENTATION ENGINE
   YOLOv8n-seg (COCO 80 classes) + ONNX Runtime Web WASM.
   The model is cached in IndexedDB; inference runs in a Web Worker.
   This is independent of classicalDetect() and the OCR pipeline.
   ============================================================ */

var SEG_MODEL_URL='https://huggingface.co/unileon-robotics/YOLO8-ONNX/resolve/main/yolov8n-seg.onnx?download=true';
var SEG_MODEL_KEY='yolov8n-seg-480x640-v1';
var SEG_DB_NAME='taglyVisionModelCacheV1';
var SEG_DB_STORE='models';
var SEG_ORT_VERSION='1.17.3';

function openSegDB() {
  return new Promise(function(resolve,reject) {
    if(!window.indexedDB){reject(new Error('IndexedDB is unavailable'));return;}
    var req=indexedDB.open(SEG_DB_NAME,1);
    req.onupgradeneeded=function(){
      var db=req.result;
      if(!db.objectStoreNames.contains(SEG_DB_STORE))db.createObjectStore(SEG_DB_STORE);
    };
    req.onsuccess=function(){resolve(req.result);};
    req.onerror=function(){reject(req.error||new Error('Could not open model cache'));};
  });
}

async function readSegModelCache() {
  var db=await openSegDB();
  try {
    return await new Promise(function(resolve,reject) {
      var tx=db.transaction(SEG_DB_STORE,'readonly');
      var req=tx.objectStore(SEG_DB_STORE).get(SEG_MODEL_KEY);
      req.onsuccess=function(){resolve(req.result||null);};
      req.onerror=function(){reject(req.error||new Error('Model cache read failed'));};
    });
  } finally { try{db.close();}catch(e){} }
}

async function writeSegModelCache(buffer) {
  var db=await openSegDB();
  try {
    await new Promise(function(resolve,reject) {
      var tx=db.transaction(SEG_DB_STORE,'readwrite');
      tx.objectStore(SEG_DB_STORE).put(buffer,SEG_MODEL_KEY);
      tx.oncomplete=function(){resolve();};
      tx.onerror=function(){reject(tx.error||new Error('Model cache write failed'));};
      tx.onabort=function(){reject(tx.error||new Error('Model cache write aborted'));};
    });
  } finally { try{db.close();}catch(e){} }
}

async function getSegModelBytes() {
  var cached=null;
  try { cached=await readSegModelCache(); } catch(e) { segCacheState='cache unavailable'; }
  if(cached&&cached.byteLength>5000000) {
    segCacheState='cached in IndexedDB';
    return cached.slice(0);
  }
  segCacheState='downloading model';
  status('First-time SEG setup: downloading the 14 MB instance-segmentation model...');
  var response=await fetch(SEG_MODEL_URL,{method:'GET',mode:'cors',cache:'force-cache'});
  if(!response.ok)throw new Error('Model download failed (HTTP '+response.status+')');
  var buffer=await response.arrayBuffer();
  if(buffer.byteLength<5000000)throw new Error('Downloaded model is incomplete');
  try {
    await writeSegModelCache(buffer.slice(0));
    segCacheState='saved in IndexedDB';
    try {
      if(navigator.storage&&navigator.storage.persist)navigator.storage.persist().catch(function(){});
    } catch(e) {}
  } catch(e) {
    segCacheState='loaded, but browser could not save cache';
  }
  return buffer;
}

function segmentationWorkerMain() {
  'use strict';
  var ortApi=null,session=null,labels=[
    'person','bicycle','car','motorcycle','airplane','bus','train','truck','boat','traffic light','fire hydrant','stop sign','parking meter','bench','bird','cat','dog','horse','sheep','cow','elephant','bear','zebra','giraffe','backpack','umbrella','handbag','tie','suitcase','frisbee','skis','snowboard','sports ball','kite','baseball bat','baseball glove','skateboard','surfboard','tennis racket','bottle','wine glass','cup','fork','knife','spoon','bowl','banana','apple','sandwich','orange','broccoli','carrot','hot dog','pizza','donut','cake','chair','couch','potted plant','bed','dining table','toilet','tv','laptop','mouse','remote','keyboard','cell phone','microwave','oven','toaster','sink','refrigerator','book','clock','vase','scissors','teddy bear','hair drier','toothbrush'
  ];
  function fail(id,msg){self.postMessage({type:'error',id:id,message:String(msg||'Segmentation worker error')});}
  function iou(a,b){
    var x1=Math.max(a.x1,b.x1),y1=Math.max(a.y1,b.y1),x2=Math.min(a.x2,b.x2),y2=Math.min(a.y2,b.y2);
    var inter=Math.max(0,x2-x1)*Math.max(0,y2-y1);
    var aa=Math.max(0,a.x2-a.x1)*Math.max(0,a.y2-a.y1),bb=Math.max(0,b.x2-b.x1)*Math.max(0,b.y2-b.y1);
    return inter/(aa+bb-inter+1e-9);
  }
  async function initialize(modelBuffer) {
    importScripts('https://cdn.jsdelivr.net/npm/onnxruntime-web@1.17.3/dist/ort.min.js');
    ortApi=self.ort;
    if(!ortApi)throw new Error('ONNX Runtime Web did not load');
    ortApi.env.wasm.wasmPaths='https://cdn.jsdelivr.net/npm/onnxruntime-web@1.17.3/dist/';
    ortApi.env.wasm.numThreads=1;
    ortApi.env.wasm.proxy=false;
    session=await ortApi.InferenceSession.create(new Uint8Array(modelBuffer),{
      executionProviders:['wasm'],graphOptimizationLevel:'all',intraOpNumThreads:1,interOpNumThreads:1
    });
    self.postMessage({type:'ready'});
  }
  function preprocess(rgba,w,h) {
    var W=640,H=480,scale=Math.min(W/w,H/h),rw=Math.max(1,Math.round(w*scale)),rh=Math.max(1,Math.round(h*scale));
    var px=Math.round((W-rw)/2),py=Math.round((H-rh)/2),plane=W*H,input=new Float32Array(3*plane),pad=114/255;
    input.fill(pad);
    for(var y=0;y<rh;y++){
      var sy=Math.min(h-1,Math.max(0,Math.floor(y/scale)));
      for(var x=0;x<rw;x++){
        var sx=Math.min(w-1,Math.max(0,Math.floor(x/scale))),src=(sy*w+sx)*4,dst=(y+py)*W+(x+px);
        input[dst]=rgba[src]/255;
        input[plane+dst]=rgba[src+1]/255;
        input[2*plane+dst]=rgba[src+2]/255;
      }
    }
    return {input:input,scale:scale,padX:px,padY:py};
  }
  function decode(outputs,w,h,prep) {
    var pred=outputs[session.outputNames[0]].data,proto=outputs[session.outputNames[1]].data;
    var anchors=6300,channels=116,protoW=160,protoH=120,protoArea=protoW*protoH;
    if(!pred||pred.length<channels*anchors||!proto||proto.length<32*protoArea)throw new Error('Unexpected YOLO segmentation output shape');
    var candidates=[];
    for(var i=0;i<anchors;i++){
      var score=0,cls=-1;
      for(var c=0;c<80;c++){
        var v=pred[(4+c)*anchors+i];
        if(v>score){score=v;cls=c;}
      }
      if(score<0.28||cls<0)continue;
      var cx=pred[i],cy=pred[anchors+i],bw=pred[2*anchors+i],bh=pred[3*anchors+i];
      if(!isFinite(cx)||!isFinite(cy)||!isFinite(bw)||!isFinite(bh)||bw<2||bh<2)continue;
      candidates.push({x1:Math.max(0,cx-bw/2),y1:Math.max(0,cy-bh/2),x2:Math.min(640,cx+bw/2),y2:Math.min(480,cy+bh/2),score:score,cls:cls,anchor:i});
    }
    candidates.sort(function(a,b){return b.score-a.score;});
    var selected=[];
    for(var n=0;n<candidates.length&&selected.length<24;n++){
      var cand=candidates[n],suppressed=false;
      for(var j=0;j<selected.length;j++){
        if(selected[j].cls===cand.cls&&iou(selected[j],cand)>0.55){suppressed=true;break;}
      }
      if(!suppressed)selected.push(cand);
    }
    var result=[];
    for(var k=0;k<selected.length;k++){
      var b=selected[k],minX=protoW,minY=protoH,maxX=-1,maxY=-1;
      for(var yy=0;yy<protoH;yy++){
        var iy=(yy+0.5)*4;
        if(iy<b.y1||iy>b.y2)continue;
        for(var xx=0;xx<protoW;xx++){
          var ix=(xx+0.5)*4;
          if(ix<b.x1||ix>b.x2)continue;
          var sum=0;
          for(var m=0;m<32;m++)sum+=pred[(84+m)*anchors+b.anchor]*proto[m*protoArea+yy*protoW+xx];
          if(sum>0){if(xx<minX)minX=xx;if(xx>maxX)maxX=xx;if(yy<minY)minY=yy;if(yy>maxY)maxY=yy;}
        }
      }
      var x1=b.x1,y1=b.y1,x2=b.x2,y2=b.y2;
      if(maxX>=minX&&maxY>=minY){x1=minX*4;y1=minY*4;x2=(maxX+1)*4;y2=(maxY+1)*4;}
      var ox1=(x1-prep.padX)/prep.scale,oy1=(y1-prep.padY)/prep.scale;
      var ox2=(x2-prep.padX)/prep.scale,oy2=(y2-prep.padY)/prep.scale;
      ox1=Math.max(0,Math.min(w,ox1));oy1=Math.max(0,Math.min(h,oy1));
      ox2=Math.max(0,Math.min(w,ox2));oy2=Math.max(0,Math.min(h,oy2));
      if(ox2-ox1>=3&&oy2-oy1>=3)result.push({x:ox1,y:oy1,w:ox2-ox1,h:oy2-oy1,score:b.score,label:labels[b.cls]||'object',source:'SEG'});
    }
    return result;
  }
  self.onmessage=function(ev){
    var d=ev.data||{};
    if(d.type==='init'){
      initialize(d.model).catch(function(e){fail('init',e&&e.message||e);});
      return;
    }
    if(d.type==='detect'){
      (async function(){
        try{
          if(!session)throw new Error('Segmentation model is not initialized');
          var rgba=new Uint8ClampedArray(d.pixels),prep=preprocess(rgba,d.width,d.height);
          var tensor=new ortApi.Tensor('float32',prep.input,[1,3,480,640]);
          var feeds={};feeds[session.inputNames[0]]=tensor;
          var outputs=await session.run(feeds);
          var arr=[];for(var q=0;q<session.outputNames.length;q++)arr.push(outputs[session.outputNames[q]]);
          var decoded={};for(var z=0;z<session.outputNames.length;z++)decoded[session.outputNames[z]]=arr[z];
          var boxes=decode(decoded,d.width,d.height,prep);
          self.postMessage({type:'result',id:d.id,boxes:boxes});
        }catch(e){fail(d.id,e&&e.message||e);}
      })();
    }
  };
}

function createSegWorker() {
  if(segWorker)return segWorker;
  if(!window.Worker||!window.Blob||!window.URL||!URL.createObjectURL)throw new Error('Web Workers are unavailable on this page');
  var blob=new Blob(['('+segmentationWorkerMain.toString()+')()'],{type:'application/javascript'});
  segWorkerUrl=URL.createObjectURL(blob);
  segWorker=new Worker(segWorkerUrl);
  segWorker.onmessage=function(ev){
    var d=ev.data||{};
    if(d.type==='ready'){
      segWorkerReady=true;segError='';
      if(segWorkerPending&&segWorkerPending.kind==='init'){var readyPending=segWorkerPending;segWorkerPending=null;if(readyPending.timer)clearTimeout(readyPending.timer);readyPending.resolve(true);}
    } else if(d.type==='result'||d.type==='error'){
      if(segWorkerPending&&segWorkerPending.id===d.id){
        var p=segWorkerPending;segWorkerPending=null;if(p.timer)clearTimeout(p.timer);
        if(d.type==='result')p.resolve(d.boxes||[]);
        else p.reject(new Error(d.message||'Segmentation failed'));
      } else if(d.id==='init'&&segWorkerPending&&segWorkerPending.kind==='init'){
        var ip=segWorkerPending;segWorkerPending=null;if(ip.timer)clearTimeout(ip.timer);ip.reject(new Error(d.message||'Segmentation initialization failed'));
      }
    }
  };
  segWorker.onerror=function(e){
    segError='Segmentation worker failed: '+(e.message||'unknown error');
    if(segWorkerPending){var p=segWorkerPending;segWorkerPending=null;if(p.timer)clearTimeout(p.timer);p.reject(new Error(segError));}
    segWorkerReady=false;
    try{if(segWorker)segWorker.terminate();}catch(x){}
    segWorker=null;
  };
  return segWorker;
}

async function loadSegmentation() {
  if(segWorkerReady)return true;
  if(segLoadPromise)return segLoadPromise;
  segError='';
  segLoadPromise=(async function(){
    var bytes=await getSegModelBytes();
    if(instanceDestroyed)throw new Error('Tagly was closed before model initialization');
    var worker=createSegWorker();
    await new Promise(function(resolve,reject){
      var timer=setTimeout(function(){if(segWorkerPending&&segWorkerPending.kind==='init'){segWorkerPending=null;reject(new Error('Segmentation model initialization timed out'));}},90000);
      segWorkerPending={kind:'init',resolve:resolve,reject:reject,timer:timer};
      worker.postMessage({type:'init',model:bytes},[bytes]);
    });
    return true;
  })();
  try { return await segLoadPromise; }
  catch(e){
    segError=e.message||String(e);
    try{if(segWorker)segWorker.terminate();}catch(x){}
    segWorker=null;segWorkerReady=false;
    if(segWorkerUrl){try{URL.revokeObjectURL(segWorkerUrl);}catch(x){}segWorkerUrl=null;}
    throw e;
  } finally {segLoadPromise=null;}
}

var segJobCounter=0;
async function segmentationDetect(imageData,w,h) {
  await loadSegmentation();
  if(!segWorkerReady||!segWorker)throw new Error('Segmentation worker is not ready');
  var pixels=new Uint8ClampedArray(imageData).buffer;
  var id=++segJobCounter;
  return new Promise(function(resolve,reject){
    var timer=setTimeout(function(){if(segWorkerPending&&segWorkerPending.id===id){segWorkerPending=null;try{if(segWorker)segWorker.terminate();}catch(e){}segWorker=null;segWorkerReady=false;if(segWorkerUrl){try{URL.revokeObjectURL(segWorkerUrl);}catch(e){}segWorkerUrl=null;}reject(new Error('Segmentation inference timed out; worker reset'));}},90000);
    segWorkerPending={kind:'detect',id:id,resolve:resolve,reject:reject,timer:timer};
    segWorker.postMessage({type:'detect',id:id,width:w,height:h,pixels:pixels},[pixels]);
  });
}

/* OpenCV loader kept for public-API compatibility. The default character
   pipeline uses the lightweight built-in CV worker instead, so the heavy
   multi-MB OpenCV build is never downloaded unless explicitly requested. */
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
            status('OCR: preparing English recognition model...'+pct+' (first start may take 1-3 minutes on 4 GB RAM)');
          } else if(m.status==='recognizing text') {
            if(!scanning)status('OCR: recognizing characters...'+pct);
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

/* Serialize all Tesseract parameter changes + recognize calls so a single
   reused worker is never driven concurrently. */
function ocrCall(fn) {
  var p=ocrChain.then(function(){return loadOCR();}).then(function(w){return fn(w);});
  ocrChain=p.catch(function(){});
  return p;
}

/* ============================================================
   CLASSICAL COMPUTER VISION  (SHAPE DETECTOR - UNCHANGED)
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
   NEURAL OBJECT DETECTION  (UNCHANGED)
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
   LIGHTWEIGHT CV ANALYSIS (runs in a dedicated worker)
   Self-contained pure function: binarize, connected components,
   line bands, dot/diacritic merge, char metrics, split profiles.
   ============================================================ */

function analyzeTilePixels(rgba,w,h) {
  var n=w*h;
  var gray=new Uint8Array(n);
  var hist=new Array(256).fill(0);
  var i,x,y;
  for(i=0;i<n;i++){
    var q=i*4;
    var g=(rgba[q]*299+rgba[q+1]*587+rgba[q+2]*114)/1000|0;
    gray[i]=g;hist[g]++;
  }

  function otsuThreshold(){
    var total=n,sum=0,t;
    for(t=0;t<256;t++)sum+=t*hist[t];
    var sb=0,wb=0,best=-1,th=127;
    for(t=0;t<256;t++){
      wb+=hist[t];if(!wb)continue;
      var wf=total-wb;if(!wf)break;
      sb+=t*hist[t];
      var d=sb/wb-(sum-sb)/wf;
      var sc=wb*wf*d*d;
      if(sc>best){best=sc;th=t;}
    }
    return th;
  }

  function cc(mask,minArea){
    var seen=new Uint8Array(n);
    var comps=[];
    var stack=new Int32Array(n);
    for(var s=0;s<n;s++){
      if(!mask[s]||seen[s])continue;
      var sp=0;stack[sp++]=s;seen[s]=1;
      var x0=w,y0=h,x1=0,y1=0,area=0;
      while(sp>0){
        var p=stack[--sp];
        var px=p%w,py=(p/w)|0;
        area++;
        if(px<x0)x0=px;if(px>x1)x1=px;
        if(py<y0)y0=py;if(py>y1)y1=py;
        for(var dy=-1;dy<=1;dy++){
          var ny=py+dy;if(ny<0||ny>=h)continue;
          for(var dx=-1;dx<=1;dx++){
            if(!dx&&!dy)continue;
            var nx=px+dx;if(nx<0||nx>=w)continue;
            var np=ny*w+nx;
            if(mask[np]&&!seen[np]){seen[np]=1;stack[sp++]=np;}
          }
        }
      }
      if(area>=minArea&&x1>=x0&&y1>=y0){
        comps.push({x:x0,y:y0,w:x1-x0+1,h:y1-y0+1,area:area});
      }
    }
    return comps;
  }

  var T=otsuThreshold();
  var dark=0;for(i=0;i<n;i++)if(gray[i]<T)dark++;
  var darkInk=dark<=n/2;

  var minArea=Math.max(4,Math.round(n*0.00002));
  var otsuMask=new Uint8Array(n);
  for(i=0;i<n;i++)otsuMask[i]=darkInk?(gray[i]<T?1:0):(gray[i]>T?1:0);
  var rough=cc(otsuMask,minArea);
  var rh=[];
  for(i=0;i<rough.length;i++){var c=rough[i];if(c.h>=4&&c.h<=h*0.5&&c.area>=minArea)rh.push(c.h);}
  rh.sort(function(a,b){return a-b;});
  var charH0=rh.length?rh[rh.length>>1]:Math.max(10,Math.round(h*0.06));

  var r=Math.round(charH0*0.9);
  if(!r||r<7)r=7;if(r>31)r=31;if(r%2===0)r++;

  function sauvola(invert){
    var W=w+1,H=h+1;
    var sum=new Float64Array(W*H);
    var sq=new Float64Array(W*H);
    for(var yy=0;yy<h;yy++){
      var rs=0,rs2=0;
      for(var xx=0;xx<w;xx++){
        var gv=gray[yy*w+xx];
        if(invert)gv=255-gv;
        rs+=gv;rs2+=gv*gv;
        var idx=(yy+1)*W+(xx+1);
        sum[idx]=sum[idx-W]+rs;
        sq[idx]=sq[idx-W]+rs2;
      }
    }
    var mask=new Uint8Array(n);
    var ink=0;
    var k=0.2,R=128;
    for(var y2=0;y2<h;y2++){
      var ya=Math.max(0,y2-r),yb=Math.min(h-1,y2+r);
      for(var x2=0;x2<w;x2++){
        var xa=Math.max(0,x2-r),xb=Math.min(w-1,x2+r);
        var A=ya*W+xa,B=ya*W+(xb+1),C=(yb+1)*W+xa,D=(yb+1)*W+(xb+1);
        var cnt=(yb-ya+1)*(xb-xa+1);
        var s=sum[D]-sum[B]-sum[C]+sum[A];
        var s2=sq[D]-sq[B]-sq[C]+sq[A];
        var mean=s/cnt;
        var varr=s2/cnt-mean*mean;if(varr<0)varr=0;
        var sd=Math.sqrt(varr);
        var t=mean*(1+k*(sd/R-1));
        var gv2=gray[y2*w+x2];if(invert)gv2=255-gv2;
        if(gv2<t){mask[y2*w+x2]=1;ink++;}
      }
    }
    return {mask:mask,ink:ink};
  }

  // Choose polarity: primary = Otsu minority side; fallback if ink extreme.
  var primary=sauvola(darkInk?false:true);
  var chosen=primary;
  var frac=primary.ink/n;
  if(frac<0.002||frac>0.45){
    var alt=sauvola(darkInk?true:false);
    var af=alt.ink/n;
    if(af>=0.002&&af<=0.45)chosen=alt;
  }
  var mask=chosen.mask;

  var comps=cc(mask,minArea);

  // Filter implausible blobs; keep dots for merging.
  var kept=[];
  for(i=0;i<comps.length;i++){
    var c=comps[i];
    c.fill=c.area/(c.w*c.h);
    if(c.h>h*0.7||c.w>w*0.92)continue;
    if(c.area>n*0.2)continue;
    if(c.w>=2&&c.h>=2)kept.push(c);
    else if(c.area>=3&&c.h>=1&&c.w>=1)kept.push(c);
  }

  // Estimate char height/width from normal-sized comps.
  var hs=[],ws=[];
  for(i=0;i<kept.length;i++){
    var cc2=kept[i];
    if(cc2.h>=5&&cc2.h<=h*0.5){hs.push(cc2.h);}
    var asp=cc2.w/cc2.h;
    if(cc2.h>=5&&asp>=0.25&&asp<=1.6){ws.push(cc2.w);}
  }
  hs.sort(function(a,b){return a-b;});
  ws.sort(function(a,b){return a-b;});
  var charH=hs.length?hs[hs.length>>1]:charH0;
  var charW=ws.length?ws[ws.length>>1]:Math.round(charH*0.6);

  // Merge small dots/diacritics into a vertically aligned parent glyph.
  kept.sort(function(a,b){return b.area-a.area;});
  var used={};
  var merged=[];
  for(i=0;i<kept.length;i++){
    if(used[i])continue;
    var main=kept[i];
    var bx0=main.x,by0=main.y,bx1=main.x+main.w,by1=main.y+main.h;
    for(var j=i+1;j<kept.length;j++){
      if(used[j])continue;
      var d=kept[j];
      if(d.area>main.area*0.4||d.h>main.h*0.6)continue;
      var mcx=main.x+main.w/2,dcx=d.x+d.w/2;
      var xNear=Math.abs(dcx-mcx)<=Math.max(2,main.w*0.65);
      var gap=Math.max(0,Math.max(main.y-(d.y+d.h),d.y-(main.y+main.h)));
      if(xNear&&gap<=Math.max(3,main.h*0.7)){
        used[j]=true;
        if(d.x<bx0)bx0=d.x;if(d.y<by0)by0=d.y;
        if(d.x+d.w>bx1)bx1=d.x+d.w;if(d.y+d.h>by1)by1=d.y+d.h;
      }
    }
    merged.push({x:bx0,y:by0,w:bx1-bx0,h:by1-by0,area:main.area,fill:main.fill});
  }

  // Line clustering by vertical center.
  var order=merged.map(function(c,idx){return idx;});
  order.sort(function(a,b){return (merged[a].y+merged[a].h/2)-(merged[b].y+merged[b].h/2);});
  var lines=[];
  var tol=Math.max(3,charH*0.6);
  for(i=0;i<order.length;i++){
    var ci=order[i];var cc3=merged[ci];
    var cy=cc3.y+cc3.h/2;
    var placed=false;
    for(var li=0;li<lines.length;li++){
      if(Math.abs(cy-lines[li].cy)<=tol){
        lines[li].idx.push(ci);
        var s=0;for(var q2=0;q2<lines[li].idx.length;q2++){var mm=merged[lines[li].idx[q2]];s+=mm.y+mm.h/2;}
        lines[li].cy=s/lines[li].idx.length;
        placed=true;break;
      }
    }
    if(!placed)lines.push({cy:cy,idx:[ci]});
  }
  for(i=0;i<lines.length;i++){
    var L=lines[i];var y0=1e9,y1=-1e9;
    for(var j2=0;j2<L.idx.length;j2++){var mc=merged[L.idx[j2]];if(mc.y<y0)y0=mc.y;if(mc.y+mc.h>y1)y1=mc.y+mc.h;}
    L.y0=y0;L.y1=y1;
    L.idx.sort(function(a,b){return merged[a].x-merged[b].x;});
  }

  // Column profiles for wide components (touching-glyph split candidates).
  for(i=0;i<merged.length;i++){
    var mc2=merged[i];
    if(charW>0&&mc2.w>charW*1.4&&mc2.w>=8){
      var prof=new Array(mc2.w).fill(0);
      for(var yy2=mc2.y;yy2<mc2.y+mc2.h;yy2++){
        for(var xx2=mc2.x;xx2<mc2.x+mc2.w;xx2++){
          if(mask[yy2*w+xx2])prof[xx2-mc2.x]++;
        }
      }
      mc2.profile=prof;
    }
  }

  return {
    comps:merged,
    lines:lines.map(function(L){return {cy:L.cy,y0:L.y0,y1:L.y1,idx:L.idx};}),
    charH:charH,
    charW:charW,
    inkFrac:chosen.ink/n,
    components:merged.length
  };
}

function cvWorkerGlue(){
  self.onmessage=function(e){
    var m=e.data||{};
    if(m.cmd==='analyze'){
      try{
        var rgba=new Uint8ClampedArray(m.buf);
        var r=analyzeTilePixels(rgba,m.w,m.h);
        self.postMessage({id:m.id,ok:true,result:r});
      }catch(err){
        self.postMessage({id:m.id,ok:false,error:String(err&&err.message||err)});
      }
    }
  };
}

function ensureCVWorker(){
  if(cvWorker)return Promise.resolve(cvWorker);
  try{
    var src=analyzeTilePixels.toString()+'\n('+cvWorkerGlue.toString()+')();';
    var blob=new Blob([src],{type:'application/javascript'});
    cvWorkerUrl=URL.createObjectURL(blob);
    cvWorker=new Worker(cvWorkerUrl);
    cvWorker.onmessage=function(e){
      var m=e.data||{};
      var j=cvJobs[m.id];
      if(!j)return;
      delete cvJobs[m.id];
      if(m.ok)j.resolve(m.result);
      else j.reject(new Error(m.error||'CV worker error'));
    };
    cvWorker.onerror=function(){
      for(var k in cvJobs){var j=cvJobs[k];delete cvJobs[k];j.reject(new Error('CV worker failed'));}
      try{cvWorker.terminate();}catch(e){}
      cvWorker=null;
    };
    return Promise.resolve(cvWorker);
  }catch(e){
    return Promise.reject(e);
  }
}

function analyzeTileCanvas(tileCanvas){
  var w=tileCanvas.width,h=tileCanvas.height;
  var ctx=tileCanvas.getContext('2d',{willReadFrequently:true});
  var im=ctx.getImageData(0,0,w,h);
  return ensureCVWorker().then(function(wk){
    return new Promise(function(resolve,reject){
      var id=++cvJobSeq;
      cvJobs[id]={resolve:resolve,reject:reject};
      var buf=im.data.buffer;
      wk.postMessage({cmd:'analyze',id:id,w:w,h:h,buf:buf},[buf]);
    });
  }).catch(function(){
    // Fallback: run analysis on the main thread (worker blocked by CSP).
    lastEngineStats.cvAvailable=false;
    var ctx2=tileCanvas.getContext('2d',{willReadFrequently:true});
    var im2=ctx2.getImageData(0,0,w,h);
    return analyzeTilePixels(im2.data,w,h);
  });
}

/* ============================================================
   OCR CHARACTER / WORD DETECTION
   ============================================================ */

/* Preserved isolated-character refiner (used as a fallback). */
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
  if(rw<2||rh<2||rw>Math.max(bw*.92,bh*2.8)||rh>bh*.98)return null;
  var padX=Math.min(1,Math.max(0,(box.w-rw)*.08));
  var padY=Math.min(1,Math.max(0,(box.h-rh)*.06));
  return {
    x:clamp(x0+ax-padX,0,W-1),y:clamp(y0+ay-padY,0,H-1),
    w:Math.min(W-(x0+ax-padX),rw+padX*2),
    h:Math.min(H-(y0+ay-padY),rh+padY*2)
  };
}

function planTiles(W,H){
  var ts=OCR_CFG.tileSize,ov=OCR_CFG.tileOverlap;
  if(W<=ts&&H<=ts)return [{x:0,y:0,w:W,h:H}];
  var tiles=[];
  var step=ts-ov;
  for(var y=0;y<H;y+=step){
    for(var x=0;x<W;x+=step){
      var tw=Math.min(ts,W-x),th=Math.min(ts,H-y);
      if(tw>=16&&th>=16)tiles.push({x:x,y:y,w:tw,h:th});
      if(tiles.length>=OCR_CFG.maxTiles)return tiles;
      if(x+ts>=W)break;
    }
    if(y+ts>=H)break;
  }
  return tiles;
}

function cropCanvas(src,x,y,w,h){
  var c=document.createElement('canvas');c.width=w;c.height=h;
  var ctx=c.getContext('2d',{willReadFrequently:true});
  ctx.drawImage(src,x,y,w,h,0,0,w,h);
  return c;
}

function scaleCanvas(src,scale){
  var w=Math.max(1,Math.round(src.width*scale)),h=Math.max(1,Math.round(src.height*scale));
  var c=document.createElement('canvas');c.width=w;c.height=h;
  var ctx=c.getContext('2d');
  ctx.imageSmoothingEnabled=true;ctx.imageSmoothingQuality='high';
  ctx.drawImage(src,0,0,w,h);
  return c;
}

function chooseScale(analysis,tile){
  var ch=analysis&&analysis.charH?analysis.charH:0;
  var scale=ch>0?clamp(OCR_CFG.targetCharH/ch,OCR_CFG.minScale,OCR_CFG.maxScale):1;
  scale=Math.min(scale,OCR_CFG.maxRecDim/Math.max(tile.w,tile.h));
  return Math.max(scale,0.25);
}

function choosePSM(analysis){
  if(!analysis||!analysis.comps.length)return '11';
  if(analysis.lines.length<=1&&analysis.comps.length<=40)return '7';
  if(analysis.comps.length<12||analysis.inkFrac<0.01)return '11';
  return '6';
}

function collectSymbols(data,out){
  var blocks=data.blocks||[];
  blocks.forEach(function(b){
    (b.paragraphs||[]).forEach(function(p){
      (p.lines||[]).forEach(function(l){
        (l.words||[]).forEach(function(wd){
          (wd.symbols||[]).forEach(function(s){out.push(s);});
        });
      });
    });
  });
  if(!out.length&&data.words){
    data.words.forEach(function(wd){(wd.symbols||[]).forEach(function(s){out.push(s);});});
  }
}

function collectWords(data){
  var out=[];
  var blocks=data.blocks||[];
  blocks.forEach(function(b){
    (b.paragraphs||[]).forEach(function(p){
      (p.lines||[]).forEach(function(l){
        (l.words||[]).forEach(function(wd){out.push(wd);});
      });
    });
  });
  if(!out.length&&data.words)out=data.words.slice();
  return out;
}

function recognizeSymbols(recCanvas,psm,scale){
  return ocrCall(function(w){
    return w.setParameters({tessedit_pageseg_mode:psm,user_defined_dpi:'300'}).then(function(){
      return w.recognize(recCanvas,{},{blocks:true});
    });
  }).then(function(res){
    var data=res&&res.data||{};
    var syms=[];collectSymbols(data,syms);
    var out=[];
    syms.forEach(function(s){
      var b=s&&s.bbox,conf=Number(s&&s.confidence),label=norm(s&&(s.text||s.symbol||''));
      if(!b||!Number.isFinite(conf)||conf<OCR_CFG.minConf||!label)return;
      var box={x:b.x0/scale,y:b.y0/scale,w:(b.x1-b.x0)/scale,h:(b.y1-b.y0)/scale,
        score:conf/100,label:label,conf:conf,source:'OCR-CHAR'};
      if(validBox(box))out.push(box);
    });
    return out;
  }).catch(function(){return [];});
}

function mkBox(box,sym,source){
  return {x:box.x,y:box.y,w:box.w,h:box.h,score:sym.score,label:sym.label,
    conf:sym.conf,source:source,refined:source!=='OCR-CHAR'};
}

function splitComp(C,syms,tileCanvas){
  syms=syms.slice().sort(function(a,b){return (a.x+a.w/2)-(b.x+b.w/2);});
  var k=syms.length;
  if(k<2)return [{x:C.x,y:C.y,w:C.w,h:C.h}];
  var prof=C.profile;
  var cuts=[];
  for(var i=1;i<k;i++){
    var leftC=syms[i-1].x+syms[i-1].w/2;
    var rightC=syms[i].x+syms[i].w/2;
    var mid=(leftC+rightC)/2-C.x;
    var cut;
    if(prof&&prof.length===C.w){
      var lo=Math.max(1,Math.floor(Math.min(leftC,rightC)-C.x));
      var hi=Math.min(C.w-2,Math.ceil(Math.max(leftC,rightC)-C.x));
      var s=Math.max(lo,Math.floor(mid-(rightC-leftC)*0.35));
      var e=Math.min(hi,Math.ceil(mid+(rightC-leftC)*0.35));
      if(e<=s){s=lo;e=hi;}
      var best=lo,bv=Infinity;
      for(var x=s;x<=e;x++){if(prof[x]<bv){bv=prof[x];best=x;}}
      cut=best;
    }else{
      cut=Math.round(mid);
    }
    cuts.push(clamp(cut,1,C.w-1));
  }
  for(var i2=1;i2<cuts.length;i2++){
    if(cuts[i2]<=cuts[i2-1])cuts[i2]=Math.min(C.w-1,cuts[i2-1]+1);
  }
  var pieces=[];var start=0;
  for(var i3=0;i3<cuts.length;i3++){
    pieces.push({x:C.x+start,y:C.y,w:cuts[i3]-start,h:C.h});start=cuts[i3];
  }
  pieces.push({x:C.x+start,y:C.y,w:C.w-start,h:C.h});
  return pieces.map(function(p){
    var r=refineCharacterBox(tileCanvas,p);
    return r||p;
  });
}

function mergeAndRefine(tileCanvas,analysis,symbols){
  var comps=analysis?analysis.comps:[];
  var assign=[];
  symbols.forEach(function(S){
    var best=-1,bestScore=0;
    for(var ci=0;ci<comps.length;ci++){
      var C=comps[ci];
      var cx=C.x+C.w/2,cy=C.y+C.h/2;
      var inside=cx>=S.x&&cx<=S.x+S.w&&cy>=S.y&&cy<=S.y+S.h;
      var ov=iou(S,C);
      var sc=inside?Math.max(ov,0.3):ov;
      if(sc>bestScore){bestScore=sc;best=ci;}
    }
    assign.push(bestScore>=0.25?best:-1);
  });
  var byComp={};
  assign.forEach(function(ci,si){if(ci>=0)(byComp[ci]=byComp[ci]||[]).push(si);});
  var out=[];var claimed={};
  symbols.forEach(function(S,si){
    var ci=assign[si];
    if(ci<0){
      var r=refineCharacterBox(tileCanvas,S);
      out.push(r?mkBox(r,S,'OCR-CHAR-REFINED'):mkBox(S,S,'OCR-CHAR'));
      return;
    }
    var group=byComp[ci];
    var C=comps[ci];
    if(group.length===1){
      out.push(mkBox({x:C.x,y:C.y,w:C.w,h:C.h},S,'OCR-CHAR-REFINED'));
      claimed[ci]=true;
    }else{
      if(group[0]!==si)return;
      var pieces=splitComp(C,group.map(function(g){return symbols[g];}),tileCanvas);
      pieces.forEach(function(p,k){
        var sym=symbols[group[k]]||S;
        out.push(mkBox(p,sym,'OCR-CHAR-SPLIT'));
      });
      claimed[ci]=true;
      lastEngineStats.split+=pieces.length;
    }
  });
  return {boxes:out,claimed:claimed};
}

function glyphLike(C,charH){
  if(C.fill<0.08||C.fill>0.92)return false;
  var asp=C.w/Math.max(1,C.h);
  if(asp<0.08||asp>3)return false;
  if(charH>0){return C.h>=charH*0.35&&C.h<=charH*2.2;}
  return C.h>=5;
}

function strongGlyph(C,charH){
  if(C.fill<0.15||C.fill>0.8)return false;
  var asp=C.w/Math.max(1,C.h);
  if(asp<0.2||asp>2)return false;
  if(charH>0)return C.h>=charH*0.5&&C.h<=charH*1.8;
  return C.h>=6;
}

function cropUpscale(src,C,targetH){
  var m=Math.max(2,Math.round(C.h*0.25));
  var x=Math.max(0,C.x-m),y=Math.max(0,C.y-m);
  var w=Math.min(src.width-x,C.w+2*m),h=Math.min(src.height-y,C.h+2*m);
  var s=clamp(targetH/Math.max(1,C.h),1,4);
  var c=document.createElement('canvas');
  c.width=Math.max(8,Math.round(w*s));c.height=Math.max(8,Math.round(h*s));
  var ctx=c.getContext('2d');
  ctx.imageSmoothingEnabled=true;ctx.imageSmoothingQuality='high';
  ctx.drawImage(src,x,y,w,h,0,0,c.width,c.height);
  return c;
}

async function recover(tileCanvas,analysis,claimed){
  if(!analysis)return [];
  var comps=analysis.comps;
  var charH=analysis.charH||0;
  var out=[];var budget=OCR_CFG.recoverPerTile;
  var cand=[];
  for(var ci=0;ci<comps.length;ci++){if(!claimed[ci])cand.push(ci);}
  cand.sort(function(a,b){return comps[b].area-comps[a].area;});
  for(var k=0;k<cand.length&&budget>0;k++){
    if(scanCancelled)break;
    var C=comps[cand[k]];
    if(!glyphLike(C,charH))continue;
    budget--;
    var patch=cropUpscale(tileCanvas,C,56);
    var res=await ocrCall(function(w){
      return w.setParameters({tessedit_pageseg_mode:'10',user_defined_dpi:'300'}).then(function(){
        return w.recognize(patch,{},{blocks:true});
      });
    }).catch(function(){return null;});
    var txt=norm(res&&res.data&&res.data.text||'');
    var conf=Number(res&&res.data&&res.data.confidence);
    if(txt&&txt.length<=2&&Number.isFinite(conf)&&conf>=OCR_CFG.recoverConf){
      out.push({x:C.x,y:C.y,w:C.w,h:C.h,score:conf/100,label:txt.charAt(0),
        source:'OCR-CHAR-RECOVERED',conf:conf,refined:true});
      lastEngineStats.recovered++;
    }else if(strongGlyph(C,charH)){
      out.push({x:C.x,y:C.y,w:C.w,h:C.h,score:0.3,label:'?',
        source:'OCR-CHAR-CV',conf:0,refined:true});
      lastEngineStats.cv++;
    }
    await yieldNow();
  }
  return out;
}

async function makeContrastCanvas(c){
  var w=c.width,h=c.height;
  var ctx=c.getContext('2d',{willReadFrequently:true});
  var im=ctx.getImageData(0,0,w,h);
  var d=im.data,n=w*h;
  var gray=new Uint8Array(n),hist=new Uint32Array(256),lo=255,hi=0;
  for(var i=0;i<n;i++){
    var q=i*4;
    var v=(d[q]*299+d[q+1]*587+d[q+2]*114)/1000|0;
    gray[i]=v;hist[v]++;
    if(v<lo)lo=v;if(v>hi)hi=v;
    if((i&65535)===0)await yieldNow();
  }
  if(hi-lo<24)return null;
  var total=n,sum=0;
  for(i=0;i<256;i++)sum+=i*hist[i];
  var wb=0,sb=0,best=-1,th=127;
  for(i=0;i<256;i++){
    wb+=hist[i];if(!wb)continue;
    var wf=total-wb;if(!wf)break;
    sb+=i*hist[i];
    var dd=sb/wb-(sum-sb)/wf;
    var sc=wb*wf*dd*dd;
    if(sc>best){best=sc;th=i;}
  }
  var out=document.createElement('canvas');out.width=w;out.height=h;
  var octx=out.getContext('2d');
  var od=octx.createImageData(w,h);var odd=od.data;
  for(i=0;i<n;i++){
    var g=gray[i];
    var v2=g<=th?Math.round(90*(g-lo)/Math.max(1,th-lo)):Math.round(160+95*(g-th)/Math.max(1,hi-th));
    var q2=i*4;
    odd[q2]=odd[q2+1]=odd[q2+2]=v2;odd[q2+3]=255;
    if((i&65535)===0)await yieldNow();
  }
  octx.putImageData(od,0,0);
  return out;
}

async function dedupeChars(list){
  var kept=[];
  var sorted=list.slice().sort(function(a,b){return (b.score||0)-(a.score||0);});
  for(var i=0;i<sorted.length;i++){
    var b=sorted[i];var dup=false;
    for(var j=0;j<kept.length;j++){
      var a=kept[j];
      if(iou(a,b)>=0.72){
        var dx=Math.abs((a.x+a.w/2)-(b.x+b.w/2));
        var dy=Math.abs((a.y+a.h/2)-(b.y+b.h/2));
        if(dx<=Math.max(2,Math.min(a.w,b.w)*0.25)&&dy<=Math.max(2,Math.min(a.h,b.h)*0.25)){dup=true;break;}
      }
    }
    if(!dup)kept.push(b);
    if((i&255)===0)await yieldNow();
  }
  return kept;
}

function readingOrder(out){
  var orderedLines=[];
  var byY=out.slice().sort(function(a,b){return (a.y+a.h/2)-(b.y+b.h/2);});
  var typicalH=byY.length?median(byY.map(function(q){return Math.max(2,q.h);})):12;
  byY.forEach(function(q){
    var cy=q.y+q.h/2,bestLine=null,bestDist=Infinity;
    orderedLines.forEach(function(line){
      var dist=Math.abs(cy-line.center);
      if(dist<bestDist&&dist<=Math.max(3,typicalH*.58)){bestDist=dist;bestLine=line;}
    });
    if(!bestLine)orderedLines.push({center:cy,items:[q]});
    else{
      bestLine.items.push(q);
      bestLine.center=bestLine.items.reduce(function(sum,v){return sum+v.y+v.h/2;},0)/bestLine.items.length;
    }
  });
  orderedLines.sort(function(a,b){return a.center-b.center;});
  var result=[];
  orderedLines.forEach(function(line){
    line.items.sort(function(a,b){return a.x-b.x;});
    result=result.concat(line.items);
  });
  return result;
}

async function detectWords(canvas){
  var W=canvas.width,H=canvas.height;
  var scale=Math.min(1.5,OCR_CFG.maxRecDim/Math.max(1,Math.max(W,H)));
  var c=Math.abs(scale-1)>0.02?scaleCanvas(canvas,scale):canvas;
  function run(psm){
    return ocrCall(function(w){
      return w.setParameters({tessedit_pageseg_mode:psm,user_defined_dpi:'300'}).then(function(){
        return w.recognize(c,{},{blocks:true});
      });
    }).then(function(res){return collectWords(res&&res.data||{});}).catch(function(){return [];});
  }
  var words=await run('6');
  if(!words.length&&!scanCancelled)words=await run('11');
  var out=[];
  words.forEach(function(wd){
    var b=wd&&wd.bbox,conf=Number(wd&&wd.confidence)||0,label=norm(wd&&wd.text||'');
    if(!b||conf<settings.minOCRConfidence||!label)return;
    var box={x:b.x0/scale,y:b.y0/scale,w:(b.x1-b.x0)/scale,h:(b.y1-b.y0)/scale,
      score:conf/100,label:label,source:'OCR-WORD'};
    if(validBox(box))out.push(box);
  });
  return out;
}

async function textDetect(canvas,mode){
  var t0=Date.now();
  lastEngineStats={tiles:0,psm:'',recovered:0,split:0,cv:0,unrefined:0,ms:0,cancelled:false,cvAvailable:true};
  await loadOCR();
  if(mode==='words'){
    var wr=await detectWords(canvas);
    lastEngineStats.ms=Date.now()-t0;
    lastOCRStats={symbols:wr.length,refined:0,unrefined:wr.length,overlap:0};
    return wr;
  }
  var W=canvas.width,H=canvas.height;
  var tiles=planTiles(W,H);
  var all=[];
  for(var ti=0;ti<tiles.length;ti++){
    if(scanCancelled)break;
    var tl=tiles[ti];
    setProgress('OCR tile '+(ti+1)+'/'+tiles.length+'...');
    var tileCanvas=cropCanvas(canvas,tl.x,tl.y,tl.w,tl.h);
    var analysis=null;
    try{analysis=await analyzeTileCanvas(tileCanvas);}catch(e){analysis=null;}
    if(scanCancelled)break;
    var scale=chooseScale(analysis,tl);
    var recCanvas=Math.abs(scale-1)>0.02?scaleCanvas(tileCanvas,scale):tileCanvas;
    var psm=choosePSM(analysis);
    var symbols=await recognizeSymbols(recCanvas,psm,scale);
    var cvCount=analysis?analysis.comps.length:0;
    if(symbols.length<Math.max(2,Math.floor(cvCount*0.3))&&!scanCancelled){
      var psm2=(psm==='6')?'11':'6';
      var s2=await recognizeSymbols(recCanvas,psm2,scale);
      if(s2.length>symbols.length){symbols=s2;psm=psm2;}
    }
    if(!symbols.length&&cvCount>0&&!scanCancelled){
      var contrast=await makeContrastCanvas(tileCanvas);
      if(contrast){
        var rc2=Math.abs(scale-1)>0.02?scaleCanvas(contrast,scale):contrast;
        var s3=await recognizeSymbols(rc2,'11',scale);
        if(s3.length){symbols=s3;psm='11+contrast';}
      }
    }
    lastEngineStats.tiles++;lastEngineStats.psm=psm;
    var mr=mergeAndRefine(tileCanvas,analysis,symbols);
    var chars=mr.boxes;
    var rec=await recover(tileCanvas,analysis,mr.claimed);
    chars=chars.concat(rec);
    for(var bi=0;bi<chars.length;bi++){chars[bi].x+=tl.x;chars[bi].y+=tl.y;}
    all=all.concat(chars);
    await yieldNow();
  }
  all=await dedupeChars(all);
  all=readingOrder(all);
  var refined=0,unrefined=0;
  all.forEach(function(b){
    if(b.source==='OCR-CHAR')unrefined++;else refined++;
  });
  if(all.length>OCR_CFG.maxChars)all=all.slice(0,OCR_CFG.maxChars);
  lastOCRStats={symbols:all.length,refined:refined,unrefined:unrefined,overlap:0};
  lastEngineStats.unrefined=unrefined;
  lastEngineStats.ms=Date.now()-t0;
  lastEngineStats.cancelled=scanCancelled;
  return all;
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
      var aIsChar=String(a.source||'').indexOf('OCR-CHAR')===0;
      var bIsChar=String(b.source||'').indexOf('OCR-CHAR')===0;
      // OCR character hypotheses are independent proposals. Never collapse
      // them into a COCO/object box or into another character.
      if(!aIsChar&&!bIsChar&&iou(a,b)>=settings.duplicateIoU) {
        duplicate=a;
        break;
      }
    }

    if(duplicate) {
      duplicate.sources=duplicate.sources||[duplicate.source];
      if(duplicate.sources.indexOf(b.source)<0)duplicate.sources.push(b.source);
      duplicate.score=Math.max(duplicate.score||0,b.score||0);
      if(b.source==='COCO'&&(!duplicate.label||duplicate.label==='region'))duplicate.label=b.label;
    } else {
      var c=copyBox(b);
      c.score=b.score||0.4;
      c.label=b.label||'object';
      c.source=b.source||'unknown';
      c.sources=[c.source];
      fused.push(c);
    }
  });

  // Keep every OCR character even on dense pages; limit only non-character proposals.
  var characterBoxes=fused.filter(function(p){return String(p.source||'').indexOf('OCR-CHAR')===0;});
  var otherBoxes=fused.filter(function(p){return String(p.source||'').indexOf('OCR-CHAR')!==0;}).slice(0,settings.maxCandidates);
  fused=otherBoxes.concat(characterBoxes);
  fused.sort(function(a,b){return a.y-b.y||a.x-b.x;});
  return fused;
}

function applyLearned(boxes,type) {
  return boxes.map(function(p) {
    var src=String(p.source||'');
    var isChar=src.indexOf('OCR-CHAR')===0;
    var m=null;
    if(isChar) {
      var sm=params[type+'|'+src];
      if(sm&&(sm.samples||0)>=3)m=sm;
      else m=params[type];
      // Object-learning offsets must never distort OCR character boundaries.
      if(type!=='characters'&&(!sm||(sm.samples||0)<3))return p;
    } else {
      m=params[type];
    }
    if(!m||(m.samples||0)<3)return p;
    var cap=isChar?0.035:0.06;
    var l=clamp(m.l||0,-cap,cap);
    var t=clamp(m.t||0,-cap,cap);
    var r=clamp(m.r||0,-cap,cap);
    var b=clamp(m.b||0,-cap,cap);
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

function cancelScan() {
  if(!scanning)return;
  scanCancelled=true;
  status('Stopping scan after the current step...');
}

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

  busy=true;scanning=true;scanCancelled=false;scanProgress='';
  if(scanBtn)scanBtn.textContent='STOP';
  proposals=[];
  lastOCRRun=false;lastOCRCount=0;lastOCRTaskMode='';
  lastOCRStats={symbols:0,refined:0,unrefined:0,overlap:0};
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
    busy=false;scanning=false;
    if(scanBtn)scanBtn.textContent='SCAN';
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

  try {
    status('Running foreground and shape detection...');
    try {
      if(settings.useShapes && currentTextMode==='objects') {
        var shapes=classicalDetect(scanInput.data,scanInput.w,scanInput.h);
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
        var ai=await neuralDetect(scanInput.canvas,scanInput.w,scanInput.h);
        all=all.concat(ai);
        reports.push('COCO '+ai.length);
      } catch(e) {
        errors.push('COCO: '+e.message);
      }
    }

    if(settings.useSegmentation && currentTextMode==='objects' && !scanCancelled) {
      try {
        status(segCacheState==='cached in IndexedDB'?'Loading saved instance-segmentation model...':'Loading/running YOLO instance segmentation...');
        var segmented=await segmentationDetect(scanInput.data,scanInput.w,scanInput.h);
        all=all.concat(segmented);
        reports.push('YOLO segmentation '+segmented.length);
      } catch(e) {
        errors.push('SEG: '+(e.message||e));
      }
    }

    var shouldRunOCR=!!settings.useOCR;
    var ocrMode=currentTextMode==='words'?'words':'characters';

    if(shouldRunOCR && !scanCancelled) {
      try {
        status(currentTextMode==='objects'
          ?'Running OCR alongside object detection...'
          :'Running OCR text detection...');
        var textBoxes=await textDetect(scanInput.canvas,ocrMode);
        all=all.concat(textBoxes);
        lastOCRMode=ocrMode;
        lastOCRRun=true;
        lastOCRCount=textBoxes.length;
        lastOCRTaskMode=currentTextMode;
        reports.push('OCR '+ocrMode+' '+textBoxes.length+
          (ocrMode==='characters'
            ?' (tight '+lastOCRStats.refined+', split '+lastEngineStats.split+', recovered '+lastEngineStats.recovered+', fallback '+lastOCRStats.unrefined+')'
            :'')+
          (currentTextMode==='objects'?' (alongside objects)':''));
        if(ocrMode==='characters'&&!textBoxes.length) {
          reports.push('OCR ran but returned no character symbols');
        }
      } catch(e) {
        errors.push('OCR: '+e.message);
      }
    } else if(!shouldRunOCR) {
      reports.push('OCR disabled by user setting');
    }

    var merged=fuseCandidates(all);
    if(scanInput.offsetX||scanInput.offsetY) {
      merged.forEach(function(p) {
        p.x+=scanInput.offsetX;
        p.y+=scanInput.offsetY;
      });
    }
    if(currentTextMode==='characters') {
      merged=merged.filter(function(p){return String(p.source||'').indexOf('OCR-CHAR')===0;});
    } else if(currentTextMode==='words') {
      merged=merged.filter(function(p){return String(p.source||'').indexOf('OCR-WORD')===0;});
    }
    merged=applyLearned(merged,currentTask);

    var objectGuardStats={rejectedSize:0,rejectedParent:0,rejectedClass:0};
    if(currentTextMode==='objects') {
      var guarded=objectGuard(merged,data.w,data.h,taskInfo);
      merged=guarded.boxes;
      objectGuardStats=guarded.stats;
      reports.push('Object guard rejected '+
        (objectGuardStats.rejectedSize+objectGuardStats.rejectedParent+objectGuardStats.rejectedClass)+
        ' (oversize '+objectGuardStats.rejectedSize+', grouped '+objectGuardStats.rejectedParent+
        ', instruction '+objectGuardStats.rejectedClass+')');
    }

    var skipped=0;
    proposals=merged.filter(function(p) {
      if(isAlreadyAnnotated(p)) {
        skipped++;
        return false;
      }
      p.done=false;
      return true;
    });

    if(engineEnabled) {
      ensureOverlay();
      render();
    }

    var message='Found '+proposals.length+' candidates. '+reports.join(' / ')+
      '. Excluded '+skipped+' existing annotations.';
    if(scanCancelled)message='Scan stopped. '+message;
    if(errors.length)message+=' Some engines unavailable: '+errors.join(' | ');
    status(message,errors.length>0);
  } finally {
    busy=false;scanning=false;scanProgress='';
    if(scanBtn)scanBtn.textContent='SCAN';
    render();
  }
}

/* ============================================================
   TAGLY DRAWING  (UNCHANGED)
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
        proposed:Object.assign(copyBox(original),{source:original.source||''}),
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
   LEARNING  (type model preserved + per-source refinement)
   ============================================================ */

function learn() {
  if(!examples.length) {
    status('No corrections captured yet.',true);
    return;
  }

  function med(v) {
    if(!v.length)return 0;
    v.sort(function(a,b){return a-b;});
    var m=Math.floor(v.length/2);
    return v.length%2?v[m]:(v[m-1]+v[m])/2;
  }

  function buildModel(list) {
    var L=[],T=[],R=[],B=[];
    list.forEach(function(e) {
      var p=e.proposed,c=e.corrected;
      if(!p||!c||!p.w||!p.h)return;
      var l=(c.x-p.x)/p.w;
      var t=(c.y-p.y)/p.h;
      var r=(p.x+p.w-c.x-c.w)/p.w;
      var b=(p.y+p.h-c.y-c.h)/p.h;
      if(Math.abs(l)>.35||Math.abs(t)>.35||Math.abs(r)>.35||Math.abs(b)>.35)return;
      L.push(l);T.push(t);R.push(r);B.push(b);
    });
    if(!L.length)return null;
    return {l:med(L),t:med(T),r:med(R),b:med(B),samples:L.length};
  }

  var byType={},bySource={};
  examples.forEach(function(e) {
    (byType[e.type]=byType[e.type]||[]).push(e);
    var src=e.proposed&&e.proposed.source;
    if(src) {
      var key=e.type+'|'+src;
      (bySource[key]=bySource[key]||[]).push(e);
    }
  });

  var report=[];
  Object.keys(byType).forEach(function(type) {
    var m=buildModel(byType[type]);
    if(m) {
      params[type]=m;
      report.push(type+' '+m.samples);
    }
  });

  var srcReport=[];
  Object.keys(bySource).forEach(function(key) {
    var m=buildModel(bySource[key]);
    if(m&&m.samples>=3) {
      params[key]=m;
      srcReport.push(key.split('|')[1]+' '+m.samples);
    }
  });

  save();

  var msg=report.length
    ?'Learned boundary corrections: '+report.join(', ')+'.'
    :'No usable examples.';
  if(srcReport.length)msg+=' Per-source: '+srcReport.join(', ')+'.';
  msg+=' Three or more examples required for use.';
  status(msg);
}

/* ============================================================
   EXPORT  (UNCHANGED)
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
  if(name==='useSegmentation') {
    try { localStorage.setItem('taglySegEnabledV1',settings.useSegmentation?'1':'0'); } catch(e) {}
  }

  status(
    name+' '+(settings[name]?'enabled':'disabled')+
    '. Press SCAN to use the new settings.'
  );

  render();
}

function engineStatus() {
  return {
    COCO: cocoReady?'loaded':'not loaded',
    SEG: segWorkerReady?'loaded':(segError?'error: '+segError:'not loaded yet'),
    SEGCache:segCacheState,
    OCR: ocrReady?'loaded':(ocrError?'error: '+ocrError:'not loaded yet'),
    shapes:settings.useShapes?'enabled':'disabled',
    CV: cvWorker?'worker ready':'built-in'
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
    segmentationModel:{name:'YOLOv8n-seg ONNX',input:'640x480',classes:80,cache:segCacheState,license:'AGPL-3.0'},
    settings:settings,
    ocrConfig:OCR_CFG,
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
    ocrRanThisScan:lastOCRRun,
    ocrCandidatesThisScan:lastOCRCount,
    ocrTaskMode:lastOCRTaskMode,
    lastOCRMode:lastOCRMode,
    engineStats:lastEngineStats,
    objectGuard:{maxAreaRatio:settings.objectMaxAreaRatio,maxWidthRatio:settings.objectMaxWidthRatio,maxHeightRatio:settings.objectMaxHeightRatio},
    instructionClassRules:instructionClassRules(getTaskInfo()),
    scanning:scanning,
    scanProgress:scanProgress,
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

    var nw=Math.max(1,Math.round(g.width));
    var nh=Math.max(1,Math.round(g.height));
    if(overlay.width!==nw)overlay.width=nw;
    if(overlay.height!==nh)overlay.height=nh;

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
      ' | OCR: '+(ocrReady?'ON':'-')+
      (scanProgress?' | '+scanProgress:'');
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
    'TAGLY VISION '+VERSION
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
    return b;
  }

  button('OFF',function(){setEnabled(false);});
  button('AREA',beginAreaSelection);
  button('FULL',clearAreaSelection);
  scanBtn=button('SCAN',function(){
    if(scanning)cancelScan();
    else scan();
  });
  button('NEXT',drawNext);
  button('ARM',arm);
  button('CAP',capture);
  button('LEARN',learn);
  button('EXP',exportData);

  button('AI',function() {
    toggleEngine('useCOCO');
  });

  button('SEG',function() {
    toggleEngine('useSegmentation');
    if(settings.useSegmentation) {
      status('Preparing YOLO segmentation. The model is saved after its first download...');
      loadSegmentation().then(function(){
        status('YOLO instance segmentation ready. Press SCAN to detect objects.');
      }).catch(function(e){
        status('SEG could not initialize: '+e.message,true);
      });
    }
  });

  button('OCR',function() {
    toggleEngine('useOCR');
    if(settings.useOCR) {
      status('OCR enabled. Loading the OCR engine...');
      loadOCR().then(function(){
        status('OCR engine ready. Press SCAN to detect characters.');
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
    if(scanning)scanCancelled=true;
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
  instanceDestroyed=true;
  if(scanning)scanCancelled=true;
  if(raf)cancelAnimationFrame(raf);
  if(ocrWorker&&typeof ocrWorker.terminate==='function') {
    try { ocrWorker.terminate(); } catch(e) {}
  }
  if(cvWorker) {
    try { cvWorker.terminate(); } catch(e) {}
    cvWorker=null;
  }
  if(segWorker) {
    try { segWorker.terminate(); } catch(e) {}
    segWorker=null;segWorkerReady=false;
  }
  if(segWorkerUrl) {
    try { URL.revokeObjectURL(segWorkerUrl); } catch(e) {}
    segWorkerUrl=null;
  }
  if(segWorkerPending) {
    try { if(segWorkerPending.timer)clearTimeout(segWorkerPending.timer);segWorkerPending.reject(new Error('Tagly was closed')); } catch(e) {}
    segWorkerPending=null;
  }
  if(cvWorkerUrl) {
    try { URL.revokeObjectURL(cvWorkerUrl); } catch(e) {}
    cvWorkerUrl=null;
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
  cancel:cancelScan,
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
  ocrConfig:OCR_CFG,
  engineStatus:engineStatus,
  loadOCR:loadOCR,
  loadOpenCV:loadOpenCV,
  loadSegmentation:loadSegmentation,
  getTaskInfo:getTaskInfo,
  getStats:function(){return Object.assign({},lastEngineStats);},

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
  'Ready. Tight-character OCR active. SEG is optional; its model downloads once and is cached in this browser.'
);

render();

console.log('[Tagly Vision '+VERSION+'] Ready. OCR + Shape preserved; optional YOLOv8n-seg instance segmentation with IndexedDB model cache.');

})();