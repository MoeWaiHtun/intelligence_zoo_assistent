const API_BASE = "http://127.0.0.1:8000/api";
const SESSION_ID = "yangon-visitor-001";
const LOCAL_MAP_STORAGE_KEY = "yangon_zoo_csv_dual_coord_map_v1";
const DAILY_STATE_STORAGE_KEY = "yangon_zoo_daily_progress_v1";
const RANK_HISTORY_STORAGE_KEY = "yangon_zoo_rank_runs_v1";
const KIDS_ALBUM_STORAGE_KEY = "yangon_zoo_kids_album_v1";
const KIDS_BADGE_STORAGE_KEY = "yangon_zoo_kids_qr_badges_v1";
const LANGUAGE_STORAGE_KEY = "yangon_zoo_language_v1";
const ONE_DAY_MS = 24 * 60 * 60 * 1000;

let currentLang = "en";
let zonesCache = [];
let animalsCache = [];
let visitedIds = new Set();
let badgeIds = new Set();
let completedZooRuns = 0;
let activeKidModule = null;
let activeKidQuiz = null;
let activeKidQuizFeedback = null;
let activeKidQuizLoading = false;
let kidStoryAudio = null;
let kidStoryAudioUrl = "";
let kidStoryAudioKey = "";
let kidStorySpeechRequestId = 0;
let kidStorySpeechAbortController = null;
let pendingQuizBadge = null;
let pendingChatImage = null;
let pendingChatImagePreviewUrl = "";
let kidPhotoMode = "animal";
let camStream = null;
let qrCamStream = null;
let qrScanTimer = null;
let qrScanBusy = false;
let qrScanSessionId = 0;
let qrScanCanvas = null;
const usedKidsQrQuizIds = Object.create(null);
let kidAlbumStream = null;

// Map & Route Visibility State
let mapStageVisible = false;
let routeOnlyNodesMode = false;
let mapLayerMode = "satellite";
let mapRotationDeg = 0;
let leafletMap = null;
let baseTileLayer = null;
let labelTileLayer = null;
let customImageOverlay = null;
let markersLayer = null;
let edgesLayer = null;
let routeLayerGroup = null;
let userMarker = null;
let gpsWatchId = null;
let lastSpokenAnnouncement = "";

const enclosureActivity = {};
let lastTrackedZoneKey = null;
let lastPresenceTickMs = Date.now();

// Default to clean Navigation Mode (Editor OFF so Find Path hides unrelated points)
let draggableNodesEnabled = false;
let editorToolMode = "drag";
let pendingConnectFromKey = null;
let edgePolylines = [];

let zooDataState = {
  nodes: [],
  edges: [],
  nodeMap: {},
  routePathKeys: [],
  lastRouteMeta: null,
  userNodeKey: "",
  liveRealLat: 16.794439,
  liveRealLng: 96.159029,
  liveCustomX: 500,
  liveCustomY: 200,
};

const YANGON_ZOO_BOUNDS = {
  northLat: 16.7950,
  southLat: 16.7880,
  westLng: 96.1568,
  eastLng: 96.1618,
};

const CUSTOM_MAP_BOUNDS = [[0, 0], [1000, 1000]];

// Preview image size normalization helpers
function applyVisionPreviewSize(imgEl) {
  if (!imgEl) return;
  imgEl.style.maxHeight = "240px";
  imgEl.style.width = "100%";
  imgEl.style.objectFit = "contain";
  imgEl.style.borderRadius = "12px";
}

function normalizeAllVisionPreviews() {
  document
    .querySelectorAll("#imagePreview, #visionResultBox img, img[id*='preview'], img[id*='Preview']")
    .forEach((el) => {
      applyVisionPreviewSize(el);
    });
}

function customToRealLatLng(cx, cy) {
  const nx = Math.min(1, Math.max(0, Number(cx || 500) / 1000.0));
  const ny = Math.min(1, Math.max(0, Number(cy || 500) / 1000.0));
  const lat = YANGON_ZOO_BOUNDS.northLat - ny * (YANGON_ZOO_BOUNDS.northLat - YANGON_ZOO_BOUNDS.southLat);
  const lng = YANGON_ZOO_BOUNDS.westLng + nx * (YANGON_ZOO_BOUNDS.eastLng - YANGON_ZOO_BOUNDS.westLng);
  return [lat, lng];
}

function realToCustomXY(lat, lng) {
  const nx = (Number(lng) - YANGON_ZOO_BOUNDS.westLng) / (YANGON_ZOO_BOUNDS.eastLng - YANGON_ZOO_BOUNDS.westLng);
  const ny = (YANGON_ZOO_BOUNDS.northLat - Number(lat)) / (YANGON_ZOO_BOUNDS.northLat - YANGON_ZOO_BOUNDS.southLat);
  return {
    x: Number(Math.min(1000, Math.max(0, nx * 1000)).toFixed(1)),
    y: Number(Math.min(1000, Math.max(0, ny * 1000)).toFixed(1)),
  };
}

function isValidRealGps(lat, lng) {
  return (
    Number.isFinite(lat) &&
    Number.isFinite(lng) &&
    lat >= 16.75 &&
    lat <= 16.85 &&
    lng >= 96.10 &&
    lng <= 96.25
  );
}

function ensureNodeDualCoords(n) {
  const latCandidate = Number(n.real_lat ?? n.lat);
  const lngCandidate = Number(n.real_lng ?? n.lng);

  if (isValidRealGps(latCandidate, lngCandidate)) {
    n.real_lat = latCandidate;
    n.real_lng = lngCandidate;
    const cxy = realToCustomXY(latCandidate, lngCandidate);
    if (typeof n.custom_x !== "number" || !Number.isFinite(n.custom_x)) n.custom_x = cxy.x;
    if (typeof n.custom_y !== "number" || !Number.isFinite(n.custom_y)) n.custom_y = cxy.y;
    return n;
  }

  const hasCustom = typeof n.custom_x === "number" && typeof n.custom_y === "number";
  const cx = hasCustom ? Number(n.custom_x) : Number(n.lng ?? 500);
  const cy = hasCustom ? Number(n.custom_y) : Number(n.lat ?? 500);
  const [rlat, rlng] = customToRealLatLng(cx, cy);
  n.custom_x = cx;
  n.custom_y = cy;
  n.real_lat = rlat;
  n.real_lng = rlng;
  return n;
}

function toLeafletLatLngFromNode(node) {
  ensureNodeDualCoords(node);
  if (mapLayerMode === "custom") {
    return [1000 - Number(node.custom_y), Number(node.custom_x)];
  }
  return [Number(node.real_lat), Number(node.real_lng)];
}

function toLeafletLatLngFromPoint(pt, fallbackNode = null) {
  if (mapLayerMode === "custom") {
    if (pt && typeof pt.custom_x === "number" && typeof pt.custom_y === "number") {
      return [1000 - pt.custom_y, pt.custom_x];
    }
    if (pt && typeof pt.x === "number" && typeof pt.y === "number") {
      return [1000 - pt.y, pt.x];
    }
    if (fallbackNode) return toLeafletLatLngFromNode(fallbackNode);
    return [500, 500];
  } else {
    const plat = Number(pt?.real_lat ?? pt?.lat);
    const plng = Number(pt?.real_lng ?? pt?.lng);
    if (isValidRealGps(plat, plng)) {
      return [plat, plng];
    }
    if (pt && typeof pt.x === "number" && typeof pt.y === "number") {
      return customToRealLatLng(pt.x, pt.y);
    }
    if (fallbackNode) return toLeafletLatLngFromNode(fallbackNode);
    return [16.7925, 96.1585];
  }
}

function fromLeafletLatLngToActiveCoord(latlng) {
  if (mapLayerMode === "custom") {
    const cx = Number(Math.min(1000, Math.max(0, latlng.lng)).toFixed(1));
    const cy = Number(Math.min(1000, Math.max(0, 1000 - latlng.lat)).toFixed(1));
    return { mode: "custom", custom_x: cx, custom_y: cy };
  }
  return {
    mode: "real",
    real_lat: Number(latlng.lat.toFixed(8)),
    real_lng: Number(latlng.lng.toFixed(8)),
  };
}

function getEdgeLatLngs(edgeObj, aNode, bNode) {
  const wps = Array.isArray(edgeObj.waypoints) ? edgeObj.waypoints : [];
  return [
    toLeafletLatLngFromNode(aNode),
    ...wps.map((p) => toLeafletLatLngFromPoint(p, aNode)),
    toLeafletLatLngFromNode(bNode),
  ];
}

function rebuildNodeMap() {
  zooDataState.nodeMap = {};
  zooDataState.nodes.forEach((n) => {
    ensureNodeDualCoords(n);
    zooDataState.nodeMap[n.node_key] = n;
  });
}

function getDefaultStartKey() {
  const selectable = zooDataState.nodes.filter((n) => n.node_type !== "yellow_road");
  const northGate = selectable.find((n) => (n.animal_name || "").includes("မြောက်ဂိတ်"));
  return northGate ? northGate.node_key : selectable[0]?.node_key || "";
}

function getDefaultDestKey(excludeKey = "") {
  const selectable = zooDataState.nodes.filter(
    (n) => n.node_type !== "yellow_road" && n.node_key !== excludeKey
  );
  const elephant = selectable.find((n) => (n.animal_name || "").includes("အာရှဆင်"));
  return elephant ? elephant.node_key : selectable[0]?.node_key || "";
}

// ---------------- LOST YOUR WAY QUICK ACTION ----------------
window.triggerLostWayAction = function () {
  const startKey =
    document.getElementById("startNodeSelect")?.value ||
    zooDataState.userNodeKey ||
    getDefaultStartKey();

  const currX = zooDataState.liveCustomX ?? 500;
  const currY = zooDataState.liveCustomY ?? 200;

  const candidates = zooDataState.nodes.filter(
    (n) => n.node_type !== "yellow_road" && n.node_key !== startKey
  );

  let targetKey = getDefaultStartKey();
  if (candidates.length) {
    let bestNode = null;
    let bestScore = Infinity;

    candidates.forEach((n) => {
      ensureNodeDualCoords(n);
      const dist = Math.hypot((n.custom_x ?? 500) - currX, (n.custom_y ?? 500) - currY);
      const isGateOrFacility = n.node_type === "entrance" || n.node_type === "facility";
      const score = dist + (isGateOrFacility ? -35 : 0);
      if (score < bestScore) {
        bestScore = score;
        bestNode = n;
      }
    });

    if (bestNode) targetKey = bestNode.node_key;
  }

  selectNodeFromAutocomplete("start", startKey);
  selectNodeFromAutocomplete("dest", targetKey);

  const destLabel =
    currentLang === "mm"
      ? zooDataState.nodeMap[targetKey]?.label_mm || targetKey
      : zooDataState.nodeMap[targetKey]?.label_en || targetKey;

  announceStepInBurmese(
    currentLang === "mm"
      ? `လမ်းမပျောက်ပါစေနဲ့။ အနီးဆုံး နေရာ ${destLabel} သို့ လမ်းကြောင်းရှာပေးနေပါသည်။`
      : `Finding a safe route to nearby ${destLabel}.`,
    false
  );

  calculateAndDrawRoute(startKey, targetKey, Boolean(document.getElementById("accessibleOnly")?.checked));
};

// ---------------- FLOATING CORNER MOMO CHAT ----------------
function toggleMomoCornerChat(forceOpen = null) {
  const box = document.getElementById("momoCornerChatBox");
  if (!box) return;

  const shouldOpen = typeof forceOpen === "boolean" ? forceOpen : box.classList.contains("hidden");
  if (shouldOpen) {
    box.classList.remove("hidden");
    setTimeout(() => {
      const input = document.getElementById("chatInput");
      if (input) input.focus();
    }, 120);
  } else {
    box.classList.add("hidden");
  }
}

// ---------------- DAILY RESET & BADGE TIERS ----------------
function checkAndApplyDailyReset() {
  try {
    const raw = localStorage.getItem(DAILY_STATE_STORAGE_KEY);
    const now = Date.now();
    if (!raw) {
      localStorage.setItem(
        DAILY_STATE_STORAGE_KEY,
        JSON.stringify({ dayStartMs: now, visitedIds: [], badgeIds: [], completed80Or100Today: false })
      );
      return;
    }
    const parsed = JSON.parse(raw);
    if (now - (parsed.dayStartMs || now) >= ONE_DAY_MS) {
      visitedIds = new Set();
      badgeIds = new Set();
      completedZooRuns = 0;
      try {
        localStorage.removeItem(RANK_HISTORY_STORAGE_KEY);
      } catch (e) {}
      localStorage.setItem(
        DAILY_STATE_STORAGE_KEY,
        JSON.stringify({ dayStartMs: now, visitedIds: [], badgeIds: [], completed80Or100Today: false })
      );
    } else {
      if (Array.isArray(parsed.visitedIds)) visitedIds = new Set(parsed.visitedIds);
      if (Array.isArray(parsed.badgeIds)) badgeIds = new Set(parsed.badgeIds);
    }
  } catch (e) {}
}

function persistDailyProgressState() {
  try {
    const existingRaw = localStorage.getItem(DAILY_STATE_STORAGE_KEY);
    const existing = existingRaw ? JSON.parse(existingRaw) : { dayStartMs: Date.now() };
    localStorage.setItem(
      DAILY_STATE_STORAGE_KEY,
      JSON.stringify({
        dayStartMs: existing.dayStartMs || Date.now(),
        visitedIds: Array.from(visitedIds),
        badgeIds: Array.from(badgeIds),
      })
    );
  } catch (e) {}
}

function loadCompletedZooRuns() {
  try {
    const val = Number(localStorage.getItem(RANK_HISTORY_STORAGE_KEY) || "0");
    completedZooRuns = Number.isFinite(val) && val >= 0 ? Math.floor(val) : 0;
  } catch (e) {
    completedZooRuns = 0;
  }
}

function getBadgeTierInfo(runs) {
  if (runs <= 0) return { key: "none", labelEn: "Starter (0 Runs)", labelMm: "စတင်ဆဲ (0 ခေါက်)", icon: "eco" };
  if (runs === 1) return { key: "bronze", labelEn: "Bronze ×1", labelMm: "ကြေးနီ (၁ ခေါက်)", icon: "military_tech" };
  if (runs === 2) return { key: "silver", labelEn: "Silver ×1", labelMm: "ငွေ (၂ ခေါက်)", icon: "workspace_premium" };
  if (runs === 3) return { key: "gold", labelEn: "Gold ×1", labelMm: "ရွှေ (၃ ခေါက်)", icon: "workspace_premium" };
  if (runs === 4) return { key: "platinum_1", labelEn: "Platinum ×1", labelMm: "ပလက်တီနမ် (၄ ခေါက်)", icon: "diamond" };
  const platMult = runs - 3;
  return {
    key: `platinum_${platMult}`,
    labelEn: `Platinum ×${platMult}`,
    labelMm: `ပလက်တီနမ် ×${platMult} (${runs} ခေါက်)`,
    icon: "stars",
  };
}

function evaluateCompletionAndAwardRunBadge() {
  const totalAnimals = animalsCache.length;
  if (!totalAnimals || totalAnimals < 3) return;

  const validAnimalIds = new Set(animalsCache.map((a) => a.id));
  const validVisitedCount = Array.from(visitedIds).filter((id) => validAnimalIds.has(id)).length;
  const ratio = validVisitedCount / totalAnimals;

  const nextRunNumber = completedZooRuns + 1;
  const milestoneKey = `run_milestone_${nextRunNumber}`;

  if (ratio >= 0.8 && !badgeIds.has(milestoneKey)) {
    badgeIds.add(milestoneKey);
    completedZooRuns = nextRunNumber;
    try {
      localStorage.setItem(RANK_HISTORY_STORAGE_KEY, String(completedZooRuns));
    } catch (e) {}
    persistDailyProgressState();
    renderBadgeTierHistory();
  }
}

function renderBadgeTierHistory() {
  const pill = document.getElementById("currentTierPill");
  const ladder = document.getElementById("badgeTierLadder");
  const badgeCountEl = document.getElementById("badgeCount");
  const visitedCountEl = document.getElementById("visitedCountBadge");

  const validAnimalIds = new Set(animalsCache.map((a) => a.id));
  const cleanVisitedCount =
    animalsCache.length > 0
      ? Array.from(visitedIds).filter((id) => validAnimalIds.has(id)).length
      : visitedIds.size;

  const currentTier = getBadgeTierInfo(completedZooRuns);
  if (pill) {
    const icon = document.createElement("span");
    icon.className = "material-symbols-outlined current-tier-icon";
    icon.setAttribute("aria-hidden", "true");
    icon.textContent = currentTier.icon;

    const label = document.createElement("span");
    label.textContent = currentLang === "mm" ? currentTier.labelMm : currentTier.labelEn;
    pill.replaceChildren(icon, label);
  }
  if (badgeCountEl) badgeCountEl.textContent = String(Math.max(badgeIds.size, completedZooRuns));
  if (visitedCountEl) visitedCountEl.textContent = String(cleanVisitedCount);

  if (!ladder) return;
  const tiers = [
    { run: 1, en: "Bronze", mm: "ကြေးနီ", subMm: "၁ ခေါက်", icon: "military_tech" },
    { run: 2, en: "Silver", mm: "ငွေ", subMm: "၂ ခေါက်", icon: "workspace_premium" },
    { run: 3, en: "Gold", mm: "ရွှေ", subMm: "၃ ခေါက်", icon: "workspace_premium" },
    { run: 4, en: "Platinum", mm: "ပလက်တီနမ်", subMm: "၄ ခေါက်", icon: "diamond" },
    {
      run: 5,
      en: completedZooRuns >= 5 ? `Platinum ×${completedZooRuns - 3}` : "Platinum ×2",
      mm: completedZooRuns >= 5 ? `ပလက်တီနမ် ×${completedZooRuns - 3}` : "ပလက်တီနမ် ×2",
      subMm: completedZooRuns >= 5 ? `${completedZooRuns} ခေါက်` : "၅ ခေါက်+",
      icon: "stars",
    },
  ];

  ladder.innerHTML = tiers
    .map((t) => {
      const unlocked = completedZooRuns >= t.run;
      const isCurrent =
        (t.run < 5 && completedZooRuns === t.run) || (t.run === 5 && completedZooRuns >= 5);
      return `
        <div class="p-3 rounded-2xl border transition-all ${
          isCurrent
            ? "bg-primary text-on-primary border-primary shadow-md scale-[1.02]"
            : unlocked
            ? "bg-surface-container-lowest text-primary border-primary/40"
            : "bg-surface-container-lowest/60 text-outline border-outline-variant/40 opacity-75"
        }">
          <div class="flex items-center justify-between">
            <span class="material-symbols-outlined tier-icon" aria-hidden="true">${t.icon}</span>
            <span class="text-[10px] font-extrabold px-2 py-0.5 rounded-full ${
              unlocked ? "bg-secondary-container text-on-secondary-container" : "bg-surface-container text-outline"
            }">${unlocked ? (currentLang === "mm" ? "ရရှိပြီး" : "UNLOCKED") : (currentLang === "mm" ? "မရသေး" : "LOCKED")}</span>
          </div>
          <div class="font-display font-bold text-sm mt-1.5">${currentLang === "mm" ? t.mm : t.en}</div>
          <div class="text-[11px] opacity-85">${currentLang === "mm" ? t.subMm : `${t.run} Run${t.run > 1 ? "s" : ""}`}</div>
        </div>
      `;
    })
    .join("");
}

// ---------------- SMART VISIT VERIFICATION ----------------
function ensureActivityRec(key) {
  if (!key) return null;
  if (!enclosureActivity[key]) {
    enclosureActivity[key] = {
      enteredAt: Date.now(),
      totalMs: 0,
      aiScanned: false,
      qrScanned: false,
      infoViewed: false,
      chatAsked: false,
    };
  }
  return enclosureActivity[key];
}

function recordActivitySignal(key, signalType) {
  if (!key) return;
  const rec = ensureActivityRec(key);
  if (!rec) return;
  if (signalType === "ai") rec.aiScanned = true;
  if (signalType === "qr") rec.qrScanned = true;
  if (signalType === "info") rec.infoViewed = true;
  if (signalType === "chat") rec.chatAsked = true;
  checkAndConfirmVisit(key);
}

function checkAndConfirmVisit(nodeKey) {
  const rec = enclosureActivity[nodeKey];
  if (!rec) return;
  const hasEngagement = rec.aiScanned || rec.qrScanned || rec.infoViewed;
  const stayedLongEnough = rec.totalMs >= 20000;

  if (hasEngagement || stayedLongEnough) {
    const matchedAnimal = findAnimalForNodeKey(nodeKey);
    if (matchedAnimal && !visitedIds.has(matchedAnimal.id)) {
      recordVisitProgress(matchedAnimal.id, false);
    }
  }
}

function findAnimalForNodeKey(nodeKey) {
  if (!nodeKey) return null;
  const nObj = zooDataState.nodeMap[nodeKey];
  const label = (nObj?.label_mm || nObj?.label_en || "").toLowerCase();
  return (
    animalsCache.find(
      (a) =>
        a.zone?.code === nodeKey ||
        (a.name_mm && label.includes(a.name_mm.toLowerCase())) ||
        (a.name_en && label.includes(a.name_en.toLowerCase()))
    ) || null
  );
}

setInterval(() => {
  const now = Date.now();
  const delta = Math.min(5000, now - lastPresenceTickMs);
  lastPresenceTickMs = now;

  const currKey = zooDataState.userNodeKey;
  if (currKey) {
    const rec = ensureActivityRec(currKey);
    if (rec) {
      rec.totalMs += delta;
      checkAndConfirmVisit(currKey);
    }
  }
}, 2000);

// ---------------- BURMESE VOICE (TTS) + BOTTOM BLUR NOTIFICATION ----------------
function announceStepInBurmese(stepText, isFinal = false) {
  if (!stepText) return;
  lastSpokenAnnouncement = stepText;

  const toast = document.getElementById("mapBlurStepNoti");
  const titleEl = document.getElementById("mapBlurStepTitle");
  const textEl = document.getElementById("mapBlurStepText");

  if (toast && titleEl && textEl) {
    titleEl.textContent = isFinal ? "ရောက်ရှိပါပြီ • Arrival Alert" : "လမ်းညွှန် • Step Update";
    textEl.textContent = stepText;
    toast.classList.remove("hidden");
  }

  if ("speechSynthesis" in window) {
    try {
      window.speechSynthesis.cancel();
      const utter = new SpeechSynthesisUtterance(stepText);
      utter.lang = "my-MM";
      utter.rate = 0.95;
      window.speechSynthesis.speak(utter);
    } catch (e) {}
  }
}

window.replayCurrentStepVoice = function () {
  if (lastSpokenAnnouncement) announceStepInBurmese(lastSpokenAnnouncement, false);
};

// ---------------- DYNAMIC BOTTOM BLUR SHEETS ----------------
function openBottomBlurSheet(sheetId) {
  const backdrop = document.getElementById("dynamicBlurBackdrop");
  const sheet = document.getElementById(sheetId);
  if (!sheet) return;

  if (sheetId === "historySheet") renderHistorySheetContent();
  if (sheetId === "kidsQrSheet") renderKidsMemoryAlbum();

  document.querySelectorAll(".dynamic-bottom-sheet").forEach((s) => {
    if (s.id !== sheetId) {
      s.classList.remove("sheet-open");
      s.classList.add("hidden");
    }
  });

  if (backdrop) backdrop.classList.remove("hidden");
  sheet.classList.remove("hidden");
  void sheet.offsetWidth;
  sheet.classList.add("sheet-open");

  if (sheetId === "mapStageColumn") {
    mapStageVisible = true;
    updateEditorToolbarUI();
    if (!leafletMap) {
      initLeafletInstance();
    } else {
      renderMapLayers();
      setTimeout(() => leafletMap.invalidateSize(), 200);
    }
  }
}

function closeBottomBlurSheet(sheetId) {
  const sheet = document.getElementById(sheetId);
  if (sheet) {
    sheet.classList.remove("sheet-open");
    sheet.classList.add("hidden");
  }

  if (sheetId === "mapStageColumn") mapStageVisible = false;
  if (sheetId === "kidsQrSheet") {
    stopKidsQrCamera();
    stopKidAlbumCamera();
    cancelKidStorySpeech();
  }
  if (sheetId === "aiLensSheet") stopVisionCamera();

  const anyOpen = Array.from(document.querySelectorAll(".dynamic-bottom-sheet")).some(
    (s) => !s.classList.contains("hidden")
  );
  const backdrop = document.getElementById("dynamicBlurBackdrop");
  if (backdrop && !anyOpen) backdrop.classList.add("hidden");
}

function closeAllBottomBlurSheets() {
  document.querySelectorAll(".dynamic-bottom-sheet").forEach((s) => closeBottomBlurSheet(s.id));
}

function setupHeroCarousel() {
  const carousel = document.getElementById("heroCarousel");
  if (!carousel) return;

  const carouselRegion = carousel.parentElement;
  if (!carouselRegion) return;
  const slides = Array.from(carousel.querySelectorAll("[data-hero-slide]"));
  const dots = Array.from(carouselRegion.querySelectorAll("[data-hero-dot]"));
  if (slides.length < 2 || dots.length !== slides.length) return;

  const previousButton = carouselRegion.querySelector("[data-hero-previous]");
  const nextButton = carouselRegion.querySelector("[data-hero-next]");
  let activeIndex = 0;
  let autoplayTimer = null;
  let interactionPaused = false;

  const showSlide = (index) => {
    activeIndex = (index + slides.length) % slides.length;
    slides.forEach((slide, slideIndex) => {
      const isActive = slideIndex === activeIndex;
      slide.classList.toggle("is-active", isActive);
      slide.setAttribute("aria-hidden", String(!isActive));
      dots[slideIndex].classList.toggle("is-active", isActive);
      dots[slideIndex].setAttribute("aria-current", String(isActive));
    });
  };

  const stopAutoplay = () => {
    if (autoplayTimer === null) return;
    window.clearInterval(autoplayTimer);
    autoplayTimer = null;
  };

  const startAutoplay = () => {
    if (
      autoplayTimer !== null ||
      interactionPaused ||
      document.hidden ||
      window.matchMedia("(prefers-reduced-motion: reduce)").matches
    ) return;
    autoplayTimer = window.setInterval(() => showSlide(activeIndex + 1), 4000);
  };

  const manuallyShowSlide = (index) => {
    showSlide(index);
    stopAutoplay();
    startAutoplay();
  };
  const pauseForInteraction = () => {
    interactionPaused = true;
    stopAutoplay();
  };
  const resumeAfterInteraction = () => {
    interactionPaused = false;
    startAutoplay();
  };

  if (previousButton) previousButton.addEventListener("click", () => manuallyShowSlide(activeIndex - 1));
  if (nextButton) nextButton.addEventListener("click", () => manuallyShowSlide(activeIndex + 1));
  dots.forEach((dot, index) => dot.addEventListener("click", () => manuallyShowSlide(index)));

  carouselRegion.addEventListener("mouseenter", pauseForInteraction);
  carouselRegion.addEventListener("mouseleave", resumeAfterInteraction);
  carouselRegion.addEventListener("focusin", pauseForInteraction);
  carouselRegion.addEventListener("focusout", (event) => {
    if (!carouselRegion.contains(event.relatedTarget)) resumeAfterInteraction();
  });
  document.addEventListener("visibilitychange", () => {
    if (document.hidden) stopAutoplay();
    else startAutoplay();
  });

  startAutoplay();
}

function setupNavigationAndSheets() {
  const backdrop = document.getElementById("dynamicBlurBackdrop");
  if (backdrop) backdrop.addEventListener("click", closeAllBottomBlurSheets);

  const sideDrawer = document.getElementById("mobileSideNavDrawer");
  const sideBackdrop = document.getElementById("mobileSideNavBackdrop");
  const openSideBtn = document.getElementById("mobileSideNavOpenBtn");
  const closeSideBtn = document.getElementById("mobileSideNavCloseBtn");

  const openSideDrawer = () => {
    if (sideBackdrop) sideBackdrop.classList.remove("hidden");
    if (sideDrawer) sideDrawer.classList.remove("-translate-x-full");
  };
  const closeSideDrawer = () => {
    if (sideDrawer) sideDrawer.classList.add("-translate-x-full");
    if (sideBackdrop) sideBackdrop.classList.add("hidden");
  };

  if (openSideBtn) openSideBtn.addEventListener("click", openSideDrawer);
  if (closeSideBtn) closeSideBtn.addEventListener("click", closeSideDrawer);
  if (sideBackdrop) sideBackdrop.addEventListener("click", closeSideDrawer);
  document.querySelectorAll('#mobileSideNavDrawer a[href^="#"]').forEach((link) => {
    link.addEventListener("click", closeSideDrawer);
  });

  document.querySelectorAll("[data-nav-target]").forEach((btn) => {
    btn.addEventListener("click", (e) => {
      e.preventDefault();
      const targetId = btn.getAttribute("data-nav-target");
      document.querySelectorAll(".top-nav-link").forEach((el) => {
        el.classList.toggle("active", el.getAttribute("data-nav-target") === targetId);
      });
      closeAllBottomBlurSheets();
      closeSideDrawer();
      const targetEl = document.getElementById(targetId);
      if (targetEl) targetEl.scrollIntoView({ behavior: "smooth", block: "start" });
    });
  });

  const historyBtn = document.getElementById("openHistorySheetBtn");
  if (historyBtn) historyBtn.addEventListener("click", () => openBottomBlurSheet("historySheet"));

  const momoFabBtn = document.getElementById("elephantMascotBtn");
  if (momoFabBtn) momoFabBtn.addEventListener("click", () => toggleMomoCornerChat());

  const closeMomoChatBtn = document.getElementById("closeMomoChatBtn");
  if (closeMomoChatBtn) closeMomoChatBtn.addEventListener("click", () => toggleMomoCornerChat(false));

  const qrBtn = document.getElementById("openKidsQrScannerBtn");
  if (qrBtn) {
    qrBtn.addEventListener("click", () => {
      resetKidsQrToScannerView();
      openBottomBlurSheet("kidsQrSheet");
    });
  }

  const lensBtn = document.getElementById("openAiLensSheetBtn");
  if (lensBtn) lensBtn.addEventListener("click", () => openBottomBlurSheet("aiLensSheet"));

  const habitatsBtn = document.getElementById("openHabitatsSheetBtn");
  if (habitatsBtn) habitatsBtn.addEventListener("click", () => openBottomBlurSheet("habitatsSheet"));

  const kidsSheetBackBtn = document.getElementById("kidsSheetBackBtn");
  if (kidsSheetBackBtn) {
    kidsSheetBackBtn.addEventListener("click", () => {
      if (activeKidModule && !document.getElementById("kidsLearningStage")?.classList.contains("hidden")) {
        resetKidsQrToScannerView();
      } else {
        closeBottomBlurSheet("kidsQrSheet");
      }
    });
  }

  const kidsBackToScanBtn = document.getElementById("kidsBackToScanBtn");
  if (kidsBackToScanBtn) kidsBackToScanBtn.addEventListener("click", resetKidsQrToScannerView);

  const saveAndReturnBtn = document.getElementById("kidsSaveAndReturnScanBtn");
  if (saveAndReturnBtn) {
    saveAndReturnBtn.addEventListener("click", async () => {
      try {
        if (pendingQuizBadge?.animalId) {
          await recordVisitProgress(pendingQuizBadge.animalId, true);
        }
        if (pendingQuizBadge?.speciesId) saveKidsQrBadge(pendingQuizBadge);
        pendingQuizBadge = null;
        resetKidsQrToScannerView();
      } catch (error) {
        console.error("Kids quiz badge could not be saved:", error);
        const feedback = document.getElementById("kidsQuizFeedback");
        if (feedback) {
          feedback.textContent =
            currentLang === "mm"
              ? "Badge ကို သိမ်းဆည်း၍မရပါ။ ထပ်မံကြိုးစားပါ။"
              : "Could not save the badge. Please try again.";
        }
      }
    });
  }
}

// ---------------- INITIALIZATION ----------------
document.addEventListener("DOMContentLoaded", async () => {
  const isRoutePage = document.body.dataset.page === "route";
  setupHeroCarousel();
  try {
    currentLang = localStorage.getItem(LANGUAGE_STORAGE_KEY) === "mm" ? "mm" : "en";
  } catch (error) {
    console.error("Language preference could not be loaded:", error);
  }

  checkAndApplyDailyReset();
  loadCompletedZooRuns();
  setupNavigationAndSheets();
  setupLanguageSwitcher();
  setupKidsQrLanguageToggle();
  setupLayerSwitcherButtons();
  applyLanguageToUI();
  await loadMapOverview();
  try {
    await loadAnimals();
  } catch (error) {
    console.error("Animal data could not be loaded:", error);
  }
  await loadVisitorProgress();
  renderBadgeTierHistory();
  renderKidsMemoryAlbum();
  if (isRoutePage) setupMapControls();
  setupVisionControls();
  normalizeAllVisionPreviews();
  setupKidsQrCameraControls();
  setupKidsMemoryCameraControls();
  setupChatControls();
  if (isRoutePage) {
    setupAutocompleteInputs();
    const params = new URLSearchParams(window.location.search);
    const requestedStart = params.get("start");
    const startSelect = document.getElementById("startNodeSelect");
    if (requestedStart && startSelect && Array.from(startSelect.options).some((option) => option.value === requestedStart)) {
      selectNodeFromAutocomplete("start", requestedStart);
    }

    const destination = params.get("destination");
    if (destination) navigateToZone(destination);
  }
});

function setupLanguageSwitcher() {
  const toggleBtn = document.getElementById("langToggle");
  const switcher = document.getElementById("languageSwitcher");
  const options = document.getElementById("languageOptions");
  if (!toggleBtn || !switcher || !options) return;

  const setOpen = (isOpen) => {
    toggleBtn.setAttribute("aria-expanded", String(isOpen));
    options.classList.toggle("hidden", !isOpen);
  };

  updateLanguageSwitcherUI();

  toggleBtn.addEventListener("click", () => {
    setOpen(toggleBtn.getAttribute("aria-expanded") !== "true");
  });

  options.querySelectorAll("[data-language]").forEach((option) => {
    option.addEventListener("click", () => {
      const selectedLanguage = option.getAttribute("data-language");
      if (selectedLanguage !== "en" && selectedLanguage !== "mm") return;
      setCurrentLanguage(selectedLanguage);
      setOpen(false);
      toggleBtn.focus();
    });
  });

  document.addEventListener("click", (event) => {
    if (!switcher.contains(event.target)) setOpen(false);
  });

  document.addEventListener("keydown", (event) => {
    if (event.key === "Escape" && toggleBtn.getAttribute("aria-expanded") === "true") {
      setOpen(false);
      toggleBtn.focus();
    }
  });
}

function setupKidsQrLanguageToggle() {
  const englishButton = document.getElementById("kidsQrLangEnBtn");
  const burmeseButton = document.getElementById("kidsQrLangMmBtn");
  if (!englishButton || !burmeseButton) return;

  englishButton.addEventListener("click", () => setCurrentLanguage("en"));
  burmeseButton.addEventListener("click", () => setCurrentLanguage("mm"));
  updateKidsQrLanguageButtons();
}

function setCurrentLanguage(language) {
  if (language !== "en" && language !== "mm") return;
  if (language === currentLang) return;
  currentLang = language;
  try {
    localStorage.setItem(LANGUAGE_STORAGE_KEY, currentLang);
  } catch (error) {
    console.error("Language preference could not be saved:", error);
  }
  applyLanguageToUI();
}

function updateLanguageSwitcherUI() {
  const flag = document.getElementById("languageCurrentFlag");
  const label = document.getElementById("languageCurrentLabel");
  if (flag) {
    flag.src =
      currentLang === "mm"
        ? "assets/Flag_of_Myanmar.svg.webp"
        : "assets/Flag_of_the_United_States.svg.webp";
  }
  if (label) label.textContent = currentLang === "mm" ? "မြန်မာ" : "English";

  document.querySelectorAll("#languageOptions [data-language]").forEach((option) => {
    option.setAttribute("aria-pressed", String(option.getAttribute("data-language") === currentLang));
  });
}

function updateKidsQrLanguageButtons() {
  const englishButton = document.getElementById("kidsQrLangEnBtn");
  const burmeseButton = document.getElementById("kidsQrLangMmBtn");
  if (!englishButton || !burmeseButton) return;

  const activeClass =
    "px-3 py-1 rounded-full text-xs font-bold bg-primary text-on-primary cursor-pointer";
  const inactiveClass =
    "px-3 py-1 rounded-full text-xs font-bold text-on-surface hover:bg-surface-container cursor-pointer";
  englishButton.className = currentLang === "en" ? activeClass : inactiveClass;
  burmeseButton.className = currentLang === "mm" ? activeClass : inactiveClass;
  englishButton.setAttribute("aria-pressed", String(currentLang === "en"));
  burmeseButton.setAttribute("aria-pressed", String(currentLang === "mm"));
}

function applyLanguageToUI() {
  document.documentElement.lang = currentLang === "mm" ? "my" : "en";
  document.querySelectorAll("[data-en]").forEach((el) => {
    el.textContent = currentLang === "mm" ? el.getAttribute("data-mm") : el.getAttribute("data-en");
  });
  updateLanguageSwitcherUI();
  updateKidsQrLanguageButtons();
  populateZoneDropdowns();
  renderAnimalsGrid();
  renderBadgeTierHistory();
  if (activeKidModule) renderKidsStage(activeKidModule);
  if (mapStageVisible) renderMapLayers();
  const currNode = zooDataState.nodeMap[zooDataState.userNodeKey];
  if (currNode) updateNoteForNode(currNode);
  if (zooDataState.liveCustomX != null && zooDataState.liveCustomY != null) {
    updateArrivalAlert(zooDataState.liveCustomX, zooDataState.liveCustomY);
  }
}

function revealMapStage(showRouteOnly = false) {
  routeOnlyNodesMode = showRouteOnly;
  if (showRouteOnly) {
    draggableNodesEnabled = false;
    pendingConnectFromKey = null;
  }
  updateEditorToolbarUI();
  openBottomBlurSheet("mapStageColumn");
}

// ---------------- 3-MODE MAP SWITCHER ----------------
function setupLayerSwitcherButtons() {
  const satBtn = document.getElementById("layerSatelliteBtn");
  const origBtn = document.getElementById("layerOriginalBtn");
  const custBtn = document.getElementById("layerCustomBtn");

  const syncButtons = () => {
    const activeCls = "px-3 py-1 rounded-full text-xs font-bold bg-primary text-on-primary cursor-pointer";
    const idleCls = "px-3 py-1 rounded-full text-xs font-bold text-on-surface hover:bg-surface-container cursor-pointer";
    if (satBtn) satBtn.className = mapLayerMode === "satellite" ? activeCls : idleCls;
    if (origBtn) origBtn.className = mapLayerMode === "original" ? activeCls : idleCls;
    if (custBtn) custBtn.className = mapLayerMode === "custom" ? activeCls : idleCls;
  };

  if (satBtn) {
    satBtn.addEventListener("click", () => {
      mapLayerMode = "satellite";
      syncButtons();
      recreateLeafletForActiveLayerMode();
    });
  }
  if (origBtn) {
    origBtn.addEventListener("click", () => {
      mapLayerMode = "original";
      syncButtons();
      recreateLeafletForActiveLayerMode();
    });
  }
  if (custBtn) {
    custBtn.addEventListener("click", () => {
      mapLayerMode = "custom";
      syncButtons();
      recreateLeafletForActiveLayerMode();
    });
  }
}

function buildCustomDrawnMapSvgDataUrl() {
  const svg = `
  <svg xmlns="http://www.w3.org/2000/svg" width="1000" height="1000" viewBox="0 0 1000 1000">
    <rect width="1000" height="1000" fill="#eef6e6"/>
    <ellipse cx="420" cy="440" rx="115" ry="70" fill="#93c5fd" stroke="#3b82f6" stroke-width="3"/>
    <text x="420" y="445" text-anchor="middle" font-size="18" font-weight="bold" fill="#1e3a8a">North Lake</text>
    <ellipse cx="620" cy="680" rx="125" ry="80" fill="#93c5fd" stroke="#3b82f6" stroke-width="3"/>
    <text x="620" y="685" text-anchor="middle" font-size="18" font-weight="bold" fill="#1e3a8a">South Lake</text>
    <text x="500" y="70" text-anchor="middle" font-size="26" font-weight="bold" fill="#003629">Yangon Zoo Road Network</text>
  </svg>`;
  return "data:image/svg+xml;charset=utf-8," + encodeURIComponent(svg.trim());
}

function recreateLeafletForActiveLayerMode() {
  if (!mapStageVisible) return;
  initLeafletInstance();
}

// ---------------- MAP TOOLBAR & EDITOR MODE TOGGLE ----------------
function updateEditorToolbarUI() {
  const statusEl = document.getElementById("editorModeHint");
  const toggleEditBtn = document.getElementById("toggleEditorModeBtn");
  const editorToolsWrap = document.getElementById("editorToolsWrap");

  if (toggleEditBtn) {
    toggleEditBtn.textContent = draggableNodesEnabled ? "Done Editing" : "Edit Map";
    toggleEditBtn.className = draggableNodesEnabled ? "btn btn-accent" : "btn btn-secondary";
  }
  if (editorToolsWrap) {
    editorToolsWrap.style.display = draggableNodesEnabled ? "inline-flex" : "none";
  }

  const modes = [
    { id: "toolDragBtn", mode: "drag" },
    { id: "toolAddJuncBtn", mode: "add_junction" },
    { id: "toolConnectBtn", mode: "connect_edge" },
    { id: "toolDeleteBtn", mode: "delete" },
  ];

  modes.forEach(({ id, mode }) => {
    const b = document.getElementById(id);
    if (!b) return;
    const active = draggableNodesEnabled && editorToolMode === mode;
    b.className = active ? "btn btn-accent" : "btn btn-secondary";
  });

  if (!statusEl) return;
  if (!draggableNodesEnabled) {
    statusEl.style.display = "none";
    return;
  }

  statusEl.style.display = "block";
  const coordLabel = mapLayerMode === "custom" ? "Custom Map (X/Y)" : "Real GPS (Lat/Lng)";
  if (editorToolMode === "drag") {
    statusEl.textContent = `[${coordLabel}] Drag junction/pin • Click road line to add bend`;
  } else if (editorToolMode === "add_junction") {
    statusEl.textContent = `[${coordLabel}] Click road intersection to add junction`;
  } else if (editorToolMode === "connect_edge") {
    statusEl.textContent = pendingConnectFromKey
      ? `Connect Edge: Selected [${pendingConnectFromKey}] -> Click target node`
      : "Connect Edge: Click first node, then second node";
  } else if (editorToolMode === "delete") {
    statusEl.textContent = "Delete Mode: Click any junction or road line to delete";
  }
}

function ensureMapToolbar() {
  const mapStage = document.getElementById("mapStageColumn");
  if (!mapStage || document.getElementById("mapToolbarRow")) return;
  const mapBox = document.getElementById("zooMap");
  if (!mapBox || !mapBox.parentNode) return;

  const toolbar = document.createElement("div");
  toolbar.id = "mapToolbarRow";
  toolbar.style.cssText = "display:flex;justify-content:flex-end;align-items:center;gap:6px;flex-wrap:wrap;margin-bottom:6px;";

  const btnGroup = document.createElement("div");
  btnGroup.style.cssText = "display:flex;gap:6px;flex-wrap:wrap;align-items:center;";

  const rotateBtn = document.createElement("button");
  rotateBtn.type = "button";
  rotateBtn.className = "btn btn-secondary";
  rotateBtn.textContent = "Rotate Map";
  rotateBtn.onclick = () => {
    mapRotationDeg = (mapRotationDeg + 90) % 360;
    const inner = document.getElementById("leafletRotateInner");
    if (inner) inner.style.transform = `rotate(${mapRotationDeg}deg)`;
    if (leafletMap) setTimeout(() => leafletMap.invalidateSize(), 150);
  };

  const gpsBtn = document.createElement("button");
  gpsBtn.id = "realGpsBtn";
  gpsBtn.type = "button";
  gpsBtn.className = "btn btn-primary";
  gpsBtn.textContent = "My GPS: OFF";
  gpsBtn.onclick = () => toggleRealDeviceGps(gpsBtn);

  const toggleEditBtn = document.createElement("button");
  toggleEditBtn.id = "toggleEditorModeBtn";
  toggleEditBtn.type = "button";
  toggleEditBtn.className = "btn btn-secondary";
  toggleEditBtn.textContent = "Edit Map";
  toggleEditBtn.onclick = () => {
    draggableNodesEnabled = !draggableNodesEnabled;
    if (draggableNodesEnabled) {
      routeOnlyNodesMode = false;
      editorToolMode = "drag";
    }
    pendingConnectFromKey = null;
    updateEditorToolbarUI();
    renderMapLayers();
  };

  const editorToolsWrap = document.createElement("span");
  editorToolsWrap.id = "editorToolsWrap";
  editorToolsWrap.style.cssText = "display:none;gap:6px;flex-wrap:wrap;align-items:center;";

  const toolDragBtn = document.createElement("button");
  toolDragBtn.id = "toolDragBtn";
  toolDragBtn.type = "button";
  toolDragBtn.textContent = "Move";
  toolDragBtn.onclick = () => {
    editorToolMode = "drag";
    pendingConnectFromKey = null;
    updateEditorToolbarUI();
    renderMapLayers();
  };

  const toolAddJuncBtn = document.createElement("button");
  toolAddJuncBtn.id = "toolAddJuncBtn";
  toolAddJuncBtn.type = "button";
  toolAddJuncBtn.textContent = "Add Junction";
  toolAddJuncBtn.onclick = () => {
    editorToolMode = "add_junction";
    pendingConnectFromKey = null;
    updateEditorToolbarUI();
    renderMapLayers();
  };

  const toolConnectBtn = document.createElement("button");
  toolConnectBtn.id = "toolConnectBtn";
  toolConnectBtn.type = "button";
  toolConnectBtn.textContent = "Connect";
  toolConnectBtn.onclick = () => {
    editorToolMode = "connect_edge";
    pendingConnectFromKey = null;
    updateEditorToolbarUI();
    renderMapLayers();
  };

  const toolDeleteBtn = document.createElement("button");
  toolDeleteBtn.id = "toolDeleteBtn";
  toolDeleteBtn.type = "button";
  toolDeleteBtn.textContent = "Delete";
  toolDeleteBtn.onclick = () => {
    editorToolMode = "delete";
    pendingConnectFromKey = null;
    updateEditorToolbarUI();
    renderMapLayers();
  };

  const exportBtn = document.createElement("button");
  exportBtn.id = "exportCoordsBtn";
  exportBtn.type = "button";
  exportBtn.className = "btn btn-secondary";
  exportBtn.textContent = "💾 Save";
  exportBtn.onclick = () => window.exportNodes();

  editorToolsWrap.appendChild(toolDragBtn);
  editorToolsWrap.appendChild(toolAddJuncBtn);
  editorToolsWrap.appendChild(toolConnectBtn);
  editorToolsWrap.appendChild(toolDeleteBtn);
  editorToolsWrap.appendChild(exportBtn);

  btnGroup.appendChild(rotateBtn);
  btnGroup.appendChild(gpsBtn);
  btnGroup.appendChild(toggleEditBtn);
  btnGroup.appendChild(editorToolsWrap);
  toolbar.appendChild(btnGroup);

  mapBox.parentNode.insertBefore(toolbar, mapBox);

  const hintBar = document.createElement("div");
  hintBar.id = "editorModeHint";
  hintBar.style.cssText = "display:none;font-size:12px;color:#334155;background:#fef9c3;border:1px solid #fde047;padding:5px 10px;border-radius:8px;margin-bottom:8px;";
  mapBox.parentNode.insertBefore(hintBar, mapBox);

  updateEditorToolbarUI();
}

function applyMapTileStyle() {
  if (!leafletMap) return;
  if (baseTileLayer) {
    leafletMap.removeLayer(baseTileLayer);
    baseTileLayer = null;
  }
  if (labelTileLayer) {
    leafletMap.removeLayer(labelTileLayer);
    labelTileLayer = null;
  }
  if (customImageOverlay) {
    leafletMap.removeLayer(customImageOverlay);
    customImageOverlay = null;
  }

  if (mapLayerMode === "custom") {
    customImageOverlay = L.imageOverlay(buildCustomDrawnMapSvgDataUrl(), CUSTOM_MAP_BOUNDS).addTo(leafletMap);
    leafletMap.fitBounds(CUSTOM_MAP_BOUNDS);
  } else if (mapLayerMode === "satellite") {
    baseTileLayer = L.tileLayer(
      "https://server.arcgisonline.com/ArcGIS/rest/services/World_Imagery/MapServer/tile/{z}/{y}/{x}",
      { maxZoom: 19, attribution: "Imagery &copy; Esri" }
    ).addTo(leafletMap);

    labelTileLayer = L.tileLayer(
      "https://server.arcgisonline.com/ArcGIS/rest/services/Reference/World_Boundaries_and_Places/MapServer/tile/{z}/{y}/{x}",
      { maxZoom: 19, opacity: 0.85 }
    ).addTo(leafletMap);
  } else {
    baseTileLayer = L.tileLayer("https://{s}.tile.openstreetmap.org/{z}/{x}/{y}.png", {
      maxZoom: 19,
      attribution: "&copy; OpenStreetMap",
    }).addTo(leafletMap);
  }
}

function toggleRealDeviceGps(btn) {
  if (gpsWatchId !== null) {
    navigator.geolocation.clearWatch(gpsWatchId);
    gpsWatchId = null;
    btn.textContent = "My GPS: OFF";
    btn.className = "btn btn-primary";
    return;
  }

  if (!("geolocation" in navigator)) {
    alert(currentLang === "mm" ? "သင့်ဖုန်း/Browser တွင် GPS မရနိုင်ပါ။" : "Geolocation is not supported on this device.");
    return;
  }

  btn.textContent = "📡 Locating...";
  gpsWatchId = navigator.geolocation.watchPosition(
    (pos) => {
      btn.textContent = "My GPS: LIVE";
      btn.className = "btn btn-accent";

      const { latitude, longitude } = pos.coords;
      const customPt = realToCustomXY(latitude, longitude);
      zooDataState.liveRealLat = latitude;
      zooDataState.liveRealLng = longitude;
      zooDataState.liveCustomX = customPt.x;
      zooDataState.liveCustomY = customPt.y;

      let nearest = null;
      let minD = Infinity;
      for (const n of zooDataState.nodes) {
        if (n.node_type === "yellow_road") continue;
        ensureNodeDualCoords(n);
        const d = Math.hypot((n.real_lat || 0) - latitude, (n.real_lng || 0) - longitude);
        if (d < minD) {
          minD = d;
          nearest = n;
        }
      }
      if (nearest) {
        zooDataState.userNodeKey = nearest.node_key;
        if (lastTrackedZoneKey !== nearest.node_key) {
          lastTrackedZoneKey = nearest.node_key;
          ensureActivityRec(nearest.node_key);
        }
        updateNoteForNode(nearest);
        const sel = document.getElementById("startNodeSelect");
        if (sel && Array.from(sel.options).some((o) => o.value === nearest.node_key)) {
          sel.value = nearest.node_key;
        }
      }
      updateArrivalAlert(customPt.x, customPt.y);
      updateUserMarkerPosition();
    },
    (err) => {
      alert(
        currentLang === "mm"
          ? "GPS တည်နေရာ ဖွင့်ထားကြောင်း စစ်ဆေးပါ (Location Permission ခွင့်ပြုပေးပါ)။"
          : `GPS Error: ${err.message}. Please allow Location permission.`
      );
      gpsWatchId = null;
      btn.textContent = "My GPS: OFF";
      btn.className = "btn btn-primary";
    },
    { enableHighAccuracy: true, maximumAge: 2000, timeout: 10000 }
  );
}

function initLeafletInstance() {
  const container = document.getElementById("zooMap");
  if (!container || typeof L === "undefined") return;

  if (leafletMap) {
    leafletMap.remove();
    leafletMap = null;
  }

  container.className = "map-box";
  container.style.width = "100%";
  container.style.height = "100%";
  container.style.overflow = "hidden";
  container.style.position = "relative";
  container.innerHTML = `
    <div id="leafletRotateInner" style="width:100%;height:100%;transition:transform 0.3s ease;transform:rotate(${mapRotationDeg}deg);"></div>
  `;

  if (mapLayerMode === "custom") {
    leafletMap = L.map("leafletRotateInner", {
      crs: L.CRS.Simple,
      minZoom: -1,
      maxZoom: 2,
      zoomControl: true,
    });
  } else {
    const centerLat = Number(zooDataState.liveRealLat || 16.792);
    const centerLng = Number(zooDataState.liveRealLng || 96.159);
    leafletMap = L.map("leafletRotateInner", {
      minZoom: 15,
      maxZoom: 19,
      zoomControl: true,
    }).setView([centerLat, centerLng], 17);
  }

  applyMapTileStyle();

  leafletMap.on("click", (e) => {
    if (!draggableNodesEnabled || editorToolMode !== "add_junction") return;
    const coord = fromLeafletLatLngToActiveCoord(e.latlng);
    const newKey = generateNextJunctionKey();
    const newNode = {
      node_key: newKey,
      label_en: newKey,
      label_mm: newKey,
      node_type: "yellow_road",
      real_lat: coord.mode === "real" ? coord.real_lat : customToRealLatLng(coord.custom_x, coord.custom_y)[0],
      real_lng: coord.mode === "real" ? coord.real_lng : customToRealLatLng(coord.custom_x, coord.custom_y)[1],
      custom_x: coord.mode === "custom" ? coord.custom_x : realToCustomXY(coord.real_lat, coord.real_lng).x,
      custom_y: coord.mode === "custom" ? coord.custom_y : realToCustomXY(coord.real_lat, coord.real_lng).y,
    };
    ensureNodeDualCoords(newNode);
    zooDataState.nodes.push(newNode);
    rebuildNodeMap();
    renderMapLayers();
  });

  edgesLayer = L.layerGroup().addTo(leafletMap);
  markersLayer = L.layerGroup().addTo(leafletMap);
  routeLayerGroup = L.layerGroup().addTo(leafletMap);
  renderMapLayers();
  setTimeout(() => leafletMap.invalidateSize(), 120);
}

function updateConnectedEdgesForNode(nodeKey) {
  edgePolylines.forEach(({ edge, from, to, line }) => {
    if (from === nodeKey || to === nodeKey) {
      const a = zooDataState.nodeMap[from];
      const b = zooDataState.nodeMap[to];
      if (a && b) line.setLatLngs(getEdgeLatLngs(edge, a, b));
    }
  });

  if (Array.isArray(zooDataState.routePathKeys) && zooDataState.routePathKeys.includes(nodeKey)) {
    drawGoogleStyleRoute();
  }
}

function buildRouteLatLngs(routeKeys) {
  const pts = [];
  for (let i = 0; i < routeKeys.length; i++) {
    const curr = zooDataState.nodeMap[routeKeys[i]];
    if (!curr) continue;
    if (i === 0) pts.push(toLeafletLatLngFromNode(curr));
    if (i < routeKeys.length - 1) {
      const nextKey = routeKeys[i + 1];
      const next = zooDataState.nodeMap[nextKey];
      if (!next) continue;

      const forwardEdge = zooDataState.edges.find(
        (ed) => ed.from_node === curr.node_key && ed.to_node === nextKey
      );
      const reverseEdge = !forwardEdge
        ? zooDataState.edges.find((ed) => ed.from_node === nextKey && ed.to_node === curr.node_key)
        : null;

      let wps = [];
      if (forwardEdge && Array.isArray(forwardEdge.waypoints) && forwardEdge.waypoints.length) {
        wps = forwardEdge.waypoints;
      } else if (reverseEdge && Array.isArray(reverseEdge.waypoints) && reverseEdge.waypoints.length) {
        wps = [...reverseEdge.waypoints].reverse();
      }

      wps.forEach((wp) => {
        const ll = toLeafletLatLngFromPoint(wp, curr);
        const prev = pts[pts.length - 1];
        if (!prev || prev[0] !== ll[0] || prev[1] !== ll[1]) {
          pts.push(ll);
        }
      });

      const nextLl = toLeafletLatLngFromNode(next);
      const lastPt = pts[pts.length - 1];
      if (!lastPt || lastPt[0] !== nextLl[0] || lastPt[1] !== nextLl[1]) {
        pts.push(nextLl);
      }
    }
  }
  return pts;
}

function drawGoogleStyleRoute() {
  if (!routeLayerGroup) return;
  routeLayerGroup.clearLayers();

  const routeKeys = zooDataState.routePathKeys || [];
  if (routeKeys.length < 2) return;

  const pts = buildRouteLatLngs(routeKeys);
  if (pts.length < 2) return;

  L.polyline(pts, {
    color: "#ffffff",
    weight: 9,
    opacity: 0.92,
    lineCap: "round",
    lineJoin: "round",
  }).addTo(routeLayerGroup);

  const mainLine = L.polyline(pts, {
    color: "#4f46e5",
    weight: 5.5,
    opacity: 1,
    lineCap: "round",
    lineJoin: "round",
  }).addTo(routeLayerGroup);

  const startIcon = L.divIcon({
    html: `<div style="width:14px;height:14px;border-radius:50%;background:#ffffff;border:3.5px solid #1e293b;box-shadow:0 2px 6px rgba(0,0,0,0.55);"></div>`,
    className: "",
    iconSize: [14, 14],
    iconAnchor: [7, 7],
  });
  L.marker(pts[0], { icon: startIcon, interactive: false }).addTo(routeLayerGroup);

  const destIcon = L.divIcon({
    html: `
      <div style="display:flex;flex-direction:column;align-items:center;transform:translateY(-14px);">
        <div style="width:26px;height:26px;border-radius:50% 50% 50% 0;background:#ea4335;border:2.5px solid #ffffff;transform:rotate(-45deg);display:flex;align-items:center;justify-content:center;box-shadow:0 3px 8px rgba(0,0,0,0.5);">
          <div style="width:8px;height:8px;border-radius:50%;background:#7f1d1d;transform:rotate(45deg);"></div>
        </div>
      </div>
    `,
    className: "",
    iconSize: [26, 26],
    iconAnchor: [13, 26],
  });
  L.marker(pts[pts.length - 1], { icon: destIcon, zIndexOffset: 900 }).addTo(routeLayerGroup);

  if (zooDataState.lastRouteMeta) {
    const midIdx = Math.floor(pts.length / 2);
    const midPt = pts[midIdx];
    const { timeMin, distM } = zooDataState.lastRouteMeta;

    const pillIcon = L.divIcon({
      html: `
        <div style="background:#234638;color:#ffffff;padding:5px 10px;border-radius:10px;border:2px solid #ffffff;box-shadow:0 4px 12px rgba(0,0,0,0.35);white-space:nowrap;font-family:'DM Sans','Noto Sans Myanmar',sans-serif;line-height:1.15;display:inline-flex;flex-direction:column;">
          <span style="font-size:12px;font-weight:800;">🚶 ${timeMin} min</span>
          <span style="font-size:10px;opacity:0.9;font-weight:600;">${distM} m</span>
        </div>
      `,
      className: "",
      iconAnchor: [38, 22],
    });
    L.marker(midPt, { icon: pillIcon, zIndexOffset: 950 }).addTo(routeLayerGroup);
  }

  return mainLine;
}

function enableEdgeWaypointDrag(edgeObj, polyline, aNode, bNode) {
  if (!draggableNodesEnabled) return;
  if (!Array.isArray(edgeObj.waypoints)) edgeObj.waypoints = [];

  polyline.on("click", (e) => {
    L.DomEvent.stopPropagation(e);
    if (editorToolMode === "delete") {
      deleteEdgeObj(edgeObj);
      return;
    }
    if (editorToolMode === "drag") {
      const coord = fromLeafletLatLngToActiveCoord(e.latlng);
      const wp =
        coord.mode === "custom"
          ? { custom_x: coord.custom_x, custom_y: coord.custom_y }
          : { real_lat: coord.real_lat, real_lng: coord.real_lng };
      edgeObj.waypoints.push(wp);
      renderMapLayers();
    }
  });

  polyline.on("contextmenu", (e) => {
    L.DomEvent.stopPropagation(e);
    deleteEdgeObj(edgeObj);
  });

  edgeObj.waypoints.forEach((wp, idx) => {
    const wpIcon = L.divIcon({
      html: `<div style="width:10px;height:10px;border-radius:50%;background:#f59e0b;border:1.5px solid #fff;box-shadow:0 1px 2px rgba(0,0,0,0.55);cursor:grab;"></div>`,
      className: "",
      iconSize: [10, 10],
      iconAnchor: [5, 5],
    });

    const wpMarker = L.marker(toLeafletLatLngFromPoint(wp, aNode), {
      icon: wpIcon,
      draggable: editorToolMode === "drag",
    }).addTo(markersLayer);

    wpMarker.on("drag", (ev) => {
      const coord = fromLeafletLatLngToActiveCoord(ev.target.getLatLng());
      edgeObj.waypoints[idx] =
        coord.mode === "custom"
          ? { custom_x: coord.custom_x, custom_y: coord.custom_y }
          : { real_lat: coord.real_lat, real_lng: coord.real_lng };
      polyline.setLatLngs(getEdgeLatLngs(edgeObj, aNode, bNode));
      drawGoogleStyleRoute();
    });

    wpMarker.on("click", (ev) => {
      L.DomEvent.stopPropagation(ev);
      if (editorToolMode === "delete") {
        edgeObj.waypoints.splice(idx, 1);
        renderMapLayers();
      }
    });
  });
}

function attachDragCalibration(marker, nodeObj) {
  if (!draggableNodesEnabled) return;

  marker.on("drag", (e) => {
    const coord = fromLeafletLatLngToActiveCoord(e.target.getLatLng());
    if (coord.mode === "custom") {
      nodeObj.custom_x = coord.custom_x;
      nodeObj.custom_y = coord.custom_y;
      const [rlat, rlng] = customToRealLatLng(coord.custom_x, coord.custom_y);
      nodeObj.real_lat = rlat;
      nodeObj.real_lng = rlng;
    } else {
      nodeObj.real_lat = coord.real_lat;
      nodeObj.real_lng = coord.real_lng;
      const cxy = realToCustomXY(coord.real_lat, coord.real_lng);
      nodeObj.custom_x = cxy.x;
      nodeObj.custom_y = cxy.y;
    }
    updateConnectedEdgesForNode(nodeObj.node_key);
    updateNoteForNode(nodeObj);
  });

  marker.on("contextmenu", (e) => {
    L.DomEvent.stopPropagation(e);
    if (confirm(`Delete node "${nodeObj.node_key}" and its connected edges?`)) {
      deleteNodeByKey(nodeObj.node_key);
    }
  });
}

function generateNextJunctionKey() {
  let idx = 1;
  while (zooDataState.nodeMap[`ROAD_JUNC_${String(idx).padStart(2, "0")}`]) idx++;
  return `ROAD_JUNC_${String(idx).padStart(2, "0")}`;
}

function deleteNodeByKey(nodeKey) {
  zooDataState.nodes = zooDataState.nodes.filter((n) => n.node_key !== nodeKey);
  zooDataState.edges = zooDataState.edges.filter(
    (e) => e.from_node !== nodeKey && e.to_node !== nodeKey
  );
  zooDataState.routePathKeys = (zooDataState.routePathKeys || []).filter((k) => k !== nodeKey);
  if (pendingConnectFromKey === nodeKey) pendingConnectFromKey = null;
  rebuildNodeMap();
  populateZoneDropdowns();
  renderMapLayers();
}

function deleteEdgeObj(targetEdge) {
  zooDataState.edges = zooDataState.edges.filter((e) => e !== targetEdge);
  renderMapLayers();
}

function addOrToggleEdgeBetween(keyA, keyB) {
  if (!keyA || !keyB || keyA === keyB) return;
  const existingIdx = zooDataState.edges.findIndex(
    (e) =>
      (e.from_node === keyA && e.to_node === keyB) ||
      (e.from_node === keyB && e.to_node === keyA)
  );
  if (existingIdx !== -1) {
    alert(`Edge already exists between ${keyA} and ${keyB}.`);
    return;
  }
  zooDataState.edges.push({ from_node: keyA, to_node: keyB, waypoints: [] });
}

function createGooglePlaceDivIcon(node, isOnRoute, isPendingConnect, cursorStyle, isPassByStop = false) {
  const isEntrance = node.node_type === "entrance";
  const isFacility = node.node_type === "facility";
  const bg = isEntrance
    ? "#765546"
    : isFacility
    ? "#526e6b"
    : isPassByStop
    ? "#87662e"
    : isOnRoute
    ? "#315746"
    : "#54745f";
  const icon = isEntrance ? "door_front" : isFacility ? "business" : isPassByStop ? "alt_route" : "pets";
  const primaryLabel = currentLang === "mm" ? node.label_mm || node.label_en : node.label_en;
  const subLabel = currentLang === "mm" ? node.label_en : node.label_mm;
  const borderCol = isPendingConnect ? "#d3b36d" : isPassByStop ? "#e1c98f" : "#f9f8f2";

  return L.divIcon({
    html: `
      <div style="display:inline-flex;align-items:center;gap:6px;cursor:${cursorStyle};white-space:nowrap;transform:translate(-13px,-13px);">
        <div style="width:26px;height:26px;border-radius:50%;background:${bg};border:2px solid ${borderCol};box-shadow:0 2px 6px rgba(0,0,0,0.35);display:flex;align-items:center;justify-content:center;flex-shrink:0;">
          <span class="material-symbols-outlined" style="font-size:15px;line-height:1;color:#ffffff;">${icon}</span>
        </div>
        <div style="display:flex;flex-direction:column;line-height:1.15;text-shadow:0 1px 3px rgba(0,0,0,0.95), 0 0 6px rgba(0,0,0,0.85);">
          <span style="color:${isPassByStop ? "#fef08a" : "#ffffff"};font-size:11.5px;font-weight:700;font-family:'DM Sans','Noto Sans Myanmar',sans-serif;">${primaryLabel}</span>
          ${subLabel && subLabel !== primaryLabel ? `<span style="color:#d1fae5;font-size:10px;font-weight:500;font-family:'Noto Sans Myanmar',sans-serif;">${subLabel}</span>` : ""}
        </div>
      </div>
    `,
    className: "",
    iconSize: [26, 26],
    iconAnchor: [0, 0],
  });
}

function renderMapLayers() {
  if (!leafletMap || !markersLayer || !edgesLayer) return;
  edgesLayer.clearLayers();
  markersLayer.clearLayers();
  edgePolylines = [];

  const routeKeys = zooDataState.routePathKeys || [];
  const routeSet = new Set(routeKeys);
  const startRouteKey = routeKeys.length > 0 ? routeKeys[0] : null;
  const destRouteKey = routeKeys.length > 1 ? routeKeys[routeKeys.length - 1] : null;
  const isEditorActive = draggableNodesEnabled;

  for (const e of zooDataState.edges) {
    if (routeOnlyNodesMode && !isEditorActive) continue;

    const a = zooDataState.nodeMap[e.from_node];
    const b = zooDataState.nodeMap[e.to_node];
    if (!a || !b) continue;

    const line = L.polyline(getEdgeLatLngs(e, a, b), {
      color: isEditorActive && editorToolMode === "delete" ? "#ef4444" : "#fde047",
      weight: isEditorActive ? 2.5 : 1.8,
      opacity: isEditorActive ? 0.65 : 0.35,
      dashArray: isEditorActive ? "4, 6" : null,
    }).addTo(edgesLayer);

    enableEdgeWaypointDrag(e, line, a, b);
    edgePolylines.push({ edge: e, from: e.from_node, to: e.to_node, line });
  }

  drawGoogleStyleRoute();

  for (const n of zooDataState.nodes) {
    const isYellowRoad = n.node_type === "yellow_road";
    const isOnRoute = routeSet.has(n.node_key);
    const isEndpoint = n.node_key === startRouteKey || n.node_key === destRouteKey;
    const isPassByStop = !isYellowRoad && isOnRoute && !isEndpoint;

    if (isYellowRoad && !isEditorActive) continue;
    if (routeOnlyNodesMode && !isEndpoint && !isPassByStop && !isEditorActive) continue;

    const ll = toLeafletLatLngFromNode(n);
    const isPendingConnect = pendingConnectFromKey === n.node_key;

    const cursorStyle = !isEditorActive
      ? "pointer"
      : editorToolMode === "drag"
      ? "grab"
      : "crosshair";

    const icon = isYellowRoad
      ? L.divIcon({
          html: `<div style="width:11px;height:11px;border-radius:50%;background:#facc15;border:1.5px solid #1e293b;box-shadow:0 1px 3px rgba(0,0,0,0.6);cursor:${cursorStyle};"></div>`,
          className: "",
          iconSize: [11, 11],
          iconAnchor: [5.5, 5.5],
        })
      : createGooglePlaceDivIcon(n, isOnRoute, isPendingConnect, cursorStyle, isPassByStop);

    const marker = L.marker(ll, {
      icon,
      draggable: isEditorActive && editorToolMode === "drag",
    }).addTo(markersLayer);

    attachDragCalibration(marker, n);

    const label = (currentLang === "mm" ? n.label_mm : n.label_en) || n.node_key;
    const passTag = isPassByStop
      ? currentLang === "mm"
        ? " (လမ်းကြောင်းပေါ် ဖြတ်သွားသည်)"
        : " (Along Route)"
      : "";
    marker.bindTooltip(`${label}${passTag} [${n.wheelchair_access || "unknown"}]`, {
      direction: "top",
      offset: [0, -14],
    });

    marker.on("click", (e) => {
      L.DomEvent.stopPropagation(e);

      if (isEditorActive && editorToolMode === "delete") {
        deleteNodeByKey(n.node_key);
        return;
      }

      if (isEditorActive && editorToolMode === "connect_edge") {
        if (!pendingConnectFromKey) {
          pendingConnectFromKey = n.node_key;
          updateEditorToolbarUI();
          renderMapLayers();
        } else if (pendingConnectFromKey === n.node_key) {
          pendingConnectFromKey = null;
          updateEditorToolbarUI();
          renderMapLayers();
        } else {
          addOrToggleEdgeBetween(pendingConnectFromKey, n.node_key);
          pendingConnectFromKey = null;
          updateEditorToolbarUI();
          renderMapLayers();
        }
        return;
      }

      if (!isYellowRoad) {
        ensureNodeDualCoords(n);
        zooDataState.userNodeKey = n.node_key;
        zooDataState.liveRealLat = n.real_lat;
        zooDataState.liveRealLng = n.real_lng;
        zooDataState.liveCustomX = n.custom_x;
        zooDataState.liveCustomY = n.custom_y;
        lastTrackedZoneKey = n.node_key;
        recordActivitySignal(n.node_key, "info");
        updateNoteForNode(n);
        updateArrivalAlert(n.custom_x, n.custom_y);
        selectNodeFromAutocomplete("start", n.node_key);
        updateUserMarkerPosition();
      }
    });
  }

  updateUserMarkerPosition();
}

function updateUserMarkerPosition() {
  if (!leafletMap) return;
  if (userMarker) {
    leafletMap.removeLayer(userMarker);
    userMarker = null;
  }

  const ll =
    mapLayerMode === "custom"
      ? [1000 - Number(zooDataState.liveCustomY ?? 200), Number(zooDataState.liveCustomX ?? 500)]
      : [Number(zooDataState.liveRealLat ?? 16.794439), Number(zooDataState.liveRealLng ?? 96.159029)];

  const canDragHere = draggableNodesEnabled && editorToolMode === "drag";
  const pinIcon = L.divIcon({
    html: `
      <div style="position:relative;width:22px;height:22px;display:flex;align-items:center;justify-content:center;cursor:${canDragHere ? "grab" : "pointer"};">
        <div style="position:absolute;inset:-6px;border-radius:50%;background:rgba(35,70,56,0.22);"></div>
        <div style="width:16px;height:16px;border-radius:50%;background:#234638;border:3px solid #ffffff;box-shadow:0 2px 6px rgba(0,0,0,0.35);"></div>
      </div>
    `,
    className: "",
    iconSize: [22, 22],
    iconAnchor: [11, 11],
  });

  userMarker = L.marker(ll, {
    icon: pinIcon,
    draggable: canDragHere,
    zIndexOffset: 1000,
  }).addTo(leafletMap);

  userMarker.bindTooltip("Your Location", { direction: "top", offset: [0, -10] });

  if (canDragHere) {
    userMarker.on("drag", (e) => {
      const coord = fromLeafletLatLngToActiveCoord(e.target.getLatLng());
      if (coord.mode === "custom") {
        zooDataState.liveCustomX = coord.custom_x;
        zooDataState.liveCustomY = coord.custom_y;
        const [rlat, rlng] = customToRealLatLng(coord.custom_x, coord.custom_y);
        zooDataState.liveRealLat = rlat;
        zooDataState.liveRealLng = rlng;
      } else {
        zooDataState.liveRealLat = coord.real_lat;
        zooDataState.liveRealLng = coord.real_lng;
        const cxy = realToCustomXY(coord.real_lat, coord.real_lng);
        zooDataState.liveCustomX = cxy.x;
        zooDataState.liveCustomY = cxy.y;
      }
      updateArrivalAlert(zooDataState.liveCustomX, zooDataState.liveCustomY);
    });
  }
}

function updateNoteForNode(node) {
  const noteEl = document.getElementById("activeMapNoteText");
  if (!noteEl || !node) return;
  const label = (currentLang === "mm" ? node.label_mm : node.label_en) || node.node_key;
  noteEl.textContent =
    currentLang === "mm"
      ? `မှတ်စု - ${label} (CSV Point)။ ဤနေရာမှ အခြားနေရာသို့ လမ်းရှာနိုင်ပါသည်။`
      : `Note - ${label} (CSV Point). Ready to plan walk.`;
}

function updateArrivalAlert(x, y) {
  const alertEl = document.getElementById("arrivalAlertText");
  const destKey = document.getElementById("destNodeSelect")?.value;
  const destNode = zooDataState.nodeMap[destKey];
  if (!alertEl || !destNode) return;

  ensureNodeDualCoords(destNode);
  const distUnits = Math.hypot((destNode.custom_x ?? 500) - (x ?? 500), (destNode.custom_y ?? 500) - (y ?? 500));
  const approxMeters = Math.round(distUnits * 1.15);
  const destName = (currentLang === "mm" ? destNode.label_mm : destNode.label_en) || destKey;

  if (approxMeters <= 45) {
    const msg =
      currentLang === "mm"
        ? `🔔 ${destName} ရောက်ခါနီးပါပြီ (~${approxMeters}m)!`
        : `🔔 Approaching ${destName} (~${approxMeters}m)!`;
    alertEl.textContent = msg;
    if (approxMeters <= 20) {
      announceStepInBurmese(
        currentLang === "mm" ? `${destName} သို့ ရောက်ရှိပါပြီ။` : `Arrived at ${destName}.`,
        true
      );
    }
  } else {
    alertEl.textContent =
      currentLang === "mm"
        ? `${destName} သို့ ~${approxMeters}m ခန့် လိုပါသေးသည်။`
        : `About ${approxMeters}m remaining to ${destName}.`;
  }
}

window.exportNodes = async function () {
  const nodesPayload = zooDataState.nodes.map((n) => {
    ensureNodeDualCoords(n);
    return {
      node_key: n.node_key,
      label_en: n.label_en,
      label_mm: n.label_mm,
      node_type: n.node_type,
      real_lat: n.real_lat,
      real_lng: n.real_lng,
      custom_x: n.custom_x,
      custom_y: n.custom_y,
      lat: n.real_lat,
      lng: n.real_lng,
    };
  });

  const edgesPayload = zooDataState.edges.map((e) => ({
    from_node: e.from_node,
    to_node: e.to_node,
    waypoints: Array.isArray(e.waypoints) ? e.waypoints : [],
  }));

  const fullExport = { nodes: nodesPayload, edges: edgesPayload };
  const jsonStr = JSON.stringify(fullExport, null, 2);

  try {
    localStorage.setItem(LOCAL_MAP_STORAGE_KEY, jsonStr);
  } catch (e) {}

  let backendSaved = false;
  try {
    const res = await fetch(`${API_BASE}/map/save`, {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: jsonStr,
    });
    if (res.ok) backendSaved = true;
  } catch (err) {}

  alert(
    currentLang === "mm"
      ? backendSaved
        ? "CSV Point လမ်းကြောင်း/Junction များကို သိမ်းဆည်းပြီးပါပြီ။"
        : "LocalStorage ထဲ သိမ်းဆည်းပြီးပါပြီ။"
      : backendSaved
      ? "Saved CSV route/junction updates!"
      : "Saved to LocalStorage."
  );

  return fullExport;
};

async function loadMapOverview() {
  try {
    ensureMapToolbar();
    const res = await fetch(`${API_BASE}/map/overview`);
    if (!res.ok) return;
    const data = await res.json();
    zonesCache = data.zones || [];

    zooDataState.nodes = (data.nodes || []).map(ensureNodeDualCoords);
    zooDataState.edges = data.edges || [];

    rebuildNodeMap();
    populateZoneDropdowns();

    const startSelect = document.getElementById("startNodeSelect");
    const defaultStart = getDefaultStartKey();

    if (defaultStart && startSelect) {
      startSelect.value = defaultStart;
      zooDataState.userNodeKey = defaultStart;
      const startObj = zooDataState.nodeMap[defaultStart];
      if (startObj) {
        ensureNodeDualCoords(startObj);
        zooDataState.liveRealLat = startObj.real_lat;
        zooDataState.liveRealLng = startObj.real_lng;
        zooDataState.liveCustomX = startObj.custom_x;
        zooDataState.liveCustomY = startObj.custom_y;
        updateNoteForNode(startObj);
      }
    }
  } catch (err) {
    console.error("Map load error:", err);
  }
}

function populateZoneDropdowns() {
  const startSel = document.getElementById("startNodeSelect");
  const destSel = document.getElementById("destNodeSelect");
  const zoneFilter = document.getElementById("zoneFilterSelect");
  if (!startSel || !destSel || !zoneFilter) return;

  const defaultStart = getDefaultStartKey();
  const defaultDest = getDefaultDestKey(defaultStart);
  const prevStart = startSel.value || defaultStart;
  const prevDest = destSel.value || defaultDest;

  startSel.innerHTML = "";
  destSel.innerHTML = "";
  zoneFilter.innerHTML = `<option value="ALL">${currentLang === "mm" ? "ဇုန်အားလုံး" : "All Zones"}</option>`;

  const selectableNodes = zooDataState.nodes.filter((n) => n.node_type !== "yellow_road");
  selectableNodes.forEach((n) => {
    const label = n.label_mm || n.label_en || n.node_key;
    startSel.innerHTML += `<option value="${n.node_key}">${label}</option>`;
    destSel.innerHTML += `<option value="${n.node_key}">${label}</option>`;
  });

  zonesCache.forEach((z) => {
    if (z.zone_type === "animal") {
      const label = z.name_mm || z.name_en || z.code;
      zoneFilter.innerHTML += `<option value="${z.code}">${label}</option>`;
    }
  });

  if (Array.from(startSel.options).some((o) => o.value === prevStart)) startSel.value = prevStart;
  if (Array.from(destSel.options).some((o) => o.value === prevDest)) destSel.value = prevDest;

  const startInput = document.getElementById("startNodeSearch");
  const destInput = document.getElementById("destNodeSearch");
  if (startInput && zooDataState.nodeMap[startSel.value]) {
    startInput.value = getNodeDisplayLabel(zooDataState.nodeMap[startSel.value]);
  }
  if (destInput && zooDataState.nodeMap[destSel.value]) {
    destInput.value = getNodeDisplayLabel(zooDataState.nodeMap[destSel.value]);
  }
}

function setupMapControls() {
  const startSel = document.getElementById("startNodeSelect");
  const destSel = document.getElementById("destNodeSelect");
  const findBtn = document.getElementById("findRouteBtn");
  const viewMapBtn = document.getElementById("viewMapOnlyBtn");

  startSel?.addEventListener("change", (e) => {
    zooDataState.userNodeKey = e.target.value;
    const nObj = zooDataState.nodeMap[e.target.value];
    if (nObj) {
      ensureNodeDualCoords(nObj);
      zooDataState.liveRealLat = nObj.real_lat;
      zooDataState.liveRealLng = nObj.real_lng;
      zooDataState.liveCustomX = nObj.custom_x;
      zooDataState.liveCustomY = nObj.custom_y;
      lastTrackedZoneKey = nObj.node_key;
      ensureActivityRec(nObj.node_key);
      updateNoteForNode(nObj);
      updateArrivalAlert(nObj.custom_x, nObj.custom_y);
    }
    updateUserMarkerPosition();
  });

  destSel?.addEventListener("change", () => {
    if (zooDataState.liveCustomX != null && zooDataState.liveCustomY != null) {
      updateArrivalAlert(zooDataState.liveCustomX, zooDataState.liveCustomY);
    }
  });

  findBtn?.addEventListener("click", () => {
    const startNode = document.getElementById("startNodeSelect")?.value || getDefaultStartKey();
    const destNode = document.getElementById("destNodeSelect")?.value || getDefaultDestKey(startNode);
    const accessibleOnly = Boolean(document.getElementById("accessibleOnly")?.checked);
    calculateAndDrawRoute(startNode, destNode, accessibleOnly);
  });

  viewMapBtn?.addEventListener("click", () => {
    document.getElementById("routeSummary")?.classList.add("hidden");
    zooDataState.routePathKeys = [];
    revealMapStage(false);
    const curr = zooDataState.nodeMap[zooDataState.userNodeKey];
    if (curr) {
      const label = currentLang === "mm" ? curr.label_mm : curr.label_en;
      announceStepInBurmese(`မြေပုံကို ဖွင့်ထားပါသည်။ လက်ရှိတည်နေရာမှာ ${label} ဖြစ်ပါသည်။`, false);
    }
  });
}

async function calculateAndDrawRoute(startNode, destNode, accessibleOnly = false) {
  try {
    const res = await fetch(`${API_BASE}/map/route`, {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ start_node: startNode, destination_node: destNode, accessible_only: accessibleOnly }),
    });
    const data = await res.json();
    if (!res.ok) {
      alert(data.detail || "Route error");
      return;
    }

    const summaryEl = document.getElementById("routeSummary");
    if (summaryEl) summaryEl.classList.remove("hidden");
    const distEl = document.getElementById("routeDist");
    if (distEl) distEl.textContent = `${data.total_distance_m} m`;
    const timeEl = document.getElementById("routeTime");
    if (timeEl) timeEl.textContent = `${data.estimated_time_min} min`;

    zooDataState.lastRouteMeta = {
      distM: data.total_distance_m,
      timeMin: data.estimated_time_min,
    };

    const stepsEl = document.getElementById("routeStepsList");
    const steps = currentLang === "mm" ? (data.steps_mm || []) : (data.steps_en || []);
    if (stepsEl) {
      stepsEl.innerHTML = steps.map((s) => `<li>${String(s).replace(/^\d+[\.\။]\s*/, "")}</li>`).join("");
    }

    if (Array.isArray(data.legs)) {
      data.legs.forEach((leg) => {
        if (!Array.isArray(leg.waypoints) || !leg.waypoints.length) return;
        const matchEdge = zooDataState.edges.find(
          (ed) =>
            (ed.from_node === leg.from_node && ed.to_node === leg.to_node) ||
            (ed.from_node === leg.to_node && ed.to_node === leg.from_node)
        );
        if (matchEdge && (!Array.isArray(matchEdge.waypoints) || !matchEdge.waypoints.length)) {
          matchEdge.waypoints =
            matchEdge.from_node === leg.from_node ? leg.waypoints : [...leg.waypoints].reverse();
        }
      });
    }

    zooDataState.routePathKeys = (data.path_nodes || []).map((n) => n.node_key);

    if (gpsWatchId === null && startNode && zooDataState.nodeMap[startNode]) {
      const sn = zooDataState.nodeMap[startNode];
      ensureNodeDualCoords(sn);
      zooDataState.userNodeKey = startNode;
      zooDataState.liveRealLat = sn.real_lat;
      zooDataState.liveRealLng = sn.real_lng;
      zooDataState.liveCustomX = sn.custom_x;
      zooDataState.liveCustomY = sn.custom_y;
    }

    revealMapStage(true);
    updateArrivalAlert(zooDataState.liveCustomX, zooDataState.liveCustomY);

    const mmSteps = Array.isArray(data.steps_mm) && data.steps_mm.length ? data.steps_mm : steps;
    const firstStep = mmSteps[0] || "";
    const destLabelMm = zooDataState.nodeMap[destNode]?.label_mm || destNode;
    announceStepInBurmese(
      `လမ်းကြောင်း တွေ့ရှိပါပြီ။ ${destLabelMm} သို့ အကွာအဝေး ${data.total_distance_m} မီတာ ဖြစ်ပါသည်။ ${firstStep}`,
      false
    );

    const pts = buildRouteLatLngs(zooDataState.routePathKeys);
    if (pts.length >= 2 && leafletMap) {
      setTimeout(() => {
        leafletMap.invalidateSize();
        leafletMap.fitBounds(L.latLngBounds(pts), { padding: [55, 55] });
      }, 180);
    }
  } catch (err) {
    console.error("Route calculation error:", err);
    alert(
      currentLang === "mm"
        ? "လမ်းကြောင်း တွက်ချက်၍မရပါ။ ဆာဗာ ဖွင့်ထားကြောင်း စစ်ဆေးပါ။"
        : `Unable to calculate route: ${err.message || "network error"}`
    );
  }
}

function navigateToZone(zoneCode) {
  toggleMomoCornerChat(false);
  closeAllBottomBlurSheets();

  if (document.body.dataset.page !== "route") {
    const params = new URLSearchParams({ destination: zoneCode });
    const startNode = document.getElementById("startNodeSelect")?.value;
    if (startNode) params.set("start", startNode);
    window.location.href = `route.html?${params.toString()}`;
    return;
  }

  const resolvedKey = zooDataState.nodeMap[zoneCode] ? zoneCode : getDefaultDestKey();
  const destSel = document.getElementById("destNodeSelect");
  if (destSel && Array.from(destSel.options).some((o) => o.value === resolvedKey)) {
    selectNodeFromAutocomplete("dest", resolvedKey);
  }
  const startNode = document.getElementById("startNodeSelect")?.value || getDefaultStartKey();
  calculateAndDrawRoute(startNode, resolvedKey, Boolean(document.getElementById("accessibleOnly")?.checked));
}

// ---------------- HISTORY BLUR SHEET & NEAREST REMAINING LIST ----------------
function getSortedAnimalsByDistanceFromCurrent() {
  const currX = zooDataState.liveCustomX ?? 500;
  const currY = zooDataState.liveCustomY ?? 200;

  return [...animalsCache].sort((a, b) => {
    const codeA = a.zone?.code || "";
    const codeB = b.zone?.code || "";
    const nodeA = zooDataState.nodeMap[codeA];
    const nodeB = zooDataState.nodeMap[codeB];
    const distA = nodeA
      ? Math.hypot((nodeA.custom_x ?? 500) - currX, (nodeA.custom_y ?? 500) - currY)
      : 9999;
    const distB = nodeB
      ? Math.hypot((nodeB.custom_x ?? 500) - currX, (nodeB.custom_y ?? 500) - currY)
      : 9999;
    return distA - distB;
  });
}

function renderHistorySheetContent() {
  const body = document.getElementById("historySheetBody");
  if (!body) return;

  const isMM = currentLang === "mm";
  const visitedList = animalsCache.filter((a) => visitedIds.has(a.id));
  const remainingSorted = getSortedAnimalsByDistanceFromCurrent().filter((a) => !visitedIds.has(a.id));
  const currX = zooDataState.liveCustomX ?? 500;
  const currY = zooDataState.liveCustomY ?? 200;

  const visitedHtml = visitedList.length
    ? visitedList
        .map(
          (a) => `
        <div class="flex items-center justify-between gap-2 p-2.5 rounded-xl bg-primary-fixed/40 border border-primary/20">
          <div class="flex items-center gap-2.5 min-w-0">
            <span class="material-symbols-outlined text-[18px]" aria-hidden="true">check_circle</span>
            <span class="text-xs sm:text-sm font-bold text-primary truncate">${isMM ? a.name_mm : a.name_en}</span>
          </div>
          <span class="text-[11px] font-semibold text-primary shrink-0">${isMM ? "ကြည့်ပြီး" : "Visited"}</span>
        </div>
      `
        )
        .join("")
    : `<p class="text-xs text-outline">${isMM ? "ယနေ့အတွက် ကြည့်ရှုပြီးသော တိရစ္ဆာန် မရှိသေးပါ။" : "No animals confirmed visited yet today."}</p>`;

  const remainingHtml = remainingSorted.length
    ? remainingSorted
        .map((a) => {
          const zCode = a.zone?.code || getDefaultDestKey();
          const nObj = zooDataState.nodeMap[zCode];
          const meters = nObj
            ? Math.max(10, Math.round(Math.hypot((nObj.custom_x ?? 500) - currX, (nObj.custom_y ?? 500) - currY) * 1.15))
            : 120;
          return `
          <div class="flex items-center justify-between gap-2 p-2.5 rounded-xl bg-surface-container-lowest border border-outline-variant/40">
            <div class="min-w-0">
              <div class="text-xs sm:text-sm font-bold text-on-surface truncate">${isMM ? a.name_mm : a.name_en}</div>
              <div class="text-[11px] text-outline">~${meters} m ${isMM ? "ခန့် ဝေးသည်" : "away"}</div>
            </div>
            <button type="button" onclick="navigateToZone('${zCode}')" class="px-3 py-1.5 rounded-full bg-primary text-on-primary text-xs font-bold shrink-0 cursor-pointer">
              <span class="material-symbols-outlined text-[18px]" aria-hidden="true">directions</span> ${isMM ? "သွားကြည့်ရန်" : "Go Now"}
            </button>
          </div>
        `;
        })
        .join("")
    : `<p class="text-xs font-bold text-primary">${isMM ? "တိရစ္ဆာန်အားလုံး ကြည့်ပြီးပါပြီ။" : "All animals visited."}</p>`;

  body.innerHTML = `
    <div class="space-y-2">
      <h3 class="text-xs font-extrabold uppercase tracking-wider text-primary">${isMM ? `ကြည့်ရှုပြီးသော တိရစ္ဆာန်များ (${visitedList.length})` : `Visited (${visitedList.length})`}</h3>
      <div class="space-y-1.5">${visitedHtml}</div>
    </div>
    <div class="space-y-2 pt-2">
      <h3 class="text-xs font-extrabold uppercase tracking-wider text-secondary">${isMM ? `ကျန်ရှိနေသော တိရစ္ဆာန်များ (အနီးဆုံးမှ စီထားသည်)` : `Remaining (Nearest First)`}</h3>
      <div class="space-y-1.5">${remainingHtml}</div>
    </div>
  `;
}

// ---------------- MODULE 3: DATABASE-BACKED BILINGUAL ANIMAL PROFILES ----------------
async function loadAnimals() {
  const res = await fetch(`${API_BASE}/animals`);
  if (!res.ok) {
    throw new Error(`Animals request failed (${res.status}).`);
  }
  animalsCache = await res.json();
  renderAnimalsGrid();
  renderBadgeTierHistory();

  document.getElementById("animalSearchInput")?.addEventListener("input", renderAnimalsGrid);
  document.getElementById("zoneFilterSelect")?.addEventListener("change", renderAnimalsGrid);
  document.getElementById("rareFilterCheck")?.addEventListener("change", renderAnimalsGrid);
}

function renderAnimalsGrid() {
  const grid = document.getElementById("animalsGrid");
  if (!grid) return;
  const q = (document.getElementById("animalSearchInput")?.value || "").toLowerCase();
  const zFilter = document.getElementById("zoneFilterSelect")?.value || "ALL";
  const rareOnly = Boolean(document.getElementById("rareFilterCheck")?.checked);

  const filtered = animalsCache.filter((a) => {
    if (rareOnly && !a.is_rare) return false;
    if (zFilter !== "ALL" && a.zone?.code !== zFilter) return false;
    if (q) {
      const hay = `${a.name_en || ""} ${a.name_mm || ""} ${a.scientific_name || ""} ${a.species_en || ""} ${a.species_mm || ""}`.toLowerCase();
      if (!hay.includes(q)) return false;
    }
    return true;
  });

  grid.innerHTML = filtered
    .map((a) => {
      const isMM = currentLang === "mm";
      const name = isMM
        ? `${a.name_mm || a.name_en}${a.name_en ? ` (${a.name_en})` : ""}`
        : `${a.name_en || a.name_mm}${a.name_mm ? ` (${a.name_mm})` : ""}`;
      const diet = isMM ? (a.diet_mm || a.diet_en || "—") : (a.diet_en || a.diet_mm || "—");
      const habitat = isMM ? (a.habitat_mm || a.habitat_en || "—") : (a.habitat_en || a.habitat_mm || "—");
      const lifespan = isMM ? (a.lifespan_mm || a.lifespan_en || "—") : (a.lifespan_en || a.lifespan_mm || "—");
      const story = isMM
        ? (a.characteristics_mm || a.story_mm || a.visitor_tips_mm || "")
        : (a.characteristics_en || a.story_en || a.characteristics_mm || "");
      const status = isMM
        ? (a.iucn_status || a.conservation_mm || a.conservation_en || "")
        : (a.iucn_status || a.conservation_en || a.conservation_mm || "");
      const zoneName = a.zone ? (isMM ? (a.zone.name_mm || a.zone.name_en) : (a.zone.name_en || a.zone.name_mm)) : "";
      const zCode = a.zone?.code || getDefaultDestKey();
      const dietTag = a.diet_type || a.diet_category_mm || "";
      const imgSrc = a.image_url;

      return `
      <div class="animal-card">
        ${imgSrc ? `<img src="${imgSrc}" alt="${a.name_en || a.name_mm || "Animal"}" />` : ""}
        <div class="animal-body">
          <h3>${name}</h3>
          <small class="muted"><i>${a.scientific_name || ""}</i>${zoneName ? ` • ${zoneName}` : ""}</small>
          <div class="tag-row">
            ${dietTag ? `<span class="tag">${String(dietTag).toUpperCase()}</span>` : ""}
            ${status ? `<span class="tag ${a.is_rare ? "rare" : ""}">${status}</span>` : ""}
          </div>
          <p><strong>${isMM ? "အစားအစာ:" : "Diet:"}</strong> ${diet}</p>
          <p><strong>${isMM ? "နေထိုင်ရာ:" : "Habitat:"}</strong> ${habitat}</p>
          <p><strong>${isMM ? "သက်တမ်း:" : "Lifespan:"}</strong> ${lifespan}</p>
          ${story ? `<p class="muted">${story}</p>` : ""}
          <div class="animal-actions">
            <button class="btn btn-primary" onclick="recordActivitySignal('${zCode}', 'info'); navigateToZone('${zCode}')">
              <span class="material-symbols-outlined text-[18px]" aria-hidden="true">directions</span> ${isMM ? "လမ်းညွှန်" : "Route"}
            </button>
          </div>
        </div>
      </div>
    `;
    })
    .join("");
}

// ---------------- MODULE 2: AI IMAGE RECOGNITION ----------------
function setupVisionControls() {
  const fileInput = document.getElementById("imageFileInput");
  const preview = document.getElementById("imagePreview");
  const video = document.getElementById("cameraStream");
  const canvas = document.getElementById("cameraCanvas");

  applyVisionPreviewSize(preview);

  fileInput?.addEventListener("change", () => {
    const file = fileInput.files?.[0];
    if (file && preview) {
      preview.src = URL.createObjectURL(file);
      applyVisionPreviewSize(preview);
      preview.classList.remove("hidden");
      video?.classList.add("hidden");
    }
  });

  document.getElementById("uploadScanBtn")?.addEventListener("click", async () => {
    const file = fileInput?.files?.[0];
    if (!file) {
      alert("Please select an image file first.");
      return;
    }
    await submitImageForRecognition(file, file.name);
  });

  document.getElementById("startCamBtn")?.addEventListener("click", async () => {
    try {
      camStream = await navigator.mediaDevices.getUserMedia({ video: { facingMode: "environment" } });
      if (video) {
        video.srcObject = camStream;
        video.classList.remove("hidden");
      }
      preview?.classList.add("hidden");
      document.getElementById("captureCamBtn")?.classList.remove("hidden");
    } catch (err) {
      alert("Camera access unavailable in this browser/device.");
    }
  });

  document.getElementById("captureCamBtn")?.addEventListener("click", async () => {
    if (!video || !canvas) return;
    canvas.width = video.videoWidth || 640;
    canvas.height = video.videoHeight || 480;
    canvas.getContext("2d")?.drawImage(video, 0, 0, canvas.width, canvas.height);
    canvas.toBlob(async (blob) => {
      if (!blob) return;
      if (preview) {
        preview.src = URL.createObjectURL(blob);
        applyVisionPreviewSize(preview);
        preview.classList.remove("hidden");
      }
      await submitImageForRecognition(blob, "camera_capture.jpg");
    }, "image/jpeg");
  });
}

function stopVisionCamera() {
  if (camStream) {
    camStream.getTracks().forEach((t) => t.stop());
    camStream = null;
  }
  const video = document.getElementById("cameraStream");
  const capBtn = document.getElementById("captureCamBtn");
  if (video) video.classList.add("hidden");
  if (capBtn) capBtn.classList.add("hidden");
}

function findZoneKeyByAnimalName(nameMm, nameEn, slug) {
  const candidates = [slug, nameMm, nameEn].filter(Boolean).map((s) => String(s).trim().toLowerCase());
  for (const n of zooDataState.nodes) {
    if (n.node_type === "yellow_road") continue;
    const nText = `${n.node_key || ""} ${n.label_mm || ""} ${n.label_en || ""} ${n.animal_name || ""}`.toLowerCase();
    if (candidates.some((c) => c && nText.includes(c))) {
      return n.node_key;
    }
  }
  return "";
}

async function submitImageForRecognition(fileBlob, filename) {
  const box = document.getElementById("visionResultBox");
  if (!box) return;
  box.innerHTML = "<p>⏳ Analyzing image...</p>";
  normalizeAllVisionPreviews();

  try {
    const formData = new FormData();
    formData.append("file", fileBlob, filename);

    const res = await fetch(`${API_BASE}/recognize`, { method: "POST", body: formData });
    const rawJson = await res.json();
    if (!res.ok) {
      box.innerHTML = `<p style="color:#dc2626;">${rawJson.detail || "Recognition failed."}</p>`;
      return;
    }

    const data =
      rawJson && typeof rawJson === "object" && rawJson.data && typeof rawJson.data === "object"
        ? rawJson.data
        : rawJson;

    const isMM = currentLang === "mm";
    const animalObj = data.animal || data.analysis || {};
    const predObj = data.prediction || {};
    const topPreds = Array.isArray(data.top_predictions)
      ? data.top_predictions
      : Array.isArray(data.predictions)
      ? data.predictions
      : [];

    const firstTop = topPreds[0] || {};
    const slugVal = data.slug || animalObj.slug || predObj.slug || firstTop.slug || "";
    const animalIdVal = animalObj.id || predObj.animal_id || firstTop.animal_id || null;

    const rawNameMm =
      animalObj.name_mm ||
      predObj.name_mm ||
      firstTop.name_mm ||
      data.name_mm ||
      data.label_mm ||
      data.cnn_class ||
      data.label ||
      "Unknown Animal";

    const rawNameEn =
      animalObj.name_en ||
      predObj.name_en ||
      firstTop.name_en ||
      data.name_en ||
      data.label_en ||
      data.cnn_class ||
      data.label ||
      "Unknown Animal";

    const matchedAnimal = animalsCache.find(
      (a) =>
        (animalIdVal && a.id === animalIdVal) ||
        (slugVal && a.slug === slugVal) ||
        (a.name_en && rawNameEn && a.name_en.toLowerCase() === String(rawNameEn).toLowerCase()) ||
        (a.name_mm && rawNameMm && a.name_mm.trim() === String(rawNameMm).trim())
    );

    const nameMm = animalObj.name_mm || matchedAnimal?.name_mm || rawNameMm;
    const nameEn = animalObj.name_en || matchedAnimal?.name_en || rawNameEn;
    const displayTitle = isMM ? nameMm : `${nameEn} (${nameMm})`;

    const rawConf =
      data.confidence_pct ??
      predObj.confidence_pct ??
      firstTop.confidence_pct ??
      (typeof data.confidence === "number"
        ? data.confidence <= 1
          ? (data.confidence * 100).toFixed(2)
          : Number(data.confidence).toFixed(2)
        : 0);

    const candidateZone =
      animalObj.zone_code ||
      matchedAnimal?.zone?.code ||
      predObj.zone_code ||
      findZoneKeyByAnimalName(nameMm, nameEn, slugVal) ||
      "";
    const targetZone = zooDataState.nodeMap[candidateZone] ? candidateZone : "";

    if (targetZone) recordActivitySignal(targetZone, "ai");

    const lifespanText = isMM
      ? (animalObj.lifespan_mm || predObj.lifespan_mm || matchedAnimal?.lifespan_mm || "—")
      : (animalObj.lifespan_en || predObj.lifespan_en || matchedAnimal?.lifespan_en || "—");

    const dietText = isMM
      ? (animalObj.diet_mm || predObj.diet_mm || matchedAnimal?.diet_mm || "—")
      : (animalObj.diet_en || predObj.diet_en || matchedAnimal?.diet_en || "—");

    const habitatText = isMM
      ? (animalObj.habitat_mm || predObj.habitat_mm || matchedAnimal?.habitat_mm || "—")
      : (animalObj.habitat_en || predObj.habitat_en || matchedAnimal?.habitat_en || "—");

    const regionText = isMM
      ? (animalObj.region_mm ||
        animalObj.distribution_mm ||
        animalObj.zone_name_mm ||
        (targetZone ? zooDataState.nodeMap[targetZone]?.label_mm : "") ||
        predObj.zone_name_mm ||
        "—")
      : (animalObj.region_en ||
        animalObj.distribution_en ||
        animalObj.zone_name_en ||
        (targetZone ? zooDataState.nodeMap[targetZone]?.label_en : "") ||
        predObj.zone_name_en ||
        "—");

    const featuresText = isMM
      ? (animalObj.characteristics_mm ||
        animalObj.features_mm ||
        animalObj.visitor_tips_mm ||
        matchedAnimal?.characteristics_mm ||
        matchedAnimal?.story_mm ||
        "")
      : (animalObj.characteristics_en ||
        animalObj.features_en ||
        animalObj.characteristics_mm ||
        matchedAnimal?.characteristics_en ||
        matchedAnimal?.story_en ||
        "");

    const statusText = isMM
      ? (animalObj.iucn_status ||
        animalObj.conservation_mm ||
        matchedAnimal?.iucn_status ||
        matchedAnimal?.conservation_mm ||
        "")
      : (animalObj.iucn_status ||
        animalObj.conservation_en ||
        matchedAnimal?.iucn_status ||
        matchedAnimal?.conservation_en ||
        "");

    const rows = [
      { label: isMM ? "အသက်ရှည်ကာလ" : "Lifespan", value: lifespanText },
      { label: isMM ? "အစားအစာ" : "Diet", value: dietText },
      { label: isMM ? "နေထိုင်ရာ" : "Habitat", value: habitatText },
      { label: isMM ? "နေထိုင်ဒေသ / ဇုန်" : "Distribution / Zone", value: regionText },
    ];

    const tableRowsHtml = rows
      .map(
        (r) => `
        <tr class="border-b border-outline-variant/30 last:border-none">
          <th class="py-2 pr-3 text-left text-xs font-bold text-primary align-top w-28 sm:w-32">${r.label}</th>
          <td class="py-2 text-xs text-on-surface leading-relaxed">${r.value}</td>
        </tr>
      `
      )
      .join("");

    const topListHtml = topPreds.length
      ? `<div class="text-[11px] text-outline pt-1">
          <strong>${isMM ? "အခြားဖြစ်နိုင်ခြေများ:" : "Other Top Matches:"}</strong>
          ${topPreds
            .map((t) => {
              const tName = isMM
                ? (t.name_mm || t.label_mm || t.label || t.class_name || "")
                : (t.name_en || t.label_en || t.label || t.class_name || "");
              const tPct =
                t.confidence_pct ??
                (typeof t.confidence === "number"
                  ? t.confidence <= 1
                    ? (t.confidence * 100).toFixed(2)
                    : Number(t.confidence).toFixed(2)
                  : 0);
              return `${tName} (${tPct}%)`;
            })
            .join(" • ")}
        </div>`
      : "";

    const navBtnHtml = targetZone
      ? `<div class="pt-1">
          <button type="button" class="btn btn-primary" onclick="navigateToZone('${targetZone}')">
            <span class="material-symbols-outlined text-[18px]" aria-hidden="true">directions</span> ${isMM ? "မြေပုံတွင်သွားရန်" : "Navigate Here"}
          </button>
        </div>`
      : "";

    box.innerHTML = `
      <div class="route-box space-y-3">
        <div class="flex items-center justify-between gap-2 border-b border-outline-variant/40 pb-2">
          <h3 class="font-display font-bold text-base sm:text-lg text-primary">${displayTitle}</h3>
          <span class="px-2.5 py-0.5 rounded-full bg-primary-fixed text-on-primary-fixed text-xs font-bold shrink-0">${rawConf}%</span>
        </div>

        <div class="overflow-x-auto rounded-xl border border-outline-variant/40 bg-surface-container-low/70 p-2.5">
          <table class="w-full border-collapse">
            <tbody>${tableRowsHtml}</tbody>
          </table>
        </div>

        ${
          featuresText
            ? `<div class="rounded-xl bg-surface-container-low p-3 space-y-1 border border-outline-variant/30">
                <h4 class="text-xs font-extrabold text-primary">${isMM ? "ထူးခြားချက်များ" : "Key Features"}</h4>
                <p class="text-xs text-on-surface leading-relaxed">${featuresText}</p>
              </div>`
            : ""
        }

        ${
          statusText
            ? `<div class="rounded-xl bg-secondary-fixed/50 p-3 space-y-1 border border-secondary/25">
                <h4 class="text-xs font-extrabold text-secondary">${isMM ? "မှတ်ချက်" : "Conservation Note"}</h4>
                <p class="text-xs text-on-surface leading-relaxed">${statusText}</p>
              </div>`
            : ""
        }

        ${topListHtml}
        ${navBtnHtml}
      </div>
    `;
    normalizeAllVisionPreviews();
  } catch (err) {
    box.innerHTML = `<p style="color:#dc2626;">${err.message || "Network error during recognition."}</p>`;
  }
}

// ---------------- MODULE 4: KIDS QR SCAN + VOICE + MEMORY ALBUM + QUIZ ----------------
function resetKidsQrToScannerView() {
  cancelKidStorySpeech();
  stopKidsQrCamera();
  stopKidAlbumCamera();
  activeKidModule = null;
  activeKidQuiz = null;
  activeKidQuizFeedback = null;
  activeKidQuizLoading = false;
  pendingQuizBadge = null;
  document.getElementById("kidsQrScanView")?.classList.remove("hidden");
  document.getElementById("kidsLearningStage")?.classList.add("hidden");
  document.getElementById("kidsQuizSuccessPanel")?.classList.add("hidden");
  renderKidsMemoryAlbum();
}

function setupKidsQrCameraControls() {
  const startBtn = document.getElementById("kidsStartQrCamBtn");
  const stopBtn = document.getElementById("kidsStopQrCamBtn");
  const video = document.getElementById("kidsQrVideo");
  const statusEl = document.getElementById("kidsQrScanStatus");

  if (!startBtn || !stopBtn || !video) return;

  startBtn.addEventListener("click", async () => {
    try {
      qrCamStream = await navigator.mediaDevices.getUserMedia({ video: { facingMode: "environment" } });
      video.srcObject = qrCamStream;
      video.classList.remove("hidden");
      await video.play();
      startBtn.classList.add("hidden");
      stopBtn.classList.remove("hidden");
      if (statusEl) {
        statusEl.textContent =
          currentLang === "mm"
            ? "ကင်မရာဖွင့်ထားပါသည်။ QR ကို ချိန်ထားပါ။"
            : "Camera active. Hold a Zoo Mate QR code in view.";
      }

      qrScanCanvas = qrScanCanvas || document.createElement("canvas");
      qrScanTimer = window.setInterval(scanKidsQrFrame, 700);
      scanKidsQrFrame();
    } catch (err) {
      stopKidsQrCamera();
      if (statusEl) {
        statusEl.textContent =
          currentLang === "mm"
            ? "ကင်မရာဖွင့်မရပါ။ ခွင့်ပြုချက်နှင့် ဘရောက်ဇာဆက်တင်ကို စစ်ဆေးပါ။"
            : `Could not open the camera. Check browser permission. ${err.message || ""}`.trim();
      }
    }
  });

  stopBtn.addEventListener("click", stopKidsQrCamera);
}

async function scanKidsQrFrame() {
  const video = document.getElementById("kidsQrVideo");
  if (
    qrScanBusy ||
    !qrCamStream ||
    !video ||
    video.readyState < HTMLMediaElement.HAVE_CURRENT_DATA ||
    !qrScanCanvas
  ) {
    return;
  }

  const sessionId = qrScanSessionId;
  const stream = qrCamStream;
  qrScanBusy = true;
  try {
    qrScanCanvas.width = video.videoWidth;
    qrScanCanvas.height = video.videoHeight;
    const context = qrScanCanvas.getContext("2d");
    if (!context || !qrScanCanvas.width || !qrScanCanvas.height) {
      throw new Error("The camera frame is not ready.");
    }
    context.drawImage(video, 0, 0, qrScanCanvas.width, qrScanCanvas.height);
    const image = await new Promise((resolve) =>
      qrScanCanvas.toBlob(resolve, "image/jpeg", 0.65)
    );
    if (!image) throw new Error("Could not read the camera frame.");

    const body = new FormData();
    body.append("image", image, "scan.jpg");
    const result = await fetchKidsQrJson("/qr-subsystem/scan", { method: "POST", body });
    if (sessionId !== qrScanSessionId || stream !== qrCamStream) return;
    if (!result.found) return;

    stopKidsQrCamera();
    const statusEl = document.getElementById("kidsQrScanStatus");
    if (!result.species) {
      if (statusEl) {
        statusEl.textContent =
          currentLang === "mm"
            ? "ဒီ QR ကုဒ်နဲ့ ကိုက်ညီတဲ့ တိရစ္ဆာန်ဒေတာ မတွေ့ပါ။"
            : "That QR code does not match an animal in this subsystem.";
      }
      return;
    }
    await openKidsQrSpecies(result.species);
  } catch (error) {
    stopKidsQrCamera();
    const statusEl = document.getElementById("kidsQrScanStatus");
    if (statusEl) {
      statusEl.textContent =
        currentLang === "mm"
          ? `QR ဖတ်မရပါ။ ပင်မ backend ကို စစ်ဆေးပါ။ ${error.message || ""}`.trim()
          : `QR scan failed. Check that the main backend is running. ${error.message || ""}`.trim();
    }
    console.error("Kids QR scan failed:", error);
  } finally {
    qrScanBusy = false;
  }
}

function stopKidsQrCamera() {
  qrScanSessionId += 1;
  if (qrScanTimer !== null) {
    window.clearInterval(qrScanTimer);
    qrScanTimer = null;
  }
  if (qrCamStream) {
    qrCamStream.getTracks().forEach((t) => t.stop());
    qrCamStream = null;
  }
  const video = document.getElementById("kidsQrVideo");
  const startBtn = document.getElementById("kidsStartQrCamBtn");
  const stopBtn = document.getElementById("kidsStopQrCamBtn");
  if (video) {
    video.pause();
    video.srcObject = null;
    video.classList.add("hidden");
  }
  if (startBtn) startBtn.classList.remove("hidden");
  if (stopBtn) stopBtn.classList.add("hidden");
}

function setupKidsMemoryCameraControls() {
  const animalBtn = document.getElementById("kidSnapAnimalBtn");
  const selfieBtn = document.getElementById("kidSnapSelfieBtn");
  const captureBtn = document.getElementById("kidCaptureAlbumBtn");
  const video = document.getElementById("kidMemoryVideo");
  const canvas = document.getElementById("kidMemoryCanvas");

  const startAlbumCam = async (mode) => {
    kidPhotoMode = mode;
    stopKidAlbumCamera();
    try {
      const facing = mode === "selfie" ? "user" : "environment";
      kidAlbumStream = await navigator.mediaDevices.getUserMedia({ video: { facingMode: facing } });
      if (video) {
        video.srcObject = kidAlbumStream;
        video.classList.remove("hidden");
      }
      if (captureBtn) captureBtn.classList.remove("hidden");
    } catch (e) {
      alert(currentLang === "mm" ? "ကင်မရာ ဖွင့်၍မရပါ။" : "Unable to start camera.");
    }
  };

  if (animalBtn) animalBtn.addEventListener("click", () => startAlbumCam("animal"));
  if (selfieBtn) selfieBtn.addEventListener("click", () => startAlbumCam("selfie"));

  if (captureBtn && video && canvas) {
    captureBtn.addEventListener("click", () => {
      canvas.width = video.videoWidth || 480;
      canvas.height = video.videoHeight || 360;
      canvas.getContext("2d")?.drawImage(video, 0, 0, canvas.width, canvas.height);
      const dataUrl = canvas.toDataURL("image/jpeg", 0.72);
      const caption = activeKidModule
        ? `${kidPhotoMode === "selfie" ? "🤳" : "🐾"} ${currentLang === "mm" ? activeKidModule.character_name_mm : activeKidModule.character_name_en}`
        : "📸 Zoo Memory";

      saveKidMemoryPhoto(dataUrl, caption);
      stopKidAlbumCamera();
      renderKidsMemoryAlbum();
      alert(currentLang === "mm" ? "အမှတ်တရ ဓာတ်ပုံကို Album ထဲ သိမ်းပြီးပါပြီ!" : "Saved memory photo to album!");
    });
  }
}

function stopKidAlbumCamera() {
  if (kidAlbumStream) {
    kidAlbumStream.getTracks().forEach((t) => t.stop());
    kidAlbumStream = null;
  }
  const video = document.getElementById("kidMemoryVideo");
  const capBtn = document.getElementById("kidCaptureAlbumBtn");
  if (video) video.classList.add("hidden");
  if (capBtn) capBtn.classList.add("hidden");
}

function saveKidMemoryPhoto(dataUrl, caption) {
  try {
    const raw = localStorage.getItem(KIDS_ALBUM_STORAGE_KEY);
    const list = raw ? JSON.parse(raw) : [];
    list.unshift({ id: Date.now(), dataUrl, caption });
    localStorage.setItem(KIDS_ALBUM_STORAGE_KEY, JSON.stringify(list.slice(0, 12)));
  } catch (e) {}
}

function renderKidsMemoryAlbum() {
  const grid = document.getElementById("kidsMemoryAlbumGrid");
  const countEl = document.getElementById("kidsAlbumCount");
  if (!grid) return;

  let list = [];
  try {
    const raw = localStorage.getItem(KIDS_ALBUM_STORAGE_KEY);
    if (raw) list = JSON.parse(raw);
  } catch (e) {}

  if (countEl) countEl.textContent = `${list.length} ${currentLang === "mm" ? "ပုံ" : "Photos"}`;

  if (!list.length) {
    grid.innerHTML = `<div class="col-span-full text-xs text-outline py-2">${
      currentLang === "mm" ? "အမှတ်တရ ဓာတ်ပုံ မရှိသေးပါ။ QR ထဲဝင်ပြီး ဓာတ်ပုံ/Selfie ရိုက်နိုင်ပါသည်။" : "No memory photos yet. Open a QR story to snap an animal or selfie!"
    }</div>`;
    return;
  }

  grid.innerHTML = list
    .map(
      (item) => `
      <div class="rounded-xl overflow-hidden bg-surface-container-lowest border border-outline-variant/40">
        <img src="${item.dataUrl}" alt="${item.caption}" class="w-full h-24 object-cover" />
        <div class="p-1.5 text-[10px] font-bold text-on-surface truncate">${item.caption}</div>
      </div>
    `
    )
    .join("");
}

async function fetchKidsQrJson(path, options = {}) {
  const response = await fetch(`${API_BASE}${path}`, options);
  let data;
  try {
    data = await response.json();
  } catch (error) {
    if (!response.ok) throw new Error(`QR subsystem request failed (${response.status}).`);
    throw new Error("QR subsystem returned an invalid response.");
  }
  if (!response.ok) {
    throw new Error(data.error || data.detail || `QR subsystem request failed (${response.status}).`);
  }
  return data;
}

function buildKidsQrStory(species, language) {
  const isEnglish = language === "en";
  const gender = String(species.gender || "").trim().toLowerCase();
  const narratorByGender = {
    male: {
      pronoun: "ကျွန်တော်",
      possessive: "ကျွန်တော့်",
      groupPronoun: "ကျွန်တော်တို့",
      foodEnd: "ပါပဲ။",
      happy: "ဝမ်းသာတယ်နော်။",
    },
    female: {
      pronoun: "ကျွန်မ",
      possessive: "ကျွန်မ",
      groupPronoun: "ကျွန်မတို့",
      foodEnd: "ပါရှင်။",
      happy: "ပျော်တယ်နော်။",
    },
  };
  const narrator = narratorByGender[gender];
  const animalName = isEnglish
    ? species.speciesEn || species.name || ""
    : species.speciesMm || species.name || "";
  const nickname = isEnglish
    ? species.nickNameEn || animalName
    : species.nickNameMm || animalName;
  const habitat = isEnglish ? species.habitatEn : species.habitat;
  const diet = isEnglish ? species.dietEn : species.diet;
  const habits = isEnglish ? species.habitsEn : species.habits;

  if (isEnglish) {
    const sentences = [`Hi! My name is ${nickname}.`];
    if (animalName) sentences.push(`I'm a ${animalName}.`);
    if (habitat) sentences.push(`My home is ${habitat}.`);
    if (diet) sentences.push(`I eat ${diet}.`);
    if (habits) sentences.push(`Here's something interesting about my kind: ${habits}`);
    return sentences.join(" ");
  }

  const pronoun = narrator?.pronoun || "ကျွန်ုပ်";
  const possessive = narrator?.possessive || "ကျွန်ုပ်";
  const groupPronoun = narrator?.groupPronoun || "ကျွန်ုပ်တို့";
  const sentences = [
    `ဟိုင်း… မင်္ဂလာပါ သူငယ်ချင်းလေးတို့ရေ။ ${possessive}နာမည်က ${nickname} ပါ။`,
  ];

  if (animalName) {
    sentences.push(
      `${pronoun}က ${animalName} တစ်ကောင်ပါ။${
        narrator ? ` တွေ့ရတာ အရမ်း${narrator.happy}` : ""
      }`
    );
  }
  if (habitat) {
    sentences.push(`${possessive}ရဲ့ အိမ်လေးကတော့ ${habitat} ဖြစ်ပါတယ်။`);
  }

  if (species.id === "white-monkey-gibbon") {
    sentences.push(
      "အဲဒီမှာ သစ်ပင်ကြီးတွေ၊ သစ်ကိုင်းလေးတွေ အများကြီးရှိတယ်လေ။",
      `${pronoun}က သစ်ပင်ပေါ်မှာ နေရတာ အရမ်းကြိုက်တာပေါ့။`
    );
    if (diet) {
      sentences.push(`${pronoun}အကြိုက်ဆုံး အစားအစာတွေကတော့ ${diet} ${narrator?.foodEnd || "ပါ။"}`);
    }
    sentences.push(
      `${groupPronoun} ${animalName}လေးတွေက သစ်ပင်တစ်ပင်ကနေ နောက်သစ်ပင်တစ်ပင်ကို လျင်လျင်မြန်မြန် ခုန်ကူးသွားလာနိုင်ကြတယ်။`,
      "သစ်ကိုင်းလေးတွေ၊ ကြိုးတန်းလေးတွေပေါ်မှာလည်း အရမ်းသွက်လက်ကြတာပေါ့။",
      `မနက်ခင်းလေးတွေမှာဆိုရင် ${groupPronoun}ရဲ့ အသံလေးတွေနဲ့ အချင်းချင်း ခေါ်ဆိုတတ်ကြသလို၊ ဆော့ကစားနေကြတာလည်း တွေ့ရမှာပါ။`,
      `ဒါကြောင့် ရန်ကုန်တိရစ္ဆာန်ဥယျာဉ်ကို လာလည်တဲ့ သူငယ်ချင်းလေးတွေက ${groupPronoun}ကို တွေ့ရင် အရမ်းသဘောကျကြတာပေါ့။`,
      `ကဲ… ${groupPronoun}နဲ့ အတူတူ လာဆော့ဖို့ နောက်လည်း လာလည်ဦးနော်။ တာ့တာ။`
    );
    return sentences.join(" ");
  }

  if (diet) {
    sentences.push(`${pronoun}အကြိုက်ဆုံး အစားအစာတွေကတော့ ${diet} ${narrator?.foodEnd || "ဖြစ်ပါတယ်။"}`);
  }
  const speciesDetails = habits || species.overviewMm || species.overview || "";
  if (speciesDetails) sentences.push(speciesDetails);
  sentences.push(`ကဲ… ${groupPronoun}ကို လာတွေ့ဖို့ နောက်လည်း လာလည်ဦးနော်။ တာ့တာ။`);
  return sentences.join(" ");
}

function resolveAnimalIdForSpecies(species) {
  const candidates = [species?.speciesEn, species?.speciesMm, species?.name, species?.id]
    .filter(Boolean)
    .map((v) => String(v).trim().toLowerCase());
  const matched = animalsCache.find((a) => {
    const aVals = [a.name_en, a.name_mm, a.slug].filter(Boolean).map((v) => String(v).trim().toLowerCase());
    return aVals.some((av) => candidates.some((cv) => av === cv || av.includes(cv) || cv.includes(av)));
  });
  return matched?.id ?? null;
}

function buildKidsQrModule(species) {
  const nameEn = species.speciesEn || species.name || "";
  const nameMm = species.speciesMm || species.name || "";
  const characterNameEn = species.nickNameEn || nameEn;
  const characterNameMm = species.nickNameMm || nameMm;
  return {
    source: "qr-subsystem",
    species_id: species.id,
    qr_value: species.qrValue,
    image: species.image || "",
    animal_id: resolveAnimalIdForSpecies(species),
    character_name_en: characterNameEn,
    character_name_mm: characterNameMm,
    gender: species.gender,
    mascot_emoji: "🐾",
    script_en: buildKidsQrStory(species, "en"),
    script_mm: buildKidsQrStory(species, "my"),
    quiz: null,
  };
}

async function loadKidsQrQuiz(species) {
  const usedQuizIds = usedKidsQrQuizIds[species.id] || [];
  const query = new URLSearchParams();
  for (const quizId of usedQuizIds) query.append("exclude", quizId);
  const suffix = query.toString() ? `?${query.toString()}` : "";
  const data = await fetchKidsQrJson(
    `/qr-subsystem/quiz/${encodeURIComponent(species.id)}${suffix}`,
    { cache: "no-store" }
  );
  if (!data.question?.quizId) {
    throw new Error("No quiz question was returned for this animal.");
  }
  usedKidsQrQuizIds[species.id] = data.cycleReset
    ? [data.question.quizId]
    : [...usedQuizIds, data.question.quizId];
  return data.question;
}

async function openKidsQrSpecies(species) {
  stopKidsQrCamera();
  openBottomBlurSheet("kidsQrSheet");
  document.getElementById("kidsQrScanView")?.classList.add("hidden");
  document.getElementById("kidsQuizSuccessPanel")?.classList.add("hidden");
  activeKidModule = buildKidsQrModule(species);
  activeKidQuiz = null;
  activeKidQuizFeedback = null;
  activeKidQuizLoading = true;
  pendingQuizBadge = null;
  renderKidsStage(activeKidModule);

  try {
    const question = await loadKidsQrQuiz(species);
    activeKidModule.quiz = question;
    activeKidQuiz = adaptKidsQuizPayload(question);
    activeKidQuizLoading = false;
    renderKidsQuiz();
  } catch (error) {
    activeKidQuizLoading = false;
    activeKidQuizFeedback = {
      state: "error",
      message: error.message || "Could not load a quiz question.",
    };
    renderKidsQuiz();
    console.error("Kids quiz could not be loaded:", error);
  }
}

function adaptKidsQuizPayload(response) {
  const quiz = response?.question || response?.quiz || response;
  if (Array.isArray(quiz?.options)) {
    return {
      answerMode: "server",
      quizId: quiz.quizId || null,
      questionEn: quiz.questionEn || "",
      questionMm: quiz.questionMm || "",
      options: quiz.options.map((option) => ({
        id: option.id,
        en: option.en || "",
        mm: option.my || "",
      })),
      correctIndex: null,
      explanationEn: "",
      explanationMm: "",
    };
  }

  const optionsEn = Array.isArray(quiz?.options_en) ? quiz.options_en : [];
  const optionsMm = Array.isArray(quiz?.options_mm) ? quiz.options_mm : [];
  return {
    answerMode: "legacy",
    quizId: null,
    questionEn: quiz?.question_en || "",
    questionMm: quiz?.question_mm || "",
    options: optionsEn.map((en, index) => ({
      id: String(index),
      en,
      mm: optionsMm[index] || "",
    })),
    correctIndex: Number.isInteger(quiz?.correct_index) ? quiz.correct_index : null,
    explanationEn: quiz?.explanation_en || "",
    explanationMm: quiz?.explanation_mm || "",
  };
}

function renderKidsStage(data) {
  const stage = document.getElementById("kidsLearningStage");
  if (!stage) return;
  stage.classList.remove("hidden");
  const isMM = currentLang === "mm";

  if (!activeKidQuiz && data.quiz) activeKidQuiz = adaptKidsQuizPayload(data.quiz);
  const mascot = document.getElementById("kidsMascotEmoji");
  if (mascot) {
    mascot.textContent = data.mascot_emoji;
    mascot.classList.remove("has-animal-photo");
    mascot.classList.add("mascot-bounce");
    if (data.image) {
      const image = document.createElement("img");
      image.className = "kids-animal-photo-image";
      image.alt =
        (isMM ? data.character_name_mm : data.character_name_en) ||
        (isMM ? "တိရစ္ဆာန်ပုံ" : "Animal photo");
      image.addEventListener("error", () => {
        if (image.parentElement !== mascot) return;
        mascot.classList.remove("has-animal-photo");
        mascot.classList.add("mascot-bounce");
        mascot.replaceChildren(document.createTextNode(data.mascot_emoji));
      });
      image.src = new URL(
        data.image,
        `${API_BASE.replace(/\/api\/?$/, "")}/`
      ).href;
      mascot.classList.remove("mascot-bounce");
      mascot.classList.add("has-animal-photo");
      mascot.replaceChildren(image);
    }
  }

  const charNameEl = document.getElementById("kidsCharacterName");
  if (charNameEl) charNameEl.textContent = isMM ? data.character_name_mm : data.character_name_en;
  const scriptText = isMM ? data.script_mm : data.script_en;
  const scriptEl = document.getElementById("kidsStoryScript");
  if (scriptEl) scriptEl.textContent = scriptText;

  speakKidStory(scriptText, isMM, data.gender);

  const playBtn = document.getElementById("ttsPlayBtn");
  const pauseBtn = document.getElementById("ttsPauseBtn");
  const replayBtn = document.getElementById("ttsReplayBtn");
  if (playBtn) playBtn.onclick = () => speakKidStory(scriptText, isMM, data.gender);
  if (pauseBtn) {
    pauseBtn.onclick = () => {
      if (kidStoryAudio) {
        kidStoryAudio.pause();
      } else if (kidStorySpeechAbortController) {
        cancelKidStorySpeech();
      }
      setKidStorySpeechStatus(isMM ? "အသံကို ခဏရပ်ထားသည်။" : "Voice paused.", isMM);
    };
  }
  if (replayBtn) replayBtn.onclick = () => speakKidStory(scriptText, isMM, data.gender, true);

  renderKidsQuiz();
  renderKidsQuizSuccess();
}

function renderKidsQuiz() {
  const questionElement = document.getElementById("kidsQuizQuestion");
  const optionsElement = document.getElementById("kidsQuizOptions");
  const feedbackElement = document.getElementById("kidsQuizFeedback");
  if (!questionElement || !optionsElement || !feedbackElement) return;

  const isMM = currentLang === "mm";
  optionsElement.replaceChildren();
  feedbackElement.textContent = "";
  feedbackElement.style.color = "";

  if (!activeKidQuiz) {
    questionElement.textContent = activeKidQuizLoading
      ? isMM
        ? "မေးခွန်းကို ပြင်ဆင်နေပါသည်..."
        : "Loading a question..."
      : "";
    if (activeKidQuizFeedback?.state === "error") {
      feedbackElement.textContent = activeKidQuizFeedback.message;
      feedbackElement.style.color = "#b91c1c";
    } else if (!activeKidQuizLoading) {
      feedbackElement.textContent = isMM
        ? "ဒီတိရစ္ဆာန်အတွက် မေးခွန်း မရရှိနိုင်ပါ။"
        : "No quiz question is available for this animal.";
    }
    return;
  }

  questionElement.textContent = isMM
    ? activeKidQuiz.questionMm
    : activeKidQuiz.questionEn;
  for (const [index, option] of activeKidQuiz.options.entries()) {
    const button = document.createElement("button");
    button.type = "button";
    button.className = "quiz-opt-btn";
    button.textContent = `${index + 1}. ${isMM ? option.mm : option.en}`;
    button.disabled =
      activeKidQuizFeedback?.state === "pending" ||
      activeKidQuizFeedback?.state === "correct";
    button.addEventListener("click", () => answerKidsQuiz(index));
    optionsElement.append(button);
  }

  if (activeKidQuizFeedback?.state === "pending") {
    feedbackElement.textContent = isMM ? "အဖြေစစ်ဆေးနေပါသည်..." : "Checking your answer...";
  } else if (activeKidQuizFeedback?.state === "incorrect") {
    feedbackElement.textContent = isMM
      ? "💡 မမှန်သေးပါဘူးနော်။ နောက်တစ်ခုကို ထပ်ကြိုးစားကြည့်ပါ။"
      : "💡 Not quite. Try another answer!";
    feedbackElement.style.color = "#b45309";
  } else if (activeKidQuizFeedback?.state === "correct") {
    const explanation = isMM
      ? activeKidQuiz.explanationMm
      : activeKidQuiz.explanationEn;
    feedbackElement.textContent = isMM
      ? `🎉 ဂုဏ်ယူပါတယ်။ အဖြေမှန်ပါတယ်။ ${explanation || ""}`
      : `🎉 Congratulations! That's correct! ${explanation || ""}`;
    feedbackElement.style.color = "#15803d";
  } else if (activeKidQuizFeedback?.state === "error") {
    feedbackElement.textContent = activeKidQuizFeedback.message;
    feedbackElement.style.color = "#b91c1c";
  }
}

function renderKidsQuizSuccess() {
  if (!pendingQuizBadge || !activeKidModule || activeKidQuizFeedback?.state !== "correct") return;
  const isMM = currentLang === "mm";
  const charName = isMM
    ? activeKidModule.character_name_mm
    : activeKidModule.character_name_en;
  const explanation = isMM
    ? activeKidQuiz?.explanationMm
    : activeKidQuiz?.explanationEn;
  const badgeTextElement = document.getElementById("kidsBadgeEarnedText");
  const explanationElement = document.getElementById("kidsQuizSuccessExplanation");
  if (badgeTextElement) {
    badgeTextElement.textContent = isMM
      ? `${charName} အတွက် ဆုတံဆိပ် (Badge) ရရှိပါပြီ! သိမ်းဆည်းရန် အောက်ပါခလုတ်ကို နှိပ်ပါ။`
      : `You earned a badge for ${charName}! Tap Save below to keep it.`;
  }
  if (explanationElement) explanationElement.textContent = explanation || "";
}

function setKidStorySpeechStatus(message, isMM) {
  const statusElement = document.getElementById("ttsStatus");
  if (!statusElement) return;
  statusElement.textContent = message;
  statusElement.classList.toggle("hidden", !message);
}

function cancelKidStorySpeech() {
  kidStorySpeechRequestId += 1;
  kidStorySpeechAbortController?.abort();
  kidStorySpeechAbortController = null;
  if (kidStoryAudio) {
    kidStoryAudio.pause();
    kidStoryAudio.removeAttribute("src");
    kidStoryAudio.load();
  }
  if (kidStoryAudioUrl) URL.revokeObjectURL(kidStoryAudioUrl);
  kidStoryAudio = null;
  kidStoryAudioUrl = "";
  kidStoryAudioKey = "";
  setKidStorySpeechStatus("", currentLang === "mm");
}

async function speakKidStory(text, isMM, gender, replay = false) {
  const language = isMM ? "my" : "en";
  const audioKey = JSON.stringify([language, gender, text]);
  if (kidStoryAudio && kidStoryAudioKey === audioKey) {
    if (replay || kidStoryAudio.ended) kidStoryAudio.currentTime = 0;
    try {
      await kidStoryAudio.play();
      setKidStorySpeechStatus("", isMM);
    } catch (error) {
      setKidStorySpeechStatus(
        isMM ? "အသံဖွင့်မရပါ။ Play Voice ကို နှိပ်ပါ။" : "Playback was blocked. Tap Play Voice to try again.",
        isMM
      );
    }
    return;
  }

  cancelKidStorySpeech();
  const requestId = kidStorySpeechRequestId;
  const controller = new AbortController();
  kidStorySpeechAbortController = controller;
  kidStoryAudioKey = audioKey;
  setKidStorySpeechStatus(
    isMM ? "အသံပြင်ဆင်နေပါသည်..." : "Preparing voice...",
    isMM
  );

  try {
    const response = await fetch(`${API_BASE}/qr-subsystem/speech`, {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ text, language, gender }),
      signal: controller.signal,
    });
    if (!response.ok) {
      let errorData = {};
      try {
        errorData = await response.json();
      } catch {
        errorData = {};
      }
      throw new Error(errorData.detail || `Speech request failed (${response.status}).`);
    }

    const audioBlob = await response.blob();
    if (requestId !== kidStorySpeechRequestId) return;
    if (!audioBlob.size) throw new Error("Azure Speech returned empty audio.");

    kidStorySpeechAbortController = null;
    kidStoryAudioUrl = URL.createObjectURL(audioBlob);
    kidStoryAudio = new Audio(kidStoryAudioUrl);
    const audio = kidStoryAudio;
    await audio.play();
    if (requestId !== kidStorySpeechRequestId || kidStoryAudio !== audio) return;
    setKidStorySpeechStatus("", isMM);
  } catch (error) {
    if (error.name === "AbortError" || requestId !== kidStorySpeechRequestId) return;
    console.error("Kids QR story speech could not be played:", error);
    setKidStorySpeechStatus(
      `${isMM ? "အသံဖွင့်မရပါ။" : "Could not play the story."} ${error.message || ""}`.trim(),
      isMM
    );
  }
}

function playApplauseSound() {
  try {
    const AudioCtx = window.AudioContext || window.webkitAudioContext;
    if (!AudioCtx) return;
    const ctx = new AudioCtx();

    const notes = [523.25, 659.25, 783.99, 1046.5];
    notes.forEach((freq, i) => {
      const osc = ctx.createOscillator();
      const gain = ctx.createGain();
      osc.type = "triangle";
      osc.frequency.value = freq;
      const start = ctx.currentTime + i * 0.1;
      gain.gain.setValueToTime(0.001, start);
      gain.gain.exponentialRampToValueToTime(0.14, start + 0.02);
      gain.gain.exponentialRampToValueToTime(0.001, start + 0.25);
      osc.connect(gain);
      gain.connect(ctx.destination);
      osc.start(start);
      osc.stop(start + 0.26);
    });
  } catch (e) {}
}

function saveKidsQrBadge(badge) {
  const raw = localStorage.getItem(KIDS_BADGE_STORAGE_KEY);
  const savedBadges = raw ? JSON.parse(raw) : [];
  if (!Array.isArray(savedBadges)) {
    throw new Error("Saved Kids QR badges are not in the expected format.");
  }
  const nextBadges = savedBadges.filter(
    (savedBadge) => savedBadge.speciesId !== badge.speciesId
  );
  nextBadges.unshift({
    speciesId: badge.speciesId,
    nameEn: badge.nameEn,
    nameMm: badge.nameMm,
    savedAt: new Date().toISOString(),
  });
  localStorage.setItem(KIDS_BADGE_STORAGE_KEY, JSON.stringify(nextBadges));
}

async function answerKidsQuiz(selectedIdx) {
  if (!activeKidModule || !activeKidQuiz) return;
  if (
    activeKidQuizFeedback?.state === "pending" ||
    activeKidQuizFeedback?.state === "correct"
  ) {
    return;
  }

  const option = activeKidQuiz.options[selectedIdx];
  if (!option) return;
  activeKidQuizFeedback = { state: "pending" };
  renderKidsQuiz();

  try {
    let correct;
    let explanationEn = activeKidQuiz.explanationEn;
    let explanationMm = activeKidQuiz.explanationMm;
    if (activeKidQuiz.answerMode === "server") {
      const result = await fetchKidsQrJson("/qr-subsystem/quiz/answer", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({
          quizId: activeKidQuiz.quizId,
          selectedOption: option.id,
        }),
      });
      correct = result.correct;
      explanationEn = result.explanationEn || "";
      explanationMm = result.explanationMm || "";
    } else {
      correct = selectedIdx === activeKidQuiz.correctIndex;
    }

    if (correct) {
      activeKidQuiz.explanationEn = explanationEn;
      activeKidQuiz.explanationMm = explanationMm;
      activeKidQuizFeedback = { state: "correct" };
      pendingQuizBadge = {
        animalId: activeKidModule.animal_id,
        speciesId: activeKidModule.species_id,
        nameEn: activeKidModule.character_name_en,
        nameMm: activeKidModule.character_name_mm,
      };
      cancelKidStorySpeech();
      playApplauseSound();
      const successPanel = document.getElementById("kidsQuizSuccessPanel");
      if (successPanel) {
        successPanel.classList.remove("hidden");
        successPanel.scrollIntoView({ behavior: "smooth", block: "nearest" });
      }
      renderKidsQuizSuccess();
    } else {
      activeKidQuizFeedback = { state: "incorrect" };
    }
  } catch (error) {
    activeKidQuizFeedback = {
      state: "error",
      message: error.message || "Could not check the answer.",
    };
    console.error("Kids quiz answer could not be checked:", error);
  }

  renderKidsQuiz();
}

// ---------------- MODULE 5: BILINGUAL NLP CORNER CHATBOT ----------------
function setupChatControls() {
  const input = document.getElementById("chatInput");
  const sendBtn = document.getElementById("chatSendBtn");
  const uploadBtn = document.getElementById("chatImageUploadBtn");
  const imageInput = document.getElementById("chatImageInput");
  const imagePreview = document.getElementById("chatImagePreview");
  const imagePreviewImg = document.getElementById("chatImagePreviewImg");
  const imagePreviewName = document.getElementById("chatImagePreviewName");
  const removeImageBtn = document.getElementById("chatImageRemoveBtn");
  const cameraBtn = document.getElementById("chatCameraBtn");
  const cameraPanel = document.getElementById("chatCameraPanel");
  const cameraVideo = document.getElementById("chatCameraVideo");
  const cameraCanvas = document.getElementById("chatCameraCanvas");
  const captureBtn = document.getElementById("chatCameraCaptureBtn");
  const closeCameraBtn = document.getElementById("chatCameraCloseBtn");
  let chatCameraStream = null;

  const clearPendingChatImage = () => {
    pendingChatImage = null;
    if (imageInput) imageInput.value = "";
    imagePreview?.classList.add("hidden");
    imagePreviewImg?.removeAttribute("src");
    if (imagePreviewName) imagePreviewName.textContent = "";
    if (pendingChatImagePreviewUrl) URL.revokeObjectURL(pendingChatImagePreviewUrl);
    pendingChatImagePreviewUrl = "";
  };

  const stageChatImage = (file) => {
    if (!file.type.startsWith("image/")) {
      alert(currentLang === "mm" ? "ပုံဖိုင်ကို ရွေးချယ်ပါ။" : "Please select an image file.");
      return;
    }
    clearPendingChatImage();
    pendingChatImage = file;
    pendingChatImagePreviewUrl = URL.createObjectURL(file);
    if (imagePreviewImg) imagePreviewImg.src = pendingChatImagePreviewUrl;
    if (imagePreviewName) imagePreviewName.textContent = file.name || (currentLang === "mm" ? "ကင်မရာမှ ပုံ" : "Camera image");
    imagePreview?.classList.remove("hidden");
  };

  const submitChatMessage = () => {
    const text = (input?.value || "").trim();
    if (!text && !pendingChatImage) return;

    if (input) input.value = "";
    if (pendingChatImage) {
      const image = pendingChatImage;
      const filename = image.name || "camera_capture.jpg";
      clearPendingChatImage();
      sendChatImage(image, filename, text);
      return;
    }
    sendQuickChat(text);
  };

  sendBtn?.addEventListener("click", submitChatMessage);
  input?.addEventListener("keydown", (e) => {
    if (e.key === "Enter" && !e.shiftKey) {
      e.preventDefault();
      submitChatMessage();
    }
  });

  uploadBtn?.addEventListener("click", () => imageInput?.click());
  imageInput?.addEventListener("change", () => {
    const file = imageInput.files?.[0];
    if (file) stageChatImage(file);
    if (imageInput) imageInput.value = "";
  });
  removeImageBtn?.addEventListener("click", clearPendingChatImage);

  cameraBtn?.addEventListener("click", async () => {
    if (!navigator.mediaDevices?.getUserMedia) {
      alert(currentLang === "mm" ? "ဒီစက်တွင် ကင်မရာကို အသုံးပြု၍မရပါ။" : "Camera is unavailable on this device.");
      return;
    }

    try {
      chatCameraStream = await navigator.mediaDevices.getUserMedia({
        video: { facingMode: "environment" },
        audio: false,
      });
      if (cameraVideo) cameraVideo.srcObject = chatCameraStream;
      cameraPanel?.classList.remove("hidden");
    } catch (err) {
      alert(currentLang === "mm" ? "ကင်မရာကို ဖွင့်၍မရပါ။" : "Unable to open the camera.");
    }
  });

  const stopChatCamera = () => {
    if (chatCameraStream) {
      chatCameraStream.getTracks().forEach((track) => track.stop());
      chatCameraStream = null;
    }
    if (cameraVideo) cameraVideo.srcObject = null;
    cameraPanel?.classList.add("hidden");
  };

  closeCameraBtn?.addEventListener("click", stopChatCamera);
  captureBtn?.addEventListener("click", () => {
    if (!cameraVideo || !cameraCanvas) return;
    cameraCanvas.width = cameraVideo.videoWidth || 640;
    cameraCanvas.height = cameraVideo.videoHeight || 480;
    const context = cameraCanvas.getContext("2d");
    if (!context) {
      alert(currentLang === "mm" ? "ကင်မရာပုံကို မရယူနိုင်ပါ။" : "Unable to capture an image.");
      return;
    }
    context.drawImage(cameraVideo, 0, 0, cameraCanvas.width, cameraCanvas.height);
    cameraCanvas.toBlob((blob) => {
      if (blob) stageChatImage(new File([blob], "camera_capture.jpg", { type: "image/jpeg" }));
      stopChatCamera();
    }, "image/jpeg", 0.92);
  });
}

function findRecognizedAnimal(data, recognizedName) {
  const recognizedAnimal = data.animal || data.analysis || {};
  const identityValues = [
    recognizedAnimal.slug,
    recognizedAnimal.id,
    recognizedAnimal.name_en,
    recognizedAnimal.name_mm,
    recognizedAnimal.scientific_name,
    recognizedName,
  ]
    .filter((value) => value !== undefined && value !== null && String(value).trim() !== "")
    .map((value) => String(value).toLowerCase().replace(/[^a-z0-9\u1000-\u109f]/g, ""));

  const matchedAnimal = animalsCache.find((animal) => {
    const animalValues = [
      animal.slug,
      animal.id,
      animal.name_en,
      animal.name_mm,
      animal.scientific_name,
      animal.species_en,
      animal.species_mm,
    ]
      .filter((value) => value !== undefined && value !== null && String(value).trim() !== "")
      .map((value) => String(value).toLowerCase().replace(/[^a-z0-9\u1000-\u109f]/g, ""));
    return animalValues.some((animalValue) =>
      identityValues.some(
        (identityValue) =>
          identityValue &&
          (animalValue === identityValue ||
            animalValue.includes(identityValue) ||
            identityValue.includes(animalValue))
      )
    );
  });

  const merged = { ...(matchedAnimal || {}), ...(recognizedAnimal || {}) };
  if (matchedAnimal?.zone && (!recognizedAnimal.zone_code && !recognizedAnimal.zone)) {
    merged.zone = matchedAnimal.zone;
  }
  return merged;
}

function getAnimalSampleImage(animalName) {
  const normalizedName = String(animalName || "").toLowerCase();
  if (normalizedName.includes("tiger")) return "assets/hero-tiger.jpg";
  if (normalizedName.includes("giraffe")) return "assets/hero-giraffes.jpg";
  if (normalizedName.includes("elephant")) return "assets/hero-elephants.jpg";
  return "";
}

function sanitizeExtraAiText(rawText, animal, animalName) {
  if (!rawText) return "";

  const knownLines = new Set(
    [
      animal?.name_mm,
      animal?.name_en,
      animalName,
      animal?.scientific_name,
      animal?.diet_mm,
      animal?.diet_en,
      animal?.habitat_mm,
      animal?.habitat_en,
      animal?.region_mm,
      animal?.distribution_mm,
      animal?.region_en,
      animal?.distribution_en,
      animal?.lifespan_mm,
      animal?.lifespan_en,
      animal?.characteristics_mm,
      animal?.characteristics_en,
      animal?.story_mm,
      animal?.story_en,
      animal?.visitor_tips_mm,
      animal?.iucn_status,
      animal?.conservation_mm,
      animal?.conservation_en,
    ]
      .filter(Boolean)
      .map((s) => String(s).trim().replace(/\s+/g, " "))
  );

  const labelPrefixes = [
    /^\[\s*Animal Profile Form\s*\]$/i,
    /^\[\s*အသေးစိတ်\s*ရှင်းလင်းချက်\s*\]$/,
    /^အသေးစိတ်\s*ထူးခြားချက်များ\s*:?$/,
    /^အမည်\s*:/,
    /^မြန်မာအမည်\s*:/,
    /^အင်္ဂလိပ်အမည်\s*:/,
    /^သိပ္ပံအမည်\s*:/,
    /^မျိုးစိတ်\s*:/,
    /^အမျိုးအစား\s*:/,
    /^အစားအစာ\s*:/,
    /^နေထိုင်ရာ\s*:/,
    /^နေထိုင်ဒေသ\s*:/,
    /^သက်တမ်း\s*:/,
    /^ထိန်းသိမ်းမှု(\s*အခြေအနေ)?\s*:/,
    /^အကြောင်းအရာ\s*:/,
  ];

  const cleanedLines = String(rawText)
    .split(/\r?\n/)
    .map((line) => line.trim())
    .filter((line) => {
      if (!line) return false;
      if (labelPrefixes.some((rx) => rx.test(line))) return false;
      const normalized = line.replace(/\s+/g, " ");
      if (knownLines.has(normalized)) return false;
      for (const known of knownLines) {
        if (known.length >= 25 && (normalized.includes(known) || known.includes(normalized))) {
          return false;
        }
      }
      return true;
    });

  return cleanedLines.join("\n").trim();
}

function appendAnimalProfile(win, animal, animalName, previewUrl, confidence, extraAiText = "") {
  if (!win) return null;
  const isMM = currentLang === "mm";
  const card = document.createElement("section");
  card.className = "msg bot w-full max-w-sm overflow-hidden";

  const image = document.createElement("img");
  image.className = "block w-full max-h-56 object-cover rounded-xl mb-3";
  image.alt = animalName || (isMM ? "တိရစ္ဆာန်ပုံ" : "Animal photo");
  image.src = animal.image_url || getAnimalSampleImage(animalName) || previewUrl;
  image.addEventListener("error", () => {
    if (image.src !== previewUrl) image.src = previewUrl;
  }, { once: true });
  card.appendChild(image);

  const title = document.createElement("h3");
  title.className = "text-base font-bold text-primary";
  title.textContent = isMM
    ? `${animal.name_mm || animalName || "အမည်မသိ"}${animal.name_en ? ` (${animal.name_en})` : ""}`
    : `${animal.name_en || animalName || "Unknown animal"}${animal.name_mm ? ` (${animal.name_mm})` : ""}`;
  card.appendChild(title);

  if (animal.scientific_name) {
    const scientificName = document.createElement("p");
    scientificName.className = "text-xs italic text-outline mb-1";
    scientificName.textContent = animal.scientific_name;
    card.appendChild(scientificName);
  }

  if (typeof confidence === "number") {
    const confidenceLabel = document.createElement("p");
    confidenceLabel.className = "text-[11px] text-outline mb-2";
    confidenceLabel.textContent = `${isMM ? "ယုံကြည်မှု" : "Recognition confidence"}: ${Math.round(confidence <= 1 ? confidence * 100 : confidence)}%`;
    card.appendChild(confidenceLabel);
  }

  const speciesVal = isMM
    ? (animal.animal_class_mm || animal.species_mm || animal.species_en)
    : (animal.species_en || animal.species_mm || animal.animal_class_mm);

  const categoryDietTypeVal = [animal.category || animal.diet_category_mm, animal.diet_type]
    .filter(Boolean)
    .filter((v, i, arr) => arr.indexOf(v) === i)
    .join(" / ");

  const summaryRows = [
    [isMM ? "မျိုးစိတ်" : "Species", speciesVal],
    [isMM ? "အမျိုးအစား / အစားအစာအမျိုးအစား" : "Category / Diet Type", categoryDietTypeVal],
  ].filter(([, val]) => val);

  if (summaryRows.length > 0) {
    const summaryWrap = document.createElement("div");
    summaryWrap.className = "mt-2 mb-2 overflow-x-auto rounded-xl border border-outline-variant/40 bg-surface-container-low/70 p-2";
    const summaryTable = document.createElement("table");
    summaryTable.className = "w-full border-collapse";
    const summaryTbody = document.createElement("tbody");

    summaryRows.forEach(([label, val]) => {
      const tr = document.createElement("tr");
      tr.className = "border-b border-outline-variant/30 last:border-none";
      const th = document.createElement("th");
      th.className = "py-1.5 pr-2 text-left text-[11px] font-bold text-primary align-top";
      th.textContent = label;
      const td = document.createElement("td");
      td.className = "py-1.5 text-[11px] text-on-surface align-top";
      td.textContent = String(val);
      tr.append(th, td);
      summaryTbody.appendChild(tr);
    });

    summaryTable.appendChild(summaryTbody);
    summaryWrap.appendChild(summaryTable);
    card.appendChild(summaryWrap);
  }

  const aboutText = isMM
    ? (animal.characteristics_mm || animal.story_mm || animal.visitor_tips_mm || animal.characteristics_en || "")
    : (animal.characteristics_en || animal.story_en || animal.characteristics_mm || "");

  const conservationVal = isMM
    ? (animal.iucn_status || animal.conservation_mm || animal.conservation_en || "")
    : (animal.iucn_status || animal.conservation_en || animal.conservation_mm || "");

  const zoneVal = animal.zone
    ? (isMM ? (animal.zone.name_mm || animal.zone.name_en) : (animal.zone.name_en || animal.zone.name_mm))
    : (isMM ? (animal.zone_name_mm || animal.region_mm || "") : (animal.zone_name_en || animal.region_en || ""));

  const fields = [
    [isMM ? "အစားအစာ" : "Diet", isMM ? (animal.diet_mm || animal.diet_en) : (animal.diet_en || animal.diet_mm)],
    [isMM ? "နေထိုင်ရာ" : "Habitat", isMM ? (animal.habitat_mm || animal.habitat_en) : (animal.habitat_en || animal.habitat_mm)],
    [isMM ? "နေထိုင်ဒေသ" : "Region", isMM ? (animal.region_mm || animal.distribution_mm || animal.region_en) : (animal.region_en || animal.distribution_en || animal.region_mm)],
    [isMM ? "သက်တမ်း" : "Lifespan", isMM ? (animal.lifespan_mm || animal.lifespan_en) : (animal.lifespan_en || animal.lifespan_mm)],
    [isMM ? "ထိန်းသိမ်းမှုအခြေအနေ" : "Conservation status", conservationVal],
    [isMM ? "ရှားပါးမျိုးစိတ်" : "Rare species", typeof animal.is_rare === "boolean" ? (animal.is_rare ? (isMM ? "ဟုတ်ကဲ့" : "Yes") : (isMM ? "မဟုတ်ပါ" : "No")) : ""],
    [isMM ? "ပြကွက်" : "Enclosure", zoneVal],
    [isMM ? "အကြောင်းအရာ" : "About", aboutText],
  ].filter(([, value]) => value);

  fields.forEach(([label, value]) => {
    const field = document.createElement("p");
    field.className = "mt-1 text-xs leading-relaxed text-on-surface";
    const fieldLabel = document.createElement("strong");
    fieldLabel.textContent = `${label}: `;
    field.append(fieldLabel, document.createTextNode(String(value)));
    card.appendChild(field);
  });

  const cleanExtraText = sanitizeExtraAiText(extraAiText, animal, animalName);
  if (cleanExtraText) {
    const aiSection = document.createElement("div");
    aiSection.className = "mt-2.5 pt-2.5 border-t border-outline-variant/30";

    const aiHeading = document.createElement("h4");
    aiHeading.className = "text-[11px] font-bold text-primary mb-1";
    aiHeading.textContent = isMM ? "အပိုသိမှတ်ဖွယ်များ" : "Additional Notes";

    const aiNote = document.createElement("p");
    aiNote.className = "text-xs leading-relaxed text-on-surface whitespace-pre-line";
    aiNote.textContent = cleanExtraText;

    aiSection.append(aiHeading, aiNote);
    card.appendChild(aiSection);
  }

  win.appendChild(card);
  return card;
}

async function sendChatImage(fileBlob, filename, userMessage) {
  toggleMomoCornerChat(true);
  const win = document.getElementById("chatMessages");
  if (!win) return;
  const previewUrl = URL.createObjectURL(fileBlob);
  const imageBubble = document.createElement("div");
  imageBubble.className = "msg user";
  const image = document.createElement("img");
  image.src = previewUrl;
  image.alt = "Uploaded image";
  image.className = "block w-44 max-h-52 object-cover rounded-lg mb-1";
  const fileLabel = document.createElement("span");
  fileLabel.className = "text-[11px]";
  fileLabel.textContent = filename;
  imageBubble.append(image, fileLabel);
  if (userMessage) {
    const message = document.createElement("p");
    message.className = "mt-2 whitespace-pre-wrap";
    message.textContent = userMessage;
    imageBubble.appendChild(message);
  }
  win.appendChild(imageBubble);
  win.scrollTop = win.scrollHeight;

  const loadingBubble = document.createElement("div");
  loadingBubble.className = "msg bot";
  loadingBubble.textContent = currentLang === "mm" ? "⏳ ပုံကို စစ်ဆေးနေပါသည်..." : "⏳ Identifying the animal...";
  win.appendChild(loadingBubble);
  win.scrollTop = win.scrollHeight;

  try {
    const formData = new FormData();
    formData.append("file", fileBlob, filename);
    const res = await fetch(`${API_BASE}/recognize`, { method: "POST", body: formData });
    const raw = await res.json();
    if (!res.ok) {
      loadingBubble.textContent = raw.detail || (currentLang === "mm" ? "ပုံကို စစ်ဆေး၍မရပါ။" : "Image recognition failed.");
      return;
    }

    const data = raw?.data && typeof raw.data === "object" ? raw.data : raw;
    const prediction = data.prediction || {};
    const topPredictions = Array.isArray(data.top_predictions)
      ? data.top_predictions
      : Array.isArray(data.predictions)
      ? data.predictions
      : [];
    const name =
      data.animal_name ||
      data.animal?.name_en ||
      data.animal?.name_mm ||
      data.analysis?.name_en ||
      data.analysis?.name_mm ||
      data.cnn_class ||
      prediction.label ||
      topPredictions[0]?.label ||
      topPredictions[0]?.name ||
      "";
    const confidence = data.confidence_pct ?? data.confidence ?? prediction.confidence ?? topPredictions[0]?.confidence;
    const animal = findRecognizedAnimal(data, name);

    if (name) {
      let extraAiText = "";
      const profileDetails = [
        `Name (MM): ${animal.name_mm || ""}`,
        `Name (EN): ${animal.name_en || ""}`,
        `Species: ${animal.animal_class_mm || animal.species_en || animal.species_mm || ""}`,
        `Scientific name: ${animal.scientific_name || ""}`,
        `Category: ${animal.category || animal.diet_category_mm || ""}`,
        `Diet type: ${animal.diet_type || animal.diet_category_mm || ""}`,
        `Diet (MM): ${animal.diet_mm || ""}`,
        `Diet (EN): ${animal.diet_en || ""}`,
        `Habitat (MM): ${animal.habitat_mm || ""}`,
        `Habitat (EN): ${animal.habitat_en || ""}`,
        `Region (MM): ${animal.region_mm || animal.distribution_mm || ""}`,
        `Region (EN): ${animal.region_en || animal.distribution_en || ""}`,
        `Lifespan (MM): ${animal.lifespan_mm || ""}`,
        `Lifespan (EN): ${animal.lifespan_en || ""}`,
        `Characteristics (MM): ${animal.characteristics_mm || ""}`,
        `Characteristics (EN): ${animal.characteristics_en || ""}`,
        `Conservation status: ${animal.iucn_status || animal.conservation_mm || animal.conservation_en || ""}`,
        `Visitor tips (MM): ${animal.visitor_tips_mm || ""}`,
        `Enclosure: ${animal.zone?.name_mm || animal.zone?.name_en || animal.zone_name_mm || ""}`,
      ].filter((detail) => !detail.endsWith(": ")).join("\n");

      const prompt = [
        `An uploaded animal photo was identified as ${name}.`,
        `Answer in ${currentLang === "mm" ? "Burmese" : "English"}.`,
        "Give only 2-3 brief, interesting supplementary facts NOT already listed in the CSV profile below (such as behavior, adaptations, or visitor observation tips). Do not output an '[Animal Profile Form]' or repeat the existing fields.",
        `Existing CSV zoo profile (do not repeat):\n${profileDetails || "None."}`,
        `Visitor's message: ${userMessage || "Give me extra interesting facts about this animal."}`,
      ].join("\n\n");

      const chatRes = await fetch(`${API_BASE}/chat`, {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ message: prompt, lang: "auto" }),
      });
      if (chatRes.ok) {
        const chatData = await chatRes.json();
        extraAiText = chatData.reply || chatData.answer || "";
      }

      loadingBubble.remove();
      appendAnimalProfile(win, animal, name, previewUrl, confidence, extraAiText);
    } else {
      loadingBubble.textContent = currentLang === "mm"
        ? "ဤပုံတွင် တိရစ္ဆာန်ကို မခွဲခြားနိုင်ပါ။"
        : "I could not identify an animal in this image.";
    }
  } catch (err) {
    loadingBubble.textContent = currentLang === "mm"
      ? "ကွန်ရက်ပြဿနာကြောင့် ပုံ သို့မဟုတ် အချက်အလက်များကို မရယူနိုင်ပါ။"
      : `Unable to analyze the image or load animal details: ${err.message || "network error"}`;
  } finally {
    win.scrollTop = win.scrollHeight;
  }
}

function isProgressOrRemainingQuery(text) {
  const q = text.toLowerCase();
  return (
    q.includes("ကြည့်ပြီး") ||
    q.includes("လည်ပတ်ပြီး") ||
    q.includes("လေ့လာပြီး") ||
    q.includes("ဘာကျန်") ||
    q.includes("ကျန်သေး") ||
    q.includes("visited") ||
    q.includes("remaining") ||
    q.includes("what have i seen")
  );
}

function buildStructuredProgressCardHtml() {
  const isMM = currentLang === "mm";
  const visitedList = animalsCache.filter((a) => visitedIds.has(a.id));
  const remainingSorted = getSortedAnimalsByDistanceFromCurrent().filter((a) => !visitedIds.has(a.id));
  const currX = zooDataState.liveCustomX ?? 500;
  const currY = zooDataState.liveCustomY ?? 200;

  const visitedItems = visitedList.length
    ? visitedList
        .map(
          (a) =>
            `<li class="flex items-center justify-between py-1 px-2 rounded-lg bg-primary-fixed/40 text-xs font-semibold text-primary">
              <span class="flex items-center gap-1"><span class="material-symbols-outlined text-[16px]" aria-hidden="true">check_circle</span>${isMM ? a.name_mm : a.name_en}</span>
              <span>${isMM ? "ပြီးပြီ" : "Done"}</span>
            </li>`
        )
        .join("")
    : `<li class="text-xs text-outline py-1">${isMM ? "မရှိသေးပါ" : "None yet"}</li>`;

  const remainingItems = remainingSorted.length
    ? remainingSorted
        .map((a) => {
          const zCode = a.zone?.code || getDefaultDestKey();
          const nObj = zooDataState.nodeMap[zCode];
          const distM = nObj
            ? Math.max(10, Math.round(Math.hypot((nObj.custom_x ?? 500) - currX, (nObj.custom_y ?? 500) - currY) * 1.15))
            : 120;
          return `
          <div class="flex items-center justify-between gap-2 p-2 rounded-xl bg-surface-container-low border border-outline-variant/40">
            <div class="min-w-0">
              <div class="text-xs font-bold text-on-surface truncate">${isMM ? a.name_mm : a.name_en}</div>
              <div class="text-[11px] text-outline">~${distM} m ${isMM ? "အကွာ" : "away"}</div>
            </div>
            <button type="button" onclick="navigateToZone('${zCode}')" class="px-3 py-1 rounded-full bg-primary text-on-primary text-[11px] font-bold shrink-0 cursor-pointer">
              ${isMM ? "သွားကြည့်ရန်" : "Go"}
            </button>
          </div>
        `;
        })
        .join("")
    : `<div class="text-xs font-bold text-primary">${isMM ? "အားလုံး ကြည့်ပြီးပါပြီ။" : "All completed."}</div>`;

  return `
    <div class="space-y-3 min-w-[220px]">
      <div>
        <div class="text-xs font-extrabold text-primary mb-1">${isMM ? `ကြည့်ပြီးသား (${visitedList.length})` : `Visited (${visitedList.length})`}</div>
        <ul class="space-y-1">${visitedItems}</ul>
      </div>
      <div>
        <div class="text-xs font-extrabold text-secondary mb-1">${isMM ? `ကျန်ရှိသည်များ (အနီးဆုံးစဉ်)` : `Remaining (Nearest First)`}</div>
        <div class="space-y-1.5">${remainingItems}</div>
      </div>
    </div>
  `;
}

async function sendQuickChat(text) {
  toggleMomoCornerChat(true);
  const win = document.getElementById("chatMessages");
  if (!win) return;

  const userBubble = document.createElement("div");
  userBubble.className = "msg user";
  userBubble.textContent = text;
  win.appendChild(userBubble);
  win.scrollTop = win.scrollHeight;

  if (isProgressOrRemainingQuery(text)) {
    win.innerHTML += `<div class="msg bot">${buildStructuredProgressCardHtml()}</div>`;
    win.scrollTop = win.scrollHeight;
    return;
  }

  try {
    const res = await fetch(`${API_BASE}/chat`, {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ message: text, lang: "auto" }),
    });
    const data = await res.json();
    const replyText = data.reply || data.answer || "";

    const botBubble = document.createElement("div");
    botBubble.className = "msg bot";
    botBubble.textContent = replyText;

    if (data.route_target_node) {
      const actionWrap = document.createElement("div");
      actionWrap.style.marginTop = "6px";
      const navBtn = document.createElement("button");
      navBtn.type = "button";
      navBtn.className = "btn btn-primary";
      navBtn.onclick = () => navigateToZone(data.route_target_node);
      navBtn.innerHTML = `<span class="material-symbols-outlined text-[18px]" aria-hidden="true">directions</span> ${currentLang === "mm" ? "သွားကြည့်ရန်" : "Map"}`;
      actionWrap.appendChild(navBtn);
      botBubble.appendChild(actionWrap);
    }

    win.appendChild(botBubble);
  } catch (err) {
    const errBubble = document.createElement("div");
    errBubble.className = "msg bot";
    errBubble.textContent =
      currentLang === "mm"
        ? "ဆာဗာသို့ ချိတ်ဆက်၍မရပါ။"
        : `Unable to reach the chat server: ${err.message || "network error"}`;
    win.appendChild(errBubble);
  } finally {
    win.scrollTop = win.scrollHeight;
  }
}

// ---------------- PROGRESS & BADGES ----------------
async function loadVisitorProgress() {
  try {
    const res = await fetch(`${API_BASE}/progress/${SESSION_ID}`);
    if (!res.ok) {
      renderBadgeTierHistory();
      return;
    }
    const data = await res.json();
    const backendVisited = Array.isArray(data.visited_animal_ids) ? data.visited_animal_ids : [];
    const backendBadges = Array.isArray(data.badge_animal_ids) ? data.badge_animal_ids : [];

    if (backendVisited.length === 0 && backendBadges.length === 0) {
      visitedIds = new Set();
      badgeIds = new Set();
      completedZooRuns = 0;
      try {
        localStorage.removeItem(DAILY_STATE_STORAGE_KEY);
        localStorage.removeItem(RANK_HISTORY_STORAGE_KEY);
      } catch (e) {}
      persistDailyProgressState();
      renderBadgeTierHistory();
      return;
    }

    visitedIds = new Set(backendVisited);
    badgeIds = new Set(backendBadges);

    persistDailyProgressState();
    evaluateCompletionAndAwardRunBadge();
    renderBadgeTierHistory();
  } catch (e) {
    renderBadgeTierHistory();
  }
}

async function recordVisitProgress(animalId, badgeEarned) {
  if (!animalId) return;
  visitedIds.add(animalId);
  if (badgeEarned) badgeIds.add(`animal_quiz_${animalId}`);
  persistDailyProgressState();
  evaluateCompletionAndAwardRunBadge();
  renderBadgeTierHistory();

  try {
    await fetch(`${API_BASE}/progress/visit`, {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ visitor_session: SESSION_ID, animal_id: animalId, badge_earned: badgeEarned }),
    });
  } catch (e) {}
}

// ---------------- AUTOCOMPLETE SEARCH ----------------
function getNodeVisualMeta(node) {
  const matchedAnimal = animalsCache.find(
    (a) =>
      a.zone?.code === node.node_key ||
      (node.label_mm && a.name_mm && node.label_mm.toLowerCase().includes(a.name_mm.toLowerCase())) ||
      (node.label_en && a.name_en && node.label_en.toLowerCase().includes(a.name_en.toLowerCase()))
  );

  if (matchedAnimal && matchedAnimal.image_url) {
    return { img: matchedAnimal.image_url, icon: "pets", badge: currentLang === "mm" ? "တိရစ္ဆာန်ပြကွက်" : "Animal" };
  }
  if (node.node_type === "entrance") {
    return { img: null, icon: "door_front", badge: currentLang === "mm" ? "ဝင်ပေါက်" : "Gate" };
  }
  if (node.node_type === "facility") {
    return { img: null, icon: "business", badge: currentLang === "mm" ? "ဝန်ဆောင်မှု" : "Facility" };
  }
  return { img: null, icon: "landscape", badge: currentLang === "mm" ? "ပြကွက်" : "Zone" };
}

function getNodeDisplayLabel(node) {
  if (!node) return "";
  return node.label_mm || node.label_en || node.node_key;
}

function renderSearchDropdown(type, query = "") {
  const isStart = type === "start";
  const menu = document.getElementById(isStart ? "startDropdownMenu" : "destDropdownMenu");
  const hiddenSel = document.getElementById(isStart ? "startNodeSelect" : "destNodeSelect");
  const inputEl = document.getElementById(isStart ? "startNodeSearch" : "destNodeSearch");
  if (!menu || !hiddenSel || !inputEl) return;

  const selectableNodes = zooDataState.nodes.filter((n) => n.node_type !== "yellow_road");
  const q = query.trim().toLowerCase();

  let matches = [];
  let headerTitle = "";

  if (!q) {
    matches = selectableNodes.slice(0, 5);
    headerTitle = currentLang === "mm" ? "CSV Point နေရာများ (၅) ခု" : "Top 5 locations";
  } else {
    matches = selectableNodes.filter((n) => {
      const hay = `${n.node_key} ${n.label_en || ""} ${n.label_mm || ""}`.toLowerCase();
      return hay.includes(q);
    });
    headerTitle =
      currentLang === "mm"
        ? `ရှာဖွေတွေ့ရှိမှု (${matches.length})`
        : `CSV Matches (${matches.length})`;
  }

  if (matches.length === 0) {
    menu.innerHTML = `
      <div class="p-4 text-center text-xs text-outline">
        ${currentLang === "mm" ? "ရှာဖွေမှု မတွေ့ရှိပါ။ အခြားအမည် ရိုက်ကြည့်ပါ။" : "No matching CSV locations found."}
      </div>
    `;
    menu.classList.remove("hidden");
    return;
  }

  const headerHtml = `<div class="px-3.5 py-2 bg-surface-container-low text-[11px] font-bold uppercase tracking-wider text-outline border-b border-outline-variant/40">${headerTitle}</div>`;

  const itemsHtml = matches
    .map((n) => {
      const meta = getNodeVisualMeta(n);
      const label = getNodeDisplayLabel(n);
      const isSelected = hiddenSel.value === n.node_key;
      const thumbHtml = meta.img
        ? `<img src="${meta.img}" alt="${n.label_en}" class="w-10 h-10 rounded-lg object-cover shrink-0 border border-outline-variant/40" />`
        : `<div class="w-10 h-10 rounded-lg bg-primary-fixed/70 text-primary flex items-center justify-center shrink-0"><span class="material-symbols-outlined" aria-hidden="true">${meta.icon}</span></div>`;

      return `
        <button type="button" data-node-key="${n.node_key}" class="kb-option-item w-full px-3.5 py-2.5 flex items-center gap-3 text-left hover:bg-surface-container-low transition-colors border-b border-outline-variant/20 last:border-none ${isSelected ? "bg-primary-fixed/30" : ""}">
          ${thumbHtml}
          <div class="min-w-0 flex-1">
            <div class="text-sm font-semibold text-on-surface truncate">${label}</div>
            <div class="text-[11px] text-outline flex items-center gap-1.5">
              <span class="px-1.5 py-0.2 rounded bg-surface-container text-[10px] font-bold">${meta.badge}</span>
              <span>${Number(n.lat).toFixed(5)}, ${Number(n.lng).toFixed(5)}</span>
            </div>
          </div>
          ${isSelected ? '<span class="material-symbols-outlined text-primary text-[18px]">check_circle</span>' : ""}
        </button>
      `;
    })
    .join("");

  menu.innerHTML = headerHtml + itemsHtml;
  menu.classList.remove("hidden");

  menu.querySelectorAll(".kb-option-item").forEach((btn) => {
    btn.addEventListener("click", () => {
      const selectedKey = btn.getAttribute("data-node-key");
      selectNodeFromAutocomplete(type, selectedKey);
      menu.classList.add("hidden");
    });
  });
}

function selectNodeFromAutocomplete(type, nodeKey) {
  const isStart = type === "start";
  const hiddenSel = document.getElementById(isStart ? "startNodeSelect" : "destNodeSelect");
  const inputEl = document.getElementById(isStart ? "startNodeSearch" : "destNodeSearch");
  const clearBtn = document.getElementById(isStart ? "clearStartSearch" : "clearDestSearch");
  const nodeObj = zooDataState.nodeMap[nodeKey];

  if (!hiddenSel || !inputEl || !nodeObj) return;

  hiddenSel.value = nodeKey;
  inputEl.value = getNodeDisplayLabel(nodeObj);
  if (clearBtn) clearBtn.classList.remove("hidden");
  hiddenSel.dispatchEvent(new Event("change"));
}

function setupAutocompleteInputs() {
  ["start", "dest"].forEach((type) => {
    const isStart = type === "start";
    const wrapper = document.getElementById(isStart ? "startSearchWrapper" : "destSearchWrapper");
    const inputEl = document.getElementById(isStart ? "startNodeSearch" : "destNodeSearch");
    const clearBtn = document.getElementById(isStart ? "clearStartSearch" : "clearDestSearch");
    const menu = document.getElementById(isStart ? "startDropdownMenu" : "destDropdownMenu");

    if (!inputEl || !wrapper || !menu) return;

    inputEl.addEventListener("focus", () => renderSearchDropdown(type, ""));

    inputEl.addEventListener("input", (e) => {
      const val = e.target.value;
      if (clearBtn) clearBtn.classList.toggle("hidden", !val);
      renderSearchDropdown(type, val);
    });

    if (clearBtn) {
      clearBtn.addEventListener("click", () => {
        inputEl.value = "";
        clearBtn.classList.add("hidden");
        inputEl.focus();
        renderSearchDropdown(type, "");
      });
    }

    document.addEventListener("click", (e) => {
      if (!wrapper.contains(e.target)) menu.classList.add("hidden");
    });
  });
}

window.swapLocations = function () {
  const startSel = document.getElementById("startNodeSelect");
  const destSel = document.getElementById("destNodeSelect");
  if (!startSel || !destSel) return;

  const temp = startSel.value;
  selectNodeFromAutocomplete("start", destSel.value);
  selectNodeFromAutocomplete("dest", temp);
};
