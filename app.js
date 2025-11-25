document.addEventListener('DOMContentLoaded', () => {
    
    // --- CONFIGURATION ---
    const API_BASE_URL = "https://shiner-touched-escargot.ngrok-free.app";

    // --- STATE ---
    let queue = [];
    let currentSongIndex = -1;
    let isPlaying = false;
    const audio = new Audio();
    let currentObjectUrl = null; // For the *audio* blob only

    // --- SELECTORS ---
    const addSongForm = document.getElementById('add-song-form');
    const urlInput = document.getElementById('youtube-url-input');
    const addSongBtn = document.getElementById('add-song-btn');
    const addBtnText = document.getElementById('add-btn-text');
    const loader = document.getElementById('loader');
    const errorMessage = document.getElementById('error-message');
    const playlistQueue = document.getElementById('playlist-queue');
    const emptyQueueMessage = document.getElementById('empty-queue-message');
    const nowPlayingThumb = document.getElementById('now-playing-thumb');
    const nowPlayingTitle = document.getElementById('now-playing-title');
    const playPauseBtn = document.getElementById('play-pause-btn');
    const playPauseIcon = document.getElementById('play-pause-icon');
    const prevBtn = document.getElementById('prev-btn');
    const nextBtn = document.getElementById('next-btn');
    const timeCurrent = document.getElementById('time-current');
    const timeDuration = document.getElementById('time-duration');
    const playbackSlider = document.getElementById('playback-slider');
    const downloadsPanel = document.getElementById('downloads-panel');
    const downloadsList = document.getElementById('downloads-list');
    const emptyDownloadsMessage = document.getElementById('empty-downloads-message');
    const addPanel = document.getElementById('add-song-panel');
    const queuePanel = document.getElementById('queue-panel');
    const addToggle = document.getElementById('toggle-add-song');
    const queueToggle = document.getElementById('toggle-queue');
    const overlay = document.getElementById('mobile-panel-overlay');
    const closeButtons = document.querySelectorAll('.panel-close-btn');

    let downloadsMetaCache = { map: new Map(), timestamp: 0 };
    const DOWNLOADS_META_TTL_MS = 30 * 1000;
    // --- ▼▼▼ VISUALIZER VARIABLES (WITH BEAT-DETECT LOGIC) ▼▼▼ ---
    let audioContext = null; // <-- MODIFIED: Start as null to fix browser policy
    let analyser, source, dataArray;
    let scene, camera, renderer, clock, particles;
    let glowParticles, glowMaterial, bgMesh, bgUniforms, composer, outlineParticles, outlineMaterial;
    let particleMaterial; 
    let bufferLength;
    let particleCount = 20000;

    // These will store the 3D positions for our shapes
    let targetBlobs, targetBox, targetSphere, targetTorus;
    let targetPyramid, targetStar, targetSpiral, targetHelix;
    let targetTorusKnot, targetMobius, targetLissajous, targetHeart;
    let targetExplosion;
    let currentTarget; // Which shape we are morphing to
    let targetTitle; // particles arranged as song title
    let hasSeenFirstBass = true; // don't morph shapes until first bass drop

    const TITLE_HOLD_SECONDS = 1.5; // Minimum time to pin particles to the title
    let titleHoldUntil = 0; // Clock time (seconds) to keep title locked in place
    let titleActive = false; // Track when we are intentionally showing the title shape
    let titleAwaitingBeat = false; // Keep title visible until first bass impact

    // State for morphing
    let morphCycle = 0;
    let lastMorphTime = 0;

    const MORPH_COOLDOWN = 2; // Cooldown (in seconds) between morphs (reduced)
    let averageIntensity = 0; // Running average of music intensity
    const STATIC_MORPH_DURATION = 1.1;
    let smoothMorph = null;

    function startSmoothMorph(targetArray, duration = STATIC_MORPH_DURATION) {
        if (!targetArray || !particles || !particles.geometry || !particles.geometry.attributes?.position) return;
        const posAttr = particles.geometry.attributes.position;
        if (!posAttr.array || posAttr.array.length !== targetArray.length) return;
        smoothMorph = {
            start: new Float32Array(posAttr.array),
            target: new Float32Array(targetArray),
            startTime: clock ? clock.getElapsedTime() : 0,
            duration: Math.max(0.1, duration)
        };
    }

    function clearSmoothMorph() {
        smoothMorph = null;
    }

    function setCurrentTarget(targetArray, options = {}) {
        const { allowSmooth = true } = options;
        currentTarget = targetArray;
        if (!targetArray || targetArray === targetBlobs || !allowSmooth) {
            clearSmoothMorph();
            return;
        }
        startSmoothMorph(targetArray);
    }
    // --- ▲▲▲ END VISUALIZER VARIABLES ▲▲▲ ---

    // --- EVENT LISTENERS ---
    addSongForm.addEventListener('submit', handleAddSong);
    playPauseBtn.addEventListener('click', togglePlayPause);
    nextBtn.addEventListener('click', playNextSong);
    prevBtn.addEventListener('click', playPrevSong);
    audio.addEventListener('timeupdate', updateTimeAndSlider);
    audio.addEventListener('loadedmetadata', updateDuration);
    audio.addEventListener('ended', playNextSong);
    playbackSlider.addEventListener('input', (e) => {
        audio.currentTime = e.target.value;
    });

    const togglePanel = (panel) => {
        const panels = [addPanel, queuePanel];
        const wasActive = panel?.classList.contains('active');
        panels.forEach((p) => p?.classList.remove('active'));
        document.body.classList.remove('panel-open');
        overlay?.classList.remove('active');

        if (!wasActive && panel) {
            panel.classList.add('active');
            document.body.classList.add('panel-open');
            overlay?.classList.add('active');
        }
    };

    addToggle?.addEventListener('click', () => togglePanel(addPanel));
    queueToggle?.addEventListener('click', () => togglePanel(queuePanel));
    overlay?.addEventListener('click', () => togglePanel(null));
    closeButtons.forEach((btn) => btn.addEventListener('click', () => togglePanel(null)));

    window.addEventListener('resize', () => {
        if (window.innerWidth > 768) {
            togglePanel(null);
        }
    });

    // --- INITIALIZE VISUALIZER ---
    // initVisualizer() moved below so shapeTargets/totalShapes are defined first

    // --- HELPER FUNCTION: Fetch Blob ---
    // Client-side limiter + memoization to avoid spamming backend
    const clientLimiter = (() => {
        const MAX_PER_MINUTE = 359;
        const REFILL_INTERVAL_MS = 1000;
        let capacity = MAX_PER_MINUTE;
        let lastRefill = Date.now();
        const queue = [];

        const memo = new Map(); // key -> { value, expires }

        function refill() {
            const now = Date.now();
            const elapsed = now - lastRefill;
            if (elapsed < 1000) return;
            lastRefill = now;
            const add = Math.floor((elapsed / 60000) * MAX_PER_MINUTE);
            if (add > 0) capacity = Math.min(MAX_PER_MINUTE, capacity + add);

            while (queue.length > 0 && capacity > 0) {
                const task = queue.shift();
                capacity--;
                Promise.resolve().then(() => task.fn()).then(task.resolve).catch(task.reject);
            }
        }

        setInterval(refill, REFILL_INTERVAL_MS);

        function schedule(fn) {
            return new Promise((resolve, reject) => {
                if (capacity > 0) {
                    capacity--;
                    Promise.resolve().then(() => fn()).then(resolve).catch(reject);
                    return;
                }
                queue.push({ fn, resolve, reject, enqueuedAt: Date.now() });
            });
        }

        async function memoize(key, fn, ttl = 60000) {
            const now = Date.now();
            if (memo.has(key)) {
                const e = memo.get(key);
                if (e.expires > now) return e.value;
                memo.delete(key);
            }

            const run = async () => {
                const v = await fn();
                try { memo.set(key, { value: v, expires: Date.now() + ttl }); } catch (e) { /* ignore */ }
                return v;
            };

            return schedule(run);
        }

        return { schedule, memoize };
    })();

    // Helper: fetch JSON via clientLimiter (optionally memoized)
    async function limitedFetchJson(url, options = {}, cacheKey = null, ttl = 60000) {
        if (cacheKey) {
            return clientLimiter.memoize(cacheKey, async () => {
                const r = await fetch(url, options);
                if (!r.ok) throw new Error(`Network error: ${r.status} ${r.statusText}`);
                return r.json();
            }, ttl);
        }
        return clientLimiter.schedule(async () => {
            const r = await fetch(url, options);
            if (!r.ok) throw new Error(`Network error: ${r.status} ${r.statusText}`);
            return r.json();
        });
    }

    // Helper: fetch a resource and return a blob URL, memoizing the bytes if requested.
    // This implementation uses the Cache Storage API (when available) to persist
    // thumbnail responses across sessions, and also dedups in-flight fetches.
    async function fetchAndCreateBlobUrl(url, cacheKey = null, ttl = 60 * 60 * 1000) {
        if (!url) return null;

        // Use an in-function map to dedupe concurrent fetches for same key/url
        fetchAndCreateBlobUrl._inFlight = fetchAndCreateBlobUrl._inFlight || new Map();
        const dedupeKey = cacheKey || url;
        if (fetchAndCreateBlobUrl._inFlight.has(dedupeKey)) {
            try { return await fetchAndCreateBlobUrl._inFlight.get(dedupeKey); } catch (e) { /* fallthrough */ }
        }

        const p = (async () => {
            try {
                // 1) Try Cache Storage (persist across sessions)
                if (window.caches && caches.open) {
                    try {
                        const cache = await caches.open('thumbnails-cache-v1');
                        let resp = await cache.match(url);
                        if (!resp) {
                            // Fetch via clientLimiter to avoid bursts
                            resp = await clientLimiter.schedule(async () => {
                                const r = await fetch(url, { headers: { 'ngrok-skip-browser-warning': 'true' } });
                                if (!r.ok) throw new Error(`Network error: ${r.status} ${r.statusText}`);
                                return r;
                            });
                            try { await cache.put(url, resp.clone()); } catch (e) { /* ignore cache put failures */ }
                        }
                        const blob = await resp.blob();
                        return URL.createObjectURL(blob);
                    } catch (e) {
                        // Cache API failed — fall back to limited fetch
                    }
                }

                // 2) Fallback: fetch via clientLimiter and return blob URL
                const ab = await clientLimiter.schedule(async () => {
                    const r = await fetch(url, { headers: { 'ngrok-skip-browser-warning': 'true' } });
                    if (!r.ok) throw new Error(`Network error: ${r.status} ${r.statusText}`);
                    return await r.arrayBuffer();
                });
                return URL.createObjectURL(new Blob([ab]));
            } catch (err) {
                console.warn('fetchAndCreateBlobUrl failed for', url, err && (err.message || err));
                return null;
            }
        })();

        fetchAndCreateBlobUrl._inFlight.set(dedupeKey, p);
        try {
            const result = await p;
            // best-effort: store small in-memory memo for immediate reuse (non-persistent)
            try {
                clientLimiter._memo = clientLimiter._memo || new Map();
                if (dedupeKey) clientLimiter._memo.set(dedupeKey, result);
            } catch (e) { /* ignore */ }
            return result;
        } finally {
            fetchAndCreateBlobUrl._inFlight.delete(dedupeKey);
        }
    }

    // Helper: POST JSON via clientLimiter (schedules and returns parsed JSON)
    async function limitedPostJson(url, body, options = {}) {
        const opts = Object.assign({ method: 'POST', headers: { 'Content-Type': 'application/json', 'ngrok-skip-browser-warning': 'true' }, body: JSON.stringify(body) }, options);
        return clientLimiter.schedule(async () => {
            const r = await fetch(url, opts);
            if (!r.ok) {
                const txt = await r.text().catch(() => '');
                throw new Error(`Network error: ${r.status} ${r.statusText} ${txt}`);
            }
            return r.json();
        });
    }

    function mapDownloadsArray(downloads) {
        const map = new Map();
        if (Array.isArray(downloads)) {
            for (const item of downloads) {
                if (item && item.videoId) map.set(item.videoId, item);
            }
        }
        return map;
    }

    function updateDownloadsCache(downloads) {
        downloadsMetaCache = {
            map: mapDownloadsArray(downloads),
            timestamp: Date.now()
        };
    }

    async function fetchDownloadsMap(force = false) {
        const now = Date.now();
        if (!force && downloadsMetaCache.map.size && (now - downloadsMetaCache.timestamp) < DOWNLOADS_META_TTL_MS) {
            return downloadsMetaCache.map;
        }

        const cacheKey = force ? undefined : 'downloads';
        try {
            const data = await limitedFetchJson(`${API_BASE_URL}/api/downloads`, { headers: { 'ngrok-skip-browser-warning': 'true' } }, cacheKey, 60 * 1000);
            updateDownloadsCache(data && data.downloads ? data.downloads : []);
        } catch (err) {
            console.warn('Failed to refresh downloads metadata:', err);
            if (!downloadsMetaCache.map.size) downloadsMetaCache = { map: new Map(), timestamp: now };
        }

        downloadsMetaCache.timestamp = Date.now();
        return downloadsMetaCache.map;
    }

    async function getDownloadMeta(videoId, options = {}) {
        const { force = false } = options;
        const map = await fetchDownloadsMap(force);
        if (map.has(videoId)) return map.get(videoId);
        if (!force) {
            const refreshed = await fetchDownloadsMap(true);
            return refreshed.get(videoId) || null;
        }
        return null;
    }

    // --- CORE FUNCTIONS ---

    async function handleAddSong(e) {
        e.preventDefault();
        const raw = urlInput.value && urlInput.value.trim();
        if (!raw) return;

        setLoading(true);
        errorMessage.textContent = '';

        // Parse input into items: { type: 'video'|'playlist', url }
        const items = parseInputToItems(raw);
        if (items.length === 0) {
            errorMessage.textContent = 'No valid URLs or IDs found.';
            setLoading(false);
            return;
        }

        // Process items sequentially (avoids spamming server)
        try {
            for (let i = 0; i < items.length; i++) {
                const it = items[i];
                // Quick progress feedback (reuse existing loader text)
                addBtnText.textContent = `Processing ${i + 1}/${items.length}...`;

                if (it.type === 'playlist') {
                    // Try expanding playlist via server endpoint; fallback to convert the playlist URL directly
                    await processPlaylistUrl(it.url);
                } else {
                    // single video URL (or constructed from ID)
                    await processSingleVideoUrl(it.url);
                }
            }
            urlInput.value = '';
        } catch (err) {
            console.error('Batch add error:', err);
            errorMessage.textContent = `Error: ${err.message || err}`;
        } finally {
            addBtnText.textContent = 'Add';
            setLoading(false);
            renderQueue();
        }
    }

    // Parse user input (single URL, newline/comma separated IDs or URLs, or a playlist URL)
    function parseInputToItems(input) {
        // split on newlines or commas
        const parts = input.split(/\r?\n|,/).map(p => p.trim()).filter(Boolean);
        const out = [];
        for (const p of parts) {
            // If it's a YouTube playlist URL (contains list=)
            try {
                if (p.includes('list=')) {
                    // normalize URL
                    const url = p.startsWith('http') ? p : `https://www.youtube.com/playlist?list=${p.split('list=')[1] || p}`;
                    out.push({ type: 'playlist', url });
                    continue;
                }
                // If looks like a single 11-char YouTube ID
                if (/^[A-Za-z0-9_-]{11}$/.test(p)) {
                    out.push({ type: 'video', url: `https://www.youtube.com/watch?v=${p}` });
                    continue;
                }
                // If it's youtu.be short URL or youtube watch URL
                if (p.includes('youtube') || p.includes('youtu.be')) {
                    // normalize to full watch URL when possible
                    if (p.includes('youtu.be')) {
                        const id = p.split('/').pop().split('?')[0];
                        if (/^[A-Za-z0-9_-]{11}$/.test(id)) {
                            out.push({ type: 'video', url: `https://www.youtube.com/watch?v=${id}` });
                            continue;
                        }
                    } else {
                        out.push({ type: 'video', url: p });
                        continue;
                    }
                }
                // fallback: treat as ID if length plausible
                if (p.length <= 30) {
                    out.push({ type: 'video', url: `https://www.youtube.com/watch?v=${p}` });
                    continue;
                }
            } catch (e) {
                // ignore and skip
            }
        }
        return out;
    }

    // Attempt to expand playlist server-side, then process each video ID/URL.
    async function processPlaylistUrl(playlistUrl) {
        // try to extract list id
        let listId = null;
        try {
            const u = new URL(playlistUrl);
            listId = u.searchParams.get('list') || null;
        } catch (e) {
            // naive fallback
            const m = playlistUrl.match(/list=([^&]+)/);
            if (m) listId = m[1];
        }

        // 1) Try to get video IDs for the playlist from server
        let videoIds = [];
        if (listId) {
            try {
                const data = await limitedFetchJson(`${API_BASE_URL}/api/playlist/${encodeURIComponent(listId)}`, {
                    headers: { 'ngrok-skip-browser-warning': 'true' }
                }, `playlist:${listId}`, 2 * 60 * 1000);
                videoIds = Array.isArray(data.videoIds) ? data.videoIds : (Array.isArray(data.items) ? data.items : []);
            } catch (e) {
                console.warn('Playlist expansion failed:', e);
            }
        }

        // If playlist expansion failed or returned nothing, fall back to the old behavior
        if (!videoIds || videoIds.length === 0) {
            // keep previous fallback (server may accept playlist URL)
            return await processSingleVideoUrl(playlistUrl);
        }

        // 2) Query server for already-downloaded items so we can skip cached ones
        let downloadedMap = new Map(); // videoId -> download info { url, ... }
        try {
            downloadedMap = await fetchDownloadsMap();
        } catch (e) {
            console.warn('Failed to fetch existing downloads list:', e);
        }

        // Prepare list to request from batch endpoint (skip already downloaded)
        const toDownload = videoIds.filter(id => !downloadedMap.has(id));
        // If nothing to download, just add cached items to the queue
        if (toDownload.length === 0) {
            // Add cached downloads to queue in playlist order
            for (const vid of videoIds) {
                let info = downloadedMap.get(vid);
                if (!info) {
                    info = await getDownloadMeta(vid).catch(() => null);
                }
                const audioUrl = (info && info.url) ? info.url.replace(/^http:\/\//i, 'https://') : `${API_BASE_URL}/downloads/${vid}.mp3`;
                const thumbnailUrl = `${API_BASE_URL}/downloads/${vid}.png`;
                const title = info && info.title ? info.title : vid;
                const durationSeconds = info && info.durationSeconds ? Number(info.durationSeconds) : 0;
                const formattedDuration = (info && info.formattedDuration) ? info.formattedDuration : '0:00';
                addSongToQueue(vid, title, audioUrl, thumbnailUrl, durationSeconds, formattedDuration);
            }
            return;
        }

        // 3) Call batch download endpoint
        try {
            // show progress
            addBtnText.textContent = `Downloading playlist (${toDownload.length})...`;
            setLoading(true);

            const batchData = await limitedPostJson(`${API_BASE_URL}/api/download-batch`, { videoIds: toDownload });
            const finished = Number(batchData.finished || 0);
            const failed = Array.isArray(batchData.failed) ? batchData.failed : [];
            const outputFiles = Array.isArray(batchData.outputFiles) ? batchData.outputFiles : [];

            // Build a mapping videoId -> audioUrl for returned outputFiles
            const audioMap = new Map();
            if (outputFiles.length > 0) {
                // If outputFiles are strings and correspond to toDownload order
                if (typeof outputFiles[0] === 'string') {
                    for (let i = 0; i < outputFiles.length && i < toDownload.length; i++) {
                        if (toDownload[i]) audioMap.set(toDownload[i], String(outputFiles[i]).replace(/^http:\/\//i, 'https://'));
                    }
                } else {
                    // If objects { videoId, url } or similar
                    for (const entry of outputFiles) {
                        if (!entry) continue;
                        if (entry.videoId && entry.url) audioMap.set(entry.videoId, String(entry.url).replace(/^http:\/\//i, 'https://'));
                        else if (entry.id && entry.path) audioMap.set(entry.id, String(entry.path).replace(/^http:\/\//i, 'https://'));
                    }
                }
            }

            let latestDownloadsMap = downloadedMap;
            try {
                latestDownloadsMap = await fetchDownloadsMap(true);
            } catch (e) {
                console.warn('Failed to refresh downloads metadata after batch:', e);
            }

            // 4) Add successful downloads to the queue (in original playlist order)
            for (const vid of videoIds) {
                // If vid failed, skip (we'll report later)
                if (failed.includes(vid)) continue;

                // Determine audioUrl:
                let audioUrl = null;
                if (audioMap.has(vid)) audioUrl = audioMap.get(vid);
                else if (downloadedMap.has(vid)) {
                    const info = downloadedMap.get(vid);
                    audioUrl = info.url ? info.url.replace(/^http:\/\//i, 'https://') : `${API_BASE_URL}/downloads/${vid}.mp3`;
                } else {
                    // Best-guess default path if server stores by convention
                    audioUrl = `${API_BASE_URL}/downloads/${vid}.mp3`;
                }

                const meta = latestDownloadsMap.get(vid) || downloadedMap.get(vid) || null;
                const title = meta && meta.title ? meta.title : vid;
                const durationSeconds = meta && meta.durationSeconds ? Number(meta.durationSeconds) : 0;
                const formattedDuration = meta && meta.formattedDuration ? meta.formattedDuration : '0:00';

                const thumbnailUrl = `${API_BASE_URL}/downloads/${vid}.png`;
                addSongToQueue(vid, title, audioUrl.replace(/^http:\/\//i, 'https://'), thumbnailUrl, durationSeconds, formattedDuration);
            }

            // 5) Report failures if any
            if (failed.length > 0) {
                errorMessage.textContent = `Some tracks failed to download: ${failed.join(', ')}`;
                console.warn('Batch download failures:', failed);
            } else {
                errorMessage.textContent = '';
            }
        } catch (err) {
            console.error('Batch download error:', err);
            errorMessage.textContent = `Batch download error: ${err.message || err}`;
            // As a last resort, try to convert playlist URL as single item
            try {
                await processSingleVideoUrl(playlistUrl);
            } catch (e) { /* ignore */ }
        } finally {
            addBtnText.textContent = 'Add';
            setLoading(false);
            renderQueue();
        }
    }

    // Convert one video/playlist URL via server and add result to queue
    async function processSingleVideoUrl(videoUrl) {
        try {
            const convertData = await limitedPostJson(`${API_BASE_URL}/api/convert`, { url: videoUrl });

            // attempt to obtain video id and title/duration like original flow
            const videoId = extractVideoIdFromUrl(convertData.audio) || (() => {
                // try parse from posted URL if provided as youtube id
                try {
                    const u = new URL(videoUrl);
                    return u.searchParams.get('v') || null;
                } catch (e) { return null; }
            })();

            const thumbnailUrl = videoId ? `${API_BASE_URL}/downloads/${videoId}.png` : null;

            // fetch duration/title from server if available
            let durationData = { durationSeconds: 0, formattedDuration: "0:00" };
            if (videoId) {
                try {
                    const d = await limitedFetchJson(`${API_BASE_URL}/api/duration/${videoId}`, { headers: { 'ngrok-skip-browser-warning': 'true' } }, `duration:${videoId}`, 5 * 60 * 1000).catch(() => null);
                    if (d) durationData = d;
                } catch (e) { /* ignore */ }
            }

            let title = convertData && convertData.title ? convertData.title : (videoId || videoUrl);
            if (videoId) {
                try {
                    const meta = await getDownloadMeta(videoId, { force: true });
                    if (meta) {
                        if (meta.title) title = meta.title || title;
                        if (meta.formattedDuration || meta.durationSeconds) {
                            durationData = {
                                durationSeconds: Number(meta.durationSeconds || durationData.durationSeconds || 0),
                                formattedDuration: meta.formattedDuration || durationData.formattedDuration || '0:00'
                            };
                        }
                    }
                } catch (e) { /* ignore */ }
            }

            const audioUrl = (convertData.audio || '').replace("http://", "https://");

            addSongToQueue(
                videoId || videoUrl,
                title,
                audioUrl,
                thumbnailUrl || '',
                durationData.durationSeconds || 0,
                durationData.formattedDuration || '0:00'
            );
        } catch (err) {
            console.error('Error processing single video:', err);
            // continue for other items but surface a short message
            errorMessage.textContent = `Some items failed: ${err.message}`;
        }
    }

    function addSongToQueue(videoId, title, audioUrl, thumbnailUrl, duration = 0, formattedDuration = '0:00') {
        const newSong = {
            videoId,
            title: title || videoId,
            audioUrl,
            thumbnailUrl,
            localThumbnailUrl: null,
            duration: Number(duration) || 0,
            formattedDuration: String(formattedDuration || '0:00').trim() || '0:00'
        };
        queue.push(newSong);
        renderQueue();

        if (queue.length === 1 && currentSongIndex === -1) {
            loadSong(0);
        }
    }

    async function renderQueue() {
        playlistQueue.innerHTML = '';
        if (queue.length === 0) {
            playlistQueue.appendChild(emptyQueueMessage);
            return;
        }

        for (const [index, song] of queue.entries()) {
            const item = document.createElement('div');
            item.className = 'queue-item';
            item.id = `queue-item-${index}`;
            if (index === currentSongIndex) {
                item.classList.add('playing');
            }
            
            // Use cached local thumbnail or fall back to server URL
            const displayThumbUrl = song.localThumbnailUrl || song.thumbnailUrl || '';
            const durationDisplay = song.formattedDuration || '0:00';

            item.innerHTML = `
                <div class="queue-item-details">
                    <span class="queue-item-title">${escapeHtml(song.title)}</span>
                    <span class="queue-item-duration">${durationDisplay}</span>
                </div>
                <img src="${displayThumbUrl}" alt="${escapeHtml(song.title)}" class="queue-item-thumb-right">
            `;
            
            item.addEventListener('click', () => {
                playSongFromQueue(index);
            });
            playlistQueue.appendChild(item);

            // Fetch cached blob and apply as CSS custom property for ::before
            (async () => {
                try {
                    const vid = song.videoId;
                    const key = `thumb:${vid}`;
                    const blobUrl = await fetchAndCreateBlobUrl(song.localThumbnailUrl || song.thumbnailUrl || `${API_BASE_URL}/downloads/${vid}.png`, key);
                    if (!blobUrl) return;
                    song.localThumbnailUrl = blobUrl;
                    const img = item.querySelector('img');
                    if (img) img.src = blobUrl;
                    // Apply cached blob as CSS custom property for ::before pseudo-element
                    item.style.setProperty('--bg-thumb', `url(${blobUrl})`);
                } catch (e) {
                    console.warn('Failed to load blob for queue item:', e);
                }
            })();
        }
    }

    function applySongTitleTarget(title) {
        const safeTitle = title || '♪';
        titleActive = true;
        titleAwaitingBeat = true;
        hasSeenFirstBass = false;
        morphCycle = -1; // negative state indicates we are locked on the title
        targetTitle = createTextTarget(safeTitle);
        setCurrentTarget(targetTitle);

        const currentTime = clock ? clock.getElapsedTime() : 0;
        titleHoldUntil = currentTime + TITLE_HOLD_SECONDS;

        if (particles) {
            particles.position.set(0, 0, 0);
            particles.rotation.set(0, 0, 0);
        }
        if (glowParticles) {
            glowParticles.position.set(0, 0, 0);
            glowParticles.rotation.set(0, 0, 0);
        }
        if (outlineParticles) {
            outlineParticles.position.set(0, 0, 0);
            outlineParticles.rotation.set(0, 0, 0);
        }
        if (camera && typeof camera.lookAt === 'function') {
            camera.lookAt(0, 0, 0);
        }
    }

    async function loadSong(index) {
        if (index < 0 || index >= queue.length) return;
        if (currentObjectUrl) {
            URL.revokeObjectURL(currentObjectUrl);
            currentObjectUrl = null;
        }

        currentSongIndex = index;
        const song = queue[index];
        // Prefer a previously-fetched blob URL, otherwise use the server URL directly.
        nowPlayingThumb.src = song.localThumbnailUrl || song.thumbnailUrl || '';

        nowPlayingTitle.textContent = song.title;
        timeDuration.textContent = song.formattedDuration || '0:00';
        playbackSlider.value = 0;
        
        try {
            const audioBlobUrl = await fetchAndCreateBlobUrl(song.audioUrl);
            if (!audioBlobUrl) throw new Error('Failed to fetch audio blob');
            
            currentObjectUrl = audioBlobUrl;
            audio.src = currentObjectUrl;

            // Only trigger the title morph once the new audio source is ready.
            applySongTitleTarget(song.title);

            renderQueue();
        } catch (error) {
            console.error("Error loading audio blob:", error);
            errorMessage.textContent = "Error loading audio file.";
            renderQueue();
        }
    }

    async function playSongFromQueue(index) {
        await loadSong(index);
        playAudio();
    }

    /**
     * --- ▼▼▼ MODIFIED playAudio FUNCTION ▼▼▼ ---
     * This now creates the AudioContext on the first click,
     * satisfying browser security policies.
     */
    function playAudio() {
        // 1. Create the AudioContext on the very first play click
        if (!audioContext) {
            initAudioContext();
        }

        // 2. Resume it if it was suspended (which it is on page load)
        if (audioContext.state === 'suspended') {
            audioContext.resume();
        }

        if (currentSongIndex === -1) return;

        audio.play().then(() => {
            isPlaying = true;
            playPauseIcon.classList.remove('fa-play');
            playPauseIcon.classList.add('fa-pause');
        }).catch(err => {
            console.error("Playback error:", err);
            errorMessage.textContent = "Error playing audio.";
        });
    }

    function pauseAudio() {
        audio.pause();
        isPlaying = false;
        playPauseIcon.classList.remove('fa-pause');
        playPauseIcon.classList.add('fa-play');
    }

    function stopCurrentAudioPlayback() {
        if (!audio) return;
        pauseAudio();
        audio.currentTime = 0;
    }

    function togglePlayPause() {
        if (isPlaying) {
            pauseAudio();
        } else {
            if (currentSongIndex === -1 && queue.length > 0) {
                playSongFromQueue(0);
            } else {
                playAudio();
            }
        }
    }

    async function playNextSong() {
        let nextIndex = currentSongIndex + 1;
        if (nextIndex >= queue.length) nextIndex = 0;
        if (queue.length > 0) await playSongFromQueue(nextIndex);
    }

    async function playPrevSong() {
        let prevIndex = currentSongIndex - 1;
        if (prevIndex < 0) prevIndex = queue.length - 1;
        if (queue.length > 0) await playSongFromQueue(prevIndex);
    }

    // --- PLAYER UI UPDATERS ---
    function updateTimeAndSlider() {
        playbackSlider.value = audio.currentTime;
        timeCurrent.textContent = formatTime(audio.currentTime);
    }

    function updateDuration() {
        playbackSlider.max = audio.duration;
        timeDuration.textContent = formatTime(audio.duration);
    }

    // --- HELPERS ---
    function setLoading(isLoading) {
        if (isLoading) {
            addSongBtn.disabled = true;
            addBtnText.classList.add('hidden');
            loader.classList.remove('hidden');
        } else {
            addSongBtn.disabled = false;
            addBtnText.classList.remove('hidden');
            loader.classList.add('hidden');
        }
    }

    function extractVideoIdFromUrl(url) {
        try {
            const filename = url.split('/').pop();
            return filename.split('.mp3')[0];
        } catch (e) {
            console.error('Could not extract videoId from URL:', url);
            return null;
        }
    }

    function formatTime(seconds) {
        const mins = Math.floor(seconds / 60);
        const secs = Math.floor(seconds % 60);
        return `${mins}:${secs.toString().padStart(2, '0')}`;
    }

    // --- ▼▼▼ PARTICLE MORPH VISUALIZER (V-BEATDETECT) ▼▼▼ ---

    /**
     * --- ▼▼▼ NEW FUNCTION ▼▼▼ ---
     * Creates the AudioContext and connects the <audio> element.
     * This is called by playAudio() on the first user click.
     */
    function initAudioContext() {
        audioContext = new (window.AudioContext || window.webkitAudioContext)();
        stopCurrentAudioPlayback();
        analyser = audioContext.createAnalyser();
        
        // Connect the <audio> element (which now has a src)
        source = audioContext.createMediaElementSource(audio); 
        source.connect(analyser);
        analyser.connect(audioContext.destination); // Connect to speakers

        analyser.fftSize = 128;
        bufferLength = analyser.frequencyBinCount; // This is the correct property
        dataArray = new Uint8Array(bufferLength);
    }

    /**
     * Creates a Float32Array of random 3D positions for the blobs.
     * These are updated in real-time by the music.
     */
    function updateBlobTarget(bass, treble) {
        if (!targetBlobs) {
            targetBlobs = new Float32Array(particleCount * 3);
        }
        
        const time = clock.getElapsedTime();
        const bassSpeed = time * (0.1 + bass * 0.2);
        const trebleSpeed = time * (0.3 + treble * 0.3);
        const bassSize = 100 + bass * 100;
        const trebleSize = 50 + treble * 50;
        for (let i = 0; i < particleCount * 3; i += 3) {
            // Simple trigonometric functions to create 8 "blob" attractors
            // 4 for bass, 4 for treble
            let x, y, z;
            if (i % 8 === 0) {
                x = Math.sin(bassSpeed * 0.2 + i) * Math.cos(bassSpeed * 0.4 + i) * bassSize;
                y = Math.cos(bassSpeed * 0.3 + i) * Math.sin(bassSpeed * 0.2 + i) * bassSize;
                z = Math.sin(bassSpeed * 0.5 + i) * Math.cos(bassSpeed * 0.3 + i) * bassSize;
            } else if (i % 8 === 1) {
                x = Math.sin(trebleSpeed * 0.8 + i) * Math.cos(trebleSpeed * 0.6 + i) * trebleSize;
                y = Math.cos(trebleSpeed * 0.6 + i) * Math.sin(trebleSpeed * 0.4 + i) * trebleSize;
                z = Math.sin(trebleSpeed * 0.7 + i) * Math.cos(trebleSpeed * 0.5 + i) * trebleSize;
            } else if (i % 8 === 2) {
                x = Math.cos(bassSpeed * 0.3 + i) * Math.cos(bassSpeed * 0.5 + i) * bassSize * 0.8;
                y = Math.sin(bassSpeed * 0.2 + i) * Math.sin(bassSpeed * 0.3 + i) * bassSize * 0.8;
                z = Math.cos(bassSpeed * 0.4 + i) * Math.sin(bassSpeed * 0.2 + i) * bassSize * 0.8;
            } else if (i % 8 === 3) {
                x = Math.cos(trebleSpeed * 0.7 + i) * Math.cos(trebleSpeed * 0.5 + i) * trebleSize * 1.2;
                y = Math.sin(trebleSpeed * 0.6 + i) * Math.sin(trebleSpeed * 0.8 + i) * trebleSize * 1.2;
                z = Math.cos(trebleSpeed * 0.9 + i) * Math.sin(trebleSpeed * 0.6 + i) * trebleSize * 1.2;
            } else if (i % 8 === 4) {
                x = Math.sin(bassSpeed * 0.2 + 2 + i) * Math.cos(bassSpeed * 0.4 + 2 + i) * bassSize;
                y = Math.cos(bassSpeed * 0.3 + 2 + i) * Math.sin(bassSpeed * 0.2 + 2 + i) * bassSize;
                z = Math.sin(bassSpeed * 0.5 + 2 + i) * Math.cos(bassSpeed * 0.3 + 2 + i) * bassSize;
            } else if (i % 8 === 5) {
                x = Math.sin(trebleSpeed * 0.8 + 3 + i) * Math.cos(trebleSpeed * 0.6 + 3 + i) * trebleSize;
                y = Math.cos(trebleSpeed * 0.6 + 3 + i) * Math.sin(trebleSpeed * 0.4 + 3 + i) * trebleSize;
                z = Math.sin(trebleSpeed * 0.7 + 3 + i) * Math.cos(trebleSpeed * 0.5 + 3 + i) * trebleSize;
            } else if (i % 8 === 6) {
                x = Math.cos(bassSpeed * 0.3 + 4 + i) * Math.cos(bassSpeed * 0.5 + 4 + i) * bassSize * 0.8;
                y = Math.sin(bassSpeed * 0.2 + 4 + i) * Math.sin(bassSpeed * 0.3 + 4 + i) * bassSize * 0.8;
                z = Math.cos(bassSpeed * 0.4 + 4 + i) * Math.sin(bassSpeed * 0.2 + 4 + i) * bassSize * 0.8;
            } else {
                x = Math.cos(trebleSpeed * 0.7 + 5 + i) * Math.cos(trebleSpeed * 0.5 + 5 + i) * trebleSize * 1.2;
                y = Math.sin(trebleSpeed * 0.6 + 5 + i) * Math.sin(trebleSpeed * 0.8 + 5 + i) * trebleSize * 1.2;
                z = Math.cos(trebleSpeed * 0.9 + 5 + i) * Math.sin(trebleSpeed * 0.6 + 5 + i) * trebleSize * 1.2;
            }
            
            targetBlobs[i] = x;
            targetBlobs[i+1] = y;
            targetBlobs[i+2] = z;
        }
    }

    function createBoxTarget() {
        targetBox = new Float32Array(particleCount * 3);
        const size = 150;
        for (let i = 0; i < particleCount * 3; i += 3) {
            // Pick a random face
            const face = Math.floor(Math.random() * 6);
            const x = (Math.random() - 0.5) * size * 2;
            const y = (Math.random() - 0.5) * size * 2;
            const z = size; // z = constant

            if (face === 0) { targetBox[i] = x; targetBox[i+1] = y; targetBox[i+2] = z; }       // +z
            else if (face === 1) { targetBox[i] = x; targetBox[i+1] = y; targetBox[i+2] = -z; } // -z
            else if (face === 2) { targetBox[i] = z; targetBox[i+1] = x; targetBox[i+2] = y; }  // +x
            else if (face === 3) { targetBox[i] = -z; targetBox[i+1] = x; targetBox[i+2] = y; } // -x
            else if (face === 4) { targetBox[i] = x; targetBox[i+1] = z; targetBox[i+2] = y; }  // +y
            else { targetBox[i] = x; targetBox[i+1] = -z; targetBox[i+2] = y; }                 // -y
        }
    }

    function createSphereTarget() {
        targetSphere = new Float32Array(particleCount * 3);
        const radius = 120;
        for (let i = 0; i < particleCount * 3; i += 3) {
            const u = Math.random() * 2 * Math.PI;
            const v = Math.acos(2 * Math.random() - 1);
            targetSphere[i] = radius * Math.sin(v) * Math.cos(u);
            targetSphere[i+1] = radius * Math.sin(v) * Math.sin(u);
            targetSphere[i+2] = radius * Math.cos(v);
        }
    }

    function createTorusTarget() {
        targetTorus = new Float32Array(particleCount * 3);
        const R = 100; // Major radius (center of tube to center of torus)
        const r = 40;  // Minor radius (radius of the tube)
        for (let i = 0; i < particleCount * 3; i += 3) {
            const u = Math.random() * 2 * Math.PI;
            const v = Math.random() * 2 * Math.PI;
            targetTorus[i] = (R + r * Math.cos(v)) * Math.cos(u);
            targetTorus[i+1] = (R + r * Math.cos(v)) * Math.sin(u);
            targetTorus[i+2] = r * Math.sin(v);
        }
    }
    function createPyramidTarget() {
    targetPyramid = new Float32Array(particleCount * 3);
    const size = 150;

    for (let i = 0; i < particleCount * 3; i += 3) {
        const t = Math.random();
        const x = (Math.random() - 0.5) * size * 2 * (1 - t);
        const z = (Math.random() - 0.5) * size * 2 * (1 - t);
        const y = size * (t - 0.5);

        targetPyramid[i] = x;
        targetPyramid[i+1] = y;
        targetPyramid[i+2] = z;
    }
    }

    function createStarTarget() {
    targetStar = new Float32Array(particleCount * 3);
    const R = 150;
    const r = 40;

    for (let i = 0; i < particleCount * 3; i += 3) {
        const a = Math.random() * Math.PI * 2;
        const useBig = Math.random() > 0.5;

        const radius = useBig ? R : r;

        targetStar[i] = radius * Math.cos(a);
        targetStar[i+1] = radius * Math.sin(a);
        targetStar[i+2] = (Math.random() - 0.5) * 80;
    }
}

function createSpiralTarget() {
    targetSpiral = new Float32Array(particleCount * 3);

    for (let i = 0; i < particleCount * 3; i += 3) {
        const t = Math.random() * 8 * Math.PI;
        const r = 20 + t * 4;

        targetSpiral[i] = r * Math.cos(t);
        targetSpiral[i+1] = (t - 10) * 15;
        targetSpiral[i+2] = r * Math.sin(t);
    }
}

function createHelixTarget() {
    targetHelix = new Float32Array(particleCount * 3);

    for (let i = 0; i < particleCount * 3; i += 3) {
        const t = Math.random() * Math.PI * 10;

        targetHelix[i] = 80 * Math.cos(t);
        targetHelix[i+1] = (t - 15) * 10;
        targetHelix[i+2] = 80 * Math.sin(t);
    }
}

// --- NEW: advanced shapes ---
function createTorusKnotTarget() {
    targetTorusKnot = new Float32Array(particleCount * 3);
    const scale = 70;
    for (let i = 0; i < particleCount * 3; i += 3) {
        const t = Math.random() * Math.PI * 2;
        const p = 2 + Math.floor(Math.random() * 4);
        // classic torus knot param
        const r = 2 + 0.5 * Math.cos(p * t);
        targetTorusKnot[i]   = scale * Math.cos(t) * r;
        targetTorusKnot[i+1] = scale * Math.sin(t) * r;
        targetTorusKnot[i+2] = scale * Math.sin(p * t) * 0.5;
    }
}

function createMobiusTarget() {
    targetMobius = new Float32Array(particleCount * 3);
    const scale = 70;
    for (let i = 0; i < particleCount * 3; i += 3) {
        const u = Math.random() * Math.PI * 2;
        const v = (Math.random() - 0.5) * 2; // -1..1 across strip
        const x = (1 + 0.5 * v * Math.cos(u / 2)) * Math.cos(u);
        const y = (1 + 0.5 * v * Math.cos(u / 2)) * Math.sin(u);
        const z = 0.5 * v * Math.sin(u / 2);
        targetMobius[i] = x * scale;
        targetMobius[i+1] = y * scale;
        targetMobius[i+2] = z * scale;
    }
}

function createLissajousTarget() {
    targetLissajous = new Float32Array(particleCount * 3);
    const A = 100, B = 100;
    const a = 3 + Math.floor(Math.random() * 4), b = 2 + Math.floor(Math.random() * 4), delta = Math.random() * Math.PI;
    for (let i = 0; i < particleCount * 3; i += 3) {
        const t = Math.random() * Math.PI * 2;
        targetLissajous[i]   = A * Math.sin(a * t + delta) * Math.cos(t * 0.5);
        targetLissajous[i+1] = B * Math.sin(b * t) * Math.sin(t * 0.5);
        targetLissajous[i+2] = 40 * Math.cos(a * t - b * t);
    }
}

function createHeartTarget() {
    targetHeart = new Float32Array(particleCount * 3);
    const scale = 30;
    for (let i = 0; i < particleCount * 3; i += 3) {
        const t = Math.random() * Math.PI * 2;
        const r = 2 - 2 * Math.sin(t) + Math.sin(t) * Math.sqrt(Math.abs(Math.cos(t))) / (Math.sin(t) + 1.4);
        const x = r * Math.cos(t);
        const y = r * Math.sin(t);
        const z = (Math.random() - 0.5) * 20;
        targetHeart[i] = x * scale;
        targetHeart[i+1] = y * scale;
        targetHeart[i+2] = z;
    }
}

// Create the new advanced shapes
createTorusKnotTarget();
createMobiusTarget();
createLissajousTarget();
createHeartTarget();
createPyramidTarget();
createStarTarget();
createSpiralTarget();
createHelixTarget();

// Add them to the shapeTargets list
// Build list of valid shape targets (filter out any not yet created)
const shapeTargets = [
  targetBlobs,
  targetBox,
  targetSphere,
  targetTorus,
  targetPyramid,
  targetStar,
  targetSpiral,
  targetHelix,
  targetTorusKnot,
  targetMobius,
  targetLissajous,
  targetHeart
].filter(t => t && t.length === particleCount * 3);

const totalShapes = shapeTargets.length;
// Now that all shape targets are created, start the visualizer
initVisualizer();

    /**
     * --- ▼▼▼ MODIFIED initVisualizer FUNCTION ▼▼▼ ---
     * This ONLY sets up Three.js. The audio setup is
     * moved to initAudioContext() to fix the browser policy.
     */
    function initVisualizer() {
        // 1. Set up Web Audio API
        // --- ALL AUDIO CODE REMOVED FROM HERE ---

        // 2. Set up Three.js scene
        clock = new THREE.Clock();
        const container = document.getElementById('visualizer-container');
        const width = container.clientWidth;
        const height = container.clientHeight;

        scene = new THREE.Scene();
        camera = new THREE.PerspectiveCamera(75, width / height, 0.1, 5000);
        camera.position.z = 400; // Pull camera back
        
        renderer = new THREE.WebGLRenderer({ antialias: true });
        renderer.setSize(width, height);
        renderer.setClearColor(0x000000);
        container.appendChild(renderer.domElement);

        // 3. Create the targets
        updateBlobTarget(0, 0); // Initialize blob target
        createBoxTarget();
        createSphereTarget();
        createTorusTarget();
        
        setCurrentTarget(targetBlobs, { allowSmooth: false }); // Start as blobs

        // 4. Create the Particle System (THREE.Points)
        const geometry = new THREE.BufferGeometry();
        const positions = new Float32Array(particleCount * 3);
        const colors = new Float32Array(particleCount * 3);
        const sizes = new Float32Array(particleCount);
        
        // Create two base colors (Spotify Green and a cool Blue)
        const color1 = new THREE.Color(0x1DB954);
        const color2 = new THREE.Color(0x00A0FF);

        for (let i = 0, i3 = 0; i < particleCount; i++, i3 += 3) {
            // Start all particles at the center
            positions[i3 + 0] = 0;
            positions[i3 + 1] = 0;
            positions[i3 + 2] = 0;

            // Assign a random color (either green or blue)
            const c = Math.random() > 0.5 ? color1 : color2;
            colors[i3 + 0] = c.r;
            colors[i3 + 1] = c.g;
            colors[i3 + 2] = c.b;
            
            sizes[i] = Math.random() * 1.5 + 0.5; // Random size
        }

        geometry.setAttribute('position', new THREE.BufferAttribute(positions, 3));
        geometry.setAttribute('color', new THREE.BufferAttribute(colors, 3));
        geometry.setAttribute('size', new THREE.BufferAttribute(sizes, 1));
        
        // Create a custom shader material for the points
        const vertexShader = `
            attribute float size;
            varying vec3 vColor;
            void main() {
                vColor = color; // 'color' is provided by Three.js
                vec4 mvPosition = modelViewMatrix * vec4(position, 1.0);
                gl_PointSize = size * (300.0 / -mvPosition.z); // Make particles smaller in distance
                gl_Position = projectionMatrix * mvPosition;
            }
        `;

        const fragmentShader = `
            uniform float uBass;
            varying vec3 vColor;
            void main() {
                float dist = length(gl_PointCoord - vec2(0.5));
                float glowSize = 0.5 + uBass * 0.4;
                float alpha = smoothstep(glowSize, 0.0, dist);
                float core = smoothstep(0.15, 0.0, dist);
                vec3 color = vColor * (core * 1.2 + alpha * 0.6);
                gl_FragColor = vec4(color, alpha);
            }
        `;

        particleMaterial = new THREE.ShaderMaterial({
            uniforms: {
                uBass: { value: 0.0 }
            },
            vertexShader,
            fragmentShader,
            vertexColors: true,
            transparent: true,
            blending: THREE.AdditiveBlending,
            depthWrite: true // <-- optional but recommended for bright glow
        });

        particles = new THREE.Points(geometry, particleMaterial);
        scene.add(particles);

        // --- Glow layer: larger, softer points for halo ---
        const glowVertex = `
            attribute float size;
            varying vec3 vColor;
            uniform float uBass;
            void main() {
                vColor = color;
                vec4 mvPosition = modelViewMatrix * vec4(position, 1.0);
                float sizeMultiplier = 1.0 + uBass * 2.0;
                gl_PointSize = size * (700.0 / -mvPosition.z) * sizeMultiplier;
                gl_Position = projectionMatrix * mvPosition;
            }
        `;
        
        glowMaterial = new THREE.ShaderMaterial({
            uniforms: { uBass: { value: 0.0 } },
            vertexShader: glowVertex,
            fragmentShader, // reuse same soft fragment shader
            vertexColors: true,
            transparent: true,
            blending: THREE.AdditiveBlending,
            depthWrite: false,
            depthTest: false
        });
        glowParticles = new THREE.Points(geometry.clone(), glowMaterial);
        glowParticles.renderOrder = 0;
        scene.add(glowParticles);

        // --- Outline layer: subtle rim at shape edges ---
        const outlineVertex = `
            attribute float size;
            varying vec3 vColor;
            uniform float uBass;
            uniform float uOutlineScale;
            void main() {
                vColor = color;
                vec3 scaledPos = position * (1.0 + uOutlineScale);
                vec4 mvPosition = modelViewMatrix * vec4(scaledPos, 1.0);
                float sizeMultiplier = 1.0 + uBass * 1.2;
                gl_PointSize = size * (900.0 / -mvPosition.z) * sizeMultiplier;
                gl_Position = projectionMatrix * mvPosition;
            }
        `;
        const outlineFragment = `
            precision highp float;
            varying vec3 vColor;
            uniform float uBass;
            uniform vec3 uOutlineColor;
            void main() {
                float dist = length(gl_PointCoord - vec2(0.5));
                float rim = smoothstep(0.65, 0.5, dist) - smoothstep(0.95, 0.9, dist);
                float core = smoothstep(0.25, 0.0, dist);
                float alpha = rim * 0.8 + core * 0.1;
                float glow = 0.15 + uBass * 0.6;
                vec3 col = mix(vColor, uOutlineColor, 0.6) * glow;
                gl_FragColor = vec4(col, alpha * 0.9);
            }
        `;
        outlineMaterial = new THREE.ShaderMaterial({
            uniforms: {
                uBass: { value: 0.0 },
                uOutlineScale: { value: 0.02 },
                uOutlineColor: { value: new THREE.Vector3(1.0, 0.95, 0.8) } // warm rim base color
            },
            vertexShader: outlineVertex,
            fragmentShader: outlineFragment,
            vertexColors: true,
            transparent: true,
            blending: THREE.AdditiveBlending,
            depthWrite: false,
            depthTest: true
        });
        outlineParticles = new THREE.Points(geometry.clone(), outlineMaterial);
        outlineParticles.renderOrder = 2;
        scene.add(outlineParticles);
        
        // --- Background radial glow plane ---
        bgUniforms = {
            uBass: { value: 0.0 },
            uTime: { value: 0.0 },
            uColor: { value: new THREE.Vector3(0.1, 0.6, 0.9) }
        };
        const bgVertex = `
            varying vec2 vUv;
            void main(){ vUv = uv; gl_Position = projectionMatrix * modelViewMatrix * vec4(position,1.0); }
        `;
        const bgFragment = `
            precision highp float;
            varying vec2 vUv;
            uniform float uBass;
            uniform float uTime;
            uniform vec3 uColor;
            void main(){
                vec2 uv = vUv;
                float d = distance(uv, vec2(0.5));
                // softer falloff and smaller pulse so background is less flashy
                float glow = smoothstep(0.98, 0.0, d);
                float pulse = pow(glow, 1.6) * (0.05 + uBass * 0.8); // reduced pulse
                float band = 0.003 * sin(uTime * 2.5 - d * 6.0);     // much smaller banding
                float intensity = clamp(pulse + band, 0.0, 0.8);    // lower max intensity
                vec3 col = uColor * (0.35 + uBass * 0.9);
                gl_FragColor = vec4(col * intensity, intensity * 0.35); // lower alpha
            }
        `;
        const bgGeo = new THREE.PlaneGeometry(4000, 4000);
        const bgMat = new THREE.ShaderMaterial({ uniforms: bgUniforms, vertexShader: bgVertex, fragmentShader: bgFragment, transparent: true, depthWrite: false, depthTest: false, blending: THREE.AdditiveBlending });
        bgMesh = new THREE.Mesh(bgGeo, bgMat);
        bgMesh.position.z = -900;
        scene.add(bgMesh);

        // --- Optional: post-processing bloom if examples are loaded ---
        if (typeof THREE.EffectComposer !== 'undefined' && typeof THREE.UnrealBloomPass !== 'undefined') {
            try {
                composer = new THREE.EffectComposer(renderer);
                const renderPass = new THREE.RenderPass(scene, camera);
                const bloomPass = new THREE.UnrealBloomPass(new THREE.Vector2(width, height), 0.9, 0.6, 0.85);
                bloomPass.threshold = 0.2;
                bloomPass.strength = 0.9;
                bloomPass.radius = 0.4;
                composer.addPass(renderPass);
                composer.addPass(bloomPass);
            } catch (e) {
                console.warn('Postprocessing not available:', e);
                composer = null;
            }
        }
        // Handle window resizing
        window.addEventListener('resize', () => {
            const w = container.clientWidth;
            const h = container.clientHeight;
            renderer.setSize(w, h);
            camera.aspect = w / h;
            camera.updateProjectionMatrix();
        });

        // 5. Start the animation loop
        animateVisualizer();
    }

    /**
     * --- ▼▼▼ MODIFIED animateVisualizer FUNCTION ▼▼▼ ---
     * This now includes:
        * 1. Title-phase easing to brighten and enlarge glyphs.
        * 2. Safe defaults when the AudioContext has not started yet.
        * 3. Your existing beat-detection logic.
     */
    function animateVisualizer() {
        requestAnimationFrame(animateVisualizer);

        const time = clock.getElapsedTime();
        const holdingTitle = titleHoldUntil && time < titleHoldUntil;
        if (!holdingTitle && titleHoldUntil && time >= titleHoldUntil) {
            titleHoldUntil = 0;
        }

        const showingTitle = (holdingTitle || titleAwaitingBeat) && targetTitle;

        if (showingTitle) {
            if (currentTarget !== targetTitle) setCurrentTarget(targetTitle);
            morphCycle = -1;
        } else if (!holdingTitle && !titleAwaitingBeat && titleActive && morphCycle === -1) {
            titleActive = false;
            if (!targetBlobs) updateBlobTarget(0, 0);
            if (targetBlobs) setCurrentTarget(targetBlobs, { allowSmooth: false });
            morphCycle = 0;
            lastMorphTime = time;
        }

        const titlePhase = Boolean(holdingTitle || titleAwaitingBeat || titleActive || currentTarget === targetTitle);

        // --- GET AUDIO DATA (if available) ---
        let bass = 0;
        let treble = 0;
        let bassDrop = false;
        let hugeBassDrop = false;

        if (analyser && dataArray && bufferLength) {
            analyser.getByteFrequencyData(dataArray);

            let bassSum = 0;
            let trebleSum = 0;
            const half = bufferLength / 2;

            for (let i = 0; i < bufferLength; i++) {
                if (i < half) bassSum += dataArray[i];
                else trebleSum += dataArray[i];
            }

            bass = bassSum / half / 255;
            treble = trebleSum / half / 255;

            bassDrop = bass > 0.45;      // lowered threshold — more likely to trigger
            hugeBassDrop = bass > 0.65;  // lowered large-bass threshold
        }

        // If we're waiting to leave the title, latch onto the very first bass drop and jump directly into a shape
        if (!holdingTitle && titleAwaitingBeat && bassDrop) {
            titleAwaitingBeat = false;
            titleActive = false;
            hasSeenFirstBass = true;
            const firstShape = Math.floor(Math.random() * 3) + 1;
            morphCycle = firstShape;
            if (firstShape === 1 && targetBox) {
                setCurrentTarget(targetBox);
            } else if (firstShape === 2 && targetSphere) {
                setCurrentTarget(targetSphere);
            } else if (targetTorus) {
                setCurrentTarget(targetTorus);
            } else if (targetBlobs) {
                setCurrentTarget(targetBlobs, { allowSmooth: false });
            }
            lastMorphTime = time;
        }

        // If we haven't seen the first bass drop yet (e.g., no title hold), unlock morphing on first hit
        if (!holdingTitle && !titleAwaitingBeat && !hasSeenFirstBass && bassDrop) {
            hasSeenFirstBass = true;
            // switch into blob mode immediately so morphing can start later
            updateBlobTarget(bass, treble);
            morphCycle = 0;
            setCurrentTarget(targetBlobs, { allowSmooth: false });
            lastMorphTime = time;
        }
        
        // Only enable automatic morphing after first bass drop
        // --- ▼▼▼ NEW BEAT DETECTION LOGIC ▼▼▼ ---
        const currentIntensity = (bass + treble) / 2;
        averageIntensity = (averageIntensity * 0.94) + (currentIntensity * 0.06); // slightly quicker avg
        // More sensitive spike detection: lower multiplier and lower absolute floor
        const intensitySpike = currentIntensity > (averageIntensity * 1.6) && currentIntensity > 0.08;
        const isCalm = currentIntensity < (averageIntensity * 0.8);
        const cooldownOver = time - lastMorphTime > MORPH_COOLDOWN;

        if (!holdingTitle && hasSeenFirstBass) {
            // 1. If it's calm, return to blobs
            if (isCalm && morphCycle !== 0 && cooldownOver) {
                morphCycle = 0; // 0 = blobs
                setCurrentTarget(targetBlobs, { allowSmooth: false });
                lastMorphTime = time;
            } 
            // 2. If there's a beat drop, change to a shape
            else if (intensitySpike && morphCycle === 0 && cooldownOver) {
                morphCycle = Math.floor(Math.random() * 3) + 1; 
                lastMorphTime = time;
                if (morphCycle === 1) setCurrentTarget(targetBox);
                else if (morphCycle === 2) setCurrentTarget(targetSphere);
                else if (morphCycle === 3) setCurrentTarget(targetTorus);
            }
        }
        // --- ▲▲▲ END BEAT DETECTION LOGIC ▲▲▲ ---

        // On strong bass we always prefer to drive the dynamic blob target (avoids visual glitches).
        if (!holdingTitle && bassDrop) {
            updateBlobTarget(bass, treble);
            morphCycle = 0;
            setCurrentTarget(targetBlobs, { allowSmooth: false });
            lastMorphTime = time;
        }
        if (!holdingTitle && hugeBassDrop) {
            updateBlobTarget(Math.min(1, bass * 1.5), Math.min(1, treble * 1.3));
            morphCycle = 0;
            setCurrentTarget(targetBlobs, { allowSmooth: false });
            lastMorphTime = time;
        }
 
        // 3. Update blob positions if they are the target
        if (morphCycle === 0) {
            updateBlobTarget(bass, treble);
        }
        
        // 4. Animate the particles
        const positions = particles.geometry.attributes.position.array;
        const colors = particles.geometry.attributes.color.array;
        
        // SAFETY: ensure currentTarget is valid before reading its elements
        if (!currentTarget || currentTarget.length < particleCount * 3) {
            const fallbackTarget = (targetBlobs && targetBlobs.length === particleCount * 3)
                ? targetBlobs
                : new Float32Array(particleCount * 3);
            setCurrentTarget(fallbackTarget, { allowSmooth: fallbackTarget !== targetBlobs });
        }

        const baseHue = 0.33 + Math.sin(time * 0.02) * 0.1; // Slow color shift
        const tempColor = new THREE.Color();
        let tweenInfo = null;
        if (smoothMorph && smoothMorph.start && smoothMorph.target) {
            const duration = smoothMorph.duration || STATIC_MORPH_DURATION;
            const elapsed = Math.max(0, time - smoothMorph.startTime);
            const progress = duration <= 0 ? 1 : Math.min(1, elapsed / duration);
            const ease = 1 - Math.pow(1 - progress, 3);
            tweenInfo = {
                start: smoothMorph.start,
                target: smoothMorph.target,
                ease,
                finished: progress >= 1
            };
        }

        for (let i = 0, i3 = 0; i < particleCount; i++, i3 += 3) {
            // Get current position
            const px = positions[i3];
            const py = positions[i3+1];
            const pz = positions[i3+2];
            
            // --- ▼▼▼ NAN GUARD (STABILITY) ▼▼▼ ---
            if (isNaN(currentTarget[i3])) continue; // Skip if target isn't ready
            const tx = currentTarget[i3];
            const ty = currentTarget[i3+1];
            const tz = currentTarget[i3+2];
            // --- ▲▲▲ END NAN GUARD ▲▲▲ ---
            
            if (tweenInfo && tweenInfo.start && tweenInfo.target) {
                const ease = tweenInfo.ease;
                positions[i3] = tweenInfo.start[i3] + (tweenInfo.target[i3] - tweenInfo.start[i3]) * ease;
                positions[i3+1] = tweenInfo.start[i3+1] + (tweenInfo.target[i3+1] - tweenInfo.start[i3+1]) * ease;
                positions[i3+2] = tweenInfo.start[i3+2] + (tweenInfo.target[i3+2] - tweenInfo.start[i3+2]) * ease;
            } else {
                // Lerp (linearly interpolate) towards the target
                const lerpSpeed = titlePhase ? 0.07 : 0.03;
                positions[i3] += (tx - px) * lerpSpeed; // move faster when drawing the title
                positions[i3+1] += (ty - py) * lerpSpeed;
                positions[i3+2] += (tz - pz) * lerpSpeed;
            }
            
            // --- Animate colors and size based on music ---
            const particleHue = baseHue + (i % 2 === 0 ? 0 : 0.3); // Green or Blue
            const saturation = 0.8 + treble * 0.2;
            const lightness = 0.4 + bass * 0.5; // Bass makes them pulse brighter

            tempColor.setHSL(particleHue, saturation, lightness);
            
            colors[i3] = tempColor.r;
            colors[i3+1] = tempColor.g;
            colors[i3+2] = tempColor.b;
        }

        // update bass uniform for visuals
        if (particleMaterial && particleMaterial.uniforms?.uBass) {
            particleMaterial.uniforms.uBass.value = bass;
        }
        if (glowMaterial && glowMaterial.uniforms?.uBass) {
            glowMaterial.uniforms.uBass.value = bass;
        }
        if (outlineMaterial && outlineMaterial.uniforms?.uBass) {
            outlineMaterial.uniforms.uBass.value = Math.min(1.0, bass * 1.2);
        }
        if (bgUniforms) {
            bgUniforms.uBass.value = Math.min(1.0, bass * 1.6);
            bgUniforms.uTime.value = time;
        }

         // Tell three.js to update the buffers
         particles.geometry.attributes.position.needsUpdate = true;
         particles.geometry.attributes.color.needsUpdate = true;
        if (glowParticles) {
            glowParticles.geometry.attributes.position.array.set(particles.geometry.attributes.position.array);
            glowParticles.geometry.attributes.color.array.set(particles.geometry.attributes.color.array);
            glowParticles.geometry.attributes.position.needsUpdate = true;
            glowParticles.geometry.attributes.color.needsUpdate = true;
        }
        if (outlineParticles) {
            outlineParticles.geometry.attributes.position.array.set(particles.geometry.attributes.position.array);
            outlineParticles.geometry.attributes.color.array.set(particles.geometry.attributes.color.array);
            outlineParticles.geometry.attributes.position.needsUpdate = true;
            outlineParticles.geometry.attributes.color.needsUpdate = true;
            // scale the outline slightly with bass
            if (outlineMaterial && outlineMaterial.uniforms?.uOutlineScale) {
                outlineMaterial.uniforms.uOutlineScale.value = 0.02 + bass * 0.08;
            }
        }
        
        // 5. Rotate the whole scene
        // Keep title perfectly facing camera until the first bass drop.
        if (hasSeenFirstBass) {
            particles.rotation.x = time * 0.02;
            particles.rotation.y = time * 0.05;
            if (glowParticles) { glowParticles.rotation.copy(particles.rotation); }
            if (outlineParticles) { outlineParticles.rotation.copy(particles.rotation); }
        } else {
            particles.rotation.set(0,0,0);
            if (glowParticles) glowParticles.rotation.set(0,0,0);
            if (outlineParticles) outlineParticles.rotation.set(0,0,0);
        }
        // Render with composer if available (bloom), else regular render
        if (composer) composer.render();
        else renderer.render(scene, camera);

        if (tweenInfo && tweenInfo.finished) {
            clearSmoothMorph();
        }
    }
    // --- ▲▲▲ END VISUALIZER FUNCTIONS ▲▲▲ ---

    /**
     * Create a Float32Array target which arranges particles into the provided text.
     * Used to show the song title as dots at song start.
     */
    // Replaced: robust, adaptive createTextTarget (handles wide/narrow screens, vertical stacking,
    // denser sampling, and avoids pixelated/oversized text)
    function createTextTarget(text) {
        const safeText = (text || '♪').toString().trim();
        const words = safeText.split(/\s+/).filter(Boolean);
        const padding = 48;

        // Use visualizer container size (fallback to window)
        const container = document.getElementById('visualizer-container') || document.body;
        const viewW = Math.max(320, container.clientWidth || window.innerWidth);
        const viewH = Math.max(240, container.clientHeight || window.innerHeight);

        // Canvas sizing: allow wide canvases but cap for performance
        const maxWidth = 3400;
        const minWidth = 600;
        const canvasWidth = Math.min(maxWidth, Math.max(minWidth, Math.floor(viewW * 1.05)));
        const canvasHeightBase = Math.min(1400, Math.max(240, Math.floor(viewH * 0.55)));

        // measurement canvas
        const measure = document.createElement('canvas');
        const mctx = measure.getContext('2d');

        // Start font size based on canvas height and shrink until the text fits
        let fontSize = Math.max(28, Math.floor(canvasHeightBase * 0.18));
        let lines = [safeText];

        // Helper: greedy wrap with given font
        function greedyWrap(fontPx, maxLineW) {
            mctx.font = `700 ${fontPx}px "Segoe UI", Roboto, Arial, sans-serif`;
            const out = [];
            if (words.length === 0) return [safeText];
            let cur = words[0];
            for (let i = 1; i < words.length; i++) {
                const w = words[i];
                const test = cur + ' ' + w;
                if (mctx.measureText(test).width <= maxLineW / 2) cur = test;
                else { out.push(cur); cur = w; }
            }
            out.push(cur);
            return out;
        }

// maxLineW/2 FIX FOR SCALING

        // Main fit loop: ensure both horizontal and vertical fit
        for (let iter = 0; iter < 18; iter++) {
            const maxLineW = canvasWidth - padding * 2;
            lines = greedyWrap(fontSize, maxLineW);

            const approxLineH = Math.max(12, Math.floor(fontSize * 1.0));
            const maxLinesFit = Math.floor((canvasHeightBase - padding * 2) / approxLineH) || 1;
            // compute widest wrapped line
            mctx.font = `700 ${fontSize}px "Segoe UI", Roboto, Arial, sans-serif`;
            const widest = Math.max(...lines.map(l => mctx.measureText(l).width));

            if (lines.length <= maxLinesFit && widest <= maxLineW) {
                // Fits horizontally and vertically
                break;
            }

            // If too many lines vertically, try vertical stacking (one word per line)
            if (lines.length > maxLinesFit) {
                if (words.length > 1) {
                    // try stacking words vertically
                    lines = words.slice();
                } else {
                    // single long token: split into chunks of characters to fit height
                    const chars = safeText.split('');
                    const chunkSize = Math.ceil(chars.length / Math.max(1, maxLinesFit));
                    const chunks = [];
                    for (let i = 0; i < chars.length; i += chunkSize) chunks.push(chars.slice(i, i + chunkSize).join(''));
                    lines = chunks;
                }
                // now ensure stacked lines also fit horizontally; if not, reduce font
                mctx.font = `700 ${fontSize}px "Segoe UI", Roboto, Arial, sans-serif`;
                const stackedWidest = Math.max(...lines.map(l => mctx.measureText(l).width));
                if (stackedWidest <= maxLineW) {
                    // fits horizontally now; but if height still over capacity scale font and retry
                    const neededH = lines.length * approxLineH + padding * 2;
                    if (neededH > canvasHeightBase) {
                        const scale = (canvasHeightBase - padding * 2) / (lines.length * approxLineH);
                        fontSize = Math.max(12, Math.floor(fontSize * Math.max(0.5, scale)));
                        continue;
                    }
                    break;
                }
                // else fall through to shrink font and retry
            }

            // If line too wide, reduce font and retry
            fontSize = Math.floor(fontSize * 0.88);
            if (fontSize < 12) { fontSize = 12; break; }
        }

        // Final canvas sized to content (non-square allowed)
        const lineHeight = Math.floor(fontSize * 1.0);
        const canvasHeight = Math.max(canvasHeightBase, Math.floor(lines.length * lineHeight + padding * 2));
        const canvas = document.createElement('canvas');
        canvas.width = canvasWidth;
        canvas.height = canvasHeight;
        const ctx = canvas.getContext('2d', { alpha: true });
        ctx.imageSmoothingEnabled = true;

        // Draw background + crisp text (subtle stroke, minimal blur)
        ctx.fillStyle = 'black';
        ctx.fillRect(0, 0, canvas.width, canvas.height);

        ctx.font = `700 ${fontSize}px "Segoe UI", Roboto, Arial, sans-serif`;
        ctx.textAlign = 'center';
        ctx.textBaseline = 'middle';
        ctx.fillStyle = 'white';
        ctx.lineWidth = Math.max(1, Math.floor(fontSize * 0.03));
        ctx.strokeStyle = 'black';
        ctx.shadowColor = 'rgba(255,255,255,0.02)';
        ctx.shadowBlur = Math.max(0, Math.floor(fontSize * 0.02));

        const startY = canvas.height / 2 - ((lines.length - 1) * lineHeight) / 2;
        for (let i = 0; i < lines.length; i++) {
            const y = startY + i * lineHeight;
            ctx.strokeText(lines[i], canvas.width / 2, y);
            ctx.fillText(lines[i], canvas.width / 2, y);
        }

        // Sampling: densify relative to canvas area but bounded for perf
        const areaFactor = (canvas.width * canvas.height) / (1024 * 1024);
        const maxSamples = Math.min(particleCount * 2, Math.floor(50000 * Math.max(0.5, areaFactor)));
        const step = Math.max(1, Math.floor(Math.sqrt((canvas.width * canvas.height) / Math.max(1, maxSamples))));

        const img = ctx.getImageData(0, 0, canvas.width, canvas.height).data;
        const pixels = [];
        for (let y = 0; y < canvas.height; y += step) {
            for (let x = 0; x < canvas.width; x += step) {
                const idx = (y * canvas.width + x) * 4;
                const r = img[idx], g = img[idx + 1], b = img[idx + 2], a = img[idx + 3];
                const lum = 0.299 * r + 0.587 * g + 0.114 * b;
                // capture anti-aliased edges for smoother glyphs
                if (a > 60 && lum > 90) pixels.push({ x, y });
            }
        }

        const out = new Float32Array(particleCount * 3);
        if (pixels.length === 0) {
            // fallback scatter if sampling failed
            for (let i = 0, i3 = 0; i < particleCount; i++, i3 += 3) {
                out[i3] = (Math.random() - 0.5) * 400;
                out[i3 + 1] = (Math.random() - 0.5) * 200;
                out[i3 + 2] = (Math.random() - 0.5) * 60;
            }
            return out;
        }

        // Map sampled pixels into world coordinates so text spans viewport proportionally
        const worldWidth = Math.min(2400, Math.max(360, Math.round(viewW * 0.9)));
        const worldHeight = Math.min(900, Math.max(120, Math.round(viewH * 0.6)));
        const jitter = Math.max(0.3, 5 / Math.sqrt(Math.max(1, areaFactor)));
        const depthRange = Math.max(4, Math.floor(18 / Math.max(1, areaFactor)));

        for (let i = 0, i3 = 0; i < particleCount; i++, i3 += 3) {
            const p = pixels[i % pixels.length];
            const nx = (p.x / canvas.width - 0.5) * worldWidth;
            const ny = (0.5 - p.y / canvas.height) * worldHeight;
            const nz = (Math.random() - 0.5) * depthRange;
            out[i3] = nx + (Math.random() - 0.5) * jitter;
            out[i3 + 1] = ny + (Math.random() - 0.5) * jitter * 0.6;
            out[i3 + 2] = nz;
        }

        return out;
    }

// Add this code to your app.js file (INSIDE the DOMContentLoaded event, after other SELECTORS)

// --- NEW FUNCTION: Fetch and display downloads (batch load, use server titles) ---
async function loadDownloads() {
    try {
        const data = await limitedFetchJson(`${API_BASE_URL}/api/downloads`, { headers: { 'ngrok-skip-browser-warning': 'true' } }, 'downloads', 60 * 1000);
        if (!data) {
            downloadsList.innerHTML = '';
            downloadsList.appendChild(emptyDownloadsMessage);
            return;
        }
        const downloads = Array.isArray(data.downloads) ? data.downloads : [];
        updateDownloadsCache(downloads);
        // Clear current list
        downloadsList.innerHTML = '';

        // Show a small initial batch, then schedule further batches to load gradually.
        const initialCount = 5; // items to render immediately
        const batchSize = 5; // items per subsequent batch
        const batchDelayMs = 1000; // delay between appending batches

        // Append the first batch immediately
        renderDownloadsBatch(downloads, 0, Math.min(initialCount, downloads.length));

        // Schedule remaining batches (non-blocking)
        for (let start = initialCount; start < downloads.length; start += batchSize) {
            const end = Math.min(start + batchSize, downloads.length);
            const wave = Math.ceil((start - initialCount) / batchSize) + 1;
            setTimeout(() => {
                renderDownloadsBatch(downloads, start, end);
            }, wave * batchDelayMs);
        }
    } catch (error) {
        console.error('Error loading downloads:', error);
        downloadsList.innerHTML = '';
        downloadsList.appendChild(emptyDownloadsMessage);
    }
}

// Append a slice of downloads to the list and load thumbnails for that slice in small waves.
function renderDownloadsBatch(downloads, startIndex, endIndex) {
    if (!Array.isArray(downloads) || startIndex >= endIndex) return;

    const slice = downloads.slice(startIndex, endIndex);
    const fragment = document.createDocumentFragment();
    
    for (let i = 0; i < slice.length; i++) {
        const download = slice[i];
        const videoId = download.videoId;
        const title = download.title || videoId;
        
        // Extract duration — server returns durationSeconds and formattedDuration
        const formattedDuration = download.formattedDuration || '0:00';
        const durationSeconds = download.durationSeconds || 0;

        const item = document.createElement('div');
        item.className = 'queue-item';
        item.setAttribute('data-videoid', videoId);
        const fallbackThumb = `${API_BASE_URL}/downloads/${videoId}.png`;
        
        item.innerHTML = `
            <div class="queue-item-details">
                <span class="queue-item-title">${escapeHtml(title)}</span>
                <span class="queue-item-duration">${escapeHtml(formattedDuration)}</span>
            </div>
            <img src="${fallbackThumb}" data-videoid="${videoId}" alt="${escapeHtml(title)}" class="queue-item-thumb-right">
        `;

        item.addEventListener('click', () => {
            const audioUrl = (download.url || '').replace("http://", "https://");
            addSongToQueue(
                videoId,
                title,
                audioUrl,
                `${API_BASE_URL}/downloads/${videoId}.png`,
                durationSeconds,
                formattedDuration
            );
        });

        fragment.appendChild(item);
    }

    downloadsList.appendChild(fragment);

    // Fetch blob thumbnails in small waves
    const thumbBatchSize = 3;
    const thumbSpacingMs = 300;
    for (let i = 0; i < slice.length; i += thumbBatchSize) {
        const sub = slice.slice(i, i + thumbBatchSize);
        setTimeout(async () => {
            await Promise.all(sub.map(async (d) => {
                const vid = d.videoId;
                const key = `thumb:${vid}`;
                try {
                    const blobUrl = await fetchAndCreateBlobUrl(`${API_BASE_URL}/downloads/${vid}.png`, key);
                    if (!blobUrl) return;
                    const imgs = downloadsList.querySelectorAll(`img[data-videoid="${vid}"]`);
                    imgs.forEach(img => {
                        img.src = blobUrl;
                        const parent = img.closest('.queue-item');
                        if (parent) parent.style.setProperty('--bg-thumb', `url(${blobUrl})`);
                    });
                    try { const q = queue.find(s => s.videoId === vid); if (q) q.localThumbnailUrl = blobUrl; } catch (e) {}
                } catch (e) {
                    console.warn('Failed to load thumbnail blob for', vid);
                }
            }));
        }, Math.ceil(i / thumbBatchSize) * thumbSpacingMs);
    }
}

// --- NEW FUNCTION: Render downloads list (concurrent thumbnail+duration fetch) ---
async function renderDownloads(downloads) {
    downloadsList.innerHTML = '';

    if (!downloads || downloads.length === 0) {
        downloadsList.appendChild(emptyDownloadsMessage);
        return;
    }

    // The `/api/downloads` payload should already include title + duration
    // fields. Avoid issuing per-item duration requests — use fields provided by
    // the single endpoint and fall back to defaults if missing.
    const fragment = document.createDocumentFragment();
    for (let i = 0; i < downloads.length; i++) {
        const download = downloads[i];
        const videoId = download.videoId;
        const title = download.title || videoId;
        
        // Extract duration from server response (multiple possible field names)
        let formattedDuration = '0:00';
        let durationSeconds = 0;
        if (download.formattedDuration) {
            formattedDuration = download.formattedDuration;
        } else if (download.durationFormatted) {
            formattedDuration = download.durationFormatted;
        } else if (download.duration && typeof download.duration === 'string') {
            formattedDuration = download.duration;
        }
        
        if (download.durationSeconds) {
            durationSeconds = Number(download.durationSeconds) || 0;
        } else if (download.duration && typeof download.duration === 'number') {
            durationSeconds = download.duration;
        }

        const item = document.createElement('div');
        item.className = 'queue-item';
        const fallbackThumb = `${API_BASE_URL}/downloads/${videoId}.png`;
        
        item.innerHTML = `
            <div class="queue-item-details">
                <span class="queue-item-title">${escapeHtml(title)}</span>
                <span class="queue-item-duration">${formattedDuration}</span>
            </div>
            <img src="${fallbackThumb}" data-videoid="${videoId}" alt="${escapeHtml(title)}" class="queue-item-thumb-right">
        `;

        item.addEventListener('click', () => {
            const audioUrl = (download.url || '').replace("http://", "https://");
            addSongToQueue(
                videoId,
                title,
                audioUrl,
                `${API_BASE_URL}/downloads/${videoId}.png`,
                durationSeconds,
                formattedDuration
            );
        });

        fragment.appendChild(item);
    }

    downloadsList.appendChild(fragment);

    // Fetch blob thumbnails in small waves. fetchAndCreateBlobUrl is memoized
    // so once a thumbnail is obtained it will not re-request NGROK.
    const batchSize = 3;
    const spacingMs = 300;
    for (let i = 0; i < downloads.length; i += batchSize) {
        const batch = downloads.slice(i, i + batchSize).map(async (d) => {
            const vid = d.videoId;
            const key = `thumb:${vid}`;
            try {
                const blobUrl = await fetchAndCreateBlobUrl(`${API_BASE_URL}/downloads/${vid}.png`, key);
                if (!blobUrl) return;
                const imgs = downloadsList.querySelectorAll(`img[data-videoid="${vid}"]`);
                imgs.forEach(img => {
                    img.src = blobUrl;
                    const parent = img.closest('.queue-item');
                    if (parent) parent.style.setProperty('--bg-thumb', `url(${blobUrl})`);
                });
                try { 
                    const q = queue.find(s => s.videoId === vid); 
                    if (q) q.localThumbnailUrl = blobUrl; 
                } catch (e) { /* ignore */ }
            } catch (e) {
                console.warn('Failed to load thumbnail blob for', vid);
            }
        });

        await Promise.all(batch);
        await new Promise(r => setTimeout(r, spacingMs));
    }
}

// Small helper to avoid inserting raw HTML from remote titles
function escapeHtml(str) {
    return String(str)
        .replace(/&/g, '&amp;')
        .replace(/</g, '&lt;')
        .replace(/>/g, '&gt;')
        .replace(/"/g, '&quot;')
        .replace(/'/g, '&#39;');
}

// NOTE: background cache-titles and auto-refresh disabled to avoid floods and CORS problems.
// If you want to re-enable background caching later, call the endpoint manually or re-enable this line.
// clientLimiter.schedule(() => fetch(`${API_BASE_URL}/api/cache-titles`, { method: 'POST', headers: { 'ngrok-skip-browser-warning': 'true' } })).catch(() => { /* ignore */ });

// Load downloads gradually to avoid flooding the backend with image requests.
loadDownloads();
});

