// 21G control add-on: steering types, sensitivity, slider pedals, 3 gearboxes, no speed cap.
// Hooked into the game by build21.py (C21phys, C21in, C21lbl).
(() => {
  const phone = matchMedia('(pointer:coarse)').matches;
  const DEF = { steer: 'arrows', sens: 1, pedals: 'buttons', gears: 'auto', prevSteer: 'arrows', turn: 'off', traffic: 1, gfx: phone ? 'low' : 'normal' };
  let saved = {};
  try { saved = JSON.parse(localStorage.getItem('c21') || '{}') } catch {}
  const C21 = window.C21 = { s: { ...DEF, ...saved }, an: {}, dir: 'D', sg: 0, tilt: 0, wheel: 0, ramp: 0, t: 0, bus: null };
  const save = () => { try { localStorage.setItem('c21', JSON.stringify(C21.s)) } catch {} };
  const clamp = (v, a, b) => Math.min(b, Math.max(a, v));

  // trims the game's own quality preset: fewer pixels, shorter draw distance, cheaper mirrors
  window.C21q = q => {
    const g = C21.s.gfx;
    if (g === 'normal') return q;
    const lo = g === 'low', k = lo ? .8 : .62;
    return { ...q, ratio: 1, pixels: Math.min(q.pixels, lo ? 7e5 : 42e4),
      range: q.range * k, detail: q.detail * k, props: q.props * (lo ? .75 : .55), foliage: q.foliage * (lo ? .7 : .5),
      mirror: Math.min(q.mirror, lo ? 192 : 128), interval: Math.max(q.interval, lo ? 180 : 300) };
  };

  // 6-speed box for semi-auto and manual (m/s top per gear, drive accel, rpm per m/s)
  const TOP = [0, 4.6, 8.2, 12.3, 17, 23, 1 / 0], ACC = [0, 2.53, 2.22, 1.86, 1.6, 1.45, 1.35], RAT = [0, 430, 244, 163, 119, 88, 66];
  const REV = 1.7, REV_MAX = 5.6;
  // engine braking (m/s²) when off the gas in gear: low gears hold the bus back hardest
  const EB = [0, 1.7, 1.3, 1, .8, .65, .55], EB_AUTO = [0, 1.7, 1.25, .95, .75];
  // manual only: with the clutch up, the wheels turning the engine slower than this stalls it
  const STALL_RPM = 420;

  // replaces the game's gear/force block; a,r,i = distance to stop, lane offset, assist target speed
  window.C21phys = (n, e, t, a, r, i, s) => {
    if (C21R.ghosting) return; // stand-in bus used by roam21.js
    const M = C21.s.gears, gas = +e.gas || 0, brk = +e.brake || 0, cl = M === 'manual' ? +e.clutch || 0 : 0;
    const v = n.v;
    let drive = 0, ratio = 0, eb = 0;
    if (M === 'auto' && C21.dir === 'D') {
      const x = [0, 4.6, 8.2, 12.3, 1 / 0], k = [0, 0, 3.45, 6.7, 10.55];
      n.gear = clamp(n.gear | 0, 1, 4);
      !n.shift && (v > x[n.gear] || v < k[n.gear]) && (n.gear += v > x[n.gear] ? 1 : -1, n.shift = .31);
      ratio = [0, 430, 244, 163, 119][n.gear]; eb = EB_AUTO[n.gear];
      drive = gas * (v < -.05 ? 2.53 : [0, 2.53, 2.22, 1.86, 1.38][n.gear] * (n.shift > 0 ? .28 : 1));
    } else {
      const sel = M === 'auto' ? (C21.dir === 'R' ? -1 : 0) : C21.sg;
      if (sel > 0) {
        n.gear = sel; ratio = RAT[sel]; eb = EB[sel];
        let p = ACC[sel];
        if (v > TOP[sel]) p = 0; // rev limiter
        else if (v < TOP[sel - 1] * .45) p *= .35; // lugging in too high a gear
        drive = gas * (v < -.05 ? ACC[1] : p) * (n.shift > 0 ? .28 : 1);
      } else if (sel < 0) { n.gear = 1; ratio = 430; eb = 1; drive = v < -REV_MAX ? 0 : -gas * REV }
      else n.gear = 1;
    }
    // stalling (manual): clutch up in gear and the engine dragged below idle. Pulling away in 1st/2nd/R with some gas is allowed.
    if (M === 'manual' && !n.stalled21 && ratio && cl < .35 && Math.abs(v) * ratio < STALL_RPM
        && !(gas >= .3 && (C21.sg === 1 || C21.sg === 2 || C21.sg < 0))) stall(n);
    if (n.stalled21) drive = 0, eb = 0;
    drive *= 1 - cl;
    const free = !ratio || cl > .5;

    const sv = Math.sign(v), drag = .16 + .00145 * v * v;
    let h;
    if (v !== 0) h = (drive - sv * drag) * (1 - brk) - sv * 4.45 * brk;
    else h = Math.sign(drive) * Math.max(0, Math.abs(drive) - .16 - 4.45 * brk);
    if (!free && gas < .05 && v !== 0) h -= sv * eb * Math.min(1, Math.abs(v) / 2) * (1 - brk);
    if (v >= 0) { // original driving-assist behaviour, forward only
      if (n.guide && a >= -1 && Math.abs(r + 5.35) < 2) { const I = Math.sqrt(4.1 * Math.max(0, a - 1.4)); h = Math.min(h, Math.max(-3.65, (I - v) * 3.3)) }
      n.guide && i < 16 && (h = Math.min(h, Math.max(-4.6, (i - v) * 4)));
    }
    n.braking = (v >= 0 ? h < -.65 : h > .65) || (v === 0 && brk > .1);
    n.rpm = n.stalled21 ? s(n.rpm, 0, 6) : s(n.rpm, Math.min(3900, free ? 710 + gas * 2400 : Math.max(710 + (drive ? 260 : 0), Math.abs(v) * ratio)), 7);
    n.acc = s(n.acc, h, n.braking ? 9 : 8); // quicker throttle response than the original 5
    let nv = v + n.acc * t;
    // resistance and brakes stop the bus, they never push it the other way
    if ((v > 0 && nv < 0 && drive >= 0) || (v < 0 && nv > 0 && drive <= 0) || (v === 0 && Math.sign(nv) !== Math.sign(drive))) nv = 0, n.acc = 0;
    n.v = Math.max(nv, -REV_MAX);
  };

  // merge the game's boolean inputs with analog pedals and steering
  window.C21in = (H, bus, world) => {
    if (C21.bus !== bus) { C21.bus = bus; paint() }
    C21.world = world; thinTraffic(world, bus);
    const now = performance.now(), dt = Math.min(.1, (now - (C21.t || now)) / 1000); C21.t = now;
    const o = Object.assign({}, H), S = C21.s;
    o.gas = H.gas ? C21.an.gas ?? 1 : 0;
    o.brake = H.brake ? C21.an.brake ?? 1 : 0;
    o.clutch = C21.an.clutch || 0;
    const key = (H.right ? 1 : 0) - (H.left ? 1 : 0);
    if (key) C21.ramp = clamp(C21.ramp + Math.sign(key - C21.ramp) * Math.min(Math.abs(key - C21.ramp), dt * 6 * S.sens), -1, 1);
    else C21.ramp = 0;
    o.axis = key ? C21.ramp : S.steer === 'tilt' ? C21.tilt : S.steer === 'wheel' ? C21.wheel : 0;
    return o;
  };

  // traffic amount: 1 = the game's own 36 vehicles, 0 = empty roads, 2 = those plus 24 more
  const TRAFFIC = ['Empty', 'Very light', 'Light', 'Fairly light', 'Normal', 'Busy', 'Heavy', 'Very heavy', 'Jam'];
  let fleet = null, fleetOf = null;
  function thinTraffic(w, bus) {
    if (fleetOf !== w) fleetOf = w, fleet = w.cars.filter(c => !c.entry && !c.feeder && !c.escort && !c.parked)
      .sort((a, b) => !!a.extra21 - !!b.extra21 || (a.i * 7) % 36 - (b.i * 7) % 36); // thin out evenly, extras last
    const lvl = C21.s.traffic, want = Math.round(lvl <= 1 ? 36 * lvl : 36 + (fleet.length - 36) * (lvl - 1));
    fleet.forEach((c, i) => {
      if (i >= want) c.hidden = c.off21 = true;
      else if (c.off21) c.off21 = c.hidden = false, c.s = bus.s - 1e5; // the game brings it back in just out of sight
    });
  }

  window.C21lbl = l => {
    if (C21.s.gears === 'auto') return l.hold ? 'N' : C21.dir === 'D' ? 'D' + l.gear : C21.dir;
    return C21.sg < 0 ? 'R' : C21.sg ? String(C21.sg) : 'N';
  };

  // ---------- road bends ----------
  // The game stores heading relative to the road, so bends steer the bus by themselves.
  // Cancelling the road's own turn keeps the bus's real heading: you steer through bends.
  window.C21turn = (n, t, U) => {
    if (!U || C21.s.turn === 'on' || !n.v) return 0;
    let d = U(n.s + 1, -5.35, 0).yaw - U(n.s - 1, -5.35, 0).yaw;
    if (d > Math.PI) d -= 2 * Math.PI; if (d < -Math.PI) d += 2 * Math.PI;
    return -(d / 2) * Math.cos(n.yaw) * n.v * t;
  };

  window.C21lock = v => (C21.s.turn === 'on' ? .53 : .62) / (1 + .016 * v * v);

  // ---------- number plates ----------
  // shrink to a few pixels and stretch back: unreadable, still looks like a plate
  window.C21blur = cv => {
    const w = cv.width, h = cv.height, sm = document.createElement('canvas');
    sm.width = 16; sm.height = Math.max(3, Math.round(16 * h / w)); // ~1 pixel per character: unreadable at any texture size
    sm.getContext('2d').drawImage(cv, 0, 0, sm.width, sm.height);
    const c = cv.getContext('2d'); c.imageSmoothingEnabled = true; c.drawImage(sm, 0, 0, w, h);
  };
  window.C21blurMesh = m => {
    const map = m?.material?.map;
    if (map?.image?.getContext) { C21blur(map.image); map.needsUpdate = true }
    return m;
  };

  // ---------- sounds ----------
  let ac = null, scrape = null, noise = null;
  const muted = () => document.getElementById('sound')?.textContent === 'Sound'; // the game's mute button reads "Sound" while muted
  function audio() {
    if (!ac) {
      const AC = window.AudioContext || window.webkitAudioContext; if (!AC) return null;
      ac = new AC();
      noise = ac.createBuffer(1, ac.sampleRate, ac.sampleRate);
      const d = noise.getChannelData(0); for (let i = 0; i < d.length; i++) d[i] = Math.random() * 2 - 1;
    }
    if (ac.state === 'suspended') ac.resume();
    return ac;
  }
  for (const ev of ['pointerdown', 'keydown']) addEventListener(ev, audio, { capture: true, passive: true }); // browsers only allow audio after a tap

  Object.assign(C21, { audio, muted, save, noise: () => noise }); // for horns21.js, trips21.js and menu21.js
  function crashSound(power) {
    const a = audio(); if (!a || muted()) return;
    const t = a.currentTime, out = a.createGain(); out.gain.value = .35 + .65 * power; out.connect(a.destination);
    const src = a.createBufferSource(); src.buffer = noise; // crunch
    const lp = a.createBiquadFilter(); lp.type = 'lowpass'; lp.frequency.setValueAtTime(2400, t); lp.frequency.exponentialRampToValueAtTime(300, t + .5);
    const g = a.createGain(); g.gain.setValueAtTime(1, t); g.gain.exponentialRampToValueAtTime(.001, t + .6);
    src.connect(lp).connect(g).connect(out); src.start(t); src.stop(t + .6);
    const o = a.createOscillator(), og = a.createGain(); // body thump
    o.frequency.setValueAtTime(110, t); o.frequency.exponentialRampToValueAtTime(40, t + .3);
    og.gain.setValueAtTime(.9, t); og.gain.exponentialRampToValueAtTime(.001, t + .35);
    o.connect(og).connect(out); o.start(t); o.stop(t + .35);
    for (const f of [317, 491, 733]) { // metal panel ring
      const m = a.createOscillator(), mg = a.createGain(); m.type = 'triangle'; m.frequency.value = f;
      mg.gain.setValueAtTime(.12, t); mg.gain.exponentialRampToValueAtTime(.001, t + .45);
      m.connect(mg).connect(out); m.start(t); m.stop(t + .45);
    }
    if (navigator.userActivation?.hasBeenActive) navigator.vibrate?.(140);
  }

  // kerb scratch: a 2 s loop of random gritty grains (metal dragging on rough concrete), pitched up with speed
  function scratchBuffer(a) {
    const sr = a.sampleRate, b = a.createBuffer(1, sr * 2, sr), d = b.getChannelData(0);
    for (let i = 0; i < d.length;) {
      const len = (sr * (.003 + Math.random() * .022)) | 0, amp = .25 + Math.random() * .75;
      const w = 2 * Math.PI * (1600 + Math.random() * 4200) / sr; // each grain rings at its own metal pitch
      for (let k = 0; k < len && i < d.length; k++, i++)
        d[i] = amp * Math.sin(Math.PI * k / len) * ((Math.random() * 2 - 1) * .75 + .25 * Math.sin(w * k));
      i += (sr * Math.random() * .01) | 0; // tiny gaps make it chatter instead of hiss
    }
    return b;
  }
  let scratchSrc = null;
  function scrapeVoice() {
    const a = audio(); if (!a) return null;
    if (scrape) return scrape;
    const src = scratchSrc = a.createBufferSource(); src.buffer = scratchBuffer(a); src.loop = true;
    const hp = a.createBiquadFilter(); hp.type = 'highpass'; hp.frequency.value = 900;
    const pk = a.createBiquadFilter(); pk.type = 'peaking'; pk.frequency.value = 3400; pk.Q.value = 1.4; pk.gain.value = 7;
    const g = a.createGain(); g.gain.value = 0;
    src.connect(hp).connect(pk).connect(g).connect(a.destination); src.start();
    return scrape = g;
  }
  let kerbAt = 0;
  // touching the road edge: make the scrape sound; only if heading into the edge, halve the angle so the bus slides along it
  window.C21kerb = (n, road, side) => {
    if (C21R.ghosting) return road;
    if (C21R.tryEnter(n, side)) return n.yaw; // a real turning, not a kerb: carry on in free roam
    kerbAt = performance.now(); C21.kerbV = Math.abs(n.v);
    let rel = n.yaw - road;
    if (side * Math.sign(rel) * Math.sign(n.v) > 0) rel *= .5;
    return road + clamp(rel, -.45, .45); // past ~.49 rad the bus no longer fits between the edges
  };
  setInterval(() => {
    const on = performance.now() - kerbAt < 300 && C21.kerbV > .4 && !muted();
    if (!on && !scrape) return;
    const g = scrapeVoice(); if (!g) return;
    g.gain.setTargetAtTime(on ? clamp(C21.kerbV / 6, .2, .85) : 0, ac.currentTime, on ? .03 : .08);
    if (on) scratchSrc.playbackRate.setTargetAtTime(.75 + Math.min(.6, C21.kerbV / 20), ac.currentTime, .1);
  }, 50);

  // ---------- horn: loud two-tone air horn that sounds for as long as it is held ----------
  let hornVoice = null;
  function hornOn() {
    const a = audio(); if (!a || muted() || hornVoice || document.getElementById('drive')?.hidden) return;
    const t = a.currentTime;
    const env = a.createGain(); env.gain.setValueAtTime(0, t); env.gain.linearRampToValueAtTime(1, t + .03);
    const shape = a.createWaveShaper(), curve = new Float32Array(1024); // drive the tones into a brassy blare
    for (let i = 0; i < 1024; i++) { const x = i / 511.5 - 1; curve[i] = Math.tanh(2.6 * x) }
    shape.curve = curve;
    const lp = a.createBiquadFilter(); lp.type = 'lowpass'; lp.frequency.value = 3400;
    const comp = a.createDynamicsCompressor(); comp.threshold.value = -20; comp.ratio.value = 8;
    const loud = a.createGain(); loud.gain.value = 1.8;
    const oscs = [277, 280, 349, 352].map(f => { // two notes a major third apart, each slightly detuned for body
      const o = a.createOscillator(), g = a.createGain(); o.type = 'sawtooth'; o.frequency.value = f; g.gain.value = .3;
      o.connect(g).connect(shape); o.start(t); return o;
    });
    shape.connect(lp).connect(env).connect(comp).connect(loud).connect(a.destination);
    hornVoice = { env, oscs };
  }
  C21.hornOn = () => !!hornVoice;
  function hornOff() {
    if (!hornVoice) return;
    const { env, oscs } = hornVoice, t = ac.currentTime; hornVoice = null;
    env.gain.cancelScheduledValues(t); env.gain.setTargetAtTime(0, t, .04);
    oscs.forEach(o => o.stop(t + .3));
  }
  addEventListener('keydown', e => { if (e.key.toLowerCase() === 'h' && !e.repeat) hornOn() });
  addEventListener('keyup', e => { if (e.key.toLowerCase() === 'h') hornOff() });
  addEventListener('blur', hornOff);
  document.addEventListener('visibilitychange', hornOff);
  function hornButton(btn) {
    btn.addEventListener('pointerdown', ev => { if (ev.button) return; try { btn.setPointerCapture(ev.pointerId) } catch {} hornOn() });
    for (const t of ['pointerup', 'pointercancel', 'lostpointercapture']) btn.addEventListener(t, hornOff);
  }

  // at most one counted collision (and one crash sound) every 5 s
  let lastCrash = -1e9;
  window.C21scrape = v => { kerbAt = performance.now(); C21.kerbV = Math.abs(v) }; // kerb contact off the 21G route
  window.C21crash = (w, n) => {
    if (C21R.ghosting) return false;
    if (w.time >= lastCrash && w.time - lastCrash < 5) return false; // clock restarts on a new drive
    lastCrash = w.time; crashSound(clamp(Math.abs(n.v) / 8, 0, 1));
    return true;
  };

  // ---------- UI ----------
  const h = (tag, attrs = {}, html = '') => Object.assign(document.createElement(tag), attrs, html ? { innerHTML: html } : {});
  let toastTimer;
  function toast(msg) {
    const t = document.getElementById('toast21'); if (!t) return;
    t.textContent = msg; t.hidden = false; clearTimeout(toastTimer); toastTimer = setTimeout(() => t.hidden = true, 1400);
  }
  const slow = () => !C21.bus || Math.abs(C21.bus.v) < 1;
  const shifted = () => { if (C21.bus) C21.bus.shift = .31 };

  function stall(n) {
    n.stalled21 = true;
    toast('Engine stalled · press the clutch, then START');
    thud(); paint();
  }
  function restart() {
    const n = C21.bus;
    if (!n?.stalled21 || C21.starting) return;
    if (C21.sg !== 0 && (C21.an.clutch || 0) < .5) return toast('Press the clutch or pick N to start');
    C21.starting = true; starter();
    setTimeout(() => { C21.starting = false; n.stalled21 = false; n.rpm = 710; paint() }, 750);
  }
  function thud() { // engine dying
    const a = audio(); if (!a || muted()) return;
    const t = a.currentTime, o = a.createOscillator(), g = a.createGain();
    o.frequency.setValueAtTime(60, t); o.frequency.exponentialRampToValueAtTime(22, t + .5);
    g.gain.setValueAtTime(.7, t); g.gain.exponentialRampToValueAtTime(.001, t + .55);
    o.connect(g).connect(a.destination); o.start(t); o.stop(t + .55);
  }
  function starter() { // starter motor cranking ~14 times a second
    const a = audio(); if (!a || muted()) return;
    const t = a.currentTime, src = a.createBufferSource(); src.buffer = noise;
    const lp = a.createBiquadFilter(); lp.type = 'lowpass'; lp.frequency.value = 500;
    const g = a.createGain(); g.gain.value = 0;
    for (let k = 0; k < 10; k++) { const s0 = t + k * .07; g.gain.setValueAtTime(.8, s0); g.gain.setTargetAtTime(.05, s0 + .01, .02) }
    g.gain.setTargetAtTime(0, t + .7, .03);
    src.connect(lp).connect(g).connect(a.destination); src.start(t); src.stop(t + .8);
  }

  function setGear(g) { // semi-auto / manual: -1 = R, 0 = N, 1..6
    if (g === C21.sg) return;
    if (C21.s.gears === 'manual' && g !== 0 && (C21.an.clutch || 0) < .5) return toast('Press the clutch to shift');
    if (g < 0 && !slow()) return toast('Stop the bus before reverse');
    if (C21.sg < 0 && g > 0 && !slow()) return toast('Stop the bus first');
    C21.sg = g; shifted(); paint();
  }
  function setDir(d) {
    if (d === C21.dir) return;
    if (d !== 'N' && C21.dir !== 'N' && !slow()) return toast('Stop the bus first');
    if (d === 'R' && !slow()) return toast('Stop the bus before reverse');
    C21.dir = d; paint();
  }

  function paint() {
    const S = C21.s, drive = document.getElementById('drive'); if (!drive) return;
    for (const c of [...drive.classList]) if (/^(st|gb|pd)21-/.test(c)) drive.classList.remove(c);
    drive.classList.add('st21-' + S.steer, 'gb21-' + S.gears, 'pd21-' + S.pedals);
    drive.classList.toggle('stalled21', !!C21.bus?.stalled21);
    document.querySelectorAll('#ctl21 .seg21').forEach(seg => seg.querySelectorAll('button').forEach(b => {
      b.setAttribute('aria-pressed', S[seg.dataset.k] === b.dataset.v);
      if (seg.dataset.k === 'steer') b.disabled = S.gears === 'manual';
    }));
    const tr = document.getElementById('traffic21'); if (tr) { tr.value = S.traffic; tr.nextElementSibling.textContent = TRAFFIC[S.traffic * 4] }
    const sens = document.querySelector('#ctl21 input'); if (sens) { sens.value = S.sens; sens.nextElementSibling.textContent = S.sens.toFixed(1) + '×' }
    const note = document.getElementById('note21'); if (note) note.hidden = S.gears !== 'manual';
    document.querySelectorAll('#gears21 [data-d]').forEach(b => b.setAttribute('aria-pressed', b.dataset.d === C21.dir));
    document.querySelectorAll('#gears21 [data-g]').forEach(b => b.setAttribute('aria-pressed', +b.dataset.g === C21.sg));
    const out = document.querySelector('#semi21 output'); if (out) out.textContent = C21.sg < 0 ? 'R' : C21.sg || 'N';
  }

  function set(k, v) {
    const S = C21.s;
    if (k === 'gears' && v !== S.gears) {
      if (v === 'manual') { S.prevSteer = S.steer; S.steer = 'tilt'; askTilt() }
      else if (S.gears === 'manual') S.steer = S.prevSteer || 'arrows';
      C21.sg = 0; C21.dir = 'D';
      if (C21.bus) C21.bus.stalled21 = false;
    }
    if (k === 'steer' && v === 'tilt') askTilt();
    S[k] = v; save(); paint();
    if (k === 'gfx') window.C21reQ?.();
  }

  function askTilt() { // iOS needs a user gesture to grant motion access
    try { DeviceOrientationEvent?.requestPermission?.().catch(() => {}) } catch {}
  }
  addEventListener('deviceorientation', e => {
    if (e.beta == null) return;
    const ang = screen.orientation?.angle ?? window.orientation ?? 0;
    let deg = ang === 90 ? e.beta : ang === 270 || ang === -90 ? -e.beta : e.gamma;
    if (Math.abs(deg) < 2) deg = 0; // dead zone
    C21.tilt = clamp(deg * C21.s.sens / 35, -1, 1);
  });

  const WHEEL = `<svg viewBox="0 0 100 100" aria-hidden="true"><circle cx="50" cy="50" r="44" fill="none" stroke="#2b2f36" stroke-width="10"/><circle cx="50" cy="50" r="44" fill="none" stroke="#4a515c" stroke-width="3"/>
<path d="M8 52h22l8 14h24l8-14h22" fill="none" stroke="#2b2f36" stroke-width="9" stroke-linejoin="round"/><path d="M50 66v28" stroke="#2b2f36" stroke-width="10"/>
<circle cx="50" cy="54" r="15" fill="#3a404a" stroke="#22262c" stroke-width="2"/><rect x="47" y="5" width="6" height="8" rx="2" fill="#ffb12c"/></svg>`;

  function wheelInput(el) {
    let id = null, last = 0, rot = 0, r = null, springing = false;
    const angle = ev => Math.atan2(ev.clientY - r.top - r.height / 2, ev.clientX - r.left - r.width / 2) * 180 / Math.PI;
    const max = () => 180 / C21.s.sens;
    const show = () => { el.firstChild.style.transform = `rotate(${rot}deg)`; C21.wheel = clamp(rot / max(), -1, 1) };
    const spring = () => {
      if (id !== null || !rot) return springing = false;
      rot = Math.abs(rot) < 1 ? 0 : rot * .82; show(); requestAnimationFrame(spring);
    };
    el.addEventListener('pointerdown', ev => { ev.stopPropagation(); ev.preventDefault(); id = ev.pointerId; r = el.getBoundingClientRect(); last = angle(ev); try { el.setPointerCapture(id) } catch {} });
    el.addEventListener('pointermove', ev => {
      if (ev.pointerId !== id) return;
      const a = angle(ev); let d = a - last; last = a;
      if (d > 180) d -= 360; if (d < -180) d += 360;
      rot = clamp(rot + d, -max(), max()); show();
    });
    const up = ev => { if (ev.pointerId !== id) return; id = null; if (!springing) springing = true, requestAnimationFrame(spring) };
    el.addEventListener('lostpointercapture', up); el.addEventListener('pointerup', up); el.addEventListener('pointercancel', up);
  }

  // slider pedals: amount follows the finger, from the bottom of the pedal (light) to the top (full)
  function pedalInput(el, name) {
    let r = null, last = -1;
    const val = ev => clamp((1 - (ev.clientY - r.top) / r.height - .04) / .88, .06, 1); // straight line: bottom = barely, top = floored
    const upd = ev => {
      if (!(ev.buttons || ev.pointerType === 'touch')) return;
      if (ev.type === 'pointerdown' || !r) r = el.getBoundingClientRect();
      const v = C21.s.pedals === 'slider' ? val(ev) : 1;
      C21.an[name] = v ** 1.7; // progressive like a real pedal: halfway = a third of the power, only the top is full
      if (Math.abs(v - last) > .02) last = v, el.style.setProperty('--amt', v); // skip style churn on tiny moves
    };
    el.addEventListener('pointerdown', upd);
    el.addEventListener('pointermove', upd);
    const clr = () => { delete C21.an[name]; last = -1; el.style.setProperty('--amt', 0) };
    el.addEventListener('lostpointercapture', clr); el.addEventListener('pointerup', clr); el.addEventListener('pointercancel', clr);
  }

  function clutchInput(el) { // the game doesn't know this pedal, so it gets its own press handling
    el.addEventListener('pointerdown', ev => { ev.stopPropagation(); ev.preventDefault(); try { el.setPointerCapture(ev.pointerId) } catch {} el.classList.add('pressed') });
    const clr = () => { el.classList.remove('pressed'); paint() };
    el.addEventListener('lostpointercapture', clr); el.addEventListener('pointerup', clr); el.addEventListener('pointercancel', clr);
    pedalInput(el, 'clutch');
  }

  function build() {
    const drive = document.getElementById('drive'), settings = document.getElementById('settings');
    if (!drive || !settings) return setTimeout(build, 200);

    // settings panel
    const seg = (k, opts) => `<div class="seg21" data-k="${k}">${opts.map(([v, l]) => `<button type=button data-v="${v}">${l}</button>`).join('')}</div>`;
    const panel = h('div', { id: 'ctl21' },
      `<strong>Controls</strong>
      <div class=grp21><span class=lbl21>Steering</span>${seg('steer', [['arrows', 'Arrows'], ['tilt', 'Tilt'], ['wheel', 'Wheel']])}</div>
      <div class=grp21><label class=lbl21>Steering sensitivity <input type=range min=.3 max=2 step=.1><output></output></label></div>
      <div class=grp21><span class=lbl21>Turn assist (bus follows bends)</span>${seg('turn', [['off', 'Off'], ['on', 'On']])}</div>
      <div class=grp21><label class=lbl21>Traffic <input id=traffic21 type=range min=0 max=2 step=.25><output></output></label></div>
      <div class=grp21><span class=lbl21>Pedals</span>${seg('pedals', [['buttons', 'Tap'], ['slider', 'Slider']])}</div>
      <div class=grp21><span class=lbl21>Graphics (lower = smoother)</span>${seg('gfx', [['normal', 'Normal'], ['low', 'Low'], ['vlow', 'Very low']])}</div>
      <div class="grp21 wide21"><span class=lbl21>Gearbox</span>${seg('gears', [['auto', 'Auto D/N/R'], ['semi', 'Semi-auto'], ['manual', 'Manual']])}
      <p id=note21 hidden>⚠ Manual gearbox switches steering to <b>tilt</b>: the clutch takes the left side of the screen.</p></div>`);
    settings.insertBefore(panel, document.getElementById('actions'));
    panel.addEventListener('click', ev => { const b = ev.target.closest('.seg21 button'); if (b) set(b.parentNode.dataset.k, b.dataset.v) });
    panel.querySelector('input').addEventListener('input', ev => { C21.s.sens = +ev.target.value; save(); paint() });

    document.getElementById('traffic21').addEventListener('input', ev => { C21.s.traffic = +ev.target.value; save(); paint() });

    // driving HUD
    const wheel = h('div', { id: 'wheel21', role: 'slider', ariaLabel: 'Steering wheel' }, WHEEL);
    const brake = document.getElementById('brake'), gas = document.getElementById('gas');
    const clutch = h('button', { id: 'clutch21', type: 'button', ariaLabel: 'Clutch' }, brake.innerHTML);
    const gears = h('div', { id: 'gears21' },
      `<div id=auto21>${['D', 'N', 'R'].map(d => `<button type=button data-d=${d}>${d}</button>`).join('')}</div>
      <div id=semi21><button type=button data-s=1 aria-label="Shift up">+</button><output>N</output><button type=button data-s=-1 aria-label="Shift down">−</button></div>
      <div id=man21>${[1, 3, 5].map(g => `<button type=button data-g=${g}>${g}</button>`).join('')}<button type=button data-g=0 class=n21>N</button>${[-1, 2, 4, 6].map(g => `<button type=button data-g=${g}>${g < 0 ? 'R' : g}</button>`).join('')}</div>`);
    gears.addEventListener('pointerdown', ev => {
      const b = ev.target.closest('button'); if (!b) return;
      ev.stopPropagation(); ev.preventDefault();
      if (b.dataset.d) setDir(b.dataset.d);
      else if (b.dataset.s) setGear(clamp(C21.sg + +b.dataset.s, -1, 6));
      else if (b.dataset.g) setGear(+b.dataset.g);
    });
    const startBtn = h('button', { id: 'start21', type: 'button', ariaLabel: 'Engine start' }, '<b>ENGINE</b>START');
    startBtn.addEventListener('pointerdown', ev => { ev.stopPropagation(); ev.preventDefault(); restart() });
    drive.append(wheel, clutch, gears, startBtn, h('div', { id: 'toast21', hidden: true }));
    hornButton(document.getElementById('horn'));
    wheelInput(wheel); clutchInput(clutch); pedalInput(gas, 'gas'); pedalInput(brake, 'brake');
    paint();
  }
  document.readyState === 'loading' ? document.addEventListener('DOMContentLoaded', build) : build();
})();
