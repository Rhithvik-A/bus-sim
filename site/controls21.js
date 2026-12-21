// 21G control add-on: steering types, sensitivity, slider pedals, 3 gearboxes, no speed cap.
// Hooked into the game by build21.py (C21phys, C21in, C21lbl).
(() => {
  const DEF = { steer: 'arrows', sens: 1, pedals: 'buttons', gears: 'auto', prevSteer: 'arrows' };
  let saved = {};
  try { saved = JSON.parse(localStorage.getItem('c21') || '{}') } catch {}
  const C21 = window.C21 = { s: { ...DEF, ...saved }, an: {}, dir: 'D', sg: 0, tilt: 0, wheel: 0, ramp: 0, t: 0, bus: null };
  const save = () => { try { localStorage.setItem('c21', JSON.stringify(C21.s)) } catch {} };
  const clamp = (v, a, b) => Math.min(b, Math.max(a, v));

  // 6-speed box for semi-auto and manual (m/s top per gear, drive accel, rpm per m/s)
  const TOP = [0, 4.6, 8.2, 12.3, 17, 23, 1 / 0], ACC = [0, 2.53, 2.22, 1.86, 1.6, 1.45, 1.35], RAT = [0, 430, 244, 163, 119, 88, 66];
  const REV = 1.7, REV_MAX = 5.6;

  // replaces the game's gear/force block; a,r,i = distance to stop, lane offset, assist target speed
  window.C21phys = (n, e, t, a, r, i, s) => {
    const M = C21.s.gears, gas = +e.gas || 0, brk = +e.brake || 0, cl = M === 'manual' ? +e.clutch || 0 : 0;
    const v = n.v;
    let drive = 0, ratio = 0;
    if (M === 'auto' && C21.dir === 'D') {
      const x = [0, 4.6, 8.2, 12.3, 1 / 0], k = [0, 0, 3.45, 6.7, 10.55];
      n.gear = clamp(n.gear | 0, 1, 4);
      !n.shift && (v > x[n.gear] || v < k[n.gear]) && (n.gear += v > x[n.gear] ? 1 : -1, n.shift = .31);
      ratio = [0, 430, 244, 163, 119][n.gear];
      drive = gas * (v < -.05 ? 2.53 : [0, 2.53, 2.22, 1.86, 1.38][n.gear] * (n.shift > 0 ? .28 : 1));
    } else {
      const sel = M === 'auto' ? (C21.dir === 'R' ? -1 : 0) : C21.sg;
      if (sel > 0) {
        n.gear = sel; ratio = RAT[sel];
        let p = ACC[sel];
        if (v > TOP[sel]) p = 0; // rev limiter
        else if (v < TOP[sel - 1] * .45) p *= .35; // lugging in too high a gear
        drive = gas * (v < -.05 ? ACC[1] : p) * (n.shift > 0 ? .28 : 1);
      } else if (sel < 0) { n.gear = 1; ratio = 430; drive = v < -REV_MAX ? 0 : -gas * REV }
      else n.gear = 1;
    }
    drive *= 1 - cl;
    const free = !ratio || cl > .5;

    const sv = Math.sign(v), drag = .16 + .00145 * v * v;
    let h;
    if (v !== 0) h = (drive - sv * drag) * (1 - brk) - sv * 4.45 * brk;
    else h = Math.sign(drive) * Math.max(0, Math.abs(drive) - .16 - 4.45 * brk);
    if (v >= 0) { // original driving-assist behaviour, forward only
      if (n.guide && a >= -1 && Math.abs(r + 5.35) < 2) { const I = Math.sqrt(4.1 * Math.max(0, a - 1.4)); h = Math.min(h, Math.max(-3.65, (I - v) * 3.3)) }
      n.guide && i < 16 && (h = Math.min(h, Math.max(-4.6, (i - v) * 4)));
    }
    n.braking = (v >= 0 ? h < -.65 : h > .65) || (v === 0 && brk > .1);
    n.rpm = s(n.rpm, Math.min(3900, free ? 710 + gas * 2400 : Math.max(710 + (drive ? 260 : 0), Math.abs(v) * ratio)), 7);
    n.acc = s(n.acc, h, n.braking ? 9 : 5);
    let nv = v + n.acc * t;
    // resistance and brakes stop the bus, they never push it the other way
    if ((v > 0 && nv < 0 && drive >= 0) || (v < 0 && nv > 0 && drive <= 0) || (v === 0 && Math.sign(nv) !== Math.sign(drive))) nv = 0, n.acc = 0;
    n.v = Math.max(nv, -REV_MAX);
  };

  // merge the game's boolean inputs with analog pedals and steering
  window.C21in = (H, bus, world) => {
    C21.bus = bus; C21.world = world;
    const now = performance.now(), dt = Math.min(.1, (now - (C21.t || now)) / 1000); C21.t = now;
    const o = Object.assign({}, H), S = C21.s;
    o.gas = H.gas ? C21.an.gas ?? 1 : 0;
    o.brake = H.brake ? C21.an.brake ?? 1 : 0;
    o.clutch = C21.an.clutch || 0;
    const key = (H.right ? 1 : 0) - (H.left ? 1 : 0);
    if (key) C21.ramp = clamp(C21.ramp + Math.sign(key - C21.ramp) * Math.min(Math.abs(key - C21.ramp), dt * 2.2 * S.sens), -1, 1);
    else C21.ramp = 0;
    o.axis = key ? C21.ramp : S.steer === 'tilt' ? C21.tilt : S.steer === 'wheel' ? C21.wheel : 0;
    return o;
  };

  window.C21lbl = l => {
    if (C21.s.gears === 'auto') return l.hold ? 'N' : C21.dir === 'D' ? 'D' + l.gear : C21.dir;
    return C21.sg < 0 ? 'R' : C21.sg ? String(C21.sg) : 'N';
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
    document.querySelectorAll('#ctl21 .seg21').forEach(seg => seg.querySelectorAll('button').forEach(b => {
      b.setAttribute('aria-pressed', S[seg.dataset.k] === b.dataset.v);
      if (seg.dataset.k === 'steer') b.disabled = S.gears === 'manual';
    }));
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
    }
    if (k === 'steer' && v === 'tilt') askTilt();
    S[k] = v; save(); paint();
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
    let id = null, last = 0, rot = 0;
    const angle = ev => { const r = el.getBoundingClientRect(); return Math.atan2(ev.clientY - r.top - r.height / 2, ev.clientX - r.left - r.width / 2) * 180 / Math.PI };
    const max = () => 180 / C21.s.sens;
    const show = () => { el.firstChild.style.transform = `rotate(${rot}deg)`; C21.wheel = clamp(rot / max(), -1, 1) };
    el.addEventListener('pointerdown', ev => { ev.stopPropagation(); ev.preventDefault(); id = ev.pointerId; last = angle(ev); try { el.setPointerCapture(id) } catch {} });
    el.addEventListener('pointermove', ev => {
      if (ev.pointerId !== id) return;
      const a = angle(ev); let d = a - last; last = a;
      if (d > 180) d -= 360; if (d < -180) d += 360;
      rot = clamp(rot + d, -max(), max()); show();
    });
    const up = ev => { if (ev.pointerId === id) id = null };
    el.addEventListener('lostpointercapture', up); el.addEventListener('pointerup', up); el.addEventListener('pointercancel', up);
    (function spring() { if (id === null && rot) { rot = Math.abs(rot) < 1 ? 0 : rot * .82; show() } requestAnimationFrame(spring) })();
  }

  // slider pedals: amount = how high on the pedal the finger is (bottom = light, top = full)
  function pedalInput(el, name) {
    const val = ev => { const r = el.getBoundingClientRect(); return clamp(1 - (ev.clientY - r.top) / r.height, .1, 1) };
    const upd = ev => {
      if (!(ev.buttons || ev.pointerType === 'touch')) return;
      const v = C21.s.pedals === 'slider' ? val(ev) : 1;
      C21.an[name] = v; el.style.setProperty('--amt', v);
    };
    el.addEventListener('pointerdown', upd);
    el.addEventListener('pointermove', upd);
    const clr = () => { delete C21.an[name]; el.style.setProperty('--amt', 0) };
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
      <span class=lbl21>Steering</span>${seg('steer', [['arrows', 'Arrows'], ['tilt', 'Tilt'], ['wheel', 'Wheel']])}
      <label class=lbl21>Steering sensitivity <input type=range min=.3 max=2 step=.1><output></output></label>
      <span class=lbl21>Pedals</span>${seg('pedals', [['buttons', 'Tap'], ['slider', 'Slider']])}
      <span class=lbl21>Gearbox</span>${seg('gears', [['auto', 'Auto D/N/R'], ['semi', 'Semi-auto'], ['manual', 'Manual']])}
      <p id=note21 hidden>⚠ Manual gearbox switches steering to <b>tilt</b>: the clutch takes the left side of the screen.</p>`);
    settings.insertBefore(panel, document.getElementById('actions'));
    panel.addEventListener('click', ev => { const b = ev.target.closest('.seg21 button'); if (b) set(b.parentNode.dataset.k, b.dataset.v) });
    panel.querySelector('input').addEventListener('input', ev => { C21.s.sens = +ev.target.value; save(); paint() });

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
    drive.append(wheel, clutch, gears, h('div', { id: 'toast21', hidden: true }));
    wheelInput(wheel); clutchInput(clutch); pedalInput(gas, 'gas'); pedalInput(brake, 'brake');
    paint();
  }
  document.readyState === 'loading' ? document.addEventListener('DOMContentLoaded', build) : build();
})();
