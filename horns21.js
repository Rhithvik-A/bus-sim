// Horns of the other vehicles, plus our own air brakes and reversing beeper. Looks at who is in whose way 7 times a second.
(() => {
  // voice per vehicle: tones (Hz), wave, loudness, usual length of a press (s)
  const VOICE = { bike: [[640, 655], 'square', .35, .13], auto: [[470, 590], 'square', .5, .16], car: [[415, 520], 'sawtooth', .75, .26], bus: [[233, 294, 349], 'sawtooth', 1.15, .55] };
  const H = C21.horns = { count: 0, why: {}, scan }, mood = new WeakMap(); let last = 0, quiet = 0, was = 0, beepAt = 0;
  const ang = (a, b) => Math.cos(a - b);

  function honk(c, me, why) {
    H.count++; H.why[why] = (H.why[why] || 0) + 1;
    const a = C21.audio(); if (!a) return;
    const [tones, wave, loud, len] = VOICE[c.kind] || VOICE.car, dx = c.x - me.x, dz = c.z - me.z, d = Math.hypot(dx, dz) || 1, t = a.currentTime;
    const env = a.createGain(), lp = a.createBiquadFilter(), out = a.createGain(), pan = a.createStereoPanner?.();
    lp.type = 'lowpass'; lp.frequency.value = 3200 / (1 + d / 45); out.gain.value = .3 * loud * Math.min(1, 11 / d); // further away: quieter and duller
    const n = why === 'waiting' && Math.random() < .55 ? 2 + (Math.random() * 2 | 0) : 1, L = len * (why === 'close' ? 1.7 : .8 + Math.random() * .6); env.gain.setValueAtTime(0, t);
    for (let i = 0; i < n; i++) { const s = t + i * (L + .09); env.gain.setValueAtTime(0, s); env.gain.linearRampToValueAtTime(1, s + .015); env.gain.setValueAtTime(1, s + L); env.gain.linearRampToValueAtTime(0, s + L + .04) }
    for (const f of tones) { const o = a.createOscillator(), g = a.createGain(); o.type = wave; o.frequency.value = f * c.pitch; g.gain.value = .5 / tones.length; o.connect(g).connect(env); o.start(t); o.stop(t + n * (L + .09) + .1) }
    env.connect(lp).connect(out);
    if (pan) pan.pan.value = Math.max(-.9, Math.min(.9, (dx * Math.cos(me.h) + dz * Math.sin(me.h)) / d)), out.connect(pan).connect(a.destination); else out.connect(a.destination);
  }

  function scan(dt) {
    const G = window.C21G, R = C21R, w = C21.world, b = C21.bus, p = G.bus.position, me = { x: p.x, z: p.z, y: p.y, h: -G.bus.rotation.y, v: b.v, len: 11, wide: 2.5 }, all = [];
    const add = (ref, x, z, y, h, v, len, wide, kind) => { if (Math.hypot(x - p.x, z - p.z) < 75) all.push({ ref, x, z, y, h, v, len, wide, kind, pitch: 1 }) };
    for (const c of R.cars) if (c.g.visible) add(c, c.x, c.z, c.y, c.h, c.v, c.len, c.wide, c.kind);
    G.ho.forEach(({ g }, i) => { const m = w.cars[i]; if (m && g.visible && !m.hidden && !m.parked) add(m, g.position.x, g.position.z, g.position.y, -g.rotation.y, Math.abs(m.v), m.len, m.w, m.kind) });
    // is our own queue held by a red signal? Then nobody blames us for standing still
    const red = R.on ? R.sig && R.sigD < 40 && R.light(R.sig.ph) === 'red' : w.next != null && w.next - b.s < 45 && G.light(w.next, w.time) === 'red';
    quiet -= dt;
    for (const c of all) {
      let m = mood.get(c.ref); if (!m) mood.set(c.ref, m = { wait: 0, rest: 1 + Math.random() * 2, nerve: Math.random(), pitch: .94 + Math.random() * .12 });
      m.rest -= dt; c.pitch = m.pitch;
      const fx = Math.sin(c.h), fz = -Math.cos(c.h); let gap = 99, o = null;
      for (const q of [me, ...all]) { // the nearest thing in front of it
        if (q === c || Math.abs(q.y - c.y) > 2) continue;
        const f = (q.x - c.x) * fx + (q.z - c.z) * fz, l = Math.abs((q.z - c.z) * fx - (q.x - c.x) * fz), k = Math.abs(ang(q.h, c.h)), s = Math.sqrt(1 - Math.min(1, k * k));
        if (f > 0 && l < (c.wide + q.wide * k + q.len * s) / 2 + .3) { const g = f - (c.len + q.len * k + q.wide * s) / 2; if (g < gap) gap = g, o = q }
      }
      let why = '';
      if (o) {
        const closing = c.v - o.v * ang(o.h, c.h), stuck = c.v < .8 && Math.abs(o.v) < .8 && gap < 7 && !(o === me && red);
        m.wait = stuck ? m.wait + dt : 0;
        if (closing > 3 && gap < 2 + closing * .9) why = 'close';
        else if (m.wait > (o === me ? 2 + m.nerve * 3 : 7 + m.nerve * 12)) why = 'waiting';
      } else m.wait = 0;
      if (Math.abs(me.y - c.y) < 2) { // our bus squeezing past, or right on its tail
        const f = (me.x - c.x) * fx + (me.z - c.z) * fz, l = Math.abs((me.z - c.z) * fx - (me.x - c.x) * fz), k = ang(me.h, c.h), side = l - (c.wide + 2.5 * Math.abs(k) + 11 * Math.sqrt(1 - Math.min(1, k * k))) / 2;
        if (Math.abs(me.v) > 1.5 && side < .55 && side > -1 && Math.abs(f) < (c.len + 11) / 2) why = 'close';
        if (f < 0 && side < -.2 && k > .7 && -f - (c.len + 11) / 2 < 1.2 + Math.max(0, me.v - c.v) * .8 && me.v > c.v + .4) why = 'close';
      }
      if (!why || m.rest > 0 || quiet > 0) continue;
      honk(c, me, why); m.rest = (3.5 + m.nerve * 5) * (why === 'waiting' ? 1.6 : 1); m.wait = 0; quiet = .22;
    }
  }

  function hiss(a) { // air brakes letting go as the bus comes to rest
    const t = a.currentTime, s = a.createBufferSource(), f = a.createBiquadFilter(), g = a.createGain(); s.buffer = C21.noise(); f.type = 'highpass'; f.frequency.value = 2600;
    g.gain.setValueAtTime(0, t); g.gain.linearRampToValueAtTime(.28, t + .03); g.gain.exponentialRampToValueAtTime(.001, t + .7); s.connect(f).connect(g).connect(a.destination); s.start(t); s.stop(t + .75);
  }
  function beep(a) {
    const t = a.currentTime, o = a.createOscillator(), g = a.createGain(); o.type = 'square'; o.frequency.value = 1050; g.gain.setValueAtTime(.07, t); g.gain.setValueAtTime(0, t + .38); o.connect(g).connect(a.destination); o.start(t); o.stop(t + .4);
  }

  let clock = 0;
  setInterval(() => {
    const w = C21.world, b = C21.bus, now = performance.now(), dt = Math.min(.4, (now - last) / 1000); last = now;
    if (!w || !b || !window.C21G || document.hidden || document.getElementById('drive').hidden || w.time === clock) return; // menu, or paused
    clock = w.time; if (C21.muted()) return;
    scan(dt);
    const v = Math.abs(b.v), a = v < .15 && was > .5 || b.v < -.2 ? C21.audio() : null; // the brakes hiss once the bus has really stopped
    if (v < .15 && was > .5) { if (a) hiss(a); was = 0 } else if (v > .5) was = v;
    if (a && b.v < -.2 && now > beepAt) beepAt = now + 850, beep(a);
  }, 140);
})();
