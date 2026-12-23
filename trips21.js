// Free ride trips: a junction to drive to, the way there on the map, the next turn, and a fare on arrival.
// Also the driver's record (distance, trips, earnings, top speed) shown on the main screen.
(() => {
  const T = window.C21trip = { on: false, to: null, path: null, begin, draw, plan, tick, stats: { km: 0, trips: 0, money: 0, top: 0 } };
  try { for (const k in T.stats) { const v = +JSON.parse(localStorage.getItem('c21stats') || '{}')[k]; if (v > 0 && v < 1e7) T.stats[k] = v } } catch {}
  const RANKS = [[0, 'Trainee'], [10, 'Driver'], [50, 'Senior driver'], [150, 'Depot star'], [400, 'Chennai legend']];
  T.rank = () => RANKS.filter(r => T.stats.km >= r[0]).at(-1)[1];
  const save = () => { try { localStorage.setItem('c21stats', JSON.stringify(T.stats)) } catch {} };
  const id = p => Math.round(p[0] * 10) + ',' + Math.round(p[1] * 10), wrap = a => Math.atan2(Math.sin(a), Math.cos(a));
  let el, links = null, at = null, i0 = 0, bumps = 0, state = '', until = 0, redo = 0, lost = 0, last = '', saveAt = 0, before = 0;

  function graph() { // every road point and where you may drive from it
    links = new Map(); at = new Map();
    const add = (a, b, L) => { const l = links.get(a); l ? l.push([b, L]) : links.set(a, [[b, L]]) };
    for (const w of C21R.ways) { const k = w.p.map(id); w.p.forEach((p, i) => { at.set(k[i], p); if (i) { const L = w.cum[i] - w.cum[i - 1]; add(k[i - 1], k[i], L); if (!w.one) add(k[i], k[i - 1], L) } }) }
  }
  function plan(x, z, h, goal) { // shortest legal way from here (starting forwards) to the goal, or to a random junction 1.2 - 5 km away
    if (!links) graph();
    let s = null, bd = 1e9, S = 1;
    for (const w of C21R.ways) { if (Math.hypot(w.p[0][0] - x, w.p[0][1] - z) > w.L + 60) continue;
      for (let i = 1; i < w.p.length; i++) {
        const [ax, az] = w.p[i - 1], [bx, bz] = w.p[i], L = w.cum[i] - w.cum[i - 1] || 1, ux = (bx - ax) / L, uz = (bz - az) / L, t = Math.min(L, Math.max(0, (x - ax) * ux + (z - az) * uz)), c = ux * Math.sin(h) - uz * Math.cos(h);
        const d = Math.hypot(x - ax - ux * t, z - az - uz * t) + (w.one && c < 0 ? 40 : 0) + 25 * (1 - Math.abs(c)); if (d < bd && d < 60) bd = d, s = [w, i], S = w.one || c > 0 ? 1 : -1;
      } }
    if (!s) return null;
    const first = s[0].p[S > 0 ? s[1] : s[1] - 1], from = id(first), d = new Map([[from, 0]]), prev = new Map([[from, id(s[0].p[S > 0 ? s[1] - 1 : s[1]])]]), heap = [[0, from]], done = new Set(); // coming from behind us: no U-turn at the first point
    const push = e => { let i = heap.push(e) - 1; while (i) { const q = (i - 1) >> 1; if (heap[q][0] <= heap[i][0]) break; [heap[q], heap[i]] = [heap[i], heap[q]]; i = q } };
    const pop = () => { const t = heap[0], e = heap.pop(); if (heap.length) { heap[0] = e; for (let i = 0; ;) { let m = i; for (const q of [2 * i + 1, 2 * i + 2]) if (q < heap.length && heap[q][0] < heap[m][0]) m = q; if (m === i) break; [heap[m], heap[i]] = [heap[i], heap[m]]; i = m } } return t };
    const near = C21R.places.filter(p => p.kind === 1 && (goal ? p === goal : p !== T.to)), found = new Map(), far = goal ? 25000 : 5200; // where on the road each place is reached
    while (heap.length) {
      const [v, k] = pop(); if (done.has(k)) continue; done.add(k); if (v > far && (goal || v > 20000 || [...found.values()].some(q => d.get(q) > 1200))) break; // few junctions out here: look further
      const p = at.get(k); for (const q of near) if (!found.has(q) && Math.hypot(q.x - p[0], q.z - p[1]) < 45) found.set(q, k); if (goal && found.size) break;
      for (const [n, L] of links.get(k) || []) if (n !== prev.get(k) && v + L < (d.get(n) ?? 1e9)) d.set(n, v + L), prev.set(n, k), push([v + L, n]);
    }
    const list = [...found].filter(([, k]) => goal || d.get(k) > 1200); if (!list.length) return null;
    const [to, end] = list[Math.random() * list.length | 0], path = [at.get(end)]; for (let k = end; k !== from;) path.unshift(at.get(k = prev.get(k)));
    path.unshift([x, z]); const cum = [0]; for (let i = 1; i < path.length; i++) cum.push(cum[i - 1] + Math.hypot(path[i][0] - path[i - 1][0], path[i][1] - path[i - 1][1]));
    return { to, path, cum };
  }
  function next(goal) {
    const G = window.C21G, p = G.bus.position, r = plan(p.x, p.z, -G.bus.rotation.y, goal); redo = performance.now() + 4000; if (!r) return false;
    if (!goal) T.to = r.to, T.fare = 15 + Math.round(r.cum.at(-1) / 1000 * 14), bumps = C21.world.collisions;
    T.path = r.path; T.cum = r.cum; T.h = -G.bus.rotation.y; i0 = 1; lost = 0; state = 'drive'; return true;
  }
  function begin() { T.on = true; T.to = T.path = null; T.bus = null; state = 'new'; redo = 0; until = performance.now() + 2500 }
  const dist = m => m < 950 ? Math.max(0, Math.round(m / 10) * 10) + ' m' : (m / 1000).toFixed(1) + ' km';
  function turn(left) { // first real bend at a crossing further along the way
    const { path, cum } = T, here = cum.at(-1) - left, dir = s => { let i = 1; while (i < cum.length - 1 && cum[i] < s) i++; if (i === 1) return T.h; /* from the bus's own lane to the road's centre line: not a bend */ const a = path[i - 1], b = path[i]; return Math.atan2(b[0] - a[0], -(b[1] - a[1])) };
    for (let s = here + 12; s < Math.min(cum.at(-1) - 14, here + 1500); s += 8) {
      const t = wrap(dir(s + 14) - dir(s - 10)); if (Math.abs(t) < .7) continue;
      let k = cum.findIndex(c => c > s - 12), fork = false; for (; k > 0 && k < cum.length && cum[k] < s + 22; k++) { const came = id(path[k - 1]); if ((links.get(id(path[k])) || []).filter(l => l[0] !== came).length > 1) fork = true } if (fork) return [t < 0 ? '↰' : '↱', s - here];
    }
    return ['↑', 0];
  }
  function show(html, cls = '') { if (html + cls === last) return; last = html + cls; el.hidden = !html; el.className = cls; el.innerHTML = html }
  function tick() {
    const G = window.C21G, b = C21.bus, w = C21.world, now = performance.now(), drive = document.getElementById('drive');
    const dt = Math.min(.6, (now - before) / 1000); before = now; if (!G || !b || !w || !el) return;
    if (drive.hidden) return show('');
    if (w.time === T.clock) return; T.clock = w.time; // paused
    const v = Math.abs(b.v), S = T.stats; S.km += v * dt / 1000; S.top = Math.max(S.top, Math.round(v * 3.6)); if (now > saveAt) saveAt = now + 5000, save();
    if (T.on && !T.bus) T.bus = b; if (!T.on || T.bus !== b) return T.on = false, show('');
    if (state === 'new') { if (now > until && now > redo && !next()) redo = now + 3000; if (state === 'new') return }
    if (state === 'paid') { if (now > until) state = 'new', until = now; return }
    const p = G.bus.position, { path, cum } = T; let best = 1e9, left = 0;
    for (let i = Math.max(1, i0 - 2); i < Math.min(path.length, i0 + 40); i++) {
      const [ax, az] = path[i - 1], [bx, bz] = path[i], L = cum[i] - cum[i - 1] || 1, t = Math.min(1, Math.max(0, ((p.x - ax) * (bx - ax) + (p.z - az) * (bz - az)) / L / L)), d = Math.hypot(p.x - ax - (bx - ax) * t, p.z - az - (bz - az) * t);
      if (d < best - .01) best = d, left = cum.at(-1) - cum[i - 1] - L * t, T.i = i }
    if (best < 40) i0 = T.i; lost = best > 38 ? lost + dt : 0;
    if (lost > 1.5 && now > redo) { if (!next(T.to)) T.to = null, state = 'new', until = now; return } // took another road: find the way from here
    const close = Math.hypot(p.x - T.to.x, p.z - T.to.z) < 75 || left < 30, name = T.to.name.replace(/[<&]/g, '');
    if (close && v < .6) {
      const cut = Math.min(T.fare - 5, (w.collisions - bumps) * 10), pay = T.fare - Math.max(0, cut); S.money += pay; S.trips++; save(); T.path = null; state = 'paid'; until = now + 5000;
      return show(`<b>Passengers dropped · ₹${pay}</b><span>${cut > 0 ? `₹${cut} lost to crashes` : 'Smooth ride, full fare'}</span>`, 'paid');
    }
    const [a, m] = turn(left);
    show(close ? `<i>■</i><b>Stop here</b><span>${name} · ₹${T.fare}</span>` : `<i>${a}</i><b>${m ? dist(m) : 'Straight on'}</b><span>${name} · ${dist(left)} · ₹${T.fare}</span>`, close ? 'close' : '');
  }
  function draw(c, k) { // called by the map, in world coordinates
    if (!T.on || !T.path) return;
    c.strokeStyle = '#29b6ff'; c.lineWidth = 5 / k; c.beginPath(); T.path.forEach((p, i) => i < i0 - 1 || (i === i0 - 1 || !i ? c.moveTo(p[0], p[1]) : c.lineTo(p[0], p[1]))); c.stroke();
    const e = T.path.at(-1); c.fillStyle = '#29b6ff'; c.strokeStyle = '#fff'; c.lineWidth = 2 / k; c.beginPath(); c.arc(e[0], e[1], 7 / k, 0, 7); c.fill(); c.stroke();
  }
  function build() {
    const drive = document.getElementById('drive'); if (!drive) return setTimeout(build, 200);
    el = document.createElement('div'); el.id = 'trip21'; el.hidden = true; el.setAttribute('role', 'status'); drive.append(el); setInterval(tick, 300); addEventListener('pagehide', save);
  }
  document.readyState === 'loading' ? document.addEventListener('DOMContentLoaded', build) : build();
})();
