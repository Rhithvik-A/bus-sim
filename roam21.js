// Free roam: real Chennai main roads around the 21G route (roads21.js, © OpenStreetMap contributors, ODbL).
// The game only knows "distance along the route". Near a real turning the bus switches to free x/z driving here,
// and switches back when it lines up with the 21G carriageway again. Hooked in by build21.py.
(() => {
  const CELL = 40, TILE = 160, D = window.ROADS21, PI2 = Math.PI * 2;
  const R = window.C21R = { on: false, ghosting: false, x: 0, z: 0, h: 0, y: 0, road: '', init, step, pose, hud, tryEnter, go };
  const clamp = (v, a, b) => Math.min(b, Math.max(a, v)), wrap = a => a - PI2 * Math.round(a / PI2);
  const key = (i, j) => (i + 4096) * 8192 + j + 4096, cellOf = (x, z, c = CELL) => key(Math.floor(x / c), Math.floor(z / c));
  const rnd = seed => () => (seed = Math.imul(seed ^ seed >>> 15, 2246822519) + 0x9e3779b9 | 0, (seed >>> 0) / 4294967296);
  const put = (m, k, v) => { const a = m.get(k); a ? a.push(v) : m.set(k, [v]) };

  let G, world = null, n0 = null;
  // every drivable strip, cut into pieces <= 40 m. kind 0 = new road, 1 = 21G carriageway, 2 = its opposite carriageway
  const S = [], grid = new Map(), tiles = new Map(), route = [], ways = [], nodes = new Map(), sigs = new Map(), poles = new Map(), boards = new Map();
  const taken = new Set(); // 5 m cells already holding a building

  // ---------- geometry ----------
  function addSeg(ax, az, bx, bz, half, kind, o = {}) {
    const L = Math.hypot(bx - ax, bz - az); if (L < .05) return;
    const s = { ax, az, ux: (bx - ax) / L, uz: (bz - az) / L, L, half, kind, y0: 0, y1: 0, w: null, ...o }, i = S.push(s) - 1, m = half + 8;
    for (let a = Math.floor((Math.min(ax, bx) - m) / CELL); a <= Math.floor((Math.max(ax, bx) + m) / CELL); a++)
      for (let b = Math.floor((Math.min(az, bz) - m) / CELL); b <= Math.floor((Math.max(az, bz) + m) / CELL); b++) put(grid, key(a, b), i);
    if (!kind) put(tiles, cellOf((ax + bx) / 2, (az + bz) / 2, TILE), s);
    return s;
  }
  const corner = (x, z, r, w) => addSeg(x - .05, z, x + .05, z, r, 0, { w, joint: true, disc: true });
  // nearest strip: d < 0 means inside it. want(seg) filters
  const hit = { d: 0, s: null, px: 0, pz: 0, t: 0 };
  function near(x, z, want) {
    hit.d = 1e9; hit.s = null;
    for (const i of grid.get(cellOf(x, z)) || []) {
      const s = S[i]; if (want && !want(s)) continue;
      const t = clamp((x - s.ax) * s.ux + (z - s.az) * s.uz, 0, s.L), px = s.ax + s.ux * t, pz = s.az + s.uz * t;
      const d = Math.hypot(x - px, z - pz) - s.half;
      if (d < hit.d) hit.d = d, hit.s = s, hit.px = px, hit.pz = pz, hit.t = t;
    }
    return hit;
  }
  const isNew = s => !s.kind, isRoute = s => s.kind > 0, level = s => Math.abs(s.y0 - R.y) < 1.5;

  function routePoint(x, z) { // nearest point of the 21G line, any distance
    let b = 0, bd = 1e18;
    for (let i = 0; i < route.length; i += 24) { const p = route[i], d = (p.x - x) ** 2 + (p.z - z) ** 2; if (d < bd) bd = d, b = i }
    const lo = Math.max(0, b - 24), hi = Math.min(route.length - 1, b + 24);
    for (let i = lo; i <= hi; i++) { const p = route[i], d = (p.x - x) ** 2 + (p.z - z) ** 2; if (d < bd) bd = d, b = i }
    const p = route[b], dx = x - p.x, dz = z - p.z;
    return { s: p.s + dx * Math.sin(p.h) - dz * Math.cos(p.h), x: -4 + dx * Math.cos(p.h) + dz * Math.sin(p.h), h: p.h, y: p.y, d: Math.sqrt(bd) };
  }

  function buildNetwork() {
    const end = G.stops.at(-1)[0] + 300;
    for (let s = -40; s <= end; s += 6) {
      const f = G.Ue(s, -4, 0), b = G.Ue(s, 4, 0, true);
      route.push({ s, x: f.pos[0], z: f.pos[2], y: f.pos[1], h: f.yaw, bx: b.pos[0], bz: b.pos[2] });
    }
    for (let i = 1; i < route.length; i++) {
      const p = route[i - 1], q = route[i], o = { y0: p.y, y1: q.y, i: i - 1 };
      addSeg(p.x, p.z, q.x, q.z, 4.1, 1, o);
      if (Math.hypot(q.bx - p.bx, q.bz - p.bz) < 40) addSeg(p.bx, p.bz, q.bx, q.bz, 4.1, 2, o);
    }
    const onRoute = (x, z, ux, uz) => { // does this bit of real road coincide with the 21G road the game already has?
      const h = near(x, z, isRoute); return h.s && h.d < 11 && Math.abs(h.s.ux * ux + h.s.uz * uz) > .94 };
    const mouths = [];
    D.ways.forEach(([name, one, width, link, f], wi) => {
      const p = [[f[0] / 10, f[1] / 10]];
      for (let i = 2; i < f.length; i += 2) p.push([p.at(-1)[0] + f[i] / 10, p.at(-1)[1] + f[i + 1] / 10]);
      const w = { i: wi, name: D.names[name], one, half: width / 2, link, p, cum: [0], gone: [] };
      ways.push(w);
      let prev = null, lost = false;
      for (let i = 1; i < p.length; i++) {
        const [ax, az] = p[i - 1], [bx, bz] = p[i], L = Math.hypot(bx - ax, bz - az), base = w.cum[i - 1];
        w.cum.push(base + L);
        const ux = (bx - ax) / L, uz = (bz - az) / L, close = near((ax + bx) / 2, (az + bz) / 2, isRoute).s || L > 60, step = close ? 12 : 40;
        const k = Math.max(1, Math.ceil(L / step));
        for (let j = 0; j < k; j++) {
          const a = L * j / k, b = L * (j + 1) / k, x0 = ax + ux * a, z0 = az + uz * a, x1 = ax + ux * b, z1 = az + uz * b;
          if (close && onRoute((x0 + x1) / 2, (z0 + z1) / 2, ux, uz)) {
            if (prev && !lost) mouths.push([x0, z0, ux, uz, w, 1]);
            w.gone.push([base + a, base + b]); lost = true; prev = null; continue;
          }
          if (lost) mouths.push([x0, z0, ux, uz, w, -1]);
          lost = false;
          prev = addSeg(x0, z0, x1, z1, w.half, 0, { w, at: base + a, first: j === 0, last: i === p.length - 1 && j === k - 1 });
          if (!close) continue;
          const h = near((x0 + x1) / 2, (z0 + z1) / 2, isRoute);
          if (h.s && h.d < 1 && Math.abs(h.s.y0) < .3) mouths.push([(x0 + x1) / 2, (z0 + z1) / 2, ux, uz, w, 0]);
        }
      }
      w.L = w.cum.at(-1);
      p.forEach((q, i) => put(nodes, Math.round(q[0] * 10) + ',' + Math.round(q[1] * 10), [w, i]));
    });
    // round, paved corners wherever roads meet at an angle, so a long bus can swing through
    for (const list of nodes.values()) {
      if (list.length < 2) continue;
      const dirs = []; let wide = 0;
      for (const [w, i] of list) { wide = Math.max(wide, w.half); for (const j of [i - 1, i + 1]) if (w.p[j]) dirs.push(Math.atan2(w.p[j][1] - w.p[i][1], w.p[j][0] - w.p[i][0])) }
      if (dirs.length < 3 && !dirs.some(a => dirs.some(b => Math.abs(Math.sin(a - b)) > .5))) continue;
      const [w, i] = list[0]; corner(w.p[i][0], w.p[i][1], wide + 5, w);
    }
    // openings between the 21G road and the new roads, including the gap in the median
    const seen = [];
    for (const [x, z, ux, uz, w, side] of mouths) {
      const q = routePoint(x, z); if (Math.abs(q.y) > .3 || q.d > 70 || q.s < 0) continue;
      if (side) { // a road that merges at a shallow angle: join its end to the carriageway a little further on
        const dir = Math.sign(ux * Math.sin(q.h) - uz * Math.cos(q.h)) * side, r = route[clamp(Math.round((q.s + dir * 14 + 40) / 6), 0, route.length - 1)];
        const back = Math.hypot(r.bx - x, r.bz - z) < Math.hypot(r.x - x, r.z - z);
        addSeg(x, z, back ? r.bx : r.x, back ? r.bz : r.z, Math.max(4, w.half), 0, { w, joint: true });
      }
      const old = seen.find(m => Math.abs(m.s - q.s) < 24);
      if (old) { if (!old.name) old.name = w.name; continue }
      const r = route[clamp(Math.round((q.s + 40) / 6), 0, route.length - 1)];
      if (Math.hypot(r.bx - r.x, r.bz - r.z) < 60) addSeg(r.x, r.z, r.bx, r.bz, 9, 0, { w, joint: true });
      corner(x, z, 14, w);
      seen.push({ s: q.s, name: w.name, w, x, z });
    }
    R.mouths = seen;
    const lit = new Map();
    for (let i = 0; i < D.signals.length; i++) { const [x, z] = D.signals[i]; const q = { x: x / 10, z: z / 10, stops: [] }; lit.set(x + ',' + z, q); put(sigs, cellOf(q.x, q.z), q) }
    for (const s of S) if (!s.kind && !s.joint) for (const dir of s.w.one ? [1] : [1, -1]) {
      const ex = s.ax + (dir > 0 ? s.ux * s.L : 0), ez = s.az + (dir > 0 ? s.uz * s.L : 0), q = lit.get(Math.round(ex * 10) + ',' + Math.round(ez * 10)); if (!q) continue;
      const fx = s.ux * dir, fz = s.uz * dir;
      place: for (const sd of [1, -1]) for (let back = 5; back <= 30; back += 1.5) for (const out of [.6, 1.6]) { // left kerb first, further back until the corner is clear
        const o = (s.half + out) * sd, x = ex - fx * back + fz * o, z = ez - fz * back - fx * o;
        if (near(x, z).d < .45) continue;
        const stop = { q, back, x, z, fx, fz, h: Math.atan2(fx, -fz), half: s.half, one: s.w.one, ex, ez }; q.stops.push(stop); put(poles, cellOf(x, z, TILE), stop); break place;
      }
    }
  }

  // ---------- clear the old scenery out of the new turnings ----------
  function* clearScenery() { // runs in small slices, so opening the game stays quick
    const onLine = new Set(); for (const p of route) for (const a of [-1, 0, 1]) for (const b of [-1, 0, 1]) onLine.add(cellOf(p.x + a * 320, p.z + b * 320, 320));
    const strip = new Set(), zone = new Set(); // strip: 12 m cells touching a new road; zone: 24 m cells where houses may stand
    for (const s of S) {
      if (s.kind || !onLine.has(cellOf(s.ax, s.az, 320))) continue;
      const r = s.half + 2, q = Math.ceil(r / 12);
      for (let t = 0, L = s.L + 9; t <= L; t += 10) {
        const x = s.ax + s.ux * Math.min(t, s.L), z = s.az + s.uz * Math.min(t, s.L);
        for (let a = -q; a <= q; a++) for (let b = -q; b <= q; b++) strip.add(cellOf(x + a * 12, z + b * 12, 12));
        for (let a = -1; a <= 1; a++) for (let b = -1; b <= 1; b++) zone.add(cellOf(x + a * 24, z + b * 24, 24));
      }
    }
    const memo = new Map(); // answers per 0.5 m: walls, windows and roofs ask about the same spots again and again
    const blocked = (x, z) => {
      if (!strip.has(cellOf(x, z, 12))) return false;
      const k = (Math.floor(x * 2) + 65536) * 131072 + Math.floor(z * 2) + 65536; let v = memo.get(k);
      if (v === undefined) memo.set(k, v = near(x, z, isNew).d < .9);
      if (!v) return false;
      const h = near(x, z, isRoute); return !h.s || h.d > 3 || (h.d > .15 && Math.abs(h.s.y0) < .3) };
    G.scene.updateMatrixWorld(true);
    const skip = new Set([G.bus, ...G.ho.map(h => h.g)]), v = new G.Vec(), gone = [], solids = [], meshes = [], props = [];
    const collect = o => {
      if (skip.has(o)) return;
      const p = o.geometry?.attributes?.position, e = o.matrixWorld.elements;
      if (o.isInstancedMesh) solids.push(o);
      else if (o.isMesh && p && p.count > 2) {
        if (e[0] !== 1 || e[10] !== 1 || e[12] || e[13] || e[14]) props.push(o);
        else if (p.itemSize === 3 && !p.isInterleavedBufferAttribute) meshes.push(o);
      }
      for (const c of o.children) collect(c);
    };
    collect(G.scene);
    // footprint of one instance on the ground: centre, two half-axes, height
    const foot = (b, m, i) => {
      const X = (b.max.x - b.min.x) / 2, Z = (b.max.z - b.min.z) / 2;
      return { x: m[i + 12], z: m[i + 14], ax: m[i] * X, az: m[i + 2] * X, bx: m[i + 8] * Z, bz: m[i + 10] * Z, y: m[i + 13], h: (b.max.y - b.min.y) * Math.hypot(m[i + 4], m[i + 5], m[i + 6]) } };
    const over = (f, test) => { // any point of the footprint, sampled every 2 m or so
      const na = Math.max(1, Math.ceil(Math.hypot(f.ax, f.az))), nb = Math.max(1, Math.ceil(Math.hypot(f.bx, f.bz)));
      for (let a = -na; a <= na; a++) for (let b = -nb; b <= nb; b++) if (test(f.x + f.ax * a / na + f.bx * b / nb, f.z + f.az * a / na + f.bz * b / nb)) return true;
      return false };
    // 1: whole buildings that reach over a road. Everything standing on their plot goes too (roofs, windows, boards)
    const plots = new Map();
    for (const o of solids) {
      yield; const g = o.geometry; if (!g.boundingBox) g.computeBoundingBox();
      for (let i = 0, m = o.instanceMatrix.array; i < m.length; i += 16) {
        if (!zone.has(cellOf(m[i + 12], m[i + 14], 24))) continue;
        const f = foot(g.boundingBox, m, i), w = Math.hypot(f.ax, f.az), d = Math.hypot(f.bx, f.bz);
        if (f.h < 2 || f.y > 14 || Math.min(w, d) < .6 || Math.max(w, d) < 1.5 || Math.max(w, d) > 30 || !over(f, blocked)) continue;
        const k = 1 + .9 / w, q = 1 + .9 / d, c = new Set(); Object.assign(f, { ax: f.ax * k, az: f.az * k, bx: f.bx * q, bz: f.bz * q, w: w * k, d: d * q });
        over(f, (x, z) => { c.add(cellOf(x, z, 8)); return false }); for (const n of c) put(plots, n, f);
      }
    }
    const onPlot = (x, z) => (plots.get(cellOf(x, z, 8)) || []).some(f => { const dx = x - f.x, dz = z - f.z; return Math.abs(dx * f.ax + dz * f.az) <= f.w * f.w && Math.abs(dx * f.bx + dz * f.bz) <= f.d * f.d });
    const bad = (x, z) => blocked(x, z) || onPlot(x, z), claim = (x, y, z) => { if (y > 2.6 && y < 60) taken.add(cellOf(x, z, 5)) };
    // 2: clear it all, and note where the remaining buildings stand
    for (const o of solids) { yield; for (let i = 0, m = o.instanceMatrix.array; i < m.length; i += 16) {
      if (!zone.has(cellOf(m[i + 12], m[i + 14], 24))) continue;
      const f = foot(o.geometry.boundingBox, m, i), low = f.y - f.h / 2 < 5.5, long = Math.max(Math.hypot(f.ax, f.az), Math.hypot(f.bx, f.bz)) > 30;
      if (onPlot(f.x, f.z) || (low && f.y + f.h / 2 > .12 && (long ? blocked(f.x, f.z) : over(f, blocked)))) m.fill(0, i, i + 12), o.instanceMatrix.needsUpdate = true;
      else if (f.h > 2 && !long) over(f, (x, z) => { claim(x, f.y + f.h / 2, z); return false });
    } }
    for (const o of meshes) {
      yield; const g = o.geometry, p = g.attributes.position, a = p.array, ix = g.index?.array, N = ix ? ix.length : p.count; let cut = false;
      for (let i = 0; i + 2 < N; i += 3) {
        const A = (ix ? ix[i] : i) * 3, B = (ix ? ix[i + 1] : i + 1) * 3, C = (ix ? ix[i + 2] : i + 2) * 3;
        const top = Math.max(a[A + 1], a[B + 1], a[C + 1]), low = Math.min(a[A + 1], a[B + 1], a[C + 1]);
        if (top < .1 || !zone.has(cellOf(a[A], a[A + 2], 24))) continue;
        const mx = (a[A] + a[B] + a[C]) / 3, mz = (a[A + 2] + a[B + 2] + a[C + 2]) / 3, reach = Math.abs(a[A] - mx) + Math.abs(a[A + 2] - mz);
        let hit = false;
        if (reach < 60) {
          hit = onPlot(mx, mz);
          const close = strip.has(cellOf(mx, mz, 12)) || strip.has(cellOf(a[A], a[A + 2], 12)) || strip.has(cellOf(a[B], a[B + 2], 12)) || strip.has(cellOf(a[C], a[C + 2], 12));
          if (!hit && low < 5.5 && close) for (const [P, Q] of [[A, B], [B, C], [C, A]]) { // along each edge, so long walls are caught as well
            const n = Math.max(1, Math.ceil(Math.hypot(a[P] - a[Q], a[P + 2] - a[Q + 2]) / 2));
            for (let k = 0; k < n && !hit; k++) hit = blocked(a[P] + (a[Q] - a[P]) * k / n, a[P + 2] + (a[Q + 2] - a[P + 2]) * k / n);
            if (hit) break;
          }
        }
        if (!hit) { claim(a[A], top, a[A + 2]); claim(mx, top, mz); continue }
        if (ix) ix[i + 1] = ix[i + 2] = ix[i]; else for (const Q of [B, C]) a[Q] = a[A], a[Q + 1] = a[A + 1], a[Q + 2] = a[A + 2];
        cut = true;
      }
      if (cut) (g.index || p).needsUpdate = true;
    }
    for (const o of props) {
      const g = o.geometry; if (!g.boundingSphere) g.computeBoundingSphere();
      v.setFromMatrixPosition(o.matrixWorld);
      if (g.boundingSphere.radius < 12 && (onPlot(v.x, v.z) || (v.y < 7 && blocked(v.x, v.z)))) gone.push(o); else claim(v.x, v.y, v.z);
    }
    for (const o of gone) o.removeFromParent();
    R.block = blocked; R.scenery = [solids, meshes]; R.cleared = [...new Set([...plots.values()].flat())].length;
  }

  // ---------- signs ----------
  const slot = (x, z, o) => put(boards, cellOf(x, z, TILE), { x, z, ...o });
  function planSigns() {
    const sideOf = (s, t, dir) => { // left kerb of the road, for a driver heading along it (dir -1 = the other way)
      const ux = s.ux * dir, uz = s.uz * dir, o = s.half + 1.2; return [s.ax + s.ux * t + uz * o, s.az + s.uz * t - ux * o, Math.atan2(ux, -uz)] };
    const free = (x, z) => near(x, z).d > .6;
    const around = (x, z, r) => { const out = new Set(); for (let a = -r; a <= r; a += CELL) for (let b = -r; b <= r; b += CELL) for (const i of grid.get(cellOf(x + a, z + b)) || []) if (!S[i].kind && !S[i].joint) out.add(S[i]); return out };
    R.places = D.places.map(([name, kind, x, z, ta]) => ({ name, kind, x: x / 10, z: z / 10, ta }));
    for (const p of R.places) {
      if (p.kind === 1) { // junction: a board on every approach
        const used = [];
        for (const s of around(p.x, p.z, 120)) for (const dir of s.w.one ? [1] : [1, -1]) {
          const [x, z, h] = sideOf(s, s.L / 2, dir), dx = p.x - x, dz = p.z - z, d = Math.hypot(dx, dz);
          if (d < 45 || d > 115 || (dx * Math.sin(h) - dz * Math.cos(h)) / d < .8 || used.some(u => Math.cos(u - h) > .7) || !free(x, z)) continue;
          used.push(h); slot(x, z, { h, text: p.name, sub: p.ta, big: true });
        }
        p.shown = used.length;
      } else { // area or station: a board on the nearest road
        let best = null, bd = 320;
        for (const s of around(p.x, p.z, 280)) { const d = Math.hypot(s.ax - p.x, s.az - p.z); if (d < bd && s.L > 8 && !s.w.link) bd = d, best = s }
        if (!best) continue;
        for (const dir of best.w.one ? [1] : [1, -1]) { const [x, z, h] = sideOf(best, best.L * (dir > 0 ? .4 : .6), dir); if (free(x, z)) slot(x, z, { h, text: p.name + (p.kind === 2 ? ' Station' : ''), sub: p.ta, area: true }), p.shown = 1 }
      }
    }
    const last = new Map(); // street-name plates, one per road every 700 m
    for (const s of S) {
      if (s.kind || s.joint || !s.w.name || s.L < 8) continue;
      const near21 = (last.get(s.w.name) || []); if (near21.some(q => Math.hypot(q[0] - s.ax, q[1] - s.az) < 700)) continue;
      const [x, z, h] = sideOf(s, s.L / 2, 1); if (!free(x, z)) continue;
      near21.push([s.ax, s.az]); last.set(s.w.name, near21); slot(x, z, { h, text: s.w.name, street: true });
    }
    for (const m of R.mouths) { // on 21G itself: what the coming turning is
      if (!m.name) continue;
      const q = G.Ue(m.s - 48, -9.4, 0), far = m.w.p.reduce((a, p) => { const e = routePoint(p[0], p[1]); return Math.abs(e.x + 1) > Math.abs(a) ? e.x + 1 : a }, 0);
      if (near(q.pos[0], q.pos[2]).d > .6 && Math.abs(q.pos[1]) < .3) slot(q.pos[0], q.pos[2], { h: q.yaw, text: (far < 0 ? '← ' : '') + m.name + (far < 0 ? '' : ' →'), big: true, turn: true });
    }
  }
  function signMesh(o, solid) {
    const w = o.street ? 2.6 : o.big ? 5.2 : 3.6, h = o.street ? .55 : o.big ? 1.7 : 1.2, y = o.street ? 2.7 : o.big ? 5.4 : 3.2;
    const c = document.createElement('canvas'); c.width = o.street ? 256 : 384; c.height = Math.round(c.width * h / w);
    const g = c.getContext('2d'), W = c.width, H = c.height;
    g.fillStyle = o.street ? '#12418c' : o.area ? '#f7c51e' : '#0b6b3a'; g.fillRect(0, 0, W, H);
    g.strokeStyle = g.fillStyle === '#f7c51e' ? '#1a1a1a' : '#fff'; g.lineWidth = 4; g.strokeRect(6, 6, W - 12, H - 12);
    g.fillStyle = o.area ? '#1a1a1a' : '#fff'; g.textAlign = 'center'; g.textBaseline = 'middle';
    const line = (t, yy, size) => { do g.font = `800 ${size}px Arial,sans-serif`; while (g.measureText(t).width > W - 34 && --size > 9); g.fillText(t, W / 2, yy) };
    if (o.sub) line(o.text, H * .38, H * .36), line(o.sub, H * .73, H * .24); else line(o.text, H * .52, H * (o.street ? .6 : .4));
    const map = new G.Tex(c); map.colorSpace = G.srgb;
    const m = new G.Mesh(new G.Plane(w, h), new G.Basic({ map }));
    const fx = Math.sin(o.h), fz = -Math.cos(o.h), out = o.street ? .9 : o.big ? -.9 : .5, lx = fz, lz = -fx; // big boards overhang the kerb, above bus height
    const X = o.x + lx * out, Z = o.z + lz * out;
    m.position.set(X - fx * .07, y, Z - fz * .07); m.rotation.y = -o.h;
    solid.shape([X, y, Z], [w, h, .07], 0x6d757c, -o.h);
    for (const k of o.street ? [0] : o.big ? [.8] : [-1, 1]) solid.shape([X + lx * k * w * .38, (y - h / 2) / 2, Z + lz * k * w * .38], [.13, y - h / 2, .13], 0x59636b, -o.h);
    return m;
  }

  // ---------- signals: two phases, all junctions on one clock ----------
  const phase = h => Math.abs(Math.sin(h)) > .707 ? 1 : 0, clock = () => (world?.time || 0) % 46;
  const light = ph => { const t = (clock() + ph * 23) % 46; return t < 19 ? 'green' : t < 22 ? 'amber' : 'red' };
  const lineAt = (s, h) => { let b = 5, best = .8; for (const p of s.stops) { const c = Math.cos(p.h - h); if (c > best) best = c, b = p.back } return b }; // stop line distance before the junction
  const lamps = [];
  function paintLamps() {
    for (const { ph, k, m } of lamps) m.color.set(light(ph) === k ? { red: 0xff3024, amber: 0xffb218, green: 0x34f07a }[k] : 0x20262b);
  }

  // ---------- streaming tiles: road surface, footpaths, houses, trees, lamps, signs ----------
  let wall, asphalt; const live = new Map(), plans = new Map();
  const WALLS = [0xf4dfb8, 0xe9c9a4, 0xcfe0d2, 0xf2c9b7, 0xd5dcec, 0xf7ecd0, 0xe5b98f, 0xc9d7a8, 0xf0b9a0, 0xb9d3df], TRIM = [0x8d3b2f, 0x2f5d62, 0x3e4f86, 0x7a4b86, 0x9a6a1e, 0x2f6b43];
  function materials() {
    const c = document.createElement('canvas'); c.width = c.height = 128; const g = c.getContext('2d'); // one window bay, repeated
    g.fillStyle = '#fff'; g.fillRect(0, 0, 128, 128); g.fillStyle = '#d9d9d9'; g.fillRect(0, 118, 128, 10);
    g.fillStyle = '#8b8f93'; g.fillRect(30, 26, 68, 66); g.fillStyle = '#2c3a47'; g.fillRect(35, 31, 27, 56); g.fillRect(66, 31, 27, 56);
    g.fillStyle = '#5b7386'; g.fillRect(35, 31, 27, 18); g.fillRect(66, 31, 27, 18); g.fillStyle = '#bdbdbd'; g.fillRect(24, 92, 80, 7); g.fillRect(24, 16, 80, 8);
    const map = new G.Tex(c); map.colorSpace = G.srgb; map.wrapS = map.wrapT = 1000;
    wall = new G.Lambert({ map, vertexColors: true, side: 2 }); asphalt = G.climate.asphalt;
    for (const ph of [0, 1]) for (const k of ['red', 'amber', 'green']) lamps.push({ ph, k, m: new G.Basic({ color: 0x20262b }) });
  }
  function planHouses(k, segs) { // decided once per tile, so rebuilding a tile gives the same street
    const out = [], r = rnd(k | 0);
    for (const s of segs) {
      if (s.joint || s.w.link) continue;
      for (const side of [-1, 1]) for (let t = r() * 5; t < s.L - 3;) {
        const w = 7 + r() * 8, dep = 7 + r() * 6, off = s.half + 2.6 + r() * 1.8 + dep / 2, mid = t + w / 2; t += w + (r() < .25 ? 5 + r() * 9 : .5);
        const cx = s.ax + s.ux * mid - s.uz * side * off, cz = s.az + s.uz * mid + s.ux * side * off, cells = []; let ok = true;
        for (const a of [-.5, -.25, 0, .25, .5]) for (const b of [-.5, 0, .5]) {
          const x = cx + s.ux * a * w - s.uz * side * b * dep, z = cz + s.uz * a * w + s.ux * side * b * dep, c = cellOf(x, z, 5);
          if (!ok || taken.has(c) || near(x, z).d < 2.2) { ok = false; break } cells.push(c);
        }
        if (!ok) continue;
        cells.forEach(c => taken.add(c));
        out.push({ cx, cz, w, dep, h: Math.atan2(s.ux, -s.uz), side, fl: 1 + Math.floor(r() * r() * 5.5), c: WALLS[r() * WALLS.length | 0], trim: TRIM[r() * TRIM.length | 0], shop: r() < .5, tank: r() < .6 });
      }
    }
    return out;
  }
  function buildTile(k, ti, tj) {
    const segs = tiles.get(k) || [], signs = boards.get(k) || [], g = new G.Group(), own = [];
    const road = new G.Batch((_, u, v) => [u, v]), solid = new G.Batch(), face = new G.Batch((_, u, v) => [u, v]), green = new G.Batch((_, u, v) => [u, v]), bulbs = lamps.map(() => new G.Batch());
    const r = rnd(k * 7 | 0), LOW = C21.s.gfx === 'vlow';
    for (let a = 0; a < 4; a++) for (let b = 0; b < 4; b++) { // ground, only around the new roads
      const x = (ti + a / 4) * TILE, z = (tj + b / 4) * TILE, h = near(x + 20, z + 20, isNew);
      if (h.d > 60) continue;
      const q = near(x + 20, z + 20, isRoute); if (q.s && Math.abs(q.s.y0) > .1) continue;
      solid.quad([x, -.2, z], [x, -.2, z + 40], [x + 40, -.2, z + 40], [x + 40, -.2, z], 0xb3a384);
    }
    for (const s of segs) {
      const { ax, az, ux, uz, L, half } = s, y = .012 + (s.w.i % 6) * .003 + (s.joint ? .02 : 0), nx = -uz, nz = ux; // n = right-hand side
      const at = (t, o, yy = y) => [ax + ux * t + nx * o, yy, az + uz * t + nz * o];
      const flat = (t0, t1, o0, o1, yy, col, bt = road) => bt.quad(at(t0, o0, yy), at(t0, o1, yy), at(t1, o1, yy), at(t1, o0, yy), col, 0, [[o0 / 4, t0 / 4], [o1 / 4, t0 / 4], [o1 / 4, t1 / 4], [o0 / 4, t1 / 4]]);
      if (s.disc) {
        for (let i = 0; i < 16; i++) { const p = a => [ax + Math.cos(a) * half, y, az + Math.sin(a) * half], a = -i * Math.PI / 8; road.triangle([ax, y, az], p(a), p(a - Math.PI / 8), 0xffffff, 0, [[0, 0], [Math.cos(a) * half / 4, Math.sin(a) * half / 4], [Math.cos(a - .39) * half / 4, Math.sin(a - .39) * half / 4]]) }
        continue;
      }
      flat(0, L, -half, half, y, 0xffffff);
      if (s.first || s.last) for (const e of s.last && s.first ? [0, L] : [s.last ? L : 0]) for (let i = 0; i < 8; i++) { // round the joints
        const p = a => [ax + ux * e + Math.cos(a) * half, y - .002, az + uz * e + Math.sin(a) * half], c = at(e, 0, y - .002);
        road.triangle(c, p(-i * Math.PI / 4), p(-(i + 1) * Math.PI / 4), 0xffffff, 0, [[0, 0], [half / 4, 0], [half / 4, half / 4]]);
      }
      if (s.joint) continue;
      const other = q => q.w !== s.w;
      for (let t = 0; t < L - 1; t += 8) {
        const e = Math.min(L, t + 8), m = (t + e) / 2;
        const c = at(m, 0), inJ = near(c[0], c[2], other).d < -2;
        if (!inJ) flat(t + 1, Math.min(e, t + 4.5), -.08, .08, y + .008, 0xf3f0e2, solid);
        for (const sd of [-1, 1]) {
          const p = at(m, sd * (half + .9)); if (near(p[0], p[2], other).d < .5) continue;
          flat(t, e, sd * (half - .32), sd * (half - .2), y + .008, 0xe9e6da, solid);
          const o0 = sd * half, o1 = sd * (half + 1.9);
          solid.quad(at(t, o0, 0), at(e, o0, 0), at(e, o0, .17), at(t, o0, .17), ((s.at + t) / 8 & 1) ? 0xf0c31d : 0x23272b);
          flat(t, e, o0, o1, .17, 0xb7b1a5, solid);
        }
      }
      for (const sd of [-1, 1]) {
        for (let t = 6 + r() * 14; t < L; t += (LOW ? 40 : 17) + r() * 22) {
          const p = at(t, sd * (half + 1.3), .15), h = near(p[0], p[2]); if (h.d < .8) continue;
          G.tree(green, p, 5.5 + r() * 4.5, false);
        }
        if (Math.floor((s.at || 0) / 40) % 2 === (sd > 0 ? 1 : 0)) {
          const p = at(L / 2, sd * (half + .5), 0); if (near(p[0], p[2]).d < .3) continue;
          solid.shape([p[0], 3.6, p[2]], [.13, 7.2, .13], 0x56616a);
          solid.beam([p[0], 7.1, p[2]], at(L / 2, sd * (half - 1.5), 7.35), .1, .1, 0x56616a); solid.shape(at(L / 2, sd * (half - 1.7), 7.3), [.5, .14, .5], 0xfff0c0);
        }
      }
    }
    if (!plans.has(k)) plans.set(k, planHouses(k, segs));
    for (const o of plans.get(k)) {
      const fx = Math.sin(o.h), fz = -Math.cos(o.h), sx = -fz * o.side, sz = fx * o.side, H = o.fl * 3.3 + .5; // s points away from the road
      const P = (a, b, y) => [o.cx + fx * a * o.w + sx * b * o.dep, y, o.cz + fz * a * o.w + sz * b * o.dep], C = [[-.5, -.5], [.5, -.5], [.5, .5], [-.5, .5]];
      for (let i = 0; i < 4; i++) {
        const [a, b] = C[i], [c, d] = C[(i + 1) % 4], n = Math.max(1, Math.round((i % 2 ? o.dep : o.w) / 3.6)), y0 = i === 0 && o.shop ? 3.3 : 0;
        if (H - y0 > 1) face.quad(P(a, b, y0), P(c, d, y0), P(c, d, H), P(a, b, H), o.c, 0, [[0, y0 / 3.3], [n, y0 / 3.3], [n, H / 3.3], [0, H / 3.3]]);
      }
      solid.quad(P(-.5, -.5, H), P(.5, -.5, H), P(.5, .5, H), P(-.5, .5, H), 0xb9a58c);
      solid.shape(P(0, -.5, H), [.25, .5, o.w], o.trim, -o.h);
      if (o.shop) {
        solid.quad(P(-.5, -.5, 0), P(.5, -.5, 0), P(.5, -.5, 3.3), P(-.5, -.5, 3.3), 0x4a4f55);
        for (const a of [-.27, .27]) solid.shape(P(a, -.505, 1.25), [.12, 2.4, o.w * .4], a < 0 ? 0x8fa3ad : 0xb98a4e, -o.h);
        solid.shape(P(0, -.52, 2.95), [.3, .7, o.w * .94], o.trim, -o.h); solid.shape(P(0, -.6, 2.5), [1.3, .08, o.w * .9], o.c, -o.h);
      } else solid.shape(P(.3, -.505, 1.05), [.12, 2.1, 1.1], o.trim, -o.h);
      if (o.tank && !LOW) solid.shape(P(.25, .2, H + .7), [1.3, 1.4, 1.3], 0x1d2023, 0, 'column');
    }
    for (const { x, z, fx, fz, h, back, half, one, ex, ez } of poles.get(k) || []) {
      solid.shape([x, 2.6, z], [.15, 5.2, .15], 0x30383e); solid.shape([x, 4.6, z], [.5, 1.6, .3], 0x14191d, -h);
      ['red', 'amber', 'green'].forEach((c, i) => bulbs[phase(h) * 3 + i].shape([x - fx * .2, 5.1 - i * .5, z - fz * .2], [.34, .34, .12], 0xffffff, -h));
      const st = b => [ex - fx * back + fz * b, .045, ez - fz * back - fx * b]; // stop line across our side
      solid.beam(st(one ? -half : 0), st(half), .4, .02, 0xf5f3ea);
    }
    for (const o of signs) { const m = signMesh(o, solid); own.push(m.material.map, m.material); g.add(m) }
    const rm = road.mesh(asphalt, g); rm?.layers.set(1);
    for (const [b, m] of [[solid, G.solid], [face, wall], [green, G.leaves], ...bulbs.map((b, i) => [b, lamps[i].m])]) b.mesh(m, g);
    g.traverse(o => { if (o.geometry) own.push(o.geometry); if (o.isMesh && o !== rm && !o.material.isMeshBasicMaterial) o.receiveShadow = true });
    G.scene.add(g); live.set(k, { g, own });
  }
  function stream() {
    const { x, z } = G.bus.position, far = Math.min(330, (G.climate.quality?.range || 346) * (R.on ? 1 : .72)), ti = Math.floor(x / TILE), tj = Math.floor(z / TILE), m = Math.ceil(far / TILE);
    let best = null, bd = 1e9;
    for (let a = -m; a <= m; a++) for (let b = -m; b <= m; b++) {
      const k = key(ti + a, tj + b); if (live.has(k) || !(tiles.has(k) || boards.has(k) || poles.has(k))) continue;
      const d = Math.hypot(Math.max(Math.abs(x - (ti + a + .5) * TILE) - 80, 0), Math.max(Math.abs(z - (tj + b + .5) * TILE) - 80, 0));
      if (d < far && d < bd) bd = d, best = [k, ti + a, tj + b];
    }
    if (best && !clearing) buildTile(...best); // one tile per frame, once we know where the old buildings stand
    for (const [k, t] of live) {
      const a = Math.floor(k / 8192) - 4096, b = k % 8192 - 4096, d = Math.hypot(Math.max(Math.abs(x - (a + .5) * TILE) - 80, 0), Math.max(Math.abs(z - (b + .5) * TILE) - 80, 0));
      if (d > far + 70) { G.scene.remove(t.g); t.own.forEach(o => o.dispose()); live.delete(k) }
    }
  }

  // ---------- traffic on the new roads ----------
  const cars = [], MAXC = 44; let shade = null;
  const posOn = (w, d) => { let i = 1; while (i < w.cum.length - 1 && w.cum[i] < d) i++; const [ax, az] = w.p[i - 1], [bx, bz] = w.p[i], L = w.cum[i] - w.cum[i - 1] || 1, t = (d - w.cum[i - 1]) / L; return [ax + (bx - ax) * t, az + (bz - az) * t, (bx - ax) / L, (bz - az) / L, i] };
  function place(c) {
    const [x, z, ux, uz] = posOn(c.w, c.d), fx = ux * c.dir, fz = uz * c.dir, o = c.w.one ? c.lane * c.w.half * .48 : -c.w.half * (.5 + .12 * c.lane);
    c.tx = x - fz * o; c.tz = z + fx * o; c.th = Math.atan2(fx, -fz);
  }
  function spawn(c) {
    const b = G.bus.position, a = Math.random() * PI2, q = 95 + Math.random() * 190, near21 = (tiles.get(cellOf(b.x + Math.cos(a) * q, b.z + Math.sin(a) * q, TILE)) || []).filter(s => !s.joint);
    if (!near21.length) return false;
    const s = near21[Math.random() * near21.length | 0]; if (Math.hypot(s.ax - b.x, s.az - b.z) < 85) return false;
    Object.assign(c, { w: s.w, d: s.at + s.L / 2, dir: s.w.one || Math.random() < .5 ? 1 : -1, lane: Math.random() < .5 ? -1 : 1, v: 7, stuck: 0, idle: 0, err: 0, bend: 0, free: 0, cruise: 8 + Math.random() * 6 });
    place(c); if (cars.some(k => k !== c && k.g.visible && Math.hypot(k.x - c.tx, k.z - c.tz) < 11)) return false;
    c.x = c.tx; c.z = c.tz; c.h = c.th; return c.g.visible = true;
  }
  function turnOff(c) { // end of this piece of road: carry on along one that meets it
    const p = c.dir > 0 ? c.w.p.at(-1) : c.w.p[0], opts = [];
    for (const [w, i] of nodes.get(Math.round(p[0] * 10) + ',' + Math.round(p[1] * 10)) || []) {
      if (w === c.w) continue;
      if (i < w.p.length - 1) opts.push([w, i, 1]); if (i > 0 && !w.one) opts.push([w, i, -1]);
    }
    if (!opts.length) return false;
    const [w, i, dir] = opts[Math.random() * opts.length | 0]; c.w = w; c.dir = dir; c.d = w.cum[i]; return true;
  }
  function drive(dt) {
    const b = G.bus.position, want = R.on || routePoint(b.x, b.z).d > 0 ? Math.round((R.on ? 22 : 8) * (C21.s.traffic ?? 1)) : 0;
    while (cars.length < Math.min(want, MAXC)) { // reuse the game's own vehicle models
      const src = G.ho[(cars.length * 7 + 3) % 36], m = G.It.cars[(cars.length * 7 + 3) % 36], g = src.g.clone(true); g.visible = false;
      g.traverse(o => { if (o.name === 'shade21') o.removeFromParent() });
      const sh = new G.Mesh(shade.geo, shade.mat); sh.scale.set(m.w * 1.25, 1, m.len * 1.12); sh.position.y = .05; g.add(sh);
      G.scene.add(g); cars.push({ g, len: m.len, wide: m.w, kind: m.kind, x: 1e6, z: 1e6, brakes: g.children[src.g.children.indexOf(src.brakes)], blink: g.children[src.g.children.indexOf(src.blink)] });
    }
    const H = R.on ? R.h : -G.bus.rotation.y, busPts = [-4.3, 0, 4.3].map(k => [b.x + Math.sin(H) * k, b.z - Math.cos(H) * k]);
    cars.forEach((c, i) => {
      if (i >= want) { c.g.visible = false; c.x = 1e6; return }
      if (!c.g.visible) { if (Math.random() < .3) spawn(c); if (!c.g.visible) { c.x = 1e6; return } }
      const fx = Math.sin(c.h), fz = -Math.cos(c.h); let gap = 60, lead = 99, who = 0;
      for (const [px, pz] of busPts) { const f = (px - c.x) * fx + (pz - c.z) * fz, l = Math.abs((pz - c.z) * fx - (px - c.x) * fz); if (f > 0 && l < 2 + c.wide / 2 && f - c.len / 2 - 1.8 < gap) gap = f - c.len / 2 - 1.8, lead = 0, who = 1 }
      const far = Math.hypot(c.x - b.x, c.z - b.z);
      for (const k of cars) {
        if (k === c || !k.g.visible) continue;
        const same = Math.cos(k.h - c.h) > .7; if (c.free > 0 && !same) continue; // when freeing a jam, only squeeze past crossing cars
        if (far > 45 && Math.abs(k.x - c.x) < 2 && Math.abs(k.z - c.z) < 2) { c.g.visible = false; return }
        const f = (k.x - c.x) * fx + (k.z - c.z) * fz, l = Math.abs((k.z - c.z) * fx - (k.x - c.x) * fz);
        if (f > 0 && f < 45 && l < (c.wide + k.wide) / 2 + .3 && Math.cos(k.h - c.h) > -.3) { const q = f - (c.len + k.len) / 2; if (q < gap) gap = q, lead = k.v * Math.max(0, Math.cos(k.h - c.h)), who = 2 }
      }
      const ph = light(phase(c.h));
      if (ph !== 'green') for (let q = 6; q < 62; q += 18) for (const s of sigs.get(cellOf(c.x + fx * q, c.z + fz * q)) || []) {
        const f = (s.x - c.x) * fx + (s.z - c.z) * fz - lineAt(s, c.h) - 1 - c.len / 2, l = Math.abs((s.z - c.z) * fx - (s.x - c.x) * fz);
        if (l < 6 && f > -1.5 && f < gap && (ph === 'red' || f > c.v * 1.6)) gap = f, lead = 0, who = 3;
      }
      const target = Math.min(c.cruise, Math.sqrt(lead * lead * (lead < 90 ? 1 : 0) + 5 * Math.max(0, gap - 2.2)), 3.2 + 11 * Math.max(0, Math.cos((c.err || 0) * 2.2)));
      c.brake = target < c.v - .3 || target < .3; c.v = clamp(target, c.v - 6 * dt, c.v + 2.2 * dt);
      c.stuck = c.v < .3 && who === 2 ? c.stuck + dt : 0; c.idle = c.v < .3 ? (c.idle || 0) + dt : 0; if (c.idle > 40 && far > 60) { c.g.visible = false; return } if (c.stuck > 5) c.free = 3; c.free -= dt; // break gridlock
      // steer like a real vehicle: aim at a point further along the lane; the back wheels only ever roll forwards
      const base = c.len * .28, look = 3 + c.len * .55 + c.v * .55; let rx = c.x - fx * base, rz = c.z - fz * base;
      place(c);
      for (let q = 0; q < 40 && Math.hypot(c.tx - rx, c.tz - rz) < look; q++) {
        c.d += .5 * c.dir;
        if ((c.dir > 0 ? c.d > c.w.L : c.d < 0) && !turnOff(c)) { c.g.visible = false; return }
        place(c);
      }
      if (c.w.gone.some(q => c.d > q[0] && c.d < q[1]) || far > 330) { c.g.visible = false; return }
      const D = Math.hypot(c.tx - rx, c.tz - rz) || 1, m = c.v * dt; c.err = wrap(Math.atan2(c.tx - rx, -(c.tz - rz)) - c.h);
      if (Math.abs(c.err) > 2 && far > 45) { c.g.visible = false; return } // facing the wrong way: start again elsewhere
      const tight = 1 / Math.max(3.4, c.len * .72), bend = clamp(2 * Math.sin(clamp(c.err, -1.57, 1.57)) / D, -tight, tight);
      c.bend = (c.bend || 0) + (bend - (c.bend || 0)) * (1 - Math.exp(-6 * dt)); // the steering wheel takes a moment to turn
      c.h = wrap(c.h + c.bend * m); rx += Math.sin(c.h) * m; rz -= Math.cos(c.h) * m;
      c.x = rx + Math.sin(c.h) * base; c.z = rz - Math.cos(c.h) * base;
      c.g.position.set(c.x, .02, c.z); c.g.rotation.set(0, -c.h, 0); if (c.brakes) c.brakes.visible = c.brake; if (c.blink) c.blink.visible = false;
    });
  }

  // ---------- driving off the route ----------
  function tryEnter(n, side) { // called when the bus presses against the edge of the 21G carriageway
    if (R.on || n.duty || n.eve || n.hold || n.rush || !G || n.yaw * side < -.02 || (Math.abs(n.yaw) < .06 && n.steer * side < .12)) return false;
    const q = G.Ue(n.s, n.x, 0), h = q.yaw + n.yaw, fx = Math.sin(h), fz = -Math.cos(h);
    if (Math.abs(q.pos[1]) > .3) return false;
    const x = q.pos[0] + fx * 6.5 - fz * side * 1.6, z = q.pos[2] + fz * 6.5 + fx * side * 1.6;
    if (near(x, z, isNew).d > -.4) return false;
    Object.assign(R, { on: true, x: q.pos[0], z: q.pos[2], y: q.pos[1], h, since: 0 }); n.cool = Math.max(n.cool, .2); n.guide = false;
    return true;
  }
  function leave(n, q) { // lined up with 21G again: hand the bus back to the normal game
    R.on = false; n.s = q.s; n.x = q.x; n.yaw = wrap(R.h - q.h);
    const k = G.stops.findIndex(p => p[0] > q.s - 10); n.next = k < 0 ? G.stops.length - 1 : k;
  }
  function go(x, z, h) { Object.assign(R, { on: true, x, z, h, y: 0, since: 0 }); if (n0) n0.v = 0 }

  function step(n, e, t, w) {
    world = w; if (n !== n0) n0 = n, R.on = false;
    if (!R.on) return false;
    const s = (a, b, k) => a + (b - a) * (1 - Math.exp(-k * t));
    R.since += t;
    const near21 = R.rp && R.rp.d < 400;
    if (near21) ghost(n, t, w); else w.time += t, w.flash = Math.max(0, w.flash - t);
    n.shift = Math.max(0, n.shift - t); n.cool = Math.max(0, n.cool - t);
    n.roll = s(n.roll, clamp(n.v * n.v * Math.tan(n.steer) / 5.8 * .007, -.047, .047), 4); n.pitch = s(n.pitch, n.acc * .006, 5);
    n.steer = s(n.steer, clamp((e.axis || 0) * C21lock(n.v), -.62, .62), 7);
    C21phys(n, e, t, 1e9, 0, 1 / 0, s);
    n.spin = (n.spin + n.v * t / .535) % PI2;
    const ox = R.x, oz = R.z, oh = R.h;
    R.h = wrap(R.h + Math.tan(n.steer) * n.v * t / 5.8);
    R.x += Math.sin(R.h) * n.v * t; R.z -= Math.cos(R.h) * n.v * t;
    // keep nose, middle and tail on the road: they slide along the kerb instead of stopping
    const fx = Math.sin(R.h), fz = -Math.cos(R.h), move = Math.sign(n.v); let turn = 0, mx = 0, mz = 0, side = 0;
    for (const k of [4.6, 0, -4.6]) {
      const px = R.x + fx * k, pz = R.z + fz * k, q = near(px, pz, level), d = q.s ? q.d + 1.25 : 0;
      if (d <= 0) continue;
      const L = Math.hypot(q.px - px, q.pz - pz) || 1, cx = (q.px - px) / L * d, cz = (q.pz - pz) / L * d, lat = cz * fx - cx * fz;
      mx += cx * .5; mz += cz * .5; turn += lat * k / 21; side = -Math.sign(lat);
      if (n.v && k * move > 0 && (cx * fx + cz * fz) * move < -.75 * d) n.v = clamp(n.v, -1, 1); // nose against the edge: crawl, so it can still pivot round
    }
    if (side) { R.x += mx; R.z += mz; R.h += clamp(turn, -.03, .03); window.C21scrape?.(n.v); if (!n.cool) n.hits++, n.cool = 1 }
    // other vehicles
    const hitCar = (cx, cz, ch, len, wide) => {
      const a = Math.sin(ch), b = -Math.cos(ch);
      for (const k of [-4.2, -1.4, 1.4, 4.2]) { const dx = R.x + fx * k - cx, dz = R.z + fz * k - cz; if (Math.abs(dx * a + dz * b) < len / 2 + 1.1 && Math.abs(dz * a - dx * b) < wide / 2 + 1.15) return k }
      return 0 };
    const crash = k => { if (C21crash(w, n)) w.collisions++; w.flash = 1.3; w.warning = 'Collision'; if (k * move > 0) R.x = ox, R.z = oz, R.h = oh, n.v = n.acc = 0 };
    for (const c of cars) if (c.g.visible && Math.hypot(c.x - R.x, c.z - R.z) < 14) { const k = hitCar(c.x, c.z, c.h, c.len, c.wide); if (k) crash(k), c.v = 0 }
    if (near21) G.ho.forEach(({ g }, i) => { const m = w.cars[i]; if (g.visible && !m.hidden && Math.hypot(g.position.x - R.x, g.position.z - R.z) < 14) { const k = hitCar(g.position.x, g.position.z, -g.rotation.y, m.len, m.w); if (k) crash(k) } });
    redLight(n, w, fx, fz);
    // which road, how high, and are we back on 21G?
    const q = near(R.x, R.z, level), sg = q.s;
    R.y = s(R.y, sg?.kind && q.d < 0 ? sg.y0 + (sg.y1 - sg.y0) * q.t / sg.L : sg ? 0 : R.y, 14);
    if (sg && !sg.joint) R.road = sg.kind ? '21G route' : sg.w.name;
    if (!R.rp || (R.tick = (R.tick || 0) + 1) % 4 === 0) {
      const p = R.rp = routePoint(R.x, R.z);
      if (p.d < 700) n.s = clamp(p.s, 0, G.stops.at(-1)[0]), n.x = p.d < 40 ? clamp(p.x, -6.6, 40) : 40, n.yaw = clamp(wrap(R.h - p.h), -.6, .6); // the old scenery follows along
      const rel = wrap(R.h - p.h), sweep = 5.45 * Math.abs(Math.sin(rel));
      if (R.since > 1.2 && p.d < 6 && Math.abs(rel) < .11 && Math.abs(p.y - R.y) < .6 && p.x > -6.6 + sweep && p.x < -1.55 - sweep && p.s > 0 && p.s < G.stops.at(-1)[0]) leave(n, p);
    }
    return true;
  }
  // keep the 21G traffic moving around the bus while it is off the route: run the game's step on a stand-in bus
  function ghost(n, t, w) {
    const p = R.rp, k = G.stops.findIndex(q => q[0] > p.s + 15), rel = wrap(R.h - p.h);
    if (k < 0 || p.s < 0) { w.time += t; w.flash = Math.max(0, w.flash - t); return }
    const g = { ...n, s: p.s, x: p.d < 14 ? p.x : 60, yaw: clamp(rel, -.6, .6), v: Math.max(.5, n.v * Math.cos(rel)), next: k, hold: 0, guide: false, service: structuredClone(n.service) };
    const { collisions, reds, warning } = w, flash = Math.max(0, w.flash - t), marks = n.hits;
    R.ghosting = true; try { G.dd(g, {}, t, w) } finally { R.ghosting = false }
    Object.assign(w, { collisions, reds, warning, flash }); n.hits = marks;
  }
  function redLight(n, w, fx, fz) {
    const x = R.x + fx * 5.5, z = R.z + fz * 5.5; R.redAt = R.redAt ?? -99; if (w.time < R.redAt) R.redAt = -99;
    let ahead = null, ad = 90;
    for (let q = 0; q < 90; q += 30) for (const s of sigs.get(cellOf(x + fx * q, z + fz * q)) || []) {
      const f = (s.x - x) * fx + (s.z - z) * fz, l = Math.abs((s.z - z) * fx - (s.x - x) * fz);
      if (l < 9 && f > 0 && f < ad) ahead = s, ad = f;
    }
    const was = R.sig; R.sig = ahead; R.sigD = ahead ? ad - lineAt(ahead, R.h) : 99;
    if (was && was !== ahead && Math.hypot(was.x - x, was.z - z) < 9 && n.v > .5 && light(phase(R.h)) === 'red' && w.time - R.redAt > 9) R.redAt = w.time, w.reds++, w.flash = 2, w.warning = 'Red light crossed';
  }
  let clearing = null;
  function pose(g, n) {
    if (clearing) { // a little per frame: more while the menu is up
      const end = performance.now() + (document.getElementById('drive').hidden ? 24 : 9); let r; do r = clearing.next(); while (!r.done && performance.now() < end);
      if (r.done) clearing = null, R.ready = true;
    }
    if (n !== n0) R.on = false;
    if (R.on) g.position.set(R.x, R.y + .02, R.z), g.rotation.set(0, -R.h, 0, 'YXZ');
    const now = performance.now(), dt = Math.min(.08, (now - (R.t || now)) / 1000); R.t = now;
    stream(); if (n === n0 && !document.querySelector('dialog[open]')) drive(dt); paintLamps(); drawMap(now);
  }

  // ---------- HUD text and map ----------
  function nextPlace() {
    let b = null, bd = 1e9; const fx = Math.sin(R.h), fz = -Math.cos(R.h);
    for (const p of R.places) { if (p.kind !== 1) continue; const dx = p.x - R.x, dz = p.z - R.z, d = Math.hypot(dx, dz), a = d < 60 ? 1 : (dx * fx + dz * fz) / d; if (a > .5 && d / (.3 + a) < bd) bd = d / (.3 + a), b = [p, d] }
    return b;
  }
  function hud(n, w) {
    if (!R.on) return;
    const p = nextPlace(), k = v => v < 950 ? Math.round(v / 10) * 10 + ' m' : (v / 1000).toFixed(1) + ' km';
    G.wr('progress', 'CHENNAI  /  FREE ROAM'); G.wr('stop', R.road || 'Side road'); G.wr('distance', p ? p[0].name + '  ·  ' + k(p[1]) : '');
    const el = document.getElementById('signal'), on = R.sig && R.sigD < 80, c = light(phase(R.h)); el.hidden = !on;
    if (on) el.style.color = { red: '#ff3024', amber: '#ffb218', green: '#43ff7d' }[c], el.textContent = c.toUpperCase() + ' · ' + Math.max(0, Math.ceil(R.sigD)) + ' m';
    const tip = w.flash > 0 ? w.warning : ''; G.wr('tip', tip); document.getElementById('tip').hidden = !tip;
  }
  let mapEl, mctx, blocks = null, line, mapAt = 0;
  function initMap() {
    mapEl = document.createElement('canvas'); mapEl.id = 'map21'; mapEl.setAttribute('role', 'button'); mapEl.setAttribute('aria-label', 'Map of Chennai. Tap to enlarge');
    document.getElementById('drive').append(mapEl); mctx = mapEl.getContext('2d');
    mapEl.addEventListener('pointerdown', e => { e.stopPropagation(); mapEl.classList.toggle('big21'); mapAt = 0 });
    blocks = new Map(); // roads grouped in 2 km blocks so only nearby ones are drawn
    for (const w of ways) { const k = cellOf(w.p[0][0], w.p[0][1], 2000); let b = blocks.get(k); if (!b) blocks.set(k, b = new Path2D()); w.p.forEach((q, i) => i ? b.lineTo(q[0], q[1]) : b.moveTo(q[0], q[1])) }
    line = new Path2D(); route.forEach((q, i) => i % 5 || (i ? line.lineTo(q.x, q.z) : line.moveTo(q.x, q.z)));
  }
  function drawMap(now) {
    if (now - mapAt < 200 || !n0 || document.getElementById('drive').hidden) return; mapAt = now;
    const big = mapEl.classList.contains('big21'), W = mapEl.clientWidth, H = mapEl.clientHeight, dpr = Math.min(2, devicePixelRatio || 1); if (!W) return;
    if (mapEl.width !== Math.round(W * dpr) || mapEl.height !== Math.round(H * dpr)) mapEl.width = Math.round(W * dpr), mapEl.height = Math.round(H * dpr);
    const c = mctx, r = big ? 4200 : 650, k = Math.min(W, H) / 2 / r, { x, z } = G.bus.position, a = -G.bus.rotation.y;
    c.setTransform(dpr, 0, 0, dpr, 0, 0); c.fillStyle = '#0d1b2ae8'; c.fillRect(0, 0, W, H);
    c.setTransform(dpr * k, 0, 0, dpr * k, dpr * (W / 2 - x * k), dpr * (H / 2 - z * k)); c.lineJoin = 'round';
    const span = Math.max(W, H) / 2 / k + 2200; c.strokeStyle = '#8fa3b8'; c.lineWidth = (big ? 1.1 : 2) / k;
    for (let i = Math.floor((x - span) / 2000); i <= (x + span) / 2000; i++) for (let j = Math.floor((z - span) / 2000); j <= (z + span) / 2000; j++) { const b = blocks.get(key(i, j)); if (b) c.stroke(b) }
    c.strokeStyle = '#ffb12c'; c.lineWidth = (big ? 2.4 : 3) / k; c.stroke(line);
    c.setTransform(dpr, 0, 0, dpr, 0, 0); c.textAlign = 'center';
    const used = []; c.font = (big ? '700 11px' : '700 9px') + ' system-ui,sans-serif';
    for (const p of R.places) {
      if (p.kind !== 1 && !(big && p.kind === 0 && p.shown)) continue;
      const u = W / 2 + (p.x - x) * k, v = H / 2 + (p.z - z) * k; if (u < 4 || v < 14 || u > W - 4 || v > H - 4) continue;
      if (p.kind === 1) c.fillStyle = '#4fe08a', c.beginPath(), c.arc(u, v, 2.6, 0, 7), c.fill();
      const tw = c.measureText(p.name).width / 2 + 3; if (u - tw < 0 || u + tw > W || used.some(q => Math.abs(q[0] - u) < q[2] + tw && Math.abs(q[1] - v) < 13)) continue;
      used.push([u, v, tw]); c.fillStyle = p.kind === 1 ? '#fff' : '#b9c7d6'; c.fillText(p.name, u, v - 5);
    }
    c.translate(W / 2, H / 2); c.rotate(a); c.fillStyle = '#ff4d3d'; c.strokeStyle = '#fff'; c.lineWidth = 1.5; c.beginPath(); c.moveTo(0, -8); c.lineTo(5.5, 6); c.lineTo(0, 3); c.lineTo(-5.5, 6); c.closePath(); c.fill(); c.stroke();
  }

  function init(g) {
    G = g; R.G = g; const t0 = performance.now();
    buildNetwork(); const t1 = performance.now(); clearing = clearScenery(); clearing.next(); const t2 = performance.now(); planSigns(); materials(); initMap();
    shade = { geo: new G.Plane(1, 1), mat: new G.Basic({ color: 0, transparent: true, opacity: .34, depthWrite: false }) }; shade.geo.rotateX(-Math.PI / 2);
    R.stats = { net: Math.round(t1 - t0), clear: Math.round(t2 - t1), ms: Math.round(performance.now() - t0), segs: S.length, mouths: R.mouths.length, signs: [...boards.values()].reduce((a, b) => a + b.length, 0) };
  }
  Object.assign(R, { poles, taken, cars, live, near, routePoint, S, ways, drive, stream, tiles });
})();
