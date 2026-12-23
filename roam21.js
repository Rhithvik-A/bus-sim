// Free roam: real Chennai main roads around the 21G route (roads21.js, © OpenStreetMap contributors, ODbL).
// The game only knows "distance along the route". Near a real turning the bus switches to free x/z driving here,
// and switches back when it lines up with the 21G carriageway again. Hooked in by build21.py.
(() => {
  const CELL = 40, TILE = 160, D = window.ROADS21, PI2 = Math.PI * 2;
  const R = window.C21R = { on: false, ghosting: false, x: 0, z: 0, h: 0, y: 0, road: '', init, step, pose, hud, tryEnter, go };
  const clamp = (v, a, b) => Math.min(b, Math.max(a, v)), wrap = a => a - PI2 * Math.round(a / PI2);
  const key = (i, j) => (i + 4096) * 8192 + j + 4096, cellOf = (x, z, c = CELL) => key(Math.floor(x / c), Math.floor(z / c));
  const rnd = seed => () => (seed = Math.imul(seed ^ seed >>> 15, 2246822519) + 0x9e3779b9 | 0, (seed >>> 0) / 4294967296);
  const cellOf1 = (x, z) => (Math.floor(x) + 65536) * 131072 + Math.floor(z) + 65536; // 1 m
  const put = (m, k, v) => { const a = m.get(k); a ? a.push(v) : m.set(k, [v]) };

  let G, world = null, n0 = null;
  // every drivable strip, cut into pieces <= 40 m. kind 0 = new road, 1 = 21G carriageway, 2 = its opposite carriageway
  const S = [], grid = new Map(), tiles = new Map(), route = [], ways = [], nodes = new Map(), sigs = new Map(), poles = new Map(), boards = new Map();
  const taken = new Set(); // 5 m cells already holding a building

  // ---------- geometry ----------
  function addSeg(ax, az, bx, bz, half, kind, o = {}) {
    const L = Math.hypot(bx - ax, bz - az); if (L < .05) return;
    let s = { ax, az, ux: (bx - ax) / L, uz: (bz - az) / L, L, half, kind, y0: 0, y1: 0, w: null, ...o }; const i = S.push(s) - 1, m = half + 14;
    s.lo = kind ? Math.abs(s.y0) : Math.min(s.y0, s.y1); s.up = !kind && s.lo > .3; // up = flyover, above ground traffic
    for (let a = Math.floor((Math.min(ax, bx) - m) / CELL); a <= Math.floor((Math.max(ax, bx) + m) / CELL); a++)
      for (let b = Math.floor((Math.min(az, bz) - m) / CELL); b <= Math.floor((Math.max(az, bz) + m) / CELL); b++) put(grid, key(a, b), i);
    if (!kind) put(tiles, cellOf((ax + bx) / 2, (az + bz) / 2, TILE), s);
    return s;
  }
  // distance to the edge of the paved area: < 0 is road. Where two roads cross at an angle the inner corners are
  // rounded (K = how much), and the pocket enclosed by two dual carriageways is paved as well
  const hit = { d: 0, raw: 0, s: null, px: 0, pz: 0, t: 0 }, K = 13, SEAM = 1.55, cand = [];
  function near(x, z, want) {
    let n = 0, best = -1, bd = 1e9, top = -99;
    for (const i of grid.get(cellOf(x, z)) || []) {
      const s = S[i]; if (s.half < 1 || (want && !want(s))) continue;
      const u = (x - s.ax) * s.ux + (z - s.az) * s.uz, t = u < 0 ? 0 : u > s.L ? s.L : u, y = s.y0 + (s.y1 - s.y0) * t / s.L;
      if (want === level && Math.abs(y - R.y) > 1.6) continue;
      const dx = x - s.ax - s.ux * t, dz = z - s.az - s.uz * t, d = Math.sqrt(dx * dx + dz * dz) - ((u < 0 && s.ca) || (u > s.L && s.cb) ? Math.min(s.half, 3.6) : s.half);
      if (d < -.4 && y > top) top = y;
      if (d > bd + K && d > 12) continue;
      const c = cand[n] || (cand[n] = {}); c.s = s; c.d = d; c.y = y; c.t = t; c.dx = dx; c.dz = dz; c.in = u > -.6 && u < s.L + .6;
      if (d < bd) bd = d, best = n; n++;
    }
    hit.d = hit.raw = bd; hit.s = null; if (best < 0) return hit;
    const a = cand[best], A = a.s; hit.s = A; hit.y = a.y; hit.top = top > -99 ? top : a.y; /* the surface you would stand on where a ramp overlaps a road */ hit.t = a.t; hit.px = x - a.dx; hit.pz = z - a.dz;
    if (want === isRoute || bd < -3) return hit;
    for (let i = 0; i < n; i++) { // side by side with (almost) no gap: the seam between two roads is not an edge, unless 21G's own divider stands on it
      const c = cand[i], q = c.s; if (i === best || !c.in || !a.in || a.d + c.d > SEAM || c.dx * a.dx + c.dz * a.dz >= 0 || Math.abs(a.y - c.y) > 1) continue;
      if (A.kind && q.kind && A.kind !== q.kind && !route[A.i].open) continue;
      if (Math.abs(A.ux * q.uz - A.uz * q.ux) < .5) { hit.d = -3; return hit }
    }
    if (a.y > .4 && !A.kind) return hit; // decks have hard edges: no rounded corners up there
    if (bd > 0 && bd < 3.5) { // a scrap of ground with road close by on every side is not an island: pave it
      const g = []; for (let i = 0; i < n; i++) { const c = cand[i]; if (c.in && c.y < .5 && c.d < 5.5 && !(A.kind && c.s.kind)) g.push(Math.atan2(c.dz, c.dx)) }
      if (g.length > 2) { g.sort((p, q) => p - q); let m = g[0] + PI2 - g.at(-1); for (let i = 1; i < g.length; i++) m = Math.max(m, g[i] - g[i - 1]); if (m < 2.9) { hit.d = -.6; return hit } }
    }
    let b = null, a2 = 1e9, b2 = 1e9;
    for (let i = 0; i < n; i++) { const c = cand[i], q = c.s; if (!c.in || c.y > .5 || (A.kind && q.kind)) continue; if (Math.abs(A.ux * q.uz - A.uz * q.ux) > .4 && (!b || c.d < b.d)) b = c }
    if (!b || b.d - bd > K) return hit;
    if (a.in) { const h = 1 - (b.d - bd) / K; hit.d = bd - h * h * K / 4 }
    if (bd > 0 && b.d < 9) { // enclosed on all four sides?
      for (let i = 0; i < n; i++) { const c = cand[i], q = c.s; if (!c.in) continue; const par = Math.abs(A.ux * q.uz - A.uz * q.ux) < .4;
        if (par && c.dx * a.dx + c.dz * a.dz < 0) a2 = Math.min(a2, c.d); if (!par && c.dx * b.dx + c.dz * b.dz < 0) b2 = Math.min(b2, c.d) }
      if (a2 < 9 && b2 < 9) hit.d = Math.min(hit.d, -.6);
    }
    return hit;
  }
  // nearest road that runs across direction (ux, uz) at this spot
  function crossing(x, z, ux, uz) {
    let bd = 1e9;
    for (const i of grid.get(cellOf(x, z)) || []) { const s = S[i]; if (s.half < 1 || Math.abs(s.ux * uz - s.uz * ux) < .4 || s.lo > .3) continue;
      const u = (x - s.ax) * s.ux + (z - s.az) * s.uz; if (u < -1 || u > s.L + 1) continue; const d = Math.abs((x - s.ax) * s.uz - (z - s.az) * s.ux) - s.half; if (d < bd) bd = d }
    return bd;
  }
  // 16 m squares around junctions: there the road edge is traced from near() instead of drawn road by road
  const zones = new Map();
  function inZone(x, z) {
    const i = Math.floor(x / 16), j = Math.floor(z / 16), k = (i + 8192) * 16384 + j + 8192; let v = zones.get(k); if (v !== undefined) return v;
    const cx = i * 16 + 8, cz = j * 16 + 8, l = []; v = false;
    for (const q of grid.get(cellOf(cx, cz)) || []) {
      const s = S[q]; if (s.half < 1 || s.lo > .3) continue; const t = clamp((cx - s.ax) * s.ux + (cz - s.az) * s.uz, 0, s.L);
      if (Math.hypot(cx - s.ax - s.ux * t, cz - s.az - s.uz * t) - s.half > 14) continue;
      if (s.joint || l.some(o => !(o.kind && s.kind) && Math.abs(o.ux * s.uz - o.uz * s.ux) > .4)) { v = true; break } l.push(s);
    }
    if (!v && l.some(o => !o.kind && o.w !== l[0].w) || (!v && l[0]?.w && l.some(o => o.kind))) { // side by side: any corner, seam or pocket here that neither road draws by itself?
      const mix = l.some(o => o.kind);
      for (let a = 0; a < 4 && !v; a++) for (let b = 0; b < 4 && !v; b++) { const X = i * 16 + a * 16 / 3, Z = j * 16 + b * 16 / 3, h = near(X, Z, flat); v = !!h.s && h.d < 1.9 && h.d < h.raw - .05 && !(h.s.kind && !mix);
        if (!v && mix && h.s && h.d < 1.9) v = near(X, Z, isNew).raw < 1.9 && near(X, Z, r21).d < 1.9 }
    }
    zones.set(k, v); return v;
  }
  const isNew = s => !s.kind && !s.up, flat = s => s.lo < .3, isRoute = s => s.kind > 0, r21 = s => s.kind > 0 && s.lo < .3, isUp = s => s.up, level = () => true; // near() itself compares heights for this one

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
    const onRoute = (x, z, ux, uz, y) => { // does this bit of real road coincide with the 21G road the game already has?
      const h = near(x, z, isRoute); return h.s && h.d < 11 && Math.abs(h.y - y) < 1.2 && Math.abs(h.s.ux * ux + h.s.uz * uz) > .94 };
    const mouths = [];
    D.ways.forEach(([name, one, width, link, f, hs], wi) => {
      const p = [[f[0] / 10, f[1] / 10]];
      for (let i = 2; i < f.length; i += 2) p.push([p.at(-1)[0] + f[i] / 10, p.at(-1)[1] + f[i + 1] / 10]);
      const w = { i: wi, name: D.names[name], one, half: width / 2, link, p, cum: [0], gone: [], h: hs?.map(v => v / 10) };
      ways.push(w);
      let prev = null, lost = false, run = null; // run: a stretch between two parts that coincide with 21G
      for (let i = 1; i < p.length; i++) {
        const [ax, az] = p[i - 1], [bx, bz] = p[i], L = Math.hypot(bx - ax, bz - az), base = w.cum[i - 1];
        w.cum.push(base + L);
        const ux = (bx - ax) / L, uz = (bz - az) / L, close = near((ax + bx) / 2, (az + bz) / 2, isRoute).s || L > 60, step = close ? 12 : 40;
        const k = Math.max(1, Math.ceil(L / step));
        for (let j = 0; j < k; j++) {
          const a = L * j / k, b = L * (j + 1) / k, x0 = ax + ux * a, z0 = az + uz * a, x1 = ax + ux * b, z1 = az + uz * b;
          const ya = w.h ? w.h[i - 1] + (w.h[i] - w.h[i - 1]) * j / k : 0, yb = w.h ? w.h[i - 1] + (w.h[i] - w.h[i - 1]) * (j + 1) / k : 0;
          if (close && Math.max(ya, yb) < .3 && onRoute((x0 + x1) / 2, (z0 + z1) / 2, ux, uz, (ya + yb) / 2)) { // a road underneath a raised part of 21G is a road of its own
            if (run && base + a - run.at < 170 && run.far < 24 && !run.segs.some(s => s.up)) { // only a wobble between the real and the game's 21G: not a separate road
              for (const s of run.segs) s.half = .01, w.gone.push([s.at, s.at + s.L]); mouths.length = run.m;
            } else if (prev && !lost) mouths.push([x0, z0, ux, uz, w, 1]);
            run = null;
            w.gone.push([base + a, base + b]); lost = true; prev = null; continue;
          }
          if (lost) run = { at: base + a, m: mouths.length, segs: [], far: 0 }, mouths.push([x0, z0, ux, uz, w, -1]);
          lost = false;
          prev = addSeg(x0, z0, x1, z1, w.half, 0, { w, pre: j ? null : prev, y0: ya, y1: yb, at: base + a, first: j === 0, start: i === 1 && j === 0, last: i === p.length - 1 && j === k - 1 });
          if (run) { const q = near((x0 + x1) / 2, (z0 + z1) / 2, isRoute); prev && run.segs.push(prev); run.far = Math.max(run.far, q.s ? q.d : 99) }
          if (!close || prev?.up) continue;
          const h = near((x0 + x1) / 2, (z0 + z1) / 2, isRoute);
          if (h.s && h.d < 1 && Math.abs(h.s.y0) < .3) mouths.push([(x0 + x1) / 2, (z0 + z1) / 2, ux, uz, w, 0]);
        }
      }
      w.L = w.cum.at(-1);
      p.forEach((q, i) => put(nodes, Math.round(q[0] * 10) + ',' + Math.round(q[1] * 10), [w, i]));
    });
    // a road that simply stops at another one gets a narrow end; one that carries on as the next piece keeps its full width
    for (const s of S) if (!s.kind && !s.joint && (s.start || s.last)) for (const t of [0, 1]) {
      if (!(t ? s.last : s.start)) continue; const x = s.ax + s.ux * s.L * t, z = s.az + s.uz * s.L * t, sg = t ? 1 : -1;
      const on = (nodes.get(Math.round(x * 10) + ',' + Math.round(z * 10)) || []).some(([w, i]) => w !== s.w && [1, -1].some(d => { const q = w.p[i + d], o = w.p[i]; if (!q) return false; const L = Math.hypot(q[0] - o[0], q[1] - o[1]) || 1; return ((q[0] - o[0]) * s.ux + (q[1] - o[1]) * s.uz) / L * sg > .8 }));
      if (!on) t ? s.cb = true : s.ca = true;
    }
    // flyovers meeting at an angle: a round platform, so a bus can turn from one onto the other
    for (const [k, list] of nodes) {
      const h = list[0][0].h?.[list[0][1]] || 0; if (h < .3 || list.length < 2) continue;
      const dirs = []; let wide = 0; for (const [w, i] of list) { wide = Math.max(wide, w.half); for (const j of [i - 1, i + 1]) if (w.p[j]) dirs.push(Math.atan2(w.p[j][1] - w.p[i][1], w.p[j][0] - w.p[i][0])) }
      if (!dirs.some(a => dirs.some(b => Math.abs(Math.sin(a - b)) > .42))) continue;
      const [w, i] = list[0], [x, z] = w.p[i]; addSeg(x - .05, z, x + .05, z, wide + 4, 0, { w: { name: '', i: w.i, half: wide, pad: true }, y0: h, y1: h, joint: true, pad: true, at: 0 });
    }
    trimEnds();
    // openings between the 21G road and the new roads, including the gap in the median
    const seen = [];
    for (const [x, z, ux, uz, w, side] of mouths) {
      const q = routePoint(x, z); if (Math.abs(q.y) > .3 || q.d > 70 || q.s < 0) continue;
      const ramp = side && w.one && /flyover|ramp/i.test(w.name), dir = Math.sign(ux * Math.sin(q.h) - uz * Math.cos(q.h)); let swap = false;
      if (side) { // a road that merges at a shallow angle: join its end to the carriageway a little further on
        const r = route[clamp(Math.round((q.s + dir * side * (q.d > 9 && ramp ? 36 : 14) + 40) / 6), 0, route.length - 1)];
        const back = Math.hypot(r.bx - x, r.bz - z) < Math.hypot(r.x - x, r.z - z); swap = w.one && back !== dir < 0;
        addSeg(x, z, back ? r.bx : r.x, back ? r.bz : r.z, Math.max(4, w.half), 0, { w, joint: true, ca: true, cb: true });
      }
      if (ramp && !swap) { seen.push({ s: q.s, name: w.name, w, x, z, ramp }); continue }
      const old = seen.find(m => !m.ramp && Math.abs(m.s - q.s) < 24);
      if (old) { if (!old.name) old.name = w.name; old.swap ||= swap; continue }
      const r = route[clamp(Math.round((q.s + 40) / 6), 0, route.length - 1)];
      if (Math.hypot(r.bx - r.x, r.bz - r.z) < 60) addSeg(r.x, r.z, r.bx, r.bz, 8, 0, { w, joint: true, ca: true, cb: true });
      seen.push({ s: q.s, name: w.name, w, x, z, swap });
    }
    R.mouths = seen;
    const heads = [], stops = []; // signalled junctions: nearby signal points belong together
    for (const [x, z] of D.signals) { const c = heads.find(c => Math.hypot(c.x - x / 10, c.z - z / 10) < 50); c ? (c.n++, c.x += (x / 10 - c.x) / c.n, c.z += (z / 10 - c.z) / c.n) : heads.push({ x: x / 10, z: z / 10, n: 1 }) }
    for (const c of heads) {
      const found = [], done = new Set();
      for (let a = -80; a <= 80; a += CELL) for (let b = -80; b <= 80; b += CELL) for (const i of grid.get(cellOf(c.x + a, c.z + b)) || []) {
        const s = S[i]; if (s.kind || s.joint || s.up || s.half < 3 || done.has(i)) continue; done.add(i);
        for (const dir of s.w.one ? [1] : [1, -1]) {
          const fx = s.ux * dir, fz = s.uz * dir, mid = s.w.one ? 0 : s.half / 2, x0 = dir > 0 ? s.ax : s.ax + s.ux * s.L, z0 = dir > 0 ? s.az : s.az + s.uz * s.L;
          for (let t = 0; t < s.L; t++) { // where this lane is about to reach the first road running across
            const x = x0 + fx * t + fz * mid, z = z0 + fz * t - fx * mid, d = Math.hypot(c.x - x, c.z - z);
            if (d > 62 || (c.x - x) * fx + (c.z - z) * fz < 4 || crossing(x, z, fx, fz) < 3 || crossing(x + fx * 1.5, z + fz * 1.5, fx, fz) >= 3 || crossing(x - fx * 7, z - fz * 7, fx, fz) < 3) continue;
            found.push({ x, z, fx, fz, h: Math.atan2(fx, -fz), half: s.half, one: s.w.one, mid, d });
          }
        }
      }
      found.sort((a, b) => b.d - a.d); // outermost line of each lane wins
      const mine = []; for (const q of found) if (!mine.some(o => Math.cos(o.h - q.h) > .75 && Math.abs((o.x - q.x) * q.fz - (o.z - q.z) * q.fx) < 5)) mine.push(q);
      if (mine.length > 1) stops.push(...mine.filter(q => !stops.some(o => Math.cos(o.h - q.h) > .8 && Math.hypot(o.x - q.x, o.z - q.z) < 8)));
    }
    for (const q of stops) { // the two phases are shared out per junction: roads along the first approach, then the roads across it
      const lead = stops.find(o => o.ph !== undefined && Math.hypot(o.x - q.x, o.z - q.z) < 60); q.ph = lead ? (Math.abs(Math.sin(q.h - lead.h)) > .7 ? 1 - lead.ph : lead.ph) : 0;
      place: for (const sd of [1, -1]) for (let out = .7; out < 10; out += .7) { // pole on the left kerb, beside the stop line
        const o = (q.half + out) * sd - q.mid, x = q.x + q.fz * o, z = q.z - q.fx * o;
        if (near(x, z, flat).d > .45) { q.px = x; q.pz = z; break place } }
      if (q.px === undefined) continue;
      put(sigs, cellOf(q.x, q.z), q); put(poles, cellOf(q.px, q.pz, TILE), q);
    }
    R.stops = stops.length;
  }

  // The real 21G carriageways are not always exactly where the game has them, so a side road that ends on one can stick
  // out past the far kerb. Cut it back to the middle of the lane, unless another road carries on from there.
  function trimEnds() {
    const lat = (p, x, z) => (x - p.x) * Math.cos(p.h) + (z - p.z) * Math.sin(p.h);
    const ends = S.filter(s => !s.kind && !s.joint && !s.up && (s.start || s.last));
    for (const e of ends) for (const tail of [e.start && 0, e.last && 1]) {
      if (tail !== 0 && tail !== 1) continue; let s = e, a = tail;
      for (let n = 0; n < 3; n++) {
        const ex = s.ax + s.ux * s.L * a, ez = s.az + s.uz * s.L * a, ox = s.ax + s.ux * s.L * (1 - a), oz = s.az + s.uz * s.L * (1 - a), q = routePoint(ex, ez); if (q.d > 40 || Math.abs(q.y) > .3) break;
        const r = route[clamp(Math.round((q.s + 40) / 6), 0, route.length - 1)], x = lat(r, ex, ez), o = lat(r, ox, oz), b = lat(r, r.bx, r.bz), lim = x < o ? Math.min(0, b) : Math.max(0, b), past = x < o ? lim - x : x - lim;
        if (past < 1 || past > 30) break;
        const here = grid.get(cellOf(ex, ez)) || [];
        if (!n && here.map(i => S[i]).some(k => !k.kind && !k.joint && k.w !== s.w && [0, 1].some(t => Math.hypot(k.ax + k.ux * k.L * t - ex, k.az + k.uz * k.L * t - ez) < 1.5 && (lat(r, k.ax + k.ux * k.L * (1 - t), k.az + k.uz * k.L * (1 - t)) - x) * (x - o) > 2))) break;
        if (Math.abs(o - x) < .4 * s.L) break; // runs alongside 21G, does not end on it
        const run = Math.abs(o - x), cutBy = run < .1 ? s.L : Math.min(s.L, s.L * past / run), whole = cutBy > s.L - .5;
        if (!a) s.ax += s.ux * cutBy, s.az += s.uz * cutBy; s.L = Math.max(.01, s.L - cutBy); if (!whole) break;
        s.half = .01; const next = (grid.get(cellOf(ox, oz)) || []).map(i => S[i]).find(k => k.w === s.w && !k.joint && k !== s && Math.hypot(k.ax + k.ux * k.L * a - ox, k.az + k.uz * k.L * a - oz) < .5); if (!next) break; s = next; a ? s.last = s.cb = true : s.start = s.ca = true;
      }
    }
  }

  // ---------- clear the old scenery out of the new turnings ----------
  function* clearScenery() { // runs in small slices, so opening the game stays quick
    const onLine = new Set(); for (const p of route) for (const a of [-1, 0, 1]) for (const b of [-1, 0, 1]) onLine.add(cellOf(p.x + a * 320, p.z + b * 320, 320));
    const strip = new Set(), zone = new Set(); // strip: 12 m cells touching a new road; zone: 24 m cells where houses may stand
    for (const s of S) {
      if (s.kind || s.up || !onLine.has(cellOf(s.ax, s.az, 320))) continue;
      const r = s.half + 7, q = Math.ceil(r / 12);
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
      if (v === undefined) { let q = near(x, z, isNew).d < .9; if (!q) { q = near(x, z, flat); q = q.d < .9 && q.d < q.raw - .1 } memo.set(k, v = q) }
      if (!v) return false;
      const h = near(x, z, isRoute); return !h.s || h.d > 3 || (h.d > -.3 && Math.abs(h.s.y0) < .3) };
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
    const decks = new Set(); for (const s of S) if (s.up) for (let t = 0; t <= s.L; t += 6) for (const a of [-8, 0, 8]) for (const b of [-8, 0, 8]) decks.add(cellOf(s.ax + s.ux * t + a, s.az + s.uz * t + b, 8));
    const inDeck = (x, y, z) => { if (y < .9 || !decks.has(cellOf(x, z, 8))) return false; const h = near(x, z, isUp); return !!h.s && h.d < .5 && y > h.y - 1.2 && y < h.y + 3.2 };
    const onPlot = (x, z) => (plots.get(cellOf(x, z, 8)) || []).some(f => { const dx = x - f.x, dz = z - f.z; return Math.abs(dx * f.ax + dz * f.az) <= f.w * f.w && Math.abs(dx * f.bx + dz * f.bz) <= f.d * f.d });
    const bad = (x, z) => blocked(x, z) || onPlot(x, z), claim = (x, y, z) => { if (y > 2.6 && y < 60) taken.add(cellOf(x, z, 5)) };
    // buildings, so that no tree grows inside one with its crown hanging out of the wall
    const houses = new Map(), indoors = (x, z) => (houses.get(cellOf(x, z, 8)) || []).some(f => { const dx = x - f.x, dz = z - f.z, w = f.ax * f.ax + f.az * f.az, d = f.bx * f.bx + f.bz * f.bz; return Math.abs(dx * f.ax + dz * f.az) < w && Math.abs(dx * f.bx + dz * f.bz) < d });
    // 2: clear it all, and note where the remaining buildings stand
    for (const o of solids) { yield; for (let i = 0, m = o.instanceMatrix.array; i < m.length; i += 16) {
      if (inDeck(m[i + 12], m[i + 13], m[i + 14])) { m.fill(0, i, i + 12); o.instanceMatrix.needsUpdate = true; continue }
      const f = foot(o.geometry.boundingBox, m, i), wide = [Math.hypot(f.ax, f.az), Math.hypot(f.bx, f.bz)];
      if (f.h > 2.5 && Math.min(...wide) > 1.5 && Math.max(...wide) < 30 && f.y - f.h / 2 < 5) over(f, (x, z) => { const k = cellOf(x, z, 8); if (!houses.get(k)?.includes(f)) put(houses, k, f); return false });
      if (f.h < 4 && Math.max(...wide) < 30 && over(f, (x, z) => { if (!decks.has(cellOf(x, z, 8))) return false; const h = near(x, z, isUp); return !!h.s && h.d < .1 && f.y + f.h / 2 > h.y + .05 && f.y - f.h / 2 < h.y + 3.2 })) { m.fill(0, i, i + 12); o.instanceMatrix.needsUpdate = true; continue } // walls and stalls sticking up through a ramp
      if (!zone.has(cellOf(m[i + 12], m[i + 14], 24))) continue;
      const low = f.y - f.h / 2 < 5.5, long = Math.max(...wide) > 30;
      if (onPlot(f.x, f.z) || (low && f.y + f.h / 2 > .035 && (long ? blocked(f.x, f.z) : over(f, blocked)))) m.fill(0, i, i + 12), o.instanceMatrix.needsUpdate = true;
      else if (f.h > 2 && !long) over(f, (x, z) => { claim(x, f.y + f.h / 2, z); return false });
    } }
    for (const o of meshes) {
      yield; const g = o.geometry, p = g.attributes.position, a = p.array, ix = g.index?.array, N = ix ? ix.length : p.count; let cut = false;
      for (let i = 0; i + 2 < N; i += 3) {
        const A = (ix ? ix[i] : i) * 3, B = (ix ? ix[i + 1] : i + 1) * 3, C = (ix ? ix[i + 2] : i + 2) * 3;
        const top = Math.max(a[A + 1], a[B + 1], a[C + 1]), low = Math.min(a[A + 1], a[B + 1], a[C + 1]);
        const cut1 = top > .9 && inDeck((a[A] + a[B] + a[C]) / 3, (a[A + 1] + a[B + 1] + a[C + 1]) / 3, (a[A + 2] + a[B + 2] + a[C + 2]) / 3);
        if (!cut1 && (top < .035 || !zone.has(cellOf(a[A], a[A + 2], 24)))) continue;
        const mx = (a[A] + a[B] + a[C]) / 3, mz = (a[A + 2] + a[B + 2] + a[C + 2]) / 3, reach = Math.abs(a[A] - mx) + Math.abs(a[A + 2] - mz);
        let hit = cut1;
        if (!hit && reach < 60) {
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
    const mid = new Map(); // 1 m cells along the line between the two 21G carriageways
    route.forEach((p, i) => { const q = route[i + 1]; if (!q || Math.hypot(p.bx - p.x, p.bz - p.z) > 9.8) return;
      for (let t = 0; t < 1; t += .15) for (const a of [-.5, 0, .5]) for (const b of [-.5, 0, .5]) mid.set(cellOf1((p.x + p.bx) / 2 * (1 - t) + (q.x + q.bx) / 2 * t + a, (p.z + p.bz) / 2 * (1 - t) + (q.z + q.bz) / 2 * t + b), i) });
    const stands = new Set(), note = (x, z, top, low) => { const i = mid.get(cellOf1(x, z)); if (i !== undefined && top - route[i].y > .09 && low - route[i].y < 1.2) stands.add(i) };
    for (const o of solids) { yield; const b = o.geometry.boundingBox, H = (b.max.y - b.min.y) / 2; for (let i = 0, m = o.instanceMatrix.array; i < m.length; i += 16) { if (!mid.has(cellOf1(m[i + 12], m[i + 14])) || !(m[i + 1] || m[i + 5] || m[i + 9])) continue; const h = H * Math.hypot(m[i + 4], m[i + 5], m[i + 6]); note(m[i + 12], m[i + 14], m[i + 13] + h, m[i + 13] - h) } }
    for (const o of meshes) { if (o.geometry.index) continue; yield; const a = o.geometry.attributes.position.array; for (let i = 0; i < a.length; i += 9) if (mid.has(cellOf1(a[i], a[i + 2]))) note((a[i] + a[i + 3] + a[i + 6]) / 3, (a[i + 2] + a[i + 5] + a[i + 8]) / 3, Math.max(a[i + 1], a[i + 4], a[i + 7]), Math.min(a[i + 1], a[i + 4], a[i + 7])) }
    route.forEach((p, i) => p.open = !stands.has(i));
    R.block = blocked; R.noTree = (x, z, w = 8) => blocked(x, z) || indoors(x, z) || near(x, z, isUp).d < Math.max(4, w * .6); R.bare = (x, z) => bad(x, z) || near(x, z, isUp).d < 2; R.route = route; R.scenery = [solids, meshes]; yield* planDirections(); R.cleared = [...new Set([...plots.values()].flat())].length;
  }

  // ---------- signs ----------
  function legs(o) { // where a sign's posts stand: [x, z] of each
    const w = o.lines ? 8.6 : o.street ? 2.6 : o.big ? 5.2 : 3.6, fx = Math.sin(o.h), fz = -Math.cos(o.h);
    const out = o.lines ? (o.low ? w / 2 + .3 : -w / 2 + 1.1) : o.street ? .9 : o.big ? -.9 : .5, k = o.lines ? (o.low ? [-.42, .42] : [.46]) : o.street ? [0] : o.big ? [.304] : [-.38, .38];
    return k.map(q => [o.x + fz * (out + q * w), o.z - fx * (out + q * w)]) }
  const slot = (x, z, o) => { // false: no room here, a post would stand on a road
    o = { x, z, ...o }; const Y = o.y || 0;
    if (legs(o).some(p => near(p[0], p[1], s => Math.abs((s.y0 + s.y1) / 2 - Y) < 3).d < (Y > 1 ? .1 : .4))) return false;
    put(boards, cellOf(x, z, TILE), o); return true };
  function planSigns() {
    const sideOf = (s, t, dir) => { // left kerb of the road, for a driver heading along it (dir -1 = the other way)
      const ux = s.ux * dir, uz = s.uz * dir, o = s.half + 1.2; return [s.ax + s.ux * t + uz * o, s.az + s.uz * t - ux * o, Math.atan2(ux, -uz)] };
    const free = (x, z) => near(x, z).d > .6;
    const around = (x, z, r) => { const out = new Set(); for (let a = -r; a <= r; a += CELL) for (let b = -r; b <= r; b += CELL) for (const i of grid.get(cellOf(x + a, z + b)) || []) if (!S[i].kind && !S[i].joint && !S[i].up) out.add(S[i]); return out };
    R.places = D.places.filter(p => p[0] !== 'Surveillance cameras').map(([name, kind, x, z, ta]) => ({ name, kind, x: x / 10, z: z / 10, ta }));
    for (const p of R.places) {
      if (p.kind === 1) { // junction: a board on every approach
        const used = [];
        for (const s of around(p.x, p.z, 120)) for (const dir of s.w.one ? [1] : [1, -1]) {
          const [x, z, h] = sideOf(s, s.L / 2, dir), dx = p.x - x, dz = p.z - z, d = Math.hypot(dx, dz);
          if (d < 45 || d > 115 || (dx * Math.sin(h) - dz * Math.cos(h)) / d < .8 || used.some(u => Math.cos(u - h) > .7) || !free(x, z)) continue;
          if (slot(x, z, { h, text: p.name, sub: p.ta, big: true })) used.push(h);
        }
        p.shown = used.length;
      } else { // area or station: a board on the nearest road
        let best = null, bd = 320;
        for (const s of around(p.x, p.z, 280)) { const d = Math.hypot(s.ax - p.x, s.az - p.z); if (d < bd && s.L > 8 && !s.w.link) bd = d, best = s }
        if (!best) continue;
        for (const dir of best.w.one ? [1] : [1, -1]) { const [x, z, h] = sideOf(best, best.L * (dir > 0 ? .4 : .6), dir); if (free(x, z) && slot(x, z, { h, text: p.name + (p.kind === 2 ? ' Station' : ''), sub: p.ta, area: true })) p.shown = 1 }
      }
    }
    const last = new Map(); // street-name plates, one per road every 700 m
    for (const s of S) {
      if (s.kind || s.joint || s.up || s.half < 1 || !s.w.name || s.L < 8) continue;
      const near21 = (last.get(s.w.name) || []); if (near21.some(q => Math.hypot(q[0] - s.ax, q[1] - s.az) < 700)) continue;
      const [x, z, h] = sideOf(s, s.L / 2, 1); if (!free(x, z) || !slot(x, z, { h, text: s.w.name, street: true })) continue;
      near21.push([s.ax, s.az]); last.set(s.w.name, near21);
    }
    for (const m of R.mouths) { // on 21G itself: what the coming turning is
      if (!m.name || m.ramp) continue; // ramps have their own direction boards
      const q = G.Ue(m.s - 48, -9.4, 0), far = m.w.p.reduce((a, p) => { const e = routePoint(p[0], p[1]); return Math.abs(e.x + 1) > Math.abs(a) ? e.x + 1 : a }, 0);
      if (near(q.pos[0], q.pos[2]).d > .6 && Math.abs(q.pos[1]) < .3) slot(q.pos[0], q.pos[2], { h: q.yaw, text: (far < 0 ? '← ' : '') + m.name + (far < 0 ? '' : ' →'), big: true, turn: true });
    }
  }
  // Direction boards: before every fork around Kathipara, which way leads to the airport, Guindy, Vadapalani, ...
  // Found by searching the shortest drivable way (one-way streets included) from each destination backwards.
  function* planDirections() {
    const hub = R.places.find(p => p.name === 'Kathipara Junction'); if (!hub) return;
    const stop = n => { const t = G.stops.find(q => q[1] === n); if (!t) return null; const p = G.Ue(t[0], 0, 0).pos; return { x: p[0], z: p[2] } }, place = n => R.places.find(p => p.name === n);
    const goals = [['✈ Airport', stop('Chennai Airport Metro')], ['Tambaram', stop('Tambaram West Bus Stand')], ['Guindy', stop('Guindy Metro')], ['Anna Salai', place('Little Mount Junction')], ['Vadapalani', place('Vadapalani Signal')], ['Koyambedu', place('Koyambedu Interchange')], ['Porur', place('Porur Junction')]].filter(g => g[1]);
    if (goals[0]) R.places.push({ name: 'Chennai Airport', kind: 1, x: goals[0][1].x, z: goals[0][1].z, ta: '' });
    const id = p => Math.round(p[0] * 10) + ',' + Math.round(p[1] * 10), back = new Map(), next = new Map(); let c = 0;
    for (const w of ways) { // links between points, in the directions you may drive
      if (++c % 200 === 0) yield;
      const k = w.p.map(id);
      for (let i = 1; i < k.length; i++) { const L = w.cum[i] - w.cum[i - 1]; put(back, k[i], [k[i - 1], L]); put(next, k[i - 1], [k[i], L, w, i, 1]); if (!w.one) put(back, k[i - 1], [k[i], L]), put(next, k[i], [k[i - 1], L, w, i - 1, -1]) }
    }
    const far = [];
    for (const [, g] of goals) { // distance to this destination from everywhere
      const d = new Map(), heap = [], push = (v, k) => { let i = heap.push([v, k]) - 1; while (i) { const q = (i - 1) >> 1; if (heap[q][0] <= heap[i][0]) break; [heap[q], heap[i]] = [heap[i], heap[q]]; i = q } };
      const pop = () => { const t = heap[0], e = heap.pop(); if (heap.length) { heap[0] = e; for (let i = 0; ;) { let m = i; for (const q of [2 * i + 1, 2 * i + 2]) if (q < heap.length && heap[q][0] < heap[m][0]) m = q; if (m === i) break; [heap[m], heap[i]] = [heap[i], heap[m]]; i = m } } return t };
      for (const w of ways) if (Math.hypot(w.p[0][0] - g.x, w.p[0][1] - g.z) < w.L + 60) w.p.forEach(p => { if (Math.hypot(p[0] - g.x, p[1] - g.z) < 55) d.set(id(p), 0), push(0, id(p)) });
      let n = 0; while (heap.length) { const [v, k] = pop(); if (v > d.get(k)) continue; if (++n % 800 === 0) yield; for (const [q, L] of back.get(k) || []) if (v + L < (d.get(q) ?? 1e9)) d.set(q, v + L), push(v + L, q) }
      far.push(d);
    }
    const boardsAt = [];
    for (const w of ways) {
      if (Math.hypot(w.p[0][0] - hub.x, w.p[0][1] - hub.z) > 1500 + w.L) continue; yield;
      for (const dir of w.one ? [1] : [1, -1]) for (let i = dir > 0 ? 1 : w.p.length - 2; w.p[i]; i += dir) {
        const at = w.p[i], from = w.p[i - dir], k = id(at); if (Math.hypot(at[0] - hub.x, at[1] - hub.z) > 1500) continue;
        const seen = new Set(), opts = (next.get(k) || []).filter(o => o[0] !== id(from) && !seen.has(o[0]) && seen.add(o[0])); if (opts.length < 2) continue;
        const h = Math.atan2(at[0] - from[0], -(at[1] - from[1])), lines = [];
        for (const o of opts) { // look 25 m down each branch for its real direction
          let q = o[3], L = 0; const W = o[2]; while (W.p[q + o[4]] && L < 25) L += Math.abs(W.cum[q + o[4]] - W.cum[q]), q += o[4];
          o.turn = wrap(Math.atan2(W.p[q][0] - at[0], -(W.p[q][1] - at[1])) - h); o.to = [] }
        goals.forEach((g, n) => { let b = null, bd = 1e9; for (const o of opts) { const v = (far[n].get(o[0]) ?? 1e9) + o[1]; if (v < bd) bd = v, b = o } if (b && bd < 3e4 && Math.abs(b.turn) < 2.4) b.to.push([g[0], bd]) });
        const used = opts.filter(o => o.to.length); if (!used.length || (used.length === 1 && Math.abs(used[0].turn) < .35 && opts.length < 3)) continue;
        used.sort((a, b) => a.turn - b.turn); const mid = used.reduce((a, b) => Math.abs(b.turn) < Math.abs(a.turn) ? b : a);
        for (const o of used) { o.to.sort((a, b) => /Airport/.test(b[0]) - /Airport/.test(a[0]) || a[1] - b[1]); lines.push([o === mid && Math.abs(o.turn) < .5 ? '↑' : o.turn < 0 ? (o.turn < -.9 ? '←' : '↖') : o.turn > .9 ? '→' : '↗', o.to.slice(0, 3).map(t => t[0]).join(' · ')]) }
        // stand the board about 45 m before the fork, on the left
        const text = lines.map(l => l.join(' ')).join('|');
        for (const want of [45, 55, 37, 66, 29, 80, 22]) { // the first of these places where the post stands clear of every road
          let b = want, j = i - dir, len = Math.abs(w.cum[i] - w.cum[j]); while (len < b && w.p[j - dir]) j -= dir, len += Math.abs(w.cum[j + dir] - w.cum[j]);
          b = Math.min(b, len - 1); if (b < 10) break; const d = w.cum[i] - b * dir, [x0, z0, ux, uz, y] = posOn(w, d), fx = ux * dir, fz = uz * dir, H = Math.atan2(fx, -fz); let x, z, Y = y;
          if (w.gone.some(q => d >= q[0] - 1 && d <= q[1] + 1)) { // along 21G: beside the carriageway the game has
            const q = routePoint(x0, z0), along = Math.cos(q.h - H); if (Math.abs(along) < .7) continue; const e = G.Ue(q.s, along > 0 ? -9.2 : 9.6, 0, along < 0).pos; [x, Y, z] = e;
          } else { const o = w.half + (y > 1 ? -.3 : 1.2); x = x0 + fz * o; z = z0 - fx * o } // on a flyover the post is fixed to the wall
          if (boardsAt.some(q => Math.hypot(q[0] - x, q[1] - z) < 70 && Math.cos(q[2] - H) > .8 && Math.abs(q[4] - Y) < 3)) break;
          const cover = near(x, z, s => s.up && (s.y0 + s.y1) / 2 > Y + 3); if (!slot(x, z, { h: H, y: Y, lines, low: !!cover.s && cover.d < 7 })) continue;
          boardsAt.push([x, z, H, text, Y]); break;
        }
      }
    }
    R.directions = boardsAt;
  }
  function directionMesh(o, solid) {
    const n = o.lines.length, w = 8.6, h = .4 + n * 1.05, base = (o.y || 0) + (o.low ? 1.9 : 5.1), y = base + h / 2;
    const c = document.createElement('canvas'); c.width = 768; c.height = Math.round(768 * h / w); const g = c.getContext('2d'), W = c.width, H = c.height, row = (H - 30) / n;
    g.fillStyle = '#0a4f9e'; g.fillRect(0, 0, W, H); g.strokeStyle = '#fff'; g.lineWidth = 6; g.strokeRect(9, 9, W - 18, H - 18); g.fillStyle = '#fff'; g.textBaseline = 'middle';
    o.lines.forEach(([arrow, text], i) => { const v = 15 + row * (i + .5); g.textAlign = 'center'; g.font = '900 80px Arial,sans-serif'; g.fillText(arrow, 62, v); g.textAlign = 'left'; let size = 72; do g.font = `800 ${size}px Arial,sans-serif`; while (g.measureText(text).width > W - 140 && --size > 16); g.fillText(text, 116, v + 2); if (i) g.fillRect(24, 15 + row * i - 1, W - 48, 2) });
    const map = new G.Tex(c); map.colorSpace = G.srgb; const m = new G.Mesh(new G.Plane(w, h), new G.Basic({ map }));
    const fx = Math.sin(o.h), fz = -Math.cos(o.h), lx = fz, lz = -fx, out = o.low ? w / 2 + .3 : -w / 2 + 1.1, X = o.x + lx * out, Z = o.z + lz * out;
    m.position.set(X - fx * .08, y, Z - fz * .08); m.rotation.y = -o.h; solid.shape([X, y, Z], [w, h, .08], 0x5f6a72, -o.h);
    for (const [px, pz] of legs(o)) solid.shape([px, ((o.y || 0) + y) / 2, pz], [.24, y - (o.y || 0) + h * .8, .24], 0x59636b, -o.h);
    return m;
  }
  function signMesh(o, solid) {
    if (o.lines) return directionMesh(o, solid);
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
    for (const [px, pz] of legs(o)) solid.shape([px, (y - h / 2) / 2, pz], [.13, y - h / 2, .13], 0x59636b, -o.h);
    return m;
  }

  // ---------- signals: two phases, all junctions on one clock ----------
  const clock = () => (world?.time || 0) % 46;
  const light = ph => { const t = (clock() + ph * 23) % 46; return t < 19 ? 'green' : t < 22 ? 'amber' : 'red' };
  const lamps = [];
  let arrow = null; // a yellow arrow bobbing over the signal that applies to the bus
  function pointer(now) {
    if (!arrow) {
      const b = new G.Batch(); for (let i = 0; i < 4; i++) { const a = i * Math.PI / 2, c = a + Math.PI / 2; b.triangle([0, 0, 0], [Math.cos(a) * .55, 1.1, Math.sin(a) * .55], [Math.cos(c) * .55, 1.1, Math.sin(c) * .55], i & 1 ? 0xffc21a : 0xffd95e); b.triangle([0, 1.1, 0], [Math.cos(a) * .55, 1.1, Math.sin(a) * .55], [Math.cos(c) * .55, 1.1, Math.sin(c) * .55], 0xffe68a) }
      const g = new G.Group(); b.mesh(new G.Basic({ vertexColors: true, side: 2 }), g); arrow = g; G.scene.add(g);
    }
    const s = R.on && R.sigD < 90 ? R.sig : null; arrow.visible = !!s; if (s) arrow.position.set(s.x, 6.7 + Math.sin(now / 220) * .18, s.z), arrow.rotation.y = now / 600;
  }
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
      if (s.joint || s.up || s.w.link || s.half < 1) continue;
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
  const KERB = [0xf0c31d, 0x23272b], WALK = 0xb7b1a5;
  function clip(p, f, lo, hi) { // part of a polygon where lo <= f <= hi (f is linear between corners)
    for (const [lim, sg] of [[lo, 1], [hi, -1]]) {
      const P = [], F = [];
      for (let i = 0; i < p.length; i++) {
        const j = (i + 1) % p.length, a = (f[i] - lim) * sg, b = (f[j] - lim) * sg;
        if (a >= 0) P.push(p[i]), F.push(f[i]);
        if ((a >= 0) !== (b >= 0)) { const t = a / (a - b); P.push([p[i][0] + (p[j][0] - p[i][0]) * t, p[i][1] + (p[j][1] - p[i][1]) * t]); F.push(lim) }
      }
      p = P; f = F; if (p.length < 3) return null;
    }
    return [p, f];
  }
  function junction(bx, bz, road, solid) { // one 16 m square, sampled every 2 m
    const N = 8, st = 2, f = [], own = [];
    for (let i = 0; i <= N; i++) for (let j = 0; j <= N; j++) { const h = near(bx + i * st, bz + j * st, flat); f.push(h.s ? h.d : 99); own.push(!!h.s?.kind && h.d > h.raw - .05) }
    const poly = (b, p, y, col, uv) => { for (let i = 1; i + 1 < p.length; i++) b.triangle([p[0][0], y, p[0][1]], [p[i][0], y, p[i][1]], [p[i + 1][0], y, p[i + 1][1]], col, 0, uv ? [p[0], p[i], p[i + 1]].map(q => [(q[0] - uv[0]) / 4, (q[1] - uv[1]) / 4]) : undefined) };
    for (let i = 0; i < N; i++) for (let j = 0; j < N; j++) {
      const id = [i * (N + 1) + j, (i + 1) * (N + 1) + j, (i + 1) * (N + 1) + j + 1, i * (N + 1) + j + 1]; if (id.every(q => own[q])) continue; // plain 21G carriageway: the game has drawn it
      const x = bx + i * st, z = bz + j * st, P = [[x, z], [x + st, z], [x + st, z + st], [x, z + st]], F = id.map(q => f[q]), lo = Math.min(...F); if (lo > 1.9) continue;
      let a = clip(P, F, -99, 0);
      if (a) { const g = a[0].map(q => Math.min(99, near(q[0], q[1], r21).d)); if (Math.min(...g) < -.6) a = clip(a[0], g, -.6, 99) } // 21G keeps its own surface, lines and bus lane
      if (a) poly(road, a[0], .082, 0xffffff, [Math.floor(x / 4) * 4, Math.floor(z / 4) * 4]);
      const w = clip(P, F, 0, 1.9); if (!w) continue; poly(solid, w[0], .17, WALK);
      const e = w[0].filter((q, n) => w[1][n] === 0); // the kerb itself
      if (lo < 0 && e.length === 2) solid.quad([e[0][0], 0, e[0][1]], [e[1][0], 0, e[1][1]], [e[1][0], .17, e[1][1]], [e[0][0], .17, e[0][1]], KERB[Math.floor((e[0][0] + e[0][1]) / 3) & 1]);
    }
  }
  const STONE = 0xc9bfae, PALE = 0xe9e1cf;
  function deck(s, at, solid, road) { // one stretch of flyover: surface, side walls, underside, pillars
    if (s.pad) {
      const h = s.y0 + .075, n = 20, pt = (a, r, y) => [s.ax + Math.cos(a) * r, y, s.az + Math.sin(a) * r];
      for (let i = 0; i < n; i++) {
        const a = -i * PI2 / n, b = -(i + 1) * PI2 / n, m = (a + b) / 2, uv = q => [Math.cos(q) * s.half / 4, Math.sin(q) * s.half / 4], o = pt(m, s.half + .5, 0);
        road.triangle([s.ax, h, s.az], pt(a, s.half, h), pt(b, s.half, h), 0xffffff, 0, [[0, 0], uv(a), uv(b)]);
        if (near(o[0], o[2], q => q !== s && !q.kind && Math.abs((q.y0 + q.y1) / 2 - s.y0) < 1.5).d < .2) continue;
        const y = s.y0 < 2.7 ? -.15 : s.y0 - .95; solid.quad(pt(a, s.half + .2, y), pt(b, s.half + .2, y), pt(b, s.half + .2, h), pt(a, s.half + .2, h), STONE);
        solid.beam(pt(a, s.half + .13, s.y0 + .45), pt(b, s.half + .13, s.y0 + .45), .28, .95, PALE);
      }
      if (s.y0 >= 2.7) for (let i = 0; i < n; i++) solid.triangle([s.ax, s.y0 - .95, s.az], pt(i * PI2 / n, s.half, s.y0 - .95), pt((i + 1) * PI2 / n, s.half, s.y0 - .95), 0x9a9082);
      return;
    }
    const { L, half } = s, hi = Math.max(s.y0, s.y1), mid = (s.y0 + s.y1) / 2, e = half + .28;
    if (s.up) road.quad(at(0, -half, .07), at(0, half, .07), at(L, half, .07), at(L, -half, .07), 0xffffff, 0, [[-half / 4, 0], [half / 4, 0], [half / 4, L / 4], [-half / 4, L / 4]]);
    const P = s.pre, c = P ? P.ux * s.uz - P.uz * s.ux : 0; // the open wedge on the outside of a bend
    if (s.up && Math.abs(c) > .01) { const sd = c > 0 ? -1 : 1, v = (o, y) => [s.ax - P.uz * sd * o, s.y0 + y, s.az + P.ux * sd * o], u = o => [o[0] / 4, o[2] / 4], T = [at(0, 0, .07), v(half, .07), at(0, sd * half, .07)];
      road.triangle(...(sd > 0 ? T : [T[0], T[2], T[1]]), 0xffffff, 0, (sd > 0 ? T : [T[0], T[2], T[1]]).map(u)); solid.quad(v(e, -.95), at(0, sd * e, -.95), at(0, sd * e, -.02), v(e, -.02), STONE);
      const p = at(0, sd * (half + .13), 0); if (near(p[0], p[2], o => o.w !== s.w && !o.kind && Math.abs((o.y0 + o.y1) / 2 - p[1]) < 1.6).d > .12) solid.beam(v(half + .13, .45), at(0, sd * (half + .13), .45), .28, .95, PALE), solid.beam(v(half + .13, .97), at(0, sd * (half + .13), .97), .36, .1, Math.round(s.at / 11) & 1 ? 0xf0c31d : 0x23272b);
    }
    const low = t => { const p = at(t, 0, 0); return hi < 2.7 ? -.15 - p[1] : -.95 }; // ramps are solid down to the ground
    if (hi >= 2.7) solid.quad(at(0, e, -.95), at(0, -e, -.95), at(L, -e, -.95), at(L, e, -.95), 0x9a9082);
    for (const sd of [-1, 1]) {
      const b = at(L / 2, sd * (half + .8), 0);
      if (hi < 1.3 && near(b[0], b[2], o => o.w !== s.w && !o.up).d < .3) { // the foot of a ramp beside a road it joins: slope down to it, no wall in the road
        const g = t => { const y = s.y0 + (s.y1 - s.y0) * t / L, q = at(t, sd * (half + .3 + y * 2.5), 0); q[1] = .06; return q }; road.quad(at(0, sd * half, .07), g(0), g(L), at(L, sd * half, .07), 0xffffff, 0, [[0, 0], [.3, 0], [.3, L / 4], [0, L / 4]]); continue;
      }
      solid.quad(at(0, sd * e, low(0)), at(L, sd * e, low(L)), at(L, sd * e, -.02), at(0, sd * e, -.02), STONE);
      if (!s.up) continue;
      const n = Math.ceil(L / 1.5), open = t => { const p = at(t, sd * (half + .13), 0); return near(p[0], p[2], o => o.w !== s.w && !o.kind && Math.abs((o.y0 + o.y1) / 2 - p[1]) < 1.6).d < .12 }; // another deck runs on here
      for (let i = 0, from = -1; i <= n; i++) {
        const shut = i < n && !open((i + .5) * L / n); if (shut && from < 0) from = i; if (shut || from < 0) continue;
        const a = from * L / n, b = i * L / n; from = -1;
        solid.beam(at(a, sd * (half + .13), .45), at(b, sd * (half + .13), .45), .28, .95, PALE);
        solid.beam(at(a, sd * (half + .13), .97), at(b, sd * (half + .13), .97), .36, .1, Math.round(s.at / 11) & 1 ? 0xf0c31d : 0x23272b);
        solid.quad(at(a, sd * (half - .34), .1), at(a, sd * (half - .2), .1), at(b, sd * (half - .2), .1), at(b, sd * (half - .34), .1), 0xe9e6da);
      }
    }
    if (s.up && Math.round(s.at / 11) % 2 === 0) solid.quad(at(1, -.08, .1), at(1, .08, .1), at(Math.min(L, 5), .08, .1), at(Math.min(L, 5), -.08, .1), 0xf3f0e2);
    if (hi >= 2.7 && Math.floor(s.at / 32) !== Math.floor((s.at + L) / 32)) { // a pillar every 32 m, but never on a road below
      const c = at(L / 2, 0, 0), g = near(c[0], c[2], o => (o.y0 + o.y1) / 2 < mid - 2);
      if (!g.s || g.d > 1.3) solid.shape([c[0], (c[1] - .95) / 2 - .1, c[2]], [1.7, c[1] - .95, 1.7], STONE, 0, 'column'), solid.beam(at(L / 2, -half * .8, -1.35), at(L / 2, half * .8, -1.35), 1.5, .8, STONE);
    }
  }
  function buildTile(k, ti, tj) {
    const segs = tiles.get(k) || [], signs = boards.get(k) || [], g = new G.Group(), own = [];
    const road = new G.Batch((_, u, v) => [u, v]), solid = new G.Batch(), face = new G.Batch((_, u, v) => [u, v]), green = new G.Batch((_, u, v) => [u, v]), bulbs = lamps.map(() => new G.Batch());
    const r = rnd(k * 7 | 0), LOW = C21.s.gfx === 'vlow';
    for (let a = 0; a < 4; a++) for (let b = 0; b < 4; b++) { // ground, only around the new roads
      const x = (ti + a / 4) * TILE, z = (tj + b / 4) * TILE, c = routePoint(x + 20, z + 20);
      if (c.d < 75 && (Math.abs(c.y) > .1 || near(x + 20, z + 20, isNew).d > 45)) continue; // the game has its own ground along 21G
      solid.quad([x, -.2, z], [x, -.2, z + 40], [x + 40, -.2, z + 40], [x + 40, -.2, z], 0xb3a384);
    }
    for (let a = 0; a < 10; a++) for (let b = 0; b < 10; b++) { const x = ti * TILE + a * 16, z = tj * TILE + b * 16; if (inZone(x + 8, z + 8)) junction(x, z, road, solid) }
    for (const s of segs) {
      const { ax, az, ux, uz, L, half } = s, y = .065 + (s.w.i % 4) * .003, nx = -uz, nz = ux; // n = right-hand side
      const at = (t, o, yy = y) => [ax + ux * t + nx * o, yy + s.y0 + (s.y1 - s.y0) * t / L, az + uz * t + nz * o];
      if (s.y0 > .3 || s.y1 > .3) { if (half > 1) deck(s, at, solid, road); if (s.up || half < 1) continue }
      const flat = (t0, t1, o0, o1, yy, col, bt = road) => bt.quad(at(t0, o0, yy), at(t0, o1, yy), at(t1, o1, yy), at(t1, o0, yy), col, 0, [[o0 / 4, t0 / 4], [o1 / 4, t0 / 4], [o1 / 4, t1 / 4], [o0 / 4, t1 / 4]]);
      const inJ = t => inZone(ax + ux * t, az + uz * t); if (half < 1) continue; // trimmed away
      const zoned = t => [-half, 0, half].every(o => { const p = at(t, o); return inZone(p[0], p[2]) }), whole = s.y0 + s.y1 > .1;
      if (!s.joint || whole) for (let t = 0, from = 0, z0 = zoned(0); t < L; t += 4) { // junction squares draw the rest
        const e = Math.min(L, t + 4), z1 = zoned(e), skip = !whole && z0 && z1; z0 = z1;
        if (skip) { if (from < t) flat(from, t, -half, half, y, 0xffffff); from = e } else if (e >= L) flat(from, L, -half, half, y, 0xffffff);
      }
      if ((s.first || s.last) && !s.joint && !(zoned(s.last ? L : 0) && zoned(0))) for (const e of s.last && s.first ? [0, L] : [s.last ? L : 0]) for (let i = 0; i < 8; i++) { // round the joints
        const p = a => [ax + ux * e + Math.cos(a) * half, y - .002, az + uz * e + Math.sin(a) * half], c = at(e, 0, y - .002);
        road.triangle(c, p(-i * Math.PI / 4), p(-(i + 1) * Math.PI / 4), 0xffffff, 0, [[0, 0], [half / 4, 0], [half / 4, half / 4]]);
      }
      if (s.joint) continue;
      const P = s.pre; if (P && P.half === half && !s.y0) { // the footpath round the outside of a bend
        const c = P.ux * uz - P.uz * ux, sd = c > 0 ? -1 : 1, v = (o, yy) => [ax - P.uz * sd * o, yy, az + P.ux * sd * o], q = at(0, sd * (half + 1)); // where the piece before ends
        if (Math.abs(c) > .02 && !inZone(q[0], q[2]) && near(q[0], q[2], o => o.w !== s.w && !o.up).d > .6) solid.quad(v(half, .17), v(half + 1.9, .17), at(0, sd * (half + 1.9), .17), at(0, sd * half, .17), WALK), solid.quad(v(half, 0), at(0, sd * half, 0), at(0, sd * half, .17), v(half, .17), KERB[Math.round(s.at / 4) >> 1 & 1]);
      }
      const other = q => q.w !== s.w && !q.up, rest = q => q !== s && !q.up;
      for (let t = 0; t < L - .5; t += 4) {
        const e = Math.min(L, t + 4), m = (t + e) / 2, c = at(m, 0), n = Math.round((s.at + t) / 4);
        if (n % 2 === 0 && crossing(c[0], c[2], ux, uz) > 5 && near(c[0], c[2], other).d > -2) flat(t, e, -.08, .08, .11, 0xf3f0e2, solid);
        for (const sd of [-1, 1]) {
          const kerb = q => { const a = at(q, sd * half), b = at(q, sd * (half + 1.9)); if (inZone(a[0], a[2]) && inZone(b[0], b[2])) return 0; if (near((a[0] + b[0]) / 2, (a[2] + b[2]) / 2, other).d < .6) return 1; const c = at(q, sd * (half + .2)); return near(c[0], c[2], rest).d < 0 ? -1 : 2 }; // 0: drawn by a junction square, -1: lies on a road, 1: road runs on into the next one, 2: kerb
          const k = [kerb(t + .05), kerb(m), kerb(e - .05)], cut = k.some(q => q !== k[0]) ? 8 : 1;
          for (let c = 0; c < cut; c++) {
            const t0 = t + (e - t) * c / cut, t1 = t + (e - t) * (c + 1) / cut, ks = cut > 1 ? [t0 + .02, (t0 + t1) / 2, t1 - .02].map(kerb) : k, what = Math.min(...ks) < 0 ? 0 : Math.max(...ks); if (!what) continue;
            if (what < 2) { flat(t0, t1, sd > 0 ? half : -half - 1.6, sd > 0 ? half + 1.6 : -half, y - .012, 0xffffff); continue }
            flat(t0, e, sd * (half - .32), sd * (half - .2), .11, 0xe9e6da, solid);
            const o0 = sd * half, o1 = sd * (half + 1.9);
            solid.quad(at(t0, o0, 0), at(t1, o0, 0), at(t1, o0, .17), at(t0, o0, .17), KERB[n >> 1 & 1]);
            flat(t0, e, o0, o1, .17, WALK, solid);
          }
        }
      }
      for (const sd of [-1, 1]) {
        for (let t = 6 + r() * 14; t < L; t += (LOW ? 40 : 17) + r() * 22) {
          const p = at(t, sd * (half + 1.3), .15), h = near(p[0], p[2]); if (h.d < .8 || near(p[0], p[2], isUp).d < 5.5) continue; if (near(p[0], p[2]).d > 1.85 || p[1] > .35) p[1] = -.2; // past the footpath, and beside a ramp, the ground is lower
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
    for (const { x, z, px, pz, fx, fz, h, ph, half, one, mid } of poles.get(k) || []) {
      const head = (hx, hy, hz, q) => {
        solid.shape([hx, hy, hz], [.62 * q, 1.75 * q, .3], 0x101418, -h); solid.shape([hx + fx * .17, hy, hz + fz * .17], [.86 * q, 2 * q, .05], 0xf0c31d, -h);
        ['red', 'amber', 'green'].forEach((c, i) => bulbs[ph * 3 + i].shape([hx - fx * .2, hy + (.54 - i * .54) * q, hz - fz * .2], [.42 * q, .42 * q, .12], 0xffffff, -h)) };
      solid.shape([px, 3, pz], [.18, 6, .18], 0x30383e); head(px, 2.9, pz, .85);
      solid.beam([px, 5.95, pz], [x, 5.95, z], .13, .13, 0x30383e); head(x, 5.3, z, 1);
      const st = b => [x + fz * b, .11, z - fx * b]; // stop line across our lanes only
      solid.beam(st(one ? -half + .3 : -half / 2 + .2), st(one ? half - .3 : half / 2 - .3), .45, .02, 0xf5f3ea);
    }
    for (const o of signs) { const m = signMesh(o, solid); own.push(m.material.map, m.material); g.add(m) }
    const rm = road.mesh(asphalt, g); rm?.layers.set(1);
    for (const [b, m] of [[solid, G.solid], [face, wall], [green, G.leaves], ...bulbs.map((b, i) => [b, lamps[i].m])]) b.mesh(m, g);
    g.traverse(o => { if (o.geometry) own.push(o.geometry); if (o.isMesh && o !== rm && !o.material.isMeshBasicMaterial) o.receiveShadow = true });
    G.scene.add(g); live.set(k, { g, own });
  }
  const plain = new Map(); // squares without roads still need ground when seen from a road next to them (but not the sea beyond Marina)
  function bare(i, j) {
    const k = key(i, j); let v = plain.get(k); if (v !== undefined) return v; v = false;
    for (let a = -1; a <= 1 && !v; a++) for (let b = -1; b <= 1; b++) if (tiles.has(key(i + a, j + b))) v = true;
    if (v) { const p = routePoint((i + .5) * TILE, (j + .5) * TILE); v = p.d > 150 && (p.x > 0 || p.s > 7200) }
    plain.set(k, v); return v;
  }
  function stream() {
    const { x, z } = G.bus.position, far = Math.min(330, (G.climate.quality?.range || 346) * (R.on ? 1 : .72)), ti = Math.floor(x / TILE), tj = Math.floor(z / TILE), m = Math.ceil(far / TILE);
    let best = null, bd = 1e9;
    for (let a = -m; a <= m; a++) for (let b = -m; b <= m; b++) {
      const k = key(ti + a, tj + b); if (live.has(k) || !(tiles.has(k) || boards.has(k) || poles.has(k) || bare(ti + a, tj + b))) continue;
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
  const posOn = (w, d) => { let i = 1; while (i < w.cum.length - 1 && w.cum[i] < d) i++; const [ax, az] = w.p[i - 1], [bx, bz] = w.p[i], L = w.cum[i] - w.cum[i - 1] || 1, t = (d - w.cum[i - 1]) / L; return [ax + (bx - ax) * t, az + (bz - az) * t, (bx - ax) / L, (bz - az) / L, w.h ? w.h[i - 1] + (w.h[i] - w.h[i - 1]) * t : 0, w.h ? (w.h[i] - w.h[i - 1]) / L : 0] };
  function place(c) {
    const [x, z, ux, uz, y, up] = posOn(c.w, c.d), fx = ux * c.dir, fz = uz * c.dir, o = c.w.one ? c.lane * c.w.half * .48 : -c.w.half * (.5 - .14 * c.lane); // lane -1 = left, 1 = right
    c.tx = x - fz * o; c.tz = z + fx * o; c.th = Math.atan2(fx, -fz); c.ty = y; c.up = up * c.dir;
  }
  function spawn(c) {
    const b = G.bus.position, a = Math.random() * PI2, q = 95 + Math.random() * 190, near21 = (tiles.get(cellOf(b.x + Math.cos(a) * q, b.z + Math.sin(a) * q, TILE)) || []).filter(s => !s.joint && s.half > 1);
    if (!near21.length) return false;
    const s = near21[Math.random() * near21.length | 0]; if (Math.hypot(s.ax - b.x, s.az - b.z) < 85) return false;
    Object.assign(c, { w: s.w, d: s.at + s.L / 2, dir: s.w.one || Math.random() < .5 ? 1 : -1, lane: Math.random() < .5 ? -1 : 1, plan: [], side: 0, v: 7, stuck: 0, idle: 0, err: 0, bend: 0, free: 0, cruise: 8 + Math.random() * 6 });
    c.home = c.lane; place(c); if (cars.some(k => k !== c && k.g.visible && Math.hypot(k.x - c.tx, k.z - c.tz) < 11)) return false;
    c.x = c.tx; c.z = c.tz; c.h = c.th; c.y = c.ty; c.tip = 0; return c.g.visible = true;
  }
  function choose(w, dir) { // the way to take at the end of this one, and how far it turns (> 0 = right)
    const p = dir > 0 ? w.p.at(-1) : w.p[0], opts = [], back = posOn(w, dir > 0 ? Math.max(0, w.L - 10) : Math.min(w.L, 10)), h = Math.atan2(p[0] - back[0], back[1] - p[1]);
    for (const [q, i] of nodes.get(Math.round(p[0] * 10) + ',' + Math.round(p[1] * 10)) || []) for (const d of q.one ? [1] : [1, -1]) {
      if (q === w || !q.p[i + d]) continue; const on = posOn(q, clamp(q.cum[i] + 10 * d, 0, q.L)); opts.push({ w: q, d: q.cum[i], dir: d, L: d > 0 ? q.L - q.cum[i] : q.cum[i], turn: wrap(Math.atan2(on[0] - p[0], p[1] - on[1]) - h) }) }
    const fair = opts.filter(o => Math.abs(o.turn) < 2.4), l = fair.length ? fair : opts; return l[Math.random() * l.length | 0];
  }
  function lookAhead(c, dt) {
    const need = 7 * (c.v + 3.5); let left = c.dir > 0 ? c.w.L - c.d : c.d, last = c, turn = 0, at = 0;
    for (const q of c.plan) { if (!turn && Math.abs(q.turn) > .5) turn = Math.sign(q.turn), at = left; left += q.L; last = q }
    while (!turn && left < need && c.plan.length < 9) { const q = choose(last.w, last.dir); if (!q) break; c.plan.push(q); if (Math.abs(q.turn) > .5) turn = Math.sign(q.turn), at = left; left += q.L; last = q }
    c.side = turn && at < need ? turn : c.turning > 0 ? c.side : 0; c.turning = Math.max(0, (c.turning || 0) - dt); // keep it flashing until round the corner
    const want = turn && at < need * .6 ? turn : c.side || c.home; c.lane += clamp(want - c.lane, -.7 * dt, .7 * dt);
  }
  function turnOff(c) { // end of this piece of road
    const q = c.plan.shift() || choose(c.w, c.dir); if (!q) return false; c.w = q.w; c.dir = q.dir; c.d = q.d; if (Math.abs(q.turn) > .5) c.side = Math.sign(q.turn), c.turning = 1.6; return true;
  }
  function drive(dt) {
    const b = G.bus.position, want = R.on || routePoint(b.x, b.z).d > 0 ? Math.round((R.on ? 22 : 8) * (C21.s.traffic ?? 1)) : 0;
    while (cars.length < Math.min(want, MAXC)) { // reuse the game's own vehicle models
      const src = G.ho[(cars.length * 7 + 3) % 36], m = G.It.cars[(cars.length * 7 + 3) % 36], g = src.g.clone(true); g.visible = false;
      g.traverse(o => { if (o.name === 'shade21') o.removeFromParent() });
      const sh = new G.Mesh(shade.geo, shade.mat); sh.scale.set(m.w * 1.25, 1, m.len * 1.12); sh.position.y = .05; g.add(sh);
      G.scene.add(g); cars.push({ g, len: m.len, wide: m.w, kind: m.kind, x: 1e6, z: 1e6, brakes: g.children[src.g.children.indexOf(src.brakes)], blink: g.children[src.g.children.indexOf(src.blink)] });
    }
    const near21 = world && routePoint(b.x, b.z).d < 260, H = R.on ? R.h : -G.bus.rotation.y, busPts = [-4.3, 0, 4.3].map(k => [b.x + Math.sin(H) * k, b.z - Math.cos(H) * k]);
    cars.forEach((c, i) => {
      if (i >= want) { c.g.visible = false; c.x = 1e6; return }
      if (!c.g.visible) { if (Math.random() < .3) spawn(c); if (!c.g.visible) { c.x = 1e6; return } }
      const fx = Math.sin(c.h), fz = -Math.cos(c.h); let gap = 60, lead = 99, who = 0;
      if (Math.abs(b.y - c.y) < 2) for (const [px, pz] of busPts) { const f = (px - c.x) * fx + (pz - c.z) * fz, l = Math.abs((pz - c.z) * fx - (px - c.x) * fz); if (f > 0 && l < 2 + c.wide / 2 && f - c.len / 2 - 1.8 < gap) gap = f - c.len / 2 - 1.8, lead = 0, who = 1 }
      const far = Math.hypot(c.x - b.x, c.z - b.z);
      for (const k of cars) {
        if (k === c || !k.g.visible || Math.abs(k.y - c.y) > 2) continue;
        const same = Math.cos(k.h - c.h) > .7; if (c.free > 0 && !same) continue; // when freeing a jam, only squeeze past crossing cars
        if (far > 45 && Math.abs(k.x - c.x) < 2 && Math.abs(k.z - c.z) < 2) { c.g.visible = false; return }
        const f = (k.x - c.x) * fx + (k.z - c.z) * fz, l = Math.abs((k.z - c.z) * fx - (k.x - c.x) * fz);
        if (f > 0 && f < 45 && l < (c.wide + k.wide) / 2 + .3 && Math.cos(k.h - c.h) > -.3) { const q = f - (c.len + k.len) / 2; if (q < gap) gap = q, lead = k.v * Math.max(0, Math.cos(k.h - c.h)), who = 2 }
      }
      if (c.y < 1.5) for (let q = 0; q < 54; q += 18) for (const s of sigs.get(cellOf(c.x + fx * q, c.z + fz * q)) || []) {
        if (Math.cos(s.h - c.h) < .8) continue; const ph = light(s.ph); if (ph === 'green') continue;
        const f = (s.x - c.x) * fx + (s.z - c.z) * fz - 1 - c.len / 2, l = Math.abs((s.z - c.z) * fx - (s.x - c.x) * fz);
        if (l < s.half + 1.5 && f > -1.5 && f < gap && (ph === 'red' || f > c.v * 1.6)) gap = f, lead = 0, who = 3;
      }
      if (near21 && far < 200 && c.y < 1.5) { // 21G ahead: wait for a gap in its traffic
        const at = (q, out) => near(c.x + fx * q, c.z + fz * q, isRoute).d < out;
        if (!at(0, 1)) for (let q = c.len / 2 + 1; q < c.len / 2 + 13; q += 3) if (at(q, .3)) {
          const X = c.x + fx * (q + 5), Z = c.z + fz * (q + 5); let busy = R.on && Math.hypot(R.x - X, R.z - Z) < 17;
          for (let i = 0; i < G.ho.length && !busy; i++) { const g = G.ho[i].g; if (!g.visible) continue; const dx = X - g.position.x, dz = Z - g.position.z, d = Math.hypot(dx, dz); busy = d < 11 || (d < 34 && world.cars[i].v > 1 && -dx * Math.sin(g.rotation.y) - dz * Math.cos(g.rotation.y) > 0) }
          const f = q - c.len / 2 - 1.5; if (busy && f < gap) gap = f, lead = 0, who = 4;
          break;
        }
      }
      const target = Math.min(c.cruise, Math.sqrt(lead * lead * (lead < 90 ? 1 : 0) + 5 * Math.max(0, gap - 2.2)), 3.2 + 11 * Math.max(0, Math.cos((c.err || 0) * 2.2)));
      c.brake = target < c.v - .3 || target < .3; c.v = clamp(target, c.v - 6 * dt, c.v + 2.2 * dt);
      c.stuck = c.v < .3 && who === 2 ? c.stuck + dt : 0; c.idle = c.v < .3 ? (c.idle || 0) + dt : 0; if (c.idle > (who === 4 ? 14 : 40) && far > (who === 4 ? 35 : 60)) { c.g.visible = false; return } if (c.stuck > 5) c.free = 3; c.free -= dt; // break gridlock
      // steer like a real vehicle: aim at a point further along the lane; the back wheels only ever roll forwards
      const base = c.len * .28, look = 3 + c.len * .55 + c.v * .55; let rx = c.x - fx * base, rz = c.z - fz * base;
      lookAhead(c, dt); place(c);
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
      c.y += (c.ty - c.up * look * .6 - c.y) * (1 - Math.exp(-5 * dt)); c.tip += (Math.atan(c.up) - c.tip) * (1 - Math.exp(-4 * dt)); // the aim point is ahead, so take the height back to the car
      c.g.position.set(c.x, Math.max(0, c.y) + .08, c.z); c.g.rotation.set(c.tip, -c.h, 0, 'YXZ'); if (c.brakes) c.brakes.visible = c.brake; if (c.blink) c.blink.visible = !!c.side && performance.now() % 620 < 310, c.blink.scale.x = c.side || 1;
    });
  }

  // ---------- driving off the route ----------
  function tryEnter(n, side) { // called when the bus presses against the edge of the 21G carriageway
    if (R.on || n.duty || n.eve || n.hold || n.rush || !G || n.yaw * side < .004) return false;
    const lead = n.x + Math.sin(n.yaw) * 5.6 + side * 1.9; if (lead > -8.05 && lead < .1) return false; // still inside our own carriageway
    const q = G.Ue(n.s, n.x, 0), h = q.yaw + n.yaw, fx = Math.sin(h), fz = -Math.cos(h), y = R.y; R.y = q.pos[1];
    const open = near(q.pos[0] + fx * 5.6 - fz * side * 1.9, q.pos[2] + fz * 5.6 + fx * side * 1.9, level).d < -.25; R.y = y; if (!open) return false;
    Object.assign(R, { on: true, x: q.pos[0], z: q.pos[2], y: q.pos[1], h, since: 0, good: null, lost: 0, over: 9 }); n.cool = Math.max(n.cool, .2); n.guide = false;
    return true;
  }
  function leave(n, q) { // lined up with 21G again: hand the bus back to the normal game
    R.on = false; n.s = q.s; n.x = q.x; n.yaw = wrap(R.h - q.h);
    const k = G.stops.findIndex(p => p[0] > q.s - 10); n.next = k < 0 ? G.stops.length - 1 : k;
  }
  function approach(name) { // a stretch of road leading to this junction, about 85 m before it
    const p = R.places.find(p => p.name === name); let b = null, bd = 1e9;
    for (const s of S) { if (s.kind || s.joint || s.up || s.w.link || s.half < 3.4) continue; const dx = p.x - s.ax, dz = p.z - s.az, d = Math.hypot(dx, dz), e = Math.abs(d - 85) + (name !== 'Vadapalani Signal' || /Arcot/.test(s.w.name) ? 0 : 200); if (d > 50 && (dx * s.ux + dz * s.uz) / d > .93 && e < bd) bd = e, b = s }
    if (!b) return null; const o = b.w.one ? 0 : b.half / 2; return [b.ax + b.uz * o, b.az - b.ux * o, Math.atan2(b.ux, -b.uz)];
  }
  function freeRide() { // new drive that begins just before the junction chosen on the main screen
    R.pending = approach(C21.s.from21) || approach('Vadapalani Signal'); n0 = null; C21trip.begin();
    document.getElementById('start').click();
  }
  function go(x, z, h, y = .06) { Object.assign(R, { on: true, x, z, h, y, since: 0, good: null, lost: 0, over: 9 }); if (n0) n0.v = 0 }

  function step(n, e, t, w) {
    world = w; if (n !== n0) { n0 = n; R.on = false; if (R.pending && !n.duty && !n.eve) go(...R.pending); R.pending = null }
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
    // the bus stays on the road: nose, middle and tail are pushed back over the kerb line, and a move that would still
    // leave the road becomes a slide along it. Kerbs never stop the bus, but nothing gets past them either
    const move = Math.sign(n.v), was = R.over ?? 9; let touch = false;
    const wall = R.y > 1, tyres = wall ? [5.2, 0, -5.2] : [3.2, 0, -3.3], side = wall ? 1.26 : 1.18; // on the ground only wheels meet the kerb; a flyover's wall stops the whole body
    const over = () => { let m = -9; for (const k of tyres) { const q = near(R.x + Math.sin(R.h) * k, R.z - Math.cos(R.h) * k, level); m = Math.max(m, q.s ? q.d + side : 9) } return m };
    for (let pass = 0; pass < (Math.abs(n.v) > 6 ? 3 : 1); pass++) { // firmer at speed, gentle when manoeuvring
      const fx = Math.sin(R.h), fz = -Math.cos(R.h); let turn = 0, mx = 0, mz = 0, any = false;
      for (const k of tyres) {
        const px = R.x + fx * k, pz = R.z + fz * k, q = near(px, pz, level), d = q.s && q.d < 2.5 ? q.d + side : 0;
        if (d <= .001) continue;
        const L = Math.hypot(q.px - px, q.pz - pz) || 1, cx = (q.px - px) / L * d, cz = (q.pz - pz) / L * d;
        mx += cx * .5; mz += cz * .5; turn += (cz * fx - cx * fz) * k / 21; any = true;
        if (n.v && k * move > 0 && (cx * fx + cz * fz) * move < -.75 * d) n.v = clamp(n.v, -1, 1); // nose against the edge: crawl, so it can still pivot round
      }
      if (!any) break;
      const L = Math.hypot(mx, mz), k = L > .4 ? .4 / L : 1; R.x += mx * k; R.z += mz * k; R.h = wrap(R.h + clamp(turn, -.03, .03)); touch = true;
    }
    const slack = R.y > 1 ? .95 : 1.7; let now = over(); // a long bus may swing its corners over a kerb a little, not over a flyover's wall
    if (now > slack && now > was + .002) {
      const q = near(ox + Math.sin(oh) * 4.6 * move, oz - Math.cos(oh) * 4.6 * move, level), g = q.s; R.x = ox; R.z = oz; R.h = oh;
      if (g) {
        const c = Math.sin(oh) * g.ux - Math.cos(oh) * g.uz, sg = Math.sign(c) || 1, to = Math.atan2(g.ux * sg, -g.uz * sg), m = Math.abs(c) * n.v * t; // along the road
        R.h = wrap(oh + clamp(wrap(to - oh), -.025, .025)); R.x += Math.sin(to) * m; R.z -= Math.cos(to) * m; now = over();
        if (now > slack && now > was + .002) R.x = ox, R.z = oz, R.h = oh, now = was, n.v = clamp(n.v, -1.5, 1.5);
      }
    }
    R.over = now; const fx = Math.sin(R.h), fz = -Math.cos(R.h);
    if (touch) { window.C21scrape?.(n.v); if (!n.cool) n.hits++, n.cool = 1 }
    // other vehicles
    const hitCar = (cx, cz, ch, len, wide) => C21touch(R.x, R.z, R.h, cx, cz, ch, len, wide) ? ((cx - R.x) * fx + (cz - R.z) * fz || 1) : 0; // > 0: it is in front
    const crash = k => { if (C21crash(w, n)) w.collisions++; w.flash = 1.3; w.warning = 'Collision'; if (k * move > 0) n.v = clamp(n.v, -2.5, 2.5) };
    for (const c of cars) if (c.g.visible && Math.abs(c.y - R.y) < 2 && Math.hypot(c.x - R.x, c.z - R.z) < 14) { const k = hitCar(c.x, c.z, c.h, c.len, c.wide); if (k) crash(k), c.v = 0, [c.x, c.z] = C21push(R.x, R.z, R.h, c.x, c.z, c.h, c.len, c.wide) }
    if (near21) G.ho.forEach(({ g }, i) => { const m = w.cars[i], p = g.position; if (!g.visible || m.hidden || Math.abs(p.y - R.y) > 2 || Math.hypot(p.x - R.x, p.z - R.z) > 14) return;
      const k = hitCar(p.x, p.z, -g.rotation.y, m.len, m.w); if (!k) return; crash(k); m.v = 0;
      const [x, z] = C21push(R.x, R.z, R.h, p.x, p.z, -g.rotation.y, m.len, m.w), a = routePoint(p.x, p.z).h, dx = x - p.x, dz = z - p.z; p.x = x; p.z = z; m.s += dx * Math.sin(a) - dz * Math.cos(a); m.x += dx * Math.cos(a) + dz * Math.sin(a) });
    redLight(n, w, fx, fz);
    // which road, how high, and are we back on 21G?
    const q = near(R.x, R.z, level), sg = q.s;
    if (sg && q.d < -1) R.good = [R.x, R.z, R.h, R.y], R.lost = 0;
    else if ((!sg || q.d > 1.5) && R.good && (R.lost = (R.lost || 0) + t) > .6) { [R.x, R.z, R.h, R.y] = R.good; n.v = n.acc = 0; R.lost = 0 } // never stay off the road: back to where it was last on one
    R.y = s(R.y, sg ? q.top + (sg.kind ? 0 : .06) : R.y, 14);
    const rise = sg ? (sg.y1 - sg.y0) / sg.L * (sg.ux * fx + sg.uz * fz) : 0; R.tip = s(R.tip || 0, Math.atan(rise), 5);
    if (sg?.kind && q.d < 0) R.road = 'Tambaram route'; else if (sg?.w && !sg.joint) R.road = sg.w.name || nameNear(R.x, R.z) || R.road;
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
    const g = { ...n, s: p.s, x: p.d < 14 && Math.abs(p.y - R.y) < 2 ? p.x : 60, yaw: clamp(rel, -.6, .6), v: Math.max(.5, n.v * Math.cos(rel)), next: k, hold: 0, guide: false, service: structuredClone(n.service) };
    const { collisions, reds, warning } = w, flash = Math.max(0, w.flash - t), marks = n.hits;
    R.ghosting = true; try { G.dd(g, {}, t, w) } finally { R.ghosting = false }
    Object.assign(w, { collisions, reds, warning, flash }); n.hits = marks;
  }
  function nameNear(x, z) { let b = '', bd = 45; for (const i of grid.get(cellOf(x, z)) || []) { const s = S[i]; if (s.kind || s.joint || !s.w.name) continue; const d = Math.hypot(s.ax - x, s.az - z); if (d < bd) bd = d, b = s.w.name } return b }
  function redLight(n, w, fx, fz) {
    const x = R.x + fx * 5.5, z = R.z + fz * 5.5; R.redAt = R.redAt ?? -99; if (w.time < R.redAt) R.redAt = -99;
    let ahead = null, ad = 90;
    if (R.y < 1.5) for (let q = 0; q < 90; q += 30) for (const s of sigs.get(cellOf(x + fx * q, z + fz * q)) || []) {
      const f = (s.x - x) * fx + (s.z - z) * fz, l = Math.abs((s.z - z) * fx - (s.x - x) * fz);
      if (Math.cos(s.h - R.h) > .7 && l < s.half + 2 && f > -.5 && f < ad) ahead = s, ad = f;
    }
    const was = R.sig; R.sig = ahead; R.sigD = ad;
    if (was && was !== ahead && Math.hypot(was.x - x, was.z - z) < 7 && n.v > .5 && light(was.ph) === 'red' && w.time - R.redAt > 6) R.redAt = w.time, w.reds++, w.flash = 2, w.warning = 'Red light crossed';
  }
  let clearing = null;
  function pose(g, n) {
    if (n !== n0 && R.pending && !document.getElementById('drive').hidden) step(n, {}, 0, world || G.It);
    if (clearing) { // a little per frame: more while the menu is up
      const end = performance.now() + (document.getElementById('drive').hidden ? 24 : 9); let r; do r = clearing.next(); while (!r.done && performance.now() < end);
      if (r.done) clearing = null, R.ready = true;
    }
    if (n !== n0) R.on = false;
    if (R.on) g.position.set(R.x, R.y + .02, R.z), g.rotation.set(R.tip || 0, -R.h, 0, 'YXZ');
    const now = performance.now(), dt = Math.min(.08, (now - (R.t || now)) / 1000); R.t = now;
    stream(); if (n === n0 && !document.querySelector('dialog[open]')) drive(dt); paintLamps(); pointer(now); drawMap(now);
  }

  // ---------- HUD text and map ----------
  function nextPlace() {
    let b = null, bd = 1e9; const fx = Math.sin(R.h), fz = -Math.cos(R.h);
    for (const p of R.places) { if (p.kind !== 1) continue; const dx = p.x - R.x, dz = p.z - R.z, d = Math.hypot(dx, dz), a = d < 60 ? 1 : (dx * fx + dz * fz) / d; if (a > .5 && d / (.3 + a) < bd) bd = d / (.3 + a), b = [p, d] }
    return b;
  }
  function hud(n, w) {
    if (!R.on || (R.road === 'Tambaram route' && R.rp?.d < 9 && Math.abs(wrap(R.h - R.rp.h)) < 1)) return; // still driving 21G: keep its stop display
    const p = nextPlace(), k = v => v < 950 ? Math.round(v / 10) * 10 + ' m' : (v / 1000).toFixed(1) + ' km';
    G.wr('progress', 'CHENNAI  /  FREE ROAM'); G.wr('stop', R.road || 'Side road'); G.wr('distance', p ? p[0].name + '  ·  ' + k(p[1]) : '');
    const el = document.getElementById('signal'), on = R.sig && R.sigD < 90, c = on ? light(R.sig.ph) : ''; el.hidden = !on;
    if (on) el.style.color = { red: '#ff3024', amber: '#ffb218', green: '#43ff7d' }[c], el.textContent = 'YOUR SIGNAL: ' + c.toUpperCase() + ' · ' + Math.max(0, Math.ceil(R.sigD)) + ' m';
    const tip = w.flash > 0 ? w.warning : ''; G.wr('tip', tip); document.getElementById('tip').hidden = !tip;
  }
  let mapEl, mctx, blocks = null, line, mapAt = 0, labels = new Map(); const view = { x: 0, z: 0, r: 2400, follow: true };
  function initMap() {
    const drive = document.getElementById('drive'), box = document.createElement('div');
    mapEl = document.createElement('canvas'); mapEl.id = 'map21'; mapEl.setAttribute('role', 'button'); mapEl.setAttribute('aria-label', 'Map of Chennai. Tap to enlarge');
    box.id = 'mapBtns21'; box.innerHTML = '<button type=button aria-label="Zoom in">+</button><button type=button aria-label="Zoom out">−</button><button type=button aria-label="Centre on the bus">◎</button><button type=button aria-label="Close map">✕</button>';
    drive.append(mapEl, box); mctx = mapEl.getContext('2d');
    const big = v => { drive.classList.toggle('map21-big', v); mapEl.classList.toggle('big21', v); view.follow = true; mapAt = 0 }, zoom = k => { view.r = clamp(view.r * k, 350, 14000); mapAt = 0 };
    box.addEventListener('pointerdown', e => e.stopPropagation());
    const [a, b, c, d] = box.children; a.onclick = () => zoom(.62); b.onclick = () => zoom(1.6); c.onclick = () => { view.follow = true; mapAt = 0 }; d.onclick = () => big(false);
    const pts = new Map(); let gap = 0; // drag to move, pinch or wheel to zoom
    mapEl.addEventListener('pointerdown', e => { e.stopPropagation(); if (!mapEl.classList.contains('big21')) return big(true); pts.set(e.pointerId, [e.clientX, e.clientY]); gap = 0; try { mapEl.setPointerCapture(e.pointerId) } catch {} });
    mapEl.addEventListener('pointermove', e => {
      const p = pts.get(e.pointerId); if (!p) return; const k = view.r * 2 / Math.min(mapEl.clientWidth, mapEl.clientHeight);
      if (pts.size === 1) { if (view.follow) view.x = G.bus.position.x, view.z = G.bus.position.z, view.follow = false; view.x -= (e.clientX - p[0]) * k; view.z -= (e.clientY - p[1]) * k }
      p[0] = e.clientX; p[1] = e.clientY;
      if (pts.size === 2) { const [q, r] = [...pts.values()], d = Math.hypot(q[0] - r[0], q[1] - r[1]); if (gap) zoom(gap / d); gap = d }
      mapAt = Math.min(mapAt, performance.now() - 160);
    });
    for (const t of ['pointerup', 'pointercancel', 'lostpointercapture']) mapEl.addEventListener(t, e => { pts.delete(e.pointerId); gap = 0 });
    mapEl.addEventListener('wheel', e => { if (mapEl.classList.contains('big21')) e.preventDefault(), zoom(e.deltaY > 0 ? 1.2 : .83) }, { passive: false });
    blocks = new Map(); // roads grouped in 2 km blocks so only nearby ones are drawn
    for (const w of ways) {
      const k = cellOf(w.p[0][0], w.p[0][1], 2000); let b = blocks.get(k); if (!b) blocks.set(k, b = new Path2D()); w.p.forEach((q, i) => i ? b.lineTo(q[0], q[1]) : b.moveTo(q[0], q[1]));
      if (w.name) for (let i = 1, last = -1e9; i < w.p.length; i++) { // places along the road where its name can be written
        const [x0, z0] = w.p[i - 1], [x1, z1] = w.p[i], at = (w.cum[i - 1] + w.cum[i]) / 2; if (at - last < 220 && i < w.p.length - 1) continue; last = at;
        let a = Math.atan2(z1 - z0, x1 - x0); if (a > Math.PI / 2) a -= Math.PI; if (a < -Math.PI / 2) a += Math.PI;
        put(labels, cellOf((x0 + x1) / 2, (z0 + z1) / 2, 1000), { x: (x0 + x1) / 2, z: (z0 + z1) / 2, a, name: w.name, rank: w.half * (w.link ? .4 : 1) * (w.one ? 1.6 : 1) });
      }
    }
    line = new Path2D(); route.forEach((q, i) => i % 5 || (i ? line.lineTo(q.x, q.z) : line.moveTo(q.x, q.z)));
  }
  function drawMap(now) {
    if (now - mapAt < 200 || !n0 || document.getElementById('drive').hidden) return; mapAt = now;
    const big = mapEl.classList.contains('big21'), W = mapEl.clientWidth, H = mapEl.clientHeight, dpr = Math.min(2, devicePixelRatio || 1); if (!W) return;
    if (mapEl.width !== Math.round(W * dpr) || mapEl.height !== Math.round(H * dpr)) mapEl.width = Math.round(W * dpr), mapEl.height = Math.round(H * dpr);
    const c = mctx, bus = G.bus.position, own = !big || view.follow, x = own ? bus.x : view.x, z = own ? bus.z : view.z, r = big ? view.r : 330, k = Math.min(W, H) / 2 / r;
    c.setTransform(dpr, 0, 0, dpr, 0, 0); c.fillStyle = '#0d1b2af2'; c.fillRect(0, 0, W, H);
    c.setTransform(dpr * k, 0, 0, dpr * k, dpr * (W / 2 - x * k), dpr * (H / 2 - z * k)); c.lineJoin = c.lineCap = 'round';
    const span = Math.max(W, H) / 2 / k, far = span + 2200, wide = clamp(11 * k, big ? 1.2 : 2.4, 13); c.strokeStyle = '#6f859c'; c.lineWidth = wide / k;
    for (let i = Math.floor((x - far) / 2000); i <= (x + far) / 2000; i++) for (let j = Math.floor((z - far) / 2000); j <= (z + far) / 2000; j++) { const b = blocks.get(key(i, j)); if (b) c.stroke(b) }
    c.strokeStyle = '#ffb12c'; c.lineWidth = Math.max(2.4, wide * .55) / k; c.stroke(line); C21trip.draw(c, k);
    c.setTransform(dpr, 0, 0, dpr, 0, 0); c.textAlign = 'center'; c.textBaseline = 'middle'; c.lineJoin = 'round';
    const used = [], free = (u, v, hw, hh) => !used.some(q => Math.abs(q[0] - u) < q[2] + hw && Math.abs(q[1] - v) < q[3] + hh), text = (t, u, v, col) => { c.lineWidth = 3; c.strokeStyle = '#0d1b2a'; c.strokeText(t, u, v); c.fillStyle = col; c.fillText(t, u, v) };
    used.push([W / 2 + (bus.x - x) * k, H / 2 + (bus.z - z) * k, 9, 9]);
    c.font = (big ? '800 12px' : '800 10px') + ' system-ui,sans-serif';
    for (const p of R.places) { // junctions first, then road names, then areas
      if (p.kind !== 1) continue; const u = W / 2 + (p.x - x) * k, v = H / 2 + (p.z - z) * k; if (u < 0 || v < 0 || u > W || v > H) continue;
      c.fillStyle = '#4fe08a'; c.beginPath(); c.arc(u, v, big ? 4 : 3, 0, 7); c.fill();
      const hw = c.measureText(p.name).width / 2 + 2; if (u - hw < 0 || u + hw > W || v < 20 || !free(u, v - 11, hw, 7)) continue; used.push([u, v - 11, hw, 7]); text(p.name, u, v - 11, '#8dffb9');
    }
    c.font = (big ? '600 11px' : '600 9px') + ' system-ui,sans-serif';
    const list = [], seen = new Map(), rw = Math.min(W / 2 / k, 9000), rh = Math.min(H / 2 / k, 9000);
    for (let i = Math.floor((x - rw) / 1000); i <= (x + rw) / 1000; i++) for (let j = Math.floor((z - rh) / 1000); j <= (z + rh) / 1000; j++) for (const l of labels.get(key(i, j)) || []) { l.o = Math.hypot(l.x - x, l.z - z) / span - l.rank / 12; list.push(l) }
    list.sort((a, b) => a.o - b.o);
    for (const l of list) {
      const u = W / 2 + (l.x - x) * k, v = H / 2 + (l.z - z) * k; if (u < 6 || v < 6 || u > W - 6 || v > H - 6) continue;
      const same = seen.get(l.name); if (same?.some(q => Math.hypot(q[0] - u, q[1] - v) < 260)) continue;
      const w = l.w || (l.w = c.measureText(l.name).width * (big ? 1 : 11 / 9)), hw = w * (big ? 1 : 9 / 11) / 2 + 3, C = Math.abs(Math.cos(l.a)), Z = Math.abs(Math.sin(l.a)), n = Math.max(1, Math.ceil(hw / 9)), dots = [];
      for (let q = -n; q <= n; q++) dots.push([u + Math.cos(l.a) * hw * q / n, v + Math.sin(l.a) * hw * q / n]);
      if (dots.some(d => d[0] < 2 || d[1] < 2 || d[0] > W - 2 || d[1] > H - 2 || !free(d[0], d[1], 5, 5))) continue;
      dots.forEach(d => used.push([d[0], d[1], 5, 5])); same ? same.push([u, v]) : seen.set(l.name, [[u, v]]);
      c.save(); c.translate(u, v); c.rotate(l.a); text(l.name, 0, 0, '#ffffff'); c.restore();
    }
    if (big) { c.font = '600 11px system-ui,sans-serif'; for (const p of R.places) {
      if (p.kind !== 0) continue; const u = W / 2 + (p.x - x) * k, v = H / 2 + (p.z - z) * k, hw = c.measureText(p.name).width / 2 + 3; if (u - hw < 0 || u + hw > W || v < 8 || v > H - 8 || !free(u, v, hw, 8)) continue; used.push([u, v, hw, 8]); text(p.name, u, v, '#8fb4dd') } }
    c.translate(W / 2 + (bus.x - x) * k, H / 2 + (bus.z - z) * k); c.rotate(-G.bus.rotation.y); c.fillStyle = '#ff4d3d'; c.strokeStyle = '#fff'; c.lineWidth = 1.5; c.beginPath(); c.moveTo(0, -9); c.lineTo(6, 7); c.lineTo(0, 3.5); c.lineTo(-6, 7); c.closePath(); c.fill(); c.stroke();
  }

  function menu() {
    C21menu({ freeRide, starts: R.places.filter(p => p.kind === 1 && approach(p.name)).map(p => p.name) });
    document.querySelectorAll('#advertise,.support21').forEach(e => e.remove());
  }

  // do the bus and a vehicle really touch? Two turned rectangles, a hand's width smaller than drawn
  window.C21touch = (x, z, h, cx, cz, ch, len, wide) => {
    const dx = cx - x, dz = cz - z, A = [5.42, 1.22], B = [len / 2 - .05, wide / 2 - .05], c = Math.abs(Math.cos(ch - h)), s = Math.abs(Math.sin(ch - h));
    const along = (a, f) => Math.abs(f ? dx * Math.sin(a) - dz * Math.cos(a) : dx * Math.cos(a) + dz * Math.sin(a));
    return along(h, 1) < A[0] + B[0] * c + B[1] * s && along(h, 0) < A[1] + B[0] * s + B[1] * c && along(ch, 1) < B[0] + A[0] * c + A[1] * s && along(ch, 0) < B[1] + A[0] * s + A[1] * c;
  };

  // where a vehicle ends up when the bus leans on it: ahead of the nose or tail it is shoved along, beside the bus it slides sideways
  window.C21push = (x, z, h, cx, cz, ch, len, wide) => {
    const fx = Math.sin(h), fz = -Math.cos(h), f = (cx - x) * fx + (cz - z) * fz, l = (cz - z) * fx - (cx - x) * fz, end = Math.abs(f) > 4.6, sg = Math.sign(end ? f : l) || 1;
    for (let i = 0; i < 12 && C21touch(x, z, h, cx, cz, ch, len, wide); i++) cx += (end ? fx : -fz) * sg * .06, cz += (end ? fz : fx) * sg * .06;
    return [cx, cz] };
  window.C21shove = (n, p, bx, road) => { // the same on 21G itself, in road coordinates
    const yaw = n.yaw - road; if ((p.s - n.s) * n.v > 0) n.v = clamp(n.v, -2.5, 2.5);
    const [x, z] = C21push(bx, -n.s, yaw, p.x, -p.s, p.turn || 0, p.len, p.w); p.v = 0; p.x = p.dir > 0 ? clamp(x, -7.4, -.7) : x; p.s = -z };
  // traffic on 21G signals for 3 seconds before it changes lane
  R.signal = (p, now) => { if (!(now - p.seen21 < .6 && now >= p.seen21)) p.from21 = now; p.seen21 = now; p.side21 = p.lane ? -1 : 1; p.blink = Math.max(.01, 3.1 - now + p.from21); return now - p.from21 >= 3 };

  function init(g) {
    G = g; R.G = g; const t0 = performance.now();
    buildNetwork(); const t1 = performance.now(); clearing = clearScenery(); clearing.next(); const t2 = performance.now(); planSigns(); materials(); initMap(); menu();
    shade = { geo: new G.Plane(1, 1), mat: new G.Basic({ color: 0, transparent: true, opacity: .34, depthWrite: false }) }; shade.geo.rotateX(-Math.PI / 2);
    R.stats = { net: Math.round(t1 - t0), clear: Math.round(t2 - t1), ms: Math.round(performance.now() - t0), segs: S.length, mouths: R.mouths.length, signs: [...boards.values()].reduce((a, b) => a + b.length, 0) };
  }
  Object.assign(R, { zoneAt: inZone, boards, legs, light, approach, poles, taken, cars, live, near, routePoint, S, ways, drive, stream, tiles });
})();
