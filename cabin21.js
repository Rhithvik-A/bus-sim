// The bus interior: driver's cab and passenger saloon, replacing the game's own. Hooked in by build21.py.
// Bus space, metres: x right, y up, -z forward. The driver sits at x = .56, looking out of a windscreen at z = -5.4.
(() => {
  const C = window.C21cab = { saloon: null, init, update };
  const INK = 0x232a35, SOFT = 0x50616f, PALE = 0xd9dcd6, CREAM = 0xf1ede2, TEAL = 0x17b3a3, STEEL = 0x9aa4ab, YEL = 0xffc21f, WOOD = 0x9b7046, WOOD2 = 0x89613b;
  const smooth = (a, b, v) => { const t = Math.min(1, Math.max(0, (v - a) / (b - a))); return t * t * (3 - 2 * t) };
  let G, cluster, nav, board, last = '', navAt = 0, boardText = '';

  // ---------- small modelling helpers ----------
  const batch = () => new G.Batch();
  const box = (b, x, y, z, w, h, d, c, ry = 0) => b.shape([x, y, z], [w, h, d], c, ry);
  function tube(b, pts, r, c, sides = 8, closed = false) { // round bar through points
    const ring = pts.map((p, i) => {
      const a = pts[closed ? (i - 1 + pts.length) % pts.length : Math.max(0, i - 1)], q = pts[closed ? (i + 1) % pts.length : Math.min(pts.length - 1, i + 1)];
      const t = [q[0] - a[0], q[1] - a[1], q[2] - a[2]], L = Math.hypot(...t) || 1, [x, y, z] = t.map(v => v / L), up = Math.abs(y) > .9 ? [1, 0, 0] : [0, 1, 0];
      let u = [up[1] * z - up[2] * y, up[2] * x - up[0] * z, up[0] * y - up[1] * x]; const l = Math.hypot(...u); u = u.map(v => v / l); const v = [y * u[2] - z * u[1], z * u[0] - x * u[2], x * u[1] - y * u[0]];
      return Array.from({ length: sides }, (_, k) => { const s = Math.sin(k / sides * 6.2832) * r, o = Math.cos(k / sides * 6.2832) * r; return p.map((w, n) => w + u[n] * o + v[n] * s) }) });
    for (let i = 0; i < ring.length - (closed ? 0 : 1); i++) { const A = ring[i], B = ring[(i + 1) % ring.length]; for (let k = 0; k < sides; k++) b.quad(A[k], A[(k + 1) % sides], B[(k + 1) % sides], B[k], c) }
  }
  const loft = (b, rows, cols) => { for (let i = 1; i < rows.length; i++) for (let k = 1; k < rows[i].length; k++) b.quad(rows[i - 1][k - 1], rows[i][k - 1], rows[i][k], rows[i - 1][k], cols[k - 1]) }; // skin between cross-sections
  const glow = (parent, b) => b.mesh(new G.Basic({ vertexColors: true, side: 2 }), parent);
  function screen(parent, w, h, px, x, y, z, rx, ry) { // a lit display
    const cv = document.createElement('canvas'); cv.width = px; cv.height = Math.round(px * h / w);
    const map = new G.Tex(cv); map.colorSpace = G.srgb; map.generateMipmaps = false; map.minFilter = 1006;
    const m = new G.Mesh(new G.Plane(w, h), new G.Basic({ map })); m.position.set(x, y, z); m.rotation.set(rx, ry, 0, 'YXZ'); parent.add(m);
    return { cv, g: cv.getContext('2d'), map };
  }

  // ---------- driver's cab ----------
  function cab(di) {
    const b = batch(), lit = batch(), clear = batch();
    // wraparound dashboard: low on the door side for a clear view of the kerb, rising into a hooded binnacle at the wheel
    const lipZ = x => -4.88 + .2 * smooth(-.25, .2, x) + .42 * smooth(.92, 1.2, x), lipY = x => 1.27 + .13 * smooth(-.45, -.05, x) + .05 * smooth(.95, 1.15, x);
    const rows = [], strip = [];
    for (let x = -1.21; x <= 1.215; x += .11) { const z = lipZ(x), y = lipY(x);
      rows.push([[x, y - .02, -5.44], [x, y + .02, -5.1], [x, y, z], [x, y - .05, z + .025], [x, y - .075, z + .025], [x, y - .1, z - .01], [x, .46, z - .16]]); strip.push([[x, y - .052, z + .029], [x, y - .073, z + .029]]) }
    loft(b, rows, [SOFT, SOFT, INK, INK, INK, PALE]); loft(lit, strip, [TEAL]);
    // binnacle hood over the digital instruments
    const hood = []; for (let i = 0; i <= 14; i++) { const a = Math.PI * i / 14, x = .56 - .4 * Math.cos(a), y = 1.44 + .37 * Math.pow(Math.sin(a), .55); hood.push([[x, y, -5.12], [x, y + .012, -4.78], [x, y - .02, -4.74], [x, y - .035, -4.8]]) }
    loft(b, hood, [SOFT, INK, INK]); box(b, .56, 1.58, -4.9, .76, .36, .03, INK);
    for (const [x, w] of [[.03, .4]]) { box(b, x, 1.555, -4.905, w, .3, .035, INK, .42); tube(b, [[x, 1.38, -4.96], [x, 1.5, -4.94]], .035, INK) } // map screen on a stalk
    // vents, switches and a row of lit keys between wheel and map
    for (const [x, y] of [[-.42, 1.305], [-.86, 1.245], [1.06, 1.42]]) { const z = lipZ(x) - .06; box(b, x, y + .03, z, .26, .045, .1, INK); for (let i = 0; i < 6; i++) box(b, x - .1 + i * .04, y + .045, z + .052, .008, .03, .012, STEEL) }
    for (let i = 0; i < 5; i++) { box(b, .24 - i * .062, 1.375, -4.665, .05, .02, .034, SOFT); box(lit, .24 - i * .062, 1.388, -4.665, .03, .005, .016, [0xff5a48, YEL, TEAL, 0x5fb7ff, CREAM][i]) }
    // floor, driver's platform, side walls
    for (let i = 0; i < 12; i++) box(b, -1.1 + i * .2, .43, -3.7, .195, .03, 3.4, i % 2 ? WOOD : WOOD2);
    box(b, .62, .5, -3.9, 1.2, .12, 2.1, INK); box(b, .02, .56, -3.9, .03, .02, 2.1, YEL);
    box(b, 1.225, .98, -3.5, .05, 1.06, 3.8, PALE); box(b, 1.19, 1.52, -3.5, .13, .05, 3.8, INK); box(b, 1.19, 1.545, -4.25, .1, .012, .5, SOFT);
    for (let i = 0; i < 4; i++) box(lit, 1.19, 1.556, -4.42 + i * .11, .045, .008, .06, [TEAL, CREAM, YEL, 0xff5a48][i]);
    // slim body frame: no pillar in the middle of the windscreen
    for (const s of [-1, 1]) {
      tube(b, [[s * 1.19, 1.3, -5.46], [s * 1.205, 2.2, -5.42], [s * 1.19, 3.02, -5.3]], .045, INK); tube(b, [[s * 1.16, 1.34, -5.41], [s * 1.172, 2.2, -5.37], [s * 1.16, 2.98, -5.25]], .018, CREAM);
      box(b, s * 1.2, 2.96, -3.5, .09, .1, 3.8, INK);
      // mirror: rounded housing on a curved arm
      tube(b, [[s * 1.2, 2.82, -5.34], [s * 1.36, 2.84, -5.32], [s * 1.47, 2.74, -5.27], [s * 1.48, 2.5, -5.25]], .022, INK);
      box(b, s * 1.48, 2.26, -5.235, .262, .474, .06, INK); for (const e of [-1, 1]) tube(b, [[s * 1.48 - .12, 2.26 + e * .235, -5.225], [s * 1.48 + .12, 2.26 + e * .235, -5.225]], .022, INK); box(lit, s * 1.48, 2.027, -5.195, .12, .008, .01, 0xffa62b);
    }
    box(b, 1.215, 2.25, -3.05, .06, 1.42, .1, INK); // behind the driver's window
    // front door: two glass leaves with yellow grab rails
    for (const z of [-5.12, -4.55, -4.49, -3.92]) box(b, -1.215, 1.7, z, .05, 2.5, .045, INK);
    for (const [z0, z1] of [[-5.12, -4.55], [-4.49, -3.92]]) { const m = (z0 + z1) / 2; box(b, -1.215, .5, m, .05, .09, .57, INK); box(b, -1.215, 2.93, m, .05, .09, .57, INK); clear.quad([-1.215, .54, z0], [-1.215, .54, z1], [-1.215, 2.9, z1], [-1.215, 2.9, z0], 0x9fd8dc); tube(b, [[-1.17, 1, m + .12], [-1.13, 1.12, m + .12], [-1.13, 2, m + .12], [-1.17, 2.12, m + .12]], .017, YEL) }
    box(b, -1.225, .98, -2.8, .05, 1.06, 2.1, PALE); box(b, -1.19, 1.52, -2.8, .12, .05, 2.1, INK);
    // fare reader on a yellow pole by the door
    tube(b, [[-.78, .45, -4.28], [-.78, 3.1, -4.28]], .02, YEL); box(b, -.78, 1.2, -4.23, .19, .27, .07, TEAL, .5); box(lit, -.763, 1.235, -4.193, .13, .12, .006, 0xcffcf4, .5); box(b, -.775, 1.12, -4.19, .11, .035, .012, INK, .5);
    // ceiling with light strips, header, tinted sun strip
    const head = []; for (let x = -1.21; x <= 1.215; x += .22) { const k = .05 * (x / 1.2) ** 2; head.push([[x, 2.985 - k, -5.31], [x, 3.1 - k, -5.2], [x, 3.23 - k, -4.95], [x, 3.3 - k, -4.4], [x, 3.32 - k, -1.8]]) }
    loft(b, head, [INK, INK, CREAM, CREAM]);
    for (const x of [-.62, .62]) box(lit, x, 3.283, -3.4, .07, .01, 2.4, 0xfffbe8);
    clear.quad([-1.12, 2.76, -5.325], [1.12, 2.76, -5.325], [1.12, 2.985, -5.31], [-1.12, 2.985, -5.31], 0x0f4a50);
    // marigold garland along the top of the windscreen
    for (let i = 0; i <= 78; i++) { const t = i / 78, x = -1.1 + 2.2 * t, y = 2.965 - .055 * Math.abs(Math.sin(t * Math.PI * 4)); b.shape([x, y, -5.24], [.034, .034, .034], i % 3 === 0 ? 0xffd21c : i % 3 === 1 ? 0xff8a12 : 0xf26a0a, 0, 'sphere') }
    for (let i = 0; i < 5; i++) b.shape([-1.1 + .55 * i, 2.915, -5.235], [.05, .05, .05], i % 2 ? 0xfffbe8 : 0xc8232c, 0, 'sphere');
    // steering column
    tube(b, [[.56, 1.12, -4.92], [.56, 1.33, -4.58]], .06, INK); for (const s of [-1, 1]) tube(b, [[.56, 1.31, -4.62], [.56 + s * .2, 1.37, -4.6]], .012, STEEL);
    b.mesh(G.solid, di); glow(di, lit);
    clear.mesh(new G.Basic({ vertexColors: true, side: 2, transparent: true, opacity: .16, depthWrite: false }), di);

    cluster = screen(di, .7, .262, 700, .56, 1.61, -4.872, -.2, 0);
    nav = screen(di, .36, .262, 360, .041, 1.557, -4.882, 0, .42);
    board = screen(di, .98, .105, 700, 0, 3.06, -5.19, .72, 0);

    // steering wheel: flat-bottomed rim, two wide spokes, teal mark at the top
    const w = batch(), wl = batch(), rim = []; for (let i = 0; i < 56; i++) { const a = i * Math.PI / 28; rim.push([.285 * Math.cos(a), Math.max(-.225, .285 * Math.sin(a)), 0]) }
    tube(w, rim, .021, INK, 8, true); tube(wl, [[-.045, .2815, .001], [0, .285, .001], [.045, .2815, .001]], .0225, TEAL);
    for (const s of [-1, 1]) { w.beam([s * .07, -.005, .012], [s * .275, .02, .002], .07, .022, STEEL); for (let i = 0; i < 3; i++) box(wl, s * (.135 + i * .034), .006 + i * .003, .027, .022, .022, .004, i ? CREAM : s < 0 ? TEAL : 0xffa62b) }
    w.beam([0, -.06, .012], [0, -.215, .002], .09, .02, STEEL); w.shape([0, -.005, .018], [.21, .15, .06], SOFT, 0, 'sphere'); w.shape([0, -.005, .046], [.075, .055, .014], TEAL, 0, 'sphere');
    G.wheel.clear(); w.mesh(G.solid, G.wheel); glow(G.wheel, wl);
  }

  function drawCluster(k, lights, ind, blink) {
    const kmh = Math.round(Math.abs(k.v) * 3.6), rpm = Math.min(1, k.rpm / 3900), on = ind && blink ? ind : 0, R = window.C21R, key = [kmh, Math.round(rpm * 40), C21lbl(k), on, lights, k.braking, k.stalled21, R?.on && R.road].join();
    if (key === last) return; last = key;
    const { g, cv, map } = cluster, W = cv.width, H = cv.height, txt = (t, x, y, s, c, al = 'center') => { g.font = `800 ${s}px system-ui,Arial`; g.textAlign = al; g.fillStyle = c; g.fillText(t, x, y) };
    g.textBaseline = 'middle'; g.fillStyle = '#071018'; g.fillRect(0, 0, W, H);
    const arc = (x, v, c) => { g.lineWidth = 17; g.lineCap = 'round'; g.strokeStyle = '#17303a'; g.beginPath(); g.arc(x, 142, 92, 2.36, 7.07); g.stroke(); if (v > .005) g.strokeStyle = c, g.beginPath(), g.arc(x, 142, 92, 2.36, 2.36 + 4.71 * v), g.stroke() };
    arc(350, Math.min(1, kmh / 110), kmh > 80 ? '#ff6a4a' : '#22e0c8'); txt(kmh, 350, 132, 84, '#fff'); txt('km/h', 350, 190, 22, '#8fb3bb');
    arc(118, rpm, rpm > .85 ? '#ff6a4a' : '#ffb93b'); txt((k.rpm / 1000).toFixed(1), 118, 134, 46, '#fff'); txt('× 1000 rpm', 118, 176, 17, '#8fb3bb');
    g.fillStyle = '#10222b'; g.fillRect(508, 62, 160, 128); txt(C21lbl(k), 588, 118, 78, '#ffb93b'); txt('GEAR', 588, 172, 18, '#8fb3bb');
    txt('◀', 232, 32, 40, on < 0 ? '#3dff84' : '#18303a'); txt('▶', 468, 32, 40, on > 0 ? '#3dff84' : '#18303a'); txt('●', 545, 32, 26, lights ? '#5fb7ff' : '#18303a'); txt('LIGHTS', 612, 32, 17, lights ? '#5fb7ff' : '#38525c');
    txt(k.stalled21 ? 'ENGINE STALLED' : k.braking ? 'BRAKE' : '', 350, 242, 22, '#ff5a48'); map.needsUpdate = true;
  }
  function drawNav(now) { // the same live map as the one in the corner
    const src = document.getElementById('map21'); if (now - navAt < 260 || !src?.width || src.classList.contains('big21')) return; navAt = now;
    const { g, cv, map } = nav, W = cv.width, H = cv.height, s = src.width, h = s * H / W; g.fillStyle = '#0d1b2a'; g.fillRect(0, 0, W, H); g.drawImage(src, 0, (src.height - h) / 2, s, h, 0, 0, W, H);
    g.strokeStyle = '#17b3a3'; g.lineWidth = 5; g.strokeRect(2, 2, W - 4, H - 4); map.needsUpdate = true;
  }
  function update(k, lights, ind, time) {
    if (!cluster) return;
    drawCluster(k, lights, ind, time % .72 < .36); drawNav(performance.now());
    const t = (document.getElementById('stop')?.textContent || '').toUpperCase(); if (t === boardText) return; boardText = t;
    const { g, cv, map } = board; g.fillStyle = '#0a0d10'; g.fillRect(0, 0, cv.width, cv.height); g.textAlign = 'center'; g.textBaseline = 'middle'; g.fillStyle = '#ffb12c'; let s = 50; do g.font = `800 ${s}px system-ui,Arial`; while (g.measureText(t).width > cv.width - 40 && --s > 16); g.fillText(t, cv.width / 2, cv.height / 2 + 2); map.needsUpdate = true;
  }

  // ---------- passenger saloon (seen in the inside mirror) ----------
  function saloon(sc) {
    const [strapsMesh, shellMesh] = sc.children.filter(o => o.isMesh); if (!shellMesh) return;
    const b = batch(), lit = batch(), h = batch(), swap = (m, q) => { const n = q.mesh(m.material, sc); sc.remove(n); m.geometry.dispose(); m.geometry = n.geometry };
    for (let i = 0; i < 12; i++) box(b, -1.13 + i * .205, .83, 0, .2, .1, 10, i % 2 ? WOOD : WOOD2);
    for (const s of [-1, 1]) for (let i = 0; i < 10; i++) box(lit, s * .31, .884, -4.5 + i, .02, .006, .5, TEAL); // aisle lights
    const roof = []; for (let i = 0; i <= 12; i++) { const a = Math.PI * i / 12, x = -1.26 * Math.cos(a), y = 2.88 + .24 * Math.sin(a); roof.push([[x, y, -5], [x, y, 5]]) } loft(b, roof, [CREAM]);
    for (const s of [-1, 1]) {
      box(b, s * 1.24, 1.3, 0, .07, .9, 10, PALE); box(b, s * 1.21, 1.76, 0, .1, .05, 10, INK); box(b, s * 1.22, 2.86, 0, .08, .2, 10, INK); box(lit, s * 1.0, 2.93, 0, .06, .02, 9.6, 0xfffbe8);
      for (let i = 0; i < 6; i++) box(b, s * 1.24, 2.3, -4.9 + i * 1.95, .06, 1.1, .1, INK);
      tube(b, [[s * .4, 2.72, -4.7], [s * .4, 2.72, 4.7]], .022, YEL);
      for (let r = 0; r < 9; r++) { // high-backed coach seats: navy, cream piping, amber headrests
        const z = -3 + r * .91;
        box(b, s * .765, 1.34, z, .84, .13, .47, 0x1f3f7a); box(b, s * .765, 1.27, z, .8, .05, .43, INK); b.shape([s * .765, 1.68, z + .26], [.82, .74, .11], 0x24498f, 0, 'box', 0, .1); box(b, s * .765, 1.68, z + .2, .02, .7, .06, CREAM);
        for (const e of [-1, 1]) { b.shape([s * .765 + e * .21, 2.0, z + .28], [.29, .17, .12], 0xffa62b, 0, 'sphere'); b.shape([s * .765 + e * .21, 1.64, z + .197], [.26, .4, .02], 0x2f5cb0, 0, 'box', 0, .1) }
        box(b, s * .765, 1.05, z, .07, .42, .3, STEEL); tube(b, [[s * .36, 1.42, z + .2], [s * .33, 1.5, z + .05], [s * .36, 1.44, z - .16]], .018, STEEL);
        if (r % 3 === 1) tube(b, [[s * .37, .88, z + .3], [s * .33, 1.8, z + .3], [s * .4, 2.72, z + .3]], .021, YEL), box(b, s * .335, 1.82, z + .27, .06, .09, .06, 0xc8232c);
      }
    }
    box(b, 0, 1.45, 4.96, 2.5, 1.25, .1, 0x1f3f7a); box(b, 0, 2.9, 4.96, 2.5, .4, .1, INK); for (const s of [-1, 1]) box(b, s * 1.12, 2.3, 4.95, .26, 1, .1, INK); box(lit, 0, 2.87, 4.9, .9, .12, .02, 0xffb12c);
    for (let i = 0; i < 9; i++) for (const s of [-1, 1]) { const x = s * .4, z = -3.9 + i * .98; h.beam([x, -.02, z], [x, -.2, z], .018, .006, INK); tube(h, [[x, -.2, z], [x, -.31, z + .075], [x, -.31, z - .075]], .012, YEL, 6, true) } // hanging handles, they swing
    swap(shellMesh, b); swap(strapsMesh, h); glow(sc, lit);
  }

  function init(g) {
    G = g; const di = g.cabin;
    // keep only the mirror glass and the steering wheel's mount; everything else is rebuilt
    let hub = g.wheel; while (hub.parent && hub.parent !== di) hub = hub.parent;
    for (const o of [...di.children]) if (o !== hub && o.geometry?.parameters?.width !== .227) o.removeFromParent();
    cab(di); if (C.saloon) saloon(C.saloon);
    setInterval(() => document.getElementById('drive').classList.toggle('cab21', di.visible), 300); // the instruments show the speed, so the speed box steps aside
  }
})();
