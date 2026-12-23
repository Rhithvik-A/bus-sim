// Main screen: the bus's own lit destination board, and a conductor's ticket with the choices on it.
// The game's buttons are moved, not replaced, so everything they do keeps working.
window.C21menu = ({ freeRide, starts }) => {
  const $ = id => document.getElementById(id), menu = $('menu'), mk = (tag, a = {}, html = '') => Object.assign(document.createElement(tag), html ? { ...a, innerHTML: html } : a);
  const S = C21.s, title = $('title'), desc = $('desc'), duties = $('duties');
  if (!starts.includes(S.from21)) S.from21 = 'Vadapalani Signal';
  const tabs = mk('div', { className: 'tabs21' }, '<button type=button data-m=free>Free ride</button><button type=button data-m=route>Bus route</button>');
  const free = mk('label', { className: 'f21 free21' }, '<span>Start at</span>'), pick = mk('select'); starts.sort().forEach(n => pick.add(new Option(n, n))); pick.value = S.from21; free.append(pick);
  const field = (text, el, cls = '') => { const l = mk('div', { className: 'f21 ' + cls + (text ? '' : ' solo21') }, text && `<span>${text}</span>`) /* these buttons name themselves */; l.append(el); return l };
  const grid = $('conditions'), ticket = mk('div', { id: 'ticketM21' }), stub = mk('div', { className: 'stub21' }), go = mk('button', { id: 'freeride21', type: 'button', textContent: 'Start free ride' });
  const board = mk('canvas', { id: 'led21', width: 1056, height: 176 }); board.setAttribute('aria-hidden', 'true');
  grid.append(free, field('', $('line'), 'route21'), field('Start at', $('jump'), 'route21'), field('Time', $('clock')), field('Weather', $('weather')), field('', $('coach')), field('', $('graphics')));
  menu.querySelectorAll(':scope>small,:scope>div:not([id])').forEach(e => e.remove());
  duties.prepend(go); ticket.append(tabs, desc, grid, duties, stub); title.after(board, ticket, $('help'));
  ticket.after(mk('p', { className: 'by21' }, 'Built on the Chennai Bus Simulator by Tamil Games Hub'));

  const mode = m => { S.mode21 = m; C21.save(); menu.dataset.mode = m; tabs.querySelectorAll('button').forEach(b => b.setAttribute('aria-pressed', b.dataset.m === m)) };
  tabs.onclick = e => { const m = e.target.dataset.m; if (m) mode(m) }; mode(S.mode21 === 'route' ? 'route' : 'free');
  pick.onchange = () => { S.from21 = pick.value; C21.save() }; go.onclick = freeRide;

  // the board: text drawn 22 dots high, then every lit pixel becomes a round amber lamp
  const small = mk('canvas', { width: 132, height: 22 }), g = small.getContext('2d', { willReadFrequently: true }), c = board.getContext('2d'); let turn = 0;
  function light() {
    const done = title.textContent !== 'TN Bus Drive', text = done ? title.textContent.toUpperCase() : ['TN BUS DRIVE', 'சென்னை CHENNAI'][turn++ % 2]; let s = 19;
    g.fillStyle = '#000'; g.fillRect(0, 0, 132, 22); g.fillStyle = '#fff'; g.textAlign = 'center'; g.textBaseline = 'middle'; do g.font = `800 ${s}px "Arial Narrow",Arial,"Nirmala UI","Noto Sans Tamil",sans-serif`; while (g.measureText(text).width > 128 && --s > 8); g.fillText(text, 66, 12);
    const d = g.getImageData(0, 0, 132, 22).data; c.fillStyle = '#0b0b0a'; c.fillRect(0, 0, 1056, 176);
    for (let y = 0; y < 22; y++) for (let x = 0; x < 132; x++) { const v = d[(y * 132 + x) * 4]; c.fillStyle = v > 105 ? '#ffb01f' : '#241c0e'; c.beginPath(); c.arc(x * 8 + 4, y * 8 + 4, v > 105 ? 3.7 : 2.4, 0, 7); c.fill() }
  }
  function card() { const t = C21trip.stats; stub.innerHTML = `<b>${C21trip.rank()}</b><span>${t.km < 100 ? t.km.toFixed(1) : Math.round(t.km)} km driven</span><span>${t.trips} trip${t.trips === 1 ? '' : 's'}</span><span>₹${t.money} earned</span><span>Top ${t.top} km/h</span>` }
  light(); card(); setInterval(() => { if (!menu.hidden && !document.hidden) light() }, 3200);
  new MutationObserver(() => { if (!menu.hidden) light(), card() }).observe(menu, { attributes: true, attributeFilter: ['hidden'] });
};
