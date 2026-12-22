// Bus radio: live Tamil stations streamed from the broadcasters themselves, or the player's own song files.
// No music is stored in the game. Needs internet for the stations; own songs work offline.
(() => {
  const AIR = n => `https://air.pc.cdn.bitgravity.com/air/live/pbaudio${n}/playlist.m3u8`;
  const STATIONS = [ // name, stream, hls
    ['Vividh Bharathi Tamil · AIR', AIR('024'), 1],
    ['Vanavil FM · Radio Maestro', 'https://s7.yesstreaming.net:8092/stream'],
    ['Vanavil FM · ARR Radio', 'https://s7.yesstreaming.net:8038/stream'],
    ['Tamil Panpalai', 'https://tamilpanpalai.radioca.st/ind'],
    ['Vagai Tamil FM', 'https://vtfm2020-vtfm.radioca.st/stream'],
    ['Eye Tamil Radio', 'https://streams.radio.co/s937ac5492/listen'],
    ['Swiss Tamil Radio', 'https://usa19.fastcast4u.com/swiss'],
    ['All India Radio Tamil', AIR('025'), 1],
  ];
  const a = new Audio(); a.preload = 'none';
  const hls = !!a.canPlayType('application/vnd.apple.mpegurl');
  const stations = STATIONS.filter(s => hls || !s[2]);
  let S = { i: 0, vol: .7 }; try { S = { ...S, ...JSON.parse(localStorage.getItem('radio21') || '{}') } } catch {}
  let songs = [], mine = false, on = false, fails = 0, timer, ui, state = 'Off', auto = false;
  S.i = Math.min(S.i | 0, stations.length - 1); a.volume = S.vol;
  const save = () => { try { localStorage.setItem('radio21', JSON.stringify(S)) } catch {} };
  const list = () => mine ? songs : stations;
  let k = S.i;

  function play() {
    const l = list(); if (!l.length) return;
    k = (k + l.length) % l.length; on = true; if (!mine) S.i = k, save();
    clearTimeout(timer); a.src = l[k][1]; say('Tuning…');
    a.play().catch(e => { if (e.name === 'NotAllowedError') stop('Tap play'); }); // stream errors arrive as "error" below
    if (!mine) timer = setTimeout(failed, 14000);
  }
  function stop(why = 'Off') { on = false; clearTimeout(timer); a.pause(); a.removeAttribute('src'); a.load(); say(why) }
  function step(d) { fails = 0; k += d; play() }
  function failed() { // station is down: try the next one, once round the list
    if (!on) return; clearTimeout(timer);
    if (++fails >= list().length) return fails = 0, stop('No station reachable. Check your internet');
    k++; play();
  }
  a.addEventListener('playing', () => { clearTimeout(timer); fails = 0; say('On air') });
  a.addEventListener('error', () => { if (on && a.getAttribute('src')) failed() });
  a.addEventListener('ended', () => { if (on) step(1) });
  document.addEventListener('visibilitychange', () => { // quiet while the game is in the background
    if (document.hidden && on) auto = true, clearTimeout(timer), a.pause(); else if (!document.hidden && auto) { auto = false; if (on) mine ? a.play().catch(() => {}) : play() } });

  function say(t) {
    state = t; if (!ui) return;
    const l = list(); ui.name.textContent = l[k]?.[0] || 'Radio'; ui.state.textContent = mine && t === 'On air' ? 'Playing' : t;
    ui.play.textContent = on ? '❚❚' : '▶'; ui.play.setAttribute('aria-label', on ? 'Stop radio' : 'Play radio');
    ui.btn.setAttribute('aria-pressed', on); ui.pick.value = mine ? 'mine' : k;
  }
  function build() {
    const drive = document.getElementById('drive'), bar = document.getElementById('view')?.parentNode;
    if (!drive || !bar || !document.getElementById('pause')) return setTimeout(build, 200);
    const btn = Object.assign(document.createElement('button'), { id: 'radio21', type: 'button', ariaLabel: 'Radio', textContent: '♪' });
    btn.setAttribute('aria-expanded', 'false'); bar.prepend(btn);
    const p = Object.assign(document.createElement('div'), { id: 'radioBox21', hidden: true });
    p.innerHTML = `<div class=rn21><b></b><small role=status></small></div>
      <div class=rc21><button type=button aria-label="Previous">⏮</button><button type=button class=rp21>▶</button><button type=button aria-label="Next">⏭</button></div>
      <select aria-label="Station">${stations.map((s, i) => `<option value=${i}>${s[0]}</option>`).join('')}<option value=mine>My songs</option></select>
      <label>Volume <input type=range min=0 max=1 step=.05 value=${S.vol}></label>
      <label class=rf21>Add my songs<input type=file accept="audio/*" multiple></label>`;
    drive.append(p);
    const [prev, pl, next] = p.querySelectorAll('.rc21 button');
    ui = { btn, name: p.querySelector('b'), state: p.querySelector('small'), play: pl, pick: p.querySelector('select') };
    const open = v => { p.hidden = !v; btn.setAttribute('aria-expanded', v) };
    btn.onclick = () => open(p.hidden);
    p.addEventListener('pointerdown', e => e.stopPropagation());
    document.addEventListener('pointerdown', e => { if (!p.hidden && !btn.contains(e.target)) open(false) });
    pl.onclick = () => { fails = 0; on ? stop() : play() }; prev.onclick = () => step(-1); next.onclick = () => step(1);
    const files = p.querySelector('[type=file]');
    ui.pick.onchange = e => {
      if (e.target.value !== 'mine') mine = false, k = +e.target.value, fails = 0, play();
      else if (songs.length) mine = true, k = 0, play(); else say(state), files.click();
    };
    p.querySelector('[type=range]').oninput = e => { a.volume = S.vol = +e.target.value; save() };
    files.onchange = () => {
      if (!files.files.length) return;
      songs.forEach(s => URL.revokeObjectURL(s[1])); songs = [...files.files].map(f => [f.name.replace(/\.\w+$/, ''), URL.createObjectURL(f)]);
      mine = true; k = 0; fails = 0; play();
    };
    say('Off');
  }
  window.RADIO21 = { stations, a, play, stop, step, get state() { return state } };
  document.readyState === 'loading' ? document.addEventListener('DOMContentLoaded', build) : build();
})();
