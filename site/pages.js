/* Shared site navigation on narrow screens. */
(function () {
  const btn = document.getElementById('menu-btn'), menu = document.getElementById('menu');
  if (!btn || !menu) return;
  const set = open => { menu.hidden = !open; btn.setAttribute('aria-expanded', String(open)); if (open) menu.scrollTop = 0; };
  btn.addEventListener('click', () => set(menu.hidden));
  window.matchMedia('(max-width: 1160px)').addEventListener('change', () => set(false));
  document.addEventListener('click', e => { if (!btn.contains(e.target) && !menu.contains(e.target)) set(false); });
  menu.addEventListener('click', e => { if (e.target.closest('a, [data-search]')) set(false); });
  document.addEventListener('keydown', e => { if (e.key === 'Escape' && !menu.hidden) { set(false); btn.focus(); } });
})();
