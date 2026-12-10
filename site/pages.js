/* The reading pages (site/pages.css): the menu on narrow screens. */
(function () {
  const btn = document.getElementById('menu-btn'), menu = document.getElementById('menu');
  if (!btn || !menu) return;
  const set = open => { menu.hidden = !open; btn.setAttribute('aria-expanded', String(open)); };
  btn.addEventListener('click', () => set(menu.hidden));
  menu.addEventListener('click', e => { if (e.target.closest('a, [data-search]')) set(false); });
  document.addEventListener('keydown', e => { if (e.key === 'Escape') set(false); });
})();
