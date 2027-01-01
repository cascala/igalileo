// The list of lessons: what this reader has finished, and which fields and paths are open.
(function () {
  'use strict';
  const PROG = window.GalileoProgress, box = document.getElementById('courses');
  const $ = id => document.getElementById(id);
  const paths = {};
  for (const d of box.querySelectorAll('details.path')) {
    paths[d.id] = { box: d, lessons: [...d.querySelectorAll('[data-lesson]')].map(a => ({ id: a.dataset.lesson, title: a.textContent, link: a })) };
  }

  const plain = new Map([...box.querySelectorAll('.count')].map(c => [c, c.textContent]));
  function show() {
    for (const p of Object.values(paths)) {
      const needs = p.box.dataset.prereqs.split(' ').filter(Boolean).map(id => paths[id]);
      const count = p.box.querySelector('.count'), done = PROG.count(p);
      p.box.classList.toggle('complete', PROG.pathDone(p));
      count.textContent = done ? `${done} of ${plain.get(count)} done` : plain.get(count);
      p.box.querySelector('.prereq').classList.toggle('ok', needs.length > 0 && PROG.cleared(needs));
      for (const q of p.box.querySelectorAll('.q')) q.classList.toggle('done', PROG.pathDone(paths[q.dataset.path]));
      for (const l of p.lessons) l.link.classList.toggle('done', PROG.done(l.id));
    }
    for (const f of box.querySelectorAll('details.field')) {
      const count = f.querySelector('summary .count');
      const done = [...f.querySelectorAll('details.path')].reduce((n, d) => n + PROG.count(paths[d.id]), 0);
      count.textContent = plain.get(count) + (done ? `, ${done} done` : '');
    }
  }
  show();
  addEventListener('pageshow', e => { if (e.persisted) { PROG.reload(); show(); } });

  // what is open stays open on the next visit; a link to one path (lessons/#chaos) opens it
  const KEY = 'galileo.courses.open', folds = [...box.querySelectorAll('details')];
  try {
    const open = JSON.parse(localStorage.getItem(KEY));
    if (open) folds.forEach(d => { d.open = open.includes(d.id); });
  } catch (e) { /* none saved */ }
  folds.forEach(d => d.addEventListener('toggle', () => {
    try { localStorage.setItem(KEY, JSON.stringify(folds.filter(x => x.open).map(x => x.id))); } catch (e) { /* private window */ }
  }));
  function toPath() {
    const p = paths[decodeURIComponent(location.hash.slice(1))];
    if (!p) return;
    p.box.open = p.box.closest('.field').open = true;
    p.box.scrollIntoView();
  }
  addEventListener('hashchange', toPath);
  toPath();

  $('progress-save').addEventListener('click', e => {
    e.preventDefault();
    const a = document.createElement('a');
    a.href = URL.createObjectURL(new Blob([PROG.toFile()], { type: 'application/json' }));
    a.download = 'galileo-progress.json';
    document.body.append(a); a.click(); a.remove();
    setTimeout(() => URL.revokeObjectURL(a.href), 1000);
  });
  $('progress-load').addEventListener('click', e => { e.preventDefault(); $('progress-file').click(); });
  $('progress-file').addEventListener('change', async e => {
    const f = e.target.files[0];
    e.target.value = '';
    if (!f) return;
    try {
      const n = PROG.fromFile(await f.text());
      show();
      $('progress-status').textContent = n ? `Loaded ${n} finished ${n === 1 ? 'lesson' : 'lessons'}.` : 'Nothing new in that file.';
    } catch (err) { $('progress-status').textContent = 'That is not a Galileo progress file.'; }
  });
})();
