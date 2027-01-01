// A lesson page: the saved results stay until the reader changes a line; then galileo.js runs it.
(function () {
  'use strict';
  const lesson = document.getElementById('lesson');
  const files = JSON.parse(lesson.dataset.files || '[]')
    .map(f => ({ name: f.name, url: new URL(f.url, location.href).href }));
  const doc = window.Galileo.document(lesson, { files });
  doc.adopt('brief');
  document.getElementById('run-all').addEventListener('click', () => doc.run());

  // finished lessons are kept in this browser (../progress.js)
  const PROG = window.GalileoProgress, id = lesson.dataset.id, mark = document.getElementById('lesson-done');
  const show = () => {
    const on = PROG.done(id);
    mark.classList.toggle('on', on);
    mark.setAttribute('aria-pressed', String(on));
    mark.textContent = on ? '✓ Lesson done' : 'Mark this lesson as done';
  };
  mark.addEventListener('click', () => { PROG.set(id, !PROG.done(id)); show(); });
  show();
})();
