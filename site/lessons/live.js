// A lesson page: the saved results stay until the reader changes a line; then galileo.js runs it.
(function () {
  'use strict';
  const lesson = document.getElementById('lesson');
  const files = JSON.parse(lesson.dataset.files || '[]')
    .map(f => ({ name: f.name, url: new URL(f.url, location.href).href }));
  window.Galileo.document(lesson, { files }).adopt('brief');
})();
