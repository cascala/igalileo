// A daily puzzle's page: the answer opens in place, and its blocks are live.
(function () {
  'use strict';
  const box = document.getElementById('answer');
  window.Galileo.document(document.getElementById('worked')).adopt('off');
  // the blocks take their height once they are on show
  box.addEventListener('toggle', () => window.dispatchEvent(new Event('resize')));
  if (location.hash === '#answer') box.open = true;
})();
