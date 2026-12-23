(() => {
  const dialog = document.getElementById('citation');
  if (!dialog.showModal) return;

  const reference = dialog.querySelector('#reference');
  const bibtex = dialog.querySelector('#bibtex');
  const download = dialog.querySelector('[download]');
  const status = dialog.querySelector('[role="status"]');
  const citations = new Map();

  // The README provides display-ready names and titles, including accents.
  // Only read the simple, single-line fields of our own bibliography here.
  for (const link of document.querySelectorAll('main td > a[href*="#cite-"]')) {
    const source = document.getElementById(link.hash.slice(1));
    if (!source) continue;
    const entry = source.textContent;
    const year = entry.match(/^\s*year\s*=\s*\{(\d{4})\}/m)?.[1];
    const venue = entry.match(/^\s*howpublished\s*=\s*\{([^}]+)\}/m)?.[1];
    const url = entry.match(/^\s*url\s*=\s*\{(https:\/\/[^}]+)\}/m)?.[1];
    const paper = link.closest('tr').querySelector('details');
    const authors = paper.querySelector('sub')?.textContent.split('·')[0].trim();
    const title = paper.querySelector('p strong')?.textContent;
    if (!year || !venue || !url || !authors || !title) continue;

    source.remove();
    link.setAttribute('aria-haspopup', 'dialog');
    link.setAttribute('aria-controls', 'citation');
    const open = () => {
      dialog.querySelector('bdi').textContent = link.hash.slice('#cite-'.length);
      const work = document.createElement('cite');
      work.textContent = title;
      const paperLink = document.createElement('a');
      paperLink.href = url;
      paperLink.textContent = url;
      reference.replaceChildren(authors + ' (' + year + '). ', work, '. ' + venue + '. ', paperLink);
      bibtex.textContent = entry + '\n';
      download.download = 'AI4MATH-' + link.hash.slice('#cite-'.length) + '.bib';
      download.href = URL.createObjectURL(new Blob([bibtex.textContent], {type: 'application/x-bibtex;charset=utf-8'}));
      status.textContent = '';
      if (location.hash === link.hash) link.scrollIntoView({block: 'center'});
      link.focus({preventScroll: true});
      dialog.showModal();
      dialog.scrollTop = bibtex.scrollTop = 0;
    };
    citations.set(link.hash, open);
    link.addEventListener('click', event => {
      if (event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return;
      event.preventDefault();
      open();
    });
  }

  dialog.addEventListener('close', () => {
    URL.revokeObjectURL(download.href);
    if (citations.has(location.hash)) {
      history.replaceState(history.state, '', location.pathname + location.search);
    }
  });
  dialog.addEventListener('click', event => {
    if (event.target === dialog) dialog.close();
  });

  for (const button of dialog.querySelectorAll('[data-copy]')) {
    button.addEventListener('click', async () => {
      const target = document.getElementById(button.dataset.copy);
      try {
        await navigator.clipboard.writeText(target.textContent);
        status.textContent = target === bibtex
          ? 'BibTeX copied · 已复制 BibTeX 条目'
          : 'Citation copied · 已复制引用';
      } catch {
        // Browsers can block clipboard access. Keep manual copying available.
        const selection = window.getSelection();
        selection.selectAllChildren(target);
        status.textContent = 'Text selected. Choose Copy. · 已选中文字，请手动复制。';
      }
    });
  }

  // A Cite link on GitHub opens this page directly at its paper.
  function openLinkedPaper() {
    const open = citations.get(location.hash);
    if (open && !dialog.open) open();
  }
  window.addEventListener('hashchange', openLinkedPaper);
  openLinkedPaper();
})();
