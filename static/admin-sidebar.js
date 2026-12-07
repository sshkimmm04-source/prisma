(() => {
    const sidebar = document.querySelector('aside.sidebar');
    if (!sidebar) {
        return;
    }

    if (!sidebar.id) {
        sidebar.id = 'admin-sidebar';
    }

    document.body.classList.add('admin-sidebar-enhanced');

    const toggle = document.createElement('button');
    toggle.type = 'button';
    toggle.className = 'admin-menu-toggle';
    toggle.setAttribute('aria-label', 'Buka menu admin');
    toggle.setAttribute('aria-controls', sidebar.id);
    toggle.setAttribute('aria-expanded', 'false');
    toggle.innerHTML = '<span></span><span></span><span></span>';

    const backdrop = document.createElement('button');
    backdrop.type = 'button';
    backdrop.className = 'admin-sidebar-backdrop';
    backdrop.setAttribute('aria-label', 'Tutup menu admin');

    document.body.append(toggle, backdrop);

    const setMenuOpen = open => {
        sidebar.classList.toggle('admin-sidebar-open', open);
        backdrop.classList.toggle('is-open', open);
        toggle.setAttribute('aria-expanded', String(open));
        toggle.setAttribute(
            'aria-label',
            open ? 'Tutup menu admin' : 'Buka menu admin'
        );
    };

    toggle.addEventListener('click', () => {
        setMenuOpen(!sidebar.classList.contains('admin-sidebar-open'));
    });
    backdrop.addEventListener('click', () => setMenuOpen(false));
    sidebar.addEventListener('click', event => {
        if (event.target.closest('a')) {
            setMenuOpen(false);
        }
    });
    document.addEventListener('keydown', event => {
        if (event.key === 'Escape') {
            setMenuOpen(false);
        }
    });
})();
