#!/usr/bin/env python3
"""Finish the doc-gen4 output before it is published to GitHub Pages.

1. Replace doc-gen4's default home page ("Welcome to the documentation page") with
   `docbuild/landing.html`, filling in its placeholders (see the comment at the top of that file).
   Every theorem link is resolved here, and the script fails if one cannot be found, so the page
   never links to a declaration that was renamed or removed.
2. Make `404.html` work at any depth. GitHub Pages serves it for every missing URL, but doc-gen4
   writes it with paths relative to the site root (`./style.css`), which break one folder down.

Usage (from the repository root):
    python3 docbuild/postprocess.py DOC_DIR BASE_PATH REPO_URL COMMIT
e.g. python3 docbuild/postprocess.py docbuild/.lake/build/doc /qedshare \
         https://github.com/KhaledSaeed18/qedshare "$GITHUB_SHA"
"""
import html
import pathlib
import re
import sys


def fail(msg):
    sys.exit(f"postprocess: {msg}")


def declaration_pages(doc):
    """Map every declaration id on the qedshare pages to its page (relative to the site root)."""
    ids = {}
    pages = [p for p in doc.rglob("*.html")
             if p.relative_to(doc).parts[0].removesuffix(".html") in ("QedShare", "QedShareCli")]
    for page in pages:
        rel = page.relative_to(doc).as_posix()
        for m in re.finditer(r'<div class="decl" id="([^"]+)"', page.read_text(encoding="utf-8")):
            ids.setdefault(html.unescape(m.group(1)), rel)
    if not ids:
        fail("found no qedshare declarations in the docs")
    return ids


def source_line(path, name):
    """Line number of `theorem name` in `path` (relative to the repository root)."""
    lines = pathlib.Path(path).read_text(encoding="utf-8").splitlines()
    for i, line in enumerate(lines, 1):
        if re.match(rf"(@\[[^\]]*\]\s*)?theorem\s+{re.escape(name)}(\s|$)", line):
            return i
    fail(f"theorem {name} not found in {path}")


def landing(doc, repo, commit):
    version = re.search(r'def version : String := "([^"]+)"',
                        pathlib.Path("QedShare/Version.lean").read_text(encoding="utf-8"))
    lean = pathlib.Path("lean-toolchain").read_text(encoding="utf-8").strip().split(":")[-1]
    if not version:
        fail("version not found in QedShare/Version.lean")
    ids = declaration_pages(doc)
    text = pathlib.Path("docbuild/landing.html").read_text(encoding="utf-8")
    text = re.sub(r"<!--.*?-->\s*", "", text, count=1, flags=re.S)

    def doc_link(m):
        name = m.group(1)
        if name not in ids:
            fail(f"declaration {name} is not in the API docs")
        return f"./{ids[name]}#{html.escape(name)}"

    def src_link(m):
        path, name = m.group(1), m.group(2)
        return f"{repo}/blob/{commit}/{path}#L{source_line(path, name)}"

    text = re.sub(r"\{\{DOC:([^}]+)\}\}", doc_link, text)
    text = re.sub(r"\{\{SRC:([^:}]+):([^}]+)\}\}", src_link, text)
    for key, value in {"VERSION": version.group(1), "COMMIT": commit, "SHORT": commit[:7],
                       "REPO": repo, "LEAN": lean}.items():
        text = text.replace("{{" + key + "}}", value)
    if "{{" in text:
        fail("unresolved placeholder: " + re.search(r"\{\{[^}]*\}\}", text).group(0))

    index = doc / "index.html"
    page = index.read_text(encoding="utf-8")
    page, n = re.subn(r"<main>.*?</main>", lambda _: f"<main>{text}</main>", page, flags=re.S)
    if n != 1:
        fail("index.html has no <main> element")
    page = page.replace("<title>Index</title>", "<title>qedshare API docs</title>")
    page = page.replace('<span class="name">Index</span>', '<span class="name">qedshare</span>')
    index.write_text(page, encoding="utf-8")
    print(f"index.html: landing page for {version.group(1)} at {commit[:7]}, "
          f"{len(re.findall(r'href=', text))} links")


def fix_404(doc, base):
    path = doc / "404.html"
    page = path.read_text(encoding="utf-8")
    page = re.sub(r'(href|src)="\./', rf'\1="{base}/', page)
    page = page.replace('SITE_ROOT="./"', f'SITE_ROOT="{base}/"')
    page = page.replace("form.action='./", f"form.action='{base}/")
    # A base that ends in "/" would give "//"; never touch the "//" of "https://" (base "").
    if base:
        page = page.replace(f"{base}//", f"{base}/")
    if '"./' in page or "'./" in page:
        fail("404.html still has relative paths")
    path.write_text(page, encoding="utf-8")
    print(f"404.html: paths made absolute under {base}/")


def main():
    if len(sys.argv) != 5:
        fail(__doc__)
    doc, base, repo, commit = pathlib.Path(sys.argv[1]), sys.argv[2].rstrip("/"), sys.argv[3], sys.argv[4]
    landing(doc, repo, commit)
    fix_404(doc, base)


if __name__ == "__main__":
    main()
