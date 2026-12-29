"""Check archive Markdown inline links, fragments and Git snapshots from the repository root."""
import posixpath
import re
import subprocess
from functools import cache
from pathlib import Path
from urllib.parse import unquote, urlsplit


def git(*args):
    return subprocess.check_output(["git", *args], text=True).splitlines()


@cache
def snapshots(sha):
    return set(git("ls-tree", "-r", "--name-only", sha))


@cache
def anchors(path):
    text = Path(path).read_text()
    names = set(re.findall(r'<a\s+(?:name|id)=["\']([^"\']+)', text))
    for title in re.findall(r"^#{1,6}\s+(.+)", text, re.M):
        plain = re.sub(r"\[([^]]+)\]\([^)]+\)", r"\1", title)
        stem = re.sub(r"[^\w -]", "", plain.lower()).replace(" ", "-")
        slug = stem
        n = 0
        while slug in names:
            n += 1
            slug = f"{stem}-{n}"
        names.add(slug)
    return names


@cache
def pages(path):
    info = subprocess.check_output(["pdfinfo", path], text=True)
    return int(re.search(r"^Pages:\s+(\d+)", info, re.M)[1])


def fragment_ok(path, part):
    if not part:
        return True
    if path.endswith(".md"):
        return part in anchors(path)
    if path.endswith(".pdf"):
        return bool(re.fullmatch(r"page=\d+", part) and 1 <= int(part[5:]) <= pages(path))
    m = re.fullmatch(r"L(\d+)(?:-L(\d+))?", part)
    return bool(m and 1 <= int(m[1]) <= int(m[2] or m[1]) <= len(Path(path).read_text().splitlines()))


files = set(git("ls-files", "--cached", "--others", "--exclude-standard"))
links = fragments = pins = 0
bad = []
for doc in sorted(files):
    if not doc.endswith(".md"):
        continue
    for url in re.findall(r"\]\(([^)\s]+)\)", Path(doc).read_text()):
        dest = urlsplit(url)
        pin = re.fullmatch(r"https://github.com/muaddiberrant/math/(?:blob|tree|commit)/([0-9a-f]{40})(?:/(.+))?", url)
        if pin:
            pins += 1
            paths = snapshots(pin[1])
            if pin[2] and pin[2] not in paths:
                bad.append((doc, url))
        elif not dest.scheme and not dest.netloc:
            links += 1
            fragments += bool(dest.fragment)
            path = posixpath.normpath(posixpath.join(posixpath.dirname(doc), unquote(dest.path))) if dest.path else doc
            if path + "/README.md" in files:
                path += "/README.md"
            if path not in files or not Path(path).is_file() or not fragment_ok(path, unquote(dest.fragment)):
                bad.append((doc, url))
print(f"{links} local links including {fragments} fragments, {pins} Git snapshots, {len(bad)} failures")
for doc, url in bad:
    print(doc, url)
raise SystemExit(bool(bad))
