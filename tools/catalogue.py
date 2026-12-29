"""Build the public catalogue and manuscript pages from catalogue.json."""
import json
import re
from pathlib import Path

data = json.loads(Path("catalogue.json").read_text())
papers = data["papers"]
families = data["families"]
root = "https://github.com/muaddiberrant/math/blob/"
lean_record = Path("lean/README.md").read_text()
statuses = {row.split(".lean")[0][3:]: row.split("|")[-2].strip()
            for row in lean_record.splitlines() if row.startswith("| [") and ".lean]" in row}


def save(path, sections):
    Path(path).write_text("\n\n".join(filter(None, sections)) + "\n")


def folder(pid):
    return "preprints/" + papers[pid]["directory"] + "/"


def evidence(p, prefix):
    items = []
    if p["lean"]:
        groups = {}
        for name in p["lean"]:
            groups.setdefault(statuses[name], []).append(
                f"[{name}]({prefix}lean/STATEMENTS.md#{name.lower()})")
        scope = "Earlier inputs only" if p["report"] else "Selected statements"
        items.append(f"**Lean** · {scope} · [Reproduction]({prefix}lean/README.md)")
        for status, links in groups.items():
            items.append(status + " · " + ", ".join(links))
    else:
        items.append("No associated Lean proof.")
    if p["checks"]:
        links = [f"[{f}]({prefix}checks/{f})" for f in p["checks"]]
        items.append(f"[Finite checks and commands]({prefix}checks/README.md) · " + ", ".join(links))
    elif p["report"]:
        items.append("Full certificate unavailable.")
    return "\n".join("- " + item for item in items)


contents = ["# Research catalogue",
            "[Archive](README.md) · [Title index](preprints/README.md) · [Revision history](HISTORY.md) · [Path index](MIGRATION.md)",
            "Titles open the published PDF. Each permanent identifier links to a record with build instructions and edition history. Dates refer to first publication here and revisions stated in the source.",
            "Lean labels describe the [recorded checks](lean/README.md) for individual statements. Finite calculations cover only the indicated cases. The Agoh–Giuga conjecture remains open."]
index = ["# Manuscripts", "[Full catalogue with abstracts](../CONTENTS.md) · [Earlier filenames](../MIGRATION.md)"]
migration = ["# Path migration", "The original PDF and LaTeX URLs remain available as identical copies. Use the destinations below for current citations. All other paths from the [preceding tree](https://github.com/muaddiberrant/math/tree/ab7caedfb5b2418b6961d17cb5b12a8a55df0873) retain their names, including earlier Markdown and Typst sources, the [figure](preprints/cover.svg), programs and Lean modules.",
             "| Work | Original path | Canonical path |\n|---|---|---|"]
back = {"lean": [], "checks": []}
toc = []
seen = set()
for family, intro in families.items():
    entries = [i for i in papers if papers[i]["family"] == family]
    toc.append(f"- [{family}](#{family.lower().replace(' ', '-')}) ({len(entries)})")
    contents.extend(["## " + family, intro])
    alias = {"Logarithmic connections": "p-adic-differential-equations",
             "Cyclotomic rings and Frobenius": "congruences-and-prime-products",
             "Lattices and cyclic symmetry": "lattices-and-symmetries",
             "Prime factors and divisibility": "prime-factors-and-counting"}.get(family)
    if alias:
        index.append(f'<a name="{alias}"></a>')
    index.append("## " + family)
    for pid in entries:
        p = papers[pid]
        path = folder(pid)
        assert re.fullmatch(r"M\d{4,}", pid) and path not in seen
        seen.add(path)
        assert path.endswith(p["published"] + "/")
        title = p["title"]
        old = p.get("legacy")
        tex = Path(path + "build/main.tex").read_text()
        full = re.search(r"^\\title(?:\[.*?\])?\{(.+)\}", tex, re.M)[1]
        assert " ".join(full.replace("\\\\", " ").replace("--", "–").split()) == title
        assert "\\date{" + p["edition"] + "}" in tex
        kind = "Computational report" if p["report"] else "Preprint"
        edition = kind + " · " + p["edition"]
        record = path + "README.md"
        index.append(f"[{pid}](../{record}) · [{title}](../{path}paper.pdf)")
        related = " · ".join(f"[{i}](#{i.lower()})" for i in p["related"])
        contents.extend([f"### {pid}", f"**[{title}]({path}paper.pdf)**",
                         edition, p["abstract"] + " " + p["result"], p["note"],
                         f"[{pid} record and build]({record}) · [LaTeX]({path}build/main.tex) · Related {related}",
                         evidence(p, "")])
        for key in back:
            if p[key]:
                back[key].append(f"- [{pid} · {title}](../{record}) — " + ", ".join(p[key]))
        editions = []
        if old:
            for ext, target in [("pdf", "paper.pdf"), ("tex", "build/main.tex")]:
                src = f"preprints/{old}.{ext}"
                dest = path + target
                assert Path(src).read_bytes() == Path(dest).read_bytes(), src
                migration.append(f"| [{pid}]({record}) | [{src}]({src}) | [{dest}]({dest}) |")
            for ext in ("typ", "md"):
                if Path(f"preprints/{old}.{ext}").exists():
                    editions.append(f"[Earlier .{ext} source](../{old}.{ext})")
            editions.extend(f"[{sha[:8]}]({root}{sha}/preprints/{old}.pdf)" for sha in p["history"])
        editions.extend(f"[{sha[:8]}]({root}{sha}/{path}paper.pdf)" for sha in p.get("versions", []))
        companions = "\n".join(f"- [{i} · {papers[i]['title']}](../../{folder(i)}README.md)"
                               for i in p["related"])
        save(record, [f"# [{title}](paper.pdf)",
                      f"[{pid}](../../CONTENTS.md#{pid.lower()}) · {edition}",
                      f"**{family}** · {intro}", "## Abstract", p["abstract"],
                      p["result"], p["note"], "## Verification", evidence(p, "../../"),
                      "## Related work", companions,
                      "## Manuscript files",
                      "[PDF](paper.pdf) · [LaTeX](build/main.tex) · [Attribution and citation](../../PUBLICATION.md)",
                      "The source includes its bibliography and figures. With TeX Live and Latin Modern installed, run from this directory" + (" (TikZ required)" if "tikz" in tex else ""),
                      "```sh\ncd build\nlatexmk -pdf -halt-on-error main.tex\n```",
                      "## Archived files" if editions else "",
                      "PDF snapshots include presentation changes. Only revisions stated above count as manuscript revisions." if editions else "",
                      " · ".join(editions)])
assert len(seen) == len(papers)
contents.insert(4, "\n".join(toc))
save("CONTENTS.md", contents)
index.extend(["## Building the preprints",
              "From a manuscript directory run `cd build && latexmk -pdf -halt-on-error main.tex` with TeX Live. Each identifier links to detailed instructions."])
save("preprints/README.md", index)
save("MIGRATION.md", migration[:2] + ["\n".join(migration[2:])])
for key, rows in back.items():
    name = key + "/README.md"
    original = Path(name).read_text().split("\n## Manuscript records")[0].rstrip()
    save(name, [original, "## Manuscript records", "\n".join(rows)])
