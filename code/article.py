"""Expand this article, including its nested TikZ inputs, with a reversible line map."""
from __future__ import annotations

from hashlib import sha256
from pathlib import Path
import re

INCLUDE = re.compile(r"\s*\\input\{([a-z0-9_-]+(?:\.tikz)?)\}\s*")


def expand(root):
    """Retain the input line's newline as in the preceding 45-page reading copy."""
    paper = root / "paper"
    seen = []
    lines = []
    spans = ["reading_first\treading_last\tfile\tfile_first\tfile_last\tkind\n"]

    def visit(name):
        if name in seen:
            raise ValueError("duplicate or circular input " + name)
        seen.append(name)
        src = (paper / name).read_text(encoding="utf-8")
        if not src.endswith("\n"):
            raise ValueError("expected a final newline in " + name)
        rows = src.splitlines(keepends=True)

        def emit(start, stop, kind):
            if stop <= start:
                return
            first = len(lines) + 1
            lines.extend(rows[start:stop] if kind == "source" else ["\n"])
            spans.append(f"{first}\t{len(lines)}\tpaper/{name}\t{start+1}\t{stop}\t{kind}\n")

        start = 0
        for i, line in enumerate(rows):
            arg = INCLUDE.fullmatch(line)
            if arg:
                emit(start, i, "source")
                child = arg[1]
                visit(child if child.endswith(".tikz") else child + ".tex")
                emit(i, i+1, "input boundary")
                start = i+1
            elif r"\input" in line or r"\include{" in line:
                raise ValueError(f"unrecognized inclusion in {name}:{i+1}")
        emit(start, len(rows), "source")

    visit("main.tex")
    expected = {p.name for p in paper.iterdir() if p.suffix in (".tex", ".tikz")}
    if expected != set(seen):
        raise ValueError("source inventory mismatch " + str(expected ^ set(seen)))
    return "".join(lines), "".join(spans), seen


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[1]
    body, mapping, files = expand(root)
    (root / "build").mkdir(exist_ok=True)
    for name, text in [("reading-copy.tex", body), ("source-map.tsv", mapping)]:
        path = root / "build" / name
        path.write_bytes(text.encode("utf-8"))
        print(sha256(path.read_bytes()).hexdigest(), path.relative_to(root))
    print(f"{len(files)} article files expanded to {len(body.splitlines())} lines.")
    print("For typesetting, place the expansion in place of paper/main.tex.")
