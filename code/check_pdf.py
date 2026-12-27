"""Validate a fresh PDF, the links used by the article, and the TeX log offline."""
from collections import Counter
import csv
from pathlib import Path
import re
import subprocess
import sys

import pypdf

from article import expand
import illustrations
from provenance import ROOT, require, sha


def command(args):
    return subprocess.check_output(args, text=True)


def outline_items(entries):
    for item in entries:
        if isinstance(item,list):
            yield from outline_items(item)
        else:
            yield item


def concordance(root, aux):
    """Verify the article side of the crosswalk using the actual compiled sources."""
    numbers = {name: (number, page) for name, number, page in
               re.findall(r"^\\newlabel\{([^{}]+)\}\{\{([^{}]+)\}\{(\d+)\}",aux,re.M)}
    locators = {}
    for path in (root/"paper").glob("*.tex"):
        for line, text in enumerate(path.read_text().splitlines(),1):
            for key in re.findall(r"\\label\{([^{}]+)\}", text):
                locators[key] = f"paper/{path.name}:{line}"
    with (ROOT/"notes/concordance.csv").open(newline="",encoding="utf-8") as stream:
        mapping = list(csv.DictReader(stream))
    require(set(numbers)=={row["article_label"] for row in mapping}, "crosswalk labels")
    for row in mapping:
        key = row["article_label"]
        require(numbers[key]==(row["article_number"],row["article_page"]) and
                locators[key]==row["article_source"], "crosswalk entry for "+key)
    print(f"Article numbers, pages and source locations match all {len(mapping)} crosswalk entries.")


def check(root):
    folder = root/"build/tex"
    file = folder/"main.pdf"
    # Check the recorder as well as the PDF. A directory under the build
    # tree can shadow a relative figure path when TeX searches its output.
    recorder = (folder/"main.fls").read_text().splitlines()
    base, = [Path(s[4:]) for s in recorder if s.startswith("PWD ")]
    require(base.resolve() == (root/"paper").resolve(), "unexpected TeX working directory")
    source, mapping, modules = expand(root)
    require(mapping == (ROOT/"notes/source-map.tsv").read_text(), "expanded line map")
    illustrations.inputs(root, base, recorder, modules)
    require(b"/PTEX.FileName" not in file.read_bytes() and
            bytes(str(base.parent), "utf8") not in file.read_bytes(), "local path in PDF")
    print("Expanded source line map verified. No embedded TeX figure paths.")
    log = (folder/"main.log").read_text(errors="replace")
    errors = re.findall(r"^(?:.*Warning:|!|Overfull|Missing character:|pdfTeX warning).*", log, re.M)
    require(not errors, "TeX problems: " + str(errors))
    aux = (folder/"main.aux").read_text()
    main = (root/"paper/main.tex").read_text()
    abstract, = re.findall(r"\\begin\{abstract\}(.*?)\\end\{abstract\}",main,re.S)
    require(len(abstract.split()) <= 150, "abstract")
    pdf = pypdf.PdfReader(file,strict=True)
    n = len(pdf.pages)
    require(pdf.metadata.title == "A variational law for front selection under slow temporal variation"
            and pdf.metadata.author == "Haibo Lu", "PDF title or author")
    dest = {name:1+pdf.get_destination_page_number(target)
            for name,target in pdf.named_destinations.items()}
    require(all(1 <= p <= n for p in dest.values()), "invalid named destination")
    links, urls = Counter(), Counter()
    for i,page in enumerate(pdf.pages,1):
        width,height = float(page.mediabox.width),float(page.mediabox.height)
        require(abs(width-595.276)+abs(height-841.89) < .01 and page.rotation == 0,
                f"page {i} is not A4 portrait")
        for ref in page.get("/Annots",[]):
            note = ref.get_object()
            require(note["/Subtype"] == "/Link", f"annotation page {i}")
            x1,y1,x2,y2 = note["/Rect"]
            require(0<=x1<x2<=width and 0<=y1<y2<=height, f"link bounds page {i}")
            act = note["/A"]
            if act["/S"] == "/GoTo":
                require(act["/D"] in dest, f"link target page {i}")
                links[act["/D"]] += 1
            else:
                require(act["/S"] == "/URI" and act["/URI"].startswith("https://"),
                        f"unexpected action page {i}")
                urls[act["/URI"]] += 1
    refs = (root/"paper/references.tex").read_text()
    wanted = {prefix+v for macro,prefix in
              (("doi","https://doi.org/"),("arxiv","https://arxiv.org/abs/"),("href",""))
              for v in re.findall(r"\\"+macro+r"\{([^}]+)\}",refs)}
    require(wanted==set(urls), "bibliography URLs differ from source")
    bib = re.findall(r"\\bibitem\{([^}]+)\}",refs)
    require(set(bib) == set(re.findall(r"\\citation\{([^}]+)\}",aux)) and
            all(links["cite."+item] > 0 for item in bib), "unused or unresolved reference")
    labels = re.findall(r"^\\newlabel\{([^{}]+)\}\{\{[^{}]+\}\{(\d+)\}.*\}\{([^{}]+)\}\{\}\}$",
                        aux,re.M)
    keys = re.findall(r"\\label\{([^{}]+)\}",source)
    require(len(keys)==len(set(keys)) and sorted(keys)==sorted(l for l,_,_ in labels),
            "label mismatch")
    for name,page,destination in labels:
        require(int(page) == dest.get(destination), f"wrong page for {name}")
    illustrations.check(file, pdf, labels, source, links)
    concordance(root, aux)
    outline = list(outline_items(pdf.outline))
    targets = [bytes.fromhex(word).decode() for word in
               re.findall(r"\\BKM@entry\{id=\d+,dest=\{([0-9A-Fa-f]+)\}",aux)]
    require(len(outline)==len(targets)>0, "missing bookmarks")
    for entry,destination in zip(outline,targets):
        require(pdf.get_destination_page_number(entry)+1 == dest[destination], entry.title)
    for head in ("section.1","section.10","appendix.A","appendix.B"):
        require(head in targets, head)
    fonts = command(["pdffonts",file]).splitlines()[2:]
    require(fonts and all(r.split()[-5:-2]==["yes","yes","yes"] for r in fonts),
            "font embedding, subset or Unicode map")
    require(len(command(["pdfimages","-list",file]).splitlines())==2, "raster layer")
    content = command(["pdftotext","-layout",file,"-"])
    pages = content.rstrip("\n\f").split("\f")
    require(len(pages)==n and all(len(s.strip())>160 for s in pages), "page text")
    require("??" not in content and "\ufffd" not in content, "text extraction")
    require(sha(root/"paper/references.tex") ==
            "72b31c4a060aaa11642dfb03269b7d41197b0d98ca38d065ab48a1f074145936",
            "disclosure or bibliography differs from the editorial baseline")
    disclosure = refs.split(r"\section*{Use of AI}",1)[1].split(r"\begin{thebibliography}",1)[0]
    printed = re.sub(r"(?<=[a-z])-\n\s*(?=[a-z])", "", pages[-1])
    require("Use of AI "+" ".join(disclosure.split())+" References" in " ".join(printed.split()),
            "AI declaration on final page")
    print("Editorial disclosure and bibliography source unchanged. Exact AI text on final page.")
    print(f"Strict pypdf {pypdf.__version__}, {n} A4 portrait pages, {len(abstract.split())} abstract words.")
    print(f"{len(dest)} destinations, {len(labels)} labels and {len(outline)} bookmarks checked by page.")
    print(f"{sum(links.values())} internal and {sum(urls.values())} external link rectangles. "
          f"All {len(bib)} references cited. {len(urls)} distinct URLs matched offline.")
    print(f"{len(fonts)} embedded font subsets with Unicode maps. No raster images.")
    print(f"Extractable text throughout. No TeX warnings or overfull boxes. "
          f"Underfull boxes: {log.count('Underfull')}.")
    print("PDF SHA-256",sha(file))


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve() if len(sys.argv)>1 else ROOT)
