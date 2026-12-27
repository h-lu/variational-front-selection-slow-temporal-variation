"""Offline checks specific to the four illustrations in this pdfLaTeX edition."""
from collections import Counter
from math import sqrt
import re
import subprocess
from xml.etree import ElementTree

from provenance import ROOT, require, sha

FIGURES = (
    ("fig:prefix", "figures/prefix.pdf"),
    ("fig:partition", "paper/partition.tikz"),
    ("fig:roadmap", "paper/roadmap.tikz"),
    ("fig:paths", "figures/branches.pdf"),
)


def inputs(root, base, recorder, modules):
    """Detect missing, extra or shadowed inputs, including in a fresh build."""
    paths = {(base / line[6:]).resolve() for line in recorder if line.startswith("INPUT ")}
    for ext in (".pdf", ".tikz"):
        used = {p for p in paths if p.suffix == ext}
        expected = {(root / name).resolve() for _, name in FIGURES if name.endswith(ext)}
        require(used == expected, "incorrect recorded " + ext + " input paths")
    require({p for p in paths if p.name in modules} ==
            {(root / "paper" / name).resolve() for name in modules}, "shadowed article source")
    for _, name in FIGURES:
        require(sha(root / name) == sha(ROOT / name), "figure input differs from reference " + name)
    print(f"Recorder verified {len(modules)} article inputs including two TikZ sources, "
          "plus the two original vector PDFs.")


def geometry(page):
    """Check the local path operands in the PDF, independently of the TikZ coordinates.

    One realization of the schematic uses g(v,u)=v+u and H(w)=3w/80.
    The middle interval ends at the frozen transition. Each lower arc is
    convex and has nonpositive endpoint values. These are drawing checks.
    """
    ell = r = 1/5
    b, s = 1/2, 4/5
    h = 3*ell/80
    q = sqrt(1/2)
    k1 = (r*r/2-h)/r                 # lambda_1 squared
    k2 = (s+b)/2                     # lambda_2 squared
    yr = ell + 2*sqrt(k1)*r
    yb = yr + q*(b-r) + (b*b-r*r)/(2*q)
    ys = yb + 2*sqrt(k2)*(s-b)

    def arc(u, v, y0, y1, d0, d1):
        # The cubic Bezier representation of a quadratic from endpoint jets.
        a = (v-u)/3
        return [384*u, y0, 384*(u+a), y0+a*d0, 384*(v-a), y1-a*d1, 384*v, y1]

    wave = arc(r, b, 80*yr, 80*yb, 80*(q+r/q), 80*(q+b/q))
    first = arc(0, r, -27-2000*h, -27, -2000*k1, 2000*(r-k1))
    last = arc(b, s, -27, -27, 2000*(b-k2), 2000*(s-k2))
    lines = [[0, 80*ell, 384*r, 80*yr], [384*b, 80*yb, 384*s, 80*ys]]
    # Both the fill and the outline of each growth constraint have an arc.
    expected = [*lines, wave, first, last, first, last]
    observed = []
    point = []
    for args, op in page.get_contents().operations:
        if op in (b"m", b"l", b"c"):
            # PGF writes local coordinates in PDF points. Ignore small marker paths.
            coords = [float(x)*72.27/72 for x in args]
            if point and op in (b"l", b"c") and coords[-2]-point[0] > 60:
                if op == b"c" or coords[-1] > point[1]:
                    observed.append(point + coords)
            point = coords[-2:]
    require(len(observed) == len(expected), "partition path count")
    for values in expected:
        for index, path in enumerate(observed):
            if len(path) == len(values) and max(abs(x-y) for x, y in zip(values, path)) < .02:
                observed.pop(index)
                break
        else:
            raise ValueError("unexpected line or Bezier controls in Figure 2")
    print("Figure 2 PDF paths match both linear displacements, the wave integral "
          "and the two growth constraints within 0.02 TeX pt in local coordinates.")


def words(file, number):
    result = subprocess.check_output(["pdftotext", "-f", str(number), "-l", str(number),
                                      "-bbox", file, "-"])
    page, = ElementTree.fromstring(result).findall(".//{*}page")
    for word in page.findall("{*}word"):
        x1, y1, x2, y2 = [float(word.attrib[k]) for k in ("xMin", "yMin", "xMax", "yMax")]
        yield word.text, (x1+x2)/2, float(page.attrib["height"])-(y1+y2)/2


def diagram_links(page, words_on_page, top, caption, targets):
    """Match the text underneath each clickable rectangle and its destination."""
    found = []
    for note in page.get("/Annots", []):
        link = note.get_object()
        x1, y1, x2, y2 = link["/Rect"]
        # Exclude the caption baseline, which has its own theorem reference.
        if caption+5 < (y1+y2)/2 < top:
            text = " ".join(t for t, x, y in words_on_page if x1 < x < x2 and y1 < y < y2)
            found.append((text, str(link["/A"]["/D"])))
    require(Counter(found) == Counter(targets), "diagram text/target pairs " + str(found))


def check(file, pdf, labels, source, links):
    index = {name: (int(page), dest) for name, page, dest in labels}
    figures = re.findall(r"\\begin\{figure\}(.*?)\\end\{figure\}", source, re.S)
    require(len(figures) == len(FIGURES), "number of figures")
    for n, ((key, name), fragment) in enumerate(zip(FIGURES, figures), 1):
        page, target = index[key]
        require(target == f"figure.{n}" and rf"\label{{{key}}}" in fragment, "order for "+key)
        require(links[target] == source.count(r"\ref{" + key + "}") > 0, "figure links "+key)
        if name.endswith(".tikz"):
            require((ROOT / name).read_text() in fragment, "inline diagram source "+name)
        else:
            require("{../"+name+"}" in fragment, "included PDF "+name)
        boxes = list(words(file, page))
        caption, = [y for j, (t, x, y) in enumerate(boxes[:-1])
                    if t == "Figure" and boxes[j+1][0] == str(n)+"."]
        top = float(pdf.named_destinations[target].top)
        require(top > caption + 90, "figure target is below the graphic "+key)
        if key == "fig:partition":
            geometry(pdf.pages[page-1])
            diagram_links(pdf.pages[page-1], boxes, top, caption, [("(2.7)", "equation.2.7")])
        if key == "fig:roadmap":
            headers = ["§3 Supporting lines", "§4 Frozen waves", "§5 Local mass and wave cutoffs",
                       "§6 One indispensable start", "§5 Position", "§7 Exterior decay",
                       "§8 Local inversion"]
            numbers = ["2.11", "4.9", "2.9", "2.10", "5.14", "2.12"]
            targets = [(h, "section."+h[1]) for h in headers]
            targets += [("("+x+")", "equation."+x) for x in numbers]
            diagram_links(pdf.pages[page-1], boxes, top, caption, targets)
            require(sum(op == b"B" for _, op in pdf.pages[page-1].get_contents().operations)
                    == 9, "roadmap arrowhead count")
    print("Four figure targets above the captions. All figure calls, 14 in-diagram "
          "links and nine roadmap arrowheads checked.")
