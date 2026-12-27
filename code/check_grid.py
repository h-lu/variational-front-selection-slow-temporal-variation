"""Check the limiting grid and the separation of its endpoints from level samples."""
from collections import defaultdict
import csv
from fractions import Fraction as Q

from branches import KAPPAS, SF, limit
from figures import branches_figure, plt
from provenance import ROOT, require


def rows(which):
    with (ROOT / "data" / f"branch_{which}.csv").open(newline="", encoding="ascii") as f:
        for row in csv.DictReader(f):
            yield {k: Q(v) for k, v in row.items()}


def check():
    # Work with the exact decimal fields, including the stored extra knot.
    series = defaultdict(list)
    for row in rows("limits"):
        series[row["kappa"]].append(row)
    kappas = [Q(str(k)) for k in KAPPAS]
    require(set(series) == set(kappas) == {Q(4, 5), Q(1, 4), Q(0)}, "paths")
    regular = {Q(i, 500) for i in range(1, 501)}
    for k in kappas:
        path = series[k]
        d, = {r["d"] for r in path}
        expected = regular | {Q(0), d}
        require([r["s"] for r in path] == sorted(expected), "endpoint or knot multiplicity")
        require((d not in regular) == (k == Q(4, 5)), "extra knot")
        require(Q(1, 500) < min(d, Q(str(SF))), "initial branch interval")
        for row in path[:2]:
            s = float(row["s"])
            require(row["position_gap"] == row["speed_gap"] == 0 and row["r"] == row["s"],
                    "stored initial values")
            require(limit(s, float(k), float(d)) == (0., 0., s), "initial branch formula")
        print(f"kappa={float(k):g}: {len(path)} limiting times, including 0 and d={float(d):.13g}. "
              "Both gaps zero at 0 and 1/500.")

    samples = defaultdict(list)
    for row in rows("levels"):
        key = tuple(row[c] for c in ("kappa", "T", "dx", "dt"))
        samples[key].append(row["s"])
    require(len(samples) == 12 and {k[0] for k in samples} == set(kappas), "finite runs")
    require(all(times == [Q(i, 100) for i in range(5, 101)] for times in samples.values()),
            "finite observation times")
    print("Each of 12 sets of 96 level observations starts at 0.05 and ends at 1.")

    figure = branches_figure()
    try:
        axes, = figure.axes
        left, right = axes.get_xlim()
        require(0 < left < .05 and right >= 1, "branches.pdf window")
        markers = {line.get_marker(): list(line.get_xdata()) for line in axes.lines
                   if line.get_marker() in ("D", "s", "^")}
        require(set(markers) == {"D", "s", "^"}, "finite marker sets")
        for marker, initial in (("D", 6), ("s", 8), ("^", 10)):
            require(markers[marker] == [(initial + 8*j)/100 for j in range(12)],
                    "marker times "+marker)
        print(f"branches.pdf covers [{left:g}, {right:g}]. The three marker sets start at "
              "0.06, 0.08 and 0.10. No plotted point at s=0.")
    finally:
        plt.close(figure)
    print("Grid conventions only. No PDE evolution or numerical error bound.")


if __name__ == "__main__":
    check()
