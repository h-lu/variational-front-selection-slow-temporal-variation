"""Vector illustrations of the chord condition and of the three noncubic paths."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import os
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
os.environ.setdefault("MPLCONFIGDIR", str(ROOT / "build" / "mpl"))
import matplotlib as mpl
mpl.use("Agg")
from matplotlib import pyplot as plt
from matplotlib.lines import Line2D
import numpy as np


BLUE, RED, GREEN = "#1769a3", "#bc4813", "#008061"
INK, RULE = "#202833", "#808994"
WHEN = datetime(2026, 12, 27, tzinfo=timezone.utc)
mpl.rcParams.update({
    "font.family": "STIXGeneral", "mathtext.fontset": "stix",
    "font.size": 10, "axes.labelsize": 10, "axes.titlesize": 11,
    "legend.fontsize": 10, "legend.frameon": False,
    "axes.spines.top": False, "axes.spines.right": False,
    "axes.linewidth": .65, "lines.linewidth": 1.45,
    "xtick.major.size": 3, "ytick.major.size": 3,
    "xtick.major.width": .65, "ytick.major.width": .65,
    "axes.edgecolor": INK, "text.color": INK, "axes.labelcolor": INK,
    "xtick.color": INK, "ytick.color": INK, "pdf.fonttype": 42,
})


def save(fig, output, name):
    fig.savefig(output / (name + ".pdf"), metadata={
        "CreationDate": WHEN, "ModDate": WHEN, "Creator": "Matplotlib", "Title": name})
    plt.close(fig)


def prefix_figure():
    fig, axes = plt.subplots(1, 2, figsize=(5.25, 1.99))
    fig.subplots_adjust(bottom=.23, left=.102, right=.97, top=.83, wspace=.37)
    v = np.linspace(0., 1., 301)
    for sign, ax, label in zip(
            (-1, 1), axes, (r"$A(v)=(v+v^2)/2$", r"$A(v)=(3v-v^2)/2$")):
        growth = v + sign * v * (1-v)/2
        # The exact difference has constant sign in the open interval.
        assert np.all(sign * (growth[1:-1]-v[1:-1]) > 0)
        assert growth[0] == 0 and growth[-1] == 1
        ax.set_title(label, pad=4)
        ax.fill_between(v, growth, v, color="#deedf7" if sign < 0 else "#fae6da")
        ax.plot(v, v, color=INK, ls=(0, (4, 2)), lw=1.05)
        ax.plot(v, growth, color=BLUE if sign < 0 else RED)
        ax.scatter([0., 1.], [0., 1.], color=INK, s=10, zorder=4, clip_on=False)
        ax.set(xlim=(0, 1.02), ylim=(0, 1.03), xlabel=r"Slow time $v$",
               xticks=[0, .5, 1], yticks=[0, .5, 1],
               xticklabels=["0", "0.5", "1"], yticklabels=["0", "0.5", "1"])
        ax.set_ylabel(r"$A(v)$", rotation=90, labelpad=1.5)
    return fig


def data(name):
    return np.genfromtxt(ROOT / "data" / ("branch_" + name + ".csv"),
                         names=True, delimiter=",", encoding="ascii")


def branches_figure():
    limit, samples = data("limits"), data("levels")
    fig, ax = plt.subplots(figsize=(5.25, 2.91))
    fig.subplots_adjust(bottom=.18, left=.132, right=.974, top=.835)
    ax.axhline(0, lw=.55, color=RULE)
    ax.plot([.05, max(limit["d"])], [0, 0], color=INK, lw=.95)
    ax.axvline(.4, lw=1., ls=":", color=RULE)
    ax.text(.411, 7.48, r"$s_{\mathrm{f}}$", va="top", color=INK)
    handles = []
    paths = [(.8, BLUE, "D", "-", 1), (.25, RED, "s", (0, (4.5, 2)), 3),
             (0., GREEN, "^", (0, (4, 1.5, 1, 1.5)), 5)]
    for kappa, color, marker, style, start in paths:
        series = limit[limit["kappa"] == kappa]
        departure = series["d"][0]
        post = series[series["s"] >= departure]
        assert post["s"][0] == departure
        ax.plot(post["s"], 100 * post["speed_gap"], color=color, ls=style)
        # At the corner the solid dot denotes the right derivative.
        if kappa == .8:
            for y, fill in [(0., "white"), (post["speed_gap"][0]*100, color)]:
                ax.plot(departure, y, marker="o", ms=4., mfc=fill, mec=color, zorder=6)
        sim = samples[(samples["kappa"] == kappa) & (samples["T"] == 6400)]
        assert len(sim) == 96
        shown = sim[start::8]
        assert len(shown) == 12
        ax.plot(shown["s"], 100 * shown["speed_gap"], marker=marker, ls="none",
                mec=color, mfc="white", ms=3.8, mew=.95, zorder=5)
        handles.append(Line2D([], [], color=color, ls=style, marker=marker,
                              mfc="white", mec=color, mew=.95, ms=4.,
                              label=rf"$\kappa={kappa:g}$"))
    ax.set(xlim=(.03, 1.018), ylim=(-5.35, 7.8), yticks=[-4, -2, 0, 2, 4, 6],
           xticks=[.1, .2, .4, .6, .8, 1], xlabel=r"Slow time $s$",
           ylabel=r"$100\,\times$ speed difference")
    fig.legend(handles=handles, loc="upper center", ncol=3, columnspacing=1.5,
               bbox_to_anchor=(.543, 1.008))
    return fig


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / "figures")
    out = parser.parse_args().output
    out.mkdir(exist_ok=True, parents=True)
    save(prefix_figure(), out, "prefix")
    save(branches_figure(), out, "branches")
