"""Numerical cross-checks of the three paths, printed table and displayed samples."""
from __future__ import annotations

from functools import lru_cache
import json
import math
import re

import numpy as np
from scipy.integrate import quad, solve_bvp
from scipy.interpolate import CubicSpline
from scipy.special import expit

import branches
from front import Equation, Evolution, Mesh, Trace
from provenance import EVIDENCE, ROOT, require, tables

KAPPAS = (0.8, 0.25, 0.0)


def exponent(s, k):
    return math.sqrt(0.65+k*(s-0.4))


def speed(s, k):
    b = exponent(s,k)
    return b+(0.25+s)/b


@lru_cache(None)
def integrated(s, k):
    # Independent of the closed form and its cancellation near zero.
    return quad(speed, 0, s, args=(k,), epsabs=1.e-13, epsrel=1.e-13)[0]


def prediction(s,k):
    # The first value is the centre of the exact sign bracket in check_rules.py.
    d = {0.8: 0.2036450648514, 0.25: 0.4, 0.: 0.8}[k]
    if s < min(d,0.4):
        return d, s, 0., 0.
    # Solve b(r)^2 = 1/4+(r+s)/2, with the left endpoint when appropriate.
    r = 0. if k == 0.8 else max(0., (0.4*(1-k)-s/2)/(0.5-k))
    n = math.sqrt(0.25+(s+r)/2)
    return d, r, integrated(r,k)+2*(s-r)*n-integrated(s,k), n+(0.25+s)/n-speed(s,k)


def controls(data):
    spec = json.loads((EVIDENCE / "inputs.json").read_text())
    model = spec["model"]
    require(tuple(model["kappas"]) == branches.KAPPAS == KAPPAS, "families")
    require((model["delta"],model["a0"],model["s_f"]) ==
            (branches.DELTA,branches.A0,branches.SF) == (0.015,0.25,0.4), "inputs")
    require(Trace().kind == "step" and Mesh().fourth and Mesh().sigmas == 11, "defaults")
    for row in data["grids"]:
        T = row["T"]
        scale = spec["mesh"]["refined" if row["dt"] < 0.08 else "main"]["scale"]
        limits = (72+.008*T, .26*T+9*math.sqrt(2*T), 70+.05*T)
        actual = [row[col] for col in ("left","right","cut")]
        require(np.allclose(actual, np.multiply(scale,limits), atol=1.e-11, rtol=1.e-12),
                "spatial limits")
        require(row["left_deficit"] < 3.e-14 and row["last_nonlinear"] < 1.e-30,
                "boundary diagnostics")
        require(row["min_u"] >= -1.e-12 and row["max_u"] <= 1+1.e-12, "range")
    require(all(row["slope"] > 0 for row in data["levels"]), "half-height slopes")
    log = (EVIDENCE/"branches.log.txt").read_text().splitlines()
    for r,line in zip(data["grids"],log,strict=True):
        k, d, T, refined, _, _, _, v, _, limit, *_, cut = line.split()
        require((float(k),float(T),refined) ==
                (r["kappa"],r["T"],str(r["dt"] == .04)), "log key")
        last, = (p for p in data["levels"] if p["s"] == 1 and
                 all(p[key] == r[key] for key in ("T","kappa","dt","dx")))
        for val,stored in [(d,last["d"]), (v,last["speed_gap"]),
                           (limit,last["limiting_speed_gap"]), (cut,r["last_nonlinear"])]:
            require(float(format(float(val),".13g")) == stored, "historical log: "+line)
    print("All mesh extents, observation slopes and 12 historical terminal records agree.")


def all_predictions(data):
    errors = []
    for key,prefix in (("limits",""), ("levels","limiting_")):
        for row in data[key]:
            s,k = row["s"],row["kappa"]
            result = prediction(s,k)
            fields = ("d","r",prefix+"position_gap",prefix+"speed_gap")
            errors.extend(abs(row[field]-v) for field,v in zip(fields,result))
            if key == "levels":
                errors.append(abs(row["cb"]-speed(s,k)))
    require(max(errors) < 2.e-12, "limiting predictions")
    n = len(data["limits"])+len(data["levels"])
    print(f"Recomputed the predictions in {n} rows by quadrature. Max discrepancy {max(errors):.3g}.")


def independent_wave(k, s):
    """Solve for sigma as a free parameter by two-point collocation, without shooting."""
    b = exponent(s,k)
    eta = (.25+s)/b**2
    scale = .015*(1+s)/b**2

    def ode(y,w,p):
        u = expit(-y)
        H = scale*u*np.cos(u)
        R = u*w/(1+u*w)*((eta+2*u)*w-p[0]-H)
        return (2-eta-5*u)*w + p[0] + H + R

    def ends(left,right,p):
        v = 1+left[0]
        return np.array([v*v+(1+eta)*v-(eta+2+p[0]+scale*math.cos(1)),
                         (2-eta)*right[0]+p[0]])

    grid = np.linspace(-30,30,121)
    sol = solve_bvp(ode,ends,grid,np.zeros((1,len(grid))),p=[0.],tol=2.e-10,
                    bc_tol=1.e-12,max_nodes=6000)
    require(sol.success and abs(sol.p[0]) < .03, "collocation: "+sol.message)
    return b*math.sqrt(1+sol.p[0]/2), b*(1+sol.sol(0.)[0]/2)


def wave_table(data):
    rows = data["waves"]
    def largest(field):
        return max(abs(row[field]) for row in rows)

    require(largest("residual") < 4e-13 and largest("spline_delta") < 3e-8 and
            largest("shooting_delta") < 2e-14, "shooting data")
    print("Max stored absolute residual, width/tolerance change and interpolation change:",
          *(f"{largest(key):.8g}" for key in ("residual","shooting_delta","spline_delta")))
    splines = {}
    wave_diffs, crossing_diffs = [], []
    for k in KAPPAS:
        family = sorted((r for r in rows if r["kappa"] == k), key=lambda row: row["s"])
        x = np.array([r["s"] for r in family])
        B = np.array([r["B"] for r in family])
        b = np.array([exponent(s,k) for s in x])
        require(max(abs(b-[r["b"] for r in family])) < 1.e-12, "exponents")
        require(max(abs(2*(B/b)**2-2)) < .03, "coefficient bound")
        spline = CubicSpline(x[::2],B[::2])
        stored = np.array([r["spline_delta"] for r in family])
        require(max(abs(spline(x)-B-stored)) < 2.e-12, "recomputed interpolation delta")
        require(max(abs(spline(x)-B)) < 3.e-8, "interpolation bound")
        splines[k] = spline
        for j in (0,51,52,128):
            other_B, slope = independent_wave(k,x[j])
            wave_diffs.extend([abs(B[j]-other_B),abs(family[j]["p_half"]-slope)])
        crossing_diffs.append(abs(spline(.4)-independent_wave(k,.4)[0]))
    require(max(wave_diffs) < 3.e-10 and max(crossing_diffs) < 3.e-8, "collocation")
    print(f"Two-point collocation at 12 stored nodes, max B or slope gap {max(wave_diffs):.3g}.")
    print(f"Three extra collocations at s=0.4, max gap to spline {max(crossing_diffs):.3g}.")
    return splines
def short_runs(data,splines):
    # Reconstruct a small prefix from rounded B, evaluating the frame by
    # quadrature. Use the original heat/reaction operator and detector.
    errors = []
    T = 400
    for k in KAPPAS:
        def rates(t,d):
            s = (t+d/2)/T
            return .25+s, 2*float(splines[k](s))**2, .015*(1+s)
        eq = Equation("implicit", lambda t: T*integrated(t/T,k), rates)
        mesh = Mesh(left=72+.008*T, right=.26*T+9*math.sqrt(2*T), cut=70+.05*T)
        run = Evolution(eq,mesh,Trace())
        for s in (.05,.06):
            row, = (r for r in data["levels"]
                    if (r["kappa"],r["T"],r["s"]) == (k,T,s))
            run.run_to(T*s)
            z,v,p = run.level()
            errors.extend([abs(z/T-row["position_gap"]), abs(p-row["slope"]),
                           abs(v-speed(s,k)-row["speed_gap"])])
    require(max(errors) < 2.e-10, "PDE prefix")
    print(f"Three short T=400 runs through s=0.06, 18 values. Max difference {max(errors):.3g}.")


def table(data):
    source = (ROOT/"paper/computation.tex").read_text()
    rows = re.findall(r"(?m)^\s*\$([0-9.]+)\$\s*&\s*\$([^$]+)\$\s*&\s*\$([^$]+)\$"
                      r"\s*&\s*\$([^$]+)\$",source)
    expected = []
    for k in KAPPAS:
        coarse, fine = [{r["s"]:r["speed_gap"] for r in data["levels"]
                         if (r["kappa"],r["T"],r["dt"]) == (k,1600,d)} for d in (.08,.04)]
        require(len(coarse) == 96 and coarse.keys() == fine.keys(), "paired samples")
        when = max(coarse, key=lambda s: abs(coarse[s]-fine[s]))
        gap = abs(coarse[when]-fine[when])
        require(when == (.56 if k == 0 else 1.), "sampling time of maximum change")
        end, = (r for r in data["levels"] if (r["kappa"],r["T"],r["s"]) == (k,6400,1))
        mant, exp = f"{gap:.2e}".split("e")
        expected.append((f"{k:g}", f"{end['speed_gap']:.5f}", f"{prediction(1.,k)[3]:.5f}",
                         mant + r"\cdot10^{" + str(int(exp))+"}"))
        print(f"kappa={k:g}: T=6400 gap {end['speed_gap']:.11g}, "
              f"limit {end['limiting_speed_gap']:.11g}, refinement change {gap:.9g} at {when:g}.")
    require(rows == expected, f"Table 1 differs from computed values: {rows} vs {expected}")
    require(r"3\cdot10^{-8}" in source and "0.06,0.08,0.10" in source,
            "Appendix B interpolation or sampling text")
    require("0.2036450648513" in source and "0.2036450648515" in source, "printed bracket")
    print("Printed rows, interpolation bound, sampling offsets and crossing bracket agree.")


def figure_data(data):
    from figures import prefix_figure, branches_figure, plt
    prefix = prefix_figure()
    for axis,i in zip(prefix.axes,(0,1),strict=True):
        chord,curve = axis.lines
        v,A = curve.get_data()
        require(np.array_equal(chord.get_xdata(),v) and np.array_equal(chord.get_ydata(),v)
                and np.allclose(A, (v+v*v)/2 if i == 0 else (3*v-v*v)/2, rtol=0,atol=5e-16),
                "Figure 1 points")
    plt.close(prefix)
    figure = branches_figure()
    ax, = figure.axes
    require("100" in ax.get_ylabel(), "ordinate factor")
    markers = {"D":(.8,6), "s":(.25,8), "^":(0.,10)}
    colors = {"D":"#1769a3","s":"#bc4813","^":"#008061"}
    for marker,(k,offset) in markers.items():
        points, = (line for line in ax.lines if line.get_marker() == marker)
        require(points.get_markeredgecolor()==colors[marker], "symbol color")
        x,y = points.get_data()
        samples = {r["s"]:r["speed_gap"] for r in data["levels"]
                   if r["kappa"] == k and r["T"] == 6400}
        require(list(x) == [(offset+8*i)/100 for i in range(12)], "sample abscissae")
        require(np.array_equal(y,[100*samples[t] for t in x]), "sample ordinates")
        line, = (item for item in ax.lines
                 if len(item.get_xdata()) > 12 and item.get_color() == points.get_markeredgecolor())
        times,gaps = line.get_data()
        d = prediction(1.,k)[0]
        require(abs(times[0]-d) < 2e-13 and times[-1] == 1
                and np.all(np.diff(times) > 0), "start and end of limiting curve")
        require(max(abs(gaps[i]-100*prediction(s,k)[3]) for i,s in enumerate(times))
                < 1e-9, "limiting curve")
    dots = [line for line in ax.lines if line.get_marker()=="o"]
    d = prediction(1.,.8)[0]
    require(len(dots)==2 and all(line.get_xdata()[0] == d for line in dots), "jump times")
    require(dots[0].get_markerfacecolor()=="white" and dots[0].get_ydata()[0]==0 and
            dots[1].get_markerfacecolor()!="white" and
            abs(dots[1].get_ydata()[0]-100*prediction(d,.8)[3])<1.e-9, "jump symbols")
    plt.close(figure)
    print("Both figures checked before rendering, including 36 samples and both jump symbols.")


if __name__ == "__main__":
    rows = tables()
    controls(rows)
    all_predictions(rows)
    spline_data = wave_table(rows)
    short_runs(rows,spline_data)
    table(rows)
    figure_data(rows)
