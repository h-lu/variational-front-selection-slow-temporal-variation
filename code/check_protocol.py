"""Targeted checks of Appendix B. No long PDE run.

Re-evaluate the shooting values before decimal output. Compare against a separate
spline representation, then exercise the actual ramp constructor and split step
on each mesh with a direct summation and a distinct interpolation routine.
"""
from dataclasses import replace
import math
from unittest.mock import patch

import numpy as np
from scipy.integrate import quad
from scipy.interpolate import BarycentricInterpolator, CubicSpline, make_interp_spline
from scipy.optimize import bisect
from scipy.special import erfc

import branches
import front
from provenance import ROOT, require, tables


def shooting(k, rows):
    x = np.arange(129) / 128
    ref = [row for row in rows if row["kappa"] == k]
    require(np.array_equal(x, [row["s"] for row in ref]), "time nodes and order")
    starts = []
    integrate = branches.solve_ivp

    def observed(rhs, times, y0, **options):
        require(options["method"] == "DOP853" and options["rtol"] == 2.e-12
                and options["atol"] == 2.e-13, "shooting method or tolerances")
        require(abs(times[0]) == 36 and times[1] == 0 and len(y0) == 2*len(x),
                "two IVPs and sensitivities")
        starts.append((times[0], y0.copy()))
        return integrate(rhs, times, y0, **options)

    with patch.object(branches, "solve_ivp", observed):
        B, slope, residual = branches.shoot(x, k, 36., 2.e-12)
    count = len(starts)//2
    require(count == {.8:4,.25:5,0.:5}[k] and [n for n, y in starts] == [-36,36]*count,
            "Newton evaluations")
    b2 = .65+k*(x-.4)
    eta = (.25+x)/b2
    # Recover sigma from the right-hand initialization at each iteration.
    for i in range(count):
        w, dw = np.split(starts[2*i+1][1],2)
        sig = -w*(2-eta)
        if not i:
            require(np.max(abs(sig)) == 0, "Newton start")
        root = np.sqrt((1+eta)**2+4*(eta+2+sig+.015*(1+x)*math.cos(1)/b2))
        left = np.concatenate(((root-1-eta)/2-1,1/root))
        require(max(abs(left-starts[2*i][1])) < 4.e-15, "left initial values")
        require(max(abs(1+dw*(2-eta))) < 2.e-14, "right derivative")
    require(max(abs(residual)) < 4.e-13 and max(abs(sig)) < .03 and
            max(abs(B-np.sqrt(b2*(1+sig/2)))) < 2.e-15, "Newton stop or conversion")

    coarse = CubicSpline(x[::2],B[::2])  # the historical constructor
    fit = make_interp_spline(x[::2],B[::2],bc_type="not-a-knot")
    fine = make_interp_spline(x,B,bc_type="not-a-knot")
    grid = np.arange(1025)/1024
    require(max(abs(fit(grid)-coarse(grid))) < 3.e-15 and
            max(abs(fine(grid)-CubicSpline(x,B)(grid))) < 3.e-15,
            "B-spline and piecewise polynomial mismatch")
    difference = coarse(x)-B
    index = int(np.argmax(abs(difference)))
    natural = CubicSpline(x[::2],B[::2],bc_type="natural")(x)-B
    require(index == (127 if k == 0 else 1) and max(abs(difference)) < 3.e-8 and
            max(abs(difference[::2])) < 1.e-15, "comparison set")
    if k == .8:
        require(index == 1 and max(abs(natural)) > 9.e-6, "endpoint negative control")
    # Compare before and after the exact output convention. The second width
    # is a diagnostic stored in the old table and is not used for the spline.
    loose, _, _ = branches.shoot(x,k,25.,5.e-10)
    products = {"B":B, "p_half":slope, "residual":residual,
                "spline_delta":difference, "shooting_delta":loose-B}
    for key, values in products.items():
        for i,value in enumerate(values):
            require(float(format(value,".13g"))==ref[i][key], f"recorded {key} at {k}, {i}")
    print(f"kappa={k:g}, {count} Newton evaluations, 129 nodes. "
          f"Max residual {max(abs(residual)):.6g}, spline error on nodes {max(abs(difference)):.9g} "
          f"at {index}/128, natural control {max(abs(natural)):.9g}.")
    return [(coarse,fit),(CubicSpline(x,B),fine)]


def setup(k, spline, T, dx, dt, scale):
    """Keep the actual equation, mesh and initial vector. Stop before the long loop."""
    class Ready(Exception):
        pass

    captured = []

    def capture(flow, end):
        require(end == .05*T, "first sample time")
        captured.append(flow)
        raise Ready

    with patch.object(front.Evolution, "run_to", capture):
        try:
            branches.ramp(k,spline,T,dx,dt,scale)
        except Ready:
            pass
    (flow,) = captured
    return flow


def rk(u, duration, s, spline):
    """Physical update, explicit stages, and direct polynomial subtraction."""
    a, B, h = .25+s, float(spline(s)), .015*(1+s)
    def increment(v):
        return duration*v*(1-v)*(a+2*B**2*v+h*v**2*np.cos(v))
    k1 = increment(u)
    k2 = increment(u+k1/2)
    k3 = increment(u+k2/2)
    k4 = increment(u+k3)
    z = duration*a
    correction = math.exp(z)-sum(z**i/math.factorial(i) for i in range(5))
    return u+(k1+2*k2+2*k3+k4)/6+correction*u*(1-u)


def direct_split(field,t,l,z,dx,cut,T,spline,k):
    """An independent quadrature of the shifted Gaussian, without np.correlate."""
    j = 1/math.sqrt(2)
    def frame_speed(v):
        exponent = math.sqrt(.65+k*(v/T-.4))
        return exponent+(.25+v/T)/exponent
    displacement = quad(frame_speed,t,t+l,epsabs=1.e-12,epsrel=1.e-12)[0]
    s = (t+l/2)/T
    mask = z < cut
    weight = np.exp(j*z[mask])

    def react(tilted):
        new = tilted*math.exp((.25+s)*l/2)
        new[mask] = weight*rk(tilted[mask]/weight,l/2,s,spline)
        return new

    if t == 0:
        result = np.zeros_like(field)
        result[mask] = weight*erfc((z[mask]+displacement)/math.sqrt(4*l))/2
    else:
        initial = react(field)
        radius = math.ceil((11*math.sqrt(2*l)+5*l)/dx)
        result = np.zeros_like(field)
        norm = 0.
        for offset in range(-radius,radius+1):
            y = offset*dx
            gaussian = math.exp(-(y-displacement+2*j*l)**2/(4*l))
            norm += gaussian
            if offset < 0:
                result[:-offset] += gaussian*np.exp(j*(z[:-offset]+y))
                result[-offset:] += gaussian*initial[:offset]
            elif offset > 0:
                result[:-offset] += gaussian*initial[offset:]
            else:
                result += gaussian*initial
        result *= math.exp(j*j*l-j*displacement)/norm
    return react(result)


def marker(flow, T, spline):
    """Same nine nodes, barycentric form, bisection and analytic derivatives."""
    z = flow.local
    physical = flow.v[:len(z)]*np.exp(-z/math.sqrt(2))
    ix = np.flatnonzero(physical >= .5)[-1]
    cells = np.arange(-4,5)
    poly = BarycentricInterpolator(cells, physical[ix+cells], rng=0)
    root = bisect(lambda x: float(poly(x))-.5, 0., 1., xtol=1.e-14)
    dx = flow.mesh.dx
    ux = float(poly.derivative(root,1))/dx
    uxx = float(poly.derivative(root,2))/dx**2
    s = flow.t/T
    f = (.25+s+float(spline(s))**2+.015*(1+s)*.25*math.cos(.5))/4
    return np.array([z[ix]+dx*root,-(uxx+f)/ux,-4*ux])


def advance(k, pair, T, dx, dt, scale):
    stored, spline = pair
    flow = setup(k,stored,T,dx,dt,scale)
    left = math.ceil((72+.008*T)*scale/dx)
    right = math.ceil((.26*T+9*math.sqrt(2*T))*scale/dx)
    z = dx*np.arange(-left,right+1)
    cut = (70+.05*T)*scale
    require(np.array_equal(z,flow.z) and np.array_equal(z[z<cut],flow.local),
            "rounding and strict cutoff")
    for d in (dt,dt/2):
        radius, nodes, _ = flow.stencils[d]
        require(radius==math.ceil((11*math.sqrt(2*d)+5*d)/dx) and
                np.array_equal(nodes,dx*np.arange(-radius,radius+1)), "stencil")
    require(np.isfinite(flow.v).all() and flow.v[left] == .5, "step at the origin")
    original_rate = flow.eq.rates
    times = []
    def rates(t,d):
        times.append((t,d))
        return original_rate(t,d)
    flow.eq = replace(flow.eq,rates=rates)
    errors, detector = [], []
    for initial in (True,False):
        if not initial:
            # A positive tilted test field probes the right linear region
            # without the underflow of a finite-time step near the cutoff.
            flow.i = round(.4*T/dt)
            flow.v = np.exp(z/math.sqrt(2)-np.logaddexp(0.,.78*(z-.033)))
        t, initial_field = flow.t, flow.v.copy()
        def split(field,time,length):
            return direct_split(field,time,length,z,dx,cut,T,spline,k)
        full = split(initial_field,t,dt)
        half = split(initial_field,t,dt/2)
        two = split(half,t+dt/2,dt/2)
        expected = (4*two-full)/3
        times.clear()
        calls = []
        oldreaction = front.reaction
        def reaction(u,d,a,B,h):
            calls.append((d,a,B,h))
            return oldreaction(u,d,a,B,h)
        with patch.object(front,"reaction",reaction):
            flow.run_to(t+dt)
        require(times == [(t,dt),(t,dt/2),(t+dt/2,dt/2)], "split intervals")
        wanted = []
        for start,d in times:
            s = (start+d/2)/T
            wanted.extend([(d/2,.25+s,2*float(spline(s))**2,.015*(1+s))] *
                          (1 if start==0 else 2))
        require(np.allclose(calls,wanted,atol=8.e-15,rtol=0), "reaction midpoint")
        errors.append(float(np.max(abs(expected-flow.v))))
        computed = flow.level()
        require(times[-1]==(flow.t,0.), "observation time")
        detector.extend(abs(marker(flow,T,spline)-computed))
    return errors,detector


def run():
    data = tables()
    errors,detector = [],[]
    for k in (.8,.25,0.):
        splines = shooting(k,data["waves"])
        for grid in data["grids"]:
            if grid["kappa"] != k:
                continue
            refined = grid["dt"] < .08
            controls = (.0875,.04,1.28) if refined else (.125,.08,1.)
            err,obs = advance(k,splines[int(refined)],int(grid["T"]),*controls)
            errors.extend(err)
            detector.extend(obs)
    require(len(errors)==24 and len(detector)==72, "split scope")
    print(f"12 meshes, initial step and smooth test on each. Max tilted field gap {max(errors):.4g}.")
    print(f"24 nine-node checks, max position, velocity or slope gap {max(detector):.4g}.")
    require(max(errors)<3.e-10 and max(detector)<3.e-10, "independent update or marker")
    tex = " ".join((ROOT/"paper/computation.tex").read_text().split())
    fragments = [r"\eqref{eq:shootode}",r"\eqref{eq:betaerror}",r"s_i=i/128",
                 r"\frac{D_L-1-\eta}{2}-1,\frac1{D_L}",
                 r"-\frac{\sigma}{2-\eta},-\frac1{2-\eta}",
                 r"(2-3u-g_0/p_0^2)\partial_\sigma w+1/p_0",
                 r"2\cdot10^{-12}",r"2\cdot10^{-13}",r"4\cdot10^{-13}",
                 "not-a-knot",r"\max_{0\le i\le128}|B_{65}(s_i)-B_i|",
                 r"s=(t+l/2)/T",r"4 S_{l/2}(t+l/2)\circ S_{l/2}(t)-S_l(t)",
                 r"11\sqrt{2l}+5l",r"z<70+0.05T","96 paired times",
                 r"u_x<-10^{-7}",r"s=i/500","no certified error bounds"]
    for snippet in fragments:
        require(snippet in tex, "method wording "+snippet)
    print("Appendix B protocol locators present. The tests supply no PDE error bound.")


if __name__ == "__main__":
    run()
