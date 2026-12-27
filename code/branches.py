"""Shooting and slow ramps for the noncubic family with h=.015(1+s)u^2 cos u."""
from __future__ import annotations

import math

import numpy as np
from scipy.integrate import solve_ivp
from scipy.interpolate import CubicSpline
from scipy.optimize import brentq
from scipy.special import expit

from front import Equation, Evolution, Mesh, Trace, write_table

A0, SF, DELTA = .25, .40, .015
KAPPAS = (.8, .25, 0.)


def exponent(s, kappa):
    return np.sqrt(A0+SF+kappa*(s-SF))


def integrated(s, kappa):
    b0, b = exponent(0., kappa), exponent(s, kappa)
    if not kappa:
        return s*(b+(A0+.5*s)/b)
    return (2/kappa)*((1+1/kappa)*(b**3-b0**3)/3+(A0-b0**2/kappa)*(b-b0))


def departure(kappa):
    if kappa > .5:
        return brentq(lambda s: integrated(s, kappa)-2*s*math.sqrt(A0+s/2),
                      .025, SF, xtol=2.e-14)
    return SF if kappa else 2*SF


def limit(s, kappa, d):
    """X-C, V-c_b and the last maximizing start, at slow time s."""
    a, b = A0+s, exponent(s, kappa)
    if s < min(d, SF):
        return 0., 0., s
    r = 0. if kappa >= .5 else max(0., SF-(s-SF)/(1-2*kappa))
    n = math.sqrt(A0+(s+r)/2)
    return (integrated(r, kappa)+2*(s-r)*n-integrated(s, kappa),
            n+a/n-b-a/b, r)


def shoot(s, kappa, width, tol):
    """Simultaneous scalar Newton solves for sigma=2B²/b²-2.

    Propagate w=(P/b-1)/U and its derivative with respect to sigma from
    each end. The w equation has an attracting end in each integration
    direction even at the frozen crossing.
    """
    b = exponent(s, kappa)
    eta, eps_h = (A0+s)/b**2, DELTA*(1+s)/b**2
    if max(eta) >= 2 or max(eps_h) >= .05:
        raise ArithmeticError("outside explicit perturbation bound")
    sigma = np.zeros_like(s)
    for iteration in range(10):
        def ode(y, state):
            w, dw = np.split(state, 2)
            u = expit(-y)
            H = eps_h*u*math.cos(u)
            p = 1+u*w
            g = eta+u*(2+sigma+H)
            rhs = (2-3*u-g/p)*w+sigma+H
            var = (2-3*u-g/(p*p))*dw+1/p
            return np.concatenate((rhs, var))

        def propagate(y, wi, derivative):
            solution = solve_ivp(ode, (y, 0.), np.concatenate((wi, derivative)),
                                 method="DOP853", rtol=tol, atol=tol*.1)
            if not solution.success:
                raise ArithmeticError(solution.message)
            return np.split(solution.y[:, -1], 2)

        root = np.sqrt((1+eta)**2+4*(eta+2+sigma+eps_h*math.cos(1)))
        wL, dL = propagate(-width, (root-1-eta)/2-1, 1/root)
        wR, dR = propagate(width, -sigma/(2-eta), -1/(2-eta))
        jump = wL-wR
        if np.max(np.abs(jump)) < 4e-13:
            if max(abs(sigma)) > .03:
                raise ArithmeticError("computed coefficient outside contraction ball")
            return b*np.sqrt(1+sigma/2), b*(1+wL/2), jump
        sigma -= jump/(dL-dR)
    raise ArithmeticError("shooting did not converge")


def ramp(kappa, spline, T, dx, dt, scale):
    def rates(t, d):
        s = (t+d/2)/T
        B = float(spline(s))
        return A0+s, 2*B*B, DELTA*(1+s)
    mesh = Mesh(dx=dx, dt=dt, right=(.26*T+9*math.sqrt(2*T))*scale,
                left=(72+.008*T)*scale, cut=(70+.05*T)*scale)
    eq = Equation("implicit", lambda t: T*integrated(t/T, kappa), rates)
    flow = Evolution(eq, mesh, Trace())
    d = departure(kappa)
    rows = []
    for i in range(5, 101):
        s = i/100
        flow.run_to(T*s)
        z, v, slope = flow.level()
        b = exponent(s, kappa)
        shift, gap, r = limit(s, kappa, d)
        cb = b+(A0+s)/b
        rows.append(dict(kappa=kappa, T=T, dx=dx, dt=dt, s=s, d=d, r=r,
                         cb=cb, position_gap=z/T, speed_gap=v-cb, slope=slope,
                         limiting_position_gap=shift, limiting_speed_gap=gap))
    checks = dict(kappa=kappa, T=T, dx=dx, dt=dt, left=mesh.left, right=mesh.right,
                  cut=mesh.cut, **flow.checks())
    return rows, checks


def main():
    wave_rows, limits, pde, diagnostics = [], [], [], []
    for kappa in KAPPAS:
        s = np.linspace(0., 1., 129)
        B, slope, jump = shoot(s, kappa, 36., 2e-12)
        B0, _, _ = shoot(s, kappa, 25., 5e-10)
        interpolation = CubicSpline(s[::2], B[::2])
        for i, v in enumerate(s):
            wave_rows.append(dict(kappa=kappa, s=v, b=exponent(v, kappa), B=B[i],
                                  p_half=slope[i], residual=jump[i], shooting_delta=B0[i]-B[i],
                                  spline_delta=interpolation(v)-B[i]))
        d = departure(kappa)
        for v in np.unique(np.append(np.linspace(0., 1., 501), d)):
            shift, gap, r = limit(v, kappa, d)
            limits.append(dict(kappa=kappa, s=v, d=d, r=r,
                               position_gap=shift, speed_gap=gap))
        for T, refined in [(400, False), (1600, False), (1600, True), (6400, False)]:
            settings = ((CubicSpline(s, B), T, .0875, .04, 1.28) if refined
                        else (interpolation, T, .125, .08, 1.))
            rows, diag = ramp(kappa, *settings)
            pde.extend(rows)
            diagnostics.append(diag)
            print(kappa, d, T, refined, "end velocity gap", rows[-1]["speed_gap"],
                  "limit", gap, "max u at cut", diag["last_nonlinear"], flush=True)
    for name, rows in [("waves", wave_rows), ("limits", limits),
                       ("levels", pde), ("grids", diagnostics)]:
        write_table("branch_"+name, rows)


if __name__ == "__main__":
    main()
