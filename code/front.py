"""Deterministic quadrature of u_t=u_xx+u(1-u)(a+B*u+h*u**2*cos u).

An extension of the frozen manuscript's tilted heat-kernel discretization.
No limiting position or time of departure is used in the time steps. The
frame displacement, tail weight and right cutoff may be varied independently.
No file from the original manuscript is needed at run time.
"""
from __future__ import annotations

import csv
import math
from dataclasses import dataclass
from pathlib import Path
from typing import Callable

import numpy as np
from scipy.optimize import brentq
from scipy.special import erfc

ROOT = Path(__file__).resolve().parents[1]
Q = math.sqrt(0.5)
HALF = 0.5


def write_table(name, rows):
    path = ROOT / "data" / (name + ".csv")
    path.parent.mkdir(exist_ok=True)
    with path.open("w", newline="", encoding="ascii") as file:
        fields = list(rows[0])
        writer = csv.DictWriter(file, fields, lineterminator="\n")
        writer.writeheader()
        for row in rows:
            if list(row) != fields:
                raise ValueError("inconsistent columns in " + name)
            for val in row.values():
                if isinstance(val, (float, np.floating)) and not math.isfinite(val):
                    raise ArithmeticError(f"{name} contains a nonfinite value")
            writer.writerow({key: f"{val:.13g}" if isinstance(val, (float, np.floating))
                             else val for key, val in row.items()})


def power_speeds(s, alpha):
    a = s**alpha
    b = np.sqrt((1+a)/2)
    n = np.sqrt(a/(1+alpha))
    return b+a/b, (2+alpha)*n


def integrated_power(s, alpha):
    """Integral of b+a/b for the three illustrated power paths."""
    if alpha == 0.5:
        w = math.sqrt(1+math.sqrt(s))
        # Factored at w=1 to avoid cancellation near zero.
        return 4*Q*(w-1)*(9*w**4+9*w**3-16*w*w-16*w+14)/15
    if alpha == 1:
        return 2*Q*(1+(s-1)*math.sqrt(1+s))
    if alpha == 2:
        return Q*(3*s*math.sqrt(1+s*s)-math.asinh(s))/2
    raise ValueError("unsupported power")


@dataclass(frozen=True)
class Equation:
    name: str
    frame: Callable[[float], float]        # physical position
    rates: Callable[[float, float], tuple] # (a,B,h) on [t,t+dt]
    weight: float = Q


def power(alpha, T):
    def rates(t, dt):
        if dt == 0:
            a = (t/T)**alpha
        else:
            # Use exact slab averages, including the singular derivative at 0.
            left, right = t/T, (t+dt)/T
            if alpha == 0.5:
                a = (2/3)*(right+left+math.sqrt(right*left))/(math.sqrt(right)+math.sqrt(left))
            elif alpha == 1:
                a = (t+dt/2)/T
            else:
                a = ((t+dt/2)/T)**2 + (dt/T)**2/12
        return a, 1+a, 0.
    return Equation("power", lambda t: T*integrated_power(t/T, alpha), rates)


def nagumo(T, weight=Q):
    return Equation("nagumo", lambda t: Q*t*(1+t/T),
                    lambda t, dt: ((t+dt/2)/T, 1., 0.), weight)


def constant(a, b, weight=Q):
    return Equation("frozen", lambda t: (b+a/b)*t,
                    lambda t, dt: (a, 2*b*b, 0.), weight)


@dataclass(frozen=True)
class Trace:
    kind: str = "step"
    k: float = Q
    beta: float = 0.
    shift: float = 1.
    b: float = 0.
    log_amp: float = 0.
    phase: float = 0.

    def weighted(self, z, j):
        if self.kind == "step":
            return np.exp(j*np.minimum(z, 0))*np.heaviside(-z, HALF)
        if self.kind == "logistic":
            return np.exp(j*z - np.logaddexp(0, self.k*(z-self.phase)))
        if self.kind == "power":
            # Trace equals 1 on x<=0 and (1+x/shift)^beta exp(-k*x) on x>0.
            if self.beta > self.k*self.shift:
                raise ValueError("trace must be nonincreasing")
            x = np.maximum(z, 0.)
            return np.exp(j*z-self.k*x+self.beta*np.log1p(x/self.shift))
        if self.kind == "mixture":
            odds = np.logaddexp(self.b*(self.phase-z), self.log_amp-self.k*z)
            return np.exp(j*z - np.logaddexp(0, -odds))
        raise ValueError(self.kind)


@dataclass(frozen=True)
class Mesh:
    dx: float = 0.125
    dt: float = 0.08
    left: float = 64.
    right: float = 300.
    cut: float = 110.        # beyond this z, use the linearized reaction
    sigmas: float = 11.
    fourth: bool = True


def reaction(u, tau, a, B, h):
    """RK4 with exact linear amplification and both equilibria preserved."""
    if h == 0:
        def f(x):
            return x*(1-x)*(a+B*x)
    else:
        def f(x):
            return x*(1-x)*(a+x*(B+h*x*np.cos(x)))
    k1 = f(u)
    k2 = f(u+(tau/2)*k1)
    k3 = f(u+(tau/2)*k2)
    k4 = f(u+tau*k3)
    z = a*tau
    corr = math.expm1(z)-z*(1+z*(0.5+z*(1/6+z/24)))
    return u+(tau/6)*(k1+2*(k2+k3)+k4)+corr*u*(1-u)


_STENCIL = np.arange(-4, 5, dtype=float)
_INTERPOLATE = np.linalg.inv(np.vander(_STENCIL, increasing=True))


def observe(z, u, dx, theta, a, B, h):
    """Rightmost crossing and laboratory velocity from the PDE at the level."""
    idx = np.flatnonzero(u >= theta)
    if not len(idx) or idx[-1] < 4 or idx[-1] >= len(u)-5:
        raise ArithmeticError("level has left the interior")
    i = idx[-1]
    coef = _INTERPOLATE @ u[i-4:i+5]
    coef[0] -= theta
    poly = np.polynomial.polynomial.polyval
    if abs(coef[0]) < 2e-13:
        root = 0.
    elif abs(poly(1., coef)) < 2e-13:
        root = 1.
    else:
        root = brentq(lambda v: poly(v, coef), 0., 1., xtol=1e-13)
    d1 = coef[1:]*np.arange(1, 9)
    d2 = d1[1:]*np.arange(1, 8)
    ux, uxx = poly(root, d1)/dx, poly(root, d2)/dx**2
    f = theta*(1-theta)*(a+theta*(B+h*theta*math.cos(theta)))
    if ux >= -1.e-7:
        raise ArithmeticError("crossing has a degenerate slope")
    return z[i]+dx*root, -(uxx+f)/ux, -ux/(theta*(1-theta))


class Evolution:
    """Advance v(t,z)=exp(j*z)u(t,z+frame(t)) with a shifted Gaussian."""

    def __init__(self, eq, mesh, trace):
        self.eq, self.mesh, self.trace = eq, mesh, trace
        self.j = eq.weight
        dx, dt = mesh.dx, mesh.dt
        if dt/dx**2 < 1.95:
            raise ValueError("spatial spacing too large for Gaussian quadrature")
        self.z = dx*np.arange(-math.ceil(mesh.left/dx), math.ceil(mesh.right/dx)+1)
        self.cut = np.searchsorted(self.z, mesh.cut)
        self.local = self.z[:self.cut]
        if self.local.size < 10 or self.j*max(abs(self.local)) > 680:
            raise ValueError("invalid near-field grid")
        self.w = np.exp(self.j*self.local)
        self.undo = 1/self.w
        self.v = trace.weighted(self.z, self.j)
        self.stencils = {}
        for d in (dt, dt/2):
            radius = math.ceil((mesh.sigmas*math.sqrt(2*d)+5*d)/dx)
            nodes = dx*np.arange(-radius, radius+1)
            left = np.exp(self.j*(self.z[0]+nodes[:radius]))
            self.stencils[d] = radius, nodes, left
        self.i = 0
        self.lo, self.hi, self.boundary, self.linear_edge = 0., 1., 0., 0.

    def strang(self, v, t, d):
        a, B, h = self.eq.rates(t, d)
        move = self.eq.frame(t+d)-self.eq.frame(t)
        shift = move-2*self.j*d
        if abs(shift) > 5*d:
            raise ValueError("increase the Gaussian padding")
        r, nodes, left = self.stencils[d]
        amp = math.exp(a*d/2)
        if t == 0 and self.trace.kind == "step":
            # A reaction leaves the step unchanged. Integrate its first heat
            # step analytically, including the motion of the coordinate grid.
            out = np.zeros_like(v)
            mass = HALF*erfc((self.local+move)/(2*math.sqrt(d)))
            out[:self.cut] = self.w*reaction(mass, d/2, a, B, h)
            return out
        kernel = np.exp(-(nodes-shift)**2/(4*d))
        kernel *= math.exp(self.j*(self.j*d-move))/kernel.sum()
        ext = np.empty(len(v)+2*r)
        ext[:r], ext[-r:] = left, 0.
        ext[r:r+self.cut] = self.w*reaction(self.undo*v[:self.cut], d/2, a, B, h)
        ext[r+self.cut:-r] = amp*v[self.cut:]
        out = np.correlate(ext, kernel, mode="valid")
        out[:self.cut] = self.w*reaction(self.undo*out[:self.cut], d/2, a, B, h)
        out[self.cut:] *= amp
        return out

    @property
    def t(self):
        return self.i*self.mesh.dt

    def run_to(self, time):
        d = self.mesh.dt
        end = round(time/d)
        if end < self.i or abs(end*d-time) > 1.e-7:
            raise ValueError("requested time is not an available step")
        while self.i < end:
            full = self.strang(self.v, self.t, d)
            if self.mesh.fourth:
                mid = self.strang(self.v, self.t, d/2)
                fine = self.strang(mid, self.t+d/2, d/2)
                self.v = (4*fine-full)/3
            else:
                self.v = full
            self.i += 1
        return self.field()

    def field(self):
        if not np.isfinite(self.v).all():
            raise ArithmeticError(f"non-finite weighted field at step {self.i}")
        u = self.v[:self.cut]*self.undo
        self.lo, self.hi = min(self.lo, u.min()), max(self.hi, u.max())
        self.linear_edge = max(self.linear_edge, abs(u[-1]))
        self.boundary = max(self.boundary, abs(1-u[0]))
        return u

    def level(self, theta=HALF):
        return observe(self.local, self.field(), self.mesh.dx, theta,
                       *self.eq.rates(self.t, 0.))

    def checks(self):
        return dict(min_u=self.lo, max_u=self.hi, left_deficit=self.boundary,
                    last_nonlinear=self.linear_edge)
