"""Algebra in the proofs. These identities do not check limit or comparison arguments."""
import sympy as sp
from provenance import require


def zero(label, expression):
    reduced = sp.simplify(sp.factor(sp.together(expression)))
    require(reduced == 0, f"{label}: {reduced}")
    print("Identity:", label)


def slopes():
    u, g, gu, p, py, pyy, q, qy = sp.symbols("u g gu p py pyy Q Qy")
    J, E = u*(1-u), 1-2*u

    def dy(expr):
        return (-J*sp.diff(expr, u) - J*gu*sp.diff(expr, g) +
                py*sp.diff(expr, p) + pyy*sp.diff(expr, py) + qy*sp.diff(expr, q))

    xp = -py + E*p + g/p
    xq = -qy + E*q + g/q
    zero("inverse height equation", (p*dy(-J*p) + g*J)/(J*p) - xp)
    pt = p**2*pyy + (g-E*p**2)*py + p*(gu-2*p**2)*J
    zero("slope at fixed height", -p**2*dy(xp) - pt)
    W, D = 1/p-1/q, p*q
    zero("flux in the reciprocal comparison", xp-xq-dy(D*W)-(g-E*D)*W)

    # v=-u_x and F=F(u). Substitute the PDE before factoring.
    f, fu, F, F1, F2, w, R, Rx, Rxx = sp.symbols("f f_u F F1 F2 w R Rx Rxx")
    defect = fu*(w+F) - F1*f + F2*(w+F)**2
    derivative = (fu*F-f*F1)/F**2
    zero("defect residual", defect-(fu+F2*(w+2*F))*w-F**2*(derivative+F2))
    ux = -R*F
    uxx = -Rx*F-R*F1*ux
    vxx = Rxx*F + 2*Rx*F1*ux + R*(F2*ux**2 + F1*uxx)
    rt = (vxx + fu*R*F - R*F1*(uxx+f))/F
    zero("normalized derivative in physical space",
         rt - Rxx + 2*F1*R*Rx - R*F*(derivative+F2*R**2))
    z, l, v, a, k = sp.symbols("z lambda v a k")
    trial = sp.exp(-v*z/2)*sp.sin(k*z)
    zero("moving Dirichlet trial", (a-l**2)*trial - v*sp.diff(trial,z)
         - sp.diff(trial,z,2) - a*trial - (v**2/4+k**2-l**2)*trial)


def waves():
    b, eta, u, w, sig, H = sp.symbols("b eta u w sigma H")
    P = b*(1+u*w)
    g = b**2*(eta + u*(2+sig+H))
    rhs = (1-2*u)*P + g/P - b*(1+eta)
    correction = u*w*((eta+2*u)*w-sig-H)/(1+u*w)
    wy = (2-eta-5*u)*w + sig + H + correction
    zero("noncubic substitution", b*u*(wy-(1-u)*w)-rhs)
    zero("shooting equation", wy-((2-3*u-g/(b*P))*w+sig+H))
    zero("Newton coefficient of the slope derivative",
         sp.diff(wy,w) - (2-3*u-g/P**2))
    zero("Newton inhomogeneous term", sp.diff(wy,sig)-b/P)
    zero("integrating factor", -u*(1-u)*((2-eta)/u-(3+eta)/(1-u))
         -(5*u-(2-eta)))
    m, Hmax = sp.Rational(3,100), sp.Rational(1,20)
    r = m*(5*m+Hmax)/(1-m)
    bound = max(Hmax/5+2*r, 2*(Hmax+r)/5)
    contraction = 2*(10*m+Hmax+r)/(1-m)
    require(r < sp.Rational(62,10000) and bound < m and
            contraction < sp.Rational(74,100), "contraction margins")
    print(f"Rational bounds: R/u <= {r}, image norm <= {bound}, contraction <= {contraction}")


def paths():
    a, b, k, l, r, s, B = sp.symbols("a b k lambda r s B", positive=True)
    q = sp.sqrt(2)/2
    L = sp.sqrt(2)*s**sp.Rational(3,2)
    C = s*(q+s/(2*q))
    E = k*s + (s**2/2-B)/k
    zero("Nagumo contact", C-L-q*s*(1-sp.sqrt(s))**2)
    zero("early affine crossing", k*(E-C)+B-(q-k)*s*(s/(2*q)-k))
    zero("late affine crossing", k*(E-L)+B-s*(sp.sqrt(s/2)-k)**2)
    zero("jump in velocity", sp.diff(E-C,s).subs(s,2*q*k) - q + k)
    zero("derivative at a proposed launch", b+a/b-l-a/l-(b-l)*(1-a/(b*l)))
    zero("sign test for arrival",
         (l+a/l-b-a/b)*(l*b)*(a+b*l)-(b-l)*(a**2-b**2*l**2))
    sf, kap = sp.symbols("s_f kappa")
    G = sf + kap*(r-sf)-(r+s)/2
    zero("interior launch", G.subs(r,sf-(s-sf)/(1-2*kap)))
    alpha = sp.symbols("alpha", positive=True)
    zero("turning point for a power", a**2-(1+a)*a/(2*(1+alpha))
         -a*((1+2*alpha)*a-1)/(2*(1+alpha)))


def comparison_and_phase():
    """New calculations in the proof and the final fixed-trace example."""
    u, s, p, py, g = sp.symbols("u s p py g")
    J = u*(1-u)
    uxx = J*((1-2*u)*p**2-p*py)
    zero("slope derivative after inversion", (1-2*u)*p-uxx/(p*J)-py)
    D, b, phi, phiy, phiyy, chi, chiy, chiyy = sp.symbols(
        "D beta phi phi_y phi_yy chi chi_y chi_yy")
    adjoint = D*(chiyy*phi+2*chiy*phiy+chi*phiyy)-b*(chiy*phi+chi*phiy)
    zero("cutoff derivatives in the adjoint", adjoint-chi*(D*phiyy-b*phiy)
         -D*(chiyy*phi+2*chiy*phiy)+b*chiy*phi)
    C, v, W1, W2, f, delta, h, h1, h2, fprime = sp.symbols(
        "c v Wprime Wbis f delta h hprime hbis df")
    trial = (W2-delta*h2)+v*(W1-delta*h1)+f-delta*h*fprime
    zero("truncation on the positive set",
         trial.subs(W2, -C*W1-f)-(v-C)*W1+delta*(h2+v*h1+fprime*h))
    eta, sig, H = sp.symbols("eta sigma H")
    left = sp.sqrt((1+eta)**2+4*(eta+2+sig+H))
    yleft, yright = (left-1-eta)/2-1, -sig/(2-eta)
    zero("left limiting wave root", (1+yleft)**2+(1+eta)*(1+yleft)-(eta+2+sig+H))
    zero("left shooting sensitivity", sp.diff(yleft,sig)-1/left)
    zero("right shooting sensitivity", sp.diff(yright,sig)+1/(2-eta))
    # For u = U(q(x-T C(t/T))-F(x-2 q t)), log(u/(1-u)) = z.
    q = sp.sqrt(2)/2
    a, m, mp, mpp = sp.symbols("a m mprime mbis")
    Fp = mp/m
    zt, zx, zxx = q*(q+s/q)-2*q*Fp, -q+Fp, mpp/m-Fp**2
    residual = zt-zxx-(1-2*u)*zx**2-s-u
    zero("exact translating logistic wave", residual.subs({mp: 0, mpp: 0}))
    zero("fixed critical trace lower solution",
         residual - (-mpp/m + 2*u*Fp*(Fp-2*q)))
    y = sp.symbols("y", real=True)
    shape = 2+(y+sp.sqrt(1+y**2))/2
    zero("convex multiplier", sp.diff(shape,y,2) - 1/(2*(1+y**2)**sp.Rational(3,2)))
    zero("critical launch offset", q*s+s**2/(2*q)-2*q*s - q*s*(s-1))
    r = sp.symbols("r", positive=True)
    zero("linear-power degeneracy", (1+r)/2-(s+r)/2-(1-s)/2)
    zero("Nagumo average", (s**2-r**2)/(2*(s-r))-(s+r)/2)
    zero("paired exponent at a fixed b", (b+a/b)-2*sp.sqrt(a)
         - (sp.sqrt(a)-b)**2/b)


def initial_profiles():
    """Translate a changing frozen wave, then specialize the two logistic cubics."""
    t, x, T, s, z = sp.symbols("t x T s z", positive=True)
    X, W = sp.Function("C"), sp.Function("W")
    wave = W(s, z)
    trial = wave.subs({s:t/T, z:x-T*X(t/T)})
    # In the trial frame the frozen equation gives f=-Wzz-C'(s)Wz.
    forcing = (-sp.diff(wave,z,2)-sp.diff(X(s),s)*sp.diff(wave,z))
    zero("changing normalized wave", sp.diff(trial,t)-sp.diff(trial,x,2)
         -(forcing+sp.diff(wave,s)/T).subs({s:t/T,z:x-T*X(t/T)}))
    u, b, a, L, Ell = sp.symbols("u b a L ell", positive=True)
    J = u*(1-u)
    zero("two cubic frozen profiles",
         b*b*J*(1-2*u)-(b+a/b)*b*J + J*(a+2*b*b*u))
    zero("constant and varying exponents initially agree",
         (1+s)/2 - s/2 - (sp.sqrt(2)/2)**2)
    # For y>=0, U(y)/exp(-y)=1/(1+exp(-y)). For y<=0 the ratio is U(y).
    zero("logistic cost with offset",
         -sp.log(sp.exp(-T*(L+b*Ell)))/T - (L+b*Ell))
    alpha = sp.symbols("alpha", positive=True)
    zero("cumulative power growth", sp.diff(s**(1+alpha)/(1+alpha),s)-s**alpha)
    lam = sp.sqrt(s/2)
    zero("rate of the post-departure wave", lam**2 - 3*lam**2 + s)
    zero("continued speed for the power ramp",
         (b+a/b-(3*b-1/b)).subs(a, 2*b*b-1))


if __name__ == "__main__":
    slopes()
    waves()
    paths()
    comparison_and_phase()
    initial_profiles()
