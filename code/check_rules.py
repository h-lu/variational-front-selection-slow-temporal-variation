"""Finite comparisons on prescribed time grids, without solving the PDE.

The data below are discrete tests of the formulas, not extra continuous PDE
examples. Linear segments obey the prefix test at every intervening node.
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from itertools import accumulate, product
from math import isqrt
from provenance import require


def dec(x):
    return D(x.numerator)/x.denominator


def check(x, y, label):
    require(abs(x-y) < D("1e-44"), f"{label}: {x}, {y}")


def ordinary(t, A, waves):
    """Direct best displacement from any node i to any j, including wave choices."""
    n = len(t)
    result = [[D(0)]*n for _ in range(n)]
    for j in range(1, n):
        for i in range(j):
            best = result[i][j-1] + waves[j-1]
            for r in range(i, j):
                dt, da = t[j]-t[r], A[j]-A[r]
                if all((A[p]-A[r])*dt <= (t[p]-t[r])*da for p in range(r+1, j)):
                    best = max(best, result[i][r]+2*dec(dt*da).sqrt())
            result[i][j] = best
    return result


def direct_start(t, A, steps, j, ell, h):
    """Maximize over the first *single* linear interval, then continue ordinarily."""
    vals = []
    for r in range(1, j+1):
        gain = A[r]-h
        if gain >= 0 and all((A[p]-h)*t[r] <= t[p]*gain for p in range(1, r)):
            vals.append(dec(ell)+2*dec(t[r]*gain).sqrt()+steps[r][j])
    return max(vals, default=D("-Infinity"))


def slopes(t, A, h):
    """Pool adjacent intervals in order of decreasing slopes, with an initial debit."""
    stack = []
    for j in range(1, len(t)):
        size = 1
        length = t[j]-t[j-1]
        value = A[j]-A[j-1]-(h if j == 1 else 0)
        while stack and stack[-1][1]*length < stack[-1][0]*value:
            dx, dy, count = stack.pop()
            length, value, size = length+dx, value+dy, size+count
        stack.append((length, value, size))
    return [Q(dy, dx) for dx, dy, count in stack for _ in range(count)]


def jumps():
    widths = (Q(1,2), Q(5,4), Q(2), Q(3,4))
    t = list(accumulate(widths, initial=Q(0)))
    points = [Q(i,4) for i in range(1, 13)]
    starts = [
        [(x, Q(1,3)+x/2) for x in points],
        [(x, Q(1,3)+x/2+max(Q(0), 1-abs(x-1))/4) for x in points],
        [(x, 2*x+x*x/7) for x in points],
    ]
    costs = {h for curve in starts for _, h in curve}
    count, positions, n_paths = 0, 0, 0
    for rates in product((0, 1, 4), repeat=4):
        n_paths += 1
        A = list(accumulate((l*a for l, a in zip(widths, rates)), initial=Q(0)))
        speeds = [2*isqrt(a)+Q(i+1, 7) for i, a in enumerate(rates)]
        steps = ordinary(t, A, [dec(l*c) for l,c in zip(widths,speeds)])
        E = {}
        for r in range(1, len(t)):
            w = slopes(t[:r+1], A[:r+1], 0)
            for h in costs | {Q(0), A[r]}:
                if h > A[r]:
                    continue
                cap = max((A[p]-h)/t[p] for p in range(1,r+1))
                v = slopes(t[:r+1], A[:r+1], h)
                require(v == [min(x,cap) for x in w], "cap at a jump")
                require(sum(l*(x-y) for l,x,y in zip(widths,w,v)) == h, "lost mass")
                E[r,h] = 2*sum(dec(l)*dec(y).sqrt() for l,y in zip(widths,v))
                count += 1

        for j in range(1,len(t)):
            values = []
            for curve in starts:
                direct = max([steps[0][j]] +
                             [direct_start(t,A,steps,j,x,h) for x,h in curve])
                via_hull = max([steps[0][j]] +
                               [dec(x)+E[r,h]+steps[r][j]
                                for x,h in curve for r in range(1,j+1) if h <= A[r]])
                check(direct, via_hull, "limited set of initial points")
                positions += 1
                values.append(direct)
            require(values[0] >= values[1], "a raised cost improved an optimum")
    print(n_paths, "nonuniform four-interval paths,", count, "exact budget and cap tests,",
          positions, "position comparisons with finite initial choices.")


def record():
    # Each increment of A-t belongs to {-1,0,1}. A return to an earlier
    # integer maximum can therefore be resolved exactly at a grid point.
    count, equal, strict = 0, 0, 0
    b = Q(1)
    t = list(range(6))
    for rates in product((0,1,2), repeat=5):
        A = list(accumulate(rates, initial=0))
        waves = [D(a+1) if a <= 1 else 2*D(a).sqrt() for a in rates]
        steps = ordinary(t,A,waves)
        for j in range(1,len(t)):
            count += 1
            C = D(A[j]+t[j])
            M = max(A[i]-t[i] for i in range(j+1))
            if M:
                strict += 1
                bound = D(M)**2/(1+D(2).sqrt())**2/t[j]
                require(C-steps[0][j] >= bound-D("1e-44"), "record loss bound")
            else:
                equal += 1
                check(C,steps[0][j],"zero record")
            value = max([steps[0][j]]+
                        [direct_start(t,A,steps,j,i,b*i) for i in range(1,6)])
            check(C,value,"prepared rate")
    print(count, "constant-exponent record comparisons,", equal, "equalities and",
          strict, "strict losses. Prepared rate checked in each case.")
def nagumo():
    # The interior contact 1-s on [1/2,1] lies on this grid. Check the
    # constrained initial maximum with wave and linear choices at every prefix.
    q = D("0.5").sqrt()
    t = [D(i)/16 for i in range(81)]
    A = [s*s/2 for s in t]
    C = [q*(s+s*s) for s in t]
    step = [C[i] if s <= 1 else 2*(s*A[i]).sqrt() for i,s in enumerate(t)]
    wave = [C[i] if s <= D(".5") else
            C[8]+4*(s*s.sqrt()-q/2)/3 for i,s in enumerate(t)]
    linear = [[2*((t[j]-t[i])*(A[j]-A[i])).sqrt() for i in range(j)]
              for j in range(len(t))]
    count = 0
    for mult in (".25", ".5", ".9", "1", "1.25", "1.5", "2"):
        k = q*D(mult)
        for B in {D(0), D(".01"), D(".3"), (q-k)**2, D("1.25")}:
            dp = [D(0)]
            for j, s in enumerate(t[1:], 1):
                vals = [dp[-1]+wave[j]-wave[j-1]]
                vals.extend(dp[i]+linear[j][i] for i in range(j))
                if A[j] >= B:
                    ell = max(D(0), (A[j]-B)/k-k*s)
                    vals.append(ell+2*(s*(A[j]-B-k*ell)).sqrt())
                dp.append(max(vals))
                early = k < q and B <= (q-k)**2
                if early:
                    selected = s >= 2*q*k and (q-k)*s*(s/(2*q)-k) >= B
                else:
                    selected = s >= max(1,2*k*k) and s*((s/2).sqrt()-k)**2 >= B
                predicted = k*s+(A[j]-B)/k if selected else step[j]
                check(dp[-1],predicted, f"affine cost {k}, {B}, {s}")
                count += 1
    print(count, "Nagumo prefix comparisons with an optimized affine initial cost.")


def enclose_sqrt(x):
    size = 10**40
    v = isqrt((x.numerator * size**2)//x.denominator)
    lo, hi = Q(v, size), Q(v+1, size)
    require(lo*lo <= x < hi*hi, "rational square root enclosure")
    return lo, hi


def bracket():
    """Bound C(s)-L(0,s) by rationals for the early example, using its primitive."""
    k, a0, b20 = Q(4,5), Q(1,4), Q(33,100)

    def bounds(s):
        def coeff(b2):
            return 2*((1+1/k)*b2/3+a0-b20/k)/k
        b2 = b20+k*s
        weights = [(coeff(b2),b2), (-coeff(b20),b20), (-2*s,a0+s/2)]
        vals = [[w*z for z in enclose_sqrt(rad)] for w,rad in weights]
        return sum(map(min,vals)), sum(map(max,vals))

    left, right = "0.2036450648513", "0.2036450648515"
    require(bounds(Q(left))[0] > 0 and bounds(Q(right))[1] < 0, "early root signs")
    print("Rational sign bracket for the early crossing:", left, "< d <", right)
    from provenance import ROOT
    text = (ROOT/"paper/computation.tex").read_text()
    for point, lower, upper in [(left,71140741,71140742),(right,-123525875,-123525874)]:
        lo, hi = (x*10**23 for x in bounds(Q(point)))
        require(lower <= lo <= hi <= upper, "printed rational enclosure")
        literal = rf"\mathcal D({point})" + r"&\in[" + f"{lower},{upper}]"
        require(literal in text, "source enclosure "+point)
        print(f"10^23 times the position difference at {point} in [{lower},{upper}]")


def mixed():
    """The two-piece path at 3/4. Compare the single candidates by rational enclosures."""
    r, sf, s = Q(1,4), Q(1,2), Q(3,4)
    q2 = Q(1,2)
    require((r+s)/2 == q2 and r < sf < s, "mixed launch and arrival")
    # Coefficient of q in C(v) equals v+v^2. The prefix defect is
    # (v-r)(v-s)/2 and is negative in the interior of the chord.
    C = lambda v: v+v*v
    require(C(r)+2*(s-r)==C(s), "two-piece displacement")
    qlo, qhi = enclose_sqrt(q2)
    target = C(s)*qlo
    single_line = 2*s*enclose_sqrt(s/2)[1]
    single_wave = C(sf)*qhi + Q(4,3)*(s*enclose_sqrt(s)[1]-sf*qlo)
    require(max(single_line,single_wave)<target, "single-segment competitors")
    # Check the finite DP also when a crossing wave is present and when
    # the fork at 1/2 is not a partition point.
    for nodes in [[Q(0),r,s],[Q(0),r,sf,s],[Q(0),Q(1,8),r,Q(5,8),s]]:
        def wave(v):
            if v<=sf:
                return dec(q2).sqrt()*dec(C(v))
            return (dec(q2).sqrt()*dec(C(sf)) + D(4)/3*(
                dec(v)*dec(v).sqrt()-dec(sf)*dec(sf).sqrt()))
        w = [wave(y)-wave(x) for x,y in zip(nodes,nodes[1:])]
        best = ordinary(nodes,[v*v/2 for v in nodes],w)
        check(best[0][-1],dec(q2).sqrt()*dec(C(s)),"crossing partition")
    print("s=3/4: mixed displacement 21q/16. Both single choices strictly smaller.")
    print("Finite optimization with and without a vertex at the frozen crossing agrees.")


def margins():
    """Illustrate independent tolerances, including c*=2 at growth one."""
    def small(c):
        # Return an enclosure, with an exact value at the double root.
        if c == 2:
            return Q(1), Q(1)
        l, h = enclose_sqrt(c*c-4)
        return (c-h)/2, (c-l)/2

    total = 0
    for beta in [Q(1), Q(2)]:   # double and distinct roots at the least speed
        cmin = beta+1/beta
        for raised in [Q(0), Q(1,10), Q(1,10**5)]:
            c = cmin+raised
            lo, hi = small(c)
            for eta in (Q(1,10**3),Q(1,10**8),Q(1,10**14)):
                if raised and eta>=raised:
                    continue
                trials = [(c+eta,1)] + ([(c-eta,-1)] if raised else [])
                gaps, right = [], []
                for trial,side in trials:
                    leftn,rightn = small(trial)
                    gap = lo-rightn if side>0 else leftn-hi
                    require(gap>0 and beta*rightn<1, "strict roots and drift")
                    gaps.append(gap)
                    right.append(rightn)
                eps = min(gaps)/4
                omega = Q(1,8)
                while (beta+omega)*(max(right)+omega) >= 1-2*omega:
                    omega /= 2
                require((1-omega)/(1-2*omega)>1 and 3*eps<min(gaps), "tolerances")
                total += len(trials)
    print(total,"one-sided speed perturbations at growth one. Boundary and drift gaps positive.")


def crossing_tests():
    """Check the exceptional power one and all parameter margins of the illustrated paths."""
    # At power one, C(s)=sqrt(2)*(1+(s-1)*sqrt(1+s)).
    # The least wave integral changes to the integral of 2 sqrt(s) past 1.
    def branch(t):
        s = dec(t)
        return D(2).sqrt()*(1+(s-1)*(s+1).sqrt())

    def least(t):
        s = dec(t)
        return branch(t) if t <= 1 else D(2).sqrt() + 4*(s*s.sqrt()-1)/3

    t = [Q(i,24) for i in range(49)]
    A = [s*s/2 for s in t]
    grid = ordinary(t,A,[least(b)-least(r) for r,b in zip(t,t[1:])])
    for j,s in enumerate(t):
        line = 2*dec(s*A[j]).sqrt()
        check(grid[0][j],branch(s) if s <= 1 else line,"linear power step")
    for r in t[:25]:
        check(branch(r)+2*dec((1-r)*(1-r*r)/2).sqrt(),
              branch(Q(1)), "linear power tie")
    require(D(3)/D(2).sqrt()>2, "linear power velocity jump")
    print("Linear power: all 49 step values and all 25 grid launches at time 1.")

    for k,lower,tol in [(Q(4,5),Q(41,100),Q(15,10000)),
                        (Q(1,4),Q(35,100),Q(10,1000)),
                        (Q(0),Q(5,100),Q(25,10000))]:
        def b2(s):
            return Q(13,20)+k*(s-Q(2,5))
        a=lambda s: Q(1,4)+s
        require(b2(Q(2,5))==a(Q(2,5)) and k<1,"transverse crossing")
        require(min(2*b2(s)-a(s) for s in (0,1))==lower and
                min(b2(s)/20-Q(15,1000)*(1+s) for s in (0,1))==tol,
                "noncubic bounds")
        if k>Q(1,2):
            R=lambda s: a(s)**2-b2(s)*(Q(1,4)+s/2)
            require(R(Q(0))<0<R(Q(2,5)) and 1-k/2>0, "early sign change")
        else:
            end=Q(2,5)*(2-2*k)
            require(end in (Q(3,5),Q(4,5)) and b2(0)==Q(1,4)+end/2,
                    "last interior start")
        print(f"Path {k}: minimum parameter margins {lower}, {tol}.")


if __name__ == "__main__":
    with localcontext() as context:
        context.prec = 55
        jumps()
        record()
        nagumo()
        bracket()
        mixed()
        margins()
        crossing_tests()
    print("Finite positions compared at 55 decimal digits, absolute tolerance 1e-44.")
