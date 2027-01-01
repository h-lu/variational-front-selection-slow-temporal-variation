# A variational law for front selection under slow temporal variation

[![Lean official verification: 69/69](https://img.shields.io/badge/Lean%20official%20verification-69%2F69-brightgreen)](https://github.com/h-lu/variational-front-selection-slow-temporal-variation/actions/runs/52459227655)

**Formalization scope:** All 69 selected targets (24 numbered results and 45 supporting propositions) passed across the accepted groups of the initial and repaired official runs. See the paper-to-theorem map; the limsup scope is preserved. [initial partial run](https://github.com/h-lu/variational-front-selection-slow-temporal-variation/actions/runs/52438052043) · [official run 2](https://github.com/h-lu/variational-front-selection-slow-temporal-variation/actions/runs/52459227655).

**Haibo Lu · Shanghai Institute of Technology** · 27 December 2026

[**Read the article (PDF, 37 pages)**](Front-selection-illustrated.pdf) · [LaTeX source](paper/main.tex) · [Expanded reading source](reading/reading-copy.tex) · [Reproducibility archive](artifacts/front-selection-reproducibility.zip) · [Checksums](SHA256SUMS) · [Zenodo archive (DOI: 10.5281/zenodo.25675919)](https://doi.org/10.5281/zenodo.25675919) · [Hexagon 2612.09040v1](https://hexagonmath.org/2612.09040v1)

**Main result.** A slowly varying invasion front can travel by a frozen nonlinear wave or by growth ahead of it. A constrained variational law selects its limiting position, instantaneous speed, and local profile. In the ramped Nagumo equation a step front leaves the continued pushed wave at slow time $s=1$, not at the frozen transition $s=1/2$.

## Problem and significance

The starting point is Avery, García-Lopez, Goh, Hosek and Shade, [*Fronts and patterns with a dynamic parameter ramp*, Physica D 483 (2025), 134972, §6](https://arxiv.org/html/2506.12142v1#S6). Their Nagumo simulations revealed a delay between the frozen pushed-to-pulled transition and the dynamically selected front. They asked how this delay depends on the ramp rate. The difficulty is that an exponentially small disturbance can grow over a long interval, but its accumulated growth cannot be counted once its amplitude has already saturated. Merely maximizing the integrated frozen wave speed and integrated linear growth from the time origin can give the wrong result.

We treat the broader class of scalar monostable reaction–diffusion equations on the real line:

$$
u_t=u_{xx}+f(t/T,u),\qquad f(s,u)=u(1-u)g(s,u),\qquad T\to\infty.
$$

Here $g$ is Hölder continuous in slow time and twice continuously differentiable in $u$; $g(s,u)>0$ for $0\lt u\le1$, $a(s)=g(s,0)\ge0$, and $g_u(s,0)>0$ when $a(s)=0$. The bounded initial trace has a uniformly positive amount of mass in a fixed bounded interval. The paper permits nonmonotone $a$, including intervals where $a=0$. Set

$$
A(s)=\int_0^s a(v)\,dv,\qquad X_\theta^T(t)=\sup\{x:u^T(t,x)\ge\theta\},\quad 0\lt\theta\lt1.
$$

The least speed $c_*(s)$ of a frozen decreasing wave is at least $2\sqrt{a(s)}$. The wave is normalized at height $1/2$.

## Main mathematical results

### 1. The exact variational selection law (Theorem 2.3)

For the step trace, define $X(s)$ by taking the supremum over all finite partitions of $[0,s]$. On each interval $[r,b]$ choose a nonlinear wave segment of displacement

$$
\int_r^b c_*(v)\,dv,
$$

or a linear segment of displacement

$$
2\sqrt{(b-r)(A(b)-A(r))}.
$$

A linear segment is admissible **only** if cumulative growth remains below its chord at all intermediate times:

$$
A(v)-A(r)\le\frac{v-r}{b-r}(A(b)-A(r)),\qquad r\lt v\lt b.
$$

For general initial families, the initial cost measures mass rather than the pointwise height:

$$
M_T(x)=\sup_{w\ge x}\int_w^{w+1}u_0^T(v)\,dv,\qquad H_T(\ell)=-\frac{1}{T}\log M_T(T\ell).
$$

For the regular costs $H_-$ and $H_+$ given by the pointwise lower and upper limits of $H_T$, the same partition rule allows a first segment to begin at $\ell>0$ with cost $h=H(\ell)$ and displacement $\ell+2\lambda(b-r)$. The growth constraint becomes

$$
\lambda^2=\frac{A(b)-A(r)-h}{b-r}\ge0,\qquad A(v)-A(r)-h\le\lambda^2(v-r).
$$

Write $X=X[H_-]$ and $Z=X[H_+]$. The theorem establishes the sharp upper envelope and lower bound

$$
Z(s)\le\liminf_{T\to\infty}\frac{X_\theta^T(sT)}{T}\le\limsup_{T\to\infty}\frac{X_\theta^T(sT)}{T}=X(s).
$$

The limit exists at every positive slow time for one fixed level exactly when $X=Z$ throughout the interval. In that case the paper proves uniform convergence under its hypotheses. At every interior differentiability point, physical level velocities converge to $X'(s)$ and the half-height centered profile converges locally to the normalized frozen wave of that speed. If $\Lambda_H(s)$ is the set of active linear exponents, the right derivative is

$$
V_H(s)=\max\left(\{c_*(s)\}\cup\{\lambda+a(s)/\lambda:\lambda\in\Lambda_H(s)\}\right).
$$

This is a selection law for coupled nonlinear and linear mechanisms, not a comparison of two isolated speed formulas.

![Cumulative growth and admissibility](illustrations/prefix.png)

*Figure 1 in the article. Two growth histories can have identical total growth, yet only one admits the full linear chord. The intermediate growth constraint distinguishes them.*

### 2. Initial-tail classification (Theorem 6.2)

For a fixed measurable initial trace of positive bounded-interval mass, use the lower and upper exponential rates of the right-hand unit-interval mass. If they agree at a positive rate $k$ (possibly infinite), the cost is $H(\ell)=k\ell$. The theorem characterizes the alternative where different rates nevertheless yield the same position: both must be sufficiently steep to give the step motion, with the critical rate determined by the variational rule. The result covers disconnected initial support; pointwise exponential asymptotics are not required.

### 3. Exact dynamic departure in the ramped Nagumo equation (Corollary 10.2)

For $f(s,u)=u(1-u)(s+u)$ put $q=1/\sqrt{2}$. The continued pushed position and linear prediction from zero are

$$
C(s)=qs+\frac{s^2}{2q},\qquad L(0,s)=\sqrt{2}\,s^{3/2}.
$$

Their difference is

$$
C(s)-L(0,s)=qs(1-\sqrt{s})^2.
$$

For a step trace the limiting position is $C(s)$ before $s=1$ and $L(0,s)$ afterwards. Thus the slow-time delay after the frozen transition at $s=1/2$ is **exactly $1/2$**. The limiting departure time for any fixed initial trace satisfying the corollary is determined by its tail mass decay rate

$$
k=\lim_{x\to\infty}-\frac{1}{x}\log\int_x^\infty u_0(v)\,dv\in(0,\infty].
$$

For $0\lt k\lt q$, $s_d=2qk$; for $k=q$, $s_d=\infty$; for $q\lt k\le\infty$, $s_d=1$. The same frozen transition therefore does **not** determine the actual departure time. Corollary 9.4 also gives a noncubic family in which it can occur before, at, or after the frozen transition.

The conclusion concerns convergence after scaling positions by $T$ as $T\to\infty$. The finite-duration numerical observations illustrate the limiting theory; they are not exact finite-ramp transition-time claims. The instantaneous velocity/profile assertions require interior differentiability of the common limit.

## Proof idea and reproducibility

For the position lower bound, propagate a fixed amount of local mass through admissible intervals. For the upper bound, control everything the truncated nonlinear wave can emit ahead of its front, retaining all possible emission times. A separate exterior estimate and inverse-level analysis select the instantaneous velocity and normalized local wave. The mixed-partition and proof-roadmap diagrams appear in the article (Figures 2 and 3).

The release preserves the exact reviewed mathematical manuscript and its 37-page layout, the original figure source, code, stored numerical tables and verification inputs. The public archive includes the article-side label/source map; internal working notes and review materials are not included.

From the extracted archive (or this repository), with the versions in `requirements.txt` and a pdfLaTeX/latexmk toolchain:

```sh
sha256sum --check --strict SHA256SUMS
make reading
make reprint
```

The reprint reuses the four verified CSV tables and regenerates the figures and PDF. `make paper` builds only the LaTeX. `make reproduce` includes the supplementary symbolic and numerical checks. `make rerun-pde` optionally reruns the full PDE experiments; it is not necessary for ordinary paper reproduction. The theory is established analytically; numerical tests concern the printed examples and figures.

## Lean formalization



The [Lean 4 formalization](formalization/) contains **69 locally verified theorem and support declarations** (24 numbered results and 45 supporting propositions), covering the PDE model and its variational front-selection conclusions. All proof-side targets are complete; 376 individual Lean kernel replays passed and independent Con-Ron accepted 57,748 declarations. All **69 targets have passed official mechanical verification** in 36 groups: [24 groups / 48 targets](https://github.com/h-lu/variational-front-selection-slow-temporal-variation/actions/runs/52438052043) at the original source commit, and the [12 repaired comparator groups / 21 targets](https://github.com/h-lu/variational-front-selection-slow-temporal-variation/actions/runs/52459227655) at the repaired source commit. The original proof sources and paper are unchanged. Both independent kernels (Con-Ron and NanoDa) accepted all 36 verified groups; no registry registration is claimed.

[Exact theorem map](formalization/theorem-map.tsv) · [Pinned Lean project](formalization/lakefile.toml) · [License scope](LICENSE-SCOPE.md)

## Citation and license

Haibo Lu, *A variational law for front selection under slow temporal variation*, preprint, December 2026, 37 pages. The article, TeX, and original scholarly figures are [CC BY 4.0](PAPER-LICENSE.md).

OpenAI Codex (GPT-6.3 Astra) was used extensively to assist in developing and checking mathematical arguments, searching the literature, preparing and revising the manuscript, and preparing and running reproducible computational materials. The mathematical conclusions are based on the arguments presented in the paper. The author takes responsibility for the manuscript.
