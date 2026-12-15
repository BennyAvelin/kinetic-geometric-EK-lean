# A geometric Eyring–Kramers formula for kinetic Langevin operators: Lean formalization

[![Build and axiom audit](https://github.com/BennyAvelin/kinetic-geometric-EK-lean/actions/workflows/build.yml/badge.svg)](https://github.com/BennyAvelin/kinetic-geometric-EK-lean/actions/workflows/build.yml)
[![Comparator](https://github.com/BennyAvelin/kinetic-geometric-EK-lean/actions/workflows/comparator.yml/badge.svg)](https://github.com/BennyAvelin/kinetic-geometric-EK-lean/actions/workflows/comparator.yml)

This repository contains a Lean 4 formalization, built on Mathlib and Tau Ceti, of the Eyring–Kramers theorems, the penalized-solution existence result, and the closed-form
corollaries and saddle examples of

> Benny Avelin and Marçal Font, *A geometric Eyring–Kramers formula for kinetic Langevin
> operators with Lipschitz potentials*.

The two main theorems are registered on Palomar as [PALOMAR-2026-12-14-000020 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-14-000020&version=1), verified at commit [`836c1b5`](https://github.com/BennyAvelin/kinetic-geometric-EK-lean/commit/836c1b50a25c861a1f34283b929fd132c8078edf).

The [manuscript PDF](manuscript/manuscript.pdf) and [TeX source](manuscript/manuscript.tex)
are the 2026-12-10 snapshot based on commit `86d4995`. This README and the declaration manifest
cite that version. The frozen declarations were audited against the 2026-11-17 snapshot
`93bf053`, which is the version cited by their Lean docstrings.
[Manuscript provenance and line map](manuscript/SOURCE.md)

## What is formalized

The paper studies the mean hitting time of the kinetic Langevin equation
`dQ = P dt`, `dP = −(∇U(Q) + γP) dt + √(2γε) dW` for a locally Lipschitz double-well potential `U`
with at least quadratic growth. The mean hitting time `T_ε` of a terminal set `B` near the second
minimum is defined analytically, through penalized Cauchy problems. The two main theorems give its
asymptotics as `ε → 0` in terms of a geometric capacity, in two cases: a cusp-shaped
(subquadratic) saddle and a quadratic or flatter (diffusive) saddle.

Lee, Ramil and Seo proved a kinetic Eyring–Kramers law for smooth Morse double wells. The
paper formalized here treats locally Lipschitz potentials under explicit cusp or diffusive saddle
hypotheses. Its geometric capacities describe the prefactor even when the saddle Hessian is
unavailable or degenerate, a question in metastability for kinetic diffusions and kinetic PDEs.
[Lee, Ramil and Seo](https://arxiv.org/abs/2503.12610v2) · [Manuscript](manuscript/manuscript.pdf)

| Manuscript | Lean name | File |
|---|---|---|
| Theorem `thm:ek-cusp` (cusp case), formula `eq:ek-cusp-time` | `GKEK.ek_cusp` | [`GeometricKineticEK/Frozen/Thm/ek_cusp.lean`](GeometricKineticEK/Frozen/Thm/ek_cusp.lean) |
| Theorem `thm:ek-diffusive` (diffusive case), formula `eq:ek-diffusive-time` | `GKEK.ek_diffusive` | [`GeometricKineticEK/Frozen/Thm/ek_diffusive.lean`](GeometricKineticEK/Frozen/Thm/ek_diffusive.lean) |
| Lemma `ca:lem:pde-kinetic-evolution`, special case of the penalized problem `eq:ek-killed-evolution` (supporting existence result) | `GKEK.penalized_exists` | [`GeometricKineticEK/Frozen/Thm/penalized_exists.lean`](GeometricKineticEK/Frozen/Thm/penalized_exists.lean) |

The theorems are stated in terms of 68 frozen definitions in
[`GeometricKineticEK/Frozen/Defs/`](GeometricKineticEK/Frozen/Defs/), one per file, which transcribe
the objects of the manuscript. The main ones are:

| Manuscript | Lean definition |
|---|---|
| standing assumptions: `U ∈ W^{1,∞}_loc`, `eq:confinement`, exactly two local minima | `GKEK.Standing` |
| Hamiltonian and Gibbs measure, `eq:gibbs` | `GKEK.ham`, `GKEK.gibbs` |
| formal adjoint `ℒ*_ε`, `eq:adjoint` | `GKEK.adjOp` |
| solutions of the penalized problem `eq:ek-killed-evolution` | `GKEK.IsPenalizedSolution` |
| mean hitting time `T_ε`, `eq:ek-t-selection` | `GKEK.Raw.hitTime` |
| communication height and admissible levels, `eq:communication-height` | `GKEK.Raw.commHeight`, `GKEK.IsLevel` |
| tilted ellipsoids `A`, `B`, `eq:terminals` | `GKEK.tiltedEllipsoid`, `GKEK.IsTerminal` |
| cusp saddle, Assumptions `sh:ass:geometry`, `sh:ass:separation`, `sh:ass:force` | `GKEK.CuspSaddle` |
| diffusive saddle, `eq:ek-chart` and Assumptions `ass:ek-profiles`, `ass:ek-global`, `ass:ek-defect` | `GKEK.DiffusiveSaddle` |
| geometric capacity at a cusp saddle, `sh:eq:geometric-capacity` | `GKEK.capCusp` |
| geometric capacity at a diffusive saddle, `eq:geometric-capacity` | `GKEK.capDiff` |
| numerator `(2πε)^{d/2} ∫_{B(q_a,r)} e^{−U/ε} dq` | `GKEK.wellMass` |

The module docstring of each frozen file cites its source by label and, where available, by
its line in the audit snapshot. The file
[`formalization/declarations.json`](formalization/declarations.json) lists every frozen definition
and theorem with its module, its source label and line in the shipped TeX, and the SHA-256 of
its file and of its declaration text.

### The Eyring–Kramers theorems and penalized solutions

The first three frozen theorems give the cusp and diffusive Eyring–Kramers formulas and a
supporting existence result for the penalized problems that define the hitting time. Each theorem is stated first in mathematical
terms, following the manuscript, and then in Lean.
The Lean statements are copied verbatim from the files in the table above. They live in
namespace `GKEK`, after `open MeasureTheory Filter Topology Set Asymptotics`,
`open scoped ENNReal NNReal Laplacian` and, for the two Eyring–Kramers theorems, `open GKEK.Raw`.
Where the Lean statement differs from the manuscript, a line marked *Lean* says how; the details
are in [`docs/ERRATA-AND-DEVIATIONS.md`](docs/ERRATA-AND-DEVIATIONS.md) (cited below as D1–D6 for
the deviations in the statements and R1–R12 for the equivalent reformulations).

#### Setting

This is the setting of Section 1 of the manuscript (lines 106–158). Fix a dimension $d\ge 1$ and a
friction $\gamma\gt 0$. The potential $U:\mathbb{R}^d\to\mathbb{R}$ is locally Lipschitz (the
manuscript writes $U\in W_{\mathrm{loc}}^{1,\infty}$), confining in the sense that there are
$c\gt 0$ and $C\ge 0$ with

$$
U\ge 0,\qquad U(q)\ge c|q|^2-C \qquad \text{(eq:confinement)},
$$

and has exactly two local minima $q_a\ne q_b$, non-strict local minima included (Lean:
`GKEK.Standing`). On phase space, with $x=(q,p)\in\mathbb{R}^{2d}$, the Hamiltonian, the Gibbs
measure, the generator of the kinetic Langevin equation and its formal adjoint in
$L^2(\mu_\varepsilon)$ are

$$
\mathcal{H}(q,p)=U(q)+\tfrac12|p|^2,\qquad d\mu_\varepsilon=e^{-\mathcal{H}/\varepsilon}\ dq\ dp,
$$

$$
\mathcal L_\varepsilon=p\cdot\nabla_q-(\nabla U+\gamma p)\cdot\nabla_p+\gamma\varepsilon\Delta_p,\qquad
\mathcal L_\varepsilon^{\ast}=-p\cdot\nabla_q+(\nabla U-\gamma p)\cdot\nabla_p+\gamma\varepsilon\Delta_p .
$$

Write $x_a=(q_a,0)$ and $x_b=(q_b,0)$. Let $\mathcal{H}(x_a;x_b)$ be the communication height, the
infimum over continuous paths from $x_a$ to $x_b$ of the maximum of $\mathcal{H}$ along the path
(eq:communication-height). Fix a level $\lambda$ with
$\max\lbrace U(q_a),U(q_b)\rbrace\lt\lambda\lt\mathcal{H}(x_a;x_b)$, and let $K_a(\lambda)$ and
$K_b(\lambda)$ be the connected components of $\lbrace\mathcal{H}\le\lambda\rbrace$ containing
$x_a$ and $x_b$ (Lean: `GKEK.IsLevel`, `GKEK.well`). The terminal sets are tilted ellipsoids
(eq:terminals; Lean: `GKEK.IsTerminal`)

$$
A=\lbrace (q,p): |q-q_a|^2+|p+\theta_A(q-q_a)|^2\le r_A^2\rbrace\subset K_a(\lambda),\qquad
B=\lbrace (q,p): |q-q_b|^2+|p+\theta_B(q-q_b)|^2\le r_B^2\rbrace\subset K_b(\lambda),
$$

with $\theta_A,\theta_B,r_A,r_B\gt 0$. The mean hitting time of $B$ is defined analytically: for
$k\gt 0$, let $w_{k,\varepsilon}$ solve the penalized Cauchy problem (eq:ek-killed-evolution)

$$
\partial_t w_{k,\varepsilon}-\mathcal L_\varepsilon w_{k,\varepsilon}+k\mathbf 1_B w_{k,\varepsilon}=0,\qquad w_{k,\varepsilon}(0)=\mathbf 1_{B^c},
$$

and set (eq:ek-t-selection)

$$
T_\varepsilon(x)=\lim_{t\to\infty}\lim_{k\to\infty}\int_0^t w_{k,\varepsilon}(s,x)\ ds,\qquad x\notin B .
$$

Heuristically, $T_\varepsilon(x)$ is the expected hitting time of $B$ for the process started at
$x$. The numerator of both formulas below is the well mass

$$
M_\varepsilon(r)=(2\pi\varepsilon)^{d/2}\int_{B_d(q_a,r)}e^{-U(q)/\varepsilon}\ dq .
$$

*Lean:* $T_\varepsilon(x)$ is `GKEK.Raw.hitTime`, the supremum over $t$ of the infimum over $k$,
with values in $[0,\infty]$, which equals the iterated limit (R2). The theorems quantify over every
family $w$ of solutions in the class `GKEK.IsPenalizedSolution` (R1), which asks for continuity for
positive time instead of Hölder continuity (D3).

#### Cusp case (`thm:ek-cusp`)

**In mathematical terms.** *Saddle assumption* (Assumptions `sh:ass:geometry`,
`sh:ass:separation` and `sh:ass:force`, lines 263–298; Lean: `GKEK.CuspSaddle`). After a rigid
motion that makes $q_1$ the unstable direction, write $q=(q_1,q')$. Near the saddle,

$$
U(q_1,q')=H_{\ast}-g(q_1)+G(q')+R(q_1,q'),\qquad |R(q_1,q')|\le\omega(g(q_1))+\omega(G(q')),
$$

with convex profiles $g,G\ge 0$ vanishing at $0$ and a nondecreasing modulus $\omega$ with
$\omega(0)=0$ and $\omega(t)/t\to 0$. The wells are separated by a closed $C^1$ hypersurface which
is the plane $\lbrace q_1=0\rbrace$ near the saddle and on which $U\ge H_{\ast}+\eta_{\ast}$ away
from the saddle. The unstable profile is cusp shaped: $g(\pm t)/t^2$ is nonincreasing for small
$t\gt 0$ and $\int_0 dt/\sqrt{g(\pm t)}\lt\infty$, which forces $g(q_1)/q_1^2\to\infty$ (a
subquadratic saddle), and the gradient of the mixed part of $R$ is bounded linearly.

*Capacity* (sh:eq:geometric-capacity; Lean: `GKEK.capCusp`). With $\mathcal S_q(A,B)$ the
configuration cuts, the closed $C^1$ hypersurfaces in $\mathbb{R}^d$ that separate $\pi_qA$ from
$\pi_qB$ (Definition `sh:def:cuts`; Lean: `GKEK.configCuts`), and $\sigma$ the surface measure,

$$
\mathcal G_\varepsilon^{\mathrm{C}}(A,B)=\varepsilon(2\pi\varepsilon)^{(d-1)/2}\inf_{\Sigma\in\mathcal S_q(A,B)}\int_\Sigma e^{-U/\varepsilon}\ d\sigma .
$$

*Theorem.* There is a neighbourhood $V_0$ of $x_a$, depending only on $U$ and $B$, such that if
$A\subset V_0$, then for every small enough $r\gt 0$,

$$
T_\varepsilon(x_a)=[1+o(1)]\ \frac{(2\pi\varepsilon)^{d/2}\int_{B_d(q_a,r)}e^{-U(q)/\varepsilon}\ dq}{\mathcal G_\varepsilon^{\mathrm{C}}(A,B)}\qquad(\varepsilon\to 0).
$$

*Lean:* $V_0$ is chosen before $\lambda$, $\gamma$, the saddle data and $A$ (D4); the modulus
$\omega$ need not be continuous (D2); the theorem also concludes that $T_\varepsilon(x_a)\lt\infty$
and $0\lt\mathcal G_\varepsilon^{\mathrm{C}}(A,B)\lt\infty$ for all small $\varepsilon\gt 0$
(D5); the formula is asymptotic equivalence as $\varepsilon\to 0^+$ for each fixed small $r$ (R3).

**In Lean.**

```lean
theorem ek_cusp (d : ℕ) (hd0 : 0 < d) (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb) (B : Set (Phase d)) :
    ∃ V₀ ∈ 𝓝 (Phase.mk qa 0), ∀ lam : ℝ, IsLevel U qa qb lam → IsTerminal U lam qb B → ∀ γ > 0, CuspSaddle hd U qa qb →
      ∀ A ⊆ V₀, IsTerminal U lam qa A →
      ∀ w : ℝ → ℝ → ℝ → Phase d → ℝ,
        (∀ ε > 0, ∀ k > 0, IsPenalizedSolution U γ ε B k (w ε k)) →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), hitTime (w ε) (Phase.mk qa 0) < ∞) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < capCusp hd U A B ε ∧ capCusp hd U A B ε < ∞) ∧
        ∀ᶠ r in 𝓝[>] (0 : ℝ),
          (fun ε => (hitTime (w ε) (Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
            fun ε => wellMass U qa r ε / (capCusp hd U A B ε).toReal
```

#### Diffusive case (`thm:ek-diffusive`)

**In mathematical terms.** *Saddle assumption* (the chart eq:ek-chart and Assumptions
`ass:ek-profiles`, `ass:ek-global` and `ass:ek-defect`, lines 302–366; Lean:
`GKEK.DiffusiveSaddle`). Take a point $z\in\mathbb{R}^{2d}$, a unit vector $n=(n_q,n_p)$ with
$n_p\ne 0$ and an orthonormal frame $E$ of $n^\perp$, and set

$$
a=\gamma|n_p|^2,\qquad w=a^{-1}M_\gamma n,\qquad P=(w,E),\qquad \Phi(s,y)=z+sw+Ey,
$$

where $M_\gamma(u,v)=(v,-u+\gamma v)$ for $u,v\in\mathbb{R}^d$, so that $\mathcal L_\varepsilon f=\varepsilon e^{\mathcal{H}/\varepsilon}\ \mathrm{div}(e^{-\mathcal{H}/\varepsilon}M_\gamma\nabla f)$; $a$ is the longitudinal diffusion coefficient. With $H_{\ast}=\mathcal{H}(z)$, assume that near the saddle

$$
\mathcal{H}\circ\Phi(s,y)=H_{\ast}-g(s)+G(y)+R(s,y),\qquad |R(s,y)|\le\omega(g(s))+\omega(G(y)),
$$

with convex profiles $g,G\ge 0$ vanishing at $0$ with bounded sublevel sets and a nondecreasing
$\omega$ with $\omega(0)=0$ and $\omega(t)/t\to 0$. The condition $n_p\ne 0$ excludes cusp saddles;
the saddle is quadratic or flatter in the unstable direction, for example
$U=H_{\ast}-\Lambda|q_1|^m+|q'|^2$ with $m\ge 2$. The two ends of the bridge
$\mathcal{N}=\Phi(I\times Y)$ around the saddle lie in components of
$\lbrace\mathcal{H}\lt H_{\ast}-\delta_0\rbrace$ containing $x_a$ and $x_b$, there is no other
passage between the wells below $H_{\ast}+r_{\ast}/8$, and the error $R$ satisfies the weighted
bound eq:ek-defect on $\partial_sR$. The terminal sets are also taken so small that $A\cup B$ does
not meet the closure of $\mathcal{N}$ and $\mathcal{H}\le H_{\ast}-r_{\ast}$ on $A\cup B$ (line 145).

*Capacity* (eq:geometric-capacity; Lean: `GKEK.capDiff`, `GKEK.Raw.distP`, `GKEK.cutP`). In the
metric $\mathfrak g_P=P^{-T}P^{-1}$ of the chart, let

$$
d_{\varepsilon,P}(A,B)=\inf_{\sigma}\int_0^1 e^{\mathcal{H}(\sigma(t))/\varepsilon}\ |P^{-1}\dot\sigma(t)|\ dt,\qquad
V_{\varepsilon,P}(A,B)=\inf_{\Sigma}\int_\Sigma e^{-\mathcal{H}/\varepsilon}\ d\sigma_{\mathfrak g_P},
$$

where $\sigma$ runs over the absolutely continuous paths $[0,1]\to\mathbb{R}^{2d}$ from $A$ to $B$,
$\Sigma$ over the closed $C^1$ hypersurfaces in $\mathbb{R}^{2d}\setminus(A\cup B)$ that separate
$A$ from $B$ (Definition `def:ek-geometry`), and $\sigma_{\mathfrak g_P}$ is the surface measure of
$\mathfrak g_P$. Then

$$
\mathcal G_\varepsilon^{\mathrm{D}}(A,B)=\varepsilon a\ e^{H_{\ast}/\varepsilon}\ \frac{V_{\varepsilon,P}(A,B)}{d_{\varepsilon,P}(A,B)} .
$$

*Theorem.* There is a neighbourhood $V_0$ of $x_a$, depending only on $U$ and $B$, such that if
$A\subset V_0$, then for every small enough $r\gt 0$,

$$
T_\varepsilon(x_a)=[1+o(1)]\ \frac{(2\pi\varepsilon)^{d/2}\int_{B_d(q_a,r)}e^{-U(q)/\varepsilon}\ dq}{\mathcal G_\varepsilon^{\mathrm{D}}(A,B)}\qquad(\varepsilon\to 0).
$$

*Lean:* $V_0$ is chosen before $\lambda$, $\gamma$, the chart and $A$ (D4); the frame $E$ need not
be oriented, so $\det(n,E)=1$ is not assumed (D1); the conditions on $A$ and $B$ relative to the
bridge are explicit hypotheses (R10); the theorem also concludes that $T_\varepsilon(x_a)\lt\infty$
and $0\lt\mathcal G_\varepsilon^{\mathrm{D}}(A,B)\lt\infty$ for all small $\varepsilon\gt 0$
(D5); the formula is asymptotic equivalence as $\varepsilon\to 0^+$ for each fixed small $r$ (R3).

**In Lean.**

```lean
theorem ek_diffusive (d : ℕ) (hd0 : 0 < d) (hd : Module.finrank ℝ (Phase d) = (2 * d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb) (B : Set (Phase d)) :
    ∃ V₀ ∈ 𝓝 (Phase.mk qa 0), ∀ lam : ℝ, IsLevel U qa qb lam → IsTerminal U lam qb B → ∀ γ > 0,
      ∀ (z n : Phase d) (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] Phase d)
        (P : Chart (2 * d - 1) ≃L[ℝ] Phase d) (Hs a rs : ℝ)
        (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))),
      DiffusiveSaddle hd U γ qa qb z n E P Hs a rs IY →
      Disjoint B (closure ((fun c => z + P c) '' (WithLp.toLp 2 '' (IY.1 ×ˢ IY.2)))) →
      (∀ x ∈ B, ham U x ≤ Hs - rs) →
      ∀ A ⊆ V₀, IsTerminal U lam qa A →
      Disjoint A (closure ((fun c => z + P c) '' (WithLp.toLp 2 '' (IY.1 ×ˢ IY.2)))) →
      (∀ x ∈ A, ham U x ≤ Hs - rs) →
      ∀ w : ℝ → ℝ → ℝ → Phase d → ℝ,
        (∀ ε > 0, ∀ k > 0, IsPenalizedSolution U γ ε B k (w ε k)) →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), hitTime (w ε) (Phase.mk qa 0) < ∞) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < capDiff hd U P Hs a A B ε ∧ capDiff hd U P Hs a A B ε < ∞) ∧
        ∀ᶠ r in 𝓝[>] (0 : ℝ),
          (fun ε => (hitTime (w ε) (Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
            fun ε => wellMass U qa r ε / (capDiff hd U P Hs a A B ε).toReal
```

#### Supporting result: existence of penalized solutions (`ca:lem:pde-kinetic-evolution`)

The two Eyring–Kramers theorems hold for every family $w$ in the class `GKEK.IsPenalizedSolution`.
This theorem shows that such a family exists, so the two theorems above are not vacuous.

**In mathematical terms.** Let $d\ge 1$ and $\gamma\gt 0$, let $U:\mathbb{R}^d\to\mathbb{R}$ be
locally Lipschitz with $U\ge 0$ and $U(q)\ge c|q|^2-C$ for some $c\gt 0$ and $C$, and let
$B\subset\mathbb{R}^{2d}$ be a Borel set. Then there is a family $w_{k,\varepsilon}(t,x)$ such
that, for every $\varepsilon\gt 0$ and $k\gt 0$, $w_{k,\varepsilon}$ solves the penalized problem
eq:ek-killed-evolution on $[0,\infty)$ in the following sense: it is jointly measurable and bounded
for $t\ge 0$; $t\mapsto w_{k,\varepsilon}(t)$ is continuous into $L^2(\mu_\varepsilon)$ on
$[0,\infty)$; $w_{k,\varepsilon}(0)=\mathbf 1_{B^c}$ almost everywhere with respect to $\mu_\varepsilon$; its weak
momentum gradient $\nabla_pw_{k,\varepsilon}$ lies in $L^2((0,T)\times\mathbb{R}^{2d},dt\ d\mu_\varepsilon)$
for every $T$; it satisfies the weak equation (ca:eq:kinetic-cauchy-weak)

$$
\int_0^\infty\int w_{k,\varepsilon}\ \bigl(-\partial_t\varphi-\mathcal L_\varepsilon^{\ast}\varphi+k\mathbf 1_B\varphi\bigr)\ d\mu_\varepsilon\ dt=\int\mathbf 1_{B^c}\ \varphi(0)\ d\mu_\varepsilon
$$

for every $\varphi\in C_c^\infty(\mathbb{R}\times\mathbb{R}^{2d})$; and it is continuous on
$(0,\infty)\times\mathbb{R}^{2d}$ (Lean: `GKEK.IsPenalizedSolution`).

In the manuscript, Lemma `ca:lem:pde-kinetic-evolution` gives, for each $T\gt 0$ and bounded
data, source and absorption $\kappa\ge 0$, a unique bounded weak solution on $[0,T]$ with
$u\in C([0,T];L^2(\mu_\varepsilon))$ and $\nabla_pu\in L^2$, together with comparison, local Hölder
continuity for positive time and an energy identity.

*Lean:* the frozen statement records only the special case that the main theorems need:
absorption $k\mathbf 1_B$, datum $\mathbf 1_{B^c}$, source $0$, and existence. The general lemma
is proved in the library as internal results: for bounded data, sources and absorption
$\kappa\ge 0$, and for the forward equation and its Gibbs adjoint, existence, uniqueness,
comparison for general data and sources, positive-time Hölder continuity, the energy identity, and
the adjoint problem by momentum reflection (`GKEK.Internal.Cauchy.pdeKineticEvolution`, with the steps
`GKEK.Internal.Cauchy.pdeKineticEvolutionComparison` and
`GKEK.Internal.Cauchy.pdeKineticEvolutionAdjointAndRepresentatives`). These internal results are not
part of the frozen interface. In other respects the frozen statement is stronger than the lemma:
one family serves for all $t\ge 0$, $B$ is any Borel set and the two-minima assumption is not used
(D6); and continuity for positive time replaces Hölder continuity in the solution class (D3).

**In Lean.**

```lean
theorem penalized_exists (d : ℕ) (hd0 : 0 < d) (γ : ℝ) (hγ : 0 < γ) (U : Pos d → ℝ)
    (hlip : LocallyLipschitz U) (hnn : ∀ q, 0 ≤ U q)
    (hcoer : ∃ c > 0, ∃ C : ℝ, ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (B : Set (Phase d)) (hB : MeasurableSet B) :
    ∃ w : ℝ → ℝ → ℝ → Phase d → ℝ, ∀ ε > 0, ∀ k > 0, IsPenalizedSolution U γ ε B k (w ε k)
```

### Examples and closed-form corollaries

The 19 results below cover the separable cusp theorem, the starting-well corollaries and the
saddle examples in §§7.1–7.4 of the manuscript. The table uses its LaTeX labels. The Lean
signatures are copied verbatim from the frozen files. The statement record explains the choices of
capacity, starting neighborhood and uniformity. [Errata and deviations](docs/ERRATA-AND-DEVIATIONS.md#separable-saddles-closed-form-corollaries-and-examples)

| Manuscript | Lean name | File |
|---|---|---|
| `thm:ek-separable` | `GKEK.ek_separable` | [`ek_separable.lean`](GeometricKineticEK/Frozen/Thm/ek_separable.lean) |
| `cor:ek-quadratic (cusp case)` | `GKEK.ek_cusp_quadratic_well` | [`ek_cusp_quadratic_well.lean`](GeometricKineticEK/Frozen/Thm/ek_cusp_quadratic_well.lean) |
| `cor:ek-quadratic (separable case)` | `GKEK.ek_separable_quadratic_well` | [`ek_separable_quadratic_well.lean`](GeometricKineticEK/Frozen/Thm/ek_separable_quadratic_well.lean) |
| `cor:ek-quadratic (diffusive case; sh:eq:quadratic-drift)` | `GKEK.ek_diffusive_quadratic_well` | [`ek_diffusive_quadratic_well.lean`](GeometricKineticEK/Frozen/Thm/ek_diffusive_quadratic_well.lean) |
| `cor:ek-power (cusp case)` | `GKEK.ek_cusp_power_well` | [`ek_cusp_power_well.lean`](GeometricKineticEK/Frozen/Thm/ek_cusp_power_well.lean) |
| `cor:ek-power (separable case)` | `GKEK.ek_separable_power_well` | [`ek_separable_power_well.lean`](GeometricKineticEK/Frozen/Thm/ek_separable_power_well.lean) |
| `cor:ek-power (diffusive case)` | `GKEK.ek_diffusive_power_well` | [`ek_diffusive_power_well.lean`](GeometricKineticEK/Frozen/Thm/ek_diffusive_power_well.lean) |
| `sh:cor:cusp-time` | `GKEK.ek_cusp_quadratic` | [`ek_cusp_quadratic.lean`](GeometricKineticEK/Frozen/Thm/ek_cusp_quadratic.lean) |
| `sh:subsec:examples (1-D example (\|q\|-1)^2)` | `GKEK.example_cusp_1d` | [`example_cusp_1d.lean`](GeometricKineticEK/Frozen/Thm/example_cusp_1d.lean) |
| `lem:ek-defect-powers` | `GKEK.defect_of_powers` | [`defect_of_powers.lean`](GeometricKineticEK/Frozen/Thm/defect_of_powers.lean) |
| `remark after lem:ek-defect-powers` | `GKEK.defect_of_powers_exponent_iff` | [`defect_of_powers_exponent_iff.lean`](GeometricKineticEK/Frozen/Thm/defect_of_powers_exponent_iff.lean) |
| `sec:ek-examples (value-bound counterexample)` | `GKEK.value_bound_not_sufficient` | [`value_bound_not_sufficient.lean`](GeometricKineticEK/Frozen/Thm/value_bound_not_sufficient.lean) |
| `prop:ek-quadratic (eq:ek-quadratic-determinant)` | `GKEK.quadratic_saddle_det` | [`quadratic_saddle_det.lean`](GeometricKineticEK/Frozen/Thm/quadratic_saddle_det.lean) |
| `prop:ek-quadratic` | `GKEK.ek_quadratic_saddle` | [`ek_quadratic_saddle.lean`](GeometricKineticEK/Frozen/Thm/ek_quadratic_saddle.lean) |
| `lem:ek-morse-global` | `GKEK.morse_double_well_global` | [`morse_double_well_global.lean`](GeometricKineticEK/Frozen/Thm/morse_double_well_global.lean) |
| `cor:ek-morse` | `GKEK.kramers_formula` | [`kramers_formula.lean`](GeometricKineticEK/Frozen/Thm/kramers_formula.lean) |
| `cor:ek-power-saddle` | `GKEK.ek_power_saddle` | [`ek_power_saddle.lean`](GeometricKineticEK/Frozen/Thm/ek_power_saddle.lean) |
| `cp:cor:kinetic-quartic` | `GKEK.ek_quartic_saddle` | [`ek_quartic_saddle.lean`](GeometricKineticEK/Frozen/Thm/ek_quartic_saddle.lean) |
| `prop:ek-global-corner-example` | `GKEK.example_global_corner` | [`example_global_corner.lean`](GeometricKineticEK/Frozen/Thm/example_global_corner.lean) |

#### Separable cusp saddles

For a separable cusp saddle, the longitudinal part is subquadratic in the sense of
`sh:ass:sharp`, and the mixed remainder vanishes. With the standing, separation and
terminal assumptions, the cusp formula for $T_\varepsilon(x_a)$ holds for every sufficiently
small fixed well radius. The starting neighborhood $V_0$ depends only on $U$ and $B$.
The theorem also gives eventual finiteness of the hitting time and positive finite capacity.

```lean
theorem ek_separable (d : ℕ) (hd0 : 0 < d) (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb) (B : Set (Phase d)) :
    ∃ V₀ ∈ 𝓝 (Phase.mk qa 0), ∀ lam : ℝ, IsLevel U qa qb lam → IsTerminal U lam qb B →
      ∀ γ > 0, CuspSaddleSep hd U qa qb →
      ∀ A ⊆ V₀, IsTerminal U lam qa A →
      ∀ w : ℝ → ℝ → ℝ → Phase d → ℝ,
        (∀ ε > 0, ∀ k > 0, IsPenalizedSolution U γ ε B k (w ε k)) →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), Raw.hitTime (w ε) (Phase.mk qa 0) < ∞) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < capCusp hd U A B ε ∧ capCusp hd U A B ε < ∞) ∧
        ∀ᶠ r in 𝓝[>] (0 : ℝ),
          (fun ε => (Raw.hitTime (w ε) (Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
            fun ε => wellMass U qa r ε / (capCusp hd U A B ε).toReal
```

#### Starting-well numerators

Write $N_{\mathrm{quad}}(\varepsilon)=(2\pi\varepsilon)^d
e^{-U(q_a)/\varepsilon}/\sqrt{\det Q_a}$ for the quadratic numerator. For a starting well
with $U(q_a+y)-U(q_a)=\sum_j c_j|y_j|^{\beta_j}
+o(\sum_j|y_j|^{\beta_j})$, $c_j>0$ and $\beta_j\ge1$, write

$$
N_{\mathrm{pow}}(\varepsilon)=(2\pi)^{d/2}\kappa_a
\varepsilon^{d/2+\sum_j\beta_j^{-1}} e^{-U(q_a)/\varepsilon},
\qquad \kappa_a=\prod_j 2\Gamma(1+\beta_j^{-1})c_j^{-1/\beta_j}.
$$

The three saddle cases keep their respective hypotheses, terminals and choice of geometric
capacity.

##### Quadratic starting well, cusp case

Under the cusp theorem's assumptions, a quadratic expansion with positive definite $Q_a$ at the
starting minimum gives $T_\varepsilon(x_a)\sim N_{\mathrm{quad}}(\varepsilon)/
\mathcal G^{\mathrm C}_\varepsilon(A,B)$. The time and capacity satisfy the finiteness conclusions
of the cusp theorem.

```lean
theorem ek_cusp_quadratic_well (d : ℕ) (hd0 : 0 < d) (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb)
    (Qa : Matrix (Fin d) (Fin d) ℝ) (hQa : QuadMin U qa Qa) (B : Set (Phase d)) :
    ∃ V₀ ∈ 𝓝 (Phase.mk qa 0), ∀ lam : ℝ, IsLevel U qa qb lam → IsTerminal U lam qb B →
      ∀ γ > 0, CuspSaddle hd U qa qb →
      ∀ A ⊆ V₀, IsTerminal U lam qa A →
      ∀ w : ℝ → ℝ → ℝ → Phase d → ℝ,
        (∀ ε > 0, ∀ k > 0, IsPenalizedSolution U γ ε B k (w ε k)) →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), Raw.hitTime (w ε) (Phase.mk qa 0) < ∞) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < capCusp hd U A B ε ∧ capCusp hd U A B ε < ∞) ∧
        (fun ε => (Raw.hitTime (w ε) (Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
          fun ε => quadNumer U qa Qa ε / (capCusp hd U A B ε).toReal
```

##### Quadratic starting well, separable cusp case

Under the separable cusp assumptions, the same quadratic expansion gives
$T_\varepsilon(x_a)\sim N_{\mathrm{quad}}(\varepsilon)/\mathcal G^{\mathrm C}_\varepsilon(A,B)$
with the finiteness conclusions of the separable cusp theorem.

```lean
theorem ek_separable_quadratic_well (d : ℕ) (hd0 : 0 < d)
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb)
    (Qa : Matrix (Fin d) (Fin d) ℝ) (hQa : QuadMin U qa Qa) (B : Set (Phase d)) :
    ∃ V₀ ∈ 𝓝 (Phase.mk qa 0), ∀ lam : ℝ, IsLevel U qa qb lam → IsTerminal U lam qb B →
      ∀ γ > 0, CuspSaddleSep hd U qa qb →
      ∀ A ⊆ V₀, IsTerminal U lam qa A →
      ∀ w : ℝ → ℝ → ℝ → Phase d → ℝ,
        (∀ ε > 0, ∀ k > 0, IsPenalizedSolution U γ ε B k (w ε k)) →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), Raw.hitTime (w ε) (Phase.mk qa 0) < ∞) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < capCusp hd U A B ε ∧ capCusp hd U A B ε < ∞) ∧
        (fun ε => (Raw.hitTime (w ε) (Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
          fun ε => quadNumer U qa Qa ε / (capCusp hd U A B ε).toReal
```

##### Quadratic starting well, diffusive case

Under the diffusive theorem's assumptions, the quadratic numerator is divided by
$\mathcal G^{\mathrm D}_\varepsilon(A,B)$. The theorem also gives the equivalent drift formula
$N_{\mathrm{quad}}(\varepsilon)d_{\varepsilon,P}(A,B)/
(\varepsilon a e^{H_*/\varepsilon} V_{\varepsilon,P}(A,B))$ with the same eventual finiteness conclusions for the hitting time and capacity.

```lean
theorem ek_diffusive_quadratic_well (d : ℕ) (hd0 : 0 < d)
    (hd : Module.finrank ℝ (Phase d) = (2 * d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb)
    (Qa : Matrix (Fin d) (Fin d) ℝ) (hQa : QuadMin U qa Qa) (B : Set (Phase d)) :
    ∃ V₀ ∈ 𝓝 (Phase.mk qa 0), ∀ lam : ℝ, IsLevel U qa qb lam → IsTerminal U lam qb B → ∀ γ > 0,
      ∀ (z n : Phase d) (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] Phase d)
        (P : Chart (2 * d - 1) ≃L[ℝ] Phase d) (Hs a rs : ℝ)
        (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))),
      DiffusiveSaddle hd U γ qa qb z n E P Hs a rs IY →
      Disjoint B (closure ((fun c => z + P c) '' (WithLp.toLp 2 '' (IY.1 ×ˢ IY.2)))) →
      (∀ x ∈ B, ham U x ≤ Hs - rs) →
      ∀ A ⊆ V₀, IsTerminal U lam qa A →
      Disjoint A (closure ((fun c => z + P c) '' (WithLp.toLp 2 '' (IY.1 ×ˢ IY.2)))) →
      (∀ x ∈ A, ham U x ≤ Hs - rs) →
      ∀ w : ℝ → ℝ → ℝ → Phase d → ℝ,
        (∀ ε > 0, ∀ k > 0, IsPenalizedSolution U γ ε B k (w ε k)) →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), Raw.hitTime (w ε) (Phase.mk qa 0) < ∞) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < capDiff hd U P Hs a A B ε ∧ capDiff hd U P Hs a A B ε < ∞) ∧
        ((fun ε => (Raw.hitTime (w ε) (Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
          fun ε => quadNumer U qa Qa ε / (capDiff hd U P Hs a A B ε).toReal) ∧
        (fun ε => (Raw.hitTime (w ε) (Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
          fun ε => quadNumer U qa Qa ε *
            (Raw.distP U (P.symm : Phase d →L[ℝ] Chart (2 * d - 1)) A B ε).toReal /
            (ε * a * Real.exp (Hs / ε) * (cutP hd U P A B ε).toReal)
```

##### Power-law starting well, cusp case

Under the cusp theorem's assumptions, the power-law expansion at $q_a$ gives
$T_\varepsilon(x_a)\sim N_{\mathrm{pow}}(\varepsilon)/\mathcal G^{\mathrm C}_\varepsilon(A,B)$.
The time and capacity satisfy the finiteness conclusions of the cusp theorem.

```lean
theorem ek_cusp_power_well (d : ℕ) (hd0 : 0 < d) (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb)
    (c β : Fin d → ℝ) (hP : PowerMin U qa c β) (B : Set (Phase d)) :
    ∃ V₀ ∈ 𝓝 (Phase.mk qa 0), ∀ lam : ℝ, IsLevel U qa qb lam → IsTerminal U lam qb B →
      ∀ γ > 0, CuspSaddle hd U qa qb →
      ∀ A ⊆ V₀, IsTerminal U lam qa A →
      ∀ w : ℝ → ℝ → ℝ → Phase d → ℝ,
        (∀ ε > 0, ∀ k > 0, IsPenalizedSolution U γ ε B k (w ε k)) →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), Raw.hitTime (w ε) (Phase.mk qa 0) < ∞) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < capCusp hd U A B ε ∧ capCusp hd U A B ε < ∞) ∧
        (fun ε => (Raw.hitTime (w ε) (Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
          fun ε => powerNumer U qa c β ε / (capCusp hd U A B ε).toReal
```

##### Power-law starting well, separable cusp case

Under the separable cusp assumptions, the power-law expansion gives
$T_\varepsilon(x_a)\sim N_{\mathrm{pow}}(\varepsilon)/\mathcal G^{\mathrm C}_\varepsilon(A,B)$
with the finiteness conclusions of the separable cusp theorem.

```lean
theorem ek_separable_power_well (d : ℕ) (hd0 : 0 < d)
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb)
    (c β : Fin d → ℝ) (hP : PowerMin U qa c β) (B : Set (Phase d)) :
    ∃ V₀ ∈ 𝓝 (Phase.mk qa 0), ∀ lam : ℝ, IsLevel U qa qb lam → IsTerminal U lam qb B →
      ∀ γ > 0, CuspSaddleSep hd U qa qb →
      ∀ A ⊆ V₀, IsTerminal U lam qa A →
      ∀ w : ℝ → ℝ → ℝ → Phase d → ℝ,
        (∀ ε > 0, ∀ k > 0, IsPenalizedSolution U γ ε B k (w ε k)) →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), Raw.hitTime (w ε) (Phase.mk qa 0) < ∞) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < capCusp hd U A B ε ∧ capCusp hd U A B ε < ∞) ∧
        (fun ε => (Raw.hitTime (w ε) (Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
          fun ε => powerNumer U qa c β ε / (capCusp hd U A B ε).toReal
```

##### Power-law starting well, diffusive case

Under the diffusive theorem's assumptions, the power-law expansion gives
$T_\varepsilon(x_a)\sim N_{\mathrm{pow}}(\varepsilon)/\mathcal G^{\mathrm D}_\varepsilon(A,B)$
with the finiteness conclusions of the diffusive theorem.

```lean
theorem ek_diffusive_power_well (d : ℕ) (hd0 : 0 < d)
    (hd : Module.finrank ℝ (Phase d) = (2 * d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb)
    (c β : Fin d → ℝ) (hP : PowerMin U qa c β) (B : Set (Phase d)) :
    ∃ V₀ ∈ 𝓝 (Phase.mk qa 0), ∀ lam : ℝ, IsLevel U qa qb lam → IsTerminal U lam qb B → ∀ γ > 0,
      ∀ (z n : Phase d) (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] Phase d)
        (P : Chart (2 * d - 1) ≃L[ℝ] Phase d) (Hs a rs : ℝ)
        (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))),
      DiffusiveSaddle hd U γ qa qb z n E P Hs a rs IY →
      Disjoint B (closure ((fun c => z + P c) '' (WithLp.toLp 2 '' (IY.1 ×ˢ IY.2)))) →
      (∀ x ∈ B, ham U x ≤ Hs - rs) →
      ∀ A ⊆ V₀, IsTerminal U lam qa A →
      Disjoint A (closure ((fun c => z + P c) '' (WithLp.toLp 2 '' (IY.1 ×ˢ IY.2)))) →
      (∀ x ∈ A, ham U x ≤ Hs - rs) →
      ∀ w : ℝ → ℝ → ℝ → Phase d → ℝ,
        (∀ ε > 0, ∀ k > 0, IsPenalizedSolution U γ ε B k (w ε k)) →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), Raw.hitTime (w ε) (Phase.mk qa 0) < ∞) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < capDiff hd U P Hs a A B ε ∧ capDiff hd U P Hs a A B ε < ∞) ∧
        (fun ε => (Raw.hitTime (w ε) (Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
          fun ε => powerNumer U qa c β ε / (capDiff hd U P Hs a A B ε).toReal
```

#### Quadratic transverse profile at a separable cusp

Suppose the transverse profile is $G(q')=q'^TQ_\perp q'/2$ with $Q_\perp$ positive definite,
the local remainder vanishes, and the starting minimum has a quadratic expansion with
positive definite $Q_a$. The frozen statement gives both equivalents below for admissible
terminals and a family of penalized solutions. For those targets, `penalized_exists` supplies
such a family. The cusp capacity is asymptotic to
$\varepsilon(2\pi\varepsilon)^{d-1}e^{-H_*/\varepsilon}/\sqrt{\det Q_\perp}$ and

$$
T_\varepsilon(x)\sim 2\pi\sqrt{\frac{\det Q_\perp}{\det Q_a}}\,e^{(H_*-U(q_a))/\varepsilon}
$$

uniformly on $V_0$. In dimension one the transverse determinant is $1$.

```lean
theorem ek_cusp_quadratic (d : ℕ) (hd0 : 0 < d) (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb)
    (Qa : Matrix (Fin d) (Fin d) ℝ) (hQa : QuadMin U qa Qa) (B : Set (Phase d)) :
    ∃ V₀ ∈ 𝓝 (Phase.mk qa 0), ∀ lam : ℝ, IsLevel U qa qb lam → IsTerminal U lam qb B →
      ∀ γ > 0,
      ∀ (Ψ : Pos d ≃ᵃⁱ[ℝ] Chart (d - 1)) (Hs a₀ r₀ rs : ℝ)
        (Y₀ : Set (EuclideanSpace ℝ (Fin (d - 1)))) (g ω : ℝ → ℝ)
        (Qp : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ), Qp.PosDef →
        CuspSepData hd U qa qb Ψ Hs a₀ r₀ rs Y₀ g (quadForm Qp) ω →
        (∀ s ∈ Ioo (-a₀) a₀, ∀ y ∈ Y₀, U (Ψ.symm (WithLp.toLp 2 (s, y))) = Hs - g s + quadForm Qp y) →
      ∀ A ⊆ V₀, IsTerminal U lam qa A →
      ∀ w : ℝ → ℝ → ℝ → Phase d → ℝ,
        (∀ ε > 0, ∀ k > 0, IsPenalizedSolution U γ ε B k (w ε k)) →
        ((fun ε => (capCusp hd U A B ε).toReal) ~[𝓝[>] (0 : ℝ)]
            fun ε => ε * (2 * Real.pi * ε) ^ ((d : ℝ) - 1) / Real.sqrt Qp.det *
              Real.exp (-Hs / ε)) ∧
        ((fun ε => (Raw.hitTime (w ε) (Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
          fun ε => 2 * Real.pi * Real.sqrt (Qp.det / Qa.det) * Real.exp ((Hs - U qa) / ε)) ∧
        ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V₀, Raw.hitTime (w ε) x < ∞ ∧
          |(Raw.hitTime (w ε) x).toReal /
            (2 * Real.pi * Real.sqrt (Qp.det / Qa.det) * Real.exp ((Hs - U qa) / ε)) - 1| ≤ η
```

#### One-dimensional cusp example

For $U(q)=(|q|-1)^2$, the minima are $-1$ and $1$ and the communication height is $1$.
The potential satisfies the standing and cusp-saddle assumptions. For admissible terminals,
the frozen statement gives both equivalents below under the penalized solution-family premise.
`penalized_exists` supplies the family for those targets. The equivalents are
$\mathcal G^{\mathrm C}_\varepsilon(A,B)\sim\varepsilon e^{-1/\varepsilon}$ and
$T_\varepsilon(x)\sim\sqrt{2}\,\pi e^{1/\varepsilon}$ uniformly on $V_0$.

```lean
theorem example_cusp_1d (hd : Module.finrank ℝ (Pos 1) = (1 - 1) + 1) :
    Standing cusp1dU (EuclideanSpace.single 0 (-1)) (EuclideanSpace.single 0 1) ∧
    Raw.commHeight cusp1dU (Phase.mk (EuclideanSpace.single 0 (-1)) 0)
        (Phase.mk (EuclideanSpace.single 0 1) 0) = 1 ∧
    CuspSaddle hd cusp1dU (EuclideanSpace.single 0 (-1)) (EuclideanSpace.single 0 1) ∧
    ∀ B : Set (Phase 1), ∃ V₀ ∈ 𝓝 (Phase.mk (EuclideanSpace.single 0 (-1)) 0),
      ∀ lam : ℝ, IsLevel cusp1dU (EuclideanSpace.single 0 (-1)) (EuclideanSpace.single 0 1) lam →
      IsTerminal cusp1dU lam (EuclideanSpace.single 0 1) B →
      ∀ γ > 0, ∀ A ⊆ V₀, IsTerminal cusp1dU lam (EuclideanSpace.single 0 (-1)) A →
      ∀ w : ℝ → ℝ → ℝ → Phase 1 → ℝ,
        (∀ ε > 0, ∀ k > 0, IsPenalizedSolution cusp1dU γ ε B k (w ε k)) →
        ((fun ε => (capCusp hd cusp1dU A B ε).toReal) ~[𝓝[>] (0 : ℝ)]
            fun ε => ε * Real.exp (-1 / ε)) ∧
        ((fun ε => (Raw.hitTime (w ε) (Phase.mk (EuclideanSpace.single 0 (-1)) 0)).toReal)
          ~[𝓝[>] (0 : ℝ)] fun ε => Real.sqrt 2 * Real.pi * Real.exp (1 / ε)) ∧
        ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V₀, Raw.hitTime (w ε) x < ∞ ∧
          |(Raw.hitTime (w ε) x).toReal / (Real.sqrt 2 * Real.pi * Real.exp (1 / ε)) - 1| ≤ η
```

#### Power criterion for the diffusive defect

Assume the diffusive profile conditions. Suppose $g(s)\ge c|s|^\ell$ for $|s|\le h$, where
$c,h>0$ and $[-h,h]$ is in the longitudinal bridge interval. If
$R\ge-\theta G-Cg^\kappa$, and
$|\partial_sR|\le C\sum_j|s|^{r_j}G^{\nu_j}$ almost everywhere, the Lean defect
condition holds at scale $\delta_\varepsilon=\varepsilon^\sigma$ whenever
$0\lt\sigma\lt1$, $\sigma\kappa>1$ and $\sigma(r_j+1)/\ell+\nu_j>1$ for each $j$.
Here $\ell\ge1$, $0\le\theta\lt1$, $\kappa>1$, and $r_j,\nu_j\ge0$.

`defect_of_powers` uses Lean's totalized derivative and Bochner integral. The derivative is
zero where the classical derivative fails to exist, as for $R(s,y)=s^4\mathbf{1}_{\mathbb Q}(s)$
at every nonzero $s$. The integral is zero when its integrand is non-integrable. A locally
Lipschitz remainder on the relevant windows has a classical longitudinal derivative almost
everywhere. With integrability of the weighted derivative and transverse Gibbs weight there,
the criterion verifies the manuscript's derivative condition. The saddle applications below
have their own regularity guards. [Default values and guards](docs/DEFAULT-VALUES.md#guards-in-the-closed-form-corollaries-and-examples)

```lean
theorem defect_of_powers {d : ℕ} (U : Pos d → ℝ) (z : Phase d)
    (P : Chart (2 * d - 1) ≃L[ℝ] Phase d) (Hs rs r₀ : ℝ)
    (I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (ω : ℝ → ℝ)
    (hprof : DiffProfiles U z P Hs rs I r₀ g G ω)
    (ℓ c h : ℝ) (hℓ : 1 ≤ ℓ) (hc : 0 < c) (hh : 0 < h) (hhI : Icc (-h) h ⊆ I.1)
    (hgpow : ∀ s, |s| ≤ h → c * |s| ^ ℓ ≤ g s)
    (C θ κ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hκ : 1 < κ)
    (J : ℕ) (r ν : Fin J → ℝ) (hr : ∀ j, 0 ≤ r j) (hν : ∀ j, 0 ≤ ν j)
    (hR : let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
            fun s y => ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
          ∀ᵐ c' ∂(volume.restrict (I.1 ×ˢ I.2)),
            -θ * G c'.2 - C * g c'.1 ^ κ ≤ R c'.1 c'.2 ∧
            |deriv (fun s => R s c'.2) c'.1| ≤ C * ∑ j, |c'.1| ^ r j * G c'.2 ^ ν j)
    (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hσκ : 1 < σ * κ)
    (hσj : ∀ j, 1 < σ * (r j + 1) / ℓ + ν j) :
    DiffDefect U z P Hs I g G (fun ε => ε ^ σ)
```

#### Existence of an admissible defect exponent

For finitely many exponent pairs with $r_j,\nu_j\ge0$, $\ell\ge1$ and $\kappa>1$,
such a $\sigma$ exists exactly when $(r_j+1)/\ell+\nu_j>1$ for every $j$.

```lean
theorem defect_of_powers_exponent_iff (ℓ κ : ℝ) (hℓ : 1 ≤ ℓ) (hκ : 1 < κ)
    (J : ℕ) (r ν : Fin J → ℝ) (hr : ∀ j, 0 ≤ r j) (hν : ∀ j, 0 ≤ ν j) :
    (∃ σ, 0 < σ ∧ σ < 1 ∧ 1 < σ * κ ∧ ∀ j, 1 < σ * (r j + 1) / ℓ + ν j) ↔
      ∀ j, 1 < (r j + 1) / ℓ + ν j
```

#### A value bound alone does not imply the derivative condition

With $g(s)=s^2$, the locally Lipschitz remainder $r(s)=s^4\sin(s^{-2})/4$ for $s\ne0$,
extended by zero, satisfies $|r(s)|\le g(s)^2/4$. For every admissible defect scale and every
measurable transverse weight with positive finite Gibbs integral, the normalized derivative
defect of $R(s,y)=r(s)$ tends to $+\infty$. The conclusion also holds without monotonicity of
the scale.

```lean
theorem value_bound_not_sufficient :
    LocallyLipschitz oscRemainder ∧ (∀ s, |oscRemainder s| ≤ (s ^ 2) ^ 2 / 4) ∧
    ∀ (N : ℕ) (Y : Set (EuclideanSpace ℝ (Fin N))) (G : EuclideanSpace ℝ (Fin N) → ℝ),
      MeasurableSet Y → Measurable G →
      (∀ ε > 0, 0 < ∫ y in Y, Real.exp (-G y / ε) ∧
        IntegrableOn (fun y => Real.exp (-G y / ε)) Y) →
      ∀ δ : ℝ → ℝ, (∀ ε > 0, 0 < δ ε) → Tendsto δ (𝓝[>] 0) (𝓝 0) →
        Tendsto (fun ε => δ ε / (ε * Real.log (1 / ε))) (𝓝[>] 0) atTop →
        Tendsto (fun ε =>
            (∫ c in ({s : ℝ | s ^ 2 < 2 * δ ε} ×ˢ Y),
              Real.exp (-(G c.2 + oscRemainder c.1) / ε) * |deriv oscRemainder c.1|) /
            (ε * ∫ y in Y, Real.exp (-G y / ε)))
          (𝓝[>] 0) atTop
```

#### Transverse determinant at a quadratic saddle

Let $A_*$ be a symmetric index-one configuration Hessian, with unstable eigenvalue
$-\lambda_1$ and unit eigendirection $e$. In the transverse frame of the kinetic saddle chart,
the Hamiltonian Hessian block $B_*$ is positive definite and
$\det B_*=(a/\mu)|\det A_*|$, where $a$ is the chart diffusivity and
$\mu=(\sqrt{\gamma^2+4\lambda_1}-\gamma)/2$.

```lean
theorem quadratic_saddle_det (hd0 : 0 < d) (γ : ℝ) (hγ : 0 < γ) (A : Matrix (Fin d) (Fin d) ℝ)
    (lam1 : ℝ) (e : Pos d) (hA : MorseIndexOne A lam1 e)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] Phase d)
    (hE : ∀ y, inner ℝ (qsNormal γ lam1 e) (E y) = 0) :
    (qsTransverseMatrix A E).PosDef ∧
      (qsTransverseMatrix A E).det = qsDiff γ lam1 / qsRate γ lam1 * |A.det|
```

#### Nondegenerate quadratic saddle

At a $C^3$ saddle with index-one Hessian $A_*$, the local Taylor remainder has zero derivatives
through order two at the origin and satisfies the profile and defect conditions on sufficiently
small bridges, with $\delta_\varepsilon=\varepsilon^{3/4}$. Under the global saddle and
terminal conditions, the diffusive capacity is asymptotic to

$$
\frac{\mu}{2\pi}\frac{(2\pi\varepsilon)^d}{\sqrt{|\det A_*|}}\,e^{-H_*/\varepsilon}.
$$

With a quadratic starting well of Hessian $Q_a$, the hitting time is asymptotic to
$(2\pi/\mu)\sqrt{|\det A_*|/\det Q_a}\,e^{(H_*-U(q_a))/\varepsilon}$ uniformly on $V_0$.

```lean
theorem ek_quadratic_saddle (hd0 : 0 < d) (hd : Module.finrank ℝ (Phase d) = (2 * d - 1) + 1)
    (U : Pos d → ℝ) (γ : ℝ) (hγ : 0 < γ) (qs : Pos d) (Hs : ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (lam1 : ℝ) (e : Pos d) (hA : MorseIndexOne A lam1 e)
    (hexp : QuadSaddleExpansion U qs Hs A)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] Phase d)
    (P : Chart (2 * d - 1) ≃L[ℝ] Phase d)
    (hchart : DiffChart γ (qsNormal γ lam1 e) E P (qsDiff γ lam1)) :
    let μ := qsRate γ lam1
    let a := qsDiff γ lam1
    let z : Phase d := Phase.mk qs 0
    let n : Phase d := qsNormal γ lam1 e
    let g : ℝ → ℝ := fun s => μ / (2 * a) * s ^ 2
    let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun y => (1 / 2) * hamHessForm A (E y)
    let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
      fun s y => ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
    ∃ rs₀ > 0,
      (∃ r₀ C : ℝ, 0 < r₀ ∧ 4 * rs₀ < r₀ ∧ 0 ≤ C ∧
        ContDiffOn ℝ 3 (fun c : Chart (2 * d - 1) => R (WithLp.ofLp c).1 (WithLp.ofLp c).2)
          {c | g (WithLp.ofLp c).1 < r₀ ∧ G (WithLp.ofLp c).2 < r₀} ∧
        R 0 0 = 0 ∧
        fderiv ℝ (fun c : Chart (2 * d - 1) => R (WithLp.ofLp c).1 (WithLp.ofLp c).2) 0 = 0 ∧
        fderiv ℝ (fderiv ℝ (fun c : Chart (2 * d - 1) => R (WithLp.ofLp c).1 (WithLp.ofLp c).2)) 0
          = 0 ∧
        (∀ s y, g s < r₀ → G y < r₀ →
          |R s y| ≤ C * (g s + G y) ^ (3 / 2 : ℝ) ∧
          |deriv (fun s' => R s' y) s| ≤ C * (s ^ 2 + G y)) ∧
        ∀ rs ∈ Ioc 0 rs₀,
          DiffProfiles U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) r₀ g G
              (fun t => C * t ^ (3 / 2 : ℝ)) ∧
          DiffDefect U z P Hs ({s | g s < 4 * rs}, {y | G y < rs}) g G
              (fun ε => ε ^ (3 / 4 : ℝ))) ∧
      (∀ rs ∈ Ioc 0 rs₀, ∀ qa qb : Pos d, Standing U qa qb →
        DiffGlobal U qa qb z n P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) g →
        ∀ lam, IsLevel U qa qb lam → ∀ A' B' : Set (Phase d),
          IsTerminal U lam qa A' → IsTerminal U lam qb B' →
          DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) A' →
          DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) B' →
          (fun ε => (capDiff hd U P Hs a A' B' ε).toReal) ~[𝓝[>] (0 : ℝ)]
            fun ε => μ / (2 * Real.pi) * (2 * Real.pi * ε) ^ (d : ℝ) / Real.sqrt |A.det| *
              Real.exp (-Hs / ε)) ∧
      (∀ qa qb : Pos d, Standing U qa qb →
        ∀ Qa : Matrix (Fin d) (Fin d) ℝ, QuadMin U qa Qa →
        ∀ B' : Set (Phase d), ∃ V₀ ∈ 𝓝 (Phase.mk qa 0), ∀ rs ∈ Ioc 0 rs₀,
          DiffGlobal U qa qb z n P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) g →
          ∀ lam, IsLevel U qa qb lam → IsTerminal U lam qb B' →
          DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) B' →
          ∀ A' ⊆ V₀, IsTerminal U lam qa A' →
          DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) A' →
          ∀ w : ℝ → ℝ → ℝ → Phase d → ℝ,
            (∀ ε > 0, ∀ k > 0, IsPenalizedSolution U γ ε B' k (w ε k)) →
            ((fun ε => (Raw.hitTime (w ε) (Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
              fun ε => 2 * Real.pi / μ * Real.sqrt (|A.det| / Qa.det) *
                Real.exp ((Hs - U qa) / ε)) ∧
            ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V₀, Raw.hitTime (w ε) x < ∞ ∧
              |(Raw.hitTime (w ε) x).toReal / (2 * Real.pi / μ * Real.sqrt (|A.det| / Qa.det) *
                Real.exp ((Hs - U qa) / ε)) - 1| ≤ η)
```

#### Global conditions for Morse double wells

Suppose a confining $C^2$ potential has exactly two local minima and a unique critical point at
their communication height. Assume that this point is a nondegenerate index-one saddle with
$C^3$ regularity near it. One sign of the unstable eigenvector works for every positive friction
and admissible frame. Sufficiently small bridges and tilted terminal ellipsoids then satisfy
the global diffusive saddle and placement conditions.

```lean
theorem morse_double_well_global (U : Pos d → ℝ) (qa qb qs : Pos d) (lam1 : ℝ) (e₀ : Pos d)
    (hM : MorseDoubleWell U qa qb qs lam1 e₀) :
    ∃ e : Pos d, (e = e₀ ∨ e = -e₀) ∧
      ∀ γ > 0, ∀ (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] Phase d)
        (P : Chart (2 * d - 1) ≃L[ℝ] Phase d),
        DiffChart γ (qsNormal γ lam1 e) E P (qsDiff γ lam1) →
        let g : ℝ → ℝ := fun s => qsRate γ lam1 / (2 * qsDiff γ lam1) * s ^ 2
        let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
          fun y => (1 / 2) * hamHessForm (hessMat U qs) (E y)
        let Hs := Raw.commHeight U (Phase.mk qa 0) (Phase.mk qb 0)
        ∃ r₁ > 0, ∀ rs ∈ Ioc 0 r₁,
          DiffGlobal U qa qb (Phase.mk qs 0) (qsNormal γ lam1 e) P Hs rs
            ({s | g s < 4 * rs}, {y | G y < rs}) g ∧
          ∀ θA > 0, ∀ θB > 0, ∃ ϱ > 0, ∀ rA ∈ Ioo 0 ϱ, ∀ rB ∈ Ioo 0 ϱ,
            DiffPlacement U (Phase.mk qs 0) P Hs rs ({s | g s < 4 * rs}, {y | G y < rs})
              (tiltedEllipsoid qa θA rA) ∧
            DiffPlacement U (Phase.mk qs 0) P Hs rs ({s | g s < 4 * rs}, {y | G y < rs})
              (tiltedEllipsoid qb θB rB)
```

#### Kramers formula for Morse double wells

Under the Morse double-well assumptions and with a positive definite Hessian at $q_a$, take
sufficiently small admissible tilted terminals with $A\subset V_0$. Then

$$
T_\varepsilon(x)\sim\frac{2\pi}{\mu}
\sqrt{\frac{|\det\nabla^2 U(q_*)|}{\det\nabla^2 U(q_a)}}\,
e^{(H_*-U(q_a))/\varepsilon}
$$

uniformly on $V_0$, with $\mu=(\sqrt{\gamma^2+4\lambda_1}-\gamma)/2$ for the unique
negative saddle eigenvalue $-\lambda_1$.

```lean
theorem kramers_formula (U : Pos d → ℝ) (qa qb qs : Pos d) (lam1 : ℝ) (e₀ : Pos d)
    (hM : MorseDoubleWell U qa qb qs lam1 e₀) (hQa : (hessMat U qa).PosDef) :
    let Hs := Raw.commHeight U (Phase.mk qa 0) (Phase.mk qb 0)
    ∀ γ > 0,
      let F : ℝ → ℝ := fun ε => 2 * Real.pi / qsRate γ lam1 *
        Real.sqrt (|(hessMat U qs).det| / (hessMat U qa).det) * Real.exp ((Hs - U qa) / ε)
      ∀ θB > 0, ∃ ϱB > 0, ∀ rB ∈ Ioo 0 ϱB,
        ∃ V₀ ∈ 𝓝 (Phase.mk qa 0), ∀ lam, IsLevel U qa qb lam →
          IsTerminal U lam qb (tiltedEllipsoid qb θB rB) →
          ∀ θA > 0, ∃ ϱA > 0, ∀ rA ∈ Ioo 0 ϱA,
            tiltedEllipsoid qa θA rA ⊆ V₀ → IsTerminal U lam qa (tiltedEllipsoid qa θA rA) →
            ∀ w : ℝ → ℝ → ℝ → Phase d → ℝ,
              (∀ ε > 0, ∀ k > 0,
                IsPenalizedSolution U γ ε (tiltedEllipsoid qb θB rB) k (w ε k)) →
              ((fun ε => (Raw.hitTime (w ε) (Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)] F) ∧
              ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V₀,
                Raw.hitTime (w ε) x < ∞ ∧ |(Raw.hitTime (w ε) x).toReal / F ε - 1| ≤ η
```

#### Degenerate power saddle

Suppose the potential on an open set $O$ about the saddle is $H_*-\Lambda|q_1|^m+U_\perp(q')$,
with $m>2$, $\Lambda>0$ and finite nonnegative convex $U_\perp$ with bounded small sublevel
sets and $U_\perp(0)=0$.
Fix $r_0>0$ for which the configuration projection of
$\Phi(\{g\lt r_0\}\times\{G\lt r_0\})$ lies in $O$, where $\Phi$ is the phase chart and
$g,G$ are the power-saddle profiles. For some threshold $r_{s,0}>0$ with $4r_{s,0}\lt r_0$,
every bridge scale $0\lt r_s\le r_{s,0}$ gives a split with modulus $Cu^{3/2-1/m}$. The defect
condition holds for $m/(2m-2)\lt\sigma\lt1$. With the global saddle and terminal conditions,
$a=\gamma/(1+\gamma^2)$ and

$$
\mathcal G^{\mathrm D}_\varepsilon(A,B)\sim
\frac{\sqrt{2\pi}\,\Lambda^{1/m}}{2\gamma\Gamma(1+1/m)}
\varepsilon^{3/2-1/m}e^{-H_*/\varepsilon} Z_{\mathrm{tr},\varepsilon},
$$

where $Z_{\mathrm{tr},\varepsilon}=(2\pi\varepsilon)^{(d-1)/2}
\int_{\{U_\perp\lt\rho\}}e^{-U_\perp/\varepsilon}\,\mathrm{d}q'$ for sufficiently small
fixed $\rho>0$.

```lean
theorem ek_power_saddle (hd0 : 0 < d) (hd : Module.finrank ℝ (Phase d) = (2 * d - 1) + 1)
    (U : Pos d → ℝ) (γ : ℝ) (hγ : 0 < γ) (Λ m : ℝ) (hΛ : 0 < Λ) (hm : 2 < m) (Hs : ℝ)
    (Ψ : Pos d ≃ᵃⁱ[ℝ] Chart (d - 1)) (Uperp : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (hUc : ConvexOn ℝ univ Uperp) (hUn : ∀ y, 0 ≤ Uperp y) (hU0 : Uperp 0 = 0)
    (hUsub : ∃ ρ > 0, Bornology.IsBounded {y | Uperp y < ρ})
    (O : Set (Pos d)) (hO : IsOpen O) (hcenter : Ψ.symm 0 ∈ O)
    (hloc : EqOn U
      (fun q => Hs - Λ * |(WithLp.ofLp (Ψ q)).1| ^ m + Uperp (WithLp.ofLp (Ψ q)).2) O)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] Phase d)
    (P : Chart (2 * d - 1) ≃L[ℝ] Phase d)
    (hchart : DiffChart γ (psNormal γ (psDir Ψ)) E P (γ / (1 + γ ^ 2))) :
    let z : Phase d := Phase.mk (Ψ.symm 0) 0
    let g := (psProfiles γ Λ m Ψ Uperp E).1
    let G := (psProfiles γ Λ m Ψ Uperp E).2
    let a := γ / (1 + γ ^ 2)
    ∀ r₀ > 0, (∀ s y, g s < r₀ → G y < r₀ → (z + P (WithLp.toLp 2 (s, y))).q ∈ O) →
    ∃ rs₀ > 0, ∃ C : ℝ, 4 * rs₀ < r₀ ∧ 0 ≤ C ∧
      (∀ rs ∈ Ioc 0 rs₀,
        DiffProfiles U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) r₀ g G
            (fun u => C * u ^ (3 / 2 - 1 / m)) ∧
        ∀ σ, m / (2 * m - 2) < σ → σ < 1 →
          DiffDefect U z P Hs ({s | g s < 4 * rs}, {y | G y < rs}) g G (fun ε => ε ^ σ)) ∧
      (∀ rs ∈ Ioc 0 rs₀, ∀ qa qb : Pos d, Standing U qa qb →
        DiffGlobal U qa qb z (psNormal γ (psDir Ψ)) P Hs rs
          ({s | g s < 4 * rs}, {y | G y < rs}) g →
        ∀ lam, IsLevel U qa qb lam → ∀ A' B' : Set (Phase d),
          IsTerminal U lam qa A' → IsTerminal U lam qb B' →
          DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) A' →
          DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) B' →
          ((fun ε => (capDiff hd U P Hs a A' B' ε).toReal) ~[𝓝[>] (0 : ℝ)]
            fun ε => ε * a * Real.exp (-Hs / ε) *
              (∫ y in {y | G y < rs}, Real.exp (-G y / ε)) /
              ∫ s in {s | g s < 4 * rs}, Real.exp (-g s / ε)) ∧
          ∃ ρ₀ > 0, ∀ ρ ∈ Ioo 0 ρ₀,
            (fun ε => (capDiff hd U P Hs a A' B' ε).toReal) ~[𝓝[>] (0 : ℝ)]
              fun ε => Real.sqrt (2 * Real.pi) * Λ ^ (1 / m) /
                (2 * γ * Real.Gamma (1 + 1 / m)) * ε ^ (3 / 2 - 1 / m) *
                Real.exp (-Hs / ε) * psZtr Uperp ρ ε)
```

#### One-dimensional quartic saddle

For the local quartic model on $O$ in dimension one, fix $r_0>0$ such that the configuration
projection of $\Phi(\{g\lt r_0\}\times\{G\lt r_0\})$ lies in $O$. There is a threshold
$r_{s,0}>0$ with $4r_{s,0}\lt r_0$ such that for $0\lt r_s\le r_{s,0}$ the modulus is
$Cu^{5/4}$ and the defect scale is $\varepsilon^{3/4}$. With the global saddle and terminal conditions,
$\mathcal G^{\mathrm D}_\varepsilon(A,B)\sim
2\sqrt{2\pi}\,\Lambda^{1/4}\varepsilon^{5/4}e^{-H_*/\varepsilon}/(\gamma\Gamma(1/4))$.
If the starting well has scalar quadratic coefficient $Q_a>0$, then

$$
T_\varepsilon(x)\sim
\frac{\gamma\Gamma(1/4)}{\Lambda^{1/4}\sqrt{Q_a}}\sqrt{\frac\pi2}\,
\varepsilon^{-1/4}e^{(H_*-U(q_a))/\varepsilon}
$$

uniformly on $V_0$.

```lean
theorem ek_quartic_saddle (hd : Module.finrank ℝ (Phase 1) = (2 * 1 - 1) + 1)
    (U : Pos 1 → ℝ) (γ : ℝ) (hγ : 0 < γ) (Λ : ℝ) (hΛ : 0 < Λ) (Hs : ℝ)
    (Ψ : Pos 1 ≃ᵃⁱ[ℝ] Chart (1 - 1))
    (O : Set (Pos 1)) (hO : IsOpen O) (hcenter : Ψ.symm 0 ∈ O)
    (hloc : EqOn U (fun q => Hs - Λ * |(WithLp.ofLp (Ψ q)).1| ^ (4 : ℝ)) O)
    (E : EuclideanSpace ℝ (Fin (2 * 1 - 1)) →ₗᵢ[ℝ] Phase 1)
    (P : Chart (2 * 1 - 1) ≃L[ℝ] Phase 1)
    (hchart : DiffChart γ (psNormal γ (psDir Ψ)) E P (γ / (1 + γ ^ 2))) :
    let z : Phase 1 := Phase.mk (Ψ.symm 0) 0
    let g := (psProfiles γ Λ 4 Ψ (fun _ => 0) E).1
    let G := (psProfiles γ Λ 4 Ψ (fun _ => 0) E).2
    let a := γ / (1 + γ ^ 2)
    ∀ r₀ > 0, (∀ s y, g s < r₀ → G y < r₀ → (z + P (WithLp.toLp 2 (s, y))).q ∈ O) →
    ∃ rs₀ > 0, ∃ C : ℝ, 4 * rs₀ < r₀ ∧ 0 ≤ C ∧
      (∀ rs ∈ Ioc 0 rs₀,
        DiffProfiles U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) r₀ g G
            (fun u => C * u ^ (5 / 4 : ℝ)) ∧
        DiffDefect U z P Hs ({s | g s < 4 * rs}, {y | G y < rs}) g G
            (fun ε => ε ^ (3 / 4 : ℝ))) ∧
      (∀ rs ∈ Ioc 0 rs₀, ∀ qa qb : Pos 1, Standing U qa qb →
        DiffGlobal U qa qb z (psNormal γ (psDir Ψ)) P Hs rs
          ({s | g s < 4 * rs}, {y | G y < rs}) g →
        ∀ lam, IsLevel U qa qb lam → ∀ A' B' : Set (Phase 1),
          IsTerminal U lam qa A' → IsTerminal U lam qb B' →
          DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) A' →
          DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) B' →
          (fun ε => (capDiff hd U P Hs a A' B' ε).toReal) ~[𝓝[>] (0 : ℝ)]
            fun ε => 2 * Real.sqrt (2 * Real.pi) * Λ ^ (1 / 4 : ℝ) / (γ * Real.Gamma (1 / 4)) *
              ε ^ (5 / 4 : ℝ) * Real.exp (-Hs / ε)) ∧
      (∀ qa qb : Pos 1, Standing U qa qb →
        ∀ Qa : ℝ, QuadMin U qa (Matrix.of fun _ _ => Qa) →
        ∀ B' : Set (Phase 1), ∃ V₀ ∈ 𝓝 (Phase.mk qa 0), IsOpen V₀ ∧ ∀ rs ∈ Ioc 0 rs₀,
          DiffGlobal U qa qb z (psNormal γ (psDir Ψ)) P Hs rs
            ({s | g s < 4 * rs}, {y | G y < rs}) g →
          ∀ lam, IsLevel U qa qb lam → IsTerminal U lam qb B' →
          DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) B' →
          Disjoint (closure V₀) B' ∧ ∀ A' ⊆ V₀, IsTerminal U lam qa A' →
          DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) A' →
          ∀ w : ℝ → ℝ → ℝ → Phase 1 → ℝ,
            (∀ ε > 0, ∀ k > 0, IsPenalizedSolution U γ ε B' k (w ε k)) →
            ((fun ε => (Raw.hitTime (w ε) (Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
              fun ε => γ * Real.Gamma (1 / 4) / (Λ ^ (1 / 4 : ℝ) * Real.sqrt Qa) *
                Real.sqrt (Real.pi / 2) * ε ^ (-(1 / 4 : ℝ)) * Real.exp ((Hs - U qa) / ε)) ∧
            ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V₀, Raw.hitTime (w ε) x < ∞ ∧
              |(Raw.hitTime (w ε) x).toReal / (γ * Real.Gamma (1 / 4) / (Λ ^ (1 / 4 : ℝ) *
                Real.sqrt Qa) * Real.sqrt (Real.pi / 2) * ε ^ (-(1 / 4 : ℝ)) *
                Real.exp ((Hs - U qa) / ε)) - 1| ≤ η)
```

#### Quartic saddle with corner minima

For $U(q)=|1-q^4|$, the two strict minima are $-1$ and $1$, and the communication height is
$1$. The theorem constructs the diffusive saddle and admissible small tilted terminals for
each positive friction and level in $(0,1)$. The same open starting neighborhood $V_0$ works
for every friction. The capacity and time asymptotics are

$$
\mathcal G^{\mathrm D}_\varepsilon(A,B)\sim
\frac{2\sqrt{2\pi}}{\gamma\Gamma(1/4)}\,\varepsilon^{5/4}e^{-1/\varepsilon},
\qquad T_\varepsilon(x)\sim\frac{\gamma\Gamma(1/4)}4\,\varepsilon^{1/4} e^{1/\varepsilon},
$$

with the time asymptotic uniform on $V_0$.

```lean
theorem example_global_corner (hd : Module.finrank ℝ (Phase 1) = (2 * 1 - 1) + 1) :
    let qa : Pos 1 := EuclideanSpace.single 0 (-1)
    let qb : Pos 1 := EuclideanSpace.single 0 1
    Standing cornerU qa qb ∧
    (∃ ρ > 0, ∀ q, dist q qa < ρ → q ≠ qa → cornerU qa < cornerU q) ∧
    (∃ ρ > 0, ∀ q, dist q qb < ρ → q ≠ qb → cornerU qb < cornerU q) ∧
    Raw.commHeight cornerU (Phase.mk qa 0) (Phase.mk qb 0) = 1 ∧
    ∃ V₀ ∈ 𝓝 (Phase.mk qa 0), IsOpen V₀ ∧ ∀ γ > 0, ∀ θA > 0, ∀ θB > 0,
      ∃ (E : EuclideanSpace ℝ (Fin (2 * 1 - 1)) →ₗᵢ[ℝ] Phase 1)
        (P : Chart (2 * 1 - 1) ≃L[ℝ] Phase 1) (rs : ℝ)
        (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * 1 - 1)))),
        DiffusiveSaddle hd cornerU γ qa qb 0 (psNormal γ (EuclideanSpace.single 0 1)) E P 1 (γ / (1 + γ ^ 2)) rs IY ∧
        ∀ lam ∈ Ioo (0 : ℝ) 1, ∃ ϱB > 0, ∀ rB ∈ Ioo 0 ϱB,
          IsTerminal cornerU lam qb (tiltedEllipsoid qb θB rB) ∧
          DiffPlacement cornerU 0 P 1 rs IY (tiltedEllipsoid qb θB rB) ∧
          Disjoint (closure V₀) (tiltedEllipsoid qb θB rB) ∧
          ∃ ϱA > 0, ∀ rA ∈ Ioo 0 ϱA,
            tiltedEllipsoid qa θA rA ⊆ V₀ ∧
            IsTerminal cornerU lam qa (tiltedEllipsoid qa θA rA) ∧
            DiffPlacement cornerU 0 P 1 rs IY (tiltedEllipsoid qa θA rA) ∧
            ((fun ε => (capDiff hd cornerU P 1 (γ / (1 + γ ^ 2)) (tiltedEllipsoid qa θA rA)
                (tiltedEllipsoid qb θB rB) ε).toReal) ~[𝓝[>] (0 : ℝ)]
              fun ε => 2 * Real.sqrt (2 * Real.pi) / (γ * Real.Gamma (1 / 4)) *
                ε ^ (5 / 4 : ℝ) * Real.exp (-1 / ε)) ∧
            ∀ w : ℝ → ℝ → ℝ → Phase 1 → ℝ,
              (∀ ε > 0, ∀ k > 0,
                IsPenalizedSolution cornerU γ ε (tiltedEllipsoid qb θB rB) k (w ε k)) →
              ((fun ε => (Raw.hitTime (w ε) (Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
                fun ε => γ * Real.Gamma (1 / 4) / 4 * ε ^ (1 / 4 : ℝ) * Real.exp (1 / ε)) ∧
              ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V₀,
                Raw.hitTime (w ε) x < ∞ ∧
                |(Raw.hitTime (w ε) x).toReal /
                  (γ * Real.Gamma (1 / 4) / 4 * ε ^ (1 / 4 : ℝ) * Real.exp (1 / ε)) - 1| ≤ η
```

## Proof status

- The library contains no `sorry` and declares no axioms. The comparator challenges contain 24
  intentional theorem-proof holes, two in [the Palomar Challenge](Challenge.lean) and one in
  each of the [22 per-theorem challenges](GeometricKineticEKAudit/Challenge/).
- The 22 frozen theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
- Each anchor file in `GeometricKineticEK/Frozen/Thm/` proves its theorem by applying a provider
  theorem from `GeometricKineticEK/Frozen/Thm/Provider/`, which assembles the proof from
  `GeometricKineticEK/Helper/` and `GeometricKineticEK/Foundations/`.
- The auxiliary results from the literature used in the formalized proofs are proved in Lean
  from Mathlib and Tau Ceti.

## Errata and deviations

[`docs/ERRATA-AND-DEVIATIONS.md`](docs/ERRATA-AND-DEVIATIONS.md) records every difference between
the Lean statements and the manuscript.

| Source | Errata | Deviations in the statements | Equivalent reformulations | Proof supplements and route |
|---|---|---|---|---|
| Manuscript | 1 | 14 | 13 | 10 |

The table counts numbered entries. The geometric-capacity entry (D1) covers six theorem-level
instances of capacity reformulation. The six D1 tags on the starting-well corollaries are
capacity-notation cross-references and are excluded from the replacement count.

The main points:

- The coupled logarithmic example in the manuscript has a misprint in the expression
  for the profile quotient.
- Several hypotheses are weaker than printed, so the theorems are stronger: the diffusive chart
  need not be oriented, the cusp modulus `ω` need not be continuous, and the penalized solutions
  need only be continuous for positive time rather than Hölder continuous.
- The theorems add the conclusions that the hitting time is finite and the capacity positive and
  finite for small `ε`.
- `GKEK.penalized_exists` freezes only the special case of `ca:lem:pde-kinetic-evolution` that the
  main theorems need: existence for the penalized problem, with any Borel set `B`, globally in
  time. The general lemma is proved in the library as internal results, which are not frozen.

- The examples record the quantifier order for the starting neighborhood, uniformity of the
  time asymptotic and the scope of the power-saddle hypotheses.

## Default values

Lean functions are total, so Mathlib gives operations such as `x / 0` or the integral of a
non-integrable function a default value. [`docs/DEFAULT-VALUES.md`](docs/DEFAULT-VALUES.md) lists
where the asymptotic formulas use such operations and which hypotheses and conclusions
exclude their default values.

## Toolchain and dependencies

- Lean `leanprover/lean4:v4.36.0-rc2` (see [`lean-toolchain`](lean-toolchain)).
- [Mathlib](https://github.com/leanprover-community/mathlib4) at commit
  `048fffa1dbcd080d3058fab41d8c188168595c22`.
- [Tau Ceti](https://github.com/TauCetiProject/TauCeti) at commit
  `91942aa9ff8cea04d0d9905b80f75c07ce2379c4`.

Both are pinned in [`lakefile.toml`](lakefile.toml) and
[`lake-manifest.json`](lake-manifest.json). Mathlib is pinned to the commit that Tau Ceti's own
manifest uses. General results of analysis and measure theory, for example on Sobolev functions,
weak derivatives, mollification and Lebesgue spaces, come from Mathlib and Tau Ceti. Everything
specific to the paper, including the regularity theory for kinetic equations and the solution
theory of the Cauchy problem, is proved in this repository.

## Building

Install [elan](https://github.com/leanprover/elan), then run, from the repository root:

```sh
lake exe cache get   # download prebuilt Mathlib
lake build           # build the library (Tau Ceti and this project are built from source)
```

The first build compiles Tau Ceti and 1,422 project modules from source. Allow several hours
on a laptop or a hosted runner with two cores.

### Axiom check

```sh
lake env lean GeometricKineticEKAudit/AxiomsAudit.lean
```

prints the axiom dependencies for all 22 frozen theorems. For example,

```
'GKEK.ek_cusp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Comparator checks

Each frozen theorem also has a challenge for
[comparator](https://github.com/leanprover/comparator), run through `lake comparator`, which is
part of the pinned Lean toolchain:

| Configuration | Challenge | Solution |
|---|---|---|
| [`comparators/EkCusp.json`](comparators/EkCusp.json) | [`Challenge/EkCusp.lean`](GeometricKineticEKAudit/Challenge/EkCusp.lean) | [`Solution/EkCusp.lean`](GeometricKineticEKAudit/Solution/EkCusp.lean) |
| [`comparators/EkDiffusive.json`](comparators/EkDiffusive.json) | [`Challenge/EkDiffusive.lean`](GeometricKineticEKAudit/Challenge/EkDiffusive.lean) | [`Solution/EkDiffusive.lean`](GeometricKineticEKAudit/Solution/EkDiffusive.lean) |
| [`comparators/PenalizedExists.json`](comparators/PenalizedExists.json) | [`Challenge/PenalizedExists.lean`](GeometricKineticEKAudit/Challenge/PenalizedExists.lean) | [`Solution/PenalizedExists.lean`](GeometricKineticEKAudit/Solution/PenalizedExists.lean) |
| [`comparators/EkSeparable.json`](comparators/EkSeparable.json) | [`Challenge/EkSeparable.lean`](GeometricKineticEKAudit/Challenge/EkSeparable.lean) | [`Solution/EkSeparable.lean`](GeometricKineticEKAudit/Solution/EkSeparable.lean) |
| [`comparators/EkCuspQuadraticWell.json`](comparators/EkCuspQuadraticWell.json) | [`Challenge/EkCuspQuadraticWell.lean`](GeometricKineticEKAudit/Challenge/EkCuspQuadraticWell.lean) | [`Solution/EkCuspQuadraticWell.lean`](GeometricKineticEKAudit/Solution/EkCuspQuadraticWell.lean) |
| [`comparators/EkSeparableQuadraticWell.json`](comparators/EkSeparableQuadraticWell.json) | [`Challenge/EkSeparableQuadraticWell.lean`](GeometricKineticEKAudit/Challenge/EkSeparableQuadraticWell.lean) | [`Solution/EkSeparableQuadraticWell.lean`](GeometricKineticEKAudit/Solution/EkSeparableQuadraticWell.lean) |
| [`comparators/EkDiffusiveQuadraticWell.json`](comparators/EkDiffusiveQuadraticWell.json) | [`Challenge/EkDiffusiveQuadraticWell.lean`](GeometricKineticEKAudit/Challenge/EkDiffusiveQuadraticWell.lean) | [`Solution/EkDiffusiveQuadraticWell.lean`](GeometricKineticEKAudit/Solution/EkDiffusiveQuadraticWell.lean) |
| [`comparators/EkCuspPowerWell.json`](comparators/EkCuspPowerWell.json) | [`Challenge/EkCuspPowerWell.lean`](GeometricKineticEKAudit/Challenge/EkCuspPowerWell.lean) | [`Solution/EkCuspPowerWell.lean`](GeometricKineticEKAudit/Solution/EkCuspPowerWell.lean) |
| [`comparators/EkSeparablePowerWell.json`](comparators/EkSeparablePowerWell.json) | [`Challenge/EkSeparablePowerWell.lean`](GeometricKineticEKAudit/Challenge/EkSeparablePowerWell.lean) | [`Solution/EkSeparablePowerWell.lean`](GeometricKineticEKAudit/Solution/EkSeparablePowerWell.lean) |
| [`comparators/EkDiffusivePowerWell.json`](comparators/EkDiffusivePowerWell.json) | [`Challenge/EkDiffusivePowerWell.lean`](GeometricKineticEKAudit/Challenge/EkDiffusivePowerWell.lean) | [`Solution/EkDiffusivePowerWell.lean`](GeometricKineticEKAudit/Solution/EkDiffusivePowerWell.lean) |
| [`comparators/EkCuspQuadratic.json`](comparators/EkCuspQuadratic.json) | [`Challenge/EkCuspQuadratic.lean`](GeometricKineticEKAudit/Challenge/EkCuspQuadratic.lean) | [`Solution/EkCuspQuadratic.lean`](GeometricKineticEKAudit/Solution/EkCuspQuadratic.lean) |
| [`comparators/ExampleCusp1D.json`](comparators/ExampleCusp1D.json) | [`Challenge/ExampleCusp1D.lean`](GeometricKineticEKAudit/Challenge/ExampleCusp1D.lean) | [`Solution/ExampleCusp1D.lean`](GeometricKineticEKAudit/Solution/ExampleCusp1D.lean) |
| [`comparators/DefectOfPowers.json`](comparators/DefectOfPowers.json) | [`Challenge/DefectOfPowers.lean`](GeometricKineticEKAudit/Challenge/DefectOfPowers.lean) | [`Solution/DefectOfPowers.lean`](GeometricKineticEKAudit/Solution/DefectOfPowers.lean) |
| [`comparators/DefectOfPowersExponentIff.json`](comparators/DefectOfPowersExponentIff.json) | [`Challenge/DefectOfPowersExponentIff.lean`](GeometricKineticEKAudit/Challenge/DefectOfPowersExponentIff.lean) | [`Solution/DefectOfPowersExponentIff.lean`](GeometricKineticEKAudit/Solution/DefectOfPowersExponentIff.lean) |
| [`comparators/ValueBoundNotSufficient.json`](comparators/ValueBoundNotSufficient.json) | [`Challenge/ValueBoundNotSufficient.lean`](GeometricKineticEKAudit/Challenge/ValueBoundNotSufficient.lean) | [`Solution/ValueBoundNotSufficient.lean`](GeometricKineticEKAudit/Solution/ValueBoundNotSufficient.lean) |
| [`comparators/QuadraticSaddleDet.json`](comparators/QuadraticSaddleDet.json) | [`Challenge/QuadraticSaddleDet.lean`](GeometricKineticEKAudit/Challenge/QuadraticSaddleDet.lean) | [`Solution/QuadraticSaddleDet.lean`](GeometricKineticEKAudit/Solution/QuadraticSaddleDet.lean) |
| [`comparators/EkQuadraticSaddle.json`](comparators/EkQuadraticSaddle.json) | [`Challenge/EkQuadraticSaddle.lean`](GeometricKineticEKAudit/Challenge/EkQuadraticSaddle.lean) | [`Solution/EkQuadraticSaddle.lean`](GeometricKineticEKAudit/Solution/EkQuadraticSaddle.lean) |
| [`comparators/MorseDoubleWellGlobal.json`](comparators/MorseDoubleWellGlobal.json) | [`Challenge/MorseDoubleWellGlobal.lean`](GeometricKineticEKAudit/Challenge/MorseDoubleWellGlobal.lean) | [`Solution/MorseDoubleWellGlobal.lean`](GeometricKineticEKAudit/Solution/MorseDoubleWellGlobal.lean) |
| [`comparators/KramersFormula.json`](comparators/KramersFormula.json) | [`Challenge/KramersFormula.lean`](GeometricKineticEKAudit/Challenge/KramersFormula.lean) | [`Solution/KramersFormula.lean`](GeometricKineticEKAudit/Solution/KramersFormula.lean) |
| [`comparators/EkPowerSaddle.json`](comparators/EkPowerSaddle.json) | [`Challenge/EkPowerSaddle.lean`](GeometricKineticEKAudit/Challenge/EkPowerSaddle.lean) | [`Solution/EkPowerSaddle.lean`](GeometricKineticEKAudit/Solution/EkPowerSaddle.lean) |
| [`comparators/EkQuarticSaddle.json`](comparators/EkQuarticSaddle.json) | [`Challenge/EkQuarticSaddle.lean`](GeometricKineticEKAudit/Challenge/EkQuarticSaddle.lean) | [`Solution/EkQuarticSaddle.lean`](GeometricKineticEKAudit/Solution/EkQuarticSaddle.lean) |
| [`comparators/ExampleGlobalCorner.json`](comparators/ExampleGlobalCorner.json) | [`Challenge/ExampleGlobalCorner.lean`](GeometricKineticEKAudit/Challenge/ExampleGlobalCorner.lean) | [`Solution/ExampleGlobalCorner.lean`](GeometricKineticEKAudit/Solution/ExampleGlobalCorner.lean) |

- A **challenge** states the theorem, byte for byte as in its anchor file, with a single
  intentional `sorry`. It imports only Mathlib and exactly the frozen definition modules that the
  statement uses, so a reader can check the claim from the challenge and those definitions alone.
- The **solution** imports the anchor file, which proves the theorem from the library.
- The **configuration** names the theorem, permits only the axioms `propext`, `Classical.choice`
  and `Quot.sound`, and asks for an independent replay of the solution by the nanoda kernel
  (`nanoda_bin`, shipped with the Lean toolchain) in addition to Lean's own kernel.

Comparator builds and exports both modules in a `bwrap` sandbox and checks that the statement and
its whole dependency closure agree between challenge and solution, and that the proof uses only the
permitted axioms. It then replays the solution in the external kernels of the configuration
(nanoda) and, last, in Lean's own kernel (`leanchecker`). Install bubblewrap (on Debian or Ubuntu,
`sudo apt-get install bubblewrap`; on Ubuntu 24.04 unprivileged user namespaces must also be
allowed, see the comparator workflow), build the project, and run, one configuration at a time,

```sh
for cfg in comparators/*.json; do
  lake env lake comparator --config "$cfg" || exit
done
```

(`lake env` puts the toolchain's `nanoda_bin` on `PATH`). Each run ends with
`Your solution is okay!` on success.

**Initial results (2026-11-27).** The statement and axiom checks passed locally for
`EkCusp`, `EkDiffusive` and `PenalizedExists`. Nanoda accepted the first two in about
2.5 minutes each and the third in about 1.5 minutes. The exporter peaked at about
9 GB of memory, the exports used about 2 GB of disk, and nanoda peaked at about 2 GB of memory.

**Release verification.** Nanoda accepted all 22 comparator configurations on the earlier
preparation tree before the kernel-performance fixes. Native `leanchecker` replay completed
for `DefectOfPowers`, `DefectOfPowersExponentIff`, `MorseDoubleWellGlobal`,
`QuadraticSaddleDet` and `ValueBoundNotSufficient`. The host memory guard stopped the other 17 native replays
after nanoda accepted them. On the exact proposed tree submitted for release review, the rebuilt
exports passed statement identity, dependency closure and permitted-axiom checks for all 22
configurations.

### Continuous integration

[`build.yml`](.github/workflows/build.yml) builds the library and the audit library, runs the
axiom check for the 22 theorems and checks the metadata: the frozen files match their hashes in
`formalization/declarations.json`, every library file is a Lean module, no file outside the
challenges contains `sorry` or declares an axiom, each challenge states its theorem byte for byte
as in its anchor, and the statements quoted above are verbatim.
`comparator.yml` runs two jobs in parallel. The per-theorem job runs the statement match,
axiom check and nanoda replay for all 22 configurations. These runs already take about
four hours on GitHub, so the job skips Lean's own replay to fit the 360-minute limit.
The Palomar root job uses the original `leanchecker` and requires both solution and Lean
kernel acceptance in its uploaded log. [Comparator workflow](.github/workflows/comparator.yml)

A hosted runner for a private repository has about 7 GB of memory, less than the exporter
needs, so both jobs add an 8 GB swapfile. The build workflow adds the same swap space for
concurrent module elaboration. If a build reaches its deadline, CI saves the partial build
to the cache so the next run can resume.

## Repository layout

| Path | Contents |
|---|---|
| `GeometricKineticEK/Frozen/Defs/` | the 68 frozen definitions |
| `GeometricKineticEK/Frozen/Thm/` | the 22 frozen theorems and their providers in `Provider/` |
| `GeometricKineticEK/Foundations/`, `GeometricKineticEK/Helper/` | the proofs |
| `GeometricKineticEKAudit/` | comparator challenges and solutions, and the axiom check |
| `comparators/` | comparator configurations |
| `formalization/declarations.json` | the list of frozen declarations with their hashes and sources |
| `manuscript/` | the manuscript snapshot |
| `docs/` | the errata and deviations record and the default-values notes |

## Palomar

The registered entry [PALOMAR-2026-12-14-000020 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-14-000020&version=1)
covers the two main theorems, `GKEK.ek_cusp` and `GKEK.ek_diffusive`, using
[`comparator.json`](comparator.json). The repository's other 20 sealed theorems
have their own comparator configurations and CI checks. With the pinned Lean
toolchain and Comparator dependencies available, run the root check with:

```sh
./scripts/palomar-comparator.sh
```

The script runs the local Comparator check for the two configured theorems with the bundled
con-ron, nanoda and Lean kernels. In a local unsandboxed run, Lean's kernel accepted the
solution in 812 s at 2.8 GB peak RSS. Con-ron took about 161 s at 4.7 GB peak RSS, and
nanoda took about 164 s at 2.1 GB peak RSS. The solution export peaked at about 10 GB RSS,
and the full run took about 25 minutes.

## License and citation

The Lean code and the figure generator are released under the Apache License 2.0.
[`LICENSE`](LICENSE) · [`manuscript/figures/generate_cusp_tube.py`](manuscript/figures/generate_cusp_tube.py)

The manuscript TeX, figure TeX and figure data are © Benny Avelin and Marçal Font and
are licensed under the Creative Commons Attribution 4.0 International License (CC BY 4.0).
[`manuscript/LICENSE`](manuscript/LICENSE)

If you use this formalization, please cite it together with the paper. [`CITATION.cff`](CITATION.cff)

The dependencies [Mathlib](https://github.com/leanprover-community/mathlib4) and
[Tau Ceti](https://github.com/TauCetiProject/TauCeti) are licensed under the Apache License 2.0.
Lake fetches both dependencies at the pinned commits. This repository includes three modules of
[adapted Tau Ceti proofs](GeometricKineticEK/Helper/Vendor/TauCetiLpKernel.lean) for kernel replay,
with upstream attribution in the file headers.
