# Default values of the frozen definitions

> **Manuscript locations.** Any line references in this document refer to the 2026-11-17
> pinned manuscript snapshot (commit `93bf053`). The latest snapshot and label-to-line
> mapping are recorded in [`manuscript/SOURCE.md`](../manuscript/SOURCE.md).

## Why Lean definitions have default values

Functions in Lean are total: every function is defined on every input of its type. Mathlib
therefore assigns a conventional value, often called a *junk value*, wherever the usual
mathematical operation is undefined. For example:

- `x / 0 = 0` for real numbers, and `0 / 0 = 0` and `∞ / ∞ = 0` in `ℝ≥0∞`;
- the Bochner integral `∫ f` of a non-integrable function is `0`;
- `(∞ : ℝ≥0∞).toReal = 0`;
- `deriv f x`, `fderiv ℝ f x` and `gradient f x` are `0` where `f` is not differentiable;
- `sInf ∅ = 0` and `sSup ∅ = 0` in `ℝ`, and the supremum of a set that is not bounded above is
  `0` as well.

The frozen definitions in `GeometricKineticEK/Frozen/Defs/` transcribe the formulas of the
manuscript literally. Where the manuscript only uses a formula under some condition (a positive
noise level, a differentiable function, an integrable weight), the Lean definition still produces
a value outside that range, and that value is usually one of the defaults above. The definitions
were kept unchanged, and this page records where such values occur.

## The default values

| Frozen definition | Value outside the manuscript's range | Excluded in the theorems by |
|---|---|---|
| `gibbs U ε` | `gibbs U 0` is Lebesgue measure (division by zero in the density); a non-measurable `U` gives a density defined by a lower integral | `0 < ε`; `Standing U` makes `U` continuous, hence measurable |
| `dT`, `gradQ`, `gradP`, `lapP`, `adjOp` | the derivative of a function that is not differentiable is `0`; `gradient U` is taken pointwise | these operators are applied only to smooth compactly supported test functions (`IsTest`); `U` is locally Lipschitz, so `gradient U` is its weak gradient almost everywhere (Rademacher's theorem) |
| `IsPenalizedSolution` | with `ε = 0` the integrals in the continuity condition can take default values; the definition accepts inadmissible parameters | `0 < ε`, `0 < γ` and `0 < k`; `B` is a closed tilted ellipsoid (`IsTerminal`) or, in `GKEK.penalized_exists`, a Borel set; `U` satisfies the standing assumptions |
| `well` | a centre above the level gives the empty set | the centre lies in the sublevel set; `IsTerminal` provides this |
| `tiltedEllipsoid` | a negative radius acts as its absolute value; a zero tilt is admitted | `IsTerminal` requires a positive radius and a positive tilt |
| `Raw.commHeight`, `IsLevel` | for a discontinuous `U`, a supremum over a path may be unbounded, and its real value is then `0` | `Standing U`: `U` is continuous, so every path has a real maximum |
| `wellMass` | a non-integrable weight gives the integral `0` | `U` continuous, `0 < ε` and `0 < r`: a continuous weight on a bounded ball is integrable |
| `configCuts`, `capCusp`, `cutP` | for a non-measurable `U` the area condition uses a lower integral; at `ε = 0` the prefactor is `0` | `Standing U` and `0 < ε` |
| `CuspSaddle` | the reciprocal integral of the force condition is `∞` where the profile vanishes on a set of positive measure; Mathlib's partial derivatives are `0` where the function is not differentiable | `U` is locally Lipschitz, and the derivatives are used almost everywhere, where they exist |
| `DiffusiveSaddle` | the integral of the defect is `0` when it is not integrable; the chart admits a negative friction | `U` is locally Lipschitz, so the defect is integrable on bounded windows; `0 < γ` |
| `capDiff` | division in `ℝ≥0∞` gives `0 / 0 = 0` and `∞ / ∞ = 0`; invalid prefactors are truncated | the terminals `A` and `B` are nonempty and disjoint, `0 < ε` and `0 < γ`; in addition the theorem concludes that the capacity is positive and finite |
| `Raw.hitTime` | the interval integral `∫ s in 0..t, w k s x` is a Bochner integral, which is `0` when `s ↦ w k s x` is not integrable on `[0, t]` | `IsPenalizedSolution`: the field `meas` makes `w` jointly measurable, so each section `s ↦ w k s x` is measurable, and the field `bdd` bounds it for `t ≥ 0`; a bounded measurable function is integrable on `[0, t]` |
| `Raw.distP` | `deriv σ t` is `0` where the path `σ` is not differentiable | the infimum runs over paths that are absolutely continuous on `[0, 1]`; such a path is differentiable almost everywhere, so the default occurs only on a null set, which does not change the lower Lebesgue integral |
| hitting time and capacities cast to `ℝ` | `(∞ : ℝ≥0∞).toReal = 0` | the theorems conclude that the hitting time is finite and that the capacity is positive and finite for all small `ε > 0`, so the asymptotic formula compares genuine real numbers |

## Guards in the base theorems

The cusp and diffusive time theorems use the standing assumptions on `U` and the admissibility
of the terminals `A` and `B`. For `GKEK.penalized_exists`, the guards are local Lipschitz
continuity, nonnegativity and quadratic confinement of `U`, and Borel measurability of `B`.
In the penalized problem, the friction `γ`, noise level `ε` and penalty `k` are positive, and
the derivative operators act on smooth compactly supported test functions. Both time theorems
give finite hitting time and positive finite capacity for all sufficiently small `ε > 0`, so the
casts from `ℝ≥0∞` to `ℝ` in the asymptotic formula use finite values.

The statements of the main theorems depend only on the frozen definitions. No other definition
of the library enters them.

## Guards in the closed-form corollaries and examples

| Frozen definitions | Default values and guards |
|---|---|
| `quadNumer`, `powerKappa`, `powerNumer` | The formulas are total even when a determinant, well coefficient, exponent or temperature is zero. `QuadMin` requires a positive definite Hessian, `PowerMin` requires positive coefficients and exponents at least one, and both asymptotics use positive temperatures. |
| `qsRate`, `qsTilt`, `qsNormal`, `qsDiff`, `psNormal` | The formulas permit arbitrary real parameters. The quadratic saddle hypotheses give positive friction and a strictly negative unstable eigenvalue, hence a positive rate and diffusivity. The power saddle uses positive friction and $1+\gamma^2>0$. |
| `DiffDefect` in `GKEK.defect_of_powers` | The criterion uses Lean's totalized derivative in the almost-everywhere bound and the defect integrand. The derivative is zero at points of nondifferentiability and the Bochner integral is zero for a non-integrable integrand. |
| `psZtr` | The transverse mass uses a Bochner integral. The power-saddle formulas use bounded profile sublevels and finite continuous profiles there. The value-bound counterexample expressly assumes a positive finite transverse Gibbs integral. |
| `hessMat`, `oscRemainder` | The Hessian uses the total second derivative and the oscillatory formula uses an inverse power. The Morse hypotheses impose $C^2$ regularity, and the oscillatory remainder is defined to be zero at the origin. |

For instance, a remainder $R(s,y)=s^4\mathbf{1}_{\mathbb Q}(s)$ can satisfy a local
split bound with quadratic profiles. Lean's derivative is zero at every nonzero $s$,
where the classical derivative fails to exist. For a locally Lipschitz remainder on the
relevant windows, the Lean derivative equals the classical longitudinal derivative almost
everywhere. When its weighted absolute value on the active strip and the transverse Gibbs
weight on the transverse window are integrable, the power criterion verifies the
manuscript's derivative condition.

The manuscript applications supply regularity independently. The quadratic-saddle statement
gives a $C^3$ remainder on the chart window. The power and quartic statements impose the exact
local potential on an open set containing the projected window, so their remainder there
is a difference of longitudinal power terms with classical derivatives. The global formulas
use `Standing`, which includes local Lipschitz continuity of the potential. In the Morse
case this is part of `MorseDoubleWell`, and the corner example proves `Standing` for its
explicit potential.

The six starting-well corollaries retain the base theorems' eventual finiteness conclusions
for the hitting time and geometric capacity. The uniform time conclusions in the saddle
examples also assert finiteness at each starting point in the neighborhood for sufficiently small
positive temperatures.
