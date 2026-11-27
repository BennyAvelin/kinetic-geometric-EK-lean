# Default values of the frozen definitions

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

## The theorems exclude every default value

The hypotheses of the three main theorems, `GKEK.ek_cusp`, `GKEK.ek_diffusive` and
`GKEK.penalized_exists`, exclude every default value listed above. Each theorem assumes the
standing assumptions on `U` (or, for `GKEK.penalized_exists`, local Lipschitz continuity,
nonnegativity and quadratic confinement), positive friction `γ`, positive noise level `ε`,
positive penalty `k` and admissible terminals `A` and `B`, and it uses the derivative operators
only on smooth compactly supported test functions. The two Eyring–Kramers theorems also state as
conclusions that the hitting time is finite and that the capacity is positive and finite for all
sufficiently small `ε > 0`, so that no cast from `ℝ≥0∞` to `ℝ` in the asymptotic formula
produces a default value.

The statements of the main theorems depend only on the frozen definitions. No other definition
of the library enters them.
