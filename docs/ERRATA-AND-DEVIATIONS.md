# Errata and deviations

This page records where the Lean statements and proofs differ from the manuscript *A geometric
Eyring–Kramers formula for kinetic Langevin operators with Lipschitz potentials* by Benny Avelin
and Marçal Font i Elias, and why.

An **erratum** is a defect in the manuscript itself: a misprint, a wrong constant or sign, a
missing hypothesis, a claim that is false as stated, or a printed argument that does not prove the
printed step. A **deviation** is a deliberate difference that is not an error in the manuscript: a
change of scope, a convention, a reformulation, a stronger or more special statement, a proof
detail that the manuscript leaves to the reader, or a different proof route. A step whose printed
argument is short but whose claim is true is recorded as a deviation (a proof supplement), not as
an erratum; an erratum would require a printed assertion that is false.

**Pinned source.** The manuscript formalized is the snapshot in
[`manuscript/manuscript.tex`](../manuscript/manuscript.tex), with the SHA-256 recorded in
[`manuscript/SOURCE.md`](../manuscript/SOURCE.md). Locations are given by the LaTeX labels of that
file and by its line numbers.

**Counting.** Each numbered entry counts once, even when it concerns several places.

**Effect on the main theorems.** No erratum was found. The three frozen theorems,
`GKEK.ek_cusp` (`thm:ek-cusp`), `GKEK.ek_diffusive` (`thm:ek-diffusive`) and the supporting
existence result `GKEK.penalized_exists` (the special case of `ca:lem:pde-kinetic-evolution` that
the first two need), are proved in Lean
and depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

| Source | Errata | Deviations in the statements | Equivalent reformulations | Proof supplements and route |
|---|---|---|---|---|
| Manuscript | 0 | 6 | 12 | 8 |

## Manuscript

### Errata

None.

### Deviations in the statements

These entries change a hypothesis or a conclusion. Entries 1, 2, 3 and 5 make the Lean theorems
stronger than the printed ones; entry 4 makes them at least as strong; entry 6 freezes a special
case of the printed lemma, which is stronger in other respects, while the general lemma is proved in
the library as internal results.

| # | Location | Kind | Lean statement |
|---|---|---|---|
| 1 | `eq:ek-chart`, lines 308–313 | weaker hypothesis | `GKEK.DiffusiveSaddle`, field `chart` |
| 2 | `sh:ass:geometry`, lines 262–269 | weaker hypothesis | `GKEK.CuspSaddle`, field `data` |
| 3 | `ca:lem:pde-kinetic-evolution`, lines 3179–3190 | larger solution class | `GKEK.IsPenalizedSolution` |
| 4 | `thm:ek-cusp`, `thm:ek-diffusive`, lines 392–406 | explicit quantifier order | `GKEK.ek_cusp`, `GKEK.ek_diffusive` |
| 5 | `eq:ek-cusp-time`, `eq:ek-diffusive-time` | additional conclusions | `GKEK.ek_cusp`, `GKEK.ek_diffusive` |
| 6 | `ca:lem:pde-kinetic-evolution`, lines 3179–3190 | specialized and global in time | `GKEK.penalized_exists` |

1. **Lines 308–313, the diffusive chart `eq:ek-chart`.** The manuscript takes an *oriented*
   orthonormal frame `E` of the orthogonal complement of `n`, with `det(n, E) = 1`, so that
   `det P = 1`. In [`DiffusiveSaddle`](../GeometricKineticEK/Frozen/Defs/DiffusiveSaddle.lean),
   `E` is any linear isometry from `ℝ^{2d-1}` into `ℝ^{2d}` with `⟪n, E y⟫ = 0` for all `y`; the
   orientation condition is dropped. The chart enters the theorem only through `|det P|`, the
   surface measure of the metric `g_P` and the length `|P⁻¹ σ'|`, and none of these depends on the
   orientation. Effect: a weaker hypothesis of `GKEK.ek_diffusive`, so a stronger theorem. The
   proof reduces the unoriented case to the oriented one by a reflection; see `orientationTransport`
   in [`EncOrientationTransport.lean`](../GeometricKineticEK/Helper/Assembly/EncOrientationTransport.lean).
   This entry records the "approval notes" that the docstring of the frozen `GKEK.ek_diffusive`
   refers to.

2. **Lines 262–269, the cusp modulus in `sh:ass:geometry`.** The manuscript asks for a
   "nondecreasing modulus of continuity" `ω : [0, ∞) → [0, ∞)` with `ω(0) = 0` and
   `ω(t)/t → 0` as `t ↓ 0`. In [`CuspSaddle`](../GeometricKineticEK/Frozen/Defs/CuspSaddle.lean),
   `ω` is nondecreasing and nonnegative on `[0, ∞)`, with `ω(0) = 0` and `ω(t)/t → 0`; continuity is
   not required. A continuous nondecreasing majorant with the same properties always exists, and
   the proof constructs one (and shrinks the threshold `r_*` accordingly); see
   `cuspModulusTransport` in
   [`EncCuspModulusTransport.lean`](../GeometricKineticEK/Helper/Assembly/EncCuspModulusTransport.lean).
   The capacity and the hitting time do not depend on this choice. Effect: a weaker hypothesis of
   `GKEK.ek_cusp`, so a stronger theorem. In the diffusive case, `ass:ek-profiles` (lines 316–324)
   does not ask for continuity either, and `DiffusiveSaddle` follows it.

3. **Lines 3179–3190, the solution class of `ca:lem:pde-kinetic-evolution`.** The manuscript's
   solution of `eq:ek-killed-evolution` is the unique bounded weak solution with
   `u ∈ C([0,T]; L²(μ_ε))` and `∇_p u ∈ L²(dt dμ_ε)`; it is locally Hölder continuous for positive
   time, and its point values are used in `eq:ek-t-selection`. The structure
   [`IsPenalizedSolution`](../GeometricKineticEK/Frozen/Defs/IsPenalizedSolution.lean) has seven
   fields: joint measurability; boundedness for `t ≥ 0`; continuity of `t ↦ w(t)` in `L²(μ_ε)` on
   `[0, ∞)`; the initial value `w(0) = 1_{Bᶜ}` `μ_ε`-almost everywhere; a weak momentum gradient in
   `L²(dt dμ_ε)` on every strip `[0, T]`; the weak equation `ca:eq:kinetic-cauchy-weak` with
   source `0`, absorption `k 1_B` and datum `1_{Bᶜ}`; and continuity of `w` on
   `(0, ∞) × ℝ^{2d}`. Only continuity is required, not Hölder continuity. The Lean class also
   requires a genuine function, not a class modulo null sets: a jointly measurable representative
   that is bounded at every point with `t ≥ 0`. Effect: the class is at least as large as the
   manuscript's in the following precise sense. The manuscript's solutions on the strips `[0, T]`
   agree on overlaps by uniqueness and so define one solution for all `t ≥ 0`; its continuous
   representative on `(0, ∞) × ℝ^{2d}`, extended to all `t ≥ 0` (for instance by `1_{Bᶜ}` at
   `t = 0`), is jointly measurable and bounded everywhere, and belongs to the Lean class. The
   Eyring–Kramers theorems, which quantify over every family in the class, are therefore at least
   as strong. `GKEK.penalized_exists` shows that the class is
   nonempty.

4. **Lines 106, 135, 392–393 and 400–401, the order of quantifiers.** In the manuscript, `γ` and
   the level `λ` are fixed in the setting (lines 106 and 135), constants may depend on `γ` and the
   geometric choices (line 160), and the theorems assert a neighbourhood `V₀` of `x_a` "depending
   only on `U` and `B`". The Lean theorems take this literally: for all `U`, `q_a`, `q_b`, `B`
   there is `V₀ ∈ 𝓝 (x_a)` such that for every admissible level `λ` with `B` terminal at `λ`, every
   `γ > 0`, all saddle data, and every terminal `A ⊆ V₀` at `λ`, the conclusion holds. Effect: at
   least as strong as any reading in which `V₀` may depend on `λ`, `γ` or the chart. This matches
   the construction of `V₀` in the manuscript (line 2427), which uses only `U`, `x_a` and `B`. The
   docstrings of the two theorems state this.

5. **`eq:ek-cusp-time` (lines 394–397) and `eq:ek-diffusive-time` (lines 402–405), additional
   conclusions.** The manuscript states the asymptotic formula; finiteness of `T_ε(x_a)` and
   `0 < 𝒢_ε(A,B) < ∞` are implicit. Both Lean theorems also conclude that, for all sufficiently
   small `ε > 0`, `T_ε(x_a) < ∞` and `0 < 𝒢^C_ε(A,B) < ∞` (cusp case) or `0 < 𝒢^D_ε(A,B) < ∞`
   (diffusive case). Effect: stronger theorems. These conclusions also guarantee that the casts
   from `[0, ∞]` to `ℝ` in the asymptotic formula never take the default value `0` of `∞`; see
   [DEFAULT-VALUES.md](DEFAULT-VALUES.md).

6. **Lines 3179–3190, `GKEK.penalized_exists`.** The lemma assumes `eq:confinement` and
   `U ∈ W^{1,∞}_loc` and, for each `T > 0`, bounded data `f`, bounded source `g` and bounded
   absorption `κ ≥ 0`, gives existence, uniqueness, comparison, Hölder continuity, the energy
   identity and further estimates.

   (a) *The frozen statement.* The Lean theorem assumes `d ≥ 1`, `γ > 0`, `U` locally Lipschitz,
   `U ≥ 0`, `U(q) ≥ c|q|² − C` and `B` Borel, and gives a single family `w(ε, k, t, x)` such that
   `IsPenalizedSolution U γ ε B k (w ε k)` holds for every `ε > 0` and `k > 0`, on `[0, ∞)`. It
   records only the special case that the Eyring–Kramers theorems need: existence, for
   `κ = k 1_B`, `f = 1_{Bᶜ}` and `g = 0`. Every terminal ellipsoid used by those theorems is
   closed, hence Borel. In other respects the frozen statement is stronger: one family serves for
   all times `t ≥ 0`, rather than one solution on each `[0, T]`; `B` is any Borel set, not only a
   terminal ellipsoid; and the assumption that `U` has exactly two local minima is not used. The
   solution class is that of entry 3. The role of this theorem is to show that the hypothesis on
   `w` in the two Eyring–Kramers theorems can be met, so that they are not vacuous.

   (b) *The library.* The general lemma is proved inside the library, as internal results in the
   namespace `GKEK.Internal.Cauchy`, under the hypotheses `d ≥ 1`, `γ > 0`, `ε > 0`, `U` locally
   Lipschitz, `U ≥ 0` and `U(q) ≥ c|q|² − C`. The theorem `pdeKineticEvolution` states, for every
   `T > 0`, all bounded `f`, `g` and `κ ≥ 0`, and both the forward equation and its Gibbs adjoint:
   existence of a weak solution `u` on `[0, T]`; its uniqueness, `μ_ε`-almost everywhere at each
   time; the bound `|u(t)| ≤ ‖f‖_∞ + t ‖g‖_∞`; a weak momentum gradient in `L²(dt dμ_ε)` and the
   energy identity; continuity of `t ↦ u(t)` in `L²(μ_ε)`; a representative that is continuous on
   `(0, T] × ℝ^{2d}` and Hölder continuous on `[a, b] × K` for every `0 < a < b ≤ T` and compact
   `K`; comparison of a subsolution and a supersolution with the same absorption `κ` and with
   data `f₁ ≤ f₂` and sources `g₁ ≤ g₂`; the `L²(μ_ε)` contraction of `(u₁ − u₂)⁺` for two
   solutions with the same source and absorption; the energy identity for bounded stationary
   solutions; and independence of the choice of representative of `∇U`. Its steps are separate
   theorems, among them `pdeKineticEvolutionComparison`, `pdeKineticEvolutionUniqueness`,
   `pdeKineticEvolutionPositiveTimeHolder`, `pdeKineticEvolutionStationaryEnergy` and
   `pdeKineticEvolutionAdjointAndRepresentatives` (the adjoint problem, by momentum reflection).
   These results are not part of the frozen interface: they are not listed in
   [`declarations.json`](../formalization/declarations.json), have no comparator challenge and are
   not in the axiom check.

### Equivalent reformulations

These entries encode a notion of the manuscript in a form suited to Lean. Each is equivalent to the
manuscript's notion in every situation where the theorems use it.

1. **Lines 147–158, `T_ε` by characterization.** The manuscript speaks of *the* solution
   `w_{k,ε}`. The Eyring–Kramers theorems take an arbitrary family `w` with
   `IsPenalizedSolution U γ ε B k (w ε k)` for all `ε, k > 0` and assert the conclusion for that
   family. By uniqueness in the class, and by continuity for positive time together with the full
   support of `μ_ε`, the values of `w` for `t > 0` do not depend on the family chosen.
   `GKEK.penalized_exists` shows that a family exists.

2. **Lines 153–157, the iterated limits of `eq:ek-t-selection`.**
   [`Raw.hitTime w x`](../GeometricKineticEK/Frozen/Defs/hitTime.lean) is the supremum over `t ≥ 0`
   of the infimum over `k > 0` of `∫_0^t w_k(s, x) ds`, with values in `[0, ∞]`. It equals the
   iterated limit because `0 ≤ w_k ≤ 1` and `w_k` decreases in `k`; the proof establishes these
   facts, see `tSelectionOrderedLimits` in
   [`EqEkTSelectionOrderedLimits.lean`](../GeometricKineticEK/Helper/Assembly/EqEkTSelectionOrderedLimits.lean).
   The hitting time is evaluated only at `x_a`, which is not in `B`.

3. **Lines 394–397 and 402–405, the asymptotic formula.** `T_ε(x_a) = [1 + o(1)] M_ε(r)/𝒢_ε` is
   written as `IsEquivalent` (`~[𝓝[>] 0]`) along `ε → 0⁺`, inside "for all sufficiently small
   `r > 0`". The order is: `A`, then every sufficiently small fixed `r > 0`, then `ε ↓ 0`. Since
   `M_ε(r) > 0` and the capacity is eventually positive and finite, `u ~ v` is the same as
   `u/v → 1`.

4. **Line 3159, the test functions.** [`IsTest`](../GeometricKineticEK/Frozen/Defs/IsTest.lean)
   is the class of `C^∞` functions with compact support on `ℝ × ℝ^{2d}`. The weak equation
   integrates over `t > 0` and includes the term `∫ 1_{Bᶜ} ψ(0) dμ_ε`. Restricting such functions
   to `[0, T)` gives the same identities as the manuscript's tests on `[0, T) × ℝ^{2d}`, for every
   `T`. The weak momentum gradient is tested with functions supported in `t > 0`.

5. **Lines 106–111, the potential.** `U ∈ W^{1,∞}_loc` is represented by its locally Lipschitz
   representative, and `∇U` in [`adjOp`](../GeometricKineticEK/Frozen/Defs/adjOp.lean) is the
   pointwise gradient, which is the weak gradient almost everywhere by Rademacher's theorem. In the
   confinement bound of [`Standing`](../GeometricKineticEK/Frozen/Defs/Standing.lean) the constant
   `C` is real rather than `C ≥ 0`, which is equivalent (replace `C` by `max(C, 0)`). `IsLocalMin`
   counts non-strict local minima, as line 111 does.

6. **The dimension.** `hd0 : 0 < d` is `d ≥ 1`. The hypotheses `Module.finrank ℝ (Pos d) =
   (d - 1) + 1` and `Module.finrank ℝ (Phase d) = (2 * d - 1) + 1` are needed only for the types to
   be well formed, and they follow from `hd0`.

7. **Lines 271, 274, 377–381 and 1808, surface measures.** The surface measure `σ` is Mathlib's
   `euclideanHausdorffMeasure` `μHE[k]`, the Hausdorff measure normalized to agree with Lebesgue
   measure on `ℝ^k`; on `C¹` hypersurfaces it is the Euclidean surface measure. For `k = 0` it is
   counting measure, which is the convention of line 271 for `d = 1`. The `g_P` surface measure in
   `V_{ε,P}` is taken as `μHE[2d-1]` on `P⁻¹ Σ` (see
   [`cutP`](../GeometricKineticEK/Frozen/Defs/cutP.lean)), since `Dφᵀ g_P Dφ = Dψᵀ Dψ` for
   `φ = P ∘ ψ`.

8. **Lines 1297–1305 and 1799–1809, `C¹` hypersurfaces and domains.** These are encoded by local
   graphs in orthonormal coordinates
   ([`IsC1Hypersurface`](../GeometricKineticEK/Frozen/Defs/IsC1Hypersurface.lean),
   [`IsC1Domain`](../GeometricKineticEK/Frozen/Defs/IsC1Domain.lean)). A hypersurface is closed and
   locally the graph of a `C¹` function; a domain is open and locally the subgraph, with its
   frontier the graph.

9. **Lines 260–271, the cusp coordinates.** The joint rigid motion of line 260 is an affine
   isometry `Ψ : ℝ^d → ℝ × ℝ^{d-1}`, a binder of `CuspSaddle`. The remainder `R` is defined as
   `U ∘ Ψ⁻¹ − (H_* − g + G)`, and the force bounds of `sh:ass:force` are read almost everywhere
   through Mathlib's partial derivatives, which exist almost everywhere because `R̃` is locally
   Lipschitz. The threshold `r_*` of line 271 is existentially quantified inside `CuspSaddle`; the
   conclusion does not involve it.

10. **Lines 308–347, the diffusive chart and side sets.** The chart matrix `P` is a binder,
    constrained by `P(s, y) = s a⁻¹ M_γ n + E y` with `a = γ |n_p|²`. The bridge data `(I, Y)`,
    `H_*` and `r_*` are binders, shared with the conditions on `A` and `B` of line 145 (both are
    disjoint from the closure of the bridge, and `ℋ ≤ H_* − r_*` on both), which the Lean theorem
    states as hypotheses. In `eq:ek-side-sets`, the condition `φ₀(s(x)) = 1`, which means
    `s(x) ≤ s_c^-`, is written as `s(x) ≤ s` for all `s ∈ I_c`, and `φ₀(s(x)) = 0` as `s ≤ s(x)`
    for all `s ∈ I_c`. This removes the auxiliary cutoff `φ₀` from the statement.

11. **Lines 357–365, the defect scale.** The manuscript's `δ_ε ↓ 0` is a function on all of
    `(0, ∞)`, positive and monotone there. Any admissible scale defined for small `ε` extends to
    one.

12. **Lines 130–145, other encodings of the setting.** The disjointness of `A` and `B` (line 137)
    is not assumed: it follows from `A ⊆ K_a(λ)`, `B ⊆ K_b(λ)` and the fact that these components
    are distinct for `λ < ℋ(x_a; x_b)`. The communication height `ℋ(x_a; x_b)` and the distance
    `d_{ε,P}` are formulas in the namespace `GKEK.Raw`
    ([`commHeight`](../GeometricKineticEK/Frozen/Defs/commHeight.lean),
    [`distP`](../GeometricKineticEK/Frozen/Defs/distP.lean)): a real infimum of real suprema over
    continuous paths, and an infimum over absolutely continuous paths on `[0, 1]` with the almost
    everywhere derivative. They agree with the manuscript for continuous `U` and invertible `P`,
    which is the only use.

### Proof supplements and proof route

The manuscript's proofs were followed, with the following differences. Entries 1–6 supply details
of steps that the manuscript states briefly; entries 7 and 8 replace or prove inputs the manuscript
takes from elsewhere.

1. **Line 260, the reduction to the unstable direction `q₁`.** The manuscript notes that the
   problem is invariant under a joint rigid motion and assumes it has been applied. The proof
   transports the generator, the Hamiltonian, the Gibbs measure, the terminals, the cuts, the
   capacity, the weak formulation of the penalized equation and the hitting time; see
   [`ShRigidCoordinateTransport.lean`](../GeometricKineticEK/Helper/Cusp/ShRigidCoordinateTransport.lean).

2. **Line 339, the longitudinal cutoff `φ₀`.** The cutoff with the stated endpoint values, strict
   monotonicity, value `1/2` and negative derivative at `0` is constructed; see
   `longitudinalCutoff_exists` in
   [`EqEkNeckLongitudinalCutoff.lean`](../GeometricKineticEK/Helper/Assembly/EqEkNeckLongitudinalCutoff.lean).

3. **Line 1666, the reflected equation.** The weak equation satisfied by the reflected complement
   `1 − h_ε(−q₁, q', −p₁, p')` is derived by a change of test functions; see
   `cuspReflectedWeakEquation` in
   [`ShPropBranchesReflectedWeakEquation.lean`](../GeometricKineticEK/Helper/Cusp/ShPropBranchesReflectedWeakEquation.lean).

4. **Lines 1747–1752, the lower bound over all cuts.** The bound `c_ε ≤ 𝒢^C_ε(A, B)` is proved over
   the whole class of configuration cuts, where a cut has finite weighted area only for `ε` below
   a threshold that depends on the cut; see `cuspAllCutsInfimumBound` in
   [`ShThmCapacityAllCutsInfimum.lean`](../GeometricKineticEK/Helper/Cusp/ShThmCapacityAllCutsInfimum.lean).

5. **Lines 1841–1842 and 1883–1887, the smaller bridge.** The clearance conditions of the access
   geometry (`A ∪ B` disjoint from the closed bridge and `ℋ ≤ H_* − r_*` on `A ∪ B`) are
   transferred from the bridge to the smaller bridge chosen in Step 2 of the proof of
   `cg:lem:component-access`; see `smallBridgeClearance` in
   [`CgLemComponentAccessSmallBridgeClearance.lean`](../GeometricKineticEK/Helper/Diffusive/CgLemComponentAccessSmallBridgeClearance.lean).

6. **Line 2103, the comparison premise.** The hypotheses of `cg:lem:fixed-comparison`, applied
   with `f = g + G`, are derived from the split and the scale restrictions in force there; see
   `productComparisonPremise` in
   [`ThmEkGeometricCapacityProductComparisonPremise.lean`](../GeometricKineticEK/Helper/Diffusive/ThmEkGeometricCapacityProductComparisonPremise.lean).

7. **Lines 3148 and 3191–3214, existence for the Cauchy problem.** The manuscript constructs the
   solution of `ca:eq:kinetic-cauchy` from Zhu's bounded-domain weak theory on boxes and passes to
   the whole space. The Lean proof instead constructs it directly on the whole space, by a
   Lions-type variational argument in a weighted space, together with a maximum principle and a
   common representative; see `lionsReplacement` in
   [`LcPropReplacement.lean`](../GeometricKineticEK/Helper/Cauchy/LcPropReplacement.lean). The
   statements proved are those of the lemma that the main theorems use.

8. **External results.** The manuscript cites results from the literature, for example the
   regularity theory for kinetic Fokker–Planck equations of Golse, Imbert, Mouhot and Vasseur
   (line 1173 and lines 3064–3076). The formalization assumes none of them: every such input is
   proved in Lean from Mathlib and Tau Ceti, the kinetic regularity estimates in
   [`GeometricKineticEK/Helper/Regularity/`](../GeometricKineticEK/Helper/Regularity/).

## Outside the scope of the formalization

- The general form of `ca:lem:pde-kinetic-evolution` (uniqueness, comparison, Hölder continuity,
  the energy identity and the further estimates) is not a frozen theorem. It is proved in the
  library as `GKEK.Internal.Cauchy.pdeKineticEvolution` (deviation 6(b)), but its Lean form is not
  frozen.
- The separable variant `thm:ek-separable` and the examples of the manuscript (for instance
  `prop:ek-quadratic`, `cor:ek-power-saddle` and `prop:ek-global-corner-example`) are not
  formalized. Intermediate results, such as `cor:ek-uniform`, appear in the library only as far as
  the proofs of the main theorems need them, and their Lean forms are not frozen.

## Pinned sources

The manuscript snapshot in [`manuscript/`](../manuscript/) is the only source the Lean
statements are checked against. Later versions of the manuscript exist; this page and the frozen
statements refer only to the shipped snapshot.
