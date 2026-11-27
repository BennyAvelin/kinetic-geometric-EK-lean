/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs

import GeometricKineticEK.Helper.Cauchy.LcEqIbp.SmoothWeightedAdjoint

/-! # The weak limits of the boundary measures are supported on the boundaries

The boundary support step in the proof of Lemma (ca:lem:kinetic-weak-capacity).

Let `φ` be a smooth compactly supported test with `tsupport φ ⊆ int A`. The potential `h` equals `1`
Gibbs-a.e. there, so the forward pairing of `h` with `φ` is the Gibbs integral of the formal adjoint
of `φ`, which vanishes by the weighted integration by parts against the constant `1` (the weighted
integration-by-parts step in the proof of equation (ca:eq:pde-k1-core-energy), in the phase-space
form `GKEK.Internal.Cauchy.lionsSmoothWeightedAdjoint`). The disjoint measure `μB` does not charge
`int A`, so `∫ φ dμA = 0`; smooth bumps equal to one on compact subsets of `int A` then give
`μA (int A) = 0`. The other three measures are treated in the same way. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Laplacian Manifold

namespace GKEK.Internal.Capacity

section Locality

variable {d : ℕ}

private theorem kwcbs_phaseSlice_continuousP (x : GKEK.Phase d) :
    Continuous (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) := by
  have h : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (x.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  exact h.continuous

private theorem kwcbs_phaseSlice_continuousQ (x : GKEK.Phase d) :
    Continuous (fun q : GKEK.Pos d => GKEK.Phase.mk q x.p) := by
  have h : ContDiff ℝ ∞ (fun q : GKEK.Pos d => GKEK.Phase.mk q x.p) := by
    change ContDiff ℝ ∞ (fun q => WithLp.toLp 2 (q, x.p))
    exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
  exact h.continuous

/-- The generator and the formal Gibbs adjoint of a phase function only depend on its germ. -/
private theorem kwcbs_ops_congr (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (f g : GKEK.Phase d → ℝ)
    (x : GKEK.Phase d) (hfg : f =ᶠ[𝓝 x] g) :
    GKEK.generator U γ ε (fun z => f z.2) (0, x) = GKEK.generator U γ ε (fun z => g z.2) (0, x) ∧
      GKEK.adjOp U γ ε (fun z => f z.2) (0, x) = GKEK.adjOp U γ ε (fun z => g z.2) (0, x) := by
  have hP := hfg.comp_tendsto (kwcbs_phaseSlice_continuousP x).continuousAt.tendsto
  have hQ := hfg.comp_tendsto (kwcbs_phaseSlice_continuousQ x).continuousAt.tendsto
  have hgP : GKEK.gradP (fun z => f z.2) (0, x) = GKEK.gradP (fun z => g z.2) (0, x) :=
    hP.gradient_eq
  have hgQ : GKEK.gradQ (fun z => f z.2) (0, x) = GKEK.gradQ (fun z => g z.2) (0, x) :=
    hQ.gradient_eq
  have hlap : GKEK.lapP (fun z => f z.2) (0, x) = GKEK.lapP (fun z => g z.2) (0, x) :=
    (InnerProductSpace.laplacian_congr_nhds hP).eq_of_nhds
  exact ⟨by simp only [GKEK.generator, hgP, hgQ, hlap], by simp only [GKEK.adjOp, hgP, hgQ, hlap]⟩

/-- The generator and its Gibbs adjoint annihilate constants. -/
private theorem kwcbs_ops_const (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (c : ℝ) (x : GKEK.Phase d) :
    GKEK.generator U γ ε (fun _ : ℝ × GKEK.Phase d => c) (0, x) = 0 ∧
      GKEK.adjOp U γ ε (fun _ : ℝ × GKEK.Phase d => c) (0, x) = 0 := by
  simp [GKEK.generator, GKEK.adjOp, GKEK.gradQ, GKEK.gradP, GKEK.lapP]

/-- The generator and the formal Gibbs adjoint of a test vanish off its support. -/
private theorem kwcbs_ops_zero_off (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (φ : GKEK.Phase d → ℝ)
    (x : GKEK.Phase d) (hx : x ∉ tsupport φ) :
    GKEK.generator U γ ε (fun z => φ z.2) (0, x) = 0 ∧
      GKEK.adjOp U γ ε (fun z => φ z.2) (0, x) = 0 := by
  have hφ : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hx
  have h := kwcbs_ops_congr U γ ε φ (fun _ => (0 : ℝ)) x hφ
  have h0 := kwcbs_ops_const U γ ε 0 x
  exact ⟨h.1.trans h0.1, h.2.trans h0.2⟩

/-- The generator and the formal Gibbs adjoint of a test equal those of the constant `1` at
points near which the test is one. -/
private theorem kwcbs_ops_zero_near (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (a : GKEK.Phase d → ℝ)
    (x : GKEK.Phase d) (hx : a =ᶠ[𝓝 x] fun _ => (1 : ℝ)) :
    GKEK.generator U γ ε (fun z => a z.2) (0, x) = 0 ∧
      GKEK.adjOp U γ ε (fun z => a z.2) (0, x) = 0 := by
  have h := kwcbs_ops_congr U γ ε a (fun _ => (1 : ℝ)) x hx
  have h0 := kwcbs_ops_const U γ ε 1 x
  exact ⟨h.1.trans h0.1, h.2.trans h0.2⟩

end Locality

section Cutoff

variable {d : ℕ}

/-- A smooth compactly supported function equal to one near every point of a compact set. -/
private theorem kwcbs_cutoff (K : Set (GKEK.Phase d)) (hK : IsCompact K) :
    ∃ a : GKEK.Phase d → ℝ, GKEK.IsPhaseTest a ∧
      ∀ x ∈ K, a =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : GKEK.Phase d)
  let b : ContDiffBump (0 : GKEK.Phase d) :=
    ⟨max R 1, max R 1 + 1, lt_of_lt_of_le one_pos (le_max_right _ _), by linarith⟩
  refine ⟨b, ⟨b.contDiff, b.hasCompactSupport⟩, fun x hx => ?_⟩
  have hball : Metric.ball (0 : GKEK.Phase d) (max R 1) ∈ 𝓝 x :=
    Metric.isOpen_ball.mem_nhds
      (Metric.ball_subset_ball (le_max_left _ _) (hR hx))
  filter_upwards [hball] with y hy
  exact b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)

end Cutoff

section Integrals

variable {d : ℕ}

/-- Weighted integration by parts against the constant `1`: the Gibbs integral of the formal Gibbs
adjoint and of the generator of a test vanish (the weighted integration-by-parts step in the proof
of equation (ca:eq:pde-k1-core-energy), via `lionsSmoothWeightedAdjoint`). -/
private theorem kwcbs_integral_ops_zero (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ)
    (hε : 0 < ε) (hLip : LocallyLipschitz U) (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    ∫ x, GKEK.adjOp U γ ε (fun z => φ z.2) (0, x) ∂GKEK.gibbs U ε = 0 ∧
      ∫ x, GKEK.generator U γ ε (fun z => φ z.2) (0, x) ∂GKEK.gibbs U ε = 0 := by
  obtain ⟨a, ha, hanear⟩ := kwcbs_cutoff (tsupport φ) hφ.2
  have hphi0 : ∀ x, x ∉ tsupport φ → φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hacomm := GKEK.Internal.Cauchy.lionsSmoothWeightedAdjoint U γ ε hγ hε hLip a φ ha hφ
  have hcomm := GKEK.Internal.Cauchy.lionsSmoothWeightedAdjoint U γ ε hγ hε hLip φ a hφ ha
  constructor
  · -- `∫ φ · ℒ a = ∫ a · ℒ* φ`
    have hL : (fun x => φ x * GKEK.generator U γ ε (fun z => a z.2) (0, x)) = fun _ => 0 := by
      funext x
      by_cases hx : x ∈ tsupport φ
      · rw [(kwcbs_ops_zero_near U γ ε a x (hanear x hx)).1, mul_zero]
      · rw [hphi0 x hx, zero_mul]
    have hR : (fun x => a x * GKEK.adjOp U γ ε (fun z => φ z.2) (0, x)) =
        fun x => GKEK.adjOp U γ ε (fun z => φ z.2) (0, x) := by
      funext x
      by_cases hx : x ∈ tsupport φ
      · rw [(hanear x hx).self_of_nhds, one_mul]
      · rw [(kwcbs_ops_zero_off U γ ε φ x hx).2, mul_zero]
    simp only [hL, hR, integral_zero] at hacomm
    exact hacomm.symm
  · have hL : (fun x => a x * GKEK.generator U γ ε (fun z => φ z.2) (0, x)) =
        fun x => GKEK.generator U γ ε (fun z => φ z.2) (0, x) := by
      funext x
      by_cases hx : x ∈ tsupport φ
      · rw [(hanear x hx).self_of_nhds, one_mul]
      · rw [(kwcbs_ops_zero_off U γ ε φ x hx).1, mul_zero]
    have hR : (fun x => φ x * GKEK.adjOp U γ ε (fun z => a z.2) (0, x)) = fun _ => 0 := by
      funext x
      by_cases hx : x ∈ tsupport φ
      · rw [(kwcbs_ops_zero_near U γ ε a x (hanear x hx)).2, mul_zero]
      · rw [hphi0 x hx, zero_mul]
    simp only [hL, hR, integral_zero] at hcomm
    exact hcomm

/-- The Gibbs-weighted pairing of a function that is a.e. constant on an open set with a test
supported in that set vanishes. -/
private theorem kwcbs_pairing_zero (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (direction : GKEK.KineticOperatorDirection)
    (u : GKEK.Phase d → ℝ) (c : ℝ) (O : Set (GKEK.Phase d))
    (hu : ∀ᵐ x ∂GKEK.gibbs U ε, x ∈ O → u x = c) (φ : GKEK.Phase d → ℝ)
    (hφ : GKEK.IsPhaseTest φ) (hφO : tsupport φ ⊆ O) :
    GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε u φ = 0 := by
  obtain ⟨hadj, hgen⟩ := kwcbs_integral_ops_zero U γ ε hγ hε hLip φ hφ
  unfold GKEK.GibbsWeightedPhaseTestPairing
  rw [Measure.restrict_univ]
  have hae : (fun x => u x *
      (-GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => φ z.2) (0, x))) =ᵐ[GKEK.gibbs U ε]
      fun x => c * (-GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => φ z.2) (0, x)) := by
    filter_upwards [hu] with x hx
    by_cases hxO : x ∈ O
    · rw [hx hxO]
    · have h0 := kwcbs_ops_zero_off U γ ε φ x (fun h => hxO (hφO h))
      cases direction <;> simp [GKEK.gibbsAdjointTestOperator, h0.1, h0.2]
  rw [integral_congr_ae hae, integral_const_mul, integral_neg]
  cases direction <;> simp [GKEK.gibbsAdjointTestOperator, hadj, hgen]

end Integrals

section Support

variable {d : ℕ}

/-- A smooth compactly supported function with values in `[0,1]`, equal to one on a compact set
`K` contained in an open set `O` and supported in `O`. -/
private theorem kwcbs_bump (O K : Set (GKEK.Phase d)) (hO : IsOpen O) (hK : IsCompact K)
    (hKO : K ⊆ O) :
    ∃ φ : GKEK.Phase d → ℝ, GKEK.IsPhaseTest φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ x ∈ K, φ x = 1) ∧ tsupport φ ⊆ O := by
  obtain ⟨L, hLc, hLcl, hKL, hLO⟩ := exists_compact_closed_between hK hO hKO
  obtain ⟨g, hgOne, hgZero, hgIcc⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior
      (I := 𝓘(ℝ, GKEK.Phase d)) (M := GKEK.Phase d) (n := (⊤ : ℕ∞)) hK.isClosed hKL
  have hsupp : Function.support (g : GKEK.Phase d → ℝ) ⊆ L := by
    intro x hx
    by_contra hxL
    exact hx (hgZero x hxL)
  refine ⟨g, ⟨ContMDiff.contDiff g.contMDiff,
    HasCompactSupport.of_support_subset_isCompact hLc hsupp⟩,
    fun x => ⟨(hgIcc x).1, (hgIcc x).2⟩, fun x hx => hgOne.self_of_nhdsSet x hx, ?_⟩
  exact (closure_minimal hsupp hLcl).trans hLO

/-- A finite measure whose integrals against nonnegative tests supported in an open set `O`
agree with those of a measure that does not charge `O` does not charge `O`. -/
private theorem kwcbs_null_of_eq {O : Set (GKEK.Phase d)} (hO : IsOpen O)
    (ν ν' : Measure (GKEK.Phase d)) [IsFiniteMeasure ν] (hν' : ν' O = 0)
    (hid : ∀ φ : GKEK.Phase d → ℝ, GKEK.IsPhaseTest φ → (∀ x, 0 ≤ φ x) → tsupport φ ⊆ O →
      ∫ x, φ x ∂ν = ∫ x, φ x ∂ν') : ν O = 0 := by
  rw [hO.measurableSet.measure_eq_iSup_isCompact ν]
  refine ENNReal.iSup_eq_zero.mpr fun K => ENNReal.iSup_eq_zero.mpr fun hKO =>
    ENNReal.iSup_eq_zero.mpr fun hK => ?_
  obtain ⟨φ, hφ, hφIcc, hφK, hφO⟩ := kwcbs_bump O K hO hK hKO
  have hint0 : ∫ x, φ x ∂ν' = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hν'] with x hx
    exact image_eq_zero_of_notMem_tsupport fun h => hx (hφO h)
  have hcont : Continuous φ := hφ.1.continuous
  have hbound : ν.real K ≤ ∫ x, φ x ∂ν := by
    have hmono : ∫ x, K.indicator (fun _ => (1 : ℝ)) x ∂ν ≤ ∫ x, φ x ∂ν := by
      refine integral_mono (integrable_const (1 : ℝ) |>.indicator hK.measurableSet) ?_ ?_
      · exact hcont.integrable_of_hasCompactSupport hφ.2
      · intro x
        by_cases hx : x ∈ K
        · simp [hx, hφK x hx]
        · simp [hx, (hφIcc x).1]
    have hind : ∫ x, K.indicator (fun _ => (1 : ℝ)) x ∂ν = ν.real K := by
      rw [integral_indicator hK.measurableSet]
      simp
    rwa [hind] at hmono
  rw [hid φ hφ (fun x => (hφIcc x).1) hφO, hint0] at hbound
  have hreal : ν.real K = 0 := le_antisymm hbound measureReal_nonneg
  exact (measureReal_eq_zero_iff).mp hreal

/-- A measure carried by a set `D` and not charging its interior is carried by the frontier. -/
private theorem kwcbs_frontier_carry {D : Set (GKEK.Phase d)} (ν : Measure (GKEK.Phase d))
    (hcarry : ν Dᶜ = 0) (hint : ν (interior D) = 0) : ν (frontier D)ᶜ = 0 := by
  refine measure_mono_null ?_ (measure_union_null hcarry hint)
  intro x hx
  by_cases hxi : x ∈ interior D
  · exact Or.inr hxi
  · refine Or.inl fun hxD => hx ?_
    exact ⟨subset_closure hxD, hxi⟩

end Support

/-- **Boundary support** (the boundary support step in the proof of Lemma
(ca:lem:kinetic-weak-capacity)). The four nonnegative weak limits `μA, μB, ηA, ηB`, carried by the
corresponding closed terminals and satisfying the two signed Gibbs-weighted source identities for
potentials that are Gibbs-a.e. equal to `1` in `int A` and to `0` in `int B`, are carried by the
frontiers `∂A` and `∂B`. -/
theorem kineticWeakCapacityBoundarySupport {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (ε γ : ℝ) (hε : 0 < ε) (hγ : 0 < γ)
    (A B : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (μA μB ηA ηB : Measure (GKEK.Phase d))
    (hfinite : IsFiniteMeasure μA ∧ IsFiniteMeasure μB ∧ IsFiniteMeasure ηA ∧
      IsFiniteMeasure ηB)
    (hcarry : μA A.1ᶜ = 0 ∧ μB B.1ᶜ = 0 ∧ ηA A.1ᶜ = 0 ∧ ηB B.1ᶜ = 0)
    (h hStar : GKEK.Phase d → ℝ)
    (hvalue : (∀ᵐ x ∂GKEK.gibbs U ε, x ∈ interior A.1 → h x = 1) ∧
      (∀ᵐ x ∂GKEK.gibbs U ε, x ∈ interior B.1 → h x = 0) ∧
      (∀ᵐ x ∂GKEK.gibbs U ε, x ∈ interior A.1 → hStar x = 1) ∧
      ∀ᵐ x ∂GKEK.gibbs U ε, x ∈ interior B.1 → hStar x = 0)
    (heq : ∀ φ, GKEK.IsPhaseTest φ →
      GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε h φ =
        ∫ x, φ x ∂μA - ∫ x, φ x ∂μB)
    (heqStar : ∀ φ, GKEK.IsPhaseTest φ →
      GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε hStar φ =
        ∫ x, φ x ∂ηA - ∫ x, φ x ∂ηB) :
    μA (frontier A.1)ᶜ = 0 ∧ μB (frontier B.1)ᶜ = 0 ∧ ηA (frontier A.1)ᶜ = 0 ∧
      ηB (frontier B.1)ᶜ = 0 := by
  -- the normalization `U ≥ 0` and the quadratic confinement are not needed for this step
  have _hU0 := hU0
  have _hUconf := hUconf
  obtain ⟨hfμA, hfμB, hfηA, hfηB⟩ := hfinite
  obtain ⟨cμA, cμB, cηA, cηB⟩ := hcarry
  obtain ⟨hvA, hvB, hvAs, hvBs⟩ := hvalue
  have hAint : interior A.1 ⊆ B.1ᶜ := fun x hx hxB =>
    (Set.disjoint_left.mp hAB) (interior_subset hx) hxB
  have hBint : interior B.1 ⊆ A.1ᶜ := fun x hx hxA =>
    (Set.disjoint_left.mp hAB) hxA (interior_subset hx)
  have hμA : μA (interior A.1) = 0 := by
    refine kwcbs_null_of_eq isOpen_interior μA μB (measure_mono_null hAint cμB) ?_
    intro φ hφ _ hsupp
    have h1 := heq φ hφ
    rw [kwcbs_pairing_zero U γ ε hγ hε hUlip .forward h 1 _ hvA φ hφ hsupp] at h1
    linarith
  have hμB : μB (interior B.1) = 0 := by
    refine kwcbs_null_of_eq isOpen_interior μB μA (measure_mono_null hBint cμA) ?_
    intro φ hφ _ hsupp
    have h1 := heq φ hφ
    rw [kwcbs_pairing_zero U γ ε hγ hε hUlip .forward h 0 _ hvB φ hφ hsupp] at h1
    linarith
  have hηA : ηA (interior A.1) = 0 := by
    refine kwcbs_null_of_eq isOpen_interior ηA ηB (measure_mono_null hAint cηB) ?_
    intro φ hφ _ hsupp
    have h1 := heqStar φ hφ
    rw [kwcbs_pairing_zero U γ ε hγ hε hUlip .adjoint hStar 1 _ hvAs φ hφ hsupp] at h1
    linarith
  have hηB : ηB (interior B.1) = 0 := by
    refine kwcbs_null_of_eq isOpen_interior ηB ηA (measure_mono_null hBint cηA) ?_
    intro φ hφ _ hsupp
    have h1 := heqStar φ hφ
    rw [kwcbs_pairing_zero U γ ε hγ hε hUlip .adjoint hStar 0 _ hvBs φ hφ hsupp] at h1
    linarith
  exact ⟨kwcbs_frontier_carry μA cμA hμA, kwcbs_frontier_carry μB cμB hμB,
    kwcbs_frontier_carry ηA cηA hηA, kwcbs_frontier_carry ηB cηB hηB⟩

end GKEK.Internal.Capacity

end
