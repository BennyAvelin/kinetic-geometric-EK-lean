/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqPdeK1CoreEnergyWeightedIbp
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.ParabolicOperatorBounds

/-!
# Smooth weighted adjoint identity for kinetic comparison
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Laplacian

namespace GKEK.Internal.Cauchy

private theorem comparisonPhaseMkSelf {d : ℕ} (x : Phase d) :
    Phase.mk x.q x.p = x := by
  apply WithLp.ofLp_injective
  rfl

private theorem comparisonDifferentialCongr {d : ℕ}
    (f g : ℝ × Phase d → ℝ) (z : ℝ × Phase d)
    (hfg : f =ᶠ[𝓝 z] g) :
    dT f z = dT g z ∧ gradQ f z = gradQ g z ∧
      gradP f z = gradP g z ∧ lapP f z = lapP g z := by
  have ht : (fun t : ℝ => f (t, z.2)) =ᶠ[𝓝 z.1]
      (fun t => g (t, z.2)) := by
    have hc : ContinuousAt (fun t : ℝ => (t, z.2)) z.1 := by fun_prop
    have hm : Tendsto (fun t : ℝ => (t, z.2)) (𝓝 z.1) (𝓝 z) := by
      simpa using hc.tendsto
    exact hfg.comp_tendsto hm
  have hq : (fun q : Pos d => f (z.1, Phase.mk q z.2.p)) =ᶠ[𝓝 z.2.q]
      (fun q => g (z.1, Phase.mk q z.2.p)) := by
    have hc : ContinuousAt (fun q : Pos d => (z.1, Phase.mk q z.2.p)) z.2.q := by
      change ContinuousAt (fun q => (z.1, WithLp.toLp 2 (q, z.2.p))) z.2.q
      fun_prop
    have hm : Tendsto (fun q : Pos d => (z.1, Phase.mk q z.2.p))
        (𝓝 z.2.q) (𝓝 z) := by
      simpa [comparisonPhaseMkSelf] using hc.tendsto
    exact hfg.comp_tendsto hm
  have hp : (fun p : Pos d => f (z.1, Phase.mk z.2.q p)) =ᶠ[𝓝 z.2.p]
      (fun p => g (z.1, Phase.mk z.2.q p)) := by
    have hc : ContinuousAt (fun p : Pos d => (z.1, Phase.mk z.2.q p)) z.2.p := by
      change ContinuousAt (fun p => (z.1, WithLp.toLp 2 (z.2.q, p))) z.2.p
      fun_prop
    have hm : Tendsto (fun p : Pos d => (z.1, Phase.mk z.2.q p))
        (𝓝 z.2.p) (𝓝 z) := by
      simpa [comparisonPhaseMkSelf] using hc.tendsto
    exact hfg.comp_tendsto hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · change deriv (fun t : ℝ => f (t, z.2)) z.1 = _
    exact ht.deriv_eq
  · change gradient (fun q : Pos d => f (z.1, Phase.mk q z.2.p)) z.2.q = _
    exact hq.gradient_eq
  · change gradient (fun p : Pos d => f (z.1, Phase.mk z.2.q p)) z.2.p = _
    exact hp.gradient_eq
  · change Δ (fun p : Pos d => f (z.1, Phase.mk z.2.q p)) z.2.p = _
    exact (InnerProductSpace.laplacian_congr_nhds hp).eq_of_nhds

private theorem comparisonTimeDerivativeContDiff {d : ℕ}
    (φ : ℝ × Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (dT φ) := by
  let f : (ℝ × Phase d) → ℝ → ℝ := fun z t => φ (t, z.2)
  have hslice : ContDiff ℝ ∞ (Function.uncurry f) := by
    apply hφ.comp
    fun_prop
  have htime : ContDiff ℝ ∞ (fun z : ℝ × Phase d =>
      fderiv ℝ (f z) z.1 (1 : ℝ)) :=
    hslice.fderiv_apply (by fun_prop) contDiff_const (by simp)
  have heq : dT φ = fun z => fderiv ℝ (f z) z.1 (1 : ℝ) := by
    funext z
    change deriv (f z) z.1 = fderiv ℝ (f z) z.1 (1 : ℝ)
    exact (fderiv_apply_one_eq_deriv (f := f z) (x := z.1)).symm
  rw [heq]
  exact htime

private theorem comparisonDifferentialTsupport {d : ℕ}
    (φ : ℝ × Phase d → ℝ) : tsupport (dT φ) ⊆ tsupport φ := by
  change closure (Function.support (dT φ)) ⊆ tsupport φ
  apply closure_minimal
  · intro z hz
    by_contra hnot
    have hlocal : φ =ᶠ[𝓝 z] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hnot
    have hcongr := comparisonDifferentialCongr φ 0 z hlocal
    have hzero : dT (fun _ : ℝ × Phase d => (0 : ℝ)) z = 0 := by
      simp [dT]
    have hne : dT φ z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne (hcongr.1.trans hzero)
  · exact isClosed_tsupport (f := φ)

private theorem comparisonOperatorTsupport {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (φ : ℝ × Phase d → ℝ)
    (direction : KineticOperatorDirection) :
    tsupport (gibbsAdjointTestOperator direction U γ ε φ) ⊆ tsupport φ := by
  change closure (Function.support (gibbsAdjointTestOperator direction U γ ε φ))
    ⊆ tsupport φ
  apply closure_minimal
  · intro z hz
    by_contra hnot
    have hlocal : φ =ᶠ[𝓝 z] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hnot
    have hcongr := comparisonDifferentialCongr φ 0 z hlocal
    have hzero : gibbsAdjointTestOperator direction U γ ε
        (fun _ : ℝ × Phase d => (0 : ℝ)) z = 0 := by
      cases direction <;>
        simp [gibbsAdjointTestOperator, generator, adjOp, gradQ, gradP, lapP, gradient]
    have hne : gibbsAdjointTestOperator direction U γ ε φ z ≠ 0 := by
      simpa [Function.mem_support] using hz
    have heq : gibbsAdjointTestOperator direction U γ ε φ z =
        gibbsAdjointTestOperator direction U γ ε
          (fun _ : ℝ × Phase d => (0 : ℝ)) z := by
      cases direction with
      | forward =>
          simp only [gibbsAdjointTestOperator, adjOp]
          rw [hcongr.2.1, hcongr.2.2.1, hcongr.2.2.2]
          simp [gradQ, gradP, lapP, gradient]
      | adjoint =>
          simp only [gibbsAdjointTestOperator, generator]
          rw [hcongr.2.1, hcongr.2.2.1, hcongr.2.2.2]
          simp [gradQ, gradP, lapP, gradient]
    exact hne (heq.trans hzero)
  · exact isClosed_tsupport (f := φ)

private theorem comparisonContinuousBoundOnCompact {X : Type*}
    [TopologicalSpace X] [MetricSpace X]
    {K : Set X} (hK : IsCompact K) (f : X → ℝ) (hf : Continuous f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖f x‖ ≤ C := by
  have hbdd := (hK.image (continuous_norm.comp hf)).isBounded
  obtain ⟨r, hr⟩ := hbdd.subset_ball (0 : ℝ)
  refine ⟨max r 0, le_max_right _ _, ?_⟩
  intro x hx
  have hxball : dist (‖f x‖) 0 < r := Metric.mem_ball.mp (hr ⟨x, hx, rfl⟩)
  have hxnorm : ‖f x‖ < r := by simpa using hxball
  exact hxnorm.le.trans (le_max_left r 0)

private theorem comparisonAbsolutelyContinuousRestrict {X : Type*}
    [MeasurableSpace X] {μ ν : Measure X} {K : Set X}
    (_hK : MeasurableSet K) (hμν : μ ≪ ν) : μ.restrict K ≪ ν.restrict K :=
  hμν.restrict K

private theorem comparisonIntegrableOfCompactSupportAEBound {X : Type*}
    [MeasurableSpace X] [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {K : Set X}
    (hK : IsCompact K) {f : X → ℝ} (hf : Measurable f)
    (hsupp : Function.support f ⊆ K) (C : ℝ)
    (hbound : ∀ᵐ x ∂(μ.restrict K), ‖f x‖ ≤ C) : Integrable f μ := by
  apply (integrableOn_iff_integrable_of_support_subset hsupp).mp
  exact IntegrableOn.of_bound hK.measure_lt_top hf.aestronglyMeasurable C hbound

private theorem comparisonGibbsLocallyFinite {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U) :
    IsLocallyFiniteMeasure (gibbs U ε) := by
  have hU : Continuous U := hLip.continuous
  have hq : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
    fun_prop
  have hp : Continuous (fun x : Phase d => ‖x.p‖) := by
    change Continuous (fun x : WithLp 2 (Pos d × Pos d) => ‖(WithLp.ofLp x).2‖)
    fun_prop
  have hham : Continuous (ham U) := by
    unfold ham
    exact (hU.comp hq).add ((continuous_pow 2).comp hp |>.div_const 2)
  change IsLocallyFiniteMeasure (volume.withDensity fun x : Phase d =>
    ENNReal.ofReal (Real.exp (-ham U x / ε)))
  exact IsLocallyFiniteMeasure.withDensity_ofReal
    (Real.continuous_exp.comp (hham.neg.div_const ε))

private theorem comparisonOperatorIntegrable {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (μ : Measure (ℝ × Phase d))
    [IsFiniteMeasureOnCompacts μ]
    (hμ : μ ≪ volume.prod volume)
    (φ : ℝ × Phase d → ℝ) (hφ : IsSmoothCompactTimePhaseTest φ)
    (direction : KineticOperatorDirection) :
    Integrable (gibbsAdjointTestOperator direction U γ ε φ) μ := by
  let K : Set (ℝ × Phase d) := tsupport φ
  let G : ℝ × Phase d → ℝ := fun z =>
    -dT φ z - gibbsAdjointTestOperator direction U γ ε φ z
  have hqsurj : Function.Surjective (Phase.q : Phase d → Pos d) := by
    intro q
    exact ⟨Phase.mk q 0, by simp [Phase.q, Phase.mk]⟩
  have hqrange : Set.range (Phase.q : Phase d → Pos d) = Set.univ :=
    Set.range_eq_univ.mpr hqsurj
  have hloc : LocallyLipschitzOn (Phase.q '' Prod.snd ''
      (Set.univ : Set (ℝ × Phase d))) U := by
    simpa [hqrange] using (locallyLipschitzOn_univ).2 hLip
  have hdata := weightedTestsEquivalenceParabolicOperatorData U γ ε hγ hε
    (Set.univ : Set (ℝ × Phase d)) isOpen_univ hloc direction φ hφ (by
      intro z hz
      trivial)
  rcases hdata with ⟨hGmeas, _, _hGsupport, _, C, _hC, hGbound⟩
  have hGbound' : ∀ᵐ z ∂((volume.prod volume).restrict K), ‖G z‖ ≤ C := by
    filter_upwards [hGbound] with z hz
    exact hz.1
  have hGboundμ : ∀ᵐ z ∂(μ.restrict K), ‖G z‖ ≤ C :=
    (comparisonAbsolutelyContinuousRestrict hφ.2.measurableSet hμ).ae_le hGbound'
  have hdtcd : ContDiff ℝ ∞ (dT φ) := comparisonTimeDerivativeContDiff φ hφ.1
  have hdtcont : Continuous (dT φ) := hdtcd.continuous
  have hdtSupport : tsupport (dT φ) ⊆ K := comparisonDifferentialTsupport φ
  have hdtcompact : HasCompactSupport (dT φ) := by
    apply HasCompactSupport.of_support_subset_isCompact hφ.2
    exact (subset_tsupport (dT φ)).trans hdtSupport
  obtain ⟨Cdt, hCdt, hdtbound⟩ :=
    comparisonContinuousBoundOnCompact hφ.2 (dT φ) hdtcont
  have hdtboundμ : ∀ᵐ z ∂(μ.restrict K), ‖dT φ z‖ ≤ Cdt := by
    exact (ae_restrict_iff' hφ.2.measurableSet).2
      (Filter.Eventually.of_forall fun z hz => hdtbound z hz)
  have hOpmeas : Measurable (gibbsAdjointTestOperator direction U γ ε φ) := by
    have heq : gibbsAdjointTestOperator direction U γ ε φ =
        fun z => -dT φ z - G z := by
      funext z
      simp [G]
    rw [heq]
    exact hdtcont.measurable.neg.sub hGmeas
  have hOpsupport : Function.support
      (gibbsAdjointTestOperator direction U γ ε φ) ⊆ K := by
    exact (subset_tsupport _).trans (comparisonOperatorTsupport U γ ε φ direction)
  have hOpbound : ∀ᵐ z ∂(μ.restrict K),
      ‖gibbsAdjointTestOperator direction U γ ε φ z‖ ≤ Cdt + C := by
    filter_upwards [hdtboundμ, hGboundμ] with z hdt hG
    have heq : gibbsAdjointTestOperator direction U γ ε φ z = -dT φ z - G z := by
      simp [G]
    calc
      ‖gibbsAdjointTestOperator direction U γ ε φ z‖ = ‖-dT φ z - G z‖ := by rw [heq]
      _ ≤ ‖dT φ z‖ + ‖G z‖ := by
        simpa only [norm_neg] using norm_sub_le (-dT φ z) (G z)
      _ ≤ Cdt + C := add_le_add hdt hG
  exact comparisonIntegrableOfCompactSupportAEBound hφ.2 hOpmeas hOpsupport
    (Cdt + C) hOpbound

private theorem comparisonSliceTest {d : ℕ}
    (φ : ℝ × Phase d → ℝ) (hφ : IsSmoothCompactTimePhaseTest φ) (t : ℝ) :
    IsPhaseTest (fun x => φ (t, x)) := by
  refine ⟨hφ.1.comp (by fun_prop), ?_⟩
  let K : Set (Phase d) := Prod.snd '' tsupport φ
  have hK : IsCompact K := hφ.2.image continuous_snd
  have hsupport : tsupport (fun x : Phase d => φ (t, x)) ⊆ K := by
    intro x hx
    have hpull : x ∈ (fun x : Phase d => (t, x)) ⁻¹' tsupport φ :=
      tsupport_comp_subset_preimage φ (by fun_prop) hx
    exact ⟨(t, x), hpull, rfl⟩
  exact hK.of_isClosed_subset
    (isClosed_tsupport (f := fun x : Phase d => φ (t, x))) hsupport

private def comparisonHamiltonianTransport {d : ℕ}
    (U : Pos d → ℝ) (φ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) : ℝ :=
  hamiltonianTransport U φ z

private def comparisonMomentumOperator {d : ℕ}
    (γ ε : ℝ) (φ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) : ℝ :=
  γ * ε * lapP φ z - γ * inner ℝ z.2.p (gradP φ z)

private theorem comparisonGeneratorSplit {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (φ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) :
    generator U γ ε φ z =
      comparisonHamiltonianTransport U φ z + comparisonMomentumOperator γ ε φ z := by
  simp only [generator, comparisonHamiltonianTransport, comparisonMomentumOperator,
    hamiltonianTransport]
  rw [inner_add_left, inner_smul_left]
  simp only [starRingEnd_apply, star_trivial]
  ring

private theorem comparisonAdjointSplit {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (φ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) :
    adjOp U γ ε φ z =
      -comparisonHamiltonianTransport U φ z + comparisonMomentumOperator γ ε φ z := by
  simp only [adjOp, comparisonHamiltonianTransport, comparisonMomentumOperator,
    hamiltonianTransport]
  rw [inner_sub_left, inner_smul_left]
  simp only [starRingEnd_apply, star_trivial]
  ring

set_option linter.style.haveILetI false in
private theorem comparisonSpaceWeightedAdjoint {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U)
    (a b : ℝ × Phase d → ℝ)
    (ha : IsSmoothCompactTimePhaseTest a) (hb : IsSmoothCompactTimePhaseTest b) :
    ∫ z, a z * (-adjOp U γ ε b z) ∂(volume.prod (gibbs U ε)) =
      -∫ z, b z * generator U γ ε a z ∂(volume.prod (gibbs U ε)) := by
  let μ : Measure (ℝ × Phase d) := volume.prod (gibbs U ε)
  letI cwsSpaceGibbsLocallyFinite : IsLocallyFiniteMeasure (gibbs U ε) :=
    comparisonGibbsLocallyFinite U ε hLip
  letI cwsSpaceGibbsSFinite : SFinite (gibbs U ε) := by
    rw [gibbs]
    infer_instance
  letI cwsSpaceProductLocallyFinite : IsLocallyFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  have hGibbsAC : gibbs U ε ≪ volume := by
    rw [gibbs]
    exact withDensity_absolutelyContinuous volume _
  have hμAC : μ ≪ volume.prod volume := by
    dsimp [μ]
    exact (Measure.absolutelyContinuous_refl (volume : Measure ℝ)).prod hGibbsAC
  have hGenA : Integrable (generator U γ ε a) μ := by
    change Integrable (GKEK.gibbsAdjointTestOperator .adjoint U γ ε a) μ
    exact comparisonOperatorIntegrable U γ ε hγ hε hLip μ hμAC a ha .adjoint
  have hAdjA : Integrable (adjOp U γ ε a) μ := by
    change Integrable (GKEK.gibbsAdjointTestOperator .forward U γ ε a) μ
    exact comparisonOperatorIntegrable U γ ε hγ hε hLip μ hμAC a ha .forward
  have hGenB : Integrable (generator U γ ε b) μ := by
    change Integrable (GKEK.gibbsAdjointTestOperator .adjoint U γ ε b) μ
    exact comparisonOperatorIntegrable U γ ε hγ hε hLip μ hμAC b hb .adjoint
  have hAdjB : Integrable (adjOp U γ ε b) μ := by
    change Integrable (GKEK.gibbsAdjointTestOperator .forward U γ ε b) μ
    exact comparisonOperatorIntegrable U γ ε hγ hε hLip μ hμAC b hb .forward
  have hHamA : Integrable (comparisonHamiltonianTransport U a) μ := by
    have hEq : comparisonHamiltonianTransport U a =
        fun z => (1 / 2 : ℝ) * (generator U γ ε a z - adjOp U γ ε a z) := by
      funext z
      rw [comparisonGeneratorSplit, comparisonAdjointSplit]
      dsimp [comparisonHamiltonianTransport, comparisonMomentumOperator]
      ring
    rw [hEq]
    exact (hGenA.sub hAdjA).const_mul (1 / 2 : ℝ)
  have hHamB : Integrable (comparisonHamiltonianTransport U b) μ := by
    have hEq : comparisonHamiltonianTransport U b =
        fun z => (1 / 2 : ℝ) * (generator U γ ε b z - adjOp U γ ε b z) := by
      funext z
      rw [comparisonGeneratorSplit, comparisonAdjointSplit]
      dsimp [comparisonHamiltonianTransport, comparisonMomentumOperator]
      ring
    rw [hEq]
    exact (hGenB.sub hAdjB).const_mul (1 / 2 : ℝ)
  have hMomA : Integrable (comparisonMomentumOperator γ ε a) μ := by
    have hEq : comparisonMomentumOperator γ ε a =
        fun z => (1 / 2 : ℝ) * (generator U γ ε a z + adjOp U γ ε a z) := by
      funext z
      rw [comparisonGeneratorSplit, comparisonAdjointSplit]
      dsimp [comparisonHamiltonianTransport, comparisonMomentumOperator]
      ring
    rw [hEq]
    exact (hGenA.add hAdjA).const_mul (1 / 2 : ℝ)
  have hMomB : Integrable (comparisonMomentumOperator γ ε b) μ := by
    have hEq : comparisonMomentumOperator γ ε b =
        fun z => (1 / 2 : ℝ) * (generator U γ ε b z + adjOp U γ ε b z) := by
      funext z
      rw [comparisonGeneratorSplit, comparisonAdjointSplit]
      dsimp [comparisonHamiltonianTransport, comparisonMomentumOperator]
      ring
    rw [hEq]
    exact (hGenB.add hAdjB).const_mul (1 / 2 : ℝ)
  have haMem : MemLp a ⊤ μ := ha.1.continuous.memLp_of_hasCompactSupport ha.2
  have hbMem : MemLp b ⊤ μ := hb.1.continuous.memLp_of_hasCompactSupport hb.2
  have hAHB : Integrable (fun z => a z * comparisonHamiltonianTransport U b z) μ :=
    hHamB.mul_of_top_right haMem
  have hBHA : Integrable (fun z => b z * comparisonHamiltonianTransport U a z) μ :=
    hHamA.mul_of_top_right hbMem
  have hAMB : Integrable (fun z => a z * comparisonMomentumOperator γ ε b z) μ :=
    hMomB.mul_of_top_right haMem
  have hBMA : Integrable (fun z => b z * comparisonMomentumOperator γ ε a z) μ :=
    hMomA.mul_of_top_right hbMem
  have hTransportSlice (t : ℝ) :
      ∫ x, a (t, x) * comparisonHamiltonianTransport U b (t, x)
          ∂gibbs U ε =
        -∫ x, b (t, x) * comparisonHamiltonianTransport U a (t, x)
          ∂gibbs U ε := by
    have h := pdeK1CoreEnergyWeightedIbp U γ ε hγ hε hLip
      (fun x => a (t, x)) (fun x => b (t, x))
      (comparisonSliceTest a ha t) (comparisonSliceTest b hb t)
    simpa [comparisonHamiltonianTransport, hamiltonianTransport, gradQ, gradP] using h.1
  have hMomentumSlice (t : ℝ) :
      ∫ x, a (t, x) * comparisonMomentumOperator γ ε b (t, x)
          ∂gibbs U ε =
        ∫ x, b (t, x) * comparisonMomentumOperator γ ε a (t, x)
          ∂gibbs U ε := by
    have hab := pdeK1CoreEnergyWeightedIbp U γ ε hγ hε hLip
      (fun x => a (t, x)) (fun x => b (t, x))
      (comparisonSliceTest a ha t) (comparisonSliceTest b hb t)
    have hba := pdeK1CoreEnergyWeightedIbp U γ ε hγ hε hLip
      (fun x => b (t, x)) (fun x => a (t, x))
      (comparisonSliceTest b hb t) (comparisonSliceTest a ha t)
    calc
      _ = -γ * ε * ∫ x, inner ℝ
            (gradP (fun z => a (t, z.2)) (0, x))
            (gradP (fun z => b (t, z.2)) (0, x)) ∂gibbs U ε := by
          simpa [comparisonMomentumOperator, gradP, lapP] using hab.2
      _ = -γ * ε * ∫ x, inner ℝ
            (gradP (fun z => b (t, z.2)) (0, x))
            (gradP (fun z => a (t, z.2)) (0, x)) ∂gibbs U ε := by
          congr 1
          apply integral_congr_ae
          filter_upwards with x
          exact real_inner_comm _ _
      _ = _ := by
          simpa [comparisonMomentumOperator, gradP, lapP] using hba.2.symm
  have hTransport :
      ∫ z, a z * comparisonHamiltonianTransport U b z ∂μ =
        -∫ z, b z * comparisonHamiltonianTransport U a z ∂μ := by
    calc
      _ = ∫ t, ∫ x, a (t, x) * comparisonHamiltonianTransport U b (t, x)
            ∂gibbs U ε ∂volume := integral_prod _ hAHB
      _ = -∫ t, ∫ x, b (t, x) * comparisonHamiltonianTransport U a (t, x)
            ∂gibbs U ε ∂volume := by
        rw [← integral_neg]
        apply integral_congr_ae
        filter_upwards with t
        exact hTransportSlice t
      _ = _ := by rw [integral_prod _ hBHA]
  have hMomentum :
      ∫ z, a z * comparisonMomentumOperator γ ε b z ∂μ =
        ∫ z, b z * comparisonMomentumOperator γ ε a z ∂μ := by
    calc
      _ = ∫ t, ∫ x, a (t, x) * comparisonMomentumOperator γ ε b (t, x)
            ∂gibbs U ε ∂volume := integral_prod _ hAMB
      _ = ∫ t, ∫ x, b (t, x) * comparisonMomentumOperator γ ε a (t, x)
            ∂gibbs U ε ∂volume := by
        apply integral_congr_ae
        filter_upwards with t
        exact hMomentumSlice t
      _ = _ := (integral_prod _ hBMA).symm
  calc
    ∫ z, a z * (-adjOp U γ ε b z) ∂μ =
        ∫ z, (a z * comparisonHamiltonianTransport U b z -
          a z * comparisonMomentumOperator γ ε b z) ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      rw [comparisonAdjointSplit]
      dsimp [comparisonHamiltonianTransport, comparisonMomentumOperator]
      ring
    _ = _ := by rw [integral_sub hAHB hAMB]
    _ = -∫ z, (b z * comparisonHamiltonianTransport U a z +
          b z * comparisonMomentumOperator γ ε a z) ∂μ := by
      rw [integral_add hBHA hBMA]
      rw [hTransport, hMomentum]
      ring
    _ = -∫ z, b z * generator U γ ε a z ∂μ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with z
      rw [comparisonGeneratorSplit]
      ring

private theorem comparisonTimeSliceCompact {d : ℕ}
    (φ : ℝ × Phase d → ℝ) (hφ : HasCompactSupport φ) (x : Phase d) :
    HasCompactSupport (fun t : ℝ => φ (t, x)) := by
  let K : Set ℝ := (fun z : ℝ × Phase d => z.1) '' tsupport φ
  have hK : IsCompact K := hφ.image continuous_fst
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro t ht
  have hne : φ (t, x) ≠ 0 := by
    simpa [Function.mem_support] using ht
  have hts : (t, x) ∈ tsupport φ :=
    subset_tsupport φ (by simpa [Function.mem_support] using hne)
  exact ⟨(t, x), hts, rfl⟩

set_option linter.style.haveILetI false in
private theorem comparisonTimeWeightedAdjoint {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U)
    (a b : ℝ × Phase d → ℝ)
    (ha : IsSmoothCompactTimePhaseTest a) (hb : IsSmoothCompactTimePhaseTest b) :
    ∫ z, a z * (-dT b z) ∂(volume.prod (gibbs U ε)) =
      ∫ z, dT a z * b z ∂(volume.prod (gibbs U ε)) := by
  let μ : Measure (ℝ × Phase d) := volume.prod (gibbs U ε)
  letI cwtGibbsLocallyFinite : IsLocallyFiniteMeasure (gibbs U ε) :=
    comparisonGibbsLocallyFinite U ε hLip
  letI cwtGibbsSFinite : SFinite (gibbs U ε) := by
    rw [gibbs]
    infer_instance
  letI cwtProductLocallyFinite : IsLocallyFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  have hdaCD : ContDiff ℝ ∞ (dT a) := comparisonTimeDerivativeContDiff a ha.1
  have hdbCD : ContDiff ℝ ∞ (dT b) := comparisonTimeDerivativeContDiff b hb.1
  have hdaCont : Continuous (dT a) := hdaCD.continuous
  have hdbCont : Continuous (dT b) := hdbCD.continuous
  have hdaCompact : HasCompactSupport (dT a) := by
    apply HasCompactSupport.of_support_subset_isCompact ha.2
    exact (subset_tsupport (dT a)).trans (comparisonDifferentialTsupport a)
  have hdbCompact : HasCompactSupport (dT b) := by
    apply HasCompactSupport.of_support_subset_isCompact hb.2
    exact (subset_tsupport (dT b)).trans (comparisonDifferentialTsupport b)
  have hLeft : Integrable (fun z => a z * (-dT b z)) μ := by
    exact (ha.1.continuous.mul hdbCont.neg).integrable_of_hasCompactSupport
      ha.2.mul_right
  have hRight : Integrable (fun z => dT a z * b z) μ := by
    exact (hdaCont.mul hb.1.continuous).integrable_of_hasCompactSupport
      hdaCompact.mul_right
  have hLine (x : Phase d) :
      ∫ t, a (t, x) * (-dT b (t, x)) ∂volume =
        ∫ t, dT a (t, x) * b (t, x) ∂volume := by
    let f : ℝ → ℝ := fun t => a (t, x)
    let g : ℝ → ℝ := fun t => b (t, x)
    have hf : ContDiff ℝ ∞ f := ha.1.comp (by fun_prop)
    have hg : ContDiff ℝ ∞ g := hb.1.comp (by fun_prop)
    have hdf : Continuous (fun t => dT a (t, x)) :=
      hdaCont.comp (by fun_prop)
    have hdg : Continuous (fun t => dT b (t, x)) :=
      hdbCont.comp (by fun_prop)
    have hprodCompact : HasCompactSupport (fun t => f t * g t) :=
      (comparisonTimeSliceCompact a ha.2 x).mul_right
    have hleftCompact : HasCompactSupport (fun t => f t * dT b (t, x)) :=
      (comparisonTimeSliceCompact a ha.2 x).mul_right
    have hrightCompact : HasCompactSupport (fun t => dT a (t, x) * g t) :=
      (comparisonTimeSliceCompact (dT a) hdaCompact x).mul_right
    have hprod : Integrable (fun t => f t * g t) volume :=
      (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hprodCompact
    have hleft : Integrable (fun t => f t * deriv g t) volume := by
      have heq : (fun t => f t * deriv g t) =
          fun t => f t * dT b (t, x) := by
        funext t
        rfl
      rw [heq]
      exact (hf.continuous.mul hdg).integrable_of_hasCompactSupport hleftCompact
    have hright : Integrable (fun t => deriv f t * g t) volume := by
      have heq : (fun t => deriv f t * g t) =
          fun t => dT a (t, x) * g t := by
        funext t
        rfl
      rw [heq]
      exact (hdf.mul hg.continuous).integrable_of_hasCompactSupport hrightCompact
    have hparts := integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := f) (v := g)
      (fun t ht => (hf.differentiable (by norm_num) t).hasDerivAt)
      (fun t ht => (hg.differentiable (by norm_num) t).hasDerivAt)
      hleft hright hprod
    calc
      ∫ t, a (t, x) * (-dT b (t, x)) ∂volume =
          -∫ t, f t * deriv g t ∂volume := by
            rw [← integral_neg]
            apply integral_congr_ae
            filter_upwards with t
            simp [f, g, dT]
      _ = ∫ t, deriv f t * g t ∂volume := by rw [hparts]; simp
      _ = ∫ t, dT a (t, x) * b (t, x) ∂volume := by
            apply integral_congr_ae
            filter_upwards with t
            simp [f, g, dT]
  calc
    ∫ z, a z * (-dT b z) ∂μ =
        ∫ x, ∫ t, a (t, x) * (-dT b (t, x)) ∂volume ∂gibbs U ε :=
      integral_prod_symm _ hLeft
    _ = ∫ x, ∫ t, dT a (t, x) * b (t, x) ∂volume ∂gibbs U ε := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hLine
    _ = ∫ z, dT a z * b z ∂μ := by
      symm
      exact integral_prod_symm _ hRight

private theorem comparisonSmoothCutoff {d : ℕ}
    (K : Set (ℝ × Phase d)) (hK : IsCompact K) :
    ∃ χ : ℝ × Phase d → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
        (∀ z ∈ K, χ z = 1) ∧
        (∀ z ∈ K, χ =ᶠ[𝓝 z] fun _ => (1 : ℝ)) := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : ℝ × Phase d)
  let R : ℝ := max r 1
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hKclosed : K ⊆ Metric.closedBall (0 : ℝ × Phase d) R := by
    intro z hz
    apply Metric.mem_closedBall.mpr
    exact (Metric.mem_ball.mp (hr hz)).le.trans (le_max_left r 1)
  have hKball : K ⊆ Metric.ball (0 : ℝ × Phase d) R := by
    intro z hz
    apply Metric.mem_ball.mpr
    exact (Metric.mem_ball.mp (hr hz)).trans_le (le_max_left r 1)
  have hinnerOuter : Metric.closedBall (0 : ℝ × Phase d) R ⊆
      Metric.ball (0 : ℝ × Phase d) (R + 1) := by
    intro z hz
    apply Metric.mem_ball.mpr
    have hz' := Metric.mem_closedBall.mp hz
    dsimp [R]
    linarith
  have hopenOuter : IsOpen (Metric.ball (0 : ℝ × Phase d) (R + 1)) :=
    Metric.isOpen_ball
  have hclosedInner : IsClosed (Metric.closedBall (0 : ℝ × Phase d) R) :=
    Metric.isClosed_closedBall
  obtain ⟨χ, hχCD, _, hχsupport, hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff
      (n := (⊤ : ℕ∞)) (s := Metric.ball (0 : ℝ × Phase d) (R + 1))
      (t := Metric.closedBall (0 : ℝ × Phase d) R)
      hopenOuter hclosedInner hinnerOuter
  have hχcompact : HasCompactSupport χ := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℝ × Phase d) (R + 1))
    rw [hχsupport]
    exact Metric.ball_subset_closedBall
  refine ⟨χ, hχCD, hχcompact, ?_, ?_⟩
  · intro z hz
    exact (hχone z).1 (hKclosed hz)
  · intro z hz
    have hzball : z ∈ Metric.ball (0 : ℝ × Phase d) R := hKball hz
    have hN : Metric.ball (0 : ℝ × Phase d) R ∈ 𝓝 z :=
      Metric.isOpen_ball.mem_nhds hzball
    filter_upwards [hN] with y hy
    exact (hχone y).1 (Metric.mem_closedBall.mpr (Metric.mem_ball.mp hy).le)

set_option linter.style.haveILetI false in
private theorem comparisonSmoothCompactWeightedAdjoint {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U)
    (a b : ℝ × Phase d → ℝ)
    (ha : IsSmoothCompactTimePhaseTest a) (hb : IsSmoothCompactTimePhaseTest b) :
    ∫ z, a z * (-dT b z - adjOp U γ ε b z)
        ∂(volume.prod (gibbs U ε)) =
      ∫ z, (dT a z - generator U γ ε a z) * b z
        ∂(volume.prod (gibbs U ε)) := by
  have htime := comparisonTimeWeightedAdjoint U ε hLip a b ha hb
  have hspace := comparisonSpaceWeightedAdjoint U γ ε hγ hε hLip a b ha hb
  let μ : Measure (ℝ × Phase d) := volume.prod (gibbs U ε)
  have htime' : ∫ z, a z * (-dT b z) ∂μ = ∫ z, dT a z * b z ∂μ := by
    simpa [μ] using htime
  have hspace' : ∫ z, a z * (-adjOp U γ ε b z) ∂μ =
      -∫ z, b z * generator U γ ε a z ∂μ := by
    simpa [μ] using hspace
  letI ccGibbsLF : IsLocallyFiniteMeasure (gibbs U ε) :=
    comparisonGibbsLocallyFinite U ε hLip
  letI ccGibbsSF : SFinite (gibbs U ε) := by
    rw [gibbs]
    infer_instance
  letI ccProductLF : IsLocallyFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  have hGibbsAC : gibbs U ε ≪ volume := by
    rw [gibbs]
    exact withDensity_absolutelyContinuous volume _
  have hμAC : μ ≪ volume.prod volume := by
    dsimp [μ]
    exact (Measure.absolutelyContinuous_refl (volume : Measure ℝ)).prod hGibbsAC
  have hGenA : Integrable (generator U γ ε a) μ := by
    change Integrable (GKEK.gibbsAdjointTestOperator .adjoint U γ ε a) μ
    exact comparisonOperatorIntegrable U γ ε hγ hε hLip μ hμAC a ha .adjoint
  have hAdjB : Integrable (adjOp U γ ε b) μ := by
    change Integrable (GKEK.gibbsAdjointTestOperator .forward U γ ε b) μ
    exact comparisonOperatorIntegrable U γ ε hγ hε hLip μ hμAC b hb .forward
  have haMem : MemLp a ⊤ μ := ha.1.continuous.memLp_of_hasCompactSupport ha.2
  have hbMem : MemLp b ⊤ μ := hb.1.continuous.memLp_of_hasCompactSupport hb.2
  have hdaCD : ContDiff ℝ ∞ (dT a) := comparisonTimeDerivativeContDiff a ha.1
  have hdbCD : ContDiff ℝ ∞ (dT b) := comparisonTimeDerivativeContDiff b hb.1
  have hdaCompact : HasCompactSupport (dT a) := by
    apply HasCompactSupport.of_support_subset_isCompact ha.2
    exact (subset_tsupport (dT a)).trans (comparisonDifferentialTsupport a)
  have hdbCompact : HasCompactSupport (dT b) := by
    apply HasCompactSupport.of_support_subset_isCompact hb.2
    exact (subset_tsupport (dT b)).trans (comparisonDifferentialTsupport b)
  have hTLeft : Integrable (fun z => a z * (-dT b z)) μ := by
    exact (hdbCD.continuous.integrable_of_hasCompactSupport hdbCompact).neg
      |>.mul_of_top_right haMem
  have hTRight : Integrable (fun z => dT a z * b z) μ := by
    exact (hdaCD.continuous.integrable_of_hasCompactSupport hdaCompact).mul_of_top_left hbMem
  have hSLeft : Integrable (fun z => a z * (-adjOp U γ ε b z)) μ :=
    hAdjB.neg.mul_of_top_right haMem
  have hSRight : Integrable (fun z => b z * generator U γ ε a z) μ :=
    hGenA.mul_of_top_right hbMem
  change ∫ z, a z * (-dT b z - adjOp U γ ε b z) ∂μ =
    ∫ z, (dT a z - generator U γ ε a z) * b z ∂μ
  calc
    ∫ z, a z * (-dT b z - adjOp U γ ε b z) ∂μ =
        ∫ z, (a z * (-dT b z) + a z * (-adjOp U γ ε b z)) ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      ring
    _ = (∫ z, dT a z * b z ∂μ) - (∫ z, b z * generator U γ ε a z ∂μ) := by
      rw [integral_add hTLeft hSLeft, htime', hspace']
      ring
    _ = ∫ z, dT a z * b z - b z * generator U γ ε a z ∂μ :=
      (integral_sub hTRight hSRight).symm
    _ = ∫ z, (dT a z - generator U γ ε a z) * b z ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      ring

private theorem comparisonCompactCutoffAdjoint {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U)
    (v ψ : ℝ × Phase d → ℝ) (hv : ContDiff ℝ ∞ v)
    (hψ : IsSmoothCompactTimePhaseTest ψ) :
    ∫ z, v z * (-dT ψ z - adjOp U γ ε ψ z)
        ∂(volume.prod (gibbs U ε)) =
      ∫ z, (dT v z - generator U γ ε v z) * ψ z
        ∂(volume.prod (gibbs U ε)) := by
  let K : Set (ℝ × Phase d) := tsupport ψ
  have hK : IsCompact K := hψ.2
  obtain ⟨χ, hχCD, hχcompact, hχone, hχnear⟩ := comparisonSmoothCutoff K hK
  let w : ℝ × Phase d → ℝ := fun z => χ z * v z
  have hwCD : ContDiff ℝ ∞ w := by
    dsimp [w]
    exact hχCD.mul hv
  have hwCompact : HasCompactSupport w := by
    dsimp [w]
    exact hχcompact.mul_right
  have hw : IsSmoothCompactTimePhaseTest w := ⟨hwCD, hwCompact⟩
  have hcompact := comparisonSmoothCompactWeightedAdjoint U γ ε hγ hε hLip w ψ hw hψ
  have htestOpZero (z : ℝ × Phase d) (hz : z ∉ K) :
      -dT ψ z - adjOp U γ ε ψ z = 0 := by
    have hdtzero : dT ψ z = 0 := by
      by_contra hne
      exact hz ((comparisonDifferentialTsupport ψ)
        (subset_tsupport (dT ψ) (by simpa [Function.mem_support] using hne)))
    have hopzero : adjOp U γ ε ψ z = 0 := by
      by_contra hne
      exact hz ((comparisonOperatorTsupport U γ ε ψ .forward)
        (subset_tsupport (adjOp U γ ε ψ) (by simpa [Function.mem_support] using hne)))
    rw [hdtzero, hopzero]
    ring
  have hψzero (z : ℝ × Phase d) (hz : z ∉ K) : ψ z = 0 := by
    by_contra hne
    exact hz (subset_tsupport ψ (by simpa [Function.mem_support] using hne))
  have hcongrAt (z : ℝ × Phase d) (hz : z ∈ K) :
      dT w z = dT v z ∧ generator U γ ε w z = generator U γ ε v z := by
    have hlocal : w =ᶠ[𝓝 z] v := by
      filter_upwards [hχnear z hz] with y hy
      simp [w, hy]
    have hderiv := comparisonDifferentialCongr w v z hlocal
    constructor
    · exact hderiv.1
    · rw [comparisonGeneratorSplit, comparisonGeneratorSplit]
      simp only [comparisonHamiltonianTransport, comparisonMomentumOperator,
        hamiltonianTransport]
      rw [hderiv.2.1, hderiv.2.2.1, hderiv.2.2.2]
  have hLeftEq : (fun z => v z * (-dT ψ z - adjOp U γ ε ψ z)) =
      fun z => w z * (-dT ψ z - adjOp U γ ε ψ z) := by
    funext z
    by_cases hz : z ∈ K
    · have hχz := hχone z hz
      simp [w, hχz]
    · rw [htestOpZero z hz]
      ring
  have hRightEq : (fun z => (dT v z - generator U γ ε v z) * ψ z) =
      fun z => (dT w z - generator U γ ε w z) * ψ z := by
    funext z
    by_cases hz : z ∈ K
    · rcases hcongrAt z hz with ⟨hdt, hgen⟩
      rw [hdt, hgen]
    · simp [hψzero z hz]
  calc
    ∫ z, v z * (-dT ψ z - adjOp U γ ε ψ z)
        ∂(volume.prod (gibbs U ε)) =
      ∫ z, w z * (-dT ψ z - adjOp U γ ε ψ z)
        ∂(volume.prod (gibbs U ε)) := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall (fun z => congrFun hLeftEq z)
    _ = ∫ z, (dT w z - generator U γ ε w z) * ψ z
        ∂(volume.prod (gibbs U ε)) := hcompact
    _ = ∫ z, (dT v z - generator U γ ε v z) * ψ z
        ∂(volume.prod (gibbs U ε)) := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall (fun z => (congrFun hRightEq z).symm)

/-- The smooth weighted adjoint identity for kinetic comparison (the comparison step in the proof of
Lemma (ca:lem:pde-kinetic-evolution)). -/
theorem comparisonSmoothWeightedAdjoint {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (v : ℝ × Phase d → ℝ) (hv : ContDiff ℝ ∞ v)
    (ψ : ℝ × Phase d → ℝ) (hψ : IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ D) :
    GibbsWeightedParabolicTestPairing .forward D U γ ε v ψ =
      ∫ z in D, (dT v z - generator U γ ε v z) * ψ z
        ∂(volume.prod (gibbs U ε)) := by
  have _hDmeas : MeasurableSet D := hD.measurableSet
  have hfull := comparisonCompactCutoffAdjoint U γ ε hγ hε hLip v ψ hv hψ
  have hleftOff (z : ℝ × Phase d) (hz : z ∉ D) :
      v z * (-dT ψ z - adjOp U γ ε ψ z) = 0 := by
    have hnot : z ∉ tsupport ψ := fun h => hz (hψD h)
    have hzero : -dT ψ z - adjOp U γ ε ψ z = 0 := by
      have hdtzero : dT ψ z = 0 := by
        by_contra hne
        exact hnot ((comparisonDifferentialTsupport ψ)
          (subset_tsupport (dT ψ) (by simpa [Function.mem_support] using hne)))
      have hopzero : adjOp U γ ε ψ z = 0 := by
        by_contra hne
        exact hnot ((comparisonOperatorTsupport U γ ε ψ .forward)
          (subset_tsupport (adjOp U γ ε ψ) (by simpa [Function.mem_support] using hne)))
      rw [hdtzero, hopzero]
      ring
    simp [hzero]
  have hrightOff (z : ℝ × Phase d) (hz : z ∉ D) :
      (dT v z - generator U γ ε v z) * ψ z = 0 := by
    have hnot : z ∉ tsupport ψ := fun h => hz (hψD h)
    have hzero : ψ z = 0 := by
      by_contra hne
      exact hnot (subset_tsupport ψ (by simpa [Function.mem_support] using hne))
    simp [hzero]
  change ∫ z in D, v z * (-dT ψ z - adjOp U γ ε ψ z)
      ∂(volume.prod (gibbs U ε)) =
    ∫ z in D, (dT v z - generator U γ ε v z) * ψ z
      ∂(volume.prod (gibbs U ε))
  calc
    ∫ z in D, v z * (-dT ψ z -
        adjOp U γ ε ψ z)
        ∂(volume.prod (gibbs U ε)) =
      ∫ z, v z * (-dT ψ z - adjOp U γ ε ψ z)
        ∂(volume.prod (gibbs U ε)) :=
          setIntegral_eq_integral_of_forall_compl_eq_zero hleftOff
    _ = ∫ z, (dT v z - generator U γ ε v z) * ψ z
        ∂(volume.prod (gibbs U ε)) := hfull
    _ = ∫ z in D, (dT v z - generator U γ ε v z) * ψ z
        ∂(volume.prod (gibbs U ε)) :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero hrightOff).symm

end GKEK.Internal.Cauchy

end
