/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcEqLocalChain.SlabLimits
public import GeometricKineticEK.Helper.Cauchy.LcEqLocalChain.BetaValuesL1
public import GeometricKineticEK.Helper.Cauchy.LcEqLocalChain.BetaSourceL1
public import GeometricKineticEK.Helper.Cauchy.LcEqLocalChain.DissipationL1
public import GeometricKineticEK.Helper.Cauchy.LcEqLocalChain.ForceL1
public import GeometricKineticEK.Helper.Cauchy.LcEqLocalDelta.AdjointCutoff
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticLocalChainRule.FullStripPrefixLimit

/-! # Prefix limits for the mollified local chain identity -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cauchy

set_option linter.style.haveILetI false in
set_option maxHeartbeats 400000 in
-- The nested target prefixes exceed the default heartbeat budget during elaboration.
/-- A step in the proof of equation (ca:eq:kinetic-local-chain-rule): the four mollified chain-rule
densities have continuous prefix primitives, and those primitives converge on the closed time strip.
-/
theorem kineticLocalChainRuleMollifiedPrefixLimits {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (u : ℝ → Phase d → ℝ) (r : ℝ × Phase d → ℝ)
    (G : ℝ × Phase d → Pos d)
    (hu : MemLp (Function.uncurry u) 2
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ Set.univ) (Function.uncurry u) G)
    (hGmem : MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : ℕ → {a : ℝ // 0 < a})
    (hδ : Tendsto (fun n => (δ n).1) atTop (𝓝 0))
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (hβ0 : β 0 = 0) (hβ'0 : deriv β 0 = 0)
    (hβ'' : ∀ a, 0 ≤ deriv (deriv β) a ∧ deriv (deriv β) a ≤ 1)
    (χ : Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ)
    (v : ℕ → ℝ × Phase d → ℝ)
    (hSlice : ∀ n, ∀ᵐ a ∂volume.restrict (Ioo 0 T), ∀ x,
      v n (a, x) = spacetimePhaseMollify φ (δ n) (Function.uncurry u) a x) :
    let ν := (GKEK.gibbs U ε).restrict (tsupport χ)
    let A := fun x => GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
    let b := fun n (z : ℝ × Phase d) =>
      spacetimePhaseMollify φ (δ n) r z.1 z.2 -
        commutator (Function.uncurry u) .forward γ φ (δ n) z.1 z.2
    let Fₙ := fun n (z : ℝ × Phase d) =>
      inner ℝ (forceCommutator U φ (δ n) (Function.uncurry u) z.1 z.2)
        (GKEK.gradP
          (fun y => χ y.2 * deriv β (v n y) * GKEK.gibbsDensity U ε y.2) z)
    let Pₙ := fun n t =>
      ((∫ a in Ioo 0 t, ∫ x, β (v n (a, x)) * A x ∂ν ∂volume) +
        (∫ a in Ioo 0 t, ∫ x, χ x * deriv β (v n (a, x)) * b n (a, x) ∂ν ∂volume) -
        γ * ε * (∫ a in Ioo 0 t, ∫ x,
          χ x * deriv (deriv β) (v n (a, x)) *
            ‖GKEK.gradP (v n) (a, x)‖ ^ 2 ∂ν ∂volume)) -
        (∫ a in Ioo 0 t, ∫ x, Fₙ n (a, x) ∂volume ∂volume)
    ∃ P : ℝ → ℝ, ContinuousOn P (Icc 0 T) ∧
      (∀ᶠ n in atTop, ContinuousOn (Pₙ n) (Icc 0 T)) ∧
      ∀ t ∈ Icc 0 T, Tendsto (fun n => Pₙ n t) atTop (𝓝 (P t)) := by
  classical
  let K : Set (Phase d) := tsupport χ
  have hK : IsCompact K := by simpa [K] using hχ.2.isCompact
  let ν : Measure (Phase d) := (GKEK.gibbs U ε).restrict K
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ : Measure (ℝ × Phase d) := μt.prod ν
  let A : Phase d → ℝ := fun x => GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
  let b : ℕ → ℝ × Phase d → ℝ := fun n z =>
    spacetimePhaseMollify φ (δ n) r z.1 z.2 -
      commutator (Function.uncurry u) .forward γ φ (δ n) z.1 z.2
  let Fₙ : ℕ → ℝ × Phase d → ℝ := fun n z =>
    inner ℝ (forceCommutator U φ (δ n) (Function.uncurry u) z.1 z.2)
      (GKEK.gradP
        (fun y => χ y.2 * deriv β (v n y) * GKEK.gibbsDensity U ε y.2) z)
  let adjoint : ℝ × Phase d → ℝ := fun z =>
    β (Function.uncurry u z) * A z.2
  let adjointN : ℕ → ℝ × Phase d → ℝ := fun n z => β (v n z) * A z.2
  let source : ℝ × Phase d → ℝ := fun z =>
    χ z.2 * deriv β (Function.uncurry u z) * r z
  let sourceN : ℕ → ℝ × Phase d → ℝ := fun n z =>
    χ z.2 * deriv β (v n z) * b n z
  let dissipation : ℝ × Phase d → ℝ := fun z =>
    χ z.2 * deriv (deriv β) (Function.uncurry u z) * ‖G z‖ ^ 2
  let dissipationN : ℕ → ℝ × Phase d → ℝ := fun n z =>
    χ z.2 * deriv (deriv β) (v n z) * ‖GKEK.gradP (v n) z‖ ^ 2
  let Pₙ : ℕ → ℝ → ℝ := fun n t =>
    ((∫ a in Ioo 0 t, ∫ x, β (v n (a, x)) * A x ∂ν ∂volume) +
      (∫ a in Ioo 0 t, ∫ x, χ x * deriv β (v n (a, x)) * b n (a, x) ∂ν ∂volume) -
      γ * ε * (∫ a in Ioo 0 t, ∫ x,
        χ x * deriv (deriv β) (v n (a, x)) *
          ‖GKEK.gradP (v n) (a, x)‖ ^ 2 ∂ν ∂volume)) -
      (∫ a in Ioo 0 t, ∫ x, Fₙ n (a, x) ∂volume ∂volume)
  let P : ℝ → ℝ := fun t =>
    (((∫ a in Ioo 0 t, ∫ x, adjoint (a, x) ∂ν ∂volume) +
      (∫ a in Ioo 0 t, ∫ x, source (a, x) ∂ν ∂volume) -
      γ * ε * (∫ a in Ioo 0 t, ∫ x, dissipation (a, x) ∂ν ∂volume)) -
      (∫ a in Ioo 0 t, ∫ x : Phase d, (0 : ℝ) ∂volume ∂volume))
  letI instCauchyMollifiedPrefixLimitsGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  letI instCauchyMollifiedPrefixLimitsRestrictedSFinite : SFinite ν := by
    dsimp [ν]
    infer_instance
  have hgraph : GKEK.KineticCauchyGraphSpace U ε T u :=
    ⟨G, hu, hGmem, hG⟩
  have hSlab := lionsLocalChainSlabLimits U γ ε T hγ hε hT hLip hU0
    u r G hgraph hG hr φ hφ δ hδ K hK v hSlice
  have hUμ : MemLp (Function.uncurry u) 2 μ := by
    apply hu.mono_measure
    dsimp [μ, μt, ν]
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have hGμ : MemLp G 2 μ := by
    apply hGmem.mono_measure
    dsimp [μ, μt, ν]
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have hrμ : MemLp r 2 μ := by
    apply hr.mono_measure
    dsimp [μ, μt, ν]
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have hUConv : Tendsto (fun n => eLpNorm (v n - Function.uncurry u) 2 μ)
      atTop (𝓝 0) := by
    simpa [μ, μt, ν] using hSlab.1
  have hGradConv : Tendsto (fun n => eLpNorm (GKEK.gradP (v n) - G) 2 μ)
      atTop (𝓝 0) := by
    simpa [μ, μt, ν] using hSlab.2.1
  have hBConv : Tendsto (fun n => eLpNorm (b n - r) 2 μ) atTop (𝓝 0) := by
    simpa [b, μ, μt, ν] using hSlab.2.2
  obtain ⟨Bχ, hBχ⟩ := hK.exists_bound_of_continuousOn hχ.1.continuous.continuousOn
  let Cχ : ℝ := max Bχ 0
  have hχzero : ∀ x, x ∉ K → χ x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hxK
    exact hx (by simpa [K] using hxK)
  have hχBound : ∀ x, ‖χ x‖ ≤ Cχ := by
    intro x
    by_cases hx : x ∈ K
    · exact (hBχ x hx).trans (le_max_left _ _)
    · rw [hχzero x hx]
      simp [Cχ]
  have hχMeasX : AEStronglyMeasurable χ ν := by
    exact (hχ.1.continuous.measurable.aestronglyMeasurable).mono_measure
      Measure.restrict_le_self
  have hχBoundX : ∀ᵐ x ∂ν, ‖χ x‖ ≤ Cχ :=
    Filter.Eventually.of_forall hχBound
  have hχTopX : MemLp χ ⊤ ν := memLp_top_of_bound hχMeasX Cχ hχBoundX
  let aχ : ℝ × Phase d → ℝ := fun z => χ z.2
  have haχMeas : AEStronglyMeasurable aχ μ := by
    exact (hχ.1.continuous.measurable.comp measurable_snd).aestronglyMeasurable
  have haχBound : ∀ᵐ z ∂μ, ‖aχ z‖ ≤ Cχ :=
    Filter.Eventually.of_forall fun z => hχBound z.2
  have haχTop : MemLp aχ ⊤ μ := memLp_top_of_bound haχMeas Cχ haχBound
  have hχC2 : GKEK.IsPhaseC2Test χ :=
    ⟨hχ.1.of_le (by norm_num), hχ.2⟩
  have hACut := lionsLocalDeltaAdjointCutoff U γ ε hγ hε hLip χ hχC2
  have hAMeas : Measurable A := by simpa [A] using hACut.1
  have hASupport : Function.support A ⊆ tsupport χ := by
    simpa [A] using hACut.2.1
  obtain ⟨BA, hBA⟩ := hACut.2.2
  let CA : ℝ := max BA 0
  have hABound : ∀ x, ‖A x‖ ≤ CA := by
    intro x
    exact (hBA x).trans (le_max_left _ _)
  have hAMeasX : AEStronglyMeasurable A ν :=
    hAMeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hABoundX : ∀ᵐ x ∂ν, ‖A x‖ ≤ CA :=
    Filter.Eventually.of_forall hABound
  have hATopX : MemLp A ⊤ ν := memLp_top_of_bound hAMeasX CA hABoundX
  have haAMeas : AEStronglyMeasurable (fun z : ℝ × Phase d => A z.2) μ := by
    exact (hAMeas.comp measurable_snd).aestronglyMeasurable
  have haABound : ∀ᵐ z ∂μ, ‖A z.2‖ ≤ CA :=
    Filter.Eventually.of_forall fun z => hABound z.2
  have haATop : MemLp (fun z : ℝ × Phase d => A z.2) ⊤ μ :=
    memLp_top_of_bound haAMeas CA haABound
  have hDissipation := lionsLocalChainDissipationL1 μ β hβ hβ''
    (Function.uncurry u) v hUμ.aestronglyMeasurable hUConv G
    (fun n z => GKEK.gradP (v n) z) hGμ hGradConv aχ haχTop
  have hDissipationInt : Integrable dissipation μ := by
    simpa [dissipation, aχ] using hDissipation.1
  have hDissipationL1 : Tendsto
      (fun n => eLpNorm (dissipationN n - dissipation) 1 μ) atTop (𝓝 0) := by
    simpa [dissipation, dissipationN, aχ] using hDissipation.2
  have hSource := lionsLocalChainBetaSourceL1 μ β hβ hβ'0 hβ''
    (Function.uncurry u) v hUμ hUConv r b hrμ hBConv aχ haχTop
  have hSourceInt : Integrable source μ := by
    simpa [source, aχ] using hSource.1
  have hSourceL1 : Tendsto (fun n => eLpNorm (sourceN n - source) 1 μ)
      atTop (𝓝 0) := by
    simpa [source, sourceN, aχ] using hSource.2
  have hAdjointBeta := lionsLocalChainBetaValuesL1 μ β hβ hβ0 hβ'0 hβ''
    (Function.uncurry u) v hUμ hUConv (fun z => A z.2) haATop
  have hAdjointInt : Integrable adjoint μ := by
    simpa [adjoint, mul_comm] using hAdjointBeta.1
  have hAdjointL1 : Tendsto (fun n => eLpNorm (adjointN n - adjoint) 1 μ)
      atTop (𝓝 0) := by
    simpa [adjoint, adjointN, mul_comm] using hAdjointBeta.2
  have hForce := lionsLocalChainForceL1 hd U ε T hε hT hLip hU0 u G
    hu hG hGmem φ hφ δ hδ β hβ hβ'0 hβ'' χ hχ v hSlice
  have hForceL1 : Tendsto (fun n => eLpNorm (Fₙ n) 1 (μt.prod volume))
      atTop (𝓝 0) := by
    simpa [Fₙ, μt] using hForce
  have hAdjointPrefix := kineticLocalChainRuleFullStripPrefixLimit ν T hT.le
    adjoint adjointN hAdjointInt hAdjointL1
  have hSourcePrefix := kineticLocalChainRuleFullStripPrefixLimit ν T hT.le
    source sourceN hSourceInt hSourceL1
  have hDissipationPrefix := kineticLocalChainRuleFullStripPrefixLimit ν T hT.le
    dissipation dissipationN hDissipationInt hDissipationL1
  have hForceZero : Integrable (fun _ : ℝ × Phase d => (0 : ℝ))
      ((volume.restrict (Ioo 0 T)).prod volume) := by
    simp
  have hForceL1' : Tendsto
      (fun n => eLpNorm
        (Fₙ n - (fun _ : ℝ × Phase d => (0 : ℝ))) 1 (μt.prod volume))
      atTop (𝓝 0) := by
    have hDiff (n : ℕ) :
        Fₙ n - (fun _ : ℝ × Phase d => (0 : ℝ)) = Fₙ n := by
      funext z
      simp
    simpa only [hDiff] using hForceL1
  have hForcePrefix := kineticLocalChainRuleFullStripPrefixLimit
    (volume : Measure (Phase d)) T hT.le (fun _ : ℝ × Phase d => (0 : ℝ)) Fₙ
      hForceZero (by simpa [μt] using hForceL1')
  refine ⟨P, ?_, ?_, ?_⟩
  · dsimp [P]
    exact (hAdjointPrefix.2.1.add hSourcePrefix.2.1).sub
      (continuousOn_const.mul hDissipationPrefix.2.1) |>.sub hForcePrefix.2.1
  · filter_upwards [hAdjointPrefix.1, hSourcePrefix.1,
      hDissipationPrefix.1, hForcePrefix.1] with n hA hS hD hF
    exact ((hA.add hS).sub (continuousOn_const.mul hD)).sub hF
  · intro t ht
    have hA := hAdjointPrefix.2.2 t ht
    have hS := hSourcePrefix.2.2 t ht
    have hD := hDissipationPrefix.2.2 t ht
    have hF := hForcePrefix.2.2 t ht
    have hDscaled : Tendsto
        (fun n => (γ * ε) * (∫ a in Ioo 0 t,
          ∫ x, dissipationN n (a, x) ∂ν ∂volume)) atTop
        (𝓝 ((γ * ε) * (∫ a in Ioo 0 t,
          ∫ x, dissipation (a, x) ∂ν ∂volume))) := by
      exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => γ * ε) atTop (𝓝 (γ * ε))).mul hD
    have hMain := ((hA.add hS).sub hDscaled).sub hF
    exact hMain

end GKEK.Internal.Cauchy
