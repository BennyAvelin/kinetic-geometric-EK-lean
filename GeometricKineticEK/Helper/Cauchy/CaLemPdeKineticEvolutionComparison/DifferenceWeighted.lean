/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.ParabolicOperatorBounds
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.ProductDensity

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weighted difference inequality for kinetic comparison
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Cauchy

private theorem comparisonDifferenceWeightedAEBound {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] {μ : Measure α} (f : α → ℝ)
    (hf : MemLp f ⊤ μ) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ (eLpNorm f ⊤ μ).toReal := by
  have htop : eLpNorm f ⊤ μ = eLpNormEssSup f μ :=
    eLpNorm_exponent_top hf.aestronglyMeasurable
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  have hx' := ENNReal.toReal_mono (ne_of_lt (by rw [← htop]; exact hf.eLpNorm_lt_top)) hx
  rw [← htop] at hx'
  simpa using hx'

private theorem comparisonDifferenceWeightedIntegrableOnCompact
    {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    (ν μ : Measure α) [IsLocallyFiniteMeasure μ] (hμν : μ ≪ ν)
    (D K : Set α) (hK : IsCompact K) (hKD : K ⊆ D) (f : α → ℝ)
    (hf : MemLp f ⊤ (ν.restrict D)) : Integrable f (μ.restrict K) := by
  have hfK : MemLp f ⊤ (ν.restrict K) :=
    hf.mono_measure (Measure.restrict_mono_set ν hKD)
  have hfbound := comparisonDifferenceWeightedAEBound f hfK
  have hbound : ∀ᵐ x ∂(μ.restrict K),
      ‖f x‖ ≤ (eLpNorm f ⊤ (ν.restrict K)).toReal :=
    (hμν.restrict K).ae_le hfbound
  have hmeas : AEStronglyMeasurable f (μ.restrict K) :=
    hfK.aestronglyMeasurable.mono_ac (hμν.restrict K)
  exact IntegrableOn.of_bound hK.measure_lt_top hmeas _ hbound

private theorem comparisonDifferenceWeightedBoundedProduct
    {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    (D K : Set α) (μ : Measure α)
    (a b : α → ℝ) (ha : IntegrableOn a K (μ.restrict D))
    (C : ℝ) (hb : ∀ᵐ x ∂((μ.restrict D).restrict K), ‖b x‖ ≤ C)
    (hbm : AEStronglyMeasurable b ((μ.restrict D).restrict K))
    (hbs : tsupport b ⊆ K) : Integrable (fun x => a x * b x) (μ.restrict D) := by
  have hmul : IntegrableOn (fun x => a x * b x) K (μ.restrict D) :=
    ha.mul_bdd hbm hb
  have hsupport : Function.support (fun x => a x * b x) ⊆ K :=
    (subset_tsupport _).trans (tsupport_mul_subset_right.trans hbs)
  exact (integrableOn_iff_integrable_of_support_subset hsupport).mp hmul

private theorem comparisonDifferenceWeightedIteratedAdd {d : ℕ} (T : ℝ)
    (ν : Measure (Phase d)) [SFinite ν] (F H : ℝ × Phase d → ℝ)
    (hF : Integrable (fun z => F z) ((volume.restrict (Ioo 0 T)).prod ν))
    (hH : Integrable (fun z => H z) ((volume.restrict (Ioo 0 T)).prod ν)) :
    (∫ t in Ioo 0 T, ∫ x, F (t, x) + H (t, x) ∂ν ∂volume) =
      (∫ z in Ioo 0 T ×ˢ (Set.univ : Set (Phase d)), F z ∂(volume.prod ν)) +
        ∫ z in Ioo 0 T ×ˢ (Set.univ : Set (Phase d)), H z ∂(volume.prod ν) := by
  let D : Set (ℝ × Phase d) := Ioo 0 T ×ˢ Set.univ
  have hprod : (volume.restrict (Ioo 0 T)).prod ν = (volume.prod ν).restrict D := by
    simpa [D] using (Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := ν) (Ioo 0 T))
  have hF' : Integrable F ((volume.prod ν).restrict D) := by rw [← hprod]; exact hF
  have hH' : Integrable H ((volume.prod ν).restrict D) := by rw [← hprod]; exact hH
  calc
    _ = ∫ z, F z + H z ∂((volume.restrict (Ioo 0 T)).prod ν) :=
      (integral_prod (fun z => F z + H z) (hF.add hH)).symm
    _ = ∫ z in D, F z + H z ∂(volume.prod ν) := by rw [hprod]
    _ = _ := by rw [integral_add hF' hH']

private theorem comparisonDifferenceWeightedIterated {d : ℕ} (T : ℝ)
    (ν : Measure (Phase d)) [SFinite ν] (F : ℝ × Phase d → ℝ)
    (hF : Integrable F ((volume.restrict (Ioo 0 T)).prod ν)) :
    (∫ t in Ioo 0 T, ∫ x, F (t, x) ∂ν ∂volume) =
      ∫ z in Ioo 0 T ×ˢ (Set.univ : Set (Phase d)), F z ∂(volume.prod ν) := by
  let D : Set (ℝ × Phase d) := Ioo 0 T ×ˢ Set.univ
  have hprod : (volume.restrict (Ioo 0 T)).prod ν = (volume.prod ν).restrict D := by
    simpa [D] using (Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := ν) (Ioo 0 T))
  calc
    _ = ∫ z, F z ∂((volume.restrict (Ioo 0 T)).prod ν) := (integral_prod F hF).symm
    _ = ∫ z in D, F z ∂(volume.prod ν) := by rw [hprod]

/-- The comparison step in the proof of Lemma (ca:lem:pde-kinetic-evolution): subtracting the two
weighted weak inequalities gives the weighted inequality for their difference, with the common
zeroth-order term absorbed into its. -/
theorem comparisonDifferenceWeighted {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (T : ℝ) (_hT : 0 < T)
    (g₁ g₂ : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u₁ u₂ : ℝ → Phase d → ℝ)
    (hu₁ : EssentiallyBoundedOn volume (Icc 0 T ×ˢ Set.univ)
      (Function.uncurry u₁))
    (hu₂ : EssentiallyBoundedOn volume (Icc 0 T ×ˢ Set.univ)
      (Function.uncurry u₂))
    (hg₁ : EssentiallyBoundedOn volume
      (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) g₁)
    (hg₂ : EssentiallyBoundedOn volume
      (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) g₂)
    (hκ : EssentiallyBoundedOn volume Set.univ κ)
    (hpair : ∀ ψ : ℝ × Phase d → ℝ, IsSmoothCompactTimePhaseTest ψ →
      tsupport ψ ⊆ (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) →
      (∀ z, 0 ≤ ψ z) →
      (∫ t in Ioo 0 T, ∫ x, u₁ t x *
        (-dT ψ (t, x) - adjOp U γ ε ψ (t, x) + κ x * ψ (t, x))
        ∂gibbs U ε ∂volume) -
      (∫ t in Ioo 0 T, ∫ x, u₂ t x *
        (-dT ψ (t, x) - adjOp U γ ε ψ (t, x) + κ x * ψ (t, x))
        ∂gibbs U ε ∂volume) ≤
      (∫ t in Ioo 0 T, ∫ x, g₁ (t, x) * ψ (t, x) ∂gibbs U ε ∂volume) -
      (∫ t in Ioo 0 T, ∫ x, g₂ (t, x) * ψ (t, x) ∂gibbs U ε ∂volume)) :
    let D := Ioo 0 T ×ˢ (Set.univ : Set (Phase d))
    let w := fun z : ℝ × Phase d => u₁ z.1 z.2 - u₂ z.1 z.2
    let r := fun z : ℝ × Phase d => g₁ z - g₂ z - κ z.2 * w z
    EssentiallyBoundedOn volume D w ∧ EssentiallyBoundedOn volume D r ∧
      (∀ ψ : ℝ × Phase d → ℝ, IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D →
        (∀ z, 0 ≤ ψ z) →
        GibbsWeightedParabolicTestPairing .forward D U γ ε w ψ ≤
          ∫ z in D, r z * ψ z ∂(volume.prod (gibbs U ε))) := by
  classical
  let D : Set (ℝ × Phase d) := Ioo 0 T ×ˢ (Set.univ : Set (Phase d))
  let S : Set (ℝ × Phase d) := Icc 0 T ×ˢ (Set.univ : Set (Phase d))
  let w : ℝ × Phase d → ℝ := fun z => u₁ z.1 z.2 - u₂ z.1 z.2
  let r : ℝ × Phase d → ℝ := fun z => g₁ z - g₂ z - κ z.2 * w z
  change EssentiallyBoundedOn volume D w ∧ EssentiallyBoundedOn volume D r ∧ _
  have hDS : D ⊆ S := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨Ioo_subset_Icc_self ht, Set.mem_univ _⟩
  change MemLp (Function.uncurry u₁) ⊤ (volume.restrict S) at hu₁
  change MemLp (Function.uncurry u₂) ⊤ (volume.restrict S) at hu₂
  change MemLp g₁ ⊤ (volume.restrict D) at hg₁
  change MemLp g₂ ⊤ (volume.restrict D) at hg₂
  have hκmem : MemLp κ ⊤ volume := by
    simpa [EssentiallyBoundedOn, Measure.restrict_univ] using hκ
  have hu₁D : MemLp (Function.uncurry u₁) ⊤ (volume.restrict D) :=
    hu₁.mono_measure (Measure.restrict_mono_set volume hDS)
  have hu₂D : MemLp (Function.uncurry u₂) ⊤ (volume.restrict D) :=
    hu₂.mono_measure (Measure.restrict_mono_set volume hDS)
  have hκD : MemLp (fun z : ℝ × Phase d => κ z.2) ⊤ (volume.restrict D) := by
    have hDprod : volume.restrict D = (volume.restrict (Ioo 0 T)).prod volume := by
      rw [Measure.volume_eq_prod ℝ (Phase d)]
      simpa [D] using
        (Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume) (Ioo 0 T)).symm
    let μt : Measure ℝ := volume.restrict (Ioo 0 T)
    have hsnd : QuasiMeasurePreserving (Prod.snd : ℝ × Phase d → Phase d)
        (μt.prod (volume : Measure (Phase d))) (volume : Measure (Phase d)) :=
      Measure.quasiMeasurePreserving_snd
    have hbound := comparisonDifferenceWeightedAEBound κ hκmem
    have hboundD : ∀ᵐ z ∂(μt.prod volume), ‖κ z.2‖ ≤
        (eLpNorm κ ⊤ volume).toReal := by
      simpa [μt] using hsnd.ae hbound
    have hstrongD : AEStronglyMeasurable (fun z : ℝ × Phase d => κ z.2)
        (μt.prod volume) := by
      exact hκmem.aestronglyMeasurable.comp_quasiMeasurePreserving hsnd
    have hmemD := memLp_top_of_bound hstrongD (eLpNorm κ ⊤ volume).toReal hboundD
    rw [hDprod]
    simpa [μt] using hmemD
  have hwD : MemLp w ⊤ (volume.restrict D) := by
    exact hu₁D.sub hu₂D
  have hkW : MemLp (fun z : ℝ × Phase d => κ z.2 * w z) ⊤
      (volume.restrict D) := by
    exact hκD.mul hwD
  have hrD : MemLp r ⊤ (volume.restrict D) := by
    change MemLp (fun z => g₁ z - g₂ z - κ z.2 * w z) ⊤ (volume.restrict D)
    exact (hg₁.sub hg₂).sub hkW
  have hdencont : Continuous (fun x : Phase d => gibbsDensity U ε x) := by
    have hq : Continuous (fun x : Phase d => x.q) := by
      change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
      exact continuous_fst.comp
        (WithLp.prod_continuous_ofLp (2 : ℝ≥0∞) (Pos d) (Pos d))
    have hp : Continuous (fun x : Phase d => x.p) := by
      change Continuous (fun x : Phase d => (WithLp.ofLp x).2)
      exact continuous_snd.comp
        (WithLp.prod_continuous_ofLp (2 : ℝ≥0∞) (Pos d) (Pos d))
    have hham : Continuous (ham U) := by
      unfold ham
      exact (hLip.continuous.comp hq).add
        (((continuous_norm.comp hp).pow 2).div_const 2)
    unfold gibbsDensity
    exact Real.continuous_exp.comp ((continuous_neg.comp hham).div_const ε)
  have comparisonDifferenceWeightedGibbsLocallyFiniteMeasure :
      IsLocallyFiniteMeasure (gibbs U ε) := by
    rw [gibbs]
    exact IsLocallyFiniteMeasure.withDensity_ofReal hdencont
  have comparisonDifferenceWeightedProductLocallyFiniteMeasure :
      IsLocallyFiniteMeasure ((volume : Measure ℝ).prod (gibbs U ε)) := by
    exact @Measure.prod.instIsLocallyFiniteMeasure ℝ (Phase d)
      inferInstance inferInstance _ (volume : Measure ℝ) inferInstance _ (gibbs U ε)
      comparisonDifferenceWeightedGibbsLocallyFiniteMeasure
  have hGibbsAC : gibbs U ε ≪ (volume : Measure (Phase d)) := by
    rw [gibbs]
    exact withDensity_absolutelyContinuous (volume : Measure (Phase d)) _
  have hProductAC : (volume : Measure ℝ).prod (gibbs U ε) ≪
      (volume : Measure (ℝ × Phase d)) := by
    have h := Measure.AbsolutelyContinuous.prod
      (Measure.AbsolutelyContinuous.refl (volume : Measure ℝ)) hGibbsAC
    simpa only [Measure.volume_eq_prod ℝ (Phase d)] using h
  have comparisonDifferenceWeightedGibbsSigmaFinite : SFinite (gibbs U ε) := by
    rw [gibbs]
    infer_instance
  let μG : Measure (ℝ × Phase d) := volume.prod (gibbs U ε)
  have hboundW : EssentiallyBoundedOn volume D w := by
    change MemLp w ⊤ (volume.restrict D)
    exact hwD
  have hboundR : EssentiallyBoundedOn volume D r := by
    change MemLp r ⊤ (volume.restrict D)
    exact hrD
  refine ⟨hboundW, hboundR, ?_⟩
  intro ψ hψ hψD hψ0
  let Kψ : Set (ℝ × Phase d) := tsupport ψ
  have hKψ : IsCompact Kψ := hψ.2
  have hKψD : Kψ ⊆ D := hψD
  have hLipAll : LocallyLipschitzOn (Set.univ : Set (Pos d)) U := by
    simpa [LocallyLipschitzOn, LocallyLipschitz] using hLip
  have hLipD : LocallyLipschitzOn (Phase.q '' Prod.snd '' D) U :=
    hLipAll.mono (Set.subset_univ _)
  obtain ⟨hGmeas, _hOmeas, hGsupport, _hOsupport, C, _hC, hGbounds⟩ :=
    weightedTestsEquivalenceParabolicOperatorData U γ ε hγ hε D
      (isOpen_Ioo.prod isOpen_univ)
      hLipD .forward ψ hψ hψD
  have hU₁K : Integrable (Function.uncurry u₁) (μG.restrict Kψ) :=
    @comparisonDifferenceWeightedIntegrableOnCompact (ℝ × Phase d) _ _ volume μG
      comparisonDifferenceWeightedProductLocallyFiniteMeasure hProductAC D Kψ hKψ hKψD
      (Function.uncurry u₁) hu₁D
  have hU₂K : Integrable (Function.uncurry u₂) (μG.restrict Kψ) :=
    @comparisonDifferenceWeightedIntegrableOnCompact (ℝ × Phase d) _ _ volume μG
      comparisonDifferenceWeightedProductLocallyFiniteMeasure hProductAC D Kψ hKψ hKψD
      (Function.uncurry u₂) hu₂D
  have hG₁K : Integrable g₁ (μG.restrict Kψ) :=
    @comparisonDifferenceWeightedIntegrableOnCompact (ℝ × Phase d) _ _ volume μG
      comparisonDifferenceWeightedProductLocallyFiniteMeasure hProductAC D Kψ hKψ hKψD
      g₁ hg₁
  have hG₂K : Integrable g₂ (μG.restrict Kψ) :=
    @comparisonDifferenceWeightedIntegrableOnCompact (ℝ × Phase d) _ _ volume μG
      comparisonDifferenceWeightedProductLocallyFiniteMeasure hProductAC D Kψ hKψ hKψD
      g₂ hg₂
  have hκU₁D : MemLp (fun z : ℝ × Phase d => κ z.2 * Function.uncurry u₁ z) ⊤
      (volume.restrict D) := hκD.mul hu₁D
  have hκU₂D : MemLp (fun z : ℝ × Phase d => κ z.2 * Function.uncurry u₂ z) ⊤
      (volume.restrict D) := hκD.mul hu₂D
  have hκU₁K : Integrable (fun z : ℝ × Phase d => κ z.2 * Function.uncurry u₁ z)
      (μG.restrict Kψ) :=
    @comparisonDifferenceWeightedIntegrableOnCompact (ℝ × Phase d) _ _ volume μG
      comparisonDifferenceWeightedProductLocallyFiniteMeasure hProductAC D Kψ hKψ hKψD
      (fun z => κ z.2 * Function.uncurry u₁ z) hκU₁D
  have hκU₂K : Integrable (fun z : ℝ × Phase d => κ z.2 * Function.uncurry u₂ z)
      (μG.restrict Kψ) :=
    @comparisonDifferenceWeightedIntegrableOnCompact (ℝ × Phase d) _ _ volume μG
      comparisonDifferenceWeightedProductLocallyFiniteMeasure hProductAC D Kψ hKψ hKψD
      (fun z => κ z.2 * Function.uncurry u₂ z) hκU₂D
  have hrK : Integrable r (μG.restrict Kψ) :=
    @comparisonDifferenceWeightedIntegrableOnCompact (ℝ × Phase d) _ _ volume μG
      comparisonDifferenceWeightedProductLocallyFiniteMeasure hProductAC D Kψ hKψ hKψD
      r hrD
  obtain ⟨Cψ, hψbound⟩ := hψ.1.continuous.bounded_above_of_compact_support hψ.2
  have hψmeas : AEStronglyMeasurable ψ ((μG.restrict D).restrict Kψ) :=
    hψ.1.continuous.aestronglyMeasurable
  have hψboundG : ∀ᵐ z ∂((μG.restrict D).restrict Kψ), ‖ψ z‖ ≤ Cψ :=
    Filter.Eventually.of_forall hψbound
  have hGboundProd : ∀ᵐ z ∂(volume.prod volume).restrict Kψ,
      ‖-dT ψ z - adjOp U γ ε ψ z‖ ≤ C := by
    filter_upwards [hGbounds] with z hz
    simpa [gibbsAdjointTestOperator] using hz.1
  have hGboundV : ∀ᵐ z ∂(volume.restrict Kψ),
      ‖-dT ψ z - adjOp U γ ε ψ z‖ ≤ C := by
    simpa only [← Measure.volume_eq_prod ℝ (Phase d)] using hGboundProd
  have hGboundG : ∀ᵐ z ∂((μG.restrict D).restrict Kψ),
      ‖-dT ψ z - adjOp U γ ε ψ z‖ ≤ C := by
    rw [Measure.restrict_restrict_of_subset hKψD]
    exact (hProductAC.restrict Kψ).ae_le hGboundV
  have hGsmG : AEStronglyMeasurable
      (fun z : ℝ × Phase d => -dT ψ z - adjOp U γ ε ψ z)
      ((μG.restrict D).restrict Kψ) := by
    rw [Measure.restrict_restrict_of_subset hKψD]
    exact hGmeas.aestronglyMeasurable.mono_ac (hProductAC.restrict Kψ)
  have hU₁On : IntegrableOn (Function.uncurry u₁) Kψ (μG.restrict D) := by
    change Integrable (Function.uncurry u₁) ((μG.restrict D).restrict Kψ)
    rw [Measure.restrict_restrict_of_subset hKψD]
    exact hU₁K
  have hU₂On : IntegrableOn (Function.uncurry u₂) Kψ (μG.restrict D) := by
    change Integrable (Function.uncurry u₂) ((μG.restrict D).restrict Kψ)
    rw [Measure.restrict_restrict_of_subset hKψD]
    exact hU₂K
  have hκU₁On : IntegrableOn
      (fun z : ℝ × Phase d => κ z.2 * Function.uncurry u₁ z) Kψ (μG.restrict D) := by
    change Integrable (fun z => κ z.2 * Function.uncurry u₁ z)
      ((μG.restrict D).restrict Kψ)
    rw [Measure.restrict_restrict_of_subset hKψD]
    exact hκU₁K
  have hκU₂On : IntegrableOn
      (fun z : ℝ × Phase d => κ z.2 * Function.uncurry u₂ z) Kψ (μG.restrict D) := by
    change Integrable (fun z => κ z.2 * Function.uncurry u₂ z)
      ((μG.restrict D).restrict Kψ)
    rw [Measure.restrict_restrict_of_subset hKψD]
    exact hκU₂K
  have hG₁On : IntegrableOn g₁ Kψ (μG.restrict D) := by
    change Integrable g₁ ((μG.restrict D).restrict Kψ)
    rw [Measure.restrict_restrict_of_subset hKψD]
    exact hG₁K
  have hG₂On : IntegrableOn g₂ Kψ (μG.restrict D) := by
    change Integrable g₂ ((μG.restrict D).restrict Kψ)
    rw [Measure.restrict_restrict_of_subset hKψD]
    exact hG₂K
  have hrOn : IntegrableOn r Kψ (μG.restrict D) := by
    change Integrable r ((μG.restrict D).restrict Kψ)
    rw [Measure.restrict_restrict_of_subset hKψD]
    exact hrK
  have hF₁ : Integrable
      (fun z : ℝ × Phase d => Function.uncurry u₁ z *
        (-dT ψ z - adjOp U γ ε ψ z)) (μG.restrict D) :=
    comparisonDifferenceWeightedBoundedProduct D Kψ μG (Function.uncurry u₁)
      (fun z => -dT ψ z - adjOp U γ ε ψ z) hU₁On C hGboundG hGsmG hGsupport
  have hF₂ : Integrable
      (fun z : ℝ × Phase d => Function.uncurry u₂ z *
        (-dT ψ z - adjOp U γ ε ψ z)) (μG.restrict D) :=
    comparisonDifferenceWeightedBoundedProduct D Kψ μG (Function.uncurry u₂)
      (fun z => -dT ψ z - adjOp U γ ε ψ z) hU₂On C hGboundG hGsmG hGsupport
  have hH₁ : Integrable
      (fun z : ℝ × Phase d =>
        (κ z.2 * Function.uncurry u₁ z) * ψ z) (μG.restrict D) :=
    comparisonDifferenceWeightedBoundedProduct D Kψ μG
      (fun z => κ z.2 * Function.uncurry u₁ z) ψ hκU₁On Cψ hψboundG hψmeas
      (by simp [Kψ])
  have hH₂ : Integrable
      (fun z : ℝ × Phase d =>
        (κ z.2 * Function.uncurry u₂ z) * ψ z) (μG.restrict D) :=
    comparisonDifferenceWeightedBoundedProduct D Kψ μG
      (fun z => κ z.2 * Function.uncurry u₂ z) ψ hκU₂On Cψ hψboundG hψmeas
      (by simp [Kψ])
  have hC₁ : Integrable (fun z : ℝ × Phase d => g₁ z * ψ z) (μG.restrict D) :=
    comparisonDifferenceWeightedBoundedProduct D Kψ μG g₁ ψ hG₁On Cψ hψboundG hψmeas
      (by simp [Kψ])
  have hC₂ : Integrable (fun z : ℝ × Phase d => g₂ z * ψ z) (μG.restrict D) :=
    comparisonDifferenceWeightedBoundedProduct D Kψ μG g₂ ψ hG₂On Cψ hψboundG hψmeas
      (by simp [Kψ])
  have hR : Integrable (fun z : ℝ × Phase d => r z * ψ z) (μG.restrict D) :=
    comparisonDifferenceWeightedBoundedProduct D Kψ μG r ψ hrOn Cψ hψboundG hψmeas
      (by simp [Kψ])
  have hprodG : (volume.restrict (Ioo 0 T)).prod (gibbs U ε) = μG.restrict D := by
    simpa [μG, D] using @Measure.restrict_prod_eq_prod_univ ℝ (Phase d)
      _ _ (volume : Measure ℝ) (gibbs U ε)
      comparisonDifferenceWeightedGibbsSigmaFinite inferInstance (Ioo 0 T)
  have hF₁' : Integrable
      (fun z : ℝ × Phase d => Function.uncurry u₁ z *
        (-dT ψ z - adjOp U γ ε ψ z))
      ((volume.restrict (Ioo 0 T)).prod (gibbs U ε)) := by rw [hprodG]; exact hF₁
  have hF₂' : Integrable
      (fun z : ℝ × Phase d => Function.uncurry u₂ z *
        (-dT ψ z - adjOp U γ ε ψ z))
      ((volume.restrict (Ioo 0 T)).prod (gibbs U ε)) := by rw [hprodG]; exact hF₂
  have hH₁' : Integrable
      (fun z : ℝ × Phase d => (κ z.2 * Function.uncurry u₁ z) * ψ z)
      ((volume.restrict (Ioo 0 T)).prod (gibbs U ε)) := by rw [hprodG]; exact hH₁
  have hH₂' : Integrable
      (fun z : ℝ × Phase d => (κ z.2 * Function.uncurry u₂ z) * ψ z)
      ((volume.restrict (Ioo 0 T)).prod (gibbs U ε)) := by rw [hprodG]; exact hH₂
  have hC₁' : Integrable (fun z : ℝ × Phase d => g₁ z * ψ z)
      ((volume.restrict (Ioo 0 T)).prod (gibbs U ε)) := by rw [hprodG]; exact hC₁
  have hC₂' : Integrable (fun z : ℝ × Phase d => g₂ z * ψ z)
      ((volume.restrict (Ioo 0 T)).prod (gibbs U ε)) := by rw [hprodG]; exact hC₂
  have hmain₁ :
      (∫ t in Ioo 0 T, ∫ x, u₁ t x *
        (-dT ψ (t, x) - adjOp U γ ε ψ (t, x) + κ x * ψ (t, x))
        ∂gibbs U ε ∂volume) =
        (∫ z in D, Function.uncurry u₁ z *
          (-dT ψ z - adjOp U γ ε ψ z) ∂μG) +
        ∫ z in D, (κ z.2 * Function.uncurry u₁ z) * ψ z ∂μG := by
    have hpoint : ∀ t x,
        u₁ t x * (-dT ψ (t, x) - adjOp U γ ε ψ (t, x) + κ x * ψ (t, x)) =
          Function.uncurry u₁ (t, x) *
            (-dT ψ (t, x) - adjOp U γ ε ψ (t, x)) +
              (κ x * Function.uncurry u₁ (t, x)) * ψ (t, x) := by
      intro t x
      dsimp [Function.uncurry]
      ring
    calc
      _ = ∫ t in Ioo 0 T, ∫ x,
          Function.uncurry u₁ (t, x) * (-dT ψ (t, x) - adjOp U γ ε ψ (t, x)) +
            (κ x * Function.uncurry u₁ (t, x)) * ψ (t, x)
          ∂gibbs U ε ∂volume := by
        congr 1
        funext t
        apply integral_congr_ae
        filter_upwards with x
        exact hpoint t x
      _ = _ := by
        simpa [D, μG] using @comparisonDifferenceWeightedIteratedAdd d T (gibbs U ε)
          comparisonDifferenceWeightedGibbsSigmaFinite
          (fun z => Function.uncurry u₁ z * (-dT ψ z - adjOp U γ ε ψ z))
          (fun z => (κ z.2 * Function.uncurry u₁ z) * ψ z) hF₁' hH₁'
  have hmain₂ :
      (∫ t in Ioo 0 T, ∫ x, u₂ t x *
        (-dT ψ (t, x) - adjOp U γ ε ψ (t, x) + κ x * ψ (t, x))
        ∂gibbs U ε ∂volume) =
        (∫ z in D, Function.uncurry u₂ z *
          (-dT ψ z - adjOp U γ ε ψ z) ∂μG) +
        ∫ z in D, (κ z.2 * Function.uncurry u₂ z) * ψ z ∂μG := by
    have hpoint : ∀ t x,
        u₂ t x * (-dT ψ (t, x) - adjOp U γ ε ψ (t, x) + κ x * ψ (t, x)) =
          Function.uncurry u₂ (t, x) *
            (-dT ψ (t, x) - adjOp U γ ε ψ (t, x)) +
              (κ x * Function.uncurry u₂ (t, x)) * ψ (t, x) := by
      intro t x
      dsimp [Function.uncurry]
      ring
    calc
      _ = ∫ t in Ioo 0 T, ∫ x,
          Function.uncurry u₂ (t, x) * (-dT ψ (t, x) - adjOp U γ ε ψ (t, x)) +
            (κ x * Function.uncurry u₂ (t, x)) * ψ (t, x)
          ∂gibbs U ε ∂volume := by
        congr 1
        funext t
        apply integral_congr_ae
        filter_upwards with x
        exact hpoint t x
      _ = _ := by
        simpa [D, μG] using @comparisonDifferenceWeightedIteratedAdd d T (gibbs U ε)
          comparisonDifferenceWeightedGibbsSigmaFinite
          (fun z => Function.uncurry u₂ z * (-dT ψ z - adjOp U γ ε ψ z))
          (fun z => (κ z.2 * Function.uncurry u₂ z) * ψ z) hF₂' hH₂'
  have hsource₁ :
      (∫ t in Ioo 0 T, ∫ x, g₁ (t, x) * ψ (t, x) ∂gibbs U ε ∂volume) =
        ∫ z in D, g₁ z * ψ z ∂μG := by
    simpa [D, μG] using @comparisonDifferenceWeightedIterated d T (gibbs U ε)
      comparisonDifferenceWeightedGibbsSigmaFinite
      (fun z => g₁ z * ψ z) hC₁'
  have hsource₂ :
      (∫ t in Ioo 0 T, ∫ x, g₂ (t, x) * ψ (t, x) ∂gibbs U ε ∂volume) =
        ∫ z in D, g₂ z * ψ z ∂μG := by
    simpa [D, μG] using @comparisonDifferenceWeightedIterated d T (gibbs U ε)
      comparisonDifferenceWeightedGibbsSigmaFinite
      (fun z => g₂ z * ψ z) hC₂'
  have hpairProduct :
      ((∫ z in D, Function.uncurry u₁ z *
          (-dT ψ z - adjOp U γ ε ψ z) ∂μG) +
        ∫ z in D, (κ z.2 * Function.uncurry u₁ z) * ψ z ∂μG) -
      ((∫ z in D, Function.uncurry u₂ z *
          (-dT ψ z - adjOp U γ ε ψ z) ∂μG) +
        ∫ z in D, (κ z.2 * Function.uncurry u₂ z) * ψ z ∂μG) ≤
      (∫ z in D, g₁ z * ψ z ∂μG) - ∫ z in D, g₂ z * ψ z ∂μG := by
    rw [← hmain₁, ← hmain₂, ← hsource₁, ← hsource₂]
    exact hpair ψ hψ hψD hψ0
  let F₁ : ℝ × Phase d → ℝ := fun z =>
    Function.uncurry u₁ z * (-dT ψ z - adjOp U γ ε ψ z)
  let F₂ : ℝ × Phase d → ℝ := fun z =>
    Function.uncurry u₂ z * (-dT ψ z - adjOp U γ ε ψ z)
  let H₁ : ℝ × Phase d → ℝ := fun z => (κ z.2 * Function.uncurry u₁ z) * ψ z
  let H₂ : ℝ × Phase d → ℝ := fun z => (κ z.2 * Function.uncurry u₂ z) * ψ z
  let C₁ : ℝ × Phase d → ℝ := fun z => g₁ z * ψ z
  let C₂ : ℝ × Phase d → ℝ := fun z => g₂ z * ψ z
  have hF₁I : Integrable F₁ (μG.restrict D) := hF₁
  have hF₂I : Integrable F₂ (μG.restrict D) := hF₂
  have hH₁I : Integrable H₁ (μG.restrict D) := hH₁
  have hH₂I : Integrable H₂ (μG.restrict D) := hH₂
  have hC₁I : Integrable C₁ (μG.restrict D) := hC₁
  have hC₂I : Integrable C₂ (μG.restrict D) := hC₂
  have hRint : Integrable (fun z : ℝ × Phase d => r z * ψ z) (μG.restrict D) := hR
  have hleft :
      GibbsWeightedParabolicTestPairing .forward D U γ ε w ψ =
        (∫ z in D, F₁ z ∂μG) - ∫ z in D, F₂ z ∂μG := by
    simp only [GibbsWeightedParabolicTestPairing, μG]
    calc
      _ = ∫ z in D, F₁ z - F₂ z ∂μG := by
        apply integral_congr_ae
        filter_upwards with z
        simp [F₁, F₂, w, Function.uncurry, gibbsAdjointTestOperator]
        ring
      _ = _ := integral_sub hF₁I hF₂I
  have hright :
      (∫ z in D, r z * ψ z ∂μG) =
        ((∫ z in D, C₁ z ∂μG) - ∫ z in D, C₂ z ∂μG) -
          ((∫ z in D, H₁ z ∂μG) - ∫ z in D, H₂ z ∂μG) := by
    have hCdiff : Integrable (fun z => C₁ z - C₂ z) (μG.restrict D) := hC₁I.sub hC₂I
    have hHdiff : Integrable (fun z => H₁ z - H₂ z) (μG.restrict D) := hH₁I.sub hH₂I
    have hpoint : ∀ z ∈ D, r z * ψ z = (C₁ z - C₂ z) - (H₁ z - H₂ z) := by
      intro z hz
      simp [C₁, C₂, H₁, H₂, r, w, Function.uncurry]
      ring
    calc
      _ = ∫ z in D, (C₁ z - C₂ z) - (H₁ z - H₂ z) ∂μG := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod (by simp))] with z hz
        exact hpoint z hz
      _ = _ := by
        rw [integral_sub hCdiff hHdiff, integral_sub hC₁I hC₂I,
          integral_sub hH₁I hH₂I]
  have hpairRearranged :
      (∫ z in D, F₁ z ∂μG) - ∫ z in D, F₂ z ∂μG ≤
        ((∫ z in D, C₁ z ∂μG) - ∫ z in D, C₂ z ∂μG) -
          ((∫ z in D, H₁ z ∂μG) - ∫ z in D, H₂ z ∂μG) := by
    linarith [hpairProduct]
  rw [hleft, hright]
  exact hpairRearranged

end GKEK.Internal.Cauchy

end
