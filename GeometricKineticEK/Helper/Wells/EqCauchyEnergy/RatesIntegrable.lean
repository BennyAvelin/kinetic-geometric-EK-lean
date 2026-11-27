/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyEnergy

/-! # Integrability of the Cauchy energy rates -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Wells

-- Keep the local measure instances explicitly named.
set_option linter.style.haveILetI false in
/-- The energy and source rates are integrable on every finite time strip under the stated weighted
`L²` and coefficient bounds (a step in the proof of equation (eq:cauchy-energy)). -/
theorem cauchy_energy_rates_integrable {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (a ε T : ℝ) (hε : 0 < ε) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hg : GKEK.EssentiallyBoundedOn volume
      (Ioo 0 T ×ˢ (univ : Set (GKEK.Phase d))) g)
    (hκ : GKEK.EssentiallyBoundedOn volume univ κ)
    (hu : MemLp (Function.uncurry u) 2
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hG : MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))) :
    IntegrableOn (fun t => a * (∫ x, ‖G (t, x)‖ ^ 2 ∂GKEK.gibbs U ε) +
      ∫ x, κ x * (u t x) ^ 2 ∂GKEK.gibbs U ε) (Ioo 0 T) volume ∧
    IntegrableOn (fun t => ∫ x, g (t, x) * u t x ∂GKEK.gibbs U ε) (Ioo 0 T) volume := by
  let μ : Measure (ℝ × GKEK.Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  letI instRatesIntegrableTimeFinite : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := by
    infer_instance
  letI instRatesIntegrableGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) :=
    GKEK.Internal.Cauchy.kineticCauchyEnergyGibbsFinite U ε hε hU_lip hU_confined
  letI instRatesIntegrableStripFinite : IsFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  have hGibbsLe : GKEK.gibbs U ε ≤ (volume : Measure (GKEK.Phase d)) := by
    change volume.withDensity (fun x =>
      ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤ volume
    calc
      volume.withDensity (fun x =>
          ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤
          volume.withDensity (fun _ : GKEK.Phase d => (1 : ℝ≥0∞)) := by
        apply withDensity_mono (μ := (volume : Measure (GKEK.Phase d)))
        filter_upwards with x
        apply ENNReal.ofReal_le_one.mpr
        rw [Real.exp_le_one_iff]
        have hham : 0 ≤ GKEK.ham U x := by
          dsimp [GKEK.ham]
          exact add_nonneg (hU_nonneg x.q) (by positivity)
        have hquot : 0 ≤ GKEK.ham U x / ε := div_nonneg hham hε.le
        have hneg : -GKEK.ham U x / ε = -(GKEK.ham U x / ε) := by ring
        rw [hneg]
        linarith
      _ = volume := by
        change volume.withDensity (1 : GKEK.Phase d → ℝ≥0∞) = volume
        exact withDensity_one
  have hVolumeProd :
      (volume.restrict (Ioo 0 T)).prod (volume : Measure (GKEK.Phase d)) =
        volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    rw [Measure.restrict_prod_eq_prod_univ, Measure.volume_eq_prod]
  have hStripLe : μ ≤
      volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    calc
      μ ≤ (volume.restrict (Ioo 0 T)).prod (volume : Measure (GKEK.Phase d)) := by
        dsimp [μ]
        exact Measure.prod_mono le_rfl hGibbsLe
      _ = volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) := hVolumeProd
  have hgμTop : MemLp g (⊤ : ℝ≥0∞) μ := by
    have hgVol : MemLp g (⊤ : ℝ≥0∞)
        (volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))) := by
      simpa [GKEK.EssentiallyBoundedOn] using hg
    exact hgVol.mono_measure hStripLe
  have hgμTwo : MemLp g (2 : ℝ≥0∞) μ := hgμTop.mono_exponent (by norm_num)
  have hGTwoInt : Integrable (fun z : ℝ × GKEK.Phase d => ‖G z‖ ^ 2) μ := by
    exact (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).mp hG
  have hGradRate : Integrable
      (fun t => ∫ x, ‖G (t, x)‖ ^ 2 ∂GKEK.gibbs U ε)
      (volume.restrict (Ioo 0 T)) := by
    simpa [μ] using hGTwoInt.integral_prod_left
  have hκVol : MemLp κ (⊤ : ℝ≥0∞) volume := by
    simpa [GKEK.EssentiallyBoundedOn] using hκ
  have hκGibbs : MemLp κ (⊤ : ℝ≥0∞) (GKEK.gibbs U ε) :=
    hκVol.mono_measure hGibbsLe
  have hκμ : MemLp (fun z : ℝ × GKEK.Phase d => κ z.2) (⊤ : ℝ≥0∞) μ := by
    simpa [μ] using hκGibbs.comp_snd (volume.restrict (Ioo 0 T))
  have huSqInt : Integrable (fun z : ℝ × GKEK.Phase d => (Function.uncurry u z) ^ 2) μ :=
    hu.integrable_sq
  have huSq : MemLp (fun z : ℝ × GKEK.Phase d => (Function.uncurry u z) ^ 2)
      (1 : ℝ≥0∞) μ := memLp_one_iff_integrable.mpr huSqInt
  have hAbsRate : Integrable
      (fun t => ∫ x, κ x * (u t x) ^ 2 ∂GKEK.gibbs U ε)
      (volume.restrict (Ioo 0 T)) := by
    have hAbsPair : Integrable
        (fun z : ℝ × GKEK.Phase d => κ z.2 * (Function.uncurry u z) ^ 2) μ := by
      exact MemLp.integrable_mul hκμ huSq
    simpa [μ] using hAbsPair.integral_prod_left
  have hSourceRate : Integrable
      (fun t => ∫ x, g (t, x) * u t x ∂GKEK.gibbs U ε)
      (volume.restrict (Ioo 0 T)) := by
    have hSourcePair : Integrable
        (fun z : ℝ × GKEK.Phase d => g z * Function.uncurry u z) μ :=
      MemLp.integrable_mul hgμTwo hu
    simpa [μ] using hSourcePair.integral_prod_left
  constructor
  · change Integrable _ (volume.restrict (Ioo 0 T))
    exact (hGradRate.const_mul a).add hAbsRate
  · change Integrable _ (volume.restrict (Ioo 0 T))
    exact hSourceRate

end GKEK.Internal.Wells

end
