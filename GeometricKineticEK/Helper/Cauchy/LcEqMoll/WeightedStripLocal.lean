/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.LocalL1
public import GeometricKineticEK.Foundations.WeakSolutions
public import GeometricKineticEK.Frozen.Defs.gibbs

/-!
# Local Lebesgue integrability from weighted strip `L²`
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Cauchy

private theorem lionsWeightedStripLocalGibbsLowerOnCompact {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (K : Set (Phase d)) (hK : IsCompact K) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ K, m ≤ GKEK.gibbsDensity U ε x := by
  have hq : Continuous (fun x : Phase d => x.q) :=
    WithLp.continuous_fst 2 (Pos d) (Pos d)
  have hp : Continuous (fun x : Phase d => x.p) :=
    WithLp.continuous_snd 2 (Pos d) (Pos d)
  have hham : Continuous (GKEK.ham U) := by
    have hU : Continuous U := hLip.continuous
    unfold GKEK.ham
    have hUq : Continuous (fun x : Phase d => U x.q) := hU.comp hq
    have hkin : Continuous (fun x : Phase d => ‖x.p‖ ^ 2 / 2) :=
      ((continuous_pow 2).comp (continuous_norm.comp hp)).div_const 2
    exact hUq.add hkin
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hham.continuousOn
  let m : ℝ := Real.exp (-C / ε)
  have hm : 0 < m := by positivity
  refine ⟨m, hm, ?_⟩
  intro x hx
  dsimp [m, GKEK.gibbsDensity]
  apply Real.exp_le_exp.mpr
  apply (div_le_div_iff_of_pos_right hε).2
  have hhamx : GKEK.ham U x ≤ C := (le_abs_self _).trans (hC x hx)
  linarith

private theorem lionsWeightedStripLocalGibbsVolumeBoundOnCompact {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (K : Set (Phase d)) (hK : IsCompact K) :
    ∃ c : ℝ≥0∞, c ≠ (⊤ : ℝ≥0∞) ∧ volume.restrict K ≤ c • GKEK.gibbs U ε := by
  obtain ⟨m, hm, hρ⟩ :=
    lionsWeightedStripLocalGibbsLowerOnCompact U ε hε hLip K hK
  let ρ : Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)
  let ρm : Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (m⁻¹) * ρ x
  have hρcont : Continuous (GKEK.gibbsDensity U ε) := by
    have hham : Continuous (GKEK.ham U) := by
      have hUq : Continuous (fun x : Phase d => U x.q) :=
        hLip.continuous.comp (WithLp.continuous_fst 2 (Pos d) (Pos d))
      have hp : Continuous (fun x : Phase d => ‖x.p‖) :=
        continuous_norm.comp (WithLp.continuous_snd 2 (Pos d) (Pos d))
      have hkin : Continuous (fun x : Phase d => ‖x.p‖ ^ 2 / 2) :=
        ((continuous_pow 2).comp hp).div_const 2
      unfold GKEK.ham
      exact hUq.add hkin
    unfold GKEK.gibbsDensity
    exact Real.continuous_exp.comp ((continuous_neg.comp hham).div_const ε)
  have hρmeas : Measurable ρ := ENNReal.measurable_ofReal.comp hρcont.measurable
  have hc : ENNReal.ofReal (m⁻¹) ≠ (⊤ : ℝ≥0∞) := by simp
  have hpoint : ∀ x, K.indicator (fun _ : Phase d => (1 : ℝ≥0∞)) x ≤ ρm x := by
    intro x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      have hreal : 1 ≤ m⁻¹ * GKEK.gibbsDensity U ε x := by
        calc
          1 = m⁻¹ * m := by field_simp [ne_of_gt hm]
          _ ≤ m⁻¹ * GKEK.gibbsDensity U ε x :=
            mul_le_mul_of_nonneg_left (hρ x hx) (inv_nonneg.mpr hm.le)
      have hnonneg : 0 ≤ m⁻¹ := inv_nonneg.mpr hm.le
      change (1 : ℝ≥0∞) ≤ ENNReal.ofReal (m⁻¹) *
        ENNReal.ofReal (GKEK.gibbsDensity U ε x)
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul hnonneg]
      exact ENNReal.ofReal_le_ofReal hreal
    · simp [Set.indicator, hx, ρm, ρ]
  have hmeasure :
      volume.restrict K ≤ ENNReal.ofReal (m⁻¹) • GKEK.gibbs U ε := by
    calc
      volume.restrict K = volume.withDensity (K.indicator fun _ => (1 : ℝ≥0∞)) :=
        (MeasureTheory.withDensity_indicator_one hK.measurableSet).symm
      _ ≤ volume.withDensity ρm :=
        MeasureTheory.withDensity_mono (ae_of_all _ hpoint)
      _ = ENNReal.ofReal (m⁻¹) • GKEK.gibbs U ε := by
        change volume.withDensity (ENNReal.ofReal (m⁻¹) • ρ) = _
        rw [MeasureTheory.withDensity_smul _ hρmeas]
        simp [ρ, GKEK.gibbs, GKEK.gibbsDensity]
  exact ⟨ENNReal.ofReal (m⁻¹), hc, hmeasure⟩

set_option linter.style.haveILetI false in
private theorem lionsWeightedStripLocalMemLpOn {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (w : ℝ × Phase d → ℝ)
    (hw : MemLp w 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))) :
    GKEK.LocallyMemLpOn (volume.prod volume)
      (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) w := by
  unfold GKEK.LocallyMemLpOn
  intro C hC hCD
  let K : Set (Phase d) := Prod.snd '' C
  have hK : IsCompact K := hC.image continuous_snd
  obtain ⟨c, hc, hspace⟩ :=
    lionsWeightedStripLocalGibbsVolumeBoundOnCompact U ε hε hLip K hK
  letI instLionsWeightedStripLocalGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  letI instLionsWeightedStripLocalScaledGibbsSFinite :
      SFinite (c • GKEK.gibbs U ε) := by infer_instance
  have hrect :
      (volume.restrict (Ioo 0 T)).prod (volume.restrict K) ≤
        c • ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
    calc
      _ ≤ (volume.restrict (Ioo 0 T)).prod (c • GKEK.gibbs U ε) :=
        MeasureTheory.Measure.prod_mono le_rfl hspace
      _ = c • ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) :=
        MeasureTheory.Measure.prod_smul_right c
  have hLpRect :
      MemLp w 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) :=
    hw.of_measure_le_smul hc hrect
  have hCsubset : C ⊆ Ioo 0 T ×ˢ K := by
    intro z hz
    refine ⟨(hCD hz).1, ?_⟩
    exact ⟨z, hz, rfl⟩
  have hCmeasure :
      (volume.prod volume).restrict C ≤
        (volume.restrict (Ioo 0 T)).prod (volume.restrict K) := by
    have hprod :
        (volume.restrict (Ioo 0 T)).prod (volume.restrict K) =
          (volume.prod volume).restrict (Ioo 0 T ×ˢ K) :=
      MeasureTheory.Measure.prod_restrict (Ioo 0 T) K
    rw [hprod]
    exact MeasureTheory.Measure.restrict_mono_set _ hCsubset
  have hLpC : MemLp w 2 ((volume.prod volume).restrict C) :=
    hLpRect.mono_measure hCmeasure
  exact hLpC

/-- A step in the proof of the mollified equation through the initial time: weighted strip `L²`
membership implies local Lebesgue integrability on the open strip. -/
theorem lionsLocallyIntegrableOn_of_gibbsMemLp {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (w : ℝ × Phase d → ℝ)
    (hw : MemLp w 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))) :
    LocallyIntegrableOn w (Ioo 0 T ×ˢ (Set.univ : Set (Phase d)))
      (volume.prod volume) := by
  exact locallyIntegrableOn_of_locallyMemLpOn (volume.prod volume)
    (Ioo 0 T ×ˢ (Set.univ : Set (Phase d)))
    (isOpen_Ioo.prod isOpen_univ) w
    (lionsWeightedStripLocalMemLpOn U ε T hε hLip w hw)

end GKEK.Internal.Cauchy

end
