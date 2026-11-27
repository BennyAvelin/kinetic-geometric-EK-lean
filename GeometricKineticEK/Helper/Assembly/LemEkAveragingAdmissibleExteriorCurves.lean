/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Helper.Assembly.LemEkAveragingExitTargetPositionBall
public import GeometricKineticEK.Helper.Assembly.LemEkAveragingConnectExteriorPositions

/-!
# Admissible exterior curves for the kinetic averaging argument
-/

@[expose] public section

open Set
open scoped NNReal

namespace GKEK.Internal.Assembly

private def appendClamp (T t : ℝ) : ℝ := max 0 (min t T)

private def appendLeftMomentum {d : ℕ} {T₁ : ℝ}
    (c₁ : KineticPath (d := d) T₁) (t : ℝ) : GKEK.Pos d :=
  c₁.momentum (appendClamp T₁ t)

private def appendRightMomentum {d : ℕ} {T₂ : ℝ} (T₁ : ℝ)
    (c₂ : KineticPath (d := d) T₂) (t : ℝ) : GKEK.Pos d :=
  c₂.momentum (appendClamp T₂ (t - T₁))

private noncomputable def appendMomentum {d : ℕ} {T₁ T₂ : ℝ}
    (c₁ : KineticPath (d := d) T₁) (c₂ : KineticPath (d := d) T₂) (t : ℝ) : GKEK.Pos d :=
  if t < T₁ then appendLeftMomentum c₁ t else appendRightMomentum T₁ c₂ t

private noncomputable def appendPosition {d : ℕ} {T₁ T₂ : ℝ}
    (c₁ : KineticPath (d := d) T₁) (c₂ : KineticPath (d := d) T₂) (t : ℝ) : GKEK.Pos d :=
  c₁.position 0 + ∫ s in (0 : ℝ)..t, appendMomentum c₁ c₂ s

private theorem appendClamp_lipschitz (T : ℝ) :
    LipschitzWith 1 (appendClamp T) := by
  change LipschitzWith 1 (fun t => max 0 (min t T))
  exact (LipschitzWith.id.min_const T).const_max 0

private theorem appendClamp_mem_Icc {T t : ℝ} (hT : 0 ≤ T) :
    appendClamp T t ∈ Set.Icc (0 : ℝ) T := by
  change 0 ≤ max 0 (min t T) ∧ max 0 (min t T) ≤ T
  exact ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

private theorem appendMomentum_eq_left {d : ℕ} {T₁ T₂ t : ℝ}
    (c₁ : KineticPath (d := d) T₁) (c₂ : KineticPath (d := d) T₂)
    (hT₂ : 0 ≤ T₂) (hm : c₁.momentum T₁ = c₂.momentum 0)
    (ht : t ∈ Set.Icc (0 : ℝ) T₁) : appendMomentum c₁ c₂ t = c₁.momentum t := by
  by_cases hlt : t < T₁
  · simp [appendMomentum, hlt, appendLeftMomentum, appendClamp, max_eq_right ht.1,
      min_eq_left ht.2]
  · have heq : t = T₁ := le_antisymm ht.2 (le_of_not_gt hlt)
    subst t
    simp [appendMomentum, appendRightMomentum, appendClamp, hm, hT₂]

private theorem appendMomentum_eq_right {d : ℕ} {T₁ T₂ t : ℝ}
    (c₁ : KineticPath (d := d) T₁) (c₂ : KineticPath (d := d) T₂)
    (ht : t ∈ Set.Icc (0 : ℝ) T₂) :
    appendMomentum c₁ c₂ (T₁ + t) = c₂.momentum t := by
  have htime : ¬ T₁ + t < T₁ := by linarith [ht.1]
  simp [appendMomentum, htime, appendRightMomentum, appendClamp,
    max_eq_right ht.1, min_eq_left ht.2]

private theorem appendLeftMomentum_lipschitz {d : ℕ} {T₁ : ℝ}
    (c₁ : KineticPath (d := d) T₁) (hT₁ : 0 ≤ T₁) :
    LipschitzWith c₁.momentumLipschitz (appendLeftMomentum c₁) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  have hs := (lipschitzOnWith_iff_dist_le_mul.mp c₁.momentum_lipschitz)
    (appendClamp T₁ s) (appendClamp_mem_Icc hT₁) (appendClamp T₁ t) (appendClamp_mem_Icc hT₁)
  have hc := (appendClamp_lipschitz T₁).dist_le_mul s t
  change dist (appendLeftMomentum c₁ s) (appendLeftMomentum c₁ t) ≤
    c₁.momentumLipschitz * dist s t
  rw [appendLeftMomentum, appendLeftMomentum]
  calc
    dist (c₁.momentum (appendClamp T₁ s)) (c₁.momentum (appendClamp T₁ t)) ≤
        c₁.momentumLipschitz * dist (appendClamp T₁ s) (appendClamp T₁ t) := hs
    _ ≤ c₁.momentumLipschitz * dist s t := by simpa using
      (mul_le_mul_of_nonneg_left hc (NNReal.coe_nonneg c₁.momentumLipschitz))

private theorem appendRightMomentum_lipschitz {d : ℕ} {T₁ T₂ : ℝ}
    (c₂ : KineticPath (d := d) T₂) (hT₂ : 0 ≤ T₂) :
    LipschitzWith c₂.momentumLipschitz (appendRightMomentum T₁ c₂) := by
  have hshift : LipschitzWith 1 (fun t : ℝ => t - T₁) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    simp [Real.dist_eq]
  have hclamp := (appendClamp_lipschitz T₂).comp hshift
  apply LipschitzWith.of_dist_le_mul
  intro s t
  have hs := (lipschitzOnWith_iff_dist_le_mul.mp c₂.momentum_lipschitz)
    (appendClamp T₂ (s - T₁)) (appendClamp_mem_Icc hT₂)
    (appendClamp T₂ (t - T₁)) (appendClamp_mem_Icc hT₂)
  have hc := hclamp.dist_le_mul s t
  change dist (appendRightMomentum T₁ c₂ s) (appendRightMomentum T₁ c₂ t) ≤
    c₂.momentumLipschitz * dist s t
  rw [appendRightMomentum, appendRightMomentum]
  calc
    dist (c₂.momentum (appendClamp T₂ (s - T₁)))
        (c₂.momentum (appendClamp T₂ (t - T₁))) ≤
        c₂.momentumLipschitz * dist (appendClamp T₂ (s - T₁))
          (appendClamp T₂ (t - T₁)) := hs
    _ ≤ c₂.momentumLipschitz * dist s t := by
      calc
        _ ≤ c₂.momentumLipschitz * ((1 : ℝ≥0) * dist s t) := by
          have hc' : dist (appendClamp T₂ (s - T₁)) (appendClamp T₂ (t - T₁)) ≤
              (1 : ℝ≥0) * dist s t := by simpa [Function.comp_def] using hc
          exact mul_le_mul_of_nonneg_left hc' (NNReal.coe_nonneg c₂.momentumLipschitz)
        _ = c₂.momentumLipschitz * dist s t := by simp

private theorem appendMomentum_lipschitz {d : ℕ} {T₁ T₂ : ℝ}
    (c₁ : KineticPath (d := d) T₁) (c₂ : KineticPath (d := d) T₂)
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (hm : c₁.momentum T₁ = c₂.momentum 0) :
    LipschitzWith (c₁.momentumLipschitz + c₂.momentumLipschitz) (appendMomentum c₁ c₂) := by
  have hleft := appendLeftMomentum_lipschitz c₁ hT₁
  have hright := appendRightMomentum_lipschitz (T₁ := T₁) c₂ hT₂
  have hjoin : appendLeftMomentum c₁ T₁ = appendRightMomentum T₁ c₂ T₁ := by
    simp [appendLeftMomentum, appendRightMomentum, appendClamp, hm, hT₁]
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rcases le_total s t with hst | hts
  · by_cases hleftSide : t < T₁
    · have hslt : s < T₁ := lt_of_le_of_lt hst hleftSide
      simp only [appendMomentum, ite_eq_left hleftSide, ite_eq_left hslt]
      have hcoef : (c₁.momentumLipschitz : ℝ) ≤ c₁.momentumLipschitz + c₂.momentumLipschitz := by
        exact_mod_cast (le_add_of_nonneg_right
          (show (0 : ℝ≥0) ≤ c₂.momentumLipschitz by positivity))
      exact (hleft.dist_le_mul s t).trans (mul_le_mul_of_nonneg_right hcoef dist_nonneg)
    · by_cases hrightSide : T₁ ≤ s
      · have hst' : ¬ s < T₁ := not_lt_of_ge hrightSide
        have htt' : ¬ t < T₁ := not_lt_of_ge (le_trans hrightSide hst)
        simp only [appendMomentum, ite_eq_right hst', ite_eq_right htt']
        have hcoef : (c₂.momentumLipschitz : ℝ) ≤ c₁.momentumLipschitz + c₂.momentumLipschitz := by
          exact_mod_cast (le_add_of_nonneg_left
            (show (0 : ℝ≥0) ≤ c₁.momentumLipschitz by positivity))
        exact (hright.dist_le_mul s t).trans (mul_le_mul_of_nonneg_right hcoef dist_nonneg)
      · have hslt : s < T₁ := lt_of_not_ge hrightSide
        have hleftBound := hleft.dist_le_mul s T₁
        have hrightBound := hright.dist_le_mul T₁ t
        have hPs : appendMomentum c₁ c₂ s = appendLeftMomentum c₁ s := by
          simp [appendMomentum, hslt]
        have hT₁t : T₁ ≤ t := by
          by_contra h
          exact hleftSide (lt_of_not_ge h)
        have hPt : appendMomentum c₁ c₂ t = appendRightMomentum T₁ c₂ t := by
          simp [appendMomentum, hleftSide]
        rw [hPs, hPt]
        calc
          dist (appendLeftMomentum c₁ s) (appendRightMomentum T₁ c₂ t) ≤
              dist (appendLeftMomentum c₁ s) (appendLeftMomentum c₁ T₁) +
                dist (appendRightMomentum T₁ c₂ T₁) (appendRightMomentum T₁ c₂ t) := by
                  rw [← hjoin]
                  exact dist_triangle _ _ _
          _ ≤ c₁.momentumLipschitz * dist s T₁ +
                c₂.momentumLipschitz * dist T₁ t := add_le_add hleftBound hrightBound
          _ ≤ (c₁.momentumLipschitz + c₂.momentumLipschitz) * dist s t := by
                have hsT : s ≤ T₁ := le_of_lt hslt
                rw [Real.dist_eq, Real.dist_eq, Real.dist_eq,
                  abs_of_nonpos (sub_nonpos.mpr hsT),
                  abs_of_nonpos (sub_nonpos.mpr hT₁t),
                  abs_of_nonpos (sub_nonpos.mpr hst)]
                nlinarith [NNReal.coe_nonneg c₁.momentumLipschitz,
                  NNReal.coe_nonneg c₂.momentumLipschitz]
  · have hrev : dist (appendMomentum c₁ c₂ t) (appendMomentum c₁ c₂ s) ≤
        (c₁.momentumLipschitz + c₂.momentumLipschitz) * dist t s := by
      by_cases hleftSide : s < T₁
      · have htleft : t < T₁ := lt_of_le_of_lt hts hleftSide
        simp only [appendMomentum, ite_eq_left hleftSide, ite_eq_left htleft]
        have hcoef : (c₁.momentumLipschitz : ℝ) ≤ c₁.momentumLipschitz + c₂.momentumLipschitz := by
          exact_mod_cast (le_add_of_nonneg_right
            (show (0 : ℝ≥0) ≤ c₂.momentumLipschitz by positivity))
        exact (hleft.dist_le_mul t s).trans (mul_le_mul_of_nonneg_right hcoef dist_nonneg)
      · by_cases hrightSide : T₁ ≤ t
        · have ht' : ¬ t < T₁ := not_lt_of_ge hrightSide
          have hs' : ¬ s < T₁ := not_lt_of_ge (le_trans hrightSide hts)
          simp only [appendMomentum, ite_eq_right ht', ite_eq_right hs']
          have hcoef : (c₂.momentumLipschitz : ℝ) ≤
              c₁.momentumLipschitz + c₂.momentumLipschitz := by
            exact_mod_cast (le_add_of_nonneg_left
              (show (0 : ℝ≥0) ≤ c₁.momentumLipschitz by positivity))
          exact (hright.dist_le_mul t s).trans (mul_le_mul_of_nonneg_right hcoef dist_nonneg)
        · have htlt : t < T₁ := lt_of_not_ge hrightSide
          have hleftBound := hleft.dist_le_mul t T₁
          have hrightBound := hright.dist_le_mul T₁ s
          have hPt : appendMomentum c₁ c₂ t = appendLeftMomentum c₁ t := by
            simp [appendMomentum, htlt]
          have hPs : appendMomentum c₁ c₂ s = appendRightMomentum T₁ c₂ s := by
            simp [appendMomentum, hleftSide]
          rw [hPt, hPs]
          calc
            dist (appendLeftMomentum c₁ t) (appendRightMomentum T₁ c₂ s) ≤
                dist (appendLeftMomentum c₁ t) (appendLeftMomentum c₁ T₁) +
                  dist (appendRightMomentum T₁ c₂ T₁) (appendRightMomentum T₁ c₂ s) := by
                    rw [← hjoin]
                    exact dist_triangle _ _ _
            _ ≤ c₁.momentumLipschitz * dist t T₁ +
                  c₂.momentumLipschitz * dist T₁ s := add_le_add hleftBound hrightBound
            _ ≤ (c₁.momentumLipschitz + c₂.momentumLipschitz) * dist t s := by
                  have htT : t ≤ T₁ := (lt_of_not_ge hrightSide).le
                  have hTs : T₁ ≤ s := by
                    by_contra h
                    exact hleftSide (lt_of_not_ge h)
                  rw [Real.dist_eq, Real.dist_eq, Real.dist_eq,
                    abs_of_nonpos (sub_nonpos.mpr htT),
                    abs_of_nonpos (sub_nonpos.mpr hTs),
                    abs_of_nonpos (sub_nonpos.mpr hts)]
                  nlinarith [NNReal.coe_nonneg c₁.momentumLipschitz,
                    NNReal.coe_nonneg c₂.momentumLipschitz]
    simpa [dist_comm] using hrev

private theorem appendMomentum_continuous {d : ℕ} {T₁ T₂ : ℝ}
    (c₁ : KineticPath (d := d) T₁) (c₂ : KineticPath (d := d) T₂)
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (hm : c₁.momentum T₁ = c₂.momentum 0) :
    Continuous (appendMomentum c₁ c₂) :=
  (appendMomentum_lipschitz c₁ c₂ hT₁ hT₂ hm).continuous

private theorem kineticPath_position_integral {d : ℕ} {T t : ℝ}
    (c : KineticPath (d := d) T) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∫ s in (0 : ℝ)..t, c.momentum s = c.position t - c.position 0 := by
  have hcont : ContinuousOn c.position (Set.Icc (0 : ℝ) t) :=
    c.position_continuous.mono (Set.Icc_subset_Icc_right ht.2)
  have hmcont : ContinuousOn c.momentum (Set.Icc (0 : ℝ) t) :=
    c.momentum_lipschitz.continuousOn.mono (Set.Icc_subset_Icc_right ht.2)
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont
  · intro s hs
    exact c.position_deriv s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
  · exact hmcont.intervalIntegrable_of_Icc ht.1

private theorem appendPosition_eq_left {d : ℕ} {T₁ T₂ t : ℝ}
    (c₁ : KineticPath (d := d) T₁) (c₂ : KineticPath (d := d) T₂)
    (hT₂ : 0 ≤ T₂) (hm : c₁.momentum T₁ = c₂.momentum 0)
    (ht : t ∈ Set.Icc (0 : ℝ) T₁) : appendPosition c₁ c₂ t = c₁.position t := by
  have hEq : EqOn (appendMomentum c₁ c₂) c₁.momentum (Set.Ioo (0 : ℝ) t) := by
    intro s hs
    exact appendMomentum_eq_left c₁ c₂ hT₂ hm
      ⟨le_of_lt hs.1, le_of_lt (lt_of_lt_of_le hs.2 ht.2)⟩
  have hint := intervalIntegral.integral_congr_Ioo_of_le (μ := MeasureTheory.volume) ht.1 hEq
  rw [appendPosition, hint, kineticPath_position_integral c₁ ht]
  simp

private theorem appendPosition_eq_right {d : ℕ} {T₁ T₂ t : ℝ}
    (c₁ : KineticPath (d := d) T₁) (c₂ : KineticPath (d := d) T₂)
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) (hm : c₁.momentum T₁ = c₂.momentum 0)
    (hp : c₁.position T₁ = c₂.position 0)
    (ht : t ∈ Set.Icc (0 : ℝ) T₂) :
    appendPosition c₁ c₂ (T₁ + t) = c₂.position t := by
  have hfirst : ∫ s in (0 : ℝ)..T₁, appendMomentum c₁ c₂ s =
      c₁.position T₁ - c₁.position 0 := by
    have hEq : EqOn (appendMomentum c₁ c₂) c₁.momentum
        (Set.Ioo (0 : ℝ) T₁) := by
      intro s hs
      exact appendMomentum_eq_left c₁ c₂ hT₂ hm ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    rw [intervalIntegral.integral_congr_Ioo_of_le (μ := MeasureTheory.volume) hT₁ hEq,
      kineticPath_position_integral c₁ ⟨hT₁, le_rfl⟩]
  have hsecond : ∫ s in T₁..T₁ + t, appendMomentum c₁ c₂ s =
      c₂.position t - c₂.position 0 := by
    have hEq : EqOn (appendMomentum c₁ c₂) (fun s => c₂.momentum (s - T₁))
        (Set.Ioo T₁ (T₁ + t)) := by
      intro s hs
      have hs' : s - T₁ ∈ Set.Icc (0 : ℝ) T₂ := by
        constructor <;> linarith [hs.1, hs.2, ht.2]
      have htime : T₁ + (s - T₁) = s := by ring
      calc
        appendMomentum c₁ c₂ s = appendMomentum c₁ c₂ (T₁ + (s - T₁)) := by rw [htime]
        _ = c₂.momentum (s - T₁) := appendMomentum_eq_right c₁ c₂ hs'
    rw [intervalIntegral.integral_congr_Ioo_of_le (μ := MeasureTheory.volume)
      (by linarith [ht.1]) hEq]
    rw [intervalIntegral.integral_comp_sub_right (f := c₂.momentum) T₁]
    simp only [sub_self, add_sub_cancel_left]
    rw [kineticPath_position_integral c₂ ht]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((appendMomentum_continuous c₁ c₂ hT₁ hT₂ hm).intervalIntegrable
      (μ := MeasureTheory.volume) 0 T₁)
    ((appendMomentum_continuous c₁ c₂ hT₁ hT₂ hm).intervalIntegrable
      (μ := MeasureTheory.volume) T₁ (T₁ + t))
  rw [appendPosition, ← hsplit, hfirst, hsecond]
  rw [← hp]
  abel_nf

private theorem appendKineticPath_position_hasDerivAt {d : ℕ} {T₁ T₂ t : ℝ}
    (c₁ : KineticPath (d := d) T₁) (c₂ : KineticPath (d := d) T₂)
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (hm : c₁.momentum T₁ = c₂.momentum 0) :
    HasDerivAt (appendPosition c₁ c₂) (appendMomentum c₁ c₂ t) t := by
  let hcont := appendMomentum_continuous c₁ c₂ hT₁ hT₂ hm
  have hderiv := intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 t)
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_univ
      (fun _ _ => hcont.continuousAt) t (mem_univ t))
    hcont.continuousAt
  change HasDerivAt (fun x => c₁.position 0 + ∫ s in (0 : ℝ)..x,
      appendMomentum c₁ c₂ s) (appendMomentum c₁ c₂ t) t
  exact hderiv.const_add (c₁.position 0)

private noncomputable def appendKineticPath {d : ℕ} {T₁ T₂ : ℝ}
    (c₁ : KineticPath (d := d) T₁) (c₂ : KineticPath (d := d) T₂)
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (hm : c₁.momentum T₁ = c₂.momentum 0) : KineticPath (d := d) (T₁ + T₂) := by
  let hLip := appendMomentum_lipschitz c₁ c₂ hT₁ hT₂ hm
  refine ⟨appendPosition c₁ c₂, appendMomentum c₁ c₂, c₁.momentumLipschitz + c₂.momentumLipschitz,
    hLip.lipschitzOnWith, ?_, ?_⟩
  · exact (continuous_iff_continuousAt.2 fun t =>
      (appendKineticPath_position_hasDerivAt c₁ c₂ hT₁ hT₂ hm (t := t)).continuousAt).continuousOn
  · intro t ht
    exact appendKineticPath_position_hasDerivAt c₁ c₂ hT₁ hT₂ hm

private noncomputable def reverseMomentum {d : ℕ} {T : ℝ}
    (c : KineticPath (d := d) T) (t : ℝ) : GKEK.Pos d := -c.momentum (T - t)

private noncomputable def reversePosition {d : ℕ} {T : ℝ}
    (c : KineticPath (d := d) T) (t : ℝ) : GKEK.Pos d := c.position (T - t)

private noncomputable def reverseKineticPath {d : ℕ} {T : ℝ}
    (c : KineticPath (d := d) T) (_hT : 0 < T) : KineticPath (d := d) T := by
  refine ⟨reversePosition c, reverseMomentum c, c.momentumLipschitz, ?_, ?_, ?_⟩
  · apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro s hs t ht
    have hs' : T - s ∈ Set.Icc (0 : ℝ) T := by constructor <;> linarith [hs.1, hs.2]
    have ht' : T - t ∈ Set.Icc (0 : ℝ) T := by constructor <;> linarith [ht.1, ht.2]
    have h := (lipschitzOnWith_iff_dist_le_mul.mp c.momentum_lipschitz)
      (T - s) hs' (T - t) ht'
    have hneg : dist (-c.momentum (T - s)) (-c.momentum (T - t)) =
        dist (c.momentum (T - s)) (c.momentum (T - t)) := by
      rw [dist_eq_norm, dist_eq_norm]
      have hv : -c.momentum (T - s) - (-c.momentum (T - t)) =
          -(c.momentum (T - s) - c.momentum (T - t)) := by module
      rw [hv, norm_neg]
    have htime : dist (T - s) (T - t) = dist s t := by
      rw [Real.dist_eq, Real.dist_eq]
      calc
        |(T - s) - (T - t)| = |t - s| := by congr 1; ring
        _ = |s - t| := abs_sub_comm _ _
    change dist (-c.momentum (T - s)) (-c.momentum (T - t)) ≤
      c.momentumLipschitz * dist s t
    rw [hneg]
    calc
      dist (c.momentum (T - s)) (c.momentum (T - t)) ≤
          c.momentumLipschitz * dist (T - s) (T - t) := h
      _ = c.momentumLipschitz * dist s t := by rw [htime]
  · have htime : ContinuousOn (fun t : ℝ => T - t) (Set.Icc (0 : ℝ) T) := by
      fun_prop
    have hmaps : Set.MapsTo (fun t : ℝ => T - t) (Set.Icc (0 : ℝ) T) (Set.Icc (0 : ℝ) T) := by
      intro t ht
      constructor <;> linarith [ht.1, ht.2]
    exact c.position_continuous.comp htime hmaps
  · intro t ht
    have ht' : T - t ∈ Set.Ioo (0 : ℝ) T := by constructor <;> linarith [ht.1, ht.2]
    change HasDerivAt (fun s => c.position (T - s)) (-c.momentum (T - t)) t
    have htime : HasDerivAt (fun s : ℝ => T - s) (-1) t := by
      change HasDerivAt ((fun _ : ℝ => T) - id) (-1) t
      simpa using (hasDerivAt_const t T).sub (hasDerivAt_id t)
    have hderiv := (c.position_deriv (T - t) ht').scomp t htime
    simpa [Function.comp_def, neg_smul] using hderiv

private theorem reverseKineticPath_endpoints {d : ℕ} {T : ℝ}
    (c : KineticPath (d := d) T) (hT : 0 < T) :
    let cr := reverseKineticPath c hT
    cr.position 0 = c.position T ∧ cr.momentum 0 = -c.momentum T ∧
      cr.position T = c.position 0 ∧ cr.momentum T = -c.momentum 0 := by
  simp [reverseKineticPath, reversePosition, reverseMomentum]

private theorem appendKineticPath_spec {d : ℕ} {T₁ T₂ : ℝ}
    (c₁ : KineticPath (d := d) T₁) (c₂ : KineticPath (d := d) T₂)
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (hm : c₁.momentum T₁ = c₂.momentum 0)
    (hp : c₁.position T₁ = c₂.position 0) :
    let c := appendKineticPath c₁ c₂ hT₁ hT₂ hm
    (∀ t ∈ Set.Icc (0 : ℝ) T₁, c.position t = c₁.position t ∧ c.momentum t = c₁.momentum t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T₂,
      c.position (T₁ + t) = c₂.position t ∧ c.momentum (T₁ + t) = c₂.momentum t) := by
  dsimp
  constructor
  · intro t ht
    constructor
    · exact appendPosition_eq_left c₁ c₂ hT₂ hm ht
    · change appendMomentum c₁ c₂ t = c₁.momentum t
      exact appendMomentum_eq_left c₁ c₂ hT₂ hm ht
  · intro t ht
    constructor
    · exact appendPosition_eq_right c₁ c₂ hT₁ hT₂ hm hp ht
    · change appendMomentum c₁ c₂ (T₁ + t) = c₂.momentum t
      exact appendMomentum_eq_right c₁ c₂ ht

private theorem appendExteriorEnergy {d : ℕ} {T₁ T₂ R θ : ℝ}
    (c₁ : KineticPath (d := d) T₁) (c₂ : KineticPath (d := d) T₂)
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (hm : c₁.momentum T₁ = c₂.momentum 0)
    (hp : c₁.position T₁ = c₂.position 0)
    (h₁ : ∀ t ∈ Set.Icc (0 : ℝ) T₁,
      R ^ 2 < ‖c₁.position t‖ ^ 2 + ‖c₁.momentum t - θ • c₁.position t‖ ^ 2)
    (h₂ : ∀ t ∈ Set.Icc (0 : ℝ) T₂,
      R ^ 2 < ‖c₂.position t‖ ^ 2 + ‖c₂.momentum t - θ • c₂.position t‖ ^ 2) :
    ∀ t ∈ Set.Icc (0 : ℝ) (T₁ + T₂),
      R ^ 2 < ‖(appendKineticPath c₁ c₂ hT₁ hT₂ hm).position t‖ ^ 2 +
        ‖(appendKineticPath c₁ c₂ hT₁ hT₂ hm).momentum t -
          θ • (appendKineticPath c₁ c₂ hT₁ hT₂ hm).position t‖ ^ 2 := by
  let c := appendKineticPath c₁ c₂ hT₁ hT₂ hm
  have hs := appendKineticPath_spec c₁ c₂ hT₁ hT₂ hm hp
  intro t ht
  by_cases hleft : t ≤ T₁
  · rw [(hs.1 t ⟨ht.1, hleft⟩).1, (hs.1 t ⟨ht.1, hleft⟩).2]
    exact h₁ t ⟨ht.1, hleft⟩
  · have hright : T₁ < t := lt_of_not_ge hleft
    let s := t - T₁
    have hs0 : 0 ≤ s := by dsimp [s]; linarith
    have hsT : s ≤ T₂ := by dsimp [s]; linarith [ht.2]
    have heqpos := (hs.2 s ⟨hs0, hsT⟩).1
    have heqmom := (hs.2 s ⟨hs0, hsT⟩).2
    have htime : T₁ + s = t := by dsimp [s]; ring
    rw [← htime, heqpos, heqmom]
    exact h₂ s ⟨hs0, hsT⟩

private theorem reverseExteriorEnergy {d : ℕ} {T R θ : ℝ}
    (c : KineticPath (d := d) T) (hT : 0 < T)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) T,
      R ^ 2 < ‖c.position t‖ ^ 2 + ‖c.momentum t - (-θ) • c.position t‖ ^ 2) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      R ^ 2 < ‖(reverseKineticPath c hT).position t‖ ^ 2 +
        ‖(reverseKineticPath c hT).momentum t - θ • (reverseKineticPath c hT).position t‖ ^ 2 := by
  intro t ht
  have hs : T - t ∈ Set.Icc (0 : ℝ) T := by constructor <;> linarith [ht.1, ht.2]
  have hh := h (T - t) hs
  have hvec : -c.momentum (T - t) - θ • c.position (T - t) =
      -(c.momentum (T - t) - (-θ) • c.position (T - t)) := by module
  change R ^ 2 < ‖c.position (T - t)‖ ^ 2 +
    ‖-c.momentum (T - t) - θ • c.position (T - t)‖ ^ 2
  rw [hvec, norm_neg]
  exact hh

/-- The admissible exterior curves step in the proof of Proposition (lem:ek-averaging). Join any two
phase points outside the reflected tilted ellipsoid by a finite kinetic path whose image remains
strictly outside it. -/
theorem admissibleExteriorCurves {d : ℕ} (hd : 0 < d) (qb : GKEK.Pos d) (θ R : ℝ)
    (hR : 0 < R) (x₀ x₁ : GKEK.Phase d)
    (hout₀ : R ^ 2 < ‖x₀.q + qb‖ ^ 2 + ‖x₀.p - θ • (x₀.q + qb)‖ ^ 2)
    (hout₁ : R ^ 2 < ‖x₁.q + qb‖ ^ 2 + ‖x₁.p - θ • (x₁.q + qb)‖ ^ 2) :
    ∃ T : ℝ, 0 < T ∧ ∃ c : KineticPath (d := d) T,
      ContinuousOn c.position (Set.Icc 0 T) ∧ c.position 0 = x₀.q + qb ∧
      c.momentum 0 = x₀.p ∧ c.position T = x₁.q + qb ∧ c.momentum T = x₁.p ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        R ^ 2 < ‖c.position t‖ ^ 2 + ‖c.momentum t - θ • c.position t‖ ^ 2 := by
  let r₀ := x₀.q + qb
  let r₁ := x₁.q + qb
  obtain ⟨T₀, hT₀, c₀, hc₀cont, hc₀pos, hc₀mom, ha, h₀energy⟩ :=
    exitTargetPositionBall hd qb θ R hR r₀ x₀.p hout₀
  have hreflect : R ^ 2 < ‖r₁‖ ^ 2 + ‖-x₁.p - (-θ) • r₁‖ ^ 2 := by
    have hvec : -x₁.p - (-θ) • r₁ = -(x₁.p - θ • r₁) := by module
    rw [hvec, norm_neg]
    exact hout₁
  obtain ⟨T₂, hT₂, c₂, hc₂cont, hc₂pos, hc₂mom, hb, h₂energy⟩ :=
    exitTargetPositionBall hd qb (-θ) R hR r₁ (-x₁.p) hreflect
  let cr := reverseKineticPath c₂ hT₂
  have hcrSpec := reverseKineticPath_endpoints c₂ hT₂
  have hcrStartPos : cr.position 0 = c₂.position T₂ := by simpa [cr] using hcrSpec.1
  have hcrEndPos : cr.position T₂ = c₂.position 0 := by simpa [cr] using hcrSpec.2.2.1
  have hcrEndMom : cr.momentum T₂ = -c₂.momentum 0 := by simpa [cr] using hcrSpec.2.2.2
  obtain ⟨Tm, hTm, cm, hmcont, hmpos, hmmom, hmendpos, hmendmom, hmenergy⟩ :=
    connectExteriorPositions hd θ R hR (c₀.position T₀) (cr.position 0)
      (c₀.momentum T₀) (cr.momentum 0) ha (by rw [hcrStartPos]; exact hb)
  let c01 := appendKineticPath c₀ cm hT₀.le hTm.le hmmom.symm
  have h01spec := appendKineticPath_spec c₀ cm hT₀.le hTm.le hmmom.symm hmpos.symm
  have h01endPos : c01.position (T₀ + Tm) = cm.position Tm :=
    (h01spec.2 Tm ⟨le_of_lt hTm, le_rfl⟩).1
  have h01endMom : c01.momentum (T₀ + Tm) = cm.momentum Tm :=
    (h01spec.2 Tm ⟨le_of_lt hTm, le_rfl⟩).2
  have hjoinPos : c01.position (T₀ + Tm) = cr.position 0 := by
    rw [h01endPos, hmendpos]
  have hjoinMom : c01.momentum (T₀ + Tm) = cr.momentum 0 := by
    rw [h01endMom, hmendmom]
  let c := appendKineticPath c01 cr (add_nonneg hT₀.le hTm.le) hT₂.le hjoinMom
  have htotalSpec := appendKineticPath_spec c01 cr (add_nonneg hT₀.le hTm.le)
    hT₂.le hjoinMom hjoinPos
  have h01energy := appendExteriorEnergy c₀ cm hT₀.le hTm.le hmmom.symm hmpos.symm
    (fun t ht => (h₀energy t ht).1) hmenergy
  have hcrenergy := reverseExteriorEnergy c₂ hT₂ (fun t ht => (h₂energy t ht).1)
  have htotalEnergy := appendExteriorEnergy c01 cr (add_nonneg hT₀.le hTm.le)
    hT₂.le hjoinMom hjoinPos h01energy hcrenergy
  have hstartPos : c.position 0 = r₀ := by
    calc
      c.position 0 = c01.position 0 := (htotalSpec.1 0 ⟨le_rfl, by positivity⟩).1
      _ = c₀.position 0 := (h01spec.1 0 ⟨le_rfl, by positivity⟩).1
      _ = r₀ := hc₀pos
  have hstartMom : c.momentum 0 = x₀.p := by
    calc
      c.momentum 0 = c01.momentum 0 := (htotalSpec.1 0 ⟨le_rfl, by positivity⟩).2
      _ = c₀.momentum 0 := (h01spec.1 0 ⟨le_rfl, by positivity⟩).2
      _ = x₀.p := hc₀mom
  have hendPos : c.position ((T₀ + Tm) + T₂) = r₁ := by
    calc
      c.position ((T₀ + Tm) + T₂) = cr.position T₂ :=
        (htotalSpec.2 T₂ ⟨le_of_lt hT₂, le_rfl⟩).1
      _ = c₂.position 0 := hcrEndPos
      _ = r₁ := hc₂pos
  have hendMom : c.momentum ((T₀ + Tm) + T₂) = x₁.p := by
    calc
      c.momentum ((T₀ + Tm) + T₂) = cr.momentum T₂ :=
        (htotalSpec.2 T₂ ⟨le_of_lt hT₂, le_rfl⟩).2
      _ = -c₂.momentum 0 := hcrEndMom
      _ = x₁.p := by rw [hc₂mom]; simp
  refine ⟨(T₀ + Tm) + T₂, by positivity, c, c.position_continuous,
    ?_, hstartMom, hendPos, hendMom, ?_⟩
  · simpa [r₀] using hstartPos
  · simpa [c] using htotalEnergy

end GKEK.Internal.Assembly

end
