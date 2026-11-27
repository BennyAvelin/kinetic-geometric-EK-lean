/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The fixed longitudinal cutoff on the bridge
-/

@[expose] public noncomputable section

namespace GKEK.Internal.Assembly

open Polynomial

private def longitudinalCutoffLeft (_a b x : ℝ) : ℝ :=
  expNegInvGlue (1 - x / b)

private def longitudinalCutoffRight (a _b x : ℝ) : ℝ :=
  expNegInvGlue (1 - x / a)

private def longitudinalCutoff (a b x : ℝ) : ℝ :=
  longitudinalCutoffLeft a b x /
    (longitudinalCutoffLeft a b x + longitudinalCutoffRight a b x)

private theorem longitudinalCutoffLeft_contDiff (a b : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (longitudinalCutoffLeft a b) := by
  unfold longitudinalCutoffLeft
  exact expNegInvGlue.contDiff.comp
    (contDiff_const.sub (contDiff_id.div_const b))

private theorem longitudinalCutoffRight_contDiff (a b : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (longitudinalCutoffRight a b) := by
  unfold longitudinalCutoffRight
  exact expNegInvGlue.contDiff.comp
    (contDiff_const.sub (contDiff_id.div_const a))

private theorem longitudinalCutoff_denominator_pos {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (x : ℝ) :
    0 < longitudinalCutoffLeft a b x + longitudinalCutoffRight a b x := by
  by_cases hxb : x < b
  · have harg : 0 < 1 - x / b := by
      have : x / b < 1 := (div_lt_one hb).2 hxb
      linarith
    exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos harg)
      (expNegInvGlue.nonneg _)
  · have hx : 0 < x := lt_of_lt_of_le hb (le_of_not_gt hxb)
    have hdiv : x / a < 0 := div_neg_of_pos_of_neg hx ha
    have harg : 0 < 1 - x / a := by linarith
    exact add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg _)
      (expNegInvGlue.pos_of_pos harg)

private theorem longitudinalCutoff_contDiff {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    ContDiff ℝ (⊤ : ℕ∞) (longitudinalCutoff a b) := by
  unfold longitudinalCutoff
  exact (longitudinalCutoffLeft_contDiff a b).div
    ((longitudinalCutoffLeft_contDiff a b).add
      (longitudinalCutoffRight_contDiff a b))
    (fun x => (longitudinalCutoff_denominator_pos ha hb x).ne')

private theorem expNegInvGlue_hasDerivAt :
    ∀ x : ℝ, HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := by
  intro x
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : ℝ[X]) x

private theorem longitudinalCutoffLeft_hasDerivAt {a b x : ℝ} :
    HasDerivAt (longitudinalCutoffLeft a b)
      ((1 - x / b)⁻¹ ^ 2 * expNegInvGlue (1 - x / b) * (-b⁻¹)) x := by
  have harg : HasDerivAt (fun y : ℝ => 1 - y / b) (-b⁻¹) x := by
    simpa using ((hasDerivAt_id x).div_const b).const_sub (1 : ℝ)
  change HasDerivAt (expNegInvGlue ∘ (fun y : ℝ => 1 - y / b)) _ x
  exact (expNegInvGlue_hasDerivAt _).comp x harg

private theorem longitudinalCutoffRight_hasDerivAt {a b x : ℝ} :
    HasDerivAt (longitudinalCutoffRight a b)
      ((1 - x / a)⁻¹ ^ 2 * expNegInvGlue (1 - x / a) * (-a⁻¹)) x := by
  have harg : HasDerivAt (fun y : ℝ => 1 - y / a) (-a⁻¹) x := by
    simpa using ((hasDerivAt_id x).div_const a).const_sub (1 : ℝ)
  change HasDerivAt (expNegInvGlue ∘ (fun y : ℝ => 1 - y / a)) _ x
  exact (expNegInvGlue_hasDerivAt _).comp x harg

private theorem longitudinalCutoff_deriv_neg {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {x : ℝ} (hax : a < x) (hxb : x < b) :
    deriv (longitudinalCutoff a b) x < 0 := by
  have hFpos : 0 < longitudinalCutoffLeft a b x := by
    apply expNegInvGlue.pos_of_pos
    have hxdiv : x / b < 1 := (div_lt_one hb).2 hxb
    linarith
  have hGpos : 0 < longitudinalCutoffRight a b x := by
    apply expNegInvGlue.pos_of_pos
    have hxdiv : x / a < 1 := (div_lt_one_of_neg ha).2 hax
    linarith
  have hFderiv : deriv (longitudinalCutoffLeft a b) x < 0 := by
    have h := (longitudinalCutoffLeft_hasDerivAt (a := a) (b := b) (x := x)).deriv
    rw [h]
    have harg : 0 < 1 - x / b := by
      have hxdiv : x / b < 1 := (div_lt_one hb).2 hxb
      linarith
    have hargSq : 0 < (1 - x / b)⁻¹ ^ 2 := by positivity
    have hE : 0 < expNegInvGlue (1 - x / b) := expNegInvGlue.pos_of_pos harg
    have hscale : -b⁻¹ < 0 := neg_neg_of_pos (inv_pos.mpr hb)
    exact mul_neg_of_pos_of_neg (mul_pos hargSq hE) hscale
  have hGderiv : 0 < deriv (longitudinalCutoffRight a b) x := by
    have h := (longitudinalCutoffRight_hasDerivAt (a := a) (b := b) (x := x)).deriv
    rw [h]
    have hxdiv : x / a < 1 := (div_lt_one_of_neg ha).2 hax
    have harg : 0 < 1 - x / a := by linarith
    have hargSq : 0 < (1 - x / a)⁻¹ ^ 2 := by positivity
    have hE : 0 < expNegInvGlue (1 - x / a) := expNegInvGlue.pos_of_pos harg
    have hscale : 0 < -a⁻¹ := neg_pos.mpr (inv_lt_zero.mpr ha)
    exact mul_pos (mul_pos hargSq hE) hscale
  have hden : 0 < longitudinalCutoffLeft a b x + longitudinalCutoffRight a b x :=
    longitudinalCutoff_denominator_pos ha hb x
  have hF := longitudinalCutoffLeft_hasDerivAt (a := a) (b := b) (x := x)
  have hG := longitudinalCutoffRight_hasDerivAt (a := a) (b := b) (x := x)
  have hsum := hF.add hG
  have hquot := hF.div hsum (ne_of_gt hden)
  have hquot' := hquot.deriv
  have hnum : deriv (longitudinalCutoffLeft a b) x *
        (longitudinalCutoffLeft a b x + longitudinalCutoffRight a b x) -
        longitudinalCutoffLeft a b x *
          (deriv (longitudinalCutoffLeft a b) x +
            deriv (longitudinalCutoffRight a b) x) < 0 := by
    have hterm₁ : deriv (longitudinalCutoffLeft a b) x *
        longitudinalCutoffRight a b x < 0 := mul_neg_of_neg_of_pos hFderiv hGpos
    have hterm₂ : 0 ≤ longitudinalCutoffLeft a b x *
        deriv (longitudinalCutoffRight a b) x := mul_nonneg hFpos.le hGderiv.le
    nlinarith
  have hquot'' : deriv (longitudinalCutoff a b) x =
      (deriv (longitudinalCutoffLeft a b) x *
        (longitudinalCutoffLeft a b x + longitudinalCutoffRight a b x) -
        longitudinalCutoffLeft a b x *
          (deriv (longitudinalCutoffLeft a b) x +
            deriv (longitudinalCutoffRight a b) x)) /
        (longitudinalCutoffLeft a b x + longitudinalCutoffRight a b x) ^ 2 := by
    change deriv (longitudinalCutoffLeft a b /
      (longitudinalCutoffLeft a b + longitudinalCutoffRight a b)) x = _
    rw [hquot', ← hF.deriv, ← hG.deriv]
    simp only [Pi.add_apply]
  rw [hquot'']
  apply div_neg_of_neg_of_pos
  · exact hnum
  · positivity

private theorem longitudinalCutoff_strictAnti {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    StrictAntiOn (longitudinalCutoff a b) (Set.Ioo a b) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo a b)
    (longitudinalCutoff_contDiff ha hb).continuous.continuousOn
  intro x hx
  have hx' : x ∈ Set.Ioo a b := by simpa using hx
  exact longitudinalCutoff_deriv_neg ha hb hx'.1 hx'.2

private theorem longitudinalCutoff_range {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (x : ℝ) : longitudinalCutoff a b x ∈ Set.Icc (0 : ℝ) 1 := by
  have hF : 0 ≤ longitudinalCutoffLeft a b x := expNegInvGlue.nonneg _
  have hG : 0 ≤ longitudinalCutoffRight a b x := expNegInvGlue.nonneg _
  have hden : 0 < longitudinalCutoffLeft a b x + longitudinalCutoffRight a b x :=
    longitudinalCutoff_denominator_pos ha hb x
  constructor
  · unfold longitudinalCutoff
    exact div_nonneg hF hden.le
  · unfold longitudinalCutoff
    apply (div_le_one hden).2
    linarith

private theorem longitudinalCutoff_left_tail {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {x : ℝ} (hx : x ≤ a) : longitudinalCutoff a b x = 1 := by
  have hF : 0 < longitudinalCutoffLeft a b x := by
    apply expNegInvGlue.pos_of_pos
    have hxb : x < b := lt_of_le_of_lt hx (lt_trans ha hb)
    have hxdiv : x / b < 1 := (div_lt_one hb).2 hxb
    linarith
  have hG : longitudinalCutoffRight a b x = 0 := by
    unfold longitudinalCutoffRight
    apply expNegInvGlue.zero_of_nonpos
    have hxdiv : 1 ≤ x / a := (le_div_iff_of_neg ha).2 (by nlinarith)
    linarith
  unfold longitudinalCutoff
  rw [hG, add_zero, div_self (ne_of_gt hF)]

private theorem longitudinalCutoff_right_tail {a b : ℝ} (hb : 0 < b) {x : ℝ}
    (hx : b ≤ x) :
    longitudinalCutoff a b x = 0 := by
  have hF : longitudinalCutoffLeft a b x = 0 := by
    unfold longitudinalCutoffLeft
    apply expNegInvGlue.zero_of_nonpos
    have hxdiv : 1 ≤ x / b := (one_le_div hb).2 hx
    linarith
  unfold longitudinalCutoff
  rw [hF, zero_add, zero_div]

private theorem longitudinalCutoff_at_zero {a b : ℝ} : longitudinalCutoff a b 0 = 1 / 2 := by
  have hE : expNegInvGlue 1 ≠ 0 := (expNegInvGlue.pos_of_pos (by norm_num)).ne'
  unfold longitudinalCutoff longitudinalCutoffLeft longitudinalCutoffRight
  simp only [zero_div, sub_zero]
  field_simp [hE]
  ring

/-- The longitudinal cutoff step in the proof of equation (eq:ek-neck) (proof, Lemma `cutoff`): a
fixed smooth longitudinal cutoff with the prescribed endpoint plateaus, strict decrease, and central
half-level. -/
theorem longitudinalCutoff_exists {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    ∃ φ₀ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ₀ ∧
      (∀ x, φ₀ x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ≤ a, φ₀ x = 1) ∧
      (∀ x ≥ b, φ₀ x = 0) ∧
      StrictAntiOn φ₀ (Set.Ioo a b) ∧
      φ₀ 0 = 1 / 2 ∧
      deriv φ₀ 0 < 0 := by
  refine ⟨longitudinalCutoff a b, longitudinalCutoff_contDiff ha hb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact longitudinalCutoff_range ha hb x
  · intro x hx
    exact longitudinalCutoff_left_tail ha hb hx
  · intro x hx
    exact longitudinalCutoff_right_tail hb hx
  · exact longitudinalCutoff_strictAnti ha hb
  · exact longitudinalCutoff_at_zero
  · exact longitudinalCutoff_deriv_neg ha hb ha hb

end GKEK.Internal.Assembly
