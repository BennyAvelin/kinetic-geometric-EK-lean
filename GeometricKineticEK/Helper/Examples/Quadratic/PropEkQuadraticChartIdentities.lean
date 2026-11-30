/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.MorseIndexOne
public import GeometricKineticEK.Frozen.Defs.qsDiff
public import GeometricKineticEK.Frozen.Defs.qsNormal
public import GeometricKineticEK.Frozen.Defs.Mgamma
public import GeometricKineticEK.Frozen.Defs.hamHessForm
public import GeometricKineticEK.Helper.Assembly.Defs

/-!
# Linear algebra identities for the quadratic saddle chart
-/

@[expose] public noncomputable section

namespace GKEK.Internal.Examples.Quadratic

open scoped Matrix

private theorem qsRate_pos {γ lam1 : ℝ} (hlam : 0 < lam1) :
    0 < GKEK.qsRate γ lam1 := by
  unfold GKEK.qsRate
  have hroot : γ < Real.sqrt (γ ^ 2 + 4 * lam1) := by
    apply Real.lt_sqrt_of_sq_lt
    have hfour : 0 < 4 * lam1 := mul_pos (by norm_num) hlam
    linarith only [hfour]
  linarith

private theorem qsRate_mul_qsTilt {γ lam1 : ℝ} (hlam : 0 < lam1) :
    GKEK.qsRate γ lam1 * GKEK.qsTilt γ lam1 = lam1 := by
  let t : ℝ := Real.sqrt (γ ^ 2 + 4 * lam1)
  have ht : t ^ 2 = γ ^ 2 + 4 * lam1 := by
    dsimp [t]
    exact Real.sq_sqrt (by positivity)
  have hμ : GKEK.qsRate γ lam1 = (t - γ) / 2 := by
    simp [GKEK.qsRate, t]
  have hr : GKEK.qsTilt γ lam1 = (t + γ) / 2 := by
    simp [GKEK.qsTilt, hμ]
    ring
  rw [hμ, hr]
  calc
    (t - γ) / 2 * ((t + γ) / 2) = (t ^ 2 - γ ^ 2) / 4 := by ring
    _ = lam1 := by rw [ht]; ring

private theorem qsDiff_pos {γ lam1 : ℝ} (hγ : 0 < γ) :
    0 < GKEK.qsDiff γ lam1 := by
  unfold GKEK.qsDiff
  positivity

private theorem qsNormal_norm {d : ℕ} (γ lam1 : ℝ) (e : GKEK.Pos d)
    (he : ‖e‖ = 1) : ‖GKEK.qsNormal γ lam1 e‖ = 1 := by
  have hsq : ‖GKEK.qsNormal γ lam1 e‖ ^ 2 = 1 := by
    have hrad : 0 ≤ 1 + GKEK.qsTilt γ lam1 ^ 2 := by positivity
    have hsqrt : Real.sqrt (1 + GKEK.qsTilt γ lam1 ^ 2) ^ 2 =
        1 + GKEK.qsTilt γ lam1 ^ 2 := Real.sq_sqrt hrad
    have hprod : ‖GKEK.qsNormal γ lam1 e‖ ^ 2 =
        ‖(GKEK.qsNormal γ lam1 e).q‖ ^ 2 +
          ‖(GKEK.qsNormal γ lam1 e).p‖ ^ 2 := by
      simpa [GKEK.Phase.q, GKEK.Phase.p] using
        WithLp.prod_norm_sq_eq_of_L2 (GKEK.qsNormal γ lam1 e)
    rw [hprod]
    simp [GKEK.qsNormal, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
      norm_smul, he, sq_abs]
    field_simp
    simp only [sq_abs, hsqrt]
    ring
  have hn := norm_nonneg (GKEK.qsNormal γ lam1 e)
  nlinarith

private theorem qsNormal_p_ne {d : ℕ} (γ lam1 : ℝ) (e : GKEK.Pos d)
    (he : ‖e‖ = 1) : (GKEK.qsNormal γ lam1 e).p ≠ 0 := by
  change (Real.sqrt (1 + GKEK.qsTilt γ lam1 ^ 2))⁻¹ • e ≠ 0
  apply smul_ne_zero
  · exact inv_ne_zero (ne_of_gt (Real.sqrt_pos.2 (by positivity)))
  · exact norm_ne_zero_iff.mp (by rw [he]; norm_num)

private theorem qsNormal_p_norm_sq {d : ℕ} (γ lam1 : ℝ) (e : GKEK.Pos d)
    (he : ‖e‖ = 1) :
    ‖(GKEK.qsNormal γ lam1 e).p‖ ^ 2 =
      (1 + GKEK.qsTilt γ lam1 ^ 2)⁻¹ := by
  have hrad : 0 ≤ 1 + GKEK.qsTilt γ lam1 ^ 2 := by positivity
  have hsqrt : Real.sqrt (1 + GKEK.qsTilt γ lam1 ^ 2) ^ 2 =
      1 + GKEK.qsTilt γ lam1 ^ 2 := Real.sq_sqrt hrad
  simp only [GKEK.Phase.p, GKEK.qsNormal, GKEK.Phase.mk,
    WithLp.ofLp_smul, Prod.smul_mk, norm_smul, norm_inv,
    Real.norm_eq_abs, he, mul_one, inv_pow, sq_abs, inv_inj]
  exact hsqrt

private theorem qsNormal_M {d : ℕ} (γ lam1 : ℝ) (e : GKEK.Pos d) :
    GKEK.Mγ γ (GKEK.qsNormal γ lam1 e) =
      (Real.sqrt (1 + GKEK.qsTilt γ lam1 ^ 2))⁻¹ •
        GKEK.Phase.mk e (-GKEK.qsRate γ lam1 • e) := by
  apply (WithLp.ext_iff (p := 2)).2
  apply Prod.ext
  · simp [GKEK.Mγ, GKEK.qsNormal, GKEK.Phase.q,
      GKEK.Phase.p, GKEK.Phase.mk]
  · simp [GKEK.Mγ, GKEK.qsNormal, GKEK.Phase.q,
      GKEK.Phase.p, GKEK.Phase.mk, GKEK.qsTilt, smul_smul]
    module

private theorem qsNormal_inner_M {d : ℕ} (γ lam1 : ℝ) (e : GKEK.Pos d)
    (hγ : 0 < γ) (he : ‖e‖ = 1) :
    inner ℝ (GKEK.qsNormal γ lam1 e)
      (GKEK.Mγ γ (GKEK.qsNormal γ lam1 e)) = GKEK.qsDiff γ lam1 := by
  let n : GKEK.Phase d := GKEK.qsNormal γ lam1 e
  have hsym := (GKEK.Internal.Assembly.ekMatrices_spec (d := d) γ hγ).2 n n
  rw [real_inner_comm] at hsym
  have hM : inner ℝ n (GKEK.Mγ γ n) = inner ℝ (GKEK.Sγ γ n) n := by
    nlinarith only [hsym]
  have hS : inner ℝ (GKEK.Sγ γ n) n = γ * ‖n.p‖ ^ 2 := by
    simp [GKEK.Sγ, GKEK.Phase.mk, GKEK.Phase.p,
      WithLp.prod_inner_apply, inner_smul_left]
  rw [hM, hS, qsNormal_p_norm_sq γ lam1 e he]
  rfl

/-- Chart identities at a nondegenerate quadratic saddle (the chart identities step in the proof of
Proposition (prop:ek-quadratic)). -/
theorem propEkQuadraticChartIdentities {d : ℕ} (hd : 0 < d) (γ : ℝ)
    (hγ : 0 < γ) (A : Matrix (Fin d) (Fin d) ℝ) (lam1 : ℝ)
    (e : GKEK.Pos d) (hA : GKEK.MorseIndexOne A lam1 e) :
    let μ := GKEK.qsRate γ lam1
    let rγ := GKEK.qsTilt γ lam1
    let n := GKEK.qsNormal γ lam1 e
    let a := GKEK.qsDiff γ lam1
    let w := a⁻¹ • GKEK.Mγ γ n
    let Dstar : GKEK.Phase d → GKEK.Phase d := fun x =>
      GKEK.Phase.mk (WithLp.toLp 2 (A *ᵥ WithLp.ofLp x.q)) x.p
    0 < μ ∧ 0 < a ∧ ‖n‖ = 1 ∧ n.p ≠ 0 ∧ μ * rγ = lam1 ∧
      GKEK.Mγ γ n = (Real.sqrt (1 + rγ ^ 2))⁻¹ •
        GKEK.Phase.mk e (-μ • e) ∧
      Dstar w = -((μ / a : ℝ)) • n ∧ inner ℝ n w = 1 ∧
      GKEK.hamHessForm A w = -μ / a ∧
      ∀ v, inner ℝ n v = 0 → inner ℝ (Dstar w) v = 0 := by
  have _hDimensionPositive : 0 < d := hd
  let μ : ℝ := GKEK.qsRate γ lam1
  let rγ : ℝ := GKEK.qsTilt γ lam1
  let c : ℝ := (Real.sqrt (1 + rγ ^ 2))⁻¹
  let n : GKEK.Phase d := GKEK.qsNormal γ lam1 e
  let a : ℝ := GKEK.qsDiff γ lam1
  let w : GKEK.Phase d := a⁻¹ • GKEK.Mγ γ n
  let Dstar : GKEK.Phase d → GKEK.Phase d := fun x =>
    GKEK.Phase.mk (WithLp.toLp 2 (A *ᵥ WithLp.ofLp x.q)) x.p
  have hlam : 0 < lam1 := hA.2.1
  have he : ‖e‖ = 1 := hA.2.2.1
  have hμ : 0 < μ := by
    exact qsRate_pos (γ := γ) (lam1 := lam1) hlam
  have ha : 0 < a := by
    exact qsDiff_pos (γ := γ) (lam1 := lam1) hγ
  have hn : ‖n‖ = 1 := by
    exact qsNormal_norm γ lam1 e he
  have hnp : n.p ≠ 0 := by
    exact qsNormal_p_ne γ lam1 e he
  have hμr : μ * rγ = lam1 := by
    exact qsRate_mul_qsTilt hlam
  have hM : GKEK.Mγ γ n =
      c • GKEK.Phase.mk e (-μ • e) := by
    simpa [c] using qsNormal_M γ lam1 e
  have hnrepr : n = c • GKEK.Phase.mk (rγ • e) e := rfl
  have hcoeff : c * (-lam1) = -μ * (c * rγ) := by
    rw [← hμr]
    ring
  have hcoeff' : c * lam1 = μ * (c * rγ) := by
    nlinarith only [hcoeff]
  have hcoeff'' : c * lam1 = μ * c * rγ := by
    calc
      c * lam1 = μ * (c * rγ) := hcoeff'
      _ = μ * c * rγ := by ring
  have hMinner : inner ℝ n (GKEK.Mγ γ n) = a := by
    exact qsNormal_inner_M γ lam1 e hγ he
  have hD : Dstar (GKEK.Mγ γ n) = -μ • n := by
    rw [hM, hnrepr]
    apply (WithLp.ext_iff (p := 2)).2
    apply Prod.ext
    · apply (WithLp.ext_iff (p := 2)).2
      simp only [GKEK.Phase.mk, GKEK.Phase.q, WithLp.ofLp_fst, neg_smul,
        WithLp.smul_fst, WithLp.toLp_fst, WithLp.ofLp_smul,
        Matrix.mulVec_smul, hA.2.2.2.1, smul_neg, smul_smul, hcoeff'',
        WithLp.toLp_neg, WithLp.toLp_smul, WithLp.toLp_ofLp,
        WithLp.ofLp_neg, neg_mul, Prod.smul_mk, Prod.neg_mk, Dstar]
    · simp only [GKEK.Phase.mk, GKEK.Phase.p, WithLp.ofLp_snd, neg_smul,
        WithLp.smul_snd, WithLp.toLp_snd, smul_neg, smul_smul, mul_comm,
        neg_mul, WithLp.ofLp_neg, WithLp.ofLp_smul, Prod.smul_mk,
        Prod.neg_mk, Dstar]
  have hDsmul (c : ℝ) (x : GKEK.Phase d) :
      Dstar (c • x) = c • Dstar x := by
    apply (WithLp.ext_iff (p := 2)).2
    apply Prod.ext
    · simp [Dstar, GKEK.Phase.q, GKEK.Phase.mk, Matrix.mulVec_smul]
    · simp [Dstar, GKEK.Phase.p, GKEK.Phase.mk]
  have hDw : Dstar w = -((μ / a : ℝ)) • n := by
    calc
      Dstar w = Dstar (a⁻¹ • GKEK.Mγ γ n) := rfl
      _ = a⁻¹ • Dstar (GKEK.Mγ γ n) := hDsmul _ _
      _ = a⁻¹ • (-μ • n) := by rw [hD]
      _ = (-(μ / a : ℝ)) • n := by
        rw [smul_smul]
        apply congrArg (fun c : ℝ => c • n)
        simp [div_eq_mul_inv]
        ring
  have hnw : inner ℝ n w = 1 := by
    change inner ℝ n (a⁻¹ • GKEK.Mγ γ n) = 1
    rw [inner_smul_right, hMinner]
    exact inv_mul_cancel₀ (ne_of_gt ha)
  have hform : GKEK.hamHessForm A w = inner ℝ w (Dstar w) := by
    simp only [GKEK.hamHessForm, Dstar, GKEK.Phase.q,
      GKEK.Phase.p, GKEK.Phase.mk, WithLp.prod_inner_apply]
    rw [real_inner_comm]
    simp [EuclideanSpace.inner_eq_star_dotProduct]
  refine ⟨hμ, ha, hn, hnp, hμr, hM, hDw, hnw, ?_, ?_⟩
  · rw [hform, hDw, inner_smul_right, real_inner_comm, hnw]
    ring
  · intro v hv
    change inner ℝ (Dstar w) v = 0
    rw [hDw, inner_smul_left, hv]
    simp

end GKEK.Internal.Examples.Quadratic

end
