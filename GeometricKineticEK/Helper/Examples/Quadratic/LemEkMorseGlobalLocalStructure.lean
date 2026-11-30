/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Examples.Quadratic.LemEkMorseGlobalLocalBounds
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # The local sublevel sides at a Morse saddle -/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped Matrix

namespace GKEK.Internal.Examples.Quadratic

private theorem localStructure_mgamma_inner {d : ℕ} (γ : ℝ) (n : GKEK.Phase d) :
    inner ℝ n (GKEK.Mγ γ n) = γ * ‖n.p‖ ^ 2 := by
  rw [GKEK.Mγ, WithLp.prod_inner_apply]
  simp only [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
    inner_add_right, inner_neg_right, inner_smul_right]
  rw [real_inner_comm (n.ofLp.1) (n.ofLp.2)]
  simp

private theorem localStructure_hamHessForm_smul {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) (x : GKEK.Phase d) :
    GKEK.hamHessForm A (t • x) = t ^ 2 * GKEK.hamHessForm A x := by
  simp only [GKEK.hamHessForm, GKEK.Phase.q, GKEK.Phase.p,
    WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, norm_smul, Real.norm_eq_abs, smul_eq_mul]
  rw [mul_pow, sq_abs]
  ring

private theorem localStructure_innerChart {d : ℕ} (γ lam1 : ℝ) (hγ : 0 < γ)
    (e : GKEK.Pos d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (hChart : GKEK.DiffChart γ (GKEK.qsNormal γ lam1 e) E P
      (GKEK.qsDiff γ lam1)) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
    inner ℝ (GKEK.qsNormal γ lam1 e)
      (P (WithLp.toLp 2 (s, y))) = s := by
  let n : GKEK.Phase d := GKEK.qsNormal γ lam1 e
  have hM : inner ℝ n (GKEK.Mγ γ n) = γ * ‖n.p‖ ^ 2 :=
    localStructure_mgamma_inner γ n
  have ha : GKEK.qsDiff γ lam1 = γ * ‖n.p‖ ^ 2 := hChart.2.2.2.1
  have hE : inner ℝ n (E y) = 0 := hChart.2.2.1 y
  rw [hChart.2.2.2.2 s y]
  rw [inner_add_right, inner_smul_right, inner_smul_right, hE, hM, ha]
  simp only [add_zero]
  have hnp : ‖n.p‖ ≠ 0 := ne_of_gt (norm_pos_iff.mpr hChart.2.1)
  have hden : γ * ‖n.p‖ ^ 2 ≠ 0 := by
    exact mul_ne_zero (ne_of_gt hγ) (pow_ne_zero 2 hnp)
  field_simp [hden, hnp]

private theorem localStructure_remainderLine {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (R : ℝ → Y → ℝ) (G : Y → ℝ) (g : ℝ → ℝ)
    (ρ C₂ : ℝ) (hRdiff : ∀ s, Differentiable ℝ (R s))
    (hGhom : ∀ t y, G (t • y) = t ^ 2 * G y)
    (hGnonneg : ∀ y, 0 ≤ G y)
    (hRderiv : ∀ s y, g s < ρ → G y < ρ →
      ‖fderiv ℝ (R s) y‖ ≤ C₂ * (|s| + ‖y‖) ^ 2)
    (hC₂ : 0 ≤ C₂)
    {s : ℝ} {y : Y} (hgs : g s < ρ) (hGy : G y < ρ)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    |R s (t • y) - R s y| ≤ (1 - t) * ‖y‖ * C₂ * (|s| + ‖y‖) ^ 2 := by
  by_cases ht : t = 1
  · subst t
    simp
  · have htlt : t < 1 := lt_of_le_of_ne ht₁ ht
    let f : ℝ → ℝ := fun u => R s (u • y)
    have hcont : ContinuousOn f (Set.Icc t 1) := by
      exact (hRdiff s).continuous.comp_continuousOn (by fun_prop)
    have hdiff : DifferentiableOn ℝ f (Set.Ioo t 1) := by
      intro u hu
      have huDiff : DifferentiableAt ℝ f u := by
        change DifferentiableAt ℝ (R s ∘ fun v : ℝ => v • y) u
        exact (hRdiff s).differentiableAt.comp u
          (differentiableAt_id.smul_const y)
      exact huDiff.differentiableWithinAt
    obtain ⟨u, hu, hmvt⟩ := exists_deriv_eq_slope f htlt hcont hdiff
    have hu₀ : 0 ≤ u := ht₀.trans hu.1.le
    have hu₁ : u ≤ 1 := hu.2.le
    have hG_u : G (u • y) < ρ := by
      rw [hGhom]
      have hu_sq : u ^ 2 ≤ 1 := by nlinarith only [hu₀, hu₁]
      have hmul := mul_le_mul_of_nonneg_right hu_sq (hGnonneg y)
      linarith
    have hderiv_eq : deriv f u = fderiv ℝ (R s) (u • y) y := by
      have hcomp := ((hRdiff s).differentiableAt).hasFDerivAt
        |>.comp_hasDerivAt u ((hasDerivAt_id u).smul_const y)
      change deriv ((R s) ∘ (fun v : ℝ => v • y)) u = _
      have hcomp' : HasDerivAt ((R s) ∘ fun v : ℝ => v • y)
          (fderiv ℝ (R s) (u • y) y) u := by
        convert hcomp using 1 <;> simp
      simpa [f] using hcomp'.deriv
    have hnormuy : ‖u • y‖ ≤ ‖y‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg y) (abs_le.mpr ⟨by linarith, hu₁⟩)
    have hderiv_bound : |deriv f u| ≤
        C₂ * (|s| + ‖y‖) ^ 2 * ‖y‖ := by
      rw [hderiv_eq, ← Real.norm_eq_abs]
      calc
        ‖fderiv ℝ (R s) (u • y) y‖ ≤
            ‖fderiv ℝ (R s) (u • y)‖ * ‖y‖ :=
              (fderiv ℝ (R s) (u • y)).le_opNorm y
        _ ≤ (C₂ * (|s| + ‖u • y‖) ^ 2) * ‖y‖ :=
          mul_le_mul_of_nonneg_right (hRderiv s (u • y) hgs hG_u)
            (norm_nonneg y)
        _ ≤ (C₂ * (|s| + ‖y‖) ^ 2) * ‖y‖ := by
          gcongr
    have hquot : |(f 1 - f t) / (1 - t)| ≤
        C₂ * (|s| + ‖y‖) ^ 2 * ‖y‖ := by
      rw [← hmvt]
      exact hderiv_bound
    have hdiff_bound : |f 1 - f t| ≤
        (C₂ * (|s| + ‖y‖) ^ 2 * ‖y‖) * (1 - t) := by
      have hden : 0 < 1 - t := by linarith
      have hquot' : |f 1 - f t| / (1 - t) ≤
          C₂ * (|s| + ‖y‖) ^ 2 * ‖y‖ := by
        simpa only [abs_div, abs_of_pos hden] using hquot
      exact (div_le_iff₀ hden).mp hquot'
    have hdiff_bound' : |f 1 - f t| ≤
        (1 - t) * ‖y‖ * C₂ * (|s| + ‖y‖) ^ 2 := by
      calc
        |f 1 - f t| ≤ (C₂ * (|s| + ‖y‖) ^ 2 * ‖y‖) * (1 - t) := hdiff_bound
        _ = (1 - t) * ‖y‖ * C₂ * (|s| + ‖y‖) ^ 2 := by ring
    rw [abs_sub_comm]
    simpa [f] using hdiff_bound'

private theorem localStructure_radialSublevel {d : ℕ}
    (U : GKEK.Pos d → ℝ) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (z : GKEK.Phase d) (ρ κ c₁ C₁ C₂ Hs : ℝ)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (Φ : GKEK.Chart (2 * d - 1) → GKEK.Phase d)
    (_hΦ : ∀ s y, Φ (WithLp.toLp 2 (s, y)) = z + P (WithLp.toLp 2 (s, y)))
    (hRdef : ∀ s y, GKEK.ham U (Φ (WithLp.toLp 2 (s, y))) =
      Hs - g s + G y + R s y)
    (hg : ∀ s, g s = κ * s ^ 2)
    (hGhom : ∀ t y, G (t • y) = t ^ 2 * G y)
    (hGnonneg : ∀ y, 0 ≤ G y)
    (hGlo : ∀ y, c₁ * ‖y‖ ^ 2 ≤ G y)
    (hGup : ∀ y, G y ≤ C₁ * ‖y‖ ^ 2)
    (henergyLower : ∀ s y, g s < ρ → G y < ρ →
      Hs - (9 / 8 : ℝ) * g s + (7 / 8 : ℝ) * G y ≤
        GKEK.ham U (Φ (WithLp.toLp 2 (s, y))))
    (henergyUpper : ∀ s y, g s < ρ → G y < ρ →
      GKEK.ham U (Φ (WithLp.toLp 2 (s, y))) ≤
        Hs - (7 / 8 : ℝ) * g s + (9 / 8 : ℝ) * G y)
    (hRdiff : ∀ s, Differentiable ℝ (R s))
    (hRderiv : ∀ s y, g s < ρ → G y < ρ →
      ‖fderiv ℝ (R s) y‖ ≤ C₂ * (|s| + ‖y‖) ^ 2)
    (_hs : 0 < ρ) (hκ : 0 < κ) (hc₁ : 0 < c₁)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ c₁ / (4 * (C₂ + 1)))
    (hδone : δ ≤ 1)
    (hδ₂ : δ ≤ κ / (4 * C₁ * (4 * C₂ / c₁ + 1) ^ 2))
    (hρcoord : ρ ≤ κ * δ ^ 2) (hρtrans : ρ ≤ c₁ * δ ^ 2)
    {s : ℝ} {y : EuclideanSpace ℝ (Fin (2 * d - 1))}
    (hgs : g s < ρ) (hGy : G y < ρ)
    (hsub : GKEK.ham U (Φ (WithLp.toLp 2 (s, y))) < Hs)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    GKEK.ham U (Φ (WithLp.toLp 2 (s, t • y))) < Hs := by
  have hsquare : s ^ 2 < δ ^ 2 := by
    rw [hg s] at hgs
    exact (mul_lt_mul_iff_of_pos_left hκ).mp (lt_of_lt_of_le hgs hρcoord)
  have hsabs : |s| < δ :=
    (sq_lt_sq₀ (abs_nonneg s) (le_of_lt hδ₀)).mp (by simpa [sq_abs] using hsquare)
  have hysquare : ‖y‖ ^ 2 < δ ^ 2 := by
    have hlt : c₁ * ‖y‖ ^ 2 < c₁ * δ ^ 2 :=
      lt_of_le_of_lt (hGlo y) (lt_of_lt_of_le hGy hρtrans)
    exact (mul_lt_mul_iff_of_pos_left hc₁).mp hlt
  have hynorm : ‖y‖ < δ :=
    (sq_lt_sq₀ (norm_nonneg y) (le_of_lt hδ₀)).mp hysquare
  have hGs : 0 ≤ g s := by rw [hg s]; positivity
  have hGty : G (t • y) < ρ := by
    rw [hGhom]
    have htSq : t ^ 2 ≤ 1 := by nlinarith only [ht₀, ht₁]
    have hmul := mul_le_mul_of_nonneg_right htSq (hGnonneg y)
    linarith
  have hsne : s ≠ 0 := by
    intro hs0
    have hGstrict : G y < 0 := by
      have hlow := henergyLower s y hgs hGy
      rw [hg s, hs0] at hlow
      rw [hs0] at hsub
      norm_num at hlow
      linarith
    exact not_lt_of_ge (hGnonneg y) hGstrict
  have hRline := localStructure_remainderLine R G g ρ C₂ hRdiff hGhom hGnonneg
    hRderiv (le_of_lt hC₂) hgs hGy ht₀ ht₁
  have hGdrop : G (t • y) - G y ≤ -(1 - t) * c₁ * ‖y‖ ^ 2 := by
    rw [hGhom]
    have hfactor : t ^ 2 - 1 ≤ -(1 - t) := by nlinarith only [ht₀, ht₁]
    calc
      t ^ 2 * G y - G y = (t ^ 2 - 1) * G y := by ring
      _ ≤ -(1 - t) * G y := mul_le_mul_of_nonneg_right hfactor (hGnonneg y)
      _ ≤ -(1 - t) * (c₁ * ‖y‖ ^ 2) := by
        apply mul_le_mul_of_nonpos_left (hGlo y) (by nlinarith only [ht₁])
      _ = -(1 - t) * c₁ * ‖y‖ ^ 2 := by ring
  have hsumSq : (|s| + ‖y‖) ^ 2 ≤ 2 * (s ^ 2 + ‖y‖ ^ 2) := by
    nlinarith only [sq_nonneg (|s| - ‖y‖), sq_abs s, sq_nonneg ‖y‖]
  have hsumBound : (|s| + ‖y‖) ^ 2 ≤ 2 * s ^ 2 + 2 * δ * ‖y‖ := by
    calc
      (|s| + ‖y‖) ^ 2 ≤ 2 * (s ^ 2 + ‖y‖ ^ 2) := hsumSq
      _ ≤ 2 * s ^ 2 + 2 * δ * ‖y‖ := by
        have hyy : ‖y‖ ^ 2 ≤ δ * ‖y‖ := by nlinarith only [hynorm, norm_nonneg y]
        nlinarith only [hyy]
  have hRterm : |R s (t • y) - R s y| ≤
      (1 - t) * ‖y‖ * C₂ * (2 * s ^ 2 + 2 * δ * ‖y‖) := by
    calc
      |R s (t • y) - R s y| ≤ (1 - t) * ‖y‖ * C₂ * (|s| + ‖y‖) ^ 2 := hRline
      _ ≤ (1 - t) * ‖y‖ * C₂ * (2 * s ^ 2 + 2 * δ * ‖y‖) := by
        gcongr
  have hdeltaAbsorb : 2 * C₂ * δ ≤ c₁ / 2 := by
    have hC₂₀ : 0 ≤ C₂ := le_of_lt hC₂
    have hratio : C₂ / (2 * (C₂ + 1)) ≤ (1 : ℝ) / 2 := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * (C₂ + 1))).2
      nlinarith only [hC₂₀]
    calc
      2 * C₂ * δ ≤ 2 * C₂ * (c₁ / (4 * (C₂ + 1))) :=
        mul_le_mul_of_nonneg_left hδ₁ (by positivity)
      _ = c₁ * (C₂ / (2 * (C₂ + 1))) := by field_simp; ring
      _ ≤ c₁ * ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hratio (le_of_lt hc₁)
      _ = c₁ / 2 := by ring
  by_cases hlarge : 2 * C₂ * s ^ 2 ≤ c₁ / 2 * ‖y‖
  · have hRupper : R s (t • y) - R s y ≤
        (1 - t) * ‖y‖ * C₂ * (2 * s ^ 2 + 2 * δ * ‖y‖) :=
          le_trans (le_abs_self (R s (t • y) - R s y)) hRterm
    have hbracket : -(c₁ / 2) * ‖y‖ + 2 * C₂ * s ^ 2 ≤ 0 := by
      nlinarith only [hlarge]
    have hdiff : G (t • y) - G y + (R s (t • y) - R s y) ≤ 0 := by
      calc
        G (t • y) - G y + (R s (t • y) - R s y) ≤
            -(1 - t) * c₁ * ‖y‖ ^ 2 +
              (1 - t) * ‖y‖ * C₂ * (2 * s ^ 2 + 2 * δ * ‖y‖) :=
          add_le_add hGdrop hRupper
        _ = (1 - t) * ‖y‖ *
              (-(c₁ / 2) * ‖y‖ + 2 * C₂ * s ^ 2 +
                (2 * C₂ * δ - c₁ / 2) * ‖y‖) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (by linarith [ht₁]) (norm_nonneg y))
          (by nlinarith only [hbracket, hdeltaAbsorb, norm_nonneg y])
    have hidentity : GKEK.ham U (Φ (WithLp.toLp 2 (s, t • y))) -
        GKEK.ham U (Φ (WithLp.toLp 2 (s, y))) =
        G (t • y) - G y + (R s (t • y) - R s y) := by
      rw [hRdef s (t • y), hRdef s y]
      ring
    have hstep : GKEK.ham U (Φ (WithLp.toLp 2 (s, t • y))) ≤
        GKEK.ham U (Φ (WithLp.toLp 2 (s, y))) := by
      linarith [hidentity, hdiff]
    exact lt_of_le_of_lt hstep hsub
  · have hySmall : ‖y‖ < (4 * C₂ / c₁) * s ^ 2 := by
      by_contra hnot
      have hnot' : c₁ / 2 * ‖y‖ < 2 * C₂ * s ^ 2 := lt_of_not_ge hlarge
      have hscaled := mul_lt_mul_of_pos_left hnot' (by positivity : 0 < 2 / c₁)
      have hleft : 2 / c₁ * (c₁ / 2 * ‖y‖) = ‖y‖ := by
        field_simp [ne_of_gt hc₁]
      have hright : 2 / c₁ * (2 * C₂ * s ^ 2) = (4 * C₂ / c₁) * s ^ 2 := by ring
      rw [hleft, hright] at hscaled
      exact hnot hscaled
    have hupper := henergyUpper s (t • y) hgs hGty
    have hGsmall : G (t • y) ≤ C₁ * ((4 * C₂ / c₁) * s ^ 2) ^ 2 := by
      have hnormty : ‖t • y‖ ≤ ‖y‖ := by
        rw [norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg y)
          (abs_le.mpr ⟨by linarith [ht₀], ht₁⟩)
      have hKnonneg : 0 ≤ (4 * C₂ / c₁) * s ^ 2 := by positivity
      have hnormSq : ‖t • y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        nlinarith only [hnormty, norm_nonneg (t • y), norm_nonneg y]
      have hySq : ‖y‖ ^ 2 ≤ ((4 * C₂ / c₁) * s ^ 2) ^ 2 := by
        exact (sq_le_sq₀ (norm_nonneg y) hKnonneg).2 (le_of_lt hySmall)
      calc
        G (t • y) ≤ C₁ * ‖t • y‖ ^ 2 := hGup (t • y)
        _ ≤ C₁ * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_left hnormSq (le_of_lt hC₁)
        _ ≤ C₁ * ((4 * C₂ / c₁) * s ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left hySq (le_of_lt hC₁)
    have hsmallCoeff : (9 / 8 : ℝ) * C₁ * (4 * C₂ / c₁) ^ 2 * s ^ 2 <
        (7 / 8 : ℝ) * κ := by
      have hδbound := hδ₂
      have hδ₁' : 0 < δ := hδ₀
      have hδsmall : δ ^ 2 ≤ κ / (4 * C₁ * (4 * C₂ / c₁ + 1) ^ 2) := by
        calc
          δ ^ 2 ≤ δ := by nlinarith only [hδ₀, hδone]
          _ ≤ κ / (4 * C₁ * (4 * C₂ / c₁ + 1) ^ 2) := hδ₂
      have hsδ : s ^ 2 < δ ^ 2 := hsquare
      have hratio : (4 * C₂ / c₁) ^ 2 ≤ (4 * C₂ / c₁ + 1) ^ 2 := by
        have hpos : 0 ≤ 4 * C₂ / c₁ := by positivity
        nlinarith only [hpos]
      have hcoeff : C₁ * (4 * C₂ / c₁) ^ 2 * s ^ 2 ≤ κ / 4 := by
        calc
          C₁ * (4 * C₂ / c₁) ^ 2 * s ^ 2 ≤
              C₁ * (4 * C₂ / c₁) ^ 2 * δ ^ 2 := by gcongr
          _ ≤ C₁ * (4 * C₂ / c₁ + 1) ^ 2 * δ ^ 2 := by gcongr
          _ ≤ C₁ * (4 * C₂ / c₁ + 1) ^ 2 *
              (κ / (4 * C₁ * (4 * C₂ / c₁ + 1) ^ 2)) := by gcongr
          _ = κ / 4 := by field_simp
      have hκpos : 0 < κ := hκ
      nlinarith only [hcoeff, hκpos]
    have hstrict : Hs - (7 / 8 : ℝ) * g s + (9 / 8 : ℝ) * G (t • y) < Hs := by
      rw [hg s]
      have hsSqPos : 0 < s ^ 2 := sq_pos_of_ne_zero hsne
      calc
        Hs - (7 / 8 : ℝ) * (κ * s ^ 2) + (9 / 8 : ℝ) * G (t • y) ≤
            Hs - (7 / 8 : ℝ) * (κ * s ^ 2) +
              (9 / 8 : ℝ) * C₁ * ((4 * C₂ / c₁) * s ^ 2) ^ 2 := by
                calc
                  _ ≤ Hs - (7 / 8 : ℝ) * (κ * s ^ 2) +
                      (9 / 8 : ℝ) * (C₁ * ((4 * C₂ / c₁) * s ^ 2) ^ 2) := by
                    have hmul : (9 / 8 : ℝ) * G (t • y) ≤
                        (9 / 8 : ℝ) * (C₁ * ((4 * C₂ / c₁) * s ^ 2) ^ 2) :=
                      mul_le_mul_of_nonneg_left hGsmall (by norm_num)
                    exact add_le_add (le_rfl) hmul
                  _ = _ := by ring
        _ < Hs := by
          have hsq : ((4 * C₂ / c₁) * s ^ 2) ^ 2 =
              (4 * C₂ / c₁) ^ 2 * s ^ 2 * s ^ 2 := by ring
          rw [hsq]
          nlinarith only [hsmallCoeff, hsSqPos]
    exact lt_of_le_of_lt hupper hstrict

private theorem localStructure_radialContinuous {d : ℕ}
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (z : GKEK.Phase d)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
    Continuous (fun t : ℝ => z + P (WithLp.toLp 2 (s, t • y))) := by
  exact continuous_const.add (P.continuous.comp (by fun_prop))

-- The final proof combines two path-connectedness constructions with the coordinate estimates.
set_option maxHeartbeats 400000 in
-- Both path-connectedness constructions expand long chart and sublevel expressions.
/-- The local structure step in the proof of Lemma (lem:ek-morse-global): after shrinking the
quadratic profile box, each strict sublevel side is connected and both sides accumulate at the
saddle. -/
theorem lemEkMorseGlobalLocalStructure {d : ℕ} (U : GKEK.Pos d → ℝ)
    (qa qb qs : GKEK.Pos d) (lam1 : ℝ) (e₀ e : GKEK.Pos d)
    (hM : GKEK.MorseDoubleWell U qa qb qs lam1 e₀)
    (he : e = e₀ ∨ e = -e₀) (γ : ℝ) (hγ : 0 < γ)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (hChart : GKEK.DiffChart γ (GKEK.qsNormal γ lam1 e) E P
      (GKEK.qsDiff γ lam1)) :
    let A := GKEK.hessMat U qs
    let Hs := GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)
    let μ := GKEK.qsRate γ lam1
    let a := GKEK.qsDiff γ lam1
    let z : GKEK.Phase d := GKEK.Phase.mk qs 0
    let n := GKEK.qsNormal γ lam1 e
    let g : ℝ → ℝ := fun s => μ / (2 * a) * s ^ 2
    let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
      fun y => (1 / 2) * GKEK.hamHessForm A (E y)
    let Φ : GKEK.Chart (2 * d - 1) → GKEK.Phase d := fun c => z + P c
    let Uρ : ℝ → Set (GKEK.Phase d) := fun ρ =>
      Φ '' (WithLp.toLp 2 '' ({s | g s < ρ} ×ˢ {y | G y < ρ}))
    let sOf : GKEK.Phase d → ℝ := fun x => inner ℝ n (x - z)
    ∃ ρ₁ C₃ : ℝ, 0 < ρ₁ ∧ 0 < C₃ ∧
      (∀ x ∈ Uρ ρ₁, GKEK.ham U x < Hs → let c := P.symm (x - z);
        (WithLp.ofLp c).1 ≠ 0 ∧ ‖(WithLp.ofLp c).2‖ ≤ C₃ * |(WithLp.ofLp c).1|) ∧
      (let Sminus : Set (GKEK.Phase d) :=
          Uρ ρ₁ ∩ {x | GKEK.ham U x < Hs} ∩ {x | sOf x < 0}
       let Splus : Set (GKEK.Phase d) :=
          Uρ ρ₁ ∩ {x | GKEK.ham U x < Hs} ∩ {x | 0 < sOf x}
       IsConnected Sminus ∧ IsConnected Splus ∧
         z ∈ closure Sminus ∩ closure Splus) := by
  classical
  let A := GKEK.hessMat U qs
  let Hs := GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)
  let μ := GKEK.qsRate γ lam1
  let a := GKEK.qsDiff γ lam1
  let z : GKEK.Phase d := GKEK.Phase.mk qs 0
  let n : GKEK.Phase d := GKEK.qsNormal γ lam1 e
  let g : ℝ → ℝ := fun s => μ / (2 * a) * s ^ 2
  let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
    fun y => (1 / 2) * GKEK.hamHessForm A (E y)
  let Φ : GKEK.Chart (2 * d - 1) → GKEK.Phase d := fun c => z + P c
  let Uρ : ℝ → Set (GKEK.Phase d) :=
    fun ρ => Φ '' (WithLp.toLp 2 '' ({s | g s < ρ} ×ˢ {y | G y < ρ}))
  let sOf : GKEK.Phase d → ℝ := fun x => inner ℝ n (x - z)
  have hBounds := lemEkMorseGlobalLocalBounds U qa qb qs lam1 e₀ e hM he γ hγ E P hChart
  rcases hBounds with
    ⟨c₁, C₁, C₂, ρ₀, hc₁, hC₁, hC₂, hρ₀, hGbounds, hD, hRbound,
      hqa, hqb, henergy⟩
  have hμ : 0 < μ := by
    have hlam : 0 < lam1 := hM.index.2.1
    dsimp [μ, GKEK.qsRate]
    have hroot : γ < Real.sqrt (γ ^ 2 + 4 * lam1) := by
      apply Real.lt_sqrt_of_sq_lt
      nlinarith only [hγ, hlam]
    linarith
  have ha : 0 < a := by
    have hneq : (GKEK.qsNormal γ lam1 e).p ≠ 0 := hChart.2.1
    have haEq : a = γ * ‖(GKEK.qsNormal γ lam1 e).p‖ ^ 2 := hChart.2.2.2.1
    rw [haEq]
    exact mul_pos hγ (sq_pos_of_pos (norm_pos_iff.mpr hneq))
  let κ : ℝ := μ / (2 * a)
  have hκ : 0 < κ := by
    dsimp [κ]
    exact div_pos hμ (mul_pos (by norm_num) ha)
  have hg : ∀ s, g s = κ * s ^ 2 := by
    intro s
    simp [g, κ]
  have hGhom : ∀ (t : ℝ) y, G (t • y) = t ^ 2 * G y := by
    intro t y
    dsimp [G]
    rw [map_smul]
    rw [localStructure_hamHessForm_smul]
    ring
  have hGnonneg : ∀ y, 0 ≤ G y := by
    intro y
    exact le_trans (by positivity) (hGbounds y).1
  have hGzero : G 0 = 0 := by
    simp [G, GKEK.hamHessForm, GKEK.Phase.q, GKEK.Phase.p]
  let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
    fun s y => GKEK.ham U (Φ (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
  have hRderiv : ∀ s y, g s < ρ₀ → G y < ρ₀ →
      ‖fderiv ℝ (R s) y‖ ≤ C₂ * (|s| + ‖y‖) ^ 2 := by
    intro s y hs hy
    simpa [R, Φ, z, Hs, g, G] using hD s y hs hy
  have hUdiff : Differentiable ℝ U := hM.c2.differentiable (by norm_num)
  have hHamDiff : Differentiable ℝ (GKEK.ham U) := by
    let qProj : GKEK.Phase d →L[ℝ] GKEK.Pos d :=
      WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
    let pProj : GKEK.Phase d →L[ℝ] GKEK.Pos d :=
      WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
    have hqdiff : Differentiable ℝ (fun x : GKEK.Phase d => x.q) := by
      change Differentiable ℝ (fun x => qProj x)
      exact qProj.differentiable
    have hpDiff : Differentiable ℝ (fun x : GKEK.Phase d => x.p) := by
      change Differentiable ℝ (fun x => pProj x)
      exact pProj.differentiable
    have hpotential := hUdiff.comp hqdiff
    have hkinetic : Differentiable ℝ (fun x : GKEK.Phase d => ‖x.p‖ ^ 2) := by
      change Differentiable ℝ (fun x => ‖pProj x‖ ^ 2)
      exact Differentiable.norm_sq ℝ hpDiff
    have hkinetic' : Differentiable ℝ (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) := by
      have hmul := hkinetic.const_mul (1 / 2 : ℝ)
      simpa [div_eq_mul_inv, mul_comm] using hmul
    change Differentiable ℝ (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    exact hpotential.add hkinetic'
  have hGdiff : Differentiable ℝ G := by
    let qProj : GKEK.Phase d →L[ℝ] GKEK.Pos d :=
      WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
    let pProj : GKEK.Phase d →L[ℝ] GKEK.Pos d :=
      WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
    let Aop : GKEK.Pos d →L[ℝ] GKEK.Pos d :=
      (Matrix.toEuclideanLin A).toContinuousLinearMap
    have hq : Differentiable ℝ (fun x : GKEK.Phase d => x.q) := by
      change Differentiable ℝ (fun x => qProj x)
      exact qProj.differentiable
    have hp : Differentiable ℝ (fun x : GKEK.Phase d => x.p) := by
      change Differentiable ℝ (fun x => pProj x)
      exact pProj.differentiable
    have hAq : Differentiable ℝ (fun x : GKEK.Phase d => Aop x.q) :=
      Aop.differentiable.comp hq
    have hinner : Differentiable ℝ
        (fun x : GKEK.Phase d => inner ℝ x.q (Aop x.q)) := hq.inner ℝ hAq
    have hnorm : Differentiable ℝ (fun x : GKEK.Phase d => ‖x.p‖ ^ 2) :=
      Differentiable.norm_sq ℝ hp
    have hrepr : GKEK.hamHessForm A =
        fun x => inner ℝ x.q (Aop x.q) + ‖x.p‖ ^ 2 := by
      funext x
      change WithLp.ofLp x.q ⬝ᵥ A *ᵥ WithLp.ofLp x.q + ‖x.p‖ ^ 2 = _
      dsimp [Aop]
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_comm]
    change Differentiable ℝ
      (fun y => (1 / 2 : ℝ) * GKEK.hamHessForm A (E y))
    rw [hrepr]
    have hEdiff : Differentiable ℝ E := E.toContinuousLinearMap.differentiable
    have hinnerE : Differentiable ℝ (fun y => inner ℝ (E y).q (Aop (E y).q)) :=
      hinner.comp hEdiff
    have hnormE : Differentiable ℝ (fun y => ‖(E y).p‖ ^ 2) :=
      hnorm.comp hEdiff
    exact (hinnerE.add hnormE).const_mul (1 / 2 : ℝ)
  have hRdiff : ∀ s, Differentiable ℝ (R s) := by
    intro s
    have hcoordDiff : Differentiable ℝ
        (fun y => Φ (WithLp.toLp 2 (s, y))) := by
      let base : GKEK.Chart (2 * d - 1) := WithLp.toLp 2 (s, 0)
      let lin : EuclideanSpace ℝ (Fin (2 * d - 1)) →L[ℝ] GKEK.Chart (2 * d - 1) :=
        (WithLp.linearEquiv 2 ℝ
          (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)))).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin (2 * d - 1))))
      let coord : EuclideanSpace ℝ (Fin (2 * d - 1)) →L[ℝ] GKEK.Phase d :=
        P.toContinuousLinearMap.comp lin
      have hcoords (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
          WithLp.toLp 2 (s, y) = base + lin y := by
        apply (WithLp.ext_iff (p := 2)).2
        apply Prod.ext <;> simp [base, lin, ContinuousLinearMap.comp_apply]
      have hΦcoords (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
          Φ (WithLp.toLp 2 (s, y)) = (z + P base) + coord y := by
        rw [hcoords y]
        change z + P (base + lin y) = (z + P base) + coord y
        rw [map_add]
        simp [coord, add_assoc]
      have hfun : (fun y : EuclideanSpace ℝ (Fin (2 * d - 1)) =>
          Φ (WithLp.toLp 2 (s, y))) = fun y => (z + P base) + coord y :=
        funext hΦcoords
      rw [hfun]
      exact (differentiable_const _).add coord.differentiable
    have hhamComp : Differentiable ℝ
        (fun y => GKEK.ham U (Φ (WithLp.toLp 2 (s, y)))) := hHamDiff.comp hcoordDiff
    have hright : Differentiable ℝ (fun y => Hs - g s + G y) := by
      exact (differentiable_const (Hs - g s)).add hGdiff
    change Differentiable ℝ
      (fun y => GKEK.ham U (Φ (WithLp.toLp 2 (s, y))) - (Hs - g s + G y))
    exact hhamComp.sub hright
  let K : ℝ := 4 * C₂ / c₁
  let δ : ℝ := min 1 (min (c₁ / (4 * (C₂ + 1)))
    (κ / (4 * C₁ * (K + 1) ^ 2)))
  have hδ : 0 < δ := by
    dsimp [δ, K]
    positivity
  have hδone : δ ≤ 1 := by
    dsimp [δ]
    exact min_le_left _ _
  have hδabsorb : δ ≤ c₁ / (4 * (C₂ + 1)) := by
    dsimp [δ]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hδsmall : δ ≤ κ / (4 * C₁ * (K + 1) ^ 2) := by
    dsimp [δ]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  let ρ : ℝ := min 1 (min ρ₀ (min (κ * δ ^ 2) (c₁ * δ ^ 2)))
  have hρ : 0 < ρ := by
    dsimp [ρ]
    positivity
  have hρone : ρ ≤ 1 := by dsimp [ρ]; exact min_le_left _ _
  have hρ₀' : ρ ≤ ρ₀ := by
    dsimp [ρ]
    exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) le_rfl)
  have hρcoord : ρ ≤ κ * δ ^ 2 := by
    dsimp [ρ]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hρtrans : ρ ≤ c₁ * δ ^ 2 := by
    dsimp [ρ]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hEnergyLower : ∀ s y, g s < ρ → G y < ρ →
      Hs - (9 / 8 : ℝ) * g s + (7 / 8 : ℝ) * G y ≤
        GKEK.ham U (Φ (WithLp.toLp 2 (s, y))) := by
    intro s y hs hy
    exact (henergy s y (lt_of_lt_of_le hs hρ₀') (lt_of_lt_of_le hy hρ₀')).1
  have hEnergyUpper : ∀ s y, g s < ρ → G y < ρ →
      GKEK.ham U (Φ (WithLp.toLp 2 (s, y))) ≤
        Hs - (7 / 8 : ℝ) * g s + (9 / 8 : ℝ) * G y := by
    intro s y hs hy
    exact (henergy s y (lt_of_lt_of_le hs hρ₀') (lt_of_lt_of_le hy hρ₀')).2
  have hRderiv' : ∀ s y, g s < ρ → G y < ρ →
      ‖fderiv ℝ (R s) y‖ ≤ C₂ * (|s| + ‖y‖) ^ 2 := by
    intro s y hs hy
    exact hRderiv s y (lt_of_lt_of_le hs hρ₀') (lt_of_lt_of_le hy hρ₀')
  have hΦform : ∀ s y, Φ (WithLp.toLp 2 (s, y)) = z + P (WithLp.toLp 2 (s, y)) := by
    intro s y
    rfl
  have hEnergyFormula : ∀ s y,
      GKEK.ham U (Φ (WithLp.toLp 2 (s, y))) = Hs - g s + G y + R s y := by
    intro s y
    dsimp [R]
    ring
  have hcoord : ∀ x ∈ Uρ ρ, ∃ s y, g s < ρ ∧ G y < ρ ∧
      x = Φ (WithLp.toLp 2 (s, y)) := by
    intro x hx
    rcases hx with ⟨c, ⟨v, hv, hvc⟩, hxc⟩
    rcases v with ⟨s, y⟩
    have hp : g s < ρ ∧ G y < ρ := by
      simpa only [Set.mem_prod, Set.mem_ofPred_eq] using hv
    refine ⟨s, y, hp.1, hp.2, ?_⟩
    calc
      x = Φ c := hxc.symm
      _ = Φ (WithLp.toLp 2 (s, y)) := by rw [hvc]
  have hBoxMem : ∀ s y, g s < ρ → G y < ρ →
      Φ (WithLp.toLp 2 (s, y)) ∈ Uρ ρ := by
    intro s y hs hy
    exact ⟨WithLp.toLp 2 (s, y), ⟨(s, y), ⟨hs, hy⟩, rfl⟩, rfl⟩
  have hsOfChart : ∀ s y,
      sOf (Φ (WithLp.toLp 2 (s, y))) = s := by
    intro s y
    change inner ℝ n ((z + P (WithLp.toLp 2 (s, y))) - z) = s
    rw [add_sub_cancel_left]
    exact localStructure_innerChart γ lam1 hγ e E P hChart s y
  let C₃ : ℝ := 1 + 9 * κ / (7 * c₁)
  have hC₃ : 0 < C₃ := by
    dsimp [C₃]
    positivity
  have hcoordBound : ∀ x ∈ Uρ ρ, GKEK.ham U x < Hs →
      let c := P.symm (x - z)
      (WithLp.ofLp c).1 ≠ 0 ∧ ‖(WithLp.ofLp c).2‖ ≤ C₃ * |(WithLp.ofLp c).1| := by
    intro x hx hxH
    obtain ⟨s, y, hgs, hGy, hxEq⟩ := hcoord x hx
    rw [hxEq] at hxH
    have hlow := hEnergyLower s y hgs hGy
    have hGlt : G y < (9 / 7 : ℝ) * g s := by
      linarith [hlow, hxH]
    have hsne : s ≠ 0 := by
      intro hs0
      have hGlt' : G y < 0 := by rw [hg s, hs0] at hGlt; nlinarith
      exact not_lt_of_ge (hGnonneg y) hGlt'
    have hnormsq : ‖y‖ ^ 2 < (9 * κ / (7 * c₁)) * s ^ 2 := by
      have h := hGbounds y |>.1
      rw [hg s] at hGlt
      have hbound : c₁ * ‖y‖ ^ 2 < (9 / 7 : ℝ) * (κ * s ^ 2) := lt_of_le_of_lt h hGlt
      have hdiv : ‖y‖ ^ 2 < ((9 / 7 : ℝ) * (κ * s ^ 2)) / c₁ :=
        (lt_div_iff₀ hc₁).2 ((mul_comm _ c₁).trans_lt hbound)
      have htarget : ((9 / 7 : ℝ) * (κ * s ^ 2)) / c₁ =
          (9 * κ / (7 * c₁)) * s ^ 2 := by field_simp [ne_of_gt hc₁]
      rw [htarget] at hdiv
      exact hdiv
    have hC₃sq : 9 * κ / (7 * c₁) ≤ C₃ ^ 2 := by
      dsimp [C₃]
      nlinarith [sq_nonneg (9 * κ / (7 * c₁))]
    have hnormsq' : ‖y‖ ^ 2 ≤ (C₃ * |s|) ^ 2 := by
      rw [mul_pow, sq_abs]
      nlinarith only [hnormsq, hC₃sq, sq_nonneg s]
    have hnorm : ‖y‖ ≤ C₃ * |s| :=
      (sq_le_sq₀ (norm_nonneg y) (mul_nonneg (le_of_lt hC₃) (abs_nonneg s))).mp hnormsq'
    have hc : P.symm (x - z) = WithLp.toLp 2 (s, y) := by
      rw [hxEq]
      simp [Φ]
    have hscoord : (WithLp.ofLp (P.symm (x - z))).1 = s := by rw [hc]
    have hycoord : (WithLp.ofLp (P.symm (x - z))).2 = y := by rw [hc]
    change (WithLp.ofLp (P.symm (x - z))).1 ≠ 0 ∧
      ‖(WithLp.ofLp (P.symm (x - z))).2‖ ≤ C₃ * |(WithLp.ofLp (P.symm (x - z))).1|
    rw [hscoord, hycoord]
    exact ⟨hsne, hnorm⟩
  let Sminus : Set (GKEK.Phase d) := Uρ ρ ∩ {x | GKEK.ham U x < Hs} ∩ {x | sOf x < 0}
  let Splus : Set (GKEK.Phase d) := Uρ ρ ∩ {x | GKEK.ham U x < Hs} ∩ {x | 0 < sOf x}
  have hGconv : ConvexOn ℝ Set.univ g := by
    have hsq : ConvexOn ℝ Set.univ (fun s : ℝ => s ^ 2) :=
      Even.convexOn_pow (n := 2) ⟨1, by norm_num⟩
    simpa [g, κ] using hsq.smul (le_of_lt hκ)
  let yzero : EuclideanSpace ℝ (Fin (2 * d - 1)) := 0
  have hAxisPath : ∀ s₁ s₂, g s₁ < ρ → g s₂ < ρ →
      (∀ t ∈ unitInterval, (1 - t) * s₁ + t * s₂ < 0) →
      JoinedIn Sminus (Φ (WithLp.toLp 2 (s₁, yzero)))
        (Φ (WithLp.toLp 2 (s₂, yzero))) := by
    intro s₁ s₂ hs₁ hs₂ hsign
    apply JoinedIn.ofLine (f := fun t =>
      Φ (WithLp.toLp 2 ((1 - t) * s₁ + t * s₂, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) )
    · fun_prop
    · simp [yzero]
    · simp [yzero]
    · rintro x ⟨t, ht, rfl⟩
      have ht' : t ∈ unitInterval := ht
      let s := (1 - t) * s₁ + t * s₂
      have hconv : g s ≤ max (g s₁) (g s₂) := by
        simpa [s, smul_eq_mul] using
          hGconv.le_on_segment' (Set.mem_univ s₁) (Set.mem_univ s₂)
            (by linarith [ht'.2] : 0 ≤ (1 - t)) ht'.1 (by ring : (1 - t) + t = 1)
      have hgs : g s < ρ := lt_of_le_of_lt hconv (max_lt_iff.mpr ⟨hs₁, hs₂⟩)
      have hsneg : s < 0 := hsign t ht'
      have hsne : s ≠ 0 := ne_of_lt hsneg
      have hham : GKEK.ham U (Φ (WithLp.toLp 2 (s, 0))) < Hs := by
        have hupper := hEnergyUpper s 0 hgs (by rw [hGzero]; exact hρ)
        have hgpos : 0 < g s := by
          rw [hg s]
          exact mul_pos hκ (sq_pos_of_ne_zero hsne)
        rw [hGzero] at hupper
        linarith
      refine ⟨⟨hBoxMem s 0 hgs (by rw [hGzero]; exact hρ), hham⟩, ?_⟩
      simpa [s, hsOfChart] using hsneg
  have hNegPathConnected : IsPathConnected Sminus := by
    let s₀ : ℝ := Real.sqrt (ρ / (2 * κ))
    have hs₀ : 0 < s₀ := by
      dsimp [s₀]
      exact Real.sqrt_pos.2 (div_pos hρ (by positivity))
    have hs₀sq : s₀ ^ 2 = ρ / (2 * κ) := by
      dsimp [s₀]
      rw [Real.sq_sqrt]
      positivity
    have hg₀ : g (-s₀) < ρ := by
      rw [hg, neg_sq, hs₀sq]
      have hκne : κ ≠ 0 := ne_of_gt hκ
      field_simp
      nlinarith only [hρ]
    have hseedHam : GKEK.ham U (Φ (WithLp.toLp 2 (-s₀, yzero))) < Hs := by
      have hupper := hEnergyUpper (-s₀) 0 hg₀ (by rw [hGzero]; exact hρ)
      have hgpos : 0 < g (-s₀) := by
        rw [hg]
        exact mul_pos hκ (sq_pos_of_ne_zero (by linarith : -s₀ ≠ 0))
      rw [hGzero] at hupper
      linarith
    have hseed : Φ (WithLp.toLp 2 (-s₀, yzero)) ∈ Sminus := by
      refine ⟨⟨hBoxMem (-s₀) 0 hg₀ (by rw [hGzero]; exact hρ), hseedHam⟩, ?_⟩
      change sOf (Φ (WithLp.toLp 2 (-s₀, 0))) < 0
      rw [hsOfChart (-s₀) 0]
      linarith
    apply isPathConnected_iff.mpr
    refine ⟨⟨_, hseed⟩, ?_⟩
    intro x hx y hy
    rcases hx with ⟨⟨hxBox, hxHam⟩, hxsign⟩
    rcases hy with ⟨⟨hyBox, hyHam⟩, hysign⟩
    obtain ⟨sx, yx, hgsx, hGyx, rfl⟩ := hcoord x hxBox
    obtain ⟨sy, yy, hgsy, hGyy, rfl⟩ := hcoord y hyBox
    have hsx : sx < 0 := by
      have hsign' : sOf (Φ (WithLp.toLp 2 (sx, yx))) < 0 := by simpa using hxsign
      rw [hsOfChart sx yx] at hsign'
      exact hsign'
    have hsy : sy < 0 := by
      have hsign' : sOf (Φ (WithLp.toLp 2 (sy, yy))) < 0 := by simpa using hysign
      rw [hsOfChart sy yy] at hsign'
      exact hsign'
    have hradX : JoinedIn Sminus
        (Φ (WithLp.toLp 2 (sx, yx)))
        (Φ (WithLp.toLp 2 (sx, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))))) := by
      have hAxisToX : JoinedIn Sminus
          (Φ (WithLp.toLp 2 (sx, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))))
          (Φ (WithLp.toLp 2 (sx, yx))) := by
        apply JoinedIn.ofLine (f := fun t => Φ (WithLp.toLp 2 (sx, t • yx)))
        · change ContinuousOn (fun t : ℝ => z + P (WithLp.toLp 2 (sx, t • yx))) unitInterval
          exact (localStructure_radialContinuous P z sx yx).continuousOn
        · simp
        · simp
        · rintro x ⟨t, ht, rfl⟩
          have ht' : t ∈ unitInterval := ht
          have hGt : G (t • yx) < ρ := by
            rw [hGhom]
            have htSq : t ^ 2 ≤ 1 := by nlinarith only [ht'.1, ht'.2]
            have hmul := mul_le_mul_of_nonneg_right htSq (hGnonneg yx)
            linarith
          have hHam : GKEK.ham U (Φ (WithLp.toLp 2 (sx, t • yx))) < Hs :=
            localStructure_radialSublevel U P z ρ κ c₁ C₁ C₂ Hs g G R Φ hΦform
              hEnergyFormula hg hGhom
              hGnonneg (fun y => (hGbounds y).1) (fun y => (hGbounds y).2)
              hEnergyLower hEnergyUpper hRdiff hRderiv' hρ hκ hc₁ hC₁ hC₂ δ hδ
              hδabsorb hδone hδsmall hρcoord hρtrans hgsx hGyx hxHam ht'.1 ht'.2
          refine ⟨⟨hBoxMem sx (t • yx) hgsx hGt, hHam⟩, ?_⟩
          change sOf (Φ (WithLp.toLp 2 (sx, t • yx))) < 0
          rw [hsOfChart sx (t • yx)]
          exact hsx
      exact hAxisToX.symm
    have hradY : JoinedIn Sminus
        (Φ (WithLp.toLp 2 (sy, yy)))
        (Φ (WithLp.toLp 2 (sy, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))))) := by
      have hAxisToY : JoinedIn Sminus
          (Φ (WithLp.toLp 2 (sy, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))))
          (Φ (WithLp.toLp 2 (sy, yy))) := by
        apply JoinedIn.ofLine (f := fun t => Φ (WithLp.toLp 2 (sy, t • yy)))
        · change ContinuousOn (fun t : ℝ => z + P (WithLp.toLp 2 (sy, t • yy))) unitInterval
          exact (localStructure_radialContinuous P z sy yy).continuousOn
        · simp
        · simp
        · rintro x ⟨t, ht, rfl⟩
          have ht' : t ∈ unitInterval := ht
          have hGt : G (t • yy) < ρ := by
            rw [hGhom]
            have htSq : t ^ 2 ≤ 1 := by nlinarith only [ht'.1, ht'.2]
            have hmul := mul_le_mul_of_nonneg_right htSq (hGnonneg yy)
            linarith
          have hHam : GKEK.ham U (Φ (WithLp.toLp 2 (sy, t • yy))) < Hs :=
            localStructure_radialSublevel U P z ρ κ c₁ C₁ C₂ Hs g G R Φ hΦform
              hEnergyFormula hg hGhom
              hGnonneg (fun y => (hGbounds y).1) (fun y => (hGbounds y).2)
              hEnergyLower hEnergyUpper hRdiff hRderiv' hρ hκ hc₁ hC₁ hC₂ δ hδ
              hδabsorb hδone hδsmall hρcoord hρtrans hgsy hGyy hyHam ht'.1 ht'.2
          refine ⟨⟨hBoxMem sy (t • yy) hgsy hGt, hHam⟩, ?_⟩
          change sOf (Φ (WithLp.toLp 2 (sy, t • yy))) < 0
          rw [hsOfChart sy (t • yy)]
          exact hsy
      exact hAxisToY.symm
    have haxis := hAxisPath sx sy hgsx hgsy (by
      intro t ht
      exact (convex_Iio (0 : ℝ)) hsx hsy (by linarith [ht.2]) ht.1 (by ring))
    exact hradX.trans (haxis.trans hradY.symm)
  have hAxisPathPos : ∀ s₁ s₂, g s₁ < ρ → g s₂ < ρ →
      (∀ t ∈ unitInterval, 0 < (1 - t) * s₁ + t * s₂) →
      JoinedIn Splus (Φ (WithLp.toLp 2 (s₁, yzero)))
        (Φ (WithLp.toLp 2 (s₂, yzero))) := by
    intro s₁ s₂ hs₁ hs₂ hsign
    apply JoinedIn.ofLine (f := fun t =>
      Φ (WithLp.toLp 2 ((1 - t) * s₁ + t * s₂, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) )
    · fun_prop
    · simp [yzero]
    · simp [yzero]
    · rintro x ⟨t, ht, rfl⟩
      have ht' : t ∈ unitInterval := ht
      let s := (1 - t) * s₁ + t * s₂
      have hconv : g s ≤ max (g s₁) (g s₂) := by
        simpa [s, smul_eq_mul] using
          hGconv.le_on_segment' (Set.mem_univ s₁) (Set.mem_univ s₂)
            (by linarith [ht'.2] : 0 ≤ (1 - t)) ht'.1 (by ring : (1 - t) + t = 1)
      have hgs : g s < ρ := lt_of_le_of_lt hconv (max_lt_iff.mpr ⟨hs₁, hs₂⟩)
      have hspos : 0 < s := hsign t ht'
      have hsne : s ≠ 0 := ne_of_gt hspos
      have hham : GKEK.ham U (Φ (WithLp.toLp 2 (s, 0))) < Hs := by
        have hupper := hEnergyUpper s 0 hgs (by rw [hGzero]; exact hρ)
        have hgpos : 0 < g s := by
          rw [hg s]
          exact mul_pos hκ (sq_pos_of_ne_zero hsne)
        rw [hGzero] at hupper
        linarith
      refine ⟨⟨hBoxMem s 0 hgs (by rw [hGzero]; exact hρ), hham⟩, ?_⟩
      simpa [s, hsOfChart] using hspos
  have hPosPathConnected : IsPathConnected Splus := by
    let s₀ : ℝ := Real.sqrt (ρ / (2 * κ))
    have hs₀ : 0 < s₀ := by
      dsimp [s₀]
      exact Real.sqrt_pos.2 (div_pos hρ (by positivity))
    have hs₀sq : s₀ ^ 2 = ρ / (2 * κ) := by
      dsimp [s₀]
      rw [Real.sq_sqrt]
      positivity
    have hg₀ : g s₀ < ρ := by
      rw [hg, hs₀sq]
      have hκne : κ ≠ 0 := ne_of_gt hκ
      field_simp
      nlinarith only [hρ]
    have hseedHam : GKEK.ham U (Φ (WithLp.toLp 2 (s₀, yzero))) < Hs := by
      have hupper := hEnergyUpper s₀ 0 hg₀ (by rw [hGzero]; exact hρ)
      have hgpos : 0 < g s₀ := by
        rw [hg]
        exact mul_pos hκ (sq_pos_of_pos (by linarith : 0 < s₀))
      rw [hGzero] at hupper
      linarith
    have hseed : Φ (WithLp.toLp 2 (s₀, yzero)) ∈ Splus := by
      refine ⟨⟨hBoxMem s₀ 0 hg₀ (by rw [hGzero]; exact hρ), hseedHam⟩, ?_⟩
      change 0 < sOf (Φ (WithLp.toLp 2 (s₀, 0)))
      rw [hsOfChart s₀ 0]
      linarith
    apply isPathConnected_iff.mpr
    refine ⟨⟨_, hseed⟩, ?_⟩
    intro x hx y hy
    rcases hx with ⟨⟨hxBox, hxHam⟩, hxsign⟩
    rcases hy with ⟨⟨hyBox, hyHam⟩, hysign⟩
    obtain ⟨sx, yx, hgsx, hGyx, rfl⟩ := hcoord x hxBox
    obtain ⟨sy, yy, hgsy, hGyy, rfl⟩ := hcoord y hyBox
    have hsx : 0 < sx := by
      have hsign' : 0 < sOf (Φ (WithLp.toLp 2 (sx, yx))) := by simpa using hxsign
      rw [hsOfChart sx yx] at hsign'
      exact hsign'
    have hsy : 0 < sy := by
      have hsign' : 0 < sOf (Φ (WithLp.toLp 2 (sy, yy))) := by simpa using hysign
      rw [hsOfChart sy yy] at hsign'
      exact hsign'
    have hradX : JoinedIn Splus
        (Φ (WithLp.toLp 2 (sx, yx)))
        (Φ (WithLp.toLp 2 (sx, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))))) := by
      have hAxisToX : JoinedIn Splus
          (Φ (WithLp.toLp 2 (sx, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))))
          (Φ (WithLp.toLp 2 (sx, yx))) := by
        apply JoinedIn.ofLine (f := fun t => Φ (WithLp.toLp 2 (sx, t • yx)))
        · change ContinuousOn (fun t : ℝ => z + P (WithLp.toLp 2 (sx, t • yx))) unitInterval
          exact (localStructure_radialContinuous P z sx yx).continuousOn
        · simp
        · simp
        · rintro x ⟨t, ht, rfl⟩
          have ht' : t ∈ unitInterval := ht
          have hGt : G (t • yx) < ρ := by
            rw [hGhom]
            have htSq : t ^ 2 ≤ 1 := by nlinarith only [ht'.1, ht'.2]
            have hmul := mul_le_mul_of_nonneg_right htSq (hGnonneg yx)
            linarith
          have hHam : GKEK.ham U (Φ (WithLp.toLp 2 (sx, t • yx))) < Hs :=
            localStructure_radialSublevel U P z ρ κ c₁ C₁ C₂ Hs g G R Φ hΦform
              hEnergyFormula hg hGhom
              hGnonneg (fun y => (hGbounds y).1) (fun y => (hGbounds y).2)
              hEnergyLower hEnergyUpper hRdiff hRderiv' hρ hκ hc₁ hC₁ hC₂ δ hδ
              hδabsorb hδone hδsmall hρcoord hρtrans hgsx hGyx hxHam ht'.1 ht'.2
          refine ⟨⟨hBoxMem sx (t • yx) hgsx hGt, hHam⟩, ?_⟩
          change 0 < sOf (Φ (WithLp.toLp 2 (sx, t • yx)))
          rw [hsOfChart sx (t • yx)]
          exact hsx
      exact hAxisToX.symm
    have hradY : JoinedIn Splus
        (Φ (WithLp.toLp 2 (sy, yy)))
        (Φ (WithLp.toLp 2 (sy, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))))) := by
      have hAxisToY : JoinedIn Splus
          (Φ (WithLp.toLp 2 (sy, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))))
          (Φ (WithLp.toLp 2 (sy, yy))) := by
        apply JoinedIn.ofLine (f := fun t => Φ (WithLp.toLp 2 (sy, t • yy)))
        · change ContinuousOn (fun t : ℝ => z + P (WithLp.toLp 2 (sy, t • yy))) unitInterval
          exact (localStructure_radialContinuous P z sy yy).continuousOn
        · simp
        · simp
        · rintro x ⟨t, ht, rfl⟩
          have ht' : t ∈ unitInterval := ht
          have hGt : G (t • yy) < ρ := by
            rw [hGhom]
            have htSq : t ^ 2 ≤ 1 := by nlinarith only [ht'.1, ht'.2]
            have hmul := mul_le_mul_of_nonneg_right htSq (hGnonneg yy)
            linarith
          have hHam : GKEK.ham U (Φ (WithLp.toLp 2 (sy, t • yy))) < Hs :=
            localStructure_radialSublevel U P z ρ κ c₁ C₁ C₂ Hs g G R Φ hΦform
              hEnergyFormula hg hGhom
              hGnonneg (fun y => (hGbounds y).1) (fun y => (hGbounds y).2)
              hEnergyLower hEnergyUpper hRdiff hRderiv' hρ hκ hc₁ hC₁ hC₂ δ hδ
              hδabsorb hδone hδsmall hρcoord hρtrans hgsy hGyy hyHam ht'.1 ht'.2
          refine ⟨⟨hBoxMem sy (t • yy) hgsy hGt, hHam⟩, ?_⟩
          change 0 < sOf (Φ (WithLp.toLp 2 (sy, t • yy)))
          rw [hsOfChart sy (t • yy)]
          exact hsy
      exact hAxisToY.symm
    have haxis := hAxisPathPos sx sy hgsx hgsy (by
      intro t ht
      exact (convex_Ioi (0 : ℝ)) hsx hsy (by linarith [ht.2]) ht.1 (by ring))
    exact hradX.trans (haxis.trans hradY.symm)
  have hclosureNeg : z ∈ closure Sminus := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let s₀ : ℝ := Real.sqrt (ρ / (2 * κ))
    let pnorm : ℝ := ‖P.toContinuousLinearMap‖
    let η : ℝ := ε / (2 * (pnorm + 1))
    let u : ℝ := min s₀ η
    have hs₀ : 0 < s₀ := by
      dsimp [s₀]
      exact Real.sqrt_pos.2 (div_pos hρ (by positivity))
    have hs₀sq : s₀ ^ 2 = ρ / (2 * κ) := by
      dsimp [s₀]
      rw [Real.sq_sqrt]
      positivity
    have hη : 0 < η := by dsimp [η]; positivity
    have hu : 0 < u := by dsimp [u]; exact lt_min hs₀ hη
    have hu₁ : u ≤ s₀ := by dsimp [u]; exact min_le_left _ _
    have hu₂ : u ≤ η := by dsimp [u]; exact min_le_right _ _
    have hgneg : g (-u) < ρ := by
      rw [hg, neg_sq]
      have huSq : u ^ 2 ≤ ρ / (2 * κ) := by
        calc
          u ^ 2 ≤ s₀ ^ 2 := by gcongr
          _ = ρ / (2 * κ) := hs₀sq
      have := mul_le_mul_of_nonneg_left huSq (le_of_lt hκ)
      have hhalf : κ * (ρ / (2 * κ)) = ρ / 2 := by field_simp [ne_of_gt hκ]
      rw [hhalf] at this
      linarith
    have hham : GKEK.ham U (Φ (WithLp.toLp 2 (-u, yzero))) < Hs := by
      have hupper := hEnergyUpper (-u) 0 hgneg (by rw [hGzero]; exact hρ)
      have hgpos : 0 < g (-u) := by
        rw [hg]
        exact mul_pos hκ (sq_pos_of_ne_zero (by linarith : -u ≠ 0))
      rw [hGzero] at hupper
      linarith
    have hxmem : Φ (WithLp.toLp 2 (-u, yzero)) ∈ Sminus := by
      refine ⟨⟨hBoxMem (-u) 0 hgneg (by rw [hGzero]; exact hρ), hham⟩, ?_⟩
      change sOf (Φ (WithLp.toLp 2 (-u, 0))) < 0
      rw [hsOfChart (-u) 0]
      linarith
    refine ⟨Φ (WithLp.toLp 2 (-u, yzero)), hxmem, ?_⟩
    have hdist : dist z (Φ (WithLp.toLp 2 (-u, yzero))) =
        ‖P (WithLp.toLp 2 (-u, yzero))‖ := by
      simp [Φ, z, dist_eq_norm]
    rw [hdist]
    have hPbound := P.toContinuousLinearMap.le_opNorm
      (WithLp.toLp 2 (-u, yzero))
    have hchartnorm : ‖WithLp.toLp 2 (-u, yzero)‖ = u := by
      rw [WithLp.prod_norm_eq_of_L2]
      simp [yzero, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_of_nonneg (le_of_lt hu)]
    rw [hchartnorm] at hPbound
    have hmul : pnorm * u ≤ ε / 2 := by
      have hden : 0 < 2 * (pnorm + 1) := by positivity
      have hpnonneg : 0 ≤ pnorm := by dsimp [pnorm]; positivity
      have hfrac : pnorm / (2 * (pnorm + 1)) ≤ (1 : ℝ) / 2 := by
        apply (div_le_iff₀ hden).2
        nlinarith only [hpnonneg]
      calc
        pnorm * u ≤ pnorm * η :=
          mul_le_mul_of_nonneg_left hu₂ hpnonneg
        _ = ε * (pnorm / (2 * (pnorm + 1))) := by simp [η]; ring
        _ ≤ ε * ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hfrac (le_of_lt hε)
        _ = ε / 2 := by ring
    exact lt_of_le_of_lt hPbound (by linarith)
  have hclosurePos : z ∈ closure Splus := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let s₀ : ℝ := Real.sqrt (ρ / (2 * κ))
    let pnorm : ℝ := ‖P.toContinuousLinearMap‖
    let η : ℝ := ε / (2 * (pnorm + 1))
    let u : ℝ := min s₀ η
    have hs₀ : 0 < s₀ := by
      dsimp [s₀]
      exact Real.sqrt_pos.2 (div_pos hρ (by positivity))
    have hs₀sq : s₀ ^ 2 = ρ / (2 * κ) := by
      dsimp [s₀]
      rw [Real.sq_sqrt]
      positivity
    have hη : 0 < η := by dsimp [η]; positivity
    have hu : 0 < u := by dsimp [u]; exact lt_min hs₀ hη
    have hu₁ : u ≤ s₀ := by dsimp [u]; exact min_le_left _ _
    have hu₂ : u ≤ η := by dsimp [u]; exact min_le_right _ _
    have hgpos : g u < ρ := by
      rw [hg]
      have huSq : u ^ 2 ≤ ρ / (2 * κ) := by
        calc
          u ^ 2 ≤ s₀ ^ 2 := by gcongr
          _ = ρ / (2 * κ) := hs₀sq
      have := mul_le_mul_of_nonneg_left huSq (le_of_lt hκ)
      have hhalf : κ * (ρ / (2 * κ)) = ρ / 2 := by field_simp [ne_of_gt hκ]
      rw [hhalf] at this
      linarith
    have hham : GKEK.ham U (Φ (WithLp.toLp 2 (u, yzero))) < Hs := by
      have hupper := hEnergyUpper u 0 hgpos (by rw [hGzero]; exact hρ)
      have hgu : 0 < g u := by
        rw [hg]
        exact mul_pos hκ (sq_pos_of_pos hu)
      rw [hGzero] at hupper
      linarith
    have hxmem : Φ (WithLp.toLp 2 (u, yzero)) ∈ Splus := by
      refine ⟨⟨hBoxMem u 0 hgpos (by rw [hGzero]; exact hρ), hham⟩, ?_⟩
      change 0 < sOf (Φ (WithLp.toLp 2 (u, 0)))
      rw [hsOfChart u 0]
      exact hu
    refine ⟨Φ (WithLp.toLp 2 (u, yzero)), hxmem, ?_⟩
    have hdist : dist z (Φ (WithLp.toLp 2 (u, yzero))) =
        ‖P (WithLp.toLp 2 (u, yzero))‖ := by
      simp [Φ, z, dist_eq_norm]
    rw [hdist]
    have hPbound := P.toContinuousLinearMap.le_opNorm
      (WithLp.toLp 2 (u, yzero))
    have hchartnorm : ‖WithLp.toLp 2 (u, yzero)‖ = u := by
      rw [WithLp.prod_norm_eq_of_L2]
      simp [yzero, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_of_nonneg (le_of_lt hu)]
    rw [hchartnorm] at hPbound
    have hmul : pnorm * u ≤ ε / 2 := by
      have hden : 0 < 2 * (pnorm + 1) := by positivity
      have hpnonneg : 0 ≤ pnorm := by dsimp [pnorm]; positivity
      have hfrac : pnorm / (2 * (pnorm + 1)) ≤ (1 : ℝ) / 2 := by
        apply (div_le_iff₀ hden).2
        nlinarith only [hpnonneg]
      calc
        pnorm * u ≤ pnorm * η :=
          mul_le_mul_of_nonneg_left hu₂ hpnonneg
        _ = ε * (pnorm / (2 * (pnorm + 1))) := by simp [η]; ring
        _ ≤ ε * ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hfrac (le_of_lt hε)
        _ = ε / 2 := by ring
    exact lt_of_le_of_lt hPbound (by linarith)
  refine ⟨ρ, C₃, hρ, hC₃, ?_, ?_⟩
  · simpa only [C₃] using hcoordBound
  · refine ⟨hNegPathConnected.isConnected, hPosPathConnected.isConnected,
      ⟨hclosureNeg, hclosurePos⟩⟩

end GKEK.Internal.Examples.Quadratic

end
