/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.WeakSolutions

/-!
# Gibbs tail bound
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Wells

private theorem phase_gaussian_integrable {d : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : GKEK.Phase d => Real.exp (-b * ‖x‖ ^ 2)) := by
  apply Integrable.of_integral_ne_zero
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _).ne'

private theorem ham_continuous {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) : Continuous (GKEK.ham U) := by
  have hU : Continuous U := hU_lip.continuous
  have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).1)
    fun_prop
  have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).2)
    fun_prop
  unfold GKEK.ham
  fun_prop

private theorem gibbs_density_integrable {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_confined :
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (ε : ℝ) (hε : 0 < ε) :
    Integrable (fun x : GKEK.Phase d => Real.exp (-GKEK.ham U x / ε)) := by
  rcases hU_confined with ⟨c, hc, C, hC, hcoercive⟩
  let a : ℝ := min c (1 / 2)
  have ha : 0 < a := by
    dsimp [a]
    exact lt_min hc (by norm_num)
  have hbound (x : GKEK.Phase d) :
      a * ‖x‖ ^ 2 - C ≤ GKEK.ham U x := by
    have hnorm : ‖x‖ ^ 2 = ‖x.q‖ ^ 2 + ‖x.p‖ ^ 2 := by
      simpa [GKEK.Phase.q, GKEK.Phase.p] using
        (WithLp.prod_norm_sq_eq_of_L2 x)
    rw [hnorm]
    dsimp [GKEK.ham, a]
    nlinarith [hcoercive x.q,
      mul_nonneg (sub_nonneg.mpr (min_le_left c (1 / 2))) (sq_nonneg ‖x.q‖),
      mul_nonneg (sub_nonneg.mpr (min_le_right c (1 / 2))) (sq_nonneg ‖x.p‖)]
  have hgaussian :
      Integrable (fun x : GKEK.Phase d => Real.exp (-(a / ε) * ‖x‖ ^ 2)) := by
    exact phase_gaussian_integrable (div_pos ha hε)
  have hmajor : Integrable (fun x : GKEK.Phase d =>
      Real.exp (C / ε) * Real.exp (-(a / ε) * ‖x‖ ^ 2)) := by
    exact hgaussian.const_mul (Real.exp (C / ε))
  have hham : Continuous (GKEK.ham U) := ham_continuous U hU_lip
  have hdensity : AEStronglyMeasurable
      (fun x : GKEK.Phase d => Real.exp (-GKEK.ham U x / ε)) := by
    have hcont : Continuous (fun x : GKEK.Phase d => Real.exp (-GKEK.ham U x / ε)) := by
      fun_prop
    exact hcont.aestronglyMeasurable
  refine hmajor.mono' hdensity (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  have hquot := div_le_div_of_nonneg_right (hbound x) (le_of_lt hε)
  have hexp : -GKEK.ham U x / ε ≤ C / ε + (-(a / ε)) * ‖x‖ ^ 2 := by
    calc
      -GKEK.ham U x / ε = -(GKEK.ham U x / ε) := by ring
      _ ≤ -((a * ‖x‖ ^ 2 - C) / ε) := neg_le_neg hquot
      _ = C / ε + (-(a / ε)) * ‖x‖ ^ 2 := by ring
  calc
    Real.exp (-GKEK.ham U x / ε) ≤
        Real.exp (C / ε + (-(a / ε)) * ‖x‖ ^ 2) := Real.exp_le_exp.mpr hexp
    _ = Real.exp (C / ε) * Real.exp (-(a / ε) * ‖x‖ ^ 2) := by
      rw [Real.exp_add]

private theorem gibbsTotalMass_eq_lintegral {d : ℕ} (U : GKEK.Pos d → ℝ)
    (ε : ℝ) :
    GKEK.gibbsTotalMass U ε =
      ∫⁻ x : GKEK.Phase d, ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)) := by
  simp [GKEK.gibbsTotalMass, GKEK.gibbs]

private theorem gibbs_apply_eq_lintegral {d : ℕ} (U : GKEK.Pos d → ℝ)
    (ε : ℝ) (s : Set (GKEK.Phase d)) (hs : MeasurableSet s) :
    GKEK.gibbs U ε s =
      ∫⁻ x in s, ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)) := by
  simp [GKEK.gibbs, hs]

/-- Gibbs tail comparison and finite reference mass (equation (eq:gibbs-tail)). -/
theorem gibbs_tail {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (lam ε₀ : ℝ) (hε₀ : 0 < ε₀) (_hε₀_le : ε₀ ≤ 1) :
    GKEK.gibbsTotalMass U ε₀ < ⊤ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        GKEK.gibbs U ε {x : GKEK.Phase d | lam ≤ GKEK.ham U x} ≤
          ENNReal.ofReal (Real.exp (-lam / ε + lam / ε₀)) *
            GKEK.gibbsTotalMass U ε₀ ∧
          GKEK.gibbsTotalMass U ε ≤ GKEK.gibbsTotalMass U ε₀ := by
  have hmass_finite : GKEK.gibbsTotalMass U ε₀ < ⊤ := by
    rw [gibbsTotalMass_eq_lintegral]
    exact (gibbs_density_integrable U hU_lip hU_confined ε₀ hε₀).lintegral_lt_top
  have hham_cont : Continuous (GKEK.ham U) := ham_continuous U hU_lip
  have htail_meas :
      MeasurableSet {x : GKEK.Phase d | lam ≤ GKEK.ham U x} := by
    exact measurableSet_le measurable_const hham_cont.measurable
  have hInv (ε : ℝ) (hε : 0 < ε) (hεle : ε ≤ ε₀) :
      1 / ε₀ ≤ 1 / ε := one_div_le_one_div_of_le hε hεle
  have hham_nonneg (x : GKEK.Phase d) : 0 ≤ GKEK.ham U x := by
    dsimp [GKEK.ham]
    nlinarith [hU_nonneg x.q, sq_nonneg ‖x.p‖]
  have hmass_mono (ε : ℝ) (hε : 0 < ε) (hεle : ε ≤ ε₀) :
      GKEK.gibbsTotalMass U ε ≤ GKEK.gibbsTotalMass U ε₀ := by
    rw [gibbsTotalMass_eq_lintegral, gibbsTotalMass_eq_lintegral]
    apply lintegral_mono
    intro x
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    calc
      -GKEK.ham U x / ε = -GKEK.ham U x * (1 / ε) := by ring
      _ ≤ -GKEK.ham U x * (1 / ε₀) :=
        mul_le_mul_of_nonpos_left (hInv ε hε hεle) (by nlinarith [hham_nonneg x])
      _ = -GKEK.ham U x / ε₀ := by ring
  refine ⟨hmass_finite, ?_⟩
  intro ε hε hεle
  refine ⟨?_, hmass_mono ε hε hεle⟩
  let A : Set (GKEK.Phase d) := {x | lam ≤ GKEK.ham U x}
  let Cε : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-lam / ε + lam / ε₀))
  have hfactor (x : GKEK.Phase d) (hx : x ∈ A) :
      ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)) ≤
        Cε * ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε₀)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hcoeff : -1 / ε + 1 / ε₀ ≤ 0 := by
      calc
        -1 / ε + 1 / ε₀ = 1 / ε₀ - 1 / ε := by ring
        _ ≤ 0 := sub_nonpos.mpr (hInv ε hε hεle)
    have henergy : GKEK.ham U x * (-1 / ε + 1 / ε₀) ≤
        lam * (-1 / ε + 1 / ε₀) :=
      mul_le_mul_of_nonpos_right (by simpa [A] using hx) hcoeff
    have htailExp : -GKEK.ham U x / ε + GKEK.ham U x / ε₀ ≤
        -lam / ε + lam / ε₀ := by
      calc
        -GKEK.ham U x / ε + GKEK.ham U x / ε₀ =
            GKEK.ham U x * (-1 / ε + 1 / ε₀) := by ring
        _ ≤ lam * (-1 / ε + 1 / ε₀) := henergy
        _ = -lam / ε + lam / ε₀ := by ring
    calc
      Real.exp (-GKEK.ham U x / ε) =
          Real.exp ((-GKEK.ham U x / ε + GKEK.ham U x / ε₀) +
            (-GKEK.ham U x / ε₀)) := by
        congr 1
        ring
      _ ≤ Real.exp ((-lam / ε + lam / ε₀) +
          (-GKEK.ham U x / ε₀)) := by
        exact Real.exp_le_exp.mpr (add_le_add_left htailExp _)
      _ = Real.exp (-lam / ε + lam / ε₀) *
          Real.exp (-GKEK.ham U x / ε₀) := by rw [Real.exp_add]
  have hdensity0 : Measurable (fun x : GKEK.Phase d =>
      ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε₀))) := by
    fun_prop
  have hweighted : Measurable (fun x : GKEK.Phase d =>
      Cε * ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε₀))) := by
    fun_prop
  calc
    GKEK.gibbs U ε A ≤
        ∫⁻ x in A, Cε * ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε₀)) := by
      rw [gibbs_apply_eq_lintegral U ε A htail_meas]
      exact setLIntegral_mono hweighted (fun x hx => hfactor x hx)
    _ ≤ ∫⁻ x, Cε * ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε₀)) :=
      by
        simpa using (lintegral_mono_set (μ := volume) (s := A) (t := Set.univ)
          (f := fun x : GKEK.Phase d => Cε * ENNReal.ofReal
            (Real.exp (-GKEK.ham U x / ε₀))) (subset_univ A))
    _ = Cε * GKEK.gibbsTotalMass U ε₀ := by
      rw [lintegral_const_mul' Cε _ ENNReal.ofReal_ne_top,
        ← gibbsTotalMass_eq_lintegral]

end GKEK.Internal.Wells

end
