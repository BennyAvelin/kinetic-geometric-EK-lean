/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

/-!
# Finite Gibbs mass and local density bounds
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Cauchy

private theorem phaseGaussianIntegrable {d : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : GKEK.Phase d => Real.exp (-b * ‖x‖ ^ 2)) := by
  apply Integrable.of_integral_ne_zero
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _).ne'

private theorem hamContinuous {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hLip : LocallyLipschitz U) : Continuous (GKEK.ham U) := by
  have hU : Continuous U := hLip.continuous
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

private theorem gibbsDensityIntegrable {d : ℕ} (U : GKEK.Pos d → ℝ)
    (ε : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (_hU0 : ∀ q, 0 ≤ U q) (hConf : QuadraticallyConfined U) :
    Integrable (fun x : GKEK.Phase d => GKEK.gibbsDensity U ε x) := by
  rcases hConf with ⟨c, C, hc, hC, hboundU⟩
  let a : ℝ := min c (1 / 2)
  have ha : 0 < a := by
    dsimp [a]
    exact lt_min hc (by norm_num)
  have hhamLower (x : GKEK.Phase d) :
      a * ‖x‖ ^ 2 - C ≤ GKEK.ham U x := by
    have hnorm : ‖x‖ ^ 2 = ‖x.q‖ ^ 2 + ‖x.p‖ ^ 2 := by
      simpa [GKEK.Phase.q, GKEK.Phase.p] using
        (WithLp.prod_norm_sq_eq_of_L2 x)
    rw [hnorm]
    dsimp [GKEK.ham, a]
    nlinarith [hboundU x.q,
      mul_nonneg (sub_nonneg.mpr (min_le_left c (1 / 2))) (sq_nonneg ‖x.q‖),
      mul_nonneg (sub_nonneg.mpr (min_le_right c (1 / 2))) (sq_nonneg ‖x.p‖)]
  have hgaussian :
      Integrable (fun x : GKEK.Phase d => Real.exp (-(a / ε) * ‖x‖ ^ 2)) :=
    phaseGaussianIntegrable (div_pos ha hε)
  have hmajor : Integrable (fun x : GKEK.Phase d =>
      Real.exp (C / ε) * Real.exp (-(a / ε) * ‖x‖ ^ 2)) :=
    hgaussian.const_mul (Real.exp (C / ε))
  have hdensity : AEStronglyMeasurable
      (fun x : GKEK.Phase d => GKEK.gibbsDensity U ε x) := by
    have hcont : Continuous (fun x : GKEK.Phase d => GKEK.gibbsDensity U ε x) := by
      unfold GKEK.gibbsDensity
      exact Real.continuous_exp.comp ((hamContinuous U hLip).neg.div_const ε)
    exact hcont.aestronglyMeasurable
  refine hmajor.mono' hdensity (ae_of_all _ fun x => ?_)
  change |Real.exp (-GKEK.ham U x / ε)| ≤ _
  rw [abs_of_nonneg (Real.exp_nonneg _)]
  have hquot := div_le_div_of_nonneg_right (hhamLower x) (le_of_lt hε)
  have hexp : -GKEK.ham U x / ε ≤ C / ε + (-(a / ε)) * ‖x‖ ^ 2 := by
    calc
      -GKEK.ham U x / ε = -(GKEK.ham U x / ε) := by ring
      _ ≤ -((a * ‖x‖ ^ 2 - C) / ε) := neg_le_neg hquot
      _ = C / ε + (-(a / ε)) * ‖x‖ ^ 2 := by ring
  calc
    Real.exp (-GKEK.ham U x / ε) ≤
        Real.exp (C / ε + (-(a / ε)) * ‖x‖ ^ 2) := Real.exp_le_exp.mpr hexp
    _ = Real.exp (C / ε) * Real.exp (-(a / ε) * ‖x‖ ^ 2) := by rw [Real.exp_add]

private theorem gibbsTotalMass_eq_lintegral {d : ℕ} (U : GKEK.Pos d → ℝ)
    (ε : ℝ) :
    GKEK.gibbsTotalMass U ε =
      ∫⁻ x : GKEK.Phase d, ENNReal.ofReal (GKEK.gibbsDensity U ε x) := by
  simp [GKEK.gibbsTotalMass, GKEK.gibbs, GKEK.gibbsDensity]

private theorem gibbsTotalMassFinite {d : ℕ} (U : GKEK.Pos d → ℝ)
    (ε : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (hConf : QuadraticallyConfined U) :
    GKEK.gibbsTotalMass U ε < ⊤ := by
  rw [gibbsTotalMass_eq_lintegral]
  exact (gibbsDensityIntegrable U ε hε hLip hU0 hConf).lintegral_lt_top

private theorem gibbsDensityContinuous {d : ℕ} (U : GKEK.Pos d → ℝ)
    (ε : ℝ) (hLip : LocallyLipschitz U) :
    Continuous (GKEK.gibbsDensity U ε) := by
  unfold GKEK.gibbsDensity
  exact Real.continuous_exp.comp ((hamContinuous U hLip).neg.div_const ε)

private theorem gibbsDensityPositive {d : ℕ} (U : GKEK.Pos d → ℝ)
    (ε : ℝ) (x : GKEK.Phase d) : 0 < GKEK.gibbsDensity U ε x := by
  simpa [GKEK.gibbsDensity] using Real.exp_pos (-GKEK.ham U x / ε)

/-- The Gibbs density has positive lower and finite upper bounds on each compact set (the finite
weight step in the proof of equation (ca:eq:kinetic-divergence)). -/
theorem gibbsDensityLocalBounds {d : ℕ} (U : GKEK.Pos d → ℝ)
    (ε : ℝ) (_hε : 0 < ε) (hLip : LocallyLipschitz U)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
      ∀ x ∈ K, a ≤ GKEK.gibbsDensity U ε x ∧ GKEK.gibbsDensity U ε x ≤ b := by
  let ρ : GKEK.Phase d → ℝ := GKEK.gibbsDensity U ε
  have hρcont : Continuous ρ := gibbsDensityContinuous U ε hLip
  have hρpos (x : GKEK.Phase d) : 0 < ρ x := gibbsDensityPositive U ε x
  rcases K.eq_empty_or_nonempty with hEmpty | hNonempty
  · subst K
    refine ⟨1, 1, by norm_num, le_rfl, ?_⟩
    intro x hx
    simp at hx
  · obtain ⟨a, ha, hρlower⟩ :=
      hK.exists_forall_le' hρcont.continuousOn (fun x _ => hρpos x)
    obtain ⟨x₀, hx₀, hρupper⟩ := hK.exists_isMaxOn hNonempty hρcont.continuousOn
    refine ⟨a, ρ x₀, ha, hρlower x₀ hx₀, ?_⟩
    intro x hx
    exact ⟨hρlower x hx, hρupper hx⟩

/-- The Gibbs mass is finite and its density has positive finite bounds on every compact set (the
finite weight step in the proof of equation (ca:eq:kinetic-divergence)). -/
theorem kineticDivergenceFiniteWeight {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) :
    GKEK.gibbsTotalMass U ε < ⊤ ∧
      ∀ K : Set (GKEK.Phase d), IsCompact K →
        ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
          ∀ x ∈ K, a ≤ GKEK.gibbsDensity U ε x ∧
            GKEK.gibbsDensity U ε x ≤ b := by
  have _hd : 1 ≤ d := hd
  exact ⟨gibbsTotalMassFinite U ε hε hLip hU0 hConf,
    fun K hK => gibbsDensityLocalBounds U ε hε hLip K hK⟩

end GKEK.Internal.Cauchy

end
