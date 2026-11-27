/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqLocalizationLog
public import GeometricKineticEK.Helper.Wells.PropMassLocalizationSourceSize
public import GeometricKineticEK.Helper.Wells.LemSeparatorOperatorSupport

/-! # Uniform finite-penalty localization -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace GKEK.Internal.Wells

private theorem massLocalization_norm_integral_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {g : α → ℝ}
    (hg : MemLp g (2 : ℝ≥0∞) μ) :
    ‖∫ x, g x ∂μ‖ ≤ (eLpNorm g 2 μ).toReal * Real.sqrt (μ Set.univ).toReal := by
  have h1 : ‖∫ x, g x ∂μ‖ ≤ ∫ x, ‖g x‖ ∂μ := norm_integral_le_integral_norm g
  rw [integral_norm_eq_lintegral_eNorm hg.aestronglyMeasurable] at h1
  have h2 : eLpNorm g 1 μ ≤
      eLpNorm g 2 μ * μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hg.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable] at h2
  have hne : eLpNorm g 2 μ * μ Set.univ ^
      (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top hg.eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _))
  refine h1.trans ((ENNReal.toReal_mono hne h2).trans_eq ?_)
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
  norm_num

set_option linter.style.haveILetI false in
/-- **Close the estimate before removing the penalty** (the uniform penalty step in the proof of
Proposition (prop:mass-localization)). The integrated dual estimate and the uniform source-size
bounds give one localization rate for every finite penalty `k ≥ 1`. -/
theorem mass_localization_uniform_penalty {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 ≤ C₀ ∧
      ∀ q, c₀ * ‖q‖ ^ 2 - C₀ ≤ U q)
    (q_a q_b : GKEK.Pos d) (hStanding : GKEK.Standing U q_a q_b)
    (γ lam η : ℝ) (hγ : 0 < γ) (hη : 0 < η)
    (hlam : max (U q_a) (U q_b) < lam ∧
      lam < GKEK.Raw.commHeight U (GKEK.Phase.mk q_a 0) (GKEK.Phase.mk q_b 0))
    (A B : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (r_a r_b : ℝ) (hra : 0 < r_a) (hrb : 0 < r_b)
    (hA_ball : Metric.ball (GKEK.Phase.mk q_a 0) r_a ⊆ A.1)
    (hB_ball : Metric.ball (GKEK.Phase.mk q_b 0) r_b ⊆ B.1)
    (hAwell : A.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_a 0))
    (hBwell : B.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_b 0))
    (f : GKEK.Phase d → ℝ) (hf_smooth : ContDiff ℝ ∞ f)
    (hf_compact : HasCompactSupport f) (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hfA : ∀ x ∈ GKEK.well U lam (GKEK.Phase.mk q_a 0), f x = 1)
    (hfB : ∀ x ∈ GKEK.well U lam (GKEK.Phase.mk q_b 0), f x = 0)
    (Kf : Set (GKEK.Phase d)) (hKf_compact : IsCompact Kf)
    (hKf_high : Kf ⊆ {x | lam < GKEK.ham U x})
    (hKf_deriv : ∀ n : ℕ, 0 < n → tsupport (fun x => iteratedFDeriv ℝ n f x) ⊆ Kf) :
    ∃ Cη : ℝ, 0 ≤ Cη ∧ ∃ εη : ℝ, 0 < εη ∧ εη ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ε < εη → ∀ k : ℝ, 1 ≤ k →
        ∫ x, |GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k A.1 B.1 x - f x|
            ∂GKEK.gibbs U ε ≤
          Cη * ε⁻¹ * ε⁻¹ * Real.exp (-(lam - η) / ε) := by
  classical
  have hd : 0 < d := by
    by_contra hnot
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos hnot
    subst d
    exact hStanding.ne (Subsingleton.elim q_a q_b)
  have hlam0 : 0 < lam :=
    (hU_nonneg q_a).trans_lt (lt_of_le_of_lt (le_max_left _ _) hlam.1)
  let R : ℝ := lam + 1
  have hlamR : lam < R := by dsimp [R]; linarith
  obtain ⟨Ctime, hCtime, hlocal⟩ :=
    GKEK.Internal.Wells.localization_log U hU_lip hU_nonneg hU_confined
      q_a q_b hStanding γ lam R η hγ hη hlam hlamR A B hAB r_a r_b hra hrb
      hA_ball hB_ball hAwell hBwell f hf_smooth hf_compact hf_range hfA hfB Kf
      hKf_compact hKf_high hKf_deriv
  have hham : Continuous (GKEK.ham U) := by
    have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
      change Continuous ((Prod.fst : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d) ∘ WithLp.ofLp)
      exact continuous_fst.comp
        (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous
    have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
      change Continuous ((Prod.snd : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d) ∘ WithLp.ofLp)
      exact continuous_snd.comp
        (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous
    unfold GKEK.ham
    exact (hU_lip.continuous.comp hq).add ((continuous_norm.comp hp).pow 2 |>.div_const 2)
  have hKf_deriv_zero : ∀ x, x ∉ Kf →
      fderiv ℝ f x = 0 ∧ iteratedFDeriv ℝ 2 f x = 0 := by
    intro x hxK
    constructor
    · have hnot_support : x ∉ Function.support (fun y => iteratedFDeriv ℝ 1 f y) := by
        intro hmem
        exact hxK (hKf_deriv 1 (by norm_num) (subset_tsupport _ hmem))
      have hzero : iteratedFDeriv ℝ 1 f x = 0 := by
        by_contra hne
        exact hnot_support (Function.mem_support.mpr hne)
      have hnorm : ‖fderiv ℝ f x‖ = 0 := by
        rw [← norm_iteratedFDeriv_one, hzero]
        simp
      exact norm_eq_zero.mp hnorm
    · have hnot_support : x ∉ Function.support (fun y => iteratedFDeriv ℝ 2 f y) := by
        intro hmem
        exact hxK (hKf_deriv 2 (by norm_num) (subset_tsupport _ hmem))
      by_contra hne
      exact hnot_support (Function.mem_support.mpr hne)
  obtain ⟨Cφ, hCφ, hoperator_sum⟩ :=
    GKEK.Internal.Wells.separator_operator_support_on U hU_lip γ hγ f hf_smooth
      Kf hKf_compact hKf_deriv_zero
  have hoperator : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ᵐ x ∂volume,
      |GKEK.adjOp U γ ε (fun z => f z.2) (0, x)| ≤
        Cφ * Kf.indicator (fun _ => (1 : ℝ)) x := by
    intro ε hε hεle
    filter_upwards [hoperator_sum ε hε hεle] with x hx
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans hx
  let pHi : GKEK.Pos d :=
    EuclideanSpace.single (⟨0, hd⟩ : Fin d) (2 * |R| + 2)
  let xHi : GKEK.Phase d := GKEK.Phase.mk q_a pHi
  have hpHi_norm : ‖pHi‖ = 2 * |R| + 2 := by
    change ‖EuclideanSpace.single (⟨0, hd⟩ : Fin d) (2 * |R| + 2)‖ = _
    rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  have hxHi_high : R < GKEK.ham U xHi := by
    have henergy : GKEK.ham U xHi = U q_a + (2 * |R| + 2) ^ 2 / 2 := by
      simp [xHi, pHi, GKEK.ham, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, hpHi_norm]
    rw [henergy]
    nlinarith [hU_nonneg q_a, abs_nonneg R, le_abs_self R, sq_nonneg (|R| + 1)]
  let Hset : Set (GKEK.Phase d) := {x | R < GKEK.ham U x}
  have hHopen : IsOpen Hset := by
    exact isOpen_lt continuous_const (by simpa [Hset] using hham)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hHopen xHi
    (show xHi ∈ Hset by exact hxHi_high)
  let Khi : Set (GKEK.Phase d) := Metric.ball xHi δ
  have hKhi_meas : MeasurableSet Khi := by
    exact Metric.isOpen_ball.measurableSet
  have hKhi_vol : 0 < volume Khi := Metric.measure_ball_pos volume xHi hδ
  have hclose_ball : closure Khi ⊆ Metric.closedBall xHi δ :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  have hclosed_compact : IsCompact (Metric.closedBall xHi δ) := isCompact_closedBall _ _
  have himage_compact : IsCompact (GKEK.ham U '' Metric.closedBall xHi δ) :=
    hclosed_compact.image hham
  have himage_bdd : BddAbove (GKEK.ham U '' closure Khi) :=
    himage_compact.bddAbove.mono (by
      rintro y ⟨x, hx, rfl⟩
      exact ⟨x, hclose_ball hx, rfl⟩)
  let Hhi : ℝ := sSup (GKEK.ham U '' closure Khi)
  have hKhi_energy : ∀ x ∈ Khi,
      R ≤ GKEK.ham U x ∧ GKEK.ham U x ≤ Hhi := by
    intro x hx
    refine ⟨le_of_lt (hball hx), ?_⟩
    apply le_csSup himage_bdd
    exact ⟨x, subset_closure hx, rfl⟩
  obtain ⟨Csource, hCsource, hsource⟩ :=
    GKEK.Internal.Wells.mass_localization_source_size U hU_lip hU_nonneg hU_confined
      γ lam R 1 hγ hlam0 one_pos (by norm_num) hlamR f hf_smooth hf_compact hf_range
      Kf hKf_compact hKf_high Cφ hCφ hoperator Khi hKhi_meas hKhi_vol Hhi hKhi_energy
  let Cη : ℝ := 2 * Ctime * Csource * Csource
  have hCη : 0 ≤ Cη := by
    dsimp [Cη]
    positivity
  refine ⟨Cη, hCη, 1, by norm_num, by norm_num, ?_⟩
  intro ε hε hεlt k hk
  have hεle : ε ≤ 1 := le_of_lt hεlt
  have hlocalε := hlocal ε hε hεle k hk
  rcases hlocalε with ⟨⟨_, hmass_finite⟩, hφmem, _, hαpos, herror⟩
  have hsourceε := hsource ε hε hεle
  rcases hsourceε with ⟨_, hαpos', hαbound, _, hlogbound⟩
  let e : GKEK.Phase d → ℝ := fun x =>
    GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k A.1 B.1 x - f x
  let φ : GKEK.Phase d → ℝ := fun x =>
    |GKEK.adjOp U γ ε (fun z => f z.2) (0, x)| +
      {x | R ≤ GKEK.ham U x}.indicator (fun _ => (1 : ℝ)) x
  let α : ℝ := ∫ x, φ x ∂GKEK.gibbs U ε
  let Z : ℝ := (GKEK.gibbsTotalMass U ε).toReal
  let M : ℝ := Ctime * ε⁻¹ * Real.exp (η / ε)
  let μ : Measure (GKEK.Phase d) := GKEK.gibbs U ε
  have hmass_finite' : μ Set.univ < ⊤ := by
    simpa [μ, GKEK.gibbsTotalMass] using hmass_finite
  letI instWellsMassLocalizationFiniteMeasure : IsFiniteMeasure μ := ⟨hmass_finite'⟩
  have hαholder : α ≤ (eLpNorm φ 2 μ).toReal * Real.sqrt Z := by
    have h := massLocalization_norm_integral_le μ hφmem
    have h' : ‖α‖ ≤ (eLpNorm φ 2 μ).toReal * Real.sqrt Z := by
      simpa [α, φ, μ, Z, GKEK.gibbsTotalMass] using h
    rw [Real.norm_eq_abs, abs_of_nonneg (le_of_lt hαpos)] at h'
    exact h'
  have hαlt : α < 2 * (eLpNorm φ 2 μ).toReal * Real.sqrt Z := by
    nlinarith [hαholder, hαpos]
  have hlog_nonneg : 0 ≤ 1 + Real.log
      (2 * (eLpNorm φ 2 μ).toReal * Real.sqrt Z / α) := by
    have hratio : 1 < 2 * (eLpNorm φ 2 μ).toReal * Real.sqrt Z / α :=
      (one_lt_div hαpos).2 hαlt
    linarith [Real.log_pos hratio]
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    positivity
  have hαbound_nonneg : 0 ≤ Csource * Real.exp (-lam / ε) := by positivity
  have hprod : M * α * (1 + Real.log
        (2 * (eLpNorm φ 2 μ).toReal * Real.sqrt Z / α)) ≤
      M * (Csource * Real.exp (-lam / ε)) *
        (Csource * (1 + ε⁻¹)) := by
    calc
      M * α * (1 + Real.log
          (2 * (eLpNorm φ 2 μ).toReal * Real.sqrt Z / α)) ≤
          M * (Csource * Real.exp (-lam / ε)) *
            (1 + Real.log (2 * (eLpNorm φ 2 μ).toReal * Real.sqrt Z / α)) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hαbound hM_nonneg) hlog_nonneg
      _ ≤ M * (Csource * Real.exp (-lam / ε)) *
            (Csource * (1 + ε⁻¹)) :=
          mul_le_mul_of_nonneg_left hlogbound (mul_nonneg hM_nonneg hαbound_nonneg)
  have hinv : 1 ≤ ε⁻¹ := by
    exact (one_le_inv₀ hε).2 hεle
  have hpoly : 1 + ε⁻¹ ≤ 2 * ε⁻¹ := by linarith
  have hexp : Real.exp (η / ε) * Real.exp (-lam / ε) =
      Real.exp (-(lam - η) / ε) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  calc
    ∫ x, |GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k A.1 B.1 x - f x|
        ∂GKEK.gibbs U ε ≤
      M * α * (1 + Real.log
        (2 * (eLpNorm φ 2 μ).toReal * Real.sqrt Z / α)) := by
          simpa [e, φ, α, Z, M, μ, GKEK.gibbsTotalMass] using herror
    _ ≤ M * (Csource * Real.exp (-lam / ε)) *
          (Csource * (1 + ε⁻¹)) := hprod
    _ ≤ Cη * ε⁻¹ * ε⁻¹ * Real.exp (-(lam - η) / ε) := by
          dsimp [M, Cη]
          calc
            Ctime * ε⁻¹ * Real.exp (η / ε) *
                (Csource * Real.exp (-lam / ε)) * (Csource * (1 + ε⁻¹)) =
              (Ctime * Csource * Csource) * ε⁻¹ * (1 + ε⁻¹) *
                (Real.exp (η / ε) * Real.exp (-lam / ε)) := by ring
            _ ≤ (Ctime * Csource * Csource) * ε⁻¹ * (2 * ε⁻¹) *
                (Real.exp (η / ε) * Real.exp (-lam / ε)) := by
                  gcongr
            _ = (2 * Ctime * Csource * Csource) * ε⁻¹ * ε⁻¹ *
                Real.exp (-(lam - η) / ε) := by rw [hexp]; ring

end GKEK.Internal.Wells

end
