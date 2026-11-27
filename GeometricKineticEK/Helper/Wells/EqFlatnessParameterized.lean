/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqFlatnessLocalUpper
public import GeometricKineticEK.Helper.Wells.ThmFlatnessLocalizationToUnweighted

/-! # Penalty-uniform exponential bound with a polynomial factor -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace GKEK.Internal.Wells

/-- The `L²` norm of a `MemLp 2` function, as a real number, is the square root of the integral of
its square. -/
private theorem flatnessParam_eLpNorm_toReal {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : MemLp f (2 : ℝ≥0∞) μ) :
    (eLpNorm f 2 μ).toReal = Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  have hform : eLpNorm f 2 μ =
      ENNReal.ofReal (Real.sqrt (∫ x, |f x| ^ 2 ∂μ)) := by
    rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top]
    congr 1
    norm_num [Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs]
  rw [hform, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  simp only [sq_abs]

/-- Taking the square root of the localization estimate: if `I ≤ C' ε⁻² e^{-g/ε}` then
`√I ≤ √C' ε⁻¹ e^{-g/(2ε)}`. -/
private theorem flatnessParam_sqrt_le {C' ε g I : ℝ} (hε : 0 < ε) (hC' : 0 ≤ C')
    (hI : I ≤ C' * ε⁻¹ * ε⁻¹ * Real.exp (-g / ε)) :
    Real.sqrt I ≤ Real.sqrt C' * ε⁻¹ * Real.exp (-g / (2 * ε)) := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hexp : Real.exp (-g / (2 * ε)) ^ 2 = Real.exp (-g / ε) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  calc
    I ≤ C' * ε⁻¹ * ε⁻¹ * Real.exp (-g / ε) := hI
    _ = (Real.sqrt C' * ε⁻¹ * Real.exp (-g / (2 * ε))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hC', hexp]
      ring

/-- The polynomial factor `ε^{-3d/2}` times `ε⁻¹` is `ε^{-(1 + 3d/2)}`. -/
private theorem flatnessParam_rpow {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    ε ^ (-(1 + a)) = ε⁻¹ * ε ^ (-a) := by
  rw [show -(1 + a) = -1 + -a by ring, Real.rpow_add hε, Real.rpow_neg_one]

/-- A guarded supremum is bounded by any nonnegative pointwise bound. -/
private theorem flatnessParam_sSup_insert_le {α : Type*} (S : Set α) (w : α → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (h : ∀ x ∈ S, w x ≤ M) : sSup (insert (0 : ℝ) (w '' S)) ≤ M := by
  refine csSup_le (insert_nonempty _ _) ?_
  rintro y (rfl | ⟨x, hx, rfl⟩)
  · exact hM
  · exact h x hx

/-- Combining the local upper bound with the square root of the localization estimate. -/
private theorem flatnessParam_pointwise {C C' ε g I w : ℝ} {e : ℝ} (hε : 0 < ε)
    (hC : 0 ≤ C) (hC' : 0 ≤ C') (hI : I ≤ C' * ε⁻¹ * ε⁻¹ * Real.exp (-g / ε))
    (hw : w ≤ C * ε ^ (-e) * Real.sqrt I) :
    w ≤ C * Real.sqrt C' * ε ^ (-(1 + e)) * Real.exp (-g / (2 * ε)) := by
  have hs := flatnessParam_sqrt_le hε hC' hI
  have hpow : 0 ≤ ε ^ (-e) := (Real.rpow_pos_of_pos hε _).le
  calc
    w ≤ C * ε ^ (-e) * Real.sqrt I := hw
    _ ≤ C * ε ^ (-e) * (Real.sqrt C' * ε⁻¹ * Real.exp (-g / (2 * ε))) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = C * Real.sqrt C' * ε ^ (-(1 + e)) * Real.exp (-g / (2 * ε)) := by
      rw [flatnessParam_rpow hε]
      ring

set_option linter.style.longLine false in
/-- Equation (eq:flatness-parameterized). For every `0 < η < λ - λ₀` there are `C_η` and `ε_η` such
that, for all `0 < ε < ε_η` and all `k ≥ 1`,
`sup_{V_a} (1 - h*_{k,ε}) + sup_{V_b} h*_{k,ε} ≤ C_η ε^{-1-3d/2} exp(-(λ-λ₀-η)/(2ε))`, with both
real suprema guarded by the neutral element `0`. -/
theorem flatness_parameterized {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 ≤ C₀ ∧ ∀ q, c₀ * ‖q‖ ^ 2 - C₀ ≤ U q)
    (q_a q_b : GKEK.Pos d) (hStanding : GKEK.Standing U q_a q_b) (γ lam lam₀ : ℝ) (hγ : 0 < γ)
    (hlam : max (U q_a) (U q_b) < lam ∧
      lam < GKEK.Raw.commHeight U (GKEK.Phase.mk q_a 0) (GKEK.Phase.mk q_b 0))
    (A B : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (r_a r_b : ℝ) (hra : 0 < r_a) (hrb : 0 < r_b)
    (hA_ball : Metric.ball (GKEK.Phase.mk q_a 0) r_a ⊆ A.1)
    (hB_ball : Metric.ball (GKEK.Phase.mk q_b 0) r_b ⊆ B.1)
    (hA_well : A.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_a 0))
    (hB_well : B.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_b 0)) (f : GKEK.Phase d → ℝ)
    (hf_smooth : ContDiff ℝ ∞ f) (hf_compact : HasCompactSupport f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hfKa : ∀ x ∈ connectedComponentIn {x : GKEK.Phase d | GKEK.ham U x ≤ lam}
      (GKEK.Phase.mk q_a 0), f x = 1)
    (hfKb : ∀ x ∈ connectedComponentIn {x : GKEK.Phase d | GKEK.ham U x ≤ lam}
      (GKEK.Phase.mk q_b 0), f x = 0)
    (Kf : Set (GKEK.Phase d)) (hKf_compact : IsCompact Kf)
    (hKf_high : Kf ⊆ {x | lam < GKEK.ham U x})
    (hKf_deriv : ∀ n : ℕ, 0 < n → tsupport (fun x => iteratedFDeriv ℝ n f x) ⊆ Kf)
    (Va Vb VaTilde VbTilde : Set (GKEK.Phase d))
    (hVa : IsOpen Va ∧ Bornology.IsBounded Va ∧ closure Va ⊆ VaTilde)
    (hVb : IsOpen Vb ∧ Bornology.IsBounded Vb ∧ closure Vb ⊆ VbTilde)
    (hVaTilde : IsOpen VaTilde ∧ Bornology.IsBounded VaTilde)
    (hVbTilde : IsOpen VbTilde ∧ Bornology.IsBounded VbTilde) (hA_outer : A.1 ⊆ VaTilde)
    (hB_outer : B.1 ⊆ VbTilde) (hfVa : ∀ x ∈ VaTilde, f x = 1) (hfVb : ∀ x ∈ VbTilde, f x = 0)
    (hlam₀ : lam₀ = max (sSup (GKEK.ham U '' VaTilde)) (sSup (GKEK.ham U '' VbTilde)) ∧ lam₀ < lam) :
    ∀ η : ℝ, 0 < η → η < lam - lam₀ → ∃ Cη : ℝ, 0 ≤ Cη ∧ ∃ εη : ℝ, 0 < εη ∧ εη ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ε < εη → ∀ k : ℝ, 1 ≤ k →
        sSup (insert (0 : ℝ) (Set.image (fun x =>
          1 - GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k A.1 B.1 x) Va)) +
        sSup (insert (0 : ℝ) (Set.image
          (GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k A.1 B.1) Vb)) ≤
          Cη * ε ^ (-(1 + 3 * (d : ℝ) / 2)) * Real.exp (-(lam - lam₀ - η) / (2 * ε)) := by
  intro η hη hηgap
  have hd : 0 < d := by
    by_contra hnot
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos hnot
    subst d
    exact hStanding.ne (Subsingleton.elim q_a q_b)
  obtain ⟨C, hC, ε₁, hε₁, hε₁le, hlocal⟩ := flatness_local_upper hd U q_a q_b hStanding γ lam lam₀
    hγ hlam A B hAB r_a r_b hra hrb hA_ball hB_ball hA_well hB_well f hf_smooth hf_compact
    hf_range hfKa hfKb Kf hKf_compact hKf_high hKf_deriv Va Vb VaTilde VbTilde hVa hVb hVaTilde
    hVbTilde hA_outer hB_outer hfVa hfVb hlam₀
  obtain ⟨C', hC', ε₂, hε₂, hε₂le, hloc⟩ := flatness_localization_to_unweighted U hU_lip hU_nonneg
    hU_confined q_a q_b hStanding γ lam lam₀ hγ hlam A B hAB r_a r_b hra hrb hA_ball hB_ball
    hA_well hB_well f hf_smooth hf_compact hf_range hfKa hfKb Kf hKf_compact hKf_high hKf_deriv
    Va Vb VaTilde VbTilde hVa hVb hVaTilde hVbTilde hA_outer hB_outer hfVa hfVb hlam₀ η hη hηgap
  refine ⟨2 * (C * Real.sqrt C'), by positivity, min ε₁ ε₂, lt_min hε₁ hε₂,
    (min_le_left _ _).trans hε₁le, ?_⟩
  intro ε hε hεlt k hk
  obtain ⟨-, -, hUa, hUb⟩ := hlocal ε hε (lt_of_lt_of_le hεlt (min_le_left _ _)) k hk
  obtain ⟨-, -, hIa, hIb⟩ := hloc ε hε (lt_of_lt_of_le hεlt (min_le_right _ _)) k hk
  obtain ⟨hMa, hMb, -, -⟩ := hlocal ε hε (lt_of_lt_of_le hεlt (min_le_left _ _)) k hk
  have hM : 0 ≤ C * Real.sqrt C' * ε ^ (-(1 + 3 * (d : ℝ) / 2)) *
      Real.exp (-(lam - lam₀ - η) / (2 * ε)) := by positivity
  have hsa := flatnessParam_eLpNorm_toReal hMa
  have hsb := flatnessParam_eLpNorm_toReal hMb
  have ha : sSup (insert (0 : ℝ) ((fun x => 1 - penalizedAdjointPotential U γ ε k A.1 B.1 x) '' Va))
      ≤ C * Real.sqrt C' * ε ^ (-(1 + 3 * (d : ℝ) / 2)) *
        Real.exp (-(lam - lam₀ - η) / (2 * ε)) := by
    refine flatnessParam_sSup_insert_le _ _ _ hM fun x hx => ?_
    refine flatnessParam_pointwise hε hC hC'.le hIa ?_
    simpa only [neg_div, hsa] using hUa x hx
  have hb : sSup (insert (0 : ℝ) (penalizedAdjointPotential U γ ε k A.1 B.1 '' Vb))
      ≤ C * Real.sqrt C' * ε ^ (-(1 + 3 * (d : ℝ) / 2)) *
        Real.exp (-(lam - lam₀ - η) / (2 * ε)) := by
    refine flatnessParam_sSup_insert_le _ _ _ hM fun x hx => ?_
    refine flatnessParam_pointwise hε hC hC'.le hIb ?_
    simpa only [neg_div, hsb] using hUb x hx
  linarith

end GKEK.Internal.Wells
