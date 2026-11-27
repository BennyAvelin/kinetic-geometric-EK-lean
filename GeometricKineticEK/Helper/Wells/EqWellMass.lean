/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqWellIndicatorError
public import GeometricKineticEK.Helper.Wells.EqLocalMassLowerBound

/-! # Relative full-well mass asymptotic -/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

namespace GKEK.Internal.Wells

/-- Under `Standing`, the dimension is positive: `q_a ≠ q_b` is impossible in `Pos 0`. -/
private theorem wellMass_dim_pos {d : ℕ} {U : GKEK.Pos d → ℝ} {q_a q_b : GKEK.Pos d}
    (hStanding : GKEK.Standing U q_a q_b) : 0 < d := by
  by_contra hnot
  have hd0 : d = 0 := Nat.eq_zero_of_not_pos hnot
  subst d
  exact hStanding.ne (Subsingleton.elim _ _)

/-- A connected component inside a closed set is closed. -/
private theorem wellMass_isClosed_connectedComponentIn {α : Type*} [TopologicalSpace α]
    {F : Set α} (hF : IsClosed F) (x : α) : IsClosed (connectedComponentIn F x) := by
  by_cases hx : x ∈ F
  · refine isClosed_of_closure_subset ?_
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx))
      (closure_minimal (connectedComponentIn_subset F x) hF)
  · rw [connectedComponentIn_eq_empty hx]
    exact isClosed_empty

/-- The selected adjoint potential is measurable with values in `[0, 1]`. -/
private theorem wellMass_selected_measurable {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (q_a q_b : GKEK.Pos d) (hStanding : GKEK.Standing U q_a q_b)
    (γ ε lam r_a r_b : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hra : 0 < r_a) (hrb : 0 < r_b)
    (A B : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1)
    (hA_ball : Metric.ball (GKEK.Phase.mk q_a 0) r_a ⊆ A.1)
    (hB_ball : Metric.ball (GKEK.Phase.mk q_b 0) r_b ⊆ B.1)
    (hAwell : A.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_a 0))
    (hBwell : B.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_b 0)) :
    Measurable (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1) ∧
      ∀ x, 0 ≤ GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1 x ∧
        GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1 x ≤ 1 := by
  have hd : 0 < d := wellMass_dim_pos hStanding
  have hqa_min : IsLocalMin U q_a := by
    change q_a ∈ {q | IsLocalMin U q}
    rw [hStanding.minima]
    simp
  have hqb_min : IsLocalMin U q_b := by
    change q_b ∈ {q | IsLocalMin U q}
    rw [hStanding.minima]
    simp
  have hminima : ∀ q, IsLocalMin U q → q = q_a ∨ q = q_b := by
    intro q hq
    have hq' : q ∈ ({q_a, q_b} : Set (GKEK.Pos d)) := by
      rw [← hStanding.minima]
      exact hq
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hq'
  obtain ⟨hpen_cont, hrange, -, hpoint, -⟩ :=
    GKEK.Internal.Wells.cauchy_penalty_selected_equilibria hd U hU_lip
      hU_nonneg hU_confined q_a q_b hqa_min hqb_min hStanding.ne hminima γ ε lam r_a r_b
      hγ hε hra hrb A B hAB hA_ball hB_ball hAwell hBwell
  refine ⟨?_, hrange⟩
  let kseq : ℕ → {k : ℝ // 0 < k} := fun n => ⟨(n : ℝ) + 1, by positivity⟩
  have hkseq : Tendsto kseq atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt b.1
    filter_upwards [eventually_ge_atTop N] with n hn
    change b.1 ≤ (n : ℝ) + 1
    have hn' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  apply measurable_of_tendsto_metrizable (fun n => (hpen_cont (kseq n)).1.measurable)
  apply tendsto_pi_nhds.mpr
  intro x
  exact (hpoint x).comp hkseq

/-- The polynomial-times-exponential decay used to absorb the localization error. -/
private theorem wellMass_poly_exp_tendsto (K s κ : ℝ) (hκ : 0 < κ) :
    Tendsto (fun ε : ℝ => K * ((ε⁻¹) ^ s * Real.exp (-κ * ε⁻¹))) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s κ hκ).comp
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  simpa using h.const_mul K

/-- The quotient of the localization error by the local lower bound, as a polynomial times an
exponential in `ε⁻¹`. -/
private theorem wellMass_error_ratio (Cη c Ua lam κ d ε : ℝ) (hc : 0 < c) (hε : 0 < ε)
    (hκ : lam - κ = Ua + κ) :
    Cη * ε⁻¹ * ε⁻¹ * Real.exp (-(lam - κ) / ε) /
        (c * ε ^ (3 * d / 2) * Real.exp (-Ua / ε)) =
      Cη / c * ((ε⁻¹) ^ (2 + 3 * d / 2) * Real.exp (-κ * ε⁻¹)) := by
  have hεne : ε ≠ 0 := hε.ne'
  have hpos : 0 < ε ^ (3 * d / 2) := Real.rpow_pos_of_pos hε _
  have hexp : Real.exp (-(lam - κ) / ε) =
      Real.exp (-Ua / ε) * Real.exp (-κ * ε⁻¹) := by
    rw [← Real.exp_add]
    congr 1
    rw [hκ]
    field_simp
    ring
  have hrpow : (ε⁻¹) ^ (2 + 3 * d / 2) = ε⁻¹ * ε⁻¹ * (ε ^ (3 * d / 2))⁻¹ := by
    rw [Real.rpow_add (inv_pos.mpr hε), Real.inv_rpow hε.le (3 * d / 2), Real.rpow_two]
    ring
  rw [hexp, hrpow]
  have hexpne : Real.exp (-Ua / ε) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

/-- Equation (eq:well-mass). The mass `∫ h*_ε dμ_ε` is `(1 + o(1)) μ_ε(K_a(λ))`: by equation
(eq:well-indicator-error) with `η = (λ - U(q_a))/2` it differs from `μ_ε(K_a(λ))` by
`O(ε⁻² e^{-(λ-η)/ε})`, while equation (eq:local-mass-lower-bound) gives
`μ_ε(K_a(λ)) ≥ c ε^{3d/2} e^{-U(q_a)/ε}`. -/
theorem well_mass_asymptotic {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (q_a q_b : GKEK.Pos d) (hStanding : GKEK.Standing U q_a q_b)
    (γ lam : ℝ) (hγ : 0 < γ)
    (hlam : max (U q_a) (U q_b) < lam ∧
      lam < GKEK.Raw.commHeight U (GKEK.Phase.mk q_a 0) (GKEK.Phase.mk q_b 0))
    (A B : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (r_a r_b : ℝ) (hra : 0 < r_a) (hrb : 0 < r_b)
    (hA_ball : Metric.ball (GKEK.Phase.mk q_a 0) r_a ⊆ A.1)
    (hB_ball : Metric.ball (GKEK.Phase.mk q_b 0) r_b ⊆ B.1)
    (hAwell : A.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_a 0))
    (hBwell : B.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_b 0)) :
    Filter.Tendsto (fun ε : ℝ =>
      (∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1 x ∂GKEK.gibbs U ε) /
        (GKEK.gibbs U ε (GKEK.well U lam (GKEK.Phase.mk q_a 0))).toReal)
      (𝓝[>] 0) (𝓝 1) := by
  classical
  have hd : 0 < d := wellMass_dim_pos hStanding
  have hqa_lt : U q_a < lam := lt_of_le_of_lt (le_max_left _ _) hlam.1
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = (lam - U q_a) / 2 := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκdef]; linarith
  have hκeq : lam - κ = U q_a + κ := by rw [hκdef]; ring
  have hη : 0 < κ := hκ
  obtain ⟨Cη, hCη, εη, hεη, herr⟩ :=
    well_indicator_error U hU_lip hU_nonneg hU_confined q_a q_b hStanding γ lam κ hγ hη hlam
      A B hAB r_a r_b hra hrb hA_ball hB_ball hAwell hBwell
  obtain ⟨L, ε₀, hL, hε₀, hε₀1, hlow⟩ := local_mass_lower_bound U hU_lip q_a lam hqa_lt
  have hUconf' : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    obtain ⟨c, C, hc, hC, hconf⟩ := hU_confined
    exact ⟨c, hc, C, hC, hconf⟩
  obtain ⟨hZfin, htail⟩ := GKEK.Internal.Wells.gibbs_tail U hU_lip hU_nonneg hUconf'
    lam 1 one_pos le_rfl
  have hham_cont : Continuous (GKEK.ham U) :=
    (GKEK.Internal.Standing.hamiltonianSublevels hd U q_a q_b hStanding).1
  have hKclosed : IsClosed (GKEK.well U lam (GKEK.Phase.mk q_a 0)) :=
    wellMass_isClosed_connectedComponentIn (isClosed_le hham_cont continuous_const) _
  set vol : ℝ := (volume (Metric.ball (0 : GKEK.Pos d) 1)).toReal with hvol
  have hvol_pos : 0 < vol := by
    rw [hvol]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne'
      measure_ball_lt_top.ne
  set c : ℝ := vol ^ 2 * Real.exp (-L - 1 / 2) with hcdef
  have hc : 0 < c := by positivity
  have hmem : Set.Ioo (0 : ℝ) (min εη ε₀) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (lt_min hεη hε₀)
  have hmain : ∀ ε ∈ Set.Ioo (0 : ℝ) (min εη ε₀),
      |(∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1 x ∂GKEK.gibbs U ε) /
          (GKEK.gibbs U ε (GKEK.well U lam (GKEK.Phase.mk q_a 0))).toReal - 1| ≤
        Cη / c * (((ε⁻¹) ^ (2 + 3 * (d : ℝ) / 2)) * Real.exp (-κ * ε⁻¹)) := by
    intro ε hεmem
    obtain ⟨hε, hεlt⟩ := hεmem
    have hεη' : ε < εη := lt_of_lt_of_le hεlt (min_le_left _ _)
    have hεε₀ : ε ≤ ε₀ := (lt_of_lt_of_le hεlt (min_le_right _ _)).le
    have hε1 : ε ≤ 1 := hεε₀.trans hε₀1
    have instWellsEqWellMassFiniteGibbs : IsFiniteMeasure (GKEK.gibbs U ε) := by
      refine ⟨?_⟩
      simpa [GKEK.gibbsTotalMass] using ((htail ε hε hε1).2.trans_lt hZfin)
    obtain ⟨hstar_meas, hstar_range⟩ := wellMass_selected_measurable U hU_lip hU_nonneg
      hU_confined q_a q_b hStanding γ ε lam r_a r_b hγ hε hra hrb A B hAB hA_ball hB_ball
      hAwell hBwell
    have hKmeas : MeasurableSet (GKEK.well U lam (GKEK.Phase.mk q_a 0)) :=
      hKclosed.measurableSet
    have hint_star : Integrable
        (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1) (GKEK.gibbs U ε) := by
      refine Integrable.of_bound (C := 1) hstar_meas.aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hstar_range x).1, (hstar_range x).2]
    have hint_ind : Integrable ((GKEK.well U lam (GKEK.Phase.mk q_a 0)).indicator
        (fun _ => (1 : ℝ))) (GKEK.gibbs U ε) := (integrable_const (1 : ℝ)).indicator hKmeas
    have hdiff : (∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1 x
          ∂GKEK.gibbs U ε) - (GKEK.gibbs U ε (GKEK.well U lam (GKEK.Phase.mk q_a 0))).toReal =
        ∫ x, (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1 x -
          (GKEK.well U lam (GKEK.Phase.mk q_a 0)).indicator (fun _ => (1 : ℝ)) x)
          ∂GKEK.gibbs U ε := by
      rw [integral_sub hint_star hint_ind, integral_indicator_const _ hKmeas, measureReal_def,
        smul_eq_mul, mul_one]
    have hE : ∫ x, |GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1 x -
          (GKEK.well U lam (GKEK.Phase.mk q_a 0)).indicator (fun _ => (1 : ℝ)) x|
          ∂GKEK.gibbs U ε ≤ Cη * ε⁻¹ * ε⁻¹ * Real.exp (-(lam - κ) / ε) :=
      herr ε hε hεη'
    have habs : |(∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1 x
          ∂GKEK.gibbs U ε) - (GKEK.gibbs U ε (GKEK.well U lam (GKEK.Phase.mk q_a 0))).toReal| ≤
        Cη * ε⁻¹ * ε⁻¹ * Real.exp (-(lam - κ) / ε) := by
      rw [hdiff]
      exact abs_integral_le_integral_abs.trans hE
    have hlow' := hlow ε hε hεε₀
    have hmfin : GKEK.gibbs U ε (GKEK.well U lam (GKEK.Phase.mk q_a 0)) ≠ ⊤ :=
      measure_ne_top _ _
    have hlowReal : c * ε ^ (3 * (d : ℝ) / 2) * Real.exp (-U q_a / ε) ≤
        (GKEK.gibbs U ε (GKEK.well U lam (GKEK.Phase.mk q_a 0))).toReal := by
      have h1 := ENNReal.toReal_mono hmfin hlow'
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)] at h1
      refine le_trans (le_of_eq ?_) h1
      rw [hcdef, hvol]
      ring
    have hlowpos : 0 < c * ε ^ (3 * (d : ℝ) / 2) * Real.exp (-U q_a / ε) := by positivity
    have hmpos := lt_of_lt_of_le hlowpos hlowReal
    have hBnn : 0 ≤ Cη * ε⁻¹ * ε⁻¹ * Real.exp (-(lam - κ) / ε) := by positivity
    rw [← wellMass_error_ratio Cη c (U q_a) lam κ d ε hc hε hκeq]
    have heq : (∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1 x
          ∂GKEK.gibbs U ε) /
        (GKEK.gibbs U ε (GKEK.well U lam (GKEK.Phase.mk q_a 0))).toReal - 1 =
        ((∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1 x
          ∂GKEK.gibbs U ε) -
          (GKEK.gibbs U ε (GKEK.well U lam (GKEK.Phase.mk q_a 0))).toReal) /
        (GKEK.gibbs U ε (GKEK.well U lam (GKEK.Phase.mk q_a 0))).toReal := by
      field_simp
    rw [heq, abs_div, abs_of_pos hmpos]
    calc _ ≤ Cη * ε⁻¹ * ε⁻¹ * Real.exp (-(lam - κ) / ε) /
          (GKEK.gibbs U ε (GKEK.well U lam (GKEK.Phase.mk q_a 0))).toReal :=
        div_le_div_of_nonneg_right habs hmpos.le
      _ ≤ _ := div_le_div_of_nonneg_left hBnn hlowpos hlowReal
  have hlim := wellMass_poly_exp_tendsto (Cη / c) (2 + 3 * (d : ℝ) / 2) κ hκ
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [hmem] with ε hε
  rw [Real.dist_eq]
  exact hmain ε hε

end GKEK.Internal.Wells
