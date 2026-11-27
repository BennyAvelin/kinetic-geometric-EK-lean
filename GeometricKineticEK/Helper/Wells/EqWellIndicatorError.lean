/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.PropMassLocalization
public import GeometricKineticEK.Helper.Wells.LemSeparator
public import GeometricKineticEK.Helper.Wells.EqGibbsTail
public import GeometricKineticEK.Helper.Wells.ItemCauchyPenalty
public import GeometricKineticEK.Helper.Standing.AssmStandingHamiltonianSublevels

/-! # Absolute error between the adjoint potential and the starting-well indicator -/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff

namespace GKEK.Internal.Wells

/-- Under `Standing`, the dimension is positive: `q_a ≠ q_b` is impossible in `Pos 0`. -/
private theorem wellIndicator_dim_pos {d : ℕ} {U : GKEK.Pos d → ℝ} {q_a q_b : GKEK.Pos d}
    (hStanding : GKEK.Standing U q_a q_b) : 0 < d := by
  by_contra hnot
  have hd0 : d = 0 := Nat.eq_zero_of_not_pos hnot
  subst d
  exact hStanding.ne (Subsingleton.elim _ _)

/-- A strict local minimum in the neighbourhood-filter form is a strict local minimum in the
metric-ball form. -/
private theorem wellIndicator_strict_ball {d : ℕ} (U : GKEK.Pos d → ℝ) (x : GKEK.Phase d)
    (h : ∃ s ∈ 𝓝 x, ∀ y ∈ s, y ≠ x → GKEK.ham U x < GKEK.ham U y) :
    ∃ r : ℝ, 0 < r ∧ ∀ y, dist y x < r → y ≠ x → GKEK.ham U x < GKEK.ham U y := by
  obtain ⟨s, hs, hstrict⟩ := h
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
  exact ⟨r, hr, fun y hy hne => hstrict y (hball (by simpa [Metric.mem_ball] using hy)) hne⟩

/-- The fixed smooth lifting of Lemma (lem:separator) at the level `lam`, together with the
two-component exhaustion of the sublevel set `{ham U ≤ lam}` by the wells of `x_a` and `x_b`. -/
private theorem wellIndicator_lifting {d : ℕ} (U : GKEK.Pos d → ℝ)
    (q_a q_b : GKEK.Pos d) (hStanding : GKEK.Standing U q_a q_b) (lam : ℝ)
    (hlam : max (U q_a) (U q_b) < lam ∧
      lam < GKEK.Raw.commHeight U (GKEK.Phase.mk q_a 0) (GKEK.Phase.mk q_b 0)) :
    IsCompact (GKEK.well U lam (GKEK.Phase.mk q_a 0)) ∧
      GKEK.well U lam (GKEK.Phase.mk q_a 0) ∪ GKEK.well U lam (GKEK.Phase.mk q_b 0) =
        {x | GKEK.ham U x ≤ lam} ∧
      ∃ f : GKEK.Phase d → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
        (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
        (∀ x ∈ GKEK.well U lam (GKEK.Phase.mk q_a 0), f x = 1) ∧
        (∀ x ∈ GKEK.well U lam (GKEK.Phase.mk q_b 0), f x = 0) ∧
        ∃ Kf : Set (GKEK.Phase d), IsCompact Kf ∧ Kf ⊆ {x | lam < GKEK.ham U x} ∧
          ∀ n : ℕ, 0 < n → tsupport (fun x => iteratedFDeriv ℝ n f x) ⊆ Kf := by
  have hd : 0 < d := wellIndicator_dim_pos hStanding
  obtain ⟨hcont, hcompact, hminset, hstrict⟩ :=
    GKEK.Internal.Standing.hamiltonianSublevels hd U q_a q_b hStanding
  have hxab : GKEK.Phase.mk q_a 0 ≠ GKEK.Phase.mk q_b 0 := by
    intro h
    exact hStanding.ne (by simpa [GKEK.Phase.q, GKEK.Phase.mk] using congrArg GKEK.Phase.q h)
  have hminima : ∀ x, IsLocalMin (GKEK.ham U) x →
      x = GKEK.Phase.mk q_a 0 ∨ x = GKEK.Phase.mk q_b 0 := by
    intro x hx
    have hx' : x ∈ {x : GKEK.Phase d | IsLocalMin (GKEK.ham U) x} := hx
    rw [hminset] at hx'
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hx'
  have hxa_strict := wellIndicator_strict_ball U _ (hstrict (GKEK.Phase.mk q_a 0) (by simp))
  have hxb_strict := wellIndicator_strict_ball U _ (hstrict (GKEK.Phase.mk q_b 0) (by simp))
  have hHa : GKEK.ham U (GKEK.Phase.mk q_a 0) = U q_a := by
    simp [GKEK.ham, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
  have hHb : GKEK.ham U (GKEK.Phase.mk q_b 0) = U q_b := by
    simp [GKEK.ham, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
  obtain ⟨-, hsep⟩ := GKEK.Internal.Wells.separator hd (⟨GKEK.ham U, hcont⟩ : C(GKEK.Phase d, ℝ))
    hcompact (GKEK.Phase.mk q_a 0) (GKEK.Phase.mk q_b 0) hxab hxa_strict hxb_strict hminima
  have hlam' : max (GKEK.ham U (GKEK.Phase.mk q_a 0)) (GKEK.ham U (GKEK.Phase.mk q_b 0)) < lam := by
    rw [hHa, hHb]
    exact hlam.1
  have h := hsep lam hlam' hlam.2
  dsimp only at h
  obtain ⟨hKa_compact, -, -, -, -, -, -, hunion, -, -, -, -, -, -, f, hf_smooth, hf_compact,
    hf_range, hfKa, hfKb, K₀, hK₀_compact, hK₀_high, hK₀_deriv, -⟩ := h
  exact ⟨hKa_compact, hunion, f, hf_smooth, hf_compact, hf_range, hfKa, hfKb, K₀, hK₀_compact,
    hK₀_high, hK₀_deriv⟩

/-- Pointwise comparison of the lifting with the indicator of the starting well: the two differ
only on the high-energy set `{lam ≤ ham U}`, where both are bounded by one. -/
private theorem wellIndicator_pointwise {d : ℕ} (U : GKEK.Pos d → ℝ) (lam : ℝ)
    (Ka Kb : Set (GKEK.Phase d))
    (hunion : Ka ∪ Kb = {x | GKEK.ham U x ≤ lam}) (f : GKEK.Phase d → ℝ)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hfKa : ∀ x ∈ Ka, f x = 1)
    (hfKb : ∀ x ∈ Kb, f x = 0) (x : GKEK.Phase d) :
    |f x - Ka.indicator (fun _ => (1 : ℝ)) x| ≤
      {y : GKEK.Phase d | lam ≤ GKEK.ham U y}.indicator (fun _ => (1 : ℝ)) x := by
  by_cases hxa : x ∈ Ka
  · rw [hfKa x hxa, Set.indicator_of_mem hxa, sub_self, abs_zero]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  · by_cases hxb : x ∈ Kb
    · rw [hfKb x hxb, Set.indicator_of_notMem hxa, sub_zero, abs_zero]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    · have hxS : x ∉ {y : GKEK.Phase d | GKEK.ham U y ≤ lam} := by
        rw [← hunion]
        simp [hxa, hxb]
      have hxS' : lam < GKEK.ham U x := lt_of_not_ge hxS
      have hmem : x ∈ {y : GKEK.Phase d | lam ≤ GKEK.ham U y} := hxS'.le
      rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hxa, sub_zero,
        abs_of_nonneg (hf_range x).1]
      exact (hf_range x).2

/-- The selected adjoint potential is measurable with values in `[0, 1]`. -/
private theorem wellIndicator_selected_measurable {d : ℕ} (U : GKEK.Pos d → ℝ)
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
  have hd : 0 < d := wellIndicator_dim_pos hStanding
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

/-- Equation (eq:well-indicator-error). The selected adjoint potential is within
`C_η ε⁻² e^{-(λ-η)/ε}` of the indicator of the starting well `K_a(λ)` in `L¹(μ_ε)`: fix the lifting
`f` of Lemma (lem:separator); it agrees with the indicator off `{λ ≤ H}`, so the error is the
localization bound of Proposition (prop:mass-localization) plus the Gibbs tail of equation
(eq:gibbs-tail). -/
theorem well_indicator_error {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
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
    (hBwell : B.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_b 0)) :
    ∃ Cη : ℝ, 0 ≤ Cη ∧ ∃ εη : ℝ, 0 < εη ∧ ∀ ε : ℝ, 0 < ε → ε < εη →
      let Ka := connectedComponentIn {x : GKEK.Phase d | GKEK.ham U x ≤ lam}
        (GKEK.Phase.mk q_a 0)
      ∫ x, |GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1 x -
          Ka.indicator (fun _ => (1 : ℝ)) x| ∂GKEK.gibbs U ε ≤
        Cη * ε⁻¹ * ε⁻¹ * Real.exp (-(lam - η) / ε) := by
  classical
  obtain ⟨hKa_compact, hunion, f, hf_smooth, hf_compact, hf_range, hfKa, hfKb, Kf, hKf_compact,
    hKf_high, hKf_deriv⟩ := wellIndicator_lifting U q_a q_b hStanding lam hlam
  obtain ⟨Cη, hCη, εη, hεη, hεηle, hloc⟩ :=
    GKEK.Internal.Wells.mass_localization_proposition U hU_lip hU_nonneg hU_confined
      q_a q_b hStanding γ lam η hγ hη hlam A B hAB r_a r_b hra hrb hA_ball hB_ball
      hAwell hBwell f hf_smooth hf_compact hf_range hfKa hfKb Kf hKf_compact hKf_high hKf_deriv
  have hUconf' : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    obtain ⟨c, C, hc, hC, hconf⟩ := hU_confined
    exact ⟨c, hc, C, hC, hconf⟩
  obtain ⟨hZfin, htail⟩ := GKEK.Internal.Wells.gibbs_tail U hU_lip hU_nonneg hUconf'
    lam 1 one_pos le_rfl
  refine ⟨Cη + Real.exp lam * (GKEK.gibbsTotalMass U 1).toReal, by positivity, εη, hεη, ?_⟩
  intro ε hε hεlt
  have hε1 : ε ≤ 1 := (hεlt.le).trans hεηle
  intro Ka
  have hKa : Ka = GKEK.well U lam (GKEK.Phase.mk q_a 0) := rfl
  clear_value Ka
  subst hKa
  let μ : Measure (GKEK.Phase d) := GKEK.gibbs U ε
  have instWellsEqWellIndicatorErrorFiniteGibbs : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simpa [μ, GKEK.gibbsTotalMass] using ((htail ε hε hε1).2.trans_lt hZfin)
  obtain ⟨hstar_meas, hstar_range⟩ := wellIndicator_selected_measurable U hU_lip hU_nonneg
    hU_confined q_a q_b hStanding γ ε lam r_a r_b hγ hε hra hrb A B hAB hA_ball hB_ball
    hAwell hBwell
  have hham_cont : Continuous (GKEK.ham U) :=
    (GKEK.Internal.Standing.hamiltonianSublevels (wellIndicator_dim_pos hStanding) U q_a q_b
      hStanding).1
  have hT_meas : MeasurableSet {y : GKEK.Phase d | lam ≤ GKEK.ham U y} :=
    measurableSet_le measurable_const hham_cont.measurable
  have hind_meas : Measurable
      ((GKEK.well U lam (GKEK.Phase.mk q_a 0)).indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator hKa_compact.isClosed.measurableSet
  have hind_range : ∀ x, 0 ≤ (GKEK.well U lam (GKEK.Phase.mk q_a 0)).indicator
      (fun _ => (1 : ℝ)) x ∧ (GKEK.well U lam (GKEK.Phase.mk q_a 0)).indicator
      (fun _ => (1 : ℝ)) x ≤ 1 := fun x =>
    ⟨Set.indicator_nonneg (fun _ _ => zero_le_one) _,
      Set.indicator_le_self' (fun _ _ => zero_le_one) x |>.trans_eq rfl⟩
  have hf_meas : Measurable f := hf_smooth.continuous.measurable
  have hint_of_range : ∀ g h : GKEK.Phase d → ℝ, Measurable g → Measurable h →
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) → (∀ x, 0 ≤ h x ∧ h x ≤ 1) →
        Integrable (fun x => |g x - h x|) μ := by
    intro g h hg hh hgr hhr
    refine Integrable.of_bound (C := 1) ((hg.sub hh).abs.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    constructor <;> linarith [(hgr x).1, (hgr x).2, (hhr x).1, (hhr x).2]
  have hint1 := hint_of_range _ _ hstar_meas hf_meas hstar_range hf_range
  have hint2 := hint_of_range _ _ hstar_meas hind_meas hstar_range hind_range
  have hintT : Integrable ({y : GKEK.Phase d | lam ≤ GKEK.ham U y}.indicator
      (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hT_meas
  have hmono : ∫ x, |GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1 x -
        (GKEK.well U lam (GKEK.Phase.mk q_a 0)).indicator (fun _ => (1 : ℝ)) x| ∂μ ≤
      ∫ x, (|GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1 x - f x| +
        {y : GKEK.Phase d | lam ≤ GKEK.ham U y}.indicator (fun _ => (1 : ℝ)) x) ∂μ := by
    refine integral_mono hint2 (hint1.add hintT) fun x => ?_
    have hpt := wellIndicator_pointwise U lam (GKEK.well U lam (GKEK.Phase.mk q_a 0))
      (GKEK.well U lam (GKEK.Phase.mk q_b 0)) hunion f hf_range hfKa hfKb x
    calc _ ≤ |GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1 x - f x| +
          |f x - (GKEK.well U lam (GKEK.Phase.mk q_a 0)).indicator (fun _ => (1 : ℝ)) x| :=
        abs_sub_le _ _ _
      _ ≤ _ := add_le_add le_rfl hpt
  have hsplit : ∫ x, (|GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1 x - f x| +
        {y : GKEK.Phase d | lam ≤ GKEK.ham U y}.indicator (fun _ => (1 : ℝ)) x) ∂μ =
      ∫ x, |GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1 x - f x| ∂μ +
        (μ {y : GKEK.Phase d | lam ≤ GKEK.ham U y}).toReal := by
    rw [integral_add hint1 hintT, integral_indicator_const _ hT_meas, measureReal_def,
      smul_eq_mul, mul_one]
  have hlocε := (hloc ε hε hεlt).1
  have hE_nonneg : 0 ≤ Real.exp (-(lam - η) / ε) := (Real.exp_pos _).le
  have hinv : 1 ≤ ε⁻¹ * ε⁻¹ :=
    one_le_mul_of_one_le_of_one_le ((one_le_inv₀ hε).mpr hε1) ((one_le_inv₀ hε).mpr hε1)
  have hE_le : Real.exp (-(lam - η) / ε) ≤ ε⁻¹ * ε⁻¹ * Real.exp (-(lam - η) / ε) :=
    le_mul_of_one_le_left hE_nonneg hinv
  have htailReal : (μ {y : GKEK.Phase d | lam ≤ GKEK.ham U y}).toReal ≤
      Real.exp lam * (GKEK.gibbsTotalMass U 1).toReal * Real.exp (-(lam - η) / ε) := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZfin.ne) (htail ε hε hε1).1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h1
    refine h1.trans ?_
    have hexp : Real.exp (-lam / ε + lam / 1) ≤ Real.exp lam * Real.exp (-(lam - η) / ε) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : -lam / ε ≤ -(lam - η) / ε := by
        rw [div_le_div_iff_of_pos_right hε]
        linarith
      linarith [div_one lam]
    have hZnn : 0 ≤ (GKEK.gibbsTotalMass U 1).toReal := ENNReal.toReal_nonneg
    calc Real.exp (-lam / ε + lam / 1) * (GKEK.gibbsTotalMass U 1).toReal
        ≤ (Real.exp lam * Real.exp (-(lam - η) / ε)) * (GKEK.gibbsTotalMass U 1).toReal :=
          mul_le_mul_of_nonneg_right hexp hZnn
      _ = _ := by ring
  have hZnn : 0 ≤ Real.exp lam * (GKEK.gibbsTotalMass U 1).toReal :=
    mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
  calc _ ≤ _ := hmono
    _ = _ := hsplit
    _ ≤ Cη * ε⁻¹ * ε⁻¹ * Real.exp (-(lam - η) / ε) +
        Real.exp lam * (GKEK.gibbsTotalMass U 1).toReal * Real.exp (-(lam - η) / ε) :=
      add_le_add hlocε htailReal
    _ ≤ Cη * ε⁻¹ * ε⁻¹ * Real.exp (-(lam - η) / ε) +
        Real.exp lam * (GKEK.gibbsTotalMass U 1).toReal *
          (ε⁻¹ * ε⁻¹ * Real.exp (-(lam - η) / ε)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hE_le hZnn)
    _ = _ := by ring

end GKEK.Internal.Wells
