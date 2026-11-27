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

/-! # From global weighted `L¹` localization to local unweighted `L²` -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace GKEK.Internal.Wells

/-- On a measurable set where the Hamiltonian is at most `lam₀`, the Gibbs measure dominates
`exp (-lam₀ / ε)` times Lebesgue measure. -/
private theorem flatnessUnweighted_measure_le {d : ℕ} (U : GKEK.Pos d → ℝ) (ε lam₀ : ℝ)
    (hε : 0 < ε) (S : Set (GKEK.Phase d)) (hS : MeasurableSet S)
    (hSham : ∀ x ∈ S, GKEK.ham U x ≤ lam₀) :
    ENNReal.ofReal (Real.exp (-lam₀ / ε)) • (volume.restrict S) ≤
      (GKEK.gibbs U ε).restrict S := by
  have hrestrict : (GKEK.gibbs U ε).restrict S =
      (volume.restrict S).withDensity
        (fun x => ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) := by
    unfold GKEK.gibbs
    exact restrict_withDensity hS _
  rw [hrestrict, ← withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem hS] with x hx
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have h := hSham x hx
  rw [div_le_div_iff_of_pos_right hε]
  linarith

/-- Comparison of a Lebesgue set integral with a Gibbs-weighted integral, using only `ham ≤ lam₀` on
the set (`H ≤ λ₀`). -/
private theorem flatnessUnweighted_integral_le {d : ℕ} (U : GKEK.Pos d → ℝ) (ε lam₀ : ℝ)
    (hε : 0 < ε) (S : Set (GKEK.Phase d)) (hS : MeasurableSet S)
    (hSham : ∀ x ∈ S, GKEK.ham U x ≤ lam₀) (w e : GKEK.Phase d → ℝ)
    (hw : Measurable w) (hwe : ∀ x ∈ S, w x ^ 2 ≤ e x) (he0 : ∀ x, 0 ≤ e x)
    (he : Integrable e (GKEK.gibbs U ε)) :
    ∫ x in S, w x ^ 2 ∂volume ≤ Real.exp (lam₀ / ε) * ∫ x, e x ∂GKEK.gibbs U ε := by
  have hle := flatnessUnweighted_measure_le U ε lam₀ hε S hS hSham
  have hint : Integrable (fun x => w x ^ 2) ((GKEK.gibbs U ε).restrict S) := by
    refine Integrable.mono' he.restrict (hw.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hS] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hwe x hx
  have h1 : ∫ x, w x ^ 2 ∂(ENNReal.ofReal (Real.exp (-lam₀ / ε)) • volume.restrict S) ≤
      ∫ x, w x ^ 2 ∂((GKEK.gibbs U ε).restrict S) :=
    integral_mono_measure hle (Filter.Eventually.of_forall fun x => sq_nonneg _) hint
  rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul] at h1
  have h2 : ∫ x, w x ^ 2 ∂((GKEK.gibbs U ε).restrict S) ≤
      ∫ x in S, e x ∂(GKEK.gibbs U ε) :=
    integral_mono_ae hint he.restrict (by
      filter_upwards [ae_restrict_mem hS] with x hx using hwe x hx)
  have h3 : ∫ x in S, e x ∂(GKEK.gibbs U ε) ≤ ∫ x, e x ∂(GKEK.gibbs U ε) :=
    setIntegral_le_integral he (Filter.Eventually.of_forall he0)
  have h4 : Real.exp (-lam₀ / ε) * ∫ x in S, w x ^ 2 ∂volume ≤
      ∫ x, e x ∂(GKEK.gibbs U ε) := h1.trans (h2.trans h3)
  have hpos : 0 < Real.exp (-lam₀ / ε) := Real.exp_pos _
  have hinv : Real.exp (lam₀ / ε) = (Real.exp (-lam₀ / ε))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [hinv, ← div_eq_inv_mul, le_div_iff₀ hpos]
  linarith


/-- At a minimum point `(q, 0)` the Hamiltonian equals `U q`. -/
private theorem flatnessUnweighted_ham_mk_zero {d : ℕ} (U : GKEK.Pos d → ℝ) (q : GKEK.Pos d) :
    GKEK.ham U (GKEK.Phase.mk q 0) = U q := by
  simp [GKEK.ham, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]

/-- Strict-minimum data of the Hamiltonian in the form used by Lemma (lem:separator). -/
private theorem flatnessUnweighted_strict {d : ℕ} (U : GKEK.Pos d → ℝ) (x : GKEK.Phase d)
    (h : ∃ s ∈ nhds x, ∀ y ∈ s, y ≠ x → GKEK.ham U x < GKEK.ham U y) :
    ∃ r : ℝ, 0 < r ∧ ∀ y, dist y x < r → y ≠ x → GKEK.ham U x < GKEK.ham U y := by
  obtain ⟨s, hs, hstrict⟩ := h
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
  exact ⟨r, hr, fun y hy hyx => hstrict y (hball hy) hyx⟩

/-- Lemma (lem:separator), applied to the kinetic Hamiltonian via the hamiltonian sublevels step in
the proof of the standing assumptions: for levels strictly between the minima heights and the
communication height, the two wells are disjoint and exhaust the sublevel set. -/
private theorem flatnessUnweighted_split {d : ℕ} (hd : 0 < d) (U : GKEK.Pos d → ℝ)
    (q_a q_b : GKEK.Pos d) (hStanding : GKEK.Standing U q_a q_b) (lam : ℝ)
    (hlam : max (U q_a) (U q_b) < lam ∧
      lam < GKEK.Raw.commHeight U (GKEK.Phase.mk q_a 0) (GKEK.Phase.mk q_b 0)) :
    Disjoint (GKEK.well U lam (GKEK.Phase.mk q_a 0)) (GKEK.well U lam (GKEK.Phase.mk q_b 0)) ∧
      GKEK.well U lam (GKEK.Phase.mk q_a 0) ∪ GKEK.well U lam (GKEK.Phase.mk q_b 0) =
        {x | GKEK.ham U x ≤ lam} := by
  obtain ⟨hham, hcompact, hmin, hstrict⟩ :=
    GKEK.Internal.Standing.hamiltonianSublevels hd U q_a q_b hStanding
  let H : ContinuousMap (GKEK.Phase d) ℝ := ⟨GKEK.ham U, hham⟩
  have hxab : GKEK.Phase.mk q_a 0 ≠ GKEK.Phase.mk q_b 0 := by
    intro h
    exact hStanding.ne (congrArg GKEK.Phase.q h)
  have hHa : H (GKEK.Phase.mk q_a 0) = U q_a := flatnessUnweighted_ham_mk_zero U q_a
  have hHb : H (GKEK.Phase.mk q_b 0) = U q_b := flatnessUnweighted_ham_mk_zero U q_b
  have hxa_strict := flatnessUnweighted_strict U (GKEK.Phase.mk q_a 0)
    (hstrict (GKEK.Phase.mk q_a 0) (by simp))
  have hxb_strict := flatnessUnweighted_strict U (GKEK.Phase.mk q_b 0)
    (hstrict (GKEK.Phase.mk q_b 0) (by simp))
  have hminima : ∀ x, IsLocalMin H x → x = GKEK.Phase.mk q_a 0 ∨ x = GKEK.Phase.mk q_b 0 := by
    intro x hx
    have hx' : x ∈ {x : GKEK.Phase d | IsLocalMin (GKEK.ham U) x} := hx
    rw [hmin] at hx'
    simpa using hx'
  obtain ⟨-, hsep⟩ := GKEK.Internal.Wells.separator hd H hcompact (GKEK.Phase.mk q_a 0)
    (GKEK.Phase.mk q_b 0) hxab hxa_strict hxb_strict hminima
  have hlo : max (H (GKEK.Phase.mk q_a 0)) (H (GKEK.Phase.mk q_b 0)) < lam := by
    rw [hHa, hHb]
    exact hlam.1
  obtain ⟨-, -, -, -, -, -, hdisj, hunion, -⟩ := hsep lam hlo hlam.2
  exact ⟨hdisj, hunion⟩

/-- The exponential bookkeeping of: multiplying the localization rate `C ε⁻² e^{-(λ-η)/ε}` by
`e^{λ₀/ε}` gives `C ε⁻² e^{-(λ-λ₀-η)/ε}`. -/
private theorem flatnessUnweighted_rate {C ε lam lam₀ η I J : ℝ} (hε : 0 < ε)
    (hI : I ≤ Real.exp (lam₀ / ε) * J)
    (hJ : J ≤ C * ε⁻¹ * ε⁻¹ * Real.exp (-(lam - η) / ε)) :
    I ≤ (C + 1) * ε⁻¹ * ε⁻¹ * Real.exp (-(lam - lam₀ - η) / ε) := by
  have hexp : Real.exp (lam₀ / ε) * Real.exp (-(lam - η) / ε) =
      Real.exp (-(lam - lam₀ - η) / ε) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have hX : 0 ≤ ε⁻¹ * ε⁻¹ * Real.exp (-(lam - lam₀ - η) / ε) := by positivity
  calc
    I ≤ Real.exp (lam₀ / ε) * J := hI
    _ ≤ Real.exp (lam₀ / ε) * (C * ε⁻¹ * ε⁻¹ * Real.exp (-(lam - η) / ε)) :=
        mul_le_mul_of_nonneg_left hJ (Real.exp_pos _).le
    _ = C * (ε⁻¹ * ε⁻¹ * Real.exp (-(lam - lam₀ - η) / ε)) := by rw [← hexp]; ring
    _ ≤ (C + 1) * ε⁻¹ * ε⁻¹ * Real.exp (-(lam - lam₀ - η) / ε) := by nlinarith

-- The source premise `η < λ - λ₀` is kept for a faithful statement; the proof does not need it.
set_option linter.unusedVariables false in
/-- The localization to unweighted step in the proof of Theorem (thm:flatness). The outer
neighborhoods `Ṽ_a, Ṽ_b` lie in the wells `K_a(λ), K_b(λ)` (separator decomposition, `f = 1` on
`Ṽ_a`, `f = 0` on `Ṽ_b`, `H ≤ λ₀ < λ` there), and the finite-penalty errors
`w_{a,k} = 1 - h*_{k,ε}`, `w_{b,k} = h*_{k,ε}` satisfy `∫_{Ṽ_i} w_{i,k}² ≤ C_η ε⁻² e^{-(λ-λ₀-η)/ε}`
for `0 < ε < ε_η` and all `k ≥ 1`. -/
theorem flatness_localization_to_unweighted {d : ℕ} (U : GKEK.Pos d → ℝ)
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
    (hlam₀ : lam₀ = max (sSup (GKEK.ham U '' VaTilde)) (sSup (GKEK.ham U '' VbTilde)) ∧ lam₀ < lam)
    (η : ℝ) (hη : 0 < η) (hηgap : η < lam - lam₀) :
    ∃ Cη : ℝ, 0 < Cη ∧ ∃ εη : ℝ, 0 < εη ∧ εη ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ε < εη → ∀ k : ℝ, 1 ≤ k →
        let wa := fun x =>
          1 - GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k A.1 B.1 x
        let wb := GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k A.1 B.1
        (VaTilde ⊆ GKEK.well U lam (GKEK.Phase.mk q_a 0)) ∧
        (VbTilde ⊆ GKEK.well U lam (GKEK.Phase.mk q_b 0)) ∧
        (∫ x in VaTilde, wa x ^ 2 ∂volume ≤
          Cη * ε⁻¹ * ε⁻¹ * Real.exp (-(lam - lam₀ - η) / ε)) ∧
        (∫ x in VbTilde, wb x ^ 2 ∂volume ≤
          Cη * ε⁻¹ * ε⁻¹ * Real.exp (-(lam - lam₀ - η) / ε)) := by
  classical
  have hd : 0 < d := by
    by_contra hnot
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos hnot
    subst d
    exact hStanding.ne (Subsingleton.elim q_a q_b)
  obtain ⟨hham, -, -, -⟩ := GKEK.Internal.Standing.hamiltonianSublevels hd U q_a q_b hStanding
  have hsplit := flatnessUnweighted_split hd U q_a q_b hStanding lam hlam
  have hbdd : ∀ S : Set (GKEK.Phase d), Bornology.IsBounded S →
      ∀ x ∈ S, GKEK.ham U x ≤ sSup (GKEK.ham U '' S) := by
    intro S hS x hx
    refine le_csSup ?_ ⟨x, hx, rfl⟩
    exact (hS.isCompact_closure.image hham).bddAbove.mono (image_mono subset_closure)
  have hle_a : ∀ x ∈ VaTilde, GKEK.ham U x ≤ lam₀ := fun x hx => by
    rw [hlam₀.1]
    exact (hbdd _ hVaTilde.2 x hx).trans (le_max_left _ _)
  have hle_b : ∀ x ∈ VbTilde, GKEK.ham U x ≤ lam₀ := fun x hx => by
    rw [hlam₀.1]
    exact (hbdd _ hVbTilde.2 x hx).trans (le_max_right _ _)
  have hincl_a : VaTilde ⊆ GKEK.well U lam (GKEK.Phase.mk q_a 0) := by
    intro x hx
    have hxs : x ∈ {x | GKEK.ham U x ≤ lam} := (hle_a x hx).trans hlam₀.2.le
    rw [← hsplit.2] at hxs
    rcases hxs with hxa | hxb
    · exact hxa
    · have h0 := hfKb x hxb
      have h1 := hfVa x hx
      linarith
  have hincl_b : VbTilde ⊆ GKEK.well U lam (GKEK.Phase.mk q_b 0) := by
    intro x hx
    have hxs : x ∈ {x | GKEK.ham U x ≤ lam} := (hle_b x hx).trans hlam₀.2.le
    rw [← hsplit.2] at hxs
    rcases hxs with hxa | hxb
    · have h0 := hfKa x hxa
      have h1 := hfVb x hx
      linarith
    · exact hxb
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
  have hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    obtain ⟨c, C, hc, hC, hconf⟩ := hU_confined
    exact ⟨c, hc, C, hC, hconf⟩
  obtain ⟨Cη, hCη, εη, hεη, hεηle, hbound⟩ :=
    GKEK.Internal.Wells.mass_localization_proposition U hU_lip hU_nonneg hU_confined
      q_a q_b hStanding γ lam η hγ hη hlam A B hAB r_a r_b hra hrb hA_ball hB_ball
      hA_well hB_well f hf_smooth hf_compact hf_range hfKa hfKb Kf hKf_compact hKf_high
      hKf_deriv
  refine ⟨Cη + 1, by linarith, εη, hεη, hεηle, ?_⟩
  intro ε hε hεlt k hk
  have hεle : ε ≤ 1 := hεlt.le.trans hεηle
  have hk0 : 0 < k := by linarith
  dsimp only
  refine ⟨hincl_a, hincl_b, ?_⟩
  have hpen := GKEK.Internal.Wells.cauchy_penalty_selected_equilibria hd U hU_lip hU_nonneg
    hU_confined q_a q_b hqa_min hqb_min hStanding.ne hminima γ ε lam r_a r_b hγ hε hra hrb
    A B hAB hA_ball hB_ball hA_well hB_well
  obtain ⟨hcont, hrange⟩ := hpen.1 ⟨k, hk0⟩
  have htail := GKEK.Internal.Wells.gibbs_tail U hU_lip hU_nonneg hUconf 0 ε hε hεle
  let instThmFlatnessLocalizationFiniteGibbs : IsFiniteMeasure (GKEK.gibbs U ε) :=
    ⟨by simpa [GKEK.gibbsTotalMass] using htail.1⟩
  have hint : Integrable (fun x => |GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k
      A.1 B.1 x - f x|) (GKEK.gibbs U ε) := by
    refine Integrable.of_bound (hcont.sub hf_smooth.continuous).abs.aestronglyMeasurable 1 ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    constructor <;> linarith [hrange x, hf_range x]
  have hJ := (hbound ε hε hεlt).2 k hk
  refine ⟨?_, ?_⟩
  · refine flatnessUnweighted_rate hε (flatnessUnweighted_integral_le U ε lam₀ hε VaTilde
      hVaTilde.1.measurableSet hle_a _ _ (continuous_const.sub hcont).measurable ?_
      (fun x => abs_nonneg _) hint) hJ
    intro x hx
    rw [hfVa x hx, abs_sub_comm, abs_of_nonneg (by linarith [(hrange x).2])]
    nlinarith [hrange x]
  · refine flatnessUnweighted_rate hε (flatnessUnweighted_integral_le U ε lam₀ hε VbTilde
      hVbTilde.1.measurableSet hle_b _ _ hcont.measurable ?_
      (fun x => abs_nonneg _) hint) hJ
    intro x hx
    rw [hfVb x hx, sub_zero, abs_of_nonneg (hrange x).1]
    nlinarith [hrange x]

end GKEK.Internal.Wells
