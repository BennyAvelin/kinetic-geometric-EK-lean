/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqFlatnessParameterized
public import GeometricKineticEK.Helper.Wells.ItemCauchyPenalty

/-! # Adjoint pointwise penalty limit and exponential exponent choice -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Wells

/-- Absorbing the polynomial factor `ε^{-e}` into a strict exponential margin: for `δ > 0` the
quantity `ε^{-e} exp(-δ/ε)` is at most one for all small `ε > 0`. -/
private theorem flatnessAdjoint_absorb (e δ : ℝ) (hδ : 0 < δ) :
    ∃ ε₃ : ℝ, 0 < ε₃ ∧ ε₃ ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₃ → ε ^ (-e) * Real.exp (-δ / ε) ≤ 1 := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero e δ hδ
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (h.eventually (gt_mem_nhds one_pos))
  have hM : 0 < max T 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨1 / max T 1, by positivity, ?_, ?_⟩
  · rw [div_le_one hM]
    exact le_max_right _ _
  · intro ε hε hεlt
    have hlt : max T 1 < ε⁻¹ := by
      rw [← one_div]
      exact (lt_one_div hM hε).2 hεlt
    have hx := hT ε⁻¹ ((le_max_left T 1).trans hlt.le)
    have h1 : ε ^ (-e) = (ε⁻¹) ^ e := by
      rw [Real.rpow_neg hε.le, Real.inv_rpow hε.le]
    have h2 : -δ / ε = -δ * ε⁻¹ := div_eq_mul_inv _ _
    rw [h1, h2]
    exact hx.le

/-- Every element of a guarded set whose generating family has a pointwise limit is the limit of
elements of the guarded sets of the approximating family. -/
private theorem flatnessAdjoint_approx {ι κ : Type*} {l : Filter ι} (S : Set κ)
    (g : ι → κ → ℝ) (G : κ → ℝ) (hlim : ∀ x ∈ S, Tendsto (fun k => g k x) l (𝓝 (G x)))
    (a : ℝ) (ha : a ∈ insert (0 : ℝ) (G '' S)) :
    ∃ ak : ι → ℝ, Tendsto ak l (𝓝 a) ∧ ∀ k, ak k ∈ insert (0 : ℝ) (g k '' S) := by
  rcases ha with rfl | ⟨x, hx, rfl⟩
  · exact ⟨fun _ => 0, tendsto_const_nhds, fun _ => Set.mem_insert _ _⟩
  · exact ⟨fun k => g k x, hlim x hx, fun k => Set.mem_insert_of_mem _ ⟨x, hx, rfl⟩⟩

/-- A guarded real supremum of a family bounded by one is bounded above. -/
private theorem flatnessAdjoint_bddAbove {ι κ : Type*} (S : Set κ) (g : ι → κ → ℝ)
    (hg : ∀ k, ∀ x ∈ S, g k x ≤ 1) (k : ι) : BddAbove (insert (0 : ℝ) (g k '' S)) := by
  refine ⟨1, ?_⟩
  rintro _ (rfl | ⟨x, hx, rfl⟩)
  · exact zero_le_one
  · exact hg k x hx

/-- A uniform bound on a sum of two guarded suprema passes to a pointwise limit of the generating
families (: let `k → ∞` and take the two suprema). -/
private theorem flatnessAdjoint_guarded_le {ι α β : Type*} {l : Filter ι} [l.NeBot]
    (Sa : Set α) (Sb : Set β) (ga : ι → α → ℝ) (Ga : α → ℝ) (gb : ι → β → ℝ) (Gb : β → ℝ)
    (hga : ∀ k, ∀ x ∈ Sa, ga k x ≤ 1) (hgb : ∀ k, ∀ y ∈ Sb, gb k y ≤ 1)
    (hlima : ∀ x ∈ Sa, Tendsto (fun k => ga k x) l (𝓝 (Ga x)))
    (hlimb : ∀ y ∈ Sb, Tendsto (fun k => gb k y) l (𝓝 (Gb y))) (R : ℝ)
    (hR : ∀ᶠ k in l, sSup (insert (0 : ℝ) (ga k '' Sa)) + sSup (insert (0 : ℝ) (gb k '' Sb)) ≤ R) :
    sSup (insert (0 : ℝ) (Ga '' Sa)) + sSup (insert (0 : ℝ) (Gb '' Sb)) ≤ R := by
  have hpair : ∀ a ∈ insert (0 : ℝ) (Ga '' Sa), ∀ b ∈ insert (0 : ℝ) (Gb '' Sb), a + b ≤ R := by
    intro a ha b hb
    obtain ⟨ak, hak, hmema⟩ := flatnessAdjoint_approx Sa ga Ga hlima a ha
    obtain ⟨bk, hbk, hmemb⟩ := flatnessAdjoint_approx Sb gb Gb hlimb b hb
    refine le_of_tendsto (hak.add hbk) ?_
    filter_upwards [hR] with k hk
    exact le_trans (add_le_add (le_csSup (flatnessAdjoint_bddAbove Sa ga hga k) (hmema k))
      (le_csSup (flatnessAdjoint_bddAbove Sb gb hgb k) (hmemb k))) hk
  have hs1 : ∀ b ∈ insert (0 : ℝ) (Gb '' Sb),
      sSup (insert (0 : ℝ) (Ga '' Sa)) ≤ R - b := fun b hb =>
    csSup_le (insert_nonempty _ _) fun a ha => by linarith [hpair a ha b hb]
  have hs2 : sSup (insert (0 : ℝ) (Gb '' Sb)) ≤ R - sSup (insert (0 : ℝ) (Ga '' Sa)) :=
    csSup_le (insert_nonempty _ _) fun b hb => by linarith [hs1 b hb]
  linarith

/-- The two source constants after the exponent choice: with `η = (λ - λ₀ - 2c)/2` the exponent
`(λ - λ₀ - η)/2` equals `c + δ` for `δ = ((λ - λ₀)/2 - c)/2 > 0`. -/
private theorem flatnessAdjoint_exponent {lam lam₀ c ε : ℝ} (hε : 0 < ε) :
    Real.exp (-(lam - lam₀ - (lam - lam₀ - 2 * c) / 2) / (2 * ε)) =
      Real.exp (-(((lam - lam₀) / 2 - c) / 2) / ε) * Real.exp (-c / ε) := by
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

set_option linter.style.longLine false in
/-- The adjoint limit step in the proof of Theorem (thm:flatness). For every `0 < c < (λ - λ₀)/2`
there are `C_c` and `ε_c ∈ (0,1]` such that, for all `0 < ε < ε_c`,
`sup_{V_a}|1 - h*_ε| + sup_{V_b}|h*_ε| ≤ C_c e^{-c/ε}` for the selected adjoint potential `h*_ε`,
with both real suprema guarded by the neutral element `0`. The proof takes `η = (λ - λ₀ - 2c)/2`,
applies the penalty-uniform bound of equation (eq:flatness-parameterized), passes to the pointwise
limit `k → ∞` of item (item:cauchy-penalty), and absorbs the polynomial factor into the strict
exponential margin. -/
theorem flatness_adjoint_limit {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 ≤ C₀ ∧ ∀ q, c₀ * ‖q‖ ^ 2 - C₀ ≤ U q)
    (q_a q_b : GKEK.Pos d) (hStanding : GKEK.Standing U q_a q_b) (γ lam lam₀ : ℝ) (hγ : 0 < γ)
    (hlam : max (U q_a) (U q_b) < lam ∧ lam < GKEK.Raw.commHeight U (GKEK.Phase.mk q_a 0) (GKEK.Phase.mk q_b 0))
    (A B : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (r_a r_b : ℝ) (hra : 0 < r_a) (hrb : 0 < r_b)
    (hA_ball : Metric.ball (GKEK.Phase.mk q_a 0) r_a ⊆ A.1)
    (hB_ball : Metric.ball (GKEK.Phase.mk q_b 0) r_b ⊆ B.1)
    (hA_well : A.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_a 0))
    (hB_well : B.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_b 0)) (f : GKEK.Phase d → ℝ)
    (hf_smooth : ContDiff ℝ ∞ f) (hf_compact : HasCompactSupport f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hfKa : ∀ x ∈ connectedComponentIn {x : GKEK.Phase d | GKEK.ham U x ≤ lam} (GKEK.Phase.mk q_a 0), f x = 1)
    (hfKb : ∀ x ∈ connectedComponentIn {x : GKEK.Phase d | GKEK.ham U x ≤ lam} (GKEK.Phase.mk q_b 0), f x = 0)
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
    (c : ℝ) (hc : 0 < c) (hcsmall : c < (lam - lam₀) / 2)
    : ∃ Cc : ℝ, 0 ≤ Cc ∧ ∃ εc : ℝ, 0 < εc ∧ εc ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε < εc →
      sSup (insert (0 : ℝ) (Set.image
        (fun x => |1 - GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1 x|) Va)) +
      sSup (insert (0 : ℝ) (Set.image
        (fun x => |GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1 x|) Vb)) ≤
        Cc * Real.exp (-c / ε) := by
  have hd : 0 < d := by
    by_contra hnot
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos hnot
    subst d
    exact hStanding.ne (Subsingleton.elim q_a q_b)
  have hqa : IsLocalMin U q_a := by
    have : q_a ∈ {q | IsLocalMin U q} := by rw [hStanding.minima]; simp
    exact this
  have hqb : IsLocalMin U q_b := by
    have : q_b ∈ {q | IsLocalMin U q} := by rw [hStanding.minima]; simp
    exact this
  have hminima : ∀ q, IsLocalMin U q → q = q_a ∨ q = q_b := by
    intro q hq
    have : q ∈ {q | IsLocalMin U q} := hq
    rw [hStanding.minima] at this
    simpa using this
  have hη : 0 < (lam - lam₀ - 2 * c) / 2 := by linarith
  have hηlt : (lam - lam₀ - 2 * c) / 2 < lam - lam₀ := by linarith
  have hδ : 0 < ((lam - lam₀) / 2 - c) / 2 := by linarith
  obtain ⟨Cη, hCη, εη, hεη, hεηle, hpar⟩ := flatness_parameterized U hU_lip hU_nonneg hU_confined
    q_a q_b hStanding γ lam lam₀ hγ hlam A B hAB r_a r_b hra hrb hA_ball hB_ball hA_well hB_well f
    hf_smooth hf_compact hf_range hfKa hfKb Kf hKf_compact hKf_high hKf_deriv Va Vb VaTilde VbTilde
    hVa hVb hVaTilde hVbTilde hA_outer hB_outer hfVa hfVb hlam₀ _ hη hηlt
  obtain ⟨ε₃, hε₃, hε₃le, habs⟩ := flatnessAdjoint_absorb (1 + 3 * (d : ℝ) / 2) _ hδ
  refine ⟨Cη, hCη, min εη ε₃, lt_min hεη hε₃, (min_le_left _ _).trans hεηle, ?_⟩
  intro ε hε hεlt
  have hε₁ : ε < εη := lt_of_lt_of_le hεlt (min_le_left _ _)
  have hε₂ : ε < ε₃ := lt_of_lt_of_le hεlt (min_le_right _ _)
  obtain ⟨hbd, hsel, -, hpt, -⟩ := cauchy_penalty_selected_equilibria hd U hU_lip hU_nonneg
    hU_confined q_a q_b hqa hqb hStanding.ne hminima γ ε lam r_a r_b hγ hε hra hrb A B hAB hA_ball
    hB_ball hA_well hB_well
  have e1 : (fun x => |1 - selectedAdjointPotential U γ ε A.1 B.1 x|) =
      fun x => 1 - selectedAdjointPotential U γ ε A.1 B.1 x :=
    funext fun x => abs_of_nonneg (by linarith [(hsel x).2])
  have e2 : (fun x => |selectedAdjointPotential U γ ε A.1 B.1 x|) =
      selectedAdjointPotential U γ ε A.1 B.1 :=
    funext fun x => abs_of_nonneg (hsel x).1
  rw [e1, e2]
  have habsε := habs ε hε hε₂
  have hbound : Cη * ε ^ (-(1 + 3 * (d : ℝ) / 2)) *
      Real.exp (-(lam - lam₀ - (lam - lam₀ - 2 * c) / 2) / (2 * ε)) ≤ Cη * Real.exp (-c / ε) := by
    rw [flatnessAdjoint_exponent hε]
    have hexp : 0 < Real.exp (-c / ε) := Real.exp_pos _
    calc
      Cη * ε ^ (-(1 + 3 * (d : ℝ) / 2)) *
          (Real.exp (-(((lam - lam₀) / 2 - c) / 2) / ε) * Real.exp (-c / ε))
          = Cη * (ε ^ (-(1 + 3 * (d : ℝ) / 2)) *
            Real.exp (-(((lam - lam₀) / 2 - c) / 2) / ε)) * Real.exp (-c / ε) := by ring
      _ ≤ Cη * 1 * Real.exp (-c / ε) := by gcongr
      _ = Cη * Real.exp (-c / ε) := by ring
  refine flatnessAdjoint_guarded_le (l := Filter.atTop (α := {k : ℝ // 0 < k})) Va Vb
    (fun k x => 1 - penalizedAdjointPotential U γ ε k.1 A.1 B.1 x)
    (fun x => 1 - selectedAdjointPotential U γ ε A.1 B.1 x)
    (fun k x => penalizedAdjointPotential U γ ε k.1 A.1 B.1 x)
    (selectedAdjointPotential U γ ε A.1 B.1)
    (fun k x _ => by linarith [(hbd k).2 x |>.1])
    (fun k x _ => ((hbd k).2 x).2)
    (fun x _ => tendsto_const_nhds.sub (hpt x)) (fun x _ => hpt x) _ ?_
  filter_upwards [Filter.eventually_ge_atTop (⟨1, one_pos⟩ : {k : ℝ // 0 < k})] with k hk
  exact (hpar ε hε hε₁ k.1 hk).trans hbound

end GKEK.Internal.Wells
