/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.ThmFlatnessAdjointLimit
public import GeometricKineticEK.Helper.Wells.EqPotentialSelectionCapacityIdentification
public import GeometricKineticEK.Helper.Capacity.CaEqKineticReversal
public import GeometricKineticEK.Helper.Capacity.CaReflectionDomainClosure
public import GeometricKineticEK.Helper.Capacity.CaLemKineticSelectedFamily

/-! # Forward exponential flatness by momentum reflection -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Wells

/-! ### The momentum reflection as a linear isometry -/

private noncomputable def flfRefl (d : ℕ) : GKEK.Phase d ≃ₗᵢ[ℝ] GKEK.Phase d :=
  LinearIsometryEquiv.withLpProdCongr 2
    (LinearIsometryEquiv.refl ℝ (GKEK.Pos d)) (LinearIsometryEquiv.neg ℝ)

private theorem flfRefl_apply {d : ℕ} (x : GKEK.Phase d) :
    flfRefl d x = GKEK.momentumReflection x := by
  unfold flfRefl
  rw [LinearIsometryEquiv.withLpProdCongr_apply]
  rfl

private theorem flfR_invol {d : ℕ} (x : GKEK.Phase d) :
    GKEK.momentumReflection (GKEK.momentumReflection x) = x := by
  simp only [GKEK.momentumReflection, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, neg_neg]

private theorem flfR_ham {d : ℕ} (U : GKEK.Pos d → ℝ) (x : GKEK.Phase d) :
    GKEK.ham U (GKEK.momentumReflection x) = GKEK.ham U x := by
  simp [GKEK.ham, GKEK.momentumReflection, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]

private theorem flfR_center {d : ℕ} (q : GKEK.Pos d) :
    GKEK.momentumReflection (GKEK.Phase.mk q 0) = GKEK.Phase.mk q 0 := by
  simp [GKEK.momentumReflection, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]

private theorem flfR_continuous {d : ℕ} :
    Continuous (GKEK.momentumReflection : GKEK.Phase d → GKEK.Phase d) :=
  (flfRefl d).continuous.congr flfRefl_apply

private noncomputable def flfHomeo (d : ℕ) : GKEK.Phase d ≃ₜ GKEK.Phase d :=
  (flfRefl d).toHomeomorph

private theorem flfHomeo_apply {d : ℕ} (x : GKEK.Phase d) :
    flfHomeo d x = GKEK.momentumReflection x :=
  flfRefl_apply x

private theorem flfR_preimage_eq_image {d : ℕ} (S : Set (GKEK.Phase d)) :
    GKEK.momentumReflection ⁻¹' S = GKEK.momentumReflection '' S :=
  congrFun (Set.image_eq_preimage_of_inverse flfR_invol flfR_invol) S |>.symm

private theorem flfR_closure {d : ℕ} (S : Set (GKEK.Phase d)) :
    closure (GKEK.momentumReflection ⁻¹' S) = GKEK.momentumReflection ⁻¹' closure S := by
  have h := (flfHomeo d).preimage_closure S
  have hf : ((flfHomeo d : GKEK.Phase d ≃ₜ GKEK.Phase d) : GKEK.Phase d → GKEK.Phase d) =
      GKEK.momentumReflection := funext flfHomeo_apply
  rw [hf] at h
  exact h.symm

private theorem flfR_isOpen {d : ℕ} {S : Set (GKEK.Phase d)} (h : IsOpen S) :
    IsOpen (GKEK.momentumReflection ⁻¹' S) :=
  h.preimage flfR_continuous

private theorem flfR_isBounded {d : ℕ} {S : Set (GKEK.Phase d)} (h : Bornology.IsBounded S) :
    Bornology.IsBounded (GKEK.momentumReflection ⁻¹' S) := by
  rw [flfR_preimage_eq_image]
  have : GKEK.momentumReflection '' S = (flfRefl d) '' S := by
    ext x
    simp only [mem_image, flfRefl_apply]
  rw [this]
  exact (flfRefl d).isometry.lipschitzWith.isBounded_image h

private theorem flfR_dist {d : ℕ} (x y : GKEK.Phase d) :
    dist (GKEK.momentumReflection x) (GKEK.momentumReflection y) = dist x y := by
  rw [← flfRefl_apply, ← flfRefl_apply]
  exact (flfRefl d).dist_map x y

private theorem flfR_ball {d : ℕ} (q : GKEK.Pos d) (r : ℝ) {S : Set (GKEK.Phase d)}
    (h : Metric.ball (GKEK.Phase.mk q 0) r ⊆ S) :
    Metric.ball (GKEK.Phase.mk q 0) r ⊆ GKEK.momentumReflection ⁻¹' S := by
  intro x hx
  refine h ?_
  rw [Metric.mem_ball] at hx ⊢
  rw [← flfR_center q, flfR_dist]
  simpa [flfR_center] using hx

/-! ### The sublevel set and the well are reflection invariant -/

private theorem flfR_sublevel {d : ℕ} (U : GKEK.Pos d → ℝ) (lam : ℝ) :
    GKEK.momentumReflection '' {x : GKEK.Phase d | GKEK.ham U x ≤ lam} =
      {x : GKEK.Phase d | GKEK.ham U x ≤ lam} := by
  rw [← flfR_preimage_eq_image]
  ext x
  simp [flfR_ham]

private theorem flfR_component {d : ℕ} (U : GKEK.Pos d → ℝ) (lam : ℝ) (c : GKEK.Phase d)
    (hc : GKEK.momentumReflection c = c) :
    GKEK.momentumReflection '' connectedComponentIn {x : GKEK.Phase d | GKEK.ham U x ≤ lam} c =
      connectedComponentIn {x : GKEK.Phase d | GKEK.ham U x ≤ lam} c := by
  by_cases hcS : c ∈ {x : GKEK.Phase d | GKEK.ham U x ≤ lam}
  · have h := (flfHomeo d).image_connectedComponentIn hcS
    have hf : ((flfHomeo d : GKEK.Phase d ≃ₜ GKEK.Phase d) : GKEK.Phase d → GKEK.Phase d) =
        GKEK.momentumReflection := funext flfHomeo_apply
    rw [hf, flfR_sublevel, hc] at h
    exact h
  · rw [connectedComponentIn_eq_empty hcS]
    simp

private theorem flfR_mem_component {d : ℕ} (U : GKEK.Pos d → ℝ) (lam : ℝ) (c : GKEK.Phase d)
    (hc : GKEK.momentumReflection c = c) {x : GKEK.Phase d} :
    GKEK.momentumReflection x ∈
        connectedComponentIn {x : GKEK.Phase d | GKEK.ham U x ≤ lam} c ↔
      x ∈ connectedComponentIn {x : GKEK.Phase d | GKEK.ham U x ≤ lam} c := by
  have h := flfR_component U lam c hc
  constructor
  · intro hx
    rw [← h]
    exact ⟨_, hx, flfR_invol x⟩
  · intro hx
    rw [← h]
    exact ⟨x, hx, rfl⟩

/-! ### Selected forward potential as reflected selected adjoint potential -/

/-- Helper of the forward reflection step in the proof of Theorem (thm:flatness): reflection
identity for the selected potentials (the identities equation (ca:eq:kinetic-reversal) for the pair
`ℛA, ℛB`). The selected forward potential for `(A, B)` is the selected adjoint potential for the
reflected pair composed with the momentum reflection. The reflected pair is passed as `A', B'` with
`A' = ℛ⁻¹ A`, `B' = ℛ⁻¹ B`; its terminal properties are hypotheses. -/
theorem selectedForward_eq_reflected_adjoint {d : ℕ} (hd : 0 < d) (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (q_a q_b : GKEK.Pos d) (hqa_min : IsLocalMin U q_a) (hqb_min : IsLocalMin U q_b)
    (hqab : q_a ≠ q_b) (hminima : ∀ q, IsLocalMin U q → q = q_a ∨ q = q_b)
    (γ ε lam r_a r_b : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hra : 0 < r_a) (hrb : 0 < r_b)
    (A B A' B' : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (hAB' : Disjoint A'.1 B'.1)
    (hA' : A'.1 = GKEK.momentumReflection ⁻¹' A.1) (hB' : B'.1 = GKEK.momentumReflection ⁻¹' B.1)
    (hA_ball : Metric.ball (GKEK.Phase.mk q_a 0) r_a ⊆ A.1)
    (hB_ball : Metric.ball (GKEK.Phase.mk q_b 0) r_b ⊆ B.1)
    (hA_well : A.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_a 0))
    (hB_well : B.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_b 0))
    (hA_ball' : Metric.ball (GKEK.Phase.mk q_a 0) r_a ⊆ A'.1)
    (hB_ball' : Metric.ball (GKEK.Phase.mk q_b 0) r_b ⊆ B'.1)
    (hA_well' : A'.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_a 0))
    (hB_well' : B'.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_b 0)) (x : GKEK.Phase d) :
    selectedForwardPotential U γ ε A.1 B.1 x =
      selectedAdjointPotential U γ ε A'.1 B'.1 (GKEK.momentumReflection x) := by
  have hd' : 1 ≤ d := Nat.succ_le_iff.mpr hd
  have hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    obtain ⟨c, C, hc, hC, hconf⟩ := hU_confined
    exact ⟨c, hc, C, hC, hconf⟩
  obtain ⟨_, _, _, hk, hkStar, _, _, u, uStar, h, hStar, hcauchy, hcont, hstat, _, htime, _, hpt,
    _⟩ := GKEK.Internal.Capacity.kineticSelectedFamily hd' U hU_lip hU_nonneg hUconf γ ε hγ hε
      A B hAB
  obtain ⟨_, _, _, hk', hkStar', _, _, u', uStar', h', hStar', hcauchy', hcont', hstat', _,
    htime', _, hpt', _⟩ := GKEK.Internal.Capacity.kineticSelectedFamily hd' U hU_lip hU_nonneg
      hUconf γ ε hγ hε A' B' hAB'
  have hkinf : Tendsto (fun j : {r : ℝ // 0 < r} => (id j).1) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun b => ⟨⟨max b 1, lt_of_lt_of_le one_pos (le_max_right _ _)⟩,
      fun a ha => le_trans (le_max_left _ _) ha⟩
  have hfin := (GKEK.Internal.Capacity.kineticReversal hd' U hU_lip hU_nonneg hUconf γ ε hγ hε
    id hkinf A' B' hAB' A B
    (by rw [hA']; ext y; simp [flfR_invol]) (by rw [hB']; ext y; simp [flfR_invol])
    uStar' u (fun j y => (hkStar' j).1 y) (fun j y => (hk j).1 y) hStar' h
    (fun j T hT => (hcauchy' j T hT).2) (fun j T hT => (hcauchy j T hT).1)
    (fun j => (hcont' j).2) (fun j => (hcont j).1) (fun j y => (htime' j y).2)
    (fun j y => (htime j y).1) (fun y => (hpt' y).2) (fun y => (hpt y).1)).2.2
  have hF := potentialSelectionCapacityIdentification hd U hU_lip hU_nonneg hU_confined q_a q_b
    hqa_min hqb_min hqab hminima γ ε lam r_a r_b hγ hε hra hrb A B hAB hA_ball hB_ball hA_well
    hB_well .forward hk h (fun k => (hstat k).1) (fun y => (hpt y).1)
  have hA := potentialSelectionCapacityIdentification hd U hU_lip hU_nonneg hU_confined q_a q_b
    hqa_min hqb_min hqab hminima γ ε lam r_a r_b hγ hε hra hrb A' B' hAB' hA_ball' hB_ball'
    hA_well' hB_well' .adjoint hkStar' hStar' (fun k => (hstat' k).2) (fun y => (hpt' y).2)
  rw [hF x, hA.1 (GKEK.momentumReflection x), hfin (GKEK.momentumReflection x), flfR_invol]

/-! ### Transport of the source data through the reflection -/

private theorem flfR_ham_image {d : ℕ} (U : GKEK.Pos d → ℝ) (S : Set (GKEK.Phase d)) :
    GKEK.ham U '' (GKEK.momentumReflection ⁻¹' S) = GKEK.ham U '' S := by
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨GKEK.momentumReflection x, hx, flfR_ham U x⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨GKEK.momentumReflection x, ?_, ?_⟩
    · simpa [flfR_invol] using hx
    · rw [flfR_ham]

private theorem flfR_image_eq {d : ℕ} (g F : GKEK.Phase d → ℝ)
    (hF : ∀ x, F x = g (GKEK.momentumReflection x)) (S : Set (GKEK.Phase d)) :
    F '' S = g '' (GKEK.momentumReflection ⁻¹' S) := by
  rw [flfR_preimage_eq_image, Set.image_image]
  exact congrArg (· '' S) (funext hF)

private theorem flfR_comp_eq {d : ℕ} (f : GKEK.Phase d → ℝ) :
    (fun x => f (GKEK.momentumReflection x)) = f ∘ ⇑(flfRefl d) :=
  funext fun x => by simp [flfRefl_apply]

private theorem flfR_tsupport {d : ℕ} (f : GKEK.Phase d → ℝ) (n : ℕ) :
    tsupport (fun x => iteratedFDeriv ℝ n (fun y => f (GKEK.momentumReflection y)) x) ⊆
      GKEK.momentumReflection ⁻¹' tsupport (fun x => iteratedFDeriv ℝ n f x) := by
  have hsupp : Function.support
      (fun x => iteratedFDeriv ℝ n (fun y => f (GKEK.momentumReflection y)) x) ⊆
      GKEK.momentumReflection ⁻¹' Function.support (fun x => iteratedFDeriv ℝ n f x) := by
    intro x hx
    simp only [Function.mem_support, mem_preimage] at hx ⊢
    rw [flfR_comp_eq] at hx
    intro h0
    apply hx
    have h1 : ‖iteratedFDeriv ℝ n (f ∘ ⇑(flfRefl d)) x‖ = 0 := by
      rw [(flfRefl d).norm_iteratedFDeriv_comp_right, flfRefl_apply, h0, norm_zero]
    exact norm_eq_zero.1 h1
  calc
    _ = closure (Function.support
        (fun x => iteratedFDeriv ℝ n (fun y => f (GKEK.momentumReflection y)) x)) := rfl
    _ ⊆ closure (GKEK.momentumReflection ⁻¹'
        Function.support (fun x => iteratedFDeriv ℝ n f x)) := closure_mono hsupp
    _ = GKEK.momentumReflection ⁻¹'
        closure (Function.support (fun x => iteratedFDeriv ℝ n f x)) := flfR_closure _
    _ = _ := rfl

/-! ### The main export -/

set_option linter.style.longLine false in
/-- The forward reflection step in the proof of Theorem (thm:flatness). For every
`0 < c < (λ - λ₀)/2` there are `C_c` and `ε_c ∈ (0,1]` such that, for all `0 < ε < ε_c`,
`sup_{V_a}|1 - h_ε| + sup_{V_b}|h_ε| ≤ C_c e^{-c/ε}` for the selected forward potential `h_ε`, with
both real suprema guarded by the neutral element `0`.

Proof: the selected forward potential for `(A, B)` is the selected adjoint potential for the
reflected pair `(ℛ⁻¹A, ℛ⁻¹B)` composed with `ℛ` (`selectedForward_eq_reflected_adjoint`, via
equation (ca:eq:kinetic-reversal)). Every hypothesis is transported through `ℛ`, which preserves
`H`, the centres, the wells and balls, and `flatness_adjoint_limit` applies to the reflected data
`f ∘ ℛ`, `ℛ⁻¹ K_f`, `ℛ⁻¹ V_i`, `ℛ⁻¹ Ṽ_i`; the guarded suprema are over the reflected sets. -/
theorem flatness_forward_reflection {d : ℕ} (U : GKEK.Pos d → ℝ)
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
        (fun x => |1 - GKEK.Internal.Wells.selectedForwardPotential U γ ε A.1 B.1 x|) Va)) +
      sSup (insert (0 : ℝ) (Set.image
        (fun x => |GKEK.Internal.Wells.selectedForwardPotential U γ ε A.1 B.1 x|) Vb)) ≤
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
  -- the reflected terminals
  let A' : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D} :=
    ⟨GKEK.momentumReflection ⁻¹' A.1,
      GKEK.Internal.Capacity.momentumReflectionDomainClosure A.1 A.2⟩
  let B' : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D} :=
    ⟨GKEK.momentumReflection ⁻¹' B.1,
      GKEK.Internal.Capacity.momentumReflectionDomainClosure B.1 B.2⟩
  have hAB' : Disjoint A'.1 B'.1 := hAB.preimage _
  have hA_ball' := flfR_ball q_a r_a hA_ball
  have hB_ball' := flfR_ball q_b r_b hB_ball
  have hA_well' : A'.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_a 0) := fun y hy =>
    (flfR_mem_component U lam _ (flfR_center q_a)).1 (hA_well hy)
  have hB_well' : B'.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_b 0) := fun y hy =>
    (flfR_mem_component U lam _ (flfR_center q_b)).1 (hB_well hy)
  -- the reflected lifting and its derivative support
  have hf_smooth' : ContDiff ℝ ∞ (fun x => f (GKEK.momentumReflection x)) := by
    rw [flfR_comp_eq]
    exact hf_smooth.comp (flfRefl d).contDiff
  have hf_compact' : HasCompactSupport (fun x => f (GKEK.momentumReflection x)) := by
    rw [flfR_comp_eq]
    exact hf_compact.comp_homeomorph (flfRefl d).toHomeomorph
  have hKf_compact' : IsCompact (GKEK.momentumReflection ⁻¹' Kf) := by
    rw [flfR_preimage_eq_image]
    exact hKf_compact.image flfR_continuous
  obtain ⟨Cc, hCc, εc, hεc, hεc1, hbound⟩ := flatness_adjoint_limit U hU_lip hU_nonneg
    hU_confined q_a q_b hStanding γ lam lam₀ hγ hlam A' B' hAB' r_a r_b hra hrb hA_ball' hB_ball'
    hA_well' hB_well' (fun x => f (GKEK.momentumReflection x)) hf_smooth' hf_compact'
    (fun x => hf_range _)
    (fun x hx => hfKa _ ((flfR_mem_component U lam _ (flfR_center q_a)).2 hx))
    (fun x hx => hfKb _ ((flfR_mem_component U lam _ (flfR_center q_b)).2 hx))
    (GKEK.momentumReflection ⁻¹' Kf) hKf_compact'
    (fun x hx => by simpa [flfR_ham] using hKf_high hx)
    (fun n hn => (flfR_tsupport f n).trans (preimage_mono (hKf_deriv n hn)))
    (GKEK.momentumReflection ⁻¹' Va) (GKEK.momentumReflection ⁻¹' Vb)
    (GKEK.momentumReflection ⁻¹' VaTilde) (GKEK.momentumReflection ⁻¹' VbTilde)
    ⟨flfR_isOpen hVa.1, flfR_isBounded hVa.2.1,
      by rw [flfR_closure]; exact preimage_mono hVa.2.2⟩
    ⟨flfR_isOpen hVb.1, flfR_isBounded hVb.2.1,
      by rw [flfR_closure]; exact preimage_mono hVb.2.2⟩
    ⟨flfR_isOpen hVaTilde.1, flfR_isBounded hVaTilde.2⟩
    ⟨flfR_isOpen hVbTilde.1, flfR_isBounded hVbTilde.2⟩
    (preimage_mono hA_outer) (preimage_mono hB_outer)
    (fun x hx => hfVa _ hx) (fun x hx => hfVb _ hx)
    ⟨by rw [flfR_ham_image, flfR_ham_image]; exact hlam₀.1, hlam₀.2⟩ c hc hcsmall
  refine ⟨Cc, hCc, εc, hεc, hεc1, fun ε hε hεlt => ?_⟩
  have hsel : ∀ x, selectedForwardPotential U γ ε A.1 B.1 x =
      selectedAdjointPotential U γ ε A'.1 B'.1 (GKEK.momentumReflection x) := fun x =>
    selectedForward_eq_reflected_adjoint hd U hU_lip hU_nonneg hU_confined q_a q_b hqa hqb
      hStanding.ne hminima γ ε lam r_a r_b hγ hε hra hrb A B A' B' hAB hAB' rfl rfl hA_ball
      hB_ball hA_well hB_well hA_ball' hB_ball' hA_well' hB_well' x
  have e1 := flfR_image_eq (fun y => |1 - selectedAdjointPotential U γ ε A'.1 B'.1 y|)
    (fun x => |1 - selectedForwardPotential U γ ε A.1 B.1 x|)
    (fun x => by simp only [hsel x]) Va
  have e2 := flfR_image_eq (fun y => |selectedAdjointPotential U γ ε A'.1 B'.1 y|)
    (fun x => |selectedForwardPotential U γ ε A.1 B.1 x|)
    (fun x => by simp only [hsel x]) Vb
  rw [e1, e2]
  exact hbound ε hε hεlt

end GKEK.Internal.Wells
