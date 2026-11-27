/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs
public import GeometricKineticEK.Helper.Standing.AssmStandingHamiltonianSublevels
public import GeometricKineticEK.Helper.Wells.LemSublevelAccess

/-! # Strict sublevel sides at the cusp saddle height -/

@[expose] public section

open Set Topology

namespace GKEK.Internal.Cusp

private theorem cuspPhaseQContinuous {d : ℕ} :
    Continuous (GKEK.Phase.q (d := d)) := by
  change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.fst x)
  exact WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)

private theorem cuspPathCrossesSeparator {d : ℕ} (O : Set (GKEK.Pos d))
    (hO : IsOpen O) (qa qb : GKEK.Pos d) (hqa : qa ∈ O)
    (hqb : qb ∉ closure O) (σ : C(unitInterval, GKEK.Phase d))
    (hσ₀ : σ 0 = GKEK.Phase.mk qa 0) (hσ₁ : σ 1 = GKEK.Phase.mk qb 0) :
    ∃ t, (σ t).q ∈ frontier O := by
  let γ : unitInterval → GKEK.Pos d := fun t => (σ t).q
  have hγ : Continuous γ := cuspPhaseQContinuous.comp σ.continuous
  by_contra hnone
  have hγavoid : ∀ t, γ t ∉ frontier O := by
    intro t ht
    exact hnone ⟨t, ht⟩
  have hrange : γ '' (Set.univ : Set unitInterval) ⊆ O ∪ (closure O)ᶜ := by
    intro q hq
    rcases hq with ⟨t, -, hqt⟩
    subst q
    have ht : γ t ∈ (frontier O)ᶜ := hγavoid t
    rw [compl_frontier_eq_union_interior] at ht
    rcases ht with ht | ht
    · exact Or.inl (by simpa only [hO.interior_eq] using ht)
    · exact Or.inr (by simpa only [interior_compl] using ht)
  have hrangeConn : IsPreconnected (γ '' (Set.univ : Set unitInterval)) :=
    isPreconnected_univ.image γ hγ.continuousOn
  have hside := hrangeConn.subset_or_subset hO isClosed_closure.isOpen_compl
    (by
      refine Set.disjoint_left.2 ?_
      intro q hqO hqnot
      exact hqnot (subset_closure hqO)) hrange
  rcases hside with hinside | houtside
  · have h₁ := hinside ⟨1, Set.mem_univ _, rfl⟩
    have hqbO : qb ∈ O := by
      simpa [γ, hσ₁, GKEK.Phase.mk, GKEK.Phase.q] using h₁
    exact hqb (subset_closure hqbO)
  · have h₀ := houtside ⟨0, Set.mem_univ _, rfl⟩
    have hqanot : qa ∈ (closure O)ᶜ := by
      simpa [γ, hσ₀, GKEK.Phase.mk, GKEK.Phase.q] using h₀
    exact hqanot (subset_closure hqa)

private theorem cuspSeparatorHeight {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1} {U : GKEK.Pos d → ℝ}
    {qa qb : GKEK.Pos d} (geo : CuspGeometrySeparation hd U qa qb) :
    ∀ q ∈ frontier geo.separatingDomain, ∀ p : GKEK.Pos d,
      geo.height ≤ GKEK.ham U (GKEK.Phase.mk q p) := by
  intro q hq p
  have hU : geo.height ≤ U q := by
    by_cases hpatch : q ∈ geo.chart.symm '' (WithLp.toLp 2 ''
        ({0} ×ˢ {y | geo.transverse y < geo.saddleRadius}))
    · rcases hpatch with ⟨z, ⟨w, hw, rfl⟩, rfl⟩
      rcases w with ⟨s, y⟩
      have hsw : s = 0 ∧ geo.transverse y < geo.saddleRadius := by
        simpa only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_ofPred_eq] using hw
      rcases hsw with ⟨rfl, hyLow⟩
      have hyDomain : y ∈ geo.transverseDomain := by
        apply geo.compactSublevel_subset
        apply subset_closure
        exact lt_of_lt_of_le hyLow geo.saddleRadius_le
      have hs : (0 : ℝ) ∈ Ioo (-geo.radius) geo.radius := by
        constructor <;> linarith [geo.radius_pos]
      have hsplit := geo.split 0 hs y hyDomain
      have hsplit' :
          |U (geo.chart.symm (WithLp.toLp 2 (0, y))) -
              (geo.height + geo.transverse y)| ≤ geo.modulus (geo.transverse y) := by
        simpa [geo.unstable_zero, geo.modulus_zero] using hsplit
      have hmod : geo.modulus (geo.transverse y) ≤ geo.transverse y / 8 :=
        geo.modulus_eighth (geo.transverse y)
          ⟨geo.transverse_nonneg y, le_of_lt hyLow⟩
      have hlow : geo.height + geo.transverse y -
          U (geo.chart.symm (WithLp.toLp 2 (0, y))) ≤ geo.modulus (geo.transverse y) := by
        have h := (abs_le.mp hsplit').1
        linarith
      linarith [geo.transverse_nonneg y]
    · have haway := geo.away_from_saddle q ⟨hq, hpatch⟩
      linarith [geo.separationGap_pos]
  unfold GKEK.ham
  change geo.height ≤ U q + ‖p‖ ^ 2 / 2
  have hp : 0 ≤ ‖p‖ ^ 2 / 2 := by positivity
  linarith

/-- The sublevel sides step in the proof of Remark (sh:rem:saddle-height): the separator has energy
at least the saddle height, every strict sublevel component through a point below that height lies
on one well side and contains that well's minimum, and every path between the minima crosses the
separator. -/
theorem cuspSublevelSides {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1) (U : GKEK.Pos d → ℝ)
    (qa qb : GKEK.Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (hstand : GKEK.Standing U qa qb) :
    geo.height ≤ GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0) ∧
    (∀ t, t ≤ geo.height → ∀ x, GKEK.ham U x < t →
      (((connectedComponentIn {y : GKEK.Phase d | GKEK.ham U y < t} x) ⊆
          {y | y.q ∈ geo.separatingDomain} ∧
        GKEK.Phase.mk qa 0 ∈
          connectedComponentIn {y : GKEK.Phase d | GKEK.ham U y < t} x) ∨
       ((connectedComponentIn {y : GKEK.Phase d | GKEK.ham U y < t} x) ⊆
          {y | y.q ∉ closure geo.separatingDomain} ∧
        GKEK.Phase.mk qb 0 ∈
          connectedComponentIn {y : GKEK.Phase d | GKEK.ham U y < t} x))) ∧
    (∀ q ∈ frontier geo.separatingDomain, ∀ p : GKEK.Pos d,
      geo.height ≤ GKEK.ham U (GKEK.Phase.mk q p)) ∧
    (∀ σ : C(unitInterval, GKEK.Phase d),
      σ 0 = GKEK.Phase.mk qa 0 → σ 1 = GKEK.Phase.mk qb 0 →
      ∃ t, (σ t).q ∈ frontier geo.separatingDomain ∧
        geo.height ≤ GKEK.ham U (σ t)) := by
  have hdpos : 0 < d := by
    by_contra h
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h
    subst d
    norm_num [GKEK.Pos] at hd
  obtain ⟨hcont, hcompact, hminset, _hstrict⟩ :=
    GKEK.Internal.Standing.hamiltonianSublevels hdpos U qa qb hstand
  have hxa : IsLocalMin (GKEK.ham U) (GKEK.Phase.mk qa 0) := by
    have h : GKEK.Phase.mk qa 0 ∈ {x | IsLocalMin (GKEK.ham U) x} := by
      rw [hminset]
      simp
    exact h
  have hxb : IsLocalMin (GKEK.ham U) (GKEK.Phase.mk qb 0) := by
    have h : GKEK.Phase.mk qb 0 ∈ {x | IsLocalMin (GKEK.ham U) x} := by
      rw [hminset]
      simp
    exact h
  have hxab : GKEK.Phase.mk qa 0 ≠ GKEK.Phase.mk qb 0 := by
    intro h
    have hq := congrArg GKEK.Phase.q h
    exact hstand.ne (by simpa [GKEK.Phase.mk, GKEK.Phase.q] using hq)
  have honly : ∀ x, IsLocalMin (GKEK.ham U) x →
      x = GKEK.Phase.mk qa 0 ∨ x = GKEK.Phase.mk qb 0 := by
    intro x hx
    have hx' : x ∈ ({GKEK.Phase.mk qa 0, GKEK.Phase.mk qb 0} : Set (GKEK.Phase d)) := by
      have hxset : x ∈ {x | IsLocalMin (GKEK.ham U) x} := hx
      rw [hminset] at hxset
      exact hxset
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hx'
  have haccess := GKEK.Internal.Wells.sublevel_access (GKEK.ham U) hcont hcompact
    (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0) hxa hxb hxab honly
  have hbarrier := cuspSeparatorHeight geo
  have hO : IsOpen geo.separatingDomain := geo.separating_c1.1
  have hcomm : geo.height ≤
      GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0) := by
    let cuspSublevelSidesPathsNonempty :
        Nonempty {σ : C(unitInterval, GKEK.Phase d) //
          σ 0 = GKEK.Phase.mk qa 0 ∧ σ 1 = GKEK.Phase.mk qb 0} := by
      let τ : C(unitInterval, GKEK.Phase d) :=
        ⟨fun t => GKEK.Phase.mk
            (AffineMap.lineMap qa qb (t : ℝ))
            (AffineMap.lineMap (0 : GKEK.Pos d) 0 (t : ℝ)), by
          change Continuous (fun t : unitInterval =>
            WithLp.toLp 2
              (AffineMap.lineMap qa qb (t : ℝ),
                AffineMap.lineMap (0 : GKEK.Pos d) 0 (t : ℝ)))
          fun_prop⟩
      have hτ₀ : τ 0 = GKEK.Phase.mk qa 0 := by
        apply WithLp.ofLp_injective
        simp only [τ, ContinuousMap.coe_mk, Set.Icc.coe_zero,
          AffineMap.lineMap_apply_zero, GKEK.Phase.mk, WithLp.ofLp_toLp]
      have hτ₁ : τ 1 = GKEK.Phase.mk qb 0 := by
        apply WithLp.ofLp_injective
        simp only [τ, ContinuousMap.coe_mk, Set.Icc.coe_one,
          AffineMap.lineMap_apply_one, GKEK.Phase.mk, WithLp.ofLp_toLp]
      exact ⟨⟨τ, hτ₀, hτ₁⟩⟩
    change geo.height ≤
      ⨅ σ : {σ : C(unitInterval, GKEK.Phase d) //
          σ 0 = GKEK.Phase.mk qa 0 ∧ σ 1 = GKEK.Phase.mk qb 0},
        ⨆ t : unitInterval, GKEK.ham U (σ.1 t)
    apply (@_root_.le_ciInf ℝ
      {σ : C(unitInterval, GKEK.Phase d) //
          σ 0 = GKEK.Phase.mk qa 0 ∧ σ 1 = GKEK.Phase.mk qb 0}
      inferInstance cuspSublevelSidesPathsNonempty
      (fun σ : {σ : C(unitInterval, GKEK.Phase d) //
          σ 0 = GKEK.Phase.mk qa 0 ∧ σ 1 = GKEK.Phase.mk qb 0} =>
        ⨆ t : unitInterval, GKEK.ham U (σ.1 t)) geo.height)
    intro σ
    obtain ⟨t, ht⟩ := cuspPathCrossesSeparator geo.separatingDomain hO qa qb
      geo.qa_inside geo.qb_outside σ.1 σ.2.1 σ.2.2
    have hpath : geo.height ≤ GKEK.ham U (σ.1 t) := by
      have hmk : GKEK.Phase.mk (σ.1 t).q (σ.1 t).p = σ.1 t := by
        apply (WithLp.ext_iff 2).mpr
        exact Prod.ext rfl rfl
      simpa [hmk] using hbarrier (σ.1 t).q ht (σ.1 t).p
    have hpathContinuous : Continuous (fun s : unitInterval => GKEK.ham U (σ.1 s)) :=
      hcont.comp σ.1.continuous
    have hpathBounded : BddAbove (Set.range fun s : unitInterval => GKEK.ham U (σ.1 s)) :=
      (isCompact_range hpathContinuous).bddAbove
    exact le_ciSup_of_le hpathBounded t hpath
  refine ⟨hcomm, ?_, hbarrier, ?_⟩
  · intro t ht x hxt
    let S : Set (GKEK.Phase d) := {y | GKEK.ham U y < t}
    let C : Set (GKEK.Phase d) := connectedComponentIn S x
    have hxC : x ∈ C := mem_connectedComponentIn hxt
    have hCsubset : C ⊆ S := connectedComponentIn_subset S x
    have hCconn : IsConnected C :=
      (isConnected_connectedComponentIn_iff).2 (hCsubset hxC)
    have hCavoid : ∀ z ∈ C, z.q ∉ frontier geo.separatingDomain := by
      intro z hz hfront
      have hzlt : GKEK.ham U z < t := hCsubset hz
      have hzbar : geo.height ≤ GKEK.ham U z := by
        have hmk : GKEK.Phase.mk z.q z.p = z := by
          apply (WithLp.ext_iff 2).mpr
          exact Prod.ext rfl rfl
        simpa [hmk] using hbarrier z.q hfront z.p
      linarith
    let Q : Set (GKEK.Pos d) := GKEK.Phase.q '' C
    have hQconn : IsPreconnected Q := hCconn.isPreconnected.image _
      cuspPhaseQContinuous.continuousOn
    have hQside : Q ⊆ geo.separatingDomain ∪ (closure geo.separatingDomain)ᶜ := by
      intro q hq
      rcases hq with ⟨z, hz, rfl⟩
      have hzfront : z.q ∈ (frontier geo.separatingDomain)ᶜ := hCavoid z hz
      rw [compl_frontier_eq_union_interior] at hzfront
      rcases hzfront with hzO | hzext
      · exact Or.inl (by simpa only [hO.interior_eq] using hzO)
      · exact Or.inr (by simpa only [interior_compl] using hzext)
    have hQsplit := hQconn.subset_or_subset hO isClosed_closure.isOpen_compl
      (by
        refine Set.disjoint_left.2 ?_
        intro q hqO hqnot
        exact hqnot (subset_closure hqO)) hQside
    obtain ⟨y, hyC, hymin⟩ := haccess.1 t x hxt
    rcases hQsplit with hQinside | hQoutside
    · rcases hymin with hyqa | hyqb
      · subst y
        exact Or.inl ⟨(by
          intro z hz
          exact hQinside ⟨z, hz, rfl⟩), hyC⟩
      · subst y
        have hqbO : qb ∈ geo.separatingDomain := by
          have hqbQ : (GKEK.Phase.mk qb 0).q = qb := by
            simp [GKEK.Phase.mk, GKEK.Phase.q]
          simpa [hqbQ] using hQinside ⟨GKEK.Phase.mk qb 0, hyC, hqbQ⟩
        exact False.elim (geo.qb_outside (subset_closure hqbO))
    · rcases hymin with hyqa | hyqb
      · subst y
        have hqanot : qa ∈ (closure geo.separatingDomain)ᶜ := by
          have hqaQ : (GKEK.Phase.mk qa 0).q = qa := by
            simp [GKEK.Phase.mk, GKEK.Phase.q]
          simpa [hqaQ] using hQoutside ⟨GKEK.Phase.mk qa 0, hyC, hqaQ⟩
        exact False.elim (hqanot (subset_closure geo.qa_inside))
      · subst y
        exact Or.inr ⟨(by
          intro z hz
          exact hQoutside ⟨z, hz, rfl⟩), hyC⟩
  · intro σ hσ₀ hσ₁
    obtain ⟨t, ht⟩ := cuspPathCrossesSeparator geo.separatingDomain hO qa qb
      geo.qa_inside geo.qb_outside σ hσ₀ hσ₁
    have hmk : GKEK.Phase.mk (σ t).q (σ t).p = σ t := by
      apply (WithLp.ext_iff 2).mpr
      exact Prod.ext rfl rfl
    exact ⟨t, ht, by simpa [hmk] using hbarrier (σ t).q ht (σ t).p⟩

end GKEK.Internal.Cusp

end
