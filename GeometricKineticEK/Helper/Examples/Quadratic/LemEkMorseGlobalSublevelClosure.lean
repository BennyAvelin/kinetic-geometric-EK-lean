/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Topology.Connected.LocallyPathConnected
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.ham
public import GeometricKineticEK.Frozen.Defs.Phase_mk
public import GeometricKineticEK.Frozen.Defs.commHeight
import GeometricKineticEK.Helper.Standing.AssmStandingHamiltonianSublevels
import GeometricKineticEK.Helper.Wells.LemSublevelAccess
import GeometricKineticEK.Helper.Wells.LemSeparatorStrictHeightGap
import GeometricKineticEK.Helper.Assembly.EncCommunicationHeight
import GeometricKineticEK.Helper.Std.StdOpenConnectedPolygonal
import Mathlib.Analysis.Convex.PathConnected

/-!
# Morse sublevel components and their closures
-/

@[expose] public section

open Filter Set Topology

namespace GKEK.Internal.Examples.Quadratic

private theorem strictBall_of_nhds {α : Type*} [PseudoMetricSpace α] {f : α → ℝ}
    {x : α} (h : ∃ s ∈ 𝓝 x, ∀ y ∈ s, y ≠ x → f x < f y) :
    ∃ r : ℝ, 0 < r ∧ ∀ y, dist y x < r → y ≠ x → f x < f y := by
  obtain ⟨s, hs, hstrict⟩ := h
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨r, hr, ?_⟩
  intro y hyd hyx
  exact hstrict y (hball hyd) hyx

private theorem joinedIn_of_polygonalPrefix {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (S : Set E) (v : ℕ → E) :
    ∀ n, v 0 ∈ S →
      (∀ i, i < n → segment ℝ (v i) (v (i + 1)) ⊆ S) →
        JoinedIn S (v 0) (v n) := by
  intro n
  induction n with
  | zero =>
      intro h0 _
      exact JoinedIn.refl h0
  | succ n ih =>
      intro h0 hsegments
      have hprefix : JoinedIn S (v 0) (v n) :=
        ih h0 (fun i hi => hsegments i (Nat.lt_succ_of_lt hi))
      have hlast : JoinedIn S (v n) (v (n + 1)) :=
        JoinedIn.of_segment_subset (hsegments n (Nat.lt_succ_self n))
      simpa only [Nat.succ_eq_add_one] using hprefix.trans hlast

/-- The sublevel closure step in the proof of Lemma (lem:ek-morse-global), sourced: the open
sublevel has exactly the two marked components, and its closed sublevel is the union of their
closures. -/
theorem lemEkMorseGlobalSublevelClosure {d : ℕ} (U : GKEK.Pos d → ℝ)
    (qa qb : GKEK.Pos d) (hStanding : GKEK.Standing U qa qb) :
    let Hs := GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)
    let L : Set (GKEK.Phase d) := {x | GKEK.ham U x < Hs}
    let Ca : Set (GKEK.Phase d) :=
      connectedComponentIn L (GKEK.Phase.mk qa 0)
    let Cb : Set (GKEK.Phase d) :=
      connectedComponentIn L (GKEK.Phase.mk qb 0)
    (GKEK.Phase.mk qa 0 ∈ Ca ∧ GKEK.Phase.mk qb 0 ∈ Cb ∧ Disjoint Ca Cb ∧
      ∀ x, (x ∈ L ↔ x ∈ Ca ∨ x ∈ Cb)) ∧
      {x | GKEK.ham U x ≤ Hs} = closure Ca ∪ closure Cb := by
  dsimp only
  let xa : GKEK.Phase d := GKEK.Phase.mk qa 0
  let xb : GKEK.Phase d := GKEK.Phase.mk qb 0
  let H : GKEK.Phase d → ℝ := GKEK.ham U
  let Hs : ℝ := GKEK.Raw.commHeight U xa xb
  let L : Set (GKEK.Phase d) := {x | H x < Hs}
  let Ca : Set (GKEK.Phase d) := connectedComponentIn L xa
  let Cb : Set (GKEK.Phase d) := connectedComponentIn L xb
  have hdim : 0 < d := by
    by_contra hdim
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos hdim
    subst d
    exact hStanding.ne (Subsingleton.elim _ _)
  have hxab : xa ≠ xb := by
    intro h
    have hq : qa = qb := by
      have hq := congrArg GKEK.Phase.q h
      simpa [xa, xb, GKEK.Phase.q, GKEK.Phase.mk] using hq
    exact hStanding.ne hq
  have hHam := GKEK.Internal.Standing.hamiltonianSublevels hdim U qa qb hStanding
  rcases hHam with ⟨hcont, hcompact, hminima, hstrict⟩
  have hxaMin : IsLocalMin H xa := by
    have hmem : xa ∈ {x : GKEK.Phase d | IsLocalMin H x} := by
      rw [hminima]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact Or.inl rfl
    exact hmem
  have hxbMin : IsLocalMin H xb := by
    have hmem : xb ∈ {x : GKEK.Phase d | IsLocalMin H x} := by
      rw [hminima]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact Or.inr rfl
    exact hmem
  have honly : ∀ x, IsLocalMin H x → x = xa ∨ x = xb := by
    intro x hx
    have hmem : x ∈ {y : GKEK.Phase d | IsLocalMin H y} := hx
    rw [hminima] at hmem
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
  have hxaStrict : ∃ r : ℝ, 0 < r ∧
      ∀ x, dist x xa < r → x ≠ xa → H xa < H x :=
    strictBall_of_nhds (hstrict xa (by
      change xa = xa ∨ xa = xb
      exact Or.inl rfl))
  have hxbStrict : ∃ r : ℝ, 0 < r ∧
      ∀ x, dist x xb < r → x ≠ xb → H xb < H x :=
    strictBall_of_nhds (hstrict xb (by
      change xb = xa ∨ xb = xb
      exact Or.inr rfl))
  have hgap : max (H xa) (H xb) < Hs := by
    have h := GKEK.Internal.Wells.separator_strict_height_gap
      ⟨H, hcont⟩ xa xb hxab hxaStrict hxbStrict
    rw [GKEK.Internal.Wells.phaseCommunicationHeight_ham U hcont xa xb] at h
    exact h
  have hxaL : xa ∈ L := lt_of_le_of_lt (le_max_left _ _) hgap
  have hxbL : xb ∈ L := lt_of_le_of_lt (le_max_right _ _) hgap
  have hLopen : IsOpen L := by
    change IsOpen {x : GKEK.Phase d | H x < Hs}
    exact isOpen_lt hcont continuous_const
  have haccess := GKEK.Internal.Wells.sublevel_access
    H hcont hcompact xa xb hxaMin hxbMin hxab honly
  have hUcont : Continuous U := hStanding.lip.continuous
  have hcommunication := GKEK.Internal.Assembly.communicationHeight_path_maximum
    U hUcont xa xb
  have hCaOpen : IsOpen Ca := hLopen.connectedComponentIn
  have hCaConnected : IsConnected Ca :=
    (isConnected_connectedComponentIn_iff).2 hxaL
  have hcomponent_cover : ∀ x, x ∈ L ↔ x ∈ Ca ∨ x ∈ Cb := by
    intro x
    constructor
    · intro hx
      obtain ⟨y, hyx, hyMin⟩ := haccess.1 Hs x hx
      have heq : connectedComponentIn L x = connectedComponentIn L y :=
        connectedComponentIn_eq hyx
      have hxcomp : x ∈ connectedComponentIn L y := by
        rw [← heq]
        exact mem_connectedComponentIn hx
      rcases hyMin with hyxa | hyxb
      · left
        simpa [hyxa] using hxcomp
      · right
        simpa [hyxb] using hxcomp
    · rintro (hx | hx)
      · exact connectedComponentIn_subset L xa hx
      · exact connectedComponentIn_subset L xb hx
  have hdisjoint : Disjoint Ca Cb := by
    apply Set.disjoint_left.mpr
    intro x hxCa hxCb
    have hCaEq : Ca = connectedComponentIn L x := connectedComponentIn_eq hxCa
    have hCbEq : Cb = connectedComponentIn L x := connectedComponentIn_eq hxCb
    have hEq : Ca = Cb := hCaEq.trans hCbEq.symm
    have hxbCa : xb ∈ Ca := by
      rw [hEq]
      exact mem_connectedComponentIn hxbL
    obtain ⟨N, v, hv0, hvN, hsegments⟩ :=
      GKEK.Internal.Std.openConnectedPolygonal Ca hCaOpen hCaConnected
        (mem_connectedComponentIn hxaL) hxbCa
    have hv0Ca : v 0 ∈ Ca := by
      simpa only [hv0] using (mem_connectedComponentIn hxaL)
    have hjoined : JoinedIn Ca xa xb := by
      simpa only [hv0, hvN] using
        joinedIn_of_polygonalPrefix Ca v N hv0Ca hsegments
    obtain ⟨γ, hγCa⟩ := hjoined
    let σ : C(unitInterval, GKEK.Phase d) := γ.toContinuousMap
    have hσends : σ 0 = xa ∧ σ 1 = xb := by
      exact ⟨γ.source', γ.target'⟩
    obtain ⟨t, hmax⟩ := hcommunication.1 ⟨σ, hσends⟩
    have htop : H (σ t) < Hs :=
      connectedComponentIn_subset L xa (hγCa t)
    have hsup_le : (⨆ s : unitInterval, H (σ s)) ≤ H (σ t) :=
      ciSup_le hmax
    have hsup_lt : (⨆ s : unitInterval, H (σ s)) < Hs := hsup_le.trans_lt htop
    have hpathSetBddBelow : BddBelow
        (Set.range fun τ : {τ : C(unitInterval, GKEK.Phase d) //
            τ 0 = xa ∧ τ 1 = xb} => ⨆ s : unitInterval, H (τ.1 s)) := by
      refine ⟨max (H xa) (H xb), ?_⟩
      rintro y ⟨τ, rfl⟩
      obtain ⟨tτ, htτ⟩ := hcommunication.1 τ
      have hτbdd : BddAbove (Set.range fun s : unitInterval => H (τ.1 s)) := by
        refine ⟨H (τ.1 tτ), ?_⟩
        rintro y ⟨s, rfl⟩
        exact htτ s
      have hxaSup : H xa ≤ ⨆ s : unitInterval, H (τ.1 s) := by
        calc
          H xa = H (τ.1 0) := (congrArg H τ.2.1).symm
          _ ≤ ⨆ s : unitInterval, H (τ.1 s) := le_ciSup hτbdd 0
      have hxbSup : H xb ≤ ⨆ s : unitInterval, H (τ.1 s) := by
        calc
          H xb = H (τ.1 1) := (congrArg H τ.2.2).symm
          _ ≤ ⨆ s : unitInterval, H (τ.1 s) := le_ciSup hτbdd 1
      exact max_le hxaSup hxbSup
    have hHs_le_sup : Hs ≤ ⨆ s : unitInterval, H (σ s) := by
      change sInf (Set.range fun τ : {τ : C(unitInterval, GKEK.Phase d) //
          τ 0 = xa ∧ τ 1 = xb} => ⨆ s : unitInterval, H (τ.1 s)) ≤ _
      exact csInf_le hpathSetBddBelow ⟨⟨σ, hσends⟩, rfl⟩
    exact (not_lt_of_ge hHs_le_sup hsup_lt).elim
  have hL_union : L = Ca ∪ Cb := by
    ext x
    simp only [Set.mem_union]
    exact hcomponent_cover x
  have hclosedSublevel : IsClosed {x : GKEK.Phase d | H x ≤ Hs} :=
    isClosed_le hcont continuous_const
  have hclosureLsublevel : closure L ⊆ {x : GKEK.Phase d | H x ≤ Hs} := by
    apply closure_minimal ?_ hclosedSublevel
    intro x hx
    change H x < Hs at hx
    exact le_of_lt hx
  have hclosureLunion : closure L = closure Ca ∪ closure Cb := by
    rw [hL_union, closure_union]
  have hsublevel_le_closures :
      {x : GKEK.Phase d | H x ≤ Hs} ⊆ closure Ca ∪ closure Cb := by
    intro x hx
    by_cases hlt : H x < Hs
    · rw [← hclosureLunion]
      exact subset_closure hlt
    · have heq : H x = Hs := le_antisymm hx (le_of_not_gt hlt)
      by_cases hxcl : x ∈ closure L
      · rw [← hclosureLunion]
        exact hxcl
      · have hlocal : IsLocalMin H x := by
          change ∀ᶠ y in 𝓝 x, H x ≤ H y
          have hneighborhood : (closure L)ᶜ ∈ 𝓝 x :=
            isClosed_closure.isOpen_compl.mem_nhds hxcl
          filter_upwards [hneighborhood] with y hy
          have hyL : y ∉ L := fun hyL => hy (subset_closure hyL)
          rw [heq]
          exact le_of_not_gt (by
            intro hylt
            exact hyL hylt)
        rcases honly x hlocal with hxa | hxb
        · subst x
          exact False.elim ((lt_irrefl (H xa)) (hxaL.trans_eq heq.symm))
        · subst x
          exact False.elim ((lt_irrefl (H xb)) (hxbL.trans_eq heq.symm))
  have hclosures_le_sublevel : closure Ca ∪ closure Cb ⊆
      {x : GKEK.Phase d | H x ≤ Hs} := by
    rintro x (hx | hx)
    · exact hclosureLsublevel (closure_mono (connectedComponentIn_subset L xa) hx)
    · exact hclosureLsublevel (closure_mono (connectedComponentIn_subset L xb) hx)
  refine ⟨⟨mem_connectedComponentIn hxaL, mem_connectedComponentIn hxbL,
    hdisjoint, hcomponent_cover⟩, ?_⟩
  exact Set.Subset.antisymm hsublevel_le_closures hclosures_le_sublevel

end GKEK.Internal.Examples.Quadratic

end
