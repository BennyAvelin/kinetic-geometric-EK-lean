/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Compactness.Compact
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.ham
public import GeometricKineticEK.Frozen.Defs.Phase_mk
public import GeometricKineticEK.Frozen.Defs.commHeight
import GeometricKineticEK.Helper.Standing.AssmStandingHamiltonianSublevels
import GeometricKineticEK.Helper.Assembly.EncCommunicationHeight
import GeometricKineticEK.Helper.Examples.Quadratic.LemEkMorseGlobalSublevelClosure
import Mathlib.Order.Directed
import TauCeti.Topology.Continuum

/-!
# The closures of the two Morse sublevel components meet
-/

@[expose] public section

open Set Topology

namespace GKEK.Internal.Examples.Quadratic

/-- The closures touch step in the proof of Lemma (lem:ek-morse-global), sourced: the closures of
the two marked strict-sublevel components meet. -/
theorem lemEkMorseGlobalClosuresTouch {d : ℕ} (U : GKEK.Pos d → ℝ)
    (qa qb : GKEK.Pos d) (hStanding : GKEK.Standing U qa qb) :
    let Hs := GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)
    let L : Set (GKEK.Phase d) := {x | GKEK.ham U x < Hs}
    let Ca : Set (GKEK.Phase d) :=
      connectedComponentIn L (GKEK.Phase.mk qa 0)
    let Cb : Set (GKEK.Phase d) :=
      connectedComponentIn L (GKEK.Phase.mk qb 0)
    (closure Ca ∩ closure Cb).Nonempty := by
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
  have hHamiltonian :=
    GKEK.Internal.Standing.hamiltonianSublevels hdim U qa qb hStanding
  rcases hHamiltonian with ⟨hcont, hcompact, _, _⟩
  have hcomponents :=
    GKEK.Internal.Examples.Quadratic.lemEkMorseGlobalSublevelClosure U qa qb hStanding
  rcases hcomponents with ⟨⟨hxaCa, hxbCb, _, _⟩, hclosedUnion⟩
  let Paths := {σ : C(unitInterval, GKEK.Phase d) // σ 0 = xa ∧ σ 1 = xb}
  let pathHeight : Paths → ℝ := fun σ => ⨆ t : unitInterval, H (σ.1 t)
  have hUcontinuous : Continuous U := hStanding.lip.continuous
  have hcommunication :=
    GKEK.Internal.Assembly.communicationHeight_path_maximum U hUcontinuous xa xb
  have hpaths : Nonempty Paths := by
    obtain ⟨σ, hzero, hone, _⟩ := hcommunication.2.2.1
    exact ⟨⟨σ, hzero, hone⟩⟩
  let instPaths : Nonempty Paths := hpaths
  let level : ℕ → ℝ := fun n => Hs + 1 / ((n : ℝ) + 1)
  have hHsLevel : ∀ n, Hs < level n := by
    intro n
    dsimp [level]
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hLevelAntitone : Antitone level := by
    intro i j hij
    dsimp [level]
    have hrecip : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hij 1
    exact add_le_add_right hrecip Hs
  let D : ℕ → Set (GKEK.Phase d) := fun n =>
    connectedComponentIn {x | H x < level n} xa
  let Kₙ : ℕ → Set (GKEK.Phase d) := fun n => closure (D n)
  have hLevelMono : ∀ n, L ⊆ {x | H x < level n} := by
    intro n x hx
    exact lt_trans hx (hHsLevel n)
  have hxaLevel : ∀ n, xa ∈ {x | H x < level n} := by
    intro n
    exact hLevelMono n (connectedComponentIn_subset L xa hxaCa)
  have hxaD : ∀ n, xa ∈ D n := by
    intro n
    exact mem_connectedComponentIn (hxaLevel n)
  have hDConnected : ∀ n, IsConnected (D n) := by
    intro n
    exact isConnected_connectedComponentIn_iff.mpr (hxaLevel n)
  have hDMono : Antitone D := by
    intro i j hij
    apply connectedComponentIn_mono xa
    intro x hx
    exact lt_of_lt_of_le hx (hLevelAntitone hij)
  have hKMono : Antitone Kₙ := by
    intro i j hij
    exact closure_mono (hDMono hij)
  have hKLevel : ∀ n, Kₙ n ⊆ {x | H x ≤ level n} := by
    intro n
    apply closure_minimal ?_ (isClosed_le hcont continuous_const)
    intro x hx
    exact le_of_lt (connectedComponentIn_subset _ _ hx)
  have hKCompact : ∀ n, IsCompact (Kₙ n) := by
    intro n
    exact IsCompact.of_isClosed_subset (hcompact (level n)) isClosed_closure (hKLevel n)
  have hKConnected : ∀ n, IsConnected (Kₙ n) := by
    intro n
    exact (hDConnected n).closure
  have hxbD : ∀ n, xb ∈ D n := by
    intro n
    have hheight : (⨅ σ : Paths, pathHeight σ) < level n := by
      change Hs < level n
      exact hHsLevel n
    obtain ⟨σ, hσheight⟩ :=
      @exists_lt_of_ciInf_lt ℝ Paths _ (level n) instPaths pathHeight hheight
    obtain ⟨tmax, hmax⟩ := hcommunication.1 σ
    have hpathBdd : BddAbove (Set.range fun t : unitInterval => H (σ.1 t)) := by
      refine ⟨H (σ.1 tmax), ?_⟩
      rintro y ⟨t, rfl⟩
      exact hmax t
    have hpathSubset : Set.range σ.1 ⊆ {x | H x < level n} := by
      rintro x ⟨t, rfl⟩
      exact (le_ciSup hpathBdd t).trans_lt hσheight
    have hxaRange : xa ∈ Set.range σ.1 := ⟨0, σ.2.1⟩
    have hxbRange : xb ∈ Set.range σ.1 := ⟨1, σ.2.2⟩
    have hpathConnected : IsConnected (Set.range σ.1) :=
      isConnected_range σ.1.continuous
    have hrangeD : Set.range σ.1 ⊆ D n :=
      hpathConnected.isPreconnected.subset_connectedComponentIn hxaRange hpathSubset
    exact hrangeD hxbRange
  have hKdir : Directed (· ⊇ ·) Kₙ := hKMono.directed_ge
  let K : Set (GKEK.Phase d) := ⋂ n, Kₙ n
  have hKconnected : IsConnected K := by
    exact TauCeti.isConnected_iInter_of_directed hKdir
      (fun n => ⟨xa, subset_closure (hxaD n)⟩) hKCompact
      (fun n => (hKConnected n).isPreconnected)
  have hxaK : xa ∈ K := by
    change xa ∈ ⋂ n, Kₙ n
    exact mem_iInter.mpr fun n => subset_closure (hxaD n)
  have hxbK : xb ∈ K := by
    change xb ∈ ⋂ n, Kₙ n
    exact mem_iInter.mpr fun n => subset_closure (hxbD n)
  have hKSublevel : K ⊆ {x | H x ≤ Hs} := by
    intro x hxK
    by_contra hnot
    have hgt : Hs < H x := lt_of_not_ge hnot
    let δ : ℝ := H x - Hs
    have hδ : 0 < δ := by
      dsimp [δ]
      linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    have hreciprocal : 1 / (n : ℝ) < δ := by
      have hnpositive : 0 < 1 / δ := by positivity
      have h := one_div_lt_one_div_of_lt hnpositive hn
      simpa using h
    have hreciprocal' : 1 / ((n : ℝ) + 1) ≤ 1 / (n : ℝ) := by
      have hnpos : 0 < (n : ℝ) := lt_trans (by positivity) hn
      apply one_div_le_one_div_of_le hnpos
      linarith
    have hlevel : H x ≤ Hs + 1 / ((n : ℝ) + 1) := by
      have hxKn : x ∈ Kₙ n := (mem_iInter.mp hxK) n
      simpa [Kₙ, level] using hKLevel n hxKn
    have hstrict : Hs + 1 / ((n : ℝ) + 1) < H x := by
      have hsmall : 1 / ((n : ℝ) + 1) < δ := hreciprocal'.trans_lt hreciprocal
      dsimp [δ] at hsmall
      linarith
    exact (not_lt_of_ge hlevel) hstrict
  have hKUnion : K ⊆ closure Ca ∪ closure Cb := by
    intro x hx
    exact hclosedUnion ▸ hKSublevel hx
  have hxaCaClosure : xa ∈ closure Ca := subset_closure hxaCa
  have hxbCbClosure : xb ∈ closure Cb := subset_closure hxbCb
  by_contra hdisjoint
  have hABdisjoint : Disjoint (closure Ca) (closure Cb) := by
    rw [disjoint_left]
    intro x hxA hxB
    exact hdisjoint ⟨x, hxA, hxB⟩
  let KA : Set K := {x | (x : GKEK.Phase d) ∈ closure Ca}
  let KB : Set K := {x | (x : GKEK.Phase d) ∈ closure Cb}
  have hKAclosed : IsClosed KA := isClosed_closure.preimage continuous_subtype_val
  have hKBclosed : IsClosed KB := isClosed_closure.preimage continuous_subtype_val
  have hKAcomplement : KAᶜ = KB := by
    ext x
    simp only [mem_compl_iff, KA, KB, mem_ofPred_eq]
    constructor
    · intro hx
      rcases hKUnion x.2 with hA | hB
      · exact (hx hA).elim
      · exact hB
    · intro hx hA
      exact (disjoint_left.mp hABdisjoint) hA hx
  have hKAopen : IsOpen KA := by
    rw [show KA = KBᶜ by simpa using congrArg compl hKAcomplement]
    exact hKBclosed.isOpen_compl
  have hKBopen : IsOpen KB := by
    rw [← hKAcomplement]
    exact hKAclosed.isOpen_compl
  have hKAdisjoint : Disjoint KA KB := by
    rw [disjoint_left]
    intro x hxA hxB
    exact (disjoint_left.mp hABdisjoint) hxA hxB
  have hKcover : (univ : Set K) ⊆ KA ∪ KB := by
    intro x _
    exact hKUnion x.2
  have hKANonempty : ((univ : Set K) ∩ KA).Nonempty :=
    ⟨⟨xa, hxaK⟩, mem_univ _, hxaCaClosure⟩
  have hKBNonempty : ((univ : Set K) ∩ KB).Nonempty :=
    ⟨⟨xb, hxbK⟩, mem_univ _, hxbCbClosure⟩
  have hKPreconnectedSpace : PreconnectedSpace K :=
    (isPreconnected_iff_preconnectedSpace.mp hKconnected.isPreconnected)
  have hKPreconnected : IsPreconnected (univ : Set K) :=
    @isPreconnected_univ K _ hKPreconnectedSpace
  obtain ⟨x, _, hxAB⟩ :=
    hKPreconnected KA KB hKAopen hKBopen hKcover hKANonempty hKBNonempty
  exact (disjoint_left.mp hKAdisjoint) hxAB.1 hxAB.2

end GKEK.Internal.Examples.Quadratic

end
