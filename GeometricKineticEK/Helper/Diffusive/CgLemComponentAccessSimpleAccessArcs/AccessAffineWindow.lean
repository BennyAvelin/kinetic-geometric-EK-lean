/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Order.Compact

/-!
# An open window after an affine initial segment
-/

@[expose] public section

namespace GKEK.Internal.Diffusive

open Set

/-- The simple access arcs step in the proof of Lemma (cg:lem:component-access) (manuscript the
simple access arcs step in the proof of Lemma (cg:lem:component-access)): a path in an open set from
the affine endpoint to a target can be joined, after some positive initial affine segment, inside
one open preconnected set disjoint from that initial segment. -/
theorem accessAffineWindow {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set F} {x v y : F} (hΩ : IsOpen Ω) (hv : v ≠ 0) (hx : x ∉ Ω)
    (hpath : JoinedIn Ω (x + v) y) :
    let line := fun t : ℝ => x + t • v
    ∃ a b : ℝ, ∃ V : Set F,
      0 < a ∧ a < 1 ∧ a < b ∧ IsOpen V ∧ IsPreconnected V ∧ V ⊆ Ω ∧
      Disjoint V (line '' Icc (0 : ℝ) a) ∧ MapsTo line (Ioc a b) V ∧
      x + v ∈ V ∧ y ∈ V := by
  dsimp only
  let line : ℝ → F := fun t => x + t • v
  change ∃ a b : ℝ, ∃ V : Set F,
    0 < a ∧ a < 1 ∧ a < b ∧ IsOpen V ∧ IsPreconnected V ∧ V ⊆ Ω ∧
    Disjoint V (line '' Icc (0 : ℝ) a) ∧ MapsTo line (Ioc a b) V ∧
    x + v ∈ V ∧ y ∈ V
  have hlineCont : Continuous line := by
    dsimp [line]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hlineInj : Function.Injective line := by
    intro s t hst
    apply (smul_left_injective ℝ hv)
    exact add_left_cancel hst
  let p : Path (x + v) y := hpath.somePath
  have hpCont : Continuous p := p.continuous
  let K : Set F := Set.range p
  have hKcompact : IsCompact K := isCompact_range hpCont
  have hKclosed : IsClosed K := hKcompact.isClosed
  have hKpre : IsClosed (line ⁻¹' K) := hKclosed.preimage hlineCont
  have hKsubΩ : K ⊆ Ω := by
    rintro z ⟨t, rfl⟩
    exact hpath.somePath_mem t
  have hxvK : x + v ∈ K := ⟨0, p.source'⟩
  have hyK : y ∈ K := ⟨1, p.target'⟩
  have hzeroNot : (0 : ℝ) ∉ line ⁻¹' K := by
    intro h
    have hxΩ : line 0 ∈ Ω := hKsubΩ h
    apply hx
    simpa [line] using hxΩ
  let S : Set ℝ := Icc (0 : ℝ) 1 ∩ line ⁻¹' K
  have hScompact : IsCompact S := isCompact_Icc.inter_right hKpre
  have hSnonempty : S.Nonempty := by
    refine ⟨1, ?_⟩
    constructor
    · exact ⟨by norm_num, by norm_num⟩
    · change line 1 ∈ K
      rw [show line 1 = x + v by simp [line]]
      exact hxvK
  obtain ⟨u, huLeast⟩ := hScompact.exists_isLeast hSnonempty
  have huS : u ∈ S := huLeast.1
  have huIcc : u ∈ Icc (0 : ℝ) 1 := huS.1
  have huK : line u ∈ K := huS.2
  have huLower : 0 < u := by
    have hune : u ≠ 0 := by
      intro hu0
      apply hzeroNot
      simpa [hu0] using huK
    exact lt_of_le_of_ne huIcc.1 (Ne.symm hune)
  have huUpper : u ≤ 1 := huIcc.2
  have huLeast' : ∀ t ∈ S, u ≤ t := huLeast.2
  have huΩ : line u ∈ Ω := hKsubΩ huK
  have hpreOpen : IsOpen (line ⁻¹' Ω) := hΩ.preimage hlineCont
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpreOpen u huΩ
  let δ : ℝ := min (ε / 2) (u / 2)
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hδε : δ ≤ ε / 2 := min_le_left _ _
  have hδu : δ ≤ u / 2 := min_le_right _ _
  let a : ℝ := u - δ
  let b : ℝ := u + δ
  have ha : 0 < a := by dsimp [a]; linarith
  have hau : a < u := by dsimp [a]; linarith
  have hub : u < b := by dsimp [b]; linarith
  have hab : a < b := lt_trans hau hub
  have ha1 : a < 1 := lt_of_lt_of_le hau huUpper
  have hlineIcc : MapsTo line (Icc a b) Ω := by
    intro t ht
    have hdist : dist t u ≤ δ := by
      have htlo : a ≤ t := ht.1
      have hthi : t ≤ b := ht.2
      rw [Real.dist_eq]
      exact abs_le.mpr ⟨by dsimp [a] at htlo ⊢; linarith,
        by dsimp [b] at hthi ⊢; linarith⟩
    have hdistε : dist t u < ε := lt_of_le_of_lt hdist (by linarith)
    have hballmem : t ∈ Metric.ball u ε := by
      rw [Metric.mem_ball]
      simpa [dist_comm] using hdistε
    exact hball hballmem
  let L : Set F := line '' Icc (0 : ℝ) a
  have hLcompact : IsCompact L := isCompact_Icc.image_of_continuousOn hlineCont.continuousOn
  have hLclosed : IsClosed L := hLcompact.isClosed
  let W : Set F := Ω \ L
  have hWopen : IsOpen W := hΩ.inter hLclosed.isOpen_compl
  let V : Set F := connectedComponentIn W (line u)
  have hVopen : IsOpen V := hWopen.connectedComponentIn
  have hVpre : IsPreconnected V := isPreconnected_connectedComponentIn
  have hVsubW : V ⊆ W := connectedComponentIn_subset W (line u)
  have hlineuW : line u ∈ W := by
    constructor
    · exact huΩ
    · rintro ⟨t, ht, hEq⟩
      have htu : t = u := hlineInj hEq
      have hut := huLeast' t (by rw [htu]; exact huS)
      have hta : t ≤ a := ht.2
      dsimp [a] at hau
      linarith
  have hlineuV : line u ∈ V := mem_connectedComponentIn hlineuW
  have hKpre : IsPreconnected K := isPreconnected_range hpCont
  have hKsubW : K ⊆ W := by
    intro z hz
    refine ⟨hKsubΩ hz, ?_⟩
    rintro ⟨t, ht, hEq⟩
    have htinS : t ∈ S := by
      refine ⟨⟨ht.1, le_trans ht.2 ha1.le⟩, ?_⟩
      change line t ∈ K
      rw [hEq]
      exact hz
    have hut := huLeast' t htinS
    have hta : t ≤ a := ht.2
    linarith [hau]
  have hKsubV : K ⊆ V := hKpre.subset_connectedComponentIn huK hKsubW
  have hlineuIoc : line u ∈ line '' Ioc a b := ⟨u, ⟨hau, le_of_lt hub⟩, rfl⟩
  have hIocpre : IsPreconnected (line '' Ioc a b) :=
    isPreconnected_Ioc.image line hlineCont.continuousOn
  have hUnionpre : IsPreconnected (V ∪ line '' Ioc a b) :=
    hVpre.union' ⟨line u, hlineuV, hlineuIoc⟩ hIocpre
  have hUnionW : V ∪ line '' Ioc a b ⊆ W := by
    rintro z (hzV | ⟨t, ht, rfl⟩)
    · exact hVsubW hzV
    · refine ⟨hlineIcc ⟨le_of_lt ht.1, ht.2⟩, ?_⟩
      rintro ⟨s, hs, hEq⟩
      have hst : s = t := hlineInj hEq
      linarith [ht.1, hs.2, hst]
  have hUnionV : V ∪ line '' Ioc a b ⊆ V :=
    hUnionpre.subset_connectedComponentIn (Or.inl hlineuV) hUnionW
  have hMaps : MapsTo line (Ioc a b) V := by
    intro t ht
    exact hUnionV (Or.inr ⟨t, ht, rfl⟩)
  have hVΩ : V ⊆ Ω := fun z hz => (hVsubW hz).1
  have hdisj : Disjoint V L := by
    apply Set.disjoint_left.2
    intro z hzV hzL
    exact (hVsubW hzV).2 hzL
  exact ⟨a, b, V, ha, ha1, hab, hVopen, hVpre, hVΩ, hdisj, hMaps,
    hKsubV hxvK, hKsubV hyK⟩

end GKEK.Internal.Diffusive
