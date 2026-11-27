/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Helper.Wells.Defs

/-! # Finite chains in connected exterior cube covers -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open Set Topology MeasureTheory

private theorem kineticCsFiniteChainsPositionOpen {d : ℕ} (c : GKEK.Pos d) (r : ℝ) :
    IsOpen {x : GKEK.Pos d | ∀ i : Fin d, |x i - c i| < r} := by
  have hcoord (i : Fin d) : Continuous (fun x : GKEK.Pos d => x i) := by
    change Continuous (fun x : PiLp 2 (fun _ : Fin d => ℝ) => x.ofLp i)
    exact PiLp.continuous_apply 2 _ i
  have hi (i : Fin d) : IsOpen {x : GKEK.Pos d | |x i - c i| < r} :=
    isOpen_lt (continuous_abs.comp ((hcoord i).sub continuous_const)) continuous_const
  rw [show {x : GKEK.Pos d | ∀ i : Fin d, |x i - c i| < r} =
      ⋂ i : Fin d, {x : GKEK.Pos d | |x i - c i| < r} by ext x; simp]
  exact isOpen_iInter_of_finite hi

private theorem kineticCsFiniteChainsCubeOpen {d : ℕ} (c : GKEK.Phase d) (rq rp : ℝ) :
    IsOpen (GKEK.Internal.Wells.phaseProductCube c rq rp) := by
  let fq : GKEK.Phase d →L[ℝ] GKEK.Pos d :=
    WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  let fp : GKEK.Phase d →L[ℝ] GKEK.Pos d :=
    WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  have hq : IsOpen (fq ⁻¹' {q : GKEK.Pos d | ∀ i, |q i - c.q i| < rq}) :=
    fq.continuous.isOpen_preimage _ (kineticCsFiniteChainsPositionOpen c.q rq)
  have hp : IsOpen (fp ⁻¹' {p : GKEK.Pos d | ∀ i, |p i - c.p i| < rp}) :=
    fp.continuous.isOpen_preimage _ (kineticCsFiniteChainsPositionOpen c.p rp)
  have heq : GKEK.Internal.Wells.phaseProductCube c rq rp =
      fq ⁻¹' {q : GKEK.Pos d | ∀ i, |q i - c.q i| < rq} ∩
        fp ⁻¹' {p : GKEK.Pos d | ∀ i, |p i - c.p i| < rp} := by
    ext x
    simp [GKEK.Internal.Wells.phaseProductCube, fq, fp, GKEK.Phase.q,
      GKEK.Phase.p, WithLp.fstL, WithLp.sndL]
  rw [heq]
  exact hq.inter hp

private theorem kineticCsFiniteChainsCubeConvex {d : ℕ} (c : GKEK.Phase d) (rq rp : ℝ) :
    Convex ℝ (GKEK.Internal.Wells.phaseProductCube c rq rp) := by
  rw [convex_iff_segment_subset]
  intro x hx y hy z hz
  rcases hz with ⟨t, u, ht, hu, htu, hxy⟩
  subst z
  rw [GKEK.Internal.Wells.mem_phaseProductCube] at hx hy ⊢
  rcases hx with ⟨hxq, hxp⟩
  rcases hy with ⟨hyq, hyp⟩
  refine ⟨?_, ?_⟩
  · intro i
    have hcoord : (t • x + u • y).q i - c.q i =
        t * (x.q i - c.q i) + u * (y.q i - c.q i) := by
      have hq : (t • x + u • y).q = t • x.q + u • y.q := by
        ext j
        simp [GKEK.Phase.q, WithLp.ofLp_add, WithLp.ofLp_smul, smul_eq_mul]
      rw [hq]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (c.q i) * htu
    have hxl := (abs_lt.mp (hxq i)).1
    have hxu := (abs_lt.mp (hxq i)).2
    have hyl := (abs_lt.mp (hyq i)).1
    have hyu := (abs_lt.mp (hyq i)).2
    have hlo : -rq < t * (x.q i - c.q i) + u * (y.q i - c.q i) := by
      by_cases htpos : 0 < t
      · have hmul := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxl htpos)
          (mul_le_mul_of_nonneg_left hyl.le hu)
        nlinarith [htu, hmul]
      · have hteq : t = 0 := le_antisymm (le_of_not_gt htpos) ht
        rw [hteq] at htu ⊢
        have hueq : u = 1 := by linarith
        simpa [hueq] using hyl
    have hhi : t * (x.q i - c.q i) + u * (y.q i - c.q i) < rq := by
      by_cases hupos : 0 < u
      · have hmul := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hxu.le ht)
          (mul_lt_mul_of_pos_left hyu hupos)
        nlinarith [htu, hmul]
      · have hueq : u = 0 := le_antisymm (le_of_not_gt hupos) hu
        rw [hueq] at htu ⊢
        have hteq : t = 1 := by linarith
        simpa [hteq] using hxu
    rw [hcoord, abs_lt]
    exact ⟨hlo, hhi⟩
  · intro i
    have hcoord : (t • x + u • y).p i - c.p i =
        t * (x.p i - c.p i) + u * (y.p i - c.p i) := by
      have hp : (t • x + u • y).p = t • x.p + u • y.p := by
        ext j
        simp [GKEK.Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul, smul_eq_mul]
      rw [hp]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (c.p i) * htu
    have hxl := (abs_lt.mp (hxp i)).1
    have hxu := (abs_lt.mp (hxp i)).2
    have hyl := (abs_lt.mp (hyp i)).1
    have hyu := (abs_lt.mp (hyp i)).2
    have hlo : -rp < t * (x.p i - c.p i) + u * (y.p i - c.p i) := by
      by_cases htpos : 0 < t
      · have hmul := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxl htpos)
          (mul_le_mul_of_nonneg_left hyl.le hu)
        nlinarith [htu, hmul]
      · have hteq : t = 0 := le_antisymm (le_of_not_gt htpos) ht
        rw [hteq] at htu ⊢
        have hueq : u = 1 := by linarith
        simpa [hueq] using hyl
    have hhi : t * (x.p i - c.p i) + u * (y.p i - c.p i) < rp := by
      by_cases hupos : 0 < u
      · have hmul := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hxu.le ht)
          (mul_lt_mul_of_pos_left hyu hupos)
        nlinarith [htu, hmul]
      · have hueq : u = 0 := le_antisymm (le_of_not_gt hupos) hu
        rw [hueq] at htu ⊢
        have hteq : t = 1 := by linarith
        simpa [hteq] using hxu
    rw [hcoord, abs_lt]
    exact ⟨hlo, hhi⟩

private theorem kineticCsFiniteChainsCubePreconnected {d : ℕ} (c : GKEK.Phase d)
    {rq rp : ℝ} (_hrq : 0 < rq) (_hrp : 0 < rp) :
    IsPreconnected (GKEK.Internal.Wells.phaseProductCube c rq rp) := by
  exact (kineticCsFiniteChainsCubeConvex c rq rp).isPreconnected

private theorem kineticCsFiniteChainsConnectedCoverChain {d : ℕ} {ι : Type*}
    (S : Set (GKEK.Phase d)) (Q : ι → Set (GKEK.Phase d))
    (hS : IsPreconnected S) (hQ : ∀ i, IsPreconnected (Q i))
    (hopen : ∀ i, IsOpen (Q i)) (hcover : S ⊆ ⋃ i, Q i)
    (hhit : ∀ i, (S ∩ Q i).Nonempty) (i j : ι)
    (hi : (Q i).Nonempty) (hj : (Q j).Nonempty) :
    Relation.TransGen (fun i j => (Q i ∩ Q j).Nonempty) i j := by
  let T : Option ι → Set (GKEK.Phase d) := fun o => o.elim S Q
  have hT : ∀ o, IsPreconnected (T o) := by
    intro o
    cases o with
    | none => exact hS
    | some i => exact hQ i
  have hrel : ∀ o p : Option ι,
      Relation.ReflTransGen (fun a b => (T a ∩ T b).Nonempty) o p := by
    intro o p
    cases o with
    | none =>
      cases p with
      | none => exact Relation.ReflTransGen.refl
      | some j => exact Relation.ReflTransGen.single (hhit j)
    | some i =>
      cases p with
      | none =>
        apply Relation.ReflTransGen.single
        simpa [T, Set.inter_comm] using hhit i
      | some j =>
        have hiS : (T (some i) ∩ T none).Nonempty := by
          simpa [T, Set.inter_comm] using hhit i
        have hSj : (T none ∩ T (some j)).Nonempty := by
          simpa [T] using hhit j
        exact (Relation.ReflTransGen.single hiS).trans (Relation.ReflTransGen.single hSj)
  have hbig : IsPreconnected (⋃ o : Option ι, T o) :=
    IsPreconnected.iUnion_of_reflTransGen hT hrel
  have hEq : (⋃ o : Option ι, T o) = ⋃ i, Q i := by
    ext x
    constructor
    · intro hx
      obtain ⟨o, hx⟩ := Set.mem_iUnion.1 hx
      cases o with
      | none => exact hcover hx
      | some i => exact Set.mem_iUnion.2 ⟨i, hx⟩
    · intro hx
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.1 hx
      exact Set.mem_iUnion.2 ⟨some i, hxi⟩
  have hU : IsPreconnected (⋃ i, Q i) := by rw [← hEq]; exact hbig
  exact hU.transGen_of_iUnion hopen i j hi hj

private theorem kineticCsFiniteChainsFiniteChainBound {α : Type*} [Fintype α]
    (R : α → α → Prop) (hR : ∀ {a b}, R a b → R b a) {a b : α}
    (hab : Relation.TransGen R a b) :
    ∃ m : ℕ, m ≤ Fintype.card α ∧
      ∃ chain : Fin (m + 1) → α,
        chain 0 = a ∧ chain ⟨m, Nat.lt_succ_self m⟩ = b ∧
        ∀ i : Fin m, R (chain i.castSucc) (chain i.succ) := by
  let G : SimpleGraph α := SimpleGraph.fromRel R
  have hreach : G.Reachable a b := by
    induction hab using Relation.TransGen.head_induction_on with
    | single h =>
      rename_i x
      by_cases heq : x = b
      · subst b
        exact ⟨(SimpleGraph.Walk.nil : G.Walk x x)⟩
      · have hadj : G.Adj x b := by
          rw [SimpleGraph.fromRel_adj]
          exact ⟨heq, Or.inl h⟩
        exact hadj.reachable
    | head hac hcb ih =>
      rename_i x y
      by_cases heq : x = y
      · subst_vars
        exact ih
      · have hadj : G.Adj x y := by
          rw [SimpleGraph.fromRel_adj]
          exact ⟨heq, Or.inl hac⟩
        exact hadj.reachable.trans ih
  obtain ⟨p, hp, _hpd⟩ := hreach.exists_path_of_dist
  refine ⟨p.length, ?_, ?_⟩
  · simpa [Nat.card_eq_fintype_card] using (hp.length_lt_natCard).le
  · let chain : Fin (p.length + 1) → α := fun i => p.getVert i.val
    refine ⟨chain, ?_, ?_, ?_⟩
    · simp [chain]
    · simp [chain]
    · intro i
      have hi := p.adj_getVert_succ (i := i.val) i.isLt
      have hRi : R (chain i.castSucc) (chain i.succ) := by
        rw [SimpleGraph.fromRel_adj] at hi
        rcases hi.2 with hdir | hdir
        · exact hdir
        · exact hR hdir
      simpa [chain] using hRi

private theorem kineticCsFiniteChainsConnectedCoverFiniteChain {d : ℕ} {ι : Type*}
    [Fintype ι] (S : Set (GKEK.Phase d)) (Q : ι → Set (GKEK.Phase d))
    (hS : IsPreconnected S) (hQ : ∀ i, IsPreconnected (Q i))
    (hopen : ∀ i, IsOpen (Q i)) (hcover : S ⊆ ⋃ i, Q i)
    (hhit : ∀ i, (S ∩ Q i).Nonempty) (i j : ι)
    (hi : (Q i).Nonempty) (hj : (Q j).Nonempty) :
    ∃ m : ℕ, m ≤ Fintype.card ι ∧
      ∃ chain : Fin (m + 1) → ι,
        chain 0 = i ∧ chain ⟨m, Nat.lt_succ_self m⟩ = j ∧
        ∀ k : Fin m, (Q (chain k.castSucc) ∩ Q (chain k.succ)).Nonempty := by
  have hsymm : ∀ {a b}, (Q a ∩ Q b).Nonempty → (Q b ∩ Q a).Nonempty := by
    intro a b h
    rcases h with ⟨x, hxa, hxb⟩
    exact ⟨x, hxb, hxa⟩
  obtain ⟨m, hm, chain, hstart, hfinish, hadj⟩ :=
    kineticCsFiniteChainsFiniteChainBound (fun a b => (Q a ∩ Q b).Nonempty)
      hsymm (kineticCsFiniteChainsConnectedCoverChain S Q hS hQ hopen hcover hhit i j hi hj)
  exact ⟨m, hm, chain, hstart, hfinish, hadj⟩

private theorem kineticCsFiniteChainsPositionVolume {d : ℕ} (c : GKEK.Pos d) (r : ℝ) :
    volume {x : GKEK.Pos d | ∀ i : Fin d, |x i - c i| < r} =
      ENNReal.ofReal (2 * r) ^ d := by
  let B : Set (Fin d → ℝ) := Set.pi Set.univ
    (fun i => Set.Ioo (c i - r) (c i + r))
  have hMP : MeasurePreserving (fun x : GKEK.Pos d => x.ofLp) volume volume :=
    PiLp.volume_preserving_ofLp (Fin d)
  have hpre : (fun x : GKEK.Pos d => x.ofLp) ⁻¹' B =
      {x : GKEK.Pos d | ∀ i : Fin d, |x i - c i| < r} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, B, Set.mem_pi,
      Set.mem_univ, true_implies]
    exact forall_congr' fun i => by
      simp only [Set.mem_Ioo]
      rw [abs_sub_lt_iff]
      constructor <;> intro h <;> constructor <;> linarith
  have hBmeas : MeasurableSet B :=
    MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ioo
  calc
    volume {x : GKEK.Pos d | ∀ i : Fin d, |x i - c i| < r} = volume B := by
      simpa [hpre] using hMP.measure_preimage hBmeas.nullMeasurableSet
    _ = ∏ i : Fin d, ENNReal.ofReal ((c i + r) - (c i - r)) := by
      simpa [B] using (Real.volume_pi_Ioo (a := fun i : Fin d => c i - r)
        (b := fun i : Fin d => c i + r))
    _ = ENNReal.ofReal (2 * r) ^ d := by
      simp_rw [show ∀ i : Fin d, (c i + r) - (c i - r) = 2 * r by
        intro i
        ring]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem kineticCsFiniteChainsCubeVolume {d : ℕ} (c : GKEK.Phase d) (rq rp : ℝ) :
    volume (GKEK.Internal.Wells.phaseProductCube c rq rp) =
      ENNReal.ofReal (2 * rq) ^ d * ENNReal.ofReal (2 * rp) ^ d := by
  let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - c.q i| < rq}
  let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - c.p i| < rp}
  let f : GKEK.Pos d × GKEK.Pos d → GKEK.Phase d := fun x => GKEK.Phase.mk x.1 x.2
  have hf : MeasurePreserving f (volume : Measure (GKEK.Pos d × GKEK.Pos d)) volume := by
    simpa [f, GKEK.Phase.mk] using
      (WithLp.volume_preserving_toLp (GKEK.Pos d) (GKEK.Pos d))
  have hpre : f ⁻¹' GKEK.Internal.Wells.phaseProductCube c rq rp = Qq ×ˢ Qp := by
    ext x
    simp [f, Qq, Qp, GKEK.Internal.Wells.phaseProductCube,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hcubeMeas : MeasurableSet (GKEK.Internal.Wells.phaseProductCube c rq rp) :=
    (kineticCsFiniteChainsCubeOpen c rq rp).measurableSet
  calc
    volume (GKEK.Internal.Wells.phaseProductCube c rq rp) = volume (Qq ×ˢ Qp) := by
      simpa [hpre] using (hf.measure_preimage hcubeMeas.nullMeasurableSet).symm
    _ = volume Qq * volume Qp := Measure.prod_prod Qq Qp
    _ = ENNReal.ofReal (2 * rq) ^ d * ENNReal.ofReal (2 * rp) ^ d := by
      rw [kineticCsFiniteChainsPositionVolume c.q rq,
        kineticCsFiniteChainsPositionVolume c.p rp]

private theorem kineticCsFiniteChainsOverlapLowerBound {d : ℕ} (c₁ c₂ : GKEK.Phase d)
    (r : ℝ) (hr : 0 < r)
    (hq : ∀ i : Fin d, |c₁.q i - c₂.q i| ≤ r)
    (hp : ∀ i : Fin d, |c₁.p i - c₂.p i| ≤ r) :
    ENNReal.ofReal (2 * r) ^ d * ENNReal.ofReal (2 * r) ^ d ≤
      volume (GKEK.Internal.Wells.phaseProductCube c₁ (2 * r) (2 * r) ∩
        GKEK.Internal.Wells.phaseProductCube c₂ (2 * r) (2 * r)) := by
  let m : GKEK.Phase d :=
    GKEK.Phase.mk ((1 / 2 : ℝ) • (c₁.q + c₂.q)) ((1 / 2 : ℝ) • (c₁.p + c₂.p))
  have htriangle {a b c : ℝ} (hab : |a - b| < r) (hbc : |b - c| ≤ r / 2) :
      |a - c| < 2 * r := by
    calc
      |a - c| = |(a - b) + (b - c)| := by congr 1; ring
      _ ≤ |a - b| + |b - c| := abs_add_le _ _
      _ < r + r / 2 := add_lt_add_of_lt_of_le hab hbc
      _ < 2 * r := by nlinarith
  have hsub : GKEK.Internal.Wells.phaseProductCube m r r ⊆
      GKEK.Internal.Wells.phaseProductCube c₁ (2 * r) (2 * r) ∩
        GKEK.Internal.Wells.phaseProductCube c₂ (2 * r) (2 * r) := by
    intro x hx
    rw [GKEK.Internal.Wells.mem_phaseProductCube] at hx
    change x ∈ GKEK.Internal.Wells.phaseProductCube c₁ (2 * r) (2 * r) ∧
      x ∈ GKEK.Internal.Wells.phaseProductCube c₂ (2 * r) (2 * r)
    rcases hx with ⟨hxq, hxp⟩
    refine ⟨?_, ?_⟩
    · rw [GKEK.Internal.Wells.mem_phaseProductCube]
      constructor
      · intro i
        have hm : |m.q i - c₁.q i| ≤ r / 2 := by
          have hm' : m.q i - c₁.q i = (c₂.q i - c₁.q i) / 2 := by
            simp [m, GKEK.Phase.q, GKEK.Phase.mk]
            ring
          rw [hm', abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact (div_le_div_of_nonneg_right (by simpa [abs_sub_comm] using hq i)
            (by norm_num : (0 : ℝ) ≤ 2))
        exact htriangle (hxq i) hm
      · intro i
        have hm : |m.p i - c₁.p i| ≤ r / 2 := by
          have hm' : m.p i - c₁.p i = (c₂.p i - c₁.p i) / 2 := by
            simp [m, GKEK.Phase.p, GKEK.Phase.mk]
            ring
          rw [hm', abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact (div_le_div_of_nonneg_right (by simpa [abs_sub_comm] using hp i)
            (by norm_num : (0 : ℝ) ≤ 2))
        exact htriangle (hxp i) hm
    · rw [GKEK.Internal.Wells.mem_phaseProductCube]
      constructor
      · intro i
        have hm : |m.q i - c₂.q i| ≤ r / 2 := by
          have hm' : m.q i - c₂.q i = (c₁.q i - c₂.q i) / 2 := by
            simp [m, GKEK.Phase.q, GKEK.Phase.mk]
            ring
          rw [hm', abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact (div_le_div_of_nonneg_right (by simpa using hq i)
            (by norm_num : (0 : ℝ) ≤ 2))
        exact htriangle (hxq i) hm
      · intro i
        have hm : |m.p i - c₂.p i| ≤ r / 2 := by
          have hm' : m.p i - c₂.p i = (c₁.p i - c₂.p i) / 2 := by
            simp [m, GKEK.Phase.p, GKEK.Phase.mk]
            ring
          rw [hm', abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact (div_le_div_of_nonneg_right (by simpa using hp i)
            (by norm_num : (0 : ℝ) ≤ 2))
        exact htriangle (hxp i) hm
  calc
    ENNReal.ofReal (2 * r) ^ d * ENNReal.ofReal (2 * r) ^ d =
        volume (GKEK.Internal.Wells.phaseProductCube m r r) := by
          symm
          exact kineticCsFiniteChainsCubeVolume m r r
    _ ≤ volume (GKEK.Internal.Wells.phaseProductCube c₁ (2 * r) (2 * r) ∩
        GKEK.Internal.Wells.phaseProductCube c₂ (2 * r) (2 * r)) := measure_mono hsub

private theorem kineticCsFiniteChainsSmallCubeHitOverlap {d : ℕ}
    (c₁ c₂ : GKEK.Phase d) (ρ : ℝ) (hρ : 0 < ρ)
    (hinter : (GKEK.Internal.Wells.phaseProductCube c₁ ρ ρ ∩
      GKEK.Internal.Wells.phaseProductCube c₂ ρ ρ).Nonempty) :
    ENNReal.ofReal (2 * (2 * ρ)) ^ d * ENNReal.ofReal (2 * (2 * ρ)) ^ d ≤
      volume (GKEK.Internal.Wells.phaseProductCube c₁ (2 * (2 * ρ)) (2 * (2 * ρ)) ∩
        GKEK.Internal.Wells.phaseProductCube c₂ (2 * (2 * ρ)) (2 * (2 * ρ))) := by
  obtain ⟨x, hx⟩ := hinter
  rcases hx with ⟨hx₁, hx₂⟩
  rw [GKEK.Internal.Wells.mem_phaseProductCube] at hx₁ hx₂
  have hq : ∀ i : Fin d, |c₁.q i - c₂.q i| ≤ 2 * ρ := by
    intro i
    have ha : |x.q i - c₁.q i| < ρ := hx₁.1 i
    have hb : |x.q i - c₂.q i| < ρ := hx₂.1 i
    have h := abs_add_le (c₁.q i - x.q i) (x.q i - c₂.q i)
    have ha' : |c₁.q i - x.q i| < ρ := by simpa [abs_sub_comm] using ha
    calc
      |c₁.q i - c₂.q i| = |(c₁.q i - x.q i) + (x.q i - c₂.q i)| := by
        congr 1
        ring
      _ ≤ |c₁.q i - x.q i| + |x.q i - c₂.q i| := h
      _ ≤ 2 * ρ := by linarith [ha', hb]
  have hp : ∀ i : Fin d, |c₁.p i - c₂.p i| ≤ 2 * ρ := by
    intro i
    have ha : |x.p i - c₁.p i| < ρ := hx₁.2 i
    have hb : |x.p i - c₂.p i| < ρ := hx₂.2 i
    have h := abs_add_le (c₁.p i - x.p i) (x.p i - c₂.p i)
    have ha' : |c₁.p i - x.p i| < ρ := by simpa [abs_sub_comm] using ha
    calc
      |c₁.p i - c₂.p i| = |(c₁.p i - x.p i) + (x.p i - c₂.p i)| := by
        congr 1
        ring
      _ ≤ |c₁.p i - x.p i| + |x.p i - c₂.p i| := h
      _ ≤ 2 * ρ := by linarith [ha', hb]
  exact kineticCsFiniteChainsOverlapLowerBound c₁ c₂ (2 * ρ) (by positivity) hq hp

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
/-- The exterior cube chains step in the proof of Lemma (cp:lem:kinetic-cs-access). Every cube in
the anchored finite cover can be joined to the anchor by a bounded chain whose consecutive enlarged
cubes have a uniform overlap. -/
theorem kineticCsExteriorFiniteChains {d : ℕ} (S : Set (GKEK.Phase d))
    (hS : IsPreconnected S) (ρ : ℝ) (hρ : 0 < ρ)
    (F : Finset (GKEK.Phase d × ℝ × ℝ))
    (hF : ∀ a ∈ F, a.2.1 = 2 * ρ ∧ a.2.2 = 2 * ρ ∧
      (S ∩ GKEK.Internal.Wells.phaseProductCube a.1 ρ ρ).Nonempty)
    (hCover : ∀ x ∈ S, ∃ a ∈ F, x ∈ GKEK.Internal.Wells.phaseProductCube a.1 ρ ρ)
    (x₀ : GKEK.Phase d) (hx₀ : x₀ ∈ S) :
    let anchor : GKEK.Phase d × ℝ × ℝ := (x₀, (2 * ρ, 2 * ρ))
    letI instDiffusiveExteriorCubeChainsDecidableEq :
      DecidableEq (GKEK.Phase d × ℝ × ℝ) := Classical.decEq _
    let C := insert anchor F
    ∀ a ∈ C, ∃ m : ℕ, m ≤ F.card + 1 ∧
      ∃ chain : Fin (m + 1) → GKEK.Phase d × ℝ × ℝ,
        chain 0 = anchor ∧ chain ⟨m, Nat.lt_succ_self m⟩ = a ∧
        (∀ i : Fin (m + 1), chain i ∈ C) ∧
        ∀ i : Fin m,
          ENNReal.ofReal (2 * (2 * ρ)) ^ d * ENNReal.ofReal (2 * (2 * ρ)) ^ d ≤
            volume (GKEK.Internal.Wells.phaseProductCube (chain i.castSucc).1
                (2 * (chain i.castSucc).2.1) (2 * (chain i.castSucc).2.2) ∩
              GKEK.Internal.Wells.phaseProductCube (chain i.succ).1
                (2 * (chain i.succ).2.1) (2 * (chain i.succ).2.2)) := by
  dsimp only
  letI instDiffusiveExteriorFiniteChainsDecidableEq :
    DecidableEq (GKEK.Phase d × ℝ × ℝ) := Classical.decEq _
  let anchor : GKEK.Phase d × ℝ × ℝ := (x₀, (2 * ρ, 2 * ρ))
  let C : Finset (GKEK.Phase d × ℝ × ℝ) := insert anchor F
  let α := {c // c ∈ C}
  letI instDiffusiveExteriorFiniteChainsSubtypeFintype : Fintype α :=
    Fintype.ofFinset C (fun _ => Iff.rfl)
  let cube : α → Set (GKEK.Phase d) := fun c =>
    GKEK.Internal.Wells.phaseProductCube c.1.1 ρ ρ
  have hRad : ∀ c : GKEK.Phase d × ℝ × ℝ, c ∈ C →
      c.2.1 = 2 * ρ ∧ c.2.2 = 2 * ρ := by
    intro c hc
    rcases Finset.mem_insert.mp (show c ∈ insert anchor F from hc) with hca | hcf
    · have hc' : c = anchor := hca
      subst c
      exact ⟨rfl, rfl⟩
    · exact ⟨(hF c hcf).1, (hF c hcf).2.1⟩
  have hQpre : ∀ i : α, IsPreconnected (cube i) := by
    intro i
    exact kineticCsFiniteChainsCubePreconnected i.1.1 hρ hρ
  have hopen : ∀ i : α, IsOpen (cube i) := by
    intro i
    exact kineticCsFiniteChainsCubeOpen i.1.1 ρ ρ
  have hhit : ∀ i : α, (S ∩ cube i).Nonempty := by
    intro i
    rcases Finset.mem_insert.mp (show i.1 ∈ insert anchor F from i.2) with hia | hif
    · have hia' : i.1 = anchor := hia
      refine ⟨x₀, hx₀, ?_⟩
      change x₀ ∈ GKEK.Internal.Wells.phaseProductCube i.1.1 ρ ρ
      rw [hia']
      change x₀ ∈ GKEK.Internal.Wells.phaseProductCube x₀ ρ ρ
      rw [GKEK.Internal.Wells.mem_phaseProductCube]
      exact ⟨fun _ => by simpa using hρ, fun _ => by simpa using hρ⟩
    · obtain ⟨x, hxS, hxQ⟩ := (hF i.1 hif).2.2
      exact ⟨x, hxS, by simpa [cube] using hxQ⟩
  have hcover : S ⊆ ⋃ i : α, cube i := by
    intro x hx
    obtain ⟨c, hcF, hxc⟩ := hCover x hx
    exact Set.mem_iUnion.2 ⟨⟨c, Finset.mem_insert_of_mem hcF⟩,
      by simpa [cube] using hxc⟩
  have hanchorCube : (cube ⟨anchor, Finset.mem_insert_self anchor F⟩).Nonempty := by
    refine ⟨x₀, ?_⟩
    change x₀ ∈ GKEK.Internal.Wells.phaseProductCube x₀ ρ ρ
    rw [GKEK.Internal.Wells.mem_phaseProductCube]
    exact ⟨fun _ => by simpa using hρ, fun _ => by simpa using hρ⟩
  intro a ha
  let i₀ : α := ⟨anchor, Finset.mem_insert_self anchor F⟩
  let ia : α := ⟨a, ha⟩
  have htargetCube : (cube ia).Nonempty := by
    obtain ⟨x, _hxS, hxQ⟩ := hhit ia
    exact ⟨x, hxQ⟩
  obtain ⟨m, hm, chain, hstart, hfinish, hstep⟩ :=
    kineticCsFiniteChainsConnectedCoverFiniteChain S cube hS hQpre hopen hcover hhit
      i₀ ia hanchorCube htargetCube
  have hcard : Fintype.card α ≤ F.card + 1 := by
    calc
      Fintype.card α = C.card := by rw [Fintype.card_coe]
      _ = (insert anchor F).card := rfl
      _ ≤ F.card + 1 := Finset.card_insert_le _ _
  have hm' : m ≤ F.card + 1 := hm.trans hcard
  let chain' : Fin (m + 1) → GKEK.Phase d × ℝ × ℝ := fun i => (chain i).1
  have hstart' : chain' 0 = anchor := congrArg Subtype.val hstart
  have hfinish' : chain' ⟨m, Nat.lt_succ_self m⟩ = a := congrArg Subtype.val hfinish
  refine ⟨m, hm', chain', hstart', hfinish', ?_, ?_⟩
  · intro i
    change chain' i ∈ C
    exact (chain i).2
  · intro i
    have hsmall : (GKEK.Internal.Wells.phaseProductCube
        (chain i.castSucc).1.1 ρ ρ ∩
        GKEK.Internal.Wells.phaseProductCube (chain i.succ).1.1 ρ ρ).Nonempty :=
      hstep i
    have hvol := kineticCsFiniteChainsSmallCubeHitOverlap
      (chain i.castSucc).1.1 (chain i.succ).1.1 ρ hρ hsmall
    have hrad₁ := hRad (chain i.castSucc).1 (chain i.castSucc).2
    have hrad₂ := hRad (chain i.succ).1 (chain i.succ).2
    simpa [chain', hrad₁.1, hrad₁.2, hrad₂.1, hrad₂.2] using hvol

end GKEK.Internal.Diffusive

end
