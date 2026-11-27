/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrLemEnlarge
import Mathlib.Order.Zorn
import Mathlib.Topology.Bases

/-!
# Selection of disjoint covering cylinders
-/

@[expose] public section

namespace GKEK.Internal.Regularity

open Set Filter

private theorem coveringCylinder_center_mem {d : ℕ} (s : ℝ) (hs : 0 < s)
    (z : ℝ × GKEK.Phase d) : z ∈ coveringCylinder s hs z := by
  simp only [coveringCylinder, GKEK.kineticCylinder, GKEK.kolmogorovMul,
    GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_fst,
    WithLp.ofLp_snd, WithLp.ofLp_toLp, Set.mem_ofPred_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [sq_pos_of_pos hs]
  · nlinarith [sq_pos_of_pos hs]
  · have hcancel :
        WithLp.fst z.2 - (WithLp.fst z.2 + (2 * s ^ 2) • WithLp.snd z.2) -
            (z.1 - (z.1 + 2 * s ^ 2)) • WithLp.snd z.2 = 0 := by
      module
    simp only [add_zero]
    rw [hcancel]
    simpa using (show 0 < (2 * s) ^ 3 by positivity)
  · simp [hs]

private theorem kineticOpenCylinder_isOpen {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    IsOpen (GKEK.kineticOpenCylinder r hr z₀) := by
  have htime₁ : IsOpen {z : ℝ × GKEK.Phase d | z₀.1 - r ^ 2 < z.1} :=
    isOpen_lt continuous_const continuous_fst
  have htime₂ : IsOpen {z : ℝ × GKEK.Phase d | z.1 < z₀.1} :=
    isOpen_lt continuous_fst continuous_const
  have hq : Continuous fun z : ℝ × GKEK.Phase d => z.2.q := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.fst z.2)
    exact (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hp : Continuous fun z : ℝ × GKEK.Phase d => z.2.p := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.snd z.2)
    exact (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hposVec : Continuous fun z : ℝ × GKEK.Phase d =>
      z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p := by fun_prop
  have hpos : Continuous fun z : ℝ × GKEK.Phase d =>
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ := continuous_norm.comp hposVec
  have hvelVec : Continuous fun z : ℝ × GKEK.Phase d => z.2.p - z₀.2.p := by fun_prop
  have hvel : Continuous fun z : ℝ × GKEK.Phase d => ‖z.2.p - z₀.2.p‖ :=
    continuous_norm.comp hvelVec
  have hposOpen : IsOpen {z : ℝ × GKEK.Phase d |
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3} :=
    isOpen_lt hpos continuous_const
  have hvelOpen : IsOpen {z : ℝ × GKEK.Phase d |
      ‖z.2.p - z₀.2.p‖ < r} := isOpen_lt hvel continuous_const
  change IsOpen ({z : ℝ × GKEK.Phase d | z₀.1 - r ^ 2 < z.1} ∩
    ({z : ℝ × GKEK.Phase d | z.1 < z₀.1} ∩
      ({z : ℝ × GKEK.Phase d | ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3} ∩
        {z : ℝ × GKEK.Phase d | ‖z.2.p - z₀.2.p‖ < r})))
  exact htime₁.inter (htime₂.inter (hposOpen.inter hvelOpen))

private theorem coveringCylinder_nonempty_interior {d : ℕ} (s : ℝ) (hs : 0 < s)
    (z : ℝ × GKEK.Phase d) :
    (interior (coveringCylinder s hs z)).Nonempty := by
  let c := GKEK.kolmogorovMul z (2 * s ^ 2, GKEK.Phase.mk 0 0)
  let O := GKEK.kineticOpenCylinder (2 * s) (by positivity) c
  have hOopen : IsOpen O := by
    dsimp [O]
    exact kineticOpenCylinder_isOpen (2 * s) (by positivity) c
  have hOsub : O ⊆ coveringCylinder s hs z := by
    intro x hx
    exact ⟨hx.1, hx.2.1.le, hx.2.2.1, hx.2.2.2⟩
  have hzO : z ∈ O := by
    simp only [O, GKEK.kineticOpenCylinder, c, GKEK.kolmogorovMul,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_fst,
      WithLp.ofLp_snd, WithLp.ofLp_toLp, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith [sq_pos_of_pos hs]
    · nlinarith [sq_pos_of_pos hs]
    · have hcancel :
          WithLp.fst z.2 - (WithLp.fst z.2 + (2 * s ^ 2) • WithLp.snd z.2) -
              (z.1 - (z.1 + 2 * s ^ 2)) • WithLp.snd z.2 = 0 := by
        module
      simp only [add_zero]
      rw [hcancel]
      simpa using (show 0 < (2 * s) ^ 3 by positivity)
    · simp [hs]
  have hzInterior : z ∈ interior O :=
    mem_interior_iff_mem_nhds.mpr (hOopen.mem_nhds hzO)
  exact ⟨z, interior_mono hOsub hzInterior⟩

private theorem exists_maximal_compatible {α ι : Type*} (C : ι → Set α)
    (candidate forbidden : Set ι) (hne : ∀ i ∈ candidate, (C i).Nonempty) :
    ∃ J : Set ι, J ⊆ candidate ∧ J.PairwiseDisjoint C ∧
      (∀ i ∈ J, ∀ p ∈ forbidden, Disjoint (C i) (C p)) ∧
      ∀ i ∈ candidate, (∀ p ∈ forbidden, Disjoint (C i) (C p)) →
        ∃ j ∈ J, ¬ Disjoint (C i) (C j) := by
  let Good : Set (Set ι) := {J | J ⊆ candidate ∧ J.PairwiseDisjoint C ∧
    ∀ i ∈ J, ∀ p ∈ forbidden, Disjoint (C i) (C p)}
  have hchainBound : ∀ c ⊆ Good, IsChain (· ⊆ ·) c →
      ∃ ub ∈ Good, ∀ A ∈ c, A ⊆ ub := by
    intro c hc hchain
    refine ⟨⋃₀ c, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro i hi
        obtain ⟨A, hAc, hiA⟩ := mem_sUnion.mp hi
        exact (hc hAc).1 hiA
      · intro i hi j hj hij
        obtain ⟨A, hAc, hiA⟩ := mem_sUnion.mp hi
        obtain ⟨B, hBc, hjB⟩ := mem_sUnion.mp hj
        by_cases hABeq : A = B
        · subst B
          exact (hc hAc).2.1 hiA hjB hij
        · rcases hchain hAc hBc hABeq with hAB | hBA
          · exact (hc hBc).2.1 (hAB hiA) hjB hij
          · exact (hc hAc).2.1 hiA (hBA hjB) hij
      · intro i hi p hp
        obtain ⟨A, hAc, hiA⟩ := mem_sUnion.mp hi
        exact (hc hAc).2.2 i hiA p hp
    · intro A hAc
      exact subset_sUnion_of_mem hAc
  obtain ⟨J, hJ, hJmax⟩ := zorn_subset Good hchainBound
  refine ⟨J, hJ.1, hJ.2.1, hJ.2.2, ?_⟩
  intro i hi hcompat
  by_contra hno
  have hself : ¬ Disjoint (C i) (C i) := by
    obtain ⟨x, hx⟩ := hne i hi
    exact not_disjoint_iff.mpr ⟨x, hx, hx⟩
  by_cases hiJ : i ∈ J
  · exact hno ⟨i, hiJ, hself⟩
  · have hInsert : insert i J ∈ Good := by
      refine ⟨?_, ?_, ?_⟩
      · intro a ha
        rcases mem_insert_iff.mp ha with rfl | haJ
        · exact hi
        · exact hJ.1 haJ
      · intro a ha b hb hab
        rcases mem_insert_iff.mp ha with rfl | haJ
        · rcases mem_insert_iff.mp hb with rfl | hbJ
          · exact (hab rfl).elim
          · by_contra hdisj
            exact hno ⟨b, hbJ, hdisj⟩
        · rcases mem_insert_iff.mp hb with rfl | hbJ
          · exact Disjoint.symm (by
              by_contra hdisj
              exact hno ⟨a, haJ, hdisj⟩)
          · exact hJ.2.1 haJ hbJ hab
      · intro a ha p hp
        rcases mem_insert_iff.mp ha with rfl | haJ
        · exact hcompat p hp
        · exact hJ.2.2 a haJ p hp
    have hsubset : J ⊆ insert i J := by
      intro j hj
      exact subset_insert _ _ hj
    have hmaxSubset : insert i J ⊆ J := hJmax hInsert hsubset
    exact hiJ (hmaxSubset (by simp))

private theorem exists_dyadicLevel (M s : ℝ) (hs : 0 < s)
    (hsM : s ≤ M) :
    ∃ k : ℕ, M / (2 : ℝ) ^ (k + 1) < s ∧ s ≤ M / (2 : ℝ) ^ k := by
  have hpow0 : Filter.Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have hpow : Filter.Tendsto (fun k : ℕ => (2 : ℝ) ^ (k + 1)) atTop atTop := by
    simpa only [pow_succ, mul_comm] using
      (Filter.Tendsto.const_mul_atTop (show 0 < (2 : ℝ) by norm_num) hpow0)
  have hlarge : ∀ᶠ k : ℕ in atTop, M < s * (2 : ℝ) ^ (k + 1) :=
    (Filter.Tendsto.const_mul_atTop hs hpow).eventually_gt_atTop M
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.1 hlarge
  let P : ℕ → Prop := fun k => M / (2 : ℝ) ^ (k + 1) < s
  have hPk₀ : P k₀ := by
    dsimp [P]
    rw [div_lt_iff₀ (by positivity : 0 < (2 : ℝ) ^ (k₀ + 1))]
    exact hk₀ k₀ le_rfl
  let hEx : ∃ k, P k := ⟨k₀, hPk₀⟩
  let k := Nat.find hEx
  have hPk : P k := Nat.find_spec hEx
  refine ⟨k, hPk, ?_⟩
  by_cases hk : k = 0
  · rw [hk]
    simpa using hsM
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hnot : ¬ P (k - 1) := by
      intro hp
      have hmin : k ≤ k - 1 := Nat.find_min' hEx hp
      omega
    have hnot' : ¬ M / (2 : ℝ) ^ k < s := by
      simpa [P, Nat.sub_add_cancel hkpos] using hnot
    exact le_of_not_gt hnot'

private noncomputable def compatibleSelection {α ι : Type*} (C : ι → Set α)
    (candidate forbidden : Set ι) (hne : ∀ i ∈ candidate, (C i).Nonempty) : Set ι :=
  Classical.choose (exists_maximal_compatible C candidate forbidden hne)

private theorem compatibleSelection_spec {α ι : Type*} (C : ι → Set α)
    (candidate forbidden : Set ι) (hne : ∀ i ∈ candidate, (C i).Nonempty) :
    compatibleSelection C candidate forbidden hne ⊆ candidate ∧
      (compatibleSelection C candidate forbidden hne).PairwiseDisjoint C ∧
      (∀ i ∈ compatibleSelection C candidate forbidden hne,
        ∀ p ∈ forbidden, Disjoint (C i) (C p)) ∧
      ∀ i ∈ candidate, (∀ p ∈ forbidden, Disjoint (C i) (C p)) →
        ∃ j ∈ compatibleSelection C candidate forbidden hne,
          ¬ Disjoint (C i) (C j) :=
  Classical.choose_spec (exists_maximal_compatible C candidate forbidden hne)

private def dyadicBucket {ι : Type*} (M : ℝ) (s : ι → ℝ) (k : ℕ) : Set ι :=
  {i | M / (2 : ℝ) ^ (k + 1) < s i ∧ s i ≤ M / (2 : ℝ) ^ k}

private noncomputable def selectedStages {d : ℕ} {ι : Type*}
    (z : ι → ℝ × GKEK.Phase d) (s : ι → ℝ) (hs : ∀ i, 0 < s i)
    (M : ℝ) (hM : 0 < M) (hsM : ∀ i, s i ≤ M) : ℕ → Set ι
  | 0 => ∅
  | k + 1 =>
      let C := fun i => coveringCylinder (s i) (hs i) (z i)
      selectedStages z s hs M hM hsM k ∪
        compatibleSelection C (dyadicBucket M s k)
          (selectedStages z s hs M hM hsM k)
          (fun i _ => ⟨z i, coveringCylinder_center_mem (s i) (hs i) (z i)⟩)

private theorem selectedStages_pairwise {d : ℕ} {ι : Type*}
    (z : ι → ℝ × GKEK.Phase d) (s : ι → ℝ) (hs : ∀ i, 0 < s i)
    (M : ℝ) (hM : 0 < M) (hsM : ∀ i, s i ≤ M) :
    ∀ k, (selectedStages z s hs M hM hsM k).PairwiseDisjoint
      (fun i => coveringCylinder (s i) (hs i) (z i)) := by
  intro k
  induction k with
  | zero => simp [selectedStages]
  | succ k ih =>
      let C := fun i => coveringCylinder (s i) (hs i) (z i)
      let candidate := dyadicBucket M s k
      let prev := selectedStages z s hs M hM hsM k
      let step := compatibleSelection C candidate prev
        (fun i _ => ⟨z i, coveringCylinder_center_mem (s i) (hs i) (z i)⟩)
      have hspec := compatibleSelection_spec C candidate prev
        (fun i _ => ⟨z i, coveringCylinder_center_mem (s i) (hs i) (z i)⟩)
      change (prev ∪ step).PairwiseDisjoint C
      intro i hi j hj hij
      rw [Set.mem_union] at hi
      rw [Set.mem_union] at hj
      rcases hi with hiPrev | hiStep
      · rcases hj with hjPrev | hjStep
        · exact ih hiPrev hjPrev hij
        · exact Disjoint.symm (hspec.2.2.1 j hjStep i hiPrev)
      · rcases hj with hjPrev | hjStep
        · exact hspec.2.2.1 i hiStep j hjPrev
        · exact hspec.2.1 hiStep hjStep hij

private theorem selectedStages_mono {d : ℕ} {ι : Type*}
    (z : ι → ℝ × GKEK.Phase d) (s : ι → ℝ) (hs : ∀ i, 0 < s i)
    (M : ℝ) (hM : 0 < M) (hsM : ∀ i, s i ≤ M) :
    Monotone (selectedStages z s hs M hM hsM) := by
  intro k l hkl
  induction l generalizing k with
  | zero =>
      have : k = 0 := by omega
      subst k
      exact Set.Subset.rfl
  | succ l ih =>
      by_cases hk : k ≤ l
      · exact (ih hk).trans (by
          change selectedStages z s hs M hM hsM l ⊆
            selectedStages z s hs M hM hsM l ∪ _
          exact subset_union_left)
      · have heq : k = l + 1 := by omega
        subst k
        exact Set.Subset.rfl

private theorem selectedStages_lower_bound {d : ℕ} {ι : Type*}
    (z : ι → ℝ × GKEK.Phase d) (s : ι → ℝ) (hs : ∀ i, 0 < s i)
    (M : ℝ) (hM : 0 < M) (hsM : ∀ i, s i ≤ M) :
    ∀ k i, i ∈ selectedStages z s hs M hM hsM k → M / (2 : ℝ) ^ k < s i := by
  intro k
  induction k with
  | zero =>
      intro i hi
      have hfalse : False := by simp [selectedStages] at hi
      exact hfalse.elim
  | succ k ih =>
      intro i hi
      change i ∈ selectedStages z s hs M hM hsM k ∪ _ at hi
      rw [Set.mem_union] at hi
      rcases hi with hiPrev | hiNew
      · have hfrac : M / (2 : ℝ) ^ (k + 1) ≤ M / (2 : ℝ) ^ k := by
          apply div_le_div_of_nonneg_left hM.le (by positivity)
          rw [pow_succ]
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
        exact hfrac.trans_lt (ih i hiPrev)
      · have hspec := compatibleSelection_spec
          (fun j => coveringCylinder (s j) (hs j) (z j))
          (dyadicBucket M s k) (selectedStages z s hs M hM hsM k)
          (fun j hj => ⟨z j, coveringCylinder_center_mem (s j) (hs j) (z j)⟩)
        have hiBucket : i ∈ dyadicBucket M s k := hspec.1 hiNew
        exact hiBucket.1

private theorem selectedStages_cover {d : ℕ} {ι : Type*}
    (z : ι → ℝ × GKEK.Phase d) (s : ι → ℝ) (hs : ∀ i, 0 < s i)
    (M : ℝ) (hM : 0 < M) (hsM : ∀ i, s i ≤ M) :
    ∀ i, ∃ j ∈ ⋃ k, selectedStages z s hs M hM hsM k,
      (coveringCylinder (s i) (hs i) (z i) ∩
        coveringCylinder (s j) (hs j) (z j)).Nonempty ∧ s i ≤ 2 * s j := by
  intro i
  let C := fun j => coveringCylinder (s j) (hs j) (z j)
  obtain ⟨k, hikLo, hikHi⟩ := exists_dyadicLevel M (s i) (hs i) (hsM i)
  by_cases hprev : ∃ j ∈ selectedStages z s hs M hM hsM k,
      ¬ Disjoint (C i) (C j)
  · obtain ⟨j, hj, hnot⟩ := hprev
    have hscale : s i ≤ 2 * s j := by
      have hjlo := selectedStages_lower_bound z s hs M hM hsM k j hj
      have : s i < s j := lt_of_le_of_lt hikHi hjlo
      linarith [hs j]
    exact ⟨j, Set.mem_iUnion.mpr ⟨k, hj⟩,
      not_disjoint_iff.mp hnot, hscale⟩
  · have hcompat : ∀ p ∈ selectedStages z s hs M hM hsM k,
        Disjoint (C i) (C p) := by
      intro p hp
      by_contra hnot
      exact hprev ⟨p, hp, hnot⟩
    have hiBucket : i ∈ dyadicBucket M s k := ⟨hikLo, hikHi⟩
    have hspec := compatibleSelection_spec C (dyadicBucket M s k)
      (selectedStages z s hs M hM hsM k)
      (fun j _ => ⟨z j, coveringCylinder_center_mem (s j) (hs j) (z j)⟩)
    obtain ⟨j, hj, hnot⟩ := hspec.2.2.2 i hiBucket hcompat
    have hjNext : j ∈ selectedStages z s hs M hM hsM (k + 1) := by
      change j ∈ selectedStages z s hs M hM hsM k ∪ _
      exact Set.mem_union_right _ hj
    have hjBucket : j ∈ dyadicBucket M s k := hspec.1 hj
    have hscalePower : M / (2 : ℝ) ^ k =
        2 * (M / (2 : ℝ) ^ (k + 1)) := by
      rw [pow_succ]
      field_simp
    have hscale : s i ≤ 2 * s j := by
      calc
        s i ≤ 2 * (M / (2 : ℝ) ^ (k + 1)) := by
          rw [← hscalePower]
          exact hikHi
        _ ≤ 2 * s j := by nlinarith [hjBucket.1]
    refine ⟨j, Set.mem_iUnion.mpr ⟨k + 1, hjNext⟩,
      not_disjoint_iff.mp hnot, hscale⟩

/-- The greedy disjoint selection of kinetic cylinders: from a bounded family of centered covering
cylinders, selects a countable pairwise disjoint subfamily whose fivefold enlargements cover the
family (the kinetic Vitali selection and differentiation lemma). -/
theorem kineticVitaliSelection {d : ℕ} {ι : Type*}
    (z : ι → ℝ × GKEK.Phase d) (s : ι → ℝ) (hs : ∀ i, 0 < s i)
    (_hz : Bornology.IsBounded (Set.range z)) (hsBound : BddAbove (Set.range s)) :
    ∃ J : Set ι, J.Countable ∧
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j →
        Disjoint (coveringCylinder (s i) (hs i) (z i))
          (coveringCylinder (s j) (hs j) (z j))) ∧
      ∀ i, ∃ j ∈ J,
        coveringCylinder (s i) (hs i) (z i) ⊆
          coveringCylinder (5 * s j) (by have hj := hs j; positivity) (z j) := by
  obtain ⟨B, hB⟩ := hsBound
  let M := max B 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hsM : ∀ i, s i ≤ M := by
    intro i
    have hsi : s i ≤ B := hB (Set.mem_range_self i)
    dsimp [M]
    exact le_trans hsi (le_max_left _ _)
  let J : Set ι := ⋃ k, selectedStages z s hs M hM hsM k
  have hpair : J.PairwiseDisjoint (fun i => coveringCylinder (s i) (hs i) (z i)) := by
    intro i hi j hj hij
    change i ∈ ⋃ k, selectedStages z s hs M hM hsM k at hi
    change j ∈ ⋃ k, selectedStages z s hs M hM hsM k at hj
    rw [Set.mem_iUnion] at hi
    rw [Set.mem_iUnion] at hj
    obtain ⟨ki, hik⟩ := hi
    obtain ⟨kj, hkj⟩ := hj
    let k := max ki kj
    have hik' : ki ≤ k := le_max_left _ _
    have hkj' : kj ≤ k := le_max_right _ _
    have hmono := selectedStages_mono z s hs M hM hsM
    have hi' : i ∈ selectedStages z s hs M hM hsM k := hmono hik' hik
    have hj' : j ∈ selectedStages z s hs M hM hsM k := hmono hkj' hkj
    exact selectedStages_pairwise z s hs M hM hsM k hi' hj' hij
  have hcount : J.Countable := by
    apply Set.PairwiseDisjoint.countable_of_nonempty_interior hpair
    intro i _
    exact coveringCylinder_nonempty_interior (s i) (hs i) (z i)
  refine ⟨J, hcount, ?_, ?_⟩
  · intro i hi j hj hij
    exact hpair hi hj hij
  · intro i
    obtain ⟨j, hj, hint, hscale⟩ := selectedStages_cover z s hs M hM hsM i
    refine ⟨j, hj, ?_⟩
    exact enlargeCoveringCylinders (z i) (z j) (s i) (s j) (hs i) (hs j)
      hint hscale

end GKEK.Internal.Regularity

end
