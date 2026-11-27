/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.LemSeparatorOpenComponents
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Basic
import TauCeti.Topology.Continuum

/-!
# Closed sublevel components from nested open components
-/

@[expose] public noncomputable section

namespace GKEK.Internal.Wells

open Set
open scoped Topology

private theorem separator_closed_component_subset {d : ℕ}
    (H : ContinuousMap (GKEK.Phase d) ℝ) (t : ℝ) (x₀ : GKEK.Phase d) :
    closure (connectedComponentIn {y | H y < t} x₀) ⊆ {y | H y ≤ t} := by
  apply closure_minimal
  · intro y hy
    have hy' := connectedComponentIn_subset {y | H y < t} x₀ hy
    change H y < t at hy'
    exact le_of_lt hy'
  · exact isClosed_le H.continuous continuous_const

/-- Nested open-component closures recover the two closed-sublevel components (the closed components
step in the proof of Lemma (lem:separator). -/
theorem separator_closed_components {d : ℕ} (H : ContinuousMap (GKEK.Phase d) ℝ)
    (hsublevels_compact : ∀ t : ℝ, IsCompact {x : GKEK.Phase d | H x ≤ t})
    (x_a x_b : GKEK.Phase d) (hxab : x_a ≠ x_b)
    (hminima : ∀ x, IsLocalMin H x → x = x_a ∨ x = x_b)
    (hxa_strict : ∃ r : ℝ, 0 < r ∧ ∀ x, dist x x_a < r → x ≠ x_a → H x_a < H x)
    (hxb_strict : ∃ r : ℝ, 0 < r ∧ ∀ x, dist x x_b < r → x ≠ x_b → H x_b < H x)
    (lam : ℝ)
    (hlam : max (H x_a) (H x_b) < lam ∧
      lam < GKEK.Internal.Wells.phaseCommunicationHeight H x_a x_b) :
    ∃ c : ℝ, lam < c ∧ c < GKEK.Internal.Wells.phaseCommunicationHeight H x_a x_b ∧
      ∃ t : ℕ → ℝ, (∀ n, lam < t n ∧ t n < c) ∧ Antitone t ∧
        Filter.Tendsto t Filter.atTop (𝓝 lam) ∧
          let C_a : ℕ → Set (GKEK.Phase d) := fun n =>
            connectedComponentIn {x | H x < t n} x_a
          let C_b : ℕ → Set (GKEK.Phase d) := fun n =>
            connectedComponentIn {x | H x < t n} x_b
          let F_a := ⋂ n, closure (C_a n)
          let F_b := ⋂ n, closure (C_b n)
          IsCompact F_a ∧ IsCompact F_b ∧ IsConnected F_a ∧ IsConnected F_b ∧
            x_a ∈ F_a ∧ x_b ∈ F_b ∧ Disjoint F_a F_b ∧
              F_a ∪ F_b = {x | H x ≤ lam} := by
  let hgt := GKEK.Internal.Wells.phaseCommunicationHeight H x_a x_b
  let c : ℝ := (lam + hgt) / 2
  have hlamc : lam < c ∧ c < hgt := by
    dsimp [c]
    constructor <;> linarith [hlam.2]
  let t : ℕ → ℝ := fun n => lam + (c - lam) / ((n : ℝ) + 2)
  have ht_bounds : ∀ n, lam < t n ∧ t n < c := by
    intro n
    have hgap : 0 < c - lam := sub_pos.mpr hlamc.1
    have hden : 1 < (n : ℝ) + 2 := by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hfrac_pos : 0 < (c - lam) / ((n : ℝ) + 2) := by
      apply div_pos hgap
      positivity
    have hfrac_lt : (c - lam) / ((n : ℝ) + 2) < c - lam := div_lt_self hgap hden
    constructor <;> dsimp [t] <;> linarith
  have ht_antitone : Antitone t := by
    intro n m hnm
    dsimp [t]
    have hden : (n : ℝ) + 2 ≤ (m : ℝ) + 2 := by
      exact_mod_cast Nat.add_le_add_right hnm 2
    have hposn : 0 < (n : ℝ) + 2 := by positivity
    have hinv : 1 / ((m : ℝ) + 2) ≤ 1 / ((n : ℝ) + 2) :=
      one_div_le_one_div_of_le hposn hden
    have hinv' : ((m : ℝ) + 2)⁻¹ ≤ ((n : ℝ) + 2)⁻¹ := by
      simpa only [one_div] using hinv
    simp only [div_eq_mul_inv]
    exact add_le_add_right
      (mul_le_mul_of_nonneg_left hinv' (sub_nonneg.mpr hlamc.1.le)) lam
  have hden_tendsto : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n => le_add_of_nonneg_right (show (0 : ℝ) ≤ 2 by norm_num))
      tendsto_natCast_atTop_atTop
  have hfrac_tendsto :
      Filter.Tendsto (fun n : ℕ => (c - lam) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
    Filter.Tendsto.const_div_atTop hden_tendsto (c - lam)
  have ht_tendsto : Filter.Tendsto t Filter.atTop (𝓝 lam) := by
    simpa only [t, add_zero] using (tendsto_const_nhds (x := lam)).add hfrac_tendsto
  let C_a : ℕ → Set (GKEK.Phase d) := fun n =>
    connectedComponentIn {x | H x < t n} x_a
  let C_b : ℕ → Set (GKEK.Phase d) := fun n =>
    connectedComponentIn {x | H x < t n} x_b
  let F_a := ⋂ n, closure (C_a n)
  let F_b := ⋂ n, closure (C_b n)
  let D_a : Set (GKEK.Phase d) := connectedComponentIn {x | H x < c} x_a
  let D_b : Set (GKEK.Phase d) := connectedComponentIn {x | H x < c} x_b
  have hcomponents : ∀ n,
      C_a n ∪ C_b n = {x | H x < t n} ∧ Disjoint (C_a n) (C_b n) ∧
        x_a ∈ C_a n ∧ x_b ∈ C_b n := by
    intro n
    simpa [C_a, C_b] using
      (GKEK.Internal.Wells.separator_open_components H hsublevels_compact x_a x_b
        hxab hminima hxa_strict hxb_strict (t n)
        (lt_trans hlam.1 (ht_bounds n).1)
        (lt_trans (ht_bounds n).2 hlamc.2))
  have hcomponents_c :
      D_a ∪ D_b = {x | H x < c} ∧ Disjoint D_a D_b ∧ x_a ∈ D_a ∧ x_b ∈ D_b := by
    simpa [D_a, D_b] using
      (GKEK.Internal.Wells.separator_open_components H hsublevels_compact x_a x_b
        hxab hminima hxa_strict hxb_strict c
        (lt_trans hlam.1 hlamc.1)
        hlamc.2)
  have hCa_mem : ∀ n, x_a ∈ C_a n := fun n => (hcomponents n).2.2.1
  have hCb_mem : ∀ n, x_b ∈ C_b n := fun n => (hcomponents n).2.2.2
  have hCa_connected : ∀ n, IsConnected (closure (C_a n)) := by
    intro n
    have hxa_sublevel : x_a ∈ {x | H x < t n} := by
      change H x_a < t n
      exact lt_of_le_of_lt (le_max_left (H x_a) (H x_b))
        (lt_trans hlam.1 (ht_bounds n).1)
    have hconnected : IsConnected (C_a n) := by
      simpa [C_a] using isConnected_connectedComponentIn_iff.mpr hxa_sublevel
    exact hconnected.closure
  have hCb_connected : ∀ n, IsConnected (closure (C_b n)) := by
    intro n
    have hxb_sublevel : x_b ∈ {x | H x < t n} := by
      change H x_b < t n
      exact lt_of_le_of_lt (le_max_right (H x_a) (H x_b))
        (lt_trans hlam.1 (ht_bounds n).1)
    have hconnected : IsConnected (C_b n) := by
      simpa [C_b] using isConnected_connectedComponentIn_iff.mpr hxb_sublevel
    exact hconnected.closure
  have hCa_compact : ∀ n, IsCompact (closure (C_a n)) := by
    intro n
    simpa [C_a] using (hsublevels_compact (t n)).of_isClosed_subset isClosed_closure
      (separator_closed_component_subset H (t n) x_a)
  have hCb_compact : ∀ n, IsCompact (closure (C_b n)) := by
    intro n
    simpa [C_b] using (hsublevels_compact (t n)).of_isClosed_subset isClosed_closure
      (separator_closed_component_subset H (t n) x_b)
  have hCa_antitone : Antitone (fun n => closure (C_a n)) := by
    intro n m hnm
    apply closure_mono
    apply connectedComponentIn_mono
    intro x hx
    exact lt_of_lt_of_le hx (ht_antitone hnm)
  have hCb_antitone : Antitone (fun n => closure (C_b n)) := by
    intro n m hnm
    apply closure_mono
    apply connectedComponentIn_mono
    intro x hx
    exact lt_of_lt_of_le hx (ht_antitone hnm)
  have hCa_directed : Directed (· ⊇ ·) (fun n => closure (C_a n)) :=
    Antitone.directed_ge hCa_antitone
  have hCb_directed : Directed (· ⊇ ·) (fun n => closure (C_b n)) :=
    Antitone.directed_ge hCb_antitone
  have hFa_connected : IsConnected F_a := by
    apply TauCeti.isConnected_iInter_of_directed hCa_directed
    · intro n
      exact ⟨x_a, subset_closure (hCa_mem n)⟩
    · exact hCa_compact
    · intro n
      exact (hCa_connected n).2
  have hFb_connected : IsConnected F_b := by
    apply TauCeti.isConnected_iInter_of_directed hCb_directed
    · intro n
      exact ⟨x_b, subset_closure (hCb_mem n)⟩
    · exact hCb_compact
    · intro n
      exact (hCb_connected n).2
  have hFa_compact : IsCompact F_a := by
    apply (hCa_compact 0).of_isClosed_subset (isClosed_iInter fun n => isClosed_closure)
    exact iInter_subset _ 0
  have hFb_compact : IsCompact F_b := by
    apply (hCb_compact 0).of_isClosed_subset (isClosed_iInter fun n => isClosed_closure)
    exact iInter_subset _ 0
  have hxa_Fa : x_a ∈ F_a := by
    simp only [F_a, mem_iInter]
    exact fun n => subset_closure (hCa_mem n)
  have hxb_Fb : x_b ∈ F_b := by
    simp only [F_b, mem_iInter]
    exact fun n => subset_closure (hCb_mem n)
  have hclosure_into_Da : ∀ n, closure (C_a n) ⊆ D_a := by
    intro n
    apply (hCa_connected n).2.subset_connectedComponentIn (subset_closure (hCa_mem n))
    intro x hx
    have hx' : x ∈ closure (connectedComponentIn {y | H y < t n} x_a) := by
      simpa [C_a] using hx
    have hxt := separator_closed_component_subset H (t n) x_a hx'
    exact lt_of_le_of_lt hxt (ht_bounds n).2
  have hclosure_into_Db : ∀ n, closure (C_b n) ⊆ D_b := by
    intro n
    apply (hCb_connected n).2.subset_connectedComponentIn (subset_closure (hCb_mem n))
    intro x hx
    have hx' : x ∈ closure (connectedComponentIn {y | H y < t n} x_b) := by
      simpa [C_b] using hx
    have hxt := separator_closed_component_subset H (t n) x_b hx'
    exact lt_of_le_of_lt hxt (ht_bounds n).2
  have hFa_Da : F_a ⊆ D_a := fun x hx => hclosure_into_Da 0 (iInter_subset _ 0 hx)
  have hFb_Db : F_b ⊆ D_b := fun x hx => hclosure_into_Db 0 (iInter_subset _ 0 hx)
  have hdisjoint : Disjoint F_a F_b := hcomponents_c.2.1.mono hFa_Da hFb_Db
  have hFa_low : F_a ⊆ {x | H x ≤ lam} := by
    intro x hx
    by_contra hnot
    have hgt : lam < H x := lt_of_not_ge hnot
    have hev : ∀ᶠ n in Filter.atTop, t n < H x :=
      ht_tendsto.eventually (Iio_mem_nhds hgt)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
    have hxN : x ∈ closure (C_a N) := iInter_subset _ N hx
    have hle : H x ≤ t N := by
      simpa [C_a] using separator_closed_component_subset H (t N) x_a hxN
    exact (not_lt_of_ge hle) (hN N le_rfl)
  have hFb_low : F_b ⊆ {x | H x ≤ lam} := by
    intro x hx
    by_contra hnot
    have hgt : lam < H x := lt_of_not_ge hnot
    have hev : ∀ᶠ n in Filter.atTop, t n < H x :=
      ht_tendsto.eventually (Iio_mem_nhds hgt)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
    have hxN : x ∈ closure (C_b N) := iInter_subset _ N hx
    have hle : H x ≤ t N := by
      simpa [C_b] using separator_closed_component_subset H (t N) x_b hxN
    exact (not_lt_of_ge hle) (hN N le_rfl)
  have hlow_subset : {x | H x ≤ lam} ⊆ F_a ∪ F_b := by
    intro x hx
    have hmem : ∀ n, x ∈ C_a n ∨ x ∈ C_b n := by
      intro n
      have hxt : x ∈ {y | H y < t n} := by
        change H x < t n
        exact lt_of_le_of_lt hx (ht_bounds n).1
      have := hcomponents n
      have hxunion : x ∈ C_a n ∪ C_b n := by
        rw [this.1]
        exact hxt
      exact hxunion
    rcases hmem 0 with ha0 | hb0
    · left
      rw [mem_iInter]
      intro n
      rcases hmem n with han | hbn
      · exact subset_closure han
      · have hxa : x ∈ D_a := hclosure_into_Da 0 (subset_closure ha0)
        have hxb : x ∈ D_b := hclosure_into_Db n (subset_closure hbn)
        exact (Set.disjoint_left.mp hcomponents_c.2.1 hxa hxb).elim
    · right
      rw [mem_iInter]
      intro n
      rcases hmem n with han | hbn
      · have hxa : x ∈ D_a := hclosure_into_Da n (subset_closure han)
        have hxb : x ∈ D_b := hclosure_into_Db 0 (subset_closure hb0)
        exact (Set.disjoint_left.mp hcomponents_c.2.1 hxa hxb).elim
      · exact subset_closure hbn
  refine ⟨c, hlamc.1, hlamc.2, t, ht_bounds, ht_antitone, ht_tendsto, ?_⟩
  dsimp only [C_a, C_b, F_a, F_b]
  exact ⟨hFa_compact, hFb_compact, hFa_connected, hFb_connected,
    hxa_Fa, hxb_Fb, hdisjoint, subset_antisymm (Set.union_subset hFa_low hFb_low) hlow_subset⟩

end GKEK.Internal.Wells

end
