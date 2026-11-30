/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Frozen.Defs.bridge

/-!
# Encoding the diffusive side sets by interval inequalities
-/

@[expose] public section

open Set

namespace GKEK.Internal.Examples.Quadratic

private theorem interval_left_tail_iff {a b s : ℝ} (hab : a < b) :
    (∀ t ∈ Ioo a b, s ≤ t) ↔ s ≤ a := by
  constructor
  · intro h
    by_contra hsa
    have has : a < s := lt_of_not_ge hsa
    by_cases hbs : b ≤ s
    · obtain ⟨t, hat, htb⟩ := exists_between hab
      have hst : s ≤ t := h t ⟨hat, htb⟩
      exact (not_le_of_gt (lt_of_lt_of_le htb hbs)) hst
    · have hsb : s < b := lt_of_not_ge hbs
      obtain ⟨t, hat, hts⟩ := exists_between has
      have hst : s ≤ t := h t ⟨hat, lt_trans hts hsb⟩
      exact (not_le_of_gt hts) hst
  · intro hsa t ht
    exact le_trans hsa (le_of_lt ht.1)

private theorem interval_right_tail_iff {a b s : ℝ} (hab : a < b) :
    (∀ t ∈ Ioo a b, t ≤ s) ↔ b ≤ s := by
  constructor
  · intro h
    by_contra hbs
    have hsb : s < b := lt_of_not_ge hbs
    by_cases hsa : s ≤ a
    · obtain ⟨t, hat, htb⟩ := exists_between hab
      have hts : t ≤ s := h t ⟨hat, htb⟩
      exact (not_le_of_gt (lt_of_le_of_lt hsa hat)) hts
    · have has : a < s := lt_of_not_ge hsa
      obtain ⟨t, hst, htb⟩ := exists_between hsb
      have hts : t ≤ s := h t ⟨lt_trans has hst, htb⟩
      exact (not_le_of_gt hst) hts
  · intro hbs t ht
    exact le_of_lt (lt_of_lt_of_le ht.2 hbs)

private theorem cutoff_one_iff_left_endpoint {a b : ℝ} (φ : ℝ → ℝ)
    (hrange : ∀ s, φ s ∈ Icc (0 : ℝ) 1)
    (hleft : ∀ s ≤ a, φ s = 1) (hright : ∀ s ≥ b, φ s = 0)
    (hstrict : StrictAntiOn φ (Ioo a b)) :
    ∀ s, φ s = 1 ↔ s ≤ a := by
  intro s
  constructor
  · intro hφ
    by_contra hsa
    have has : a < s := lt_of_not_ge hsa
    by_cases hbs : b ≤ s
    · rw [hright s hbs] at hφ
      norm_num at hφ
    · have hsb : s < b := lt_of_not_ge hbs
      obtain ⟨t, hat, hts⟩ := exists_between has
      have ht : t ∈ Ioo a b := ⟨hat, lt_trans hts hsb⟩
      have hs : s ∈ Ioo a b := ⟨has, hsb⟩
      have hdecrease : φ s < φ t := hstrict ht hs hts
      have hlt : φ s < 1 := lt_of_lt_of_le hdecrease (hrange t).2
      rw [hφ] at hlt
      exact (lt_irrefl 1) hlt
  · intro hs
    exact hleft s hs

private theorem cutoff_zero_iff_right_endpoint {a b : ℝ} (φ : ℝ → ℝ)
    (hrange : ∀ s, φ s ∈ Icc (0 : ℝ) 1)
    (hleft : ∀ s ≤ a, φ s = 1) (hright : ∀ s ≥ b, φ s = 0)
    (hstrict : StrictAntiOn φ (Ioo a b)) :
    ∀ s, φ s = 0 ↔ b ≤ s := by
  intro s
  constructor
  · intro hφ
    by_contra hbs
    have hsb : s < b := lt_of_not_ge hbs
    by_cases hsa : s ≤ a
    · rw [hleft s hsa] at hφ
      norm_num at hφ
    · have has : a < s := lt_of_not_ge hsa
      obtain ⟨t, hst, htb⟩ := exists_between hsb
      have hs : s ∈ Ioo a b := ⟨has, hsb⟩
      have ht : t ∈ Ioo a b := ⟨lt_trans has hst, htb⟩
      have hdecrease : φ t < φ s := hstrict hs ht hst
      have hnonneg : 0 ≤ φ t := (hrange t).1
      rw [hφ] at hdecrease
      exact (not_lt_of_ge hnonneg) hdecrease
  · intro hs
    exact hright s hs

/-- The description of the side sets by interval inequalities (frozen `DiffGlobal`; manuscript
equation (eq:ek-neck) and equation (eq:ek-side-sets)): the cutoff-defined side sets equal the frozen
interval-inequality side sets, preserving every closure meeting test. -/
theorem encDiffusiveSideSetEncoding {d : ℕ} (U : GKEK.Pos d → ℝ)
    (qa qb : GKEK.Pos d) (z n : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (Hs rs : ℝ)
    (I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (φ₀ : ℝ → ℝ) (sMinus sPlus : ℝ)
    (hI : I = ({s | g s < 4 * rs}, {y | G y < rs}))
    (hIc : {s | g s < rs / 8} = Ioo sMinus sPlus)
    (hEnds : sMinus < sPlus) (hRange : ∀ s, φ₀ s ∈ Icc (0 : ℝ) 1)
    (hLeft : ∀ s ≤ sMinus, φ₀ s = 1) (hRight : ∀ s ≥ sPlus, φ₀ s = 0)
    (hStrict : StrictAntiOn φ₀ (Ioo sMinus sPlus)) :
    let N : Set (GKEK.Phase d) := GKEK.bridge z P I
    let W : Set (GKEK.Phase d) := {x | GKEK.ham U x < Hs + rs / 8}
    let Ic : Set ℝ := {s | g s < rs / 8}
    let sOf : GKEK.Phase d → ℝ := fun x => inner ℝ n (x - z)
    let raw := GKEK.Internal.Assembly.ekSideSets U z n
      (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0) Hs rs N φ₀
    let AN : Set (GKEK.Phase d) :=
      insert (GKEK.Phase.mk qa 0)
        {x | x ∈ frontier N ∩ W ∧ ∀ s ∈ Ic, sOf x ≤ s}
    let BN : Set (GKEK.Phase d) :=
      insert (GKEK.Phase.mk qb 0)
        {x | x ∈ frontier N ∩ W ∧ ∀ s ∈ Ic, s ≤ sOf x}
    (∀ x, (φ₀ (sOf x) = 1 ↔ ∀ s ∈ Ic, sOf x ≤ s) ∧
      (φ₀ (sOf x) = 0 ↔ ∀ s ∈ Ic, s ≤ sOf x)) ∧
    raw = (AN, BN) ∧
    ∀ D : Set (GKEK.Phase d),
      ((closure D ∩ raw.1).Nonempty ∧ (closure D ∩ raw.2).Nonempty) ↔
        ((closure D ∩ AN).Nonempty ∧ (closure D ∩ BN).Nonempty) := by
  let N : Set (GKEK.Phase d) := GKEK.bridge z P I
  let W : Set (GKEK.Phase d) := {x | GKEK.ham U x < Hs + rs / 8}
  let Ic : Set ℝ := {s | g s < rs / 8}
  let sOf : GKEK.Phase d → ℝ := fun x => inner ℝ n (x - z)
  let raw := GKEK.Internal.Assembly.ekSideSets U z n
    (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0) Hs rs N φ₀
  let AN : Set (GKEK.Phase d) :=
    insert (GKEK.Phase.mk qa 0)
      {x | x ∈ frontier N ∩ W ∧ ∀ s ∈ Ic, sOf x ≤ s}
  let BN : Set (GKEK.Phase d) :=
    insert (GKEK.Phase.mk qb 0)
      {x | x ∈ frontier N ∩ W ∧ ∀ s ∈ Ic, s ≤ sOf x}
  have _hI := hI
  have hIcSet : Ic = Ioo sMinus sPlus := hIc
  have hOne : ∀ s, φ₀ s = 1 ↔ ∀ u ∈ Ic, s ≤ u := by
    intro s
    rw [hIcSet]
    exact (cutoff_one_iff_left_endpoint φ₀ hRange hLeft hRight hStrict s).trans
      (interval_left_tail_iff hEnds).symm
  have hZero : ∀ s, φ₀ s = 0 ↔ ∀ u ∈ Ic, u ≤ s := by
    intro s
    rw [hIcSet]
    exact (cutoff_zero_iff_right_endpoint φ₀ hRange hLeft hRight hStrict s).trans
      (interval_right_tail_iff hEnds).symm
  have hA : raw.1 = AN := by
    ext x
    simp only [raw, AN, N, W, sOf, GKEK.Internal.Assembly.ekSideSets,
      Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_inter_iff, and_assoc, hOne]
  have hB : raw.2 = BN := by
    ext x
    simp only [raw, BN, N, W, sOf, GKEK.Internal.Assembly.ekSideSets,
      Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_inter_iff, and_assoc, hZero]
  have hRaw : raw = (AN, BN) := Prod.ext hA hB
  refine ⟨?_, hRaw, ?_⟩
  · intro x
    exact ⟨hOne (sOf x), hZero (sOf x)⟩
  · intro D
    change ((closure D ∩ raw.1).Nonempty ∧ (closure D ∩ raw.2).Nonempty) ↔
      ((closure D ∩ AN).Nonempty ∧ (closure D ∩ BN).Nonempty)
    rw [hA, hB]

end GKEK.Internal.Examples.Quadratic

end
