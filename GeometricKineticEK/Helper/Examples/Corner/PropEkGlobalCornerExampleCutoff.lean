/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Examples.Std.StdSmoothFlatBump
public import GeometricKineticEK.Helper.Examples.Std.StdIntervalPrimitive

/-!
# Even longitudinal cutoff for the global corner example
-/

@[expose] public noncomputable section

open Set
open MeasureTheory
open scoped Interval

namespace GKEK.Internal.Examples.Corner

private lemma cutoffZeroOutsideSupport {η : ℝ → ℝ} {x : ℝ}
    (hx : x ∉ tsupport η) : η x = 0 := by
  by_contra hne
  exact hx (subset_closure (Function.mem_support.mpr hne))

private lemma cutoffQuarticIdentity (α s : ℝ) :
    α ^ 4 * s ^ 4 = (α * |s|) ^ 4 := by
  have habs : |s| ^ 4 = s ^ 4 := by
    rw [← abs_of_nonneg (show 0 ≤ s ^ 4 by positivity), abs_pow]
  rw [mul_pow, habs]

/-- The cutoff step in the proof of Proposition (prop:ek-global-corner-example). -/
theorem cutoff (γ rstar α : ℝ) (hγ : 0 < γ) (hrstar : 0 < rstar) (hα : 0 < α) :
    let R : ℝ := (rstar / 8) ^ (1 / 4 : ℝ)
    let bc : ℝ := R / α
    let g : ℝ → ℝ := fun s => α ^ 4 * s ^ 4
    {s | g s < rstar / 8} = Ioo (-bc) bc ∧
      ∃ η φ₀ : ℝ → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) η ∧
        (∀ s, η (-s) = η s) ∧
        HasCompactSupport η ∧
        tsupport η ⊆ Icc (-bc) bc ∧
        (∀ k : ℕ, iteratedDeriv k η bc = 0 ∧ iteratedDeriv k η (-bc) = 0) ∧
        (∀ s, |s| < bc → 0 < η s) ∧
        ContDiff ℝ (⊤ : ℕ∞) φ₀ ∧
        (∀ s, φ₀ s ∈ Icc (0 : ℝ) 1) ∧
        (∀ s, s ≤ -bc → φ₀ s = 1) ∧
        (∀ s, bc ≤ s → φ₀ s = 0) ∧
        StrictAntiOn φ₀ (Ioo (-bc) bc) ∧
        0 < (∫ t in (-bc)..bc, η t) ∧
        (∀ s, φ₀ s = (∫ t in s..bc, η t) / (∫ t in (-bc)..bc, η t)) ∧
        φ₀ 0 = 1 / 2 ∧ deriv φ₀ 0 < 0 := by
  let R : ℝ := (rstar / 8) ^ (1 / 4 : ℝ)
  let bc : ℝ := R / α
  let g : ℝ → ℝ := fun s => α ^ 4 * s ^ 4
  change {s | g s < rstar / 8} = Ioo (-bc) bc ∧ _
  have _hγ := hγ
  have hR : 0 < R := by
    dsimp [R]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hbc : 0 < bc := div_pos hR hα
  have hpower (s : ℝ) : (α * |s|) ^ 4 < rstar / 8 ↔ α * |s| < R := by
    have h := (Real.lt_rpow_inv_iff_of_pos
      (mul_nonneg (le_of_lt hα) (abs_nonneg s)) (by positivity : 0 ≤ rstar / 8)
      (by norm_num : (0 : ℝ) < 4)).symm
    convert h using 1 <;> norm_num [R, Real.rpow_natCast]
  have hdiv (s : ℝ) : α * |s| < R ↔ |s| < bc := by
    dsimp [bc]
    rw [lt_div_iff₀ hα]
    simp only [mul_comm (|s|) α]
  have hset : {s | g s < rstar / 8} = Ioo (-bc) bc := by
    ext s
    simp only [Set.mem_ofPred_eq, mem_Ioo]
    rw [show g s = α ^ 4 * s ^ 4 by rfl, cutoffQuarticIdentity, hpower, hdiv,
      abs_lt]
  obtain ⟨η, heven, hη, hηsupp, hηpos, hηflat⟩ :=
    GKEK.Internal.Examples.Std.smoothFlatBump hbc
  have hηcompact : HasCompactSupport η := by
    change IsCompact (tsupport η)
    exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport η) hηsupp
  have hηzeroRight (x : ℝ) (hx : bc ≤ x) : η x = 0 := by
    by_cases hEq : x = bc
    · rw [hEq]
      exact (hηflat 0).1
    · apply cutoffZeroOutsideSupport
      intro hmem
      have hmem' := hηsupp hmem
      exact hEq (le_antisymm hmem'.2 hx)
  have hηzeroLeft (x : ℝ) (hx : x ≤ -bc) : η x = 0 := by
    by_cases hEq : x = -bc
    · rw [hEq]
      exact (hηflat 0).2
    · apply cutoffZeroOutsideSupport
      intro hmem
      have hmem' := hηsupp hmem
      exact hEq (le_antisymm hx hmem'.1)
  have hηnonneg (x : ℝ) : 0 ≤ η x := by
    by_cases hleft : -bc < x
    · by_cases hright : x < bc
      · exact (hηpos x ⟨hleft, hright⟩).le
      · exact (hηzeroRight x (le_of_not_gt hright)).ge
    · exact (hηzeroLeft x (le_of_not_gt hleft)).ge
  have hηint (a b : ℝ) : IntervalIntegrable η volume a b :=
    hη.continuous.intervalIntegrable a b
  let D : ℝ := ∫ t in (-bc)..bc, η t
  have hDpos : 0 < D := by
    dsimp [D]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on (hηint _ _)
      (fun x hx => hηpos x hx) (by linarith)
  let φ₀ : ℝ → ℝ := fun s => (∫ t in s..bc, η t) / D
  have hprim := GKEK.Internal.Examples.Std.intervalPrimitive (b := bc) hη hηcompact
  have hφsmooth : ContDiff ℝ (⊤ : ℕ∞) φ₀ := by
    dsimp [φ₀]
    exact hprim.1.div_const D
  have hφleftIntegral (s : ℝ) (hs : s ≤ -bc) :
      (∫ t in s..bc, η t) = D := by
    have hzero : (∫ t in s..(-bc), η t) = 0 := by
      calc
        (∫ t in s..(-bc), η t) = ∫ t in s..(-bc), (fun _ : ℝ => 0) t := by
          apply intervalIntegral.integral_congr
          intro t ht
          have ht' : t ∈ Icc s (-bc) := by simpa [uIcc_of_le hs] using ht
          exact hηzeroLeft t ht'.2
        _ = 0 := intervalIntegral.integral_zero
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hηint s (-bc)) (hηint (-bc) bc)
    dsimp [D]
    rw [← hsplit, hzero]
    simp
  have hφrightIntegral (s : ℝ) (hs : bc ≤ s) :
      (∫ t in s..bc, η t) = 0 := by
    calc
      (∫ t in s..bc, η t) = ∫ t in s..bc, (fun _ : ℝ => 0) t := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t ∈ Icc bc s := by simpa [uIcc_of_ge hs] using ht
        exact hηzeroRight t ht'.1
      _ = 0 := intervalIntegral.integral_zero
  have hφrange (s : ℝ) : φ₀ s ∈ Icc (0 : ℝ) 1 := by
    by_cases hleft : s ≤ -bc
    · rw [show φ₀ s = 1 by
        dsimp [φ₀]
        rw [hφleftIntegral s hleft]
        exact div_self hDpos.ne']
      exact ⟨by norm_num, le_rfl⟩
    · by_cases hright : bc ≤ s
      · rw [show φ₀ s = 0 by
          dsimp [φ₀]
          rw [hφrightIntegral s hright]
          simp]
        exact ⟨le_rfl, by norm_num⟩
      · have hs : -bc < s ∧ s < bc := ⟨lt_of_not_ge hleft, lt_of_not_ge hright⟩
        have hnumNonneg : 0 ≤ ∫ t in s..bc, η t :=
          intervalIntegral.integral_nonneg_of_forall (le_of_lt hs.2) hηnonneg
        have hleftNonneg : 0 ≤ ∫ t in (-bc)..s, η t :=
          intervalIntegral.integral_nonneg_of_forall (le_of_lt hs.1) hηnonneg
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hηint (-bc) s) (hηint s bc)
        have hnumLe : (∫ t in s..bc, η t) ≤ D := by
          dsimp [D]
          linarith
        change 0 ≤ φ₀ s ∧ φ₀ s ≤ 1
        constructor
        · dsimp [φ₀]
          exact div_nonneg hnumNonneg (le_of_lt hDpos)
        · dsimp [φ₀]
          exact (div_le_one hDpos).2 hnumLe
  have hφleft (s : ℝ) (hs : s ≤ -bc) : φ₀ s = 1 := by
    dsimp [φ₀]
    rw [hφleftIntegral s hs]
    exact div_self hDpos.ne'
  have hφright (s : ℝ) (hs : bc ≤ s) : φ₀ s = 0 := by
    dsimp [φ₀]
    rw [hφrightIntegral s hs]
    simp
  have hφstrict : StrictAntiOn φ₀ (Ioo (-bc) bc) := by
    dsimp [φ₀]
    exact hprim.2.2.2 (Ioo (-bc) bc) ordConnected_Ioo
      (fun s hs => hηpos s hs) D hDpos
  have hmidIntegral := hprim.2.2.1 hbc heven
  have hmid : φ₀ 0 = 1 / 2 := by
    dsimp [φ₀]
    rw [hmidIntegral]
    dsimp [D]
    rw [div_eq_iff hDpos.ne']
  have hderiv : deriv φ₀ 0 < 0 := by
    have hderivAt := (hprim.2.1 0).div_const D
    rw [hderivAt.deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (hηpos 0 ⟨by linarith, by linarith⟩)) hDpos
  constructor
  · exact hset
  · refine ⟨η, φ₀, hη, ?_, hηcompact, hηsupp, hηflat, ?_, hφsmooth, hφrange,
      (fun s hs => hφleft s hs), (fun s hs => hφright s hs), hφstrict, hDpos, ?_, hmid, hderiv⟩
    · exact heven
    · intro s hs
      apply hηpos s
      simpa only [mem_Ioo, abs_lt] using hs
    · intro s
      dsimp [φ₀, D]

end GKEK.Internal.Examples.Corner
