/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs
import GeometricKineticEK.Helper.Cusp.ShLemGibbsCompactSublevels
import GeometricKineticEK.Helper.Cusp.ShEqGibbsEquivalence
import GeometricKineticEK.Helper.Cusp.ShEqPhysicalTail

/-! # Transverse Gibbs mass and sublevels -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace GKEK.Internal.Cusp

/-- Lemma (sh:lem:gibbs). Packages the transverse Gibbs mass comparison, normalized tail, and
compact sublevel bounds. -/
theorem cuspGibbsBounds {N : ℕ} (S : CuspGibbsSetup N) :
    ∃ c C ε₀, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧
      (∀ ε ∈ Ioo 0 ε₀,
        c * ε ^ N ≤ cuspGibbsIntegral S S.G ε ∧
        c * cuspGibbsIntegral S S.G ε ≤ cuspGibbsIntegral S S.W ε ∧
        cuspGibbsIntegral S S.W ε ≤ C * cuspGibbsIntegral S S.G ε) ∧
      Filter.Tendsto
        (fun ε => cuspGibbsIntegral S S.W ε / cuspGibbsIntegral S S.G ε)
        (nhdsWithin 0 (Ioi 0)) (nhds 1) ∧
      (∀ ε ∈ Ioo 0 ε₀, ∀ T, 0 ≤ T →
        cuspTransverseTail S ε T ≤ C * Real.exp (-T / 2)) ∧
      ∀ t, t < 7 * S.rstar / 8 →
        IsCompact {z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) |
          z.1 ∈ closure (cuspGibbsWell S) ∧ cuspTransverseEnergy S.W z.1 z.2 ≤ t} ∧
        {z | z.1 ∈ closure (cuspGibbsWell S) ∧
          cuspTransverseEnergy S.W z.1 z.2 ≤ t} ⊆ cuspGibbsWell S ×ˢ Set.univ := by
  obtain ⟨c₁, ε₁, hc₁, hε₁, hmass, hratio⟩ := cuspGibbsEquivalence S
  obtain ⟨C₁, ε₂, hC₁, hε₂, htail⟩ := cuspPhysicalTailBound S
  have hnear := Metric.tendsto_nhds.mp hratio (1 / 2 : ℝ) (by norm_num)
  obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnear
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
  let c : ℝ := min c₁ (1 / 2)
  let C : ℝ := max C₁ 2
  let ε₀ : ℝ := min ε₁ (min ε₂ (r / 2))
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    positivity
  have hc_le₁ : c ≤ c₁ := by
    dsimp [c]
    exact min_le_left _ _
  have hc_le_half : c ≤ 1 / 2 := by
    dsimp [c]
    exact min_le_right _ _
  have hC₁_le : C₁ ≤ C := by
    dsimp [C]
    exact le_max_left _ _
  have htwo_le_C : 2 ≤ C := by
    dsimp [C]
    exact le_max_right _ _
  refine ⟨c, C, ε₀, hc, hC, hε₀, ?_, hratio, ?_, ?_⟩
  · intro ε hε
    have hε₁' : ε < ε₁ := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hε₂' : ε < ε₂ :=
      lt_of_lt_of_le hε.2 (le_trans (min_le_right _ _) (min_le_left _ _))
    have hεr : ε < r := by
      have hεhalf : ε < r / 2 :=
        lt_of_lt_of_le hε.2
          (le_trans (min_le_right _ _) (min_le_right _ _))
      linarith
    have hratioDist :
        dist (cuspGibbsIntegral S S.W ε / cuspGibbsIntegral S S.G ε) 1 < 1 / 2 :=
      hVsub ⟨hball (by
        change dist ε 0 < r
        simpa [Real.dist_eq, abs_of_pos hε.1] using hεr), hε.1⟩
    have hratioAbs :
        |cuspGibbsIntegral S S.W ε / cuspGibbsIntegral S S.G ε - 1| < 1 / 2 := by
      simpa only [Real.dist_eq] using hratioDist
    have hratioLower :
        1 / 2 < cuspGibbsIntegral S S.W ε / cuspGibbsIntegral S S.G ε := by
      have h := (abs_lt.mp hratioAbs).1
      linarith
    have hratioUpper :
        cuspGibbsIntegral S S.W ε / cuspGibbsIntegral S S.G ε < 3 / 2 := by
      have h := (abs_lt.mp hratioAbs).2
      linarith
    have hmassε := hmass ε ⟨hε.1, hε₁'⟩
    have hGpos : 0 < cuspGibbsIntegral S S.G ε := by
      have hpow : 0 < ε ^ N := pow_pos hε.1 N
      exact lt_of_lt_of_le (mul_pos hc₁ hpow) hmassε
    have hc_le_ratio :
        c ≤ cuspGibbsIntegral S S.W ε / cuspGibbsIntegral S S.G ε :=
      le_of_lt (lt_of_le_of_lt hc_le_half hratioLower)
    have hratio_le_C :
        cuspGibbsIntegral S S.W ε / cuspGibbsIntegral S S.G ε ≤ C :=
      le_trans (le_of_lt hratioUpper) (by linarith)
    refine ⟨?_, ?_, ?_⟩
    · calc
        c * ε ^ N ≤ c₁ * ε ^ N :=
          mul_le_mul_of_nonneg_right hc_le₁ (pow_nonneg (le_of_lt hε.1) N)
        _ ≤ cuspGibbsIntegral S S.G ε := hmassε
    · calc
        c * cuspGibbsIntegral S S.G ε ≤
            (cuspGibbsIntegral S S.W ε / cuspGibbsIntegral S S.G ε) *
              cuspGibbsIntegral S S.G ε :=
          mul_le_mul_of_nonneg_right hc_le_ratio (le_of_lt hGpos)
        _ = cuspGibbsIntegral S S.W ε := by
          rw [div_mul_cancel₀ _ hGpos.ne']
    · calc
        cuspGibbsIntegral S S.W ε =
            (cuspGibbsIntegral S S.W ε / cuspGibbsIntegral S S.G ε) *
              cuspGibbsIntegral S S.G ε := by
          symm
          rw [div_mul_cancel₀ _ hGpos.ne']
        _ ≤ C * cuspGibbsIntegral S S.G ε :=
          mul_le_mul_of_nonneg_right hratio_le_C (le_of_lt hGpos)
  · intro ε hε T hT
    have hε₂' : ε < ε₂ :=
      lt_of_lt_of_le hε.2 (le_trans (min_le_right _ _) (min_le_left _ _))
    calc
      cuspTransverseTail S ε T ≤ C₁ * Real.exp (-T / 2) :=
        htail ε ⟨hε.1, hε₂'⟩ T hT
      _ ≤ C * Real.exp (-T / 2) :=
        mul_le_mul_of_nonneg_right hC₁_le (le_of_lt (Real.exp_pos _))
  · intro t ht
    exact cuspCompactTransverseSublevels S t ht

end GKEK.Internal.Cusp
