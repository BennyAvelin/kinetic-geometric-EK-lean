/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Function.L2Space

/-! # L¹ convergence of inner products

This module contains the L² pairing limit used in the smooth convex renormalization proof.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

namespace GKEK.Internal.Regularity

local instance instRenormSmoothConvexInnerL1HolderTwoTwoOne :
    ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 :=
  ⟨by simpa using ENNReal.inv_two_add_inv_two⟩

private theorem renormSmoothConvexInnerL1PairBound
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure X} {f g : X → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    eLpNorm (fun x => inner ℝ (f x) (g x)) 1 μ ≤
      eLpNorm f 2 μ * eLpNorm g 2 μ := by
  simpa using (eLpNorm_le_eLpNorm_mul_eLpNorm
    (p := (2 : ℝ≥0∞)) (q := 2) (r := 1) (inner ℝ) 1 continuous_inner
    hf.aestronglyMeasurable hg.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      simpa using nnNorm_inner_le_nnNorm (𝕜 := ℝ) (f x) (g x)))

/-- The smooth convex limit step in the proof of the renormalization lemma, Lemma `renorm`. -/
theorem tendsto_eLpNorm_one_inner_of_tendsto_eLpNorm_two
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure X} {a b : ℕ → X → E} {a₀ b₀ : X → E}
    (ha : ∀ n, MemLp (a n) 2 μ) (hb : ∀ n, MemLp (b n) 2 μ)
    (ha₀ : MemLp a₀ 2 μ) (hb₀ : MemLp b₀ 2 μ)
    (haLim : Tendsto (fun n => eLpNorm (a n - a₀) 2 μ) atTop (𝓝 0))
    (hbLim : Tendsto (fun n => eLpNorm (b n - b₀) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (fun x => inner ℝ (a n x) (b n x) - inner ℝ (a₀ x) (b₀ x)) 1 μ)
      atTop (𝓝 0) := by
  let C : ℝ≥0∞ := 1 + eLpNorm b₀ 2 μ
  have hC : C ≠ ∞ := by
    dsimp [C]
    exact (ENNReal.add_lt_top.mpr ⟨by simp, hb₀.eLpNorm_lt_top⟩).ne
  have hCauchyB : ∀ᶠ n in atTop, eLpNorm (b n - b₀) 2 μ ≤ 1 := by
    filter_upwards [hbLim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))]
      with n hn
    exact le_of_lt hn
  have hBbound : ∀ᶠ n in atTop, eLpNorm (b n) 2 μ ≤ C := by
    filter_upwards [hCauchyB] with n hn
    have hdecomp : b n = (b n - b₀) + b₀ := by
      funext x
      simp
    calc
      eLpNorm (b n) 2 μ = eLpNorm ((b n - b₀) + b₀) 2 μ := by rw [← hdecomp]
      _ ≤ eLpNorm (b n - b₀) 2 μ + eLpNorm b₀ 2 μ :=
        eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      _ ≤ 1 + eLpNorm b₀ 2 μ := add_le_add_left hn _
      _ = C := rfl
  have hfirstProduct : Tendsto
      (fun n => eLpNorm (a n - a₀) 2 μ * C) atTop (𝓝 0) := by
    simpa [C] using ENNReal.Tendsto.mul_const haLim (Or.inr hC)
  have hsecondProduct : Tendsto
      (fun n => eLpNorm a₀ 2 μ * eLpNorm (b n - b₀) 2 μ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hbLim (Or.inr ha₀.eLpNorm_lt_top.ne)
  have hproductSum : Tendsto
      (fun n => eLpNorm (a n - a₀) 2 μ * C +
        eLpNorm a₀ 2 μ * eLpNorm (b n - b₀) 2 μ) atTop (𝓝 0) := by
    simpa using hfirstProduct.add hsecondProduct
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hproductSum
    (Eventually.of_forall fun n =>
      (zero_le : (0 : ℝ≥0∞) ≤ eLpNorm
        (fun x => inner ℝ (a n x) (b n x) - inner ℝ (a₀ x) (b₀ x)) 1 μ)) ?_
  filter_upwards [hBbound] with n hbn
  have hdecomp (x : X) :
      inner ℝ (a n x) (b n x) - inner ℝ (a₀ x) (b₀ x) =
        inner ℝ (a n x - a₀ x) (b n x) +
          inner ℝ (a₀ x) (b n x - b₀ x) := by
    rw [inner_sub_left, inner_sub_right]
    ring
  have hsum : eLpNorm
      (fun x => inner ℝ (a n x) (b n x) - inner ℝ (a₀ x) (b₀ x)) 1 μ ≤
        eLpNorm (fun x => inner ℝ (a n x - a₀ x) (b n x)) 1 μ +
          eLpNorm (fun x => inner ℝ (a₀ x) (b n x - b₀ x)) 1 μ := by
    calc
      _ = eLpNorm
          ((fun x => inner ℝ (a n x - a₀ x) (b n x)) +
            (fun x => inner ℝ (a₀ x) (b n x - b₀ x))) 1 μ := by
        congr 1
        funext x
        exact hdecomp x
      _ ≤ _ := eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 1)
  have hpairFirst := renormSmoothConvexInnerL1PairBound
    ((ha n).sub ha₀) (hb n)
  have hpairSecond := renormSmoothConvexInnerL1PairBound
    ha₀ ((hb n).sub hb₀)
  calc
    _ ≤ eLpNorm (fun x => inner ℝ (a n x - a₀ x) (b n x)) 1 μ +
        eLpNorm (fun x => inner ℝ (a₀ x) (b n x - b₀ x)) 1 μ := hsum
    _ ≤ eLpNorm (a n - a₀) 2 μ * eLpNorm (b n) 2 μ +
        eLpNorm a₀ 2 μ * eLpNorm (b n - b₀) 2 μ :=
      add_le_add hpairFirst hpairSecond
    _ ≤ eLpNorm (a n - a₀) 2 μ * C +
        eLpNorm a₀ 2 μ * eLpNorm (b n - b₀) 2 μ := by
      gcongr

end GKEK.Internal.Regularity
