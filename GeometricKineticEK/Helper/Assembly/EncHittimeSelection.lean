/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.EqEkTSelection

/-! # Selection limits for admissible penalized families -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GKEK.Internal.Assembly

private theorem hittimeSelectionIntervalIntegrable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (B : Set (GKEK.Phase d))
    (w : ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w k))
    (k : ℝ) (hk : 0 < k) (t : ℝ≥0) (x : GKEK.Phase d) :
    IntervalIntegrable (fun s => w k s x) volume 0 (t : ℝ) := by
  rcases hw k hk with ⟨hmeas, hbdd, _, _, _, _, _⟩
  rcases hbdd with ⟨C, hbound⟩
  have hmeasSection : Measurable (fun s : ℝ => w k s x) := by
    exact hmeas.comp (measurable_id.prodMk measurable_const)
  have hIntOn : IntegrableOn (fun s : ℝ => w k s x) (Ioc 0 (t : ℝ)) volume := by
    apply Measure.integrableOn_of_bounded (μ := volume) (s := Ioc 0 (t : ℝ))
      (M := C)
    · apply ne_of_lt
      have hsub : Ioc 0 (t : ℝ) ⊆ Icc 0 (t : ℝ) := Ioc_subset_Icc_self
      exact lt_of_le_of_lt (measure_mono hsub) isCompact_Icc.measure_lt_top
    · exact hmeasSection.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      change ‖w k s x‖ ≤ C
      rw [Real.norm_eq_abs]
      exact hbound s (le_of_lt hs.1) x
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le t.2).2 hIntOn

private theorem hittimeSelectionIntegralOrder {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (B : Set (GKEK.Phase d))
    (w₁ w₂ : ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw₁ : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w₁ k))
    (hw₂ : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w₂ k))
    (k₁ k₂ : ℝ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (t : ℝ≥0) (x : GKEK.Phase d)
    (horder : ∀ s ∈ Ioo (0 : ℝ) (t : ℝ), w₂ k₂ s x ≤ w₁ k₁ s x) :
    (∫ s in (0 : ℝ)..(t : ℝ), w₂ k₂ s x) ≤
      ∫ s in (0 : ℝ)..(t : ℝ), w₁ k₁ s x := by
  by_cases ht : 0 < (t : ℝ)
  · exact intervalIntegral.integral_mono_on_of_le_Ioo t.2
      (hittimeSelectionIntervalIntegrable U γ ε B w₂ hw₂ k₂ hk₂ t x)
      (hittimeSelectionIntervalIntegrable U γ ε B w₁ hw₁ k₁ hk₁ t x)
      (fun s hs => horder s hs)
  · have ht0 : (t : ℝ) = 0 := by linarith [t.2]
    simp [ht0]

/-- The fixed-time penalty infimum is independent of the admissible family. For penalties
`k₁ < k₂`, splice the first family below `k₁` and the second above it; comparison for the
spliced family orders the two selected solutions. -/
private theorem hittimeSelectionInnerEq {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d) (hU : GKEK.Standing U qa qb)
    (γ : ℝ) (hγ : 0 < γ) (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w₁ w₂ : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw₁ : ∀ ε > 0, ∀ k > 0,
      GKEK.IsPenalizedSolution U γ ε B k (w₁ ε k))
    (hw₂ : ∀ ε > 0, ∀ k > 0,
      GKEK.IsPenalizedSolution U γ ε B k (w₂ ε k))
    (ε : ℝ) (hε : 0 < ε) (t : ℝ≥0) (x : GKEK.Phase d) :
    (⨅ k : {k : ℝ // 0 < k},
      ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w₁ ε k.1 s x)) =
    ⨅ k : {k : ℝ // 0 < k},
      ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w₂ ε k.1 s x) := by
  apply le_antisymm
  · apply le_iInf
    intro k₁
    let k₂ : {k : ℝ // 0 < k} := ⟨k₁.1 + 1, by linarith [k₁.2]⟩
    let splice : ℝ → ℝ → GKEK.Phase d → ℝ := fun k s y =>
      if k ≤ k₁.1 then w₂ ε k s y else w₁ ε k s y
    have hsplice : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (splice k) := by
      intro k hk
      by_cases hcut : k ≤ k₁.1
      · simpa [splice, hcut] using hw₂ ε hε k hk
      · simpa [splice, hcut] using hw₁ ε hε k hk
    have hsel := tSelectionOrderedLimits U qa qb hU γ ε hγ hε lam hlevel B hB
      splice hsplice
    have hcross (s : ℝ) (hs : 0 < s) :
        w₁ ε k₂.1 s x ≤ w₂ ε k₁.1 s x := by
      have h := hsel.2.1 k₁.1 k₂.1 k₁.2 (by dsimp [k₂]; linarith) s hs x
      have hk₂not : ¬ k₂.1 ≤ k₁.1 := by
        dsimp [k₂]
        linarith
      simpa [splice, k₂, hk₂not] using h
    have hint := hittimeSelectionIntegralOrder U γ ε B
      (fun k s y => w₂ ε k s y) (fun k s y => w₁ ε k s y)
      (fun k hk => hw₂ ε hε k hk) (fun k hk => hw₁ ε hε k hk)
      k₁.1 k₂.1 k₁.2 k₂.2 t x (fun s hs => hcross s hs.1)
    calc
      (⨅ k : {k : ℝ // 0 < k},
          ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w₁ ε k.1 s x)) ≤
          ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w₁ ε k₂.1 s x) := iInf_le _ _
      _ ≤ ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w₂ ε k₁.1 s x) :=
        ENNReal.ofReal_le_ofReal hint
  · apply le_iInf
    intro k₁
    let k₂ : {k : ℝ // 0 < k} := ⟨k₁.1 + 1, by linarith [k₁.2]⟩
    let splice : ℝ → ℝ → GKEK.Phase d → ℝ := fun k s y =>
      if k ≤ k₁.1 then w₁ ε k s y else w₂ ε k s y
    have hsplice : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (splice k) := by
      intro k hk
      by_cases hcut : k ≤ k₁.1
      · simpa [splice, hcut] using hw₁ ε hε k hk
      · simpa [splice, hcut] using hw₂ ε hε k hk
    have hsel := tSelectionOrderedLimits U qa qb hU γ ε hγ hε lam hlevel B hB
      splice hsplice
    have hcross (s : ℝ) (hs : 0 < s) :
        w₂ ε k₂.1 s x ≤ w₁ ε k₁.1 s x := by
      have h := hsel.2.1 k₁.1 k₂.1 k₁.2 (by dsimp [k₂]; linarith) s hs x
      have hk₂not : ¬ k₂.1 ≤ k₁.1 := by
        dsimp [k₂]
        linarith
      simpa [splice, k₂, hk₂not] using h
    have hint := hittimeSelectionIntegralOrder U γ ε B
      (fun k s y => w₁ ε k s y) (fun k s y => w₂ ε k s y)
      (fun k hk => hw₁ ε hε k hk) (fun k hk => hw₂ ε hε k hk)
      k₁.1 k₂.1 k₁.2 k₂.2 t x (fun s hs => hcross s hs.1)
    calc
      (⨅ k : {k : ℝ // 0 < k},
          ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w₂ ε k.1 s x)) ≤
          ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w₂ ε k₂.1 s x) := iInf_le _ _
      _ ≤ ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w₁ ε k₁.1 s x) :=
        ENNReal.ofReal_le_ofReal hint

/-- The identification of `hitTime` with the iterated limits of equation (eq:ek-t-selection): each
admissible penalized-solution family has the stated finite-time inner limits and outer limit, and
the resulting `Raw.hitTime` is independent of the family. -/
theorem hittimeSelection {d : ℕ} (U : GKEK.Pos d → ℝ)
    (qa qb : GKEK.Pos d) (hU : GKEK.Standing U qa qb) (γ : ℝ) (hγ : 0 < γ)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w₁ w₂ : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw₁ : ∀ ε > 0, ∀ k > 0,
      GKEK.IsPenalizedSolution U γ ε B k (w₁ ε k))
    (hw₂ : ∀ ε > 0, ∀ k > 0,
      GKEK.IsPenalizedSolution U γ ε B k (w₂ ε k)) :
    ∀ ε, 0 < ε → ∀ x ∉ B,
      (∀ t : ℝ≥0,
        Filter.Tendsto
          (fun k : {k : ℝ // 0 < k} =>
            ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w₁ ε k.1 s x))
          atTop
          (nhds (⨅ k : {k : ℝ // 0 < k},
            ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w₁ ε k.1 s x))) ∧
        Filter.Tendsto
          (fun k : {k : ℝ // 0 < k} =>
            ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w₂ ε k.1 s x))
          atTop
          (nhds (⨅ k : {k : ℝ // 0 < k},
            ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w₂ ε k.1 s x)))) ∧
      Filter.Tendsto
        (fun t : ℝ≥0 => ⨅ k : {k : ℝ // 0 < k},
          ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w₁ ε k.1 s x))
        atTop (nhds (GKEK.Raw.hitTime (fun k t y => w₁ ε k t y) x)) ∧
      Filter.Tendsto
        (fun t : ℝ≥0 => ⨅ k : {k : ℝ // 0 < k},
          ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w₂ ε k.1 s x))
        atTop (nhds (GKEK.Raw.hitTime (fun k t y => w₂ ε k t y) x)) ∧
      GKEK.Raw.hitTime (fun k t y => w₁ ε k t y) x =
        GKEK.Raw.hitTime (fun k t y => w₂ ε k t y) x := by
  intro ε hε x hx
  have hsel₁ := tSelectionOrderedLimits U qa qb hU γ ε hγ hε lam hlevel B hB
    (fun k t y => w₁ ε k t y) (fun k hk => hw₁ ε hε k hk)
  have hsel₂ := tSelectionOrderedLimits U qa qb hU γ ε hγ hε lam hlevel B hB
    (fun k t y => w₂ ε k t y) (fun k hk => hw₂ ε hε k hk)
  have hinner (t : ℝ≥0) :
      (⨅ k : {k : ℝ // 0 < k},
        ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w₁ ε k.1 s x)) =
      ⨅ k : {k : ℝ // 0 < k},
        ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w₂ ε k.1 s x) :=
    hittimeSelectionInnerEq U qa qb hU γ hγ lam hlevel B hB w₁ w₂ hw₁ hw₂ ε hε t x
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    refine ⟨?_, ?_⟩
    · simpa using (hsel₁.2.2.1 t x).2.2
    · simpa using (hsel₂.2.2.1 t x).2.2
  · exact hsel₁.2.2.2.2 x
  · exact hsel₂.2.2.2.2 x
  · calc
      GKEK.Raw.hitTime (fun k t y => w₁ ε k t y) x =
          ⨆ t : ℝ≥0, ⨅ k : {k : ℝ // 0 < k},
            ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w₁ ε k.1 s x) :=
        ekSelectedTime (fun k t y => w₁ ε k t y) x
      _ = ⨆ t : ℝ≥0, ⨅ k : {k : ℝ // 0 < k},
            ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w₂ ε k.1 s x) := by
        apply iSup_congr
        intro t
        exact hinner t
      _ = GKEK.Raw.hitTime (fun k t y => w₂ ε k t y) x :=
        (ekSelectedTime (fun k t y => w₂ ε k t y) x).symm

end GKEK.Internal.Assembly

end
