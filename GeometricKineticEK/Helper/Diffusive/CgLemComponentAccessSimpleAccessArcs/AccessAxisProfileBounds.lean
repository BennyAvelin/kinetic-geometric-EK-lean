/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Convex.Continuous

/-!
# Bounds for the access profile along the bridge axis
-/

@[expose] public section

namespace GKEK.Internal.Diffusive

open Set

private theorem accessAxisProfileOldEndpointValues {g : ℝ → ℝ} {R l u : ℝ}
    (hg : ConvexOn ℝ univ g) (hold : {s | g s < R} = Ioo l u) (hlu : l < u) :
    g l = R ∧ g u = R := by
  have hcont : Continuous g := by
    rw [← continuousOn_univ]
    exact hg.continuousOn isOpen_univ
  have hclosed : IsClosed {x | g x ≤ R} := isClosed_Iic.preimage hcont
  have hinside : Ioo l u ⊆ {x | g x ≤ R} := by
    intro x hx
    have hx' : x ∈ {s | g s < R} := by rw [hold]; exact hx
    change g x < R at hx'
    exact le_of_lt hx'
  have hlclose : l ∈ closure (Ioo l u) := by
    rw [closure_Ioo (ne_of_lt hlu)]
    exact ⟨le_rfl, le_of_lt hlu⟩
  have huclose : u ∈ closure (Ioo l u) := by
    rw [closure_Ioo (ne_of_lt hlu)]
    exact ⟨le_of_lt hlu, le_rfl⟩
  have hleL : g l ≤ R := by
    have hmem := closure_minimal hinside hclosed hlclose
    exact hmem
  have hleU : g u ≤ R := by
    have hmem := closure_minimal hinside hclosed huclose
    exact hmem
  have hgeL : R ≤ g l := by
    by_contra h
    have hgl : g l < R := lt_of_not_ge h
    have hl : l ∈ Ioo l u := by rw [← hold]; exact hgl
    exact (not_lt_of_ge le_rfl) hl.1
  have hgeU : R ≤ g u := by
    by_contra h
    have hgu : g u < R := lt_of_not_ge h
    have hu : u ∈ Ioo l u := by rw [← hold]; exact hgu
    exact (not_lt_of_ge le_rfl) hu.2
  exact ⟨le_antisymm hleL hgeL, le_antisymm hleU hgeU⟩

private theorem accessAxisProfileStrictAntitoneLeft {g : ℝ → ℝ}
    (hg : ConvexOn ℝ univ g) (hg0 : g 0 = 0)
    {x y : ℝ} (hx : x < 0) (hxy : x < y) (hy : y < 0) (hgy : 0 < g y) :
    g y < g x := by
  let θ : ℝ := (y - x) / (-x)
  have hden : 0 < -x := neg_pos.mpr hx
  have hθpos : 0 < θ := by
    dsimp [θ]
    exact div_pos (sub_pos.mpr hxy) hden
  have hθlt : θ < 1 := by
    dsimp [θ]
    rw [div_lt_one₀ hden]
    nlinarith [hy]
  have hprod : θ * (-x) = y - x := by
    dsimp [θ]
    field_simp [ne_of_lt hx]
  have hcomb : (1 - θ) * x = y := by
    calc
      (1 - θ) * x = x + θ * (-x) := by ring
      _ = x + (y - x) := by rw [hprod]
      _ = y := by ring
  have hcv := hg.2 (Set.mem_univ x) (Set.mem_univ (0 : ℝ))
    (by linarith [hθlt]) (le_of_lt hθpos) (by ring : (1 - θ) + θ = 1)
  have hcv' : g y ≤ (1 - θ) * g x := by
    simpa [smul_eq_mul, hcomb, hg0] using hcv
  have hcoeff : 0 < 1 - θ := by linarith [hθlt]
  have hgx : 0 < g x := by
    by_contra h
    have hgx' : g x ≤ 0 := le_of_not_gt h
    have hmul : (1 - θ) * g x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hcoeff.le hgx'
    linarith
  have hmul : (1 - θ) * g x < g x := by
    calc
      (1 - θ) * g x < 1 * g x :=
        mul_lt_mul_of_pos_right (by linarith [hθpos]) hgx
      _ = g x := one_mul _
  exact lt_of_le_of_lt hcv' hmul

private theorem accessAxisProfileStrictMonotoneRight {g : ℝ → ℝ}
    (hg : ConvexOn ℝ univ g) (hg0 : g 0 = 0)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : 0 < y) (hgx : 0 < g x) :
    g x < g y := by
  let θ : ℝ := x / y
  have hθpos : 0 < θ := div_pos hx hy
  have hθlt : θ < 1 := by
    dsimp [θ]
    rw [div_lt_one₀ hy]
    exact hxy
  have hprod : θ * y = x := by
    dsimp [θ]
    field_simp [ne_of_gt hy]
  have hcv := hg.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ y)
    (by linarith [hθlt]) (le_of_lt hθpos) (by ring : (1 - θ) + θ = 1)
  have hcv' : g x ≤ θ * g y := by
    simpa [smul_eq_mul, hprod, hg0] using hcv
  have hcoeff : 0 < 1 - θ := by linarith [hθlt]
  have hgy : 0 < g y := by
    by_contra h
    have hgy' : g y ≤ 0 := le_of_not_gt h
    have hmul : θ * g y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθpos.le hgy'
    linarith
  have hmul : θ * g y < g y := by
    calc
      θ * g y < 1 * g y :=
        mul_lt_mul_of_pos_right (by linarith [hcoeff]) hgy
      _ = g y := one_mul _
  exact lt_of_le_of_lt hcv' hmul

private theorem accessAxisProfileLeftStrictGrowth {g : ℝ → ℝ}
    (hg : ConvexOn ℝ univ g) (hg0 : g 0 = 0) {l s t : ℝ}
    (hls : l < s) (hs : s < 0) (ht : 0 < t) (hgs : 0 < g s) :
    g s < g (s + t * (l - s)) := by
  have harg : s + t * (l - s) < s := by
    have hmul : t * (l - s) < 0 := mul_neg_of_pos_of_neg ht (sub_neg.mpr hls)
    linarith
  have hargneg : s + t * (l - s) < 0 := lt_trans harg hs
  exact accessAxisProfileStrictAntitoneLeft hg hg0 hargneg harg hs hgs

private theorem accessAxisProfileRightStrictGrowth {g : ℝ → ℝ}
    (hg : ConvexOn ℝ univ g) (hg0 : g 0 = 0) {s u t : ℝ}
    (hs : 0 < s) (hsu : s < u) (ht : 0 < t) (hgs : 0 < g s) :
    g s < g (s + t * (u - s)) := by
  have harg : s < s + t * (u - s) := by
    have hmul : 0 < t * (u - s) := mul_pos ht (sub_pos.mpr hsu)
    linarith
  have hargpos : 0 < s + t * (u - s) := lt_trans hs harg
  exact accessAxisProfileStrictMonotoneRight hg hg0 hs harg hargpos hgs

private theorem accessAxisProfileChordUpper {g : ℝ → ℝ}
    (hg : ConvexOn ℝ univ g) {a b t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    g (a + t * (b - a)) ≤ (1 - t) * g a + t * g b := by
  have hcv := hg.2 (Set.mem_univ a) (Set.mem_univ b)
    (by linarith [ht1]) ht0 (by ring : (1 - t) + t = 1)
  have harg : (1 - t) * a + t * b = a + t * (b - a) := by ring
  simpa [smul_eq_mul, harg] using hcv

private theorem accessAxisInterpolateMemIcc {a b t : ℝ}
    (hab : a ≤ b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    a + t * (b - a) ∈ Icc a b := by
  have hdiff : 0 ≤ b - a := sub_nonneg.mpr hab
  have hlow : 0 ≤ t * (b - a) := mul_nonneg ht0 hdiff
  have hup : 0 ≤ (1 - t) * (b - a) :=
    mul_nonneg (sub_nonneg.mpr ht1) hdiff
  constructor <;> nlinarith [hlow, hup]

private theorem accessAxisConvexCombinationBound {r R t : ℝ}
    (hrR : r < R) (ht1 : t ≤ 1) :
    (1 - t) * r + t * R ≤ R := by
  have hdiff : 0 ≤ R - r := sub_nonneg.mpr (le_of_lt hrR)
  calc
    (1 - t) * r + t * R = r + t * (R - r) := by ring
    _ ≤ r + 1 * (R - r) := by
      exact add_le_add_right (mul_le_mul_of_nonneg_right ht1 hdiff) r
    _ = R := by ring

/-- The simple access arcs step in the proof of Lemma (cg:lem:component-access): the old axis
endpoints bound the new radial segments, and the convex profile grows strictly away from the origin.
-/
theorem accessAxisProfileBounds {g : ℝ → ℝ} {R r sOldMinus sOldPlus sMinus sPlus : ℝ}
    (hg : ConvexOn ℝ univ g) (hg0 : g 0 = 0) (hr : 0 < r) (hrR : r < R)
    (hold : {s | g s < R} = Ioo sOldMinus sOldPlus)
    (hends : sMinus < 0 ∧ 0 < sPlus ∧ g sMinus = r ∧ g sPlus = r) :
    sOldMinus < sMinus ∧ sPlus < sOldPlus ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        sMinus + t * (sOldMinus - sMinus) ∈ Icc sOldMinus sMinus ∧
        sPlus + t * (sOldPlus - sPlus) ∈ Icc sPlus sOldPlus ∧
        g (sMinus + t * (sOldMinus - sMinus)) ∈ Icc r R ∧
        g (sPlus + t * (sOldPlus - sPlus)) ∈ Icc r R) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1,
        r < g (sMinus + t * (sOldMinus - sMinus)) ∧
        r < g (sPlus + t * (sOldPlus - sPlus))) := by
  have hsMinusSub : g sMinus < R := by rw [hends.2.2.1]; exact hrR
  have hsPlusSub : g sPlus < R := by rw [hends.2.2.2]; exact hrR
  have hsMinusOld : sOldMinus < sMinus := by
    have hm : sMinus ∈ Ioo sOldMinus sOldPlus := by
      rw [← hold]
      exact hsMinusSub
    exact hm.1
  have hsPlusOld : sPlus < sOldPlus := by
    have hm : sPlus ∈ Ioo sOldMinus sOldPlus := by
      rw [← hold]
      exact hsPlusSub
    exact hm.2
  have hOldValues := accessAxisProfileOldEndpointValues hg hold
    (lt_trans hsMinusOld (lt_trans hends.1 (lt_trans hends.2.1 hsPlusOld)))
  have hLeftLower : ∀ t ∈ Icc (0 : ℝ) 1,
      r ≤ g (sMinus + t * (sOldMinus - sMinus)) := by
    intro t ht
    by_cases ht0 : t = 0
    · rw [ht0]
      simp [hends.2.2.1]
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hstrict := accessAxisProfileLeftStrictGrowth hg hg0 hsMinusOld hends.1
        htpos (by rw [hends.2.2.1]; exact hr)
      rw [hends.2.2.1] at hstrict
      exact le_of_lt hstrict
  have hRightLower : ∀ t ∈ Icc (0 : ℝ) 1,
      r ≤ g (sPlus + t * (sOldPlus - sPlus)) := by
    intro t ht
    by_cases ht0 : t = 0
    · rw [ht0]
      simp [hends.2.2.2]
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hstrict := accessAxisProfileRightStrictGrowth hg hg0 hends.2.1 hsPlusOld
        htpos (by rw [hends.2.2.2]; exact hr)
      rw [hends.2.2.2] at hstrict
      exact le_of_lt hstrict
  have hLeftUpper : ∀ t ∈ Icc (0 : ℝ) 1,
      g (sMinus + t * (sOldMinus - sMinus)) ≤ R := by
    intro t ht
    have hchord := accessAxisProfileChordUpper hg ht.1 ht.2
      (a := sMinus) (b := sOldMinus)
    calc
      g (sMinus + t * (sOldMinus - sMinus)) ≤
          (1 - t) * g sMinus + t * g sOldMinus := hchord
      _ = (1 - t) * r + t * R := by rw [hends.2.2.1, hOldValues.1]
      _ ≤ R := accessAxisConvexCombinationBound hrR ht.2
  have hRightUpper : ∀ t ∈ Icc (0 : ℝ) 1,
      g (sPlus + t * (sOldPlus - sPlus)) ≤ R := by
    intro t ht
    have hchord := accessAxisProfileChordUpper hg ht.1 ht.2
      (a := sPlus) (b := sOldPlus)
    calc
      g (sPlus + t * (sOldPlus - sPlus)) ≤
          (1 - t) * g sPlus + t * g sOldPlus := hchord
      _ = (1 - t) * r + t * R := by rw [hends.2.2.2, hOldValues.2]
      _ ≤ R := accessAxisConvexCombinationBound hrR ht.2
  refine ⟨hsMinusOld, hsPlusOld, ?_, ?_⟩
  · intro t ht
    have hLeftPos := accessAxisInterpolateMemIcc hsMinusOld.le
      (show 0 ≤ 1 - t by linarith [ht.2])
      (show 1 - t ≤ 1 by linarith [ht.1])
    have hRightPos := accessAxisInterpolateMemIcc hsPlusOld.le ht.1 ht.2
    refine ⟨?_, hRightPos, ?_, ?_⟩
    · have hLeftEq : sMinus + t * (sOldMinus - sMinus) =
          sOldMinus + (1 - t) * (sMinus - sOldMinus) := by ring
      simpa only [hLeftEq] using hLeftPos
    · exact ⟨hLeftLower t ht, hLeftUpper t ht⟩
    · exact ⟨hRightLower t ht, hRightUpper t ht⟩
  · intro t ht
    have hLeft := accessAxisProfileLeftStrictGrowth hg hg0 hsMinusOld hends.1 ht.1
      (by rw [hends.2.2.1]; exact hr)
    have hRight := accessAxisProfileRightStrictGrowth hg hg0 hends.2.1 hsPlusOld ht.1
      (by rw [hends.2.2.2]; exact hr)
    rw [hends.2.2.1] at hLeft
    rw [hends.2.2.2] at hRight
    exact ⟨hLeft, hRight⟩

end GKEK.Internal.Diffusive
