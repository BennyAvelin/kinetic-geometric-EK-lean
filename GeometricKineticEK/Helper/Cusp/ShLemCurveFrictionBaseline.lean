/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Helper.Std.StdPicardLindelof
public import GeometricKineticEK.Helper.Cusp.ShLemProfilePositiveIncreasing

/-!
# Friction-only cusp centerline

The friction baseline step in the proof of Lemma (sh:lem:curve). The friction-only scalar ODE is
solved after clipping its square-root argument to a fixed positive interval. A priori comparison
estimates show that the selected solution never reaches either clipping boundary on the common
positive interval. -/

@[expose] public noncomputable section

open Filter Set Topology ODE
open scoped NNReal

namespace GKEK.Internal.Cusp

private def cuspFrictionClip (lo hi x : ℝ) : ℝ := min (max x lo) hi

private def cuspFrictionField (f : ℝ → ℝ) (γ lo hi t x : ℝ) : ℝ :=
  -γ * Real.sqrt (2 * cuspFrictionClip lo hi (x + f t))

private theorem cuspFrictionSqrtLipschitzOn {a b : ℝ} (ha : 0 < a) :
    LipschitzOnWith (1 / (2 * Real.sqrt a)).toNNReal Real.sqrt (Icc a b) := by
  refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f := Real.sqrt) (f' := fun x => 1 / (2 * Real.sqrt x))
    (s := Icc a b) (convex_Icc a b) ?_ ?_
  · intro x hx
    exact (Real.hasDerivAt_sqrt (ne_of_gt (ha.trans_le hx.1))).hasDerivWithinAt
  · intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    have hden : 2 * Real.sqrt a ≤ 2 * Real.sqrt x := by
      nlinarith [Real.sqrt_le_sqrt hx.1]
    have hdenpos : 0 < 2 * Real.sqrt a := by positivity
    have hfrac : (1 / (2 * Real.sqrt x) : ℝ) ≤ 1 / (2 * Real.sqrt a) := by
      simpa only [one_div] using inv_anti₀ hdenpos hden
    have hnorm : ‖(1 / (2 * Real.sqrt x) : ℝ)‖ ≤ 1 / (2 * Real.sqrt a) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hfrac
    apply NNReal.coe_le_coe.mpr
    change ‖(1 / (2 * Real.sqrt x) : ℝ)‖ ≤
      ((1 / (2 * Real.sqrt a)).toNNReal : ℝ)
    rw [Real.coe_toNNReal _ (by positivity)]
    exact hnorm

private theorem cuspFrictionClipLipschitz (lo hi : ℝ) :
    LipschitzWith 1 (fun x : ℝ => cuspFrictionClip lo hi x) := by
  simpa [cuspFrictionClip] using
    (LipschitzWith.id.max_const lo).min_const hi

private theorem cuspFrictionFieldLipschitz (f : ℝ → ℝ) (γ lo hi t : ℝ)
    (hγ : 0 < γ) (hlo : 0 < lo) (hlohi : lo ≤ hi) :
    LipschitzWith (γ / Real.sqrt (2 * lo)).toNNReal
      (cuspFrictionField f γ lo hi t) := by
  let clip := cuspFrictionClip lo hi
  have hclip : LipschitzWith 1 clip := cuspFrictionClipLipschitz lo hi
  have hsqrt := cuspFrictionSqrtLipschitzOn (a := 2 * lo) (b := 2 * hi) (by positivity)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hxclip : clip (x + f t) ∈ Icc lo hi := by
    constructor
    · dsimp [clip, cuspFrictionClip]
      exact le_min (le_max_right _ _) hlohi
    · exact min_le_right _ _
  have hyclip : clip (y + f t) ∈ Icc lo hi := by
    constructor
    · dsimp [clip, cuspFrictionClip]
      exact le_min (le_max_right _ _) hlohi
    · exact min_le_right _ _
  have hxarg : 2 * clip (x + f t) ∈ Icc (2 * lo) (2 * hi) := by
    constructor <;> nlinarith [hxclip.1, hxclip.2]
  have hyarg : 2 * clip (y + f t) ∈ Icc (2 * lo) (2 * hi) := by
    constructor <;> nlinarith [hyclip.1, hyclip.2]
  have hroot := hsqrt.dist_le_mul _ hxarg _ hyarg
  have hclipDist : dist (clip (x + f t)) (clip (y + f t)) ≤ dist x y := by
    calc
      dist (clip (x + f t)) (clip (y + f t)) ≤ dist (x + f t) (y + f t) := by
        simpa only [NNReal.coe_one, one_mul] using hclip.dist_le_mul (x + f t) (y + f t)
      _ = dist x y := by rw [dist_add_right]
  have hargDist : dist (2 * clip (x + f t)) (2 * clip (y + f t)) =
      2 * dist (clip (x + f t)) (clip (y + f t)) := by
    rw [Real.dist_eq, Real.dist_eq]
    rw [show 2 * clip (x + f t) - 2 * clip (y + f t) =
      2 * (clip (x + f t) - clip (y + f t)) by ring]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hscale : dist (2 * clip (x + f t)) (2 * clip (y + f t)) ≤ 2 * dist x y := by
    rw [hargDist]
    exact mul_le_mul_of_nonneg_left hclipDist (by norm_num)
  have hroot' : dist (Real.sqrt (2 * clip (x + f t)))
      (Real.sqrt (2 * clip (y + f t))) ≤
        (1 / (2 * Real.sqrt (2 * lo))).toNNReal * (2 * dist x y) :=
    (hroot.trans (by
      calc
        _ ≤ (1 / (2 * Real.sqrt (2 * lo))).toNNReal *
            (2 * dist x y) :=
              mul_le_mul_of_nonneg_left hscale (by positivity)))
  have hfieldDist : dist (cuspFrictionField f γ lo hi t x)
      (cuspFrictionField f γ lo hi t y) ≤
        (γ / Real.sqrt (2 * lo)).toNNReal * dist x y := by
    have hdistEq : dist (cuspFrictionField f γ lo hi t x)
        (cuspFrictionField f γ lo hi t y) = γ * dist
          (Real.sqrt (2 * clip (x + f t))) (Real.sqrt (2 * clip (y + f t))) := by
      change |(-γ * Real.sqrt (2 * clip (x + f t))) -
        (-γ * Real.sqrt (2 * clip (y + f t)))| = γ *
          |Real.sqrt (2 * clip (x + f t)) - Real.sqrt (2 * clip (y + f t))|
      rw [show (-γ * Real.sqrt (2 * clip (x + f t))) -
        (-γ * Real.sqrt (2 * clip (y + f t))) =
          -γ * (Real.sqrt (2 * clip (x + f t)) -
            Real.sqrt (2 * clip (y + f t))) by ring]
      rw [abs_mul, abs_neg, abs_of_pos hγ]
    calc
      dist (cuspFrictionField f γ lo hi t x) (cuspFrictionField f γ lo hi t y)
          = γ * dist (Real.sqrt (2 * clip (x + f t)))
              (Real.sqrt (2 * clip (y + f t))) := hdistEq
      _ ≤ γ * ((1 / (2 * Real.sqrt (2 * lo))).toNNReal : ℝ) * (2 * dist x y) := by
        calc
          γ * dist (Real.sqrt (2 * clip (x + f t)))
              (Real.sqrt (2 * clip (y + f t))) ≤
              γ * ((1 / (2 * Real.sqrt (2 * lo))).toNNReal : ℝ) * (2 * dist x y) := by
                have h := mul_le_mul_of_nonneg_left hroot' hγ.le
                nlinarith [h]
          _ = γ * ((1 / (2 * Real.sqrt (2 * lo))).toNNReal : ℝ) * (2 * dist x y) := rfl
      _ = (γ / Real.sqrt (2 * lo)).toNNReal * dist x y := by
        rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
        field_simp
  exact hfieldDist

private theorem cuspFrictionClippedSolution (f : ℝ → ℝ) (hf : Continuous f)
    (P γ ε δ lo hi : ℝ) (hγ : 0 < γ) (hδ : 0 < δ)
    (hlo : 0 < lo) (hlohi : lo ≤ hi) (hhi : 0 < hi) :
    ∃ E : ℝ → ℝ, E 0 = ε * P ^ 2 / 2 ∧
      ∀ t ∈ Icc (-1 : ℝ) (δ + 1),
        HasDerivWithinAt E (cuspFrictionField f γ lo hi t (E t))
          (Icc (-1 : ℝ) (δ + 1)) t := by
  let T : Set ℝ := Icc (-1 : ℝ) (δ + 1)
  let initial : ℝ := ε * P ^ 2 / 2
  let speed : ℝ := γ * Real.sqrt (2 * hi)
  let radius : ℝ := speed * max (δ + 1) 1 + 1
  have hTpos : -1 < δ + 1 := by linarith
  have hinitialT : (0 : ℝ) ∈ T := by
    simp only [T, mem_Icc]
    constructor <;> linarith
  have hradius : 0 < radius := by dsimp [radius]; positivity
  have hspeed : 0 < speed := by dsimp [speed]; positivity
  let t₀ : Icc (-1 : ℝ) (δ + 1) := ⟨0, hinitialT⟩
  let a : ℝ≥0 := ⟨radius, le_of_lt hradius⟩
  let L : ℝ≥0 := ⟨speed, le_of_lt hspeed⟩
  let K : ℝ≥0 := (γ / Real.sqrt (2 * lo)).toNNReal
  have hfJoint : ContinuousOn
      (fun z : ℝ × ℝ => cuspFrictionField f γ lo hi z.1 z.2)
      (Icc (-1 : ℝ) (δ + 1) ×ˢ (Set.univ : Set ℝ)) := by
    unfold cuspFrictionField cuspFrictionClip
    fun_prop (disch := exact hf.continuousOn)
  have hfieldLip : ∀ t, LipschitzWith K (cuspFrictionField f γ lo hi t) := by
    intro t
    simpa [K] using cuspFrictionFieldLipschitz f γ lo hi t hγ hlo hlohi
  have hPL : IsPicardLindelof (fun t x => cuspFrictionField f γ lo hi t x)
      t₀ initial a 0 L K := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      exact LipschitzOnWith.of_dist_le_mul
        (fun y _ z _ => (hfieldLip t).dist_le_mul y z)
    · intro x hx
      have hxmap : MapsTo (fun t : ℝ => (t, x)) (Icc (-1 : ℝ) (δ + 1))
          (Icc (-1 : ℝ) (δ + 1) ×ˢ (Set.univ : Set ℝ)) := by
        intro t ht
        exact ⟨ht, Set.mem_univ x⟩
      exact hfJoint.comp (continuousOn_id.prodMk continuousOn_const) hxmap
    · intro t ht x hx
      have hclip : cuspFrictionClip lo hi (x + f t) ≤ hi := min_le_right _ _
      have hroot : Real.sqrt (2 * cuspFrictionClip lo hi (x + f t)) ≤ Real.sqrt (2 * hi) :=
        Real.sqrt_le_sqrt (by nlinarith [hclip])
      have hnorm : ‖cuspFrictionField f γ lo hi t x‖ =
          γ * Real.sqrt (2 * cuspFrictionClip lo hi (x + f t)) := by
        rw [cuspFrictionField, Real.norm_eq_abs, abs_mul, abs_neg,
          abs_of_pos hγ, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [hnorm]
      calc
        γ * Real.sqrt (2 * cuspFrictionClip lo hi (x + f t))
            ≤ γ * Real.sqrt (2 * hi) := mul_le_mul_of_nonneg_left hroot hγ.le
        _ = speed := rfl
    · change (L : ℝ) * max ((δ + 1) - (t₀ : ℝ)) ((t₀ : ℝ) - (-1)) ≤
        (a : ℝ) - (0 : ℝ)
      rw [show (t₀ : ℝ) = 0 by rfl]
      simp only [sub_zero, zero_sub]
      norm_num only [neg_neg] at *
      have hmax : max (δ + 1) 1 = δ + 1 := max_eq_left (by linarith)
      have hcond : speed * max (δ + 1) 1 ≤ radius := by
        dsimp [radius]
        rw [hmax]
        exact le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)
      change speed * max (δ + 1) 1 ≤ radius
      exact hcond
  obtain ⟨E, hEzero, hEderiv⟩ :=
    IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀ hPL
  exact ⟨E, hEzero, hEderiv⟩

private theorem cuspFrictionBaselineAtTemperature (f : ℝ → ℝ) (hf : Continuous f)
    (P γ ε δ m D K : ℝ) (hP : 0 < P) (hγ : 0 < γ) (hε : 0 < ε)
    (hε1 : ε < 1) (hδ : 0 < δ) (hm : 0 < m)
    (hmP : m ≤ P ^ 2 / 2) (hm1 : m ≤ 1)
    (hDP : P ^ 2 / 2 ≤ D) (hD1 : 1 ≤ D)
    (hmono : MonotoneOn f (Icc 0 δ))
    (hnonneg : ∀ t ∈ Icc 0 δ, 0 ≤ f t)
    (hsharp : ∀ t ∈ Ioc 0 δ, K < f t / t ^ 2)
    (hK : K = 4 * γ ^ 2 * (2 * D) / m ^ 2) :
    ∃ E : ℝ → ℝ,
      E 0 = ε * P ^ 2 / 2 ∧
      ∀ t ∈ Icc 0 δ,
        HasDerivAt E (-γ * Real.sqrt (2 * (E t + f t))) t ∧
          m * (ε + f t) ≤ 2 * (E t + f t) ∧
          2 * (E t + f t) ≤ 2 * D * (ε + f t) := by
  let lo : ℝ := m / 4 * ε
  let hi : ℝ := P ^ 2 / 2 + f δ + 1
  have hlo : 0 < lo := by dsimp [lo]; positivity
  have hhi : 0 < hi := by
    dsimp [hi]
    have hfd := hnonneg δ ⟨le_of_lt hδ, le_rfl⟩
    positivity
  have hlohi : lo ≤ hi := by
    dsimp [lo, hi]
    have hfd := hnonneg δ ⟨le_of_lt hδ, le_rfl⟩
    nlinarith [hε1, hm1, hP]
  obtain ⟨E, hEzero, hEclipped⟩ :=
    cuspFrictionClippedSolution f hf P γ ε δ lo hi hγ hδ hlo hlohi hhi
  have hEderivAt : ∀ t ∈ Icc 0 δ,
      HasDerivAt E (cuspFrictionField f γ lo hi t (E t)) t := by
    intro t ht
    have htwide : t ∈ Icc (-1 : ℝ) (δ + 1) := by
      constructor <;> linarith [ht.1, ht.2]
    have hwideLeft : -1 < t := by linarith [ht.1]
    have hwideRight : t < δ + 1 := by linarith [ht.2]
    exact (hEclipped t htwide).hasDerivAt (Icc_mem_nhds hwideLeft hwideRight)
  have hEcont : ContinuousOn E (Icc 0 δ) := by
    intro t ht
    exact (hEderivAt t ht).continuousAt.continuousWithinAt
  have hanti : AntitoneOn E (Icc 0 δ) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 δ) hEcont
    · intro t ht
      have htIcc : t ∈ Icc 0 δ := interior_subset ht
      exact (hEderivAt t htIcc).hasDerivWithinAt.mono (Set.subset_univ _)
    · intro t ht
      change -γ * Real.sqrt (2 * cuspFrictionClip lo hi (E t + f t)) ≤ 0
      calc
        -γ * Real.sqrt (2 * cuspFrictionClip lo hi (E t + f t)) =
            -(γ * Real.sqrt (2 * cuspFrictionClip lo hi (E t + f t))) := by ring
        _ ≤ 0 := neg_nonpos.mpr (mul_nonneg hγ.le (Real.sqrt_nonneg _))
  have hEle : ∀ t ∈ Icc 0 δ, E t ≤ ε * P ^ 2 / 2 := by
    intro t ht
    have h := hanti ⟨le_rfl, le_of_lt hδ⟩ ht ht.1
    rw [hEzero] at h
    exact h
  have hderivBound : ∀ t ∈ Icc 0 δ,
      ∀ s ∈ Icc 0 t,
        ‖cuspFrictionField f γ lo hi s (E s)‖ ≤
          γ * Real.sqrt (2 * D * (ε + f t)) := by
    intro t ht s hs
    have hsδ : s ∈ Icc 0 δ := ⟨hs.1, hs.2.trans ht.2⟩
    have hEs : E s ≤ ε * P ^ 2 / 2 := hEle s hsδ
    have hfs : f s ≤ f t := hmono hsδ ht hs.2
    have hsum : E s + f s ≤ D * (ε + f t) := by
      have hepsD : ε * (P ^ 2 / 2) ≤ D * ε := by
        nlinarith [mul_le_mul_of_nonneg_right hDP hε.le]
      have hepsD' : ε * P ^ 2 / 2 ≤ D * ε := by nlinarith [hepsD]
      have hfD : f s ≤ D * f t := by
        calc
          f s ≤ f t := hfs
          _ ≤ D * f t := by nlinarith [mul_le_mul_of_nonneg_right hD1 (hnonneg t ht)]
      calc
        E s + f s ≤ ε * P ^ 2 / 2 + D * f t := add_le_add hEs hfD
        _ ≤ D * ε + D * f t := add_le_add hepsD' le_rfl
        _ = D * (ε + f t) := by ring
    have hloD : lo ≤ D * (ε + f t) := by
      dsimp [lo]
      have hme : m / 4 ≤ D := by nlinarith [hm1, hD1]
      calc
        m / 4 * ε ≤ D * ε := mul_le_mul_of_nonneg_right hme hε.le
        _ ≤ D * (ε + f t) := by
          exact mul_le_mul_of_nonneg_left (by linarith [hnonneg t ht]) (by linarith [hD1])
    have hclip : cuspFrictionClip lo hi (E s + f s) ≤ D * (ε + f t) := by
      unfold cuspFrictionClip
      exact (min_le_left _ _).trans (max_le hsum hloD)
    have hclipArg : 2 * cuspFrictionClip lo hi (E s + f s) ≤
        2 * D * (ε + f t) := by nlinarith [hclip]
    have hroot : Real.sqrt (2 * cuspFrictionClip lo hi (E s + f s)) ≤
        Real.sqrt (2 * D * (ε + f t)) := Real.sqrt_le_sqrt hclipArg
    have hnorm : ‖cuspFrictionField f γ lo hi s (E s)‖ =
        γ * Real.sqrt (2 * cuspFrictionClip lo hi (E s + f s)) := by
      rw [cuspFrictionField, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_pos hγ, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left hroot hγ.le
  have hquad : ∀ t ∈ Ioc 0 δ,
      γ ^ 2 * (2 * D) * t ^ 2 ≤ (m ^ 2 / 4) * (ε + f t) := by
    intro t ht
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht.1
    have hratio := (lt_div_iff₀ ht2).mp (hsharp t ht)
    have hscaled : γ ^ 2 * (2 * D) * t ^ 2 < (m ^ 2 / 4) * f t := by
      calc
        γ ^ 2 * (2 * D) * t ^ 2 = (m ^ 2 / 4) *
            ((4 * γ ^ 2 * (2 * D) / m ^ 2) * t ^ 2) := by
              field_simp [ne_of_gt hm]
        _ < (m ^ 2 / 4) * f t := by
          rw [hK] at hratio
          exact mul_lt_mul_of_pos_left hratio (by positivity)
    have hftnonneg := hnonneg t ⟨le_of_lt ht.1, ht.2⟩
    have := mul_le_mul_of_nonneg_left (show f t ≤ ε + f t by linarith)
      (show 0 ≤ m ^ 2 / 4 by positivity)
    nlinarith
  have hloss : ∀ t ∈ Icc 0 δ,
      ε * P ^ 2 / 2 - E t ≤ (m / 2) * (ε + f t) := by
    intro t ht
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := E) (f' := fun s => cuspFrictionField f γ lo hi s (E s))
      (s := Icc 0 t)
      (fun s hs => (hEderivAt s ⟨hs.1, hs.2.trans ht.2⟩).hasDerivWithinAt.mono
        (Icc_subset_Icc le_rfl ht.2))
      (fun s hs => hderivBound t ht s hs)
      (convex_Icc 0 t) (⟨le_rfl, ht.1⟩) (⟨ht.1, le_rfl⟩)
    have hmv' : |E 0 - E t| ≤ (γ * Real.sqrt (2 * D * (ε + f t))) * t := by
      simpa [Real.norm_eq_abs, abs_of_nonneg ht.1, abs_sub_comm] using hmv
    have hsmall : (γ * Real.sqrt (2 * D * (ε + f t))) * t ≤
        (m / 2) * (ε + f t) := by
      by_cases htzero : t = 0
      · have hfzero : 0 ≤ f 0 := hnonneg 0 ⟨le_rfl, le_of_lt hδ⟩
        simp [htzero]
        positivity
      · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htzero)
        have hquad' : γ ^ 2 * (2 * D) * t ^ 2 ≤
            (m ^ 2 / 4) * (ε + f t) := hquad t ⟨htpos, ht.2⟩
        have hftnonneg := hnonneg t ⟨le_of_lt htpos, ht.2⟩
        have hsumpos : 0 < ε + f t := by linarith
        have hquadMul := mul_le_mul_of_nonneg_right hquad' (le_of_lt hsumpos)
        have hsqrtSq : Real.sqrt (2 * D * (ε + f t)) ^ 2 =
            2 * D * (ε + f t) := Real.sq_sqrt (by positivity)
        have hsq : ((γ * Real.sqrt (2 * D * (ε + f t))) * t) ^ 2 ≤
            ((m / 2) * (ε + f t)) ^ 2 := by
          calc
            ((γ * Real.sqrt (2 * D * (ε + f t))) * t) ^ 2 =
                γ ^ 2 * (2 * D) * t ^ 2 * (ε + f t) := by
                  rw [mul_pow, mul_pow, hsqrtSq]
                  ring
            _ ≤ ((m / 2) * (ε + f t)) ^ 2 := by
                  nlinarith [hquadMul]
        have hleft : 0 ≤ (γ * Real.sqrt (2 * D * (ε + f t))) * t := by positivity
        have hright : 0 ≤ (m / 2) * (ε + f t) := by positivity
        exact (sq_le_sq₀ hleft hright).mp hsq
    rw [hEzero] at hmv'
    exact (le_abs_self _).trans (hmv'.trans hsmall)
  have henergyLower : ∀ t ∈ Icc 0 δ,
      (m / 2) * (ε + f t) ≤ E t + f t := by
    intro t ht
    have hbase : m * (ε + f t) ≤ ε * P ^ 2 / 2 + f t := by
      have hcoef : ε * m ≤ ε * (P ^ 2 / 2) := mul_le_mul_of_nonneg_left hmP hε.le
      have hfterm : m * f t ≤ f t := by
        nlinarith [mul_le_mul_of_nonneg_right hm1 (hnonneg t ht)]
      nlinarith
    have hloss := hloss t ht
    have hsum := hnonneg t ht
    linarith
  refine ⟨E, hEzero, fun t ht => ?_⟩
  have henergyLo := henergyLower t ht
  have hEbound := hEle t ht
  have hfbound : f t ≤ f δ :=
    hmono ht ⟨le_of_lt hδ, le_rfl⟩ ht.2
  have hrawLo : lo ≤ E t + f t := by
    dsimp [lo]
    have hepsf : ε ≤ ε + f t := by linarith [hnonneg t ht]
    calc
      m / 4 * ε ≤ m / 2 * ε := by nlinarith [hm, hε]
      _ ≤ m / 2 * (ε + f t) := by
        exact mul_le_mul_of_nonneg_left hepsf (by positivity)
      _ ≤ E t + f t := henergyLo
  have hrawHi : E t + f t ≤ hi := by
    dsimp [hi]
    have hinit : ε * (P ^ 2 / 2) ≤ P ^ 2 / 2 := by
      calc
        ε * (P ^ 2 / 2) ≤ 1 * (P ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hε1.le (by positivity)
        _ = P ^ 2 / 2 := by ring
    have hEbound' : E t ≤ ε * (P ^ 2 / 2) := by
      calc
        E t ≤ ε * P ^ 2 / 2 := hEbound
        _ = ε * (P ^ 2 / 2) := by ring
    calc
      E t + f t ≤ ε * (P ^ 2 / 2) + f δ := add_le_add hEbound' hfbound
      _ ≤ P ^ 2 / 2 + f δ + 1 := by linarith
  have hclipEq : cuspFrictionClip lo hi (E t + f t) = E t + f t := by
    unfold cuspFrictionClip
    rw [max_eq_left hrawLo, min_eq_left hrawHi]
  refine ⟨?_, ?_, ?_⟩
  · have h := hEderivAt t ht
    simpa [cuspFrictionField, hclipEq] using h
  · calc
      m * (ε + f t) = 2 * ((m / 2) * (ε + f t)) := by ring
      _ ≤ 2 * (E t + f t) := mul_le_mul_of_nonneg_left henergyLo (by norm_num)
  · have hupper : E t + f t ≤ D * (ε + f t) := by
      have hepsD : ε * (P ^ 2 / 2) ≤ D * ε := by
        calc
          ε * (P ^ 2 / 2) ≤ ε * D := mul_le_mul_of_nonneg_left hDP hε.le
          _ = D * ε := by ring
      have hfD : f t ≤ D * f t := by
        simpa using mul_le_mul_of_nonneg_right hD1 (hnonneg t ht)
      have hEbound' : E t ≤ ε * (P ^ 2 / 2) := by
        calc
          E t ≤ ε * P ^ 2 / 2 := hEbound
          _ = ε * (P ^ 2 / 2) := by ring
      calc
        E t + f t ≤ ε * (P ^ 2 / 2) + f t := add_le_add hEbound' le_rfl
        _ ≤ D * ε + D * f t := add_le_add hepsD hfD
        _ = D * (ε + f t) := by ring
    calc
      2 * (E t + f t) ≤ 2 * (D * (ε + f t)) :=
        mul_le_mul_of_nonneg_left hupper (by norm_num)
      _ = 2 * D * (ε + f t) := by ring

/-- The friction baseline step in the proof of Lemma (sh:lem:curve): the friction-only energy curve
has a common positive-speed interval and uniform two-sided bounds for all small positive
temperatures. -/
theorem cuspFrictionBaseline (f : ℝ → ℝ)
    (hfConvex : ConvexOn ℝ Set.univ f) (hf0 : f 0 = 0)
    (hfNonneg : ∀ t, 0 ≤ f t)
    (hsharp : Filter.Tendsto (fun t : ℝ => f t / t ^ 2)
      (nhdsWithin 0 (Ioi 0)) atTop)
    (P γ : ℝ) (hP : 0 < P) (hγ : 0 < γ) :
    ∃ δ₀ c C ε₀, ∃ E0 : ℝ → ℝ → ℝ,
      0 < δ₀ ∧ 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧
      ∀ ε ∈ Ioo 0 ε₀,
        E0 ε 0 = ε * P ^ 2 / 2 ∧
        (∀ t ∈ Icc 0 δ₀,
          HasDerivAt (E0 ε) (-γ * Real.sqrt (2 * (E0 ε t + f t))) t) ∧
        ∀ t ∈ Icc 0 δ₀,
          c * (ε + f t) ≤ 2 * (E0 ε t + f t) ∧
          2 * (E0 ε t + f t) ≤ C * (ε + f t) := by
  have hfcontOn : ContinuousOn f Set.univ := hfConvex.continuousOn isOpen_univ
  have hfcont : Continuous f := continuousOn_univ.mp hfcontOn
  let m : ℝ := min (P ^ 2 / 2) 1
  let D : ℝ := max (P ^ 2 / 2) 1
  let C : ℝ := 2 * D
  let K : ℝ := 4 * γ ^ 2 * C / m ^ 2
  have hm : 0 < m := by
    dsimp [m]
    positivity
  have hmP : m ≤ P ^ 2 / 2 := by dsimp [m]; exact min_le_left _ _
  have hm1 : m ≤ 1 := by dsimp [m]; exact min_le_right _ _
  have hDpos : 0 < D := by
    dsimp [D]
    positivity
  have hDP : P ^ 2 / 2 ≤ D := by dsimp [D]; exact le_max_left _ _
  have hD1 : 1 ≤ D := by dsimp [D]; exact le_max_right _ _
  have hC : 0 < C := by dsimp [C]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hKformula : K = 4 * γ ^ 2 * (2 * D) / m ^ 2 := by
    dsimp [K, C]
  have hsharpNear : {t : ℝ | K < f t / t ^ 2} ∈ nhdsWithin 0 (Ioi 0) :=
    hsharp.eventually_gt_atTop K
  obtain ⟨δ₁, hδ₁mem, hδ₁subset⟩ :=
    (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset (a := (0 : ℝ)) (u' := 1)
      (s := {t : ℝ | K < f t / t ^ 2}) (by norm_num)).mp hsharpNear
  let δ₀ : ℝ := δ₁ / 2
  have hδ₁pos : 0 < δ₁ := hδ₁mem.1
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; linarith
  have hδ₀lt : δ₀ < δ₁ := by dsimp [δ₀]; linarith
  have hratio : ∀ t ∈ Ioc 0 δ₀, K < f t / t ^ 2 := by
    intro t ht
    apply hδ₁subset
    exact ⟨ht.1, lt_of_le_of_lt ht.2 hδ₀lt⟩
  have hmono : MonotoneOn f (Icc 0 δ₀) := by
    intro s hs t ht hst
    by_cases hs0 : s = 0
    · subst s
      simpa [hf0] using hfNonneg t
    · have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have htpos : 0 < t := lt_of_lt_of_le hspos hst
      have hsecant := hfConvex.secant_mono (a := 0) (x := s) (y := t)
        (Set.mem_univ 0) (Set.mem_univ s) (Set.mem_univ t)
        (ne_of_gt hspos) (ne_of_gt htpos) hst
      have hsecant' : f s / s ≤ f t / t := by simpa [hf0] using hsecant
      have hcross : f s * t ≤ f t * s :=
        (div_le_div_iff₀ hspos htpos).mp hsecant'
      have hfirst : f s * s ≤ f s * t :=
        mul_le_mul_of_nonneg_left hst (hfNonneg s)
      exact le_of_mul_le_mul_right (hfirst.trans hcross) hspos
  have hnonneg : ∀ t ∈ Icc 0 δ₀, 0 ≤ f t := fun t _ => hfNonneg t
  have hsolutions : ∀ ε, ε ∈ Ioo 0 (1 : ℝ) →
      ∃ E : ℝ → ℝ,
        E 0 = ε * P ^ 2 / 2 ∧
        (∀ t ∈ Icc 0 δ₀,
          HasDerivAt E (-γ * Real.sqrt (2 * (E t + f t))) t) ∧
        ∀ t ∈ Icc 0 δ₀,
          m * (ε + f t) ≤ 2 * (E t + f t) ∧
          2 * (E t + f t) ≤ C * (ε + f t) := by
    intro ε hε
    have htemp := cuspFrictionBaselineAtTemperature f hfcont P γ ε δ₀ m D K
      hP hγ hε.1 hε.2 hδ₀ hm hmP hm1 hDP hD1 hmono hnonneg hratio hKformula
    refine ⟨htemp.choose, htemp.choose_spec.1, ?_⟩
    refine ⟨?_, ?_⟩
    · intro t ht
      exact (htemp.choose_spec.2 t ht).1
    · intro t ht
      exact (htemp.choose_spec.2 t ht).2
  let E0 : ℝ → ℝ → ℝ := fun ε t =>
    if hε : ε ∈ Ioo 0 (1 : ℝ) then Classical.choose (hsolutions ε hε) t else 0
  refine ⟨δ₀, m, C, 1, E0, hδ₀, hm, hC, by norm_num, ?_⟩
  intro ε hε
  have hsol := Classical.choose_spec (hsolutions ε hε)
  have hEzero : E0 ε 0 = ε * P ^ 2 / 2 := by
    simp only [E0, dite_eq_left hε]
    exact hsol.1
  have hEprops :
      (∀ t ∈ Icc 0 δ₀,
        HasDerivAt (E0 ε) (-γ * Real.sqrt (2 * (E0 ε t + f t))) t) ∧
      ∀ t ∈ Icc 0 δ₀,
        m * (ε + f t) ≤ 2 * (E0 ε t + f t) ∧
        2 * (E0 ε t + f t) ≤ C * (ε + f t) := by
    simpa only [E0, dite_eq_left hε] using hsol.2
  exact ⟨hEzero, hEprops.1, hEprops.2⟩

end GKEK.Internal.Cusp
