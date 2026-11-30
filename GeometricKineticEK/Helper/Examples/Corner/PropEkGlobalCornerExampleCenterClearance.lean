/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.bridge
public import GeometricKineticEK.Frozen.Defs.cornerU
public import GeometricKineticEK.Frozen.Defs.Phase_mk
public import GeometricKineticEK.Frozen.Defs.Phase_p
public import GeometricKineticEK.Frozen.Defs.Phase_q

/-!
# Clearance of the corner minima from the bridge
-/

@[expose] public section

open Set Topology

namespace GKEK.Internal.Examples.Corner

private def centerClearanceCoordinate (x : GKEK.Phase 1) : ℝ :=
  WithLp.ofLp x.q 0

private theorem continuous_centerClearanceCoordinate :
    Continuous centerClearanceCoordinate := by
  change Continuous (fun x : GKEK.Phase 1 => WithLp.ofLp x.q 0)
  exact continuous_apply 0 |>.comp <|
    (PiLp.lipschitzWith_ofLp 2 _).continuous |>.comp <|
      continuous_fst.comp (WithLp.prod_lipschitzWith_ofLp 2 _ _).continuous

private theorem abs_lt_of_sq_lt {x a : ℝ} (ha : 0 ≤ a) (h : x ^ 2 < a ^ 2) :
    |x| < a := by
  by_contra hnot
  have hle : a ≤ |x| := le_of_not_gt hnot
  have hprod : 0 ≤ (|x| - a) * (|x| + a) :=
    mul_nonneg (sub_nonneg.mpr hle) (add_nonneg (abs_nonneg x) ha)
  have habsSq : |x| ^ 2 = x ^ 2 := sq_abs x
  nlinarith only [h, hprod, habsSq]

private theorem abs_lt_of_fourth_lt {x a : ℝ} (ha : 0 ≤ a)
    (h : |x| ^ 4 < a ^ 4) : |x| < a := by
  by_contra hnot
  have hle : a ≤ |x| := le_of_not_gt hnot
  have habs : 0 ≤ |x| := abs_nonneg x
  have hsq : a ^ 2 ≤ |x| ^ 2 := by
    have hprod : 0 ≤ (|x| - a) * (|x| + a) :=
      mul_nonneg (sub_nonneg.mpr hle) (add_nonneg habs ha)
    nlinarith only [hprod]
  have hpow : a ^ 4 ≤ |x| ^ 4 := by
    have hprod : 0 ≤ (|x| ^ 2 - a ^ 2) * (|x| ^ 2 + a ^ 2) :=
      mul_nonneg (sub_nonneg.mpr hsq) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    nlinarith only [hprod]
  linarith

private theorem cornerBridgeClosureCoordinateBound
    (γ : ℝ) (hγ : 0 < γ) (P : GKEK.Chart 1 ≃L[ℝ] GKEK.Phase 1)
    (hPq : ∀ (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)),
      WithLp.ofLp (P (WithLp.toLp 2 (s, y))).q 0 =
        (Real.sqrt (1 + γ ^ 2) / γ) * s -
          (1 / Real.sqrt (1 + γ ^ 2)) * WithLp.ofLp y 0)
    (rstar : ℝ) (hrsmall₁ : rstar < 1 / 1024)
    (hrsmall₂ : rstar < γ ^ 2 / 32) :
    closure (@GKEK.bridge 1 0 P
      ({s : ℝ | (Real.sqrt (1 + γ ^ 2) / γ) ^ 4 * s ^ 4 < 4 * rstar},
        {y : EuclideanSpace ℝ (Fin 1) |
          γ ^ 2 * (WithLp.ofLp y 0) ^ 2 / (2 * (1 + γ ^ 2)) < rstar})) ⊆
      {x : GKEK.Phase 1 |
        centerClearanceCoordinate x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)} := by
  let L : ℝ := Real.sqrt (1 + γ ^ 2)
  let α : ℝ := L / γ
  let IY : Set ℝ × Set (EuclideanSpace ℝ (Fin 1)) :=
    ({s : ℝ | α ^ 4 * s ^ 4 < 4 * rstar},
      {y : EuclideanSpace ℝ (Fin 1) |
        γ ^ 2 * (WithLp.ofLp y 0) ^ 2 / (2 * (1 + γ ^ 2)) < rstar})
  let C : Set (GKEK.Phase 1) :=
    {x | centerClearanceCoordinate x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)}
  have hL : 0 < L := by positivity
  have hLsq : L ^ 2 = 1 + γ ^ 2 := by
    dsimp [L]
    rw [Real.sq_sqrt (by positivity)]
  have hclosed : IsClosed C := by
    dsimp [C]
    exact isClosed_Icc.preimage continuous_centerClearanceCoordinate
  apply closure_minimal ?_ hclosed
  intro x hx
  change x ∈ (fun c : GKEK.Chart 1 => (0 : GKEK.Phase 1) + P c) ''
    (WithLp.toLp 2 '' (IY.1 ×ˢ IY.2)) at hx
  rcases hx with ⟨c, hc, rfl⟩
  rcases hc with ⟨⟨s, y⟩, hsy, rfl⟩
  rcases Set.mem_prod.mp hsy with ⟨hs, hy⟩
  change α ^ 4 * s ^ 4 < 4 * rstar at hs
  change γ ^ 2 * (WithLp.ofLp y 0) ^ 2 / (2 * (1 + γ ^ 2)) < rstar at hy
  have hquarticCutoff : 4 * rstar < (1 / 4 : ℝ) ^ 4 := by
    norm_num at hrsmall₁ ⊢
    linarith
  have hlongFourth : |α * s| ^ 4 < (1 / 4 : ℝ) ^ 4 := by
    have habs : |α * s| ^ 4 = (α * s) ^ 4 := by
      rw [← abs_pow]
      exact abs_of_nonneg (by positivity)
    rw [habs]
    calc
      (α * s) ^ 4 = α ^ 4 * s ^ 4 := by ring
      _ < 4 * rstar := hs
      _ < (1 / 4 : ℝ) ^ 4 := hquarticCutoff
  have hlong : |α * s| < 1 / 4 :=
    abs_lt_of_fourth_lt (by norm_num) hlongFourth
  let u : ℝ := (WithLp.ofLp y 0) / L
  have hcoef : γ ^ 2 * u ^ 2 / 2 =
      γ ^ 2 * (WithLp.ofLp y 0) ^ 2 / (2 * (1 + γ ^ 2)) := by
    dsimp [u]
    rw [← hLsq]
    field_simp [ne_of_gt hL]
  have htransScaled : γ ^ 2 * u ^ 2 / 2 < γ ^ 2 / 32 := by
    calc
      γ ^ 2 * u ^ 2 / 2 =
          γ ^ 2 * (WithLp.ofLp y 0) ^ 2 / (2 * (1 + γ ^ 2)) := hcoef
      _ < rstar := hy
      _ < γ ^ 2 / 32 := hrsmall₂
  have htransMul : γ ^ 2 * u ^ 2 < γ ^ 2 * (1 / 16 : ℝ) := by
    linarith only [htransScaled]
  have huSq : u ^ 2 < (1 / 4 : ℝ) ^ 2 := by
    have hcancel : (γ ^ 2 * u ^ 2) / γ ^ 2 <
        (γ ^ 2 * (1 / 16 : ℝ)) / γ ^ 2 :=
      (div_lt_div_iff_of_pos_right (sq_pos_of_pos hγ)).2 htransMul
    have hcancel' : u ^ 2 < 1 / 16 := by
      field_simp at hcancel
      nlinarith only [hcancel]
    norm_num at hcancel' ⊢
    exact hcancel'
  have htrans : |u| < 1 / 4 :=
    abs_lt_of_sq_lt (by norm_num) huSq
  have hbeta : (1 / L) * WithLp.ofLp y 0 = u := by
    dsimp [u]
    ring
  have hqabs :
      |α * s - (1 / L) * WithLp.ofLp y 0| < 1 / 2 := by
    calc
      |α * s - (1 / L) * WithLp.ofLp y 0| ≤
          |α * s| + |(1 / L) * WithLp.ofLp y 0| := by
            simpa using abs_sub_le (α * s) 0 ((1 / L) * WithLp.ofLp y 0)
      _ = |α * s| + |u| := by rw [hbeta]
      _ < 1 / 4 + 1 / 4 := add_lt_add hlong htrans
      _ = 1 / 2 := by norm_num
  have hcoord : centerClearanceCoordinate
      ((0 : GKEK.Phase 1) + P (WithLp.toLp 2 (s, y))) =
        α * s - (1 / L) * WithLp.ofLp y 0 := by
    simpa [centerClearanceCoordinate, GKEK.Phase.q, L, α] using hPq s y
  change centerClearanceCoordinate
    ((0 : GKEK.Phase 1) + P (WithLp.toLp 2 (s, y))) ∈
      Icc (-(1 / 2 : ℝ)) (1 / 2)
  rw [hcoord]
  exact ⟨(abs_lt.mp hqabs).1.le, (abs_lt.mp hqabs).2.le⟩

/-- The center clearance step in the proof of Proposition (prop:ek-global-corner-example): for one
sufficiently small corner bridge, both minima remain outside its closure. -/
theorem centerClearance (γ rstar₀ : ℝ) (hγ : 0 < γ) (hrstar₀ : 0 < rstar₀)
    (P : GKEK.Chart 1 ≃L[ℝ] GKEK.Phase 1)
    (hPq : ∀ (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)),
      WithLp.ofLp (P (WithLp.toLp 2 (s, y))).q 0 =
        (Real.sqrt (1 + γ ^ 2) / γ) * s -
          (1 / Real.sqrt (1 + γ ^ 2)) * WithLp.ofLp y 0)
    (hPp : ∀ (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)),
      WithLp.ofLp (P (WithLp.toLp 2 (s, y))).p 0 =
        γ * WithLp.ofLp y 0 / Real.sqrt (1 + γ ^ 2)) :
    let qa : GKEK.Pos 1 := EuclideanSpace.single 0 (-1)
    let qb : GKEK.Pos 1 := EuclideanSpace.single 0 1
    ∃ rstar₁, 0 < rstar₁ ∧ rstar₁ ≤ rstar₀ ∧
      ∀ rstar, 0 < rstar → rstar < rstar₁ →
        let IY :=
          ({s : ℝ | (Real.sqrt (1 + γ ^ 2) / γ) ^ 4 * s ^ 4 < 4 * rstar},
            {y : EuclideanSpace ℝ (Fin 1) |
              γ ^ 2 * (WithLp.ofLp y 0) ^ 2 / (2 * (1 + γ ^ 2)) < rstar})
        GKEK.Phase.mk qa 0 ∉ closure (@GKEK.bridge 1 0 P IY) ∧
        GKEK.Phase.mk qb 0 ∉ closure (@GKEK.bridge 1 0 P IY) ∧
        GKEK.cornerU qa = 0 ∧ GKEK.cornerU qb = 0 ∧ 0 < 1 - rstar := by
  have _ := hPp
  dsimp only
  let rstar₁ := min rstar₀ (min (1 / 1024 : ℝ) (γ ^ 2 / 32))
  refine ⟨rstar₁, ?_, ?_, ?_⟩
  · dsimp [rstar₁]
    exact lt_min hrstar₀ (lt_min (by norm_num) (div_pos (sq_pos_of_pos hγ) (by norm_num)))
  · dsimp [rstar₁]
    exact min_le_left _ _
  · intro rstar hrstar hrsmall
    have hrinner : rstar < min (1 / 1024 : ℝ) (γ ^ 2 / 32) :=
      lt_of_lt_of_le hrsmall (min_le_right _ _)
    have hrsmall₁ : rstar < 1 / 1024 :=
      lt_of_lt_of_le hrinner (min_le_left _ _)
    have hrsmall₂ : rstar < γ ^ 2 / 32 :=
      lt_of_lt_of_le hrinner (min_le_right _ _)
    let IY : Set ℝ × Set (EuclideanSpace ℝ (Fin 1)) :=
      ({s : ℝ | (Real.sqrt (1 + γ ^ 2) / γ) ^ 4 * s ^ 4 < 4 * rstar},
        {y : EuclideanSpace ℝ (Fin 1) |
          γ ^ 2 * (WithLp.ofLp y 0) ^ 2 / (2 * (1 + γ ^ 2)) < rstar})
    have hclosure :=
      cornerBridgeClosureCoordinateBound γ hγ P hPq rstar hrsmall₁ hrsmall₂
    have hqaCoord :
        centerClearanceCoordinate (GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0) = -1 := by
      simp [centerClearanceCoordinate, GKEK.Phase.mk, GKEK.Phase.q]
    have hqbCoord :
        centerClearanceCoordinate (GKEK.Phase.mk (EuclideanSpace.single 0 1) 0) = 1 := by
      simp [centerClearanceCoordinate, GKEK.Phase.mk, GKEK.Phase.q]
    have hqa : GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0 ∉
        closure (@GKEK.bridge 1 0 P IY) := by
      intro hx
      have hxIcc := hclosure hx
      change centerClearanceCoordinate
        (GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0) ∈
          Icc (-(1 / 2 : ℝ)) (1 / 2) at hxIcc
      rw [hqaCoord] at hxIcc
      norm_num at hxIcc
    have hqb : GKEK.Phase.mk (EuclideanSpace.single 0 1) 0 ∉
        closure (@GKEK.bridge 1 0 P IY) := by
      intro hx
      have hxIcc := hclosure hx
      change centerClearanceCoordinate
        (GKEK.Phase.mk (EuclideanSpace.single 0 1) 0) ∈
          Icc (-(1 / 2 : ℝ)) (1 / 2) at hxIcc
      rw [hqbCoord] at hxIcc
      norm_num at hxIcc
    have hUqa : GKEK.cornerU (EuclideanSpace.single 0 (-1)) = 0 := by
      simp [GKEK.cornerU]
      norm_num
    have hUqb : GKEK.cornerU (EuclideanSpace.single 0 1) = 0 := by
      simp [GKEK.cornerU]
    refine ⟨hqa, hqb, hUqa, hUqb, ?_⟩
    have hrsmall' : rstar < 1 / 1024 := hrsmall₁
    norm_num at hrsmall'
    linarith

end GKEK.Internal.Examples.Corner

end
