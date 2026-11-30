/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.bridge
public import GeometricKineticEK.Frozen.Defs.ham
public import GeometricKineticEK.Frozen.Defs.cornerU
public import Mathlib.Topology.Connected.Basic

import Mathlib.Topology.Order.IntermediateValue

/-!
# Axis trapping for the global corner example
-/

@[expose] public section

open Set Topology

namespace GKEK.Internal.Examples.Corner

/-- The axis trapping step in the proof of Proposition (prop:ek-global-corner-example): low-energy
points on the axis lie in the bridge, and every exterior component has a fixed nonzero sign of the
position coordinate. -/
theorem axisTrapping (γ : ℝ) (hγ : 0 < γ) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (P : GKEK.Chart 1 ≃L[ℝ] GKEK.Phase 1)
    (hPq : ∀ (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)),
      WithLp.ofLp (P (WithLp.toLp 2 (s, y))).q 0 =
        (Real.sqrt (1 + γ ^ 2) / γ) * s -
          (1 / Real.sqrt (1 + γ ^ 2)) * WithLp.ofLp y 0)
    (hPp : ∀ (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)),
      WithLp.ofLp (P (WithLp.toLp 2 (s, y))).p 0 =
        γ * WithLp.ofLp y 0 / Real.sqrt (1 + γ ^ 2)) :
    ∃ r₁, 0 < r₁ ∧ r₁ ≤ r₀ ∧
      ∀ rstar, 0 < rstar → rstar < r₁ →
        let IY :=
          ({s : ℝ | (Real.sqrt (1 + γ ^ 2) / γ) ^ 4 * s ^ 4 < 4 * rstar},
            {y : EuclideanSpace ℝ (Fin 1) |
              γ ^ 2 * (WithLp.ofLp y 0) ^ 2 / (2 * (1 + γ ^ 2)) < rstar})
        let N := @GKEK.bridge 1 0 P IY
        let Ws : Set (GKEK.Phase 1) :=
          {x | GKEK.ham GKEK.cornerU x < 1 + rstar / 8}
        (∀ (x : GKEK.Phase 1), WithLp.ofLp x.q 0 = 0 →
          GKEK.ham GKEK.cornerU x ≤ 1 + rstar / 8 → x ∈ N) ∧
        ∀ x ∈ Ws \ closure N,
          (∀ y ∈ connectedComponentIn (Ws \ closure N) x,
            WithLp.ofLp y.q 0 < 0) ∨
          (∀ y ∈ connectedComponentIn (Ws \ closure N) x,
            0 < WithLp.ofLp y.q 0) := by
  classical
  let L : ℝ := Real.sqrt (1 + γ ^ 2)
  have hLpos : 0 < L := Real.sqrt_pos.2 (by positivity)
  have hLsq : L ^ 2 = 1 + γ ^ 2 := Real.sq_sqrt (by positivity)
  let r₁ : ℝ := min r₀ (32 * γ ^ 4)
  refine ⟨r₁, ?_, ?_, ?_⟩
  · exact lt_min hr₀ (by positivity)
  · exact min_le_left _ _
  · intro rstar hrstar hrstar₁
    let IY : Set ℝ × Set (EuclideanSpace ℝ (Fin 1)) :=
      ({s : ℝ | (Real.sqrt (1 + γ ^ 2) / γ) ^ 4 * s ^ 4 < 4 * rstar},
        {y : EuclideanSpace ℝ (Fin 1) |
          γ ^ 2 * (WithLp.ofLp y 0) ^ 2 / (2 * (1 + γ ^ 2)) < rstar})
    let N : Set (GKEK.Phase 1) := GKEK.bridge 0 P IY
    let Ws : Set (GKEK.Phase 1) :=
      {x | GKEK.ham GKEK.cornerU x < 1 + rstar / 8}
    have hrstar_small : rstar < 32 * γ ^ 4 :=
      lt_of_lt_of_le hrstar₁ (min_le_right _ _)
    have hAxis : ∀ x : GKEK.Phase 1,
        WithLp.ofLp x.q 0 = 0 →
        GKEK.ham GKEK.cornerU x ≤ 1 + rstar / 8 → x ∈ N := by
      intro x hxq hxH
      let c : GKEK.Chart 1 := P.symm x
      let s : ℝ := (WithLp.ofLp c).1
      let y : EuclideanSpace ℝ (Fin 1) := (WithLp.ofLp c).2
      have hc : (WithLp.toLp 2 (s, y) : GKEK.Chart 1) = c := by
        apply (WithLp.ext_iff 2).2
        rfl
      have hrep : P (WithLp.toLp 2 (s, y)) = x := by
        rw [hc]
        exact P.apply_symm_apply x
      have hqcoord := hPq s y
      have hpcoord := hPp s y
      rw [hrep] at hqcoord hpcoord
      have hp : WithLp.ofLp x.p 0 = γ * WithLp.ofLp y 0 / L := by
        simpa [L] using hpcoord
      have hq : 0 = (L / γ) * s - (1 / L) * WithLp.ofLp y 0 := by
        simpa [L, hxq] using hqcoord
      let p : ℝ := WithLp.ofLp x.p 0
      have hy : WithLp.ofLp y 0 = L * p / γ := by
        calc
          WithLp.ofLp y 0 = (L * (γ * WithLp.ofLp y 0 / L)) / γ := by
            field_simp [hγ.ne', hLpos.ne']
          _ = L * p / γ := by rw [← hp]
      have hs : s = p / L := by
        have hqclear : L ^ 2 * s = γ * WithLp.ofLp y 0 := by
          have h := hq
          field_simp [hγ.ne', hLpos.ne'] at h
          linarith
        calc
          s = (L ^ 2 * s) / L ^ 2 := by field_simp [hLpos.ne']
          _ = (γ * WithLp.ofLp y 0) / L ^ 2 := by rw [hqclear]
          _ = p / L := by rw [hy]; field_simp [hγ.ne', hLpos.ne']
      have hU : GKEK.cornerU x.q = 1 := by
        simp [GKEK.cornerU, hxq]
      have hnormsq : ‖x.p‖ ^ 2 = p ^ 2 := by
        have h := EuclideanSpace.norm_sq_eq x.p
        rw [Fin.sum_univ_one] at h
        simpa [p] using h
      have henergy := hxH
      rw [GKEK.ham, hU, hnormsq] at henergy
      have hp2 : p ^ 2 ≤ rstar / 4 := by linarith
      have hGvalue :
          γ ^ 2 * (WithLp.ofLp y 0) ^ 2 / (2 * (1 + γ ^ 2)) = p ^ 2 / 2 := by
        rw [hy]
        rw [show (L * p / γ) ^ 2 = L ^ 2 * p ^ 2 / γ ^ 2 by ring]
        rw [hLsq]
        field_simp [hγ.ne', (by positivity : 1 + γ ^ 2 ≠ 0)]
      have hG : γ ^ 2 * (WithLp.ofLp y 0) ^ 2 /
          (2 * (1 + γ ^ 2)) < rstar := by
        rw [hGvalue]
        linarith [hrstar]
      have hp4 : p ^ 4 ≤ (rstar / 4) ^ 2 := by
        calc
          p ^ 4 = (p ^ 2) * (p ^ 2) := by ring
          _ ≤ (rstar / 4) * (rstar / 4) :=
            mul_le_mul hp2 hp2 (sq_nonneg p) (by positivity)
          _ = (rstar / 4) ^ 2 := by ring
      have hgvalue : (L / γ) ^ 4 * s ^ 4 = p ^ 4 / γ ^ 4 := by
        rw [hs]
        field_simp [hγ.ne', hLpos.ne']
      have hgamma4 : 0 < γ ^ 4 := by positivity
      have hg : (L / γ) ^ 4 * s ^ 4 < 4 * rstar := by
        have hquot : p ^ 4 / γ ^ 4 ≤ (rstar / 4) ^ 2 / γ ^ 4 :=
          div_le_div_of_nonneg_right hp4 (le_of_lt hgamma4)
        have hscaled : rstar ^ 2 / (16 * γ ^ 4) < 2 * rstar := by
          apply (div_lt_iff₀ (by positivity : 0 < 16 * γ ^ 4)).2
          have hm := mul_lt_mul_of_pos_left hrstar_small hrstar
          nlinarith only [hm]
        calc
          (L / γ) ^ 4 * s ^ 4 = p ^ 4 / γ ^ 4 := hgvalue
          _ ≤ (rstar / 4) ^ 2 / γ ^ 4 := hquot
          _ = rstar ^ 2 / (16 * γ ^ 4) := by ring
          _ < 2 * rstar := hscaled
          _ < 4 * rstar := by linarith
      have hbridge : x ∈ GKEK.bridge (0 : GKEK.Phase 1) P IY := by
        change x ∈ (fun c => (0 : GKEK.Phase 1) + P c) ''
          (WithLp.toLp 2 '' (IY.1 ×ˢ IY.2))
        refine ⟨WithLp.toLp 2 (s, y), ?_, ?_⟩
        · refine ⟨(s, y), ?_, rfl⟩
          exact ⟨hg, hG⟩
        · change (0 : GKEK.Phase 1) + P (WithLp.toLp 2 (s, y)) = x
          rw [zero_add]
          exact hrep
      simpa [N] using hbridge
    refine ⟨hAxis, ?_⟩
    intro x hx
    have hxC : x ∈ connectedComponentIn (Ws \ closure N) x :=
      mem_connectedComponentIn hx
    have hqnonzero (z : GKEK.Phase 1)
        (hz : z ∈ Ws \ closure N) : WithLp.ofLp z.q 0 ≠ 0 := by
      intro hzq
      have hzenergy : GKEK.ham GKEK.cornerU z ≤ 1 + rstar / 8 :=
        le_of_lt hz.1
      have hzN : z ∈ N := hAxis z hzq hzenergy
      exact hz.2 (subset_closure hzN)
    have hposcoord : Continuous
        (fun q : GKEK.Pos 1 => WithLp.ofLp q 0) := by
      exact continuous_apply 0 |>.comp <|
        (PiLp.lipschitzWith_ofLp 2 _).continuous
    have hqmap : Continuous (fun z : GKEK.Phase 1 => z.q) := by
      exact continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)
    have hqcont : Continuous (fun z : GKEK.Phase 1 => WithLp.ofLp z.q 0) :=
      hposcoord.comp hqmap
    have hpre : IsPreconnected (connectedComponentIn (Ws \ closure N) x) :=
      isPreconnected_connectedComponentIn
    have hxq := hqnonzero x hx
    by_cases hxpos : 0 < WithLp.ofLp x.q 0
    · right
      intro y hy
      have hyExt : y ∈ Ws \ closure N :=
        connectedComponentIn_subset _ _ hy
      have hyq := hqnonzero y hyExt
      by_contra hynotpos
      have hyneg : WithLp.ofLp y.q 0 < 0 :=
        lt_of_le_of_ne (le_of_not_gt hynotpos) hyq
      have hzeroIcc : (0 : ℝ) ∈ Set.Icc
          (WithLp.ofLp y.q 0) (WithLp.ofLp x.q 0) :=
        ⟨le_of_lt hyneg, le_of_lt hxpos⟩
      have hzeroImage :=
        hpre.intermediate_value hy hxC hqcont.continuousOn hzeroIcc
      rcases hzeroImage with ⟨z, hz, hzq⟩
      exact hqnonzero z (connectedComponentIn_subset _ _ hz) hzq
    · have hxneg : WithLp.ofLp x.q 0 < 0 :=
        lt_of_le_of_ne (le_of_not_gt hxpos) hxq
      left
      intro y hy
      have hyExt : y ∈ Ws \ closure N :=
        connectedComponentIn_subset _ _ hy
      have hyq := hqnonzero y hyExt
      by_contra hynotneg
      have hypos : 0 < WithLp.ofLp y.q 0 :=
        lt_of_le_of_ne (not_lt.mp hynotneg) hyq.symm
      have hzeroIcc : (0 : ℝ) ∈ Set.Icc
          (WithLp.ofLp x.q 0) (WithLp.ofLp y.q 0) :=
        ⟨le_of_lt hxneg, le_of_lt hypos⟩
      have hzeroImage :=
        hpre.intermediate_value hxC hy hqcont.continuousOn hzeroIcc
      rcases hzeroImage with ⟨z, hz, hzq⟩
      exact hqnonzero z (connectedComponentIn_subset _ _ hz) hzq

end GKEK.Internal.Examples.Corner

end
