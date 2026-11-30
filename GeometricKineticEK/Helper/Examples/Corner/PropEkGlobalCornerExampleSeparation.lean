/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Frozen.Defs.Phase_mk
public import GeometricKineticEK.Frozen.Defs.bridge
public import GeometricKineticEK.Frozen.Defs.cornerU
public import GeometricKineticEK.Frozen.Defs.ham
public import Mathlib.Topology.Connected.Basic

/-!
# Separation for the global corner example
-/

@[expose] public section

open Set Topology

namespace GKEK.Internal.Examples.Corner

private lemma cornerQCoordinateContinuous :
    Continuous (fun x : GKEK.Phase 1 => WithLp.ofLp x.q 0) := by
  have hposcoord : Continuous
      (fun q : GKEK.Pos 1 => WithLp.ofLp q 0) := by
    exact continuous_apply 0 |>.comp <|
      (PiLp.lipschitzWith_ofLp 2 _).continuous
  have hqmap : Continuous (fun x : GKEK.Phase 1 => x.q) := by
    exact continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)
  exact hposcoord.comp hqmap

private lemma cornerClosureQNonpos {s : Set (GKEK.Phase 1)}
    (hs : ∀ y ∈ s, WithLp.ofLp y.q 0 < 0) :
    ∀ y ∈ closure s, WithLp.ofLp y.q 0 ≤ 0 := by
  have hclosed : IsClosed {y : GKEK.Phase 1 | WithLp.ofLp y.q 0 ≤ 0} :=
    isClosed_le cornerQCoordinateContinuous continuous_const
  have hsubset : s ⊆ {y : GKEK.Phase 1 | WithLp.ofLp y.q 0 ≤ 0} := by
    intro y hy
    exact le_of_lt (hs y hy)
  intro y hy
  exact closure_minimal hsubset hclosed hy

private lemma cornerClosureQNonneg {s : Set (GKEK.Phase 1)}
    (hs : ∀ y ∈ s, 0 < WithLp.ofLp y.q 0) :
    ∀ y ∈ closure s, 0 ≤ WithLp.ofLp y.q 0 := by
  have hclosed : IsClosed {y : GKEK.Phase 1 | 0 ≤ WithLp.ofLp y.q 0} :=
    isClosed_le continuous_const cornerQCoordinateContinuous
  have hsubset : s ⊆ {y : GKEK.Phase 1 | 0 ≤ WithLp.ofLp y.q 0} := by
    intro y hy
    exact le_of_lt (hs y hy)
  intro y hy
  exact closure_minimal hsubset hclosed hy

/-- The separation step in the proof of Proposition (prop:ek-global-corner-example): the cutoff side
sets have opposite position signs, and no exterior component closure meets both. -/
theorem separation (γ rstar : ℝ) (_hγ : 0 < γ) (_hrstar : 0 < rstar)
    (P : GKEK.Chart 1 ≃L[ℝ] GKEK.Phase 1)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin 1))) (n : GKEK.Phase 1)
    (φ₀ : ℝ → ℝ)
    (hAxis :
      (∀ (x : GKEK.Phase 1), WithLp.ofLp x.q 0 = 0 →
        GKEK.ham GKEK.cornerU x ≤ 1 + rstar / 8 →
        x ∈ @GKEK.bridge 1 0 P IY) ∧
      ∀ x ∈ {x | GKEK.ham GKEK.cornerU x < 1 + rstar / 8} \
          closure (@GKEK.bridge 1 0 P IY),
        (∀ y ∈ connectedComponentIn
          ({x | GKEK.ham GKEK.cornerU x < 1 + rstar / 8} \ closure
            (@GKEK.bridge 1 0 P IY)) x,
          WithLp.ofLp y.q 0 < 0) ∨
        (∀ y ∈ connectedComponentIn
          ({x | GKEK.ham GKEK.cornerU x < 1 + rstar / 8} \ closure
            (@GKEK.bridge 1 0 P IY)) x,
          0 < WithLp.ofLp y.q 0))
    (hBoundary :
      (∀ x ∈ frontier (@GKEK.bridge 1 0 P IY) ∩
        {x | GKEK.ham GKEK.cornerU x < 1 + rstar / 8},
        φ₀ (inner ℝ n x) = 1 → WithLp.ofLp x.q 0 < 0) ∧
      (∀ x ∈ frontier (@GKEK.bridge 1 0 P IY) ∩
        {x | GKEK.ham GKEK.cornerU x < 1 + rstar / 8},
        φ₀ (inner ℝ n x) = 0 → 0 < WithLp.ofLp x.q 0)) :
    let A_N := (GKEK.Internal.Assembly.ekSideSets GKEK.cornerU 0 n
      (GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0)
      (GKEK.Phase.mk (EuclideanSpace.single 0 1) 0) 1 rstar
      (@GKEK.bridge 1 0 P IY) φ₀).1
    let B_N := (GKEK.Internal.Assembly.ekSideSets GKEK.cornerU 0 n
      (GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0)
      (GKEK.Phase.mk (EuclideanSpace.single 0 1) 0) 1 rstar
      (@GKEK.bridge 1 0 P IY) φ₀).2
    A_N ⊆ {x | WithLp.ofLp x.q 0 < 0} ∧
      B_N ⊆ {x | 0 < WithLp.ofLp x.q 0} ∧
      ∀ x ∈ {x | GKEK.ham GKEK.cornerU x < 1 + rstar / 8} \
          closure (@GKEK.bridge 1 0 P IY),
        ¬ ((closure (connectedComponentIn
            ({x | GKEK.ham GKEK.cornerU x < 1 + rstar / 8} \
              closure (@GKEK.bridge 1 0 P IY)) x) ∩ A_N).Nonempty ∧
          (closure (connectedComponentIn
            ({x | GKEK.ham GKEK.cornerU x < 1 + rstar / 8} \
              closure (@GKEK.bridge 1 0 P IY)) x) ∩ B_N).Nonempty) := by
  classical
  have hA :
      (GKEK.Internal.Assembly.ekSideSets GKEK.cornerU 0 n
        (GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0)
        (GKEK.Phase.mk (EuclideanSpace.single 0 1) 0) 1 rstar
        (@GKEK.bridge 1 0 P IY) φ₀).1 ⊆
        {x | WithLp.ofLp x.q 0 < 0} := by
    intro x hx
    change x = GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0 ∨
      (x ∈ frontier (@GKEK.bridge 1 0 P IY) ∧
        GKEK.ham GKEK.cornerU x < 1 + rstar / 8 ∧
        φ₀ (inner ℝ n (x - 0)) = 1) at hx
    rcases hx with hxa | ⟨hfront, henergy, hcut⟩
    · subst x
      simp [GKEK.Phase.mk, GKEK.Phase.q]
    · have hcut' : φ₀ (inner ℝ n x) = 1 := by
        simpa only [sub_zero] using hcut
      exact hBoundary.1 x ⟨hfront, henergy⟩ hcut'
  have hB :
      (GKEK.Internal.Assembly.ekSideSets GKEK.cornerU 0 n
        (GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0)
        (GKEK.Phase.mk (EuclideanSpace.single 0 1) 0) 1 rstar
        (@GKEK.bridge 1 0 P IY) φ₀).2 ⊆
        {x | 0 < WithLp.ofLp x.q 0} := by
    intro x hx
    change x = GKEK.Phase.mk (EuclideanSpace.single 0 1) 0 ∨
      (x ∈ frontier (@GKEK.bridge 1 0 P IY) ∧
        GKEK.ham GKEK.cornerU x < 1 + rstar / 8 ∧
        φ₀ (inner ℝ n (x - 0)) = 0) at hx
    rcases hx with hxb | ⟨hfront, henergy, hcut⟩
    · subst x
      simp [GKEK.Phase.mk, GKEK.Phase.q]
    · have hcut' : φ₀ (inner ℝ n x) = 0 := by
        simpa only [sub_zero] using hcut
      exact hBoundary.2 x ⟨hfront, henergy⟩ hcut'
  refine ⟨hA, hB, ?_⟩
  intro x hx
  rcases hAxis.2 x hx with hneg | hpos
  · intro hmeet
    obtain ⟨y, hyC, hyB⟩ := hmeet.2
    have hyB' := hB hyB
    have hyC' := cornerClosureQNonpos hneg y hyC
    exact (not_lt_of_ge hyC') hyB'
  · intro hmeet
    obtain ⟨y, hyC, hyA⟩ := hmeet.1
    have hyA' := hA hyA
    have hyC' := cornerClosureQNonneg hpos y hyC
    exact (not_lt_of_ge hyC') hyA'

end Corner

end Examples

end Internal

end GKEK
