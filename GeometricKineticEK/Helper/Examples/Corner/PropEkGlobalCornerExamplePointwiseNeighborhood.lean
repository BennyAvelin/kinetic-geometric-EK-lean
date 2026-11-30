/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import GeometricKineticEK.Frozen.Defs.cornerU
public import GeometricKineticEK.Frozen.Defs.PowerMin
public import GeometricKineticEK.Frozen.Defs.DiffPlacement
public import GeometricKineticEK.Frozen.Defs.bridge
public import GeometricKineticEK.Frozen.Defs.psNormal
public import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleMinimumExpansion
public import GeometricKineticEK.Helper.Examples.Corner.EqTerminalsShrink
public import GeometricKineticEK.Helper.Examples.WellMass.CorEkPowerDiffusiveApply

/-! # Starting-radius neighborhood for the corner example -/

@[expose] public section

open Filter Topology Asymptotics Set

namespace GKEK.Internal.Examples.Corner

/-- The pointwise neighborhood step in the proof of Proposition (prop:ek-global-corner-example). -/
theorem pointwiseNeighborhood (hd : Module.finrank ℝ (GKEK.Phase 1) = (2 * 1 - 1) + 1) (γ : ℝ)
    (hγ : 0 < γ) (θA : ℝ) (hθA : 0 < θA) (V₀ : Set (GKEK.Phase 1)) (hV₀ : IsOpen V₀ ∧
    GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0 ∈ V₀) (lam : ℝ) (hlevel : GKEK.IsLevel
    GKEK.cornerU (EuclideanSpace.single 0 (-1)) (EuclideanSpace.single 0 1) lam) (B : Set
    (GKEK.Phase 1)) (hB : GKEK.IsTerminal GKEK.cornerU lam (EuclideanSpace.single 0 1) B)
    (hU : GKEK.Standing GKEK.cornerU (EuclideanSpace.single 0 (-1)) (EuclideanSpace.single
    0 1)) : ∃ V_B ∈ 𝓝 (GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0), ∃ ϱA, 0 < ϱA ∧ (∀ rA ∈
    Ioo (0 : ℝ) ϱA, let A := GKEK.tiltedEllipsoid (EuclideanSpace.single 0 (-1)) θA rA; A ⊆ V₀
    ∩ V_B) ∧ ∀ (E : EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] GKEK.Phase 1) (P : GKEK.Chart 1 ≃L[ℝ]
    GKEK.Phase 1) (rstar : ℝ) (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin 1))),
    GKEK.DiffusiveSaddle hd GKEK.cornerU γ (EuclideanSpace.single 0 (-1))
    (EuclideanSpace.single 0 1) 0 (GKEK.psNormal γ (EuclideanSpace.single 0 1)) E P 1 (γ /
    (1 + γ ^ 2)) rstar IY → GKEK.IsTerminal GKEK.cornerU lam (EuclideanSpace.single 0 1) B
    → GKEK.DiffPlacement GKEK.cornerU 0 P 1 rstar IY B → Disjoint B (closure
    (@GKEK.bridge 1 0 P IY)) → (∀ x ∈ B, GKEK.ham GKEK.cornerU x ≤ 1 - rstar) → ∀ A ⊆
    V_B, GKEK.IsTerminal GKEK.cornerU lam (EuclideanSpace.single 0 (-1)) A → Disjoint A
    (closure (@GKEK.bridge 1 0 P IY)) → (∀ x ∈ A, GKEK.ham GKEK.cornerU x ≤ 1 - rstar) →
    ∀ w : ℝ → ℝ → ℝ → GKEK.Phase 1 → ℝ, (∀ ε > 0, ∀ k > 0, GKEK.IsPenalizedSolution
    GKEK.cornerU γ ε B k (w ε k)) → (∀ᶠ ε in 𝓝[>] (0 : ℝ), GKEK.Raw.hitTime (w ε)
    (GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0) < ⊤) ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 <
    GKEK.capDiff hd GKEK.cornerU P 1 (γ / (1 + γ ^ 2)) A B ε ∧ GKEK.capDiff hd
    GKEK.cornerU P 1 (γ / (1 + γ ^ 2)) A B ε < ⊤) ∧ (fun ε => (GKEK.Raw.hitTime (w ε)
    (GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0)).toReal) ~[𝓝[>] (0 : ℝ)] fun ε =>
    GKEK.powerNumer GKEK.cornerU (EuclideanSpace.single 0 (-1)) (fun _ => 4) (fun _ =>
    1) ε / (GKEK.capDiff hd GKEK.cornerU P 1 (γ / (1 + γ ^ 2)) A B ε).toReal := by
  classical
  let qa : GKEK.Pos 1 := EuclideanSpace.single 0 (-1)
  let qb : GKEK.Pos 1 := EuclideanSpace.single 0 1
  let xa : GKEK.Phase 1 := GKEK.Phase.mk qa 0
  let c : Fin 1 → ℝ := fun _ => 4
  let β : Fin 1 → ℝ := fun _ => 1
  have hPower : GKEK.PowerMin GKEK.cornerU qa c β := by
    change (∀ j, 0 < c j) ∧ (∀ j, 1 ≤ β j) ∧ _
    constructor
    · intro j
      simp [c]
    constructor
    · intro j
      simp [β]
    · have hqa := GKEK.Internal.Examples.Corner.minimumExpansion
      dsimp only at hqa
      rcases hqa with ⟨⟨C, δ, hC, hδ, hExpand⟩, _, _, _⟩
      apply Asymptotics.isLittleO_iff.mpr
      intro ε hε
      have hrad : 0 < min δ (ε / C) := lt_min hδ (div_pos hε hC)
      have hsmall : ∀ᶠ y : GKEK.Pos 1 in 𝓝 (0 : GKEK.Pos 1),
          ‖y‖ < min δ (ε / C) := by
        filter_upwards [Metric.ball_mem_nhds (0 : GKEK.Pos 1) hrad] with y hy
        simpa only [Metric.mem_ball, dist_eq_norm, norm_zero, sub_zero] using hy
      filter_upwards [hsmall] with y hy
      have hcoordSq : (WithLp.ofLp y 0) ^ 2 = ‖y‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp
      have hcoordLe : |WithLp.ofLp y 0| ≤ ‖y‖ := by
        apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg y)).mp
        simpa only [sq_abs] using (le_of_eq hcoordSq)
      have hyCoord : |WithLp.ofLp y 0| < min δ (ε / C) := lt_of_le_of_lt hcoordLe hy
      have hExpand' := hExpand (WithLp.ofLp y 0) (lt_of_lt_of_le hyCoord (min_le_left _ _))
      have hsingle : (EuclideanSpace.single 0 (WithLp.ofLp y 0) : GKEK.Pos 1) = y := by
        ext i
        fin_cases i
        rfl
      have hbound :
          |GKEK.cornerU (qa + y) - GKEK.cornerU qa -
              ∑ j : Fin 1, c j * |WithLp.ofLp y j| ^ β j| ≤
            C * (WithLp.ofLp y 0) ^ 2 := by
        rw [← hsingle]
        have hqa0 : GKEK.cornerU qa = 0 := by
          norm_num [GKEK.cornerU, qa]
        simpa [qa, c, β, hqa0, Fin.sum_univ_one] using hExpand'
      have hcoef' : |WithLp.ofLp y 0| * C < ε :=
        (lt_div_iff₀ hC).1 (lt_of_lt_of_le hyCoord (min_le_right _ _))
      have hcoef : C * |WithLp.ofLp y 0| < ε := by
        simpa [mul_comm] using hcoef'
      have hquad : C * (WithLp.ofLp y 0) ^ 2 ≤ ε * |WithLp.ofLp y 0| := by
        calc
          C * (WithLp.ofLp y 0) ^ 2 =
              (C * |WithLp.ofLp y 0|) * |WithLp.ofLp y 0| := by
                rw [← sq_abs]
                ring
          _ ≤ ε * |WithLp.ofLp y 0| :=
            mul_le_mul_of_nonneg_right hcoef.le (abs_nonneg _)
      calc
        ‖GKEK.cornerU (qa + y) - GKEK.cornerU qa -
            ∑ j : Fin 1, c j * |WithLp.ofLp y j| ^ β j‖ = _ := Real.norm_eq_abs _
        _ ≤ C * (WithLp.ofLp y 0) ^ 2 := hbound
        _ ≤ ε * |WithLp.ofLp y 0| := hquad
        _ = ε * ‖∑ j : Fin 1, |WithLp.ofLp y j| ^ β j‖ := by
          have hsum : (∑ j : Fin 1, |WithLp.ofLp y j| ^ β j) =
              |WithLp.ofLp y 0| := by
            simp [β]
          rw [hsum, Real.norm_eq_abs]
          rw [abs_abs]
  obtain ⟨V_B, hVB, hCallback⟩ :=
    GKEK.Internal.Examples.WellMass.corEkPowerDiffusiveApply 1 (by norm_num) hd
      GKEK.cornerU qa qb hU c β hPower B
  have hInter : V₀ ∩ V_B ∈ 𝓝 xa := by
    exact Filter.inter_mem (hV₀.1.mem_nhds hV₀.2) hVB
  obtain ⟨ϱA, hϱA, hShrink⟩ :=
    GKEK.Internal.Examples.Corner.terminalsShrink qa θA hθA (V₀ ∩ V_B) hInter
  refine ⟨V_B, hVB, ϱA, hϱA, ?_, ?_⟩
  · intro rA hrA
    have h := hShrink rA hrA.1 hrA.2
    simpa only [Set.subset_inter_iff] using h.2.2
  · intro E P rstar IY hSaddle hB' hPlacementB hBdisj hBenergy A hAsub
      hAterm hAdisj hAenergy w hw
    exact hCallback lam hlevel hB γ hγ 0 (GKEK.psNormal γ qb) E P 1
      (γ / (1 + γ ^ 2)) rstar IY hSaddle
      (by simpa only [GKEK.bridge, zero_add] using hBdisj)
      (by simpa using hBenergy) A hAsub hAterm
      (by simpa only [GKEK.bridge, zero_add] using hAdisj) hAenergy w hw

end GKEK.Internal.Examples.Corner

end
