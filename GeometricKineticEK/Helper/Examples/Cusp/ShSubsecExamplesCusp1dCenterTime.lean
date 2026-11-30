/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.cusp1dU
public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.Phase_mk
public import GeometricKineticEK.Frozen.Defs.IsPenalizedSolution
public import GeometricKineticEK.Frozen.Defs.hitTime
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.capCusp
public import GeometricKineticEK.Frozen.Defs.CuspSaddle
public import GeometricKineticEK.Frozen.Defs.quadNumer
public import GeometricKineticEK.Helper.Examples.Cusp.ShSubsecExamplesCusp1dCapacity

/-! # Center time of the one-dimensional cusp example -/

@[expose] public section

open Filter Topology Set Asymptotics
open scoped Matrix

namespace GKEK.Internal.Examples.Cusp

set_option linter.unusedVariables false in
set_option linter.style.longLine false in
/-- Section (sh:subsec:examples). The one-dimensional quadratic-well callback and capacity
asymptotic give the center-time formula. -/
theorem cusp1dCenterTime {hd : Module.finrank ℝ (GKEK.Pos 1) = (1 - 1) + 1} (B Vquad Vlev V₀ : Set (GKEK.Phase 1)) (hVquad : Vquad ∈ 𝓝 (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0)) (hVlev : Vlev ∈ 𝓝 (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0)) (hV₀ : V₀ ∈ 𝓝 (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0)) (hV₀quad : V₀ ⊆ Vquad) (hV₀lev : V₀ ⊆ Vlev) (hQuadCallback : ∀ lam, GKEK.IsLevel GKEK.cusp1dU (EuclideanSpace.single 0 (-1 : ℝ)) (EuclideanSpace.single 0 1) lam → GKEK.IsTerminal GKEK.cusp1dU lam (EuclideanSpace.single 0 1) B → ∀ γ, 0 < γ → ∀ hSaddle : GKEK.CuspSaddle hd GKEK.cusp1dU (EuclideanSpace.single 0 (-1 : ℝ)) (EuclideanSpace.single 0 1), ∀ A, A ⊆ Vquad → GKEK.IsTerminal GKEK.cusp1dU lam (EuclideanSpace.single 0 (-1 : ℝ)) A → ∀ w : ℝ → ℝ → ℝ → GKEK.Phase 1 → ℝ, (∀ ε > 0, ∀ k > 0, GKEK.IsPenalizedSolution GKEK.cusp1dU γ ε B k (w ε k)) → (∀ᶠ ε in 𝓝[>] (0 : ℝ), GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0) < ⊤) ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < GKEK.capCusp hd GKEK.cusp1dU A B ε ∧ GKEK.capCusp hd GKEK.cusp1dU A B ε < ⊤) ∧ (fun ε => (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0)).toReal) ~[𝓝[>] (0 : ℝ)] (fun ε => GKEK.quadNumer GKEK.cusp1dU (EuclideanSpace.single 0 (-1 : ℝ)) (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ))) ε / (GKEK.capCusp hd GKEK.cusp1dU A B ε).toReal)) (hSaddle : GKEK.CuspSaddle hd GKEK.cusp1dU (EuclideanSpace.single 0 (-1 : ℝ)) (EuclideanSpace.single 0 1)) (lam γ : ℝ) (hlevel : GKEK.IsLevel GKEK.cusp1dU (EuclideanSpace.single 0 (-1 : ℝ)) (EuclideanSpace.single 0 1) lam) (hB : GKEK.IsTerminal GKEK.cusp1dU lam (EuclideanSpace.single 0 1) B) (hγ : 0 < γ) (A : Set (GKEK.Phase 1)) (hAV₀ : A ⊆ V₀) (hA : GKEK.IsTerminal GKEK.cusp1dU lam (EuclideanSpace.single 0 (-1 : ℝ)) A) (w : ℝ → ℝ → ℝ → GKEK.Phase 1 → ℝ) (hw : ∀ ε > 0, ∀ k > 0, GKEK.IsPenalizedSolution GKEK.cusp1dU γ ε B k (w ε k)) : (∀ᶠ ε in 𝓝[>] (0 : ℝ), GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0) < ⊤) ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < GKEK.capCusp hd GKEK.cusp1dU A B ε ∧ GKEK.capCusp hd GKEK.cusp1dU A B ε < ⊤) ∧ (fun ε => (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0)).toReal) ~[𝓝[>] (0 : ℝ)] (fun ε => Real.sqrt 2 * Real.pi * Real.exp (1 / ε)) := by
  classical
  let qa : GKEK.Pos 1 := EuclideanSpace.single 0 (-1 : ℝ)
  have hAquad : A ⊆ Vquad := hAV₀.trans hV₀quad
  obtain ⟨hTimeFinite, hCapFinite, hCenterQuad⟩ :=
    hQuadCallback lam hlevel hB γ hγ hSaddle A hAquad hA w hw
  obtain ⟨_, _, _, _, _, _, hCapEquivalent⟩ :=
    GKEK.Internal.Examples.Cusp.cusp1dCapacity (hd := hd) lam hlevel A B hA hB γ hγ
  let N : ℝ → ℝ := fun ε =>
    GKEK.quadNumer GKEK.cusp1dU qa
      (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ))) ε
  let C : ℝ → ℝ := fun ε => (GKEK.capCusp hd GKEK.cusp1dU A B ε).toReal
  let S : ℝ → ℝ := fun ε => ε * Real.exp (-1 / ε)
  let N₀ : ℝ → ℝ := fun ε => Real.sqrt 2 * Real.pi * ε
  let F : ℝ → ℝ := fun ε => Real.sqrt 2 * Real.pi * Real.exp (1 / ε)
  have hUqa : GKEK.cusp1dU qa = 0 := by
    simp [qa, GKEK.cusp1dU]
  have hdet : (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ))).det = 2 := by
    simp
  have hsqrt : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hprod : Real.sqrt 2 * Real.sqrt 2 = 2 := by
    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hdiv : 2 / Real.sqrt 2 = Real.sqrt 2 := by
    apply (div_eq_iff hsqrt).2
    exact hprod.symm
  have hNumerator : N = N₀ := by
    funext ε
    dsimp [N, N₀]
    simp only [GKEK.quadNumer, hUqa, hdet, zero_div, neg_zero, Real.exp_zero,
      Nat.cast_one, Real.rpow_one, mul_one]
    calc
      (2 * Real.pi * ε) / Real.sqrt 2 = (2 / Real.sqrt 2) * (Real.pi * ε) := by ring
      _ = Real.sqrt 2 * (Real.pi * ε) := by rw [hdiv]
      _ = Real.sqrt 2 * Real.pi * ε := by ring
  have hN : N ~[𝓝[>] (0 : ℝ)] N₀ := by
    rw [hNumerator]
  have hC : C ~[𝓝[>] (0 : ℝ)] S := by
    simpa only [C, S] using hCapEquivalent
  have hBaseEq : (fun ε : ℝ => N₀ ε / S ε) =ᶠ[𝓝[>] (0 : ℝ)] F := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : ε ≠ 0 := ne_of_gt hε
    have hExp : Real.exp (-1 / ε) = (Real.exp (1 / ε))⁻¹ := by
      calc
        Real.exp (-1 / ε) = Real.exp (-(1 / ε)) := by congr 1; ring
        _ = (Real.exp (1 / ε))⁻¹ := Real.exp_neg _
    change (Real.sqrt 2 * Real.pi * ε) / (ε * Real.exp (-1 / ε)) =
      Real.sqrt 2 * Real.pi * Real.exp (1 / ε)
    calc
      (Real.sqrt 2 * Real.pi * ε) / (ε * Real.exp (-1 / ε)) =
          (Real.sqrt 2 * Real.pi) / Real.exp (-1 / ε) := by
        field_simp [hε0, Real.exp_ne_zero]
      _ = Real.sqrt 2 * Real.pi * Real.exp (1 / ε) := by
        rw [div_eq_mul_inv, hExp, inv_inv]
  have hBase : (fun ε : ℝ => N₀ ε / S ε) ~[𝓝[>] (0 : ℝ)] F := by
    exact (Asymptotics.IsEquivalent.refl : F ~[𝓝[>] (0 : ℝ)] F).congr_left hBaseEq.symm
  have hRatio : (fun ε : ℝ => N ε / C ε) ~[𝓝[>] (0 : ℝ)] F :=
    (hN.div hC).trans hBase
  refine ⟨hTimeFinite, hCapFinite, ?_⟩
  simpa only [N, C, F] using hCenterQuad.trans hRatio

end GKEK.Internal.Examples.Cusp

end
