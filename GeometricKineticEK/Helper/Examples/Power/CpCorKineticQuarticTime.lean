/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.QuadMin
public import GeometricKineticEK.Frozen.Defs.quadNumer
public import GeometricKineticEK.Frozen.Defs.hitTime
public import GeometricKineticEK.Helper.Examples.Power.CpCorKineticQuarticLocalSpecialization
public import GeometricKineticEK.Helper.Examples.Quadratic.EncDiffusiveSaddleAssembly

/-! # Center time asymptotic for the one-dimensional quartic saddle -/

@[expose] public section

open Filter Topology Set Asymptotics
open scoped Asymptotics Matrix

set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace GKEK.Internal.Examples.Power

/-- The time step in the proof of Remark (cp:cor:kinetic-quartic): assemble the local quartic
clauses into a diffusive saddle, then combine the quadratic-well center relation with the quartic
capacity equivalent. -/
theorem quarticTime (hd : Module.finrank ℝ (GKEK.Phase 1) = (2 * 1 - 1) + 1) (U : GKEK.Pos 1 → ℝ) (γ Λ Hs : ℝ) (hγ : 0 < γ) (hΛ : 0 < Λ) (Ψ : GKEK.Pos 1 ≃ᵃⁱ[ℝ] GKEK.Chart (1 - 1)) (O : Set (GKEK.Pos 1)) (hO : IsOpen O) (hcenter : Ψ.symm 0 ∈ O) (hloc : EqOn U (fun q => Hs - Λ * |(WithLp.ofLp (Ψ q)).1| ^ (4 : ℝ)) O) (E : EuclideanSpace ℝ (Fin (2 * 1 - 1)) →ₗᵢ[ℝ] GKEK.Phase 1) (P : GKEK.Chart (2 * 1 - 1) ≃L[ℝ] GKEK.Phase 1) (hchart : GKEK.DiffChart γ (GKEK.psNormal γ (GKEK.psDir Ψ)) E P (γ / (1 + γ ^ 2))) (r₀ : ℝ) (hr₀ : 0 < r₀) (hprojection : ∀ s y, (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 s < r₀ → (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2 y < r₀ → (GKEK.Phase.mk (Ψ.symm 0) 0 + P (WithLp.toLp 2 (s, y))).q ∈ O) (qa qb : GKEK.Pos 1) (hU : GKEK.Standing U qa qb) (Qa : ℝ) (hQa : GKEK.QuadMin U qa (Matrix.of fun _ _ => Qa)) (B' : Set (GKEK.Phase 1)) (rs₀ : ℝ) (hrs₀ : 0 < rs₀) (hbridge : 4 * rs₀ < r₀) (C : ℝ) (hC : 0 ≤ C) (hlocal : ∀ rs ∈ Set.Ioc 0 rs₀, GKEK.DiffProfiles U (GKEK.Phase.mk (Ψ.symm 0) 0) P Hs rs ({s | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 s < 4 * rs}, {y | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2 y < rs}) r₀ (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2 (fun u => C * u ^ (5 / 4 : ℝ)) ∧ GKEK.DiffDefect U (GKEK.Phase.mk (Ψ.symm 0) 0) P Hs ({s | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 s < 4 * rs}, {y | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2 y < rs}) (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2 (fun ε => ε ^ (3 / 4 : ℝ))) (Vq V₀ : Set (GKEK.Phase 1)) (hVq : Vq ∈ 𝓝 (GKEK.Phase.mk qa 0)) (hV₀ : V₀ ∈ 𝓝 (GKEK.Phase.mk qa 0)) (hV₀open : IsOpen V₀) (hV₀Vq : closure V₀ ⊆ Vq) (hquadratic : ∀ lam, GKEK.IsLevel U qa qb lam → ∀ (hB : GKEK.IsTerminal U lam qb B'), ∀ z' n' : GKEK.Phase 1, ∀ E' : EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] GKEK.Phase 1, ∀ P' : GKEK.Chart 1 ≃L[ℝ] GKEK.Phase 1, ∀ Hs' a' rs' : ℝ, ∀ IY : Set ℝ × Set (EuclideanSpace ℝ (Fin 1)), (hS : GKEK.DiffusiveSaddle hd U γ qa qb z' n' E' P' Hs' a' rs' IY) → Disjoint B' (closure ((fun c => z' + P' c) '' (WithLp.toLp 2 '' (IY.1 ×ˢ IY.2)))) → (∀ x ∈ B', GKEK.ham U x ≤ Hs' - rs') → ∀ A' ⊆ Vq, GKEK.IsTerminal U lam qa A' → Disjoint A' (closure ((fun c => z' + P' c) '' (WithLp.toLp 2 '' (IY.1 ×ˢ IY.2)))) → (∀ x ∈ A', GKEK.ham U x ≤ Hs' - rs') → ∀ w : ℝ → ℝ → ℝ → GKEK.Phase 1 → ℝ, (∀ ε > 0, ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B' k (w ε k)) → (∀ᶠ ε in 𝓝[>] (0 : ℝ), GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0) < ⊤) ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < GKEK.capDiff hd U P' Hs' a' A' B' ε ∧ GKEK.capDiff hd U P' Hs' a' A' B' ε < ⊤) ∧ (fun ε => (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)] (fun ε => GKEK.quadNumer U qa (Matrix.of fun _ _ => Qa) ε / (GKEK.capDiff hd U P' Hs' a' A' B' ε).toReal) ∧ (fun ε => (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)] (fun ε => GKEK.quadNumer U qa (Matrix.of fun _ _ => Qa) ε * (GKEK.Raw.distP U (P'.symm : GKEK.Phase 1 →L[ℝ] GKEK.Chart 1) A' B' ε).toReal / (ε * a' * Real.exp (Hs' / ε) * (GKEK.cutP hd U P' A' B' ε).toReal))) (hcapacity : ∀ rs ∈ Set.Ioc 0 rs₀, ∀ qa qb : GKEK.Pos 1, GKEK.Standing U qa qb → GKEK.DiffGlobal U qa qb (GKEK.Phase.mk (Ψ.symm 0) 0) (GKEK.psNormal γ (GKEK.psDir Ψ)) P Hs rs ({s | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 s < 4 * rs}, {y | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2 y < rs}) (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 → ∀ lam, GKEK.IsLevel U qa qb lam → ∀ A B : Set (GKEK.Phase 1), GKEK.IsTerminal U lam qa A → GKEK.IsTerminal U lam qb B → GKEK.DiffPlacement U (GKEK.Phase.mk (Ψ.symm 0) 0) P Hs rs ({s | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 s < 4 * rs}, {y | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2 y < rs}) A → GKEK.DiffPlacement U (GKEK.Phase.mk (Ψ.symm 0) 0) P Hs rs ({s | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 s < 4 * rs}, {y | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2 y < rs}) B → (fun ε => (GKEK.capDiff hd U P Hs (γ / (1 + γ ^ 2)) A B ε).toReal) ~[𝓝[>] (0 : ℝ)] (fun ε => 2 * Real.sqrt (2 * Real.pi) * Λ ^ (1 / 4 : ℝ) / (γ * Real.Gamma (1 / 4)) * ε ^ (5 / 4 : ℝ) * Real.exp (-Hs / ε))) : ∀ rs ∈ Set.Ioc 0 rs₀, (hglobal : GKEK.DiffGlobal U qa qb (GKEK.Phase.mk (Ψ.symm 0) 0) (GKEK.psNormal γ (GKEK.psDir Ψ)) P Hs rs ({s | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 s < 4 * rs}, {y | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2 y < rs}) (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1) → ∀ lam, (hlevel : GKEK.IsLevel U qa qb lam) → ∀ (hB : GKEK.IsTerminal U lam qb B'), GKEK.DiffPlacement U (GKEK.Phase.mk (Ψ.symm 0) 0) P Hs rs ({s | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 s < 4 * rs}, {y | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2 y < rs}) B' → ∀ (A' : Set (GKEK.Phase 1)), A' ⊆ V₀ → (hA : GKEK.IsTerminal U lam qa A') → GKEK.DiffPlacement U (GKEK.Phase.mk (Ψ.symm 0) 0) P Hs rs ({s | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 s < 4 * rs}, {y | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2 y < rs}) A' → ∀ w : ℝ → ℝ → ℝ → GKEK.Phase 1 → ℝ, (∀ ε > 0, ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B' k (w ε k)) → (fun ε => (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)] (fun ε => γ * Real.Gamma (1 / 4) / (Λ ^ (1 / 4 : ℝ) * Real.sqrt Qa) * Real.sqrt (Real.pi / 2) * ε ^ (-(1 / 4 : ℝ)) * Real.exp ((Hs - U qa) / ε)) := by
  classical
  intro rs hrs hglobal lam hlevel hB hBplace A' hAsub hA hAplace w hw
  let z : GKEK.Phase 1 := GKEK.Phase.mk (Ψ.symm 0) 0
  let n : GKEK.Phase 1 := GKEK.psNormal γ (GKEK.psDir Ψ)
  let a : ℝ := γ / (1 + γ ^ 2)
  let g : ℝ → ℝ := (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1
  let G : EuclideanSpace ℝ (Fin (2 * 1 - 1)) → ℝ :=
    (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2
  let I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * 1 - 1))) :=
    ({s | g s < 4 * rs}, {y | G y < rs})
  have hProfile : GKEK.DiffProfiles U z P Hs rs I r₀ g G
      (fun u => C * u ^ (5 / 4 : ℝ)) := (hlocal rs hrs).1
  have hDefect : GKEK.DiffDefect U z P Hs I g G
      (fun ε => ε ^ (3 / 4 : ℝ)) := (hlocal rs hrs).2
  have hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I := by
    apply (GKEK.Internal.Examples.Quadratic.encDiffusiveSaddleAssembly
      hd U γ qa qb z n E P Hs a rs I).2
    refine ⟨hchart, r₀, g, G, (fun u => C * u ^ (5 / 4 : ℝ)), hProfile, hglobal, ?_⟩
    exact ⟨(fun ε => ε ^ (3 / 4 : ℝ)), hDefect⟩
  have hBplaced : Disjoint B' (closure ((fun c => z + P c) ''
      (WithLp.toLp 2 '' (I.1 ×ˢ I.2)))) ∧
      (∀ x ∈ B', GKEK.ham U x ≤ Hs - rs) := by
    simpa only [GKEK.DiffPlacement, GKEK.bridge] using hBplace
  have hAplaced : Disjoint A' (closure ((fun c => z + P c) ''
      (WithLp.toLp 2 '' (I.1 ×ˢ I.2)))) ∧
      (∀ x ∈ A', GKEK.ham U x ≤ Hs - rs) := by
    simpa only [GKEK.DiffPlacement, GKEK.bridge] using hAplace
  have hAsubVq : A' ⊆ Vq := hAsub.trans (subset_closure.trans hV₀Vq)
  have hTimeBase := hquadratic lam hlevel hB z n E P Hs a rs I hS
    hBplaced.1 hBplaced.2 A' hAsubVq hA hAplaced.1 hAplaced.2 w hw
  rcases hTimeBase with ⟨_, _, hTimeRatio, _⟩
  have hCapacity :=
    hcapacity rs hrs qa qb hU hglobal lam hlevel A' B' hA hB hAplace hBplace
  let numerator : ℝ → ℝ := fun ε =>
    GKEK.quadNumer U qa (Matrix.of fun _ _ => Qa) ε
  let cap : ℝ → ℝ := fun ε =>
    (GKEK.capDiff hd U P Hs (γ / (1 + γ ^ 2)) A' B' ε).toReal
  let numeratorModel : ℝ → ℝ := fun ε =>
    (2 * Real.pi * ε) * Real.exp (-U qa / ε) / Real.sqrt Qa
  let capModel : ℝ → ℝ := fun ε =>
    2 * Real.sqrt (2 * Real.pi) * Λ ^ (1 / 4 : ℝ) /
      (γ * Real.Gamma (1 / 4)) * ε ^ (5 / 4 : ℝ) * Real.exp (-Hs / ε)
  let F : ℝ → ℝ := fun ε =>
    γ * Real.Gamma (1 / 4) / (Λ ^ (1 / 4 : ℝ) * Real.sqrt Qa) *
      Real.sqrt (Real.pi / 2) * ε ^ (-(1 / 4 : ℝ)) *
        Real.exp ((Hs - U qa) / ε)
  have hdet : (Matrix.of fun _ _ => Qa : Matrix (Fin 1) (Fin 1) ℝ).det = Qa := by
    simp
  have hQaPos : 0 < Qa := by
    simpa only [hdet] using hQa.1.det_pos
  have hSqrtQa : 0 < Real.sqrt Qa := Real.sqrt_pos.2 hQaPos
  have hGamma : 0 < Real.Gamma (1 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hLambdaPow : 0 < Λ ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hΛ _
  have hNumerator : numerator = numeratorModel := by
    funext ε
    dsimp [numerator, numeratorModel, GKEK.quadNumer]
    norm_num [hdet]
  have hNumeratorEquivalent : numerator ~[𝓝[>] (0 : ℝ)] numeratorModel := by
    rw [hNumerator]
  have hCapEquivalent : cap ~[𝓝[>] (0 : ℝ)] capModel := by
    simpa only [cap, capModel] using hCapacity
  have hRootProduct : Real.sqrt (2 * Real.pi) * Real.sqrt (Real.pi / 2) = Real.pi := by
    calc
      Real.sqrt (2 * Real.pi) * Real.sqrt (Real.pi / 2) =
          Real.sqrt ((2 * Real.pi) * (Real.pi / 2)) := by
        rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
      _ = Real.pi := by
        rw [show (2 * Real.pi) * (Real.pi / 2) = Real.pi ^ 2 by ring,
          Real.sqrt_sq_eq_abs, abs_of_pos Real.pi_pos]
  have hRootRatio : Real.pi / Real.sqrt (2 * Real.pi) = Real.sqrt (Real.pi / 2) := by
    calc
      Real.pi / Real.sqrt (2 * Real.pi) =
          (Real.sqrt (2 * Real.pi) * Real.sqrt (Real.pi / 2)) /
            Real.sqrt (2 * Real.pi) := by rw [hRootProduct]
      _ = Real.sqrt (Real.pi / 2) := by
        field_simp [ne_of_gt (Real.sqrt_pos.2 (by positivity : 0 < 2 * Real.pi))]
  have hCoefficient :
      (2 * Real.pi / Real.sqrt Qa) *
          (γ * Real.Gamma (1 / 4) /
            (2 * Real.sqrt (2 * Real.pi) * Λ ^ (1 / 4 : ℝ))) =
        γ * Real.Gamma (1 / 4) /
          (Λ ^ (1 / 4 : ℝ) * Real.sqrt Qa) * Real.sqrt (Real.pi / 2) := by
    calc
      (2 * Real.pi / Real.sqrt Qa) *
          (γ * Real.Gamma (1 / 4) /
            (2 * Real.sqrt (2 * Real.pi) * Λ ^ (1 / 4 : ℝ))) =
          (γ * Real.Gamma (1 / 4) /
            (Λ ^ (1 / 4 : ℝ) * Real.sqrt Qa)) *
            (Real.pi / Real.sqrt (2 * Real.pi)) := by
        field_simp [ne_of_gt hSqrtQa, ne_of_gt hGamma, ne_of_gt hLambdaPow,
          ne_of_gt hγ, ne_of_gt (Real.sqrt_pos.2 (by positivity : 0 < 2 * Real.pi))]
      _ = γ * Real.Gamma (1 / 4) /
          (Λ ^ (1 / 4 : ℝ) * Real.sqrt Qa) * Real.sqrt (Real.pi / 2) := by
        rw [hRootRatio]
  have hBaseEq : (fun ε : ℝ => numeratorModel ε / capModel ε) =ᶠ[𝓝[>] (0 : ℝ)] F := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : ε ≠ 0 := ne_of_gt hε
    have hεPow : ε ^ (5 / 4 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos hε _).ne'
    have hLambdaPow0 : Λ ^ (1 / 4 : ℝ) ≠ 0 := hLambdaPow.ne'
    have hSqrt2Pi : 0 < Real.sqrt (2 * Real.pi) :=
      Real.sqrt_pos.2 (by positivity)
    have hExp0 : Real.exp (-Hs / ε) ≠ 0 := Real.exp_ne_zero _
    have hExpNumerator : Real.exp (-U qa / ε) / Real.exp (-Hs / ε) =
        Real.exp ((Hs - U qa) / ε) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    have hEpsilonPower : ε / ε ^ (5 / 4 : ℝ) = ε ^ (-(1 / 4 : ℝ)) := by
      calc
        ε / ε ^ (5 / 4 : ℝ) = ε ^ (1 : ℝ) / ε ^ (5 / 4 : ℝ) := by
          rw [Real.rpow_one]
        _ = ε ^ ((1 : ℝ) - 5 / 4) := (Real.rpow_sub hε (1 : ℝ) (5 / 4 : ℝ)).symm
        _ = ε ^ (-(1 / 4 : ℝ)) := by congr 1; ring
    calc
      numeratorModel ε / capModel ε =
          ((2 * Real.pi / Real.sqrt Qa) *
            (γ * Real.Gamma (1 / 4) /
              (2 * Real.sqrt (2 * Real.pi) * Λ ^ (1 / 4 : ℝ)))) *
            (ε / ε ^ (5 / 4 : ℝ)) *
            (Real.exp (-U qa / ε) / Real.exp (-Hs / ε)) := by
        dsimp [numeratorModel, capModel]
        field_simp [hε0, hεPow, hLambdaPow0, hSqrtQa.ne', hGamma.ne', hγ.ne',
          hSqrt2Pi.ne', hExp0, Real.exp_ne_zero]
      _ = ((2 * Real.pi / Real.sqrt Qa) *
            (γ * Real.Gamma (1 / 4) /
              (2 * Real.sqrt (2 * Real.pi) * Λ ^ (1 / 4 : ℝ)))) *
            ε ^ (-(1 / 4 : ℝ)) * Real.exp ((Hs - U qa) / ε) := by
        rw [hEpsilonPower, hExpNumerator]
      _ = F ε := by
        dsimp [F]
        rw [hCoefficient]
  have hBase : (fun ε : ℝ => numeratorModel ε / capModel ε) ~[𝓝[>] (0 : ℝ)] F := by
    exact (Asymptotics.IsEquivalent.refl : F ~[𝓝[>] (0 : ℝ)] F).congr_left hBaseEq.symm
  have hRatio : (fun ε : ℝ => numerator ε / cap ε) ~[𝓝[>] (0 : ℝ)] F :=
    (hNumeratorEquivalent.div hCapEquivalent).trans hBase
  have hResult := hTimeRatio.trans hRatio
  simpa only [F] using hResult

end GKEK.Internal.Examples.Power

end
