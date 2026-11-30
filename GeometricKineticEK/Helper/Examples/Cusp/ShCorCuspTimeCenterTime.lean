/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.Phase_mk
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.IsPenalizedSolution
public import GeometricKineticEK.Frozen.Defs.hitTime
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.capCusp
public import GeometricKineticEK.Frozen.Defs.QuadMin
public import GeometricKineticEK.Frozen.Defs.CuspSaddleSep
public import GeometricKineticEK.Frozen.Defs.CuspSepData
public import GeometricKineticEK.Frozen.Defs.quadNumer
public import GeometricKineticEK.Frozen.Defs.quadForm
public import GeometricKineticEK.Helper.Examples.Cusp.EncCuspSeparablePackage
public import GeometricKineticEK.Helper.Examples.Cusp.ShCorCuspTimeSeparablePackage
public import GeometricKineticEK.Helper.Examples.Cusp.ShCorCuspTimeCapacity

/-! # Center time at a separable quadratic cusp -/

@[expose] public section

open Filter Topology Set Asymptotics
open scoped Matrix

namespace GKEK.Internal.Examples.Cusp

set_option linter.unusedVariables false in
set_option linter.style.longLine false in
/-- The center time step in the proof of Corollary (sh:cor:cusp-time): the manuscript, equation
(sh:eq:cusp-time). Combine the quadratic-well center callback with the explicit separable
cusp-capacity equivalent. -/
theorem cuspTimeCenter {d : ℕ}
    (hd0 : 0 < d)
    (hd : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb)
    (Qa : Matrix (Fin d) (Fin d) ℝ)
    (hQa : GKEK.QuadMin U qa Qa)
    (B Vquad Vlev V₀ : Set (GKEK.Phase d))
    (hVquad : Vquad ∈ 𝓝 (GKEK.Phase.mk qa 0))
    (hVlev : Vlev ∈ 𝓝 (GKEK.Phase.mk qa 0))
    (hV₀ : V₀ ∈ 𝓝 (GKEK.Phase.mk qa 0))
    (hV₀quad : V₀ ⊆ Vquad) (hV₀lev : V₀ ⊆ Vlev)
    (hQuadCallback : ∀ lam, GKEK.IsLevel U qa qb lam → GKEK.IsTerminal U lam qb B → ∀ γ, 0 < γ → ∀ hSep : GKEK.CuspSaddleSep hd U qa qb, ∀ A, A ⊆ Vquad → GKEK.IsTerminal U lam qa A → ∀ w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ, (∀ ε > 0, ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) → (∀ᶠ ε in 𝓝[>] (0 : ℝ), GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0) < ⊤) ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < GKEK.capCusp hd U A B ε ∧ GKEK.capCusp hd U A B ε < ⊤) ∧ (fun ε => (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)] (fun ε => GKEK.quadNumer U qa Qa ε / (GKEK.capCusp hd U A B ε).toReal))
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (hB : GKEK.IsTerminal U lam qb B) (γ : ℝ) (hγ : 0 < γ)
    (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1))
    (Hs a₀ r₀ rs : ℝ) (Y₀ : Set (EuclideanSpace ℝ (Fin (d - 1))))
    (g ω : ℝ → ℝ) (Qp : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ)
    (hQp : Qp.PosDef)
    (hSep : GKEK.CuspSepData hd U qa qb Ψ Hs a₀ r₀ rs Y₀ g
      (GKEK.quadForm Qp) ω)
    (hExact : ∀ s ∈ Ioo (-a₀) a₀, ∀ y ∈ Y₀,
      U (Ψ.symm (WithLp.toLp 2 (s, y))) = Hs - g s + GKEK.quadForm Qp y)
    (A : Set (GKEK.Phase d)) (hAV₀ : A ⊆ V₀)
    (hA : GKEK.IsTerminal U lam qa A)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ ε > 0, ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ),
      GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0) < ⊤) ∧
    (∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < GKEK.capCusp hd U A B ε ∧ GKEK.capCusp hd U A B ε < ⊤) ∧
    (fun ε => (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
      (fun ε => 2 * Real.pi * Real.sqrt (Qp.det / Qa.det) *
        Real.exp ((Hs - U qa) / ε)) := by
  classical
  have hAquad : A ⊆ Vquad := hAV₀.trans hV₀quad
  have hencoded := GKEK.Internal.Examples.Cusp.cuspSepDataEncoding hd U qa qb Ψ Hs a₀ r₀ rs
    Y₀ g (GKEK.quadForm Qp) ω
  obtain ⟨geo, hchart, hheight, hradius, _hcompact, _hsaddleRadius, hdomain,
      hunstable, htransverse, _hmodulus, hsharp, _hmix⟩ := hencoded.2.mp hSep
  have hExactGeo : ∀ s ∈ Ioo (-geo.radius) geo.radius, ∀ y ∈ geo.transverseDomain,
      U (geo.chart.symm (WithLp.toLp 2 (s, y))) =
        geo.height - geo.unstable s + GKEK.quadForm Qp y := by
    intro s hs y hy
    simpa only [hchart, hheight, hradius, hdomain, hunstable] using
      hExact s (by simpa only [hradius] using hs) y
        (by simpa only [hdomain] using hy)
  have hSaddle : GKEK.CuspSaddleSep hd U qa qb :=
    (GKEK.Internal.Examples.Cusp.cuspTimeSeparablePackage hd U qa qb geo hsharp Qp hQp
      htransverse hExactGeo).1
  obtain ⟨hTimeFinite, hCapFinite, hCenterQuad⟩ :=
    hQuadCallback lam hlevel hB γ hγ hSaddle A hAquad hA w hw
  obtain ⟨_hCapacityGuard, hCapacityEquivalent⟩ :=
    GKEK.Internal.Examples.Cusp.cuspTimeCapacity hd U qa qb hU lam hlevel A B hA hB γ hγ
      Ψ Hs a₀ r₀ rs Y₀ g ω Qp hQp hSep hExact
  let N : ℝ → ℝ := fun ε => GKEK.quadNumer U qa Qa ε
  let C : ℝ → ℝ := fun ε => (GKEK.capCusp hd U A B ε).toReal
  let S : ℝ → ℝ := fun ε =>
    ε * (2 * Real.pi * ε) ^ ((d : ℝ) - 1) / Real.sqrt Qp.det *
      Real.exp (-Hs / ε)
  let F : ℝ → ℝ := fun ε =>
    2 * Real.pi * Real.sqrt (Qp.det / Qa.det) *
      Real.exp ((Hs - U qa) / ε)
  have hCenter :
      (fun ε => (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
        (fun ε => N ε / C ε) := by
    simpa only [N, C] using hCenterQuad
  have hC : C ~[𝓝[>] (0 : ℝ)] S := by
    simpa only [C, S] using hCapacityEquivalent
  have hBaseEq : (fun ε : ℝ => N ε / S ε) =ᶠ[𝓝[>] (0 : ℝ)] F := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεne : ε ≠ 0 := ne_of_gt hε
    have hbpos : 0 < 2 * Real.pi * ε :=
      mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos) hε
    have hQpdet : 0 < Qp.det := hQp.det_pos
    have hQadet : 0 < Qa.det := hQa.1.det_pos
    have hsqrtQp : 0 < Real.sqrt Qp.det := Real.sqrt_pos.2 hQpdet
    have hsqrtQa : 0 < Real.sqrt Qa.det := Real.sqrt_pos.2 hQadet
    have hpow :
        (2 * Real.pi * ε) ^ (d : ℝ) =
          (2 * Real.pi * ε) * (2 * Real.pi * ε) ^ ((d : ℝ) - 1) := by
      calc
        (2 * Real.pi * ε) ^ (d : ℝ) =
            (2 * Real.pi * ε) ^ (((d : ℝ) - 1) + 1) := by congr 1; ring
        _ = (2 * Real.pi * ε) ^ ((d : ℝ) - 1) *
            (2 * Real.pi * ε) ^ (1 : ℝ) := by
              rw [Real.rpow_add hbpos]
        _ = (2 * Real.pi * ε) * (2 * Real.pi * ε) ^ ((d : ℝ) - 1) := by
          rw [Real.rpow_one]
          ring
    have hdetSqrt :
        Real.sqrt Qp.det / Real.sqrt Qa.det = Real.sqrt (Qp.det / Qa.det) := by
      symm
      exact Real.sqrt_div (le_of_lt hQpdet) Qa.det
    have hexp :
        Real.exp (-U qa / ε) / Real.exp (-Hs / ε) =
          Real.exp ((Hs - U qa) / ε) := by
      calc
        Real.exp (-U qa / ε) / Real.exp (-Hs / ε) =
            Real.exp ((-U qa / ε) - (-Hs / ε)) := (Real.exp_sub _ _).symm
        _ = Real.exp ((Hs - U qa) / ε) := by congr 1; field_simp; ring
    dsimp [N, S, F, GKEK.quadNumer]
    rw [hpow]
    calc
      ((2 * Real.pi * ε) * (2 * Real.pi * ε) ^ ((d : ℝ) - 1) *
          Real.exp (-U qa / ε) / Real.sqrt Qa.det) /
          (ε * (2 * Real.pi * ε) ^ ((d : ℝ) - 1) / Real.sqrt Qp.det *
            Real.exp (-Hs / ε)) =
        (2 * Real.pi) * (Real.sqrt Qp.det / Real.sqrt Qa.det) *
          (Real.exp (-U qa / ε) / Real.exp (-Hs / ε)) := by
            field_simp [hεne, ne_of_gt hbpos, hsqrtQp.ne', hsqrtQa.ne',
              Real.exp_ne_zero]
      _ = 2 * Real.pi * Real.sqrt (Qp.det / Qa.det) *
          Real.exp ((Hs - U qa) / ε) := by rw [hdetSqrt, hexp]
  have hBase : (fun ε => N ε / S ε) ~[𝓝[>] (0 : ℝ)] F := by
    exact (IsEquivalent.refl : F ~[𝓝[>] (0 : ℝ)] F).congr_left hBaseEq.symm
  have hRatio : (fun ε => N ε / C ε) ~[𝓝[>] (0 : ℝ)] F :=
    ((IsEquivalent.refl).div hC).trans hBase
  exact ⟨hTimeFinite, hCapFinite, hCenter.trans hRatio⟩

end GKEK.Internal.Examples.Cusp

end
