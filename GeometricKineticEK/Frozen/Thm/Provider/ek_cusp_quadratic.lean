/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.Phase_mk
public import GeometricKineticEK.Frozen.Defs.Chart
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.IsPenalizedSolution
public import GeometricKineticEK.Frozen.Defs.hitTime
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.capCusp
public import GeometricKineticEK.Frozen.Defs.QuadMin
public import GeometricKineticEK.Frozen.Defs.CuspSepData
public import GeometricKineticEK.Frozen.Defs.CuspSaddleSep
public import GeometricKineticEK.Frozen.Defs.quadForm
public import GeometricKineticEK.Helper.Examples.Cusp.ShCorCuspTimeCapacity
public import GeometricKineticEK.Helper.Examples.Cusp.ShCorCuspTimeCenterTime
public import GeometricKineticEK.Helper.Examples.Cusp.ShCorCuspTimeUniformTime
public import GeometricKineticEK.Helper.Examples.Cusp.ShCorCuspTimeCommonNeighborhood

/-!
# Provider for the frozen anchor `GKEK.ek_cusp_quadratic`

The provider proves `GKEK.Internal.ek_cusp_quadratic` with the type of the frozen anchor
`GeometricKineticEK/Frozen/Thm/ek_cusp_quadratic.lean`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics GKEK
open scoped ENNReal NNReal Laplacian
open GKEK.Raw
open scoped Matrix

set_option linter.style.longLine false

namespace GKEK.Internal

variable {d : ℕ}

/-- **Corollary (sh:cor:cusp-time)**. Choose the common neighborhood first, then combine the
capacity, center-time, and uniform-time results on that same neighborhood. -/
theorem ek_cusp_quadratic (d : ℕ) (hd0 : 0 < d)
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb)
    (Qa : Matrix (Fin d) (Fin d) ℝ) (hQa : QuadMin U qa Qa)
    (B : Set (Phase d)) :
    ∃ V₀ ∈ 𝓝 (Phase.mk qa 0), ∀ lam : ℝ, IsLevel U qa qb lam → IsTerminal U lam qb B →
      ∀ γ > 0,
      ∀ (Ψ : Pos d ≃ᵃⁱ[ℝ] Chart (d - 1)) (Hs a₀ r₀ rs : ℝ)
        (Y₀ : Set (EuclideanSpace ℝ (Fin (d - 1)))) (g ω : ℝ → ℝ)
        (Qp : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ), Qp.PosDef →
        CuspSepData hd U qa qb Ψ Hs a₀ r₀ rs Y₀ g (quadForm Qp) ω →
        (∀ s ∈ Ioo (-a₀) a₀, ∀ y ∈ Y₀,
          U (Ψ.symm (WithLp.toLp 2 (s, y))) = Hs - g s + quadForm Qp y) →
      ∀ A ⊆ V₀, IsTerminal U lam qa A →
      ∀ w : ℝ → ℝ → ℝ → Phase d → ℝ,
        (∀ ε > 0, ∀ k > 0, IsPenalizedSolution U γ ε B k (w ε k)) →
        ((fun ε => (capCusp hd U A B ε).toReal) ~[𝓝[>] (0 : ℝ)]
            fun ε => ε * (2 * Real.pi * ε) ^ ((d : ℝ) - 1) / Real.sqrt Qp.det *
              Real.exp (-Hs / ε)) ∧
        ((fun ε => (Raw.hitTime (w ε) (Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
          fun ε => 2 * Real.pi * Real.sqrt (Qp.det / Qa.det) *
            Real.exp ((Hs - U qa) / ε)) ∧
        ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V₀,
          Raw.hitTime (w ε) x < ∞ ∧
            |(Raw.hitTime (w ε) x).toReal /
              (2 * Real.pi * Real.sqrt (Qp.det / Qa.det) *
                Real.exp ((Hs - U qa) / ε)) - 1| ≤ η := by
  classical
  obtain ⟨Vquad, hVquad, V₀, hV₀, hV₀quad, hCommon⟩ :=
    GKEK.Internal.Examples.Cusp.cuspTimeCommonNeighborhood hd0 hd U qa qb hU Qa hQa B
  rcases hCommon with hNoLevel | hAdmissible
  · refine ⟨V₀, hV₀, ?_⟩
    intro lam hlevel hB γ hγ Ψ Hs a₀ r₀ rs Y₀ g ω Qp hQp hSep hExact A hAV₀ hA w hw
    exact False.elim (hNoLevel ⟨lam, hlevel, hB⟩)
  · rcases hAdmissible with
      ⟨ρ, b₁, b₂, b₃, rq, rp, Q₀, Vlev, Δ₀, hRest⟩
    rcases hRest with
      ⟨hGeometry, hVlev, hV₀lev, hV₀B, hQuadCallback, hLevCallback⟩
    refine ⟨V₀, hV₀, ?_⟩
    intro lam hlevel hB γ hγ Ψ Hs a₀ r₀ rs Y₀ g ω Qp hQp hSep hExact A hAV₀ hA w hw
    have hSaddle : CuspSaddleSep hd U qa qb :=
      ⟨Ψ, Hs, a₀, r₀, rs, Y₀, g, quadForm Qp, ω, hSep⟩
    have hCapacity := GKEK.Internal.Examples.Cusp.cuspTimeCapacity hd U qa qb hU lam hlevel
      A B hA hB γ hγ Ψ Hs a₀ r₀ rs Y₀ g ω Qp hQp hSep hExact
    obtain ⟨_hTimeFinite, _hCenterCapacityGuard, hCenter⟩ :=
      GKEK.Internal.Examples.Cusp.cuspTimeCenter hd0 hd U qa qb hU Qa hQa B Vquad Vlev V₀
        hVquad hVlev hV₀ hV₀quad hV₀lev hQuadCallback lam hlevel hB γ hγ Ψ Hs a₀ r₀ rs
        Y₀ g ω Qp hQp hSep hExact A hAV₀ hA w hw
    have hDelta : 0 < Δ₀ :=
      hGeometry.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hc₀ : 0 < Δ₀ / 8 := by positivity
    have hcΔ : Δ₀ / 8 < Δ₀ / 4 := by linarith only [hDelta]
    have hUniform := GKEK.Internal.Examples.Cusp.cuspTimeUniform hd0 hd U qa qb hU Qa hQa B
      Vquad Vlev V₀ hVquad hVlev hV₀ hV₀quad hV₀lev hV₀B ρ b₁ b₂ b₃ rq rp Q₀ Δ₀
      hGeometry hLevCallback lam γ hlevel hB hγ hSaddle (Δ₀ / 8) hc₀ hcΔ Ψ Hs a₀ r₀ rs
      Y₀ g ω Qp hQp hSep hExact A hAV₀ hA w hw hCenter
    exact ⟨hCapacity.2, hCenter, hUniform⟩

end GKEK.Internal

end
