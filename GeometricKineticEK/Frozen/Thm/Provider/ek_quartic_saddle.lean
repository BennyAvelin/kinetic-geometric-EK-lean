/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.Phase_q
public import GeometricKineticEK.Frozen.Defs.Phase_mk
public import GeometricKineticEK.Frozen.Defs.Chart
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.IsPenalizedSolution
public import GeometricKineticEK.Frozen.Defs.hitTime
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.capDiff
public import GeometricKineticEK.Frozen.Defs.QuadMin
public import GeometricKineticEK.Frozen.Defs.DiffChart
public import GeometricKineticEK.Frozen.Defs.DiffProfiles
public import GeometricKineticEK.Frozen.Defs.DiffGlobal
public import GeometricKineticEK.Frozen.Defs.DiffDefect
public import GeometricKineticEK.Frozen.Defs.DiffPlacement
public import GeometricKineticEK.Frozen.Defs.psNormal
public import GeometricKineticEK.Frozen.Defs.psDir
public import GeometricKineticEK.Frozen.Defs.psProfiles
public import GeometricKineticEK.Helper.Examples.Power.CpCorKineticQuarticLocalSpecialization
public import GeometricKineticEK.Helper.Examples.Power.CpCorKineticQuarticCapacity
public import GeometricKineticEK.Helper.Examples.Power.CpCorKineticQuarticTime
public import GeometricKineticEK.Helper.Examples.Power.CpCorKineticQuarticUniformTime
public import GeometricKineticEK.Helper.Examples.Power.CpCorKineticQuarticCommonNeighborhood

/-!
# Provider for the frozen anchor `GKEK.ek_quartic_saddle`

The provider proves `GKEK.Internal.ek_quartic_saddle` with the type of the frozen anchor
`GeometricKineticEK/Frozen/Thm/ek_quartic_saddle.lean`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Asymptotics GKEK
open scoped ENNReal NNReal Laplacian
open GKEK.Raw
open scoped Matrix

set_option linter.style.longLine false

namespace GKEK.Internal

variable {d : ℕ}

/-- Remark (cp:cor:kinetic-quartic): prove the frozen one-dimensional quartic-saddle package from
the lemmas on the local saddle, capacity, hitting time and starting neighborhood. -/
theorem ek_quartic_saddle (hd : Module.finrank ℝ (Phase 1) = (2 * 1 - 1) + 1)
    (U : Pos 1 → ℝ) (γ : ℝ) (hγ : 0 < γ) (Λ : ℝ) (hΛ : 0 < Λ) (Hs : ℝ)
    (Ψ : Pos 1 ≃ᵃⁱ[ℝ] Chart (1 - 1))
    (O : Set (Pos 1)) (hO : IsOpen O) (hcenter : Ψ.symm 0 ∈ O)
    (hloc : EqOn U (fun q => Hs - Λ * |(WithLp.ofLp (Ψ q)).1| ^ (4 : ℝ)) O)
    (E : EuclideanSpace ℝ (Fin (2 * 1 - 1)) →ₗᵢ[ℝ] Phase 1)
    (P : Chart (2 * 1 - 1) ≃L[ℝ] Phase 1)
    (hchart : DiffChart γ (psNormal γ (psDir Ψ)) E P (γ / (1 + γ ^ 2))) :
    let z : Phase 1 := Phase.mk (Ψ.symm 0) 0
    let g := (psProfiles γ Λ 4 Ψ (fun _ => 0) E).1
    let G := (psProfiles γ Λ 4 Ψ (fun _ => 0) E).2
    let a := γ / (1 + γ ^ 2)
    ∀ r₀ > 0, (∀ s y, g s < r₀ → G y < r₀ → (z + P (WithLp.toLp 2 (s, y))).q ∈ O) →
    ∃ rs₀ > 0, ∃ C : ℝ, 4 * rs₀ < r₀ ∧ 0 ≤ C ∧
      (∀ rs ∈ Ioc 0 rs₀,
        DiffProfiles U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) r₀ g G
            (fun u => C * u ^ (5 / 4 : ℝ)) ∧
        DiffDefect U z P Hs ({s | g s < 4 * rs}, {y | G y < rs}) g G
            (fun ε => ε ^ (3 / 4 : ℝ))) ∧
      (∀ rs ∈ Ioc 0 rs₀, ∀ qa qb : Pos 1, Standing U qa qb →
        DiffGlobal U qa qb z (psNormal γ (psDir Ψ)) P Hs rs
          ({s | g s < 4 * rs}, {y | G y < rs}) g →
        ∀ lam, IsLevel U qa qb lam → ∀ A' B' : Set (Phase 1),
          IsTerminal U lam qa A' → IsTerminal U lam qb B' →
          DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) A' →
          DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) B' →
          (fun ε => (capDiff hd U P Hs a A' B' ε).toReal) ~[𝓝[>] (0 : ℝ)]
            fun ε => 2 * Real.sqrt (2 * Real.pi) * Λ ^ (1 / 4 : ℝ) / (γ * Real.Gamma (1 / 4)) *
              ε ^ (5 / 4 : ℝ) * Real.exp (-Hs / ε)) ∧
      (∀ qa qb : Pos 1, Standing U qa qb →
        ∀ Qa : ℝ, QuadMin U qa (Matrix.of fun _ _ => Qa) →
        ∀ B' : Set (Phase 1), ∃ V₀ ∈ 𝓝 (Phase.mk qa 0), IsOpen V₀ ∧ ∀ rs ∈ Ioc 0 rs₀,
          DiffGlobal U qa qb z (psNormal γ (psDir Ψ)) P Hs rs
            ({s | g s < 4 * rs}, {y | G y < rs}) g →
          ∀ lam, IsLevel U qa qb lam → IsTerminal U lam qb B' →
          DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) B' →
          Disjoint (closure V₀) B' ∧ ∀ A' ⊆ V₀, IsTerminal U lam qa A' →
          DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) A' →
          ∀ w : ℝ → ℝ → ℝ → Phase 1 → ℝ,
            (∀ ε > 0, ∀ k > 0, IsPenalizedSolution U γ ε B' k (w ε k)) →
            ((fun ε => (Raw.hitTime (w ε) (Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
              fun ε => γ * Real.Gamma (1 / 4) / (Λ ^ (1 / 4 : ℝ) * Real.sqrt Qa) *
                Real.sqrt (Real.pi / 2) * ε ^ (-(1 / 4 : ℝ)) * Real.exp ((Hs - U qa) / ε)) ∧
            ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V₀, Raw.hitTime (w ε) x < ∞ ∧
              |(Raw.hitTime (w ε) x).toReal / (γ * Real.Gamma (1 / 4) / (Λ ^ (1 / 4 : ℝ) *
                Real.sqrt Qa) * Real.sqrt (Real.pi / 2) * ε ^ (-(1 / 4 : ℝ)) *
                Real.exp ((Hs - U qa) / ε)) - 1| ≤ η) := by
  dsimp only
  intro r₀ hr₀ hprojection
  obtain ⟨rs₀, hrs₀, C, hbridge, hC, hrest⟩ :=
    GKEK.Internal.Examples.Power.quarticLocalSpecialization
      hd U γ Λ Hs hγ hΛ Ψ O hO hcenter hloc E P hchart r₀ hr₀ hprojection
  rcases hrest with ⟨hlocal, hrest⟩
  rcases hrest with ⟨_, hPower⟩
  have hcapacity := GKEK.Internal.Examples.Power.quarticCapacity
    hd U γ Λ Hs hγ hΛ Ψ O hO hcenter hloc E P hchart r₀ hr₀ hprojection
    rs₀ hrs₀ hbridge C hC hlocal hPower
  refine ⟨rs₀, hrs₀, C, hbridge, hC, ?_, ?_, ?_⟩
  · exact hlocal
  · exact hcapacity
  · intro qa qb hStanding Qa hQa B'
    obtain ⟨Vq, hVq, hquadratic, Vgeom, hVgeom, hVgeomOpen,
      V₀, hV₀, hV₀open, hcert⟩ :=
      GKEK.Internal.Examples.Power.quarticCommonNeighborhood
        hd U γ hγ qa qb hStanding Qa hQa B'
    rcases hcert with ⟨hclosureV₀, hgeometryBranch, hlevelingBranch⟩
    refine ⟨V₀, hV₀, hV₀open, ?_⟩
    intro rs hrs hglobal lam hlevel hB hBplace
    obtain ⟨ρ, b₁, b₂, b₃, rq, rp, Q₀, Δgeom, hρ, hball, hham, hb₁b₂,
      hb₂b₃, hrq, hrp, hQ₀, hQ₀open, hVgeomQ, hQ₀sub, hΔeq, hΔpos,
      hminimum, hboundary, hVgeomClear⟩ :=
      hgeometryBranch ⟨lam, hlevel, hB⟩
    have hclosureV₀Vq : closure V₀ ⊆ Vq := fun x hx => (hclosureV₀ hx).1
    have hclosureV₀Vgeom : closure V₀ ⊆ Vgeom := fun x hx => (hclosureV₀ hx).2
    have hclear : Disjoint (closure V₀) B' :=
      hVgeomClear.mono_left
        (closure_mono (subset_closure.trans hclosureV₀Vgeom))
    refine ⟨hclear, ?_⟩
    intro A' hAsub hA hAplace w hw
    obtain ⟨Vlev, hVlevNhd, hVlevOpen, hVlevAvoid, hclosureV₀Vlev,
      Δlev, hΔlev, hleveling⟩ := hlevelingBranch ⟨lam, hlevel, hB⟩
    have hV₀cert : closure V₀ ⊆ Vq ∩ Vgeom ∩ Vlev := by
      intro x hx
      exact ⟨⟨hclosureV₀Vq hx, hclosureV₀Vgeom hx⟩, hclosureV₀Vlev hx⟩
    have hcenterTime := GKEK.Internal.Examples.Power.quarticTime
      hd U γ Λ Hs hγ hΛ Ψ O hO hcenter hloc E P hchart r₀ hr₀ hprojection
      qa qb hStanding Qa hQa B' rs₀ hrs₀ hbridge C hC hlocal
      Vq V₀ hVq hV₀ hV₀open hclosureV₀Vq hquadratic hcapacity
    have hleveling' :
        ∀ rs ∈ Ioc 0 rs₀, ∀ lam, IsLevel U qa qb lam →
          ∀ hB : IsTerminal U lam qb B',
          ∀ z' n' : Phase 1,
          ∀ E' : EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] Phase 1,
          ∀ P' : Chart 1 ≃L[ℝ] Phase 1,
          ∀ Hs' a' : ℝ,
          DiffusiveSaddle hd U γ qa qb z' n' E' P' Hs' a' rs
            ({s | (psProfiles γ Λ 4 Ψ (fun _ => 0) E').1 s < 4 * rs},
             {y | (psProfiles γ Λ 4 Ψ (fun _ => 0) E').2 y < rs}) →
          ∀ c₀, 0 < c₀ → c₀ < Δlev / 4 →
          ∃ Clev ε₀ : ℝ, 0 < Clev ∧ 0 < ε₀ ∧
            ∀ w : ℝ → ℝ → ℝ → Phase 1 → ℝ,
            (∀ ε > 0, ∀ k > 0, IsPenalizedSolution U γ ε B' k (w ε k)) →
            ∀ ε, 0 < ε → ε < ε₀ →
              let rawT : Phase 1 → ℝ≥0∞ := fun x => Raw.hitTime (w ε) x
              let T : Phase 1 → ℝ := fun x => (rawT x).toReal
              rawT (Phase.mk qa 0) < ⊤ ∧ 0 < T (Phase.mk qa 0) ∧
                ContinuousOn T Vlev ∧
                ∀ x ∈ Vlev,
                  rawT x < ⊤ ∧
                    |T x / T (Phase.mk qa 0) - 1| ≤ Clev * Real.exp (-c₀ / ε) := by
      intro rs _hrs lam hlevel hB z' n' E' P' Hs' a' hS c₀ hc₀ hc₀Δ
      exact hleveling lam hlevel hB z' n' E' P' Hs' a' rs
        ({s | (psProfiles γ Λ 4 Ψ (fun _ => 0) E').1 s < 4 * rs},
         {y | (psProfiles γ Λ 4 Ψ (fun _ => 0) E').2 y < rs}) hS c₀ hc₀ hc₀Δ
    have huniform := GKEK.Internal.Examples.Power.quarticUniformTime
      hd U γ Λ Hs hγ hΛ Ψ O hO hcenter hloc E P hchart r₀ hr₀ hprojection
      qa qb hStanding Qa hQa B' rs₀ hrs₀ hbridge C hC hlocal
      Vq Vgeom V₀ Vlev hVq hVgeom hV₀ hV₀open hV₀cert
      hVlevNhd hVlevOpen hVlevAvoid Δlev hΔlev hleveling' hcenterTime
    refine ⟨hcenterTime rs hrs hglobal lam hlevel hB hBplace A' hAsub hA hAplace w hw,
      ?_⟩
    exact huniform rs hrs lam hlevel A' hAsub hA hB hglobal hAplace hBplace w hw

end GKEK.Internal

end
