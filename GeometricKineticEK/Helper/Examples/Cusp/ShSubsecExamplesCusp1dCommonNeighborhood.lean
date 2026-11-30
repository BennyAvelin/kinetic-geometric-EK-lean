/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Thm.ek_cusp_quadratic_well
public import GeometricKineticEK.Helper.Assembly.CorEkUniform
public import GeometricKineticEK.Helper.Examples.Cusp.ShSubsecExamplesCusp1dQuadraticMinimum
public import GeometricKineticEK.Helper.Examples.Cusp.ShSubsecExamplesCusp1dStanding

/-! # Common neighborhood for the one-dimensional cusp example -/

@[expose] public section

open Filter Topology Set Asymptotics
open scoped ENNReal NNReal Matrix

namespace GKEK.Internal.Examples.Cusp

set_option linter.unusedVariables false in
/-- Section (sh:subsec:examples). Choose a common neighborhood inside the quadratic-well and
relative-leveling neighborhoods. -/
theorem cusp1dCommonNeighborhood {hd : Module.finrank ℝ (GKEK.Pos 1) = (1 - 1) + 1} (B : Set
    (GKEK.Phase 1)) : ∃ Vquad ∈ 𝓝 (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0), ∃ V₀,
    V₀ ∈ 𝓝 (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0) ∧ V₀ ⊆ Vquad ∧ (¬ (∃ lam,
    GKEK.IsLevel GKEK.cusp1dU (EuclideanSpace.single 0 (-1 : ℝ)) (EuclideanSpace.single 0
    1) lam ∧ GKEK.IsTerminal GKEK.cusp1dU lam (EuclideanSpace.single 0 1) B) ∨ ∃ ρ b₁ b₂ b₃
    rq rp : ℝ, ∃ Q₀ Vlev : Set (GKEK.Phase 1), ∃ Δ₀ : ℝ, (0 < ρ ∧ Disjoint (Metric.closedBall
    (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0) ρ) B ∧ (∀ x ∈ Metric.closedBall
    (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0) ρ, GKEK.ham GKEK.cusp1dU
    (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0) ≤ GKEK.ham GKEK.cusp1dU x ∧
    (GKEK.ham GKEK.cusp1dU x = GKEK.ham GKEK.cusp1dU (GKEK.Phase.mk
    (EuclideanSpace.single 0 (-1 : ℝ)) 0) → x = GKEK.Phase.mk (EuclideanSpace.single 0 (-1 :
    ℝ)) 0)) ∧ GKEK.ham GKEK.cusp1dU (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0) <
    b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧ b₃ < sInf (GKEK.ham GKEK.cusp1dU '' Metric.sphere
    (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0) ρ) ∧ 0 < rq ∧ 0 < rp ∧ Q₀ =
    GKEK.Internal.Wells.phaseProductCube (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0)
    rq rp ∧ IsOpen Q₀ ∧ IsOpen Vlev ∧ GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0 ∈
    Vlev ∧ closure Vlev ⊆ Q₀ ∧ Vlev ⊆ Bᶜ ∧ closure Q₀ ⊆ {x | GKEK.ham GKEK.cusp1dU x < b₁}
    ∧ Δ₀ = b₁ - sSup (GKEK.ham GKEK.cusp1dU '' Q₀) ∧ 0 < Δ₀) ∧ Vlev ∈ 𝓝 (GKEK.Phase.mk
    (EuclideanSpace.single 0 (-1 : ℝ)) 0) ∧ V₀ ⊆ Vlev ∧ V₀ ⊆ Bᶜ ∧ (∀ lam, GKEK.IsLevel
    GKEK.cusp1dU (EuclideanSpace.single 0 (-1 : ℝ)) (EuclideanSpace.single 0 1) lam →
    GKEK.IsTerminal GKEK.cusp1dU lam (EuclideanSpace.single 0 1) B → ∀ γ, 0 < γ → ∀ hSaddle
    : GKEK.CuspSaddle hd GKEK.cusp1dU (EuclideanSpace.single 0 (-1 : ℝ))
    (EuclideanSpace.single 0 1), ∀ A, A ⊆ Vquad → GKEK.IsTerminal GKEK.cusp1dU lam
    (EuclideanSpace.single 0 (-1 : ℝ)) A → ∀ w : ℝ → ℝ → ℝ → GKEK.Phase 1 → ℝ, (∀ ε > 0, ∀ k >
    0, GKEK.IsPenalizedSolution GKEK.cusp1dU γ ε B k (w ε k)) → (∀ᶠ ε in 𝓝[>] (0 : ℝ),
    GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0) < ⊤) ∧ (∀ᶠ ε
    in 𝓝[>] (0 : ℝ), 0 < GKEK.capCusp hd GKEK.cusp1dU A B ε ∧ GKEK.capCusp hd
    GKEK.cusp1dU A B ε < ⊤) ∧ (fun ε => (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk
    (EuclideanSpace.single 0 (-1 : ℝ)) 0)).toReal) ~[𝓝[>] (0 : ℝ)] (fun ε => GKEK.quadNumer
    GKEK.cusp1dU (EuclideanSpace.single 0 (-1 : ℝ)) (Matrix.diagonal (fun _ : Fin 1 => (2 :
    ℝ))) ε / (GKEK.capCusp hd GKEK.cusp1dU A B ε).toReal)) ∧ ( ∀ γ, 0 < γ → ∀ lam,
    GKEK.IsLevel GKEK.cusp1dU (EuclideanSpace.single 0 (-1 : ℝ)) (EuclideanSpace.single 0
    1) lam → GKEK.IsTerminal GKEK.cusp1dU lam (EuclideanSpace.single 0 1) B → ∀ (_hcase :
    (∃ hdP : Module.finrank ℝ (GKEK.Pos 1) = (1 - 1) + 1, GKEK.CuspSaddle hdP GKEK.cusp1dU
    (EuclideanSpace.single 0 (-1 : ℝ)) (EuclideanSpace.single 0 1)) ∨ (∃ hdP : Module.finrank
    ℝ (GKEK.Pos 1) = (1 - 1) + 1, GKEK.Internal.Assembly.SeparableCuspSaddle hdP
    GKEK.cusp1dU (EuclideanSpace.single 0 (-1 : ℝ)) (EuclideanSpace.single 0 1)) ∨ ∃ hdΦ :
    Module.finrank ℝ (GKEK.Phase 1) = (2 * 1 - 1) + 1, ∃ z n : GKEK.Phase 1, ∃ E :
    EuclideanSpace ℝ (Fin (2 * 1 - 1)) →ₗᵢ[ℝ] GKEK.Phase 1, ∃ P : GKEK.Chart (2 * 1 - 1) ≃L[ℝ]
    GKEK.Phase 1, ∃ Hs a rs : ℝ, ∃ I : (Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * 1 - 1)))),
    GKEK.DiffusiveSaddle hdΦ GKEK.cusp1dU γ (EuclideanSpace.single 0 (-1 : ℝ))
    (EuclideanSpace.single 0 1) z n E P Hs a rs I), ∀ c₀, 0 < c₀ → c₀ < Δ₀ / 4 → ∃ C ε₀ : ℝ, 0
    < C ∧ 0 < ε₀ ∧ ∀ w : ℝ → ℝ → ℝ → GKEK.Phase 1 → ℝ, (∀ ε > 0, ∀ k > 0,
    GKEK.IsPenalizedSolution GKEK.cusp1dU γ ε B k (w ε k)) → ∀ ε, 0 < ε → ε < ε₀ →
    (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0) < ⊤ ∧ 0 <
    (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0)).toReal ∧
    ContinuousOn (fun x => (GKEK.Raw.hitTime (w ε) x).toReal) Vlev ∧ ∀ x ∈ Vlev,
    GKEK.Raw.hitTime (w ε) x < ⊤ ∧ |(GKEK.Raw.hitTime (w ε) x).toReal / (GKEK.Raw.hitTime (w
    ε) (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0)).toReal - 1| ≤ C * Real.exp (-c₀ /
    ε)))) := by
  classical
  let qa : GKEK.Pos 1 := EuclideanSpace.single 0 (-1 : ℝ)
  let qb : GKEK.Pos 1 := EuclideanSpace.single 0 (1 : ℝ)
  let xa : GKEK.Phase 1 := GKEK.Phase.mk qa 0
  have hU : GKEK.Standing GKEK.cusp1dU qa qb := by
    simpa [qa, qb] using GKEK.Internal.Examples.Cusp.cusp1dStanding
  have hQa : GKEK.QuadMin GKEK.cusp1dU qa
      (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ))) := by
    simpa [qa] using GKEK.Internal.Examples.Cusp.cusp1dQuadraticMinimum.2
  obtain ⟨Vquad, hVquad, hquadCallback⟩ :=
    GKEK.ek_cusp_quadratic_well 1 (by norm_num) hd GKEK.cusp1dU qa qb hU
      (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ))) hQa B
  by_cases hAdmissible :
      ∃ lam, GKEK.IsLevel GKEK.cusp1dU qa qb lam ∧
        GKEK.IsTerminal GKEK.cusp1dU lam qb B
  · obtain ⟨ρ, b₁, b₂, b₃, rq, rp, Q₀, Vlev, Δ₀, hrest⟩ :=
      GKEK.Internal.Assembly.corEKUniform (d := 1) (by norm_num) GKEK.cusp1dU
        qa qb hU B hAdmissible
    rcases hrest with ⟨hρ, hrest⟩
    rcases hrest with ⟨hdisj, hrest⟩
    rcases hrest with ⟨hminimum, hrest⟩
    rcases hrest with ⟨hcenterLevel, hrest⟩
    rcases hrest with ⟨hb₁₂, hrest⟩
    rcases hrest with ⟨hb₂₃, hrest⟩
    rcases hrest with ⟨hb₃sphere, hrest⟩
    rcases hrest with ⟨hrq, hrest⟩
    rcases hrest with ⟨hrp, hrest⟩
    rcases hrest with ⟨hQeq, hrest⟩
    rcases hrest with ⟨hQopen, hrest⟩
    rcases hrest with ⟨hVopen, hrest⟩
    rcases hrest with ⟨hcenter, hrest⟩
    rcases hrest with ⟨hVQ, hrest⟩
    rcases hrest with ⟨hVavoid, hrest⟩
    rcases hrest with ⟨hQsub, hrest⟩
    rcases hrest with ⟨hΔeq, hrest⟩
    rcases hrest with ⟨hΔpos, hcallback⟩
    have hxa : GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0 ∈ Vlev := by
      simpa [qa, xa] using hcenter
    have hVlev : Vlev ∈ 𝓝 (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0) :=
      hVopen.mem_nhds hxa
    have hCommon : Vquad ∩ Vlev ∈
        𝓝 (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0) :=
      Filter.inter_mem hVquad hVlev
    refine ⟨Vquad, hVquad, Vquad ∩ Vlev, hCommon, ?_⟩
    constructor
    · exact Set.inter_subset_left
    · right
      refine ⟨ρ, b₁, b₂, b₃, rq, rp, Q₀, Vlev, Δ₀, ?_⟩
      refine ⟨?_, hVlev, Set.inter_subset_right, ?_, ?_, ?_⟩
      · exact ⟨hρ, hdisj, hminimum, hcenterLevel, hb₁₂, hb₂₃, hb₃sphere,
          hrq, hrp, hQeq, hQopen, hVopen, hcenter, hVQ, hVavoid, hQsub, hΔeq, hΔpos⟩
      · exact Set.Subset.trans Set.inter_subset_right hVavoid
      · intro lam hlevel hterminal γ hγ hSaddle A hAV hA w hw
        exact hquadCallback lam hlevel hterminal γ hγ hSaddle A hAV hA w hw
      · intro γ hγ lam hlevel hterminal hcase c₀ hc₀ hcΔ
        exact hcallback γ hγ lam hlevel hterminal hcase c₀ hc₀ hcΔ
  · refine ⟨Vquad, hVquad, Vquad, hVquad, ?_⟩
    constructor
    · exact Set.Subset.rfl
    · exact Or.inl hAdmissible

end GKEK.Internal.Examples.Cusp

end
