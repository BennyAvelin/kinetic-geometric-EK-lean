/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Thm.ek_separable_quadratic_well
public import GeometricKineticEK.Helper.Assembly.CorEkUniform

/-! # Common neighborhood for the cusp-time conclusions -/

@[expose] public section

open Filter Set Topology
open scoped Asymptotics ENNReal

namespace GKEK.Internal.Examples.Cusp

set_option linter.style.longLine false

/-- The common neighborhood step in the proof of Corollary (sh:cor:cusp-time). Choose one
neighborhood inside the quadratic-well and level-independent relative-leveling neighborhoods,
retaining both conclusions for their later applications. -/
theorem cuspTimeCommonNeighborhood {d : ℕ} (hd0 : 0 < d) (hd : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1) (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d) (hU : GKEK.Standing U qa qb) (Qa : Matrix (Fin d) (Fin d) ℝ) (hQa : GKEK.QuadMin U qa Qa) (B : Set (GKEK.Phase d)) : ∃ Vquad ∈ 𝓝 (GKEK.Phase.mk qa 0), ∃ V₀, V₀ ∈ 𝓝 (GKEK.Phase.mk qa 0) ∧ V₀ ⊆ Vquad ∧ (¬ (∃ lam, GKEK.IsLevel U qa qb lam ∧ GKEK.IsTerminal U lam qb B) ∨ ∃ ρ b₁ b₂ b₃ rq rp : ℝ, ∃ Q₀ Vlev : Set (GKEK.Phase d), ∃ Δ₀ : ℝ, (0 < ρ ∧ Disjoint (Metric.closedBall (GKEK.Phase.mk qa 0) ρ) B ∧ (∀ x ∈ Metric.closedBall (GKEK.Phase.mk qa 0) ρ, GKEK.ham U (GKEK.Phase.mk qa 0) ≤ GKEK.ham U x ∧ (GKEK.ham U x = GKEK.ham U (GKEK.Phase.mk qa 0) → x = GKEK.Phase.mk qa 0)) ∧ GKEK.ham U (GKEK.Phase.mk qa 0) < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧ b₃ < sInf (GKEK.ham U '' Metric.sphere (GKEK.Phase.mk qa 0) ρ) ∧ 0 < rq ∧ 0 < rp ∧ Q₀ = GKEK.Internal.Wells.phaseProductCube (GKEK.Phase.mk qa 0) rq rp ∧ IsOpen Q₀ ∧ IsOpen Vlev ∧ GKEK.Phase.mk qa 0 ∈ Vlev ∧ closure Vlev ⊆ Q₀ ∧ Vlev ⊆ Bᶜ ∧ closure Q₀ ⊆ {x | GKEK.ham U x < b₁} ∧ Δ₀ = b₁ - sSup (GKEK.ham U '' Q₀) ∧ 0 < Δ₀) ∧ Vlev ∈ 𝓝 (GKEK.Phase.mk qa 0) ∧ V₀ ⊆ Vlev ∧ V₀ ⊆ Bᶜ ∧ (∀ lam, GKEK.IsLevel U qa qb lam → GKEK.IsTerminal U lam qb B → ∀ γ, 0 < γ → ∀ _hSep : GKEK.CuspSaddleSep hd U qa qb, ∀ A, A ⊆ Vquad → GKEK.IsTerminal U lam qa A → ∀ w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ, (∀ ε > 0, ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) → (∀ᶠ ε in 𝓝[>] (0 : ℝ), GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0) < ⊤) ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < GKEK.capCusp hd U A B ε ∧ GKEK.capCusp hd U A B ε < ⊤) ∧ (fun ε => (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)] (fun ε => GKEK.quadNumer U qa Qa ε / (GKEK.capCusp hd U A B ε).toReal)) ∧ ( ∀ γ, 0 < γ → ∀ lam, GKEK.IsLevel U qa qb lam → GKEK.IsTerminal U lam qb B → ∀ (_hcase : (∃ hdP : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1, GKEK.CuspSaddle hdP U qa qb) ∨ (∃ hdP : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1, GKEK.Internal.Assembly.SeparableCuspSaddle hdP U qa qb) ∨ ∃ hdΦ : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1, ∃ z n : GKEK.Phase d, ∃ E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d, ∃ P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d, ∃ Hs a rs : ℝ, ∃ I : (Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))), GKEK.DiffusiveSaddle hdΦ U γ qa qb z n E P Hs a rs I), ∀ c₀, 0 < c₀ → c₀ < Δ₀ / 4 → ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ, (∀ ε > 0, ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) → ∀ ε, 0 < ε → ε < ε₀ → (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0) < ⊤ ∧ 0 < (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0)).toReal ∧ ContinuousOn (fun x => (GKEK.Raw.hitTime (w ε) x).toReal) Vlev ∧ ∀ x ∈ Vlev, GKEK.Raw.hitTime (w ε) x < ⊤ ∧ |(GKEK.Raw.hitTime (w ε) x).toReal / (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0)).toReal - 1| ≤ C * Real.exp (-c₀ / ε)))) := by
  classical
  obtain ⟨Vquad, hVquad, hQuad⟩ :=
    GKEK.ek_separable_quadratic_well d hd0 hd U qa qb hU Qa hQa B
  by_cases hAdmissible :
      ∃ lam, GKEK.IsLevel U qa qb lam ∧ GKEK.IsTerminal U lam qb B
  · obtain ⟨ρ, b₁, b₂, b₃, rq, rp, Q₀, Vlev, Δ₀, hρ, hrest⟩ :=
        GKEK.Internal.Assembly.corEKUniform hd0 U qa qb hU B hAdmissible
    rcases hrest with
      ⟨hdisjoint, hminimum, hcenterb₁, hb₁₂, hb₂₃, hb₃sphere,
        hrq, hrp, hQeq, hQopen, hVlevOpen, hcenterVlev, hVlevQ,
        hVlevB, hQsub, hΔeq, hΔpos, hcallback⟩
    have hVlev : Vlev ∈ 𝓝 (GKEK.Phase.mk qa 0) :=
      hVlevOpen.mem_nhds hcenterVlev
    let V₀ : Set (GKEK.Phase d) := Vquad ∩ Vlev
    have hV₀ : V₀ ∈ 𝓝 (GKEK.Phase.mk qa 0) := by
      dsimp [V₀]
      exact inter_mem hVquad hVlev
    have hV₀quad : V₀ ⊆ Vquad := by
      intro x hx
      exact hx.1
    have hV₀lev : V₀ ⊆ Vlev := by
      intro x hx
      exact hx.2
    have hV₀B : V₀ ⊆ Bᶜ := by
      intro x hx
      exact hVlevB (hV₀lev hx)
    refine ⟨Vquad, hVquad, V₀, hV₀, hV₀quad, Or.inr ?_⟩
    exact ⟨ρ, b₁, b₂, b₃, rq, rp, Q₀, Vlev, Δ₀,
      ⟨hρ, hdisjoint, hminimum, hcenterb₁, hb₁₂, hb₂₃, hb₃sphere,
        hrq, hrp, hQeq, hQopen, hVlevOpen, hcenterVlev, hVlevQ,
        hVlevB, hQsub, hΔeq, hΔpos⟩,
      hVlev, hV₀lev, hV₀B, hQuad, hcallback⟩
  · exact ⟨Vquad, hVquad, Vquad, hVquad, Set.Subset.rfl, Or.inl hAdmissible⟩

end GKEK.Internal.Examples.Cusp

end
