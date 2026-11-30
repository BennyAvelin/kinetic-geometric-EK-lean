/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.CorEkUniform

/-!
# Leveling neighborhood for the separable Eyring--Kramers theorem
-/

@[expose] public noncomputable section

namespace GKEK.Internal.Examples.Cusp

open Set Topology

-- Keep the unused finrank witness in the exact target telescope.
set_option linter.unusedVariables false in
/-- The leveling neighborhood step in the proof of Theorem (thm:ek-separable). -/
theorem ekSeparableLevelingNeighborhood {d : ℕ} (hd : 0 < d) (hdFin :
  Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1) (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d) (hU :
  GKEK.Standing U qa qb) (B : Set (GKEK.Phase d)) : ∃ V₀ ∈ 𝓝 (GKEK.Phase.mk qa 0), (¬ (∃ lam,
  GKEK.IsLevel U qa qb lam ∧ GKEK.IsTerminal U lam qb B) ∨ ∃ ρ b₁ b₂ b₃ rq rp : ℝ, ∃ Q₀ Vlev :
  Set (GKEK.Phase d), ∃ Δ₀ : ℝ, (0 < ρ ∧ Disjoint (Metric.closedBall (GKEK.Phase.mk qa 0) ρ) B ∧
  (∀ x ∈ Metric.closedBall (GKEK.Phase.mk qa 0) ρ, GKEK.ham U (GKEK.Phase.mk qa 0) ≤ GKEK.ham U
  x ∧ (GKEK.ham U x = GKEK.ham U (GKEK.Phase.mk qa 0) → x = GKEK.Phase.mk qa 0)) ∧ GKEK.ham U
  (GKEK.Phase.mk qa 0) < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧ b₃ < sInf (GKEK.ham U '' Metric.sphere
  (GKEK.Phase.mk qa 0) ρ) ∧ 0 < rq ∧ 0 < rp ∧ Q₀ = GKEK.Internal.Wells.phaseProductCube
  (GKEK.Phase.mk qa 0) rq rp ∧ IsOpen Q₀ ∧ IsOpen Vlev ∧ GKEK.Phase.mk qa 0 ∈ Vlev ∧ closure
  Vlev ⊆ Q₀ ∧ Vlev ⊆ Bᶜ ∧ closure Q₀ ⊆ {x | GKEK.ham U x < b₁} ∧ Δ₀ = b₁ - sSup (GKEK.ham U ''
  Q₀) ∧ 0 < Δ₀) ∧ Vlev ∈ 𝓝 (GKEK.Phase.mk qa 0) ∧ V₀ = Vlev ∧ ∀ γ, 0 < γ → ∀ lam, GKEK.IsLevel U
  qa qb lam → GKEK.IsTerminal U lam qb B → ∀ (_hcase : (∃ hdP : Module.finrank ℝ (GKEK.Pos d) =
  (d - 1) + 1, GKEK.CuspSaddle hdP U qa qb) ∨ (∃ hdP : Module.finrank ℝ (GKEK.Pos d) = (d - 1) +
  1, GKEK.Internal.Assembly.SeparableCuspSaddle hdP U qa qb) ∨ ∃ hdΦ : Module.finrank ℝ
  (GKEK.Phase d) = (2 * d - 1) + 1, ∃ z n : GKEK.Phase d, ∃ E : EuclideanSpace ℝ (Fin (2 * d -
  1)) →ₗᵢ[ℝ] GKEK.Phase d, ∃ P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d, ∃ Hs a rs : ℝ, ∃ I :
  (Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))), GKEK.DiffusiveSaddle hdΦ U γ qa qb z n E P
  Hs a rs I), ∀ c₀, 0 < c₀ → c₀ < Δ₀ / 4 → ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ w : ℝ → ℝ → ℝ →
  GKEK.Phase d → ℝ, (∀ ε > 0, ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) → ∀ ε, 0 < ε
  → ε < ε₀ → (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0) < ⊤ ∧ 0 < (GKEK.Raw.hitTime (w ε)
  (GKEK.Phase.mk qa 0)).toReal ∧ ContinuousOn (fun x => (GKEK.Raw.hitTime (w ε) x).toReal) Vlev
  ∧ ∀ x ∈ Vlev, GKEK.Raw.hitTime (w ε) x < ⊤ ∧ |(GKEK.Raw.hitTime (w ε) x).toReal /
  (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0)).toReal - 1| ≤ C * Real.exp (-c₀ / ε))) := by
  classical
  by_cases hAdmissible : ∃ lam, GKEK.IsLevel U qa qb lam ∧ GKEK.IsTerminal U lam qb B
  · rcases hAdmissible with ⟨lam, hlevel, hterminal⟩
    obtain ⟨ρ, b₁, b₂, b₃, rq, rp, hrest⟩ :=
      GKEK.Internal.Assembly.corEKUniform hd U qa qb hU B ⟨lam, hlevel, hterminal⟩
    rcases hrest with ⟨Q₀, Vlev, hrest⟩
    rcases hrest with ⟨Δ₀, hcor⟩
    rcases hcor with ⟨hρ, hrest⟩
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
    have hVlev : Vlev ∈ 𝓝 (GKEK.Phase.mk qa 0) := by
      exact hVopen.mem_nhds hcenter
    refine ⟨Vlev, hVlev, Or.inr ⟨ρ, b₁, b₂, b₃, rq, rp, Q₀, Vlev, Δ₀, ?_⟩⟩
    refine ⟨?_, hVlev, rfl, ?_⟩
    · exact ⟨hρ, hdisj, hminimum, hcenterLevel, hb₁₂, hb₂₃, hb₃sphere, hrq, hrp,
        hQeq, hQopen, hVopen, hcenter, hVQ, hVavoid, hQsub, hΔeq, hΔpos⟩
    · intro γ hγ lam hlevel hterminal hcase c₀ hc₀ hcΔ
      exact hcallback γ hγ lam hlevel hterminal hcase c₀ hc₀ hcΔ
  · exact ⟨Set.univ, by simp, Or.inl hAdmissible⟩

end GKEK.Internal.Examples.Cusp

end
