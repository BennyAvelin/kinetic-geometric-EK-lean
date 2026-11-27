/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.CorEkUniformChooseNeighborhood
public import GeometricKineticEK.Helper.Assembly.EncTerminalDisjointness
public import GeometricKineticEK.Helper.Standing.AssmStandingHamiltonianSublevels

/-!
# Level-independent relative-leveling neighborhood
-/

@[expose] public noncomputable section

namespace GKEK.Internal.Assembly

/-- The choice of the neighborhood `V₀` before the level, the friction and the saddle data: either
no admissible level makes `B` a terminal, or one fixed geometric witness is available independently
of the later level, friction, and saddle data. -/
theorem v0LevelIndependence {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (B : Set (GKEK.Phase d)) :
    (¬ (∃ lam, GKEK.IsLevel U qa qb lam ∧ GKEK.IsTerminal U lam qb B)) ∨
      ∃ ρ b₁ b₂ b₃ rq rp Δ₀ : ℝ, ∃ Q₀ V₀ : Set (GKEK.Phase d),
        IsClosed B ∧ GKEK.Phase.mk qa 0 ∉ B ∧ 0 < ρ ∧
        Disjoint (Metric.closedBall (GKEK.Phase.mk qa 0) ρ) B ∧
        (∀ x ∈ Metric.closedBall (GKEK.Phase.mk qa 0) ρ,
          GKEK.ham U (GKEK.Phase.mk qa 0) ≤ GKEK.ham U x ∧
            (GKEK.ham U x = GKEK.ham U (GKEK.Phase.mk qa 0) →
              x = GKEK.Phase.mk qa 0)) ∧
        GKEK.ham U (GKEK.Phase.mk qa 0) < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧
        b₃ < sInf (GKEK.ham U '' Metric.sphere (GKEK.Phase.mk qa 0) ρ) ∧
        0 < rq ∧ 0 < rp ∧
        Q₀ = GKEK.Internal.Wells.phaseProductCube (GKEK.Phase.mk qa 0) rq rp ∧
        IsOpen Q₀ ∧ IsOpen V₀ ∧ GKEK.Phase.mk qa 0 ∈ V₀ ∧
        closure V₀ ⊆ Q₀ ∧
        closure Q₀ ⊆ {x | GKEK.ham U x < b₁} ∧
        Δ₀ = b₁ - sSup (GKEK.ham U '' Q₀) ∧ 0 < Δ₀ := by
  have hd : 0 < d := by
    by_contra hnot
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos hnot
    subst d
    exact hU.ne (Subsingleton.elim qa qb)
  by_cases hadmissible :
      ∃ lam, GKEK.IsLevel U qa qb lam ∧ GKEK.IsTerminal U lam qb B
  · rcases hadmissible with ⟨lam, hlevel, hBterminal⟩
    rcases terminalDisjointness U qa qb hU lam hlevel B hBterminal with
      ⟨_, hBclosed, hBavoid, _⟩
    obtain ⟨ρ, b₁, b₂, b₃, rq, rp, Q₀, V₀, Δ₀, hgeometry⟩ :=
      ekUniform_chooseNeighborhood hd U qa qb hU B hBclosed hBavoid
    exact Or.inr
      ⟨ρ, b₁, b₂, b₃, rq, rp, Δ₀, Q₀, V₀, hBclosed, hBavoid, hgeometry⟩
  · exact Or.inl hadmissible

end GKEK.Internal.Assembly

end
