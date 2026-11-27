/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs

/-!
# Strict energy gap for a product cube

The supremum of the continuous Hamiltonian on the cube lies strictly below the level bounding its
closure.
-/

@[expose] public noncomputable section

namespace GKEK.Internal.Wells

/-- The energy gap above a positive-radius product cube is strict by compactness of its closure
(equation (eq:poisson-gap). -/
theorem poisson_gap_pos {d : ℕ} (U : GKEK.Pos d → ℝ) (x₀ : GKEK.Phase d)
    (r_q r_p b₁ : ℝ) (h_rq : 0 < r_q) (h_rp : 0 < r_p)
    (hham_continuous : Continuous (GKEK.ham U))
    (hQ_below : closure (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p) ⊆
      {x | GKEK.ham U x < b₁}) :
    0 < b₁ - sSup (GKEK.ham U '' GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p) := by
  let ePos : GKEK.Pos d ≃ₜ (Fin d → ℝ) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  let ePhase : GKEK.Phase d ≃ₜ ((Fin d → ℝ) × (Fin d → ℝ)) :=
    (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).trans
      (ePos.prodCongr ePos)
  let Kq : Set (Fin d → ℝ) :=
    {q | ∀ i : Fin d, q i ∈ Set.Icc (x₀.q i - r_q) (x₀.q i + r_q)}
  let Kp : Set (Fin d → ℝ) :=
    {p | ∀ i : Fin d, p i ∈ Set.Icc (x₀.p i - r_p) (x₀.p i + r_p)}
  let Kcoords : Set ((Fin d → ℝ) × (Fin d → ℝ)) := Kq ×ˢ Kp
  let Kphase : Set (GKEK.Phase d) := ePhase ⁻¹' Kcoords
  have hKq : IsCompact Kq := by
    simpa [Kq, Set.mem_Icc] using
      (isCompact_pi_infinite fun i : Fin d =>
        (isCompact_Icc : IsCompact (Set.Icc (x₀.q i - r_q) (x₀.q i + r_q))))
  have hKp : IsCompact Kp := by
    simpa [Kp, Set.mem_Icc] using
      (isCompact_pi_infinite fun i : Fin d =>
        (isCompact_Icc : IsCompact (Set.Icc (x₀.p i - r_p) (x₀.p i + r_p))))
  have hKphase : IsCompact Kphase := by
    exact ePhase.isCompact_preimage.mpr (hKq.prod hKp)
  have hcenter : x₀ ∈ phaseProductCube x₀ r_q r_p := by
    simp [phaseProductCube, h_rq, h_rp]
  have hQ_nonempty : (phaseProductCube x₀ r_q r_p).Nonempty := ⟨x₀, hcenter⟩
  have hQ_subset : phaseProductCube x₀ r_q r_p ⊆ Kphase := by
    intro x hx
    change (ePos x.q, ePos x.p) ∈ Kq ×ˢ Kp
    change (∀ i : Fin d, x.q i ∈ Set.Icc (x₀.q i - r_q) (x₀.q i + r_q)) ∧
      ∀ i : Fin d, x.p i ∈ Set.Icc (x₀.p i - r_p) (x₀.p i + r_p)
    obtain ⟨hq, hp⟩ := (mem_phaseProductCube x₀ x r_q r_p).mp hx
    constructor
    · intro i
      have hi := abs_lt.mp (hq i)
      exact ⟨by linarith, by linarith⟩
    · intro i
      have hi := abs_lt.mp (hp i)
      exact ⟨by linarith, by linarith⟩
  have hclosure_subset :
      closure (phaseProductCube x₀ r_q r_p) ⊆ Kphase :=
    closure_minimal hQ_subset hKphase.isClosed
  have hclosure_compact : IsCompact (closure (phaseProductCube x₀ r_q r_p)) :=
    hKphase.of_isClosed_subset isClosed_closure hclosure_subset
  have hclosure_nonempty : (closure (phaseProductCube x₀ r_q r_p)).Nonempty := by
    exact ⟨x₀, subset_closure hcenter⟩
  obtain ⟨xM, hxM, hmax⟩ :=
    hclosure_compact.exists_isMaxOn hclosure_nonempty hham_continuous.continuousOn
  have hxM_below : GKEK.ham U xM < b₁ := hQ_below hxM
  have hsup_le :
      sSup (GKEK.ham U '' phaseProductCube x₀ r_q r_p) ≤ GKEK.ham U xM := by
    apply csSup_le (Set.image_nonempty.mpr hQ_nonempty)
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact hmax (subset_closure hx)
  linarith

end GKEK.Internal.Wells

end
