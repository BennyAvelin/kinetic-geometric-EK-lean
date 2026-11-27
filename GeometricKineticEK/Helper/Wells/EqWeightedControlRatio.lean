/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs

/-!
# Gibbs density comparison along a low-energy chain
-/

@[expose] public noncomputable section

namespace GKEK.Internal.Wells

private theorem exp_hamiltonian_ratio {ε a b : ℝ} (hε : 0 < ε) :
    Real.exp (-a / ε) = Real.exp ((b - a) / ε) * Real.exp (-b / ε) := by
  have harg : -a / ε = (b - a) / ε + -b / ε := by
    field_simp [ne_of_gt hε]
    ring
  rw [harg, ← Real.exp_add]

/-- The Gibbs density comparison along a low-energy chain (equation (eq:weighted-control-ratio)). -/
theorem weighted_control_ratio {d : ℕ} (U : GKEK.Pos d → ℝ) (ε η : ℝ)
    (hε : 0 < ε) (hη : 0 < η) (V_j chain : Set (GKEK.Phase d))
    (hV_nonempty : V_j.Nonempty)
    (hV_lower : ∃ m : ℝ, ∀ x ∈ V_j, m ≤ GKEK.ham U x)
    (hchain : ∀ x ∈ chain,
      GKEK.ham U x ≤ sInf (GKEK.ham U '' V_j) + η / 2) :
    let h_j : ℝ := sInf (GKEK.ham U '' V_j)
    (∀ x ∈ V_j, GKEK.gibbsDensity U ε x ≤ Real.exp (-h_j / ε)) ∧
      (∀ x ∈ chain,
        Real.exp (-h_j / ε) =
          Real.exp ((GKEK.ham U x - h_j) / ε) * GKEK.gibbsDensity U ε x) ∧
      ∀ x ∈ chain,
        Real.exp (-h_j / ε) ≤
          Real.exp (η / (2 * ε)) * GKEK.gibbsDensity U ε x := by
  dsimp only
  obtain ⟨m, hm⟩ := hV_lower
  have hImageNonempty : (GKEK.ham U '' V_j).Nonempty := hV_nonempty.image _
  have hImageLower : BddBelow (GKEK.ham U '' V_j) := by
    refine ⟨m, ?_⟩
    rintro z ⟨x, hx, rfl⟩
    exact hm x hx
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · intro x hx
    have hInfLe : sInf (GKEK.ham U '' V_j) ≤ GKEK.ham U x :=
      csInf_le hImageLower ⟨x, hx, rfl⟩
    change Real.exp (-GKEK.ham U x / ε) ≤
      Real.exp (-sInf (GKEK.ham U '' V_j) / ε)
    apply Real.exp_le_exp.mpr
    simpa only [neg_div] using
      (neg_le_neg (div_le_div_of_nonneg_right hInfLe hε.le))
  · intro x hx
    change Real.exp (-sInf (GKEK.ham U '' V_j) / ε) =
      Real.exp ((GKEK.ham U x - sInf (GKEK.ham U '' V_j)) / ε) *
        Real.exp (-GKEK.ham U x / ε)
    exact exp_hamiltonian_ratio (ε := ε)
      (a := sInf (GKEK.ham U '' V_j)) (b := GKEK.ham U x) hε
  · intro x hx
    have henergy := hchain x hx
    have harg : (GKEK.ham U x - sInf (GKEK.ham U '' V_j)) / ε ≤
        η / (2 * ε) := by
      have hnum : GKEK.ham U x - sInf (GKEK.ham U '' V_j) ≤ η / 2 := by
        linarith
      have hdiv := div_le_div_of_nonneg_right hnum hε.le
      have hdenom : (η / 2) / ε = η / (2 * ε) := by
        field_simp
      rw [← hdenom]
      exact hdiv
    calc
      Real.exp (-sInf (GKEK.ham U '' V_j) / ε) =
          Real.exp ((GKEK.ham U x - sInf (GKEK.ham U '' V_j)) / ε) *
            GKEK.gibbsDensity U ε x := by
        change Real.exp (-sInf (GKEK.ham U '' V_j) / ε) =
          Real.exp ((GKEK.ham U x - sInf (GKEK.ham U '' V_j)) / ε) *
            Real.exp (-GKEK.ham U x / ε)
        exact exp_hamiltonian_ratio (ε := ε)
          (a := sInf (GKEK.ham U '' V_j)) (b := GKEK.ham U x) hε
      _ ≤ Real.exp (η / (2 * ε)) * GKEK.gibbsDensity U ε x := by
        apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr harg)
        change 0 ≤ Real.exp (-GKEK.ham U x / ε)
        positivity

end GKEK.Internal.Wells

end
