/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqThermalNorm
public import GeometricKineticEK.Helper.Wells.EqThermalRescaled

/-!
# Thermal pullback geometry, equation and norm
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GKEK.Internal.Wells

private theorem thermal_rescaling_empty_of_zero_time_projection {d : ℕ}
    (Q : Set (ℝ × GKEK.Phase d)) (hQ_open : IsOpen Q)
    (ℓ : ℝ) (hQ_time : volume (Prod.fst '' Q) ≤ ENNReal.ofReal ℓ)
    (hℓ_zero : ℓ = 0) : Q = ∅ := by
  have htime_zero : volume (Prod.fst '' Q) = 0 := by
    apply le_antisymm
    · simpa [hℓ_zero] using hQ_time
    · exact bot_le
  have hprojection_open : IsOpen (Prod.fst '' Q) := isOpenMap_fst _ hQ_open
  have hprojection_empty : Prod.fst '' Q = ∅ :=
    (hprojection_open.measure_eq_zero_iff (μ := volume)).mp htime_zero
  ext z
  constructor
  · intro hz
    have hzt : z.1 ∈ Prod.fst '' Q := ⟨z, hz, rfl⟩
    simp [hprojection_empty] at hzt
  · simp

set_option linter.style.longLine false in
set_option linter.unusedVariables false in
/-- Lemma (lem:thermal-rescaling): one compact phase set, temperature threshold, and drift bound
work uniformly for both signs, while the thermal pullbacks satisfy the source's norm and weak
equation conclusions. -/
theorem thermal_rescaling_lemma {d : ℕ} (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U) (γ : ℝ) (hγ : 0 < γ) (K D : Set (GKEK.Phase d)) (hK : IsCompact K) (hKD : K ⊆ D) (hD_open : IsOpen D) (Q : Set (ℝ × GKEK.Phase d)) (hQ_open : IsOpen Q) (hQ_bounded : Bornology.IsBounded Q) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (hQ_time : volume (Prod.fst '' Q) ≤ ENNReal.ofReal ℓ) : ∃ K' : Set (GKEK.Phase d), IsCompact K' ∧ K' ⊆ D ∧ ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∃ hε₁_le : ε₁ ≤ 1, ∃ Bstar : ℝ, 0 ≤ Bstar ∧ (∀ x₀ ∈ K, ∀ σ : ℝ, ∀ hσ : σ = 1 ∨ σ = -1, ∀ ε : ℝ, ∀ hε : 0 < ε, ∀ hsmall : ε ≤ ε₁, ∀ z ∈ Q, (GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε (le_trans hsmall hε₁_le) z).2 ∈ K') ∧ (∀ x₀ ∈ K, ∀ σ : ℝ, ∀ hσ : σ = 1 ∨ σ = -1, ∀ ε : ℝ, ∀ hε : 0 < ε, ∀ hsmall : ε ≤ ε₁, let Φ := GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε (le_trans hsmall hε₁_le); ∀ Ephase : Set (GKEK.Phase d), (∀ z ∈ Q, (Φ z).2 ∈ Ephase) → ∀ φ : GKEK.Phase d → ℝ≥0∞, AEMeasurable φ (volume.restrict Ephase) → ∫⁻ z, φ (Φ z).2 ∂(volume.restrict Q) ≤ ENNReal.ofReal (ℓ / ε ^ (3 * d)) * ∫⁻ x, φ x ∂(volume.restrict Ephase)) ∧ ∀ x₀ ∈ K, ∀ direction : GKEK.KineticOperatorDirection, ∀ σ : ℝ, ∀ hσ : σ = 1 ∨ σ = -1, ∀ hdir : (direction = .forward ∧ σ = -1) ∨ (direction = .adjoint ∧ σ = 1), ∀ ε : ℝ, ∀ hε : 0 < ε, ∀ hsmall : ε ≤ ε₁, let Φ := GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε (le_trans hsmall hε₁_le); let B : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => σ • gradient U (Φ z).2.q - γ • (Φ z).2.p; (∀ z ∈ Q, (Φ z).2 ∈ K') ∧ (∀ᵐ z ∂(volume.restrict Q), ‖B z‖ ≤ Bstar) ∧ (∀ w g : GKEK.Phase d → ℝ, GKEK.MomentumSobolevOn D w → GKEK.LocallyEssentiallyBoundedOn volume D g → GKEK.WeakNegativeGeneratorEquationOn direction D U γ ε w g → ∃ G : ℝ × GKEK.Phase d → GKEK.Pos d, MemLp (fun z => w (Φ z).2) (2 : ℝ≥0∞) (volume.restrict Q) ∧ MemLp G (2 : ℝ≥0∞) (volume.restrict Q) ∧ GKEK.KineticLocalWeakEquation Q γ 1 B (fun z => ε * g (Φ z).2) (fun z => w (Φ z).2) G) ∧ (∀ w g : GKEK.Phase d → ℝ, GKEK.MomentumSobolevOn D w → GKEK.LocallyEssentiallyBoundedOn volume D g → (∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ D → (∀ x, 0 ≤ φ x) → ∫ x in D, w x * (-GKEK.phaseLebesgueAdjointFor direction U γ ε φ x) ∂volume ≤ ∫ x in D, g x * φ x ∂volume) → ∃ G : ℝ × GKEK.Phase d → GKEK.Pos d, MemLp (fun z => w (Φ z).2) (2 : ℝ≥0∞) (volume.restrict Q) ∧ MemLp G (2 : ℝ≥0∞) (volume.restrict Q) ∧ GKEK.WeakSubsolutionWithGradient Q (fun _ => γ • ContinuousLinearMap.id ℝ (GKEK.Pos d)) B (fun z => ε * g (Φ z).2) (fun z => w (Φ z).2) G) ∧ (∀ Dst : Set (ℝ × GKEK.Phase d), IsOpen Dst → ∀ hΦclosureQ : Φ '' closure Q ⊆ Dst, ∀ w g : ℝ × GKEK.Phase d → ℝ, ∀ Gw : ℝ × GKEK.Phase d → GKEK.Pos d, GKEK.HasWeakMomentumGradientSpacetimeOn Dst w Gw → GKEK.LocallyEssentiallyBoundedOn (volume.prod volume) Dst g → (∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ Dst → (∀ z, 0 ≤ φ z) → ∫ z in Dst, w z * (-dT φ z - GKEK.spacetimeLebesgueAdjointFor direction U γ ε φ z) ∂(volume.prod volume) ≤ ∫ z in Dst, g z * φ z ∂(volume.prod volume)) → let Z : ℝ × GKEK.Phase d → ℝ := fun z => w (Φ z); let G : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => ε • Gw (Φ z); MemLp Z (2 : ℝ≥0∞) (volume.restrict Q) ∧ MemLp G (2 : ℝ≥0∞) (volume.restrict Q) ∧ GKEK.WeakSubsolutionWithGradient Q (fun _ => γ • ContinuousLinearMap.id ℝ (GKEK.Pos d)) B (fun z => ε * g (Φ z)) Z G) := by
  classical
  have hℓplus_pos : 0 < ℓ + 1 := by linarith
  have htime_plus : volume (Prod.fst '' Q) ≤ ENNReal.ofReal (ℓ + 1) := by
    apply le_trans hQ_time
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨K', hK'_compact, hK'_subset, ε₁, hε₁_pos, hε₁_le, Bstar, hBstar,
      hthermal⟩ := thermal_rescaled_equation U hU_lip γ hγ K D hK hKD hD_open
        Q hQ_open hQ_bounded (ℓ + 1) hℓplus_pos htime_plus
  refine ⟨K', hK'_compact, hK'_subset, ε₁, hε₁_pos, hε₁_le, Bstar, hBstar,
    ?_, ?_, hthermal⟩
  · intro x₀ hx₀ σ hσ ε hε hsmall z hz
    rcases hσ with hσ | hσ
    · subst σ
      exact (hthermal x₀ hx₀ .adjoint 1 (Or.inl rfl) (Or.inr ⟨rfl, rfl⟩)
        ε hε hsmall).1 z hz
    · subst σ
      exact (hthermal x₀ hx₀ .forward (-1) (Or.inr rfl) (Or.inl ⟨rfl, rfl⟩)
        ε hε hsmall).1 z hz
  · intro x₀ hx₀ σ hσ ε hε hsmall
    dsimp only
    intro Ephase hprojection φ hφ
    by_cases hℓ_pos : 0 < ℓ
    · exact thermal_norm x₀ σ ε ℓ hσ hε (le_trans hsmall hε₁_le) hℓ_pos
        Q hQ_open hQ_bounded hQ_time Ephase hprojection φ hφ
    · have hℓ_zero : ℓ = 0 := le_antisymm (le_of_not_gt hℓ_pos) hℓ
      have hQ_empty := thermal_rescaling_empty_of_zero_time_projection
        Q hQ_open ℓ hQ_time hℓ_zero
      simp [hQ_empty, hℓ_zero]

end GKEK.Internal.Wells
