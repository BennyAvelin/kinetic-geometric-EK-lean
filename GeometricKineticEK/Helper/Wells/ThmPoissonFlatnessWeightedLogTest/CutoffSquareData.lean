/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessWeightedLogTest.WeakMomentumFDeriv
public import GeometricKineticEK.Frozen.Defs.gibbs

/-! # Squared cutoff data for the weighted Poisson log test -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace GKEK.Internal.Wells

set_option linter.unusedVariables false in
/-- The weighted log test step in the proof of Theorem (thm:poisson-flatness). Squaring the compact
Lipschitz cutoff preserves compact support and gives the momentum and Hamiltonian derivatives needed
for the test `χ²`. -/
theorem poisson_cutoff_square_data {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (ε : ℝ) (hε : 0 < ε)
    (χ : GKEK.Phase d → ℝ) {L : NNReal} (hχ : LipschitzWith L χ)
    (hχ_compact : HasCompactSupport χ)
    (H : GKEK.Phase d → GKEK.Pos d)
    (hH : GKEK.HasWeakMomentumGradientOn Set.univ χ H)
    (hχ_transport : ∀ᵐ x ∂volume,
      fderiv ℝ χ x (GKEK.Phase.mk x.p (-gradient U x.q)) = 0) :
    let f := fun x => χ x ^ 2
    (∃ L' : NNReal, LipschitzWith L' f) ∧ HasCompactSupport f ∧
      tsupport f ⊆ tsupport χ ∧
      ∀ᵐ x ∂GKEK.gibbs U ε,
        (∀ v : GKEK.Pos d,
          fderiv ℝ f x (GKEK.Phase.mk 0 v) = 2 * (χ x * inner ℝ v (H x))) ∧
          fderiv ℝ f x (GKEK.Phase.mk x.p (-gradient U x.q)) = 0 := by
  let f : GKEK.Phase d → ℝ := fun x => χ x ^ 2
  obtain ⟨C, hC⟩ := hχ_compact.exists_bound_of_continuous hχ.continuous
  have hC_nonneg : 0 ≤ C := by
    have := hC 0
    exact le_trans (norm_nonneg _) this
  let Cnn : NNReal := ⟨C, hC_nonneg⟩
  have hχ_bound (x : GKEK.Phase d) : |χ x| ≤ C := by
    simpa only [Real.norm_eq_abs] using hC x
  have hf_lip : LipschitzWith (2 * Cnn * L) f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change |f x - f y| ≤ ((2 * Cnn * L : NNReal) : ℝ) * dist x y
    change |χ x ^ 2 - χ y ^ 2| ≤
      ((2 * Cnn * L : NNReal) : ℝ) * dist x y
    calc
      |χ x ^ 2 - χ y ^ 2| = |χ x - χ y| * |χ x + χ y| := by
        rw [show χ x ^ 2 - χ y ^ 2 = (χ x - χ y) * (χ x + χ y) by ring,
          abs_mul]
      _ ≤ (L : ℝ) * dist x y * (|χ x| + |χ y|) := by
        gcongr
        · exact hχ.dist_le_mul x y
        · exact abs_add_le _ _
      _ ≤ (L : ℝ) * dist x y * (C + C) := by
        gcongr <;> exact hχ_bound _
      _ = (2 * C * L) * dist x y := by ring
      _ = ((2 * Cnn * L : NNReal) : ℝ) * dist x y := by rfl
  have hf_support : tsupport f ⊆ tsupport χ := by
    simpa only [f, pow_two] using (tsupport_mul_subset_left (f := χ) (g := χ))
  have hf_compact : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact hχ_compact.isCompact
      (subset_tsupport f |>.trans hf_support)
  have hdiff := hχ.ae_differentiableAt (μ := volume)
  have hweak :=
    GKEK.Internal.Wells.poisson_weak_momentum_eq_fderiv_ae χ hχ H hH
  have hvolume : ∀ᵐ x ∂volume,
      (∀ v : GKEK.Pos d,
        fderiv ℝ f x (GKEK.Phase.mk 0 v) = 2 * (χ x * inner ℝ v (H x))) ∧
        fderiv ℝ f x (GKEK.Phase.mk x.p (-gradient U x.q)) = 0 := by
    filter_upwards [hdiff, hweak, hχ_transport] with x hdiffx hweakx htransportx
    have hfderiv : fderiv ℝ f x = (2 * χ x) • fderiv ℝ χ x := by
      simpa [f] using (fderiv_fun_pow 2 hdiffx)
    constructor
    · intro v
      rw [hfderiv, smul_apply, hweakx v]
      ring
    · rw [hfderiv, smul_apply, htransportx]
      simp
  have hac : GKEK.gibbs U ε ≪ volume := by
    rw [GKEK.gibbs]
    exact withDensity_absolutelyContinuous volume _
  refine ⟨⟨2 * Cnn * L, hf_lip⟩, hf_compact, hf_support, ?_⟩
  exact hvolume.filter_mono hac.ae_le

end GKEK.Internal.Wells

end
