/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessCenteredSubsolutions.AffineEquation
public import GeometricKineticEK.Helper.Regularity.KrLemRenormPositivePart

/-! # Positive-part equation for a centered Poisson subsolution -/

@[expose] public section

open MeasureTheory Set

namespace GKEK.Internal.Wells

/-- **The centered subsolutions step in the proof of Theorem (thm:poisson-flatness)**. Shifting a
kinetic equation with nonpositive constant source and taking its positive part gives a zero-source
weak subsolution. -/
theorem poisson_centered_positive_part_equation {d : ℕ}
    (O : Set (ℝ × GKEK.Phase d)) (γ : ℝ) (hγ : 0 < γ)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (hBmeas : Measurable B)
    (Bstar : ℝ) (hB : ∀ᵐ z ∂volume.restrict O, ‖B z‖ ≤ Bstar)
    (u : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (s : ℝ) (hs : s ≤ 0)
    (heq : GKEK.KineticLocalWeakEquation O γ 1 B (fun _ => s) u G)
    (m : ℝ) :
    GKEK.IsWeakSubsolution O
      (fun _ => γ • ContinuousLinearMap.id ℝ (GKEK.Pos d)) B (fun _ => 0)
      (fun z => max (u z - m) 0) := by
  let A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d :=
    fun _ => γ • ContinuousLinearMap.id ℝ (GKEK.Pos d)
  let Bext : ℝ × GKEK.Phase d → GKEK.Pos d := O.indicator B
  let S : ℝ × GKEK.Phase d → ℝ := fun _ => s
  have hO : IsOpen O := heq.1.1
  have hΛnonneg : 0 ≤ max γ Bstar := le_trans hγ.le (le_max_left γ Bstar)
  have hBextMeas : Measurable Bext := Measurable.indicator hBmeas hO.measurableSet
  have hSmeas : Measurable S := measurable_const
  have hBglobal : ∀ᵐ z ∂volume, z ∈ O → ‖B z‖ ≤ Bstar :=
    (ae_restrict_iff' hO.measurableSet).1 hB
  have hBextBound : ∀ᵐ z ∂volume, ‖Bext z‖ ≤ max γ Bstar := by
    filter_upwards [hBglobal] with z hz
    by_cases hzO : z ∈ O
    · simpa [Bext, hzO] using (hz hzO).trans (le_max_right γ Bstar)
    · simpa [Bext, hzO] using hΛnonneg
  have hcoef : GKEK.Internal.Regularity.CoefficientClass γ (max γ Bstar) A Bext S := by
    refine ⟨hγ, le_max_left γ Bstar, measurable_const, hBextMeas, hSmeas, ?_, ?_⟩
    · filter_upwards [hBextBound] with z hz
      refine ⟨?_, ?_, hz⟩
      · intro ξ η
        simp [A, real_inner_smul_right, real_inner_comm]
      · intro ξ
        constructor
        · simp [A, real_inner_smul_left]
        · calc
            inner ℝ (A z ξ) ξ = γ * ‖ξ‖ ^ 2 := by
              simp [A, real_inner_smul_left]
            _ ≤ max γ Bstar * ‖ξ‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (le_max_left γ Bstar) (sq_nonneg _)
    · change MemLp S ⊤ (volume.restrict Set.univ)
      have hSstrong : AEStronglyMeasurable S (volume.restrict Set.univ) :=
        hSmeas.aestronglyMeasurable
      apply memLp_top_of_bound hSstrong |s|
      filter_upwards with z
      simp [S, Real.norm_eq_abs]
  have heqShift := GKEK.Internal.Wells.poisson_centered_affine_equation
    O γ B u G s 1 (-m) 0 heq
  have heqShift' :
      GKEK.KineticLocalWeakEquation O γ 1 B S (fun z => u z - m) G := by
    simpa [S, sub_eq_add_neg] using heqShift
  have hshift : GKEK.IsWeakSubsolution O A Bext S (fun z => u z - m) := by
    refine ⟨G, ?_⟩
    refine ⟨heqShift'.1, ?_⟩
    intro φ hφ hφO hφnonneg
    have htest := heqShift'.2.2.2 φ hφ hφO
    have hdiff :
        -(∫ z in O, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume) =
          -γ * 1 * ∫ z in O, inner ℝ (G z) (GKEK.gradP φ z) ∂volume := by
      simp [A, real_inner_smul_left, integral_const_mul]
    have hdrift :
        (∫ z in O, (inner ℝ (Bext z) (G z) + S z) * φ z ∂volume) =
          ∫ z in O, (inner ℝ (B z) (G z) + s) * φ z ∂volume := by
      apply setIntegral_congr_fun hO.measurableSet
      intro z hz
      simp [Bext, S, hz]
    rw [hdiff, hdrift]
    exact le_of_eq htest
  obtain ⟨_, Gplus, _, _, _, hplus, _⟩ :=
    GKEK.Internal.Regularity.positivePartSubsolution
      O hO γ (max γ Bstar) A Bext S (fun z => u z - m) hcoef hshift
  refine ⟨Gplus, ?_⟩
  refine ⟨?_, ?_⟩
  · simpa using hplus.1
  · intro φ hφ hφO hφnonneg
    have htest := hplus.2 φ hφ hφO hφnonneg
    have hdrift :
        (∫ z in O, (inner ℝ (Bext z) (Gplus z) + max (S z) 0) * φ z ∂volume) =
          ∫ z in O, inner ℝ (B z) (Gplus z) * φ z ∂volume := by
      apply setIntegral_congr_fun hO.measurableSet
      intro z hz
      simp [Bext, S, hz, max_eq_right hs]
    rw [hdrift] at htest
    simpa [A] using htest

end GKEK.Internal.Wells

end
