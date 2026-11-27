/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrLemRenormPositivePart

/-! # Renormalization

The renormalization lemma. -/

@[expose] public noncomputable section

open MeasureTheory

namespace GKEK.Internal.Regularity

/-- **The renormalization lemma**. Combines smooth convex renormalization with the positive-part
limit. -/
theorem renormalization {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (hU : IsOpen U) (lam Λ : ℝ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S f : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (hf : GKEK.IsWeakSubsolution U A B S f)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (hconvex : ConvexOn ℝ Set.univ β) (hmono : Monotone β)
    (hb1 : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ x, |deriv β x| ≤ C₁)
    (hb2 : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ x, |deriv (deriv β) x| ≤ C₂) :
    (∃ G Gβ : ℝ × GKEK.Phase d → GKEK.Pos d,
      GKEK.WeakSubsolutionWithGradient U A B S f G ∧
      GKEK.HasWeakMomentumGradientSpacetimeOn U (fun z => β (f z)) Gβ ∧
      (∀ᵐ z ∂volume.restrict U, Gβ z = deriv β (f z) • G z) ∧
      GKEK.WeakSubsolutionWithGradient U A B
        (fun z => deriv β (f z) * S z) (fun z => β (f z)) Gβ) ∧
    (∃ G Gplus : ℝ × GKEK.Phase d → GKEK.Pos d,
      GKEK.WeakSubsolutionWithGradient U A B S f G ∧
      GKEK.HasWeakMomentumGradientSpacetimeOn U (fun z => max (f z) 0) Gplus ∧
      (∀ᵐ z ∂volume.restrict U, Gplus z = (if 0 < f z then G z else 0)) ∧
      GKEK.WeakSubsolutionWithGradient U A B (fun z => max (S z) 0)
        (fun z => max (f z) 0) Gplus ∧
      GKEK.IsWeakSubsolution U A B (fun z => |S z|) (fun z => max (f z) 0)) := by
  exact ⟨smoothConvexRenormalization U hU lam Λ A B S f hcoef hf β hβ hconvex hmono hb1 hb2,
    positivePartSubsolution U hU lam Λ A B S f hcoef hf⟩

end GKEK.Internal.Regularity
