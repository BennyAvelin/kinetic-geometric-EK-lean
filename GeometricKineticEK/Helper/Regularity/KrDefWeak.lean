/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrEqSub

/-! # Weak subsolution, supersolution and solution classes -/

@[expose] public section

open MeasureTheory

namespace GKEK.Internal.Regularity

private theorem weakMomentumGradientNeg {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (f : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn U f G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn U (fun z => -f z) (fun z => -G z) := by
  rcases hG with ⟨hU, hGmeas, hf, hGmem, htest⟩
  refine ⟨hU, hGmeas.neg, ?_, ?_, ?_⟩
  · intro K hK hKU
    exact (hf K hK hKU).neg
  · intro K hK hKU
    exact (hGmem K hK hKU).neg
  · intro φ hφ hφU i
    calc
      ∫ z in U, (-f z) * GKEK.spacetimeMomentumPartial φ i z ∂volume =
          -(∫ z in U, f z * GKEK.spacetimeMomentumPartial φ i z ∂volume) := by
        simp only [neg_mul, integral_neg]
      _ = -(-∫ z in U, G z i * φ z ∂volume) := by
        rw [htest φ hφ hφU i]
      _ = -∫ z in U, (-G z) i * φ z ∂volume := by
        simp [neg_mul, integral_neg]

private theorem integralNegDriftSourceSub {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d))
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S φ : ℝ × GKEK.Phase d → ℝ) :
    (∫ z in U, (inner ℝ (B z) ((-G) z) + -S z) * φ z ∂volume) =
      -(∫ z in U, (inner ℝ (B z) (G z) + S z) * φ z ∂volume) := by
  have hfun : (fun z => (inner ℝ (B z) ((-G) z) + -S z) * φ z) =
      (fun z => -((inner ℝ (B z) (G z) + S z) * φ z)) := by
    funext z
    change (inner ℝ (B z) (-G z) + -S z) * φ z = _
    simp only [inner_neg_right]
    ring
  rw [hfun, integral_neg]

private theorem integralNegDriftSourceSuper {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d))
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S φ : ℝ × GKEK.Phase d → ℝ) :
    (∫ z in U, (inner ℝ (B z) ((-G) z) + S z) * φ z ∂volume) =
      -(∫ z in U, (inner ℝ (B z) (G z) + -S z) * φ z ∂volume) := by
  have hfun : (fun z => (inner ℝ (B z) ((-G) z) + S z) * φ z) =
      (fun z => -((inner ℝ (B z) (G z) + -S z) * φ z)) := by
    funext z
    change (inner ℝ (B z) (-G z) + S z) * φ z = _
    simp only [inner_neg_right]
    ring
  rw [hfun, integral_neg]

private theorem weakSupersolutionIffNegSubsolution {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d))
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S f : ℝ × GKEK.Phase d → ℝ) :
    GKEK.IsWeakSupersolution U A B S f ↔
      GKEK.IsWeakSubsolution U A B (fun z => -S z) (fun z => -f z) := by
  constructor
  · rintro ⟨G, hG, hineq⟩
    refine ⟨-G, weakMomentumGradientNeg U f G hG, ?_⟩
    intro φ hφ hφU hφnonneg
    have h := hineq φ hφ hφU hφnonneg
    have hneg := neg_le_neg h
    have hnorm :
        (∫ z in U, (inner ℝ (B z) (G z) + S z) * φ z ∂volume) +
          ∫ z in U, f z * GKEK.kineticTransport φ z ∂volume ≤
        ∫ z in U, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume := by
      simpa [integral_neg, neg_mul, inner_neg_left, inner_neg_right] using hneg
    change -∫ z in U, (-f z) * GKEK.kineticTransport φ z ∂volume ≤
      -∫ z in U, inner ℝ (A z ((-G) z)) (GKEK.gradP φ z) ∂volume +
        ∫ z in U, (inner ℝ (B z) ((-G) z) + -S z) * φ z ∂volume
    have htransport :
        -∫ z in U, (-f z) * GKEK.kineticTransport φ z ∂volume =
          ∫ z in U, f z * GKEK.kineticTransport φ z ∂volume := by
      simp [neg_mul, integral_neg]
    have hdiffusion :
        ∫ z in U, inner ℝ (A z ((-G) z)) (GKEK.gradP φ z) ∂volume =
          -(∫ z in U, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume) := by
      have hfun :
          (fun z => inner ℝ (A z ((-G) z)) (GKEK.gradP φ z)) =
            (fun z => -inner ℝ (A z (G z)) (GKEK.gradP φ z)) := by
        funext z
        change inner ℝ (A z (-G z)) (GKEK.gradP φ z) = _
        simp
      rw [hfun, integral_neg]
    rw [htransport, hdiffusion, integralNegDriftSourceSub U B G S φ]
    simp only [neg_neg]
    linarith
  · rintro ⟨G, hG, hineq⟩
    have hG' : GKEK.HasWeakMomentumGradientSpacetimeOn U f (fun z => -G z) := by
      simpa using weakMomentumGradientNeg U (fun z => -f z) G hG
    refine ⟨fun z => -G z, hG', ?_⟩
    intro φ hφ hφU hφnonneg
    have h := hineq φ hφ hφU hφnonneg
    have hneg := neg_le_neg h
    have hnorm :
        ∫ z in U, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume +
          ∫ z in U, f z * GKEK.kineticTransport φ z ∂volume ≤
        ∫ z in U, (inner ℝ (B z) (G z) + -S z) * φ z ∂volume := by
      simpa [integral_neg, neg_mul, inner_neg_left, inner_neg_right] using hneg
    change -∫ z in U, f z * GKEK.kineticTransport φ z ∂volume ≥
      -∫ z in U, inner ℝ (A z ((-G) z)) (GKEK.gradP φ z) ∂volume +
        ∫ z in U, (inner ℝ (B z) ((-G) z) + S z) * φ z ∂volume
    have hdiffusion :
        ∫ z in U, inner ℝ (A z ((-G) z)) (GKEK.gradP φ z) ∂volume =
          -(∫ z in U, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume) := by
      have hfun :
          (fun z => inner ℝ (A z ((-G) z)) (GKEK.gradP φ z)) =
            (fun z => -inner ℝ (A z (G z)) (GKEK.gradP φ z)) := by
        funext z
        change inner ℝ (A z (-G z)) (GKEK.gradP φ z) = _
        simp
      rw [hfun, integral_neg]
    rw [hdiffusion, integralNegDriftSourceSuper U B G S φ]
    simp only [neg_neg]
    linarith

/-- The definition of weak subsolutions, supersolutions and solutions: the Foundations flux
predicates characterize weak subsolutions, supersolutions, and solutions in the source class `H(U)`
with the standing kinetic coefficient class. -/
theorem weakClasses {d : ℕ} (U : Set (ℝ × GKEK.Phase d)) (hU : IsOpen U)
    (lam Λ : ℝ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S) :
    (∀ f, f ∈ GKEK.HSpace U →
      (GKEK.IsWeakSubsolution U A B S f ↔
        ∃ G, GKEK.WeakSubsolutionWithGradient U A B S f G)) ∧
    (∀ f, f ∈ GKEK.HSpace U →
      (GKEK.IsWeakSupersolution U A B S f ↔
        GKEK.IsWeakSubsolution U A B (fun z => -S z) (fun z => -f z))) ∧
    (∀ f, f ∈ GKEK.HSpace U →
      (GKEK.IsWeakSolution U A B S f ↔
        GKEK.IsWeakSubsolution U A B S f ∧ GKEK.IsWeakSupersolution U A B S f)) := by
  have _hU := hU
  have _hcoef := hcoef
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    rfl
  · intro f hf
    exact weakSupersolutionIffNegSubsolution U A B S f
  · intro f hf
    rfl

end GKEK.Internal.Regularity

end
