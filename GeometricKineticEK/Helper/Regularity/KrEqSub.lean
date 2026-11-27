/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.Defs
public import GeometricKineticEK.Helper.Regularity.KrSecSettingWeakSpace
public import GeometricKineticEK.Helper.Regularity.KrEqSub.PairingsIntegrableOn
public import GeometricKineticEK.Helper.Regularity.KrEqSub.TransportPairingIntegrable

/-! # Distributional subsolution inequality -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace GKEK.Internal.Regularity

private theorem subsolutionFluxIntegrableOn {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d))
    (lam Λ : ℝ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S f : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn U f G)
    (φ : ℝ × GKEK.Phase d → ℝ)
    (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (hφU : tsupport φ ⊆ U) :
    IntegrableOn (fun z => f z * GKEK.kineticTransport φ z) U volume ∧
      IntegrableOn (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) U volume ∧
      IntegrableOn (fun z => (inner ℝ (B z) (G z) + S z) * φ z) U volume := by
  have hK : IsCompact (tsupport φ) := by
    simpa [HasCompactSupport] using hφ.2
  have hfmem : MemLp f (2 : ℝ≥0∞) (volume.restrict (tsupport φ)) :=
    hG.2.2.1 (tsupport φ) hK hφU
  have hGmem : MemLp G (2 : ℝ≥0∞) (volume.restrict (tsupport φ)) :=
    hG.2.2.2.1 (tsupport φ) hK hφU
  have htransport :=
    GKEK.Internal.Regularity.subsolutionTransportPairingIntegrable f φ hφ hfmem
  have hpairings := GKEK.Internal.Regularity.subsolutionPairingsIntegrableOn
    lam Λ A B S hcoef G φ hφ hGmem
  exact ⟨htransport.integrableOn, hpairings.1.integrableOn, hpairings.2.integrableOn⟩

/-- The distributional subsolution inequality: the weak subsolution predicate is exactly the flux
inequality against nonnegative smooth compactly supported tests under the standing coefficient class
(the distributional subsolution inequality). -/
theorem subsolutionIffWeakForm {d : ℕ} (U : Set (ℝ × GKEK.Phase d))
    (hU : IsOpen U) (lam Λ : ℝ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S f : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (hf : f ∈ GKEK.HSpace U) :
    GKEK.IsWeakSubsolution U A B S f ↔
      ∃ G : ℝ × GKEK.Phase d → GKEK.Pos d,
        GKEK.HasWeakMomentumGradientSpacetimeOn U f G ∧
          ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ U →
            (∀ z, 0 ≤ φ z) →
              -∫ z in U, f z * GKEK.kineticTransport φ z ∂volume ≤
                -∫ z in U, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume +
                  ∫ z in U, (inner ℝ (B z) (G z) + S z) * φ z ∂volume := by
  have _ := hU
  have _ := hf
  constructor
  · rintro ⟨G, hG, hineq⟩
    refine ⟨G, hG, ?_⟩
    intro φ hφ hφU hφnonneg
    have _ := subsolutionFluxIntegrableOn U lam Λ A B S f hcoef G hG φ hφ hφU
    exact hineq φ hφ hφU hφnonneg
  · rintro ⟨G, hG, hineq⟩
    refine ⟨G, hG, ?_⟩
    intro φ hφ hφU hφnonneg
    have _ := subsolutionFluxIntegrableOn U lam Λ A B S f hcoef G hG φ hφ hφU
    exact hineq φ hφ hφU hφnonneg

end GKEK.Internal.Regularity

end
