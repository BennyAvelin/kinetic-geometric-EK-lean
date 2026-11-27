/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.PhasePairingLimits
import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.SignedSourceLimits
import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.DensityContinuous

/-!
# Transfer of phase-test pairing limits
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set

namespace GKEK.Internal.Cauchy

/-- A step in the proof of item (item:weighted-tests-equivalence): one common pair of smooth
phase-test sequences transfers the weighted and ordinary operator pairings and the signed source
pairings. -/
theorem weightedTestsEquivalencePhaseTestTransfer {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (D : Set (Phase d)) (hD : IsOpen D)
    (hLip : LocallyLipschitzOn (Phase.q '' D) U)
    (direction : KineticOperatorDirection) (u : Phase d → ℝ)
    (hu : LocallyIntegrableOn u D volume) (σ : SignedRadonMeasureOn D)
    (φ : Phase d → ℝ) (hφ : IsPhaseTest φ) (hφD : tsupport φ ⊆ D) :
    let W := GibbsWeightedPhaseTestPairing direction D U γ ε u
    let O := OrdinaryPhaseTestPairing direction D U γ ε u
    let S := signedRadonPairing σ
    let R := OrdinaryPhaseSourcePairing σ U ε
    ∃ (vPlus vMinus : ℕ → Phase d → ℝ),
      (∀ j, IsPhaseTest (vPlus j) ∧ IsPhaseTest (vMinus j) ∧
        tsupport (vPlus j) ⊆ D ∧ tsupport (vMinus j) ⊆ D ∧
        ((∀ x, 0 ≤ φ x) → (∀ x, 0 ≤ vPlus j x) ∧ (∀ x, 0 ≤ vMinus j x))) ∧
      Tendsto (fun j => W (vPlus j)) atTop (𝓝 (O φ)) ∧
      Tendsto (fun j => S (vPlus j)) atTop (𝓝 (R φ)) ∧
      Tendsto (fun j => O (vMinus j)) atTop (𝓝 (W φ)) ∧
      Tendsto (fun j => R (vMinus j)) atTop (𝓝 (S φ)) := by
  obtain ⟨vPlus, vMinus, htests, hunifPlus, hunifMinus, hweightedPlus, hordinaryMinus⟩ :=
    weightedTestsEquivalencePhasePairingLimits U γ ε hγ hε D hD hLip direction φ hφ hφD u hu
  have hU : ContinuousOn U (Phase.q '' D) := hLip.continuousOn
  have hdensity := weightedTestsEquivalenceDensityContinuousOn U ε hε D hU
  have hsource := weightedTestsEquivalenceSignedSourceLimits σ (gibbsDensity U ε) φ
    hdensity.1 (fun x hx => hdensity.2 x) hφ.1.continuous hφ.2 hφD vPlus vMinus
    (fun j => ⟨(htests j).1.1.continuous, (htests j).2.1.1.continuous⟩)
    (fun j => ⟨(htests j).2.2.1, (htests j).2.2.2.1⟩)
    hunifPlus hunifMinus
  refine ⟨vPlus, vMinus, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have hj := htests j
    refine ⟨hj.1, hj.2.1, ?_, ?_, ?_⟩
    · exact hj.2.2.1.trans hφD
    · exact hj.2.2.2.1.trans hφD
    · intro hφnonneg
      exact ⟨fun x => (hj.2.2.2.2 x (hφnonneg x)).1,
        fun x => (hj.2.2.2.2 x (hφnonneg x)).2⟩
  · exact hweightedPlus
  · simpa [signedRadonPairing, OrdinaryPhaseSourcePairing] using hsource.1
  · exact hordinaryMinus
  · simpa [signedRadonPairing, OrdinaryPhaseSourcePairing] using hsource.2

end GKEK.Internal.Cauchy
