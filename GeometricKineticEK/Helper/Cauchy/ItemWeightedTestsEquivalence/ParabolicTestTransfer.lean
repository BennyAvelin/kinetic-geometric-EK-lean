/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.ParabolicPairingLimits
import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.SignedSourceLimits
import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.DensityContinuous

/-!
# Transfer of parabolic-test pairing limits
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set

namespace GKEK.Internal.Cauchy

/-- A step in the proof of item (item:weighted-tests-equivalence): one common pair of smooth
compactly supported time--phase test sequences transfers the weighted and ordinary operator pairings
and the signed source pairings. -/
theorem weightedTestsEquivalenceParabolicTestTransfer {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (hLip : LocallyLipschitzOn (Phase.q '' Prod.snd '' D) U)
    (direction : KineticOperatorDirection) (u : ℝ × Phase d → ℝ)
    (hu : LocallyIntegrableOn u D (volume.prod volume))
    (σ : SignedRadonMeasureOn D) (φ : ℝ × Phase d → ℝ)
    (hφ : IsSmoothCompactTimePhaseTest φ) (hφD : tsupport φ ⊆ D) :
    let W := GibbsWeightedParabolicTestPairing direction D U γ ε u
    let O := OrdinaryParabolicTestPairing direction D U γ ε u
    let S := signedRadonPairing σ
    let R := OrdinaryParabolicSourcePairing σ U ε
    ∃ (vPlus vMinus : ℕ → ℝ × Phase d → ℝ),
      (∀ j, IsSmoothCompactTimePhaseTest (vPlus j) ∧
        IsSmoothCompactTimePhaseTest (vMinus j) ∧
        tsupport (vPlus j) ⊆ D ∧ tsupport (vMinus j) ⊆ D ∧
        ((∀ x, 0 ≤ φ x) →
          (∀ x, 0 ≤ vPlus j x) ∧ (∀ x, 0 ≤ vMinus j x))) ∧
      Tendsto (fun j => W (vPlus j)) atTop (𝓝 (O φ)) ∧
      Tendsto (fun j => S (vPlus j)) atTop (𝓝 (R φ)) ∧
      Tendsto (fun j => O (vMinus j)) atTop (𝓝 (W φ)) ∧
      Tendsto (fun j => R (vMinus j)) atTop (𝓝 (S φ)) := by
  obtain ⟨vPlus, vMinus, htests, hunifPlus, hunifMinus, hpairings⟩ :=
    weightedTestsEquivalenceParabolicPairingLimits U γ ε hγ hε D hD hLip
      direction φ hφ hφD
  have huK : IntegrableOn u (tsupport φ) (volume.prod volume) :=
    hu.integrableOn_compact_subset hφD hφ.2
  have huKD : IntegrableOn u (tsupport φ)
      ((volume.prod volume).restrict D) := by
    change Integrable u (((volume.prod volume).restrict D).restrict (tsupport φ))
    rw [Measure.restrict_restrict hφ.2.measurableSet]
    rw [inter_eq_left.mpr hφD]
    exact huK
  have hpairingsD :=
    hpairings D hD.measurableSet (subset_rfl : D ⊆ D) u huKD
  have hU : ContinuousOn U (Phase.q '' (Prod.snd '' D)) := hLip.continuousOn
  have hdensity := weightedTestsEquivalenceDensityContinuousOn U ε hε
    (Prod.snd '' D) hU
  have hρ : ContinuousOn (fun z : ℝ × Phase d => gibbsDensity U ε z.2) D := by
    exact hdensity.1.comp continuousOn_snd (by
      intro z hz
      exact ⟨z, hz, rfl⟩)
  have hρpos : ∀ z ∈ D, 0 < gibbsDensity U ε z.2 := by
    intro z hz
    exact hdensity.2 z.2
  have hsource := weightedTestsEquivalenceSignedSourceLimits σ
    (fun z : ℝ × Phase d => gibbsDensity U ε z.2) φ hρ hρpos
    hφ.1.continuous hφ.2 hφD vPlus vMinus
    (fun j => ⟨(htests j).1.1.continuous, (htests j).2.1.1.continuous⟩)
    (fun j => ⟨(htests j).2.2.1, (htests j).2.2.2.1⟩)
    hunifPlus hunifMinus
  refine ⟨vPlus, vMinus, ?_, hpairingsD.1, ?_, hpairingsD.2, ?_⟩
  · intro j
    have hj := htests j
    refine ⟨hj.1, hj.2.1, ?_, ?_, ?_⟩
    · exact hj.2.2.1.trans hφD
    · exact hj.2.2.2.1.trans hφD
    · intro hφnonneg
      constructor
      · exact fun x => (hj.2.2.2.2 x (hφnonneg x)).1
      · exact fun x => (hj.2.2.2.2 x (hφnonneg x)).2
  · simpa [signedRadonPairing, OrdinaryParabolicSourcePairing] using hsource.1
  · simpa [signedRadonPairing, OrdinaryParabolicSourcePairing] using hsource.2

end GKEK.Internal.Cauchy
