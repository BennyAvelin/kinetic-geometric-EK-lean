/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.LocalPhaseAdjoint
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.PhaseInterior
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.PhaseSmoothness
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution.StationaryLocalIntegrability

/-!
# The stationary phase pairing for the mollified equation
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace GKEK.Internal.Cauchy

/-- A step in the proof of equation (ca:eq:kinetic-mollified-equation): phase mollification
transfers the ordinary stationary pairing to the mollified test, with the linear and force
commutators. -/
theorem phaseMollify_ordinaryPhasePairing {d : ℕ} (U : Pos d → ℝ)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (direction : GKEK.KineticOperatorDirection) (D : Set (Phase d)) (hD : IsOpen D)
    (hLip : LocallyLipschitzOn (GKEK.projQ D) U)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (w : Phase d → ℝ) (hw : LocallyIntegrableOn w D volume)
    (a : Phase d → ℝ) (ha : GKEK.IsPhaseTest a)
    (haD : tsupport a ⊆ phaseδInterior D δ.1) :
    GKEK.OrdinaryPhaseTestPairing direction (phaseδInterior D δ.1) U γ ε
        (phaseMollify φ δ w) a =
      GKEK.OrdinaryPhaseTestPairing direction D U γ ε w (phaseMollify φ δ a) -
        (∫ x, a x * commutator (fun z : ℝ × Phase d => w z.2)
          direction γ φ δ 0 x ∂volume) -
        (if direction = .forward then 1 else -1) *
          ∫ x, inner ℝ (forceCommutator U φ δ
            (fun z : ℝ × Phase d => w z.2) 0 x)
            (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume := by
  classical
  let wTime : ℝ × Phase d → ℝ := fun z => w z.2
  have hwTime : LocallyIntegrableOn wTime (Set.univ ×ˢ D) (volume.prod volume) := by
    simpa [wTime] using locallyIntegrableOn_snd_time_prod w hw
  have hSpatial := commutatorSpatialAlgebra U γ ε hγ hε direction φ hφ δ
    Set.univ D isOpen_univ hD hLip wTime hwTime
  have hTimePos : ((volume : Measure ℝ).restrict (Set.univ : Set ℝ)) Set.univ ≠ 0 := by
    simp
  obtain ⟨t, -, ht⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hTimePos
    (ae_restrict_of_ae hSpatial)
  have hSpatial' := ht a ha haD
  let A : ℝ := ∫ x, a x * (if direction = .forward then
      GKEK.generator U γ ε (fun z => phaseMollify φ δ w z.2) (0,x)
    else GKEK.adjOp U γ ε (fun z => phaseMollify φ δ w z.2) (0,x)) ∂volume
  let B : ℝ := ∫ y in D, w y *
    GKEK.phaseLebesgueAdjointFor direction U γ ε (phaseMollify φ δ a) y ∂volume
  let C : ℝ := ∫ x, a x * commutator (fun z : ℝ × Phase d => w z.2)
    direction γ φ δ 0 x ∂volume
  let F : ℝ := ∫ x, inner ℝ (forceCommutator U φ δ
      (fun z : ℝ × Phase d => w z.2) 0 x)
      (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume
  have hIdentity : A - B = C + (if direction = .forward then 1 else -1) * F := by
    simpa [A, B, C, F, wTime, spacetimePhaseMollify, commutator, forceCommutator] using
      hSpatial'
  have hInterior := phaseδInterior_geometry D hD δ
  have hLipInterior : LocallyLipschitzOn
      (GKEK.projQ (phaseδInterior D δ.1)) U :=
    hLip.mono (Set.image_mono hInterior.2.1)
  have hSmooth := phaseMollify_contDiffOn_phaseδInterior D hD φ hφ δ w hw
  have hLeft := phaseLebesgueAdjoint_pairing_of_contDiffOn U γ ε hγ hε direction
    (phaseδInterior D δ.1) hInterior.1 hLipInterior (phaseMollify φ δ w) hSmooth
    a ha haD
  have hRight : GKEK.OrdinaryPhaseTestPairing direction D U γ ε w
      (phaseMollify φ δ a) = -B := by
    simp [B, GKEK.OrdinaryPhaseTestPairing, GKEK.phaseLebesgueAdjointFor,
      integral_neg]
  have hAlgebra : -A = -B - C - (if direction = .forward then 1 else -1) * F := by
    linear_combination -hIdentity
  calc
    GKEK.OrdinaryPhaseTestPairing direction (phaseδInterior D δ.1) U γ ε
        (phaseMollify φ δ w) a = -A := by
          simpa [A] using hLeft
    _ = -B - C - (if direction = .forward then 1 else -1) * F := hAlgebra
    _ = GKEK.OrdinaryPhaseTestPairing direction D U γ ε w (phaseMollify φ δ a) -
        (∫ x, a x * commutator (fun z : ℝ × Phase d => w z.2)
          direction γ φ δ 0 x ∂volume) -
        (if direction = .forward then 1 else -1) *
          ∫ x, inner ℝ (forceCommutator U φ δ
            (fun z : ℝ × Phase d => w z.2) 0 x)
            (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume := by
          simp [B, C, F, hRight]

end GKEK.Internal.Cauchy

end
