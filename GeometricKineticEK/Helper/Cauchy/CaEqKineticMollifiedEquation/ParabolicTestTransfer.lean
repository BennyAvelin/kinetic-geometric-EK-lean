/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.ParabolicSpatialPart
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.PhaseScalarTranspose
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.PhaseTimeDerivative

/-!
# Parabolic test transfer under phase mollification
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace GKEK.Internal.Cauchy

private theorem parabolicTestTransfer_continuousCompactSupport_bound
    {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B := by
  obtain ⟨B₀, hB₀⟩ := hfc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max B₀ 0, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hB₀ x hx).trans (le_max_left _ _)
  · have hzero : f x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hx'
      exact hx hx'
    simp [hzero]

/-- A step in the proof of equation (ca:eq:kinetic-mollified-equation): phase mollification
transfers the ordinary parabolic pairing to the mollified test, with the linear and force commutator
corrections. -/
theorem spacetimePhaseMollify_parabolicPairing {d : ℕ} (U : Pos d → ℝ)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (direction : GKEK.KineticOperatorDirection)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (I : Set ℝ) (hI : IsOpen I) (D : Set (Phase d)) (hD : IsOpen D)
    (hLip : LocallyLipschitzOn (GKEK.projQ D) U)
    (w : ℝ × Phase d → ℝ)
    (hw : LocallyIntegrableOn w (I ×ˢ D) (volume.prod volume))
    (a : ℝ × Phase d → ℝ) (ha : GKEK.IsSmoothCompactTimePhaseTest a)
    (haD : tsupport a ⊆ I ×ˢ phaseδInterior D δ.1)
    (haδ : GKEK.IsSmoothCompactTimePhaseTest
      (fun z => spacetimePhaseMollify φ δ a z.1 z.2))
    (haδD : tsupport (fun z => spacetimePhaseMollify φ δ a z.1 z.2) ⊆ I ×ˢ D) :
    let aδ : ℝ × Phase d → ℝ := fun z => spacetimePhaseMollify φ δ a z.1 z.2
    let wδ : ℝ × Phase d → ℝ := fun z => spacetimePhaseMollify φ δ w z.1 z.2
    GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε wδ a =
      GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε w aδ -
        (∫ z in I ×ˢ D, commutator w direction γ φ δ z.1 z.2 * a z
          ∂(volume.prod volume)) -
        (if direction = .forward then 1 else -1) *
          ∫ z in I ×ˢ D, inner ℝ (forceCommutator U φ δ w z.1 z.2)
            (GKEK.gradP a z) ∂(volume.prod volume) := by
  classical
  let interior : Set (Phase d) := phaseδInterior D δ.1
  let aδ : ℝ × Phase d → ℝ := fun z => spacetimePhaseMollify φ δ a z.1 z.2
  let wδ : ℝ × Phase d → ℝ := fun z => spacetimePhaseMollify φ δ w z.1 z.2
  let Sa : ℝ × Phase d → ℝ :=
    GKEK.spacetimeLebesgueAdjointFor direction U γ ε a
  let Saδ : ℝ × Phase d → ℝ :=
    GKEK.spacetimeLebesgueAdjointFor direction U γ ε aδ
  let μ : Measure (ℝ × Phase d) := (volume.prod volume).restrict (I ×ˢ D)
  have hInterior := phaseδInterior_geometry D hD δ
  have hKernel := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hwδLocal₀ := locallyIntegrableOn_spacetimePhaseKernel I hI D hD δ
    (phaseMollifier φ δ) hKernel.1.1.continuous hKernel.2.1 w hw
  have hwδLocal : LocallyIntegrableOn wδ (I ×ˢ interior) (volume.prod volume) := by
    apply hwδLocal₀.congr
    filter_upwards with z
    change (∫ y, phaseMollifier φ δ (z.2 - y) • w (z.1, y) ∂volume) =
      ∫ y, w (z.1, y) * phaseMollifier φ δ (z.2 - y) ∂volume
    apply integral_congr_ae
    filter_upwards with y
    simp [smul_eq_mul, mul_comm]
  have hOpA := parabolicLebesgueTestOperators_compactData U γ ε hγ hε
    direction D hD hLip a ha (by
      intro z hz
      exact ⟨mem_univ _, hInterior.2.1 (haD hz).2⟩)
  have hOpAδ := parabolicLebesgueTestOperators_compactData U γ ε hγ hε
    direction D hD hLip aδ haδ (by
      intro z hz
      exact ⟨mem_univ _, (haδD hz).2⟩)
  have hDerivA := GKEK.Internal.Wells.thermal_test_derivatives a ha.1
  have hDerivAδ := GKEK.Internal.Wells.thermal_test_derivatives aδ haδ.1
  have hdtASupport : Function.support (fun z => -GKEK.dT a z) ⊆ tsupport a := by
    intro z hz
    have hne : GKEK.dT a z ≠ 0 := by
      intro hzero
      apply hz
      simp [hzero]
    exact hDerivA.1.2 (subset_tsupport _ hne)
  have hdtAδSupport : Function.support (fun z => -GKEK.dT aδ z) ⊆ tsupport aδ := by
    intro z hz
    have hne : GKEK.dT aδ z ≠ 0 := by
      intro hzero
      apply hz
      simp [hzero]
    exact hDerivAδ.1.2 (subset_tsupport _ hne)
  have hSaSupport : Function.support (fun z => -Sa z) ⊆ tsupport a := by
    intro z hz
    have hne : Sa z ≠ 0 := by
      intro hzero
      apply hz
      simp [hzero]
    exact hOpA.2.2.1 (subset_tsupport _ hne)
  have hSaδSupport : Function.support (fun z => -Saδ z) ⊆ tsupport aδ := by
    intro z hz
    have hne : Saδ z ≠ 0 := by
      intro hzero
      apply hz
      simp [hzero]
    exact hOpAδ.2.2.1 (subset_tsupport _ hne)
  have hdtACompact : HasCompactSupport (GKEK.dT a) := by
    change IsCompact (tsupport (GKEK.dT a))
    exact ha.2.isCompact.of_isClosed_subset (isClosed_tsupport _) hDerivA.1.2
  have hdtAContinuous : Continuous (GKEK.dT a) := hDerivA.1.1.continuous
  have hdtABound₀ :=
    parabolicTestTransfer_continuousCompactSupport_bound hdtAContinuous hdtACompact
  obtain ⟨BdtA, hBdtA⟩ := hdtABound₀
  have hdtAδCompact : HasCompactSupport (GKEK.dT aδ) := by
    change IsCompact (tsupport (GKEK.dT aδ))
    exact haδ.2.isCompact.of_isClosed_subset (isClosed_tsupport _) hDerivAδ.1.2
  have hdtAδContinuous : Continuous (GKEK.dT aδ) := hDerivAδ.1.1.continuous
  obtain ⟨BdtAδ, hBdtAδ⟩ :=
    parabolicTestTransfer_continuousCompactSupport_bound hdtAδContinuous hdtAδCompact
  obtain ⟨BSa, hBSa⟩ := hOpA.2.2.2.2
  obtain ⟨BSaδ, hBSaδ⟩ := hOpAδ.2.2.2.2
  have hdtALeft : Integrable (fun z => wδ z * -GKEK.dT a z) (volume.prod volume) := by
    exact integrable_bilinear_of_compact_test (volume.prod volume) (I ×ˢ interior)
      wδ hwδLocal (ContinuousLinearMap.mul ℝ ℝ) (fun z => -GKEK.dT a z)
      (hdtAContinuous.neg.stronglyMeasurable) (tsupport a) ha.2.isCompact haD
      hdtASupport BdtA (fun z _ => by simpa only [norm_neg] using hBdtA z)
  have hSaLeft : Integrable (fun z => wδ z * -Sa z) (volume.prod volume) := by
    exact integrable_bilinear_of_compact_test (volume.prod volume) (I ×ˢ interior)
      wδ hwδLocal (ContinuousLinearMap.mul ℝ ℝ) (fun z => -Sa z) hOpA.1.neg
      (tsupport a) ha.2.isCompact haD hSaSupport BSa (fun z hz => by
        rw [norm_neg]
        exact (hBSa z).1)
  have hdtARight : Integrable (fun z => w z * -GKEK.dT aδ z) (volume.prod volume) := by
    exact integrable_bilinear_of_compact_test (volume.prod volume) (I ×ˢ D)
      w hw (ContinuousLinearMap.mul ℝ ℝ) (fun z => -GKEK.dT aδ z)
      (hdtAδContinuous.neg.stronglyMeasurable) (tsupport aδ) haδ.2.isCompact haδD
      hdtAδSupport BdtAδ (fun z _ => by simpa only [norm_neg] using hBdtAδ z)
  have hSaRight : Integrable (fun z => w z * -Saδ z) (volume.prod volume) := by
    exact integrable_bilinear_of_compact_test (volume.prod volume) (I ×ˢ D)
      w hw (ContinuousLinearMap.mul ℝ ℝ) (fun z => -Saδ z) hOpAδ.1.neg
      (tsupport aδ) haδ.2.isCompact haδD hSaδSupport BSaδ (fun z hz => by
        rw [norm_neg]
        exact (hBSaδ z).1)
  have hTimeTranspose := spacetimePhaseMollify_mul_test φ hφ δ I D w hw
    (GKEK.dT a) hdtAContinuous hdtACompact (by
      intro z hz
      exact haD (hDerivA.1.2 hz))
  have hTimeDerivative := dT_spacetimePhaseMollify_test φ hφ δ a
    (ha.1.of_le (by norm_num))
  have hTimeTransfer :
      (∫ z in I ×ˢ D, wδ z * -GKEK.dT a z ∂(volume.prod volume)) =
        ∫ z in I ×ˢ D, w z * -GKEK.dT aδ z ∂(volume.prod volume) := by
    change (∫ z, wδ z * -GKEK.dT a z ∂μ) =
      ∫ z, w z * -GKEK.dT aδ z ∂μ
    have hpositive :
        (∫ z, wδ z * GKEK.dT a z ∂μ) =
          ∫ z, w z * spacetimePhaseMollify φ δ (GKEK.dT a) z.1 z.2 ∂μ := by
      change (∫ z in I ×ˢ D,
        spacetimePhaseMollify φ δ w z.1 z.2 * GKEK.dT a z ∂(volume.prod volume)) = _
      exact hTimeTranspose.2.2
    calc
      _ = -∫ z, wδ z * GKEK.dT a z ∂μ := by
        calc
          _ = ∫ z, -(wδ z * GKEK.dT a z) ∂μ := by
            apply integral_congr_ae
            filter_upwards with z
            ring
          _ = _ := by
            exact integral_neg _
      _ = -∫ z, w z * spacetimePhaseMollify φ δ (GKEK.dT a) z.1 z.2 ∂μ :=
        congrArg Neg.neg hpositive
      _ = ∫ z, -(w z * spacetimePhaseMollify φ δ (GKEK.dT a) z.1 z.2) ∂μ := by
        rw [integral_neg]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with z
        rw [hTimeDerivative z]
        ring
  have hSpatial := spacetimePhaseMollify_spatialPairing U γ ε hγ hε direction
    φ hφ δ I hI D hD hLip w hw a ha haD haδ haδD
  have hLeftDecomp :
      GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε wδ a =
        (∫ z in I ×ˢ D, wδ z * -GKEK.dT a z ∂(volume.prod volume)) +
          ∫ z in I ×ˢ D, wδ z * -Sa z ∂(volume.prod volume) := by
    change (∫ z in I ×ˢ D, wδ z * (-GKEK.dT a z - Sa z)
        ∂(volume.prod volume)) = _
    calc
      _ = ∫ z in I ×ˢ D,
          (wδ z * -GKEK.dT a z) + (wδ z * -Sa z) ∂(volume.prod volume) :=
        setIntegral_congr_fun (hI.prod hD).measurableSet (by
          intro z hz
          ring)
      _ = _ := integral_add hdtALeft.integrableOn hSaLeft.integrableOn
  have hRightDecomp :
      GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε w aδ =
        (∫ z in I ×ˢ D, w z * -GKEK.dT aδ z ∂(volume.prod volume)) +
          ∫ z in I ×ˢ D, w z * -Saδ z ∂(volume.prod volume) := by
    change (∫ z in I ×ˢ D, w z * (-GKEK.dT aδ z - Saδ z)
        ∂(volume.prod volume)) = _
    calc
      _ = ∫ z in I ×ˢ D,
          (w z * -GKEK.dT aδ z) + (w z * -Saδ z) ∂(volume.prod volume) :=
        setIntegral_congr_fun (hI.prod hD).measurableSet (by
          intro z hz
          ring)
      _ = _ := integral_add hdtARight.integrableOn hSaRight.integrableOn
  have hSpatial' :
      (∫ z in I ×ˢ D, wδ z * -Sa z ∂(volume.prod volume)) =
        (∫ z in I ×ˢ D, w z * -Saδ z ∂(volume.prod volume)) -
          (∫ z in I ×ˢ D, commutator w direction γ φ δ z.1 z.2 * a z
            ∂(volume.prod volume)) -
          (if direction = .forward then 1 else -1) *
            ∫ z in I ×ˢ D, inner ℝ (forceCommutator U φ δ w z.1 z.2)
              (GKEK.gradP a z) ∂(volume.prod volume) := by
    simpa [aδ, wδ, Sa, Saδ, GKEK.spacetimeLebesgueAdjointFor] using hSpatial
  dsimp [aδ, wδ, Sa, Saδ]
  rw [hLeftDecomp, hRightDecomp]
  rw [hTimeTransfer, hSpatial']
  ring

end GKEK.Internal.Cauchy

end
