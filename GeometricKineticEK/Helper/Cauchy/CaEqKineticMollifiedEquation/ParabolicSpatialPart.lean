/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.PhaseInterior
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.PhasePairing
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.PhaseKernelL1
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.LinearCommutatorL1
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.ForceCommutatorL1
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.CompactTestIntegrable
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.TestOperatorData
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport
public import GeometricKineticEK.Helper.Wells.EqThermalRescaled.TestDerivatives

/-!
# Spatial part of the parabolic mollified equation
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace GKEK.Internal.Cauchy

private theorem parabolicSpatialPart_sliceTest {d : ℕ}
    (I : Set ℝ) (D : Set (Phase d)) (δ : {δ : ℝ // 0 < δ})
    (a : ℝ × Phase d → ℝ) (ha : GKEK.IsSmoothCompactTimePhaseTest a)
    (haD : tsupport a ⊆ I ×ˢ phaseδInterior D δ.1) (t : ℝ) :
    GKEK.IsPhaseTest (fun x => a (t, x)) ∧
      tsupport (fun x => a (t, x)) ⊆ phaseδInterior D δ.1 := by
  let e : Phase d → ℝ × Phase d := fun x => (t, x)
  have heDiff : ContDiff ℝ ∞ e := contDiff_const.prodMk contDiff_id
  have he : Continuous e := heDiff.continuous
  have hpre : tsupport (fun x => a (t, x)) ⊆ e ⁻¹' tsupport a := by
    exact tsupport_comp_subset_preimage a he
  have hprojection : IsCompact (Prod.snd '' tsupport a) :=
    ha.2.isCompact.image continuous_snd
  refine ⟨?_, ?_⟩
  · constructor
    · exact ha.1.comp heDiff
    · apply hprojection.of_isClosed_subset (isClosed_tsupport _)
      intro x hx
      exact ⟨(t, x), hpre hx, rfl⟩
  · intro x hx
    exact (haD (hpre hx)).2

/-- A step in the proof of equation (ca:eq:kinetic-mollified-equation): the spatial part of phase
mollification transfers the ordinary parabolic pairing to the mollified test, with both commutator
corrections. -/
theorem spacetimePhaseMollify_spatialPairing {d : ℕ} (U : Pos d → ℝ)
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
    (∫ z in I ×ˢ D, wδ z * (-GKEK.spacetimeLebesgueAdjointFor direction U γ ε a z)
      ∂(volume.prod volume)) =
      (∫ z in I ×ˢ D, w z * (-GKEK.spacetimeLebesgueAdjointFor direction U γ ε aδ z)
        ∂(volume.prod volume)) -
      (∫ z in I ×ˢ D, commutator w direction γ φ δ z.1 z.2 * a z
        ∂(volume.prod volume)) -
      (if direction = .forward then 1 else -1) *
        ∫ z in I ×ˢ D, inner ℝ (forceCommutator U φ δ w z.1 z.2)
          (GKEK.gradP a z) ∂(volume.prod volume) := by
  classical
  let interior : Set (Phase d) := phaseδInterior D δ.1
  let Sa : ℝ × Phase d → ℝ := GKEK.spacetimeLebesgueAdjointFor direction U γ ε a
  let Saδ : ℝ × Phase d → ℝ := GKEK.spacetimeLebesgueAdjointFor direction U γ ε
    (fun z => spacetimePhaseMollify φ δ a z.1 z.2)
  let aδ : ℝ × Phase d → ℝ := fun z => spacetimePhaseMollify φ δ a z.1 z.2
  let wδ : ℝ × Phase d → ℝ := fun z => spacetimePhaseMollify φ δ w z.1 z.2
  let fL : ℝ × Phase d → ℝ := fun z => wδ z * (-Sa z)
  let fR : ℝ × Phase d → ℝ := fun z => w z * (-Saδ z)
  let fC : ℝ × Phase d → ℝ := fun z => commutator w direction γ φ δ z.1 z.2 * a z
  let fF : ℝ × Phase d → ℝ := fun z => inner ℝ (forceCommutator U φ δ w z.1 z.2)
    (GKEK.gradP a z)
  have hInterior := phaseδInterior_geometry D hD δ
  have haUnivD : tsupport a ⊆ Set.univ ×ˢ D := by
    intro z hz
    exact ⟨Set.mem_univ _, hInterior.2.1 (haD hz).2⟩
  have haδUnivD : tsupport aδ ⊆ Set.univ ×ˢ D := by
    intro z hz
    exact ⟨Set.mem_univ _, (haδD hz).2⟩
  have hOpA := parabolicLebesgueTestOperators_compactData U γ ε hγ hε
    direction D hD hLip a ha haUnivD
  have hOpAδ := parabolicLebesgueTestOperators_compactData U γ ε hγ hε
    direction D hD hLip aδ haδ haδUnivD
  obtain ⟨BA, hBA⟩ := hOpA.2.2.2.2
  obtain ⟨BAδ, hBAδ⟩ := hOpAδ.2.2.2.2
  have hSaMeas : StronglyMeasurable (fun z => -Sa z) := by
    change StronglyMeasurable (-Sa)
    exact hOpA.1.neg
  have hSaδMeas : StronglyMeasurable (fun z => -Saδ z) := by
    change StronglyMeasurable (-Saδ)
    exact hOpAδ.1.neg
  have hSaSupp : Function.support (fun z => -Sa z) ⊆ tsupport a := by
    intro z hz
    have hne : Sa z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hOpA.2.2.1 (subset_tsupport Sa hne)
  have hSaδSupp : Function.support (fun z => -Saδ z) ⊆ tsupport aδ := by
    intro z hz
    have hne : Saδ z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hOpAδ.2.2.1 (subset_tsupport Saδ hne)
  have hKa : IsCompact (tsupport a) := ha.2.isCompact
  have hKaInterior : tsupport a ⊆ I ×ˢ interior := haD
  have hKaD : tsupport a ⊆ I ×ˢ D := fun z hz =>
    ⟨(haD hz).1, hInterior.2.1 (haD hz).2⟩
  have hKaδ : IsCompact (tsupport aδ) := haδ.2.isCompact
  have hKaδD : tsupport aδ ⊆ I ×ˢ D := haδD
  have hOpABound : ∀ z ∈ tsupport a, ‖Sa z‖ ≤ BA := fun z _ => (hBA z).1
  have hOpAδBound : ∀ z ∈ tsupport aδ, ‖Saδ z‖ ≤ BAδ := fun z _ => (hBAδ z).1
  have hMollifier := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hKernelContinuous : Continuous (phaseMollifier φ δ) :=
    hMollifier.1.1.continuous
  have hwδLocal0 := locallyIntegrableOn_spacetimePhaseKernel I hI D hD δ
    (phaseMollifier φ δ) hKernelContinuous hMollifier.2.1 w hw
  have hwδLocal : LocallyIntegrableOn wδ (I ×ˢ interior) (volume.prod volume) := by
    apply hwδLocal0.congr
    filter_upwards with z
    change (∫ y, phaseMollifier φ δ (z.2 - y) • w (z.1, y) ∂volume) =
      ∫ y, w (z.1, y) * phaseMollifier φ δ (z.2 - y) ∂volume
    apply integral_congr_ae
    filter_upwards with y
    simp [smul_eq_mul, mul_comm]
  have hwδInt : Integrable fL (volume.prod volume) := by
    simpa [fL, Sa] using integrable_bilinear_of_compact_test
      (volume.prod volume) (I ×ˢ interior) wδ hwδLocal
      (ContinuousLinearMap.mul ℝ ℝ) (fun z => -Sa z) hSaMeas
      (tsupport a) hKa hKaInterior hSaSupp BA (fun z hz => by
        rw [norm_neg]
        exact hOpABound z hz)
  have hwInt : Integrable fR (volume.prod volume) := by
    simpa [fR, Saδ] using integrable_bilinear_of_compact_test
      (volume.prod volume) (I ×ˢ D) w hw
      (ContinuousLinearMap.mul ℝ ℝ) (fun z => -Saδ z) hSaδMeas
      (tsupport aδ) hKaδ hKaδD hSaδSupp BAδ (fun z hz => by
        rw [norm_neg]
        exact hOpAδBound z hz)
  have hComLocal := locallyIntegrableOn_spacetimeCommutator γ hγ direction φ hφ δ
    I hI D hD w hw
  have haMeas : StronglyMeasurable a := ha.1.continuous.stronglyMeasurable
  obtain ⟨Ba, hBa⟩ := hKa.exists_bound_of_continuousOn ha.1.continuous.continuousOn
  have haSupport : Function.support a ⊆ tsupport a := subset_tsupport a
  have hComInt : Integrable fC (volume.prod volume) := by
    simpa [fC] using integrable_bilinear_of_compact_test
      (volume.prod volume) (I ×ˢ interior) (fun z => commutator w direction γ φ δ z.1 z.2)
      hComLocal (ContinuousLinearMap.mul ℝ ℝ) a haMeas (tsupport a) hKa
      hKaInterior haSupport Ba (fun z hz => hBa z hz)
  have hForceLocal := locallyIntegrableOn_spacetimeForceCommutator U φ hφ δ
    I hI D hD hLip w hw
  have hGradData := GKEK.Internal.Wells.thermal_test_derivatives a ha.1
  have hGradCont : Continuous (GKEK.gradP a) := hGradData.2.2.1.1.continuous
  have hGradSupport : tsupport (GKEK.gradP a) ⊆ tsupport a := hGradData.2.2.1.2
  have hGradBound0 := hKa.exists_bound_of_continuousOn hGradCont.continuousOn
  obtain ⟨Bgrad0, hBgrad0⟩ := hGradBound0
  let Bgrad : ℝ := max Bgrad0 0
  have hBgrad : ∀ z ∈ tsupport a, ‖GKEK.gradP a z‖ ≤ Bgrad := by
    intro z hz
    exact (hBgrad0 z hz).trans (le_max_left _ _)
  have hForceSM : AEStronglyMeasurable (fun z : ℝ × Phase d =>
      forceCommutator U φ δ w z.1 z.2)
      ((volume.prod volume).restrict (tsupport a)) := by
    exact (hForceLocal.integrableOn_compact_subset hKaInterior hKa).aestronglyMeasurable
  have hGradAEM : AEStronglyMeasurable (GKEK.gradP a)
      ((volume.prod volume).restrict (tsupport a)) :=
    hGradCont.measurable.aestronglyMeasurable.mono_measure (Measure.restrict_le_self)
  have hForceOnK : Integrable fF ((volume.prod volume).restrict (tsupport a)) := by
    have hMajor : Integrable (fun z => ‖forceCommutator U φ δ w z.1 z.2‖ * Bgrad)
        ((volume.prod volume).restrict (tsupport a)) := by
      exact ((hForceLocal.integrableOn_compact_subset hKaInterior hKa).norm).mul_const Bgrad
    refine Integrable.mono' hMajor (hForceSM.inner hGradAEM) ?_
    filter_upwards [ae_restrict_mem hKa.measurableSet] with z hz
    calc
      ‖inner ℝ (forceCommutator U φ δ w z.1 z.2) (GKEK.gradP a z)‖ ≤
          ‖forceCommutator U φ δ w z.1 z.2‖ * ‖GKEK.gradP a z‖ := norm_inner_le_norm _ _
      _ ≤ ‖forceCommutator U φ δ w z.1 z.2‖ * Bgrad :=
        mul_le_mul_of_nonneg_left (hBgrad z hz) (norm_nonneg _)
  have hGradZero : ∀ z, z ∉ tsupport a → GKEK.gradP a z = 0 := by
    intro z hz
    apply image_eq_zero_of_notMem_tsupport
    intro hzGrad
    exact hz (hGradSupport hzGrad)
  have hForceInt : Integrable fF (volume.prod volume) :=
    IntegrableOn.integrable_of_forall_notMem_eq_zero
      (show IntegrableOn fF (tsupport a) (volume.prod volume) from hForceOnK)
      (fun z hz => by simp [fF, hGradZero z hz])
  let μI : Measure ℝ := volume.restrict I
  let μD : Measure (Phase d) := volume.restrict D
  have hLFub : Integrable fL (μI.prod μD) := by
    change Integrable fL ((volume.restrict I).prod (volume.restrict D))
    rw [Measure.prod_restrict]
    exact hwδInt.mono_measure (Measure.restrict_le_self)
  have hRFub : Integrable fR (μI.prod μD) := by
    change Integrable fR ((volume.restrict I).prod (volume.restrict D))
    rw [Measure.prod_restrict]
    exact hwInt.mono_measure (Measure.restrict_le_self)
  have hCFub : Integrable fC (μI.prod μD) := by
    change Integrable fC ((volume.restrict I).prod (volume.restrict D))
    rw [Measure.prod_restrict]
    exact hComInt.mono_measure (Measure.restrict_le_self)
  have hFFub : Integrable fF (μI.prod μD) := by
    change Integrable fF ((volume.restrict I).prod (volume.restrict D))
    rw [Measure.prod_restrict]
    exact hForceInt.mono_measure (Measure.restrict_le_self)
  let L : ℝ → ℝ := fun t => ∫ x, fL (t, x) ∂μD
  let R : ℝ → ℝ := fun t => ∫ x, fR (t, x) ∂μD
  let C : ℝ → ℝ := fun t => ∫ x, fC (t, x) ∂μD
  let F : ℝ → ℝ := fun t => ∫ x, fF (t, x) ∂μD
  have hLInt : Integrable L μI := by
    exact hLFub.integral_prod_left.congr (Filter.Eventually.of_forall fun t => rfl)
  have hRInt : Integrable R μI := by
    exact hRFub.integral_prod_left.congr (Filter.Eventually.of_forall fun t => rfl)
  have hCInt : Integrable C μI := by
    exact hCFub.integral_prod_left.congr (Filter.Eventually.of_forall fun t => rfl)
  have hFInt : Integrable F μI := by
    exact hFFub.integral_prod_left.congr (Filter.Eventually.of_forall fun t => rfl)
  have hTimeSlices := aeLocallyIntegrableOnTimeSlice I D hI hD w hw
  have hSliceIdentity : ∀ᵐ t ∂μI, L t = R t - C t -
      (if direction = .forward then 1 else -1) * F t := by
    filter_upwards [hTimeSlices] with t hwt
    let wt : Phase d → ℝ := fun x => w (t, x)
    let aTime : Phase d → ℝ := fun x => a (t, x)
    let wLift : ℝ × Phase d → ℝ := fun z => wt z.2
    have hAt := parabolicSpatialPart_sliceTest I D δ a ha haD t
    have hPair := phaseMollify_ordinaryPhasePairing U γ ε hγ hε direction D hD hLip
      φ hφ δ wt hwt aTime hAt.1 hAt.2
    have hGradSlice : ∀ x,
        GKEK.gradP (fun z : ℝ × Phase d => aTime z.2) (0, x) = GKEK.gradP a (t, x) := by
      intro x
      rfl
    have hAdjSlice (b : ℝ × Phase d → ℝ) (x : Phase d) :
        GKEK.phaseLebesgueAdjointFor direction U γ ε (fun y => b (t, y)) x =
          GKEK.spacetimeLebesgueAdjointFor direction U γ ε b (t, x) := by
      cases direction <;> rfl
    have hSaZero : ∀ x, x ∉ interior → Sa (t, x) = 0 := by
      intro x hx
      apply image_eq_zero_of_notMem_tsupport
      intro hS
      apply hx
      exact (haD (hOpA.2.2.1 hS)).2
    have hLeftDomain :
        (∫ x in D, fL (t, x) ∂volume) =
          ∫ x in interior, fL (t, x) ∂volume := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet
        hInterior.2.1
      intro x hx
      simp [fL, Sa, hSaZero x hx.2]
    have hCommDomain :
        (∫ x, aTime x * commutator wLift direction γ φ δ 0 x ∂volume) =
          ∫ x in D, aTime x * commutator wLift direction γ φ δ 0 x ∂volume := by
      rw [← setIntegral_univ]
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
        (subset_univ D) ?_
      intro x hx
      have hAtZero : aTime x = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hxAt
        exact hx.2 (hInterior.2.1 (hAt.2 hxAt))
      simp [hAtZero]
    have hForceDomain :
        (∫ x, inner ℝ (forceCommutator U φ δ wLift 0 x)
          (GKEK.gradP (fun z : ℝ × Phase d => aTime z.2) (0, x)) ∂volume) =
          ∫ x in D, inner ℝ (forceCommutator U φ δ wLift 0 x)
            (GKEK.gradP (fun z : ℝ × Phase d => aTime z.2) (0, x)) ∂volume := by
      rw [← setIntegral_univ]
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
        (subset_univ D) ?_
      intro x hx
      have hGradZero : GKEK.gradP a (t, x) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hxGrad
        exact hx.2 (hInterior.2.1 (haD (hGradSupport hxGrad)).2)
      rw [hGradSlice x, hGradZero, inner_zero_right]
    have hPairExpanded := hPair
    change
      (∫ x in interior, phaseMollify φ δ wt x *
        (-GKEK.phaseLebesgueAdjointFor direction U γ ε aTime x) ∂volume) =
      (∫ x in D, wt x *
        (-GKEK.phaseLebesgueAdjointFor direction U γ ε
          (phaseMollify φ δ aTime) x) ∂volume) -
      (∫ x, aTime x * commutator wLift direction γ φ δ 0 x ∂volume) -
      (if direction = .forward then 1 else -1) *
        ∫ x, inner ℝ (forceCommutator U φ δ wLift 0 x)
          (GKEK.gradP (fun z : ℝ × Phase d => aTime z.2) (0, x)) ∂volume at hPairExpanded
    have hSliceW : ∀ x,
        phaseMollify φ δ wt x = wδ (t, x) := by
      intro x
      rfl
    have hPairFinal : L t = R t - C t -
        (if direction = .forward then 1 else -1) * F t := by
      dsimp [L, R, C, F, fL, fR, fC, fF]
      have hFirst :
          (∫ x in interior, phaseMollify φ δ wt x *
            (-GKEK.phaseLebesgueAdjointFor direction U γ ε aTime x) ∂volume) =
            ∫ x in D, phaseMollify φ δ wt x *
              (-GKEK.phaseLebesgueAdjointFor direction U γ ε aTime x) ∂volume :=
        hLeftDomain.symm
      have hComm := hCommDomain
      have hForce := hForceDomain
      rw [hFirst, hComm, hForce] at hPairExpanded
      have hAdjA : ∀ x,
          GKEK.phaseLebesgueAdjointFor direction U γ ε aTime x = Sa (t, x) := by
        intro x
        exact (hAdjSlice a x)
      have hAdjAδ : ∀ x,
          GKEK.phaseLebesgueAdjointFor direction U γ ε (phaseMollify φ δ aTime) x =
            Saδ (t, x) := by
        intro x
        exact (hAdjSlice aδ x)
      have hCommEq : ∀ x, commutator wLift direction γ φ δ 0 x =
          commutator w direction γ φ δ t x := by
        intro x
        rfl
      have hForceEq : ∀ x, forceCommutator U φ δ wLift 0 x =
          forceCommutator U φ δ w t x := by
        intro x
        rfl
      simp only [hSliceW, hAdjA, hAdjAδ, hCommEq, hForceEq,
        hGradSlice] at hPairExpanded
      simpa [μD, mul_comm] using hPairExpanded
    exact hPairFinal
  have hLProdEq :
      (∫ z in I ×ˢ D, fL z ∂(volume.prod volume)) = ∫ t, L t ∂μI := by
    rw [← Measure.prod_restrict]
    simpa [L, μI, μD] using (integral_prod fL hLFub)
  have hRProdEq :
      (∫ z in I ×ˢ D, fR z ∂(volume.prod volume)) = ∫ t, R t ∂μI := by
    rw [← Measure.prod_restrict]
    simpa [R, μI, μD] using (integral_prod fR hRFub)
  have hCProdEq :
      (∫ z in I ×ˢ D, fC z ∂(volume.prod volume)) = ∫ t, C t ∂μI := by
    rw [← Measure.prod_restrict]
    simpa [C, μI, μD] using (integral_prod fC hCFub)
  have hFProdEq :
      (∫ z in I ×ˢ D, fF z ∂(volume.prod volume)) = ∫ t, F t ∂μI := by
    rw [← Measure.prod_restrict]
    simpa [F, μI, μD] using (integral_prod fF hFFub)
  calc
    (∫ z in I ×ˢ D, fL z ∂(volume.prod volume)) = ∫ t, L t ∂μI := hLProdEq
    _ = ∫ t, R t - C t - (if direction = .forward then 1 else -1) * F t ∂μI := by
      apply integral_congr_ae
      exact hSliceIdentity
    _ = (∫ t, R t ∂μI) - (∫ t, C t ∂μI) -
        (if direction = .forward then 1 else -1) * ∫ t, F t ∂μI := by
      calc
        _ = (∫ t, R t - C t ∂μI) -
            ∫ t, (if direction = .forward then 1 else -1) * F t ∂μI :=
          integral_sub (hRInt.sub hCInt)
            (hFInt.const_mul (if direction = .forward then 1 else -1))
        _ = _ := by
          rw [integral_sub hRInt hCInt, integral_const_mul]
    _ = (∫ z in I ×ˢ D, fR z ∂(volume.prod volume)) -
        (∫ z in I ×ˢ D, fC z ∂(volume.prod volume)) -
        (if direction = .forward then 1 else -1) *
          ∫ z in I ×ˢ D, fF z ∂(volume.prod volume) := by
      rw [hRProdEq, hCProdEq, hFProdEq]
    _ = _ := by rfl

end GKEK.Internal.Cauchy

end
