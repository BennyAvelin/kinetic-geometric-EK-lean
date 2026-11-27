/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.MomentumSobolev
public import GeometricKineticEK.Helper.Wells.EqThermalRescaled.TestDerivatives

/-! # Whole-line momentum integration by parts from a strip weak derivative -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace GKEK.Internal.Assembly

set_option linter.style.haveILetI false in
private theorem existenceSpecializationLocallyIntegrableOfLocallyMemLp
    {d : ℕ} {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    {D : Set (ℝ × GKEK.Phase d)} (hD : IsOpen D)
    (f : ℝ × GKEK.Phase d → β)
    (hf : GKEK.LocallyMemLpOn volume D f) :
    LocallyIntegrableOn f D volume := by
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  letI instAssemblyWholeLineMomentumIbpFiniteRestrict :
      IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKD).integrable (by norm_num)

private theorem existenceSpecializationGradPComponent
    {d : ℕ} (ψ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (i : Fin d) :
    GKEK.gradP ψ z i = GKEK.spacetimeMomentumPartial ψ i z := by
  unfold GKEK.gradP GKEK.spacetimeMomentumPartial
  change (gradient (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p))
    z.2.p) i = _
  calc
    (gradient (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p) i =
        inner ℝ (gradient (fun p : GKEK.Pos d =>
          ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p) (EuclideanSpace.single i 1) := by
            rw [EuclideanSpace.inner_single_right]
            simp
    _ = fderiv ℝ (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p))
          z.2.p (EuclideanSpace.single i 1) := inner_gradient_left

/-- A step in the proof of the specialization of the Cauchy lemma to Borel sets and global time; the
strip weak momentum identity gives the whole-line vector identity for any almost-everywhere equal
representatives whose test support lies in the strip. -/
theorem whole_line_momentum_ibp_of_strip {d : ℕ}
    (D : Set (ℝ × GKEK.Phase d))
    (u w : ℝ × GKEK.Phase d → ℝ)
    (H G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hWeak : GKEK.HasWeakMomentumGradientSpacetimeOn D u H)
    (hW : w =ᵐ[volume.restrict D] u)
    (hG : G =ᵐ[volume.restrict D] H)
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : GKEK.IsTest ψ)
    (hSupp : tsupport ψ ⊆ D) :
    ∫ z, w z • GKEK.gradP ψ z ∂volume =
      -∫ z, ψ z • G z ∂volume := by
  classical
  let K : Set (ℝ × GKEK.Phase d) := tsupport ψ
  let fL : ℝ × GKEK.Phase d → GKEK.Pos d :=
    fun z => u z • GKEK.gradP ψ z
  let fR : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => ψ z • H z
  have hK : IsCompact K := hψ.2
  have hGradData := GKEK.Internal.Wells.thermal_test_derivatives ψ hψ.1
  have hGradSmooth : ContDiff ℝ ∞ (GKEK.gradP ψ) := hGradData.2.2.1.1
  have hGradCont : Continuous (GKEK.gradP ψ) := hGradSmooth.continuous
  have hGradSupport : tsupport (GKEK.gradP ψ) ⊆ K := by
    simpa [K] using hGradData.2.2.1.2
  have hGradZero : ∀ z ∉ D, GKEK.gradP ψ z = 0 := by
    intro z hz
    exact image_eq_zero_of_notMem_tsupport (fun hz' => hz (hSupp (hGradSupport hz')))
  have hψZero : ∀ z ∉ D, ψ z = 0 := by
    intro z hz
    exact image_eq_zero_of_notMem_tsupport (fun hz' => hz (hSupp hz'))
  have huLoc : LocallyIntegrableOn u D volume :=
    existenceSpecializationLocallyIntegrableOfLocallyMemLp hWeak.1 u hWeak.2.2.1
  have hHLoc : LocallyIntegrableOn H D volume :=
    existenceSpecializationLocallyIntegrableOfLocallyMemLp hWeak.1 H hWeak.2.2.2.1
  have hfLLoc : LocallyIntegrableOn fL D volume := by
    exact LocallyIntegrableOn.smul_continuousOn hWeak.1.isLocallyClosed huLoc
      hGradCont.continuousOn
  have hfRLoc : LocallyIntegrableOn fR D volume := by
    exact LocallyIntegrableOn.continuousOn_smul hWeak.1.isLocallyClosed hHLoc
      hψ.1.continuous.continuousOn
  have hfLOn : IntegrableOn fL K volume := by
    exact hfLLoc.integrableOn_compact_subset hSupp hK
  have hfROn : IntegrableOn fR K volume := by
    exact hfRLoc.integrableOn_compact_subset hSupp hK
  have hfLSupport : Function.support fL ⊆ K := by
    exact (subset_tsupport fL).trans
      (tsupport_smul_subset_right u (GKEK.gradP ψ) |>.trans hGradSupport)
  have hfRSupport : Function.support fR ⊆ K := by
    exact (subset_tsupport fR).trans (tsupport_smul_subset_left ψ H)
  have hfLInt : Integrable fL volume :=
    (integrableOn_iff_integrable_of_support_subset hfLSupport).mp hfLOn
  have hfRInt : Integrable fR volume :=
    (integrableOn_iff_integrable_of_support_subset hfRSupport).mp hfROn
  have hWVol : ∀ᵐ z ∂volume, z ∈ D → w z = u z :=
    (ae_restrict_iff' hWeak.1.measurableSet).mp hW
  have hGVol : ∀ᵐ z ∂volume, z ∈ D → G z = H z :=
    (ae_restrict_iff' hWeak.1.measurableSet).mp hG
  have hLeftAE : (fun z => w z • GKEK.gradP ψ z) =ᵐ[volume] fL := by
    filter_upwards [hWVol] with z hz
    by_cases hzD : z ∈ D
    · simp [fL, hz hzD]
    · simp [fL, hGradZero z hzD]
  have hRightAE : (fun z => ψ z • G z) =ᵐ[volume] fR := by
    filter_upwards [hGVol] with z hz
    by_cases hzD : z ∈ D
    · simp [fR, hz hzD]
    · simp [fR, hψZero z hzD]
  have hBase :
      (∫ z, fL z ∂volume) = -(∫ z, fR z ∂volume) := by
    ext i
    change (EuclideanSpace.proj i) (∫ z, fL z ∂volume) =
      (EuclideanSpace.proj i) (-(∫ z, fR z ∂volume))
    simp only [map_neg]
    rw [← ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i) hfLInt,
      ← ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i) hfRInt]
    have hweak := hWeak.2.2.2.2 ψ hψ hSupp i
    have hfullLeft :
        ∫ z, u z * GKEK.gradP ψ z i ∂volume =
          ∫ z in D, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume := by
      calc
        ∫ z, u z * GKEK.gradP ψ z i ∂volume =
            ∫ z in D, u z * GKEK.gradP ψ z i ∂volume := by
              symm
              apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
              intro z hz
              simp [hGradZero z hz]
        _ = ∫ z in D, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume := by
              apply setIntegral_congr_fun hWeak.1.measurableSet
              intro z hz
              exact congrArg (fun a : ℝ => u z * a)
                (existenceSpecializationGradPComponent ψ z i)
    have hfullRight :
        ∫ z, ψ z * H z i ∂volume =
          ∫ z in D, H z i * ψ z ∂volume := by
      calc
        ∫ z, ψ z * H z i ∂volume = ∫ z, H z i * ψ z ∂volume := by
          apply integral_congr_ae
          filter_upwards with z
          ring
        _ = ∫ z in D, H z i * ψ z ∂volume := by
          symm
          apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
          intro z hz
          simp [hψZero z hz]
    have hcoord :
        ∫ z, (EuclideanSpace.proj i) (fL z) ∂volume =
          -∫ z, (EuclideanSpace.proj i) (fR z) ∂volume := by
      change ∫ z, u z * GKEK.gradP ψ z i ∂volume =
        -∫ z, ψ z * H z i ∂volume
      rw [hfullLeft, hfullRight]
      exact hweak
    exact hcoord
  calc
    ∫ z, w z • GKEK.gradP ψ z ∂volume = ∫ z, fL z ∂volume :=
      integral_congr_ae hLeftAE
    _ = -(∫ z, fR z ∂volume) := hBase
    _ = -∫ z, ψ z • G z ∂volume := by
      congr 1
      exact (integral_congr_ae hRightAE).symm

end GKEK.Internal.Assembly

end
