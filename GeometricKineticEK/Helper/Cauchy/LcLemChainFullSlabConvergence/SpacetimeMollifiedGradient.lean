/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra
public import GeometricKineticEK.Helper.Cauchy.LcLemChainFullSlabConvergence.PhaseTestOnTimeSlice
public import GeometricKineticEK.Helper.Cauchy.LcLemChainFullSlabConvergence.PhaseMollifierGradientFormula
public import GeometricKineticEK.Helper.Cauchy.LcLemChainFullSlabConvergence.VectorTimeSliceIntegrability
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Sets.Opens

/-!
# Momentum gradient of a phase mollification on almost every time slice
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Convolution

namespace GKEK.Internal.Cauchy

private instance instCauchySpacetimeMollifiedGradientVolumeNegInvariant {d : ℕ} :
    Measure.IsNegInvariant (volume : Measure (Phase d)) := by
  refine ⟨?_⟩
  change Measure.map Neg.neg (volume : Measure (Phase d)) = volume
  have hmap := Measure.map_addHaar_smul (volume : Measure (Phase d))
    (r := -1) (by norm_num)
  have hfun : (fun x : Phase d => (-1 : ℝ) • x) = Neg.neg := by
    funext x
    simp
  rw [← hfun, hmap]
  simp

private theorem lionsSpacetimeMollifiedScalarLocallyIntegrableOnSlab {d : ℕ}
    (T : ℝ) (f : ℝ × Phase d → ℝ)
    (hf : GKEK.LocallyMemLpOn volume (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) f) :
    LocallyIntegrableOn f (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) (volume.prod volume) := by
  rw [locallyIntegrableOn_iff (isOpen_Ioo.prod isOpen_univ).isLocallyClosed]
  intro K hKS hK
  have hfinite : IsFiniteMeasure ((volume : Measure (ℝ × Phase d)).restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_ne_top
  have hInt : Integrable f ((volume : Measure (ℝ × Phase d)).restrict K) :=
    @MeasureTheory.MemLp.integrable (ℝ × Phase d) ℝ _ _ inferInstance inferInstance
      2 (by norm_num) f hfinite (hf K hK hKS)
  simpa only [Measure.volume_eq_prod, IntegrableOn] using hInt

private theorem lionsSpacetimeMollifiedReflectedPhaseTest {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (x : Phase d) : GKEK.IsPhaseTest (fun y => phaseMollifier φ δ (x-y)) := by
  have hm := GKEK.Internal.Cauchy.phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hmap : ContDiff ℝ ∞ (fun y : Phase d => x-y) := by fun_prop
  have hcont : ContDiff ℝ ∞ (fun y : Phase d => phaseMollifier φ δ (x-y)) :=
    hm.1.1.comp hmap
  have hts : tsupport (fun y : Phase d => phaseMollifier φ δ (x-y)) ⊆
      Metric.closedBall x δ.1 := by
    have hpre : tsupport (fun y : Phase d => phaseMollifier φ δ (x-y)) ⊆
        (fun y : Phase d => x-y) ⁻¹' tsupport (phaseMollifier φ δ) :=
    tsupport_comp_subset_preimage (phaseMollifier φ δ) hmap.continuous
    intro y hy
    have hy' : x-y ∈ Metric.closedBall 0 δ.1 := hm.2.1 (hpre hy)
    have hnorm : ‖x-y‖ ≤ δ.1 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy'
    have hnorm' : ‖y-x‖ ≤ δ.1 := by simpa [norm_sub_rev] using hnorm
    exact Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hnorm')
  refine ⟨hcont, ?_⟩
  exact (isCompact_closedBall x δ.1).of_isClosed_subset (isClosed_tsupport _) hts

private theorem lionsSpacetimeMollifiedGradPCoordinate {d : ℕ}
    (f : Phase d → ℝ) (hf : ContDiff ℝ 1 f) (x : Phase d) (i : Fin d) :
    GKEK.gradP (fun z : ℝ × Phase d => f z.2) (0,x) i =
      fderiv ℝ f x (Phase.mk 0 (EuclideanSpace.single i 1)) := by
  have hsplit := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
    f hf x 0 (EuclideanSpace.single i 1)
  have hsplit' : fderiv ℝ f x (Phase.mk 0 (EuclideanSpace.single i 1)) =
      inner ℝ (EuclideanSpace.single i 1)
        (GKEK.gradP (fun z : ℝ × Phase d => f z.2) (0,x)) := by
    simpa using hsplit
  calc
    GKEK.gradP (fun z : ℝ × Phase d => f z.2) (0,x) i =
        inner ℝ (EuclideanSpace.single i 1)
          (GKEK.gradP (fun z : ℝ × Phase d => f z.2) (0,x)) := by
            rw [EuclideanSpace.inner_single_left]
            simp
    _ = fderiv ℝ f x (Phase.mk 0 (EuclideanSpace.single i 1)) := hsplit'.symm

set_option linter.style.haveILetI false in
/-- The weak momentum gradient of a spacetime phase mollification is the phase convolution of the
weak gradient for almost every time (the full slab convergence step in the proof of the
initial-value chain rule for the L² weak class ). -/
theorem lionsSpacetimePhaseMollifyGradP {d : ℕ} (T : ℝ)
    (u : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ Set.univ) u G)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ x : Phase d,
      GKEK.gradP (fun z => spacetimePhaseMollify φ δ u z.1 z.2) (t,x) =
        ∫ y, phaseMollifier φ δ y • G (t, x-y) ∂volume := by
  classical
  let slab : Set (ℝ × Phase d) := Ioo 0 T ×ˢ Set.univ
  have huLoc : LocallyIntegrableOn u slab (volume.prod volume) := by
    simpa [slab] using
      lionsSpacetimeMollifiedScalarLocallyIntegrableOnSlab T u hweak.2.2.1
  have huSlice := GKEK.Internal.Cauchy.aeLocallyIntegrableOnTimeSlice
    (Ioo 0 T) Set.univ isOpen_Ioo isOpen_univ u huLoc
  have hGSlice := GKEK.Internal.Cauchy.lionsAELocallyIntegrableVectorTimeSlice
    T G hweak.2.2.2.1
  obtain ⟨S, hScount, hSdense⟩ := TopologicalSpace.exists_countable_dense (Phase d)
  letI instCauchySpacetimeMollifiedGradientDenseCenters :
      Countable {x : Phase d // x ∈ S} := hScount.to_subtype
  have hcoordAE : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ∀ x : {x : Phase d // x ∈ S}, ∀ i : Fin d,
        GKEK.gradP (fun z => spacetimePhaseMollify φ δ u z.1 z.2) (t,x.1) i =
          (∫ y, phaseMollifier φ δ y • G (t, x.1-y) ∂volume) i := by
    rw [ae_all_iff]
    intro x
    rw [ae_all_iff]
    intro i
    let a : Phase d → ℝ := fun y => phaseMollifier φ δ (x.1-y)
    have ha : GKEK.IsPhaseTest a := by
      simpa [a] using lionsSpacetimeMollifiedReflectedPhaseTest φ hφ δ x.1
    have hslice := GKEK.Internal.Cauchy.lionsWeakMomentumPhaseTestOnTimeSlice
      T u G hweak a ha i
    filter_upwards [huSlice, hGSlice, hslice] with t hu hG hslice
    have hut : LocallyIntegrable (fun y => u (t,y)) volume :=
      locallyIntegrableOn_univ.mp hu
    have hformula := GKEK.Internal.Cauchy.lionsPhaseMollifyGradPFormula
      (fun y => u (t,y)) hut φ hφ δ
    have hgrad :
        GKEK.gradP (fun z => spacetimePhaseMollify φ δ u z.1 z.2) (t,x.1) i =
          -∫ y, u (t,y) * GKEK.phaseMomentumPartial a i y ∂volume := by
      simpa [a, GKEK.gradP, spacetimePhaseMollify] using hformula.2 x.1 i
    let L : Pos d →L[ℝ] ℝ →L[ℝ] Pos d :=
      (ContinuousLinearMap.lsmul ℝ ℝ).flip
    have hconv : ConvolutionExists (fun y : Phase d => G (t,y))
        (phaseMollifier φ δ) L volume :=
      (GKEK.Internal.Cauchy.phaseMollifier_isPhaseTest_and_support φ hφ δ).1.2
        |>.convolutionExists_right L hG
          (GKEK.Internal.Cauchy.phaseMollifier_isPhaseTest_and_support φ hφ δ).1.1.continuous
    have hvecInt : Integrable
        (fun y : Phase d => phaseMollifier φ δ y • G (t,x.1-y)) volume := by
      have h := (hconv x.1).integrable_swap
      simpa [L, ContinuousLinearMap.flip_apply] using h
    have hproj :
        (∫ y, phaseMollifier φ δ y • G (t,x.1-y) ∂volume) i =
          ∫ y, phaseMollifier φ δ y * G (t,x.1-y) i ∂volume := by
      change (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
          (∫ y, phaseMollifier φ δ y • G (t,x.1-y) ∂volume) = _
      rw [← ContinuousLinearMap.integral_comp_comm
        ((EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap) hvecInt]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by simp
    have hflip :
        (∫ y, phaseMollifier φ δ (x.1-y) * G (t,y) i ∂volume) =
          ∫ y, phaseMollifier φ δ y * G (t,x.1-y) i ∂volume := by
      simpa [sub_sub_cancel] using
        (integral_sub_left_eq_self
          (fun y : Phase d => phaseMollifier φ δ y * G (t,x.1-y) i)
          (volume : Measure (Phase d)) x.1)
    calc
      GKEK.gradP (fun z => spacetimePhaseMollify φ δ u z.1 z.2) (t,x.1) i =
          -∫ y, u (t,y) * GKEK.phaseMomentumPartial a i y ∂volume := hgrad
      _ = ∫ y, G (t,y) i * a y ∂volume := by rw [hslice]; ring
      _ = ∫ y, phaseMollifier φ δ (x.1-y) * G (t,y) i ∂volume := by
        apply integral_congr_ae
        exact ae_of_all _ fun y => by simp [a, mul_comm]
      _ = ∫ y, phaseMollifier φ δ y * G (t,x.1-y) i ∂volume := hflip
      _ = (∫ y, phaseMollifier φ δ y • G (t,x.1-y) ∂volume) i := hproj.symm
  filter_upwards [huSlice, hGSlice, hcoordAE] with t hu hG hcoord
  let f : Phase d → ℝ := phaseMollify φ δ (fun y => u (t,y))
  have hf : LocallyIntegrable (fun y => u (t,y)) volume :=
    locallyIntegrableOn_univ.mp hu
  have hfSmooth : ContDiff ℝ ∞ f := by
    exact (GKEK.Internal.Cauchy.lionsPhaseMollifyGradPFormula
      (fun y => u (t,y)) hf φ hφ δ).1
  have hkernel := GKEK.Internal.Cauchy.phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hkernelCompact : HasCompactSupport (phaseMollifier φ δ) := hkernel.1.2
  have hkernelCont : Continuous (phaseMollifier φ δ) := hkernel.1.1.continuous
  have hleftCont : ∀ i : Fin d,
      Continuous (fun x : Phase d =>
        GKEK.gradP (fun z => spacetimePhaseMollify φ δ u z.1 z.2) (t,x) i) := by
    intro i
    have hfd : Continuous (fderiv ℝ f) := hfSmooth.continuous_fderiv (by norm_num)
    have hfdApply : Continuous (fun x : Phase d =>
        fderiv ℝ f x (Phase.mk 0 (EuclideanSpace.single i 1))) :=
      hfd.clm_apply continuous_const
    apply hfdApply.congr
    intro x
    have hcoordinate := lionsSpacetimeMollifiedGradPCoordinate f
      (hfSmooth.of_le (by norm_num)) x i
    simpa [f, GKEK.gradP, spacetimePhaseMollify] using hcoordinate.symm
  have hrightCont : ∀ i : Fin d,
      Continuous (fun x : Phase d =>
        (∫ y, phaseMollifier φ δ y • G (t, x-y) ∂volume) i) := by
    intro i
    let evi : Pos d →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have hcoordLoc : LocallyIntegrable (fun y : Phase d => G (t,y) i) volume := by
      apply locallyIntegrableOn_univ.mp
      have hcomp := evi.locallyIntegrableOn_comp
        (hG.locallyIntegrableOn (Set.univ : Set (Phase d)))
      change LocallyIntegrableOn (fun y : Phase d => evi (G (t,y))) univ volume at hcomp
      simpa [evi] using hcomp
    have hconv : ContDiff ℝ ∞ (phaseMollify φ δ (fun y => G (t,y) i)) :=
      hkernelCompact.contDiff_convolution_right
        (ContinuousLinearMap.mul ℝ ℝ) hcoordLoc hkernel.1.1
    have hEq : (fun x : Phase d =>
        (∫ y, phaseMollifier φ δ y • G (t, x-y) ∂volume) i) =
        phaseMollify φ δ (fun y => G (t,y) i) := by
      funext x
      have hchange := integral_sub_left_eq_self
        (fun y : Phase d => phaseMollifier φ δ y * G (t, x-y) i)
        (volume : Measure (Phase d)) x
      let L : Pos d →L[ℝ] ℝ →L[ℝ] Pos d :=
        (ContinuousLinearMap.lsmul ℝ ℝ).flip
      have hconv : ConvolutionExists (fun y : Phase d => G (t,y))
          (phaseMollifier φ δ) L volume :=
        hkernelCompact.convolutionExists_right L hG hkernelCont
      have hvecInt : Integrable
          (fun y : Phase d => phaseMollifier φ δ y • G (t,x-y)) volume := by
        have h := (hconv x).integrable_swap
        simpa [L, ContinuousLinearMap.flip_apply] using h
      have hproj :
          (∫ y, phaseMollifier φ δ y • G (t, x-y) ∂volume) i =
            ∫ y, phaseMollifier φ δ y * G (t, x-y) i ∂volume := by
        change (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
            (∫ y, phaseMollifier φ δ y • G (t, x-y) ∂volume) = _
        rw [← ContinuousLinearMap.integral_comp_comm
          ((EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap)
          hvecInt]
        apply integral_congr_ae
        exact ae_of_all _ fun y => by simp
      calc
        (∫ y, phaseMollifier φ δ y • G (t, x-y) ∂volume) i =
            ∫ y, phaseMollifier φ δ y * G (t, x-y) i ∂volume := hproj
        _ = ∫ y, phaseMollifier φ δ (x-y) * G (t,y) i ∂volume := by
          simpa [sub_sub_cancel] using hchange.symm
        _ = phaseMollify φ δ (fun y => G (t,y) i) x := by
          rw [phaseMollify]
          apply integral_congr_ae
          filter_upwards with y
          ring
    exact hEq ▸ hconv.continuous
  have hEqDense : ∀ i : Fin d,
      (fun x : Phase d =>
        GKEK.gradP (fun z => spacetimePhaseMollify φ δ u z.1 z.2) (t,x) i) =
      (fun x : Phase d => (∫ y, phaseMollifier φ δ y • G (t,x-y) ∂volume) i) := by
    intro i
    apply Continuous.ext_on hSdense (hleftCont i) (hrightCont i)
    intro x hx
    exact hcoord ⟨x,hx⟩ i
  intro x
  ext i
  exact congrFun (hEqDense i) x

end Cauchy

end Internal

end GKEK

end
