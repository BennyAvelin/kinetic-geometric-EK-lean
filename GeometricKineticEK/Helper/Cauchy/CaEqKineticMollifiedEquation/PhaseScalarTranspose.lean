/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.FiberTranspose
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport

/-!
# Scalar test transposition for phase mollification
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace GKEK.Internal.Cauchy

/-- A step in the proof of equation (ca:eq:kinetic-mollified-equation). A compactly supported scalar
test can be transposed across the phase convolution, with both pairings integrable on the original
cylinder. -/
theorem spacetimePhaseMollify_mul_test {d : ℕ} (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) (I : Set ℝ) (D : Set (Phase d))
    (f : ℝ × Phase d → ℝ) (hf : LocallyIntegrableOn f (I ×ˢ D) (volume.prod volume))
    (b : ℝ × Phase d → ℝ) (hb : Continuous b) (hbc : HasCompactSupport b)
    (hbD : tsupport b ⊆ I ×ˢ phaseδInterior D δ.1) :
    IntegrableOn (fun z => spacetimePhaseMollify φ δ f z.1 z.2 * b z)
        (I ×ˢ D) (volume.prod volume) ∧
      IntegrableOn (fun z => f z * spacetimePhaseMollify φ δ b z.1 z.2)
        (I ×ˢ D) (volume.prod volume) ∧
      (∫ z in I ×ˢ D,
        spacetimePhaseMollify φ δ f z.1 z.2 * b z ∂(volume.prod volume)) =
        ∫ z in I ×ˢ D, f z * spacetimePhaseMollify φ δ b z.1 z.2 ∂(volume.prod volume) := by
  classical
  let T : Set ℝ := Prod.fst '' tsupport b
  let K : Set (Phase d) := Prod.snd '' tsupport b
  let K' : Set (Phase d) := K + Metric.closedBall 0 δ.1
  let kernel : Phase d × Phase d → ℝ := fun p => phaseMollifier φ δ (p.1 - p.2)
  let c : ℝ × Phase d → ℝ := fun z =>
    ∫ x in K, kernel (x, z.2) * b (z.1, x) ∂volume
  have hbcompact : IsCompact (tsupport b) := hbc
  have hTcompact : IsCompact T := hbcompact.image continuous_fst
  have hKcompact : IsCompact K := hbcompact.image continuous_snd
  have hTsub : T ⊆ I := by
    rintro t ⟨z, hz, rfl⟩
    exact (hbD hz).1
  have hKsub : K ⊆ phaseδInterior D δ.1 := by
    rintro x ⟨z, hz, rfl⟩
    exact (hbD hz).2
  have hK'compact : IsCompact K' := by
    dsimp [K']
    exact hKcompact.add (isCompact_closedBall (0 : Phase d) δ.1)
  have hKsubset : K ⊆ D := by
    intro x hx
    have hxInterior := hKsub hx
    apply hxInterior
    rw [Metric.mem_closedBall, dist_eq_norm]
    simpa using δ.2.le
  have hK'sub : K' ⊆ D := by
    intro y hy
    rcases Set.mem_add.mp hy with ⟨x, hx, v, hv, rfl⟩
    have hxball := hKsub hx
    apply hxball
    rw [Metric.mem_closedBall, dist_eq_norm]
    simpa [dist_eq_norm, add_comm] using Metric.mem_closedBall.mp hv
  have hRectSub : T ×ˢ K' ⊆ I ×ˢ D := Set.prod_mono hTsub hK'sub
  have hLeftRectSub : T ×ˢ K ⊆ I ×ˢ D := Set.prod_mono hTsub hKsubset
  have hRectCompact : IsCompact (T ×ˢ K') := hTcompact.prod hK'compact
  have hfRect : IntegrableOn f (T ×ˢ K') (volume.prod volume) :=
    hf.integrableOn_compact_subset hRectSub hRectCompact
  have hKfinite : volume K < (∞ : ℝ≥0∞) := hKcompact.measure_lt_top
  have hKernelData := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hKernelCont : Continuous (phaseMollifier φ δ) := hKernelData.1.1.continuous
  have hKernelSupport := hKernelData.2.1
  have hKernelEven := hKernelData.2.2
  have hKernelMeas : Measurable kernel := by
    apply hKernelCont.measurable.comp
    exact measurable_fst.sub measurable_snd
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : Phase d) δ.1).exists_bound_of_continuousOn
      hKernelCont.continuousOn
  let M : ℝ := max C 0
  have hKernelBound : ∀ p, ‖kernel p‖ ≤ M := by
    rintro ⟨x, y⟩
    by_cases hxy : x - y ∈ Metric.closedBall 0 δ.1
    · exact (hC (x - y) hxy).trans (le_max_left C 0)
    · have hzero : phaseMollifier φ δ (x - y) = 0 := by
        by_contra hne
        have hsupp : x - y ∈ tsupport (phaseMollifier φ δ) :=
          subset_tsupport _ (by simpa [Function.mem_support] using hne)
        exact hxy (hKernelSupport hsupp)
      simp [kernel, hzero, M]
  have hFootprint : ∀ x ∈ K, ∀ y ∉ K', kernel (x, y) = 0 := by
    intro x hx y hy
    by_contra hne
    have hsupp : x - y ∈ tsupport (phaseMollifier φ δ) :=
      subset_tsupport _ (by simpa [Function.mem_support, kernel] using hne)
    have hxy : x - y ∈ Metric.closedBall 0 δ.1 := hKernelSupport hsupp
    have hyx : y - x ∈ Metric.closedBall 0 δ.1 := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      simpa [norm_sub_rev] using Metric.mem_closedBall.mp hxy
    have hy' : y ∈ K' := by
      dsimp [K']
      exact Set.mem_add.mpr ⟨x, hx, y - x, hyx, by abel⟩
    exact hy hy'
  obtain ⟨B, hB⟩ := hb.bounded_above_of_compact_support hbc
  have hbStrong : StronglyMeasurable b := hb.stronglyMeasurable
  have hFiber :=
    fiberConvolution_transpose_on_rectangles (μ := volume) (ν := volume)
      T hTcompact.measurableSet K K' hKcompact.measurableSet hK'compact.measurableSet
      hKfinite kernel hKernelMeas M hKernelBound hFootprint f hfRect
      (ContinuousLinearMap.mul ℝ ℝ) b hbStrong B (fun z hz => hB z)
  have hConvF : ∀ z : ℝ × Phase d, spacetimePhaseMollify φ δ f z.1 z.2 =
      ∫ y, kernel (z.2, y) * f (z.1, y) ∂volume := by
    intro z
    simp [spacetimePhaseMollify, phaseMollify, kernel, mul_comm]
  have hbzero : ∀ z, z ∉ tsupport b → b z = 0 := by
    intro z hz
    by_contra hne
    exact hz (subset_tsupport _ (by simpa [Function.mem_support] using hne))
  have hcEq : ∀ t y, c (t, y) = spacetimePhaseMollify φ δ b t y := by
    intro t y
    rw [spacetimePhaseMollify, phaseMollify]
    change (∫ x in K, kernel (x, y) * b (t, x) ∂volume) =
      ∫ x, b (t, x) * phaseMollifier φ δ (y - x) ∂volume
    have hzeroOutsideK : ∀ x ∉ K, b (t, x) = 0 := by
      intro x hx
      apply hbzero
      intro hts
      exact hx ⟨(t, x), hts, rfl⟩
    calc
      (∫ x in K, kernel (x, y) * b (t, x) ∂volume) =
          ∫ x in K, b (t, x) * phaseMollifier φ δ (y - x) ∂volume := by
        apply setIntegral_congr_fun hKcompact.measurableSet
        intro x hx
        have hEven : phaseMollifier φ δ (y - x) = phaseMollifier φ δ (x - y) := by
          simpa only [neg_sub] using hKernelEven (x - y)
        simp [kernel, hEven, mul_comm]
      _ = ∫ x, b (t, x) * phaseMollifier φ δ (y - x) ∂volume := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        simp [hzeroOutsideK x hx]
  have hcEq' : ∀ z : ℝ × Phase d,
      c z = spacetimePhaseMollify φ δ b z.1 z.2 := fun z => hcEq z.1 z.2
  have hcSupport : Function.support (fun z => spacetimePhaseMollify φ δ b z.1 z.2) ⊆ T ×ˢ K' := by
    intro z hz
    by_contra hzTK'
    change ¬ (z.1 ∈ T ∧ z.2 ∈ K') at hzTK'
    have hzT : z.1 ∉ T ∨ z.2 ∉ K' := by
      by_cases ht : z.1 ∈ T
      · right
        intro hy
        exact hzTK' ⟨ht, hy⟩
      · exact Or.inl ht
    have hconvne : spacetimePhaseMollify φ δ b z.1 z.2 ≠ 0 := by
      simpa [Function.mem_support] using hz
    rcases hzT with ht | hy
    · have hzero : ∀ x, b (z.1, x) = 0 := by
        intro x
        apply hbzero
        intro hts
        exact ht ⟨(z.1, x), hts, rfl⟩
      have hconvzero : spacetimePhaseMollify φ δ b z.1 z.2 = 0 := by
        simp [spacetimePhaseMollify, phaseMollify, hzero]
      exact hconvne hconvzero
    · have hzero : ∀ x, kernel (x, z.2) * b (z.1, x) = 0 := by
        intro x
        by_cases hx : x ∈ K
        · simp [hFootprint x hx z.2 hy]
        · simp [hbzero (z.1, x) (by
            intro hts
            exact hx ⟨(z.1, x), hts, rfl⟩)]
      have hconvzero : spacetimePhaseMollify φ δ b z.1 z.2 = 0 := by
        rw [← hcEq z.1 z.2]
        dsimp [c]
        apply integral_eq_zero_of_ae
        filter_upwards [ae_restrict_mem hKcompact.measurableSet] with x hx
        exact hzero x
      exact hconvne hconvzero
  have hLeftSupport : Function.support
      (fun z => spacetimePhaseMollify φ δ f z.1 z.2 * b z) ⊆ T ×ˢ K := by
    intro z hz
    have hbne : b z ≠ 0 := by
      intro hzero
      apply hz
      simp [hzero]
    exact ⟨⟨z, subset_tsupport _ (by simpa [Function.mem_support] using hbne), rfl⟩,
      ⟨z, subset_tsupport _ (by simpa [Function.mem_support] using hbne), rfl⟩⟩
  have hRightSupport : Function.support
      (fun z => f z * spacetimePhaseMollify φ δ b z.1 z.2) ⊆ T ×ˢ K' := by
    intro z hz
    have hmollne : spacetimePhaseMollify φ δ b z.1 z.2 ≠ 0 := by
      intro hzero
      apply hz
      simp [hzero]
    exact hcSupport (Function.mem_support.mpr hmollne)
  have hLeftFiber : IntegrableOn
      (fun z => spacetimePhaseMollify φ δ f z.1 z.2 * b z) (T ×ˢ K)
      (volume.prod volume) := by
    simpa [c, kernel, ContinuousLinearMap.mul_apply', hConvF] using hFiber.1
  have hRightFiber : IntegrableOn
      (fun z => f z * spacetimePhaseMollify φ δ b z.1 z.2) (T ×ˢ K')
      (volume.prod volume) := by
    simpa [c, kernel, ContinuousLinearMap.mul_apply', hcEq] using hFiber.2.1
  have hLeftIntegrable : Integrable
      (fun z => spacetimePhaseMollify φ δ f z.1 z.2 * b z) (volume.prod volume) :=
    (integrableOn_iff_integrable_of_support_subset hLeftSupport).mp hLeftFiber
  have hRightIntegrable : Integrable
      (fun z => f z * spacetimePhaseMollify φ δ b z.1 z.2) (volume.prod volume) :=
    (integrableOn_iff_integrable_of_support_subset hRightSupport).mp hRightFiber
  have hLeftDomain : IntegrableOn
      (fun z => spacetimePhaseMollify φ δ f z.1 z.2 * b z) (I ×ˢ D)
      (volume.prod volume) := hLeftIntegrable.integrableOn
  have hRightDomain : IntegrableOn
      (fun z => f z * spacetimePhaseMollify φ δ b z.1 z.2) (I ×ˢ D)
      (volume.prod volume) := hRightIntegrable.integrableOn
  refine ⟨hLeftDomain, hRightDomain, ?_⟩
  calc
    (∫ z in I ×ˢ D,
      spacetimePhaseMollify φ δ f z.1 z.2 * b z ∂(volume.prod volume)) =
        ∫ z in T ×ˢ K,
          spacetimePhaseMollify φ δ f z.1 z.2 * b z ∂(volume.prod volume) := by
      calc
        _ = ∫ z, spacetimePhaseMollify φ δ f z.1 z.2 * b z ∂(volume.prod volume) := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro z hz
          by_contra hne
          exact hz (hLeftRectSub (hLeftSupport (Function.mem_support.mpr hne)))
        _ = ∫ z in T ×ˢ K,
            spacetimePhaseMollify φ δ f z.1 z.2 * b z ∂(volume.prod volume) := by
          symm
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro z hz
          by_contra hne
          exact hz (hLeftSupport (Function.mem_support.mpr hne))
    _ = ∫ z in T ×ˢ K', f z * c z ∂(volume.prod volume) := by
      simpa only [c, kernel, ContinuousLinearMap.mul_apply', smul_eq_mul, hConvF, mul_comm] using
        hFiber.2.2
    _ = ∫ z in T ×ˢ K', f z * spacetimePhaseMollify φ δ b z.1 z.2
        ∂(volume.prod volume) := by
      apply setIntegral_congr_fun hRectCompact.measurableSet
      intro z hz
      change f z * c z = _
      rw [hcEq' z]
    _ = ∫ z in I ×ˢ D,
        f z * spacetimePhaseMollify φ δ b z.1 z.2 ∂(volume.prod volume) := by
      calc
        _ = ∫ z, f z * spacetimePhaseMollify φ δ b z.1 z.2 ∂(volume.prod volume) := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro z hz
          by_contra hne
          exact hz (hRightSupport (Function.mem_support.mpr hne))
        _ = ∫ z in I ×ˢ D,
            f z * spacetimePhaseMollify φ δ b z.1 z.2 ∂(volume.prod volume) := by
          symm
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro z hz
          by_contra hne
          exact hz (hRectSub (hRightSupport (Function.mem_support.mpr hne)))

end GKEK.Internal.Cauchy

end
