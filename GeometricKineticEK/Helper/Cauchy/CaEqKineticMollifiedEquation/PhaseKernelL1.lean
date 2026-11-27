/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.PhaseInterior
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.FiberKernelIntegrable

/-!
# Local integrability of a phase-kernel convolution
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace GKEK.Internal.Cauchy

/-- A step in the proof of equation (ca:eq:kinetic-mollified-equation). Convolution by a continuous,
compactly supported phase kernel preserves local integrability on the interior cylinder where its
translates remain in the original domain. -/
theorem locallyIntegrableOn_spacetimePhaseKernel {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (I : Set ℝ) (hI : IsOpen I) (D : Set (Phase d)) (hD : IsOpen D)
    (δ : {δ : ℝ // 0 < δ}) (k : Phase d → ℝ) (hk : Continuous k)
    (hks : tsupport k ⊆ Metric.closedBall 0 δ.1)
    (f : ℝ × Phase d → E)
    (hf : LocallyIntegrableOn f (I ×ˢ D) (volume.prod volume)) :
    LocallyIntegrableOn
      (fun z => ∫ y, k (z.2 - y) • f (z.1, y) ∂volume)
      (I ×ˢ phaseδInterior D δ.1) (volume.prod volume) := by
  classical
  have hInterior := phaseδInterior_geometry D hD δ
  rw [locallyIntegrableOn_iff (hI.prod hInterior.1).isLocallyClosed]
  intro K hKout hK
  let T : Set ℝ := Prod.fst '' K
  let X : Set (Phase d) := Prod.snd '' K
  let X' : Set (Phase d) := X + Metric.closedBall (0 : Phase d) δ.1
  have hTcompact : IsCompact T := hK.image continuous_fst
  have hXcompact : IsCompact X := hK.image continuous_snd
  have hTsub : T ⊆ I := by
    rintro t ⟨z, hz, rfl⟩
    exact (hKout hz).1
  have hXsub : X ⊆ phaseδInterior D δ.1 := by
    rintro x ⟨z, hz, rfl⟩
    exact (hKout hz).2
  have hX'compact : IsCompact X' := by
    dsimp [X']
    exact hXcompact.add (isCompact_closedBall (0 : Phase d) δ.1)
  have hX'sub : X' ⊆ D := by
    dsimp [X']
    exact (hInterior.2.2 X hXcompact hXsub).2
  have hRectSub : T ×ˢ X' ⊆ I ×ˢ D :=
    Set.prod_mono hTsub hX'sub
  have hRectCompact : IsCompact (T ×ˢ X') := hTcompact.prod hX'compact
  have hfRect : IntegrableOn f (T ×ˢ X') (volume.prod volume) :=
    (locallyIntegrableOn_iff (hI.prod hD).isLocallyClosed).mp hf
      (T ×ˢ X') hRectSub hRectCompact
  let kernel : Phase d × Phase d → ℝ := fun p => k (p.1 - p.2)
  have hkernelMeas : Measurable kernel := by
    apply hk.measurable.comp
    exact (measurable_fst.sub measurable_snd)
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : Phase d) δ.1).exists_bound_of_continuousOn hk.continuousOn
  let M : ℝ := max C 0
  have hM : ∀ p, ‖kernel p‖ ≤ M := by
    rintro ⟨x, y⟩
    by_cases hxy : x - y ∈ Metric.closedBall 0 δ.1
    · exact (hC (x - y) hxy).trans (le_max_left _ _)
    · have hkzero : k (x - y) = 0 := by
        by_contra hne
        exact hxy (hks (subset_tsupport k (by simpa [Function.mem_support] using hne)))
      simp [kernel, M, hkzero]
  have hXfinite : volume X < (∞ : ℝ≥0∞) := by
    exact hXcompact.measure_lt_top
  have hFiber :=
    integrable_fiberKernel_on_rectangles (μ := volume) (ν := volume)
      T X X' hXfinite kernel hkernelMeas M hM f hfRect
  have hOutput : Integrable
      (fun z : ℝ × Phase d =>
        ∫ y, kernel (z.2, y) • f (z.1, y) ∂(volume.restrict X'))
      ((volume.restrict T).prod (volume.restrict X)) := by
    simpa [kernel] using hFiber.integral_prod_left
  have hConvEq : ∀ z ∈ T ×ˢ X,
      (∫ y, kernel (z.2, y) • f (z.1, y) ∂(volume.restrict X')) =
        ∫ y, k (z.2 - y) • f (z.1, y) ∂volume := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    change (∫ y in X', k (x - y) • f (t, y) ∂volume) =
      ∫ y, k (x - y) • f (t, y) ∂volume
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hnotball : x - y ∉ Metric.closedBall (0 : Phase d) δ.1 := by
      intro hball
      have hneg : y - x ∈ Metric.closedBall (0 : Phase d) δ.1 := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        simpa [norm_sub_rev] using (Metric.mem_closedBall.mp hball)
      have hyX' : y ∈ X' := by
        apply Set.mem_add.mpr
        refine ⟨x, hx, y - x, hneg, ?_⟩
        abel
      exact hy hyX'
    have hkzero : k (x - y) = 0 := by
      by_contra hne
      exact hnotball (hks (subset_tsupport k (by simpa [Function.mem_support] using hne)))
    simp [hkzero]
  have hConvEqAE :
      (fun z : ℝ × Phase d =>
        ∫ y, kernel (z.2, y) • f (z.1, y) ∂(volume.restrict X')) =ᵐ[
          (volume.restrict T).prod (volume.restrict X)]
        (fun z => ∫ y, k (z.2 - y) • f (z.1, y) ∂volume) := by
    rw [Measure.prod_restrict]
    apply (ae_restrict_iff' (hTcompact.measurableSet.prod hXcompact.measurableSet)).2
    filter_upwards with z hz
    exact hConvEq z hz
  have hConvRect : IntegrableOn
      (fun z : ℝ × Phase d => ∫ y, k (z.2 - y) • f (z.1, y) ∂volume)
      (T ×ˢ X) (volume.prod volume) := by
    change Integrable _ ((volume.prod volume).restrict (T ×ˢ X))
    rw [← Measure.prod_restrict]
    exact hOutput.congr hConvEqAE
  have hKsub : K ⊆ T ×ˢ X := by
    rintro z hz
    exact ⟨⟨z, hz, rfl⟩, ⟨z, hz, rfl⟩⟩
  exact hConvRect.mono_set hKsub

end GKEK.Internal.Cauchy

end
