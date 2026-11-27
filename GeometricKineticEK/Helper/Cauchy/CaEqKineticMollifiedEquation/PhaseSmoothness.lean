/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.PhaseInterior
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport

/-!
# Smoothness of the phase mollification on the interior domain
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Convolution Pointwise

namespace GKEK.Internal.Cauchy

private theorem phaseSmoothness_phaseMollify_eq_convolution {d : ℕ}
    (φ : Phase d → ℝ) (δ : {δ : ℝ // 0 < δ}) (f : Phase d → ℝ) :
    phaseMollify φ δ f = f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] phaseMollifier φ δ := by
  funext x
  rfl

/-- A step in the proof of equation (ca:eq:kinetic-mollified-equation): phase mollification of a
locally integrable function is smooth on the radius-δ interior of its open domain. -/
theorem phaseMollify_contDiffOn_phaseδInterior {d : ℕ} (D : Set (Phase d)) (hD : IsOpen D)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (w : Phase d → ℝ) (hw : LocallyIntegrableOn w D volume) :
    ContDiffOn ℝ ∞ (phaseMollify φ δ w) (phaseδInterior D δ.1) := by
  have hInterior := phaseδInterior_geometry D hD δ
  apply hInterior.1.contDiffOn_iff.mpr
  intro x hx
  have hBall : IsCompact (Metric.closedBall x δ.1) := isCompact_closedBall x δ.1
  obtain ⟨η, hη, hηD⟩ := hBall.exists_cthickening_subset_open hD hx
  let K : Set (Phase d) :=
    Metric.closedBall x δ.1 + Metric.closedBall (0 : Phase d) (η / 2)
  have hK : IsCompact K := by
    exact (isCompact_closedBall x δ.1).add (isCompact_closedBall (0 : Phase d) (η / 2))
  have hKD : K ⊆ D := by
    rintro y ⟨a, ha, b, hb, rfl⟩
    apply hηD
    have hdist : dist (a + b) a = dist b 0 := by
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    exact Metric.mem_cthickening_of_dist_le (a + b) a η
      (Metric.closedBall x δ.1) ha (by
        calc
          dist (a + b) a = dist b 0 := hdist
          _ ≤ η / 2 := Metric.mem_closedBall.mp hb
          _ ≤ η := by linarith)
  have hwK : IntegrableOn w K volume := hw.integrableOn_compact_subset hKD hK
  let wK : Phase d → ℝ := K.indicator w
  have hwKint : Integrable wK volume :=
    (integrable_indicator_iff hK.measurableSet).2 hwK
  have hkernel := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hwKs : ContDiff ℝ ∞ (phaseMollify φ δ wK) := by
    rw [phaseSmoothness_phaseMollify_eq_convolution]
    exact hkernel.1.2.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
      hwKint.locallyIntegrable hkernel.1.1
  have hreadsInK : ∀ x' ∈ Metric.ball x (η / 2), ∀ y,
      phaseMollifier φ δ (x' - y) ≠ 0 → y ∈ K := by
    intro x' hx' y hkernelNe
    have hkernelBall := hkernel.2.1 (subset_tsupport _ hkernelNe)
    have hdistxy : dist x' y ≤ δ.1 := by
      simpa [dist_eq_norm] using Metric.mem_closedBall.mp hkernelBall
    change y ∈ Metric.closedBall x δ.1 + Metric.closedBall (0 : Phase d) (η / 2)
    refine Set.mem_add.mpr ⟨y - (x' - x), ?_, x' - x, ?_, ?_⟩
    · rw [Metric.mem_closedBall]
      calc
        dist (y - (x' - x)) x = dist y x' := by
          rw [dist_eq_norm, dist_eq_norm]
          congr 1
          abel
        _ = dist x' y := dist_comm _ _
        _ ≤ δ.1 := hdistxy
    · rw [Metric.mem_closedBall]
      simpa [dist_eq_norm] using (Metric.mem_ball.mp hx').le
    · abel
  have hlocalEq : ∀ x' ∈ Metric.ball x (η / 2),
      phaseMollify φ δ w x' = phaseMollify φ δ wK x' := by
    intro x' hx'
    unfold phaseMollify
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : y ∈ K
    · simp [wK, hy]
    · have hkernelZero : phaseMollifier φ δ (x' - y) = 0 := by
        by_contra hne
        exact hy (hreadsInK x' hx' y hne)
      simp [wK, hy, hkernelZero]
  have hnear : phaseMollify φ δ w =ᶠ[𝓝 x] phaseMollify φ δ wK := by
    filter_upwards [Metric.ball_mem_nhds x (half_pos hη)] with x' hx'
    exact hlocalEq x' hx'
  exact hwKs.contDiffAt.congr_of_eventuallyEq hnear

end GKEK.Internal.Cauchy

end
