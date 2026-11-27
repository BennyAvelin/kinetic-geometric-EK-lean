/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Time derivatives commute with phase mollification
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace GKEK.Internal.Cauchy

/-- The time derivative commutes with spatial phase mollification (a step in the proof of equation
(ca:eq:kinetic-mollified-equation)). -/
theorem dT_spacetimePhaseMollify_test {d : ℕ} (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (a : ℝ × Phase d → ℝ) (ha : ContDiff ℝ 1 a) (z : ℝ × Phase d) :
    GKEK.dT (fun y => spacetimePhaseMollify φ δ a y.1 y.2) z =
      spacetimePhaseMollify φ δ (GKEK.dT a) z.1 z.2 := by
  change deriv (fun t =>
    ∫ y, a (t, y) * phaseMollifier φ δ (z.2 - y) ∂volume) z.1 =
      ∫ y, GKEK.dT a (z.1, y) * phaseMollifier φ δ (z.2 - y) ∂volume
  let s : Set (Phase d) := Metric.closedBall z.2 δ.1
  let k : Phase d → ℝ := phaseMollifier φ δ
  let F : ℝ → Phase d → ℝ := fun t y => a (t, y) * k (z.2 - y)
  have hKernel := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hkCD : ContDiff ℝ 1 k := by
    exact hKernel.1.1.of_le (by norm_num)
  have hksupport : tsupport k ⊆ Metric.closedBall 0 δ.1 := by
    exact hKernel.2.1
  have hkzero (y : Phase d) (hy : y ∉ s) : k (z.2 - y) = 0 := by
    by_contra hne
    have hball : z.2 - y ∈ Metric.closedBall 0 δ.1 :=
      hksupport (subset_tsupport _ (by simpa [Function.mem_support] using hne))
    have hnorm : ‖z.2 - y‖ ≤ δ.1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hball
    have hdist : dist y z.2 ≤ δ.1 := by
      rw [dist_eq_norm]
      simpa [norm_sub_rev] using hnorm
    exact hy (Metric.mem_closedBall.mpr hdist)
  have hFzero (t : ℝ) (y : Phase d) (hy : y ∉ s) : F t y = 0 := by
    simp [F, hkzero y hy]
  have hFglobal : ContDiff ℝ 1 F.uncurry := by
    change ContDiff ℝ 1 (fun p : ℝ × Phase d => a (p.1, p.2) * k (z.2 - p.2))
    exact ha.mul (hkCD.comp (by fun_prop))
  have hFOn : ContDiffOn ℝ 1 F.uncurry (Set.univ ×ˢ s) :=
    hFglobal.contDiffOn.mono (subset_univ _)
  have hsCompact : IsCompact s := by
    exact isCompact_closedBall z.2 δ.1
  have hsFinite : volume s ≠ ⊤ := ne_of_lt hsCompact.measure_lt_top
  have hIntDeriv := hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (f := F) (x₀ := z.1) (u := Set.univ) (k := s) (s := s)
    Filter.univ_mem hsCompact hsFinite (by intro y hy; exact hy) hFOn
  have hFderivJoint : ContinuousOn
      (fun p : ℝ × Phase d => fderiv ℝ (fun t => F t p.2) p.1) (Set.univ ×ˢ s) := by
    exact (hFOn.fderiv_left isOpen_univ (n := 0)).continuousOn
  have hFderivCont : ContinuousOn
      (fun y : Phase d => fderiv ℝ (fun t => F t y) z.1) s := by
    apply hFderivJoint.comp
      ((continuous_const : Continuous fun _ : Phase d => z.1).prodMk continuous_id).continuousOn
    intro y hy
    exact ⟨mem_univ _, hy⟩
  have hFderivInt : Integrable
      (fun y : Phase d => fderiv ℝ (fun t => F t y) z.1) (volume.restrict s) := by
    exact hFderivCont.integrableOn_compact hsCompact
  have htimeDiff (y : Phase d) : DifferentiableAt ℝ (fun t : ℝ => a (t, y)) z.1 := by
    change DifferentiableAt ℝ (a ∘ fun t : ℝ => (t, y)) z.1
    exact ((ha.differentiable (by norm_num)) (z.1, y)).comp z.1 (by fun_prop)
  have hpoint (y : Phase d) :
      (fderiv ℝ (fun t => F t y) z.1) 1 =
        GKEK.dT a (z.1, y) * k (z.2 - y) := by
    rw [fderiv_apply_one_eq_deriv]
    change deriv (fun t => a (t, y) * k (z.2 - y)) z.1 = _
    rw [deriv_mul_const (htimeDiff y)]
    rfl
  have hfullEq : (fun t => ∫ y, F t y ∂volume) =
      (fun t => ∫ y in s, F t y ∂volume) := by
    funext t
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (hFzero t)).symm
  calc
    deriv (fun t => ∫ y, a (t, y) * k (z.2 - y) ∂volume) z.1 =
        deriv (fun t => ∫ y in s, F t y ∂volume) z.1 := by
          rw [← hfullEq]
    _ = (∫ y in s, fderiv ℝ (fun t => F t y) z.1 ∂volume) 1 :=
          hIntDeriv.hasDerivAt.deriv
    _ = ∫ y in s, (fderiv ℝ (fun t => F t y) z.1) 1 ∂volume := by
          change (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
            (∫ y in s, fderiv ℝ (fun t => F t y) z.1 ∂volume) = _
          rw [← (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).integral_comp_comm hFderivInt]
          rfl
    _ = ∫ y in s, GKEK.dT a (z.1, y) * k (z.2 - y) ∂volume := by
          apply setIntegral_congr_fun hsCompact.measurableSet
          intro y hy
          exact hpoint y
    _ = ∫ y, GKEK.dT a (z.1, y) * k (z.2 - y) ∂volume :=
          setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
            simp [hkzero y hy])

end GKEK.Internal.Cauchy
