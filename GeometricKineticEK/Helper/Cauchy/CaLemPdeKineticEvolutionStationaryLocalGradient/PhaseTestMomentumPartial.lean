/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseFDeriv

/-!
# Momentum partials of stationary phase tests
-/

@[expose] public section

open scoped ContDiff

namespace GKEK.Internal.Cauchy

private theorem stationaryLocalGradientTest_phasePartial_eq_fullFDeriv {d : ℕ}
    (f : Phase d → ℝ) (hf : ContDiff ℝ 1 f) (i : Fin d) (x : Phase d) :
    GKEK.phaseMomentumPartial f i x =
      fderiv ℝ f x (Phase.mk 0 (EuclideanSpace.single i 1)) := by
  have hsplit := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
    f hf x 0 (EuclideanSpace.single i 1)
  have hcoord : GKEK.phaseMomentumPartial f i x =
      (GKEK.gradP (fun z => f z.2) (0, x)) i := by
    change fderiv ℝ (fun p : Pos d => f (Phase.mk x.q p)) x.p
        (EuclideanSpace.single i 1) =
      (gradient (fun p : Pos d => f (Phase.mk x.q p)) x.p) i
    have hinner : inner ℝ (EuclideanSpace.single i 1)
        (gradient (fun p : Pos d => f (Phase.mk x.q p)) x.p) =
        fderiv ℝ (fun p : Pos d => f (Phase.mk x.q p)) x.p
          (EuclideanSpace.single i 1) := by
      rw [real_inner_comm]
      exact inner_gradient_left
    calc
      fderiv ℝ (fun p : Pos d => f (Phase.mk x.q p)) x.p
          (EuclideanSpace.single i 1) =
          inner ℝ (EuclideanSpace.single i 1)
            (gradient (fun p : Pos d => f (Phase.mk x.q p)) x.p) := hinner.symm
      _ = (gradient (fun p : Pos d => f (Phase.mk x.q p)) x.p) i := by
        rw [EuclideanSpace.inner_single_left]
        simp
  calc
    GKEK.phaseMomentumPartial f i x =
        (GKEK.gradP (fun z => f z.2) (0, x)) i := hcoord
    _ = inner ℝ (EuclideanSpace.single i 1)
        (GKEK.gradP (fun z => f z.2) (0, x)) := by
          rw [EuclideanSpace.inner_single_left]
          simp
    _ = fderiv ℝ f x (Phase.mk 0 (EuclideanSpace.single i 1)) := by
          have hsplit' := hsplit
          simp only [inner_zero_left, zero_add] at hsplit'
          exact hsplit'.symm

/-- The stationary local gradient step in the proof of Lemma (ca:lem:pde-kinetic-evolution), : each
momentum partial of a smooth compactly supported phase test is again such a test, and its support is
contained in the original test support. -/
theorem stationary_phase_test_momentum_partial {d : ℕ}
    (a : Phase d → ℝ) (ha : IsPhaseTest a) (i : Fin d) :
    IsPhaseTest (phaseMomentumPartial a i) ∧
      tsupport (phaseMomentumPartial a i) ⊆ tsupport a := by
  have hEq : phaseMomentumPartial a i =
      fun x => fderiv ℝ a x (Phase.mk 0 (EuclideanSpace.single i 1)) := by
    funext x
    exact stationaryLocalGradientTest_phasePartial_eq_fullFDeriv a
      (ha.1.of_le (by norm_num)) i x
  constructor
  · constructor
    · rw [hEq]
      exact (ha.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    · rw [hEq]
      exact HasCompactSupport.fderiv_apply ℝ ha.2 _
  · rw [hEq]
    exact tsupport_fderiv_apply_subset ℝ _

end GKEK.Internal.Cauchy
