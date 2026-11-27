/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqThermalRescaled.WeakDivergence

/-!
# Weak momentum diffusion for compactly supported smooth tests
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Laplacian

namespace GKEK.Internal.Wells

private theorem thermal_weak_diffusion_gradient_coord {d : ℕ}
    (f : GKEK.Pos d → ℝ) (x : GKEK.Pos d) (i : Fin d) :
    fderiv ℝ f x (EuclideanSpace.single i 1) = gradient f x i := by
  calc
    fderiv ℝ f x (EuclideanSpace.single i 1) =
        inner ℝ (gradient f x) (EuclideanSpace.single i 1) :=
      (inner_gradient_left (f := f) (x := x)
        (y := EuclideanSpace.single i (1 : ℝ))).symm
    _ = gradient f x i := by
      rw [EuclideanSpace.inner_single_right]
      simp

private theorem thermal_weak_diffusion_laplacian_eq_divergence {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (z : ℝ × GKEK.Phase d) :
    GKEK.lapP φ z =
      ∑ i : Fin d,
        GKEK.spacetimeMomentumPartial (fun y => GKEK.gradP φ y i) i z := by
  let f : GKEK.Pos d → ℝ :=
    fun p => φ (z.1, GKEK.Phase.mk z.2.q p)
  have hphase : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
    change ContDiff ℝ ∞ (fun p : GKEK.Pos d => WithLp.toLp 2 (z.2.q, p))
    exact (WithLp.contDiff_toLp (𝕜 := ℝ) (n := ∞)).comp
      (contDiff_const.prodMk contDiff_id)
  have hslice : ContDiff ℝ ∞
      (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) :=
    contDiff_const.prodMk hphase
  have hf : ContDiff ℝ ∞ f := hφ.comp hslice
  have hlap : Laplacian.laplacian f z.2.p =
      ∑ i : Fin d, fderiv ℝ (fun y : GKEK.Pos d =>
        fderiv ℝ f y (EuclideanSpace.single i 1)) z.2.p
          (EuclideanSpace.single i 1) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      f (EuclideanSpace.basisFun (Fin d) ℝ)]
    simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
    apply Finset.sum_congr rfl
    intro i hi
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) z.2.p :=
      (contDiff_infty_iff_fderiv.mp hf).2.differentiable (by simp) z.2.p
    have hconst : DifferentiableAt ℝ
        (fun _ : GKEK.Pos d => EuclideanSpace.single i (1 : ℝ)) z.2.p :=
      differentiableAt_const _
    rw [fderiv_clm_apply hfd hconst]
    simp
  have hterm (i : Fin d) :
      GKEK.spacetimeMomentumPartial (fun y => GKEK.gradP φ y i) i z =
        fderiv ℝ (fun y : GKEK.Pos d =>
          fderiv ℝ f y (EuclideanSpace.single i 1)) z.2.p
            (EuclideanSpace.single i 1) := by
    have hcoord : (fun p : GKEK.Pos d =>
        GKEK.gradP φ (z.1, GKEK.Phase.mk z.2.q p) i) =
        fun p => fderiv ℝ f p (EuclideanSpace.single i 1) := by
      funext p
      exact (thermal_weak_diffusion_gradient_coord f p i).symm
    change fderiv ℝ
      (fun p : GKEK.Pos d => GKEK.gradP φ
        (z.1, GKEK.Phase.mk z.2.q p) i) z.2.p (EuclideanSpace.single i 1) = _
    rw [hcoord]
  change Laplacian.laplacian f z.2.p = _
  rw [hlap]
  apply Finset.sum_congr rfl
  intro i hi
  exact (hterm i).symm

/-- **A step in the proof of equation (eq:thermal-rescaled)**. The weak momentum-gradient identity
pairs the Laplacian of a smooth compact test with the negative momentum-gradient pairing. -/
theorem thermal_weak_momentum_diffusion {d : ℕ}
    (O : Set (ℝ × GKEK.Phase d)) (u : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn O u G)
    (φ : ℝ × GKEK.Phase d → ℝ)
    (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) (hφO : tsupport φ ⊆ O) :
    (∫ z in O, u z * GKEK.lapP φ z ∂volume) =
      -(∫ z in O, inner ℝ (G z) (GKEK.gradP φ z) ∂volume) := by
  have hderiv := thermal_test_derivatives φ hφ.1
  have hF_smooth : ContDiff ℝ ∞ (GKEK.gradP φ) := hderiv.2.2.1.1
  have hF_support : tsupport (GKEK.gradP φ) ⊆ tsupport φ := hderiv.2.2.1.2
  have hφ_tsupport_compact : IsCompact (tsupport φ) := by
    simpa [HasCompactSupport] using hφ.2
  have hF_compact : HasCompactSupport (GKEK.gradP φ) := by
    apply HasCompactSupport.of_support_subset_isCompact hφ_tsupport_compact
    exact (subset_tsupport _).trans hF_support
  have hFO : tsupport (GKEK.gradP φ) ⊆ O := hF_support.trans hφO
  have hdiv := thermal_weak_momentum_divergence O u G hweak
    (GKEK.gradP φ) hF_smooth hF_compact hFO
  have hintegrand : (fun z => u z * GKEK.lapP φ z) =
      fun z => u z * ∑ i : Fin d,
        GKEK.spacetimeMomentumPartial (fun y => GKEK.gradP φ y i) i z := by
    funext z
    rw [thermal_weak_diffusion_laplacian_eq_divergence φ hφ.1 z]
  rw [hintegrand]
  exact hdiv

end GKEK.Internal.Wells

end
