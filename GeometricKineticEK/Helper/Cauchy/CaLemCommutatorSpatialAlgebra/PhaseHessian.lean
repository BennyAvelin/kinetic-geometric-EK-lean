/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

import TauCeti.Analysis.Calculus.Gradient

/-!
# Momentum Hessian formula for the spatial commutator
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Laplacian

namespace GKEK.Internal.Cauchy

private def phaseMomentumInclusion {d : ℕ} : GKEK.Pos d →L[ℝ] Phase d :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))

private theorem phaseMomentumInclusion_apply {d : ℕ} (p : GKEK.Pos d) :
    phaseMomentumInclusion p = Phase.mk 0 p := by
  simp [phaseMomentumInclusion, Phase.mk]

/-- The momentum Laplacian is the trace of the phase Hessian in the momentum directions (the spatial
algebra step in the proof of Lemma (ca:lem:commutator)). -/
theorem lapP_eq_sum_iteratedFDeriv {d : ℕ} (g : Phase d → ℝ)
    (hg : ContDiff ℝ 2 g) (x : Phase d) :
    GKEK.lapP (fun z => g z.2) (0,x) =
      ∑ i : Fin d, iteratedFDeriv ℝ 2 g x
        ![Phase.mk 0 (EuclideanSpace.single i 1), Phase.mk 0 (EuclideanSpace.single i 1)] := by
  classical
  let s := phaseMomentumInclusion (d := d)
  let c : Phase d := Phase.mk x.q 0
  let gc : Phase d → ℝ := fun z => g (c + z)
  let slice : GKEK.Pos d → ℝ := fun p => gc (s p)
  have hgc : ContDiff ℝ 2 gc := hg.comp (by fun_prop)
  have hslice : (fun p : GKEK.Pos d => g (Phase.mk x.q p)) = slice := by
    funext p
    change g (Phase.mk x.q p) = g (c + s p)
    congr 1
    simp [c, s, phaseMomentumInclusion_apply, Phase.mk, ← WithLp.toLp_add]
  rw [GKEK.lapP, hslice]
  change Δ slice x.p = _
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis slice
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [EuclideanSpace.basisFun_apply]
  change (∑ i : Fin d, iteratedFDeriv ℝ 2 slice x.p
      ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]) = _
  apply Finset.sum_congr rfl
  intro i hi
  have hcomp : iteratedFDeriv ℝ 2 slice x.p
      ![(EuclideanSpace.basisFun (Fin d) ℝ) i, (EuclideanSpace.basisFun (Fin d) ℝ) i] =
      iteratedFDeriv ℝ 2 gc (s x.p)
        ![s ((EuclideanSpace.basisFun (Fin d) ℝ) i),
          s ((EuclideanSpace.basisFun (Fin d) ℝ) i)] := by
    rw [show slice = gc ∘ s from rfl]
    rw [s.iteratedFDeriv_comp_right hgc x.p (i := 2) (by norm_num)]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      EuclideanSpace.basisFun_apply]
    congr 1
    funext j
    fin_cases j <;> rfl
  simp only [EuclideanSpace.basisFun_apply] at hcomp
  rw [hcomp, iteratedFDeriv_comp_add_left]
  congr 2
  simp only [Phase.mk, phaseMomentumInclusion_apply, c, s]
  rw [← WithLp.toLp_add]
  simp only [Prod.mk_add_mk, zero_add, add_zero]
  change WithLp.toLp 2 (WithLp.ofLp x) = x
  exact WithLp.toLp_ofLp 2 x

end GKEK.Internal.Cauchy

end
