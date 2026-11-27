/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.KineticOperator
public import GeometricKineticEK.Foundations.MomentumSobolev

/-!
# The pointwise kinetic adjoint identity
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped Laplacian

namespace GKEK.Internal.Cauchy

private theorem gradient_neg_comp {d : ℕ} (f : Pos d → ℝ) (x : Pos d) :
    gradient (fun p => f (-p)) x = -gradient f (-x) := by
  have hfun : (fun p : Pos d => f (-p)) = fun p => f ((-1 : ℝ) • p) := by
    funext p
    simp
  rw [hfun, gradient, gradient, fderiv_comp_smul]
  simp

private theorem phaseSliceContDiff {d : ℕ} (φ : Phase d → ℝ)
    (hφ : ContDiff ℝ 2 φ) (q : Pos d) :
    ContDiff ℝ 2 (fun p : Pos d => φ (Phase.mk q p)) := by
  let L : Pos d →ₗ[ℝ] Phase d :=
    (WithLp.linearEquiv 2 ℝ (Pos d × Pos d)).symm.toLinearMap.comp
      (LinearMap.inr ℝ (Pos d) (Pos d))
  let f : Pos d → Phase d := fun p => Phase.mk q p
  have hmap (p : Pos d) : f p = L p + f 0 := by
    change WithLp.toLp 2 (q, p) =
      WithLp.toLp 2 (0, p) + WithLp.toLp 2 (q, 0)
    rw [← WithLp.toLp_add]
    congr 1
    ext <;> simp
  let A : Pos d →ᵃ[ℝ] Phase d := AffineMap.mk' f L 0 (by
    intro p
    simpa using hmap p)
  have hcont : Continuous (A : Pos d → Phase d) :=
    A.continuous_of_finiteDimensional
  let Ac : Pos d →ᴬ[ℝ] Phase d := ⟨A, hcont⟩
  have hA : ContDiff ℝ 2 (A : Pos d → Phase d) := Ac.contDiff
  simpa [Function.comp_def, A, f] using hφ.comp hA

private theorem laplacian_neg_comp {d : ℕ} (f : Pos d → ℝ) (x : Pos d)
    (hf : ContDiff ℝ 2 f) :
    Δ (fun p => f (-p)) x = Δ f (-x) := by
  let n : Pos d →L[ℝ] Pos d := -ContinuousLinearMap.id ℝ (Pos d)
  have hfun : (fun p : Pos d => f (-p)) = f ∘ n := by
    funext p
    simp [n]
  rw [hfun, InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have hderiv := n.iteratedFDeriv_comp_right hf x (i := 2) (by norm_num)
  dsimp only [Function.comp_apply]
  rw [hderiv]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, n,
    neg_apply, ContinuousLinearMap.id_apply]
  apply Finset.sum_congr rfl
  intro i hi
  have hv : (fun j : Fin 2 =>
      -![(stdOrthonormalBasis ℝ (Pos d)) i, (stdOrthonormalBasis ℝ (Pos d)) i] j) =
      fun j => (-1 : ℝ) • ![(stdOrthonormalBasis ℝ (Pos d)) i,
        (stdOrthonormalBasis ℝ (Pos d)) i] j := by
    funext j
    simp
  rw [hv]
  rw [ContinuousMultilinearMap.map_smul_univ]
  norm_num

/-- The frozen kinetic adjoint is the generator conjugated by momentum reflection (equation
(ca:eq:kinetic-adjoint)). -/
theorem kineticAdjoint {d : ℕ} (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseC2Test φ) :
    ∀ x, GKEK.adjOp U γ ε (fun z => φ z.2) (0, x) =
      GKEK.generator U γ ε (fun z => φ (GKEK.momentumReflection z.2))
        (0, GKEK.momentumReflection x) := by
  have _hsourcePremises : 1 ≤ d ∧ 0 < γ ∧ 0 < ε ∧ LocallyLipschitz U :=
    ⟨hd, hγ, hε, hLip⟩
  intro x
  have hSlice : ContDiff ℝ 2 (fun p : Pos d => φ (Phase.mk x.q p)) := by
    exact phaseSliceContDiff φ hφ.1 x.q
  dsimp only [GKEK.adjOp, GKEK.generator, GKEK.gradQ, GKEK.gradP,
    GKEK.lapP, GKEK.momentumReflection, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk]
  simp only [neg_neg]
  change
    -inner ℝ x.p (gradient (fun q => φ (Phase.mk q x.p)) x.q) +
        inner ℝ (gradient U x.q - γ • x.p)
          (gradient (fun p => φ (Phase.mk x.q p)) x.p) +
        γ * ε * Δ (fun p => φ (Phase.mk x.q p)) x.p =
      inner ℝ (-x.p) (gradient (fun q => φ (Phase.mk q x.p)) x.q) -
        inner ℝ (gradient U x.q + γ • -x.p)
          (gradient (fun p => φ (Phase.mk x.q (-p))) (-x.p)) +
        γ * ε * Δ (fun p => φ (Phase.mk x.q (-p))) (-x.p)
  have hgradP := gradient_neg_comp (f := fun p => φ (Phase.mk x.q p)) (-x.p)
  have hlapP := laplacian_neg_comp (f := fun p => φ (Phase.mk x.q p)) (-x.p) hSlice
  simp only [neg_neg] at hgradP hlapP
  rw [hgradP, hlapP]
  simp only [inner_sub_left, inner_smul_left, inner_add_left, inner_neg_left,
    smul_neg, starRingEnd_apply, inner_neg_right]
  ring

end GKEK.Internal.Cauchy

end
