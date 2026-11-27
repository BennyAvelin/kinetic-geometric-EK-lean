/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Test fields under affine pullback
-/

@[expose] public section

open Set
open scoped ContDiff

namespace GKEK.Internal.Wells

/-- The unit cube rescaling step in the proof of the Bogovskii right inverse on a cube. A finite
linear combination of the source test components, pulled back by an affine isometry and rescaled by
the inverse side length, remains smooth and compactly supported, and its coordinate derivatives obey
the chain rule. -/
theorem bc_bog_affine_pullback_test_component {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : ℓ ≠ 0) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d) (Q : Set (GKEK.Pos d))
    (ψ : Fin d → GKEK.Pos d → ℝ)
    (hψ : ∀ a, ContDiff ℝ ∞ (ψ a) ∧ HasCompactSupport (ψ a) ∧ tsupport (ψ a) ⊆ Q)
    (i : Fin d) :
    let edgeMap : GKEK.Pos d → GKEK.Pos d := fun X => c + E (ℓ • X)
    let ψ₁ : GKEK.Pos d → ℝ := fun X =>
      ℓ⁻¹ * ∑ a : Fin d, (E (EuclideanSpace.single i 1)) a * ψ a (edgeMap X)
    ContDiff ℝ ∞ ψ₁ ∧ HasCompactSupport ψ₁ ∧ tsupport ψ₁ ⊆ edgeMap ⁻¹' Q ∧
      ∀ (j : Fin d) (X : GKEK.Pos d),
        fderiv ℝ ψ₁ X (EuclideanSpace.single j 1) =
          ∑ a : Fin d, (E (EuclideanSpace.single i 1)) a *
            ∑ b : Fin d, fderiv ℝ (ψ a) (edgeMap X) (EuclideanSpace.single b 1) *
              (E (EuclideanSpace.single j 1)) b := by
  let edgeMap : GKEK.Pos d → GKEK.Pos d := fun X => c + E (ℓ • X)
  let ψ₁ : GKEK.Pos d → ℝ := fun X =>
    ℓ⁻¹ * ∑ a : Fin d, (E (EuclideanSpace.single i 1)) a * ψ a (edgeMap X)
  change ContDiff ℝ ∞ ψ₁ ∧ HasCompactSupport ψ₁ ∧
    tsupport ψ₁ ⊆ edgeMap ⁻¹' Q ∧
      ∀ (j : Fin d) (X : GKEK.Pos d),
        fderiv ℝ ψ₁ X (EuclideanSpace.single j 1) =
          ∑ a : Fin d, (E (EuclideanSpace.single i 1)) a *
            ∑ b : Fin d, fderiv ℝ (ψ a) (edgeMap X) (EuclideanSpace.single b 1) *
              (E (EuclideanSpace.single j 1)) b
  let hhomeom : GKEK.Pos d ≃ₜ GKEK.Pos d :=
    (Homeomorph.smulOfNeZero ℓ hℓ).trans E.toHomeomorph |>.trans (Homeomorph.addLeft c)
  have hhomeom_apply (X : GKEK.Pos d) : hhomeom X = edgeMap X := by
    simp [hhomeom, edgeMap, map_smul]
  have hEdge (X : GKEK.Pos d) :
      HasFDerivAt edgeMap (ℓ • E.toContinuousLinearMap) X := by
    have hlin : HasFDerivAt (fun Z : GKEK.Pos d => (ℓ • E.toContinuousLinearMap) Z)
        (ℓ • E.toContinuousLinearMap) X := (ℓ • E.toContinuousLinearMap).hasFDerivAt
    simpa [edgeMap, map_smul] using hlin.const_add c
  have hcomp_smooth (a : Fin d) : ContDiff ℝ ∞ (fun X => ψ a (edgeMap X)) := by
    apply (hψ a).1.comp
    fun_prop
  have hsum_smooth :
      ContDiff ℝ ∞ (fun X => ∑ a : Fin d, (E (EuclideanSpace.single i 1)) a *
        ψ a (edgeMap X)) := by
    apply ContDiff.sum (s := Finset.univ)
    intro a ha
    simpa [smul_eq_mul] using
      (hcomp_smooth a).const_smul ((E (EuclideanSpace.single i 1)) a)
  have hψ₁_smooth : ContDiff ℝ ∞ ψ₁ := by
    simpa [ψ₁, smul_eq_mul] using hsum_smooth.const_smul ℓ⁻¹
  let K : Set (GKEK.Pos d) := ⋃ a : Fin d, tsupport (fun X => ψ a (edgeMap X))
  have hcomp_compact (a : Fin d) : HasCompactSupport (fun X => ψ a (edgeMap X)) := by
    simpa [Function.comp_def, hhomeom_apply] using (hψ a).2.1.comp_homeomorph hhomeom
  have hcomp_tsupport (a : Fin d) :
      tsupport (fun X => ψ a (edgeMap X)) = edgeMap ⁻¹' tsupport (ψ a) := by
    calc
      tsupport (fun X => ψ a (edgeMap X)) = tsupport (ψ a ∘ hhomeom) := by
        congr 1
      _ = hhomeom ⁻¹' tsupport (ψ a) := tsupport_comp_eq_preimage (ψ a) hhomeom
      _ = edgeMap ⁻¹' tsupport (ψ a) := by
        ext X
        simp [hhomeom_apply]
  have hK_compact : IsCompact K := by
    change IsCompact (⋃ a : Fin d, tsupport (fun X => ψ a (edgeMap X)))
    exact isCompact_iUnion fun a => hcomp_compact a
  have hK_subset : K ⊆ edgeMap ⁻¹' Q := by
    intro X hX
    rcases Set.mem_iUnion.mp hX with ⟨a, ha⟩
    rw [hcomp_tsupport a] at ha
    exact (hψ a).2.2 ha
  have hsupport : Function.support ψ₁ ⊆ K := by
    intro X hX
    change ψ₁ X ≠ 0 at hX
    by_contra hXK
    have hterm (a : Fin d) : ψ a (edgeMap X) = 0 := by
      have hnot : X ∉ tsupport (fun Y => ψ a (edgeMap Y)) := by
        intro hmem
        exact hXK (Set.mem_iUnion.mpr ⟨a, hmem⟩)
      by_contra hne
      apply hnot
      exact subset_tsupport (f := fun Y => ψ a (edgeMap Y))
        (show X ∈ Function.support (fun Y => ψ a (edgeMap Y)) from by
        change ψ a (edgeMap X) ≠ 0
        exact hne)
    apply hX
    simp [ψ₁, hterm]
  have htsupport : tsupport ψ₁ ⊆ K := closure_minimal hsupport hK_compact.isClosed
  have hψ₁_compact : HasCompactSupport ψ₁ := by
    change IsCompact (tsupport ψ₁)
    exact hK_compact.of_isClosed_subset (isClosed_tsupport ψ₁) htsupport
  refine ⟨hψ₁_smooth, hψ₁_compact, htsupport.trans hK_subset, ?_⟩
  intro j X
  have hderivEdge : HasFDerivAt edgeMap (ℓ • E.toContinuousLinearMap) X := hEdge X
  have hcomp (a : Fin d) :
      HasFDerivAt (fun Z => ψ a (edgeMap Z))
        ((fderiv ℝ (ψ a) (edgeMap X)).comp (ℓ • E.toContinuousLinearMap)) X := by
    have hdiff : Differentiable ℝ (ψ a) := (hψ a).1.differentiable (by simp)
    simpa only [Function.comp_def] using (hdiff (edgeMap X)).hasFDerivAt.comp X hderivEdge
  have hsum : HasFDerivAt
      (fun Z => ∑ a : Fin d, (E (EuclideanSpace.single i 1)) a * ψ a (edgeMap Z))
      (∑ a : Fin d, (E (EuclideanSpace.single i 1)) a •
        ((fderiv ℝ (ψ a) (edgeMap X)).comp (ℓ • E.toContinuousLinearMap))) X := by
    exact HasFDerivAt.fun_sum (u := Finset.univ)
        (A := fun a Z => (E (EuclideanSpace.single i 1)) a * ψ a (edgeMap Z))
        (A' := fun a => (E (EuclideanSpace.single i 1)) a •
          ((fderiv ℝ (ψ a) (edgeMap X)).comp (ℓ • E.toContinuousLinearMap)))
        (fun a ha => (hcomp a).const_mul ((E (EuclideanSpace.single i 1)) a))
  have hψ₁_deriv : fderiv ℝ ψ₁ X = ℓ⁻¹ •
      ∑ a : Fin d, (E (EuclideanSpace.single i 1)) a •
        ((fderiv ℝ (ψ a) (edgeMap X)).comp (ℓ • E.toContinuousLinearMap)) := by
    simpa [ψ₁, smul_eq_mul] using (hsum.const_mul ℓ⁻¹).fderiv
  have hbasis : E (EuclideanSpace.single j 1) =
      ∑ b : Fin d, (E (EuclideanSpace.single j 1)) b • EuclideanSpace.single b 1 := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (E (EuclideanSpace.single j 1))).symm
  have hexpand (a : Fin d) :
      fderiv ℝ (ψ a) (edgeMap X) (E (EuclideanSpace.single j 1)) =
        ∑ b : Fin d, (E (EuclideanSpace.single j 1)) b *
          fderiv ℝ (ψ a) (edgeMap X) (EuclideanSpace.single b 1) := by
    calc
      _ = (fderiv ℝ (ψ a) (edgeMap X))
          (∑ b : Fin d, (E (EuclideanSpace.single j 1)) b • EuclideanSpace.single b 1) := by
            exact congrArg (fderiv ℝ (ψ a) (edgeMap X)) hbasis
      _ = ∑ b : Fin d, (E (EuclideanSpace.single j 1)) b *
          fderiv ℝ (ψ a) (edgeMap X) (EuclideanSpace.single b 1) := by
            rw [map_sum]
            simp only [map_smul, smul_eq_mul]
  have hcoord :
      (ℓ⁻¹ • ∑ a : Fin d, (E (EuclideanSpace.single i 1)) a •
        ((fderiv ℝ (ψ a) (edgeMap X)).comp (ℓ • E.toContinuousLinearMap)))
          (EuclideanSpace.single j 1) =
        ℓ⁻¹ * ∑ a : Fin d, (E (EuclideanSpace.single i 1)) a *
          (ℓ * fderiv ℝ (ψ a) (edgeMap X) (E (EuclideanSpace.single j 1))) := by
    simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul]
    rfl
  calc
    fderiv ℝ ψ₁ X (EuclideanSpace.single j 1) =
        (ℓ⁻¹ • ∑ a : Fin d, (E (EuclideanSpace.single i 1)) a •
          ((fderiv ℝ (ψ a) (edgeMap X)).comp (ℓ • E.toContinuousLinearMap)))
            (EuclideanSpace.single j 1) := by rw [hψ₁_deriv]
    _ = ℓ⁻¹ * ∑ a : Fin d, (E (EuclideanSpace.single i 1)) a *
        (ℓ * fderiv ℝ (ψ a) (edgeMap X) (E (EuclideanSpace.single j 1))) := hcoord
    _ =
      ∑ a : Fin d, (E (EuclideanSpace.single i 1)) a *
        fderiv ℝ (ψ a) (edgeMap X) (E (EuclideanSpace.single j 1)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a ha
          field_simp [hℓ]
    _ = ∑ a : Fin d, (E (EuclideanSpace.single i 1)) a *
        ∑ b : Fin d, fderiv ℝ (ψ a) (edgeMap X) (EuclideanSpace.single b 1) *
          (E (EuclideanSpace.single j 1)) b := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [hexpand]
            conv_lhs => rw [Finset.mul_sum]
            conv_rhs => rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro b hb
            ring

end GKEK.Internal.Wells
