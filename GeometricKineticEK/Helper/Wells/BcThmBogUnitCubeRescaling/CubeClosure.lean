/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.BcThmBogUnitCubeRescaling.ClosurePullback
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Closure of the Bogovskii field under cube rescaling
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace GKEK.Internal.Wells

private theorem bcBogClosure_symm_coord {d : ℕ}
    (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d) (i : Fin d) (v : GKEK.Pos d) :
    (E.symm v) i = ∑ a : Fin d, (E (EuclideanSpace.single i 1)) a * v a := by
  calc
    (E.symm v) i = ⟪EuclideanSpace.single i (1 : ℝ), E.symm v⟫_ℝ := by
      rw [EuclideanSpace.inner_single_left]
      simp
    _ = ⟪E (EuclideanSpace.single i (1 : ℝ)), v⟫_ℝ := by
      rw [← E.inner_map_map (EuclideanSpace.single i (1 : ℝ)) (E.symm v)]
      simp
    _ = ∑ a : Fin d, (E (EuclideanSpace.single i 1)) a * v a := by
      simp [PiLp.inner_apply, mul_comm]

private theorem bcBogClosure_E_coeff_orthogonal {d : ℕ}
    (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d) (a b : Fin d) :
    ∑ i : Fin d, (E (EuclideanSpace.single i 1)) a *
      (E (EuclideanSpace.single i 1)) b = if a = b then 1 else 0 := by
  have hcoord (i : Fin d) (a : Fin d) :
      (E.symm (EuclideanSpace.single a (1 : ℝ))) i =
        (E (EuclideanSpace.single i (1 : ℝ))) a := by
    rw [bcBogClosure_symm_coord]
    simp [EuclideanSpace.single]
  have hinner :
      ⟪E.symm (EuclideanSpace.single a (1 : ℝ)),
        E.symm (EuclideanSpace.single b 1)⟫_ℝ =
      ∑ i : Fin d, (E.symm (EuclideanSpace.single a 1)) i *
        (E.symm (EuclideanSpace.single b 1)) i := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply', starRingEnd_apply, star_trivial]
  calc
    _ = ∑ i : Fin d, (E.symm (EuclideanSpace.single a 1)) i *
          (E.symm (EuclideanSpace.single b 1)) i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hcoord, hcoord]
    _ = ⟪E.symm (EuclideanSpace.single a 1),
          E.symm (EuclideanSpace.single b 1)⟫_ℝ := hinner.symm
    _ = ⟪EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single b 1⟫_ℝ := by
      rw [E.symm.inner_map_map]
    _ = if a = b then 1 else 0 := by
      simp [EuclideanSpace.inner_single_left]

private theorem bcBogClosure_DW_recover {d : ℕ}
    (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d) (D : Fin d → Fin d → ℝ)
    (a b : Fin d) :
    D a b = ∑ i : Fin d, (E (EuclideanSpace.single i 1)) a *
      ∑ j : Fin d,
        (∑ a' : Fin d, (E (EuclideanSpace.single i 1)) a' *
          ∑ b' : Fin d, D a' b' * (E (EuclideanSpace.single j 1)) b') *
          (E (EuclideanSpace.single j 1)) b := by
  let M : Matrix (Fin d) (Fin d) ℝ :=
    fun a i => (E (EuclideanSpace.single i 1)) a
  let Dm : Matrix (Fin d) (Fin d) ℝ := fun a b => D a b
  let D₁ : Matrix (Fin d) (Fin d) ℝ := Matrix.transpose M * (Dm * M)
  have hMMt : M * Matrix.transpose M = 1 := by
    ext a b
    change (∑ i : Fin d, (E (EuclideanSpace.single i 1)) a *
      (E (EuclideanSpace.single i 1)) b) = _
    simpa [Matrix.one_apply] using bcBogClosure_E_coeff_orthogonal E a b
  have hD₁ (i j : Fin d) :
      D₁ i j = ∑ a : Fin d, (E (EuclideanSpace.single i 1)) a *
        ∑ b : Fin d, D a b * (E (EuclideanSpace.single j 1)) b := by
    change (∑ a : Fin d, M a i * ∑ b : Fin d, Dm a b * M b j) = _
    simp [M, Dm]
  have hconj : M * D₁ * Matrix.transpose M = fun a b => D a b := by
    change M * D₁ * Matrix.transpose M = Dm
    calc
      _ = (M * Matrix.transpose M) * Dm * (M * Matrix.transpose M) := by
        simp [D₁, Matrix.mul_assoc]
      _ = Dm := by rw [hMMt]; simp
  have hentry := congrArg (fun N : Matrix (Fin d) (Fin d) ℝ => N a b) hconj
  calc
    D a b = (M * D₁ * Matrix.transpose M) a b := by
      simpa [Dm] using hentry.symm
    _ = ∑ i : Fin d, (E (EuclideanSpace.single i 1)) a *
        ∑ j : Fin d, D₁ i j * (E (EuclideanSpace.single j 1)) b := by
      change ∑ j : Fin d, (∑ i : Fin d, M a i * D₁ i j) * M b j = _
      calc
        _ = ∑ j : Fin d, ∑ i : Fin d, (M a i * D₁ i j) * M b j := by
          apply Finset.sum_congr rfl
          intro j hj
          exact Finset.sum_mul Finset.univ _ _
        _ = ∑ i : Fin d, ∑ j : Fin d, (M a i * D₁ i j) * M b j := by
          exact Finset.sum_comm
        _ = ∑ i : Fin d, M a i * ∑ j : Fin d, D₁ i j * M b j := by
          apply Finset.sum_congr rfl
          intro i hi
          calc
            _ = ∑ j : Fin d, M a i * (D₁ i j * M b j) := by
              apply Finset.sum_congr rfl
              intro j hj
              ring
            _ = M a i * ∑ j : Fin d, D₁ i j * M b j := by
              rw [← Finset.mul_sum]
        _ = _ := by simp [M]
    _ = _ := by simp only [hD₁]

private theorem bcBogClosure_edgeMap_mem_cube {d : ℕ} (c : GKEK.Pos d)
    (ℓ : ℝ) (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (X : GKEK.Pos d) :
    (c + E (ℓ • X)) ∈ {x | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2} ↔
      X ∈ {x | ∀ i : Fin d, |x i| < 1 / 2} := by
  have hsymm : E.symm ((c + E (ℓ • X)) - c) = ℓ • X := by
    simp [map_smul]
  simp only [Set.mem_ofPred_eq]
  rw [hsymm]
  change (∀ i : Fin d, |ℓ * X.ofLp i| < ℓ / 2) ↔
    ∀ i : Fin d, |X i| < 1 / 2
  constructor
  · intro h i
    have hi := h i
    rw [abs_mul, abs_of_pos hℓ] at hi
    have hmul : ℓ * |X i| < ℓ * (1 / 2 : ℝ) := by
      simpa [div_eq_mul_inv] using hi
    exact (mul_lt_mul_iff_of_pos_left hℓ).mp hmul
  · intro h i
    have hi := h i
    have hmul : ℓ * |X i| < ℓ * (1 / 2 : ℝ) :=
      (mul_lt_mul_iff_of_pos_left hℓ).mpr hi
    simpa [abs_mul, abs_of_pos hℓ, div_eq_mul_inv] using hmul

/-- The unit cube rescaling step in the proof of the Bogovskii right inverse on a cube transports
the `HasH01Closure` condition between a cube and its unit-cube edge coordinates. -/
theorem bc_bog_hasH01Closure_unit_cube_rescale {d : ℕ} (c : GKEK.Pos d)
    (ℓ : ℝ) (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (W : GKEK.Pos d → GKEK.Pos d) (DW : Fin d → Fin d → GKEK.Pos d → ℝ) :
    let Q : Set (GKEK.Pos d) :=
      {x | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2}
    let Q₁ : Set (GKEK.Pos d) := {x | ∀ i : Fin d, |x i| < 1 / 2}
    let edgeMap : GKEK.Pos d → GKEK.Pos d := fun X => c + E (ℓ • X)
    let W₁ : GKEK.Pos d → GKEK.Pos d :=
      fun X => ℓ⁻¹ • E.symm (W (edgeMap X))
    let DW₁ : Fin d → Fin d → GKEK.Pos d → ℝ := fun i j X =>
      ∑ a : Fin d, (E (EuclideanSpace.single i 1)) a *
        ∑ b : Fin d, DW a b (edgeMap X) * (E (EuclideanSpace.single j 1)) b
    GKEK.Internal.Wells.HasH01Closure Q W DW ↔
      GKEK.Internal.Wells.HasH01Closure Q₁ W₁ DW₁ := by
  let Q : Set (GKEK.Pos d) :=
    {x | ∀ i : Fin d, |(E.symm (x - c)) i| < ℓ / 2}
  let Q₁ : Set (GKEK.Pos d) := {x | ∀ i : Fin d, |x i| < 1 / 2}
  let edgeMap : GKEK.Pos d → GKEK.Pos d := fun X => c + E (ℓ • X)
  let W₁ : GKEK.Pos d → GKEK.Pos d :=
    fun X => ℓ⁻¹ • E.symm (W (edgeMap X))
  let DW₁ : Fin d → Fin d → GKEK.Pos d → ℝ := fun i j X =>
    ∑ a : Fin d, (E (EuclideanSpace.single i 1)) a *
      ∑ b : Fin d, DW a b (edgeMap X) * (E (EuclideanSpace.single j 1)) b
  change GKEK.Internal.Wells.HasH01Closure Q W DW ↔
    GKEK.Internal.Wells.HasH01Closure Q₁ W₁ DW₁
  have hpre : edgeMap ⁻¹' Q = Q₁ := by
    ext X
    change edgeMap X ∈ Q ↔ X ∈ Q₁
    exact bcBogClosure_edgeMap_mem_cube c ℓ hℓ E X
  constructor
  · intro hW
    have hpull :=
      bc_bog_hasH01Closure_affine_pullback c ℓ hℓ E Q W DW hW
    change GKEK.Internal.Wells.HasH01Closure (edgeMap ⁻¹' Q) W₁ DW₁ at hpull
    rw [hpre] at hpull
    exact hpull
  · intro hW₁
    let cInv : GKEK.Pos d := -(ℓ⁻¹ • E.symm c)
    let edgeMapInv : GKEK.Pos d → GKEK.Pos d :=
      fun x => cInv + E.symm (ℓ⁻¹ • x)
    have hinvMap (x : GKEK.Pos d) :
        edgeMapInv x = ℓ⁻¹ • E.symm (x - c) := by
      simp only [edgeMapInv, cInv, map_smul, map_sub]
      rw [smul_sub]
      abel
    have hcomp (x : GKEK.Pos d) : edgeMap (edgeMapInv x) = x := by
      rw [hinvMap]
      calc
        c + E (ℓ • (ℓ⁻¹ • E.symm (x - c))) =
            c + (ℓ * ℓ⁻¹) • E (E.symm (x - c)) := by rw [smul_smul, map_smul]
        _ = c + (x - c) := by rw [mul_inv_cancel₀ hℓ.ne', one_smul, E.apply_symm_apply]
        _ = x := by abel
    have hpreInv : edgeMapInv ⁻¹' Q₁ = Q := by
      ext x
      change edgeMapInv x ∈ Q₁ ↔ x ∈ Q
      have hmem := bcBogClosure_edgeMap_mem_cube c ℓ hℓ E (edgeMapInv x)
      change edgeMap (edgeMapInv x) ∈ Q ↔ edgeMapInv x ∈ Q₁ at hmem
      rw [hcomp] at hmem
      exact hmem.symm
    have hWback (x : GKEK.Pos d) :
        (ℓ⁻¹)⁻¹ • E (W₁ (edgeMapInv x)) = W x := by
      change (ℓ⁻¹)⁻¹ • E
        (ℓ⁻¹ • E.symm (W (edgeMap (edgeMapInv x)))) = W x
      rw [hcomp]
      simp [map_smul, smul_smul, hℓ.ne']
    have hDWback (i j : Fin d) (x : GKEK.Pos d) :
        (∑ a : Fin d, (E.symm (EuclideanSpace.single i 1)) a *
          ∑ b : Fin d, DW₁ a b (edgeMapInv x) *
            (E.symm (EuclideanSpace.single j 1)) b) = DW i j x := by
      simp only [DW₁]
      rw [hcomp]
      have hcoeff (p q : Fin d) :
          (E.symm (EuclideanSpace.single p 1)) q =
            (E (EuclideanSpace.single q 1)) p := by
        rw [bcBogClosure_symm_coord]
        simp [EuclideanSpace.single]
      simpa only [hcoeff] using
        (bcBogClosure_DW_recover E (fun a b => DW a b x) i j).symm
    have hpull := bc_bog_hasH01Closure_affine_pullback cInv ℓ⁻¹
      (inv_pos.mpr hℓ) E.symm Q₁ W₁ DW₁ hW₁
    simp only [LinearIsometryEquiv.symm_symm] at hpull
    change GKEK.Internal.Wells.HasH01Closure (edgeMapInv ⁻¹' Q₁)
      (fun x => (ℓ⁻¹)⁻¹ • E (W₁ (edgeMapInv x)))
      (fun i j x => ∑ a : Fin d, (E.symm (EuclideanSpace.single i 1)) a *
        ∑ b : Fin d, DW₁ a b (edgeMapInv x) *
          (E.symm (EuclideanSpace.single j 1)) b) at hpull
    rw [hpreInv] at hpull
    simpa only [hWback, hDWback] using hpull

end GKEK.Internal.Wells
