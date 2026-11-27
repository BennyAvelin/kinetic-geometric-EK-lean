/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
public import GeometricKineticEK.Helper.Wells.BcThmBogUnitCubeRescaling.AffineL2Pullback
public import GeometricKineticEK.Helper.Wells.BcThmBogUnitCubeRescaling.TestComponent
public import GeometricKineticEK.Helper.Wells.BcThmBogUnitCubeRescaling.WeightedSum
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Affine pullback of the `H₀¹` closure condition
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology InnerProductSpace
open scoped ENNReal

namespace GKEK.Internal.Wells

private theorem bcBogClosure_symm_coord {d : ℕ} (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (i : Fin d) (v : GKEK.Pos d) :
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

private theorem bcBog_tendsto_eLpNorm_affine_comp {d : ℕ}
    (c : GKEK.Pos d) (ℓ : ℝ) (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d)
    (Q : Set (GKEK.Pos d)) (f : ℕ → GKEK.Pos d → ℝ)
    (hf : Tendsto (fun n => eLpNorm (f n) 2 (volume.restrict Q)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (fun X => f n (c + E (ℓ • X))) 2
      (volume.restrict ((fun X => c + E (ℓ • X)) ⁻¹' Q))) atTop (𝓝 0) := by
  let C : ℝ≥0∞ := ((ENNReal.ofReal (ℓ ^ d))⁻¹) ^ (1 / 2 : ℝ)
  have hbase0 : ENNReal.ofReal (ℓ ^ d) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hℓ _)
  have hbaseTop : ENNReal.ofReal (ℓ ^ d) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hinv0 : (ENNReal.ofReal (ℓ ^ d))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hbaseTop
  have hinvTop : (ENNReal.ofReal (ℓ ^ d))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hbase0
  have hCTop : C ≠ ⊤ := by
    exact ENNReal.rpow_ne_top_of_ne_zero hinv0 hinvTop
  have hmul : Tendsto (fun n => C * eLpNorm (f n) 2 (volume.restrict Q)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hf (Or.inr hCTop)
  have hseq : (fun n => eLpNorm
      (fun X => f n (c + E (ℓ • X))) 2
        (volume.restrict ((fun X => c + E (ℓ • X)) ⁻¹' Q))) =
      fun n => C * eLpNorm (f n) 2 (volume.restrict Q) := by
    funext n
    simpa [C, Function.comp_def] using
      (bc_bog_eLpNorm_affine_pullback c ℓ hℓ E Q (f n))
  rw [hseq]
  exact hmul

/-- The unit cube rescaling step in the proof of the Bogovskii right inverse on a cube transports
the compactly supported smooth approximation definition of `HasH01Closure` through an affine
isometry and positive dilation. -/
theorem bc_bog_hasH01Closure_affine_pullback {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (E : GKEK.Pos d ≃ₗᵢ[ℝ] GKEK.Pos d) (Q : Set (GKEK.Pos d))
    (W : GKEK.Pos d → GKEK.Pos d) (DW : Fin d → Fin d → GKEK.Pos d → ℝ)
    (hW : GKEK.Internal.Wells.HasH01Closure Q W DW) :
    let edgeMap : GKEK.Pos d → GKEK.Pos d := fun X => c + E (ℓ • X)
    let W₁ : GKEK.Pos d → GKEK.Pos d := fun X => ℓ⁻¹ • E.symm (W (edgeMap X))
    let DW₁ : Fin d → Fin d → GKEK.Pos d → ℝ := fun i j X =>
      ∑ a : Fin d, (E (EuclideanSpace.single i 1)) a *
        ∑ b : Fin d, DW a b (edgeMap X) * (E (EuclideanSpace.single j 1)) b
    GKEK.Internal.Wells.HasH01Closure (edgeMap ⁻¹' Q) W₁ DW₁ := by
  let edgeMap : GKEK.Pos d → GKEK.Pos d := fun X => c + E (ℓ • X)
  let W₁ : GKEK.Pos d → GKEK.Pos d := fun X => ℓ⁻¹ • E.symm (W (edgeMap X))
  let DW₁ : Fin d → Fin d → GKEK.Pos d → ℝ := fun i j X =>
    ∑ a : Fin d, (E (EuclideanSpace.single i 1)) a *
      ∑ b : Fin d, DW a b (edgeMap X) * (E (EuclideanSpace.single j 1)) b
  change GKEK.Internal.Wells.HasH01Closure (edgeMap ⁻¹' Q) W₁ DW₁
  unfold GKEK.Internal.Wells.HasH01Closure at hW ⊢
  rcases hW with ⟨ψ, hψ, hval, hder⟩
  let ψ₁ : ℕ → Fin d → GKEK.Pos d → ℝ := fun n i X =>
    ℓ⁻¹ * ∑ a : Fin d, (E (EuclideanSpace.single i 1)) a * ψ n a (edgeMap X)
  refine ⟨ψ₁, ?_, ?_, ?_⟩
  · intro n i
    have htest := bc_bog_affine_pullback_test_component c ℓ hℓ.ne' E Q (ψ n)
      (fun a => hψ n a) i
    exact ⟨htest.1, htest.2.1, htest.2.2.1⟩
  · intro i
    let coeff : Fin d → ℝ := fun a => ℓ⁻¹ * (E (EuclideanSpace.single i 1)) a
    let err : ℕ → Fin d → GKEK.Pos d → ℝ := fun n a X => ψ n a X - W X a
    have herr (a : Fin d) : Tendsto
        (fun n => eLpNorm (fun X => err n a (edgeMap X)) 2
          (volume.restrict (edgeMap ⁻¹' Q))) atTop (𝓝 0) := by
      exact bcBog_tendsto_eLpNorm_affine_comp c ℓ hℓ E Q
        (fun n X => err n a X) (hval a)
    have hsum := bc_bog_tendsto_eLpNorm_weighted_sum
      (μ := volume.restrict (edgeMap ⁻¹' Q)) (a := coeff)
      (f := fun n a X => err n a (edgeMap X)) herr
    have hseq : (fun n => eLpNorm (fun X => ψ₁ n i X - W₁ X i) 2
        (volume.restrict (edgeMap ⁻¹' Q))) =
        fun n => eLpNorm (fun X => ∑ a : Fin d, coeff a * err n a (edgeMap X)) 2
          (volume.restrict (edgeMap ⁻¹' Q)) := by
      funext n
      congr 1
      funext X
      calc
        ψ₁ n i X - W₁ X i =
            ℓ⁻¹ * ∑ a : Fin d, (E (EuclideanSpace.single i 1)) a * ψ n a (edgeMap X) -
              ℓ⁻¹ * ∑ a : Fin d, (E (EuclideanSpace.single i 1)) a * W (edgeMap X) a := by
                simp [ψ₁, W₁, bcBogClosure_symm_coord, Finset.mul_sum]
        _ = ∑ a : Fin d, coeff a * err n a (edgeMap X) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro a ha
              dsimp [coeff, err]
              ring
    rw [hseq]
    exact hsum
  · intro i j
    let coeffI : Fin d → ℝ := fun a => (E (EuclideanSpace.single i 1)) a
    let coeffJ : Fin d → ℝ := fun b => (E (EuclideanSpace.single j 1)) b
    let err : ℕ → Fin d → Fin d → GKEK.Pos d → ℝ := fun n a b X =>
      fderiv ℝ (ψ n a) X (EuclideanSpace.single b 1) - DW a b X
    have herr (a : Fin d) (b : Fin d) : Tendsto
        (fun n => eLpNorm (fun X => err n a b (edgeMap X)) 2
          (volume.restrict (edgeMap ⁻¹' Q))) atTop (𝓝 0) := by
      exact bcBog_tendsto_eLpNorm_affine_comp c ℓ hℓ E Q
        (fun n X => err n a b X) (hder a b)
    have hinner (a : Fin d) : Tendsto
        (fun n => eLpNorm
          (fun X => ∑ b : Fin d, coeffJ b * err n a b (edgeMap X)) 2
          (volume.restrict (edgeMap ⁻¹' Q))) atTop (𝓝 0) := by
      exact bc_bog_tendsto_eLpNorm_weighted_sum
        (μ := volume.restrict (edgeMap ⁻¹' Q)) (a := coeffJ)
        (f := fun n b X => err n a b (edgeMap X)) (fun b => herr a b)
    have hsum := bc_bog_tendsto_eLpNorm_weighted_sum
      (μ := volume.restrict (edgeMap ⁻¹' Q)) (a := coeffI)
      (f := fun n a X => ∑ b : Fin d, coeffJ b * err n a b (edgeMap X)) hinner
    have hseq : (fun n => eLpNorm
        (fun X => fderiv ℝ (ψ₁ n i) X (EuclideanSpace.single j 1) - DW₁ i j X) 2
          (volume.restrict (edgeMap ⁻¹' Q))) =
        fun n => eLpNorm
          (fun X => ∑ a : Fin d, coeffI a *
            ∑ b : Fin d, coeffJ b * err n a b (edgeMap X)) 2
          (volume.restrict (edgeMap ⁻¹' Q)) := by
      funext n
      congr 1
      funext X
      have hchain := (bc_bog_affine_pullback_test_component c ℓ hℓ.ne' E Q (ψ n)
        (fun a => hψ n a) i).2.2.2 j X
      have hchain' : fderiv ℝ (ψ₁ n i) X (EuclideanSpace.single j 1) =
          ∑ a : Fin d, coeffI a *
            ∑ b : Fin d, fderiv ℝ (ψ n a) (edgeMap X)
              (EuclideanSpace.single b 1) * coeffJ b := by
        simpa [ψ₁, edgeMap, coeffI, coeffJ] using hchain
      calc
        fderiv ℝ (ψ₁ n i) X (EuclideanSpace.single j 1) - DW₁ i j X =
            (∑ a : Fin d, coeffI a *
                ∑ b : Fin d, fderiv ℝ (ψ n a) (edgeMap X)
                  (EuclideanSpace.single b 1) * coeffJ b) -
              (∑ a : Fin d, coeffI a * ∑ b : Fin d,
                DW a b (edgeMap X) * coeffJ b) := by
                  rw [hchain']
        _ = ∑ a : Fin d, (coeffI a *
              ∑ b : Fin d, fderiv ℝ (ψ n a) (edgeMap X)
                (EuclideanSpace.single b 1) * coeffJ b -
                coeffI a * ∑ b : Fin d, DW a b (edgeMap X) * coeffJ b) := by
                  rw [← Finset.sum_sub_distrib]
        _ = ∑ a : Fin d, coeffI a *
              ∑ b : Fin d, coeffJ b * err n a b (edgeMap X) := by
                apply Finset.sum_congr rfl
                intro a ha
                rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
                  ← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl
                intro b hb
                dsimp [err]
                ring
    rw [hseq]
    exact hsum

end GKEK.Internal.Wells
