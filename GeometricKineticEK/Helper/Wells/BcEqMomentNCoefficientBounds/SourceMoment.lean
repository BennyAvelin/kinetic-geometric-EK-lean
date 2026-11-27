/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Pos
public import TauCeti.Analysis.Calculus.Gradient
public import GeometricKineticEK.Helper.Wells.BcEqMomentNCoefficientBounds.WeightedEuclideanMoment
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Source moment bound

The source moment is the sectionwise integral of the vector-valued function
`r • (-gradient ζ)`, controlled by the weighted Euclidean moment estimate.
-/

@[expose] public noncomputable section

open ENNReal MeasureTheory
open scoped ENNReal

namespace GKEK.Internal.Wells

private theorem bcMoment_sourceGradientCoordinate {d : ℕ} (ζ : GKEK.Pos d → ℝ)
    (v : GKEK.Pos d) (j : Fin d) :
    fderiv ℝ ζ v (EuclideanSpace.single j 1) = gradient ζ v j := by
  calc
    fderiv ℝ ζ v (EuclideanSpace.single j 1) =
        inner ℝ (gradient ζ v) (EuclideanSpace.single j 1) :=
      (inner_gradient_left (f := ζ) (x := v)
        (y := EuclideanSpace.single j (1 : ℝ))).symm
    _ = gradient ζ v j := by
      rw [EuclideanSpace.inner_single_right]
      simp

/-- A step in the proof of the explicit momentum coefficient bounds for the Bogovskii moment
estimate. -/
theorem bc_moment_source_bound {d : ℕ} {μ ν : Measure (GKEK.Pos d)} [SFinite ν]
    {p s : ℝ≥0∞} [ENNReal.HolderTriple p s 1]
    (r : GKEK.Pos d × GKEK.Pos d → ℝ) (hr : MemLp r p (μ.prod ν))
    (ζ : GKEK.Pos d → ℝ) (hζ : ContDiff ℝ 1 ζ) (K : ℝ)
    (hK : eLpNorm (fun p => ‖gradient ζ p‖) s ν ≤ ENNReal.ofReal K) :
    let S : Fin d → GKEK.Pos d → ℝ := fun j q =>
      ∫ v, r (q, v) * (-fderiv ℝ ζ v (EuclideanSpace.single j 1)) ∂ν
    MemLp (fun q => (WithLp.toLp 2 (fun j : Fin d => S j q) : GKEK.Pos d)) p μ ∧
      eLpNorm (fun q => Real.sqrt (∑ j : Fin d, (S j q) ^ 2)) p μ ≤
        ENNReal.ofReal K * eLpNorm r p (μ.prod ν) := by
  classical
  dsimp only
  let F : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d :=
    fun x => r x • (-gradient ζ x.2)
  let ψ : GKEK.Pos d → ℝ := fun v => ‖gradient ζ v‖
  let m : GKEK.Pos d → GKEK.Pos d := fun q =>
    WithLp.toLp 2 (fun j : Fin d => ∫ v, F (q, v) j ∂ν)
  have hgrad : Continuous (gradient ζ) :=
    ContDiff.continuous_gradient hζ (by norm_num)
  have hψ : MemLp ψ s ν := by
    rw [memLp_iff]
    exact lt_of_le_of_lt hK ENNReal.ofReal_lt_top
  have hF : AEStronglyMeasurable F (μ.prod ν) := by
    dsimp [F]
    exact hr.aestronglyMeasurable.smul
      ((hgrad.comp continuous_snd).neg.aestronglyMeasurable)
  have hbound : ∀ᵐ q ∂μ, ∀ᵐ v ∂ν,
      ‖F (q, v)‖ ≤ ‖r (q, v)‖ * ‖ψ v‖ := by
    exact ae_of_all μ fun q => ae_of_all ν fun v => by
      simp [F, ψ, norm_smul]
  have hweighted := bc_moment_weighted_euclidean
    (F := F) (f := r) (ψ := ψ) hF hr hψ hbound
  change MemLp m p μ ∧
    eLpNorm (fun q => ‖m q‖) p μ ≤ eLpNorm ψ s ν * eLpNorm r p (μ.prod ν) at hweighted
  let S : Fin d → GKEK.Pos d → ℝ := fun j q =>
    ∫ v, r (q, v) * (-fderiv ℝ ζ v (EuclideanSpace.single j 1)) ∂ν
  have hm_eq : m = fun q => WithLp.toLp 2 (fun j : Fin d => S j q) := by
    funext q
    ext j
    simp [m, F, S, bcMoment_sourceGradientCoordinate]
  have hS_mem : MemLp (fun q => WithLp.toLp 2 (fun j : Fin d => S j q)) p μ := by
    rw [← hm_eq]
    exact hweighted.1
  have hm_norm_eq : (fun q => ‖m q‖) =ᵐ[μ]
      (fun q => ‖WithLp.toLp 2 (fun j : Fin d => S j q)‖) := by
    exact ae_of_all μ fun q => congrArg norm (congrFun hm_eq q)
  have hS_bound :
      eLpNorm (fun q => WithLp.toLp 2 (fun j : Fin d => S j q)) p μ ≤
        eLpNorm ψ s ν * eLpNorm r p (μ.prod ν) := by
    calc
      eLpNorm (fun q => WithLp.toLp 2 (fun j : Fin d => S j q)) p μ =
          eLpNorm (fun q => ‖WithLp.toLp 2 (fun j : Fin d => S j q)‖) p μ :=
        (eLpNorm_norm _ hS_mem.aestronglyMeasurable).symm
      _ = eLpNorm (fun q => ‖m q‖) p μ := eLpNorm_congr_ae hm_norm_eq.symm
      _ ≤ eLpNorm ψ s ν * eLpNorm r p (μ.prod ν) := hweighted.2
  have hroot : (fun q => Real.sqrt (∑ j : Fin d, (S j q) ^ 2)) =ᵐ[μ]
      (fun q => ‖WithLp.toLp 2 (fun j : Fin d => S j q)‖) := by
    exact ae_of_all μ fun q => by
      change Real.sqrt (∑ j : Fin d, (S j q) ^ 2) =
        ‖WithLp.toLp 2 (fun j : Fin d => S j q)‖
      rw [EuclideanSpace.norm_eq]
      simp [Real.norm_eq_abs, sq_abs]
  refine ⟨hS_mem, ?_⟩
  calc
    eLpNorm (fun q => Real.sqrt (∑ j : Fin d, (S j q) ^ 2)) p μ =
        eLpNorm (fun q => ‖WithLp.toLp 2 (fun j : Fin d => S j q)‖) p μ :=
      eLpNorm_congr_ae hroot
    _ = eLpNorm (fun q => WithLp.toLp 2 (fun j : Fin d => S j q)) p μ :=
      eLpNorm_norm _ hS_mem.aestronglyMeasurable
    _ ≤ eLpNorm ψ s ν * eLpNorm r p (μ.prod ν) := hS_bound
    _ ≤ ENNReal.ofReal K * eLpNorm r p (μ.prod ν) :=
      mul_le_mul_left hK (eLpNorm r p (μ.prod ν))

end GKEK.Internal.Wells
