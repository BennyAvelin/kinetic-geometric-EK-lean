/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.BcEqMomentNCoefficientBounds.ForceIntegrand
public import GeometricKineticEK.Helper.Wells.BcEqMomentNCoefficientBounds.WeightedEuclideanMoment

/-!
# Force moment bound

The force moment is controlled by the weighted Euclidean moment estimate and the profile first- and
second-derivative bounds (the explicit momentum coefficient bounds for the Bogovskii moment
estimate). -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal

namespace GKEK.Internal.Wells

/-- A step in the proof of the explicit momentum coefficient bounds for the Bogovskii moment
estimate: the Euclidean (L^2) norm of the force moment is bounded by the drift and Hessian profile
norms. -/
theorem bc_moment_force_bound {d : ℕ} {μ ν : Measure (GKEK.Pos d)} [SFinite ν]
    (V : GKEK.Pos d → GKEK.Pos d) (hV : MemLp V ⊤ μ)
    (G : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d) (hG : MemLp G 2 (μ.prod ν))
    (ζ : GKEK.Pos d → ℝ) (hζ : ContDiff ℝ 2 ζ) (γ ε : ℝ) (hγ : 0 < γ)
    (hε : 0 < ε) (hε_le : ε ≤ 1) (P K₁ K₂ : ℝ) (hP : 0 ≤ P)
    (hp : ∀ᵐ p ∂ν, ‖p‖ ≤ P) (hK₁_nonneg : 0 ≤ K₁) (hK₂_nonneg : 0 ≤ K₂)
    (hK₁ : eLpNorm (fun p => ‖gradient ζ p‖) 2 ν ≤ ENNReal.ofReal K₁)
    (hK₂ : eLpNorm (fun p => Real.sqrt (∑ i : Fin d, ∑ j : Fin d,
      (fderiv ℝ (gradient ζ) p (EuclideanSpace.single j 1) i) ^ 2)) 2 ν ≤
        ENNReal.ofReal K₂) :
    let U₀ := (eLpNorm (fun q => ‖V q‖) ⊤ μ).toReal
    let ζj : Fin d → GKEK.Pos d → ℝ :=
      fun j p => -fderiv ℝ ζ p (EuclideanSpace.single j 1)
    let N : Fin d → GKEK.Pos d → ℝ := fun j q =>
      ∫ p, inner ℝ (ζj j p • (V q + γ • p) + (γ * ε) • gradient (ζj j) p)
        (G (q, p)) ∂ν
    MemLp (fun q => (WithLp.toLp 2 (fun j : Fin d => N j q) : GKEK.Pos d)) 2 μ ∧
      eLpNorm (fun q => Real.sqrt (∑ j : Fin d, (N j q) ^ 2)) 2 μ ≤
        ENNReal.ofReal ((U₀ + γ * P) * K₁ + γ * K₂) * eLpNorm G 2 (μ.prod ν) := by
  let U₀ : ℝ := (eLpNorm (fun q => ‖V q‖) ⊤ μ).toReal
  let ζj : Fin d → GKEK.Pos d → ℝ :=
    fun j p => -fderiv ℝ ζ p (EuclideanSpace.single j 1)
  let H : GKEK.Pos d → ℝ := fun p => Real.sqrt (∑ i : Fin d, ∑ j : Fin d,
    (fderiv ℝ (gradient ζ) p (EuclideanSpace.single j 1) i) ^ 2)
  let ψ : GKEK.Pos d → ℝ := fun p => (U₀ + γ * P) * ‖gradient ζ p‖ + γ * H p
  let N : Fin d → GKEK.Pos d → ℝ := fun j q =>
    ∫ p, inner ℝ (ζj j p • (V q + γ • p) + (γ * ε) • gradient (ζj j) p)
      (G (q, p)) ∂ν
  have hU₀_nonneg : 0 ≤ U₀ := ENNReal.toReal_nonneg
  have hcoef_nonneg : 0 ≤ U₀ + γ * P :=
    add_nonneg hU₀_nonneg (mul_nonneg hγ.le hP)
  have hVbound : ∀ᵐ q ∂μ, ‖V q‖ ≤ U₀ := by
    have htop : eLpNorm (fun q => ‖V q‖) ⊤ μ =
        eLpNormEssSup (fun q => ‖V q‖) μ :=
      eLpNorm_exponent_top hV.norm.aestronglyMeasurable
    filter_upwards [ae_le_eLpNormEssSup (f := fun q => ‖V q‖) (μ := μ)] with q hq
    have hreal := ENNReal.toReal_mono
      (ne_of_lt (by rw [← htop]; exact hV.norm.eLpNorm_lt_top)) hq
    rw [← htop] at hreal
    simpa [U₀] using hreal
  have hgradMeas : Measurable (gradient ζ) := TauCeti.measurable_gradient ζ
  have hgradNormMeas : Measurable (fun p => ‖gradient ζ p‖) := hgradMeas.norm
  have hHMeas : Measurable H := by
    dsimp [H]
    measurability
  have hψMeas : Measurable ψ := by
    dsimp [ψ]
    exact (hgradNormMeas.const_mul _).add (hHMeas.const_mul _)
  have hgradMem : MemLp (fun p => ‖gradient ζ p‖) 2 ν :=
    memLp_iff.mpr (lt_of_le_of_lt hK₁ (by simp))
  have hHMem : MemLp H 2 ν := by
    dsimp [H]
    exact memLp_iff.mpr (lt_of_le_of_lt hK₂ (by simp))
  have hψMem : MemLp ψ 2 ν := by
    dsimp [ψ]
    exact (hgradMem.const_mul (U₀ + γ * P)).add (hHMem.const_mul γ)
  have hψnorm : eLpNorm ψ 2 ν ≤ ENNReal.ofReal ((U₀ + γ * P) * K₁ + γ * K₂) := by
    change eLpNorm ((U₀ + γ * P) • (fun p => ‖gradient ζ p‖) + γ • H) 2 ν ≤ _
    calc
      eLpNorm ((U₀ + γ * P) • (fun p => ‖gradient ζ p‖) + γ • H) 2 ν ≤
          eLpNorm ((U₀ + γ * P) • (fun p => ‖gradient ζ p‖)) 2 ν +
            eLpNorm (γ • H) 2 ν := eLpNorm_add_le (by norm_num)
      _ = ENNReal.ofReal (U₀ + γ * P) *
            eLpNorm (fun p => ‖gradient ζ p‖) 2 ν +
          ENNReal.ofReal γ * eLpNorm H 2 ν := by
        rw [eLpNorm_const_smul, eLpNorm_const_smul]
        rw [Real.eNorm_of_nonneg hcoef_nonneg, Real.eNorm_of_nonneg hγ.le]
      _ ≤ ENNReal.ofReal (U₀ + γ * P) * ENNReal.ofReal K₁ +
            ENNReal.ofReal γ * ENNReal.ofReal K₂ := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hK₁ (by positivity))
          (mul_le_mul_of_nonneg_left hK₂ (by positivity))
      _ = ENNReal.ofReal ((U₀ + γ * P) * K₁ + γ * K₂) := by
        rw [← ENNReal.ofReal_mul hcoef_nonneg, ← ENNReal.ofReal_mul hγ.le,
          ENNReal.ofReal_add (mul_nonneg hcoef_nonneg hK₁_nonneg)
            (mul_nonneg hγ.le hK₂_nonneg)]
  have hζj_eq : ∀ j p, ζj j p = -gradient ζ p j := by
    intro j p
    dsimp [ζj]
    rw [(inner_gradient_left (f := ζ) (x := p)
      (y := EuclideanSpace.single j (1 : ℝ))).symm]
    rw [EuclideanSpace.inner_single_right]
    simp
  have hζjMeas : ∀ j, Measurable (ζj j) := by
    intro j
    have hj : Measurable (fun p => -gradient ζ p j) := by fun_prop
    have heq : ζj j = fun p => -gradient ζ p j := funext (hζj_eq j)
    change Measurable (ζj j)
    rw [heq]
    exact hj
  have hgradζjMeas : ∀ j, Measurable (gradient (ζj j)) := by
    intro j
    exact TauCeti.measurable_gradient (ζj j)
  have hFcoord : ∀ j : Fin d, AEStronglyMeasurable
      (fun z : GKEK.Pos d × GKEK.Pos d => inner ℝ
        (ζj j z.2 • (V z.1 + γ • z.2) + (γ * ε) • gradient (ζj j) z.2) (G z))
      (μ.prod ν) := by
    intro j
    have hζj : AEStronglyMeasurable (fun z : GKEK.Pos d × GKEK.Pos d => ζj j z.2)
        (μ.prod ν) := (hζjMeas j).comp measurable_snd |>.aestronglyMeasurable
    have hVprod : AEStronglyMeasurable
        (fun z : GKEK.Pos d × GKEK.Pos d => V z.1) (μ.prod ν) :=
      hV.aestronglyMeasurable.comp_fst
    have hpProd : AEStronglyMeasurable
        (fun z : GKEK.Pos d × GKEK.Pos d => z.2) (μ.prod ν) :=
      measurable_snd.aestronglyMeasurable
    have hgradζj : AEStronglyMeasurable
        (fun z : GKEK.Pos d × GKEK.Pos d => gradient (ζj j) z.2) (μ.prod ν) :=
      (hgradζjMeas j).comp measurable_snd |>.aestronglyMeasurable
    have hcoef : AEStronglyMeasurable
        (fun z : GKEK.Pos d × GKEK.Pos d =>
          ζj j z.2 • (V z.1 + γ • z.2) + (γ * ε) • gradient (ζj j) z.2)
        (μ.prod ν) := by
      exact (hζj.smul (hVprod.add (hpProd.const_smul γ))).add
        (hgradζj.const_smul (γ * ε))
    exact hcoef.inner hG.aestronglyMeasurable
  have hFpi : AEMeasurable
      (fun z : GKEK.Pos d × GKEK.Pos d => fun j : Fin d => inner ℝ
        (ζj j z.2 • (V z.1 + γ • z.2) + (γ * ε) • gradient (ζj j) z.2) (G z))
      (μ.prod ν) :=
    AEMeasurable.of_eval fun j => (hFcoord j).aemeasurable
  have hFmeas : AEMeasurable (fun z : GKEK.Pos d × GKEK.Pos d =>
      (WithLp.toLp 2 (fun j : Fin d => inner ℝ
        (ζj j z.2 • (V z.1 + γ • z.2) + (γ * ε) • gradient (ζj j) z.2) (G z)) :
          GKEK.Pos d)) (μ.prod ν) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable.comp_aemeasurable hFpi
  have hFsm : AEStronglyMeasurable (fun z : GKEK.Pos d × GKEK.Pos d =>
      (WithLp.toLp 2 (fun j : Fin d => inner ℝ
        (ζj j z.2 • (V z.1 + γ • z.2) + (γ * ε) • gradient (ζj j) z.2) (G z)) :
          GKEK.Pos d)) (μ.prod ν) := hFmeas.aestronglyMeasurable
  have hpoint : ∀ᵐ q ∂μ, ∀ᵐ p ∂ν,
      ‖(WithLp.toLp 2 (fun j : Fin d => inner ℝ
        (ζj j p • (V q + γ • p) + (γ * ε) • gradient (ζj j) p) (G (q, p))) :
          GKEK.Pos d)‖ ≤ ‖G (q, p)‖ * ‖ψ p‖ := by
    filter_upwards [hVbound] with q hVq
    filter_upwards [hp] with p hp'
    have h := bc_moment_force_integrand_norm_le ζ hζ (V q) p (G (q, p))
      U₀ P γ ε hVq hp' hγ hε hε_le
    have hψ_nonneg : 0 ≤ ψ p := by
      dsimp [ψ]
      positivity
    simpa [ψ, ζj, smul_add, add_assoc, hψ_nonneg, Real.norm_eq_abs,
      abs_of_nonneg hψ_nonneg] using h
  have hmoment := bc_moment_weighted_euclidean
    (p := (2 : ℝ≥0∞)) (s := 2)
    (F := fun z : GKEK.Pos d × GKEK.Pos d =>
      (WithLp.toLp 2 (fun j : Fin d => inner ℝ
        (ζj j z.2 • (V z.1 + γ • z.2) + (γ * ε) • gradient (ζj j) z.2) (G z)) :
          GKEK.Pos d)) hFsm hG hψMem hpoint
  dsimp only
  refine ⟨?_, ?_⟩
  · simpa [N, ζj, smul_add, add_assoc] using hmoment.1
  · have hnorm : ∀ q, ‖WithLp.toLp 2 (fun j : Fin d => N j q : Fin d → ℝ)‖ =
        Real.sqrt (∑ j : Fin d, (N j q) ^ 2) := by
      intro q
      rw [EuclideanSpace.norm_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [← eLpNorm_congr_ae (Eventually.of_forall hnorm)]
    calc
      eLpNorm (fun q => ‖WithLp.toLp 2 (fun j : Fin d => N j q : Fin d → ℝ)‖) 2 μ ≤
          eLpNorm ψ 2 ν * eLpNorm G 2 (μ.prod ν) := hmoment.2
      _ ≤ ENNReal.ofReal ((U₀ + γ * P) * K₁ + γ * K₂) *
          eLpNorm G 2 (μ.prod ν) :=
        mul_le_mul_of_nonneg_right hψnorm (by positivity)

end GKEK.Internal.Wells

end
