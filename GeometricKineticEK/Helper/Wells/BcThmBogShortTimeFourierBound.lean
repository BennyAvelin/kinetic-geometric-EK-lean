/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
public import GeometricKineticEK.Helper.Wells.BcThmBogSmoothTruncations
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Short-time Fourier derivative bound for the Bogovskii average
-/

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped ContDiff FourierTransform

namespace GKEK.Internal.Wells

private def bogShortTimeFourier {d : ℕ} (φ : GKEK.Pos d → ℝ) (ξ : GKEK.Pos d) : ℂ :=
  ∫ x, (φ x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) ∂volume

private theorem bogShortTimeFourier_eq_fourier
    {d : ℕ} (φ : GKEK.Pos d → ℝ) (hφ_smooth : ContDiff ℝ ∞ φ)
    (hφ_compact : HasCompactSupport φ) (ξ : GKEK.Pos d) :
    bogShortTimeFourier φ ξ =
      𝓕 ((hφ_compact.comp_left Complex.ofRealCLM.map_zero).toSchwartzMap (by fun_prop)) ξ := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  unfold bogShortTimeFourier
  apply integral_congr_ae
  filter_upwards with x
  have he : (↑(-2 * Real.pi * inner ℝ x ξ) * Complex.I : ℂ) =
      -2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ) := by
    push_cast
    ring
  rw [he]
  simp [smul_eq_mul, mul_comm]

private theorem bogShortTimeFourier_continuous
    {d : ℕ} (φ : GKEK.Pos d → ℝ) (hφ_smooth : ContDiff ℝ ∞ φ)
    (hφ_compact : HasCompactSupport φ) :
    Continuous (bogShortTimeFourier φ) := by
  have hEq : bogShortTimeFourier φ = fun ξ =>
      (𝓕 ((hφ_compact.comp_left Complex.ofRealCLM.map_zero).toSchwartzMap (by fun_prop))) ξ := by
    funext ξ
    exact bogShortTimeFourier_eq_fourier φ hφ_smooth hφ_compact ξ
  rw [hEq]
  fun_prop

private theorem bog_fderiv_ofReal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x v : E) (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (fun y => (f y : ℂ)) x v = (fderiv ℝ f x v : ℂ) := by
  change fderiv ℝ (Complex.ofRealCLM ∘ f) x v = _
  rw [fderiv_comp x Complex.ofRealCLM.differentiableAt hf]
  simp

private theorem bogShortTimeFourier_norm_le_integral
    {d : ℕ} (φ : GKEK.Pos d → ℝ) (hφ_cont : Continuous φ)
    (hφ_compact : HasCompactSupport φ) (ξ : GKEK.Pos d) :
    ‖bogShortTimeFourier φ ξ‖ ≤ ∫ x, |φ x| ∂volume := by
  let f : GKEK.Pos d → ℂ := fun x => (φ x : ℂ)
  let k : GKEK.Pos d → ℂ := fun x =>
    Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ))
  have hfcompact : HasCompactSupport f := by
    exact hφ_compact.comp_left Complex.ofRealCLM.map_zero
  have hint : Integrable (fun x => f x * k x) volume := by
    have hcont : Continuous (fun x => f x * k x) := by
      dsimp [f, k]
      fun_prop
    exact hcont.integrable_of_hasCompactSupport (hfcompact.mul_right)
  calc
    ‖bogShortTimeFourier φ ξ‖ = ‖∫ x, f x * k x ∂volume‖ := rfl
    _ ≤ ∫ x, ‖f x * k x‖ ∂volume := norm_integral_le_integral_norm _
    _ = ∫ x, |φ x| ∂volume := by
      apply integral_congr_ae
      filter_upwards with x
      simp [f, k, Complex.norm_exp, Complex.mul_re]


private def bogDirectionDerivative {d : ℕ} (j : Fin d)
    (φ : GKEK.Pos d → ℝ) : GKEK.Pos d → ℝ :=
  fun x => fderiv ℝ φ x (EuclideanSpace.single j 1)

private theorem bogDirectionDerivative_smooth
    {d : ℕ} (φ : GKEK.Pos d → ℝ) (hφ_smooth : ContDiff ℝ ∞ φ)
    (j : Fin d) : ContDiff ℝ ∞ (bogDirectionDerivative j φ) := by
  change ContDiff ℝ ∞ (fun x => fderiv ℝ φ x (EuclideanSpace.single j 1))
  exact ((contDiff_succ_iff_fderiv_apply (𝕜 := ℝ) (n := ∞) (f := φ)).mp hφ_smooth).2.2
    (EuclideanSpace.single j 1)

private theorem bogDirectionDerivative_compact
    {d : ℕ} (φ : GKEK.Pos d → ℝ) (hφ_compact : HasCompactSupport φ)
    (j : Fin d) : HasCompactSupport (bogDirectionDerivative j φ) := by
  let e : GKEK.Pos d := EuclideanSpace.single j 1
  let ev : (GKEK.Pos d →L[ℝ] ℝ) → ℝ := fun A => A e
  have hev : ev 0 = 0 := rfl
  exact (hφ_compact.fderiv ℝ).comp_left hev

private theorem bogFourier_secondDirectional_eq
    {d : ℕ} (φ : GKEK.Pos d → ℝ) (hφ_smooth : ContDiff ℝ ∞ φ)
    (hφ_compact : HasCompactSupport φ) (j : Fin d) (ξ : GKEK.Pos d) :
    bogShortTimeFourier (bogDirectionDerivative j (bogDirectionDerivative j φ)) ξ =
      (2 * Real.pi * Complex.I * (inner ℝ ξ (EuclideanSpace.single j 1) : ℂ)) ^ 2 *
        bogShortTimeFourier φ ξ := by
  let e : GKEK.Pos d := EuclideanSpace.single j 1
  let Dφ := bogDirectionDerivative j φ
  let D2φ := bogDirectionDerivative j Dφ
  have hDφ_smooth : ContDiff ℝ ∞ Dφ := by
    exact bogDirectionDerivative_smooth φ hφ_smooth j
  have hDφ_compact : HasCompactSupport Dφ := by
    exact bogDirectionDerivative_compact φ hφ_compact j
  have hD2φ_smooth : ContDiff ℝ ∞ D2φ := by
    exact bogDirectionDerivative_smooth Dφ hDφ_smooth j
  have hD2φ_compact : HasCompactSupport D2φ := by
    exact bogDirectionDerivative_compact Dφ hDφ_compact j
  let f : SchwartzMap (GKEK.Pos d) ℂ :=
    (hφ_compact.comp_left Complex.ofRealCLM.map_zero).toSchwartzMap (by fun_prop)
  let f₁ : SchwartzMap (GKEK.Pos d) ℂ :=
    (hDφ_compact.comp_left Complex.ofRealCLM.map_zero).toSchwartzMap (by fun_prop)
  let f₂ : SchwartzMap (GKEK.Pos d) ℂ :=
    (hD2φ_compact.comp_left Complex.ofRealCLM.map_zero).toSchwartzMap (by fun_prop)
  have h₁ : LineDeriv.lineDerivOp e f = f₁ := by
    ext x
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change fderiv ℝ (fun y => (φ y : ℂ)) x e = (Dφ x : ℂ)
    rw [bog_fderiv_ofReal φ x e ((hφ_smooth.differentiable (by simp)).differentiableAt)]
    rfl
  have h₂ : LineDeriv.lineDerivOp e f₁ = f₂ := by
    ext x
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change fderiv ℝ (fun y => (Dφ y : ℂ)) x e = (D2φ x : ℂ)
    rw [bog_fderiv_ofReal Dφ x e ((hDφ_smooth.differentiable (by simp)).differentiableAt)]
    rfl
  have hgrowth : Function.HasTemperateGrowth (fun x : GKEK.Pos d => inner ℝ x e) := by
    fun_prop
  have hF₁ : (𝓕 f₁) ξ =
      (2 * Real.pi * Complex.I) * (inner ℝ ξ e : ℂ) * (𝓕 f) ξ := by
    rw [← h₁, SchwartzMap.fourier_lineDerivOp_eq]
    change (2 * Real.pi * Complex.I) *
      ((SchwartzMap.smulLeftCLM ℂ (fun x => inner ℝ x e) (𝓕 f)) ξ) = _
    rw [SchwartzMap.smulLeftCLM_apply hgrowth]
    simp only [Complex.real_smul]
    ring
  have hF₂ : (𝓕 f₂) ξ =
      (2 * Real.pi * Complex.I) * (inner ℝ ξ e : ℂ) * (𝓕 f₁) ξ := by
    rw [← h₂, SchwartzMap.fourier_lineDerivOp_eq]
    change (2 * Real.pi * Complex.I) *
      ((SchwartzMap.smulLeftCLM ℂ (fun x => inner ℝ x e) (𝓕 f₁)) ξ) = _
    rw [SchwartzMap.smulLeftCLM_apply hgrowth]
    simp only [Complex.real_smul]
    ring
  have hrepr₀ := bogShortTimeFourier_eq_fourier φ hφ_smooth hφ_compact ξ
  have hrepr₁ := bogShortTimeFourier_eq_fourier Dφ hDφ_smooth hDφ_compact ξ
  have hrepr₂ := bogShortTimeFourier_eq_fourier D2φ hD2φ_smooth hD2φ_compact ξ
  rw [hrepr₂]
  change (𝓕 f₂) ξ = _
  rw [hF₂, hF₁, ← hrepr₀]
  simp [EuclideanSpace.inner_single_right, e]
  ring

private theorem bogFourier_directional_eq
    {d : ℕ} (φ : GKEK.Pos d → ℝ) (hφ_smooth : ContDiff ℝ ∞ φ)
    (hφ_compact : HasCompactSupport φ) (j : Fin d) (ξ : GKEK.Pos d) :
    bogShortTimeFourier (bogDirectionDerivative j φ) ξ =
      (2 * Real.pi * Complex.I) * (inner ℝ ξ (EuclideanSpace.single j 1) : ℂ) *
        bogShortTimeFourier φ ξ := by
  let e : GKEK.Pos d := EuclideanSpace.single j 1
  let Dφ := bogDirectionDerivative j φ
  have hDφ_smooth : ContDiff ℝ ∞ Dφ := bogDirectionDerivative_smooth φ hφ_smooth j
  have hDφ_compact : HasCompactSupport Dφ := bogDirectionDerivative_compact φ hφ_compact j
  let f : SchwartzMap (GKEK.Pos d) ℂ :=
    (hφ_compact.comp_left Complex.ofRealCLM.map_zero).toSchwartzMap (by fun_prop)
  let f₁ : SchwartzMap (GKEK.Pos d) ℂ :=
    (hDφ_compact.comp_left Complex.ofRealCLM.map_zero).toSchwartzMap (by fun_prop)
  have h₁ : LineDeriv.lineDerivOp e f = f₁ := by
    ext x
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change fderiv ℝ (fun y => (φ y : ℂ)) x e = (Dφ x : ℂ)
    rw [bog_fderiv_ofReal φ x e ((hφ_smooth.differentiable (by simp)).differentiableAt)]
    rfl
  have hgrowth : Function.HasTemperateGrowth (fun x : GKEK.Pos d => inner ℝ x e) := by
    fun_prop
  have hF : (𝓕 f₁) ξ =
      (2 * Real.pi * Complex.I) * (inner ℝ ξ e : ℂ) * (𝓕 f) ξ := by
    rw [← h₁, SchwartzMap.fourier_lineDerivOp_eq]
    change (2 * Real.pi * Complex.I) *
      ((SchwartzMap.smulLeftCLM ℂ (fun x => inner ℝ x e) (𝓕 f)) ξ) = _
    rw [SchwartzMap.smulLeftCLM_apply hgrowth]
    simp only [Complex.real_smul]
    ring
  have hrepr₀ := bogShortTimeFourier_eq_fourier φ hφ_smooth hφ_compact ξ
  have hrepr₁ := bogShortTimeFourier_eq_fourier Dφ hDφ_smooth hDφ_compact ξ
  rw [hrepr₁]
  change (𝓕 f₁) ξ = _
  rw [hF, ← hrepr₀]

private theorem bogShortTimeFourier_plancherel
    {d : ℕ} (f : GKEK.Pos d → ℝ) (hf_smooth : ContDiff ℝ ∞ f)
    (hf_compact : HasCompactSupport f) :
    ∫ ξ, ‖bogShortTimeFourier f ξ‖ ^ 2 ∂volume = ∫ x, |f x| ^ 2 ∂volume := by
  let fS : SchwartzMap (GKEK.Pos d) ℂ :=
    (hf_compact.comp_left Complex.ofRealCLM.map_zero).toSchwartzMap (by fun_prop)
  have hrepr : ∀ ξ, bogShortTimeFourier f ξ = (𝓕 fS) ξ := by
    intro ξ
    exact bogShortTimeFourier_eq_fourier f hf_smooth hf_compact ξ
  calc
    ∫ ξ, ‖bogShortTimeFourier f ξ‖ ^ 2 ∂volume =
        ∫ ξ, ‖(𝓕 fS) ξ‖ ^ 2 ∂volume := by
          apply integral_congr_ae
          filter_upwards with ξ
          rw [hrepr]
    _ = ∫ x, ‖fS x‖ ^ 2 ∂volume := SchwartzMap.integral_norm_sq_fourier fS
    _ = ∫ x, |f x| ^ 2 ∂volume := by
          apply integral_congr_ae
          filter_upwards with x
          simp [fS, Complex.norm_real]

private theorem bog_schwartz_norm_sq_integrable
    {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : SchwartzMap (GKEK.Pos d) H) :
    Integrable (fun x => ‖f x‖ ^ 2) (volume : Measure (GKEK.Pos d)) := by
  let C := SchwartzMap.seminorm ℝ 0 0 f
  have hC : 0 ≤ C := by positivity
  have hnorm : Integrable (fun x => ‖f x‖) (volume : Measure (GKEK.Pos d)) := by
    simpa using f.integrable_pow_mul (volume : Measure (GKEK.Pos d)) 0
  have hmajor : Integrable (fun x => C * ‖f x‖) (volume : Measure (GKEK.Pos d)) :=
    hnorm.const_mul C
  apply hmajor.mono' (f.continuous.norm.pow 2).aestronglyMeasurable
  filter_upwards with x
  change ‖‖f x‖ ^ 2‖ ≤ C * ‖f x‖
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hle := mul_le_mul_of_nonneg_right
    (SchwartzMap.norm_le_seminorm ℝ f x) (norm_nonneg (f x))
  calc
    ‖f x‖ ^ 2 = ‖f x‖ * ‖f x‖ := by ring
    _ ≤ C * ‖f x‖ := by simpa [C] using hle

private theorem bogShortTimeFourier_lintegral_plancherel
    {d : ℕ} (f : GKEK.Pos d → ℝ) (hf_smooth : ContDiff ℝ ∞ f)
    (hf_compact : HasCompactSupport f) :
    ∫⁻ ξ, ENNReal.ofReal (‖bogShortTimeFourier f ξ‖ ^ 2) ∂volume =
      ∫⁻ x, ENNReal.ofReal (|f x| ^ 2) ∂volume := by
  let fR : SchwartzMap (GKEK.Pos d) ℝ := hf_compact.toSchwartzMap hf_smooth
  let fC : SchwartzMap (GKEK.Pos d) ℂ :=
    (hf_compact.comp_left Complex.ofRealCLM.map_zero).toSchwartzMap (by fun_prop)
  have hEq : ∀ ξ, bogShortTimeFourier f ξ = (𝓕 fC) ξ := by
    intro ξ
    exact bogShortTimeFourier_eq_fourier f hf_smooth hf_compact ξ
  have hleftFT : Integrable (fun ξ => ‖(𝓕 fC) ξ‖ ^ 2) volume :=
    bog_schwartz_norm_sq_integrable (𝓕 fC)
  have hleft : Integrable (fun ξ => ‖bogShortTimeFourier f ξ‖ ^ 2) volume := by
    apply hleftFT.congr
    filter_upwards with ξ
    rw [hEq]
  have hrightR : Integrable (fun x => ‖fR x‖ ^ 2) volume :=
    bog_schwartz_norm_sq_integrable fR
  have hright : Integrable (fun x => |f x| ^ 2) volume := by
    apply hrightR.congr
    filter_upwards with x
    simp [fR, Real.norm_eq_abs]
  have hpl := bogShortTimeFourier_plancherel f hf_smooth hf_compact
  calc
    ∫⁻ ξ, ENNReal.ofReal (‖bogShortTimeFourier f ξ‖ ^ 2) ∂volume =
        ENNReal.ofReal (∫ ξ, ‖bogShortTimeFourier f ξ‖ ^ 2 ∂volume) := by
          symm
          exact ofReal_integral_eq_lintegral_ofReal hleft
            (ae_of_all _ fun ξ => sq_nonneg _)
    _ = ENNReal.ofReal (∫ x, |f x| ^ 2 ∂volume) := by rw [hpl]
    _ = ∫⁻ x, ENNReal.ofReal (|f x| ^ 2) ∂volume :=
          ofReal_integral_eq_lintegral_ofReal hright
            (ae_of_all _ fun x => sq_nonneg _)

private theorem bog_lintegral_comp_smul
    {d : ℕ} (a : ℝ) (ha : a ≠ 0) (f : GKEK.Pos d → ENNReal) :
    ∫⁻ x, f (a • x) ∂(volume : Measure (GKEK.Pos d)) =
      ENNReal.ofReal |(a ^ d)⁻¹| * ∫⁻ x, f x ∂volume := by
  let e : GKEK.Pos d ≃ᵐ GKEK.Pos d :=
    (Homeomorph.smul (Units.mk0 a ha)).toMeasurableEquiv
  have he : (e : GKEK.Pos d → GKEK.Pos d) = fun x => a • x := by
    funext x
    simp [e]
  have hmap := MeasureTheory.lintegral_map_equiv (μ := (volume : Measure (GKEK.Pos d))) f e
  calc
    ∫⁻ x, f (a • x) ∂(volume : Measure (GKEK.Pos d)) =
        ∫⁻ x, f (e x) ∂(volume : Measure (GKEK.Pos d)) := by
          simp [he]
    _ =
        ∫⁻ x, f x ∂Measure.map e (volume : Measure (GKEK.Pos d)) := by
          exact hmap.symm
    _ = ∫⁻ x, f x ∂
        (ENNReal.ofReal |((a : ℝ) ^ Module.finrank ℝ (GKEK.Pos d))⁻¹| •
          (volume : Measure (GKEK.Pos d))) := by
          rw [he, Measure.map_addHaar_smul (μ := (volume : Measure (GKEK.Pos d))) ha]
    _ = ENNReal.ofReal |(a ^ d)⁻¹| * ∫⁻ x, f x ∂volume := by
          rw [MeasureTheory.lintegral_smul_measure]
          simp [smul_eq_mul]

private theorem bog_weighted_cauchy_schwarz
    (I : Set ℝ) (hIcompact : IsCompact I) (w q : ℝ → ℝ)
    (hw_cont : Continuous w) (hq_cont : Continuous q)
    (hw_nonneg : ∀ t, 0 ≤ w t) (hq_nonneg : ∀ t, 0 ≤ q t) :
    (∫ t in I, w t * q t ∂volume) ^ 2 ≤
      (∫ t in I, w t ∂volume) * ∫ t in I, w t * q t ^ 2 ∂volume := by
  let μ : Measure ℝ := volume.restrict I
  let f : ℝ → ℝ := fun t => Real.sqrt (w t)
  let g : ℝ → ℝ := fun t => Real.sqrt (w t) * q t
  have hf_cont : Continuous f := by
    dsimp [f]
    fun_prop
  have hg_cont : Continuous g := by
    dsimp [g]
    fun_prop
  have hf_int : Integrable (fun t => f t ^ 2) μ := by
    change Integrable (fun t => f t ^ 2) (volume.restrict I)
    exact (hf_cont.pow 2).continuousOn.integrableOn_compact hIcompact
  have hg_int : Integrable (fun t => g t ^ 2) μ := by
    change Integrable (fun t => g t ^ 2) (volume.restrict I)
    exact (hg_cont.pow 2).continuousOn.integrableOn_compact hIcompact
  have hf_mem : MemLp f 2 μ := by
    apply (memLp_two_iff_integrable_sq (hf_cont.aestronglyMeasurable.mono_measure
      (Measure.restrict_le_self))).2
    exact hf_int
  have hg_mem : MemLp g 2 μ := by
    apply (memLp_two_iff_integrable_sq (hg_cont.aestronglyMeasurable.mono_measure
      (Measure.restrict_le_self))).2
    exact hg_int
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := μ) (p := 2) (q := 2)
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    (ae_of_all μ fun t => Real.sqrt_nonneg (w t))
    (ae_of_all μ fun t => mul_nonneg (Real.sqrt_nonneg _) (hq_nonneg t))
    (by simpa using hf_mem) (by simpa using hg_mem)
  have hholder' :
      (∫ t, w t * q t ∂μ) ≤
        Real.sqrt (∫ t, w t ∂μ) *
          Real.sqrt (∫ t, w t * q t ^ 2 ∂μ) := by
    have hfg : ∀ t, f t * g t = w t * q t := by
      intro t
      dsimp [f, g]
      calc
        Real.sqrt (w t) * (Real.sqrt (w t) * q t) =
            Real.sqrt (w t) * Real.sqrt (w t) * q t := by ring
        _ = (Real.sqrt (w t)) ^ 2 * q t := by ring
        _ = w t * q t := by rw [Real.sq_sqrt (hw_nonneg t)]
    have hf2 : ∀ t, f t ^ (2 : ℝ) = w t := by
      intro t
      dsimp [f]
      rw [Real.rpow_two, Real.sq_sqrt (hw_nonneg t)]
    have hg2 : ∀ t, g t ^ (2 : ℝ) = w t * q t ^ 2 := by
      intro t
      dsimp [g]
      rw [Real.rpow_two, mul_pow, Real.sq_sqrt (hw_nonneg t)]
    calc
      ∫ t, w t * q t ∂μ = ∫ t, f t * g t ∂μ := by
        apply integral_congr_ae
        filter_upwards with t
        rw [hfg]
      _ ≤ (∫ t, f t ^ 2 ∂μ) ^ (1 / 2) *
          (∫ t, g t ^ 2 ∂μ) ^ (1 / 2) := hholder
      _ = Real.sqrt (∫ t, w t ∂μ) *
          Real.sqrt (∫ t, w t * q t ^ 2 ∂μ) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
        congr 2
        · apply integral_congr_ae
          filter_upwards with t
          exact hf2 t
        · apply integral_congr_ae
          filter_upwards with t
          exact hg2 t
  have hholder_interval :
      (∫ t in I, w t * q t ∂volume) ≤
        Real.sqrt (∫ t in I, w t ∂volume) *
          Real.sqrt (∫ t in I, w t * q t ^ 2 ∂volume) := by
    change (∫ t, w t * q t ∂μ) ≤ _
    exact hholder'
  have hleft_nonneg : 0 ≤ ∫ t in I, w t * q t ∂volume := by
    apply integral_nonneg_of_ae
    filter_upwards with t
    exact mul_nonneg (hw_nonneg t) (hq_nonneg t)
  have hA : 0 ≤ ∫ t in I, w t ∂volume := by
    apply integral_nonneg_of_ae
    filter_upwards with t
    exact hw_nonneg t
  have hB : 0 ≤ ∫ t in I, w t * q t ^ 2 ∂volume := by
    apply integral_nonneg_of_ae
    filter_upwards with t
    exact mul_nonneg (hw_nonneg t) (sq_nonneg _)
  calc
    (∫ t in I, w t * q t ∂volume) ^ 2 ≤
        (Real.sqrt (∫ t in I, w t ∂volume) *
          Real.sqrt (∫ t in I, w t * q t ^ 2 ∂volume)) ^ 2 := by
      exact (sq_le_sq₀ hleft_nonneg
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2 hholder_interval
    _ = (∫ t in I, w t ∂volume) *
        ∫ t in I, w t * q t ^ 2 ∂volume := by
            rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]

private theorem bog_time_change_bound
    {d : ℕ} (ε L : ℝ) (hε : 0 < ε) (hε_half : ε < 1 / 2)
    (W : ℝ → ℝ) (hW_cont : Continuous W) (hW_nonneg : ∀ s, 0 ≤ W s)
    (hW_int : IntegrableOn W (Ioi (0 : ℝ)) volume)
    (hW_bound : ∫ s in Ioi (0 : ℝ), W s ∂volume ≤ L) :
    ∫ t in Icc ε (1 / 2),
        (1 - t)⁻¹ ^ (d - 1) * W (t / (1 - t)) * (1 - t)⁻¹ ^ 2 ∂volume ≤
      (2 : ℝ) ^ (d - 1) * L := by
  let s : ℝ → ℝ := fun t => t / (1 - t)
  let jac : ℝ → ℝ := fun t => ((1 - t) ^ 2)⁻¹
  have hsubI : Icc ε (1 / 2) ⊆ Ioi (0 : ℝ) := by
    intro t ht
    exact lt_of_lt_of_le hε ht.1
  have htargetI : Icc (s ε) (s (1 / 2)) ⊆ Ioi (0 : ℝ) := by
    intro u hu
    have hsε : 0 < s ε := by
      dsimp [s]
      exact div_pos hε (by linarith)
    exact lt_of_lt_of_le hsε hu.1
  have hden (t : ℝ) (ht : t ∈ Icc ε (1 / 2)) : 1 - t ≠ 0 := by
    have : t ≤ 1 / 2 := ht.2
    linarith
  have huIcc : ∀ t ∈ Set.uIcc ε (1 / 2), t ∈ Icc ε (1 / 2) := by
    intro t ht
    have ht' := Set.mem_uIcc.mp ht
    rcases ht' with ht' | ht'
    · exact ht'
    · rcases ht' with ⟨h₁, h₂⟩
      exact False.elim (not_le_of_gt hε_half (le_trans h₁ h₂))
  have hsDeriv : ∀ t ∈ Set.uIcc ε (1 / 2), HasDerivAt s (jac t) t := by
    intro t ht
    have htI : t ∈ Icc ε (1 / 2) := huIcc t ht
    have hden' : 1 - t ≠ 0 := hden t htI
    have hquot := (hasDerivAt_id t).div
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)) hden'
    convert hquot using 1
    · ext x
      simp [s, div_eq_mul_inv]
    · simp only [id_eq]
      dsimp [jac]
      field_simp [hden']
      ring
  have hjac_cont : ContinuousOn jac (Set.uIcc ε (1 / 2)) := by
    have hsq : ContinuousOn (fun t : ℝ => (1 - t) ^ 2) (Set.uIcc ε (1 / 2)) :=
      ((continuous_const.sub continuous_id).continuousOn).pow 2
    exact hsq.inv₀ (fun t ht => pow_ne_zero 2 (hden t (huIcc t ht)))
  have hsendle : s ε ≤ s (1 / 2) := by
    have hεden : 0 < 1 - ε := by linarith
    have hsεeq : s ε = ε / (1 - ε) := rfl
    have hsHeq : s (1 / 2) = 1 := by norm_num [s]
    rw [hsεeq, hsHeq]
    apply (div_le_iff₀ hεden).2
    linarith
  have hsub :
      (∫ t in Icc ε (1 / 2), W (s t) * jac t ∂volume) =
        ∫ u in Icc (s ε) (s (1 / 2)), W u ∂volume := by
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
    rw [← intervalIntegral.integral_of_le hε_half.le,
      ← intervalIntegral.integral_of_le hsendle]
    exact intervalIntegral.integral_comp_mul_deriv hsDeriv
      hjac_cont hW_cont
  have hfactor (t : ℝ) (ht : t ∈ Icc ε (1 / 2)) :
      (1 - t)⁻¹ ^ (d - 1) ≤ (2 : ℝ) ^ (d - 1) := by
    have hpos : 0 < 1 - t := by linarith [ht.2]
    have hbase : 0 ≤ (1 - t)⁻¹ := (inv_nonneg.mpr hpos.le)
    have hbase_le : (1 - t)⁻¹ ≤ 2 := by
      have h' : 1 / (1 - t) ≤ 2 := by
        apply (div_le_iff₀ hpos).2
        linarith [ht.2]
      simpa only [one_div] using h'
    exact pow_le_pow_left₀ hbase hbase_le (d - 1)
  have hs_cont : ContinuousOn s (Icc ε (1 / 2)) := by
    dsimp [s]
    exact continuous_id.continuousOn.div
      (continuous_const.sub continuous_id).continuousOn (fun t ht => hden t ht)
  have hinv_cont : ContinuousOn (fun t : ℝ => (1 - t)⁻¹) (Icc ε (1 / 2)) := by
    exact (continuous_const.sub continuous_id).continuousOn.inv₀ (fun t ht => hden t ht)
  have hjac_I : ContinuousOn jac (Icc ε (1 / 2)) := by
    have hsq : ContinuousOn (fun t : ℝ => (1 - t) ^ 2) (Icc ε (1 / 2)) :=
      ((continuous_const.sub continuous_id).continuousOn).pow 2
    exact hsq.inv₀ (fun t ht => pow_ne_zero 2 (hden t ht))
  have hleft_cont : ContinuousOn
      (fun t => (1 - t)⁻¹ ^ (d - 1) * W (s t) * jac t) (Icc ε (1 / 2)) := by
    exact (hinv_cont.pow (d - 1)).mul (hW_cont.comp_continuousOn hs_cont) |>.mul hjac_I
  have hright_cont : ContinuousOn (fun t => W (s t) * jac t) (Icc ε (1 / 2)) := by
    exact (hW_cont.comp_continuousOn hs_cont).mul hjac_I
  have hleft_int : IntegrableOn
      (fun t => (1 - t)⁻¹ ^ (d - 1) * W (s t) * jac t) (Icc ε (1 / 2)) volume :=
    hleft_cont.integrableOn_compact isCompact_Icc
  have hright_int : IntegrableOn (fun t => W (s t) * jac t) (Icc ε (1 / 2)) volume :=
    hright_cont.integrableOn_compact isCompact_Icc
  have hbound :
      ∫ t in Icc ε (1 / 2),
        (1 - t)⁻¹ ^ (d - 1) * W (s t) * jac t ∂volume ≤
        (2 : ℝ) ^ (d - 1) * ∫ t in Icc ε (1 / 2), W (s t) * jac t ∂volume := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on hleft_int (hright_int.const_mul ((2 : ℝ) ^ (d - 1)))
      isCompact_Icc.measurableSet
    · intro t ht
      have hjac_nonneg : 0 ≤ jac t := by
        dsimp [jac]
        positivity
      have hpos : 0 ≤ W (s t) * jac t := mul_nonneg (hW_nonneg _) hjac_nonneg
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right (hfactor t ht) hpos
  have htarget_bound :
      ∫ t in Icc ε (1 / 2), W (s t) * jac t ∂volume ≤ L := by
    have hmono := setIntegral_mono_set hW_int (ae_of_all _ hW_nonneg)
      (ae_of_all volume htargetI)
    calc
      ∫ t in Icc ε (1 / 2), W (s t) * jac t ∂volume =
          ∫ t in Icc (s ε) (s (1 / 2)), W t ∂volume := hsub
      _ ≤ ∫ t in Ioi (0 : ℝ), W t ∂volume := hmono
      _ ≤ L := hW_bound
  calc
    ∫ t in Icc ε (1 / 2),
        (1 - t)⁻¹ ^ (d - 1) * W (t / (1 - t)) * (1 - t)⁻¹ ^ 2 ∂volume
      = ∫ t in Icc ε (1 / 2),
          (1 - t)⁻¹ ^ (d - 1) * W (s t) * jac t ∂volume := by
            apply integral_congr_ae
            filter_upwards with t
            simp [s, jac, inv_pow]
    _ ≤ (2 : ℝ) ^ (d - 1) * ∫ t in Icc ε (1 / 2), W (s t) * jac t ∂volume := hbound
    _ ≤ (2 : ℝ) ^ (d - 1) * L := by
      exact mul_le_mul_of_nonneg_left htarget_bound (by positivity)

private theorem bog_integral_weight_bound
    (F : ℝ → ℂ) (A L₁ L₂ : ℝ) (hA : 0 < A) (hF : Continuous F) (hsmall : ∀ t, ‖F t‖ ≤ L₁)
    (htail : ∀ t, 0 < t → (A * t) ^ 2 * ‖F t‖ ≤ L₂) :
    IntegrableOn (fun t => A * ‖F t‖) (Ioi (0 : ℝ)) volume ∧
      ∫ t in Ioi (0 : ℝ), A * ‖F t‖ ∂volume ≤ L₁ + L₂ := by
  let c : ℝ := A⁻¹
  let w : ℝ → ℝ := fun t => A * ‖F t‖
  let g : ℝ → ℝ := fun t => (L₂ / A) * (t⁻¹) ^ 2
  have hc : 0 < c := inv_pos.mpr hA
  have hwc : Continuous w := by fun_prop
  have htailPoint (t : ℝ) (ht : 0 < t) : w t ≤ g t := by
    have hden : 0 < A * t ^ 2 := mul_pos hA (sq_pos_of_pos ht)
    have hq : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg (le_of_lt ht), Real.rpow_two]
    have hineq : w t ≤ L₂ / (A * t ^ 2) := by
      apply (le_div_iff₀ hden).2
      dsimp [w]
      nlinarith [htail t ht]
    calc
      w t ≤ L₂ / (A * t ^ 2) := hineq
      _ = g t := by
        dsimp [g]
        field_simp [ne_of_gt hA, ne_of_gt ht]
  have hpow : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi c) volume :=
    integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hc
  have hpow' : Integrable (fun t : ℝ => t ^ (-2 : ℝ)) (volume.restrict (Ioi c)) := hpow
  have hmajor : Integrable (fun t : ℝ => (L₂ / A) * t ^ (-2 : ℝ))
      (volume.restrict (Ioi c)) := hpow'.const_mul (L₂ / A)
  have hg : IntegrableOn g (Ioi c) volume := by
    apply hmajor.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp [g]
    rw [Real.rpow_neg (le_of_lt (lt_trans hc ht)), Real.rpow_two]
    simp [inv_pow]
  have hwTail : IntegrableOn w (Ioi c) volume := by
    apply hg.mono'
    · exact hwc.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hA.le (norm_nonneg _))]
      exact htailPoint t (lt_trans hc ht)
  have hwLow : IntegrableOn w (Ioc 0 c) volume := by
    apply (hwc.continuousOn.integrableOn_compact isCompact_Icc).mono_set
    exact Ioc_subset_Icc_self
  have hwAll : IntegrableOn w (Ioi 0) volume := by
    rw [← Ioc_union_Ioi_eq_Ioi hc.le]
    exact hwLow.union hwTail
  have hwInterval : IntervalIntegrable w volume 0 c :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hc.le).2 hwLow
  have hconstInterval : IntervalIntegrable (fun _ : ℝ => A * L₁) volume 0 c :=
    intervalIntegrable_const
  have hlow : ∫ t in (0 : ℝ)..c, w t ∂volume ≤ L₁ := by
    calc
      ∫ t in (0 : ℝ)..c, w t ∂volume ≤
          ∫ t in (0 : ℝ)..c, (A * L₁) ∂volume :=
        intervalIntegral.integral_mono_on hc.le hwInterval hconstInterval (by
          intro t ht
          dsimp [w]
          exact mul_le_mul_of_nonneg_left (hsmall t) hA.le)
      _ = L₁ := by
        rw [intervalIntegral.integral_const]
        simp only [sub_zero, smul_eq_mul]
        dsimp [c]
        field_simp [ne_of_gt hA]
  have htailInt : ∫ t in Ioi c, w t ∂volume ≤ L₂ := by
    have hmono := integral_mono_ae (μ := volume.restrict (Ioi c)) hwTail hg
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact htailPoint t (lt_trans hc ht))
    have hpowIntegral : ∫ t in Ioi c, t ^ (-2 : ℝ) ∂volume = c⁻¹ := by
      rw [integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hc]
      norm_num [Real.rpow_neg_one]
    have hinvIntegral : ∫ t in Ioi c, (t⁻¹) ^ 2 ∂volume = c⁻¹ := by
      calc
        ∫ t in Ioi c, (t⁻¹) ^ 2 ∂volume = ∫ t in Ioi c, t ^ (-2 : ℝ) ∂volume := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have htpos : 0 < t := lt_trans hc ht
          rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num,
            Real.rpow_neg (le_of_lt htpos), Real.rpow_two]
          simp [inv_pow]
        _ = c⁻¹ := hpowIntegral
    calc
      ∫ t in Ioi c, w t ∂volume ≤ ∫ t in Ioi c, g t ∂volume := hmono
      _ = (L₂ / A) * ∫ t in Ioi c, (t⁻¹) ^ 2 ∂volume := by
        rw [MeasureTheory.integral_const_mul]
      _ = L₂ := by
        rw [hinvIntegral]
        dsimp [c]
        field_simp [ne_of_gt hA]
  have hsplit := intervalIntegral.integral_interval_add_Ioi hwAll hwTail
  constructor
  · exact hwAll
  · calc
      ∫ t in Ioi (0 : ℝ), w t ∂volume =
          (∫ t in (0 : ℝ)..c, w t ∂volume) + ∫ t in Ioi c, w t ∂volume := hsplit.symm
      _ ≤ L₁ + L₂ := add_le_add hlow htailInt

private theorem bogShortTimeFourier_second_decay
    {d : ℕ} (φ : GKEK.Pos d → ℝ) (hφ_smooth : ContDiff ℝ ∞ φ)
    (hφ_compact : HasCompactSupport φ) (j : Fin d) (ξ : GKEK.Pos d) :
    (2 * Real.pi * |ξ j|) ^ 2 * ‖bogShortTimeFourier φ ξ‖ ≤
      ∫ x, |bogDirectionDerivative j (bogDirectionDerivative j φ) x| ∂volume := by
  let Dφ := bogDirectionDerivative j φ
  let D2φ := bogDirectionDerivative j Dφ
  let e : GKEK.Pos d := EuclideanSpace.single j 1
  have hDφ_smooth : ContDiff ℝ ∞ Dφ := bogDirectionDerivative_smooth φ hφ_smooth j
  have hDφ_compact : HasCompactSupport Dφ := bogDirectionDerivative_compact φ hφ_compact j
  have hD2φ_smooth : ContDiff ℝ ∞ D2φ := bogDirectionDerivative_smooth Dφ hDφ_smooth j
  have hD2φ_compact : HasCompactSupport D2φ := bogDirectionDerivative_compact Dφ hDφ_compact j
  have hcoef : ‖2 * Real.pi * Complex.I * (inner ℝ ξ e : ℂ)‖ = 2 * Real.pi * |ξ j| := by
    simp [EuclideanSpace.inner_single_right, e]
  calc
    (2 * Real.pi * |ξ j|) ^ 2 * ‖bogShortTimeFourier φ ξ‖ =
        ‖(2 * Real.pi * Complex.I * (inner ℝ ξ e : ℂ)) ^ 2 *
          bogShortTimeFourier φ ξ‖ := by rw [norm_mul, norm_pow, hcoef]
    _ = ‖bogShortTimeFourier D2φ ξ‖ := by
      rw [bogFourier_secondDirectional_eq φ hφ_smooth hφ_compact j ξ]
    _ ≤ ∫ x, |D2φ x| ∂volume :=
      bogShortTimeFourier_norm_le_integral D2φ hD2φ_smooth.continuous hD2φ_compact ξ

private theorem bogShortTimeFourier_weight_integrable
    {d : ℕ} (j : Fin d) (φ : GKEK.Pos d → ℝ)
    (hφ_smooth : ContDiff ℝ ∞ φ) (hφ_compact : HasCompactSupport φ)
    (ξ : GKEK.Pos d) :
    IntegrableOn (fun t => 2 * Real.pi * |ξ j| *
      ‖bogShortTimeFourier φ (t • ξ)‖) (Ioi (0 : ℝ)) volume := by
  let A : ℝ := 2 * Real.pi * |ξ j|
  let F : ℝ → ℂ := fun t => bogShortTimeFourier φ (t • ξ)
  by_cases hξ : ξ j = 0
  · simp [hξ]
  · have hA : 0 < A := by
      dsimp [A]
      exact mul_pos (by positivity) (abs_pos.mpr hξ)
    have hFcont : Continuous F := by
      let φC : GKEK.Pos d → ℂ := fun x => (φ x : ℂ)
      have hφC_smooth : ContDiff ℝ ∞ φC := by
        change ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ)
        exact Complex.ofRealCLM.contDiff.comp hφ_smooth
      have hφC_compact : HasCompactSupport φC :=
        hφ_compact.comp_left Complex.ofRealCLM.map_zero
      have hFT : Continuous (fun η : GKEK.Pos d =>
          (𝓕 (hφC_compact.toSchwartzMap hφC_smooth)) η) := by fun_prop
      have hEq : F = fun t =>
          (𝓕 (hφC_compact.toSchwartzMap hφC_smooth)) (t • ξ) := by
        funext t
        exact bogShortTimeFourier_eq_fourier φ hφ_smooth hφ_compact (t • ξ)
      rw [hEq]
      fun_prop
    have hsmall : ∀ t, ‖F t‖ ≤ ∫ x, |φ x| ∂volume := by
      intro t
      dsimp [F]
      exact bogShortTimeFourier_norm_le_integral φ hφ_smooth.continuous hφ_compact (t • ξ)
    have htail : ∀ t, 0 < t → (A * t) ^ 2 * ‖F t‖ ≤
        ∫ x, |bogDirectionDerivative j (bogDirectionDerivative j φ) x| ∂volume := by
      intro t ht
      have hdecay := bogShortTimeFourier_second_decay φ hφ_smooth hφ_compact j (t • ξ)
      have hcoord : (t • ξ) j = t * ξ j := by simp
      have hfactor : 2 * Real.pi * |(t • ξ) j| = A * t := by
        rw [hcoord]
        dsimp [A]
        rw [abs_mul, abs_of_pos ht]
        ring
      dsimp [F]
      rw [← hfactor]
      exact hdecay
    have hbound := bog_integral_weight_bound F A
      (∫ x, |φ x| ∂volume)
      (∫ x, |bogDirectionDerivative j (bogDirectionDerivative j φ) x| ∂volume)
      hA hFcont hsmall htail
    exact hbound.1

private theorem bog_integral_affine_substitution
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (a : ℝ) (ha : 0 < a) (c : E) (f : E → ℂ) :
    ∫ x, f (a⁻¹ • (x - c)) ∂(volume : Measure E) =
      a ^ Module.finrank ℝ E * ∫ z, f z ∂volume := by
  have htrans (F : E → ℂ) :
      ∫ x, F (x - c) ∂(volume : Measure E) = ∫ x, F x ∂volume := by
    let e : MeasurableEquiv E E := (Homeomorph.addRight (-c)).toMeasurableEquiv
    calc
      ∫ x, F (x - c) ∂(volume : Measure E) = ∫ x, F (e x) ∂volume := by
        congr 1
        funext x
        simp [e, sub_eq_add_neg]
      _ = ∫ x, F x ∂Measure.map e volume :=
        (MeasureTheory.integral_map_equiv e F).symm
      _ = ∫ x, F x ∂volume := by
        rw [show Measure.map e volume = volume from by
          change Measure.map (fun x : E => x + -c) volume = volume
          exact MeasureTheory.map_add_right_eq_self volume (-c)]
  calc
    ∫ x, f (a⁻¹ • (x - c)) ∂volume = ∫ x, f (a⁻¹ • x) ∂volume :=
      htrans (fun x => f (a⁻¹ • x))
    _ = |((a⁻¹) ^ Module.finrank ℝ E)⁻¹| • ∫ z, f z ∂volume :=
      MeasureTheory.Measure.integral_comp_smul volume f a⁻¹
    _ = a ^ Module.finrank ℝ E * ∫ z, f z ∂volume := by
      rw [abs_of_pos (by positivity : 0 < ((a⁻¹) ^ Module.finrank ℝ E)⁻¹)]
      simp [inv_pow]



/-- The Fourier multiplier weight in the short time fourier bound step in the proof of the Bogovskii
right inverse on a cube is integrable with uniform bound `L`. -/
theorem bc_bog_short_time_fourier_weight_bound
    {d : ℕ} (hd : 0 < d) (j : Fin d) (φ : GKEK.Pos d → ℝ)
    (hφ_smooth : ContDiff ℝ ∞ φ) (hφ_compact : HasCompactSupport φ) :
    let phiHat : GKEK.Pos d → ℂ := fun ξ =>
      ∫ x, (φ x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) ∂volume
    let L : ℝ :=
      (∫ x, |φ x| ∂volume) +
        ∫ x, |fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single j 1))
          x (EuclideanSpace.single j 1)| ∂volume
    let b : ℝ → GKEK.Pos d → ℝ := fun t ξ =>
      2 * Real.pi * |ξ j| * ‖phiHat (t • ξ)‖
    ∀ ξ, ∫ t in Set.Ioi (0 : ℝ), b t ξ ∂volume ≤ L := by
  have _hdUsed := hd
  dsimp only
  intro ξ
  let phiHat : GKEK.Pos d → ℂ := fun η => bogShortTimeFourier φ η
  let L₁ : ℝ := ∫ x, |φ x| ∂volume
  let L₂ : ℝ :=
    ∫ x, |fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single j 1))
      x (EuclideanSpace.single j 1)| ∂volume
  let A : ℝ := 2 * Real.pi * |ξ j|
  let F : ℝ → ℂ := fun t => phiHat (t • ξ)
  by_cases hξ : ξ j = 0
  · have hL₁ : 0 ≤ L₁ := by
      dsimp [L₁]
      positivity
    have hL₂ : 0 ≤ L₂ := by
      dsimp [L₂]
      positivity
    simpa [phiHat, A, F, L₁, L₂, hξ] using add_nonneg hL₁ hL₂
  · have hA : 0 < A := by
      dsimp [A]
      exact mul_pos (by positivity) (abs_pos.mpr hξ)
    have hFcont : Continuous F := by
      let φC : GKEK.Pos d → ℂ := fun x => (φ x : ℂ)
      have hφC_smooth : ContDiff ℝ ∞ φC := by
        change ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ)
        exact Complex.ofRealCLM.contDiff.comp hφ_smooth
      have hφC_compact : HasCompactSupport φC :=
        hφ_compact.comp_left Complex.ofRealCLM.map_zero
      have hFT : Continuous (fun η : GKEK.Pos d =>
          (𝓕 (hφC_compact.toSchwartzMap hφC_smooth)) η) := by fun_prop
      have hEq : F = fun t => (𝓕 (hφC_compact.toSchwartzMap hφC_smooth)) (t • ξ) := by
        funext t
        exact bogShortTimeFourier_eq_fourier φ hφ_smooth hφ_compact (t • ξ)
      rw [hEq]
      fun_prop
    have hsmall : ∀ t, ‖F t‖ ≤ L₁ := by
      intro t
      dsimp [F, phiHat, L₁]
      exact bogShortTimeFourier_norm_le_integral φ hφ_smooth.continuous hφ_compact (t • ξ)
    have htail : ∀ t, 0 < t → (A * t) ^ 2 * ‖F t‖ ≤ L₂ := by
      intro t ht
      have hdecay := bogShortTimeFourier_second_decay φ hφ_smooth hφ_compact j (t • ξ)
      have hcoord : (t • ξ) j = t * ξ j := by simp
      have hfactor : 2 * Real.pi * |(t • ξ) j| = A * t := by
        rw [hcoord]
        dsimp [A]
        rw [abs_mul, abs_of_pos ht]
        ring
      dsimp [F, phiHat, L₂]
      rw [← hfactor]
      exact hdecay
    have hbound := bog_integral_weight_bound F A L₁ L₂ hA hFcont hsmall htail
    have hhatEq : ∀ η : GKEK.Pos d,
        (∫ x, (φ x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I *
          (inner ℝ x η : ℂ)) ∂volume) = bogShortTimeFourier φ η := by
      intro η
      unfold bogShortTimeFourier
      apply integral_congr_ae
      filter_upwards with x
      congr 1
    calc
      ∫ t in Set.Ioi (0 : ℝ), 2 * Real.pi * |ξ j| *
          ‖(∫ x, (φ x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I *
            (inner ℝ x (t • ξ) : ℂ)) ∂volume)‖ ∂volume
        = ∫ t in Set.Ioi (0 : ℝ), A * ‖F t‖ ∂volume := by
            apply integral_congr_ae
            filter_upwards with t
            rw [hhatEq]
      _ ≤ L₁ + L₂ := hbound.2


private theorem bog_fixed_t_fourier
    {d : ℕ} (t : ℝ) (ht : 0 < t) (φ g : GKEK.Pos d → ℝ)
    (hφ_cont : Continuous φ) (hφ_compact : HasCompactSupport φ)
    (hg_cont : Continuous g) (hg_compact : HasCompactSupport g)
    (ξ : GKEK.Pos d) :
    ∫ x, ((∫ y, φ (y + t⁻¹ • (x-y)) * g y ∂volume : ℝ) / t ^ d : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) ∂volume =
      bogShortTimeFourier φ (t • ξ) * bogShortTimeFourier g ((1-t) • ξ) := by
  classical
  let phase : GKEK.Pos d → ℂ := fun x =>
    Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ))
  let F : GKEK.Pos d × GKEK.Pos d → ℂ := fun p =>
    (φ (p.2 + t⁻¹ • (p.1-p.2)) : ℂ) * (g p.2 : ℂ) * phase p.1
  let K : Set (GKEK.Pos d × GKEK.Pos d) :=
    Set.image (fun p : GKEK.Pos d × GKEK.Pos d =>
      ((1-t) • p.1 + t • p.2, p.1)) (tsupport g ×ˢ tsupport φ)
  have hK : IsCompact K := by
    exact (hg_compact.isCompact.prod hφ_compact.isCompact).image (by fun_prop)
  have hFcont : Continuous F := by
    dsimp [F, phase]
    fun_prop
  have hFsupport : Function.support F ⊆ K := by
    apply Function.support_subset_iff'.2
    intro p hp
    rcases p with ⟨x,y⟩
    dsimp [F, K] at hp ⊢
    by_contra hF
    have hFne : (φ (y + t⁻¹ • (x-y)) : ℂ) * (g y : ℂ) * phase x ≠ 0 := by
      simpa [F] using hF
    have hg : g y ≠ 0 := by
      intro hzero
      apply hFne
      simp [hzero]
    have hφ : φ (y + t⁻¹ • (x-y)) ≠ 0 := by
      intro hzero
      apply hFne
      simp [hzero]
    have hy : y ∈ tsupport g := by
      by_contra hnot
      exact hg (image_eq_zero_of_notMem_tsupport hnot)
    have hz : y + t⁻¹ • (x-y) ∈ tsupport φ := by
      by_contra hnot
      exact hφ (image_eq_zero_of_notMem_tsupport hnot)
    have hmap : ((1-t) • y + t • (y + t⁻¹ • (x-y)), y) = (x,y) := by
      congr 1
      calc
        (1-t) • y + t • (y + t⁻¹ • (x-y)) =
            ((1-t)+t) • y + (t*t⁻¹) • (x-y) := by module
        _ = x := by simp [ht.ne']
    exact hp ⟨(y, y + t⁻¹ • (x-y)), ⟨hy,hz⟩, hmap⟩
  have hFcompact : HasCompactSupport F := HasCompactSupport.of_support_subset_isCompact hK hFsupport
  have hFint : Integrable F (volume.prod volume) :=
    hFcont.integrable_of_hasCompactSupport hFcompact
  have hswap := MeasureTheory.integral_prod_swap (μ := volume) (ν := volume) F
  have hprod := MeasureTheory.integral_prod F hFint
  have hprodR := MeasureTheory.integral_prod_symm F hFint
  have houter : ∀ y, ∫ x, F (x,y) ∂volume =
      (t ^ d : ℂ) * bogShortTimeFourier φ (t • ξ) *
      ((g y : ℂ) * phase ((1-t) • y)) := by
    intro y
    let c : GKEK.Pos d := (1-t) • y
    let f : GKEK.Pos d → ℂ := fun z =>
      (φ z : ℂ) * Complex.exp (-2 * Real.pi * Complex.I *
        (inner ℝ (c + t • z) ξ : ℂ))
    have harg (x : GKEK.Pos d) :
        y + t⁻¹ • (x-y) = t⁻¹ • (x-c) := by
      dsimp [c]
      calc
        y + t⁻¹ • (x-y) = t⁻¹ • (x - (1-t) • y) := by
          calc
            y + t⁻¹ • (x-y) = t⁻¹ • (t • y + (x-y)) := by
              simp [smul_add, smul_smul, ht.ne']
            _ = t⁻¹ • (x - (1-t) • y) := by congr 1; module
        _ = t⁻¹ • (x-c) := rfl
    calc
      ∫ x, F (x,y) ∂volume = ∫ x, f (t⁻¹ • (x-c)) * (g y : ℂ) ∂volume := by
        apply integral_congr_ae
        filter_upwards with x
        have hx : c + t • (t⁻¹ • (x-c)) = x := by
          rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
          simp
        have hphaseX : phase x = phase (c + t • (t⁻¹ • (x-c))) := by
          rw [hx]
        simp only [F, f, harg]
        rw [hphaseX]
        dsimp [phase]
        ring
      _ = (g y : ℂ) * ∫ x, f (t⁻¹ • (x-c)) ∂volume := by
        rw [integral_mul_const]
        simp [mul_comm]
      _ = (g y : ℂ) * ((t : ℂ) ^ d * ∫ z, f z ∂volume) := by
        rw [bog_integral_affine_substitution t ht c f]
        rw [show Module.finrank ℝ (GKEK.Pos d) = d by
          change Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d
          exact finrank_euclideanSpace_fin]
      _ = (t ^ d : ℂ) * bogShortTimeFourier φ (t • ξ) * ((g y : ℂ) * phase ((1-t) • y)) := by
        have hphase (z : GKEK.Pos d) :
            phase (c + t • z) = phase c *
              Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ z (t • ξ) : ℂ)) := by
          have hi : inner ℝ (c + t • z) ξ =
              (1-t) * inner ℝ y ξ + t * inner ℝ z ξ := by
            change inner ℝ ((1-t) • y + t • z) ξ = _
            rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
          have hc : inner ℝ c ξ = (1-t) * inner ℝ y ξ := by
            dsimp [c]
            rw [real_inner_smul_left]
          dsimp [phase]
          rw [hi, hc, real_inner_smul_right]
          push_cast
          rw [show -2 * Real.pi * Complex.I *
                ((1-t) * (inner ℝ y ξ : ℂ) + t * (inner ℝ z ξ : ℂ)) =
              (-2 * Real.pi * Complex.I * ((1-t) * (inner ℝ y ξ : ℂ))) +
                (-2 * Real.pi * Complex.I * (t * (inner ℝ z ξ : ℂ))) by ring]
          rw [Complex.exp_add]
        have hfactor : ∫ z, f z ∂volume =
            phase c * ∫ z, (φ z : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ z (t • ξ) : ℂ)) ∂volume := by
          dsimp [f]
          rw [← integral_const_mul]
          apply integral_congr_ae
          filter_upwards with z
          change (φ z : ℂ) * phase (c + t • z) = _
          rw [hphase]
          ring
        rw [hfactor]
        simp only [bogShortTimeFourier]
        ac_rfl
  have hinner (x : GKEK.Pos d) :
      (↑(∫ y, φ (y + t⁻¹ • (x-y)) * g y ∂volume) / ↑(t ^ d) : ℂ) * phase x =
        (↑(t ^ d)⁻¹ : ℂ) * ∫ y, F (x,y) ∂volume := by
    have hrealInt : Integrable (fun y => φ (y + t⁻¹ • (x-y)) * g y) volume := by
      have hc : Continuous (fun y => φ (y + t⁻¹ • (x-y)) * g y) := by fun_prop
      have hs : HasCompactSupport (fun y => φ (y + t⁻¹ • (x-y)) * g y) := by
        exact hg_compact.mul_left
      exact hc.integrable_of_hasCompactSupport hs
    have hcast :
        ∫ y, ((φ (y + t⁻¹ • (x-y)) * g y : ℝ) : ℂ) ∂volume =
          ↑(∫ y, φ (y + t⁻¹ • (x-y)) * g y ∂volume) := by
      exact ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hrealInt
    calc
      _ = (↑(t ^ d)⁻¹ : ℂ) *
          (↑(∫ y, φ (y + t⁻¹ • (x-y)) * g y ∂volume) * phase x) := by
            push_cast
            field_simp [ne_of_gt ht]
      _ = (↑(t ^ d)⁻¹ : ℂ) * ∫ y, F (x,y) ∂volume := by
        congr 1
        dsimp [F, phase]
        rw [integral_mul_const, ← hcast]
        congr 1
        apply integral_congr_ae
        filter_upwards with y
        simp only [Complex.ofReal_mul]
  change (∫ x, ((∫ y, φ (y + t⁻¹ • (x-y)) * g y ∂volume) / t ^ d : ℂ) * phase x ∂volume) = _
  calc
    ∫ x, ((∫ y, φ (y + t⁻¹ • (x-y)) * g y ∂volume) / t ^ d : ℂ) * phase x ∂volume =
        ∫ x, (↑(t ^ d)⁻¹ : ℂ) * ∫ y, F (x,y) ∂volume ∂volume := by
          apply integral_congr_ae
          filter_upwards with x
          rw [← Complex.ofReal_pow t d]
          rw [hinner x]
    _ = (↑(t ^ d)⁻¹ : ℂ) * ∫ x, ∫ y, F (x,y) ∂volume ∂volume := by
          rw [integral_const_mul]
    _ = (↑(t ^ d)⁻¹ : ℂ) * ∫ y, ∫ x, F (x,y) ∂volume ∂volume := by
          rw [hprod.symm, hprodR]
    _ = (↑(t ^ d)⁻¹ : ℂ) * ∫ y,
        (↑(t ^ d) : ℂ) * bogShortTimeFourier φ (t • ξ) *
          ((g y : ℂ) * phase ((1-t) • y)) ∂volume := by
          apply congrArg (fun z : ℂ => (↑(t ^ d)⁻¹ : ℂ) * z)
          apply integral_congr_ae
          filter_upwards with y
          have hy := houter y
          rw [← Complex.ofReal_pow t d] at hy
          exact hy
    _ = bogShortTimeFourier φ (t • ξ) * bogShortTimeFourier g ((1-t) • ξ) := by
          rw [integral_const_mul]
          have hphaseg : ∫ y, (g y : ℂ) * phase ((1-t) • y) ∂volume =
              bogShortTimeFourier g ((1-t) • ξ) := by
            apply integral_congr_ae
            filter_upwards with y
            simp [phase, real_inner_smul_left, real_inner_smul_right]
          rw [hphaseg]
          push_cast
          field_simp [ne_of_gt ht]




private theorem bog_average_fourier_formula
    {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (φ g : GKEK.Pos d → ℝ) (hφ_cont : Continuous φ)
    (hφ_compact : HasCompactSupport φ) (hg_cont : Continuous g)
    (hg_compact : HasCompactSupport g)
    (hg_support : tsupport g ⊆
      {x : GKEK.Pos d | ∀ i : Fin d, |x i| < 1 / 2}) (ξ : GKEK.Pos d) :
    let Q : Set (GKEK.Pos d) := {x | ∀ i : Fin d, |x i| < 1 / 2}
    let I : Set ℝ := Set.Icc ε (1 / 2)
    let V : Set ℝ → (GKEK.Pos d → ℝ) → (GKEK.Pos d → ℝ) → GKEK.Pos d → ℝ :=
      fun J profile h x =>
        ∫ t in J, (∫ y in Q, profile (y + t⁻¹ • (x-y)) * h y ∂volume) / t ^ d ∂volume
    bogShortTimeFourier (V I φ g) ξ =
      ∫ t in I, bogShortTimeFourier φ (t • ξ) *
        bogShortTimeFourier g ((1-t) • ξ) ∂volume := by
  classical
  dsimp only
  let I : Set ℝ := Set.Icc ε (1 / 2)
  let Q : Set (GKEK.Pos d) := {x | ∀ i : Fin d, |x i| < 1 / 2}
  let V : Set ℝ → (GKEK.Pos d → ℝ) → (GKEK.Pos d → ℝ) → GKEK.Pos d → ℝ :=
    fun J profile h x =>
      ∫ t in J, (∫ y in Q, profile (y + t⁻¹ • (x-y)) * h y ∂volume) / t ^ d ∂volume
  let r : ℝ → ℝ := fun t => (max t ε)⁻¹
  let F : (ℝ × GKEK.Pos d) → GKEK.Pos d → ℝ := fun p y =>
    φ (y + r p.1 • (p.2-y)) * g y
  let B : ℝ × GKEK.Pos d → ℝ := fun p => ∫ y, F p y ∂volume
  let A : ℝ × GKEK.Pos d → ℝ := fun p => B p / (max p.1 ε) ^ d
  let H : ℝ × GKEK.Pos d → ℂ := fun p => (A p : ℂ) *
    Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ p.2 ξ : ℂ))
  let K : Set (GKEK.Pos d) := Set.image
    (fun p : ℝ × (GKEK.Pos d × GKEK.Pos d) =>
      (1-p.1) • p.2.1 + p.1 • p.2.2)
    (I ×ˢ (tsupport g ×ˢ tsupport φ))
  have hIcompact : IsCompact I := isCompact_Icc
  have hK : IsCompact K := by
    apply (hIcompact.prod (hg_compact.isCompact.prod hφ_compact.isCompact)).image
    fun_prop
  have hFcont : Continuous F.uncurry := by
    dsimp [F]
    have hr : Continuous r := by
      dsimp [r]
      have hm : Continuous (fun t : ℝ => max t ε) := by fun_prop
      exact hm.inv₀ (fun t => ne_of_gt (lt_max_of_lt_right hε))
    fun_prop
  have hBsupport : B = fun p => ∫ y in tsupport g, F p y ∂volume := by
    funext p
    dsimp [B]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    simp [F, image_eq_zero_of_notMem_tsupport hy]
  have hBcont : Continuous B := by
    rw [hBsupport]
    exact continuous_parametric_integral_of_continuous hFcont hg_compact.isCompact
  have hAcont : Continuous A := by
    dsimp [A]
    have hden : Continuous (fun p : ℝ × GKEK.Pos d => (max p.1 ε) ^ d) := by fun_prop
    have hden_ne : ∀ (p : ℝ × GKEK.Pos d), (max p.1 ε) ^ d ≠ 0 := by
      intro p
      exact pow_ne_zero _ (ne_of_gt (lt_max_of_lt_right hε))
    exact hBcont.div hden hden_ne
  have hHcont : Continuous H := by
    dsimp [H]
    fun_prop
  have hmax (t : ℝ) (ht : t ∈ I) : max t ε = t :=
    max_eq_left (Set.mem_Icc.mp ht).1
  have hQ (t : ℝ) (x : GKEK.Pos d) :
      ∫ y in Q, φ (y + t⁻¹ • (x-y)) * g y ∂volume =
        ∫ y, φ (y + t⁻¹ • (x-y)) * g y ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hyts : y ∉ tsupport g := fun h => hy (hg_support h)
    simp [image_eq_zero_of_notMem_tsupport hyts]
  have hAeq (t : ℝ) (ht : t ∈ I) (x : GKEK.Pos d) :
      A (t,x) =
        (∫ y in Q, φ (y + t⁻¹ • (x-y)) * g y ∂volume) / t ^ d := by
    dsimp [A, B]
    rw [hmax t ht, hQ t x]
    congr 1
    apply integral_congr_ae
    filter_upwards with y
    simp [F, r, hmax t ht]
  have hHzero (t : ℝ) (ht : t ∈ I) (x : GKEK.Pos d) (hx : x ∉ K) : H (t,x) = 0 := by
    have hBzero : B (t,x) = 0 := by
      dsimp [B]
      apply integral_eq_zero_of_ae
      filter_upwards with y
      let z := y + t⁻¹ • (x-y)
      have hgy : g y = 0 ∨ g y ≠ 0 := eq_or_ne _ _
      rcases hgy with hgy | hgy
      · simp [F, hgy]
      · have hyts : y ∈ tsupport g :=
          subset_tsupport g (Function.mem_support.mpr hgy)
        have hφzero : φ z = 0 := by
          by_contra hφ
          have hzts : z ∈ tsupport φ :=
            subset_tsupport φ (Function.mem_support.mpr hφ)
          have htpos : 0 < t := lt_of_lt_of_le hε (Set.mem_Icc.mp ht).1
          have hmap : (1-t) • y + t • z = x := by
            dsimp [z]
            calc
              (1-t) • y + t • (y + t⁻¹ • (x-y)) =
                  ((1-t)+t) • y + (t*t⁻¹) • (x-y) := by module
              _ = x := by simp [ne_of_gt htpos]
          exact hx ⟨(t,(y,z)), ⟨ht,hyts,hzts⟩, hmap⟩
        have hφarg : φ (y + t⁻¹ • (x-y)) = 0 := by simpa [z] using hφzero
        simp [F, r, hmax t ht, hφarg]
    have hAzero : A (t,x) = 0 := by
      dsimp [A]
      rw [hBzero]
      simp
    simp [H, hAzero]
  have hHintOn : IntegrableOn H (I ×ˢ K) (volume.prod volume) :=
    hHcont.continuousOn.integrableOn_compact (hIcompact.prod hK)
  let μI : Measure ℝ := volume.restrict I
  let μK : Measure (GKEK.Pos d) := volume.restrict K
  have hHint : Integrable H (μI.prod μK) := by
    change Integrable H ((volume.restrict I).prod (volume.restrict K))
    rw [Measure.prod_restrict]
    exact hHintOn
  have hprod := MeasureTheory.integral_prod H hHint
  have hprodR := MeasureTheory.integral_prod_symm H hHint
  have hswap :
      (∫ t, ∫ x, H (t,x) ∂μK ∂μI) =
        ∫ x, ∫ t, H (t,x) ∂μI ∂μK := by
    calc
      _ = ∫ p, H p ∂(μI.prod μK) := hprod.symm
      _ = ∫ x, ∫ t, H (t,x) ∂μI ∂μK := hprodR
  have hTzero (x : GKEK.Pos d) (hx : x ∉ K) :
      ∫ t in I, H (t,x) ∂volume = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hHzero t ht x hx
  have hswapSet :
      (∫ x, ∫ t in I, H (t,x) ∂volume ∂volume) =
        ∫ t in I, ∫ x, H (t,x) ∂volume ∂volume := by
    calc
      _ = ∫ x in K, ∫ t in I, H (t,x) ∂volume ∂volume := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        exact hTzero x hx
      _ = ∫ x, ∫ t, H (t,x) ∂μI ∂μK := by
        simp [μI, μK]
      _ = ∫ t, ∫ x, H (t,x) ∂μK ∂μI := hswap.symm
      _ = ∫ t in I, ∫ x in K, H (t,x) ∂volume ∂volume := by
        simp [μI, μK]
      _ = ∫ t in I, ∫ x, H (t,x) ∂volume ∂volume := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        exact hHzero t ht x hx
  have hinner (x : GKEK.Pos d) :
      ((V I φ g x : ℝ) : ℂ) = ∫ t in I, (A (t,x) : ℂ) ∂volume := by
    have hAeqAll (t : ℝ) (ht : t ∈ I) :
        A (t,x) = (∫ y, φ (y + t⁻¹ • (x-y)) * g y ∂volume) / t ^ d := by
      rw [hAeq t ht x, hQ t x]
    have hAxcont : Continuous (fun t : ℝ => A (t,x)) :=
      hAcont.comp (continuous_id.prodMk continuous_const)
    have hrealint : Integrable (fun t : ℝ => A (t,x)) (volume.restrict I) := by
      exact hAxcont.continuousOn.integrableOn_compact hIcompact
    change ((∫ t in I, (∫ y in Q, φ (y + t⁻¹ • (x-y)) * g y ∂volume) / t ^ d ∂volume : ℝ) : ℂ) = _
    have hEqReal :
        (∫ t in I, (∫ y in Q, φ (y + t⁻¹ • (x-y)) * g y ∂volume) / t ^ d ∂volume) =
          ∫ t in I, A (t,x) ∂volume := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact (hAeq t ht x).symm
    rw [hEqReal]
    exact (ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hrealint).symm
  have hFourier :
      bogShortTimeFourier (V I φ g) ξ = ∫ x, ∫ t in I, H (t,x) ∂volume ∂volume := by
    unfold bogShortTimeFourier
    apply integral_congr_ae
    filter_upwards with x
    rw [hinner x]
    change (∫ t in I, (A (t,x) : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) =
      ∫ t in I, (A (t,x) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) ∂volume
    rw [← integral_mul_const]
  calc
    bogShortTimeFourier (V I φ g) ξ = ∫ x, ∫ t in I, H (t,x) ∂volume ∂volume := hFourier
    _ = ∫ t in I, ∫ x, H (t,x) ∂volume ∂volume := hswapSet
    _ = ∫ t in I, bogShortTimeFourier φ (t • ξ) *
          bogShortTimeFourier g ((1-t) • ξ) ∂volume := by
            apply integral_congr_ae
            filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
            have htpos : 0 < t := lt_of_lt_of_le hε (Set.mem_Icc.mp ht).1
            have hAeqAll (x : GKEK.Pos d) :
                A (t,x) =
                  (∫ y, φ (y + t⁻¹ • (x-y)) * g y ∂volume) / t ^ d := by
              rw [hAeq t ht x, hQ t x]
            simpa [H, bogShortTimeFourier, bogShortTimeFourier, hAeqAll] using
              bog_fixed_t_fourier t htpos φ g hφ_cont hφ_compact hg_cont hg_compact ξ

private theorem bog_frequency_weighted_cauchy
    {d : ℕ} (hd : 0 < d) (ε : ℝ) (hε : 0 < ε)
    (j : Fin d) (φ g : GKEK.Pos d → ℝ)
    (hφ_smooth : ContDiff ℝ ∞ φ) (hφ_compact : HasCompactSupport φ)
    (hg_smooth : ContDiff ℝ ∞ g) (hg_compact : HasCompactSupport g)
    (ξ : GKEK.Pos d) :
    ‖((2 * Real.pi * Complex.I) * (ξ j : ℂ)) *
        (∫ t in Icc ε (1 / 2),
          bogShortTimeFourier φ (t • ξ) *
            bogShortTimeFourier g ((1 - t) • ξ) ∂volume)‖ ^ 2 ≤
      ((∫ x, |φ x| ∂volume) +
        ∫ x, |bogDirectionDerivative j (bogDirectionDerivative j φ) x| ∂volume) *
        ∫ t in Icc ε (1 / 2),
          (2 * Real.pi * |ξ j| * ‖bogShortTimeFourier φ (t • ξ)‖) *
            ‖bogShortTimeFourier g ((1 - t) • ξ)‖ ^ 2 ∂volume := by
  let I : Set ℝ := Icc ε (1 / 2)
  let L : ℝ := (∫ x, |φ x| ∂volume) +
    ∫ x, |fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single j 1))
      x (EuclideanSpace.single j 1)| ∂volume
  let C : ℂ := (2 * Real.pi * Complex.I) * (ξ j : ℂ)
  let U : ℝ → ℂ := fun t => bogShortTimeFourier φ (t • ξ)
  let G : ℝ → ℂ := fun t => bogShortTimeFourier g ((1 - t) • ξ)
  let w : ℝ → ℝ := fun t => 2 * Real.pi * |ξ j| * ‖U t‖
  let q : ℝ → ℝ := fun t => ‖G t‖
  let z : ℝ → ℂ := fun t => C * U t * G t
  have hLnonneg : 0 ≤ L := by
    dsimp [L]
    positivity
  have hUcont : Continuous U := by
    dsimp [U]
    exact (bogShortTimeFourier_continuous φ hφ_smooth hφ_compact).comp (by fun_prop)
  have hGcont : Continuous G := by
    dsimp [G]
    exact (bogShortTimeFourier_continuous g hg_smooth hg_compact).comp (by fun_prop)
  have hwcont : Continuous w := by fun_prop
  have hqcont : Continuous q := by fun_prop
  have hzcont : Continuous z := by fun_prop
  have hwpos : ∀ t, 0 ≤ w t := by
    intro t
    dsimp [w]
    positivity
  have hqpos : ∀ t, 0 ≤ q t := by
    intro t
    dsimp [q]
    positivity
  have hCnorm : ‖C‖ = 2 * Real.pi * |ξ j| := by
    dsimp [C]
    rw [norm_mul, norm_mul]
    simp [Complex.norm_I, Complex.norm_real]
  have hznorm (t : ℝ) : ‖z t‖ = w t * q t := by
    dsimp [z, w, q, U, G]
    rw [norm_mul, norm_mul, hCnorm]
  have hweightInt : IntegrableOn w (Ioi (0 : ℝ)) volume := by
    dsimp [w, U]
    exact bogShortTimeFourier_weight_integrable j φ hφ_smooth hφ_compact ξ
  have hweightBound : ∫ t in Ioi (0 : ℝ), w t ∂volume ≤ L := by
    have h := bc_bog_short_time_fourier_weight_bound hd j φ hφ_smooth hφ_compact
    dsimp only at h
    specialize h ξ
    simpa [w, U, L, bogShortTimeFourier] using h
  have hI_to_Ioi : I ⊆ Ioi (0 : ℝ) := by
    intro t ht
    exact lt_of_lt_of_le hε ht.1
  have hweightI : ∫ t in I, w t ∂volume ≤ L := by
    calc
      ∫ t in I, w t ∂volume ≤ ∫ t in Ioi (0 : ℝ), w t ∂volume :=
        setIntegral_mono_set hweightInt (ae_of_all _ hwpos) (ae_of_all volume hI_to_Ioi)
      _ ≤ L := hweightBound
  have hzint : Integrable z (volume.restrict I) :=
    hzcont.continuousOn.integrableOn_compact isCompact_Icc
  have hnormInt :
      ‖∫ t in I, z t ∂volume‖ ≤ ∫ t in I, w t * q t ∂volume := by
    calc
      ‖∫ t in I, z t ∂volume‖ ≤ ∫ t in I, ‖z t‖ ∂volume := by
        exact norm_integral_le_integral_norm z
      _ = ∫ t in I, w t * q t ∂volume := by
        apply integral_congr_ae
        filter_upwards with t
        exact hznorm t
  have hnormRightNonneg : 0 ≤ ∫ t in I, w t * q t ∂volume := by
    apply integral_nonneg_of_ae
    filter_upwards with t
    exact mul_nonneg (hwpos t) (hqpos t)
  have hweighted := bog_weighted_cauchy_schwarz I isCompact_Icc w q
    hwcont hqcont hwpos hqpos
  have hpointSq :
      ‖∫ t in I, z t ∂volume‖ ^ 2 ≤
        (∫ t in I, w t ∂volume) * ∫ t in I, w t * q t ^ 2 ∂volume := by
    exact ((sq_le_sq₀ (norm_nonneg _) hnormRightNonneg).2 hnormInt).trans hweighted
  have hqSqNonneg : 0 ≤ ∫ t in I, w t * q t ^ 2 ∂volume := by
    apply integral_nonneg_of_ae
    filter_upwards with t
    exact mul_nonneg (hwpos t) (sq_nonneg _)
  have hconst :
      ∫ t in I, z t ∂volume = C * ∫ t in I, U t * G t ∂volume := by
    dsimp [z, U, G]
    calc
      ∫ t in I, C * bogShortTimeFourier φ (t • ξ) *
          bogShortTimeFourier g ((1 - t) • ξ) ∂volume =
        ∫ t in I, C * (bogShortTimeFourier φ (t • ξ) *
          bogShortTimeFourier g ((1 - t) • ξ)) ∂volume := by
            apply integral_congr_ae
            filter_upwards with t
            ring
      _ = C * ∫ t in I, bogShortTimeFourier φ (t • ξ) *
          bogShortTimeFourier g ((1 - t) • ξ) ∂volume := by
            exact integral_const_mul C _
  calc
    ‖C * (∫ t in I, U t * G t ∂volume)‖ ^ 2 =
        ‖∫ t in I, z t ∂volume‖ ^ 2 := by
          rw [← hconst]
    _ ≤ (∫ t in I, w t ∂volume) *
        ∫ t in I, w t * q t ^ 2 ∂volume := hpointSq
    _ ≤ L * ∫ t in I, w t * q t ^ 2 ∂volume :=
        mul_le_mul_of_nonneg_right hweightI hqSqNonneg

private theorem bog_weight_lintegral_scaling
    {d : ℕ} (j : Fin d) (phiHat gHat : GKEK.Pos d → ℂ) (t : ℝ)
    (ht : t ≤ 1 / 2) :
    ∫⁻ ξ, ENNReal.ofReal
        ((2 * Real.pi * |ξ j| * ‖phiHat (t • ξ)‖) *
          ‖gHat ((1 - t) • ξ)‖ ^ 2) ∂volume =
      ENNReal.ofReal ((1 - t)⁻¹ ^ (d + 1)) *
        ∫⁻ η, ENNReal.ofReal
          ((2 * Real.pi * |η j| * ‖phiHat ((t / (1 - t)) • η)‖) *
            ‖gHat η‖ ^ 2) ∂volume := by
  let a : ℝ := 1 - t
  let s : ℝ := t / (1 - t)
  have ha : 0 < a := by
    dsimp [a]
    linarith
  have hane : a ≠ 0 := ne_of_gt ha
  have harg (η : GKEK.Pos d) : t • (a⁻¹ • η) = s • η := by
    dsimp [a, s]
    rw [smul_smul]
    rfl
  have hweight (η : GKEK.Pos d) :
      2 * Real.pi * |(a⁻¹ • η) j| * ‖phiHat (t • (a⁻¹ • η))‖ =
        a⁻¹ * (2 * Real.pi * |η j| * ‖phiHat (s • η)‖) := by
    rw [show (a⁻¹ • η) j = a⁻¹ * η j by simp]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr ha.le), harg]
    ring
  let f : GKEK.Pos d → ENNReal := fun η => ENNReal.ofReal
      ((2 * Real.pi * |(a⁻¹ • η) j| * ‖phiHat (t • (a⁻¹ • η))‖) * ‖gHat η‖ ^ 2)
  have hscale := bog_lintegral_comp_smul a hane f
  have hscale' :
      ∫⁻ ξ, ENNReal.ofReal
          ((2 * Real.pi * |ξ j| * ‖phiHat (t • ξ)‖) *
            ‖gHat (a • ξ)‖ ^ 2) ∂volume =
        ENNReal.ofReal |(a ^ d)⁻¹| * ∫⁻ η, f η ∂volume := by
    calc
      _ = ∫⁻ ξ, f (a • ξ) ∂volume := by
        apply lintegral_congr
        intro ξ
        dsimp [f]
        have hainv : a⁻¹ • (a • ξ) = ξ := by
          rw [smul_smul, inv_mul_cancel₀ hane, one_smul]
        rw [hainv]
        have hcoord : a⁻¹ * (a * ξ j) = ξ j := by field_simp [hane]
        rw [hcoord]
      _ = _ := hscale
  have hfactor : ENNReal.ofReal |(a ^ d)⁻¹| = ENNReal.ofReal ((a ^ d)⁻¹) := by
    rw [abs_of_pos (inv_pos.mpr (pow_pos ha _))]
  have hfactor2 : ENNReal.ofReal ((a ^ d)⁻¹) * ENNReal.ofReal (a⁻¹) =
      ENNReal.ofReal (a⁻¹ ^ (d + 1)) := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (a ^ d)⁻¹)]
    congr 1
    rw [inv_pow]
    rw [← mul_inv, ← pow_succ]
  have hinner : ∫⁻ η, f η ∂volume =
      ENNReal.ofReal (a⁻¹) * ∫⁻ η, ENNReal.ofReal
        ((2 * Real.pi * |η j| * ‖phiHat (s • η)‖) * ‖gHat η‖ ^ 2) ∂volume := by
    dsimp [f]
    have hpoint (η : GKEK.Pos d) :
        ENNReal.ofReal
          ((2 * Real.pi * |(a⁻¹ • η) j| * ‖phiHat (t • (a⁻¹ • η))‖) * ‖gHat η‖ ^ 2) =
          ENNReal.ofReal (a⁻¹) * ENNReal.ofReal
            ((2 * Real.pi * |η j| * ‖phiHat (s • η)‖) * ‖gHat η‖ ^ 2) := by
      rw [hweight]
      calc
        ENNReal.ofReal (a⁻¹ *
            (2 * Real.pi * |η j| * ‖phiHat (s • η)‖) * ‖gHat η‖ ^ 2) =
            ENNReal.ofReal (a⁻¹ *
              ((2 * Real.pi * |η j| * ‖phiHat (s • η)‖) * ‖gHat η‖ ^ 2)) := by
                congr 1
                ring
        _ = ENNReal.ofReal (a⁻¹) * ENNReal.ofReal
              ((2 * Real.pi * |η j| * ‖phiHat (s • η)‖) * ‖gHat η‖ ^ 2) :=
                ENNReal.ofReal_mul (by positivity : 0 ≤ a⁻¹)
    calc
      ∫⁻ η, f η ∂volume = ∫⁻ η, ENNReal.ofReal (a⁻¹) * ENNReal.ofReal
          ((2 * Real.pi * |η j| * ‖phiHat (s • η)‖) * ‖gHat η‖ ^ 2) ∂volume := by
            apply lintegral_congr
            intro η
            simpa [f, smul_eq_mul, abs_of_pos ha] using hpoint η
      _ = _ := lintegral_const_mul' (ENNReal.ofReal (a⁻¹)) _ ENNReal.ofReal_ne_top
  calc
    ∫⁻ ξ, ENNReal.ofReal
        ((2 * Real.pi * |ξ j| * ‖phiHat (t • ξ)‖) *
          ‖gHat ((1 - t) • ξ)‖ ^ 2) ∂volume =
      ENNReal.ofReal |(a ^ d)⁻¹| * ∫⁻ η, f η ∂volume := by
        simpa [a] using hscale'
    _ = ENNReal.ofReal ((1 - t)⁻¹ ^ (d + 1)) *
        ∫⁻ η, ENNReal.ofReal
          ((2 * Real.pi * |η j| * ‖phiHat ((t / (1 - t)) • η)‖) *
            ‖gHat η‖ ^ 2) ∂volume := by
          rw [hfactor, hinner, ← mul_assoc, hfactor2]

private theorem bog_frequency_lintegral_bound
    {d : ℕ} (hd : 0 < d) (ε : ℝ) (hε : 0 < ε) (hε_half : ε < 1 / 2)
    (j : Fin d) (φ g : GKEK.Pos d → ℝ)
    (hφ_smooth : ContDiff ℝ ∞ φ) (hφ_compact : HasCompactSupport φ)
    (hg_smooth : ContDiff ℝ ∞ g) (hg_compact : HasCompactSupport g) :
    let L : ℝ := (∫ x, |φ x| ∂volume) +
      ∫ x, |fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single j 1))
        x (EuclideanSpace.single j 1)| ∂volume
    ∫⁻ ξ, ENNReal.ofReal
        (‖((2 * Real.pi * Complex.I) * (ξ j : ℂ)) *
          (∫ t in Icc ε (1 / 2),
            bogShortTimeFourier φ (t • ξ) *
              bogShortTimeFourier g ((1 - t) • ξ) ∂volume)‖ ^ 2) ∂volume ≤
      ENNReal.ofReal L * ENNReal.ofReal ((2 : ℝ) ^ (d - 1) * L) *
        ∫⁻ η, ENNReal.ofReal (‖bogShortTimeFourier g η‖ ^ 2) ∂volume := by
  classical
  let I : Set ℝ := Icc ε (1 / 2)
  let μI : Measure ℝ := volume.restrict I
  let L : ℝ := (∫ x, |φ x| ∂volume) +
    ∫ x, |fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single j 1))
      x (EuclideanSpace.single j 1)| ∂volume
  let phiHat : GKEK.Pos d → ℂ := fun ξ => bogShortTimeFourier φ ξ
  let gHat : GKEK.Pos d → ℂ := fun ξ => bogShortTimeFourier g ξ
  let weight : ℝ → GKEK.Pos d → ℝ := fun t ξ =>
    2 * Real.pi * |ξ j| * ‖phiHat (t • ξ)‖
  let qhat : GKEK.Pos d → ℝ := fun η => ‖gHat η‖ ^ 2
  let F : ℝ → GKEK.Pos d → ENNReal := fun t ξ => ENNReal.ofReal
    (weight t ξ * ‖gHat ((1 - t) • ξ)‖ ^ 2)
  have hL : 0 ≤ L := by
    dsimp [L]
    positivity
  have hphi_cont : Continuous phiHat := by
    dsimp [phiHat]
    exact bogShortTimeFourier_continuous φ hφ_smooth hφ_compact
  have hg_cont : Continuous gHat := by
    dsimp [gHat]
    exact bogShortTimeFourier_continuous g hg_smooth hg_compact
  have hweightBound (η : GKEK.Pos d) :
      ∫ s in Ioi (0 : ℝ), 2 * Real.pi * |η j| *
        ‖bogShortTimeFourier φ (s • η)‖ ∂volume ≤ L := by
    have h := bc_bog_short_time_fourier_weight_bound hd j φ hφ_smooth hφ_compact
    dsimp only at h
    specialize h η
    simpa [L, bogShortTimeFourier] using h
  have hFmeas : Measurable (Function.uncurry fun ξ t => F t ξ) := by
    fun_prop
  have hpointwise (ξ : GKEK.Pos d) :
      ENNReal.ofReal (‖((2 * Real.pi * Complex.I) * (ξ j : ℂ)) *
        (∫ t in I, phiHat (t • ξ) * gHat ((1 - t) • ξ) ∂volume)‖ ^ 2) ≤
        ENNReal.ofReal L * ∫⁻ t, F t ξ ∂μI := by
    have hcauchy := bog_frequency_weighted_cauchy hd ε hε j φ g
      hφ_smooth hφ_compact hg_smooth hg_compact ξ
    have hKcont : Continuous (fun t : ℝ =>
        weight t ξ * ‖gHat ((1 - t) • ξ)‖ ^ 2) := by
      fun_prop
    have hKint : Integrable (fun t : ℝ =>
        weight t ξ * ‖gHat ((1 - t) • ξ)‖ ^ 2) μI := by
      exact hKcont.continuousOn.integrableOn_compact isCompact_Icc
    have hKnonneg : 0 ≤ᵐ[μI] (fun t : ℝ =>
        weight t ξ * ‖gHat ((1 - t) • ξ)‖ ^ 2) := by
      apply ae_of_all
      intro t
      dsimp [weight]
      positivity
    have hlin := ofReal_integral_eq_lintegral_ofReal hKint hKnonneg
    calc
      _ ≤ ENNReal.ofReal (L * ∫ t in I, weight t ξ *
          ‖gHat ((1 - t) • ξ)‖ ^ 2 ∂volume) := by
            apply ENNReal.ofReal_le_ofReal
            exact hcauchy
      _ = ENNReal.ofReal L * ∫⁻ t, F t ξ ∂μI := by
            rw [ENNReal.ofReal_mul hL, hlin]
  have hpointwise_integrated :
      ∫⁻ ξ, ENNReal.ofReal (‖((2 * Real.pi * Complex.I) * (ξ j : ℂ)) *
          (∫ t in I, phiHat (t • ξ) * gHat ((1 - t) • ξ) ∂volume)‖ ^ 2) ∂volume ≤
        ENNReal.ofReal L * ∫⁻ ξ, ∫⁻ t, F t ξ ∂μI ∂volume := by
    calc
      _ ≤ ∫⁻ ξ, ENNReal.ofReal L * ∫⁻ t, F t ξ ∂μI ∂volume :=
        lintegral_mono_ae (ae_of_all _ hpointwise)
      _ = _ := by
        rw [lintegral_const_mul' (ENNReal.ofReal L) _ ENNReal.ofReal_ne_top]
  have hswap₁ :
      ∫⁻ ξ, ∫⁻ t, F t ξ ∂μI ∂volume =
        ∫⁻ t, ∫⁻ ξ, F t ξ ∂volume ∂μI := by
    exact lintegral_lintegral_swap (f := fun ξ t => F t ξ) hFmeas.aemeasurable
  have hscale_total :
      ∫⁻ t, ∫⁻ ξ, F t ξ ∂volume ∂μI =
        ∫⁻ t, ENNReal.ofReal ((1 - t)⁻¹ ^ (d + 1)) *
          ∫⁻ η, ENNReal.ofReal
            ((2 * Real.pi * |η j| * ‖phiHat ((t / (1 - t)) • η)‖) * qhat η) ∂volume ∂μI := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    dsimp [F, weight, phiHat, gHat, qhat]
    exact bog_weight_lintegral_scaling j (bogShortTimeFourier φ)
      (bogShortTimeFourier g) t (Set.mem_Icc.mp ht).2
  let F₂ : ℝ → GKEK.Pos d → ENNReal := fun t η =>
    ENNReal.ofReal ((1 - t)⁻¹ ^ (d + 1)) * ENNReal.ofReal
      ((2 * Real.pi * |η j| * ‖phiHat ((t / (1 - t)) • η)‖) * qhat η)
  have hF₂meas : Measurable (Function.uncurry fun t η => F₂ t η) := by
    fun_prop
  have hfactor₁ (t : ℝ) :
      ENNReal.ofReal ((1 - t)⁻¹ ^ (d + 1)) *
        ∫⁻ η, ENNReal.ofReal
          ((2 * Real.pi * |η j| * ‖phiHat ((t / (1 - t)) • η)‖) * qhat η) ∂volume =
      ∫⁻ η, F₂ t η ∂volume := by
    symm
    rw [lintegral_const_mul' (ENNReal.ofReal ((1 - t)⁻¹ ^ (d + 1))) _ ENNReal.ofReal_ne_top]
  have hswap₂ :
      ∫⁻ t, ∫⁻ η, F₂ t η ∂volume ∂μI =
        ∫⁻ η, ∫⁻ t, F₂ t η ∂μI ∂volume := by
    exact lintegral_lintegral_swap (f := fun t η => F₂ t η) hF₂meas.aemeasurable
  -- Remaining computations are localized to each frequency after the two Tonelli swaps.
  have htime (η : GKEK.Pos d) :
      ∫⁻ t, F₂ t η ∂μI ≤
        ENNReal.ofReal ((2 : ℝ) ^ (d - 1) * L) * ENNReal.ofReal (qhat η) := by
    let W : ℝ → ℝ := fun s => 2 * Real.pi * |η j| * ‖phiHat (s • η)‖
    let s : ℝ → ℝ := fun t => t / (1 - t)
    let jac : ℝ → ℝ := fun t => (1 - t)⁻¹ ^ 2
    let A : ℝ → ℝ := fun t => (1 - t)⁻¹ ^ (d - 1) * W (s t) * jac t
    have hWcont : Continuous W := by fun_prop
    have hWnonneg : ∀ x, 0 ≤ W x := by
      intro x
      dsimp [W]
      positivity
    have hWint : IntegrableOn W (Ioi (0 : ℝ)) volume := by
      dsimp [W, phiHat]
      exact bogShortTimeFourier_weight_integrable j φ hφ_smooth hφ_compact η
    have hWbound : ∫ x in Ioi (0 : ℝ), W x ∂volume ≤ L := by
      dsimp [W]
      exact hweightBound η
    have htimeBound := bog_time_change_bound (d := d) ε L hε hε_half W
      hWcont hWnonneg hWint hWbound
    have hden (t : ℝ) (ht : t ∈ I) : 1 - t ≠ 0 := by
      have ht' := Set.mem_Icc.mp ht
      linarith
    have hscont : ContinuousOn s I := by
      dsimp [s, I]
      exact continuous_id.continuousOn.div
        (continuous_const.sub continuous_id).continuousOn (fun t ht => hden t ht)
    have hinvcont : ContinuousOn (fun t : ℝ => (1 - t)⁻¹) I := by
      dsimp [I]
      exact (continuous_const.sub continuous_id).continuousOn.inv₀
        (fun t ht => hden t ht)
    have hjaccont : ContinuousOn jac I := by
      dsimp [jac]
      exact hinvcont.pow 2
    have hAcont : ContinuousOn A I := by
      dsimp [A]
      exact (hinvcont.pow (d - 1)).mul (hWcont.comp_continuousOn hscont) |>.mul hjaccont
    have hAint : IntegrableOn A I volume := hAcont.integrableOn_compact isCompact_Icc
    have hA_nonneg : 0 ≤ᵐ[μI] A := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have ht' := Set.mem_Icc.mp ht
      have htpos : 0 < 1 - t := by linarith
      dsimp [A, W, s, jac]
      positivity
    have hQnonneg : 0 ≤ qhat η := by positivity
    have hQint : IntegrableOn (fun t : ℝ => A t * qhat η) I volume := by
      apply (hAint.const_mul (qhat η)).congr
      filter_upwards with t
      ring
    have hQae : 0 ≤ᵐ[μI] (fun t : ℝ => A t * qhat η) := by
      exact hA_nonneg.mono fun t ht => mul_nonneg ht hQnonneg
    have hcoeff (t : ℝ) :
        (1 - t)⁻¹ ^ (d + 1) =
          (1 - t)⁻¹ ^ (d - 1) * (1 - t)⁻¹ ^ 2 := by
      have hn : d + 1 = (d - 1) + 2 := by omega
      rw [hn, pow_add]
    have hargReal (t : ℝ) :
        (1 - t)⁻¹ ^ (d + 1) *
          ((2 * Real.pi * |η j| * ‖bogShortTimeFourier φ ((t / (1 - t)) • η)‖) * qhat η) =
        A t * qhat η := by
      dsimp [A, W, s, jac, phiHat]
      rw [hcoeff t]
      ring
    have hF₂eq (t : ℝ) (ht : t ∈ I) : F₂ t η = ENNReal.ofReal (A t * qhat η) := by
      dsimp [F₂, A, W, s, jac, phiHat]
      have htpos : 0 < 1 - t := by
        have ht' := Set.mem_Icc.mp ht
        linarith
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (1 - t)⁻¹ ^ (d + 1))]
      congr 1
      exact hargReal t
    have hlin := ofReal_integral_eq_lintegral_ofReal hQint hQae
    have hrealbound : ∫ t in I, A t * qhat η ∂volume ≤
        (2 : ℝ) ^ (d - 1) * L * qhat η := by
      calc
        ∫ t in I, A t * qhat η ∂volume =
            (∫ t in I, A t ∂volume) * qhat η := by
              rw [MeasureTheory.integral_mul_const]
        _ ≤ ((2 : ℝ) ^ (d - 1) * L) * qhat η := by
              exact mul_le_mul_of_nonneg_right htimeBound hQnonneg
        _ = (2 : ℝ) ^ (d - 1) * L * qhat η := by ring
    calc
      ∫⁻ t, F₂ t η ∂μI =
          ENNReal.ofReal (∫ t in I, A t * qhat η ∂volume) := by
            rw [lintegral_congr_ae]
            · exact hlin.symm
            · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
              exact hF₂eq t ht
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (d - 1) * L * qhat η) :=
            ENNReal.ofReal_le_ofReal hrealbound
      _ = ENNReal.ofReal ((2 : ℝ) ^ (d - 1) * L) * ENNReal.ofReal (qhat η) := by
            rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ (d - 1) * L)]
  have hfreq :
      ∫⁻ η, ∫⁻ t, F₂ t η ∂μI ∂volume ≤
        ENNReal.ofReal ((2 : ℝ) ^ (d - 1) * L) *
          ∫⁻ η, ENNReal.ofReal (qhat η) ∂volume := by
    calc
      _ ≤ ∫⁻ η, ENNReal.ofReal ((2 : ℝ) ^ (d - 1) * L) *
          ENNReal.ofReal (qhat η) ∂volume := lintegral_mono_ae (ae_of_all _ htime)
      _ ≤ _ := lintegral_const_mul' (ENNReal.ofReal ((2 : ℝ) ^ (d - 1) * L)) _
        ENNReal.ofReal_ne_top |>.le
  have hfinal :
      ∫⁻ ξ, ENNReal.ofReal (‖((2 * Real.pi * Complex.I) * (ξ j : ℂ)) *
          (∫ t in I, phiHat (t • ξ) * gHat ((1 - t) • ξ) ∂volume)‖ ^ 2) ∂volume ≤
        ENNReal.ofReal L * ENNReal.ofReal ((2 : ℝ) ^ (d - 1) * L) *
          ∫⁻ η, ENNReal.ofReal (qhat η) ∂volume := by
    calc
      _ ≤ ENNReal.ofReal L * ∫⁻ ξ, ∫⁻ t, F t ξ ∂μI ∂volume := hpointwise_integrated
      _ = ENNReal.ofReal L * ∫⁻ t, ∫⁻ ξ, F t ξ ∂volume ∂μI := by rw [hswap₁]
      _ = ENNReal.ofReal L * ∫⁻ t, ∫⁻ η, F₂ t η ∂volume ∂μI := by
        rw [hscale_total]
        apply congrArg (fun x : ENNReal => ENNReal.ofReal L * x)
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact hfactor₁ t
      _ = ENNReal.ofReal L * ∫⁻ η, ∫⁻ t, F₂ t η ∂μI ∂volume := by rw [hswap₂]
      _ ≤ ENNReal.ofReal L *
          (ENNReal.ofReal ((2 : ℝ) ^ (d - 1) * L) *
            ∫⁻ η, ENNReal.ofReal (qhat η) ∂volume) := by
        exact mul_le_mul_of_nonneg_left hfreq (by positivity)
      _ = _ := by ring
  simpa [L, I, phiHat, gHat, qhat, F] using hfinal

/-- (the short time fourier bound step in the proof of the Bogovskii right inverse on a cube.) The
directional derivative of the truncated Bogovskii average has the stated short-time Fourier bound.
-/
theorem bc_bog_short_time_fourier_bound
    {d : ℕ} (hd : 0 < d) (ε : ℝ) (hε : 0 < ε) (hε_half : ε < 1 / 2)
    (j : Fin d) (g φ : GKEK.Pos d → ℝ)
    (hg_smooth : ContDiff ℝ ∞ g) (hg_compact : HasCompactSupport g)
    (hg_support : tsupport g ⊆
      {x : GKEK.Pos d | ∀ i : Fin d, |x i| < 1 / 2})
    (hφ_smooth : ContDiff ℝ ∞ φ) (hφ_compact : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ Metric.ball (0 : GKEK.Pos d) (1 / 2)) :
    let Q₁ : Set (GKEK.Pos d) := {x | ∀ i : Fin d, |x i| < 1 / 2}
    let I := Set.Icc ε (1 / 2)
    let V : Set ℝ → (GKEK.Pos d → ℝ) → (GKEK.Pos d → ℝ) → GKEK.Pos d → ℝ :=
      fun J profile h x =>
        ∫ t in J, (∫ y in Q₁, profile (y + t⁻¹ • (x-y)) * h y ∂volume) / t ^ d ∂volume
    let phiHat : GKEK.Pos d → ℂ := fun ξ =>
      ∫ x, (φ x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) ∂volume
    let L : ℝ :=
      (∫ x, |φ x| ∂volume) +
        ∫ x, |fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single j 1))
          x (EuclideanSpace.single j 1)| ∂volume
    let b : ℝ → GKEK.Pos d → ℝ := fun t ξ =>
      2 * Real.pi * |ξ j| * ‖phiHat (t • ξ)‖
    (∀ ξ, ∫ t in Set.Ioi (0 : ℝ), b t ξ ∂volume ≤ L) ∧
      eLpNorm (fun x => fderiv ℝ (V I φ g) x (EuclideanSpace.single j 1)) 2 volume ≤
        ENNReal.ofReal (2 ^ (((d : ℝ) - 1) / 2) * L) * eLpNorm g 2 volume := by
  classical
  let Q₁ : Set (GKEK.Pos d) := {x | ∀ i : Fin d, |x i| < 1 / 2}
  let I : Set ℝ := Set.Icc ε (1 / 2)
  let V : Set ℝ → (GKEK.Pos d → ℝ) → (GKEK.Pos d → ℝ) → GKEK.Pos d → ℝ :=
    fun J profile h x =>
      ∫ t in J, (∫ y in Q₁, profile (y + t⁻¹ • (x-y)) * h y ∂volume) / t ^ d ∂volume
  let L : ℝ :=
    (∫ x, |φ x| ∂volume) +
      ∫ x, |fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single j 1))
        x (EuclideanSpace.single j 1)| ∂volume
  let phiHat : GKEK.Pos d → ℂ := fun ξ => bogShortTimeFourier φ ξ
  let b : ℝ → GKEK.Pos d → ℝ := fun t ξ =>
    2 * Real.pi * |ξ j| * ‖phiHat (t • ξ)‖
  have hI : I ⊆ Icc ε 1 := by
    intro t ht
    exact ⟨(mem_Icc.mp ht).1, (mem_Icc.mp ht).2.trans (by norm_num)⟩
  have hsource := bc_bog_smooth_truncations hd ε hε hε_half I
    ordConnected_Icc measurableSet_Icc hI φ φ g
    hφ_smooth hφ_compact hφ_support hg_smooth hg_compact
    hφ_smooth hφ_compact hφ_support hg_support
  have hVsmooth : ContDiff ℝ ∞ (V I φ g) := hsource.2.1
  have hVcompact : HasCompactSupport (V I φ g) := hsource.2.2.1
  let D : GKEK.Pos d → ℝ := bogDirectionDerivative j (V I φ g)
  have hDsmooth : ContDiff ℝ ∞ D :=
    bogDirectionDerivative_smooth (V I φ g) hVsmooth j
  have hDcompact : HasCompactSupport D :=
    bogDirectionDerivative_compact (V I φ g) hVcompact j
  have hformula (ξ : GKEK.Pos d) :
      bogShortTimeFourier (V I φ g) ξ =
        ∫ t in I, bogShortTimeFourier φ (t • ξ) *
          bogShortTimeFourier g ((1-t) • ξ) ∂volume := by
    exact bog_average_fourier_formula ε hε φ g hφ_smooth.continuous hφ_compact
      hg_smooth.continuous hg_compact hg_support ξ
  have hfourier (ξ : GKEK.Pos d) :
      bogShortTimeFourier D ξ =
        ((2 * Real.pi * Complex.I) * (ξ j : ℂ)) *
          (∫ t in I, bogShortTimeFourier φ (t • ξ) *
            bogShortTimeFourier g ((1-t) • ξ) ∂volume) := by
    rw [bogFourier_directional_eq (V I φ g) hVsmooth hVcompact j ξ, hformula ξ]
    simp [EuclideanSpace.inner_single_right]
  have hfreq := bog_frequency_lintegral_bound hd ε hε hε_half j φ g
    hφ_smooth hφ_compact hg_smooth hg_compact
  have hfreqD :
      ∫⁻ ξ, ENNReal.ofReal (‖bogShortTimeFourier D ξ‖ ^ 2) ∂volume ≤
        ENNReal.ofReal L * ENNReal.ofReal ((2 : ℝ) ^ (d - 1) * L) *
          ∫⁻ η, ENNReal.ofReal (‖bogShortTimeFourier g η‖ ^ 2) ∂volume := by
    calc
      _ = ∫⁻ ξ, ENNReal.ofReal
          (‖((2 * Real.pi * Complex.I) * (ξ j : ℂ)) *
            (∫ t in I, bogShortTimeFourier φ (t • ξ) *
              bogShortTimeFourier g ((1-t) • ξ) ∂volume)‖ ^ 2) ∂volume := by
            apply lintegral_congr
            intro ξ
            rw [hfourier ξ]
      _ ≤ _ := by
        simpa [L, I, phiHat, bogShortTimeFourier] using hfreq
  have hplD := bogShortTimeFourier_lintegral_plancherel D hDsmooth hDcompact
  have hplG := bogShortTimeFourier_lintegral_plancherel g hg_smooth hg_compact
  have hDmeas : AEStronglyMeasurable D volume := hDsmooth.continuous.aestronglyMeasurable
  have hgmeas : AEStronglyMeasurable g volume := hg_smooth.continuous.aestronglyMeasurable
  have hLpSq (f : GKEK.Pos d → ℝ) (hf : AEStronglyMeasurable f volume) :
      eLpNorm f 2 volume ^ 2 = ∫⁻ x, ENNReal.ofReal (|f x| ^ 2) ∂volume := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (f := f) (p := 2) (by norm_num) hf
    calc
      eLpNorm f 2 volume ^ 2 = eLpNorm f 2 volume ^ (2 : ℝ) := by
        exact (ENNReal.rpow_natCast _ 2).symm
      _ = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂volume := by
        simpa using h
      _ = ∫⁻ x, ENNReal.ofReal (|f x| ^ 2) ∂volume := by
        apply lintegral_congr_ae
        filter_upwards with x
        simp [Real.eNorm_eq_ofReal_abs,
          ← ENNReal.ofReal_pow, sq_abs]
  have hDsq := hLpSq D hDmeas
  have hGsq := hLpSq g hgmeas
  have hD_bound_sq :
      eLpNorm D 2 volume ^ 2 ≤
        ENNReal.ofReal L * ENNReal.ofReal ((2 : ℝ) ^ (d - 1) * L) *
          eLpNorm g 2 volume ^ 2 := by
    calc
      _ = ∫⁻ x, ENNReal.ofReal (|D x| ^ 2) ∂volume := hDsq
      _ = ∫⁻ ξ, ENNReal.ofReal (‖bogShortTimeFourier D ξ‖ ^ 2) ∂volume := hplD.symm
      _ ≤ ENNReal.ofReal L * ENNReal.ofReal ((2 : ℝ) ^ (d - 1) * L) *
          ∫⁻ η, ENNReal.ofReal (‖bogShortTimeFourier g η‖ ^ 2) ∂volume := hfreqD
      _ = _ := by rw [hplG, ← hGsq]
  have hpow :
      ((2 : ℝ) ^ (((d : ℝ) - 1) / 2) * L) ^ 2 =
        (2 : ℝ) ^ (d - 1) * L ^ 2 := by
    have hexp : (((d : ℝ) - 1) / 2) * 2 = (d : ℝ) - 1 := by ring
    have hcast : (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (show 1 ≤ d from hd)]
      norm_num
    calc
      _ = ((2 : ℝ) ^ (((d : ℝ) - 1) / 2)) ^ 2 * L ^ 2 := by ring
      _ = ((2 : ℝ) ^ (((d : ℝ) - 1) / 2)) ^ (2 : ℝ) * L ^ 2 := by
        congr 1
        exact (Real.rpow_natCast _ 2).symm
      _ = (2 : ℝ) ^ ((((d : ℝ) - 1) / 2) * 2) * L ^ 2 := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ = (2 : ℝ) ^ ((d : ℝ) - 1) * L ^ 2 := by rw [hexp]
      _ = (2 : ℝ) ^ (d - 1) * L ^ 2 := by
        rw [hcast]
        rw [Real.rpow_natCast]
  have hcoeff :
      ENNReal.ofReal L * ENNReal.ofReal ((2 : ℝ) ^ (d - 1) * L) =
        (ENNReal.ofReal ((2 : ℝ) ^ (((d : ℝ) - 1) / 2) * L)) ^ 2 := by
    calc
      _ = ENNReal.ofReal (L * ((2 : ℝ) ^ (d - 1) * L)) :=
        (ENNReal.ofReal_mul (by positivity : 0 ≤ L)).symm
      _ = ENNReal.ofReal (((2 : ℝ) ^ (((d : ℝ) - 1) / 2) * L) ^ 2) := by
        congr 1
        rw [hpow]
        ring
      _ = _ := by
        exact ENNReal.ofReal_pow (by positivity :
          0 ≤ (2 : ℝ) ^ (((d : ℝ) - 1) / 2) * L) 2
  have htarget_sq :
      eLpNorm D 2 volume ^ 2 ≤
        (ENNReal.ofReal ((2 : ℝ) ^ (((d : ℝ) - 1) / 2) * L) *
          eLpNorm g 2 volume) ^ 2 := by
    calc
      _ ≤ _ := hD_bound_sq
      _ = _ := by rw [hcoeff, ← mul_pow]
  have htarget := (ENNReal.pow_le_pow_left_iff (n := 2) (by norm_num)).mp htarget_sq
  constructor
  · simpa [b, L, phiHat, bogShortTimeFourier] using
      bc_bog_short_time_fourier_weight_bound hd j φ hφ_smooth hφ_compact
  · change eLpNorm D 2 volume ≤
      ENNReal.ofReal ((2 : ℝ) ^ (((d : ℝ) - 1) / 2) * L) * eLpNorm g 2 volume
    exact htarget


end GKEK.Internal.Wells
