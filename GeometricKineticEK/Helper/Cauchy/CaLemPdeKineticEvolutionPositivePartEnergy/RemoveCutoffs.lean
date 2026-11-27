/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Removing the spatial cutoff from the positive-part energy identity -/

set_option linter.style.haveILetI false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology

namespace GKEK.Internal.Cauchy

private theorem positivePartEnergyCutoffIntegralDCT {X : Type*}
    [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) (hf : Integrable f μ)
    (χ : ℕ → X → ℝ)
    (hχ : ∀ n, Measurable (χ n) ∧ ∀ x, 0 ≤ χ n x ∧ χ n x ≤ 1)
    (hχlim : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1)) :
    Tendsto (fun n => ∫ x, χ n x * f x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun x => χ n x * f x) μ :=
    (hχ n).1.aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ x ∂μ, ‖χ n x * f x‖ ≤ ‖f x‖ := by
    filter_upwards with x
    rw [norm_mul]
    have hχnorm : ‖χ n x‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg ((hχ n).2 x).1]
      exact ((hχ n).2 x).2
    calc
      ‖χ n x‖ * ‖f x‖ ≤ 1 * ‖f x‖ :=
        mul_le_mul_of_nonneg_right hχnorm (norm_nonneg _)
      _ = ‖f x‖ := one_mul _
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => χ n x * f x) atTop (𝓝 (f x)) := by
    filter_upwards with x
    simpa using (hχlim x).mul_const (f x)
  exact tendsto_integral_filter_of_dominated_convergence
    (bound := fun x => ‖f x‖) (Eventually.of_forall hmeas)
    (Eventually.of_forall hbound) hf.norm hlim

private theorem positivePartEnergyCutoffProductDCT {X : Type*}
    [MeasurableSpace X] (μ : Measure X) [SFinite μ] (s t : ℝ)
    (χ : ℕ → X → ℝ)
    (hχ : ∀ n, Measurable (χ n) ∧ ∀ x, 0 ≤ χ n x ∧ χ n x ≤ 1)
    (hχlim : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1))
    (f : ℝ × X → ℝ)
    (hf : Integrable f ((volume.restrict (Ioo s t)).prod μ)) :
    Tendsto
      (fun n => ∫ τ in Ioo s t, ∫ x, χ n x * f (τ, x) ∂μ ∂volume)
      atTop
      (𝓝 (∫ τ in Ioo s t, ∫ x, f (τ, x) ∂μ ∂volume)) := by
  let ν : Measure (ℝ × X) := (volume.restrict (Ioo s t)).prod μ
  let F : ℕ → ℝ × X → ℝ := fun n z => χ n z.2 * f z
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n) ν := by
    exact (((hχ n).1.comp measurable_snd).aestronglyMeasurable).mul
      hf.aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ z ∂ν, ‖F n z‖ ≤ ‖f z‖ := by
    filter_upwards with z
    dsimp [F]
    rw [abs_mul]
    have hχnorm : ‖χ n z.2‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg ((hχ n).2 z.2).1]
      exact ((hχ n).2 z.2).2
    calc
      |χ n z.2| * |f z| ≤ 1 * |f z| :=
        mul_le_mul_of_nonneg_right hχnorm (abs_nonneg _)
      _ = ‖f z‖ := one_mul _
  have hlim : ∀ᵐ z ∂ν, Tendsto (fun n => F n z) atTop (𝓝 (f z)) := by
    filter_upwards with z
    simpa [F] using (hχlim z.2).mul_const (f z)
  have hdct : Tendsto (fun n => ∫ z, F n z ∂ν) atTop (𝓝 (∫ z, f z ∂ν)) :=
    tendsto_integral_filter_of_dominated_convergence (bound := fun z => ‖f z‖)
      (Eventually.of_forall hmeas) (Eventually.of_forall hbound) hf.norm hlim
  have hseqInt (n : ℕ) : Integrable (F n) ν := by
    apply hf.norm.mono' (hmeas n)
    filter_upwards [hbound n] with z hz
    exact hz
  have hseqEq (n : ℕ) :
      (∫ z, F n z ∂ν) = ∫ τ in Ioo s t, ∫ x, χ n x * f (τ, x) ∂μ ∂volume := by
    have h := MeasureTheory.integral_prod (F n) (hseqInt n)
    simpa [F, ν, mul_assoc] using h
  have hlimEq :
      (∫ z, f z ∂ν) = ∫ τ in Ioo s t, ∫ x, f (τ, x) ∂μ ∂volume := by
    have h := MeasureTheory.integral_prod f hf
    simpa [ν] using h
  rw [← hlimEq]
  exact hdct.congr' (Eventually.of_forall hseqEq)

/-- The positive part energy step in the proof of Lemma (ca:lem:pde-kinetic-evolution): remove
spatial cutoffs from the positive-part energy identity. -/
theorem positivePartEnergyRemoveCutoffs {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (s t c : ℝ) (Bₛ Bₜ : X → ℝ)
    (A K F B : ℝ × X → ℝ) (hBₛ : Integrable Bₛ μ) (hBₜ : Integrable Bₜ μ)
    (χ a : ℕ → X → ℝ)
    (hχ : ∀ n, Measurable (χ n) ∧ ∀ x, 0 ≤ χ n x ∧ χ n x ≤ 1)
    (hχlim : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1))
    (ha : ∀ n, Integrable (a n) μ)
    (halim : Tendsto (fun n => ∫ x, |a n x| ∂μ) atTop (𝓝 0)) :
    let ν := (volume.restrict (Ioo s t)).prod μ
    Integrable A ν → Integrable K ν → Integrable F ν → MemLp B ⊤ ν →
      (∀ n, (∫ x, χ n x * (Bₜ x - Bₛ x) ∂μ) +
        c * (∫ τ in Ioo s t, ∫ x, χ n x * A (τ, x) ∂μ ∂volume) +
        (∫ τ in Ioo s t, ∫ x, χ n x * K (τ, x) ∂μ ∂volume) =
        (∫ τ in Ioo s t, ∫ x, χ n x * F (τ, x) ∂μ ∂volume) +
        (∫ τ in Ioo s t, ∫ x, B (τ, x) * a n x ∂μ ∂volume)) →
      (∫ x, Bₜ x ∂μ) - (∫ x, Bₛ x ∂μ) +
        c * (∫ τ in Ioo s t, ∫ x, A (τ, x) ∂μ ∂volume) +
        (∫ τ in Ioo s t, ∫ x, K (τ, x) ∂μ ∂volume) =
        ∫ τ in Ioo s t, ∫ x, F (τ, x) ∂μ ∂volume := by
  intro ν hA hK hF hB
  let E : ℕ → ℝ := fun n => ∫ x, χ n x * (Bₜ x - Bₛ x) ∂μ
  let EA : ℕ → ℝ := fun n => ∫ τ in Ioo s t, ∫ x, χ n x * A (τ, x) ∂μ ∂volume
  let EK : ℕ → ℝ := fun n => ∫ τ in Ioo s t, ∫ x, χ n x * K (τ, x) ∂μ ∂volume
  let EF : ℕ → ℝ := fun n => ∫ τ in Ioo s t, ∫ x, χ n x * F (τ, x) ∂μ ∂volume
  let ER : ℕ → ℝ := fun n => ∫ τ in Ioo s t, ∫ x, B (τ, x) * a n x ∂μ ∂volume
  have hE : Tendsto E atTop
      (𝓝 ((∫ x, Bₜ x ∂μ) - (∫ x, Bₛ x ∂μ))) := by
    have h := positivePartEnergyCutoffIntegralDCT μ (fun x => Bₜ x - Bₛ x)
      (hBₜ.sub hBₛ) χ hχ hχlim
    rw [integral_sub hBₜ hBₛ] at h
    exact h
  have hEA : Tendsto EA atTop
      (𝓝 (∫ τ in Ioo s t, ∫ x, A (τ, x) ∂μ ∂volume)) := by
    exact positivePartEnergyCutoffProductDCT μ s t χ hχ hχlim A hA
  have hEK : Tendsto EK atTop
      (𝓝 (∫ τ in Ioo s t, ∫ x, K (τ, x) ∂μ ∂volume)) := by
    exact positivePartEnergyCutoffProductDCT μ s t χ hχ hχlim K hK
  have hEF : Tendsto EF atTop
      (𝓝 (∫ τ in Ioo s t, ∫ x, F (τ, x) ∂μ ∂volume)) := by
    exact positivePartEnergyCutoffProductDCT μ s t χ hχ hχlim F hF
  have htimeFinite : IsFiniteMeasure (volume.restrict (Ioo s t)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top
  letI instCauchyPositivePartEnergyRemoveCutoffsTimeFinite :
      IsFiniteMeasure (volume.restrict (Ioo s t)) := htimeFinite
  have hBfinite : eLpNormEssSup B ν < ⊤ := by
    rw [← eLpNorm_exponent_top hB.aestronglyMeasurable]
    exact hB
  let M : ℝ := (eLpNormEssSup B ν).toReal
  have hMnonneg : 0 ≤ M := ENNReal.toReal_nonneg
  have hBbound : ∀ᵐ z ∂ν, ‖B z‖ ≤ M := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup B ν] with z hz
    have hz' := ENNReal.toReal_mono hBfinite.ne hz
    simpa [M] using hz'
  have hAcomp (n : ℕ) : Integrable (fun z : ℝ × X => a n z.2) ν := by
    simpa using (ha n).comp_snd (volume.restrict (Ioo s t))
  have hRmeas (n : ℕ) : AEStronglyMeasurable
      (fun z : ℝ × X => B z * a n z.2) ν :=
    hB.aestronglyMeasurable.mul (hAcomp n).aestronglyMeasurable
  have hRbound (n : ℕ) : ∀ᵐ z ∂ν,
      ‖B z * a n z.2‖ ≤ M * ‖a n z.2‖ := by
    filter_upwards [hBbound] with z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  have hRint (n : ℕ) : Integrable (fun z : ℝ × X => B z * a n z.2) ν := by
    apply ((hAcomp n).norm.const_mul M).mono' (hRmeas n)
    filter_upwards [hRbound n] with z hz
    exact hz
  have hmajorInt (n : ℕ) : Integrable (fun z : ℝ × X => M * ‖a n z.2‖) ν :=
    ((hAcomp n).norm).const_mul M
  let C : ℝ := M * ((volume.restrict (Ioo s t)).real Set.univ)
  have hCnonneg : 0 ≤ C := by
    apply mul_nonneg hMnonneg
    exact ENNReal.toReal_nonneg
  have hRabsBound (n : ℕ) : ‖ER n‖ ≤ C * (∫ x, |a n x| ∂μ) := by
    have hRprodEq : ER n = ∫ z, B z * a n z.2 ∂ν := by
      have h := MeasureTheory.integral_prod (fun z : ℝ × X => B z * a n z.2) (hRint n)
      simpa [ER] using h.symm
    rw [hRprodEq]
    calc
      ‖∫ z, B z * a n z.2 ∂ν‖ ≤ ∫ z, ‖B z * a n z.2‖ ∂ν :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ z, M * ‖a n z.2‖ ∂ν :=
        integral_mono_ae (hRint n).norm (hmajorInt n) (hRbound n)
      _ = C * (∫ x, |a n x| ∂μ) := by
        have hfun :
            (∫ z : ℝ × X, ‖a n z.2‖ ∂((volume.restrict (Ioo s t)).prod μ)) =
              (volume.restrict (Ioo s t)).real Set.univ • (∫ x, ‖a n x‖ ∂μ) :=
          MeasureTheory.integral_fun_snd (fun x : X => ‖a n x‖)
        rw [integral_const_mul, hfun]
        simp [C, Real.norm_eq_abs, smul_eq_mul, mul_assoc]
  have hRmajor : Tendsto (fun n => C * (∫ x, |a n x| ∂μ)) atTop (𝓝 0) := by
    simpa [mul_zero] using halim.const_mul C
  have hRnorm : Tendsto (fun n => ‖ER n‖) atTop (𝓝 0) :=
    squeeze_zero (fun n => norm_nonneg (ER n)) hRabsBound hRmajor
  have hER : Tendsto ER atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hRnorm
  intro hidentity
  have hleft : Tendsto (fun n => E n + c * EA n + EK n) atTop
      (𝓝 (((∫ x, Bₜ x ∂μ) - (∫ x, Bₛ x ∂μ)) +
        c * (∫ τ in Ioo s t, ∫ x, A (τ, x) ∂μ ∂volume) +
        (∫ τ in Ioo s t, ∫ x, K (τ, x) ∂μ ∂volume))) := by
    exact (hE.add (hEA.const_mul c)).add hEK
  have hright : Tendsto (fun n => EF n + ER n) atTop
      (𝓝 (∫ τ in Ioo s t, ∫ x, F (τ, x) ∂μ ∂volume)) := by
    simpa using hEF.add hER
  have hidentity' (n : ℕ) : E n + c * EA n + EK n = EF n + ER n := by
    simpa [E, EA, EK, EF, ER] using hidentity n
  exact tendsto_nhds_unique
    (hleft.congr' (Eventually.of_forall hidentity')) hright

end GKEK.Internal.Cauchy
