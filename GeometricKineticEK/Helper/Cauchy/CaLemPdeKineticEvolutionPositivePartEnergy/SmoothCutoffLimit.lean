/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionPositivePartEnergy.RegularizerSequence

/-! # Removing the smooth positive-part regularizer -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace GKEK.Internal.Cauchy

private theorem positivePartEnergyMaxSqLeSq (r : ℝ) : max r 0 ^ 2 ≤ r ^ 2 := by
  by_cases hr : 0 ≤ r
  · simp [max_eq_left hr]
  · have hr' : r < 0 := lt_of_not_ge hr
    rw [max_eq_right (le_of_lt hr')]
    simpa using sq_nonneg r

private theorem positivePartEnergyMaxSqLeAbsSq (r : ℝ) :
    max r 0 ^ 2 ≤ |r| ^ 2 := by
  by_cases hr : 0 ≤ r
  · simp [max_eq_left hr, abs_of_nonneg hr]
  · have hr' : r < 0 := lt_of_not_ge hr
    rw [max_eq_right (le_of_lt hr'), abs_of_neg hr']
    simpa using sq_nonneg (-r)

/-- The positive part energy step in the proof of Lemma (ca:lem:pde-kinetic-evolution). -/
theorem positivePartEnergySmoothCutoffLimit {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (s t c : ℝ)
    (w : ℝ → X → ℝ) (g D A : ℝ × X → ℝ) (κ χ a : X → ℝ)
    (hws : MemLp (w s) 2 μ) (hwt : MemLp (w t) 2 μ)
    (hχmeas : Measurable χ) (hχbound : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (ha : Integrable a μ) :
    let ν := (volume.restrict (Ioo s t)).prod μ
    MemLp (Function.uncurry w) ⊤ ν → MemLp g ⊤ ν →
      MemLp (fun z => κ z.2) ⊤ ν → Integrable D ν →
      (A =ᵐ[ν] fun z => if 0 < w z.1 z.2 then D z else 0) →
      (∀ β : ℝ → ℝ, ContDiff ℝ 2 β →
        (∀ r, 0 ≤ β r ∧ β r ≤ max r 0 ^ 2 / 2) →
        (∀ r, 0 ≤ deriv β r ∧ deriv β r ≤ max r 0) →
        (∀ r, 0 ≤ deriv (deriv β) r ∧ deriv (deriv β) r ≤ 1) →
        (∫ x, χ x * (β (w t x) - β (w s x)) ∂μ) +
          c * (∫ τ in Ioo s t, ∫ x, χ x * deriv (deriv β) (w τ x) * D (τ, x) ∂μ ∂volume) +
          (∫ τ in Ioo s t, ∫ x, χ x * κ x * w τ x * deriv β (w τ x) ∂μ ∂volume) =
          (∫ τ in Ioo s t, ∫ x, χ x * g (τ, x) * deriv β (w τ x) ∂μ ∂volume) +
          (∫ τ in Ioo s t, ∫ x, β (w τ x) * a x ∂μ ∂volume)) →
      (∫ x, χ x * (max (w t x) 0 ^ 2 / 2 - max (w s x) 0 ^ 2 / 2) ∂μ) +
        c * (∫ τ in Ioo s t, ∫ x, χ x * A (τ, x) ∂μ ∂volume) +
        (∫ τ in Ioo s t, ∫ x, χ x * κ x * max (w τ x) 0 ^ 2 ∂μ ∂volume) =
        (∫ τ in Ioo s t, ∫ x, χ x * g (τ, x) * max (w τ x) 0 ∂μ ∂volume) +
          (∫ τ in Ioo s t, ∫ x, (max (w τ x) 0 ^ 2 / 2) * a x ∂μ ∂volume) := by
  intro ν hW hg hκ hD hA hlocal
  obtain ⟨β, hβC2, hβbounds, hβlimits⟩ := positivePartEnergyRegularizerSequence
  have hβvalue (n : ℕ) (r : ℝ) :
      0 ≤ β n r ∧ β n r ≤ max r 0 ^ 2 / 2 := by
    exact ⟨(hβbounds n r).1, (hβbounds n r).2.1⟩
  have hβderiv (n : ℕ) (r : ℝ) :
      0 ≤ deriv (β n) r ∧ deriv (β n) r ≤ max r 0 := by
    exact ⟨(hβbounds n r).2.2.1, (hβbounds n r).2.2.2.1⟩
  have hβsecond (n : ℕ) (r : ℝ) :
      0 ≤ deriv (deriv (β n)) r ∧ deriv (deriv (β n)) r ≤ 1 := by
    exact ⟨(hβbounds n r).2.2.2.2.1, (hβbounds n r).2.2.2.2.2⟩
  have htimeFinite : IsFiniteMeasure (volume.restrict (Ioo s t)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top
  let instCauchyPositivePartEnergySmoothCutoffTimeFinite :
      IsFiniteMeasure (volume.restrict (Ioo s t)) := htimeFinite
  let W : ℝ × X → ℝ := fun z => w z.1 z.2
  have hW' : MemLp W ⊤ ν := by
    change MemLp (Function.uncurry w) ⊤ ν
    exact hW
  have hWsq : MemLp (fun z => W z * W z) ⊤ ν := hW'.mul hW'
  have hκWsq : MemLp (fun z => κ z.2 * (W z * W z)) ⊤ ν := hκ.mul hWsq
  have hgW : MemLp (fun z => g z * W z) ⊤ ν := hg.mul hW'
  have hκWsqInt : Integrable (fun z => κ z.2 * (W z * W z)) ν :=
    MemLp.integrable (q := ⊤) (by norm_num) hκWsq
  have hgWInt : Integrable (fun z => g z * W z) ν :=
    MemLp.integrable (q := ⊤) (by norm_num) hgW
  let endBound : X → ℝ := fun x => ((w t x) ^ 2 + (w s x) ^ 2) / 2
  have hEndBoundInt : Integrable endBound μ := by
    have htSq := hwt.integrable_sq
    have hsSq := hws.integrable_sq
    have hsum : Integrable (fun x => (w t x) ^ 2 + (w s x) ^ 2) μ := htSq.add hsSq
    convert hsum.const_mul (2 : ℝ)⁻¹ using 1
    ext x
    simp [endBound, div_eq_mul_inv]
    ring
  let E : ℕ → ℝ := fun n => ∫ x, χ x *
    (β n (w t x) - β n (w s x)) ∂μ
  let Elimit : ℝ := ∫ x, χ x *
    (max (w t x) 0 ^ 2 / 2 - max (w s x) 0 ^ 2 / 2) ∂μ
  have hE : Tendsto E atTop (𝓝 Elimit) := by
    have hmeas (n : ℕ) : AEStronglyMeasurable
        (fun x => χ x * (β n (w t x) - β n (w s x))) μ := by
      exact (hχmeas.aestronglyMeasurable).mul
        ((hβC2 n).continuous.comp_aestronglyMeasurable hwt.aestronglyMeasurable |>.sub
          ((hβC2 n).continuous.comp_aestronglyMeasurable hws.aestronglyMeasurable))
    have hbound (n : ℕ) : ∀ᵐ x ∂μ,
        ‖χ x * (β n (w t x) - β n (w s x))‖ ≤ endBound x := by
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul]
      have hχnorm : |χ x| ≤ 1 := by
        rw [abs_of_nonneg (hχbound x).1]
        exact (hχbound x).2
      have hbt := hβvalue n (w t x)
      have hbs := hβvalue n (w s x)
      have habs : |β n (w t x) - β n (w s x)| ≤
          β n (w t x) + β n (w s x) := by
        rw [abs_le]
        constructor <;> nlinarith [abs_nonneg (β n (w t x) - β n (w s x))]
      have hbt' : β n (w t x) ≤ (w t x) ^ 2 / 2 := by
        nlinarith [hbt.2, positivePartEnergyMaxSqLeSq (w t x)]
      have hbs' : β n (w s x) ≤ (w s x) ^ 2 / 2 := by
        nlinarith [hbs.2, positivePartEnergyMaxSqLeSq (w s x)]
      dsimp [endBound]
      calc
        |χ x| * |β n (w t x) - β n (w s x)| ≤
            1 * (β n (w t x) + β n (w s x)) :=
          mul_le_mul hχnorm habs (abs_nonneg _) (by positivity)
        _ = β n (w t x) + β n (w s x) := one_mul _
        _ ≤ (w t x) ^ 2 / 2 + (w s x) ^ 2 / 2 := add_le_add hbt' hbs'
        _ = ((w t x) ^ 2 + (w s x) ^ 2) / 2 := by ring
    have hlim : ∀ᵐ x ∂μ, Tendsto
        (fun n => χ x * (β n (w t x) - β n (w s x))) atTop
        (𝓝 (χ x * (max (w t x) 0 ^ 2 / 2 - max (w s x) 0 ^ 2 / 2))) := by
      filter_upwards with x
      rcases hβlimits (w t x) with ⟨ht, -, -⟩
      rcases hβlimits (w s x) with ⟨hs, -, -⟩
      simpa using (tendsto_const_nhds.mul (ht.sub hs))
    simpa [E, Elimit] using tendsto_integral_of_dominated_convergence endBound
      (fun n => hmeas n) hEndBoundInt hbound hlim
  let Fd : ℕ → ℝ × X → ℝ := fun n z => χ z.2 *
    (deriv (deriv (β n)) (W z) * D z)
  let Fdlim : ℝ × X → ℝ := fun z => χ z.2 *
    (if 0 < W z then D z else 0)
  let Fk : ℕ → ℝ × X → ℝ := fun n z =>
    χ z.2 * κ z.2 * W z * deriv (β n) (W z)
  let Fklim : ℝ × X → ℝ := fun z => χ z.2 * κ z.2 * max (W z) 0 ^ 2
  let Fg : ℕ → ℝ × X → ℝ := fun n z => χ z.2 * g z * deriv (β n) (W z)
  let Fglim : ℝ × X → ℝ := fun z => χ z.2 * g z * max (W z) 0
  let Fr : ℕ → ℝ × X → ℝ := fun n z => β n (W z) * a z.2
  let Frlim : ℝ × X → ℝ := fun z => (max (W z) 0 ^ 2 / 2) * a z.2
  let timeMeasure : Measure ℝ := volume.restrict (Ioo s t)
  let M : ℝ := (eLpNormEssSup W ν).toReal
  have hWfinite : eLpNormEssSup W ν < ⊤ := by
    rw [← eLpNorm_exponent_top hW'.aestronglyMeasurable]
    exact hW'
  have hMnonneg : 0 ≤ M := ENNReal.toReal_nonneg
  have hWbound : ∀ᵐ z ∂ν, ‖W z‖ ≤ M := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup W ν] with z hz
    have hz' := ENNReal.toReal_mono hWfinite.ne hz
    simpa [M] using hz'
  have haComp : Integrable (fun z : ℝ × X => a z.2) ν := by
    simpa [ν, timeMeasure] using ha.comp_snd timeMeasure
  have hχprod : AEStronglyMeasurable (fun z : ℝ × X => χ z.2) ν :=
    (hχmeas.comp measurable_snd).aestronglyMeasurable
  have hWmeas : AEStronglyMeasurable W ν := hW'.aestronglyMeasurable
  have hDmeas : AEStronglyMeasurable D ν := hD.aestronglyMeasurable
  have hgmeas : AEStronglyMeasurable g ν := hg.aestronglyMeasurable
  have hκmeas : AEStronglyMeasurable (fun z : ℝ × X => κ z.2) ν :=
    hκ.aestronglyMeasurable
  have hameas : AEStronglyMeasurable (fun z : ℝ × X => a z.2) ν :=
    haComp.aestronglyMeasurable
  have hFdmeas (n : ℕ) : AEStronglyMeasurable (Fd n) ν := by
    have hβfirst : ContDiff ℝ 1 (deriv (β n)) := by
      have hβC2' : ContDiff ℝ (1 + 1) (β n) := by
        rw [show (1 : ℕ∞ω) + 1 = 2 by norm_num]
        exact hβC2 n
      exact (contDiff_succ_iff_deriv.mp hβC2').2.2
    have hsecond : AEStronglyMeasurable (fun z => deriv (deriv (β n)) (W z)) ν :=
      (hβfirst.continuous_deriv (by norm_num)).comp_aestronglyMeasurable hWmeas
    change AEStronglyMeasurable (fun z => χ z.2 *
      (deriv (deriv (β n)) (W z) * D z)) ν
    exact hχprod.mul (hsecond.mul hDmeas)
  have hFkmeas (n : ℕ) : AEStronglyMeasurable (Fk n) ν := by
    have hderiv : AEStronglyMeasurable (fun z => deriv (β n) (W z)) ν :=
      (hβC2 n).continuous_deriv (by norm_num) |>.comp_aestronglyMeasurable hWmeas
    change AEStronglyMeasurable (fun z => χ z.2 * κ z.2 * W z *
      deriv (β n) (W z)) ν
    exact (((hχprod.mul hκmeas).mul hWmeas).mul hderiv)
  have hFgmeas (n : ℕ) : AEStronglyMeasurable (Fg n) ν := by
    have hderiv : AEStronglyMeasurable (fun z => deriv (β n) (W z)) ν :=
      (hβC2 n).continuous_deriv (by norm_num) |>.comp_aestronglyMeasurable hWmeas
    change AEStronglyMeasurable (fun z => χ z.2 * g z *
      deriv (β n) (W z)) ν
    exact ((hχprod.mul hgmeas).mul hderiv)
  have hFrmeas (n : ℕ) : AEStronglyMeasurable (Fr n) ν := by
    have hβW : AEStronglyMeasurable (fun z => β n (W z)) ν :=
      (hβC2 n).continuous.comp_aestronglyMeasurable hWmeas
    change AEStronglyMeasurable (fun z => β n (W z) * a z.2) ν
    exact hβW.mul hameas
  have hFdBound (n : ℕ) : ∀ᵐ z ∂ν, ‖Fd n z‖ ≤ ‖D z‖ := by
    filter_upwards with z
    change ‖χ z.2 * (deriv (deriv (β n)) (W z) * D z)‖ ≤ ‖D z‖
    simp only [Real.norm_eq_abs, abs_mul]
    have hχnorm : |χ z.2| ≤ 1 := by
      rw [abs_of_nonneg (hχbound z.2).1]
      exact (hχbound z.2).2
    have hsecond := hβsecond n (W z)
    rw [abs_of_nonneg hsecond.1]
    calc
      |χ z.2| * (deriv (deriv (β n)) (W z) * |D z|) ≤
          1 * (1 * |D z|) := by
            calc
              |χ z.2| * (deriv (deriv (β n)) (W z) * |D z|) ≤
                  1 * (deriv (deriv (β n)) (W z) * |D z|) :=
                mul_le_mul_of_nonneg_right hχnorm
                  (mul_nonneg hsecond.1 (abs_nonneg _))
              _ ≤ 1 * (1 * |D z|) := by
                gcongr
                exact hsecond.2
      _ = |D z| := by ring
  have hκWsqNormInt : Integrable (fun z => ‖κ z.2 * (W z * W z)‖) ν :=
    hκWsqInt.norm
  have hgWNormInt : Integrable (fun z => ‖g z * W z‖) ν := hgWInt.norm
  have hFkBound (n : ℕ) : ∀ᵐ z ∂ν,
      ‖Fk n z‖ ≤ ‖κ z.2 * (W z * W z)‖ := by
    filter_upwards with z
    change ‖χ z.2 * κ z.2 * W z * deriv (β n) (W z)‖ ≤
      ‖κ z.2 * (W z * W z)‖
    simp only [Real.norm_eq_abs, abs_mul]
    have hχnorm : |χ z.2| ≤ 1 := by
      rw [abs_of_nonneg (hχbound z.2).1]
      exact (hχbound z.2).2
    have hderiv := hβderiv n (W z)
    have hderiv' : deriv (β n) (W z) ≤ |W z| := by
      calc
        deriv (β n) (W z) ≤ max (W z) 0 := hderiv.2
        _ ≤ |W z| := max_le (le_abs_self _) (abs_nonneg _)
    have hderivAbs : |deriv (β n) (W z)| ≤ |W z| := by
      rw [abs_of_nonneg hderiv.1]
      exact hderiv'
    calc
      |χ z.2| * |κ z.2| * |W z| * |deriv (β n) (W z)| ≤
          1 * |κ z.2| * |W z| * |W z| := by
            calc
              |χ z.2| * |κ z.2| * |W z| * |deriv (β n) (W z)| ≤
                  1 * |κ z.2| * |W z| * |deriv (β n) (W z)| := by
                gcongr
              _ ≤ 1 * |κ z.2| * |W z| * |W z| := by
                gcongr
      _ = |κ z.2| * (|W z| * |W z|) := by ring
  have hFgBound (n : ℕ) : ∀ᵐ z ∂ν,
      ‖Fg n z‖ ≤ ‖g z * W z‖ := by
    filter_upwards with z
    change ‖χ z.2 * g z * deriv (β n) (W z)‖ ≤ ‖g z * W z‖
    simp only [Real.norm_eq_abs, abs_mul]
    have hχnorm : |χ z.2| ≤ 1 := by
      rw [abs_of_nonneg (hχbound z.2).1]
      exact (hχbound z.2).2
    have hderiv := hβderiv n (W z)
    have hderiv' : deriv (β n) (W z) ≤ |W z| := by
      calc
        deriv (β n) (W z) ≤ max (W z) 0 := hderiv.2
        _ ≤ |W z| := max_le (le_abs_self _) (abs_nonneg _)
    have hderivAbs : |deriv (β n) (W z)| ≤ |W z| := by
      rw [abs_of_nonneg hderiv.1]
      exact hderiv'
    calc
      |χ z.2| * |g z| * |deriv (β n) (W z)| ≤
          1 * |g z| * |W z| := by
            calc
              |χ z.2| * |g z| * |deriv (β n) (W z)| ≤
                  1 * |g z| * |deriv (β n) (W z)| := by gcongr
              _ ≤ 1 * |g z| * |W z| := by gcongr
      _ = |g z| * |W z| := by ring
  have hFrBound (n : ℕ) : ∀ᵐ z ∂ν,
      ‖Fr n z‖ ≤ M ^ 2 / 2 * ‖a z.2‖ := by
    filter_upwards [hWbound] with z hz
    change ‖β n (W z) * a z.2‖ ≤ M ^ 2 / 2 * ‖a z.2‖
    rw [Real.norm_eq_abs, abs_mul]
    have hβ := hβvalue n (W z)
    have hβ' : β n (W z) ≤ M ^ 2 / 2 := by
      calc
        β n (W z) ≤ max (W z) 0 ^ 2 / 2 := hβ.2
        _ ≤ ‖W z‖ ^ 2 / 2 := by
          rw [Real.norm_eq_abs]
          exact div_le_div_of_nonneg_right
            (positivePartEnergyMaxSqLeAbsSq (W z)) (by norm_num)
        _ ≤ M ^ 2 / 2 := by
          have hz' : |W z| ≤ M := by simpa [Real.norm_eq_abs] using hz
          have hWsq : |W z| ^ 2 ≤ M ^ 2 := by
            nlinarith [sq_nonneg (M - |W z|), hMnonneg, abs_nonneg (W z)]
          rw [Real.norm_eq_abs]
          exact div_le_div_of_nonneg_right hWsq (by norm_num)
    calc
      |β n (W z)| * |a z.2| = β n (W z) * ‖a z.2‖ := by
        rw [abs_of_nonneg hβ.1, Real.norm_eq_abs]
      _ ≤ M ^ 2 / 2 * ‖a z.2‖ := by
        exact mul_le_mul_of_nonneg_right hβ' (norm_nonneg _)
  have hFdInt (n : ℕ) : Integrable (Fd n) ν := by
    apply hD.norm.mono' (hFdmeas n)
    exact hFdBound n
  have hFkInt (n : ℕ) : Integrable (Fk n) ν := by
    apply hκWsqNormInt.mono' (hFkmeas n)
    exact hFkBound n
  have hFgInt (n : ℕ) : Integrable (Fg n) ν := by
    apply hgWNormInt.mono' (hFgmeas n)
    exact hFgBound n
  have hFrInt (n : ℕ) : Integrable (Fr n) ν := by
    have hmajor : Integrable (fun z : ℝ × X => M ^ 2 / 2 * ‖a z.2‖) ν := by
      exact (haComp.norm).const_mul (M ^ 2 / 2)
    apply hmajor.mono' (hFrmeas n)
    exact hFrBound n
  have hFdlimMeas : AEStronglyMeasurable Fdlim ν := by
    have hindicator : AEStronglyMeasurable
        (fun z : ℝ × X => if 0 < W z then D z else 0) ν := by
      have hset : NullMeasurableSet {z : ℝ × X | 0 < W z} ν :=
        nullMeasurableSet_lt (aestronglyMeasurable_const.aemeasurable)
          hW'.aestronglyMeasurable.aemeasurable
      exact hDmeas.indicator₀ hset
    change AEStronglyMeasurable
      (fun z : ℝ × X => χ z.2 * (if 0 < W z then D z else 0)) ν
    exact hχprod.mul hindicator
  have hWpos : AEStronglyMeasurable (fun z : ℝ × X => max (W z) 0) ν :=
    continuous_max.comp_aestronglyMeasurable (hWmeas.prodMk aestronglyMeasurable_const)
  have hWposSq : AEStronglyMeasurable (fun z : ℝ × X => max (W z) 0 ^ 2) ν :=
    (continuous_pow 2).comp_aestronglyMeasurable hWpos
  have hWenergy : AEStronglyMeasurable
      (fun z : ℝ × X => max (W z) 0 ^ 2 / 2) ν :=
    ((continuous_pow 2).div_const 2).comp_aestronglyMeasurable hWpos
  have hFklimMeas : AEStronglyMeasurable Fklim ν := by
    change AEStronglyMeasurable
      (fun z : ℝ × X => χ z.2 * κ z.2 * max (W z) 0 ^ 2) ν
    exact (hχprod.mul hκmeas).mul hWposSq
  have hFglimMeas : AEStronglyMeasurable Fglim ν := by
    change AEStronglyMeasurable
      (fun z : ℝ × X => χ z.2 * g z * max (W z) 0) ν
    exact (hχprod.mul hgmeas).mul hWpos
  have hFrlimMeas : AEStronglyMeasurable Frlim ν := by
    change AEStronglyMeasurable
      (fun z : ℝ × X => max (W z) 0 ^ 2 / 2 * a z.2) ν
    exact hWenergy.mul hameas
  have hFdlimInt : Integrable Fdlim ν := by
    apply hD.norm.mono' hFdlimMeas
    filter_upwards with z
    change ‖χ z.2 * (if 0 < W z then D z else 0)‖ ≤ ‖D z‖
    simp only [Real.norm_eq_abs, abs_mul]
    have hχnorm : |χ z.2| ≤ 1 := by
      rw [abs_of_nonneg (hχbound z.2).1]
      exact (hχbound z.2).2
    by_cases hwz : 0 < W z
    · simp only [hwz]
      calc
        |χ z.2| * |D z| ≤ 1 * |D z| :=
          mul_le_mul_of_nonneg_right hχnorm (abs_nonneg (D z))
        _ = |D z| := one_mul _
    · simp [hwz]
  have hFklimInt : Integrable Fklim ν := by
    apply hκWsqNormInt.mono' hFklimMeas
    filter_upwards with z
    change ‖χ z.2 * κ z.2 * max (W z) 0 ^ 2‖ ≤
      ‖κ z.2 * (W z * W z)‖
    simp only [Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg (sq_nonneg (max (W z) 0))]
    have hχnorm : |χ z.2| ≤ 1 := by
      rw [abs_of_nonneg (hχbound z.2).1]
      exact (hχbound z.2).2
    have hmaxSq : max (W z) 0 ^ 2 ≤ |W z| * |W z| := by
      calc
        max (W z) 0 ^ 2 ≤ (W z) ^ 2 := positivePartEnergyMaxSqLeSq (W z)
        _ = |W z| * |W z| := by rw [← sq_abs, pow_two]
    calc
      |χ z.2| * |κ z.2| * max (W z) 0 ^ 2 ≤
          1 * |κ z.2| * (|W z| * |W z|) := by
        calc
          |χ z.2| * |κ z.2| * max (W z) 0 ^ 2 ≤
              1 * |κ z.2| * max (W z) 0 ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hχnorm (abs_nonneg _))
              (sq_nonneg _)
          _ ≤ 1 * |κ z.2| * (|W z| * |W z|) := by gcongr
      _ = |κ z.2| * (|W z| * |W z|) := by ring
  have hFglimInt : Integrable Fglim ν := by
    apply hgWNormInt.mono' hFglimMeas
    filter_upwards with z
    change ‖χ z.2 * g z * max (W z) 0‖ ≤ ‖g z * W z‖
    simp only [Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg (le_max_right (W z) 0)]
    have hχnorm : |χ z.2| ≤ 1 := by
      rw [abs_of_nonneg (hχbound z.2).1]
      exact (hχbound z.2).2
    calc
      |χ z.2| * |g z| * max (W z) 0 ≤ 1 * |g z| * |W z| := by
        calc
          |χ z.2| * |g z| * max (W z) 0 ≤
              1 * |g z| * max (W z) 0 := by gcongr
          _ ≤ 1 * |g z| * |W z| := by
            gcongr
            exact max_le (le_abs_self _) (abs_nonneg _)
      _ = |g z| * |W z| := by ring
  have hFrmajor : Integrable (fun z : ℝ × X => M ^ 2 / 2 * ‖a z.2‖) ν :=
    (haComp.norm).const_mul (M ^ 2 / 2)
  have hFrlimInt : Integrable Frlim ν := by
    apply hFrmajor.mono' hFrlimMeas
    filter_upwards [hWbound] with z hz
    change ‖(max (W z) 0 ^ 2 / 2) * a z.2‖ ≤
      M ^ 2 / 2 * ‖a z.2‖
    rw [Real.norm_eq_abs, abs_mul]
    have henergy : max (W z) 0 ^ 2 / 2 ≤ M ^ 2 / 2 := by
      rw [Real.norm_eq_abs] at hz
      have hmaxSq := positivePartEnergyMaxSqLeAbsSq (W z)
      have hWsq : |W z| ^ 2 ≤ M ^ 2 := by
        nlinarith [sq_nonneg (M - |W z|), hMnonneg, abs_nonneg (W z)]
      exact div_le_div_of_nonneg_right (le_trans hmaxSq hWsq) (by norm_num)
    calc
      |max (W z) 0 ^ 2 / 2| * |a z.2| =
          (max (W z) 0 ^ 2 / 2) * ‖a z.2‖ := by
            rw [abs_of_nonneg (by positivity), Real.norm_eq_abs]
      _ ≤ M ^ 2 / 2 * ‖a z.2‖ := mul_le_mul_of_nonneg_right henergy (norm_nonneg _)
  have hFdlim : ∀ᵐ z ∂ν, Tendsto (fun n => Fd n z) atTop (𝓝 (Fdlim z)) := by
    filter_upwards [hA] with z hz
    rcases hβlimits (W z) with ⟨-, -, hsecond⟩
    by_cases hwz : 0 < W z
    · simpa [Fd, Fdlim, hwz, hz] using
        (tendsto_const_nhds.mul (hsecond.mul_const (D z)))
    · have hwz' : ¬ 0 < W z := hwz
      simpa [Fd, Fdlim, hwz'] using
        (tendsto_const_nhds.mul (hsecond.mul_const (D z)))
  have hFklim : ∀ᵐ z ∂ν, Tendsto (fun n => Fk n z) atTop (𝓝 (Fklim z)) := by
    filter_upwards with z
    rcases hβlimits (W z) with ⟨-, hderiv, -⟩
    have hmul : W z * max (W z) 0 = max (W z) 0 ^ 2 := by
      by_cases hwz : 0 ≤ W z
      · simp [max_eq_left hwz, pow_two]
      · have hwz' : W z < 0 := lt_of_not_ge hwz
        simp [max_eq_right (le_of_lt hwz')]
    have hseq : Tendsto (fun n => (χ z.2 * κ z.2 * W z) * deriv (β n) (W z)) atTop
        (𝓝 ((χ z.2 * κ z.2 * W z) * max (W z) 0)) :=
      tendsto_const_nhds.mul hderiv
    have hlimEq : (χ z.2 * κ z.2 * W z) * max (W z) 0 = Fklim z := by
      dsimp [Fklim]
      calc
        (χ z.2 * κ z.2 * W z) * max (W z) 0 =
            χ z.2 * κ z.2 * (W z * max (W z) 0) := by ring
        _ = χ z.2 * κ z.2 * max (W z) 0 ^ 2 := by rw [hmul]
    rw [hlimEq] at hseq
    simpa [Fk] using hseq
  have hFglim : ∀ᵐ z ∂ν, Tendsto (fun n => Fg n z) atTop (𝓝 (Fglim z)) := by
    filter_upwards with z
    rcases hβlimits (W z) with ⟨-, hderiv, -⟩
    simpa [Fg, Fglim, mul_assoc, mul_left_comm, mul_comm] using
      hderiv.const_mul (χ z.2 * g z)
  have hFrlim : ∀ᵐ z ∂ν, Tendsto (fun n => Fr n z) atTop (𝓝 (Frlim z)) := by
    filter_upwards with z
    rcases hβlimits (W z) with ⟨hvalue, -, -⟩
    simpa [Fr, Frlim] using hvalue.mul_const (a z.2)
  have hFdTendsto : Tendsto (fun n => ∫ z, Fd n z ∂ν) atTop
      (𝓝 (∫ z, Fdlim z ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun z => ‖D z‖)
      hFdmeas hD.norm (fun n => hFdBound n) hFdlim
  have hFkTendsto : Tendsto (fun n => ∫ z, Fk n z ∂ν) atTop
      (𝓝 (∫ z, Fklim z ∂ν)) :=
    tendsto_integral_of_dominated_convergence
      (fun z => ‖κ z.2 * (W z * W z)‖) hFkmeas hκWsqNormInt
      (fun n => hFkBound n) hFklim
  have hFgTendsto : Tendsto (fun n => ∫ z, Fg n z ∂ν) atTop
      (𝓝 (∫ z, Fglim z ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun z => ‖g z * W z‖)
      hFgmeas hgWNormInt (fun n => hFgBound n) hFglim
  have hFrTendsto : Tendsto (fun n => ∫ z, Fr n z ∂ν) atTop
      (𝓝 (∫ z, Frlim z ∂ν)) := by
    exact tendsto_integral_of_dominated_convergence
      (fun z => M ^ 2 / 2 * ‖a z.2‖) hFrmeas hFrmajor
      (fun n => hFrBound n) hFrlim
  have hFdProd (n : ℕ) :
      ∫ z, Fd n z ∂ν =
        ∫ τ in Ioo s t, ∫ x, χ x * deriv (deriv (β n)) (w τ x) * D (τ, x) ∂μ ∂volume := by
    simpa [ν, Fd, W, mul_assoc] using integral_prod (Fd n) (hFdInt n)
  have hFkProd (n : ℕ) :
      ∫ z, Fk n z ∂ν =
        ∫ τ in Ioo s t, ∫ x, χ x * κ x * w τ x * deriv (β n) (w τ x) ∂μ ∂volume := by
    simpa [ν, Fk, W] using integral_prod (Fk n) (hFkInt n)
  have hFgProd (n : ℕ) :
      ∫ z, Fg n z ∂ν =
        ∫ τ in Ioo s t, ∫ x, χ x * g (τ, x) * deriv (β n) (w τ x) ∂μ ∂volume := by
    simpa [ν, Fg, W] using integral_prod (Fg n) (hFgInt n)
  have hFrProd (n : ℕ) :
      ∫ z, Fr n z ∂ν =
        ∫ τ in Ioo s t, ∫ x, β n (w τ x) * a x ∂μ ∂volume := by
    simpa [ν, Fr, W] using integral_prod (Fr n) (hFrInt n)
  have hFdlimProd :
      ∫ z, Fdlim z ∂ν =
        ∫ τ in Ioo s t, ∫ x, χ x *
          (if 0 < w τ x then D (τ, x) else 0) ∂μ ∂volume := by
    simpa [ν, Fdlim, W] using integral_prod Fdlim hFdlimInt
  have hFklimProd :
      ∫ z, Fklim z ∂ν =
        ∫ τ in Ioo s t, ∫ x, χ x * κ x * max (w τ x) 0 ^ 2 ∂μ ∂volume := by
    simpa [ν, Fklim, W] using integral_prod Fklim hFklimInt
  have hFglimProd :
      ∫ z, Fglim z ∂ν =
        ∫ τ in Ioo s t, ∫ x, χ x * g (τ, x) * max (w τ x) 0 ∂μ ∂volume := by
    simpa [ν, Fglim, W] using integral_prod Fglim hFglimInt
  have hFrlimProd :
      ∫ z, Frlim z ∂ν =
        ∫ τ in Ioo s t, ∫ x, (max (w τ x) 0 ^ 2 / 2) * a x ∂μ ∂volume := by
    simpa [ν, Frlim, W] using integral_prod Frlim hFrlimInt
  have hFdlimA : Fdlim =ᵐ[ν] fun z => χ z.2 * A z := by
    filter_upwards [hA] with z hz
    have hWz : W z = w z.1 z.2 := rfl
    change χ z.2 * (if 0 < W z then D z else 0) = χ z.2 * A z
    rw [hWz]
    exact congrArg (fun q : ℝ => χ z.2 * q) hz.symm
  have hχAInt : Integrable (fun z : ℝ × X => χ z.2 * A z) ν :=
    hFdlimInt.congr hFdlimA
  have hχAProd :
      ∫ z, χ z.2 * A z ∂ν =
        ∫ τ in Ioo s t, ∫ x, χ x * A (τ, x) ∂μ ∂volume := by
    simpa [ν] using (integral_prod (fun z : ℝ × X => χ z.2 * A z) hχAInt)
  have hFdlimAProd :
      ∫ z, Fdlim z ∂ν =
        ∫ τ in Ioo s t, ∫ x, χ x * A (τ, x) ∂μ ∂volume := by
    calc
      ∫ z, Fdlim z ∂ν = ∫ z, χ z.2 * A z ∂ν := integral_congr_ae hFdlimA
      _ = _ := hχAProd
  have hEq (n : ℕ) :
      E n + c * (∫ z, Fd n z ∂ν) + (∫ z, Fk n z ∂ν) =
        (∫ z, Fg n z ∂ν) + (∫ z, Fr n z ∂ν) := by
    have hlocaln := hlocal (β n) (hβC2 n) (hβvalue n) (hβderiv n) (hβsecond n)
    rw [← hFdProd n, ← hFkProd n, ← hFgProd n, ← hFrProd n] at hlocaln
    simpa [E] using hlocaln
  let leftSeq : ℕ → ℝ := fun n =>
    E n + c * (∫ z, Fd n z ∂ν) + (∫ z, Fk n z ∂ν)
  let rightSeq : ℕ → ℝ := fun n =>
    (∫ z, Fg n z ∂ν) + (∫ z, Fr n z ∂ν)
  have hseqEq : leftSeq = rightSeq := by
    funext n
    exact hEq n
  let leftLimit : ℝ :=
    Elimit + c * (∫ z, Fdlim z ∂ν) + (∫ z, Fklim z ∂ν)
  let rightLimit : ℝ :=
    (∫ z, Fglim z ∂ν) + (∫ z, Frlim z ∂ν)
  have hleft : Tendsto leftSeq atTop (𝓝 leftLimit) := by
    dsimp [leftSeq, leftLimit]
    exact (hE.add (tendsto_const_nhds.mul hFdTendsto)).add hFkTendsto
  have hright : Tendsto rightSeq atTop (𝓝 rightLimit) := by
    dsimp [rightSeq, rightLimit]
    exact hFgTendsto.add hFrTendsto
  have hlimit : leftLimit = rightLimit := by
    have hleft' : Tendsto rightSeq atTop (𝓝 leftLimit) := by
      rw [← hseqEq]
      exact hleft
    exact tendsto_nhds_unique hleft' hright
  dsimp [leftLimit, rightLimit] at hlimit
  rw [hFdlimAProd, hFklimProd, hFglimProd, hFrlimProd] at hlimit
  simpa [leftLimit, rightLimit, Elimit] using hlimit

end GKEK.Internal.Cauchy
