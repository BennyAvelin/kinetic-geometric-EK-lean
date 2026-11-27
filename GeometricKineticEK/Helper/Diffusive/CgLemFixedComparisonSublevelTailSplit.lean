/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Helper.Diffusive.CgLemConvexScaling
public import GeometricKineticEK.Helper.Diffusive.CgEqTiltedTail

/-! Fixed-comparison estimates from a sublevel/tail decomposition. -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open MeasureTheory

private lemma fixedComparison_exp_small_scalar {u y : ℝ} (hy : 0 ≤ y) (huy : |u| ≤ y) :
    0 ≤ |Real.exp u - 1| + Real.exp u + Real.exp (-u) - 2 ∧
      |Real.exp u - 1| + Real.exp u + Real.exp (-u) - 2 ≤
        3 * (Real.exp y - 1) := by
  have hu₁ : Real.exp u ≤ Real.exp y := Real.exp_le_exp.mpr (abs_le.mp huy).2
  have hu₂ : Real.exp (-u) ≤ Real.exp y :=
    Real.exp_le_exp.mpr (by simpa using neg_le_neg (abs_le.mp huy).1)
  have hminus : Real.exp (-y) ≤ Real.exp u :=
    Real.exp_le_exp.mpr (abs_le.mp huy).1
  have hy₁ := Real.add_one_le_exp y
  have hy₂ := Real.add_one_le_exp (-y)
  have hy₀ := Real.one_le_exp hy
  have habs : |Real.exp u - 1| ≤ Real.exp y - 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hsymm : 0 ≤ Real.exp u + Real.exp (-u) - 2 := by
    have hsum := Real.add_one_le_exp u
    have hsum' := Real.add_one_le_exp (-u)
    linarith
  constructor
  · nlinarith [abs_nonneg (Real.exp u - 1)]
  · have hpair : Real.exp u + Real.exp (-u) - 2 ≤ 2 * (Real.exp y - 1) := by
      linarith [hy₀]
    linarith

private lemma fixedComparison_exp_tail_scalar {u y : ℝ} (hy : 0 ≤ y) (huy : |u| ≤ y) :
    0 ≤ |Real.exp u - 1| + Real.exp u + Real.exp (-u) - 2 ∧
      |Real.exp u - 1| + Real.exp u + Real.exp (-u) - 2 ≤ 4 * Real.exp y := by
  have hu₁ : Real.exp u ≤ Real.exp y := Real.exp_le_exp.mpr (abs_le.mp huy).2
  have hu₂ : Real.exp (-u) ≤ Real.exp y :=
    Real.exp_le_exp.mpr (by simpa using neg_le_neg (abs_le.mp huy).1)
  have hsymm : 0 ≤ Real.exp u + Real.exp (-u) - 2 := by
    have hsum := Real.add_one_le_exp u
    have hsum' := Real.add_one_le_exp (-u)
    linarith
  have habs : |Real.exp u - 1| ≤ Real.exp y + 1 := by
    rw [abs_le]
    constructor <;> linarith [Real.exp_nonneg u, Real.exp_nonneg y]
  constructor
  · nlinarith [abs_nonneg (Real.exp u - 1)]
  · have hyone : 1 ≤ Real.exp y := Real.one_le_exp hy
    linarith

private lemma fixedComparison_exp_integrable {N : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin N))) (hKopen : IsOpen K)
    (hKbounded : Bornology.IsBounded K) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (hfcont : ContinuousOn f K) (hfnonneg : ∀ x ∈ K, 0 ≤ f x)
    (a ε : ℝ) (ha : 0 ≤ a) (hε : 0 < ε) :
    IntegrableOn (fun x => Real.exp (-a * f x / ε)) K volume := by
  have hcont : ContinuousOn (fun x => Real.exp (-a * f x / ε)) K := by
    apply Real.continuous_exp.comp_continuousOn
    exact (continuousOn_const.neg.mul hfcont).div_const ε
  have hmeas : AEStronglyMeasurable (fun x => Real.exp (-a * f x / ε))
      (volume.restrict K) := hcont.aestronglyMeasurable hKopen.measurableSet
  have hbound : ∀ᵐ x ∂(volume.restrict K),
      ‖Real.exp (-a * f x / ε)‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem hKopen.measurableSet] with x hx
    have harg : -a * f x / ε ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ hε.le
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (hfnonneg x hx)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using
      (Real.exp_le_one_iff.mpr harg)
  exact IntegrableOn.of_bound (hKbounded.measure_lt_top) hmeas 1 hbound

/-- The sublevel tail split step in the proof of Lemma (cg:lem:fixed-comparison). The fixed sublevel
is controlled by convex scaling, and its complement by the tilted-tail bound. -/
theorem fixedComparison_sublevelTailSplit {N : ℕ}
    (K V : Set (EuclideanSpace ℝ (Fin N)))
    (hKopen : IsOpen K) (hKbounded : Bornology.IsBounded K) (hKconvex : Convex ℝ K)
    (hKzero : (0 : EuclideanSpace ℝ (Fin N)) ∈ K)
    (hVopen : IsOpen V) (hKclosure : closure K ⊆ V) (hVconvex : Convex ℝ V)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (hfconvex : ConvexOn ℝ V f)
    (hfnonneg : ∀ x ∈ V, 0 ≤ f x) (hfzero : f 0 = 0)
    (R : EuclideanSpace ℝ (Fin N) → ℝ)
    (hRmeas : AEStronglyMeasurable R (volume.restrict K))
    (hRbound : ∀ x ∈ K, |R x| ≤ f x / 8)
    (δ tδ ε : ℝ) (hδ : 0 < δ ∧ δ < 1 / 8) (htδ : 0 < tδ) (hε : 0 < ε)
    (hRsmall : ∀ x ∈ K, f x ≤ tδ → |R x| ≤ δ * f x) :
    let Z : ℝ := ∫ x in K, Real.exp (-f x / ε)
    let θ : EuclideanSpace ℝ (Fin N) → ℝ := fun x => Real.exp (-R x / ε)
    0 < Z ∧
      (∫ x in K,
        (|θ x - 1| + θ x + (θ x)⁻¹ - 2) * Real.exp (-f x / ε)) / Z ≤
        3 * ((1 - δ)⁻¹ ^ N - 1) +
          (4 : ℝ) ^ (N + 1) * Real.exp (-tδ / (4 * ε)) := by
  let hKV : K ⊆ V := subset_closure.trans hKclosure
  let hfV : ConvexOn ℝ V f := ⟨hVconvex, hfconvex.2⟩
  let hfK : ConvexOn ℝ K f := hfV.subset hKV hKconvex
  let μ : Measure (EuclideanSpace ℝ (Fin N)) := volume.restrict K
  let S : Set (EuclideanSpace ℝ (Fin N)) := {x | f x ≤ tδ}
  let B : EuclideanSpace ℝ (Fin N) → ℝ := fun x => Real.exp (-f x / ε)
  let c : ℝ := 1 - δ
  have hc : 0 < c ∧ c ≤ 1 := by dsimp [c]; constructor <;> linarith [hδ.1, hδ.2]
  let C : EuclideanSpace ℝ (Fin N) → ℝ := fun x => Real.exp (-c * f x / ε)
  let D : EuclideanSpace ℝ (Fin N) → ℝ := fun x => C x - B x
  let H : EuclideanSpace ℝ (Fin N) → ℝ := fun x => Real.exp (-(1 - (1 / 8 : ℝ)) * f x / ε)
  let θ : EuclideanSpace ℝ (Fin N) → ℝ := fun x => Real.exp (-R x / ε)
  let F : EuclideanSpace ℝ (Fin N) → ℝ := fun x =>
    (|θ x - 1| + θ x + (θ x)⁻¹ - 2) * B x
  change 0 < (∫ x in K, B x) ∧
    (∫ x in K, F x) / (∫ x in K, B x) ≤
      3 * ((1 - δ)⁻¹ ^ N - 1) +
        (4 : ℝ) ^ (N + 1) * Real.exp (-tδ / (4 * ε))
  have hKfinite : volume K ≠ ⊤ := (hKbounded.measure_lt_top).ne
  have hfcont : ContinuousOn f K := (hfV.continuousOn hVopen).mono hKV
  have hfmeas : AEStronglyMeasurable f μ :=
    hfcont.aestronglyMeasurable hKopen.measurableSet
  have hBint : IntegrableOn B K volume := by
    simpa [B] using fixedComparison_exp_integrable K hKopen hKbounded f hfcont
      (fun x hx => hfnonneg x (hKV hx)) 1 ε (by norm_num) hε
  have hBnonneg : ∀ x ∈ K, 0 ≤ B x := by
    intro x hx
    exact (Real.exp_pos _).le
  have hBsupport : Function.support B = Set.univ := by
    ext x
    simp [B, Real.exp_ne_zero]
  have hKpositive : 0 < volume K := hKopen.measure_pos volume ⟨0, hKzero⟩
  have hBintμ : Integrable B μ := by simpa [μ, IntegrableOn] using hBint
  have hBsupportpos : 0 < μ (Function.support B) := by
    rw [hBsupport]
    simpa [μ] using hKpositive
  have hZμ : 0 < ∫ x, B x ∂μ :=
    (integral_pos_iff_support_of_nonneg (f := B)
      (fun x => le_of_lt (Real.exp_pos _)) hBintμ).2 hBsupportpos
  have hZ : 0 < ∫ x in K, B x := by simpa [μ] using hZμ
  have hZeq : (∫ x in K, B x) = ∫ x, B x ∂μ := rfl
  have hZpos : 0 < ∫ x, B x ∂μ := by simpa [μ] using hZ
  have hCint : IntegrableOn C K volume := by
    apply fixedComparison_exp_integrable K hKopen hKbounded f hfcont
      (fun x hx => hfnonneg x (hKV hx)) c ε
      (by dsimp [c]; linarith [hδ.2]) hε
  have hHint : IntegrableOn H K volume := by
    apply fixedComparison_exp_integrable K hKopen hKbounded f hfcont
      (fun x hx => hfnonneg x (hKV hx)) (1 - (1 / 8 : ℝ)) ε
      (by norm_num) hε
  have hCintμ : Integrable C μ := by simpa [μ, IntegrableOn] using hCint
  have hHintμ : Integrable H μ := by simpa [μ, IntegrableOn] using hHint
  have hDint : Integrable D μ := by
    dsimp [D]
    exact hCintμ.sub hBintμ
  have hDnonneg : 0 ≤ᵐ[μ] D := by
    filter_upwards [ae_restrict_mem hKopen.measurableSet] with x hx
    have hfx : 0 ≤ f x := hfnonneg x (hKV hx)
    have hc : 0 < c ∧ c ≤ 1 := by dsimp [c]; constructor <;> linarith [hδ.1, hδ.2]
    have harg : -f x / ε ≤ -c * f x / ε := by
      apply div_le_div_of_nonneg_right _ hε.le
      nlinarith
    dsimp [D, C, B]
    exact sub_nonneg.mpr (Real.exp_le_exp.mpr harg)
  have hFmeas : AEStronglyMeasurable F μ := by
    have htheta : AEStronglyMeasurable θ μ := by
      have hcont : Continuous (fun r : ℝ => Real.exp (-r / ε)) := by fun_prop
      exact hcont.comp_aestronglyMeasurable hRmeas
    have hthetaInv : AEStronglyMeasurable (fun x => (θ x)⁻¹) μ := htheta.inv₀
    have hBmeas : AEStronglyMeasurable B μ := by
      exact (Real.continuous_exp.comp_continuousOn
        (hfcont.neg.div_const ε)).aestronglyMeasurable hKopen.measurableSet
    have habs : AEStronglyMeasurable (fun x => |θ x - 1|) μ :=
      continuous_abs.comp_aestronglyMeasurable (htheta.sub aestronglyMeasurable_const)
    have hsum : AEStronglyMeasurable
        (fun x => |θ x - 1| + θ x + (θ x)⁻¹) μ :=
      (habs.add htheta).add hthetaInv
    have hcoef : AEStronglyMeasurable
        (fun x => |θ x - 1| + θ x + (θ x)⁻¹ - 2) μ :=
      hsum.sub aestronglyMeasurable_const
    exact hcoef.mul hBmeas
  have hpointTail : ∀ x ∈ K, 0 ≤ F x ∧ F x ≤ 4 * H x := by
    intro x hx
    have hfx : 0 ≤ f x := hfnonneg x (hKV hx)
    have hy : 0 ≤ f x / (8 * ε) := by positivity
    have hu : |(-R x) / ε| ≤ f x / (8 * ε) := by
      calc
        |(-R x) / ε| = |R x| / ε := by simp [abs_div, abs_neg, abs_of_pos hε]
        _ ≤ (f x / 8) / ε := div_le_div_of_nonneg_right (hRbound x hx) hε.le
        _ = f x / (8 * ε) := by ring
    have hs := fixedComparison_exp_tail_scalar hy hu
    have hinv : (Real.exp (-R x / ε))⁻¹ = Real.exp (-(-R x / ε)) :=
      (Real.exp_neg _).symm
    have hcoeff :
        0 ≤ |θ x - 1| + θ x + (θ x)⁻¹ - 2 ∧
        |θ x - 1| + θ x + (θ x)⁻¹ - 2 ≤ 4 * Real.exp (f x / (8 * ε)) := by
      simpa [θ, hinv] using hs
    have hprod :
        (|θ x - 1| + θ x + (θ x)⁻¹ - 2) * B x ≤
          (4 * Real.exp (f x / (8 * ε))) * B x :=
      mul_le_mul_of_nonneg_right hcoeff.2 (Real.exp_nonneg _)
    have hExp :
        Real.exp (f x / (8 * ε)) * B x = H x := by
      dsimp [B, H]
      rw [← Real.exp_add]
      congr 1
      field_simp [ne_of_gt hε]
      ring_nf
    have hHle : H x ≤ 1 := by
      dsimp [H]
      apply Real.exp_le_one_iff.mpr
      apply div_nonpos_of_nonpos_of_nonneg _ hε.le
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) hfx
    constructor
    · dsimp [F]
      exact mul_nonneg hcoeff.1 (Real.exp_nonneg _)
    · calc
        F x ≤ (4 * Real.exp (f x / (8 * ε))) * B x := by simpa [F] using hprod
        _ = 4 * H x := by
          calc
            _ = 4 * (Real.exp (f x / (8 * ε)) * B x) := by ring
            _ = 4 * H x := by rw [hExp]
  have hFint : IntegrableOn F K volume := by
    apply IntegrableOn.of_bound hKfinite.lt_top hFmeas 4
    filter_upwards [ae_restrict_mem hKopen.measurableSet] with x hx
    have hFx := hpointTail x hx
    have hHle : H x ≤ 1 := by
      dsimp [H]
      apply Real.exp_le_one_iff.mpr
      apply div_nonpos_of_nonpos_of_nonneg _ hε.le
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (hfnonneg x (hKV hx))
    have hFbound : F x ≤ 4 := hFx.2.trans (by nlinarith [hHle])
    rw [Real.norm_eq_abs, abs_of_nonneg hFx.1]
    exact hFbound
  have hFintμ : Integrable F μ := by simpa [μ, IntegrableOn] using hFint
  have hKae : ∀ᵐ x ∂μ, x ∈ K := by
    simpa [μ] using (ae_restrict_mem hKopen.measurableSet : ∀ᵐ x ∂(volume.restrict K), x ∈ K)
  have hS : NullMeasurableSet S μ := hfmeas.nullMeasurableSet_le aestronglyMeasurable_const
  have hsplit := integral_add_compl₀ hS hFintμ
  have hsmallPoint : F ≤ᵐ[μ.restrict S] fun x => 3 * D x := by
    change ∀ᵐ x ∂(μ.restrict S), F x ≤ 3 * D x
    apply (ae_restrict_iff'₀ hS).2
    filter_upwards [hKae] with x hxK hxS
    have hfx : 0 ≤ f x := hfnonneg x (hKV hxK)
    have hy : 0 ≤ δ * f x / ε :=
      div_nonneg (mul_nonneg hδ.1.le hfx) hε.le
    have hu : |(-R x) / ε| ≤ δ * f x / ε := by
      calc
        |(-R x) / ε| = |R x| / ε := by simp [abs_div, abs_neg, abs_of_pos hε]
        _ ≤ (δ * f x) / ε := div_le_div_of_nonneg_right (hRsmall x hxK hxS) hε.le
    have hs := fixedComparison_exp_small_scalar hy hu
    have hinv : (Real.exp (-R x / ε))⁻¹ = Real.exp (-(-R x / ε)) :=
      (Real.exp_neg _).symm
    have hcoeff :
        0 ≤ |θ x - 1| + θ x + (θ x)⁻¹ - 2 ∧
        |θ x - 1| + θ x + (θ x)⁻¹ - 2 ≤ 3 * (Real.exp (δ * f x / ε) - 1) := by
      simpa [θ, hinv] using hs
    have hexp :
        (Real.exp (δ * f x / ε) - 1) * B x = D x := by
      dsimp [B, D, C, c]
      rw [sub_mul, one_mul, ← Real.exp_add]
      congr 1
      field_simp [ne_of_gt hε]
      ring_nf
    have hmul :
        (|θ x - 1| + θ x + (θ x)⁻¹ - 2) * B x ≤
          (3 * (Real.exp (δ * f x / ε) - 1)) * B x :=
      mul_le_mul_of_nonneg_right hcoeff.2 (Real.exp_nonneg _)
    have : F x ≤ 3 * D x := by
      calc
        F x ≤ (3 * (Real.exp (δ * f x / ε) - 1)) * B x := by simpa [F] using hmul
        _ = 3 * D x := by calc
          _ = 3 * ((Real.exp (δ * f x / ε) - 1) * B x) := by ring
          _ = 3 * D x := by rw [hexp]
    exact this
  have hsmallIntegral :
      (∫ x in S, F x ∂μ) ≤ 3 * (∫ x, D x ∂μ) := by
    calc
      (∫ x in S, F x ∂μ) ≤ ∫ x in S, (fun x => 3 * D x) x ∂μ := by
        apply integral_mono_of_nonneg
        · change ∀ᵐ x ∂(μ.restrict S), 0 ≤ F x
          apply (ae_restrict_iff'₀ hS).2
          filter_upwards [hKae] with x hxK hxS
          exact (hpointTail x hxK).1
        · exact (hDint.const_mul 3).mono_measure Measure.restrict_le_self
        · exact hsmallPoint
      _ ≤ ∫ x, (fun x => 3 * D x) x ∂μ := by
        apply setIntegral_le_integral
        · exact hDint.const_mul 3
        · filter_upwards [hDnonneg] with x hx
          exact mul_nonneg (by norm_num) hx
      _ = 3 * (∫ x, D x ∂μ) := by rw [integral_const_mul]
  have hDvalue : (∫ x, D x ∂μ) ≤ (c⁻¹ ^ N - 1) * (∫ x, B x ∂μ) := by
    have hscale := convexScaling K hKopen hKconvex hKzero f hfK
      (fun x hx => hfnonneg x (hKV hx)) hfzero ε hε hZ
    have hscaled := hscale.1 c hc.1 hc.2
    have hCeq : (∫ x, C x ∂μ) = (∫ x in K, Real.exp (-c * f x / ε)) := rfl
    have hBeq : (∫ x, B x ∂μ) = (∫ x in K, Real.exp (-f x / ε)) := rfl
    have hDintEq : (∫ x, D x ∂μ) = (∫ x, C x ∂μ) - (∫ x, B x ∂μ) := by
      dsimp [D]
      rw [integral_sub hCintμ hBintμ]
    have hZval : (∫ x in K, Real.exp (-f x / ε)) = ∫ x, B x ∂μ :=
      hZeq.symm
    have hCupper : (∫ x in K, Real.exp (-c * f x / ε)) ≤
        c⁻¹ ^ N * (∫ x, B x ∂μ) := by
      simpa [convexScaling] using hscaled.2
    rw [hDintEq, hCeq, hBeq, hZval]
    nlinarith
  have hsmallRatio :
      (∫ x in S, F x ∂μ) / (∫ x, B x ∂μ) ≤ 3 * (c⁻¹ ^ N - 1) := by
    apply (div_le_iff₀ hZpos).2
    nlinarith [hsmallIntegral, hDvalue]
  have htailEq :
      (∫ x in Sᶜ, H x ∂μ) =
        ∫ x in {x ∈ K | tδ < f x}, H x := by
    have hsets : K ∩ Sᶜ = {x ∈ K | tδ < f x} := by
      ext x
      simp [S, not_le]
    change (∫ x, H x ∂(μ.restrict Sᶜ)) =
      (∫ x, H x ∂(volume.restrict {x ∈ K | tδ < f x}))
    rw [Measure.restrict_restrict₀ hS.compl, Set.inter_comm, hsets]
  have htailPoint : F ≤ᵐ[μ.restrict Sᶜ] fun x => 4 * H x := by
    change ∀ᵐ x ∂(μ.restrict Sᶜ), F x ≤ 4 * H x
    apply (ae_restrict_iff'₀ hS.compl).2
    filter_upwards [hKae] with x hxK hxS
    exact (hpointTail x hxK).2
  have htailIntegral :
      (∫ x in Sᶜ, F x ∂μ) ≤ 4 * (∫ x in {x ∈ K | tδ < f x}, H x) := by
    calc
      (∫ x in Sᶜ, F x ∂μ) ≤ ∫ x in Sᶜ, (fun x => 4 * H x) x ∂μ := by
        apply integral_mono_of_nonneg
        · change ∀ᵐ x ∂(μ.restrict Sᶜ), 0 ≤ F x
          apply (ae_restrict_iff'₀ hS.compl).2
          filter_upwards [hKae] with x hxK hxS
          exact (hpointTail x hxK).1
        · exact (hHintμ.const_mul 4).mono_measure Measure.restrict_le_self
        · exact htailPoint
      _ = 4 * (∫ x in Sᶜ, H x ∂μ) := by rw [integral_const_mul]
      _ = 4 * (∫ x in {x ∈ K | tδ < f x}, H x) := by rw [htailEq]
  have htilt := tiltedTail K hKopen hKconvex hKzero f hfK
    (fun x hx => hfnonneg x (hKV hx)) hfzero ε hε hZ (1 / 8 : ℝ)
    ⟨by norm_num, by norm_num⟩ tδ htδ
  have htailRatio :
      (∫ x in {x ∈ K | tδ < f x}, H x) / (∫ x, B x ∂μ) ≤
        (4 : ℝ) ^ N * Real.exp (-tδ / (4 * ε)) := by
    have hZval : (∫ x in K, Real.exp (-f x / ε)) = ∫ x, B x ∂μ :=
      hZeq.symm
    have hfirst :
        (∫ x in {x ∈ K | tδ < f x}, H x) / (∫ x, B x ∂μ) ≤
          Real.exp (-tδ / (4 * ε)) *
            (∫ x in K, Real.exp (-(1 / 4 : ℝ) * f x / ε)) /
              (∫ x in K, Real.exp (-f x / ε)) := by
      simpa [H, hZval] using htilt.1
    have hsecond :
        Real.exp (-tδ / (4 * ε)) *
          (∫ x in K, Real.exp (-(1 / 4 : ℝ) * f x / ε)) /
            (∫ x in K, Real.exp (-f x / ε)) ≤
          (4 : ℝ) ^ N * Real.exp (-tδ / (4 * ε)) := by
      simpa using htilt.2
    exact hfirst.trans hsecond
  have htotal :
      (∫ x in K, F x) = (∫ x in S, F x ∂μ) + (∫ x in Sᶜ, F x ∂μ) := by
    simpa [μ] using hsplit.symm
  have hfinal :
      (∫ x in K, F x) / (∫ x in K, B x) ≤
        3 * (c⁻¹ ^ N - 1) + (4 : ℝ) ^ (N + 1) * Real.exp (-tδ / (4 * ε)) := by
    rw [htotal, hZeq]
    have hnum :
        (∫ x in S, F x ∂μ) + (∫ x in Sᶜ, F x ∂μ) ≤
          3 * (c⁻¹ ^ N - 1) * (∫ x, B x ∂μ) +
            ((4 : ℝ) ^ (N + 1) * Real.exp (-tδ / (4 * ε))) * (∫ x, B x ∂μ) := by
      have hsmallmul : (∫ x in S, F x ∂μ) ≤
          3 * (c⁻¹ ^ N - 1) * (∫ x, B x ∂μ) := by
        exact (div_le_iff₀ hZpos).mp hsmallRatio
      have htailmul : (∫ x in Sᶜ, F x ∂μ) ≤
          ((4 : ℝ) ^ (N + 1) * Real.exp (-tδ / (4 * ε))) * (∫ x, B x ∂μ) := by
        have hfourpow : 4 * ((4 : ℝ) ^ N) = (4 : ℝ) ^ (N + 1) := by
          rw [pow_succ]
          ring
        have hmul := (div_le_iff₀ hZpos).mp htailRatio
        calc
          (∫ x in Sᶜ, F x ∂μ) ≤ 4 * (∫ x in {x ∈ K | tδ < f x}, H x) := htailIntegral
          _ ≤ 4 * ((4 : ℝ) ^ N * Real.exp (-tδ / (4 * ε)) *
                (∫ x, B x ∂μ)) := mul_le_mul_of_nonneg_left hmul (by norm_num)
          _ = ((4 : ℝ) ^ (N + 1) * Real.exp (-tδ / (4 * ε))) *
                (∫ x, B x ∂μ) := by
            calc
              _ = (4 * ((4 : ℝ) ^ N) * Real.exp (-tδ / (4 * ε))) *
                    (∫ x, B x ∂μ) := by ring
              _ = ((4 : ℝ) ^ (N + 1) * Real.exp (-tδ / (4 * ε))) *
                    (∫ x, B x ∂μ) := by rw [hfourpow]
      linarith
    apply (div_le_iff₀ hZpos).2
    calc
      (∫ x in S, F x ∂μ) + (∫ x in Sᶜ, F x ∂μ) ≤
          (3 * (c⁻¹ ^ N - 1) + (4 : ℝ) ^ (N + 1) * Real.exp (-tδ / (4 * ε))) *
            (∫ x, B x ∂μ) := by
        nlinarith [hnum]
      _ = _ := by ring
  simpa [c] using And.intro hZ hfinal

end GKEK.Internal.Diffusive
