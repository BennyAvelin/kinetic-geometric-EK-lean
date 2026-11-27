/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Segment and kernel bounds for the Bogovskii operator on a cube
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal Convolution

namespace GKEK.Internal.Wells

private theorem eLpNorm_two_sq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ ^ (2 : ℝ) = ENNReal.ofReal (∫ x, f x ^ 2 ∂μ) := by
  have hpow := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
    hf.aestronglyMeasurable
  have hpow' : eLpNorm f 2 μ ^ (2 : ℝ) =
      ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
    convert hpow using 1 <;> norm_num
  rw [hpow']
  have hlin : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ := by
    apply lintegral_congr
    intro x
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hlin]
  exact (ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _)).symm

private theorem eLpNorm_two_toReal_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal ^ (2 : ℝ) = ∫ x, f x ^ 2 ∂μ := by
  have h := congrArg ENNReal.toReal (eLpNorm_two_sq_integral hf)
  rw [← ENNReal.toReal_rpow] at h
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae
    (Eventually.of_forall fun x => sq_nonneg (f x)))] at h
  exact h

private theorem scalar_convolution_memLp_two_bound {d : ℕ}
    (f k : GKEK.Pos d → ℝ) (hf : MemLp f 2 volume) (hfint : Integrable f volume)
    (hfnn : ∀ x, 0 ≤ f x) (hk : Integrable k volume) (hknn : ∀ x, 0 ≤ k x) :
    MemLp (fun x => ∫ y, f y * k (x-y) ∂volume) 2 volume ∧
    eLpNorm (fun x => ∫ y, f y * k (x-y) ∂volume) 2 volume ≤
      ENNReal.ofReal (∫ y, k y ∂volume) * eLpNorm f 2 volume := by
  let H : GKEK.Pos d → ℝ := fun x => ∫ y, f y * k (x-y) ∂volume
  have hprod1 : Integrable (fun p : GKEK.Pos d × GKEK.Pos d => f p.2 * k (p.1-p.2))
      (volume.prod volume) := by
    have h := hfint.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hk
    simpa [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using h
  have hHint : Integrable H volume := by
    have h := hprod1.integral_prod_left
    simpa [H] using h
  have hHsm : AEStronglyMeasurable H volume := hHint.aestronglyMeasurable
  have hfSq : Integrable (fun y => f y ^ 2) volume := hf.integrable_sq
  have hprod2 : Integrable (fun p : GKEK.Pos d × GKEK.Pos d => f p.2 ^ 2 * k (p.1-p.2))
      (volume.prod volume) := by
    have h := hfSq.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hk
    simpa [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using h
  have hI2 : Integrable (fun x => ∫ y, f y ^ 2 * k (x-y) ∂volume) volume := by
    have h := hprod2.integral_norm_prod_left
    refine h.congr ?_
    filter_upwards with x
    apply integral_congr_ae
    filter_upwards with y
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hknn _))]
  have hsec : ∀ᵐ x ∂volume, Integrable (fun y => f y ^ 2 * k (x-y)) volume := by
    simpa [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hprod2.prod_right_ae
  have hm : 0 ≤ ∫ x, k x ∂volume :=
    integral_nonneg_of_ae (Eventually.of_forall hknn)
  have hmass (x : GKEK.Pos d) :
      ∫ y, k (x-y) ∂volume = ∫ y, k y ∂volume :=
    integral_sub_left_eq_self k volume x
  have hI2nn (x : GKEK.Pos d) : 0 ≤ ∫ y, f y ^ 2 * k (x-y) ∂volume :=
    integral_nonneg_of_ae (Eventually.of_forall fun y => mul_nonneg (sq_nonneg _) (hknn _))
  have hbound : ∀ᵐ x ∂volume, H x ^ 2 ≤ (∫ y, k y ∂volume) *
      (∫ y, f y ^ 2 * k (x-y) ∂volume) := by
    filter_upwards [hsec] with x hx
    let a : GKEK.Pos d → ℝ := fun y => Real.sqrt (k (x-y))
    let b : GKEK.Pos d → ℝ := fun y => f y * Real.sqrt (k (x-y))
    have hkx : AEStronglyMeasurable (fun y => k (x-y)) volume :=
      hk.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_left_of_right_invariant volume x)
    have hasm : AEStronglyMeasurable a volume := by
      dsimp [a]
      exact Real.continuous_sqrt.comp_aestronglyMeasurable hkx
    have hbsm : AEStronglyMeasurable b volume := by
      dsimp [b]
      exact hf.aestronglyMeasurable.mul hasm
    have haInt : Integrable (fun y => a y ^ 2) volume := by
      have htrans := hk.comp_sub_left x
      refine htrans.congr ?_
      filter_upwards with y
      dsimp [a]
      nlinarith [Real.sq_sqrt (hknn (x-y))]
    have hbInt : Integrable (fun y => b y ^ 2) volume := by
      refine hx.congr ?_
      filter_upwards with y
      dsimp [b]
      rw [mul_pow]
      nlinarith [Real.sq_sqrt (hknn (x-y))]
    have haMem : MemLp a (ENNReal.ofReal (2 : ℝ)) volume := by
      simpa only [ENNReal.ofReal_ofNat] using (memLp_two_iff_integrable_sq hasm).2 haInt
    have hbMem : MemLp b (ENNReal.ofReal (2 : ℝ)) volume := by
      simpa only [ENNReal.ofReal_ofNat] using (memLp_two_iff_integrable_sq hbsm).2 hbInt
    have hpq : (2 : ℝ).HolderConjugate 2 :=
      Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
    have hholder := integral_mul_norm_le_Lp_mul_Lq hpq hbMem haMem
    have hprod_eq : (∫ y, f y * k (x-y) ∂volume) =
        ∫ y, ‖b y‖ * ‖a y‖ ∂volume := by
      apply integral_congr_ae
      filter_upwards with y
      have ha0 : 0 ≤ a y := Real.sqrt_nonneg _
      have hb0 : 0 ≤ b y := mul_nonneg (hfnn _) ha0
      rw [Real.norm_of_nonneg hb0, Real.norm_of_nonneg ha0]
      dsimp [a, b]
      calc
        f y * k (x-y) = f y * (Real.sqrt (k (x-y)) * Real.sqrt (k (x-y))) := by
          rw [Real.mul_self_sqrt (hknn (x-y))]
        _ = f y * Real.sqrt (k (x-y)) * Real.sqrt (k (x-y)) := by ring
    have haSq : ∫ y, ‖a y‖ ^ (2 : ℝ) ∂volume = ∫ y, k (x-y) ∂volume := by
      apply integral_congr_ae
      filter_upwards with y
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.rpow_ofNat]
      exact Real.sq_sqrt (hknn (x-y))
    have hbSq : ∫ y, ‖b y‖ ^ (2 : ℝ) ∂volume = ∫ y, f y ^ 2 * k (x-y) ∂volume := by
      apply integral_congr_ae
      filter_upwards with y
      have hb0 : 0 ≤ b y := mul_nonneg (hfnn _) (Real.sqrt_nonneg _)
      rw [Real.norm_of_nonneg hb0, Real.rpow_ofNat, mul_pow]
      rw [Real.sq_sqrt (hknn (x-y))]
    have hholder' : H x ≤
        ((∫ y, f y ^ 2 * k (x-y) ∂volume) ^ (1/2 : ℝ)) *
          ((∫ y, k (x-y) ∂volume) ^ (1/2 : ℝ)) := by
      dsimp [H]
      rw [hprod_eq]
      calc
        ∫ y, ‖b y‖ * ‖a y‖ ∂volume ≤
            (∫ y, ‖b y‖ ^ (2 : ℝ) ∂volume) ^ (1 / 2) *
              (∫ y, ‖a y‖ ^ (2 : ℝ) ∂volume) ^ (1 / 2) := hholder
        _ = _ := by rw [hbSq, haSq]
    have hholder'' : H x ≤
        Real.sqrt (∫ y, f y ^ 2 * k (x-y) ∂volume) *
          Real.sqrt (∫ y, k (x-y) ∂volume) := by
      simpa [Real.sqrt_eq_rpow] using hholder'
    have hmass' : ∫ y, k (x-y) ∂volume = ∫ y, k y ∂volume := hmass x
    have hnonnegI : 0 ≤ ∫ y, f y ^ 2 * k (x-y) ∂volume := hI2nn x
    have hnonnegH : 0 ≤ H x :=
      integral_nonneg_of_ae (Eventually.of_forall fun y => mul_nonneg (hfnn _) (hknn _))
    rw [hmass'] at hholder''
    calc
      H x ^ 2 ≤ (Real.sqrt (∫ y, f y ^ 2 * k (x-y) ∂volume) *
          Real.sqrt (∫ y, k y ∂volume)) ^ 2 := by nlinarith [hnonnegH]
      _ = (∫ y, k y ∂volume) * (∫ y, f y ^ 2 * k (x-y) ∂volume) := by
        rw [mul_pow, Real.sq_sqrt hm, Real.sq_sqrt hnonnegI]
        ring
  have hdouble :
      ∫ x, (∫ y, f y ^ 2 * k (x-y) ∂volume) ∂volume =
        (∫ y, k y ∂volume) * (∫ y, f y ^ 2 ∂volume) := by
    let F : GKEK.Pos d × GKEK.Pos d → ℝ := fun p => f p.2 ^ 2 * k (p.1-p.2)
    calc
      ∫ x, (∫ y, f y ^ 2 * k (x-y) ∂volume) ∂volume = ∫ p, F p ∂(volume.prod volume) := by
        symm
        exact MeasureTheory.integral_prod F hprod2
      _ = ∫ y, (∫ x, F (x,y) ∂volume) ∂volume :=
        MeasureTheory.integral_prod_symm F hprod2
      _ = ∫ y, f y ^ 2 * (∫ x, k x ∂volume) ∂volume := by
        apply integral_congr_ae
        filter_upwards with y
        simp only [F]
        rw [integral_const_mul, integral_sub_right_eq_self]
      _ = (∫ y, k y ∂volume) * (∫ y, f y ^ 2 ∂volume) := by
        rw [integral_mul_const]
        ring
  have hH2int : Integrable (fun x => H x ^ 2) volume := by
    have hupper : Integrable
        (fun x => (∫ y, k y ∂volume) *
          (∫ y, f y ^ 2 * k (x-y) ∂volume)) := hI2.const_mul _
    have hHsqsm : AEStronglyMeasurable (fun x => H x ^ 2) volume := by
      exact hHsm.pow 2
    apply hupper.mono' hHsqsm
    filter_upwards [hbound] with x hx
    have hU : 0 ≤ (∫ y, k y ∂volume) *
        (∫ y, f y ^ 2 * k (x-y) ∂volume) := mul_nonneg hm (hI2nn x)
    simpa [Real.norm_of_nonneg (sq_nonneg (H x)), Real.norm_of_nonneg hU] using hx
  have hH2le : ∫ x, H x ^ 2 ∂volume ≤
      (∫ y, k y ∂volume) ^ 2 * (∫ y, f y ^ 2 ∂volume) := by
    calc
      ∫ x, H x ^ 2 ∂volume ≤
          ∫ x, (∫ y, k y ∂volume) * (∫ y, f y ^ 2 * k (x-y) ∂volume) ∂volume :=
        integral_mono_ae hH2int (hI2.const_mul _) hbound
      _ = _ := by rw [integral_const_mul, hdouble]; ring
  have hHmem : MemLp H 2 volume := (memLp_two_iff_integrable_sq hHsm).2 hH2int
  have hToH := eLpNorm_two_toReal_sq hHmem
  have hToF := eLpNorm_two_toReal_sq hf
  have hToHnat : (eLpNorm H 2 volume).toReal ^ (2 : ℕ) =
      ∫ x, H x ^ 2 ∂volume := by
    convert hToH using 1
    norm_num
  have hToFnat : (eLpNorm f 2 volume).toReal ^ (2 : ℕ) =
      ∫ x, f x ^ 2 ∂volume := by
    convert hToF using 1
    norm_num
  have hreal : (eLpNorm H 2 volume).toReal ≤
      (∫ y, k y ∂volume) * (eLpNorm f 2 volume).toReal := by
    have hm' : 0 ≤ ∫ y, k y ∂volume := hm
    have hHnn : 0 ≤ (eLpNorm H 2 volume).toReal := by positivity
    have hfnn' : 0 ≤ (eLpNorm f 2 volume).toReal := by positivity
    by_contra hbad
    have hlt : (∫ y, k y ∂volume) * (eLpNorm f 2 volume).toReal <
        (eLpNorm H 2 volume).toReal := lt_of_not_ge hbad
    have hprodNN : 0 ≤ (∫ y, k y ∂volume) * (eLpNorm f 2 volume).toReal :=
      mul_nonneg hm' hfnn'
    have hpos : 0 < (eLpNorm H 2 volume).toReal := lt_of_le_of_lt hprodNN hlt
    have hfac : 0 < ((eLpNorm H 2 volume).toReal -
        (∫ y, k y ∂volume) * (eLpNorm f 2 volume).toReal) *
        ((eLpNorm H 2 volume).toReal +
        (∫ y, k y ∂volume) * (eLpNorm f 2 volume).toReal) :=
      mul_pos (sub_pos.mpr hlt) (add_pos_of_pos_of_nonneg hpos hprodNN)
    have hsqbound : (eLpNorm H 2 volume).toReal ^ 2 ≤
        ((∫ y, k y ∂volume) * (eLpNorm f 2 volume).toReal) ^ 2 := by
      calc
        (eLpNorm H 2 volume).toReal ^ 2 = ∫ x, H x ^ 2 ∂volume := hToHnat
        _ ≤ (∫ y, k y ∂volume) ^ 2 * (∫ y, f y ^ 2 ∂volume) := hH2le
        _ = ((∫ y, k y ∂volume) * (eLpNorm f 2 volume).toReal) ^ 2 := by
          rw [← hToFnat]
          ring
    nlinarith [hfac, hsqbound]
  have hprodNe : ENNReal.ofReal (∫ y, k y ∂volume) * eLpNorm f 2 volume ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top
  have hreal' : (eLpNorm H 2 volume).toReal ≤
      (ENNReal.ofReal (∫ y, k y ∂volume) * eLpNorm f 2 volume).toReal := by
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hm] using hreal
  have hnorm : eLpNorm H 2 volume ≤
      ENNReal.ofReal (∫ y, k y ∂volume) * eLpNorm f 2 volume := by
    have h := ENNReal.ofReal_le_ofReal hreal'
    simpa [ENNReal.ofReal_toReal hHmem.eLpNorm_ne_top,
      ENNReal.ofReal_toReal hf.eLpNorm_ne_top, ENNReal.ofReal_toReal hprodNe] using h
  exact ⟨hHmem, hnorm⟩

private theorem bog_profile_support_subset_cube {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    (omegaProfile : GKEK.Pos d → ℝ)
    (hω_support : tsupport omegaProfile ⊆ Metric.ball c (ℓ / 2)) :
    tsupport omegaProfile ⊆ Q := by
  intro z hz
  have hzBall : dist z c < ℓ / 2 := hω_support hz
  have hzNorm : ‖z - c‖ < ℓ / 2 := by
    simpa [dist_eq_norm] using hzBall
  rw [hQ]
  intro i
  have hcoord : ‖(z - c) i‖ ≤ ‖z - c‖ := PiLp.norm_apply_le (z - c) i
  exact lt_of_le_of_lt (by simpa using hcoord) hzNorm

private theorem cube_distance_le {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    {x y : GKEK.Pos d} (hx : x ∈ Q) (hy : y ∈ Q) :
    ‖x - y‖ ≤ Real.sqrt (d : ℝ) * ℓ := by
  have hxQ : ∀ i : Fin d, |x i - c i| < ℓ / 2 := by
    rw [hQ] at hx
    exact hx
  have hyQ : ∀ i : Fin d, |y i - c i| < ℓ / 2 := by
    rw [hQ] at hy
    exact hy
  have hcoord (i : Fin d) : |x i - y i| < ℓ := by
    have hcy : |c i - y i| = |y i - c i| := by
      rw [show c i - y i = -(y i - c i) by ring, abs_neg]
    calc
      |x i - y i| = |(x i - c i) + (c i - y i)| := by congr 1; ring
      _ ≤ |x i - c i| + |c i - y i| := abs_add_le _ _
      _ < ℓ / 2 + ℓ / 2 := add_lt_add (hxQ i) (by rw [hcy]; exact hyQ i)
      _ = ℓ := by ring
  have hsum :
      (∑ i : Fin d, ‖(x - y) i‖ ^ 2) ≤ (d : ℝ) * ℓ ^ 2 := by
    calc
      (∑ i : Fin d, ‖(x - y) i‖ ^ 2) ≤ ∑ i : Fin d, ℓ ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Real.norm_eq_abs]
        have habs : |(x - y) i| ≤ ℓ := by simpa using (le_of_lt (hcoord i))
        have hfac : 0 ≤ (ℓ - |(x - y) i|) * (ℓ + |(x - y) i|) :=
          mul_nonneg (sub_nonneg.mpr (by simpa using habs))
            (add_nonneg hℓ.le (abs_nonneg _))
        nlinarith [hfac, sq_abs ((x - y) i)]
      _ = (d : ℝ) * ℓ ^ 2 := by simp
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · calc
      (∑ i : Fin d, ‖(x - y) i‖ ^ 2) ≤ (d : ℝ) * ℓ ^ 2 := hsum
      _ = (Real.sqrt (d : ℝ) * ℓ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]

private theorem bog_profile_sup_bounds {d : ℕ} (omegaProfile : GKEK.Pos d → ℝ)
    (hω_smooth : ContDiff ℝ ∞ omegaProfile)
    (hω_compact : HasCompactSupport omegaProfile) :
    0 ≤ sSup (Set.range fun x => ‖omegaProfile x‖) ∧
      ∀ x, ‖omegaProfile x‖ ≤ sSup (Set.range fun x => ‖omegaProfile x‖) := by
  let M : ℝ := sSup (Set.range fun x => ‖omegaProfile x‖)
  have hne : (Set.range fun x => ‖omegaProfile x‖).Nonempty :=
    ⟨‖omegaProfile 0‖, Set.mem_range_self 0⟩
  have hbdd : BddAbove (Set.range fun x => ‖omegaProfile x‖) := by
    have hc : IsCompact (Set.range fun x => ‖omegaProfile x‖) :=
      hω_compact.norm.isCompact_range hω_smooth.continuous.norm
    exact hc.bddAbove
  constructor
  · dsimp [M]
    calc
      0 ≤ ‖omegaProfile 0‖ := norm_nonneg _
      _ ≤ sSup (Set.range fun x => ‖omegaProfile x‖) :=
        le_csSup hbdd (Set.mem_range_self 0)
  · intro x
    dsimp [M]
    exact le_csSup hbdd (Set.mem_range_self x)

private theorem bog_kernel_time_distance_le {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    (omegaProfile : GKEK.Pos d → ℝ)
    (hω_support : tsupport omegaProfile ⊆ Metric.ball c (ℓ / 2))
    {y x : GKEK.Pos d} (hy : y ∈ Q) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hω : omegaProfile (y + t⁻¹ • (x - y)) ≠ 0) :
    ‖x - y‖ ≤ t * (Real.sqrt (d : ℝ) * ℓ) := by
  let z : GKEK.Pos d := y + t⁻¹ • (x - y)
  have hz : z ∈ tsupport omegaProfile :=
    subset_tsupport omegaProfile (Function.mem_support.2 hω)
  have hzQ : z ∈ Q := bog_profile_support_subset_cube c ℓ Q hQ omegaProfile hω_support hz
  have htcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  have hsegment : (1 - t) • y + t • z = x := by
    calc
      (1 - t) • y + t • z = ((1 - t) + t) • y + (t * t⁻¹) • (x - y) := by
        dsimp [z]
        module
      _ = y + (x - y) := by
        rw [show (1 - t) + t = 1 by ring, mul_inv_cancel₀ ht.1.ne']
        simp
      _ = x := by abel
  have hxy : x - y = t • (z - y) := by
    rw [← hsegment]
    module
  have hdist := cube_distance_le c ℓ hℓ Q hQ hzQ hy
  calc
    ‖x - y‖ = ‖t • (z - y)‖ := congrArg norm hxy
    _ = t * ‖z - y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
    _ ≤ t * (Real.sqrt (d : ℝ) * ℓ) := mul_le_mul_of_nonneg_left hdist ht.1.le

private theorem bog_kernel_integrand_norm_le {d : ℕ} (omegaProfile : GKEK.Pos d → ℝ)
    (hω_smooth : ContDiff ℝ ∞ omegaProfile)
    (hω_compact : HasCompactSupport omegaProfile)
    {y x : GKEK.Pos d} {t : ℝ} (ht : 0 < t) :
    ‖(omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
      (t⁻¹ • (x - y))‖ ≤
      sSup (Set.range fun z => ‖omegaProfile z‖) * ‖x - y‖ * t ^ (-((d : ℝ) + 1)) := by
  let r := ‖x - y‖
  let M := sSup (Set.range fun z => ‖omegaProfile z‖)
  have hMsup := bog_profile_sup_bounds omegaProfile hω_smooth hω_compact
  have hMbound (z : GKEK.Pos d) : ‖omegaProfile z‖ ≤ M := by
    simpa [M] using hMsup.2 z
  have htpos : 0 < t := ht
  have htd : 0 < t ^ (-(d : ℝ)) := Real.rpow_pos_of_pos htpos _
  have hti : 0 < t⁻¹ := inv_pos.mpr htpos
  have hterm_nonneg : 0 ≤ t ^ (-(d : ℝ)) := htd.le
  have hnorm :
      ‖(omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
        (t⁻¹ • (x - y))‖ =
      ‖omegaProfile (y + t⁻¹ • (x - y))‖ * t ^ (-(d : ℝ)) * (r / t) := by
    calc
      ‖(omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x - y))‖ =
        |omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))| *
          (t⁻¹ * ‖x - y‖) := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos hti]
      _ = ‖omegaProfile (y + t⁻¹ • (x - y))‖ * t ^ (-(d : ℝ)) * (r / t) := by
        rw [abs_mul, abs_of_nonneg hterm_nonneg, Real.norm_eq_abs]
        dsimp [r]
        rw [div_eq_mul_inv]
        ring
  have hpower : t ^ (-(d : ℝ)) * (r / t) = r * t ^ (-((d : ℝ) + 1)) := by
    rw [show r / t = r * t ^ (-1 : ℝ) by rw [div_eq_mul_inv, Real.rpow_neg_one]]
    calc
      t ^ (-(d : ℝ)) * (r * t ^ (-1 : ℝ)) =
          r * (t ^ (-(d : ℝ)) * t ^ (-1 : ℝ)) := by ring
      _ = r * t ^ (-(d : ℝ) + (-1 : ℝ)) := by rw [← Real.rpow_add htpos]
      _ = r * t ^ (-((d : ℝ) + 1)) := by congr 2; ring
  calc
    ‖(omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
        (t⁻¹ • (x - y))‖ =
      ‖omegaProfile (y + t⁻¹ • (x - y))‖ * t ^ (-(d : ℝ)) * (r / t) := hnorm
    _ ≤ M * (t ^ (-(d : ℝ)) * (r / t)) := by
      calc
        ‖omegaProfile (y + t⁻¹ • (x - y))‖ * t ^ (-(d : ℝ)) * (r / t) ≤
            M * t ^ (-(d : ℝ)) * (r / t) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hMbound _) hterm_nonneg)
            (div_nonneg (norm_nonneg _) htpos.le)
        _ = M * (t ^ (-(d : ℝ)) * (r / t)) := by ring
    _ = M * r * t ^ (-((d : ℝ) + 1)) := by rw [hpower]; ring

private theorem bog_kernel_time_integral_bound_nonzero {d : ℕ} (hd : 0 < d)
    (c : GKEK.Pos d) (ℓ : ℝ) (hℓ : 0 < ℓ) (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    (omegaProfile : GKEK.Pos d → ℝ)
    (hω_smooth : ContDiff ℝ ∞ omegaProfile)
    (hω_compact : HasCompactSupport omegaProfile)
    (hω_support : tsupport omegaProfile ⊆ Metric.ball c (ℓ / 2))
    {y x : GKEK.Pos d} (hy : y ∈ Q) {s : ℝ} (hs1 : s ≤ 1)
    (hr : 0 < ‖x - y‖) :
    ∫ t in Set.Ioo (0 : ℝ) s,
      ‖(omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
        (t⁻¹ • (x - y))‖ ∂volume ≤
      (Real.sqrt (d : ℝ) * ℓ) ^ d / d *
        sSup (Set.range fun z => ‖omegaProfile z‖) * ‖x - y‖ ^ (1 - (d : ℝ)) := by
  let D : ℝ := Real.sqrt (d : ℝ) * ℓ
  let r : ℝ := ‖x - y‖
  let M : ℝ := sSup (Set.range fun z => ‖omegaProfile z‖)
  let a : ℝ := r / D
  let p : ℝ := -((d : ℝ) + 1)
  let C : ℝ := M * r
  let V : ℝ → GKEK.Pos d := fun t =>
    (omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) • (t⁻¹ • (x - y))
  let F : ℝ → ℝ := fun t => ‖V t‖
  have hD : 0 < D := by
    dsimp [D]
    exact mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hd)) hℓ
  have hrpos : 0 < r := by simpa [r] using hr
  have hMdata := bog_profile_sup_bounds omegaProfile hω_smooth hω_compact
  have hM : 0 ≤ M := by simpa [M] using hMdata.1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have ha : 0 < a := by dsimp [a]; exact div_pos hrpos hD
  have hp : p < -1 := by
    dsimp [p]
    have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hd)
    linarith
  have hpowIoi : IntegrableOn (fun t : ℝ => t ^ p) (Set.Ioi a) volume :=
    integrableOn_Ioi_rpow_of_lt hp ha
  have hpowIci : IntegrableOn (fun t : ℝ => t ^ p) (Set.Ici a) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi (b := a) (f := fun t : ℝ => t ^ p)).2 hpowIoi
  let g : ℝ → ℝ := (Set.Ici a).indicator (fun t => C * t ^ p)
  have hg : Integrable g volume := by
    have hscaled : IntegrableOn (fun t : ℝ => C * t ^ p) (Set.Ici a) volume := by
      change Integrable (fun t : ℝ => C * t ^ p) (volume.restrict (Set.Ici a))
      exact hpowIci.integrable.const_mul C
    exact (integrable_indicator_iff measurableSet_Ici).2 hscaled
  have hgnonneg : ∀ᵐ t ∂volume, 0 ≤ g t := by
    filter_upwards with t
    by_cases ht : a ≤ t
    · simp [g, ht]
      exact mul_nonneg hC (Real.rpow_nonneg (le_trans ha.le ht) _)
    · simp [g, not_le.mp ht]
  have hFle : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) s)), F t ≤ g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    by_cases hta : a ≤ t
    · have hpoint := bog_kernel_integrand_norm_le omegaProfile hω_smooth hω_compact
        (y := y) (x := x)
        (lt_of_lt_of_le ha hta)
      have hgval : g t = M * ‖x - y‖ * t ^ (-((d : ℝ) + 1)) := by
        simp [g, a, r, D, M, p, C, hta]
      calc
        F t = ‖(omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
            (t⁻¹ • (x - y))‖ := rfl
        _ ≤ M * ‖x - y‖ * t ^ (-((d : ℝ) + 1)) := hpoint
        _ = g t := hgval.symm
    · have hω : omegaProfile (y + t⁻¹ • (x - y)) = 0 := by
        by_contra hω
        have ht1 : t < 1 := lt_of_lt_of_le ht.2 hs1
        have htt : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, ht1⟩
        have htime := bog_kernel_time_distance_le c ℓ hℓ Q hQ omegaProfile
          hω_support hy htt hω
        have hta' : a ≤ t := by
          apply (div_le_iff₀ hD).2
          simpa [a, r, D] using htime
        exact hta hta'
      simp [F, V, g, not_le.mp hta, hω]
  have hFmeas : AEStronglyMeasurable F (volume.restrict (Set.Ioo (0 : ℝ) s)) := by
    apply Measurable.aestronglyMeasurable
    have hωmeas : Measurable omegaProfile := hω_smooth.continuous.measurable
    dsimp [F, V]
    fun_prop
  have hFnormle : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) s)), ‖F t‖ ≤ g t := by
    filter_upwards [hFle] with t hle
    simpa [F, Real.norm_eq_abs] using hle
  have hFint : Integrable F (volume.restrict (Set.Ioo (0 : ℝ) s)) :=
    (hg.mono_measure Measure.restrict_le_self).mono' hFmeas hFnormle
  have hmono1 :
      ∫ t in Set.Ioo (0 : ℝ) s,
        ‖(omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x - y))‖ ∂volume ≤ ∫ t in Set.Ioo (0 : ℝ) s, g t ∂volume := by
    exact integral_mono_ae hFint (hg.mono_measure Measure.restrict_le_self) hFle
  have hmono2 : ∫ t in Set.Ioo (0 : ℝ) s, g t ∂volume ≤ ∫ t, g t ∂volume :=
    integral_mono_measure Measure.restrict_le_self hgnonneg hg
  have hgint : ∫ t, g t ∂volume = C * ∫ t in Set.Ioi a, t ^ p ∂volume := by
    calc
      ∫ t, g t ∂volume = ∫ t in Set.Ici a, C * t ^ p ∂volume := by
        change (∫ t, (Set.Ici a).indicator (fun t => C * t ^ p) t ∂volume) = _
        rw [integral_indicator measurableSet_Ici]
      _ = C * ∫ t in Set.Ici a, t ^ p ∂volume := integral_const_mul C _
      _ = C * ∫ t in Set.Ioi a, t ^ p ∂volume := by rw [integral_Ici_eq_integral_Ioi]
  have hEval : ∫ t in Set.Ioi a, t ^ p ∂volume = a ^ (-(d : ℝ)) / d := by
    rw [integral_Ioi_rpow_of_lt hp ha]
    simp [p]
  have hcalc : C * (a ^ (-(d : ℝ)) / d) =
      D ^ d / d * M * r ^ (1 - (d : ℝ)) := by
    dsimp [C, a]
    rw [Real.div_rpow hrpos.le hD.le, Real.rpow_neg hrpos.le, Real.rpow_neg hD.le,
      Real.rpow_natCast]
    rw [show (1 : ℝ) - (d : ℝ) = 1 + (-(d : ℝ)) by ring,
      Real.rpow_add hrpos, Real.rpow_one, Real.rpow_neg hrpos.le, Real.rpow_natCast]
    have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
    field_simp
    rw [Real.rpow_natCast]
  calc
    ∫ t in Set.Ioo (0 : ℝ) s,
        ‖(omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x - y))‖ ∂volume ≤ ∫ t in Set.Ioo (0 : ℝ) s, g t ∂volume := hmono1
    _ ≤ ∫ t, g t ∂volume := hmono2
    _ = C * ∫ t in Set.Ioi a, t ^ p ∂volume := hgint
    _ = C * (a ^ (-(d : ℝ)) / d) := by rw [hEval]
    _ = D ^ d / d * M * r ^ (1 - (d : ℝ)) := hcalc

private theorem bog_kernel_time_integral_bound {d : ℕ} (hd : 0 < d)
    (c : GKEK.Pos d) (ℓ : ℝ) (hℓ : 0 < ℓ) (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    (omegaProfile : GKEK.Pos d → ℝ)
    (hω_smooth : ContDiff ℝ ∞ omegaProfile)
    (hω_compact : HasCompactSupport omegaProfile)
    (hω_support : tsupport omegaProfile ⊆ Metric.ball c (ℓ / 2))
    {y x : GKEK.Pos d} (hy : y ∈ Q) {s : ℝ} (hs1 : s ≤ 1) :
    ∫ t in Set.Ioo (0 : ℝ) s,
      ‖(omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
        (t⁻¹ • (x - y))‖ ∂volume ≤
      (if 0 < ‖x - y‖ ∧ ‖x - y‖ ≤ s * (Real.sqrt (d : ℝ) * ℓ) then
        (Real.sqrt (d : ℝ) * ℓ) ^ d / d *
          sSup (Set.range fun z => ‖omegaProfile z‖) * ‖x - y‖ ^ (1 - (d : ℝ))
        else 0) := by
  let D : ℝ := Real.sqrt (d : ℝ) * ℓ
  let r : ℝ := ‖x - y‖
  let M : ℝ := sSup (Set.range fun z => ‖omegaProfile z‖)
  by_cases hr0 : r = 0
  · have hxy : x = y := by
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      simpa [r] using hr0
    have hzero : ∫ t in Set.Ioo (0 : ℝ) s,
        ‖(omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x - y))‖ ∂volume = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro t ht
      simp [hxy]
    have hcond : ¬ (0 < ‖x - y‖ ∧ ‖x - y‖ ≤ s * (Real.sqrt (d : ℝ) * ℓ)) := by
      simp [hxy]
    simpa only [ite_eq_right hcond] using hzero.le
  · have hrpos : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0)
    by_cases hrD : r ≤ s * D
    · have htail := bog_kernel_time_integral_bound_nonzero hd c ℓ hℓ Q hQ
        omegaProfile hω_smooth hω_compact hω_support hy hs1 (by simpa [r] using hrpos)
      simpa [D, r, M, hrpos, hrD] using htail
    · have hzero : ∫ t in Set.Ioo (0 : ℝ) s,
        ‖(omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x - y))‖ ∂volume = 0 := by
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro t ht
        by_cases hω : omegaProfile (y + t⁻¹ • (x - y)) = 0
        · simp [hω]
        · have ht1 : t < 1 := lt_of_lt_of_le ht.2 hs1
          have htt : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, ht1⟩
          have htime := bog_kernel_time_distance_le c ℓ hℓ Q hQ omegaProfile
            hω_support hy htt hω
          have hDpos : 0 < D := by
            dsimp [D]
            exact mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hd)) hℓ
          have hlt : t * D < s * D := mul_lt_mul_of_pos_right ht.2 hDpos
          have htime' : r ≤ t * D := by simpa [r, D] using htime
          exact (hrD (le_of_lt (lt_of_le_of_lt htime' hlt))).elim
      have hfalse : ¬ (0 < ‖x - y‖ ∧ ‖x - y‖ ≤ s * (Real.sqrt (d : ℝ) * ℓ)) := by
        intro h
        exact hrD (by simpa [r] using h.2)
      simpa only [ite_eq_right hfalse] using hzero.le

/-- (the kernel bounds step in the proof of the Bogovskii right inverse on a cube.) The full and
truncated time integrals of the kernel integrand satisfy the stated radial majorants. -/
theorem bc_bog_kernel_bounds_time_integrals {d : ℕ} (hd : 0 < d)
    (c : GKEK.Pos d) (ℓ ε : ℝ) (hℓ : 0 < ℓ) (hε_one : ε ≤ 1)
    (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    (omegaProfile : GKEK.Pos d → ℝ)
    (hω_smooth : ContDiff ℝ ∞ omegaProfile)
    (hω_compact : HasCompactSupport omegaProfile)
    (hω_support : tsupport omegaProfile ⊆ Metric.ball c (ℓ / 2)) :
    (∀ y ∈ Q, ∀ x,
      ∫ t in Set.Ioo (0 : ℝ) 1,
        ‖(omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x - y))‖ ∂volume ≤
        (if 0 < ‖x - y‖ ∧ ‖x - y‖ ≤ Real.sqrt (d : ℝ) * ℓ then
          (Real.sqrt (d : ℝ) * ℓ) ^ d / d *
            sSup (Set.range fun z => ‖omegaProfile z‖) * ‖x - y‖ ^ (1 - (d : ℝ))
          else 0)) ∧
    (∀ y ∈ Q, ∀ x,
      ∫ t in Set.Ioo (0 : ℝ) ε,
        ‖(omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x - y))‖ ∂volume ≤
        (if 0 < ‖x - y‖ ∧ ‖x - y‖ ≤ ε * (Real.sqrt (d : ℝ) * ℓ) then
          (Real.sqrt (d : ℝ) * ℓ) ^ d / d *
            sSup (Set.range fun z => ‖omegaProfile z‖) * ‖x - y‖ ^ (1 - (d : ℝ))
          else 0)) := by
  constructor
  · intro y hy x
    have h := bog_kernel_time_integral_bound hd c ℓ hℓ Q hQ omegaProfile
      hω_smooth hω_compact hω_support (y := y) (x := x) hy (s := 1) le_rfl
    simpa using h
  · intro y hy x
    have h := bog_kernel_time_integral_bound hd c ℓ hℓ Q hQ omegaProfile
      hω_smooth hω_compact hω_support (y := y) (x := x) hy (s := ε) hε_one
    simpa using h

/-- (the kernel bounds step in the proof of the Bogovskii right inverse on a cube.) The off-diagonal
kernel is bounded by its weak singular majorant. -/
theorem bc_bog_kernel_pointwise_bound {d : ℕ} (hd : 0 < d)
    (c : GKEK.Pos d) (ℓ : ℝ) (hℓ : 0 < ℓ) (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    (omegaProfile : GKEK.Pos d → ℝ)
    (hω_smooth : ContDiff ℝ ∞ omegaProfile)
    (hω_compact : HasCompactSupport omegaProfile)
    (hω_support : tsupport omegaProfile ⊆ Metric.ball c (ℓ / 2))
    {y : GKEK.Pos d} (hy : y ∈ Q) {x : GKEK.Pos d} (hxy : x ≠ y) :
    ‖bogovskiiKernel omegaProfile hω_smooth hω_compact x y‖ ≤
      (Real.sqrt (d : ℝ) * ℓ) ^ d / d *
        sSup (Set.range fun z => ‖omegaProfile z‖) * ‖x - y‖ ^ (1 - (d : ℝ)) := by
  let D : ℝ := Real.sqrt (d : ℝ) * ℓ
  let r : ℝ := ‖x - y‖
  let M : ℝ := sSup (Set.range fun z => ‖omegaProfile z‖)
  have hrpos : 0 < r := by
    dsimp [r]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have htime := bog_kernel_time_integral_bound hd c ℓ hℓ Q hQ omegaProfile
    hω_smooth hω_compact hω_support (y := y) (x := x) hy (s := 1) le_rfl
  have hnorm :
      ‖bogovskiiKernel omegaProfile hω_smooth hω_compact x y‖ ≤
        ∫ t in Set.Ioo (0 : ℝ) 1,
          ‖(omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
            (t⁻¹ • (x - y))‖ ∂volume := by
    simp [bogovskiiKernel, hxy]
    exact norm_integral_le_integral_norm _
  by_cases hrD : r ≤ D
  · calc
      ‖bogovskiiKernel omegaProfile hω_smooth hω_compact x y‖ ≤
          ∫ t in Set.Ioo (0 : ℝ) 1,
            ‖(omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
              (t⁻¹ • (x - y))‖ ∂volume := hnorm
      _ ≤ D ^ d / d * M * r ^ (1 - (d : ℝ)) := by
        simpa [D, r, M, hrpos, hrD] using htime
  · have hzero :
        ∫ t in Set.Ioo (0 : ℝ) 1,
          ‖(omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
            (t⁻¹ • (x - y))‖ ∂volume = 0 := by
      have hle : ∫ t in Set.Ioo (0 : ℝ) 1,
          ‖(omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
            (t⁻¹ • (x - y))‖ ∂volume ≤ 0 := by
        simpa [D, r, hrpos, hrD] using htime
      apply le_antisymm hle
      exact integral_nonneg_of_ae (Eventually.of_forall fun _ => norm_nonneg _)
    have hnormzero : ‖bogovskiiKernel omegaProfile hω_smooth hω_compact x y‖ = 0 :=
      le_antisymm (hnorm.trans_eq hzero) (norm_nonneg _)
    have hkernelzero := norm_eq_zero.mp hnormzero
    simp only [hkernelzero]
    have hMnonneg := (bog_profile_sup_bounds omegaProfile hω_smooth hω_compact).1
    simp only [norm_zero]
    positivity

private theorem bog_kernel_joint_stronglyMeasurable {d : ℕ}
    (omegaProfile : GKEK.Pos d → ℝ)
    (hω_smooth : ContDiff ℝ ∞ omegaProfile)
    (hω_compact : HasCompactSupport omegaProfile) :
    StronglyMeasurable
      (fun p : GKEK.Pos d × GKEK.Pos d =>
        bogovskiiKernel omegaProfile hω_smooth hω_compact p.1 p.2) := by
  let I : Set ℝ := Set.Ioo (0 : ℝ) 1
  have hωmeas : Measurable omegaProfile := hω_smooth.continuous.measurable
  have harg : Measurable (fun q : (GKEK.Pos d × GKEK.Pos d) × ℝ =>
      q.1.2 + q.2⁻¹ • (q.1.1 - q.1.2)) := by fun_prop
  have hvec : Measurable (fun q : (GKEK.Pos d × GKEK.Pos d) × ℝ =>
      q.2⁻¹ • (q.1.1 - q.1.2)) := by fun_prop
  have hprof : Measurable (fun q : (GKEK.Pos d × GKEK.Pos d) × ℝ =>
      omegaProfile (q.1.2 + q.2⁻¹ • (q.1.1 - q.1.2))) := hωmeas.comp harg
  have hscalar : Measurable (fun q : (GKEK.Pos d × GKEK.Pos d) × ℝ =>
      omegaProfile (q.1.2 + q.2⁻¹ • (q.1.1 - q.1.2)) * q.2 ^ (-(d : ℝ))) := by
    exact hprof.mul (by fun_prop)
  have hintegrand : StronglyMeasurable
      (fun q : (GKEK.Pos d × GKEK.Pos d) × ℝ =>
        (omegaProfile (q.1.2 + q.2⁻¹ • (q.1.1 - q.1.2)) *
          q.2 ^ (-(d : ℝ))) • (q.2⁻¹ • (q.1.1 - q.1.2)))
      := by
    exact hscalar.stronglyMeasurable.smul hvec.stronglyMeasurable
  have htime : StronglyMeasurable
      (fun p : GKEK.Pos d × GKEK.Pos d =>
        ∫ t in I, (omegaProfile (p.2 + t⁻¹ • (p.1 - p.2)) *
          t ^ (-(d : ℝ))) • (t⁻¹ • (p.1 - p.2)) ∂volume) :=
    hintegrand.integral_prod_right'
  have hdiag : MeasurableSet {p : GKEK.Pos d × GKEK.Pos d | p.1 = p.2} :=
    isClosed_diagonal.measurableSet
  have hkernel : StronglyMeasurable
      (fun p : GKEK.Pos d × GKEK.Pos d =>
        if p.1 = p.2 then 0 else
          ∫ t in I, (omegaProfile (p.2 + t⁻¹ • (p.1 - p.2)) *
            t ^ (-(d : ℝ))) • (t⁻¹ • (p.1 - p.2)) ∂volume) :=
    StronglyMeasurable.ite hdiag stronglyMeasurable_const htime
  simpa [bogovskiiKernel, I] using hkernel

private theorem bog_interval_kernel_joint_stronglyMeasurable {d : ℕ}
    (omegaProfile : GKEK.Pos d → ℝ) (hω_smooth : ContDiff ℝ ∞ omegaProfile)
    (J : Set ℝ) :
    StronglyMeasurable (fun p : GKEK.Pos d × GKEK.Pos d =>
      if p.1 = p.2 then 0 else
        ∫ t in J, (omegaProfile (p.2 + t⁻¹ • (p.1 - p.2)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (p.1 - p.2)) ∂volume) := by
  have hωmeas : Measurable omegaProfile := hω_smooth.continuous.measurable
  have harg : Measurable (fun q : (GKEK.Pos d × GKEK.Pos d) × ℝ =>
      q.1.2 + q.2⁻¹ • (q.1.1 - q.1.2)) := by fun_prop
  have hvec : Measurable (fun q : (GKEK.Pos d × GKEK.Pos d) × ℝ =>
      q.2⁻¹ • (q.1.1 - q.1.2)) := by fun_prop
  have hprof : Measurable (fun q : (GKEK.Pos d × GKEK.Pos d) × ℝ =>
      omegaProfile (q.1.2 + q.2⁻¹ • (q.1.1 - q.1.2))) := hωmeas.comp harg
  have hscalar : Measurable (fun q : (GKEK.Pos d × GKEK.Pos d) × ℝ =>
      omegaProfile (q.1.2 + q.2⁻¹ • (q.1.1 - q.1.2)) * q.2 ^ (-(d : ℝ))) :=
    hprof.mul (by fun_prop)
  have hintegrand : StronglyMeasurable
      (fun q : (GKEK.Pos d × GKEK.Pos d) × ℝ =>
        (omegaProfile (q.1.2 + q.2⁻¹ • (q.1.1 - q.1.2)) *
          q.2 ^ (-(d : ℝ))) • (q.2⁻¹ • (q.1.1 - q.1.2))) :=
    hscalar.stronglyMeasurable.smul hvec.stronglyMeasurable
  have htime : StronglyMeasurable (fun p : GKEK.Pos d × GKEK.Pos d =>
      ∫ t in J, (omegaProfile (p.2 + t⁻¹ • (p.1 - p.2)) *
        t ^ (-(d : ℝ))) • (t⁻¹ • (p.1 - p.2)) ∂volume) :=
    hintegrand.integral_prod_right'
  have hdiag : MeasurableSet {p : GKEK.Pos d × GKEK.Pos d | p.1 = p.2} :=
    isClosed_diagonal.measurableSet
  exact StronglyMeasurable.ite hdiag stronglyMeasurable_const htime

set_option linter.style.haveILetI false in
private theorem bog_field_memLp_two_bound {d : ℕ} (Q : Set (GKEK.Pos d))
    (hQmeas : MeasurableSet Q) (hQfinite : volume Q < ⊤)
    (f : GKEK.Pos d → ℝ) (hf : MemLp f 2 (volume.restrict Q))
    (K : GKEK.Pos d → GKEK.Pos d → GKEK.Pos d)
    (hKsm : AEStronglyMeasurable (fun p : GKEK.Pos d × GKEK.Pos d => K p.1 p.2)
      (volume.prod (volume.restrict Q)))
    (k : GKEK.Pos d → ℝ) (hk : Integrable k volume) (hknn : ∀ y, 0 ≤ k y)
    (hKbound : ∀ x y, y ∈ Q → ‖K x y‖ ≤ k (x-y)) :
    MemLp (fun x => ∫ y in Q, f y • K x y ∂volume) 2 volume ∧
    eLpNorm (fun x => ∫ y in Q, f y • K x y ∂volume) 2 volume ≤
      eLpNorm k 1 volume * eLpNorm f 2 (volume.restrict Q) ∧
    (∀ᵐ x ∂volume, ‖∫ y in Q, f y • K x y ∂volume‖ ≤
      ∫ y, Q.indicator (fun y => ‖f y‖) y * k (x-y) ∂volume) ∧
    MemLp (fun x => ∫ y, Q.indicator (fun y => ‖f y‖) y * k (x-y) ∂volume) 2 volume ∧
    (∀ᵐ x ∂volume, Integrable (fun y => f y • K x y) (volume.restrict Q)) := by
  letI instBogKernelBoundsFiniteQ : IsFiniteMeasure (volume.restrict Q) := by
    refine ⟨?_⟩
    simpa [Measure.restrict_apply_univ] using hQfinite
  let g : GKEK.Pos d → ℝ := Q.indicator (fun y => ‖f y‖)
  have hfint : Integrable f (volume.restrict Q) := hf.integrable (by norm_num)
  have habs : Integrable (fun y => ‖f y‖) (volume.restrict Q) := hfint.norm
  have hgint : Integrable g volume := (integrable_indicator_iff hQmeas).2 habs
  have hgmem : MemLp g 2 volume :=
    (memLp_indicator_iff_restrict hQmeas.nullMeasurableSet).2 hf.norm
  have hgnn : ∀ y, 0 ≤ g y := fun y => by
    by_cases hy : y ∈ Q
    · simp [g, hy]
    · simp [g, hy]
  have hmaj : Integrable
      (fun p : GKEK.Pos d × GKEK.Pos d => ‖f p.2‖ * k (p.1-p.2))
      (volume.prod (volume.restrict Q)) := by
    have h := habs.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hk
    simpa [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using h
  have hFsm : AEStronglyMeasurable
      (fun p : GKEK.Pos d × GKEK.Pos d => f p.2 • K p.1 p.2)
      (volume.prod (volume.restrict Q)) := hf.aestronglyMeasurable.comp_snd |>.smul hKsm
  have hQpair : ∀ᵐ p : GKEK.Pos d × GKEK.Pos d
      ∂(volume.prod (volume.restrict Q)), p.2 ∈ Q := by
    have hs : MeasurableSet {p : GKEK.Pos d × GKEK.Pos d | p.2 ∈ Q} :=
      hQmeas.preimage measurable_snd
    apply (MeasureTheory.Measure.ae_prod_mem_iff_ae_ae_mem hs).2
    filter_upwards with y
    exact ae_restrict_mem hQmeas
  have hboundAE : ∀ᵐ p : GKEK.Pos d × GKEK.Pos d
      ∂(volume.prod (volume.restrict Q)),
      ‖f p.2 • K p.1 p.2‖ ≤ ‖f p.2‖ * k (p.1-p.2) := by
    filter_upwards [hQpair] with p hp
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hKbound p.1 p.2 hp) (norm_nonneg _)
  have hFint : Integrable
      (fun p : GKEK.Pos d × GKEK.Pos d => f p.2 • K p.1 p.2)
      (volume.prod (volume.restrict Q)) := hmaj.mono' hFsm hboundAE
  let U : GKEK.Pos d → GKEK.Pos d := fun x => ∫ y in Q, f y • K x y ∂volume
  let H : GKEK.Pos d → ℝ := fun x => ∫ y, g y * k (x-y) ∂volume
  have hUsm : AEStronglyMeasurable U volume := by
    have h := hFint.aestronglyMeasurable.integral_prod_right'
    simpa [U] using h
  have hFsec : ∀ᵐ x ∂volume, Integrable (fun y => f y • K x y)
      (volume.restrict Q) := by
    simpa using hFint.prod_right_ae
  have hMsec : ∀ᵐ x ∂volume, Integrable (fun y => g y * k (x-y))
      (volume.restrict Q) := by
    filter_upwards [hmaj.prod_right_ae] with x hx
    apply hx.congr
    filter_upwards [ae_restrict_mem hQmeas] with y hy
    simp [g, hy]
  have hHpair : ∀ᵐ x ∂volume, ‖U x‖ ≤ H x := by
    filter_upwards [hFsec, hMsec] with x hFx hMx
    calc
      ‖U x‖ ≤ ∫ y in Q, ‖f y • K x y‖ ∂volume := norm_integral_le_integral_norm _
      _ ≤ ∫ y in Q, g y * k (x-y) ∂volume := by
        apply setIntegral_mono_ae_restrict hFx.norm hMx
        filter_upwards [ae_restrict_mem hQmeas] with y hy
        rw [norm_smul]
        simpa [g, hy] using
          mul_le_mul_of_nonneg_left (hKbound x y hy) (norm_nonneg (f y))
      _ = H x := by
        dsimp [H]
        rw [← integral_indicator hQmeas]
        apply integral_congr_ae
        filter_upwards with y
        by_cases hy : y ∈ Q <;> simp [g, hy]
  have hH := scalar_convolution_memLp_two_bound g k hgmem hgint hgnn hk hknn
  have hUbound : eLpNorm U 2 volume ≤ eLpNorm k 1 volume * eLpNorm f 2
      (volume.restrict Q) := by
    calc
      eLpNorm U 2 volume ≤ eLpNorm H 2 volume := eLpNorm_mono_ae_real hUsm hHpair
      _ ≤ ENNReal.ofReal (∫ y, k y ∂volume) * eLpNorm g 2 volume := hH.2
      _ = eLpNorm k 1 volume * eLpNorm f 2 (volume.restrict Q) := by
        have hkmass : eLpNorm k 1 volume = ENNReal.ofReal (∫ y, k y ∂volume) := by
          rw [eLpNorm_one_eq_lintegral_eNorm hk.aestronglyMeasurable]
          have hlin : (∫⁻ y, ‖k y‖ₑ ∂volume) =
              ENNReal.ofReal (∫ y, k y ∂volume) := by
            calc
              _ = ∫⁻ y, ENNReal.ofReal (k y) ∂volume := by
                apply lintegral_congr
                intro y
                rw [← ofReal_norm]
                simp [Real.norm_eq_abs, abs_of_nonneg (hknn y)]
              _ = _ := (ofReal_integral_eq_lintegral_ofReal hk
                (Eventually.of_forall hknn)).symm
          exact hlin
        rw [hkmass, eLpNorm_indicator_eq_eLpNorm_restrict hQmeas.nullMeasurableSet]
        rw [eLpNorm_norm f hf.aestronglyMeasurable]
  have hUmem : MemLp U 2 volume := by
    rw [memLp_iff]
    exact lt_of_le_of_lt hUbound (ENNReal.mul_lt_top
      (memLp_one_iff_integrable.mpr hk) hf)
  exact ⟨by simpa [U] using hUmem,
    ⟨by simpa [U] using hUbound,
      ⟨by simpa [U, H, g] using hHpair,
        ⟨by simpa [g] using hH.1, by simpa [U] using hFsec⟩⟩⟩⟩

private theorem bog_kernel_time_integrand_integrable {d : ℕ} (hd : 0 < d)
    (c : GKEK.Pos d) (ℓ : ℝ) (hℓ : 0 < ℓ) (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    (omegaProfile : GKEK.Pos d → ℝ) (hω_smooth : ContDiff ℝ ∞ omegaProfile)
    (hω_compact : HasCompactSupport omegaProfile)
    (hω_support : tsupport omegaProfile ⊆ Metric.ball c (ℓ / 2))
    {y x : GKEK.Pos d} (hy : y ∈ Q) (hxy : x ≠ y)
    {s : ℝ} (hs1 : s ≤ 1) :
    Integrable (fun t : ℝ =>
      (omegaProfile (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
        (t⁻¹ • (x-y))) (volume.restrict (Set.Ioo 0 s)) := by
  let D : ℝ := Real.sqrt (d : ℝ) * ℓ
  let r : ℝ := ‖x-y‖
  let a : ℝ := r / D
  let p : ℝ := -((d : ℝ) + 1)
  let M : ℝ := sSup (Set.range fun z => ‖omegaProfile z‖)
  let g : ℝ → ℝ := (Set.Ici a).indicator (fun t => (M*r) * t ^ p)
  have hD : 0 < D := by
    dsimp [D]
    exact mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hd)) hℓ
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have ha : 0 < a := div_pos hr hD
  have hp : p < -1 := by
    dsimp [p]
    have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hd)
    linarith
  have hM : 0 ≤ M := (bog_profile_sup_bounds omegaProfile hω_smooth hω_compact).1
  have hg : Integrable g volume := by
    have hi := integrableOn_Ioi_rpow_of_lt hp ha
    have hci : IntegrableOn (fun t : ℝ => t ^ p) (Set.Ici a) :=
      (integrableOn_Ici_iff_integrableOn_Ioi (b := a) (f := fun t : ℝ => t ^ p)).2 hi
    have hscaled : IntegrableOn (fun t : ℝ => (M*r) * t ^ p) (Set.Ici a) :=
      hci.const_mul (M*r)
    exact (integrable_indicator_iff measurableSet_Ici).2 hscaled
  have hnormbound : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 s)),
      ‖(omegaProfile (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
        (t⁻¹ • (x-y))‖ ≤ g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    by_cases hat : a ≤ t
    · have hpt := bog_kernel_integrand_norm_le omegaProfile hω_smooth hω_compact
        (y := y) (x := x) ht.1
      have hgval : g t = M * r * t ^ (-((d : ℝ) + 1)) := by
        simp [g, a, p, hat]
      simpa [hgval, M, r] using hpt
    · have hω : omegaProfile (y + t⁻¹ • (x-y)) = 0 := by
        by_contra hω
        have ht1 : t < 1 := lt_of_lt_of_le ht.2 hs1
        have hdist := bog_kernel_time_distance_le c ℓ hℓ Q hQ omegaProfile
          hω_support hy ⟨ht.1, ht1⟩ hω
        have hat' : a ≤ t := (div_le_iff₀ hD).2 (by simpa [a, r, D] using hdist)
        exact hat hat'
      simp [g, hat, hω]
  have hVsm : AEStronglyMeasurable
      (fun t : ℝ => (omegaProfile (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
        (t⁻¹ • (x-y))) (volume.restrict (Set.Ioo 0 s)) := by
    apply Measurable.aestronglyMeasurable
    have hωm : Measurable omegaProfile := hω_smooth.continuous.measurable
    fun_prop
  exact (hg.mono_measure Measure.restrict_le_self).mono' hVsm hnormbound

private theorem bog_kernel_trunc_split {d : ℕ} (hd : 0 < d)
    (c : GKEK.Pos d) (ℓ : ℝ) (hℓ : 0 < ℓ) (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    (omegaProfile : GKEK.Pos d → ℝ) (hω_smooth : ContDiff ℝ ∞ omegaProfile)
    (hω_compact : HasCompactSupport omegaProfile)
    (hω_support : tsupport omegaProfile ⊆ Metric.ball c (ℓ / 2))
    {y : GKEK.Pos d} (hy : y ∈ Q) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (x : GKEK.Pos d) :
    bogovskiiKernel omegaProfile hω_smooth hω_compact x y -
      (if x = y then 0 else ∫ t in Set.Icc ε 1,
        (omegaProfile (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x-y)) ∂volume) =
      (if x = y then 0 else ∫ t in Set.Ioo 0 ε,
        (omegaProfile (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x-y)) ∂volume) := by
  by_cases hxy : x = y
  · subst x
    simp [bogovskiiKernel]
  · let F : ℝ → GKEK.Pos d := fun t =>
      (omegaProfile (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) • (t⁻¹ • (x-y))
    have hfull : Integrable F (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      bog_kernel_time_integrand_integrable hd c ℓ hℓ Q hQ omegaProfile
        hω_smooth hω_compact hω_support hy hxy (by norm_num)
    have hleftle : volume.restrict (Set.Ioo (0 : ℝ) ε) ≤
        volume.restrict (Set.Ioo (0 : ℝ) 1) :=
      Measure.restrict_mono_set volume (by
        intro t ht
        exact ⟨ht.1, lt_trans ht.2 hε1⟩)
    have hleft : Integrable F (volume.restrict (Set.Ioo (0 : ℝ) ε)) :=
      hfull.mono_measure hleftle
    have hrightle : volume.restrict (Set.Ico ε 1) ≤
        volume.restrict (Set.Ioo (0 : ℝ) 1) :=
      Measure.restrict_mono_set volume (by
        intro t ht
        exact ⟨lt_of_lt_of_le hε ht.1, ht.2⟩)
    have hright : Integrable F (volume.restrict (Set.Ico ε 1)) :=
      hfull.mono_measure hrightle
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) ε) (Set.Ico ε 1) := by
      apply disjoint_left.mpr
      intro t ht₁ ht₂
      exact (not_lt_of_ge ht₂.1) ht₁.2
    have hunion : Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 ε ∪ Set.Ico ε 1 := by
      ext t
      simp only [mem_Ioo, mem_union, mem_Ico]
      constructor
      · intro ht
        by_cases hte : t < ε
        · exact Or.inl ⟨ht.1, hte⟩
        · exact Or.inr ⟨le_of_not_gt hte, ht.2⟩
      · rintro (⟨ht0, htε⟩ | ⟨htε, ht1⟩)
        · exact ⟨ht0, lt_trans htε hε1⟩
        · exact ⟨lt_of_lt_of_le hε htε, ht1⟩
    have hsplit : (∫ t in Set.Ioo (0 : ℝ) 1, F t ∂volume) =
        (∫ t in Set.Ioo 0 ε, F t ∂volume) +
          ∫ t in Set.Icc ε 1, F t ∂volume := by
      calc
        _ = ∫ t in Set.Ioo 0 ε ∪ Set.Ico ε 1, F t ∂volume := by rw [hunion]
        _ = (∫ t in Set.Ioo 0 ε, F t ∂volume) +
            ∫ t in Set.Ico ε 1, F t ∂volume :=
          setIntegral_union hdisj measurableSet_Ico hleft hright
        _ = _ := by
          have hIcoIcc : (∫ t in Set.Ico ε 1, F t ∂volume) =
              ∫ t in Set.Icc ε 1, F t ∂volume := by
            rw [integral_Ico_eq_integral_Ioo, ← integral_Icc_eq_integral_Ioo]
          rw [hIcoIcc]
    have hkernel : bogovskiiKernel omegaProfile hω_smooth hω_compact x y =
        (∫ t in Set.Ioo 0 ε, F t ∂volume) + ∫ t in Set.Icc ε 1, F t ∂volume := by
      simpa [F, bogovskiiKernel, hxy] using hsplit
    simp only [hxy, ↓reduceIte]
    exact sub_eq_iff_eq_add.mpr hkernel

set_option linter.style.haveILetI false in
/-- (the kernel bounds step in the proof of the Bogovskii right inverse on a cube.) The radial
weak-singularity majorant has the stated exact L¹ norm. -/
theorem bc_bog_kernel_radial_norm {d : ℕ} (hd : 0 < d) (ℓ R : ℝ)
    (hℓ : 0 < ℓ) (hR : 0 < R) (omegaProfile : GKEK.Pos d → ℝ)
    (hω_smooth : ContDiff ℝ ∞ omegaProfile)
    (hω_compact : HasCompactSupport omegaProfile) :
    eLpNorm (fun v : GKEK.Pos d =>
      if 0 < ‖v‖ ∧ ‖v‖ ≤ R then
        (Real.sqrt (d : ℝ) * ℓ) ^ d / d *
          sSup (Set.range fun z => ‖omegaProfile z‖) * ‖v‖ ^ (1 - (d : ℝ))
      else 0) 1 volume =
      ENNReal.ofReal ((volume (Metric.ball (0 : GKEK.Pos d) 1)).toReal *
        (Real.sqrt (d : ℝ) * ℓ) ^ d *
          sSup (Set.range fun z => ‖omegaProfile z‖) * R) := by
  let D : ℝ := Real.sqrt (d : ℝ) * ℓ
  let M : ℝ := sSup (Set.range fun z => ‖omegaProfile z‖)
  let A : ℝ := D ^ d / d * M
  let radial : ℝ → ℝ := fun r =>
    if 0 < r ∧ r ≤ R then A * r ^ (1 - (d : ℝ)) else 0
  let k : GKEK.Pos d → ℝ := fun v => radial ‖v‖
  letI instNontrivialPos : Nontrivial (GKEK.Pos d) := by
    refine ⟨⟨0, EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ), ?_⟩⟩
    intro h
    have hcoord := congrArg (fun v : GKEK.Pos d => v ⟨0, hd⟩) h
    simp at hcoord
  have hD : 0 < D := by dsimp [D]; exact mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hd)) hℓ
  have hMdata := bog_profile_sup_bounds omegaProfile hω_smooth hω_compact
  have hM : 0 ≤ M := by simpa [M] using hMdata.1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hdcast : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hd)
  have hcast_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hd))]
    simp
  have hrad_eq (r : ℝ) : r ^ (d - 1 : ℕ) * radial r =
      (Set.Ioc (0 : ℝ) R).indicator (fun _ => A) r := by
    by_cases hr0 : 0 < r
    · by_cases hrR : r ≤ R
      · have hpow : r ^ (d - 1 : ℕ) * r ^ (1 - (d : ℝ)) = 1 := by
          rw [← Real.rpow_natCast r (d - 1), ← Real.rpow_add hr0]
          have hexp : ((d - 1 : ℕ) : ℝ) + (1 - (d : ℝ)) = 0 := by rw [hcast_sub]; ring
          rw [hexp, Real.rpow_zero]
        calc
          r ^ (d - 1 : ℕ) * radial r =
              r ^ (d - 1 : ℕ) * (A * r ^ (1 - (d : ℝ))) := by
                simp [radial, hr0, hrR]
          _ =
              A * (r ^ (d - 1 : ℕ) * r ^ (1 - (d : ℝ))) := by ring
          _ = A := by rw [hpow, mul_one]
          _ = (Set.Ioc (0 : ℝ) R).indicator (fun _ => A) r := by
                simp [Set.mem_Ioc, hr0, hrR]
      · have hcond : ¬ (0 < r ∧ r ≤ R) := fun h => hrR h.2
        calc
          r ^ (d - 1 : ℕ) * radial r = 0 := by simp [radial, hcond]
          _ = (Set.Ioc (0 : ℝ) R).indicator (fun _ => A) r := by simp [Set.mem_Ioc, hrR]
    · have hr0' : ¬ 0 < r := hr0
      calc
        r ^ (d - 1 : ℕ) * radial r = 0 := by simp [radial, hr0']
        _ = (Set.Ioc (0 : ℝ) R).indicator (fun _ => A) r := by simp [Set.mem_Ioc, hr0']
  have hradInt : Integrable (fun r : ℝ => r ^ (d - 1 : ℕ) * radial r) volume := by
    have hconst : IntegrableOn (fun _ : ℝ => A) (Set.Ioc (0 : ℝ) R) volume :=
      integrableOn_const (by
        rw [Real.volume_Ioc]
        exact ENNReal.ofReal_ne_top)
    have hindicator : Integrable ((Set.Ioc (0 : ℝ) R).indicator (fun _ : ℝ => A)) volume :=
      (integrable_indicator_iff measurableSet_Ioc).2 hconst
    exact hindicator.congr (Eventually.of_forall fun r => (hrad_eq r).symm)
  have hradIntOn : IntegrableOn (fun r : ℝ => r ^ (d - 1 : ℕ) * radial r)
      (Set.Ioo (0 : ℝ) (R + 1)) volume := by
    change Integrable (fun r : ℝ => r ^ (d - 1 : ℕ) * radial r)
      (volume.restrict (Set.Ioo (0 : ℝ) (R + 1)))
    exact hradInt.mono_measure Measure.restrict_le_self
  have hball : IntegrableOn k (Metric.ball (0 : GKEK.Pos d) (R + 1)) volume := by
    have hradIntOn' : IntegrableOn
        (fun r : ℝ => r ^ (Module.finrank ℝ (GKEK.Pos d) - 1) • radial r)
        (Set.Ioo (0 : ℝ) (R + 1)) volume := by
      simpa [GKEK.Pos, smul_eq_mul] using hradIntOn
    have hpolar := (integrableOn_fun_norm_addHaar (E := GKEK.Pos d) (μ := volume)
      (f := radial) (r := R + 1)).2 hradIntOn'
    simpa [k, GKEK.Pos, smul_eq_mul] using hpolar
  have hkball : Integrable ((Metric.ball (0 : GKEK.Pos d) (R + 1)).indicator k) volume :=
    (integrable_indicator_iff measurableSet_ball).2 hball
  have hkeq : k =ᵐ[volume] (Metric.ball (0 : GKEK.Pos d) (R + 1)).indicator k := by
    filter_upwards with v
    by_cases hv : v ∈ Metric.ball (0 : GKEK.Pos d) (R + 1)
    · simp [hv]
    · have hnorm : R + 1 ≤ ‖v‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hv
      have hRne : ¬ ‖v‖ ≤ R := by linarith
      simp [k, radial, hv, hRne]
  have hkint : Integrable k volume := (integrable_congr hkeq).2 hkball
  have hk_nonneg (v : GKEK.Pos d) : 0 ≤ k v := by
    unfold k radial
    split_ifs with hv
    · exact mul_nonneg hA (Real.rpow_nonneg (norm_nonneg v) _)
    · exact le_of_eq rfl
  have hrad_eval :
      ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1 : ℕ) * radial r ∂volume = A * R := by
    calc
      ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1 : ℕ) * radial r ∂volume =
          ∫ r in Set.Ioi (0 : ℝ), (Set.Ioc (0 : ℝ) R).indicator (fun _ => A) r ∂volume := by
            apply setIntegral_congr_fun measurableSet_Ioi
            intro r _
            exact hrad_eq r
      _ = ∫ r in Set.Ioi (0 : ℝ) ∩ Set.Ioc (0 : ℝ) R, A ∂volume := by
            rw [setIntegral_indicator measurableSet_Ioc]
      _ = A * R := by
            have hsets : Set.Ioi (0 : ℝ) ∩ Set.Ioc (0 : ℝ) R = Set.Ioc (0 : ℝ) R := by
              ext r
              simp [Set.mem_Ioc, Set.mem_Ioi]
            rw [hsets, setIntegral_const, Real.volume_real_Ioc_of_le (le_of_lt hR), smul_eq_mul]
            ring
  have hpolar : ∫ v : GKEK.Pos d, k v ∂volume =
      (d : ℝ) * (volume (Metric.ball (0 : GKEK.Pos d) 1)).toReal * (A * R) := by
    calc
      ∫ v : GKEK.Pos d, k v ∂volume =
          (d : ℝ) * (volume.real (Metric.ball (0 : GKEK.Pos d) 1)) *
            ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1 : ℕ) * radial r ∂volume := by
        simpa [k, GKEK.Pos, mul_assoc] using
          (MeasureTheory.integral_fun_norm_addHaar (E := GKEK.Pos d) (μ := volume)
            (f := radial))
      _ = (d : ℝ) * (volume.real (Metric.ball (0 : GKEK.Pos d) 1)) * (A * R) := by
        rw [hrad_eval]
      _ = (d : ℝ) * (volume (Metric.ball (0 : GKEK.Pos d) 1)).toReal * (A * R) := by rfl
  have hvalue : (d : ℝ) * (volume (Metric.ball (0 : GKEK.Pos d) 1)).toReal * (A * R) =
      (volume (Metric.ball (0 : GKEK.Pos d) 1)).toReal * D ^ d * M * R := by
    dsimp [A]
    have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
    field_simp
  have hnorm_integral : eLpNorm k 1 volume = ENNReal.ofReal (∫ v, k v ∂volume) := by
    calc
      eLpNorm k 1 volume = ∫⁻ v, ‖k v‖ₑ ∂volume :=
        eLpNorm_one_eq_lintegral_eNorm hkint.aestronglyMeasurable
      _ = ∫⁻ v, ENNReal.ofReal (k v) ∂volume := by
        apply lintegral_congr_ae
        exact Eventually.of_forall fun v => Real.eNorm_of_nonneg (hk_nonneg v)
      _ = ENNReal.ofReal (∫ v, k v ∂volume) :=
        (ofReal_integral_eq_lintegral_ofReal hkint (Eventually.of_forall hk_nonneg)).symm
  calc
    eLpNorm k 1 volume = ENNReal.ofReal (∫ v, k v ∂volume) := hnorm_integral
    _ = ENNReal.ofReal ((volume (Metric.ball (0 : GKEK.Pos d) 1)).toReal * D ^ d * M * R) :=
      congrArg ENNReal.ofReal (hpolar.trans hvalue)
    _ = _ := by rfl

/-- (the kernel bounds step in the proof of the Bogovskii right inverse on a cube.) Segments from a
point in the cube to the support of the profile remain in the cube. -/
private theorem bc_bog_segment_in_cube {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    (omegaProfile : GKEK.Pos d → ℝ)
    (hω_support : tsupport omegaProfile ⊆ Metric.ball c (ℓ / 2))
    {y : GKEK.Pos d} (hy : y ∈ Q) {z : GKEK.Pos d}
    (hz : z ∈ tsupport omegaProfile) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) • y + t • z ∈ Q := by
  have hyQ : ∀ i : Fin d, |y i - c i| < ℓ / 2 := by
    rw [hQ] at hy
    exact hy
  have hzBall : dist z c < ℓ / 2 := hω_support hz
  have hzNorm : ‖z - c‖ < ℓ / 2 := by
    simpa [dist_eq_norm] using hzBall
  rw [hQ]
  intro i
  have hyi := hyQ i
  have hzi : |z i - c i| < ℓ / 2 := by
    have hcoord : ‖(z - c) i‖ ≤ ‖z - c‖ := PiLp.norm_apply_le (z - c) i
    exact lt_of_le_of_lt (by simpa using hcoord) hzNorm
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have hcoord : ((1 - t) • y + t • z) i - c i =
      (1 - t) * (y i - c i) + t * (z i - c i) := by
    simp [smul_eq_mul]
    ring
  calc
    |((1 - t) • y + t • z) i - c i| ≤
        (1 - t) * |y i - c i| + t * |z i - c i| := by
          rw [hcoord]
          calc
            |(1 - t) * (y i - c i) + t * (z i - c i)| ≤
                |(1 - t) * (y i - c i)| + |t * (z i - c i)| := abs_add_le _ _
            _ = (1 - t) * |y i - c i| + t * |z i - c i| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
    _ ≤ (1 - t) * max |y i - c i| |z i - c i| +
          t * max |y i - c i| |z i - c i| := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
        · exact mul_le_mul_of_nonneg_left (le_max_right _ _) ht0
    _ = max |y i - c i| |z i - c i| := by ring
    _ < ℓ / 2 := max_lt_iff.mpr ⟨hyi, hzi⟩

private theorem bog_kernel_zero_of_not_mem_cube {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    (omegaProfile : GKEK.Pos d → ℝ)
    (_hω_smooth : ContDiff ℝ ∞ omegaProfile)
    (_hω_compact : HasCompactSupport omegaProfile)
    (hω_support : tsupport omegaProfile ⊆ Metric.ball c (ℓ / 2))
    {y : GKEK.Pos d} (hy : y ∈ Q) {x : GKEK.Pos d} (hx : x ∉ Q) :
    bogovskiiKernel omegaProfile _hω_smooth _hω_compact x y = 0 := by
  classical
  by_cases hxy : x = y
  · simp [bogovskiiKernel, hxy]
  simp only [bogovskiiKernel, hxy]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  by_cases hω : omegaProfile (y + t⁻¹ • (x - y)) = 0
  · simp [hω]
  · exfalso
    let z : GKEK.Pos d := y + t⁻¹ • (x - y)
    have hz : z ∈ tsupport omegaProfile :=
      subset_tsupport omegaProfile (Function.mem_support.2 hω)
    have htcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hsegment : (1 - t) • y + t • z = x := by
      calc
        (1 - t) • y + t • z = ((1 - t) + t) • y + (t * t⁻¹) • (x - y) := by
          dsimp [z]
          module
        _ = y + (x - y) := by
          rw [show (1 - t) + t = 1 by ring, mul_inv_cancel₀ ht.1.ne']
          simp
        _ = x := by abel
    have hxQ : x ∈ Q := by
      rw [← hsegment]
      exact bc_bog_segment_in_cube c ℓ Q hQ omegaProfile hω_support hy hz htcc
    exact hx hxQ

private theorem bog_truncated_kernel_zero_of_not_mem_cube {d : ℕ} (c : GKEK.Pos d)
    (ℓ ε : ℝ) (hε : 0 < ε) (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    (omegaProfile : GKEK.Pos d → ℝ)
    (hω_support : tsupport omegaProfile ⊆ Metric.ball c (ℓ / 2))
    {y : GKEK.Pos d} (hy : y ∈ Q) {x : GKEK.Pos d} (hx : x ∉ Q) :
    (if x = y then 0 else ∫ t in Set.Icc ε 1,
      (omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
        (t⁻¹ • (x - y)) ∂volume) = 0 := by
  classical
  by_cases hxy : x = y
  · simp [hxy]
  simp only [hxy, ↓reduceIte]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  by_cases hω : omegaProfile (y + t⁻¹ • (x - y)) = 0
  · simp [hω]
  · exfalso
    let z : GKEK.Pos d := y + t⁻¹ • (x - y)
    have hz : z ∈ tsupport omegaProfile :=
      subset_tsupport omegaProfile (Function.mem_support.2 hω)
    have htpos : 0 < t := lt_of_lt_of_le hε ht.1
    have htcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨htpos.le, ht.2⟩
    have hsegment : (1 - t) • y + t • z = x := by
      calc
        (1 - t) • y + t • z = ((1 - t) + t) • y + (t * t⁻¹) • (x - y) := by
          dsimp [z]
          module
        _ = y + (x - y) := by
          rw [show (1 - t) + t = 1 by ring, mul_inv_cancel₀ htpos.ne']
          simp
        _ = x := by abel
    have hxQ : x ∈ Q := by
      rw [← hsegment]
      exact bc_bog_segment_in_cube c ℓ Q hQ omegaProfile hω_support hy hz htcc
    exact hx hxQ

private theorem bog_field_zero_outside_closure {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    (omegaProfile : GKEK.Pos d → ℝ)
    (hω_smooth : ContDiff ℝ ∞ omegaProfile)
    (hω_compact : HasCompactSupport omegaProfile)
    (hω_support : tsupport omegaProfile ⊆ Metric.ball c (ℓ / 2))
    (f : GKEK.Pos d → ℝ) {x : GKEK.Pos d} (hx : x ∉ closure Q) :
    bogovskiiField Q omegaProfile hω_smooth hω_compact f x = 0 := by
  unfold bogovskiiField
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  have hxyQ : x ∉ Q := fun hxQ => hx (subset_closure hxQ)
  have hk := bog_kernel_zero_of_not_mem_cube c ℓ Q hQ omegaProfile hω_smooth hω_compact
    hω_support hy hxyQ
  rw [hk]
  simp

private theorem bog_truncated_field_zero_outside_closure {d : ℕ} (c : GKEK.Pos d)
    (ℓ ε : ℝ) (hε : 0 < ε) (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    (omegaProfile : GKEK.Pos d → ℝ)
    (hω_support : tsupport omegaProfile ⊆ Metric.ball c (ℓ / 2))
    (f : GKEK.Pos d → ℝ) {x : GKEK.Pos d} (hx : x ∉ closure Q) :
    (∫ y in Q, f y • (if x = y then 0 else ∫ t in Set.Icc ε 1,
      (omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
        (t⁻¹ • (x - y)) ∂volume) ∂volume) = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  have hxyQ : x ∉ Q := fun hxQ => hx (subset_closure hxQ)
  have hk := bog_truncated_kernel_zero_of_not_mem_cube c ℓ ε hε Q hQ omegaProfile
    hω_support hy hxyQ
  rw [hk]
  simp

set_option linter.unusedVariables false in
/-- (the kernel bounds step in the proof of the Bogovskii right inverse on a cube.) Both the full
and truncated fields are supported in the closure of the cube. -/
theorem bc_bog_kernel_bounds_field_support {d : ℕ} (c : GKEK.Pos d) (ℓ ε : ℝ)
    (hε : 0 < ε) (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    (omegaProfile : GKEK.Pos d → ℝ)
    (hω_smooth : ContDiff ℝ ∞ omegaProfile)
    (hω_compact : HasCompactSupport omegaProfile)
    (hω_support : tsupport omegaProfile ⊆ Metric.ball c (ℓ / 2))
    (f : GKEK.Pos d → ℝ) :
    tsupport (bogovskiiField Q omegaProfile hω_smooth hω_compact f) ⊆ closure Q ∧
    tsupport (fun x => ∫ y in Q, f y • (if x = y then 0 else
      ∫ t in Set.Icc ε 1,
        (omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x - y)) ∂volume) ∂volume) ⊆ closure Q := by
  constructor
  · change closure (Function.support
      (bogovskiiField Q omegaProfile hω_smooth hω_compact f)) ⊆ closure Q
    apply closure_minimal
    · intro x hx
      by_contra hxQ
      exact (Function.mem_support.mp hx)
        (bog_field_zero_outside_closure c ℓ Q hQ omegaProfile hω_smooth hω_compact
          hω_support f hxQ)
    · exact isClosed_closure
  · change closure (Function.support (fun x => ∫ y in Q,
      f y • (if x = y then 0 else ∫ t in Set.Icc ε 1,
        (omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x - y)) ∂volume) ∂volume)) ⊆ closure Q
    apply closure_minimal
    · intro x hx
      by_contra hxQ
      exact (Function.mem_support.mp hx)
        (bog_truncated_field_zero_outside_closure c ℓ ε hε Q hQ omegaProfile
          hω_support f hxQ)
    · exact isClosed_closure

/-- (the kernel bounds step in the proof of the Bogovskii right inverse on a cube.) The Bogovskii
kernel vanishes when its arguments are separated by more than the cube diameter bound. -/
theorem bc_bog_kernel_vanishes_far {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    (omegaProfile : GKEK.Pos d → ℝ)
    (hω_smooth : ContDiff ℝ ∞ omegaProfile)
    (hω_compact : HasCompactSupport omegaProfile)
    (hω_support : tsupport omegaProfile ⊆ Metric.ball c (ℓ / 2))
    {y : GKEK.Pos d} (hy : y ∈ Q) {x : GKEK.Pos d}
    (hfar : Real.sqrt (d : ℝ) * ℓ < ‖x - y‖) :
    bogovskiiKernel omegaProfile hω_smooth hω_compact x y = 0 := by
  classical
  by_cases hxy : x = y
  · simp [bogovskiiKernel, hxy]
  simp only [bogovskiiKernel, hxy]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  by_cases hω : omegaProfile (y + t⁻¹ • (x - y)) = 0
  · simp [hω]
  · exfalso
    let z : GKEK.Pos d := y + t⁻¹ • (x - y)
    have hz : z ∈ tsupport omegaProfile :=
      subset_tsupport omegaProfile (Function.mem_support.2 hω)
    have hzQ : z ∈ Q := bog_profile_support_subset_cube c ℓ Q hQ omegaProfile
      hω_support hz
    have htcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hsegment : (1 - t) • y + t • z = x := by
      calc
        (1 - t) • y + t • z = ((1 - t) + t) • y + (t * t⁻¹) • (x - y) := by
          dsimp [z]
          module
        _ = y + (x - y) := by
          rw [show (1 - t) + t = 1 by ring, mul_inv_cancel₀ ht.1.ne']
          simp
        _ = x := by abel
    have hxQ : x ∈ Q := by
      rw [← hsegment]
      exact bc_bog_segment_in_cube c ℓ Q hQ omegaProfile hω_support hy hz htcc
    exact (not_lt_of_ge (cube_distance_le c ℓ hℓ Q hQ hxQ hy)) hfar

set_option linter.style.haveILetI false in
/-- (the kernel bounds step in the proof of the Bogovskii right inverse on a cube.) For almost every
evaluation point, the datum times the Bogovskii kernel is integrable in the cube. -/
theorem bc_bog_kernel_bounds_integrable_ae {d : ℕ} (hd : 0 < d)
    (c : GKEK.Pos d) (ℓ : ℝ) (hℓ : 0 < ℓ) (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    (omegaProfile : GKEK.Pos d → ℝ)
    (hω_smooth : ContDiff ℝ ∞ omegaProfile)
    (hω_compact : HasCompactSupport omegaProfile)
    (hω_support : tsupport omegaProfile ⊆ Metric.ball c (ℓ / 2))
    (f : GKEK.Pos d → ℝ) (hf : MemLp f 2 (volume.restrict Q)) :
    ∀ᵐ x ∂volume,
      IntegrableOn (fun y => f y •
        bogovskiiKernel omegaProfile hω_smooth hω_compact x y) Q volume := by
  let D : ℝ := Real.sqrt (d : ℝ) * ℓ
  let M : ℝ := sSup (Set.range fun z => ‖omegaProfile z‖)
  let k : GKEK.Pos d → ℝ := fun v =>
    if 0 < ‖v‖ ∧ ‖v‖ ≤ D then D ^ d / d * M * ‖v‖ ^ (1 - (d : ℝ)) else 0
  have hD : 0 < D := by
    dsimp [D]
    exact mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hd)) hℓ
  have hcQ : c ∈ Q := by
    rw [hQ]
    intro i
    simp
    linarith
  have hQsubset : Q ⊆ Metric.closedBall c (D + 1) := by
    intro x hx
    have hdist := cube_distance_le c ℓ hℓ Q hQ hx hcQ
    have hnorm : ‖x - c‖ ≤ D + 1 := by dsimp [D] at hdist ⊢; linarith
    simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm
  have hQfinite : volume Q < (⊤ : ENNReal) :=
    (measure_mono hQsubset).trans_lt (isCompact_closedBall c (D + 1)).measure_lt_top
  letI instFiniteQ : IsFiniteMeasure (volume.restrict Q) := by
    refine ⟨?_⟩
    simpa [Measure.restrict_apply_univ] using hQfinite
  have hfint : Integrable f (volume.restrict Q) := hf.integrable (by norm_num)
  have hfabs : Integrable (fun y => ‖f y‖) (volume.restrict Q) := hfint.norm
  have hkMem : MemLp k 1 volume := by
    rw [memLp_iff]
    have hrad := bc_bog_kernel_radial_norm hd ℓ D hℓ hD omegaProfile hω_smooth hω_compact
    have hkEq : eLpNorm k 1 volume =
        ENNReal.ofReal ((volume (Metric.ball (0 : GKEK.Pos d) 1)).toReal * D ^ d * M * D) := by
      simpa [k, D, M] using hrad
    rw [hkEq]
    exact ENNReal.ofReal_lt_top
  have hkint : Integrable k volume := memLp_one_iff_integrable.mp hkMem
  have hmaj : Integrable
      (fun p : GKEK.Pos d × GKEK.Pos d => ‖f p.2‖ * k (p.1 - p.2))
      (volume.prod (volume.restrict Q)) := by
    have hconv := hfabs.convolution_integrand
      (ContinuousLinearMap.lsmul ℝ ℝ) hkint
    simpa [k, D, M, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hconv
  have hFmeas : AEStronglyMeasurable
      (fun p : GKEK.Pos d × GKEK.Pos d =>
        f p.2 • bogovskiiKernel omegaProfile hω_smooth hω_compact p.1 p.2)
      (volume.prod (volume.restrict Q)) := by
    have hfprod : AEStronglyMeasurable (fun p : GKEK.Pos d × GKEK.Pos d => f p.2)
        (volume.prod (volume.restrict Q)) := hf.aestronglyMeasurable.comp_snd
    have hkernel := (bog_kernel_joint_stronglyMeasurable omegaProfile hω_smooth
      hω_compact).aestronglyMeasurable
      (μ := volume.prod (volume.restrict Q))
    exact hfprod.smul hkernel
  have hkernelbound (x y : GKEK.Pos d) (hyQ : y ∈ Q) :
      ‖bogovskiiKernel omegaProfile hω_smooth hω_compact x y‖ ≤ k (x - y) := by
    by_cases hxy : x = y
    · simp [k, hxy, bogovskiiKernel]
    · by_cases hdist : ‖x - y‖ ≤ D
      · have hpt := bc_bog_kernel_pointwise_bound hd c ℓ hℓ Q hQ omegaProfile
          hω_smooth hω_compact hω_support hyQ hxy
        simpa [k, D, M, hdist, sub_ne_zero.mpr hxy] using hpt
      · have hfar : Real.sqrt (d : ℝ) * ℓ < ‖x - y‖ := by
          dsimp [D] at hdist ⊢
          exact lt_of_not_ge hdist
        have hzero := bc_bog_kernel_vanishes_far c ℓ hℓ Q hQ omegaProfile
          hω_smooth hω_compact hω_support hyQ hfar
        simp [k, hdist, hzero]
  have hbound (p : GKEK.Pos d × GKEK.Pos d) (hp : p.2 ∈ Q) :
      ‖f p.2 • bogovskiiKernel omegaProfile hω_smooth hω_compact p.1 p.2‖ ≤
        ‖f p.2‖ * k (p.1 - p.2) := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hkernelbound p.1 p.2 hp) (norm_nonneg _)
  have hQmeas : MeasurableSet Q := by rw [hQ]; measurability
  have hpairQ : ∀ᵐ p : GKEK.Pos d × GKEK.Pos d ∂(volume.prod (volume.restrict Q)),
      p.2 ∈ Q := by
    have hs : MeasurableSet {p : GKEK.Pos d × GKEK.Pos d | p.2 ∈ Q} :=
      hQmeas.preimage measurable_snd
    apply (MeasureTheory.Measure.ae_prod_mem_iff_ae_ae_mem hs).2
    filter_upwards with x
    exact ae_restrict_mem hQmeas
  have hboundAE : ∀ᵐ p : GKEK.Pos d × GKEK.Pos d
      ∂(volume.prod (volume.restrict Q)),
      ‖f p.2 • bogovskiiKernel omegaProfile hω_smooth hω_compact p.1 p.2‖ ≤
        ‖f p.2‖ * k (p.1 - p.2) := by
    filter_upwards [hpairQ] with p hp
    exact hbound p hp
  have hprodInt : Integrable
      (fun p : GKEK.Pos d × GKEK.Pos d =>
        f p.2 • bogovskiiKernel omegaProfile hω_smooth hω_compact p.1 p.2)
      (volume.prod (volume.restrict Q)) :=
    hmaj.mono' hFmeas hboundAE
  filter_upwards [hprodInt.prod_right_ae] with x hx
  simpa [IntegrableOn] using hx

/-- (the kernel bounds step in the proof of the Bogovskii right inverse on a cube.) The segments
from a compact subset of the cube to the profile support form a compact subset of the cube. -/
private theorem bc_bog_segment_image_compact {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    (omegaProfile : GKEK.Pos d → ℝ)
    (hω_compact : HasCompactSupport omegaProfile)
    (hω_support : tsupport omegaProfile ⊆ Metric.ball c (ℓ / 2))
    (K : Set (GKEK.Pos d)) (hK : IsCompact K) (hKQ : K ⊆ Q) :
    IsCompact (Set.image
      (fun p : ℝ × (GKEK.Pos d × GKEK.Pos d) =>
        (1 - p.1) • p.2.1 + p.1 • p.2.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ (K ×ˢ tsupport omegaProfile))) ∧
    Set.image
      (fun p : ℝ × (GKEK.Pos d × GKEK.Pos d) =>
        (1 - p.1) • p.2.1 + p.1 • p.2.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ (K ×ˢ tsupport omegaProfile)) ⊆ Q := by
  let F : ℝ × (GKEK.Pos d × GKEK.Pos d) → GKEK.Pos d :=
    fun p => (1 - p.1) • p.2.1 + p.1 • p.2.2
  let S : Set (ℝ × (GKEK.Pos d × GKEK.Pos d)) :=
    Set.Icc (0 : ℝ) 1 ×ˢ (K ×ˢ tsupport omegaProfile)
  have hS : IsCompact S := by
    change IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (K ×ˢ tsupport omegaProfile))
    exact isCompact_Icc.prod (hK.prod hω_compact)
  have hF : Continuous F := by
    dsimp [F]
    fun_prop
  constructor
  · simpa only [F, S] using hS.image hF
  · rintro x ⟨⟨t, y, z⟩, ⟨ht, hy, hz⟩, rfl⟩
    exact bc_bog_segment_in_cube c ℓ Q hQ omegaProfile hω_support (hKQ hy) hz ht

private theorem bog_field_zero_outside_segment_image {d : ℕ}
    (omegaProfile : GKEK.Pos d → ℝ)
    (hω_smooth : ContDiff ℝ ∞ omegaProfile)
    (hω_compact : HasCompactSupport omegaProfile)
    (Q : Set (GKEK.Pos d)) (f : GKEK.Pos d → ℝ) {x : GKEK.Pos d}
    (hx : x ∉ Set.image
      (fun p : ℝ × (GKEK.Pos d × GKEK.Pos d) =>
        (1 - p.1) • p.2.1 + p.1 • p.2.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ (tsupport f ×ˢ tsupport omegaProfile))) :
    bogovskiiField Q omegaProfile hω_smooth hω_compact f x = 0 := by
  classical
  unfold bogovskiiField
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hyQ
  by_cases hfy : f y = 0
  · simp [hfy]
  by_cases hxy : x = y
  · simp [bogovskiiKernel, hxy]
  simp only [bogovskiiKernel, hxy]
  have hkernel : (∫ t in Set.Ioo (0 : ℝ) 1,
      (omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
        (t⁻¹ • (x - y)) ∂volume) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    by_cases hω : omegaProfile (y + t⁻¹ • (x - y)) = 0
    · simp [hω]
    · exfalso
      let z : GKEK.Pos d := y + t⁻¹ • (x - y)
      have hyK : y ∈ tsupport f := subset_tsupport f (Function.mem_support.2 hfy)
      have hzK : z ∈ tsupport omegaProfile :=
        subset_tsupport omegaProfile (Function.mem_support.2 hω)
      have htcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have hsegment : (1 - t) • y + t • z = x := by
        calc
          (1 - t) • y + t • z = ((1 - t) + t) • y + (t * t⁻¹) • (x - y) := by
            dsimp [z]
            module
          _ = y + (x - y) := by
            rw [show (1 - t) + t = 1 by ring, mul_inv_cancel₀ ht.1.ne']
            simp
          _ = x := by abel
      exact hx ⟨(t, (y, z)), ⟨htcc, hyK, hzK⟩, hsegment⟩
  rw [hkernel]
  simp

private theorem bog_truncated_field_zero_outside_segment_image {d : ℕ}
    (ε : ℝ) (hε : 0 < ε) (Q : Set (GKEK.Pos d))
    (omegaProfile f : GKEK.Pos d → ℝ)
    {x : GKEK.Pos d}
    (hx : x ∉ Set.image
      (fun p : ℝ × (GKEK.Pos d × GKEK.Pos d) =>
        (1 - p.1) • p.2.1 + p.1 • p.2.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ (tsupport f ×ˢ tsupport omegaProfile))) :
    (∫ y in Q, f y • (if x = y then 0 else ∫ t in Set.Icc ε 1,
      (omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
        (t⁻¹ • (x - y)) ∂volume) ∂volume) = 0 := by
  classical
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hyQ
  by_cases hfy : f y = 0
  · simp [hfy]
  by_cases hxy : x = y
  · simp [hxy]
  simp only [hxy, ↓reduceIte]
  have hkernel : (∫ t in Set.Icc ε 1,
      (omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
        (t⁻¹ • (x - y)) ∂volume) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    by_cases hω : omegaProfile (y + t⁻¹ • (x - y)) = 0
    · simp [hω]
    · exfalso
      let z : GKEK.Pos d := y + t⁻¹ • (x - y)
      have hyK : y ∈ tsupport f := subset_tsupport f (Function.mem_support.2 hfy)
      have hzK : z ∈ tsupport omegaProfile :=
        subset_tsupport omegaProfile (Function.mem_support.2 hω)
      have htpos : 0 < t := lt_of_lt_of_le hε ht.1
      have htcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨htpos.le, ht.2⟩
      have hsegment : (1 - t) • y + t • z = x := by
        calc
          (1 - t) • y + t • z = ((1 - t) + t) • y + (t * t⁻¹) • (x - y) := by
            dsimp [z]
            module
          _ = y + (x - y) := by
            rw [show (1 - t) + t = 1 by ring, mul_inv_cancel₀ htpos.ne']
            simp
          _ = x := by abel
      exact hx ⟨(t, (y, z)), ⟨htcc, hyK, hzK⟩, hsegment⟩
  rw [hkernel]
  simp

private theorem bog_kernel_bounds_compact_support {d : ℕ} (c : GKEK.Pos d)
    (ℓ ε : ℝ) (hε : 0 < ε) (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    (omegaProfile : GKEK.Pos d → ℝ)
    (hω_smooth : ContDiff ℝ ∞ omegaProfile)
    (hω_compact : HasCompactSupport omegaProfile)
    (hω_support : tsupport omegaProfile ⊆ Metric.ball c (ℓ / 2))
    (f : GKEK.Pos d → ℝ) (hfcompact : HasCompactSupport f)
    (hfsupport : tsupport f ⊆ Q) :
    IsCompact (tsupport (bogovskiiField Q omegaProfile hω_smooth hω_compact f)) ∧
    tsupport (bogovskiiField Q omegaProfile hω_smooth hω_compact f) ⊆ Q ∧
    IsCompact (tsupport (fun x => ∫ y in Q, f y • (if x = y then 0 else
      ∫ t in Set.Icc ε 1,
        (omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x - y)) ∂volume) ∂volume)) ∧
    tsupport (fun x => ∫ y in Q, f y • (if x = y then 0 else
      ∫ t in Set.Icc ε 1,
        (omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x - y)) ∂volume) ∂volume) ⊆ Q := by
  let S := Set.image
    (fun p : ℝ × (GKEK.Pos d × GKEK.Pos d) =>
      (1 - p.1) • p.2.1 + p.1 • p.2.2)
    (Set.Icc (0 : ℝ) 1 ×ˢ (tsupport f ×ˢ tsupport omegaProfile))
  have hK := bc_bog_segment_image_compact c ℓ Q hQ omegaProfile hω_compact
    hω_support (tsupport f) hfcompact hfsupport
  have hScompact : IsCompact S := by simpa [S] using hK.1
  have hSQ : S ⊆ Q := by simpa [S] using hK.2
  have huS : tsupport (bogovskiiField Q omegaProfile hω_smooth hω_compact f) ⊆ S := by
    change closure (Function.support
      (bogovskiiField Q omegaProfile hω_smooth hω_compact f)) ⊆ S
    apply closure_minimal
    · intro x hx
      by_contra hxS
      exact (Function.mem_support.mp hx)
        (bog_field_zero_outside_segment_image omegaProfile hω_smooth
          hω_compact Q f hxS)
    · exact hScompact.isClosed
  have huεS : tsupport (fun x => ∫ y in Q, f y • (if x = y then 0 else
      ∫ t in Set.Icc ε 1,
        (omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x - y)) ∂volume) ∂volume) ⊆ S := by
    change closure (Function.support (fun x => ∫ y in Q,
      f y • (if x = y then 0 else ∫ t in Set.Icc ε 1,
        (omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x - y)) ∂volume) ∂volume)) ⊆ S
    apply closure_minimal
    · intro x hx
      by_contra hxS
      exact (Function.mem_support.mp hx)
        (bog_truncated_field_zero_outside_segment_image ε hε Q omegaProfile f hxS)
    · exact hScompact.isClosed
  have hucompact : IsCompact
      (tsupport (bogovskiiField Q omegaProfile hω_smooth hω_compact f)) :=
    hScompact.of_isClosed_subset (isClosed_tsupport _) huS
  have huεcompact : IsCompact (tsupport (fun x => ∫ y in Q, f y • (if x = y then 0 else
      ∫ t in Set.Icc ε 1,
        (omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x - y)) ∂volume) ∂volume)) :=
    hScompact.of_isClosed_subset (isClosed_tsupport _) huεS
  exact ⟨hucompact, huS.trans hSQ, huεcompact, huεS.trans hSQ⟩

/-- (the kernel bounds step in the proof of the Bogovskii right inverse on a cube.) Compactly
supported data supported in the cube produce full and truncated fields with compact support
contained in the cube. -/
theorem bc_bog_kernel_bounds_compact_support {d : ℕ} (c : GKEK.Pos d)
    (ℓ ε : ℝ) (hε : 0 < ε) (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    (omegaProfile : GKEK.Pos d → ℝ)
    (hω_smooth : ContDiff ℝ ∞ omegaProfile)
    (hω_compact : HasCompactSupport omegaProfile)
    (hω_support : tsupport omegaProfile ⊆ Metric.ball c (ℓ / 2))
    (f : GKEK.Pos d → ℝ) :
    (HasCompactSupport f ∧ tsupport f ⊆ Q) →
    IsCompact (tsupport (bogovskiiField Q omegaProfile hω_smooth hω_compact f)) ∧
    tsupport (bogovskiiField Q omegaProfile hω_smooth hω_compact f) ⊆ Q ∧
    IsCompact (tsupport (fun x => ∫ y in Q, f y • (if x = y then 0 else
      ∫ t in Set.Icc ε 1,
        (omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x - y)) ∂volume) ∂volume)) ∧
    tsupport (fun x => ∫ y in Q, f y • (if x = y then 0 else
      ∫ t in Set.Icc ε 1,
        (omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x - y)) ∂volume) ∂volume) ⊆ Q := by
  rintro ⟨hfcompact, hfsupport⟩
  exact bog_kernel_bounds_compact_support c ℓ ε hε Q hQ omegaProfile hω_smooth
    hω_compact hω_support f hfcompact hfsupport

/-- (the kernel bounds step in the proof of the Bogovskii right inverse on a cube.) The supremum
norm of the rescaled profile has the expected scaling. -/
theorem bc_bog_kernel_profile_sup_scale {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (omegaStar omegaProfile : GKEK.Pos d → ℝ)
    (hωstar_smooth : ContDiff ℝ ∞ omegaStar)
    (hωstar_compact : HasCompactSupport omegaStar)
    (hωprofile_eq : omegaProfile =
      fun x => (1 / ℓ) ^ d * omegaStar ((1 / ℓ) • (x - c))) :
    sSup (Set.range fun x => ‖omegaProfile x‖) =
      (1 / ℓ) ^ d * sSup (Set.range fun x => ‖omegaStar x‖) := by
  let r : ℝ := (1 / ℓ) ^ d
  let F : GKEK.Pos d → GKEK.Pos d := fun x => (1 / ℓ) • (x - c)
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hFsurj : Function.Surjective F := by
    intro y
    refine ⟨c + ℓ • y, ?_⟩
    dsimp [F]
    have hsub : c + ℓ • y - c = ℓ • y := by abel
    rw [hsub, smul_smul, div_mul_cancel₀ 1 hℓ.ne', one_smul]
  have hnorm (x : GKEK.Pos d) :
      ‖omegaProfile x‖ = r * ‖omegaStar (F x)‖ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hωprofile_eq, abs_mul]
    have hfactor : 0 ≤ (1 / ℓ) ^ d := by positivity
    rw [abs_of_nonneg hfactor]
  have hrange : Set.range (fun x => ‖omegaProfile x‖) =
      Set.range (fun y => r * ‖omegaStar y‖) := by
    ext a
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨F x, ?_⟩
      exact (hnorm x).symm
    · rintro ⟨y, hy⟩
      obtain ⟨x, hx⟩ := hFsurj y
      refine ⟨x, ?_⟩
      change ‖omegaProfile x‖ = a
      rw [hnorm, hx]
      exact hy
  let T : Set ℝ := Set.range fun x => ‖omegaStar x‖
  have hTne : T.Nonempty := ⟨‖omegaStar 0‖, Set.mem_range_self _⟩
  have hTbdd : BddAbove T := by
    have hcompact : IsCompact (Set.range fun x => ‖omegaStar x‖) :=
      hωstar_compact.norm.isCompact_range (by fun_prop)
    exact hcompact.bddAbove
  have hrangeScaled : Set.range (fun y => r * ‖omegaStar y‖) =
      (fun x => r * x) '' T := by
    ext a
    simp [T]
  have hmap := (OrderIso.mulLeft₀ r hr).map_csSup' hTne hTbdd
  calc
    sSup (Set.range fun x => ‖omegaProfile x‖) =
        sSup (Set.range fun y => r * ‖omegaStar y‖) := congrArg sSup hrange
    _ = sSup ((fun x => r * x) '' T) := congrArg sSup hrangeScaled
    _ = r * sSup T := hmap.symm
    _ = r * sSup (Set.range fun x => ‖omegaStar x‖) := by rfl
    _ = (1 / ℓ) ^ d * sSup (Set.range fun x => ‖omegaStar x‖) := by rfl

/-- (the kernel bounds step in the proof of the Bogovskii right inverse on a cube.) The cube is
star-shaped with respect to every point in the profile support, and the segments from compact
subsets of the cube form compact subsets of the cube. -/
theorem bc_bog_kernel_bounds_geometry {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    (omegaProfile : GKEK.Pos d → ℝ)
    (hω_compact : HasCompactSupport omegaProfile)
    (hω_support : tsupport omegaProfile ⊆ Metric.ball c (ℓ / 2)) :
    (∀ y ∈ Q, ∀ z ∈ tsupport omegaProfile, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) • y + t • z ∈ Q) ∧
    ∀ K, IsCompact K → K ⊆ Q →
      IsCompact (Set.image
        (fun p : ℝ × (GKEK.Pos d × GKEK.Pos d) =>
          (1 - p.1) • p.2.1 + p.1 • p.2.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ (K ×ˢ tsupport omegaProfile))) ∧
      Set.image
        (fun p : ℝ × (GKEK.Pos d × GKEK.Pos d) =>
          (1 - p.1) • p.2.1 + p.1 • p.2.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ (K ×ˢ tsupport omegaProfile)) ⊆ Q := by
  constructor
  · intro y hy z hz t ht
    exact bc_bog_segment_in_cube c ℓ Q hQ omegaProfile hω_support hy hz ht
  · intro K hK hKQ
    exact bc_bog_segment_image_compact c ℓ Q hQ omegaProfile hω_compact hω_support
      K hK hKQ

private theorem bog_kernel_profile_prefactor_eq {d : ℕ} (hd : 0 < d)
    (c : GKEK.Pos d) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (omegaStar omegaProfile : GKEK.Pos d → ℝ)
    (hωstar_smooth : ContDiff ℝ ∞ omegaStar)
    (hωstar_compact : HasCompactSupport omegaStar)
    (hωprofile_eq : omegaProfile =
      fun x => (1 / ℓ) ^ d * omegaStar ((1 / ℓ) • (x-c))) :
    let D := Real.sqrt (d : ℝ) * ℓ
    let Mω := sSup (Set.range fun x => ‖omegaProfile x‖)
    let Mstar := sSup (Set.range fun x => ‖omegaStar x‖)
    let Aω := (volume (Metric.ball (0 : GKEK.Pos d) 1)).toReal *
      (d : ℝ) ^ ((d : ℝ) / 2 + 1 / 2) * Mstar
    let C := Aω * ℓ
    (volume (Metric.ball (0 : GKEK.Pos d) 1)).toReal * D ^ d * Mω * D = C := by
  let D : ℝ := Real.sqrt (d : ℝ) * ℓ
  let Mω : ℝ := sSup (Set.range fun x => ‖omegaProfile x‖)
  let Mstar : ℝ := sSup (Set.range fun x => ‖omegaStar x‖)
  let Aω : ℝ := (volume (Metric.ball (0 : GKEK.Pos d) 1)).toReal *
    (d : ℝ) ^ ((d : ℝ) / 2 + 1 / 2) * Mstar
  let C : ℝ := Aω * ℓ
  have hM := bc_bog_kernel_profile_sup_scale c ℓ hℓ omegaStar omegaProfile
    hωstar_smooth hωstar_compact hωprofile_eq
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast hd
  have hradPow : (Real.sqrt (d : ℝ)) ^ d * Real.sqrt (d : ℝ) =
      (d : ℝ) ^ ((d : ℝ) / 2 + 1 / 2) := by
    rw [← Real.rpow_natCast, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (le_of_lt hdpos), ← Real.rpow_add hdpos]
    congr 1
    ring
  have hℓpow : ℓ ^ d * (1 / ℓ) ^ d = 1 := by
    rw [← mul_pow, one_div, mul_inv_cancel₀ hℓ.ne', one_pow]
  have hbase : D ^ d * (1 / ℓ) ^ d * D =
      (d : ℝ) ^ ((d : ℝ) / 2 + 1 / 2) * ℓ := by
    dsimp [D]
    calc
      (Real.sqrt (d : ℝ) * ℓ) ^ d * (1 / ℓ) ^ d *
          (Real.sqrt (d : ℝ) * ℓ) =
        ((Real.sqrt (d : ℝ)) ^ d * Real.sqrt (d : ℝ)) *
          (ℓ ^ d * (1 / ℓ) ^ d) * ℓ := by rw [mul_pow]; ring
      _ = _ := by rw [hradPow, hℓpow]; ring
  change (volume (Metric.ball (0 : GKEK.Pos d) 1)).toReal * D ^ d *
      sSup (Set.range fun x => ‖omegaProfile x‖) * D =
    (volume (Metric.ball (0 : GKEK.Pos d) 1)).toReal *
      (d : ℝ) ^ ((d : ℝ) / 2 + 1 / 2) *
        sSup (Set.range fun x => ‖omegaStar x‖) * ℓ
  rw [hM]
  calc
    _ = (volume (Metric.ball (0 : GKEK.Pos d) 1)).toReal *
        (D ^ d * (1 / ℓ) ^ d * D) * sSup (Set.range fun x => ‖omegaStar x‖) := by ring
    _ = _ := by rw [hbase]; ring

set_option linter.style.haveILetI false in
private theorem bog_kernel_field_norm_estimates {d : ℕ} (hd : 0 < d)
    (c : GKEK.Pos d) (ℓ : ℝ) (hℓ : 0 < ℓ) (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    (omegaStar omegaProfile : GKEK.Pos d → ℝ)
    (hωstar_smooth : ContDiff ℝ ∞ omegaStar)
    (hωstar_compact : HasCompactSupport omegaStar)
    (hωprofile_eq : omegaProfile =
      fun x => (1 / ℓ) ^ d * omegaStar ((1 / ℓ) • (x-c)))
    (hω_smooth : ContDiff ℝ ∞ omegaProfile)
    (hω_compact : HasCompactSupport omegaProfile)
    (hω_support : tsupport omegaProfile ⊆ Metric.ball c (ℓ / 2))
    (f : GKEK.Pos d → ℝ) (hf : MemLp f 2 (volume.restrict Q))
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    let Mstar := sSup (Set.range (fun x => ‖omegaStar x‖))
    let Aω := (volume (Metric.ball (0 : GKEK.Pos d) 1)).toReal *
      (d : ℝ) ^ ((d : ℝ) / 2 + 1 / 2) * Mstar
    let C := Aω * ℓ
    let u := bogovskiiField Q omegaProfile hω_smooth hω_compact f
    let Gε : GKEK.Pos d → GKEK.Pos d → GKEK.Pos d := fun x y => if x = y then 0 else
      ∫ t in Set.Icc ε 1,
        (omegaProfile (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x-y)) ∂volume
    let uε : GKEK.Pos d → GKEK.Pos d := fun x =>
      ∫ y in Q, f y • Gε x y ∂volume
    MemLp u 2 volume ∧ MemLp uε 2 volume ∧
    eLpNorm u 2 volume ≤ ENNReal.ofReal C * eLpNorm f 2 (volume.restrict Q) ∧
    eLpNorm uε 2 volume ≤ ENNReal.ofReal C * eLpNorm f 2 (volume.restrict Q) ∧
    eLpNorm (fun x => u x - uε x) 2 volume ≤
      ENNReal.ofReal (ε*C) * eLpNorm f 2 (volume.restrict Q) ∧
    eLpNorm u ⊤ volume ≤ ENNReal.ofReal C * eLpNorm f ⊤ (volume.restrict Q) := by
  let D : ℝ := Real.sqrt (d : ℝ) * ℓ
  let Mω : ℝ := sSup (Set.range (fun x => ‖omegaProfile x‖))
  let Mstar : ℝ := sSup (Set.range (fun x => ‖omegaStar x‖))
  let Aω : ℝ := (volume (Metric.ball (0 : GKEK.Pos d) 1)).toReal *
    (d : ℝ) ^ ((d : ℝ) / 2 + 1 / 2) * Mstar
  let C : ℝ := Aω * ℓ
  let kR : ℝ → GKEK.Pos d → ℝ := fun R v =>
    if 0 < ‖v‖ ∧ ‖v‖ ≤ R then D ^ d / d * Mω * ‖v‖ ^ (1 - (d : ℝ)) else 0
  let Kε : GKEK.Pos d → GKEK.Pos d → GKEK.Pos d := fun x y => if x = y then 0 else
    ∫ t in Set.Icc ε 1,
      (omegaProfile (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) • (t⁻¹ • (x-y)) ∂volume
  let Krem : GKEK.Pos d → GKEK.Pos d → GKEK.Pos d := fun x y => if x = y then 0 else
    ∫ t in Set.Ioo 0 ε,
      (omegaProfile (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) • (t⁻¹ • (x-y)) ∂volume
  let g : GKEK.Pos d → ℝ := Q.indicator (fun y => ‖f y‖)
  have hD : 0 < D := by
    dsimp [D]
    exact mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hd)) hℓ
  have hM := bog_profile_sup_bounds omegaProfile hω_smooth hω_compact
  have hMω : 0 ≤ Mω := by simpa [Mω] using hM.1
  have hcoeff : 0 ≤ D ^ d / d * Mω := by positivity
  have hQmeas : MeasurableSet Q := by rw [hQ]; measurability
  have hcQ : c ∈ Q := by
    rw [hQ]
    intro i
    simp
    linarith
  have hQsubset : Q ⊆ Metric.closedBall c (D+1) := by
    intro z hz
    have hdist := cube_distance_le c ℓ hℓ Q hQ hz hcQ
    have hn : ‖z-c‖ ≤ D+1 := by dsimp [D] at hdist ⊢; linarith
    simpa [Metric.mem_closedBall, dist_eq_norm] using hn
  have hQfinite : volume Q < ⊤ :=
    (measure_mono hQsubset).trans_lt (isCompact_closedBall c (D+1)).measure_lt_top
  have hkMem (R : ℝ) (hR : 0 < R) : MemLp (kR R) 1 volume := by
    rw [memLp_iff]
    rw [bc_bog_kernel_radial_norm hd ℓ R hℓ hR omegaProfile hω_smooth hω_compact]
    exact ENNReal.ofReal_lt_top
  have hkInt (R : ℝ) (hR : 0 < R) : Integrable (kR R) volume :=
    memLp_one_iff_integrable.mp (hkMem R hR)
  have hkNonneg (R : ℝ) (v : GKEK.Pos d) : 0 ≤ kR R v := by
    dsimp [kR]
    split_ifs <;> positivity
  have hktime := bc_bog_kernel_bounds_time_integrals hd c ℓ ε hℓ
    (le_of_lt hε1) Q hQ omegaProfile hω_smooth hω_compact hω_support
  have hKfullbound (x y : GKEK.Pos d) (hy : y ∈ Q) :
      ‖bogovskiiKernel omegaProfile hω_smooth hω_compact x y‖ ≤ kR D (x-y) := by
    by_cases hxy : x = y
    · simp [bogovskiiKernel, kR, hxy]
    · by_cases hdist : ‖x-y‖ ≤ D
      · have hpt := bc_bog_kernel_pointwise_bound hd c ℓ hℓ Q hQ omegaProfile
          hω_smooth hω_compact hω_support hy hxy
        simpa [kR, D, Mω, hdist, sub_ne_zero.mpr hxy] using hpt
      · have hfar : Real.sqrt (d : ℝ) * ℓ < ‖x-y‖ := by
          dsimp [D] at hdist ⊢
          exact lt_of_not_ge hdist
        have hzero := bc_bog_kernel_vanishes_far c ℓ hℓ Q hQ omegaProfile
          hω_smooth hω_compact hω_support hy hfar
        simp [kR, hdist, hzero]
  have hKtruncbound (x y : GKEK.Pos d) (hy : y ∈ Q) :
      ‖Kε x y‖ ≤ kR D (x-y) := by
    by_cases hxy : x = y
    · simp [Kε, kR, hxy]
    · let F : ℝ → GKEK.Pos d := fun t =>
        (omegaProfile (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) • (t⁻¹ • (x-y))
      have hTint : Integrable F (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        bog_kernel_time_integrand_integrable hd c ℓ hℓ Q hQ omegaProfile
          hω_smooth hω_compact hω_support hy hxy (by norm_num)
      have hsub : Set.Ioo ε 1 ≤ᵐ[volume] Set.Ioo (0 : ℝ) 1 := by
        filter_upwards with t ht
        exact ⟨lt_trans hε ht.1, ht.2⟩
      have hmono := setIntegral_mono_set hTint.norm
        (Eventually.of_forall fun t => norm_nonneg (F t)) hsub
      have htime : ∫ t in Set.Ioo (0 : ℝ) 1, ‖F t‖ ∂volume ≤ kR D (x-y) := by
        simpa [F, kR, D, Mω] using hktime.1 y hy x
      calc
        ‖Kε x y‖ = ‖∫ t in Set.Icc ε 1, F t ∂volume‖ := by simp [Kε, hxy, F]
        _ ≤ ∫ t in Set.Icc ε 1, ‖F t‖ ∂volume := norm_integral_le_integral_norm _
        _ = ∫ t in Set.Ioo ε 1, ‖F t‖ ∂volume := integral_Icc_eq_integral_Ioo
        _ ≤ ∫ t in Set.Ioo (0 : ℝ) 1, ‖F t‖ ∂volume := hmono
        _ ≤ kR D (x-y) := htime
  have hKrembound (x y : GKEK.Pos d) (hy : y ∈ Q) :
      ‖Krem x y‖ ≤ kR (ε*D) (x-y) := by
    by_cases hxy : x = y
    · simp [Krem, kR, hxy]
    · have htime : ∫ t in Set.Ioo (0 : ℝ) ε,
          ‖(omegaProfile (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
            (t⁻¹ • (x-y))‖ ∂volume ≤ kR (ε*D) (x-y) := by
        simpa [kR, D, Mω] using hktime.2 y hy x
      calc
        ‖Krem x y‖ = ‖∫ t in Set.Ioo (0 : ℝ) ε,
            (omegaProfile (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
              (t⁻¹ • (x-y)) ∂volume‖ := by simp [Krem, hxy]
        _ ≤ ∫ t in Set.Ioo (0 : ℝ) ε,
            ‖(omegaProfile (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
              (t⁻¹ • (x-y))‖ ∂volume := norm_integral_le_integral_norm _
        _ ≤ kR (ε*D) (x-y) := htime
  have hKfullsm : AEStronglyMeasurable
      (fun p : GKEK.Pos d × GKEK.Pos d =>
        bogovskiiKernel omegaProfile hω_smooth hω_compact p.1 p.2)
      (volume.prod (volume.restrict Q)) :=
    (bog_kernel_joint_stronglyMeasurable omegaProfile hω_smooth hω_compact).aestronglyMeasurable
  have hKtruncsm : AEStronglyMeasurable (fun p : GKEK.Pos d × GKEK.Pos d => Kε p.1 p.2)
      (volume.prod (volume.restrict Q)) := by
    simpa [Kε] using
      (bog_interval_kernel_joint_stronglyMeasurable omegaProfile hω_smooth (Set.Icc ε 1)).aestronglyMeasurable
  have hKremsm : AEStronglyMeasurable (fun p : GKEK.Pos d × GKEK.Pos d => Krem p.1 p.2)
      (volume.prod (volume.restrict Q)) := by
    simpa [Krem] using
      (bog_interval_kernel_joint_stronglyMeasurable omegaProfile hω_smooth (Set.Ioo 0 ε)).aestronglyMeasurable
  have hFull := bog_field_memLp_two_bound Q hQmeas hQfinite f hf
    (bogovskiiKernel omegaProfile hω_smooth hω_compact) hKfullsm (kR D)
    (hkInt D hD) (hkNonneg D) hKfullbound
  have hTrunc := bog_field_memLp_two_bound Q hQmeas hQfinite f hf Kε hKtruncsm
    (kR D) (hkInt D hD) (hkNonneg D) hKtruncbound
  have hRem := bog_field_memLp_two_bound Q hQmeas hQfinite f hf Krem hKremsm
    (kR (ε*D)) (hkInt (ε*D) (mul_pos hε hD)) (hkNonneg (ε*D)) hKrembound
  have hprefactor := bog_kernel_profile_prefactor_eq hd c ℓ hℓ omegaStar omegaProfile
    hωstar_smooth hωstar_compact hωprofile_eq
  have hfactor : eLpNorm (kR D) 1 volume = ENNReal.ofReal C := by
    rw [bc_bog_kernel_radial_norm hd ℓ D hℓ hD omegaProfile hω_smooth hω_compact]
    rw [show (volume (Metric.ball (0 : GKEK.Pos d) 1)).toReal * D ^ d * Mω * D = C
      from hprefactor]
  have hfactorRem : eLpNorm (kR (ε*D)) 1 volume = ENNReal.ofReal (ε*C) := by
    rw [bc_bog_kernel_radial_norm hd ℓ (ε*D) hℓ (mul_pos hε hD)
      omegaProfile hω_smooth hω_compact]
    congr 1
    calc
      (volume (Metric.ball (0 : GKEK.Pos d) 1)).toReal * D ^ d * Mω * (ε*D) =
          ε * ((volume (Metric.ball (0 : GKEK.Pos d) 1)).toReal * D ^ d * Mω * D) := by ring
      _ = ε * C := by rw [hprefactor]
  have huMem : MemLp (bogovskiiField Q omegaProfile hω_smooth hω_compact f) 2 volume :=
    hFull.1
  have huεMem : MemLp (fun x => ∫ y in Q, f y • Kε x y ∂volume) 2 volume := hTrunc.1
  have huBound : eLpNorm (bogovskiiField Q omegaProfile hω_smooth hω_compact f) 2 volume ≤
      ENNReal.ofReal C * eLpNorm f 2 (volume.restrict Q) := by
    calc
      _ ≤ eLpNorm (kR D) 1 volume * eLpNorm f 2 (volume.restrict Q) := by
        change eLpNorm (fun x => ∫ y in Q,
          f y • bogovskiiKernel omegaProfile hω_smooth hω_compact x y ∂volume) 2 volume ≤ _
        exact hFull.2.1
      _ = _ := by rw [hfactor]
  have huεBound : eLpNorm (fun x => ∫ y in Q, f y • Kε x y ∂volume) 2 volume ≤
      ENNReal.ofReal C * eLpNorm f 2 (volume.restrict Q) := by
    calc
      _ ≤ eLpNorm (kR D) 1 volume * eLpNorm f 2 (volume.restrict Q) := hTrunc.2.1
      _ = _ := by rw [hfactor]
  have hdiffAE :
      (fun x => bogovskiiField Q omegaProfile hω_smooth hω_compact f x -
        (∫ y in Q, f y • Kε x y ∂volume)) =ᵐ[volume]
      (fun x => ∫ y in Q, f y • Krem x y ∂volume) := by
    filter_upwards [hFull.2.2.2.2, hTrunc.2.2.2.2, hRem.2.2.2.2] with x hfi hti hri
    have hsum : (∫ y in Q, f y • bogovskiiKernel omegaProfile hω_smooth hω_compact x y ∂volume) =
        ∫ y in Q, (f y • Krem x y + f y • Kε x y) ∂volume := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hQmeas] with y hy
      have hsplit := bog_kernel_trunc_split hd c ℓ hℓ Q hQ omegaProfile
        hω_smooth hω_compact hω_support hy ε hε hε1 x
      have hadd : bogovskiiKernel omegaProfile hω_smooth hω_compact x y =
          Krem x y + Kε x y := sub_eq_iff_eq_add.mp hsplit
      rw [hadd, smul_add]
    have hadd := integral_add hri hti
    calc
      _ = (∫ y in Q, f y • bogovskiiKernel omegaProfile hω_smooth hω_compact x y ∂volume) -
          (∫ y in Q, f y • Kε x y ∂volume) := rfl
      _ = (∫ y in Q, (f y • Krem x y + f y • Kε x y) ∂volume) -
          (∫ y in Q, f y • Kε x y ∂volume) := by rw [hsum]
      _ = ∫ y in Q, f y • Krem x y ∂volume := by rw [hadd]; abel
  have hdiffBound : eLpNorm (fun x => bogovskiiField Q omegaProfile hω_smooth hω_compact f x -
      (∫ y in Q, f y • Kε x y ∂volume)) 2 volume ≤
      ENNReal.ofReal (ε*C) * eLpNorm f 2 (volume.restrict Q) := by
    calc
      _ = eLpNorm (fun x => ∫ y in Q, f y • Krem x y ∂volume) 2 volume :=
        eLpNorm_congr_ae hdiffAE
      _ ≤ eLpNorm (kR (ε*D)) 1 volume * eLpNorm f 2 (volume.restrict Q) := hRem.2.1
      _ = _ := by rw [hfactorRem]
  have hgfInf : eLpNorm g ⊤ volume = eLpNorm f ⊤ (volume.restrict Q) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hQmeas.nullMeasurableSet,
      eLpNorm_norm f hf.aestronglyMeasurable]
  have hgMem : MemLp g 2 volume :=
    (memLp_indicator_iff_restrict hQmeas.nullMeasurableSet).2 hf.norm
  have hgSM := hgMem.aestronglyMeasurable
  have hkSM := (hkMem D hD).aestronglyMeasurable
  have hpq : (⊤ : ℝ≥0∞).HolderConjugate 1 := by
    simpa [ENNReal.conjExponent] using (ENNReal.HolderConjugate.conjExponent
      (p := (⊤ : ℝ≥0∞)) (by simp : (1 : ℝ≥0∞) ≤ ⊤))
  letI instBogKernelBoundsHolderConjugate : (⊤ : ℝ≥0∞).HolderConjugate 1 := hpq
  have hconv (x : GKEK.Pos d) :
      ‖(g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (kR D)) x‖ₑ ≤
        eLpNorm g ⊤ volume * eLpNorm (kR D) 1 volume := by
    have h := eNorm_convolution_le (p := (⊤ : ℝ≥0∞)) (q := (1 : ℝ≥0∞))
      (L := ContinuousLinearMap.lsmul ℝ ℝ)
      (f := g) (g := kR D) hgSM hkSM x
    simpa [ContinuousLinearMap.lsmul_apply] using h
  let H : GKEK.Pos d → ℝ := fun x => ∫ y, g y * kR D (x-y) ∂volume
  have hconvH (x : GKEK.Pos d) :
      ‖H x‖ₑ ≤ eLpNorm g ⊤ volume * eLpNorm (kR D) 1 volume := by
    change ‖(g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (kR D)) x‖ₑ ≤ _
    exact hconv x
  have hHinf : eLpNorm (fun x => ∫ y, g y * kR D (x-y) ∂volume) ⊤ volume ≤
      eLpNorm g ⊤ volume * eLpNorm (kR D) 1 volume := by
    have hHmem := hFull.2.2.2.1
    calc
      eLpNorm H ⊤ volume = eLpNormEssSup H volume := eLpNorm_exponent_top hHmem.aestronglyMeasurable
      _ ≤ eLpNorm g ⊤ volume * eLpNorm (kR D) 1 volume :=
        eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall hconvH)
  have huInf : eLpNorm (bogovskiiField Q omegaProfile hω_smooth hω_compact f) ⊤ volume ≤
      ENNReal.ofReal C * eLpNorm f ⊤ (volume.restrict Q) := by
    calc
      _ ≤ eLpNorm (fun x => ∫ y, g y * kR D (x-y) ∂volume) ⊤ volume :=
        eLpNorm_mono_ae_real huMem.aestronglyMeasurable hFull.2.2.1
      _ ≤ eLpNorm g ⊤ volume * eLpNorm (kR D) 1 volume := hHinf
      _ = _ := by rw [hgfInf, hfactor]; exact mul_comm _ _
  refine ⟨?_, ⟨?_, ⟨huBound, ⟨huεBound, ⟨hdiffBound, huInf⟩⟩⟩⟩⟩
  · exact huMem
  · simpa [Kε] using huεMem

set_option linter.unusedVariables false in
/-- (the kernel bounds step in the proof of the Bogovskii right inverse on a cube.) The Bogovskii
kernel, truncated field, support properties, and quantitative field estimates on a cube. -/
theorem bc_bog_kernel_bounds {d : ℕ} (hd : 0 < d) (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    (omegaStar omegaProfile : GKEK.Pos d → ℝ)
    (hωstar_smooth : ContDiff ℝ ∞ omegaStar)
    (hωstar_compact : HasCompactSupport omegaStar)
    (hωstar_support : tsupport omegaStar ⊆ Metric.ball (0 : GKEK.Pos d) (1 / 2))
    (hωstar_unit : ∫ x, omegaStar x ∂volume = 1)
    (hωprofile_eq : omegaProfile =
      fun x => (1 / ℓ) ^ d * omegaStar ((1 / ℓ) • (x-c)))
    (hω_smooth : ContDiff ℝ ∞ omegaProfile)
    (hω_compact : HasCompactSupport omegaProfile)
    (hω_support : tsupport omegaProfile ⊆ Metric.ball c (ℓ / 2))
    (f : GKEK.Pos d → ℝ) (hf : MemLp f 2 (volume.restrict Q))
    (ε : ℝ) (hε : 0 < ε) (hε_one : ε < 1) :
    let D := Real.sqrt (d : ℝ) * ℓ
    let Mω := sSup (Set.range (fun x => ‖omegaProfile x‖))
    let Mstar := sSup (Set.range (fun x => ‖omegaStar x‖))
    let Aω := (volume (Metric.ball (0 : GKEK.Pos d) 1)).toReal *
      (d : ℝ) ^ ((d : ℝ) / 2 + 1 / 2) * Mstar
    let C := Aω * ℓ
    let u := bogovskiiField Q omegaProfile hω_smooth hω_compact f
    let Gε : GKEK.Pos d → GKEK.Pos d → GKEK.Pos d := fun x y => if x = y then 0 else
      ∫ t in Set.Icc ε 1,
        (omegaProfile (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x-y)) ∂volume
    let uε : GKEK.Pos d → GKEK.Pos d := fun x =>
      ∫ y in Q, f y • Gε x y ∂volume
    let kR : ℝ → GKEK.Pos d → ℝ := fun R v =>
      if 0 < ‖v‖ ∧ ‖v‖ ≤ R then
        D ^ d / d * Mω * ‖v‖ ^ (1 - (d : ℝ)) else 0
    (∀ y ∈ Q, ∀ z ∈ tsupport omegaProfile, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) • y + t • z ∈ Q) ∧
    (∀ K, IsCompact K → K ⊆ Q →
      IsCompact (Set.image
        (fun p : ℝ × (GKEK.Pos d × GKEK.Pos d) =>
          (1 - p.1) • p.2.1 + p.1 • p.2.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ (K ×ˢ tsupport omegaProfile))) ∧
      Set.image (fun p : ℝ × (GKEK.Pos d × GKEK.Pos d) =>
        (1 - p.1) • p.2.1 + p.1 • p.2.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ (K ×ˢ tsupport omegaProfile)) ⊆ Q) ∧
    (∀ y ∈ Q, ∀ x, x ≠ y →
      ‖bogovskiiKernel omegaProfile hω_smooth hω_compact x y‖ ≤
        D ^ d / d * Mω * ‖x-y‖ ^ (1 - (d : ℝ))) ∧
    (∀ y ∈ Q, ∀ x, D < ‖x-y‖ →
      bogovskiiKernel omegaProfile hω_smooth hω_compact x y = 0) ∧
    (∀ y ∈ Q, ∀ x,
      ∫ t in Set.Ioo (0 : ℝ) 1,
        ‖(omegaProfile (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x-y))‖ ∂volume ≤ kR D (x-y)) ∧
    (∀ y ∈ Q, ∀ x,
      ∫ t in Set.Ioo (0 : ℝ) ε,
        ‖(omegaProfile (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x-y))‖ ∂volume ≤ kR (ε*D) (x-y)) ∧
    (∀ R : ℝ, 0 < R → eLpNorm (kR R) 1 volume =
      ENNReal.ofReal ((volume (Metric.ball (0 : GKEK.Pos d) 1)).toReal *
        D ^ d * Mω * R)) ∧
    (∀ᵐ x ∂volume, IntegrableOn
      (fun y => f y • bogovskiiKernel omegaProfile hω_smooth hω_compact x y) Q volume) ∧
    tsupport u ⊆ closure Q ∧
    tsupport uε ⊆ closure Q ∧
    MemLp u 2 volume ∧ MemLp uε 2 volume ∧
    eLpNorm u 2 volume ≤ ENNReal.ofReal C * eLpNorm f 2 (volume.restrict Q) ∧
    eLpNorm uε 2 volume ≤ ENNReal.ofReal C * eLpNorm f 2 (volume.restrict Q) ∧
    eLpNorm (fun x => u x - uε x) 2 volume ≤
      ENNReal.ofReal (ε*C) * eLpNorm f 2 (volume.restrict Q) ∧
    eLpNorm u ⊤ volume ≤ ENNReal.ofReal C * eLpNorm f ⊤ (volume.restrict Q) ∧
    ((HasCompactSupport f ∧ tsupport f ⊆ Q) →
      IsCompact (tsupport u) ∧ tsupport u ⊆ Q ∧
      IsCompact (tsupport uε) ∧ tsupport uε ⊆ Q) ∧
    Mω = (1 / ℓ) ^ d * Mstar ∧ C = Aω * ℓ := by
  dsimp only
  have hgeometry := bc_bog_kernel_bounds_geometry c ℓ Q hQ omegaProfile
    hω_compact hω_support
  have hpoint : ∀ y ∈ Q, ∀ x, x ≠ y →
      ‖bogovskiiKernel omegaProfile hω_smooth hω_compact x y‖ ≤
        (Real.sqrt (d : ℝ) * ℓ) ^ d / d *
          sSup (Set.range fun z => ‖omegaProfile z‖) * ‖x-y‖ ^ (1 - (d : ℝ)) := by
    intro y hy x hxy
    exact bc_bog_kernel_pointwise_bound hd c ℓ hℓ Q hQ omegaProfile
      hω_smooth hω_compact hω_support hy hxy
  have htime := bc_bog_kernel_bounds_time_integrals hd c ℓ ε hℓ hε_one.le
    Q hQ omegaProfile hω_smooth hω_compact hω_support
  have hfield := bog_kernel_field_norm_estimates hd c ℓ hℓ Q hQ omegaStar
    omegaProfile hωstar_smooth hωstar_compact hωprofile_eq hω_smooth hω_compact
    hω_support f hf ε hε hε_one
  have hsupport := bc_bog_kernel_bounds_field_support c ℓ ε hε Q hQ omegaProfile
    hω_smooth hω_compact hω_support f
  have hcompact := bc_bog_kernel_bounds_compact_support c ℓ ε hε Q hQ omegaProfile
    hω_smooth hω_compact hω_support f
  have hscale := bc_bog_kernel_profile_sup_scale c ℓ hℓ omegaStar omegaProfile
    hωstar_smooth hωstar_compact hωprofile_eq
  refine ⟨hgeometry.1, ⟨hgeometry.2, ⟨hpoint, ?_⟩⟩⟩
  repeat' constructor
  · intro y hy x hfar
    exact bc_bog_kernel_vanishes_far c ℓ hℓ Q hQ omegaProfile
      hω_smooth hω_compact hω_support hy hfar
  · exact htime.1
  · exact htime.2
  · intro R hR
    exact bc_bog_kernel_radial_norm hd ℓ R hℓ hR omegaProfile hω_smooth hω_compact
  · exact bc_bog_kernel_bounds_integrable_ae hd c ℓ hℓ Q hQ omegaProfile
      hω_smooth hω_compact hω_support f hf
  · exact hsupport.1
  · exact hsupport.2
  · exact hfield.1
  · exact hfield.2.1
  · exact hfield.2.2.1
  · exact hfield.2.2.2.1
  · exact hfield.2.2.2.2.1
  · exact hfield.2.2.2.2.2
  · exact hcompact
  · exact hscale

end GKEK.Internal.Wells
