/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.MomentumSobolev
public import GeometricKineticEK.Helper.Wells.EqThermalRescaled.TestDerivatives
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Time pairing for mollified kinetic evolutions
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal NNReal

set_option linter.style.haveILetI false

namespace GKEK.Internal.Cauchy

private theorem mollifiedEndpointsTimePairing_slice {d : ℕ} {T : ℝ}
    (hT : 0 < T) (K : Set (Phase d)) (x : Phase d)
    (v D : ℝ × Phase d → ℝ)
    (hD : IntervalIntegrable (fun t => D (t, x)) volume 0 T)
    (hprimitive : ∀ t ∈ Icc 0 T,
      v (t, x) = v (0, x) + ∫ s in Icc (0 : ℝ) t, D (s, x) ∂volume)
    (ψ : ℝ × Phase d → ℝ) (hψ : IsSmoothCompactTimePhaseTest ψ)
    (hs : tsupport ψ ⊆ Ioo 0 T ×ˢ K) :
    (∫ t in Ioo 0 T, v (t, x) * (-dT ψ (t, x)) ∂volume) =
      ∫ t in Ioo 0 T, D (t, x) * ψ (t, x) ∂volume := by
  classical
  let ψx : ℝ → ℝ := fun t => ψ (t, x)
  let V : ℝ → ℝ := fun t => v (0, x) + ∫ s in (0 : ℝ)..t, D (s, x) ∂volume
  have h0T : 0 ≤ T := hT.le
  have hzero : (0 : ℝ) ∈ uIcc 0 T := by
    rw [uIcc_of_le h0T]
    exact left_mem_Icc.mpr h0T
  have hP : AbsolutelyContinuousOnInterval
      (fun t => ∫ s in (0 : ℝ)..t, D (s, x) ∂volume) 0 T :=
    hD.absolutelyContinuousOnInterval_intervalIntegral hzero
  have hconstL : LipschitzOnWith 0 (fun _ : ℝ => v (0, x)) (uIcc 0 T) := by
    intro s hs t ht
    simp
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => v (0, x)) 0 T :=
    hconstL.absolutelyContinuousOnInterval
  have hVAC : AbsolutelyContinuousOnInterval V 0 T := by
    have hsum := hconst.add hP
    simpa only [V, AbsolutelyContinuousOnInterval, dist_eq_norm, Pi.add_apply] using hsum
  have hVeq : ∀ t ∈ Icc 0 T, V t = v (t, x) := by
    intro t ht
    have hint : (∫ s in (0 : ℝ)..t, D (s, x) ∂volume) =
        ∫ s in Icc 0 t, D (s, x) ∂volume := by
      rw [intervalIntegral.integral_of_le ht.1]
      exact (integral_Icc_eq_integral_Ioc).symm
    change v (0, x) + (∫ s in (0 : ℝ)..t, D (s, x) ∂volume) = v (t, x)
    rw [hint]
    exact (hprimitive t ht).symm
  have hψxSmoothInf : ContDiff ℝ ∞ ψx := by
    have hmap : ContDiff ℝ ∞ (fun t : ℝ => (t, x)) :=
      contDiff_id.prodMk (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => x))
    have h := hψ.1.comp hmap
    change ContDiff ℝ ∞ (ψ ∘ fun t : ℝ => (t, x))
    exact h
  have hψx : ContDiff ℝ 1 ψx := hψxSmoothInf.of_le (by norm_num)
  have hψderivCont : ContinuousOn (deriv ψx) (Icc 0 T) :=
    (hψx.continuous_deriv (by norm_num)).continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hψderivCont
  have hCnonneg : 0 ≤ C := by
    have hCa := hC 0 (left_mem_Icc.mpr h0T)
    exact (norm_nonneg _).trans hCa
  let c : ℝ≥0 := ⟨C, hCnonneg⟩
  have hψdiff : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ ψx t := by
    intro t ht
    exact (hψx.differentiable (by norm_num)).differentiableAt
  have hψbound : ∀ t ∈ Icc 0 T, ‖deriv ψx t‖₊ ≤ c := by
    intro t ht
    exact_mod_cast hC t ht
  have hψlipIcc : LipschitzOnWith c ψx (Icc 0 T) :=
    Convex.lipschitzOnWith_of_nnNorm_deriv_le hψdiff hψbound (convex_Icc 0 T)
  have hψlip : LipschitzOnWith c ψx (uIcc 0 T) := by
    convert hψlipIcc using 1
    exact uIcc_of_le h0T
  have hψAC : AbsolutelyContinuousOnInterval ψx 0 T := hψlip.absolutelyContinuousOnInterval
  have hψzero (t : ℝ) (ht : t = 0 ∨ t = T) : ψx t = 0 := by
    by_contra hne
    have hsupp : (t, x) ∈ Function.support ψ := Function.mem_support.mpr hne
    have hts : (t, x) ∈ tsupport ψ := subset_tsupport _ hsupp
    have hrect := hs hts
    rcases ht with ht0 | htT
    · subst t
      exact (by simp [Set.mem_prod, Set.mem_Ioo] : (0, x) ∉ Ioo 0 T ×ˢ K) hrect
    · subst t
      exact (by simp [Set.mem_prod, Set.mem_Ioo] : (T, x) ∉ Ioo 0 T ×ˢ K) hrect
  have hψ0 : ψx 0 = 0 := hψzero 0 (Or.inl rfl)
  have hψT : ψx T = 0 := hψzero T (Or.inr rfl)
  have hVderiv : ∀ᵐ t ∂volume, t ∈ uIoc 0 T → deriv V t = D (t, x) := by
    have hderiv := hD.ae_hasDerivAt_integral
    filter_upwards [hderiv] with t ht htI
    have htcc : t ∈ uIcc 0 T := uIoc_subset_uIcc htI
    have hderiv' := ht htcc 0 hzero
    have hderivV : HasDerivAt V (D (t, x)) t := by
      have h := hderiv'.const_add (v (0, x))
      simpa [V, add_comm] using h
    exact hderivV.deriv
  have hparts := hVAC.integral_mul_deriv_eq_deriv_mul hψAC
  have hpartsZero :
      (∫ t in (0 : ℝ)..T, V t * deriv ψx t ∂volume) =
        -(∫ t in (0 : ℝ)..T, deriv V t * ψx t ∂volume) := by
    simpa [hψ0, hψT] using hparts
  have hpartsSign :
      (∫ t in (0 : ℝ)..T, V t * (-deriv ψx t) ∂volume) =
        ∫ t in (0 : ℝ)..T, deriv V t * ψx t ∂volume := by
    calc
      _ = -(∫ t in (0 : ℝ)..T, V t * deriv ψx t ∂volume) := by
        rw [← intervalIntegral.integral_neg]
        apply intervalIntegral.integral_congr
        intro t ht
        ring
      _ = _ := by rw [hpartsZero]; simp
  have hreplace :
      (∫ t in (0 : ℝ)..T, deriv V t * ψx t ∂volume) =
        ∫ t in (0 : ℝ)..T, D (t, x) * ψx t ∂volume := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hVderiv] with t ht
    intro htI
    rw [ht htI]
  calc
    (∫ t in Ioo 0 T, v (t, x) * (-dT ψ (t, x)) ∂volume) =
        ∫ t in (0 : ℝ)..T, v (t, x) * (-deriv ψx t) ∂volume := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h0T]
      congr 1
    _ = ∫ t in (0 : ℝ)..T, V t * (-deriv ψx t) ∂volume := by
      apply intervalIntegral.integral_congr
      intro t ht
      have htIcc : t ∈ Icc 0 T := by simpa [uIcc_of_le h0T] using ht
      change v (t, x) * (-deriv ψx t) = V t * (-deriv ψx t)
      rw [← hVeq t htIcc]
    _ = ∫ t in (0 : ℝ)..T, D (t, x) * ψx t ∂volume := hpartsSign.trans hreplace
    _ = ∫ t in Ioo 0 T, D (t, x) * ψ (t, x) ∂volume := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h0T]

/-- **The mollified endpoints step in the proof of Lemma (ca:lem:pde-kinetic-evolution).** The time
integration-by-parts identity for a fixed spatial slice, integrated over a compact phase set. -/
theorem mollifiedEndpointsTimePairing {d : ℕ} (T : ℝ) (hT : 0 < T) (K : Set (Phase d))
    (hK : IsCompact K) (v D : ℝ × Phase d → ℝ)
    (hv : MemLp v 2 (volume.restrict (Ioo 0 T ×ˢ K)))
    (hD : MemLp D 2 (volume.restrict (Ioo 0 T ×ˢ K)))
    (hprimitive : ∀ x ∈ K,
      IntervalIntegrable (fun t => D (t, x)) volume 0 T ∧
        ∀ t ∈ Icc 0 T,
          v (t, x) = v (0, x) + ∫ s in Icc (0 : ℝ) t, D (s, x) ∂volume)
    (ψ : ℝ × Phase d → ℝ) (hψ : IsSmoothCompactTimePhaseTest ψ)
    (hs : tsupport ψ ⊆ Ioo 0 T ×ˢ K) :
    IntegrableOn (fun z => v z * (-dT ψ z)) (Ioo 0 T ×ˢ K) (volume.prod volume) ∧
      (∫ z in Ioo 0 T ×ˢ K, v z * (-dT ψ z) ∂(volume.prod volume)) =
        ∫ z in Ioo 0 T ×ˢ K, D z * ψ z ∂(volume.prod volume) := by
  classical
  let μT : Measure ℝ := volume.restrict (Ioo 0 T)
  let μK : Measure (Phase d) := volume.restrict K
  let μTK : Measure (ℝ × Phase d) := μT.prod μK
  let fL : ℝ × Phase d → ℝ := fun z => v z * (-dT ψ z)
  let fR : ℝ × Phase d → ℝ := fun z => D z * ψ z
  letI instCauchyMollifiedEndpointsTimePairingFiniteK : IsFiniteMeasure μK := by
    refine ⟨?_⟩
    simpa [μK] using hK.measure_lt_top
  letI instCauchyMollifiedEndpointsTimePairingFiniteProduct : IsFiniteMeasure μTK := inferInstance
  have hmemV : MemLp v 2 μTK := by
    change MemLp v 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K))
    rw [Measure.prod_restrict]
    exact hv
  have hmemD : MemLp D 2 μTK := by
    change MemLp D 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K))
    rw [Measure.prod_restrict]
    exact hD
  have hvInt : Integrable v μTK := hmemV.integrable (by norm_num)
  have hDInt : Integrable D μTK := hmemD.integrable (by norm_num)
  have hderivs := GKEK.Internal.Wells.thermal_test_derivatives ψ hψ.1
  have hdTSmooth : ContDiff ℝ ∞ (dT ψ) := hderivs.1.1
  have hdTSupport : tsupport (dT ψ) ⊆ tsupport ψ := hderivs.1.2
  have hψCompact : IsCompact (tsupport ψ) := hψ.2
  have hdTCompact : HasCompactSupport (dT ψ) := by
    change IsCompact (tsupport (dT ψ))
    exact IsCompact.of_isClosed_subset hψCompact (isClosed_tsupport _) hdTSupport
  have hdTBounded := hdTSmooth.continuous.bounded_above_of_compact_support hdTCompact
  obtain ⟨CD, hCD⟩ := hdTBounded
  have hψBounded := hψ.1.continuous.bounded_above_of_compact_support hψ.2
  obtain ⟨Cψ, hCψ⟩ := hψBounded
  have hleftInt : Integrable fL μTK := by
    apply hvInt.mul_bdd (hdTSmooth.continuous.measurable.neg.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun z => by
      simpa [fL] using hCD z
  have hrightInt : Integrable fR μTK := by
    apply hDInt.mul_bdd (hψ.1.continuous.measurable.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun z => by
      simpa [fR] using hCψ z
  have hleftOn : IntegrableOn fL (Ioo 0 T ×ˢ K) (volume.prod volume) := by
    change Integrable fL ((volume.prod volume).restrict (Ioo 0 T ×ˢ K))
    rw [← Measure.prod_restrict]
    exact hleftInt
  have hrightOn : IntegrableOn fR (Ioo 0 T ×ˢ K) (volume.prod volume) := by
    change Integrable fR ((volume.prod volume).restrict (Ioo 0 T ×ˢ K))
    rw [← Measure.prod_restrict]
    exact hrightInt
  have hleftFubini :
      (∫ z in Ioo 0 T ×ˢ K, fL z ∂(volume.prod volume)) =
        ∫ x in K, ∫ t in Ioo 0 T, fL (t, x) ∂volume ∂volume := by
    rw [← Measure.prod_restrict]
    rw [integral_prod_symm fL hleftInt]
  have hrightFubini :
      (∫ z in Ioo 0 T ×ˢ K, fR z ∂(volume.prod volume)) =
        ∫ x in K, ∫ t in Ioo 0 T, fR (t, x) ∂volume ∂volume := by
    rw [← Measure.prod_restrict]
    rw [integral_prod_symm fR hrightInt]
  have hsliceIntegrated :
      (∫ x in K, ∫ t in Ioo 0 T, fL (t, x) ∂volume ∂volume) =
        ∫ x in K, ∫ t in Ioo 0 T, fR (t, x) ∂volume ∂volume := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact mollifiedEndpointsTimePairing_slice hT K x v D
      (hprimitive x hx).1 (hprimitive x hx).2 ψ hψ hs
  refine ⟨hleftOn, ?_⟩
  change (∫ z in Ioo 0 T ×ˢ K, fL z ∂(volume.prod volume)) =
    ∫ z in Ioo 0 T ×ˢ K, fR z ∂(volume.prod volume)
  rw [hleftFubini, hrightFubini, hsliceIntegrated]

end GKEK.Internal.Cauchy

end
