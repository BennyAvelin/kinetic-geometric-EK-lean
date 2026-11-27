/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Helper.Assembly.Defs

/-!
# Assembly cusp modulus

Continuity and small-o properties of the continuous envelope used in the cusp argument.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval

namespace GKEK.Internal.Assembly

private def cuspModulusExtension (ω : ℝ → ℝ) (x : ℝ) : ℝ := ω (max 0 x)

private theorem cuspModulusExtension_monotone (ω : ℝ → ℝ)
    (hω : MonotoneOn ω (Set.Ici 0)) : Monotone (cuspModulusExtension ω) := by
  intro x y hxy
  exact hω (show max 0 x ∈ Ici 0 from le_max_left 0 x)
    (show max 0 y ∈ Ici 0 from le_max_left 0 y) (max_le_max_left 0 hxy)

private theorem cuspModulus_extension_intervalIntegrable (ω : ℝ → ℝ)
    (hω : MonotoneOn ω (Set.Ici 0)) (a b : ℝ) :
    IntervalIntegrable (cuspModulusExtension ω) volume a b := by
  have hm := cuspModulusExtension_monotone ω hω
  have hmono : MonotoneOn (cuspModulusExtension ω) (Set.uIcc a b) := hm.monotoneOn _
  have hint : IntegrableOn (cuspModulusExtension ω) (Set.uIcc a b) volume :=
    hmono.integrableOn_isCompact isCompact_uIcc
  exact hint.intervalIntegrable

private theorem cuspModulus_integrand_intervalIntegrable (ω : ℝ → ℝ)
    (hω : MonotoneOn ω (Set.Ici 0)) (t : ℝ) (ht : 0 ≤ t) :
    IntervalIntegrable (fun u : ℝ => ω (t * u)) volume 1 2 := by
  have hmono : MonotoneOn (fun u : ℝ => ω (t * u)) (Set.Icc 1 2) := by
    intro u hu v hv huv
    have hu' : 1 ≤ u := hu.1
    have hv' : 1 ≤ v := hv.1
    exact hω (show t * u ∈ Ici 0 from mul_nonneg ht (by linarith))
      (show t * v ∈ Ici 0 from mul_nonneg ht (by linarith))
      (mul_le_mul_of_nonneg_left huv ht)
  have hint : IntegrableOn (fun u : ℝ => ω (t * u)) (Set.uIcc 1 2) volume := by
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    exact hmono.integrableOn_isCompact isCompact_Icc
  exact hint.intervalIntegrable

private theorem cuspModulusEnvelope_eq_uIntegral (ω : ℝ → ℝ) (t : ℝ) (ht : 0 < t) :
    cuspModulusEnvelope ω t = ∫ u in (1 : ℝ)..2, ω (t * u) := by
  unfold cuspModulusEnvelope
  split_ifs
  · rw [integral_Icc_eq_integral_Ioc]
    rw [← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]

private theorem cuspModulusEnvelope_eq_scaledIntegral (ω : ℝ → ℝ) (t : ℝ)
    (ht : 0 < t) :
    cuspModulusEnvelope ω t = (∫ x in t..2 * t, cuspModulusExtension ω x) / t := by
  rw [cuspModulusEnvelope_eq_uIntegral ω t ht]
  have hcongr : (∫ u in (1 : ℝ)..2, ω (t * u)) =
      ∫ u in (1 : ℝ)..2, cuspModulusExtension ω (u * t) := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' : 1 ≤ u ∧ u ≤ 2 := by
      simpa [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hu
    change ω (t * u) = ω (max 0 (u * t))
    congr 1
    rw [max_eq_right (mul_nonneg (by linarith [hu'.1]) (le_of_lt ht))]
    ring
  rw [hcongr]
  rw [intervalIntegral.integral_comp_mul_right (f := cuspModulusExtension ω) ht.ne']
  simp [smul_eq_mul, div_eq_mul_inv, mul_comm]

private theorem cuspModulusEnvelope_nonneg (ω : ℝ → ℝ) (hω : ∀ t ≥ 0, 0 ≤ ω t)
    (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ cuspModulusEnvelope ω t := by
  by_cases ht0 : t = 0
  · simp [cuspModulusEnvelope, ht0]
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  rw [cuspModulusEnvelope_eq_uIntegral ω t htpos]
  exact intervalIntegral.integral_nonneg (by norm_num) fun u hu =>
    hω (t * u) (mul_nonneg (le_of_lt htpos) (by linarith [hu.1]))

private theorem cuspModulusEnvelope_lower (ω : ℝ → ℝ)
    (hzero : ω 0 = 0)
    (hmono : MonotoneOn ω (Set.Ici 0)) (t : ℝ) (ht : 0 ≤ t) :
    ω t ≤ cuspModulusEnvelope ω t := by
  by_cases ht0 : t = 0
  · simp [cuspModulusEnvelope, ht0, hzero]
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  rw [cuspModulusEnvelope_eq_uIntegral ω t htpos]
  have hint := cuspModulus_integrand_intervalIntegrable ω hmono t ht
  have hconst : IntervalIntegrable (fun _ : ℝ => ω t) volume 1 2 := by simp
  have hle := intervalIntegral.integral_mono_on (a := (1 : ℝ)) (b := 2) (by norm_num)
    hconst hint fun u hu => by
      have hu1 : 0 ≤ u - 1 := by linarith [hu.1]
      have htu : t ≤ t * u := by nlinarith [mul_nonneg ht hu1]
      exact hmono (show t ∈ Ici 0 from le_of_lt htpos)
        (show t * u ∈ Ici 0 from mul_nonneg (le_of_lt htpos) (by linarith [hu.1])) htu
  have hle' : ω t ≤ ∫ u in (1 : ℝ)..2, ω (t * u) := by
    norm_num at hle
    exact hle
  exact hle'

private theorem cuspModulusEnvelope_upper (ω : ℝ → ℝ) (hω : ∀ t ≥ 0, 0 ≤ ω t)
    (hmono : MonotoneOn ω (Set.Ici 0)) (t : ℝ) (ht : 0 ≤ t) :
    cuspModulusEnvelope ω t ≤ ω (2 * t) := by
  by_cases ht0 : t = 0
  · simp [cuspModulusEnvelope, ht0, hω 0 le_rfl]
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  rw [cuspModulusEnvelope_eq_uIntegral ω t htpos]
  have hint := cuspModulus_integrand_intervalIntegrable ω hmono t ht
  have hconst : IntervalIntegrable (fun _ : ℝ => ω (2 * t)) volume 1 2 := by simp
  have hle := intervalIntegral.integral_mono_on (a := (1 : ℝ)) (b := 2) (by norm_num)
    hint hconst fun u hu => by
      have hu2 : 0 ≤ 2 - u := by linarith [hu.2]
      have htu : t * u ≤ 2 * t := by nlinarith [mul_nonneg ht hu2]
      exact hmono (show t * u ∈ Ici 0 from mul_nonneg ht (by linarith [hu.1]))
        (show 2 * t ∈ Ici 0 from mul_nonneg (by norm_num) ht) htu
  have hle' : (∫ u in (1 : ℝ)..2, ω (t * u)) ≤ ω (2 * t) := by
    norm_num at hle
    exact hle
  exact hle'

private theorem cuspModulusEnvelope_monotone (ω : ℝ → ℝ)
    (hω : ∀ t ≥ 0, 0 ≤ ω t) (hmono : MonotoneOn ω (Set.Ici 0)) :
    MonotoneOn (cuspModulusEnvelope ω) (Set.Ici 0) := by
  intro a ha b hb hab
  by_cases ha0 : a = 0
  · subst a
    simpa [cuspModulusEnvelope] using cuspModulusEnvelope_nonneg ω hω b hb
  have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  by_cases hb0 : b = 0
  · have haeq : a = 0 := le_antisymm (by simpa [hb0] using hab) ha
    exact False.elim (ha0 haeq)
  have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  rw [cuspModulusEnvelope_eq_uIntegral ω a hapos,
    cuspModulusEnvelope_eq_uIntegral ω b hbpos]
  have hintA := cuspModulus_integrand_intervalIntegrable ω hmono a ha
  have hintB := cuspModulus_integrand_intervalIntegrable ω hmono b hb
  exact intervalIntegral.integral_mono_on (a := (1 : ℝ)) (b := 2) (by norm_num)
    hintA hintB fun u hu => by
      have hu0 : 0 ≤ u := by linarith [hu.1]
      exact hmono (show a * u ∈ Ici 0 from mul_nonneg ha hu0)
        (show b * u ∈ Ici 0 from mul_nonneg hb hu0)
        (mul_le_mul_of_nonneg_right hab hu0)

private def cuspModulusPrimitive (ω : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..x, cuspModulusExtension ω u

private theorem cuspModulusPrimitive_continuous (ω : ℝ → ℝ)
    (hmono : MonotoneOn ω (Set.Ici 0)) : Continuous (cuspModulusPrimitive ω) := by
  exact intervalIntegral.continuous_primitive
    (cuspModulus_extension_intervalIntegrable ω hmono) 0

private theorem cuspModulusEnvelope_eq_primitive_div (ω : ℝ → ℝ)
    (hmono : MonotoneOn ω (Set.Ici 0)) (t : ℝ) (ht : 0 < t) :
    cuspModulusEnvelope ω t =
      (cuspModulusPrimitive ω (2 * t) - cuspModulusPrimitive ω t) / t := by
  rw [cuspModulusEnvelope_eq_scaledIntegral ω t ht]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (cuspModulus_extension_intervalIntegrable ω hmono 0 t)
    (cuspModulus_extension_intervalIntegrable ω hmono t (2 * t))
  have hsplit' : cuspModulusPrimitive ω t +
      (∫ x in t..(2 * t), cuspModulusExtension ω x) =
      cuspModulusPrimitive ω (2 * t) := by
    simpa [cuspModulusPrimitive] using hsplit
  have hint_eq : (∫ x in t..(2 * t), cuspModulusExtension ω x) =
      cuspModulusPrimitive ω (2 * t) - cuspModulusPrimitive ω t := by
    linarith [hsplit']
  rw [hint_eq]

private theorem cuspModulus_modulus_tendsto_zero (ω : ℝ → ℝ)
    (hzero : ω 0 = 0)
    (hsmall : Tendsto (fun t : ℝ => ω t / t) (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    Tendsto ω (nhdsWithin 0 (Ici 0)) (nhds 0) := by
  have hid : Tendsto (fun t : ℝ => t) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (fun t : ℝ => ω t / t * t)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using hsmall.mul hid
  have hpos : Tendsto ω (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    apply Filter.Tendsto.congr' ?_ hmul
    filter_upwards [show ∀ᶠ t in nhdsWithin 0 (Ioi 0), t ∈ Ioi 0 from self_mem_nhdsWithin]
      with t ht
    field_simp [ne_of_gt ht]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hev := (Metric.tendsto_nhds.mp hpos) ε hε
  change {t | dist (ω t) 0 < ε} ∈ nhdsWithin 0 (Ioi 0) at hev
  obtain ⟨u, huopen, h0u, hu⟩ := mem_nhdsWithin.mp hev
  apply mem_nhdsWithin.mpr
  refine ⟨u, huopen, h0u, ?_⟩
  intro t ⟨htu, ht⟩
  by_cases ht0 : t = 0
  · simpa [ht0, hzero] using hε
  · exact hu ⟨htu, lt_of_le_of_ne ht (Ne.symm ht0)⟩

private theorem cuspModulus_scale_tendsto_positive :
    Tendsto (fun t : ℝ => 2 * t) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hc : ContinuousAt (fun t : ℝ => 2 * t) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [show ∀ᶠ t in nhdsWithin 0 (Ioi 0), t ∈ Ioi 0 from self_mem_nhdsWithin]
      with t ht
    exact mul_pos (by norm_num) ht

private theorem cuspModulus_scale_tendsto_nonneg :
    Tendsto (fun t : ℝ => 2 * t) (nhdsWithin 0 (Ici 0)) (nhdsWithin 0 (Ici 0)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hc : ContinuousAt (fun t : ℝ => 2 * t) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [show ∀ᶠ t in nhdsWithin 0 (Ici 0), t ∈ Ici 0 from self_mem_nhdsWithin]
      with t ht
    exact mul_nonneg (by norm_num) ht

/-- The continuous nondecreasing modulus envelope. The average envelope is continuous on the
nonnegative half-line, nonnegative, nondecreasing, majorizes the original modulus, and preserves its
little-o behavior at zero. -/
theorem cuspModulus (modulus : ℝ → ℝ)
    (hmodulus : ∀ t ≥ 0, 0 ≤ modulus t)
    (hmono : MonotoneOn modulus (Set.Ici 0))
    (hzero : modulus 0 = 0)
    (hsmall : Filter.Tendsto (fun t : ℝ => modulus t / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    ContinuousOn (cuspModulusEnvelope modulus) (Set.Ici 0) ∧
      (∀ t ≥ 0, 0 ≤ cuspModulusEnvelope modulus t) ∧
      MonotoneOn (cuspModulusEnvelope modulus) (Set.Ici 0) ∧
      (∀ t ≥ 0, modulus t ≤ cuspModulusEnvelope modulus t) ∧
      Filter.Tendsto (fun t : ℝ => cuspModulusEnvelope modulus t / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hupper := cuspModulusEnvelope_upper modulus hmodulus hmono
  have hnonneg := cuspModulusEnvelope_nonneg modulus hmodulus
  have hmodcont := cuspModulus_modulus_tendsto_zero modulus hzero hsmall
  have henv0 : Tendsto (cuspModulusEnvelope modulus)
      (nhdsWithin 0 (Ici 0)) (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (hmodcont.comp cuspModulus_scale_tendsto_nonneg)
    · filter_upwards [show ∀ᶠ t in nhdsWithin 0 (Ici 0), t ∈ Ici 0 from self_mem_nhdsWithin]
        with t ht
      exact hnonneg t ht
    · filter_upwards [show ∀ᶠ t in nhdsWithin 0 (Ici 0), t ∈ Ici 0 from self_mem_nhdsWithin]
        with t ht
      exact hupper t ht
  have hprimitive := cuspModulusPrimitive_continuous modulus hmono
  have hquotient : ContinuousOn
      (fun t : ℝ => (cuspModulusPrimitive modulus (2 * t) -
        cuspModulusPrimitive modulus t) / t) (Ioi 0) := by
    have hnum : Continuous fun t : ℝ =>
        cuspModulusPrimitive modulus (2 * t) - cuspModulusPrimitive modulus t := by
      fun_prop
    exact hnum.continuousOn.div continuousOn_id (fun t ht => ne_of_gt ht)
  have hcont : ContinuousOn (cuspModulusEnvelope modulus) (Ici 0) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst t
      change Tendsto (cuspModulusEnvelope modulus)
        (nhdsWithin 0 (Ici 0)) (nhds (cuspModulusEnvelope modulus 0))
      simpa [cuspModulusEnvelope, hzero] using henv0
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hqAt : ContinuousAt
          (fun x : ℝ => (cuspModulusPrimitive modulus (2 * x) -
            cuspModulusPrimitive modulus x) / x) t :=
        hquotient.continuousAt (isOpen_Ioi.mem_nhds htpos)
      have hEq :
          (fun x : ℝ => cuspModulusEnvelope modulus x) =ᶠ[nhdsWithin t (Ici 0)]
            (fun x => (cuspModulusPrimitive modulus (2 * x) -
              cuspModulusPrimitive modulus x) / x) := by
        have hxpos : ∀ᶠ x in nhdsWithin t (Ici 0), x ∈ Ioi 0 := by
          have hopen : ∀ᶠ x in nhds t, x ∈ Ioi 0 := isOpen_Ioi.mem_nhds htpos
          exact hopen.filter_mono nhdsWithin_le_nhds
        filter_upwards [hxpos] with x hxt
        exact cuspModulusEnvelope_eq_primitive_div modulus hmono x hxt
      change Tendsto (fun x : ℝ => cuspModulusEnvelope modulus x)
        (nhdsWithin t (Ici 0)) (nhds (cuspModulusEnvelope modulus t))
      rw [cuspModulusEnvelope_eq_primitive_div modulus hmono t htpos]
      exact Filter.Tendsto.congr' hEq.symm (hqAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hsmall₂ := hsmall.comp cuspModulus_scale_tendsto_positive
  have hupperLimit : Tendsto
      (fun t : ℝ => 2 * (modulus (2 * t) / (2 * t)))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using hsmall₂.const_mul 2
  have hratio : Filter.Tendsto
      (fun t : ℝ => cuspModulusEnvelope modulus t / t)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupperLimit
    · filter_upwards [show ∀ᶠ t in nhdsWithin 0 (Ioi 0), t ∈ Ioi 0 from self_mem_nhdsWithin]
        with t ht
      exact div_nonneg (hnonneg t (le_of_lt ht)) (le_of_lt ht)
    · filter_upwards [show ∀ᶠ t in nhdsWithin 0 (Ioi 0), t ∈ Ioi 0 from self_mem_nhdsWithin]
        with t ht
      have hle := hupper t (le_of_lt ht)
      have hdiv := div_le_div_of_nonneg_right hle ht.le
      have halg : modulus (2 * t) / t = 2 * (modulus (2 * t) / (2 * t)) := by
        field_simp [ne_of_gt ht]
      calc
        cuspModulusEnvelope modulus t / t ≤ modulus (2 * t) / t := hdiv
        _ = 2 * (modulus (2 * t) / (2 * t)) := halg
  exact ⟨hcont, hnonneg, cuspModulusEnvelope_monotone modulus hmodulus hmono,
    cuspModulusEnvelope_lower modulus hzero hmono, hratio⟩

end GKEK.Internal.Assembly
