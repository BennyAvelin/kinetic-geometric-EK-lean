/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Helper.Cusp.ShLemCurveFrictionBaseline

/-!
# Thermal correction to the cusp centerline

The thermal correction step in the proof of Lemma (sh:lem:curve). The comparison is made on the
common positive-speed interval, then the derivative estimate is integrated using the fixed
lower-speed bound. -/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace GKEK.Internal.Cusp

private theorem cuspThermalCorrection_inverseBounds {ε c f p : ℝ} (hε : 0 < ε)
    (hc : 0 < c) (hf : 0 ≤ f) (hp : 0 < p) (hbase : c * (ε + f) ≤ p ^ 2) :
    ε / p ≤ ε / Real.sqrt (c * (ε + f)) ∧
      ε / Real.sqrt (c * (ε + f)) ≤ Real.sqrt ε / Real.sqrt c ∧
      ε / p ≤ Real.sqrt ε / Real.sqrt c := by
  have hrad : 0 < c * (ε + f) := by positivity
  have hradε : 0 < c * ε := mul_pos hc hε
  have hroot : Real.sqrt (c * (ε + f)) ≤ p := by
    calc
      Real.sqrt (c * (ε + f)) ≤ Real.sqrt (p ^ 2) := Real.sqrt_le_sqrt hbase
      _ = p := by rw [Real.sqrt_sq_eq_abs, abs_of_pos hp]
  have hrootε : Real.sqrt (c * ε) ≤ Real.sqrt (c * (ε + f)) := by
    apply Real.sqrt_le_sqrt
    nlinarith [hf, hc]
  have hposRoot : 0 < Real.sqrt (c * (ε + f)) := Real.sqrt_pos.2 hrad
  have hposRootε : 0 < Real.sqrt (c * ε) := Real.sqrt_pos.2 hradε
  have hfirst : ε / p ≤ ε / Real.sqrt (c * (ε + f)) := by
    apply (div_le_div_iff₀ hp hposRoot).2
    exact mul_le_mul_of_nonneg_left hroot hε.le
  have hsecond : ε / Real.sqrt (c * (ε + f)) ≤ ε / Real.sqrt (c * ε) := by
    apply (div_le_div_iff₀ hposRoot hposRootε).2
    exact mul_le_mul_of_nonneg_left hrootε hε.le
  have hrootMul : Real.sqrt (c * ε) = Real.sqrt c * Real.sqrt ε :=
    Real.sqrt_mul hc.le ε
  have heq : ε / Real.sqrt (c * ε) = Real.sqrt ε / Real.sqrt c := by
    rw [hrootMul]
    have hcRoot : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
    have hεRoot : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.2 hε).ne'
    field_simp [hcRoot, hεRoot]
    nlinarith [Real.mul_self_sqrt hε.le]
  exact ⟨hfirst, heq ▸ hsecond, hfirst.trans (heq ▸ hsecond)⟩

private theorem cuspThermalCorrection_thermalRoot {ε p a : ℝ} (hε : 0 < ε)
    (hp : 0 < p) (ha : a = ε / p - p) :
    (a + Real.sqrt (a ^ 2 + 4 * ε)) / 2 = ε / p := by
  let r : ℝ := ε / p
  have hr : 0 < r := by dsimp [r]; positivity
  have hrp : r * p = ε := by
    dsimp [r]
    field_simp [ne_of_gt hp]
  have hrad : a ^ 2 + 4 * ε = (2 * r - a) ^ 2 := by
    rw [ha]
    nlinarith [hrp]
  have hrootNonneg : 0 ≤ 2 * r - a := by
    rw [ha]
    dsimp [r]
    nlinarith [div_pos hε hp]
  have hsqrt : Real.sqrt (a ^ 2 + 4 * ε) = 2 * r - a := by
    apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) hrootNonneg).2
    nlinarith [hrad]
  rw [hsqrt]
  dsimp [r]
  ring

private theorem cuspThermalCorrection_intervalIntegrable {q δ : ℝ} (hq : 0 ≤ q)
    (hqδ : q ≤ δ) {proxy integrand : ℝ → ℝ} (hproxy : Measurable proxy)
    (heq : ∀ t ∈ Ioc 0 δ, proxy t = integrand t) (C : ℝ)
    (hbound : ∀ t ∈ Ioc 0 q, ‖integrand t‖ ≤ C) :
    IntervalIntegrable integrand volume 0 q := by
  have hmeasProxy : AEStronglyMeasurable proxy (volume.restrict (Ioc 0 q)) :=
    hproxy.aestronglyMeasurable
  have heqAE : proxy =ᵐ[volume.restrict (Ioc 0 q)] integrand := by
    apply (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2
    filter_upwards [] with t ht
    exact heq t ⟨ht.1, ht.2.trans hqδ⟩
  have hintegrandMeas : AEStronglyMeasurable integrand (volume.restrict (Ioc 0 q)) :=
    hmeasProxy.congr heqAE
  have hintegrand : IntegrableOn integrand (Ioc 0 q) volume :=
    IntegrableOn.of_bound measure_Ioc_lt_top hintegrandMeas C
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => hbound t ht)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hq).2 hintegrand

/-- Proves the thermal correction step in the proof of Lemma (sh:lem:curve): the thermal energy
stays above the friction-only energy and its excess has the stated integral and derivative bounds on
the common positive-speed interval. -/
theorem cuspThermalCorrection (f E0 Ebar punder pbar : ℝ → ℝ) (ε γ δ c₀ C₀ : ℝ)
    (hε : 0 < ε) (hγ : 0 < γ) (hδ : 0 < δ) (hc₀ : 0 < c₀) (_hC₀ : 0 < C₀)
    (hf : ∀ t ∈ Icc 0 δ, 0 ≤ f t)
    (hE0 : ∀ t ∈ Icc 0 δ, punder t ^ 2 = 2 * (E0 t + f t))
    (hEbar : ∀ t ∈ Icc 0 δ, pbar t ^ 2 = 2 * (Ebar t + f t))
    (hinitial : E0 0 = Ebar 0)
    (hode0 : ∀ t ∈ Icc 0 δ, HasDerivAt E0 (-γ * punder t) t)
    (hode : ∀ t ∈ Icc 0 δ, HasDerivAt Ebar (γ * (ε / pbar t - pbar t)) t)
    (hbaseline : ∀ t ∈ Icc 0 δ,
      c₀ * (ε + f t) ≤ punder t ^ 2 ∧ punder t ^ 2 ≤ C₀ * (ε + f t))
    (hpositive : ∀ t ∈ Icc 0 δ, 0 < punder t ∧ 0 < pbar t) :
    (∀ q₁ ∈ Icc 0 δ,
      0 ≤ Ebar q₁ - E0 q₁ ∧ E0 q₁ ≤ Ebar q₁ ∧ punder q₁ ≤ pbar q₁ ∧
        c₀ * (ε + f q₁) ≤ pbar q₁ ^ 2) ∧
    (∀ q₁ ∈ Icc 0 δ,
      Ebar q₁ - E0 q₁ ≤ γ * ∫ t in (0 : ℝ)..q₁, ε / pbar t ∂volume ∧
        Ebar q₁ - E0 q₁ ≤ γ * ∫ t in (0 : ℝ)..q₁,
          ε / Real.sqrt (c₀ * (ε + f t)) ∂volume ∧
        Ebar q₁ - E0 q₁ ≤ γ * Real.sqrt ε * q₁ / Real.sqrt c₀) ∧
    (∀ q₁ ∈ Icc 0 δ,
      HasDerivAt (fun t => Ebar t - E0 t)
          (γ * (ε / pbar q₁ - pbar q₁ + punder q₁)) q₁ ∧
        deriv (fun t => Ebar t - E0 t) q₁ ≤ γ * ε / pbar q₁ ∧
        deriv (fun t => Ebar t - E0 t) q₁ ≤ γ * Real.sqrt ε / Real.sqrt c₀) := by
  let D : ℝ → ℝ := fun t => Ebar t - E0 t
  have hE0cont : ContinuousOn E0 (Icc 0 δ) := by
    apply continuousOn_of_forall_continuousAt
    intro t ht
    exact (hode0 t ht).continuousAt
  have hEbarcont : ContinuousOn Ebar (Icc 0 δ) := by
    apply continuousOn_of_forall_continuousAt
    intro t ht
    exact (hode t ht).continuousAt
  have hDcont : ContinuousOn D (Icc 0 δ) := by
    change ContinuousOn (fun t => Ebar t - E0 t) (Icc 0 δ)
    exact hEbarcont.sub hE0cont
  have hDhas : ∀ t ∈ Icc 0 δ,
      HasDerivAt D (γ * (ε / pbar t - pbar t + punder t)) t := by
    intro t ht
    convert (hode t ht).sub (hode0 t ht) using 1; ring
  have hEcomp : ∀ q ∈ Icc 0 δ, E0 q ≤ Ebar q := by
    intro q hq
    have hsub : Icc 0 q ⊆ Icc 0 δ := by
      intro t ht
      exact ⟨ht.1, ht.2.trans hq.2⟩
    apply image_le_of_deriv_right_lt_deriv_boundary'
      (f := E0) (f' := fun t => -γ * punder t) (a := 0) (b := q)
      (hE0cont.mono hsub)
      (fun t ht => (hode0 t ⟨ht.1, le_trans ht.2.le hq.2⟩).hasDerivWithinAt)
      (B := Ebar) (B' := fun t => γ * (ε / pbar t - pbar t))
      (le_of_eq hinitial) (hEbarcont.mono hsub)
      (fun t ht => (hode t ⟨ht.1, le_trans ht.2.le hq.2⟩).hasDerivWithinAt)
      ?_ ⟨hq.1, le_rfl⟩
    intro t ht heq
    have htδ : t ∈ Icc 0 δ := ⟨ht.1, le_trans ht.2.le hq.2⟩
    have hp := hpositive t htδ
    have hsquares : punder t ^ 2 = pbar t ^ 2 := by
      rw [hE0 t htδ, hEbar t htδ, heq]
    have hpEq : punder t = pbar t := by
      rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hsquares with h | h
      · exact h
      · linarith
    rw [hpEq]
    nlinarith [mul_pos hγ (div_pos hε hp.2)]
  have hDnonneg : ∀ t ∈ Icc 0 δ, 0 ≤ D t := by
    intro t ht
    simpa [D] using sub_nonneg.mpr (hEcomp t ht)
  have hEnergyDiff : ∀ t ∈ Icc 0 δ,
      pbar t ^ 2 - punder t ^ 2 = 2 * D t := by
    intro t ht
    rw [hEbar t ht, hE0 t ht]
    dsimp [D]
    ring
  have hSpeedOrder : ∀ t ∈ Icc 0 δ, punder t ≤ pbar t := by
    intro t ht
    by_contra h
    have hlt : pbar t < punder t := lt_of_not_ge h
    have hp := hpositive t ht
    have hmul : 0 < (punder t - pbar t) * (punder t + pbar t) :=
      mul_pos (sub_pos.mpr hlt) (add_pos hp.1 hp.2)
    nlinarith [hEnergyDiff t ht, hDnonneg t ht]
  have hPbarSq : ∀ t ∈ Icc 0 δ,
      c₀ * (ε + f t) ≤ pbar t ^ 2 := by
    intro t ht
    have hbase := (hbaseline t ht).1
    nlinarith [hEnergyDiff t ht, hDnonneg t ht]
  have hInverse : ∀ t ∈ Icc 0 δ,
      ε / pbar t ≤ ε / Real.sqrt (c₀ * (ε + f t)) ∧
      ε / Real.sqrt (c₀ * (ε + f t)) ≤ Real.sqrt ε / Real.sqrt c₀ ∧
      ε / pbar t ≤ Real.sqrt ε / Real.sqrt c₀ := by
    intro t ht
    exact cuspThermalCorrection_inverseBounds hε hc₀ (hf t ht) (hpositive t ht).2
      (hPbarSq t ht)
  have hDzero : D 0 = 0 := by
    simp [D, hinitial]
  have hDhas' : ∀ t ∈ Icc 0 δ,
      HasDerivAt D (γ * (ε / pbar t - (pbar t - punder t))) t := by
    intro t ht
    convert hDhas t ht using 1; ring
  have hDcontBound := isCompact_Icc.exists_bound_of_continuousOn hDcont
  obtain ⟨M, hM⟩ := hDcontBound
  have hMnonneg : 0 ≤ M := by
    have hzeroMem : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, le_of_lt hδ⟩
    have := hM 0 hzeroMem
    have : 0 ≤ ‖D 0‖ := norm_nonneg _
    linarith
  have hrootεpos : 0 < Real.sqrt (c₀ * ε) :=
    Real.sqrt_pos.2 (mul_pos hc₀ hε)
  have hunderRootε : ∀ t ∈ Icc 0 δ, Real.sqrt (c₀ * ε) ≤ punder t := by
    intro t ht
    have hunderSqε : c₀ * ε ≤ punder t ^ 2 := by
      have hbase := (hbaseline t ht).1
      have hf_t := hf t ht
      nlinarith
    calc
      Real.sqrt (c₀ * ε) ≤ Real.sqrt (punder t ^ 2) := Real.sqrt_le_sqrt hunderSqε
      _ = punder t := by rw [Real.sqrt_sq_eq_abs, abs_of_pos (hpositive t ht).1]
  have hbarRootε : ∀ t ∈ Icc 0 δ, Real.sqrt (c₀ * ε) ≤ pbar t := by
    intro t ht
    have hsquare : c₀ * ε ≤ pbar t ^ 2 := by
      have hbase := hPbarSq t ht
      have hft := hf t ht
      nlinarith
    calc
      Real.sqrt (c₀ * ε) ≤ Real.sqrt (pbar t ^ 2) := Real.sqrt_le_sqrt hsquare
      _ = pbar t := by rw [Real.sqrt_sq_eq_abs, abs_of_pos (hpositive t ht).2]
  have hDiffBound : ∀ t ∈ Icc 0 δ,
      pbar t - punder t ≤ M / Real.sqrt (c₀ * ε) := by
    intro t ht
    have hs := hSpeedOrder t ht
    have hp := hpositive t ht
    have hsum : 2 * Real.sqrt (c₀ * ε) ≤ pbar t + punder t := by
      nlinarith [hbarRootε t ht, hunderRootε t ht]
    have hprod : (pbar t - punder t) * (pbar t + punder t) = 2 * D t := by
      nlinarith [hEnergyDiff t ht]
    have hDleM : D t ≤ M := by
      have hb := hM t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (hDnonneg t ht)] at hb
      exact hb
    apply (le_div_iff₀ hrootεpos).2
    have hscaled := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hs)
    nlinarith [hprod]
  let thermalProxy : ℝ → ℝ := fun t =>
    ((deriv Ebar t / γ) + Real.sqrt ((deriv Ebar t / γ) ^ 2 + 4 * ε)) / 2
  have hthermalProxyMeas : Measurable thermalProxy := by
    dsimp [thermalProxy]
    fun_prop
  have hthermalProxyEq : ∀ t ∈ Icc 0 δ, thermalProxy t = ε / pbar t := by
    intro t ht
    have ha : deriv Ebar t / γ = ε / pbar t - pbar t := by
      rw [(hode t ht).deriv]
      field_simp [ne_of_gt hγ]
    simpa [thermalProxy] using
      (cuspThermalCorrection_thermalRoot hε (hpositive t ht).2 ha)
  let E0ext : ℝ → ℝ := Function.extend (fun t : Icc 0 δ => (t : ℝ))
    (fun t : Icc 0 δ => E0 t) (fun _ => 0)
  have hE0subCont : Continuous (fun t : Icc 0 δ => E0 t) := by
    rw [← continuousOn_univ]
    exact hE0cont.comp continuous_subtype_val.continuousOn
      (by intro t ht; exact t.2)
  have hE0extMeas : Measurable E0ext := by
    dsimp [E0ext]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurable_extend
      hE0subCont.measurable measurable_const
  have hE0extEq : ∀ t ∈ Icc 0 δ, E0ext t = E0 t := by
    intro t ht
    dsimp [E0ext]
    exact Subtype.val_injective.extend_apply (fun t : Icc 0 δ => E0 t) (fun _ => 0) ⟨t, ht⟩
  have hpunderDeriv : ∀ t ∈ Icc 0 δ, deriv E0 t / (-γ) = punder t := by
    intro t ht
    rw [(hode0 t ht).deriv]
    field_simp [ne_of_gt hγ]
  let profileProxy : ℝ → ℝ := fun t => (deriv E0 t / (-γ)) ^ 2 / 2 - E0ext t
  have hprofileProxyMeas : Measurable profileProxy := by
    dsimp [profileProxy]
    fun_prop
  have hprofileProxyEq : ∀ t ∈ Icc 0 δ, profileProxy t = f t := by
    intro t ht
    change (deriv E0 t / (-γ)) ^ 2 / 2 - E0ext t = f t
    rw [hpunderDeriv t ht, hE0extEq t ht]
    nlinarith [hE0 t ht]
  let coarseProxy : ℝ → ℝ := fun t => ε / Real.sqrt (c₀ * (ε + profileProxy t))
  have hcoarseProxyMeas : Measurable coarseProxy := by
    dsimp [coarseProxy]
    fun_prop
  have hcoarseProxyEq : ∀ t ∈ Icc 0 δ,
      coarseProxy t = ε / Real.sqrt (c₀ * (ε + f t)) := by
    intro t ht
    change ε / Real.sqrt (c₀ * (ε + profileProxy t)) = _
    rw [hprofileProxyEq t ht]
  have hDderivBound : ∀ t ∈ Icc 0 δ,
      ‖deriv D t‖ ≤ γ * (Real.sqrt ε / Real.sqrt c₀ + M / Real.sqrt (c₀ * ε)) := by
    intro t ht
    have hp := hpositive t ht
    have hspeed := hSpeedOrder t ht
    have hdiff := sub_nonneg.mpr hspeed
    have hfirst := (hInverse t ht).2.2
    have hdiffBound := hDiffBound t ht
    have hval : deriv D t = γ * (ε / pbar t - (pbar t - punder t)) :=
      (hDhas' t ht).deriv
    rw [Real.norm_eq_abs, hval, abs_mul, abs_of_pos hγ]
    have habs : |ε / pbar t - (pbar t - punder t)| ≤
        ε / pbar t + (pbar t - punder t) := by
      rw [abs_le]
      constructor <;> nlinarith [div_pos hε hp.2]
    exact mul_le_mul_of_nonneg_left
      (habs.trans (add_le_add hfirst hdiffBound)) hγ.le
  let derivativeBound : ℝ :=
    γ * (Real.sqrt ε / Real.sqrt c₀ + M / Real.sqrt (c₀ * ε))
  have hDInt : ∀ q ∈ Icc 0 δ, IntervalIntegrable (deriv D) volume 0 q := by
    intro q hq
    apply cuspThermalCorrection_intervalIntegrable hq.1 hq.2
      (measurable_deriv D) (fun _ _ => rfl) derivativeBound
    intro t ht
    exact hDderivBound t ⟨le_of_lt ht.1, ht.2.trans hq.2⟩
  have hThermalInt : ∀ q ∈ Icc 0 δ,
      IntervalIntegrable (fun t => ε / pbar t) volume 0 q := by
    intro q hq
    apply cuspThermalCorrection_intervalIntegrable hq.1 hq.2 hthermalProxyMeas
      (fun t ht => hthermalProxyEq t ⟨le_of_lt ht.1, ht.2⟩) (Real.sqrt ε / Real.sqrt c₀)
    intro t ht
    have htδ : t ∈ Icc 0 δ := ⟨le_of_lt ht.1, ht.2.trans hq.2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (le_of_lt (div_pos hε (hpositive t htδ).2))]
    exact (hInverse t htδ).2.2
  have hCoarseInt : ∀ q ∈ Icc 0 δ,
      IntervalIntegrable (fun t => ε / Real.sqrt (c₀ * (ε + f t))) volume 0 q := by
    intro q hq
    apply cuspThermalCorrection_intervalIntegrable hq.1 hq.2 hcoarseProxyMeas
      (fun t ht => hcoarseProxyEq t ⟨le_of_lt ht.1, ht.2⟩) (Real.sqrt ε / Real.sqrt c₀)
    intro t ht
    have htδ : t ∈ Icc 0 δ := ⟨le_of_lt ht.1, ht.2.trans hq.2⟩
    have hrad : 0 < c₀ * (ε + f t) := by
      have hft := hf t htδ
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (le_of_lt (div_pos hε (Real.sqrt_pos.2 hrad)))]
    exact (hInverse t htδ).2.1
  have hE0le : ∀ q ∈ Icc 0 δ, 0 ≤ D q ∧ E0 q ≤ Ebar q ∧
      punder q ≤ pbar q ∧ c₀ * (ε + f q) ≤ pbar q ^ 2 := by
    intro q hq
    have hgap : 0 ≤ D q := hDnonneg q hq
    have horder : punder q ≤ pbar q := hSpeedOrder q hq
    have hbarLower := hPbarSq q hq
    exact ⟨hgap, hEcomp q hq, horder, hbarLower⟩
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    have h := hE0le q hq
    simpa [D] using h
  · intro q hq
    have hq0 : 0 ≤ q := hq.1
    have hDcontQ : ContinuousOn D (Icc 0 q) := hDcont.mono (by
      intro t ht
      exact ⟨ht.1, ht.2.trans hq.2⟩)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hq0 hDcontQ
      (fun t ht => by
        have htδ : t ∈ Icc 0 δ := ⟨le_of_lt ht.1, (le_of_lt ht.2).trans hq.2⟩
        have hd := hDhas t htδ
        exact hd.congr_deriv hd.deriv.symm)
      (hDInt q hq)
    have hFTC' : ∫ t in (0 : ℝ)..q, deriv D t ∂volume = D q := by
      rw [hFTC, hDzero]
      simp
    have hfirstDeriv : ∀ t ∈ Icc 0 q,
        deriv D t ≤ γ * (ε / pbar t) := by
      intro t ht
      have htδ : t ∈ Icc 0 δ := ⟨ht.1, ht.2.trans hq.2⟩
      have hval := (hDhas' t htδ).deriv
      rw [hval]
      have hmul := mul_nonneg hγ.le (sub_nonneg.mpr (hSpeedOrder t htδ))
      nlinarith [hmul]
    have hsecondDeriv : ∀ t ∈ Icc 0 q,
        deriv D t ≤ γ * (ε / Real.sqrt (c₀ * (ε + f t))) := by
      intro t ht
      have htδ : t ∈ Icc 0 δ := ⟨ht.1, ht.2.trans hq.2⟩
      calc
        deriv D t ≤ γ * (ε / pbar t) := hfirstDeriv t ht
        _ ≤ γ * (ε / Real.sqrt (c₀ * (ε + f t))) :=
          mul_le_mul_of_nonneg_left (hInverse t htδ).1 hγ.le
    have hthirdDeriv : ∀ t ∈ Icc 0 q,
        deriv D t ≤ γ * Real.sqrt ε / Real.sqrt c₀ := by
      intro t ht
      have htδ : t ∈ Icc 0 δ := ⟨ht.1, ht.2.trans hq.2⟩
      calc
        deriv D t ≤ γ * (ε / pbar t) := hfirstDeriv t ht
        _ ≤ γ * (Real.sqrt ε / Real.sqrt c₀) :=
          mul_le_mul_of_nonneg_left (hInverse t htδ).2.2 hγ.le
        _ = γ * Real.sqrt ε / Real.sqrt c₀ := by ring
    have hmonoFirst := intervalIntegral.integral_mono_on hq0 (hDInt q hq)
      ((hThermalInt q hq).const_mul γ) hfirstDeriv
    have hmonoSecond := intervalIntegral.integral_mono_on hq0 (hDInt q hq)
      ((hCoarseInt q hq).const_mul γ) hsecondDeriv
    have hconstInt : IntervalIntegrable
        (fun _ : ℝ => γ * Real.sqrt ε / Real.sqrt c₀) volume 0 q := intervalIntegrable_const
    have hmonoThird := intervalIntegral.integral_mono_on hq0 (hDInt q hq)
      hconstInt hthirdDeriv
    have hfirst : D q ≤ γ * ∫ t in (0 : ℝ)..q, ε / pbar t ∂volume := by
      rw [← hFTC']
      calc
        (∫ t in (0 : ℝ)..q, deriv D t ∂volume) ≤
            ∫ t in (0 : ℝ)..q, γ * (ε / pbar t) ∂volume := hmonoFirst
        _ = γ * ∫ t in (0 : ℝ)..q, ε / pbar t ∂volume :=
          intervalIntegral.integral_const_mul γ _
    have hsecond : D q ≤ γ * ∫ t in (0 : ℝ)..q,
          ε / Real.sqrt (c₀ * (ε + f t)) ∂volume := by
      rw [← hFTC']
      calc
        (∫ t in (0 : ℝ)..q, deriv D t ∂volume) ≤
            ∫ t in (0 : ℝ)..q,
              γ * (ε / Real.sqrt (c₀ * (ε + f t))) ∂volume := hmonoSecond
        _ = γ * ∫ t in (0 : ℝ)..q,
              ε / Real.sqrt (c₀ * (ε + f t)) ∂volume :=
          intervalIntegral.integral_const_mul γ _
    have hthird : D q ≤ γ * Real.sqrt ε * q / Real.sqrt c₀ := by
      rw [← hFTC']
      calc
        (∫ t in (0 : ℝ)..q, deriv D t ∂volume) ≤
            ∫ t in (0 : ℝ)..q, (γ * Real.sqrt ε / Real.sqrt c₀) ∂volume := hmonoThird
        _ = γ * Real.sqrt ε * q / Real.sqrt c₀ := by
          simp [intervalIntegral.integral_const]
          ring
    simpa [D] using And.intro hfirst (And.intro hsecond hthird)
  · intro q hq
    have hqδ : q ∈ Icc 0 δ := hq
    have hderiv := hDhas q hqδ
    have hfirst : deriv D q ≤ γ * ε / pbar q := by
      have hval := (hDhas' q hqδ).deriv
      have hmul := mul_nonneg hγ.le (sub_nonneg.mpr (hSpeedOrder q hqδ))
      calc
        deriv D q = γ * (ε / pbar q - (pbar q - punder q)) := hval
        _ ≤ γ * (ε / pbar q) := by nlinarith [hmul]
        _ = γ * ε / pbar q := by rw [← mul_div_assoc]
    have hsecond : deriv D q ≤ γ * Real.sqrt ε / Real.sqrt c₀ := by
      calc
        deriv D q ≤ γ * (ε / pbar q) := by
          simpa [mul_div_assoc] using hfirst
        _ ≤ γ * (Real.sqrt ε / Real.sqrt c₀) :=
          mul_le_mul_of_nonneg_left (hInverse q hqδ).2.2 hγ.le
        _ = γ * Real.sqrt ε / Real.sqrt c₀ := by ring
    simpa [D] using And.intro hderiv (And.intro hfirst hsecond)

end GKEK.Internal.Cusp

end
