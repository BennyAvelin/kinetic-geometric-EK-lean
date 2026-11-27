/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Helper.Cusp.Defs
public import GeometricKineticEK.Helper.Cusp.ShLemProfileOneSidedData

/-!
# Sharpness and linear force bounds from original force

This module proves the sharp from force step in the proof of Corollary (sh:cor:linear), using the
original force assumptions. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology GKEK.Internal.Cusp
open scoped ENNReal

namespace GKEK.Internal.Cusp
private lemma profile_pos {a : ℝ} {f : ℝ → ℝ}
    (hnonneg : ∀ t, 0 ≤ f t)
    (hmono : AntitoneOn (fun t => f t / t ^ 2) (Ioo 0 a))
    (hint : ∫⁻ t in Ioc 0 a, (ENNReal.ofReal (Real.sqrt (f t)))⁻¹ ∂volume < ⊤) :
    ∀ t ∈ Ioo 0 a, 0 < f t := by
  intro t ht
  by_contra hnot
  have hzero : f t = 0 := le_antisymm (not_lt.mp hnot) (hnonneg t)
  let b := (t + a) / 2
  have htb : t < b := by dsimp [b]; linarith [ht.2]
  have hba : b < a := by dsimp [b]; linarith [ht.2]
  have hzero_sub : ∀ s ∈ Ioc t b, f s = 0 := by
    intro s hs
    have hsI : s ∈ Ioo 0 a := by constructor <;> linarith [ht.1, hba, hs.1, hs.2]
    have hq : f s / s ^ 2 ≤ 0 := by
      calc
        f s / s ^ 2 ≤ f t / t ^ 2 := hmono ht hsI (le_of_lt hs.1)
        _ = 0 := by simp [hzero]
    have hq0 : f s / s ^ 2 = 0 := le_antisymm hq (div_nonneg (hnonneg s) (sq_nonneg s))
    have hspos : 0 < s := lt_trans ht.1 hs.1
    have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hspos)
    have hzero_or := (div_eq_zero_iff).mp hq0
    exact hzero_or.resolve_right hs2
  have hzeroENN : ∀ s ∈ Ioc t b, (ENNReal.ofReal (Real.sqrt (f s)))⁻¹ = ⊤ := by
    intro s hs
    simp [hzero_sub s hs]
  have htop : ∫⁻ s in Ioc t b, (ENNReal.ofReal (Real.sqrt (f s)))⁻¹ ∂volume = ⊤ := by
    calc
      _ = ∫⁻ s, (⊤ : ENNReal) ∂(volume.restrict (Ioc t b)) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact hzeroENN s hs
      _ = ⊤ := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
        exact ENNReal.top_mul (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr htb)))
  have hsub : Ioc t b ⊆ Ioc 0 a := Ioc_subset_Ioc (le_of_lt ht.1) (le_of_lt hba)
  have hle : (⊤ : ENNReal) ≤ ∫⁻ s in Ioc 0 a, (ENNReal.ofReal (Real.sqrt (f s)))⁻¹ ∂volume := by
    calc
      _ = ∫⁻ s in Ioc t b, (ENNReal.ofReal (Real.sqrt (f s)))⁻¹ ∂volume := htop.symm
      _ ≤ _ := lintegral_mono_set hsub
  exact False.elim ((not_lt_of_ge hle) hint)

private lemma profile_real_integrable {a : ℝ} {f : ℝ → ℝ}
    (hcont : Continuous f)
    (hint : ∫⁻ t in Ioc 0 a, (ENNReal.ofReal (Real.sqrt (f t)))⁻¹ ∂volume < ⊤) :
    IntegrableOn (fun t => 1 / Real.sqrt (f t)) (Ioc 0 a) volume := by
  let e : ℝ → ENNReal := fun t => (ENNReal.ofReal (Real.sqrt (f t)))⁻¹
  have hme : Measurable e := by
    change Measurable (fun t => (ENNReal.ofReal (Real.sqrt (f t)))⁻¹)
    exact
      (ENNReal.measurable_ofReal.comp
        (Real.continuous_sqrt.measurable.comp hcont.measurable)).inv
  let μ : Measure ℝ := volume.restrict (Ioc 0 a)
  have hfinite : ∫⁻ t, e t ∂μ < ⊤ := by
    simpa [μ, e] using hint
  have hInt : Integrable (fun t => (e t).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hme.aemeasurable (ne_of_lt hfinite)
  have hEq : (fun t => (e t).toReal) =ᵐ[μ] (fun t => 1 / Real.sqrt (f t)) := by
    filter_upwards [] with t
    simp [e, ENNReal.toReal_inv, ENNReal.toReal_ofReal, Real.sqrt_nonneg, one_div]
  change Integrable (fun t => 1 / Real.sqrt (f t)) μ
  exact hInt.congr hEq

private lemma profile_sqrt_div_t_tendsto {a : ℝ} {f : ℝ → ℝ}
    (ha : 0 < a) (hcont : Continuous f) (hnonneg : ∀ t, 0 ≤ f t)
    (hmono : AntitoneOn (fun t => f t / t ^ 2) (Ioo 0 a))
    (hint : ∫⁻ t in Ioc 0 a, (ENNReal.ofReal (Real.sqrt (f t)))⁻¹ ∂volume < ⊤) :
    Tendsto (fun t => Real.sqrt (f t) / t) (nhdsWithin 0 (Ioi 0)) atTop := by
  let ψ : ℝ → ℝ := fun t => Real.sqrt (f t) / t
  have hpos := profile_pos hnonneg hmono hint
  have hψpos : ∀ t ∈ Ioo 0 a, 0 < ψ t := by
    intro t ht
    dsimp [ψ]
    exact div_pos (Real.sqrt_pos.mpr (hpos t ht)) ht.1
  have hψeq : ∀ t ∈ Ioo 0 a, Real.sqrt (f t / t ^ 2) = ψ t := by
    intro t ht
    dsimp [ψ]
    rw [Real.sqrt_div (hnonneg t) (t ^ 2), Real.sqrt_sq_eq_abs, abs_of_pos ht.1]
  have hψanti : AntitoneOn ψ (Ioo 0 a) := by
    intro x hx y hy hxy
    rw [← hψeq x hx, ← hψeq y hy]
    exact Real.sqrt_le_sqrt (hmono hx hy hxy)
  have hrealInt := profile_real_integrable hcont hint
  let I : ℝ := ∫ s in Ioc 0 a, 1 / Real.sqrt (f s) ∂volume
  have hlogTop : Tendsto (fun t => Real.log (a / 2 / t))
      (nhdsWithin 0 (Ioi 0)) atTop := by
    have hinv := tendsto_inv_nhdsGT_zero (𝕜 := ℝ)
    have hdiv : Tendsto (fun t : ℝ => (a / 2) / t) (nhdsWithin 0 (Ioi 0)) atTop := by
      simpa [div_eq_mul_inv] using hinv.const_mul_atTop (by positivity : 0 < a / 2)
    exact Real.tendsto_log_atTop.comp hdiv
  apply tendsto_atTop.2
  intro B
  by_contra hnot
  have hfreq : ∃ᶠ t in nhdsWithin 0 (Ioi 0), ψ t < B := by
    change ¬∀ᶠ t in nhdsWithin 0 (Ioi 0), ¬(ψ t < B)
    simpa [not_lt] using hnot
  have hψevent : ∀ᶠ t in nhdsWithin 0 (Ioi 0), 0 < ψ t := by
    filter_upwards [Ioo_mem_nhdsGT ha] with t ht
    exact hψpos t ht
  have hBpos : 0 < B := by
    by_contra hB
    have hB' : B ≤ 0 := le_of_not_gt hB
    apply hnot
    filter_upwards [hψevent] with t ht
    exact hB'.trans (le_of_lt ht)
  have hlogEvent : ∀ᶠ t in nhdsWithin 0 (Ioi 0),
      B * (|I| + 1) < Real.log (a / 2 / t) :=
    hlogTop.eventually (Ioi_mem_atTop (B * (|I| + 1)))
  have hsmall : Ioo 0 (a / 2) ∈ nhdsWithin 0 (Ioi 0) := Ioo_mem_nhdsGT (by positivity)
  have hfreq' := (hfreq.and_eventually hlogEvent).and_eventually hsmall
  obtain ⟨t, htData⟩ := hfreq'.exists
  rcases htData with ⟨⟨hψB, hlog⟩, htSmall⟩
  have htpos : 0 < t := htSmall.1
  have htb : t < a / 2 := htSmall.2
  have hba : a / 2 < a := by linarith
  have htargetCont : ContinuousOn (fun s : ℝ => 1 / (B * s)) (Icc t (a / 2)) := by
    apply continuousOn_const.div (continuousOn_const.mul continuousOn_id) ?_
    intro s hs
    exact ne_of_gt (mul_pos hBpos (lt_of_lt_of_le htpos hs.1))
  have htargetIcc : IntegrableOn (fun s : ℝ => 1 / (B * s)) (Icc t (a / 2)) volume :=
    htargetCont.integrableOn_compact isCompact_Icc
  have htargetInt : IntegrableOn (fun s : ℝ => 1 / (B * s)) (Ioc t (a / 2)) volume :=
    htargetIcc.mono_set Ioc_subset_Icc_self
  have hpoint : ∀ s ∈ Ioc t (a / 2),
      1 / (B * s) ≤ 1 / Real.sqrt (f s) := by
    intro s hs
    have hspos : 0 < s := lt_trans htpos hs.1
    have hsI : s ∈ Ioo 0 a := ⟨hspos, lt_of_le_of_lt hs.2 hba⟩
    have hψs : 0 < ψ s := hψpos s hsI
    have hψle : ψ s < B := by
      exact lt_of_le_of_lt (hψanti ⟨htpos, htb.trans_le hba.le⟩ hsI (le_of_lt hs.1)) hψB
    have hrep : Real.sqrt (f s) = s * ψ s := by
      dsimp [ψ]
      exact (mul_div_cancel₀ (Real.sqrt (f s)) (ne_of_gt hspos)).symm
    rw [hrep]
    apply one_div_le_one_div_of_le (mul_pos hspos hψs)
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (le_of_lt hψle) (le_of_lt hspos)
  have hsmallInt :
      (∫ s in Ioc t (a / 2), 1 / (B * s) ∂volume) ≤
        ∫ s in Ioc t (a / 2), 1 / Real.sqrt (f s) ∂volume := by
    exact setIntegral_mono_on htargetInt
      (hrealInt.mono_set (Ioc_subset_Ioc (le_of_lt htpos) (le_of_lt hba)))
      measurableSet_Ioc (fun s hs => hpoint s hs)
  have hupper :
      (∫ s in Ioc t (a / 2), 1 / Real.sqrt (f s) ∂volume) ≤ I := by
    dsimp [I]
    apply setIntegral_mono_set hrealInt
    · exact ae_of_all _ (fun s => div_nonneg (by positivity) (Real.sqrt_nonneg _))
    · exact (Eventually.of_forall fun s hs =>
        Ioc_subset_Ioc (le_of_lt htpos) (le_of_lt hba) hs)
  have hcalc :
      (∫ s in Ioc t (a / 2), 1 / (B * s) ∂volume) = Real.log ((a / 2) / t) / B := by
    rw [← intervalIntegral.integral_of_le (le_of_lt htb)]
    have hfun : (fun s : ℝ => 1 / (B * s)) = fun s => B⁻¹ * s⁻¹ := by
      funext s
      rw [one_div, mul_inv_rev]
      exact mul_comm _ _
    rw [hfun, intervalIntegral.integral_const_mul, integral_inv_of_pos htpos (by positivity)]
    ring
  have hIlt : I < Real.log ((a / 2) / t) / B := by
    have hsmall' : |I| + 1 < Real.log ((a / 2) / t) / B :=
      (lt_div_iff₀ hBpos).2 (by nlinarith [hlog])
    exact lt_of_le_of_lt (le_abs_self I) (by linarith [hsmall'])
  have hIltInt : I < ∫ s in Ioc t (a / 2), 1 / (B * s) ∂volume := by
    rw [hcalc]
    exact hIlt
  exact (not_lt_of_ge (hsmallInt.trans hupper)) hIltInt

private lemma recip_integral_tendsto_zero {a : ℝ} {f : ℝ → ℝ}
    (hInt : IntegrableOn (fun t => 1 / Real.sqrt (f t)) (Ioc 0 a) volume) :
    Tendsto (fun δ => ∫ t in Ioc 0 δ, 1 / Real.sqrt (f t) ∂volume)
      (nhdsWithin 0 (Ioo 0 a)) (nhds 0) := by
  let g : ℝ → ℝ := fun t => 1 / Real.sqrt (f t)
  let μ : Measure ℝ := volume.restrict (Ioc 0 a)
  let F : ℝ → ℝ → ℝ := fun δ => (Ioc 0 δ).indicator g
  have hμInt : Integrable g μ := hInt
  have hbound : ∀ t, 0 ≤ g t := by
    intro t
    exact div_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hFmeas : ∀ᶠ δ in nhdsWithin 0 (Ioo 0 a), AEStronglyMeasurable (F δ) μ := by
    filter_upwards [] with δ
    exact hμInt.aestronglyMeasurable.indicator measurableSet_Ioc
  have hFbound : ∀ᶠ δ in nhdsWithin 0 (Ioo 0 a), ∀ᵐ t ∂μ, ‖F δ t‖ ≤ g t := by
    filter_upwards [] with δ
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    by_cases hδ : t ∈ Ioc 0 δ
    · simp [F, hδ, abs_of_nonneg (hbound t)]
    · simp [F, hδ, hbound t]
  have hid : Tendsto (fun δ : ℝ => δ) (nhdsWithin 0 (Ioo 0 a)) (nhds 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hFlim : ∀ᵐ t ∂μ, Tendsto (fun δ => F δ t) (nhdsWithin 0 (Ioo 0 a)) (nhds 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hzero : ∀ᶠ δ in nhdsWithin 0 (Ioo 0 a), F δ t = 0 := by
      filter_upwards [hid.eventually (Iio_mem_nhds ht.1)] with δ hδ
      have hnot : t ∉ Ioc 0 δ := by simp [not_le_of_gt hδ]
      simp [F, hnot]
    have hzeroEq : (fun _ : ℝ => (0 : ℝ)) =ᶠ[nhdsWithin 0 (Ioo 0 a)] (fun δ => F δ t) := by
      filter_upwards [hzero] with δ hδ
      exact hδ.symm
    exact (tendsto_const_nhds.congr' hzeroEq)
  have hDCT := tendsto_integral_filter_of_dominated_convergence (bound := g)
    hFmeas hFbound hμInt hFlim
  have hDCT0 : Tendsto (fun δ => ∫ t, F δ t ∂μ) (nhdsWithin 0 (Ioo 0 a)) (nhds 0) := by
    simpa [F] using hDCT
  have hEq : ∀ᶠ δ in nhdsWithin 0 (Ioo 0 a),
      (∫ t, F δ t ∂μ) = ∫ t in Ioc 0 δ, g t ∂volume := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hsets : Ioc 0 δ ⊆ Ioc 0 a := Ioc_subset_Ioc le_rfl hδ.2.le
    change (∫ t, (Ioc 0 δ).indicator g t ∂(volume.restrict (Ioc 0 a))) = _
    rw [integral_indicator measurableSet_Ioc]
    change (∫ t, g t ∂((volume.restrict (Ioc 0 a)).restrict (Ioc 0 δ))) = _
    rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsets]
  exact hDCT0.congr' hEq

private lemma profile_action_tendsto {a : ℝ} {f : ℝ → ℝ}
    (hcont : Continuous f) (hnonneg : ∀ t, 0 ≤ f t) (hzero : f 0 = 0)
    (hmono : AntitoneOn (fun t => f t / t ^ 2) (Ioo 0 a))
    (hint : ∫⁻ t in Ioc 0 a, (ENNReal.ofReal (Real.sqrt (f t)))⁻¹ ∂volume < ⊤) :
    Tendsto (fun δ => f δ / cuspProfileAction f δ * ∫ t in Ioc 0 δ, t / f t ∂volume)
      (nhdsWithin 0 (Ioo 0 a)) (nhds 0) := by
  let ψ : ℝ → ℝ := fun t => Real.sqrt (f t) / t
  let g : ℝ → ℝ := fun t => 1 / Real.sqrt (f t)
  have hpos := profile_pos hnonneg hmono hint
  have hψpos : ∀ t ∈ Ioo 0 a, 0 < ψ t := by
    intro t ht
    dsimp [ψ]
    exact div_pos (Real.sqrt_pos.mpr (hpos t ht)) ht.1
  have hψanti : AntitoneOn ψ (Ioo 0 a) := by
    intro x hx y hy hxy
    have heq (t : ℝ) (ht : t ∈ Ioo 0 a) : Real.sqrt (f t / t ^ 2) = ψ t := by
      dsimp [ψ]
      rw [Real.sqrt_div (hnonneg t) (t ^ 2), Real.sqrt_sq_eq_abs, abs_of_pos ht.1]
    rw [← heq x hx, ← heq y hy]
    exact Real.sqrt_le_sqrt (hmono hx hy hxy)
  have hrealInt := profile_real_integrable hcont hint
  have hsmall := recip_integral_tendsto_zero hrealInt
  have htargetTendsto : Tendsto
      (fun δ => f δ / cuspProfileAction f δ * ∫ t in Ioc 0 δ, t / f t ∂volume)
      (nhdsWithin 0 (Ioo 0 a)) (nhds 0) := by
    let L := nhdsWithin 0 (Ioo 0 a)
    let J : ℝ → ℝ := fun δ => ∫ t in Ioc 0 δ, t / f t ∂volume
    have hJnonneg : ∀ᶠ δ in L, 0 ≤ J δ := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      apply setIntegral_nonneg measurableSet_Ioc
      intro t ht
      have htI : t ∈ Ioo 0 a := ⟨ht.1, lt_of_le_of_lt ht.2 hδ.2⟩
      exact div_nonneg (le_of_lt ht.1) (le_of_lt (hpos t htI))
    have hK : Tendsto (fun δ => ∫ t in Ioc 0 δ, g t ∂volume) L (nhds 0) := by
      simpa [L, g] using hsmall
    have h2K : Tendsto (fun δ => 2 * ∫ t in Ioc 0 δ, g t ∂volume) L (nhds 0) := by
      have hcontMul : ContinuousAt (fun x : ℝ => 2 * x) 0 := by fun_prop
      simpa using hK.const_mul (2 : ℝ)
    have hratioBound : ∀ᶠ δ in L,
        f δ / cuspProfileAction f δ * J δ ≤ 2 * ∫ t in Ioc 0 δ, g t ∂volume := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδpos : 0 < δ := hδ.1
      have hδI : δ ∈ Ioo 0 a := hδ
      have hrootRep : Real.sqrt (f δ) = δ * ψ δ := by
        dsimp [ψ]
        exact (mul_div_cancel₀ (Real.sqrt (f δ)) (ne_of_gt hδpos)).symm
      have hfRep : f δ = (δ * ψ δ) ^ 2 := by
        rw [← Real.sq_sqrt (hnonneg δ), hrootRep]
      have hlineLowerPoint : ∀ t ∈ Icc 0 δ, ψ δ * t ≤ Real.sqrt (f t) := by
        intro t ht
        by_cases ht0 : t = 0
        · subst t
          simp [hzero]
        · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          have htI : t ∈ Ioo 0 a := ⟨htpos, lt_of_le_of_lt ht.2 hδ.2⟩
          have hψt : ψ δ ≤ ψ t := hψanti htI hδI ht.2
          have hrep : Real.sqrt (f t) = t * ψ t := by
            dsimp [ψ]
            exact (mul_div_cancel₀ (Real.sqrt (f t)) (ne_of_gt htpos)).symm
          calc
            ψ δ * t = t * ψ δ := mul_comm _ _
            _ ≤ t * ψ t := mul_le_mul_of_nonneg_left hψt ht.1
            _ = Real.sqrt (f t) := hrep.symm
      have hrootIntegrable : IntegrableOn (fun t => Real.sqrt (f t)) (Icc 0 δ) volume :=
        (Real.continuous_sqrt.comp hcont).continuousOn.integrableOn_compact isCompact_Icc
      have hlineIntegrable : IntegrableOn (fun t : ℝ => ψ δ * t) (Icc 0 δ) volume :=
        (continuousOn_const.mul continuousOn_id).integrableOn_compact isCompact_Icc
      have hlineIntegral :
          (∫ t in Icc 0 δ, ψ δ * t ∂volume) = ψ δ * δ ^ 2 / 2 := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hδpos.le,
          intervalIntegral.integral_const_mul, integral_id]
        ring
      have hDlower : ψ δ * δ ^ 2 / 2 ≤ cuspProfileAction f δ := by
        rw [cuspProfileAction]
        calc
          ψ δ * δ ^ 2 / 2 = ∫ t in Icc 0 δ, ψ δ * t ∂volume := hlineIntegral.symm
          _ ≤ ∫ t in Icc 0 δ, Real.sqrt (f t) ∂volume :=
            setIntegral_mono_on hlineIntegrable hrootIntegrable measurableSet_Icc hlineLowerPoint
      have hDpos : 0 < cuspProfileAction f δ := by
        have hcoef : 0 < ψ δ * δ ^ 2 / 2 :=
          div_pos (mul_pos (hψpos δ hδI) (by positivity)) (by norm_num)
        exact lt_of_lt_of_le hcoef hDlower
      have hRatLe : f δ / cuspProfileAction f δ ≤ 2 * ψ δ := by
        rw [div_le_iff₀ hDpos]
        calc
          f δ = 2 * ψ δ * (ψ δ * δ ^ 2 / 2) := by rw [hfRep]; ring
          _ ≤ 2 * ψ δ * cuspProfileAction f δ := by gcongr
      have hpoint : ∀ t ∈ Ioc 0 δ, t / f t ≤ 1 / (ψ δ * Real.sqrt (f t)) := by
        intro t ht
        have htI : t ∈ Ioo 0 a := ⟨ht.1, lt_of_le_of_lt ht.2 hδ.2⟩
        have htpos : 0 < t := ht.1
        have hfpos : 0 < f t := hpos t htI
        have hψtpos : 0 < ψ t := hψpos t htI
        have hψle : ψ δ ≤ ψ t := hψanti htI hδI ht.2
        have hrootRep' : Real.sqrt (f t) = t * ψ t := by
          dsimp [ψ]
          exact (mul_div_cancel₀ (Real.sqrt (f t)) (ne_of_gt htpos)).symm
        have hfRep' : f t = (t * ψ t) ^ 2 := by
          rw [← Real.sq_sqrt (hnonneg t), hrootRep']
        rw [div_le_div_iff₀ hfpos (mul_pos (hψpos δ hδI) (Real.sqrt_pos.mpr hfpos)),
          one_mul, hrootRep', hfRep']
        calc
          t * (ψ δ * (t * ψ t)) = (t * ψ δ) * (t * ψ t) := by ring
          _ ≤ (t * ψ t) * (t * ψ t) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hψle (le_of_lt htpos))
              (mul_nonneg (le_of_lt htpos) (le_of_lt hψtpos))
          _ = (t * ψ t) ^ 2 := by ring
      have hGsub : IntegrableOn g (Ioc 0 δ) volume :=
        hrealInt.mono_set (Ioc_subset_Ioc le_rfl hδ.2.le)
      have hrightFun : (fun t : ℝ => 1 / (ψ δ * Real.sqrt (f t))) =
          fun t => (ψ δ)⁻¹ * g t := by
        funext t
        dsimp [g]
        simp only [one_div]
        rw [mul_inv_rev, mul_comm]
      have hrightInt : IntegrableOn (fun t => 1 / (ψ δ * Real.sqrt (f t)))
          (Ioc 0 δ) volume := by
        change Integrable (fun t => 1 / (ψ δ * Real.sqrt (f t))) (volume.restrict (Ioc 0 δ))
        rw [hrightFun]
        exact hGsub.integrable.const_mul ((ψ δ)⁻¹)
      have hmeas : Measurable (fun t : ℝ => t / f t) := measurable_id.div hcont.measurable
      have hJInt : IntegrableOn (fun t => t / f t) (Ioc 0 δ) volume := by
        change Integrable (fun t => t / f t) (volume.restrict (Ioc 0 δ))
        apply hrightInt.integrable.mono' hmeas.aestronglyMeasurable
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have htI : t ∈ Ioo 0 a := ⟨ht.1, lt_of_le_of_lt ht.2 hδ.2⟩
        have htpos : 0 < t := ht.1
        have hfpos : 0 < f t := hpos t htI
        have hnorm : ‖t / f t‖ = t / f t := by
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (le_of_lt htpos) (le_of_lt hfpos))]
        rw [hnorm]
        exact hpoint t ht
      have hJle : J δ ≤ ∫ t in Ioc 0 δ, 1 / (ψ δ * Real.sqrt (f t)) ∂volume :=
        setIntegral_mono_on hJInt hrightInt measurableSet_Ioc hpoint
      have hrightCalc :
          (∫ t in Ioc 0 δ, 1 / (ψ δ * Real.sqrt (f t)) ∂volume) =
            (ψ δ)⁻¹ * ∫ t in Ioc 0 δ, g t ∂volume := by
        rw [hrightFun, integral_const_mul]
      have hJbound : J δ ≤ (ψ δ)⁻¹ * ∫ t in Ioc 0 δ, g t ∂volume :=
        hJle.trans_eq hrightCalc
      have hJδnonneg : 0 ≤ J δ := by
        apply setIntegral_nonneg measurableSet_Ioc
        intro t ht
        have htI : t ∈ Ioo 0 a := ⟨ht.1, lt_of_le_of_lt ht.2 hδ.2⟩
        exact div_nonneg (le_of_lt ht.1) (le_of_lt (hpos t htI))
      calc
        _ ≤ (2 * ψ δ) * J δ := mul_le_mul_of_nonneg_right hRatLe hJδnonneg
        _ ≤ (2 * ψ δ) * ((ψ δ)⁻¹ * ∫ t in Ioc 0 δ, g t ∂volume) :=
          mul_le_mul_of_nonneg_left hJbound (by positivity)
        _ = 2 * ∫ t in Ioc 0 δ, g t ∂volume := by
          field_simp [ne_of_gt (hψpos δ hδI)]
    have htargetNonneg : ∀ᶠ δ in L,
        0 ≤ f δ / cuspProfileAction f δ * J δ := by
      filter_upwards [self_mem_nhdsWithin, hJnonneg] with δ hδ hJδ
      have hDnonneg : 0 ≤ cuspProfileAction f δ := by
        rw [cuspProfileAction]
        exact setIntegral_nonneg measurableSet_Icc (fun t ht => Real.sqrt_nonneg _)
      exact mul_nonneg (div_nonneg (hnonneg δ) hDnonneg) hJδ
    have htargetUpper : ∀ᶠ δ in L,
        f δ / cuspProfileAction f δ * J δ ≤ 2 * ∫ t in Ioc 0 δ, g t ∂volume := hratioBound
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2K
      htargetNonneg htargetUpper
  exact htargetTendsto

private lemma profile_ratio_tendsto {a : ℝ} {f : ℝ → ℝ}
    (ha : 0 < a) (hcont : Continuous f) (hnonneg : ∀ t, 0 ≤ f t)
    (hmono : AntitoneOn (fun t => f t / t ^ 2) (Ioo 0 a))
    (hint : ∫⁻ t in Ioc 0 a, (ENNReal.ofReal (Real.sqrt (f t)))⁻¹ ∂volume < ⊤) :
    Tendsto (fun t => f t / t ^ 2) (nhdsWithin 0 (Ioi 0)) atTop := by
  let ψ : ℝ → ℝ := fun t => Real.sqrt (f t) / t
  have hψ := profile_sqrt_div_t_tendsto ha hcont hnonneg hmono hint
  apply tendsto_atTop.2
  intro B
  filter_upwards [hψ.eventually_ge_atTop (max B 1), Ioo_mem_nhdsGT ha] with t hψt ht
  have hψB : B ≤ ψ t := le_trans (le_max_left _ _) hψt
  have hψone : 1 ≤ ψ t := le_trans (le_max_right _ _) hψt
  have hq : f t / t ^ 2 = ψ t ^ 2 := by
    calc
      f t / t ^ 2 = (Real.sqrt (f t)) ^ 2 / t ^ 2 := by
        rw [Real.sq_sqrt (hnonneg t)]
      _ = ψ t ^ 2 := by
        dsimp [ψ]
        field_simp [ne_of_gt ht.1]
  rw [hq]
  nlinarith [sq_nonneg (ψ t - 1)]

private lemma cusp_side_profile {d : ℕ} {hd : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1}
    {U : GKEK.Pos d → ℝ} (geom : CuspGeometryData hd U) (orig : CuspOriginalForceData geom)
    (σ : ℝ) (hσ : σ ∈ ({-1, 1} : Set ℝ)) :
    (∫⁻ t in Ioc 0 orig.a₁,
      (ENNReal.ofReal (Real.sqrt (geom.unstable (σ * t))))⁻¹ ∂volume) < ⊤ ∧
    Tendsto (fun δ => geom.unstable (σ * δ) /
      cuspProfileAction (fun t => geom.unstable (σ * t)) δ *
      ∫ t in Ioc 0 δ, t / geom.unstable (σ * t) ∂volume)
      (nhdsWithin 0 (Ioo 0 orig.a₁)) (nhds 0) ∧
    Tendsto (fun t => geom.unstable (σ * t) / t ^ 2)
      (nhdsWithin 0 (Ioi 0)) atTop := by
  refine ⟨orig.profile_integrable σ hσ, ?_, ?_⟩
  · let f : ℝ → ℝ := fun t => geom.unstable (σ * t)
    have hu : Continuous geom.unstable :=
      continuousOn_univ.mp (geom.unstable_convex.continuousOn isOpen_univ)
    have hcont : Continuous f := by
      dsimp [f]
      exact hu.comp (continuous_const.mul continuous_id)
    have hnonneg : ∀ t, 0 ≤ f t := fun t => geom.unstable_nonneg (σ * t)
    have hzero : f 0 = 0 := by simp [f, geom.unstable_zero]
    have hmono : AntitoneOn (fun t => f t / t ^ 2) (Ioo 0 orig.a₁) := by
      simpa [f] using orig.profile_monotone σ hσ
    have hint : ∫⁻ t in Ioc 0 orig.a₁,
        (ENNReal.ofReal (Real.sqrt (f t)))⁻¹ ∂volume < ⊤ := by
      simpa [f] using orig.profile_integrable σ hσ
    simpa [f] using profile_action_tendsto hcont hnonneg hzero hmono hint
  · let f : ℝ → ℝ := fun t => geom.unstable (σ * t)
    have hu : Continuous geom.unstable :=
      continuousOn_univ.mp (geom.unstable_convex.continuousOn isOpen_univ)
    have hcont : Continuous f := by
      dsimp [f]
      exact hu.comp (continuous_const.mul continuous_id)
    have hnonneg : ∀ t, 0 ≤ f t := fun t => geom.unstable_nonneg (σ * t)
    have hmono : AntitoneOn (fun t => f t / t ^ 2) (Ioo 0 orig.a₁) := by
      simpa [f] using orig.profile_monotone σ hσ
    have hint : ∫⁻ t in Ioc 0 orig.a₁,
        (ENNReal.ofReal (Real.sqrt (f t)))⁻¹ ∂volume < ⊤ := by
      simpa [f] using orig.profile_integrable σ hσ
    simpa [f] using profile_ratio_tendsto orig.a₁_pos hcont hnonneg hmono hint

private lemma cusp_sharp_of_sides {g : ℝ → ℝ}
    (hpos : Tendsto (fun t => g t / t ^ 2) (nhdsWithin 0 (Ioi 0)) atTop)
    (hneg : Tendsto (fun t => g (-t) / t ^ 2) (nhdsWithin 0 (Ioi 0)) atTop) :
    CuspSharpProfile g := by
  change Tendsto (fun s => g s / s ^ 2) (nhdsWithin 0 ({0}ᶜ : Set ℝ)) atTop
  have hnegMap : Tendsto (fun x : ℝ => -x) (nhdsWithin 0 (Iio 0))
      (nhdsWithin 0 (Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hcont : Tendsto (fun x : ℝ => -x) (nhdsWithin 0 (Iio 0)) (nhds 0) := by
        have hle : nhdsWithin (0 : ℝ) (Iio 0) ≤ nhds (0 : ℝ) := nhdsWithin_le_nhds
        simpa using (continuous_neg.continuousAt.tendsto).mono_left hle
      exact hcont
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact neg_pos.mpr (by simpa using hx)
  have hleft : ∀ B, ∀ᶠ x in nhdsWithin 0 (Iio 0), B ≤ g x / x ^ 2 := by
    intro B
    filter_upwards [hnegMap.eventually (hneg.eventually_ge_atTop B)] with x hx
    simpa [pow_two] using hx
  have hright : ∀ B, ∀ᶠ x in nhdsWithin 0 (Ioi 0), B ≤ g x / x ^ 2 := by
    intro B
    exact hpos.eventually_ge_atTop B
  have hpunct : nhdsWithin 0 ({0}ᶜ : Set ℝ) =
      nhdsWithin 0 (Iio 0) ⊔ nhdsWithin 0 (Ioi 0) := by
    rw [← nhdsWithin_union]
    congr 1
    ext x
    simp
  rw [hpunct]
  apply tendsto_atTop.2
  intro B
  rw [eventually_sup]
  exact ⟨hleft B, hright B⟩

private lemma original_force_side {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1}
    {U : GKEK.Pos d → ℝ} (geom : CuspGeometryData hd U)
    (orig : CuspOriginalForceData geom) (σ : ℝ)
    (hσ : σ ∈ ({-1, 1} : Set ℝ)) :
    ∀ᵐ z ∂(volume.restrict (Ioo 0 orig.a₁ ×ˢ geom.transverseDomain)),
      |deriv (fun t => cuspMixedRemainder geom.chart U geom.height geom.unstable
        geom.transverse (σ * t) z.2) z.1| ≤
          orig.C * (z.1 + Real.sqrt (geom.transverse z.2)) ∧
      ‖gradient (fun y => cuspMixedRemainder geom.chart U geom.height geom.unstable
        geom.transverse (σ * z.1) y) z.2‖ ≤ orig.C * z.1 := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let R : ℝ → E → ℝ := cuspMixedRemainder geom.chart U geom.height
    geom.unstable geom.transverse
  let S : Set (ℝ × E) := Ioo (-orig.a₁) orig.a₁ ×ˢ geom.transverseDomain
  let T : Set (ℝ × E) := Ioo 0 orig.a₁ ×ˢ geom.transverseDomain
  have hsign : σ = -1 ∨ σ = 1 := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hσ
  have hpres : MeasurePreserving (fun z : ℝ × E => (σ * z.1, z.2)) volume volume := by
    rcases hsign with hσ | hσ
    · subst σ
      have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
      refine ⟨by fun_prop, ?_⟩
      simp only [Measure.volume_eq_prod, neg_one_mul]
      have hfun : (fun z : ℝ × E => (-z.1, z.2)) = Prod.map Neg.neg id := by
        funext z
        rfl
      rw [hfun]
      rw [← Measure.map_prod_map (volume : Measure ℝ) (volume : Measure E)
        hneg.measurable measurable_id]
      simp [hneg.map_eq]
    · subst σ
      refine ⟨by fun_prop, ?_⟩
      simp only [Measure.volume_eq_prod, one_mul]
      have hfun : (fun z : ℝ × E => (z.1, z.2)) = Prod.map id id := by
        funext z
        rfl
      rw [hfun]
      rw [← Measure.map_prod_map (volume : Measure ℝ) (volume : Measure E)
        measurable_id measurable_id]
      simp
  have hSmeas : MeasurableSet S := by
    dsimp [S]
    exact measurableSet_Ioo.prod geom.transverseDomain_open.measurableSet
  have hglob : ∀ᵐ w : ℝ × E ∂volume, w ∈ S →
      (let Rtilde := cuspMixedRemainder geom.chart U geom.height geom.unstable geom.transverse
       |deriv (fun s => Rtilde s w.2) w.1| ≤
          orig.C * (|w.1| + Real.sqrt (geom.transverse w.2)) ∧
        ‖gradient (fun y => Rtilde w.1 y) w.2‖ ≤ orig.C * |w.1|) := by
    exact (ae_restrict_iff' hSmeas).1 orig.linear_force
  have hcomp := hpres.quasiMeasurePreserving.ae hglob
  have hTmeas : MeasurableSet T := by
    dsimp [T]
    exact measurableSet_Ioo.prod geom.transverseDomain_open.measurableSet
  apply (ae_restrict_iff' hTmeas).2
  filter_upwards [hcomp] with z hz hzT
  have hzS : (σ * z.1, z.2) ∈ S := by
    change σ * z.1 ∈ Ioo (-orig.a₁) orig.a₁ ∧ z.2 ∈ geom.transverseDomain
    rcases hsign with hσ | hσ
    · rw [hσ]
      constructor
      · have hi : -orig.a₁ < -z.1 ∧ -z.1 < orig.a₁ := by
          constructor <;> linarith [hzT.1.1, hzT.1.2]
        simpa [neg_one_mul] using hi
      · exact hzT.2
    · rw [hσ]
      constructor
      · simpa [one_mul] using ⟨by linarith [orig.a₁_pos, hzT.1.1], hzT.1.2⟩
      · exact hzT.2
  have hp := hz hzS
  change |deriv (fun s => R s z.2) (σ * z.1)| ≤
      orig.C * (|σ * z.1| + Real.sqrt (geom.transverse z.2)) ∧
    ‖gradient (fun y => R (σ * z.1) y) z.2‖ ≤ orig.C * |σ * z.1| at hp
  rcases hsign with hσ | hσ
  · subst σ
    have hderiv :
        |deriv (fun t => R ((-1 : ℝ) * t) z.2) z.1| =
          |deriv (fun s => R s z.2) ((-1 : ℝ) * z.1)| := by
      rw [deriv_comp_mul_left (-1) (fun s => R s z.2) z.1]
      simp
    refine ⟨?_, ?_⟩
    · rw [hderiv]
      simpa [abs_of_pos hzT.1.1] using hp.1
    · simpa [abs_of_pos hzT.1.1] using hp.2
  · subst σ
    have hderiv :
        |deriv (fun t => R ((1 : ℝ) * t) z.2) z.1| =
          |deriv (fun s => R s z.2) ((1 : ℝ) * z.1)| := by
      rw [deriv_comp_mul_left (1 : ℝ) (fun s => R s z.2) z.1]
      simp
    refine ⟨?_, ?_⟩
    · rw [hderiv]
      simpa [abs_of_pos hzT.1.1] using hp.1
    · simpa [abs_of_pos hzT.1.1] using hp.2

/-- Derive sharpness, profile tests, and signed linear force bounds from the original force package.
The sharp from force step in the proof of Corollary (sh:cor:linear) with force premises. -/
theorem cuspSharpFromOriginalForce {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1}
    {U : GKEK.Pos d → ℝ} (geom : CuspGeometryData hd U)
    (orig : CuspOriginalForceData geom) (hUlip : LocallyLipschitz U) :
    CuspSharpProfile geom.unstable ∧
    ∀ σ, σ ∈ ({-1, 1} : Set ℝ) →
      (∫⁻ t in Ioc 0 orig.a₁,
        (ENNReal.ofReal (Real.sqrt (geom.unstable (σ * t))))⁻¹ ∂volume) < ⊤ ∧
      Filter.Tendsto (fun δ => geom.unstable (σ * δ) /
        cuspProfileAction (fun t => geom.unstable (σ * t)) δ *
        ∫ t in Ioc 0 δ, t / geom.unstable (σ * t) ∂volume)
        (nhdsWithin 0 (Ioo 0 orig.a₁)) (nhds 0) ∧
      ∀ σ, σ ∈ ({-1, 1} : Set ℝ) →
        ∀ᵐ z ∂(volume.restrict (Ioo 0 orig.a₁ ×ˢ geom.transverseDomain)),
          |deriv (fun t => cuspMixedRemainder geom.chart U geom.height geom.unstable
            geom.transverse (σ * t) z.2) z.1| ≤
              orig.C * (z.1 + Real.sqrt (geom.transverse z.2)) ∧
          ‖gradient (fun y => cuspMixedRemainder geom.chart U geom.height geom.unstable
            geom.transverse (σ * z.1) y) z.2‖ ≤ orig.C * z.1 := by
  have _hUlip := hUlip
  have hminus := cusp_side_profile geom orig (-1) (by simp)
  have hplus := cusp_side_profile geom orig 1 (by simp)
  refine ⟨?_, ?_⟩
  · exact cusp_sharp_of_sides
      (by simpa [one_mul] using hplus.2.2)
      (by simpa [neg_one_mul] using hminus.2.2)
  · intro σ hσ
    have hside := cusp_side_profile geom orig σ hσ
    refine ⟨hside.1, hside.2.1, ?_⟩
    intro τ hτ
    exact original_force_side geom orig τ hτ

end GKEK.Internal.Cusp

end
