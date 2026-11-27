/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs
public import GeometricKineticEK.Helper.Cusp.ShEqProfileThermal
public import GeometricKineticEK.Helper.Cusp.ShLemProfilePositiveIncreasing

/-!
# Automatic thermal conditions for the force split

The automatic thermal step in the proof of Lemma (sh:lem:force-split). -/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace GKEK.Internal.Cusp

private noncomputable def automaticLongKernel (f : ℝ → ℝ) (ε t : ℝ) : ℝ :=
  1 / (ε + f t)

private noncomputable def automaticTransKernel {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (ε t : ℝ) : ℝ :=
  1 / (Real.sqrt (ε + f t) * (ε + hc.k t))

private noncomputable def automaticProfileKernel (f : ℝ → ℝ) (ε t : ℝ) : ℝ :=
  1 / (Real.sqrt (ε + f t) * (ε + t ^ 2))

private lemma automaticProfileContinuous {f : ℝ → ℝ}
    (hconvex : ConvexOn ℝ Set.univ f) : Continuous f := by
  simpa using hconvex.continuousOn isOpen_univ

private lemma automaticIocSubsetIco {a₁ δ : ℝ} (hδ : δ < a₁) :
    Ioc 0 δ ⊆ Ico 0 a₁ := by
  rintro t ⟨ht0, htδ⟩
  exact ⟨ht0.le, htδ.trans_lt hδ⟩

private lemma automaticKNonneg {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) {δ t : ℝ} (hδ : δ < hc.a₁)
    (ht : t ∈ Ioc 0 δ) :
    0 ≤ hc.k t := by
  have htIco : t ∈ Ico 0 hc.a₁ := ⟨ht.1.le, ht.2.trans_lt hδ⟩
  have hzero : (0 : ℝ) ∈ Ico 0 hc.a₁ := by simp [hc.a₁_pos]
  have hmono := hc.k_monotone hzero htIco ht.1.le
  simpa [hc.k_zero] using hmono

private lemma automaticProfileMono (f : ℝ → ℝ)
    (hconvex : ConvexOn ℝ Set.univ f) (hnonneg : ∀ t, 0 ≤ f t) (hzero : f 0 = 0)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) : f x ≤ f y := by
  have hsecant := hconvex.secant_mono (a := 0) (x := x) (y := y)
    (Set.mem_univ 0) (Set.mem_univ x) (Set.mem_univ y)
    (ne_of_gt hx) (ne_of_gt (lt_trans hx hxy)) hxy.le
  have hratio : f x / x ≤ f y / y := by simpa [hzero] using hsecant
  have hcross : f x * y ≤ f y * x :=
    (div_le_div_iff₀ hx (lt_trans hx hxy)).mp hratio
  have hupper : f x * (y / x) ≤ f y := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hx).2 hcross
  have hfactor : 1 ≤ y / x := (one_le_div hx).2 hxy.le
  calc
    f x = f x * 1 := by ring
    _ ≤ f x * (y / x) := mul_le_mul_of_nonneg_left hfactor (hnonneg x)
    _ ≤ f y := hupper

private lemma automaticProfilePos {f : ℝ → ℝ}
    (hconvex : ConvexOn ℝ Set.univ f) (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) : 0 < f δ₀ := by
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t := by
    filter_upwards [hsharp.eventually_gt_atTop 0, self_mem_nhdsWithin] with t hratio ht
    have hratio' : 0 < f t / t ^ 2 := by simpa using hratio
    exact (div_pos_iff_of_pos_right (sq_pos_of_pos ht)).mp hratio'
  have hlessNhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t < δ₀ := Iio_mem_nhds hδ₀
  have hless : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < δ₀ :=
    hlessNhds.filter_mono nhdsWithin_le_nhds
  have hne : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot 0
  obtain ⟨t, ht⟩ := @Filter.Eventually.exists ℝ
    (fun t => 0 < f t ∧ t < δ₀ ∧ 0 < t) (𝓝[>] (0 : ℝ)) hne
    (hpos.and (hless.and self_mem_nhdsWithin))
  have hsecant := hconvex.secant_mono (a := 0) (x := t) (y := δ₀)
    (Set.mem_univ 0) (Set.mem_univ t) (Set.mem_univ δ₀)
    (ne_of_gt ht.2.2) (ne_of_gt hδ₀) ht.2.1.le
  have hratio : f t / t ≤ f δ₀ / δ₀ := by simpa [hzero] using hsecant
  have hpositiveRatio : 0 < f t / t := div_pos ht.1 ht.2.2
  have hδRatio : 0 < f δ₀ / δ₀ := hpositiveRatio.trans_le hratio
  exact (div_pos_iff_of_pos_right hδ₀).mp hδRatio

private lemma automaticLongKernelIntegrable (f : ℝ → ℝ)
    (hconvex : ConvexOn ℝ Set.univ f) (hnonneg : ∀ t, 0 ≤ f t)
    {δ ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (automaticLongKernel f ε) (Ioc 0 δ) volume := by
  have hf : Measurable (fun t : Ioc 0 δ => f t) :=
    (automaticProfileContinuous hconvex).measurable.comp continuous_subtype_val.measurable
  have hg : Measurable (fun t : Ioc 0 δ => automaticLongKernel f ε t) := by
    exact measurable_const.div (measurable_const.add hf)
  apply IntegrableOn.of_bound measure_Ioc_lt_top
    ((aemeasurable_restrict_of_measurable_subtype measurableSet_Ioc hg).aestronglyMeasurable)
    (1 / ε)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hden : 0 < ε + f t := add_pos_of_pos_of_nonneg hε (hnonneg t)
  have hbound : automaticLongKernel f ε t ≤ 1 / ε := by
    dsimp [automaticLongKernel]
    exact (div_le_div_iff₀ hden hε).2 (by nlinarith [hnonneg t])
  rw [Real.norm_eq_abs, abs_of_nonneg]
  · exact hbound
  · dsimp [automaticLongKernel]
    exact div_nonneg (by norm_num) hden.le

private lemma automaticTransKernelMeasurable {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    {δ ε : ℝ} (hδ : δ < hc.a₁) :
    Measurable (fun t : Ioc 0 δ => automaticTransKernel hc ε t) := by
  have hsub := automaticIocSubsetIco hδ
  have hinc : Measurable (Set.inclusion hsub) := measurable_inclusion hsub
  have hf : Measurable (fun t : Ioc 0 δ => f t) :=
    (automaticProfileContinuous hconvex).measurable.comp continuous_subtype_val.measurable
  have hk : Measurable (fun t : Ioc 0 δ => hc.k t) := by
    have hkcont : Continuous (fun t : Ico 0 hc.a₁ => hc.k t) := by
      change Continuous ((Ico 0 hc.a₁).domRestrict hc.k)
      exact (continuousOn_iff_continuous_domRestrict).mp hc.k_locally_lipschitz.continuousOn
    change Measurable (fun t : Ioc 0 δ => hc.k t.val)
    exact hkcont.measurable.comp (continuous_inclusion hsub).measurable
  have hroot : Measurable (fun t : Ioc 0 δ => Real.sqrt (ε + f t)) :=
    Real.continuous_sqrt.measurable.comp (measurable_const.add hf)
  exact measurable_const.div (hroot.mul (measurable_const.add hk))

private lemma automaticProfileKernelMeasurable {f : ℝ → ℝ}
    (hconvex : ConvexOn ℝ Set.univ f) {δ ε : ℝ} :
    Measurable (fun t : Ioc 0 δ => automaticProfileKernel f ε t) := by
  have hf : Measurable (fun t : Ioc 0 δ => f t) :=
    (automaticProfileContinuous hconvex).measurable.comp continuous_subtype_val.measurable
  have hroot : Measurable (fun t : Ioc 0 δ => Real.sqrt (ε + f t)) :=
    Real.continuous_sqrt.measurable.comp (measurable_const.add hf)
  have hsq : Measurable (fun t : Ioc 0 δ => t.val ^ 2) :=
    continuous_subtype_val.measurable.pow_const 2
  exact measurable_const.div (hroot.mul (measurable_const.add hsq))

private lemma automaticTransKernelIntegrable {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    (hnonneg : ∀ t, 0 ≤ f t) {δ ε : ℝ} (hδ : δ < hc.a₁) (hε : 0 < ε) :
    IntegrableOn (automaticTransKernel hc ε) (Ioc 0 δ) volume := by
  let C : ℝ := 1 / (Real.sqrt ε * ε)
  have hεroot : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply IntegrableOn.of_bound measure_Ioc_lt_top
    ((aemeasurable_restrict_of_measurable_subtype measurableSet_Ioc
      (automaticTransKernelMeasurable hc hconvex hδ)).aestronglyMeasurable) C
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have htIco : t ∈ Ico 0 hc.a₁ := (automaticIocSubsetIco hδ) ht
  have hk0 : 0 ≤ hc.k t := automaticKNonneg hc hδ ht
  have hroot : 0 < Real.sqrt (ε + f t) :=
    Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hε (hnonneg t))
  have hrootle : Real.sqrt ε ≤ Real.sqrt (ε + f t) :=
    Real.sqrt_le_sqrt (by linarith [hnonneg t])
  have hkden : ε ≤ ε + hc.k t := le_add_of_nonneg_right hk0
  have hden : 0 < Real.sqrt (ε + f t) * (ε + hc.k t) :=
    mul_pos hroot (add_pos_of_pos_of_nonneg hε hk0)
  have hprod : Real.sqrt ε * ε ≤ Real.sqrt (ε + f t) * (ε + hc.k t) :=
    mul_le_mul hrootle hkden hε.le hroot.le
  have hbound : automaticTransKernel hc ε t ≤ C := by
    dsimp [automaticTransKernel, C]
    simpa only [one_div] using
      (inv_le_inv₀ hden (mul_pos hεroot hε)).2 hprod
  have hnonneg' : 0 ≤ automaticTransKernel hc ε t := by
    dsimp [automaticTransKernel]
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg']
  exact hbound

private lemma automaticProfileKernelIntegrable {f : ℝ → ℝ}
    (hconvex : ConvexOn ℝ Set.univ f) (hnonneg : ∀ t, 0 ≤ f t)
    {δ ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (automaticProfileKernel f ε) (Ioc 0 δ) volume := by
  let C : ℝ := 1 / (Real.sqrt ε * ε)
  have hεroot : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply IntegrableOn.of_bound measure_Ioc_lt_top
    ((aemeasurable_restrict_of_measurable_subtype measurableSet_Ioc
      (automaticProfileKernelMeasurable hconvex)).aestronglyMeasurable) C
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hroot : 0 < Real.sqrt (ε + f t) :=
    Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hε (hnonneg t))
  have hrootle : Real.sqrt ε ≤ Real.sqrt (ε + f t) :=
    Real.sqrt_le_sqrt (by linarith [hnonneg t])
  have htden : 0 < ε + t ^ 2 := by positivity
  have htdenle : ε ≤ ε + t ^ 2 := le_add_of_nonneg_right (sq_nonneg t)
  have hden : 0 < Real.sqrt (ε + f t) * (ε + t ^ 2) := mul_pos hroot htden
  have hprod : Real.sqrt ε * ε ≤ Real.sqrt (ε + f t) * (ε + t ^ 2) :=
    mul_le_mul hrootle htdenle hε.le hroot.le
  have hbound : automaticProfileKernel f ε t ≤ C := by
    dsimp [automaticProfileKernel, C]
    simpa only [one_div] using
      (inv_le_inv₀ hden (mul_pos hεroot hε)).2 hprod
  have hnonneg' : 0 ≤ automaticProfileKernel f ε t := by
    dsimp [automaticProfileKernel]
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg']
  exact hbound

/-- Proves the automatic thermal step in the proof of Lemma (sh:lem:force-split): the two sufficient
conditions force the longitudinal and transverse thermal terms to vanish. -/
theorem cuspAutomaticThermalConditions {a₀ : ℝ} (f : ℝ → ℝ)
    (hconvex : ConvexOn ℝ Set.univ f) (hnonneg : ∀ t, 0 ≤ f t) (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (nhdsWithin 0 (Ioi 0)) atTop)
    (hc : CuspForceControls a₀ f (cuspProfileAction f)) {δ₁ : ℝ}
    (hδ₁ : 0 < δ₁) (hδ₁a : δ₁ < hc.a₁) :
    (1 / 2 ≤ hc.b →
      Filter.Tendsto
        (fun ε => hc.C_R * ε ^ hc.b *
          ∫ t in Ioc 0 δ₁, 1 / (ε + f t) ∂volume)
        (nhdsWithin 0 (Ioi 0)) (nhds 0)) ∧
    ((∃ c δ₀, 0 < c ∧ 0 < δ₀ ∧ δ₀ ≤ δ₁ ∧
        ∀ t ∈ Icc 0 δ₀, c * t ^ 2 ≤ hc.k t) →
      Filter.Tendsto
        (fun ε => ε *
          ∫ t in Ioc 0 δ₁,
            1 / (Real.sqrt (ε + f t) * (ε + hc.k t)) ∂volume)
        (nhdsWithin 0 (Ioi 0)) (nhds 0)) := by
  have ha₀ : 0 < a₀ := hc.a₁_pos.trans hc.a₁_lt
  have hδ₁a₀ : δ₁ < a₀ := hδ₁a.trans hc.a₁_lt
  have hthermal := profileThermal f hconvex hnonneg hzero hsharp ha₀ hδ₁ hδ₁a₀
  constructor
  · intro hb
    have hlim : Tendsto
        (fun ε : ℝ => hc.C_R *
          (Real.sqrt ε * ∫ t in Icc 0 δ₁, (ε + f t)⁻¹ ∂volume))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using hthermal.2.const_mul hc.C_R
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hInt : IntegrableOn (automaticLongKernel f ε) (Ioc 0 δ₁) volume :=
        automaticLongKernelIntegrable f hconvex hnonneg hε
      have hI : 0 ≤ ∫ t in Ioc 0 δ₁, automaticLongKernel f ε t ∂volume :=
        setIntegral_nonneg measurableSet_Ioc (by
          intro t ht
          exact div_nonneg (by norm_num) (add_nonneg hε.le (hnonneg t)))
      have hpow : 0 ≤ ε ^ hc.b := Real.rpow_nonneg hε.le hc.b
      exact mul_nonneg (mul_nonneg hc.C_R_nonneg hpow) hI
    · have hsmallNhds : ∀ᶠ ε : ℝ in nhds (0 : ℝ), ε < 1 :=
        Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)
      have hsmall : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0), ε < 1 :=
        hsmallNhds.filter_mono nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin, hsmall] with ε hε hεsmall
      have hInt : IntegrableOn (automaticLongKernel f ε) (Ioc 0 δ₁) volume :=
        automaticLongKernelIntegrable f hconvex hnonneg hε
      have hI : 0 ≤ ∫ t in Ioc 0 δ₁, automaticLongKernel f ε t ∂volume :=
        setIntegral_nonneg measurableSet_Ioc (by
          intro t ht
          exact div_nonneg (by norm_num) (add_nonneg hε.le (hnonneg t)))
      have hIeq :
          (∫ t in Ioc 0 δ₁, automaticLongKernel f ε t ∂volume) =
            ∫ t in Icc 0 δ₁, (ε + f t)⁻¹ ∂volume := by
        dsimp [automaticLongKernel]
        rw [← integral_Icc_eq_integral_Ioc]
        simp only [one_div]
      have hpow : ε ^ hc.b ≤ Real.sqrt ε := by
        have hdiff : 0 ≤ hc.b - 1 / 2 := by linarith
        have hpowle : ε ^ (hc.b - 1 / 2) ≤ 1 :=
          Real.rpow_le_one hε.le hεsmall.le hdiff
        have hadd : (1 / 2 : ℝ) + (hc.b - 1 / 2) = hc.b := by ring
        calc
          ε ^ hc.b = ε ^ (1 / 2 : ℝ) * ε ^ (hc.b - 1 / 2) := by
            rw [← Real.rpow_add hε]
            rw [hadd]
          _ ≤ ε ^ (1 / 2 : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hpowle (Real.rpow_nonneg hε.le _)
          _ = Real.sqrt ε := by rw [Real.sqrt_eq_rpow]; norm_num
      have hbound :
          hc.C_R * ε ^ hc.b *
              ∫ t in Ioc 0 δ₁, automaticLongKernel f ε t ∂volume ≤
            hc.C_R *
              (Real.sqrt ε * ∫ t in Icc 0 δ₁, (ε + f t)⁻¹ ∂volume) := by
        calc
          _ = hc.C_R * (ε ^ hc.b *
              ∫ t in Ioc 0 δ₁, automaticLongKernel f ε t ∂volume) := by ring
          _ ≤ hc.C_R * (Real.sqrt ε *
              ∫ t in Ioc 0 δ₁, automaticLongKernel f ε t ∂volume) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpow hI) hc.C_R_nonneg
          _ = _ := by rw [hIeq]
      simpa [automaticLongKernel] using hbound
  · intro hquad
    rcases hquad with ⟨c, δ₀, hcpos, hδ₀pos, hδ₀le, hquad⟩
    have hfδ₀ : 0 < f δ₀ :=
      automaticProfilePos hconvex hzero hsharp hδ₀pos
    have hkδ₀ : 0 < c * δ₀ ^ 2 := mul_pos hcpos (sq_pos_of_pos hδ₀pos)
    have hklower : c * δ₀ ^ 2 ≤ hc.k δ₀ := hquad δ₀ ⟨hδ₀pos.le, le_rfl⟩
    have hkδ₀pos : 0 < hc.k δ₀ := lt_of_lt_of_le hkδ₀ hklower
    let d : ℝ := min 1 c
    have hdpos : 0 < d := by dsimp [d]; positivity
    have hdleone : d ≤ 1 := by dsimp [d]; exact min_le_left _ _
    have hdlec : d ≤ c := by dsimp [d]; exact min_le_right _ _
    let α : ℝ := d⁻¹
    let C : ℝ := 1 / (Real.sqrt (f δ₀) * (c * δ₀ ^ 2))
    have hαnonneg : 0 ≤ α := by dsimp [α]; positivity
    have hCnonneg : 0 ≤ C := by dsimp [C]; positivity
    have hthermalLimit : Tendsto
        (fun ε : ℝ => α *
          (ε * ∫ t in Icc 0 δ₁,
            (Real.sqrt (ε + f t) * (ε + t ^ 2))⁻¹ ∂volume))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using hthermal.1.const_mul α
    have hid : Tendsto (fun ε : ℝ => ε)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hlinear : Tendsto (fun ε : ℝ => C * δ₁ * ε)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using hid.const_mul (C * δ₁)
    have hupperLimit : Tendsto
        (fun ε : ℝ => α *
          (ε * ∫ t in Icc 0 δ₁,
            (Real.sqrt (ε + f t) * (ε + t ^ 2))⁻¹ ∂volume) + C * δ₁ * ε)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using hthermalLimit.add hlinear
    refine squeeze_zero' ?_ ?_ hupperLimit
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hInt := automaticTransKernelIntegrable hc hconvex hnonneg hδ₁a hε
      have hnonnegIntegral :
          0 ≤ ∫ t in Ioc 0 δ₁, automaticTransKernel hc ε t ∂volume :=
        setIntegral_nonneg measurableSet_Ioc (by
          intro t ht
          have hk0 : 0 ≤ hc.k t := automaticKNonneg hc hδ₁a ht
          have hden : 0 < Real.sqrt (ε + f t) * (ε + hc.k t) :=
            mul_pos (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hε (hnonneg t)))
              (add_pos_of_pos_of_nonneg hε hk0)
          exact div_nonneg (by norm_num) hden.le)
      exact mul_nonneg hε.le hnonnegIntegral
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      let q : ℝ → ℝ := automaticTransKernel hc ε
      let p : ℝ → ℝ := automaticProfileKernel f ε
      have hqInt : IntegrableOn q (Ioc 0 δ₁) volume := by
        simpa [q] using automaticTransKernelIntegrable hc hconvex hnonneg hδ₁a hε
      have hpInt : IntegrableOn p (Ioc 0 δ₁) volume := by
        simpa [p] using automaticProfileKernelIntegrable hconvex hnonneg hε
      have hpoint : ∀ t ∈ Ioc 0 δ₁, q t ≤ α * p t + C := by
        intro t ht
        by_cases hnear : t ≤ δ₀
        · have htquad : t ∈ Icc 0 δ₀ := ⟨ht.1.le, hnear⟩
          have hktquad : c * t ^ 2 ≤ hc.k t := hquad t htquad
          have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
          have hkt0 : 0 ≤ hc.k t :=
            le_trans (mul_nonneg hcpos.le ht2) hktquad
          have hdenquad : d * (ε + t ^ 2) ≤ ε + hc.k t := by
            dsimp [d]
            have h₁ := mul_le_mul_of_nonneg_right (min_le_left 1 c) hε.le
            have h₂ := mul_le_mul_of_nonneg_right (min_le_right 1 c) ht2
            nlinarith
          have hA : 0 < Real.sqrt (ε + f t) :=
            Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hε (hnonneg t))
          have hB : 0 < ε + hc.k t := add_pos_of_pos_of_nonneg hε hkt0
          have hT : 0 < ε + t ^ 2 := add_pos_of_pos_of_nonneg hε (sq_nonneg t)
          have hdenLower : 0 < d * (Real.sqrt (ε + f t) * (ε + t ^ 2)) :=
            mul_pos hdpos (mul_pos hA hT)
          have hdenOrder : d * (Real.sqrt (ε + f t) * (ε + t ^ 2)) ≤
              Real.sqrt (ε + f t) * (ε + hc.k t) := by
            calc
              d * (Real.sqrt (ε + f t) * (ε + t ^ 2)) =
                  Real.sqrt (ε + f t) * (d * (ε + t ^ 2)) := by ring
              _ ≤ Real.sqrt (ε + f t) * (ε + hc.k t) :=
                mul_le_mul_of_nonneg_left hdenquad (Real.sqrt_nonneg _)
          have hrecip := (inv_le_inv₀
            (mul_pos hA hB) hdenLower).2 hdenOrder
          have hfactor :
              (d * (Real.sqrt (ε + f t) * (ε + t ^ 2)))⁻¹ =
                α * (Real.sqrt (ε + f t) * (ε + t ^ 2))⁻¹ := by
            dsimp [α]
            field_simp [ne_of_gt hdpos, ne_of_gt hA, ne_of_gt hT]
          have hlocal : q t ≤ α * p t := by
            dsimp [q, automaticTransKernel, p, automaticProfileKernel]
            rw [hfactor] at hrecip
            simpa only [one_div] using hrecip
          exact hlocal.trans (le_add_of_nonneg_right hCnonneg)
        · have hδt : δ₀ < t := lt_of_not_ge hnear
          have hft : f δ₀ ≤ f t :=
            automaticProfileMono f hconvex hnonneg hzero hδ₀pos hδt
          have htIco : t ∈ Ico 0 hc.a₁ := (automaticIocSubsetIco hδ₁a) ht
          have hδ₀Ico : δ₀ ∈ Ico 0 hc.a₁ :=
            ⟨hδ₀pos.le, lt_of_le_of_lt hδ₀le hδ₁a⟩
          have hkt : hc.k δ₀ ≤ hc.k t := hc.k_monotone hδ₀Ico htIco hδt.le
          have hA : 0 < Real.sqrt (ε + f t) :=
            Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hε (hnonneg t))
          have hB : 0 < ε + hc.k t :=
            add_pos_of_pos_of_nonneg hε (le_trans hkδ₀pos.le hkt)
          have hdenLower : 0 < Real.sqrt (f δ₀) * (c * δ₀ ^ 2) := by
            exact mul_pos (Real.sqrt_pos.mpr hfδ₀) hkδ₀
          have heps : 0 < ε := hε
          have hroot : Real.sqrt (f δ₀) ≤ Real.sqrt (ε + f t) :=
            Real.sqrt_le_sqrt (by linarith [heps, hft])
          have hk : c * δ₀ ^ 2 ≤ ε + hc.k t := by linarith [hkt, hklower]
          have hdenOrder : Real.sqrt (f δ₀) * (c * δ₀ ^ 2) ≤
              Real.sqrt (ε + f t) * (ε + hc.k t) :=
            mul_le_mul hroot hk (le_of_lt hkδ₀) (le_of_lt hA)
          have hrecip := (inv_le_inv₀
            (mul_pos hA hB) hdenLower).2 hdenOrder
          have houter : q t ≤ C := by
            dsimp [q, automaticTransKernel, C]
            simpa only [one_div] using hrecip
          have hp0 : 0 ≤ p t := by
            dsimp [p, automaticProfileKernel]
            positivity
          exact houter.trans (le_add_of_nonneg_left
            (mul_nonneg hαnonneg hp0))
      have hsumInt : IntegrableOn (fun t => α * p t + C) (Ioc 0 δ₁) volume := by
        exact (hpInt.const_mul α).add
          (integrableOn_const (by
            rw [Real.volume_Ioc]
            exact ENNReal.ofReal_ne_top))
      have hmono :
          (∫ t in Ioc 0 δ₁, q t ∂volume) ≤
            ∫ t in Ioc 0 δ₁, (α * p t + C) ∂volume := by
        apply integral_mono_ae hqInt hsumInt
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hpoint t ht
      have hsumEq :
          (∫ t in Ioc 0 δ₁, (α * p t + C) ∂volume) =
            α * (∫ t in Ioc 0 δ₁, p t ∂volume) + C * δ₁ := by
        rw [integral_add (hpInt.const_mul α)
          (integrableOn_const (by
            rw [Real.volume_Ioc]
            exact ENNReal.ofReal_ne_top)), integral_const_mul,
          MeasureTheory.setIntegral_const, smul_eq_mul,
          Real.volume_real_Ioc_of_le hδ₁.le]
        ring
      have hpEq :
          (∫ t in Ioc 0 δ₁, p t ∂volume) =
            ∫ t in Icc 0 δ₁,
              (Real.sqrt (ε + f t) * (ε + t ^ 2))⁻¹ ∂volume := by
        dsimp [p, automaticProfileKernel]
        rw [← integral_Icc_eq_integral_Ioc]
        simp only [one_div]
      have hbound : ε * (∫ t in Ioc 0 δ₁, q t ∂volume) ≤
          α * (ε * ∫ t in Icc 0 δ₁,
            (Real.sqrt (ε + f t) * (ε + t ^ 2))⁻¹ ∂volume) + C * δ₁ * ε := by
        have hmonoε := mul_le_mul_of_nonneg_left hmono hε.le
        rw [hsumEq, hpEq] at hmonoε
        nlinarith [hmonoε]
      simpa [q, automaticTransKernel, mul_assoc] using hbound

end GKEK.Internal.Cusp

end
