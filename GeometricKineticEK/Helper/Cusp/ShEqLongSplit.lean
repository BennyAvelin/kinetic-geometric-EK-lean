/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.ShLemForceSplitSplitLimsup
public import GeometricKineticEK.Helper.Cusp.ShEqProfileLimits

/-!
# Longitudinal force criterion

Equation (sh:eq:long-split), with. -/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace GKEK.Internal.Cusp

private lemma longProfilePositive (f : ℝ → ℝ)
    (hconvex : ConvexOn ℝ Set.univ f) (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop)
    {a₁ t : ℝ} (ha₁ : 0 < a₁) (ht : t ∈ Ioo 0 a₁) : 0 < f t := by
  have hnear : ∀ᶠ s in 𝓝[Ioo 0 a₁] (0 : ℝ), 0 < f s := by
    filter_upwards
      [hsharp.eventually_gt_atTop 1 |>.filter_mono (nhdsWithin_mono _ Ioo_subset_Ioi_self),
        self_mem_nhdsWithin] with s hratio hs
    have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs.1
    have hratio' : 0 < f s / s ^ 2 := by linarith
    exact (div_pos_iff_of_pos_right hs2).mp hratio'
  have hltNhds : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), s < t := Iio_mem_nhds ht.1
  have hlt : ∀ᶠ s in 𝓝[Ioo 0 a₁] (0 : ℝ), s < t :=
    hltNhds.filter_mono nhdsWithin_le_nhds
  have hmem : ∀ᶠ s in 𝓝[Ioo 0 a₁] (0 : ℝ), s ∈ Ioo 0 a₁ := self_mem_nhdsWithin
  have hne : NeBot (𝓝[Ioo 0 a₁] (0 : ℝ)) := left_nhdsWithin_Ioo_neBot ha₁
  obtain ⟨s, hs⟩ := @Filter.Eventually.exists ℝ _ _ hne (hnear.and (hlt.and hmem))
  have hsecant := hconvex.secant_mono (a := 0) (x := s) (y := t)
    (Set.mem_univ 0) (Set.mem_univ s) (Set.mem_univ t) (ne_of_gt hs.2.2.1)
    (ne_of_gt ht.1) hs.2.1.le
  have hsecant' : f s / s ≤ f t / t := by simpa [hzero] using hsecant
  exact (div_pos_iff_of_pos_right ht.1).mp
    ((div_pos hs.1 hs.2.2.1).trans_le hsecant')

private lemma longProfileFactor_tendsto {a₀ : ℝ} (f : ℝ → ℝ)
    (hconvex : ConvexOn ℝ Set.univ f) (hnonneg : ∀ t, 0 ≤ f t)
    (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop)
    (hc : CuspForceControls a₀ f (cuspProfileAction f)) :
    Tendsto (fun δ : ℝ => f δ / cuspProfileAction f δ) (𝓝[>] 0) atTop := by
  rcases profileLimits f hconvex hnonneg hzero hsharp
      (lt_trans hc.a₁_pos hc.a₁_lt) hc.a₁_pos hc.a₁_lt with
    ⟨hAction, hRatio, _⟩
  have hDpos : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < cuspProfileAction f δ := by
    filter_upwards [hAction.eventually_gt_atTop 1, self_mem_nhdsWithin] with δ hδlarge hδ
    have hδsq : 0 < δ ^ 2 := sq_pos_of_pos hδ
    exact (div_pos_iff_of_pos_right hδsq).mp (lt_trans zero_lt_one hδlarge)
  have hfpos : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < f δ := by
    filter_upwards [hsharp.eventually_gt_atTop 1, self_mem_nhdsWithin] with δ hδlarge hδ
    have hδsq : 0 < δ ^ 2 := sq_pos_of_pos hδ
    exact (div_pos_iff_of_pos_right hδsq).mp (lt_trans zero_lt_one hδlarge)
  have hRatioPos : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      0 < cuspProfileAction f δ / f δ := by
    filter_upwards [hDpos, hfpos] with δ hD hf
    exact div_pos hD hf
  have hRatioWithin : Tendsto (fun δ : ℝ => cuspProfileAction f δ / f δ)
      (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hRatio, hRatioPos⟩
  have hinv := tendsto_inv_nhdsGT_zero.comp hRatioWithin
  have hEq : (fun δ : ℝ => (cuspProfileAction f δ / f δ)⁻¹) =ᶠ[𝓝[>] (0 : ℝ)]
      fun δ => f δ / cuspProfileAction f δ := by
    filter_upwards [hfpos, hDpos] with δ hf hD
    field_simp
  exact hinv.congr' hEq

private lemma long_exists_radius {P : ℝ → Prop}
    (hP : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), P x) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Ioo 0 r, P x := by
  obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hP
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨r, hr, ?_⟩
  intro x hx
  have hxball : x ∈ Metric.ball (0 : ℝ) r := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hx.1] using hx.2
  exact hVsub ⟨hball hxball, hx.1⟩

private lemma long_exists_radiusOn {s : Set ℝ} {P : ℝ → Prop}
    (hP : ∀ᶠ x : ℝ in nhdsWithin 0 s, P x) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Ioo 0 r, x ∈ s → P x := by
  obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hP
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨r, hr, ?_⟩
  intro x hx hxs
  have hxball : x ∈ Metric.ball (0 : ℝ) r := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hx.1] using hx.2
  exact hVsub ⟨hball hxball, hxs⟩

private lemma long_real_tendsto_iff_limsup_zero {ι : Type*} {F : Filter ι}
    [F.NeBot] (u : ι → ℝ) (hnonneg : ∀ᶠ x in F, 0 ≤ u x) :
    Tendsto u F (𝓝 0) ↔ limsup (fun x => ENNReal.ofReal (u x)) F = 0 := by
  constructor
  · intro hu
    have hu' : Tendsto (fun x => ENNReal.ofReal (u x)) F (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hu
    apply le_antisymm
    · by_contra hne
      have hpos : 0 < limsup (fun x => ENNReal.ofReal (u x)) F := lt_of_not_ge hne
      obtain ⟨y, hy0, hyL⟩ := exists_between hpos
      have hnear : ∀ᶠ x in F, ENNReal.ofReal (u x) < y :=
        hu'.eventually (Iio_mem_nhds hy0)
      have hupper : limsup (fun x => ENNReal.ofReal (u x)) F ≤ y :=
        limsup_le_of_le (h := hnear.mono fun _ h => h.le)
      exact (not_le_of_gt hyL) hupper
    · exact bot_le
  · intro hu
    rw [tendsto_order]
    constructor
    · intro a ha
      filter_upwards [hnonneg] with x hx
      exact lt_of_lt_of_le ha hx
    · intro b hb
      have hlt : limsup (fun x => ENNReal.ofReal (u x)) F < ENNReal.ofReal b := by
        rw [hu]
        exact ENNReal.ofReal_pos.mpr hb
      have hev := eventually_lt_of_limsup_lt hlt
      filter_upwards [hev] with x hx
      by_contra hnot
      have hbx : b ≤ u x := le_of_not_gt hnot
      exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal hbx)) hx

private lemma longFixedDensity_measurable {a₀ : ℝ} {f : ℝ → ℝ}
    (hc : CuspForceControls a₀ f (cuspProfileAction f))
    (hconvex : ConvexOn ℝ Set.univ f) {δ : ℝ} (hδ : δ < hc.a₁) :
    Measurable (fun t : Ioc 0 δ =>
      (hc.F t + hc.C_R * hc.k t ^ hc.b) / f t) := by
  have hsub : Ioc 0 δ ⊆ Ico 0 hc.a₁ := by
    rintro t ⟨ht, htδ⟩
    exact ⟨ht.le, lt_of_le_of_lt htδ hδ⟩
  have hinc : Measurable (Set.inclusion hsub) := measurable_inclusion hsub
  have hF : Measurable (fun t : Ioc 0 δ => hc.F t) := hc.F_measurable.comp hinc
  have hkcont : Continuous (fun t : Ico 0 hc.a₁ => hc.k t) := by
    change Continuous ((Ico 0 hc.a₁).domRestrict hc.k)
    exact (continuousOn_iff_continuous_domRestrict).mp hc.k_locally_lipschitz.continuousOn
  have hk : Measurable (fun t : Ioc 0 δ => hc.k t) :=
    hkcont.measurable.comp (continuous_inclusion hsub).measurable
  have hkpow : Measurable (fun t : Ioc 0 δ => hc.k t ^ hc.b) :=
    (Real.continuous_rpow_const hc.b_pos.le).measurable.comp hk
  have hfcont : Continuous f := by simpa using hconvex.continuousOn isOpen_univ
  have hf : Measurable (fun t : Ioc 0 δ => f t) :=
    hfcont.measurable.comp continuous_subtype_val.measurable
  exact (hF.add (measurable_const.mul hkpow)).div hf

private lemma longFixedDensity_nonneg {a₀ : ℝ} {f : ℝ → ℝ}
    (hc : CuspForceControls a₀ f (cuspProfileAction f))
    (hconvex : ConvexOn ℝ Set.univ f) (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop)
    {δ t : ℝ} (hδ : δ < hc.a₁)
    (ht : t ∈ Ioc 0 δ) :
    0 ≤ (hc.F t + hc.C_R * hc.k t ^ hc.b) / f t := by
  have htIco : t ∈ Ico 0 hc.a₁ :=
    ⟨ht.1.le, lt_of_le_of_lt ht.2 hδ⟩
  have hk0 : 0 ≤ hc.k t := by
    have hzero : (0 : ℝ) ∈ Ico 0 hc.a₁ := ⟨le_rfl, hc.a₁_pos⟩
    have hmono := hc.k_monotone hzero htIco ht.1.le
    simpa [hc.k_zero] using hmono
  have hfpos : 0 < f t := longProfilePositive f
    hconvex hzero hsharp hc.a₁_pos ⟨ht.1, lt_of_le_of_lt ht.2 hδ⟩
  have hnum : 0 ≤ hc.F t + hc.C_R * hc.k t ^ hc.b :=
    add_nonneg (hc.F_nonneg t htIco)
      (mul_nonneg hc.C_R_nonneg (Real.rpow_nonneg hk0 hc.b))
  exact div_nonneg hnum hfpos.le

private lemma longFixedDensity_integrable {a₀ : ℝ} {f : ℝ → ℝ}
    (hc : CuspForceControls a₀ f (cuspProfileAction f))
    (hconvex : ConvexOn ℝ Set.univ f) (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop)
    {δ : ℝ} (hδ : δ < hc.a₁)
    (hfinite : (∫⁻ t in Ioc 0 δ,
      ENNReal.ofReal ((hc.F t + hc.C_R * hc.k t ^ hc.b) / f t) ∂volume) < ⊤) :
    IntegrableOn (fun t => (hc.F t + hc.C_R * hc.k t ^ hc.b) / f t)
        (Ioc 0 δ) volume ∧
      ENNReal.ofReal (∫ t in Ioc 0 δ,
        (hc.F t + hc.C_R * hc.k t ^ hc.b) / f t ∂volume) =
          ∫⁻ t in Ioc 0 δ,
            ENNReal.ofReal ((hc.F t + hc.C_R * hc.k t ^ hc.b) / f t) ∂volume := by
  let g : ℝ → ℝ := fun t => (hc.F t + hc.C_R * hc.k t ^ hc.b) / f t
  have hmeas : Measurable (fun t : Ioc 0 δ => g t) := by
    exact longFixedDensity_measurable hc hconvex hδ
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc 0 δ)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact longFixedDensity_nonneg hc hconvex hzero hsharp hδ ht
  have hasm := (aemeasurable_restrict_of_measurable_subtype
    (μ := volume) measurableSet_Ioc hmeas).aestronglyMeasurable
  have hfi : IntegrableOn g (Ioc 0 δ) volume := by
    refine ⟨hasm, ?_⟩
    rw [MeasureTheory.hasFiniteIntegral_iff_ofReal hnonneg]
    exact hfinite
  refine ⟨hfi, ?_⟩
  exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hfi hnonneg

private lemma long_limsup_bound {u : ℝ → ℝ} {η : ℝ}
    (hinner : ∃ ε₀, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, u ε < η) :
    limsup (fun ε => ENNReal.ofReal (u ε)) (𝓝[>] (0 : ℝ)) ≤ ENNReal.ofReal η := by
  obtain ⟨ε₀, hε₀, hbound⟩ := hinner
  have hεevent : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < ε₀ := by
    have hεnhds : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), ε < ε₀ := Iio_mem_nhds hε₀
    exact hεnhds.filter_mono nhdsWithin_le_nhds
  have htotalEvent : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), u ε < η := by
    filter_upwards [hεevent, self_mem_nhdsWithin] with ε hεsmall hεpos
    exact hbound ε ⟨hεpos, hεsmall⟩
  exact limsup_le_of_le (h := htotalEvent.mono fun _ h =>
    ENNReal.ofReal_le_ofReal h.le)

private lemma longSplitLimsup_fixed_eq {a₀ : ℝ} (f : ℝ → ℝ)
    (hconvex : ConvexOn ℝ Set.univ f) (hnonneg : ∀ t, 0 ≤ f t)
    (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop)
    (hc : CuspForceControls a₀ f (cuspProfileAction f))
    {δ₁ δ : ℝ} (hδ₁ : 0 < δ₁) (hδ₁a : δ₁ < hc.a₁)
    (hδ : δ ∈ Ioo 0 hc.a₁)
    (hell : limsup (fun ε : ℝ => ENNReal.ofReal
      (hc.C_R * ε ^ hc.b * ∫ t in Ioc 0 δ₁, 1 / (ε + f t) ∂volume))
        (𝓝[>] 0) = 0)
    (hfactor : 0 ≤ f δ / cuspProfileAction f δ)
    (hfinite : (∫⁻ t in Ioc 0 δ,
      ENNReal.ofReal ((hc.F t + hc.C_R * hc.k t ^ hc.b) / f t) ∂volume) < ⊤) :
    limsup (fun ε : ℝ => ENNReal.ofReal
      (f δ / cuspProfileAction f δ * ∫ t in Ioc 0 δ,
        (hc.F t + hc.C_R * (ε ^ hc.b + hc.k t ^ hc.b)) / (ε + f t) ∂volume))
      (𝓝[>] 0) = ENNReal.ofReal (f δ / cuspProfileAction f δ *
        ∫ t in Ioc 0 δ, (hc.F t + hc.C_R * hc.k t ^ hc.b) / f t ∂volume) := by
  have hsplit := (cuspForceSplitLimsup f hconvex hnonneg hzero hsharp hc
    hδ₁ hδ₁a hδ).1 δ hδ
  let fixed : ℝ≥0∞ := ∫⁻ t in Ioc 0 δ,
    ENNReal.ofReal ((hc.F t + hc.C_R * hc.k t ^ hc.b) / f t) ∂volume
  let ell : ℝ≥0∞ := limsup (fun ε : ℝ => ENNReal.ofReal
    (hc.C_R * ε ^ hc.b * ∫ t in Ioc 0 δ₁, 1 / (ε + f t) ∂volume)) (𝓝[>] 0)
  have hsplit' : limsup (fun ε : ℝ => ENNReal.ofReal
      (f δ / cuspProfileAction f δ * ∫ t in Ioc 0 δ,
        (hc.F t + hc.C_R * (ε ^ hc.b + hc.k t ^ hc.b)) / (ε + f t) ∂volume))
      (𝓝[>] 0) = ENNReal.ofReal (f δ / cuspProfileAction f δ) * (fixed + ell) := by
    simpa [fixed, ell] using hsplit
  have hcast := (longFixedDensity_integrable hc hconvex hzero hsharp
    hδ.2 hfinite).2
  calc
    _ = ENNReal.ofReal (f δ / cuspProfileAction f δ) * (fixed + ell) := hsplit'
    _ = ENNReal.ofReal (f δ / cuspProfileAction f δ) * fixed := by simp [ell, hell]
    _ = ENNReal.ofReal (f δ / cuspProfileAction f δ) *
        ENNReal.ofReal (∫ t in Ioc 0 δ,
          (hc.F t + hc.C_R * hc.k t ^ hc.b) / f t ∂volume) := by
            simpa [fixed] using congrArg
              (fun x : ℝ≥0∞ => ENNReal.ofReal (f δ / cuspProfileAction f δ) * x) hcast.symm
    _ = ENNReal.ofReal (f δ / cuspProfileAction f δ *
        ∫ t in Ioc 0 δ, (hc.F t + hc.C_R * hc.k t ^ hc.b) / f t ∂volume) :=
          (ENNReal.ofReal_mul hfactor).symm

/-- Proves equation (sh:eq:long-split) using the split limsup identity and the diverging profile
factor from equation (sh:eq:profile-limits). -/
theorem cuspLongitudinalSplitCriterion {a₀ : ℝ} (f : ℝ → ℝ)
    (hconvex : ConvexOn ℝ Set.univ f) (hnonneg : ∀ t, 0 ≤ f t) (hzero : f 0 = 0)
    (hsharp : Filter.Tendsto (fun t : ℝ => f t / t ^ 2)
      (nhdsWithin 0 (Ioi 0)) atTop)
    (hc : CuspForceControls a₀ f (cuspProfileAction f))
    {δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hδ₁a : δ₁ < hc.a₁) :
    CuspOrderedLimitZero hc.a₁ (fun ε δ =>
      (f δ / cuspProfileAction f δ) *
        ∫ t in Ioc 0 δ,
          (hc.F t + hc.C_R * (ε ^ hc.b + hc.k t ^ hc.b)) / (ε + f t) ∂volume) ↔
      (Tendsto (fun δ =>
        (f δ / cuspProfileAction f δ) *
          ∫ t in Ioc 0 δ, (hc.F t + hc.C_R * hc.k t ^ hc.b) / f t ∂volume)
          (nhdsWithin 0 (Ioo 0 hc.a₁)) (nhds 0) ∧
        (∃ δ₀, 0 < δ₀ ∧ δ₀ ≤ hc.a₁ ∧ ∀ δ ∈ Ioo 0 δ₀,
          (∫⁻ t in Ioc 0 δ,
            ENNReal.ofReal ((hc.F t + hc.C_R * hc.k t ^ hc.b) / f t) ∂volume) < ⊤) ∧
        Tendsto (fun ε => hc.C_R * ε ^ hc.b *
          ∫ t in Ioc 0 δ₁, 1 / (ε + f t) ∂volume)
          (nhdsWithin 0 (Ioi 0)) (nhds 0)) := by
  let factor : ℝ → ℝ := fun δ => f δ / cuspProfileAction f δ
  let fixed : ℝ → ℝ≥0∞ := fun δ =>
    ∫⁻ t in Ioc 0 δ,
      ENNReal.ofReal ((hc.F t + hc.C_R * hc.k t ^ hc.b) / f t) ∂volume
  let thermal : ℝ → ℝ := fun ε =>
    hc.C_R * ε ^ hc.b * ∫ t in Ioc 0 δ₁, 1 / (ε + f t) ∂volume
  let ell : ℝ≥0∞ := limsup (fun ε => ENNReal.ofReal (thermal ε)) (nhdsWithin 0 (Ioi 0))
  let fixedValue : ℝ → ℝ := fun δ =>
    factor δ * ∫ t in Ioc 0 δ, (hc.F t + hc.C_R * hc.k t ^ hc.b) / f t ∂volume
  let totalValue : ℝ → ℝ → ℝ := fun ε δ =>
    factor δ * ∫ t in Ioc 0 δ,
      (hc.F t + hc.C_R * (ε ^ hc.b + hc.k t ^ hc.b)) / (ε + f t) ∂volume
  have hfactorTop : Tendsto factor (nhdsWithin 0 (Ioi 0)) atTop := by
    simpa [factor] using longProfileFactor_tendsto f hconvex hnonneg hzero hsharp hc
  have hfactorRadius : ∃ r, 0 < r ∧ ∀ δ ∈ Ioo 0 r, 1 < factor δ :=
    long_exists_radius (hfactorTop.eventually_gt_atTop 1)
  obtain ⟨rFactor, hrFactor, hfactorLarge⟩ := hfactorRadius
  have hsplit (δ : ℝ) (hδ : δ ∈ Ioo 0 hc.a₁) :
      limsup (fun ε => ENNReal.ofReal (totalValue ε δ))
        (nhdsWithin 0 (Ioi 0)) = ENNReal.ofReal (factor δ) * (fixed δ + ell) := by
    have hs := (cuspForceSplitLimsup f hconvex hnonneg hzero hsharp hc
      hδ₁ hδ₁a hδ).1 δ hδ
    simpa [totalValue, factor, fixed, ell, thermal] using hs
  have hthermalNonneg : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0), 0 ≤ thermal ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hden (t : ℝ) : 0 < ε + f t := add_pos_of_pos_of_nonneg hε (hnonneg t)
    have hInt : 0 ≤ ∫ t in Ioc 0 δ₁, 1 / (ε + f t) ∂volume := by
      apply setIntegral_nonneg measurableSet_Ioc
      intro t _
      exact div_nonneg zero_le_one (hden t).le
    exact mul_nonneg (mul_nonneg hc.C_R_nonneg (Real.rpow_nonneg hε.le hc.b)) hInt
  constructor
  · intro hOrdered
    obtain ⟨δOrdered, hδOrdered, hδOrdereda, hinnerOne⟩ := hOrdered 1 zero_lt_one
    let δLarge := rFactor
    have hδLarge : 0 < δLarge := hrFactor
    let hfactorOne := hfactorLarge
    let δFinite := min δOrdered δLarge
    have hδFinite : 0 < δFinite := lt_min hδOrdered hδLarge
    have hδFinitea : δFinite ≤ hc.a₁ := le_trans (min_le_left _ _) hδOrdereda
    have hδFiniteLarge : δFinite ≤ δLarge := min_le_right δOrdered δLarge
    have hfixedFinite : ∀ δ ∈ Ioo 0 δFinite, fixed δ < ⊤ := by
      intro δ hδ
      have hδOrdered' : δ ∈ Ioo 0 δOrdered :=
        ⟨hδ.1, lt_of_lt_of_le hδ.2 (min_le_left _ _)⟩
      have hδLarge' : δ ∈ Ioo 0 δLarge :=
        ⟨hδ.1, lt_of_lt_of_le hδ.2 (min_le_right _ _)⟩
      obtain ⟨ε₀, hε₀, hsmall⟩ := hinnerOne δ hδOrdered'
      have hSle := long_limsup_bound ⟨ε₀, hε₀, hsmall⟩
      have hδa : δ ∈ Ioo 0 hc.a₁ :=
        ⟨hδ.1, lt_of_lt_of_le hδ.2 hδFinitea⟩
      have hfactorPos : 0 < ENNReal.ofReal (factor δ) :=
        ENNReal.ofReal_pos.mpr (lt_trans zero_lt_one (hfactorOne δ hδLarge'))
      rw [hsplit δ hδa] at hSle
      by_contra hnot
      have htop : fixed δ = ⊤ := top_unique (le_of_not_gt hnot)
      simp [htop, hfactorPos.ne'] at hSle
    have hthermalZero : ell = 0 := by
      obtain ⟨δOrdered, hδOrdered, hδOrdereda, hinnerOne⟩ := hOrdered 1 zero_lt_one
      let δ₀ := min δOrdered δLarge / 2
      have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
      have hδ₀Ordered : δ₀ < δOrdered := by
        dsimp [δ₀]
        linarith [min_le_left δOrdered δLarge]
      have hδ₀Large : δ₀ < δLarge := by
        dsimp [δ₀]
        linarith [min_le_right δOrdered δLarge]
      obtain ⟨ε₀, hε₀, hsmall⟩ := hinnerOne δ₀ ⟨hδ₀, hδ₀Ordered⟩
      have hSle := long_limsup_bound ⟨ε₀, hε₀, hsmall⟩
      have hδ₀a : δ₀ ∈ Ioo 0 hc.a₁ :=
        ⟨hδ₀, lt_of_lt_of_le hδ₀Ordered hδOrdereda⟩
      have hfactorPos : 0 < ENNReal.ofReal (factor δ₀) :=
        ENNReal.ofReal_pos.mpr (lt_trans zero_lt_one (hfactorOne δ₀ ⟨hδ₀, hδ₀Large⟩))
      have hellNeTop : ell ≠ ⊤ := by
        by_contra hellTop
        have htop : fixed δ₀ + ell = ⊤ := by simp [hellTop]
        rw [hsplit δ₀ hδ₀a] at hSle
        simp [htop, hfactorPos.ne'] at hSle
      have hellZero : ell = 0 := by
        by_contra hne
        have hellPos : 0 < ell := lt_of_le_of_ne bot_le (Ne.symm hne)
        have hyPos : 0 < ell.toReal := ENNReal.toReal_pos (ne_of_gt hellPos) hellNeTop
        obtain ⟨δBig, hδBig, hfactorBig⟩ :=
          long_exists_radius (hfactorTop.eventually_gt_atTop (2 / ell.toReal))
        let δ := min δOrdered δBig / 2
        have hδ : 0 < δ := by dsimp [δ]; positivity
        have hδOrdered' : δ < δOrdered := by
          dsimp [δ]
          linarith [min_le_left δOrdered δBig]
        have hδBig' : δ < δBig := by
          dsimp [δ]
          linarith [min_le_right δOrdered δBig]
        obtain ⟨ε₀, hε₀, hsmall⟩ := hinnerOne δ ⟨hδ, hδOrdered'⟩
        have hSle' := long_limsup_bound ⟨ε₀, hε₀, hsmall⟩
        have hδa : δ ∈ Ioo 0 hc.a₁ :=
          ⟨hδ, lt_of_lt_of_le hδOrdered' hδOrdereda⟩
        have hApos : 0 < factor δ := lt_trans (div_pos (by norm_num) hyPos)
          (hfactorBig δ ⟨hδ, hδBig'⟩)
        have hAy : 2 < factor δ * ell.toReal := by
          exact (div_lt_iff₀ hyPos).mp (hfactorBig δ ⟨hδ, hδBig'⟩)
        have hyEq : ENNReal.ofReal ell.toReal = ell := ENNReal.ofReal_toReal hellNeTop
        have hprod : ENNReal.ofReal (factor δ * ell.toReal) ≤
            ENNReal.ofReal (factor δ) * (fixed δ + ell) := by
          calc
            ENNReal.ofReal (factor δ * ell.toReal) =
                ENNReal.ofReal (factor δ) * ENNReal.ofReal ell.toReal :=
              ENNReal.ofReal_mul (le_of_lt hApos)
            _ = ENNReal.ofReal (factor δ) * ell := by rw [hyEq]
            _ ≤ ENNReal.ofReal (factor δ) * (fixed δ + ell) := by
              have hfixedNN : 0 ≤ fixed δ := zero_le
              exact mul_le_mul_of_nonneg_left
                (le_add_of_nonneg_left hfixedNN)
                (zero_le : 0 ≤ ENNReal.ofReal (factor δ))
        have hlarge : ENNReal.ofReal 1 < ENNReal.ofReal (factor δ * ell.toReal) :=
          (ENNReal.ofReal_lt_ofReal_iff (by linarith [hAy])).2 (by linarith)
        rw [hsplit δ hδa] at hSle'
        exact (not_le_of_gt hlarge) (le_trans hprod hSle')
      exact hellZero
    have hthermalTendsto : Tendsto thermal (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      (long_real_tendsto_iff_limsup_zero thermal hthermalNonneg).2 hthermalZero
    have hfixedTendsto : Tendsto fixedValue (nhdsWithin 0 (Ioo 0 hc.a₁)) (nhds 0) := by
      refine tendsto_order.2 ⟨?_, ?_⟩
      · intro a ha
        have hδsmall : ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioo 0 hc.a₁), δ < δFinite := by
          have hnhds : ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioo 0 hc.a₁), δ < δFinite := by
            have hball : ∀ᶠ δ : ℝ in nhds 0, δ < δFinite := Iio_mem_nhds hδFinite
            exact hball.filter_mono (nhdsWithin_le_nhds)
          exact hnhds
        filter_upwards [hδsmall, self_mem_nhdsWithin] with δ hδsmall hδpos
        have hδ : δ ∈ Ioo 0 δFinite := ⟨hδpos.1, hδsmall⟩
        have hfinite := hfixedFinite δ hδ
        have hfactor1 := hfactorOne δ
          ⟨hδ.1, lt_of_lt_of_le hδ.2 hδFiniteLarge⟩
        have hdata := longFixedDensity_integrable hc hconvex hzero hsharp
          (lt_of_lt_of_le hδ.2 hδFinitea) hfinite
        have hI : 0 ≤ ∫ t in Ioc 0 δ,
            (hc.F t + hc.C_R * hc.k t ^ hc.b) / f t ∂volume :=
          setIntegral_nonneg measurableSet_Ioc
            (fun t ht => longFixedDensity_nonneg hc hconvex hzero hsharp
              (lt_of_lt_of_le hδ.2 hδFinitea) ht)
        have hq : 0 ≤ fixedValue δ :=
          mul_nonneg (le_trans (le_of_lt zero_lt_one) (le_of_lt hfactor1)) hI
        exact lt_of_lt_of_le ha hq
      · intro b hb
        let η := b / 2
        have hη : 0 < η := by dsimp [η]; linarith
        obtain ⟨δOrdered, hδOrdered, hδOrdereda, hinner⟩ := hOrdered η hη
        let δ₀ := min δFinite δOrdered
        have hδ₀ : 0 < δ₀ := lt_min hδFinite hδOrdered
        have hδ₀a : δ₀ ≤ hc.a₁ := le_trans (min_le_left _ _) hδFinitea
        have hqBound : ∀ δ ∈ Ioo 0 δ₀, fixedValue δ ≤ η := by
          intro δ hδ
          have hδFinite' : δ ∈ Ioo 0 δFinite :=
            ⟨hδ.1, lt_of_lt_of_le hδ.2 (min_le_left _ _)⟩
          have hδOrdered' : δ ∈ Ioo 0 δOrdered :=
            ⟨hδ.1, lt_of_lt_of_le hδ.2 (min_le_right _ _)⟩
          obtain ⟨ε₀, hε₀, hsmall⟩ := hinner δ hδOrdered'
          have hSle := long_limsup_bound ⟨ε₀, hε₀, hsmall⟩
          have hδa : δ ∈ Ioo 0 hc.a₁ :=
            ⟨hδ.1, lt_of_lt_of_le hδ.2 hδ₀a⟩
          have hfactor1 := hfactorOne δ
            ⟨hδ.1, lt_of_lt_of_le hδ.2
              (le_trans (min_le_left δFinite δOrdered) hδFiniteLarge)⟩
          have hfinite := hfixedFinite δ hδFinite'
          have hlim := longSplitLimsup_fixed_eq f hconvex hnonneg hzero hsharp hc
            hδ₁ hδ₁a hδa hthermalZero
              (le_trans (le_of_lt zero_lt_one) (le_of_lt hfactor1)) hfinite
          have hcastle : ENNReal.ofReal (fixedValue δ) ≤ ENNReal.ofReal η := by
            rw [← hlim]
            exact hSle
          by_contra hnot
          have hηq : η < fixedValue δ := lt_of_not_ge hnot
          have hqpos : 0 < fixedValue δ := lt_trans hη hηq
          have hstrict : ENNReal.ofReal η < ENNReal.ofReal (fixedValue δ) :=
            (ENNReal.ofReal_lt_ofReal_iff hqpos).2 hηq
          exact (not_le_of_gt hstrict) hcastle
        have hδsmallN : ∀ᶠ δ : ℝ in nhds 0, δ < δ₀ := Iio_mem_nhds hδ₀
        have hδsmall : ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioo 0 hc.a₁), δ < δ₀ :=
          hδsmallN.filter_mono nhdsWithin_le_nhds
        filter_upwards [hδsmall, self_mem_nhdsWithin] with δ hδsmall hδpos
        have hδ : δ ∈ Ioo 0 δ₀ := ⟨hδpos.1, hδsmall⟩
        have hqle := hqBound δ hδ
        dsimp [η] at hqle
        linarith
    refine ⟨?_, ?_⟩
    · simpa [fixedValue, factor] using hfixedTendsto
    · refine ⟨⟨δFinite, hδFinite, hδFinitea, ?_⟩, hthermalTendsto⟩
      simpa [fixed] using hfixedFinite
  · rintro ⟨hfixedTendsto, ⟨δFinite, hδFinite, hδFinitea, hfixedFinite⟩, hthermalTendsto⟩
    have hthermalZero : ell = 0 :=
      (long_real_tendsto_iff_limsup_zero thermal hthermalNonneg).1 hthermalTendsto
    intro η hη
    let η' := η / 2
    have hη' : 0 < η' := by dsimp [η']; linarith
    have hqEvent : ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioo 0 hc.a₁), fixedValue δ < η' :=
      hfixedTendsto.eventually (Iio_mem_nhds hη')
    obtain ⟨δQ, hδQ, hqSmall⟩ := long_exists_radiusOn hqEvent
    let δ₀ := min δFinite (min rFactor δQ)
    have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
    have hδ₀a : δ₀ ≤ hc.a₁ := le_trans (min_le_left _ _) hδFinitea
    refine ⟨δ₀, hδ₀, hδ₀a, ?_⟩
    intro δ hδ
    have hδFinite' : δ ∈ Ioo 0 δFinite :=
      ⟨hδ.1, lt_of_lt_of_le hδ.2 (min_le_left _ _)⟩
    have hδFactor : δ ∈ Ioo 0 rFactor :=
      ⟨hδ.1, lt_of_lt_of_le hδ.2
        (le_trans (min_le_right δFinite (min rFactor δQ)) (min_le_left rFactor δQ))⟩
    have hδQ' : δ ∈ Ioo 0 δQ :=
      ⟨hδ.1, lt_of_lt_of_le hδ.2
        (le_trans (min_le_right δFinite (min rFactor δQ)) (min_le_right rFactor δQ))⟩
    have hfactor1 := hfactorLarge δ hδFactor
    have hfixed : fixed δ < ⊤ := hfixedFinite δ hδFinite'
    have hδa : δ ∈ Ioo 0 hc.a₁ :=
      ⟨hδ.1, lt_of_lt_of_le hδ.2 hδ₀a⟩
    have hlim := longSplitLimsup_fixed_eq f hconvex hnonneg hzero hsharp hc
      hδ₁ hδ₁a hδa hthermalZero
        (le_trans (le_of_lt zero_lt_one) (le_of_lt hfactor1)) hfixed
    have hqeta : fixedValue δ < η :=
      lt_trans (hqSmall δ hδQ' hδa) (by dsimp [η']; linarith)
    have hlimeta : limsup (fun ε => ENNReal.ofReal (totalValue ε δ))
        (nhdsWithin 0 (Ioi 0)) < ENNReal.ofReal η := by
      rw [hlim]
      exact (ENNReal.ofReal_lt_ofReal_iff hη).2 hqeta
    have hevent := eventually_lt_of_limsup_lt hlimeta
    obtain ⟨ε₀, hε₀, hεsmall⟩ := long_exists_radius hevent
    refine ⟨ε₀, hε₀, ?_⟩
    intro ε hε
    have htotal := hεsmall ε hε
    by_contra hnot
    have hge : η ≤ totalValue ε δ := le_of_not_gt hnot
    exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal hge)) htotal

end GKEK.Internal.Cusp

end
