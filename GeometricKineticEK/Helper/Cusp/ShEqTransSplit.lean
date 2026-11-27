/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.ShLemForceSplitSplitLimsup

/-!
# Transverse force criterion

Equation (sh:eq:trans-split), with. -/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace GKEK.Internal.Cusp

private lemma transProfile_positive {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop)
    {t : ℝ} (ht : t ∈ Ioo 0 hc.a₁) : 0 < f t := by
  have hnear : ∀ᶠ s in 𝓝[Ioo 0 hc.a₁] (0 : ℝ), 0 < f s := by
    filter_upwards
      [hsharp.eventually_gt_atTop 1 |>.filter_mono (nhdsWithin_mono _ Ioo_subset_Ioi_self),
        self_mem_nhdsWithin] with s hratio hs
    have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs.1
    have hratio' : 0 < f s / s ^ 2 := by linarith
    exact (div_pos_iff_of_pos_right hs2).mp hratio'
  have hltNhds : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), s < t := Iio_mem_nhds ht.1
  have hlt : ∀ᶠ s in 𝓝[Ioo 0 hc.a₁] (0 : ℝ), s < t :=
    hltNhds.filter_mono nhdsWithin_le_nhds
  have hmem : ∀ᶠ s in 𝓝[Ioo 0 hc.a₁] (0 : ℝ), s ∈ Ioo 0 hc.a₁ := self_mem_nhdsWithin
  have hne : NeBot (𝓝[Ioo 0 hc.a₁] (0 : ℝ)) := left_nhdsWithin_Ioo_neBot hc.a₁_pos
  obtain ⟨s, hs⟩ := @Filter.Eventually.exists ℝ _ _ hne (hnear.and (hlt.and hmem))
  have hsecant := hconvex.secant_mono (a := 0) (x := s) (y := t)
    (Set.mem_univ 0) (Set.mem_univ s) (Set.mem_univ t) (ne_of_gt hs.2.2.1)
    (ne_of_gt ht.1) hs.2.1.le
  have hsecant' : f s / s ≤ f t / t := by simpa [hzero] using hsecant
  exact (div_pos_iff_of_pos_right ht.1).mp
    ((div_pos hs.1 hs.2.2.1).trans_le hsecant')

private lemma transProfile_monotone {f : ℝ → ℝ}
    (hconvex : ConvexOn ℝ Set.univ f) (hnonneg : ∀ t, 0 ≤ f t)
    (hzero : f 0 = 0) {x y : ℝ} (hx : 0 < x) (hxy : x < y) : f x ≤ f y := by
  have hsecant := hconvex.secant_mono (a := 0) (x := x) (y := y)
    (Set.mem_univ 0) (Set.mem_univ x) (Set.mem_univ y) (ne_of_gt hx)
    (ne_of_gt (lt_trans hx hxy)) hxy.le
  have hsecant' : f x / x ≤ f y / y := by simpa [hzero] using hsecant
  have hcross : f x * y ≤ f y * x := (div_le_div_iff₀ hx (lt_trans hx hxy)).mp hsecant'
  have hupper : f x * (y / x) ≤ f y := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hx).2 hcross
  have hfactor : 1 ≤ y / x := (one_le_div hx).2 hxy.le
  calc
    f x = f x * 1 := by ring
    _ ≤ f x * (y / x) := mul_le_mul_of_nonneg_left hfactor (hnonneg x)
    _ ≤ f y := hupper

private noncomputable def transFixedDensity {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (hc.J t ^ 2 / (Real.sqrt (f t) * hc.k t))

private noncomputable def transThermalValue {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (ε δ₁ : ℝ) : ℝ :=
  ε * ∫ t in Ioc 0 δ₁,
    1 / (Real.sqrt (ε + f t) * (ε + hc.k t)) ∂volume

private lemma transFixedDensity_measurable {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    {δ : ℝ} (hδ : δ < hc.a₁) :
    Measurable (fun t : Ioc 0 δ => transFixedDensity hc t) := by
  have hdata : Measurable (fun t : Ioc 0 δ => hc.J t) ∧
      Measurable (fun t : Ioc 0 δ => hc.k t) := by
    have hsub : Ioc 0 δ ⊆ Ico 0 hc.a₁ := by
      rintro t ⟨ht0, htδ⟩
      exact ⟨ht0.le, htδ.trans_lt hδ⟩
    have hinc : Measurable (Set.inclusion hsub) := measurable_inclusion hsub
    have hkcont : Continuous (fun t : Ico 0 hc.a₁ => hc.k t) := by
      change Continuous ((Ico 0 hc.a₁).domRestrict hc.k)
      exact (continuousOn_iff_continuous_domRestrict).mp hc.k_locally_lipschitz.continuousOn
    exact ⟨hc.J_measurable.comp hinc, hkcont.measurable.comp (continuous_inclusion hsub).measurable⟩
  have hfc : Continuous f := by simpa using hconvex.continuousOn isOpen_univ
  have hf : Measurable (fun t : Ioc 0 δ => f t) :=
    hfc.measurable.comp continuous_subtype_val.measurable
  have hroot : Measurable (fun t : Ioc 0 δ => Real.sqrt (f t)) :=
    Real.continuous_sqrt.measurable.comp hf
  have hquot : Measurable (fun t : Ioc 0 δ =>
      hc.J t ^ 2 / (Real.sqrt (f t) * hc.k t)) :=
    hdata.1.pow_const 2 |>.div (hroot.mul hdata.2)
  exact ENNReal.measurable_ofReal.comp hquot

private lemma transFixedDensity_away_bound {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    (hnonneg : ∀ t, 0 ≤ f t) (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop)
    {δ δ₁ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < δ₁) (hδ₁a : δ₁ < hc.a₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc δ δ₁, transFixedDensity hc t ≤ ENNReal.ofReal C := by
  let K : Set ℝ := Icc δ δ₁
  have hKcompact : IsCompact K := isCompact_Icc
  have hKsub : K ⊆ Ico 0 hc.a₁ := by
    intro t ht
    exact ⟨le_trans hδ.le ht.1, lt_of_le_of_lt ht.2 hδ₁a⟩
  obtain ⟨M, hM⟩ := hc.J_locally_bounded K hKcompact hKsub
  have hMnonneg : 0 ≤ M := by
    have hJ := hc.J_nonneg δ (hKsub ⟨le_rfl, hδ₁.le⟩)
    exact hJ.trans (hM δ ⟨le_rfl, hδ₁.le⟩)
  have hfδ : 0 < f δ := transProfile_positive hc hconvex hzero hsharp
    ⟨hδ, hδ₁.trans hδ₁a⟩
  have hkδ : 0 < hc.k δ := hc.k_pos δ ⟨hδ, hδ₁.trans hδ₁a⟩
  let C : ℝ := M ^ 2 / (Real.sqrt (f δ) * hc.k δ)
  have hC : 0 ≤ C := div_nonneg (sq_nonneg _) (mul_pos (Real.sqrt_pos.mpr hfδ) hkδ).le
  refine ⟨C, hC, ?_⟩
  intro t ht
  have htIoo : t ∈ Ioo 0 hc.a₁ := ⟨lt_trans hδ ht.1, lt_of_le_of_lt ht.2 hδ₁a⟩
  have hft : f δ ≤ f t := transProfile_monotone hconvex hnonneg hzero hδ ht.1
  have hkt : hc.k δ ≤ hc.k t := hc.k_monotone
    ⟨hδ.le, hδ₁.trans hδ₁a⟩
    ⟨(lt_trans hδ ht.1).le, lt_of_le_of_lt ht.2 hδ₁a⟩ ht.1.le
  have hJ0 := hc.J_nonneg t ⟨(lt_trans hδ ht.1).le, lt_of_le_of_lt ht.2 hδ₁a⟩
  have hJle := hM t ⟨ht.1.le, ht.2⟩
  have hden0 : 0 < Real.sqrt (f δ) * hc.k δ := mul_pos (Real.sqrt_pos.mpr hfδ) hkδ
  have hdenle : Real.sqrt (f δ) * hc.k δ ≤ Real.sqrt (f t) * hc.k t := by
    exact mul_le_mul (Real.sqrt_le_sqrt hft) hkt hkδ.le (Real.sqrt_nonneg _)
  have hdenpos : 0 < Real.sqrt (f t) * hc.k t := lt_of_lt_of_le hden0 hdenle
  have hnum : hc.J t ^ 2 ≤ M ^ 2 := by nlinarith
  have hratio : hc.J t ^ 2 / (Real.sqrt (f t) * hc.k t) ≤ C := by
    dsimp [C]
    exact (div_le_div_iff₀ hdenpos hden0).2
      (mul_le_mul hnum hdenle hden0.le (sq_nonneg M))
  exact ENNReal.ofReal_le_ofReal hratio

private lemma transFixedDensity_away_lintegral_lt_top {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    (hnonneg : ∀ t, 0 ≤ f t) (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop)
    {δ δ₁ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < δ₁) (hδ₁a : δ₁ < hc.a₁) :
    (∫⁻ t in Ioc δ δ₁, transFixedDensity hc t ∂volume) < ⊤ := by
  obtain ⟨C, hC, hbound⟩ := transFixedDensity_away_bound hc hconvex hnonneg
    hzero hsharp hδ hδ₁ hδ₁a
  calc
    ∫⁻ t in Ioc δ δ₁, transFixedDensity hc t ∂volume ≤
        ∫⁻ t in Ioc δ δ₁, ENNReal.ofReal C ∂volume := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact hbound t ht
    _ = ENNReal.ofReal C * volume (Ioc δ δ₁) := by simp
    _ < ⊤ := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top)
      (measure_Ioc_lt_top (μ := volume) (a := δ) (b := δ₁))

private lemma transFixedDensity_lintegral_tendsto_zero {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    {δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hδ₁a : δ₁ < hc.a₁)
    (hfinite : (∫⁻ t in Ioc 0 δ₁, transFixedDensity hc t ∂volume) < ⊤) :
    Tendsto (fun δ => ∫⁻ t in Ioc 0 δ, transFixedDensity hc t ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let μ : Measure (Ioc 0 δ₁) := volume.comap Subtype.val
  let g : Ioc 0 δ₁ → ℝ≥0∞ := fun t => transFixedDensity hc t
  let B : ℝ → Set (Ioc 0 δ₁) := fun δ => {t | (t : ℝ) ≤ δ}
  have hg : Measurable g := by
    change Measurable (fun t : Ioc 0 δ₁ => transFixedDensity hc t)
    exact transFixedDensity_measurable hc hconvex hδ₁a
  have hB : ∀ δ, MeasurableSet (B δ) := by
    intro δ
    exact measurableSet_Iic.preimage continuous_subtype_val.measurable
  have hfin : (∫⁻ t, g t ∂μ) ≠ ⊤ := by
    have heq : (∫⁻ t, g t ∂μ) = ∫⁻ t in Ioc 0 δ₁,
        transFixedDensity hc t ∂volume := by
      have himage : (Subtype.val : Ioc 0 δ₁ → ℝ) '' Set.univ = Ioc 0 δ₁ := by
        ext x
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact t.property
        · intro hx
          exact ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩
      calc
        ∫⁻ t, g t ∂μ = ∫⁻ t in Set.univ, g t ∂μ := by simp
        _ = ∫⁻ t in Ioc 0 δ₁, transFixedDensity hc t ∂volume := by
          change ∫⁻ t in Set.univ, transFixedDensity hc (t : ℝ) ∂μ = _
          rw [setLIntegral_subtype measurableSet_Ioc Set.univ (transFixedDensity hc)]
          rw [himage]
    rw [heq]
    exact ne_of_lt hfinite
  have hDCT : Tendsto
      (fun δ => ∫⁻ t, (B δ).indicator g t ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hpoint : ∀ t : Ioc 0 δ₁,
          Tendsto (fun δ => (B δ).indicator g t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      intro t
      have hsmallNhds : ∀ᶠ δ : ℝ in 𝓝 (0 : ℝ), δ < (t : ℝ) :=
        Iio_mem_nhds t.property.1
      have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < (t : ℝ) :=
        hsmallNhds.filter_mono nhdsWithin_le_nhds
      have heq : (fun δ => (B δ).indicator g t) =ᶠ[𝓝[>] (0 : ℝ)] fun _ => 0 := by
        filter_upwards [hsmall] with δ hδ
        simp [B, not_le_of_gt hδ]
      exact tendsto_const_nhds.congr' heq.symm
    have hDCT' := tendsto_lintegral_filter_of_dominated_convergence (μ := μ)
      (F := fun δ t => (B δ).indicator g t) (f := fun _ : Ioc 0 δ₁ => 0) g
      (Filter.Eventually.of_forall fun δ => Measurable.indicator hg (hB δ))
      (Filter.Eventually.of_forall fun δ => Filter.Eventually.of_forall fun t => by
        by_cases ht : t ∈ B δ <;> simp [ht]) hfin
      (Filter.Eventually.of_forall hpoint)
    simpa using hDCT'
  have hδnhds : ∀ᶠ δ : ℝ in 𝓝 (0 : ℝ), δ < δ₁ := Iio_mem_nhds hδ₁
  have hδevent : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < δ₁ :=
    hδnhds.filter_mono nhdsWithin_le_nhds
  have hEq : (fun δ => ∫⁻ t, (B δ).indicator g t ∂μ) =ᶠ[𝓝[>] (0 : ℝ)]
      fun δ => ∫⁻ t in Ioc 0 δ, transFixedDensity hc t ∂volume := by
    filter_upwards [hδevent] with δ hδδ₁
    have himage : (Subtype.val : Ioc 0 δ₁ → ℝ) '' B δ = Ioc 0 δ := by
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t.property.1, ht⟩
      · intro hx
        refine ⟨⟨x, ⟨hx.1, le_trans hx.2 hδδ₁.le⟩⟩, hx.2, rfl⟩
    calc
      ∫⁻ t, (B δ).indicator g t ∂μ = ∫⁻ t in B δ, g t ∂μ :=
        lintegral_indicator (hB δ) g
      _ = ∫⁻ t in Ioc 0 δ, transFixedDensity hc t ∂volume := by
        rw [setLIntegral_subtype measurableSet_Ioc (B δ) (transFixedDensity hc), himage]
  exact (tendsto_congr' hEq).1 hDCT

private lemma transRealTendsto_iff_limsup_ofReal_eq_zero {ι : Type*} {F : Filter ι}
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

private lemma transK_nonneg {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) {δ₁ t : ℝ}
    (hδ₁ : δ₁ < hc.a₁) (ht : t ∈ Ioc 0 δ₁) : 0 ≤ hc.k t := by
  have hzero : (0 : ℝ) ∈ Ico 0 hc.a₁ := ⟨le_rfl, hc.a₁_pos⟩
  have htIco : t ∈ Ico 0 hc.a₁ := ⟨ht.1.le, lt_of_le_of_lt ht.2 hδ₁⟩
  have hmono := hc.k_monotone hzero htIco ht.1.le
  simpa [hc.k_zero] using hmono

private lemma transThermal_nonneg {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hnonneg : ∀ t, 0 ≤ f t)
    {δ₁ ε : ℝ} (hδ₁ : δ₁ < hc.a₁) (hε : 0 < ε) :
    0 ≤ transThermalValue hc ε δ₁ := by
  have hInt : 0 ≤ ∫ t in Ioc 0 δ₁,
      1 / (Real.sqrt (ε + f t) * (ε + hc.k t)) ∂volume := by
    apply setIntegral_nonneg measurableSet_Ioc
    intro t ht
    have hroot : 0 < Real.sqrt (ε + f t) :=
      Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hε (hnonneg t))
    have hk : 0 < ε + hc.k t :=
      add_pos_of_pos_of_nonneg hε (transK_nonneg hc hδ₁ ht)
    exact div_nonneg (by positivity) (mul_pos hroot hk).le
  exact mul_nonneg hε.le hInt

/-- Equation (sh:eq:trans-split), proved from the limsup decomposition. It identifies the ordered
transverse limit with finiteness of the fixed force integral and vanishing of the
endpoint-independent thermal term. -/
theorem cuspTransverseSplitCriterion {a₀ : ℝ} (f : ℝ → ℝ)
    (hconvex : ConvexOn ℝ Set.univ f) (hnonneg : ∀ t, 0 ≤ f t) (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop)
    (hc : CuspForceControls a₀ f (cuspProfileAction f))
    {δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hδ₁a : δ₁ < hc.a₁) :
    CuspOrderedLimitZero hc.a₁ (fun ε δ =>
      ∫ t in Ioc 0 δ,
        (ε + hc.J t ^ 2) / (Real.sqrt (ε + f t) * (ε + hc.k t)) ∂volume) ↔
      ((∫⁻ t in Ioc 0 δ₁,
          ENNReal.ofReal (hc.J t ^ 2 / (Real.sqrt (f t) * hc.k t)) ∂volume) < ⊤ ∧
        Tendsto (fun ε => ε * ∫ t in Ioc 0 δ₁,
          1 / (Real.sqrt (ε + f t) * (ε + hc.k t)) ∂volume)
          (𝓝[>] 0) (𝓝 0)) := by
  classical
  let fixed : ℝ → ENNReal := fun δ =>
    ∫⁻ t in Ioc 0 δ,
      ENNReal.ofReal (hc.J t ^ 2 / (Real.sqrt (f t) * hc.k t)) ∂volume
  let thermal : ℝ → ℝ := fun ε => ε *
    ∫ t in Ioc 0 δ₁,
      1 / (Real.sqrt (ε + f t) * (ε + hc.k t)) ∂volume
  let ell : ENNReal := limsup (fun ε => ENNReal.ofReal (thermal ε)) (𝓝[>] 0)
  have hsplit (δ : ℝ) (hδ : δ ∈ Ioo 0 hc.a₁) :
      limsup (fun ε => ENNReal.ofReal
        (∫ t in Ioc 0 δ,
          (ε + hc.J t ^ 2) / (Real.sqrt (ε + f t) * (ε + hc.k t)) ∂volume))
          (𝓝[>] 0) = fixed δ + ell := by
    have h := (cuspForceSplitLimsup f hconvex hnonneg hzero hsharp hc hδ₁ hδ₁a hδ).2 δ hδ
    simpa only [fixed, ell, thermal] using h
  constructor
  · intro hOrdered
    have hellBound : ∀ η : ℝ, 0 < η → ell ≤ ENNReal.ofReal η := by
      intro η hη
      obtain ⟨δ₀, hδ₀, hδ₀a, hsmallδ⟩ := hOrdered η hη
      let δ : ℝ := δ₀ / 2
      have hδ : 0 < δ := by dsimp [δ]; positivity
      have hδδ₀ : δ < δ₀ := by dsimp [δ]; linarith
      have hδa : δ < hc.a₁ := lt_of_lt_of_le hδδ₀ hδ₀a
      obtain ⟨ε₀, hε₀, hbound⟩ := hsmallδ δ ⟨hδ, hδδ₀⟩
      have hεnhds : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), ε < ε₀ := Iio_mem_nhds hε₀
      have hεevent : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < ε₀ :=
        hεnhds.filter_mono nhdsWithin_le_nhds
      have htotalEvent : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          ∫ t in Ioc 0 δ,
            (ε + hc.J t ^ 2) / (Real.sqrt (ε + f t) * (ε + hc.k t)) ∂volume < η := by
        filter_upwards [hεevent, self_mem_nhdsWithin] with ε hεsmall hεpos
        exact hbound ε ⟨hεpos, hεsmall⟩
      have hlimsup := limsup_le_of_le (h := htotalEvent.mono fun _ hx =>
        ENNReal.ofReal_le_ofReal hx.le)
      have hδmem : δ ∈ Ioo 0 hc.a₁ := ⟨hδ, hδa⟩
      rw [hsplit δ hδmem] at hlimsup
      have hell_le : ell ≤ fixed δ + ell := by
        calc
          ell ≤ ell + fixed δ := le_add_of_nonneg_right zero_le
          _ = fixed δ + ell := add_comm _ _
      exact le_trans hell_le hlimsup
    have hellzero : ell = 0 := by
      by_contra hne
      have hpos : 0 < ell := lt_of_le_of_ne bot_le (Ne.symm hne)
      by_cases htop : ell = ⊤
      · have hle := hellBound 1 zero_lt_one
        simp [htop] at hle
      · obtain ⟨y, hy0, hyell⟩ := exists_between hpos
        have hyTop : y ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hyell le_top)
        have hη : 0 < y.toReal := ENNReal.toReal_pos (ne_of_gt hy0) hyTop
        have hyEq : ENNReal.ofReal y.toReal = y := ENNReal.ofReal_toReal hyTop
        have hle := hellBound y.toReal hη
        rw [hyEq] at hle
        exact (not_le_of_gt hyell) hle
    have hfiniteSmall : ∃ δ, 0 < δ ∧ δ < δ₁ ∧
        fixed δ < ⊤ := by
      obtain ⟨δ₀, hδ₀, hδ₀a, hsmallδ⟩ := hOrdered 1 zero_lt_one
      let δ : ℝ := min δ₀ δ₁ / 2
      have hδ : 0 < δ := by dsimp [δ]; positivity
      have hδδ₀ : δ < δ₀ := by dsimp [δ]; linarith [min_le_left δ₀ δ₁]
      have hδδ₁ : δ < δ₁ := by dsimp [δ]; linarith [min_le_right δ₀ δ₁]
      have hδa : δ < hc.a₁ := lt_of_lt_of_le hδδ₀ hδ₀a
      obtain ⟨ε₀, hε₀, hbound⟩ := hsmallδ δ ⟨hδ, hδδ₀⟩
      have hεnhds : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), ε < ε₀ := Iio_mem_nhds hε₀
      have hεevent : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < ε₀ :=
        hεnhds.filter_mono nhdsWithin_le_nhds
      have htotalEvent : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          ∫ t in Ioc 0 δ,
            (ε + hc.J t ^ 2) / (Real.sqrt (ε + f t) * (ε + hc.k t)) ∂volume < 1 := by
        filter_upwards [hεevent, self_mem_nhdsWithin] with ε hεsmall hεpos
        exact hbound ε ⟨hεpos, hεsmall⟩
      have hlimsup := limsup_le_of_le (h := htotalEvent.mono fun _ hx =>
        ENNReal.ofReal_le_ofReal hx.le)
      have hδmem : δ ∈ Ioo 0 hc.a₁ := ⟨hδ, hδa⟩
      rw [hsplit δ hδmem] at hlimsup
      have hfixed : fixed δ ≤ ENNReal.ofReal 1 := by
        calc
          fixed δ ≤ fixed δ + ell := le_add_of_nonneg_right zero_le
          _ ≤ ENNReal.ofReal 1 := hlimsup
      exact ⟨δ, hδ, hδδ₁, lt_of_le_of_lt hfixed ENNReal.ofReal_lt_top⟩
    obtain ⟨δ, hδ, hδδ₁, hfixedδ⟩ := hfiniteSmall
    have haway := transFixedDensity_away_lintegral_lt_top hc hconvex hnonneg
      hzero hsharp hδ hδδ₁ hδ₁a
    have hsets : Ioc 0 δ ∪ Ioc δ δ₁ = Ioc 0 δ₁ := by
      ext t
      simp only [mem_union, mem_Ioc]
      constructor
      · rintro (⟨ht0, htδ⟩ | ⟨htδ, htδ₁⟩)
        · exact ⟨ht0, le_trans htδ hδδ₁.le⟩
        · exact ⟨lt_trans hδ htδ, htδ₁⟩
      · rintro ⟨ht0, htδ₁⟩
        by_cases htδ : t ≤ δ
        · exact Or.inl ⟨ht0, htδ⟩
        · exact Or.inr ⟨lt_of_not_ge htδ, htδ₁⟩
    have hdisj : Disjoint (Ioc 0 δ) (Ioc δ δ₁) := by
      rw [Set.disjoint_left]
      intro t ht₁ ht₂
      exact (not_lt_of_ge ht₁.2) ht₂.1
    have hfixedEq : fixed δ₁ = fixed δ +
        ∫⁻ t in Ioc δ δ₁,
          ENNReal.ofReal (hc.J t ^ 2 / (Real.sqrt (f t) * hc.k t)) ∂volume := by
      dsimp [fixed]
      rw [← hsets, lintegral_union measurableSet_Ioc hdisj]
    have hfixedFinal : fixed δ₁ < ⊤ := by
      rw [hfixedEq]
      exact ENNReal.add_lt_top.mpr ⟨hfixedδ, haway⟩
    have hthermalNonneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ thermal ε := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact transThermal_nonneg hc hnonneg hδ₁a hε
    have hthermal := (transRealTendsto_iff_limsup_ofReal_eq_zero thermal hthermalNonneg).2 hellzero
    exact ⟨by simpa [fixed, transFixedDensity] using hfixedFinal,
      by simpa [thermal] using hthermal⟩
  · rintro ⟨hfixedFinite, hthermal⟩
    have hthermalNonneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ thermal ε := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact transThermal_nonneg hc hnonneg hδ₁a hε
    have hellzero : ell = 0 :=
      (transRealTendsto_iff_limsup_ofReal_eq_zero thermal hthermalNonneg).1 hthermal
    have hfixedSmall : Tendsto fixed (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      apply transFixedDensity_lintegral_tendsto_zero hc hconvex hδ₁ hδ₁a
      simpa [fixed, transFixedDensity] using hfixedFinite
    intro η hη
    have hhalf : 0 < η / 2 := by linarith
    have hfixedEvent : ∀ᶠ δ in 𝓝[>] (0 : ℝ), fixed δ < ENNReal.ofReal (η / 2) :=
      hfixedSmall.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hhalf))
    obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hfixedEvent
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
    let δ₀ : ℝ := min r hc.a₁
    have hδ₀ : 0 < δ₀ := lt_min hr hc.a₁_pos
    have hδ₀a : δ₀ ≤ hc.a₁ := min_le_right r hc.a₁
    refine ⟨δ₀, hδ₀, hδ₀a, ?_⟩
    intro δ hδ
    have hδr : δ < r := lt_of_lt_of_le hδ.2 (min_le_left r hc.a₁)
    have hδball : δ ∈ Metric.ball (0 : ℝ) r := by
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hδ.1] using hδr
    have hfixedδ : fixed δ < ENNReal.ofReal (η / 2) :=
      hVsub ⟨hball hδball, hδ.1⟩
    have hfixedδ' : fixed δ < ENNReal.ofReal η := by
      exact hfixedδ.trans ((ENNReal.ofReal_lt_ofReal_iff hη).2 (by linarith))
    have hδa : δ < hc.a₁ := lt_of_lt_of_le hδ.2 hδ₀a
    have hδmem : δ ∈ Ioo 0 hc.a₁ := ⟨hδ.1, hδa⟩
    have hlimsup : limsup (fun ε => ENNReal.ofReal
        (∫ t in Ioc 0 δ,
          (ε + hc.J t ^ 2) / (Real.sqrt (ε + f t) * (ε + hc.k t)) ∂volume))
          (𝓝[>] 0) < ENNReal.ofReal η := by
      rw [hsplit δ hδmem, hellzero]
      simpa using hfixedδ'
    have htotalEvent : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ENNReal.ofReal (∫ t in Ioc 0 δ,
          (ε + hc.J t ^ 2) / (Real.sqrt (ε + f t) * (ε + hc.k t)) ∂volume) <
            ENNReal.ofReal η := eventually_lt_of_limsup_lt hlimsup
    have hrealEvent : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∫ t in Ioc 0 δ,
          (ε + hc.J t ^ 2) / (Real.sqrt (ε + f t) * (ε + hc.k t)) ∂volume < η := by
      filter_upwards [htotalEvent] with ε hε
      by_contra hnot
      have hηε : η ≤ ∫ t in Ioc 0 δ,
          (ε + hc.J t ^ 2) / (Real.sqrt (ε + f t) * (ε + hc.k t)) ∂volume := le_of_not_gt hnot
      exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal hηε)) hε
    obtain ⟨W, hW, hWsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hrealEvent
    obtain ⟨ε₀, hε₀, hεball⟩ := Metric.mem_nhds_iff.mp hW
    refine ⟨ε₀, hε₀, ?_⟩
    intro ε hε
    have hεball' : ε ∈ Metric.ball (0 : ℝ) ε₀ := by
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε.1] using hε.2
    exact hWsub ⟨hεball hεball', hε.1⟩

end Cusp
end Internal
end GKEK
