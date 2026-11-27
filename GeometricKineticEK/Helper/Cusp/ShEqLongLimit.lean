/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.ShEqLongStart
public import GeometricKineticEK.Helper.Cusp.ShEqProfileLimits
public import GeometricKineticEK.Helper.Cusp.ShEqWidth

/-!
# Vanishing of the longitudinal entrance barrier

Equation (sh:eq:long-limit). -/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Interval

namespace GKEK.Internal.Cusp

private lemma cuspLongLimit_existsRadius {P : ℝ → Prop}
    (hP : ∀ᶠ x : ℝ in nhdsWithin 0 (Ioi 0), P x) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Ioo 0 r, P x := by
  obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hP
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨r, hr, ?_⟩
  intro x hx
  have hxball : x ∈ Metric.ball (0 : ℝ) r := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hx.1] using hx.2
  exact hVsub ⟨hball hxball, hx.1⟩

private lemma cuspLongControlBounds {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) {δ : ℝ} (hδ₀ : 0 < δ) (hδ : δ < hc.a₁) :
    ∃ MF : ℝ, 0 ≤ MF ∧ ∀ t ∈ Ioc 0 δ,
      0 ≤ hc.F t ∧ hc.F t ≤ MF ∧ 0 ≤ hc.k t ∧ hc.k t ≤ hc.k δ := by
  let K : Set ℝ := Icc 0 δ
  have hKsub : K ⊆ Ico 0 hc.a₁ := by
    intro t ht
    exact ⟨ht.1, lt_of_le_of_lt ht.2 hδ⟩
  obtain ⟨MF, hMF⟩ := hc.F_locally_bounded K isCompact_Icc hKsub
  have hMFnonneg : 0 ≤ MF := by
    have h0 := hMF 0 (by simp [K, hδ₀.le])
    exact (hc.F_nonneg 0 (by simpa using hc.a₁_pos)).trans h0
  refine ⟨MF, hMFnonneg, ?_⟩
  intro t ht
  have htK : t ∈ K := ⟨le_of_lt ht.1, ht.2⟩
  have htIco : t ∈ Ico 0 hc.a₁ := hKsub htK
  have hδIco : δ ∈ Ico 0 hc.a₁ := ⟨hδ₀.le, hδ⟩
  have hkt0 : 0 ≤ hc.k t := by
    have h := hc.k_monotone (by simpa using hc.a₁_pos) htIco ht.1.le
    simpa [hc.k_zero] using h
  have hktδ : hc.k t ≤ hc.k δ := hc.k_monotone htIco hδIco ht.2
  exact ⟨hc.F_nonneg t htIco, hMF t htK, hkt0, hktδ⟩

private lemma cuspLongIntegrableOnOfBound {δ : ℝ} {g : ℝ → ℝ} {C : ℝ}
    (hg : Measurable (fun t : Ioc 0 δ => g t))
    (hbound : ∀ t ∈ Ioc 0 δ, 0 ≤ g t ∧ g t ≤ C) :
    IntegrableOn g (Ioc 0 δ) volume := by
  apply IntegrableOn.of_bound measure_Ioc_lt_top
    ((aemeasurable_restrict_of_measurable_subtype measurableSet_Ioc hg).aestronglyMeasurable)
    C
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (hbound t ht).1]
  exact (hbound t ht).2

private lemma cuspLongForceMeasurable {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    {δ ε m : ℝ} (hδ : δ < hc.a₁) :
    Measurable (fun t : Ioc 0 δ =>
      (hc.F t + hc.C_R * m * (ε ^ hc.b + hc.k t ^ hc.b)) / (ε + f t)) := by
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
  have hf : Continuous f := by simpa using hconvex.continuousOn isOpen_univ
  have hfmeas : Measurable (fun t : Ioc 0 δ => f t) :=
    hf.measurable.comp continuous_subtype_val.measurable
  exact (hF.add (measurable_const.mul (measurable_const.add hkpow))).div
    (measurable_const.add hfmeas)

private lemma cuspLongForceIntegrable {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    (hnonneg : ∀ t, 0 ≤ f t) {δ ε m : ℝ} (hδ₀ : 0 < δ) (hδ : δ < hc.a₁)
    (hε : 0 < ε) (hm : 0 ≤ m) :
    IntegrableOn (fun t =>
      (hc.F t + hc.C_R * m * (ε ^ hc.b + hc.k t ^ hc.b)) / (ε + f t))
      (Ioc 0 δ) volume := by
  obtain ⟨MF, hMF, hbounds⟩ := cuspLongControlBounds hc hδ₀ hδ
  let N : ℝ := MF + hc.C_R * m * (ε ^ hc.b + hc.k δ ^ hc.b)
  have hkδ : 0 ≤ hc.k δ := (hbounds δ ⟨hδ₀, le_rfl⟩).2.2.1
  have hN : 0 ≤ N := by
    dsimp [N]
    exact add_nonneg hMF (mul_nonneg (mul_nonneg hc.C_R_nonneg hm)
      (add_nonneg (Real.rpow_nonneg hε.le hc.b)
        (Real.rpow_nonneg hkδ hc.b)))
  refine cuspLongIntegrableOnOfBound (C := N / ε)
    (cuspLongForceMeasurable hc hconvex hδ) ?_
  intro t ht
  rcases hbounds t ht with ⟨hF0, hFle, hk0, hktδ⟩
  have hktpow0 : 0 ≤ hc.k t ^ hc.b := Real.rpow_nonneg hk0 hc.b
  have hktpowδ : hc.k t ^ hc.b ≤ hc.k δ ^ hc.b :=
    Real.rpow_le_rpow hk0 hktδ hc.b_pos.le
  have hεpow : 0 ≤ ε ^ hc.b := Real.rpow_nonneg hε.le hc.b
  have hnum0 : 0 ≤ hc.F t + hc.C_R * m * (ε ^ hc.b + hc.k t ^ hc.b) := by
    exact add_nonneg hF0 (mul_nonneg (mul_nonneg hc.C_R_nonneg hm)
      (add_nonneg hεpow hktpow0))
  have hnumle : hc.F t + hc.C_R * m * (ε ^ hc.b + hc.k t ^ hc.b) ≤ N := by
    dsimp [N]
    exact add_le_add hFle (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl hktpowδ) (mul_nonneg hc.C_R_nonneg hm))
  have hden : 0 < ε + f t := add_pos_of_pos_of_nonneg hε (hnonneg t)
  have hdenle : ε ≤ ε + f t := le_add_of_nonneg_right (hnonneg t)
  have hdiv0 := div_nonneg hnum0 hden.le
  have hdivle :
      (hc.F t + hc.C_R * m * (ε ^ hc.b + hc.k t ^ hc.b)) / (ε + f t) ≤ N / ε := by
    apply (div_le_div_iff₀ hden hε).2
    calc
      (hc.F t + hc.C_R * m * (ε ^ hc.b + hc.k t ^ hc.b)) * ε ≤ N * ε :=
        mul_le_mul_of_nonneg_right hnumle hε.le
      _ ≤ N * (ε + f t) := mul_le_mul_of_nonneg_left hdenle hN
  exact ⟨hdiv0, hdivle⟩

/-- Proves equation (sh:eq:long-limit): the fixed-width longitudinal entrance barrier has the stated
ordered zero limit. -/
theorem cuspLongitudinalEntranceLimit {d : ℕ} {a₀ : ℝ}
    (Y₀ : Set (EuclideanSpace ℝ (Fin (d - 1))))
    (G : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (Rtilde : ℝ → EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (f : ℝ → ℝ) (hfconvex : ConvexOn ℝ Set.univ f)
    (hfnonneg : ∀ t, 0 ≤ f t) (hfzero : f 0 = 0)
    (hsharp : Filter.Tendsto (fun t : ℝ => f t / t ^ 2)
      (nhdsWithin 0 (Ioi 0)) atTop)
    (force : CuspGeneralForceSide a₀ 1 Y₀ f G Rtilde)
    (P γ δ₀ c₀ C₀ ε₀ thetaStar Cparallel : ℝ)
    (hP : 0 < P) (hγ : 0 < γ) (_hδ₀ : 0 < δ₀) (_hc₀ : 0 < c₀)
    (_hC₀ : 0 < C₀) (hε₀ : 0 < ε₀) (hthetaStar : 0 < thetaStar)
    (hCparallel : 0 < Cparallel) (Ebar : ℝ → ℝ → ℝ)
    (hcurve : ∀ ε ∈ Ioo 0 ε₀,
      Ebar ε 0 = ε * P ^ 2 / 2 ∧ ∀ t ∈ Icc 0 δ₀,
        HasDerivAt (Ebar ε)
          (γ * (ε / Real.sqrt (2 * (Ebar ε t + f t)) -
            Real.sqrt (2 * (Ebar ε t + f t)))) t)
    (_hspeed : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 δ₀,
      c₀ * (ε + f t) ≤ 2 * (Ebar ε t + f t) ∧
      2 * (Ebar ε t + f t) ≤ C₀ * (ε + f t) ∧
      0 < Real.sqrt (2 * (Ebar ε t + f t))) :
    Filter.Tendsto (fun δ => thetaStar * γ * cuspProfileAction f δ / f δ)
        (nhdsWithin 0 (Ioo 0 δ₀)) (nhds 0) ∧
      ∀ K, 1 ≤ K → CuspOrderedLimitZero force.controls.a₁ (fun ε δ =>
        cuspLongitudinalBarrier f force.controls.F force.controls.k Cparallel
          force.controls.C_R force.controls.b ε
          (thetaStar * γ * cuspProfileAction f δ / f δ) K δ (Ebar ε) 0
          (Real.sqrt ε * P)) := by
  have hwidth := cuspTubeWidthLimit (a₀ := a₀) f force.controls.k hfconvex hfnonneg hfzero hsharp
    thetaStar γ hthetaStar hγ
  have hwidth' : Tendsto (fun δ => thetaStar * γ * cuspProfileAction f δ / f δ)
      (nhdsWithin 0 (Ioo 0 δ₀)) (nhds 0) :=
    hwidth.1.mono_left (nhdsWithin_mono _ Ioo_subset_Ioi_self)
  refine ⟨hwidth', ?_⟩
  intro K hK
  let hc := force.controls
  have hb : 0 < hc.b := hc.b_pos
  have hKpow : 1 ≤ K ^ hc.b := Real.one_le_rpow hK hb.le
  have hKpow0 : 0 ≤ K ^ hc.b := le_trans (by norm_num) hKpow
  have hprofile := profileLimits (a₀ := hc.a₁) (δ := hc.a₁ / 2)
    f hfconvex hfnonneg hfzero hsharp hc.a₁_pos
      (div_pos hc.a₁_pos (by norm_num))
      (by linarith [hc.a₁_pos])
  have hDposEventually : ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioi 0),
      0 < cuspProfileAction f δ := by
    filter_upwards [hprofile.1.eventually_gt_atTop 1, self_mem_nhdsWithin]
      with δ hlarge hδ
    have hδsq : 0 < δ ^ 2 := sq_pos_of_pos hδ
    exact (div_pos_iff_of_pos_right hδsq).mp (lt_trans zero_lt_one hlarge)
  obtain ⟨rD, hrD, hDpos⟩ := cuspLongLimit_existsRadius hDposEventually
  have hfposEventually : ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioi 0), 0 < f δ := by
    filter_upwards [hsharp.eventually_gt_atTop 1, self_mem_nhdsWithin]
      with δ hlarge hδ
    have hδsq : 0 < δ ^ 2 := sq_pos_of_pos hδ
    have hratio : 0 < f δ / δ ^ 2 := by linarith
    exact (div_pos_iff_of_pos_right hδsq).mp hratio
  obtain ⟨rf, hrf, hfpos⟩ := cuspLongLimit_existsRadius hfposEventually
  have hforceOrdered : CuspOrderedLimitZero hc.a₁ (fun ε δ =>
      (f δ / cuspProfileAction f δ) *
        ∫ t in Ioc 0 δ,
          (hc.F t + hc.C_R * (ε ^ hc.b + hc.k t ^ hc.b)) /
            (ε + f t) ∂volume) := by
    simpa only [one_mul] using force.longitudinal_integrand
  intro η hη
  let M : ℝ := Cparallel * K ^ hc.b / (thetaStar * γ)
  have hM : 0 < M := by
    dsimp [M]
    positivity
  obtain ⟨rForce, hrForce, hrForceLe, hforceSmall⟩ :=
    hforceOrdered (η / (2 * M)) (by positivity)
  let δbar : ℝ := min rForce (min rf rD)
  have hδbar : 0 < δbar := by
    dsimp [δbar]
    exact lt_min hrForce (lt_min hrf hrD)
  have hδbarLe : δbar ≤ hc.a₁ := by
    dsimp [δbar]
    exact le_trans (min_le_left _ _) hrForceLe
  refine ⟨δbar, hδbar, hδbarLe, ?_⟩
  intro δ hδ
  have hδrForce : δ ∈ Ioo 0 rForce := ⟨hδ.1, lt_of_lt_of_le hδ.2 (min_le_left _ _)⟩
  have hδrf : δ < rf := lt_of_lt_of_le hδ.2 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδrD : δ < rD := lt_of_lt_of_le hδ.2 (le_trans (min_le_right _ _) (min_le_right _ _))
  have hδa : δ < hc.a₁ := lt_of_lt_of_le hδ.2 hδbarLe
  have hfd : 0 < f δ := hfpos δ ⟨hδ.1, hδrf⟩
  have hDd : 0 < cuspProfileAction f δ := hDpos δ ⟨hδ.1, hδrD⟩
  let θ : ℝ := thetaStar * γ * cuspProfileAction f δ / f δ
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hforceAt := hforceSmall δ hδrForce
  obtain ⟨εforce, hεforce, hforceBound⟩ := hforceAt
  have hprofileδ := profileLimits (a₀ := hc.a₁) (δ := δ)
    f hfconvex hfnonneg hfzero hsharp hc.a₁_pos hδ.1 hδa
  have hdiffLim : Tendsto (fun ε : ℝ =>
      ε * ∫ t in Icc (0 : ℝ) δ,
        Real.rpow (ε + f t) (-(3 / 2 : ℝ)) ∂volume)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := hprofileδ.2.2
  let A : ℝ := Cparallel / θ ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hdiffScaled : Tendsto (fun ε : ℝ => A *
      (ε * ∫ t in Icc (0 : ℝ) δ,
        Real.rpow (ε + f t) (-(3 / 2 : ℝ)) ∂volume))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa only [mul_zero] using hdiffLim.const_mul A
  obtain ⟨εdiff, hεdiff, hdiffSmall⟩ := cuspLongLimit_existsRadius
    (hdiffScaled.eventually (Iio_mem_nhds (by linarith : 0 < η / 2)))
  let εbar : ℝ := min ε₀ (min εforce εdiff)
  have hεbar : 0 < εbar := by
    dsimp [εbar]
    exact lt_min hε₀ (lt_min hεforce hεdiff)
  refine ⟨εbar, hεbar, ?_⟩
  intro ε hε
  have hεcurve : ε ∈ Ioo 0 ε₀ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
  have hεforce' : ε ∈ Ioo 0 εforce :=
    ⟨hε.1, lt_of_lt_of_le hε.2 (le_trans (min_le_right _ _) (min_le_left _ _))⟩
  have hεdiff' : ε ∈ Ioo 0 εdiff :=
    ⟨hε.1, lt_of_lt_of_le hε.2
      (le_trans (min_le_right _ _) (min_le_right _ _))⟩
  have hcurve0 := (hcurve ε hεcurve).1
  have hstart := cuspLongitudinalEntranceBound f hfconvex hfnonneg hfzero hsharp P
    Cparallel hP hCparallel G Y₀ Rtilde force ε δ θ K γ hε.1 hδ.1 hδa hθ hK hγ
    (Ebar ε) hcurve0
  let dkernel : ℝ → ℝ := fun t => ε * Real.rpow (ε + f t) (-(3 / 2 : ℝ))
  let fkernel : ℝ → ℝ := fun t =>
    (hc.F t + hc.C_R * K ^ hc.b * (ε ^ hc.b + hc.k t ^ hc.b)) /
      (ε + f t)
  have hdiffCont : Continuous dkernel := by
    have hfcont : Continuous f := by simpa using hfconvex.continuousOn isOpen_univ
    have hbase : Continuous (fun t : ℝ => ε + f t) := continuous_const.add hfcont
    have hbasepos : ∀ t, 0 < ε + f t := fun t => add_pos_of_pos_of_nonneg hε.1 (hfnonneg t)
    have hpow : Continuous (fun t : ℝ => Real.rpow (ε + f t) (-(3 / 2 : ℝ))) := by
      refine continuous_iff_continuousAt.mpr fun t => ?_
      have hbcont : ContinuousAt (fun s : ℝ => ε + f s) t := hbase.continuousAt
      exact hbcont.rpow_const (Or.inl (ne_of_gt (hbasepos t)))
    exact continuous_const.mul hpow
  have hdiffInt : IntervalIntegrable dkernel volume 0 δ :=
    (hdiffCont.intervalIntegrable 0 δ)
  have hforceInt : IntervalIntegrable fkernel volume 0 δ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.1.le]
    have hfconvex' : ConvexOn ℝ Set.univ (fun t => f (1 * t)) := by
      simpa using hfconvex
    have hfnonneg' : ∀ t, 0 ≤ f (1 * t) := by simpa using hfnonneg
    have hInt := cuspLongForceIntegrable hc hfconvex' hfnonneg' hδ.1 hδa hε.1 hKpow0
    simpa only [one_mul, mul_one] using hInt
  have hdiffPoint : ∀ t, Cparallel * ε /
      (θ ^ 2 * Real.rpow (ε + f t) (3 / 2 : ℝ)) = A * dkernel t := by
    intro t
    have hbase : 0 < ε + f t := add_pos_of_pos_of_nonneg hε.1 (hfnonneg t)
    have hpow : 0 < Real.rpow (ε + f t) (3 / 2 : ℝ) :=
      Real.rpow_pos_of_pos hbase _
    change Cparallel * ε /
        (θ ^ 2 * Real.rpow (ε + f t) (3 / 2 : ℝ)) =
      (Cparallel / θ ^ 2) * (ε * Real.rpow (ε + f t) (-(3 / 2 : ℝ)))
    have hpowNeg : Real.rpow (ε + f t) (-(3 / 2 : ℝ)) =
        (Real.rpow (ε + f t) (3 / 2 : ℝ))⁻¹ :=
      Real.rpow_neg hbase.le (3 / 2 : ℝ)
    rw [hpowNeg]
    field_simp [ne_of_gt hθ, ne_of_gt hbase, ne_of_gt hpow]
  have hforcePoint : ∀ t ∈ Ioc 0 δ,
      fkernel t ≤ K ^ hc.b *
        ((hc.F t + hc.C_R * (ε ^ hc.b + hc.k t ^ hc.b)) / (ε + f t)) := by
    intro t ht
    obtain ⟨_, _, hbounds⟩ := cuspLongControlBounds hc hδ.1 hδa
    rcases hbounds t ht with ⟨hF0, _, hk0, _⟩
    have hkpow0 : 0 ≤ hc.k t ^ hc.b := Real.rpow_nonneg hk0 hc.b
    have hsum0 : 0 ≤ ε ^ hc.b + hc.k t ^ hc.b :=
      add_nonneg (Real.rpow_nonneg hε.1.le hc.b) hkpow0
    have hnum : hc.F t + hc.C_R * K ^ hc.b * (ε ^ hc.b + hc.k t ^ hc.b) ≤
        K ^ hc.b * (hc.F t + hc.C_R * (ε ^ hc.b + hc.k t ^ hc.b)) := by
      have hFmul : hc.F t ≤ K ^ hc.b * hc.F t := by
        nlinarith [mul_le_mul_of_nonneg_right hKpow hF0]
      have hCRS : 0 ≤ hc.C_R * (ε ^ hc.b + hc.k t ^ hc.b) :=
        mul_nonneg hc.C_R_nonneg hsum0
      have hRmul : hc.C_R * K ^ hc.b * (ε ^ hc.b + hc.k t ^ hc.b) ≤
          K ^ hc.b * (hc.C_R * (ε ^ hc.b + hc.k t ^ hc.b)) := by
        nlinarith [mul_le_mul_of_nonneg_right hKpow hCRS]
      calc
        _ ≤ K ^ hc.b * hc.F t + K ^ hc.b *
            (hc.C_R * (ε ^ hc.b + hc.k t ^ hc.b)) := by
          exact add_le_add hFmul hRmul
        _ = _ := by ring
    have hden : 0 < ε + f t := add_pos_of_pos_of_nonneg hε.1 (hfnonneg t)
    dsimp [fkernel]
    calc
      _ ≤ (K ^ hc.b * (hc.F t + hc.C_R * (ε ^ hc.b + hc.k t ^ hc.b))) /
          (ε + f t) := div_le_div_of_nonneg_right hnum hden.le
      _ = K ^ hc.b *
          ((hc.F t + hc.C_R * (ε ^ hc.b + hc.k t ^ hc.b)) / (ε + f t)) := by ring
  have hbaseInt : IntegrableOn (fun t =>
      (hc.F t + hc.C_R * (ε ^ hc.b + hc.k t ^ hc.b)) / (ε + f t))
      (Ioc 0 δ) volume := by
    have hfconvex' : ConvexOn ℝ Set.univ (fun t => f (1 * t)) := by
      simpa using hfconvex
    have hfnonneg' : ∀ t, 0 ≤ f (1 * t) := by simpa using hfnonneg
    have hInt := cuspLongForceIntegrable hc hfconvex' hfnonneg' hδ.1 hδa hε.1 (m := 1) (by norm_num)
    have hfun : (fun t =>
        (hc.F t + hc.C_R * (ε ^ hc.b + hc.k t ^ hc.b)) / (ε + f t)) =
        (fun t =>
          (hc.F t + hc.C_R * 1 * (ε ^ hc.b + hc.k t ^ hc.b)) /
            (ε + f (1 * t))) := by
      funext t
      simp only [one_mul]
      ring
    rw [hfun]
    exact hInt
  have hforceIntOn : IntegrableOn fkernel (Ioc 0 δ) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.1.le).mp hforceInt
  have hforceMono :
      (∫ t in Ioc 0 δ, fkernel t ∂volume) ≤
        K ^ hc.b * ∫ t in Ioc 0 δ,
          (hc.F t + hc.C_R * (ε ^ hc.b + hc.k t ^ hc.b)) /
            (ε + f t) ∂volume := by
    have hmajorInt : IntegrableOn (fun t => K ^ hc.b *
        ((hc.F t + hc.C_R * (ε ^ hc.b + hc.k t ^ hc.b)) / (ε + f t)))
        (Ioc 0 δ) volume := hbaseInt.const_mul _
    have hmono := integral_mono_ae hforceIntOn hmajorInt
      (ae_restrict_mem measurableSet_Ioc |>.mono fun t ht => hforcePoint t ht)
    simpa only [integral_const_mul, smul_eq_mul] using hmono
  have hprofileEq : ε * ∫ t in Icc (0 : ℝ) δ,
      Real.rpow (ε + f t) (-(3 / 2 : ℝ)) ∂volume =
      ∫ t in (0 : ℝ)..δ, dkernel t ∂volume := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hδ.1.le,
      ← intervalIntegral.integral_const_mul ε]
  have hforceSourcePoint : ∀ t,
      Cparallel * (hc.F t + hc.C_R * K ^ hc.b *
        (ε ^ hc.b + hc.k t ^ hc.b)) / (θ * (ε + f t)) =
        (Cparallel / θ) * fkernel t := by
    intro t
    have hbase : 0 < ε + f t := add_pos_of_pos_of_nonneg hε.1 (hfnonneg t)
    dsimp [fkernel]
    field_simp [ne_of_gt hθ, ne_of_gt hbase]
  have hsumIdentity :
      (∫ t in (0 : ℝ)..δ,
        Cparallel * ε / (θ ^ 2 * (ε + f t) ^ (3 / 2 : ℝ)) +
          Cparallel * (hc.F t + hc.C_R * K ^ hc.b *
            (ε ^ hc.b + hc.k t ^ hc.b)) / (θ * (ε + f t)) ∂volume) =
        A * (ε * ∫ t in Icc (0 : ℝ) δ,
          Real.rpow (ε + f t) (-(3 / 2 : ℝ)) ∂volume) +
          (Cparallel / θ) * ∫ t in Ioc 0 δ, fkernel t ∂volume := by
    calc
      _ = ∫ t in (0 : ℝ)..δ,
          A * dkernel t + (Cparallel / θ) * fkernel t ∂volume := by
        apply intervalIntegral.integral_congr
        intro t ht
        change Cparallel * ε /
            (θ ^ 2 * Real.rpow (ε + f t) (3 / 2 : ℝ)) +
            Cparallel * (hc.F t + hc.C_R * K ^ hc.b *
              (ε ^ hc.b + hc.k t ^ hc.b)) / (θ * (ε + f t)) =
          A * dkernel t + (Cparallel / θ) * fkernel t
        rw [hdiffPoint t, hforceSourcePoint t]
      _ = (∫ t in (0 : ℝ)..δ, A * dkernel t ∂volume) +
          ∫ t in (0 : ℝ)..δ, (Cparallel / θ) * fkernel t ∂volume :=
        intervalIntegral.integral_add (hdiffInt.const_mul A)
          (hforceInt.const_mul (Cparallel / θ))
      _ = A * (∫ t in (0 : ℝ)..δ, dkernel t ∂volume) +
          (Cparallel / θ) * ∫ t in (0 : ℝ)..δ, fkernel t ∂volume := by
        simp only [intervalIntegral.integral_const_mul]
      _ = A * (ε * ∫ t in Icc (0 : ℝ) δ,
          Real.rpow (ε + f t) (-(3 / 2 : ℝ)) ∂volume) +
          (Cparallel / θ) * ∫ t in Ioc 0 δ, fkernel t ∂volume := by
        rw [← hprofileEq, intervalIntegral.integral_of_le hδ.1.le]
  have hcoeff : Cparallel / θ * K ^ hc.b = M * (f δ / cuspProfileAction f δ) := by
    dsimp [θ, M]
    field_simp [ne_of_gt hthetaStar, ne_of_gt hγ, ne_of_gt hfd, ne_of_gt hDd]
  have hforceBound' :
      (Cparallel / θ) * ∫ t in Ioc 0 δ,
        fkernel t ∂volume < η / 2 := by
    calc
      _ ≤ (Cparallel / θ) *
          (K ^ hc.b * ∫ t in Ioc 0 δ,
            (hc.F t + hc.C_R * (ε ^ hc.b + hc.k t ^ hc.b)) /
              (ε + f t) ∂volume) := by
        exact mul_le_mul_of_nonneg_left hforceMono (by positivity)
      _ = M * ((f δ / cuspProfileAction f δ) *
          ∫ t in Ioc 0 δ,
            (hc.F t + hc.C_R * (ε ^ hc.b + hc.k t ^ hc.b)) /
              (ε + f t) ∂volume) := by
        calc
          _ = (Cparallel / θ * K ^ hc.b) *
              ∫ t in Ioc 0 δ,
                (hc.F t + hc.C_R * (ε ^ hc.b + hc.k t ^ hc.b)) /
                  (ε + f t) ∂volume := by ring
          _ = (M * (f δ / cuspProfileAction f δ)) *
              ∫ t in Ioc 0 δ,
                (hc.F t + hc.C_R * (ε ^ hc.b + hc.k t ^ hc.b)) /
                  (ε + f t) ∂volume := by rw [hcoeff]
          _ = _ := by ring
      _ < M * (η / (2 * M)) := by
        exact mul_lt_mul_of_pos_left (hforceBound ε hεforce') hM
      _ = η / 2 := by field_simp [ne_of_gt hM]
  have hdiffBound' : A * (ε * ∫ t in Icc (0 : ℝ) δ,
      Real.rpow (ε + f t) (-(3 / 2 : ℝ)) ∂volume) < η / 2 :=
    hdiffSmall ε hεdiff'
  have hentranceBound :
      cuspLongitudinalBarrier f hc.F hc.k Cparallel hc.C_R hc.b ε θ K δ
        (Ebar ε) 0 (Real.sqrt ε * P) < η := by
    rw [hstart, hsumIdentity]
    linarith
  simpa [hc, θ] using hentranceBound

end GKEK.Internal.Cusp

end
