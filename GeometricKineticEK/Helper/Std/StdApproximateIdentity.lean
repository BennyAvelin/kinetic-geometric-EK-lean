/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
public import TauCeti.MeasureTheory.Function.Lp.Restriction

import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
Approximate identity helpers for momentum translations on product spaces.
-/

@[expose] public section

open scoped ENNReal Topology
open Filter MeasureTheory Metric Set TopologicalSpace
open MeasureTheory.Measure
open scoped Convolution

namespace GKEK.Internal.Std

private theorem approximateIdentity_productVolumeRightInvariant
    {A E : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    Measure.IsAddRightInvariant (volume : Measure (A × E)) := by
  refine ⟨fun v ↦ ?_⟩
  have hA : MeasurePreserving (fun a : A ↦ a + v.1)
      (volume : Measure A) volume := measurePreserving_add_right volume v.1
  have hE : MeasurePreserving (fun x : E ↦ x + v.2)
      (volume : Measure E) volume := measurePreserving_add_right volume v.2
  have hprod := hA.prod hE
  have hfun : (fun q : A × E ↦ q + v) =
      Prod.map (fun a : A ↦ a + v.1) (fun x : E ↦ x + v.2) := by
    funext q
    rfl
  rw [hfun, MeasureTheory.Measure.volume_eq_prod]
  exact hprod.map_eq

local instance instStdApproximateIdentityProductVolumeRightInvariant
    {A E : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    Measure.IsAddRightInvariant (volume : Measure (A × E)) :=
  approximateIdentity_productVolumeRightInvariant

/-- The approximate identity and translation estimates: global `Lᵖ` continuity under translations in
   the second factor. -/
theorem approximateIdentity_globalTranslation
    {A E F : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpTop : p ≠ ∞) (f : A × E → F)
    (hf : MemLp f p volume) :
    Tendsto (fun z : E ↦ eLpNorm (fun q : A × E ↦ f (q.1, q.2 - z) - f q)
      p volume) (𝓝 0) (𝓝 0) := by
  have htrans := hf.tendsto_eLpNorm_comp_add_sub hp hpTop
  have hmap : Tendsto (fun z : E ↦ ((0 : A), -z)) (𝓝 0)
      (𝓝 ((0 : A), (0 : E))) := by
    simpa using (continuous_const.prodMk continuous_neg).tendsto (0 : E)
  have hshift := htrans.comp hmap
  have hEq : (fun z : E ↦ eLpNorm
      (fun q : A × E ↦ f (q.1, q.2 - z) - f q) p volume) =
      (fun z : E ↦ eLpNorm
        (fun q : A × E ↦ f (q + ((0 : A), -z)) - f q) p volume) := by
    funext z
    congr 1
    funext q
    cases q with
    | mk a x => simp [sub_eq_add_neg]
  rw [hEq]
  exact hshift

/-- The approximate identity and translation estimates: local `Lᵖ` continuity under translations in
   the second factor. -/
theorem approximateIdentity_localTranslation
    {A E F : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpTop : p ≠ ∞)
    (Ω : Opens (A × E)) (K : Set (A × E)) (hK : IsCompact K)
    (hKΩ : K ⊆ (Ω : Set (A × E))) (f : A × E → F)
    (hLoc : ∀ K' : Set (A × E), IsCompact K' → K' ⊆ (Ω : Set (A × E)) →
      MemLp f p (volume.restrict K')) :
    Tendsto (fun z : E ↦ eLpNorm (fun q : A × E ↦ f (q.1, q.2 - z) - f q)
      p (volume.restrict K)) (𝓝 0) (𝓝 0) := by
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open Ω.2 hKΩ
  let C : Set (A × E) := Metric.cthickening δ K
  have hCcompact : IsCompact C := by
    change IsCompact (Metric.cthickening δ K)
    exact hK.cthickening
  have hCmeas : MeasurableSet C := hCcompact.measurableSet
  have hCΩ : C ⊆ (Ω : Set (A × E)) := by
    exact hδΩ
  have hfg : MemLp (C.indicator f) p volume :=
    (memLp_indicator_iff_restrict hCmeas.nullMeasurableSet).2 (hLoc C hCcompact hCΩ)
  have htrans := hfg.tendsto_eLpNorm_comp_add_sub hp hpTop
  have hshift : Tendsto (fun z : E ↦ eLpNorm
      (fun q : A × E ↦ C.indicator f (q + ((0 : A), -z)) - C.indicator f q)
      p volume) (𝓝 0) (𝓝 0) := by
    have hmap : Tendsto (fun z : E ↦ ((0 : A), -z)) (𝓝 0) (𝓝 ((0 : A), (0 : E))) := by
      simpa using (continuous_const.prodMk continuous_neg).tendsto (0 : E)
    exact htrans.comp hmap
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hshift
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with z hz
  calc eLpNorm (fun q : A × E ↦ f (q.1, q.2 - z) - f q) p (volume.restrict K)
      = eLpNorm (fun q : A × E ↦ C.indicator f (q + ((0 : A), -z)) - C.indicator f q)
          p (volume.restrict K) := by
          apply eLpNorm_congr_ae
          filter_upwards [ae_restrict_mem hK.measurableSet] with q hq
          have hqC : q ∈ C := by
            dsimp [C]
            exact closure_subset_cthickening δ K (subset_closure hq)
          have hqzC : q + ((0 : A), -z) ∈ C := by
            apply (Metric.thickening_subset_cthickening δ K)
            rw [Metric.mem_thickening_iff]
            refine ⟨q, hq, ?_⟩
            simpa [dist_eq_norm] using hz
          have hpair : q + ((0 : A), -z) = (q.1, q.2 - z) := by
            ext <;> simp [sub_eq_add_neg]
          rw [Set.indicator_of_mem hqzC, Set.indicator_of_mem hqC]
          rw [← hpair]
      _ ≤ eLpNorm (fun q : A × E ↦ C.indicator f (q + ((0 : A), -z)) - C.indicator f q)
          p volume :=
          eLpNorm_mono_measure _ (Measure.restrict_le_self (μ := volume) (s := K))

/-- The approximate identity and translation estimates: uniform approximation on a compact set for
   continuous data by normalized shrinking kernels. -/
theorem approximateIdentity_uniform
    {A E F : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F]
    (Ω : Opens (A × E)) (K : Set (A × E)) (hK : IsCompact K)
    (hKΩ : K ⊆ (Ω : Set (A × E))) (f : A × E → F)
    (hCont : ContinuousOn f (Ω : Set (A × E)))
    (η : ℕ → E → ℝ) (r : ℕ → ℝ)
    (hηnonneg : ∀ i z, 0 ≤ η i z)
    (hηint : ∀ i, (∫ z, η i z ∂volume) = 1)
    (hηsupport : ∀ i, tsupport (η i) ⊆ {z : E | ‖z‖ ≤ r i})
    (hrpos : ∀ i, 0 < r i) (hrlim : Tendsto r atTop (𝓝 0)) :
    TendstoUniformlyOn (fun i q ↦ ∫ z, (η i z) • f (q.1, q.2 - z) ∂volume)
      f atTop K := by
  classical
  let instStdApproximateIdentityUniformMeasurableSpaceF : MeasurableSpace F := borel F
  let instStdApproximateIdentityUniformBorelSpaceF : BorelSpace F := ⟨rfl⟩
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open Ω.2 hKΩ
  let C : Set (A × E) := Metric.cthickening δ K
  have hCcompact : IsCompact C := by
    change IsCompact (Metric.cthickening δ K)
    exact hK.cthickening
  have hCmeas : MeasurableSet C := hCcompact.measurableSet
  have hCΩ : C ⊆ (Ω : Set (A × E)) := hδΩ
  have hCcont : ContinuousOn f C := hCont.mono hCΩ
  have hCuniform : UniformContinuousOn f C := hCcompact.uniformContinuousOn_of_continuous hCcont
  let g : A × E → F := C.piecewise f 0
  have hgmeas : Measurable g := by
    dsimp [g]
    exact ContinuousOn.measurable_piecewise hCcont continuousOn_const hCmeas
  have hg_of_mem {q : A × E} (hq : q ∈ C) : g q = f q := by
    simp [g, hq]
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  let ε' : ℝ := ε / 2
  have hε' : 0 < ε' := by dsimp [ε']; linarith
  obtain ⟨δu, hδu, hmod⟩ := Metric.uniformContinuousOn_iff.mp hCuniform ε' hε'
  let δ₀ : ℝ := min (δ / 2) δu
  have hδ₀ : 0 < δ₀ := by
    dsimp [δ₀]
    exact lt_min (half_pos hδ) hδu
  have hR : Tendsto (fun i : ℕ ↦ 2 * r i) atTop (𝓝 0) := by
    simpa [mul_comm] using hrlim.mul_const (2 : ℝ)
  have hrsmall : ∀ᶠ i in atTop, 2 * r i < δ₀ :=
    hR.eventually (gt_mem_nhds hδ₀)
  filter_upwards [hrsmall] with i hi q hq
  let R : ℝ := 2 * r i
  have hRpos : 0 < R := by dsimp [R]; nlinarith [hrpos i]
  have hRδ : R < δ / 2 := lt_of_lt_of_le hi (min_le_left _ _)
  have hRdu : R < δu := lt_of_lt_of_le hi (min_le_right _ _)
  have hkernelSupport : Function.support (η i) ⊆ Metric.ball (0 : E) R := by
    intro z hz
    have hts : z ∈ tsupport (η i) := subset_closure hz
    have hn : ‖z‖ ≤ r i := (hηsupport i) hts
    rw [Metric.mem_ball, dist_eq_norm]
    simpa [norm_neg] using lt_of_le_of_lt hn (by dsimp [R]; nlinarith [hrpos i])
  let gq : E → F := fun y ↦ g (q.1, y)
  have hgqmeas : Measurable gq := by
    exact hgmeas.comp (measurable_const.prodMk measurable_id)
  have hImageSep : IsSeparable (f '' C) := hCcont.isSeparable_image hCcompact.isSeparable
  have hrange : Set.range gq ⊆ f '' C ∪ {0} := by
    rintro y ⟨x, rfl⟩
    by_cases hx : (q.1, x) ∈ C
    · left
      exact ⟨(q.1, x), hx, by
        exact (hg_of_mem hx).symm⟩
    · right
      simp [gq, g, hx]
  have hRangeSep : IsSeparable (Set.range gq) :=
    (hImageSep.union (finite_singleton (0 : F)).isSeparable).mono hrange
  have hgqsm : AEStronglyMeasurable gq volume := by
    rw [aestronglyMeasurable_iff_aemeasurable_separable]
    exact ⟨hgqmeas.aemeasurable, Set.range gq, hRangeSep,
      Filter.Eventually.of_forall (fun y ↦ Set.mem_range_self y)⟩
  have hqC : q ∈ C := by
    change q ∈ Metric.cthickening δ K
    exact closure_subset_cthickening δ K (subset_closure hq)
  have hgq : g q = f q := hg_of_mem hqC
  have hnear : ∀ y ∈ Metric.ball q.2 R, dist (gq y) (f q) ≤ ε' := by
    intro y hy
    have hy' : dist (q.1, y) q < R := by
      calc
        dist (q.1, y) q = max (dist q.1 q.1) (dist y q.2) := by rw [Prod.dist_eq]
        _ = dist y q.2 := by simp
        _ < R := Metric.mem_ball.mp hy
    have hqyC : (q.1, y) ∈ C := by
      change (q.1, y) ∈ Metric.cthickening δ K
      apply Metric.thickening_subset_cthickening_of_le
        (δ₁ := δ / 2) (δ₂ := δ) (by linarith [hδ]) K
      rw [Metric.mem_thickening_iff]
      refine ⟨q, hq, ?_⟩
      exact hy'.trans hRδ
    have hdist : dist q (q.1, y) < δu := by
      have hdistR : dist q (q.1, y) < R := by
        calc
          dist q (q.1, y) = max (dist q.1 q.1) (dist q.2 y) := by rw [Prod.dist_eq]
          _ = dist q.2 y := by simp
          _ < R := by simpa [dist_comm] using Metric.mem_ball.mp hy
      exact hdistR.trans hRdu
    have hval := hmod q hqC (q.1, y) hqyC hdist
    calc
      dist (gq y) (f q) = dist (f (q.1, y)) (f q) := by
        change dist (g (q.1, y)) (f q) = _
        rw [hg_of_mem hqyC]
      _ = dist (f q) (f (q.1, y)) := dist_comm _ _
      _ ≤ ε' := hval.le
  have hpoint := dist_convolution_le (f := η i) (g := gq) (x₀ := q.2)
    (R := R) (ε := ε') hε'.le hkernelSupport (hηnonneg i) (hηint i) hgqsm hnear
  have hconvEq : (∫ z, η i z • f (q.1, q.2 - z) ∂volume) =
      (η i ⋆ gq) q.2 := by
    rw [convolution_lsmul]
    apply integral_congr_ae
    filter_upwards [] with z
    by_cases hzero : η i z = 0
    · simp [hzero]
    · have hzsupp : z ∈ Function.support (η i) := by
        simpa [Function.mem_support] using hzero
      have hzball := hkernelSupport hzsupp
      have hqyC : (q.1, q.2 - z) ∈ C := by
        change (q.1, q.2 - z) ∈ Metric.cthickening δ K
        apply Metric.thickening_subset_cthickening_of_le
          (δ₁ := δ / 2) (δ₂ := δ) (by linarith [hδ]) K
        rw [Metric.mem_thickening_iff]
        refine ⟨q, hq, ?_⟩
        have hdist : dist (q.1, q.2 - z) q = ‖z‖ := by
          simp [dist_eq_norm, Prod.norm_def, norm_neg]
        rw [hdist]
        have hnorm : ‖z‖ < R := by
          have hnorm' : dist z 0 < R := by simpa [Metric.mem_ball, dist_eq_norm] using hzball
          simpa [dist_eq_norm, norm_neg] using hnorm'
        exact hnorm.trans hRδ
      simpa [gq] using
        congrArg (fun v : F ↦ η i z • v) (hg_of_mem hqyC).symm
  rw [hconvEq, dist_comm]
  exact lt_of_le_of_lt hpoint (by dsimp [ε']; linarith)

private theorem approximateIdentity_averageLp_ae_eq_pointwise
    {A E F : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpTop : p ≠ ∞) (η : E → ℝ) (hηCont : Continuous η)
    (R : ℝ) (hηsupport : tsupport η ⊆ Metric.closedBall (0 : E) R)
    (f : A × E → F) (hf : MemLp f p volume) :
    (∫ z, η z • (volume.translateLp p ((0 : A), -z) (hf.toLp f)) ∂volume) =ᵐ[volume]
      fun q : A × E ↦ ∫ z, η z • f (q.1, q.2 - z) ∂volume := by
  classical
  let instStdApproximateIdentityPointwiseMeasurableSpaceF : MeasurableSpace F := borel F
  let instStdApproximateIdentityPointwiseBorelSpaceF : BorelSpace F := ⟨rfl⟩
  let μA : Measure A := volume
  let μE : Measure E := volume
  let μQ : Measure (A × E) := volume
  have hηcompact : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R)
      (subset_trans (subset_tsupport η) hηsupport)
  have hηintegrable : Integrable η μE := hηCont.integrable_of_hasCompactSupport hηcompact
  have hshear : MeasurePreserving
      (fun p : (A × E) × E ↦ ((p.1.1, p.1.2 - p.2), p.2))
      ((μA.prod μE).prod μE) ((μA.prod μE).prod μE) := by
    let hAssoc := measurePreserving_prodAssoc μA μE μE
    let hMiddle : MeasurePreserving
        (fun p : A × (E × E) ↦ (p.1, (p.2.1 - p.2.2, p.2.2)))
        (μA.prod (μE.prod μE)) (μA.prod (μE.prod μE)) :=
      (MeasurePreserving.id μA).prod (measurePreserving_sub_prod μE μE)
    have hcomp := hAssoc.symm.comp (hMiddle.comp hAssoc)
    convert hcomp using 1
    ext ⟨⟨a, x⟩, z⟩
    all_goals simp [Function.comp_apply, MeasurableEquiv.prodAssoc]
  have hshift : QuasiMeasurePreserving
      (fun p : (A × E) × E ↦ (p.1.1, p.1.2 - p.2))
      ((μA.prod μE).prod μE) (μA.prod μE) := by
    have h := Measure.quasiMeasurePreserving_fst.comp hshear.quasiMeasurePreserving
    convert h using 1
    ext ⟨⟨a, x⟩, z⟩
    all_goals simp [Function.comp_apply]
  have hshiftAEM : AEStronglyMeasurable
      (fun p : (A × E) × E ↦ f (p.1.1, p.1.2 - p.2))
      ((μA.prod μE).prod μE) := by
    have h := hf.aestronglyMeasurable.comp_quasiMeasurePreserving hshift
    convert h using 1
    ext ⟨⟨a, x⟩, z⟩
    simp [Function.comp_apply]
  have hηAEM : AEStronglyMeasurable
      (fun p : (A × E) × E ↦ η p.2) ((μA.prod μE).prod μE) := by
    exact (hηCont.measurable.comp measurable_snd).aestronglyMeasurable
  have hJointAEM : AEStronglyMeasurable
      (Function.uncurry fun q : A × E ↦ fun z : E ↦ η z • f (q.1, q.2 - z))
      ((μA.prod μE).prod μE) := by
    convert hηAEM.smul hshiftAEM using 1
    ext ⟨⟨a, x⟩, z⟩
    simp
  have hμQeq : μA.prod μE = μQ := by
    dsimp [μA, μE, μQ]
    exact Measure.volume_eq_prod A E
  have hJointAEMvol : AEStronglyMeasurable
      (Function.uncurry fun q : A × E ↦ fun z : E ↦ η z • f (q.1, q.2 - z))
      ((μQ).prod μE) := by
    simpa only [hμQeq] using hJointAEM
  have hJointFor (s : Set (A × E)) (hμs : μQ s < ∞) : Integrable
      (Function.uncurry fun q : A × E ↦ fun z : E ↦ η z • f (q.1, q.2 - z))
      ((μQ.restrict s).prod μE) := by
    let instStdApproximateIdentityFiniteRestrictForJoint : IsFiniteMeasure (μQ.restrict s) :=
      isFiniteMeasure_restrict.2 hμs.ne
    have hJointAEMs : AEStronglyMeasurable
        (Function.uncurry fun q : A × E ↦ fun z : E ↦ η z • f (q.1, q.2 - z))
        ((μQ.restrict s).prod μE) :=
      hJointAEMvol.mono_measure
        (Measure.prod_mono (Measure.restrict_le_self (μ := μQ) (s := s)) le_rfl)
    let R₁ := Set.LpToL1RestrictCLM (𝕜 := ℝ) (F := F) (p := p) s hμs
    have hbound (z : E) : ∫ q in s, ‖f (q.1, q.2 - z)‖ ∂μQ ≤
        ‖R₁‖ * ‖hf.toLp f‖ := by
      calc
        ∫ q in s, ‖f (q.1, q.2 - z)‖ ∂μQ =
            ‖R₁ (volume.translateLp p ((0 : A), -z) (hf.toLp f))‖ := by
          rw [L1.norm_eq_integral_norm]
          refine integral_congr_ae ?_
          filter_upwards [Set.LpToL1RestrictCLM_coeFn (𝕜 := ℝ) s hμs
              (volume.translateLp p ((0 : A), -z) (hf.toLp f)),
            ae_restrict_of_ae (hf.coeFn_translateLp_toLp ((0 : A), -z))] with q h₁ h₂
          rw [h₁, h₂]
          have hpair : q + ((0 : A), -z) = (q.1, q.2 - z) := by
            ext <;> simp [sub_eq_add_neg]
          rw [← hpair]
        _ ≤ ‖R₁‖ * ‖hf.toLp f‖ := by
          rw [← LinearIsometryEquiv.norm_map
            (volume.translateLp p ((0 : A), -z)) (hf.toLp f)]
          exact R₁.le_opNorm _
    refine (integrable_prod_iff' hJointAEMs).2 ⟨ae_of_all _ fun z ↦ ?_, ?_⟩
    · have hmem : MemLp (fun q : A × E ↦ f (q.1, q.2 - z)) p μQ := by
        have h := hf.comp_measurePreserving
          (measurePreserving_add_right μQ ((0 : A), -z))
        convert h using 1
        ext q
        have hpair : q + ((0 : A), -z) = (q.1, q.2 - z) := by
          ext <;> simp [sub_eq_add_neg]
        rw [← hpair]
        rfl
      exact ((hmem.restrict s).integrable Fact.out).smul (η z)
    · refine (hηintegrable.norm.mul_const (‖R₁‖ * ‖hf.toLp f‖)).mono'
        hJointAEMs.prod_swap.norm.integral_prod_right' (ae_of_all _ fun z ↦ ?_)
      simp only [Function.uncurry_apply_pair, norm_smul, integral_const_mul]
      rw [Real.norm_of_nonneg
        (mul_nonneg (norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hbound z) (norm_nonneg _)
  have hAE : (∫ z, η z • (volume.translateLp p ((0 : A), -z) (hf.toLp f)) ∂μE) =ᵐ[μQ]
      fun q : A × E ↦ ∫ z, η z • f (q.1, q.2 - z) ∂μE := by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite ?_ ?_ ?_
    · intro s hs hμs
      let instStdApproximateIdentityFiniteRestrictLp : IsFiniteMeasure (μQ.restrict s) :=
        isFiniteMeasure_restrict.2 hμs.ne
      exact ((Lp.memLp (∫ z, η z •
        (volume.translateLp p ((0 : A), -z) (hf.toLp f)) ∂μE)).restrict s).integrable Fact.out
    · intro s hs hμs
      let instStdApproximateIdentityFiniteRestrictAE : IsFiniteMeasure (μQ.restrict s) :=
        isFiniteMeasure_restrict.2 hμs.ne
      exact (hJointFor s hμs).integral_prod_left
    · intro s hs hμs
      let instStdApproximateIdentityFiniteRestrictIntegral : IsFiniteMeasure (μQ.restrict s) :=
        isFiniteMeasure_restrict.2 hμs.ne
      let S := Set.setIntegralLp (𝕜 := ℝ) (F := F) (p := p) s hμs
      have hIntLp : Integrable
          (fun z : E ↦ η z • (volume.translateLp p ((0 : A), -z) (hf.toLp f))) μE := by
        have hTcont (u : Lp F p μQ) : Continuous
            (fun z : E ↦ volume.translateLp p ((0 : A), -z) u) := by
          exact (Measure.continuous_translateLp hpTop u).comp
            (continuous_const.prodMk continuous_neg)
        have hcont : Continuous
            (fun z : E ↦ η z • (volume.translateLp p ((0 : A), -z) (hf.toLp f))) :=
          hηCont.smul (hTcont (hf.toLp f))
        have hsupp : HasCompactSupport
            (fun z : E ↦ η z • (volume.translateLp p ((0 : A), -z) (hf.toLp f))) := by
          apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R)
          intro z hz
          have hηz : η z ≠ 0 := by
            intro hz0
            apply hz
            simp [hz0]
          exact hηsupport (subset_tsupport η hηz)
        exact hcont.integrable_of_hasCompactSupport hsupp
      calc
        ∫ q in s, (∫ z, η z • (volume.translateLp p ((0 : A), -z)
            (hf.toLp f)) ∂μE) q ∂μQ =
            S (∫ z, η z • (volume.translateLp p ((0 : A), -z) (hf.toLp f)) ∂μE) :=
              (Set.setIntegralLp_apply (𝕜 := ℝ) s hμs _).symm
        _ = ∫ z, S (η z • (volume.translateLp p ((0 : A), -z) (hf.toLp f))) ∂μE :=
              (S.integral_comp_comm hIntLp).symm
        _ = ∫ z, η z • ∫ q in s, f (q.1, q.2 - z) ∂μQ ∂μE := by
              apply integral_congr_ae
              filter_upwards [] with z
              rw [map_smul, Set.setIntegralLp_apply]
              congr 1
              refine integral_congr_ae ?_
              filter_upwards [ae_restrict_of_ae
                (hf.coeFn_translateLp_toLp ((0 : A), -z))] with q hq
              rw [hq]
              have hpair : q + ((0 : A), -z) = (q.1, q.2 - z) := by
                ext <;> simp [sub_eq_add_neg]
              rw [hpair]
        _ = ∫ z, ∫ q in s, η z • f (q.1, q.2 - z) ∂μQ ∂μE := by
              congr 1
              funext z
              rw [integral_smul]
        _ = ∫ q in s, ∫ z, η z • f (q.1, q.2 - z) ∂μE ∂μQ :=
              (integral_integral_swap (hJointFor s hμs)).symm
  simpa only [hμQeq] using hAE

/-- The approximate identity and translation estimates: global `Lᵖ` convergence of convolution for
   normalized shrinking kernels on the second factor. -/
theorem approximateIdentity_globalConvolutionLp
    {A E F : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpTop : p ≠ ∞) (f : A × E → F)
    (hf : MemLp f p volume)
    (η : ℕ → E → ℝ) (r : ℕ → ℝ)
    (hηCont : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (η i))
    (hηnonneg : ∀ i z, 0 ≤ η i z)
    (hηint : ∀ i, (∫ z, η i z ∂volume) = 1)
    (hηsupport : ∀ i, tsupport (η i) ⊆ {z : E | ‖z‖ ≤ r i})
    (_hrpos : ∀ i, 0 < r i) (hrlim : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun i : ℕ ↦ eLpNorm
      (fun q : A × E ↦ (∫ z, (η i z) • f (q.1, q.2 - z) ∂volume) - f q)
      p volume) atTop (𝓝 0) := by
  classical
  let instStdApproximateIdentityGlobalMeasurableSpaceF : MeasurableSpace F := borel F
  let instStdApproximateIdentityGlobalBorelSpaceF : BorelSpace F := ⟨rfl⟩
  let instStdApproximateIdentityGlobalFact : Fact (1 ≤ p) := ⟨hp⟩
  let u : Lp F p (volume : Measure (A × E)) := hf.toLp f
  let avg : ℕ → Lp F p (volume : Measure (A × E)) := fun i ↦
    ∫ z, η i z • volume.translateLp p ((0 : A), -z) u ∂volume
  have hηcompact (i : ℕ) : HasCompactSupport (η i) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (r i))
      (subset_trans (subset_tsupport (η i)) (by
        intro z hz
        simpa [Metric.mem_closedBall, dist_eq_norm] using hηsupport i hz))
  have hηintegrable (i : ℕ) : Integrable (η i) (volume : Measure E) :=
    (hηCont i).continuous.integrable_of_hasCompactSupport (hηcompact i)
  have hTcont (v : Lp F p (volume : Measure (A × E))) :
      Continuous (fun z : E ↦ volume.translateLp p ((0 : A), -z) v) := by
    exact (Measure.continuous_translateLp hpTop v).comp
      (continuous_const.prodMk continuous_neg)
  have hAvgInt (i : ℕ) : Integrable
      (fun z : E ↦ η i z • volume.translateLp p ((0 : A), -z) u) volume := by
    have hcont : Continuous
        (fun z : E ↦ η i z • volume.translateLp p ((0 : A), -z) u) :=
      (hηCont i).continuous.smul (hTcont u)
    have hsupp : HasCompactSupport
        (fun z : E ↦ η i z • volume.translateLp p ((0 : A), -z) u) := by
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (r i))
      intro z hz
      have hηz : η i z ≠ 0 := by
        intro hz0
        apply hz
        simp [hz0]
      simpa [Metric.mem_closedBall, dist_eq_norm] using
        hηsupport i (subset_tsupport (η i) hηz)
    exact hcont.integrable_of_hasCompactSupport hsupp
  have havg : Tendsto avg atTop (𝓝 u) := by
    apply Metric.tendsto_atTop.2
    intro ε hε
    let ε' : ℝ := ε / 2
    have hε' : 0 < ε' := by dsimp [ε']; linarith
    have hzero : volume.translateLp p ((0 : A), -(0 : E)) u = u := by
      have hpair : ((0 : A), -(0 : E)) = (0 : A × E) := by
        ext <;> simp
      rw [hpair]
      exact Measure.translateLp_zero u
    have hneigh : (fun z : E ↦ volume.translateLp p ((0 : A), -z) u) ⁻¹'
        Metric.ball u ε' ∈ 𝓝 (0 : E) := by
      have hneigh' := (hTcont u).continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds (volume.translateLp p ((0 : A), -(0 : E)) u) hε')
      simpa only [hzero] using hneigh'
    obtain ⟨δ, hδpos, hδball⟩ := Metric.mem_nhds_iff.mp hneigh
    have hrsmall : ∀ᶠ i in atTop, r i < δ :=
      hrlim.eventually (gt_mem_nhds hδpos)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hrsmall
    refine ⟨N, fun i hiN ↦ ?_⟩
    have hi : r i < δ := hN i hiN
    have hconstant : Integrable (fun z : E ↦ η i z • u) volume :=
      (hηintegrable i).smul_const u
    have hdiff : Integrable
        (fun z : E ↦ η i z • (volume.translateLp p ((0 : A), -z) u - u)) volume := by
      have hfun : (fun z : E ↦ η i z • (volume.translateLp p ((0 : A), -z) u - u)) =
          (fun z : E ↦ η i z • volume.translateLp p ((0 : A), -z) u) -
            (fun z : E ↦ η i z • u) := by
        funext z
        simp only [Pi.sub_apply, smul_sub]
      rw [hfun]
      exact (hAvgInt i).sub hconstant
    have hdiffEq : avg i - u = ∫ z, η i z •
        (volume.translateLp p ((0 : A), -z) u - u) ∂volume := by
      calc
        avg i - u = avg i - (∫ z, η i z • u ∂volume) := by
          rw [integral_smul_const, hηint i, one_smul]
        _ = ∫ z, (η i z • volume.translateLp p ((0 : A), -z) u - η i z • u) ∂volume :=
          (integral_sub (hAvgInt i) hconstant).symm
        _ = ∫ z, η i z • (volume.translateLp p ((0 : A), -z) u - u) ∂volume := by
          congr 1
          funext z
          rw [smul_sub]
    have hnorm : ‖avg i - u‖ ≤ ε' := by
      rw [hdiffEq]
      calc
        ‖∫ z, η i z • (volume.translateLp p ((0 : A), -z) u - u) ∂volume‖ ≤
            ∫ z, η i z * ε' ∂volume := by
          apply norm_integral_le_of_norm_le ((hηintegrable i).mul_const ε')
          filter_upwards [] with z
          by_cases hηz : η i z = 0
          · simp [hηz]
          · have hzsupp : z ∈ Function.support (η i) := by
              simpa [Function.mem_support] using hηz
            have hzNorm : ‖z‖ ≤ r i := by
              simpa using hηsupport i (subset_tsupport (η i) hzsupp)
            have hzball : z ∈ Metric.ball (0 : E) δ := by
              rw [Metric.mem_ball, dist_eq_norm]
              exact lt_of_le_of_lt (by simpa using hzNorm) hi
            have hVball := hδball hzball
            have hVnorm : ‖volume.translateLp p ((0 : A), -z) u - u‖ < ε' := by
              change volume.translateLp p ((0 : A), -z) u ∈ Metric.ball u ε' at hVball
              simpa only [Metric.mem_ball, dist_eq_norm] using hVball
            rw [norm_smul, Real.norm_of_nonneg (hηnonneg i z)]
            exact mul_le_mul_of_nonneg_left hVnorm.le (hηnonneg i z)
        _ = ε' := by rw [integral_mul_const, hηint i, one_mul]
    have hdist : dist (avg i) u < ε := by
      rw [dist_eq_norm]
      exact lt_of_le_of_lt hnorm (by dsimp [ε']; linarith)
    exact hdist
  have havgNorm : Tendsto (fun i : ℕ ↦ eLpNorm
      ((avg i : A × E → F) - (u : A × E → F)) p volume) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 havg
  have hηsupportBall (i : ℕ) : tsupport (η i) ⊆ Metric.closedBall (0 : E) (r i) := by
    intro z hz
    simpa [Metric.mem_closedBall, dist_eq_norm] using hηsupport i hz
  have hae (i : ℕ) := approximateIdentity_averageLp_ae_eq_pointwise hpTop (η i)
    (hηCont i).continuous (r i) (hηsupportBall i) f hf
  have htargetEq (i : ℕ) : eLpNorm
      (fun q : A × E ↦ (∫ z, η i z • f (q.1, q.2 - z) ∂volume) - f q) p volume =
      eLpNorm ((avg i : A × E → F) - (u : A × E → F)) p volume := by
    apply eLpNorm_congr_ae
    filter_upwards [hae i, hf.coeFn_toLp] with q hconv hfq
    change (∫ z, η i z • f (q.1, q.2 - z) ∂volume) - f q =
      (↑(avg i : Lp F p (volume : Measure (A × E))) : A × E → F) q -
        (↑u : A × E → F) q
    rw [hconv, hfq]
  exact havgNorm.congr' (Eventually.of_forall fun i ↦ (htargetEq i).symm)

/-- The approximate identity and translation estimates: local `Lᵖ` convergence of convolution,
   obtained by zero extension from a compact thickening. -/
theorem approximateIdentity_localConvolutionLp
    {A E F : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpTop : p ≠ ∞)
    (Ω : Opens (A × E)) (K : Set (A × E)) (hK : IsCompact K)
    (hKΩ : K ⊆ (Ω : Set (A × E))) (f : A × E → F)
    (hLoc : ∀ K' : Set (A × E), IsCompact K' →
      K' ⊆ (Ω : Set (A × E)) → MemLp f p (volume.restrict K'))
    (η : ℕ → E → ℝ) (r : ℕ → ℝ)
    (hηCont : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (η i))
    (hηnonneg : ∀ i z, 0 ≤ η i z)
    (hηint : ∀ i, (∫ z, η i z ∂volume) = 1)
    (hηsupport : ∀ i, tsupport (η i) ⊆ {z : E | ‖z‖ ≤ r i})
    (hrpos : ∀ i, 0 < r i) (hrlim : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun i : ℕ ↦ eLpNorm
      (fun q : A × E ↦ (∫ z, (η i z) • f (q.1, q.2 - z) ∂volume) - f q)
      p (volume.restrict K)) atTop (𝓝 0) := by
  classical
  let instStdApproximateIdentityLocalMeasurableSpaceF : MeasurableSpace F := borel F
  let instStdApproximateIdentityLocalBorelSpaceF : BorelSpace F := ⟨rfl⟩
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open Ω.2 hKΩ
  let C : Set (A × E) := Metric.cthickening δ K
  have hCcompact : IsCompact C := by
    change IsCompact (Metric.cthickening δ K)
    exact hK.cthickening
  have hCmeas : MeasurableSet C := hCcompact.measurableSet
  have hCΩ : C ⊆ (Ω : Set (A × E)) := hδΩ
  have hg : MemLp (C.indicator f) p volume :=
    (memLp_indicator_iff_restrict hCmeas.nullMeasurableSet).2
      (hLoc C hCcompact hCΩ)
  have hglobal := approximateIdentity_globalConvolutionLp hp hpTop (C.indicator f) hg
    η r hηCont hηnonneg hηint hηsupport hrpos hrlim
  have hsmall : ∀ᶠ i in atTop, r i < δ / 2 :=
    hrlim.eventually (gt_mem_nhds (half_pos hδ))
  have hlocalEq (i : ℕ) (hi : r i < δ / 2) : eLpNorm
      (fun q : A × E ↦ (∫ z, η i z • f (q.1, q.2 - z) ∂volume) - f q)
      p (volume.restrict K) = eLpNorm
      (fun q : A × E ↦ (∫ z, η i z • C.indicator f (q.1, q.2 - z) ∂volume) -
        C.indicator f q) p (volume.restrict K) := by
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hK.measurableSet] with q hq
    have hqC : q ∈ C := by
      change q ∈ Metric.cthickening δ K
      exact closure_subset_cthickening δ K (subset_closure hq)
    have hconv : (∫ z, η i z • f (q.1, q.2 - z) ∂volume) =
        ∫ z, η i z • C.indicator f (q.1, q.2 - z) ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with z
      by_cases hηz : η i z = 0
      · simp [hηz]
      · have hzsupp : z ∈ Function.support (η i) := by
          simpa [Function.mem_support] using hηz
        have hts : z ∈ tsupport (η i) := subset_tsupport (η i) hzsupp
        have hzNorm : ‖z‖ ≤ r i := by simpa using hηsupport i hts
        have hqzC : (q.1, q.2 - z) ∈ C := by
          change (q.1, q.2 - z) ∈ Metric.cthickening δ K
          apply Metric.thickening_subset_cthickening_of_le
            (δ₁ := δ / 2) (δ₂ := δ) (by linarith [hδ]) K
          rw [Metric.mem_thickening_iff]
          refine ⟨q, hq, ?_⟩
          have hdist : dist (q.1, q.2 - z) q = ‖z‖ := by
            simp [dist_eq_norm, Prod.norm_def, norm_neg]
          rw [hdist]
          exact lt_of_le_of_lt hzNorm hi
        simp only [Set.indicator_of_mem hqzC]
    rw [hconv, Set.indicator_of_mem hqC]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hglobal
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hsmall] with i hi
  calc
    eLpNorm (fun q : A × E ↦ (∫ z, η i z • f (q.1, q.2 - z) ∂volume) - f q)
        p (volume.restrict K) = eLpNorm
          (fun q : A × E ↦ (∫ z, η i z • C.indicator f (q.1, q.2 - z) ∂volume) -
            C.indicator f q) p (volume.restrict K) := hlocalEq i hi
    _ ≤ eLpNorm
        (fun q : A × E ↦ (∫ z, η i z • C.indicator f (q.1, q.2 - z) ∂volume) -
          C.indicator f q) p volume :=
      eLpNorm_mono_measure _ (Measure.restrict_le_self (μ := volume) (s := K))

/-- The approximate identity and translation estimates: the full translation, local and global
   convolution, and uniform-on-compacts approximate-identity result. -/
theorem approximateIdentity
    {A E F : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpTop : p ≠ ∞)
    (Ω : Opens (A × E)) (K : Set (A × E)) (hK : IsCompact K)
    (hKΩ : K ⊆ (Ω : Set (A × E))) (f : A × E → F)
    (hLoc : ∀ K' : Set (A × E), IsCompact K' →
      K' ⊆ (Ω : Set (A × E)) → MemLp f p (volume.restrict K')) :
    (Tendsto (fun z : E ↦ eLpNorm (fun q : A × E ↦ f (q.1, q.2 - z) - f q)
      p (volume.restrict K)) (𝓝 0) (𝓝 0) ∧
      (MemLp f p volume → Tendsto (fun z : E ↦
        eLpNorm (fun q : A × E ↦ f (q.1, q.2 - z) - f q) p volume) (𝓝 0) (𝓝 0))) ∧
    ∀ (η : ℕ → E → ℝ) (r : ℕ → ℝ),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (η i)) →
      (∀ i z, 0 ≤ η i z) →
      (∀ i, (∫ z, η i z ∂volume) = 1) →
      (∀ i, tsupport (η i) ⊆ {z : E | ‖z‖ ≤ r i}) →
      (∀ i, 0 < r i) → Tendsto r atTop (𝓝 0) →
      Tendsto (fun i : ℕ ↦ eLpNorm
        (fun q : A × E ↦ (∫ z, (η i z) • f (q.1, q.2 - z) ∂volume) - f q)
        p (volume.restrict K)) atTop (𝓝 0) ∧
      (MemLp f p volume → Tendsto (fun i : ℕ ↦ eLpNorm
        (fun q : A × E ↦ (∫ z, (η i z) • f (q.1, q.2 - z) ∂volume) - f q)
        p volume) atTop (𝓝 0)) ∧
      (ContinuousOn f (Ω : Set (A × E)) → TendstoUniformlyOn
        (fun i q ↦ ∫ z, (η i z) • f (q.1, q.2 - z) ∂volume) f atTop K) := by
  refine ⟨⟨approximateIdentity_localTranslation hp hpTop Ω K hK hKΩ f hLoc,
    fun hf ↦ approximateIdentity_globalTranslation hp hpTop f hf⟩, ?_⟩
  intro η r hηCont hηnonneg hηint hηsupport hrpos hrlim
  refine ⟨approximateIdentity_localConvolutionLp hp hpTop Ω K hK hKΩ f hLoc η r
    hηCont hηnonneg hηint hηsupport hrpos hrlim, ?_⟩
  refine ⟨fun hf ↦ approximateIdentity_globalConvolutionLp hp hpTop f hf η r
    hηCont hηnonneg hηint hηsupport hrpos hrlim, ?_⟩
  intro hCont
  exact approximateIdentity_uniform Ω K hK hKΩ f hCont η r hηnonneg hηint hηsupport hrpos hrlim

end GKEK.Internal.Std
