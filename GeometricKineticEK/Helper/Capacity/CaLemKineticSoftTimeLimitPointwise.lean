/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
import GeometricKineticEK.Helper.Capacity.CaLemKineticSoftStationaryHolder
import GeometricKineticEK.Helper.Capacity.CaLemKineticSoftTimeMonotonicity
import GeometricKineticEK.Helper.Cauchy.CaEqKineticUniformTransfer
import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesAdmissibleTruncations
import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence
import GeometricKineticEK.Helper.Capacity.CaEqKineticSoftEquation
import GeometricKineticEK.Helper.Capacity.CaLemKineticSoftTimeLimitPointwise.StationaryTimePairing
import GeometricKineticEK.Helper.Capacity.CaLemKineticSoftTimeLimitPointwise.OrdinaryAbsorptionSub
import GeometricKineticEK.Helper.Capacity.CaLemKineticSoftTimeLimitPointwise.ReflectedAbsorption
import GeometricKineticEK.Helper.Capacity.CaLemKineticSoftTimeLimitPointwise.AbsorptionCylinder
import GeometricKineticEK.Helper.Capacity.CaLemKineticSoftTimeLimitPointwise.TailLpNorm

/-! # Pointwise and compact-uniform convergence of the kinetic soft evolution -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

namespace GKEK.Internal.Capacity

private theorem kineticSoftTimeLimitPointwise_gibbsLeVolume {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hU0 : ∀ q, 0 ≤ U q) : GKEK.gibbs U ε ≤ volume := by
  change volume.withDensity (fun x =>
    ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤ volume
  calc
    volume.withDensity (fun x =>
        ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤
        volume.withDensity (fun _ : GKEK.Phase d => (1 : ℝ≥0∞)) := by
      apply withDensity_mono
      filter_upwards [] with x
      apply ENNReal.ofReal_le_one.mpr
      rw [Real.exp_le_one_iff]
      have hham : 0 ≤ GKEK.ham U x := by
        rw [GKEK.ham]
        exact add_nonneg (hU0 x.q) (by positivity)
      have hquot : 0 ≤ GKEK.ham U x / ε := div_nonneg hham hε.le
      have hneg : -GKEK.ham U x / ε = -(GKEK.ham U x / ε) := by ring
      rw [hneg]
      linarith
    _ = volume := by
      change volume.withDensity (1 : GKEK.Phase d → ℝ≥0∞) = volume
      exact withDensity_one

set_option linter.style.haveILetI false in
private theorem kineticSoftTimeLimitPointwise_locallyIntegrableOfTop
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ ν : Measure X}
    (hμν : μ ≤ ν) [IsLocallyFiniteMeasure ν]
    (D : Set X) (f : X → ℝ)
    (hf : MemLp f ⊤ (μ.restrict D)) : LocallyIntegrableOn f D μ := by
  letI instKineticSoftTimeLimitPointwiseMuLocallyFinite : IsLocallyFiniteMeasure μ :=
    Measure.isLocallyFiniteMeasure_of_le hμν
  intro x hx
  obtain ⟨V, hxV, hVopen, hVfinite⟩ := μ.exists_isOpen_measure_lt_top x
  let A : Set X := D ∩ V
  have hmem : MemLp f ⊤ (μ.restrict A) :=
    hf.mono_measure (Measure.restrict_mono_set μ inter_subset_left)
  have hAfin : μ A < ⊤ :=
    (measure_mono (inter_subset_right : A ⊆ V)).trans_lt hVfinite
  haveI instKineticSoftTimeLimitPointwiseRestrictFinite : IsFiniteMeasure (μ.restrict A) := by
    refine ⟨?_⟩
    simpa [Measure.restrict_apply_univ] using hAfin
  have hL1 : MemLp f 1 (μ.restrict A) := hmem.mono_exponent (by norm_num)
  refine ⟨A, inter_mem_nhdsWithin D (hVopen.mem_nhds hxV), ?_⟩
  exact memLp_one_iff_integrable.mp hL1

set_option linter.style.haveILetI false in
private theorem kineticSoftTimeLimitPointwise_ordinaryCauchy
    {d : ℕ} (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (γ ε k T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (A B : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (u : ℝ → GKEK.Phase d → ℝ)
    (hu : GKEK.IsKineticCauchySolution .forward U γ ε T (fun _ => 0)
      (fun z => k * A.1.indicator (fun _ => (1 : ℝ)) z.2)
      (fun x => k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x) u) :
    GKEK.OrdinaryKineticCauchyWeakForm .forward U γ ε T (fun _ => 0)
      (fun z => k * A.1.indicator (fun _ => (1 : ℝ)) z.2)
      (fun x => k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x) u ∧
    LocallyIntegrableOn (Function.uncurry u) (Icc 0 T ×ˢ Set.univ)
      (volume.prod (GKEK.gibbs U ε)) ∧
    LocallyIntegrableOn (fun z : ℝ × GKEK.Phase d =>
      k * A.1.indicator (fun _ => (1 : ℝ)) z.2)
      (Icc 0 T ×ˢ Set.univ) (volume.prod (GKEK.gibbs U ε)) ∧
    LocallyIntegrableOn (fun z : ℝ × GKEK.Phase d =>
      k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) z.2 * u z.1 z.2)
      (Icc 0 T ×ˢ Set.univ) (volume.prod (GKEK.gibbs U ε)) := by
  classical
  let μC : Measure (ℝ × GKEK.Phase d) :=
    (volume.restrict (Icc 0 T)).prod (GKEK.gibbs U ε)
  let νC : Measure (ℝ × GKEK.Phase d) :=
    (volume : Measure (ℝ × GKEK.Phase d)).restrict
      (Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))
  let g : ℝ × GKEK.Phase d → ℝ := fun z =>
    k * A.1.indicator (fun _ => (1 : ℝ)) z.2
  let κ : GKEK.Phase d → ℝ := fun x =>
    k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x
  have hGibbsLe : GKEK.gibbs U ε ≤ volume :=
    kineticSoftTimeLimitPointwise_gibbsLeVolume U ε hε hU0
  letI instKineticSoftTimeLimitPointwiseGibbsLocallyFinite :
      IsLocallyFiniteMeasure (GKEK.gibbs U ε) :=
    Measure.isLocallyFiniteMeasure_of_le hGibbsLe
  letI instKineticSoftTimeLimitPointwiseGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  have hdom : μC ≤ νC := by
    have hprod : μC ≤ (volume.restrict (Icc 0 T)).prod volume := by
      dsimp [μC]
      exact Measure.prod_mono le_rfl hGibbsLe
    have heq : νC = (volume.restrict (Icc 0 T)).prod volume := by
      dsimp [νC]
      rw [Measure.volume_eq_prod ℝ (GKEK.Phase d), ← Measure.prod_restrict]
      simp
    exact hprod.trans (by rw [← heq])
  have huC : MemLp (Function.uncurry u) ⊤ μC := by
    have hbound : MemLp (Function.uncurry u) ⊤ νC := by
      simpa [νC, GKEK.EssentiallyBoundedOn, Measure.volume_eq_prod] using hu.bounded
    exact hbound.mono_measure hdom
  have hμν : (volume.prod (GKEK.gibbs U ε) : Measure (ℝ × GKEK.Phase d)) ≤
      (volume : Measure (ℝ × GKEK.Phase d)) := by
    change (volume : Measure ℝ).prod (GKEK.gibbs U ε) ≤
      (volume : Measure ℝ).prod (volume : Measure (GKEK.Phase d))
    exact Measure.prod_mono le_rfl hGibbsLe
  have htimeAE : Icc (0 : ℝ) T =ᵐ[volume] Ioo 0 T :=
    (Ioo_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := T)).symm
  have htime : volume.restrict (Icc 0 T) = volume.restrict (Ioo 0 T) :=
    Measure.restrict_congr_set htimeAE
  let μO : Measure (ℝ × GKEK.Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  have hμeq : μC = μO := by
    dsimp [μC, μO]
    exact congrArg (fun m : Measure ℝ => m.prod (GKEK.gibbs U ε)) htime
  have huLoc : LocallyIntegrableOn (Function.uncurry u)
      (Icc 0 T ×ˢ Set.univ) (volume.prod (GKEK.gibbs U ε)) := by
    have huC' : MemLp (Function.uncurry u) ⊤
        ((volume.prod (GKEK.gibbs U ε)).restrict (Icc 0 T ×ˢ Set.univ)) := by
      have heq : μC = (volume.prod (GKEK.gibbs U ε)).restrict
          (Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
        dsimp [μC]
        rw [Measure.restrict_prod_eq_prod_univ]
      simpa only [heq] using huC
    exact kineticSoftTimeLimitPointwise_locallyIntegrableOfTop hμν
      (Icc 0 T ×ˢ Set.univ) (Function.uncurry u) huC'
  have hgC : MemLp g ⊤ μC := by
    have hdata := hu.data.2
    let μO : Measure (ℝ × GKEK.Phase d) :=
      (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
    have hgOpen : MemLp g ⊤ μO := by
      have hgVol : MemLp g ⊤ ((volume.restrict (Ioo 0 T)).prod volume) := by
        simpa [g, GKEK.EssentiallyBoundedOn, Measure.volume_eq_prod,
          Measure.restrict_prod_eq_prod_univ] using hdata.2.1
      exact hgVol.mono_measure (Measure.prod_mono le_rfl hGibbsLe)
    rw [hμeq]
    exact hgOpen
  have hκGibbs : MemLp κ ⊤ (GKEK.gibbs U ε) := by
    have hκVol : MemLp κ ⊤ volume := by
      have hdata := hu.data.2
      simpa [κ, GKEK.EssentiallyBoundedOn] using hdata.2.2.1
    exact hκVol.mono_measure hGibbsLe
  letI instKineticSoftTimeLimitPointwiseTimeFinite :
      IsFiniteMeasure (volume.restrict (Icc 0 T)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_Icc_lt_top
  have hκC : MemLp (fun z : ℝ × GKEK.Phase d => κ z.2) ⊤ μC := by
    simpa [μC] using hκGibbs.comp_snd (volume.restrict (Icc 0 T))
  have hκBound : MemLp
      (fun z : ℝ × GKEK.Phase d => κ z.2 * u z.1 z.2) ⊤ μC := by
    exact MemLp.mul (p := (⊤ : ℝ≥0∞)) (q := ⊤) (r := ⊤) hκC huC
  have hfLoc : LocallyIntegrableOn (fun _ : GKEK.Phase d => (0 : ℝ))
      Set.univ (GKEK.gibbs U ε) := locallyIntegrableOn_zero
  have hgLoc : LocallyIntegrableOn
      (fun z : ℝ × GKEK.Phase d => k * A.1.indicator (fun _ => (1 : ℝ)) z.2)
      (Icc 0 T ×ˢ Set.univ) (volume.prod (GKEK.gibbs U ε)) := by
    have hgb : MemLp
        (fun z : ℝ × GKEK.Phase d => g z) ⊤
          ((volume.prod (GKEK.gibbs U ε)).restrict (Icc 0 T ×ˢ Set.univ)) := by
      have heq : μC = (volume.prod (GKEK.gibbs U ε)).restrict
          (Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
        dsimp [μC]
        rw [Measure.restrict_prod_eq_prod_univ]
      simpa only [heq] using hgC
    exact kineticSoftTimeLimitPointwise_locallyIntegrableOfTop hμν
      (Icc 0 T ×ˢ Set.univ) g hgb
  have hκuLoc : LocallyIntegrableOn
      (fun z : ℝ × GKEK.Phase d =>
        κ z.2 * u z.1 z.2)
      (Icc 0 T ×ˢ Set.univ) (volume.prod (GKEK.gibbs U ε)) := by
    have hκuC' : MemLp (fun z : ℝ × GKEK.Phase d => κ z.2 * u z.1 z.2) ⊤
        ((volume.prod (GKEK.gibbs U ε)).restrict (Icc 0 T ×ˢ Set.univ)) := by
      have heq : μC = (volume.prod (GKEK.gibbs U ε)).restrict
          (Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
        dsimp [μC]
        rw [Measure.restrict_prod_eq_prod_univ]
      simpa only [heq] using hκBound
    exact kineticSoftTimeLimitPointwise_locallyIntegrableOfTop hμν
      (Icc 0 T ×ˢ Set.univ) (fun z => κ z.2 * u z.1 z.2) hκuC'
  have hweakOrd :=
    (GKEK.Internal.Cauchy.weightedTestsEquivalence U γ ε hγ hε).2.2.1
      T hT hUlip .forward (fun _ => 0)
      g κ u hfLoc hgLoc hκuLoc huLoc |>.mp hu.weak
  exact ⟨hweakOrd, huLoc, hgLoc, hκuLoc⟩

private theorem kineticSoftTimeLimitPointwise_volumeAbsolutelyContinuousGibbs
    {d : ℕ} (U : GKEK.Pos d → ℝ) (ε : ℝ)
    (hUlip : LocallyLipschitz U) : volume ≪ GKEK.gibbs U ε := by
  have hq : Continuous (fun x : GKEK.Phase d => x.q) :=
    WithLp.continuous_fst 2 _ _
  have hp : Continuous (fun x : GKEK.Phase d => x.p) :=
    WithLp.continuous_snd 2 _ _
  have hham : Continuous (GKEK.ham U) := by
    unfold GKEK.ham
    exact (hUlip.continuous.comp hq).add
      ((continuous_norm.comp hp).pow 2 |>.div_const 2)
  have hρ : AEMeasurable
      (fun x : GKEK.Phase d => ENNReal.ofReal (GKEK.gibbsDensity U ε x)) volume := by
    have hc : Continuous (GKEK.gibbsDensity U ε) := by
      unfold GKEK.gibbsDensity
      exact Real.continuous_exp.comp (hham.neg.div_const ε)
    exact (ENNReal.continuous_ofReal.comp hc).measurable.aemeasurable
  have hρpos : ∀ᵐ x ∂volume,
      ENNReal.ofReal (GKEK.gibbsDensity U ε x) ≠ 0 := by
    filter_upwards [] with x
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.exp_pos _
  simpa [GKEK.gibbs, GKEK.gibbsDensity] using
    MeasureTheory.withDensity_absolutelyContinuous' hρ hρpos

set_option linter.style.haveILetI false in
private theorem kineticSoftTimeLimitPointwise_stationaryAboveSlices
    {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε k : ℝ) (_hγ : 0 < γ) (hε : 0 < ε) (hk : 0 < k)
    (A B : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (u uStar : ℝ → GKEK.Phase d → ℝ)
    (h : C(GKEK.Phase d, ℝ))
    (hmem : MemLp h.1 (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (hpen : GKEK.Internal.Capacity.IsKineticParabolicPenalty hd U hUlip hU0
      hUconf γ ε A B hAB ⟨k, hk⟩ u uStar)
    (hcont : ContinuousOn (Function.uncurry u)
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
    (hmon : ∀ t s, 0 < t → 0 < s → ∀ x,
      0 ≤ u t x ∧ u t x ≤ u (t + s) x ∧ u (t + s) x ≤ 1)
    (hL2 : Tendsto (fun t => ∫ x,
      (u t x - h.1 x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0)) :
    ∀ t, 0 < t → ∀ x, u t x ≤ h.1 x := by
  classical
  rcases hUconf with ⟨c, hc, C, hC, hconf⟩
  have hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U :=
    ⟨c, C, hc, hC, hconf⟩
  have hMass := (GKEK.Internal.Cauchy.kineticDivergenceFiniteWeight
    hd U ε hε hUlip hU0 hConf).1
  letI instKineticSoftTimeLimitPointwiseFiniteGibbs :
      IsFiniteMeasure (GKEK.gibbs U ε) := by
    refine ⟨?_⟩
    simpa [GKEK.gibbsTotalMass] using hMass
  have hVolGibbs : volume ≪ GKEK.gibbs U ε :=
    kineticSoftTimeLimitPointwise_volumeAbsolutelyContinuousGibbs U ε hUlip
  intro t ht x
  by_contra hnot
  have hgap : 0 < u t x - h.1 x := by linarith
  have huSlice : Continuous (u t) := by
    have hmap : ContinuousOn (fun y : GKEK.Phase d => (t, y)) Set.univ := by
      fun_prop
    have hmaps : MapsTo (fun y : GKEK.Phase d => (t, y)) Set.univ
        (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
      intro y _
      exact ⟨ht, Set.mem_univ _⟩
    apply continuousOn_univ.mp
    simpa only [Function.comp_def, Function.uncurry] using hcont.comp hmap hmaps
  let a : ℝ := (u t x - h.1 x) / 2
  have ha : 0 < a := by
    change 0 < (u t x - h.1 x) / 2
    exact div_pos hgap (by norm_num)
  have hnear : {y : GKEK.Phase d | a < u t y - h.1 y} ∈ 𝓝 x := by
    have hvalue : a < u t x - h.1 x := by
      change (u t x - h.1 x) / 2 < u t x - h.1 x
      exact half_lt_self hgap
    have hevent := (huSlice.sub h.2).continuousAt.eventually
      (isOpen_Ioi.mem_nhds hvalue)
    exact hevent
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hballPos : 0 < volume (Metric.ball x r) :=
    Metric.measure_ball_pos volume x hr
  have hμball : GKEK.gibbs U ε (Metric.ball x r) ≠ 0 := by
    intro hzero
    have hvolzero := hVolGibbs hzero
    exact (ne_of_gt hballPos) hvolzero
  have hballTop : GKEK.gibbs U ε (Metric.ball x r) < ⊤ := by
    exact (measure_mono (Set.subset_univ _)).trans_lt
      (IsFiniteMeasure.measure_univ_lt_top (μ := GKEK.gibbs U ε))
  have hconstpos : 0 < a ^ 2 * (GKEK.gibbs U ε (Metric.ball x r)).toReal :=
    mul_pos (sq_pos_of_pos ha)
      (ENNReal.toReal_pos hμball hballTop.ne)
  have hEevent : ∀ᶠ s in atTop,
      (∫ y, (u s y - h.1 y) ^ 2 ∂GKEK.gibbs U ε) <
        a ^ 2 * (GKEK.gibbs U ε (Metric.ball x r)).toReal := by
    have hsmall : Set.Iio (a ^ 2 * (GKEK.gibbs U ε (Metric.ball x r)).toReal) ∈ 𝓝 0 :=
      isOpen_Iio.mem_nhds hconstpos
    simpa only [Set.mem_Iio] using hL2.eventually hsmall
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp hEevent
  let s : ℝ := max S (t + 1)
  have hSs : S ≤ s := le_max_left _ _
  have hts : t < s := by dsimp [s]; linarith [le_max_right S (t + 1)]
  have hEsmall := hS s hSs
  have huS : MemLp (u s) (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
    let T : ℝ := s + 1
    have hT : 0 < T := by dsimp [T]; linarith
    have hsT : s ∈ Icc (0 : ℝ) T := by
      dsimp [T]
      exact ⟨le_of_lt (lt_trans ht hts), by linarith⟩
    exact (hpen.2.2 T hT).1.slice_L2 s hsT
  have hdiff : MemLp (fun y => u s y - h.1 y) (2 : ℝ≥0∞)
      (GKEK.gibbs U ε) := huS.sub hmem
  have hdiffInt : Integrable (fun y => (u s y - h.1 y) ^ 2)
      (GKEK.gibbs U ε) := by
    exact hdiff.integrable_sq
  let g : GKEK.Phase d → ℝ := fun y =>
    a ^ 2 * (Metric.ball x r).indicator (fun _ => (1 : ℝ)) y
  have hgmeas : AEStronglyMeasurable g (GKEK.gibbs U ε) := by
    apply (measurable_const.mul
      (measurable_const.indicator measurableSet_ball)).aestronglyMeasurable
  have hlowInt : Integrable g (GKEK.gibbs U ε) := by
    have htop : MemLp g ⊤ (GKEK.gibbs U ε) := by
      apply memLp_top_of_bound hgmeas (a ^ 2)
      filter_upwards [] with y
      rw [Real.norm_eq_abs]
      by_cases hy : y ∈ Metric.ball x r
      · simp only [g, Set.indicator_of_mem hy, mul_one, abs_of_nonneg (sq_nonneg a)]
        exact le_rfl
      · simp only [g, Set.indicator_of_notMem hy, mul_zero, abs_zero]
        positivity
    exact htop.integrable (by norm_num)
  have hle : g ≤ᵐ[GKEK.gibbs U ε] (fun y => (u s y - h.1 y) ^ 2) := by
    filter_upwards [] with y
    by_cases hy : y ∈ Metric.ball x r
    · have hynear := hball hy
      have hinc := hmon t (s - t) ht (sub_pos.mpr hts) y
      have hinc' : u t y ≤ u s y := by
        have hsum : t + (s - t) = s := by ring
        rw [hsum] at hinc
        exact hinc.2.1
      have hlarge : a < u s y - h.1 y :=
        lt_of_lt_of_le hynear (sub_le_sub_right hinc' (h.1 y))
      simp only [g, Set.indicator_of_mem hy, mul_one]
      have hbnonneg : 0 ≤ u s y - h.1 y := le_trans ha.le hlarge.le
      calc
        a ^ 2 = a * a := by ring
        _ ≤ (u s y - h.1 y) * (u s y - h.1 y) :=
          mul_le_mul hlarge.le hlarge.le ha.le hbnonneg
        _ = (u s y - h.1 y) ^ 2 := by ring
    · simp only [g, Set.indicator_of_notMem hy, mul_zero]
      exact sq_nonneg _
  have hlower : a ^ 2 * (GKEK.gibbs U ε (Metric.ball x r)).toReal ≤
      ∫ y, (u s y - h.1 y) ^ 2 ∂GKEK.gibbs U ε := by
    have hmono := integral_mono_ae hlowInt hdiffInt hle
    have hindicator :
        (∫ y, (Metric.ball x r).indicator (fun _ : GKEK.Phase d => (1 : ℝ)) y
          ∂GKEK.gibbs U ε) = (GKEK.gibbs U ε (Metric.ball x r)).toReal := by
      rw [MeasureTheory.integral_indicator_const 1 measurableSet_ball,
        Measure.real_def]
      simp only [smul_eq_mul, mul_one]
    simpa [g, integral_const_mul, hindicator] using hmono
  linarith

private theorem kineticSoftTimeLimitPointwise_partialEqLineDeriv {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d)
    (z : ℝ × GKEK.Phase d) :
    GKEK.spacetimeMomentumPartial ψ i z =
      lineDeriv ℝ ψ z (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  let slice : GKEK.Pos d → ℝ := fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)
  let direction : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 e)
  have hphase : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hmap : ContDiff ℝ ∞ (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) :=
    contDiff_const.prodMk hphase
  have hsliceCD : ContDiff ℝ ∞ slice := hψ.comp hmap
  have hslice : DifferentiableAt ℝ slice z.2.p :=
    (hsliceCD.differentiable (by simp)).differentiableAt
  have hcurve : HasDerivAt (fun t : ℝ => z.2.p + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z.2.p
  have hslice0 : z.2.p + (0 : ℝ) • e = z.2.p := by simp
  have hslice' : DifferentiableAt ℝ slice (z.2.p + (0 : ℝ) • e) := by
    simpa only [hslice0] using hslice
  have hcomp := hslice'.hasFDerivAt.comp_hasDerivAt 0 hcurve
  have hpath (t : ℝ) : z + t • direction =
      (z.1, GKEK.Phase.mk z.2.q (z.2.p + t • e)) := by
    apply Prod.ext
    · simp [direction]
    · apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
      apply Prod.ext <;>
        simp [direction, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, e,
          WithLp.ofLp_add, WithLp.ofLp_smul]
  have hline : HasDerivAt (fun t : ℝ => ψ (z + t • direction))
      (fderiv ℝ slice z.2.p e) 0 := by
    convert hcomp using 1
    · funext t
      exact congrArg ψ (hpath t)
    · simp
  change fderiv ℝ slice z.2.p e = _
  rw [← hline.deriv]
  rfl

private theorem kineticSoftTimeLimitPointwise_partialZeroOutside
    {d : ℕ} (ψ : ℝ × GKEK.Phase d → ℝ)
    (i : Fin d) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport ψ) : GKEK.spacetimeMomentumPartial ψ i z = 0 := by
  let f : GKEK.Pos d → ℝ := fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)
  have hmap : Continuous (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) := by
    change Continuous (fun p => (z.1, WithLp.toLp 2 (z.2.q, p)))
    exact continuous_const.prodMk <|
      (WithLp.prod_continuous_toLp (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d)).comp
        (continuous_const.prodMk continuous_id)
  have hslice : z.2.p ∉ tsupport f := by
    intro hp
    have hpull : z.2.p ∈
        (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) ⁻¹' tsupport ψ :=
      tsupport_comp_subset_preimage ψ hmap hp
    have hmk : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
      apply WithLp.ofLp_injective
      rfl
    exact hz (by simpa [f, hmk] using hpull)
  change fderiv ℝ f z.2.p (EuclideanSpace.single i 1) = 0
  rw [fderiv_of_notMem_tsupport ℝ hslice]
  simp

set_option linter.style.haveILetI false in
private theorem kineticSoftTimeLimitPointwise_locallyIntegrableOfLocallyMemLp
    {d : ℕ} (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    (f : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hf : GKEK.LocallyMemLpOn volume D f) : LocallyIntegrableOn f D volume := by
  rw [MeasureTheory.locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  letI instKineticSoftTimeLimitPointwiseFiniteRestrict : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKD).integrable (by norm_num)

set_option linter.style.haveILetI false in
private theorem kineticSoftTimeLimitPointwise_weakMomentumLine
    {d : ℕ} (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    (u : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hu : GKEK.LocallyMemLpOn volume D u)
    (hG : GKEK.LocallyMemLpOn volume D G)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn D u G) (i : Fin d) :
    TauCeti.HasWeakLineDerivOn volume ⟨D, hD⟩ u (fun z => G z i)
      (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
  have huLoc : LocallyIntegrableOn u D volume := by
    rw [MeasureTheory.locallyIntegrableOn_iff hD.isLocallyClosed]
    intro K hKD hK
    letI instFinite : IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa using hK.measure_lt_top⟩
    exact (hu K hK hKD).integrable (by norm_num)
  have hGCoordMem : GKEK.LocallyMemLpOn volume D (fun z => G z i) := by
    intro K hK hKD
    change MemLp (fun z => EuclideanSpace.proj (𝕜 := ℝ) i (G z)) 2
      (volume.restrict K)
    exact (hG K hK hKD).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hGCoordLoc : LocallyIntegrableOn (fun z => G z i) D volume := by
    rw [MeasureTheory.locallyIntegrableOn_iff hD.isLocallyClosed]
    intro K hKD hK
    letI instFinite : IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa using hK.measure_lt_top⟩
    exact (hGCoordMem K hK hKD).integrable (by norm_num)
  apply (TauCeti.hasWeakLineDerivOn_iff_testFunction (μ := volume)
    (Ω := ⟨D, hD⟩) (u := u) (u' := fun z => G z i)
    (v := (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)))).2
  refine ⟨inferInstance, huLoc, hGCoordLoc, ?_⟩
  intro ψ
  have hψ : GKEK.IsSmoothCompactTimePhaseTest (ψ : ℝ × GKEK.Phase d → ℝ) :=
    ⟨ψ.contDiff, ψ.hasCompactSupport⟩
  have hid := hweak.2.2.2.2 ψ hψ ψ.tsupport_subset i
  have hid' :
      ∫ z in D, lineDeriv ℝ (ψ : ℝ × GKEK.Phase d → ℝ) z
          (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) * u z ∂volume =
        -∫ z in D, ψ z * G z i ∂volume := by
    calc
      _ = ∫ z in D, u z * GKEK.spacetimeMomentumPartial
          (ψ : ℝ × GKEK.Phase d → ℝ) i z ∂volume := by
        apply setIntegral_congr_fun hD.measurableSet
        intro z hz
        have hpart := kineticSoftTimeLimitPointwise_partialEqLineDeriv
          (ψ : ℝ × GKEK.Phase d → ℝ) ψ.contDiff i z
        change lineDeriv ℝ (ψ : ℝ × GKEK.Phase d → ℝ) z
            (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) * u z =
          u z * GKEK.spacetimeMomentumPartial (ψ : ℝ × GKEK.Phase d → ℝ) i z
        rw [← hpart]
        ring
      _ = -∫ z in D, G z i * ψ z ∂volume := hid
      _ = -∫ z in D, ψ z * G z i ∂volume := by
        congr 1
        apply setIntegral_congr_fun hD.measurableSet
        intro z hz
        ring
  calc
    ∫ z, lineDeriv ℝ (ψ : ℝ × GKEK.Phase d → ℝ) z
        (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) • u z ∂volume =
        ∫ z in D, lineDeriv ℝ (ψ : ℝ × GKEK.Phase d → ℝ) z
          (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) • u z ∂volume := by
            symm
            exact TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
              ψ (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))
    _ = -∫ z in D, ψ z • (G z i) ∂volume := by
          simpa only [smul_eq_mul] using hid'
    _ = -∫ z, ψ z • (G z i) ∂volume := by
          apply congrArg Neg.neg
          exact TauCeti.setIntegral_smul_eq_integral_smul
            (μ := volume) (Ω := ⟨D, hD⟩) (w := fun z => G z i) ψ

private theorem kineticSoftTimeLimitPointwise_weakGradientAeEq
    {d : ℕ} {D : Set (ℝ × GKEK.Phase d)} (hD : IsOpen D)
    {u : ℝ × GKEK.Phase d → ℝ} {G H : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hu : GKEK.LocallyMemLpOn volume D u)
    (hG : GKEK.LocallyMemLpOn volume D G)
    (hH : GKEK.LocallyMemLpOn volume D H)
    (hweakG : GKEK.HasWeakMomentumGradientSpacetimeOn D u G)
    (hweakH : GKEK.HasWeakMomentumGradientSpacetimeOn D u H) :
    G =ᵐ[volume.restrict D] H := by
  have hcoord (i : Fin d) :
      (fun z => G z i) =ᵐ[volume.restrict D] (fun z => H z i) := by
    exact (kineticSoftTimeLimitPointwise_weakMomentumLine D hD u G hu hG hweakG i).ae_eq
      (kineticSoftTimeLimitPointwise_weakMomentumLine D hD u H hu hH hweakH i)
  filter_upwards [ae_all_iff.2 hcoord] with z hz
  ext i
  exact hz i

set_option maxHeartbeats 400000 in
-- The componentwise distribution uniqueness proof exceeds the default heartbeat cap.
set_option synthInstance.maxHeartbeats 200000 in
set_option linter.style.haveILetI false in
private theorem kineticSoftTimeLimitPointwise_weakGradientSub
    {d : ℕ} {D : Set (ℝ × GKEK.Phase d)} (hD : IsOpen D)
    {u v : ℝ × GKEK.Phase d → ℝ}
    {G H : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hu : GKEK.HasWeakMomentumGradientSpacetimeOn D u G)
    (hv : GKEK.HasWeakMomentumGradientSpacetimeOn D v H) :
    GKEK.HasWeakMomentumGradientSpacetimeOn D (fun z => u z - v z)
      (fun z => G z - H z) := by
  letI instKineticSoftTimeLimitPointwiseSpaceTimeContinuousSMul :
      ContinuousSMul ℝ (ℝ × GKEK.Phase d) := by
    letI instKineticSoftTimeLimitPointwisePhaseBoundedSMul :
        IsBoundedSMul ℝ (GKEK.Phase d) := NormedSpace.toIsBoundedSMul
    letI instKineticSoftTimeLimitPointwisePhaseContinuousSMul :
        ContinuousSMul ℝ (GKEK.Phase d) := IsBoundedSMul.continuousSMul
    exact Prod.continuousSMul
  rcases hu with ⟨_, hGsm, huLoc, hGLoc, hGweak⟩
  rcases hv with ⟨_, hHsm, hvLoc, hHLoc, hHweak⟩
  refine ⟨hD, hGsm.sub hHsm, ?_, ?_, ?_⟩
  · intro K hK hKD
    exact (huLoc K hK hKD).sub (hvLoc K hK hKD)
  · intro K hK hKD
    exact (hGLoc K hK hKD).sub (hHLoc K hK hKD)
  · intro φ hφ hφD i
    let ψ : TestFunction ⟨D, hD⟩ ℝ ⊤ := ⟨φ, hφ.1, hφ.2, hφD⟩
    let dir : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))
    have hweakG : GKEK.HasWeakMomentumGradientSpacetimeOn D u G :=
      ⟨hD, hGsm, huLoc, hGLoc, hGweak⟩
    have hweakH : GKEK.HasWeakMomentumGradientSpacetimeOn D v H :=
      ⟨hD, hHsm, hvLoc, hHLoc, hHweak⟩
    have hlineG := kineticSoftTimeLimitPointwise_weakMomentumLine D hD u G
      huLoc hGLoc hweakG i
    have hlineH := kineticSoftTimeLimitPointwise_weakMomentumLine D hD v H
      hvLoc hHLoc hweakH i
    have hline := hlineG.sub hlineH
    have hlineEq := hline.integral_lineDeriv_smul_eq_neg_integral_smul ψ
    have hleft :
        ∫ z in D, (u z - v z) * GKEK.spacetimeMomentumPartial φ i z ∂volume =
          ∫ z, lineDeriv ℝ φ z dir * (u z - v z) ∂volume := by
      calc
        _ = ∫ z in D, lineDeriv ℝ (φ : ℝ × GKEK.Phase d → ℝ) z dir *
            (u z - v z) ∂volume := by
              apply setIntegral_congr_fun hD.measurableSet
              intro z hz
              have hpart := kineticSoftTimeLimitPointwise_partialEqLineDeriv
                φ hφ.1 i z
              change (u z - v z) * GKEK.spacetimeMomentumPartial φ i z = _
              rw [hpart]
              ring
        _ = ∫ z, lineDeriv ℝ (φ : ℝ × GKEK.Phase d → ℝ) z dir •
            (u z - v z) ∂volume := by
              apply setIntegral_eq_integral_of_forall_compl_eq_zero
              intro z hz
              have hzφ : z ∉ tsupport φ := fun hts => hz (hφD hts)
              rw [TauCeti.lineDeriv_of_notMem_tsupport hzφ dir]
              simp
    have hright :
        -∫ z, φ z • ((G z) i - (H z) i) ∂volume =
          -∫ z in D, (G z - H z) i * φ z ∂volume := by
      apply congrArg Neg.neg
      calc
        ∫ z, φ z • ((G z) i - (H z) i) ∂volume =
            ∫ z in D, ψ z • ((G z) i - (H z) i) ∂volume := by
          exact (TauCeti.setIntegral_smul_eq_integral_smul
            (μ := volume) (Ω := ⟨D, hD⟩)
            (w := fun z : ℝ × GKEK.Phase d => (G z) i - (H z) i) ψ).symm
        _ = ∫ z in D, (G z - H z) i * φ z ∂volume := by
          apply setIntegral_congr_fun hD.measurableSet
          intro z hz
          change φ z * ((G z).ofLp i - (H z).ofLp i) =
            ((G z).ofLp i - (H z).ofLp i) * φ z
          ring
    have hlineEq' :
        ∫ z, lineDeriv ℝ φ z dir • (u z - v z) ∂volume =
          -∫ z, φ z • ((G z) i - (H z) i) ∂volume := by
      change ∫ z, lineDeriv ℝ (ψ : ℝ × GKEK.Phase d → ℝ) z
          (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) • (u z - v z) ∂volume =
        -∫ z, ψ z • ((fun z => (G z) i) - fun z => (H z) i) z ∂volume
      exact hlineEq
    calc
      ∫ z in D, (u z - v z) * GKEK.spacetimeMomentumPartial φ i z ∂volume =
          ∫ z, lineDeriv ℝ φ z dir * (u z - v z) ∂volume := hleft
      _ = ∫ z, lineDeriv ℝ φ z dir • (u z - v z) ∂volume := by
          apply integral_congr_ae
          filter_upwards with z
          simp only [smul_eq_mul]
      _ = -∫ z, φ z • ((G z) i - (H z) i) ∂volume := hlineEq'
      _ = -∫ z in D, (G z - H z) i * φ z ∂volume := hright

private theorem kineticSoftTimeLimitPointwise_restrictWeakGradient
    {d : ℕ} (D E : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D) (hE : IsOpen E)
    (hsub : D ⊆ E) (u : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn E u G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn D u G := by
  rcases hweak with ⟨_, hGsm, huLoc, hGLoc, hIBP⟩
  have hle : volume.restrict D ≤ volume.restrict E := Measure.restrict_mono_set volume hsub
  refine ⟨hD, hGsm.mono_measure hle, ?_, ?_, ?_⟩
  · intro K hK hKD
    exact huLoc K hK (fun z hz => hsub (hKD hz))
  · intro K hK hKD
    exact hGLoc K hK (fun z hz => hsub (hKD hz))
  · intro φ hφ hφD i
    have hleft :
        ∫ z in E, u z * GKEK.spacetimeMomentumPartial φ i z ∂volume =
          ∫ z in D, u z * GKEK.spacetimeMomentumPartial φ i z ∂volume := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hE.measurableSet hsub
      intro z hz
      have hzφ : z ∉ tsupport φ := fun hts => hz.2 (hφD hts)
      simp [kineticSoftTimeLimitPointwise_partialZeroOutside φ i z hzφ]
    have hright : ∫ z in E, G z i * φ z ∂volume =
        ∫ z in D, G z i * φ z ∂volume := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hE.measurableSet hsub
      intro z hz
      have hzφ : z ∉ tsupport φ := fun hts => hz.2 (hφD hts)
      simp [image_eq_zero_of_notMem_tsupport hzφ]
    rw [← hleft, ← hright]
    exact hIBP φ hφ (hφD.trans hsub) i

private noncomputable def kineticSoftTimeLimitPointwisePatchedGradient {d : ℕ}
    (G : ℕ → ℝ × GKEK.Phase d → GKEK.Pos d) :
    ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
      if 0 < z.1 then G (Nat.ceil z.1) z else 0

private theorem kineticSoftTimeLimitPointwise_patchEqStrip {d : ℕ}
    (u : ℝ × GKEK.Phase d → ℝ)
    (G : ℕ → ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : ∀ n : ℕ, GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 ((n : ℝ) + 1) ×ˢ (Set.univ : Set (GKEK.Phase d))) u (G n))
    (n : ℕ) :
    kineticSoftTimeLimitPointwisePatchedGradient G =ᵐ[
      volume.restrict (Ioo 0 (n : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)))] G n := by
  classical
  let Dn : Set (ℝ × GKEK.Phase d) := Ioo 0 (n : ℝ) ×ˢ Set.univ
  let μ : Measure (ℝ × GKEK.Phase d) := volume.restrict Dn
  let E : ℕ → Set (ℝ × GKEK.Phase d) := fun m => {z | Nat.ceil z.1 = m}
  have hceilMeas : Measurable (fun z : ℝ × GKEK.Phase d => Nat.ceil z.1) :=
    Nat.ceil_mono.measurable.comp measurable_fst
  have hEm (m : ℕ) : MeasurableSet (E m) := by
    dsimp [E]
    exact (measurableSet_singleton m).preimage hceilMeas
  have hcell : ∀ m, ∀ᵐ z ∂μ, z ∈ E m → G m z = G n z := by
    intro m
    by_cases hmn : m ≤ n
    · let Dm : Set (ℝ × GKEK.Phase d) := Ioo 0 ((m : ℝ) + 1) ×ˢ Set.univ
      have hsub : Dm ⊆ Ioo 0 ((n : ℝ) + 1) ×ˢ Set.univ := by
        rintro z ⟨⟨ht0, htend⟩, hx⟩
        exact ⟨⟨ht0, lt_of_lt_of_le htend (by exact_mod_cast Nat.add_le_add_right hmn 1)⟩, hx⟩
      have hDmOpen : IsOpen Dm := by dsimp [Dm]; exact isOpen_Ioo.prod isOpen_univ
      have hDnOpen : IsOpen (Ioo 0 ((n : ℝ) + 1) ×ˢ Set.univ) :=
        isOpen_Ioo.prod (isOpen_univ : IsOpen (Set.univ : Set (GKEK.Phase d)))
      have hGm := hG m
      have hGn := kineticSoftTimeLimitPointwise_restrictWeakGradient
        Dm (Ioo 0 ((n : ℝ) + 1) ×ˢ Set.univ) hDmOpen hDnOpen hsub u (G n) (hG n)
      have huniq := kineticSoftTimeLimitPointwise_weakGradientAeEq hDmOpen
        hGm.2.2.1 hGm.2.2.2.1 hGn.2.2.2.1 hGm hGn
      have hcellSub : Dn ∩ E m ⊆ Dm := by
        rintro z ⟨hz, hzm⟩
        change Nat.ceil z.1 = m at hzm
        have ht0 : 0 < z.1 := (Set.mem_Ioo.mp hz.1).1
        have hceil : z.1 ≤ (m : ℝ) := by
          have h := Nat.le_ceil z.1
          rw [← hzm]
          exact h
        refine ⟨⟨ht0, ?_⟩, Set.mem_univ _⟩
        have hmLt : (m : ℝ) < (m : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_self m
        linarith
      have hle := Measure.restrict_mono_set volume hcellSub
      have hEqInter : G m =ᵐ[volume.restrict (Dn ∩ E m)] G n :=
        (Measure.absolutelyContinuous_of_le hle).ae_eq huniq
      have hEqCell : G m =ᵐ[μ.restrict (E m)] G n := by
        simpa [μ, Measure.restrict_restrict (hEm m), inter_comm] using hEqInter
      exact (ae_restrict_iff' (hEm m)).mp hEqCell
    · filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with z hz
      intro hzm
      have ht : z.1 < (n : ℝ) := (Set.mem_Ioo.mp hz.1).2
      have hceil : Nat.ceil z.1 ≤ n := (Nat.ceil_le).2 ht.le
      change Nat.ceil z.1 = m at hzm
      exact (hmn (hzm ▸ hceil)).elim
  have hcarrier : ∀ᵐ z ∂μ, z ∈ Dn := ae_restrict_mem (by
    dsimp [Dn]
    exact (measurableSet_Ioo.prod MeasurableSet.univ))
  have hforall : ∀ᵐ z ∂μ, ∀ m, z ∈ E m →
      kineticSoftTimeLimitPointwisePatchedGradient G z = G n z := by
    apply ae_all_iff.2
    intro m
    filter_upwards [hcell m, hcarrier] with z hz hc hzm
    change Nat.ceil z.1 = m at hzm
    have hpos : 0 < z.1 := (Set.mem_Ioo.mp hc.1).1
    have hpatch : kineticSoftTimeLimitPointwisePatchedGradient G z = G m z := by
      simp [kineticSoftTimeLimitPointwisePatchedGradient, hpos, hzm]
    exact hpatch.trans (hz hzm)
  filter_upwards [hforall, hcarrier] with z hz hc
  have hpos : 0 < z.1 := (Set.mem_Ioo.mp hc.1).1
  exact hz (Nat.ceil z.1) (by simp [E])

private theorem kineticSoftTimeLimitPointwise_compactTimeBound {d : ℕ}
    (K : Set (ℝ × GKEK.Phase d)) (hK : IsCompact K)
    (hKD : K ⊆ Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))) :
    ∃ n : ℕ, K ⊆ Ioo (0 : ℝ) ((n : ℝ) + 1) ×ˢ (Set.univ : Set (GKEK.Phase d)) := by
  obtain ⟨M, hM⟩ := hK.bddAbove_image (f := fun z : ℝ × GKEK.Phase d => z.1)
    continuous_fst.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt M
  refine ⟨n, ?_⟩
  intro z hz
  have ht0 : 0 < z.1 := (hKD hz).1
  have hupper : z.1 ≤ M := hM ⟨z, hz, rfl⟩
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  exact ⟨⟨ht0, by linarith⟩, Set.mem_univ _⟩

private theorem kineticSoftTimeLimitPointwise_positiveTimeStripUnion {d : ℕ} :
    (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))) =
      ⋃ n : ℕ, Ioo (0 : ℝ) ((n : ℝ) + 1) ×ˢ (Set.univ : Set (GKEK.Phase d)) := by
  ext z
  constructor
  · rintro ⟨ht, hx⟩
    obtain ⟨n, hn⟩ := exists_nat_gt z.1
    refine Set.mem_iUnion.2 ⟨n, ⟨⟨ht, ?_⟩, hx⟩⟩
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  · rintro hz
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
    exact ⟨hn.1.1, hn.2⟩

private theorem kineticSoftTimeLimitPointwise_patchGradientOutput {d : ℕ}
    (u : ℝ × GKEK.Phase d → ℝ)
    (G : ℕ → ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : ∀ n : ℕ, GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 ((n : ℝ) + 1) ×ˢ (Set.univ : Set (GKEK.Phase d))) u (G n)) :
    ∃ Gsp : ℝ × GKEK.Phase d → GKEK.Pos d,
      GKEK.HasWeakMomentumGradientSpacetimeOn
        (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))) u Gsp := by
  classical
  let Gsp := kineticSoftTimeLimitPointwisePatchedGradient G
  let D : Set (ℝ × GKEK.Phase d) := Ioi (0 : ℝ) ×ˢ Set.univ
  have hDopen : IsOpen D := isOpen_Ioi.prod isOpen_univ
  have hLocalU : GKEK.LocallyMemLpOn volume D u := by
    intro K hK hKD
    obtain ⟨n, hn⟩ := kineticSoftTimeLimitPointwise_compactTimeBound K hK hKD
    exact (hG n).2.2.1 K hK hn
  have hLocalG : GKEK.LocallyMemLpOn volume D Gsp := by
    intro K hK hKD
    obtain ⟨n, hn⟩ := kineticSoftTimeLimitPointwise_compactTimeBound K hK hKD
    have hEqStrip := kineticSoftTimeLimitPointwise_patchEqStrip u G hG (n + 1)
    have hEqK : Gsp =ᵐ[volume.restrict K] G (n + 1) :=
      (Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set volume hn)).ae_eq
        (by simpa [Gsp] using hEqStrip)
    have hnG : K ⊆ Ioo 0 (((n + 1 : ℕ) : ℝ) + 1) ×ˢ Set.univ := by
      intro z hz
      rcases hn hz with ⟨⟨ht0, ht⟩, hx⟩
      refine ⟨⟨ht0, ?_⟩, hx⟩
      have hnstep : (n : ℝ) + 1 < ((n + 1 : ℕ) : ℝ) + 1 := by norm_num [Nat.cast_add]
      exact lt_trans ht hnstep
    have hGlocal := (hG (n + 1)).2.2.2.1 K hK hnG
    exact (memLp_congr_ae hEqK).mpr hGlocal
  have hGsm : AEStronglyMeasurable Gsp (volume.restrict D) := by
    change AEStronglyMeasurable Gsp (volume.restrict
      (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))))
    rw [kineticSoftTimeLimitPointwise_positiveTimeStripUnion]
    apply aestronglyMeasurable_iUnion_iff.mpr
    intro n
    have hEqStrip := kineticSoftTimeLimitPointwise_patchEqStrip u G hG (n + 1)
    have hEqStrip' : Gsp =ᵐ[volume.restrict
        (Ioo 0 ((n : ℝ) + 1) ×ˢ Set.univ)] G (n + 1) := by simpa [Gsp] using hEqStrip
    have hle : volume.restrict (Ioo 0 ((n : ℝ) + 1) ×ˢ Set.univ) ≤
        volume.restrict (Ioo 0 (((n + 1 : ℕ) : ℝ) + 1) ×ˢ Set.univ) :=
      Measure.restrict_mono_set (μ := (volume : Measure (ℝ × GKEK.Phase d))) (by
        rintro z ⟨⟨ht0, htn⟩, hx⟩
        have hnstep : (n : ℝ) + 1 < ((n + 1 : ℕ) : ℝ) + 1 := by norm_num [Nat.cast_add]
        exact ⟨⟨ht0, lt_trans htn hnstep⟩, hx⟩)
    exact ((hG (n + 1)).2.1.mono_measure hle).congr hEqStrip'.symm
  have hIBP : ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ D → ∀ i,
      ∫ z in D, u z * GKEK.spacetimeMomentumPartial φ i z ∂volume =
        -∫ z in D, Gsp z i * φ z ∂volume := by
    intro φ hφ hφD i
    have hK : IsCompact (tsupport φ) := hφ.2
    obtain ⟨n, hn⟩ := kineticSoftTimeLimitPointwise_compactTimeBound
      (tsupport φ) hK hφD
    let Dn : Set (ℝ × GKEK.Phase d) := Ioo 0 ((n : ℝ) + 1) ×ˢ Set.univ
    have hDnOpen : IsOpen Dn := by dsimp [Dn]; exact isOpen_Ioo.prod isOpen_univ
    have hDnSub : Dn ⊆ D := by rintro z ⟨⟨ht, _⟩, hx⟩; exact ⟨ht, hx⟩
    let D2 : Set (ℝ × GKEK.Phase d) := Ioo 0 (((n + 1 : ℕ) : ℝ) + 1) ×ˢ Set.univ
    have hD2Open : IsOpen D2 := by dsimp [D2]; exact isOpen_Ioo.prod isOpen_univ
    have hGWeak := kineticSoftTimeLimitPointwise_restrictWeakGradient Dn D2 hDnOpen hD2Open
      (by
        rintro z ⟨⟨ht, hz⟩, hx⟩
        have hnstep : (n : ℝ) + 1 < ((n + 1 : ℕ) : ℝ) + 1 := by norm_num [Nat.cast_add]
        exact ⟨⟨ht, lt_trans hz hnstep⟩, hx⟩) u (G (n + 1)) (hG (n + 1))
    have hEqStrip := kineticSoftTimeLimitPointwise_patchEqStrip u G hG (n + 1)
    have hEqStrip' : Gsp =ᵐ[volume.restrict Dn] G (n + 1) := by simpa [Gsp, Dn] using hEqStrip
    have hGWeakPatch : GKEK.HasWeakMomentumGradientSpacetimeOn Dn u Gsp := by
      rcases hGWeak with ⟨hOpen, hGmeas, huLoc, hGLoc, hIBP0⟩
      refine ⟨hOpen, hGmeas.congr hEqStrip'.symm, huLoc, ?_, ?_⟩
      · intro K hK hKD
        have hle := Measure.restrict_mono_set volume hKD
        exact (memLp_congr_ae ((Measure.absolutelyContinuous_of_le hle).ae_eq hEqStrip')).mpr
          (hGLoc K hK hKD)
      · intro ψ hψ hψD j
        have hcongr : ∫ z in Dn, Gsp z j * ψ z ∂volume =
            ∫ z in Dn, G (n + 1) z j * ψ z ∂volume := by
          apply integral_congr_ae
          filter_upwards [hEqStrip'] with z hz
          rw [hz]
        rw [hcongr]
        exact hIBP0 ψ hψ hψD j
    have hφDn : tsupport φ ⊆ Dn := hn
    have hleft : ∫ z in D, u z * GKEK.spacetimeMomentumPartial φ i z ∂volume =
        ∫ z in Dn, u z * GKEK.spacetimeMomentumPartial φ i z ∂volume := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hDopen.measurableSet hDnSub
      intro z hz
      have hzφ : z ∉ tsupport φ := fun hts => hz.2 (hφDn hts)
      simp [kineticSoftTimeLimitPointwise_partialZeroOutside φ i z hzφ]
    have hright : ∫ z in D, Gsp z i * φ z ∂volume =
        ∫ z in Dn, Gsp z i * φ z ∂volume := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hDopen.measurableSet hDnSub
      intro z hz
      have hzφ : z ∉ tsupport φ := fun hts => hz.2 (hφDn hts)
      simp [image_eq_zero_of_notMem_tsupport hzφ]
    rw [hleft, hright]
    exact hGWeakPatch.2.2.2.2 φ hφ hφDn i
  have hWeak : GKEK.HasWeakMomentumGradientSpacetimeOn D u Gsp :=
    ⟨hDopen, hGsm, hLocalU, hLocalG, hIBP⟩
  exact ⟨Gsp, by simpa [D] using hWeak⟩

private theorem kineticSoftTimeLimitPointwise_ordinaryInteriorPairing
    {d : ℕ} (U : GKEK.Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hweak : GKEK.OrdinaryKineticCauchyWeakForm .forward U γ ε T
      (fun _ => 0) g κ u)
    (hg : LocallyIntegrableOn g (Icc 0 T ×ˢ Set.univ)
      (volume.prod (GKEK.gibbs U ε)))
    (hκu : LocallyIntegrableOn (fun z => κ z.2 * u z.1 z.2)
      (Icc 0 T ×ˢ Set.univ) (volume.prod (GKEK.gibbs U ε)))
    (hu : LocallyIntegrableOn (Function.uncurry u) (Icc 0 T ×ˢ Set.univ)
      (volume.prod (GKEK.gibbs U ε)))
    (ψ : ℝ × GKEK.Phase d → ℝ)
    (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψsupport : tsupport ψ ⊆ Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) :
    GKEK.OrdinaryParabolicTestPairing .forward
      (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) U γ ε
      (Function.uncurry u) ψ =
      ∫ z in Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)),
        (g z - κ z.2 * u z.1 z.2) * ψ z ∂(volume.prod volume) := by
  classical
  let A : Set (ℝ × GKEK.Phase d) := Ioo 0 T ×ˢ Set.univ
  let O : (ℝ × GKEK.Phase d → ℝ) → ℝ := fun η =>
    (∫ t in Ioo 0 T, ∫ x,
      u t x * (-GKEK.dT η (t, x) -
        GKEK.spacetimeLebesgueAdjointFor .forward U γ ε η (t, x) +
        κ x * η (t, x)) ∂volume ∂volume) -
      ((∫ t in Ioo 0 T, ∫ x, g (t, x) * η (t, x) ∂volume ∂volume) +
        ∫ x, (0 : ℝ) * η (0, x) ∂volume)
  let Op : (ℝ × GKEK.Phase d → ℝ) → ℝ := fun η =>
    GKEK.OrdinaryParabolicTestPairing .forward A U γ ε (Function.uncurry u) η +
      (∫ z in A, (κ z.2 * u z.1 z.2) * η z ∂(volume.prod volume)) -
      ((∫ z in A, g z * η z ∂(volume.prod volume)) +
        ∫ x, (0 : ℝ) * η (0, x) ∂volume)
  have htraceZero : ∀ x, ψ (0, x) = 0 := by
    intro x
    by_contra hne
    have hsupport : (0, x) ∈ Function.support ψ := Function.mem_support.mpr hne
    have htsupport : (0, x) ∈ tsupport ψ := subset_tsupport ψ hsupport
    exact (lt_irrefl (0 : ℝ)) ((mem_Ioo.mp (hψsupport htsupport).1).1)
  have htraceIntegral : ∫ x, (0 : ℝ) * ψ (0, x) ∂volume = 0 := by
    simp [htraceZero]
  have hTerminal : IsFiniteStripCauchyTest T ψ := by
    refine ⟨hψ, ?_⟩
    apply Set.disjoint_left.mpr
    intro z hzψ hzT
    have hzI := hψsupport hzψ
    have hzT' : z.1 = T := by simpa using hzT.1
    have ht : 0 < z.1 ∧ z.1 < T := mem_Ioo.mp hzI.1
    rw [hzT'] at ht
    exact (lt_irrefl T) ht.2
  have hCauchy := hweak ψ hTerminal
  have hOzero : O ψ = 0 := by
    dsimp [O]
    rw [hCauchy, htraceIntegral]
    ring
  have hsplit := GKEK.Internal.Cauchy.weightedTestsEquivalenceStripResidualDecomposition
    U γ ε T hγ hε hT hLip .forward (fun _ => 0) g κ u locallyIntegrableOn_zero
      hg hκu hu ψ hψ
  have hOeq : O ψ = Op ψ := by
    simpa [O, Op, A] using hsplit.2
  have hOpzero : Op ψ = 0 := hOeq.symm.trans hOzero
  let K : Set (ℝ × GKEK.Phase d) := tsupport ψ
  let μA : Measure (ℝ × GKEK.Phase d) :=
    (volume.prod volume).restrict A
  have hK : IsCompact K := hψ.2
  have hGlocalVol :=
    (GKEK.Internal.Cauchy.weightedTestsEquivalenceStripLocalIntegrability
      U ε T hε hLip g hg K hK).2
  have hκulocalVol :=
    (GKEK.Internal.Cauchy.weightedTestsEquivalenceStripLocalIntegrability
      U ε T hε hLip (fun z : ℝ × GKEK.Phase d => κ z.2 * u z.1 z.2)
      hκu K hK).2
  have hGψOn : IntegrableOn (fun z : ℝ × GKEK.Phase d => g z * ψ z) K μA := by
    change IntegrableOn (fun z : ℝ × GKEK.Phase d => g z * ψ z) K
      ((volume.prod volume).restrict A)
    simpa [A] using hGlocalVol.mul_continuousOn hψ.1.continuous.continuousOn hK
  have hκuψOn : IntegrableOn
      (fun z : ℝ × GKEK.Phase d => (κ z.2 * u z.1 z.2) * ψ z) K μA := by
    change IntegrableOn (fun z : ℝ × GKEK.Phase d =>
      (κ z.2 * u z.1 z.2) * ψ z) K ((volume.prod volume).restrict A)
    simpa [A] using hκulocalVol.mul_continuousOn hψ.1.continuous.continuousOn hK
  have hGψSupport : Function.support (fun z : ℝ × GKEK.Phase d => g z * ψ z) ⊆ K :=
    (subset_tsupport _).trans tsupport_mul_subset_right
  have hκuψSupport : Function.support
      (fun z : ℝ × GKEK.Phase d => (κ z.2 * u z.1 z.2) * ψ z) ⊆ K :=
    (subset_tsupport _).trans tsupport_mul_subset_right
  have hGψ : Integrable (fun z : ℝ × GKEK.Phase d => g z * ψ z) μA :=
    (integrableOn_iff_integrable_of_support_subset hGψSupport).mp hGψOn
  have hκuψ : Integrable
      (fun z : ℝ × GKEK.Phase d => (κ z.2 * u z.1 z.2) * ψ z) μA :=
    (integrableOn_iff_integrable_of_support_subset hκuψSupport).mp hκuψOn
  have hsource :
      (∫ z in A, (g z - κ z.2 * u z.1 z.2) * ψ z ∂(volume.prod volume)) =
        (∫ z in A, g z * ψ z ∂(volume.prod volume)) -
          ∫ z in A, (κ z.2 * u z.1 z.2) * ψ z ∂(volume.prod volume) := by
    rw [show (fun z : ℝ × GKEK.Phase d => (g z - κ z.2 * u z.1 z.2) * ψ z) =
      fun z => g z * ψ z - (κ z.2 * u z.1 z.2) * ψ z by
        funext z
        ring]
    rw [integral_sub hGψ hκuψ]
  have hpair :
      GKEK.OrdinaryParabolicTestPairing .forward A U γ ε
          (Function.uncurry u) ψ =
        (∫ z in A, g z * ψ z ∂(volume.prod volume)) -
          ∫ z in A, (κ z.2 * u z.1 z.2) * ψ z ∂(volume.prod volume) := by
    dsimp [Op, A] at hOpzero
    rw [htraceIntegral] at hOpzero
    linarith
  calc
    GKEK.OrdinaryParabolicTestPairing .forward A U γ ε
        (Function.uncurry u) ψ =
        (∫ z in A, g z * ψ z ∂(volume.prod volume)) -
          ∫ z in A, (κ z.2 * u z.1 z.2) * ψ z ∂(volume.prod volume) := hpair
    _ = ∫ z in A, (g z - κ z.2 * u z.1 z.2) * ψ z ∂(volume.prod volume) := hsource.symm

private theorem kineticSoftTimeLimitPointwise_stationaryEquationOfRepresentative
    {d : ℕ} (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (hUlip : LocallyLipschitz U) (h : C(GKEK.Phase d, ℝ))
    (hweak : GKEK.Phase d → ℝ) (r : GKEK.Phase d → ℝ)
    (hstationary : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U
      γ ε hweak r)
    (hweakRep : h.1 =ᵐ[GKEK.gibbs U ε] hweak) :
    GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε h.1 r := by
  have hVolGibbs : volume ≪ GKEK.gibbs U ε :=
    kineticSoftTimeLimitPointwise_volumeAbsolutelyContinuousGibbs U ε hUlip
  have hEqVol : h.1 =ᵐ[volume] hweak := hVolGibbs.ae_eq hweakRep
  have hLoc : LocallyIntegrableOn h.1 Set.univ volume :=
    h.2.locallyIntegrable.locallyIntegrableOn Set.univ
  refine ⟨isOpen_univ, hLoc, hstationary.2.2.1, ?_⟩
  intro φ hφ hφD
  have hpair := hstationary.2.2.2 φ hφ hφD
  change (∫ x in Set.univ,
      hweak x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume) = _ at hpair
  have hEqRestr : h.1 =ᵐ[volume.restrict (Set.univ : Set (GKEK.Phase d))] hweak := by
    simpa using hEqVol
  calc
    ∫ x in Set.univ,
        h.1 x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume =
      ∫ x in Set.univ,
        hweak x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume := by
          apply integral_congr_ae
          filter_upwards [hEqRestr] with x hx
          rw [hx]
    _ = ∫ x in Set.univ, r x * φ x ∂volume := hpair

private theorem kineticSoftTimeLimitPointwise_ordinaryOperatorZeroOutsideEarly
    {d : ℕ} (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    {z : ℝ × GKEK.Phase d} (hz : z ∉ tsupport ψ) :
    -GKEK.dT ψ z - GKEK.spacetimeLebesgueAdjointFor .forward U γ ε ψ z = 0 := by
  have hderivs := GKEK.Internal.Wells.thermal_test_derivatives ψ hψ.1
  have hψz : ψ z = 0 := by
    by_contra hne
    exact hz (subset_tsupport ψ (Function.mem_support.mpr hne))
  have hdt : GKEK.dT ψ z = 0 := by
    have hz' : z ∉ tsupport (GKEK.dT ψ) := fun h => hz (hderivs.1.2 h)
    by_contra hne
    exact hz' (subset_tsupport _ (Function.mem_support.mpr hne))
  have hq : GKEK.gradQ ψ z = 0 := by
    have hz' : z ∉ tsupport (GKEK.gradQ ψ) := fun h => hz (hderivs.2.1.2 h)
    by_contra hne
    exact hz' (subset_tsupport _ (Function.mem_support.mpr hne))
  have hp : GKEK.gradP ψ z = 0 := by
    have hz' : z ∉ tsupport (GKEK.gradP ψ) := fun h => hz (hderivs.2.2.1.2 h)
    by_contra hne
    exact hz' (subset_tsupport _ (Function.mem_support.mpr hne))
  have hlap : GKEK.lapP ψ z = 0 := by
    have hz' : z ∉ tsupport (GKEK.lapP ψ) := fun h => hz (hderivs.2.2.2.2 h)
    by_contra hne
    exact hz' (subset_tsupport _ (Function.mem_support.mpr hne))
  simp [GKEK.spacetimeLebesgueAdjointFor, hψz, hdt, hq, hp, hlap]

private theorem kineticSoftTimeLimitPointwise_ordinaryPositiveEquation
    {d : ℕ} (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (γ ε k : ℝ) (hγ : 0 < γ)
    (hε : 0 < ε) (_hk : 0 < k)
    (A B : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (u : ℝ → GKEK.Phase d → ℝ)
    (hstrip : ∀ T, 0 < T → GKEK.IsKineticCauchySolution .forward U γ ε T
      (fun _ => 0) (fun z => k * A.1.indicator (fun _ => (1 : ℝ)) z.2)
      (fun x => k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x) u)
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))) :
    GKEK.OrdinaryParabolicTestPairing .forward
        (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))) U γ ε
        (Function.uncurry u) ψ =
      ∫ z in Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)),
        (k * A.1.indicator (fun _ => (1 : ℝ)) z.2 -
          k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) z.2 *
            u z.1 z.2) * ψ z ∂(volume.prod volume) := by
  classical
  let D : Set (ℝ × GKEK.Phase d) := Ioi (0 : ℝ) ×ˢ Set.univ
  obtain ⟨n, hn⟩ := kineticSoftTimeLimitPointwise_compactTimeBound
    (tsupport ψ) hψ.2 hψD
  let T : ℝ := (n : ℝ) + 1
  let E : Set (ℝ × GKEK.Phase d) := Ioo (0 : ℝ) T ×ˢ Set.univ
  have hT : 0 < T := by dsimp [T]; positivity
  have hψE : tsupport ψ ⊆ E := by simpa [E, T] using hn
  have hEopen : IsOpen E := by dsimp [E]; exact isOpen_Ioo.prod isOpen_univ
  have hDE : E ⊆ D := by
    intro z hz
    exact ⟨(mem_Ioo.mp hz.1).1, hz.2⟩
  have hcauchy := hstrip T hT
  have hordinary := kineticSoftTimeLimitPointwise_ordinaryCauchy U hUlip hU0
    γ ε k T hγ hε hT A B u hcauchy
  have hinside := kineticSoftTimeLimitPointwise_ordinaryInteriorPairing U γ ε T
    hγ hε hT hUlip (fun z => k * A.1.indicator (fun _ => (1 : ℝ)) z.2)
    (fun x => k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x)
    u hordinary.1 hordinary.2.2.1 hordinary.2.2.2 hordinary.2.1 ψ hψ hψE
  have hpair : GKEK.OrdinaryParabolicTestPairing .forward D U γ ε
      (Function.uncurry u) ψ =
      GKEK.OrdinaryParabolicTestPairing .forward E U γ ε
        (Function.uncurry u) ψ := by
    unfold GKEK.OrdinaryParabolicTestPairing
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (isOpen_Ioi.prod isOpen_univ).measurableSet hDE
    intro z hz
    have hzψ : z ∉ tsupport ψ := fun hts => hz.2 (hψE hts)
    have hOp := kineticSoftTimeLimitPointwise_ordinaryOperatorZeroOutsideEarly
      U γ ε ψ hψ hzψ
    simp [hOp]
  have hsource :
      (∫ z in E,
        (k * A.1.indicator (fun _ => (1 : ℝ)) z.2 -
          k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) z.2 *
            u z.1 z.2) * ψ z ∂(volume.prod volume)) =
      ∫ z in D,
        (k * A.1.indicator (fun _ => (1 : ℝ)) z.2 -
          k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) z.2 *
            u z.1 z.2) * ψ z ∂(volume.prod volume) := by
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (isOpen_Ioi.prod isOpen_univ).measurableSet hDE
    intro z hz
    have hzψ : z ∉ tsupport ψ := fun hts => hz.2 (hψE hts)
    have hzero : ψ z = 0 := by
      by_contra hne
      exact hzψ (subset_tsupport ψ (Function.mem_support.mpr hne))
    simp [hzero]
  calc
    GKEK.OrdinaryParabolicTestPairing .forward D U γ ε (Function.uncurry u) ψ =
      GKEK.OrdinaryParabolicTestPairing .forward E U γ ε
        (Function.uncurry u) ψ := hpair
    _ = ∫ z in E,
        (k * A.1.indicator (fun _ => (1 : ℝ)) z.2 -
          k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) z.2 *
            u z.1 z.2) * ψ z ∂(volume.prod volume) := hinside
    _ = ∫ z in D,
        (k * A.1.indicator (fun _ => (1 : ℝ)) z.2 -
          k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) z.2 *
            u z.1 z.2) * ψ z ∂(volume.prod volume) := hsource

private theorem kineticSoftTimeLimitPointwise_localIntegrablePositiveFromWeighted
    {d : ℕ} (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (a : ℝ × GKEK.Phase d → ℝ)
    (ha : ∀ T, 0 < T → LocallyIntegrableOn a
      (Icc (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (volume.prod (GKEK.gibbs U ε))) :
    LocallyIntegrableOn a (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (volume.prod volume) := by
  have hDopen : IsOpen (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))) :=
    isOpen_Ioi.prod isOpen_univ
  rw [MeasureTheory.locallyIntegrableOn_iff hDopen.isLocallyClosed]
  intro K hKD hK
  obtain ⟨n, hn⟩ := kineticSoftTimeLimitPointwise_compactTimeBound K hK hKD
  let T : ℝ := (n : ℝ) + 1
  let E : Set (ℝ × GKEK.Phase d) := Ioo (0 : ℝ) T ×ˢ Set.univ
  have hT : 0 < T := by dsimp [T]; positivity
  have hKE : K ⊆ E := by simpa [E, T] using hn
  have hlocal := GKEK.Internal.Cauchy.weightedTestsEquivalenceStripLocalIntegrability
    U ε T hε hLip a (ha T hT) K hK
  have hlocal' := hlocal.2
  change Integrable a (((volume.prod volume).restrict E).restrict K) at hlocal'
  rw [Measure.restrict_restrict_of_subset hKE] at hlocal'
  exact hlocal'

private theorem kineticSoftTimeLimitPointwise_ordinaryOperatorZeroOutside
    {d : ℕ} (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    {z : ℝ × GKEK.Phase d} (hz : z ∉ tsupport ψ) :
    -GKEK.dT ψ z - GKEK.spacetimeLebesgueAdjointFor .forward U γ ε ψ z = 0 := by
  have hderivs := GKEK.Internal.Wells.thermal_test_derivatives ψ hψ.1
  have hψz : ψ z = 0 := by
    by_contra hne
    exact hz (subset_tsupport ψ (Function.mem_support.mpr hne))
  have hdt : GKEK.dT ψ z = 0 := by
    have hz' : z ∉ tsupport (GKEK.dT ψ) := fun h => hz (hderivs.1.2 h)
    by_contra hne
    exact hz' (subset_tsupport _ (Function.mem_support.mpr hne))
  have hq : GKEK.gradQ ψ z = 0 := by
    have hz' : z ∉ tsupport (GKEK.gradQ ψ) := fun h => hz (hderivs.2.1.2 h)
    by_contra hne
    exact hz' (subset_tsupport _ (Function.mem_support.mpr hne))
  have hp : GKEK.gradP ψ z = 0 := by
    have hz' : z ∉ tsupport (GKEK.gradP ψ) := fun h => hz (hderivs.2.2.1.2 h)
    by_contra hne
    exact hz' (subset_tsupport _ (Function.mem_support.mpr hne))
  have hlap : GKEK.lapP ψ z = 0 := by
    have hz' : z ∉ tsupport (GKEK.lapP ψ) := fun h => hz (hderivs.2.2.2.2 h)
    by_contra hne
    exact hz' (subset_tsupport _ (Function.mem_support.mpr hne))
  simp [GKEK.spacetimeLebesgueAdjointFor, hψz, hdt, hq, hp, hlap]

private theorem kineticSoftTimeLimitPointwise_transportZeroOutside
    {d : ℕ} (ψ : ℝ × GKEK.Phase d → ℝ)
    (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ) {z : ℝ × GKEK.Phase d}
    (hz : z ∉ tsupport ψ) : GKEK.kineticTransport ψ z = 0 := by
  have hderiv := GKEK.Internal.Wells.thermal_test_derivatives ψ hψ.1
  have hψz : ψ z = 0 := by
    by_contra hne
    exact hz (subset_tsupport ψ (Function.mem_support.mpr hne))
  have hdt : GKEK.dT ψ z = 0 := by
    have hz' : z ∉ tsupport (GKEK.dT ψ) := fun h => hz (hderiv.1.2 h)
    by_contra hne
    exact hz' (subset_tsupport _ (Function.mem_support.mpr hne))
  have hq : GKEK.gradQ ψ z = 0 := by
    have hz' : z ∉ tsupport (GKEK.gradQ ψ) := fun h => hz (hderiv.2.1.2 h)
    by_contra hne
    exact hz' (subset_tsupport _ (Function.mem_support.mpr hne))
  simp [GKEK.kineticTransport, hdt, hq]

private theorem kineticSoftTimeLimitPointwise_transportTsupport
    {d : ℕ} (ψ : ℝ × GKEK.Phase d → ℝ)
    (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ) :
    tsupport (GKEK.kineticTransport ψ) ⊆ tsupport ψ := by
  change closure (Function.support (GKEK.kineticTransport ψ)) ⊆ tsupport ψ
  apply closure_minimal ?_ (isClosed_tsupport (f := ψ))
  intro z hz
  by_contra hnot
  have hzero := kineticSoftTimeLimitPointwise_transportZeroOutside ψ hψ hnot
  exact (Function.mem_support.mp hz) hzero

set_option linter.style.haveILetI false in
private theorem kineticSoftTimeLimitPointwise_locallyIntegrableGeneric
    {d : ℕ} {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    {D : Set (ℝ × GKEK.Phase d)} (hD : IsOpen D)
    (f : ℝ × GKEK.Phase d → β)
    (hf : GKEK.LocallyMemLpOn volume D f) : LocallyIntegrableOn f D volume := by
  rw [MeasureTheory.locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  letI instKineticSoftTimeLimitPointwiseFiniteRestrict : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKD).integrable (by norm_num)

private theorem kineticSoftTimeLimitPointwise_localTestProductIntegrable
    {d : ℕ} {D : Set (ℝ × GKEK.Phase d)} (hD : IsOpen D)
    (f m : ℝ × GKEK.Phase d → ℝ) (hf : LocallyIntegrableOn f D volume)
    (hm : Continuous m) (K : Set (ℝ × GKEK.Phase d)) (hK : IsCompact K)
    (hKD : K ⊆ D) (hmsupp : Function.support m ⊆ K) :
    Integrable (fun z => f z * m z) (volume.restrict D) := by
  have hprodLoc := hf.mul_continuousOn hm.continuousOn hD.isLocallyClosed
  have hprodOn : IntegrableOn (fun z => f z * m z) K volume :=
    hprodLoc.integrableOn_compact_subset hKD hK
  have hsupport : Function.support (fun z => f z * m z) ⊆ K := by
    intro z hz
    have hne : f z * m z ≠ 0 := by simpa [Function.mem_support] using hz
    exact hmsupp (Function.mem_support.mpr (mul_ne_zero_iff.mp hne).2)
  have hprod : Integrable (fun z => f z * m z) volume :=
    (integrableOn_iff_integrable_of_support_subset hsupport).mp hprodOn
  exact hprod.mono_measure Measure.restrict_le_self

set_option linter.style.haveILetI false in
private theorem kineticSoftTimeLimitPointwise_localEquationSub
    {d : ℕ} {D : Set (ℝ × GKEK.Phase d)} (hD : IsOpen D)
    (γ ε : ℝ) (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (s₁ s₂ u₁ u₂ : ℝ × GKEK.Phase d → ℝ)
    (G₁ G₂ : ℝ × GKEK.Phase d → GKEK.Pos d)
    (h₁ : GKEK.KineticLocalWeakEquation D γ ε B s₁ u₁ G₁)
    (h₂ : GKEK.KineticLocalWeakEquation D γ ε B s₂ u₂ G₂) :
    GKEK.KineticLocalWeakEquation D γ ε B (fun z => s₁ z - s₂ z)
      (fun z => u₁ z - u₂ z) (fun z => G₁ z - G₂ z) := by
  have hG₁loc : LocallyIntegrableOn G₁ D volume :=
    kineticSoftTimeLimitPointwise_locallyIntegrableGeneric hD G₁ h₁.1.2.2.2.1
  have hG₂loc : LocallyIntegrableOn G₂ D volume :=
    kineticSoftTimeLimitPointwise_locallyIntegrableGeneric hD G₂ h₂.1.2.2.2.1
  have hu₁loc : LocallyIntegrableOn u₁ D volume :=
    kineticSoftTimeLimitPointwise_locallyIntegrableGeneric hD u₁ h₁.1.2.2.1
  have hu₂loc : LocallyIntegrableOn u₂ D volume :=
    kineticSoftTimeLimitPointwise_locallyIntegrableGeneric hD u₂ h₂.1.2.2.1
  have hBG : LocallyIntegrableOn (fun z => inner ℝ (B z) (G₁ z - G₂ z)) D volume := by
    have hsub := h₁.2.1.sub h₂.2.1
    have heq : (fun z => inner ℝ (B z) (G₁ z - G₂ z)) =
        fun z => inner ℝ (B z) (G₁ z) - inner ℝ (B z) (G₂ z) := by
      funext z
      simp [inner_sub_right]
    rw [heq]
    exact hsub
  have hs : LocallyIntegrableOn (fun z => s₁ z - s₂ z) D volume :=
    h₁.2.2.1.sub h₂.2.2.1
  have hgrad := kineticSoftTimeLimitPointwise_weakGradientSub hD h₁.1 h₂.1
  refine ⟨hgrad, hBG, hs, ?_⟩
  intro ψ hψ hψD
  let K := tsupport ψ
  have hK : IsCompact K := hψ.2
  have hKD : K ⊆ D := hψD
  have hderivs := GKEK.Internal.Wells.thermal_test_derivatives ψ hψ.1
  have htransportCont : Continuous (GKEK.kineticTransport ψ) := by
    change Continuous (fun z => GKEK.dT ψ z + inner ℝ z.2.p (GKEK.gradQ ψ z))
    have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
      change Continuous (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        WithLp.snd z.2)
      exact (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
    exact hderivs.1.1.continuous.add
      (continuous_inner.comp (hp.prodMk hderivs.2.1.1.continuous))
  have hgradCont : Continuous (GKEK.gradP ψ) := hderivs.2.2.1.1.continuous
  have hψCont : Continuous ψ := hψ.1.continuous
  have htransportSupp : Function.support (GKEK.kineticTransport ψ) ⊆ K := by
    exact (subset_tsupport _).trans
      (kineticSoftTimeLimitPointwise_transportTsupport ψ hψ)
  have hψSupp : Function.support ψ ⊆ K := subset_tsupport _
  have hT₁ := kineticSoftTimeLimitPointwise_localTestProductIntegrable
    hD u₁ (GKEK.kineticTransport ψ) hu₁loc htransportCont K hK hKD htransportSupp
  have hT₂ := kineticSoftTimeLimitPointwise_localTestProductIntegrable
    hD u₂ (GKEK.kineticTransport ψ) hu₂loc htransportCont K hK hKD htransportSupp
  have hS₁ := kineticSoftTimeLimitPointwise_localTestProductIntegrable hD
    (fun z => inner ℝ (B z) (G₁ z) + s₁ z) ψ
    (h₁.2.1.add h₁.2.2.1) hψCont K hK hKD hψSupp
  have hS₂ := kineticSoftTimeLimitPointwise_localTestProductIntegrable hD
    (fun z => inner ℝ (B z) (G₂ z) + s₂ z) ψ
    (h₂.2.1.add h₂.2.2.1) hψCont K hK hKD hψSupp
  have hPtop : MemLp (GKEK.gradP ψ) ⊤ (volume.restrict K) := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hgradCont.continuousOn
    apply memLp_top_of_bound hgradCont.measurable.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact hC z hz
  have hPintOn : IntegrableOn
      (fun z => inner ℝ (G₁ z) (GKEK.gradP ψ z)) K volume := by
    have hmem2 : MemLp (fun z => inner ℝ (G₁ z) (GKEK.gradP ψ z)) 2
        (volume.restrict K) := by
      apply MemLp.of_bilin (inner ℝ) 1 (h₁.1.2.2.2.1 K hK hKD) hPtop continuous_inner
      filter_upwards with z
      simpa using nnNorm_inner_le_nnNorm (G₁ z) (GKEK.gradP ψ z)
    letI instKineticSoftTimeLimitPointwiseFiniteCompactRestrictP :
        IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    exact memLp_one_iff_integrable.mp (hmem2.mono_exponent (by norm_num))
  have hQintOn : IntegrableOn
      (fun z => inner ℝ (G₂ z) (GKEK.gradP ψ z)) K volume := by
    have hmem2 : MemLp (fun z => inner ℝ (G₂ z) (GKEK.gradP ψ z)) 2
        (volume.restrict K) := by
      apply MemLp.of_bilin (inner ℝ) 1 (h₂.1.2.2.2.1 K hK hKD) hPtop continuous_inner
      filter_upwards with z
      simpa using nnNorm_inner_le_nnNorm (G₂ z) (GKEK.gradP ψ z)
    letI instKineticSoftTimeLimitPointwiseFiniteCompactRestrictQ :
        IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    exact memLp_one_iff_integrable.mp (hmem2.mono_exponent (by norm_num))
  have hPsupp : Function.support (fun z => inner ℝ (G₁ z) (GKEK.gradP ψ z)) ⊆ K := by
    intro z hz
    by_contra hnot
    have hzero : GKEK.gradP ψ z = 0 := by
      have hgradSupp := hderivs.2.2.1.2
      have hz' : z ∉ tsupport (GKEK.gradP ψ) := fun hh => hnot (hderivs.2.2.1.2 hh)
      by_contra hne
      exact hz' (subset_tsupport _ (Function.mem_support.mpr hne))
    exact (Function.mem_support.mp hz) (by simp [hzero])
  have hQsupp : Function.support (fun z => inner ℝ (G₂ z) (GKEK.gradP ψ z)) ⊆ K := by
    intro z hz
    by_contra hnot
    have hzero : GKEK.gradP ψ z = 0 := by
      have hz' : z ∉ tsupport (GKEK.gradP ψ) := fun hh => hnot (hderivs.2.2.1.2 hh)
      by_contra hne
      exact hz' (subset_tsupport _ (Function.mem_support.mpr hne))
    exact (Function.mem_support.mp hz) (by simp [hzero])
  have hPint : Integrable
      (fun z => inner ℝ (G₁ z) (GKEK.gradP ψ z)) (volume.restrict D) := by
    exact ((integrableOn_iff_integrable_of_support_subset hPsupp).mp hPintOn).mono_measure
      Measure.restrict_le_self
  have hQint : Integrable
      (fun z => inner ℝ (G₂ z) (GKEK.gradP ψ z)) (volume.restrict D) := by
    exact ((integrableOn_iff_integrable_of_support_subset hQsupp).mp hQintOn).mono_measure
      Measure.restrict_le_self
  have hTsub :
      ∫ z in D, (u₁ z - u₂ z) * GKEK.kineticTransport ψ z ∂volume =
        (∫ z in D, u₁ z * GKEK.kineticTransport ψ z ∂volume) -
          ∫ z in D, u₂ z * GKEK.kineticTransport ψ z ∂volume := by
    have hfun : (fun z => (u₁ z - u₂ z) * GKEK.kineticTransport ψ z) =
        fun z => u₁ z * GKEK.kineticTransport ψ z - u₂ z * GKEK.kineticTransport ψ z := by
      funext z
      ring
    rw [hfun, integral_sub hT₁ hT₂]
  have hPsub :
      ∫ z in D, inner ℝ (G₁ z - G₂ z) (GKEK.gradP ψ z) ∂volume =
        (∫ z in D, inner ℝ (G₁ z) (GKEK.gradP ψ z) ∂volume) -
          ∫ z in D, inner ℝ (G₂ z) (GKEK.gradP ψ z) ∂volume := by
    have hfun : (fun z => inner ℝ (G₁ z - G₂ z) (GKEK.gradP ψ z)) =
        fun z => inner ℝ (G₁ z) (GKEK.gradP ψ z) - inner ℝ (G₂ z) (GKEK.gradP ψ z) := by
      funext z
      simp [inner_sub_left]
    rw [hfun, integral_sub hPint hQint]
  have hSsub :
      ∫ z in D, (inner ℝ (B z) (G₁ z - G₂ z) + (s₁ z - s₂ z)) * ψ z ∂volume =
        (∫ z in D, (inner ℝ (B z) (G₁ z) + s₁ z) * ψ z ∂volume) -
          ∫ z in D, (inner ℝ (B z) (G₂ z) + s₂ z) * ψ z ∂volume := by
    have hfun : (fun z => (inner ℝ (B z) (G₁ z - G₂ z) + (s₁ z - s₂ z)) * ψ z) =
        fun z => (inner ℝ (B z) (G₁ z) + s₁ z) * ψ z -
          (inner ℝ (B z) (G₂ z) + s₂ z) * ψ z := by
      funext z
      simp [inner_sub_right]
      ring
    rw [hfun, integral_sub hS₁ hS₂]
  have heq₁ := h₁.2.2.2 ψ hψ hψD
  have heq₂ := h₂.2.2.2 ψ hψ hψD
  rw [hTsub, hPsub, hSsub]
  linarith

private theorem kineticSoftTimeLimitPointwise_restrictLocalEquation
    {d : ℕ} (D E : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    (hE : IsOpen E) (hsub : D ⊆ E) (γ ε : ℝ)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (s u : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hEq : GKEK.KineticLocalWeakEquation E γ ε B s u G) :
    GKEK.KineticLocalWeakEquation D γ ε B s u G := by
  rcases hEq with ⟨hgrad, hBG, hs, hweak⟩
  refine ⟨kineticSoftTimeLimitPointwise_restrictWeakGradient D E hD hE hsub u G hgrad,
    hBG.mono_set hsub, hs.mono_set hsub, ?_⟩
  intro ψ hψ hψD
  have hψE : tsupport ψ ⊆ E := hψD.trans hsub
  have htransport :
      ∫ z in E, u z * GKEK.kineticTransport ψ z ∂volume =
        ∫ z in D, u z * GKEK.kineticTransport ψ z ∂volume := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hE.measurableSet hsub
    intro z hz
    have hzψ : z ∉ tsupport ψ := fun hts => hz.2 (hψD hts)
    simp [kineticSoftTimeLimitPointwise_transportZeroOutside ψ hψ hzψ]
  have hdiffusion :
      ∫ z in E, inner ℝ (G z) (GKEK.gradP ψ z) ∂volume =
        ∫ z in D, inner ℝ (G z) (GKEK.gradP ψ z) ∂volume := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hE.measurableSet hsub
    intro z hz
    have hderiv := GKEK.Internal.Wells.thermal_test_derivatives ψ hψ.1
    have hzψ : z ∉ tsupport ψ := fun hts => hz.2 (hψD hts)
    have hzgrad : z ∉ tsupport (GKEK.gradP ψ) := fun hts => hzψ (hderiv.2.2.1.2 hts)
    have hzero : GKEK.gradP ψ z = 0 := by
      by_contra hne
      exact hzgrad (subset_tsupport _ (Function.mem_support.mpr hne))
    simp [hzero]
  have hsource :
      ∫ z in E, (inner ℝ (B z) (G z) + s z) * ψ z ∂volume =
        ∫ z in D, (inner ℝ (B z) (G z) + s z) * ψ z ∂volume := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hE.measurableSet hsub
    intro z hz
    have hzψ : z ∉ tsupport ψ := fun hts => hz.2 (hψD hts)
    have hzero : ψ z = 0 := by
      by_contra hne
      exact hzψ (subset_tsupport ψ (Function.mem_support.mpr hne))
    simp [hzero]
  rw [← htransport, ← hdiffusion, ← hsource]
  exact hweak ψ hψ hψE

/-- The time limit pointwise step in the proof of Lemma (ca:lem:kinetic-soft); pointwise
identification by compact-uniform convergence. -/
theorem kineticSoftTimeLimitPointwise {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε k : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hk : 0 < k)
    (A B : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (u uStar : ℝ → GKEK.Phase d → ℝ)
    (h : C(GKEK.Phase d, ℝ)) (hweak : GKEK.Phase d → ℝ)
    (G : GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn Set.univ h.1 G ∧
      MemLp G (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (hmem : MemLp h.1 (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (hpen : GKEK.Internal.Capacity.IsKineticParabolicPenalty hd U hUlip hU0
      hUconf γ ε A B hAB ⟨k, hk⟩ u uStar)
    (hcont : ContinuousOn (Function.uncurry u)
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
    (hmon : ∀ t s, 0 < t → 0 < s → ∀ x,
      0 ≤ u t x ∧ u t x ≤ u (t + s) x ∧ u (t + s) x ≤ 1)
    (hstationary : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε hweak
      (fun x => k * A.1.indicator (fun _ => (1 : ℝ)) x -
        k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * h x))
    (hweakRep : h.1 =ᵐ[GKEK.gibbs U ε] hweak)
    (hL2 : Tendsto (fun t => ∫ x, (u t x - h.1 x) ^ 2 ∂GKEK.gibbs U ε)
      atTop (𝓝 0)) :
    (GKEK.HasWeakMomentumGradientOn Set.univ h.1 G ∧
      MemLp G (2 : ℝ≥0∞) (GKEK.gibbs U ε)) ∧
    (∀ x, h.1 x = ⨆ t : {t : ℝ // 0 < t}, u t.1 x) ∧
    (∀ x, Tendsto (fun t => u t x) atTop (𝓝 (h.1 x))) ∧
    ∀ K, IsCompact K → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ t in atTop, ∀ x ∈ K, |u t x - h.1 x| < δ := by
  classical
  let D : Set (ℝ × GKEK.Phase d) := Ioi (0 : ℝ) ×ˢ Set.univ
  let g : ℝ × GKEK.Phase d → ℝ := fun z =>
    k * A.1.indicator (fun _ => (1 : ℝ)) z.2
  let c : ℝ × GKEK.Phase d → ℝ := fun z =>
    k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) z.2
  let v : ℝ × GKEK.Phase d → ℝ := fun z => h.1 z.2
  let Utime : ℝ × GKEK.Phase d → ℝ := Function.uncurry u
  let w : ℝ × GKEK.Phase d → ℝ := fun z => v z - Utime z
  have hDopen : IsOpen D := by dsimp [D]; exact isOpen_Ioi.prod isOpen_univ
  have hstrip : ∀ T, 0 < T → GKEK.IsKineticCauchySolution .forward U γ ε T
      (fun _ => 0) g (fun x => k *
        (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x) u := by
    intro T hT
    exact (hpen.2.2 T hT).1
  have hstat : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε h.1
      (fun x => k * A.1.indicator (fun _ => (1 : ℝ)) x -
        k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * h.1 x) :=
    kineticSoftTimeLimitPointwise_stationaryEquationOfRepresentative U γ ε hUlip h hweak
      (fun x => k * A.1.indicator (fun _ => (1 : ℝ)) x -
        k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * h.1 x)
      hstationary hweakRep
  have habove := kineticSoftTimeLimitPointwise_stationaryAboveSlices hd U hUlip hU0
    hUconf γ ε k hγ hε hk A B hAB u uStar h hmem hpen hcont hmon hL2
  let Gstrip : ℕ → ℝ × GKEK.Phase d → GKEK.Pos d := fun n =>
    Classical.choose (hstrip ((n : ℝ) + 1) (by positivity)).graph
  have hGstrip : ∀ n : ℕ, GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo (0 : ℝ) ((n : ℝ) + 1) ×ˢ (Set.univ : Set (GKEK.Phase d)))
      Utime (Gstrip n) := by
    intro n
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact (Classical.choose_spec
      (hstrip ((n : ℝ) + 1) (by linarith)).graph).2.2
  obtain ⟨Hu, hUgrad⟩ :=
    kineticSoftTimeLimitPointwise_patchGradientOutput Utime Gstrip hGstrip
  have hHstat := GKEK.Internal.Cauchy.hasWeakMomentumGradientSpacetimeOn_stationary
    (I := Ioi (0 : ℝ)) (D := Set.univ) isOpen_Ioi h.1 G hG.1
  let H : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => G z.2 - Hu z
  have hH : GKEK.HasWeakMomentumGradientSpacetimeOn D w H := by
    simpa [D, w, v, Utime, H, Function.uncurry] using
      kineticSoftTimeLimitPointwise_weakGradientSub hDopen hHstat hUgrad
  have hWcont0 : ContinuousOn v D := by
    exact (h.2.comp continuous_snd).continuousOn
  have hWcont : ContinuousOn w D := by
    exact hWcont0.sub hcont
  have hgStripLoc : ∀ T, 0 < T → LocallyIntegrableOn g
      (Icc (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (volume.prod (GKEK.gibbs U ε)) := by
    intro T hT
    exact (kineticSoftTimeLimitPointwise_ordinaryCauchy U hUlip hU0 γ ε k T
      hγ hε hT A B u (hstrip T hT)).2.2.1
  have hgLoc : LocallyIntegrableOn g D (volume.prod volume) :=
    kineticSoftTimeLimitPointwise_localIntegrablePositiveFromWeighted
      U ε hε hUlip g hgStripLoc
  have hvLoc : LocallyIntegrableOn v D (volume.prod volume) :=
    kineticSoftTimeLimitPointwise_locallyIntegrableGeneric hDopen v hHstat.2.2.1
  have huLoc : LocallyIntegrableOn Utime D (volume.prod volume) :=
    kineticSoftTimeLimitPointwise_locallyIntegrableGeneric hDopen Utime hUgrad.2.2.1
  have hcMeas : Measurable c := by
    apply measurable_const.mul
    exact (measurable_const.indicator
      (isOpen_interior.union isOpen_interior).measurableSet).comp measurable_snd
  have hcBound : ∃ M : ℝ, ∀ z ∈ D, ‖c z‖ ≤ M := by
    refine ⟨k, ?_⟩
    intro z hz
    dsimp [c]
    by_cases hzS : z.2 ∈ interior A.1 ∪ interior B.1
    · simp [Set.indicator_of_mem hzS, abs_of_nonneg hk.le]
    · simpa [Set.indicator_of_notMem hzS] using hk.le
  have hstatOrd : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D →
      GKEK.OrdinaryParabolicTestPairing .forward D U γ ε v ψ =
        ∫ z in D, (g z - c z * v z) * ψ z ∂(volume.prod volume) := by
    intro ψ hψ hψD
    have hpair := GKEK.Internal.Capacity.kinetic_soft_stationary_time_pairing
      U γ ε hγ hε hUlip h.1
      (fun x => k * A.1.indicator (fun _ => (1 : ℝ)) x -
        k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * h.1 x)
      hstat ψ hψ (by simpa [D] using hψD)
    simpa [D, g, c, v] using hpair
  have hOrdU : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D →
      GKEK.OrdinaryParabolicTestPairing .forward D U γ ε Utime ψ =
        ∫ z in D, (g z - c z * Utime z) * ψ z ∂(volume.prod volume) := by
    intro ψ hψ hψD
    simpa [D, g, c, Utime, Function.uncurry] using
      kineticSoftTimeLimitPointwise_ordinaryPositiveEquation U hUlip hU0 γ ε k
        hγ hε hk A B u hstrip ψ hψ hψD
  have hOrdSub := GKEK.Internal.Capacity.kinetic_soft_ordinary_absorption_sub
    hDopen U γ ε hγ hε hUlip g c v Utime hgLoc hcMeas hcBound hvLoc huLoc hstatOrd hOrdU
  let R : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d :=
    GKEK.Internal.Cauchy.spacetimeConfigurationReflection
  let cR : ℝ × GKEK.Phase d → ℝ := fun z => c (R z)
  let wR : ℝ × GKEK.Phase d → ℝ := fun z => w (R z)
  let HR : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => H (R z)
  have hReflected := GKEK.Internal.Capacity.kinetic_soft_reflected_absorption
    U γ ε hγ hε hUlip c w H hOrdSub.1 hH hOrdSub.2
  have hRphaseCont : Continuous
      (GKEK.Internal.Cauchy.configurationReflection : GKEK.Phase d → GKEK.Phase d) := by
    let L : GKEK.Phase d ≃ₗᵢ[ℝ] GKEK.Phase d :=
      LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.neg ℝ)
        (LinearIsometryEquiv.refl ℝ (GKEK.Pos d))
    have hEq : GKEK.Internal.Cauchy.configurationReflection = L := by
      funext x
      apply WithLp.toLp_injective 2
      simp [L, GKEK.Internal.Cauchy.configurationReflection,
        LinearIsometryEquiv.withLpProdCongr_apply, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p]
    rw [hEq]
    exact L.continuous
  have hRcont : Continuous R := by
    change Continuous (fun z : ℝ × GKEK.Phase d =>
      (z.1, GKEK.Internal.Cauchy.configurationReflection z.2))
    exact continuous_fst.prodMk (hRphaseCont.comp continuous_snd)
  have hRD : MapsTo R D D := by
    intro z hz
    exact ⟨by simpa [R, GKEK.Internal.Cauchy.spacetimeConfigurationReflection] using hz.1,
      Set.mem_univ _⟩
  have hwRcont : ContinuousOn wR D := by
    exact hWcont.comp hRcont.continuousOn hRD
  let D₁ : Set (ℝ × GKEK.Phase d) := Ioi (1 : ℝ) ×ˢ Set.univ
  have hD₁open : IsOpen D₁ := isOpen_Ioi.prod isOpen_univ
  have hD₁sub : D₁ ⊆ D := by
    intro z hz
    exact ⟨lt_trans (by norm_num) hz.1, Set.mem_univ _⟩
  have hsourceNonpos : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆
      (Ioi (1 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))) →
      (∀ z, 0 ≤ ψ z) →
      GKEK.OrdinaryParabolicTestPairing .forward
        (Ioi (1 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))) U γ ε w ψ ≤ 0 := by
    intro ψ hψ hψD hψNonneg
    change GKEK.OrdinaryParabolicTestPairing .forward D₁ U γ ε w ψ ≤ 0
    have hEq0 := hOrdSub.2 ψ hψ (by
      intro z hz
      exact ⟨lt_trans (by norm_num) (hψD hz).1, Set.mem_univ _⟩)
    have hPairRestrict : GKEK.OrdinaryParabolicTestPairing .forward D U γ ε w ψ =
        GKEK.OrdinaryParabolicTestPairing .forward D₁ U γ ε w ψ := by
      unfold GKEK.OrdinaryParabolicTestPairing
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hDopen.measurableSet hD₁sub
      intro z hz
      have hzψ : z ∉ tsupport ψ := fun hts => hz.2 (hψD hts)
      have hOp := kineticSoftTimeLimitPointwise_ordinaryOperatorZeroOutsideEarly
        U γ ε ψ hψ hzψ
      simp [hOp]
    have hSourceRestrict :
        (∫ z in D, (-c z * w z) * ψ z ∂(volume.prod volume)) =
          ∫ z in D₁, (-c z * w z) * ψ z ∂(volume.prod volume) := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        hDopen.measurableSet hD₁sub
      intro z hz
      have hzψ : z ∉ tsupport ψ := fun hts => hz.2 (hψD hts)
      have hzero : ψ z = 0 := by
        by_contra hne
        exact hzψ (subset_tsupport ψ (Function.mem_support.mpr hne))
      simp [hzero]
    have hIntegralNonpos :
        (∫ z in D₁, (-c z * w z) * ψ z ∂(volume.prod volume)) ≤ 0 := by
      apply integral_nonpos_of_ae
      filter_upwards [ae_restrict_mem hD₁open.measurableSet] with z hz
      have ht : 0 < z.1 := lt_trans (by norm_num) hz.1
      have huBelow := habove z.1 ht z.2
      have hcNonneg : 0 ≤ c z := by
        dsimp [c]
        by_cases hzS : z.2 ∈ interior A.1 ∪ interior B.1
        · simpa [Set.indicator_of_mem hzS] using hk.le
        · simp [Set.indicator_of_notMem hzS]
      have hwNonneg : 0 ≤ w z := sub_nonneg.mpr huBelow
      have hcw : 0 ≤ c z * w z := mul_nonneg hcNonneg hwNonneg
      have hneg : (-c z * w z) ≤ 0 := by
        simpa [neg_mul] using (neg_nonpos.mpr hcw)
      exact mul_nonpos_of_nonpos_of_nonneg hneg (hψNonneg z)
    calc
      GKEK.OrdinaryParabolicTestPairing .forward D₁ U γ ε w ψ =
          GKEK.OrdinaryParabolicTestPairing .forward D U γ ε w ψ := hPairRestrict.symm
      _ = ∫ z in D, (-c z * (v z - Utime z)) * ψ z ∂(volume.prod volume) := hEq0
      _ = ∫ z in D₁, (-c z * w z) * ψ z ∂(volume.prod volume) := by
        simpa [w] using hSourceRestrict
      _ ≤ 0 := hIntegralNonpos
  have hGradOne : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioi (1 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))) w H := by
    exact kineticSoftTimeLimitPointwise_restrictWeakGradient
      (Ioi (1 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))) D hD₁open hDopen hD₁sub w H hH
  have hcontOne : ContinuousOn w
      (Ioi (1 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))) := hWcont.mono hD₁sub
  have hBbound : ∀ K₀ : Set (ℝ × GKEK.Phase d), IsCompact K₀ →
      K₀ ⊆ Ioi (1 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)) →
      GKEK.EssentiallyBoundedVectorOn volume K₀
        (fun z => -gradient U (-z.2.q) - γ • z.2.p) := by
    intro K₀ hK₀ hK₀sub
    have hK₀D : K₀ ⊆ D := hK₀sub.trans hD₁sub
    exact hReflected.2 K₀ hK₀ hK₀D
  have htrunc : ∀ r : ℝ, ∀ hr : 0 < r, ∀ z₀ : ℝ × GKEK.Phase d,
      GKEK.kineticCylinder r hr z₀ ⊆ Ioi (1 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)) →
      GKEK.IsKineticCylinderUpperBoundSubsolution r hr z₀ γ ε
        (fun z => -gradient U (-z.2.q) - γ • z.2.p)
        (fun z => wR z) := by
    intro r hr z₀ hQsub
    have hQmeas : MeasurableSet (GKEK.kineticCylinder r hr z₀) :=
      by
        have hqphase : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
          continuous_fst.comp
            (WithLp.homeomorphProd (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d)).continuous
        have hpphase : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
          continuous_snd.comp
            (WithLp.homeomorphProd (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d)).continuous
        have hqcoord : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) :=
          hqphase.comp continuous_snd
        have hpcoord : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) :=
          hpphase.comp continuous_snd
        have hqcont : Continuous (fun z : ℝ × GKEK.Phase d =>
            ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖) :=
          continuous_norm.comp ((hqcoord.sub continuous_const).sub
            ((continuous_fst.sub continuous_const).smul continuous_const))
        have hpcont : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.p-z₀.2.p‖) :=
          continuous_norm.comp (hpcoord.sub continuous_const)
        change MeasurableSet {z : ℝ × GKEK.Phase d | z₀.1-r^2 < z.1 ∧
          z.1 ≤ z₀.1 ∧ ‖z.2.q-z₀.2.q-(z.1-z₀.1) • z₀.2.p‖ < r^3 ∧
          ‖z.2.p-z₀.2.p‖ < r}
        rw [Set.ofPred_and]
        exact (isOpen_lt continuous_const continuous_fst).measurableSet.inter
          ((isClosed_le continuous_fst continuous_const).measurableSet.inter
            ((isOpen_lt hqcont continuous_const).measurableSet.inter
              (isOpen_lt hpcont continuous_const).measurableSet))
    have hcQ : GKEK.EssentiallyBoundedOn volume
        (GKEK.kineticCylinder r hr z₀) cR := by
      change MemLp cR ⊤ (volume.restrict (GKEK.kineticCylinder r hr z₀))
      apply memLp_top_of_bound (hcMeas.comp hRcont.measurable).aestronglyMeasurable k
      filter_upwards [ae_restrict_mem hQmeas] with z hz
      dsimp [cR, c]
      by_cases hzS : (R z).2 ∈ interior A.1 ∪ interior B.1
      · simp [Set.indicator_of_mem hzS, abs_of_nonneg hk.le]
      · rw [Set.indicator_of_notMem hzS]
        simp only [mul_zero]
        simpa using hk.le
    have hcQnonneg : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr z₀),
        0 ≤ cR z := by
      filter_upwards [ae_restrict_mem hQmeas] with z hz
      dsimp [cR, c]
      by_cases hzS : (R z).2 ∈ interior A.1 ∪ interior B.1
      · simpa [Set.indicator_of_mem hzS] using hk.le
      · simp [Set.indicator_of_notMem hzS]
    have hwQnonneg : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr z₀),
        0 ≤ wR z := by
      filter_upwards [ae_restrict_mem hQmeas] with z hz
      have hzpositive := hQsub hz
      exact sub_nonneg.mpr (habove (R z).1
        (lt_trans (by norm_num) hzpositive.1) (R z).2)
    have htruncPack := GKEK.Internal.Capacity.kinetic_soft_absorption_cylinder
      U γ ε hγ hε hUlip cR wR HR hwRcont
      (by
        change GKEK.KineticLocalWeakEquation (Ioi (0 : ℝ) ×ˢ Set.univ) γ ε
          (fun z => -gradient U (-z.2.q) - γ • z.2.p)
          (fun z => -c (R z) * w (R z)) (fun z => w (R z)) (fun z => H (R z))
        exact hReflected.1)
      r hr z₀ hQsub hcQ hcQnonneg hwQnonneg
    change (∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr z₀), 0 ≤ wR z) ∧ _
    refine ⟨hwQnonneg, ?_⟩
    simpa [GKEK.IsKineticCylinderUpperBoundSubsolution] using htruncPack
  have hphysical : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ →
      tsupport ψ ⊆ Ioi (1 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)) →
      (∀ z, 0 ≤ ψ z) →
      GKEK.OrdinaryParabolicTestPairing .forward
        (Ioi (1 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))) U γ ε w ψ ≤ 0 :=
    hsourceNonpos
  let wtime : ℝ → GKEK.Phase d → ℝ := fun t x => h.1 x - u t x
  have hwtimeMem : ∀ᶠ t in atTop,
      MemLp (wtime t) (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    let T : ℝ := t + 1
    have hT : 0 < T := by dsimp [T]; linarith
    have htT : t ∈ Icc (0 : ℝ) T := by
      dsimp [T]
      exact ⟨le_of_lt ht, by linarith⟩
    have huSlice := (hstrip T hT).slice_L2 t htT
    exact hmem.sub huSlice
  have hwtimeL2 : Tendsto
      (fun t => ∫ x, (wtime t x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0) := by
    have heq : (fun t => ∫ x, (wtime t x) ^ 2 ∂GKEK.gibbs U ε) =
        fun t => ∫ x, (u t x - h.1 x) ^ 2 ∂GKEK.gibbs U ε := by
      funext t
      apply integral_congr_ae
      filter_upwards [] with x
      dsimp [wtime]
      ring
    rw [heq]
    exact hL2
  have huniform : ∀ K : Set (GKEK.Phase d), IsCompact K → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ t in atTop, ∀ x ∈ K, |u t x - h.1 x| < δ := by
    intro K hK δ hδ
    have htransfer := GKEK.Internal.Cauchy.kineticUniformTransfer hd U γ ε 1
      hγ hε hUlip .forward w H K hK
      hcontOne (fun t x ht => sub_nonneg.mpr (habove t (by linarith) x)) hGradOne hBbound
      hphysical htrunc
    rcases htransfer with ⟨K', hK'compact, hKK', τ, C, hτ, hC, hpoint⟩
    have htail a (ha : 0 < a) : ∀ᶠ T in atTop,
        (⨆ t ∈ Ici (T - τ),
          eLpNorm (wtime t) 2 ((GKEK.gibbs U ε).restrict K')) < ⊤ ∧
        (⨆ t ∈ Ici (T - τ),
          eLpNorm (wtime t) 2 ((GKEK.gibbs U ε).restrict K')).toReal < a :=
      GKEK.Internal.Capacity.kinetic_soft_tail_lp_norm_small
        (GKEK.gibbs U ε) K' wtime hwtimeMem hwtimeL2 τ a ha
    have hsmall := htail (δ / C) (div_pos hδ hC)
    filter_upwards [eventually_gt_atTop (1 + τ), hsmall] with T hT hsmallT
    intro x hx
    have hpointwise := hpoint T hT hsmallT.1 x hx
    have hstrict : C *
        (⨆ t ∈ Ici (T - τ),
          eLpNorm (wtime t) 2 ((GKEK.gibbs U ε).restrict K')).toReal < δ := by
      calc
        _ < C * (δ / C) := mul_lt_mul_of_pos_left hsmallT.2 hC
        _ = δ := by field_simp
    have habs : |u T x - h.1 x| = h.1 x - u T x := by
      calc
        |u T x - h.1 x| = -(u T x - h.1 x) :=
          abs_of_nonpos (sub_nonpos.mpr (habove T (by linarith) x))
        _ = h.1 x - u T x := by ring
    rw [habs]
    calc
      h.1 x - u T x ≤ C *
          (⨆ t ∈ Ici (T - τ),
            eLpNorm (wtime t) 2 ((GKEK.gibbs U ε).restrict K')).toReal := hpointwise
      _ < δ := hstrict
  have htendsto (x : GKEK.Phase d) :
      Tendsto (fun t => u t x) atTop (𝓝 (h.1 x)) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hsingleton := huniform {x} isCompact_singleton δ hδ
    filter_upwards [hsingleton] with t ht
    have hxt := ht x (Set.mem_singleton x)
    simpa [Real.dist_eq, abs_sub_comm] using hxt
  have hsup (x : GKEK.Phase d) :
      h.1 x = ⨆ t : {t : ℝ // 0 < t}, u t.1 x := by
    apply le_antisymm
    · have hbdd : BddAbove (Set.range fun t : {t : ℝ // 0 < t} => u t.1 x) := by
        refine ⟨h.1 x, ?_⟩
        rintro y ⟨t, rfl⟩
        exact habove t.1 t.2 x
      have hupper (t : {t : ℝ // 0 < t}) : u t.1 x ≤
          ⨆ s : {s : ℝ // 0 < s}, u s.1 x := le_ciSup hbdd t
      have hevent : ∀ᶠ t in atTop, u t x ≤
          ⨆ s : {s : ℝ // 0 < s}, u s.1 x := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        exact hupper ⟨t, ht⟩
      by_contra hnot
      have hgap : (⨆ s : {s : ℝ // 0 < s}, u s.1 x) < h.1 x := lt_of_not_ge hnot
      let m : ℝ := (⨆ s : {s : ℝ // 0 < s}, u s.1 x) +
        (h.1 x - (⨆ s : {s : ℝ // 0 < s}, u s.1 x)) / 2
      have hm₁ : (⨆ s : {s : ℝ // 0 < s}, u s.1 x) < m := by
        have hhalfpos : 0 < (h.1 x - (⨆ s : {s : ℝ // 0 < s}, u s.1 x)) / 2 :=
          div_pos (sub_pos.mpr hgap) (by norm_num)
        dsimp [m]
        exact lt_add_of_pos_right _ hhalfpos
      have hm₂ : m < h.1 x := by
        have hdiff : 0 < h.1 x - (⨆ s : {s : ℝ // 0 < s}, u s.1 x) :=
          sub_pos.mpr hgap
        have hhalf :
            (h.1 x - (⨆ s : {s : ℝ // 0 < s}, u s.1 x)) / 2 <
              h.1 x - (⨆ s : {s : ℝ // 0 < s}, u s.1 x) := by
          rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
          nlinarith [hdiff]
        dsimp [m]
        calc
          (⨆ s : {s : ℝ // 0 < s}, u s.1 x) +
              (h.1 x - (⨆ s : {s : ℝ // 0 < s}, u s.1 x)) / 2 <
              (⨆ s : {s : ℝ // 0 < s}, u s.1 x) +
                (h.1 x - (⨆ s : {s : ℝ // 0 < s}, u s.1 x)) :=
            add_lt_add_right hhalf (⨆ s : {s : ℝ // 0 < s}, u s.1 x)
          _ = h.1 x := by ring
      have hlim := (htendsto x).eventually (isOpen_Ioi.mem_nhds hm₂)
      obtain ⟨t, ht⟩ := hlim.and hevent |>.exists
      exact not_lt_of_ge ht.2 (lt_trans hm₁ ht.1)
    · apply ciSup_le
      intro t
      exact habove t.1 t.2 x
  exact ⟨hG, hsup, htendsto, huniform⟩

end GKEK.Internal.Capacity

end
