/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticDivergenceFiniteWeight
public import GeometricKineticEK.Helper.Cauchy.LcEqIbp
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Subtracting the upper affine barrier
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Laplacian

set_option linter.style.haveILetI false

namespace GKEK.Internal.Cauchy

private theorem lionsSubtractBarrier_phaseGaussianIntegrable {d : ℕ} {b : ℝ}
    (hb : 0 < b) :
    Integrable (fun x : GKEK.Phase d => Real.exp (-b * ‖x‖ ^ 2)) := by
  apply Integrable.of_integral_ne_zero
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _).ne'

private theorem lionsSubtractBarrier_gibbsDensityIntegrable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hConf : QuadraticallyConfined U) :
    Integrable (GKEK.gibbsDensity U ε) := by
  rcases hConf with ⟨c, C, hc, hC, hboundU⟩
  let a : ℝ := min c (1 / 2)
  have ha : 0 < a := by
    dsimp [a]
    exact lt_min hc (by norm_num)
  have hhamLower (x : GKEK.Phase d) :
      a * ‖x‖ ^ 2 - C ≤ GKEK.ham U x := by
    have hnorm : ‖x‖ ^ 2 = ‖x.q‖ ^ 2 + ‖x.p‖ ^ 2 := by
      simpa [GKEK.Phase.q, GKEK.Phase.p] using
        (WithLp.prod_norm_sq_eq_of_L2 x)
    rw [hnorm]
    dsimp [GKEK.ham, a]
    nlinarith [hboundU x.q,
      mul_nonneg (sub_nonneg.mpr (min_le_left c (1 / 2))) (sq_nonneg ‖x.q‖),
      mul_nonneg (sub_nonneg.mpr (min_le_right c (1 / 2))) (sq_nonneg ‖x.p‖)]
  have hgaussian :
      Integrable (fun x : GKEK.Phase d => Real.exp (-(a / ε) * ‖x‖ ^ 2)) :=
    lionsSubtractBarrier_phaseGaussianIntegrable (div_pos ha hε)
  have hmajor : Integrable (fun x : GKEK.Phase d =>
      Real.exp (C / ε) * Real.exp (-(a / ε) * ‖x‖ ^ 2)) :=
    hgaussian.const_mul (Real.exp (C / ε))
  have hdensity : AEStronglyMeasurable (GKEK.gibbsDensity U ε) := by
    have hcont : Continuous (GKEK.gibbsDensity U ε) := by
      have hU : Continuous U := hLip.continuous
      have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
        change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
          (WithLp.ofLp x).1)
        fun_prop
      have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
        change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
          (WithLp.ofLp x).2)
        fun_prop
      have hham : Continuous (GKEK.ham U) := by
        unfold GKEK.ham
        fun_prop
      unfold GKEK.gibbsDensity
      exact Real.continuous_exp.comp (hham.neg.div_const ε)
    exact hcont.aestronglyMeasurable
  refine hmajor.mono' hdensity (ae_of_all _ fun x => ?_)
  change |Real.exp (-GKEK.ham U x / ε)| ≤ _
  rw [abs_of_nonneg (Real.exp_nonneg _)]
  have hquot := div_le_div_of_nonneg_right (hhamLower x) (le_of_lt hε)
  have hexp : -GKEK.ham U x / ε ≤ C / ε + (-(a / ε)) * ‖x‖ ^ 2 := by
    calc
      -GKEK.ham U x / ε = -(GKEK.ham U x / ε) := by ring
      _ ≤ -((a * ‖x‖ ^ 2 - C) / ε) := neg_le_neg hquot
      _ = C / ε + (-(a / ε)) * ‖x‖ ^ 2 := by ring
  calc
    Real.exp (-GKEK.ham U x / ε) ≤
        Real.exp (C / ε + (-(a / ε)) * ‖x‖ ^ 2) := Real.exp_le_exp.mpr hexp
    _ = Real.exp (C / ε) * Real.exp (-(a / ε) * ‖x‖ ^ 2) := by rw [Real.exp_add]

private theorem lionsSubtractBarrier_finiteStripMeasure {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) :
    IsFiniteMeasure ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
  letI instCauchySubtractBarrierTimeFiniteMeasure :
      IsFiniteMeasure (volume.restrict (Ioo 0 T)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top
  have hmassGeneric : GKEK.gibbsTotalMass U ε < ⊤ := by
    rw [show GKEK.gibbsTotalMass U ε =
      ∫⁻ x : GKEK.Phase d, ENNReal.ofReal (GKEK.gibbsDensity U ε x) by
        simp [GKEK.gibbsTotalMass, GKEK.gibbs, GKEK.gibbsDensity]]
    exact (lionsSubtractBarrier_gibbsDensityIntegrable U ε hε hLip hConf).lintegral_lt_top
  have hmass : GKEK.gibbsTotalMass U ε < ⊤ := by
    by_cases hd : 1 ≤ d
    · exact (kineticDivergenceFiniteWeight (d := d) hd U ε hε hLip hU0 hConf).1
    · exact hmassGeneric
  letI instCauchySubtractBarrierGibbsFiniteMeasure :
      IsFiniteMeasure (GKEK.gibbs U ε) := by
    refine ⟨?_⟩
    simpa [GKEK.gibbsTotalMass] using hmass
  exact inferInstance

private theorem lionsSubtractBarrier_gibbsFiniteMeasure {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) : IsFiniteMeasure (GKEK.gibbs U ε) := by
  have hmassGeneric : GKEK.gibbsTotalMass U ε < ⊤ := by
    rw [show GKEK.gibbsTotalMass U ε =
      ∫⁻ x : GKEK.Phase d, ENNReal.ofReal (GKEK.gibbsDensity U ε x) by
        simp [GKEK.gibbsTotalMass, GKEK.gibbs, GKEK.gibbsDensity]]
    exact (lionsSubtractBarrier_gibbsDensityIntegrable U ε hε hLip hConf).lintegral_lt_top
  have hmass : GKEK.gibbsTotalMass U ε < ⊤ := by
    by_cases hd : 1 ≤ d
    · exact (kineticDivergenceFiniteWeight (d := d) hd U ε hε hLip hU0 hConf).1
    · exact hmassGeneric
  refine ⟨?_⟩
  simpa [GKEK.gibbsTotalMass] using hmass

/-- Helper for the subtract barrier step in the proof of the energy and boundedness estimates for L²
weak solutions: the affine barrier belongs to the weighted strip `L²` space, using the finite Gibbs
mass input. -/
theorem lionsSubtractBarrierAffineMemLp {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T M S : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) :
    MemLp (fun z : ℝ × GKEK.Phase d => M + z.1 * S) (2 : ℝ≥0∞)
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
  letI instCauchySubtractBarrierFiniteStripMeasure :=
    lionsSubtractBarrier_finiteStripMeasure U ε T hε hLip hU0 hConf
  letI instCauchySubtractBarrierGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  have hcont : Continuous (fun z : ℝ × GKEK.Phase d => M + z.1 * S) := by
    fun_prop
  have hbound : ∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)),
      ‖M + z.1 * S‖ ≤ |M| + T * |S| := by
    have hmeas : MeasurableSet {z : ℝ × GKEK.Phase d |
        ‖M + z.1 * S‖ ≤ |M| + T * |S|} := by
      measurability
    rw [Measure.ae_prod_iff_ae_ae hmeas]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    filter_upwards with x
    have htabs : |t| ≤ T := by
      rw [abs_of_nonneg ht.1.le]
      exact ht.2.le
    calc
      ‖M + t * S‖ = |M + t * S| := Real.norm_eq_abs _
      _ ≤ |M| + |t * S| := abs_add_le _ _
      _ ≤ |M| + T * |S| := by
        gcongr
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right htabs (abs_nonneg S)
  exact MemLp.of_bound hcont.aestronglyMeasurable (|M| + T * |S|) hbound

private theorem lionsSubtractBarrier_ae_abs_le_toReal {α : Type*}
    [MeasurableSpace α] {μ : Measure α} (f : α → ℝ)
    (hf : MemLp f (⊤ : ℝ≥0∞) μ) :
    ∀ᵐ x ∂μ, |f x| ≤ (eLpNorm f ⊤ μ).toReal := by
  have htop : eLpNorm f ⊤ μ = eLpNormEssSup f μ :=
    eLpNorm_exponent_top hf.aestronglyMeasurable
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  have hreal := ENNReal.toReal_mono
    (ne_of_lt (by rw [← htop]; exact hf.eLpNorm_lt_top)) hx
  rw [← htop] at hreal
  simpa using hreal

private theorem lionsSubtractBarrier_constants_nonneg {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    (f : α → ℝ) (g : β → ℝ) :
    0 ≤ (eLpNorm f ⊤ μ).toReal ∧ 0 ≤ (eLpNorm g ⊤ ν).toReal := by
  constructor <;> exact ENNReal.toReal_nonneg

private theorem lionsSubtractBarrier_shifted_memLp {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T M S : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (u : ℝ → GKEK.Phase d → ℝ)
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u) :
    MemLp (fun z : ℝ × GKEK.Phase d => u z.1 z.2 - (M + z.1 * S))
      (2 : ℝ≥0∞) ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
  obtain ⟨G, hu, _hG, _hweak⟩ := hgraph
  have hbarrier := lionsSubtractBarrierAffineMemLp U ε T M S hε hLip hU0 hConf
  change MemLp (Function.uncurry u - (fun z : ℝ × GKEK.Phase d => M + z.1 * S))
    (2 : ℝ≥0∞) ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))
  exact hu.sub hbarrier

private theorem lionsSubtractBarrier_shift_local_memLp {d : ℕ}
    (T M S : ℝ) (u : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) u G) :
    GKEK.LocallyMemLpOn volume
      (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (fun z => u z - (M + z.1 * S)) := by
  intro K hK hKD
  have hfiniteK : IsFiniteMeasure (volume.restrict K) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top
  letI instCauchySubtractBarrierCompactLebesgueFinite := hfiniteK
  have huK := hweak.2.2.1 K hK hKD
  have hbarrierContinuous :
      Continuous (fun z : ℝ × GKEK.Phase d => M + z.1 * S) := by
    fun_prop
  have hboundK : ∀ᵐ z ∂(volume.restrict K),
      ‖M + z.1 * S‖ ≤ |M| + T * |S| := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    have ht : z.1 ∈ Ioo 0 T := (Set.mem_prod.mp (hKD hz)).1
    have htabs : |z.1| ≤ T := by
      rw [abs_of_nonneg ht.1.le]
      exact ht.2.le
    calc
      ‖M + z.1 * S‖ = |M + z.1 * S| := Real.norm_eq_abs _
      _ ≤ |M| + |z.1 * S| := abs_add_le _ _
      _ ≤ |M| + T * |S| := by
        gcongr
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right htabs (abs_nonneg S)
  have hbarrierK : MemLp (fun z : ℝ × GKEK.Phase d => M + z.1 * S)
      (2 : ℝ≥0∞) (volume.restrict K) :=
    MemLp.of_bound hbarrierContinuous.aestronglyMeasurable
      (|M| + T * |S|) hboundK
  exact huK.sub hbarrierK

private theorem lionsSubtractBarrier_locallyIntegrableOn {d : ℕ}
    (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    (f : ℝ × GKEK.Phase d → ℝ)
    (hf : GKEK.LocallyMemLpOn volume D f) : LocallyIntegrableOn f D volume := by
  rw [MeasureTheory.locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  letI instCauchySubtractBarrierFiniteRestrict : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKD).integrable (by norm_num)

private theorem lionsSubtractBarrier_integrable_of_compactSupport {d : ℕ}
    (D K : Set (ℝ × GKEK.Phase d)) (f : ℝ × GKEK.Phase d → ℝ)
    (hf : LocallyIntegrableOn f D volume) (hK : IsCompact K)
    (hKD : K ⊆ D) (hfs : tsupport f ⊆ K) : Integrable f volume := by
  have hOn : IntegrableOn f K volume := hf.integrableOn_compact_subset hKD hK
  have hInd := hOn.integrable_indicator hK.measurableSet
  have hEq : K.indicator f = f := by
    funext z
    by_cases hz : z ∈ K
    · simp [hz]
    · have hz0 : f z = 0 := by
        by_contra hne
        exact hz (hfs (subset_tsupport f
          (by simpa [Function.mem_support] using hne)))
      simp [hz, hz0]
  simpa [hEq] using hInd

private theorem lionsSubtractBarrier_gibbs_le_volume {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hU0 : ∀ q, 0 ≤ U q) : GKEK.gibbs U ε ≤ volume := by
  change volume.withDensity (fun x =>
    ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤ volume
  calc
    volume.withDensity (fun x =>
        ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤
        volume.withDensity (fun _ : GKEK.Phase d => (1 : ℝ≥0∞)) := by
      exact withDensity_mono (μ := (volume : Measure (GKEK.Phase d)))
        (f := fun x => ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)))
        (g := fun _ => 1) (ae_of_all _ fun x => by
          apply ENNReal.ofReal_le_one.mpr
          rw [Real.exp_le_one_iff]
          have hham : 0 ≤ GKEK.ham U x := by
            dsimp [GKEK.ham]
            exact add_nonneg (hU0 x.q) (div_nonneg (sq_nonneg ‖x.p‖) (by norm_num))
          have hquot : 0 ≤ GKEK.ham U x / ε := div_nonneg hham (le_of_lt hε)
          have hneg : -GKEK.ham U x / ε = -(GKEK.ham U x / ε) := by ring
          rw [hneg]
          linarith)
    _ = volume := by
      change volume.withDensity (1 : GKEK.Phase d → ℝ≥0∞) = volume
      exact withDensity_one

private theorem lionsSubtractBarrier_stripLebesgueEq {d : ℕ} (T : ℝ) :
    (volume.restrict (Ioo 0 T)).prod (volume : Measure (GKEK.Phase d)) =
      volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
  rw [Measure.restrict_prod_eq_prod_univ, Measure.volume_eq_prod]

private theorem lionsSubtractBarrier_sourceMemLp {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T M S : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u) :
    MemLp (fun y : ℝ × GKEK.Phase d =>
      (g y - S - κ y.2 * (M + y.1 * S)) -
        κ y.2 * (u y.1 y.2 - (M + y.1 * S))) (2 : ℝ≥0∞)
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
  let ν : Measure (ℝ × GKEK.Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (volume : Measure (GKEK.Phase d))
  let μ : Measure (ℝ × GKEK.Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  let D : Set (ℝ × GKEK.Phase d) := Ioo 0 T ×ˢ Set.univ
  have hνD : ν = volume.restrict D := by
    dsimp [ν, D]
    exact lionsSubtractBarrier_stripLebesgueEq T
  have hGibbsLe : GKEK.gibbs U ε ≤ volume :=
    lionsSubtractBarrier_gibbs_le_volume U ε hε hU0
  have hμν : μ ≤ ν := by
    dsimp [μ, ν]
    exact Measure.prod_mono le_rfl hGibbsLe
  have hshift : MemLp
      (fun z : ℝ × GKEK.Phase d => u z.1 z.2 - (M + z.1 * S))
      (2 : ℝ≥0∞) μ :=
    lionsSubtractBarrier_shifted_memLp U ε T M S hε hLip hU0 hConf u hgraph
  have htimeFinite : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top
  letI instCauchySubtractBarrierSourceTimeFinite :
      IsFiniteMeasure (volume.restrict (Ioo 0 T)) := htimeFinite
  letI instCauchySubtractBarrierSourceVolumeSFinite :
      SFinite (volume : Measure (GKEK.Phase d)) := by infer_instance
  letI instCauchySubtractBarrierSourceWeightedFinite : IsFiniteMeasure μ :=
    lionsSubtractBarrier_finiteStripMeasure U ε T hε hLip hU0 hConf
  have hdata' : GKEK.EssentiallyBoundedOn volume
      (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) g := hdata.2.1
  have hgν : MemLp g (⊤ : ℝ≥0∞) ν := by
    rw [hνD]
    simpa [GKEK.EssentiallyBoundedOn] using hdata'
  have hgμ : MemLp g (⊤ : ℝ≥0∞) μ := hgν.mono_measure hμν
  have hκvol : MemLp κ (⊤ : ℝ≥0∞) (volume : Measure (GKEK.Phase d)) := by
    simpa [GKEK.EssentiallyBoundedOn] using hdata.2.2.1
  have hκν : MemLp (fun z : ℝ × GKEK.Phase d => κ z.2)
      (⊤ : ℝ≥0∞) ν := hκvol.comp_snd (volume.restrict (Ioo 0 T))
  have hκμ : MemLp (fun z : ℝ × GKEK.Phase d => κ z.2)
      (⊤ : ℝ≥0∞) μ := hκν.mono_measure hμν
  have hconst : MemLp (fun _ : ℝ × GKEK.Phase d => S)
      (2 : ℝ≥0∞) μ := by
    exact memLp_const S
  have hg2 : MemLp (fun z : ℝ × GKEK.Phase d => g z - S)
      (2 : ℝ≥0∞) μ := by
    exact (hgμ.mono_exponent (by norm_num)).sub hconst
  have hbarrier : MemLp (fun z : ℝ × GKEK.Phase d => M + z.1 * S)
      (2 : ℝ≥0∞) μ :=
    lionsSubtractBarrierAffineMemLp U ε T M S hε hLip hU0 hConf
  have hκbarrier : MemLp (fun z : ℝ × GKEK.Phase d =>
      κ z.2 * (M + z.1 * S)) (2 : ℝ≥0∞) μ := hκμ.mul hbarrier
  have hκshift : MemLp (fun z : ℝ × GKEK.Phase d =>
      κ z.2 * (u z.1 z.2 - (M + z.1 * S))) (2 : ℝ≥0∞) μ := hκμ.mul hshift
  have hsource : MemLp (fun z : ℝ × GKEK.Phase d =>
      (g z - S - κ z.2 * (M + z.1 * S)) -
        κ z.2 * (u z.1 z.2 - (M + z.1 * S))) (2 : ℝ≥0∞) μ := by
    exact ((hg2.sub hκbarrier).sub hκshift)
  simpa [μ] using hsource

private theorem lionsSubtractBarrier_initial_nonpos {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (_hε : 0 < ε) (T : ℝ)
    (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ)
    (hdata : GKEK.IsBoundedKineticCauchyData T f g κ) :
    ∀ᵐ x ∂GKEK.gibbs U ε, f x - (eLpNorm f ⊤ volume).toReal ≤ 0 := by
  have hf : MemLp f (⊤ : ℝ≥0∞) (volume : Measure (GKEK.Phase d)) := by
    simpa [GKEK.EssentiallyBoundedOn] using hdata.1
  have hbound := lionsSubtractBarrier_ae_abs_le_toReal f hf
  have hAC : GKEK.gibbs U ε ≪ (volume : Measure (GKEK.Phase d)) := by
    change (volume.withDensity _) ≪ volume
    exact withDensity_absolutelyContinuous _ _
  have hbound' : ∀ᵐ x ∂GKEK.gibbs U ε,
      |f x| ≤ (eLpNorm f ⊤ volume).toReal := by
    apply hAC hbound
  filter_upwards [hbound'] with x hx
  have hle := le_trans (le_abs_self (f x)) hx
  linarith

private theorem lionsSubtractBarrier_parent_nonpos {d : ℕ}
    (T : ℝ) (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ)
    (hdata : GKEK.IsBoundedKineticCauchyData T f g κ) :
    ∀ᵐ y ∂(volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))),
      g y - (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal -
      κ y.2 * ((eLpNorm f ⊤ volume).toReal +
          y.1 * (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal) ≤ 0 := by
  have hg : MemLp g (⊤ : ℝ≥0∞)
      (volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))) := by
    simpa [GKEK.EssentiallyBoundedOn] using hdata.2.1
  have hκnonneg : ∀ᵐ x ∂volume, 0 ≤ κ x := hdata.2.2.2
  have hM : 0 ≤ (eLpNorm f ⊤ volume).toReal :=
    ENNReal.toReal_nonneg
  have hS : 0 ≤ (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal :=
    ENNReal.toReal_nonneg
  let a : ℝ × GKEK.Phase d → ℝ := fun y =>
    (eLpNorm f ⊤ volume).toReal +
      y.1 * (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal
  let B : Set (GKEK.Phase d) := {x | κ x < 0}
  let N : Set (GKEK.Phase d) := toMeasurable volume B
  let ν : Measure (ℝ × GKEK.Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (volume : Measure (GKEK.Phase d))
  have hBnull : volume B = 0 := by
    have hbad := ae_iff.mp hκnonneg
    simpa [B, not_le] using hbad
  have hNnull : volume N = 0 := by
    dsimp [N]
    rw [measure_toMeasurable, hBnull]
  have hNout : ∀ᵐ x ∂(volume : Measure (GKEK.Phase d)), x ∉ N :=
    (measure_eq_zero_iff_ae_notMem).mp hNnull
  letI instCauchySubtractBarrierParentTimeSFinite :
      SFinite (volume.restrict (Ioo 0 T)) := by infer_instance
  letI instCauchySubtractBarrierParentPhaseSFinite :
      SFinite (volume : Measure (GKEK.Phase d)) := by infer_instance
  have hNprod : ∀ᵐ y ∂ν, y.2 ∉ N := by
    have hrect : ∀ᵐ y ∂ν, y ∈ (Set.univ ×ˢ Nᶜ) := by
      rw [Measure.ae_prod_mem_iff_ae_ae_mem
        (MeasurableSet.univ.prod (measurableSet_toMeasurable volume B).compl)]
      filter_upwards [] with t
      filter_upwards [hNout] with x hx
      exact ⟨Set.mem_univ _, hx⟩
    filter_upwards [hrect] with y hy
    exact hy.2
  have hνeq := lionsSubtractBarrier_stripLebesgueEq (d := d) T
  have htimeSet : ∀ᵐ y ∂ν,
      y ∈ (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem
      (measurableSet_Ioo.prod (MeasurableSet.univ : MeasurableSet (Set.univ : Set (GKEK.Phase d))))]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    filter_upwards [] with x
    exact ⟨ht, Set.mem_univ _⟩
  have htime : ∀ᵐ y ∂ν, y.1 ∈ Ioo (0 : ℝ) T := by
    filter_upwards [htimeSet] with y hy
    exact hy.1
  have hκnn : ∀ᵐ y ∂ν, 0 ≤ κ y.2 := by
    filter_upwards [hNprod] with y hy
    by_contra hn
    have hbad : y.2 ∈ B := by simpa [B, not_le] using hn
    exact hy (subset_toMeasurable volume B hbad)
  have hκa : ∀ᵐ y ∂ν, 0 ≤ κ y.2 * a y := by
    filter_upwards [hκnn, htime] with y hκ ht
    have ha : 0 ≤ a y := by
      dsimp [a]
      exact add_nonneg hM (mul_nonneg (le_of_lt ht.1) hS)
    exact mul_nonneg hκ ha
  have hbound := lionsSubtractBarrier_ae_abs_le_toReal g hg
  have hbound' : ∀ᵐ y ∂ν, |g y| ≤
      (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal := by
    rw [← hνeq] at hbound
    simpa [ν] using hbound
  have hgs : ∀ᵐ y ∂ν, g y ≤ (eLpNorm g ⊤ ν).toReal := by
    filter_upwards [hbound'] with y hy
    exact (le_abs_self _).trans hy
  have hfinal : ∀ᵐ y ∂ν, g y - (eLpNorm g ⊤ ν).toReal - κ y.2 * a y ≤ 0 := by
    filter_upwards [hgs, hκa] with y hg' hka
    linarith
  have hfinal' : ∀ᵐ y ∂(volume.restrict (Ioo 0 T ×ˢ
      (Set.univ : Set (GKEK.Phase d)))),
        g y - (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal -
          κ y.2 * a y ≤ 0 := by
    rw [← hνeq]
    simpa [ν] using hfinal
  simpa only [a] using hfinal'

private theorem lionsSubtractBarrier_partialContDiff {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d) :
    ContDiff ℝ ∞ (fun z => GKEK.spacetimeMomentumPartial ψ i z) := by
  let F : (ℝ × GKEK.Phase d) → GKEK.Pos d → ℝ := fun z p =>
    ψ (z.1, GKEK.Phase.mk z.2.q p)
  have hq : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp z.2).1)
    exact WithLp.contDiff_ofLp.fst.comp (by fun_prop)
  have hq' : ContDiff ℝ ∞
      (fun z : (ℝ × GKEK.Phase d) × GKEK.Pos d => z.1.2.q) := hq.comp (by fun_prop)
  have hpair : ContDiff ℝ ∞
      (fun z : (ℝ × GKEK.Phase d) × GKEK.Pos d => (z.1.2.q, z.2)) :=
    hq'.prodMk (by fun_prop)
  have hphase : ContDiff ℝ ∞
      (fun z : (ℝ × GKEK.Phase d) × GKEK.Pos d => GKEK.Phase.mk z.1.2.q z.2) := by
    change ContDiff ℝ ∞
      (fun z : (ℝ × GKEK.Phase d) × GKEK.Pos d => WithLp.toLp 2 (z.1.2.q, z.2))
    exact WithLp.contDiff_toLp.comp hpair
  have hmap : ContDiff ℝ ∞
      (fun z : (ℝ × GKEK.Phase d) × GKEK.Pos d => (z.1.1, GKEK.Phase.mk z.1.2.q z.2)) :=
    (contDiff_fst.comp contDiff_fst).prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry F) := hψ.comp hmap
  have hp : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp z.2).2)
    exact WithLp.contDiff_ofLp.snd.comp (by fun_prop)
  have hk : ContDiff ℝ ∞
      (fun _ : ℝ × GKEK.Phase d => EuclideanSpace.single i (1 : ℝ)) := contDiff_const
  have hpartial := hjoint.fderiv_apply hp hk (by simp)
  simpa [GKEK.spacetimeMomentumPartial, F] using hpartial

private theorem lionsSubtractBarrier_partialZeroOutside {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d)
    (hz : z ∉ tsupport ψ) : GKEK.spacetimeMomentumPartial ψ i z = 0 := by
  let slice : GKEK.Pos d → ℝ := fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)
  have hpair : ContDiff ℝ ∞ (fun p : GKEK.Pos d => (z.2.q, p)) :=
    contDiff_const.prodMk contDiff_id
  have hphase : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp hpair
  have hmap : Continuous (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) :=
    continuous_const.prodMk hphase.continuous
  have hslice : z.2.p ∉ tsupport slice := by
    intro hp
    have hpull : z.2.p ∈
        (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) ⁻¹' tsupport ψ :=
      tsupport_comp_subset_preimage ψ hmap hp
    have hmk : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
      apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
      apply Prod.ext
      · simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.equiv_apply]
      · simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.equiv_apply]
    exact hz (by simpa [hmk] using hpull)
  change fderiv ℝ slice z.2.p (EuclideanSpace.single i 1) = 0
  rw [fderiv_of_notMem_tsupport ℝ hslice]
  simp

private theorem lionsSubtractBarrier_partialTsupport {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (i : Fin d) :
    tsupport (fun z => GKEK.spacetimeMomentumPartial ψ i z) ⊆ tsupport ψ := by
  change closure (Function.support fun z => GKEK.spacetimeMomentumPartial ψ i z) ⊆ _
  apply closure_minimal
  · intro z hz
    by_contra hzψ
    have hzero := lionsSubtractBarrier_partialZeroOutside ψ z i hzψ
    have hne : GKEK.spacetimeMomentumPartial ψ i z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne hzero
  · exact isClosed_tsupport (f := ψ)

private def lionsSubtractBarrier_positionPartial {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (i : Fin d) (z : ℝ × GKEK.Phase d) : ℝ :=
  fderiv ℝ (fun q : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk q z.2.p))
    z.2.q (EuclideanSpace.single i 1)

private theorem lionsSubtractBarrier_positionPartialContDiff {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d) :
    ContDiff ℝ ∞ (lionsSubtractBarrier_positionPartial ψ i) := by
  let F : (ℝ × GKEK.Phase d) → GKEK.Pos d → ℝ := fun z q =>
    ψ (z.1, GKEK.Phase.mk q z.2.p)
  have hp : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp z.2).2)
    exact WithLp.contDiff_ofLp.snd.comp (by fun_prop)
  have hleft : ContDiff ℝ ∞
      (fun w : (ℝ × GKEK.Phase d) × GKEK.Pos d => w.2) := by fun_prop
  have hright : ContDiff ℝ ∞
      (fun w : (ℝ × GKEK.Phase d) × GKEK.Pos d => w.1.2.p) := hp.comp (by fun_prop)
  have hpair : ContDiff ℝ ∞
      (fun w : (ℝ × GKEK.Phase d) × GKEK.Pos d => (w.2, w.1.2.p)) :=
    hleft.prodMk hright
  have hphase : ContDiff ℝ ∞
      (fun w : (ℝ × GKEK.Phase d) × GKEK.Pos d => GKEK.Phase.mk w.2 w.1.2.p) := by
    change ContDiff ℝ ∞ (fun w : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
      WithLp.toLp 2 (w.2, w.1.2.p))
    exact WithLp.contDiff_toLp.comp hpair
  have htime : ContDiff ℝ ∞
      (fun w : (ℝ × GKEK.Phase d) × GKEK.Pos d => w.1.1) := by fun_prop
  have hmap : ContDiff ℝ ∞
      (fun w : (ℝ × GKEK.Phase d) × GKEK.Pos d => (w.1.1, GKEK.Phase.mk w.2 w.1.2.p)) :=
    htime.prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry F) := hψ.comp hmap
  have hq : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp z.2).1)
    exact WithLp.contDiff_ofLp.fst.comp (by fun_prop)
  have hpartial : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      fderiv ℝ (F z) z.2.q (EuclideanSpace.single i 1)) :=
    hjoint.fderiv_apply hq contDiff_const (by simp)
  change ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
    fderiv ℝ (fun q : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk q z.2.p))
      z.2.q (EuclideanSpace.single i 1))
  exact hpartial

private theorem lionsSubtractBarrier_positionPartialZeroOutside {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d)
    (hz : z ∉ tsupport ψ) : lionsSubtractBarrier_positionPartial ψ i z = 0 := by
  let f : GKEK.Pos d → ℝ := fun q => ψ (z.1, GKEK.Phase.mk q z.2.p)
  have hcont : Continuous (fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p)) := by
    have hphase : ContDiff ℝ ∞ (fun q : GKEK.Pos d => GKEK.Phase.mk q z.2.p) := by
      change ContDiff ℝ ∞ (fun q => WithLp.toLp 2 (q, z.2.p))
      exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
    exact continuous_const.prodMk hphase.continuous
  have hslice : z.2.q ∉ tsupport f := by
    intro hq
    have hpull : z.2.q ∈ (fun q : GKEK.Pos d =>
        (z.1, GKEK.Phase.mk q z.2.p)) ⁻¹' tsupport ψ :=
      tsupport_comp_subset_preimage ψ hcont hq
    have hmk : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
      apply WithLp.ofLp_injective
      rfl
    exact hz (by simpa [f, hmk] using hpull)
  change fderiv ℝ f z.2.q (EuclideanSpace.single i 1) = 0
  rw [fderiv_of_notMem_tsupport ℝ hslice]
  simp

private theorem lionsSubtractBarrier_positionPartialTsupport {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (i : Fin d) :
    tsupport (lionsSubtractBarrier_positionPartial ψ i) ⊆ tsupport ψ := by
  change closure (Function.support (lionsSubtractBarrier_positionPartial ψ i)) ⊆ tsupport ψ
  apply closure_minimal _ (isClosed_tsupport (f := ψ))
  intro z hz
  by_contra hnot
  have hzero := lionsSubtractBarrier_positionPartialZeroOutside ψ z i hnot
  have hne : lionsSubtractBarrier_positionPartial ψ i z ≠ 0 := by
    simpa [Function.mem_support] using hz
  exact hne hzero

private theorem lionsSubtractBarrier_gradientCoord {d : ℕ} (f : GKEK.Pos d → ℝ)
    (x : GKEK.Pos d) (i : Fin d) :
    fderiv ℝ f x (EuclideanSpace.single i 1) = gradient f x i := by
  calc
    fderiv ℝ f x (EuclideanSpace.single i 1) =
        inner ℝ (gradient f x) (EuclideanSpace.single i 1) :=
      (inner_gradient_left (f := f) (x := x)
        (y := EuclideanSpace.single i (1 : ℝ))).symm
    _ = gradient f x i := by
      rw [EuclideanSpace.inner_single_right]
      simp

private theorem lionsSubtractBarrier_gradPSmooth {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (GKEK.gradP ψ) := by
  apply (contDiff_piLp (2 : ℝ≥0∞)).2
  intro i
  have heq : (fun z : ℝ × GKEK.Phase d => GKEK.spacetimeMomentumPartial ψ i z) =
      fun z => GKEK.gradP ψ z i := by
    funext z
    exact lionsSubtractBarrier_gradientCoord
      (fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p i
  rw [← heq]
  exact lionsSubtractBarrier_partialContDiff ψ hψ i

private theorem lionsSubtractBarrier_gradQSmooth {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (GKEK.gradQ ψ) := by
  apply (contDiff_piLp (2 : ℝ≥0∞)).2
  intro i
  have heq : (fun z : ℝ × GKEK.Phase d => lionsSubtractBarrier_positionPartial ψ i z) =
      fun z => GKEK.gradQ ψ z i := by
    funext z
    exact lionsSubtractBarrier_gradientCoord
      (fun q => ψ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q i
  rw [← heq]
  exact lionsSubtractBarrier_positionPartialContDiff ψ hψ i

private theorem lionsSubtractBarrier_gradPZeroOutside {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (hz : z ∉ tsupport ψ) :
    GKEK.gradP ψ z = 0 := by
  ext i
  have heq : GKEK.spacetimeMomentumPartial ψ i z = GKEK.gradP ψ z i :=
    lionsSubtractBarrier_gradientCoord
      (fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p i
  rw [← heq]
  exact lionsSubtractBarrier_partialZeroOutside ψ z i hz

private theorem lionsSubtractBarrier_gradQZeroOutside {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (hz : z ∉ tsupport ψ) :
    GKEK.gradQ ψ z = 0 := by
  ext i
  have heq : lionsSubtractBarrier_positionPartial ψ i z = GKEK.gradQ ψ z i :=
    lionsSubtractBarrier_gradientCoord
      (fun q => ψ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q i
  rw [← heq]
  exact lionsSubtractBarrier_positionPartialZeroOutside ψ z i hz

private theorem lionsSubtractBarrier_gradPSupport {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) :
    tsupport (GKEK.gradP ψ) ⊆ tsupport ψ := by
  change closure (Function.support (GKEK.gradP ψ)) ⊆ tsupport ψ
  apply closure_minimal _ (isClosed_tsupport (f := ψ))
  intro z hz
  by_contra hnot
  have hzero := lionsSubtractBarrier_gradPZeroOutside ψ z hnot
  have hne : GKEK.gradP ψ z ≠ 0 := by simpa [Function.mem_support] using hz
  exact hne hzero

private theorem lionsSubtractBarrier_gradQSupport {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) :
    tsupport (GKEK.gradQ ψ) ⊆ tsupport ψ := by
  change closure (Function.support (GKEK.gradQ ψ)) ⊆ tsupport ψ
  apply closure_minimal _ (isClosed_tsupport (f := ψ))
  intro z hz
  by_contra hnot
  have hzero := lionsSubtractBarrier_gradQZeroOutside ψ z hnot
  have hne : GKEK.gradQ ψ z ≠ 0 := by simpa [Function.mem_support] using hz
  exact hne hzero

private theorem lionsSubtractBarrier_phaseQLipschitz {d : ℕ} :
    LipschitzWith 1 (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change ‖(WithLp.ofLp x).1 - (WithLp.ofLp y).1‖ ≤ 1 * ‖x - y‖
  rw [one_mul, ← WithLp.ofLp_sub (p := (2 : ℝ≥0∞))]
  exact WithLp.norm_fst_le (p := (2 : ℝ≥0∞))
    (α := GKEK.Pos d) (β := GKEK.Pos d) (x - y)

private theorem lionsSubtractBarrier_gradientNormBoundOnCompact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U)
    {K : Set (GKEK.Phase d)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖gradient U x.q‖ ≤ C := by
  let Q : Set (GKEK.Pos d) := GKEK.Phase.q '' K
  have hQcompact : IsCompact Q :=
    hK.image (LipschitzWith.continuous (lionsSubtractBarrier_phaseQLipschitz (d := d)))
  obtain ⟨δ, hδ, _⟩ := hQcompact.exists_cthickening_subset_open isOpen_univ
    (by intro q hq; trivial)
  let Qext : Set (GKEK.Pos d) := Metric.cthickening δ Q
  have hQextCompact : IsCompact Qext := hQcompact.cthickening
  obtain ⟨C, hUlip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    hQextCompact (hLip.locallyLipschitzOn (s := Qext))
  refine ⟨C, C.2, ?_⟩
  intro x hx
  have hqx : x.q ∈ Q := ⟨x, hx, rfl⟩
  have hqInterior : x.q ∈ interior Qext := by
    apply Metric.thickening_subset_interior_cthickening
    exact Metric.mem_thickening_iff.mpr ⟨x.q, hqx, by simpa using hδ⟩
  have hUlipInterior : LipschitzOnWith C U (interior Qext) := hUlip.mono interior_subset
  have hderiv := norm_fderiv_le_of_lipschitzOn ℝ
    (isOpen_interior.mem_nhds hqInterior) hUlipInterior
  calc
    ‖gradient U x.q‖ = ‖fderiv ℝ U x.q‖ := by
      rw [gradient]
      exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.norm_map _
    _ ≤ C := hderiv

private theorem lionsSubtractBarrier_normBoundOnCompact {α β : Type*}
    [TopologicalSpace α] [T2Space α] [NormedAddCommGroup β] [NormedSpace ℝ β]
    {K : Set α} (hK : IsCompact K) (f : α → β) (hf : Continuous f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨R, hR⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : β)).mp (hK.image hf).isBounded
  refine ⟨max R 0, le_max_right _ 0, ?_⟩
  intro x hx
  have hxf : f x ∈ Metric.closedBall (0 : β) R := hR ⟨x, hx, rfl⟩
  have hdist : dist (f x) 0 ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hxf
  simpa [dist_zero_right] using le_trans hdist (le_max_left R 0)

private theorem lionsSubtractBarrier_measurableGradient {d : ℕ} (U : GKEK.Pos d → ℝ) :
    Measurable (fun x : GKEK.Phase d => gradient U x.q) := by
  change Measurable (fun x : GKEK.Phase d =>
    (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm (fderiv ℝ U x.q))
  exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.continuous.measurable.comp
    ((measurable_fderiv ℝ U).comp
      (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).measurable)

private theorem lionsSubtractBarrier_lapPSum {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (z : ℝ × GKEK.Phase d) :
    GKEK.lapP ψ z = ∑ i : Fin d,
      GKEK.spacetimeMomentumPartial
        (fun y => GKEK.spacetimeMomentumPartial ψ i y) i z := by
  let f : GKEK.Pos d → ℝ := fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)
  have hmap : ContDiff ℝ ∞ (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) := by
    have hphase : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
      change ContDiff ℝ ∞ (fun p : GKEK.Pos d => WithLp.toLp 2 (z.2.q, p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
    exact contDiff_const.prodMk hphase
  have hf : ContDiff ℝ ∞ f := hψ.comp hmap
  have hsum : Δ f z.2.p = ∑ i : Fin d,
      fderiv ℝ (fun p : GKEK.Pos d => fderiv ℝ f p (EuclideanSpace.single i 1))
        z.2.p (EuclideanSpace.single i 1) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
      (EuclideanSpace.basisFun (Fin d) ℝ)]
    simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
    apply Finset.sum_congr rfl
    intro i hi
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) z.2.p :=
      (contDiff_infty_iff_fderiv.mp hf).2.differentiable (by simp) z.2.p
    rw [fderiv_clm_apply hfd (differentiableAt_const _)]
    simp
  have hpartial (i : Fin d) :
      GKEK.spacetimeMomentumPartial
          (fun y => GKEK.spacetimeMomentumPartial ψ i y) i z =
        fderiv ℝ (fun p : GKEK.Pos d => fderiv ℝ f p (EuclideanSpace.single i 1))
          z.2.p (EuclideanSpace.single i 1) := by
    unfold GKEK.spacetimeMomentumPartial
    change fderiv ℝ
        (fun p : GKEK.Pos d => fderiv ℝ f p (EuclideanSpace.single i 1))
        z.2.p (EuclideanSpace.single i 1) = _
    rfl
  unfold GKEK.lapP
  change Δ f z.2.p = _
  rw [hsum]
  apply Finset.sum_congr rfl
  intro i hi
  exact (hpartial i).symm

private theorem lionsSubtractBarrier_lapPSmooth {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (GKEK.lapP ψ) := by
  have hsum : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      ∑ i : Fin d, GKEK.spacetimeMomentumPartial
        (fun y => GKEK.spacetimeMomentumPartial ψ i y) i z) := by
    simpa using (ContDiff.sum (s := Finset.univ) fun i hi =>
      lionsSubtractBarrier_partialContDiff
        (fun y => GKEK.spacetimeMomentumPartial ψ i y)
        (lionsSubtractBarrier_partialContDiff ψ hψ i) i)
  rw [show GKEK.lapP ψ = fun z =>
      ∑ i : Fin d, GKEK.spacetimeMomentumPartial
        (fun y => GKEK.spacetimeMomentumPartial ψ i y) i z from by
        funext z
        exact lionsSubtractBarrier_lapPSum ψ hψ z]
  exact hsum

private theorem lionsSubtractBarrier_lapPZeroOutside {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (z : ℝ × GKEK.Phase d) (hz : z ∉ tsupport ψ) : GKEK.lapP ψ z = 0 := by
  rw [lionsSubtractBarrier_lapPSum ψ hψ z]
  apply Finset.sum_eq_zero
  intro i hi
  apply lionsSubtractBarrier_partialZeroOutside
  intro hm
  exact hz ((lionsSubtractBarrier_partialTsupport ψ i) hm)

private theorem lionsSubtractBarrier_lapPTsupport {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    tsupport (GKEK.lapP ψ) ⊆ tsupport ψ := by
  change closure (Function.support (GKEK.lapP ψ)) ⊆ tsupport ψ
  apply closure_minimal _ (isClosed_tsupport (f := ψ))
  intro z hz
  by_contra hnot
  have hzero := lionsSubtractBarrier_lapPZeroOutside ψ hψ z hnot
  have hne : GKEK.lapP ψ z ≠ 0 := by simpa [Function.mem_support] using hz
  exact hne hzero

private theorem lionsSubtractBarrier_phaseSliceTest {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (t : ℝ) : GKEK.IsPhaseTest (fun x => ψ (t, x)) := by
  refine ⟨hψ.1.comp (by fun_prop), ?_⟩
  change IsCompact (tsupport (fun x : GKEK.Phase d => ψ (t, x)))
  have hKx : IsCompact (Prod.snd '' tsupport ψ) := hψ.2.image continuous_snd
  have hsupport : tsupport (fun x : GKEK.Phase d => ψ (t, x)) ⊆
      Prod.snd '' tsupport ψ := by
    intro x hx
    have hpull : x ∈ (fun x : GKEK.Phase d => (t, x)) ⁻¹' tsupport ψ :=
      tsupport_comp_subset_preimage ψ (by fun_prop) hx
    exact ⟨(t, x), hpull, rfl⟩
  exact hKx.of_isClosed_subset
    (isClosed_tsupport (f := fun x : GKEK.Phase d => ψ (t, x))) hsupport

private theorem lionsSubtractBarrier_timePartialContDiff {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (GKEK.dT ψ) := by
  let f : (ℝ × GKEK.Phase d) → ℝ → ℝ := fun z t => ψ (t, z.2)
  have hslice : ContDiff ℝ ∞ (Function.uncurry f) := by
    apply hψ.comp
    exact contDiff_snd.prodMk (by fun_prop)
  have htime : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      fderiv ℝ (f z) z.1 (1 : ℝ)) :=
    hslice.fderiv_apply (by fun_prop) contDiff_const (by simp)
  have heq : GKEK.dT ψ = fun z => fderiv ℝ (f z) z.1 (1 : ℝ) := by
    funext z
    change deriv (f z) z.1 = fderiv ℝ (f z) z.1 (1 : ℝ)
    exact (fderiv_apply_one_eq_deriv (f := f z) (x := z.1)).symm
  rw [heq]
  exact htime

private theorem lionsSubtractBarrier_timePartialZeroOutside {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport ψ) : GKEK.dT ψ z = 0 := by
  let f : ℝ → ℝ := fun t => ψ (t, z.2)
  have hline : Continuous (fun t : ℝ => (t, z.2)) := continuous_id.prodMk continuous_const
  have hslice : z.1 ∉ tsupport f := by
    intro ht
    have hpull := tsupport_comp_subset_preimage (f := fun t : ℝ => (t, z.2)) ψ hline ht
    exact hz (by simpa [f] using hpull)
  change deriv f z.1 = 0
  exact deriv_of_notMem_tsupport hslice

private theorem lionsSubtractBarrier_timePartialTsupport {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) :
    tsupport (GKEK.dT ψ) ⊆ tsupport ψ := by
  change closure (Function.support (GKEK.dT ψ)) ⊆ tsupport ψ
  apply closure_minimal _ (isClosed_tsupport (f := ψ))
  intro z hz
  by_contra hnot
  have hzero := lionsSubtractBarrier_timePartialZeroOutside ψ z hnot
  have hne : GKEK.dT ψ z ≠ 0 := by simpa [Function.mem_support] using hz
  exact hne hzero

private theorem lionsSubtractBarrier_scalarTimeIBP {d : ℕ}
    (T M S : ℝ) (hT : 0 < T) (ψ : ℝ × GKEK.Phase d → ℝ)
    (hψ : GKEK.IsFiniteStripCauchyTest T ψ) (x : GKEK.Phase d) :
    ∫ t in Ioo 0 T, (M + t * S) * (-GKEK.dT ψ (t, x)) ∂volume =
      ∫ t in Ioo 0 T, S * ψ (t, x) ∂volume + M * ψ (0, x) := by
  let slice : ℝ → ℝ := fun t => ψ (t, x)
  let barrier : ℝ → ℝ := fun t => M + t * S
  let P : ℝ → ℝ := fun t => barrier t * slice t
  have hline : ContDiff ℝ ∞ (fun t : ℝ => (t, x)) := by fun_prop
  have hslice : ContDiff ℝ ∞ slice := hψ.1.1.comp hline
  have hP : ContDiff ℝ ∞ P := by
    dsimp [P, barrier, slice]
    exact (contDiff_const.add (contDiff_id.mul contDiff_const)).mul hslice
  have hderiv (t : ℝ) :
      deriv P t = S * ψ (t, x) + (M + t * S) * GKEK.dT ψ (t, x) := by
    have hlin : HasDerivAt barrier S t := by
      convert (hasDerivAt_const t M).add ((hasDerivAt_id t).mul_const S) using 1
      · funext y
        simp [barrier, Pi.add_apply]
      · ring
    have hψderiv : HasDerivAt slice (GKEK.dT ψ (t, x)) t := by
      have hd := (hslice.differentiable (by norm_num) t).hasDerivAt
      simpa [slice, GKEK.dT] using hd
    have hp := hlin.mul hψderiv
    change deriv (barrier * slice) t = _
    simpa [P, barrier, slice] using hp.deriv
  have hfund : ∫ t in (0 : ℝ)..T, deriv P t ∂volume = P T - P 0 :=
    intervalIntegral.integral_deriv_eq_sub
      (fun t _ => hP.differentiable (by norm_num) t)
      ((hP.continuous_deriv (by norm_num)).intervalIntegrable 0 T)
  have hTnot : (T, x) ∉ tsupport ψ := by
    intro hmem
    exact (Set.disjoint_left.mp hψ.2 hmem (by simp))
  have hTval : ψ (T, x) = 0 := by
    have hnot : (T, x) ∉ Function.support ψ := fun hm => hTnot (subset_tsupport ψ hm)
    exact not_ne_iff.mp (by simpa [Function.mem_support] using hnot)
  have hfund' :
      ∫ t in Ioo 0 T, deriv P t ∂volume = -(M * ψ (0, x)) := by
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at hfund
    calc
      _ = P T - P 0 := hfund
      _ = -(M * ψ (0, x)) := by simp [P, barrier, slice, hTval]
  have hsumInt : IntegrableOn (fun t : ℝ => S * ψ (t, x)) (Ioo 0 T) volume := by
    exact (continuous_const.mul (hψ.1.1.continuous.comp hline.continuous)).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hbarrierInt : IntegrableOn
      (fun t : ℝ => (M + t * S) * GKEK.dT ψ (t, x)) (Ioo 0 T) volume := by
    exact ((continuous_const.add (continuous_id.mul continuous_const)).mul
      ((lionsSubtractBarrier_timePartialContDiff ψ hψ.1.1).continuous.comp
        (continuous_id.prodMk continuous_const))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hsum := hfund'
  rw [show (fun t : ℝ => deriv P t) =
      (fun t => S * ψ (t, x) + (M + t * S) * GKEK.dT ψ (t, x)) from funext hderiv] at hsum
  rw [integral_add hsumInt hbarrierInt] at hsum
  have hneg : ∫ t in Ioo 0 T, (M + t * S) * (-GKEK.dT ψ (t, x)) ∂volume =
      -(∫ t in Ioo 0 T, (M + t * S) * GKEK.dT ψ (t, x) ∂volume) := by
    rw [show (fun t => (M + t * S) * (-GKEK.dT ψ (t, x))) =
        (fun t => -((M + t * S) * GKEK.dT ψ (t, x))) from funext (fun t => by ring), integral_neg]
  rw [hneg]
  linarith

private theorem lionsSubtractBarrier_phaseTranslation {d : ℕ}
    (x : GKEK.Phase d) (i : Fin d) (s : ℝ) :
    GKEK.Phase.mk x.q (x.p + s • EuclideanSpace.single i 1) =
      x + s • GKEK.Phase.mk 0 (EuclideanSpace.single i 1) := by
  apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
  simp only [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.equiv_apply]
  ext <;> simp

private theorem lionsSubtractBarrier_phaseSlicePartialIntegralZero {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (t : ℝ) (i : Fin d) :
    ∫ x : GKEK.Phase d, GKEK.spacetimeMomentumPartial ψ i (t, x) ∂volume = 0 := by
  let toPhase : GKEK.Pos d × GKEK.Pos d → GKEK.Phase d :=
    fun y => GKEK.Phase.mk y.1 y.2
  let F : GKEK.Phase d → ℝ := fun x => GKEK.spacetimeMomentumPartial ψ i (t, x)
  have hKphase : IsCompact (Prod.snd '' tsupport ψ) := hψ.2.image continuous_snd
  have hpcont : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => (WithLp.ofLp x).2)
    fun_prop
  have hKp : IsCompact ((fun x : GKEK.Phase d => x.p) '' (Prod.snd '' tsupport ψ)) :=
    hKphase.image hpcont
  have hmp : MeasurePreserving toPhase (volume.prod volume)
      (volume : Measure (GKEK.Phase d)) := by
    change MeasurePreserving (WithLp.toLp 2)
      (volume : Measure (GKEK.Pos d × GKEK.Pos d)) volume
    simpa only [← Measure.volume_eq_prod] using
      (WithLp.volume_preserving_toLp (GKEK.Pos d) (GKEK.Pos d))
  have hemb : MeasurableEmbedding toPhase := by
    change MeasurableEmbedding (WithLp.toLp 2)
    exact (MeasurableEquiv.toLp 2 (GKEK.Pos d × GKEK.Pos d)).measurableEmbedding
  have hFcont : Continuous F := (lionsSubtractBarrier_partialContDiff ψ hψ.1 i).continuous.comp
    (continuous_const.prodMk continuous_id)
  have hFsupport : tsupport F ⊆ Prod.snd '' tsupport ψ := by
    intro x hx
    have hpull : x ∈ (fun x : GKEK.Phase d => (t, x)) ⁻¹'
        tsupport (fun z => GKEK.spacetimeMomentumPartial ψ i z) :=
      tsupport_comp_subset_preimage _ (by fun_prop) hx
    exact ⟨(t, x), lionsSubtractBarrier_partialTsupport ψ i hpull, rfl⟩
  have hFcompact : HasCompactSupport F := by
    change IsCompact (tsupport F)
    exact hKphase.of_isClosed_subset (isClosed_tsupport (f := F)) hFsupport
  have hFint : Integrable F (volume : Measure (GKEK.Phase d)) :=
    hFcont.integrable_of_hasCompactSupport hFcompact
  have hcomp : Integrable (Function.comp F toPhase) (volume.prod volume) :=
    (hmp.integrable_comp_emb hemb).mpr hFint
  have hcompEq : Function.comp F toPhase = fun y : GKEK.Pos d × GKEK.Pos d =>
      GKEK.spacetimeMomentumPartial ψ i (t, GKEK.Phase.mk y.1 y.2) := by
    funext y
    simp [F, toPhase]
  have hproduct := integral_prod (Function.comp F toPhase) hcomp
  have hslice (q : GKEK.Pos d) :
      ∫ p : GKEK.Pos d,
        GKEK.spacetimeMomentumPartial ψ i (t, GKEK.Phase.mk q p) ∂volume = 0 := by
    let P : GKEK.Pos d → ℝ := fun p => ψ (t, GKEK.Phase.mk q p)
    have hpair : ContDiff ℝ ∞ (fun p : GKEK.Pos d => (q, p)) :=
      contDiff_const.prodMk contDiff_id
    have hphase : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk q p) := by
      change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (q, p))
      exact WithLp.contDiff_toLp.comp hpair
    have hmap : ContDiff ℝ ∞ (fun p : GKEK.Pos d => (t, GKEK.Phase.mk q p)) :=
      contDiff_const.prodMk hphase
    have hP : ContDiff ℝ ∞ P := hψ.1.comp hmap
    have hPsupport : tsupport P ⊆
        (fun x : GKEK.Phase d => x.p) '' (Prod.snd '' tsupport ψ) := by
      intro p hp
      have hpull : p ∈ (fun p : GKEK.Pos d => (t, GKEK.Phase.mk q p)) ⁻¹' tsupport ψ :=
        tsupport_comp_subset_preimage ψ hmap.continuous hp
      exact ⟨GKEK.Phase.mk q p,
        ⟨(t, GKEK.Phase.mk q p), hpull, rfl⟩,
        by simp [GKEK.Phase.mk, GKEK.Phase.p]⟩
    have hPcompact : HasCompactSupport P := by
      change IsCompact (tsupport P)
      exact hKp.of_isClosed_subset (isClosed_tsupport (f := P)) hPsupport
    have hInt := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
      (E := GKEK.Pos d) (μ := volume) (hP.of_le (by norm_num)) hPcompact
      (EuclideanSpace.single i 1)
    simpa [P, GKEK.spacetimeMomentumPartial, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p] using hInt
  have hFubiniZero :
      ∫ y : GKEK.Pos d × GKEK.Pos d, Function.comp F toPhase y ∂(volume.prod volume) = 0 := by
    rw [hproduct]
    calc
      ∫ q : GKEK.Pos d, ∫ p : GKEK.Pos d,
          Function.comp F toPhase (q, p) ∂volume ∂volume =
          ∫ q : GKEK.Pos d, (0 : ℝ) ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with q
        rw [hcompEq]
        exact hslice q
      _ = 0 := by simp
  calc
    ∫ x : GKEK.Phase d, F x ∂volume =
        ∫ y : GKEK.Pos d × GKEK.Pos d, Function.comp F toPhase y ∂(volume.prod volume) := by
          symm
          simpa [F, toPhase] using hmp.integral_comp hemb F
    _ = 0 := hFubiniZero

private theorem lionsSubtractBarrier_setIntegralEqFull {d : ℕ}
    (D : Set (ℝ × GKEK.Phase d)) (hD : MeasurableSet D)
    (F : ℝ × GKEK.Phase d → ℝ) (hFD : tsupport F ⊆ D) :
    ∫ z in D, F z ∂volume = ∫ z, F z ∂volume := by
  rw [← integral_indicator hD]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z ∈ D
  · simp [Set.indicator_of_mem, hz]
  · have hzero : F z = 0 := by
      by_contra hne
      exact hz (hFD (subset_tsupport F (by simpa [Function.mem_support] using hne)))
    simp [Set.indicator_of_notMem, hz, hzero]

private theorem lionsSubtractBarrier_barrierMomentumPairingZero {d : ℕ}
    (T M S : ℝ) (ψ : ℝ × GKEK.Phase d → ℝ)
    (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))
    (i : Fin d) :
    ∫ z in Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)),
      (M + z.1 * S) * GKEK.spacetimeMomentumPartial ψ i z ∂volume = 0 := by
  let D : Set (ℝ × GKEK.Phase d) := Ioo 0 T ×ˢ Set.univ
  let F : ℝ × GKEK.Phase d → ℝ := fun z =>
    (M + z.1 * S) * GKEK.spacetimeMomentumPartial ψ i z
  have hpartialC : Continuous (fun z => GKEK.spacetimeMomentumPartial ψ i z) :=
    (lionsSubtractBarrier_partialContDiff ψ hψ.1 i).continuous
  have hpartialK : HasCompactSupport
      (fun z => GKEK.spacetimeMomentumPartial ψ i z) := by
    apply hψ.2.of_isClosed_subset
      (isClosed_tsupport (f := fun z => GKEK.spacetimeMomentumPartial ψ i z))
    exact lionsSubtractBarrier_partialTsupport ψ i
  have hFcont : Continuous F := by
    dsimp [F]
    exact (continuous_const.add (continuous_fst.mul continuous_const)).mul hpartialC
  have hFK : HasCompactSupport F := by
    apply hpartialK.of_isClosed_subset (isClosed_tsupport (f := F))
    change tsupport (fun z => (M + z.1 * S) * GKEK.spacetimeMomentumPartial ψ i z) ⊆ _
    exact tsupport_mul_subset_right
  have hFint : Integrable F (volume : Measure (ℝ × GKEK.Phase d)) :=
    hFcont.integrable_of_hasCompactSupport hFK
  have hFD : tsupport F ⊆ D := by
    dsimp [F, D]
    exact (tsupport_mul_subset_right :
      tsupport (fun z : ℝ × GKEK.Phase d =>
        (M + z.1 * S) * GKEK.spacetimeMomentumPartial ψ i z) ⊆
        tsupport (fun z => GKEK.spacetimeMomentumPartial ψ i z)).trans
      ((lionsSubtractBarrier_partialTsupport ψ i).trans hψD)
  have hset : ∫ z in D, F z ∂volume = ∫ z, F z ∂volume :=
    lionsSubtractBarrier_setIntegralEqFull D (measurableSet_Ioo.prod MeasurableSet.univ) F hFD
  have hFprod : Integrable F (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hFint
  have hprod := integral_prod F hFprod
  have htime : ∫ t, ∫ x, F (t, x) ∂volume ∂volume = 0 := by
    calc
      _ = ∫ t, (M + t * S) *
          (∫ x, GKEK.spacetimeMomentumPartial ψ i (t, x) ∂volume) ∂volume := by
            apply integral_congr_ae
            filter_upwards [] with t
            simp only [F, integral_const_mul]
      _ = 0 := by
        calc
          _ = ∫ t, (0 : ℝ) ∂volume := by
            apply integral_congr_ae
            filter_upwards [] with t
            rw [lionsSubtractBarrier_phaseSlicePartialIntegralZero ψ hψ t i]
            simp
          _ = 0 := by simp
  rw [hset]
  calc
    ∫ z, F z ∂volume = ∫ z, F z ∂(volume.prod volume) := by
      rw [Measure.volume_eq_prod]
    _ = ∫ t, ∫ x, F (t, x) ∂volume ∂volume := hprod
    _ = 0 := htime

private theorem lionsSubtractBarrier_subtractWeakGradient {d : ℕ}
    (T M S : ℝ) (u : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) u G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (fun z => u z - (M + z.1 * S)) G := by
  let D : Set (ℝ × GKEK.Phase d) := Ioo 0 T ×ˢ Set.univ
  have hD : IsOpen D := isOpen_Ioo.prod isOpen_univ
  have ha : Continuous (fun z : ℝ × GKEK.Phase d => M + z.1 * S) := by fun_prop
  have huLocal : GKEK.LocallyMemLpOn volume D u := by simpa [D] using hweak.2.2.1
  have haLocal : GKEK.LocallyMemLpOn volume D
      (fun z : ℝ × GKEK.Phase d => M + z.1 * S) := by
    intro K hK hKD
    have hfinite : IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa using hK.measure_lt_top⟩
    letI instCauchySubtractBarrierLocalConstantFinite : IsFiniteMeasure (volume.restrict K) :=
      hfinite
    apply MemLp.of_bound ha.aestronglyMeasurable (|M| + T * |S|)
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    have ht : z.1 ∈ Ioo 0 T := (hKD hz).1
    have habs : |z.1| ≤ T := by
      rw [abs_of_nonneg ht.1.le]
      exact ht.2.le
    calc
      ‖M + z.1 * S‖ = |M + z.1 * S| := Real.norm_eq_abs _
      _ ≤ |M| + |z.1 * S| := abs_add_le _ _
      _ = |M| + |z.1| * |S| := by rw [abs_mul]
      _ ≤ |M| + T * |S| := by
        gcongr
  have hshiftLocal : GKEK.LocallyMemLpOn volume D
      (fun z => u z - (M + z.1 * S)) := by
    intro K hK hKD
    exact (huLocal K hK hKD).sub (haLocal K hK hKD)
  refine ⟨hweak.1, hweak.2.1, hshiftLocal, hweak.2.2.2.1, ?_⟩
  intro ψ hψ hψD i
  have hpartCD : ContDiff ℝ ∞
      (fun z => GKEK.spacetimeMomentumPartial ψ i z) :=
    lionsSubtractBarrier_partialContDiff ψ hψ.1 i
  have hpartSupport : tsupport
      (fun z => GKEK.spacetimeMomentumPartial ψ i z) ⊆ tsupport ψ :=
    lionsSubtractBarrier_partialTsupport ψ i
  let fU : ℝ × GKEK.Phase d → ℝ := fun z => u z * GKEK.spacetimeMomentumPartial ψ i z
  let fA : ℝ × GKEK.Phase d → ℝ := fun z =>
    (M + z.1 * S) * GKEK.spacetimeMomentumPartial ψ i z
  let fSub : ℝ × GKEK.Phase d → ℝ := fun z =>
    (u z - (M + z.1 * S)) * GKEK.spacetimeMomentumPartial ψ i z
  have hfUloc : LocallyIntegrableOn fU D volume := by
    have huInt := lionsSubtractBarrier_locallyIntegrableOn D hD u huLocal
    exact huInt.mul_continuousOn hpartCD.continuous.continuousOn hD.isLocallyClosed
  have hfAsmooth : Continuous fA := by
    dsimp [fA]
    exact ha.mul hpartCD.continuous
  have hfAsupport : tsupport fA ⊆ tsupport ψ := by
    change tsupport (fun z => (M + z.1 * S) *
      GKEK.spacetimeMomentumPartial ψ i z) ⊆ tsupport ψ
    exact tsupport_mul_subset_right.trans hpartSupport
  have hψK : IsCompact (tsupport ψ) := hψ.2
  have hψKD : tsupport ψ ⊆ D := by simpa [D] using hψD
  have hfUInt : Integrable fU volume :=
    lionsSubtractBarrier_integrable_of_compactSupport D (tsupport ψ) fU
      hfUloc hψK hψKD (by
        change tsupport (fun z => u z * GKEK.spacetimeMomentumPartial ψ i z) ⊆ tsupport ψ
        exact tsupport_mul_subset_right.trans hpartSupport)
  have hfAint : Integrable fA volume := by
    exact hfAsmooth.integrable_of_hasCompactSupport (by
      change IsCompact (tsupport fA)
      exact hψK.of_isClosed_subset (isClosed_tsupport (f := fA)) hfAsupport)
  have hfUsupportOnTest : tsupport fU ⊆ tsupport ψ := by
    change tsupport (fun z => u z * GKEK.spacetimeMomentumPartial ψ i z) ⊆ tsupport ψ
    exact tsupport_mul_subset_right.trans hpartSupport
  have hfUsupport : tsupport fU ⊆ D := hfUsupportOnTest.trans hψKD
  have hfAsupportD : tsupport fA ⊆ D := hfAsupport.trans hψKD
  have hfSubSupport : tsupport fSub ⊆ D := by
    change tsupport (fun z => (u z - (M + z.1 * S)) *
      GKEK.spacetimeMomentumPartial ψ i z) ⊆ D
    exact (tsupport_mul_subset_right.trans hpartSupport).trans hψKD
  have hDmeas : MeasurableSet D := by
    dsimp [D]
    exact measurableSet_Ioo.prod MeasurableSet.univ
  have hUset : ∫ z in D, fU z ∂volume = ∫ z, fU z ∂volume :=
    lionsSubtractBarrier_setIntegralEqFull D hDmeas fU hfUsupport
  have hAset : ∫ z in D, fA z ∂volume = ∫ z, fA z ∂volume :=
    lionsSubtractBarrier_setIntegralEqFull D hDmeas fA hfAsupportD
  have hSubset : ∫ z in D, fSub z ∂volume = ∫ z, fSub z ∂volume :=
    lionsSubtractBarrier_setIntegralEqFull D hDmeas fSub hfSubSupport
  have hsplit : ∫ z in D, fSub z ∂volume =
      (∫ z in D, fU z ∂volume) - (∫ z in D, fA z ∂volume) := by
    rw [hSubset]
    calc
      ∫ z, fSub z ∂volume = ∫ z, (fU z - fA z) ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with z
        dsimp [fSub, fU, fA]
        ring
      _ = (∫ z, fU z ∂volume) - (∫ z, fA z ∂volume) := integral_sub hfUInt hfAint
      _ = (∫ z in D, fU z ∂volume) - (∫ z in D, fA z ∂volume) := by rw [← hUset, ← hAset]
  have hgradient := hweak.2.2.2.2 ψ hψ hψD i
  have hbarrier := lionsSubtractBarrier_barrierMomentumPairingZero T M S ψ hψ hψD i
  change ∫ z in D, fSub z ∂volume = -∫ z in D, G z i * ψ z ∂volume
  rw [hsplit, hgradient, hbarrier]
  ring

private theorem lionsSubtractBarrier_stationaryAdjointZeroOutside {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (χ : GKEK.Phase d → ℝ)
    (hχ : ContDiff ℝ 2 χ) (x : GKEK.Phase d) (hx : x ∉ tsupport χ) :
    GKEK.adjOp U γ ε (fun z => χ z.2) (0, x) = 0 := by
  have hzero : χ =ᶠ[𝓝 x] (fun _ : GKEK.Phase d => (0 : ℝ)) := by
    rw [notMem_tsupport_iff_eventuallyEq] at hx
    exact hx
  have hder := lionsStationaryDerivatives_congr χ (fun _ => (0 : ℝ)) x
    hχ.contDiffAt hzero
  unfold GKEK.adjOp
  rw [hder.1, hder.2.1, hder.2.2]
  simp [GKEK.gradQ, GKEK.gradP, GKEK.lapP]

private theorem lionsSubtractBarrier_barrierWeakForm {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε T M S : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hT : 0 < T) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (κ : GKEK.Phase d → ℝ)
    (hκ : GKEK.EssentiallyBoundedOn volume Set.univ κ) :
    GKEK.KineticCauchyWeakForm .forward U γ ε T (fun _ => M)
      (fun z => S + κ z.2 * (M + z.1 * S)) κ (fun t _ => M + t * S) := by
  let μ : Measure (ℝ × GKEK.Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  let a : ℝ × GKEK.Phase d → ℝ := fun z => M + z.1 * S
  letI instCauchySubtractBarrierFiniteStrip :=
    lionsSubtractBarrier_finiteStripMeasure U ε T hε hLip hU0 hConf
  letI instCauchySubtractBarrierGibbsFinite :=
    lionsSubtractBarrier_gibbsFiniteMeasure U ε hε hLip hU0 hConf
  letI instCauchySubtractBarrierTimeSFinite : SFinite (volume.restrict (Ioo 0 T)) := by
    infer_instance
  letI instCauchySubtractBarrierGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  letI instCauchySubtractBarrierGibbsLocallyFinite :
      IsLocallyFiniteMeasure (GKEK.gibbs U ε) := by
    change IsLocallyFiniteMeasure (volume.withDensity _)
    exact IsLocallyFiniteMeasure.withDensity_ofReal
      (by
        have hU : Continuous U := hLip.continuous
        have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
          change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
            (WithLp.ofLp x).1)
          fun_prop
        have hp : Continuous (fun x : GKEK.Phase d => ‖x.p‖) := by
          change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
            ‖(WithLp.ofLp x).2‖)
          fun_prop
        have hham : Continuous (GKEK.ham U) := by
          unfold GKEK.ham
          exact (hU.comp hq).add ((continuous_pow 2).comp hp |>.div_const 2)
        change Continuous (fun x : GKEK.Phase d => Real.exp (-GKEK.ham U x / ε))
        exact Real.continuous_exp.comp (hham.neg.div_const ε))
  letI instCauchySubtractBarrierProductLocallyFinite : IsLocallyFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  have hGibbsLe : GKEK.gibbs U ε ≤ volume :=
    lionsSubtractBarrier_gibbs_le_volume U ε hε hU0
  have hκvol : MemLp κ (⊤ : ℝ≥0∞) volume := by
    simpa [GKEK.EssentiallyBoundedOn] using hκ
  have hκgibbs : MemLp κ (⊤ : ℝ≥0∞) (GKEK.gibbs U ε) :=
    hκvol.mono_measure hGibbsLe
  have hκμ : MemLp (fun z : ℝ × GKEK.Phase d => κ z.2)
      (⊤ : ℝ≥0∞) μ := by
    simpa [μ] using hκgibbs.comp_snd (volume.restrict (Ioo 0 T))
  have haBound : ∀ᵐ z ∂μ, ‖a z‖ ≤ |M| + T * |S| := by
    have hm : MeasurableSet {z : ℝ × GKEK.Phase d | ‖a z‖ ≤ |M| + T * |S|} := by
      measurability
    rw [Measure.ae_prod_iff_ae_ae hm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    filter_upwards with x
    have ht' : |t| ≤ T := by
      rw [abs_of_nonneg ht.1.le]
      exact ht.2.le
    dsimp [a]
    calc
      ‖M + t * S‖ = |M + t * S| := Real.norm_eq_abs _
      _ ≤ |M| + |t * S| := abs_add_le _ _
      _ ≤ |M| + T * |S| := by
        rw [abs_mul]
        gcongr
  have haμ : MemLp a (⊤ : ℝ≥0∞) μ :=
    MemLp.of_bound (by fun_prop) (|M| + T * |S|) haBound
  intro ψ hψtest
  have hψμ : MemLp ψ (⊤ : ℝ≥0∞) μ :=
    hψtest.1.1.continuous.memLp_of_hasCompactSupport hψtest.1.2
  let Ftime : ℝ × GKEK.Phase d → ℝ := fun z => a z * (-GKEK.dT ψ z)
  let Fsource : ℝ × GKEK.Phase d → ℝ := fun z => S * ψ z
  let Fkill : ℝ × GKEK.Phase d → ℝ := fun z => a z * (κ z.2 * ψ z)
  have hFtimeCont : Continuous Ftime := by
    dsimp [Ftime, a]
    exact (continuous_const.add (continuous_fst.mul continuous_const)).mul
      (lionsSubtractBarrier_timePartialContDiff ψ hψtest.1.1).continuous.neg
  have hFtimeSupport : tsupport Ftime ⊆ tsupport ψ := by
    change tsupport (fun z => (M + z.1 * S) * (-GKEK.dT ψ z)) ⊆ tsupport ψ
    exact tsupport_mul_subset_right.trans (by simpa using lionsSubtractBarrier_timePartialTsupport ψ)
  have hFtimeCompact : HasCompactSupport Ftime := by
    change IsCompact (tsupport Ftime)
    exact hψtest.1.2.of_isClosed_subset (isClosed_tsupport (f := Ftime)) hFtimeSupport
  have hFtimeMem : MemLp Ftime (⊤ : ℝ≥0∞) μ :=
    hFtimeCont.memLp_of_hasCompactSupport hFtimeCompact
  have hFtimeInt : Integrable Ftime μ := by
    have hFtime2 : MemLp Ftime (2 : ℝ≥0∞) μ :=
      hFtimeMem.mono_exponent (by norm_num)
    exact hFtime2.integrable (by norm_num)
  have hFsourceCont : Continuous Fsource := by
    dsimp [Fsource]
    exact continuous_const.mul hψtest.1.1.continuous
  have hFsourceSupport : tsupport Fsource ⊆ tsupport ψ := by
    change tsupport (fun z => S * ψ z) ⊆ tsupport ψ
    exact tsupport_mul_subset_right
  have hFsourceCompact : HasCompactSupport Fsource := by
    change IsCompact (tsupport Fsource)
    exact hψtest.1.2.of_isClosed_subset (isClosed_tsupport (f := Fsource)) hFsourceSupport
  have hFsourceInt : Integrable Fsource μ :=
    hFsourceCont.integrable_of_hasCompactSupport hFsourceCompact
  have hψ2 : MemLp ψ (2 : ℝ≥0∞) μ := hψμ.mono_exponent (by norm_num)
  have hκψ2 : MemLp (fun z : ℝ × GKEK.Phase d => κ z.2 * ψ z)
      (2 : ℝ≥0∞) μ := hκμ.mul hψ2
  have hFkill2 : MemLp Fkill (2 : ℝ≥0∞) μ := by
    change MemLp (fun z : ℝ × GKEK.Phase d => a z * (κ z.2 * ψ z))
      (2 : ℝ≥0∞) μ
    exact haμ.mul hκψ2
  have hFkillInt : Integrable Fkill μ := hFkill2.integrable (by norm_num)
  have houterTime : Integrable
      (fun t => ∫ x : GKEK.Phase d, Ftime (t, x) ∂GKEK.gibbs U ε)
      (volume.restrict (Ioo 0 T)) := hFtimeInt.integral_prod_left
  have houterSource : Integrable
      (fun t => ∫ x : GKEK.Phase d, Fkill (t, x) ∂GKEK.gibbs U ε)
      (volume.restrict (Ioo 0 T)) := hFkillInt.integral_prod_left
  have houterFsource : Integrable
      (fun t => ∫ x : GKEK.Phase d, Fsource (t, x) ∂GKEK.gibbs U ε)
      (volume.restrict (Ioo 0 T)) := hFsourceInt.integral_prod_left
  let χ : GKEK.Phase d → ℝ := fun x => ψ (0, x)
  have hχ : GKEK.IsPhaseTest χ :=
    lionsSubtractBarrier_phaseSliceTest ψ hψtest.1 0
  have hχMem : MemLp χ (⊤ : ℝ≥0∞) (GKEK.gibbs U ε) := by
    exact hχ.1.continuous.memLp_of_hasCompactSupport hχ.2
  have htraceInt : Integrable χ (GKEK.gibbs U ε) :=
    hχ.1.continuous.integrable_of_hasCompactSupport hχ.2
  have hspaceIdentity (t : ℝ) :
      ∫ x : GKEK.Phase d,
        a (t, x) * (-GKEK.dT ψ (t, x) - GKEK.adjOp U γ ε ψ (t, x)
          + κ x * ψ (t, x)) ∂GKEK.gibbs U ε =
      (∫ x, Ftime (t, x) ∂GKEK.gibbs U ε) +
        (∫ x, Fkill (t, x) ∂GKEK.gibbs U ε) := by
    have hslice := lionsSubtractBarrier_phaseSliceTest ψ hψtest.1 t
    have hzeroAdjoint :
        ∫ x : GKEK.Phase d, GKEK.adjOp U γ ε ψ (t, x)
          ∂GKEK.gibbs U ε = 0 := by
      have hibp := lionsWeightedIntegrationByParts U γ ε hγ hε hLip
        (fun _ : GKEK.Phase d => 0) (fun x => ψ (t, x)) contDiff_const hslice
      exact hibp.2
    let L : GKEK.Phase d → ℝ := fun x => GKEK.adjOp U γ ε ψ (t, x)
    have hLsupport : Function.support L ⊆ tsupport (fun x => ψ (t, x)) := by
      intro x hx
      by_contra hxK
      have hz := lionsSubtractBarrier_stationaryAdjointZeroOutside U γ ε
        (fun x => ψ (t, x)) (hslice.1.of_le (by norm_num)) x hxK
      have hne : L x ≠ 0 := by simpa [L] using hx
      exact hne hz
    have hLInt : Integrable L (GKEK.gibbs U ε) := by
      obtain ⟨_, C, hC, hbound⟩ := lionsStationaryGibbsOperator_compactBounds U γ ε
        hγ hε hLip (tsupport (fun x => ψ (t, x))) hslice.2
      have hLslice : L = fun x =>
          GKEK.adjOp U γ ε (fun z => ψ (t, z.2)) (0, x) := by
        funext x
        rfl
      rw [hLslice]
      simpa [GKEK.gibbsAdjointTestOperator] using
        (hbound .forward (fun x => ψ (t, x)) (hslice.1.of_le (by norm_num))).2.2
          (fun _ => 1) continuous_const (Or.inr hLsupport)
    have htimeSlice : Integrable (fun x : GKEK.Phase d => GKEK.dT ψ (t, x))
        (GKEK.gibbs U ε) := by
      have hKphase : IsCompact (Prod.snd '' tsupport ψ) := hψtest.1.2.image continuous_snd
      have hsupp : tsupport (fun x : GKEK.Phase d => GKEK.dT ψ (t, x)) ⊆
          Prod.snd '' tsupport ψ := by
        intro x hx
        have hpull := tsupport_comp_subset_preimage (f := fun x => (t, x))
          (GKEK.dT ψ) (by fun_prop) hx
        exact ⟨(t, x), lionsSubtractBarrier_timePartialTsupport ψ hpull, rfl⟩
      have hcompact : HasCompactSupport (fun x : GKEK.Phase d => GKEK.dT ψ (t, x)) := by
        change IsCompact (tsupport (fun x : GKEK.Phase d => GKEK.dT ψ (t, x)))
        exact hKphase.of_isClosed_subset
          (isClosed_tsupport (f := fun x : GKEK.Phase d => GKEK.dT ψ (t, x))) hsupp
      exact ((lionsSubtractBarrier_timePartialContDiff ψ hψtest.1.1).continuous.comp
        (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport hcompact
    have hχ2 : MemLp (fun x : GKEK.Phase d => ψ (t, x))
        (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
      exact hslice.1.continuous.memLp_of_hasCompactSupport hslice.2
    have hkill2 : MemLp (fun x : GKEK.Phase d => κ x * ψ (t, x))
        (2 : ℝ≥0∞) (GKEK.gibbs U ε) := hκgibbs.mul hχ2
    have hkillSlice : Integrable
        (fun x : GKEK.Phase d => κ x * ψ (t, x)) (GKEK.gibbs U ε) :=
      hkill2.integrable (by norm_num)
    have htimeScaled : Integrable
        (fun x => a (t, x) * (-GKEK.dT ψ (t, x))) (GKEK.gibbs U ε) := by
      have h := htimeSlice.neg.const_mul (M + t * S)
      convert h using 1
    have hAdjScaled : Integrable
        (fun x => a (t, x) * GKEK.adjOp U γ ε ψ (t, x)) (GKEK.gibbs U ε) := by
      have h := hLInt.const_mul (M + t * S)
      convert h using 1
    have hkillScaled : Integrable
        (fun x => a (t, x) * (κ x * ψ (t, x))) (GKEK.gibbs U ε) := by
      have h := hkillSlice.const_mul (M + t * S)
      convert h using 1
    have hsplit :
        ∫ x : GKEK.Phase d,
          a (t, x) * (-GKEK.dT ψ (t, x) - GKEK.adjOp U γ ε ψ (t, x)
            + κ x * ψ (t, x)) ∂GKEK.gibbs U ε =
        (∫ x, a (t, x) * (-GKEK.dT ψ (t, x)) ∂GKEK.gibbs U ε) -
        (∫ x, a (t, x) * GKEK.adjOp U γ ε ψ (t, x) ∂GKEK.gibbs U ε) +
        (∫ x, a (t, x) * (κ x * ψ (t, x)) ∂GKEK.gibbs U ε) := by
      calc
        _ = ∫ x, (a (t, x) * (-GKEK.dT ψ (t, x)) -
            a (t, x) * GKEK.adjOp U γ ε ψ (t, x) +
            a (t, x) * (κ x * ψ (t, x))) ∂GKEK.gibbs U ε := by
              apply integral_congr_ae
              filter_upwards [] with x
              ring
        _ = _ := by
          have hsum : (fun x : GKEK.Phase d =>
              a (t, x) * (-GKEK.dT ψ (t, x)) -
                a (t, x) * GKEK.adjOp U γ ε ψ (t, x) +
                a (t, x) * (κ x * ψ (t, x))) =
              (fun x => a (t, x) * (-GKEK.dT ψ (t, x)) -
                a (t, x) * GKEK.adjOp U γ ε ψ (t, x)) +
              (fun x => a (t, x) * (κ x * ψ (t, x))) := by
            funext x
            rfl
          rw [hsum]
          calc
            ∫ x : GKEK.Phase d,
                (a (t, x) * (-GKEK.dT ψ (t, x)) -
                  a (t, x) * GKEK.adjOp U γ ε ψ (t, x)) +
                  a (t, x) * (κ x * ψ (t, x)) ∂GKEK.gibbs U ε =
              (∫ x : GKEK.Phase d,
                a (t, x) * (-GKEK.dT ψ (t, x)) -
                  a (t, x) * GKEK.adjOp U γ ε ψ (t, x) ∂GKEK.gibbs U ε) +
                ∫ x : GKEK.Phase d,
                  a (t, x) * (κ x * ψ (t, x)) ∂GKEK.gibbs U ε :=
                    integral_add (htimeScaled.sub hAdjScaled) hkillScaled
            _ = _ := by rw [integral_sub htimeScaled hAdjScaled]
    rw [hsplit]
    have hadj : ∫ x : GKEK.Phase d,
        a (t, x) * GKEK.adjOp U γ ε ψ (t, x) ∂GKEK.gibbs U ε = 0 := by
      have heq : (fun x : GKEK.Phase d => a (t, x) *
          GKEK.adjOp U γ ε ψ (t, x)) =
          fun x => (M + t * S) * GKEK.adjOp U γ ε ψ (t, x) := by
        funext x
        simp [a]
      rw [heq, integral_const_mul, hzeroAdjoint]
      simp
    simp only [Ftime, Fkill, hadj, sub_zero]
  have houterIdentity :
      ∫ t in Ioo 0 T, ∫ x : GKEK.Phase d,
        a (t, x) * (-GKEK.dT ψ (t, x) - GKEK.adjOp U γ ε ψ (t, x)
          + κ x * ψ (t, x)) ∂GKEK.gibbs U ε ∂volume =
      (∫ t in Ioo 0 T, ∫ x, Ftime (t, x) ∂GKEK.gibbs U ε ∂volume) +
        (∫ t in Ioo 0 T, ∫ x, Fkill (t, x) ∂GKEK.gibbs U ε ∂volume) := by
    calc
      _ = ∫ t in Ioo 0 T,
          ((∫ x, Ftime (t, x) ∂GKEK.gibbs U ε) +
            (∫ x, Fkill (t, x) ∂GKEK.gibbs U ε)) ∂volume := by
              apply integral_congr_ae
              filter_upwards [] with t
              exact hspaceIdentity t
      _ = _ := integral_add houterTime houterSource
  have htimeSwap :
      ∫ t in Ioo 0 T, ∫ x, Ftime (t, x) ∂GKEK.gibbs U ε ∂volume =
        ∫ x, ∫ t in Ioo 0 T, Ftime (t, x) ∂volume ∂GKEK.gibbs U ε :=
    integral_integral_swap hFtimeInt
  have hsourceSwap :
      ∫ t in Ioo 0 T, ∫ x, Fsource (t, x) ∂GKEK.gibbs U ε ∂volume =
        ∫ x, ∫ t in Ioo 0 T, Fsource (t, x) ∂volume ∂GKEK.gibbs U ε :=
    integral_integral_swap hFsourceInt
  have htimeByParts :
      ∫ t in Ioo 0 T, ∫ x, Ftime (t, x) ∂GKEK.gibbs U ε ∂volume =
        (∫ t in Ioo 0 T, ∫ x, Fsource (t, x) ∂GKEK.gibbs U ε ∂volume) +
          M * ∫ x, χ x ∂GKEK.gibbs U ε := by
    rw [htimeSwap]
    calc
      ∫ x, ∫ t in Ioo 0 T, Ftime (t, x) ∂volume ∂GKEK.gibbs U ε =
          ∫ x, ((∫ t in Ioo 0 T, S * ψ (t, x) ∂volume) + M * χ x)
            ∂GKEK.gibbs U ε := by
        apply integral_congr_ae
        filter_upwards [] with x
        exact lionsSubtractBarrier_scalarTimeIBP T M S hT ψ hψtest x
      _ = (∫ x, ∫ t in Ioo 0 T, S * ψ (t, x) ∂volume ∂GKEK.gibbs U ε) +
          M * ∫ x, χ x ∂GKEK.gibbs U ε := by
        have hinnerInt := hFsourceInt.integral_prod_right
        rw [integral_add hinnerInt (htraceInt.const_mul M), integral_const_mul]
      _ = _ := by rw [← hsourceSwap]
  have hsourceCombined :
      ∫ t in Ioo 0 T, ∫ x, Fsource (t, x) + Fkill (t, x)
          ∂GKEK.gibbs U ε ∂volume =
        ∫ t in Ioo 0 T, ∫ x,
          (S + κ x * (M + t * S)) * ψ (t, x) ∂GKEK.gibbs U ε ∂volume := by
    apply integral_congr_ae
    filter_upwards [] with t
    apply integral_congr_ae
    filter_upwards [] with x
    simp [Fsource, Fkill, a]
    ring
  have hFsumOuter :
      (∫ t in Ioo 0 T, ∫ x, Fsource (t, x) ∂GKEK.gibbs U ε ∂volume) +
        (∫ t in Ioo 0 T, ∫ x, Fkill (t, x) ∂GKEK.gibbs U ε ∂volume) =
      ∫ t in Ioo 0 T, ∫ x, Fsource (t, x) + Fkill (t, x)
        ∂GKEK.gibbs U ε ∂volume := by
    rw [← integral_add houterFsource houterSource]
    apply integral_congr_ae
    filter_upwards [hFsourceInt.prod_right_ae, hFkillInt.prod_right_ae]
      with t hSt hKt
    rw [integral_add hSt hKt]
  change
    ∫ t in Ioo 0 T, ∫ x,
      (M + t * S) * (-GKEK.dT ψ (t, x) - GKEK.adjOp U γ ε ψ (t, x)
        + κ x * ψ (t, x)) ∂GKEK.gibbs U ε ∂volume =
    ∫ t in Ioo 0 T, ∫ x, (S + κ x * (M + t * S)) * ψ (t, x)
      ∂GKEK.gibbs U ε ∂volume + ∫ x, M * ψ (0, x) ∂GKEK.gibbs U ε
  calc
    _ =
        (∫ t in Ioo 0 T, ∫ x, Fsource (t, x) ∂GKEK.gibbs U ε ∂volume) +
          (∫ t in Ioo 0 T, ∫ x, Fkill (t, x) ∂GKEK.gibbs U ε ∂volume) +
          M * ∫ x, χ x ∂GKEK.gibbs U ε := by
            rw [houterIdentity, htimeByParts]
            ring
    _ = (∫ t in Ioo 0 T, ∫ x, Fsource (t, x) + Fkill (t, x)
          ∂GKEK.gibbs U ε ∂volume) + M * ∫ x, χ x ∂GKEK.gibbs U ε := by
            rw [hFsumOuter]
    _ = (∫ t in Ioo 0 T, ∫ x,
          (S + κ x * (M + t * S)) * ψ (t, x) ∂GKEK.gibbs U ε ∂volume) +
          ∫ x, M * ψ (0, x) ∂GKEK.gibbs U ε := by
            rw [hsourceCombined]
            have htrace : M * ∫ x, χ x ∂GKEK.gibbs U ε =
                ∫ x, M * ψ (0, x) ∂GKEK.gibbs U ε := by
              rw [integral_const_mul]
            rw [htrace]

private theorem lionsSubtractBarrier_testOperatorMemLp {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε T : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (hConf : QuadraticallyConfined U)
    (κ : GKEK.Phase d → ℝ) (hκ : GKEK.EssentiallyBoundedOn volume Set.univ κ)
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : GKEK.IsFiniteStripCauchyTest T ψ) :
    MemLp (fun z : ℝ × GKEK.Phase d =>
      -GKEK.dT ψ z - GKEK.adjOp U γ ε ψ z + κ z.2 * ψ z)
      (2 : ℝ≥0∞) ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
  let μ : Measure (ℝ × GKEK.Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  let K : Set (ℝ × GKEK.Phase d) := tsupport ψ
  let Kp : Set (GKEK.Phase d) := Prod.snd '' K
  let P : ℝ × GKEK.Phase d → ℝ := fun z =>
    -GKEK.dT ψ z + inner ℝ z.2.p (GKEK.gradQ ψ z) +
      γ * inner ℝ z.2.p (GKEK.gradP ψ z) - γ * ε * GKEK.lapP ψ z
  let D : ℝ × GKEK.Phase d → ℝ := fun z =>
    -inner ℝ (gradient U z.2.q) (GKEK.gradP ψ z)
  letI instCauchySubtractBarrierOperatorFinite :=
    lionsSubtractBarrier_finiteStripMeasure U ε T hε hLip hU0 hConf
  have hK : IsCompact K := hψ.1.2
  have hKp : IsCompact Kp := hK.image continuous_snd
  have hgradPCont : Continuous (GKEK.gradP ψ) :=
    (lionsSubtractBarrier_gradPSmooth ψ hψ.1.1).continuous
  have hgradQCont : Continuous (GKEK.gradQ ψ) :=
    (lionsSubtractBarrier_gradQSmooth ψ hψ.1.1).continuous
  have hlapCont : Continuous (GKEK.lapP ψ) :=
    (lionsSubtractBarrier_lapPSmooth ψ hψ.1.1).continuous
  have hdtCont : Continuous (GKEK.dT ψ) :=
    (lionsSubtractBarrier_timePartialContDiff ψ hψ.1.1).continuous
  have hspaceCont : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2) := by
    fun_prop
  have hpCont : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) :=
    (WithLp.contDiff_ofLp.snd.comp hspaceCont).continuous
  have hInnerQ : Continuous (fun z : ℝ × GKEK.Phase d =>
      inner ℝ z.2.p (GKEK.gradQ ψ z)) :=
    continuous_inner.comp (hpCont.prodMk hgradQCont)
  have hInnerP : Continuous (fun z : ℝ × GKEK.Phase d =>
      inner ℝ z.2.p (GKEK.gradP ψ z)) :=
    continuous_inner.comp (hpCont.prodMk hgradPCont)
  have hPCont : Continuous P := by
    change Continuous (fun z : ℝ × GKEK.Phase d =>
      -GKEK.dT ψ z + inner ℝ z.2.p (GKEK.gradQ ψ z) +
        γ * inner ℝ z.2.p (GKEK.gradP ψ z) - γ * ε * GKEK.lapP ψ z)
    exact (hdtCont.neg.add hInnerQ).add (continuous_const.mul hInnerP) |>.sub
      (continuous_const.mul hlapCont)
  have hPzero (z : ℝ × GKEK.Phase d) (hz : z ∉ K) : P z = 0 := by
    simp [P, lionsSubtractBarrier_timePartialZeroOutside ψ z hz,
      lionsSubtractBarrier_gradQZeroOutside ψ z hz,
      lionsSubtractBarrier_gradPZeroOutside ψ z hz,
      lionsSubtractBarrier_lapPZeroOutside ψ hψ.1.1 z hz]
  have hPBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖P z‖ ≤ C := by
    obtain ⟨C, hC, hbound⟩ := lionsSubtractBarrier_normBoundOnCompact hK P hPCont
    refine ⟨C, hC, ?_⟩
    intro z
    by_cases hz : z ∈ K
    · exact hbound z hz
    · rw [hPzero z hz]
      simpa using hC
  obtain ⟨CP, hCP, hPbound⟩ := hPBound
  have hPMem : MemLp P (⊤ : ℝ≥0∞) μ :=
    MemLp.of_bound hPCont.aestronglyMeasurable CP (ae_of_all _ hPbound)
  have hgradUBound : ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ Kp, ‖gradient U x.q‖ ≤ C :=
    lionsSubtractBarrier_gradientNormBoundOnCompact U hLip hKp
  obtain ⟨CU, hCU, hgradUbound⟩ := hgradUBound
  obtain ⟨CPg, hCPg, hgradPboundK⟩ :=
    lionsSubtractBarrier_normBoundOnCompact hK (GKEK.gradP ψ) hgradPCont
  have hgradPbound (z : ℝ × GKEK.Phase d) : ‖GKEK.gradP ψ z‖ ≤ CPg := by
    by_cases hz : z ∈ K
    · exact hgradPboundK z hz
    · rw [lionsSubtractBarrier_gradPZeroOutside ψ z hz]
      simpa using hCPg
  have hDMeas : Measurable D := by
    dsimp [D]
    exact (((lionsSubtractBarrier_measurableGradient U).comp measurable_snd).inner
      hgradPCont.measurable).neg
  have hDbound : ∀ z, ‖D z‖ ≤ CU * CPg := by
    intro z
    by_cases hz : z ∈ K
    · have hU := hgradUbound z.2 ⟨z, hz, rfl⟩
      calc
        ‖D z‖ = ‖inner ℝ (gradient U z.2.q) (GKEK.gradP ψ z)‖ := by simp [D]
        _ ≤ ‖gradient U z.2.q‖ * ‖GKEK.gradP ψ z‖ := norm_inner_le_norm _ _
        _ ≤ CU * CPg := mul_le_mul hU (hgradPbound z) (norm_nonneg _) hCU
    · rw [show D z = 0 by simp [D, lionsSubtractBarrier_gradPZeroOutside ψ z hz]]
      simpa using mul_nonneg hCU hCPg
  have hDMem : MemLp D (⊤ : ℝ≥0∞) μ :=
    MemLp.of_bound hDMeas.aestronglyMeasurable (CU * CPg)
      (ae_of_all _ hDbound)
  have hGibbsLe : GKEK.gibbs U ε ≤ volume :=
    lionsSubtractBarrier_gibbs_le_volume U ε hε hU0
  have hκvol : MemLp κ (⊤ : ℝ≥0∞) volume := by
    simpa [GKEK.EssentiallyBoundedOn] using hκ
  have hκgibbs : MemLp κ (⊤ : ℝ≥0∞) (GKEK.gibbs U ε) :=
    hκvol.mono_measure hGibbsLe
  letI instCauchySubtractBarrierOperatorGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  have hκμ : MemLp (fun z : ℝ × GKEK.Phase d => κ z.2)
      (⊤ : ℝ≥0∞) μ := by
    simpa [μ] using hκgibbs.comp_snd (volume.restrict (Ioo 0 T))
  have hψμ : MemLp ψ (⊤ : ℝ≥0∞) μ :=
    hψ.1.1.continuous.memLp_of_hasCompactSupport hψ.1.2
  have hψ2 : MemLp ψ (2 : ℝ≥0∞) μ := hψμ.mono_exponent (by norm_num)
  have hκψ2 : MemLp (fun z : ℝ × GKEK.Phase d => κ z.2 * ψ z)
      (2 : ℝ≥0∞) μ := hκμ.mul hψ2
  have hPD2 : MemLp (fun z : ℝ × GKEK.Phase d => P z + D z)
      (2 : ℝ≥0∞) μ := by
    exact (hPMem.add hDMem).mono_exponent (by norm_num)
  have hEq : (fun z : ℝ × GKEK.Phase d =>
      -GKEK.dT ψ z - GKEK.adjOp U γ ε ψ z + κ z.2 * ψ z) =
      fun z => P z + D z + κ z.2 * ψ z := by
    funext z
    simp [P, D, GKEK.adjOp, inner_sub_left, inner_smul_left]
    ring
  rw [hEq]
  change MemLp ((fun z : ℝ × GKEK.Phase d => P z + D z) +
    (fun z : ℝ × GKEK.Phase d => κ z.2 * ψ z)) (2 : ℝ≥0∞) μ
  exact hPD2.add hκψ2

private theorem lionsSubtractBarrier_subtractWeakForm {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε T M S : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hT : 0 < T) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (f : GKEK.Phase d → ℝ)
    (g : ℝ × GKEK.Phase d → ℝ) (κ : GKEK.Phase d → ℝ)
    (u : ℝ → GKEK.Phase d → ℝ)
    (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hweak : GKEK.LionsWeakForm U γ ε T f g κ u) :
    GKEK.KineticCauchyWeakForm .forward U γ ε T (fun x => f x - M)
      (fun y => (g y - S - κ y.2 * (M + y.1 * S)) -
        κ y.2 * (u y.1 y.2 - (M + y.1 * S))) (fun _ => 0)
      (fun t x => u t x - (M + t * S)) := by
  let μ : Measure (ℝ × GKEK.Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  let ν : Measure (ℝ × GKEK.Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (volume : Measure (GKEK.Phase d))
  let a : ℝ × GKEK.Phase d → ℝ := fun y => M + y.1 * S
  let v : ℝ → GKEK.Phase d → ℝ := fun t x => u t x - (M + t * S)
  letI instCauchySubtractBarrierWeakTimeFinite : IsFiniteMeasure
      (volume.restrict (Ioo 0 T)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top
  letI instCauchySubtractBarrierWeakGibbsFinite :=
    lionsSubtractBarrier_gibbsFiniteMeasure U ε hε hLip hU0 hConf
  letI instCauchySubtractBarrierWeakStripFinite :=
    lionsSubtractBarrier_finiteStripMeasure U ε T hε hLip hU0 hConf
  letI instCauchySubtractBarrierWeakTimeSFinite : SFinite
      (volume.restrict (Ioo 0 T)) := by infer_instance
  letI instCauchySubtractBarrierWeakGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  have hGibbsLe : GKEK.gibbs U ε ≤ volume :=
    lionsSubtractBarrier_gibbs_le_volume U ε hε hU0
  have hνeq : ν = volume.restrict
      (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) :=
    lionsSubtractBarrier_stripLebesgueEq T
  have hμν : μ ≤ ν := by
    dsimp [μ, ν]
    exact Measure.prod_mono le_rfl hGibbsLe
  have hgν : MemLp g (⊤ : ℝ≥0∞) ν := by
    rw [hνeq]
    simpa [GKEK.EssentiallyBoundedOn] using hdata.2.1
  have hgμ : MemLp g (⊤ : ℝ≥0∞) μ := hgν.mono_measure hμν
  have hgμ2 : MemLp g (2 : ℝ≥0∞) μ := hgμ.mono_exponent (by norm_num)
  have hκvol : MemLp κ (⊤ : ℝ≥0∞) volume := by
    simpa [GKEK.EssentiallyBoundedOn] using hdata.2.2.1
  have hκν : MemLp (fun y : ℝ × GKEK.Phase d => κ y.2)
      (⊤ : ℝ≥0∞) ν := by
    simpa [ν] using hκvol.comp_snd (volume.restrict (Ioo 0 T))
  have hκμ : MemLp (fun y : ℝ × GKEK.Phase d => κ y.2)
      (⊤ : ℝ≥0∞) μ := hκν.mono_measure hμν
  have hκgibbs : MemLp κ (⊤ : ℝ≥0∞) (GKEK.gibbs U ε) :=
    hκvol.mono_measure hGibbsLe
  have hv2 : MemLp (Function.uncurry v) (2 : ℝ≥0∞) μ := by
    exact lionsSubtractBarrier_shifted_memLp U ε T M S hε hLip hU0 hConf u hgraph
  have hu2 : MemLp (Function.uncurry u) (2 : ℝ≥0∞) μ := hgraph.choose_spec.1
  have ha2 : MemLp a (2 : ℝ≥0∞) μ :=
    lionsSubtractBarrierAffineMemLp U ε T M S hε hLip hU0 hConf
  have hgibbsle : GKEK.gibbs U ε ≤ volume := hGibbsLe
  have hfvol : MemLp f (⊤ : ℝ≥0∞) volume := by
    simpa [GKEK.EssentiallyBoundedOn] using hdata.1
  have hfgibbs : MemLp f (⊤ : ℝ≥0∞) (GKEK.gibbs U ε) :=
    hfvol.mono_measure hgibbsle
  have hf2 : MemLp f (2 : ℝ≥0∞) (GKEK.gibbs U ε) :=
    hfgibbs.mono_exponent (by norm_num)
  intro ψ hψ
  let B : ℝ × GKEK.Phase d → ℝ := fun y =>
    -GKEK.dT ψ y - GKEK.adjOp U γ ε ψ y
  let Kψ : ℝ × GKEK.Phase d → ℝ := fun y => κ y.2 * ψ y
  let A : ℝ × GKEK.Phase d → ℝ := fun y => B y + Kψ y
  let q : ℝ × GKEK.Phase d → ℝ := fun y => S + κ y.2 * a y
  let r : ℝ × GKEK.Phase d → ℝ := fun y =>
    (g y - S - κ y.2 * a y) - κ y.2 * Function.uncurry v y
  have hA2 : MemLp A (2 : ℝ≥0∞) μ := by
    simpa [A, B, Kψ, μ] using
      lionsSubtractBarrier_testOperatorMemLp U γ ε T hε hLip hU0 hConf κ
        hdata.2.2.1 ψ hψ
  have hψμ : MemLp ψ (⊤ : ℝ≥0∞) μ :=
    hψ.1.1.continuous.memLp_of_hasCompactSupport hψ.1.2
  have hψ2 : MemLp ψ (2 : ℝ≥0∞) μ := hψμ.mono_exponent (by norm_num)
  have hκψ2 : MemLp Kψ (2 : ℝ≥0∞) μ := by
    change MemLp ((fun y : ℝ × GKEK.Phase d => κ y.2) * ψ) (2 : ℝ≥0∞) μ
    exact hκμ.mul hψ2
  have hB2 : MemLp B (2 : ℝ≥0∞) μ := by
    have hEq : B = A - Kψ := by
      funext y
      simp [A, B, Kψ]
    rw [hEq]
    exact hA2.sub hκψ2
  have hvA : Integrable (fun y : ℝ × GKEK.Phase d => Function.uncurry v y * A y) μ :=
    hv2.integrable_mul hA2
  have huA : Integrable (fun y : ℝ × GKEK.Phase d => Function.uncurry u y * A y) μ :=
    hu2.integrable_mul hA2
  have haA : Integrable (fun y : ℝ × GKEK.Phase d => a y * A y) μ :=
    ha2.integrable_mul hA2
  have hvK : Integrable (fun y : ℝ × GKEK.Phase d => Function.uncurry v y * Kψ y) μ :=
    hv2.integrable_mul hκψ2
  have hvB : Integrable (fun y : ℝ × GKEK.Phase d => Function.uncurry v y * B y) μ :=
    hv2.integrable_mul hB2
  have hq2 : MemLp q (2 : ℝ≥0∞) μ := by
    have hconst : MemLp (fun _ : ℝ × GKEK.Phase d => S) (2 : ℝ≥0∞) μ := memLp_const S
    have hκa : MemLp (fun y : ℝ × GKEK.Phase d => κ y.2 * a y)
        (2 : ℝ≥0∞) μ := hκμ.mul ha2
    change MemLp ((fun _ : ℝ × GKEK.Phase d => S) +
      (fun y : ℝ × GKEK.Phase d => κ y.2 * a y)) (2 : ℝ≥0∞) μ
    exact hconst.add hκa
  have hr2 : MemLp r (2 : ℝ≥0∞) μ := by
    have hsource := lionsSubtractBarrier_sourceMemLp U ε T M S hε hLip hU0 hConf
      f g κ u hdata hgraph
    change MemLp (fun y : ℝ × GKEK.Phase d =>
      (g y - S - κ y.2 * (M + y.1 * S)) -
        κ y.2 * (u y.1 y.2 - (M + y.1 * S))) (2 : ℝ≥0∞) μ at hsource
    exact hsource
  have hqψ : Integrable (fun y : ℝ × GKEK.Phase d => q y * ψ y) μ :=
    hq2.integrable_mul hψ2
  have hrψ : Integrable (fun y : ℝ × GKEK.Phase d => r y * ψ y) μ :=
    hr2.integrable_mul hψ2
  let χ : GKEK.Phase d → ℝ := fun x => ψ (0, x)
  have hχtest : GKEK.IsPhaseTest χ :=
    lionsSubtractBarrier_phaseSliceTest ψ hψ.1 0
  have hχμ : MemLp χ (⊤ : ℝ≥0∞) (GKEK.gibbs U ε) :=
    hχtest.1.continuous.memLp_of_hasCompactSupport hχtest.2
  have hχ2 : MemLp χ (2 : ℝ≥0∞) (GKEK.gibbs U ε) :=
    hχμ.mono_exponent (by norm_num)
  have hfχ : Integrable (fun x : GKEK.Phase d => f x * χ x)
      (GKEK.gibbs U ε) := hf2.integrable_mul hχ2
  have hMχ : Integrable (fun x : GKEK.Phase d => M * χ x)
      (GKEK.gibbs U ε) := by
    have hM : MemLp (fun _ : GKEK.Phase d => M)
        (2 : ℝ≥0∞) (GKEK.gibbs U ε) := memLp_const M
    exact hM.integrable_mul hχ2
  have hUprodInt : Integrable
      (fun y : ℝ × GKEK.Phase d => Function.uncurry u y * A y) μ := huA
  have hVprodInt : Integrable
      (fun y : ℝ × GKEK.Phase d => Function.uncurry v y * A y) μ := hvA
  have hAprodInt : Integrable (fun y : ℝ × GKEK.Phase d => a y * A y) μ := haA
  have hKprodInt : Integrable
      (fun y : ℝ × GKEK.Phase d => Function.uncurry v y * Kψ y) μ := hvK
  have hBprodInt : Integrable
      (fun y : ℝ × GKEK.Phase d => Function.uncurry v y * B y) μ := hvB
  have hgψ : Integrable (fun y : ℝ × GKEK.Phase d => g y * ψ y) μ :=
    hgμ2.integrable_mul hψ2
  have hsourceIter :
      (∫ t in Ioo 0 T, ∫ x, g (t, x) * ψ (t, x) ∂GKEK.gibbs U ε ∂volume) =
        ∫ y, g y * ψ y ∂μ := by
    symm
    simpa [μ] using integral_prod (fun y : ℝ × GKEK.Phase d => g y * ψ y) hgψ
  have hUiter :
      (∫ t in Ioo 0 T, ∫ x, u t x * A (t, x) ∂GKEK.gibbs U ε ∂volume) =
        ∫ y, Function.uncurry u y * A y ∂μ := by
    symm
    simpa [μ, A, Function.uncurry] using integral_prod
      (fun y : ℝ × GKEK.Phase d => Function.uncurry u y * A y) hUprodInt
  have hAiter :
      (∫ t in Ioo 0 T, ∫ x, a (t, x) * A (t, x) ∂GKEK.gibbs U ε ∂volume) =
        ∫ y, a y * A y ∂μ := by
    symm
    simpa [μ] using integral_prod (fun y : ℝ × GKEK.Phase d => a y * A y) hAprodInt
  have hBiter :
      (∫ t in Ioo 0 T, ∫ x, v t x * B (t, x) ∂GKEK.gibbs U ε ∂volume) =
        ∫ y, Function.uncurry v y * B y ∂μ := by
    symm
    simpa [μ, Function.uncurry] using integral_prod
      (fun y : ℝ × GKEK.Phase d => Function.uncurry v y * B y) hBprodInt
  have hqiter :
      (∫ t in Ioo 0 T, ∫ x, q (t, x) * ψ (t, x) ∂GKEK.gibbs U ε ∂volume) =
        ∫ y, q y * ψ y ∂μ := by
    symm
    simpa [μ] using integral_prod (fun y : ℝ × GKEK.Phase d => q y * ψ y) hqψ
  have hrIter :
      (∫ t in Ioo 0 T, ∫ x, r (t, x) * ψ (t, x) ∂GKEK.gibbs U ε ∂volume) =
        ∫ y, r y * ψ y ∂μ := by
    symm
    simpa [μ] using integral_prod (fun y : ℝ × GKEK.Phase d => r y * ψ y) hrψ
  have hweakProd :
      ∫ y, Function.uncurry u y * A y ∂μ =
        (∫ y, g y * ψ y ∂μ) + ∫ x, f x * χ x ∂GKEK.gibbs U ε := by
    calc
      _ = ∫ t in Ioo 0 T, ∫ x,
          u t x * (-GKEK.dT ψ (t, x) - GKEK.adjOp U γ ε ψ (t, x) +
            κ x * ψ (t, x)) ∂GKEK.gibbs U ε ∂volume := hUiter.symm
      _ = _ := by
        simpa [A, B, Kψ, GKEK.gibbsAdjointTestOperator] using hweak ψ hψ
      _ = _ := by rw [hsourceIter]
  have hbarrier := lionsSubtractBarrier_barrierWeakForm U γ ε T M S
    hγ hε hT hLip hU0 hConf κ hdata.2.2.1
  have hbarrierProd :
      ∫ y, a y * A y ∂μ =
        (∫ y, q y * ψ y ∂μ) + ∫ x, M * χ x ∂GKEK.gibbs U ε := by
    calc
      _ = ∫ t in Ioo 0 T, ∫ x,
          a (t, x) * (-GKEK.dT ψ (t, x) - GKEK.adjOp U γ ε ψ (t, x) +
            κ x * ψ (t, x)) ∂GKEK.gibbs U ε ∂volume := hAiter.symm
      _ = _ := by
        simpa [A, B, Kψ, a, q, χ, GKEK.gibbsAdjointTestOperator] using hbarrier ψ hψ
      _ = _ := by rw [hqiter]
  have hvAeq :
      ∫ y, Function.uncurry v y * A y ∂μ =
        (∫ y, Function.uncurry u y * A y ∂μ) - ∫ y, a y * A y ∂μ := by
    rw [← integral_sub huA haA]
    apply integral_congr_ae
    filter_upwards [] with y
    simp [v, a, Function.uncurry]
    ring
  have htargetProd :
      (∫ y, Function.uncurry v y * B y ∂μ) =
        (∫ y, r y * ψ y ∂μ) + ∫ x, (f x - M) * χ x ∂GKEK.gibbs U ε := by
    calc
      _ = (∫ y, Function.uncurry v y * A y ∂μ) -
          ∫ y, Function.uncurry v y * Kψ y ∂μ := by
        calc
          _ = ∫ y, Function.uncurry v y * A y -
              Function.uncurry v y * Kψ y ∂μ := by
            apply integral_congr_ae
            filter_upwards [] with y
            dsimp [A, B, Kψ]
            ring
          _ = (∫ y, Function.uncurry v y * A y ∂μ) -
              ∫ y, Function.uncurry v y * Kψ y ∂μ :=
                integral_sub hVprodInt hKprodInt
      _ = (∫ y, Function.uncurry u y * A y ∂μ) -
          (∫ y, a y * A y ∂μ) -
          ∫ y, Function.uncurry v y * Kψ y ∂μ := by rw [hvAeq]
      _ = ((∫ y, g y * ψ y ∂μ) + ∫ x, f x * χ x ∂GKEK.gibbs U ε) -
          ((∫ y, q y * ψ y ∂μ) + ∫ x, M * χ x ∂GKEK.gibbs U ε) -
          ∫ y, Function.uncurry v y * Kψ y ∂μ := by
        rw [hweakProd, hbarrierProd]
      _ = (∫ y, r y * ψ y ∂μ) +
          ∫ x, (f x - M) * χ x ∂GKEK.gibbs U ε := by
        have htraceEq :
            (∫ x, f x * χ x ∂GKEK.gibbs U ε) -
              ∫ x, M * χ x ∂GKEK.gibbs U ε =
            ∫ x, (f x - M) * χ x ∂GKEK.gibbs U ε := by
          rw [← integral_sub hfχ hMχ]
          apply integral_congr_ae
          filter_upwards [] with x
          ring
        have hrIntegral :
            ∫ y, r y * ψ y ∂μ =
              (∫ y, g y * ψ y ∂μ - ∫ y, q y * ψ y ∂μ) -
                ∫ y, Function.uncurry v y * Kψ y ∂μ := by
          calc
            _ = ∫ y, ((g y * ψ y - q y * ψ y) -
                Function.uncurry v y * Kψ y) ∂μ := by
              apply integral_congr_ae
              filter_upwards [] with y
              dsimp [r, q, a, Kψ]
              ring
            _ = (∫ y, (g y * ψ y - q y * ψ y) ∂μ) -
                ∫ y, Function.uncurry v y * Kψ y ∂μ :=
              integral_sub (hgψ.sub hqψ) hvK
            _ = (∫ y, g y * ψ y ∂μ - ∫ y, q y * ψ y ∂μ) -
                ∫ y, Function.uncurry v y * Kψ y ∂μ := by
              rw [integral_sub hgψ hqψ]
        have hscalar :
            ((∫ y, g y * ψ y ∂μ) + ∫ x, f x * χ x ∂GKEK.gibbs U ε) -
              ((∫ y, q y * ψ y ∂μ) + ∫ x, M * χ x ∂GKEK.gibbs U ε) -
              ∫ y, Function.uncurry v y * Kψ y ∂μ =
            (∫ y, r y * ψ y ∂μ) +
              ∫ x, (f x - M) * χ x ∂GKEK.gibbs U ε := by
          calc
            _ = ((∫ y, g y * ψ y ∂μ - ∫ y, q y * ψ y ∂μ) -
                ∫ y, Function.uncurry v y * Kψ y ∂μ) +
                (∫ x, f x * χ x ∂GKEK.gibbs U ε -
                  ∫ x, M * χ x ∂GKEK.gibbs U ε) := by ring
            _ = _ := by rw [← hrIntegral, htraceEq]
        exact hscalar
  have htargetIter :
      (∫ t in Ioo 0 T, ∫ x, v t x * B (t, x)
        ∂GKEK.gibbs U ε ∂volume) =
        (∫ t in Ioo 0 T, ∫ x, r (t, x) * ψ (t, x)
          ∂GKEK.gibbs U ε ∂volume) +
          ∫ x, (f x - M) * ψ (0, x) ∂GKEK.gibbs U ε := by
    rw [hBiter, htargetProd, hrIter]
  have hrfun : r = fun y : ℝ × GKEK.Phase d =>
      (g y - S - κ y.2 * (M + y.1 * S)) -
        κ y.2 * (u y.1 y.2 - (M + y.1 * S)) := by
    funext y
    simp [r, v, a, Function.uncurry]
  rw [hrfun] at htargetIter
  simpa [B, v, GKEK.gibbsAdjointTestOperator] using htargetIter

/-- Shift a Lions weak solution by the upper affine barrier and record its nonpositive data and
absorbed source (the subtract barrier step in the proof of the energy and boundedness estimates for
L² weak solutions). -/
theorem lionsSubtractBarrier {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hweak : GKEK.LionsWeakForm U γ ε T f g κ u) :
    let M := (eLpNorm f ⊤ volume).toReal
    let S := (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal
    ∃ z : ℝ → GKEK.Phase d → ℝ,
      (∀ t x, z t x = u t x - (M + t * S)) ∧
      GKEK.KineticCauchyGraphSpace U ε T z ∧
      MemLp (fun y => (g y - S - κ y.2 * (M + y.1 * S)) - κ y.2 * z y.1 y.2)
        2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) ∧
      GKEK.LionsWeakFormR U γ ε T (fun x => f x - M)
        (fun y => (g y - S - κ y.2 * (M + y.1 * S)) - κ y.2 * z y.1 y.2) z ∧
      (∀ᵐ x ∂GKEK.gibbs U ε, f x - M ≤ 0) ∧
      ∀ᵐ y ∂(volume.restrict (Ioo 0 T ×ˢ Set.univ)),
        g y - S - κ y.2 * (M + y.1 * S) ≤ 0 := by
  dsimp
  let M : ℝ := (eLpNorm f ⊤ volume).toReal
  let S : ℝ := (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal
  let z : ℝ → GKEK.Phase d → ℝ := fun t x => u t x - (M + t * S)
  obtain ⟨G, hu2, hG2, hGweak⟩ := hgraph
  refine ⟨z, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t x
    rfl
  · refine ⟨G, ?_, hG2, ?_⟩
    · change MemLp (Function.uncurry u -
        (fun y : ℝ × GKEK.Phase d => M + y.1 * S)) (2 : ℝ≥0∞)
        ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))
      exact hu2.sub (lionsSubtractBarrierAffineMemLp U ε T M S hε hLip hU0 hConf)
    · change GKEK.HasWeakMomentumGradientSpacetimeOn
        (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))
        (fun y : ℝ × GKEK.Phase d => u y.1 y.2 - (M + y.1 * S)) G
      exact lionsSubtractBarrier_subtractWeakGradient T M S (Function.uncurry u) G hGweak
  · simpa [z, M, S] using
      lionsSubtractBarrier_sourceMemLp U ε T M S hε hLip hU0 hConf
        f g κ u hdata ⟨G, hu2, hG2, hGweak⟩
  · simpa [GKEK.LionsWeakFormR, z, M, S] using
      lionsSubtractBarrier_subtractWeakForm U γ ε T M S hγ hε hT hLip hU0 hConf
        f g κ u hdata ⟨G, hu2, hG2, hGweak⟩ hweak
  · simpa [M] using lionsSubtractBarrier_initial_nonpos U ε hε T f g κ hdata
  · simpa [M, S] using lionsSubtractBarrier_parent_nonpos T f g κ hdata


end GKEK.Internal.Cauchy

end
