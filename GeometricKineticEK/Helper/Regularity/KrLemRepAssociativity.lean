/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrLemGroup
public import GeometricKineticEK.Helper.Regularity.KrLemRepIntegrability
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # Associativity of retarded convolution -/

@[expose] public section

open MeasureTheory
open scoped ContDiff ENNReal Convolution

namespace GKEK.Internal.Regularity

private theorem repAssociativityPhaseQContDiff {d : ℕ} :
    ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.q) := by
  change ContDiff ℝ ∞
    ((WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)) ∘ Prod.snd)
  exact (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).contDiff.comp contDiff_snd

private theorem repAssociativityPhasePContDiff {d : ℕ} :
    ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p) := by
  change ContDiff ℝ ∞
    ((WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)) ∘ Prod.snd)
  exact (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).contDiff.comp contDiff_snd

@[instance_reducible]
private def repAssociativityKolmogorovAddGroup (d : ℕ) :
    AddGroup (ℝ × GKEK.Phase d) := by
  letI repAssociativityAdd : Add (ℝ × GKEK.Phase d) :=
    ⟨fun a b => GKEK.kolmogorovMul b a⟩
  letI repAssociativityZero : Zero (ℝ × GKEK.Phase d) :=
    ⟨(0, GKEK.Phase.mk 0 0)⟩
  letI repAssociativityNeg : Neg (ℝ × GKEK.Phase d) :=
    ⟨GKEK.kolmogorovInv⟩
  exact AddGroup.ofLeftAxioms (fun a b c => by
    change GKEK.kolmogorovMul c (GKEK.kolmogorovMul b a) =
      GKEK.kolmogorovMul (GKEK.kolmogorovMul c b) a
    apply Prod.ext
    · simp only [GKEK.kolmogorovMul]
      ring
    · apply WithLp.ofLp_injective 2
      simp only [GKEK.kolmogorovMul, GKEK.Phase.mk, WithLp.ofLp_toLp]
      apply Prod.ext
      · ext i
        simp [GKEK.Phase.q, GKEK.Phase.p]
        ring_nf
      · ext i
        simp [GKEK.Phase.p]
        ring_nf)
    (fun a => by
      change GKEK.kolmogorovMul a (0, GKEK.Phase.mk 0 0) = a
      apply Prod.ext
      · simp [GKEK.kolmogorovMul]
      · apply WithLp.ofLp_injective 2
        simp only [GKEK.kolmogorovMul, GKEK.Phase.mk, GKEK.Phase.q,
          GKEK.Phase.p, WithLp.ofLp_toLp, add_zero, zero_smul])
    (fun a => by
      change GKEK.kolmogorovMul a (GKEK.kolmogorovInv a) =
        (0, GKEK.Phase.mk 0 0)
      apply Prod.ext
      · simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
      · apply WithLp.ofLp_injective 2
        simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv, GKEK.Phase.mk,
          GKEK.Phase.q, GKEK.Phase.p])

private theorem repAssociativityContinuousPhaseMk {d : ℕ} :
    Continuous (fun x : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk x.1 x.2) := by
  change Continuous (fun x => WithLp.toLp 2 x)
  exact WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)

@[fun_prop]
private theorem repAssociativityContinuousPhaseQ {d : ℕ} :
    Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
  change Continuous (fun z : ℝ × GKEK.Phase d => (WithLp.ofLp z.2).1)
  exact continuous_fst.comp
    ((WithLp.prod_continuous_ofLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd)

@[fun_prop]
private theorem repAssociativityContinuousPhaseP {d : ℕ} :
    Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
  change Continuous (fun z : ℝ × GKEK.Phase d => (WithLp.ofLp z.2).2)
  exact continuous_snd.comp
    ((WithLp.prod_continuous_ofLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd)

private theorem repAssociativityContinuousKolmogorovAdd {d : ℕ} :
    Continuous (fun z : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      GKEK.kolmogorovMul z.2 z.1) := by
  have ht : Continuous (fun z : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      z.2.1 + z.1.1) := by fun_prop
  have hq : Continuous (fun z : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      z.2.2.q + z.1.2.q + z.1.1 • z.2.2.p) := by
    let _ : TopologicalSpace (ℝ × GKEK.Phase d) := inferInstance
    have h₂ : Continuous (fun z : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) => z.2) :=
      continuous_snd
    have h₁ : Continuous (fun z : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) => z.1) :=
      continuous_fst
    have hq₂ : Continuous (fun z : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
        z.2.2.q) := repAssociativityContinuousPhaseQ.comp h₂
    have hq₁ : Continuous (fun z : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
        z.1.2.q) := repAssociativityContinuousPhaseQ.comp h₁
    have hp₂ : Continuous (fun z : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
        z.2.2.p) := repAssociativityContinuousPhaseP.comp h₂
    have ht₁ : Continuous (fun z : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
        z.1.1) := continuous_fst.comp h₁
    exact (hq₂.add hq₁).add (ht₁.smul hp₂)
  have hp : Continuous (fun z : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      z.2.2.p + z.1.2.p) := by
    let _ : TopologicalSpace (ℝ × GKEK.Phase d) := inferInstance
    have h₂ : Continuous (fun z : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) => z.2) :=
      continuous_snd
    have h₁ : Continuous (fun z : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) => z.1) :=
      continuous_fst
    have hp₂ : Continuous (fun z : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
        z.2.2.p) := repAssociativityContinuousPhaseP.comp h₂
    have hp₁ : Continuous (fun z : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
        z.1.2.p) := repAssociativityContinuousPhaseP.comp h₁
    convert hp₂.add hp₁ using 1
  change Continuous (fun z : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
    (z.2.1 + z.1.1, GKEK.Phase.mk
      (z.2.2.q + z.1.2.q + z.1.1 • z.2.2.p) (z.2.2.p + z.1.2.p)))
  exact ht.prodMk (repAssociativityContinuousPhaseMk.comp (hq.prodMk hp))

private theorem repAssociativityContinuousKolmogorovInv {d : ℕ} :
    Continuous (GKEK.kolmogorovInv : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d) := by
  have ht : Continuous (fun z : ℝ × GKEK.Phase d => -z.1) := by fun_prop
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => -z.2.q + z.1 • z.2.p) := by
    fun_prop
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => -z.2.p) := by fun_prop
  change Continuous (fun z : ℝ × GKEK.Phase d => (-z.1,
    GKEK.Phase.mk (-z.2.q + z.1 • z.2.p) (-z.2.p)))
  exact ht.prodMk (repAssociativityContinuousPhaseMk.comp (hq.prodMk hp))

private instance instRepAssociativityUnderlyingVolumeHaar {d : ℕ} :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × GKEK.Phase d)) := by
  rw [Measure.volume_eq_prod]
  exact Measure.prod.instIsAddHaarMeasure _ _

private theorem repAssociativity_lintegral_comp_of_jacobian {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d)
    (hfbij : Function.Bijective f) (hfsmooth : ContDiff ℝ ∞ f)
    (hfdet : ∀ x, |LinearMap.det (fderiv ℝ f x).toLinearMap| = 1)
    (g : ℝ × GKEK.Phase d → ℝ≥0∞) (_hg : Measurable g) :
    ∫⁻ x, g (f x) ∂volume = ∫⁻ x, g x ∂volume := by
  have hfderiv (x : ℝ × GKEK.Phase d) :
      HasFDerivWithinAt f (fderiv ℝ f x) Set.univ x := by
    exact ((hfsmooth.differentiable (by simp)).differentiableAt.hasFDerivAt).hasFDerivWithinAt
  have hfdet' (x : ℝ × GKEK.Phase d) :
      ENNReal.ofReal |(fderiv ℝ f x).det| = 1 := by
    simpa using congrArg ENNReal.ofReal (hfdet x)
  have himage : f '' (Set.univ : Set (ℝ × GKEK.Phase d)) = Set.univ :=
    Set.image_univ_of_surjective hfbij.2
  have hcv := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := volume) (s := Set.univ) (f := f)
    (f' := fun x => fderiv ℝ f x)
    MeasurableSet.univ (fun x _ => hfderiv x)
    (fun x _ y _ hxy => hfbij.1 hxy) g
  rw [himage] at hcv
  simpa only [setLIntegral_univ, hfdet', one_mul] using hcv.symm

private theorem repAssociativityMeasurePreserving {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d)
    (hfbij : Function.Bijective f) (hfsmooth : ContDiff ℝ ∞ f)
    (hfdet : ∀ x, |LinearMap.det (fderiv ℝ f x).toLinearMap| = 1) :
    MeasurePreserving f (volume : Measure (ℝ × GKEK.Phase d)) volume := by
  have hfmeas : Measurable f := hfsmooth.continuous.measurable
  refine ⟨hfmeas, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hfmeas hs]
  let k : ℝ × GKEK.Phase d → ℝ≥0∞ := s.indicator fun _ => 1
  have hk : Measurable k := measurable_const.indicator hs
  have hchange := repAssociativity_lintegral_comp_of_jacobian f hfbij hfsmooth hfdet k hk
  have hpreimage : (fun x => k (f x)) =
      ((f ⁻¹' s).indicator fun _ => (1 : ℝ≥0∞)) := by
    classical
    funext x
    change (if f x ∈ s then (1 : ℝ≥0∞) else 0) =
      if f x ∈ s then 1 else 0
    rfl
  have hleft : (∫⁻ x, k (f x) ∂volume) = volume (f ⁻¹' s) := by
    rw [hpreimage, lintegral_indicator (hs.preimage hfmeas)]
    simp
  have hright : (∫⁻ x, k x ∂volume) = volume s := by
    simp [k, hs]
  rw [hleft, hright] at hchange
  exact hchange

private theorem repAssociativityMapAddRight {d : ℕ} (a : ℝ × GKEK.Phase d) :
    Measure.map (fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul a z) volume = volume := by
  have hJ := (GKEK.Internal.Regularity.group a (fun _ => 0) (fun _ => 0)
    measurable_const measurable_const (fun _ => 0) contDiff_const).1
  exact (repAssociativityMeasurePreserving
    (fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul a z)
    hJ.1 hJ.2.2.2.1 (fun z => (hJ.2.2.2.2.2.2 z).1)).map_eq

private theorem repAssociativityMapAddLeft {d : ℕ} (a : ℝ × GKEK.Phase d) :
    Measure.map (fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul z a) volume = volume := by
  have hJ := (GKEK.Internal.Regularity.group a (fun _ => 0) (fun _ => 0)
    measurable_const measurable_const (fun _ => 0) contDiff_const).1
  exact (repAssociativityMeasurePreserving
    (fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul z a)
    hJ.2.1 hJ.2.2.2.2.1 (fun z => (hJ.2.2.2.2.2.2 z).2.1)).map_eq

private theorem repAssociativityMapNeg {d : ℕ} :
    Measure.map (GKEK.kolmogorovInv : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d) volume = volume := by
  have hJ := (GKEK.Internal.Regularity.group (d := d) (0, GKEK.Phase.mk 0 0)
    (fun _ => 0) (fun _ => 0) measurable_const measurable_const (fun _ => 0)
    contDiff_const).1
  exact (repAssociativityMeasurePreserving
    (GKEK.kolmogorovInv : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d)
    hJ.2.2.1 hJ.2.2.2.2.2.1 (fun z => (hJ.2.2.2.2.2.2 z).2.2)).map_eq

private instance instRepAssociativityAdd {d : ℕ} : Add (ℝ × GKEK.Phase d) :=
  ⟨fun a b => GKEK.kolmogorovMul b a⟩

private instance instRepAssociativityZero {d : ℕ} : Zero (ℝ × GKEK.Phase d) :=
  ⟨(0, GKEK.Phase.mk 0 0)⟩

private instance instRepAssociativityNeg {d : ℕ} : Neg (ℝ × GKEK.Phase d) :=
  ⟨GKEK.kolmogorovInv⟩

private instance instRepAssociativitySub {d : ℕ} : Sub (ℝ × GKEK.Phase d) :=
  ⟨fun a b => GKEK.kolmogorovMul (GKEK.kolmogorovInv b) a⟩

private instance instRepAssociativityAddGroup {d : ℕ} :
    AddGroup (ℝ × GKEK.Phase d) := repAssociativityKolmogorovAddGroup d

private instance instRepAssociativityContinuousAdd {d : ℕ} :
    ContinuousAdd (ℝ × GKEK.Phase d) :=
  ⟨repAssociativityContinuousKolmogorovAdd⟩

private instance instRepAssociativityContinuousNeg {d : ℕ} :
    ContinuousNeg (ℝ × GKEK.Phase d) :=
  ⟨repAssociativityContinuousKolmogorovInv⟩

private instance instRepAssociativityTopologicalAddGroup {d : ℕ} :
    IsTopologicalAddGroup (ℝ × GKEK.Phase d) := ⟨⟩

private instance instRepAssociativityMeasurableAdd₂ {d : ℕ} :
    MeasurableAdd₂ (ℝ × GKEK.Phase d) :=
  ⟨repAssociativityContinuousKolmogorovAdd.measurable⟩

private instance instRepAssociativityMeasurableNeg {d : ℕ} :
    MeasurableNeg (ℝ × GKEK.Phase d) :=
  ⟨repAssociativityContinuousKolmogorovInv.measurable⟩

private instance instRepAssociativityRightInvariant {d : ℕ} :
    MeasureTheory.Measure.IsAddRightInvariant (volume : Measure (ℝ × GKEK.Phase d)) :=
  ⟨fun a => repAssociativityMapAddRight a⟩

private instance instRepAssociativityLeftInvariant {d : ℕ} :
    MeasureTheory.Measure.IsAddLeftInvariant (volume : Measure (ℝ × GKEK.Phase d)) :=
  ⟨fun a => repAssociativityMapAddLeft a⟩

private instance instRepAssociativityNegInvariant {d : ℕ} :
    MeasureTheory.Measure.IsNegInvariant (volume : Measure (ℝ × GKEK.Phase d)) := by
  constructor
  exact repAssociativityMapNeg (d := d)

private theorem repAssociativityCompactTimeBounds {d : ℕ}
    {K : Set (ℝ × GKEK.Phase d)} (hK : IsCompact K) :
    ∃ b T : ℝ, ∀ z ∈ K, b ≤ z.1 ∧ z.1 ≤ T := by
  have htime : IsCompact (Prod.fst '' K) := hK.image continuous_fst
  obtain ⟨b, hb⟩ := htime.bddBelow
  obtain ⟨T, hT⟩ := htime.bddAbove
  refine ⟨b, T, ?_⟩
  intro z hz
  have hzimg : z.1 ∈ Prod.fst '' K := ⟨z, hz, rfl⟩
  constructor
  · exact hb hzimg
  · exact hT hzimg

private theorem repAssociativityCompactSupportTimeLowerBound {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] {f : ℝ × GKEK.Phase d → E} (hf : HasCompactSupport f) :
    ∃ b : ℝ, ∀ z ∈ Function.support f, b ≤ z.1 := by
  obtain ⟨b, _, hb⟩ := repAssociativityCompactTimeBounds hf
  refine ⟨b, ?_⟩
  intro z hz
  exact (hb z (subset_closure hz)).1

private theorem repAssociativityContinuousCompactBound {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖f z‖ ≤ C := by
  obtain ⟨C, hC⟩ := hfc.bddAbove_image hf.norm.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro z
  by_cases hz : z ∈ tsupport f
  · exact (hC ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  · have hz0 : f z = 0 := by
      by_contra hne
      apply hz
      exact subset_closure (by change f z ≠ 0; exact hne)
    simp [hz0]

private theorem repAssociativityKernelMeasurable {d : ℕ} :
    Measurable (fun z : ℝ × GKEK.Phase d =>
      GKEK.Internal.Regularity.retardedKernel z.1 z.2) := by
  have hEq : (fun z : ℝ × GKEK.Phase d =>
      GKEK.Internal.Regularity.retardedKernel z.1 z.2) = fun z =>
      if 0 < z.1 then
        Real.exp (Real.log (3 / (4 * Real.pi ^ 2 * z.1 ^ 4)) * ((d : ℝ) / 2)) *
          Real.exp (-(3 * ‖z.2.q - (z.1 / 2) • z.2.p‖ ^ 2 / z.1 ^ 3 +
            ‖z.2.p‖ ^ 2 / (4 * z.1))) else 0 := by
    funext z
    by_cases ht : 0 < z.1
    · simp [retardedKernel, ht, Real.rpow_def_of_pos (by positivity :
        0 < 3 / (4 * Real.pi ^ 2 * z.1 ^ 4))]
    · simp [retardedKernel, ht]
  rw [hEq]
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
  have hq : Measurable (fun z : ℝ × GKEK.Phase d => z.2.q) :=
    repAssociativityContinuousPhaseQ.measurable
  have hp : Measurable (fun z : ℝ × GKEK.Phase d => z.2.p) :=
    repAssociativityContinuousPhaseP.measurable
  fun_prop

private theorem repAssociativityKernelContDiffOn {d : ℕ} :
    ContDiffOn ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      GKEK.Internal.Regularity.retardedKernel z.1 z.2) {z | 0 < z.1} := by
  have hformula : ContDiffOn ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      Real.rpow (3 / (4 * Real.pi ^ 2 * z.1 ^ 4)) ((d : ℝ) / 2) *
        Real.exp (-(3 * ‖z.2.q - (z.1 / 2) • z.2.p‖ ^ 2 / z.1 ^ 3 +
          ‖z.2.p‖ ^ 2 / (4 * z.1)))) {z | 0 < z.1} := by
    let base : ℝ × GKEK.Phase d → ℝ := fun z => 3 / (4 * Real.pi ^ 2 * z.1 ^ 4)
    have hb : ContDiffOn ℝ ∞ base {z | 0 < z.1} := by
      dsimp [base]
      have hd : ContDiffOn ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
          4 * Real.pi ^ 2 * z.1 ^ 4) {z | 0 < z.1} := by fun_prop
      have hd0 : ∀ z ∈ {z : ℝ × GKEK.Phase d | 0 < z.1},
          4 * Real.pi ^ 2 * z.1 ^ 4 ≠ 0 := by
        intro z hz
        have ht : 0 < z.1 := hz
        positivity
      exact contDiffOn_const.div hd hd0
    have hbase : ∀ z ∈ {z : ℝ × GKEK.Phase d | 0 < z.1}, base z ≠ 0 := by
      intro z hz
      dsimp [base]
      have ht : 0 < z.1 := hz
      positivity
    have hp := hb.rpow_const_of_ne (p := (d : ℝ) / 2) hbase
    let qshift : ℝ × GKEK.Phase d → GKEK.Pos d :=
      fun z => z.2.q - (z.1 / 2) • z.2.p
    have hqshift : ContDiffOn ℝ ∞ qshift {z | 0 < z.1} := by
      have htHalf : ContDiffOn ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.1 / 2)
          {z | 0 < z.1} := (contDiff_fst.div_const 2).contDiffOn
      exact (repAssociativityPhaseQContDiff.contDiffOn.sub
        (htHalf.smul repAssociativityPhasePContDiff.contDiffOn))
    have hqnorm : ContDiffOn ℝ ∞ (fun z : ℝ × GKEK.Phase d => ‖qshift z‖ ^ 2)
        {z | 0 < z.1} := (contDiff_norm_sq ℝ).comp_contDiffOn hqshift
    have hpnorm : ContDiffOn ℝ ∞ (fun z : ℝ × GKEK.Phase d => ‖z.2.p‖ ^ 2)
        {z | 0 < z.1} :=
      (contDiff_norm_sq ℝ).comp_contDiffOn
        repAssociativityPhasePContDiff.contDiffOn
    have ht3 : ContDiffOn ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.1 ^ 3)
        {z | 0 < z.1} := by fun_prop
    have ht3ne : ∀ z ∈ {z : ℝ × GKEK.Phase d | 0 < z.1}, z.1 ^ 3 ≠ 0 := by
      intro z hz
      have ht : 0 < z.1 := hz
      positivity
    have ht4 : ContDiffOn ℝ ∞ (fun z : ℝ × GKEK.Phase d => 4 * z.1)
        {z | 0 < z.1} := by fun_prop
    have ht4ne : ∀ z ∈ {z : ℝ × GKEK.Phase d | 0 < z.1}, 4 * z.1 ≠ 0 := by
      intro z hz
      have ht : 0 < z.1 := hz
      positivity
    have htermQ : ContDiffOn ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
        (3 * ‖qshift z‖ ^ 2) / z.1 ^ 3) {z | 0 < z.1} := by
      exact (contDiffOn_const.mul hqnorm).div ht3 ht3ne
    have htermP : ContDiffOn ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
        ‖z.2.p‖ ^ 2 / (4 * z.1)) {z | 0 < z.1} := hpnorm.div ht4 ht4ne
    have he : ContDiffOn ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
        Real.exp (-(3 * ‖z.2.q - (z.1 / 2) • z.2.p‖ ^ 2 / z.1 ^ 3 +
          ‖z.2.p‖ ^ 2 / (4 * z.1)))) {z | 0 < z.1} := by
      have hsum : ContDiffOn ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
          (3 * ‖qshift z‖ ^ 2) / z.1 ^ 3 + ‖z.2.p‖ ^ 2 / (4 * z.1))
          {z | 0 < z.1} := htermQ.add htermP
      convert hsum.neg.exp using 1
    convert hp.mul he using 1
  refine hformula.congr ?_
  intro z hz
  have ht : 0 < z.1 := hz
  simp [GKEK.Internal.Regularity.retardedKernel, ht]

private def repAssociativityPhasePairLinear {d : ℕ}
    (A B : GKEK.Pos d →L[ℝ] GKEK.Pos d) : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm :
    GKEK.Pos d × GKEK.Pos d →L[ℝ] GKEK.Phase d).comp (A.prod B)

private theorem repAssociativityPhasePairLinear_apply {d : ℕ}
    (A B : GKEK.Pos d →L[ℝ] GKEK.Pos d) (v : GKEK.Pos d) :
    repAssociativityPhasePairLinear A B v = GKEK.Phase.mk (A v) (B v) := rfl

private def repAssociativityPhaseQInjection {d : ℕ} :
    GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  repAssociativityPhasePairLinear (1 : GKEK.Pos d →L[ℝ] GKEK.Pos d) 0

private def repAssociativityPhasePInjection {d : ℕ} :
    GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  repAssociativityPhasePairLinear 0 (1 : GKEK.Pos d →L[ℝ] GKEK.Pos d)

private theorem repAssociativityQInjectionAdd {d : ℕ} (x p : GKEK.Pos d) :
    repAssociativityPhaseQInjection x + GKEK.Phase.mk 0 p = GKEK.Phase.mk x p := by
  apply WithLp.ofLp_injective
  simp [repAssociativityPhaseQInjection, repAssociativityPhasePairLinear_apply,
    GKEK.Phase.mk, WithLp.ofLp_add]

private theorem repAssociativityPInjectionAdd {d : ℕ} (q x : GKEK.Pos d) :
    repAssociativityPhasePInjection x + GKEK.Phase.mk q 0 = GKEK.Phase.mk q x := by
  apply WithLp.ofLp_injective
  simp [repAssociativityPhasePInjection, repAssociativityPhasePairLinear_apply,
    GKEK.Phase.mk, WithLp.ofLp_add]

private theorem repAssociativityFderivAffineCompApply {E F H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (g : F → H) (L : E →L[ℝ] F) (a : F) (x v : E)
    (hg : DifferentiableAt ℝ g (L x + a)) :
    fderiv ℝ (fun u => g (L u + a)) x v = fderiv ℝ g (L x + a) (L v) := by
  have hA : HasFDerivAt (fun u : E => L u + a) L x :=
    (L.hasFDerivAt (x := x)).add_const a
  rw [show (fun u : E => g (L u + a)) = g ∘ (fun u => L u + a) by rfl,
    fderiv_comp x hg hA.differentiableAt, hA.fderiv]
  rfl

private theorem repAssociativityQSliceFderiv {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (f : GKEK.Phase d → H)
    (q p v : GKEK.Pos d) (hf : DifferentiableAt ℝ f (GKEK.Phase.mk q p)) :
    fderiv ℝ (fun x : GKEK.Pos d => f (GKEK.Phase.mk x p)) q v =
      fderiv ℝ f (GKEK.Phase.mk q p) (GKEK.Phase.mk v 0) := by
  let a : GKEK.Phase d := GKEK.Phase.mk 0 p
  have hpoint : repAssociativityPhaseQInjection q + a = GKEK.Phase.mk q p := by
    simpa [a] using repAssociativityQInjectionAdd q p
  have hfun : (fun x : GKEK.Pos d => f (GKEK.Phase.mk x p)) =
      fun x => f (repAssociativityPhaseQInjection x + a) := by
    funext x
    rw [repAssociativityQInjectionAdd]
  rw [hfun]
  have hf' : DifferentiableAt ℝ f (repAssociativityPhaseQInjection q + a) := by
    rw [hpoint]
    exact hf
  rw [repAssociativityFderivAffineCompApply f repAssociativityPhaseQInjection a q v hf', hpoint]
  change fderiv ℝ f (GKEK.Phase.mk q p) (repAssociativityPhaseQInjection v) = _
  simp [repAssociativityPhaseQInjection, repAssociativityPhasePairLinear_apply]

private theorem repAssociativityPSliceFderiv {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (f : GKEK.Phase d → H)
    (q p v : GKEK.Pos d) (hf : DifferentiableAt ℝ f (GKEK.Phase.mk q p)) :
    fderiv ℝ (fun x : GKEK.Pos d => f (GKEK.Phase.mk q x)) p v =
      fderiv ℝ f (GKEK.Phase.mk q p) (GKEK.Phase.mk 0 v) := by
  let a : GKEK.Phase d := GKEK.Phase.mk q 0
  have hpoint : repAssociativityPhasePInjection p + a = GKEK.Phase.mk q p := by
    simpa [a] using repAssociativityPInjectionAdd q p
  have hfun : (fun x : GKEK.Pos d => f (GKEK.Phase.mk q x)) =
      fun x => f (repAssociativityPhasePInjection x + a) := by
    funext x
    rw [repAssociativityPInjectionAdd]
  rw [hfun]
  have hf' : DifferentiableAt ℝ f (repAssociativityPhasePInjection p + a) := by
    rw [hpoint]
    exact hf
  rw [repAssociativityFderivAffineCompApply f repAssociativityPhasePInjection a p v hf', hpoint]
  change fderiv ℝ f (GKEK.Phase.mk q p) (repAssociativityPhasePInjection v) = _
  simp [repAssociativityPhasePInjection, repAssociativityPhasePairLinear_apply]

private theorem repAssociativityGradientCoordinateEq {d : ℕ}
    (f : GKEK.Pos d → ℝ) (x : GKEK.Pos d) (i : Fin d) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  calc
    gradient f x i = inner ℝ (gradient f x) (EuclideanSpace.single i 1) := by
      rw [EuclideanSpace.inner_single_right]
      simp
    _ = fderiv ℝ f x (EuclideanSpace.single i 1) := inner_gradient_left

private theorem repAssociativityKernelPhaseDerivativeContDiffOn {d : ℕ} :
    ContDiffOn ℝ 0
      (fun z : ℝ × GKEK.Phase d =>
        fderiv ℝ (fun x : GKEK.Phase d =>
          GKEK.Internal.Regularity.retardedKernel z.1 x) z.2)
      {z | 0 < z.1} := by
  let f : ℝ → GKEK.Phase d → ℝ := fun t x =>
    GKEK.Internal.Regularity.retardedKernel t x
  have hG : ContDiffOn ℝ ∞ (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.univ) := by
    change ContDiffOn ℝ ∞
      (fun z : ℝ × GKEK.Phase d =>
        GKEK.Internal.Regularity.retardedKernel z.1 z.2)
      (Set.Ioi 0 ×ˢ Set.univ)
    apply repAssociativityKernelContDiffOn.mono
    intro z hz
    exact hz.1
  have hG1 : ContDiffOn ℝ (1 : ℕ∞ω) (Function.uncurry f)
      (Set.Ioi 0 ×ˢ Set.univ) := hG.of_le (by norm_num)
  have hD := hG1.fderiv_right isOpen_univ (n := 0)
  have hsub : {z : ℝ × GKEK.Phase d | 0 < z.1} ⊆ Set.Ioi 0 ×ˢ Set.univ := by
    intro z hz
    exact ⟨hz, Set.mem_univ _⟩
  exact hD.mono hsub

private noncomputable def repAssociativityQDirection {d : ℕ} (i : Fin d) :
    GKEK.Phase d := GKEK.Phase.mk (EuclideanSpace.single i 1) 0

private noncomputable def repAssociativityPDirection {d : ℕ} (i : Fin d) :
    GKEK.Phase d := GKEK.Phase.mk 0 (EuclideanSpace.single i 1)

private theorem repAssociativityGradQCoordinate {d : ℕ}
    {z : ℝ × GKEK.Phase d} (ht : 0 < z.1) (i : Fin d) :
    GKEK.gradQ (fun w => GKEK.Internal.Regularity.retardedKernel w.1 w.2) z i =
      fderiv ℝ (fun x : GKEK.Phase d =>
        GKEK.Internal.Regularity.retardedKernel z.1 x) z.2
        (repAssociativityQDirection i) := by
  change gradient (fun q =>
    GKEK.Internal.Regularity.retardedKernel z.1 (GKEK.Phase.mk q z.2.p)) z.2.q i = _
  rw [repAssociativityGradientCoordinateEq]
  exact repAssociativityQSliceFderiv _ z.2.q z.2.p (EuclideanSpace.single i 1)
    ((kernelSmooth (t := z.1) ht).contDiffAt.differentiableAt (by norm_num))

private theorem repAssociativityGradPCoordinate {d : ℕ}
    {z : ℝ × GKEK.Phase d} (ht : 0 < z.1) (i : Fin d) :
    GKEK.gradP (fun w => GKEK.Internal.Regularity.retardedKernel w.1 w.2) z i =
      fderiv ℝ (fun x : GKEK.Phase d =>
        GKEK.Internal.Regularity.retardedKernel z.1 x) z.2
        (repAssociativityPDirection i) := by
  change gradient (fun p =>
    GKEK.Internal.Regularity.retardedKernel z.1 (GKEK.Phase.mk z.2.q p)) z.2.p i = _
  rw [repAssociativityGradientCoordinateEq]
  exact repAssociativityPSliceFderiv _ z.2.q z.2.p (EuclideanSpace.single i 1)
    ((kernelSmooth (t := z.1) ht).contDiffAt.differentiableAt (by norm_num))

private theorem repAssociativityGradQContinuousOn {d : ℕ} :
    ContinuousOn (fun z : ℝ × GKEK.Phase d =>
      GKEK.gradQ (fun w => GKEK.Internal.Regularity.retardedKernel w.1 w.2) z)
      {z | 0 < z.1} := by
  have hcoord (i : Fin d) : ContinuousOn
      (fun z : ℝ × GKEK.Phase d =>
        GKEK.gradQ (fun w => GKEK.Internal.Regularity.retardedKernel w.1 w.2) z i)
      {z | 0 < z.1} := by
    have hEval := repAssociativityKernelPhaseDerivativeContDiffOn.clm_apply
      (contDiffOn_const : ContDiffOn ℝ 0
        (fun _ : ℝ × GKEK.Phase d => repAssociativityQDirection i) {z | 0 < z.1})
    have hEvalCont : ContinuousOn (fun z : ℝ × GKEK.Phase d =>
        fderiv ℝ (fun x : GKEK.Phase d =>
          GKEK.Internal.Regularity.retardedKernel z.1 x) z.2
          (repAssociativityQDirection i)) {z | 0 < z.1} := by
      simpa using hEval.continuousOn
    apply hEvalCont.congr
    intro z hz
    exact repAssociativityGradQCoordinate hz i
  have hcoords := continuousOn_pi.mpr hcoord
  have htoLp :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp_continuousOn hcoords
  have hEq : (fun z : ℝ × GKEK.Phase d =>
      GKEK.gradQ (fun w => GKEK.Internal.Regularity.retardedKernel w.1 w.2) z) =
      fun z => WithLp.toLp 2 (fun i : Fin d =>
        GKEK.gradQ (fun w => GKEK.Internal.Regularity.retardedKernel w.1 w.2) z i) := by
    funext z
    apply WithLp.ofLp_injective
    rfl
  rw [hEq]
  exact htoLp

private theorem repAssociativityGradPContinuousOn {d : ℕ} :
    ContinuousOn (fun z : ℝ × GKEK.Phase d =>
      GKEK.gradP (fun w => GKEK.Internal.Regularity.retardedKernel w.1 w.2) z)
      {z | 0 < z.1} := by
  have hcoord (i : Fin d) : ContinuousOn
      (fun z : ℝ × GKEK.Phase d =>
        GKEK.gradP (fun w => GKEK.Internal.Regularity.retardedKernel w.1 w.2) z i)
      {z | 0 < z.1} := by
    have hEval := repAssociativityKernelPhaseDerivativeContDiffOn.clm_apply
      (contDiffOn_const : ContDiffOn ℝ 0
        (fun _ : ℝ × GKEK.Phase d => repAssociativityPDirection i) {z | 0 < z.1})
    have hEvalCont : ContinuousOn (fun z : ℝ × GKEK.Phase d =>
        fderiv ℝ (fun x : GKEK.Phase d =>
          GKEK.Internal.Regularity.retardedKernel z.1 x) z.2
          (repAssociativityPDirection i)) {z | 0 < z.1} := by
      simpa using hEval.continuousOn
    apply hEvalCont.congr
    intro z hz
    exact repAssociativityGradPCoordinate hz i
  have hcoords := continuousOn_pi.mpr hcoord
  have htoLp :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp_continuousOn hcoords
  have hEq : (fun z : ℝ × GKEK.Phase d =>
      GKEK.gradP (fun w => GKEK.Internal.Regularity.retardedKernel w.1 w.2) z) =
      fun z => WithLp.toLp 2 (fun i : Fin d =>
        GKEK.gradP (fun w => GKEK.Internal.Regularity.retardedKernel w.1 w.2) z i) := by
    funext z
    apply WithLp.ofLp_injective
    rfl
  rw [hEq]
  exact htoLp

private theorem repAssociativityK₁ContinuousOn {d : ℕ} :
    ContinuousOn (fun z : ℝ × GKEK.Phase d =>
      z.1 • GKEK.gradQ (fun w => GKEK.Internal.Regularity.retardedKernel w.1 w.2) z +
        GKEK.gradP (fun w => GKEK.Internal.Regularity.retardedKernel w.1 w.2) z)
      {z | 0 < z.1} := by
  exact (continuous_fst.continuousOn.smul repAssociativityGradQContinuousOn).add
    repAssociativityGradPContinuousOn

private theorem repAssociativityK₁ZeroOfTimeNonpos {d : ℕ}
    (z : ℝ × GKEK.Phase d) (ht : z.1 ≤ 0) :
    z.1 • GKEK.gradQ (fun w => GKEK.Internal.Regularity.retardedKernel w.1 w.2) z +
      GKEK.gradP (fun w => GKEK.Internal.Regularity.retardedKernel w.1 w.2) z = 0 := by
  simp [GKEK.gradQ, GKEK.gradP, GKEK.Internal.Regularity.retardedKernel,
    not_lt.mpr ht, gradient]

private theorem repAssociativityK₁Measurable {d : ℕ} :
    Measurable (fun z : ℝ × GKEK.Phase d =>
      z.1 • GKEK.gradQ (fun w => GKEK.Internal.Regularity.retardedKernel w.1 w.2) z +
        GKEK.gradP (fun w => GKEK.Internal.Regularity.retardedKernel w.1 w.2) z) := by
  let s : Set (ℝ × GKEK.Phase d) := {z | 0 < z.1}
  let k : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    z.1 • GKEK.gradQ (fun w => GKEK.Internal.Regularity.retardedKernel w.1 w.2) z +
      GKEK.gradP (fun w => GKEK.Internal.Regularity.retardedKernel w.1 w.2) z
  have hEq : k = s.piecewise k 0 := by
    funext z
    by_cases hz : z ∈ s
    · simp [s, hz]
    · have ht : z.1 ≤ 0 := not_lt.mp hz
      simp [s, hz, k, repAssociativityK₁ZeroOfTimeNonpos z ht]
  change Measurable k
  rw [hEq]
  apply ContinuousOn.measurable_piecewise
  · exact repAssociativityK₁ContinuousOn
  · exact continuousOn_const
  · exact measurableSet_lt measurable_const measurable_fst

private noncomputable def repAssociativityK₁ {d : ℕ} (G : ℝ × GKEK.Phase d → ℝ) :
    ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
  z.1 • GKEK.gradQ G z + GKEK.gradP G z

private theorem repAssociativityMeasurePreservingSub {d : ℕ}
    (z : ℝ × GKEK.Phase d) :
    MeasurePreserving (fun x : ℝ × GKEK.Phase d => z - x) volume volume := by
  have hJ := (GKEK.Internal.Regularity.group z (fun _ => 0) (fun _ => 0)
    measurable_const measurable_const (fun _ => 0) contDiff_const).1
  have hNeg := repAssociativityMeasurePreserving
    (GKEK.kolmogorovInv : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d)
    hJ.2.2.1 hJ.2.2.2.2.2.1 (fun x => (hJ.2.2.2.2.2.2 x).2.2)
  have hLeft := repAssociativityMeasurePreserving
    (fun x : ℝ × GKEK.Phase d => GKEK.kolmogorovMul x z)
    hJ.2.1 hJ.2.2.2.2.1 (fun x => (hJ.2.2.2.2.2.2 x).2.1)
  have hComp := hLeft.comp hNeg
  convert hComp using 1
  funext x
  rfl

private theorem repAssociativityKernelTailIntegrable {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] (K : ℝ × GKEK.Phase d → E)
    (z : ℝ × GKEK.Phase d) (b : ℝ)
    (hband : IntegrableOn (fun w => ‖K w‖)
      {w : ℝ × GKEK.Phase d | 0 < w.1 ∧ w.1 ≤ z.1 - b} volume)
    (hzero : ∀ w, w.1 ≤ 0 → K w = 0) :
    Integrable (Set.indicator {x : ℝ × GKEK.Phase d | b ≤ x.1}
      (fun x => ‖K (z - x)‖)) volume := by
  let band : Set (ℝ × GKEK.Phase d) := {w | 0 < w.1 ∧ w.1 ≤ z.1 - b}
  have hbandMeas : MeasurableSet band := by
    dsimp [band]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  have hbandInd : Integrable (Set.indicator band (fun w => ‖K w‖)) volume :=
    hband.integrable_indicator hbandMeas
  have hcomp : Integrable (fun x : ℝ × GKEK.Phase d =>
      Set.indicator band (fun w => ‖K w‖) (z - x)) volume :=
    (repAssociativityMeasurePreservingSub z).integrable_comp_of_integrable hbandInd
  have heq : (fun x : ℝ × GKEK.Phase d =>
      Set.indicator band (fun w => ‖K w‖) (z - x)) =
      Set.indicator {x : ℝ × GKEK.Phase d | b ≤ x.1}
        (fun x => ‖K (z - x)‖) := by
    funext x
    have htime : (z - x).1 = z.1 - x.1 := by
      change -x.1 + z.1 = z.1 - x.1
      ring
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases hx : b ≤ x.1
    · by_cases ht : 0 < (z - x).1
      · have hle : (z - x).1 ≤ z.1 - b := by rw [htime]; linarith
        have hmem : z - x ∈ band := ⟨ht, hle⟩
        simp [hmem, hx]
      · have hnot : z - x ∉ band := by
          rintro ⟨hpos, _⟩
          exact ht hpos
        have hz : K (z - x) = 0 := hzero (z - x) (le_of_not_gt ht)
        simp [hnot, hx, hz]
    · have hnot : z - x ∉ band := by
        rintro ⟨_, hle⟩
        rw [htime] at hle
        linarith
      simp [hnot, hx]
  exact hcomp.congr (Filter.Eventually.of_forall fun x => congrFun heq x)

private theorem repAssociativityScalarTripleIntegrable {d : ℕ}
    (ρ h : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hh : Integrable h) (hρmeas : Measurable ρ)
    (hρbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖ρ y‖ ≤ C)
    (hρsupport : ∃ bρ : ℝ, ∀ y ∈ Function.support ρ, bρ ≤ y.1)
    (hhsupport : ∃ bh : ℝ, ∀ y ∈ Function.support h, bh ≤ y.1) :
    Integrable
      (Function.uncurry fun x y =>
        ρ y * (h (x - y) * GKEK.Internal.Regularity.retardedKernel (z - x).1 (z - x).2))
      (volume.prod volume) := by
  obtain ⟨C, hC0, hC⟩ := hρbound
  obtain ⟨bρ, hbρ⟩ := hρsupport
  obtain ⟨bh, hbh⟩ := hhsupport
  let lower : ℝ := bρ + bh
  let band : Set (ℝ × GKEK.Phase d) :=
    {w | 0 < w.1 ∧ w.1 ≤ z.1 - lower}
  have hbandMeas : MeasurableSet band := by
    dsimp [band]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  have hkernelOn : IntegrableOn
      (fun w : ℝ × GKEK.Phase d =>
        ‖GKEK.Internal.Regularity.retardedKernel w.1 w.2‖) band volume := by
    simpa [Real.norm_eq_abs] using
      (retardedKernelBandIntegrable (d := d) (c := z.1 - lower))
  have hkernelInd : Integrable
      (Set.indicator band (fun w : ℝ × GKEK.Phase d =>
        ‖GKEK.Internal.Regularity.retardedKernel w.1 w.2‖)) volume :=
    hkernelOn.integrable_indicator hbandMeas
  have hkernelComp : Integrable
      (fun x : ℝ × GKEK.Phase d =>
        Set.indicator band (fun w =>
          ‖GKEK.Internal.Regularity.retardedKernel w.1 w.2‖) (z - x)) volume := by
    exact (repAssociativityMeasurePreservingSub z).integrable_comp_of_integrable hkernelInd
  have hkernelEq : (fun x : ℝ × GKEK.Phase d =>
      Set.indicator band (fun w =>
        ‖GKEK.Internal.Regularity.retardedKernel w.1 w.2‖) (z - x)) =
      Set.indicator {x : ℝ × GKEK.Phase d | lower ≤ x.1}
        (fun x => ‖GKEK.Internal.Regularity.retardedKernel (z - x).1 (z - x).2‖) := by
    funext x
    by_cases hx : lower ≤ x.1
    · have htime : (z - x).1 = z.1 - x.1 := by
        change -x.1 + z.1 = z.1 - x.1
        ring
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      by_cases hk : 0 < (z - x).1
      · have hle : (z - x).1 ≤ z.1 - lower := by rw [htime]; linarith
        have hmem : z - x ∈ band := ⟨hk, hle⟩
        simp [hmem, hx]
      · have hzero : GKEK.Internal.Regularity.retardedKernel (z - x).1 (z - x).2 = 0 := by
          simp [retardedKernel, not_lt.mp hk]
        have hnot : z - x ∉ band := by
          rintro ⟨hpos, _⟩
          exact hk hpos
        simp [hnot, hx, hzero]
    · have htime : (z - x).1 = z.1 - x.1 := by
        change -x.1 + z.1 = z.1 - x.1
        ring
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      have hnot : z - x ∉ band := by
        rintro ⟨_, hle⟩
        rw [htime] at hle
        dsimp [lower] at hx
        linarith
      simp [hnot, hx]
  have hkernelLower : Integrable
      (Set.indicator {x : ℝ × GKEK.Phase d | lower ≤ x.1}
        (fun x => ‖GKEK.Internal.Regularity.retardedKernel (z - x).1 (z - x).2‖)) volume := by
    rw [← hkernelEq]
    exact hkernelComp
  have hkernelFactor' : Integrable (fun x : ℝ × GKEK.Phase d =>
      if lower ≤ x.1 then C * ‖GKEK.Internal.Regularity.retardedKernel
        (z - x).1 (z - x).2‖ * (∫ y, ‖h y‖ ∂volume) else 0) volume := by
    have hmul := hkernelLower.const_mul (C * (∫ y, ‖h y‖ ∂volume))
    refine hmul.congr ?_
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : lower ≤ x.1
    · simp [Set.indicator, hx]
      ring
    · simp [Set.indicator, hx]
  have hprodMeas : AEStronglyMeasurable
      (Function.uncurry fun x y =>
        ρ y * (h (x - y) * GKEK.Internal.Regularity.retardedKernel (z - x).1 (z - x).2))
      (volume.prod volume) := by
    have hhSub : AEStronglyMeasurable (fun p : (ℝ × GKEK.Phase d) ×
        (ℝ × GKEK.Phase d) => h (p.1 - p.2)) (volume.prod volume) :=
      hh.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant volume volume)
    have hρSnd : AEStronglyMeasurable (fun p : (ℝ × GKEK.Phase d) ×
        (ℝ × GKEK.Phase d) => ρ p.2) (volume.prod volume) :=
      hρmeas.aestronglyMeasurable.comp_snd
    have hkFst : AEStronglyMeasurable (fun p : (ℝ × GKEK.Phase d) ×
        (ℝ × GKEK.Phase d) =>
        GKEK.Internal.Regularity.retardedKernel (z - p.1).1 (z - p.1).2)
        (volume.prod volume) := by
      have hsub : Measurable (fun x : ℝ × GKEK.Phase d => z - x) := by
        change Measurable (fun x => GKEK.kolmogorovMul (GKEK.kolmogorovInv x) z)
        exact (repAssociativityContinuousKolmogorovAdd.comp
          (continuous_const.prodMk repAssociativityContinuousKolmogorovInv)).measurable
      have hk : Measurable (fun x : ℝ × GKEK.Phase d =>
          GKEK.Internal.Regularity.retardedKernel (z - x).1 (z - x).2) :=
        repAssociativityKernelMeasurable.comp hsub
      exact hk.aestronglyMeasurable.comp_fst
    exact hρSnd.mul (hhSub.mul hkFst)
  rw [integrable_prod_iff hprodMeas]
  refine ⟨Filter.Eventually.of_forall ?_, ?_⟩
  · intro x
    have hhShift : Integrable (fun y : ℝ × GKEK.Phase d => h (x - y)) volume :=
      hh.comp_sub_left x
    have hρmul : Integrable (fun y => ρ y * h (x - y)) volume :=
      hhShift.bdd_mul hρmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall hC)
    exact (hρmul.const_mul
      (GKEK.Internal.Regularity.retardedKernel (z - x).1 (z - x).2)).congr
        (Filter.Eventually.of_forall fun y => by
          dsimp [Function.uncurry]
          ring)
  · let sectionNorm : ℝ × GKEK.Phase d → ℝ := fun x =>
      ∫ y, ‖ρ y * (h (x - y) *
        GKEK.Internal.Regularity.retardedKernel (z - x).1 (z - x).2)‖ ∂volume
    have hsectionMeas : AEStronglyMeasurable sectionNorm volume := by
      exact hprodMeas.norm.integral_prod_right'
    have hsectionBound : ∀ x, sectionNorm x ≤
        if lower ≤ x.1 then C * ‖GKEK.Internal.Regularity.retardedKernel
          (z - x).1 (z - x).2‖ * ∫ y, ‖h y‖ ∂volume else 0 := by
      intro x
      by_cases hx : lower ≤ x.1
      · have hhShift : Integrable (fun y : ℝ × GKEK.Phase d => h (x - y)) volume :=
          hh.comp_sub_left x
        have hρh : Integrable (fun y : ℝ × GKEK.Phase d => ρ y * h (x - y)) volume :=
          hhShift.bdd_mul hρmeas.aestronglyMeasurable
            (Filter.Eventually.of_forall hC)
        have hpointInt : Integrable (fun y : ℝ × GKEK.Phase d =>
            ρ y * (h (x - y) * GKEK.Internal.Regularity.retardedKernel
              (z - x).1 (z - x).2)) volume := by
          exact (hρh.const_mul
            (GKEK.Internal.Regularity.retardedKernel (z - x).1 (z - x).2)).congr
              (Filter.Eventually.of_forall fun y => by ring)
        have hdom : Integrable (fun y : ℝ × GKEK.Phase d =>
            (C * ‖h (x - y)‖) *
              ‖GKEK.Internal.Regularity.retardedKernel (z - x).1 (z - x).2‖) volume := by
          exact (hhShift.norm.const_mul C).mul_const _
        have hpoint : ∀ y, ‖ρ y * (h (x - y) *
            GKEK.Internal.Regularity.retardedKernel (z - x).1 (z - x).2)‖ ≤
              (C * ‖h (x - y)‖) *
                ‖GKEK.Internal.Regularity.retardedKernel (z - x).1 (z - x).2‖ := by
          intro y
          calc
            ‖ρ y * (h (x - y) *
                GKEK.Internal.Regularity.retardedKernel (z - x).1 (z - x).2)‖ =
                ‖ρ y‖ * ‖h (x - y)‖ *
                  ‖GKEK.Internal.Regularity.retardedKernel (z - x).1 (z - x).2‖ := by
                    simp [norm_mul, mul_assoc]
            _ ≤ (C * ‖h (x - y)‖) *
                  ‖GKEK.Internal.Regularity.retardedKernel (z - x).1 (z - x).2‖ := by
                    gcongr
                    exact hC y
        have hint := integral_mono hpointInt.norm hdom hpoint
        have hshiftNorm : ∫ y, ‖h (x - y)‖ ∂volume = ∫ y, ‖h y‖ ∂volume := by
          exact integral_sub_left_eq_self (fun y => ‖h y‖) volume x
        calc
          sectionNorm x ≤ ∫ y,
              (C * ‖h (x - y)‖) *
                ‖GKEK.Internal.Regularity.retardedKernel (z - x).1 (z - x).2‖ ∂volume := hint
          _ = C * ‖GKEK.Internal.Regularity.retardedKernel
                (z - x).1 (z - x).2‖ * ∫ y, ‖h y‖ ∂volume := by
              rw [integral_mul_const, integral_const_mul, hshiftNorm]
              ring
          _ = if lower ≤ x.1 then C * ‖GKEK.Internal.Regularity.retardedKernel
                (z - x).1 (z - x).2‖ * ∫ y, ‖h y‖ ∂volume else 0 := by simp [hx]
      · have hz : ∀ y, ρ y * (h (x - y) *
            GKEK.Internal.Regularity.retardedKernel (z - x).1 (z - x).2) = 0 := by
          intro y
          by_cases hρy : ρ y = 0
          · simp [hρy]
          by_cases hhy : h (x - y) = 0
          · simp [hhy]
          have hyρ : y ∈ Function.support ρ := by
            change ρ y ≠ 0
            exact hρy
          have hyh : x - y ∈ Function.support h := by
            change h (x - y) ≠ 0
            exact hhy
          have htime : (x - y).1 = x.1 - y.1 := by
            change -y.1 + x.1 = x.1 - y.1
            ring
          have hsum : lower ≤ x.1 := by
            dsimp [lower]
            have h1 := hbρ y hyρ
            have h2 := hbh (x - y) hyh
            rw [htime] at h2
            linarith
          exact (hx hsum).elim
        have hzeroFun : (fun y => ρ y * (h (x - y) *
            GKEK.Internal.Regularity.retardedKernel (z - x).1 (z - x).2)) = 0 := by
          funext y
          exact hz y
        have hsectionZero : sectionNorm x = 0 := by
          dsimp [sectionNorm]
          change ∫ y, ‖(fun y => ρ y * (h (x - y) *
            GKEK.Internal.Regularity.retardedKernel (z - x).1 (z - x).2)) y‖ ∂volume = 0
          rw [hzeroFun]
          simp
        rw [hsectionZero]
        simp [hx]
    have hsectionNormBound : ∀ x, ‖sectionNorm x‖ ≤
        if lower ≤ x.1 then C * ‖GKEK.Internal.Regularity.retardedKernel
          (z - x).1 (z - x).2‖ * ∫ y, ‖h y‖ ∂volume else 0 := by
      intro x
      have hnonneg : 0 ≤ sectionNorm x := integral_nonneg fun _ => norm_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      exact hsectionBound x
    exact hkernelFactor'.mono' hsectionMeas
      (Filter.Eventually.of_forall hsectionNormBound)

private theorem repAssociativityVectorTripleIntegrable {d : ℕ}
    (ρ : ℝ × GKEK.Phase d → ℝ) (F K : ℝ × GKEK.Phase d → GKEK.Pos d)
    (z : ℝ × GKEK.Phase d) (hF : Integrable F)
    (hρmeas : Measurable ρ)
    (hρbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖ρ y‖ ≤ C)
    (bρ bF : ℝ)
    (hρsupport : ∀ y ∈ Function.support ρ, bρ ≤ y.1)
    (hFsupport : ∀ y ∈ Function.support F, bF ≤ y.1)
    (hKband : IntegrableOn (fun w => ‖K w‖)
      {w : ℝ × GKEK.Phase d | 0 < w.1 ∧ w.1 ≤ z.1 - (bρ + bF)} volume)
    (hKzero : ∀ w, w.1 ≤ 0 → K w = 0) (hKmeas : Measurable K) :
    Integrable
      (Function.uncurry fun x y => ρ y * inner ℝ (K (z - x)) (F (x - y)))
      (volume.prod volume) := by
  obtain ⟨C, hC0, hC⟩ := hρbound
  let lower : ℝ := bρ + bF
  have hband : IntegrableOn (fun w : ℝ × GKEK.Phase d => ‖K w‖)
      {w | 0 < w.1 ∧ w.1 ≤ z.1 - lower} volume := by
    simpa [lower] using hKband
  have htail := repAssociativityKernelTailIntegrable K z lower hband hKzero
  have htailComp : Integrable (fun x : ℝ × GKEK.Phase d =>
      Set.indicator {x : ℝ × GKEK.Phase d | lower ≤ x.1}
        (fun x => ‖K (z - x)‖) x) volume := by
    exact htail
  let factor : ℝ × GKEK.Phase d → ℝ := fun x =>
    if lower ≤ x.1 then C * ‖K (z - x)‖ * ∫ y, ‖F y‖ ∂volume else 0
  have hfactor : Integrable factor volume := by
    have hmul := htailComp.const_mul (C * ∫ y, ‖F y‖ ∂volume)
    refine hmul.congr ?_
    filter_upwards with x
    by_cases hx : lower ≤ x.1
    · simp [factor, Set.indicator, hx]
      ring
    · simp [factor, Set.indicator, hx]
  have hprodMeas : AEStronglyMeasurable
      (Function.uncurry fun x y => ρ y * inner ℝ (K (z - x)) (F (x - y)))
      (volume.prod volume) := by
    have hFSub : AEStronglyMeasurable
        (Function.uncurry fun x y => F (x - y)) (volume.prod volume) :=
      hF.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant volume volume)
    have hρSnd : AEStronglyMeasurable
        (Function.uncurry fun (_ : ℝ × GKEK.Phase d) y => ρ y)
        (volume.prod volume) := hρmeas.aestronglyMeasurable.comp_snd
    have hsub : Measurable (fun x : ℝ × GKEK.Phase d => z - x) := by
      change Measurable (fun x => GKEK.kolmogorovMul (GKEK.kolmogorovInv x) z)
      exact (repAssociativityContinuousKolmogorovAdd.comp
        (continuous_const.prodMk repAssociativityContinuousKolmogorovInv)).measurable
    have hKfst : AEStronglyMeasurable
        (Function.uncurry fun (x : ℝ × GKEK.Phase d) (_ : ℝ × GKEK.Phase d) =>
          K (z - x)) (volume.prod volume) :=
      (hKmeas.comp hsub).aestronglyMeasurable.comp_fst
    have hinner : AEStronglyMeasurable
        (Function.uncurry fun x y => inner ℝ (K (z - x)) (F (x - y)))
        (volume.prod volume) := by
      exact hKfst.inner hFSub
    exact hρSnd.mul hinner
  rw [integrable_prod_iff hprodMeas]
  refine ⟨Filter.Eventually.of_forall ?_, ?_⟩
  · intro x
    have hFShift : Integrable (fun y : ℝ × GKEK.Phase d => F (x - y)) volume :=
      hF.comp_sub_left x
    have hρF : Integrable (fun y : ℝ × GKEK.Phase d => ρ y • F (x - y)) volume :=
      hFShift.bdd_smul C hρmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall hC)
    have hsect : Integrable (fun y : ℝ × GKEK.Phase d =>
        inner ℝ (K (z - x)) (ρ y • F (x - y))) volume :=
      (innerSL ℝ (K (z - x))).integrable_comp hρF
    exact hsect.congr (Filter.Eventually.of_forall fun y => by
      simp [inner_smul_right])
  · let sectionNorm : ℝ × GKEK.Phase d → ℝ := fun x =>
      ∫ y, ‖ρ y * inner ℝ (K (z - x)) (F (x - y))‖ ∂volume
    have hsectionMeas : AEStronglyMeasurable sectionNorm volume :=
      hprodMeas.norm.integral_prod_right'
    have hsectionBound : ∀ x, sectionNorm x ≤ factor x := by
      intro x
      by_cases hx : lower ≤ x.1
      · have hFShift : Integrable (fun y : ℝ × GKEK.Phase d => F (x - y)) volume :=
          hF.comp_sub_left x
        have hρF : Integrable (fun y : ℝ × GKEK.Phase d => ρ y • F (x - y)) volume :=
          hFShift.bdd_smul C hρmeas.aestronglyMeasurable
            (Filter.Eventually.of_forall hC)
        have hsect : Integrable (fun y : ℝ × GKEK.Phase d =>
            ρ y * inner ℝ (K (z - x)) (F (x - y))) volume := by
          have htmp : Integrable (fun y : ℝ × GKEK.Phase d =>
              inner ℝ (K (z - x)) (ρ y • F (x - y))) volume :=
            (innerSL ℝ (K (z - x))).integrable_comp hρF
          exact htmp.congr (Filter.Eventually.of_forall fun y => by
            simp [inner_smul_right])
        have hdom : Integrable (fun y : ℝ × GKEK.Phase d =>
            (C * ‖F (x - y)‖) * ‖K (z - x)‖) volume := by
          exact (hFShift.norm.const_mul C).mul_const _
        have hpoint : ∀ y, ‖ρ y * inner ℝ (K (z - x)) (F (x - y))‖ ≤
            (C * ‖F (x - y)‖) * ‖K (z - x)‖ := by
          intro y
          calc
            ‖ρ y * inner ℝ (K (z - x)) (F (x - y))‖ =
                ‖ρ y‖ * ‖inner ℝ (K (z - x)) (F (x - y))‖ := by simp
            _ ≤ C * (‖K (z - x)‖ * ‖F (x - y)‖) := by
              gcongr
              · exact hC y
              · exact norm_inner_le_norm _ _
            _ = (C * ‖F (x - y)‖) * ‖K (z - x)‖ := by ring
        have hint := integral_mono hsect.norm hdom hpoint
        have hshiftNorm : ∫ y, ‖F (x - y)‖ ∂volume = ∫ y, ‖F y‖ ∂volume :=
          integral_sub_left_eq_self (fun y => ‖F y‖) volume x
        calc
          sectionNorm x ≤ ∫ y,
              (C * ‖F (x - y)‖) * ‖K (z - x)‖ ∂volume := hint
          _ = C * ‖K (z - x)‖ * ∫ y, ‖F y‖ ∂volume := by
            rw [integral_mul_const, integral_const_mul, hshiftNorm]
            ring
          _ = factor x := by simp [factor, hx]
      · have hz : ∀ y, ρ y * inner ℝ (K (z - x)) (F (x - y)) = 0 := by
          intro y
          by_cases hρy : ρ y = 0
          · simp [hρy]
          by_cases hFy : F (x - y) = 0
          · simp [hFy]
          have hyρ : y ∈ Function.support ρ := by
            change ρ y ≠ 0
            exact hρy
          have hyF : x - y ∈ Function.support F := by
            change F (x - y) ≠ 0
            exact hFy
          have htime : (x - y).1 = x.1 - y.1 := by
            change -y.1 + x.1 = x.1 - y.1
            ring
          have hsum : lower ≤ x.1 := by
            dsimp [lower]
            have h1 := hρsupport y hyρ
            have h2 := hFsupport (x - y) hyF
            rw [htime] at h2
            linarith
          exact (hx hsum).elim
        have hzeroFun : (fun y => ρ y * inner ℝ (K (z - x)) (F (x - y))) = 0 := by
          funext y
          exact hz y
        have hzero : sectionNorm x = 0 := by
          dsimp [sectionNorm]
          calc
            (∫ y, ‖ρ y * inner ℝ (K (z - x)) (F (x - y))‖ ∂volume) =
                ∫ y, (0 : ℝ) ∂volume := by
              apply integral_congr_ae
              filter_upwards with y
              simp [hz y]
            _ = 0 := by simp
        rw [hzero]
        simp [factor, hx]
    have hsectionNormBound : ∀ x, ‖sectionNorm x‖ ≤ factor x := by
      intro x
      have hnonneg : 0 ≤ sectionNorm x := integral_nonneg fun _ => norm_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      exact hsectionBound x
    exact hfactor.mono' hsectionMeas
      (Filter.Eventually.of_forall hsectionNormBound)

private theorem repAssociativityVectorKernelMulLowerIntegrable {d : ℕ}
    (K φ : ℝ × GKEK.Phase d → GKEK.Pos d)
    (z : ℝ × GKEK.Phase d) (b : ℝ)
    (hband : IntegrableOn (fun w => ‖K w‖)
      {w : ℝ × GKEK.Phase d | 0 < w.1 ∧ w.1 ≤ z.1 - b} volume)
    (hKzero : ∀ w, w.1 ≤ 0 → K w = 0) (hKmeas : Measurable K)
    (hφmeas : AEStronglyMeasurable φ volume)
    (hφbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖φ x‖ ≤ C)
    (hφzero : ∀ x, x.1 < b → φ x = 0) :
    Integrable (fun x => inner ℝ (K (z - x)) (φ x)) volume := by
  obtain ⟨C, _, hC⟩ := hφbound
  let band : Set (ℝ × GKEK.Phase d) := {w | 0 < w.1 ∧ w.1 ≤ z.1 - b}
  let upper : Set (ℝ × GKEK.Phase d) := {x | b ≤ x.1}
  have hbandMeas : MeasurableSet band := by
    dsimp [band]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  have hKOn : IntegrableOn K band volume := by
    apply hband.mono'
    · exact hKmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
    · exact Filter.Eventually.of_forall fun _ => le_rfl
  have hKInd : Integrable (Set.indicator band K) volume :=
    hKOn.integrable_indicator hbandMeas
  have hKComp : Integrable (fun x : ℝ × GKEK.Phase d =>
      Set.indicator band K (z - x)) volume :=
    (repAssociativityMeasurePreservingSub z).integrable_comp_of_integrable hKInd
  have hKCutEq : (fun x : ℝ × GKEK.Phase d =>
      Set.indicator band K (z - x)) =
      Set.indicator upper (fun x => K (z - x)) := by
    funext x
    have htime : (z - x).1 = z.1 - x.1 := by
      change -x.1 + z.1 = z.1 - x.1
      ring
    simp only [Set.indicator_apply]
    by_cases hx : b ≤ x.1
    · by_cases ht : 0 < (z - x).1
      · have hle : (z - x).1 ≤ z.1 - b := by rw [htime]; linarith
        simp [band, upper, ht, hle, hx]
      · have hz : K (z - x) = 0 := hKzero (z - x) (le_of_not_gt ht)
        simp [band, upper, hx, ht, hz]
    · by_cases ht : 0 < (z - x).1
      · have hnot : ¬ (z - x).1 ≤ z.1 - b := by rw [htime]; linarith
        simp [band, upper, hx, ht, hnot]
      · simp [band, upper, hx, ht]
  have hKCut : Integrable (Set.indicator upper (fun x => K (z - x))) volume :=
    hKComp.congr (Filter.Eventually.of_forall fun x => congrFun hKCutEq x)
  have hmajor0 := repAssociativityKernelTailIntegrable K z b hband hKzero
  have hmajor := hmajor0.const_mul C
  have hcutMeas : AEStronglyMeasurable
      (fun x => Set.indicator upper (fun x => K (z - x)) x) volume :=
    hKCut.aestronglyMeasurable
  have hinner : AEStronglyMeasurable
      (fun x => inner ℝ (Set.indicator upper (fun y => K (z - y)) x) (φ x)) volume :=
    hcutMeas.inner hφmeas
  have hdom : ∀ x, ‖inner ℝ
      (Set.indicator upper (fun y => K (z - y)) x) (φ x)‖ ≤
        C * Set.indicator upper (fun y => ‖K (z - y)‖) x := by
    intro x
    by_cases hx : b ≤ x.1
    · simp [upper, hx]
      calc
        ‖inner ℝ (K (z - x)) (φ x)‖ ≤ ‖K (z - x)‖ * ‖φ x‖ := norm_inner_le_norm _ _
        _ ≤ ‖K (z - x)‖ * C := mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)
        _ = C * ‖K (z - x)‖ := mul_comm _ _
    · have hz : φ x = 0 := hφzero x (lt_of_not_ge hx)
      simp [upper, hx, hz]
  have hcutIntegrable : Integrable (fun x =>
      inner ℝ (Set.indicator upper (fun y => K (z - y)) x) (φ x)) volume :=
    hmajor.mono' hinner (Filter.Eventually.of_forall hdom)
  have hEq : (fun x => inner ℝ (K (z - x)) (φ x)) =
      fun x => inner ℝ (Set.indicator upper (fun y => K (z - y)) x) (φ x) := by
    funext x
    by_cases hx : b ≤ x.1
    · simp [upper, hx]
    · have hz : φ x = 0 := hφzero x (lt_of_not_ge hx)
      simp [upper, hx, hz]
  exact hcutIntegrable.congr
    (Filter.Eventually.of_forall fun x => congrFun hEq.symm x)

private theorem repAssociativityScalarConvolutionAssoc {d : ℕ}
    (f g k : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hfg : ∀ᵐ x ∂volume,
      MeasureTheory.ConvolutionExistsAt f g x (ContinuousLinearMap.mul ℝ ℝ) volume)
    (hgk : ∀ᵐ x ∂volume,
      MeasureTheory.ConvolutionExistsAt g k x (ContinuousLinearMap.mul ℝ ℝ) volume)
    (hi : Integrable
      (Function.uncurry fun x y => f y * (g (x - y) * k (z - x)))
      (volume.prod volume)) :
    ((f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] k) z =
      (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        (g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] k)) z := by
  exact MeasureTheory.convolution_assoc'
    (L := ContinuousLinearMap.mul ℝ ℝ)
    (L₂ := ContinuousLinearMap.mul ℝ ℝ)
    (L₃ := ContinuousLinearMap.mul ℝ ℝ)
    (L₄ := ContinuousLinearMap.mul ℝ ℝ)
    (f := f) (g := g) (k := k) (μ := volume) (ν := volume)
    (hL := fun _ _ _ => mul_assoc _ _ _) (x₀ := z) hfg hgk hi

private theorem repAssociativityMollifierConvolutionEq {d : ℕ}
    (ρ h : ℝ × GKEK.Phase d → ℝ) :
    (fun z => ∫ y, h (z - y) * ρ y ∂volume) =
      (ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] h) := by
  funext z
  change (∫ y, h (z - y) * ρ y ∂volume) =
    ∫ y, ρ y * h (z - y) ∂volume
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by ring

private theorem repAssociativityRetardedConvolutionEq {d : ℕ}
    (h : ℝ × GKEK.Phase d → ℝ) :
    (fun z => ∫ y, GKEK.Internal.Regularity.retardedKernel (z - y).1 (z - y).2 * h y
        ∂volume) =
      (h ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        (fun w => GKEK.Internal.Regularity.retardedKernel w.1 w.2)) := by
  funext z
  change (∫ y, GKEK.Internal.Regularity.retardedKernel (z - y).1 (z - y).2 * h y
        ∂volume) =
    ∫ y, h y * GKEK.Internal.Regularity.retardedKernel (z - y).1 (z - y).2 ∂volume
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by ring

private theorem repAssociativityRetardedConvolutionLocallyIntegrable {d : ℕ}
    (h : ℝ × GKEK.Phase d → ℝ) (hh : Integrable h)
    (hhCompact : HasCompactSupport h) :
    LocallyIntegrable
      (fun z => ∫ y, GKEK.Internal.Regularity.retardedKernel (z - y).1 (z - y).2 * h y
        ∂volume) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨_, T, hKT⟩ := repAssociativityCompactTimeBounds hK
  obtain ⟨b, hb⟩ := repAssociativityCompactSupportTimeLowerBound hhCompact
  have hhSupport : ∀ z ∈ Function.support h, b ≤ z.1 := hb
  have hZero : Integrable (fun _ : ℝ × GKEK.Phase d => (0 : GKEK.Pos d)) volume :=
    integrable_zero _ _ _
  have hZeroSupport : ∀ z ∈ Function.support (fun _ : ℝ × GKEK.Phase d =>
      (0 : GKEK.Pos d)), b ≤ z.1 := by
    intro z hz
    simp at hz
  have hA : MeasurableSet K := hK.isClosed.measurableSet
  have hRI := retardedConvolutionIntegrability b T h (fun _ => 0)
    (0 : Measure (ℝ × GKEK.Phase d)) hh hZero hhSupport hZeroSupport
    (by intro z hz; simp at hz) K hA (by intro z hz; exact (hKT z hz).2)
  dsimp only at hRI
  exact hRI.2.2.2.1

private theorem repAssociativityRetardedSectionsAE {d : ℕ}
    (h : ℝ × GKEK.Phase d → ℝ) (hh : Integrable h)
    (hhCompact : HasCompactSupport h) :
    ∀ᵐ z ∂volume, MeasureTheory.ConvolutionExistsAt h
      (fun w => GKEK.Internal.Regularity.retardedKernel w.1 w.2) z
      (ContinuousLinearMap.mul ℝ ℝ) volume := by
  obtain ⟨b, hb⟩ := repAssociativityCompactSupportTimeLowerBound hhCompact
  have hhSupport : ∀ z ∈ Function.support h, b ≤ z.1 := hb
  have hZero : Integrable (fun _ : ℝ × GKEK.Phase d => (0 : GKEK.Pos d)) volume :=
    integrable_zero _ _ _
  have hZeroSupport : ∀ z ∈ Function.support (fun _ : ℝ × GKEK.Phase d =>
      (0 : GKEK.Pos d)), b ≤ z.1 := by
    intro z hz
    simp at hz
  let A : Set (ℝ × GKEK.Phase d) := {z | z.1 ≤ 0}
  have hA : MeasurableSet A := measurableSet_le measurable_fst measurable_const
  have hRI := retardedConvolutionIntegrability b 0 h (fun _ => 0)
    (0 : Measure (ℝ × GKEK.Phase d)) hh hZero hhSupport hZeroSupport
    (by intro z hz; simp at hz) A hA (by intro z hz; exact hz)
  dsimp only [A] at hRI
  rcases hRI with ⟨_, _, _, _, _, _, _, _, hsections, _, _⟩
  filter_upwards [hsections] with z hz
  change Integrable (fun y => h y * GKEK.Internal.Regularity.retardedKernel
    (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z).1
    (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z).2) volume
  exact hz.1.congr (Filter.Eventually.of_forall fun y => by ring)

private theorem repAssociativityKernelMulLowerIntegrable {d : ℕ}
    (K : ℝ × GKEK.Phase d → ℝ) (φ : ℝ × GKEK.Phase d → ℝ)
    (z : ℝ × GKEK.Phase d) (b : ℝ)
    (hband : IntegrableOn (fun w => ‖K w‖)
      {w : ℝ × GKEK.Phase d | 0 < w.1 ∧ w.1 ≤ z.1 - b} volume)
    (hKzero : ∀ w, w.1 ≤ 0 → K w = 0) (hKmeas : Measurable K)
    (hφmeas : AEStronglyMeasurable φ volume)
    (hφbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖φ x‖ ≤ C)
    (hφzero : ∀ x, x.1 < b → φ x = 0) :
    Integrable (fun x => K (z - x) * φ x) volume := by
  obtain ⟨C, _, hC⟩ := hφbound
  have htail := repAssociativityKernelTailIntegrable K z b hband hKzero
  have hmajor := htail.const_mul C
  have hsub : Measurable (fun x : ℝ × GKEK.Phase d => z - x) := by
    change Measurable (fun x => GKEK.kolmogorovMul (GKEK.kolmogorovInv x) z)
    exact (repAssociativityContinuousKolmogorovAdd.comp
      (continuous_const.prodMk repAssociativityContinuousKolmogorovInv)).measurable
  have hmeas : AEStronglyMeasurable (fun x => K (z - x) * φ x) volume :=
    (hKmeas.comp hsub).aestronglyMeasurable.mul hφmeas
  apply hmajor.mono' hmeas
  refine Filter.Eventually.of_forall fun x => ?_
  by_cases hx : b ≤ x.1
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hx]
    calc
      ‖K (z - x) * φ x‖ = ‖K (z - x)‖ * ‖φ x‖ := norm_mul _ _
      _ ≤ ‖K (z - x)‖ * C := mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)
      _ = C * ‖K (z - x)‖ := mul_comm _ _
  · have hx' : x.1 < b := lt_of_not_ge hx
    simp [Set.indicator, hx, hφzero x hx']

private theorem repAssociativityLocallyIntegrableMulCompact {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (φ : ℝ × GKEK.Phase d → ℝ)
    (z : ℝ × GKEK.Phase d) (hfloc : LocallyIntegrable f volume)
    (hφcompact : HasCompactSupport φ) (hφmeas : AEStronglyMeasurable φ volume)
    (hφbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖φ x‖ ≤ C) :
    Integrable (fun x => f (z - x) * φ x) volume := by
  obtain ⟨C, hC0, hC⟩ := hφbound
  let K : Set (ℝ × GKEK.Phase d) := tsupport φ
  have hKcompact : IsCompact K := by exact hφcompact
  have hKmeas : MeasurableSet K := (isClosed_tsupport (f := φ)).measurableSet
  have hsub : Continuous (fun x : ℝ × GKEK.Phase d => z - x) := by
    change Continuous (fun x => GKEK.kolmogorovMul (GKEK.kolmogorovInv x) z)
    exact repAssociativityContinuousKolmogorovAdd.comp
      (continuous_const.prodMk repAssociativityContinuousKolmogorovInv)
  let L : Set (ℝ × GKEK.Phase d) := (fun x => z - x) '' K
  have hLcompact : IsCompact L := hKcompact.image hsub
  have hfL : IntegrableOn f L volume := hfloc.integrableOn_isCompact hLcompact
  have hfLind : Integrable (Set.indicator L f) volume :=
    hfL.integrable_indicator hLcompact.measurableSet
  have hfcomp : Integrable (fun x : ℝ × GKEK.Phase d =>
      Set.indicator L f (z - x)) volume :=
    (repAssociativityMeasurePreservingSub z).integrable_comp_of_integrable hfLind
  have hfcompOn : IntegrableOn (fun x => f (z - x)) K volume := by
    have htmp : IntegrableOn (fun x => Set.indicator L f (z - x)) K volume := by
      exact hfcomp.integrableOn.mono_set (Set.subset_univ K)
    apply htmp.congr_fun ?_ hKmeas
    intro x hx
    have hmem : z - x ∈ L := ⟨x, hx, rfl⟩
    simp [Set.indicator, hmem]
  have hprodOn : IntegrableOn (fun x => f (z - x) * φ x) K volume :=
    hfcompOn.mul_bdd (hφmeas.mono_measure Measure.restrict_le_self)
      (Filter.Eventually.of_forall hC)
  have hprodInd : Integrable (Set.indicator K (fun x => f (z - x) * φ x)) volume :=
    hprodOn.integrable_indicator hKmeas
  apply hprodInd.congr (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ K
  · simp [Set.indicator, hx]
  · have hφzero : φ x = 0 := by
      by_contra hne
      apply hx
      exact subset_closure (by change φ x ≠ 0; exact hne)
    simp [Set.indicator, hx, hφzero]

private theorem repAssociativityScalarClause {d : ℕ}
    (ρ h : ℝ × GKEK.Phase d → ℝ) (hρsmooth : ContDiff ℝ ∞ ρ)
    (hρcompact : HasCompactSupport ρ) (hh : Integrable h)
    (hhCompact : HasCompactSupport h) :
    ∀ z, ∃ _hI₁ : Integrable (fun y =>
      GKEK.Internal.Regularity.retardedKernel (z - y).1 (z - y).2 *
        (∫ y', h (y - y') * ρ y' ∂volume)) volume,
      ∃ _hI₂ : Integrable (fun y =>
        (∫ y', GKEK.Internal.Regularity.retardedKernel ((z - y) - y').1
          ((z - y) - y').2 * h y' ∂volume) * ρ y) volume,
      (∫ y, GKEK.Internal.Regularity.retardedKernel (z - y).1 (z - y).2 *
          (∫ y', h (y - y') * ρ y' ∂volume) ∂volume =
        ∫ y, (∫ y', GKEK.Internal.Regularity.retardedKernel ((z - y) - y').1
          ((z - y) - y').2 * h y' ∂volume) * ρ y ∂volume) := by
  intro z
  let G : ℝ × GKEK.Phase d → ℝ := fun w =>
    GKEK.Internal.Regularity.retardedKernel w.1 w.2
  let hρ : ℝ × GKEK.Phase d → ℝ := fun w => ∫ y,
    h (w - y) * ρ y ∂volume
  let Gconvh : ℝ × GKEK.Phase d → ℝ := fun w => ∫ y,
    G (w - y) * h y ∂volume
  have hρEq : hρ = ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] h := by
    simpa [hρ] using repAssociativityMollifierConvolutionEq ρ h
  have hconvEq : Gconvh = h ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G := by
    simpa [G, Gconvh] using repAssociativityRetardedConvolutionEq h
  have hρcompact' : HasCompactSupport hρ := by
    rw [hρEq]
    exact hρcompact.convolution (L := ContinuousLinearMap.mul ℝ ℝ) hhCompact
  obtain ⟨Cρ, hCρ0, hCρ⟩ :=
    repAssociativityContinuousCompactBound ρ hρsmooth.continuous hρcompact
  have hρaesm : AEStronglyMeasurable hρ volume := by
    have hhSub : AEStronglyMeasurable
        (Function.uncurry fun x y => h (x - y)) (volume.prod volume) :=
      hh.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant volume volume)
    have hρSnd : AEStronglyMeasurable
        (Function.uncurry fun (_ : ℝ × GKEK.Phase d) (y : ℝ × GKEK.Phase d) => ρ y)
        (volume.prod volume) :=
      hρsmooth.continuous.measurable.aestronglyMeasurable.comp_snd
    have hprod := hhSub.mul hρSnd
    change AEStronglyMeasurable (fun x => ∫ y, h (x - y) * ρ y ∂volume) volume
    exact hprod.integral_prod_right'
  have hρbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖hρ z‖ ≤ C := by
    let C : ℝ := Cρ * ∫ y, ‖h y‖ ∂volume
    have hC0 : 0 ≤ C := by
      dsimp [C]
      exact mul_nonneg hCρ0 (integral_nonneg fun y => abs_nonneg (h y))
    refine ⟨C, hC0, ?_⟩
    intro z
    have hhShift : Integrable (fun y : ℝ × GKEK.Phase d => h (z - y)) volume :=
      hh.comp_sub_left z
    have hprod : Integrable (fun y => h (z - y) * ρ y) volume :=
      hhShift.mul_bdd hρsmooth.continuous.measurable.aestronglyMeasurable
        (Filter.Eventually.of_forall hCρ)
    calc
      ‖hρ z‖ ≤ ∫ y, ‖h (z - y) * ρ y‖ ∂volume := norm_integral_le_integral_norm _
      _ ≤ ∫ y, ‖h (z - y)‖ * Cρ ∂volume :=
        integral_mono hprod.norm ((hhShift.norm).mul_const Cρ)
          (fun y => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hCρ y) (norm_nonneg _))
      _ = C := by
        dsimp [C]
        have hshiftNorm : ∫ y, ‖h (z - y)‖ ∂volume = ∫ y, ‖h y‖ ∂volume :=
          integral_sub_left_eq_self (fun y => ‖h y‖) volume z
        have hshiftNorm' : ∫ y, |h (z - y)| ∂volume = ∫ y, |h y| ∂volume := by
          simpa [Real.norm_eq_abs] using hshiftNorm
        rw [integral_mul_const, hshiftNorm']
        ring
  obtain ⟨bρ, hbρ⟩ := repAssociativityCompactSupportTimeLowerBound hρcompact'
  have hρzero : ∀ y, y.1 < bρ → hρ y = 0 := by
    intro y hy
    by_contra hne
    have hyS : y ∈ Function.support hρ := by
      change hρ y ≠ 0
      exact hne
    exact (not_le_of_gt hy) (hbρ y hyS)
  obtain ⟨bρ₀, hbρ₀⟩ := repAssociativityCompactSupportTimeLowerBound hρcompact
  obtain ⟨bh, hbh⟩ := repAssociativityCompactSupportTimeLowerBound hhCompact
  have hρint : Integrable ρ volume :=
    hρsmooth.continuous.integrable_of_hasCompactSupport hρcompact
  have hfg : ∀ᵐ y ∂volume,
      MeasureTheory.ConvolutionExistsAt ρ h y
        (ContinuousLinearMap.mul ℝ ℝ) volume :=
    hρint.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hh
  have hgk := repAssociativityRetardedSectionsAE h hh hhCompact
  have hi := repAssociativityScalarTripleIntegrable ρ h z hh
    hρsmooth.continuous.measurable ⟨Cρ, hCρ0, hCρ⟩
    ⟨bρ₀, fun y hy => hbρ₀ y hy⟩ ⟨bh, hbh⟩
  have hassoc := repAssociativityScalarConvolutionAssoc ρ h G z hfg hgk hi
  have hband : IntegrableOn (fun w : ℝ × GKEK.Phase d => ‖G w‖)
      {w | 0 < w.1 ∧ w.1 ≤ z.1 - bρ} volume := by
    simpa [G, Real.norm_eq_abs] using
      (retardedKernelBandIntegrable (d := d) (c := z.1 - bρ))
  have hGzero : ∀ w, w.1 ≤ 0 → G w = 0 := by
    intro w hw
    simp [G, retardedKernel, hw]
  have hGmeas : Measurable G := by
    simpa [G] using (repAssociativityKernelMeasurable (d := d))
  have hI₁ := repAssociativityKernelMulLowerIntegrable G hρ z bρ hband hGzero
    hGmeas hρaesm hρbound hρzero
  have hconvLoc := repAssociativityRetardedConvolutionLocallyIntegrable h hh hhCompact
  have hI₂ := repAssociativityLocallyIntegrableMulCompact Gconvh ρ z hconvLoc
    hρcompact hρsmooth.continuous.measurable.aestronglyMeasurable
    ⟨Cρ, hCρ0, hCρ⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa [G, hρ] using hI₁
  · simpa [G, Gconvh] using hI₂
  · let ρConvH : ℝ × GKEK.Phase d → ℝ :=
      ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] h
    have hleft : (∫ y, G (z - y) * hρ y ∂volume) =
        (ρConvH ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G) z := by
      calc
        (∫ y, G (z - y) * hρ y ∂volume) =
            ∫ y, ρConvH y * G (z - y)
              ∂volume := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun y => by
            change G (z - y) * hρ y = ρConvH y * G (z - y)
            rw [hρEq]
            ring
        _ = _ := rfl
    have hright : (∫ y, Gconvh (z - y) * ρ y ∂volume) =
        (ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          (h ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G)) z := by
      calc
        (∫ y, Gconvh (z - y) * ρ y ∂volume) =
            ∫ y, ρ y * (h ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G) (z - y)
              ∂volume := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun y => by rw [hconvEq]; ring
        _ = _ := rfl
    simpa [G, hρ, Gconvh] using hleft.trans (hassoc.trans hright.symm)

private noncomputable def repAssociativitySmulCLM {d : ℕ} :
    ℝ →L[ℝ] GKEK.Pos d →L[ℝ] GKEK.Pos d :=
  (ContinuousLinearMap.smulRightL ℝ ℝ (GKEK.Pos d)
    (1 : ℝ →L[ℝ] ℝ)).flip

private theorem repAssociativityVectorConvolutionAssoc {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (g k : ℝ × GKEK.Phase d → GKEK.Pos d)
    (z : ℝ × GKEK.Phase d)
    (hfg : ∀ᵐ x ∂volume,
      MeasureTheory.ConvolutionExistsAt f g x repAssociativitySmulCLM volume)
    (hgk : ∀ᵐ x ∂volume,
      MeasureTheory.ConvolutionExistsAt g k x (innerSLFlip ℝ) volume)
    (hi : Integrable
      (Function.uncurry fun x y => f y * inner ℝ (k (z - x)) (g (x - y)))
      (volume.prod volume)) :
    ((f ⋆[repAssociativitySmulCLM, volume] g) ⋆[innerSLFlip ℝ, volume] k) z =
      (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        (g ⋆[innerSLFlip ℝ, volume] k)) z := by
  exact MeasureTheory.convolution_assoc'
    (L := repAssociativitySmulCLM)
    (L₂ := innerSLFlip ℝ)
    (L₃ := ContinuousLinearMap.mul ℝ ℝ)
    (L₄ := innerSLFlip ℝ)
    (f := f) (g := g) (k := k) (μ := volume) (ν := volume)
    (hL := by
      intro a b c
      change inner ℝ c (a • b) = a * inner ℝ c b
      exact inner_smul_right _ _ _)
    (x₀ := z) hfg hgk hi

private theorem repAssociativityRetardedVectorConvolutionLocallyIntegrable {d : ℕ}
    (F : ℝ × GKEK.Phase d → GKEK.Pos d) (hF : Integrable F)
    (hFCompact : HasCompactSupport F) :
    LocallyIntegrable
      (fun z => ∫ y, inner ℝ
        (repAssociativityK₁ (fun w => GKEK.Internal.Regularity.retardedKernel w.1 w.2)
          (z - y)) (F y) ∂volume) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨_, T, hKT⟩ := repAssociativityCompactTimeBounds hK
  obtain ⟨b, hb⟩ := repAssociativityCompactSupportTimeLowerBound hFCompact
  have hFSupport : ∀ z ∈ Function.support F, b ≤ z.1 := hb
  have hZero : Integrable (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) volume :=
    integrable_zero _ _ _
  have hZeroSupport : ∀ z ∈ Function.support (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)),
      b ≤ z.1 := by
    intro z hz
    simp at hz
  have hA : MeasurableSet K := hK.isClosed.measurableSet
  have hRI := retardedConvolutionIntegrability b T (fun _ => 0) F
    (0 : Measure (ℝ × GKEK.Phase d)) hZero hF hZeroSupport hFSupport
    (by intro z hz; simp at hz) K hA (by intro z hz; exact (hKT z hz).2)
  dsimp only at hRI
  exact hRI.2.2.2.2.1

private theorem repAssociativityRetardedVectorSectionsAE {d : ℕ}
    (F : ℝ × GKEK.Phase d → GKEK.Pos d) (hF : Integrable F)
    (hFCompact : HasCompactSupport F) :
    ∀ᵐ z ∂volume, MeasureTheory.ConvolutionExistsAt F
      (repAssociativityK₁ (fun w => GKEK.Internal.Regularity.retardedKernel w.1 w.2)) z
      (innerSLFlip ℝ) volume := by
  obtain ⟨b, hb⟩ := repAssociativityCompactSupportTimeLowerBound hFCompact
  have hFSupport : ∀ z ∈ Function.support F, b ≤ z.1 := hb
  have hZero : Integrable (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) volume :=
    integrable_zero _ _ _
  have hZeroSupport : ∀ z ∈ Function.support (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)),
      b ≤ z.1 := by
    intro z hz
    simp at hz
  let A : Set (ℝ × GKEK.Phase d) := {z | z.1 ≤ 0}
  have hA : MeasurableSet A := measurableSet_le measurable_fst measurable_const
  have hRI := retardedConvolutionIntegrability b 0 (fun _ => 0) F
    (0 : Measure (ℝ × GKEK.Phase d)) hZero hF hZeroSupport hFSupport
    (by intro z hz; simp at hz) A hA (by intro z hz; exact hz)
  dsimp only [A] at hRI
  rcases hRI with ⟨_, _, _, _, _, _, _, _, hsections, _, _⟩
  filter_upwards [hsections] with z hz
  rw [MeasureTheory.ConvolutionExistsAt]
  change Integrable (fun y => inner ℝ
    (repAssociativityK₁ (fun v => GKEK.Internal.Regularity.retardedKernel v.1 v.2)
      (z - y)) (F y)) volume
  exact hz.2.1

private theorem repAssociativityVectorClause {d : ℕ}
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρsmooth : ContDiff ℝ ∞ ρ)
    (hρcompact : HasCompactSupport ρ) (F : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hF : Integrable F) (hFCompact : HasCompactSupport F) :
    ∀ z, ∃ _hI₁ : Integrable (fun y => inner ℝ
      (repAssociativityK₁ (fun w => GKEK.Internal.Regularity.retardedKernel w.1 w.2)
        (z - y)) (∫ y', ρ y' • F (y - y') ∂volume)) volume,
      ∃ _hI₂ : Integrable (fun y =>
        (∫ y', inner ℝ
          (repAssociativityK₁ (fun w => GKEK.Internal.Regularity.retardedKernel w.1 w.2)
            ((z - y) - y')) (F y') ∂volume) * ρ y) volume,
      (∫ y, inner ℝ
          (repAssociativityK₁ (fun w => GKEK.Internal.Regularity.retardedKernel w.1 w.2)
            (z - y)) (∫ y', ρ y' • F (y - y') ∂volume) ∂volume =
        ∫ y, (∫ y', inner ℝ
          (repAssociativityK₁ (fun w => GKEK.Internal.Regularity.retardedKernel w.1 w.2)
            ((z - y) - y')) (F y') ∂volume) * ρ y ∂volume) := by
  intro z
  let G : ℝ × GKEK.Phase d → ℝ := fun w =>
    GKEK.Internal.Regularity.retardedKernel w.1 w.2
  let k₁ : ℝ × GKEK.Phase d → GKEK.Pos d := fun w =>
    w.1 • GKEK.gradQ G w + GKEK.gradP G w
  let Fρ : ℝ × GKEK.Phase d → GKEK.Pos d := fun w => ∫ y,
    ρ y • F (w - y) ∂volume
  let k1convF : ℝ × GKEK.Phase d → ℝ := fun w => ∫ y,
    inner ℝ (k₁ (w - y)) (F y) ∂volume
  have hFρEq : Fρ = ρ ⋆[repAssociativitySmulCLM, volume] F := by
    funext w
    change (∫ y, ρ y • F (w - y) ∂volume) =
      ∫ y, repAssociativitySmulCLM (ρ y) (F (w - y)) ∂volume
    rfl
  have hk1convFEq : k1convF = F ⋆[innerSLFlip ℝ, volume] k₁ := by
    funext w
    change (∫ y, inner ℝ (k₁ (w - y)) (F y) ∂volume) =
      ∫ y, innerSLFlip ℝ (F y) (k₁ (w - y)) ∂volume
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      exact (innerSLFlip_apply_apply ℝ (F y) (k₁ (w - y))).symm
  obtain ⟨Cρ, hCρ0, hCρ⟩ :=
    repAssociativityContinuousCompactBound ρ hρsmooth.continuous hρcompact
  have hFρaesm : AEStronglyMeasurable Fρ volume := by
    have hFSub : AEStronglyMeasurable
        (Function.uncurry fun x y => F (x - y)) (volume.prod volume) :=
      hF.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant volume volume)
    have hρSnd : AEStronglyMeasurable
        (Function.uncurry fun (_ : ℝ × GKEK.Phase d) y => ρ y) (volume.prod volume) :=
      hρsmooth.continuous.measurable.aestronglyMeasurable.comp_snd
    have hprod := hρSnd.smul hFSub
    change AEStronglyMeasurable (fun x => ∫ y, ρ y • F (x - y) ∂volume) volume
    exact hprod.integral_prod_right'
  have hFρbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ w, ‖Fρ w‖ ≤ C := by
    let C : ℝ := Cρ * ∫ y, ‖F y‖ ∂volume
    have hC0 : 0 ≤ C := by
      dsimp [C]
      exact mul_nonneg hCρ0 (integral_nonneg fun y => norm_nonneg _)
    refine ⟨C, hC0, ?_⟩
    intro w
    have hFShift : Integrable (fun y : ℝ × GKEK.Phase d => F (w - y)) volume :=
      hF.comp_sub_left w
    have hprod : Integrable (fun y => ρ y • F (w - y)) volume :=
      hFShift.bdd_smul Cρ hρsmooth.continuous.measurable.aestronglyMeasurable
        (Filter.Eventually.of_forall hCρ)
    calc
      ‖Fρ w‖ ≤ ∫ y, ‖ρ y • F (w - y)‖ ∂volume := norm_integral_le_integral_norm _
      _ ≤ ∫ y, Cρ * ‖F (w - y)‖ ∂volume :=
        integral_mono hprod.norm ((hFShift.norm).const_mul Cρ)
          (fun y => by
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_right (hCρ y) (norm_nonneg _))
      _ = C := by
        dsimp [C]
        rw [integral_const_mul]
        congr 1
        exact integral_sub_left_eq_self (fun y => ‖F y‖) volume w
  obtain ⟨bρ, hbρ⟩ := repAssociativityCompactSupportTimeLowerBound hρcompact
  have hρSupport : ∀ y ∈ Function.support ρ, bρ ≤ y.1 := hbρ
  obtain ⟨bF, hbF⟩ := repAssociativityCompactSupportTimeLowerBound hFCompact
  have hFSupport : ∀ y ∈ Function.support F, bF ≤ y.1 := hbF
  have hFρlower : ∀ y, y.1 < bρ + bF → Fρ y = 0 := by
    intro y hy
    have hpoint : ∀ y', ρ y' • F (y - y') = 0 := by
      intro y'
      by_cases hρ : ρ y' = 0
      · simp [hρ]
      by_cases hF' : F (y - y') = 0
      · simp [hF']
      have hρ' : y' ∈ Function.support ρ := by
        change ρ y' ≠ 0
        exact hρ
      have hF'' : y - y' ∈ Function.support F := by
        change F (y - y') ≠ 0
        exact hF'
      have htime : (y - y').1 = y.1 - y'.1 := by
        change -y'.1 + y.1 = y.1 - y'.1
        ring
      have hlowρ := hρSupport y' hρ'
      have hlowF := hFSupport (y - y') hF''
      rw [htime] at hlowF
      have : False := by linarith
      exact this.elim
    calc
      Fρ y = ∫ y', ρ y' • F (y - y') ∂volume := rfl
      _ = ∫ y', (0 : GKEK.Pos d) ∂volume := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hpoint
      _ = 0 := by simp
  have hρint : Integrable ρ volume :=
    hρsmooth.continuous.integrable_of_hasCompactSupport hρcompact
  have hfg : ∀ᵐ y ∂volume,
      MeasureTheory.ConvolutionExistsAt ρ F y repAssociativitySmulCLM volume :=
    hρint.ae_convolution_exists repAssociativitySmulCLM hF
  have hgk := repAssociativityRetardedVectorSectionsAE F hF hFCompact
  obtain ⟨bρ₀, hbρ₀⟩ := repAssociativityCompactSupportTimeLowerBound hρcompact
  obtain ⟨bF₀, hbF₀⟩ := repAssociativityCompactSupportTimeLowerBound hFCompact
  have hi := repAssociativityVectorTripleIntegrable ρ F k₁ z hF
    hρsmooth.continuous.measurable ⟨Cρ, hCρ0, hCρ⟩ bρ₀ bF₀ hbρ₀ hbF₀
    (by simpa [G, k₁] using (retardedVectorKernelBandIntegrable (d := d)
      (c := z.1 - (bρ₀ + bF₀))) )
    (by intro w hw; exact repAssociativityK₁ZeroOfTimeNonpos w hw)
    (by simpa [G, k₁] using repAssociativityK₁Measurable (d := d))
  have hassoc := repAssociativityVectorConvolutionAssoc ρ F k₁ z hfg hgk hi
  have hband : IntegrableOn (fun w : ℝ × GKEK.Phase d => ‖k₁ w‖)
      {w | 0 < w.1 ∧ w.1 ≤ z.1 - (bρ + bF)} volume := by
    simpa [G, k₁] using (retardedVectorKernelBandIntegrable (d := d)
      (c := z.1 - (bρ + bF)))
  have hKzero : ∀ w, w.1 ≤ 0 → k₁ w = 0 := by
    intro w hw
    exact repAssociativityK₁ZeroOfTimeNonpos w hw
  have hKmeas : Measurable k₁ := by
    simpa [G, k₁] using repAssociativityK₁Measurable (d := d)
  have hI₁ := repAssociativityVectorKernelMulLowerIntegrable k₁ Fρ z (bρ + bF)
    hband hKzero hKmeas hFρaesm hFρbound hFρlower
  have hconvLoc := repAssociativityRetardedVectorConvolutionLocallyIntegrable F hF hFCompact
  have hI₂ := repAssociativityLocallyIntegrableMulCompact k1convF ρ z hconvLoc
    hρcompact hρsmooth.continuous.measurable.aestronglyMeasurable
    ⟨Cρ, hCρ0, hCρ⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa [G, k₁, Fρ, repAssociativityK₁] using hI₁
  · simpa [k1convF, G, k₁, repAssociativityK₁] using hI₂
  · let ρConvF : ℝ × GKEK.Phase d → GKEK.Pos d :=
      ρ ⋆[repAssociativitySmulCLM, volume] F
    let FConvK : ℝ × GKEK.Phase d → ℝ := F ⋆[innerSLFlip ℝ, volume] k₁
    have hleft : (∫ y, inner ℝ (k₁ (z - y)) (Fρ y) ∂volume) =
        ((ρConvF ⋆[innerSLFlip ℝ, volume] k₁) z) := by
      rfl
    have hright : (∫ y, k1convF (z - y) * ρ y ∂volume) =
        (ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] FConvK) z := by
      calc
        (∫ y, k1convF (z - y) * ρ y ∂volume) =
            ∫ y, ρ y * FConvK (z - y) ∂volume := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun y => by
            rw [hk1convFEq]
            ring
        _ = _ := rfl
    simpa [G, k₁, Fρ, k1convF, ρConvF, FConvK, repAssociativityK₁] using
      hleft.trans (hassoc.trans hright.symm)

private theorem repAssociativityTwistMeasurePreserving {d : ℕ}
    (m : Measure (ℝ × GKEK.Phase d)) [IsFiniteMeasure m] :
    MeasurePreserving
      (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
        (GKEK.kolmogorovMul p.1 p.2, p.2)) (volume.prod m) (volume.prod m) := by
  let g : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d → ℝ × GKEK.Phase d :=
    fun w u => GKEK.kolmogorovMul u w
  have hgm : Measurable (Function.uncurry g) := by
    change Measurable (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      GKEK.kolmogorovMul p.2 p.1)
    exact repAssociativityContinuousKolmogorovAdd.measurable
  have hskew : MeasurePreserving
      (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) => (p.1, g p.1 p.2))
      (m.prod volume) (m.prod volume) := by
    refine (MeasureTheory.MeasurePreserving.id m).skew_product hgm ?_
    filter_upwards with w
    simpa [g] using repAssociativityMapAddLeft w
  have hswapIn : MeasurePreserving Prod.swap (volume.prod m) (m.prod volume) :=
    MeasureTheory.Measure.measurePreserving_swap
      (μ := (volume : Measure (ℝ × GKEK.Phase d))) (ν := m)
  have hswapOut : MeasurePreserving Prod.swap (m.prod volume) (volume.prod m) :=
    MeasureTheory.Measure.measurePreserving_swap
      (μ := m) (ν := (volume : Measure (ℝ × GKEK.Phase d)))
  have hcomp := hswapOut.comp (hskew.comp hswapIn)
  simpa [Function.comp_def, g] using hcomp

private noncomputable def repAssociativityTwistMeasurableEquiv {d : ℕ} :
    ((ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d)) ≃ᵐ
      ((ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d)) := by
  let T : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) →
      (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) :=
    fun p => (GKEK.kolmogorovMul p.1 p.2, p.2)
  let S : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) →
      (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) :=
    fun p => (GKEK.kolmogorovMul p.1 (GKEK.kolmogorovInv p.2), p.2)
  have hT : Continuous T := by
    dsimp [T]
    exact (repAssociativityContinuousKolmogorovAdd.comp
      (continuous_snd.prodMk continuous_fst)).prodMk continuous_snd
  have hS : Continuous S := by
    dsimp [S]
    exact (repAssociativityContinuousKolmogorovAdd.comp
      ((repAssociativityContinuousKolmogorovInv.comp continuous_snd).prodMk continuous_fst)).prodMk
      continuous_snd
  refine ⟨⟨T, S, ?_, ?_⟩, hT.measurable, hS.measurable⟩
  · intro p
    rcases p with ⟨u, w⟩
    apply Prod.ext
    · change GKEK.kolmogorovMul (GKEK.kolmogorovMul u w)
        (GKEK.kolmogorovInv w) = u
      change -w + (w + u) = u
      simp
    · rfl
  · intro p
    rcases p with ⟨y, w⟩
    apply Prod.ext
    · change GKEK.kolmogorovMul (GKEK.kolmogorovMul y
        (GKEK.kolmogorovInv w)) w = y
      change w + (-w + y) = y
      simp
    · rfl

private theorem repAssociativityFiniteTripleIntegrable {d : ℕ}
    (ρ G : ℝ × GKEK.Phase d → ℝ) (m : Measure (ℝ × GKEK.Phase d))
    [IsFiniteMeasure m] (z : ℝ × GKEK.Phase d)
    (hρsmooth : ContDiff ℝ ∞ ρ) (hGmeas : Measurable G)
    (hρbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖ρ y‖ ≤ C)
    (bρ bm : ℝ) (hρsupport : ∀ y ∈ Function.support ρ, bρ ≤ y.1)
    (hmsupport : ∀ w ∈ m.support, bm ≤ w.1)
    (hGband : IntegrableOn (fun v => ‖G v‖)
      {v : ℝ × GKEK.Phase d | 0 < v.1 ∧ v.1 ≤ z.1 - (bρ + bm)} volume)
    (hGzero : ∀ v, v.1 ≤ 0 → G v = 0) :
    Integrable
      (Function.uncurry fun y w =>
        G (z - y) * ρ (GKEK.kolmogorovMul y (GKEK.kolmogorovInv w)))
      (volume.prod m) := by
  obtain ⟨C, hC0, hC⟩ := hρbound
  let lower : ℝ := bρ + bm
  have hband : IntegrableOn (fun v : ℝ × GKEK.Phase d => ‖G v‖)
      {v | 0 < v.1 ∧ v.1 ≤ z.1 - lower} volume := by
    simpa [lower] using hGband
  have htail := repAssociativityKernelTailIntegrable G z lower hband hGzero
  have hsub : Continuous (fun y : ℝ × GKEK.Phase d => z - y) := by
    change Continuous (fun y => GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z)
    exact repAssociativityContinuousKolmogorovAdd.comp
      (continuous_const.prodMk repAssociativityContinuousKolmogorovInv)
  have hρmap : Continuous
      (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
        GKEK.kolmogorovMul p.1 (GKEK.kolmogorovInv p.2)) := by
    exact repAssociativityContinuousKolmogorovAdd.comp
      ((repAssociativityContinuousKolmogorovInv.comp continuous_snd).prodMk continuous_fst)
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun y w =>
        G (z - y) * ρ (GKEK.kolmogorovMul y (GKEK.kolmogorovInv w)))
      (volume.prod m) := by
    exact ((hGmeas.comp (hsub.measurable.comp measurable_fst)).mul
      (hρsmooth.continuous.measurable.comp hρmap.measurable)).aestronglyMeasurable
  rw [integrable_prod_iff hmeas]
  refine ⟨Filter.Eventually.of_forall ?_, ?_⟩
  · intro y
    have hρsecMeas : Measurable (fun w : ℝ × GKEK.Phase d =>
        ρ (GKEK.kolmogorovMul y (GKEK.kolmogorovInv w))) := by
      exact hρsmooth.continuous.measurable.comp
        ((repAssociativityContinuousKolmogorovAdd.comp
          (repAssociativityContinuousKolmogorovInv.prodMk continuous_const)).measurable)
    have hρsec : Integrable (fun w : ℝ × GKEK.Phase d =>
        ρ (GKEK.kolmogorovMul y (GKEK.kolmogorovInv w))) m := by
      apply (integrable_const C).mono'
      · exact hρsecMeas.aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun w => hC _
    exact hρsec.const_mul (G (z - y))
  · let sectionNorm : ℝ × GKEK.Phase d → ℝ := fun y =>
      ∫ w, ‖G (z - y) * ρ (GKEK.kolmogorovMul y (GKEK.kolmogorovInv w))‖ ∂m
    let factor : ℝ × GKEK.Phase d → ℝ := fun y =>
      if lower ≤ y.1 then C * ‖G (z - y)‖ * (m Set.univ).toReal else 0
    have hfactor : Integrable factor volume := by
      have hmul := htail.const_mul (C * (m Set.univ).toReal)
      refine hmul.congr ?_
      filter_upwards with y
      by_cases hy : lower ≤ y.1
      · simp [factor, Set.indicator, hy]
        ring
      · simp [factor, Set.indicator, hy]
    have hsectionMeas : AEStronglyMeasurable sectionNorm volume := by
      change AEStronglyMeasurable
        (fun y => ∫ w, ‖G (z - y) *
          ρ (GKEK.kolmogorovMul y (GKEK.kolmogorovInv w))‖ ∂m) volume
      exact hmeas.norm.integral_prod_right'
    have hsectionBound : ∀ y, sectionNorm y ≤ factor y := by
      intro y
      have hρsecMeas : Measurable (fun w : ℝ × GKEK.Phase d =>
          ρ (GKEK.kolmogorovMul y (GKEK.kolmogorovInv w))) := by
        exact hρsmooth.continuous.measurable.comp
          ((repAssociativityContinuousKolmogorovAdd.comp
            (repAssociativityContinuousKolmogorovInv.prodMk continuous_const)).measurable)
      have hρsec : Integrable (fun w : ℝ × GKEK.Phase d =>
          ρ (GKEK.kolmogorovMul y (GKEK.kolmogorovInv w))) m := by
        apply (integrable_const C).mono'
        · exact hρsecMeas.aestronglyMeasurable
        · exact Filter.Eventually.of_forall fun w => hC _
      have hsect : Integrable (fun w => G (z - y) *
          ρ (GKEK.kolmogorovMul y (GKEK.kolmogorovInv w))) m :=
        hρsec.const_mul _
      by_cases hy : lower ≤ y.1
      · have hdom : ∀ w, ‖G (z - y) *
            ρ (GKEK.kolmogorovMul y (GKEK.kolmogorovInv w))‖ ≤
            C * ‖G (z - y)‖ := by
          intro w
          rw [norm_mul]
          calc
            ‖G (z - y)‖ * ‖ρ (GKEK.kolmogorovMul y (GKEK.kolmogorovInv w))‖ ≤
                ‖G (z - y)‖ * C :=
              mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
            _ = C * ‖G (z - y)‖ := mul_comm _ _
        have hmono := integral_mono hsect.norm (integrable_const (C * ‖G (z - y)‖)) hdom
        simpa [sectionNorm, factor, hy, mul_assoc, mul_comm, mul_left_comm,
          MeasureTheory.Measure.real_def, Real.norm_eq_abs] using hmono
      · have hzero : ∀ᵐ w ∂m,
            G (z - y) * ρ (GKEK.kolmogorovMul y (GKEK.kolmogorovInv w)) = 0 := by
          filter_upwards [MeasureTheory.Measure.support_mem_ae (μ := m)] with w hw
          by_cases hρ : ρ (GKEK.kolmogorovMul y (GKEK.kolmogorovInv w)) = 0
          · simp [hρ]
          have hρsupport' : GKEK.kolmogorovMul y (GKEK.kolmogorovInv w) ∈
              Function.support ρ := by
            change ρ (GKEK.kolmogorovMul y (GKEK.kolmogorovInv w)) ≠ 0
            exact hρ
          have hρtime := hρsupport _ hρsupport'
          have hwtime := hmsupport w hw
          have htime : (GKEK.kolmogorovMul y (GKEK.kolmogorovInv w)).1 = y.1 - w.1 := by
            change y.1 + -w.1 = y.1 - w.1
            ring
          rw [htime] at hρtime
          have : False := by dsimp [lower] at hy; linarith
          exact this.elim
        have hzeroNorm : sectionNorm y = 0 := by
          dsimp [sectionNorm]
          calc
            (∫ w, ‖G (z - y) *
                ρ (GKEK.kolmogorovMul y (GKEK.kolmogorovInv w))‖ ∂m) =
                ∫ w, (0 : ℝ) ∂m := by
              apply integral_congr_ae
              filter_upwards [hzero] with w hw
              simp [hw]
            _ = 0 := by simp
        rw [hzeroNorm]
        simp [factor, hy]
    have hsectionNormBound : ∀ y, ‖sectionNorm y‖ ≤ factor y := by
      intro y
      have hnonneg : 0 ≤ sectionNorm y := integral_nonneg fun _ => norm_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      exact hsectionBound y
    exact hfactor.mono' hsectionMeas
      (Filter.Eventually.of_forall hsectionNormBound)

private theorem repAssociativityRetardedMeasureConvolutionLocallyIntegrable {d : ℕ}
    (m : Measure (ℝ × GKEK.Phase d)) [IsFiniteMeasure m]
    (bm : ℝ) (hmsupport : ∀ w ∈ m.support, bm ≤ w.1) :
    LocallyIntegrable
      (fun z => ∫ w, GKEK.Internal.Regularity.retardedKernel (z - w).1
        (z - w).2 ∂m) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨_, T, hKT⟩ := repAssociativityCompactTimeBounds hK
  have hZero : Integrable (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) volume :=
    integrable_zero _ _ _
  have hZeroPos : Integrable (fun _ : ℝ × GKEK.Phase d => (0 : GKEK.Pos d)) volume :=
    integrable_zero _ _ _
  have hZeroSupport : ∀ z ∈ Function.support (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)),
      bm ≤ z.1 := by
    intro z hz
    simp at hz
  have hZeroPosSupport : ∀ z ∈ Function.support
      (fun _ : ℝ × GKEK.Phase d => (0 : GKEK.Pos d)), bm ≤ z.1 := by
    intro z hz
    simp at hz
  have hRI := retardedConvolutionIntegrability bm T (fun _ => 0) (fun _ => 0) m
    hZero hZeroPos hZeroSupport hZeroPosSupport hmsupport K hK.isClosed.measurableSet
    (by intro z hz; exact (hKT z hz).2)
  dsimp only at hRI
  exact hRI.2.2.2.2.2.1

private theorem repAssociativityFiniteMeasureClause {d : ℕ}
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρsmooth : ContDiff ℝ ∞ ρ)
    (hρcompact : HasCompactSupport ρ) (m : Measure (ℝ × GKEK.Phase d))
    [IsFiniteMeasure m] (hmcompact : IsCompact m.support) :
    ∀ z, ∃ _hI₁ : Integrable (fun y =>
      GKEK.Internal.Regularity.retardedKernel (z - y).1 (z - y).2 *
        (∫ w, ρ (GKEK.kolmogorovMul y (GKEK.kolmogorovInv w)) ∂m)) volume,
      ∃ _hI₂ : Integrable (fun y =>
        (∫ w, GKEK.Internal.Regularity.retardedKernel
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv w) (z - y)).1
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv w) (z - y)).2 ∂m) * ρ y) volume,
      (∫ y, GKEK.Internal.Regularity.retardedKernel (z - y).1 (z - y).2 *
          (∫ w, ρ (GKEK.kolmogorovMul y (GKEK.kolmogorovInv w)) ∂m) ∂volume =
        ∫ y, (∫ w, GKEK.Internal.Regularity.retardedKernel
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv w) (z - y)).1
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv w) (z - y)).2 ∂m) * ρ y ∂volume) := by
  intro z
  let G : ℝ × GKEK.Phase d → ℝ := fun v =>
    GKEK.Internal.Regularity.retardedKernel v.1 v.2
  let mρ : ℝ × GKEK.Phase d → ℝ := fun v =>
    ∫ w, ρ (GKEK.kolmogorovMul v (GKEK.kolmogorovInv w)) ∂m
  let Gconvm : ℝ × GKEK.Phase d → ℝ := fun v =>
    ∫ w, G (GKEK.kolmogorovMul (GKEK.kolmogorovInv w) v) ∂m
  obtain ⟨Cρ, hCρ0, hCρ⟩ :=
    repAssociativityContinuousCompactBound ρ hρsmooth.continuous hρcompact
  obtain ⟨bρ, hbρ⟩ := repAssociativityCompactSupportTimeLowerBound hρcompact
  have hρsupport : ∀ y ∈ Function.support ρ, bρ ≤ y.1 := hbρ
  obtain ⟨bm, _, hmb⟩ := repAssociativityCompactTimeBounds hmcompact
  have hmsupport : ∀ w ∈ m.support, bm ≤ w.1 := fun w hw => (hmb w hw).1
  have hρsection : ∀ y, Integrable
      (fun w : ℝ × GKEK.Phase d =>
        ρ (GKEK.kolmogorovMul y (GKEK.kolmogorovInv w))) m := by
    intro y
    have hmρmap : Measurable (fun w : ℝ × GKEK.Phase d =>
        ρ (GKEK.kolmogorovMul y (GKEK.kolmogorovInv w))) := by
      apply hρsmooth.continuous.measurable.comp
      exact (repAssociativityContinuousKolmogorovAdd.comp
        (repAssociativityContinuousKolmogorovInv.prodMk continuous_const)).measurable
    apply (integrable_const Cρ).mono' hmρmap.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun w => hCρ _
  have hmρaesm : AEStronglyMeasurable mρ volume := by
    have hmap : Measurable
        (Function.uncurry fun y w =>
          ρ (GKEK.kolmogorovMul y (GKEK.kolmogorovInv w))) := by
      change Measurable (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
        ρ (GKEK.kolmogorovMul p.1 (GKEK.kolmogorovInv p.2)))
      have hρmap : Continuous
          (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
            GKEK.kolmogorovMul p.1 (GKEK.kolmogorovInv p.2)) := by
        exact repAssociativityContinuousKolmogorovAdd.comp
          ((repAssociativityContinuousKolmogorovInv.comp continuous_snd).prodMk continuous_fst)
      exact hρsmooth.continuous.measurable.comp hρmap.measurable
    change AEStronglyMeasurable
      (fun y => ∫ w, ρ (GKEK.kolmogorovMul y (GKEK.kolmogorovInv w)) ∂m) volume
    exact hmap.aestronglyMeasurable.integral_prod_right'
  have hmρbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖mρ y‖ ≤ C := by
    let C : ℝ := Cρ * (m Set.univ).toReal
    have hC0 : 0 ≤ C := mul_nonneg hCρ0 ENNReal.toReal_nonneg
    refine ⟨C, hC0, ?_⟩
    intro y
    have hρy := hρsection y
    calc
      ‖mρ y‖ ≤ ∫ w, ‖ρ (GKEK.kolmogorovMul y (GKEK.kolmogorovInv w))‖ ∂m :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ _w : ℝ × GKEK.Phase d, Cρ ∂m :=
        integral_mono hρy.norm (integrable_const Cρ) (fun w => hCρ _)
      _ = C := by
        dsimp [C]
        simp [MeasureTheory.Measure.real_def]
        ring
  have hmρzero : ∀ y, y.1 < bρ + bm → mρ y = 0 := by
    intro y hy
    have hzero : ∀ᵐ w ∂m,
        ρ (GKEK.kolmogorovMul y (GKEK.kolmogorovInv w)) = 0 := by
      filter_upwards [MeasureTheory.Measure.support_mem_ae (μ := m)] with w hw
      by_cases hρ : ρ (GKEK.kolmogorovMul y (GKEK.kolmogorovInv w)) = 0
      · exact hρ
      have hρs : GKEK.kolmogorovMul y (GKEK.kolmogorovInv w) ∈ Function.support ρ := by
        change ρ (GKEK.kolmogorovMul y (GKEK.kolmogorovInv w)) ≠ 0
        exact hρ
      have hρt := hρsupport _ hρs
      have hwt := hmsupport w hw
      have ht : (GKEK.kolmogorovMul y (GKEK.kolmogorovInv w)).1 = y.1 - w.1 := by
        change y.1 + -w.1 = y.1 - w.1
        ring
      rw [ht] at hρt
      have : False := by linarith
      exact this.elim
    calc
      mρ y = ∫ w, ρ (GKEK.kolmogorovMul y (GKEK.kolmogorovInv w)) ∂m := rfl
      _ = ∫ w, (0 : ℝ) ∂m := by
        apply integral_congr_ae
        exact hzero
      _ = 0 := by simp
  have hGband : IntegrableOn (fun v : ℝ × GKEK.Phase d => ‖G v‖)
      {v | 0 < v.1 ∧ v.1 ≤ z.1 - (bρ + bm)} volume := by
    simpa [G, Real.norm_eq_abs] using
      (retardedKernelBandIntegrable (d := d) (c := z.1 - (bρ + bm)))
  have hGzero : ∀ v, v.1 ≤ 0 → G v = 0 := by
    intro v hv
    simp [G, retardedKernel, hv]
  have hGmeas : Measurable G := by
    simpa [G] using repAssociativityKernelMeasurable (d := d)
  have hI₁ := repAssociativityKernelMulLowerIntegrable G mρ z (bρ + bm)
    hGband hGzero hGmeas hmρaesm hmρbound hmρzero
  have hconvLoc := repAssociativityRetardedMeasureConvolutionLocallyIntegrable m bm hmsupport
  have hI₂ := repAssociativityLocallyIntegrableMulCompact Gconvm ρ z hconvLoc
    hρcompact hρsmooth.continuous.measurable.aestronglyMeasurable
    ⟨Cρ, hCρ0, hCρ⟩
  let f : ((ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d)) → ℝ := fun p =>
    G (z - p.1) * ρ (GKEK.kolmogorovMul p.1 (GKEK.kolmogorovInv p.2))
  have hprod : Integrable f (volume.prod m) := by
    exact repAssociativityFiniteTripleIntegrable ρ G m z hρsmooth hGmeas
      ⟨Cρ, hCρ0, hCρ⟩ bρ bm hρsupport hmsupport hGband hGzero
  let H : ((ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d)) → ℝ := fun p =>
    ρ p.1 * G (GKEK.kolmogorovMul (GKEK.kolmogorovInv p.2) (z - p.1))
  have hT := repAssociativityTwistMeasurePreserving m
  have hTrans : Integrable (fun p => f (GKEK.kolmogorovMul p.1 p.2, p.2))
      (volume.prod m) := hT.integrable_comp_of_integrable hprod
  have htransEq : (fun p => f (GKEK.kolmogorovMul p.1 p.2, p.2)) = H := by
    funext p
    rcases p with ⟨u, w⟩
    have hρarg : GKEK.kolmogorovMul (GKEK.kolmogorovMul u w)
        (GKEK.kolmogorovInv w) = u := by
      change -w + (w + u) = u
      simp
    have hGarg : z - GKEK.kolmogorovMul u w =
        GKEK.kolmogorovMul (GKEK.kolmogorovInv w) (z - u) := by
      change GKEK.kolmogorovMul
          (GKEK.kolmogorovInv (GKEK.kolmogorovMul u w)) z =
        GKEK.kolmogorovMul (GKEK.kolmogorovInv w)
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv u) z)
      apply Prod.ext
      · simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
        ring
      · apply WithLp.ofLp_injective 2
        simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv, GKEK.Phase.mk,
          WithLp.ofLp_toLp]
        apply Prod.ext
        · ext i
          simp [GKEK.Phase.q, GKEK.Phase.p]
          ring
        · ext i
          simp [GKEK.Phase.p]
          ring
    dsimp [f, H]
    rw [hρarg, hGarg]
    ring
  have hHint : Integrable H (volume.prod m) := by
    exact hTrans.congr (Filter.Eventually.of_forall fun p => (congrFun htransEq p))
  have hHmeas : AEStronglyMeasurable H (volume.prod m) := by
    have hGarg : Continuous
        (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
          GKEK.kolmogorovMul (GKEK.kolmogorovInv p.2) (z - p.1)) := by
      exact repAssociativityContinuousKolmogorovAdd.comp
        ((repAssociativityContinuousKolmogorovAdd.comp
          (continuous_const.prodMk (repAssociativityContinuousKolmogorovInv.comp continuous_fst))).prodMk
          (repAssociativityContinuousKolmogorovInv.comp continuous_snd))
    have hGmap : Measurable
        (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
          G (GKEK.kolmogorovMul (GKEK.kolmogorovInv p.2) (z - p.1))) :=
      hGmeas.comp hGarg.measurable
    have hρmap : Measurable (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) => ρ p.1) :=
      hρsmooth.continuous.measurable.comp measurable_fst
    exact (hρmap.mul hGmap).aestronglyMeasurable
  have hHsections : ∀ᵐ u ∂volume, Integrable (fun w => H (u, w)) m :=
    (integrable_prod_iff hHmeas).mp hHint |>.1
  have htwistToFun :
      (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
        (GKEK.kolmogorovMul p.1 p.2, p.2)) =
          (repAssociativityTwistMeasurableEquiv (d := d) :
            ((ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d)) →
              ((ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d))) := by
    funext p
    rfl
  have htwistEmbedding : MeasurableEmbedding
      (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
        (GKEK.kolmogorovMul p.1 p.2, p.2)) := by
    rw [htwistToFun]
    exact (repAssociativityTwistMeasurableEquiv (d := d)).measurableEmbedding
  have hchange :
      (∫ p, f (GKEK.kolmogorovMul p.1 p.2, p.2) ∂(volume.prod m)) =
        ∫ p, f p ∂(volume.prod m) := by
    exact hT.integral_comp htwistEmbedding f
  have hleftProd : (∫ y, G (z - y) * mρ y ∂volume) =
      ∫ p, f p ∂(volume.prod m) := by
    calc
      (∫ y, G (z - y) * mρ y ∂volume) =
          ∫ y, ∫ w, G (z - y) *
            ρ (GKEK.kolmogorovMul y (GKEK.kolmogorovInv w)) ∂m ∂volume := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by
          change G (z - y) * (∫ w,
            ρ (GKEK.kolmogorovMul y (GKEK.kolmogorovInv w)) ∂m) = _
          rw [← integral_const_mul]
      _ = ∫ p, f p ∂(volume.prod m) := MeasureTheory.integral_integral hprod
  have hrightProd : (∫ p, H p ∂(volume.prod m)) =
      ∫ u, Gconvm (z - u) * ρ u ∂volume := by
    calc
      (∫ p, H p ∂(volume.prod m)) =
          ∫ u, ∫ w, ρ u *
            G (GKEK.kolmogorovMul (GKEK.kolmogorovInv w) (z - u)) ∂m ∂volume := by
        simpa [H] using MeasureTheory.integral_prod H hHint
      _ = ∫ u, Gconvm (z - u) * ρ u ∂volume := by
        apply integral_congr_ae
        filter_upwards [hHsections] with u hu
        by_cases hρu : ρ u = 0
        · simp [hρu, Gconvm]
        · have hGsect : Integrable
              (fun w => G (GKEK.kolmogorovMul (GKEK.kolmogorovInv w) (z - u))) m := by
            have h := hu.const_mul (ρ u)⁻¹
            simpa [H, hρu] using h
          change (∫ w, ρ u *
              G (GKEK.kolmogorovMul (GKEK.kolmogorovInv w) (z - u)) ∂m) = _
          rw [integral_const_mul]
          simp [Gconvm, mul_comm]
  have heq : (∫ y, G (z - y) * mρ y ∂volume) =
      ∫ y, Gconvm (z - y) * ρ y ∂volume := by
    calc
      (∫ y, G (z - y) * mρ y ∂volume) = ∫ p, f p ∂(volume.prod m) := hleftProd
      _ = ∫ p, f (GKEK.kolmogorovMul p.1 p.2, p.2) ∂(volume.prod m) := hchange.symm
      _ = ∫ p, H p ∂(volume.prod m) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun p => congrFun htransEq p
      _ = ∫ y, Gconvm (z - y) * ρ y ∂volume := hrightProd
  refine ⟨?_, ?_, ?_⟩
  · simpa [G, mρ] using hI₁
  · simpa [G, Gconvm] using hI₂
  · simpa [G, mρ, Gconvm] using heq

/-- The associativity step in the proof of the whole-space retarded representation: the scalar
kernel case of mollifier and retarded-convolution reassociation. -/
theorem retardedConvolutionAssociativityScalarPart {d : ℕ}
    (ρ h : ℝ × GKEK.Phase d → ℝ) (hρsmooth : ContDiff ℝ ∞ ρ)
    (hρcompact : HasCompactSupport ρ) (hh : Integrable h)
    (hhCompact : HasCompactSupport h) :
    let G : ℝ × GKEK.Phase d → ℝ := fun z =>
      GKEK.Internal.Regularity.retardedKernel z.1 z.2
    let hρ : ℝ × GKEK.Phase d → ℝ := fun z =>
      ∫ z', h (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρ z' ∂volume
    let Gconvh : ℝ × GKEK.Phase d → ℝ := fun z =>
      ∫ z', G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z' ∂volume
    ∀ z, (∃ _hI₁ : Integrable (fun z' =>
        G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * hρ z') volume,
      ∃ _hI₂ : Integrable (fun z' =>
        Gconvh (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρ z') volume,
      (∫ z', G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * hρ z' ∂volume =
        ∫ z', Gconvh (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρ z' ∂volume)) := by
  dsimp
  exact repAssociativityScalarClause ρ h hρsmooth hρcompact hh hhCompact

/-- The associativity step in the proof of the whole-space retarded representation: the retarded
convolution reassociates with a smooth compactly supported group mollifier for the scalar kernel,
its first derivative kernel, and a compactly supported finite measure. -/
theorem retardedConvolutionAssociativity {d : ℕ}
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρsmooth : ContDiff ℝ ∞ ρ)
    (hρcompact : HasCompactSupport ρ) (_hρnonneg : ∀ z, 0 ≤ ρ z)
    (_hρmass : ∫ z, ρ z ∂volume = 1)
    (h : ℝ × GKEK.Phase d → ℝ) (F : ℝ × GKEK.Phase d → GKEK.Pos d)
    (m : Measure (ℝ × GKEK.Phase d)) (hh : Integrable h) (hF : Integrable F)
    [IsFiniteMeasure m] (hhCompact : HasCompactSupport h)
    (hFCompact : HasCompactSupport F) (hmCompact : IsCompact m.support) :
    let G : ℝ × GKEK.Phase d → ℝ := fun z =>
      GKEK.Internal.Regularity.retardedKernel z.1 z.2
    let k₁ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
      z.1 • GKEK.gradQ G z + GKEK.gradP G z
    let hρ : ℝ × GKEK.Phase d → ℝ := fun z =>
      ∫ z', h (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρ z' ∂volume
    let Gconvh : ℝ × GKEK.Phase d → ℝ := fun z =>
      ∫ z', G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z' ∂volume
    let Fρ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
      ∫ z', ρ z' • F (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂volume
    let k1convF : ℝ × GKEK.Phase d → ℝ := fun z =>
      ∫ z', inner ℝ
        (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F z') ∂volume
    let mρ : ℝ × GKEK.Phase d → ℝ := fun z =>
      ∫ w, ρ (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w)) ∂m
    let Gconvm : ℝ × GKEK.Phase d → ℝ := fun z =>
      ∫ w, G (GKEK.kolmogorovMul (GKEK.kolmogorovInv w) z) ∂m
    ∀ z,
      (∃ _hI₁ : Integrable (fun z' =>
          G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * hρ z') volume,
        ∃ _hI₂ : Integrable (fun z' =>
          Gconvh (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρ z') volume,
        (∫ z', G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * hρ z' ∂volume =
          ∫ z', Gconvh (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρ z' ∂volume)) ∧
      (∃ _hI₁ : Integrable (fun z' =>
          inner ℝ (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (Fρ z')) volume,
        ∃ _hI₂ : Integrable (fun z' =>
          k1convF (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρ z') volume,
        (∫ z', inner ℝ
            (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (Fρ z') ∂volume =
          ∫ z', k1convF (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρ z' ∂volume)) ∧
      (∃ _hI₁ : Integrable (fun z' =>
          G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * mρ z') volume,
        ∃ _hI₂ : Integrable (fun z' =>
          Gconvm (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρ z') volume,
        (∫ z', G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * mρ z' ∂volume =
          ∫ z', Gconvm (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * ρ z' ∂volume)) := by
  dsimp
  intro z
  exact ⟨repAssociativityScalarClause ρ h hρsmooth hρcompact hh hhCompact z,
    repAssociativityVectorClause ρ hρsmooth hρcompact F hF hFCompact z,
    repAssociativityFiniteMeasureClause ρ hρsmooth hρcompact m hmCompact z⟩

end GKEK.Internal.Regularity

end
