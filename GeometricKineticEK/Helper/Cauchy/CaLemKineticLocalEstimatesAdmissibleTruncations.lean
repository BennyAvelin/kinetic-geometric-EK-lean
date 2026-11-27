/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRule
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesAdmissibleTruncations.AdjointPotential
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesAdmissibleTruncations.SmoothConvexApprox
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesAdmissibleTruncations.SmoothOrdinaryPairing
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesAdmissibleTruncations.OrdinaryPairingLimit

import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.UnifTight
import TauCeti.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # Admissible truncations in local kinetic estimates -/

@[expose] public section

open Filter MeasureTheory Metric Set TestFunction Topology TopologicalSpace
open scoped Convolution ContDiff Distributions ENNReal Topology

namespace GKEK.Internal.Cauchy

/-- Helper for the admissible truncations step in the proof of Lemma
(ca:lem:kinetic-local-estimates): nonpositivity on `{u > 0}` implies nonpositivity on every
positive-level active set. -/
theorem kineticLocalEstimatesAdmissibleTruncations_activeSourceSign
    {d : ℕ} (D : Set (ℝ × Phase d)) (s u : ℝ × Phase d → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hs : ∀ᵐ z ∂volume.restrict D, 0 < u z → s z ≤ 0) :
    ∀ᵐ z ∂volume.restrict D, C < u z → s z ≤ 0 := by
  filter_upwards [hs] with z hz hzu
  exact hz (lt_of_le_of_lt hC hzu)

/-- Helper for the admissible truncations step in the proof of Lemma
(ca:lem:kinetic-local-estimates): the absorption source has the favorable sign on the positive set.
-/
theorem kineticLocalEstimatesAdmissibleTruncations_absorptionSourceSign
    {d : ℕ} (D : Set (ℝ × Phase d)) (c u : ℝ × Phase d → ℝ)
    (hc : ∀ᵐ z ∂volume.restrict D, 0 ≤ c z)
    (hu : ∀ᵐ z ∂volume.restrict D, 0 ≤ u z) :
    ∀ᵐ z ∂volume.restrict D, 0 < u z → -c z * u z ≤ 0 := by
  filter_upwards [hc, hu] with z hcz huz hzu
  simpa [neg_mul] using neg_nonpos.mpr (mul_nonneg hcz huz)

set_option linter.style.haveILetI false in
/-- Helper for the admissible truncations step in the proof of Lemma
(ca:lem:kinetic-local-estimates): a positive-level truncation preserves local `L²`. -/
theorem kineticLocalEstimatesAdmissibleTruncations_truncationValueLocallyMemLp
    {d : ℕ} {D : Set (ℝ × Phase d)} (u : ℝ × Phase d → ℝ) (C : ℝ)
    (hu : LocallyMemLpOn volume D u) :
    LocallyMemLpOn volume D (fun z => max (u z - C) 0) := by
  intro K hK hKD
  letI truncationValueFiniteRestrict : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hconst : MemLp (fun _ : ℝ × Phase d => C) 2 (volume.restrict K) := memLp_const _
  have hshift : MemLp (fun z => u z - C) 2 (volume.restrict K) := (hu K hK hKD).sub hconst
  simpa using hshift.pos_part

/-- Helper for the admissible truncations step in the proof of Lemma
(ca:lem:kinetic-local-estimates): the strict-active-set gradient representative is in `L²`. -/
theorem kineticLocalEstimatesAdmissibleTruncations_maskedGradientMemLp
    {d : ℕ} (D : Set (ℝ × Phase d)) (u : ℝ × Phase d → ℝ)
    (G : ℝ × Phase d → Pos d) (C : ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict D))
    (hG : MemLp G 2 (volume.restrict D)) :
    MemLp (fun z => Set.indicator {z | C < u z} (fun _ => (1 : ℝ)) z • G z)
      2 (volume.restrict D) := by
  let μ := volume.restrict D
  have hset : NullMeasurableSet {z | C < u z} μ :=
    nullMeasurableSet_lt
      (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ × Phase d => C) μ).aemeasurable
      hu.aemeasurable
  have hind : MemLp (Set.indicator {z | C < u z} G) 2 μ := hG.indicator hset
  have heq : (fun z => Set.indicator {z | C < u z} (fun _ => (1 : ℝ)) z • G z) =
      Set.indicator {z | C < u z} G := by
    funext z
    by_cases hz : C < u z <;> simp [hz]
  exact heq ▸ hind

/-- Helper for the admissible truncations step in the proof of Lemma
(ca:lem:kinetic-local-estimates): the strict-active-set gradient is locally `L²` when the original
function and gradient are locally `L²`. -/
theorem kineticLocalEstimatesAdmissibleTruncations_maskedGradientLocallyMemLp
    {d : ℕ} {D : Set (ℝ × Phase d)} (u : ℝ × Phase d → ℝ)
    (G : ℝ × Phase d → Pos d) (C : ℝ)
    (hu : LocallyMemLpOn volume D u) (hG : LocallyMemLpOn volume D G) :
    LocallyMemLpOn volume D
      (fun z => Set.indicator {z | C < u z} (fun _ => (1 : ℝ)) z • G z) := by
  intro K hK hKD
  let μ := volume.restrict K
  have hset : NullMeasurableSet {z | C < u z} μ :=
    nullMeasurableSet_lt
      (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ × Phase d => C) μ).aemeasurable
      (hu K hK hKD).aestronglyMeasurable.aemeasurable
  have hind : MemLp (Set.indicator {z | C < u z} G) 2 μ := (hG K hK hKD).indicator hset
  have heq : (fun z => Set.indicator {z | C < u z} (fun _ => (1 : ℝ)) z • G z) =
      Set.indicator {z | C < u z} G := by
    funext z
    by_cases hz : C < u z <;> simp [hz]
  exact heq ▸ hind


/-! Directional composition uses local convolution and Tau Ceti's weak-derivative limit API. -/

private theorem cauchyTruncMemLpBoundedComp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {u : α → ℝ} (hu : MemLp u 2 μ) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 1 β) (hβb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv β x| ≤ C) :
    MemLp (fun z => β (u z)) 2 μ := by
  obtain ⟨C, hC, hCb⟩ := hβb
  let f : ℝ → ℝ := fun x => β x - β 0
  have hf : ContDiff ℝ 1 f := hβ.sub contDiff_const
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv (x : ℝ) : deriv f x = deriv β x := by simp [f]
  have hderivBound (x : ℝ) : ‖deriv f x‖₊ ≤ C.toNNReal := by
    rw [hderiv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      Real.coe_toNNReal C hC]
    exact hCb x
  have hLip : LipschitzWith C.toNNReal f :=
    lipschitzWith_of_nnNorm_deriv_le (hf.differentiable one_ne_zero) hderivBound
  have hcomp : MemLp (fun z => f (u z)) 2 μ := hLip.comp_memLp hf0 hu
  have hconst : MemLp (fun _ : α => β 0) 2 μ := memLp_const _
  have hsum := hcomp.add hconst
  convert hsum using 1
  ext z
  simp [f]

private theorem cauchyTruncMemLpBoundedScalarDerivMul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u g : α → ℝ} (hu : AEStronglyMeasurable u μ)
    (hg : MemLp g 2 μ) {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hβb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv β x| ≤ C) :
    MemLp (fun z => deriv β (u z) * g z) 2 μ := by
  obtain ⟨C, hC, hCb⟩ := hβb
  have hc : AEStronglyMeasurable (fun z => deriv β (u z)) μ :=
    (hβ.continuous_deriv le_rfl).comp_aestronglyMeasurable hu
  refine hg.of_le_mul (c := C) (hc.mul hg.aestronglyMeasurable) ?_
  filter_upwards with z
  calc
    ‖deriv β (u z) * g z‖ = |deriv β (u z)| * ‖g z‖ := by rw [norm_mul, Real.norm_eq_abs]
    _ ≤ C * ‖g z‖ := mul_le_mul_of_nonneg_right (hCb (u z)) (norm_nonneg _)

private theorem cauchyTruncWeakLineDerivBoundedComp {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} {u g : E → ℝ} {v : E}
    (hu : ∀ K : Set E, IsCompact K → K ⊆ (Ω : Set E) → MemLp u 2 (μ.restrict K))
    (hg : ∀ K : Set E, IsCompact K → K ⊆ (Ω : Set E) → MemLp g 2 (μ.restrict K))
    (hweak : TauCeti.HasWeakLineDerivOn μ Ω u g v) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 1 β) (hβb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv β x| ≤ C) :
    TauCeti.HasWeakLineDerivOn μ Ω (fun x => β (u x))
      (fun x => deriv β (u x) * g x) v := by
  have huLoc : LocallyIntegrableOn u (Ω : Set E) μ :=
    locallyIntegrableOn_iff_forall_isCompact_closure.2 fun V hVc hVΩ => by
      have c10SobolevCompactRestrict : IsFiniteMeasure (μ.restrict (closure (V : Set E))) :=
        isFiniteMeasure_restrict.2 hVc.measure_lt_top.ne
      have hInt : IntegrableOn u (V : Set E) μ := (((memLp_one_iff_integrable).1
        ((hu (closure (V : Set E)) hVc hVΩ).mono_exponent one_le_two)).mono_measure
          (Measure.restrict_mono_set μ subset_closure))
      exact hInt.locallyIntegrableOn
  have hgLoc : LocallyIntegrableOn g (Ω : Set E) μ :=
    locallyIntegrableOn_iff_forall_isCompact_closure.2 fun V hVc hVΩ => by
      have c10SobolevCompactRestrict : IsFiniteMeasure (μ.restrict (closure (V : Set E))) :=
        isFiniteMeasure_restrict.2 hVc.measure_lt_top.ne
      have hInt : IntegrableOn g (V : Set E) μ := (((memLp_one_iff_integrable).1
        ((hg (closure (V : Set E)) hVc hVΩ).mono_exponent one_le_two)).mono_measure
          (Measure.restrict_mono_set μ subset_closure))
      exact hInt.locallyIntegrableOn
  have hcompLp : ∀ K : Set E, IsCompact K → K ⊆ (Ω : Set E) →
      MemLp (fun x => β (u x)) 2 (μ.restrict K) := by
    intro K hK hKΩ
    have c10SobolevLocalCompactRestrict : IsFiniteMeasure (μ.restrict K) :=
      isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    exact cauchyTruncMemLpBoundedComp (hu K hK hKΩ) hβ hβb
  have hgradLp : ∀ K : Set E, IsCompact K → K ⊆ (Ω : Set E) →
      MemLp (fun x => deriv β (u x) * g x) 2 (μ.restrict K) := by
    intro K hK hKΩ
    exact cauchyTruncMemLpBoundedScalarDerivMul (hu K hK hKΩ).aestronglyMeasurable
      (hg K hK hKΩ) hβ hβb
  have hcompLoc : LocallyIntegrableOn (fun x => β (u x)) (Ω : Set E) μ :=
    locallyIntegrableOn_iff_forall_isCompact_closure.2 fun V hVc hVΩ => by
      have c10SobolevoCompCompactRestrict : IsFiniteMeasure (μ.restrict (closure (V : Set E))) :=
        isFiniteMeasure_restrict.2 hVc.measure_lt_top.ne
      have hInt : IntegrableOn (fun x => β (u x)) (V : Set E) μ := (((memLp_one_iff_integrable).1
        ((hcompLp (closure (V : Set E)) hVc hVΩ).mono_exponent one_le_two)).mono_measure
          (Measure.restrict_mono_set μ subset_closure))
      exact hInt.locallyIntegrableOn
  have hgradLoc : LocallyIntegrableOn (fun x => deriv β (u x) * g x) (Ω : Set E) μ :=
    locallyIntegrableOn_iff_forall_isCompact_closure.2 fun V hVc hVΩ => by
      have c10SobolevoGradCompactRestrict : IsFiniteMeasure (μ.restrict (closure (V : Set E))) :=
        isFiniteMeasure_restrict.2 hVc.measure_lt_top.ne
      have hInt : IntegrableOn (fun x => deriv β (u x) * g x) (V : Set E) μ :=
        (((memLp_one_iff_integrable).1
          ((hgradLp (closure (V : Set E)) hVc hVΩ).mono_exponent one_le_two)).mono_measure
            (Measure.restrict_mono_set μ subset_closure))
      exact hInt.locallyIntegrableOn
  rw [TauCeti.hasWeakLineDerivOn_iff_forall_isCompact_closure]
  intro V hVc hVΩ
  let S : Set E := closure (V : Set E)
  obtain ⟨δ, hδ, hδΩ⟩ := hVc.exists_cthickening_subset_open Ω.isOpen hVΩ
  let O : Opens E := ⟨thickening δ S, isOpen_thickening⟩
  have hOc : (O : Set E) ⊆ cthickening δ S := thickening_subset_cthickening δ S
  have hOS : (O : Set E) ⊆ (Ω : Set E) := hOc.trans hδΩ
  have hSO : S ⊆ (O : Set E) := self_subset_thickening hδ S
  have hcompactO : IsCompact (cthickening δ S) := hVc.cthickening
  have huO : IntegrableOn u (O : Set E) μ :=
    (huLoc.integrableOn_compact_subset hδΩ hcompactO).mono_set hOc
  have hgO : IntegrableOn g (O : Set E) μ :=
    (hgLoc.integrableOn_compact_subset hδΩ hcompactO).mono_set hOc
  let uext : E → ℝ := (O : Set E).indicator u
  let gext : E → ℝ := (O : Set E).indicator g
  have huExt : Integrable uext μ := by
    exact (huO.integrable_indicator O.isOpen.measurableSet)
  have hgExt : Integrable gext μ := by
    exact (hgO.integrable_indicator O.isOpen.measurableSet)
  have hweakO : TauCeti.HasWeakLineDerivOn μ O uext gext v :=
    (hweak.mono (show O ≤ Ω from SetLike.coe_subset_coe.mpr hOS)).indicator
  obtain ⟨φ, hφ, hsupp⟩ :=
    ContDiffBump.exists_seq_sub_tsupport_subset (μ := μ) hVc hSO
  let fn : ℕ → E → ℝ := fun n =>
    (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] uext
  let gn : ℕ → E → ℝ := fun n =>
    (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] gext
  have hfnSmooth (n : ℕ) : ContDiff ℝ ∞ (fn n) := by
    dsimp [fn]
    exact (φ n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ)
      (φ n).contDiff_normed huExt.locallyIntegrable
  have hgnSmooth (n : ℕ) : ContDiff ℝ ∞ (gn n) := by
    dsimp [gn]
    exact (φ n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ)
      (φ n).contDiff_normed hgExt.locallyIntegrable
  have hweakFn (n : ℕ) : TauCeti.HasWeakLineDerivOn μ V
      (fun x => β (fn n x)) (fun x => deriv β (fn n x) * gn n x) v := by
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt ?_ ?_ fun x hx => ?_
    · exact ((hβ.continuous.comp (hfnSmooth n).continuous).locallyIntegrable).locallyIntegrableOn
        (V : Set E)
    · exact ((((hβ.continuous_deriv le_rfl).comp (hfnSmooth n).continuous).mul
        (hgnSmooth n).continuous).locallyIntegrable).locallyIntegrableOn (V : Set E)
    · have hline := hweakO.hasLineDerivAt_convolution_right huExt.locallyIntegrable
        ((φ n).normed μ) (φ n).contDiff_normed (φ n).hasCompactSupport_normed x (hsupp n x hx)
      have hlineFn : HasLineDerivAt ℝ (fn n) (gn n x) x v := by
        simpa [fn, gn, convolution_flip] using hline
      have hfnDeriv : HasFDerivAt (fn n) (fderiv ℝ (fn n) x) x :=
        ((hfnSmooth n).differentiable (by simp) x).hasFDerivAt
      have hβDeriv : HasFDerivAt β (fderiv ℝ β (fn n x)) (fn n x) :=
        (hβ.differentiable one_ne_zero (fn n x)).hasFDerivAt
      have hdir : fderiv ℝ (fn n) x v = gn n x :=
        (hfnDeriv.hasLineDerivAt v).unique hlineFn
      have hchain := (hβDeriv.comp x hfnDeriv).hasLineDerivAt v
      convert hchain using 1
      · rfl
      · simp [ContinuousLinearMap.comp_apply, hdir]
        ring
  have hfnMem (n : ℕ) : MemLp (fn n) 1 μ := by
    apply memLp_one_iff_integrable.mpr
    simpa [fn] using (φ n).integrable_normed.integrable_convolution
      (ContinuousLinearMap.lsmul ℝ ℝ) huExt
  have hgnMem (n : ℕ) : MemLp (gn n) 1 μ := by
    apply memLp_one_iff_integrable.mpr
    simpa [gn] using (φ n).integrable_normed.integrable_convolution
      (ContinuousLinearMap.lsmul ℝ ℝ) hgExt
  have huExtMem : MemLp uext 1 μ := memLp_one_iff_integrable.mpr huExt
  have hgExtMem : MemLp gext 1 μ := memLp_one_iff_integrable.mpr hgExt
  have hfnConv : Tendsto (fun n => eLpNorm (fn n - uext) 1 μ) atTop (𝓝 0) := by
    simpa [fn] using TauCeti.tendsto_eLpNorm_normed_convolution_sub ENNReal.one_ne_top hφ huExtMem
  have hgnConv : Tendsto (fun n => eLpNorm (gn n - gext) 1 μ) atTop (𝓝 0) := by
    simpa [gn] using TauCeti.tendsto_eLpNorm_normed_convolution_sub ENNReal.one_ne_top hφ hgExtMem
  obtain ⟨C, hC, hCb⟩ := hβb
  let D : ℝ := C + 1
  have hD : 0 < D := by dsimp [D]; linarith
  let P : ℝ → ℝ := fun t => (β t - β 0) / D
  have hPcont : Continuous P := by
    dsimp [P]
    exact (hβ.continuous.sub continuous_const).div_const D
  let q : ℝ → ℝ := fun t => β t - β 0
  have hq : ContDiff ℝ 1 q := hβ.sub contDiff_const
  have hq0 : q 0 = 0 := by simp [q]
  have hqderiv (t : ℝ) : deriv q t = deriv β t := by simp [q]
  have hqderivBound (t : ℝ) : ‖deriv q t‖₊ ≤ C.toNNReal := by
    rw [hqderiv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      Real.coe_toNNReal C hC]
    exact hCb t
  have hqLip : LipschitzWith C.toNNReal q :=
    lipschitzWith_of_nnNorm_deriv_le (hq.differentiable one_ne_zero) hqderivBound
  have hqNorm (t : ℝ) : ‖q t‖ ≤ C * ‖t‖ := by
    have ht := hqLip.norm_sub_le t 0
    simpa [q, hq0, Real.coe_toNNReal C hC] using ht
  have hPnorm (t : ℝ) : ‖P t‖ ≤ ‖t‖ := by
    dsimp [P]
    rw [abs_div, abs_of_pos hD]
    have hCD : C ≤ D := by dsimp [D]; linarith
    calc
      |β t - β 0| / D ≤ (D * |t|) / D := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hD)
        calc
          |β t - β 0| = ‖q t‖ := by simp [q, Real.norm_eq_abs]
          _ ≤ C * |t| := by simpa [Real.norm_eq_abs] using hqNorm t
          _ ≤ D * |t| := mul_le_mul_of_nonneg_right hCD (abs_nonneg t)
      _ = |t| := by field_simp [ne_of_gt hD]
  have hPconv : Tendsto
      (fun n => eLpNorm ((P ∘ fn n) - (P ∘ uext)) 1 μ) atTop (𝓝 0) :=
    MeasureTheory.tendsto_eLpNorm_comp_sub_comp_of_tendsto le_rfl ENNReal.one_ne_top
      hPcont hPnorm hfnMem huExtMem hfnConv
  have hvalEq (n : ℕ) :
      (fun x => β (fn n x) - β (uext x)) =
        D • ((P ∘ fn n) - (P ∘ uext)) := by
    funext x
    dsimp [P]
    field_simp [ne_of_gt hD]
    ring
  have hvalConvGlobal : Tendsto
      (fun n => eLpNorm (fun x => β (fn n x) - β (uext x)) 1 μ) atTop (𝓝 0) := by
    have hscaled : Tendsto
        (fun n => eLpNorm (D • ((P ∘ fn n) - (P ∘ uext))) 1 μ) atTop (𝓝 0) := by
      simpa [eLpNorm_const_smul] using
        ENNReal.Tendsto.const_mul (a := ‖D‖ₑ) hPconv (Or.inr eNorm_ne_top)
    simpa only [hvalEq] using hscaled
  have huExtEq (x : E) (hx : x ∈ (V : Set E)) : uext x = u x := by
    simp [uext, indicator_of_mem (hSO (subset_closure hx))]
  have hgExtEq (x : E) (hx : x ∈ (V : Set E)) : gext x = g x := by
    simp [gext, indicator_of_mem (hSO (subset_closure hx))]
  have hvalConvV : Tendsto
      (fun n => ∫⁻ x in (V : Set E), ‖β (fn n x) - β (u x)‖ₑ ∂μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvalConvGlobal
      (fun _ => zero_le) fun n => ?_
    calc
      ∫⁻ x in (V : Set E), ‖β (fn n x) - β (u x)‖ₑ ∂μ =
          ∫⁻ x in (V : Set E), ‖β (fn n x) - β (uext x)‖ₑ ∂μ := by
            apply setLIntegral_congr_fun V.isOpen.measurableSet
            intro x hx
            change ‖β (fn n x) - β (u x)‖ₑ = ‖β (fn n x) - β (uext x)‖ₑ
            simp [huExtEq x hx]
      _ ≤ ∫⁻ x in (Set.univ : Set E), ‖β (fn n x) - β (uext x)‖ₑ ∂μ :=
        lintegral_mono_set (μ := μ) (s := (V : Set E)) (t := Set.univ)
          (f := fun x => ‖β (fn n x) - β (uext x)‖ₑ) (subset_univ _)
      _ = ∫⁻ x, ‖β (fn n x) - β (uext x)‖ₑ ∂μ := by simp
      _ ≤ eLpNorm (fun x => β (fn n x) - β (uext x)) 1 μ := lintegral_eNorm_le_eLpNorm_one
  have hgnConvV : Tendsto
      (fun n => ∫⁻ x in (V : Set E), ‖gn n x - g x‖ₑ ∂μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgnConv
      (fun _ => zero_le) fun n => ?_
    calc
      ∫⁻ x in (V : Set E), ‖gn n x - g x‖ₑ ∂μ =
          ∫⁻ x in (V : Set E), ‖gn n x - gext x‖ₑ ∂μ := by
            apply setLIntegral_congr_fun V.isOpen.measurableSet
            intro x hx
            change ‖gn n x - g x‖ₑ = ‖gn n x - gext x‖ₑ
            simp [hgExtEq x hx]
      _ ≤ ∫⁻ x in (Set.univ : Set E), ‖gn n x - gext x‖ₑ ∂μ :=
        lintegral_mono_set (μ := μ) (s := (V : Set E)) (t := Set.univ)
          (f := fun x => ‖gn n x - gext x‖ₑ) (subset_univ _)
      _ = ∫⁻ x, ‖gn n x - gext x‖ₑ ∂μ := by simp
      _ ≤ eLpNorm (gn n - gext) 1 μ := lintegral_eNorm_le_eLpNorm_one
  have hfnMeasure : TendstoInMeasure μ fn atTop uext :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hfnConv
  obtain ⟨ns, hns, hnsAE⟩ := hfnMeasure.exists_seq_tendsto_ae
  have hnsAtTop : Tendsto ns atTop atTop := hns.tendsto_atTop
  have hfnAEV : ∀ᵐ x ∂(μ.restrict (V : Set E)),
      Tendsto (fun n => fn (ns n) x) atTop (𝓝 (u x)) := by
    filter_upwards [hnsAE.filter_mono ae_restrict_le,
      ae_restrict_mem V.isOpen.measurableSet] with x hx hxV
    rw [← huExtEq x hxV]
    exact hx
  have hcoeffLimit : ∀ᵐ x ∂(μ.restrict (V : Set E)),
      Tendsto (fun n => deriv β (fn (ns n) x)) atTop (𝓝 (deriv β (u x))) := by
    filter_upwards [hfnAEV] with x hx
    exact (Continuous.tendsto (hβ.continuous_deriv le_rfl) (u x)).comp hx
  have hcoeffMeas (n : ℕ) : AEStronglyMeasurable
      (fun x => deriv β (fn (ns n) x)) (μ.restrict (V : Set E)) := by
    have hmeas : AEStronglyMeasurable (fun x => deriv β (fn (ns n) x)) μ :=
      ((hβ.continuous_deriv le_rfl).comp (hfnSmooth (ns n)).continuous).aestronglyMeasurable
    exact hmeas.mono_measure Measure.restrict_le_self
  have hcoeffBound (n : ℕ) : ∀ᵐ x ∂(μ.restrict (V : Set E)),
      ‖deriv β (fn (ns n) x)‖₊ ≤ C.toNNReal := by
    filter_upwards with x
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal C hC]
    exact hCb _
  have hgV : IntegrableOn g (V : Set E) μ :=
    (hgLoc.integrableOn_compact_subset hVΩ hVc).mono_set subset_closure
  have hgVmeas : AEStronglyMeasurable g (μ.restrict (V : Set E)) := hgV.aestronglyMeasurable
  have hgVfinite : ∫⁻ x, ‖g x‖ₑ ∂(μ.restrict (V : Set E)) ≠ (∞ : ℝ≥0∞) := by
    exact ne_of_lt hgV.hasFiniteIntegral
  have hgnConvVSub : Tendsto
      (fun n => ∫⁻ x, ‖gn (ns n) x - g x‖ₑ ∂(μ.restrict (V : Set E))) atTop (𝓝 0) := by
    exact hgnConvV.comp hnsAtTop
  have hprodConv : Tendsto
      (fun n => ∫⁻ x in (V : Set E),
        ‖deriv β (fn (ns n) x) * gn (ns n) x - deriv β (u x) * g x‖ₑ ∂μ)
      atTop (𝓝 0) := by
    simpa [smul_eq_mul] using TauCeti.tendsto_lintegral_enorm_smul_sub
      (ν := μ.restrict (V : Set E)) (M := C.toNNReal) hcoeffMeas hgVmeas hcoeffBound
      hcoeffLimit hgVfinite hgnConvVSub
  have hweakSub (n : ℕ) : TauCeti.HasWeakLineDerivOn μ V
      (fun x => β (fn (ns n) x))
      (fun x => deriv β (fn (ns n) x) * gn (ns n) x) v := hweakFn (ns n)
  have hVΩ' : (V : Set E) ⊆ (Ω : Set E) := subset_closure.trans hVΩ
  exact TauCeti.hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub
    (hcompLoc.mono_set hVΩ') (hgradLoc.mono_set hVΩ') hweakSub
    (hvalConvV.comp hnsAtTop) hprodConv


/-! The strict-level directional truncation rule is established locally from Tau Ceti's
weak-line-derivative, convolution, and limit APIs. The project version of the Sobolev chain and
truncation rules is not imported. -/

private theorem cauchyTruncMemLpScalarPositivePart {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {u : α → ℝ} (hu : MemLp u 2 μ) (a : ℝ) :
    MemLp (fun z => max (u z - a) 0) 2 μ := by
  have hconst : MemLp (fun _ : α => a) 2 μ := memLp_const _
  have hshift : MemLp (fun z => u z - a) 2 μ := hu.sub hconst
  simpa using hshift.pos_part

private theorem cauchyTruncMemLpMaskedScalar {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u g : α → ℝ} (hu : AEStronglyMeasurable u μ) (hg : MemLp g 2 μ) (a : ℝ) :
    MemLp (fun z => if a < u z then g z else 0) 2 μ := by
  have hset : NullMeasurableSet {z | a < u z} μ :=
    nullMeasurableSet_lt
      (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : α => a) μ).aemeasurable
      hu.aemeasurable
  have hind : MemLp ({z | a < u z}.indicator g) 2 μ := hg.indicator hset
  have heq : (fun z => ({z | a < u z}.indicator g) z) =
      (fun z => if a < u z then g z else 0) := by
    funext z
    by_cases hz : a < u z <;> simp [hz]
  exact heq ▸ hind

/- These scalar approximation lemmas are copied, with attribution, from Tau Ceti's
`Analysis/Sobolev/W1p/ChainRule.lean` (Apache-2.0). -/
private noncomputable def c10SobolevPosPartApprox (δ t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.smoothTransition (s / δ)

private theorem c10SobolevContinuousTransitionDiv (δ : ℝ) :
    Continuous (fun s : ℝ => Real.smoothTransition (s / δ)) :=
  Real.smoothTransition.continuous.comp (continuous_id.div_const _)

private theorem c10SobolevHasDerivAtPosPartApprox (δ t : ℝ) :
    HasDerivAt (c10SobolevPosPartApprox δ) (Real.smoothTransition (t / δ)) t :=
  intervalIntegral.integral_hasDerivAt_right
    (hf := by
      change IntervalIntegrable (fun s => Real.smoothTransition (s / δ)) volume 0 t
      exact (c10SobolevContinuousTransitionDiv δ).intervalIntegrable 0 t)
    (hmeas := Continuous.stronglyMeasurableAtFilter
      (f := fun s : ℝ => Real.smoothTransition (s / δ))
      (c10SobolevContinuousTransitionDiv δ) volume (𝓝 t))
    (hb := (c10SobolevContinuousTransitionDiv δ).continuousAt)

private theorem c10SobolevDerivPosPartApprox (δ : ℝ) :
    deriv (c10SobolevPosPartApprox δ) = fun t => Real.smoothTransition (t / δ) :=
  funext fun t => (c10SobolevHasDerivAtPosPartApprox δ t).deriv

private theorem c10SobolevContDiffPosPartApprox (δ : ℝ) :
    ContDiff ℝ 1 (c10SobolevPosPartApprox δ) := by
  rw [contDiff_one_iff_deriv, c10SobolevDerivPosPartApprox]
  exact ⟨fun t => (c10SobolevHasDerivAtPosPartApprox δ t).differentiableAt,
    c10SobolevContinuousTransitionDiv δ⟩

private theorem c10SobolevNNNormDerivPosPartApprox (δ t : ℝ) :
    ‖deriv (c10SobolevPosPartApprox δ) t‖₊ ≤ 1 := by
  rw [c10SobolevDerivPosPartApprox, ← NNReal.coe_le_coe, coe_nnNorm,
    Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  simpa using Real.smoothTransition.le_one (t / δ)

private theorem c10SobolevPosPartApproxOfNonpos {δ : ℝ} (hδ : 0 < δ) {t : ℝ}
    (ht : t ≤ 0) : c10SobolevPosPartApprox δ t = 0 := by
  have hcongr : c10SobolevPosPartApprox δ t = ∫ _s in (0 : ℝ)..t, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_ge ht] at hs
    refine Real.smoothTransition.zero_of_nonpos ?_
    rw [div_nonpos_iff]
    exact Or.inr ⟨hs.2, hδ.le⟩
  rw [hcongr, intervalIntegral.integral_zero]

private theorem c10SobolevPosPartApproxNonneg (δ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ c10SobolevPosPartApprox δ t :=
  intervalIntegral.integral_nonneg ht fun _s _ => Real.smoothTransition.nonneg _

private theorem c10SobolevPosPartApproxLe (δ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    c10SobolevPosPartApprox δ t ≤ t := by
  have hcontInt : IntervalIntegrable (fun s => Real.smoothTransition (s / δ)) volume 0 t := by
    exact (c10SobolevContinuousTransitionDiv δ).intervalIntegrable 0 t
  have h : c10SobolevPosPartApprox δ t ≤ ∫ _s in (0 : ℝ)..t, (1 : ℝ) :=
    intervalIntegral.integral_mono_on ht hcontInt
      (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)))
      fun _s _ => Real.smoothTransition.le_one _
  simpa using h

private theorem c10SobolevAbsPosPartApproxSubLe {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    |c10SobolevPosPartApprox δ t - max t 0| ≤ δ := by
  rcases le_or_gt t 0 with ht | ht
  · rw [c10SobolevPosPartApproxOfNonpos hδ ht, max_eq_right ht]
    simpa using hδ.le
  · rw [max_eq_left ht.le]
    have h1 : c10SobolevPosPartApprox δ t ≤ t := c10SobolevPosPartApproxLe δ ht.le
    have h2 : t - δ ≤ c10SobolevPosPartApprox δ t := by
      rcases le_or_gt t δ with htd | htd
      · have hnonneg := c10SobolevPosPartApproxNonneg δ ht.le
        linarith
      · have hsplit :
            (∫ s in (0 : ℝ)..δ, Real.smoothTransition (s / δ)) +
              (∫ s in (δ : ℝ)..t, Real.smoothTransition (s / δ)) =
                c10SobolevPosPartApprox δ t :=
          intervalIntegral.integral_add_adjacent_intervals
            (by exact (c10SobolevContinuousTransitionDiv δ).intervalIntegrable 0 δ)
            (by exact (c10SobolevContinuousTransitionDiv δ).intervalIntegrable δ t)
        have hone : (∫ s in (δ : ℝ)..t, Real.smoothTransition (s / δ)) =
            ∫ _s in (δ : ℝ)..t, (1 : ℝ) := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [Set.uIcc_of_le htd.le] at hs
          exact Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 hs.1)
        have h3 : (∫ s in (δ : ℝ)..t, Real.smoothTransition (s / δ)) = t - δ := by
          rw [hone]
          simp
        have h4 : 0 ≤ ∫ s in (0 : ℝ)..δ, Real.smoothTransition (s / δ) :=
          intervalIntegral.integral_nonneg hδ.le fun _s _ => Real.smoothTransition.nonneg _
        linarith
    rw [abs_le]
    constructor <;> linarith

private theorem c10SobolevTendstoDerivPosPartApprox {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => deriv (c10SobolevPosPartApprox (δ n)) t) atTop
      (𝓝 (if 0 < t then 1 else 0)) := by
  simp only [c10SobolevDerivPosPartApprox]
  rcases le_or_gt t 0 with ht | ht
  · have hzero : (if 0 < t then (1 : ℝ) else 0) = 0 := by simp [not_lt.mpr ht]
    rw [hzero]
    refine tendsto_const_nhds.congr fun n => ?_
    refine (Real.smoothTransition.zero_of_nonpos ?_).symm
    rw [div_nonpos_iff]
    exact Or.inr ⟨ht, (hδ n).le⟩
  · have hone : (if 0 < t then (1 : ℝ) else 0) = 1 := by simp [ht]
    rw [hone]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hδ0.eventually (gt_mem_nhds ht)] with n hn
    exact (Real.smoothTransition.one_of_one_le ((one_le_div (hδ n)).2 hn.le)).symm

private theorem cauchyTruncLocallyIntegrableOfLocalMemLpTwo {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    {f : E → ℝ}
    (hf : ∀ K : Set E, IsCompact K → K ⊆ (Ω : Set E) → MemLp f 2 (μ.restrict K)) :
    LocallyIntegrableOn f (Ω : Set E) μ :=
  locallyIntegrableOn_iff_forall_isCompact_closure.2 fun V hVc hVΩ => by
    have hInt : IntegrableOn f (V : Set E) μ := by
      have hLp1 : MemLp f 1 (μ.restrict (closure (V : Set E))) :=
        @MeasureTheory.MemLp.mono_exponent E ℝ _ (μ.restrict (closure (V : Set E))) f
          inferInstance inferInstance 1 2 (isFiniteMeasure_restrict.2 hVc.measure_lt_top.ne)
          (hf (closure (V : Set E)) hVc hVΩ) one_le_two
      exact ((memLp_one_iff_integrable).1 hLp1).mono_measure
        (Measure.restrict_mono_set μ subset_closure)
    exact hInt.locallyIntegrableOn

private theorem cauchyTruncWeakLineDerivPositivePartAbove {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    {u g : E → ℝ} {v : E} (hu : ∀ K : Set E, IsCompact K → K ⊆ (Ω : Set E) →
      MemLp u 2 (μ.restrict K)) (hg : ∀ K : Set E, IsCompact K → K ⊆ (Ω : Set E) →
      MemLp g 2 (μ.restrict K)) (hweak : TauCeti.HasWeakLineDerivOn μ Ω u g v)
    (a : ℝ) :
    TauCeti.HasWeakLineDerivOn μ Ω (fun x => max (u x - a) 0)
      (fun x => if a < u x then g x else 0) v := by
  let δ : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  have hδpos : ∀ n, 0 < δ n := by intro n; positivity
  have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let β : ℕ → ℝ → ℝ := fun n t => c10SobolevPosPartApprox (δ n) (t - a)
  have hβ (n : ℕ) : ContDiff ℝ 1 (β n) := by
    change ContDiff ℝ 1 (c10SobolevPosPartApprox (δ n) ∘ fun t => t - a)
    exact (c10SobolevContDiffPosPartApprox (δ n)).comp
      (contDiff_id.sub contDiff_const)
  have hderiv (n : ℕ) (t : ℝ) : deriv (β n) t =
      deriv (c10SobolevPosPartApprox (δ n)) (t - a) := by
    change deriv (fun t => c10SobolevPosPartApprox (δ n) (t - a)) t = _
    simpa [Function.comp_def, c10SobolevDerivPosPartApprox] using
      ((c10SobolevHasDerivAtPosPartApprox (δ n) (t - a)).comp t
        (HasDerivAt.sub_const a (hasDerivAt_id t))).deriv
  have hβb (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |deriv (β n) t| ≤ C := by
    refine ⟨1, zero_le_one, fun t => ?_⟩
    rw [hderiv]
    have h := c10SobolevNNNormDerivPosPartApprox (δ n) (t - a)
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs] at h
    simpa [Real.norm_eq_abs] using h
  have hcompLp : ∀ K : Set E, IsCompact K → K ⊆ (Ω : Set E) →
      MemLp (fun x => max (u x - a) 0) 2 (μ.restrict K) := by
    intro K hK hKΩ
    exact @cauchyTruncMemLpScalarPositivePart E inferInstance (μ.restrict K)
      (isFiniteMeasure_restrict.2 hK.measure_lt_top.ne) u (hu K hK hKΩ) a
  have hgradLp : ∀ K : Set E, IsCompact K → K ⊆ (Ω : Set E) →
      MemLp (fun x => if a < u x then g x else 0) 2 (μ.restrict K) := by
    intro K hK hKΩ
    exact cauchyTruncMemLpMaskedScalar (hu K hK hKΩ).aestronglyMeasurable (hg K hK hKΩ) a
  have hcompLoc := cauchyTruncLocallyIntegrableOfLocalMemLpTwo hcompLp
  have hgradLoc := cauchyTruncLocallyIntegrableOfLocalMemLpTwo hgradLp
  rw [TauCeti.hasWeakLineDerivOn_iff_forall_isCompact_closure]
  intro V hVc hVΩ
  have hVΩ' : (V : Set E) ⊆ (Ω : Set E) := subset_closure.trans hVΩ
  have hV : μ (V : Set E) ≠ (∞ : ℝ≥0∞) :=
    ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
  let ν := μ.restrict (V : Set E)
  have huClosure : IntegrableOn u (closure (V : Set E)) μ :=
    (cauchyTruncLocallyIntegrableOfLocalMemLpTwo hu).integrableOn_compact_subset hVΩ hVc
  have hgClosure : IntegrableOn g (closure (V : Set E)) μ :=
    (cauchyTruncLocallyIntegrableOfLocalMemLpTwo hg).integrableOn_compact_subset hVΩ hVc
  have huV : IntegrableOn u (V : Set E) μ := huClosure.mono_set subset_closure
  have hgV : IntegrableOn g (V : Set E) μ := hgClosure.mono_set subset_closure
  have hvalConv : Tendsto
      (fun n => ∫⁻ x in (V : Set E),
        ‖β n (u x) - max (u x - a) 0‖ₑ ∂μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hδ0) (Or.inr hV))
      (fun _ => zero_le) fun n => ?_
    rw [← setLIntegral_const]
    refine lintegral_mono fun x => ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (by
      simpa [Real.norm_eq_abs, β] using c10SobolevAbsPosPartApproxSubLe
        (hδpos n) (u x - a))
  have hcoeffMeas (n : ℕ) : AEStronglyMeasurable (fun x => deriv (β n) (u x)) ν := by
    exact ((hβ n).continuous_deriv le_rfl).comp_aestronglyMeasurable
      huV.aestronglyMeasurable
  have hcoeffBound (n : ℕ) : ∀ᵐ x ∂ν, ‖deriv (β n) (u x)‖₊ ≤ 1 := by
    filter_upwards with x
    rw [hderiv n (u x)]
    exact c10SobolevNNNormDerivPosPartApprox (δ n) (u x - a)
  have hcoeffLimit : ∀ᵐ x ∂ν,
      Tendsto (fun n => deriv (β n) (u x)) atTop (𝓝 (if a < u x then 1 else 0)) := by
    filter_upwards with x
    simpa only [hderiv, sub_pos] using c10SobolevTendstoDerivPosPartApprox
      hδpos hδ0 (u x - a)
  have hgVmeas : AEStronglyMeasurable g ν := hgV.aestronglyMeasurable
  have hgVfinite : ∫⁻ x, ‖g x‖ₑ ∂ν ≠ (∞ : ℝ≥0∞) := ne_of_lt hgV.hasFiniteIntegral
  have hcoefProduct : Tendsto
      (fun n => ∫⁻ x, ‖deriv (β n) (u x) * g x -
        (if a < u x then g x else 0)‖ₑ ∂ν) atTop (𝓝 0) := by
    simpa [smul_eq_mul] using TauCeti.tendsto_lintegral_enorm_smul_sub
      (ν := ν) (M := 1) hcoeffMeas hgVmeas hcoeffBound hcoeffLimit hgVfinite
      (by simp)
  have hweakn (n : ℕ) : TauCeti.HasWeakLineDerivOn μ V
      (fun x => β n (u x)) (fun x => deriv (β n) (u x) * g x) v :=
    (cauchyTruncWeakLineDerivBoundedComp hu hg hweak (hβ n) (hβb n)).mono hVΩ'
  exact TauCeti.hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub
    (hcompLoc.mono_set hVΩ') (hgradLoc.mono_set hVΩ') hweakn hvalConv hcoefProduct

private noncomputable def cauchyTruncMomentumDirection {d : ℕ} (i : Fin d) : ℝ × Phase d :=
  (0, Phase.mk 0 (EuclideanSpace.single i 1))

private theorem cauchyTruncSpacetimePartialEqLineDeriv {d : ℕ}
    (φ : ℝ × Phase d → ℝ) (z : ℝ × Phase d)
    (hφ : ContDiffAt ℝ 1 φ z) (i : Fin d) :
    lineDeriv ℝ φ z (cauchyTruncMomentumDirection i) =
      GKEK.spacetimeMomentumPartial φ i z := by
  let ψ : Pos d → ℝ := fun p => φ (z.1, Phase.mk z.2.q p)
  have hPhase : ContDiff ℝ 1 (fun p : Pos d => Phase.mk z.2.q p) := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
    change ContDiff ℝ 1 (e.symm ∘ fun p : Pos d => (z.2.q, p))
    exact e.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hmap : ContDiff ℝ 1 (fun p : Pos d => (z.1, Phase.mk z.2.q p)) :=
    contDiff_const.prodMk hPhase
  have hphaseAt : Phase.mk z.2.q z.2.p = z.2 := by
    change WithLp.toLp 2 (WithLp.ofLp z.2) = z.2
    exact WithLp.toLp_ofLp 2 z.2
  have hmapAt : (z.1, Phase.mk z.2.q z.2.p) = z := Prod.ext rfl hphaseAt
  have hφAt : ContDiffAt ℝ 1 φ (z.1, Phase.mk z.2.q z.2.p) := by
    simpa [hmapAt] using hφ
  have hψ : DifferentiableAt ℝ ψ z.2.p :=
    (ContDiffAt.comp z.2.p hφAt hmap.contDiffAt).differentiableAt (by norm_num)
  have hpath : (fun t : ℝ => z + t • cauchyTruncMomentumDirection i) =
      (fun t => (z.1, Phase.mk z.2.q
        (z.2.p + t • EuclideanSpace.single i 1))) := by
    funext t
    apply Prod.ext
    · simp [cauchyTruncMomentumDirection]
    · let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
      apply e.injective
      simp only [cauchyTruncMomentumDirection, Phase.mk, e,
        WithLp.prodContinuousLinearEquiv_apply, Phase.q, Phase.p]
      change (z.2 + t • Phase.mk 0 (EuclideanSpace.single i 1)).ofLp = _
      rw [WithLp.ofLp_add, WithLp.ofLp_smul]
      simp only [Phase.mk, WithLp.ofLp_toLp]
      apply Prod.ext <;> simp [Prod.smul_mk]
  have hcomp : (fun t : ℝ => φ (z + t • cauchyTruncMomentumDirection i)) =
      (fun t => ψ (z.2.p + t • EuclideanSpace.single i 1)) := by
    funext t
    simp only [ψ]
    rw [congrFun hpath t]
  change deriv (fun t : ℝ => φ (z + t • cauchyTruncMomentumDirection i)) 0 = _
  rw [hcomp]
  change lineDeriv ℝ ψ z.2.p (EuclideanSpace.single i 1) = _
  exact hψ.lineDeriv_eq_fderiv

set_option linter.style.haveILetI false in
private theorem cauchyTruncLocallyIntegrableOfLocalMemLp {d : ℕ}
    {D : Set (ℝ × Phase d)} {f : ℝ × Phase d → ℝ}
    (hD : IsOpen D) (hf : LocallyMemLpOn volume D f) :
    LocallyIntegrableOn f D volume := by
  apply (locallyIntegrableOn_iff
    (hs := ⟨D, Set.univ, hD, isClosed_univ, by simp⟩)).2
  intro K hKD hK
  letI cauchyTruncLocalFiniteRestrict : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKD).integrable (by norm_num)

set_option linter.style.haveILetI false in
private theorem cauchyTruncLocallyIntegrableVectorOfLocalMemLp {d : ℕ}
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β] [CompleteSpace β]
    {D : Set (ℝ × Phase d)} {f : ℝ × Phase d → β}
    (hD : IsOpen D) (hf : LocallyMemLpOn volume D f) :
    LocallyIntegrableOn f D volume := by
  apply (locallyIntegrableOn_iff
    (hs := ⟨D, Set.univ, hD, isClosed_univ, by simp⟩)).2
  intro K hKD hK
  letI cauchyTruncVectorLocalFiniteRestrict : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKD).integrable (by norm_num)

private theorem cauchyTruncWeakMomentumComponentLine {d : ℕ}
    {D : Set (ℝ × Phase d)} (hD : IsOpen D) {f : ℝ × Phase d → ℝ}
    {G : ℝ × Phase d → Pos d}
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn D f G) (i : Fin d) :
    TauCeti.HasWeakLineDerivOn volume ⟨D, hD⟩ f (fun z => G z i)
      (cauchyTruncMomentumDirection i) := by
  have hfLoc := cauchyTruncLocallyIntegrableOfLocalMemLp hD hweak.2.2.1
  have hGCoord : LocallyMemLpOn volume D (fun z => G z i) := by
    intro K hK hKD
    let coord : Pos d →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have hproj := (hweak.2.2.2.1 K hK hKD).continuousLinearMap_comp coord
    simpa [coord, EuclideanSpace.proj, PiLp.proj_apply] using hproj
  have hGLoc := cauchyTruncLocallyIntegrableOfLocalMemLp hD hGCoord
  apply (TauCeti.hasWeakLineDerivOn_iff_testFunction
    (μ := volume) (Ω := ⟨D, hD⟩) (u := f) (u' := fun z => G z i)
    (v := cauchyTruncMomentumDirection i)).2
  refine ⟨inferInstance, hfLoc, hGLoc, ?_⟩
  intro φ
  have hφ : IsSmoothCompactTimePhaseTest (φ : ℝ × Phase d → ℝ) :=
    ⟨φ.contDiff, φ.hasCompactSupport⟩
  have hid := hweak.2.2.2.2 φ hφ φ.tsupport_subset i
  have hid' :
      ∫ z in D, lineDeriv ℝ (φ : ℝ × Phase d → ℝ) z
        (cauchyTruncMomentumDirection i) * f z ∂volume =
        -∫ z in D, φ z * G z i ∂volume := by
    calc
      ∫ z in D, lineDeriv ℝ (φ : ℝ × Phase d → ℝ) z
          (cauchyTruncMomentumDirection i) * f z ∂volume =
          ∫ z in D, f z * spacetimeMomentumPartial
            (φ : ℝ × Phase d → ℝ) i z ∂volume := by
              apply setIntegral_congr_fun hD.measurableSet
              intro z hz
              change lineDeriv ℝ (φ : ℝ × Phase d → ℝ) z
                  (cauchyTruncMomentumDirection i) * f z =
                f z * spacetimeMomentumPartial
                  (φ : ℝ × Phase d → ℝ) i z
              rw [cauchyTruncSpacetimePartialEqLineDeriv
                (φ : ℝ × Phase d → ℝ) z (φ.contDiff.contDiffAt.of_le (by norm_num)) i]
              ring
      _ = -∫ z in D, G z i * φ z ∂volume := hid
      _ = -∫ z in D, φ z * G z i ∂volume := by
          congr 1
          apply setIntegral_congr_fun hD.measurableSet
          intro z hz
          ring
  calc
    ∫ z, lineDeriv ℝ (φ : ℝ × Phase d → ℝ) z
        (cauchyTruncMomentumDirection i) • f z ∂volume =
        ∫ z in D, lineDeriv ℝ (φ : ℝ × Phase d → ℝ) z
          (cauchyTruncMomentumDirection i) • f z ∂volume := by
            symm
            exact TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
              φ (cauchyTruncMomentumDirection i)
    _ = -∫ z in D, φ z • (G z i) ∂volume := by
      simpa only [smul_eq_mul] using hid'
    _ = -∫ z, φ z • (G z i) ∂volume := by
        congr 1
        exact TauCeti.setIntegral_smul_eq_integral_smul
          (μ := volume) (Ω := ⟨D, hD⟩) (w := fun z => G z i) φ

private theorem cauchyTruncPositivePartHasWeakMomentumGradient {d : ℕ}
    {D : Set (ℝ × Phase d)} (hD : IsOpen D) (u : ℝ × Phase d → ℝ)
    (G : ℝ × Phase d → Pos d)
    (hweak : HasWeakMomentumGradientSpacetimeOn D u G) (C : ℝ) :
    HasWeakMomentumGradientSpacetimeOn D (fun z => max (u z - C) 0)
      (fun z => Set.indicator {z | C < u z} (fun _ => (1 : ℝ)) z • G z) := by
  let GC : ℝ × Phase d → Pos d := fun z =>
    Set.indicator {z | C < u z} (fun _ => (1 : ℝ)) z • G z
  have hvalue : LocallyMemLpOn volume D (fun z => max (u z - C) 0) :=
    kineticLocalEstimatesAdmissibleTruncations_truncationValueLocallyMemLp u C
      hweak.2.2.1
  have hgradLocal : LocallyMemLpOn volume D GC := by
    simpa [GC] using kineticLocalEstimatesAdmissibleTruncations_maskedGradientLocallyMemLp
      u G C hweak.2.2.1 hweak.2.2.2.1
  have hgradLocInt := @cauchyTruncLocallyIntegrableVectorOfLocalMemLp
    d (Pos d) _ _ _ D GC hD hgradLocal
  have hgradMeas : AEStronglyMeasurable GC (volume.restrict D) :=
    hgradLocInt.aestronglyMeasurable
  have hcoord : ∀ i : Fin d, LocallyMemLpOn volume D (fun z => G z i) := by
    intro i K hK hKD
    let coord : Pos d →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have hproj := (hweak.2.2.2.1 K hK hKD).continuousLinearMap_comp coord
    simpa [coord, EuclideanSpace.proj, PiLp.proj_apply] using hproj
  have hline (i : Fin d) := cauchyTruncWeakMomentumComponentLine hD hweak i
  have hlineTrunc (i : Fin d) :
      TauCeti.HasWeakLineDerivOn volume ⟨D, hD⟩
        (fun z => max (u z - C) 0) (fun z => if C < u z then G z i else 0)
        (cauchyTruncMomentumDirection i) := by
    exact cauchyTruncWeakLineDerivPositivePartAbove
      (fun K hK hKD => hweak.2.2.1 K hK hKD)
      (fun K hK hKD => hcoord i K hK hKD) (hline i) C
  refine ⟨hD, hgradMeas, hvalue, hgradLocal, ?_⟩
  intro φ hφ hφD i
  have htest := (TauCeti.hasWeakLineDerivOn_iff_testFunction
    (μ := volume) (Ω := ⟨D, hD⟩) (u := fun z => max (u z - C) 0)
    (u' := fun z => if C < u z then G z i else 0)
    (v := cauchyTruncMomentumDirection i)).1 (hlineTrunc i)
  let φD : 𝓓(⟨D, hD⟩, ℝ) := ⟨φ, hφ.1, hφ.2, hφD⟩
  have hid := htest.2.2.2 φD
  have hidSet :
      ∫ z in D, lineDeriv ℝ (φ : ℝ × Phase d → ℝ) z
        (cauchyTruncMomentumDirection i) * max (u z - C) 0 ∂volume =
      -∫ z in D, φ z * (if C < u z then G z i else 0) ∂volume := by
    calc
      ∫ z in D, lineDeriv ℝ (φ : ℝ × Phase d → ℝ) z
          (cauchyTruncMomentumDirection i) * max (u z - C) 0 ∂volume =
          ∫ z, lineDeriv ℝ (φD : ℝ × Phase d → ℝ) z
            (cauchyTruncMomentumDirection i) * max (u z - C) 0 ∂volume :=
              TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
                φD (cauchyTruncMomentumDirection i)
      _ = -∫ z, (φD : ℝ × Phase d → ℝ) z •
          ((if C < u z then G z i else 0) : ℝ) ∂volume := hid
      _ = -∫ z in D, φ z * (if C < u z then G z i else 0) ∂volume := by
          congr 1
          exact (TauCeti.setIntegral_smul_eq_integral_smul
            (μ := volume) (Ω := ⟨D, hD⟩)
            (w := fun z => if C < u z then G z i else 0) φD).symm
  calc
    ∫ z in D, max (u z - C) 0 * spacetimeMomentumPartial φ i z ∂volume =
        ∫ z in D, lineDeriv ℝ φ z (cauchyTruncMomentumDirection i) *
          max (u z - C) 0 ∂volume := by
            apply setIntegral_congr_fun hD.measurableSet
            intro z hz
            change max (u z - C) 0 * spacetimeMomentumPartial φ i z =
              lineDeriv ℝ φ z (cauchyTruncMomentumDirection i) * max (u z - C) 0
            rw [cauchyTruncSpacetimePartialEqLineDeriv φ z
              (hφ.1.contDiffAt.of_le (by norm_num)) i]
            ring
    _ = -∫ z in D, φ z * (if C < u z then G z i else 0) ∂volume := hidSet
    _ = -∫ z in D, GC z i * φ z ∂volume := by
        congr 1
        apply setIntegral_congr_fun hD.measurableSet
        intro z hz
        by_cases hzu : C < u z <;> simp [GC, hzu, mul_comm]

private theorem cauchyTruncOpenCylinder {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × Phase d) : IsOpen (GKEK.kineticOpenCylinder r hr z₀) := by
  have hq : Continuous (fun z : ℝ × Phase d => z.2.q) := by
    change Continuous (Prod.fst ∘
      (WithLp.homeomorphProd (2 : ℝ≥0∞) (Pos d) (Pos d) ∘ Prod.snd))
    exact continuous_fst.comp
      ((WithLp.homeomorphProd (2 : ℝ≥0∞) (Pos d) (Pos d)).continuous.comp continuous_snd)
  have hp : Continuous (fun z : ℝ × Phase d => z.2.p) := by
    change Continuous (Prod.snd ∘
      (WithLp.homeomorphProd (2 : ℝ≥0∞) (Pos d) (Pos d) ∘ Prod.snd))
    exact continuous_snd.comp
      ((WithLp.homeomorphProd (2 : ℝ≥0∞) (Pos d) (Pos d)).continuous.comp continuous_snd)
  have hqshift : Continuous
      (fun z : ℝ × Phase d => z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p) := by
    exact (hq.sub continuous_const).sub
      ((continuous_fst.sub continuous_const).smul continuous_const)
  have hpshift : Continuous (fun z : ℝ × Phase d => z.2.p - z₀.2.p) :=
    hp.sub continuous_const
  unfold GKEK.kineticOpenCylinder
  rw [Set.ofPred_and, Set.ofPred_and, Set.ofPred_and]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt (continuous_norm.comp hqshift) continuous_const).inter
        (isOpen_lt (continuous_norm.comp hpshift) continuous_const)))

private theorem cauchyTruncOpenCylinder_subsetClosed {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × Phase d) :
    GKEK.kineticOpenCylinder r hr z₀ ⊆ GKEK.kineticCylinder r hr z₀ := by
  intro z hz
  exact ⟨hz.1, hz.2.1.le, hz.2.2.1, hz.2.2.2⟩

private theorem cauchyTruncLocallyEssentiallyBoundedOfCylinderBound {d : ℕ}
    {D K : Set (ℝ × Phase d)} (hDK : D ⊆ K) (u : ℝ × Phase d → ℝ)
    (hu : EssentiallyBoundedOn volume K u) :
    LocallyEssentiallyBoundedOn volume D u := by
  intro L hL hLD
  have hLK : L ⊆ K := hLD.trans hDK
  exact hu.mono_measure (Measure.restrict_mono_set volume hLK)

private theorem cauchyTruncAbsorptionSourceLocallyMemLp {d : ℕ}
    {D K : Set (ℝ × Phase d)} (hDK : D ⊆ K) (c u : ℝ × Phase d → ℝ)
    (hc : EssentiallyBoundedOn volume K c) (hu : EssentiallyBoundedOn volume K u) :
    LocallyMemLpOn volume D (fun z => -c z * u z) := by
  intro L hL hLD
  have hLK : L ⊆ K := hLD.trans hDK
  have hcL : MemLp c ⊤ (volume.restrict L) :=
    hc.mono_measure (Measure.restrict_mono_set volume hLK)
  have huL : MemLp u ⊤ (volume.restrict L) :=
    hu.mono_measure (Measure.restrict_mono_set volume hLK)
  have hprodTop : MemLp (fun z => c z * u z) ⊤ (volume.restrict L) :=
    hcL.mul huL
  have hprodNeg : MemLp (fun z => -(c z * u z)) ⊤ (volume.restrict L) :=
    hprodTop.neg
  have hsourceTop : MemLp (fun z => -c z * u z) ⊤ (volume.restrict L) := by
    convert hprodNeg using 1
    ext z
    exact neg_mul (c z) (u z)
  have hLfinite : (volume.restrict L) Set.univ ≠ (∞ : ℝ≥0∞) := by
    simpa using hL.measure_ne_top
  exact hsourceTop.mono_exponent_of_measure_support_ne_top
    (s := Set.univ) (by intro z hz; exact (hz (Set.mem_univ z)).elim)
    hLfinite (by norm_num)

private theorem cauchyTruncPositivePartSubsolution {d : ℕ}
    {D K : Set (ℝ × Phase d)} (hD : IsOpen D) (hDK : D ⊆ K)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (V : Pos d → ℝ) (hV : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) V)
    (B : ℝ × Phase d → Pos d)
    (hB : B = fun z => gradient V z.2.q - γ • z.2.p)
    (u s : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (heq : KineticLocalWeakEquation D γ ε B s u G)
    (hu : EssentiallyBoundedOn volume K u)
    (hG : MemLp G 2 (volume.restrict K))
    (hs : LocallyMemLpOn volume D s)
    (hspos : ∀ᵐ z ∂volume.restrict D, 0 < u z → s z ≤ 0)
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ H : ℝ × Phase d → Pos d,
      WeakSubsolutionWithGradient D
        (fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (Pos d)) B
        (fun _ => 0) (fun z => max (u z - C) 0) H ∧
      MemLp H 2 (volume.restrict K) ∧
      ∀ᵐ z ∂volume.restrict K,
        H z = Set.indicator {z | C < u z} (fun _ => (1 : ℝ)) z • G z := by
  have heqV : KineticLocalWeakEquation D γ ε
      (fun z => gradient V z.2.q - γ • z.2.p) s u G := by
    simpa only [hB] using heq
  have huLoc : LocallyEssentiallyBoundedOn volume D u :=
    cauchyTruncLocallyEssentiallyBoundedOfCylinderBound hDK u hu
  have hsC : ∀ᵐ z ∂volume.restrict D, C < u z → s z ≤ 0 :=
    kineticLocalEstimatesAdmissibleTruncations_activeSourceSign D s u C hC hspos
  obtain ⟨β, hβ₂, hβ₁, hβzero, hβconvex, herr⟩ :=
    kineticTruncation_exists_smoothConvexApprox C
  let H : ℝ × Phase d → Pos d := fun z =>
    Set.indicator {z | C < u z} (fun _ => (1 : ℝ)) z • G z
  have hHweak : HasWeakMomentumGradientSpacetimeOn D
      (fun z => max (u z - C) 0) H := by
    simpa [H] using cauchyTruncPositivePartHasWeakMomentumGradient hD u G heqV.1 C
  have hUInt := cauchyTruncLocallyIntegrableOfLocalMemLp hD heqV.1.2.2.1
  have huAE : AEStronglyMeasurable u (volume.restrict D) := hUInt.aestronglyMeasurable
  have hineq (ψ : ℝ × Phase d → ℝ) (hψ : IsSmoothCompactTimePhaseTest ψ)
      (hψD : tsupport ψ ⊆ D) (hψ₀ : ∀ z, 0 ≤ ψ z) (n : ℕ) :
      OrdinaryParabolicTestPairing .adjoint D V γ ε (fun z => β n (u z)) ψ ≤ 0 := by
    exact kineticTruncation_smoothOrdinaryPairing_nonpos V γ ε hγ hε hV u s G
      heqV huLoc hs C hsC (β n) (hβ₂ n) (hβ₁ n) (hβzero n) (hβconvex n)
      ψ hψ hψD hψ₀
  have hMem : MemLp H 2 (volume.restrict K) := by
    simpa [H] using
      kineticLocalEstimatesAdmissibleTruncations_maskedGradientMemLp K u G C
        hu.aestronglyMeasurable hG
  refine ⟨H, ?_, hMem, ?_⟩
  · refine ⟨hHweak, ?_⟩
    intro ψ hψ hψD hψ₀
    have hflux := kineticTruncation_flux_le_of_smoothOrdinaryPairings
      V γ ε hγ hε hV u C H huAE hHweak β (fun n => (hβ₂ n).continuous)
      herr ψ hψ hψD (hineq ψ hψ hψD hψ₀)
    simpa only [hB, ContinuousLinearMap.id_apply, add_zero] using hflux
  · filter_upwards with z
    rfl

/-- The admissible truncations step in the proof of Lemma (ca:lem:kinetic-local-estimates). Positive
truncations of the two stated classes of local kinetic solutions are zero-source weak subsolutions
with their canonical strict-level gradient representatives. -/
theorem kineticLocalEstimatesAdmissibleTruncations {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × Phase d) (U : Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (direction : KineticOperatorDirection)
    (B : ℝ × Phase d → Pos d)
    (hBform : B = fun z =>
      if direction = .forward then -gradient U (-z.2.q) - γ • z.2.p
      else gradient U z.2.q - γ • z.2.p)
    (hUloc : LocallyLipschitzOn
      (GKEK.projQ
        ((if direction = .forward then
            (fun x : Phase d => Phase.mk (-x.q) x.p) else id) ''
          (Prod.snd '' GKEK.kineticOpenCylinder r hr z₀))) U)
    (_hB : EssentiallyBoundedVectorOn volume (GKEK.kineticCylinder r hr z₀) B) :
    (∀ (c : ℝ × Phase d → ℝ) (u : ℝ × Phase d → ℝ)
        (G : ℝ × Phase d → Pos d),
      KineticLocalWeakEquation (GKEK.kineticOpenCylinder r hr z₀) γ ε B
        (fun z => -c z * u z) u G →
      EssentiallyBoundedOn volume (GKEK.kineticCylinder r hr z₀) c →
      (∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr z₀), 0 ≤ c z) →
      (∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr z₀), 0 ≤ u z) →
      EssentiallyBoundedOn volume (GKEK.kineticCylinder r hr z₀) u →
      MemLp G 2 (volume.restrict (GKEK.kineticCylinder r hr z₀)) →
      ((∃ Gpos : ℝ × Phase d → Pos d,
        WeakSubsolutionWithGradient (GKEK.kineticOpenCylinder r hr z₀)
          (fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (Pos d)) B (fun _ => 0)
          (fun z => max (u z) 0) Gpos ∧
        MemLp Gpos 2 (volume.restrict (GKEK.kineticCylinder r hr z₀)) ∧
        ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr z₀),
          Gpos z = Set.indicator {z | 0 < u z} (fun _ => (1 : ℝ)) z • G z) ∧
      (∀ C : ℝ, 0 ≤ C → ∃ G_C : ℝ × Phase d → Pos d,
        WeakSubsolutionWithGradient (GKEK.kineticOpenCylinder r hr z₀)
          (fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (Pos d)) B (fun _ => 0)
          (fun z => max (u z - C) 0) G_C ∧
        MemLp G_C 2 (volume.restrict (GKEK.kineticCylinder r hr z₀)) ∧
        ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr z₀),
          G_C z = Set.indicator {z | C < u z} (fun _ => (1 : ℝ)) z • G z))) ∧
    (∀ (s u : ℝ × Phase d → ℝ) (Gs : ℝ × Phase d → Pos d),
      KineticLocalWeakEquation (GKEK.kineticOpenCylinder r hr z₀) γ ε B s u Gs →
      LocallyMemLpOn volume (GKEK.kineticOpenCylinder r hr z₀) s →
      (∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr z₀),
        0 < u z → s z ≤ 0) →
      EssentiallyBoundedOn volume (GKEK.kineticCylinder r hr z₀) u →
      MemLp Gs 2 (volume.restrict (GKEK.kineticCylinder r hr z₀)) →
      ∀ C : ℝ, 0 ≤ C → ∃ G_C : ℝ × Phase d → Pos d,
        WeakSubsolutionWithGradient (GKEK.kineticOpenCylinder r hr z₀)
          (fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (Pos d)) B (fun _ => 0)
          (fun z => max (u z - C) 0) G_C ∧
        MemLp G_C 2 (volume.restrict (GKEK.kineticCylinder r hr z₀)) ∧
        ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr z₀),
          G_C z = Set.indicator {z | C < u z} (fun _ => (1 : ℝ)) z • Gs z) := by
  let D := GKEK.kineticOpenCylinder r hr z₀
  let K := GKEK.kineticCylinder r hr z₀
  have hDopen : IsOpen D := cauchyTruncOpenCylinder r hr z₀
  have hDK : D ⊆ K := cauchyTruncOpenCylinder_subsetClosed r hr z₀
  obtain ⟨V, hV, hBpot⟩ :=
    kineticTruncation_exists_adjointPotential (D := D) U γ direction hUloc
  have hBdrift : B = fun z => gradient V z.2.q - γ • z.2.p :=
    hBform.trans hBpot
  refine ⟨?_, ?_⟩
  · intro c u G heq hc hcpos huNonneg hu hG
    have heqV : KineticLocalWeakEquation D γ ε
        (fun z => gradient V z.2.q - γ • z.2.p)
        (fun z => -c z * u z) u G := by
      simpa only [D, hBdrift] using heq
    have heqB : KineticLocalWeakEquation D γ ε B
        (fun z => -c z * u z) u G := by
      simpa only [← hBdrift] using heqV
    have hsLoc : LocallyMemLpOn volume D (fun z => -c z * u z) :=
      cauchyTruncAbsorptionSourceLocallyMemLp hDK c u hc hu
    have hsposK :=
      kineticLocalEstimatesAdmissibleTruncations_absorptionSourceSign K c u hcpos huNonneg
    have hsposD := ae_restrict_of_ae_restrict_of_subset hDK hsposK
    have hzero := cauchyTruncPositivePartSubsolution hDopen hDK γ ε hγ hε V hV B hBdrift
      u (fun z => -c z * u z) G heqB hu hG hsLoc hsposD 0 le_rfl
    refine ⟨?_, ?_⟩
    · rcases hzero with ⟨G₀, hG₀, hG₀mem, hG₀rep⟩
      refine ⟨G₀, ?_, hG₀mem, hG₀rep⟩
      simpa [D, K] using hG₀
    · intro C hC
      exact cauchyTruncPositivePartSubsolution hDopen hDK γ ε hγ hε V hV B hBdrift
        u (fun z => -c z * u z) G heqB hu hG hsLoc hsposD C hC
  · intro s u Gs heq hsLoc hsSign hu hG C hC
    have heqV : KineticLocalWeakEquation D γ ε
        (fun z => gradient V z.2.q - γ • z.2.p) s u Gs := by
      simpa only [D, hBdrift] using heq
    have heqB : KineticLocalWeakEquation D γ ε B s u Gs := by
      simpa only [← hBdrift] using heqV
    have hsSignD := ae_restrict_of_ae_restrict_of_subset hDK hsSign
    exact cauchyTruncPositivePartSubsolution hDopen hDK γ ε hγ hε V hV B hBdrift
      u s Gs heqB hu hG hsLoc hsSignD C hC


end GKEK.Internal.Cauchy

end
