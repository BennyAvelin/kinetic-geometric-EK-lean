/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import TauCeti.Analysis.Sobolev.W1p.ChainRule
public import TauCeti.Analysis.Sobolev.W1p.LevelSet
public import TauCeti.Analysis.Sobolev.Mollification.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
public import TauCeti.Analysis.Sobolev.Local.Basic
public import TauCeti.Analysis.Calculus.BumpFunction.Convolution
public import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
public import TauCeti.MeasureTheory.Function.UnifTight

/-!
# Standard Sobolev chain rules

Directional local `L²` chain and truncation rules for the momentum variables: the Sobolev chain and
truncation rules. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Convolution ContDiff ENNReal Topology

namespace GKEK.Internal.Std

private theorem memLp_bounded_comp_aux {α : Type*} [MeasurableSpace α] {μ : Measure α}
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

private theorem memLp_bounded_deriv_mul_aux {α : Type*} {d : ℕ}
    [MeasurableSpace α] {μ : Measure α} {u : α → ℝ} {G : α → Fin d → ℝ}
    (hu : AEStronglyMeasurable u μ) (hG : MemLp G 2 μ) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 1 β)
    (hβb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv β x| ≤ C) :
    MemLp (fun z => fun j : Fin d => deriv β (u z) * G z j) 2 μ := by
  obtain ⟨C, hC, hCb⟩ := hβb
  have hc : AEStronglyMeasurable (fun z => deriv β (u z)) μ :=
    (hβ.continuous_deriv le_rfl).comp_aestronglyMeasurable hu
  have hmeas : AEStronglyMeasurable (fun z => deriv β (u z) • G z) μ :=
    hc.smul hG.aestronglyMeasurable
  have heq (z : α) : (fun j : Fin d => deriv β (u z) * G z j) = deriv β (u z) • G z := by
    ext j
    simp [Pi.smul_apply, smul_eq_mul]
  have htargetMeas : AEStronglyMeasurable
      (fun z => fun j : Fin d => deriv β (u z) * G z j) μ :=
    hmeas.congr (Eventually.of_forall fun z => (heq z).symm)
  refine hG.of_le_mul (c := C) htargetMeas ?_
  filter_upwards with z
  calc
    ‖(fun j : Fin d => deriv β (u z) * G z j)‖ = ‖deriv β (u z) • G z‖ := by rw [heq]
    _ = |deriv β (u z)| * ‖G z‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ C * ‖G z‖ := mul_le_mul_of_nonneg_right (hCb (u z)) (norm_nonneg _)

private theorem memLp_bounded_scalar_deriv_mul_aux {α : Type*} [MeasurableSpace α]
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

private theorem hasWeakLineDerivOn_bounded_comp {E : Type*} [MeasurableSpace E]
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
    exact memLp_bounded_comp_aux (hu K hK hKΩ) hβ hβb
  have hgradLp : ∀ K : Set E, IsCompact K → K ⊆ (Ω : Set E) →
      MemLp (fun x => deriv β (u x) * g x) 2 (μ.restrict K) := by
    intro K hK hKΩ
    exact memLp_bounded_scalar_deriv_mul_aux (hu K hK hKΩ).aestronglyMeasurable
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
  have hfnSmooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (fn n) := by
    dsimp [fn]
    exact (φ n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ)
      (φ n).contDiff_normed huExt.locallyIntegrable
  have hgnSmooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (gn n) := by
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

private theorem memLp_bounded_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {u : α → ℝ} (hu : MemLp u 2 μ) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 1 β) (hβb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv β x| ≤ C) :
    MemLp (fun z => β (u z)) 2 μ := by
  obtain ⟨C, hC, hCb⟩ := hβb
  let f : ℝ → ℝ := fun x => β x - β 0
  have hf : ContDiff ℝ 1 f := hβ.sub contDiff_const
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv (x : ℝ) : deriv f x = deriv β x := by
    simp [f]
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

private theorem memLp_bounded_deriv_mul {α : Type*} {d : ℕ} [MeasurableSpace α]
    {μ : Measure α}
    {u : α → ℝ} {G : α → Fin d → ℝ} (hu : AEStronglyMeasurable u μ)
    (hG : MemLp G 2 μ) {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hβb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv β x| ≤ C) :
    MemLp (fun z => fun j : Fin d => deriv β (u z) * G z j) 2 μ := by
  obtain ⟨C, hC, hCb⟩ := hβb
  have hc : AEStronglyMeasurable (fun z => deriv β (u z)) μ :=
    (hβ.continuous_deriv le_rfl).comp_aestronglyMeasurable hu
  have hmeas : AEStronglyMeasurable (fun z => deriv β (u z) • G z) μ := hc.smul hG.aestronglyMeasurable
  have heq (z : α) : (fun j : Fin d => deriv β (u z) * G z j) = deriv β (u z) • G z := by
    ext j
    simp [Pi.smul_apply, smul_eq_mul]
  have htargetMeas : AEStronglyMeasurable
      (fun z => fun j : Fin d => deriv β (u z) * G z j) μ :=
    hmeas.congr (Eventually.of_forall fun z => (heq z).symm)
  refine hG.of_le_mul (c := C) htargetMeas ?_
  filter_upwards with z
  calc
    ‖(fun j : Fin d => deriv β (u z) * G z j)‖ = ‖deriv β (u z) • G z‖ := by rw [heq]
    _ = |deriv β (u z)| * ‖G z‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ C * ‖G z‖ := mul_le_mul_of_nonneg_right (hCb (u z)) (norm_nonneg _)

private theorem memLp_positivePart {α : Type*} {d : ℕ} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {u : α → ℝ} (hu : MemLp u 2 μ) {G : α → Fin d → ℝ}
    (hG : MemLp G 2 μ) (a : ℝ) :
    MemLp (fun z => max (u z - a) 0) 2 μ ∧
      MemLp (fun z => fun j : Fin d => if a < u z then G z j else 0) 2 μ := by
  have hconst : MemLp (fun _ : α => a) 2 μ := memLp_const _
  have hshift : MemLp (fun z => u z - a) 2 μ := hu.sub hconst
  have hpos : MemLp (fun z => max (u z - a) 0) 2 μ := by
    simpa using hshift.pos_part
  have hset : NullMeasurableSet {z | a < u z} μ :=
    nullMeasurableSet_lt
      (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : α => a) μ).aemeasurable
      hu.aestronglyMeasurable.aemeasurable
  have hind : MemLp ({z | a < u z}.indicator G) 2 μ := hG.indicator hset
  have hgrad : (fun z => ({z | a < u z}.indicator G) z) =
      (fun z => fun j : Fin d => if a < u z then G z j else 0) := by
    funext z j
    by_cases hz : a < u z <;> simp [hz]
  exact ⟨hpos, hgrad ▸ hind⟩

private theorem memLp_scalar_positivePart {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {u : α → ℝ} (hu : MemLp u 2 μ) (a : ℝ) :
    MemLp (fun z => max (u z - a) 0) 2 μ := by
  have hconst : MemLp (fun _ : α => a) 2 μ := memLp_const _
  have hshift : MemLp (fun z => u z - a) 2 μ := hu.sub hconst
  simpa using hshift.pos_part

private theorem memLp_masked_scalar {α : Type*} [MeasurableSpace α] {μ : Measure α}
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

private theorem locallyIntegrableOn_of_localMemLpTwo {E : Type*} [MeasurableSpace E]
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

private theorem hasWeakLineDerivOn_positivePartAbove {E : Type*} [MeasurableSpace E]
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
    exact @memLp_scalar_positivePart E inferInstance (μ.restrict K)
      (isFiniteMeasure_restrict.2 hK.measure_lt_top.ne) u (hu K hK hKΩ) a
  have hgradLp : ∀ K : Set E, IsCompact K → K ⊆ (Ω : Set E) →
      MemLp (fun x => if a < u x then g x else 0) 2 (μ.restrict K) := by
    intro K hK hKΩ
    exact memLp_masked_scalar (hu K hK hKΩ).aestronglyMeasurable (hg K hK hKΩ) a
  have hcompLoc := locallyIntegrableOn_of_localMemLpTwo hcompLp
  have hgradLoc := locallyIntegrableOn_of_localMemLpTwo hgradLp
  rw [TauCeti.hasWeakLineDerivOn_iff_forall_isCompact_closure]
  intro V hVc hVΩ
  have hVΩ' : (V : Set E) ⊆ (Ω : Set E) := subset_closure.trans hVΩ
  have hV : μ (V : Set E) ≠ (∞ : ℝ≥0∞) :=
    ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
  let ν := μ.restrict (V : Set E)
  have huClosure : IntegrableOn u (closure (V : Set E)) μ :=
    (locallyIntegrableOn_of_localMemLpTwo hu).integrableOn_compact_subset hVΩ hVc
  have hgClosure : IntegrableOn g (closure (V : Set E)) μ :=
    (locallyIntegrableOn_of_localMemLpTwo hg).integrableOn_compact_subset hVΩ hVc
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
    (hasWeakLineDerivOn_bounded_comp hu hg hweak (hβ n) (hβb n)).mono hVΩ'
  exact TauCeti.hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub
    (hcompLoc.mono_set hVΩ') (hgradLoc.mono_set hVΩ') hweakn hvalConv hcoefProduct

/-- The local `L²` parts of the Sobolev chain and truncation rules. This proves all the
integrability clauses of the Sobolev chain and truncation rules; the weak derivative and level-set
clauses are separate. -/
theorem sobolevChainRuleLocalLp {k d : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d) → ℝ)
    (G : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (hu : ∀ K : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d)),
      IsCompact K → K ⊆ (U : Set _) → MemLp u 2 (volume.restrict K))
    (hG : ∀ K : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d)),
      IsCompact K → K ⊆ (U : Set _) →
        MemLp (fun z ↦ fun j : Fin d ↦ G z j) 2 (volume.restrict K)) :
    (∀ β : ℝ → ℝ, ContDiff ℝ 1 β →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv β x| ≤ C) →
      ∀ K : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d)),
        IsCompact K → K ⊆ (U : Set _) →
          MemLp (fun z ↦ β (u z)) 2 (volume.restrict K) ∧
          MemLp (fun z ↦ fun j : Fin d ↦ deriv β (u z) * G z j)
            2 (volume.restrict K)) ∧
      ∀ a : ℝ,
        ∀ K : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d)),
          IsCompact K → K ⊆ (U : Set _) →
            MemLp (fun z ↦ max (u z - a) 0) 2 (volume.restrict K) ∧
            MemLp (fun z ↦ fun j : Fin d ↦ if a < u z then G z j else 0)
              2 (volume.restrict K) := by
  constructor
  · intro β hβ hβb K hK hKU
    have c10SobolevLocalCompactRestrict : IsFiniteMeasure (volume.restrict K) :=
      isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    have huK := hu K hK hKU
    have hGK := hG K hK hKU
    have hcomp := memLp_bounded_comp huK hβ hβb
    have hgrad := memLp_bounded_deriv_mul huK.aestronglyMeasurable hGK hβ hβb
    refine ⟨hcomp, ?_⟩
    simpa [Pi.smul_apply, smul_eq_mul] using hgrad
  · intro a K hK hKU
    have c10SobolevLocalCompactRestrict : IsFiniteMeasure (volume.restrict K) :=
      isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    exact memLp_positivePart (hu K hK hKU) (hG K hK hKU) a

set_option linter.style.haveILetI false

/-- The local chain rule, strict positive-part rule, and level-set conclusion from the Sobolev chain
and truncation rules. -/
theorem sobolevChainRule {k d : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d) → ℝ)
    (G : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (hu : ∀ K : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d)),
      IsCompact K → K ⊆ (U : Set _) → MemLp u 2 (volume.restrict K))
    (hG : ∀ K : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d)),
      IsCompact K → K ⊆ (U : Set _) →
        MemLp (fun z ↦ fun j : Fin d ↦ G z j) 2 (volume.restrict K))
    (hweak : ∀ j : Fin d,
      TauCeti.HasWeakLineDerivOn volume U u (fun z ↦ G z j)
        (0, WithLp.toLp 2 (Pi.single j (1 : ℝ)))) :
    (∀ β : ℝ → ℝ, ContDiff ℝ 1 β →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv β x| ≤ C) →
      (∀ K : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d)),
        IsCompact K → K ⊆ (U : Set _) →
          MemLp (fun z ↦ β (u z)) 2 (volume.restrict K) ∧
          MemLp (fun z ↦ fun j : Fin d ↦ deriv β (u z) * G z j)
            2 (volume.restrict K)) ∧
      ∀ j : Fin d,
        TauCeti.HasWeakLineDerivOn volume U (fun z ↦ β (u z))
          (fun z ↦ deriv β (u z) * G z j)
          (0, WithLp.toLp 2 (Pi.single j (1 : ℝ)))) ∧
    (∀ a : ℝ,
      (∀ K : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d)),
        IsCompact K → K ⊆ (U : Set _) →
          MemLp (fun z ↦ max (u z - a) 0) 2 (volume.restrict K) ∧
          MemLp (fun z ↦ fun j : Fin d ↦ if a < u z then G z j else 0)
            2 (volume.restrict K)) ∧
      ∀ j : Fin d,
        TauCeti.HasWeakLineDerivOn volume U (fun z ↦ max (u z - a) 0)
          (fun z ↦ if a < u z then G z j else 0)
          (0, WithLp.toLp 2 (Pi.single j (1 : ℝ)))) ∧
    ∀ a : ℝ, ∀ᵐ z ∂(volume.restrict (U : Set _)), u z = a →
      ∀ j : Fin d, G z j = 0 := by
  letI c10SobolevProductVolumeHaar :
      (volume : Measure
        (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  have hlocal := sobolevChainRuleLocalLp U u G hu hG
  have hscalar (j : Fin d) (K : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d)))
      (hK : IsCompact K) (hKU : K ⊆ (U : Set _)) :
      MemLp (fun z => G z j) 2 (volume.restrict K) := by
    have hGK := hG K hK hKU
    let π : (Fin d → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j
    have hproj := hGK.continuousLinearMap_comp π
    have heq : (fun z => π (fun i : Fin d => G z i)) = (fun z => G z j) := by
      funext z
      rfl
    exact (MeasureTheory.memLp_congr_ae
      (Eventually.of_forall fun z => congrFun heq z)).mp hproj
  constructor
  · intro β hβ hβb
    exact ⟨hlocal.1 β hβ hβb, fun j =>
      hasWeakLineDerivOn_bounded_comp hu (hscalar j) (hweak j) hβ hβb⟩
  constructor
  · intro a
    exact ⟨hlocal.2 a, fun j =>
      hasWeakLineDerivOn_positivePartAbove hu (hscalar j) (hweak j) a⟩
  · intro a
    have hlevel (j : Fin d) : ∀ᵐ z ∂(volume.restrict (U : Set _)),
        u z = a → G z j = 0 := by
      have habove := hasWeakLineDerivOn_positivePartAbove hu (hscalar j) (hweak j) a
      have huNeg : ∀ K : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d)),
          IsCompact K → K ⊆ (U : Set _) → MemLp (fun z => -u z) 2 (volume.restrict K) := by
        intro K hK hKU
        exact (hu K hK hKU).neg
      have hscalarNeg : ∀ K : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d)),
          IsCompact K → K ⊆ (U : Set _) → MemLp (fun z => -(G z j)) 2 (volume.restrict K) := by
        intro K hK hKU
        exact (hscalar j K hK hKU).neg
      have hbelow := hasWeakLineDerivOn_positivePartAbove huNeg hscalarNeg (hweak j).neg (-a)
      let vj : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d) :=
        (0, WithLp.toLp 2 (Pi.single j (1 : ℝ)))
      have hconst : TauCeti.HasWeakLineDerivOn volume U (fun _ => a) (fun _ => 0) vj :=
        TauCeti.hasWeakLineDerivOn_const a
      have hleft := (hweak j).sub hconst
      have hvalue :
          (fun z => max (u z - a) 0 - max (-u z - -a) 0) =ᵐ[volume.restrict (U : Set _)]
            (fun z => u z - a) := by
        filter_upwards with z
        have hrew : -u z - -a = -(u z - a) := by ring
        rw [hrew]
        by_cases hz : 0 ≤ u z - a
        · rw [max_eq_left hz, max_eq_right (neg_nonpos.mpr hz)]
          simp
        · have hz' : u z - a ≤ 0 := le_of_not_ge hz
          rw [max_eq_right hz', max_eq_left (neg_nonneg.mpr hz')]
          simp
      have huniq := hleft.ae_eq (habove.sub hbelow |>.congr_ae hvalue)
      filter_upwards [huniq] with z hz hza
      simpa [hza] using hz
    have hlevelAll : ∀ᵐ z ∂(volume.restrict (U : Set _)),
        ∀ j : Fin d, u z = a → G z j = 0 := ae_all_iff.2 hlevel
    filter_upwards [hlevelAll] with z hz
    intro hza j
    exact hz j hza

set_option linter.style.haveILetI true

end GKEK.Internal.Std
