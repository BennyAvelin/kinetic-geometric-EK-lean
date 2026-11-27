/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrLemSmooth
public import GeometricKineticEK.Helper.Std.StdSobolevChainRule
public import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
public import GeometricKineticEK.Helper.Regularity.KrLemRenormSmoothConvexLimit.KineticCoefficientTermsLocallyMemLp
public import GeometricKineticEK.Helper.Regularity.KrLemRenormSmoothConvexLimit.SmoothConvexMollificationSequence
public import GeometricKineticEK.Helper.Regularity.KrLemRenormSmoothConvexLimit.SmoothConvexFluxOfApproximation

/-! # Smooth convex renormalization limit

The smooth convex limit step in the proof of the renormalization lemma. -/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace Metric TestFunction
open scoped ContDiff ENNReal Convolution Distributions

namespace GKEK.Internal.Regularity

private instance instSmoothConvexPhaseBoundedSMul {d : ℕ} :
    IsBoundedSMul ℝ (GKEK.Phase d) :=
  IsBoundedSMul.of_norm_smul_le (fun r x => norm_smul_le r x)

private instance instSmoothConvexPhaseContinuousSMul {d : ℕ} :
    ContinuousSMul ℝ (GKEK.Phase d) := IsBoundedSMul.continuousSMul

private instance instSmoothConvexSpacetimeBoundedSMul {d : ℕ} :
    IsBoundedSMul ℝ (ℝ × GKEK.Phase d) :=
  IsBoundedSMul.of_norm_smul_le (fun r x => norm_smul_le r x)

private instance instSmoothConvexSpacetimeContinuousSMul {d : ℕ} :
    ContinuousSMul ℝ (ℝ × GKEK.Phase d) := IsBoundedSMul.continuousSMul

/-- A normalized smooth compactly supported kernel for the local smoothing argument in the smooth
convex limit step in the proof of the renormalization lemma. -/
theorem normalizedSmoothConvexKernel {d : ℕ} :
    ∃ ρ : ℝ × GKEK.Phase d → ℝ,
      ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ (∀ z, 0 ≤ ρ z) ∧
        ∫ z, ρ z ∂volume = 1 := by
  let b : ContDiffBump (0 : ℝ × GKEK.Phase d) := default
  let c : ℝ := ∫ z, b z ∂volume
  have hbSmooth : ContDiff ℝ ∞ (b : ℝ × GKEK.Phase d → ℝ) := b.contDiff
  have hbCompact : HasCompactSupport (b : ℝ × GKEK.Phase d → ℝ) := b.hasCompactSupport
  have hbNonneg (z : ℝ × GKEK.Phase d) : 0 ≤ b z := b.nonneg
  have hc : 0 < c := by
    dsimp [c]
    have hb0 : (b : ℝ × GKEK.Phase d → ℝ) 0 ≠ 0 := by
      have hball : (0 : ℝ × GKEK.Phase d) ∈ Metric.closedBall 0 b.rIn :=
        Metric.mem_closedBall_self (le_of_lt b.rIn_pos)
      rw [b.one_of_mem_closedBall hball]
      exact one_ne_zero
    exact Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      hbSmooth.continuous hbCompact hbNonneg hb0
  let ρ : ℝ × GKEK.Phase d → ℝ := fun z => c⁻¹ • b z
  refine ⟨ρ, ?_, ?_, ?_, ?_⟩
  · change ContDiff ℝ ∞ (fun z => c⁻¹ • b z)
    have hconst : ContDiff ℝ ∞ (fun _ : ℝ × GKEK.Phase d => c⁻¹) := contDiff_const
    exact hconst.smul hbSmooth
  · change IsCompact (tsupport (fun z => c⁻¹ • b z))
    exact hbCompact.of_isClosed_subset (isClosed_tsupport (fun z => c⁻¹ • b z))
      (tsupport_smul_subset_right (fun _ : ℝ × GKEK.Phase d => c⁻¹) b)
  · intro z
    exact smul_nonneg (inv_nonneg.mpr hc.le) (hbNonneg z)
  · dsimp [ρ]
    rw [integral_const_mul]
    change c⁻¹ * c = 1
    exact inv_mul_cancel₀ (ne_of_gt hc)

/-- Convexity and monotonicity give the signs of both derivatives used in the smooth flux limit for
the smooth convex limit step in the proof of the renormalization lemma. -/
theorem smoothConvexDerivativeSigns {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 2 β) (hconvex : ConvexOn ℝ Set.univ β) (hmono : Monotone β) :
    ∀ x, 0 ≤ deriv β x ∧ 0 ≤ deriv (deriv β) x := by
  have hβd : ∀ x, DifferentiableAt ℝ β x := by
    intro x
    exact hβ.differentiable (by norm_num) x
  have hderivMonoOn : MonotoneOn (deriv β) Set.univ :=
    hconvex.monotoneOn_deriv (fun x _ => hβd x)
  have hderivMono : Monotone (deriv β) := by
    intro x y hxy
    exact hderivMonoOn (Set.mem_univ x) (Set.mem_univ y) hxy
  intro x
  exact ⟨hmono.deriv_nonneg, hderivMono.deriv_nonneg⟩

private noncomputable def smoothConvexMomentumDirection {d : ℕ} (i : Fin d) :
    ℝ × GKEK.Phase d :=
  (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))

private theorem spacetimePartial_eq_lineDeriv {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hφ : ContDiffAt ℝ 1 φ z) (i : Fin d) :
    lineDeriv ℝ φ z (smoothConvexMomentumDirection i) =
      GKEK.spacetimeMomentumPartial φ i z := by
  let ψ : GKEK.Pos d → ℝ := fun p => φ (z.1, GKEK.Phase.mk z.2.q p)
  have hPhase : ContDiff ℝ 1
      (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
    change ContDiff ℝ 1 (e.symm ∘ fun p : GKEK.Pos d => (z.2.q, p))
    exact e.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hmap : ContDiff ℝ 1
      (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) :=
    contDiff_const.prodMk hPhase
  have hphaseAt : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
    change WithLp.toLp 2 (WithLp.ofLp z.2) = z.2
    exact WithLp.toLp_ofLp 2 z.2
  have hmapAt : (z.1, GKEK.Phase.mk z.2.q z.2.p) = z :=
    Prod.ext rfl hphaseAt
  have hφAt : ContDiffAt ℝ 1 φ (z.1, GKEK.Phase.mk z.2.q z.2.p) := by
    simpa [hmapAt] using hφ
  have hψ : DifferentiableAt ℝ ψ z.2.p :=
    (ContDiffAt.comp z.2.p hφAt hmap.contDiffAt).differentiableAt (by norm_num)
  have hpath : (fun t : ℝ => z + t • smoothConvexMomentumDirection i) =
      (fun t => (z.1, GKEK.Phase.mk z.2.q
        (z.2.p + t • EuclideanSpace.single i 1))) := by
    funext t
    apply Prod.ext
    · simp [smoothConvexMomentumDirection]
    · let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
      apply e.injective
      simp only [smoothConvexMomentumDirection, GKEK.Phase.mk, e,
        WithLp.prodContinuousLinearEquiv_apply, GKEK.Phase.q, GKEK.Phase.p]
      change (z.2 + t • GKEK.Phase.mk 0 (EuclideanSpace.single i 1)).ofLp = _
      rw [WithLp.ofLp_add, WithLp.ofLp_smul]
      simp only [GKEK.Phase.mk, WithLp.ofLp_toLp]
      apply Prod.ext <;> simp [Prod.smul_mk]
  have hcomp : (fun t : ℝ => φ (z + t • smoothConvexMomentumDirection i)) =
      (fun t => ψ (z.2.p + t • EuclideanSpace.single i 1)) := by
    funext t
    simp only [ψ]
    rw [congrFun hpath t]
  change deriv (fun t : ℝ => φ (z + t • smoothConvexMomentumDirection i)) 0 = _
  rw [hcomp]
  change lineDeriv ℝ ψ z.2.p (EuclideanSpace.single i 1) = _
  exact hψ.lineDeriv_eq_fderiv

private theorem memLpBoundedSmoothConvexValue {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} {β : ℝ → ℝ}
    (hf : MemLp f 2 μ) (hβ : ContDiff ℝ 1 β)
    (hb1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv β x| ≤ C) :
    MemLp (fun z => β (f z)) 2 μ := by
  obtain ⟨C, hC, hCb⟩ := hb1
  let q : ℝ → ℝ := fun x => β x - β 0
  have hq : ContDiff ℝ 1 q := hβ.sub contDiff_const
  have hq0 : q 0 = 0 := by simp [q]
  have hqderiv (x : ℝ) : deriv q x = deriv β x := by simp [q]
  have hqderivBound (x : ℝ) : ‖deriv q x‖₊ ≤ C.toNNReal := by
    rw [hqderiv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      Real.coe_toNNReal C hC]
    exact hCb x
  have hqLip : LipschitzWith C.toNNReal q :=
    lipschitzWith_of_nnNorm_deriv_le (hq.differentiable one_ne_zero) hqderivBound
  have hcomp : MemLp (fun z => q (f z)) 2 μ := hqLip.comp_memLp hq0 hf
  have hconst : MemLp (fun _ : α => β 0) 2 μ := memLp_const _
  have hsum := hcomp.add hconst
  convert hsum using 1
  ext z
  simp [q]


-- Adapted from `GKEK.Internal.Std.hasWeakLineDerivOn_bounded_comp` in the
-- repository's standard Sobolev-chain-rule adapter; the generic argument is specialized here
-- to the time--phase Haar carrier.
private theorem memLpBoundedSmoothConvexScalarDerivative {α : Type*} [MeasurableSpace α]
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
    exact memLpBoundedSmoothConvexValue (hu K hK hKΩ) hβ hβb
  have hgradLp : ∀ K : Set E, IsCompact K → K ⊆ (Ω : Set E) →
      MemLp (fun x => deriv β (u x) * g x) 2 (μ.restrict K) := by
    intro K hK hKΩ
    exact memLpBoundedSmoothConvexScalarDerivative (hu K hK hKΩ).aestronglyMeasurable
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


/-- The convexity term discarded in the smooth limit is nonnegative after changing sign, by
ellipticity of `A` (the smooth convex limit step in the proof of the renormalization lemma). -/
theorem convexDissipationTermNonneg {d : ℕ} {lam Λ : ℝ}
    {A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d}
    {B : ℝ × GKEK.Phase d → GKEK.Pos d} {S : ℝ × GKEK.Phase d → ℝ}
    (hcoef : CoefficientClass lam Λ A B S) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 2 β) (hconvex : ConvexOn ℝ Set.univ β)
    (hmono : Monotone β) (f : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d) :
    ∀ᵐ z ∂volume,
      0 ≤ deriv (deriv β) (f z) * inner ℝ (A z (G z)) (G z) := by
  rcases hcoef with ⟨hlam, _, _, _, _, helliptic, _⟩
  have hsign := smoothConvexDerivativeSigns hβ hconvex hmono
  filter_upwards [helliptic] with z hz
  have hquad := (hz.2.1 (G z)).1
  have hquad_nonneg : 0 ≤ inner ℝ (A z (G z)) (G z) :=
    (mul_nonneg hlam.le (sq_nonneg ‖G z‖)).trans hquad
  exact mul_nonneg (hsign (f z)).2 hquad_nonneg

private theorem localMemLpSmoothConvexGradient {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} {f : ℝ × GKEK.Phase d → ℝ}
    {G : ℝ × GKEK.Phase d → GKEK.Pos d} {β : ℝ → ℝ}
    (hf : GKEK.LocallyMemLpOn volume U f)
    (hG : GKEK.LocallyMemLpOn volume U G)
    (hβ : ContDiff ℝ 1 β)
    (hb1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv β x| ≤ C) :
    GKEK.LocallyMemLpOn volume U (fun z => deriv β (f z) • G z) := by
  obtain ⟨C, hC, hCb⟩ := hb1
  intro K hK hKU
  have hfK := hf K hK hKU
  have hGK := hG K hK hKU
  have hc : AEStronglyMeasurable (fun z => deriv β (f z)) (volume.restrict K) :=
    (hβ.continuous_deriv le_rfl).comp_aestronglyMeasurable hfK.aestronglyMeasurable
  have hmeas : AEStronglyMeasurable
      (fun z => deriv β (f z) • G z) (volume.restrict K) :=
    hc.smul hGK.aestronglyMeasurable
  refine hGK.of_le_mul (c := C) hmeas ?_
  filter_upwards with z
  calc
    ‖deriv β (f z) • G z‖ = |deriv β (f z)| * ‖G z‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    _ ≤ C * ‖G z‖ := mul_le_mul_of_nonneg_right (hCb (f z)) (norm_nonneg _)


set_option linter.style.haveILetI false in
private theorem localMemLpSmoothConvexValue {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} {f : ℝ × GKEK.Phase d → ℝ} {β : ℝ → ℝ}
    (hf : GKEK.LocallyMemLpOn volume U f) (hβ : ContDiff ℝ 1 β)
    (hb1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv β x| ≤ C) :
    GKEK.LocallyMemLpOn volume U (fun z => β (f z)) := by
  intro K hK hKU
  letI renormValueFiniteRestrict : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  exact memLpBoundedSmoothConvexValue (hf K hK hKU) hβ hb1

set_option linter.style.haveILetI false in
private theorem locallyIntegrableOfLocalMemLp {d : ℕ} {U : Set (ℝ × GKEK.Phase d)}
    {f : ℝ × GKEK.Phase d → ℝ}
    (hU : IsOpen U) (hf : GKEK.LocallyMemLpOn volume U f) :
    LocallyIntegrableOn f U volume := by
  apply (locallyIntegrableOn_iff
    (hs := ⟨U, Set.univ, hU, isClosed_univ, by simp⟩)).2
  intro K hKU hK
  letI renormLocalFiniteRestrict : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKU).integrable (by norm_num)

private theorem weakMomentumComponentLine {d : ℕ} {U : Set (ℝ × GKEK.Phase d)}
    (hU : IsOpen U) {f : ℝ × GKEK.Phase d → ℝ}
    {G : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn U f G) (i : Fin d) :
    TauCeti.HasWeakLineDerivOn volume ⟨U, hU⟩ f (fun z => G z i)
      (smoothConvexMomentumDirection i) := by
  have hfLoc := locallyIntegrableOfLocalMemLp hU hweak.2.2.1
  have hGCoord : GKEK.LocallyMemLpOn volume U (fun z => G z i) := by
    intro K hK hKU
    let coord : GKEK.Pos d →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have hproj := (hweak.2.2.2.1 K hK hKU).continuousLinearMap_comp coord
    simpa [coord, EuclideanSpace.proj, PiLp.proj_apply] using hproj
  have hGLoc := locallyIntegrableOfLocalMemLp hU hGCoord
  apply (TauCeti.hasWeakLineDerivOn_iff_testFunction
    (μ := volume) (Ω := ⟨U, hU⟩) (u := f) (u' := fun z => G z i)
    (v := smoothConvexMomentumDirection i)).2
  refine ⟨inferInstance, hfLoc, hGLoc, ?_⟩
  intro φ
  have hφ : GKEK.IsSmoothCompactTimePhaseTest (φ : ℝ × GKEK.Phase d → ℝ) :=
    ⟨φ.contDiff, φ.hasCompactSupport⟩
  have hid := hweak.2.2.2.2 φ hφ φ.tsupport_subset i
  have hid' :
      ∫ z in U, lineDeriv ℝ (φ : ℝ × GKEK.Phase d → ℝ) z
        (smoothConvexMomentumDirection i) * f z ∂volume =
        -∫ z in U, φ z * G z i ∂volume := by
    calc
      ∫ z in U, lineDeriv ℝ (φ : ℝ × GKEK.Phase d → ℝ) z
          (smoothConvexMomentumDirection i) * f z ∂volume =
          ∫ z in U, f z * GKEK.spacetimeMomentumPartial
            (φ : ℝ × GKEK.Phase d → ℝ) i z ∂volume := by
              apply setIntegral_congr_fun hU.measurableSet
              intro z hz
              change lineDeriv ℝ (φ : ℝ × GKEK.Phase d → ℝ) z
                  (smoothConvexMomentumDirection i) * f z =
                f z * GKEK.spacetimeMomentumPartial
                  (φ : ℝ × GKEK.Phase d → ℝ) i z
              rw [spacetimePartial_eq_lineDeriv (φ : ℝ × GKEK.Phase d → ℝ)
                z (φ.contDiff.contDiffAt.of_le (by norm_num)) i]
              ring
      _ = -∫ z in U, G z i * φ z ∂volume := hid
      _ = -∫ z in U, φ z * G z i ∂volume := by
          congr 1
          apply setIntegral_congr_fun hU.measurableSet
          intro z hz
          ring
  calc
    ∫ z, lineDeriv ℝ (φ : ℝ × GKEK.Phase d → ℝ) z
        (smoothConvexMomentumDirection i) • f z ∂volume =
        ∫ z in U, lineDeriv ℝ (φ : ℝ × GKEK.Phase d → ℝ) z
          (smoothConvexMomentumDirection i) • f z ∂volume := by
            symm
            exact TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
              φ (smoothConvexMomentumDirection i)
    _ = -∫ z in U, φ z • (G z i) ∂volume := by simpa only [smul_eq_mul] using hid'
    _ = -∫ z, φ z • (G z i) ∂volume := by
        congr 1
        exact TauCeti.setIntegral_smul_eq_integral_smul
          (μ := volume) (Ω := ⟨U, hU⟩) (w := fun z => G z i) φ

set_option linter.style.haveILetI false in
/-- The Sobolev part of the smooth convex limit step in the proof of the renormalization lemma:
bounded `β'` gives the weak momentum gradient `β'(f) • G` for `β(f)`. -/
theorem smoothConvexWeakMomentumGradient {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U)
    {f : ℝ × GKEK.Phase d → ℝ} {G : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn U f G)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β)
    (hb1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv β x| ≤ C) :
    GKEK.HasWeakMomentumGradientSpacetimeOn U (fun z => β (f z))
      (fun z => deriv β (f z) • G z) := by
  have hβ1 : ContDiff ℝ 1 β := hβ.of_le (by norm_num)
  letI smoothConvexVolumeHaar : (volume : Measure (ℝ × GKEK.Phase d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  have hfLocal := hweak.2.2.1
  have hGLocal := hweak.2.2.2.1
  have hGCoord (i : Fin d) :
      GKEK.LocallyMemLpOn volume U (fun z => G z i) := by
    intro K hK hKU
    let coord : GKEK.Pos d →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have hproj := (hGLocal K hK hKU).continuousLinearMap_comp coord
    simpa [coord, EuclideanSpace.proj, PiLp.proj_apply] using hproj
  have hline (i : Fin d) := weakMomentumComponentLine hU hweak i
  have hnewLine (i : Fin d) :
      TauCeti.HasWeakLineDerivOn volume ⟨U, hU⟩
        (fun z => β (f z)) (fun z => deriv β (f z) * G z i)
        (smoothConvexMomentumDirection i) :=
    hasWeakLineDerivOn_bounded_comp
      (fun K hK hKU => hfLocal K hK hKU)
      (fun K hK hKU => hGCoord i K hK hKU)
      (hline i) hβ1 hb1
  have hfLocInt := locallyIntegrableOfLocalMemLp hU hfLocal
  have hcoefMeas : AEStronglyMeasurable (fun z => deriv β (f z))
      (volume.restrict U) :=
    (hβ1.continuous_deriv le_rfl).comp_aestronglyMeasurable
      hfLocInt.aestronglyMeasurable
  have hGβMeas : AEStronglyMeasurable
      (fun z => deriv β (f z) • G z) (volume.restrict U) :=
    hcoefMeas.smul hweak.2.1
  refine ⟨hU, hGβMeas, localMemLpSmoothConvexValue hfLocal hβ1 hb1,
    localMemLpSmoothConvexGradient hfLocal hGLocal hβ1 hb1, ?_⟩
  intro φ hφ hφU i
  have hraw := (TauCeti.hasWeakLineDerivOn_iff_testFunction
    (μ := volume) (Ω := ⟨U, hU⟩) (u := fun z => β (f z))
    (u' := fun z => deriv β (f z) * G z i)
    (v := smoothConvexMomentumDirection i)).1 (hnewLine i)
  let φD : 𝓓(⟨U, hU⟩, ℝ) := ⟨φ, hφ.1, hφ.2, hφU⟩
  have hid := hraw.2.2.2 φD
  have hidSet :
      ∫ z in U, lineDeriv ℝ (φ : ℝ × GKEK.Phase d → ℝ) z
        (smoothConvexMomentumDirection i) • β (f z) ∂volume =
        -∫ z in U, φ z • (deriv β (f z) * G z i) ∂volume := by
    calc
      ∫ z in U, lineDeriv ℝ (φ : ℝ × GKEK.Phase d → ℝ) z
          (smoothConvexMomentumDirection i) • β (f z) ∂volume =
          ∫ z, lineDeriv ℝ (φD : ℝ × GKEK.Phase d → ℝ) z
            (smoothConvexMomentumDirection i) • β (f z) ∂volume :=
              TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
                φD (smoothConvexMomentumDirection i)
      _ = -∫ z, (φD : ℝ × GKEK.Phase d → ℝ) z •
          (deriv β (f z) * G z i) ∂volume := hid
      _ = -∫ z in U, φ z • (deriv β (f z) * G z i) ∂volume := by
          congr 1
          exact (TauCeti.setIntegral_smul_eq_integral_smul
            (μ := volume) (Ω := ⟨U, hU⟩)
            (w := fun z => deriv β (f z) * G z i) φD).symm
  calc
    ∫ z in U, β (f z) * GKEK.spacetimeMomentumPartial φ i z ∂volume =
        ∫ z in U, lineDeriv ℝ φ z (smoothConvexMomentumDirection i) * β (f z)
          ∂volume := by
            apply setIntegral_congr_fun hU.measurableSet
            intro z hz
            change β (f z) * GKEK.spacetimeMomentumPartial φ i z =
              lineDeriv ℝ φ z (smoothConvexMomentumDirection i) * β (f z)
            rw [spacetimePartial_eq_lineDeriv φ z (hφ.1.contDiffAt.of_le (by norm_num)) i]
            ring
    _ = -∫ z in U, φ z * (deriv β (f z) * G z i) ∂volume := by
        simpa only [smul_eq_mul, mul_comm] using hidSet
    _ = -∫ z in U, (deriv β (f z) • G z) i * φ z ∂volume := by
        congr 1
        apply setIntegral_congr_fun hU.measurableSet
        intro z hz
        simp [smul_eq_mul, mul_comm]


set_option linter.style.haveILetI false in
/-- **The smooth convex limit step in the proof of the renormalization lemma**. Smooth convex
renormalization preserves the weak subsolution inequality and has momentum gradient `β'(f) • G`. -/
theorem smoothConvexRenormalization {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (hU : IsOpen U) (lam Λ : ℝ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S f : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (hf : GKEK.IsWeakSubsolution U A B S f)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (hconvex : ConvexOn ℝ Set.univ β) (hmono : Monotone β)
    (hb1 : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ x, |deriv β x| ≤ C₁)
    (hb2 : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ x, |deriv (deriv β) x| ≤ C₂) :
    ∃ G Gβ : ℝ × GKEK.Phase d → GKEK.Pos d,
      GKEK.WeakSubsolutionWithGradient U A B S f G ∧
      GKEK.HasWeakMomentumGradientSpacetimeOn U (fun z => β (f z)) Gβ ∧
      (∀ᵐ z ∂volume.restrict U, Gβ z = deriv β (f z) • G z) ∧
      GKEK.WeakSubsolutionWithGradient U A B
        (fun z => deriv β (f z) * S z) (fun z => β (f z)) Gβ := by
  obtain ⟨ρ, hρ, hρc, hρpos, hρmass⟩ := normalizedSmoothConvexKernel (d := d)
  obtain ⟨G, hG, happrox⟩ :=
    smooth_convex_mollification_sequence hU hcoef hf hρ hρc hρpos hρmass
  let Gβ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => deriv β (f z) • G z
  let F₀ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => A z (G z)
  let R₀ : ℝ × GKEK.Phase d → ℝ := fun z => inner ℝ (B z) (G z) + S z
  have hβweak :
      GKEK.HasWeakMomentumGradientSpacetimeOn U (fun z => β (f z)) Gβ := by
    simpa [Gβ] using smoothConvexWeakMomentumGradient hU hG.1 hβ hb1
  refine ⟨G, Gβ, hG, hβweak, ?_, ?_⟩
  · filter_upwards with z
    rfl
  · refine ⟨hβweak, ?_⟩
    intro φ hφ hφU hφpos
    have hφcompact : IsCompact (tsupport φ) := hφ.2
    obtain ⟨ε, hε, hεU⟩ := hφcompact.exists_cthickening_subset_open hU hφU
    let V : Set (ℝ × GKEK.Phase d) := Metric.thickening ε (tsupport φ)
    have hVopen : IsOpen V := by
      dsimp [V]
      exact Metric.isOpen_thickening
    have hVcompact : IsCompact (closure V) := by
      apply hφcompact.cthickening.of_isClosed_subset isClosed_closure
      exact Metric.closure_thickening_subset_cthickening ε (tsupport φ)
    have hVsub : closure V ⊆ U := by
      exact (Metric.closure_thickening_subset_cthickening ε (tsupport φ)).trans hεU
    have hVU : V ⊆ U := by
      exact (Metric.thickening_subset_cthickening ε (tsupport φ)).trans hεU
    have hφV : tsupport φ ⊆ V := by
      exact Metric.self_subset_thickening hε (tsupport φ)
    have hVmeasure : volume V < (⊤ : ℝ≥0∞) := by
      calc
        volume V ≤ volume (closure V) := measure_mono subset_closure
        _ < (⊤ : ℝ≥0∞) := hVcompact.measure_lt_top
    letI instSmoothConvexLimitFiniteNeighborhood :
        IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 hVmeasure.ne
    obtain ⟨hfV, hF₀V, hGV, hR₀V, u, F, R, hbal, hmem,
      huLim, hFLim, hGLim, hRLim⟩ := happrox V hVopen hVcompact hVsub
    have hβpos (x : ℝ) : 0 ≤ deriv β x :=
      (smoothConvexDerivativeSigns hβ hconvex hmono x).1
    have hdissU := convexDissipationTermNonneg hcoef hβ hconvex hmono f G
    have hdiss : ∀ᵐ z ∂volume.restrict V,
        0 ≤ deriv (deriv β) (f z) * inner ℝ (F₀ z) (G z) := by
      filter_upwards [hdissU.filter_mono ae_restrict_le] with z hz
      simpa [F₀] using hz
    have hflux := smooth_convex_flux_of_approximation hVopen hVU
      hφ hφV hφpos hβ hβpos hb1 hb2 hbal hmem
      ⟨hfV, hF₀V, hGV, hR₀V⟩ huLim hFLim hGLim hRLim hdiss
    simpa [Gβ, F₀, R₀, ContinuousLinearMap.map_smul, real_inner_smul_right,
      smul_eq_mul, mul_add, mul_comm, mul_left_comm, mul_assoc] using hflux


end GKEK.Internal.Regularity

end
