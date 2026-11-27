/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRule
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.Local.Basic
import TauCeti.Topology.Sets.Opens
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.UnifTight

/-!
# Absorption and truncation give zero-source subsolutions
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace Metric
open scoped ContDiff ENNReal Convolution Distributions

namespace GKEK.Internal.Wells

/-! The following smooth positive-part approximation is adapted from the construction in
Tau Ceti's `Analysis/Sobolev/W1p/ChainRule.lean`. -/

private noncomputable def kineticUpperPosPartApprox (δ t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.smoothTransition (s / δ)

private theorem kineticUpperSmoothTransitionDivContinuous (δ : ℝ) :
    Continuous (fun s : ℝ => Real.smoothTransition (s / δ)) :=
  Real.smoothTransition.continuous.comp (continuous_id.div_const _)

private theorem kineticUpperPosPartApprox_hasDerivAt (δ t : ℝ) :
    HasDerivAt (kineticUpperPosPartApprox δ)
      (Real.smoothTransition (t / δ)) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((kineticUpperSmoothTransitionDivContinuous δ).intervalIntegrable _ _)
    ((kineticUpperSmoothTransitionDivContinuous δ).stronglyMeasurableAtFilter _ _)
    (kineticUpperSmoothTransitionDivContinuous δ).continuousAt

private theorem kineticUpperPosPartApprox_deriv (δ : ℝ) :
    deriv (kineticUpperPosPartApprox δ) = fun t => Real.smoothTransition (t / δ) :=
  funext fun t => (kineticUpperPosPartApprox_hasDerivAt δ t).deriv

private theorem kineticUpperPosPartApprox_contDiff (δ : ℝ) :
    ContDiff ℝ 2 (kineticUpperPosPartApprox δ) := by
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun t => (kineticUpperPosPartApprox_hasDerivAt δ t).differentiableAt,
    ?_, ?_⟩
  · intro h
    norm_num at h
  · rw [kineticUpperPosPartApprox_deriv]
    exact (Real.smoothTransition.contDiff.comp (contDiff_id.div_const _)).of_le
      (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))

private theorem kineticUpperPosPartApprox_of_nonpos {δ : ℝ} (hδ : 0 < δ)
    {t : ℝ} (ht : t ≤ 0) : kineticUpperPosPartApprox δ t = 0 := by
  have hcongr : kineticUpperPosPartApprox δ t = ∫ _s in (0 : ℝ)..t, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_ge ht] at hs
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg hs.2 hδ.le
  rw [hcongr, intervalIntegral.integral_zero]

private theorem kineticUpperPosPartApprox_nonneg (δ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ kineticUpperPosPartApprox δ t :=
  intervalIntegral.integral_nonneg ht fun _ _ => Real.smoothTransition.nonneg _

private theorem kineticUpperPosPartApprox_le (δ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    kineticUpperPosPartApprox δ t ≤ t := by
  have h := intervalIntegral.integral_mono_on ht
      ((kineticUpperSmoothTransitionDivContinuous δ).intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)))
      fun _ _ => Real.smoothTransition.le_one _
  simpa [kineticUpperPosPartApprox] using h

private theorem kineticUpperPosPartApprox_error {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    |kineticUpperPosPartApprox δ t - max t 0| ≤ δ := by
  rcases le_or_gt t 0 with ht | ht
  · rw [kineticUpperPosPartApprox_of_nonpos hδ ht, max_eq_right ht]
    simpa using hδ.le
  · rw [max_eq_left ht.le]
    have hlow : t - δ ≤ kineticUpperPosPartApprox δ t := by
      rcases le_or_gt t δ with htd | htd
      · have hpos := kineticUpperPosPartApprox_nonneg δ ht.le
        linarith
      · have hsplit : (∫ s in (0 : ℝ)..δ, Real.smoothTransition (s / δ)) +
            (∫ s in (δ : ℝ)..t, Real.smoothTransition (s / δ)) =
              kineticUpperPosPartApprox δ t :=
          intervalIntegral.integral_add_adjacent_intervals
            ((kineticUpperSmoothTransitionDivContinuous δ).intervalIntegrable _ _)
            ((kineticUpperSmoothTransitionDivContinuous δ).intervalIntegrable _ _)
        have hone : (∫ s in (δ : ℝ)..t, Real.smoothTransition (s / δ)) = t - δ := by
          have hone' : (∫ s in (δ : ℝ)..t, Real.smoothTransition (s / δ)) =
              ∫ _s in (δ : ℝ)..t, (1 : ℝ) := by
            refine intervalIntegral.integral_congr fun s hs => ?_
            rw [Set.uIcc_of_le htd.le] at hs
            exact Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 hs.1)
          rw [hone']
          simp
        have hpos : 0 ≤ ∫ s in (0 : ℝ)..δ, Real.smoothTransition (s / δ) :=
          intervalIntegral.integral_nonneg hδ.le fun _ _ => Real.smoothTransition.nonneg _
        linarith [hsplit]
    have hup : kineticUpperPosPartApprox δ t ≤ t := kineticUpperPosPartApprox_le δ ht.le
    rw [abs_le]
    constructor <;> linarith

private def kineticUpperMomentumDirection {d : ℕ} (i : Fin d) : GKEK.Phase d :=
  GKEK.Phase.mk 0 (EuclideanSpace.single i 1)

private theorem kineticUpperPhaseMomentumPartial_eq_lineDeriv {d : ℕ}
    (ψ : GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (i : Fin d) (x : GKEK.Phase d) :
    GKEK.phaseMomentumPartial ψ i x =
      lineDeriv ℝ ψ x (kineticUpperMomentumDirection i) := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  let pslice : GKEK.Pos d → ℝ := fun p => ψ (GKEK.Phase.mk x.q p)
  have hp : ContDiff ℝ ∞ pslice := by
    let L : GKEK.Pos d →ₗ[ℝ] GKEK.Phase d :=
      (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).symm.toLinearMap.comp
        (LinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))
    let f : GKEK.Pos d → GKEK.Phase d := fun p => GKEK.Phase.mk x.q p
    have hmap (p : GKEK.Pos d) : f p = L p + f 0 := by
      change WithLp.toLp 2 (x.q, p) =
        WithLp.toLp 2 (0, p) + WithLp.toLp 2 (x.q, 0)
      rw [← WithLp.toLp_add]
      congr 1
      ext <;> simp
    let A : GKEK.Pos d →ᵃ[ℝ] GKEK.Phase d := AffineMap.mk' f L 0 (by
      intro p
      simpa using hmap p)
    have hcont : Continuous (A : GKEK.Pos d → GKEK.Phase d) :=
      A.continuous_of_finiteDimensional
    let Ac : GKEK.Pos d →ᴬ[ℝ] GKEK.Phase d := ⟨A, hcont⟩
    have hA : ContDiff ℝ ∞ (A : GKEK.Pos d → GKEK.Phase d) := Ac.contDiff
    simpa [Function.comp_def, A, f, pslice] using hψ.comp hA
  have hpd : DifferentiableAt ℝ pslice x.p :=
    (hp.differentiable (by norm_num)).differentiableAt
  have hphase : DifferentiableAt ℝ ψ x :=
    (hψ.differentiable (by norm_num)).differentiableAt
  have hcoord : HasDerivAt (fun t : ℝ => pslice (x.p + t • e))
      (fderiv ℝ pslice x.p e) 0 := by
    have hline : HasDerivAt (fun t : ℝ => x.p + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.p
    have hpd0 : HasFDerivAt pslice (fderiv ℝ pslice x.p)
        (x.p + (0 : ℝ) • e) := by simpa using hpd.hasFDerivAt
    simpa [Function.comp_def] using hpd0.comp_hasDerivAt 0 hline
  have hphaseLine : HasDerivAt
      (fun t : ℝ => ψ (x + t • kineticUpperMomentumDirection i))
      (fderiv ℝ ψ x (kineticUpperMomentumDirection i)) 0 :=
    hphase.hasFDerivAt.hasLineDerivAt (kineticUpperMomentumDirection i)
  have hphaseCoord (t : ℝ) :
      GKEK.Phase.mk x.q (x.p + t • e) = x + t • kineticUpperMomentumDirection i := by
    apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
    apply Prod.ext <;>
      simp [kineticUpperMomentumDirection, GKEK.Phase.mk, GKEK.Phase.q,
        GKEK.Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hfun : (fun t : ℝ => pslice (x.p + t • e)) =
      (fun t => ψ (x + t • kineticUpperMomentumDirection i)) := by
    funext t
    exact congrArg ψ (hphaseCoord t)
  rw [GKEK.phaseMomentumPartial]
  change fderiv ℝ pslice x.p e =
    lineDeriv ℝ ψ x (kineticUpperMomentumDirection i)
  rw [lineDeriv, ← hfun]
  exact hcoord.deriv.symm

set_option linter.style.haveILetI false in
private theorem kineticUpperLocallyMemLpOn_to_locallyIntegrableOn {d : ℕ}
    (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (f : GKEK.Phase d → ℝ)
    (hf : GKEK.LocallyMemLpOn volume D f) : LocallyIntegrableOn f D volume := by
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  have hmem := hf K hK hKD
  have hKfinite : volume K < (⊤ : ℝ≥0∞) := hK.measure_lt_top
  letI kineticUpperFiniteMeasure : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hKfinite⟩
  exact hmem.integrable (by norm_num)

private theorem kineticUpper_hasWeakMomentumLineDeriv {d : ℕ}
    (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (w : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn D w G) (i : Fin d) :
    TauCeti.HasWeakLineDerivOn volume ⟨D, hD⟩ w (fun x => G x i)
      (kineticUpperMomentumDirection i) := by
  have hwloc := kineticUpperLocallyMemLpOn_to_locallyIntegrableOn D hD w hG.2.2.1
  have hGcomp : GKEK.LocallyMemLpOn volume D (fun x => G x i) := by
    intro K hK hKD
    exact (hG.2.2.2.1 K hK hKD).continuousLinearMap_comp
      (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hGloc := kineticUpperLocallyMemLpOn_to_locallyIntegrableOn D hD
    (fun x => G x i) hGcomp
  refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2
    ⟨inferInstance, hwloc, hGloc, ?_⟩
  intro ψ
  let φ : GKEK.Phase d → ℝ := ψ
  have hφ : GKEK.IsPhaseTest φ := ⟨ψ.contDiff, ψ.hasCompactSupport⟩
  have hφD : tsupport φ ⊆ D := ψ.tsupport_subset
  have hweak := hG.2.2.2.2 φ hφ hφD i
  calc
    ∫ x, lineDeriv ℝ (ψ : GKEK.Phase d → ℝ) x
        (kineticUpperMomentumDirection i) * w x ∂volume =
      ∫ x in D, lineDeriv ℝ (ψ : GKEK.Phase d → ℝ) x
        (kineticUpperMomentumDirection i) * w x ∂volume := by
          change ∫ x, lineDeriv ℝ (ψ : GKEK.Phase d → ℝ) x
              (kineticUpperMomentumDirection i) • w x ∂volume =
            ∫ x in D, lineDeriv ℝ (ψ : GKEK.Phase d → ℝ) x
              (kineticUpperMomentumDirection i) • w x ∂volume
          exact (TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
            (μ := volume) (Ω := ⟨D, hD⟩) (w := w) ψ
            (kineticUpperMomentumDirection i)).symm
    _ = ∫ x in D, w x * GKEK.phaseMomentumPartial φ i x ∂volume := by
      apply setIntegral_congr_fun hD.measurableSet
      intro x hx
      change lineDeriv ℝ (ψ : GKEK.Phase d → ℝ) x
          (kineticUpperMomentumDirection i) * w x =
        w x * GKEK.phaseMomentumPartial φ i x
      rw [kineticUpperPhaseMomentumPartial_eq_lineDeriv φ hφ.1 i x]
      ring
    _ = -∫ x in D, G x i * φ x ∂volume := hweak
    _ = -∫ x, (ψ : GKEK.Phase d → ℝ) x * G x i ∂volume := by
      congr 1
      calc
        ∫ x in D, G x i * φ x ∂volume =
            ∫ x in D, (ψ : GKEK.Phase d → ℝ) x * G x i ∂volume := by
              apply setIntegral_congr_fun hD.measurableSet
              intro x hx
              dsimp [φ]
              ring
        _ = ∫ x, (ψ : GKEK.Phase d → ℝ) x * G x i ∂volume := by
              simpa only [TopologicalSpace.Opens.coe_mk, smul_eq_mul] using
                (TauCeti.setIntegral_smul_eq_integral_smul
                  (μ := volume) (Ω := ⟨D, hD⟩) (w := fun x => G x i) ψ)


/-! Local scalar composition/truncation lemmas. These are the directional, local-`L²` portions of
Tau Ceti's mollification argument, specialized in the final application to momentum directions. -/

/-! The local directional truncation proof below is rederived from Tau Ceti's mollification and
weak-limit APIs. It follows the same mollification route as the standard Sobolev adapter, while
keeping this proof independent of that adapter's declaration. -/

private theorem kineticUpperPosPartApprox_contDiffOne (δ : ℝ) :
    ContDiff ℝ 1 (kineticUpperPosPartApprox δ) :=
  (kineticUpperPosPartApprox_contDiff δ).of_le (by norm_num)

private theorem kineticUpperPosPartApprox_deriv_norm_le_one (δ t : ℝ) :
    ‖deriv (kineticUpperPosPartApprox δ) t‖₊ ≤ 1 := by
  rw [kineticUpperPosPartApprox_deriv, ← NNReal.coe_le_coe, coe_nnNorm,
    Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  simpa using Real.smoothTransition.le_one (t / δ)

private theorem kineticUpperTendstoPosPartApprox_deriv {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => deriv (kineticUpperPosPartApprox (δ n)) t) atTop
      (𝓝 (if 0 < t then 1 else 0)) := by
  simp only [kineticUpperPosPartApprox_deriv]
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

private theorem kineticUpperMemLpBoundedCompAux {α : Type*} [MeasurableSpace α] {μ : Measure α}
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

private theorem kineticUpperMemLpBoundedScalarDerivMulAux {α : Type*} [MeasurableSpace α]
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

private theorem kineticUpperHasWeakLineDerivOnBoundedComp {E : Type*} [MeasurableSpace E]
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
    exact kineticUpperMemLpBoundedCompAux (hu K hK hKΩ) hβ hβb
  have hgradLp : ∀ K : Set E, IsCompact K → K ⊆ (Ω : Set E) →
      MemLp (fun x => deriv β (u x) * g x) 2 (μ.restrict K) := by
    intro K hK hKΩ
    exact kineticUpperMemLpBoundedScalarDerivMulAux (hu K hK hKΩ).aestronglyMeasurable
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

private theorem kineticUpperMemLpScalarPositivePart {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {u : α → ℝ} (hu : MemLp u 2 μ) (a : ℝ) :
    MemLp (fun z => max (u z - a) 0) 2 μ := by
  have hconst : MemLp (fun _ : α => a) 2 μ := memLp_const _
  have hshift : MemLp (fun z => u z - a) 2 μ := hu.sub hconst
  simpa using hshift.pos_part

private theorem kineticUpperMemLpMaskedScalar {α : Type*} [MeasurableSpace α] {μ : Measure α}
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

private theorem kineticUpperLocallyIntegrableOnOfLocalMemLpTwo {E : Type*} [MeasurableSpace E]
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

private theorem kineticUpperHasWeakLineDerivOnPositivePartAbove {E : Type*} [MeasurableSpace E]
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
  let β : ℕ → ℝ → ℝ := fun n t => kineticUpperPosPartApprox (δ n) (t - a)
  have hβ (n : ℕ) : ContDiff ℝ 1 (β n) := by
    change ContDiff ℝ 1 (kineticUpperPosPartApprox (δ n) ∘ fun t => t - a)
    exact (kineticUpperPosPartApprox_contDiffOne (δ n)).comp
      (contDiff_id.sub contDiff_const)
  have hderiv (n : ℕ) (t : ℝ) : deriv (β n) t =
      deriv (kineticUpperPosPartApprox (δ n)) (t - a) := by
    change deriv (fun t => kineticUpperPosPartApprox (δ n) (t - a)) t = _
    simpa [Function.comp_def, kineticUpperPosPartApprox_deriv] using
      ((kineticUpperPosPartApprox_hasDerivAt (δ n) (t - a)).comp t
        (HasDerivAt.sub_const a (hasDerivAt_id t))).deriv
  have hβb (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |deriv (β n) t| ≤ C := by
    refine ⟨1, zero_le_one, fun t => ?_⟩
    rw [hderiv]
    have h := kineticUpperPosPartApprox_deriv_norm_le_one (δ n) (t - a)
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs] at h
    simpa [Real.norm_eq_abs] using h
  have hcompLp : ∀ K : Set E, IsCompact K → K ⊆ (Ω : Set E) →
      MemLp (fun x => max (u x - a) 0) 2 (μ.restrict K) := by
    intro K hK hKΩ
    exact @kineticUpperMemLpScalarPositivePart E inferInstance (μ.restrict K)
      (isFiniteMeasure_restrict.2 hK.measure_lt_top.ne) u (hu K hK hKΩ) a
  have hgradLp : ∀ K : Set E, IsCompact K → K ⊆ (Ω : Set E) →
      MemLp (fun x => if a < u x then g x else 0) 2 (μ.restrict K) := by
    intro K hK hKΩ
    exact kineticUpperMemLpMaskedScalar (hu K hK hKΩ).aestronglyMeasurable (hg K hK hKΩ) a
  have hcompLoc := kineticUpperLocallyIntegrableOnOfLocalMemLpTwo hcompLp
  have hgradLoc := kineticUpperLocallyIntegrableOnOfLocalMemLpTwo hgradLp
  rw [TauCeti.hasWeakLineDerivOn_iff_forall_isCompact_closure]
  intro V hVc hVΩ
  have hVΩ' : (V : Set E) ⊆ (Ω : Set E) := subset_closure.trans hVΩ
  have hV : μ (V : Set E) ≠ (∞ : ℝ≥0∞) :=
    ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
  let ν := μ.restrict (V : Set E)
  have huClosure : IntegrableOn u (closure (V : Set E)) μ :=
    (kineticUpperLocallyIntegrableOnOfLocalMemLpTwo hu).integrableOn_compact_subset hVΩ hVc
  have hgClosure : IntegrableOn g (closure (V : Set E)) μ :=
    (kineticUpperLocallyIntegrableOnOfLocalMemLpTwo hg).integrableOn_compact_subset hVΩ hVc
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
      simpa [Real.norm_eq_abs, β] using kineticUpperPosPartApprox_error
        (hδpos n) (u x - a))
  have hcoeffMeas (n : ℕ) : AEStronglyMeasurable (fun x => deriv (β n) (u x)) ν := by
    exact ((hβ n).continuous_deriv le_rfl).comp_aestronglyMeasurable
      huV.aestronglyMeasurable
  have hcoeffBound (n : ℕ) : ∀ᵐ x ∂ν, ‖deriv (β n) (u x)‖₊ ≤ 1 := by
    filter_upwards with x
    rw [hderiv n (u x)]
    exact kineticUpperPosPartApprox_deriv_norm_le_one (δ n) (u x - a)
  have hcoeffLimit : ∀ᵐ x ∂ν,
      Tendsto (fun n => deriv (β n) (u x)) atTop (𝓝 (if a < u x then 1 else 0)) := by
    filter_upwards with x
    simpa only [hderiv, sub_pos] using kineticUpperTendstoPosPartApprox_deriv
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
    (kineticUpperHasWeakLineDerivOnBoundedComp hu hg hweak (hβ n) (hβb n)).mono hVΩ'
  exact TauCeti.hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub
    (hcompLoc.mono_set hVΩ') (hgradLoc.mono_set hVΩ') hweakn hvalConv hcoefProduct

set_option linter.style.haveILetI false in
private theorem kineticUpperMomentumSobolevTruncation {d : ℕ}
    (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (w : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn D w G)
    (hw_bound : GKEK.EssentiallyBoundedOn volume D w) (m : ℝ) :
    GKEK.MomentumSobolevOn D (fun x => max (w x - m) 0) := by
  classical
  let μD : Measure (GKEK.Phase d) := volume.restrict D
  let S : Set (GKEK.Phase d) := {x | m < w x}
  let Gm : GKEK.Phase d → GKEK.Pos d := S.indicator G
  have hS_D : NullMeasurableSet S μD :=
    nullMeasurableSet_lt
      ((aestronglyMeasurable_const :
        AEStronglyMeasurable (fun _ : GKEK.Phase d => m) μD).aemeasurable)
      hw_bound.aestronglyMeasurable.aemeasurable
  have hGm_aes : AEStronglyMeasurable Gm μD := by
    exact (hG.2.1.indicator₀ hS_D).congr (Eventually.of_forall fun x => by
      simp [Gm, Set.indicator])
  have htrunc_local : GKEK.LocallyMemLpOn volume D
      (fun x => max (w x - m) 0) := by
    intro K hK hKD
    letI kineticUpperTruncationFiniteRestrict : IsFiniteMeasure (volume.restrict K) :=
      isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    exact kineticUpperMemLpScalarPositivePart
      (hG.2.2.1 K hK hKD) m
  have hGm_local : GKEK.LocallyMemLpOn volume D Gm := by
    intro K hK hKD
    have hlocal := hG.2.2.1 K hK hKD
    have hS_K : NullMeasurableSet S (volume.restrict K) :=
      nullMeasurableSet_lt
        (aestronglyMeasurable_const :
          AEStronglyMeasurable (fun _ : GKEK.Phase d => m) (volume.restrict K)).aemeasurable
        hlocal.aestronglyMeasurable.aemeasurable
    exact (hG.2.2.2.1 K hK hKD).indicator hS_K
  have hline (i : Fin d) : TauCeti.HasWeakLineDerivOn volume ⟨D, hD⟩
      (fun x => max (w x - m) 0) (fun x => Gm x i)
      (kineticUpperMomentumDirection i) := by
    have hcoord : ∀ K : Set (GKEK.Phase d), IsCompact K → K ⊆ D →
        MemLp (fun x => G x i) 2 (volume.restrict K) := by
      intro K hK hKD
      exact (hG.2.2.2.1 K hK hKD).continuousLinearMap_comp
        (EuclideanSpace.proj (𝕜 := ℝ) i)
    have hcoordGm : (fun x => Gm x i) = (fun x => if m < w x then G x i else 0) := by
      funext x
      by_cases hx : m < w x <;> simp [Gm, S, hx]
    have hweak := kineticUpper_hasWeakMomentumLineDeriv D hD w G hG i
    have hweakTrunc := kineticUpperHasWeakLineDerivOnPositivePartAbove
      (hu := fun K hK hKD => hG.2.2.1 K hK hKD)
      (hg := hcoord) hweak m
    simpa only [hcoordGm] using hweakTrunc
  refine ⟨Gm, ⟨hD, hGm_aes, htrunc_local, hGm_local, ?_⟩⟩
  intro φ hφ hφD i
  let ψ : 𝓓(⟨D, hD⟩, ℝ) := ⟨φ, hφ.1, hφ.2, hφD⟩
  have hweak := (hline i).integral_lineDeriv_smul_eq_neg_integral_smul ψ
  calc
    ∫ x in D, max (w x - m) 0 * GKEK.phaseMomentumPartial φ i x ∂volume =
        ∫ x in D, lineDeriv ℝ (ψ : GKEK.Phase d → ℝ) x
          (kineticUpperMomentumDirection i) * max (w x - m) 0 ∂volume := by
            apply setIntegral_congr_fun hD.measurableSet
            intro x hx
            dsimp [ψ]
            rw [kineticUpperPhaseMomentumPartial_eq_lineDeriv φ hφ.1 i x]
            ring
    _ = ∫ x in D, lineDeriv ℝ (ψ : GKEK.Phase d → ℝ) x
          (kineticUpperMomentumDirection i) • max (w x - m) 0 ∂volume := by
            simp only [smul_eq_mul]
    _ = ∫ x, lineDeriv ℝ (ψ : GKEK.Phase d → ℝ) x
          (kineticUpperMomentumDirection i) • max (w x - m) 0 ∂volume :=
          TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
            (μ := volume) (Ω := ⟨D, hD⟩) (w := fun x => max (w x - m) 0)
            ψ (kineticUpperMomentumDirection i)
    _ = -∫ x, (ψ : GKEK.Phase d → ℝ) x • Gm x i ∂volume := hweak
    _ = -∫ x in D, (ψ : GKEK.Phase d → ℝ) x • Gm x i ∂volume := by
          simpa only [TopologicalSpace.Opens.coe_mk] using
            congrArg (fun r : ℝ => -r)
              (TauCeti.setIntegral_smul_eq_integral_smul
                (μ := volume) (Ω := ⟨D, hD⟩) (w := fun x => Gm x i) ψ).symm
    _ = -∫ x in D, Gm x i * φ x ∂volume := by
          congr 1
          apply setIntegral_congr_fun hD.measurableSet
          intro x hx
          dsimp [ψ]
          ring


private theorem kineticUpperSmoothTruncation_pairing_nonpos {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (w κ : GKEK.Phase d → ℝ)
    (hw_bound : GKEK.EssentiallyBoundedOn volume D w)
    (hκ_bound : GKEK.EssentiallyBoundedOn volume D κ)
    (hw_nonneg : ∀ᵐ x ∂(volume.restrict D), 0 ≤ w x)
    (hκ_nonneg : ∀ᵐ x ∂(volume.restrict D), 0 ≤ κ x)
    (hw_grad : GKEK.MomentumSobolevOn D w)
    (heq : GKEK.WeakNegativeGeneratorEquationOn .adjoint D U γ ε w
      (fun x => -κ x * w x))
    (m δ : ℝ) (hδ : 0 < δ)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ)
    (hφD : tsupport φ ⊆ D) (hφ_nonneg : ∀ x, 0 ≤ φ x) :
    ∫ x in D, kineticUpperPosPartApprox δ (w x - m) *
      (-GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x) ∂volume ≤ 0 := by
  obtain ⟨G, hG⟩ := hw_grad
  have hUloc : LocallyLipschitzOn (GKEK.projQ D) U := by
    apply hU_lip.locallyLipschitzOn.mono
    exact Set.subset_univ _
  have hwbounded : GKEK.LocallyEssentiallyBoundedOn volume D w := by
    intro K hK hKD
    change MemLp w ⊤ (volume.restrict K)
    exact hw_bound.mono_measure (Measure.restrict_mono_set volume hKD)
  have hsourceLoc : GKEK.LocallyMemLpOn volume D (fun x => -κ x * w x) := by
    intro K hK hKD
    have hκK : MemLp κ ⊤ (volume.restrict K) :=
      hκ_bound.mono_measure (Measure.restrict_mono_set volume hKD)
    have hwK : MemLp w 2 (volume.restrict K) := hG.2.2.1 K hK hKD
    have hprod : MemLp (κ * w) 2 (volume.restrict K) :=
      MemLp.mul (hpqr := ENNReal.HolderTriple.symm) hκK hwK
    have hprodneg : MemLp (fun x => -κ x * w x) 2 (volume.restrict K) := by
      convert hprod.neg using 1
      ext x
      simp only [Pi.neg_apply, Pi.mul_apply]
      rw [neg_mul]
    exact hprodneg
  have hsourcePairing : ∀ χ, GKEK.IsPhaseTest χ → tsupport χ ⊆ D →
      GKEK.OrdinaryPhaseTestPairing .adjoint D U γ ε w χ =
        ∫ x in D, (-κ x * w x) * χ x ∂volume := by
    intro χ hχ hχD
    simpa [GKEK.OrdinaryPhaseTestPairing] using heq.2.2.2 χ hχ hχD
  let β : ℝ → ℝ := fun t => kineticUpperPosPartApprox δ (t - m)
  have hβ : ContDiff ℝ 2 β := by
    exact kineticUpperPosPartApprox_contDiff δ |>.comp
      (contDiff_id.sub contDiff_const)
  have hβderiv (t : ℝ) : deriv β t = Real.smoothTransition ((t - m) / δ) := by
    have h := (kineticUpperPosPartApprox_hasDerivAt δ (t - m)).comp t
      ((hasDerivAt_id t).sub_const m)
    simpa [β, Function.comp_def, div_eq_mul_inv, mul_comm] using h.deriv
  have hβderiv2 (t : ℝ) :
      deriv (deriv β) t = deriv Real.smoothTransition ((t - m) / δ) / δ := by
    have hcomp : HasDerivAt (fun y : ℝ => Real.smoothTransition ((y - m) / δ))
        (deriv Real.smoothTransition ((t - m) / δ) / δ) t := by
      have hinner : HasDerivAt (fun y : ℝ => (y - m) / δ) (1 / δ) t := by
        exact ((hasDerivAt_id t).sub_const m).div_const δ
      convert ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
        |>.differentiableAt).hasDerivAt.comp t hinner using 1 <;>
        simp [div_eq_mul_inv, Function.comp_def, sub_mul, mul_comm]
    rw [show deriv β = fun y => Real.smoothTransition ((y - m) / δ) from funext hβderiv]
    exact hcomp.deriv
  have hβ'nonneg (t : ℝ) : 0 ≤ deriv β t := by
    rw [hβderiv]
    exact Real.smoothTransition.nonneg _
  have hβ''nonneg (t : ℝ) : 0 ≤ deriv (deriv β) t := by
    rw [hβderiv2]
    exact div_nonneg Real.smoothTransition.monotone.deriv_nonneg hδ.le
  have hchain :=
    (GKEK.Internal.Cauchy.localChainRule U γ ε hγ hε .adjoint β hβ).2
      D hD hUloc w (fun x => -κ x * w x) G hwbounded hsourceLoc hG hsourcePairing
  have hpair := hchain.1 φ hφ hφD
  have hsourceNonpos :
      (fun x => (deriv β (w x) * (-κ x * w x) -
        γ * ε * deriv (deriv β) (w x) * ‖G x‖ ^ 2) * φ x) ≤ᵐ[volume.restrict D] 0 := by
    filter_upwards [hκ_nonneg, hw_nonneg] with x hκx hwx
    have hkw : 0 ≤ κ x * w x := mul_nonneg hκx hwx
    have hkwneg : -κ x * w x = -(κ x * w x) := neg_mul _ _
    have hfirst : deriv β (w x) * (-κ x * w x) ≤ 0 :=
      hkwneg ▸ mul_nonpos_of_nonneg_of_nonpos (hβ'nonneg (w x)) (neg_nonpos.mpr hkw)
    have hsecond : 0 ≤ γ * ε * deriv (deriv β) (w x) * ‖G x‖ ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg hγ.le hε.le) (hβ''nonneg (w x))) (sq_nonneg _)
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by linarith [hsecond]))
      (hφ_nonneg x)
  calc
    ∫ x in D, β (w x) *
        (-GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x) ∂volume =
      ∫ x in D,
        (deriv β (w x) * (-κ x * w x) -
          γ * ε * deriv (deriv β) (w x) * ‖G x‖ ^ 2) * φ x ∂volume := hpair
    _ ≤ 0 := integral_nonpos_of_ae hsourceNonpos

private theorem kineticUpperTruncation_pairing_nonpos {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (w κ : GKEK.Phase d → ℝ)
    (hw_bound : GKEK.EssentiallyBoundedOn volume D w)
    (hκ_bound : GKEK.EssentiallyBoundedOn volume D κ)
    (hw_nonneg : ∀ᵐ x ∂(volume.restrict D), 0 ≤ w x)
    (hκ_nonneg : ∀ᵐ x ∂(volume.restrict D), 0 ≤ κ x)
    (hw_grad : GKEK.MomentumSobolevOn D w)
    (heq : GKEK.WeakNegativeGeneratorEquationOn .adjoint D U γ ε w
      (fun x => -κ x * w x))
    (m : ℝ) (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ)
    (hφD : tsupport φ ⊆ D) (hφ_nonneg : ∀ x, 0 ≤ φ x) :
    ∫ x in D, max (w x - m) 0 *
      (-GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x) ∂volume ≤ 0 := by
  classical
  let K : Set (GKEK.Phase d) := tsupport φ
  let μD : Measure (GKEK.Phase d) := volume.restrict D
  let O : GKEK.Phase d → ℝ := fun x =>
    -GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x
  have hK : IsCompact K := hφ.2
  have hKD : K ⊆ D := hφD
  have hUloc : LocallyLipschitzOn (GKEK.projQ D) U := by
    apply hU_lip.locallyLipschitzOn.mono
    exact Set.subset_univ _
  obtain ⟨_, hOmeas, _, hOsupport, C, hC, hObound⟩ :=
    GKEK.Internal.Cauchy.weightedTestsEquivalencePhaseOperatorData U γ ε hγ hε
      D hD hUloc .adjoint φ hφ hφD
  have hOzero (x : GKEK.Phase d) (hx : x ∉ K) : O x = 0 := by
    by_contra hne
    exact hx (hOsupport (subset_tsupport O (Function.mem_support.mpr hne)))
  have hOboundOnK : ∀ᵐ x ∂(volume.restrict K), ‖O x‖ ≤ C :=
    hObound.mono fun x hx => hx.2
  have hOboundVolume : ∀ᵐ x ∂volume, x ∈ K → ‖O x‖ ≤ C :=
    (ae_restrict_iff' hK.measurableSet).mp hOboundOnK
  have hOboundD : ∀ᵐ x ∂μD, ‖O x‖ ≤ C := by
    filter_upwards [ae_mono Measure.restrict_le_self hOboundVolume] with x hx
    by_cases hxK : x ∈ K
    · exact hx hxK
    · rw [hOzero x hxK]
      simpa using hC
  have hessfin : eLpNormEssSup w μD < ⊤ := by
    rw [← eLpNorm_exponent_top hw_bound.aestronglyMeasurable]
    exact hw_bound.eLpNorm_lt_top
  let W : ℝ := (eLpNormEssSup w μD).toReal + 1
  have hWnonneg : 0 ≤ W := by positivity
  have hwBoundD : ∀ᵐ x ∂μD, |w x| ≤ W := by
    filter_upwards [ae_le_eLpNormEssSup (f := w) (μ := μD)] with x hx
    have hx' : ENNReal.ofReal |w x| ≤ eLpNormEssSup w μD := by
      simpa only [← ofReal_norm, Real.norm_eq_abs] using hx
    have hx'' : |w x| ≤ (eLpNormEssSup w μD).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hessfin.ne).mp hx'
    exact hx''.trans (le_add_of_nonneg_right (by norm_num))
  let B : ℝ := (W + |m| + 1) * C
  have hBnonneg : 0 ≤ B := by
    dsimp [B]
    positivity
  have hμK : μD K < ⊤ := by
    rw [Measure.restrict_apply hK.measurableSet]
    exact (measure_mono inter_subset_left).trans_lt hK.measure_lt_top
  have hdom : Integrable (K.indicator fun _ : GKEK.Phase d => B) μD := by
    rw [integrable_indicator_iff hK.measurableSet]
    exact integrableOn_const hμK.ne
  let δ : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  have hδpos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδle (n : ℕ) : δ n ≤ 1 := by
    dsimp [δ]
    have hn : 1 ≤ (n + 1 : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    exact (div_le_one (by positivity)).2 hn
  have hδtendsto : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let f : ℕ → GKEK.Phase d → ℝ := fun n x =>
    kineticUpperPosPartApprox (δ n) (w x - m) * O x
  let fLimit : GKEK.Phase d → ℝ := fun x => max (w x - m) 0 * O x
  have hfMeas (n : ℕ) : AEStronglyMeasurable (f n) μD := by
    let βn : ℝ → ℝ := fun t => kineticUpperPosPartApprox (δ n) (t - m)
    have hβn : Continuous βn := by
      exact (kineticUpperPosPartApprox_contDiff (δ n)).continuous.comp
        (continuous_id.sub continuous_const)
    change AEStronglyMeasurable (fun x => βn (w x) * O x) μD
    exact (hβn.comp_aestronglyMeasurable hw_bound.aestronglyMeasurable).mul
      hOmeas.aestronglyMeasurable
  have hfLimitMeas : AEStronglyMeasurable fLimit μD := by
    have hmax : Continuous (fun t : ℝ => max (t - m) 0) :=
      (continuous_id.sub continuous_const).max continuous_const
    change AEStronglyMeasurable (fun x => max (w x - m) 0 * O x) μD
    exact (hmax.comp_aestronglyMeasurable hw_bound.aestronglyMeasurable).mul
      hOmeas.aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ x ∂μD,
      ‖f n x‖ ≤ (K.indicator fun _ : GKEK.Phase d => B) x := by
    filter_upwards [hwBoundD, hOboundD] with x hxw hxo
    by_cases hxK : x ∈ K
    · have herr := kineticUpperPosPartApprox_error (hδpos n) (w x - m)
      have hmax : 0 ≤ max (w x - m) 0 := le_max_right _ _
      have hmaxBound : max (w x - m) 0 ≤ |w x| + |m| := by
        apply max_le
        · linarith [le_abs_self (w x), neg_le_abs m]
        · positivity
      have happroxNorm :
          ‖kineticUpperPosPartApprox (δ n) (w x - m)‖ ≤ W + |m| + 1 := by
        rw [Real.norm_eq_abs]
        have htriangle :
            |kineticUpperPosPartApprox (δ n) (w x - m)| ≤
              |kineticUpperPosPartApprox (δ n) (w x - m) - max (w x - m) 0| +
                |max (w x - m) 0| := by
          calc
            |kineticUpperPosPartApprox (δ n) (w x - m)| =
                |(kineticUpperPosPartApprox (δ n) (w x - m) -
                  max (w x - m) 0) + max (w x - m) 0| := by
                  congr 1
                  ring
            _ ≤ _ := abs_add_le _ _
        rw [abs_of_nonneg hmax] at htriangle
        calc
          |kineticUpperPosPartApprox (δ n) (w x - m)| ≤
              δ n + max (w x - m) 0 := by linarith
          _ ≤ 1 + (W + |m|) := by linarith [hδle n, hxw, hmaxBound]
          _ = W + |m| + 1 := by ring
      have hprod :
          ‖kineticUpperPosPartApprox (δ n) (w x - m) * O x‖ ≤ B := by
        rw [norm_mul]
        exact mul_le_mul happroxNorm hxo (norm_nonneg _) (by positivity)
      simpa [f, hxK, B] using hprod
    · simp [f, hOzero x hxK, hxK, B]
  have hpoint (x : GKEK.Phase d) : Tendsto (fun n => f n x) atTop (𝓝 (fLimit x)) := by
    have happrox : Tendsto
        (fun n => kineticUpperPosPartApprox (δ n) (w x - m)) atTop
        (𝓝 (max (w x - m) 0)) := by
      have hnorm : Tendsto
          (fun n => kineticUpperPosPartApprox (δ n) (w x - m) - max (w x - m) 0)
          atTop (𝓝 0) :=
        squeeze_zero_norm (fun n => by
          simpa [Real.norm_eq_abs] using
            kineticUpperPosPartApprox_error (hδpos n) (w x - m)) hδtendsto
      simpa using hnorm.add_const (max (w x - m) 0)
    simpa [f, fLimit] using happrox.mul_const (O x)
  have hDCT : Tendsto (fun n => ∫ x, f n x ∂μD) atTop
      (𝓝 (∫ x, fLimit x ∂μD)) := by
    apply tendsto_integral_of_dominated_convergence (bound := K.indicator fun _ => B)
    · exact fun n => hfMeas n
    · exact hdom
    · exact hbound
    · filter_upwards with x
      exact hpoint x
  have hpair (n : ℕ) : ∫ x in D,
      kineticUpperPosPartApprox (δ n) (w x - m) * O x ∂volume ≤ 0 := by
    simpa [O] using kineticUpperSmoothTruncation_pairing_nonpos U hU_lip γ ε hγ hε
      D hD w κ hw_bound hκ_bound hw_nonneg hκ_nonneg hw_grad heq m (δ n)
      (hδpos n) φ hφ hφD hφ_nonneg
  have htarget : Tendsto (fun n => ∫ x in D,
      kineticUpperPosPartApprox (δ n) (w x - m) *
        (-GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x) ∂volume) atTop
      (𝓝 (∫ x in D, max (w x - m) 0 *
        (-GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x) ∂volume)) := by
    simpa [μD, f, fLimit, O, GKEK.phaseLebesgueAdjointFor] using hDCT
  exact le_of_tendsto htarget (Filter.Eventually.of_forall fun n => by
    simpa [O] using hpair n)

/-- The truncations step in the proof of Lemma (lem:kinetic-upper): the absorption equation makes
the untruncated function a distributional subsolution under the source potential and parameter
hypotheses. -/
theorem kinetic_upper_truncations_untruncated {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (D₁ : Set (GKEK.Phase d)) (w κ : GKEK.Phase d → ℝ)
    (hw_nonneg : ∀ᵐ x ∂(volume.restrict D₁), 0 ≤ w x)
    (hκ_nonneg : ∀ᵐ x ∂(volume.restrict D₁), 0 ≤ κ x)
    (heq : GKEK.WeakNegativeGeneratorEquationOn .adjoint D₁ U γ ε w
      (fun x => -κ x * w x)) :
    ∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ D₁ → (∀ x, 0 ≤ φ x) →
      ∫ x in D₁, w x * (-GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x) ∂volume ≤ 0 := by
  intro φ hφ hφD hφ_nonneg
  have hsource : (fun x => (-κ x * w x) * φ x) ≤ᵐ[volume.restrict D₁] 0 := by
    filter_upwards [hκ_nonneg, hw_nonneg] with x hκx hwx
    calc
      (-κ x * w x) * φ x = (-(κ x * w x)) * φ x := by rw [neg_mul]
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_nonneg hκx hwx)) (hφ_nonneg x)
  have hUloc : LocallyLipschitzOn (GKEK.projQ D₁) U :=
    hU_lip.locallyLipschitzOn.mono (Set.subset_univ _)
  let O : GKEK.Phase d → ℝ := fun x =>
    -GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x
  obtain ⟨_, hOmeas, _, hOsupp, C, _, hObound⟩ :=
    GKEK.Internal.Cauchy.weightedTestsEquivalencePhaseOperatorData U γ ε hγ hε
      D₁ heq.1 hUloc .adjoint φ hφ hφD
  have hleft : IntegrableOn (fun x => w x * O x) (tsupport φ) volume :=
    (heq.2.1.integrableOn_compact_subset hφD hφ.2).mul_bdd hOmeas.aestronglyMeasurable
      (hObound.mono fun _ hx => hx.2)
  have _hleftD : IntegrableOn (fun x => w x * O x) D₁ volume := by
    refine hleft.of_forall_sdiff_eq_zero heq.1.measurableSet ?_
    intro x hx
    have hOz : O x = 0 := by
      by_contra hne
      exact hx.2 (hOsupp (subset_tsupport O (Function.mem_support.mpr hne)))
    rw [hOz, mul_zero]
  obtain ⟨B, hB⟩ := hφ.2.exists_bound_of_continuousOn hφ.1.continuous.continuousOn
  have hright : IntegrableOn (fun x => (-κ x * w x) * φ x) (tsupport φ) volume :=
    (heq.2.2.1.integrableOn_compact_subset hφD hφ.2).mul_bdd
      hφ.1.continuous.aestronglyMeasurable
      ((ae_restrict_mem hφ.2.measurableSet).mono fun x hx => hB x hx)
  have hrightD : IntegrableOn (fun x => (-κ x * w x) * φ x) D₁ volume := by
    refine hright.of_forall_sdiff_eq_zero heq.1.measurableSet ?_
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx.2, mul_zero]
  have hweak := heq.2.2.2 φ hφ hφD
  calc
    ∫ x in D₁, w x * (-GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x) ∂volume =
        ∫ x in D₁, w x * O x ∂volume := by simp [O]
    _ = ∫ x in D₁, (-κ x * w x) * φ x ∂volume := hweak
    _ ≤ ∫ _x in D₁, (0 : ℝ) ∂volume :=
      integral_mono_ae hrightD (integrable_zero _ _ _) hsource
    _ = 0 := integral_zero _ _

/-- The truncations step in the proof of Lemma (lem:kinetic-upper): every positive-part truncation
has a nonpositive distributional pairing. -/
theorem kinetic_upper_truncations_truncated_subsolution {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (w κ : GKEK.Phase d → ℝ)
    (hw_bound : GKEK.EssentiallyBoundedOn volume D w)
    (hκ_bound : GKEK.EssentiallyBoundedOn volume D κ)
    (hw_nonneg : ∀ᵐ x ∂(volume.restrict D), 0 ≤ w x)
    (hκ_nonneg : ∀ᵐ x ∂(volume.restrict D), 0 ≤ κ x)
    (hw_grad : GKEK.MomentumSobolevOn D w)
    (heq : GKEK.WeakNegativeGeneratorEquationOn .adjoint D U γ ε w
      (fun x => -κ x * w x)) (m : ℝ) :
    ∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ D → (∀ x, 0 ≤ φ x) →
      ∫ x in D, max (w x - m) 0 *
        (-GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x) ∂volume ≤ 0 := by
  intro φ hφ hφD hφ_nonneg
  exact kineticUpperTruncation_pairing_nonpos U hU_lip γ ε hγ hε D hD w κ
    hw_bound hκ_bound hw_nonneg hκ_nonneg hw_grad heq m φ hφ hφD hφ_nonneg

/-- The truncations step in the proof of Lemma (lem:kinetic-upper): the adjoint absorption equation
makes both the solution and each positive-part truncation subsolutions, and the truncations retain
local momentum Sobolev regularity. -/
theorem kinetic_upper_truncations {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (D₁ : Set (GKEK.Phase d)) (hD₁_open : IsOpen D₁)
    (w κ : GKEK.Phase d → ℝ)
    (hw_bound : GKEK.EssentiallyBoundedOn volume D₁ w)
    (hκ_bound : GKEK.EssentiallyBoundedOn volume D₁ κ)
    (hw_nonneg : ∀ᵐ x ∂(volume.restrict D₁), 0 ≤ w x)
    (hκ_nonneg : ∀ᵐ x ∂(volume.restrict D₁), 0 ≤ κ x)
    (hw_grad : GKEK.MomentumSobolevOn D₁ w)
    (heq : GKEK.WeakNegativeGeneratorEquationOn .adjoint D₁ U γ ε w
      (fun x => -κ x * w x)) :
    (∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ D₁ → (∀ x, 0 ≤ φ x) →
      ∫ x in D₁, w x * (-GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x) ∂volume ≤ 0) ∧
    ∀ m : ℝ, GKEK.MomentumSobolevOn D₁ (fun x => max (w x - m) 0) ∧
      ∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ D₁ → (∀ x, 0 ≤ φ x) →
        ∫ x in D₁, max (w x - m) 0 *
          (-GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x) ∂volume ≤ 0 := by
  refine ⟨?_, ?_⟩
  · exact kinetic_upper_truncations_untruncated U hU_lip γ ε hγ hε
      D₁ w κ hw_nonneg hκ_nonneg heq
  · intro m
    refine ⟨?_, ?_⟩
    · obtain ⟨G, hG⟩ := hw_grad
      exact kineticUpperMomentumSobolevTruncation D₁ hD₁_open w G hG hw_bound m
    · exact kinetic_upper_truncations_truncated_subsolution U hU_lip γ ε hγ hε
        D₁ hD₁_open w κ hw_bound hκ_bound hw_nonneg hκ_nonneg hw_grad heq m

end GKEK.Internal.Wells

end
