/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.Defs
public import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
public import TauCeti.MeasureTheory.Function.Lp.Iterated
public import GeometricKineticEK.Foundations.MomentumSobolev

import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Anchored momentum Poincaré estimate for kinetic Cauchy access -/

@[expose] public section

open MeasureTheory Set TopologicalSpace TestFunction
open scoped ENNReal Distributions ContDiff Gradient
set_option linter.style.haveILetI false

namespace GKEK.Internal.Diffusive

/-- The anchored momentum poincare step in the proof of Lemma (cp:lem:kinetic-cs-access). The
Poincaré--Wirtinger estimate on a bounded convex momentum set is anchored at the mean on a fixed
positive-volume interior subset. -/
theorem kineticCsAnchoredMomentumPoincareFiber {d : ℕ} (O S : Set (GKEK.Pos d))
    (hOpen : IsOpen O) (hConvex : Convex ℝ O) (hBounded : Bornology.IsBounded O)
    (hSOpen : IsOpen S) (hSsub : S ⊆ O) (hSvol : 0 < volume S)
    (u : TauCeti.W1p volume ⟨O, hOpen⟩ (2 : ℝ≥0∞)) (c : ℝ)
    (hAnchor : ∀ᵐ p ∂volume.restrict S, TauCeti.W1p.value u p = c) :
    eLpNorm (fun p => TauCeti.W1p.value u p - c) (2 : ℝ≥0∞) (volume.restrict O) ≤
      ENNReal.ofReal ((volume : Measure (GKEK.Pos d)).real
        (Metric.ball (0 : GKEK.Pos d) 1) * Metric.diam O ^ (d + 1) /
        (volume : Measure (GKEK.Pos d)).real S) * ‖TauCeti.W1p.gradient u‖ₑ := by
  have hOfinite : volume O ≠ (∞ : ℝ≥0∞) :=
    ((measure_mono subset_closure).trans_lt hBounded.isCompact_closure.measure_lt_top).ne
  have hSfinite : volume S ≠ (∞ : ℝ≥0∞) := ne_top_of_le_ne_top hOfinite (measure_mono hSsub)
  have hSnull : NullMeasurableSet S volume := hSOpen.measurableSet.nullMeasurableSet
  have hSzero : volume S ≠ 0 := hSvol.ne'
  letI : IsFiniteMeasure (volume.restrict S) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact hSfinite.lt_top
  have hSmeasure_ne : volume.restrict S ≠ 0 := by
    intro hzero
    have hmass := congrArg (fun μ : Measure (GKEK.Pos d) => μ Set.univ) hzero
    apply hSzero
    simpa [Measure.restrict_apply_univ] using hmass
  letI : NeZero (volume.restrict S) := ⟨hSmeasure_ne⟩
  have hAverage : (⨍ p in S, TauCeti.W1p.value u p ∂volume) = c := by
    rw [average_congr hAnchor]
    simp [average_const]
  have hPoincare := TauCeti.W1p.eLpNorm_value_sub_setAverage_le_of_convex
    (mu := volume) (Omega := ⟨O, hOpen⟩) (S := S) (p := (2 : ℝ≥0∞))
    (by norm_num) hConvex hBounded hSnull hSsub hSzero u
  rw [hAverage] at hPoincare
  simpa [GKEK.Pos, finrank_euclideanSpace_fin] using hPoincare

private theorem kineticCsAnchoredMomentumPoincareOfSlices {d : ℕ}
    (Oq Op S : Set (GKEK.Pos d)) (hOq : IsOpen Oq) (hOp : IsOpen Op)
    (hOpConvex : Convex ℝ Op)
    (hOpBounded : Bornology.IsBounded Op) (hSOpen : IsOpen S) (hSsub : S ⊆ Op)
    (hSvol : 0 < volume S) (u : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (c : ℝ) (hD : MemLp u (2 : ℝ≥0∞)
      (volume.restrict {x | x.q ∈ Oq ∧ x.p ∈ Op}))
    (hDG : MemLp G (2 : ℝ≥0∞)
      (volume.restrict {x | x.q ∈ Oq ∧ x.p ∈ Op}))
    (hSlices : ∀ᵐ q ∂volume.restrict Oq,
      ∃ w : TauCeti.W1p volume ⟨Op, hOp⟩ (2 : ℝ≥0∞),
        TauCeti.W1p.value w =ᵐ[volume.restrict Op]
          (fun p => u (GKEK.Phase.mk q p)) ∧
        TauCeti.W1p.gradient w =ᵐ[volume.restrict Op]
          (fun p => G (GKEK.Phase.mk q p)))
    (hAnchor : ∀ᵐ x ∂volume.restrict {x | x.q ∈ Oq ∧ x.p ∈ S}, u x = c) :
    eLpNorm (fun x => u x - c) (2 : ℝ≥0∞)
        (volume.restrict {x | x.q ∈ Oq ∧ x.p ∈ Op}) ≤
      ENNReal.ofReal ((volume : Measure (GKEK.Pos d)).real
        (Metric.ball (0 : GKEK.Pos d) 1) * Metric.diam Op ^ (d + 1) /
        (volume : Measure (GKEK.Pos d)).real S) *
        eLpNorm G (2 : ℝ≥0∞)
          (volume.restrict {x | x.q ∈ Oq ∧ x.p ∈ Op}) := by
  let e : (GKEK.Pos d × GKEK.Pos d) ≃L[ℝ] GKEK.Phase d :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm
  let D : Set (GKEK.Phase d) := {x | x.q ∈ Oq ∧ x.p ∈ Op}
  let μq : Measure (GKEK.Pos d) := volume.restrict Oq
  let μp : Measure (GKEK.Pos d) := volume.restrict Op
  have heq : e ⁻¹' D = Oq ×ˢ Op := by
    ext z
    change ((WithLp.toLp 2 z).fst ∈ Oq ∧ (WithLp.toLp 2 z).snd ∈ Op) ↔ _
    simp
  have hDopen : IsOpen D := by
    change IsOpen ((fun x : GKEK.Phase d => x.q) ⁻¹' Oq ∩
      (fun x : GKEK.Phase d => x.p) ⁻¹' Op)
    exact (hOq.preimage (WithLp.continuous_fst 2 _ _)).inter
      (hOp.preimage (WithLp.continuous_snd 2 _ _))
  have hmp : MeasurePreserving e (volume.prod volume) volume := by
    exact WithLp.volume_preserving_toLp (GKEK.Pos d) (GKEK.Pos d)
  have hmpD : MeasurePreserving e (volume.restrict (Oq ×ˢ Op)) (volume.restrict D) := by
    have h := hmp.restrict_preimage hDopen.measurableSet
    rw [← Measure.volume_eq_prod] at h
    simpa [heq] using h
  have hprod : μq.prod μp = volume.restrict (Oq ×ˢ Op) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hmp' : MeasurePreserving e (μq.prod μp) (volume.restrict D) := by
    rw [hprod]
    exact hmpD
  let μs : Measure (GKEK.Pos d) := volume.restrict S
  let Da : Set (GKEK.Phase d) := {x | x.q ∈ Oq ∧ x.p ∈ S}
  have hDaopen : IsOpen Da := by
    change IsOpen ((fun x : GKEK.Phase d => x.q) ⁻¹' Oq ∩
      (fun x : GKEK.Phase d => x.p) ⁻¹' S)
    exact (hOq.preimage (WithLp.continuous_fst 2 _ _)).inter
      (hSOpen.preimage (WithLp.continuous_snd 2 _ _))
  have hpreA : e ⁻¹' Da = Oq ×ˢ S := by
    ext z
    change ((WithLp.toLp 2 z).fst ∈ Oq ∧ (WithLp.toLp 2 z).snd ∈ S) ↔ _
    simp
  have hmpA0 : MeasurePreserving e (volume.restrict (Oq ×ˢ S))
      (volume.restrict Da) := by
    have h := hmp.restrict_preimage hDaopen.measurableSet
    rw [← Measure.volume_eq_prod] at h
    simpa [hpreA] using h
  have hprodA : μq.prod μs = volume.restrict (Oq ×ˢ S) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hmpA : MeasurePreserving e (μq.prod μs) (volume.restrict Da) := by
    rw [hprodA]
    exact hmpA0
  have hAnchorCoord : ∀ᵐ z ∂(μq.prod μs), u (e z) = c := by
    have h := hmpA.quasiMeasurePreserving.ae hAnchor
    simpa only [Function.comp_def] using h
  have hAnchorFiber : ∀ᵐ q ∂μq, ∀ᵐ p ∂μs, u (e (q, p)) = c :=
    Measure.ae_ae_of_ae_prod hAnchorCoord
  have hhu : AEStronglyMeasurable (fun z => u (e z) - c) (μq.prod μp) := by
    have ht : AEStronglyMeasurable (fun z => u (e z) - c)
        (volume.restrict (Oq ×ˢ Op)) := by
      have hc : AEStronglyMeasurable (fun _ : GKEK.Phase d => c)
          (volume.restrict D) := aestronglyMeasurable_const
      have h := hD.aestronglyMeasurable.sub hc
      simpa [Function.comp_def] using
        (hmpD.aestronglyMeasurable_comp_iff e.toHomeomorph.measurableEmbedding).mpr h
    simpa [hprod] using ht
  have hGG : AEStronglyMeasurable (fun z => G (e z)) (μq.prod μp) := by
    have ht : AEStronglyMeasurable (fun z => G (e z))
        (volume.restrict (Oq ×ˢ Op)) := by
      simpa [Function.comp_def] using
        (hmpD.aestronglyMeasurable_comp_iff e.toHomeomorph.measurableEmbedding).mpr
          hDG.aestronglyMeasurable
    simpa [hprod] using ht
  have hprodU := TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm
    (p := (2 : ℝ≥0∞)) hhu
  have hprodG := TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm
    (p := (2 : ℝ≥0∞)) hGG
  have hcompU : eLpNorm (fun z => u (e z) - c) (2 : ℝ≥0∞) (μq.prod μp) =
      eLpNorm (fun x => u x - c) (2 : ℝ≥0∞) (volume.restrict D) := by
    simpa only [Function.comp_def] using
      (eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞))
        (g := fun x : GKEK.Phase d => u x - c)
        (hD.aestronglyMeasurable.sub aestronglyMeasurable_const) hmp')
  have hcompG : eLpNorm (fun z => G (e z)) (2 : ℝ≥0∞) (μq.prod μp) =
      eLpNorm G (2 : ℝ≥0∞) (volume.restrict D) := by
    simpa only [Function.comp_def] using
      (eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞)) (g := G)
        hDG.aestronglyMeasurable hmp')
  have hfiber : ∀ᵐ q ∂μq,
      eLpNorm (fun p => u (GKEK.Phase.mk q p) - c) (2 : ℝ≥0∞) μp ≤
        ENNReal.ofReal ((volume : Measure (GKEK.Pos d)).real
          (Metric.ball (0 : GKEK.Pos d) 1) * Metric.diam Op ^ (d + 1) /
          (volume : Measure (GKEK.Pos d)).real S) *
          eLpNorm (fun p => G (GKEK.Phase.mk q p)) (2 : ℝ≥0∞) μp := by
    filter_upwards [hSlices, hAnchorFiber] with q hq hqa
    obtain ⟨w, hw, hg⟩ := hq
    have hqa' : ∀ᵐ p ∂volume.restrict S, u (GKEK.Phase.mk q p) = c := by
      simpa [μs, e, GKEK.Phase.mk] using hqa
    have hwa : ∀ᵐ p ∂volume.restrict S, TauCeti.W1p.value w p = c := by
      filter_upwards [hqa', hw.filter_mono
        (ae_mono (Measure.restrict_mono hSsub le_rfl))] with p hp hv
      rw [hv, hp]
    have hpoin := kineticCsAnchoredMomentumPoincareFiber Op S hOp hOpConvex
      hOpBounded hSOpen hSsub hSvol w c hwa
    have hv : eLpNorm (fun p => TauCeti.W1p.value w p - c) 2 μp =
        eLpNorm (fun p => u (GKEK.Phase.mk q p) - c) 2 μp := by
      exact eLpNorm_congr_ae (hw.mono fun p hp => by
        exact congrArg (fun x : ℝ => x - c) hp)
    have hg' : ‖TauCeti.W1p.gradient w‖ₑ =
        eLpNorm (fun p => G (GKEK.Phase.mk q p)) 2 μp := by
      rw [Lp.eNorm_def]
      exact eLpNorm_congr_ae hg
    rw [hv, hg'] at hpoin
    exact hpoin
  have hsecU : (fun q => eLpNorm (fun p => u (e (q, p)) - c) (2 : ℝ≥0∞) μp) =
      (fun q => eLpNorm (fun p => u (GKEK.Phase.mk q p) - c) (2 : ℝ≥0∞) μp) := by
    funext q
    apply eLpNorm_congr_ae
    filter_upwards with p
    simp [e, GKEK.Phase.mk]
  have hsecG : (fun q => eLpNorm (fun p => G (e (q, p))) (2 : ℝ≥0∞) μp) =
      (fun q => eLpNorm (fun p => G (GKEK.Phase.mk q p)) (2 : ℝ≥0∞) μp) := by
    funext q
    apply eLpNorm_congr_ae
    filter_upwards with p
    simp [e, GKEK.Phase.mk]
  have hmono : eLpNorm (fun q => eLpNorm (fun p => u (GKEK.Phase.mk q p) - c)
      (2 : ℝ≥0∞) μp) (2 : ℝ≥0∞) μq ≤
      eLpNorm (fun q => ENNReal.ofReal ((volume : Measure (GKEK.Pos d)).real
        (Metric.ball (0 : GKEK.Pos d) 1) * Metric.diam Op ^ (d + 1) /
        (volume : Measure (GKEK.Pos d)).real S) *
        eLpNorm (fun p => G (GKEK.Phase.mk q p)) (2 : ℝ≥0∞) μp)
        (2 : ℝ≥0∞) μq := by
    have hmeas : AEStronglyMeasurable
        (fun q => eLpNorm (fun p => u (GKEK.Phase.mk q p) - c) 2 μp) μq := by
      simpa [← hsecU] using
        (hhu.eLpNorm_prod_right (p := (2 : ℝ≥0∞)) (ν := μp))
    refine eLpNorm_mono_eNorm_ae (p := (2 : ℝ≥0∞)) (f := fun q =>
      eLpNorm (fun p => u (GKEK.Phase.mk q p) - c) 2 μp) (g := fun q =>
      ENNReal.ofReal ((volume : Measure (GKEK.Pos d)).real
        (Metric.ball (0 : GKEK.Pos d) 1) * Metric.diam Op ^ (d + 1) /
        (volume : Measure (GKEK.Pos d)).real S) *
        eLpNorm (fun p => G (GKEK.Phase.mk q p)) 2 μp) hmeas ?_
    filter_upwards [hfiber] with q hq
    simpa only [eNorm_eq_self] using hq
  calc
    eLpNorm (fun x => u x - c) 2 (volume.restrict D) =
        eLpNorm (fun q => eLpNorm (fun p => u (GKEK.Phase.mk q p) - c)
          2 μp) 2 μq := by
      rw [← hcompU, hprodU, hsecU]
    _ ≤ eLpNorm (fun q => ENNReal.ofReal ((volume : Measure (GKEK.Pos d)).real
          (Metric.ball (0 : GKEK.Pos d) 1) * Metric.diam Op ^ (d + 1) /
          (volume : Measure (GKEK.Pos d)).real S) *
          eLpNorm (fun p => G (GKEK.Phase.mk q p)) 2 μp) 2 μq := hmono
    _ = ENNReal.ofReal ((volume : Measure (GKEK.Pos d)).real
          (Metric.ball (0 : GKEK.Pos d) 1) * Metric.diam Op ^ (d + 1) /
          (volume : Measure (GKEK.Pos d)).real S) *
        eLpNorm G 2 (volume.restrict D) := by
      have hGmeas : AEStronglyMeasurable
          (fun q => eLpNorm (fun p => G (e (q, p))) 2 μp) μq :=
        hGG.eLpNorm_prod_right (p := (2 : ℝ≥0∞)) (ν := μp)
      have hscale : (fun q => ENNReal.ofReal ((volume : Measure (GKEK.Pos d)).real
            (Metric.ball (0 : GKEK.Pos d) 1) * Metric.diam Op ^ (d + 1) /
            (volume : Measure (GKEK.Pos d)).real S) *
            eLpNorm (fun p => G (GKEK.Phase.mk q p)) 2 μp) =
          (fun q => ENNReal.ofReal ((volume : Measure (GKEK.Pos d)).real
            (Metric.ball (0 : GKEK.Pos d) 1) * Metric.diam Op ^ (d + 1) /
            (volume : Measure (GKEK.Pos d)).real S) *
            eLpNorm (fun p => G (e (q, p)) ) 2 μp) := by
        funext q
        exact congrArg (fun y : ℝ≥0∞ => ENNReal.ofReal ((volume : Measure (GKEK.Pos d)).real
          (Metric.ball (0 : GKEK.Pos d) 1) * Metric.diam Op ^ (d + 1) /
          (volume : Measure (GKEK.Pos d)).real S) * y) (congrFun hsecG q).symm
      rw [hscale, eLpNorm_const_mul_ennreal hGmeas, ← hprodG, ← hcompG]

private theorem kineticCsAnchoredMomentumPoincareLpNormToSqrt {α E : Type*}
    [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {f : α → E} (hf : MemLp f (2 : ℝ≥0∞) μ) :
    (eLpNorm f (2 : ℝ≥0∞) μ).toReal =
      Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have hnonneg : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall fun x => sq_nonneg ‖f x‖)
  have hform : eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ)) := by
    rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top]
    congr 1
    norm_num [Real.sqrt_eq_rpow]
  rw [hform, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

private theorem kineticCsAnchoredMomentumPoincareSqrtOfSlices {d : ℕ}
    (Oq Op S : Set (GKEK.Pos d)) (hOq : IsOpen Oq)
    (hOqBounded : Bornology.IsBounded Oq) (hOp : IsOpen Op)
    (hOpConvex : Convex ℝ Op) (hOpBounded : Bornology.IsBounded Op)
    (hSOpen : IsOpen S) (hSsub : S ⊆ Op) (hSvol : 0 < volume S)
    (u : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d) (c : ℝ)
    (hD : MemLp u (2 : ℝ≥0∞)
      (volume.restrict {x | x.q ∈ Oq ∧ x.p ∈ Op}))
    (hDG : MemLp G (2 : ℝ≥0∞)
      (volume.restrict {x | x.q ∈ Oq ∧ x.p ∈ Op}))
    (hSlices : ∀ᵐ q ∂volume.restrict Oq,
      ∃ w : TauCeti.W1p volume ⟨Op, hOp⟩ (2 : ℝ≥0∞),
        TauCeti.W1p.value w =ᵐ[volume.restrict Op]
          (fun p => u (GKEK.Phase.mk q p)) ∧
        TauCeti.W1p.gradient w =ᵐ[volume.restrict Op]
          (fun p => G (GKEK.Phase.mk q p)))
    (hAnchor : ∀ᵐ x ∂volume.restrict {x | x.q ∈ Oq ∧ x.p ∈ S}, u x = c) :
    Real.sqrt (∫ x in {x | x.q ∈ Oq ∧ x.p ∈ Op}, |u x - c| ^ 2 ∂volume) ≤
      ((volume : Measure (GKEK.Pos d)).real (Metric.ball 0 1) *
        Metric.diam Op ^ (d + 1) / (volume : Measure (GKEK.Pos d)).real S) *
      Real.sqrt (∫ x in {x | x.q ∈ Oq ∧ x.p ∈ Op}, ‖G x‖ ^ 2 ∂volume) := by
  let D : Set (GKEK.Phase d) := {x | x.q ∈ Oq ∧ x.p ∈ Op}
  let K : ℝ := (volume : Measure (GKEK.Pos d)).real (Metric.ball (0 : GKEK.Pos d) 1) *
    Metric.diam Op ^ (d + 1) / (volume : Measure (GKEK.Pos d)).real S
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  let e : (GKEK.Pos d × GKEK.Pos d) ≃L[ℝ] GKEK.Phase d :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm
  have heq : e ⁻¹' D = Oq ×ˢ Op := by
    ext z
    change ((WithLp.toLp 2 z).fst ∈ Oq ∧ (WithLp.toLp 2 z).snd ∈ Op) ↔ _
    simp
  have hDimage : D = e '' (Oq ×ˢ Op) := by
    ext x
    constructor
    · intro hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      have hx' : e.symm x ∈ e ⁻¹' D := by simpa using hx
      simpa [heq] using hx'
    · rintro ⟨z, hz, rfl⟩
      have hz' : z ∈ e ⁻¹' D := by simpa [heq] using hz
      exact hz'
  have hDbounded : Bornology.IsBounded D := by
    apply (hOqBounded.isCompact_closure.prod hOpBounded.isCompact_closure |>.image e.continuous)
      |>.isBounded.subset ?_
    intro x hx
    rw [hDimage] at hx
    rcases hx with ⟨z, hz, rfl⟩
    exact ⟨z, ⟨subset_closure hz.1, subset_closure hz.2⟩, rfl⟩
  have hDfinite : volume D ≠ (∞ : ℝ≥0∞) :=
    ((measure_mono subset_closure).trans_lt hDbounded.isCompact_closure.measure_lt_top).ne
  letI instDiffusiveAnchoredMomentumPoincareFiniteProductRestriction :
      IsFiniteMeasure (volume.restrict D) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact hDfinite.lt_top
  have hu' : MemLp (fun x => u x - c) (2 : ℝ≥0∞) (volume.restrict D) := by
    exact hD.sub (memLp_const c)
  have hLp := kineticCsAnchoredMomentumPoincareOfSlices Oq Op S hOq hOp
    hOpConvex hOpBounded hSOpen hSsub hSvol u G c hD hDG hSlices hAnchor
  have hRhsfinite : ENNReal.ofReal K * eLpNorm G (2 : ℝ≥0∞) (volume.restrict D) <
      (∞ : ℝ≥0∞) := by
    exact ENNReal.mul_lt_top (ENNReal.ofReal_lt_top) (MemLp.eLpNorm_lt_top hDG)
  have hreal := ENNReal.toReal_mono hRhsfinite.ne hLp
  have hreal' : (eLpNorm (fun x => u x - c) (2 : ℝ≥0∞)
      (volume.restrict D)).toReal ≤ K *
      (eLpNorm G (2 : ℝ≥0∞) (volume.restrict D)).toReal := by
    simpa [K, ENNReal.toReal_mul, ENNReal.toReal_ofReal hK] using hreal
  have hleft := kineticCsAnchoredMomentumPoincareLpNormToSqrt hu'
  have hright := kineticCsAnchoredMomentumPoincareLpNormToSqrt hDG
  have htarget : Real.sqrt (∫ x, ‖u x - c‖ ^ 2 ∂volume.restrict D) ≤
      K * Real.sqrt (∫ x, ‖G x‖ ^ 2 ∂volume.restrict D) := by
    calc
      _ = (eLpNorm (fun x => u x - c) 2 (volume.restrict D)).toReal := hleft.symm
      _ ≤ K * (eLpNorm G 2 (volume.restrict D)).toReal := hreal'
      _ = _ := by rw [hright]
  simpa [D, K, Real.norm_eq_abs, sq_abs] using htarget

private theorem kineticCsPhaseTensorTest {d : ℕ}
    (Oq Op : Set (GKEK.Pos d)) (hOq : IsOpen Oq) (hOp : IsOpen Op)
    (α : 𝓓(⟨Oq, hOq⟩, ℝ)) (β : 𝓓(⟨Op, hOp⟩, ℝ)) (i : Fin d) :
    ∃ φ : GKEK.Phase d → ℝ,
      GKEK.IsPhaseTest φ ∧
      tsupport φ ⊆ {x | x.q ∈ Oq ∧ x.p ∈ Op} ∧
      (∀ q p, φ (GKEK.Phase.mk q p) = α q * β p) ∧
      ∀ q p, GKEK.phaseMomentumPartial φ i (GKEK.Phase.mk q p) =
        α q * lineDeriv ℝ (β : GKEK.Pos d → ℝ) p (EuclideanSpace.single i 1) := by
  let e : (GKEK.Pos d × GKEK.Pos d) ≃L[ℝ] GKEK.Phase d :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm
  let f : GKEK.Pos d × GKEK.Pos d → ℝ := fun z => α z.1 * β z.2
  let φ : GKEK.Phase d → ℝ := f ∘ e.symm
  let K : Set (GKEK.Pos d × GKEK.Pos d) := tsupport α ×ˢ tsupport β
  have hK : IsCompact K := α.hasCompactSupport.prod β.hasCompactSupport
  have hsupport : Function.support f ⊆ K := by
    rintro ⟨q, p⟩ hqp
    change f (q, p) ≠ 0 at hqp
    have hmul : α q * β p ≠ 0 := by simpa [f] using hqp
    refine ⟨?_, ?_⟩
    · apply subset_tsupport α
      change α q ≠ 0
      intro hq
      exact hmul (by rw [hq]; simp)
    · apply subset_tsupport β
      change β p ≠ 0
      intro hp
      exact hmul (by rw [hp]; simp)
  have hf : ContDiff ℝ ∞ f := by
    dsimp [f]
    exact (α.contDiff.comp contDiff_fst).mul (β.contDiff.comp contDiff_snd)
  have hfc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact hK hsupport
  have hφ : ContDiff ℝ ∞ φ := by
    exact hf.comp e.symm.contDiff
  have hφc : HasCompactSupport φ := hfc.comp_homeomorph e.symm.toHomeomorph
  have hφsupport : tsupport φ ⊆ e '' K := by
    have hs : Function.support φ ⊆ e '' K := by
      rintro x hx
      have hfx : f (e.symm x) ≠ 0 := by simpa [φ] using hx
      refine ⟨e.symm x, hsupport hfx, ?_⟩
      simp
    change closure (Function.support φ) ⊆ e '' K
    exact closure_minimal hs ((hK.image e.continuous).isClosed)
  have hpre : e ⁻¹' {x | x.q ∈ Oq ∧ x.p ∈ Op} = Oq ×ˢ Op := by
    ext z
    change (GKEK.Phase.q (WithLp.toLp 2 z) ∈ Oq ∧
      GKEK.Phase.p (WithLp.toLp 2 z) ∈ Op) ↔ _
    simp [GKEK.Phase.q, GKEK.Phase.p]
  have hImage : e '' (Oq ×ˢ Op) = {x | x.q ∈ Oq ∧ x.p ∈ Op} := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      change z ∈ e ⁻¹' {x | x.q ∈ Oq ∧ x.p ∈ Op}
      rw [hpre]
      exact hz
    · intro hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      change e.symm x ∈ e ⁻¹' {x | x.q ∈ Oq ∧ x.p ∈ Op}
      rw [hpre]
      exact hx
  have hsub : e '' K ⊆ {x | x.q ∈ Oq ∧ x.p ∈ Op} := by
    rw [← hImage]
    exact Set.image_mono (Set.prod_mono α.tsupport_subset β.tsupport_subset)
  refine ⟨φ, ?_, hφsupport.trans hsub, ?_, ?_⟩
  · exact ⟨hφ, hφc⟩
  · intro q p
    simp [φ, f, e, GKEK.Phase.mk]
  · intro q p
    let v := EuclideanSpace.single i (1 : ℝ)
    let g : GKEK.Pos d → ℝ := fun p' => α q * β p'
    have hg : (fun p' => φ (GKEK.Phase.mk q p')) = g := by
      funext p'
      simp [φ, f, e, g, GKEK.Phase.mk]
    rw [GKEK.phaseMomentumPartial]
    change fderiv ℝ (fun p' => φ (GKEK.Phase.mk q p')) p v = _
    rw [hg]
    have hβdiff : DifferentiableAt ℝ β p :=
      (β.contDiff.differentiable (by norm_num)).differentiableAt
    rw [fderiv_const_mul hβdiff (α q)]
    rw [hβdiff.lineDeriv_eq_fderiv]
    simp [v, smul_eq_mul]

private theorem kineticCsMemLpMomentumSlices {d : ℕ}
    (Oq Op : Set (GKEK.Pos d)) (hOq : IsOpen Oq) (hOp : IsOpen Op)
    (u : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (hu : MemLp u (2 : ℝ≥0∞)
      (volume.restrict {x | x.q ∈ Oq ∧ x.p ∈ Op}))
    (hG : MemLp G (2 : ℝ≥0∞)
      (volume.restrict {x | x.q ∈ Oq ∧ x.p ∈ Op})) :
    ∀ᵐ q ∂volume.restrict Oq,
      MemLp (fun p => u (GKEK.Phase.mk q p)) (2 : ℝ≥0∞) (volume.restrict Op) ∧
      MemLp (fun p => G (GKEK.Phase.mk q p)) (2 : ℝ≥0∞) (volume.restrict Op) := by
  let e : (GKEK.Pos d × GKEK.Pos d) ≃L[ℝ] GKEK.Phase d :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm
  let D : Set (GKEK.Phase d) := {x | x.q ∈ Oq ∧ x.p ∈ Op}
  let μq : Measure (GKEK.Pos d) := volume.restrict Oq
  let μp : Measure (GKEK.Pos d) := volume.restrict Op
  let μprod : Measure (GKEK.Pos d × GKEK.Pos d) := μq.prod μp
  have hpre : e ⁻¹' D = Oq ×ˢ Op := by
    ext z
    change (GKEK.Phase.q (WithLp.toLp 2 z) ∈ Oq ∧
      GKEK.Phase.p (WithLp.toLp 2 z) ∈ Op) ↔ _
    simp [GKEK.Phase.q, GKEK.Phase.p]
  have hDopen : IsOpen D := by
    change IsOpen ((fun x : GKEK.Phase d => x.q) ⁻¹' Oq ∩
      (fun x : GKEK.Phase d => x.p) ⁻¹' Op)
    exact (hOq.preimage (WithLp.continuous_fst 2 _ _)).inter
      (hOp.preimage (WithLp.continuous_snd 2 _ _))
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    WithLp.volume_preserving_toLp (GKEK.Pos d) (GKEK.Pos d)
  have hmpD : MeasurePreserving e (volume.restrict (Oq ×ˢ Op))
      (volume.restrict D) := by
    have h := hmp.restrict_preimage hDopen.measurableSet
    rw [← Measure.volume_eq_prod] at h
    simpa [hpre] using h
  have hmeasure : μprod = volume.restrict (Oq ×ˢ Op) := by
    simp only [μprod, μq, μp, Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hmp' : MeasurePreserving e μprod (volume.restrict D) := by
    rw [hmeasure]
    exact hmpD
  have huProd : MemLp (fun z => u (e z)) (2 : ℝ≥0∞) μprod :=
    hu.comp_measurePreserving hmp'
  have hGProd : MemLp (fun z => G (e z)) (2 : ℝ≥0∞) μprod :=
    hG.comp_measurePreserving hmp'
  have huSecAesm : ∀ᵐ q ∂μq, AEStronglyMeasurable (fun p => u (e (q, p))) μp :=
    huProd.aestronglyMeasurable.prodMk_left
  have hGSecAesm : ∀ᵐ q ∂μq, AEStronglyMeasurable (fun p => G (e (q, p))) μp :=
    hGProd.aestronglyMeasurable.prodMk_left
  have huSq : Integrable (fun z => ‖u (e z)‖ ^ 2) μprod :=
    (memLp_two_iff_integrable_sq_norm huProd.aestronglyMeasurable).mp huProd
  have hGSq : Integrable (fun z => ‖G (e z)‖ ^ 2) μprod :=
    (memLp_two_iff_integrable_sq_norm hGProd.aestronglyMeasurable).mp hGProd
  have huSecSq := huSq.prod_right_ae
  have hGSecSq := hGSq.prod_right_ae
  filter_upwards [huSecAesm, hGSecAesm, huSecSq, hGSecSq] with q huAesm hGAesm huSqq hGSqq
  constructor
  · exact (memLp_two_iff_integrable_sq_norm huAesm).2 huSqq
  · exact (memLp_two_iff_integrable_sq_norm hGAesm).2 hGSqq

private theorem kineticCsTestFunctionNormBound {d : ℕ} {O : Opens (GKEK.Pos d)}
    (φ : 𝓓(O, ℝ)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖φ x‖ ≤ C := by
  obtain ⟨C, hC⟩ := BoundedContinuousMapClass.map_bounded φ
  have hC0 : 0 ≤ C := by simpa using hC 0 0
  refine ⟨C + ‖φ 0‖, add_nonneg hC0 (norm_nonneg _), fun x => ?_⟩
  calc
    ‖φ x‖ = ‖(φ x - φ 0) + φ 0‖ := by congr 1; ring
    _ ≤ ‖φ x - φ 0‖ + ‖φ 0‖ := norm_add_le _ _
    _ = dist (φ x) (φ 0) + ‖φ 0‖ := by rw [dist_eq_norm]
    _ ≤ C + ‖φ 0‖ := add_le_add (hC x 0) le_rfl

private theorem kineticCsWeakMomentumSlicePairing {d : ℕ}
    (Oq Op : Set (GKEK.Pos d)) (hOq : IsOpen Oq) (hOp : IsOpen Op)
    (hOqBounded : Bornology.IsBounded Oq) (hOpBounded : Bornology.IsBounded Op)
    (u : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (hu : MemLp u (2 : ℝ≥0∞)
      (volume.restrict {x | x.q ∈ Oq ∧ x.p ∈ Op}))
    (hG : MemLp G (2 : ℝ≥0∞)
      (volume.restrict {x | x.q ∈ Oq ∧ x.p ∈ Op}))
    (hWeak : GKEK.HasWeakMomentumGradientOn
      {x | x.q ∈ Oq ∧ x.p ∈ Op} u G)
    (i : Fin d) (β : 𝓓(⟨Op, hOp⟩, ℝ)) :
    ∀ᵐ q ∂volume.restrict Oq,
      ∫ p, lineDeriv ℝ (β : GKEK.Pos d → ℝ) p (EuclideanSpace.single i 1) *
        u (GKEK.Phase.mk q p) ∂(volume.restrict Op) =
      -∫ p, (β : GKEK.Pos d → ℝ) p * G (GKEK.Phase.mk q p) i
        ∂(volume.restrict Op) := by
  classical
  let e : (GKEK.Pos d × GKEK.Pos d) ≃L[ℝ] GKEK.Phase d :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm
  let D : Set (GKEK.Phase d) := {x | x.q ∈ Oq ∧ x.p ∈ Op}
  let μq : Measure (GKEK.Pos d) := volume.restrict Oq
  let μp : Measure (GKEK.Pos d) := volume.restrict Op
  let μprod : Measure (GKEK.Pos d × GKEK.Pos d) := μq.prod μp
  rcases hWeak with ⟨_, _, _, _, hWeakIBP⟩
  letI instKineticCsSliceFiniteQ : IsFiniteMeasure μq := by
    apply (isFiniteMeasure_restrict).2
    exact hOqBounded.measure_lt_top.ne
  letI instKineticCsSliceFiniteP : IsFiniteMeasure μp := by
    apply (isFiniteMeasure_restrict).2
    exact hOpBounded.measure_lt_top.ne
  letI instKineticCsSliceFiniteProd : IsFiniteMeasure μprod := inferInstance
  have hpre : e ⁻¹' D = Oq ×ˢ Op := by
    ext z
    change (GKEK.Phase.q (WithLp.toLp 2 z) ∈ Oq ∧
      GKEK.Phase.p (WithLp.toLp 2 z) ∈ Op) ↔ _
    simp [GKEK.Phase.q, GKEK.Phase.p]
  have hDopen : IsOpen D := by
    change IsOpen ((fun x : GKEK.Phase d => x.q) ⁻¹' Oq ∩
      (fun x : GKEK.Phase d => x.p) ⁻¹' Op)
    exact (hOq.preimage (WithLp.continuous_fst 2 _ _)).inter
      (hOp.preimage (WithLp.continuous_snd 2 _ _))
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    WithLp.volume_preserving_toLp (GKEK.Pos d) (GKEK.Pos d)
  have hmpD : MeasurePreserving e (volume.restrict (Oq ×ˢ Op))
      (volume.restrict D) := by
    have h := hmp.restrict_preimage hDopen.measurableSet
    rw [← Measure.volume_eq_prod] at h
    simpa [hpre] using h
  have hmeasure : μprod = volume.restrict (Oq ×ˢ Op) := by
    simp only [μprod, μq, μp, Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hmp' : MeasurePreserving e μprod (volume.restrict D) := by
    rw [hmeasure]
    exact hmpD
  have huProd : MemLp (fun z => u (e z)) (2 : ℝ≥0∞) μprod :=
    hu.comp_measurePreserving hmp'
  have hGProd : MemLp (fun z => G (e z)) (2 : ℝ≥0∞) μprod :=
    hG.comp_measurePreserving hmp'
  have huL1 : Integrable (fun z => u (e z)) μprod :=
    memLp_one_iff_integrable.mp (huProd.mono_exponent (by norm_num))
  let eᵢ : GKEK.Pos d := EuclideanSpace.single i 1
  let gj : GKEK.Phase d → ℝ := fun x => inner ℝ eᵢ (G x)
  have hgjAesm : AEStronglyMeasurable (fun z => gj (e z)) μprod := by
    exact (innerSL ℝ eᵢ).continuous.comp_aestronglyMeasurable
      hGProd.aestronglyMeasurable
  have hgjBound : ∀ᵐ z ∂μprod, ‖gj (e z)‖ ≤ ‖G (e z)‖ := by
    filter_upwards with z
    calc
      ‖gj (e z)‖ = ‖inner ℝ eᵢ (G (e z))‖ := rfl
      _ ≤ ‖eᵢ‖ * ‖G (e z)‖ := norm_inner_le_norm eᵢ (G (e z))
      _ = ‖G (e z)‖ := by simp [eᵢ]
  have hgjProd : MemLp (fun z => gj (e z)) (2 : ℝ≥0∞) μprod :=
    hGProd.mono hgjAesm hgjBound
  have hgjL1 : Integrable (fun z => gj (e z)) μprod :=
    memLp_one_iff_integrable.mp (hgjProd.mono_exponent (by norm_num))
  let βD : 𝓓(⟨Op, hOp⟩, ℝ) := LineDeriv.lineDerivOp eᵢ β
  obtain ⟨CβD, hCβD0, hCβD⟩ := kineticCsTestFunctionNormBound βD
  obtain ⟨Cβ, hCβ0, hCβ⟩ := kineticCsTestFunctionNormBound β
  have hβDMeas : AEStronglyMeasurable
      (fun z : GKEK.Pos d × GKEK.Pos d => βD z.2) μprod :=
    ((TestFunction.continuous βD).comp continuous_snd).aestronglyMeasurable
  have hβMeas : AEStronglyMeasurable
      (fun z : GKEK.Pos d × GKEK.Pos d => β z.2) μprod :=
    ((TestFunction.continuous β).comp continuous_snd).aestronglyMeasurable
  have hβDBound : ∀ᵐ z ∂μprod, ‖βD z.2‖ ≤ CβD :=
    Filter.Eventually.of_forall fun z => hCβD z.2
  have hβBound : ∀ᵐ z ∂μprod, ‖β z.2‖ ≤ Cβ :=
    Filter.Eventually.of_forall fun z => hCβ z.2
  have hDU : Integrable (fun z : GKEK.Pos d × GKEK.Pos d => βD z.2 * u (e z)) μprod :=
    huL1.bdd_mul hβDMeas hβDBound
  have hβG : Integrable (fun z : GKEK.Pos d × GKEK.Pos d => β z.2 * gj (e z)) μprod :=
    hgjL1.bdd_mul hβMeas hβBound
  let f₁ : GKEK.Pos d → ℝ := fun q => ∫ p, βD p * u (e (q, p)) ∂μp
  let f₂ : GKEK.Pos d → ℝ := fun q => ∫ p, β p * gj (e (q, p)) ∂μp
  let f : GKEK.Pos d → ℝ := f₁ + f₂
  have hf₁ : Integrable f₁ μq := hDU.integral_prod_left
  have hf₂ : Integrable f₂ μq := hβG.integral_prod_left
  have hf : Integrable f μq := hf₁.add hf₂
  have hfLoc : LocallyIntegrableOn f Oq volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict hf.locallyIntegrable
  have hzero : ∀ᵐ q ∂volume, q ∈ Oq → f q = 0 :=
    hOq.ae_eq_zero_of_integral_contDiff_smul_eq_zero hfLoc fun a ha hac has => by
      let α : 𝓓(⟨Oq, hOq⟩, ℝ) := ⟨a, ha, hac, has⟩
      obtain ⟨φ, hφ, hφsupport, hφval, hφderiv⟩ :=
        kineticCsPhaseTensorTest Oq Op hOq hOp α β i
      have hleftChange :
          ∫ z, α z.1 * βD z.2 * u (e z) ∂μprod =
            ∫ x in D, u x * GKEK.phaseMomentumPartial φ i x ∂volume := by
        calc
          ∫ z, α z.1 * βD z.2 * u (e z) ∂μprod =
              ∫ z, u (e z) * GKEK.phaseMomentumPartial φ i (e z) ∂μprod := by
                apply integral_congr_ae
                filter_upwards with z
                have hcoord : e z = GKEK.Phase.mk z.1 z.2 := by
                  apply WithLp.ofLp_injective
                  simp [e, GKEK.Phase.mk]
                rw [hcoord, hφderiv]
                change α z.1 * βD z.2 * u (e z) =
                  u (e z) * (α z.1 * lineDeriv ℝ (β : GKEK.Pos d → ℝ)
                    z.2 (EuclideanSpace.single i 1))
                have hβDval : βD z.2 =
                    lineDeriv ℝ (β : GKEK.Pos d → ℝ) z.2 eᵢ := by
                  simp [βD, lineDerivOp_apply]
                rw [hβDval]
                ring
          _ = ∫ x in D, u x * GKEK.phaseMomentumPartial φ i x ∂volume := by
              simpa only [Function.comp_apply] using
                (hmp'.integral_comp e.toHomeomorph.measurableEmbedding
                  (fun x => u x * GKEK.phaseMomentumPartial φ i x))
      have hrightChange :
          ∫ z, α z.1 * β z.2 * gj (e z) ∂μprod =
            ∫ x in D, G x i * φ x ∂volume := by
        calc
          ∫ z, α z.1 * β z.2 * gj (e z) ∂μprod =
              ∫ z, G (e z) i * φ (e z) ∂μprod := by
                apply integral_congr_ae
                filter_upwards with z
                have hcoord : e z = GKEK.Phase.mk z.1 z.2 := by
                  apply WithLp.ofLp_injective
                  simp [e, GKEK.Phase.mk]
                rw [hcoord]
                change α z.1 * β z.2 * inner ℝ eᵢ (G (GKEK.Phase.mk z.1 z.2)) =
                  (G (GKEK.Phase.mk z.1 z.2)) i * φ (GKEK.Phase.mk z.1 z.2)
                simp [eᵢ, EuclideanSpace.inner_single_left, hφval]
                ring_nf
          _ = ∫ x in D, G x i * φ x ∂volume :=
              by
                simpa only [Function.comp_apply] using
                  (hmp'.integral_comp e.toHomeomorph.measurableEmbedding
                    (fun x => G x i * φ x))
      have hweak := hWeakIBP φ hφ hφsupport i
      have hweakProd :
          ∫ z, α z.1 * βD z.2 * u (e z) ∂μprod =
            -∫ z, α z.1 * β z.2 * gj (e z) ∂μprod := by
        calc
          ∫ z, α z.1 * βD z.2 * u (e z) ∂μprod =
              ∫ x in D, u x * GKEK.phaseMomentumPartial φ i x ∂volume := hleftChange
          _ = -∫ x in D, G x i * φ x ∂volume := by simpa [smul_eq_mul] using hweak
          _ = -∫ z, α z.1 * β z.2 * gj (e z) ∂μprod := by
              rw [← hrightChange]
      obtain ⟨Cα, _, hCα⟩ := kineticCsTestFunctionNormBound α
      have hleftProd :
          ∫ z, α z.1 * (βD z.2 * u (e z)) ∂μprod = ∫ q, α q * f₁ q ∂μq := by
        have hA : Integrable (fun z => α z.1 * (βD z.2 * u (e z))) (μq.prod μp) :=
          hDU.bdd_mul ((TestFunction.continuous α).comp continuous_fst).aestronglyMeasurable
            (Filter.Eventually.of_forall fun z => hCα z.1)
        rw [show μprod = μq.prod μp by rfl, MeasureTheory.integral_prod _ hA]
        simp [f₁, μp, integral_const_mul]
      have hrightProd :
          ∫ z, α z.1 * (β z.2 * gj (e z)) ∂μprod = ∫ q, α q * f₂ q ∂μq := by
        have hA : Integrable (fun z => α z.1 * (β z.2 * gj (e z))) (μq.prod μp) :=
          hβG.bdd_mul ((TestFunction.continuous α).comp continuous_fst).aestronglyMeasurable
            (Filter.Eventually.of_forall fun z => hCα z.1)
        rw [show μprod = μq.prod μp by rfl, MeasureTheory.integral_prod _ hA]
        simp [f₂, μp, integral_const_mul]
      have houter : ∫ q, α q * f₁ q ∂μq = -∫ q, α q * f₂ q ∂μq := by
        calc
          ∫ q, α q * f₁ q ∂μq =
              ∫ z, α z.1 * (βD z.2 * u (e z)) ∂μprod := hleftProd.symm
          _ = -∫ z, α z.1 * β z.2 * gj (e z) ∂μprod := by
              have hleftAssoc :
                  ∫ z, α z.1 * (βD z.2 * u (e z)) ∂μprod =
                    ∫ z, α z.1 * βD z.2 * u (e z) ∂μprod := by
                apply integral_congr_ae
                filter_upwards with z
                ring
              calc
                ∫ z, α z.1 * (βD z.2 * u (e z)) ∂μprod =
                    ∫ z, α z.1 * βD z.2 * u (e z) ∂μprod := hleftAssoc
                _ = -∫ z, α z.1 * β z.2 * gj (e z) ∂μprod := hweakProd
          _ = -∫ z, α z.1 * (β z.2 * gj (e z)) ∂μprod := by
              congr 1
              apply integral_congr_ae
              filter_upwards with z
              ring
          _ = -∫ q, α q * f₂ q ∂μq := by rw [hrightProd]
      have hαMeas : AEStronglyMeasurable (fun q => α q) μq :=
        α.continuous.aestronglyMeasurable
      have hαBound : ∀ᵐ q ∂μq, ‖α q‖ ≤ Cα :=
        Filter.Eventually.of_forall hCα
      have hαF₁ : Integrable (fun q => α q * f₁ q) μq := hf₁.bdd_mul hαMeas hαBound
      have hαF₂ : Integrable (fun q => α q * f₂ q) μq := hf₂.bdd_mul hαMeas hαBound
      have hFzero : ∫ q, α q * f q ∂μq = 0 := by
        rw [show (fun q => α q * f q) = fun q => α q * f₁ q + α q * f₂ q by
          funext q; simp [f]; ring, integral_add hαF₁ hαF₂, houter]
        ring
      have hαZero : ∀ q ∉ Oq, α q * f q = 0 := by
        intro q hq
        have hq' : q ∉ tsupport a := fun hts => hq (has hts)
        have haq : a q = 0 := by
          by_contra hne
          exact hq' ((subset_tsupport a) hne)
        simp [α, haq]
      calc
        ∫ q, α q • f q ∂volume = ∫ q in Oq, α q • f q ∂volume :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero
            (by simpa only [smul_eq_mul] using hαZero)).symm
        _ = ∫ q, α q * f q ∂μq := rfl
        _ = 0 := hFzero
  have hzeroμ : ∀ᵐ q ∂μq, f q = 0 :=
    (ae_restrict_iff' hOq.measurableSet).2 hzero
  filter_upwards [hzeroμ] with q hq
  have hsum : f₁ q + f₂ q = 0 := by simpa [f] using hq
  have hpair : f₁ q = -f₂ q := by linarith
  simpa [f₁, f₂, gj, e, eᵢ, μp, βD, lineDerivOp_apply,
    GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
    EuclideanSpace.inner_single_left] using hpair

set_option maxHeartbeats 400000 in
-- The countable slice argument crosses nested `Lp` extensionality and separability instances.
private theorem kineticCsWeakMomentumSlices {d : ℕ}
    (Oq Op : Set (GKEK.Pos d)) (hOq : IsOpen Oq) (hOp : IsOpen Op)
    (hOqBounded : Bornology.IsBounded Oq) (hOpBounded : Bornology.IsBounded Op)
    (u : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (hWeak : GKEK.HasWeakMomentumGradientOn
      {x | x.q ∈ Oq ∧ x.p ∈ Op} u G)
    (hu : MemLp u (2 : ℝ≥0∞)
      (volume.restrict {x | x.q ∈ Oq ∧ x.p ∈ Op}))
    (hG : MemLp G (2 : ℝ≥0∞)
      (volume.restrict {x | x.q ∈ Oq ∧ x.p ∈ Op})) :
    ∀ᵐ q ∂volume.restrict Oq,
      ∃ w : TauCeti.W1p volume ⟨Op, hOp⟩ (2 : ℝ≥0∞),
        TauCeti.W1p.value w =ᵐ[volume.restrict Op]
          (fun p => u (GKEK.Phase.mk q p)) ∧
        TauCeti.W1p.gradient w =ᵐ[volume.restrict Op]
          (fun p => G (GKEK.Phase.mk q p)) := by
  classical
  let Ω : Opens (GKEK.Pos d) := ⟨Op, hOp⟩
  let μq : Measure (GKEK.Pos d) := volume.restrict Oq
  let μp : Measure (GKEK.Pos d) := volume.restrict Op
  letI instDiffusiveSliceFiniteP : IsFiniteMeasure μp := by
    apply (isFiniteMeasure_restrict).2
    exact hOpBounded.measure_lt_top.ne
  have hmemSlices := kineticCsMemLpMomentumSlices Oq Op hOq hOp u G hu hG
  letI instDiffusiveSliceMeasureSeparable : IsSeparable μp := by infer_instance
  letI instDiffusiveSliceFactOne : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI instDiffusiveSliceFactTop : Fact ((2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞)) := ⟨by norm_num⟩
  let J := TauCeti.W1p volume Ω (2 : ℝ≥0∞)
  letI instDiffusiveSliceJetSecondCountable : SecondCountableTopology J := by infer_instance
  let testJet (β : 𝓓(Ω, ℝ)) : J := TauCeti.W1p.ofTestFunctionₗ volume Ω 2 β
  let R : Set J := Set.range testJet
  letI instDiffusiveSliceTestRangeSeparable : SeparableSpace R := by infer_instance
  obtain ⟨s, hsCountable, hsSubset, hsRangeClosure⟩ :=
    TopologicalSpace.exists_countable_dense_subset R
  letI instDiffusiveSliceTestCountable : Countable s := hsCountable.to_subtype
  let betaOf (w : s) : 𝓓(Ω, ℝ) :=
    Classical.choose (Set.mem_range.mp (hsSubset w.property))
  have hbetaOf (w : s) : testJet (betaOf w) = w.1 :=
    Classical.choose_spec (Set.mem_range.mp (hsSubset w.property))
  have hpairTests : ∀ᵐ q ∂μq, ∀ j : s × Fin d,
      (∫ p, lineDeriv ℝ (betaOf j.1 : GKEK.Pos d → ℝ) p
          (EuclideanSpace.single j.2 1) * u (GKEK.Phase.mk q p) ∂μp) =
        -∫ p, (betaOf j.1 : GKEK.Pos d → ℝ) p * G (GKEK.Phase.mk q p) j.2 ∂μp := by
    apply eventually_countable_forall.2
    intro j
    exact kineticCsWeakMomentumSlicePairing Oq Op hOq hOp hOqBounded hOpBounded
      u G hu hG hWeak j.2 (betaOf j.1)
  filter_upwards [hmemSlices, hpairTests] with q hmemQ hpairQ
  let uq : GKEK.Pos d → ℝ := fun p => u (GKEK.Phase.mk q p)
  let Gq : GKEK.Pos d → GKEK.Pos d := fun p => G (GKEK.Phase.mk q p)
  have hmemU : MemLp uq (2 : ℝ≥0∞) μp := by
    simpa [uq, μp, GKEK.Phase.mk] using hmemQ.1
  have hmemG : MemLp Gq (2 : ℝ≥0∞) μp := by
    simpa [Gq, μp, GKEK.Phase.mk] using hmemQ.2
  have hUintegrable : Integrable uq μp :=
    memLp_one_iff_integrable.mp (hmemU.mono_exponent (by norm_num))
  have hUloc : LocallyIntegrableOn uq Op volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict hUintegrable.locallyIntegrable
  let ei (i : Fin d) : GKEK.Pos d := EuclideanSpace.single i 1
  let gi (i : Fin d) : GKEK.Pos d → ℝ := fun p => inner ℝ (ei i) (Gq p)
  have hmemGi (i : Fin d) : MemLp (gi i) (2 : ℝ≥0∞) μp := by
    exact (innerSL ℝ (ei i)).comp_memLp' hmemG
  have hGiintegrable (i : Fin d) : Integrable (gi i) μp :=
    memLp_one_iff_integrable.mp ((hmemGi i).mono_exponent (by norm_num))
  have hGiloc (i : Fin d) : LocallyIntegrableOn (gi i) Op volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hGiintegrable i).locallyIntegrable
  have hpairEvery (i : Fin d) (β : 𝓓(Ω, ℝ)) :
      ∫ p, lineDeriv ℝ (β : GKEK.Pos d → ℝ) p (ei i) * uq p ∂μp =
        -∫ p, β p * gi i p ∂μp := by
    let eLp : GKEK.Pos d →L[ℝ] ℝ := innerSL ℝ (ei i)
    let eLpLp : Lp (GKEK.Pos d) 2 μp →L[ℝ] Lp ℝ 2 μp :=
      eLp.compLpL 2 μp
    let proj : Lp (GKEK.Pos d) 2 μp →L[ℝ] Lp ℝ 2 μp := eLpLp
    let ub : Lp ℝ 2 μp := hmemU.toLp uq
    let gb : Lp ℝ 2 μp := (hmemGi i).toLp (gi i)
    let T : J →L[ℝ] ℝ :=
      (innerSL ℝ ub).comp (proj.comp TauCeti.W1p.gradientL) +
        (innerSL ℝ gb).comp TauCeti.W1p.valueL
    have hTtest (β : 𝓓(Ω, ℝ)) :
        T (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 β) =
        (∫ p, lineDeriv ℝ (β : GKEK.Pos d → ℝ) p (ei i) * uq p ∂μp) +
          ∫ p, β p * gi i p ∂μp := by
      let wβ : TauCeti.W1p volume Ω (2 : ℝ≥0∞) :=
        TauCeti.W1p.ofTestFunctionₗ volume Ω 2 β
      let βD : 𝓓(Ω, ℝ) := LineDeriv.lineDerivOp (ei i) β
      have heiNorm : ‖ei i‖ = 1 := by simp [ei]
      have hcoordAesm :
          AEStronglyMeasurable (fun p => inner ℝ (ei i) (∇ (β : GKEK.Pos d → ℝ) p)) μp := by
        exact eLp.continuous.comp_aestronglyMeasurable
          (TauCeti.memLp_gradient_testFunction (mu := volume) 2 β).aestronglyMeasurable
      have hcoordBound : ∀ᵐ p ∂μp,
          ‖inner ℝ (ei i) (∇ (β : GKEK.Pos d → ℝ) p)‖ ≤
            ‖∇ (β : GKEK.Pos d → ℝ) p‖ := by
        filter_upwards with p
        calc
          ‖inner ℝ (ei i) (∇ (β : GKEK.Pos d → ℝ) p)‖ ≤
              ‖ei i‖ * ‖∇ (β : GKEK.Pos d → ℝ) p‖ :=
            norm_inner_le_norm (𝕜 := ℝ) (ei i) (∇ (β : GKEK.Pos d → ℝ) p)
          _ = ‖∇ (β : GKEK.Pos d → ℝ) p‖ := by rw [heiNorm, one_mul]
      have hcoordMem :
          MemLp (fun p => inner ℝ (ei i) (∇ (β : GKEK.Pos d → ℝ) p)) 2 μp :=
        (TauCeti.memLp_gradient_testFunction (mu := volume) 2 β).mono
          hcoordAesm hcoordBound
      have hcoordEq :
          proj (TauCeti.gradientTestFunctionLp (mu := volume) 2 β) = hcoordMem.toLp _ := by
        apply Lp.ext
        have hcomp : eLpLp (TauCeti.gradientTestFunctionLp (mu := volume) 2 β) =ᵐ[μp]
            fun p => eLp (TauCeti.gradientTestFunctionLp (mu := volume) 2 β p) := by
          simpa [eLpLp] using
            (ContinuousLinearMap.coeFn_compLpL (p := (2 : ℝ≥0∞)) (μ := μp)
              eLp (TauCeti.gradientTestFunctionLp (mu := volume) 2 β))
        have hgrad : ∀ᵐ p ∂μp,
            TauCeti.gradientTestFunctionLp (mu := volume) 2 β p =
              ∇ (β : GKEK.Pos d → ℝ) p := by
          change ∀ᵐ p ∂(volume.restrict Op),
            TauCeti.gradientTestFunctionLp (mu := volume) 2 β p =
              ∇ (β : GKEK.Pos d → ℝ) p
          exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 β
        filter_upwards [hcomp, hgrad, hcoordMem.coeFn_toLp] with p hpcomp hpgrad hpmem
        rw [hpcomp, hpgrad, hpmem]
        simp [eLp, innerSL_apply_apply]
      have hgradTestLine (p : GKEK.Pos d) :
          inner ℝ (ei i) (∇ (β : GKEK.Pos d → ℝ) p) = βD p := by
        rw [inner_gradient_right]
        simpa [βD, ei, lineDerivOp_apply] using
          (β.contDiff.differentiable (by simp) p).lineDeriv_eq_fderiv.symm
      have hcoordToBeta : hcoordMem.toLp _ = TauCeti.testFunctionLp (mu := volume) 2 βD := by
        apply Lp.ext
        filter_upwards [hcoordMem.coeFn_toLp,
          TauCeti.testFunctionLp_apply_ae (mu := volume) 2 βD] with p hmem hβD
        calc
          hcoordMem.toLp _ p = inner ℝ (ei i) (∇ (β : GKEK.Pos d → ℝ) p) := hmem
          _ = βD p := hgradTestLine p
          _ = TauCeti.testFunctionLp (mu := volume) 2 βD p := hβD.symm
      have hgradProj :
          proj (TauCeti.W1p.gradient wβ) = hcoordMem.toLp _ := by
        rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
        exact hcoordEq
      have hgradProjLine :
          proj (TauCeti.W1p.gradient wβ) = TauCeti.testFunctionLp (mu := volume) 2 βD := by
        rw [hgradProj, hcoordToBeta]
      have hgradProjLineL :
          proj (TauCeti.W1p.gradientL
            (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 β)) =
              TauCeti.testFunctionLp (mu := volume) 2 βD := by
        rw [TauCeti.W1p.gradientL_apply]
        exact hgradProjLine
      have htestValue := TauCeti.W1p.value_ofTestFunctionₗ
        (mu := volume) (Omega := Ω) (p := 2) β
      have htestValueL : TauCeti.W1p.valueL
          (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 β) =
            TauCeti.testFunctionLp (mu := volume) 2 β := by
        rw [TauCeti.W1p.valueL_apply, htestValue]
      simp only [T, add_apply, ContinuousLinearMap.comp_apply]
      rw [hgradProjLineL, htestValueL]
      simp only [innerSL_apply_apply]
      rw [L2.inner_def, L2.inner_def]
      have hfirst :
          ∫ p, ub p * TauCeti.testFunctionLp (mu := volume) 2 βD p ∂μp =
            ∫ p, lineDeriv ℝ (β : GKEK.Pos d → ℝ) p (ei i) * uq p ∂μp := by
        apply integral_congr_ae
        filter_upwards [hmemU.coeFn_toLp,
          TauCeti.testFunctionLp_apply_ae (mu := volume) 2 βD] with p hu hβD
        rw [hu, hβD]
        simp [βD, lineDerivOp_apply]
        ring
      have hsecond :
          ∫ p, gb p * TauCeti.testFunctionLp (mu := volume) 2 β p ∂μp =
            ∫ p, β p * gi i p ∂μp := by
        apply integral_congr_ae
        filter_upwards [(hmemGi i).coeFn_toLp,
          TauCeti.testFunctionLp_apply_ae (mu := volume) 2 β] with p hgi hβ
        rw [hgi, hβ]
        ring
      have hfirstInner :
          ∫ p, inner ℝ (ub p) (TauCeti.testFunctionLp (mu := volume) 2 βD p) ∂μp =
            ∫ p, lineDeriv ℝ (β : GKEK.Pos d → ℝ) p (ei i) * uq p ∂μp := by
        calc
          ∫ p, inner ℝ (ub p) (TauCeti.testFunctionLp (mu := volume) 2 βD p) ∂μp =
              ∫ p, ub p * TauCeti.testFunctionLp (mu := volume) 2 βD p ∂μp := by
                apply integral_congr_ae
                filter_upwards with p
                simp [mul_comm]
          _ = _ := hfirst
      have hsecondInner :
          ∫ p, inner ℝ (gb p) (TauCeti.testFunctionLp (mu := volume) 2 β p) ∂μp =
            ∫ p, β p * gi i p ∂μp := by
        calc
          ∫ p, inner ℝ (gb p) (TauCeti.testFunctionLp (mu := volume) 2 β p) ∂μp =
              ∫ p, gb p * TauCeti.testFunctionLp (mu := volume) 2 β p ∂μp := by
                apply integral_congr_ae
                filter_upwards with p
                simp [mul_comm]
          _ = _ := hsecond
      rw [hfirstInner, hsecondInner]
    have hzeroRange : ∀ w : s, T w.1 = 0 := by
      intro w
      have hzeroTest : T (testJet (betaOf w)) = 0 := by
        rw [hTtest]
        have hp := hpairQ (w, i)
        have hp' :
            (∫ p, lineDeriv ℝ (betaOf w : GKEK.Pos d → ℝ) p (ei i) * uq p ∂μp) =
              -∫ p, betaOf w p * gi i p ∂μp := by
          simpa [betaOf, gi, Gq, ei, EuclideanSpace.inner_single_left] using hp
        linarith
      calc
        T w.1 = T (testJet (betaOf w)) := congrArg T (hbetaOf w).symm
        _ = 0 := hzeroTest
    have hclosed : IsClosed {w : J | T w = 0} :=
      isClosed_eq T.continuous continuous_const
    have hsInZero : s ⊆ {w : J | T w = 0} := by
      intro w hw
      exact hzeroRange ⟨w, hw⟩
    have hclosureInZero : closure s ⊆ {w : J | T w = 0} := closure_minimal hsInZero hclosed
    have hbetaZero : T (testJet β) = 0 :=
      hclosureInZero (hsRangeClosure ⟨β, rfl⟩)
    change T (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 β : J) = 0 at hbetaZero
    rw [hTtest] at hbetaZero
    linarith
  have hline : ∀ i : Fin d,
      TauCeti.HasWeakLineDerivOn volume Ω uq (gi i) (ei i) := by
    intro i
    refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2
      ⟨inferInstance, hUloc, hGiloc i, fun β => ?_⟩
    have hrestricted := hpairEvery i β
    have hleftOutside : ∀ p ∉ Op,
        lineDeriv ℝ (β : GKEK.Pos d → ℝ) p (ei i) * uq p = 0 := by
      intro p hp
      have hz : (LineDeriv.lineDerivOp (ei i) β) p = 0 := by
        by_contra hn
        exact hp ((LineDeriv.lineDerivOp (ei i) β).tsupport_subset
          ((subset_tsupport _) hn))
      simpa [lineDerivOp_apply, ei] using congrArg (fun z : ℝ => z * uq p) hz
    have hrightOutside : ∀ p ∉ Op, β p * gi i p = 0 := by
      intro p hp
      have hz : β p = 0 := by
        by_contra hn
        exact hp (β.tsupport_subset ((subset_tsupport β) hn))
      simp [hz]
    have hleft :
        ∫ p, lineDeriv ℝ (β : GKEK.Pos d → ℝ) p (ei i) * uq p ∂volume =
          ∫ p in Op, lineDeriv ℝ (β : GKEK.Pos d → ℝ) p (ei i) * uq p ∂volume :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hleftOutside).symm
    have hright :
        ∫ p, β p * gi i p ∂volume = ∫ p in Op, β p * gi i p ∂volume :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hrightOutside).symm
    calc
      ∫ p, lineDeriv ℝ (β : GKEK.Pos d → ℝ) p (ei i) • uq p ∂volume =
          ∫ p in Op, lineDeriv ℝ (β : GKEK.Pos d → ℝ) p (ei i) * uq p ∂volume := by
            simpa only [smul_eq_mul] using hleft
      _ = -∫ p in Op, β p * gi i p ∂volume := hrestricted
      _ = -∫ p, β p • gi i p ∂volume := by
            simp only [smul_eq_mul]
            rw [hright]
  let Dq : GKEK.Pos d → GKEK.Pos d →L[ℝ] ℝ := fun p =>
    (InnerProductSpace.toDual ℝ (GKEK.Pos d)) (Gq p)
  have hweakF : TauCeti.HasWeakFDerivOn volume Ω uq Dq := by
    apply (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.hasWeakFDerivOn_of_forall hUloc
    intro i
    have hcoord : ∀ p, Dq p ((EuclideanSpace.basisFun (Fin d) ℝ) i) = gi i p := by
      intro p
      simp [Dq, gi, ei, InnerProductSpace.toDual_apply_apply, real_inner_comm,
        EuclideanSpace.basisFun_apply]
    have hlineCoord := (hline i).congr_ae_deriv
      (ae_of_all _ fun p => (hcoord p).symm)
    simpa [ei, EuclideanSpace.basisFun_apply] using hlineCoord
  have hDmem : MemLp Dq (2 : ℝ≥0∞) μp := by
    let dualCLM : GKEK.Pos d →L[ℝ] GKEK.Pos d →L[ℝ] ℝ :=
      ((InnerProductSpace.toDual ℝ (GKEK.Pos d)).toContinuousLinearEquiv).toContinuousLinearMap
    change MemLp (fun p => dualCLM (Gq p)) (2 : ℝ≥0∞) μp
    exact hmemG.continuousLinearMap_comp dualCLM
  obtain ⟨w, hw, hgw⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (Omega := Ω) (p := (2 : ℝ≥0∞)) hmemU hDmem hweakF
  have hgw' : TauCeti.W1p.gradient w =ᵐ[μp] Gq := by
    filter_upwards [hgw] with p hp
    simpa [Dq, InnerProductSpace.toDual_symm_apply] using hp
  exact ⟨w, by simpa [uq, μp, Ω, GKEK.Phase.mk] using hw,
    by simpa [Gq, μp, Ω, GKEK.Phase.mk] using hgw'⟩

/-- The anchored momentum poincare step in the proof of Lemma (cp:lem:kinetic-cs-access). The
anchored momentum Poincaré estimate holds on both sign domains, with a fixed pair of positive
constants determined only by the momentum domains and their anchor sets. -/
theorem kineticCsAnchoredMomentumPoincare {d : ℕ}
    (OqMinus OqPlus OpMinus OpPlus OintMinus OintPlus : Set (GKEK.Pos d))
    (hOpen : IsOpen OqMinus ∧ IsOpen OqPlus ∧ IsOpen OpMinus ∧ IsOpen OpPlus ∧
      IsOpen OintMinus ∧ IsOpen OintPlus)
    (hConvex : Convex ℝ OpMinus ∧ Convex ℝ OpPlus)
    (hBounded : Bornology.IsBounded OqMinus ∧ Bornology.IsBounded OqPlus ∧
      Bornology.IsBounded OpMinus ∧ Bornology.IsBounded OpPlus)
    (hInterior : OintMinus ⊆ OpMinus ∧ OintPlus ⊆ OpPlus)
    (hVol : 0 < volume OqMinus ∧ 0 < volume OqPlus ∧
      0 < volume OintMinus ∧ 0 < volume OintPlus) :
    ∃ CMinus CPlus : ℝ, 0 < CMinus ∧ 0 < CPlus ∧
      ∀ hMinus : GKEK.Phase d → ℝ, ∀ GMinus : GKEK.Phase d → GKEK.Pos d,
      ∀ hPlus : GKEK.Phase d → ℝ, ∀ GPlus : GKEK.Phase d → GKEK.Pos d,
      (GKEK.HasWeakMomentumGradientOn
        {x | x.q ∈ OqMinus ∧ x.p ∈ OpMinus} hMinus GMinus ∧
       GKEK.HasWeakMomentumGradientOn
        {x | x.q ∈ OqPlus ∧ x.p ∈ OpPlus} hPlus GPlus) →
      (MemLp hMinus (2 : ℝ≥0∞)
          (volume.restrict {x | x.q ∈ OqMinus ∧ x.p ∈ OpMinus}) ∧
       MemLp GMinus (2 : ℝ≥0∞)
          (volume.restrict {x | x.q ∈ OqMinus ∧ x.p ∈ OpMinus}) ∧
       MemLp hPlus (2 : ℝ≥0∞)
          (volume.restrict {x | x.q ∈ OqPlus ∧ x.p ∈ OpPlus}) ∧
       MemLp GPlus (2 : ℝ≥0∞)
          (volume.restrict {x | x.q ∈ OqPlus ∧ x.p ∈ OpPlus})) →
      (∀ᵐ x ∂volume.restrict {x | x.q ∈ OqMinus ∧ x.p ∈ OintMinus}, hMinus x = 1) →
      (∀ᵐ x ∂volume.restrict {x | x.q ∈ OqPlus ∧ x.p ∈ OintPlus}, hPlus x = 0) →
      Real.sqrt (∫ x in {x | x.q ∈ OqMinus ∧ x.p ∈ OpMinus},
        |hMinus x - 1| ^ 2 ∂volume) ≤
          CMinus * Real.sqrt (∫ x in {x | x.q ∈ OqMinus ∧ x.p ∈ OpMinus},
            ‖GMinus x‖ ^ 2 ∂volume) ∧
      Real.sqrt (∫ x in {x | x.q ∈ OqPlus ∧ x.p ∈ OpPlus},
        |hPlus x| ^ 2 ∂volume) ≤
          CPlus * Real.sqrt (∫ x in {x | x.q ∈ OqPlus ∧ x.p ∈ OpPlus},
            ‖GPlus x‖ ^ 2 ∂volume) := by
  let KMinus : ℝ := (volume : Measure (GKEK.Pos d)).real
      (Metric.ball (0 : GKEK.Pos d) 1) * Metric.diam OpMinus ^ (d + 1) /
        (volume : Measure (GKEK.Pos d)).real OintMinus
  let KPlus : ℝ := (volume : Measure (GKEK.Pos d)).real
      (Metric.ball (0 : GKEK.Pos d) 1) * Metric.diam OpPlus ^ (d + 1) /
        (volume : Measure (GKEK.Pos d)).real OintPlus
  let CMinus : ℝ := 1 + KMinus
  let CPlus : ℝ := 1 + KPlus
  have hKMinus : 0 ≤ KMinus := by positivity
  have hKPlus : 0 ≤ KPlus := by positivity
  have hCMinus : 0 < CMinus := by dsimp [CMinus]; linarith
  have hCPlus : 0 < CPlus := by dsimp [CPlus]; linarith
  refine ⟨CMinus, CPlus, hCMinus, hCPlus, ?_⟩
  intro hMinus GMinus hPlus GPlus hWeak hLp hAnchorMinus hAnchorPlus
  rcases hWeak with ⟨hWeakMinus, hWeakPlus⟩
  rcases hLp with ⟨hMemMinus, hGradMinus, hMemPlus, hGradPlus⟩
  have hSlicesMinus := kineticCsWeakMomentumSlices OqMinus OpMinus
    hOpen.1 hOpen.2.2.1 hBounded.1 hBounded.2.2.1
    hMinus GMinus hWeakMinus hMemMinus hGradMinus
  have hSlicesPlus := kineticCsWeakMomentumSlices OqPlus OpPlus
    hOpen.2.1 hOpen.2.2.2.1 hBounded.2.1 hBounded.2.2.2
    hPlus GPlus hWeakPlus hMemPlus hGradPlus
  have hMinusBound := kineticCsAnchoredMomentumPoincareSqrtOfSlices
    OqMinus OpMinus OintMinus hOpen.1 hBounded.1 hOpen.2.2.1
    hConvex.1 hBounded.2.2.1 hOpen.2.2.2.2.1
    hInterior.1 hVol.2.2.1 hMinus GMinus 1 hMemMinus hGradMinus
    hSlicesMinus hAnchorMinus
  have hPlusBound := kineticCsAnchoredMomentumPoincareSqrtOfSlices
    OqPlus OpPlus OintPlus hOpen.2.1 hBounded.2.1 hOpen.2.2.2.1
    hConvex.2 hBounded.2.2.2 hOpen.2.2.2.2.2
    hInterior.2 hVol.2.2.2 hPlus GPlus 0 hMemPlus hGradPlus
    hSlicesPlus hAnchorPlus
  constructor
  · calc
      Real.sqrt (∫ x in {x | x.q ∈ OqMinus ∧ x.p ∈ OpMinus},
          |hMinus x - 1| ^ 2 ∂volume) ≤
          KMinus * Real.sqrt (∫ x in {x | x.q ∈ OqMinus ∧ x.p ∈ OpMinus},
            ‖GMinus x‖ ^ 2 ∂volume) := by
              simpa [KMinus] using hMinusBound
      _ ≤ CMinus * Real.sqrt (∫ x in {x | x.q ∈ OqMinus ∧ x.p ∈ OpMinus},
            ‖GMinus x‖ ^ 2 ∂volume) := by
              exact mul_le_mul_of_nonneg_right (by dsimp [CMinus]; linarith)
                (Real.sqrt_nonneg _)
  · calc
      Real.sqrt (∫ x in {x | x.q ∈ OqPlus ∧ x.p ∈ OpPlus},
          |hPlus x| ^ 2 ∂volume) ≤
          KPlus * Real.sqrt (∫ x in {x | x.q ∈ OqPlus ∧ x.p ∈ OpPlus},
            ‖GPlus x‖ ^ 2 ∂volume) := by
              simpa [KPlus] using hPlusBound
      _ ≤ CPlus * Real.sqrt (∫ x in {x | x.q ∈ OqPlus ∧ x.p ∈ OpPlus},
            ‖GPlus x‖ ^ 2 ∂volume) := by
              exact mul_le_mul_of_nonneg_right (by dsimp [CPlus]; linarith)
                (Real.sqrt_nonneg _)

end GKEK.Internal.Diffusive
