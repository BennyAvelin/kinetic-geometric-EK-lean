/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyCutoff.PhaseDifferentialData
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyGradientOnCompact

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Lebesgue integration by parts for Hamiltonian transport
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace GKEK.Internal.Cauchy

private theorem cauchyTransportIntegrableOfCompactZeroSupport {α : Type*}
    [MeasurableSpace α] [TopologicalSpace α] [T2Space α] [OpensMeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasureOnCompacts μ] (f : α → ℝ) (K : Set α)
    (hK : IsCompact K) (hzero : ∀ x, x ∉ K → f x = 0)
    (hf : AEStronglyMeasurable f μ)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖f x‖ ≤ C) : Integrable f μ := by
  obtain ⟨C, hC0, hC⟩ := hbound
  have hbound' : ∀ᵐ x ∂(μ.restrict K), ‖f x‖ ≤ C := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hC x hx
  have hf' : AEStronglyMeasurable f (μ.restrict K) :=
    hf.mono_measure Measure.restrict_le_self
  have hfi' : IntegrableOn f K μ := IntegrableOn.of_bound hK.measure_lt_top hf' C hbound'
  have hfi : Integrable (K.indicator f) μ :=
    (integrable_indicator_iff hK.measurableSet).2 hfi'
  have heq : K.indicator f = f := by
    funext x
    by_cases hx : x ∈ K
    · simp [Set.indicator, hx]
    · simp [Set.indicator, hx, hzero x hx]
  simpa [heq] using hfi

private theorem cauchyTransportContinuousNormBound {α E : Type*} [TopologicalSpace α]
    [T2Space α] [NormedAddCommGroup E] {K : Set α} (hK : IsCompact K)
    (f : α → E) (hf : ContinuousOn f K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image (f := fun x => ‖f x‖) hf.norm
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x hx
  have hx' : ‖f x‖ ∈ (fun x => ‖f x‖) '' K := ⟨x, hx, rfl⟩
  exact (hC hx').trans (le_max_left _ _)

private theorem cauchyTransportPhaseQContinuous {d : ℕ} :
    Continuous (Phase.q : Phase d → Pos d) := by
  change Continuous ((Prod.fst : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
  exact continuous_fst.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous

private theorem cauchyTransportPhasePContinuous {d : ℕ} :
    Continuous (Phase.p : Phase d → Pos d) := by
  change Continuous ((Prod.snd : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
  exact continuous_snd.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous

private theorem cauchyTransportPhaseMkQContDiff {d : ℕ} (p : Pos d) :
    ContDiff ℝ ∞ (fun q : Pos d => Phase.mk q p) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
  change ContDiff ℝ ∞ (e.symm ∘ fun q : Pos d => (q, p))
  exact e.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)

private theorem cauchyTransportPhaseMkPContDiff {d : ℕ} (q : Pos d) :
    ContDiff ℝ ∞ (fun p : Pos d => Phase.mk q p) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
  change ContDiff ℝ ∞ (e.symm ∘ fun p : Pos d => (q, p))
  exact e.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)

private theorem cauchyTransportPhaseQSliceCompact {d : ℕ}
    (f : Phase d → ℝ) (hf : GKEK.IsPhaseTest f) (p : Pos d) :
    HasCompactSupport (fun q : Pos d => f (Phase.mk q p)) := by
  let fq : Pos d → ℝ := fun q => f (Phase.mk q p)
  have hproj : IsCompact (Phase.q '' tsupport f) :=
    hf.2.isCompact.image cauchyTransportPhaseQContinuous
  have hsupp : tsupport fq ⊆ Phase.q '' tsupport f := by
    change closure (Function.support fq) ⊆ Phase.q '' tsupport f
    apply closure_minimal _ hproj.isClosed
    rintro q hq
    have hne : f (Phase.mk q p) ≠ 0 := Function.mem_support.mp hq
    exact ⟨Phase.mk q p, subset_tsupport f (Function.mem_support.mpr hne), by
      simp [Phase.q, Phase.mk]
    ⟩
  exact hproj.of_isClosed_subset (isClosed_tsupport fq) hsupp

private theorem cauchyTransportPhasePSliceCompact {d : ℕ}
    (f : Phase d → ℝ) (hf : GKEK.IsPhaseTest f) (q : Pos d) :
    HasCompactSupport (fun p : Pos d => f (Phase.mk q p)) := by
  let fp : Pos d → ℝ := fun p => f (Phase.mk q p)
  have hproj : IsCompact (Phase.p '' tsupport f) :=
    hf.2.isCompact.image cauchyTransportPhasePContinuous
  have hsupp : tsupport fp ⊆ Phase.p '' tsupport f := by
    change closure (Function.support fp) ⊆ Phase.p '' tsupport f
    apply closure_minimal _ hproj.isClosed
    rintro p hp
    have hne : f (Phase.mk q p) ≠ 0 := Function.mem_support.mp hp
    exact ⟨Phase.mk q p, subset_tsupport f (Function.mem_support.mpr hne), by
      simp [Phase.p, Phase.mk]
    ⟩
  exact hproj.of_isClosed_subset (isClosed_tsupport fp) hsupp

private theorem cauchyTransportInnerGradQ {d : ℕ} (f : Phase d → ℝ)
    (_hf : ContDiff ℝ 1 f) (x : Phase d) (v : Pos d) :
    inner ℝ v (GKEK.gradQ (fun z => f z.2) (0, x)) =
      fderiv ℝ (fun q : Pos d => f (Phase.mk q x.p)) x.q v := by
  change inner ℝ v (gradient (fun q : Pos d => f (Phase.mk q x.p)) x.q) = _
  rw [real_inner_comm]
  exact inner_gradient_left

private theorem cauchyTransportQFiberPairing {d : ℕ}
    (g ψ : Phase d → ℝ) (hg : GKEK.IsPhaseTest g) (hψ : GKEK.IsPhaseTest ψ)
    (p : Pos d) :
    (∫ q, ψ (Phase.mk q p) *
        inner ℝ p (GKEK.gradQ (fun z => g z.2) (0, Phase.mk q p)) ∂volume) =
      -∫ q, g (Phase.mk q p) *
        inner ℝ p (GKEK.gradQ (fun z => ψ z.2) (0, Phase.mk q p)) ∂volume := by
  let a : Pos d → ℝ := fun q => ψ (Phase.mk q p)
  let b : Pos d → ℝ := fun q => g (Phase.mk q p)
  have ha : ContDiff ℝ ∞ a := hψ.1.comp (cauchyTransportPhaseMkQContDiff p)
  have hb : ContDiff ℝ ∞ b := hg.1.comp (cauchyTransportPhaseMkQContDiff p)
  have hsa : HasCompactSupport a := cauchyTransportPhaseQSliceCompact ψ hψ p
  have hsb : HasCompactSupport b := cauchyTransportPhaseQSliceCompact g hg p
  have hsa' : HasCompactSupport (fun q => fderiv ℝ a q p) :=
    hsa.fderiv_apply (𝕜 := ℝ) p
  have hda : Continuous (fun q => fderiv ℝ a q p) :=
    (ha.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdb : Continuous (fun q => fderiv ℝ b q p) :=
    (hb.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have h₁ : Integrable (fun q => fderiv ℝ a q p * b q) volume :=
    (hda.mul hb.continuous).integrable_of_hasCompactSupport hsa'.mul_right
  have h₂ : Integrable (fun q => a q * fderiv ℝ b q p) volume :=
    (ha.continuous.mul hdb).integrable_of_hasCompactSupport hsa.mul_right
  have h₃ : Integrable (fun q => a q * b q) volume :=
    (ha.continuous.mul hb.continuous).integrable_of_hasCompactSupport hsa.mul_right
  have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := a) (g := b) (v := p) (μ := volume) h₁ h₂ h₃
    (fun q hq => ha.differentiable (by norm_num) q)
    (fun q hq => hb.differentiable (by norm_num) q)
  calc
    _ = ∫ q, a q * fderiv ℝ b q p ∂volume := by
      apply integral_congr_ae
      filter_upwards with q
      simp only [a, b]
      rw [cauchyTransportInnerGradQ g (hg.1.of_le (by norm_num))
        (Phase.mk q p) p]
      congr 1
    _ = -∫ q, fderiv ℝ a q p * b q ∂volume := hparts
    _ = -∫ q, g (Phase.mk q p) *
        inner ℝ p (GKEK.gradQ (fun z => ψ z.2) (0, Phase.mk q p)) ∂volume := by
      congr 1
      apply integral_congr_ae
      filter_upwards with q
      simp only [a, b]
      rw [cauchyTransportInnerGradQ ψ (hψ.1.of_le (by norm_num))
        (Phase.mk q p) p]
      have hbase : (Phase.mk q p).q = q := by simp [Phase.q, Phase.mk]
      have hbasep : (Phase.mk q p).p = p := by simp [Phase.p, Phase.mk]
      rw [hbase, hbasep]
      ring

private theorem cauchyTransportPFiberPairing {d : ℕ}
    (U : Pos d → ℝ) (g ψ : Phase d → ℝ)
    (hg : GKEK.IsPhaseTest g) (hψ : GKEK.IsPhaseTest ψ) (q : Pos d) :
    (∫ p, ψ (Phase.mk q p) * inner ℝ (gradient U q)
        (GKEK.gradP (fun z => g z.2) (0, Phase.mk q p)) ∂volume) =
      -∫ p, g (Phase.mk q p) * inner ℝ (gradient U q)
        (GKEK.gradP (fun z => ψ z.2) (0, Phase.mk q p)) ∂volume := by
  let a : Pos d → ℝ := fun p => ψ (Phase.mk q p)
  let b : Pos d → ℝ := fun p => g (Phase.mk q p)
  let v : Pos d := gradient U q
  have ha : ContDiff ℝ ∞ a := hψ.1.comp (cauchyTransportPhaseMkPContDiff q)
  have hb : ContDiff ℝ ∞ b := hg.1.comp (cauchyTransportPhaseMkPContDiff q)
  have hsa : HasCompactSupport a := cauchyTransportPhasePSliceCompact ψ hψ q
  have hsb : HasCompactSupport b := cauchyTransportPhasePSliceCompact g hg q
  have hsa' : HasCompactSupport (fun p => fderiv ℝ a p v) :=
    hsa.fderiv_apply (𝕜 := ℝ) v
  have hda : Continuous (fun p => fderiv ℝ a p v) :=
    (ha.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdb : Continuous (fun p => fderiv ℝ b p v) :=
    (hb.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have h₁ : Integrable (fun p => fderiv ℝ a p v * b p) volume :=
    (hda.mul hb.continuous).integrable_of_hasCompactSupport hsa'.mul_right
  have h₂ : Integrable (fun p => a p * fderiv ℝ b p v) volume :=
    (ha.continuous.mul hdb).integrable_of_hasCompactSupport hsa.mul_right
  have h₃ : Integrable (fun p => a p * b p) volume :=
    (ha.continuous.mul hb.continuous).integrable_of_hasCompactSupport hsa.mul_right
  have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := a) (g := b) (v := v) (μ := volume) h₁ h₂ h₃
    (fun p hp => ha.differentiable (by norm_num) p)
    (fun p hp => hb.differentiable (by norm_num) p)
  calc
    _ = ∫ p, a p * fderiv ℝ b p v ∂volume := by
      apply integral_congr_ae
      filter_upwards with p
      change a p * inner ℝ v (gradient b p) = _
      rw [show inner ℝ v (gradient b p) =
        inner ℝ (gradient b p) v by exact real_inner_comm _ _]
      rw [inner_gradient_left]
    _ = -∫ p, fderiv ℝ a p v * b p ∂volume := hparts
    _ = -∫ p, g (Phase.mk q p) * inner ℝ (gradient U q)
        (GKEK.gradP (fun z => ψ z.2) (0, Phase.mk q p)) ∂volume := by
      congr 1
      apply integral_congr_ae
      filter_upwards with p
      change fderiv ℝ a p v * b p =
        b p * inner ℝ v (gradient a p)
      rw [show inner ℝ v (gradient a p) =
        inner ℝ (gradient a p) v by exact real_inner_comm _ _]
      rw [inner_gradient_left]
      ring

private theorem cauchyTransportToPhaseMeasurePreserving {d : ℕ} :
    MeasurePreserving (fun z : Pos d × Pos d => Phase.mk z.1 z.2)
      (volume.prod volume) (volume : Measure (Phase d)) := by
  change MeasurePreserving (WithLp.toLp 2)
    (volume : Measure (Pos d × Pos d)) volume
  simpa only [← Measure.volume_eq_prod] using
    (WithLp.volume_preserving_toLp (Pos d) (Pos d))

private theorem cauchyTransportToPhaseMeasurableEmbedding {d : ℕ} :
    MeasurableEmbedding (fun z : Pos d × Pos d => Phase.mk z.1 z.2) := by
  change MeasurableEmbedding (WithLp.toLp 2)
  exact (MeasurableEquiv.toLp 2 (Pos d × Pos d)).measurableEmbedding

/-- A step in the proof of equation (ca:eq:kinetic-cauchy-cutoff); the Hamiltonian transport is
skew-adjoint for Lebesgue measure on compact smooth phase tests. -/
theorem kineticCauchyLebesgueTransportPairing {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U)
    (g ψ : Phase d → ℝ) (hg : IsPhaseTest g) (hψ : IsPhaseTest ψ) :
    let T : (Phase d → ℝ) → Phase d → ℝ := fun f x =>
      hamiltonianTransport U (fun z => f z.2) (0, x)
    (∫ x, T g x * ψ x ∂volume) = -(∫ x, g x * T ψ x ∂volume) := by
  classical
  dsimp only
  let K : Set (Phase d) := tsupport g ∪ tsupport ψ
  have hK : IsCompact K := hg.2.isCompact.union hψ.2.isCompact
  have hqK : IsCompact (Phase.q '' K) := hK.image cauchyTransportPhaseQContinuous
  have hUloc : LocallyLipschitzOn (Set.univ : Set (Pos d)) U :=
    hLip.locallyLipschitzOn (s := Set.univ)
  have hUdata := forceEnergyGradientOnCompact U Set.univ isOpen_univ hUloc
    (Phase.q '' K) hqK (Set.subset_univ _)
  obtain ⟨MU, hMU0, hMU⟩ := hUdata.2
  have hgradU : Measurable (fun x : Phase d => gradient U x.q) :=
    hUdata.1.comp cauchyTransportPhaseQContinuous.measurable
  obtain ⟨⟨hgQ, _⟩, ⟨hgP, _⟩, _⟩ := kineticCauchyPhaseDifferentialData g hg
  obtain ⟨⟨hψQ, _⟩, ⟨hψP, _⟩, _⟩ := kineticCauchyPhaseDifferentialData ψ hψ
  have hgb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖g x‖ ≤ C :=
    cauchyTransportContinuousNormBound hK g hg.1.continuous.continuousOn
  have hψb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖ψ x‖ ≤ C :=
    cauchyTransportContinuousNormBound hK ψ hψ.1.continuous.continuousOn
  have hgPb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K,
      ‖GKEK.gradP (fun z => g z.2) (0, x)‖ ≤ C :=
    cauchyTransportContinuousNormBound hK _ hgP.continuousOn
  have hψPb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K,
      ‖GKEK.gradP (fun z => ψ z.2) (0, x)‖ ≤ C :=
    cauchyTransportContinuousNormBound hK _ hψP.continuousOn
  obtain ⟨Cg, hCg0, hCg⟩ := hgb
  obtain ⟨Cψ, hCψ0, hCψtest⟩ := hψb
  obtain ⟨CgP, hCgP0, hCgP⟩ := hgPb
  obtain ⟨CψP, hCψP0, hCψP⟩ := hψPb
  have hpcont := cauchyTransportPhasePContinuous (d := d)
  have hqg : Continuous (fun x : Phase d =>
      inner ℝ x.p (GKEK.gradQ (fun z => g z.2) (0, x))) := hpcont.inner hgQ
  have hqψ : Continuous (fun x : Phase d =>
      inner ℝ x.p (GKEK.gradQ (fun z => ψ z.2) (0, x))) := hpcont.inner hψQ
  have hqAcont : Continuous (fun x : Phase d =>
      ψ x * inner ℝ x.p (GKEK.gradQ (fun z => g z.2) (0, x))) := hψ.1.continuous.mul hqg
  have hqBcont : Continuous (fun x : Phase d =>
      g x * inner ℝ x.p (GKEK.gradQ (fun z => ψ z.2) (0, x))) := hg.1.continuous.mul hqψ
  have hqAcompact : HasCompactSupport (fun x : Phase d =>
      ψ x * inner ℝ x.p (GKEK.gradQ (fun z => g z.2) (0, x))) := by
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    change closure (Function.support _) ⊆ K
    apply closure_minimal _ hK.isClosed
    rintro x hx
    have hn : ψ x * inner ℝ x.p (GKEK.gradQ (fun z => g z.2) (0, x)) ≠ 0 :=
      Function.mem_support.mp hx
    have hψne : ψ x ≠ 0 := by
      intro hzero
      simp [hzero] at hn
    exact Or.inr (subset_tsupport ψ (Function.mem_support.mpr hψne))
  have hqBcompact : HasCompactSupport (fun x : Phase d =>
      g x * inner ℝ x.p (GKEK.gradQ (fun z => ψ z.2) (0, x))) := by
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    change closure (Function.support _) ⊆ K
    apply closure_minimal _ hK.isClosed
    rintro x hx
    have hn : g x * inner ℝ x.p (GKEK.gradQ (fun z => ψ z.2) (0, x)) ≠ 0 :=
      Function.mem_support.mp hx
    have hgne : g x ≠ 0 := by
      intro hzero
      simp [hzero] at hn
    exact Or.inl (subset_tsupport g (Function.mem_support.mpr hgne))
  have hqA : Integrable (fun x : Phase d =>
      ψ x * inner ℝ x.p (GKEK.gradQ (fun z => g z.2) (0, x))) volume :=
    hqAcont.integrable_of_hasCompactSupport hqAcompact
  have hqB : Integrable (fun x : Phase d =>
      g x * inner ℝ x.p (GKEK.gradQ (fun z => ψ z.2) (0, x))) volume :=
    hqBcont.integrable_of_hasCompactSupport hqBcompact
  have hpAmeas : AEStronglyMeasurable (fun x : Phase d =>
      ψ x * inner ℝ (gradient U x.q) (GKEK.gradP (fun z => g z.2) (0, x))) volume := by
    exact (hψ.1.continuous.measurable.mul
      (hgradU.inner hgP.measurable)).aestronglyMeasurable
  have hpBmeas : AEStronglyMeasurable (fun x : Phase d =>
      g x * inner ℝ (gradient U x.q) (GKEK.gradP (fun z => ψ z.2) (0, x))) volume := by
    exact (hg.1.continuous.measurable.mul
      (hgradU.inner hψP.measurable)).aestronglyMeasurable
  have hpAbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K,
      ‖ψ x * inner ℝ (gradient U x.q)
        (GKEK.gradP (fun z => g z.2) (0, x))‖ ≤ C := by
    refine ⟨Cψ * (MU * CgP), mul_nonneg hCψ0 (mul_nonneg hMU0 hCgP0), ?_⟩
    intro x hx
    calc
      _ = ‖ψ x‖ * ‖inner ℝ (gradient U x.q)
          (GKEK.gradP (fun z => g z.2) (0, x))‖ := norm_mul _ _
      _ ≤ Cψ * (MU * CgP) := by
        exact mul_le_mul (hCψtest x hx)
          ((norm_inner_le_norm _ _).trans
            (mul_le_mul (hMU x.q ⟨x, hx, rfl⟩) (hCgP x hx)
              (norm_nonneg _) hMU0)) (norm_nonneg _) hCψ0
  have hpBbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K,
      ‖g x * inner ℝ (gradient U x.q)
        (GKEK.gradP (fun z => ψ z.2) (0, x))‖ ≤ C := by
    refine ⟨Cg * (MU * CψP), mul_nonneg hCg0 (mul_nonneg hMU0 hCψP0), ?_⟩
    intro x hx
    calc
      _ = ‖g x‖ * ‖inner ℝ (gradient U x.q)
          (GKEK.gradP (fun z => ψ z.2) (0, x))‖ := norm_mul _ _
      _ ≤ Cg * (MU * CψP) := by
        exact mul_le_mul (hCg x hx)
          ((norm_inner_le_norm _ _).trans
            (mul_le_mul (hMU x.q ⟨x, hx, rfl⟩) (hCψP x hx)
              (norm_nonneg _) hMU0)) (norm_nonneg _) hCg0
  have hpA : Integrable (fun x : Phase d =>
      ψ x * inner ℝ (gradient U x.q) (GKEK.gradP (fun z => g z.2) (0, x))) volume :=
    cauchyTransportIntegrableOfCompactZeroSupport volume _ K hK (by
      intro x hx
      have hxψ : x ∉ tsupport ψ := fun hs => hx (Or.inr hs)
      have hloc := notMem_tsupport_iff_eventuallyEq.mp hxψ
      have hψx : ψ x = 0 := hloc.self_of_nhds
      simp [hψx]) hpAmeas hpAbound
  have hpB : Integrable (fun x : Phase d =>
      g x * inner ℝ (gradient U x.q) (GKEK.gradP (fun z => ψ z.2) (0, x))) volume :=
    cauchyTransportIntegrableOfCompactZeroSupport volume _ K hK (by
      intro x hx
      have hxg : x ∉ tsupport g := fun hs => hx (Or.inl hs)
      have hloc := notMem_tsupport_iff_eventuallyEq.mp hxg
      have hgx : g x = 0 := hloc.self_of_nhds
      simp [hgx]) hpBmeas hpBbound
  let toPhase : Pos d × Pos d → Phase d := fun z => Phase.mk z.1 z.2
  have hmp := cauchyTransportToPhaseMeasurePreserving (d := d)
  have hemb := cauchyTransportToPhaseMeasurableEmbedding (d := d)
  have hphaseToProd (f : Phase d → ℝ) :
      (∫ z : Pos d × Pos d, f (toPhase z) ∂(volume.prod volume)) =
        ∫ x, f x ∂volume := by
    simpa [toPhase] using hmp.integral_comp hemb f
  have hqAprod : Integrable (fun z : Pos d × Pos d =>
      ψ (toPhase z) * inner ℝ (toPhase z).p
        (GKEK.gradQ (fun w => g w.2) (0, toPhase z))) (volume.prod volume) :=
    (hmp.integrable_comp_emb hemb).mpr hqA
  have hqBprod : Integrable (fun z : Pos d × Pos d =>
      g (toPhase z) * inner ℝ (toPhase z).p
        (GKEK.gradQ (fun w => ψ w.2) (0, toPhase z))) (volume.prod volume) :=
    (hmp.integrable_comp_emb hemb).mpr hqB
  have hpAprod : Integrable (fun z : Pos d × Pos d =>
      ψ (toPhase z) * inner ℝ (gradient U (toPhase z).q)
        (GKEK.gradP (fun w => g w.2) (0, toPhase z))) (volume.prod volume) :=
    (hmp.integrable_comp_emb hemb).mpr hpA
  have hpBprod : Integrable (fun z : Pos d × Pos d =>
      g (toPhase z) * inner ℝ (gradient U (toPhase z).q)
        (GKEK.gradP (fun w => ψ w.2) (0, toPhase z))) (volume.prod volume) :=
    (hmp.integrable_comp_emb hemb).mpr hpB
  have hqPair :
      (∫ x, ψ x * inner ℝ x.p (GKEK.gradQ (fun z => g z.2) (0, x)) ∂volume) =
        -∫ x, g x * inner ℝ x.p (GKEK.gradQ (fun z => ψ z.2) (0, x)) ∂volume := by
    calc
      _ = ∫ p, ∫ q, ψ (toPhase (q, p)) * inner ℝ p
          (GKEK.gradQ (fun z => g z.2) (0, toPhase (q, p))) ∂volume ∂volume := by
        rw [(hmp.integral_comp hemb _).symm]
        rw [integral_prod_symm _ hqAprod]
        rfl
      _ = ∫ p, -∫ q, g (toPhase (q, p)) * inner ℝ p
          (GKEK.gradQ (fun z => ψ z.2) (0, toPhase (q, p))) ∂volume ∂volume := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun p => cauchyTransportQFiberPairing g ψ hg hψ p
      _ = -∫ p, ∫ q, g (toPhase (q, p)) * inner ℝ p
          (GKEK.gradQ (fun z => ψ z.2) (0, toPhase (q, p))) ∂volume ∂volume := by
        rw [integral_neg]
      _ = -∫ z : Pos d × Pos d, g (toPhase z) * inner ℝ (toPhase z).p
          (GKEK.gradQ (fun w => ψ w.2) (0, toPhase z)) ∂(volume.prod volume) := by
        congr 1
        rw [integral_prod_symm _ hqBprod]
        rfl
      _ = -∫ x, g x * inner ℝ x.p
          (GKEK.gradQ (fun z => ψ z.2) (0, x)) ∂volume := by
        exact congrArg Neg.neg (hphaseToProd
          (fun x => g x * inner ℝ x.p
            (GKEK.gradQ (fun z => ψ z.2) (0, x))))
  have hpPair :
      (∫ x, ψ x * inner ℝ (gradient U x.q)
          (GKEK.gradP (fun z => g z.2) (0, x)) ∂volume) =
        -∫ x, g x * inner ℝ (gradient U x.q)
          (GKEK.gradP (fun z => ψ z.2) (0, x)) ∂volume := by
    calc
      _ = ∫ q, ∫ p, ψ (toPhase (q, p)) * inner ℝ (gradient U q)
          (GKEK.gradP (fun z => g z.2) (0, toPhase (q, p))) ∂volume ∂volume := by
        rw [(hmp.integral_comp hemb _).symm]
        rw [integral_prod _ hpAprod]
        rfl
      _ = ∫ q, -∫ p, g (toPhase (q, p)) * inner ℝ (gradient U q)
          (GKEK.gradP (fun z => ψ z.2) (0, toPhase (q, p))) ∂volume ∂volume := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun q => cauchyTransportPFiberPairing U g ψ hg hψ q
      _ = -∫ q, ∫ p, g (toPhase (q, p)) * inner ℝ (gradient U q)
          (GKEK.gradP (fun z => ψ z.2) (0, toPhase (q, p))) ∂volume ∂volume := by
        rw [integral_neg]
      _ = -∫ z : Pos d × Pos d, g (toPhase z) * inner ℝ (gradient U (toPhase z).q)
          (GKEK.gradP (fun w => ψ w.2) (0, toPhase z)) ∂(volume.prod volume) := by
        congr 1
        rw [integral_prod _ hpBprod]
        rfl
      _ = -∫ x, g x * inner ℝ (gradient U x.q)
          (GKEK.gradP (fun z => ψ z.2) (0, x)) ∂volume := by
        exact congrArg Neg.neg (hphaseToProd
          (fun x => g x * inner ℝ (gradient U x.q)
            (GKEK.gradP (fun z => ψ z.2) (0, x))))
  let Qg : Phase d → ℝ := fun x => inner ℝ x.p
    (GKEK.gradQ (fun z => g z.2) (0, x))
  let Qψ : Phase d → ℝ := fun x => inner ℝ x.p
    (GKEK.gradQ (fun z => ψ z.2) (0, x))
  let Pg : Phase d → ℝ := fun x => inner ℝ (gradient U x.q)
    (GKEK.gradP (fun z => g z.2) (0, x))
  let Pψ : Phase d → ℝ := fun x => inner ℝ (gradient U x.q)
    (GKEK.gradP (fun z => ψ z.2) (0, x))
  have hqa : Integrable (fun x => Qg x * ψ x) volume := by
    simpa [Qg, mul_comm] using hqA
  have hpa : Integrable (fun x => Pg x * ψ x) volume := by
    simpa [Pg, mul_comm] using hpA
  have hqb : Integrable (fun x => g x * Qψ x) volume := by
    simpa [Qψ] using hqB
  have hpb : Integrable (fun x => g x * Pψ x) volume := by
    simpa [Pψ] using hpB
  have hqψSub :
      (∫ x, g x * (Qψ x - Pψ x) ∂volume) =
        (∫ x, g x * Qψ x ∂volume) - (∫ x, g x * Pψ x ∂volume) := by
    calc
      _ = ∫ x, (g x * Qψ x) - (g x * Pψ x) ∂volume := by
        apply integral_congr_ae
        filter_upwards with x
        ring
      _ = _ := integral_sub hqb hpb
  calc
    (∫ x, hamiltonianTransport U (fun z => g z.2) (0, x) * ψ x ∂volume) =
        ∫ x, (Qg x - Pg x) * ψ x ∂volume := by
      apply integral_congr_ae
      filter_upwards with x
      simp [hamiltonianTransport, Qg, Pg, GKEK.gradQ, GKEK.gradP]
    _ = (∫ x, Qg x * ψ x ∂volume) - (∫ x, Pg x * ψ x ∂volume) := by
      calc
        _ = ∫ x, (Qg x * ψ x) - (Pg x * ψ x) ∂volume := by
          apply integral_congr_ae
          filter_upwards with x
          ring
        _ = _ := integral_sub hqa hpa
    _ = -(∫ x, g x * Qψ x ∂volume) + ∫ x, g x * Pψ x ∂volume := by
      rw [show (∫ x, Qg x * ψ x ∂volume) = ∫ x, ψ x * Qg x ∂volume by
        apply integral_congr_ae; filter_upwards with x; ring]
      rw [show (∫ x, Pg x * ψ x ∂volume) = ∫ x, ψ x * Pg x ∂volume by
        apply integral_congr_ae; filter_upwards with x; ring]
      rw [hqPair, hpPair]
      ring
    _ = -(∫ x, g x * (Qψ x - Pψ x) ∂volume) := by
      rw [hqψSub]
      ring
    _ = -(∫ x, g x * hamiltonianTransport U (fun z => ψ z.2) (0, x) ∂volume) := by
      congr 1

end GKEK.Internal.Cauchy

end
