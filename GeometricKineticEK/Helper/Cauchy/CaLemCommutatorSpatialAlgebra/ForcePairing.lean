/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport
import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseFDeriv
import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MomentumTranspose
import TauCeti.Analysis.Calculus.Gradient

/-!
# Pairing identity for the rough force commutator
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Convolution NNReal

namespace GKEK.Internal.Cauchy

private theorem forcePairing_continuousOn_norm_bound {α E : Type*} [TopologicalSpace α]
    [T2Space α] [NormedAddCommGroup E] {K : Set α} (hK : IsCompact K) (f : α → E)
    (hf : ContinuousOn f K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image (f := fun x => ‖f x‖) hf.norm
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x hx
  have hx' : ‖f x‖ ∈ (fun x => ‖f x‖) '' K := ⟨x, hx, rfl⟩
  exact (hC hx').trans (le_max_left _ _)

private theorem forcePairing_integrable_of_compact_zero_support {α : Type*}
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

private theorem forcePairing_projQ_isOpen {d : ℕ} (D : Set (Phase d)) (hD : IsOpen D) :
    IsOpen (GKEK.projQ D) := by
  have hopen : IsOpenMap (GKEK.Phase.q : Phase d → Pos d) := by
    change IsOpenMap ((Prod.fst : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
    exact isOpenMap_fst.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).isOpenMap
  exact hopen _ hD

private theorem forcePairing_gradient_bounded_on_compact {d : ℕ}
    (U : Pos d → ℝ) (S : Set (Pos d)) (hS : IsOpen S)
    (hU : LocallyLipschitzOn S U) (K : Set (Pos d)) (hK : IsCompact K)
    (hKS : K ⊆ S) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ‖gradient U q‖ ≤ C := by
  classical
  let L : {x // x ∈ K} → ℝ≥0 := fun x => Classical.choose (hU (hKS x.property))
  let T : {x // x ∈ K} → Set (Pos d) := fun x =>
    Classical.choose (Classical.choose_spec (hU (hKS x.property)))
  have hT (x : {x // x ∈ K}) : T x ∈ 𝓝 (x : Pos d) := by
    have ht : T x ∈ 𝓝[S] (x : Pos d) :=
      (Classical.choose_spec (Classical.choose_spec (hU (hKS x.property)))).1
    rw [hS.nhdsWithin_eq (hKS x.property)] at ht
    exact ht
  have hLipT (x : {x // x ∈ K}) : LipschitzOnWith (L x) U (T x) :=
    (Classical.choose_spec (Classical.choose_spec (hU (hKS x.property)))).2
  let r : {x // x ∈ K} → ℝ := fun x => Classical.choose (Metric.mem_nhds_iff.mp (hT x))
  have hr (x : {x // x ∈ K}) : 0 < r x :=
    (Classical.choose_spec (Metric.mem_nhds_iff.mp (hT x))).1
  have hball (x : {x // x ∈ K}) : Metric.ball (x : Pos d) (r x) ⊆ T x :=
    (Classical.choose_spec (Metric.mem_nhds_iff.mp (hT x))).2
  have hbound (x : {x // x ∈ K}) (y : Pos d)
      (hy : y ∈ Metric.ball (x : Pos d) (r x)) : ‖gradient U y‖ ≤ (L x : ℝ) := by
    rw [TauCeti.norm_gradient_eq_norm_fderiv]
    exact norm_fderiv_le_of_lipschitzOn ℝ (Metric.isOpen_ball.mem_nhds hy)
      ((hLipT x).mono (hball x))
  obtain ⟨S₀, hS₀⟩ := hK.elim_finite_subcover
    (fun x : {x // x ∈ K} => Metric.ball (x : Pos d) (r x)) (fun _ => Metric.isOpen_ball) (by
      intro q hq
      exact Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hr ⟨q, hq⟩)⟩)
  refine ⟨max (∑ x ∈ S₀, (L x : ℝ)) 0, le_max_right _ _, fun q hq => ?_⟩
  rcases Set.mem_iUnion₂.mp (hS₀ hq) with ⟨x, hxS₀, hqx⟩
  calc
    ‖gradient U q‖ ≤ (L x : ℝ) := hbound x q hqx
    _ ≤ max (∑ x ∈ S₀, (L x : ℝ)) 0 := by
      exact (Finset.single_le_sum (fun y hy => NNReal.coe_nonneg _) hxS₀).trans
        (le_max_left _ _)

private theorem forcePairing_phaseGradP_eq_phaseP_gradient {d : ℕ}
    (a : Phase d → ℝ) (ha : ContDiff ℝ 1 a) (x : Phase d) :
    GKEK.gradP (fun z => a z.2) (0,x) = Phase.p (gradient a x) := by
  ext i
  have h := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
    a ha x 0 (EuclideanSpace.single i 1)
  have hfd : fderiv ℝ a x (Phase.mk 0 (EuclideanSpace.single i 1)) =
      inner ℝ (EuclideanSpace.single i 1)
        (GKEK.gradP (fun z => a z.2) (0,x)) := by
    simpa using h
  calc
    (GKEK.gradP (fun z => a z.2) (0,x)) i =
        inner ℝ (EuclideanSpace.single i 1)
          (GKEK.gradP (fun z => a z.2) (0,x)) := by
            rw [EuclideanSpace.inner_single_left]
            simp
    _ = fderiv ℝ a x (Phase.mk 0 (EuclideanSpace.single i 1)) := hfd.symm
    _ = inner ℝ (gradient a x) (Phase.mk 0 (EuclideanSpace.single i 1)) := by
          exact (inner_gradient_left (𝕜 := ℝ) (f := a) (x := x)
            (y := Phase.mk 0 (EuclideanSpace.single i 1))).symm
    _ = (Phase.p (gradient a x)) i := by
          rw [WithLp.prod_inner_apply]
          simp [Phase.mk, Phase.p, real_inner_comm, EuclideanSpace.inner_single_left]

private theorem forcePairing_inner_gradient_fderiv {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x v : E) :
    inner ℝ v (gradient f x) = fderiv ℝ f x v := by
  calc
    inner ℝ v (gradient f x) = inner ℝ (gradient f x) v := real_inner_comm _ _
    _ = fderiv ℝ f x v :=
      inner_gradient_left (𝕜 := ℝ) (f := f) (x := x) (y := v)

private theorem forcePairing_continuous_phaseGradP {d : ℕ} (g : Phase d → ℝ)
    (hg : ContDiff ℝ 1 g) : Continuous (fun x => GKEK.gradP (fun z => g z.2) (0,x)) := by
  have hp : Continuous (Phase.p : Phase d → Pos d) := by
    change Continuous ((Prod.snd : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
    exact continuous_snd.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
  have heq : (fun x => GKEK.gradP (fun z => g z.2) (0,x)) =
      fun x => Phase.p (gradient g x) := by
    funext x
    exact forcePairing_phaseGradP_eq_phaseP_gradient g (hg.of_le (by norm_num)) x
  rw [heq]
  exact hp.comp (hg.continuous_gradient (by norm_num))

private theorem forcePairing_phaseGradP_continuous_test {d : ℕ} (a : Phase d → ℝ)
    (ha : GKEK.IsPhaseTest a) : Continuous (fun x => GKEK.gradP (fun z => a z.2) (0,x)) :=
  forcePairing_continuous_phaseGradP a (ha.1.of_le (by norm_num))

private theorem forcePairing_phaseGradP_zero_of_notMem_tsupport {d : ℕ}
    (a : Phase d → ℝ) (_ha : GKEK.IsPhaseTest a) (x : Phase d)
    (hx : x ∉ tsupport a) : GKEK.gradP (fun z => a z.2) (0,x) = 0 := by
  have hloc : a =ᶠ[𝓝 x] fun _ : Phase d => 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  have hlocP : (fun p : Pos d => a (Phase.mk x.q p)) =ᶠ[𝓝 x.p] fun _ => 0 := by
    have hcont : Continuous (fun p : Pos d => Phase.mk x.q p) := by
      let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
      change Continuous (e.symm ∘ fun p : Pos d => (x.q,p))
      exact e.symm.continuous.comp (continuous_const.prodMk continuous_id)
    filter_upwards [hloc.comp_tendsto hcont.continuousAt]
      with p hp
    exact hp
  change gradient (fun p : Pos d => a (Phase.mk x.q p)) x.p = 0
  rw [hlocP.gradient_eq]
  simp

private theorem forcePairing_integral_by_parts {d : ℕ}
    (D : Set (Phase d)) (hD : IsOpen D) (U : Pos d → ℝ)
    (hU : LocallyLipschitzOn (GKEK.projQ D) U)
    (a g : Phase d → ℝ) (ha : GKEK.IsPhaseTest a)
    (haD : tsupport a ⊆ D) (hg : ContDiff ℝ ∞ g) :
    Integrable (fun x => a x * inner ℝ (gradient U x.q)
      (GKEK.gradP (fun z => g z.2) (0,x))) volume ∧
      Integrable (fun x => g x * inner ℝ (gradient U x.q)
        (GKEK.gradP (fun z => a z.2) (0,x))) volume ∧
      (∫ x, a x * inner ℝ (gradient U x.q)
        (GKEK.gradP (fun z => g z.2) (0,x)) ∂volume) =
        -∫ x, g x * inner ℝ (gradient U x.q)
          (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume := by
  classical
  let K : Set (Phase d) := tsupport a
  have hK : IsCompact K := by
    exact ha.2.isCompact
  have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous ((Prod.fst : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
    exact continuous_fst.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
  have hqK : IsCompact (GKEK.projQ K) := by
    change IsCompact (Phase.q '' K)
    exact hK.image hqcont
  have hqKD : GKEK.projQ K ⊆ GKEK.projQ D := by
    rintro q ⟨x, hx, rfl⟩
    exact ⟨x, haD hx, rfl⟩
  obtain ⟨CU, hCU0, hCU⟩ := forcePairing_gradient_bounded_on_compact U
    (GKEK.projQ D) (forcePairing_projQ_isOpen D hD) hU (GKEK.projQ K) hqK hqKD
  have hgradUmeas : Measurable (fun x : Phase d => gradient U x.q) := by
    exact (TauCeti.measurable_gradient U).comp hqcont.measurable
  have hGradPg : Continuous (fun x => GKEK.gradP (fun z => g z.2) (0,x)) :=
    forcePairing_continuous_phaseGradP g (hg.of_le (by norm_num))
  have hGradPa : Continuous (fun x => GKEK.gradP (fun z => a z.2) (0,x)) :=
    forcePairing_phaseGradP_continuous_test a ha
  obtain ⟨Ca, hCa0, hCa⟩ := forcePairing_continuousOn_norm_bound hK a
    ha.1.continuous.continuousOn
  obtain ⟨Cg, hCg0, hCg⟩ := forcePairing_continuousOn_norm_bound hK
    (fun x => GKEK.gradP (fun z => g z.2) (0,x)) hGradPg.continuousOn
  obtain ⟨Cga, hCga0, hCga⟩ := forcePairing_continuousOn_norm_bound hK g
    hg.continuous.continuousOn
  obtain ⟨Cpa, hCpa0, hCpa⟩ := forcePairing_continuousOn_norm_bound hK
    (fun x => GKEK.gradP (fun z => a z.2) (0,x)) hGradPa.continuousOn
  have hA : Integrable (fun x => a x * inner ℝ (gradient U x.q)
      (GKEK.gradP (fun z => g z.2) (0,x))) volume := by
    refine forcePairing_integrable_of_compact_zero_support volume _ K hK ?_ ?_ ?_
    · intro x hx
      have hax : a x = 0 := by
        have hloc := notMem_tsupport_iff_eventuallyEq.mp hx
        simpa using hloc.self_of_nhds
      simp [hax]
    · exact ha.1.continuous.measurable.mul
        (hgradUmeas.inner hGradPg.measurable) |>.aestronglyMeasurable
    · refine ⟨Ca * (CU * Cg), mul_nonneg hCa0 (mul_nonneg hCU0 hCg0), ?_⟩
      intro x hx
      calc
        ‖a x * inner ℝ (gradient U x.q)
            (GKEK.gradP (fun z => g z.2) (0,x))‖ =
            ‖a x‖ * ‖inner ℝ (gradient U x.q)
              (GKEK.gradP (fun z => g z.2) (0,x))‖ := norm_mul _ _
        _ ≤ Ca * (CU * Cg) := by
          exact mul_le_mul (hCa x hx)
            ((norm_inner_le_norm _ _).trans
              (mul_le_mul (hCU x.q ⟨x, hx, rfl⟩) (hCg x hx)
                (norm_nonneg _) hCU0)) (norm_nonneg _) hCa0
  have hB : Integrable (fun x => g x * inner ℝ (gradient U x.q)
      (GKEK.gradP (fun z => a z.2) (0,x))) volume := by
    refine forcePairing_integrable_of_compact_zero_support volume _ K hK ?_ ?_ ?_
    · intro x hx
      simp [forcePairing_phaseGradP_zero_of_notMem_tsupport a ha x hx]
    · exact hg.continuous.measurable.mul
        (hgradUmeas.inner hGradPa.measurable) |>.aestronglyMeasurable
    · refine ⟨Cga * (CU * Cpa), mul_nonneg hCga0 (mul_nonneg hCU0 hCpa0), ?_⟩
      intro x hx
      calc
        ‖g x * inner ℝ (gradient U x.q)
            (GKEK.gradP (fun z => a z.2) (0,x))‖ =
            ‖g x‖ * ‖inner ℝ (gradient U x.q)
              (GKEK.gradP (fun z => a z.2) (0,x))‖ := norm_mul _ _
        _ ≤ Cga * (CU * Cpa) := by
          exact mul_le_mul (hCga x hx)
            ((norm_inner_le_norm _ _).trans
              (mul_le_mul (hCU x.q ⟨x, hx, rfl⟩) (hCpa x hx)
                (norm_nonneg _) hCU0)) (norm_nonneg _) hCga0
  let toPhase : Pos d × Pos d → Phase d := fun z => Phase.mk z.1 z.2
  have hmp : MeasurePreserving toPhase (volume.prod volume) (volume : Measure (Phase d)) := by
    change MeasurePreserving (WithLp.toLp 2) (volume : Measure (Pos d × Pos d)) volume
    simpa only [← Measure.volume_eq_prod] using WithLp.volume_preserving_toLp (Pos d) (Pos d)
  have hemb : MeasurableEmbedding toPhase := by
    change MeasurableEmbedding (WithLp.toLp 2)
    exact (MeasurableEquiv.toLp 2 (Pos d × Pos d)).measurableEmbedding
  have hAprod : Integrable (fun z : Pos d × Pos d =>
      a (toPhase z) * inner ℝ (gradient U (toPhase z).q)
        (GKEK.gradP (fun z => g z.2) (0,toPhase z))) (volume.prod volume) :=
    (hmp.integrable_comp_emb hemb).mpr hA
  have hBprod : Integrable (fun z : Pos d × Pos d =>
      g (toPhase z) * inner ℝ (gradient U (toPhase z).q)
        (GKEK.gradP (fun z => a z.2) (0,toPhase z))) (volume.prod volume) :=
    (hmp.integrable_comp_emb hemb).mpr hB
  have hfiber (q : Pos d) :
      ∫ p, a (Phase.mk q p) * inner ℝ (gradient U q)
        (gradient (fun p => g (Phase.mk q p)) p) ∂volume =
      -∫ p, g (Phase.mk q p) * inner ℝ (gradient U q)
        (gradient (fun p => a (Phase.mk q p)) p) ∂volume := by
    let aq : Pos d → ℝ := fun p => a (Phase.mk q p)
    let gq : Pos d → ℝ := fun p => g (Phase.mk q p)
    have hqCD : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk q p) := by
      let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
      change ContDiff ℝ ∞ (e.symm ∘ fun p : Pos d => (q,p))
      exact e.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)
    have haq : ContDiff ℝ ∞ aq := ha.1.comp hqCD
    have hgq : ContDiff ℝ ∞ gq := hg.comp hqCD
    have hpcont : Continuous (Phase.p : Phase d → Pos d) := by
      change Continuous ((Prod.snd : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
      exact continuous_snd.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
    have hpa : IsCompact (Phase.p '' tsupport a) := ha.2.isCompact.image hpcont
    have hsa : HasCompactSupport aq := by
      change IsCompact (tsupport aq)
      exact hpa.of_isClosed_subset (isClosed_tsupport aq) <| by
        change closure (Function.support aq) ⊆ Phase.p '' tsupport a
        apply closure_minimal _ hpa.isClosed
        rintro p hp
        exact ⟨Phase.mk q p, subset_tsupport a (Function.mem_support.mp hp), rfl⟩
    have hsaDeriv : HasCompactSupport (fun p => fderiv ℝ aq p (gradient U q)) :=
      hsa.fderiv_apply (𝕜 := ℝ) (gradient U q)
    have hderiva : Continuous (fun p => fderiv ℝ aq p (gradient U q)) :=
      (haq.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hderivg : Continuous (fun p => fderiv ℝ gq p (gradient U q)) :=
      (hgq.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hfdg : Integrable
        (fun p => fderiv ℝ gq p (gradient U q) * aq p) volume :=
      (hderivg.mul haq.continuous).integrable_of_hasCompactSupport hsa.mul_left
    have hfgd : Integrable
        (fun p => gq p * fderiv ℝ aq p (gradient U q)) volume :=
      (hgq.continuous.mul hderiva).integrable_of_hasCompactSupport hsaDeriv.mul_left
    have hfg : Integrable (fun p => gq p * aq p) volume :=
      (hgq.continuous.mul haq.continuous).integrable_of_hasCompactSupport hsa.mul_left
    have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := gq) (g := aq) (v := gradient U q) (μ := volume)
      hfdg hfgd hfg
      (fun p hp => hgq.differentiable (by norm_num) p)
      (fun p hp => haq.differentiable (by norm_num) p)
    have hcommA : ∫ p, gq p * fderiv ℝ aq p (gradient U q) ∂volume =
        ∫ p, fderiv ℝ aq p (gradient U q) * gq p ∂volume := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun p => by ring
    have hcommB : ∫ p, fderiv ℝ gq p (gradient U q) * aq p ∂volume =
        ∫ p, aq p * fderiv ℝ gq p (gradient U q) ∂volume := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun p => by ring
    have hparts' : ∫ p, aq p * fderiv ℝ gq p (gradient U q) ∂volume =
        -∫ p, fderiv ℝ aq p (gradient U q) * gq p ∂volume := by
      rw [← hcommB, ← hcommA]
      linarith [hparts]
    calc
      ∫ p, aq p * inner ℝ (gradient U q) (gradient gq p) ∂volume =
          ∫ p, aq p * fderiv ℝ gq p (gradient U q) ∂volume := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun p => by
              exact congrArg (fun r : ℝ => aq p * r)
                (forcePairing_inner_gradient_fderiv gq p (gradient U q))
      _ = -∫ p, fderiv ℝ aq p (gradient U q) * gq p ∂volume := hparts'
      _ = -∫ p, gq p * inner ℝ (gradient U q) (gradient aq p) ∂volume := by
            congr 1
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun p => by
              calc
                fderiv ℝ aq p (gradient U q) * gq p =
                    gq p * fderiv ℝ aq p (gradient U q) := by ring
                _ = gq p * inner ℝ (gradient U q) (gradient aq p) := by
                    rw [← forcePairing_inner_gradient_fderiv aq p (gradient U q)]
  have hphaseA :
      (∫ x, a x * inner ℝ (gradient U x.q)
        (GKEK.gradP (fun z => g z.2) (0,x)) ∂volume) =
      ∫ q, ∫ p, a (Phase.mk q p) * inner ℝ (gradient U q)
        (gradient (fun p => g (Phase.mk q p)) p) ∂volume ∂volume := by
    calc
      _ = ∫ z : Pos d × Pos d, a (toPhase z) * inner ℝ (gradient U (toPhase z).q)
            (GKEK.gradP (fun z => g z.2) (0,toPhase z)) ∂(volume.prod volume) :=
          (hmp.integral_comp hemb _).symm
      _ = _ := by
        rw [integral_prod _ hAprod]
        rfl
  refine ⟨hA, hB, ?_⟩
  rw [hphaseA]
  calc
    (∫ q, ∫ p, a (Phase.mk q p) * inner ℝ (gradient U q)
      (gradient (fun p => g (Phase.mk q p)) p) ∂volume ∂volume) =
        ∫ q, -∫ p, g (Phase.mk q p) * inner ℝ (gradient U q)
          (gradient (fun p => a (Phase.mk q p)) p) ∂volume ∂volume := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall hfiber
    _ = -∫ q, ∫ p, g (Phase.mk q p) * inner ℝ (gradient U q)
          (gradient (fun p => a (Phase.mk q p)) p) ∂volume ∂volume := by
            rw [integral_neg]
    _ = -∫ z : Pos d × Pos d, g (toPhase z) * inner ℝ (gradient U (toPhase z).q)
          (GKEK.gradP (fun z => a z.2) (0,toPhase z)) ∂(volume.prod volume) := by
            rw [integral_prod _ hBprod]
            rfl
    _ = -∫ x, g x * inner ℝ (gradient U x.q)
          (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume := by
            exact congrArg Neg.neg (hmp.integral_comp hemb
              (fun x => g x * inner ℝ (gradient U x.q)
                (GKEK.gradP (fun z => a z.2) (0,x))))

/- The identity is obtained by fiberwise momentum integration by parts and the transpose formula for
phase mollification. The potential gradient is never differentiated. -/
/-- The force commutator pairing is the difference of the two momentum-gradient pairings (the
spatial algebra step in the proof of Lemma (ca:lem:commutator)). -/
theorem forceCommutator_pairing {d : ℕ} (D : Set (Phase d)) (hD : IsOpen D)
    (U : Pos d → ℝ) (hU : LocallyLipschitzOn (GKEK.projQ D) U)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f : Phase d → ℝ) (hf : Integrable f volume)
    (hfG : Integrable (fun y => f y • gradient U y.q) volume)
    (a : Phase d → ℝ) (ha : GKEK.IsPhaseTest a)
    (haD : tsupport a ⊆ phaseδInterior D δ.1) :
    -(∫ x, a x * inner ℝ (gradient U x.q)
        (GKEK.gradP (fun z => phaseMollify φ δ f z.2) (0,x)) ∂volume) -
      (∫ y, f y * inner ℝ (gradient U y.q)
        (GKEK.gradP (fun z => phaseMollify φ δ a z.2) (0,y)) ∂volume) =
      ∫ x, inner ℝ (forceCommutator U φ δ (fun z : ℝ × Phase d => f z.2) 0 x)
        (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume := by
  let g : Phase d → ℝ := phaseMollify φ δ f
  let b : Phase d → ℝ := phaseMollify φ δ a
  let F : Phase d → Pos d := fun y => f y • gradient U y.q
  have hg : ContDiff ℝ ∞ g := by
    rw [show g = f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] phaseMollifier φ δ by
      funext x
      rfl]
    exact (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.2.contDiff_convolution_right
      (ContinuousLinearMap.mul ℝ ℝ) hf.locallyIntegrable
      (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.1
  have hpairs := forcePairing_integral_by_parts D hD U hU a g ha (by
    intro x hx
    apply haD hx
    exact Metric.mem_closedBall.mpr (by simp [δ.2.le])) hg
  have htranspose := GKEK.Internal.Cauchy.phaseMollify_gradP_pairing φ hφ δ F hfG a ha
  have hleft2 :
      (∫ y, f y * inner ℝ (gradient U y.q)
        (GKEK.gradP (fun z => b z.2) (0,y)) ∂volume) =
      ∫ y, inner ℝ (F y) (GKEK.gradP (fun z => b z.2) (0,y)) ∂volume := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      simp [F, real_inner_smul_left]
  have hforce : ∀ x : Phase d,
      forceCommutator U φ δ (fun z : ℝ × Phase d => f z.2) 0 x =
        g x • gradient U x.q - ∫ y, phaseMollifier φ δ (x-y) • F y ∂volume := by
    intro x
    change phaseMollify φ δ f x • gradient U x.q -
      ∫ y, (f y * phaseMollifier φ δ (x-y)) • gradient U y.q ∂volume = _
    rw [show phaseMollify φ δ f x = g x by rfl]
    apply congrArg (fun v : Pos d => g x • gradient U x.q - v)
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      simp [F, smul_smul, mul_comm]
  calc
    -(∫ x, a x * inner ℝ (gradient U x.q)
        (GKEK.gradP (fun z => g z.2) (0,x)) ∂volume) -
      (∫ y, f y * inner ℝ (gradient U y.q)
        (GKEK.gradP (fun z => b z.2) (0,y)) ∂volume) =
      (∫ x, g x * inner ℝ (gradient U x.q)
        (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume) -
      (∫ y, inner ℝ (F y) (GKEK.gradP (fun z => b z.2) (0,y)) ∂volume) := by
        rw [hpairs.2.2, hleft2]
        ring
    _ = (∫ x, inner ℝ (g x • gradient U x.q)
          (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume) -
        (∫ x, inner ℝ (∫ y, phaseMollifier φ δ (x-y) • F y ∂volume)
          (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume) := by
          rw [← htranspose.2]
          congr 1
          · apply integral_congr_ae
            exact Filter.Eventually.of_forall fun x => by simp [real_inner_smul_left]
    _ = ∫ x, inner ℝ
          (g x • gradient U x.q - ∫ y, phaseMollifier φ δ (x-y) • F y ∂volume)
          (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume := by
          rw [← integral_sub
            (hpairs.2.1.congr (Filter.Eventually.of_forall fun x => by
              simp [real_inner_smul_left])) htranspose.1]
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun x =>
            (inner_sub_left _ _ _).symm
    _ = ∫ x, inner ℝ
          (forceCommutator U φ δ (fun z : ℝ × Phase d => f z.2) 0 x)
          (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun x =>
            congrArg (fun v : Pos d => inner ℝ v
              (GKEK.gradP (fun z => a z.2) (0,x))) (hforce x).symm

end GKEK.Internal.Cauchy

end
