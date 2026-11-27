/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionStripConstruction
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionStrongTimeContinuity
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionUniqueness
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionAdjointAndRepresentatives

/-! # Global kinetic Cauchy evolution -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Laplacian

namespace GKEK.Internal.Wells

private instance cauchyGlobalEvolutionGibbsSFinite {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) : SFinite (GKEK.gibbs U ε) := by
  dsimp [GKEK.gibbs]
  infer_instance

private theorem cauchyGlobalEvolution_finiteData {d : ℕ}
    (T : ℝ) (_hT : 0 < T) (f : GKEK.Phase d → ℝ)
    (g : ℝ × GKEK.Phase d → ℝ) (κ : GKEK.Phase d → ℝ)
    (hf_bound : GKEK.EssentiallyBoundedOn volume Set.univ f)
    (hg_bound : GKEK.EssentiallyBoundedOn volume
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) g)
    (hκ_bound : GKEK.EssentiallyBoundedOn volume Set.univ κ)
    (hκ_nonneg : ∀ᵐ x ∂volume, 0 ≤ κ x) :
    GKEK.IsBoundedKineticCauchyData T f g κ := by
  refine ⟨hf_bound, ?_, hκ_bound, hκ_nonneg⟩
  unfold GKEK.EssentiallyBoundedOn at *
  apply hg_bound.mono_measure
  apply Measure.restrict_mono_set volume
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  exact ⟨ht.1, hx⟩

private theorem cauchyGlobalEvolution_finiteExists {d : ℕ}
    (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U)
    (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ)
    (hf_bound : GKEK.EssentiallyBoundedOn volume Set.univ f)
    (hg_bound : GKEK.EssentiallyBoundedOn volume
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) g)
    (hκ_bound : GKEK.EssentiallyBoundedOn volume Set.univ κ)
    (hκ_nonneg : ∀ᵐ x ∂volume, 0 ≤ κ x)
    (T : ℝ) (hT : 0 < T) (direction : GKEK.KineticOperatorDirection) :
    ∃ u : ℝ → GKEK.Phase d → ℝ,
      ∃ uCont : ℝ × GKEK.Phase d → ℝ,
        GKEK.IsKineticCauchySolution direction U γ ε T f g κ u ∧
        ContinuousOn uCont (Set.Ioc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) ∧
        ∀ t, 0 < t → t ≤ T →
          (fun x => uCont (t, x)) =ᵐ[volume] u t := by
  have hdata := cauchyGlobalEvolution_finiteData T hT f g κ
    hf_bound hg_bound hκ_bound hκ_nonneg
  have hPackage :=
    (GKEK.Internal.Cauchy.pdeKineticEvolutionAdjointAndRepresentatives
      hd U γ ε hγ hε hLip).2.2.2.2.2.1 T hT hU0 hConf f g κ hdata direction
  rcases hPackage with ⟨u, G, H, uCont, hu, _, _, _, _, _, _, _, _, _, _, _, hCont,
    hContAE, _⟩
  exact ⟨u, uCont, hu, hCont, hContAE⟩

private theorem cauchyGlobalEvolution_measurableOnUniv {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (f : α → β)
    (hf : GKEK.MeasurableOnDomain Set.univ f) : Measurable f := by
  change Measurable (fun x : {x // x ∈ (Set.univ : Set α)} => f x.1) at hf
  have he : Measurable
      (fun x : α => (⟨x, Set.mem_univ x⟩ : {x // x ∈ (Set.univ : Set α)})) := by
    fun_prop
  change Measurable ((fun y : {x // x ∈ (Set.univ : Set α)} => f y.1) ∘
    (fun x : α => (⟨x, Set.mem_univ x⟩ : {x // x ∈ (Set.univ : Set α)})))
  exact hf.comp he

private theorem cauchyGlobalEvolution_volumeAbsolutelyContinuousGibbs {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ)
    (hLip : LocallyLipschitz U) : volume ≪ GKEK.gibbs U ε := by
  have hρ : AEMeasurable
      (fun x : GKEK.Phase d => ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) volume := by
    have hU : Continuous U := hLip.continuous
    have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.continuous_fst 2 _ _
    have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.continuous_snd 2 _ _
    have hham : Continuous (GKEK.ham U) := by
      unfold GKEK.ham
      exact (hU.comp hq).add (((continuous_norm.comp hp).pow 2).div_const 2)
    have hρcont : Continuous (fun x : GKEK.Phase d =>
        ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) :=
      ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (hham.neg.div_const ε))
    exact hρcont.measurable.aemeasurable
  have hρpos : ∀ᵐ x ∂volume,
      ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)) ≠ 0 := by
    filter_upwards with x
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.exp_pos _
  have h := MeasureTheory.withDensity_absolutelyContinuous' hρ hρpos
  simpa [GKEK.gibbs] using h

private theorem cauchyGlobalEvolution_productAE {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    (F : α × β → ℝ) (v : α → β → ℝ)
    (hF : Measurable F)
    (hv : AEStronglyMeasurable (Function.uncurry v) (μ.prod ν))
    (hSlice : ∀ᵐ a ∂μ, F ∘ (fun b => (a, b)) =ᵐ[ν] v a) :
    Function.uncurry (fun a b => F (a, b)) =ᵐ[μ.prod ν] Function.uncurry v := by
  let vM := AEStronglyMeasurable.mk (Function.uncurry v) hv
  have hvM : Measurable vM := hv.measurable_mk
  have hvAE : Function.uncurry v =ᵐ[μ.prod ν] vM := hv.ae_eq_mk
  have hvSection := MeasureTheory.Measure.ae_ae_eq_curry_of_prod hvAE
  have hsections : ∀ᵐ a ∂μ,
      F ∘ (fun b => (a, b)) =ᵐ[ν] (fun b => vM (a, b)) := by
    filter_upwards [hSlice, hvSection] with a hFa hVa
    change v a =ᵐ[ν] (fun b => vM (a, b)) at hVa
    exact hFa.trans hVa
  have hEqMeas : MeasurableSet {z : α × β | F z = vM z} :=
    measurableSet_eq_fun hF hvM
  have hEq := (MeasureTheory.Measure.ae_prod_iff_ae_ae hEqMeas).2 hsections
  filter_upwards [hEq, hvAE] with z hFz hvz
  exact hFz.trans hvz.symm

private theorem cauchyGlobalEvolution_volumeProdRestrict {d : ℕ} (I : Set ℝ) :
    (volume.restrict I).prod (volume : Measure (GKEK.Phase d)) =
      (volume : Measure (ℝ × GKEK.Phase d)).restrict
        (I ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
  have h := Measure.prod_restrict (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (GKEK.Phase d))) I Set.univ
  simpa only [Measure.restrict_univ, ← Measure.volume_eq_prod ℝ (GKEK.Phase d)] using h

private theorem cauchyGlobalEvolution_weakGradientCongr {d : ℕ}
    (D : Set (ℝ × GKEK.Phase d))
    (u v : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hEq : u =ᵐ[volume.restrict D] v)
    (hV : GKEK.HasWeakMomentumGradientSpacetimeOn D v G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn D u G := by
  rcases hV with ⟨hDopen, hGmeas, hVloc, hGloc, hIBP⟩
  refine ⟨hDopen, hGmeas, ?_, hGloc, ?_⟩
  · intro K hK hKD
    have hle : volume.restrict K ≤ volume.restrict D :=
      Measure.restrict_mono_set volume hKD
    have hEqK := (Measure.absolutelyContinuous_of_le hle).ae_eq hEq
    exact (memLp_congr_ae hEqK).mpr (hVloc K hK hKD)
  · intro φ hφ hφD i
    have hcongr : ∫ z in D, u z * GKEK.spacetimeMomentumPartial φ i z ∂volume =
        ∫ z in D, v z * GKEK.spacetimeMomentumPartial φ i z ∂volume := by
      apply integral_congr_ae
      filter_upwards [hEq] with z hz
      rw [hz]
    rw [hcongr]
    exact hIBP φ hφ hφD i

private theorem cauchyGlobalEvolution_positionPartialZeroOutside {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d)
    (hz : z ∉ tsupport ψ) :
    fderiv ℝ (fun q : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk q z.2.p))
      z.2.q (EuclideanSpace.single i 1) = 0 := by
  let f : GKEK.Pos d → ℝ := fun q => ψ (z.1, GKEK.Phase.mk q z.2.p)
  have hmap : Continuous (fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p)) := by
    change Continuous (fun q : GKEK.Pos d =>
      (z.1, WithLp.toLp (2 : ℝ≥0∞) (q, z.2.p)))
    exact continuous_const.prodMk <|
      (WithLp.prod_continuous_toLp (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d)).comp
        (continuous_id.prodMk continuous_const)
  have hslice : z.2.q ∉ tsupport f := by
    intro hq
    have hpull : z.2.q ∈
        (fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p)) ⁻¹' tsupport ψ :=
      tsupport_comp_subset_preimage ψ hmap hq
    have hmk : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
      apply WithLp.ofLp_injective
      rfl
    exact hz (by simpa [f, hmk] using hpull)
  change fderiv ℝ f z.2.q (EuclideanSpace.single i 1) = 0
  rw [fderiv_of_notMem_tsupport ℝ hslice]
  simp

private theorem cauchyGlobalEvolution_momentumPartialZeroOutside {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d)
    (hz : z ∉ tsupport ψ) : GKEK.spacetimeMomentumPartial ψ i z = 0 := by
  let f : GKEK.Pos d → ℝ := fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)
  have hmap : Continuous (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) := by
    change Continuous (fun p : GKEK.Pos d =>
      (z.1, WithLp.toLp (2 : ℝ≥0∞) (z.2.q, p)))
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

private theorem cauchyGlobalEvolution_gradientCoord {d : ℕ}
    (f : GKEK.Pos d → ℝ) (x : GKEK.Pos d) (i : Fin d) :
    fderiv ℝ f x (EuclideanSpace.single i 1) = gradient f x i := by
  calc
    fderiv ℝ f x (EuclideanSpace.single i 1) =
        inner ℝ (gradient f x) (EuclideanSpace.single i 1) :=
      (inner_gradient_left (f := f) (x := x)
        (y := EuclideanSpace.single i (1 : ℝ))).symm
    _ = gradient f x i := by
      rw [EuclideanSpace.inner_single_right]
      simp

private theorem cauchyGlobalEvolution_gradPZeroOutside {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport ψ) : GKEK.gradP ψ z = 0 := by
  ext i
  have hcoord : GKEK.spacetimeMomentumPartial ψ i z = GKEK.gradP ψ z i :=
    cauchyGlobalEvolution_gradientCoord
      (fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p i
  rw [← hcoord]
  exact cauchyGlobalEvolution_momentumPartialZeroOutside ψ z i hz

private theorem cauchyGlobalEvolution_gradQZeroOutside {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport ψ) : GKEK.gradQ ψ z = 0 := by
  ext i
  have hcoord :
      fderiv ℝ (fun q : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk q z.2.p))
        z.2.q (EuclideanSpace.single i 1) = GKEK.gradQ ψ z i :=
    cauchyGlobalEvolution_gradientCoord
      (fun q => ψ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q i
  rw [← hcoord]
  exact cauchyGlobalEvolution_positionPartialZeroOutside ψ z i hz

private theorem cauchyGlobalEvolution_lapPSum {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (z : ℝ × GKEK.Phase d) :
    GKEK.lapP ψ z = ∑ i : Fin d,
      GKEK.spacetimeMomentumPartial
        (fun y => GKEK.spacetimeMomentumPartial ψ i y) i z := by
  let f : GKEK.Pos d → ℝ := fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)
  have hmap : ContDiff ℝ ∞ (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) := by
    have hphase : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
      change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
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

private theorem cauchyGlobalEvolution_momentumPartialSupport {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (i : Fin d) :
    tsupport (GKEK.spacetimeMomentumPartial ψ i) ⊆ tsupport ψ := by
  change closure (Function.support (GKEK.spacetimeMomentumPartial ψ i)) ⊆ tsupport ψ
  apply closure_minimal _ (isClosed_tsupport (f := ψ))
  intro z hz
  by_contra hnot
  have hzero := cauchyGlobalEvolution_momentumPartialZeroOutside ψ z i hnot
  have hne : GKEK.spacetimeMomentumPartial ψ i z ≠ 0 := by
    simpa [Function.mem_support] using hz
  exact hne hzero

private theorem cauchyGlobalEvolution_lapPZeroOutside {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (z : ℝ × GKEK.Phase d) (hz : z ∉ tsupport ψ) : GKEK.lapP ψ z = 0 := by
  rw [cauchyGlobalEvolution_lapPSum ψ hψ z]
  apply Finset.sum_eq_zero
  intro i hi
  apply cauchyGlobalEvolution_momentumPartialZeroOutside
  intro hm
  exact hz (cauchyGlobalEvolution_momentumPartialSupport ψ i hm)

private theorem cauchyGlobalEvolution_dTZeroOutside {d : ℕ}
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

private theorem cauchyGlobalEvolution_testOperatorZeroOutside {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (γ ε : ℝ) (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (z : ℝ × GKEK.Phase d) (hz : z ∉ tsupport ψ) :
    GKEK.gibbsAdjointTestOperator direction U γ ε ψ z = 0 := by
  cases direction <;>
    simp [GKEK.gibbsAdjointTestOperator, GKEK.adjOp, GKEK.generator,
      cauchyGlobalEvolution_gradPZeroOutside ψ z hz,
      cauchyGlobalEvolution_gradQZeroOutside ψ z hz,
      cauchyGlobalEvolution_lapPZeroOutside ψ hψ z hz]

private theorem cauchyGlobalEvolution_operatorCongrAt {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (γ ε : ℝ) (φ ψ : ℝ × GKEK.Phase d → ℝ)
    (z : ℝ × GKEK.Phase d) (hlocal : φ =ᶠ[𝓝 z] ψ) :
    GKEK.dT φ z = GKEK.dT ψ z ∧
      GKEK.gibbsAdjointTestOperator direction U γ ε φ z =
        GKEK.gibbsAdjointTestOperator direction U γ ε ψ z := by
  have htime : (fun t : ℝ => φ (t, z.2)) =ᶠ[𝓝 z.1]
      (fun t => ψ (t, z.2)) := by
    exact hlocal.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
  have hqmap : Continuous (fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p)) := by
    change Continuous (fun q : GKEK.Pos d =>
      (z.1, WithLp.toLp (2 : ℝ≥0∞) (q, z.2.p)))
    exact continuous_const.prodMk <|
      (WithLp.prod_continuous_toLp (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d)).comp
        (continuous_id.prodMk continuous_const)
  have hq : (fun q : GKEK.Pos d => φ (z.1, GKEK.Phase.mk q z.2.p)) =ᶠ[𝓝 z.2.q]
      (fun q => ψ (z.1, GKEK.Phase.mk q z.2.p)) :=
    hlocal.comp_tendsto hqmap.continuousAt
  have hpmap : Continuous (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) := by
    change Continuous (fun p : GKEK.Pos d =>
      (z.1, WithLp.toLp (2 : ℝ≥0∞) (z.2.q, p)))
    exact continuous_const.prodMk <|
      (WithLp.prod_continuous_toLp (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d)).comp
        (continuous_const.prodMk continuous_id)
  have hp : (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) =ᶠ[𝓝 z.2.p]
      (fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)) :=
    hlocal.comp_tendsto hpmap.continuousAt
  have hgradQ : GKEK.gradQ φ z = GKEK.gradQ ψ z := by
    ext i
    change gradient (fun q => φ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q i =
      gradient (fun q => ψ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q i
    rw [← cauchyGlobalEvolution_gradientCoord
      (fun q => φ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q i,
      ← cauchyGlobalEvolution_gradientCoord
        (fun q => ψ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q i,
      hq.fderiv_eq]
  have hgradP : GKEK.gradP φ z = GKEK.gradP ψ z := by
    ext i
    change gradient (fun p => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p i =
      gradient (fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p i
    rw [← cauchyGlobalEvolution_gradientCoord
      (fun p => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p i,
      ← cauchyGlobalEvolution_gradientCoord
        (fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p i,
      hp.fderiv_eq]
  have hlapP : GKEK.lapP φ z = GKEK.lapP ψ z := by
    change Δ (fun p => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p =
      Δ (fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p
    exact (InnerProductSpace.laplacian_congr_nhds hp).self_of_nhds
  constructor
  · change deriv (fun t => φ (t, z.2)) z.1 = deriv (fun t => ψ (t, z.2)) z.1
    exact htime.deriv_eq
  · cases direction <;>
      simp [GKEK.gibbsAdjointTestOperator, GKEK.adjOp, GKEK.generator,
        hgradQ, hgradP, hlapP]

private theorem cauchyGlobalEvolution_cutoffTest {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (γ ε T₁ T₂ : ℝ) (hT₂ : 0 < T₂) (hT : T₂ < T₁)
    (ψ : ℝ × GKEK.Phase d → ℝ)
    (hψ : GKEK.IsFiniteStripCauchyTest T₂ ψ) :
    ∃ φ : ℝ × GKEK.Phase d → ℝ,
      GKEK.IsFiniteStripCauchyTest T₁ φ ∧
      (∀ z, z.1 ∈ Set.Ioo 0 T₂ →
        φ z = ψ z ∧ GKEK.dT φ z = GKEK.dT ψ z ∧
          GKEK.gibbsAdjointTestOperator direction U γ ε φ z =
            GKEK.gibbsAdjointTestOperator direction U γ ε ψ z) ∧
      (∀ z, T₂ ≤ z.1 →
        φ z = 0 ∧ GKEK.dT φ z = 0 ∧
          GKEK.gibbsAdjointTestOperator direction U γ ε φ z = 0) ∧
      ∀ x, φ (0, x) = ψ (0, x) := by
  classical
  let P : Set ℝ := Prod.fst '' tsupport ψ
  have hPcompact : IsCompact P := hψ.1.2.image continuous_fst
  have hPclosed : IsClosed P := hPcompact.isClosed
  have hTnot : T₂ ∉ P := by
    rintro ⟨z, hz, hzt⟩
    have hzplane : z ∈ ({T₂} ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
      exact ⟨hzt, Set.mem_univ _⟩
    exact (Set.disjoint_left.mp hψ.2) hz hzplane
  obtain ⟨δ₀, hδ₀, hball⟩ :=
    Metric.isOpen_iff.mp hPclosed.isOpen_compl T₂ hTnot
  obtain ⟨r, hr⟩ := hPcompact.isBounded.subset_ball (0 : ℝ)
  let A : ℝ := max r 1
  have hApos : 0 < A := by dsimp [A]; exact lt_of_lt_of_le zero_lt_one (le_max_right r 1)
  have hPbound : P ⊆ Set.Ioo (-A) A := by
    intro t ht
    have htr := hr ht
    rw [Metric.mem_ball, dist_zero_right] at htr
    have hA : r ≤ A := le_max_left r 1
    have habs : |t| < A := lt_of_lt_of_le htr hA
    exact ⟨by rw [neg_lt_iff_pos_add]; linarith [abs_lt.mp habs], (abs_lt.mp habs).2⟩
  let δ : ℝ := min (δ₀ / 3) ((T₁ - T₂) / 3)
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min (by positivity) (by linarith)
  let b₀ : ℝ := T₂ + δ
  let b : ℝ := T₂ + 2 * δ
  let s : Set ℝ := Set.Ioo (-A - 1) b
  let K : Set ℝ := Set.Icc (-A) b₀
  have hb₀b : b₀ < b := by dsimp [b₀, b]; linarith
  have hbT : b < T₁ := by
    dsimp [b, δ]
    have := min_le_right (δ₀ / 3) ((T₁ - T₂) / 3)
    linarith
  have hKsub : K ⊆ s := by
    rintro t ⟨ht₁, ht₂⟩
    constructor <;> dsimp [b] at * <;> linarith
  obtain ⟨χ, hχcd, -, hχsupport, hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
      isOpen_Ioo isClosed_Icc hKsub
  let φ : ℝ × GKEK.Phase d → ℝ := fun z => χ z.1 * ψ z
  have hφcd : ContDiff ℝ ∞ φ := by
    dsimp [φ]
    exact (hχcd.comp contDiff_fst).mul hψ.1.1
  have hφsupportSub : tsupport φ ⊆ tsupport ψ := by
    apply closure_minimal _ (isClosed_tsupport (f := ψ))
    intro z hz
    have hzφ : φ z ≠ 0 := by simpa [Function.mem_support] using hz
    have hzψ : ψ z ≠ 0 := (mul_ne_zero_iff.mp hzφ).2
    exact subset_closure (by simpa [Function.mem_support] using hzψ)
  have hφcompact : HasCompactSupport φ := by
    exact hψ.1.2.of_isClosed_subset (isClosed_tsupport (f := φ)) hφsupportSub
  have hφsmooth : GKEK.IsSmoothCompactTimePhaseTest φ := ⟨hφcd, hφcompact⟩
  have hχoneOnK : ∀ t ∈ K, χ t = 1 := by
    intro t ht
    exact (hχone t).mp ht
  have hχzeroAfter : ∀ t, b < t → χ t = 0 := by
    intro t ht
    have htNot : t ∉ Function.support χ := by
      rw [hχsupport]
      intro hm
      exact (not_lt_of_ge ht.le) hm.2
    simpa [Function.mem_support] using htNot
  have hPgapRight : ∀ t ∈ P, T₂ < t → T₂ + δ₀ ≤ t := by
    intro t ht hgt
    by_contra hnot
    have hlt : t < T₂ + δ₀ := lt_of_not_ge hnot
    have hdist : dist t T₂ < δ₀ := by
      rw [Real.dist_eq]
      rw [abs_of_pos (sub_pos.mpr hgt)]
      linarith
    exact (hball (Metric.mem_ball.mpr hdist)) ht
  have hlocalLeft : ∀ z, z.1 ∈ P → z.1 < T₂ →
      φ =ᶠ[𝓝 z] ψ := by
    intro z hzP hzt
    have hzbound := hPbound hzP
    have hzK : z.1 ∈ Set.Ioo (-A) b₀ := by
      dsimp [b₀]
      constructor
      · exact hzbound.1
      · linarith
    have hevent : χ =ᶠ[𝓝 z.1] (fun _ => 1) := by
      filter_upwards [isOpen_Ioo.mem_nhds hzK] with t ht
      exact hχoneOnK t ⟨ht.1.le, ht.2.le⟩
    have hevent' : (fun y : ℝ × GKEK.Phase d => χ y.1) =ᶠ[𝓝 z]
        (fun _ => 1) := hevent.comp_tendsto continuous_fst.continuousAt
    filter_upwards [hevent'] with y hy
    simp [φ, hy]
  have hlocalAway : ∀ z, z.1 ∉ P → φ =ᶠ[𝓝 z] (fun _ => 0) := by
    intro z hzP
    have hz : z ∉ tsupport ψ := by
      intro hzmem
      exact hzP ⟨z, hzmem, rfl⟩
    have hzero : ψ =ᶠ[𝓝 z] (fun _ => 0) := by
      have h := hz
      rw [notMem_tsupport_iff_eventuallyEq] at h
      exact h
    filter_upwards [hzero] with y hy
    simp [φ, hy]
  have hlocalRight : ∀ z, z.1 ∈ P → T₂ ≤ z.1 →
      φ =ᶠ[𝓝 z] (fun _ => 0) := by
    intro z hzP hzt
    have hne : z.1 ≠ T₂ := by
      intro heq
      exact hTnot (by simpa [heq] using hzP)
    have hgt : T₂ < z.1 := lt_of_le_of_ne hzt hne.symm
    have hgap := hPgapRight z.1 hzP hgt
    have hgtb : b < z.1 := by
      dsimp [b, δ]
      have hδle : δ ≤ δ₀ / 3 := min_le_left _ _
      linarith
    have hevent : χ =ᶠ[𝓝 z.1] (fun _ => 0) := by
      filter_upwards [isOpen_Ioi.mem_nhds hgtb] with t ht
      exact hχzeroAfter t ht
    have hevent' : (fun y : ℝ × GKEK.Phase d => χ y.1) =ᶠ[𝓝 z]
        (fun _ => 0) := hevent.comp_tendsto continuous_fst.continuousAt
    filter_upwards [hevent'] with y hy
    simp [φ, hy]
  have hlocalInside : ∀ z, z.1 ∈ Set.Ioo 0 T₂ → φ =ᶠ[𝓝 z] ψ := by
    intro z hz
    by_cases hP : z.1 ∈ P
    · exact hlocalLeft z hP hz.2
    · have hφ0 := hlocalAway z hP
      have hψ0 : ψ =ᶠ[𝓝 z] (fun _ => 0) := by
        have hzts : z ∉ tsupport ψ := by
          intro hzmem
          exact hP ⟨z, hzmem, rfl⟩
        have h := hzts
        rw [notMem_tsupport_iff_eventuallyEq] at h
        exact h
      exact hφ0.trans hψ0.symm
  have hlocalZeroAfter : ∀ z, T₂ ≤ z.1 → φ =ᶠ[𝓝 z] (fun _ => 0) := by
    intro z hz
    by_cases hP : z.1 ∈ P
    · exact hlocalRight z hP hz
    · exact hlocalAway z hP
  have hφTimeSupport : tsupport φ ⊆ Set.Iic b ×ˢ
      (Set.univ : Set (GKEK.Phase d)) := by
    apply closure_minimal _ (isClosed_Iic.prod isClosed_univ)
    intro z hz
    have hzφ : φ z ≠ 0 := by simpa [Function.mem_support] using hz
    have hχz : χ z.1 ≠ 0 := (mul_ne_zero_iff.mp hzφ).1
    have hzχ : z.1 ∈ Function.support χ := by simpa [Function.mem_support] using hχz
    have hzs : z.1 ∈ s := by rwa [hχsupport] at hzχ
    exact ⟨le_of_lt hzs.2, Set.mem_univ _⟩
  have hφterminal : Disjoint (tsupport φ)
      ({T₁} ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    apply Set.disjoint_left.mpr
    intro z hz hzT
    have hzb : z.1 ≤ b := (hφTimeSupport hz).1
    have hzT' : z.1 = T₁ := by simpa using hzT.1
    rw [hzT'] at hzb
    exact (not_le_of_gt hbT) hzb
  have hφtest : GKEK.IsFiniteStripCauchyTest T₁ φ := ⟨hφsmooth, hφterminal⟩
  refine ⟨φ, hφtest, ?_, ?_, ?_⟩
  · intro z hz
    have hloc := hlocalInside z hz
    have hcongr := cauchyGlobalEvolution_operatorCongrAt direction U γ ε φ ψ z hloc
    have hval : φ z = ψ z := hloc.self_of_nhds
    exact ⟨hval, hcongr.1, hcongr.2⟩
  · intro z hzt
    have hloc := hlocalZeroAfter z hzt
    have hzero : φ z = 0 := hloc.self_of_nhds
    have hzout : z ∉ tsupport φ := by
      have h := hloc
      rw [notMem_tsupport_iff_eventuallyEq]
      exact h
    exact ⟨hzero, cauchyGlobalEvolution_dTZeroOutside φ z hzout,
      cauchyGlobalEvolution_testOperatorZeroOutside direction U γ ε φ hφcd z hzout⟩
  · intro x
    by_cases hP : (0 : ℝ) ∈ P
    · exact (hlocalLeft (0, x) hP hT₂).self_of_nhds
    · have hφ0 := hlocalAway (0, x) hP
      have hψ0 : ψ =ᶠ[𝓝 (0, x)] (fun _ => 0) := by
        have hzts : (0, x) ∉ tsupport ψ := by
          intro hzmem
          exact hP ⟨(0, x), hzmem, rfl⟩
        have h := hzts
        rw [notMem_tsupport_iff_eventuallyEq] at h
        exact h
      exact hφ0.trans hψ0.symm |>.self_of_nhds

private theorem cauchyGlobalEvolution_restrict {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (γ ε T₁ T₂ : ℝ) (hT₂ : 0 < T₂) (hT : T₂ ≤ T₁)
    (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (h : GKEK.IsKineticCauchySolution direction U γ ε T₁ f g κ u) :
    GKEK.IsKineticCauchySolution direction U γ ε T₂ f g κ u := by
  have hT₁ : 0 < T₁ := lt_of_lt_of_le hT₂ hT
  have hData₁ := h.data.2
  have hData₂ : GKEK.IsBoundedKineticCauchyData T₂ f g κ := by
    refine ⟨hData₁.1, ?_, hData₁.2.2.1, hData₁.2.2.2⟩
    unfold GKEK.EssentiallyBoundedOn at *
    apply hData₁.2.1.mono_measure
    apply Measure.restrict_mono_set volume
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨⟨ht.1, lt_of_lt_of_le ht.2 hT⟩, hx⟩
  have hIccSub :
      Set.Icc 0 T₂ ×ˢ (Set.univ : Set (GKEK.Phase d)) ⊆
        Set.Icc 0 T₁ ×ˢ (Set.univ : Set (GKEK.Phase d)) := by
    rintro z ⟨ht, hx⟩
    exact ⟨⟨ht.1, le_trans ht.2 hT⟩, hx⟩
  have hBounded₂ : GKEK.EssentiallyBoundedOn volume
      (Set.Icc 0 T₂ ×ˢ (Set.univ : Set (GKEK.Phase d))) (Function.uncurry u) := by
    unfold GKEK.EssentiallyBoundedOn at *
    exact h.bounded.mono_measure (Measure.restrict_mono_set volume hIccSub)
  have htimeLe : volume.restrict (Set.Ioo 0 T₂) ≤ volume.restrict (Set.Ioo 0 T₁) :=
    Measure.restrict_mono_set volume (by
      intro t ht
      exact ⟨ht.1, lt_of_lt_of_le ht.2 hT⟩)
  have hprodLe : (volume.restrict (Set.Ioo 0 T₂)).prod (GKEK.gibbs U ε) ≤
      (volume.restrict (Set.Ioo 0 T₁)).prod (GKEK.gibbs U ε) :=
    Measure.prod_mono htimeLe le_rfl
  rcases h.graph with ⟨G, hUmem, hGmem, hGweak⟩
  rcases hGweak with ⟨hDopen, hGmeas, hUloc, hGloc, hGweak⟩
  let D₁ : Set (ℝ × GKEK.Phase d) := Set.Ioo 0 T₁ ×ˢ Set.univ
  let D₂ : Set (ℝ × GKEK.Phase d) := Set.Ioo 0 T₂ ×ˢ Set.univ
  have hDsub : D₂ ⊆ D₁ := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨⟨ht.1, lt_of_lt_of_le ht.2 hT⟩, hx⟩
  have hGweak₂ :
      GKEK.HasWeakMomentumGradientSpacetimeOn D₂ (Function.uncurry u) G := by
    refine ⟨isOpen_Ioo.prod isOpen_univ, ?_, ?_, ?_, ?_⟩
    · exact hGmeas.mono_measure (Measure.restrict_mono_set volume hDsub)
    · intro K hK hKsub
      exact hUloc K hK (hKsub.trans hDsub)
    · intro K hK hKsub
      exact hGloc K hK (hKsub.trans hDsub)
    · intro ψ hψ hψD i
      have hBig := hGweak ψ hψ (hψD.trans hDsub) i
      have hleft :
          ∫ z in D₁, Function.uncurry u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume =
            ∫ z in D₂, Function.uncurry u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume := by
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
          (μ := volume) (s := D₂) (t := D₁) (isOpen_Ioo.prod isOpen_univ).measurableSet
        · exact hDsub
        · intro z hz
          have hztest : z ∉ tsupport ψ := fun hm => hz.2 (hψD hm)
          rw [cauchyGlobalEvolution_momentumPartialZeroOutside ψ z i hztest]
          simp
      have hright :
          ∫ z in D₁, G z i * ψ z ∂volume =
            ∫ z in D₂, G z i * ψ z ∂volume := by
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
          (μ := volume) (s := D₂) (t := D₁) (isOpen_Ioo.prod isOpen_univ).measurableSet
        · exact hDsub
        · intro z hz
          have hztest : z ∉ tsupport ψ := fun hm => hz.2 (hψD hm)
          rw [image_eq_zero_of_notMem_tsupport hztest]
          simp
      rw [hleft, hright] at hBig
      exact hBig
  have hgraph₂ : GKEK.KineticCauchyGraphSpace U ε T₂ u := by
    refine ⟨G, ?_, ?_, hGweak₂⟩
    · exact hUmem.mono_measure hprodLe
    · exact hGmem.mono_measure hprodLe
  refine ⟨⟨hT₂, hData₂⟩, hBounded₂, h.initial, hgraph₂, ?_, ?_, ?_⟩
  · intro t ht
    exact h.slice_L2 t ⟨ht.1, le_trans ht.2 hT⟩
  · intro t ht
    apply Filter.Tendsto.mono_left (h.cont_L2 t ⟨ht.1, le_trans ht.2 hT⟩)
    exact nhdsWithin_mono t (Set.Icc_subset_Icc_right hT)
  · intro ψ hψ
    by_cases hEq : T₂ = T₁
    · subst T₁
      exact h.weak ψ hψ
    have hTlt : T₂ < T₁ := lt_of_le_of_ne hT hEq
    obtain ⟨φ, hφtest, hinside, hafter, hinit⟩ :=
      cauchyGlobalEvolution_cutoffTest direction U γ ε T₁ T₂ hT₂ hTlt ψ hψ
    have hWeakBig := h.weak φ hφtest
    let lhs (χ : ℝ × GKEK.Phase d → ℝ) (t : ℝ) :=
      ∫ x, u t x * (-GKEK.dT χ (t, x)
        - GKEK.gibbsAdjointTestOperator direction U γ ε χ (t, x)
        + κ x * χ (t, x)) ∂GKEK.gibbs U ε
    let rhs (χ : ℝ × GKEK.Phase d → ℝ) (t : ℝ) :=
      ∫ x, g (t, x) * χ (t, x) ∂GKEK.gibbs U ε
    have hleftOuter : (∫ t in Set.Ioo 0 T₁, lhs φ t ∂volume) =
        ∫ t in Set.Ioo 0 T₂, lhs φ t ∂volume := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (μ := volume) (s := Set.Ioo 0 T₂) (t := Set.Ioo 0 T₁) measurableSet_Ioo
      · exact Ioo_subset_Ioo_right hT
      · intro t ht
        have ht₂ : T₂ ≤ t := by
          by_contra hnot
          exact ht.2 ⟨ht.1.1, lt_of_not_ge hnot⟩
        have hzero : (fun x : GKEK.Phase d =>
            u t x * (-GKEK.dT φ (t, x)
              - GKEK.gibbsAdjointTestOperator direction U γ ε φ (t, x)
              + κ x * φ (t, x))) = fun _ => 0 := by
          funext x
          rcases hafter (t, x) ht₂ with ⟨hφ0, hdT0, hop0⟩
          simp [hdT0, hop0, hφ0]
        simp only [lhs]
        rw [hzero]
        simp
    have hleftInner : (∫ t in Set.Ioo 0 T₂, lhs φ t ∂volume) =
        ∫ t in Set.Ioo 0 T₂, lhs ψ t ∂volume := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      apply integral_congr_ae
      filter_upwards [] with x
      rcases hinside (t, x) ht with ⟨hφ, hdT, hop⟩
      simp [hφ, hdT, hop]
    have hrightOuter : (∫ t in Set.Ioo 0 T₁, rhs φ t ∂volume) =
        ∫ t in Set.Ioo 0 T₂, rhs φ t ∂volume := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (μ := volume) (s := Set.Ioo 0 T₂) (t := Set.Ioo 0 T₁) measurableSet_Ioo
      · exact Ioo_subset_Ioo_right hT
      · intro t ht
        have ht₂ : T₂ ≤ t := by
          by_contra hnot
          exact ht.2 ⟨ht.1.1, lt_of_not_ge hnot⟩
        have hzero : (fun x : GKEK.Phase d => g (t, x) * φ (t, x)) = fun _ => 0 := by
          funext x
          exact mul_eq_zero_of_right _ (hafter (t, x) ht₂).1
        simp only [rhs]
        rw [hzero]
        simp
    have hrightInner : (∫ t in Set.Ioo 0 T₂, rhs φ t ∂volume) =
        ∫ t in Set.Ioo 0 T₂, rhs ψ t ∂volume := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      apply integral_congr_ae
      filter_upwards [] with x
      exact congrArg (fun y => g (t, x) * y) (hinside (t, x) ht).1
    have hleft : (∫ t in Set.Ioo 0 T₁, lhs φ t ∂volume) =
        ∫ t in Set.Ioo 0 T₂, lhs ψ t ∂volume := hleftOuter.trans hleftInner
    have hright : (∫ t in Set.Ioo 0 T₁, rhs φ t ∂volume) =
        ∫ t in Set.Ioo 0 T₂, rhs ψ t ∂volume := hrightOuter.trans hrightInner
    have hinit' : (∫ x, f x * φ (0, x) ∂GKEK.gibbs U ε) =
        ∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [hinit]
    change (∫ t in Set.Ioo 0 T₁, lhs φ t ∂volume) =
      (∫ t in Set.Ioo 0 T₁, rhs φ t ∂volume) +
        ∫ x, f x * φ (0, x) ∂GKEK.gibbs U ε at hWeakBig
    rw [hleft, hright, hinit'] at hWeakBig
    exact hWeakBig

/-- The global evolution step in the proof of item (item:cauchy-existence). -/
theorem cauchy_global_evolution {d : ℕ} (hd : 0 < d)
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ)
    (hf_meas : GKEK.MeasurableOnDomain Set.univ f)
    (hg_meas : GKEK.MeasurableOnDomain
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) g)
    (hκ_meas : GKEK.MeasurableOnDomain Set.univ κ)
    (hf_bound : GKEK.EssentiallyBoundedOn volume Set.univ f)
    (hg_bound : GKEK.EssentiallyBoundedOn volume
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) g)
    (hκ_bound : GKEK.EssentiallyBoundedOn volume Set.univ κ)
    (hκ_nonneg : ∀ᵐ x ∂volume, 0 ≤ κ x) :
    ∃ u : ℝ → GKEK.Phase d → ℝ,
      GKEK.Internal.Wells.kineticCauchySolution direction U hU_lip hU_nonneg
        hU_confined γ hγ ε hε f g κ u ∧
        ∀ v, GKEK.Internal.Wells.kineticCauchySolution direction U hU_lip
          hU_nonneg hU_confined γ hγ ε hε f g κ v →
          ∀ t, 0 ≤ t → u t =ᵐ[GKEK.gibbs U ε] v t := by
  classical
  have hd' : 1 ≤ d := Nat.succ_le_iff.mpr hd
  have hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U := hU_confined
  have hAll := GKEK.Internal.Cauchy.pdeKineticEvolutionAdjointAndRepresentatives
    hd' U γ ε hγ hε hU_lip
  have hFinite : ∀ n : ℕ, ∃ u : ℝ → GKEK.Phase d → ℝ,
      ∃ uCont : ℝ × GKEK.Phase d → ℝ,
        GKEK.IsKineticCauchySolution direction U γ ε ((n : ℝ) + 1) f g κ u ∧
        ContinuousOn uCont (Set.Ioc 0 ((n : ℝ) + 1) ×ˢ Set.univ) ∧
        ∀ t, 0 < t → t ≤ (n : ℝ) + 1 →
          (fun x => uCont (t, x)) =ᵐ[volume] u t := by
    intro n
    exact cauchyGlobalEvolution_finiteExists hd' U γ ε hγ hε hU_lip hU_nonneg
      hConf f g κ hf_bound hg_bound hκ_bound hκ_nonneg ((n : ℝ) + 1)
      (by positivity) direction
  choose strip stripCont hstrip hstripCont hstripAE using hFinite
  have hfmeas : Measurable f := cauchyGlobalEvolution_measurableOnUniv f hf_meas
  have hGibbsAC : GKEK.gibbs U ε ≪ volume := by
    dsimp [GKEK.gibbs]
    exact MeasureTheory.withDensity_absolutelyContinuous volume _
  have hVolumeAC := cauchyGlobalEvolution_volumeAbsolutelyContinuousGibbs U ε hU_lip
  let stripDomain (n : ℕ) : Set (ℝ × GKEK.Phase d) :=
    Set.Ioc 0 ((n : ℝ) + 1) ×ˢ Set.univ
  let rep (n : ℕ) : ℝ × GKEK.Phase d → ℝ := fun z =>
    if z.1 = 0 then f z.2 else (stripDomain n).piecewise (stripCont n) 0 z
  have hrepMeas : ∀ n, Measurable (rep n) := by
    intro n
    have hstripCont' : ContinuousOn (stripCont n) (stripDomain n) := by
      simpa [stripDomain] using hstripCont n
    have hpositive : Measurable ((stripDomain n).piecewise (stripCont n) 0) :=
      hstripCont'.measurable_piecewise continuousOn_const
        (measurableSet_Ioc.prod MeasurableSet.univ)
    have hzset : MeasurableSet {z : ℝ × GKEK.Phase d | z.1 = 0} :=
      (measurableSet_singleton (0 : ℝ)).preimage measurable_fst
    exact Measurable.ite hzset (hfmeas.comp measurable_snd) hpositive
  let pickTime : (ℝ × GKEK.Phase d) → ℕ := fun z => Nat.ceil (max z.1 0)
  have hpickMeas : Measurable pickTime := by
    exact Nat.ceil_mono.measurable.comp (measurable_fst.max measurable_const)
  have hpredMeas (n : ℕ) : MeasurableSet {z : ℝ × GKEK.Phase d | n = pickTime z} := by
    convert (measurableSet_singleton n).preimage hpickMeas using 1
    ext z
    simp [eq_comm]
  let cover (z : ℝ × GKEK.Phase d) : ∃ n, n = pickTime z := ⟨pickTime z, rfl⟩
  let globalSpacetime : ℝ × GKEK.Phase d → ℝ :=
    fun z => rep (Nat.find (cover z)) z
  have hglobalSpacetimeMeas : Measurable globalSpacetime :=
    by simpa [globalSpacetime] using Measurable.find hrepMeas hpredMeas cover
  let u : ℝ → GKEK.Phase d → ℝ := fun t x => globalSpacetime (t, x)
  have hfindIndex (z : ℝ × GKEK.Phase d) :
      Nat.find (cover z) = pickTime z := Nat.find_spec (cover z)
  have huZero : u 0 = f := by
    funext x
    have hi : Nat.find (cover (0, x)) = 0 := by
      calc
        Nat.find (cover (0, x)) = pickTime (0, x) := hfindIndex (0, x)
        _ = 0 := by simp [pickTime]
    change rep (Nat.find (cover (0, x))) (0, x) = f x
    rw [hi]
    simp [rep]
  have huPositiveRep (t : ℝ) (ht : 0 < t) :
      u t = fun x => stripCont (Nat.ceil t) (t, x) := by
    funext x
    let n : ℕ := Nat.ceil t
    have hmax : max t 0 = t := max_eq_left ht.le
    have hi : Nat.find (cover (t, x)) = n := by
      simpa [cover, pickTime, n, hmax] using hfindIndex (t, x)
    have hnpos : 1 ≤ n := (Nat.one_le_ceil_iff).2 ht
    have htn : t ≤ (n : ℝ) := by
      dsimp [n]
      exact Nat.le_ceil t
    have hdom : (t, x) ∈ stripDomain n := by
      change t ∈ Set.Ioc 0 ((n : ℝ) + 1) ∧ x ∈ Set.univ
      constructor
      · rw [Set.mem_Ioc]
        exact ⟨ht, by linarith⟩
      · trivial
    have hn1 : n = Nat.ceil t := rfl
    rw [hn1] at hdom
    change rep (Nat.find (cover (t, x))) (t, x) = stripCont n (t, x)
    rw [hi]
    rw [hn1]
    unfold rep
    split
    · exact False.elim (ht.ne' ‹t = 0›)
    · exact Set.piecewise_eq_of_mem _ _ _ hdom
  have huPositiveAE (t : ℝ) (ht : 0 < t) :
      u t =ᵐ[GKEK.gibbs U ε] strip (Nat.ceil t) t := by
    have htn : t ≤ (Nat.ceil t : ℝ) := Nat.le_ceil t
    have hrep := huPositiveRep t ht
    have hvol := hstripAE (Nat.ceil t) t ht (by linarith)
    have hvol' : (fun x => u t x) =ᵐ[volume] strip (Nat.ceil t) t := by
      exact hrep ▸ hvol
    exact hGibbsAC.ae_eq hvol'
  have hAdjUnique := hAll.2.2.2.2.2.2.2.2
  have hcompatible : ∀ T, 0 < T → ∀ t, t ∈ Set.Icc 0 T →
      u t =ᵐ[GKEK.gibbs U ε] strip (Nat.ceil T) t := by
    intro T hT t ht
    by_cases ht0 : t = 0
    · subst t
      rw [huZero]
      exact (hstrip (Nat.ceil T)).initial.symm
    have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    let n : ℕ := Nat.ceil t
    let N : ℕ := Nat.ceil T
    have htn : t ≤ (n : ℝ) := Nat.le_ceil t
    have htN : t ≤ (N : ℝ) := le_trans ht.2 (Nat.le_ceil T)
    have hnN : n ≤ N := by
      dsimp [n, N]
      exact Nat.ceil_mono ht.2
    have hstripNtoN : GKEK.IsKineticCauchySolution direction U γ ε
        ((n : ℝ) + 1) f g κ (strip N) :=
      cauchyGlobalEvolution_restrict direction U γ ε ((N : ℝ) + 1)
        ((n : ℝ) + 1) (by positivity) (by exact_mod_cast Nat.add_le_add_right hnN 1)
        f g κ (strip N) (hstrip N)
    have huniq : strip n t =ᵐ[GKEK.gibbs U ε] strip N t := by
      cases direction with
      | forward =>
          exact GKEK.Internal.Cauchy.pdeKineticEvolutionUniqueness hd' U γ ε
            ((n : ℝ) + 1) hγ hε (by positivity) hU_lip hU_nonneg hConf f g κ
            (strip n) (strip N) (hstrip n) hstripNtoN t
            ⟨le_of_lt htpos, by linarith⟩
      | adjoint =>
          exact hAdjUnique ((n : ℝ) + 1) (by positivity) hU_nonneg hConf
            f g κ (hstrip n).data.2 (strip n) (strip N) (hstrip n) hstripNtoN
            t ⟨le_of_lt htpos, by linarith⟩
    have hselected := huPositiveAE t htpos
    simpa [N] using hselected.trans huniq
  have hFiniteGlobal : ∀ T, 0 < T →
      GKEK.IsKineticCauchySolution direction U γ ε T f g κ u := by
    intro T hT
    let N : ℕ := Nat.ceil T
    have hNlarge : T ≤ (N : ℝ) + 1 := by
      dsimp [N]
      exact le_trans (Nat.le_ceil T) (by linarith)
    have hbase := cauchyGlobalEvolution_restrict direction U γ ε
      ((N : ℝ) + 1) T hT hNlarge f g κ (strip N) (hstrip N)
    have hAE (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
        u t =ᵐ[GKEK.gibbs U ε] strip N t := by
      simpa [N] using hcompatible T hT t ht
    let Dcc : Set (ℝ × GKEK.Phase d) := Set.Icc 0 T ×ˢ Set.univ
    let Dopen : Set (ℝ × GKEK.Phase d) := Set.Ioo 0 T ×ˢ Set.univ
    have hVsmClosed : AEStronglyMeasurable (Function.uncurry (strip N))
        ((volume.restrict (Set.Icc 0 T)).prod (volume : Measure (GKEK.Phase d))) := by
      rw [cauchyGlobalEvolution_volumeProdRestrict (d := d) (Set.Icc 0 T)]
      exact hbase.bounded.aestronglyMeasurable
    have hSliceVolClosed : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
        (fun x => globalSpacetime (t, x)) =ᵐ[volume] strip N t := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact hVolumeAC.ae_eq (hAE t ht)
    have hEqProductClosed := cauchyGlobalEvolution_productAE globalSpacetime
      (fun t x => strip N t x) hglobalSpacetimeMeas hVsmClosed hSliceVolClosed
    have hEqProductClosed' := hEqProductClosed
    change globalSpacetime =ᵐ[((volume.restrict (Set.Icc 0 T)).prod
      (volume : Measure (GKEK.Phase d)))] Function.uncurry (strip N) at hEqProductClosed'
    have hEqClosed : globalSpacetime =ᵐ[volume.restrict Dcc]
        Function.uncurry (strip N) := by
      rw [← cauchyGlobalEvolution_volumeProdRestrict (d := d) (Set.Icc 0 T)]
      simpa [Dcc] using hEqProductClosed'
    have hBounded : GKEK.EssentiallyBoundedOn volume Dcc (Function.uncurry u) := by
      change MemLp globalSpacetime (⊤ : ℝ≥0∞) (volume.restrict Dcc)
      exact (memLp_congr_ae hEqClosed).mpr hbase.bounded
    rcases hbase.graph with ⟨G, hUmem, hGmem, hGweak⟩
    have hSliceGibbsOpen : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
        (fun x => globalSpacetime (t, x)) =ᵐ[GKEK.gibbs U ε] strip N t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hAE t ⟨le_of_lt ht.1, ht.2.le⟩
    have hEqProductGibbs := cauchyGlobalEvolution_productAE globalSpacetime
      (fun t x => strip N t x) hglobalSpacetimeMeas hUmem.aestronglyMeasurable hSliceGibbsOpen
    have hEqProductGibbs' := hEqProductGibbs
    change globalSpacetime =ᵐ[((volume.restrict (Set.Ioo 0 T)).prod
      (GKEK.gibbs U ε))] Function.uncurry (strip N) at hEqProductGibbs'
    have hSliceVolOpen : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
        (fun x => globalSpacetime (t, x)) =ᵐ[volume] strip N t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hVolumeAC.ae_eq (hAE t ⟨le_of_lt ht.1, ht.2.le⟩)
    have htimeLe : volume.restrict (Set.Ioo 0 T) ≤ volume.restrict (Set.Icc 0 T) :=
      Measure.restrict_mono_set volume (Set.Ioo_subset_Icc_self)
    have hVsmOpen : AEStronglyMeasurable (Function.uncurry (strip N))
        ((volume.restrict (Set.Ioo 0 T)).prod (volume : Measure (GKEK.Phase d))) :=
      hVsmClosed.mono_measure (Measure.prod_mono htimeLe le_rfl)
    have hEqProductVolOpen := cauchyGlobalEvolution_productAE globalSpacetime
      (fun t x => strip N t x) hglobalSpacetimeMeas hVsmOpen hSliceVolOpen
    have hEqProductVolOpen' := hEqProductVolOpen
    change globalSpacetime =ᵐ[((volume.restrict (Set.Ioo 0 T)).prod
      (volume : Measure (GKEK.Phase d)))] Function.uncurry (strip N) at hEqProductVolOpen'
    have hEqOpen : globalSpacetime =ᵐ[volume.restrict Dopen]
        Function.uncurry (strip N) := by
      rw [← cauchyGlobalEvolution_volumeProdRestrict (d := d) (Set.Ioo 0 T)]
      simpa [Dopen] using hEqProductVolOpen'
    have hGraph : GKEK.KineticCauchyGraphSpace U ε T u := by
      refine ⟨G, ?_, hGmem, ?_⟩
      · change MemLp globalSpacetime (2 : ℝ≥0∞)
          ((volume.restrict (Set.Ioo 0 T)).prod (GKEK.gibbs U ε))
        exact (memLp_congr_ae hEqProductGibbs').mpr hUmem
      · exact cauchyGlobalEvolution_weakGradientCongr Dopen globalSpacetime
          (Function.uncurry (strip N)) G hEqOpen hGweak
    refine ⟨⟨hT, hbase.data.2⟩, hBounded,
      (hAE 0 ⟨le_rfl, hT.le⟩).trans hbase.initial, hGraph, ?_, ?_, ?_⟩
    · intro t ht
      exact (memLp_congr_ae (hAE t ht)).mpr (hbase.slice_L2 t ht)
    · intro t₀ ht₀
      apply hbase.cont_L2 t₀ ht₀ |>.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      apply integral_congr_ae
      filter_upwards [hAE t ht, hAE t₀ ht₀] with x hxt hx₀
      rw [hxt, hx₀]
    · intro ψ hψ
      have hleft :
          ∫ t in Set.Ioo 0 T, ∫ x,
            u t x * (-GKEK.dT ψ (t, x)
              - GKEK.gibbsAdjointTestOperator direction U γ ε ψ (t, x)
              + κ x * ψ (t, x)) ∂GKEK.gibbs U ε ∂volume =
          ∫ t in Set.Ioo 0 T, ∫ x,
            strip N t x * (-GKEK.dT ψ (t, x)
              - GKEK.gibbsAdjointTestOperator direction U γ ε ψ (t, x)
              + κ x * ψ (t, x)) ∂GKEK.gibbs U ε ∂volume := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro t ht
        apply integral_congr_ae
        filter_upwards [hAE t ⟨le_of_lt ht.1, ht.2.le⟩] with x hx
        rw [hx]
      change (∫ t in Set.Ioo 0 T, ∫ x,
          u t x * (-GKEK.dT ψ (t, x)
            - GKEK.gibbsAdjointTestOperator direction U γ ε ψ (t, x)
            + κ x * ψ (t, x)) ∂GKEK.gibbs U ε ∂volume) = _
      rw [hleft]
      exact hbase.weak ψ hψ
  refine ⟨u, ?_, ?_⟩
  · exact ⟨hf_meas, hκ_meas, hg_meas, hf_bound, hκ_bound, hg_bound,
      hκ_nonneg, hFiniteGlobal⟩
  · intro v hv t ht
    rcases hv with ⟨_, _, _, _, _, _, _, hvFinite⟩
    let T : ℝ := t + 1
    have hT : 0 < T := by dsimp [T]; linarith
    have huT := hFiniteGlobal T hT
    have hvT := hvFinite T hT
    have huniq : u t =ᵐ[GKEK.gibbs U ε] v t := by
      cases direction with
      | forward =>
          exact GKEK.Internal.Cauchy.pdeKineticEvolutionUniqueness hd' U γ ε T
            hγ hε hT hU_lip hU_nonneg hConf f g κ u v huT hvT t
            ⟨ht, by dsimp [T]; linarith⟩
      | adjoint =>
          exact hAdjUnique T hT hU_nonneg hConf f g κ
            (cauchyGlobalEvolution_finiteData T hT f g κ
              hf_bound hg_bound hκ_bound hκ_nonneg)
            u v huT hvT t ⟨ht, by dsimp [T]; linarith⟩
    exact huniq

end GKEK.Internal.Wells

end
