/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Helper.Cauchy.Defs

/-!
# Momentum independence from a zero distributional momentum derivative
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped Convolution ContDiff

namespace GKEK.Internal.Cauchy

variable {d : ℕ}

private instance instCauchyPositionConstantMomentumIndependencePhaseContinuousSMul :
    ContinuousSMul ℝ (Phase d) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).continuousSMul

private instance instCauchyPositionConstantMomentumIndependencePhaseNegInvariant :
    Measure.IsNegInvariant (volume : Measure (Phase d)) := by
  refine ⟨?_⟩
  change Measure.map Neg.neg volume = volume
  exact (LinearIsometryEquiv.measurePreserving
    (LinearIsometryEquiv.neg ℝ : Phase d ≃ₗᵢ[ℝ] Phase d)).map_eq

private def phaseMomentumEmbedding : Pos d →L[ℝ] Phase d :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))

private def phasePositionEmbedding : Pos d →L[ℝ] Phase d :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))

private theorem phasePositionEmbedding_apply (q : Pos d) :
    phasePositionEmbedding q = Phase.mk q 0 := by
  change WithLp.toLp 2 (q, 0) = WithLp.toLp 2 (q, 0)
  rfl

private theorem phaseMomentumEmbedding_apply (v : Pos d) :
    phaseMomentumEmbedding v = Phase.mk 0 v := by
  change WithLp.toLp 2 (0, v) = WithLp.toLp 2 (0, v)
  rfl

private theorem phaseMomentumEmbedding_add_mk (q p : Pos d) :
    phaseMomentumEmbedding p + Phase.mk q 0 = Phase.mk q p := by
  change WithLp.toLp 2 (0, p) + WithLp.toLp 2 (q, 0) = WithLp.toLp 2 (q, p)
  rw [← WithLp.toLp_add]
  congr 1
  ext <;> simp

private theorem phaseMomentumPartial_subLeft (k : Phase d → ℝ)
    (hk : ContDiff ℝ 1 k) (x y : Phase d) (i : Fin d) :
    phaseMomentumPartial (fun z => k (x - z)) i y =
      -fderiv ℝ k (x - y) (phaseMomentumEmbedding (EuclideanSpace.single i 1)) := by
  let L : Pos d →L[ℝ] Phase d := phaseMomentumEmbedding
  have hmk_eq (p : Pos d) : Phase.mk y.q p = L p + Phase.mk y.q 0 := by
    simp only [L, phaseMomentumEmbedding_add_mk]
  have hmk : HasFDerivAt (fun p : Pos d => Phase.mk y.q p) L y.p := by
    have hL : HasFDerivAt (fun p : Pos d => L p) L y.p := L.hasFDerivAt
    have hsum := hL.add_const (Phase.mk y.q 0)
    exact hsum.congr_of_eventuallyEq (Eventually.of_forall hmk_eq)
  have hsub : HasFDerivAt (fun p : Pos d => x - Phase.mk y.q p) (-L) y.p := by
    simpa only [Function.comp_def] using hmk.const_sub x
  have hy : Phase.mk y.q y.p = y := by
    change WithLp.toLp 2 (WithLp.ofLp y) = y
    exact WithLp.toLp_ofLp 2 y
  have hcomp := (hk.differentiable (by norm_num) (x - y)).hasFDerivAt.comp y.p hsub
  rw [phaseMomentumPartial]
  change fderiv ℝ (fun p : Pos d => k (x - Phase.mk y.q p)) y.p
      (EuclideanSpace.single i 1) = _
  have hcomp' : HasFDerivAt (fun p : Pos d => k (x - Phase.mk y.q p))
      ((fderiv ℝ k (x - y)).comp (-L)) y.p := by
    simpa only [Function.comp_def] using hcomp
  rw [hcomp'.fderiv]
  change (fderiv ℝ k (x - y)) (-L (EuclideanSpace.single i 1)) =
    -(fderiv ℝ k (x - y)) (phaseMomentumEmbedding (EuclideanSpace.single i 1))
  rw [map_neg]

private def phaseMollification (φ : ContDiffBump (0 : Phase d))
    (w : Phase d → ℝ) : Phase d → ℝ :=
  w ⋆[lsmul ℝ ℝ, volume] φ.normed volume

private theorem phaseMollification_contDiff (φ : ContDiffBump (0 : Phase d))
    (w : Phase d → ℝ) (hw : LocallyIntegrable w volume) :
    ContDiff ℝ ∞ (phaseMollification φ w) := by
  unfold phaseMollification
  exact φ.hasCompactSupport_normed.contDiff_convolution_right (lsmul ℝ ℝ) hw
    φ.contDiff_normed

private theorem phaseMollification_momentumDerivative_zero
    (w : Phase d → ℝ) (hw : LocallyIntegrable w volume)
    (hgrad : HasWeakMomentumDerivativeL1On Set.univ w (fun _ => 0))
    (φ : ContDiffBump (0 : Phase d)) (x : Phase d) (i : Fin d) :
    fderiv ℝ (phaseMollification φ w) x
      (phaseMomentumEmbedding (EuclideanSpace.single i 1)) = 0 := by
  let k : Phase d → ℝ := φ.normed volume
  have hk : ContDiff ℝ ∞ k := φ.contDiff_normed
  have hk1 : ContDiff ℝ 1 k := hk.of_le (by norm_num)
  have hkc : HasCompactSupport k := φ.hasCompactSupport_normed
  let ψ : Phase d → ℝ := fun y => k (x - y)
  have hψ : ContDiff ℝ ∞ ψ := by
    exact hk.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport ψ := by
    exact hkc.comp_homeomorph (Homeomorph.subLeft x)
  have hzero := hgrad.2.2 ψ ⟨hψ, hψc⟩ (by simp) i
  have hzero' : ∫ y, w y * phaseMomentumPartial ψ i y ∂volume = 0 := by
    simpa [phaseMomentumPartial, ψ, hgrad] using hzero
  have hzero'' : ∫ y, w y *
      (fderiv ℝ k (x - y) (phaseMomentumEmbedding (EuclideanSpace.single i 1))) ∂volume = 0 := by
    have heq (y : Phase d) := phaseMomentumPartial_subLeft k hk1 x y i
    have hneg : ∫ y, w y *
        (-(fderiv ℝ k (x - y) (phaseMomentumEmbedding (EuclideanSpace.single i 1))))
          ∂volume = 0 := by
      calc
        _ = ∫ y, w y * phaseMomentumPartial ψ i y ∂volume := by
          apply integral_congr_ae
          filter_upwards with y
          rw [← heq y]
        _ = 0 := hzero'
    have hneg' : -(∫ y, w y *
        (fderiv ℝ k (x - y) (phaseMomentumEmbedding (EuclideanSpace.single i 1)))
          ∂volume) = 0 := by
      rw [← integral_neg]
      convert hneg using 1
      apply integral_congr_ae
      filter_upwards with y
      ring
    linarith
  have hder := hkc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hw hk1 x
  rw [phaseMollification, hder.fderiv]
  rw [convolution_precompR_apply (L := lsmul ℝ ℝ) hw (hkc.fderiv ℝ)
    (hk.continuous_fderiv (by norm_num)) x
    (phaseMomentumEmbedding (EuclideanSpace.single i 1))]
  change ∫ y, w y *
    (fderiv ℝ k (x - y) (phaseMomentumEmbedding (EuclideanSpace.single i 1))) ∂volume = 0
  exact hzero''

private theorem phaseMomentumSlice_mollification_eq_zero
    (w : Phase d → ℝ) (hw : LocallyIntegrable w volume)
    (hgrad : HasWeakMomentumDerivativeL1On Set.univ w (fun _ => 0))
    (φ : ContDiffBump (0 : Phase d)) (q p : Pos d) :
    phaseMollification φ w (Phase.mk q p) = phaseMollification φ w (Phase.mk q 0) := by
  let M := phaseMollification φ w
  have hM : ContDiff ℝ ∞ M := phaseMollification_contDiff φ w hw
  have hmap_eq (p : Pos d) : Phase.mk q p = phaseMomentumEmbedding p + Phase.mk q 0 :=
    (phaseMomentumEmbedding_add_mk q p).symm
  have hmap : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk q p) := by
    rw [show (fun p : Pos d => Phase.mk q p) =
      fun p => phaseMomentumEmbedding p + Phase.mk q 0 from funext hmap_eq]
    exact phaseMomentumEmbedding.contDiff.add contDiff_const
  have hmap_deriv : ∀ p : Pos d,
      HasFDerivAt (fun p : Pos d => Phase.mk q p) phaseMomentumEmbedding p := by
    intro p
    have hL : HasFDerivAt (fun p : Pos d => phaseMomentumEmbedding p)
        phaseMomentumEmbedding p := phaseMomentumEmbedding.hasFDerivAt
    have hsum := hL.add_const (Phase.mk q 0)
    exact hsum.congr_of_eventuallyEq (Eventually.of_forall hmap_eq)
  let F : Pos d → ℝ := fun p => M (Phase.mk q p)
  have hF : ContDiff ℝ ∞ F := hM.comp hmap
  have hFderiv (p : Pos d) : fderiv ℝ F p = 0 := by
    have hchain := (hM.differentiable (by norm_num) (Phase.mk q p)).hasFDerivAt.comp p
      (hmap_deriv p)
    have hchain' : HasFDerivAt F
        ((fderiv ℝ M (Phase.mk q p)).comp phaseMomentumEmbedding) p := by
      simpa only [F, Function.comp_def] using hchain
    have hcoord (i : Fin d) : fderiv ℝ F p (EuclideanSpace.single i 1) = 0 := by
      rw [hchain'.fderiv]
      simp only [ContinuousLinearMap.comp_apply]
      exact phaseMollification_momentumDerivative_zero w hw hgrad φ (Phase.mk q p) i
    apply ContinuousLinearMap.ext
    intro v
    have hv : v = ∑ i : Fin d, v i • EuclideanSpace.single i 1 := by
      ext j
      simp [Pi.single_apply]
    rw [hv]
    simp only [map_sum, map_smul, hcoord, smul_zero, zero_apply, Finset.sum_const_zero]
  have hconst := is_const_of_fderiv_eq_zero (hF.differentiable (by norm_num))
    hFderiv p 0
  exact hconst

private def positionConstantMomentumIndependenceBump (n : ℕ) :
    ContDiffBump (0 : Phase d) :=
  ⟨1 / ((n : ℝ) + 1), 2 / ((n : ℝ) + 1), by positivity, by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    rw [div_lt_div_iff_of_pos_right hn]
    norm_num⟩

private theorem positionConstantMomentumIndependenceBump_rOut_tendsto :
    Tendsto (fun n : ℕ => (positionConstantMomentumIndependenceBump (d := d) n).rOut)
      atTop (𝓝 0) := by
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hinv := tendsto_inv_atTop_zero.comp hden
  have hmul := hinv.const_mul 2
  simpa [positionConstantMomentumIndependenceBump, div_eq_mul_inv, mul_comm] using hmul

private theorem positionConstantMomentumIndependenceBump_ratio :
    ∀ᶠ n : ℕ in atTop,
      (positionConstantMomentumIndependenceBump (d := d) n).rOut ≤
        2 * (positionConstantMomentumIndependenceBump (d := d) n).rIn := by
  filter_upwards with n
  change 2 / ((n : ℝ) + 1) ≤ 2 * (1 / ((n : ℝ) + 1))
  simp [div_eq_mul_inv]

private theorem phaseMollification_tendsto_ae (w : Phase d → ℝ)
    (hw : LocallyIntegrable w volume) :
    ∀ᵐ x ∂volume,
      Tendsto (fun n : ℕ => phaseMollification
        (positionConstantMomentumIndependenceBump (d := d) n) w x) atTop (𝓝 (w x)) := by
  let φ : ℕ → ContDiffBump (0 : Phase d) := positionConstantMomentumIndependenceBump
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := φ) positionConstantMomentumIndependenceBump_rOut_tendsto
    positionConstantMomentumIndependenceBump_ratio hw
  have hflip : (lsmul ℝ ℝ).flip = lsmul ℝ ℝ := by
    ext
    simp [lsmul_apply]
  filter_upwards [h] with x hx
  have hconv (n : ℕ) : ((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] w) =
      phaseMollification (φ n) w := by
    change ((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] w) =
      w ⋆[lsmul ℝ ℝ, volume] (φ n).normed volume
    exact convolution_symm (L := lsmul ℝ ℝ) (f := (φ n).normed volume) (f' := w) hflip
  have hx' := hx.congr' (Eventually.of_forall fun n => congrFun (hconv n) x)
  simpa [φ] using hx'

private def positionConstantMomentumIndependenceSequence (w : Phase d → ℝ) :
    ℕ → Pos d → ℝ := fun n q => phaseMollification
      (positionConstantMomentumIndependenceBump (d := d) n) w (Phase.mk q 0)

private theorem positionConstantMomentumIndependence_exists_measurable
    (w : Phase d → ℝ) (hw : LocallyIntegrableOn w Set.univ volume)
    (hgrad : HasWeakMomentumDerivativeL1On Set.univ w (fun _ => 0)) :
    ∃ a : Pos d → ℝ, StronglyMeasurable a ∧
      w =ᵐ[volume] (fun x => a x.q) := by
  have hloc : LocallyIntegrable w volume := locallyIntegrableOn_univ.mp hw
  have hphase := phaseMollification_tendsto_ae w hloc
  have hprod : ∀ᵐ z : Pos d × Pos d ∂(volume.prod volume),
      Tendsto (fun n : ℕ => phaseMollification
        (positionConstantMomentumIndependenceBump (d := d) n) w (WithLp.toLp 2 z))
        atTop (𝓝 (w (WithLp.toLp 2 z))) := by
    exact (WithLp.volume_preserving_toLp (Pos d) (Pos d)).quasiMeasurePreserving.ae hphase
  have hsections := Measure.ae_ae_of_ae_prod hprod
  have hqexists : ∀ᵐ q : Pos d ∂volume,
      ∃ l : ℝ, Tendsto (positionConstantMomentumIndependenceSequence w · q) atTop (𝓝 l) := by
    filter_upwards [hsections] with q hq
    obtain ⟨p, hp⟩ := hq.exists
    refine ⟨w (Phase.mk q p), ?_⟩
    have hp' : Tendsto (fun n : ℕ => phaseMollification
        (positionConstantMomentumIndependenceBump (d := d) n) w (Phase.mk q p))
        atTop (𝓝 (w (Phase.mk q p))) := by
      simpa [Phase.mk] using hp
    apply hp'.congr'
    filter_upwards with n
    exact phaseMomentumSlice_mollification_eq_zero w hloc hgrad
      (positionConstantMomentumIndependenceBump (d := d) n) q p
  have hcont (n : ℕ) :
      Continuous (positionConstantMomentumIndependenceSequence w n) := by
    have hM := (phaseMollification_contDiff
      (positionConstantMomentumIndependenceBump (d := d) n) w hloc).continuous
    have hmap : (fun q : Pos d => Phase.mk q 0) = phasePositionEmbedding := by
      funext q
      exact (phasePositionEmbedding_apply q).symm
    change Continuous (fun q : Pos d => phaseMollification
      (positionConstantMomentumIndependenceBump (d := d) n) w (Phase.mk q 0))
    have hmapCont : Continuous (fun q : Pos d => Phase.mk q 0) := by
      rw [hmap]
      exact phasePositionEmbedding.continuous
    exact hM.comp hmapCont
  obtain ⟨a, ha, hatend⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae
    (fun n => (hcont n).aestronglyMeasurable) hqexists
  have hprodlim : ∀ᵐ z : Pos d × Pos d ∂(volume.prod volume),
      Tendsto (fun n : ℕ => phaseMollification
        (positionConstantMomentumIndependenceBump (d := d) n) w (WithLp.toLp 2 z))
        atTop (𝓝 (a z.1)) := by
    have hfst := (Measure.quasiMeasurePreserving_fst (α := Pos d) (β := Pos d)
      (μ := volume) (ν := volume)).ae hatend
    filter_upwards [hfst] with z hz
    apply hz.congr'
    filter_upwards with n
    simpa [Phase.mk, positionConstantMomentumIndependenceSequence] using
      (phaseMomentumSlice_mollification_eq_zero w hloc hgrad
        (positionConstantMomentumIndependenceBump (d := d) n) z.1 z.2).symm
  have hprodEq : ∀ᵐ z : Pos d × Pos d ∂(volume.prod volume),
      w (WithLp.toLp 2 z) = a z.1 := by
    filter_upwards [hprod, hprodlim] with z hz hz'
    exact tendsto_nhds_unique hz hz'
  have hphaseEq : ∀ᵐ x : Phase d ∂volume, w x = a x.q := by
    have h := (WithLp.volume_preserving_ofLp (Pos d) (Pos d)).quasiMeasurePreserving.ae hprodEq
    filter_upwards [h] with x hx
    simpa [Phase.q] using hx
  exact ⟨a, ha, hphaseEq⟩

private theorem positionConstantMomentumIndependence_locallyIntegrable
    (w : Phase d → ℝ) (hw : LocallyIntegrableOn w Set.univ volume)
    (hgrad : HasWeakMomentumDerivativeL1On Set.univ w (fun _ => 0)) :
    ∃ a : Pos d → ℝ, LocallyIntegrableOn a Set.univ volume ∧
      w =ᵐ[volume] (fun x => a x.q) := by
  obtain ⟨a, ha, hwa⟩ := positionConstantMomentumIndependence_exists_measurable w hw hgrad
  have hloc : LocallyIntegrable w volume := locallyIntegrableOn_univ.mp hw
  have htoPhaseCont : Continuous (WithLp.toLp 2 : Pos d × Pos d → Phase d) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm.continuous
  have hprodEq : ∀ᵐ z : Pos d × Pos d ∂(volume.prod volume),
      w (WithLp.toLp 2 z) = a z.1 := by
    have h := (WithLp.volume_preserving_toLp (Pos d) (Pos d)).quasiMeasurePreserving.ae hwa
    filter_upwards [h] with z hz
    simpa [Phase.q] using hz
  have hBcompact : IsCompact (Metric.closedBall (0 : Pos d) 1) := isCompact_closedBall _ _
  have hBmeas : MeasurableSet (Metric.closedBall (0 : Pos d) 1) := hBcompact.isClosed.measurableSet
  have hBpos : 0 < volume (Metric.closedBall (0 : Pos d) 1) := by
    have hsub : Metric.ball (0 : Pos d) 1 ⊆ Metric.closedBall 0 1 :=
      Metric.ball_subset_closedBall
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    have hopen : IsOpen (Metric.ball (0 : Pos d) 1) := Metric.isOpen_ball
    exact hopen.measure_pos volume ⟨0, by simp⟩
  have hBne : volume (Metric.closedBall (0 : Pos d) 1) ≠ 0 := ne_of_gt hBpos
  have hlocA : LocallyIntegrable a volume := (locallyIntegrable_iff).2 fun Q hQ => by
    classical
    let B : Set (Pos d) := Metric.closedBall (0 : Pos d) 1
    let E : Set (Pos d × Pos d) := Q ×ˢ B
    let toPhase : Pos d × Pos d → Phase d := WithLp.toLp 2
    let K : Set (Phase d) := toPhase '' E
    have hEcompact : IsCompact E := hQ.prod hBcompact
    have hKcompact : IsCompact K := hEcompact.image htoPhaseCont
    have htoPhaseInj : Function.Injective toPhase :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm.injective
    have hpre : toPhase ⁻¹' K = E := by
      ext z
      constructor
      · intro hz
        change toPhase z ∈ toPhase '' E at hz
        rcases hz with ⟨z', hz', heq⟩
        have hzz' : z = z' := htoPhaseInj heq.symm
        simpa [hzz'] using hz'
      · intro hz
        exact ⟨z, hz, rfl⟩
    have hKint : Integrable (K.indicator w) volume :=
      ((hw.mono_set (subset_univ K)).integrableOn_isCompact hKcompact).integrable_indicator
        hKcompact.isClosed.measurableSet
    have hcompInt : Integrable ((K.indicator w) ∘ toPhase) (volume.prod volume) :=
      ((WithLp.volume_preserving_toLp (Pos d) (Pos d)).integrable_comp
        hKint.aestronglyMeasurable).mpr hKint
    have hpreMem (z : Pos d × Pos d) : toPhase z ∈ K ↔ z ∈ E := by
      change z ∈ toPhase ⁻¹' K ↔ z ∈ E
      rw [hpre]
    have hcompEq : (K.indicator w) ∘ toPhase = E.indicator (fun z => w (toPhase z)) := by
      funext z
      by_cases hz : z ∈ E
      · have hzK : toPhase z ∈ K := (hpreMem z).2 hz
        simp [Set.indicator, hz, hzK]
      · have hzK : toPhase z ∉ K := fun hzK => hz ((hpreMem z).1 hzK)
        simp [Set.indicator, hz, hzK]
    have hEint : Integrable (E.indicator (fun z => w (toPhase z))) (volume.prod volume) := by
      rw [← hcompEq]
      exact hcompInt
    have hEcongr : E.indicator (fun z => w (toPhase z)) =ᵐ[volume.prod volume]
        E.indicator (fun z => a z.1) := by
      filter_upwards [hprodEq] with z hz
      have hz' : w (toPhase z) = a z.1 := by simpa [toPhase] using hz
      by_cases hzE : z ∈ E <;> simp [Set.indicator, hzE, hz']
    have hAint : Integrable (E.indicator (fun z => a z.1)) (volume.prod volume) :=
      hEint.congr hEcongr
    have hslice := hAint.prod_left_ae
    have instCauchyPositionConstantMomentumIndependenceRestrictedBallAENeBot :
        (ae (volume.restrict B)).NeBot := (ae_restrict_neBot).2 hBne
    have hsliceRestr : ∀ᵐ p ∂(volume.restrict B),
        Integrable (fun q => E.indicator (fun z => a z.1) (q, p)) volume :=
      hslice.filter_mono ae_restrict_le
    obtain ⟨p, hp, hpB⟩ := @Filter.Eventually.exists (Pos d) _ _
      instCauchyPositionConstantMomentumIndependenceRestrictedBallAENeBot
      (hsliceRestr.and (ae_restrict_mem hBmeas))
    have hpB' : p ∈ Metric.closedBall (0 : Pos d) 1 := by simpa [B] using hpB
    have hfun : (fun q : Pos d => E.indicator (fun z => a z.1) (q, p)) = Q.indicator a := by
      funext q
      simp only [Set.indicator]
      change (if (q, p) ∈ Q ×ˢ Metric.closedBall (0 : Pos d) 1 then a q else 0) =
        if q ∈ Q then a q else 0
      simp only [Set.mem_prod, hpB', and_true]
    have hQint : Integrable (Q.indicator a) volume := hfun ▸ hp
    exact (integrable_indicator_iff hQ.measurableSet).mp hQint
  exact ⟨a, locallyIntegrableOn_univ.mpr hlocA, hwa⟩

/-- The momentum independence step in the proof of Lemma (ca:lem:position-constant): a locally
integrable phase-space function with zero distributional momentum derivatives has a locally
integrable representative depending only on position. -/
theorem positionConstantMomentumIndependence {d : ℕ} (w : Phase d → ℝ)
    (hw : LocallyIntegrableOn w Set.univ volume)
    (hgrad : HasWeakMomentumDerivativeL1On Set.univ w (fun _ => 0)) :
    ∃ a : Pos d → ℝ, LocallyIntegrableOn a Set.univ volume ∧
      w =ᵐ[volume] (fun x => a x.q) :=
  positionConstantMomentumIndependence_locallyIntegrable w hw hgrad

end GKEK.Internal.Cauchy

end
