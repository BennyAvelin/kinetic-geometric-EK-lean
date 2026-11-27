/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.DiffusionTranspose
import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.ForcePairing
import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.LocalizePairings
import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollificationNeighborhood
import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.OperatorSplit
import TauCeti.Analysis.Calculus.Gradient

/-!
# Spatial convolution algebra for the kinetic commutator
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Convolution NNReal Laplacian
open scoped Pointwise

namespace GKEK.Internal.Cauchy

/-- A spacetime locally integrable function has locally integrable spatial slices for almost every
time (the spatial algebra step in the proof of Lemma (ca:lem:commutator)). -/
theorem aeLocallyIntegrableOnTimeSlice {d : ℕ} (I : Set ℝ)
    (D : Set (Phase d)) (hI : IsOpen I) (hD : IsOpen D)
    (w : ℝ × Phase d → ℝ)
    (hw : LocallyIntegrableOn w (I ×ˢ D) (volume.prod volume)) :
    ∀ᵐ t ∂(volume.restrict I),
      LocallyIntegrableOn (fun x => w (t,x)) D volume := by
  classical
  obtain ⟨V, hVopen, hcover, hVint⟩ := hw.exists_nat_integrableOn
  have hSopen (n : ℕ) : IsOpen (V n ∩ (I ×ˢ D)) :=
    (hVopen n).inter (hI.prod hD)
  have hSint (n : ℕ) : Integrable (Set.indicator (V n ∩ (I ×ˢ D)) w)
      (volume.prod volume) :=
    (hVint n).integrable_indicator (hSopen n).measurableSet
  have hsections (n : ℕ) : ∀ᵐ t ∂volume,
      Integrable (fun x => Set.indicator
        ((fun x : Phase d => (t,x)) ⁻¹' (V n ∩ (I ×ˢ D)))
        (fun x => w (t,x)) x) volume := by
    simpa only [Set.indicator_apply, Set.mem_preimage, Prod.mk.injEq] using
      (hSint n).prod_right_ae
  have hae : ∀ᵐ t ∂volume, ∀ n : ℕ,
      Integrable (fun x => Set.indicator
        ((fun x : Phase d => (t,x)) ⁻¹' (V n ∩ (I ×ˢ D)))
        (fun x => w (t,x)) x) volume := by
    exact ae_all_iff.2 hsections
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hI.measurableSet] with t ht htI
  have hlocal : ∀ n : ℕ, IntegrableOn (fun x => w (t,x))
      ((fun x : Phase d => (t,x)) ⁻¹' (V n ∩ (I ×ˢ D))) volume := by
    intro n
    have hm : MeasurableSet ((fun x : Phase d => (t,x)) ⁻¹' (V n ∩ (I ×ˢ D))) := by
      exact (hSopen n).measurableSet.preimage
        (continuous_const.prodMk continuous_id).measurable
    exact (integrable_indicator_iff hm).1 (ht n)
  intro x hx
  have htx : (t,x) ∈ I ×ˢ D := ⟨htI, hx⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (t,x) ∈ V n := by
    have := hcover htx
    simpa only [Set.mem_iUnion] using this
  let S : Set (Phase d) := (fun y : Phase d => (t,y)) ⁻¹' (V n ∩ (I ×ˢ D))
  have hxS : x ∈ S := by
    change (t,x) ∈ V n ∩ (I ×ˢ D)
    exact ⟨hn, htx⟩
  have hSsub : S ⊆ D := by
    intro y hy
    exact hy.2.2
  have hSnhds : S ∈ 𝓝[D] x := by
    have hopen : IsOpen S := by
      change IsOpen ((fun y : Phase d => (t,y)) ⁻¹' (V n ∩ (I ×ˢ D)))
      exact (hSopen n).preimage (continuous_const.prodMk continuous_id)
    rw [nhdsWithin]
    exact Filter.mem_inf_iff.mpr ⟨S, hopen.mem_nhds hxS, D,
      Filter.mem_principal_self D, (inter_eq_left.2 hSsub).symm⟩
  exact ⟨S, hSnhds, hlocal n⟩

private theorem phaseMollifier_tsupport_subset {d : ℕ} (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    tsupport (phaseMollifier φ δ) ⊆ Metric.closedBall 0 δ.1 := by
  let a : ℝ := δ.1⁻¹
  let c : ℝ := (δ.1⁻¹) ^ (2 * d)
  change tsupport (fun y : Phase d => c • φ (a • y)) ⊆ _
  have hcomp : Continuous (fun y : Phase d => a • y) := by fun_prop
  have hsupport : tsupport (fun y : Phase d => φ (a • y)) ⊆
      (fun y : Phase d => a • y) ⁻¹' tsupport φ :=
    tsupport_comp_subset_preimage φ hcomp
  intro x hx
  have hx' : a • x ∈ tsupport φ := hsupport
    (tsupport_smul_subset_right (fun _ : Phase d => c) (fun y => φ (a • y)) hx)
  have hnorm : ‖a • x‖ ≤ 1 := by
    have := Metric.mem_closedBall.mp (hφ.2.2.2.1 hx')
    simpa only [dist_zero_right] using this
  have ha : 0 < a := by simp [a, δ.2]
  have hnorm' : a * ‖x‖ ≤ 1 := by
    simpa [norm_smul, abs_of_pos ha] using hnorm
  have hmul : δ.1 * (a * ‖x‖) ≤ δ.1 := by
    simpa using mul_le_mul_of_nonneg_left hnorm' δ.2.le
  have hδa : δ.1 * a = 1 := by simp [a, δ.2.ne']
  have hxnorm : ‖x‖ ≤ δ.1 := by nlinarith [hmul]
  exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hxnorm)

private theorem phaseMollifier_contDiff {d : ℕ} (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    ContDiff ℝ ∞ (phaseMollifier φ δ) := by
  have hcomp : ContDiff ℝ ∞ (fun y : Phase d => φ ((δ.1⁻¹) • y)) :=
    hφ.1.1.comp (by fun_prop)
  change ContDiff ℝ ∞
    (((δ.1⁻¹) ^ (2 * d)) • (fun y : Phase d => φ ((δ.1⁻¹) • y)))
  exact ContDiff.const_smul ((δ.1⁻¹) ^ (2 * d)) hcomp

private theorem phaseMollify_eq_convolution {d : ℕ} (φ : Phase d → ℝ)
    (δ : {δ : ℝ // 0 < δ}) (f : Phase d → ℝ) :
    phaseMollify φ δ f =
      f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] phaseMollifier φ δ := by
  funext x
  rfl

private theorem phaseMollify_eq_on_ball_of_agreeing_neighborhood {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f₀ f a : Phase d → ℝ) (K₀ K₁ : Set (Phase d)) (r : ℝ)
    (hK₀ : ∀ x ∈ tsupport a, ∀ z ∈ Metric.closedBall (0 : Phase d) δ.1,
      x + z ∈ K₀)
    (hK : Metric.thickening r K₀ ⊆ K₁)
    (hf : ∀ y ∈ K₁, f₀ y = f y) {x : Phase d} (hx : x ∈ tsupport a) :
    ∀ x' ∈ Metric.ball x r, phaseMollify φ δ f₀ x' = phaseMollify φ δ f x' := by
  intro x' hx'
  have hpoint (y : Phase d) :
      f₀ y * phaseMollifier φ δ (x'-y) = f y * phaseMollifier φ δ (x'-y) := by
    by_cases hρ : phaseMollifier φ δ (x'-y) = 0
    · simp [hρ]
    · have hz : x'-y ∈ tsupport (phaseMollifier φ δ) := subset_tsupport _ hρ
      have hyarg : y-x' ∈ Metric.closedBall (0 : Phase d) δ.1 := by
        have hbound := phaseMollifier_tsupport_subset φ hφ δ hz
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hbound
      let z : Phase d := x + (y-x')
      have hzK : z ∈ K₀ := by
        exact hK₀ x hx (y-x') hyarg
      have hdist : dist y z = dist x' x := by
        dsimp [z]
        rw [dist_eq_norm, dist_eq_norm]
        congr 1
        abel
      have hyK : y ∈ Metric.thickening r K₀ :=
        Metric.mem_thickening_iff.mpr ⟨z, hzK, by rw [hdist]; exact hx'⟩
      rw [hf y (hK hyK)]
  unfold phaseMollify
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint)]

private def phaseMollificationFootprint {d : ℕ} (a : Phase d → ℝ)
    (δ : {δ : ℝ // 0 < δ}) : Set (Phase d) :=
  tsupport a + Metric.closedBall (0 : Phase d) δ.1

private theorem phaseMollificationFootprint_compact {d : ℕ} (a : Phase d → ℝ)
    (ha : HasCompactSupport a) (δ : {δ : ℝ // 0 < δ}) :
    IsCompact (phaseMollificationFootprint a δ) := by
  exact ha.isCompact.add (isCompact_closedBall 0 δ.1)

private theorem phaseMollificationFootprint_subset {d : ℕ} (D : Set (Phase d))
    (a : Phase d → ℝ) (δ : {δ : ℝ // 0 < δ})
    (haD : tsupport a ⊆ phaseδInterior D δ.1) :
    phaseMollificationFootprint a δ ⊆ D := by
  rintro y ⟨x, hx, z, hz, rfl⟩
  have hball : x + z ∈ Metric.closedBall x δ.1 := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    simpa using (Metric.mem_closedBall.mp hz)
  exact haD hx hball

private theorem phaseMollify_contDiff_of_locallyIntegrable {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f : Phase d → ℝ) (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (phaseMollify φ δ f) := by
  have hcompact : HasCompactSupport (phaseMollifier φ δ) := by
    change IsCompact (tsupport (phaseMollifier φ δ))
    exact (isCompact_closedBall (0 : Phase d) δ.1).of_isClosed_subset
      (isClosed_tsupport (phaseMollifier φ δ))
      (phaseMollifier_tsupport_subset φ hφ δ)
  rw [phaseMollify_eq_convolution]
  exact hcompact.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf
    (phaseMollifier_contDiff φ hφ δ)

private theorem phaseMollify_isPhaseTest {d : ℕ} (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (ψ : Phase d → ℝ) (hψ : GKEK.IsPhaseTest ψ) :
    GKEK.IsPhaseTest (phaseMollify φ δ ψ) := by
  have hψloc : LocallyIntegrable ψ volume := hψ.1.continuous.locallyIntegrable
  have hcont : ContDiff ℝ ∞ (phaseMollify φ δ ψ) :=
    phaseMollify_contDiff_of_locallyIntegrable φ hφ δ ψ hψloc
  have hψcompact : HasCompactSupport ψ := hψ.2
  have hρcompact : HasCompactSupport (phaseMollifier φ δ) := by
    change IsCompact (tsupport (phaseMollifier φ δ))
    exact (isCompact_closedBall (0 : Phase d) δ.1).of_isClosed_subset
      (isClosed_tsupport _) (phaseMollifier_tsupport_subset φ hφ δ)
  have hconv : phaseMollify φ δ ψ =
      ψ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] phaseMollifier φ δ :=
    phaseMollify_eq_convolution φ δ ψ
  have hsupport : Function.support (phaseMollify φ δ ψ) ⊆
      tsupport ψ + tsupport (phaseMollifier φ δ) := by
    rw [hconv]
    exact (support_convolution_subset (ContinuousLinearMap.mul ℝ ℝ)).trans
      (add_subset_add (subset_tsupport ψ) (subset_tsupport (phaseMollifier φ δ)))
  have hScompact : IsCompact (tsupport ψ + tsupport (phaseMollifier φ δ)) :=
    hψcompact.isCompact.add hρcompact.isCompact
  have hcompact : HasCompactSupport (phaseMollify φ δ ψ) := by
    change IsCompact (tsupport (phaseMollify φ δ ψ))
    exact hScompact.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal hsupport hScompact.isClosed)
  exact ⟨hcont, hcompact⟩

private instance instCaLemCommutatorSpatialAlgebraPhaseContinuousSMul {d : ℕ} :
    ContinuousSMul ℝ (Phase d) where
  continuous_smul := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
    change Continuous (e.symm ∘ fun z : ℝ × Phase d => z.1 • e z.2)
    apply e.symm.continuous.comp
    exact continuous_smul.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))

private def phaseMomentumInclusion {d : ℕ} : Pos d →L[ℝ] Phase d :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))

private theorem phaseMomentumInclusion_apply {d : ℕ} (p : Pos d) :
    phaseMomentumInclusion p = Phase.mk 0 p := by
  simp [phaseMomentumInclusion, Phase.mk]

private theorem momentumLaplacian_eq_phaseHessian {d : ℕ} (g : Phase d → ℝ)
    (hg : ContDiff ℝ ∞ g) (x : Phase d) :
    GKEK.lapP (fun z => g z.2) (0,x) =
      ∑ i : Fin d, iteratedFDeriv ℝ 2 g x
        ![phaseMomentumInclusion (EuclideanSpace.single i 1),
          phaseMomentumInclusion (EuclideanSpace.single i 1)] := by
  classical
  let s := phaseMomentumInclusion (d := d)
  let c : Phase d := Phase.mk x.q 0
  let gc : Phase d → ℝ := fun z => g (c + z)
  let slice : Pos d → ℝ := fun p => gc (s p)
  have hgc : ContDiff ℝ ∞ gc := hg.comp (by fun_prop)
  have hslice : (fun p : Pos d => g (Phase.mk x.q p)) = slice := by
    funext p
    change g (Phase.mk x.q p) = g (c + s p)
    congr 1
    simp [c, s, phaseMomentumInclusion_apply, Phase.mk, ← WithLp.toLp_add]
  rw [GKEK.lapP, hslice]
  change Δ slice x.p = _
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis slice
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [EuclideanSpace.basisFun_apply]
  change (∑ i : Fin d, iteratedFDeriv ℝ 2 slice x.p
      ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]) = _
  apply Finset.sum_congr rfl
  intro i hi
  have hcomp : iteratedFDeriv ℝ 2 slice x.p
      ![(EuclideanSpace.basisFun (Fin d) ℝ) i, (EuclideanSpace.basisFun (Fin d) ℝ) i] =
      iteratedFDeriv ℝ 2 gc (s x.p)
        ![s ((EuclideanSpace.basisFun (Fin d) ℝ) i),
          s ((EuclideanSpace.basisFun (Fin d) ℝ) i)] := by
    rw [show slice = gc ∘ s from rfl]
    rw [s.iteratedFDeriv_comp_right hgc x.p (i := 2) (by norm_num)]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      EuclideanSpace.basisFun_apply]
    congr 1
    funext j
    fin_cases j <;> rfl
  simp only [EuclideanSpace.basisFun_apply] at hcomp
  rw [hcomp, iteratedFDeriv_comp_add_left]
  congr 2
  simp only [c, s, phaseMomentumInclusion_apply, Phase.mk]
  rw [← WithLp.toLp_add]
  simp only [Prod.mk_add_mk, zero_add, add_zero]
  change WithLp.toLp 2 (WithLp.ofLp x) = x
  exact WithLp.toLp_ofLp 2 x

private theorem momentumLaplacian_pairing {d : ℕ} (a g : Phase d → ℝ)
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ∫ x, a x * GKEK.lapP (fun z => g z.2) (0,x) ∂volume =
      ∫ x, GKEK.lapP (fun z => a z.2) (0,x) * g x ∂volume := by
  classical
  let toPhase : Pos d × Pos d → Phase d := fun z => Phase.mk z.1 z.2
  have hmp : MeasurePreserving toPhase (volume.prod volume) (volume : Measure (Phase d)) := by
    change MeasurePreserving (WithLp.toLp 2) (volume : Measure (Pos d × Pos d)) volume
    simpa only [← Measure.volume_eq_prod] using WithLp.volume_preserving_toLp (Pos d) (Pos d)
  have hemb : MeasurableEmbedding toPhase := by
    change MeasurableEmbedding (WithLp.toLp 2)
    exact (MeasurableEquiv.toLp 2 (Pos d × Pos d)).measurableEmbedding
  have hlap (f : Phase d → ℝ) (hf : ContDiff ℝ ∞ f) :
      Continuous (fun x => GKEK.lapP (fun z => f z.2) (0,x)) := by
    let e : Phase d ≃L[ℝ] Pos d × Pos d :=
      WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
    let F : Pos d × Pos d → ℝ := fun z => f (e.symm z)
    have hF : ContDiff ℝ ∞ F := hf.comp e.symm.contDiff
    have hH : Continuous (fun x : Phase d => iteratedFDeriv ℝ 2 f x) :=
      hf.continuous_iteratedFDeriv (by norm_num)
    have hterm (i : Fin d) : Continuous (fun x : Phase d =>
        iteratedFDeriv ℝ 2 f x
          ![phaseMomentumInclusion (EuclideanSpace.single i 1),
            phaseMomentumInclusion (EuclideanSpace.single i 1)]) := by
      exact (continuous_eval_const ![phaseMomentumInclusion (EuclideanSpace.single i 1),
        phaseMomentumInclusion (EuclideanSpace.single i 1)]).comp hH
    have hcoord : Continuous (fun z : Pos d × Pos d => Δ (fun p => F (z.1,p)) z.2) := by
      rw [show (fun z : Pos d × Pos d => Δ (fun p => F (z.1,p)) z.2) =
        (fun z => ∑ i : Fin d, iteratedFDeriv ℝ 2 f (e.symm z)
          ![phaseMomentumInclusion (EuclideanSpace.single i 1),
            phaseMomentumInclusion (EuclideanSpace.single i 1)]) from by
              funext z
              have h := momentumLaplacian_eq_phaseHessian f hf (e.symm z)
              simpa [F, e, GKEK.lapP, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using h]
      let T : Fin d → Pos d × Pos d → ℝ := fun i z =>
        iteratedFDeriv ℝ 2 f (e.symm z)
          ![phaseMomentumInclusion (EuclideanSpace.single i 1),
            phaseMomentumInclusion (EuclideanSpace.single i 1)]
      exact continuous_finsetSum (f := T) Finset.univ (fun i hi =>
        (hterm i).comp e.symm.continuous)
    have hEq : (fun x : Phase d => GKEK.lapP (fun z => f z.2) (0,x)) =
        (fun x => Δ (fun p => F ((e x).1,p)) (e x).2) := by
      funext x
      simp [GKEK.lapP, F, e, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
    rw [hEq]
    exact hcoord.comp e.continuous
  have hla : Continuous (fun x => GKEK.lapP (fun z => a z.2) (0,x)) := hlap a ha
  have hlg : Continuous (fun x => GKEK.lapP (fun z => g z.2) (0,x)) := hlap g hg
  have hA : Integrable (fun x => a x * GKEK.lapP (fun z => g z.2) (0,x)) volume := by
    have h' := (hlg.locallyIntegrable (μ := volume)).integrable_smul_right_of_hasCompactSupport
      ha.continuous hac
    apply h'.congr
    filter_upwards with x
    ring
  have hG : Integrable (fun x => GKEK.lapP (fun z => a z.2) (0,x) * g x) volume := by
    exact (hla.locallyIntegrable (μ := volume)).integrable_smul_right_of_hasCompactSupport
      hg.continuous hgc
  have hAprod : Integrable
      (fun z : Pos d × Pos d => a (toPhase z) * GKEK.lapP (fun z => g z.2) (0,toPhase z))
      (volume.prod volume) := by
    have hEq : (fun z : Pos d × Pos d => a (toPhase z) *
        GKEK.lapP (fun z => g z.2) (0,toPhase z)) =
        (fun x : Phase d => a x * GKEK.lapP (fun z => g z.2) (0,x)) ∘ toPhase := rfl
    rw [hEq]
    exact (hmp.integrable_comp_emb hemb).mpr hA
  have hGprod : Integrable
      (fun z : Pos d × Pos d => GKEK.lapP (fun z => a z.2) (0,toPhase z) * g (toPhase z))
      (volume.prod volume) := by
    have hEq : (fun z : Pos d × Pos d =>
        GKEK.lapP (fun z => a z.2) (0,toPhase z) * g (toPhase z)) =
        (fun x : Phase d => GKEK.lapP (fun z => a z.2) (0,x) * g x) ∘ toPhase := rfl
    rw [hEq]
    exact (hmp.integrable_comp_emb hemb).mpr hG
  have hfiber (q : Pos d) :
      ∫ p, a (Phase.mk q p) * GKEK.lapP (fun z => g z.2) (0,Phase.mk q p) ∂volume =
      ∫ p, GKEK.lapP (fun z => a z.2) (0,Phase.mk q p) * g (Phase.mk q p) ∂volume := by
    let aq : Pos d → ℝ := fun p => a (Phase.mk q p)
    let gq : Pos d → ℝ := fun p => g (Phase.mk q p)
    have hqCD : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk q p) := by
      let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
      change ContDiff ℝ ∞ (e.symm ∘ fun p : Pos d => (q,p))
      exact e.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)
    have haq : ContDiff ℝ ∞ aq := ha.comp hqCD
    have hgq : ContDiff ℝ ∞ gq := hg.comp hqCD
    have hpcont : Continuous (GKEK.Phase.p : Phase d → Pos d) := by
      change Continuous ((Prod.snd : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
      exact continuous_snd.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
    have hpa : IsCompact (GKEK.Phase.p '' tsupport a) := hac.isCompact.image hpcont
    have hpg : IsCompact (GKEK.Phase.p '' tsupport g) := hgc.isCompact.image hpcont
    have hsa : HasCompactSupport aq := by
      change IsCompact (tsupport aq)
      exact hpa.of_isClosed_subset (isClosed_tsupport aq) <| by
        change closure (Function.support aq) ⊆ GKEK.Phase.p '' tsupport a
        apply closure_minimal _ hpa.isClosed
        rintro p hp
        exact ⟨Phase.mk q p, subset_tsupport a (Function.mem_support.mp hp), rfl⟩
    have hsg : HasCompactSupport gq := by
      change IsCompact (tsupport gq)
      exact hpg.of_isClosed_subset (isClosed_tsupport gq) <| by
        change closure (Function.support gq) ⊆ GKEK.Phase.p '' tsupport g
        apply closure_minimal _ hpg.isClosed
        rintro p hp
        exact ⟨Phase.mk q p, subset_tsupport g (Function.mem_support.mp hp), rfl⟩
    let sa := hsa.toSchwartzMap haq
    let sg := hsg.toSchwartzMap hgq
    have h := SchwartzMap.integral_mul_laplacian_right_eq_left (μ := volume) sa sg
    have hsa_eq : (sa : Pos d → ℝ) = aq := by
      funext p
      rfl
    have hsg_eq : (sg : Pos d → ℝ) = gq := by
      funext p
      rfl
    rw [hsa_eq, hsg_eq] at h
    have hΔa : Δ (sa : Pos d → ℝ) = Δ aq :=
      congrArg (fun f : Pos d → ℝ => Δ f) hsa_eq
    have hΔg : Δ (sg : Pos d → ℝ) = Δ gq :=
      congrArg (fun f : Pos d → ℝ => Δ f) hsg_eq
    have hΔa' : ((Δ sa : SchwartzMap (Pos d) ℝ) : Pos d → ℝ) = Δ aq := by
      funext p
      rw [SchwartzMap.laplacian_apply]
      exact congrFun hΔa p
    have hΔg' : ((Δ sg : SchwartzMap (Pos d) ℝ) : Pos d → ℝ) = Δ gq := by
      funext p
      rw [SchwartzMap.laplacian_apply]
      exact congrFun hΔg p
    rw [hΔa', hΔg'] at h
    simpa [aq, gq, GKEK.lapP, GKEK.Phase.q, GKEK.Phase.p,
      GKEK.Phase.mk] using h
  calc
    _ = ∫ z : Pos d × Pos d,
          a (toPhase z) * GKEK.lapP (fun z => g z.2) (0,toPhase z) ∂(volume.prod volume) := by
            exact (hmp.integral_comp hemb
              (fun x : Phase d => a x * GKEK.lapP (fun z => g z.2) (0,x))).symm
    _ = ∫ q, ∫ p, a (Phase.mk q p) *
          GKEK.lapP (fun z => g z.2) (0,Phase.mk q p) ∂volume ∂volume :=
            integral_prod _ hAprod
    _ = ∫ q, ∫ p, GKEK.lapP (fun z => a z.2) (0,Phase.mk q p) *
          g (Phase.mk q p) ∂volume ∂volume := by
            congr 1 with q
            exact hfiber q
    _ = ∫ z : Pos d × Pos d,
          GKEK.lapP (fun z => a z.2) (0,toPhase z) * g (toPhase z) ∂(volume.prod volume) := by
            symm
            exact integral_prod _ hGprod
    _ = _ := by
          exact hmp.integral_comp hemb
            (fun x : Phase d => GKEK.lapP (fun z => a z.2) (0,x) * g x)

private theorem momentumIntegrationByParts_configVector {d : ℕ}
    (G : Pos d → Pos d) (a g : Phase d → ℝ)
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hA : Integrable (fun x => a x * inner ℝ (G x.q)
      (GKEK.gradP (fun z => g z.2) (0, x))) volume)
    (hG : Integrable (fun x => g x * inner ℝ (G x.q)
      (GKEK.gradP (fun z => a z.2) (0, x))) volume) :
    ∫ x, a x * inner ℝ (G x.q)
      (GKEK.gradP (fun z => g z.2) (0,x)) ∂volume =
      -∫ x, g x * inner ℝ (G x.q)
        (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume := by
  classical
  let toPhase : Pos d × Pos d → Phase d := fun z => Phase.mk z.1 z.2
  have hmp : MeasurePreserving toPhase (volume.prod volume) (volume : Measure (Phase d)) := by
    change MeasurePreserving (WithLp.toLp 2) (volume : Measure (Pos d × Pos d)) volume
    simpa only [← Measure.volume_eq_prod] using WithLp.volume_preserving_toLp (Pos d) (Pos d)
  have hemb : MeasurableEmbedding toPhase := by
    change MeasurableEmbedding (WithLp.toLp 2)
    exact (MeasurableEquiv.toLp 2 (Pos d × Pos d)).measurableEmbedding
  have hAprod : Integrable (fun z : Pos d × Pos d =>
      a (toPhase z) * inner ℝ (G (toPhase z).q)
        (GKEK.gradP (fun z => g z.2) (0,toPhase z))) (volume.prod volume) := by
    exact (hmp.integrable_comp_emb hemb).mpr hA
  have hGprod : Integrable (fun z : Pos d × Pos d =>
      g (toPhase z) * inner ℝ (G (toPhase z).q)
        (GKEK.gradP (fun z => a z.2) (0,toPhase z))) (volume.prod volume) := by
    exact (hmp.integrable_comp_emb hemb).mpr hG
  have hfiber (q : Pos d) :
      ∫ p, a (Phase.mk q p) * inner ℝ (G q)
        (gradient (fun p => g (Phase.mk q p)) p) ∂volume =
      -∫ p, g (Phase.mk q p) * inner ℝ (G q)
        (gradient (fun p => a (Phase.mk q p)) p) ∂volume := by
    let aq : Pos d → ℝ := fun p => a (Phase.mk q p)
    let gq : Pos d → ℝ := fun p => g (Phase.mk q p)
    have hqCD : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk q p) := by
      let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
      change ContDiff ℝ ∞ (e.symm ∘ fun p : Pos d => (q,p))
      exact e.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)
    have haq : ContDiff ℝ ∞ aq := ha.comp hqCD
    have hgq : ContDiff ℝ ∞ gq := hg.comp hqCD
    have hpcont : Continuous (GKEK.Phase.p : Phase d → Pos d) := by
      change Continuous ((Prod.snd : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
      exact continuous_snd.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
    have hpa : IsCompact (GKEK.Phase.p '' tsupport a) := hac.isCompact.image hpcont
    have hpg : IsCompact (GKEK.Phase.p '' tsupport g) := hgc.isCompact.image hpcont
    have hsa : HasCompactSupport aq := by
      change IsCompact (tsupport aq)
      exact hpa.of_isClosed_subset (isClosed_tsupport aq) <| by
        change closure (Function.support aq) ⊆ GKEK.Phase.p '' tsupport a
        apply closure_minimal _ hpa.isClosed
        rintro p hp
        exact ⟨Phase.mk q p, subset_tsupport a (Function.mem_support.mp hp), rfl⟩
    have hsg : HasCompactSupport gq := by
      change IsCompact (tsupport gq)
      exact hpg.of_isClosed_subset (isClosed_tsupport gq) <| by
        change closure (Function.support gq) ⊆ GKEK.Phase.p '' tsupport g
        apply closure_minimal _ hpg.isClosed
        rintro p hp
        exact ⟨Phase.mk q p, subset_tsupport g (Function.mem_support.mp hp), rfl⟩
    let sa := hsa.toSchwartzMap haq
    let sg := hsg.toSchwartzMap hgq
    have hsa_eq : (sa : Pos d → ℝ) = aq := by funext p; rfl
    have hsg_eq : (sg : Pos d → ℝ) = gq := by funext p; rfl
    have hlineA : (LineDeriv.lineDerivOp (G q) sa) =
        fun p => fderiv ℝ aq p (G q) := by
      funext p
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hsa_eq]
    have hlineG : (LineDeriv.lineDerivOp (G q) sg) =
        fun p => fderiv ℝ gq p (G q) := by
      funext p
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hsg_eq]
    have h := SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left
      (μ := volume) sa sg (G q)
    rw [hsa_eq, hsg_eq, hlineA, hlineG] at h
    simpa [aq, gq, GKEK.Phase.mk,
      real_inner_comm, inner_gradient_left, mul_comm] using h
  calc
    _ = ∫ z : Pos d × Pos d, a (toPhase z) * inner ℝ (G (toPhase z).q)
          (GKEK.gradP (fun z => g z.2) (0,toPhase z)) ∂(volume.prod volume) := by
            exact (hmp.integral_comp hemb _).symm
    _ = ∫ q, ∫ p, a (Phase.mk q p) * inner ℝ (G q)
          (gradient (fun p => g (Phase.mk q p)) p) ∂volume ∂volume := by
            rw [integral_prod _ hAprod]
            rfl
    _ = ∫ q, -∫ p, g (Phase.mk q p) * inner ℝ (G q)
          (gradient (fun p => a (Phase.mk q p)) p) ∂volume ∂volume := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall hfiber
    _ = -∫ q, ∫ p, g (Phase.mk q p) * inner ℝ (G q)
          (gradient (fun p => a (Phase.mk q p)) p) ∂volume ∂volume := by
            rw [integral_neg]
    _ = -∫ z : Pos d × Pos d, g (toPhase z) * inner ℝ (G (toPhase z).q)
          (GKEK.gradP (fun z => a z.2) (0,toPhase z)) ∂(volume.prod volume) := by
            rw [integral_prod _ hGprod]
            rfl
    _ = _ := by
          exact congrArg Neg.neg (hmp.integral_comp hemb
            (fun x : Phase d => g x * inner ℝ (G x.q)
              (GKEK.gradP (fun z => a z.2) (0,x))) )

private theorem projQ_isOpen {d : ℕ} (D : Set (Phase d)) (hD : IsOpen D) :
    IsOpen (GKEK.projQ D) := by
  have hopen : IsOpenMap (GKEK.Phase.q : Phase d → Pos d) := by
    change IsOpenMap ((Prod.fst : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
    exact isOpenMap_fst.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).isOpenMap
  exact hopen _ hD

private theorem gradient_bounded_on_compact_of_locallyLipschitzOn {d : ℕ}
    (U : Pos d → ℝ) (S : Set (Pos d)) (hS : IsOpen S)
    (hU : LocallyLipschitzOn S U) (K : Set (Pos d)) (hK : IsCompact K)
    (hKS : K ⊆ S) : ∃ C : ℝ, ∀ q ∈ K, ‖gradient U q‖ ≤ C := by
  classical
  let L : {x // x ∈ K} → ℝ≥0 := fun x => Classical.choose (hU (hKS x.property))
  let T : {x // x ∈ K} → Set (Pos d) := fun x =>
    Classical.choose (Classical.choose_spec (hU (hKS x.property)))
  have hT (x : {x // x ∈ K}) : T x ∈ 𝓝 (x : Pos d) := by
    have ht : T x ∈ 𝓝[ S] (x : Pos d) :=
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
      (hy : y ∈ Metric.ball (x : Pos d) (r x)) :
      ‖gradient U y‖ ≤ (L x : ℝ) := by
    rw [TauCeti.norm_gradient_eq_norm_fderiv]
    exact norm_fderiv_le_of_lipschitzOn ℝ (Metric.isOpen_ball.mem_nhds hy)
      ((hLipT x).mono (hball x))
  obtain ⟨S₀, hS₀⟩ := hK.elim_finite_subcover
    (fun x : {x // x ∈ K} => Metric.ball (x : Pos d) (r x)) (fun _ => Metric.isOpen_ball) (by
      intro q hq
      exact Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hr ⟨q, hq⟩)⟩)
  refine ⟨∑ x ∈ S₀, (L x : ℝ), fun q hq => ?_⟩
  rcases Set.mem_iUnion₂.mp (hS₀ hq) with ⟨x, hxS₀, hqx⟩
  calc
    ‖gradient U q‖ ≤ (L x : ℝ) := hbound x q hqx
    _ ≤ ∑ x ∈ S₀, (L x : ℝ) := by
      exact Finset.single_le_sum (fun y hy => NNReal.coe_nonneg _) hxS₀

private theorem compactSliceExtension {d : ℕ} (D : Set (Phase d)) (hD : IsOpen D)
    (U : Pos d → ℝ) (hU : LocallyLipschitzOn (GKEK.projQ D) U)
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ)
    (f : Phase d → ℝ) (hf : LocallyIntegrableOn f D volume)
    (K : Set (Phase d)) (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ f₀ : Phase d → ℝ,
      Integrable f₀ volume ∧
      (∀ x ∈ K, f₀ x = f x) ∧
      Integrable (fun x => f₀ x • linearDrift (d := d) direction γ x) ∧
      Integrable (fun x => f₀ x • gradient U x.q) := by
  classical
  let f₀ : Phase d → ℝ := K.indicator f
  have hfK : IntegrableOn f K volume := hf.integrableOn_compact_subset hKD hK
  have hf₀ : Integrable f₀ volume :=
    (integrable_indicator_iff hK.measurableSet).2 hfK
  have hqcont : Continuous (GKEK.Phase.q : Phase d → Pos d) := by
    change Continuous ((Prod.fst : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
    exact continuous_fst.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
  have hKq : IsCompact (GKEK.projQ K) := by
    change IsCompact ((GKEK.Phase.q) '' K)
    exact hK.image hqcont
  have hKqD : GKEK.projQ K ⊆ GKEK.projQ D := by
    rintro q ⟨x, hx, rfl⟩
    exact ⟨x, hKD hx, rfl⟩
  obtain ⟨C, hC⟩ := gradient_bounded_on_compact_of_locallyLipschitzOn
    U (GKEK.projQ D) (projQ_isOpen D hD) hU (GKEK.projQ K) hKq hKqD
  have hgradMeas : AEStronglyMeasurable (fun x => gradient U x.q)
      (volume.restrict K) :=
    ((TauCeti.measurable_gradient U).comp hqcont.measurable).aestronglyMeasurable
  have hgradBound : ∀ᵐ x ∂(volume.restrict K), ‖gradient U x.q‖ ≤ C := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hC x.q ⟨x, hx, rfl⟩
  have hfGradK : Integrable (fun x => f x • gradient U x.q)
      (volume.restrict K) := hfK.smul_bdd C hgradMeas hgradBound
  have hfGrad : Integrable (fun x => f₀ x • gradient U x.q) volume := by
    have hind : Integrable (K.indicator (fun x => f x • gradient U x.q)) volume :=
      (integrable_indicator_iff hK.measurableSet).2 hfGradK
    apply hind.congr
    filter_upwards with x
    by_cases hx : x ∈ K <;> simp [f₀, hx]
  have hbcont : Continuous (linearDrift (d := d) direction γ) := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
    cases direction with
    | forward =>
        change Continuous (e.symm ∘
          (fun z : Pos d × Pos d => (z.2, -γ • z.2)) ∘ e)
        exact e.symm.continuous.comp
          ((by fun_prop : Continuous fun z : Pos d × Pos d => (z.2, -γ • z.2))
            |>.comp e.continuous)
    | adjoint =>
        change Continuous (e.symm ∘
          (fun z : Pos d × Pos d => (-z.2, -γ • z.2)) ∘ e)
        exact e.symm.continuous.comp
          ((by fun_prop : Continuous fun z : Pos d × Pos d => (-z.2, -γ • z.2))
            |>.comp e.continuous)
  have hfDriftK : IntegrableOn
      (fun x => f x • linearDrift (d := d) direction γ x) K volume :=
    hfK.smul_continuousOn hbcont.continuousOn hK
  have hfDrift : Integrable
      (fun x => f₀ x • linearDrift (d := d) direction γ x) volume := by
    have hind : Integrable
        (K.indicator (fun x => f x • linearDrift (d := d) direction γ x))
        volume := (integrable_indicator_iff hK.measurableSet).2 hfDriftK
    apply hind.congr
    filter_upwards with x
    by_cases hx : x ∈ K <;> simp [f₀, hx]
  refine ⟨f₀, hf₀, ?_, hfDrift, hfGrad⟩
  intro x hx
  simp [f₀, hx]

private theorem integral_linear_fderiv_compact {E ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (b : OrthonormalBasis ι ℝ E)
    (A : E →L[ℝ] E) (f : E → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∫ x, fderiv ℝ f x (A x) ∂volume =
      -(∑ i : ι,
        inner ℝ (b i) (A (b i))) *
        ∫ x, f x ∂volume := by
  classical
  have hdecomp (x : E) : A x = ∑ i, inner ℝ (b i) x • A (b i) := by
    calc
      A x = A (∑ i, (b.repr x).ofLp i • b i) := congrArg A (b.sum_repr x).symm
      _ = ∑ i, (b.repr x).ofLp i • A (b i) := by simp
      _ = ∑ i, inner ℝ (b i) x • A (b i) := by simp [b.repr_apply_apply]
  have hpoint (x : E) : fderiv ℝ f x (A x) =
      ∑ i, inner ℝ (b i) x * fderiv ℝ f x (A (b i)) := by
    rw [hdecomp, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hfint : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hfc
  have hterm (i : ι) :
      Integrable (fun x => inner ℝ (b i) x * fderiv ℝ f x (A (b i))) volume := by
    let g : E → ℝ := fun x => fderiv ℝ f x (A (b i))
    have hgcont : Continuous g := by
      dsimp [g]
      exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const
    have hgc : HasCompactSupport g := by
      change IsCompact (tsupport g)
      exact hfc.isCompact.of_isClosed_subset (isClosed_tsupport g)
        (tsupport_fderiv_apply_subset ℝ (A (b i)))
    have hcoord : LocallyIntegrable (fun x => inner ℝ (b i) x) volume := by
      exact (by fun_prop : Continuous (fun x => inner ℝ (b i) x)).locallyIntegrable
    simpa [g, smul_eq_mul] using
      hcoord.integrable_smul_right_of_hasCompactSupport hgcont hgc
  have hsumint : Integrable
      (fun x => ∑ i : ι,
        inner ℝ (b i) x * fderiv ℝ f x (A (b i))) volume :=
    integrable_finsetSum Finset.univ (fun i hi => hterm i)
  have hparts (i : ι) :
      ∫ x, inner ℝ (b i) x * fderiv ℝ f x (A (b i)) ∂volume =
        -inner ℝ (b i) (A (b i)) * ∫ x, f x ∂volume := by
    let c : E → ℝ := fun x => inner ℝ (b i) x
    have hc_eq : c = innerSL ℝ (b i) := by
      funext x
      simp [c, innerSL_apply_apply]
    have hcderiv (x : E) : fderiv ℝ c x (A (b i)) = inner ℝ (b i) (A (b i)) := by
      have hcfd : fderiv ℝ c x = innerSL ℝ (b i) := by
        rw [hc_eq, ContinuousLinearMap.fderiv]
      rw [hcfd, innerSL_apply_apply]
    have hccont : Continuous c := by fun_prop
    have hcLoc : LocallyIntegrable c volume := hccont.locallyIntegrable
    have hcf : Integrable (fun x => c x * f x) volume := by
      simpa [c, smul_eq_mul] using
        hcLoc.integrable_smul_right_of_hasCompactSupport hf.continuous hfc
    have hcderivf : Integrable (fun x => fderiv ℝ c x (A (b i)) * f x) volume := by
      have hconst : Integrable (fun x => inner ℝ (b i) (A (b i)) * f x) volume :=
        hfint.const_mul _
      apply hconst.congr
      filter_upwards with x
      simp only [hcderiv x]
    have hfderivcont : Continuous (fun x => fderiv ℝ f x (A (b i))) := by
      exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const
    have hfderivcompact : HasCompactSupport (fun x => fderiv ℝ f x (A (b i))) := by
      change IsCompact (tsupport (fun x => fderiv ℝ f x (A (b i))))
      exact hfc.isCompact.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_fderiv_apply_subset ℝ (A (b i)))
    have hcfderiv : Integrable
        (fun x => c x * fderiv ℝ f x (A (b i))) volume := by
      simpa [c, smul_eq_mul] using
        hcLoc.integrable_smul_right_of_hasCompactSupport hfderivcont hfderivcompact
    have hbyParts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      hcderivf hcfderiv hcf
      (fun x hx => by
        rw [hc_eq]
        fun_prop)
      (fun x hx => (hf.differentiable (by simp)).differentiableAt)
    calc
      ∫ x, inner ℝ (b i) x * fderiv ℝ f x (A (b i)) ∂volume
          = ∫ x, c x * fderiv ℝ f x (A (b i)) ∂volume := by rfl
      _ = -∫ x, fderiv ℝ c x (A (b i)) * f x ∂volume := hbyParts
      _ = -inner ℝ (b i) (A (b i)) * ∫ x, f x ∂volume := by
        simp_rw [hcderiv]
        rw [integral_const_mul]
        ring
  calc
    ∫ x, fderiv ℝ f x (A x) ∂volume =
        ∫ x, ∑ i : ι,
          inner ℝ (b i) x * fderiv ℝ f x (A (b i)) ∂volume := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall hpoint
    _ = ∑ i : ι,
          ∫ x, inner ℝ (b i) x * fderiv ℝ f x (A (b i)) ∂volume := by
            rw [integral_finsetSum Finset.univ (fun i hi => hterm i)]
    _ = -(∑ i : ι,
          inner ℝ (b i) (A (b i))) * ∫ x, f x ∂volume := by
            simp_rw [hparts]
            calc
              (∑ i : ι,
                  -inner ℝ (b i) (A (b i)) * ∫ x, f x ∂volume) =
                  ∑ i, -(inner ℝ (b i) (A (b i)) * ∫ x, f x ∂volume) := by
                    apply Finset.sum_congr rfl
                    intro i hi
                    ring
              _ = -(∑ i : ι,
                    inner ℝ (b i) (A (b i)) * ∫ x, f x ∂volume) := by
                    rw [Finset.sum_neg_distrib]
              _ = -(∑ i : ι,
                    inner ℝ (b i) (A (b i))) * ∫ x, f x ∂volume := by
                    have hm := Finset.sum_mul Finset.univ
                      (fun i : ι => inner ℝ (b i) (A (b i)))
                      (∫ x, f x ∂volume)
                    rw [← hm]
                    ring

private def linearDriftCLM {d : ℕ} (direction : GKEK.KineticOperatorDirection)
    (γ : ℝ) : Phase d →L[ℝ] Phase d :=
  let e : Phase d ≃ₗ[ℝ] Pos d × Pos d := WithLp.linearEquiv 2 ℝ (Pos d × Pos d)
  let s : (Pos d × Pos d) →L[ℝ] Pos d := ContinuousLinearMap.snd ℝ (Pos d) (Pos d)
  let first : (Pos d × Pos d) →L[ℝ] Pos d := match direction with
    | .forward => s
    | .adjoint => -s
  e.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.prod first ((-γ) • s)).comp e.toContinuousLinearMap)

private theorem linearDriftCLM_apply {d : ℕ} (direction : GKEK.KineticOperatorDirection)
    (γ : ℝ) (x : Phase d) :
    linearDriftCLM direction γ x = linearDrift direction γ x := by
  cases direction <;> simp [linearDriftCLM, linearDrift, GKEK.Phase.p,
    GKEK.Phase.mk, WithLp.linearEquiv]

private theorem linearDrift_trace {d : ℕ} (direction : GKEK.KineticOperatorDirection)
    (γ : ℝ) :
    ∑ i : Fin d ⊕ Fin d,
      inner ℝ ((EuclideanSpace.basisFun (Fin d) ℝ).prod
          (EuclideanSpace.basisFun (Fin d) ℝ) i)
        (linearDrift direction γ ((EuclideanSpace.basisFun (Fin d) ℝ).prod
          (EuclideanSpace.basisFun (Fin d) ℝ) i)) = -(γ * (d : ℝ)) := by
  cases direction <;> simp [linearDrift, OrthonormalBasis.prod, GKEK.Phase.p,
    GKEK.Phase.mk, inner_smul_right] <;> ring

private theorem integral_linearDrift_fderiv_compact {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ) (f : Phase d → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∫ x, fderiv ℝ f x (linearDrift direction γ x) ∂volume =
      γ * (d : ℝ) * ∫ x, f x ∂volume := by
  let b : OrthonormalBasis (Fin d ⊕ Fin d) ℝ (Phase d) :=
    OrthonormalBasis.prod (EuclideanSpace.basisFun (Fin d) ℝ)
      (EuclideanSpace.basisFun (Fin d) ℝ)
  have hmain := integral_linear_fderiv_compact b (linearDriftCLM direction γ) f hf hfc
  have hpoint (x : Phase d) :
      fderiv ℝ f x (linearDriftCLM direction γ x) =
        fderiv ℝ f x (linearDrift direction γ x) := by
    rw [linearDriftCLM_apply]
  rw [show (∫ x, fderiv ℝ f x (linearDrift direction γ x) ∂volume) =
      ∫ x, fderiv ℝ f x (linearDriftCLM direction γ x) ∂volume from ?_]
  · rw [hmain]
    have htrace : ∑ i : Fin d ⊕ Fin d,
        inner ℝ (b i) (linearDriftCLM direction γ (b i)) = -(γ * (d : ℝ)) := by
      simp_rw [linearDriftCLM_apply]
      exact linearDrift_trace direction γ
    rw [htrace]
    ring
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => (hpoint x).symm

private theorem integrable_linearDrift_fderiv_compact {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ) (f : Phase d → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    Integrable (fun x => fderiv ℝ f x (linearDrift direction γ x)) volume := by
  let g : Phase d → ℝ := fun x =>
    fderiv ℝ f x (linearDriftCLM direction γ x)
  have hgcont : Continuous g := by
    dsimp [g]
    exact (hf.continuous_fderiv (by simp)).clm_apply
      ((linearDriftCLM direction γ).continuous.comp continuous_id)
  have hgsupport : HasCompactSupport g := by
    change IsCompact (tsupport g)
    apply hfc.isCompact.of_isClosed_subset (isClosed_tsupport g)
    change closure (Function.support g) ⊆ tsupport f
    apply closure_minimal _ (isClosed_tsupport f)
    intro x hx
    by_contra hxf
    have hderiv : fderiv ℝ f x = 0 := fderiv_of_notMem_tsupport ℝ hxf
    exact (Function.mem_support.mp hx) (by simp [g, hderiv])
  have hgintegrable : Integrable g volume := hgcont.integrable_of_hasCompactSupport hgsupport
  apply hgintegrable.congr
  filter_upwards with x
  simp [g, linearDriftCLM_apply]

private theorem continuous_gradient_of_contDiff {d : ℕ} (f : Phase d → ℝ)
    (hf : ContDiff ℝ ∞ f) : Continuous (gradient f) := by
  change Continuous ((InnerProductSpace.toDual ℝ (Phase d)).symm ∘ fderiv ℝ f)
  exact (InnerProductSpace.toDual ℝ (Phase d)).symm.continuous.comp
    (hf.continuous_fderiv (by simp))

private theorem gradient_hasCompactSupport_of_contDiff {d : ℕ} (f : Phase d → ℝ)
    (hfc : HasCompactSupport f) :
    HasCompactSupport (gradient f) := by
  change IsCompact (tsupport (gradient f))
  apply hfc.isCompact.of_isClosed_subset (isClosed_tsupport _)
  change closure (Function.support (gradient f)) ⊆ tsupport f
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  by_contra hnot
  have hfd : fderiv ℝ f x = 0 := fderiv_of_notMem_tsupport ℝ hnot
  have hzero : gradient f x = 0 := by simp [gradient, hfd]
  exact (Function.mem_support.mp hx) hzero

private theorem commutatorKernel_integrable {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    Integrable (commutatorKernel direction γ φ δ) volume := by
  let ρ := phaseMollifier φ δ
  have hρ : ContDiff ℝ ∞ ρ := phaseMollifier_contDiff φ hφ δ
  have hρsupport : tsupport ρ ⊆ Metric.closedBall 0 δ.1 :=
    phaseMollifier_tsupport_subset φ hφ δ
  have hgrad : Continuous (gradient ρ) := continuous_gradient_of_contDiff ρ hρ
  have hlin : Continuous (linearDrift direction γ) :=
    (linearDriftCLM (d := d) direction γ).continuous.congr fun x : Phase d =>
      linearDriftCLM_apply (d := d) direction γ x
  have hcont : Continuous (commutatorKernel direction γ φ δ) := by
    unfold commutatorKernel linearDriftDerivative
    exact (continuous_inner.comp (hlin.prodMk hgrad)).sub (continuous_const.mul hρ.continuous)
  have hKsupport : tsupport (commutatorKernel direction γ φ δ) ⊆ tsupport ρ := by
    change closure (Function.support (commutatorKernel direction γ φ δ)) ⊆ tsupport ρ
    apply closure_minimal _ (isClosed_tsupport ρ)
    intro x hx
    by_contra hnot
    have hρzero : ρ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hnot).eq_of_nhds
    have hderiv : fderiv ℝ ρ x = 0 := fderiv_of_notMem_tsupport ℝ hnot
    have hgradzero : gradient ρ x = 0 := by simp [gradient, hderiv]
    have hkernel : commutatorKernel direction γ φ δ x = 0 := by
      simp [commutatorKernel, linearDriftDerivative, ρ, hρzero, hgradzero]
    exact (Function.mem_support.mp hx) hkernel
  have hcompact : HasCompactSupport (commutatorKernel direction γ φ δ) := by
    change IsCompact (tsupport (commutatorKernel direction γ φ δ))
    apply (isCompact_closedBall (0 : Phase d) δ.1).of_isClosed_subset
      (isClosed_tsupport _) (hKsupport.trans hρsupport)
  exact hcont.integrable_of_hasCompactSupport hcompact

private theorem commutatorKernel_meanZero_spatialAlgebra {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    ∫ x, commutatorKernel direction γ φ δ x ∂volume = 0 := by
  let ρ := phaseMollifier φ δ
  have hρsmooth : ContDiff ℝ ∞ ρ := phaseMollifier_contDiff φ hφ δ
  have hρcompact : HasCompactSupport ρ := by
    change IsCompact (tsupport ρ)
    exact (isCompact_closedBall (0 : Phase d) δ.1).of_isClosed_subset
      (isClosed_tsupport ρ) (phaseMollifier_tsupport_subset φ hφ δ)
  have hρint : Integrable ρ volume := hρsmooth.continuous.integrable_of_hasCompactSupport hρcompact
  have hlinint := integrable_linearDrift_fderiv_compact direction γ ρ hρsmooth hρcompact
  have hfirstint : Integrable
      (fun x => inner ℝ (linearDrift direction γ x) (gradient ρ x)) volume := by
    apply hlinint.congr
    filter_upwards with x
    rw [real_inner_comm, inner_gradient_left]
  have hfirstEq :
      ∫ x, inner ℝ (linearDrift direction γ x) (gradient ρ x) ∂volume =
        ∫ x, fderiv ℝ ρ x (linearDrift direction γ x) ∂volume := by
    apply integral_congr_ae
    filter_upwards with x
    rw [real_inner_comm, inner_gradient_left]
  have hderiv := integral_linearDrift_fderiv_compact direction γ ρ hρsmooth hρcompact
  have hpoint (x : Phase d) : commutatorKernel direction γ φ δ x =
      inner ℝ (linearDrift direction γ x) (gradient ρ x) -
        γ * (d : ℝ) * ρ x := by
    simp [commutatorKernel, linearDriftDerivative, ρ]
  calc
    ∫ x, commutatorKernel direction γ φ δ x ∂volume =
        ∫ x, (inner ℝ (linearDrift direction γ x) (gradient ρ x) -
          γ * (d : ℝ) * ρ x) ∂volume := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hpoint
    _ = ∫ x, inner ℝ (linearDrift direction γ x) (gradient ρ x) ∂volume -
        ∫ x, γ * (d : ℝ) * ρ x ∂volume :=
      integral_sub hfirstint (hρint.const_mul (γ * (d : ℝ)))
    _ = γ * (d : ℝ) * ∫ x, ρ x ∂volume -
        γ * (d : ℝ) * ∫ x, ρ x ∂volume := by
      rw [hfirstEq, hderiv, integral_const_mul]
    _ = 0 := sub_self _

private theorem phaseMollify_fderiv_integral {d : ℕ} (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f : Phase d → ℝ) (hf : Integrable f volume) (x v : Phase d) :
    fderiv ℝ (phaseMollify φ δ f) x v =
      ∫ y, f y * fderiv ℝ (phaseMollifier φ δ) (x-y) v ∂volume := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hkernel : HasCompactSupport (phaseMollifier φ δ) := by
    change IsCompact (tsupport (phaseMollifier φ δ))
    exact (isCompact_closedBall (0 : Phase d) δ.1).of_isClosed_subset
      (isClosed_tsupport _) (phaseMollifier_tsupport_subset φ hφ δ)
  have hkernelCD : ContDiff ℝ 1 (phaseMollifier φ δ) :=
    (phaseMollifier_contDiff φ hφ δ).of_le (by norm_num)
  have hderiv := hkernel.hasFDerivAt_convolution_right L hf.locallyIntegrable
    hkernelCD x
  have hfun : (fun z => phaseMollify φ δ f z) =
      f ⋆[L, volume] phaseMollifier φ δ := by
    funext z
    rfl
  have hderiv' : HasFDerivAt (fun z => phaseMollify φ δ f z)
      ((f ⋆[L.precompR (Phase d), volume]
        fderiv ℝ (phaseMollifier φ δ)) x) x :=
    hderiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => (congrFun hfun z).symm)
  rw [hderiv'.fderiv]
  rw [convolution_precompR_apply L hf.locallyIntegrable (hkernel.fderiv ℝ)
    ((phaseMollifier_contDiff φ hφ δ).continuous_fderiv (by norm_num)) x v]
  rfl

private theorem integral_mul_convolution {d : ℕ} (a k f : Phase d → ℝ)
    (ha : Continuous a) (hac : HasCompactSupport a)
    (hk : Continuous k) (hkc : HasCompactSupport k) (hf : Integrable f) :
    Integrable (fun x => a x * (∫ y, f y * k (x-y) ∂volume)) volume ∧
    (∫ x, a x * (∫ y, f y * k (x - y) ∂volume) ∂volume =
      ∫ y, f y * (∫ x, a x * k (x - y) ∂volume) ∂volume) := by
  let K := tsupport a
  let F : Phase d × Phase d → ℝ := fun z => a z.1 * f z.2 * k (z.1 - z.2)
  obtain ⟨Ca, hCa⟩ := ha.bounded_above_of_compact_support hac
  obtain ⟨Ck, hCk⟩ := hk.bounded_above_of_compact_support hkc
  have hCa0 : 0 ≤ Ca := le_trans (norm_nonneg _) (hCa 0)
  have hCk0 : 0 ≤ Ck := le_trans (norm_nonneg _) (hCk 0)
  let H : Phase d × Phase d → ℝ := fun z =>
    Ca * Ck * (K.indicator (fun _ : Phase d => (1 : ℝ)) z.1) * ‖f z.2‖
  have hKconst : IntegrableOn (fun _ : Phase d => (1 : ℝ)) K volume :=
    integrableOn_const hac.isCompact.measure_ne_top
  have hKind : Integrable (K.indicator (fun _ : Phase d => (1 : ℝ))) volume :=
    hKconst.integrable_indicator hac.isCompact.measurableSet
  have hH : Integrable H (volume.prod volume) := by
    have hprod := (hKind.mul_prod hf.norm).const_mul (Ca * Ck)
    apply hprod.congr
    filter_upwards with z
    simp [H, mul_assoc]
  have hFmeas : AEStronglyMeasurable F (volume.prod volume) := by
    dsimp [F]
    have h1 : AEStronglyMeasurable (fun z : Phase d × Phase d => a z.1)
        (volume.prod volume) := (ha.comp continuous_fst).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun z : Phase d × Phase d => f z.2)
        (volume.prod volume) := hf.aestronglyMeasurable.comp_snd
    have h3 : AEStronglyMeasurable (fun z : Phase d × Phase d => k (z.1-z.2))
        (volume.prod volume) := (hk.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    exact (h1.mul h2).mul h3
  have hFbound : ∀ z, ‖F z‖ ≤ H z := by
    intro z
    rcases z with ⟨x,y⟩
    by_cases hx : x ∈ K
    · have haBound := hCa x
      have hkBound := hCk (x-y)
      dsimp [F, H, K]
      change x ∈ tsupport a at hx
      rw [Set.indicator_of_mem hx]
      calc
        ‖a x * f y * k (x-y)‖ = ‖a x‖ * ‖f y‖ * ‖k (x-y)‖ := by simp [mul_assoc]
        _ ≤ Ca * ‖f y‖ * Ck := by gcongr
        _ = Ca * Ck * 1 * |f y| := by rw [Real.norm_eq_abs]; ring
    · change x ∉ tsupport a at hx
      have hzero : a x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
      simp [F, H, K, hx, hzero]
  have hF : Integrable F (volume.prod volume) := hH.mono' hFmeas
    (Filter.Eventually.of_forall hFbound)
  have houter : Integrable
      (fun x => a x * (∫ y, f y * k (x-y) ∂volume)) volume := by
    have hsec := hF.integral_prod_left
    apply hsec.congr
    filter_upwards with x
    change (∫ y, a x * f y * k (x-y) ∂volume) =
      a x * (∫ y, f y * k (x-y) ∂volume)
    rw [← integral_const_mul]
    congr 1 with y
    ring
  refine ⟨houter, ?_⟩
  calc
    ∫ x, a x * (∫ y, f y * k (x-y) ∂volume) ∂volume =
        ∫ x, ∫ y, a x * f y * k (x-y) ∂volume ∂volume := by
      congr 1 with x
      rw [← integral_const_mul]
      congr 1 with y
      ring
    _ = ∫ y, ∫ x, a x * f y * k (x-y) ∂volume ∂volume :=
      integral_integral_swap hF
    _ = ∫ y, f y * (∫ x, a x * k (x-y) ∂volume) ∂volume := by
      congr 1 with y
      rw [← integral_const_mul]
      congr 1 with x
      ring

private theorem integral_mul_inner_convolution {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (a : Phase d → ℝ) (F : Phase d → E) (k : Phase d → E)
    (ha : Continuous a) (hac : HasCompactSupport a)
    (hk : Continuous k) (hkc : HasCompactSupport k) (hF : Integrable F volume) :
    Integrable (fun x => a x * (∫ y, inner ℝ (F y) (k (x-y)) ∂volume)) volume ∧
    (∫ x, a x * (∫ y, inner ℝ (F y) (k (x-y)) ∂volume) ∂volume =
      ∫ y, inner ℝ (F y) (∫ x, a x • k (x-y) ∂volume) ∂volume) := by
  let K := tsupport a
  let P : Phase d × Phase d → ℝ := fun z => a z.1 * inner ℝ (F z.2) (k (z.1-z.2))
  obtain ⟨Ca, hCa⟩ := ha.bounded_above_of_compact_support hac
  obtain ⟨Ck, hCk⟩ := hk.bounded_above_of_compact_support hkc
  have hCa0 : 0 ≤ Ca := le_trans (norm_nonneg _) (hCa 0)
  have hCk0 : 0 ≤ Ck := le_trans (norm_nonneg _) (hCk 0)
  let M : Phase d × Phase d → ℝ := fun z =>
    Ca * Ck * (K.indicator (fun _ : Phase d => (1 : ℝ)) z.1) * ‖F z.2‖
  have hKconst : IntegrableOn (fun _ : Phase d => (1 : ℝ)) K volume :=
    integrableOn_const hac.isCompact.measure_ne_top
  have hKind : Integrable (K.indicator (fun _ : Phase d => (1 : ℝ))) volume :=
    hKconst.integrable_indicator hac.isCompact.measurableSet
  have hM : Integrable M (volume.prod volume) := by
    have hprod := (hKind.mul_prod hF.norm).const_mul (Ca*Ck)
    apply hprod.congr
    filter_upwards with z
    simp [M, mul_assoc]
  have hPmeas : AEStronglyMeasurable P (volume.prod volume) := by
    dsimp [P]
    have ha' : AEStronglyMeasurable (fun z : Phase d × Phase d => a z.1)
        (volume.prod volume) := (ha.comp continuous_fst).aestronglyMeasurable
    have hF' : AEStronglyMeasurable (fun z : Phase d × Phase d => F z.2)
        (volume.prod volume) := hF.aestronglyMeasurable.comp_snd
    have hk' : AEStronglyMeasurable (fun z : Phase d × Phase d => k (z.1-z.2))
        (volume.prod volume) := (hk.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    have hi : AEStronglyMeasurable
        (fun z : Phase d × Phase d => inner ℝ (F z.2) (k (z.1-z.2)))
        (volume.prod volume) := by
      exact continuous_inner.comp_aestronglyMeasurable₂ hF' hk'
    exact ha'.mul hi
  have hPbound : ∀ z, ‖P z‖ ≤ M z := by
    intro z
    rcases z with ⟨x,y⟩
    by_cases hx : x ∈ K
    · have haBound := hCa x
      have hkBound := hCk (x-y)
      dsimp [P, M, K]
      change x ∈ tsupport a at hx
      rw [Set.indicator_of_mem hx]
      calc
        ‖a x * inner ℝ (F y) (k (x-y))‖ =
            ‖a x‖ * ‖inner ℝ (F y) (k (x-y))‖ := by simp
        _ ≤ Ca * (‖F y‖ * ‖k (x-y)‖) := by
          have hi : ‖inner ℝ (F y) (k (x-y))‖ ≤ ‖F y‖ * ‖k (x-y)‖ := by
            exact norm_inner_le_norm _ _
          exact mul_le_mul (hCa x) hi (norm_nonneg _) hCa0
        _ ≤ Ca * Ck * 1 * ‖F y‖ := by
          have hk' : ‖F y‖ * ‖k (x-y)‖ ≤ ‖F y‖ * Ck :=
            mul_le_mul_of_nonneg_left hkBound (norm_nonneg _)
          nlinarith [mul_le_mul_of_nonneg_left hk' hCa0]
    · change x ∉ tsupport a at hx
      have hzero : a x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
      simp [P, M, K, hx, hzero]
  have hP : Integrable P (volume.prod volume) := hM.mono' hPmeas
    (Filter.Eventually.of_forall hPbound)
  have hvec (y : Phase d) : Integrable
      (fun x => a x • k (x-y)) volume := by
    have hcont : Continuous (fun x => a x • k (x-y)) := by fun_prop
    have hcompact : HasCompactSupport (fun x => a x • k (x-y)) := by
      change IsCompact (tsupport (fun x => a x • k (x-y)))
      exact hac.isCompact.of_isClosed_subset (isClosed_tsupport _) <| by
        exact tsupport_smul_subset_left (fun x => a x) (fun x => k (x-y))
    exact hcont.integrable_of_hasCompactSupport hcompact
  have hinner (y : Phase d) :
      ∫ x, a x * inner ℝ (F y) (k (x-y)) ∂volume =
        inner ℝ (F y) (∫ x, a x • k (x-y) ∂volume) := by
    calc
      ∫ x, a x * inner ℝ (F y) (k (x-y)) ∂volume =
          ∫ x, inner ℝ (F y) (a x • k (x-y)) ∂volume := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun x => by simp [inner_smul_right]
      _ = inner ℝ (F y) (∫ x, a x • k (x-y) ∂volume) := integral_inner (hvec y) (F y)
  have houter : Integrable
      (fun x => a x * (∫ y, inner ℝ (F y) (k (x-y)) ∂volume)) volume := by
    have hsec := hP.integral_prod_left
    apply hsec.congr
    filter_upwards with x
    change (∫ y, a x * inner ℝ (F y) (k (x-y)) ∂volume) =
      a x * (∫ y, inner ℝ (F y) (k (x-y)) ∂volume)
    rw [← integral_const_mul]
  refine ⟨houter, ?_⟩
  calc
    ∫ x, a x * (∫ y, inner ℝ (F y) (k (x-y)) ∂volume) ∂volume =
        ∫ x, ∫ y, a x * inner ℝ (F y) (k (x-y)) ∂volume ∂volume := by
      congr 1 with x
      rw [← integral_const_mul]
    _ = ∫ y, ∫ x, a x * inner ℝ (F y) (k (x-y)) ∂volume ∂volume :=
      integral_integral_swap hP
    _ = ∫ y, inner ℝ (F y) (∫ x, a x • k (x-y) ∂volume) ∂volume := by
      congr 1 with y
      exact hinner y

private theorem gradient_neg_comp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x : E) :
    gradient (fun y => f (-y)) x = -gradient f (-x) := by
  have hfun : (fun y : E => f (-y)) = fun y => f ((-1 : ℝ) • y) := by
    funext y
    simp
  rw [hfun, gradient, gradient, fderiv_comp_smul]
  simp

private theorem phaseMollifier_even {d : ℕ} (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) (x : Phase d) :
    phaseMollifier φ δ (-x) = phaseMollifier φ δ x := by
  simp [phaseMollifier, hφ.2.2.1]

private theorem gradient_neg_of_even {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ)
    (heven : ∀ x, f (-x) = f x) (x : E) : gradient f (-x) = -gradient f x := by
  have hfun : (fun y : E => f (-y)) = f := funext heven
  have h := gradient_neg_comp f x
  rw [hfun] at h
  simpa using (congrArg Neg.neg h).symm

private theorem linearDrift_neg {d : ℕ} (direction : GKEK.KineticOperatorDirection)
    (γ : ℝ) (x : Phase d) : linearDrift direction γ (-x) = -linearDrift direction γ x := by
  rw [← linearDriftCLM_apply (d := d) direction γ (-x),
    ← linearDriftCLM_apply (d := d) direction γ x]
  simp

private theorem linearDrift_add {d : ℕ} (direction : GKEK.KineticOperatorDirection)
    (γ : ℝ) (x y : Phase d) :
    linearDrift direction γ (x+y) = linearDrift direction γ x + linearDrift direction γ y := by
  calc
    linearDrift direction γ (x+y) = linearDriftCLM direction γ (x+y) :=
      (linearDriftCLM_apply direction γ (x+y)).symm
    _ = linearDriftCLM direction γ x + linearDriftCLM direction γ y := map_add _ _ _
    _ = linearDrift direction γ x + linearDrift direction γ y := by
      rw [linearDriftCLM_apply, linearDriftCLM_apply]

private theorem driftDerivativeKernel {d : ℕ} (direction : GKEK.KineticOperatorDirection)
    (γ : ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) :
    Continuous (fun z => fderiv ℝ (phaseMollifier φ δ) z (linearDrift direction γ z)) ∧
      HasCompactSupport (fun z =>
        fderiv ℝ (phaseMollifier φ δ) z (linearDrift direction γ z)) := by
  let ρ := phaseMollifier φ δ
  let k : Phase d → ℝ := fun z => fderiv ℝ ρ z (linearDrift direction γ z)
  have hρ : ContDiff ℝ ∞ ρ := phaseMollifier_contDiff φ hφ δ
  have hgrad : Continuous (gradient ρ) := continuous_gradient_of_contDiff ρ hρ
  have hb : Continuous (linearDrift direction γ) :=
    (linearDriftCLM (d := d) direction γ).continuous.congr fun z : Phase d =>
      linearDriftCLM_apply (d := d) direction γ z
  have hcont : Continuous k := by
    have hEq (z : Phase d) : k z = inner ℝ (gradient ρ z) (linearDrift direction γ z) := by
      dsimp [k]
      exact inner_gradient_left.symm
    have hinner : Continuous (fun z : Phase d =>
        inner ℝ (gradient ρ z) (linearDrift direction γ z)) :=
      continuous_inner.comp (hgrad.prodMk hb)
    exact hinner.congr fun z => (hEq z).symm
  have hρsupport : tsupport ρ ⊆ Metric.closedBall 0 δ.1 :=
    phaseMollifier_tsupport_subset φ hφ δ
  have hksupport : tsupport k ⊆ tsupport ρ := by
    change closure (Function.support k) ⊆ tsupport ρ
    apply closure_minimal _ (isClosed_tsupport ρ)
    intro z hz
    by_contra hnot
    have hderiv : fderiv ℝ ρ z = 0 := fderiv_of_notMem_tsupport ℝ hnot
    have hkzero : k z = 0 := by simp [k, hderiv]
    exact (Function.mem_support.mp hz) hkzero
  have hcompact : HasCompactSupport k := by
    change IsCompact (tsupport k)
    exact (isCompact_closedBall (0 : Phase d) δ.1).of_isClosed_subset
      (isClosed_tsupport k) (hksupport.trans hρsupport)
  change Continuous k ∧ HasCompactSupport k
  exact ⟨hcont, hcompact⟩

private theorem integrable_inner_translate {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : Phase d → E) (hF : Integrable F volume) (k : Phase d → E)
    (hk : Continuous k) (hkc : HasCompactSupport k) (x : Phase d) :
    Integrable (fun y => inner ℝ (F y) (k (x-y))) volume := by
  obtain ⟨C, hC⟩ := hk.bounded_above_of_compact_support hkc
  apply (hF.norm.const_mul C).mono'
  · exact continuous_inner.comp_aestronglyMeasurable₂ hF.aestronglyMeasurable
      (hk.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · filter_upwards with y
    calc
      ‖inner ℝ (F y) (k (x-y))‖ ≤ ‖F y‖ * ‖k (x-y)‖ := norm_inner_le_norm _ _
      _ ≤ ‖F y‖ * C := mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
      _ = C * ‖F y‖ := by ring

private theorem integrable_mul_translate {d : ℕ} (f : Phase d → ℝ)
    (hf : Integrable f volume) (k : Phase d → ℝ) (hk : Continuous k)
    (hkc : HasCompactSupport k) (x : Phase d) :
    Integrable (fun y => f y * k (x-y)) volume := by
  obtain ⟨C, hC⟩ := hk.bounded_above_of_compact_support hkc
  apply (hf.norm.const_mul C).mono'
  · exact hf.aestronglyMeasurable.mul
      (hk.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · filter_upwards with y
    calc
      ‖f y * k (x-y)‖ = ‖f y‖ * ‖k (x-y)‖ := norm_mul _ _
      _ ≤ ‖f y‖ * C := mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
      _ = C * ‖f y‖ := by ring

private theorem phaseMollify_linearDrift_fderiv_decomp {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f : Phase d → ℝ) (hf : Integrable f volume)
    (hfb : Integrable (fun y => f y • linearDrift direction γ y) volume)
    (x : Phase d) :
    fderiv ℝ (phaseMollify φ δ f) x (linearDrift direction γ x) =
      (∫ y, inner ℝ (f y • linearDrift direction γ y)
        (gradient (phaseMollifier φ δ) (x-y)) ∂volume) +
      ∫ y, f y * fderiv ℝ (phaseMollifier φ δ) (x-y)
        (linearDrift direction γ (x-y)) ∂volume := by
  let ρ := phaseMollifier φ δ
  have hρ := phaseMollifier_contDiff φ hφ δ
  have hρcompact : HasCompactSupport ρ := by
    change IsCompact (tsupport ρ)
    exact (isCompact_closedBall (0 : Phase d) δ.1).of_isClosed_subset
      (isClosed_tsupport ρ) (phaseMollifier_tsupport_subset φ hφ δ)
  have hgrad : Continuous (gradient ρ) := continuous_gradient_of_contDiff ρ hρ
  have hgradcompact : HasCompactSupport (gradient ρ) :=
    gradient_hasCompactSupport_of_contDiff ρ hρcompact
  obtain ⟨hkcont, hkcompact⟩ := driftDerivativeKernel direction γ φ hφ δ
  have hIA : Integrable (fun y => inner ℝ (f y • linearDrift direction γ y)
      (gradient ρ (x-y))) volume :=
    integrable_inner_translate _ hfb (gradient ρ) hgrad hgradcompact x
  have hIB : Integrable (fun y => f y *
      fderiv ℝ ρ (x-y) (linearDrift direction γ (x-y))) volume := by
    convert integrable_mul_translate f hf
      (fun z => fderiv ℝ ρ z (linearDrift direction γ z)) hkcont hkcompact x using 1
  have hline (y : Phase d) : linearDrift direction γ x =
      linearDrift direction γ y + linearDrift direction γ (x-y) := by
    calc
      linearDrift direction γ x = linearDrift direction γ (y + (x-y)) := by
        congr 1; abel
      _ = linearDrift direction γ y + linearDrift direction γ (x-y) :=
        linearDrift_add direction γ y (x-y)
  have hterm (y : Phase d) :
      f y * fderiv ℝ ρ (x-y) (linearDrift direction γ x) =
        inner ℝ (f y • linearDrift direction γ y) (gradient ρ (x-y)) +
          f y * fderiv ℝ ρ (x-y) (linearDrift direction γ (x-y)) := by
    rw [hline y, map_add]
    have hgradTerm : f y * fderiv ℝ ρ (x-y) (linearDrift direction γ y) =
        inner ℝ (f y • linearDrift direction γ y) (gradient ρ (x-y)) := by
      rw [← inner_gradient_left]
      rw [inner_smul_left, real_inner_comm]
      simp
    rw [mul_add, hgradTerm]
  calc
    fderiv ℝ (phaseMollify φ δ f) x (linearDrift direction γ x) =
        ∫ y, f y * fderiv ℝ ρ (x-y) (linearDrift direction γ x) ∂volume := by
      simpa [ρ] using phaseMollify_fderiv_integral φ hφ δ f hf x
        (linearDrift direction γ x)
    _ = (∫ y, inner ℝ (f y • linearDrift direction γ y)
          (gradient ρ (x-y)) ∂volume) +
        ∫ y, f y * fderiv ℝ ρ (x-y) (linearDrift direction γ (x-y)) ∂volume := by
      rw [← integral_add hIA hIB]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hterm

private theorem phaseMollify_test_gradient_pairing {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (a : Phase d → ℝ) (ha : GKEK.IsPhaseTest a) (x : Phase d) :
    inner ℝ (linearDrift direction γ x) (gradient (phaseMollify φ δ a) x) =
      -∫ y, a y * inner ℝ (linearDrift direction γ x)
        (gradient (phaseMollifier φ δ) (y-x)) ∂volume := by
  let ρ := phaseMollifier φ δ
  have hderiv := phaseMollify_fderiv_integral φ hφ δ a
    (ha.1.continuous.integrable_of_hasCompactSupport ha.2) x (linearDrift direction γ x)
  have heven (z : Phase d) : ρ (-z) = ρ z := phaseMollifier_even φ hφ δ z
  have hgradneg (z : Phase d) : gradient ρ (-z) = -gradient ρ z :=
    gradient_neg_of_even ρ heven z
  rw [real_inner_comm, inner_gradient_left]
  rw [hderiv]
  rw [← integral_neg]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    change a y * (fderiv ℝ (phaseMollifier φ δ) (x-y))
        (linearDrift direction γ x) =
      -(a y * inner ℝ (linearDrift direction γ x)
        (gradient (phaseMollifier φ δ) (y-x)))
    have harg : x-y = -(y-x) := by abel
    have hfd : fderiv ℝ (phaseMollifier φ δ) (x-y) (linearDrift direction γ x) =
        inner ℝ (gradient (phaseMollifier φ δ) (x-y)) (linearDrift direction γ x) :=
      (inner_gradient_left).symm
    have hgn : gradient (phaseMollifier φ δ) (x-y) =
        -gradient (phaseMollifier φ δ) (y-x) := by
      rw [harg]
      simpa [ρ] using hgradneg (y-x)
    rw [hfd, real_inner_comm, hgn]
    simp

private theorem integral_fderiv_mul_mollifier_eq_fderiv_phaseMollify {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (a : Phase d → ℝ) (ha : GKEK.IsPhaseTest a) (y v : Phase d) :
    ∫ x, fderiv ℝ a x v * phaseMollifier φ δ (x-y) ∂volume =
      fderiv ℝ (phaseMollify φ δ a) y v := by
  let ρ := phaseMollifier φ δ
  let k : Phase d → ℝ := fun x => ρ (x-y)
  have hρ : ContDiff ℝ ∞ ρ := phaseMollifier_contDiff φ hφ δ
  have hρcompact : HasCompactSupport ρ := by
    change IsCompact (tsupport ρ)
    exact (isCompact_closedBall (0 : Phase d) δ.1).of_isClosed_subset
      (isClosed_tsupport ρ) (phaseMollifier_tsupport_subset φ hφ δ)
  have hkcompact : HasCompactSupport k := by
    let S := (fun x : Phase d => x+y) '' tsupport ρ
    have hS : IsCompact S := hρcompact.isCompact.image (continuous_id.add continuous_const)
    have hsub : tsupport k ⊆ S := by
      change closure (Function.support k) ⊆ S
      apply closure_minimal _ hS.isClosed
      intro x hx
      exact ⟨x-y, subset_tsupport ρ (Function.mem_support.mp hx), by simp⟩
    change IsCompact (tsupport k)
    exact hS.of_isClosed_subset (isClosed_tsupport k) hsub
  have hk : ContDiff ℝ ∞ k := hρ.comp (by fun_prop)
  let sa := hkcompact.toSchwartzMap hk
  let sb := ha.2.toSchwartzMap ha.1
  have hsa_eq : (sa : Phase d → ℝ) = k := by funext x; rfl
  have hsb_eq : (sb : Phase d → ℝ) = a := by funext x; rfl
  have hparts := SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left
    (μ := volume) sa sb v
  have hsaDeriv : (LineDeriv.lineDerivOp v sa) =
      fun x => fderiv ℝ k x v := by
    funext x
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hsa_eq]
  have hsbDeriv : (LineDeriv.lineDerivOp v sb) =
      fun x => fderiv ℝ a x v := by
    funext x
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hsb_eq]
  rw [hsa_eq, hsb_eq, hsaDeriv, hsbDeriv] at hparts
  have hkderiv (x : Phase d) : fderiv ℝ k x v = fderiv ℝ ρ (x-y) v := by
    dsimp [k]
    exact congrArg (fun L : Phase d →L[ℝ] ℝ => L v)
      (fderiv_comp_sub (𝕜 := ℝ) (f := ρ) y)
  simp_rw [hkderiv] at hparts
  have hodd (z : Phase d) : fderiv ℝ ρ (-z) v = -fderiv ℝ ρ z v := by
    rw [← inner_gradient_left, ← inner_gradient_left,
      gradient_neg_of_even ρ (phaseMollifier_even φ hφ δ) z]
    simp
  have hderiv := phaseMollify_fderiv_integral φ hφ δ a
    (ha.1.continuous.integrable_of_hasCompactSupport ha.2) y v
  have hkernel (x : Phase d) : fderiv ℝ ρ (y-x) v = -fderiv ℝ ρ (x-y) v := by
    rw [show y-x = -(x-y) by abel, hodd]
  rw [hderiv]
  calc
    (∫ x, fderiv ℝ a x v * ρ (x-y) ∂volume) =
        ∫ x, k x * fderiv ℝ a x v ∂volume := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun x => by simp [k, mul_comm]
    _ = -∫ x, fderiv ℝ ρ (x-y) v * a x ∂volume := hparts
    _ = ∫ x, a x * fderiv ℝ ρ (y-x) v ∂volume := by
          rw [← integral_neg]
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun x => by
            change -(fderiv ℝ ρ (x-y) v * a x) =
              a x * fderiv ℝ ρ (y-x) v
            rw [hkernel x]
            ring

private theorem commutatorKernel_even {d : ℕ} (direction : GKEK.KineticOperatorDirection)
    (γ : ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (x : Phase d) :
    commutatorKernel direction γ φ δ (-x) = commutatorKernel direction γ φ δ x := by
  have heven (z : Phase d) :
      phaseMollifier φ δ (-z) = phaseMollifier φ δ z := phaseMollifier_even φ hφ δ z
  have hgrad : gradient (phaseMollifier φ δ) (-x) =
      -gradient (phaseMollifier φ δ) x := by
    have hfun : (fun y : Phase d => phaseMollifier φ δ (-y)) =
        phaseMollifier φ δ := funext heven
    have h := gradient_neg_comp (phaseMollifier φ δ) x
    rw [hfun] at h
    simpa using (congrArg Neg.neg h).symm
  change inner ℝ (linearDrift direction γ (-x))
      (gradient (phaseMollifier φ δ) (-x)) -
        γ * (d : ℝ) * phaseMollifier φ δ (-x) =
      inner ℝ (linearDrift direction γ x) (gradient (phaseMollifier φ δ) x) -
        γ * (d : ℝ) * phaseMollifier φ δ x
  rw [linearDrift_neg, hgrad, heven]
  simp

private theorem commutator_as_kernelConvolution {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f : Phase d → ℝ) (hf : Integrable f volume) (x : Phase d) :
    commutator (fun z : ℝ × Phase d => f z.2) direction γ φ δ 0 x =
      ∫ y, f y * commutatorKernel direction γ φ δ (x-y) ∂volume := by
  let k := commutatorKernel direction γ φ δ
  have hkcont : Continuous k := by
    let ρ := phaseMollifier φ δ
    have hρ := phaseMollifier_contDiff φ hφ δ
    have hgrad : Continuous (gradient ρ) := continuous_gradient_of_contDiff ρ hρ
    have hb : Continuous (linearDrift direction γ) :=
      (linearDriftCLM (d := d) direction γ).continuous.congr fun z : Phase d =>
        linearDriftCLM_apply (d := d) direction γ z
    change Continuous (commutatorKernel direction γ φ δ)
    unfold commutatorKernel linearDriftDerivative
    exact (continuous_inner.comp (hb.prodMk hgrad)).sub (continuous_const.mul hρ.continuous)
  have hkcompact : HasCompactSupport k := by
    let ρ := phaseMollifier φ δ
    have hρsupport : tsupport ρ ⊆ Metric.closedBall 0 δ.1 :=
      phaseMollifier_tsupport_subset φ hφ δ
    have hsupp : tsupport k ⊆ tsupport ρ := by
      change closure (Function.support k) ⊆ tsupport ρ
      apply closure_minimal _ (isClosed_tsupport ρ)
      intro z hz
      by_contra hnot
      have hρzero : ρ z = 0 := (notMem_tsupport_iff_eventuallyEq.mp hnot).eq_of_nhds
      have hderiv : fderiv ℝ ρ z = 0 := fderiv_of_notMem_tsupport ℝ hnot
      have hgradzero : gradient ρ z = 0 := by simp [gradient, hderiv]
      have hkzero : k z = 0 := by
        simp [k, commutatorKernel, linearDriftDerivative, ρ, hρzero, hgradzero]
      exact (Function.mem_support.mp hz) hkzero
    change IsCompact (tsupport k)
    exact (isCompact_closedBall (0 : Phase d) δ.1).of_isClosed_subset
      (isClosed_tsupport k) (hsupp.trans hρsupport)
  have hkint : Integrable k volume := hkcont.integrable_of_hasCompactSupport hkcompact
  have hkmean : ∫ y, k y ∂volume = 0 :=
    commutatorKernel_meanZero_spatialAlgebra direction γ φ hφ δ
  obtain ⟨Ck, hCk⟩ := hkcont.bounded_above_of_compact_support hkcompact
  have hfirst : Integrable (fun y => f y * k (x-y)) volume := by
    apply (hf.norm.const_mul Ck).mono'
    · exact hf.aestronglyMeasurable.mul
        (hkcont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_eq_abs]
      calc
        |f y * k (x-y)| = |f y| * |k (x-y)| := abs_mul _ _
        _ ≤ |f y| * Ck := by gcongr; exact hCk (x-y)
        _ = Ck * ‖f y‖ := by rw [← Real.norm_eq_abs]; ring
  let kt : Phase d → ℝ := fun y => k (x-y)
  have htcont : Continuous kt := hkcont.comp (continuous_const.sub continuous_id)
  have htsupport : HasCompactSupport kt := by
    let S := (fun z : Phase d => x-z) '' tsupport k
    have hScompact : IsCompact S := hkcompact.isCompact.image (continuous_const.sub continuous_id)
    have hsupp : tsupport kt ⊆ S := by
      change closure (Function.support kt) ⊆ S
      apply closure_minimal _ hScompact.isClosed
      intro y hy
      have hky : k (x-y) ≠ 0 := Function.mem_support.mp hy
      exact ⟨x-y, subset_tsupport k hky, by abel⟩
    change IsCompact (tsupport kt)
    exact hScompact.of_isClosed_subset (isClosed_tsupport kt) hsupp
  have htint : Integrable kt volume := htcont.integrable_of_hasCompactSupport htsupport
  have hsecond : Integrable (fun y => f x * k (x-y)) volume := htint.const_mul (f x)
  have hshift : ∫ y, k (x-y) ∂volume = ∫ y, k y ∂volume := by
    calc
      ∫ y, k (x-y) ∂volume = ∫ y, k (y-x) ∂volume := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by
          calc
            k (x-y) = k (-(y-x)) := congrArg k (by abel_nf)
            _ = k (y-x) := by
              simpa [k] using commutatorKernel_even direction γ φ hφ δ (y-x)
      _ = ∫ y, k y ∂volume := integral_sub_right_eq_self k x
  have hsplit (y : Phase d) :
      (f y - f x) * k (x-y) = f y * k (x-y) - f x * k (x-y) := by ring
  change (∫ y, (f y - f x) * k (x-y) ∂volume) =
    ∫ y, f y * commutatorKernel direction γ φ δ (x-y) ∂volume
  calc
    (∫ y, (f y - f x) * k (x-y) ∂volume) =
        ∫ y, (f y * k (x-y) - f x * k (x-y)) ∂volume := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall hsplit
    _ = ∫ y, f y * k (x-y) ∂volume - ∫ y, f x * k (x-y) ∂volume :=
      integral_sub hfirst hsecond
    _ = ∫ y, f y * k (x-y) ∂volume := by
      rw [integral_const_mul, hshift, hkmean]
      ring

private theorem linearDrift_convolution_pairing {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f : Phase d → ℝ) (hf : Integrable f volume)
    (hfb : Integrable (fun y => f y • linearDrift direction γ y) volume)
    (a : Phase d → ℝ) (ha : GKEK.IsPhaseTest a) :
    (∫ x, a x * fderiv ℝ (phaseMollify φ δ f) x
        (linearDrift direction γ x) ∂volume) -
      linearDriftDistributionPairing direction γ f (phaseMollify φ δ a) =
      ∫ x, a x * commutator (fun z : ℝ × Phase d => f z.2)
        direction γ φ δ 0 x ∂volume := by
  let ρ := phaseMollifier φ δ
  let k : Phase d → ℝ := fun z =>
    fderiv ℝ ρ z (linearDrift direction γ z)
  let K : Phase d → ℝ := commutatorKernel direction γ φ δ
  have hρ : ContDiff ℝ ∞ ρ := phaseMollifier_contDiff φ hφ δ
  have hρcompact : HasCompactSupport ρ := by
    change IsCompact (tsupport ρ)
    exact (isCompact_closedBall (0 : Phase d) δ.1).of_isClosed_subset
      (isClosed_tsupport ρ) (phaseMollifier_tsupport_subset φ hφ δ)
  have hgrad : Continuous (gradient ρ) := continuous_gradient_of_contDiff ρ hρ
  have hgradcompact : HasCompactSupport (gradient ρ) :=
    gradient_hasCompactSupport_of_contDiff ρ hρcompact
  have hKcompact : HasCompactSupport K := by
    have hsupp : tsupport K ⊆ tsupport ρ := by
      change closure (Function.support K) ⊆ tsupport ρ
      apply closure_minimal _ (isClosed_tsupport ρ)
      intro z hz
      by_contra hnot
      have hzero : ρ z = 0 := (notMem_tsupport_iff_eventuallyEq.mp hnot).eq_of_nhds
      have hderiv : fderiv ℝ ρ z = 0 := fderiv_of_notMem_tsupport ℝ hnot
      have hgradzero : gradient ρ z = 0 := by simp [gradient, hderiv]
      have hKzero : K z = 0 := by
        simp [K, commutatorKernel, linearDriftDerivative, ρ, hzero, hgradzero]
      exact (Function.mem_support.mp hz) hKzero
    change IsCompact (tsupport K)
    exact hρcompact.isCompact.of_isClosed_subset (isClosed_tsupport K) hsupp
  obtain ⟨hkcont, hkcompact⟩ := driftDerivativeKernel direction γ φ hφ δ
  have hconvtest : GKEK.IsPhaseTest (phaseMollify φ δ a) :=
    phaseMollify_isPhaseTest φ hφ δ a ha
  have hpair := integral_mul_inner_convolution a
    (fun y => f y • linearDrift direction γ y) (gradient ρ)
    ha.1.continuous ha.2 hgrad hgradcompact hfb
  have hkswap := integral_mul_convolution a k f
    ha.1.continuous ha.2 hkcont hkcompact hf
  have hρswap := integral_mul_convolution a ρ f
    ha.1.continuous ha.2 hρ.continuous hρcompact hf
  have hKswap := integral_mul_convolution a K f
    ha.1.continuous ha.2 (by
      change Continuous (commutatorKernel direction γ φ δ)
      let bcont : Continuous (linearDrift direction γ) :=
        (linearDriftCLM (d := d) direction γ).continuous.congr fun z =>
          linearDriftCLM_apply (d := d) direction γ z
      change Continuous (fun z => inner ℝ (linearDrift direction γ z)
        (gradient ρ z) - γ * (d : ℝ) * ρ z)
      exact (continuous_inner.comp (bcont.prodMk hgrad)).sub
        (continuous_const.mul hρ.continuous)) hKcompact hf
  have hpoint (x : Phase d) := phaseMollify_linearDrift_fderiv_decomp
    direction γ φ hφ δ f hf hfb x
  have hleftEq :
      (∫ x, a x * fderiv ℝ (phaseMollify φ δ f) x
        (linearDrift direction γ x) ∂volume) =
        (∫ y, f y * (∫ x, a x * k (x-y) ∂volume) ∂volume) +
        (∫ y, inner ℝ (f y • linearDrift direction γ y)
          (∫ x, a x • gradient ρ (x-y) ∂volume) ∂volume) := by
    calc
      _ = ∫ x, a x *
          ((∫ y, inner ℝ (f y • linearDrift direction γ y)
            (gradient ρ (x-y)) ∂volume) +
          (∫ y, f y * k (x-y) ∂volume)) ∂volume := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun x => by
              simpa [k, ρ] using congrArg (fun z : ℝ => a x * z) (hpoint x)
      _ = (∫ x, a x * (∫ y, inner ℝ (f y • linearDrift direction γ y)
            (gradient ρ (x-y)) ∂volume) ∂volume) +
          ∫ x, a x * (∫ y, f y * k (x-y) ∂volume) ∂volume := by
            calc
              _ = ∫ x, (a x * (∫ y, inner ℝ (f y • linearDrift direction γ y)
                    (gradient ρ (x-y)) ∂volume) +
                  a x * (∫ y, f y * k (x-y) ∂volume)) ∂volume := by
                    apply integral_congr_ae
                    exact Filter.Eventually.of_forall fun x => by ring
              _ = _ := integral_add hpair.1 hkswap.1
      _ = _ := by rw [hpair.2, hkswap.2]; ring
  have htestGrad :
      (∫ y, f y * inner ℝ (linearDrift direction γ y)
        (gradient (phaseMollify φ δ a) y) ∂volume) =
        -(∫ y, inner ℝ (f y • linearDrift direction γ y)
          (∫ x, a x • gradient ρ (x-y) ∂volume) ∂volume) := by
    have hvec (y : Phase d) : Integrable
        (fun x => a x • gradient ρ (x-y)) volume := by
      have hcont : Continuous (fun x => a x • gradient ρ (x-y)) :=
        continuous_smul.comp (ha.1.continuous.prodMk
          (hgrad.comp (continuous_id.sub (continuous_const : Continuous fun _ : Phase d => y))))
      have hcompact : HasCompactSupport (fun x => a x • gradient ρ (x-y)) := by
        change IsCompact (tsupport (fun x => a x • gradient ρ (x-y)))
        exact ha.2.isCompact.of_isClosed_subset (isClosed_tsupport _) <|
          tsupport_smul_subset_left (fun x => a x) (fun x => gradient ρ (x-y))
      exact hcont.integrable_of_hasCompactSupport hcompact
    have hscalar (y : Phase d) :
        ∫ x, a x * inner ℝ (linearDrift direction γ y)
          (gradient ρ (x-y)) ∂volume =
          inner ℝ (linearDrift direction γ y)
            (∫ x, a x • gradient ρ (x-y) ∂volume) := by
      calc
        _ = ∫ x, inner ℝ (linearDrift direction γ y)
              (a x • gradient ρ (x-y)) ∂volume := by
                apply integral_congr_ae
                exact Filter.Eventually.of_forall fun x => by
                  simp [inner_smul_right]
        _ = _ := integral_inner (hvec y) (linearDrift direction γ y)
    have hpoint (y : Phase d) :
        f y * inner ℝ (linearDrift direction γ y)
          (gradient (phaseMollify φ δ a) y) =
        -inner ℝ (f y • linearDrift direction γ y)
          (∫ x, a x • gradient ρ (x-y) ∂volume) := by
      rw [phaseMollify_test_gradient_pairing direction γ φ hφ δ a ha y, hscalar y]
      simp [inner_smul_left]
      ring
    calc
      _ = ∫ y, -inner ℝ (f y • linearDrift direction γ y)
            (∫ x, a x • gradient ρ (x-y) ∂volume) ∂volume := by
              apply integral_congr_ae
              exact Filter.Eventually.of_forall hpoint
      _ = _ := integral_neg _
  have hcommPoint (x : Phase d) :=
    commutator_as_kernelConvolution direction γ φ hφ δ f hf x
  have hcommIntegrable : Integrable
      (fun x => a x * commutator (fun z : ℝ × Phase d => f z.2)
        direction γ φ δ 0 x) volume := by
    apply hKswap.1.congr
    filter_upwards with x
    rw [hcommPoint x]
  obtain ⟨Ctest, hCtest⟩ := hconvtest.1.continuous.bounded_above_of_compact_support
    hconvtest.2
  have htestint : Integrable (fun y => f y * phaseMollify φ δ a y) volume :=
    hf.mul_bdd hconvtest.1.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => hCtest y)
  have hgradtest : Continuous (gradient (phaseMollify φ δ a)) :=
    continuous_gradient_of_contDiff _ hconvtest.1
  have hgradtestcompact : HasCompactSupport (gradient (phaseMollify φ δ a)) :=
    gradient_hasCompactSupport_of_contDiff _ hconvtest.2
  let gtest : Phase d → Phase d := fun z => gradient (phaseMollify φ δ a) (-z)
  have hgtest : Continuous gtest := hgradtest.comp (continuous_neg.comp continuous_id)
  have hgtestcompact : HasCompactSupport gtest := by
    change IsCompact (tsupport gtest)
    let S := (fun z : Phase d => -z) '' tsupport (gradient (phaseMollify φ δ a))
    have hScompact : IsCompact S := hgradtestcompact.isCompact.image
      (continuous_neg : Continuous fun z : Phase d => -z)
    have hsupp : tsupport gtest ⊆ S := by
      change closure (Function.support gtest) ⊆ S
      apply closure_minimal _ hScompact.isClosed
      intro z hz
      have hg : gradient (phaseMollify φ δ a) (-z) ≠ 0 := Function.mem_support.mp hz
      exact ⟨-z, subset_tsupport _ hg, by simp⟩
    exact hScompact.of_isClosed_subset (isClosed_tsupport gtest) hsupp
  have hforceGradInt : Integrable
      (fun y => inner ℝ (f y • linearDrift direction γ y)
        (gradient (phaseMollify φ δ a) y)) volume := by
    have h := integrable_inner_translate _ hfb gtest hgtest hgtestcompact (0 : Phase d)
    apply h.congr
    filter_upwards with y
    simp [gtest]
  have hfirstIntegrable : Integrable
      (fun y => f y * inner ℝ (linearDrift direction γ y)
        (gradient (phaseMollify φ δ a) y)) volume := by
    apply hforceGradInt.congr
    filter_upwards with y
    simp
  have hsecondIntegrable : Integrable
      (fun y => f y * (γ * (d : ℝ) * phaseMollify φ δ a y)) volume := by
    have h := htestint.const_mul (γ * (d : ℝ))
    apply h.congr
    filter_upwards with y
    ring
  have hpairing : linearDriftDistributionPairing direction γ f
      (phaseMollify φ δ a) =
        -(∫ y, f y * inner ℝ (linearDrift direction γ y)
          (gradient (phaseMollify φ δ a) y) ∂volume) +
        γ * (d : ℝ) * ∫ y, f y * phaseMollify φ δ a y ∂volume := by
    have hsub : Integrable (fun y => f y *
        (inner ℝ (linearDrift direction γ y)
          (gradient (phaseMollify φ δ a) y) -
          γ * (d : ℝ) * phaseMollify φ δ a y)) volume := by
      have h := hfirstIntegrable.sub hsecondIntegrable
      apply h.congr
      filter_upwards with y
      change f y * inner ℝ (linearDrift direction γ y)
          (gradient (phaseMollify φ δ a) y) -
          f y * (γ * (d : ℝ) * phaseMollify φ δ a y) =
        f y * (inner ℝ (linearDrift direction γ y)
          (gradient (phaseMollify φ δ a) y) -
          γ * (d : ℝ) * phaseMollify φ δ a y)
      rw [mul_sub]
    unfold linearDriftDistributionPairing
    rw [show (fun y => f y * (inner ℝ (linearDrift direction γ y)
        (gradient (phaseMollify φ δ a) y) - γ * (d : ℝ) * phaseMollify φ δ a y)) =
        fun y => f y * inner ℝ (linearDrift direction γ y)
          (gradient (phaseMollify φ δ a) y) -
          f y * (γ * (d : ℝ) * phaseMollify φ δ a y) from funext fun y => by ring]
    rw [integral_sub hfirstIntegrable hsecondIntegrable]
    have hmul : (fun y => f y * (γ * (d : ℝ) * phaseMollify φ δ a y)) =
        fun y => γ * (d : ℝ) * (f y * phaseMollify φ δ a y) := by
      funext y
      ring
    rw [hmul, integral_const_mul]
    ring
  have hdecomp :
      (∫ y, f y * (∫ x, a x * k (x-y) ∂volume) ∂volume) -
        γ * (d : ℝ) * ∫ y, f y * phaseMollify φ δ a y ∂volume =
      ∫ x, a x * (∫ y, f y * (k (x-y) - γ * (d : ℝ) * ρ (x-y)) ∂volume) ∂volume := by
    have htestTransfer :
        ∫ y, f y * phaseMollify φ δ a y ∂volume =
          ∫ x, a x * (∫ y, f y * ρ (x-y) ∂volume) ∂volume := by
      have hconvSymm (y : Phase d) :
          phaseMollify φ δ a y = ∫ x, a x * ρ (x-y) ∂volume := by
        unfold phaseMollify
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          change a x * phaseMollifier φ δ (y-x) = a x * ρ (x-y)
          have harg : y-x = -(x-y) := by abel
          have heven : phaseMollifier φ δ (y-x) = ρ (x-y) := by
            rw [harg]
            simpa [ρ] using phaseMollifier_even φ hφ δ (x-y)
          exact congrArg (fun z : ℝ => a x * z) heven
      calc
        _ = ∫ y, f y * (∫ x, a x * ρ (x-y) ∂volume) ∂volume := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun y => by
            change f y * phaseMollify φ δ a y =
              f y * (∫ x, a x * ρ (x-y) ∂volume)
            rw [hconvSymm y]
        _ = _ := hρswap.2.symm
    calc
      _ = (∫ x, a x * (∫ y, f y * k (x-y) ∂volume) ∂volume) -
          γ * (d : ℝ) * ∫ x, a x * (∫ y, f y * ρ (x-y) ∂volume) ∂volume := by
            rw [← hkswap.2, htestTransfer]
      _ = ∫ x, (a x * (∫ y, f y * k (x-y) ∂volume) -
          γ * (d : ℝ) * (a x * (∫ y, f y * ρ (x-y) ∂volume))) ∂volume := by
            rw [← integral_const_mul, ← integral_sub hkswap.1
              (hρswap.1.const_mul (γ * (d : ℝ)))]
      _ = _ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          have hkx : Integrable (fun y => f y * k (x-y)) volume :=
            integrable_mul_translate f hf k hkcont hkcompact x
          have hρx : Integrable (fun y => f y * ρ (x-y)) volume :=
            integrable_mul_translate f hf ρ hρ.continuous hρcompact x
          have hρxc : Integrable
              (fun y => f y * (γ * (d : ℝ) * ρ (x-y))) := by
            have h := hρx.const_mul (γ * (d : ℝ))
            apply h.congr
            filter_upwards with y
            ring
          have hinner :
              ∫ y, f y * (k (x-y) - γ * (d : ℝ) * ρ (x-y)) ∂volume =
                (∫ y, f y * k (x-y) ∂volume) -
                  γ * (d : ℝ) * ∫ y, f y * ρ (x-y) ∂volume := by
            have hfun : (fun y => f y * (k (x-y) - γ * (d : ℝ) * ρ (x-y))) =
                fun y => f y * k (x-y) - f y * (γ * (d : ℝ) * ρ (x-y)) := by
              funext y
              ring
            rw [hfun, integral_sub hkx hρxc]
            have hmul : (fun y => f y * (γ * (d : ℝ) * ρ (x-y))) =
                fun y => γ * (d : ℝ) * (f y * ρ (x-y)) := by
              funext y
              ring
            rw [hmul, integral_const_mul]
          change a x * (∫ y, f y * k (x-y) ∂volume) -
              γ * (d : ℝ) * (a x * (∫ y, f y * ρ (x-y) ∂volume)) =
            a x * (∫ y, f y * (k (x-y) - γ * (d : ℝ) * ρ (x-y)) ∂volume)
          rw [hinner]
          ring
  have hKform (z : Phase d) :
      K z = k z - γ * (d : ℝ) * ρ z := by
    have hinner : inner ℝ (linearDrift direction γ z) (gradient ρ z) =
        fderiv ℝ ρ z (linearDrift direction γ z) := by
      rw [real_inner_comm, inner_gradient_left]
    simp [K, k, commutatorKernel, linearDriftDerivative, ρ, hinner]
  calc
    (∫ x, a x * fderiv ℝ (phaseMollify φ δ f) x
        (linearDrift direction γ x) ∂volume) -
      linearDriftDistributionPairing direction γ f (phaseMollify φ δ a) =
      (∫ y, f y * (∫ x, a x * k (x-y) ∂volume) ∂volume) -
        γ * (d : ℝ) * ∫ y, f y * phaseMollify φ δ a y ∂volume := by
          rw [hleftEq, hpairing, htestGrad]
          ring
    _ = ∫ x, a x * (∫ y, f y * K (x-y) ∂volume) ∂volume := by
      rw [hdecomp]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
        apply congrArg (fun z : ℝ => a x * z)
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by
          simpa [K] using congrArg (fun z : ℝ => f y * z) (hKform (x-y)).symm)
    _ = ∫ x, a x * commutator (fun z : ℝ × Phase d => f z.2)
        direction γ φ δ 0 x ∂volume := by
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
        simpa [K] using congrArg (fun z : ℝ => a x * z) (hcommPoint x).symm)


/-- Spatial convolution preserves the open-domain support condition used by the commutator identity
(the spatial algebra step in the proof of Lemma (ca:lem:commutator)). -/
theorem phaseMollifyTest_tsupport_subset {d : ℕ} (D : Set (Phase d))
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (ψ : Phase d → ℝ) (hψ : GKEK.IsPhaseTest ψ)
    (hψD : tsupport ψ ⊆ phaseδInterior D δ.1) :
    tsupport (phaseMollify φ δ ψ) ⊆ D := by
  have hψc : HasCompactSupport ψ := hψ.2
  have hφc : HasCompactSupport (phaseMollifier φ δ) := by
    change IsCompact (tsupport (phaseMollifier φ δ))
    exact (isCompact_closedBall (0 : Phase d) δ.1).of_isClosed_subset
      (isClosed_tsupport (phaseMollifier φ δ))
      (phaseMollifier_tsupport_subset φ hφ δ)
  have hconv : phaseMollify φ δ ψ =
      ψ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] phaseMollifier φ δ :=
    phaseMollify_eq_convolution φ δ ψ
  rw [hconv]
  let S : Set (Phase d) := tsupport ψ + tsupport (phaseMollifier φ δ)
  have hScompact : IsCompact S := hψc.isCompact.add hφc.isCompact
  have hsupport : Function.support
      (ψ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] phaseMollifier φ δ) ⊆ S := by
    exact (support_convolution_subset (ContinuousLinearMap.mul ℝ ℝ)).trans
      (add_subset_add (subset_tsupport ψ) (subset_tsupport (phaseMollifier φ δ)))
  have htsupport : tsupport
      (ψ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] phaseMollifier φ δ) ⊆ S := by
    change closure (Function.support
      (ψ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] phaseMollifier φ δ)) ⊆ S
    exact closure_minimal hsupport hScompact.isClosed
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := htsupport hx
  have hyD : Metric.closedBall y δ.1 ⊆ D := hψD hy
  have hz' : z ∈ Metric.closedBall (0 : Phase d) δ.1 :=
    phaseMollifier_tsupport_subset φ hφ δ hz
  apply hyD
  rw [Metric.mem_closedBall]
  simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz'

private theorem commutatorSpatialAlgebra_global_integrable {d : ℕ}
    (D : Set (Phase d)) (hD : IsOpen D) (U : Pos d → ℝ)
    (hU : LocallyLipschitzOn (GKEK.projQ D) U) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε)
    (direction : GKEK.KineticOperatorDirection) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (a : Phase d → ℝ) (ha : GKEK.IsPhaseTest a)
    (haD : tsupport a ⊆ phaseδInterior D δ.1)
    (f : Phase d → ℝ) (hf : Integrable f volume)
    (hfDrift : Integrable (fun x => f x • linearDrift direction γ x) volume)
    (hfGrad : Integrable (fun x => f x • gradient U x.q) volume) :
    (∫ x, a x * (if direction = .forward then
        GKEK.generator U γ ε
          (fun z => phaseMollify φ δ f z.2) (0,x)
      else GKEK.adjOp U γ ε
          (fun z => phaseMollify φ δ f z.2) (0,x)) ∂volume) -
      ∫ y, f y * GKEK.phaseLebesgueAdjointFor direction U γ ε
        (phaseMollify φ δ a) y ∂volume =
      ∫ x, a x * commutator (fun z : ℝ × Phase d => f z.2)
        direction γ φ δ 0 x ∂volume +
        (if direction = .forward then 1 else -1) *
          ∫ x, inner ℝ (forceCommutator U φ δ
            (fun z : ℝ × Phase d => f z.2) 0 x)
            (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume := by
  let g : Phase d → ℝ := phaseMollify φ δ f
  let b : Phase d → ℝ := phaseMollify φ δ a
  have hg : ContDiff ℝ ∞ g := by
    exact phaseMollify_contDiff_of_locallyIntegrable φ hφ δ f hf.locallyIntegrable
  have hb : GKEK.IsPhaseTest b := by
    simpa [b] using
      (GKEK.Internal.Cauchy.phaseMollificationNeighborhood
        D hD φ hφ δ a ha haD).1
  have hbD : tsupport b ⊆ D := by
    simpa [b] using
      GKEK.Internal.Cauchy.phaseMollifyTest_tsupport_subset D φ hφ δ a ha haD
  have haD' : tsupport a ⊆ D := by
    intro x hx
    apply haD hx
    exact Metric.mem_closedBall.mpr (by simpa using δ.2.le)
  have hsplit := GKEK.Internal.Cauchy.kineticOperator_pairing_decompose
    D hD U hU γ ε hγ hε direction g hg a b ha hb haD' hbD f hf
  have hdrift := linearDrift_convolution_pairing
    direction γ φ hφ δ f hf hfDrift a ha
  have hforce := GKEK.Internal.Cauchy.forceCommutator_pairing
    D hD U hU φ hφ δ f hf hfGrad a ha haD
  have hdiff := GKEK.Internal.Cauchy.phaseMollify_lapP_pairing
    φ hφ δ f hf a ha
  calc
    (∫ x, a x * (if direction = .forward then
        GKEK.generator U γ ε (fun z => g z.2) (0,x)
      else GKEK.adjOp U γ ε (fun z => g z.2) (0,x)) ∂volume) -
      ∫ y, f y * GKEK.phaseLebesgueAdjointFor direction U γ ε b y ∂volume =
        ((∫ x, a x * fderiv ℝ g x (linearDrift direction γ x) ∂volume) -
          linearDriftDistributionPairing direction γ f b) +
          (if direction = .forward then 1 else -1) *
            (-(∫ x, a x * inner ℝ (gradient U x.q)
                (GKEK.gradP (fun z => g z.2) (0,x)) ∂volume) -
              ∫ y, f y * inner ℝ (gradient U y.q)
                (GKEK.gradP (fun z => b z.2) (0,y)) ∂volume) +
          γ * ε * ((∫ x, a x * GKEK.lapP (fun z => g z.2) (0,x) ∂volume) -
            ∫ y, f y * GKEK.lapP (fun z => b z.2) (0,y) ∂volume) := hsplit
    _ = ∫ x, a x * commutator (fun z : ℝ × Phase d => f z.2)
          direction γ φ δ 0 x ∂volume +
        (if direction = .forward then 1 else -1) *
          ∫ x, inner ℝ (forceCommutator U φ δ
            (fun z : ℝ × Phase d => f z.2) 0 x)
            (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume := by
      rw [hdrift, hforce, hdiff]
      ring

/-- Spatial commutator identity for locally integrable kinetic data (the spatial algebra step in the
proof of Lemma (ca:lem:commutator)). -/
theorem commutatorSpatialAlgebra {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (direction : GKEK.KineticOperatorDirection) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (I : Set ℝ) (D : Set (Phase d)) (hI : IsOpen I) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (GKEK.projQ D) U)
    (w : ℝ × Phase d → ℝ)
    (hw : LocallyIntegrableOn w (I ×ˢ D) (volume.prod volume)) :
    ∀ᵐ t ∂(volume.restrict I), ∀ ψ : Phase d → ℝ,
      GKEK.IsPhaseTest ψ → tsupport ψ ⊆ phaseδInterior D δ.1 →
      (∫ x, ψ x *
        (if direction = .forward then
          GKEK.generator U γ ε
            (fun z => phaseMollify φ δ (fun y => w (t,y)) z.2) (0,x)
        else
          GKEK.adjOp U γ ε
            (fun z => phaseMollify φ δ (fun y => w (t,y)) z.2) (0,x)) ∂volume -
        ∫ y in D, w (t,y) *
          GKEK.phaseLebesgueAdjointFor direction U γ ε (phaseMollify φ δ ψ) y ∂volume) =
        ∫ x, ψ x * commutator w direction γ φ δ t x ∂volume +
          (if direction = .forward then 1 else -1) *
            ∫ x, inner ℝ (forceCommutator U φ δ w t x)
              (GKEK.gradP (fun z => ψ z.2) (0,x)) ∂volume := by
  filter_upwards [GKEK.Internal.Cauchy.aeLocallyIntegrableOnTimeSlice I D hI hD w hw]
    with t ht
  intro ψ hψ hψD
  obtain ⟨hψδ, r, K, hr, hK, hKD, hψK, hψδK, hbuffer⟩ :=
    GKEK.Internal.Cauchy.phaseMollificationNeighborhood
      D hD φ hφ δ ψ hψ hψD
  obtain ⟨f₀, hf₀, hEq, hfDrift, hfGrad⟩ :=
    compactSliceExtension D hD U hUloc direction γ (fun y => w (t,y)) ht K hK hKD
  have hlocal := GKEK.Internal.Cauchy.kineticSpatialPairings_localize
    D K hD hK hKD U hUloc γ ε hγ hε direction φ hφ δ r hr ψ hψ hψδK
    hbuffer (fun y => w (t,y)) f₀ ht hf₀ hEq
  have hglobal := commutatorSpatialAlgebra_global_integrable
    D hD U hUloc γ ε hγ hε direction φ hφ δ ψ hψ hψD f₀ hf₀ hfDrift hfGrad
  calc
    (∫ x, ψ x * (if direction = .forward then
        GKEK.generator U γ ε
          (fun z => phaseMollify φ δ (fun y => w (t,y)) z.2) (0,x)
      else GKEK.adjOp U γ ε
          (fun z => phaseMollify φ δ (fun y => w (t,y)) z.2) (0,x)) ∂volume) -
      ∫ y in D, w (t,y) * GKEK.phaseLebesgueAdjointFor direction U γ ε
        (phaseMollify φ δ ψ) y ∂volume =
      (∫ x, ψ x * (if direction = .forward then
          GKEK.generator U γ ε (fun z => phaseMollify φ δ f₀ z.2) (0,x)
        else GKEK.adjOp U γ ε
          (fun z => phaseMollify φ δ f₀ z.2) (0,x)) ∂volume) -
        ∫ y, f₀ y * GKEK.phaseLebesgueAdjointFor direction U γ ε
          (phaseMollify φ δ ψ) y ∂volume := by
            rw [hlocal.1, hlocal.2.1]
    _ = ∫ x, ψ x * commutator (fun z : ℝ × Phase d => f₀ z.2)
          direction γ φ δ 0 x ∂volume +
        (if direction = .forward then 1 else -1) *
          ∫ x, inner ℝ (forceCommutator U φ δ
            (fun z : ℝ × Phase d => f₀ z.2) 0 x)
            (GKEK.gradP (fun z => ψ z.2) (0,x)) ∂volume := hglobal
    _ = ∫ x, ψ x * commutator w direction γ φ δ t x ∂volume +
        (if direction = .forward then 1 else -1) *
          ∫ x, inner ℝ (forceCommutator U φ δ w t x)
            (GKEK.gradP (fun z => ψ z.2) (0,x)) ∂volume := by
      rw [← hlocal.2.2.1, ← hlocal.2.2.2]
      simp [commutator, forceCommutator, spacetimePhaseMollify]

end GKEK.Internal.Cauchy

end
