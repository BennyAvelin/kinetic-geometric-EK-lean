/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.PhaseSmoothness
import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquationLocalPhaseAdjoint.PotentialExtension
import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport
import Mathlib.Topology.MetricSpace.Thickening

/-! # Momentum regularity of the local mollified force commutator -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cauchy

private theorem localChainForceDensityLocallyIntegrableOn {d : ℕ}
    (U : Pos d → ℝ) (D : Set (Phase d)) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (GKEK.projQ D) U) (w : Phase d → ℝ)
    (hw : LocallyIntegrableOn w D volume) :
    LocallyIntegrableOn (fun y : Phase d => w y • gradient U y.q) D volume := by
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
    exact continuous_fst.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d))
  let Q : Set (Pos d) := Phase.q '' K
  have hQcompact : IsCompact Q := hK.image hqcont
  obtain ⟨V, hVlip, hVU⟩ :=
    exists_locallyLipschitz_eventuallyEq_on_phaseCompact U D K hD hK hKD hUloc
  obtain ⟨η, hη, _hQext⟩ :=
    hQcompact.exists_cthickening_subset_open isOpen_univ (by simp)
  let Qext : Set (Pos d) := Metric.cthickening η Q
  have hQextcompact : IsCompact Qext := hQcompact.cthickening
  obtain ⟨Cgrad, hVbound⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hQextcompact
      (hVlip.locallyLipschitzOn (s := Qext))
  let C : ℝ := Cgrad
  have hC : 0 ≤ C := by exact_mod_cast Cgrad.2
  have hW : Integrable w (volume.restrict K) := hw.integrableOn_compact_subset hKD hK
  have hgradMeas : Measurable (fun y : Phase d => gradient U y.q) := by
    change Measurable (fun y => (InnerProductSpace.toDual ℝ (Pos d)).symm
      (fderiv ℝ U (Phase.q y)))
    exact (InnerProductSpace.toDual ℝ (Pos d)).symm.continuous.measurable.comp
      ((measurable_fderiv ℝ U).comp hqcont.measurable)
  have hgradAEM : AEStronglyMeasurable (fun y : Phase d => gradient U y.q)
      (volume.restrict K) :=
    hgradMeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  let F : Phase d → Pos d := fun y => w y • gradient U y.q
  have hFAEM : AEStronglyMeasurable F (volume.restrict K) :=
    hW.aestronglyMeasurable.smul hgradAEM
  have hmajorant : Integrable (fun y => C * ‖w y‖) (volume.restrict K) := by
    simpa [C, mul_comm] using hW.norm.const_mul (Cgrad : ℝ)
  refine hmajorant.mono' hFAEM ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
  have hyQ : y.q ∈ Q := ⟨y, hy, rfl⟩
  have hyInterior : y.q ∈ interior Qext := by
    apply Metric.thickening_subset_interior_cthickening
    apply Metric.mem_thickening_iff.mpr
    exact ⟨y.q, hyQ, by simp [hη]⟩
  have hyNhd : Qext ∈ 𝓝 y.q := mem_interior_iff_mem_nhds.mp hyInterior
  have hderivV : ‖fderiv ℝ V y.q‖ ≤ C := by
    exact norm_fderiv_le_of_lipschitzOn ℝ hyNhd hVbound
  have hderivU : fderiv ℝ U y.q = fderiv ℝ V y.q := (hVU y hy).fderiv_eq
  have hgradBound : ‖gradient U y.q‖ ≤ C := by
    calc
      ‖gradient U y.q‖ = ‖fderiv ℝ U y.q‖ := by
        rw [gradient]
        exact (InnerProductSpace.toDual ℝ (Pos d)).symm.norm_map _
      _ = ‖fderiv ℝ V y.q‖ := by rw [hderivU]
      _ ≤ C := hderivV
  calc
    ‖F y‖ = ‖w y‖ * ‖gradient U y.q‖ := norm_smul _ _
    _ ≤ ‖w y‖ * C := mul_le_mul_of_nonneg_left hgradBound (norm_nonneg _)
    _ = C * ‖w y‖ := by ring

private theorem localChainForceDensityComponentLocallyIntegrableOn {d : ℕ}
    (U : Pos d → ℝ) (D : Set (Phase d)) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (GKEK.projQ D) U) (w : Phase d → ℝ)
    (hw : LocallyIntegrableOn w D volume) (i : Fin d) :
    LocallyIntegrableOn (fun y : Phase d => w y * gradient U y.q i) D volume := by
  let evi : Pos d →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hcomp := evi.locallyIntegrableOn_comp
    (localChainForceDensityLocallyIntegrableOn U D hD hUloc w hw)
  change LocallyIntegrableOn
    (fun y : Phase d => evi (w y • gradient U y.q)) D volume at hcomp
  have heq : (fun y : Phase d => evi (w y • gradient U y.q)) =
      fun y => w y * gradient U y.q i := by
    funext y
    simp [evi, smul_eq_mul]
  rw [heq] at hcomp
  exact hcomp

private theorem localChainForceComponentConvolutionAt {d : ℕ}
    (U : Pos d → ℝ) (D : Set (Phase d)) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (w : Phase d → ℝ)
    (hF : LocallyIntegrableOn (fun y : Phase d => w y • gradient U y.q) D volume)
    (x : Phase d) (hx : Metric.closedBall x δ.1 ⊆ D) (i : Fin d) :
    forceCommutator U φ δ (fun y : ℝ × Phase d => w y.2) 0 x i =
      phaseMollify φ δ w x * gradient U x.q i -
        phaseMollify φ δ (fun y => w y * gradient U y.q i) x := by
  classical
  let K : Set (Phase d) := Metric.closedBall x δ.1
  have hK : IsCompact K := isCompact_closedBall x δ.1
  have hFK : IntegrableOn (fun y : Phase d => w y • gradient U y.q) K volume :=
    hF.integrableOn_compact_subset hx hK
  let F : Phase d → Pos d := fun y => w y • gradient U y.q
  let Fk : Phase d → Pos d := K.indicator F
  have hFk : Integrable Fk volume :=
    (integrable_indicator_iff hK.measurableSet).2 hFK
  let kx : Phase d → ℝ := fun y => phaseMollifier φ δ (x-y)
  have hkCD : ContDiff ℝ ∞ (phaseMollifier φ δ) :=
    (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.1
  have hkcont : Continuous kx := hkCD.continuous.comp (by fun_prop)
  have hksupport : tsupport kx ⊆ K := by
    intro y hy
    have hpre : tsupport kx ⊆
        (fun y : Phase d => x-y) ⁻¹' tsupport (phaseMollifier φ δ) := by
      change tsupport (phaseMollifier φ δ ∘ fun y : Phase d => x-y) ⊆ _
      exact tsupport_comp_subset_preimage (phaseMollifier φ δ)
        (by fun_prop : Continuous (fun y : Phase d => x-y))
    have hmem := (phaseMollifier_isPhaseTest_and_support φ hφ δ).2.1 (hpre hy)
    have hnorm : ‖x-y‖ ≤ δ.1 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hmem
    rw [Metric.mem_closedBall, dist_comm]
    simpa [dist_eq_norm] using hnorm
  have hkcompact : HasCompactSupport kx := by
    exact hK.of_isClosed_subset (isClosed_tsupport kx) hksupport
  have hkMemLp : MemLp kx (⊤ : ℝ≥0∞) volume :=
    hkcont.memLp_top_of_hasCompactSupport hkcompact volume
  have hvecInt : Integrable (fun y : Phase d => kx y • Fk y) volume :=
    hFk.smul_of_top_right hkMemLp
  have hzero : ∀ y ∉ K, kx y = 0 := by
    intro y hy
    by_contra hne
    exact hy (hksupport (subset_tsupport kx hne))
  have hintegrand : (fun y : Phase d =>
      (w y * phaseMollifier φ δ (x-y)) • gradient U y.q) =
      fun y => kx y • Fk y := by
    funext y
    by_cases hy : y ∈ K
    · simp [kx, Fk, F, hy, smul_smul, mul_comm]
    · simp [kx, Fk, F, hy, hzero y hy]
  let evi : Pos d →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hintCoord : evi (∫ y, (w y * phaseMollifier φ δ (x-y)) •
      gradient U y.q ∂volume) =
      phaseMollify φ δ (fun y => w y * gradient U y.q i) x := by
    rw [show (∫ y, (w y * phaseMollifier φ δ (x-y)) • gradient U y.q ∂volume) =
        ∫ y, kx y • Fk y ∂volume by rw [hintegrand]]
    calc
      evi (∫ y, kx y • Fk y ∂volume) =
          ∫ y, evi (kx y • Fk y) ∂volume :=
        (ContinuousLinearMap.integral_comp_comm evi hvecInt).symm
      _ = phaseMollify φ δ (fun y => w y * gradient U y.q i) x := by
        rw [phaseMollify]
        apply integral_congr_ae
        filter_upwards with y
        by_cases hy : y ∈ K
        · simp [Fk, F, evi, kx, hy, smul_eq_mul, smul_smul, mul_comm, mul_left_comm,
            mul_assoc]
        · simp [Fk, evi, kx, hzero y hy]
  have hcoordInt :
      (∫ y, (w y * phaseMollifier φ δ (x-y)) • gradient U y.q ∂volume).ofLp i =
        evi (∫ y, (w y * phaseMollifier φ δ (x-y)) • gradient U y.q ∂volume) := by
    simp [evi]
  have hforceEq : forceCommutator U φ δ (fun y : ℝ × Phase d => w y.2) 0 x i =
      phaseMollify φ δ w x * gradient U x.q i -
        evi (∫ y, (w y * phaseMollifier φ δ (x-y)) • gradient U y.q ∂volume) := by
    simp only [forceCommutator, WithLp.ofLp_sub, Pi.sub_apply]
    rw [show (∫ y, ((fun z : ℝ × Phase d => w z.2) (0,y) *
        phaseMollifier φ δ (x-y)) • gradient U y.q ∂volume).ofLp i =
      evi (∫ y, (w y * phaseMollifier φ δ (x-y)) • gradient U y.q ∂volume) by
        simpa using hcoordInt]
    simp [spacetimePhaseMollify, smul_eq_mul]
  rw [hforceEq, hintCoord]

private theorem localChainGradientCoordinate {d : ℕ}
    (f : Pos d → ℝ) (x : Pos d) (i : Fin d) :
    fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) = gradient f x i := by
  calc
    fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) =
        inner ℝ (gradient f x) (EuclideanSpace.single i (1 : ℝ)) :=
      (inner_gradient_left (f := f) (x := x)
        (y := EuclideanSpace.single i (1 : ℝ))).symm
    _ = gradient f x i := by
      rw [EuclideanSpace.inner_single_right]
      simp

/-- The mollified chain step in the proof of Lemma (ca:lem:local-chain-rule): the force commutator
is smooth along each momentum fiber on the radius-δ interior, with its componentwise divergence
formula. -/
theorem localChainForceMomentumOnInterior {d : ℕ}
    (U : Pos d → ℝ) (D : Set (Phase d)) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (GKEK.projQ D) U) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) (w : Phase d → ℝ)
    (hw : LocallyIntegrableOn w D volume) :
    let O := phaseδInterior D δ.1
    let F := fun z : ℝ × Phase d =>
      forceCommutator U φ δ (fun y => w y.2) 0 z.2
    (∀ q : Pos d, ContDiffOn ℝ ∞ (fun p : Pos d => F (0,Phase.mk q p))
        {p | Phase.mk q p ∈ O}) ∧
      ∀ x ∈ O, momentumDivergence F (0,x) =
        inner ℝ (gradient U x.q)
          (gradP (fun z => phaseMollify φ δ w z.2) (0,x)) -
          ∑ i : Fin d,
            phaseMomentumPartial
              (phaseMollify φ δ (fun y => w y * gradient U y.q i)) i x := by
  dsimp only
  let O : Set (Phase d) := phaseδInterior D δ.1
  let F : ℝ × Phase d → Pos d := fun z =>
    forceCommutator U φ δ (fun y => w y.2) 0 z.2
  let a : Phase d → ℝ := phaseMollify φ δ w
  let H : Fin d → Phase d → ℝ := fun i =>
    phaseMollify φ δ (fun y => w y * gradient U y.q i)
  have hForceDensity : LocallyIntegrableOn
      (fun y : Phase d => w y • gradient U y.q) D volume :=
    localChainForceDensityLocallyIntegrableOn U D hD hUloc w hw
  have hInputLoc : ∀ i : Fin d,
      LocallyIntegrableOn (fun y : Phase d => w y * gradient U y.q i) D volume := by
    intro i
    exact localChainForceDensityComponentLocallyIntegrableOn U D hD hUloc w hw i
  have hMollW : ContDiffOn ℝ ∞ a O := by
    exact phaseMollify_contDiffOn_phaseδInterior D hD φ hφ δ w hw
  have hMollH : ∀ i : Fin d, ContDiffOn ℝ ∞ (H i) O := by
    intro i
    exact phaseMollify_contDiffOn_phaseδInterior D hD φ hφ δ
      (fun y => w y * gradient U y.q i) (hInputLoc i)
  have hformula : ∀ x ∈ O, ∀ i : Fin d,
      F (0,x) i = a x * gradient U x.q i - H i x := by
    intro x hx i
    have hxball : Metric.closedBall x δ.1 ⊆ D := hx
    simpa [F, a, H] using
      localChainForceComponentConvolutionAt U D φ hφ δ w hForceDensity x hxball i
  have hphaseMap (q : Pos d) : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨?_, ?_⟩
  · intro q
    let Pq : Set (Pos d) := {p | Phase.mk q p ∈ O}
    have hphaseMapOn : ContDiffOn ℝ ∞ (fun p : Pos d => Phase.mk q p) Pq := by
      exact (hphaseMap q).contDiffOn.mono (by intro p hp; trivial)
    have hphaseSlice (i : Fin d) :
        ContDiffOn ℝ ∞ (fun p : Pos d => H i (Phase.mk q p)) Pq := by
      have h := (hMollH i).comp hphaseMapOn (by intro p hp; exact hp)
      change ContDiffOn ℝ ∞ (fun p : Pos d => H i (Phase.mk q p)) Pq at h
      exact h
    have haSlice : ContDiffOn ℝ ∞ (fun p : Pos d => a (Phase.mk q p)) Pq := by
      have h := hMollW.comp hphaseMapOn (by intro p hp; exact hp)
      change ContDiffOn ℝ ∞ (fun p : Pos d => a (Phase.mk q p)) Pq at h
      exact h
    apply (contDiffOn_piLp (2 : ℝ≥0∞)).2
    intro i
    have hfirst : ContDiffOn ℝ ∞
        (fun p : Pos d => a (Phase.mk q p) * gradient U q i) Pq := by
      exact haSlice.mul contDiffOn_const
    have hsum : ContDiffOn ℝ ∞
        (fun p : Pos d => a (Phase.mk q p) * gradient U q i - H i (Phase.mk q p)) Pq :=
      hfirst.sub (hphaseSlice i)
    apply hsum.congr
    intro p hp
    simpa [F, Phase.q, Phase.mk] using hformula (Phase.mk q p) hp i
  · intro x hx
    have hO : IsOpen O := (phaseδInterior_geometry D hD δ).1
    have hderiv (i : Fin d) :
        phaseMomentumPartial (fun y => F (0,y) i) i x =
          gradient U x.q i * phaseMomentumPartial a i x -
            phaseMomentumPartial (H i) i x := by
      let Pq : Set (Pos d) := {p | Phase.mk x.q p ∈ O}
      have hphaseMapX : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk x.q p) := hphaseMap x.q
      have hphaseMapXOn : ContDiffOn ℝ ∞
          (fun p : Pos d => Phase.mk x.q p) Pq := by
        exact hphaseMapX.contDiffOn.mono (by intro p hp; trivial)
      have hPqOpen : IsOpen Pq := by
        exact hO.preimage (hphaseMapX.continuous)
      have hxPq : x.p ∈ Pq := by
        have hxmk : Phase.mk x.q x.p = x := by
          apply (WithLp.equiv 2 (Pos d × Pos d)).injective
          apply Prod.ext
          · simp [Phase.mk, Phase.q, Phase.p, WithLp.equiv_apply, WithLp.ofLp_fst]
          · simp [Phase.mk, Phase.q, Phase.p, WithLp.equiv_apply, WithLp.ofLp_snd]
        change Phase.mk x.q x.p ∈ phaseδInterior D δ.1
        rw [hxmk]
        exact hx
      have haSlice : ContDiffOn ℝ ∞
          (fun p : Pos d => a (Phase.mk x.q p)) Pq := by
        have h := hMollW.comp hphaseMapXOn (by intro p hp; exact hp)
        change ContDiffOn ℝ ∞ (fun p : Pos d => a (Phase.mk x.q p)) Pq at h
        exact h
      have hHSlice : ContDiffOn ℝ ∞
          (fun p : Pos d => H i (Phase.mk x.q p)) Pq := by
        have h := (hMollH i).comp hphaseMapXOn (by intro p hp; exact hp)
        change ContDiffOn ℝ ∞ (fun p : Pos d => H i (Phase.mk x.q p)) Pq at h
        exact h
      have haDiff : DifferentiableAt ℝ (fun p : Pos d => a (Phase.mk x.q p)) x.p :=
        (haSlice.contDiffAt (hPqOpen.mem_nhds hxPq)).differentiableAt (by norm_num)
      have hHDiff : DifferentiableAt ℝ (fun p : Pos d => H i (Phase.mk x.q p)) x.p :=
        (hHSlice.contDiffAt (hPqOpen.mem_nhds hxPq)).differentiableAt (by norm_num)
      have hformulaNear :
          (fun p : Pos d => F (0, Phase.mk x.q p) i) =ᶠ[𝓝 x.p]
            fun p => a (Phase.mk x.q p) * gradient U x.q i - H i (Phase.mk x.q p) := by
        filter_upwards [hPqOpen.mem_nhds hxPq] with p hp
        simpa [F, Phase.q, Phase.mk] using hformula (Phase.mk x.q p) hp i
      change fderiv ℝ (fun p : Pos d => F (0, Phase.mk x.q p) i) x.p
          (EuclideanSpace.single i 1) = _
      rw [hformulaNear.fderiv_eq]
      change fderiv ℝ
          ((fun p : Pos d => a (Phase.mk x.q p) * gradient U x.q i) -
            fun p : Pos d => H i (Phase.mk x.q p)) x.p
          (EuclideanSpace.single i 1) = _
      rw [fderiv_sub (haDiff.mul_const _) hHDiff]
      rw [fderiv_mul_const haDiff _]
      simp only [sub_apply, smul_apply, phaseMomentumPartial, smul_eq_mul]
    change (∑ i : Fin d, phaseMomentumPartial (fun y => F (0,y) i) i x) = _
    simp_rw [hderiv]
    let A : ℝ × Phase d → ℝ := fun z => a z.2
    have hsum := (EuclideanSpace.basisFun (Fin d) ℝ).sum_inner_mul_inner
      (gradient U x.q) (gradP A (0,x))
    have hcoord (i : Fin d) :
        inner ℝ (gradient U x.q) (EuclideanSpace.basisFun (Fin d) ℝ i) *
          inner ℝ (EuclideanSpace.basisFun (Fin d) ℝ i) (gradP A (0,x)) =
        gradient U x.q i * phaseMomentumPartial a i x := by
      rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
      have hleft : inner ℝ (EuclideanSpace.single i (1 : ℝ)) (gradP A (0,x)) =
          (gradP A (0,x)) i := by
        rw [EuclideanSpace.inner_single_left]
        simp
      have hgrad : (gradP A (0,x)) i = phaseMomentumPartial a i x := by
        change gradient (fun p : Pos d => a (Phase.mk x.q p)) x.p i = _
        exact (localChainGradientCoordinate
          (fun p : Pos d => a (Phase.mk x.q p)) x.p i).symm
      rw [hleft, hgrad]
      simp
    have hsum' : ∑ i : Fin d, gradient U x.q i * phaseMomentumPartial a i x =
        inner ℝ (gradient U x.q) (gradP A (0,x)) := by
      simpa only [hcoord] using hsum
    rw [Finset.sum_sub_distrib, hsum']

end GKEK.Internal.Cauchy

end
