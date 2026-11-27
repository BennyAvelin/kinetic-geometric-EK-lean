/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionStationaryLocalGradient.PhaseMollifierMass
public import GeometricKineticEK.Helper.Std.StdApproximateIdentity
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Local `L²` convergence of stationary phase mollification
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff Convolution ENNReal Pointwise

namespace GKEK.Internal.Cauchy

private theorem stationaryPhaseLocalL2_phaseMollify_eq_convolution {d : ℕ}
    (φ : Phase d → ℝ) (δ : {δ : ℝ // 0 < δ}) (f : Phase d → ℝ) :
    phaseMollify φ δ f =
      f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] phaseMollifier φ δ := by
  funext x
  rfl

private theorem stationaryPhaseLocalL2_phaseMollify_contDiff {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (w : Phase d → ℝ) (hw : LocallyMemLpOn volume Set.univ w) :
    ContDiff ℝ ∞ (phaseMollify φ δ w) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  let K : Set (Phase d) :=
    Metric.closedBall x δ.1 + Metric.closedBall (0 : Phase d) 1
  have hK : IsCompact K := by
    exact (isCompact_closedBall x δ.1).add (isCompact_closedBall (0 : Phase d) 1)
  have hKsub : K ⊆ Set.univ := Set.subset_univ _
  have hwKmem : MemLp w 2 (volume.restrict K) := hw K hK hKsub
  let wK : Phase d → ℝ := K.indicator w
  have hwKglobal : MemLp wK 2 volume :=
    (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).2 hwKmem
  have hkernel := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hsmooth : ContDiff ℝ ∞ (phaseMollify φ δ wK) := by
    rw [stationaryPhaseLocalL2_phaseMollify_eq_convolution]
    exact hkernel.1.2.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
      (hwKglobal.locallyIntegrable (by norm_num)) hkernel.1.1
  have hreadsInK : ∀ x' ∈ Metric.ball x 1, ∀ y,
      phaseMollifier φ δ (x' - y) ≠ 0 → y ∈ K := by
    intro x' hx' y hne
    have hball := hkernel.2.1 (subset_tsupport _ hne)
    have hdist : dist x' y ≤ δ.1 := by
      simpa [dist_eq_norm] using Metric.mem_closedBall.mp hball
    change y ∈ Metric.closedBall x δ.1 + Metric.closedBall (0 : Phase d) 1
    refine Set.mem_add.mpr ⟨y - (x' - x), ?_, x' - x, ?_, ?_⟩
    · rw [Metric.mem_closedBall]
      calc
        dist (y - (x' - x)) x = dist y x' := by
          rw [dist_eq_norm, dist_eq_norm]
          congr 1
          abel
        _ = dist x' y := dist_comm _ _
        _ ≤ δ.1 := hdist
    · rw [Metric.mem_closedBall]
      simpa [dist_eq_norm] using (Metric.mem_ball.mp hx').le
    · abel
  have hlocalEq : ∀ x' ∈ Metric.ball x 1,
      phaseMollify φ δ w x' = phaseMollify φ δ wK x' := by
    intro x' hx'
    unfold phaseMollify
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : y ∈ K
    · simp [wK, hy]
    · have hzero : phaseMollifier φ δ (x' - y) = 0 := by
        by_contra hne
        exact hy (hreadsInK x' hx' y hne)
      simp [wK, hy, hzero]
  have hnear : phaseMollify φ δ w =ᶠ[𝓝 x] phaseMollify φ δ wK := by
    filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1)] with x' hx'
    exact hlocalEq x' hx'
  exact hsmooth.contDiffAt.congr_of_eventuallyEq hnear

private theorem stationaryPhaseLocalL2_eLpNormSndDirac
    {E : Type*} [MeasurableSpace E] {μ : Measure E} [SFinite μ]
    {f : E → ℝ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun z : EuclideanSpace ℝ (Fin 0) × E => f z.2) (2 : ℝ≥0∞)
      ((Measure.dirac (0 : EuclideanSpace ℝ (Fin 0))).prod μ) = eLpNorm f 2 μ := by
  have hg : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin 0) × E => f z.2)
      ((Measure.dirac (0 : EuclideanSpace ℝ (Fin 0))).prod μ) := hf.comp_snd
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  congr 1
  have hprod : AEMeasurable
      (fun z : EuclideanSpace ℝ (Fin 0) × E => ‖f z.2‖ₑ ^ (2 : ℝ≥0∞).toReal)
      ((Measure.dirac (0 : EuclideanSpace ℝ (Fin 0))).prod μ) := (hg.eNorm).pow_const _
  rw [MeasureTheory.lintegral_prod _ hprod]
  simp

set_option linter.style.haveILetI false in
private theorem stationaryPhaseLocalL2_localProductMemLp {d : ℕ}
    (w : Phase d → ℝ) (hw : LocallyMemLpOn volume Set.univ w)
    (A : Type*) [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
    (C : Set (A × Phase d)) (hC : IsCompact C) :
    MemLp (fun z : A × Phase d => w z.2) 2 (volume.restrict C) := by
  let J : Set A := Prod.fst '' C
  let S : Set (Phase d) := Prod.snd '' C
  have hJ : IsCompact J := hC.image continuous_fst
  have hS : IsCompact S := hC.image continuous_snd
  have hwS : MemLp w 2 (volume.restrict S) := hw S hS (Set.subset_univ _)
  letI instStationaryPhaseLocalL2FiniteProjection : IsFiniteMeasure (volume.restrict J) :=
    ⟨by simp [hJ.measure_lt_top]⟩
  have hwProd : MemLp (fun z : A × Phase d => w z.2) 2
      ((volume.restrict J).prod (volume.restrict S)) := hwS.comp_snd (volume.restrict J)
  have hCsub : C ⊆ J ×ˢ S := by
    rintro z hz
    exact ⟨⟨z, hz, rfl⟩, ⟨z, hz, rfl⟩⟩
  have hmeasure : (volume : Measure (A × Phase d)).restrict C ≤
      (volume.restrict J).prod (volume.restrict S) := by
    calc
      volume.restrict C ≤ volume.restrict (J ×ˢ S) := Measure.restrict_mono hCsub le_rfl
      _ = (volume.restrict J).prod (volume.restrict S) := by
        calc
          volume.restrict (J ×ˢ S) = (volume.prod volume).restrict (J ×ˢ S) := by
            rw [Measure.volume_eq_prod A (Phase d)]
          _ = (volume.restrict J).prod (volume.restrict S) :=
            (Measure.prod_restrict J S).symm
  exact hwProd.mono_measure hmeasure

set_option linter.style.haveILetI false in
/-- The stationary local gradient step in the proof of Lemma (ca:lem:pde-kinetic-evolution), : phase
mollification converges to locally square-integrable stationary data in `L²` on every compact set as
the positive radius tends to zero. -/
theorem stationary_phase_mollify_tendsto_local_l2 {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (w : Phase d → ℝ)
    (hw : LocallyMemLpOn volume Set.univ w)
    (δ : ℕ → {δ : ℝ // 0 < δ}) (hδ : Tendsto (fun n => (δ n).1) atTop (𝓝 0))
    (K : Set (Phase d)) (hK : IsCompact K) :
    Tendsto (fun n => eLpNorm
      (fun x => phaseMollify φ (δ n) w x - w x) 2 (volume.restrict K)) atTop (𝓝 0) := by
  let A := EuclideanSpace ℝ (Fin 0)
  let E := Phase d
  let η : ℕ → E → ℝ := fun n => phaseMollifier φ (δ n)
  let r : ℕ → ℝ := fun n => (δ n).1
  let f : A × E → ℝ := fun z => w z.2
  let Ω : Opens (A × E) := ⟨Set.univ, isOpen_univ⟩
  let Kprod : Set (A × E) := Set.univ ×ˢ K
  have hKprod : IsCompact Kprod := by
    dsimp [Kprod]
    exact isCompact_univ.prod hK
  have hKΩ : Kprod ⊆ (Ω : Set (A × E)) := Set.subset_univ _
  have hLoc : ∀ C : Set (A × E), IsCompact C →
      C ⊆ (Ω : Set (A × E)) → MemLp f 2 (volume.restrict C) := by
    intro C hC _
    exact stationaryPhaseLocalL2_localProductMemLp w hw A C hC
  have hηCont : ∀ n, ContDiff ℝ ∞ (η n) := by
    intro n
    exact (phaseMollifier_isPhaseTest_and_support φ hφ (δ n)).1.1
  have hMass : ∀ n, (∀ x, 0 ≤ η n x) ∧ (∫ x, η n x ∂volume) = 1 := by
    intro n
    simpa [η] using stationary_phase_mollifier_mass φ hφ (δ n)
  have hηsupport : ∀ n, tsupport (η n) ⊆ {z : E | ‖z‖ ≤ r n} := by
    intro n z hz
    have hball := (phaseMollifier_isPhaseTest_and_support φ hφ (δ n)).2.1 hz
    simpa [r, Metric.mem_closedBall, dist_eq_norm] using hball
  have hrpos : ∀ n, 0 < r n := by
    intro n
    exact (δ n).2
  have hApprox := GKEK.Internal.Std.approximateIdentity_localConvolutionLp
    (A := A) (E := E) (F := ℝ) (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)
    Ω Kprod hKprod hKΩ f hLoc η r hηCont
    (fun n z => (hMass n).1 z) (fun n => (hMass n).2) hηsupport hrpos hδ
  have hmeasure : (volume : Measure (A × E)).restrict Kprod =
      (Measure.dirac (0 : A)).prod (volume.restrict K) := by
    rw [show (volume : Measure (A × E)) = (volume : Measure A).prod volume by
        exact Measure.volume_eq_prod A E]
    change ((volume : Measure A).prod (volume : Measure E)).restrict
      (Set.univ ×ˢ K) = (Measure.dirac (0 : A)).prod (volume.restrict K)
    rw [← Measure.prod_restrict, Measure.restrict_univ,
      volume_euclideanSpace_eq_dirac (Fin 0)]
  have hconv (n : ℕ) (z : A × E) :
      (∫ y, η n y • f (z.1, z.2-y) ∂volume) = phaseMollify φ (δ n) w z.2 := by
    letI instStationaryPhaseLocalL2PseudoMetrizable : TopologicalSpace.PseudoMetrizableSpace E :=
      inferInstance
    letI instStationaryPhaseLocalL2InnerRegular : (volume : Measure E).InnerRegular :=
      Measure.instInnerRegularOfPseudoMetrizableSpaceOfSigmaCompactSpaceOfBorelSpaceOfSigmaFinite
        volume
    letI instStationaryPhaseLocalL2NegInvariant :
        (volume : Measure E).IsNegInvariant :=
      Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular volume
    have hshift := integral_sub_left_eq_self
      (fun y : E => w y * phaseMollifier φ (δ n) (z.2-y)) volume z.2
    simpa [η, f, phaseMollify, smul_eq_mul, sub_sub_self, mul_comm] using hshift
  have hnormEq (n : ℕ) :
      eLpNorm (fun z : A × E =>
        (∫ y, η n y • f (z.1, z.2-y) ∂volume) - f z) 2 (volume.restrict Kprod) =
      eLpNorm (fun x : E => phaseMollify φ (δ n) w x - w x) 2
        (volume.restrict K) := by
    rw [hmeasure]
    have hfun : (fun z : A × E =>
        (∫ y, η n y • f (z.1, z.2-y) ∂volume) - f z) =ᵐ[
          (Measure.dirac (0 : A)).prod (volume.restrict K)]
        (fun z : A × E => phaseMollify φ (δ n) w z.2 - w z.2) := by
      filter_upwards [] with z
      rw [hconv]
    rw [eLpNorm_congr_ae hfun]
    have hF : AEStronglyMeasurable
        (fun x : E => phaseMollify φ (δ n) w x - w x) (volume.restrict K) := by
      have hmol : ContDiff ℝ ∞ (phaseMollify φ (δ n) w) :=
        stationaryPhaseLocalL2_phaseMollify_contDiff φ hφ (δ n) w hw
      have hwK : MemLp w 2 (volume.restrict K) := hw K hK (Set.subset_univ _)
      exact (hmol.continuous.stronglyMeasurable.aestronglyMeasurable.restrict).sub
        hwK.aestronglyMeasurable
    exact stationaryPhaseLocalL2_eLpNormSndDirac hF
  apply hApprox.congr'
  exact Filter.Eventually.of_forall hnormEq

end GKEK.Internal.Cauchy

end
