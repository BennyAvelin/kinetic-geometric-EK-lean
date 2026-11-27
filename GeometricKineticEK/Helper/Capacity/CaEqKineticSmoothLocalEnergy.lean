/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqPdeK1CoreEnergyWeightedIbp
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError
public import GeometricKineticEK.Helper.Capacity.CaEqKineticSmoothLocalEnergy.GibbsWeightedDivergenceTest
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Localized kinetic energy identity for smooth functions
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open Function
open scoped ENNReal ContDiff Laplacian

namespace GKEK.Internal.Capacity

private theorem ksleGibbsDensityContinuous {d : ℕ} (U : GKEK.Pos d → ℝ)
    (ε : ℝ) (hLip : LocallyLipschitz U) :
    Continuous (GKEK.gibbsDensity U ε) := by
  have hU : Continuous U := hLip.continuous
  have hUq : Continuous (fun x : GKEK.Phase d => U x.q) :=
    hU.comp (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d))
  have hp : Continuous (fun x : GKEK.Phase d => ‖x.p‖) :=
    continuous_norm.comp (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d))
  have hkin : Continuous (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) :=
    ((continuous_pow 2).comp hp).div_const 2
  have hham : Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2) :=
    hUq.add hkin
  have houter : Continuous (fun y : ℝ => Real.exp (-y / ε)) := by fun_prop
  change Continuous (fun x : GKEK.Phase d => Real.exp (-(U x.q + ‖x.p‖ ^ 2 / 2) / ε))
  exact houter.comp hham

private theorem ksleIntegrableGibbsIffDensity {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U)
    (f : GKEK.Phase d → ℝ) :
    Integrable f (GKEK.gibbs U ε) ↔
      Integrable (fun x => GKEK.gibbsDensity U ε x * f x) volume := by
  have hρmeas : Measurable (fun x : GKEK.Phase d =>
      ENNReal.ofReal (GKEK.gibbsDensity U ε x)) :=
    (ksleGibbsDensityContinuous U ε hLip).measurable.ennreal_ofReal
  have hρtop : ∀ᵐ x ∂volume,
      ENNReal.ofReal (GKEK.gibbsDensity U ε x) < (⊤ : ℝ≥0∞) := by
    filter_upwards with x
    exact ENNReal.ofReal_lt_top
  change Integrable f
      (volume.withDensity fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)) ↔ _
  rw [integrable_withDensity_iff hρmeas hρtop]
  have heq : (fun x : GKEK.Phase d =>
      f x * (ENNReal.ofReal (GKEK.gibbsDensity U ε x)).toReal) =
      fun x => GKEK.gibbsDensity U ε x * f x := by
    funext x
    change f x * (ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))).toReal =
      Real.exp (-GKEK.ham U x / ε) * f x
    rw [ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))]
    ring
  rw [heq]

private theorem ksleExistsNormBoundOnCompact {α β : Type*} [TopologicalSpace α]
    [T2Space α] [NormedAddCommGroup β] [NormedSpace ℝ β]
    {K : Set α} (hK : IsCompact K) (f : α → β)
    (hf : Continuous f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨R, hR⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : β)).mp (hK.image hf).isBounded
  refine ⟨max R 0, le_max_right _ _, ?_⟩
  intro x hx
  have hxf : f x ∈ Metric.closedBall (0 : β) R := hR ⟨x, hx, rfl⟩
  have hdist : dist (f x) 0 ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hxf
  simpa [dist_zero_right] using le_trans hdist (le_max_left R 0)

private theorem ksleIntegrableSupportCompactBound {α : Type*}
    [MeasurableSpace α] [TopologicalSpace α] [T2Space α] [OpensMeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    {K : Set α} (hK : IsCompact K) {f : α → ℝ}
    (hf : Measurable f) (hsupp : Function.support f ⊆ K)
    (C : ℝ) (hbound : ∀ x ∈ K, ‖f x‖ ≤ C) : Integrable f μ := by
  apply (integrableOn_iff_integrable_of_support_subset hsupp).mp
  refine IntegrableOn.of_bound hK.measure_lt_top hf.aestronglyMeasurable C ?_
  exact (ae_restrict_iff' hK.measurableSet).2
    (Filter.Eventually.of_forall fun x hx => hbound x hx)

private def kslePhasePDirection {d : ℕ} (i : Fin d) : GKEK.Phase d :=
  GKEK.Phase.mk 0 (EuclideanSpace.single i 1)

private def kslePhaseQDirection {d : ℕ} (i : Fin d) : GKEK.Phase d :=
  GKEK.Phase.mk (EuclideanSpace.single i 1) 0

private theorem kslePhasePSliceContDiff {d : ℕ} (ψ : GKEK.Phase d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (q : GKEK.Pos d) :
    ContDiff ℝ ∞ (fun p : GKEK.Pos d => ψ (GKEK.Phase.mk q p)) := by
  let L : GKEK.Pos d →ₗ[ℝ] GKEK.Phase d :=
    (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).symm.toLinearMap.comp
      (LinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))
  let f : GKEK.Pos d → GKEK.Phase d := fun p => GKEK.Phase.mk q p
  have hmap (p : GKEK.Pos d) : f p = L p + f 0 := by
    change WithLp.toLp 2 (q, p) =
      WithLp.toLp 2 (0, p) + WithLp.toLp 2 (q, 0)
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
  simpa [Function.comp_def, A, f] using hψ.comp hA

private theorem kslePhaseQSliceContDiff {d : ℕ} (ψ : GKEK.Phase d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (p : GKEK.Pos d) :
    ContDiff ℝ ∞ (fun q : GKEK.Pos d => ψ (GKEK.Phase.mk q p)) := by
  let L : GKEK.Pos d →ₗ[ℝ] GKEK.Phase d :=
    (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).symm.toLinearMap.comp
      (LinearMap.inl ℝ (GKEK.Pos d) (GKEK.Pos d))
  let f : GKEK.Pos d → GKEK.Phase d := fun q => GKEK.Phase.mk q p
  have hmap (q : GKEK.Pos d) : f q = L q + f 0 := by
    change WithLp.toLp 2 (q, p) =
      WithLp.toLp 2 (q, 0) + WithLp.toLp 2 (0, p)
    rw [← WithLp.toLp_add]
    congr 1
    ext <;> simp
  let A : GKEK.Pos d →ᵃ[ℝ] GKEK.Phase d := AffineMap.mk' f L 0 (by
    intro q
    simpa using hmap q)
  have hcont : Continuous (A : GKEK.Pos d → GKEK.Phase d) :=
    A.continuous_of_finiteDimensional
  let Ac : GKEK.Pos d →ᴬ[ℝ] GKEK.Phase d := ⟨A, hcont⟩
  have hA : ContDiff ℝ ∞ (A : GKEK.Pos d → GKEK.Phase d) := Ac.contDiff
  simpa [Function.comp_def, A, f] using hψ.comp hA

private theorem kslePhaseMomentumPartialEqLineDeriv {d : ℕ}
    (ψ : GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (i : Fin d) (x : GKEK.Phase d) :
    GKEK.phaseMomentumPartial ψ i x =
      lineDeriv ℝ ψ x (kslePhasePDirection i) := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  let pslice : GKEK.Pos d → ℝ := fun p => ψ (GKEK.Phase.mk x.q p)
  have hp : ContDiff ℝ ∞ pslice := kslePhasePSliceContDiff ψ hψ x.q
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
  have hphaseLine : HasDerivAt (fun t : ℝ => ψ (x + t • kslePhasePDirection i))
      (fderiv ℝ ψ x (kslePhasePDirection i)) 0 :=
    hphase.hasFDerivAt.hasLineDerivAt (kslePhasePDirection i)
  have hphaseCoord (t : ℝ) :
      GKEK.Phase.mk x.q (x.p + t • e) = x + t • kslePhasePDirection i := by
    apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
    apply Prod.ext <;>
      simp [kslePhasePDirection, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
        WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hfun : (fun t : ℝ => pslice (x.p + t • e)) =
      (fun t => ψ (x + t • kslePhasePDirection i)) := by
    funext t
    exact congrArg ψ (hphaseCoord t)
  rw [GKEK.phaseMomentumPartial]
  change fderiv ℝ pslice x.p e = lineDeriv ℝ ψ x (kslePhasePDirection i)
  calc
    fderiv ℝ pslice x.p e = deriv (fun t : ℝ => pslice (x.p + t • e)) 0 :=
      hcoord.deriv.symm
    _ = deriv (fun t : ℝ => ψ (x + t • kslePhasePDirection i)) 0 := by rw [hfun]
    _ = fderiv ℝ ψ x (kslePhasePDirection i) := hphaseLine.deriv
    _ = lineDeriv ℝ ψ x (kslePhasePDirection i) :=
      hphase.lineDeriv_eq_fderiv.symm

private theorem ksleGradQCoordEqFDeriv {d : ℕ}
    (ψ : GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (i : Fin d) (x : GKEK.Phase d) :
    GKEK.gradQ (fun z => ψ z.2) (0, x) i =
      fderiv ℝ ψ x (kslePhaseQDirection i) := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  let qslice : GKEK.Pos d → ℝ := fun q => ψ (GKEK.Phase.mk q x.p)
  have hq : ContDiff ℝ ∞ qslice := kslePhaseQSliceContDiff ψ hψ x.p
  have hqd : DifferentiableAt ℝ qslice x.q :=
    (hq.differentiable (by norm_num)).differentiableAt
  have hphase : DifferentiableAt ℝ ψ x :=
    (hψ.differentiable (by norm_num)).differentiableAt
  have hcoord : HasDerivAt (fun t : ℝ => qslice (x.q + t • e))
      (fderiv ℝ qslice x.q e) 0 := by
    have hline : HasDerivAt (fun t : ℝ => x.q + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.q
    have hqd0 : HasFDerivAt qslice (fderiv ℝ qslice x.q)
        (x.q + (0 : ℝ) • e) := by simpa using hqd.hasFDerivAt
    simpa [Function.comp_def] using hqd0.comp_hasDerivAt 0 hline
  have hphaseLine : HasDerivAt (fun t : ℝ => ψ (x + t • kslePhaseQDirection i))
      (fderiv ℝ ψ x (kslePhaseQDirection i)) 0 :=
    hphase.hasFDerivAt.hasLineDerivAt (kslePhaseQDirection i)
  have hphaseCoord (t : ℝ) :
      GKEK.Phase.mk (x.q + t • e) x.p = x + t • kslePhaseQDirection i := by
    apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
    apply Prod.ext <;>
      simp [kslePhaseQDirection, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
        WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hfun : (fun t : ℝ => qslice (x.q + t • e)) =
      (fun t => ψ (x + t • kslePhaseQDirection i)) := by
    funext t
    exact congrArg ψ (hphaseCoord t)
  change gradient qslice x.q i = fderiv ℝ ψ x (kslePhaseQDirection i)
  rw [show gradient qslice x.q i = fderiv ℝ qslice x.q e by
    calc
      gradient qslice x.q i = inner ℝ (gradient qslice x.q) e := by
        rw [EuclideanSpace.inner_single_right]
        simp
      _ = fderiv ℝ qslice x.q e := inner_gradient_left]
  calc
    fderiv ℝ qslice x.q e = deriv (fun t : ℝ => qslice (x.q + t • e)) 0 :=
      hcoord.deriv.symm
    _ = deriv (fun t : ℝ => ψ (x + t • kslePhaseQDirection i)) 0 := by rw [hfun]
    _ = fderiv ℝ ψ x (kslePhaseQDirection i) := hphaseLine.deriv

private theorem ksleGradPCoordEqFDeriv {d : ℕ}
    (ψ : GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (i : Fin d) (x : GKEK.Phase d) :
    GKEK.gradP (fun z => ψ z.2) (0, x) i =
      fderiv ℝ ψ x (kslePhasePDirection i) := by
  let slice : GKEK.Pos d → ℝ := fun p => ψ (GKEK.Phase.mk x.q p)
  have hslice : ContDiff ℝ ∞ slice := kslePhasePSliceContDiff ψ hψ x.q
  have hderiv : DifferentiableAt ℝ ψ x :=
    (hψ.differentiable (by norm_num)).differentiableAt
  change gradient slice x.p i = _
  calc
    gradient slice x.p i = inner ℝ (gradient slice x.p)
        (EuclideanSpace.single i 1) := by
          rw [EuclideanSpace.inner_single_right]
          simp
    _ = fderiv ℝ slice x.p (EuclideanSpace.single i 1) := inner_gradient_left
    _ = GKEK.phaseMomentumPartial ψ i x := rfl
    _ = lineDeriv ℝ ψ x (kslePhasePDirection i) :=
      kslePhaseMomentumPartialEqLineDeriv ψ hψ i x
    _ = fderiv ℝ ψ x (kslePhasePDirection i) :=
      hderiv.lineDeriv_eq_fderiv

private theorem ksleGradQContinuous {d : ℕ}
    (ψ : GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    Continuous (fun x : GKEK.Phase d =>
      GKEK.gradQ (fun z => ψ z.2) (0, x)) := by
  have hc (i : Fin d) : Continuous (fun x : GKEK.Phase d =>
      GKEK.gradQ (fun z => ψ z.2) (0, x) i) := by
    have heq : (fun x : GKEK.Phase d =>
        GKEK.gradQ (fun z => ψ z.2) (0, x) i) =
        fun x => fderiv ℝ ψ x (kslePhaseQDirection i) := by
      funext x
      exact ksleGradQCoordEqFDeriv ψ hψ i x
    rw [heq]
    exact (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hpi : Continuous (fun x : GKEK.Phase d =>
      fun i : Fin d => GKEK.gradQ (fun z => ψ z.2) (0, x) i) := continuous_pi hc
  have heq : (fun x : GKEK.Phase d =>
      GKEK.gradQ (fun z => ψ z.2) (0, x)) =
      fun x => WithLp.toLp 2 (fun i : Fin d =>
        GKEK.gradQ (fun z => ψ z.2) (0, x) i) := by
    funext x
    apply WithLp.ofLp_injective
    rfl
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp hpi

private theorem ksleGradPContinuous {d : ℕ}
    (ψ : GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    Continuous (fun x : GKEK.Phase d =>
      GKEK.gradP (fun z => ψ z.2) (0, x)) := by
  have hc (i : Fin d) : Continuous (fun x : GKEK.Phase d =>
      GKEK.gradP (fun z => ψ z.2) (0, x) i) := by
    have heq : (fun x : GKEK.Phase d =>
        GKEK.gradP (fun z => ψ z.2) (0, x) i) =
        fun x => fderiv ℝ ψ x (kslePhasePDirection i) := by
      funext x
      exact ksleGradPCoordEqFDeriv ψ hψ i x
    rw [heq]
    exact (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hpi : Continuous (fun x : GKEK.Phase d =>
      fun i : Fin d => GKEK.gradP (fun z => ψ z.2) (0, x) i) := continuous_pi hc
  have heq : (fun x : GKEK.Phase d =>
      GKEK.gradP (fun z => ψ z.2) (0, x)) =
      fun x => WithLp.toLp 2 (fun i : Fin d =>
        GKEK.gradP (fun z => ψ z.2) (0, x) i) := by
    funext x
    apply WithLp.ofLp_injective
    rfl
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp hpi

private theorem kslePhaseMomentumPartialContDiff {d : ℕ}
    (ψ : GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d) :
    ContDiff ℝ ∞ (GKEK.phaseMomentumPartial ψ i) := by
  have heq : GKEK.phaseMomentumPartial ψ i =
      fun x => fderiv ℝ ψ x (kslePhasePDirection i) := by
    funext x
    rw [kslePhaseMomentumPartialEqLineDeriv ψ hψ i x,
      (hψ.differentiable (by norm_num)).differentiableAt.lineDeriv_eq_fderiv]
  rw [heq]
  exact (hψ.fderiv_right (by simp)).clm_apply contDiff_const

private theorem kslePhaseMomentumPartialIsTest {d : ℕ}
    (ψ : GKEK.Phase d → ℝ) (hψ : GKEK.IsPhaseTest ψ) (i : Fin d) :
    GKEK.IsPhaseTest (GKEK.phaseMomentumPartial ψ i) := by
  let g : GKEK.Phase d → ℝ :=
    fun x => fderiv ℝ ψ x (kslePhasePDirection i)
  have heq : GKEK.phaseMomentumPartial ψ i = g := by
    funext x
    rw [kslePhaseMomentumPartialEqLineDeriv ψ hψ.1 i x,
      (hψ.1.differentiable (by norm_num)).differentiableAt.lineDeriv_eq_fderiv]
  have hg : ContDiff ℝ ∞ g := by
    rw [← heq]
    exact kslePhaseMomentumPartialContDiff ψ hψ.1 i
  have hcompact : HasCompactSupport g :=
    HasCompactSupport.fderiv_apply ℝ hψ.2 (kslePhasePDirection i)
  exact ⟨heq ▸ hg, heq ▸ hcompact⟩

private theorem ksleLapPEqSumSecondPartial {d : ℕ}
    (ψ : GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (x : GKEK.Phase d) :
    GKEK.lapP (fun z => ψ z.2) (0, x) =
      ∑ i : Fin d,
        GKEK.phaseMomentumPartial
          (fun y : GKEK.Phase d => GKEK.phaseMomentumPartial ψ i y) i x := by
  let f : GKEK.Pos d → ℝ := fun p => ψ (GKEK.Phase.mk x.q p)
  have hf : ContDiff ℝ ∞ f := kslePhasePSliceContDiff ψ hψ x.q
  rw [GKEK.lapP]
  change Laplacian.laplacian f x.p = _
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    f (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
  apply Finset.sum_congr rfl
  intro i hi
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x.p :=
    (contDiff_infty_iff_fderiv.mp hf).2.differentiable (by simp) x.p
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  have happ := fderiv_clm_apply (c := fun y : GKEK.Pos d => fderiv ℝ f y)
    (u := fun _ : GKEK.Pos d => e) hfd (differentiableAt_const e)
  have heval := congrArg (fun L : GKEK.Pos d →L[ℝ] ℝ => L e) happ
  have hsecond :
      fderiv ℝ (fun y => fderiv ℝ f y e) x.p e =
        fderiv ℝ (fderiv ℝ f) x.p e e := by
    simpa using heval
  change (fderiv ℝ (fderiv ℝ f) x.p e) e = _
  rw [← hsecond]
  rfl

private theorem ksleLapPContinuous {d : ℕ}
    (ψ : GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    Continuous (fun x : GKEK.Phase d =>
      GKEK.lapP (fun z => ψ z.2) (0, x)) := by
  have hsecond (i : Fin d) : ContDiff ℝ ∞
      (GKEK.phaseMomentumPartial (fun y => GKEK.phaseMomentumPartial ψ i y) i) :=
    kslePhaseMomentumPartialContDiff (GKEK.phaseMomentumPartial ψ i)
      (kslePhaseMomentumPartialContDiff ψ hψ i) i
  have hsum : Continuous (fun x : GKEK.Phase d =>
      ∑ i : Fin d, GKEK.phaseMomentumPartial
        (fun y => GKEK.phaseMomentumPartial ψ i y) i x) := by
    apply continuous_finsetSum
    intro i hi
    exact (hsecond i).continuous
  have heq : (fun x : GKEK.Phase d => GKEK.lapP (fun z => ψ z.2) (0, x)) =
      fun x => ∑ i : Fin d, GKEK.phaseMomentumPartial
        (fun y => GKEK.phaseMomentumPartial ψ i y) i x := by
    funext x
    exact ksleLapPEqSumSecondPartial ψ hψ x
  rw [heq]
  exact hsum

private theorem ksleGradientNormBoundOnCompact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U)
    {K : Set (GKEK.Phase d)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖gradient U x.q‖ ≤ C := by
  have hqLip : LipschitzWith 1 (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change ‖(WithLp.ofLp x).1 - (WithLp.ofLp y).1‖ ≤ 1 * ‖x - y‖
    rw [one_mul, ← WithLp.ofLp_sub (p := (2 : ℝ≥0∞))]
    exact WithLp.norm_fst_le (p := (2 : ℝ≥0∞))
      (α := GKEK.Pos d) (β := GKEK.Pos d) (x - y)
  let Q : Set (GKEK.Pos d) := GKEK.Phase.q '' K
  have hQcompact : IsCompact Q := hK.image hqLip.continuous
  obtain ⟨δ, hδ, hQextUniv⟩ :=
    hQcompact.exists_cthickening_subset_open isOpen_univ (by intro q hq; trivial)
  let Qext : Set (GKEK.Pos d) := Metric.cthickening δ Q
  have hQextCompact : IsCompact Qext := hQcompact.cthickening
  obtain ⟨C, hUlip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    hQextCompact (hLip.locallyLipschitzOn (s := Qext))
  refine ⟨C, C.2, ?_⟩
  intro x hx
  have hqx : x.q ∈ Q := ⟨x, hx, rfl⟩
  have hqInterior : x.q ∈ interior Qext := by
    apply Metric.thickening_subset_interior_cthickening
    apply Metric.mem_thickening_iff.mpr
    refine ⟨x.q, hqx, ?_⟩
    simp [hδ]
  have hUlipInterior : LipschitzOnWith C U (interior Qext) :=
    hUlip.mono interior_subset
  have hderiv := norm_fderiv_le_of_lipschitzOn ℝ
    (isOpen_interior.mem_nhds hqInterior) hUlipInterior
  calc
    ‖gradient U x.q‖ = ‖fderiv ℝ U x.q‖ := by
      rw [gradient]
      exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.norm_map _
    _ ≤ C := hderiv

private theorem ksleMeasurableGradient {d : ℕ} (U : GKEK.Pos d → ℝ) :
    Measurable (fun x : GKEK.Phase d => gradient U x.q) := by
  change Measurable (fun x : GKEK.Phase d =>
    (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm (fderiv ℝ U x.q))
  exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.continuous.measurable.comp
    ((measurable_fderiv ℝ U).comp
      (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).measurable)

private theorem kslePhaseEqZeroOfNotMemTsupport {d : ℕ}
    {ψ : GKEK.Phase d → ℝ} {x : GKEK.Phase d}
    (hx : x ∉ tsupport ψ) : ψ x = 0 := by
  have hxSup : x ∉ Function.support ψ := fun h => hx (subset_tsupport ψ h)
  exact not_ne_iff.mp (by simpa [Function.mem_support] using hxSup)

private theorem ksleIntegrableGibbsContinuousCompact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U)
    {f : GKEK.Phase d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    Integrable f (GKEK.gibbs U ε) := by
  let K : Set (GKEK.Phase d) := tsupport f
  have hK : IsCompact K := hfc.isCompact
  have hρfcont : Continuous (fun x => GKEK.gibbsDensity U ε x * f x) :=
    (ksleGibbsDensityContinuous U ε hLip).mul hf
  obtain ⟨C, hC, hbound⟩ := ksleExistsNormBoundOnCompact hK
    (fun x => GKEK.gibbsDensity U ε x * f x) hρfcont
  have hsupp : Function.support (fun x => GKEK.gibbsDensity U ε x * f x) ⊆ K := by
    intro x hx
    by_contra hxK
    exact (Function.mem_support.mp hx)
      (by simp [kslePhaseEqZeroOfNotMemTsupport hxK])
  have hρfint : Integrable
      (fun x => GKEK.gibbsDensity U ε x * f x) volume :=
    ksleIntegrableSupportCompactBound hK hρfcont.measurable hsupp C hbound
  exact (ksleIntegrableGibbsIffDensity U ε hLip f).2 hρfint

private theorem ksleHamiltonianTransportMeasurable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ψ : GKEK.Phase d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) :
    Measurable (fun x : GKEK.Phase d =>
      GKEK.Internal.Cauchy.hamiltonianTransport U (fun z => ψ z.2) (0, x)) := by
  have hp : Measurable (fun x : GKEK.Phase d => x.p) :=
    (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).measurable
  have hqg : Measurable (fun x : GKEK.Phase d =>
      GKEK.gradQ (fun z => ψ z.2) (0, x)) :=
    (ksleGradQContinuous ψ hψ).measurable
  have hpg : Measurable (fun x : GKEK.Phase d =>
      GKEK.gradP (fun z => ψ z.2) (0, x)) :=
    (ksleGradPContinuous ψ hψ).measurable
  have hUg : Measurable (fun x : GKEK.Phase d => gradient U x.q) :=
    ksleMeasurableGradient U
  change Measurable (fun x : GKEK.Phase d =>
    inner ℝ x.p (GKEK.gradQ (fun z => ψ z.2) (0, x)) -
      inner ℝ (gradient U x.q) (GKEK.gradP (fun z => ψ z.2) (0, x)))
  exact (hp.inner hqg).sub (hUg.inner hpg)

private theorem ksleHamiltonianTransportPairingIntegrable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U)
    (a b : GKEK.Phase d → ℝ) (ha : GKEK.IsPhaseTest a)
    (hb : GKEK.IsPhaseTest b) :
    Integrable (fun x => a x *
      GKEK.Internal.Cauchy.hamiltonianTransport U (fun z => b z.2) (0, x))
      (GKEK.gibbs U ε) := by
  let K : Set (GKEK.Phase d) := tsupport a
  have hK : IsCompact K := ha.2.isCompact
  let H : GKEK.Phase d → ℝ := fun x =>
    GKEK.Internal.Cauchy.hamiltonianTransport U (fun z => b z.2) (0, x)
  let f : GKEK.Phase d → ℝ := fun x => a x * H x
  have hρcont : Continuous (GKEK.gibbsDensity U ε) :=
    ksleGibbsDensityContinuous U ε hLip
  have haCont : Continuous a := ha.1.continuous
  have hpCont : Continuous (fun x : GKEK.Phase d => x.p) :=
    WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
  have hqGradCont : Continuous (fun x : GKEK.Phase d =>
      GKEK.gradQ (fun z => b z.2) (0, x)) := ksleGradQContinuous b hb.1
  have hpGradCont : Continuous (fun x : GKEK.Phase d =>
      GKEK.gradP (fun z => b z.2) (0, x)) := ksleGradPContinuous b hb.1
  obtain ⟨Bρ, hBρ, hρB⟩ := ksleExistsNormBoundOnCompact hK
    (GKEK.gibbsDensity U ε) hρcont
  obtain ⟨Ba, hBa, haB⟩ := ksleExistsNormBoundOnCompact hK a haCont
  obtain ⟨Bp, hBp, hpB⟩ := ksleExistsNormBoundOnCompact hK
    (fun x : GKEK.Phase d => x.p) hpCont
  obtain ⟨Bq, hBq, hqB⟩ := ksleExistsNormBoundOnCompact hK
    (fun x => GKEK.gradQ (fun z => b z.2) (0, x)) hqGradCont
  obtain ⟨Bg, hBg, hgB⟩ := ksleGradientNormBoundOnCompact U hLip hK
  obtain ⟨Bpgrad, hBpgrad, hpgradB⟩ := ksleExistsNormBoundOnCompact hK
    (fun x => GKEK.gradP (fun z => b z.2) (0, x)) hpGradCont
  have hHbound : ∀ x ∈ K, ‖H x‖ ≤ Bp * Bq + Bg * Bpgrad := by
    intro x hx
    change ‖inner ℝ x.p (GKEK.gradQ (fun z => b z.2) (0, x)) -
      inner ℝ (gradient U x.q) (GKEK.gradP (fun z => b z.2) (0, x))‖ ≤ _
    calc
      _ ≤ ‖inner ℝ x.p (GKEK.gradQ (fun z => b z.2) (0, x))‖ +
          ‖inner ℝ (gradient U x.q) (GKEK.gradP (fun z => b z.2) (0, x))‖ :=
        norm_sub_le _ _
      _ ≤ ‖x.p‖ * ‖GKEK.gradQ (fun z => b z.2) (0, x)‖ +
          ‖gradient U x.q‖ * ‖GKEK.gradP (fun z => b z.2) (0, x)‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ ≤ Bp * Bq + Bg * Bpgrad := by
        apply add_le_add
        · exact mul_le_mul (hpB x hx) (hqB x hx) (norm_nonneg _) hBp
        · exact mul_le_mul (hgB x hx) (hpgradB x hx) (norm_nonneg _) hBg
  have hHmeas : Measurable H := ksleHamiltonianTransportMeasurable U b hb.1
  have hfmeas : Measurable f := by
    change Measurable (fun x => a x * H x)
    exact haCont.measurable.mul hHmeas
  have hρfmeas : Measurable (fun x => GKEK.gibbsDensity U ε x * f x) :=
    hρcont.measurable.mul hfmeas
  have hsupp : Function.support (fun x => GKEK.gibbsDensity U ε x * f x) ⊆ K := by
    intro x hx
    by_contra hxK
    have hxT : x ∉ tsupport a := by simpa [K] using hxK
    have ha0 : a x = 0 := kslePhaseEqZeroOfNotMemTsupport hxT
    exact (Function.mem_support.mp hx) (by simp [f, H, ha0])
  have hbound : ∀ x ∈ K,
      ‖GKEK.gibbsDensity U ε x * f x‖ ≤ Bρ * (Ba * (Bp * Bq + Bg * Bpgrad)) := by
    intro x hx
    calc
      ‖GKEK.gibbsDensity U ε x * f x‖ =
          ‖GKEK.gibbsDensity U ε x‖ * (‖a x‖ * ‖H x‖) := by
            simp [f, H, norm_mul]
      _ ≤ Bρ * (Ba * (Bp * Bq + Bg * Bpgrad)) := by
        apply mul_le_mul (hρB x hx) ?_
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hBρ
        exact mul_le_mul (haB x hx) (hHbound x hx) (norm_nonneg _) hBa
  have hρfint : Integrable
      (fun x => GKEK.gibbsDensity U ε x * f x) volume :=
    ksleIntegrableSupportCompactBound hK hρfmeas hsupp
      (Bρ * (Ba * (Bp * Bq + Bg * Bpgrad))) hbound
  rw [ksleIntegrableGibbsIffDensity U ε hLip f]
  exact hρfint

private def ksleMomentumOperator {d : ℕ} (γ ε : ℝ)
    (ψ : GKEK.Phase d → ℝ) (x : GKEK.Phase d) : ℝ :=
  γ * ε * GKEK.lapP (fun z => ψ z.2) (0, x) -
    γ * inner ℝ x.p (GKEK.gradP (fun z => ψ z.2) (0, x))

private theorem ksleMomentumOperatorContinuous {d : ℕ} (γ ε : ℝ)
    (ψ : GKEK.Phase d → ℝ) (hψ : GKEK.IsPhaseTest ψ) :
    Continuous (ksleMomentumOperator γ ε ψ) := by
  have hp : Continuous (fun x : GKEK.Phase d => x.p) :=
    WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
  have hgrad := ksleGradPContinuous ψ hψ.1
  have hlap := ksleLapPContinuous ψ hψ.1
  change Continuous (fun x => γ * ε * GKEK.lapP (fun z => ψ z.2) (0, x) -
    γ * inner ℝ x.p (GKEK.gradP (fun z => ψ z.2) (0, x)))
  exact ((continuous_const.mul continuous_const).mul hlap).sub
    (continuous_const.mul (hp.inner hgrad))

private theorem ksleMomentumPairingIntegrable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hLip : LocallyLipschitz U)
    (a b : GKEK.Phase d → ℝ) (ha : GKEK.IsPhaseTest a)
    (hb : GKEK.IsPhaseTest b) :
    Integrable (fun x => a x * ksleMomentumOperator γ ε b x)
      (GKEK.gibbs U ε) := by
  apply ksleIntegrableGibbsContinuousCompact U ε hLip
  · exact ha.1.continuous.mul (ksleMomentumOperatorContinuous γ ε b hb)
  · exact ha.2.mul_right

private theorem ksleGeneratorAdjointOnTests {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (a b : GKEK.Phase d → ℝ)
    (ha : GKEK.IsPhaseTest a) (hb : GKEK.IsPhaseTest b) :
    ∫ x, a x * GKEK.generator U γ ε (fun z => b z.2) (0, x)
        ∂GKEK.gibbs U ε =
      ∫ x, b x * GKEK.adjOp U γ ε (fun z => a z.2) (0, x)
        ∂GKEK.gibbs U ε := by
  let H (ψ : GKEK.Phase d → ℝ) (x : GKEK.Phase d) :=
    GKEK.Internal.Cauchy.hamiltonianTransport U (fun z => ψ z.2) (0, x)
  let M (ψ : GKEK.Phase d → ℝ) := ksleMomentumOperator γ ε ψ
  have hgen (ψ : GKEK.Phase d → ℝ) (x : GKEK.Phase d) :
      GKEK.generator U γ ε (fun z => ψ z.2) (0, x) = H ψ x + M ψ x := by
    simp only [GKEK.generator, H, M, ksleMomentumOperator,
      GKEK.Internal.Cauchy.hamiltonianTransport]
    rw [inner_add_left, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]
    ring
  have hadj (ψ : GKEK.Phase d → ℝ) (x : GKEK.Phase d) :
      GKEK.adjOp U γ ε (fun z => ψ z.2) (0, x) = -H ψ x + M ψ x := by
    simp only [GKEK.adjOp, H, M, ksleMomentumOperator,
      GKEK.Internal.Cauchy.hamiltonianTransport]
    rw [inner_sub_left, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]
    ring
  have hHa : Integrable (fun x => a x * H b x) (GKEK.gibbs U ε) := by
    simpa [H] using ksleHamiltonianTransportPairingIntegrable U ε hLip a b ha hb
  have hHb : Integrable (fun x => b x * H a x) (GKEK.gibbs U ε) := by
    simpa [H] using ksleHamiltonianTransportPairingIntegrable U ε hLip b a hb ha
  have hMa : Integrable (fun x => a x * M b x) (GKEK.gibbs U ε) := by
    simpa [M] using ksleMomentumPairingIntegrable U γ ε hLip a b ha hb
  have hMb : Integrable (fun x => b x * M a x) (GKEK.gibbs U ε) := by
    simpa [M] using ksleMomentumPairingIntegrable U γ ε hLip b a hb ha
  have hIBP := GKEK.Internal.Cauchy.pdeK1CoreEnergyWeightedIbp
    U γ ε hγ hε hLip a b ha hb
  have hIBPReverse := GKEK.Internal.Cauchy.pdeK1CoreEnergyWeightedIbp
    U γ ε hγ hε hLip b a hb ha
  have hMomentum : ∫ x, a x * M b x ∂GKEK.gibbs U ε =
      ∫ x, b x * M a x ∂GKEK.gibbs U ε := by
    have hInner : ∫ x, inner ℝ (GKEK.gradP (fun z => a z.2) (0, x))
        (GKEK.gradP (fun z => b z.2) (0, x)) ∂GKEK.gibbs U ε =
        ∫ x, inner ℝ (GKEK.gradP (fun z => b z.2) (0, x))
          (GKEK.gradP (fun z => a z.2) (0, x)) ∂GKEK.gibbs U ε := by
      apply integral_congr_ae
      filter_upwards with x
      exact real_inner_comm _ _
    calc
      ∫ x, a x * M b x ∂GKEK.gibbs U ε =
          -γ * ε * ∫ x, inner ℝ (GKEK.gradP (fun z => a z.2) (0, x))
            (GKEK.gradP (fun z => b z.2) (0, x)) ∂GKEK.gibbs U ε := by
        simpa [M, ksleMomentumOperator] using hIBP.2
      _ = -γ * ε * ∫ x, inner ℝ (GKEK.gradP (fun z => b z.2) (0, x))
            (GKEK.gradP (fun z => a z.2) (0, x)) ∂GKEK.gibbs U ε := by rw [hInner]
      _ = ∫ x, b x * M a x ∂GKEK.gibbs U ε := by
        symm
        simpa [M, ksleMomentumOperator] using hIBPReverse.2
  have hleftEq :
      (fun x => a x * GKEK.generator U γ ε (fun z => b z.2) (0, x)) =ᵐ[
        GKEK.gibbs U ε] (fun x => a x * H b x + a x * M b x) := by
    filter_upwards with x
    rw [hgen]
    ring
  have hrightEq :
      (fun x => b x * GKEK.adjOp U γ ε (fun z => a z.2) (0, x)) =ᵐ[
        GKEK.gibbs U ε] (fun x => -(b x * H a x) + b x * M a x) := by
    filter_upwards with x
    rw [hadj]
    ring
  have hleft : Integrable (fun x => a x * GKEK.generator U γ ε
      (fun z => b z.2) (0, x)) (GKEK.gibbs U ε) := by
    exact (integrable_congr hleftEq).2 (hHa.add hMa)
  have hright : Integrable (fun x => b x * GKEK.adjOp U γ ε
      (fun z => a z.2) (0, x)) (GKEK.gibbs U ε) := by
    exact (integrable_congr hrightEq).2 (hHb.neg.add hMb)
  calc
    ∫ x, a x * GKEK.generator U γ ε (fun z => b z.2) (0, x)
        ∂GKEK.gibbs U ε =
      ∫ x, (a x * H b x + a x * M b x) ∂GKEK.gibbs U ε := by
        apply integral_congr_ae
        filter_upwards with x
        rw [hgen]
        ring
    _ = (∫ x, a x * H b x ∂GKEK.gibbs U ε) +
        ∫ x, a x * M b x ∂GKEK.gibbs U ε := integral_add hHa hMa
    _ = (∫ x, -(b x * H a x) ∂GKEK.gibbs U ε) +
        ∫ x, b x * M a x ∂GKEK.gibbs U ε := by
      have hTransport :
          ∫ x, a x * H b x ∂GKEK.gibbs U ε =
            ∫ x, -(b x * H a x) ∂GKEK.gibbs U ε := by
        calc
          ∫ x, a x * H b x ∂GKEK.gibbs U ε =
              -∫ x, b x * H a x ∂GKEK.gibbs U ε := by
            simpa [H] using hIBP.1
          _ = ∫ x, -(b x * H a x) ∂GKEK.gibbs U ε := by
            rw [integral_neg]
      rw [hTransport, hMomentum]
    _ = ∫ x, (-(b x * H a x) + b x * M a x) ∂GKEK.gibbs U ε := by
        symm
        exact integral_add hHb.neg hMb
    _ = ∫ x, b x * GKEK.adjOp U γ ε (fun z => a z.2) (0, x)
        ∂GKEK.gibbs U ε := by
        apply integral_congr_ae
        filter_upwards with x
        rw [hadj]
        ring

private theorem phaseMk_self {d : ℕ} (x : GKEK.Phase d) :
    GKEK.Phase.mk x.q x.p = x := by
  change WithLp.toLp 2 (WithLp.ofLp x) = x
  exact WithLp.toLp_ofLp 2 x

private theorem gradQ_congr_of_eventuallyEq {d : ℕ}
    {f g : GKEK.Phase d → ℝ} {x : GKEK.Phase d}
    (h : f =ᶠ[𝓝 x] g) :
    GKEK.gradQ (fun z => f z.2) (0, x) =
      GKEK.gradQ (fun z => g z.2) (0, x) := by
  have hc : ContinuousAt (fun q : GKEK.Pos d => GKEK.Phase.mk q x.p) x.q := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
    change ContinuousAt (fun q : GKEK.Pos d => e.symm (q, x.p)) x.q
    fun_prop
  have hmap : Tendsto (fun q : GKEK.Pos d => GKEK.Phase.mk q x.p)
      (𝓝 x.q) (𝓝 x) := by
    simpa [phaseMk_self] using hc.tendsto
  have hslice : (fun q : GKEK.Pos d => f (GKEK.Phase.mk q x.p)) =ᶠ[𝓝 x.q]
      (fun q => g (GKEK.Phase.mk q x.p)) := hmap.eventually h
  change gradient (fun q => f (GKEK.Phase.mk q x.p)) x.q =
    gradient (fun q => g (GKEK.Phase.mk q x.p)) x.q
  unfold gradient
  rw [hslice.fderiv_eq]

private theorem gradP_congr_of_eventuallyEq {d : ℕ}
    {f g : GKEK.Phase d → ℝ} {x : GKEK.Phase d}
    (h : f =ᶠ[𝓝 x] g) :
    GKEK.gradP (fun z => f z.2) (0, x) =
      GKEK.gradP (fun z => g z.2) (0, x) := by
  have hc : ContinuousAt (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) x.p := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
    change ContinuousAt (fun p : GKEK.Pos d => e.symm (x.q, p)) x.p
    fun_prop
  have hmap : Tendsto (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p)
      (𝓝 x.p) (𝓝 x) := by
    simpa [phaseMk_self] using hc.tendsto
  have hslice : (fun p : GKEK.Pos d => f (GKEK.Phase.mk x.q p)) =ᶠ[𝓝 x.p]
      (fun p => g (GKEK.Phase.mk x.q p)) := hmap.eventually h
  change gradient (fun p => f (GKEK.Phase.mk x.q p)) x.p =
    gradient (fun p => g (GKEK.Phase.mk x.q p)) x.p
  unfold gradient
  rw [hslice.fderiv_eq]

private theorem lapP_congr_of_eventuallyEq {d : ℕ}
    {f g : GKEK.Phase d → ℝ} {x : GKEK.Phase d}
    (h : f =ᶠ[𝓝 x] g) :
    GKEK.lapP (fun z => f z.2) (0, x) =
      GKEK.lapP (fun z => g z.2) (0, x) := by
  have hc : ContinuousAt (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) x.p := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
    change ContinuousAt (fun p : GKEK.Pos d => e.symm (x.q, p)) x.p
    fun_prop
  have hmap : Tendsto (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p)
      (𝓝 x.p) (𝓝 x) := by
    simpa [phaseMk_self] using hc.tendsto
  have hslice : (fun p : GKEK.Pos d => f (GKEK.Phase.mk x.q p)) =ᶠ[𝓝 x.p]
      (fun p => g (GKEK.Phase.mk x.q p)) := hmap.eventually h
  have hsecond := (hslice.iteratedFDeriv ℝ 2).self_of_nhds
  rw [GKEK.lapP, GKEK.lapP, TauCeti.laplacian_eq_traceL_iteratedFDeriv,
    TauCeti.laplacian_eq_traceL_iteratedFDeriv, hsecond]

private theorem generator_congr_of_eventuallyEq {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) {f g : GKEK.Phase d → ℝ}
    {x : GKEK.Phase d} (h : f =ᶠ[𝓝 x] g) :
    GKEK.generator U γ ε (fun z => f z.2) (0, x) =
      GKEK.generator U γ ε (fun z => g z.2) (0, x) := by
  simp only [GKEK.generator, gradQ_congr_of_eventuallyEq h,
    gradP_congr_of_eventuallyEq h, lapP_congr_of_eventuallyEq h]

private theorem adjOp_congr_of_eventuallyEq {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) {f g : GKEK.Phase d → ℝ}
    {x : GKEK.Phase d} (h : f =ᶠ[𝓝 x] g) :
    GKEK.adjOp U γ ε (fun z => f z.2) (0, x) =
      GKEK.adjOp U γ ε (fun z => g z.2) (0, x) := by
  simp only [GKEK.adjOp, gradQ_congr_of_eventuallyEq h,
    gradP_congr_of_eventuallyEq h, lapP_congr_of_eventuallyEq h]

private theorem adjOp_eq_zero_of_not_mem_tsupport {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) {χ : GKEK.Phase d → ℝ}
    {x : GKEK.Phase d} (hx : x ∉ tsupport χ) :
    GKEK.adjOp U γ ε (fun z => χ z.2) (0, x) = 0 := by
  have hχ : χ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    (notMem_tsupport_iff_eventuallyEq).mp hx
  rw [adjOp_congr_of_eventuallyEq U γ ε hχ]
  simp [GKEK.adjOp, GKEK.gradQ, GKEK.gradP, GKEK.lapP]

private theorem ksleGradientSquare {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x : E)
    (hf : DifferentiableAt ℝ f x) :
    gradient (fun y => f y ^ 2) x = ((2 : ℝ) * f x) • gradient f x := by
  have hpow : (fun y => f y ^ 2) = fun y => f y * f y := by
    funext y
    ring
  rw [hpow]
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient, map_smul, toDual_gradient]
  have hmul := fderiv_fun_mul hf hf
  rw [hmul]
  ext v
  simp only [add_apply, smul_apply]
  ring

private theorem ksleGradPSquare {d : ℕ} (w : GKEK.Phase d → ℝ)
    (hw : ContDiff ℝ ∞ w) (x : GKEK.Phase d) :
    GKEK.gradP (fun z => w z.2 ^ 2) (0, x) =
      ((2 : ℝ) * w x) • GKEK.gradP (fun z => w z.2) (0, x) := by
  have h := ksleGradientSquare (fun p : GKEK.Pos d => w (GKEK.Phase.mk x.q p))
    x.p ((kslePhasePSliceContDiff w hw x.q).differentiable (by norm_num) |>.differentiableAt)
  simpa [GKEK.gradP, phaseMk_self] using h

private theorem ksleGradQSquare {d : ℕ} (w : GKEK.Phase d → ℝ)
    (hw : ContDiff ℝ ∞ w) (x : GKEK.Phase d) :
    GKEK.gradQ (fun z => w z.2 ^ 2) (0, x) =
      ((2 : ℝ) * w x) • GKEK.gradQ (fun z => w z.2) (0, x) := by
  have h := ksleGradientSquare (fun q : GKEK.Pos d => w (GKEK.Phase.mk q x.p))
    x.q ((kslePhaseQSliceContDiff w hw x.p).differentiable (by norm_num) |>.differentiableAt)
  simpa [GKEK.gradQ, phaseMk_self] using h

private theorem ksleLapPSquare {d : ℕ} (w : GKEK.Phase d → ℝ)
    (hw : ContDiff ℝ ∞ w) (x : GKEK.Phase d) :
    GKEK.lapP (fun z => w z.2 ^ 2) (0, x) =
      2 * w x * GKEK.lapP (fun z => w z.2) (0, x) +
        2 * ‖GKEK.gradP (fun z => w z.2) (0, x)‖ ^ 2 := by
  let f : GKEK.Pos d → ℝ := fun p => w (GKEK.Phase.mk x.q p)
  have hf : ContDiff ℝ ∞ f := kslePhasePSliceContDiff w hw x.q
  have hfat : ContDiffAt ℝ 2 f x.p := hf.contDiffAt.of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hmul := hfat.laplacian_fun_mul hfat
  rw [GKEK.lapP, GKEK.lapP]
  change Laplacian.laplacian (fun p => f p ^ 2) x.p =
    2 * w x * Laplacian.laplacian f x.p + 2 * ‖gradient f x.p‖ ^ 2
  rw [show (fun p => f p ^ 2) = fun p => f p * f p by funext p; ring, hmul]
  simp only [real_inner_self_eq_norm_sq]
  have hfx : f x.p = w x := by simp [f, phaseMk_self]
  rw [hfx]
  ring

private theorem ksleGeneratorSquare {d : ℕ} (U : GKEK.Pos d → ℝ)
    (γ ε : ℝ) (w : GKEK.Phase d → ℝ) (hw : ContDiff ℝ ∞ w)
    (x : GKEK.Phase d) :
    GKEK.generator U γ ε (fun z => w z.2 ^ 2) (0, x) =
      2 * w x * GKEK.generator U γ ε (fun z => w z.2) (0, x) +
        2 * γ * ε * ‖GKEK.gradP (fun z => w z.2) (0, x)‖ ^ 2 := by
  simp only [GKEK.generator, ksleGradQSquare w hw x, ksleGradPSquare w hw x,
    ksleLapPSquare w hw x]
  simp only [inner_smul_right]
  ring

private theorem ksleGeneratorLocallyIntegrable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hUlip : LocallyLipschitz U)
    (w : GKEK.Phase d → ℝ) (hw : ContDiff ℝ ∞ w) :
    LocallyIntegrableOn
      (fun x => GKEK.generator U γ ε (fun z => w z.2) (0, x)) Set.univ volume := by
  rw [locallyIntegrableOn_iff isOpen_univ.isLocallyClosed]
  intro K hKuniv hK
  have hp : Continuous (fun x : GKEK.Phase d => x.p) :=
    WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
  have hq : Continuous (fun x : GKEK.Phase d =>
      GKEK.gradQ (fun z => w z.2) (0, x)) := ksleGradQContinuous w hw
  have hgradp : Continuous (fun x : GKEK.Phase d =>
      GKEK.gradP (fun z => w z.2) (0, x)) := ksleGradPContinuous w hw
  have hlap : Continuous (fun x : GKEK.Phase d =>
      GKEK.lapP (fun z => w z.2) (0, x)) := ksleLapPContinuous w hw
  have hgradU : Measurable (fun x : GKEK.Phase d => gradient U x.q) :=
    ksleMeasurableGradient U
  have hgammaP : Measurable (fun x : GKEK.Phase d => γ • x.p) := by fun_prop
  have hgradSum : Measurable (fun x : GKEK.Phase d => gradient U x.q + γ • x.p) :=
    hgradU.add hgammaP
  have hfirst : Measurable (fun x : GKEK.Phase d =>
      inner ℝ x.p (GKEK.gradQ (fun z => w z.2) (0, x))) :=
    hp.measurable.inner hq.measurable
  have hsecond : Measurable (fun x : GKEK.Phase d =>
      inner ℝ (gradient U x.q + γ • x.p)
        (GKEK.gradP (fun z => w z.2) (0, x))) :=
    hgradSum.inner hgradp.measurable
  have hthird : Measurable (fun x : GKEK.Phase d =>
      γ * ε * GKEK.lapP (fun z => w z.2) (0, x)) :=
    (measurable_const : Measurable (fun _ : GKEK.Phase d => γ * ε)).mul hlap.measurable
  have hgenMeas : Measurable (fun x : GKEK.Phase d =>
      GKEK.generator U γ ε (fun z => w z.2) (0, x)) := by
    change Measurable (fun x =>
      inner ℝ x.p (GKEK.gradQ (fun z => w z.2) (0, x)) -
        inner ℝ (gradient U x.q + γ • x.p)
          (GKEK.gradP (fun z => w z.2) (0, x)) +
        γ * ε * GKEK.lapP (fun z => w z.2) (0, x))
    exact hfirst.sub hsecond |>.add hthird
  obtain ⟨Bp, hBp, hpB⟩ := ksleExistsNormBoundOnCompact hK
    (fun x : GKEK.Phase d => x.p) hp
  obtain ⟨Bq, hBq, hqB⟩ := ksleExistsNormBoundOnCompact hK
    (fun x => GKEK.gradQ (fun z => w z.2) (0, x)) hq
  obtain ⟨Bg, hBg, hgB⟩ := ksleExistsNormBoundOnCompact hK
    (fun x => GKEK.gradP (fun z => w z.2) (0, x)) hgradp
  obtain ⟨Blap, hBlap, hlapB⟩ := ksleExistsNormBoundOnCompact hK
    (fun x => GKEK.lapP (fun z => w z.2) (0, x)) hlap
  obtain ⟨Bu, hBu, hUgB⟩ := ksleGradientNormBoundOnCompact U hUlip hK
  let C := Bp * Bq + (Bu + |γ| * Bp) * Bg + |γ * ε| * Blap
  have hC : 0 ≤ C := by positivity
  have hbound : ∀ x ∈ K,
      ‖GKEK.generator U γ ε (fun z => w z.2) (0, x)‖ ≤ C := by
    intro x hx
    let A := inner ℝ x.p (GKEK.gradQ (fun z => w z.2) (0, x))
    let B := inner ℝ (gradient U x.q + γ • x.p)
      (GKEK.gradP (fun z => w z.2) (0, x))
    let D := γ * ε * GKEK.lapP (fun z => w z.2) (0, x)
    have hA : ‖A‖ ≤ Bp * Bq := by
      calc
        _ ≤ ‖x.p‖ * ‖GKEK.gradQ (fun z => w z.2) (0, x)‖ := norm_inner_le_norm _ _
        _ ≤ Bp * Bq := mul_le_mul (hpB x hx) (hqB x hx) (norm_nonneg _) hBp
    have hB : ‖B‖ ≤ (Bu + |γ| * Bp) * Bg := by
      have hsum : ‖gradient U x.q + γ • x.p‖ ≤ Bu + |γ| * Bp := by
        calc
          _ ≤ ‖gradient U x.q‖ + ‖γ • x.p‖ := norm_add_le _ _
          _ = ‖gradient U x.q‖ + |γ| * ‖x.p‖ := by simp [norm_smul]
          _ ≤ Bu + |γ| * Bp := by
            exact add_le_add (hUgB x hx)
              (mul_le_mul_of_nonneg_left (hpB x hx) (abs_nonneg _))
      calc
        _ ≤ ‖gradient U x.q + γ • x.p‖ *
            ‖GKEK.gradP (fun z => w z.2) (0, x)‖ := norm_inner_le_norm _ _
        _ ≤ (Bu + |γ| * Bp) * Bg :=
          mul_le_mul hsum (hgB x hx) (norm_nonneg _) (by positivity)
    have hD : ‖D‖ ≤ |γ * ε| * Blap := by
      dsimp [D]
      calc
        _ = |γ * ε| * ‖GKEK.lapP (fun z => w z.2) (0, x)‖ := by simp
        _ ≤ |γ * ε| * Blap := mul_le_mul_of_nonneg_left (hlapB x hx) (abs_nonneg _)
    change ‖A - B + D‖ ≤ C
    calc
      _ ≤ ‖A - B‖ + ‖D‖ := norm_add_le _ _
      _ ≤ (‖A‖ + ‖B‖) + ‖D‖ := by
        calc
          ‖A - B‖ + ‖D‖ = ‖D‖ + ‖A - B‖ := by ring
          _ ≤ ‖D‖ + (‖A‖ + ‖B‖) := add_le_add_right (norm_sub_le _ _) _
          _ = (‖A‖ + ‖B‖) + ‖D‖ := by ring
      _ ≤ C := by
        dsimp [C]
        have hA' : |A| ≤ Bp * Bq := by simpa using hA
        have hB' : |B| ≤ (Bu + |γ| * Bp) * Bg := by simpa using hB
        have hD' : |D| ≤ |γ * ε| * Blap := by simpa using hD
        simpa [Real.norm_eq_abs] using (add_le_add (add_le_add hA' hB') hD')
  exact IntegrableOn.of_bound hK.measure_lt_top hgenMeas.aestronglyMeasurable C
    ((ae_restrict_iff' hK.measurableSet).2
      (Filter.Eventually.of_forall fun x hx => hbound x hx))

private theorem ksleIntegrableVolumeOfLocallyIntegrableMulCompact {d : ℕ}
    {f g : GKEK.Phase d → ℝ} (hf : LocallyIntegrableOn f Set.univ volume)
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    Integrable (fun x => g x * f x) volume := by
  let K := tsupport g
  have hK : IsCompact K := hgc.isCompact
  have hfK : IntegrableOn f K volume :=
    hf.integrableOn_compact_subset (subset_univ _) hK
  have hprod : IntegrableOn (fun x => g x * f x) K volume :=
    hfK.continuousOn_mul hg.continuousOn hK
  have hsupp : Function.support (fun x => g x * f x) ⊆ K := by
    intro x hx
    exact subset_tsupport g (Function.mem_support.mpr fun hzero => by
      apply (Function.mem_support.mp hx)
      simp [hzero])
  exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hprod

/-- Local smooth energy identity and its weak momentum-divergence extension.

Equation (ca:eq:kinetic-smooth-local-energy). -/
theorem kineticSmoothLocalEnergy {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (w : GKEK.Phase d → ℝ) (hw : ContDiff ℝ ∞ w)
    (χ : GKEK.Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ) :
    (γ * ε * ∫ x, χ x * ‖GKEK.gradP (fun z => w z.2) (0, x)‖ ^ 2
        ∂GKEK.gibbs U ε =
      ∫ x, χ x * w x * (-GKEK.generator U γ ε (fun z => w z.2) (0, x))
          ∂GKEK.gibbs U ε +
        (1 / 2) * ∫ x, w x ^ 2 *
          GKEK.adjOp U γ ε (fun z => χ z.2) (0, x) ∂GKEK.gibbs U ε) ∧
    (∀ r : GKEK.Phase d → ℝ, LocallyIntegrableOn r Set.univ volume →
      ∀ F : GKEK.Phase d → GKEK.Pos d,
        (∀ K, IsCompact K → MemLp F (2 : ℝ≥0∞) (volume.restrict K)) →
        (∀ ψ, GKEK.IsPhaseTest ψ →
          ∫ x, ψ x * (-GKEK.generator U γ ε (fun z => w z.2) (0, x) - r x)
              ∂volume =
            -∫ x, inner ℝ (F x) (GKEK.gradP (fun z => ψ z.2) (0, x)) ∂volume) →
        γ * ε * ∫ x, χ x * ‖GKEK.gradP (fun z => w z.2) (0, x)‖ ^ 2
            ∂GKEK.gibbs U ε =
          ∫ x, χ x * w x * r x ∂GKEK.gibbs U ε -
            ∫ x, inner ℝ (F x)
              (GKEK.gradP
                (fun z => χ z.2 * w z.2 * GKEK.gibbsDensity U ε z.2) (0, x))
              ∂volume +
            (1 / 2) * ∫ x, w x ^ 2 *
              GKEK.adjOp U γ ε (fun z => χ z.2) (0, x) ∂GKEK.gibbs U ε) := by
  have _hd := hd
  have hcutK : IsCompact (tsupport χ) := hχ.2.isCompact
  obtain ⟨η, hηsmooth, _hηrange, hηone, hηcompact, _hηsupport⟩ :=
    hcutK.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ (subset_univ _)
  let b : GKEK.Phase d → ℝ := fun x => η x * w x ^ 2
  have hb : GKEK.IsPhaseTest b := by
    constructor
    · exact hηsmooth.mul (hw.pow 2)
    · exact hηcompact.mul_right
  let μ := GKEK.gibbs U ε
  let gen (f : GKEK.Phase d → ℝ) (x : GKEK.Phase d) :=
    GKEK.generator U γ ε (fun z => f z.2) (0, x)
  let H (f : GKEK.Phase d → ℝ) (x : GKEK.Phase d) :=
    GKEK.Internal.Cauchy.hamiltonianTransport U (fun z => f z.2) (0, x)
  let M (f : GKEK.Phase d → ℝ) := ksleMomentumOperator γ ε f
  have hdecomp (f : GKEK.Phase d → ℝ) (x : GKEK.Phase d) :
      gen f x = H f x + M f x := by
    simp only [gen, GKEK.generator, H, M, ksleMomentumOperator,
      GKEK.Internal.Cauchy.hamiltonianTransport]
    rw [inner_add_left, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]
    ring
  have hHχb : Integrable (fun x => χ x * H b x) μ := by
    simpa [H, μ] using
      ksleHamiltonianTransportPairingIntegrable U ε hUlip χ b hχ hb
  have hMχb : Integrable (fun x => χ x * M b x) μ := by
    simpa [M, μ] using ksleMomentumPairingIntegrable U γ ε hUlip χ b hχ hb
  have hgenbInt : Integrable (fun x => χ x * gen b x) μ := by
    apply (integrable_congr ?_).2 (hHχb.add hMχb)
    filter_upwards with x
    rw [hdecomp]
    change χ x * (H b x + M b x) = χ x * H b x + χ x * M b x
    ring
  have htestAdj := ksleGeneratorAdjointOnTests U γ ε hγ hε hUlip χ b hχ hb
  have hlocal (x : GKEK.Phase d) (hx : x ∈ tsupport χ) :
      b =ᶠ[𝓝 x] fun y => w y ^ 2 := by
    filter_upwards [hηone x hx] with y hy
    simp [b, hy]
  have hleftEq : (fun x => χ x * gen b x) =ᵐ[μ]
      (fun x => χ x * gen (fun y => w y ^ 2) x) := by
    filter_upwards with x
    by_cases hx : x ∈ tsupport χ
    · change χ x * GKEK.generator U γ ε (fun z => b z.2) (0, x) = _
      rw [generator_congr_of_eventuallyEq U γ ε (hlocal x hx)]
    · have hχ0 : χ x = 0 := kslePhaseEqZeroOfNotMemTsupport hx
      simp [hχ0]
  have hrightEq : (fun x => b x *
      GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)) =ᵐ[μ]
      (fun x => w x ^ 2 * GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)) := by
    filter_upwards with x
    by_cases hx : x ∈ tsupport χ
    · have hηx : η x = 1 := (hηone x hx).self_of_nhds
      simp [b, hηx]
    · have hAdj0 := adjOp_eq_zero_of_not_mem_tsupport U γ ε hx
      simp [hAdj0]
  have hlocalAdj :
      ∫ x, χ x * gen (fun y => w y ^ 2) x ∂μ =
        ∫ x, w x ^ 2 * GKEK.adjOp U γ ε (fun z => χ z.2) (0, x) ∂μ := by
    calc
      _ = ∫ x, χ x * gen b x ∂μ := integral_congr_ae hleftEq.symm
      _ = ∫ x, b x * GKEK.adjOp U γ ε (fun z => χ z.2) (0, x) ∂μ := htestAdj
      _ = _ := integral_congr_ae hrightEq
  have hgradPw : Continuous (fun x : GKEK.Phase d =>
      GKEK.gradP (fun z => w z.2) (0, x)) := ksleGradPContinuous w hw
  have henergyCont : Continuous (fun x : GKEK.Phase d =>
      χ x * ‖GKEK.gradP (fun z => w z.2) (0, x)‖ ^ 2) :=
    hχ.1.continuous.mul ((continuous_norm.comp hgradPw).pow 2)
  have henergyCompact : HasCompactSupport
      (fun x : GKEK.Phase d =>
        χ x * ‖GKEK.gradP (fun z => w z.2) (0, x)‖ ^ 2) := hχ.2.mul_right
  have henergyInt : Integrable
      (fun x : GKEK.Phase d =>
        χ x * ‖GKEK.gradP (fun z => w z.2) (0, x)‖ ^ 2) μ :=
    ksleIntegrableGibbsContinuousCompact U ε hUlip henergyCont henergyCompact
  have hgenSqInt : Integrable (fun x => χ x * gen (fun y => w y ^ 2) x) μ := by
    exact (integrable_congr hleftEq).mp hgenbInt
  let I := ∫ x, χ x * w x * gen w x ∂μ
  let E := ∫ x, χ x * ‖GKEK.gradP (fun z => w z.2) (0, x)‖ ^ 2 ∂μ
  let A := ∫ x, w x ^ 2 * GKEK.adjOp U γ ε (fun z => χ z.2) (0, x) ∂μ
  have henergyScaled : Integrable (fun x =>
      (2 * γ * ε) * (χ x * ‖GKEK.gradP (fun z => w z.2) (0, x)‖ ^ 2)) μ :=
    henergyInt.const_mul (2 * γ * ε)
  have hscaleEq : (fun x => χ x * gen (fun y => w y ^ 2) x -
      (2 * γ * ε) * (χ x * ‖GKEK.gradP (fun z => w z.2) (0, x)‖ ^ 2)) =ᵐ[μ]
      (fun x => 2 * (χ x * w x * gen w x)) := by
    filter_upwards with x
    rw [show gen (fun y => w y ^ 2) x =
      GKEK.generator U γ ε (fun z => w z.2 ^ 2) (0, x) by rfl]
    rw [ksleGeneratorSquare U γ ε w hw x]
    ring
  have hscaledInt : Integrable (fun x => 2 * (χ x * w x * gen w x)) μ := by
    exact (integrable_congr hscaleEq).mp (hgenSqInt.sub henergyScaled)
  have hgenWInt : Integrable (fun x => χ x * w x * gen w x) μ := by
    have hhalf : Integrable (fun x => (1 / 2 : ℝ) * (2 * (χ x * w x * gen w x))) μ :=
      hscaledInt.const_mul (1 / 2)
    apply (integrable_congr ?_).mp hhalf
    filter_upwards with x
    ring
  have hExpand :
      ∫ x, χ x * gen (fun y => w y ^ 2) x ∂μ = 2 * I + (2 * γ * ε) * E := by
    calc
      _ = ∫ x, (2 * (χ x * w x * gen w x) +
          (2 * γ * ε) * (χ x * ‖GKEK.gradP (fun z => w z.2) (0, x)‖ ^ 2)) ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        rw [show gen (fun y => w y ^ 2) x =
          GKEK.generator U γ ε (fun z => w z.2 ^ 2) (0, x) by rfl]
        rw [ksleGeneratorSquare U γ ε w hw x]
        ring
      _ = (∫ x, 2 * (χ x * w x * gen w x) ∂μ) +
          ∫ x, (2 * γ * ε) *
            (χ x * ‖GKEK.gradP (fun z => w z.2) (0, x)‖ ^ 2) ∂μ :=
        integral_add (hgenWInt.const_mul 2) henergyScaled
      _ = 2 * I + (2 * γ * ε) * E := by simp [I, E, integral_const_mul]
  have hRelation : 2 * I + (2 * γ * ε) * E = A := by
    calc
      _ = ∫ x, χ x * gen (fun y => w y ^ 2) x ∂μ := hExpand.symm
      _ = A := hlocalAdj
  have hnegative :
      ∫ x, χ x * w x * (-gen w x) ∂μ = -I := by
    calc
      _ = ∫ x, -(χ x * w x * gen w x) ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        ring
      _ = -I := by simp [I, integral_neg]
  have hfirst : γ * ε * E = -I + (1 / 2) * A := by
    nlinarith [hRelation]
  have hsmooth :
      γ * ε * ∫ x, χ x * ‖GKEK.gradP (fun z => w z.2) (0, x)‖ ^ 2 ∂μ =
        ∫ x, χ x * w x * (-GKEK.generator U γ ε (fun z => w z.2) (0, x)) ∂μ +
          (1 / 2) * ∫ x, w x ^ 2 *
            GKEK.adjOp U γ ε (fun z => χ z.2) (0, x) ∂μ := by
    calc
      _ = γ * ε * E := by simp [E, μ]
      _ = -I + (1 / 2) * A := hfirst
      _ = _ := by rw [← hnegative]
  constructor
  · exact hsmooth
  · intro r hr F hF hweak
    have hGenLoc := ksleGeneratorLocallyIntegrable U γ ε hUlip w hw
    let h : GKEK.Phase d → ℝ := fun x => -gen w x - r x
    have hLoc : LocallyIntegrableOn h Set.univ volume := by
      change LocallyIntegrableOn
        (fun x => -(GKEK.generator U γ ε (fun z => w z.2) (0, x)) - r x)
        Set.univ volume
      exact hGenLoc.neg.sub hr
    let g : GKEK.Phase d → ℝ := fun x => χ x * w x * GKEK.gibbsDensity U ε x
    have hgCont : Continuous g := by
      exact hχ.1.continuous.mul hw.continuous |>.mul
        (ksleGibbsDensityContinuous U ε hUlip)
    have hgCompact : HasCompactSupport g := by
      exact hχ.2.mul_right.mul_right
    have hsourceVolInt : Integrable (fun x => g x * h x) volume :=
      ksleIntegrableVolumeOfLocallyIntegrableMulCompact hLoc hgCont hgCompact
    have hgenVolInt : Integrable (fun x => g x * (-gen w x)) volume :=
      ksleIntegrableVolumeOfLocallyIntegrableMulCompact hGenLoc.neg hgCont hgCompact
    have hrVolInt : Integrable (fun x => g x * r x) volume :=
      ksleIntegrableVolumeOfLocallyIntegrableMulCompact hr hgCont hgCompact
    have hsourceWeak :=
      GKEK.Internal.Capacity.weakMomentumDivergenceGibbsWeightedTest
        U hUlip ε hε h hLoc F hF hweak w hw χ hχ
    have hsourceIdentity :
        ∫ x, g x * h x ∂volume =
          -∫ x, inner ℝ (F x)
            (GKEK.gradP (fun z => χ z.2 * w z.2 *
              GKEK.gibbsDensity U ε z.2) (0, x)) ∂volume := by
      simpa [g] using hsourceWeak
    let fL : GKEK.Phase d → ℝ := fun x => χ x * w x * (-gen w x)
    let fR : GKEK.Phase d → ℝ := fun x => χ x * w x * r x
    have hvolSplit :
        ∫ x, g x * h x ∂volume =
          (∫ x, g x * (-gen w x) ∂volume) -
            ∫ x, g x * r x ∂volume := by
      calc
        _ = ∫ x, (g x * (-gen w x) - g x * r x) ∂volume := by
          apply integral_congr_ae
          filter_upwards with x
          simp [h]
          ring
        _ = _ := integral_sub hgenVolInt hrVolInt
    have hweightedRelation :
        ∫ x, g x * (-gen w x) ∂volume =
          (∫ x, g x * r x ∂volume) -
            ∫ x, inner ℝ (F x)
              (GKEK.gradP (fun z => χ z.2 * w z.2 *
                GKEK.gibbsDensity U ε z.2) (0, x)) ∂volume := by
      rw [hsourceIdentity] at hvolSplit
      linarith
    have hρmeas : Measurable (fun x : GKEK.Phase d =>
        ENNReal.ofReal (GKEK.gibbsDensity U ε x)) :=
      (ksleGibbsDensityContinuous U ε hUlip).measurable.ennreal_ofReal
    have hρtop : ∀ᵐ x ∂volume,
        ENNReal.ofReal (GKEK.gibbsDensity U ε x) < (⊤ : ℝ≥0∞) := by
      filter_upwards with x
      exact ENNReal.ofReal_lt_top
    have hIntChange (f : GKEK.Phase d → ℝ) :
        ∫ x, f x ∂μ = ∫ x, GKEK.gibbsDensity U ε x * f x ∂volume := by
      change ∫ x, f x ∂(volume.withDensity fun x =>
        ENNReal.ofReal (GKEK.gibbsDensity U ε x)) = _
      rw [integral_withDensity_eq_integral_toReal_smul hρmeas hρtop f]
      apply integral_congr_ae
      filter_upwards with x
      change (ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))).toReal * f x =
        Real.exp (-GKEK.ham U x / ε) * f x
      rw [ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))]
    have hLChange :
        ∫ x, fL x ∂μ = ∫ x, g x * (-gen w x) ∂volume := by
      calc
        _ = ∫ x, GKEK.gibbsDensity U ε x * fL x ∂volume := hIntChange fL
        _ = _ := by
          apply integral_congr_ae
          filter_upwards with x
          simp [g, fL]
          ring
    have hRChange :
        ∫ x, fR x ∂μ = ∫ x, g x * r x ∂volume := by
      calc
        _ = ∫ x, GKEK.gibbsDensity U ε x * fR x ∂volume := hIntChange fR
        _ = _ := by
          apply integral_congr_ae
          filter_upwards with x
          simp [g, fR]
          ring
    have hLSource :
        ∫ x, fL x ∂μ =
          (∫ x, fR x ∂μ) -
            ∫ x, inner ℝ (F x)
              (GKEK.gradP (fun z => χ z.2 * w z.2 *
                GKEK.gibbsDensity U ε z.2) (0, x)) ∂volume := by
      rw [hLChange, hRChange]
      exact hweightedRelation
    have hfinal :
        γ * ε * ∫ x, χ x * ‖GKEK.gradP (fun z => w z.2) (0, x)‖ ^ 2 ∂μ =
          (∫ x, fR x ∂μ) -
            ∫ x, inner ℝ (F x)
              (GKEK.gradP (fun z => χ z.2 * w z.2 *
                GKEK.gibbsDensity U ε z.2) (0, x)) ∂volume +
            (1 / 2) * ∫ x, w x ^ 2 *
              GKEK.adjOp U γ ε (fun z => χ z.2) (0, x) ∂μ := by
      calc
        _ = ∫ x, fL x ∂μ +
            (1 / 2) * ∫ x, w x ^ 2 *
              GKEK.adjOp U γ ε (fun z => χ z.2) (0, x) ∂μ := hsmooth
        _ = _ := by rw [hLSource]
    simpa [fR, μ] using hfinal

end GKEK.Internal.Capacity

end
