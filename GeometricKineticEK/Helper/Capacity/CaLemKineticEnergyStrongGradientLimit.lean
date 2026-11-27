/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Capacity.CaEqKineticSmoothLocalEnergy
public import GeometricKineticEK.Helper.Capacity.CaLemKineticEnergyMollifiedMeasureEquation
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError
public import GeometricKineticEK.Helper.Std.StdApproximateIdentity
public import GeometricKineticEK.Helper.Capacity.CaLemKineticEnergyStrongGradientLimit.JordanConvolutionL1
public import GeometricKineticEK.Helper.Capacity.CaLemKineticEnergyStrongGradientLimit.CutoffGradientBound
public import GeometricKineticEK.Helper.Capacity.CaLemKineticEnergyStrongGradientLimit.MollifiedEnergyAwayFromZero
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Local energy and strong gradient convergence for kinetic mollifications
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open Metric
open scoped ContDiff Convolution ENNReal

namespace GKEK.Internal.Capacity

private theorem kineticEnergyStrongGradientLimit_gradP_eq_momentumProjection {d : ℕ}
    (f : GKEK.Phase d → ℝ) (hf : ContDiff ℝ 1 f) (x : GKEK.Phase d) :
    GKEK.gradP (fun z => f z.2) (0, x) = GKEK.Phase.p (gradient f x) := by
  ext i
  have hsplit := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
    f hf x 0 (EuclideanSpace.single i 1)
  have hfd : fderiv ℝ f x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) =
      inner ℝ (EuclideanSpace.single i 1)
        (GKEK.gradP (fun z => f z.2) (0, x)) := by
    simpa using hsplit
  calc
    (GKEK.gradP (fun z => f z.2) (0, x)) i =
        inner ℝ (EuclideanSpace.single i 1)
          (GKEK.gradP (fun z => f z.2) (0, x)) := by
            rw [EuclideanSpace.inner_single_left]
            simp
    _ = fderiv ℝ f x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := hfd.symm
    _ = inner ℝ (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) (gradient f x) := by
          rw [real_inner_comm]
          exact inner_gradient_left.symm
    _ = inner ℝ (EuclideanSpace.single i 1) (GKEK.Phase.p (gradient f x)) := by
          change inner ℝ (WithLp.toLp 2 (0, EuclideanSpace.single i 1))
            (gradient f x) = _
          rw [WithLp.prod_inner_apply]
          simp [GKEK.Phase.p]
    _ = (GKEK.Phase.p (gradient f x)) i := by
          rw [EuclideanSpace.inner_single_left]
          simp

/-- Smoothness of each spatial mollification in the strong-gradient-limit argument (the strong
gradient limit step in the proof of Lemma (ca:lem:kinetic-energy)). -/
theorem kineticEnergyStrongGradientLimit_mollifySmooth {d : ℕ}
    (φ₀ : GKEK.Phase d → ℝ) (hφ₀ : GKEK.Internal.Cauchy.IsPhaseMollifier φ₀)
    (u : GKEK.Phase d → ℝ) (hu : Continuous u)
    (δ : {δ : ℝ // 0 < δ}) :
    ContDiff ℝ ∞ (GKEK.Internal.Cauchy.phaseMollify φ₀ δ u) := by
  have huLoc : LocallyIntegrable u volume := hu.locallyIntegrable
  have hkernel := GKEK.Internal.Cauchy.phaseMollifier_isPhaseTest_and_support φ₀ hφ₀ δ
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hconv : GKEK.Internal.Cauchy.phaseMollify φ₀ δ u =
      u ⋆[L, volume] GKEK.Internal.Cauchy.phaseMollifier φ₀ δ := by
    funext x
    rfl
  rw [hconv]
  exact hkernel.1.2.contDiff_convolution_right L huLoc hkernel.1.1

/-- A fixed mollified momentum gradient is locally square-integrable (the strong gradient limit step
in the proof of Lemma (ca:lem:kinetic-energy)). -/
theorem kineticEnergyStrongGradientLimit_mollifiedGradientLocallyMemLp {d : ℕ}
    (φ₀ : GKEK.Phase d → ℝ) (hφ₀ : GKEK.Internal.Cauchy.IsPhaseMollifier φ₀)
    (u : GKEK.Phase d → ℝ) (hu : Continuous u)
    (δ : {δ : ℝ // 0 < δ})
    (Gδ : GKEK.Phase d → GKEK.Pos d)
    (hGδ : ∀ x, Gδ x = GKEK.gradP
      (fun z => GKEK.Internal.Cauchy.phaseMollify φ₀ δ u z.2) (0, x)) :
    ∀ K, IsCompact K → MemLp Gδ (2 : ℝ≥0∞) (volume.restrict K) := by
  intro K hK
  let f : GKEK.Phase d → ℝ := GKEK.Internal.Cauchy.phaseMollify φ₀ δ u
  have hf : ContDiff ℝ 1 f := by
    exact (kineticEnergyStrongGradientLimit_mollifySmooth φ₀ hφ₀ u hu δ).of_le
      (by norm_num)
  have hgradient : Continuous (gradient f) := by
    change Continuous ((InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm ∘ fderiv ℝ f)
    exact (InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm.continuous.comp
      (hf.continuous_fderiv (by norm_num))
  have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous ((Prod.snd : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d) ∘
      WithLp.ofLp)
    exact continuous_snd.comp
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hgrad : Continuous Gδ := by
    have heq : (fun x : GKEK.Phase d =>
        GKEK.gradP (fun z => f z.2) (0, x)) =
        fun x => GKEK.Phase.p (gradient f x) := by
      funext x
      exact kineticEnergyStrongGradientLimit_gradP_eq_momentumProjection f hf x
    rw [show Gδ = (fun x => GKEK.gradP (fun z => f z.2) (0, x)) by
      funext x
      exact (hGδ x).trans (by rfl)]
    rw [heq]
    exact hp.comp hgradient
  obtain ⟨B, hB⟩ := hK.bddAbove_image (f := fun x => ‖Gδ x‖)
    hgrad.continuousOn.norm
  let instCaLemKineticEnergyStrongGradientLimitCompactFinite :
      IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  have hbound : ∀ᵐ x ∂(volume.restrict K), ‖Gδ x‖ ≤ B := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hB ⟨x, hx, rfl⟩
  exact MemLp.of_bound (hgrad.aestronglyMeasurable.restrict) B hbound

private theorem kineticEnergyStrongGradientLimit_mollifiedGeneratorPairingIntegrable
    {d : ℕ} (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (w : GKEK.Phase d → ℝ) (hw : ContDiff ℝ ∞ w)
    (ψ : GKEK.Phase d → ℝ) (hψ : GKEK.IsPhaseTest ψ) :
    Integrable (fun x => ψ x *
      GKEK.generator U γ ε (fun z => w z.2) (0, x)) volume := by
  let K : Set (GKEK.Phase d) := tsupport ψ
  have hK : IsCompact K := by simpa [K] using hψ.2.isCompact
  obtain ⟨η, hηsmooth, _hηrange, hηone, hηcompact, _hηsupport⟩ :=
    hK.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ (subset_univ K)
  let g : GKEK.Phase d → ℝ := fun x => η x * w x
  have hg : GKEK.IsPhaseTest g := by
    constructor
    · exact hηsmooth.mul hw
    · exact hηcompact.mul_right
  have hpair := GKEK.Internal.Cauchy.kineticCauchySmoothLebesguePairing
    U γ ε hγ hε hUlip g ψ hg hψ .forward
  have hG : ContDiff ℝ 2 g := (hηsmooth.mul hw).of_le (by norm_num)
  have hGg : ∀ x ∈ tsupport ψ, g =ᶠ[𝓝 x] w := by
    intro x hx
    filter_upwards [hηone x hx] with y hy
    simp [g, hy]
  have htransfer :=
    GKEK.Internal.Cauchy.phaseOperator_integral_mul_congr_of_eventuallyEq
      U U hUlip γ ε hγ hε .forward w g ψ hG
      (hψ.1.continuous.memLp_of_hasCompactSupport hψ.2)
      hGg (by intro x hx; rfl) hpair.1
  exact htransfer.1

/-- Converts the mollified ordinary adjoint equation into the local weak equation used by the smooth
local energy identity (the strong gradient limit step in the proof of Lemma
(ca:lem:kinetic-energy)). -/
theorem kineticEnergyStrongGradientLimit_smoothWeakEquation
    {d : ℕ} (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (w : GKEK.Phase d → ℝ) (hw : ContDiff ℝ ∞ w)
    (r : GKEK.Phase d → ℝ)
    (hr : LocallyIntegrableOn r Set.univ volume)
    (F : GKEK.Phase d → GKEK.Pos d)
    (hFloc : ∀ K, IsCompact K → MemLp F 2 (volume.restrict K))
    (hforce : ∀ ψ, GKEK.IsPhaseTest ψ →
      ∫ x, w x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε ψ x) ∂volume =
        ∫ x, r x * ψ x ∂volume -
          ∫ x, inner ℝ (F x) (GKEK.gradP (fun z => ψ z.2) (0, x)) ∂volume) :
    ∀ ψ, GKEK.IsPhaseTest ψ →
      ∫ x, ψ x * (-GKEK.generator U γ ε (fun z => w z.2) (0, x) - r x) ∂volume =
        -∫ x, inner ℝ (F x) (GKEK.gradP (fun z => ψ z.2) (0, x)) ∂volume := by
  intro ψ hψ
  let K : Set (GKEK.Phase d) := tsupport ψ
  have hK : IsCompact K := by simpa [K] using hψ.2.isCompact
  have hgradEq (x : GKEK.Phase d) :
      GKEK.gradP (fun z => ψ z.2) (0, x) = GKEK.Phase.p (gradient ψ x) :=
    kineticEnergyStrongGradientLimit_gradP_eq_momentumProjection ψ
      (hψ.1.of_le (by norm_num)) x
  have hgradient : Continuous (gradient ψ) := by
    change Continuous ((InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm ∘
      fderiv ℝ ψ)
    exact (InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm.continuous.comp
      (hψ.1.continuous_fderiv (by norm_num))
  have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous ((Prod.snd : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d) ∘
      WithLp.ofLp)
    exact continuous_snd.comp
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hgradCont : Continuous (fun x => GKEK.gradP (fun z => ψ z.2) (0, x)) := by
    have heq : (fun x : GKEK.Phase d =>
        GKEK.gradP (fun z => ψ z.2) (0, x)) =
        fun x => GKEK.Phase.p (gradient ψ x) := by
      funext x
      exact hgradEq x
    rw [heq]
    exact hp.comp hgradient
  have hgradSupport : Function.support
      (fun x => GKEK.gradP (fun z => ψ z.2) (0, x)) ⊆ K := by
    intro x hx
    by_contra hxK
    apply hx
    have hxderiv : x ∉ tsupport (fderiv ℝ ψ) := by
      intro h
      exact hxK ((tsupport_fderiv_subset ℝ) h)
    have hderivZero : fderiv ℝ ψ x = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hxderiv).self_of_nhds
    have hgradientZero : gradient ψ x = 0 := by
      change (InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm
        (fderiv ℝ ψ x) = 0
      rw [hderivZero]
      simp
    change GKEK.gradP (fun z => ψ z.2) (0, x) = 0
    rw [hgradEq x, hgradientZero]
    rfl
  have hgradCompact : HasCompactSupport
      (fun x => GKEK.gradP (fun z => ψ z.2) (0, x)) :=
    HasCompactSupport.of_support_subset_isCompact hK hgradSupport
  have hgradMemVolume : MemLp
      (fun x => GKEK.gradP (fun z => ψ z.2) (0, x)) 2 volume :=
    hgradCont.memLp_of_hasCompactSupport hgradCompact
  have hgradMem : MemLp
      (fun x => GKEK.gradP (fun z => ψ z.2) (0, x)) 2 (volume.restrict K) :=
    hgradMemVolume.mono_measure Measure.restrict_le_self
  have hFMem := hFloc K hK
  have hforcePairOn : Integrable
      (fun x => inner ℝ (F x) (GKEK.gradP (fun z => ψ z.2) (0, x)))
      (volume.restrict K) :=
    (MeasureTheory.L2.integrable_inner (hFMem.toLp F)
      (hgradMem.toLp (fun x => GKEK.gradP (fun z => ψ z.2) (0, x)))).congr (by
        filter_upwards [hFMem.coeFn_toLp, hgradMem.coeFn_toLp] with x hFx hgradx
        exact congrArg₂ (inner ℝ) hFx hgradx)
  have hforceSupport : Function.support
      (fun x => inner ℝ (F x) (GKEK.gradP (fun z => ψ z.2) (0, x))) ⊆ K := by
    intro x hx
    by_contra hxK
    have hzero : GKEK.gradP (fun z => ψ z.2) (0, x) = 0 := by
      by_contra hne
      exact hxK (hgradSupport (Function.mem_support.mpr hne))
    exact hx (by simp [hzero])
  have hforceInt : Integrable
      (fun x => inner ℝ (F x) (GKEK.gradP (fun z => ψ z.2) (0, x))) volume :=
    (integrableOn_iff_integrable_of_support_subset hforceSupport).mp hforcePairOn
  have hULoc : LocallyLipschitzOn (GKEK.projQ (Set.univ : Set (GKEK.Phase d))) U :=
    hUlip.locallyLipschitzOn
  have hpair := GKEK.Internal.Cauchy.phaseLebesgueAdjoint_pairing_of_contDiffOn
    U γ ε hγ hε .forward Set.univ isOpen_univ hULoc w hw.contDiffOn ψ hψ
    (by intro x hx; exact Set.mem_univ _)
  have hOrd :
      ∫ x, w x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε ψ x) ∂volume =
        -(∫ x, ψ x *
          GKEK.generator U γ ε (fun z => w z.2) (0, x) ∂volume) := by
    simpa [GKEK.OrdinaryPhaseTestPairing] using hpair
  have hGenInt := kineticEnergyStrongGradientLimit_mollifiedGeneratorPairingIntegrable
    U hUlip γ ε hγ hε w hw ψ hψ
  let K : Set (GKEK.Phase d) := tsupport ψ
  have hK : IsCompact K := by simpa [K] using hψ.2.isCompact
  have hrK : IntegrableOn r K volume :=
    hr.integrableOn_compact_subset (subset_univ K) hK
  have hRprod : Integrable (fun x => ψ x * r x) volume := by
    obtain ⟨B, hB⟩ := hK.bddAbove_image (f := fun x => ‖ψ x‖)
      hψ.1.continuous.continuousOn.norm
    have hψAE : AEStronglyMeasurable ψ (volume.restrict K) :=
      hψ.1.continuous.aestronglyMeasurable.restrict
    have hψBound : ∀ᵐ x ∂(volume.restrict K), ‖ψ x‖ ≤ B := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact hB ⟨x, hx, rfl⟩
    have hprodOn : Integrable (fun x => ψ x * r x) (volume.restrict K) :=
      hrK.bdd_mul hψAE hψBound
    have hsupp : Function.support (fun x => ψ x * r x) ⊆ K := by
      intro x hx
      have hψx : ψ x ≠ 0 := by
        intro hzero
        apply hx
        simp [hzero]
      exact subset_tsupport ψ (Function.mem_support.mpr hψx)
    exact
      (integrableOn_iff_integrable_of_support_subset hsupp).mp hprodOn
  have hCalc :
      ∫ x, ψ x * (-GKEK.generator U γ ε (fun z => w z.2) (0, x) - r x) ∂volume =
        -(∫ x, ψ x * GKEK.generator U γ ε (fun z => w z.2) (0, x) ∂volume) -
          ∫ x, ψ x * r x ∂volume := by
    calc
      _ = ∫ x, (-(ψ x *
          GKEK.generator U γ ε (fun z => w z.2) (0, x)) - ψ x * r x) ∂volume := by
        apply integral_congr_ae
        filter_upwards with x
        ring
      _ = (∫ x, -(ψ x *
          GKEK.generator U γ ε (fun z => w z.2) (0, x)) ∂volume) -
          ∫ x, ψ x * r x ∂volume := integral_sub hGenInt.neg hRprod
      _ = _ := by rw [integral_neg]
  have hsource := hforce ψ hψ
  have hRswap : ∫ x, r x * ψ x ∂volume = ∫ x, ψ x * r x ∂volume := by
    apply integral_congr_ae
    filter_upwards with x
    ring
  rw [hCalc]
  rw [hOrd, hRswap] at hsource
  linarith

private def kineticEnergyStrongGradientLimit_phasePDirection {d : ℕ}
    (i : Fin d) : GKEK.Phase d :=
  GKEK.Phase.mk 0 (EuclideanSpace.single i 1)

private theorem kineticEnergyStrongGradientLimit_phaseMomentumPartialEqLineDeriv
    {d : ℕ} (ψ : GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (i : Fin d) (x : GKEK.Phase d) :
    GKEK.phaseMomentumPartial ψ i x =
      lineDeriv ℝ ψ x (kineticEnergyStrongGradientLimit_phasePDirection i) := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  let pslice : GKEK.Pos d → ℝ := fun p => ψ (GKEK.Phase.mk x.q p)
  have hpslice : ContDiff ℝ ∞ pslice := by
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
    have hAcont : Continuous (A : GKEK.Pos d → GKEK.Phase d) :=
      A.continuous_of_finiteDimensional
    let Ac : GKEK.Pos d →ᴬ[ℝ] GKEK.Phase d := ⟨A, hAcont⟩
    have hAdiff : ContDiff ℝ ∞ (A : GKEK.Pos d → GKEK.Phase d) := Ac.contDiff
    simpa [Function.comp_def, A, f, pslice] using hψ.comp hAdiff
  have hpsliceAt : DifferentiableAt ℝ pslice x.p :=
    (hpslice.differentiable (by norm_num)).differentiableAt
  have hψAt : DifferentiableAt ℝ ψ x :=
    (hψ.differentiable (by norm_num)).differentiableAt
  have hcoord : HasDerivAt (fun t : ℝ => pslice (x.p + t • e))
      (fderiv ℝ pslice x.p e) 0 := by
    have hline : HasDerivAt (fun t : ℝ => x.p + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.p
    have hpsliceF : HasFDerivAt pslice (fderiv ℝ pslice x.p)
        (x.p + (0 : ℝ) • e) := by simpa using hpsliceAt.hasFDerivAt
    simpa [Function.comp_def] using hpsliceF.comp_hasDerivAt 0 hline
  have hphaseLine : HasDerivAt
      (fun t : ℝ => ψ (x + t • kineticEnergyStrongGradientLimit_phasePDirection i))
      (fderiv ℝ ψ x (kineticEnergyStrongGradientLimit_phasePDirection i)) 0 :=
    hψAt.hasFDerivAt.hasLineDerivAt _
  have hphaseCoord (t : ℝ) :
      GKEK.Phase.mk x.q (x.p + t • e) =
        x + t • kineticEnergyStrongGradientLimit_phasePDirection i := by
    apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
    apply Prod.ext <;>
      simp [kineticEnergyStrongGradientLimit_phasePDirection,
        GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
        WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hfun : (fun t : ℝ => pslice (x.p + t • e)) =
      (fun t => ψ (x + t • kineticEnergyStrongGradientLimit_phasePDirection i)) := by
    funext t
    exact congrArg ψ (hphaseCoord t)
  rw [GKEK.phaseMomentumPartial]
  change fderiv ℝ pslice x.p e =
    lineDeriv ℝ ψ x (kineticEnergyStrongGradientLimit_phasePDirection i)
  rw [lineDeriv, ← hfun]
  exact hcoord.deriv.symm

private theorem kineticEnergyStrongGradientLimit_phaseMomentumPartialIsTest
    {d : ℕ} (ψ : GKEK.Phase d → ℝ) (hψ : GKEK.IsPhaseTest ψ) (i : Fin d) :
    GKEK.IsPhaseTest (GKEK.phaseMomentumPartial ψ i) := by
  let v := kineticEnergyStrongGradientLimit_phasePDirection i
  let f : GKEK.Phase d → ℝ := fun x => fderiv ℝ ψ x v
  have hf : ContDiff ℝ ∞ f := by
    have hfd : ContDiff ℝ ∞ (fderiv ℝ ψ) := hψ.1.fderiv_right (by simp)
    change ContDiff ℝ ∞ (fun x => (fderiv ℝ ψ x) v)
    exact hfd.clm_apply contDiff_const
  have hcompact : HasCompactSupport f :=
    HasCompactSupport.fderiv_apply ℝ hψ.2 v
  have heq : GKEK.phaseMomentumPartial ψ i = f := by
    funext x
    calc
      GKEK.phaseMomentumPartial ψ i x =
          lineDeriv ℝ ψ x v :=
        kineticEnergyStrongGradientLimit_phaseMomentumPartialEqLineDeriv ψ hψ.1 i x
      _ = fderiv ℝ ψ x v :=
        (hψ.1.differentiable (by norm_num)).differentiableAt.lineDeriv_eq_fderiv
      _ = f x := rfl
  exact ⟨heq ▸ hf, heq ▸ hcompact⟩

/-- A smooth function has its classical momentum gradient as a weak momentum gradient on phase space
(the strong gradient limit step in the proof of Lemma (ca:lem:kinetic-energy)). -/
theorem kineticEnergyStrongGradientLimit_smoothHasWeakMomentumGradient
    {d : ℕ} (w : GKEK.Phase d → ℝ) (hw : ContDiff ℝ ∞ w)
    (G : GKEK.Phase d → GKEK.Pos d)
    (hG : ∀ x, G x = GKEK.gradP (fun z => w z.2) (0, x)) :
    GKEK.HasWeakMomentumGradientOn Set.univ w G := by
  have hgrad : Continuous (gradient w) := by
    change Continuous ((InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm ∘ fderiv ℝ w)
    exact (InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm.continuous.comp
      (hw.continuous_fderiv (by norm_num))
  have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous ((Prod.snd : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d) ∘
      WithLp.ofLp)
    exact continuous_snd.comp
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hGcont : Continuous G := by
    have heq : G = fun x => GKEK.Phase.p (gradient w x) := by
      funext x
      rw [hG x, kineticEnergyStrongGradientLimit_gradP_eq_momentumProjection
        w (hw.of_le (by norm_num)) x]
    rw [heq]
    exact hp.comp hgrad
  have hwloc : GKEK.LocallyMemLpOn volume Set.univ w := by
    intro K hK hKuniv
    let instCaLemKineticEnergyStrongGradientLimitWFinite :
        IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    obtain ⟨B, hB⟩ := hK.bddAbove_image (f := fun x => ‖w x‖)
      hw.continuous.continuousOn.norm
    have hbound : ∀ᵐ x ∂(volume.restrict K), ‖w x‖ ≤ B := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact hB ⟨x, hx, rfl⟩
    exact MemLp.of_bound (hw.continuous.aestronglyMeasurable.restrict) B hbound
  have hGloc : GKEK.LocallyMemLpOn volume Set.univ G := by
    intro K hK hKuniv
    let instCaLemKineticEnergyStrongGradientLimitGFinite :
        IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    obtain ⟨B, hB⟩ := hK.bddAbove_image (f := fun x => ‖G x‖)
      hGcont.continuousOn.norm
    have hbound : ∀ᵐ x ∂(volume.restrict K), ‖G x‖ ≤ B := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact hB ⟨x, hx, rfl⟩
    exact MemLp.of_bound (hGcont.aestronglyMeasurable.restrict) B hbound
  refine ⟨isOpen_univ, hGcont.aestronglyMeasurable, hwloc, hGloc, ?_⟩
  intro ψ hψ hψD i
  let v := kineticEnergyStrongGradientLimit_phasePDirection i
  have hpartialTest := kineticEnergyStrongGradientLimit_phaseMomentumPartialIsTest ψ hψ i
  have hpartialEq (x : GKEK.Phase d) :
      GKEK.phaseMomentumPartial ψ i x = fderiv ℝ ψ x v := by
    calc
      _ = lineDeriv ℝ ψ x v :=
        kineticEnergyStrongGradientLimit_phaseMomentumPartialEqLineDeriv ψ hψ.1 i x
      _ = fderiv ℝ ψ x v :=
        (hψ.1.differentiable (by norm_num)).differentiableAt.lineDeriv_eq_fderiv
  have hderivWCont : Continuous (fun x => fderiv ℝ w x v) :=
    (hw.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hf'gCont : Continuous (fun x => fderiv ℝ w x v * ψ x) :=
    hderivWCont.mul hψ.1.continuous
  have hf'gCompact : HasCompactSupport (fun x => fderiv ℝ w x v * ψ x) :=
    hψ.2.mul_left
  have hf'gInt : Integrable (fun x => fderiv ℝ w x v * ψ x) volume :=
    hf'gCont.integrable_of_hasCompactSupport hf'gCompact
  have hfg'Cont : Continuous (fun x => w x * GKEK.phaseMomentumPartial ψ i x) :=
    hw.continuous.mul hpartialTest.1.continuous
  have hfg'Compact : HasCompactSupport
      (fun x => w x * GKEK.phaseMomentumPartial ψ i x) := hpartialTest.2.mul_left
  have hfg'Int : Integrable
      (fun x => w x * GKEK.phaseMomentumPartial ψ i x) volume :=
    hfg'Cont.integrable_of_hasCompactSupport hfg'Compact
  have hfg'Int' : Integrable (fun x => w x * fderiv ℝ ψ x v) volume := by
    refine hfg'Int.congr ?_
    filter_upwards [] with x
    simp only [hpartialEq x]
  have hfgCont : Continuous (fun x => w x * ψ x) := hw.continuous.mul hψ.1.continuous
  have hfgCompact : HasCompactSupport (fun x => w x * ψ x) := hψ.2.mul_left
  have hfgInt : Integrable (fun x => w x * ψ x) volume :=
    hfgCont.integrable_of_hasCompactSupport hfgCompact
  have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    hf'gInt hfg'Int' hfgInt
    (fun x hx => (hw.differentiable (by norm_num)).differentiableAt)
    (fun x hx => (hψ.1.differentiable (by norm_num)).differentiableAt)
  have hderivEq (x : GKEK.Phase d) :
      G x i = fderiv ℝ w x v := by
    rw [hG x, kineticEnergyStrongGradientLimit_gradP_eq_momentumProjection
      w (hw.of_le (by norm_num)) x]
    let e : GKEK.Pos d := EuclideanSpace.single i 1
    have hcomp :
        inner ℝ (GKEK.Phase.mk 0 e) (gradient w x) =
          inner ℝ e (GKEK.Phase.p (gradient w x)) := by
      change inner ℝ (WithLp.toLp 2 (0, e)) (gradient w x) = _
      rw [WithLp.prod_inner_apply]
      simp [GKEK.Phase.p]
    calc
      (GKEK.Phase.p (gradient w x)) i =
          inner ℝ e (GKEK.Phase.p (gradient w x)) := by
            rw [EuclideanSpace.inner_single_left]
            simp
      _ = inner ℝ (GKEK.Phase.mk 0 e) (gradient w x) := hcomp.symm
      _ = fderiv ℝ w x (GKEK.Phase.mk 0 e) := by
        rw [real_inner_comm]
        exact inner_gradient_left
      _ = fderiv ℝ w x v := by rfl
  have hIBP' :
      ∫ x, w x * GKEK.phaseMomentumPartial ψ i x ∂volume =
        -∫ x, G x i * ψ x ∂volume := by
    calc
      _ = ∫ x, w x * fderiv ℝ ψ x v ∂volume := by
        apply integral_congr_ae
        filter_upwards with x
        simp only [hpartialEq x]
      _ = -∫ x, fderiv ℝ w x v * ψ x ∂volume := hIBP
      _ = -∫ x, G x i * ψ x ∂volume := by
        congr 1
        apply integral_congr_ae
        filter_upwards with x
        simp only [hderivEq]
  simpa using hIBP'

set_option linter.style.haveILetI false in
private theorem kineticEnergyStrongGradientLimit_mollifiedGradientAsConvolution
    {d : ℕ} (φ₀ : GKEK.Phase d → ℝ)
    (hφ₀ : GKEK.Internal.Cauchy.IsPhaseMollifier φ₀)
    (u : GKEK.Phase d → ℝ) (hu : Continuous u)
    (δ : {δ : ℝ // 0 < δ}) (G : GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn Set.univ u G) :
    ∀ x i, GKEK.gradP
      (fun z => GKEK.Internal.Cauchy.phaseMollify φ₀ δ u z.2) (0, x) i =
        ∫ y, GKEK.Internal.Cauchy.phaseMollifier φ₀ δ y * G (x-y) i ∂volume := by
  intro x i
  let k : GKEK.Phase d → ℝ := GKEK.Internal.Cauchy.phaseMollifier φ₀ δ
  let ψ : GKEK.Phase d → ℝ := fun y => k (x-y)
  let v := kineticEnergyStrongGradientLimit_phasePDirection i
  have hkernel := GKEK.Internal.Cauchy.phaseMollifier_isPhaseTest_and_support φ₀ hφ₀ δ
  have hψsmooth : ContDiff ℝ ∞ ψ := by
    change ContDiff ℝ ∞ (k ∘ fun y : GKEK.Phase d => x-y)
    exact hkernel.1.1.comp (contDiff_const.sub contDiff_id)
  let e : GKEK.Phase d ≃ₜ GKEK.Phase d :=
    (Homeomorph.neg _).trans (Homeomorph.addRight x)
  have he (y : GKEK.Phase d) : e y = x-y := by
    dsimp [e]
    rw [sub_eq_add_neg]
    exact add_comm _ _
  have hψcompact : HasCompactSupport ψ := by
    have heq : ψ = k ∘ e := by
      funext y
      simp [ψ, he y]
    rw [heq]
    exact hkernel.1.2.comp_homeomorph e
  have hψ : GKEK.IsPhaseTest ψ := ⟨hψsmooth, hψcompact⟩
  have hweak := hG.2.2.2.2 ψ hψ (by intro y hy; exact Set.mem_univ _) i
  have hweak' : ∫ y, u y * GKEK.phaseMomentumPartial ψ i y ∂volume =
      -∫ y, G y i * ψ y ∂volume := by
    simpa using hweak
  have hpartial (y : GKEK.Phase d) :
      GKEK.phaseMomentumPartial ψ i y = -fderiv ℝ k (x-y) v := by
    rw [kineticEnergyStrongGradientLimit_phaseMomentumPartialEqLineDeriv ψ hψsmooth i y]
    have hdir : HasFDerivAt (fun z : GKEK.Phase d => x-z)
        (-ContinuousLinearMap.id ℝ (GKEK.Phase d)) y := by
      simpa only [id_eq] using (hasFDerivAt_id y).const_sub x
    have hkAt : HasFDerivAt k (fderiv ℝ k (x-y)) (x-y) :=
      (hkernel.1.1.differentiable (by norm_num)).differentiableAt.hasFDerivAt
    have hcomp : HasFDerivAt ψ
        ((fderiv ℝ k (x-y)).comp (-ContinuousLinearMap.id ℝ (GKEK.Phase d))) y := by
      change HasFDerivAt (k ∘ (fun z : GKEK.Phase d => x-z))
        ((fderiv ℝ k (x-y)).comp (-ContinuousLinearMap.id ℝ (GKEK.Phase d))) y
      exact hkAt.comp y hdir
    have hline := hcomp.hasLineDerivAt v
    have hline' : lineDeriv ℝ ψ y v =
        ((fderiv ℝ k (x-y)).comp (-ContinuousLinearMap.id ℝ (GKEK.Phase d))) v := by
      simpa [lineDeriv] using hline.deriv
    rw [hline']
    simp
  have hpair : ∫ y, u y * fderiv ℝ k (x-y) v ∂volume =
      ∫ y, G y i * k (x-y) ∂volume := by
    calc
      _ = -∫ y, u y * GKEK.phaseMomentumPartial ψ i y ∂volume := by
        rw [← integral_neg]
        apply integral_congr_ae
        filter_upwards with y
        rw [hpartial y]
        ring
      _ = ∫ y, G y i * k (x-y) ∂volume := by
        rw [hweak']
        simp [ψ]
  let f : GKEK.Phase d → ℝ := GKEK.Internal.Cauchy.phaseMollify φ₀ δ u
  have hf : ContDiff ℝ 1 f :=
    (kineticEnergyStrongGradientLimit_mollifySmooth φ₀ hφ₀ u hu δ).of_le (by norm_num)
  have huLoc : LocallyIntegrable u volume := hu.locallyIntegrable
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hconv : f = u ⋆[L, volume] k := by
    funext z
    rfl
  have hformula : fderiv ℝ f x v =
      ∫ y, u y * fderiv ℝ k (x-y) v ∂volume := by
    rw [hconv]
    rw [hkernel.1.2.fderiv_convolution_right_apply L huLoc
      (hkernel.1.1.of_le (by norm_num)) x v]
    rw [convolution_def]
    simp [L, k]
  let instCaLemKineticEnergyStrongGradientLimitNegInvariant :
      (volume : Measure (GKEK.Phase d)).IsNegInvariant := by
    letI instCaLemKineticEnergyStrongGradientLimitPseudoMetrizable :
        TopologicalSpace.PseudoMetrizableSpace (GKEK.Phase d) := inferInstance
    letI instCaLemKineticEnergyStrongGradientLimitInnerRegular :
        (volume : Measure (GKEK.Phase d)).InnerRegular :=
      Measure.instInnerRegularOfPseudoMetrizableSpaceOfSigmaCompactSpaceOfBorelSpaceOfSigmaFinite
        volume
    exact Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular volume
  letI instCaLemKineticEnergyStrongGradientLimitConvolutionNegInvariant :=
    instCaLemKineticEnergyStrongGradientLimitNegInvariant
  have hchange : ∫ y, G y i * k (x-y) ∂volume =
      ∫ y, G (x-y) i * k y ∂volume := by
    calc
      _ = ∫ y, (fun z : GKEK.Phase d => G (x-z) i * k z) (x-y) ∂volume := by
        apply integral_congr_ae
        filter_upwards with y
        simp
      _ = ∫ y, G (x-y) i * k y ∂volume :=
        integral_sub_left_eq_self (fun z : GKEK.Phase d => G (x-z) i * k z) volume x
  have hgradCoord : GKEK.gradP (fun z => f z.2) (0, x) i = fderiv ℝ f x v := by
    rw [kineticEnergyStrongGradientLimit_gradP_eq_momentumProjection f hf x]
    let eᵢ : GKEK.Pos d := EuclideanSpace.single i 1
    have hcomp : inner ℝ (GKEK.Phase.mk 0 eᵢ) (gradient f x) =
        inner ℝ eᵢ (GKEK.Phase.p (gradient f x)) := by
      change inner ℝ (WithLp.toLp 2 (0, eᵢ)) (gradient f x) = _
      rw [WithLp.prod_inner_apply]
      simp [GKEK.Phase.p]
    calc
      (GKEK.Phase.p (gradient f x)) i =
          inner ℝ eᵢ (GKEK.Phase.p (gradient f x)) := by
            rw [EuclideanSpace.inner_single_left]
            simp
      _ = inner ℝ (GKEK.Phase.mk 0 eᵢ) (gradient f x) := hcomp.symm
      _ = fderiv ℝ f x v := by
        rw [real_inner_comm]
        exact inner_gradient_left
  calc
    GKEK.gradP (fun z => f z.2) (0, x) i = fderiv ℝ f x v := hgradCoord
    _ = ∫ y, G y i * k (x-y) ∂volume := hformula.trans hpair
    _ = ∫ y, k y * G (x-y) i ∂volume := by
      rw [hchange]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)

set_option linter.style.haveILetI false in
private theorem kineticEnergyStrongGradientLimit_mollifyBound
    {d : ℕ} (φ : GKEK.Phase d → ℝ) (hφ : GKEK.Internal.Cauchy.IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (u : GKEK.Phase d → ℝ) (hu : Continuous u)
    (B : ℝ) (huB : ∀ x, |u x| ≤ B) :
    ∀ x, |GKEK.Internal.Cauchy.phaseMollify φ δ u x| ≤ B := by
  intro x
  let k := GKEK.Internal.Cauchy.phaseMollifier φ δ
  have hk := GKEK.Internal.Cauchy.phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hkcont : Continuous k := hk.1.1.continuous
  have hksupp : HasCompactSupport k := hk.1.2
  have hknonneg : ∀ y, 0 ≤ k y := by
    intro y
    simp only [k, GKEK.Internal.Cauchy.phaseMollifier]
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr δ.2.le) _ ) (hφ.2.1 _)
  have hkun : ∫ y, k y ∂volume = 1 := by
    let a : ℝ := δ.1⁻¹
    have ha : a ≠ 0 := by simp [a, δ.2.ne']
    have haPos : 0 < a := by simp [a, δ.2]
    have hscale := Measure.integral_comp_smul
      (μ := (volume : Measure (GKEK.Phase d))) φ a
    have hfinrank : Module.finrank ℝ (GKEK.Phase d) = 2 * d := by
      calc
        Module.finrank ℝ (GKEK.Phase d) =
            Module.finrank ℝ (GKEK.Pos d × GKEK.Pos d) :=
          (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).finrank_eq
        _ = Module.finrank ℝ (GKEK.Pos d) + Module.finrank ℝ (GKEK.Pos d) :=
          Module.finrank_prod
        _ = 2 * d := by simp [GKEK.Pos, two_mul]
    have hpower : 0 < a ^ (2 * d) := pow_pos haPos _
    rw [show (∫ y, k y ∂volume) =
        a ^ (2 * d) * ∫ y, φ (a • y) ∂volume by
          simp [k, GKEK.Internal.Cauchy.phaseMollifier, a, ← integral_const_mul]]
    rw [hscale, hfinrank, hφ.2.2.2.2]
    rw [abs_of_pos (inv_pos.mpr hpower)]
    simp only [smul_eq_mul]
    simp [mul_inv_cancel₀ (pow_ne_zero _ ha)]
  let f : GKEK.Phase d → ℝ := fun y => u y * k (x-y)
  have hfcont : Continuous f := hu.mul (hkcont.comp (continuous_const.sub continuous_id))
  let he : GKEK.Phase d ≃ₜ GKEK.Phase d :=
    (Homeomorph.neg _).trans (Homeomorph.addRight x)
  have heq : (fun y : GKEK.Phase d => k (x-y)) = k ∘ he := by
    funext y
    simp [he, sub_eq_add_neg, add_comm]
  have hkernelSupport : HasCompactSupport (fun y => k (x-y)) := by
    rw [heq]
    exact hksupp.comp_homeomorph he
  have hfsupp : HasCompactSupport f := hkernelSupport.mul_left
  have hfInt : Integrable f volume := hfcont.integrable_of_hasCompactSupport hfsupp
  have hkxInt : Integrable (fun y => k (x-y)) volume :=
    (hkcont.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      hkernelSupport
  have hmass : ∫ y, k (x-y) ∂volume = 1 := by
    letI instCapacityStrongGradientLimitNegInvariant :
        (volume : Measure (GKEK.Phase d)).IsNegInvariant := by
      letI instCapacityStrongGradientLimitPseudoMetrizable :
          TopologicalSpace.PseudoMetrizableSpace (GKEK.Phase d) := inferInstance
      letI instCapacityStrongGradientLimitInnerRegular :
          (volume : Measure (GKEK.Phase d)).InnerRegular :=
        Measure.instInnerRegularOfPseudoMetrizableSpaceOfSigmaCompactSpaceOfBorelSpaceOfSigmaFinite
          volume
      exact Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular volume
    calc
      _ = ∫ y, k y ∂volume := integral_sub_left_eq_self k volume x
      _ = 1 := hkun
  have hnorm : ∫ y, ‖f y‖ ∂volume ≤ ∫ y, B * k (x-y) ∂volume := by
    have hrhsInt : Integrable (fun y => B * k (x-y)) volume := by
      have hcont : Continuous (fun y => B * k (x-y)) :=
        continuous_const.mul (hkcont.comp (continuous_const.sub continuous_id))
      exact hcont.integrable_of_hasCompactSupport hkernelSupport.mul_left
    apply integral_mono_ae hfInt.norm hrhsInt
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hknonneg (x-y))]
    exact mul_le_mul_of_nonneg_right (huB y) (hknonneg (x-y))
  have hnormInt : ‖∫ y, f y ∂volume‖ ≤ ∫ y, ‖f y‖ ∂volume :=
    norm_integral_le_integral_norm _
  have hmassB : ∫ y, B * k (x-y) ∂volume = B := by
    rw [integral_const_mul, hmass, mul_one]
  have hphase : GKEK.Internal.Cauchy.phaseMollify φ δ u x = ∫ y, f y ∂volume := by
    simp [f, k, GKEK.Internal.Cauchy.phaseMollify]
  calc
    |GKEK.Internal.Cauchy.phaseMollify φ δ u x| = ‖∫ y, f y ∂volume‖ := by
      rw [hphase, Real.norm_eq_abs]
    _ ≤ ∫ y, ‖f y‖ ∂volume := hnormInt
    _ ≤ ∫ y, B * k (x-y) ∂volume := hnorm
    _ = B := hmassB

private theorem kineticEnergyStrongGradientLimit_scaledKernelDerivativeBound
    {d : ℕ} (φ : GKEK.Phase d → ℝ)
    (hφ : GKEK.Internal.Cauchy.IsPhaseMollifier φ) (r : ℝ) (hr : 0 < r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ δ : {δ : ℝ // 0 < δ}, r ≤ δ.1 →
      ∀ x, ‖fderiv ℝ (GKEK.Internal.Cauchy.phaseMollifier φ δ) x‖ ≤ M := by
  let D := fderiv ℝ φ
  have hDcont : Continuous D := hφ.1.1.continuous_fderiv (by norm_num)
  have hDcompact : HasCompactSupport D := hφ.1.2.fderiv (𝕜 := ℝ)
  let KD := tsupport D
  have hKD : IsCompact KD := hDcompact.isCompact
  obtain ⟨M₀, hM₀⟩ := hKD.exists_bound_of_continuousOn
    (continuous_norm.comp hDcont).continuousOn
  let Mφ := max M₀ 0
  have hMφ : 0 ≤ Mφ := le_max_right _ _
  have hDbound : ∀ x, ‖D x‖ ≤ Mφ := by
    intro x
    by_cases hx : x ∈ KD
    · have hDx : ‖D x‖ ≤ M₀ := by simpa [D] using hM₀ x hx
      exact hDx.trans (le_max_left _ _)
    · have hzero : D x = 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds
      simp [hzero, Mφ]
  let M := r⁻¹ ^ (2 * d) * (r⁻¹ * Mφ)
  refine ⟨M, ?_, ?_⟩
  · dsimp [M]
    positivity
  · intro δ hδ x
    let a : ℝ := δ.1⁻¹
    have ha : 0 < a := by simp [a, δ.2]
    have haBound : a ≤ r⁻¹ := by
      dsimp [a]
      simpa [one_div] using (one_div_le_one_div_of_le hr hδ)
    have hcomp : fderiv ℝ (GKEK.Internal.Cauchy.phaseMollifier φ δ) x =
        a ^ (2 * d) • (a • D (a • x)) := by
      rw [show GKEK.Internal.Cauchy.phaseMollifier φ δ =
        fun y => a ^ (2 * d) • φ (a • y) by
          funext y
          simp [GKEK.Internal.Cauchy.phaseMollifier, a, smul_eq_mul]]
      change fderiv ℝ (a ^ (2 * d) • (φ ∘ fun y => a • y)) x = _
      rw [fderiv_const_smul_field (c := a ^ (2 * d))]
      change a ^ (2 * d) • fderiv ℝ (fun y => φ (a • y)) x = _
      rw [fderiv_comp_smul (f := φ) a]
    have haNorm : ‖a‖ = a := Real.norm_of_nonneg ha.le
    have hamNorm : ‖a ^ (2 * d)‖ = a ^ (2 * d) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ha.le _)]
    rw [hcomp, norm_smul, hamNorm, norm_smul, haNorm]
    calc
      a ^ (2 * d) * (a * ‖D (a • x)‖) ≤
          r⁻¹ ^ (2 * d) * (r⁻¹ * Mφ) := by
        apply mul_le_mul
        · exact pow_le_pow_left₀ ha.le haBound _
        · exact mul_le_mul haBound (hDbound _) (norm_nonneg _) (by positivity)
        · positivity
        · positivity
      _ = M := rfl

private theorem kineticEnergyStrongGradientLimit_globalApproximateIdentity
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpTop : p ≠ (∞ : ℝ≥0∞))
    (f : E → F) (hf : MemLp f p volume)
    (η : ℕ → E → ℝ) (r : ℕ → ℝ)
    (hηCont : ∀ i, ContDiff ℝ (∞ : ℕ∞ω) (η i))
    (hηnonneg : ∀ i z, 0 ≤ η i z)
    (hηint : ∀ i, ∫ z, η i z ∂volume = 1)
    (hηsupport : ∀ i, tsupport (η i) ⊆ {z : E | ‖z‖ ≤ r i})
    (_hrpos : ∀ i, 0 < r i) (hrlim : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun i => eLpNorm
      (fun x => (∫ z, η i z • f (x-z) ∂volume) - f x) p volume)
      atTop (𝓝 0) := by
  classical
  let instCaLemKineticEnergyStrongGradientLimitFact : Fact (1 ≤ p) := ⟨hp⟩
  let u : Lp F p volume := hf.toLp f
  let avg (i : ℕ) : Lp F p volume :=
    ∫ z, η i z • volume.translateLp p (-z) u ∂volume
  have hηcompact (i : ℕ) : HasCompactSupport (η i) :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E) (r i))
      (subset_trans (subset_tsupport (η i)) (by
        intro z hz
        simpa [Metric.mem_closedBall, dist_eq_norm] using hηsupport i hz))
  have hηintegrable (i : ℕ) : Integrable (η i) (volume : Measure E) :=
    (hηCont i).continuous.integrable_of_hasCompactSupport (hηcompact i)
  have hTcont : Continuous (fun z : E => volume.translateLp p (-z) u) := by
    exact (Measure.continuous_translateLp hpTop u).comp continuous_neg
  have hAvgInt (i : ℕ) : Integrable
      (fun z : E => η i z • volume.translateLp p (-z) u) volume := by
    have hcont : Continuous
        (fun z : E => η i z • volume.translateLp p (-z) u) :=
      (hηCont i).continuous.smul hTcont
    have hsupp : HasCompactSupport
        (fun z : E => η i z • volume.translateLp p (-z) u) := by
      apply HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : E) (r i))
      intro z hz
      have hηz : η i z ≠ 0 := by
        intro hz0
        apply hz
        simp [hz0]
      simpa [Metric.mem_closedBall, dist_eq_norm] using
        hηsupport i (subset_tsupport (η i) hηz)
    exact hcont.integrable_of_hasCompactSupport hsupp
  have havg : Tendsto avg atTop (𝓝 u) := by
    apply Metric.tendsto_atTop.2
    intro ε hε
    let ε' : ℝ := ε / 2
    have hε' : 0 < ε' := by dsimp [ε']; linarith
    have hzero : volume.translateLp p (-(0 : E)) u = u := by
      rw [neg_zero, Measure.translateLp_zero]
    have hneigh : (fun z : E => volume.translateLp p (-z) u) ⁻¹'
        Metric.ball u ε' ∈ 𝓝 (0 : E) := by
      have hneigh' := hTcont.continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds (volume.translateLp p (-(0 : E)) u) hε')
      simpa only [hzero] using hneigh'
    obtain ⟨δ, hδpos, hδball⟩ := Metric.mem_nhds_iff.mp hneigh
    have hrsmall : ∀ᶠ i in atTop, r i < δ :=
      hrlim.eventually (gt_mem_nhds hδpos)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hrsmall
    refine ⟨N, fun i hiN => ?_⟩
    have hi : r i < δ := hN i hiN
    have hconstant : Integrable (fun z : E => η i z • u) volume :=
      (hηintegrable i).smul_const u
    have hdiff : Integrable
        (fun z : E => η i z • (volume.translateLp p (-z) u - u)) volume := by
      have hfun : (fun z : E => η i z • (volume.translateLp p (-z) u - u)) =
          (fun z : E => η i z • volume.translateLp p (-z) u) -
            (fun z : E => η i z • u) := by
        funext z
        simp only [Pi.sub_apply, smul_sub]
      rw [hfun]
      exact (hAvgInt i).sub hconstant
    have hdiffEq : avg i - u = ∫ z, η i z •
        (volume.translateLp p (-z) u - u) ∂volume := by
      calc
        avg i - u = avg i - (∫ z, η i z • u ∂volume) := by
          rw [integral_smul_const, hηint i, one_smul]
        _ = ∫ z, (η i z • volume.translateLp p (-z) u - η i z • u) ∂volume :=
          (integral_sub (hAvgInt i) hconstant).symm
        _ = ∫ z, η i z • (volume.translateLp p (-z) u - u) ∂volume := by
          congr 1
          funext z
          rw [smul_sub]
    have hnorm : ‖avg i - u‖ ≤ ε' := by
      rw [hdiffEq]
      calc
        ‖∫ z, η i z • (volume.translateLp p (-z) u - u) ∂volume‖ ≤
            ∫ z, η i z * ε' ∂volume := by
          apply norm_integral_le_of_norm_le ((hηintegrable i).mul_const ε')
          filter_upwards [] with z
          by_cases hηz : η i z = 0
          · simp [hηz]
          · have hzsupp : z ∈ Function.support (η i) := by
              simpa [Function.mem_support] using hηz
            have hzNorm : ‖z‖ ≤ r i := by
              simpa using hηsupport i (subset_tsupport (η i) hzsupp)
            have hzball : z ∈ Metric.ball (0 : E) δ := by
              rw [Metric.mem_ball, dist_eq_norm]
              exact lt_of_le_of_lt (by simpa using hzNorm) hi
            have hVball := hδball hzball
            have hVnorm : ‖volume.translateLp p (-z) u - u‖ < ε' := by
              change volume.translateLp p (-z) u ∈ Metric.ball u ε' at hVball
              simpa only [Metric.mem_ball, dist_eq_norm] using hVball
            rw [norm_smul, Real.norm_of_nonneg (hηnonneg i z)]
            exact mul_le_mul_of_nonneg_left hVnorm.le (hηnonneg i z)
        _ = ε' := by rw [integral_mul_const, hηint i, one_mul]
    have hdist : dist (avg i) u < ε := by
      rw [dist_eq_norm]
      exact lt_of_le_of_lt hnorm (by dsimp [ε']; linarith)
    exact hdist
  have havgNorm : Tendsto (fun i => eLpNorm
      ((avg i : E → F) - (u : E → F)) p volume) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 havg
  have hae (i : ℕ) : avg i =ᵐ[volume]
      (η i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) := by
    have hconv := TauCeti.convolutionLp_ae_eq_convolution hpTop
      (hηintegrable i) hf
    simpa [avg, TauCeti.convolutionLp_apply hpTop (hηintegrable i)] using hconv
  have htargetEq (i : ℕ) : eLpNorm
      (fun x => (∫ z, η i z • f (x-z) ∂volume) - f x) p volume =
      eLpNorm ((avg i : E → F) - (u : E → F)) p volume := by
    apply eLpNorm_congr_ae
    filter_upwards [hae i, hf.coeFn_toLp] with x hconv hfval
    have hpoint : (∫ z, η i z • f (x-z) ∂volume) =
        (η i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x := by
      simp [convolution_lsmul]
    rw [hpoint]
    rw [← hconv]
    change (avg i : E → F) x - f x = (avg i : E → F) x - (u : E → F) x
    rw [← hfval]
  exact havgNorm.congr' (Eventually.of_forall fun i => (htargetEq i).symm)

private theorem kineticEnergyStrongGradientLimit_localApproximateIdentity
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpTop : p ≠ (∞ : ℝ≥0∞))
    (Ω : Opens E) (K : Set E) (hK : IsCompact K)
    (hKΩ : K ⊆ (Ω : Set E)) (f : E → F)
    (hLoc : ∀ K' : Set E, IsCompact K' → K' ⊆ (Ω : Set E) →
      MemLp f p (volume.restrict K'))
    (η : ℕ → E → ℝ) (r : ℕ → ℝ)
    (hηCont : ∀ i, ContDiff ℝ (∞ : ℕ∞ω) (η i))
    (hηnonneg : ∀ i z, 0 ≤ η i z)
    (hηint : ∀ i, ∫ z, η i z ∂volume = 1)
    (hηsupport : ∀ i, tsupport (η i) ⊆ {z : E | ‖z‖ ≤ r i})
    (hrpos : ∀ i, 0 < r i) (hrlim : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun i => eLpNorm
      (fun x => (∫ z, η i z • f (x-z) ∂volume) - f x) p (volume.restrict K))
      atTop (𝓝 0) := by
  classical
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open Ω.2 hKΩ
  let C : Set E := Metric.cthickening δ K
  have hCcompact : IsCompact C := by
    change IsCompact (Metric.cthickening δ K)
    exact hK.cthickening
  have hCmeas : MeasurableSet C := hCcompact.measurableSet
  have hCΩ : C ⊆ (Ω : Set E) := hδΩ
  have hCf : MemLp (C.indicator f) p volume :=
    (memLp_indicator_iff_restrict hCmeas.nullMeasurableSet).2
      (hLoc C hCcompact hCΩ)
  have hglobal := kineticEnergyStrongGradientLimit_globalApproximateIdentity
    hp hpTop (C.indicator f) hCf η r hηCont hηnonneg hηint hηsupport hrpos hrlim
  have hsmall : ∀ᶠ i in atTop, r i < δ / 2 :=
    hrlim.eventually (gt_mem_nhds (half_pos hδ))
  have hlocalEq (i : ℕ) (hi : r i < δ / 2) : eLpNorm
      (fun x => (∫ z, η i z • f (x-z) ∂volume) - f x)
      p (volume.restrict K) = eLpNorm
      (fun x => (∫ z, η i z • C.indicator f (x-z) ∂volume) - C.indicator f x)
      p (volume.restrict K) := by
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    have hxC : x ∈ C := by
      change x ∈ Metric.cthickening δ K
      exact closure_subset_cthickening δ K (subset_closure hx)
    have hconv : (∫ z, η i z • f (x-z) ∂volume) =
        ∫ z, η i z • C.indicator f (x-z) ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with z
      by_cases hηz : η i z = 0
      · simp [hηz]
      · have hzsupp : z ∈ Function.support (η i) := by
          simpa [Function.mem_support] using hηz
        have hts : z ∈ tsupport (η i) := subset_tsupport (η i) hzsupp
        have hzNorm : ‖z‖ ≤ r i := by simpa using hηsupport i hts
        have hxzC : x-z ∈ C := by
          change x-z ∈ Metric.cthickening δ K
          apply Metric.thickening_subset_cthickening_of_le
            (δ₁ := δ / 2) (δ₂ := δ) (by linarith [hδ]) K
          rw [Metric.mem_thickening_iff]
          refine ⟨x, hx, ?_⟩
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
          exact lt_of_le_of_lt hzNorm hi
        simp only [Set.indicator_of_mem hxzC]
    rw [hconv, Set.indicator_of_mem hxC]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hglobal
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [hsmall] with i hi
  calc
    eLpNorm (fun x => (∫ z, η i z • f (x-z) ∂volume) - f x)
        p (volume.restrict K) = eLpNorm
          (fun x => (∫ z, η i z • C.indicator f (x-z) ∂volume) - C.indicator f x)
          p (volume.restrict K) := hlocalEq i hi
    _ ≤ eLpNorm
        (fun x => (∫ z, η i z • C.indicator f (x-z) ∂volume) - C.indicator f x)
          p volume := eLpNorm_mono_measure _ Measure.restrict_le_self

private theorem kineticEnergyStrongGradientLimit_integral_eq_setIntegral_of_tsupport_subset
    {d : ℕ} {K : Set (GKEK.Phase d)} {f : GKEK.Phase d → ℝ}
    (hSupport : tsupport f ⊆ K) :
    ∫ x, f x ∂volume = ∫ x in K, f x ∂volume := by
  rw [← MeasureTheory.setIntegral_univ]
  apply MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    MeasurableSet.univ (subset_univ K)
  intro x hx
  exact image_eq_zero_of_notMem_tsupport (fun h => hx.2 (hSupport h))

private theorem kineticEnergyStrongGradientLimit_localWeakGradient
    {d : ℕ} (K O : Set (GKEK.Phase d)) (hK : IsCompact K)
    (hO : IsOpen O) (hOK : O ⊆ K) (w : GKEK.Phase d → ℝ)
    (hw : MemLp w 2 (volume.restrict K))
    (u : ℕ → GKEK.Phase d → ℝ) (G : ℕ → GKEK.Phase d → GKEK.Pos d)
    (hgrad : ∀ n, GKEK.HasWeakMomentumGradientOn Set.univ (u n) (G n))
    (hconv : Tendsto
      (fun n => eLpNorm (fun x => u n x - w x) 2 (volume.restrict K))
      atTop (𝓝 0))
    (hbound : ∃ C : ℝ, ∀ᶠ n in atTop,
      (∫ x in K, ‖G n x‖ ^ 2 ∂volume) ≤ C) :
    ∃ H, GKEK.HasWeakMomentumGradientOn O w H := by
  classical
  let μ := volume.restrict K
  let V := Lp (GKEK.Pos d) 2 μ
  let S := Lp ℝ 2 μ
  have huMem : ∀ n, MemLp (u n) 2 μ := by
    intro n
    exact (hgrad n).2.2.1 K hK (subset_univ K)
  have hGMem : ∀ n, MemLp (G n) 2 μ := by
    intro n
    exact (hgrad n).2.2.2.1 K hK (subset_univ K)
  let uLp : ℕ → S := fun n => (huMem n).toLp (u n)
  let wLp : S := hw.toLp w
  let gLp : ℕ → V := fun n => (hGMem n).toLp (G n)
  have huLpTendsto : Tendsto uLp atTop (𝓝 wLp) := by
    change Tendsto (fun n => (huMem n).toLp (u n)) atTop
      (𝓝 ((hw.toLp w : S)))
    exact (MeasureTheory.Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (f := u) huMem w hw).2 hconv
  have hnormSq (n : ℕ) : ‖gLp n‖ ^ 2 =
      ∫ x in K, ‖G n x‖ ^ 2 ∂volume := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    calc
      ∫ x, inner ℝ (gLp n x) (gLp n x) ∂μ =
          ∫ x, ‖G n x‖ ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [(hGMem n).coeFn_toLp] with x hx
        rw [hx, real_inner_self_eq_norm_sq]
      _ = ∫ x in K, ‖G n x‖ ^ 2 ∂volume := rfl
  obtain ⟨C, hC⟩ := hbound
  let R := Real.sqrt (max 0 C)
  have hnormBound : ∀ᶠ n in atTop, ‖gLp n‖ ≤ R := by
    filter_upwards [hC] with n hn
    have hsquare : ‖gLp n‖ ^ 2 ≤ max 0 C := by
      rw [hnormSq n]
      exact hn.trans (le_max_right 0 C)
    dsimp [R]
    nlinarith [Real.sq_sqrt (le_max_left 0 C),
      Real.sqrt_nonneg (max 0 C), sq_nonneg (‖gLp n‖ - Real.sqrt (max 0 C))]
  have hReflexive : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ V) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hCompact : IsCompact
      (toWeakSpace ℝ V '' Metric.closedBall (0 : V) R) :=
    TauCeti.isCompact_toWeakSpace_closedBall hReflexive 0 R
  have hSeqCompact : IsSeqCompact
      (toWeakSpace ℝ V '' Metric.closedBall (0 : V) R) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hCompact
  have hmem : ∀ᶠ n in atTop,
      toWeakSpace ℝ V (gLp n) ∈ toWeakSpace ℝ V '' Metric.closedBall (0 : V) R := by
    filter_upwards [hnormBound] with n hn
    exact ⟨gLp n, by simpa [Metric.mem_closedBall, dist_eq_norm] using hn, rfl⟩
  obtain ⟨z, hz, subseq, hsubseq, hweakSubseq⟩ :=
    hSeqCompact.subseq_of_frequently_in hmem.frequently
  obtain ⟨gLimit, hgLimitBall, hzgLimit⟩ := hz
  have hweak : Tendsto
      (fun n => toWeakSpace ℝ V (gLp (subseq n))) atTop
      (𝓝 (toWeakSpace ℝ V gLimit)) := by
    rw [hzgLimit]
    change Tendsto ((fun n => toWeakSpace ℝ V (gLp n)) ∘ subseq) atTop (𝓝 z)
    exact hweakSubseq
  let H : GKEK.Phase d → GKEK.Pos d := fun x => gLimit x
  refine ⟨H, hO, ?_, ?_, ?_, ?_⟩
  · exact (Lp.aestronglyMeasurable gLimit).mono_measure
      (Measure.restrict_mono_set volume hOK)
  · intro L hL hLO
    exact hw.mono_measure (Measure.restrict_mono_set volume (hLO.trans hOK))
  · intro L hL hLO
    exact (Lp.memLp gLimit).mono_measure
      (Measure.restrict_mono_set volume (hLO.trans hOK))
  · intro a ha htestO i
    let b := GKEK.phaseMomentumPartial a i
    have hpart := kineticEnergyStrongGradientLimit_phaseMomentumPartialIsTest a ha i
    have hpartSupport : tsupport b ⊆ tsupport a := by
      have hEq : b = fun x => fderiv ℝ a x
          (kineticEnergyStrongGradientLimit_phasePDirection i) := by
        funext x
        dsimp [b]
        rw [kineticEnergyStrongGradientLimit_phaseMomentumPartialEqLineDeriv a ha.1 i x]
        exact (ha.1.differentiable (by norm_num)).differentiableAt.lineDeriv_eq_fderiv
      rw [hEq]
      exact (tsupport_fderiv_apply_subset ℝ
        (kineticEnergyStrongGradientLimit_phasePDirection i))
    have hSupportA : tsupport a ⊆ K := htestO.trans hOK
    have hSupportB : tsupport b ⊆ K := hpartSupport.trans hSupportA
    have hbMemVolume : MemLp b 2 volume :=
      hpart.1.continuous.memLp_of_hasCompactSupport hpart.2
    have hbMem : MemLp b 2 μ := hbMemVolume.mono_measure Measure.restrict_le_self
    let bLp : S := hbMem.toLp b
    let e : GKEK.Pos d := EuclideanSpace.single i 1
    let v : GKEK.Phase d → GKEK.Pos d := fun x => a x • e
    have hvContinuous : Continuous v := ha.1.continuous.smul continuous_const
    have hvCompact : HasCompactSupport v := ha.2.smul_right
    have hvMemVolume : MemLp v 2 volume :=
      hvContinuous.memLp_of_hasCompactSupport hvCompact
    have hvMem : MemLp v 2 μ := hvMemVolume.mono_measure Measure.restrict_le_self
    let vLp : V := hvMem.toLp v
    let Fscalar : StrongDual ℝ S := InnerProductSpace.toDual ℝ S bLp
    let Fvector : StrongDual ℝ V := InnerProductSpace.toDual ℝ V vLp
    have hscalarPair (f : GKEK.Phase d → ℝ) (hf : MemLp f 2 μ) :
        Fscalar (hf.toLp f) = ∫ x in K, b x * f x ∂volume := by
      change inner ℝ bLp (hf.toLp f) = _
      rw [MeasureTheory.L2.inner_def]
      change (∫ x, inner ℝ (bLp x) ((hf.toLp f) x) ∂μ) = _
      apply integral_congr_ae
      filter_upwards [hbMem.coeFn_toLp, hf.coeFn_toLp] with x hb hf
      rw [hb, hf, Real.inner_apply]
    have hvectorPair (F : GKEK.Phase d → GKEK.Pos d) (hF : MemLp F 2 μ) :
        Fvector (hF.toLp F) = ∫ x in K, F x i * a x ∂volume := by
      change inner ℝ vLp (hF.toLp F) = _
      rw [MeasureTheory.L2.inner_def]
      change (∫ x, inner ℝ (vLp x) ((hF.toLp F) x) ∂μ) = _
      apply integral_congr_ae
      filter_upwards [hvMem.coeFn_toLp, hF.coeFn_toLp] with x hv hF
      rw [hv, hF, inner_smul_left]
      simp [e, EuclideanSpace.inner_single_left]
      ring
    have hleftLimit : Tendsto
        (fun n => Fscalar (uLp (subseq n))) atTop (𝓝 (Fscalar wLp)) := by
      exact Fscalar.continuous.tendsto wLp |>.comp
        (huLpTendsto.comp hsubseq.tendsto_atTop)
    have hrightLimit : Tendsto
        (fun n => Fvector (gLp (subseq n))) atTop
        (𝓝 (Fvector gLimit)) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak) Fvector
    have hidentity (n : ℕ) :
        ∫ x in K, u (subseq n) x * b x ∂volume =
          -∫ x in K, G (subseq n) x i * a x ∂volume := by
      have hglobal := (hgrad (subseq n)).2.2.2.2 a ha
        (by intro x hx; exact Set.mem_univ x) i
      have hsuppLeft : tsupport (fun x => u (subseq n) x * b x) ⊆ K :=
        tsupport_mul_subset_right.trans hSupportB
      have hsuppRight : tsupport (fun x => G (subseq n) x i * a x) ⊆ K :=
        tsupport_mul_subset_right.trans hSupportA
      rw [MeasureTheory.setIntegral_univ, MeasureTheory.setIntegral_univ] at hglobal
      rw [kineticEnergyStrongGradientLimit_integral_eq_setIntegral_of_tsupport_subset hsuppLeft,
        kineticEnergyStrongGradientLimit_integral_eq_setIntegral_of_tsupport_subset hsuppRight]
        at hglobal
      exact hglobal
    have hpairIdentity (n : ℕ) :
        Fscalar (uLp (subseq n)) = -Fvector (gLp (subseq n)) := by
      rw [hscalarPair (u (subseq n)) (huMem (subseq n)),
        hvectorPair (G (subseq n)) (hGMem (subseq n))]
      simpa [mul_comm] using hidentity n
    have hleftEqRight : (fun n => Fscalar (uLp (subseq n))) =
        fun n => -Fvector (gLp (subseq n)) := funext hpairIdentity
    have hnegLimit : Tendsto
        (fun n => -Fvector (gLp (subseq n))) atTop (𝓝 (-Fvector gLimit)) :=
      hrightLimit.neg
    rw [hleftEqRight] at hleftLimit
    have hpairLimit := tendsto_nhds_unique hleftLimit hnegLimit
    have hleftLimitPair : Fscalar wLp = ∫ x in K, b x * w x ∂volume := by
      simpa [wLp] using hscalarPair w hw
    have hrightLimitPair : Fvector gLimit =
        ∫ x in K, H x i * a x ∂volume := by
      have hHmem : MemLp H 2 μ := Lp.memLp gLimit
      have htoLp : (hHmem.toLp H : V) = gLimit := Lp.toLp_coeFn gLimit hHmem
      rw [← htoLp]
      simpa [H] using hvectorPair H hHmem
    have hpairLimit' :
        ∫ x in K, b x * w x ∂volume =
          -∫ x in K, H x i * a x ∂volume := by
      rw [← hleftLimitPair, ← hrightLimitPair]
      exact hpairLimit
    have hSupportBOpen : tsupport b ⊆ O := hpartSupport.trans htestO
    have hleftKO : ∫ x in K, b x * w x ∂volume =
        ∫ x in O, b x * w x ∂volume := by
      apply MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        hK.measurableSet hOK
      intro x hx
      have hbzero : b x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hb => hx.2 (hSupportBOpen hb))
      simp [hbzero]
    have hrightKO : ∫ x in K, H x i * a x ∂volume =
        ∫ x in O, H x i * a x ∂volume := by
      apply MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        hK.measurableSet hOK
      intro x hx
      have hazero : a x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun ha' => hx.2 (htestO ha'))
      simp [hazero]
    rw [hleftKO, hrightKO] at hpairLimit'
    simpa [b, mul_comm] using hpairLimit'

private theorem kineticEnergyStrongGradientLimit_coordLocallyIntegrable
    {d : ℕ} {D : Set (GKEK.Phase d)} (hD : IsOpen D)
    {w : GKEK.Phase d → ℝ} {G : GKEK.Phase d → GKEK.Pos d}
    (hG : GKEK.HasWeakMomentumGradientOn D w G) (i : Fin d) :
    LocallyIntegrableOn (fun x => G x i) D volume := by
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  have hKmem : MemLp G 2 (volume.restrict K) := hG.2.2.2.1 K hK hKD
  have hKfinite : volume K < (∞ : ℝ≥0∞) := hK.measure_lt_top
  let instCaLemKineticEnergyStrongGradientLimitRestrictFinite :
      IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKfinite⟩
  have hKcoord : MemLp (fun x => G x i) 2 (volume.restrict K) := by
    change MemLp (fun x => EuclideanSpace.proj (𝕜 := ℝ) i (G x))
      2 (volume.restrict K)
    exact hKmem.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  exact hKcoord.integrable (by norm_num)

private theorem kineticEnergyStrongGradientLimit_weakGradientsAgree
    {d : ℕ} {D E : Set (GKEK.Phase d)} (hDE : D ⊆ E)
    {w : GKEK.Phase d → ℝ} {G H : GKEK.Phase d → GKEK.Pos d}
    (hG : GKEK.HasWeakMomentumGradientOn D w G)
    (hH : GKEK.HasWeakMomentumGradientOn E w H) :
    G =ᵐ[volume.restrict D] H := by
  have hcoord (i : Fin d) : ∀ᵐ x ∂volume, x ∈ D → G x i = H x i := by
    have hGcoord := kineticEnergyStrongGradientLimit_coordLocallyIntegrable hG.1 hG i
    have hHcoordE := kineticEnergyStrongGradientLimit_coordLocallyIntegrable hH.1 hH i
    have hHcoord : LocallyIntegrableOn (fun x => H x i) D volume := hHcoordE.mono_set hDE
    have hloc : LocallyIntegrableOn (fun x => G x i - H x i) D volume := hGcoord.sub hHcoord
    have hzero := hG.1.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (by
      intro a ha hcompact haD
      let haTest : GKEK.IsPhaseTest a := ⟨ha, hcompact⟩
      have hpart := kineticEnergyStrongGradientLimit_phaseMomentumPartialIsTest a haTest i
      have hpartSupport : tsupport (GKEK.phaseMomentumPartial a i) ⊆ tsupport a := by
        have hEq : GKEK.phaseMomentumPartial a i = fun x => fderiv ℝ a x
            (kineticEnergyStrongGradientLimit_phasePDirection i) := by
          funext x
          exact kineticEnergyStrongGradientLimit_phaseMomentumPartialEqLineDeriv a ha i x |>.trans
            (ha.differentiable (by norm_num)).differentiableAt.lineDeriv_eq_fderiv
        rw [hEq]
        exact tsupport_fderiv_apply_subset ℝ
          (kineticEnergyStrongGradientLimit_phasePDirection i)
      let b := GKEK.phaseMomentumPartial a i
      have hGtest := hG.2.2.2.2 a haTest haD i
      have hHtest := hH.2.2.2.2 a haTest (haD.trans hDE) i
      have hleft : ∫ x in D, w x * b x ∂volume = ∫ x in E, w x * b x ∂volume := by
        calc
          _ = ∫ x, w x * b x ∂volume := by
            apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
            intro x hx
            have hbzero : b x = 0 := image_eq_zero_of_notMem_tsupport
              (fun hb => hx (hpartSupport.trans haD hb))
            simp [b, hbzero]
          _ = _ := by
            symm
            apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := E)
            intro x hx
            have hbzero : b x = 0 := image_eq_zero_of_notMem_tsupport
              (fun hb => hx (hpartSupport.trans (haD.trans hDE) hb))
            simp [b, hbzero]
      have hpair : ∫ x in D, G x i * a x ∂volume =
          ∫ x in D, H x i * a x ∂volume := by
        have hpairE : ∫ x in D, G x i * a x ∂volume =
            ∫ x in E, H x i * a x ∂volume := by
          rw [hGtest, hHtest] at hleft
          linarith
        calc
          _ = ∫ x in E, H x i * a x ∂volume := hpairE
          _ = ∫ x in D, H x i * a x ∂volume := by
            apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hH.1.measurableSet hDE
            intro x hx
            have hazero : a x = 0 := image_eq_zero_of_notMem_tsupport
              (fun ha' => hx.2 (haD ha'))
            simp [hazero]
      have hGprodLoc := hGcoord.mul_continuousOn ha.continuous.continuousOn hG.1.isLocallyClosed
      have hHprodLoc := hHcoord.mul_continuousOn ha.continuous.continuousOn hG.1.isLocallyClosed
      have hGprodOn : IntegrableOn (fun x => G x i * a x) (tsupport a) volume :=
        hGprodLoc.integrableOn_compact_subset haD hcompact
      have hHprodOn : IntegrableOn (fun x => H x i * a x) (tsupport a) volume :=
        hHprodLoc.integrableOn_compact_subset haD hcompact
      have hGprodSupport : Function.support (fun x => G x i * a x) ⊆ tsupport a :=
        (subset_tsupport _).trans tsupport_mul_subset_right
      have hHprodSupport : Function.support (fun x => H x i * a x) ⊆ tsupport a :=
        (subset_tsupport _).trans tsupport_mul_subset_right
      have hGprod : Integrable (fun x => G x i * a x) volume :=
        (integrableOn_iff_integrable_of_support_subset hGprodSupport).mp hGprodOn
      have hHprod : Integrable (fun x => H x i * a x) volume :=
        (integrableOn_iff_integrable_of_support_subset hHprodSupport).mp hHprodOn
      have hpairWhole : ∫ x, G x i * a x ∂volume = ∫ x, H x i * a x ∂volume := by
        calc
          _ = ∫ x in D, G x i * a x ∂volume := by
            symm
            exact setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) (by
              intro x hx
              have hazero : a x = 0 := image_eq_zero_of_notMem_tsupport
                (fun ha' => hx (haD ha'))
              simp [hazero])
          _ = ∫ x in D, H x i * a x ∂volume := hpair
          _ = ∫ x, H x i * a x ∂volume :=
            setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) (by
              intro x hx
              have hazero : a x = 0 := image_eq_zero_of_notMem_tsupport
                (fun ha' => hx (haD ha'))
              simp [hazero])
      have hwhole : ∫ x, a x * (G x i - H x i) ∂volume = 0 := by
        have hfun : (fun x => a x * (G x i - H x i)) =
            (fun x => G x i * a x - H x i * a x) := by funext x; ring
        rw [hfun, integral_sub hGprod hHprod]
        linarith
      simpa only [smul_eq_mul] using hwhole)
    filter_upwards [hzero] with x hx
    intro hxD
    exact sub_eq_zero.mp (hx hxD)
  have hAll : ∀ᵐ x ∂volume, ∀ i, x ∈ D → G x i = H x i := ae_all_iff.2 hcoord
  apply (ae_restrict_iff' hG.1.measurableSet).2
  filter_upwards [hAll] with x hx
  intro hxD
  ext i
  exact hx i hxD

private def kineticEnergyStrongGradientLimit_ball {d : ℕ} (n : ℕ) :
    Set (GKEK.Phase d) := Metric.ball 0 ((n : ℝ) + 1)

private theorem kineticEnergyStrongGradientLimit_ballCover {d : ℕ}
    (x : GKEK.Phase d) :
    ∃ n : ℕ, x ∈ kineticEnergyStrongGradientLimit_ball n := by
  have hx : x ∈ ⋃ n : ℕ, Metric.ball (0 : GKEK.Phase d) ((n : ℝ) + 1) := by
    rw [Metric.iUnion_ball_nat_succ]
    exact Set.mem_univ x
  simpa [kineticEnergyStrongGradientLimit_ball] using Set.mem_iUnion.mp hx

private noncomputable def kineticEnergyStrongGradientLimit_ballIndex
    {d : ℕ} (x : GKEK.Phase d) : ℕ :=
  by
    classical
    exact Nat.find (kineticEnergyStrongGradientLimit_ballCover x)

private theorem kineticEnergyStrongGradientLimit_ballIndex_mem
    {d : ℕ} (x : GKEK.Phase d) :
    x ∈ kineticEnergyStrongGradientLimit_ball
      (kineticEnergyStrongGradientLimit_ballIndex x) :=
  by
    classical
    exact Nat.find_spec (kineticEnergyStrongGradientLimit_ballCover x)

private theorem kineticEnergyStrongGradientLimit_ballIndex_le
    {d : ℕ} (x : GKEK.Phase d) (n : ℕ)
    (hx : x ∈ kineticEnergyStrongGradientLimit_ball n) :
    kineticEnergyStrongGradientLimit_ballIndex x ≤ n :=
  by
    classical
    exact Nat.find_min' (kineticEnergyStrongGradientLimit_ballCover x) hx

private noncomputable def kineticEnergyStrongGradientLimit_glue
    {d : ℕ} (G : ℕ → GKEK.Phase d → GKEK.Pos d)
    (x : GKEK.Phase d) : GKEK.Pos d :=
  G (kineticEnergyStrongGradientLimit_ballIndex x) x

private theorem kineticEnergyStrongGradientLimit_glue_ae_on_ball
    {d : ℕ} (G : ℕ → GKEK.Phase d → GKEK.Pos d)
    (hcompat : ∀ k n, k ≤ n → G k =ᵐ[volume.restrict
      (kineticEnergyStrongGradientLimit_ball k)] G n) (n : ℕ) :
    kineticEnergyStrongGradientLimit_glue G =ᵐ[volume.restrict
      (kineticEnergyStrongGradientLimit_ball n)] G n := by
  have hcompatOn (k : ℕ) : ∀ᵐ x ∂volume,
      k ≤ n → x ∈ kineticEnergyStrongGradientLimit_ball k → G k x = G n x := by
    by_cases hkn : k ≤ n
    · have hknAE : ∀ᵐ x ∂volume,
          x ∈ kineticEnergyStrongGradientLimit_ball k → G k x = G n x :=
        (ae_restrict_iff' (Metric.isOpen_ball.measurableSet)).mp (hcompat k n hkn)
      filter_upwards [hknAE] with x hx
      intro _ hxk
      exact hx hxk
    · exact ae_of_all _ (fun _ hkn' => (hkn hkn').elim)
  have hall : ∀ᵐ x ∂volume, ∀ k, k ≤ n →
      x ∈ kineticEnergyStrongGradientLimit_ball k → G k x = G n x :=
    ae_all_iff.2 hcompatOn
  apply (ae_restrict_iff' (Metric.isOpen_ball.measurableSet)).2
  filter_upwards [hall] with x hx hxn
  exact hx (kineticEnergyStrongGradientLimit_ballIndex x)
    (kineticEnergyStrongGradientLimit_ballIndex_le x n hxn)
    (kineticEnergyStrongGradientLimit_ballIndex_mem x)

private theorem kineticEnergyStrongGradientLimit_compact_subset_ball
    {d : ℕ} {K : Set (GKEK.Phase d)} (hK : IsCompact K) :
    ∃ n : ℕ, K ⊆ kineticEnergyStrongGradientLimit_ball n := by
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_ball (0 : GKEK.Phase d)
  obtain ⟨n, hn⟩ := exists_nat_gt R
  refine ⟨n, hKR.trans ?_⟩
  apply Metric.ball_subset_ball
  have hn' : R < (n : ℝ) := by exact_mod_cast hn
  linarith

set_option linter.style.haveILetI false in
private theorem kineticEnergyStrongGradientLimit_globalWeakGradient_of_energyBound
    {d : ℕ} (φ₀ : GKEK.Phase d → ℝ)
    (hφ₀ : GKEK.Internal.Cauchy.IsPhaseMollifier φ₀)
    (u : GKEK.Phase d → ℝ) (hu : Continuous u)
    (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (Gδ : ℝ → GKEK.Phase d → GKEK.Pos d)
    (hGδ : ∀ δ (hδ : 0 < δ) x, Gδ δ x = GKEK.gradP
      (fun z => GKEK.Internal.Cauchy.phaseMollify φ₀ ⟨δ, hδ⟩ u z.2) (0, x))
    (henergy : ∀ K, IsCompact K → ∃ C : ℝ,
      ∀ δ, 0 < δ → δ < δ₀ → ∫ x in K, ‖Gδ δ x‖ ^ 2 ∂volume ≤ C) :
    ∃ G, GKEK.HasWeakMomentumGradientOn Set.univ u G := by
  classical
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hrpos (n : ℕ) : 0 < r n := by
    dsimp [r]
    positivity
  have hrlim : Tendsto r atTop (𝓝 0) := by
    simpa [r] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hsmall : ∀ᶠ n in atTop, r n < δ₀ :=
    hrlim.eventually (gt_mem_nhds hδ₀)
  let η : ℕ → GKEK.Phase d → ℝ := fun n =>
    GKEK.Internal.Cauchy.phaseMollifier φ₀ ⟨r n, hrpos n⟩
  have hηsmooth (n : ℕ) : ContDiff ℝ (∞ : ℕ∞ω) (η n) := by
    simpa [η] using
      ((GKEK.Internal.Cauchy.phaseMollifier_isPhaseTest_and_support φ₀ hφ₀
        ⟨r n, hrpos n⟩).1.1)
  have hηnonneg (n : ℕ) (x : GKEK.Phase d) : 0 ≤ η n x := by
    simp only [η, GKEK.Internal.Cauchy.phaseMollifier]
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr (hrpos n).le) _) (hφ₀.2.1 _)
  have hηunit (n : ℕ) : ∫ x, η n x ∂volume = 1 := by
    let a : ℝ := (r n)⁻¹
    have ha : a ≠ 0 := by simp [a, (hrpos n).ne']
    have haPos : 0 < a := by simp [a, hrpos n]
    have hscale := Measure.integral_comp_smul
      (μ := (volume : Measure (GKEK.Phase d))) φ₀ a
    have hfinrank : Module.finrank ℝ (GKEK.Phase d) = 2 * d := by
      calc
        Module.finrank ℝ (GKEK.Phase d) =
            Module.finrank ℝ (GKEK.Pos d × GKEK.Pos d) :=
          (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).finrank_eq
        _ = Module.finrank ℝ (GKEK.Pos d) + Module.finrank ℝ (GKEK.Pos d) :=
          Module.finrank_prod
        _ = 2 * d := by simp [GKEK.Pos, two_mul]
    have hp : 0 < a ^ (2 * d) := pow_pos haPos _
    rw [show (∫ x, η n x ∂volume) = a ^ (2 * d) * ∫ x, φ₀ (a • x) ∂volume by
      simp [η, GKEK.Internal.Cauchy.phaseMollifier, a, ← integral_const_mul]]
    rw [hscale, hfinrank, hφ₀.2.2.2.2]
    rw [abs_of_pos (inv_pos.mpr hp)]
    simp only [smul_eq_mul]
    simp [mul_inv_cancel₀ (pow_ne_zero _ ha)]
  have hηsupport (n : ℕ) : tsupport (η n) ⊆
      {x : GKEK.Phase d | ‖x‖ ≤ r n} := by
    intro x hx
    have hball :=
      (GKEK.Internal.Cauchy.phaseMollifier_isPhaseTest_and_support φ₀ hφ₀
        ⟨r n, hrpos n⟩).2.1 hx
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero] at hball
    exact hball
  have huMem (K : Set (GKEK.Phase d)) (hK : IsCompact K) :
      MemLp u 2 (volume.restrict K) := by
    obtain ⟨B, hB⟩ := hK.bddAbove_image (f := fun x => ‖u x‖)
      hu.continuousOn.norm
    let instCaLemKineticEnergyStrongGradientLimitContinuousFinite :
        IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    have hbound : ∀ᵐ x ∂(volume.restrict K), ‖u x‖ ≤ B := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact hB ⟨x, hx, rfl⟩
    exact MemLp.of_bound (hu.aestronglyMeasurable.restrict) B hbound
  let um : ℕ → GKEK.Phase d → ℝ := fun n =>
    GKEK.Internal.Cauchy.phaseMollify φ₀ ⟨r n, hrpos n⟩ u
  let Gm : ℕ → GKEK.Phase d → GKEK.Pos d := fun n => Gδ (r n)
  have hgradm (n : ℕ) : GKEK.HasWeakMomentumGradientOn Set.univ (um n) (Gm n) := by
    apply kineticEnergyStrongGradientLimit_smoothHasWeakMomentumGradient
      (um n) (kineticEnergyStrongGradientLimit_mollifySmooth φ₀ hφ₀ u hu
        ⟨r n, hrpos n⟩) (Gm n)
    intro x
    exact hGδ (r n) (hrpos n) x
  have hlocconv (K : Set (GKEK.Phase d)) (hK : IsCompact K) :
      Tendsto (fun n => eLpNorm (fun x => um n x - u x) 2
        (volume.restrict K)) atTop (𝓝 0) := by
    letI instCaLemKineticEnergyStrongGradientLimitNegInvariant :
        (volume : Measure (GKEK.Phase d)).IsNegInvariant := by
      letI instCaLemKineticEnergyStrongGradientLimitPseudoMetrizable :
          TopologicalSpace.PseudoMetrizableSpace (GKEK.Phase d) := inferInstance
      letI instCaLemKineticEnergyStrongGradientLimitInnerRegular :
          (volume : Measure (GKEK.Phase d)).InnerRegular :=
        Measure.instInnerRegularOfPseudoMetrizableSpaceOfSigmaCompactSpaceOfBorelSpaceOfSigmaFinite
          volume
      exact Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular volume
    have hUloc : ∀ K' : Set (GKEK.Phase d), IsCompact K' →
        K' ⊆ (Set.univ : Set (GKEK.Phase d)) →
        MemLp u 2 (volume.restrict K') := by
      intro K' hK' _
      exact huMem K' hK'
    have happrox := kineticEnergyStrongGradientLimit_localApproximateIdentity
      (E := GKEK.Phase d) (F := ℝ) (by norm_num) (by norm_num)
      ⟨Set.univ, isOpen_univ⟩ K hK (subset_univ K) u hUloc η r
      hηsmooth hηnonneg hηunit hηsupport hrpos hrlim
    have hconvEq (n : ℕ) (x : GKEK.Phase d) :
        um n x = ∫ z, η n z * u (x-z) ∂volume := by
      let f : GKEK.Phase d → ℝ := fun z => u (x-z) * η n z
      calc
        GKEK.Internal.Cauchy.phaseMollify φ₀ ⟨r n, hrpos n⟩ u x =
            ∫ y, f (x-y) ∂volume := by
          rw [GKEK.Internal.Cauchy.phaseMollify]
          apply integral_congr_ae
          filter_upwards [] with y
          simp [f, η, mul_comm]
        _ = ∫ z, f z ∂volume := MeasureTheory.integral_sub_left_eq_self f volume x
        _ = ∫ z, η n z * u (x-z) ∂volume := by
          apply integral_congr_ae
          filter_upwards [] with z
          simp [f, mul_comm]
    have happrox' : Tendsto (fun n => eLpNorm
        (fun x => (∫ z, η n z • u (x-z) ∂volume) - u x) 2
          (volume.restrict K)) atTop (𝓝 0) := happrox
    refine happrox'.congr' ?_
    filter_upwards [] with n
    apply eLpNorm_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change (∫ z, η n z • u (x-z) ∂volume) - u x = um n x - u x
      have hpoint : (∫ z, η n z • u (x-z) ∂volume) = um n x := by
        simpa only [smul_eq_mul] using (hconvEq n x).symm
      rw [hpoint]
  have hlocal (n : ℕ) : ∃ H, GKEK.HasWeakMomentumGradientOn
      (kineticEnergyStrongGradientLimit_ball n) u H := by
    let O : Set (GKEK.Phase d) := kineticEnergyStrongGradientLimit_ball (d := d) n
    let K := Metric.closedBall (0 : GKEK.Phase d) ((n : ℝ) + 2)
    have hK : IsCompact K := isCompact_closedBall _ _
    have hOK : O ⊆ K := by
      intro x hx
      apply Metric.mem_closedBall.mpr
      rw [dist_zero_right]
      have hx' : dist x (0 : GKEK.Phase d) < (n : ℝ) + 1 := by
        simpa [O, kineticEnergyStrongGradientLimit_ball] using hx
      change ‖x‖ ≤ (n : ℝ) + 2
      rw [← dist_zero_right]
      linarith
    obtain ⟨C, hC⟩ := henergy K hK
    have hseqBound : ∀ᶠ m in atTop,
        (∫ x in K, ‖Gm m x‖ ^ 2 ∂volume) ≤ C := by
      filter_upwards [hsmall] with m hm
      exact hC (r m) (hrpos m) hm
    exact kineticEnergyStrongGradientLimit_localWeakGradient K O hK isOpen_ball
      hOK u (huMem K hK) um Gm hgradm (hlocconv K hK) ⟨C, hseqBound⟩
  let Gₙ : ℕ → GKEK.Phase d → GKEK.Pos d := fun n => Classical.choose (hlocal n)
  have hGₙ (n : ℕ) : GKEK.HasWeakMomentumGradientOn
      (kineticEnergyStrongGradientLimit_ball n) u (Gₙ n) := Classical.choose_spec (hlocal n)
  have hcompat (k n : ℕ) (hkn : k ≤ n) :
      Gₙ k =ᵐ[volume.restrict (kineticEnergyStrongGradientLimit_ball k)] Gₙ n := by
    have hr : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have hk : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
      linarith
    exact kineticEnergyStrongGradientLimit_weakGradientsAgree
      (Metric.ball_subset_ball hr) (hGₙ k) (hGₙ n)
  let G : GKEK.Phase d → GKEK.Pos d := kineticEnergyStrongGradientLimit_glue Gₙ
  have hcover : (⋃ n : ℕ, kineticEnergyStrongGradientLimit_ball n) =
      (Set.univ : Set (GKEK.Phase d)) := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    exact kineticEnergyStrongGradientLimit_ballCover x
  have hGmeas : AEStronglyMeasurable G (volume.restrict Set.univ) := by
    rw [← hcover, aestronglyMeasurable_iUnion_iff]
    intro n
    exact (hGₙ n).2.1.congr
      (kineticEnergyStrongGradientLimit_glue_ae_on_ball Gₙ hcompat n).symm
  refine ⟨G, isOpen_univ, hGmeas, ?_, ?_, ?_⟩
  · intro K hK hKuniv
    obtain ⟨n, hKn⟩ := kineticEnergyStrongGradientLimit_compact_subset_ball hK
    exact (hGₙ n).2.2.1 K hK hKn
  · intro K hK hKuniv
    obtain ⟨n, hKn⟩ := kineticEnergyStrongGradientLimit_compact_subset_ball hK
    have hGnMem : MemLp (Gₙ n) 2 (volume.restrict K) :=
      (hGₙ n).2.2.2.1 K hK hKn
    have hGlueK : G =ᵐ[volume.restrict K] Gₙ n := by
      apply (ae_restrict_iff' hK.measurableSet).2
      have hGlueBall : ∀ᵐ x ∂volume,
          x ∈ kineticEnergyStrongGradientLimit_ball n → G x = Gₙ n x :=
        (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp
          (kineticEnergyStrongGradientLimit_glue_ae_on_ball Gₙ hcompat n)
      filter_upwards [hGlueBall] with x hx hxK
      exact hx (hKn hxK)
    exact (memLp_congr_ae hGlueK).2 hGnMem
  · intro φ hφ hφuniv i
    obtain ⟨n, hφn⟩ := kineticEnergyStrongGradientLimit_compact_subset_ball hφ.2
    have hpart := kineticEnergyStrongGradientLimit_phaseMomentumPartialIsTest φ hφ i
    have hpartSupport : tsupport (GKEK.phaseMomentumPartial φ i) ⊆ tsupport φ := by
      have hEq : GKEK.phaseMomentumPartial φ i = fun x => fderiv ℝ φ x
          (kineticEnergyStrongGradientLimit_phasePDirection i) := by
        funext x
        rw [kineticEnergyStrongGradientLimit_phaseMomentumPartialEqLineDeriv φ hφ.1 i x]
        exact (hφ.1.differentiable (by norm_num)).differentiableAt.lineDeriv_eq_fderiv
      rw [hEq]
      exact tsupport_fderiv_apply_subset ℝ
        (kineticEnergyStrongGradientLimit_phasePDirection i)
    have hpartBall : tsupport (GKEK.phaseMomentumPartial φ i) ⊆
        kineticEnergyStrongGradientLimit_ball n := hpartSupport.trans hφn
    have hglobalG := (hGₙ n).2.2.2.2 φ hφ hφn i
    have hlocalG : ∫ x in kineticEnergyStrongGradientLimit_ball n,
        G x i * φ x ∂volume = ∫ x in kineticEnergyStrongGradientLimit_ball n,
        Gₙ n x i * φ x ∂volume := by
      have hAE := kineticEnergyStrongGradientLimit_glue_ae_on_ball Gₙ hcompat n
      have hAE' : ∀ᵐ x ∂(volume.restrict (kineticEnergyStrongGradientLimit_ball n)),
          G x i * φ x = Gₙ n x i * φ x := hAE.mono fun x hx => by
        have hcoord : G x i = Gₙ n x i := by
          simpa [G, kineticEnergyStrongGradientLimit_glue] using
            congrArg (fun v : GKEK.Pos d => v i) hx
        rw [hcoord]
      exact setIntegral_congr_ae Metric.isOpen_ball.measurableSet
        ((ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp hAE')
    have hleft : ∫ x, u x * GKEK.phaseMomentumPartial φ i x ∂volume =
        ∫ x in kineticEnergyStrongGradientLimit_ball n,
          u x * GKEK.phaseMomentumPartial φ i x ∂volume := by
      exact kineticEnergyStrongGradientLimit_integral_eq_setIntegral_of_tsupport_subset
        (tsupport_mul_subset_right.trans hpartBall)
    have hGglobal : ∫ x, G x i * φ x ∂volume =
        ∫ x in kineticEnergyStrongGradientLimit_ball n, Gₙ n x i * φ x ∂volume := by
      calc
        _ = ∫ x in kineticEnergyStrongGradientLimit_ball n, G x i * φ x ∂volume := by
          exact kineticEnergyStrongGradientLimit_integral_eq_setIntegral_of_tsupport_subset
            (tsupport_mul_subset_right.trans hφn)
        _ = _ := hlocalG
    calc
      ∫ x in Set.univ, u x * GKEK.phaseMomentumPartial φ i x ∂volume =
          ∫ x in kineticEnergyStrongGradientLimit_ball n,
            u x * GKEK.phaseMomentumPartial φ i x ∂volume := by
              simp only [MeasureTheory.setIntegral_univ]
              exact hleft
      _ = -∫ x in kineticEnergyStrongGradientLimit_ball n,
          Gₙ n x i * φ x ∂volume := hglobalG
      _ = -∫ x in Set.univ, G x i * φ x ∂volume := by
          simp only [MeasureTheory.setIntegral_univ]
          rw [← hGglobal]

set_option linter.style.haveILetI false in
private theorem kineticEnergyStrongGradientLimit_mollifiedGradientsStronglyConverge
    {d : ℕ} (φ₀ : GKEK.Phase d → ℝ)
    (hφ₀ : GKEK.Internal.Cauchy.IsPhaseMollifier φ₀)
    (u : GKEK.Phase d → ℝ) (hu : Continuous u)
    (G : GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn Set.univ u G)
    (Gδ : ℝ → GKEK.Phase d → GKEK.Pos d)
    (hGδ : ∀ δ (hδ : 0 < δ) x, Gδ δ x = GKEK.gradP
      (fun z => GKEK.Internal.Cauchy.phaseMollify φ₀ ⟨δ, hδ⟩ u z.2) (0, x)) :
    ∀ K, IsCompact K → Tendsto
      (fun δ : ℝ => ∫ x in K, ‖Gδ δ x - G x‖ ^ 2 ∂volume)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  intro K hK
  rw [tendsto_iff_seq_tendsto]
  intro δseq hδseq
  have hδseq' := tendsto_nhdsWithin_iff.mp hδseq
  have hδseqZero : Tendsto δseq atTop (𝓝 0) := hδseq'.1
  have hδseqPos : ∀ᶠ n in atTop, 0 < δseq n := hδseq'.2
  let r : ℕ → ℝ := fun n => if 0 < δseq n then δseq n else 1 / ((n : ℝ) + 1)
  have hrpos (n : ℕ) : 0 < r n := by
    dsimp [r]
    split_ifs with h
    · exact h
    · positivity
  have hrEq : r =ᶠ[atTop] δseq := by
    filter_upwards [hδseqPos] with n hn
    simp [r, hn]
  have hrlim : Tendsto r atTop (𝓝 0) := hδseqZero.congr' hrEq.symm
  let η : ℕ → GKEK.Phase d → ℝ := fun n =>
    GKEK.Internal.Cauchy.phaseMollifier φ₀ ⟨r n, hrpos n⟩
  have hηsmooth (n : ℕ) : ContDiff ℝ (∞ : ℕ∞ω) (η n) := by
    simpa [η] using
      ((GKEK.Internal.Cauchy.phaseMollifier_isPhaseTest_and_support φ₀ hφ₀
        ⟨r n, hrpos n⟩).1.1)
  have hηnonneg (n : ℕ) (z : GKEK.Phase d) : 0 ≤ η n z := by
    simp only [η, GKEK.Internal.Cauchy.phaseMollifier]
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr (hrpos n).le) _)
      (hφ₀.2.1 _)
  have hηunit (n : ℕ) : ∫ z, η n z ∂volume = 1 := by
    let a : ℝ := (r n)⁻¹
    have ha : a ≠ 0 := by simp [a, (hrpos n).ne']
    have haPos : 0 < a := by simp [a, hrpos n]
    have hscale := Measure.integral_comp_smul
      (μ := (volume : Measure (GKEK.Phase d))) φ₀ a
    have hfinrank : Module.finrank ℝ (GKEK.Phase d) = 2 * d := by
      calc
        Module.finrank ℝ (GKEK.Phase d) = Module.finrank ℝ (GKEK.Pos d × GKEK.Pos d) :=
          (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).finrank_eq
        _ = Module.finrank ℝ (GKEK.Pos d) + Module.finrank ℝ (GKEK.Pos d) :=
          Module.finrank_prod
        _ = 2 * d := by simp [GKEK.Pos, two_mul]
    have hpower : 0 < a ^ (2 * d) := pow_pos haPos _
    rw [show (∫ z, η n z ∂volume) =
        a ^ (2 * d) * ∫ z, φ₀ (a • z) ∂volume by
          simp [η, GKEK.Internal.Cauchy.phaseMollifier, a, ← integral_const_mul]]
    rw [hscale, hfinrank, hφ₀.2.2.2.2]
    rw [abs_of_pos (inv_pos.mpr hpower)]
    simp only [smul_eq_mul]
    simp [mul_inv_cancel₀ (pow_ne_zero _ ha)]
  have hηsupport (n : ℕ) : tsupport (η n) ⊆ {z : GKEK.Phase d | ‖z‖ ≤ r n} := by
    intro z hz
    have hs : z ∈ Metric.closedBall (0 : GKEK.Phase d) (r n) :=
      (GKEK.Internal.Cauchy.phaseMollifier_isPhaseTest_and_support φ₀ hφ₀
        ⟨r n, hrpos n⟩).2.1 hz
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero] at hs
    exact hs
  have hGlocMem : GKEK.LocallyMemLpOn volume Set.univ G := hG.2.2.2.1
  have hGloc : LocallyIntegrable G volume := by
    apply locallyIntegrableOn_univ.mp
    rw [locallyIntegrableOn_iff isOpen_univ.isLocallyClosed]
    intro K' hK'univ hK'
    have hmem := hGlocMem K' hK' (subset_univ K')
    have hKfinite : volume K' < (∞ : ℝ≥0∞) := hK'.measure_lt_top
    letI instCaLemKineticEnergyStrongGradientLimitKFinite :
        IsFiniteMeasure (volume.restrict K') := ⟨by simpa using hKfinite⟩
    exact hmem.integrable (by norm_num)
  letI instCaLemKineticEnergyStrongGradientLimitNegInvariant :
      (volume : Measure (GKEK.Phase d)).IsNegInvariant := by
    letI instCaLemKineticEnergyStrongGradientLimitPseudoMetrizable :
        TopologicalSpace.PseudoMetrizableSpace
        (GKEK.Phase d) := inferInstance
    letI instCaLemKineticEnergyStrongGradientLimitInnerRegular :
        (volume : Measure (GKEK.Phase d)).InnerRegular :=
      Measure.instInnerRegularOfPseudoMetrizableSpaceOfSigmaCompactSpaceOfBorelSpaceOfSigmaFinite
        volume
    exact Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular volume
  let L : ℝ →L[ℝ] GKEK.Pos d →L[ℝ] GKEK.Pos d :=
    ContinuousLinearMap.lsmul ℝ ℝ
  have hηcontinuous (n : ℕ) : Continuous (η n) := (hηsmooth n).continuous
  have hηcompact (n : ℕ) : HasCompactSupport (η n) := by
    exact (GKEK.Internal.Cauchy.phaseMollifier_isPhaseTest_and_support φ₀ hφ₀
      ⟨r n, hrpos n⟩).1.2
  have hconvExists (n : ℕ) : ConvolutionExists (η n) G L volume :=
    (hηcompact n).convolutionExists_left (L := L) (hηcontinuous n) hGloc
  have hconvInt (n : ℕ) (x : GKEK.Phase d) :
      Integrable (fun z => η n z • G (x-z)) volume := by
    change Integrable (fun z => (ContinuousLinearMap.lsmul ℝ ℝ) (η n z) (G (x-z))) volume
    exact hconvExists n x
  have hconvCoord (n : ℕ) (x : GKEK.Phase d) (i : Fin d) :
      (∫ z, η n z • G (x-z) ∂volume) i =
        ∫ z, η n z * G (x-z) i ∂volume := by
    change (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
        (∫ z, η n z • G (x-z) ∂volume) = _
    rw [← ContinuousLinearMap.integral_comp_comm
      ((EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap) (hconvInt n x)]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by simp
  have hconvEq (n : ℕ) (x : GKEK.Phase d) :
      Gδ (r n) x = ∫ z, η n z • G (x-z) ∂volume := by
    ext i
    calc
      (Gδ (r n) x) i =
          GKEK.gradP (fun z => GKEK.Internal.Cauchy.phaseMollify φ₀
            ⟨r n, hrpos n⟩ u z.2) (0, x) i := by
              exact congrArg (fun H : GKEK.Pos d => H i) (hGδ (r n) (hrpos n) x)
      _ = ∫ z, η n z * G (x-z) i ∂volume := by
        simpa [η] using kineticEnergyStrongGradientLimit_mollifiedGradientAsConvolution
          φ₀ hφ₀ u hu ⟨r n, hrpos n⟩ G hG x i
      _ = (∫ z, η n z • G (x-z) ∂volume) i := (hconvCoord n x i).symm
  have hlocal : Tendsto
      (fun n => eLpNorm
        (fun x => (∫ z, η n z • G (x-z) ∂volume) - G x)
        (2 : ℝ≥0∞) (volume.restrict K)) atTop (𝓝 0) := by
    have hGlocal : ∀ K' : Set (GKEK.Phase d), IsCompact K' →
        K' ⊆ (Set.univ : Set (GKEK.Phase d)) →
        MemLp G (2 : ℝ≥0∞) (volume.restrict K') := by
      intro K' hK' hK'univ
      exact hGlocMem K' hK' hK'univ
    exact kineticEnergyStrongGradientLimit_localApproximateIdentity
      (E := GKEK.Phase d) (F := GKEK.Pos d) (by norm_num) (by norm_num)
      ⟨Set.univ, isOpen_univ⟩ K hK (subset_univ K) G hGlocal η r
      hηsmooth hηnonneg hηunit hηsupport hrpos hrlim
  have hgMem (n : ℕ) : MemLp (fun x => Gδ (r n) x - G x)
      (2 : ℝ≥0∞) (volume.restrict K) := by
    have hgradMem := kineticEnergyStrongGradientLimit_mollifiedGradientLocallyMemLp
      φ₀ hφ₀ u hu ⟨r n, hrpos n⟩ (Gδ (r n)) (hGδ (r n) (hrpos n)) K hK
    exact hgradMem.sub (hGlocMem K hK (subset_univ K))
  have herror : Tendsto
      (fun n => eLpNorm (fun x => Gδ (r n) x - G x)
        (2 : ℝ≥0∞) (volume.restrict K)) atTop (𝓝 0) := by
    refine hlocal.congr' ?_
    filter_upwards [] with n
    apply eLpNorm_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      exact congrArg (fun H : GKEK.Pos d => H - G x) (hconvEq n x).symm
  have henergyEq (n : ℕ) : ∫ x in K, ‖Gδ (r n) x - G x‖ ^ 2 ∂volume =
      (eLpNorm (fun x => Gδ (r n) x - G x)
        (2 : ℝ≥0∞) (volume.restrict K)).toReal ^ 2 := by
    let f : GKEK.Phase d → GKEK.Pos d := fun x => Gδ (r n) x - G x
    have hf := hgMem n
    have hnonneg : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂(volume.restrict K) :=
      integral_nonneg fun x => sq_nonneg _
    have hnorm := hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
    change (∫ x, ‖f x‖ ^ 2 ∂(volume.restrict K)) = _
    rw [hnorm]
    have hnonneg' : 0 ≤ ∫ x in K, ‖Gδ (r n) x - G x‖ ^ (ENNReal.toReal (2 : ℝ≥0∞)) ∂volume := by
      simpa using hnonneg
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnonneg' _)]
    norm_num only [ENNReal.toReal_ofNat]
    simpa [f, one_div] using
      (Real.rpow_inv_natCast_pow (n := 2) hnonneg (by norm_num)).symm
  have hreal : Tendsto
      (fun n => (eLpNorm (fun x => Gδ (r n) x - G x)
        (2 : ℝ≥0∞) (volume.restrict K)).toReal) atTop (𝓝 0) := by
    exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp herror
  have henergy' : Tendsto
      (fun n => ∫ x in K, ‖Gδ (r n) x - G x‖ ^ 2 ∂volume) atTop (𝓝 0) := by
    have hsquare := hreal.pow 2
    have henergy'' := hsquare.congr' (Filter.Eventually.of_forall fun n =>
      (henergyEq n).symm)
    simpa using henergy''
  have henergySeq : Tendsto
      (fun n => ∫ x in K, ‖Gδ (δseq n) x - G x‖ ^ 2 ∂volume) atTop (𝓝 0) := by
    refine henergy'.congr' ?_
    filter_upwards [hδseqPos] with n hn
    have hrn : r n = δseq n := by simp [r, hn]
    rw [hrn]
  simpa [Function.comp_def] using henergySeq

set_option linter.style.longLine false in
set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
/-- The local uniform energy bound and strong local convergence for kinetic mollifications (the
strong gradient limit step in the proof of Lemma (ca:lem:kinetic-energy)). -/
theorem kineticEnergyStrongGradientLimit {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (u : GKEK.Phase d → ℝ) (hu : Continuous u)
    (hbounded : ∃ C, ∀ x, |u x| ≤ C)
    (σ : GKEK.SignedRadonMeasureOn Set.univ)
    (hσ : GKEK.IsFiniteCompactlySupportedSignedRadonMeasureOn σ)
    (heq : GKEK.GibbsWeightedDistributionEquationOn .forward Set.univ U γ ε u σ)
    (φ₀ : GKEK.Phase d → ℝ)
    (hφ₀ : GKEK.Internal.Cauchy.IsPhaseMollifier φ₀)
    (φ : ℝ → GKEK.Phase d → ℝ)
    (hφfixed : ∀ δ (hδ : 0 < δ) x,
      φ δ x = GKEK.Internal.Cauchy.phaseMollifier φ₀ ⟨δ, hδ⟩ x)
    (hφ : ∀ δ, 0 < δ → GKEK.IsPhaseTest (φ δ))
    (hφeven : ∀ δ, 0 < δ → ∀ x, φ δ (-x) = φ δ x)
    (hφunit : ∀ δ, 0 < δ → ∫ x, φ δ x ∂volume = 1)
    (hφsupp : ∀ δ, 0 < δ → tsupport (φ δ) ⊆ Metric.closedBall 0 δ)
    (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (C : ℝ → GKEK.Phase d → ℝ)
    (F : ℝ → GKEK.Phase d → GKEK.Pos d)
    (ν : GKEK.SignedRadonMeasureOn Set.univ)
    (hν : GKEK.IsFiniteCompactlySupportedSignedRadonMeasureOn ν)
    (hνreweight : ∀ ψ, GKEK.IsPhaseTest ψ →
      GKEK.signedRadonPairing σ
        (fun x => ψ x / GKEK.gibbsDensity U ε x) =
      GKEK.signedRadonPairing ν ψ)
    (hCloc : ∀ δ, 0 < δ → δ < δ₀ → ∀ K, IsCompact K →
      IntegrableOn (C δ) K volume)
    (hFloc : ∀ δ, 0 < δ → δ < δ₀ → ∀ K, IsCompact K →
      MemLp (F δ) (2 : ℝ≥0∞) (volume.restrict K))
    (hforce : ∀ δ, 0 < δ → δ < δ₀ → ∀ ψ, GKEK.IsPhaseTest ψ →
      ∫ x, (∫ y, u (x - y) * φ δ y ∂volume) *
          (-GKEK.phaseLebesgueAdjointFor .forward U γ ε ψ x) ∂volume =
        ∫ x, (((∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
            φ δ (x - y.1) ∂ν.positive) -
          (∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
            φ δ (x - y.1) ∂ν.negative)) - C δ x) * ψ x ∂volume -
        ∫ x, inner ℝ (F δ x)
          (GKEK.gradP (fun z => ψ z.2) (0, x)) ∂volume)
    (hCsmall : ∀ K, IsCompact K → Tendsto
      (fun δ => eLpNorm (C δ) 1 (volume.restrict K))
        (nhdsWithin 0 (Ioi 0)) (𝓝 0))
    (hFsmall : ∀ K, IsCompact K → Tendsto
      (fun δ => eLpNorm (F δ) 2 (volume.restrict K))
        (nhdsWithin 0 (Ioi 0)) (𝓝 0))
    (Gδ : ℝ → GKEK.Phase d → GKEK.Pos d)
    (hGδ : ∀ (δ : ℝ) (hδ : 0 < δ) (x : GKEK.Phase d),
      Gδ δ x = GKEK.gradP
        (fun z => GKEK.Internal.Cauchy.phaseMollify φ₀ ⟨δ, hδ⟩ u z.2) (0, x)) :
    (∀ K, IsCompact K → ∃ M, ∀ δ, 0 < δ → δ < δ₀ →
      ∫ x in K, ‖Gδ δ x‖ ^ 2 ∂volume ≤ M) ∧
    ∃ G : GKEK.Phase d → GKEK.Pos d,
      GKEK.HasWeakMomentumGradientOn Set.univ u G ∧
      ∀ K, IsCompact K → MemLp G (2 : ℝ≥0∞) (volume.restrict K) ∧
        Tendsto (fun δ : ℝ => ∫ x in K, ‖Gδ δ x - G x‖ ^ 2 ∂volume)
          (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  obtain ⟨Bu, huBu⟩ := hbounded
  let B : ℝ := max 0 Bu
  have hB : 0 ≤ B := le_max_left _ _
  have huB : ∀ x, |u x| ≤ B := fun x => (huBu x).trans (le_max_right _ _)
  have hmass :=
    GKEK.IsFiniteCompactlySupportedSignedRadonMeasureOn.measure_univ_lt_top ν hν
  let N : ℝ≥0∞ := (ν.positive Set.univ + ν.negative Set.univ) + 1
  have hNtop : N < ⊤ := by
    dsimp [N]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hmass.1, hmass.2⟩, by simp⟩
  have hN : N ≠ ⊤ := ne_of_lt hNtop
  have henergy : ∀ K, IsCompact K → ∃ M, ∀ δ, 0 < δ → δ < δ₀ →
      ∫ x in K, ‖Gδ δ x‖ ^ 2 ∂volume ≤ M := by
    intro K hK
    obtain ⟨χ, hχsmooth, hχrange, hχoneNhd, hχcompact, _hχsupport⟩ :=
      hK.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ (subset_univ K)
    have hχ : GKEK.IsPhaseTest χ := ⟨hχsmooth, hχcompact⟩
    have hχnonneg : ∀ x, 0 ≤ χ x := by
      intro x
      exact (hχrange ⟨x, rfl⟩).1
    have hχone : ∀ x ∈ K, χ x = 1 := by
      intro x hx
      exact (hχoneNhd x hx).self_of_nhds
    let S : Set (GKEK.Phase d) := tsupport χ
    have hS : IsCompact S := by simpa [S] using hχcompact.isCompact
    obtain ⟨Mcut, hcut⟩ :=
      GKEK.Internal.Capacity.kineticGradientLimit_cutoffGradientBound
        hd U hUlip γ ε hγ hε K hK χ hχ hχnonneg hχone B hB N hN
    have hCevent : ∀ᶠ δ in nhdsWithin 0 (Ioi 0),
        eLpNorm (C δ) 1 (volume.restrict S) < 1 :=
      (hCsmall S hS).eventually (Iio_mem_nhds (by norm_num))
    have hFevent : ∀ᶠ δ in nhdsWithin 0 (Ioi 0),
        eLpNorm (F δ) 2 (volume.restrict S) < 1 :=
      (hFsmall S hS).eventually (Iio_mem_nhds (by norm_num))
    have hsmall : ∀ᶠ δ in nhdsWithin 0 (Ioi 0),
        eLpNorm (C δ) 1 (volume.restrict S) < 1 ∧
        eLpNorm (F δ) 2 (volume.restrict S) < 1 := hCevent.and hFevent
    have hsmallSet : {δ : ℝ | eLpNorm (C δ) 1 (volume.restrict S) < 1 ∧
        eLpNorm (F δ) 2 (volume.restrict S) < 1} ∈ nhdsWithin 0 (Ioi 0) := hsmall
    obtain ⟨a, ha, hball⟩ := mem_nhdsWithin_iff.mp hsmallSet
    obtain ⟨D, hDnonneg, hD⟩ :=
      kineticEnergyStrongGradientLimit_scaledKernelDerivativeBound φ₀ hφ₀ a ha
    have hD' : ∀ δ : {δ : ℝ // 0 < δ}, a ≤ δ.1 → δ.1 < δ₀ →
        ∀ x, ‖fderiv ℝ (GKEK.Internal.Cauchy.phaseMollifier φ₀ δ) x‖ ≤ D := by
      intro δ hδa _ x
      exact hD δ hδa x
    obtain ⟨Maway, haway⟩ :=
      GKEK.Internal.Capacity.kineticGradientLimit_mollifiedEnergyAwayFromZero
        φ₀ hφ₀ u hu B huB a δ₀ D hD' K hK
    refine ⟨max Mcut Maway, ?_⟩
    intro δ hδ hδ₀'
    by_cases hsmallδ : δ < a
    · have hδball : δ ∈ Metric.ball (0 : ℝ) a := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hδ]
        exact hsmallδ
      have hnormSmall := hball ⟨hδball, hδ⟩
      let δ' : {δ : ℝ // 0 < δ} := ⟨δ, hδ⟩
      let k : GKEK.Phase d → ℝ := GKEK.Internal.Cauchy.phaseMollifier φ₀ δ'
      let J : GKEK.Phase d → ℝ := fun x =>
        (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k (x-y.1) ∂ν.positive) -
        (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k (x-y.1) ∂ν.negative)
      let r : GKEK.Phase d → ℝ := fun x => J x - C δ x
      let w : GKEK.Phase d → ℝ :=
        GKEK.Internal.Cauchy.phaseMollify φ₀ δ' u
      have hkernel :=
        GKEK.Internal.Cauchy.phaseMollifier_isPhaseTest_and_support φ₀ hφ₀ δ'
      have hkcont : Continuous k := by simpa [k] using hkernel.1.1.continuous
      have hkcompact : HasCompactSupport k := by simpa [k] using hkernel.1.2
      have hknonneg : ∀ x, 0 ≤ k x := by
        intro x
        dsimp [k, GKEK.Internal.Cauchy.phaseMollifier]
        exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hδ.le) _)
          (hφ₀.2.1 _)
      have hkunit : ∫ x, k x ∂volume = 1 := by
        calc
          ∫ x, k x ∂volume = ∫ x, φ δ x ∂volume := by
            apply integral_congr_ae
            filter_upwards with x
            exact (hφfixed δ hδ x).symm
          _ = 1 := hφunit δ hδ
      have hJordan :=
        GKEK.Internal.Capacity.kineticGradientLimit_jordanConvolutionL1
          ν hmass.1 hmass.2 k hkcont hkcompact hknonneg hkunit
      have hJmem : MemLp J 1 volume := by simpa [J] using hJordan.1
      have hJbound : eLpNorm J 1 volume ≤ ν.positive Set.univ + ν.negative Set.univ := by
        simpa [J] using hJordan.2
      have hJrestrict : eLpNorm J 1 (volume.restrict S) ≤
          ν.positive Set.univ + ν.negative Set.univ := by
        exact (eLpNorm_mono_measure J Measure.restrict_le_self).trans hJbound
      have hCnorm : eLpNorm (C δ) 1 (volume.restrict S) ≤ 1 :=
        (le_of_lt hnormSmall.1)
      have hrnorm : eLpNorm r 1 (volume.restrict S) ≤ N := by
        calc
          eLpNorm r 1 (volume.restrict S) ≤
              eLpNorm J 1 (volume.restrict S) +
                eLpNorm (C δ) 1 (volume.restrict S) := by
            change eLpNorm (J - C δ) 1 (volume.restrict S) ≤ _
            exact eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 1)
          _ ≤ (ν.positive Set.univ + ν.negative Set.univ) + 1 :=
            add_le_add hJrestrict hCnorm
          _ = N := rfl
      have hFnorm : eLpNorm (F δ) 2 (volume.restrict S) ≤ 1 :=
        le_of_lt hnormSmall.2
      have hrloc : LocallyIntegrableOn r Set.univ volume := by
        have hJloc : LocallyIntegrableOn J Set.univ volume :=
          (memLp_one_iff_integrable.mp hJmem).locallyIntegrable.locallyIntegrableOn Set.univ
        have hCloc' : LocallyIntegrableOn (C δ) Set.univ volume := by
          rw [locallyIntegrableOn_iff isOpen_univ.isLocallyClosed]
          intro L _hL hL
          exact hCloc δ hδ hδ₀' L hL
        change LocallyIntegrableOn (J - C δ) Set.univ volume
        exact hJloc.sub hCloc'
      letI instKineticStrongGradientLimitNegInvariant :
          (volume : Measure (GKEK.Phase d)).IsNegInvariant := by
        letI instKineticStrongGradientLimitPseudoMetrizable :
            TopologicalSpace.PseudoMetrizableSpace (GKEK.Phase d) := inferInstance
        letI instKineticStrongGradientLimitInnerRegular :
            (volume : Measure (GKEK.Phase d)).InnerRegular :=
          Measure.instInnerRegularOfPseudoMetrizableSpaceOfSigmaCompactSpaceOfBorelSpaceOfSigmaFinite
            volume
        exact Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular volume
      have hconvEq (x : GKEK.Phase d) : w x =
          ∫ y, u (x-y) * φ δ y ∂volume := by
        let f : GKEK.Phase d → ℝ := fun z => u (x-z) * k z
        calc
          w x = ∫ y, f (x-y) ∂volume := by
            change GKEK.Internal.Cauchy.phaseMollify φ₀ δ' u x = _
            rw [GKEK.Internal.Cauchy.phaseMollify]
            apply integral_congr_ae
            filter_upwards with y
            simp [f, k, mul_comm]
          _ = ∫ z, f z ∂volume :=
            MeasureTheory.integral_sub_left_eq_self f volume x
          _ = ∫ y, u (x-y) * φ δ y ∂volume := by
            apply integral_congr_ae
            filter_upwards with y
            change u (x-y) *
              GKEK.Internal.Cauchy.phaseMollifier φ₀ δ' y =
              u (x-y) * φ δ y
            rw [← hφfixed δ hδ y]
      have hforceδ : ∀ ψ, GKEK.IsPhaseTest ψ →
          ∫ x, w x *
              (-GKEK.phaseLebesgueAdjointFor .forward U γ ε ψ x) ∂volume =
            ∫ x, r x * ψ x ∂volume -
              ∫ x, inner ℝ (F δ x)
                (GKEK.gradP (fun z => ψ z.2) (0,x)) ∂volume := by
        intro ψ hψ
        have hgiven := hforce δ hδ hδ₀' ψ hψ
        have hleft : ∫ x, w x *
            (-GKEK.phaseLebesgueAdjointFor .forward U γ ε ψ x) ∂volume =
          ∫ x, (∫ y, u (x-y) * φ δ y ∂volume) *
            (-GKEK.phaseLebesgueAdjointFor .forward U γ ε ψ x) ∂volume := by
          apply integral_congr_ae
          filter_upwards with x
          rw [hconvEq x]
        have hright : ∫ x,
            (((∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
              φ δ (x-y.1) ∂ν.positive) -
            (∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
              φ δ (x-y.1) ∂ν.negative)) - C δ x) * ψ x ∂volume =
              ∫ x, r x * ψ x ∂volume := by
          apply integral_congr_ae
          filter_upwards with x
          simp [r, J, k, δ', hφfixed δ hδ]
        rw [← hleft, hright] at hgiven
        exact hgiven
      have hFcompact : ∀ L, IsCompact L →
          MemLp (F δ) 2 (volume.restrict L) := by
        intro L hL
        exact hFloc δ hδ hδ₀' L hL
      have hweak := kineticEnergyStrongGradientLimit_smoothWeakEquation
        U hUlip γ ε hγ hε w
        (kineticEnergyStrongGradientLimit_mollifySmooth φ₀ hφ₀ u hu δ')
        r hrloc (F δ) hFcompact hforceδ
      have hwB : ∀ x ∈ tsupport χ, |w x| ≤ B := by
        intro x _
        exact kineticEnergyStrongGradientLimit_mollifyBound φ₀ hφ₀ δ' u hu B huB x
      have hbound := hcut w
        (kineticEnergyStrongGradientLimit_mollifySmooth φ₀ hφ₀ u hu δ')
        hwB r hrloc hrnorm (F δ) hFcompact hFnorm hweak
      have hGdeq : ∀ x, Gδ δ x = GKEK.gradP (fun z => w z.2) (0,x) := by
        intro x
        simpa [w] using hGδ δ hδ x
      have hbound' :
          (∫ x in K, ‖Gδ δ x‖ ^ 2 ∂volume) ≤ Mcut := by
        calc
          ∫ x in K, ‖Gδ δ x‖ ^ 2 ∂volume =
              ∫ x in K, ‖GKEK.gradP (fun z => w z.2) (0,x)‖ ^ 2 ∂volume := by
            apply setIntegral_congr_ae hK.measurableSet
            exact Filter.Eventually.of_forall fun x hx => by rw [hGdeq x]
          _ ≤ Mcut := hbound
      exact hbound'.trans (le_max_left _ _)
    · have hδa : a ≤ δ := le_of_not_gt hsmallδ
      have hbound := haway ⟨δ, hδ⟩ hδa hδ₀'
      have hGdeq : ∀ x, Gδ δ x = GKEK.gradP
          (fun z => GKEK.Internal.Cauchy.phaseMollify φ₀ ⟨δ, hδ⟩ u z.2) (0,x) :=
        hGδ δ hδ
      have hbound' :
          (∫ x in K, ‖Gδ δ x‖ ^ 2 ∂volume) ≤ Maway := by
        calc
          ∫ x in K, ‖Gδ δ x‖ ^ 2 ∂volume =
              ∫ x in K,
                ‖GKEK.gradP
                  (fun z => GKEK.Internal.Cauchy.phaseMollify φ₀ ⟨δ, hδ⟩ u z.2)
                  (0,x)‖ ^ 2 ∂volume := by
            apply setIntegral_congr_ae hK.measurableSet
            exact Filter.Eventually.of_forall fun x hx => by rw [hGdeq x]
          _ ≤ Maway := hbound
      exact hbound'.trans (le_max_right _ _)
  refine ⟨henergy, ?_⟩
  obtain ⟨G, hG⟩ :=
    kineticEnergyStrongGradientLimit_globalWeakGradient_of_energyBound
      φ₀ hφ₀ u hu δ₀ hδ₀ Gδ hGδ henergy
  refine ⟨G, hG, ?_⟩
  intro K hK
  refine ⟨(hG.2.2.2.1) K hK (subset_univ _), ?_⟩
  exact kineticEnergyStrongGradientLimit_mollifiedGradientsStronglyConverge
    φ₀ hφ₀ u hu G hG Gδ hGδ K hK

end GKEK.Internal.Capacity

end
