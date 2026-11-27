/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqLocalPairing.WeakMomentumOfSmoothSlices
public import GeometricKineticEK.Helper.Cauchy.LcLemChainFullSlabConvergence.PhaseMollifierGradientFormula
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.LocalL1

/-!
# Weak momentum gradients of stationary phase mollifications
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace GKEK.Internal.Cauchy

private theorem localPairing_continuousLocallyMemLp {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Phase d → E) (hf : Continuous f) :
    LocallyMemLpOn volume Set.univ f := by
  intro K hK hKsub
  obtain ⟨C, hC⟩ := hK.bddAbove_image (f := fun x => ‖f x‖) hf.continuousOn.norm
  let instCauchyLocalPairingMollifiedMomentumFiniteRestrict :
      IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  have hbound : ∀ᵐ x ∂(volume.restrict K), ‖f x‖ ≤ C := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hC ⟨x, hx, rfl⟩
  exact MemLp.of_bound (hf.aestronglyMeasurable.restrict) C hbound

private theorem localPairing_gradP_eq_momentumProjection {d : ℕ}
    (f : Phase d → ℝ) (hf : ContDiff ℝ 1 f) (x : Phase d) :
    gradP (fun z => f z.2) (0, x) = Phase.p (gradient f x) := by
  ext i
  have hsplit := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
    f hf x 0 (EuclideanSpace.single i 1)
  have hfd : fderiv ℝ f x (Phase.mk 0 (EuclideanSpace.single i 1)) =
      inner ℝ (EuclideanSpace.single i 1) (gradP (fun z => f z.2) (0, x)) := by
    simpa using hsplit
  calc
    (gradP (fun z => f z.2) (0, x)) i =
        inner ℝ (EuclideanSpace.single i 1) (gradP (fun z => f z.2) (0, x)) := by
          rw [EuclideanSpace.inner_single_left]
          simp
    _ = fderiv ℝ f x (Phase.mk 0 (EuclideanSpace.single i 1)) := hfd.symm
    _ = inner ℝ (Phase.mk 0 (EuclideanSpace.single i 1)) (gradient f x) := by
          rw [real_inner_comm]
          exact inner_gradient_left.symm
    _ = inner ℝ (EuclideanSpace.single i 1) (Phase.p (gradient f x)) := by
          change inner ℝ (WithLp.toLp 2 (0, EuclideanSpace.single i 1))
            (gradient f x) = _
          rw [WithLp.prod_inner_apply]
          simp [Phase.p]
    _ = (Phase.p (gradient f x)) i := by
          rw [EuclideanSpace.inner_single_left]
          simp

private theorem localPairing_mollifiedGradContinuous {d : ℕ}
    (a : Phase d → ℝ) (ha : ContDiff ℝ ∞ a) :
    Continuous (fun x => gradP (fun z => a z.2) (0, x)) := by
  have hgradient : Continuous (gradient a) := by
    change Continuous ((InnerProductSpace.toDual ℝ (Phase d)).symm ∘ fderiv ℝ a)
    exact (InnerProductSpace.toDual ℝ (Phase d)).symm.continuous.comp
      (ha.continuous_fderiv (by norm_num))
  have hp : Continuous (Phase.p : Phase d → Pos d) := by
    change Continuous ((Prod.snd : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
    exact continuous_snd.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
  have heq : (fun x => gradP (fun z => a z.2) (0, x)) =
      fun x => Phase.p (gradient a x) := by
    funext x
    exact localPairing_gradP_eq_momentumProjection a (ha.of_le (by norm_num)) x
  rw [heq]
  exact hp.comp hgradient

/-- A step in the proof of equation (ca:eq:local-pairing): phase mollification preserves the
specified weak momentum gradient and its convolution formula. -/
theorem localPairing_mollifiedMomentum {d : ℕ}
    (u : Phase d → ℝ) (G : Phase d → Pos d)
    (hG : HasWeakMomentumGradientOn Set.univ u G)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {s : ℝ // 0 < s}) :
    let a : Phase d → ℝ := phaseMollify φ δ u
    let A : Phase d → Pos d := fun x => gradP (fun z => a z.2) (0, x)
    ContDiff ℝ ∞ a ∧ HasWeakMomentumGradientOn Set.univ a A ∧
      ∀ x, A x = ∫ y, phaseMollifier φ δ (x - y) • G y ∂volume := by
  dsimp only
  let a : Phase d → ℝ := phaseMollify φ δ u
  let A : Phase d → Pos d := fun x => gradP (fun z => a z.2) (0, x)
  have huLocOn : LocallyIntegrableOn u Set.univ volume :=
    locallyIntegrableOn_of_locallyMemLpOn volume Set.univ isOpen_univ u hG.2.2.1
  have huLoc : LocallyIntegrable u volume := locallyIntegrableOn_univ.mp huLocOn
  have hGLocOn : LocallyIntegrableOn G Set.univ volume :=
    locallyIntegrableOn_of_locallyMemLpOn volume Set.univ isOpen_univ G hG.2.2.2.1
  have hGLoc : LocallyIntegrable G volume := locallyIntegrableOn_univ.mp hGLocOn
  have hformula := lionsPhaseMollifyGradPFormula u huLoc φ hφ δ
  have haSmooth : ContDiff ℝ ∞ a := by
    simpa [a] using hformula.1
  have haLocLp : LocallyMemLpOn volume Set.univ a :=
    localPairing_continuousLocallyMemLp a haSmooth.continuous
  have hAcontinuous : Continuous A := by
    simpa [A] using localPairing_mollifiedGradContinuous a haSmooth
  have hALocLp : LocallyMemLpOn volume Set.univ A :=
    localPairing_continuousLocallyMemLp A hAcontinuous
  have hsmooth : ∀ x : Phase d,
      DifferentiableAt ℝ (fun p : Pos d => a (Phase.mk x.q p)) x.p := by
    intro x
    apply ((haSmooth.differentiable (by norm_num)).differentiableAt).comp x.p
    change DifferentiableAt ℝ (fun p : Pos d => WithLp.toLp 2 (x.q, p)) x.p
    exact ((WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)).of_le
      (by norm_num : (1 : ℕ∞ω) ≤ ∞)).differentiable (by norm_num) |>.differentiableAt
  have hphaseWeak := localPairing_weakMomentum_of_smoothSlices a haLocLp hALocLp hsmooth
  have hAweak : HasWeakMomentumGradientOn Set.univ a A := by
    refine ⟨isOpen_univ, hAcontinuous.aestronglyMeasurable, haLocLp, hALocLp, ?_⟩
    intro ψ hψ hψsupp i
    simpa [Measure.restrict_univ] using hphaseWeak ψ hψ i
  refine ⟨haSmooth, hAweak, ?_⟩
  intro x
  let κ : Phase d → ℝ := fun y => phaseMollifier φ δ (x - y)
  have hkernel := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hκSmooth : ContDiff ℝ ∞ κ := by
    exact hkernel.1.1.comp (by fun_prop)
  have hκCompact : HasCompactSupport κ := by
    have hκeq : κ = phaseMollifier φ δ ∘ Equiv.subLeft x := by
      funext y
      rfl
    rw [hκeq]
    exact hkernel.1.2.comp_homeomorph (Homeomorph.subLeft x)
  have hκTest : IsPhaseTest κ := ⟨hκSmooth, hκCompact⟩
  have hweak' (i : Fin d) :
      ∫ y, u y * phaseMomentumPartial κ i y ∂volume =
        -(∫ y, G y i * κ y ∂volume) := by
    simpa [Measure.restrict_univ] using
      hG.2.2.2.2 κ hκTest (Set.subset_univ _) i
  have hAi (i : Fin d) : A x i = ∫ y, κ y * G y i ∂volume := by
    have hformula_i : A x i =
        -(∫ y, u y * phaseMomentumPartial κ i y ∂volume) := by
      simpa [A, a, κ] using hformula.2 x i
    rw [hformula_i, hweak' i]
    simp only [neg_neg]
    apply integral_congr_ae
    filter_upwards with y
    ring
  have hkernelInt : Integrable (fun y => κ y • G y) volume :=
    hGLoc.integrable_smul_left_of_hasCompactSupport hκSmooth.continuous hκCompact
  have hkernelIntCoord (i : Fin d) :
      (∫ y, κ y • G y ∂volume) i = ∫ y, κ y * G y i ∂volume := by
    change (EuclideanSpace.proj i) (∫ y, κ y • G y ∂volume) = _
    rw [← (EuclideanSpace.proj i).integral_comp_comm hkernelInt]
    congr 1
  ext i
  rw [hAi i, (hkernelIntCoord i).symm]

end GKEK.Internal.Cauchy

end
