/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

import GeometricKineticEK.Helper.Cauchy.CaEqKineticCommutator
import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.LocalL1
import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyLocalSliceConvolution
import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyTimeProductLocallyMemLp
import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyUnitTimeProjection
import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport

/-!
# Local `L²` membership of the kinetic commutator
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cauchy

private theorem localPairing_gradient_neg_comp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x : E) :
    gradient (fun y => f (-y)) x = -gradient f (-x) := by
  have hfun : (fun y : E => f (-y)) = fun y => f ((-1 : ℝ) • y) := by
    funext y
    simp
  rw [hfun, gradient, gradient, fderiv_comp_smul]
  simp

private theorem localPairing_linearDrift_smul {d : ℕ}
    (direction : KineticOperatorDirection) (γ c : ℝ) (x : Phase d) :
    linearDrift direction γ (c • x) = c • linearDrift direction γ x := by
  cases direction <;> simp only [linearDrift, GKEK.Phase.p, GKEK.Phase.mk]
  all_goals rw [← WithLp.toLp_smul]
  all_goals apply congrArg (WithLp.toLp 2)
  all_goals ext <;> simp [smul_smul, mul_comm, mul_assoc]

private theorem localPairing_commutatorKernel_even {d : ℕ}
    (direction : KineticOperatorDirection) (γ : ℝ) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {s : ℝ // 0 < s}) (x : Phase d) :
    commutatorKernel direction γ φ δ (-x) = commutatorKernel direction γ φ δ x := by
  have hmoll :=
    (phaseMollifier_isPhaseTest_and_support φ hφ δ).2.2
  have hmollFun : (fun y : Phase d => phaseMollifier φ δ (-y)) =
      phaseMollifier φ δ := funext hmoll
  have hgrad : gradient (phaseMollifier φ δ) (-x) =
      -gradient (phaseMollifier φ δ) x := by
    have h := localPairing_gradient_neg_comp (phaseMollifier φ δ) x
    rw [hmollFun] at h
    simpa using (congrArg Neg.neg h).symm
  have hlin : linearDrift direction γ (-x) = -linearDrift direction γ x := by
    rw [show -x = (-1 : ℝ) • x by simp, localPairing_linearDrift_smul]
    simp
  change
      inner ℝ (linearDrift direction γ (-x)) (gradient (phaseMollifier φ δ) (-x)) -
          γ * (d : ℝ) * phaseMollifier φ δ (-x) =
        inner ℝ (linearDrift direction γ x) (gradient (phaseMollifier φ δ) x) -
          γ * (d : ℝ) * phaseMollifier φ δ x
  rw [hlin, hgrad, hmoll]
  simp

private theorem localPairing_commutatorKernel_contDiff {d : ℕ}
    (direction : KineticOperatorDirection) (γ : ℝ) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {s : ℝ // 0 < s}) :
    ContDiff ℝ ∞ (commutatorKernel direction γ φ δ) := by
  have hmoll : ContDiff ℝ ∞ (phaseMollifier φ δ) :=
    (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.1
  have hgrad : ContDiff ℝ ∞ (gradient (phaseMollifier φ δ)) := by
    change ContDiff ℝ ∞
      ((InnerProductSpace.toDual ℝ (Phase d)).symm ∘
        fderiv ℝ (phaseMollifier φ δ))
    exact (InnerProductSpace.toDual ℝ (Phase d)).symm.contDiff.comp
      (hmoll.fderiv_right (by simp))
  have hmk : ContDiff ℝ ∞ (fun z : Pos d × Pos d => Phase.mk z.1 z.2) := by
    change ContDiff ℝ ∞
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm)
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm.contDiff
  have hp : ContDiff ℝ ∞ (fun x : Phase d => x.p) := by
    change ContDiff ℝ ∞ (WithLp.sndL 2 ℝ (Pos d) (Pos d))
    exact (WithLp.sndL 2 ℝ (Pos d) (Pos d)).contDiff
  have hlin : ContDiff ℝ ∞ (linearDrift direction γ : Phase d → Phase d) := by
    unfold linearDrift
    cases direction with
    | forward =>
        change ContDiff ℝ ∞ (fun x : Phase d => Phase.mk x.p ((-γ) • x.p))
        exact hmk.comp (hp.prodMk (hp.const_smul (-γ)))
    | adjoint =>
        change ContDiff ℝ ∞ (fun x : Phase d => Phase.mk (-x.p) ((-γ) • x.p))
        exact hmk.comp (hp.neg.prodMk (hp.const_smul (-γ)))
  change ContDiff ℝ ∞ (fun x : Phase d =>
    inner ℝ (linearDrift direction γ x) (gradient (phaseMollifier φ δ) x) -
      γ * (d : ℝ) * phaseMollifier φ δ x)
  exact (ContDiff.inner ℝ hlin hgrad).sub ((contDiff_const.mul contDiff_const).mul hmoll)

private theorem localPairing_commutator_eq_kernelConvolution {d : ℕ}
    (direction : KineticOperatorDirection) (γ : ℝ) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {s : ℝ // 0 < s})
    (u : Phase d → ℝ) (huLocInt : LocallyIntegrableOn u Set.univ volume)
    (x : Phase d) :
    commutator (fun z : ℝ × Phase d => u z.2) direction γ φ δ 0 x =
      ∫ y, commutatorKernel direction γ φ δ (x-y) * u y ∂volume := by
  let k : Phase d → ℝ := commutatorKernel direction γ φ δ
  let B : Set (Phase d) := Metric.closedBall x δ.1
  have hB : IsCompact B := isCompact_closedBall x δ.1
  have hkCont : Continuous k :=
    (localPairing_commutatorKernel_contDiff direction γ φ hφ δ).continuous
  have hkSupport : tsupport k ⊆ Metric.closedBall 0 δ.1 := by
    simpa only [k] using commutatorKernel_support direction γ φ hφ δ
  have hkShiftCont : Continuous (fun y : Phase d => k (x-y)) :=
    hkCont.comp (continuous_const.sub continuous_id)
  have hkShiftSupport : tsupport (fun y : Phase d => k (x-y)) ⊆ B := by
    change closure (Function.support (fun y : Phase d => k (x-y))) ⊆ B
    apply closure_minimal _ hB.isClosed
    intro y hy
    have hyk : k (x-y) ≠ 0 := Function.mem_support.mp hy
    have hts : x-y ∈ tsupport k := subset_tsupport k hyk
    have hnorm : ‖x-y‖ ≤ δ.1 := by
      simpa only [dist_zero_right] using Metric.mem_closedBall.mp (hkSupport hts)
    change dist y x ≤ δ.1
    rw [dist_eq_norm]
    simpa [norm_sub_rev] using hnorm
  have hkShiftCompact : HasCompactSupport (fun y : Phase d => k (x-y)) := by
    change IsCompact (tsupport (fun y : Phase d => k (x-y)))
    exact hB.of_isClosed_subset (isClosed_tsupport _) hkShiftSupport
  have huB : IntegrableOn u B volume :=
    huLocInt.integrableOn_compact_subset (subset_univ B) hB
  have hprodOn : IntegrableOn (fun y : Phase d => u y * k (x-y)) B volume :=
    huB.mul_continuousOn hkShiftCont.continuousOn hB
  have hprodIndicator : Integrable (B.indicator (fun y : Phase d => u y * k (x-y))) volume :=
    hprodOn.integrable_indicator hB.measurableSet
  have hkZeroOutside : ∀ y ∉ B, k (x-y) = 0 := by
    intro y hyB
    by_contra hyk
    have hts : x-y ∈ tsupport k := subset_tsupport k (Function.mem_support.mpr hyk)
    have hnorm : ‖x-y‖ ≤ δ.1 := by
      simpa only [dist_zero_right] using Metric.mem_closedBall.mp (hkSupport hts)
    have hyBall : y ∈ Metric.closedBall x δ.1 := by
      change dist y x ≤ δ.1
      rw [dist_eq_norm]
      simpa [norm_sub_rev] using hnorm
    exact hyB hyBall
  have hprodEq : (fun y : Phase d => u y * k (x-y)) =
      B.indicator (fun y => u y * k (x-y)) := by
    funext y
    by_cases hy : y ∈ B
    · simp [hy]
    · simp [hy, hkZeroOutside y hy]
  have hfirst : Integrable (fun y : Phase d => u y * k (x-y)) volume := by
    rw [hprodEq]
    exact hprodIndicator
  have hsecond : Integrable (fun y : Phase d => u x * k (x-y)) volume :=
    hkShiftCont.integrable_of_hasCompactSupport hkShiftCompact |>.const_mul (u x)
  have hmean : ∫ y, k (x-y) ∂volume = 0 := by
    calc
      ∫ y, k (x-y) ∂volume = ∫ y, k (y-x) ∂volume := by
        apply integral_congr_ae
        filter_upwards with y
        calc
          k (x-y) = k (-(y-x)) := congrArg k (by abel)
          _ = k (y-x) := localPairing_commutatorKernel_even direction γ φ hφ δ (y-x)
      _ = ∫ y, k y ∂volume := integral_sub_right_eq_self k x
      _ = 0 := commutatorKernel_meanZero direction γ φ hφ δ
  calc
    commutator (fun z : ℝ × Phase d => u z.2) direction γ φ δ 0 x =
        ∫ y, (u y-u x) * k (x-y) ∂volume := rfl
    _ = ∫ y, u y * k (x-y) - u x * k (x-y) ∂volume := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by ring
    _ = (∫ y, u y * k (x-y) ∂volume) - ∫ y, u x * k (x-y) ∂volume :=
      integral_sub hfirst hsecond
    _ = ∫ y, u y * k (x-y) ∂volume := by
      rw [integral_const_mul, hmean]
      simp
    _ = ∫ y, k (x-y) * u y ∂volume := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by ring
    _ = ∫ y, commutatorKernel direction γ φ δ (x-y) * u y ∂volume := rfl

/-- A step in the proof of equation (ca:eq:local-pairing); the constant-time kinetic commutator is
locally square-integrable. -/
theorem localPairing_commutatorLocallyMemLp {d : ℕ}
    (direction : KineticOperatorDirection) (γ : ℝ) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {s : ℝ // 0 < s})
    (u : Phase d → ℝ) (hu : LocallyMemLpOn volume Set.univ u) :
    LocallyMemLpOn volume Set.univ
      (fun x => commutator (fun z : ℝ × Phase d => u z.2) direction γ φ δ 0 x) := by
  intro K hK hKuniv
  have huLocInt : LocallyIntegrableOn u Set.univ volume :=
    locallyIntegrableOn_of_locallyMemLpOn volume Set.univ isOpen_univ u hu
  let f : ℝ × Phase d → ℝ := fun z => u z.2
  have hf : LocallyMemLpOn (volume.prod volume) (Set.univ ×ˢ Set.univ) f := by
    have htime : LocallyMemLpOn volume (Set.univ ×ˢ Set.univ)
        (fun z : ℝ × Phase d => (1 : ℝ) • u z.2) :=
      (forceEnergyTimeProductLocallyMemLp Set.univ u (fun _ => (1 : ℝ))
        continuous_const ⟨0, by norm_num⟩).mp hu
    intro S hS hSD
    have htimeS := htime S hS hSD
    simpa only [one_smul, Measure.volume_eq_prod] using htimeS
  let Ksp : Set (ℝ × Phase d) := Icc (0 : ℝ) 1 ×ˢ K
  have hKsp : IsCompact Ksp := by
    dsimp [Ksp]
    exact isCompact_Icc.prod hK
  have hkernelSmooth : ContDiff ℝ ∞ (commutatorKernel direction γ φ δ) :=
    localPairing_commutatorKernel_contDiff direction γ φ hφ δ
  have hkernelSupport : tsupport (commutatorKernel direction γ φ δ) ⊆
      Metric.closedBall 0 δ.1 := commutatorKernel_support direction γ φ hφ δ
  have hDopen : IsOpen ((Set.univ : Set ℝ) ×ˢ (Set.univ : Set (Phase d))) :=
    (isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod
      (isOpen_univ : IsOpen (Set.univ : Set (Phase d)))
  have hconvL2 : MemLp
      (fun z : ℝ × Phase d =>
        ∫ y, commutatorKernel direction γ φ δ (z.2-y) * u y ∂volume)
      2 ((volume.prod volume).restrict Ksp) := by
    have hconv := forceEnergyLocalSliceConvolution
      (Set.univ ×ˢ Set.univ) hDopen Ksp hKsp δ.1
      (by
        intro z hz y hy
        exact ⟨mem_univ z.1, mem_univ y⟩)
      f hf (commutatorKernel direction γ φ δ) hkernelSmooth hkernelSupport
    have hconvL2' := hconv.1
    change MemLp
      (fun z : ℝ × Phase d => ∫ y,
        commutatorKernel direction γ φ δ (z.2-y) • f (z.1,y) ∂volume)
      2 ((volume.prod volume).restrict Ksp) at hconvL2'
    simpa only [f, smul_eq_mul] using hconvL2'
  let c : Phase d → ℝ := fun x =>
    ∫ y, commutatorKernel direction γ φ δ (x-y) * u y ∂volume
  have hcSp : MemLp (fun z : ℝ × Phase d => c z.2) 2
      ((volume.prod volume).restrict Ksp) := by
    simpa only [c] using hconvL2
  let μT : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let μX : Measure (Phase d) := volume.restrict K
  have hmeasure : μT.prod μX = (volume.prod volume).restrict Ksp := by
    dsimp [μT, μX, Ksp]
    rw [Measure.prod_restrict]
  have hcSp' : MemLp (fun z : ℝ × Phase d => c z.2) 2 (μT.prod μX) := by
    rw [hmeasure]
    exact hcSp
  have htimePos : 0 < μT Set.univ := by
    simp [μT, Real.volume_Icc]
  have htimeNe : μT ≠ 0 := by
    intro hzero
    have hzero' := congrArg (fun μ : Measure ℝ => μ Set.univ) hzero
    exact (ne_of_gt htimePos) hzero'
  have hcAEM : AEStronglyMeasurable c μX := hcSp'.aestronglyMeasurable.of_comp_snd htimeNe
  have hprojection : MeasurePreserving Prod.snd (μT.prod μX) μX := by
    rw [hmeasure]
    exact forceEnergyUnitTimeProjection K hK.measurableSet
  have hnorm : eLpNorm (fun z : ℝ × Phase d => c z.2) 2 (μT.prod μX) =
      eLpNorm c 2 μX := MeasureTheory.eLpNorm_comp_measurePreserving hcAEM hprojection
  have hc : MemLp c 2 (volume.restrict K) := by
    rw [memLp_iff, ← hnorm]
    exact hcSp'.eLpNorm_lt_top
  have hcommEq :
      (fun x => commutator (fun z : ℝ × Phase d => u z.2) direction γ φ δ 0 x) =ᵐ[
        volume.restrict K] c :=
    Filter.Eventually.of_forall fun x =>
      localPairing_commutator_eq_kernelConvolution direction γ φ hφ δ u huLocInt x
  exact (memLp_congr_ae hcommEq).2 hc

end GKEK.Internal.Cauchy
