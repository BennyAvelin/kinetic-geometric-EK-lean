/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCommutator
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.PhaseInterior
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleMollifiedChain.CompactLp
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleMollifiedChain.CompactSlices

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Measure.Haar.Prod

/-!
# Local `L²` control of the mollified scalar source
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Pointwise

namespace GKEK.Internal.Cauchy

private instance instCauchyLocalChainScalarSourcePhaseHaar {d : ℕ} :
    Measure.IsAddHaarMeasure (volume : Measure (Phase d)) := by
  have hmp : MeasurePreserving (WithLp.toLp 2) (volume.prod volume)
      (volume : Measure (WithLp 2 (Pos d × Pos d))) := by
    change MeasurePreserving (WithLp.toLp 2)
      (volume : Measure (Pos d × Pos d)) volume
    simpa only [← Measure.volume_eq_prod] using
      (WithLp.volume_preserving_toLp (Pos d) (Pos d))
  rw [← hmp.map_eq]
  exact ContinuousLinearEquiv.isAddHaarMeasure_map
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm)
    (volume.prod volume)

private instance instCauchyLocalChainScalarSourcePhaseNegInvariant {d : ℕ} :
    Measure.IsNegInvariant (volume : Measure (Phase d)) := by
  refine ⟨?_⟩
  change Measure.map Neg.neg (volume : Measure (Phase d)) = volume
  have hmap := Measure.map_addHaar_smul (volume : Measure (Phase d))
    (r := -1) (by norm_num)
  have hfun : (fun x : Phase d => (-1 : ℝ) • x) = Neg.neg := by
    funext x
    simp
  rw [← hfun, hmap]
  simp

private theorem localChainScalarSource_linearDriftContinuous {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ) :
    Continuous (linearDrift direction γ : Phase d → Phase d) := by
  have hmk : Continuous (fun z : Pos d × Pos d => Phase.mk z.1 z.2) := by
    change Continuous ((WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm)
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm.continuous
  have hp : Continuous (fun x : Phase d => x.p) := by
    change Continuous (WithLp.snd (p := (2 : ℝ≥0∞)) (α := Pos d) (β := Pos d))
    exact WithLp.continuous_snd 2 (Pos d) (Pos d)
  cases direction with
  | forward =>
      change Continuous (fun x : Phase d => Phase.mk x.p ((-γ) • x.p))
      exact hmk.comp (hp.prodMk (hp.const_smul (-γ)))
  | adjoint =>
      change Continuous (fun x : Phase d => Phase.mk (-x.p) ((-γ) • x.p))
      exact hmk.comp (hp.neg.prodMk (hp.const_smul (-γ)))

private theorem localChainScalarSourceKernelContinuous {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    Continuous (commutatorKernel direction γ φ δ) := by
  let ρ : Phase d → ℝ := phaseMollifier φ δ
  have hρ : ContDiff ℝ ∞ ρ :=
    (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.1
  have hgrad : Continuous (gradient ρ) := by
    change Continuous ((InnerProductSpace.toDual ℝ (Phase d)).symm ∘ fderiv ℝ ρ)
    exact (InnerProductSpace.toDual ℝ (Phase d)).symm.continuous.comp
      (hρ.continuous_fderiv (by simp))
  have hdrift := localChainScalarSource_linearDriftContinuous (d := d) direction γ
  unfold commutatorKernel linearDriftDerivative
  change Continuous (fun x : Phase d =>
    inner ℝ (linearDrift direction γ x) (gradient ρ x) - γ * (d : ℝ) * ρ x)
  exact (continuous_inner.comp (hdrift.prodMk hgrad)).sub
    ((continuous_const.mul continuous_const).mul hρ.continuous)

private theorem localChainScalarConvolutionBound {d : ℕ}
    (f k : Phase d → ℝ) (C : ℝ)
    (hk : Continuous k) (hkb : ∀ x, ‖k x‖ ≤ C)
    (hf : Integrable f volume) (x : Phase d) :
    ‖∫ y, f y * k (x-y) ∂volume‖ ≤ C * ∫ y, ‖f y‖ ∂volume := by
  have hshift : Continuous (fun y : Phase d => k (x-y)) :=
    hk.comp (continuous_const.sub continuous_id)
  have hint : Integrable (fun y : Phase d => f y * k (x-y)) volume := by
    apply hf.mul_bdd
    · exact hshift.aestronglyMeasurable
    · filter_upwards with y
      simpa using hkb (x-y)
  have habs : ∫ y, |f y * k (x-y)| ∂volume ≤
      ∫ y, C * ‖f y‖ ∂volume :=
    integral_mono_ae hint.abs (hf.norm.const_mul C) <| ae_of_all _ fun y => by
      calc
        |f y * k (x-y)| = |f y| * |k (x-y)| := abs_mul _ _
        _ ≤ ‖f y‖ * C :=
          mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hkb (x-y))
            (abs_nonneg _)
        _ = C * ‖f y‖ := by ring
  calc
    ‖∫ y, f y * k (x-y) ∂volume‖ = |∫ y, f y * k (x-y) ∂volume| := by
      rw [Real.norm_eq_abs]
    _ ≤ ∫ y, |f y * k (x-y)| ∂volume := abs_integral_le_integral_abs
    _ ≤ ∫ y, C * ‖f y‖ ∂volume := habs
    _ = C * ∫ y, ‖f y‖ ∂volume := by rw [integral_const_mul]

private theorem localChainScalarKernelZeroOutside {d : ℕ}
    (P X : Set (Phase d)) (δ : {δ : ℝ // 0 < δ}) (x y : Phase d)
    (hx : x ∈ X) (hXP : X + Metric.closedBall (0 : Phase d) δ.1 ⊆ P)
    (k : Phase d → ℝ) (hk : tsupport k ⊆ Metric.closedBall (0 : Phase d) δ.1)
    (hy : y ∉ P) : k (x-y) = 0 := by
  by_contra hne
  have hts : x-y ∈ tsupport k := subset_tsupport k (Function.mem_support.mpr hne)
  have hball := hk hts
  have hyball : y - x ∈ Metric.closedBall (0 : Phase d) δ.1 := by
    apply Metric.mem_closedBall.mpr
    calc
      dist (y-x) 0 = ‖y-x‖ := dist_zero_right _
      _ = ‖x-y‖ := norm_sub_rev _ _
      _ = dist (x-y) 0 := (dist_zero_right _).symm
      _ ≤ δ.1 := Metric.mem_closedBall.mp hball
  have hyP : y ∈ P := by
    apply hXP
    exact ⟨x, hx, y-x, hyball, by abel_nf⟩
  exact hy hyP

private theorem localChainScalarKernelShiftCompact {d : ℕ}
    (k : Phase d → ℝ) (hk : HasCompactSupport k) (x : Phase d) :
    HasCompactSupport (fun y : Phase d => k (x-y)) := by
  let S : Set (Phase d) := (fun y : Phase d => x-y) '' tsupport k
  have hS : IsCompact S := hk.isCompact.image (continuous_const.sub continuous_id)
  have hsupport : tsupport (fun y : Phase d => k (x-y)) ⊆ S := by
    change closure (Function.support (fun y : Phase d => k (x-y))) ⊆ S
    apply closure_minimal _ hS.isClosed
    intro y hy
    have hy' : k (x-y) ≠ 0 := Function.mem_support.mp hy
    exact ⟨x-y, subset_tsupport k hy', by abel_nf⟩
  change IsCompact (tsupport (fun y : Phase d => k (x-y)))
  exact hS.of_isClosed_subset (isClosed_tsupport _) hsupport

/-- The mollified chain step in the proof of Lemma (ca:lem:local-chain-rule): the spatially
mollified scalar source minus the commutator is locally in `L²`. -/
theorem localChainMollifiedScalarSourceMemLp {d : ℕ} (γ : ℝ)
    (direction : GKEK.KineticOperatorDirection) (I : Set ℝ) (D : Set (Phase d))
    (hD : IsOpen D) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (u s : ℝ × Phase d → ℝ)
    (hu : LocallyMemLpOn (volume.prod volume) (I ×ˢ D) u)
    (hs : LocallyMemLpOn (volume.prod volume) (I ×ˢ D) s)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K)
    (hKI : K ⊆ I ×ˢ phaseδInterior D δ.1) :
    MemLp (fun z => spacetimePhaseMollify φ δ s z.1 z.2 -
      commutator u direction γ φ δ z.1 z.2) 2 (volume.restrict K) := by
  let T : Set ℝ := Prod.fst '' K
  let X : Set (Phase d) := Prod.snd '' K
  let P : Set (Phase d) := X + Metric.closedBall (0 : Phase d) δ.1
  have hT : IsCompact T := hK.image continuous_fst
  have hX : IsCompact X := hK.image continuous_snd
  have hXinterior : X ⊆ phaseδInterior D δ.1 := by
    rintro x ⟨z, hz, rfl⟩
    exact (hKI hz).2
  have hXPD : X + Metric.closedBall (0 : Phase d) δ.1 ⊆ D := by
    exact ((phaseδInterior_geometry D hD δ).2.2 X hX hXinterior).2
  have hP : IsCompact P := by
    dsimp [P]
    exact hX.add (isCompact_closedBall (0 : Phase d) δ.1)
  have hPsubD : P ⊆ D := by simpa [P] using hXPD
  have hXP : X + Metric.closedBall (0 : Phase d) δ.1 ⊆ P := by
    simp [P]
  have hTsubI : T ⊆ I := by
    rintro t ⟨z, hz, rfl⟩
    exact (hKI hz).1
  have hTPsub : T ×ˢ P ⊆ I ×ˢ D := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨hTsubI ht, hPsubD hx⟩
  have hTPcompact : IsCompact (T ×ˢ P) := hT.prod hP
  have huTP : MemLp u 2 ((volume.prod volume).restrict (T ×ˢ P)) :=
    hu (T ×ˢ P) hTPcompact hTPsub
  have hsTP : MemLp s 2 ((volume.prod volume).restrict (T ×ˢ P)) :=
    hs (T ×ˢ P) hTPcompact hTPsub
  obtain ⟨f, g, hfmeas, hgmeas, hfsupport, hgsupport, hfgSlices, hfgInt, hMdata⟩ :=
    localChainCompactInputSlices T P hT hP u s huTP hsTP
  obtain ⟨M, hMmeas, hMnonneg, hMint, hMLp, hMbound⟩ := hMdata
  let k : Phase d → ℝ := phaseMollifier φ δ
  let κ : Phase d → ℝ := commutatorKernel direction γ φ δ
  let A : ℝ × Phase d → ℝ := fun z =>
    ∫ y, g (z.1, y) * k (z.2-y) ∂volume
  let C : ℝ × Phase d → ℝ := fun z =>
    ∫ y, f (z.1, y) * κ (z.2-y) ∂volume
  let B : ℝ × Phase d → ℝ := fun z => A z - C z
  have hkTest := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hkcont : Continuous k := hkTest.1.1.continuous
  have hksupport : tsupport k ⊆ Metric.closedBall 0 δ.1 := hkTest.2.1
  have hkcompact : HasCompactSupport k := hkTest.1.2
  have hκcont : Continuous κ := localChainScalarSourceKernelContinuous direction γ φ hφ δ
  have hκsupport : tsupport κ ⊆ Metric.closedBall 0 δ.1 :=
    commutatorKernel_support direction γ φ hφ δ
  have hκcompact : HasCompactSupport κ := by
    change IsCompact (tsupport κ)
    exact (isCompact_closedBall (0 : Phase d) δ.1).of_isClosed_subset (isClosed_tsupport _)
      hκsupport
  obtain ⟨Ck, hCk⟩ := hkcont.bounded_above_of_compact_support hkcompact
  obtain ⟨Cκ, hCκ⟩ := hκcont.bounded_above_of_compact_support hκcompact
  have hCk_nonneg : 0 ≤ Ck := le_trans (norm_nonneg _) (hCk 0)
  have hCκ_nonneg : 0 ≤ Cκ := le_trans (norm_nonneg _) (hCκ 0)
  have hAEM : AEStronglyMeasurable A (volume.prod volume) := by
    have hgin : Measurable (fun z : (ℝ × Phase d) × Phase d => g (z.1.1, z.2)) :=
      hgmeas.comp (by fun_prop)
    have hkin : Measurable (fun z : (ℝ × Phase d) × Phase d => k (z.1.2-z.2)) :=
      hkcont.measurable.comp (by fun_prop)
    have hstrong : StronglyMeasurable
        (fun z : (ℝ × Phase d) × Phase d => g (z.1.1, z.2) * k (z.1.2-z.2)) :=
      hgin.stronglyMeasurable.mul hkin.stronglyMeasurable
    exact hstrong.integral_prod_right'.aestronglyMeasurable
  have hCEM : AEStronglyMeasurable C (volume.prod volume) := by
    have hfin : Measurable (fun z : (ℝ × Phase d) × Phase d => f (z.1.1, z.2)) :=
      hfmeas.comp (by fun_prop)
    have hκin : Measurable (fun z : (ℝ × Phase d) × Phase d => κ (z.1.2-z.2)) :=
      hκcont.measurable.comp (by fun_prop)
    have hstrong : StronglyMeasurable
        (fun z : (ℝ × Phase d) × Phase d => f (z.1.1, z.2) * κ (z.1.2-z.2)) :=
      hfin.stronglyMeasurable.mul hκin.stronglyMeasurable
    exact hstrong.integral_prod_right'.aestronglyMeasurable
  have hBEM : AEStronglyMeasurable B (volume.prod volume) := hAEM.sub hCEM
  have hAint (t : ℝ) (x : Phase d) :
      Integrable (fun y => g (t,y) * k (x-y)) volume := by
    apply (hfgInt t).2.mul_bdd
    · exact (hkcont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · filter_upwards with y
      simpa using hCk (x-y)
  have hCint (t : ℝ) (x : Phase d) :
      Integrable (fun y => f (t,y) * κ (x-y)) volume := by
    apply (hfgInt t).1.mul_bdd
    · exact (hκcont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · filter_upwards with y
      simpa using hCκ (x-y)
  let C₀ : ℝ := Ck + Cκ
  have hC₀_nonneg : 0 ≤ C₀ := add_nonneg hCk_nonneg hCκ_nonneg
  let M₀ : ℝ → ℝ := fun t => C₀ * M t
  have hM₀ : MemLp M₀ 2 volume := by
    simpa [M₀] using hMLp.const_mul C₀
  have hBbound : ∀ᵐ t ∂volume, ∀ x ∈ Prod.snd '' K, ‖B (t,x)‖ ≤ M₀ t := by
    apply Filter.Eventually.of_forall
    intro t x hx
    have hA := localChainScalarConvolutionBound (fun y => g (t,y)) k Ck
      hkcont (fun y => hCk y) (hfgInt t).2 x
    have hC := localChainScalarConvolutionBound (fun y => f (t,y)) κ Cκ
      hκcont (fun y => hCκ y) (hfgInt t).1 x
    have hIf : 0 ≤ ∫ y, ‖f (t,y)‖ ∂volume := integral_nonneg fun y => norm_nonneg _
    have hIg : 0 ≤ ∫ y, ‖g (t,y)‖ ∂volume := integral_nonneg fun y => norm_nonneg _
    have hsum : (∫ y, ‖f (t,y)‖ ∂volume) +
        (∫ y, ‖g (t,y)‖ ∂volume) ≤ M t := hMbound t
    have hweighted : Ck * (∫ y, ‖g (t,y)‖ ∂volume) +
        Cκ * (∫ y, ‖f (t,y)‖ ∂volume) ≤
        C₀ * ((∫ y, ‖f (t,y)‖ ∂volume) +
          (∫ y, ‖g (t,y)‖ ∂volume)) := by
      dsimp [C₀]
      have hIf' : 0 ≤ ∫ y, |f (t,y)| ∂volume := by
        simpa [Real.norm_eq_abs] using hIf
      have hIg' : 0 ≤ ∫ y, |g (t,y)| ∂volume := by
        simpa [Real.norm_eq_abs] using hIg
      have hdiff :
          (Ck + Cκ) * ((∫ y, |f (t,y)| ∂volume) +
            (∫ y, |g (t,y)| ∂volume)) -
            (Ck * (∫ y, |g (t,y)| ∂volume) +
              Cκ * (∫ y, |f (t,y)| ∂volume)) =
            Ck * (∫ y, |f (t,y)| ∂volume) +
              Cκ * (∫ y, |g (t,y)| ∂volume) := by ring
      rw [← sub_nonneg]
      rw [hdiff]
      exact add_nonneg (mul_nonneg hCk_nonneg hIf') (mul_nonneg hCκ_nonneg hIg')
    have hfinal : C₀ * ((∫ y, ‖f (t,y)‖ ∂volume) +
        (∫ y, ‖g (t,y)‖ ∂volume)) ≤ C₀ * M t :=
      mul_le_mul_of_nonneg_left hsum hC₀_nonneg
    change ‖A (t,x) - C (t,x)‖ ≤ C₀ * M t
    calc
      ‖A (t,x) - C (t,x)‖ ≤ ‖A (t,x)‖ + ‖C (t,x)‖ := norm_sub_le _ _
      _ ≤ Ck * (∫ y, ‖g (t,y)‖ ∂volume) +
          Cκ * (∫ y, ‖f (t,y)‖ ∂volume) := add_le_add hA hC
      _ ≤ C₀ * ((∫ y, ‖f (t,y)‖ ∂volume) +
          (∫ y, ‖g (t,y)‖ ∂volume)) := hweighted
      _ ≤ C₀ * M t := hfinal
  have hBEMK : AEStronglyMeasurable B (volume.restrict K) :=
    hBEM.mono_measure Measure.restrict_le_self
  have hBmem : MemLp B 2 (volume.restrict K) :=
    localChainMollifiedMemLpOnCompact K hK B hBEMK ⟨M₀, hM₀, hBbound⟩
  let Good : ℝ → Prop := fun t =>
    ∀ᵐ y ∂(volume.restrict P), f (t,y) = u (t,y) ∧ g (t,y) = s (t,y)
  have hgoodT : ∀ᵐ t ∂(volume.restrict T), Good t := hfgSlices
  have hgoodProd : ∀ᵐ z ∂((volume.restrict T).prod (volume.restrict P)), Good z.1 := by
    exact Measure.quasiMeasurePreserving_fst.ae hgoodT
  have hKTP : K ⊆ T ×ˢ P := by
    intro z hz
    refine ⟨?_, ?_⟩
    · exact ⟨z, hz, rfl⟩
    · have hx : z.2 ∈ X := ⟨z, hz, rfl⟩
      change z.2 ∈ X + Metric.closedBall (0 : Phase d) δ.1
      exact ⟨z.2, hx, 0, by
        rw [Metric.mem_closedBall, dist_zero_right]
        simpa using δ.2.le, by simp⟩
  have hprodRestrict : (volume.restrict T).prod (volume.restrict P) =
      (volume.prod volume).restrict (T ×ˢ P) := by rw [Measure.prod_restrict]
  have hKmeasure : (volume.prod volume).restrict K ≤
      (volume.restrict T).prod (volume.restrict P) := by
    rw [hprodRestrict]
    exact Measure.restrict_mono_set _ hKTP
  have hgoodK : ∀ᵐ z ∂(volume.restrict K), Good z.1 := ae_mono hKmeasure hgoodProd
  have hsourceEq (t : ℝ) (ht : Good t) (x : Phase d) (hx : x ∈ X) :
      spacetimePhaseMollify φ δ s t x = A (t,x) := by
    have hgs : ∀ᵐ y ∂(volume.restrict P), g (t,y) = s (t,y) :=
      ht.mono fun y hy => hy.2
    have hgs' : ∀ᵐ y ∂volume, y ∈ P → g (t,y) = s (t,y) :=
      (ae_restrict_iff' hP.measurableSet).mp hgs
    change (∫ y, s (t,y) * k (x-y) ∂volume) =
      ∫ y, g (t,y) * k (x-y) ∂volume
    apply integral_congr_ae
    filter_upwards [hgs'] with y hy
    by_cases hyP : y ∈ P
    · rw [hy hyP]
    · simp [localChainScalarKernelZeroOutside P X δ x y hx hXP k hksupport hyP]
  have hcommEq (t : ℝ) (ht : Good t) (x : Phase d) (hx : x ∈ X) :
      commutator u direction γ φ δ t x = C (t,x) := by
    have hfu : ∀ᵐ y ∂(volume.restrict P), f (t,y) = u (t,y) :=
      ht.mono fun y hy => hy.1
    have hfu' : ∀ᵐ y ∂volume, y ∈ P → f (t,y) = u (t,y) :=
      (ae_restrict_iff' hP.measurableSet).mp hfu
    have hfuKernel : (fun y => u (t,y) * κ (x-y)) =ᵐ[volume]
        (fun y => f (t,y) * κ (x-y)) := by
      filter_upwards [hfu'] with y hy
      by_cases hyP : y ∈ P
      · rw [hy hyP]
      · simp [localChainScalarKernelZeroOutside P X δ x y hx hXP κ hκsupport hyP]
    have hUInt : Integrable (fun y => u (t,y) * κ (x-y)) volume :=
      (hCint t x).congr hfuKernel.symm
    have hκshiftContinuous : Continuous (fun y : Phase d => κ (x-y)) :=
      hκcont.comp (continuous_const.sub continuous_id)
    have hκshiftCompact := localChainScalarKernelShiftCompact κ hκcompact x
    have hκshiftInt : Integrable (fun y : Phase d => κ (x-y)) volume :=
      hκshiftContinuous.integrable_of_hasCompactSupport hκshiftCompact
    have hconstInt : Integrable (fun y : Phase d => u (t,x) * κ (x-y)) volume :=
      hκshiftInt.const_mul (u (t,x))
    have hmean := commutatorKernel_meanZero direction γ φ hφ δ
    have hshift : ∫ y, κ (x-y) ∂volume = 0 := by
      calc
        ∫ y, κ (x-y) ∂volume = ∫ y, κ y ∂volume :=
          integral_sub_left_eq_self κ volume x
        _ = 0 := hmean
    change (∫ y, (u (t,y) - u (t,x)) * κ (x-y) ∂volume) = _
    calc
      _ = ∫ y, (u (t,y) * κ (x-y) - u (t,x) * κ (x-y)) ∂volume := by
        apply integral_congr_ae
        exact ae_of_all _ fun y => by ring
      _ = (∫ y, u (t,y) * κ (x-y) ∂volume) -
          (∫ y, u (t,x) * κ (x-y) ∂volume) := integral_sub hUInt hconstInt
      _ = C (t,x) := by
        rw [integral_congr_ae hfuKernel, integral_const_mul, hshift]
        simp [C]
  have htargetEq :
      (fun z : ℝ × Phase d => spacetimePhaseMollify φ δ s z.1 z.2 -
        commutator u direction γ φ δ z.1 z.2) =ᵐ[volume.restrict K] B := by
    filter_upwards [hgoodK, ae_restrict_mem hK.measurableSet] with z hz hzK
    have ht : z.1 ∈ T := ⟨z, hzK, rfl⟩
    have hx : z.2 ∈ X := ⟨z, hzK, rfl⟩
    dsimp [B]
    rw [hsourceEq z.1 hz z.2 hx, hcommEq z.1 hz z.2 hx]
  have htargetAEM : AEStronglyMeasurable
      (fun z : ℝ × Phase d => spacetimePhaseMollify φ δ s z.1 z.2 -
        commutator u direction γ φ δ z.1 z.2) (volume.restrict K) :=
    hBEMK.congr htargetEq.symm
  have hnormEq : ∀ᵐ z ∂(volume.restrict K), ‖B z‖ =
      ‖spacetimePhaseMollify φ δ s z.1 z.2 -
        commutator u direction γ φ δ z.1 z.2‖ := by
    filter_upwards [htargetEq.symm] with z hz
    rw [hz]
  exact hBmem.congr_norm htargetAEM hnormEq

end GKEK.Internal.Cauchy

end
