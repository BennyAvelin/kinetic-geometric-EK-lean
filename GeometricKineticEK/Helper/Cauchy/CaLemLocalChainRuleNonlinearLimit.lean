/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleMollifiedChain
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceCommutator
public import GeometricKineticEK.Helper.Std.StdApproximateIdentity
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleNonlinearLimit.ForcePairing
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleNonlinearLimit.GibbsTestData
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleNonlinearLimit.WeightedPairing
public import TauCeti.Analysis.Sobolev.CompactSupport
public import TauCeti.Analysis.Sobolev.Leibniz

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Sobolev.Mollification.Basic

/-!
# Nonlinear limits in the local chain rule
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology TestFunction
open scoped ContDiff ENNReal Convolution Distributions

namespace GKEK.Internal.Cauchy

private theorem localChainNonlinearLimit_phaseMollifierIntegral {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {s : ℝ // 0 < s}) :
    ∫ x, phaseMollifier φ δ x ∂(volume : Measure (Phase d)) = 1 := by
  let a : ℝ := δ.1⁻¹
  have ha : 0 < a := by simp [a, δ.2]
  have hscale := Measure.integral_comp_smul (μ := (volume : Measure (Phase d))) φ a
  have hfinrank : Module.finrank ℝ (Phase d) = 2 * d := by
    calc
      Module.finrank ℝ (Phase d) = Module.finrank ℝ (Pos d × Pos d) :=
        (WithLp.linearEquiv 2 ℝ (Pos d × Pos d)).finrank_eq
      _ = Module.finrank ℝ (Pos d) + Module.finrank ℝ (Pos d) := Module.finrank_prod
      _ = 2 * d := by simp [Pos, two_mul]
  have hp : 0 < a ^ (2 * d) := pow_pos ha _
  have hnorm : (∫ x, phaseMollifier φ δ x ∂volume) =
      a ^ (2 * d) * ∫ x, φ (a • x) ∂volume := by
    simp only [phaseMollifier, a, ← integral_const_mul]
  rw [hnorm, hscale, hfinrank, hφ.2.2.2.2]
  rw [abs_of_pos (inv_pos.mpr hp)]
  simp only [smul_eq_mul]
  calc
    a ^ (2 * d) * ((a ^ (2 * d))⁻¹ * 1) = a ^ (2 * d) * (a ^ (2 * d))⁻¹ := by rw [mul_one]
    _ = 1 := mul_inv_cancel₀ (pow_ne_zero _ (ne_of_gt ha))

private theorem localChainNonlinearLimit_phaseVolumeIsAddHaar {d : ℕ} :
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

set_option linter.style.haveILetI false in
private theorem localChainNonlinearLimit_phaseVolumeIsNegInvariant {d : ℕ} :
    Measure.IsNegInvariant (volume : Measure (Phase d)) := by
  letI instCauchyLocalChainNonlinearLimitHaar :
      Measure.IsAddHaarMeasure (volume : Measure (Phase d)) :=
    localChainNonlinearLimit_phaseVolumeIsAddHaar
  refine ⟨?_⟩
  change Measure.map Neg.neg (volume : Measure (Phase d)) = volume
  have hmap := Measure.map_addHaar_smul (volume : Measure (Phase d))
    (r := -1) (by norm_num)
  have hfun : (fun x : Phase d => (-1 : ℝ) • x) = Neg.neg := by
    funext x
    simp
  rw [← hfun, hmap]
  simp

private instance instCauchyLocalChainNonlinearLimitPhaseAddHaar {d : ℕ} :
    Measure.IsAddHaarMeasure (volume : Measure (Phase d)) :=
  localChainNonlinearLimit_phaseVolumeIsAddHaar

private instance instCauchyLocalChainNonlinearLimitPhaseNegInvariant {d : ℕ} :
    Measure.IsNegInvariant (volume : Measure (Phase d)) :=
  localChainNonlinearLimit_phaseVolumeIsNegInvariant

private instance instCauchyLocalChainNonlinearLimitPhaseBoundedSMul {d : ℕ} :
    IsBoundedSMul ℝ (Phase d) := IsBoundedSMul.of_norm_smul_le NormedSpace.norm_smul_le

private instance instCauchyLocalChainNonlinearLimitPhaseContinuousSMul {d : ℕ} :
    ContinuousSMul ℝ (Phase d) := IsBoundedSMul.continuousSMul

private theorem localChainNonlinearLimit_lineDeriv_eq_spacetimeMomentumPartial {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (z : ℝ × Phase d) (i : Fin d) :
    lineDeriv ℝ ψ z (0, Phase.mk 0 (EuclideanSpace.single i 1)) =
      GKEK.spacetimeMomentumPartial ψ i z := by
  let e : Pos d := EuclideanSpace.single i 1
  let slice : Pos d → ℝ := fun p => ψ (z.1, Phase.mk z.2.q p)
  let direction : ℝ × Phase d := (0, Phase.mk 0 e)
  have hphase : ContDiff ℝ 1 (fun p : Pos d => Phase.mk z.2.q p) := by
    change ContDiff ℝ 1 (fun p => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hmap : ContDiff ℝ 1 (fun p : Pos d => (z.1, Phase.mk z.2.q p)) :=
    contDiff_const.prodMk hphase
  have hsliceCD : ContDiff ℝ 1 slice := hψ.comp hmap
  have hslice : DifferentiableAt ℝ slice z.2.p :=
    (hsliceCD.differentiable (by norm_num)).differentiableAt
  have hcurve : HasDerivAt (fun t : ℝ => z.2.p + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z.2.p
  have hslice0 : z.2.p + (0 : ℝ) • e = z.2.p := by simp
  have hslice' : DifferentiableAt ℝ slice (z.2.p + (0 : ℝ) • e) := by
    simpa only [hslice0] using hslice
  have hcomp := hslice'.hasFDerivAt.comp_hasDerivAt 0 hcurve
  have hpath (t : ℝ) : z + t • direction =
      (z.1, Phase.mk z.2.q (z.2.p + t • e)) := by
    apply Prod.ext
    · simp [direction]
    · apply (WithLp.equiv 2 (Pos d × Pos d)).injective
      apply Prod.ext <;> simp [direction, Phase.mk, Phase.q, Phase.p, e,
        WithLp.ofLp_add, WithLp.ofLp_smul]
  have hline : HasDerivAt (fun t : ℝ => ψ (z + t • direction))
      (fderiv ℝ slice z.2.p e) 0 := by
    convert hcomp using 1
    · funext t
      exact congrArg ψ (hpath t)
    · simp
  change deriv (fun t : ℝ => ψ (z + t • (0, Phase.mk 0 (EuclideanSpace.single i 1)))) 0 = _
  have hline' : deriv (fun t : ℝ => ψ
      (z + t • (0, Phase.mk 0 (EuclideanSpace.single i 1)))) 0 =
        fderiv ℝ slice z.2.p e := by
    simpa [direction] using hline.deriv
  rw [hline']
  rfl

private theorem localChainNonlinearLimit_phaseMollifyLp {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : ℕ → {δ : ℝ // 0 < δ}) (hδlim : Tendsto (fun n => (δ n).1) atTop (𝓝 0))
    (Ω : Set (ℝ × Phase d)) (hΩ : IsOpen Ω) (K : Set (ℝ × Phase d))
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (f : ℝ × Phase d → ℝ)
    (hf : LocallyMemLpOn (volume.prod volume) Ω f) :
    Tendsto (fun n => eLpNorm
      (fun z => spacetimePhaseMollify φ (δ n) f z.1 z.2 - f z) 2
      (volume.restrict K)) atTop (𝓝 0) := by
  let η : ℕ → Phase d → ℝ := fun n => phaseMollifier φ (δ n)
  let r : ℕ → ℝ := fun n => (δ n).1
  have hconv := GKEK.Internal.Std.approximateIdentity_localConvolutionLp
    (A := ℝ) (E := Phase d) (F := ℝ) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ⟨Ω, hΩ⟩ K hK hKΩ f
    (fun K' hK' hK'Ω => hf K' hK' hK'Ω) η r
    (fun n => (phaseMollifier_isPhaseTest_and_support φ hφ (δ n)).1.1)
    (fun n z => by
      have hδ := (δ n).2
      simp only [η, phaseMollifier]
      exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hδ.le) _) (hφ.2.1 _))
    (fun n => localChainNonlinearLimit_phaseMollifierIntegral φ hφ (δ n))
    (fun n => by
      simpa [η, r, Metric.closedBall, dist_zero_right] using
        (phaseMollifier_isPhaseTest_and_support φ hφ (δ n)).2.1)
    (fun n => (δ n).2) hδlim
  have hkernel (n : ℕ) (z : ℝ × Phase d) :
      (∫ y, η n y * f (z.1, z.2 - y) ∂volume) =
        spacetimePhaseMollify φ (δ n) f z.1 z.2 := by
    rw [spacetimePhaseMollify, phaseMollify]
    let g : Phase d → ℝ := fun y => f (z.1, y) * phaseMollifier φ (δ n) (z.2 - y)
    calc
      (∫ y, η n y * f (z.1, z.2 - y) ∂volume) = ∫ y, g (z.2 - y) ∂volume := by
        congr 1
        funext y
        simp [g, η, phaseMollifier, mul_comm]
      _ = ∫ y, g y ∂volume := integral_sub_left_eq_self g volume z.2
      _ = ∫ y, f (z.1, y) * phaseMollifier φ (δ n) (z.2 - y) ∂volume := by
        rfl
  have hconv' : Tendsto (fun n => eLpNorm
      (fun z => (∫ y, η n y * f (z.1, z.2 - y) ∂volume) - f z) 2
      (volume.restrict K)) atTop (𝓝 0) := by
    simpa [η, r] using hconv
  refine hconv'.congr' ?_
  filter_upwards with n
  apply eLpNorm_congr_ae
  exact Filter.Eventually.of_forall fun z =>
    congrArg (fun x : ℝ => x - f z) (hkernel n z)

private theorem localChainNonlinearLimit_phaseVectorConvolutionLp {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : ℕ → {δ : ℝ // 0 < δ}) (hδlim : Tendsto (fun n => (δ n).1) atTop (𝓝 0))
    (Ω : Set (ℝ × Phase d)) (hΩ : IsOpen Ω) (K : Set (ℝ × Phase d))
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (G : ℝ × Phase d → Pos d)
    (hG : LocallyMemLpOn (volume.prod volume) Ω G) :
    Tendsto (fun n => eLpNorm
      (fun z => (∫ y, phaseMollifier φ (δ n) y • G (z.1, z.2 - y) ∂volume) - G z)
      2 (volume.restrict K)) atTop (𝓝 0) := by
  let η : ℕ → Phase d → ℝ := fun n => phaseMollifier φ (δ n)
  let r : ℕ → ℝ := fun n => (δ n).1
  have hconv := GKEK.Internal.Std.approximateIdentity_localConvolutionLp
    (A := ℝ) (E := Phase d) (F := Pos d) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ⟨Ω, hΩ⟩ K hK hKΩ G
    (fun K' hK' hK'Ω => hG K' hK' hK'Ω) η r
    (fun n => (phaseMollifier_isPhaseTest_and_support φ hφ (δ n)).1.1)
    (fun n z => by
      have hδ := (δ n).2
      simp only [η, phaseMollifier]
      exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hδ.le) _) (hφ.2.1 _))
    (fun n => localChainNonlinearLimit_phaseMollifierIntegral φ hφ (δ n))
    (fun n => by
      simpa [η, r, Metric.closedBall, dist_zero_right] using
        (phaseMollifier_isPhaseTest_and_support φ hφ (δ n)).2.1)
    (fun n => (δ n).2) hδlim
  have hconv' : Tendsto (fun n => eLpNorm
      (fun z => (∫ y, η n y • G (z.1, z.2 - y) ∂volume) - G z)
      2 (volume.restrict K)) atTop (𝓝 0) := by
    simpa [η, r] using hconv
  exact hconv'

private theorem localChainNonlinearLimit_phasePartialContDiff {d : ℕ}
    (a : Phase d → ℝ) (ha : ContDiff ℝ ∞ a) (i : Fin d) :
    ContDiff ℝ ∞ (fun x => GKEK.phaseMomentumPartial a i x) := by
  let f : Phase d → Pos d → ℝ := fun x p => a (Phase.mk x.q p)
  have hq : ContDiff ℝ ∞ (fun z : Phase d × Pos d => z.1.q) := by
    change ContDiff ℝ ∞
      (fun z : WithLp 2 (Pos d × Pos d) × Pos d => (WithLp.ofLp z.1).1)
    exact WithLp.contDiff_ofLp.fst.comp (by fun_prop)
  have hphase : ContDiff ℝ ∞ (fun z : Phase d × Pos d => Phase.mk z.1.q z.2) := by
    have hpair : ContDiff ℝ ∞ (fun z : Phase d × Pos d => (z.1.q, z.2)) :=
      hq.prodMk contDiff_snd
    change ContDiff ℝ ∞
      (fun z : WithLp 2 (Pos d × Pos d) × Pos d => WithLp.toLp 2 ((WithLp.ofLp z.1).1, z.2))
    exact WithLp.contDiff_toLp.comp hpair
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := ha.comp hphase
  have hp : ContDiff ℝ ∞ (fun x : Phase d => x.p) := by
    change ContDiff ℝ ∞ (fun z : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp z).2)
    exact WithLp.contDiff_ofLp.snd
  have hk : ContDiff ℝ ∞ (fun _ : Phase d => EuclideanSpace.single i (1 : ℝ)) :=
    contDiff_const
  have hpartial := hjoint.fderiv_apply hp hk (by simp)
  simpa [GKEK.phaseMomentumPartial, f] using hpartial

private theorem localChainNonlinearLimit_phasePartialZeroOutside {d : ℕ}
    (a : Phase d → ℝ) (x : Phase d) (i : Fin d)
    (hx : x ∉ tsupport a) : GKEK.phaseMomentumPartial a i x = 0 := by
  let slice : Pos d → ℝ := fun p => a (Phase.mk x.q p)
  have hmapCD : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk x.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (x.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hmap : Continuous (fun p : Pos d => Phase.mk x.q p) := hmapCD.continuous
  have hslice : x.p ∉ tsupport slice := by
    intro hp
    have hpull : x.p ∈ (fun p : Pos d => Phase.mk x.q p) ⁻¹' tsupport a :=
      tsupport_comp_subset_preimage a hmap hp
    have hmk : Phase.mk x.q x.p = x := by
      apply (WithLp.equiv 2 (Pos d × Pos d)).injective
      apply Prod.ext
      · simp [Phase.mk, Phase.q, Phase.p, WithLp.equiv_apply, WithLp.ofLp_fst]
      · simp [Phase.mk, Phase.q, Phase.p, WithLp.equiv_apply, WithLp.ofLp_snd]
    exact hx (by simpa [hmk] using hpull)
  change fderiv ℝ slice x.p (EuclideanSpace.single i 1) = 0
  rw [fderiv_of_notMem_tsupport ℝ hslice]
  simp

private theorem localChainNonlinearLimit_phasePartialTsupport {d : ℕ}
    (a : Phase d → ℝ) (i : Fin d) :
    tsupport (fun x => GKEK.phaseMomentumPartial a i x) ⊆ tsupport a := by
  change closure (Function.support fun x => GKEK.phaseMomentumPartial a i x) ⊆ _
  apply closure_minimal
  · intro x hx
    by_contra hxa
    have hz := localChainNonlinearLimit_phasePartialZeroOutside a x i hxa
    have hne : GKEK.phaseMomentumPartial a i x ≠ 0 := by
      simpa [Function.mem_support] using hx
    exact hne hz
  · exact isClosed_tsupport (f := a)

private theorem localChainNonlinearLimit_phaseTensorPartial {d : ℕ}
    (b : ℝ → ℝ) (a : Phase d → ℝ) (ha : ContDiff ℝ ∞ a) (i : Fin d)
    (t : ℝ) (x : Phase d) :
    GKEK.spacetimeMomentumPartial (fun z => b z.1 * a z.2) i (t, x) =
      b t * GKEK.phaseMomentumPartial a i x := by
  let slice : Pos d → ℝ := fun p => a (Phase.mk x.q p)
  have hsliceCD : ContDiff ℝ ∞ slice := by
    exact ha.comp (by
      change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (x.q, p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id))
  have hslice : DifferentiableAt ℝ slice x.p :=
    (hsliceCD.differentiable (by simp)).differentiableAt
  change fderiv ℝ (fun p => b t * slice p) x.p _ = _
  rw [fderiv_const_mul hslice]
  simp [GKEK.phaseMomentumPartial, slice]

private theorem localChainNonlinearLimit_sliceWeak {d : ℕ}
    (f : ℝ × Phase d → ℝ) (g : ℝ × Phase d → ℝ)
    (hf : Integrable f (volume : Measure (ℝ × Phase d)))
    (hg : Integrable g (volume : Measure (ℝ × Phase d)))
    (i : Fin d)
    (hweak : TauCeti.HasWeakLineDerivOn (volume : Measure (ℝ × Phase d))
      ⟨Set.univ, isOpen_univ⟩ f g (0, Phase.mk 0 (EuclideanSpace.single i 1)))
    (a : Phase d → ℝ) (ha : ContDiff ℝ ∞ a) (haCpt : HasCompactSupport a) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      (∫ y, f (t, y) * GKEK.phaseMomentumPartial a i y ∂volume) =
        -∫ y, g (t, y) * a y ∂volume := by
  let ap : Phase d → ℝ := fun y => GKEK.phaseMomentumPartial a i y
  let F : ℝ → ℝ := fun t => ∫ y, f (t, y) * ap y ∂volume
  let H : ℝ → ℝ := fun t => ∫ y, g (t, y) * a y ∂volume
  have hapCD : ContDiff ℝ ∞ ap := localChainNonlinearLimit_phasePartialContDiff a ha i
  have hapSupport : tsupport ap ⊆ tsupport a :=
    localChainNonlinearLimit_phasePartialTsupport a i
  have hapCpt : HasCompactSupport ap :=
    haCpt.of_isClosed_subset (isClosed_tsupport (f := ap)) hapSupport
  have hcoeffAp : AEStronglyMeasurable (fun z : ℝ × Phase d => ap z.2)
      (volume.prod volume) := hapCD.continuous.comp continuous_snd |>.aestronglyMeasurable
  have hcoeffA : AEStronglyMeasurable (fun z : ℝ × Phase d => a z.2)
      (volume.prod volume) := ha.continuous.comp continuous_snd |>.aestronglyMeasurable
  obtain ⟨Cap, hCap⟩ := hapCD.continuous.bounded_above_of_compact_support hapCpt
  obtain ⟨Ca, hCa⟩ := ha.continuous.bounded_above_of_compact_support haCpt
  let Cap' : ℝ := max Cap 0
  let Ca' : ℝ := max Ca 0
  have hboundAp : ∀ᵐ z ∂((volume : Measure ℝ).prod (volume : Measure (Phase d))),
      ‖ap z.2‖ ≤ Cap' := by
    filter_upwards with z
    change ‖ap z.2‖ ≤ max Cap 0
    exact (hCap z.2).trans (le_max_left _ _)
  have hboundA : ∀ᵐ z ∂((volume : Measure ℝ).prod (volume : Measure (Phase d))),
      ‖a z.2‖ ≤ Ca' := by
    filter_upwards with z
    change ‖a z.2‖ ≤ max Ca 0
    exact (hCa z.2).trans (le_max_left _ _)
  have hfProd : Integrable f (volume.prod volume) := by
    simpa only [Measure.volume_eq_prod] using hf
  have hgProd : Integrable g (volume.prod volume) := by
    simpa only [Measure.volume_eq_prod] using hg
  have hFprod : Integrable (fun z : ℝ × Phase d => f z * ap z.2)
      (volume.prod volume) := by
    simpa [mul_comm] using hfProd.bdd_mul hcoeffAp hboundAp
  have hHprod : Integrable (fun z : ℝ × Phase d => g z * a z.2)
      (volume.prod volume) := by
    simpa [mul_comm] using hgProd.bdd_mul hcoeffA hboundA
  have hF : Integrable F volume := by
    simpa [F, Function.uncurry_def] using hFprod.integral_prod_left
  have hH : Integrable H volume := by
    simpa [H, Function.uncurry_def] using hHprod.integral_prod_left
  have htest : ∀ b : ℝ → ℝ, ContDiff ℝ ∞ b → HasCompactSupport b →
      ∫ t, b t * (F t + H t) ∂volume = 0 := by
    intro b hb hbCpt
    let ψ : ℝ × Phase d → ℝ := fun z => b z.1 * a z.2
    have hψCD : ContDiff ℝ ∞ ψ :=
      (hb.comp contDiff_fst).mul (ha.comp contDiff_snd)
    have hψCpt : HasCompactSupport ψ := by
      change IsCompact (tsupport ψ)
      have ht : tsupport ψ ⊆ Prod.fst ⁻¹' tsupport b := by
        change tsupport ((b ∘ Prod.fst) * (a ∘ Prod.snd)) ⊆ _
        exact tsupport_mul_subset_left.trans (tsupport_comp_subset_preimage b continuous_fst)
      have hx : tsupport ψ ⊆ Prod.snd ⁻¹' tsupport a := by
        change tsupport ((b ∘ Prod.fst) * (a ∘ Prod.snd)) ⊆ _
        exact tsupport_mul_subset_right.trans (tsupport_comp_subset_preimage a continuous_snd)
      exact (hbCpt.prod haCpt).of_isClosed_subset (isClosed_tsupport (f := ψ))
        (fun z hz => ⟨ht hz, hx hz⟩)
    have hpartial (t : ℝ) (y : Phase d) :
        GKEK.spacetimeMomentumPartial ψ i (t, y) = b t * ap y := by
      simpa [ψ, ap] using localChainNonlinearLimit_phaseTensorPartial b a ha i t y
    let ψtest : 𝓓(⟨Set.univ, isOpen_univ⟩, ℝ) :=
      ⟨ψ, hψCD, hψCpt, subset_univ _⟩
    have hweakEq := hweak.integral_lineDeriv_smul_eq_neg_integral_smul ψtest
    have hweakEq' : (∫ z, f z * (b z.1 * ap z.2) ∂(volume.prod volume)) =
        -∫ z, g z * (b z.1 * a z.2) ∂(volume.prod volume) := by
      have hline (z : ℝ × Phase d) :
          lineDeriv ℝ ψ z (0, Phase.mk 0 (EuclideanSpace.single i 1)) =
            b z.1 * ap z.2 := by
        rw [localChainNonlinearLimit_lineDeriv_eq_spacetimeMomentumPartial ψ
          (hψCD.of_le (by simp)) z i]
        exact hpartial z.1 z.2
      have hh := hweakEq
      simp only [smul_eq_mul] at hh
      rw [Measure.volume_eq_prod] at hh
      calc
        (∫ z, f z * (b z.1 * ap z.2) ∂(volume.prod volume)) =
            ∫ z, lineDeriv ℝ ψ z (0, Phase.mk 0 (EuclideanSpace.single i 1)) * f z
              ∂(volume.prod volume) := by
                apply integral_congr_ae
                exact Filter.Eventually.of_forall fun z => by
                  change f z * (b z.1 * ap z.2) =
                    lineDeriv ℝ ψ z (0, Phase.mk 0 (EuclideanSpace.single i 1)) * f z
                  rw [hline z]
                  ring
        _ = -∫ z, ψ z * g z ∂(volume.prod volume) := hh
        _ = -∫ z, g z * (b z.1 * a z.2) ∂(volume.prod volume) := by
              congr 1
              apply integral_congr_ae
              exact Filter.Eventually.of_forall fun z => by simp [ψ, mul_comm]
    have hL : Integrable (fun z : ℝ × Phase d => f z * (b z.1 * ap z.2))
        (volume.prod volume) := by
      have hbAEM : AEStronglyMeasurable (fun z : ℝ × Phase d => b z.1 * ap z.2)
          (volume.prod volume) :=
        (hb.continuous.comp continuous_fst).mul (hapCD.continuous.comp continuous_snd)
          |>.aestronglyMeasurable
      obtain ⟨Cb, hCb⟩ := hb.continuous.bounded_above_of_compact_support hbCpt
      let Cb' : ℝ := max Cb 0
      have hbound : ∀ᵐ z ∂(volume.prod volume), ‖b z.1 * ap z.2‖ ≤ Cb' * Cap' := by
        filter_upwards with z
        rw [norm_mul]
        exact mul_le_mul ((hCb z.1).trans (le_max_left _ _))
          ((hCap z.2).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
      simpa [mul_comm, mul_left_comm, mul_assoc] using hfProd.bdd_mul hbAEM hbound
    have hR : Integrable (fun z : ℝ × Phase d => g z * (b z.1 * a z.2))
        (volume.prod volume) := by
      have hbAEM : AEStronglyMeasurable (fun z : ℝ × Phase d => b z.1 * a z.2)
          (volume.prod volume) :=
        (hb.continuous.comp continuous_fst).mul (ha.continuous.comp continuous_snd)
          |>.aestronglyMeasurable
      obtain ⟨Cb, hCb⟩ := hb.continuous.bounded_above_of_compact_support hbCpt
      let Cb' : ℝ := max Cb 0
      have hbound : ∀ᵐ z ∂(volume.prod volume), ‖b z.1 * a z.2‖ ≤ Cb' * Ca' := by
        filter_upwards with z
        rw [norm_mul]
        exact mul_le_mul ((hCb z.1).trans (le_max_left _ _))
          ((hCa z.2).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
      simpa [mul_comm, mul_left_comm, mul_assoc] using hgProd.bdd_mul hbAEM hbound
    have hleft := integral_prod (fun z : ℝ × Phase d => f z * (b z.1 * ap z.2)) hL
    have hright := integral_prod (fun z : ℝ × Phase d => g z * (b z.1 * a z.2)) hR
    have hleft' : (∫ z, f z * (b z.1 * ap z.2) ∂(volume.prod volume)) =
        ∫ t, b t * F t ∂volume := by
      rw [hleft]
      apply integral_congr_ae
      filter_upwards with t
      have heq : (fun y : Phase d => f (t, y) * (b t * ap y)) =
          fun y => b t * (f (t, y) * ap y) := by funext y; ring
      rw [heq, integral_const_mul]
    have hright' : (∫ z, g z * (b z.1 * a z.2) ∂(volume.prod volume)) =
        ∫ t, b t * H t ∂volume := by
      rw [hright]
      apply integral_congr_ae
      filter_upwards with t
      have heq : (fun y : Phase d => g (t, y) * (b t * a y)) =
          fun y => b t * (g (t, y) * a y) := by funext y; ring
      rw [heq, integral_const_mul]
    have hpair : (∫ t, b t * F t ∂volume) = -∫ t, b t * H t ∂volume := by
      calc
        (∫ t, b t * F t ∂volume) =
            ∫ z, f z * (b z.1 * ap z.2) ∂(volume.prod volume) := hleft'.symm
        _ = -∫ z, g z * (b z.1 * a z.2) ∂(volume.prod volume) := hweakEq'
        _ = -∫ t, b t * H t ∂volume := by rw [hright']
    have hBF : Integrable (fun t => b t * F t) volume := by
      obtain ⟨Cb, hCb⟩ := hb.continuous.bounded_above_of_compact_support hbCpt
      exact hF.bdd_mul (hb.continuous.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun t => (hCb t).trans (le_max_left Cb 0))
    have hBH : Integrable (fun t => b t * H t) volume := by
      obtain ⟨Cb, hCb⟩ := hb.continuous.bounded_above_of_compact_support hbCpt
      exact hH.bdd_mul (hb.continuous.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun t => (hCb t).trans (le_max_left Cb 0))
    calc
      ∫ t, b t * (F t + H t) ∂volume =
          (∫ t, b t * F t ∂volume) + ∫ t, b t * H t ∂volume := by
            rw [show (fun t => b t * (F t + H t)) =
              (fun t => b t * F t) + (fun t => b t * H t) by
                funext t
                change b t * (F t + H t) = b t * F t + b t * H t
                ring]
            exact integral_add hBF hBH
      _ = 0 := by rw [hpair]; simp
  have hsumLoc : LocallyIntegrableOn (fun t => F t + H t) Set.univ volume := by
    exact (hF.locallyIntegrable.add hH.locallyIntegrable).locallyIntegrableOn Set.univ
  have hzero := isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hsumLoc
    (fun b hb hbCpt _ => by simpa [smul_eq_mul] using htest b hb hbCpt)
  filter_upwards [hzero] with t ht
  have ht' : F t + H t = 0 := ht (by simp)
  change F t = -H t
  linarith

private theorem localChainNonlinearLimit_phaseMollifyFDerivIntegral {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f : Phase d → ℝ) (hf : LocallyIntegrable f volume) (x v : Phase d) :
    fderiv ℝ (phaseMollify φ δ f) x v =
      ∫ y, f y * fderiv ℝ (phaseMollifier φ δ) (x-y) v ∂volume := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hkernel := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hkernelCD : ContDiff ℝ 1 (phaseMollifier φ δ) := hkernel.1.1.of_le (by norm_num)
  have hderiv := hkernel.1.2.hasFDerivAt_convolution_right L hf hkernelCD x
  have hfun : (fun z => phaseMollify φ δ f z) = f ⋆[L, volume] phaseMollifier φ δ := by
    funext z
    rfl
  have hderiv' : HasFDerivAt (fun z => phaseMollify φ δ f z)
      ((f ⋆[L.precompR (Phase d), volume] fderiv ℝ (phaseMollifier φ δ)) x) x :=
    hderiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => (congrFun hfun z).symm)
  have hFderiv : fderiv ℝ (fun z => phaseMollify φ δ f z) x =
      (f ⋆[L.precompR (Phase d), volume] fderiv ℝ (phaseMollifier φ δ)) x := hderiv'.fderiv
  rw [hFderiv]
  rw [convolution_precompR_apply L hf (hkernel.1.2.fderiv ℝ)
    (hkernel.1.1.continuous_fderiv (by norm_num)) x v]
  rfl

private theorem localChainNonlinearLimit_phaseMollifySmooth {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f : Phase d → ℝ) (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (phaseMollify φ δ f) := by
  have hkernel := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hconvolution : (fun x => phaseMollify φ δ f x) =
      f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] phaseMollifier φ δ := by
    funext x
    rfl
  change ContDiff ℝ ∞ (fun x => phaseMollify φ δ f x)
  rw [hconvolution]
  exact hkernel.1.2.contDiff_convolution_right
    (ContinuousLinearMap.mul ℝ ℝ) hf hkernel.1.1

private theorem localChainNonlinearLimit_gradPCoord {d : ℕ}
    (f : Phase d → ℝ) (hf : ContDiff ℝ 1 f) (x : Phase d) (i : Fin d) :
    GKEK.gradP (fun z : ℝ × Phase d => f z.2) (0, x) i =
      fderiv ℝ f x (Phase.mk 0 (EuclideanSpace.single i 1)) := by
  let e : Pos d := EuclideanSpace.single i 1
  have hsplit := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
    f hf x 0 e
  have hsplit' : fderiv ℝ f x (Phase.mk 0 e) =
      inner ℝ e (GKEK.gradP (fun z => f z.2) (0, x)) := by
    simpa using hsplit
  calc
    GKEK.gradP (fun z : ℝ × Phase d => f z.2) (0, x) i =
        inner ℝ e (GKEK.gradP (fun z => f z.2) (0, x)) := by
          rw [EuclideanSpace.inner_single_left]
          simp
    _ = fderiv ℝ f x (Phase.mk 0 (EuclideanSpace.single i 1)) := by
          simpa using hsplit'.symm

private theorem localChainNonlinearLimit_reflectedPhaseTest {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (x : Phase d) : GKEK.IsPhaseTest (fun y => phaseMollifier φ δ (x-y)) := by
  have hkernel := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hmap : ContDiff ℝ ∞ (fun y : Phase d => x-y) := by fun_prop
  have hCD : ContDiff ℝ ∞ (fun y : Phase d => phaseMollifier φ δ (x-y)) :=
    hkernel.1.1.comp hmap
  have hts : tsupport (fun y : Phase d => phaseMollifier φ δ (x-y)) ⊆
      Metric.closedBall x δ.1 := by
    have hpre : tsupport (fun y : Phase d => phaseMollifier φ δ (x-y)) ⊆
        (fun y : Phase d => x-y) ⁻¹' tsupport (phaseMollifier φ δ) :=
      tsupport_comp_subset_preimage (phaseMollifier φ δ) hmap.continuous
    intro y hy
    have hy' : x-y ∈ Metric.closedBall 0 δ.1 := hkernel.2.1 (hpre hy)
    have hnorm : ‖x-y‖ ≤ δ.1 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy'
    have hnorm' : ‖y-x‖ ≤ δ.1 := by simpa [norm_sub_rev] using hnorm
    simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm'
  have hCpt : HasCompactSupport (fun y : Phase d => phaseMollifier φ δ (x-y)) := by
    apply (isCompact_closedBall x δ.1).of_isClosed_subset (isClosed_tsupport _) hts
  exact ⟨hCD, hCpt⟩

set_option linter.style.haveILetI false in
private theorem localChainNonlinearLimit_phaseMollifyGradP {d : ℕ}
    (f : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hf : Integrable f (volume : Measure (ℝ × Phase d)))
    (hG : Integrable G (volume : Measure (ℝ × Phase d)))
    (hweak : ∀ i : Fin d, TauCeti.HasWeakLineDerivOn
      (volume : Measure (ℝ × Phase d)) ⟨Set.univ, isOpen_univ⟩ f
      (fun z => G z i) (0, Phase.mk 0 (EuclideanSpace.single i 1)))
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    ∀ᵐ t ∂(volume : Measure ℝ), ∀ x : Phase d,
      GKEK.gradP (fun z => spacetimePhaseMollify φ δ f z.1 z.2) (t,x) =
        ∫ y, phaseMollifier φ δ y • G (t, x-y) ∂volume := by
  classical
  let k : Phase d → ℝ := phaseMollifier φ δ
  have hkernel := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hftAE : ∀ᵐ t ∂volume, Integrable (fun y : Phase d => f (t,y)) volume := by
    have hfProd : Integrable f (volume.prod volume) := by
      simpa only [Measure.volume_eq_prod] using hf
    simpa using hfProd.prod_right_ae
  have hGAE : ∀ᵐ t ∂volume, Integrable (fun y : Phase d => G (t,y)) volume := by
    have hGProd : Integrable G (volume.prod volume) := by
      simpa only [Measure.volume_eq_prod] using hG
    simpa using hGProd.prod_right_ae
  have hcoordAE (i : Fin d) : ∀ᵐ t ∂volume, ∀ x : Phase d,
      GKEK.gradP (fun z => spacetimePhaseMollify φ δ f z.1 z.2) (t,x) i =
        (∫ y, k y • G (t,x-y) ∂volume) i := by
    obtain ⟨S, hScount, hSdense⟩ := TopologicalSpace.exists_countable_dense (Phase d)
    letI instCauchyLocalChainNonlinearLimitDenseCenters : Countable {x : Phase d // x ∈ S} :=
      hScount.to_subtype
    have hcoordDense : ∀ᵐ t ∂volume, ∀ x : {x : Phase d // x ∈ S},
        GKEK.gradP (fun z => spacetimePhaseMollify φ δ f z.1 z.2) (t,x.1) i =
          (∫ y, k y • G (t,x.1-y) ∂volume) i := by
      rw [ae_all_iff]
      intro x
      let a : Phase d → ℝ := fun y => k (x.1-y)
      have ha := localChainNonlinearLimit_reflectedPhaseTest φ hφ δ x.1
      have hgcoord : Integrable (fun z : ℝ × Phase d => G z i)
          (volume : Measure (ℝ × Phase d)) := by
        let evi : Pos d →L[ℝ] ℝ :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
        have hcomp := evi.integrable_comp hG
        simpa [evi] using hcomp
      have hslice := localChainNonlinearLimit_sliceWeak f (fun z => G z i) hf hgcoord
        i (hweak i) a ha.1 ha.2
      filter_upwards [hftAE, hGAE, hslice] with t hft hGt hslice
      let m : Phase d → ℝ := phaseMollify φ δ (fun y => f (t,y))
      have hmCD : ContDiff ℝ ∞ m :=
        localChainNonlinearLimit_phaseMollifySmooth φ hφ δ (fun y => f (t,y))
          hft.locallyIntegrable
      have hgradCoord (y : Phase d) :
          GKEK.gradP (fun z => spacetimePhaseMollify φ δ f z.1 z.2) (t,y) i =
            fderiv ℝ m y (Phase.mk 0 (EuclideanSpace.single i 1)) := by
        change GKEK.gradP (fun z : ℝ × Phase d => m z.2) (0,y) i = _
        exact localChainNonlinearLimit_gradPCoord m (hmCD.of_le (by norm_num)) y i
      have hpartialAsDir (y : Phase d) :
          GKEK.phaseMomentumPartial a i y =
            fderiv ℝ a y (Phase.mk 0 (EuclideanSpace.single i 1)) := by
        let e : Pos d := EuclideanSpace.single i 1
        have hinner : inner ℝ e (GKEK.gradP (fun z => a z.2) (0,y)) =
            GKEK.phaseMomentumPartial a i y := by
          change inner ℝ e (gradient (fun p : Pos d => a (Phase.mk y.q p)) y.p) = _
          rw [real_inner_comm]
          exact inner_gradient_left
        calc
          GKEK.phaseMomentumPartial a i y =
              inner ℝ e (GKEK.gradP (fun z => a z.2) (0,y)) := hinner.symm
          _ = GKEK.gradP (fun z => a z.2) (0,y) i := by
                rw [EuclideanSpace.inner_single_left]
                simp
          _ = fderiv ℝ a y (Phase.mk 0 (EuclideanSpace.single i 1)) :=
                localChainNonlinearLimit_gradPCoord a (ha.1.of_le (by simp)) y i
      have hchain (y : Phase d) : GKEK.phaseMomentumPartial a i y =
          -fderiv ℝ k (x.1-y) (Phase.mk 0 (EuclideanSpace.single i 1)) := by
        have hsub : HasFDerivAt (fun z : Phase d => x.1-z)
            (-ContinuousLinearMap.id ℝ (Phase d)) y := by
          simpa using (hasFDerivAt_id y).const_sub x.1
        have hkAt : DifferentiableAt ℝ k (x.1-y) :=
          (hkernel.1.1.differentiable (by simp)).differentiableAt
        have hcomp := hkAt.hasFDerivAt.comp y hsub
        have heval := congrArg (fun L : Phase d →L[ℝ] ℝ =>
          L (Phase.mk 0 (EuclideanSpace.single i 1))) hcomp.fderiv
        have hderiv : fderiv ℝ a y (Phase.mk 0 (EuclideanSpace.single i 1)) =
            -fderiv ℝ k (x.1-y) (Phase.mk 0 (EuclideanSpace.single i 1)) := by
          simpa [a, Function.comp_def, ContinuousLinearMap.comp_apply] using heval
        exact (hpartialAsDir y).trans hderiv
      have hgradIntegral :
          GKEK.gradP (fun z => spacetimePhaseMollify φ δ f z.1 z.2) (t,x.1) i =
            -∫ y, f (t,y) * GKEK.phaseMomentumPartial a i y ∂volume := by
        calc
          _ = fderiv ℝ m x.1 (Phase.mk 0 (EuclideanSpace.single i 1)) := hgradCoord x.1
          _ = ∫ y, f (t,y) * fderiv ℝ k (x.1-y)
                (Phase.mk 0 (EuclideanSpace.single i 1)) ∂volume :=
              localChainNonlinearLimit_phaseMollifyFDerivIntegral φ hφ δ
                (fun y => f (t,y)) hft.locallyIntegrable x.1
                (Phase.mk 0 (EuclideanSpace.single i 1))
          _ = -∫ y, f (t,y) * GKEK.phaseMomentumPartial a i y ∂volume := by
                rw [show (fun y => f (t,y) * fderiv ℝ k (x.1-y)
                  (Phase.mk 0 (EuclideanSpace.single i 1))) =
                    fun y => -(f (t,y) * GKEK.phaseMomentumPartial a i y) by
                    funext y
                    rw [hchain y]
                    ring, integral_neg]
      have hgradG :
          GKEK.gradP (fun z => spacetimePhaseMollify φ δ f z.1 z.2) (t,x.1) i =
            ∫ y, G (t,y) i * a y ∂volume := by
        calc
          _ = -∫ y, f (t,y) * GKEK.phaseMomentumPartial a i y ∂volume := hgradIntegral
          _ = ∫ y, G (t,y) i * a y ∂volume := by rw [hslice]; simp
      have hflip :
          (∫ y, G (t,y) i * a y ∂volume) =
            ∫ y, k y * G (t,x.1-y) i ∂volume := by
        simpa [a, k, mul_comm] using
          (integral_sub_left_eq_self
            (fun y : Phase d => k y * G (t,x.1-y) i)
            (volume : Measure (Phase d)) x.1)
      let L : Pos d →L[ℝ] ℝ →L[ℝ] Pos d :=
        (ContinuousLinearMap.lsmul ℝ ℝ).flip
      have hconv : ConvolutionExists (fun y : Phase d => G (t,y)) k L volume :=
        hkernel.1.2.convolutionExists_right L hGt.locallyIntegrable hkernel.1.1.continuous
      have hvecInt : Integrable (fun y : Phase d => k y • G (t,x.1-y)) volume := by
        have h := (hconv x.1).integrable_swap
        simpa [L, ContinuousLinearMap.flip_apply] using h
      have hevi : Pos d →L[ℝ] ℝ :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
      have hproj : (∫ y, k y • G (t,x.1-y) ∂volume) i =
          ∫ y, k y * G (t,x.1-y) i ∂volume := by
        change (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
          (∫ y, k y • G (t,x.1-y) ∂volume) = _
        rw [← ContinuousLinearMap.integral_comp_comm
          ((EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap) hvecInt]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by simp
      exact hgradG.trans (hflip.trans hproj.symm)
    filter_upwards [hftAE, hGAE, hcoordDense] with t hft hGt hcoord
    let m : Phase d → ℝ := phaseMollify φ δ (fun y => f (t,y))
    have hmCD : ContDiff ℝ ∞ m :=
      localChainNonlinearLimit_phaseMollifySmooth φ hφ δ (fun y => f (t,y))
        hft.locallyIntegrable
    have hgradCoord (y : Phase d) :
        GKEK.gradP (fun z => spacetimePhaseMollify φ δ f z.1 z.2) (t,y) i =
          fderiv ℝ m y (Phase.mk 0 (EuclideanSpace.single i 1)) := by
      change GKEK.gradP (fun z : ℝ × Phase d => m z.2) (0,y) i = _
      exact localChainNonlinearLimit_gradPCoord m (hmCD.of_le (by norm_num)) y i
    have hleftCont : Continuous (fun y : Phase d =>
        GKEK.gradP (fun z => spacetimePhaseMollify φ δ f z.1 z.2) (t,y) i) := by
      have hfd : Continuous (fderiv ℝ m) := hmCD.continuous_fderiv (by simp)
      have hfdApply : Continuous (fun y : Phase d =>
          fderiv ℝ m y (Phase.mk 0 (EuclideanSpace.single i 1))) :=
        hfd.clm_apply continuous_const
      exact hfdApply.congr (fun y => (hgradCoord y).symm)
    let evi : Pos d →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have hGcoordInt : Integrable (fun y : Phase d => G (t,y) i) volume := by
      exact evi.integrable_comp hGt
    have hrightSmooth : ContDiff ℝ ∞
        (phaseMollify φ δ (fun y => G (t,y) i)) :=
      localChainNonlinearLimit_phaseMollifySmooth φ hφ δ (fun y => G (t,y) i)
        hGcoordInt.locallyIntegrable
    have hrightEq (y : Phase d) : (∫ z, k z • G (t,y-z) ∂volume) i =
        phaseMollify φ δ (fun z => G (t,z) i) y := by
      let L : Pos d →L[ℝ] ℝ →L[ℝ] Pos d :=
        (ContinuousLinearMap.lsmul ℝ ℝ).flip
      have hcv : ConvolutionExists (fun z : Phase d => G (t,z)) k L volume :=
        hkernel.1.2.convolutionExists_right L hGt.locallyIntegrable hkernel.1.1.continuous
      have hvi : Integrable (fun z : Phase d => k z • G (t,y-z)) volume := by
        simpa [L, ContinuousLinearMap.flip_apply] using (hcv y).integrable_swap
      have hproj : (∫ z, k z • G (t,y-z) ∂volume) i =
          ∫ z, k z * G (t,y-z) i ∂volume := by
        change (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
          (∫ z, k z • G (t,y-z) ∂volume) = _
        rw [← ContinuousLinearMap.integral_comp_comm evi hvi]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z => by simp [evi]
      have hflip :
          (∫ z, k z * G (t,y-z) i ∂volume) =
            ∫ z, G (t,z) i * k (y-z) ∂volume := by
        simpa [k, mul_comm] using
          (integral_sub_left_eq_self
            (fun z : Phase d => k z * G (t,y-z) i)
            (volume : Measure (Phase d)) y).symm
      calc
        _ = ∫ z, k z * G (t,y-z) i ∂volume := hproj
        _ = ∫ z, G (t,z) i * k (y-z) ∂volume := hflip
        _ = phaseMollify φ δ (fun z => G (t,z) i) y := by
              rfl
    have hrightCont : Continuous (fun y : Phase d =>
        (∫ z, k z • G (t,y-z) ∂volume) i) :=
      hrightSmooth.continuous.congr fun y => (hrightEq y).symm
    have hEqOn : Set.EqOn
        (fun y : Phase d => GKEK.gradP
          (fun z => spacetimePhaseMollify φ δ f z.1 z.2) (t,y) i)
        (fun y => (∫ z, k z • G (t,y-z) ∂volume) i) S := by
      intro y hy
      exact hcoord ⟨y, hy⟩
    have hEq := Continuous.ext_on hSdense hleftCont hrightCont hEqOn
    intro y
    exact congrFun hEq y
  have hcoords : ∀ᵐ t ∂volume, ∀ i : Fin d, ∀ x : Phase d,
      GKEK.gradP (fun z => spacetimePhaseMollify φ δ f z.1 z.2) (t,x) i =
        (∫ y, k y • G (t,x-y) ∂volume) i := by
    rw [ae_all_iff]
    intro i
    exact hcoordAE i
  filter_upwards [hcoords] with t ht
  intro x
  ext i
  exact ht i x

private theorem localChainNonlinearLimit_gradPCoordTime {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (z : ℝ × Phase d) (i : Fin d) :
    GKEK.gradP ψ z i =
      fderiv ℝ ψ z (0, Phase.mk 0 (EuclideanSpace.single i 1)) := by
  let a : Phase d → ℝ := fun x => ψ (z.1, x)
  have ha : ContDiff ℝ 1 a := by
    exact hψ.comp (contDiff_const.prodMk contDiff_id)
  have hslice : GKEK.gradP ψ z i = GKEK.gradP (fun w => a w.2) (0, z.2) i := by
    simp [a, GKEK.gradP]
  have hphase : GKEK.gradP (fun w => a w.2) (0, z.2) i =
      GKEK.phaseMomentumPartial a i z.2 := by
    let e : Pos d := EuclideanSpace.single i 1
    have hinner : inner ℝ e (GKEK.gradP (fun w => a w.2) (0, z.2)) =
        GKEK.phaseMomentumPartial a i z.2 := by
      change inner ℝ e (gradient (fun p : Pos d => a (Phase.mk z.2.q p)) z.2.p) = _
      rw [real_inner_comm]
      exact inner_gradient_left
    calc
      GKEK.gradP (fun w => a w.2) (0, z.2) i =
          inner ℝ e (GKEK.gradP (fun w => a w.2) (0, z.2)) := by
            rw [EuclideanSpace.inner_single_left]
            simp
      _ = GKEK.phaseMomentumPartial a i z.2 := hinner
  rw [hslice, hphase]
  calc
    GKEK.phaseMomentumPartial a i z.2 = GKEK.spacetimeMomentumPartial ψ i z := rfl
    _ = lineDeriv ℝ ψ z (0, Phase.mk 0 (EuclideanSpace.single i 1)) :=
      (localChainNonlinearLimit_lineDeriv_eq_spacetimeMomentumPartial ψ hψ z i).symm
    _ = fderiv ℝ ψ z (0, Phase.mk 0 (EuclideanSpace.single i 1)) :=
      (hψ.differentiable (by norm_num)).differentiableAt.lineDeriv_eq_fderiv

private theorem localChainNonlinearLimit_aeProd_of_ae_forall
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν] {p : α × β → Prop}
    (h : ∀ᵐ x ∂μ, ∀ y, p (x, y)) : ∀ᵐ z ∂μ.prod ν, p z := by
  rw [ae_iff] at h ⊢
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null h
  have hprodM : MeasurableSet (N ×ˢ (Set.univ : Set β)) :=
    hNm.prod MeasurableSet.univ
  have hprod0 : (μ.prod ν) (N ×ˢ (Set.univ : Set β)) = 0 := by
    rw [Measure.measure_prod_null hprodM]
    filter_upwards [compl_mem_ae_iff.mpr hN0] with x hx
    have hxN : x ∉ N := by simpa using hx
    have hsection : Prod.mk x ⁻¹' (N ×ˢ (Set.univ : Set β)) = ∅ := by
      ext y
      simp [hxN]
    simp [hsection]
  apply measure_mono_null ?_ hprod0
  rintro ⟨x, y⟩ hz
  have hx : ¬∀ y, p (x, y) := by
    intro hall
    exact hz (hall y)
  exact ⟨hN hx, mem_univ _⟩

private theorem localChainNonlinearLimit_spacetimeMollifyKernel {d : ℕ}
    (φ : Phase d → ℝ) (δ : {δ : ℝ // 0 < δ})
    (f : ℝ × Phase d → ℝ) (z : ℝ × Phase d) :
    spacetimePhaseMollify φ δ f z.1 z.2 =
      ∫ y, phaseMollifier φ δ y * f (z.1, z.2-y) ∂volume := by
  rw [spacetimePhaseMollify, phaseMollify]
  let g : Phase d → ℝ := fun y => phaseMollifier φ δ y * f (z.1, z.2-y)
  calc
    (∫ y, f (z.1, y) * phaseMollifier φ δ (z.2-y) ∂volume) =
        ∫ y, g (z.2-y) ∂volume := by
          congr 1
          funext y
          simp [g, mul_comm]
    _ = ∫ y, g y ∂volume := integral_sub_left_eq_self g volume z.2
    _ = ∫ y, phaseMollifier φ δ y * f (z.1, z.2-y) ∂volume := by
      rfl

private theorem localChainNonlinearLimit_phaseMollifyLinfBound {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f : Phase d → ℝ)
    (M : ℝ) (hbound : ∀ᵐ y ∂volume, ‖f y‖ ≤ M) :
    ∀ x, ‖phaseMollify φ δ f x‖ ≤ M := by
  let k : Phase d → ℝ := phaseMollifier φ δ
  have hkprops := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hkcd : ContDiff ℝ ∞ k := by simpa [k] using hkprops.1.1
  have hkcpt : HasCompactSupport k := by simpa [k] using hkprops.1.2
  have hki : Integrable k volume := hkcd.continuous.integrable_of_hasCompactSupport hkcpt
  have hknorm : ∫ y, ‖k y‖ ∂volume = 1 := by
    calc
      ∫ y, ‖k y‖ ∂volume = ∫ y, phaseMollifier φ δ y ∂volume := by
        apply integral_congr_ae
        filter_upwards with y
        have hky : 0 ≤ k y := by
          simp only [k, phaseMollifier]
          exact mul_nonneg (pow_nonneg (inv_nonneg.mpr δ.2.le) _) (hφ.2.1 _)
        rw [Real.norm_eq_abs, abs_of_nonneg hky]
      _ = 1 := localChainNonlinearLimit_phaseMollifierIntegral φ hφ δ
  intro x
  have hshift : Integrable (fun y => ‖k (x-y)‖) volume := (hki.norm.comp_sub_left x)
  have hdom : ∀ᵐ y ∂volume, ‖f y * k (x-y)‖ ≤ M * ‖k (x-y)‖ := by
    filter_upwards [hbound] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  calc
    ‖phaseMollify φ δ f x‖ = ‖∫ y, f y * k (x-y) ∂volume‖ := by
      simp [phaseMollify, k]
    _ ≤ ∫ y, M * ‖k (x-y)‖ ∂volume :=
      norm_integral_le_of_norm_le (hshift.const_mul M) hdom
    _ = M * ∫ y, ‖k (x-y)‖ ∂volume := by rw [integral_const_mul]
    _ = M * ∫ y, ‖k y‖ ∂volume := by
      congr 1
      exact integral_sub_left_eq_self (fun y : Phase d => ‖k y‖) volume x
    _ = M := by rw [hknorm, mul_one]

/-- Uniform local essential boundedness of phase mollifications under the target hypotheses for the
nonlinear limit step in the proof of Lemma (ca:lem:local-chain-rule). -/
theorem localChainRuleNonlinearLimit_mollificationBound {d : ℕ}
    (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K) (hKD : K ⊆ D)
    (u : ℝ × Phase d → ℝ)
    (hu : LocallyMemLpOn (volume.prod volume) D u)
    (hbounded : GKEK.LocallyEssentiallyBoundedOn (volume.prod volume) D u)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : ℕ → {δ : ℝ // 0 < δ})
    (hδlim : Tendsto (fun n => (δ n).1) atTop (𝓝 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop,
      (∀ᵐ z ∂(volume.restrict K),
        ‖spacetimePhaseMollify φ (δ n) u z.1 z.2‖ ≤ M) ∧
      MemLp (fun z => spacetimePhaseMollify φ (δ n) u z.1 z.2)
        (⊤ : ℝ≥0∞) (volume.restrict K) := by
  classical
  obtain ⟨χ, hχ, hχrange, hχone, hχcpt, hχD⟩ :=
    hK.exists_contDiff_cutoff_eventuallyEq_one hD hKD
  let Kχ : Set (ℝ × Phase d) := tsupport χ
  have hKχ : IsCompact Kχ := by simpa [Kχ, tsupport] using hχcpt.closure
  have hKχD : Kχ ⊆ D := hχD
  let uχ : ℝ × Phase d → ℝ := fun z => χ z * u z
  let u₀ : ℝ × Phase d → ℝ := D.indicator uχ
  have huTop : MemLp u (⊤ : ℝ≥0∞) (volume.restrict Kχ) := hbounded Kχ hKχ hKχD
  have hχbound : ∀ z, ‖χ z‖ ≤ 1 := by
    intro z
    rcases hχrange ⟨z, rfl⟩ with ⟨hlo, hhi⟩
    rw [Real.norm_eq_abs, abs_of_nonneg hlo]
    exact hhi
  have hχmeas : AEStronglyMeasurable χ (volume.restrict Kχ) :=
    hχ.continuous.aestronglyMeasurable.restrict
  have hχTop : MemLp χ (⊤ : ℝ≥0∞) (volume.restrict Kχ) :=
    memLp_top_of_bound hχmeas 1 (Filter.Eventually.of_forall hχbound)
  have huχTop : MemLp uχ (⊤ : ℝ≥0∞) (volume.restrict Kχ) := by
    change MemLp (fun z => χ z * u z) (⊤ : ℝ≥0∞) (volume.restrict Kχ)
    exact hχTop.mul huTop
  have hu₀Top : MemLp u₀ (⊤ : ℝ≥0∞) volume := by
    have hmem : MemLp (Kχ.indicator uχ) (⊤ : ℝ≥0∞) volume :=
      (memLp_indicator_iff_restrict hKχ.measurableSet.nullMeasurableSet).2 huχTop
    have heq : u₀ = Kχ.indicator uχ := by
      funext z
      by_cases hz : z ∈ Kχ
      · simp [u₀, Kχ, hz, hχD hz]
      · have hzχ : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
        simp [u₀, Kχ, uχ, hz, hzχ]
    rw [heq]
    exact hmem
  let M : ℝ := lpNorm u₀ ⊤ volume
  have hM : 0 ≤ M := lpNorm_nonneg
  have hu₀bound : ∀ᵐ z ∂volume, ‖u₀ z‖ ≤ M := by
    simpa [M] using (ae_le_lpNorm_exponent_top hu₀Top)
  have hu₀sliceBound : ∀ᵐ t ∂(volume : Measure ℝ),
      ∀ᵐ x ∂(volume : Measure (Phase d)), ‖u₀ (t,x)‖ ≤ M :=
    Measure.ae_ae_of_ae_prod hu₀bound
  obtain ⟨r, hr, hrχ⟩ := hK.exists_cthickening_subset_open isOpen_interior (by
    intro z hz
    exact mem_interior_iff_mem_nhds.mpr (hχone z hz))
  have hρ : 0 < r := hr
  have hrEvent : ∀ᶠ n in atTop, (δ n).1 < r := hδlim.eventually (Iio_mem_nhds hr)
  have hMollBound : ∀ᵐ t ∂(volume : Measure ℝ), ∀ (n : ℕ) (x : Phase d),
      ‖spacetimePhaseMollify φ (δ n) u₀ t x‖ ≤ M := by
    filter_upwards [hu₀sliceBound] with t ht
    intro n
    have hboundN := localChainNonlinearLimit_phaseMollifyLinfBound φ hφ (δ n)
      (fun y => u₀ (t,y)) M ht
    intro x
    simpa [spacetimePhaseMollify] using hboundN x
  have hMollBoundProd : ∀ᵐ z ∂((volume : Measure ℝ).prod (volume : Measure (Phase d))),
      ∀ (n : ℕ) (x : Phase d), ‖spacetimePhaseMollify φ (δ n) u₀ z.1 x‖ ≤ M :=
    Measure.quasiMeasurePreserving_fst.ae hMollBound
  have hδevent : ∀ᶠ n in atTop, (δ n).1 < r := hrEvent
  have hMollEq : ∀ᶠ n in atTop, ∀ z ∈ K,
      spacetimePhaseMollify φ (δ n) u z.1 z.2 =
        spacetimePhaseMollify φ (δ n) u₀ z.1 z.2 := by
    filter_upwards [hδevent] with n hn z hz
    rw [localChainNonlinearLimit_spacetimeMollifyKernel,
      localChainNonlinearLimit_spacetimeMollifyKernel]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ tsupport (phaseMollifier φ (δ n))
    · have hyball := (phaseMollifier_isPhaseTest_and_support φ hφ (δ n)).2.1 hy
      have hyNorm : ‖y‖ ≤ (δ n).1 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hyball
      let w : ℝ × Phase d := (z.1,z.2-y)
      have hdist : dist z w < r := by
        have hdistEq : dist z w = ‖y‖ := by
          have hdistPhase : dist z w = dist z.2 (z.2-y) := by
            simpa [w] using
              (dist_prod_same_left (x := z.1) (y₁ := z.2) (y₂ := z.2-y))
          rw [hdistPhase, dist_eq_norm]
          congr 1
          abel
        rw [hdistEq]
        exact lt_of_le_of_lt hyNorm hn
      have hthick : w ∈ Metric.cthickening r K :=
        Metric.mem_cthickening_of_dist_le w z r K hz (by
          simpa [dist_comm] using hdist.le)
      have hχw : χ w = 1 := interior_subset (hrχ hthick)
      have hwKχ : w ∈ Kχ := subset_tsupport χ (Function.mem_support.mpr (by
        rw [hχw]
        norm_num))
      have huEq : u₀ w = u w := by simp [u₀, uχ, hχD hwKχ, hχw]
      simp [w, huEq]
    · have hzKernel : phaseMollifier φ (δ n) y = 0 :=
        image_eq_zero_of_notMem_tsupport hy
      simp [hzKernel]
  have huConv := localChainNonlinearLimit_phaseMollifyLp φ hφ δ hδlim D hD K hK hKD u hu
  have huMem : MemLp u 2 (volume.restrict K) := hu K hK hKD
  have hsmall : ∀ᶠ n in atTop,
      eLpNorm
        (fun z => spacetimePhaseMollify φ (δ n) u z.1 z.2 - u z)
        2 (volume.restrict K) < 1 :=
    huConv.eventually (Iio_mem_nhds (by norm_num))
  have huδL2 : ∀ᶠ n in atTop,
      MemLp (fun z => spacetimePhaseMollify φ (δ n) u z.1 z.2) 2
        (volume.restrict K) :=
    by
      filter_upwards [hsmall] with n hn
      have hdiff : MemLp
          (fun z => spacetimePhaseMollify φ (δ n) u z.1 z.2 - u z)
          2 (volume.restrict K) := memLp_iff.mpr (lt_trans hn (by norm_num))
      have hadd := huMem.add hdiff
      have heq : (fun z => u z +
          (spacetimePhaseMollify φ (δ n) u z.1 z.2 - u z)) =
          (fun z => spacetimePhaseMollify φ (δ n) u z.1 z.2) := by
        funext z
        simp
      exact heq ▸ hadd
  refine ⟨M, hM, ?_⟩
  filter_upwards [hMollEq, huδL2] with n hEq hL2
  have hboundProdN : ∀ᵐ z ∂((volume : Measure ℝ).prod (volume : Measure (Phase d))),
      ∀ x : Phase d, ‖spacetimePhaseMollify φ (δ n) u₀ z.1 x‖ ≤ M :=
    Filter.Eventually.mono hMollBoundProd (fun z hz => hz n)
  have hboundK : ∀ᵐ z ∂(volume.restrict K),
      ‖spacetimePhaseMollify φ (δ n) u z.1 z.2‖ ≤ M := by
    apply (ae_restrict_iff' hK.measurableSet).2
    filter_upwards [hboundProdN] with z hz
    intro hzK
    rw [hEq z hzK]
    exact hz z.2
  exact ⟨hboundK, memLp_top_of_bound hL2.aestronglyMeasurable M hboundK⟩

set_option linter.style.haveILetI false in
/-- Strong local convergence of the mollified classical momentum gradient to the weak witness, for
the nonlinear limit step in the proof of Lemma (ca:lem:local-chain-rule). -/
theorem localChainRuleNonlinearLimit_gradientLimits {d : ℕ}
    (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K) (hKD : K ⊆ D)
    (u : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hu : LocallyMemLpOn (volume.prod volume) D u)
    (hGmem : LocallyMemLpOn (volume.prod volume) D G)
    (hGweak : GKEK.HasWeakMomentumGradientSpacetimeOn D u G)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : ℕ → {δ : ℝ // 0 < δ})
    (hδlim : Tendsto (fun n => (δ n).1) atTop (𝓝 0)) :
    MemLp G 2 (volume.restrict K) ∧
    Tendsto (fun n => eLpNorm
      (fun z => GKEK.gradP (fun w => spacetimePhaseMollify φ (δ n) u w.1 w.2) z - G z)
      2 (volume.restrict K)) atTop (𝓝 0) := by
  classical
  have hweakLines :=
    (forceEnergyWeakMomentumLines D hD u G hu hGmem).1 hGweak
  obtain ⟨χ, hχ, hχrange, hχone, hχcpt, hχD⟩ :=
    hK.exists_contDiff_cutoff_eventuallyEq_one hD hKD
  let Kχ : Set (ℝ × Phase d) := tsupport χ
  have hKχ : IsCompact Kχ := by
    simpa [Kχ, tsupport] using hχcpt.closure
  have hKχD : Kχ ⊆ D := hχD
  let V : ℝ × Phase d → Pos d := GKEK.gradP χ
  have hVdata := forceEnergyMomentumCutoff χ hχ
  have hVcpt : HasCompactSupport V :=
    hχcpt.of_isClosed_subset (isClosed_tsupport (f := V)) hVdata.2
  obtain ⟨CV, hCV⟩ := hVdata.1.bounded_above_of_compact_support hVcpt
  let CV' : ℝ := max CV 0
  have hVbound : ∀ z, ‖V z‖ ≤ CV' := fun z =>
    (hCV z).trans (le_max_left _ _)
  have hVcoord (i : Fin d) (z : ℝ × Phase d) :
      V z i = fderiv ℝ χ z (0, Phase.mk 0 (EuclideanSpace.single i 1)) :=
    localChainNonlinearLimit_gradPCoordTime χ (hχ.of_le (by norm_num)) z i
  let uχ : ℝ × Phase d → ℝ := fun z => χ z • u z
  let Gχ : ℝ × Phase d → Pos d := fun z => χ z • G z + u z • V z
  let u₀ : ℝ × Phase d → ℝ := D.indicator uχ
  let G₀ : ℝ × Phase d → Pos d := D.indicator Gχ
  have hUlocχ : MemLp u 2 (volume.restrict Kχ) := hu Kχ hKχ hKχD
  have hGlocχ : MemLp G 2 (volume.restrict Kχ) := hGmem Kχ hKχ hKχD
  have hχbound : ∀ z, ‖χ z‖ ≤ 1 := by
    intro z
    rcases hχrange ⟨z, rfl⟩ with ⟨hlo, hhi⟩
    rw [Real.norm_eq_abs, abs_of_nonneg hlo]
    exact hhi
  have hVmeas : AEStronglyMeasurable V (volume.restrict Kχ) :=
    hVdata.1.aestronglyMeasurable.restrict
  have hχmeas : AEStronglyMeasurable χ (volume.restrict Kχ) :=
    hχ.continuous.aestronglyMeasurable.restrict
  have hχLpTop : MemLp χ ⊤ (volume.restrict Kχ) :=
    memLp_top_of_bound hχmeas 1 (Filter.Eventually.of_forall hχbound)
  have hVLpTop : MemLp V ⊤ (volume.restrict Kχ) :=
    memLp_top_of_bound hVmeas CV' (Filter.Eventually.of_forall hVbound)
  have hGχLp : MemLp (fun z => χ z • G z) 2 (volume.restrict Kχ) := by
    exact hχLpTop.smul hGlocχ
  have huVLp : MemLp (fun z => u z • V z) 2 (volume.restrict Kχ) := by
    exact hUlocχ.smul hVLpTop
  have hGχLp' : MemLp Gχ 2 (volume.restrict Kχ) := by
    change MemLp ((fun z => χ z • G z) + fun z => u z • V z) 2
      (volume.restrict Kχ)
    exact hGχLp.add huVLp
  have huχLp : MemLp uχ 2 (volume.restrict Kχ) := by
    exact hχLpTop.mul hUlocχ
  have hU₀Lp : MemLp u₀ 2 volume := by
    have hmem : MemLp (Kχ.indicator uχ) 2 volume :=
      (memLp_indicator_iff_restrict hKχ.measurableSet.nullMeasurableSet).2 huχLp
    have heq : u₀ = Kχ.indicator uχ := by
      funext z
      by_cases hz : z ∈ Kχ
      · simp [u₀, Kχ, hz, hχD hz]
      · have hzero : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
        simp [u₀, uχ, Kχ, hz, hzero]
    rw [heq]
    exact hmem
  have hG₀Lp : MemLp G₀ 2 volume := by
    have hmem : MemLp (Kχ.indicator Gχ) 2 volume :=
      (memLp_indicator_iff_restrict hKχ.measurableSet.nullMeasurableSet).2 hGχLp'
    have heq : G₀ = Kχ.indicator Gχ := by
      funext z
      by_cases hz : z ∈ Kχ
      · simp [G₀, Kχ, hz, hχD hz]
      · have hzero : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
        have hVzero : V z = 0 := by
          ext i
          rw [hVcoord]
          have hfd : fderiv ℝ χ z = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hz
          simp [hfd]
        simp [G₀, Gχ, Kχ, hz, hzero, hVzero]
    rw [heq]
    exact hmem
  haveI instCauchyLocalNonlinearLimitFiniteKχ :
      IsFiniteMeasure (volume.restrict Kχ) := ⟨by
        rw [Measure.restrict_apply_univ]
        exact hKχ.measure_lt_top⟩
  have huIntKχ : Integrable u (volume.restrict Kχ) :=
    hUlocχ.integrable (by norm_num)
  have hGIntKχ : Integrable G (volume.restrict Kχ) :=
    hGlocχ.integrable (by norm_num)
  have hχuInt : Integrable uχ (volume.restrict Kχ) := by
    have h := huIntKχ.bdd_mul (c := 1) hχmeas
      (Filter.Eventually.of_forall fun z => hχbound z)
    simpa [uχ, smul_eq_mul, mul_comm] using h
  have hχGInt : Integrable (fun z => χ z • G z) (volume.restrict Kχ) :=
    hGIntKχ.bdd_smul 1 hχmeas (Filter.Eventually.of_forall hχbound)
  have huVInt : Integrable (fun z => u z • V z) (volume.restrict Kχ) := by
    exact huIntKχ.smul_bdd CV' hVmeas (Filter.Eventually.of_forall hVbound)
  have hGχInt : Integrable Gχ (volume.restrict Kχ) := by
    change Integrable ((fun z => χ z • G z) + fun z => u z • V z)
      (volume.restrict Kχ)
    exact hχGInt.add huVInt
  have hU₀Int : Integrable u₀ volume := by
    have hmem : Integrable (Kχ.indicator uχ) volume :=
      (integrable_indicator_iff hKχ.measurableSet).2 hχuInt
    rw [show u₀ = Kχ.indicator uχ from by
      funext z
      by_cases hz : z ∈ Kχ
      · simp [u₀, Kχ, hz, hχD hz]
      · have hzero : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
        simp [u₀, uχ, Kχ, hz, hzero]]
    exact hmem
  have hG₀Int : Integrable G₀ volume := by
    have hmem : Integrable (Kχ.indicator Gχ) volume :=
      (integrable_indicator_iff hKχ.measurableSet).2 hGχInt
    rw [show G₀ = Kχ.indicator Gχ from by
      funext z
      by_cases hz : z ∈ Kχ
      · simp [G₀, Kχ, hz, hχD hz]
      · have hzero : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
        have hVzero : V z = 0 := by
          ext i
          rw [hVcoord]
          have hfd : fderiv ℝ χ z = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hz
          simp [hfd]
        simp [G₀, Gχ, Kχ, hz, hzero, hVzero]]
    exact hmem
  have hweak₀ : ∀ i : Fin d, TauCeti.HasWeakLineDerivOn
      (volume : Measure (ℝ × Phase d)) ⟨Set.univ, isOpen_univ⟩ u₀
      (fun z => G₀ z i) (0, Phase.mk 0 (EuclideanSpace.single i 1)) := by
    intro i
    let v : ℝ × Phase d := (0, Phase.mk 0 (EuclideanSpace.single i 1))
    have hprod := (hweakLines i).contDiff_smul (ψ := χ) hχ
    have hext := hprod.indicator_of_isClosed
      (V := (⟨Set.univ, isOpen_univ⟩ : TopologicalSpace.Opens (ℝ × Phase d)))
      (K := Kχ)
      (isClosed_tsupport (f := χ)) (by
        intro z hz
        exact hχD hz.2)
      (by
        filter_upwards with z hzK
        have hzero : χ z = 0 := image_eq_zero_of_notMem_tsupport hzK
        simp [hzero])
      (by
        filter_upwards with z hzK
        have hzero : χ z = 0 := image_eq_zero_of_notMem_tsupport hzK
        have hfd : fderiv ℝ χ z = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hzK
        simp [hzero, hfd])
    apply hext.congr_ae_deriv
    filter_upwards with z
    by_cases hz : z ∈ D
    · simp [G₀, Gχ, hz, hVcoord]
      ring
    · have hzK : z ∉ Kχ := fun h => hz (hχD h)
      have hzero : χ z = 0 := image_eq_zero_of_notMem_tsupport hzK
      have hfd : fderiv ℝ χ z = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hzK
      have hVzero : V z = 0 := by
        ext j
        rw [hVcoord]
        simp [hfd]
      simp [G₀, hz]
  have hU₀loc : LocallyMemLpOn (volume.prod volume) Set.univ u₀ := by
    intro K' hK' hK'U
    exact (hU₀Lp.mono_measure Measure.restrict_le_self)
  have hG₀loc : LocallyMemLpOn (volume.prod volume) Set.univ G₀ := by
    intro K' hK' hK'U
    exact (hG₀Lp.mono_measure Measure.restrict_le_self)
  have hsmallG := localChainNonlinearLimit_phaseVectorConvolutionLp φ hφ δ hδlim
    Set.univ isOpen_univ K hK (by intro z hz; trivial) G₀ hG₀loc
  have hχoneOpen : K ⊆ interior {z | χ z = 1} := by
    intro z hz
    exact mem_interior_iff_mem_nhds.mpr (hχone z hz)
  obtain ⟨ρ, hρ, hρχ⟩ := hK.exists_cthickening_subset_open isOpen_interior hχoneOpen
  have hρevent : ∀ᶠ n in atTop, (δ n).1 < ρ :=
    hδlim.eventually (Iio_mem_nhds hρ)
  have hU₀prod : Integrable u₀ ((volume : Measure ℝ).prod (volume : Measure (Phase d))) := by
    simpa only [Measure.volume_eq_prod] using hU₀Int
  have hU₀slice : ∀ᵐ t ∂(volume : Measure ℝ),
      Integrable (fun y : Phase d => u₀ (t,y)) volume := by
    simpa using hU₀prod.prod_right_ae
  have hU₀sliceProd : ∀ᵐ z ∂((volume : Measure ℝ).prod (volume : Measure (Phase d))),
      Integrable (fun y : Phase d => u₀ (z.1,y)) volume :=
    localChainNonlinearLimit_aeProd_of_ae_forall volume volume (by
      filter_upwards [hU₀slice] with t ht
      intro x
      exact ht)
  have hG₀eqAt (w : ℝ × Phase d) (hw : w ∈ Metric.cthickening ρ K) :
      G₀ w = G w := by
    have hχw : χ w = 1 := interior_subset (hρχ hw)
    have hwKχ : w ∈ Kχ := subset_tsupport χ (Function.mem_support.mpr (by
      rw [hχw]
      norm_num))
    have hχconst : ∀ᶠ y in 𝓝 w, χ y = 1 :=
      mem_interior_iff_mem_nhds.mp (hρχ hw)
    have hconst : HasFDerivAt (fun _ : ℝ × Phase d => (1 : ℝ)) 0 w :=
      hasFDerivAt_const (𝕜 := ℝ) (E := ℝ × Phase d) (F := ℝ) (1 : ℝ) w
    have hFconst : HasFDerivAt χ 0 w := hconst.congr_of_eventuallyEq hχconst
    have hFχ : HasFDerivAt χ (fderiv ℝ χ w) w :=
      (hχ.differentiable (by norm_num)).differentiableAt.hasFDerivAt
    have hfd : fderiv ℝ χ w = 0 := hFχ.unique hFconst
    have hVzero : V w = 0 := by
      ext i
      rw [hVcoord, hfd]
      simp
    have hχG : Gχ w = G w := by
      simp [Gχ, hχw, hVzero]
    simp [G₀, hχD hwKχ, hχG]
  have hG₀eqOnK : ∀ z ∈ K, G₀ z = G z := by
    intro z hz
    apply hG₀eqAt z
    exact Metric.mem_cthickening_of_dist_le z z ρ K hz (by simp [hρ.le])
  have hgradAE : ∀ᶠ n in atTop, ∀ᵐ z ∂(volume.restrict K),
      GKEK.gradP (fun w => spacetimePhaseMollify φ (δ n) u w.1 w.2) z =
        (∫ y, phaseMollifier φ (δ n) y • G₀ (z.1, z.2-y) ∂volume) := by
    filter_upwards [hρevent] with n hn
    let k : Phase d → ℝ := phaseMollifier φ (δ n)
    let σ : ℝ := (ρ - (δ n).1) / 2
    have hσ : 0 < σ := by dsimp [σ]; linarith
    have hσδ : σ + (δ n).1 < ρ := by dsimp [σ]; linarith
    have hkernel := phaseMollifier_isPhaseTest_and_support φ hφ (δ n)
    have hformula := localChainNonlinearLimit_phaseMollifyGradP u₀ G₀ hU₀Int hG₀Int
      hweak₀ φ hφ (δ n)
    have hformulaProd : ∀ᵐ z ∂((volume : Measure ℝ).prod (volume : Measure (Phase d))),
        GKEK.gradP (fun w => spacetimePhaseMollify φ (δ n) u₀ w.1 w.2) z =
          (∫ y, k y • G₀ (z.1,z.2-y) ∂volume) :=
      localChainNonlinearLimit_aeProd_of_ae_forall volume volume hformula
    have hMollEqOn (z : ℝ × Phase d) (hzK : z ∈ K)
        (w : ℝ × Phase d) (hw : dist z w < σ) :
        spacetimePhaseMollify φ (δ n) u w.1 w.2 =
          spacetimePhaseMollify φ (δ n) u₀ w.1 w.2 := by
      rw [localChainNonlinearLimit_spacetimeMollifyKernel,
        localChainNonlinearLimit_spacetimeMollifyKernel]
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : y ∈ tsupport k
      · have hyball : ‖y‖ ≤ (δ n).1 := by
          have hball := hkernel.2.1 hy
          simpa [Metric.mem_closedBall, dist_eq_norm] using hball
        let w' : ℝ × Phase d := (w.1,w.2-y)
        have hdist : dist z w' < ρ := by
          have htri : dist z w' ≤ dist z w + dist w w' := dist_triangle _ _ _
          have hww' : w - w' = (0,y) := by
            apply Prod.ext
            · simp [w']
            · change w.2 - (w.2-y) = y
              abel
          have hdistww' : dist w w' = ‖y‖ := by
            change ‖w - w'‖ = ‖y‖
            rw [hww']
            simp
          calc
            dist z w' ≤ dist z w + dist w w' := htri
            _ = dist z w + ‖y‖ := by rw [hdistww']
            _ ≤ dist z w + (δ n).1 := add_le_add_right hyball _
            _ < σ + (δ n).1 := by linarith
            _ < ρ := hσδ
        have hdist' : dist w' z ≤ ρ := by simpa [dist_comm] using hdist.le
        have hw'thick : w' ∈ Metric.cthickening ρ K :=
          Metric.mem_cthickening_of_dist_le w' z ρ K hzK hdist'
        have hχw' : χ w' = 1 := interior_subset (hρχ hw'thick)
        have hw'Kχ : w' ∈ Kχ := subset_tsupport χ (Function.mem_support.mpr (by
          rw [hχw']
          norm_num))
        have huEq : u₀ w' = u w' := by
          simp [u₀, uχ, hχD hw'Kχ, hχw']
        simp [w', huEq]
      · have hzero : k y = 0 := image_eq_zero_of_notMem_tsupport hy
        simp [k, hzero]
    have hgradCutEq : ∀ z ∈ K,
        Integrable (fun y : Phase d => u₀ (z.1,y)) volume →
        GKEK.gradP (fun w => spacetimePhaseMollify φ (δ n) u w.1 w.2) z =
          GKEK.gradP (fun w => spacetimePhaseMollify φ (δ n) u₀ w.1 w.2) z := by
      intro z hzK hsliceInt
      let m : Phase d → ℝ := fun x => spacetimePhaseMollify φ (δ n) u z.1 x
      let m₀ : Phase d → ℝ := fun x => spacetimePhaseMollify φ (δ n) u₀ z.1 x
      have hm₀ : ContDiff ℝ ∞ m₀ :=
        localChainNonlinearLimit_phaseMollifySmooth φ hφ (δ n)
          (fun y => u₀ (z.1,y)) hsliceInt.locallyIntegrable
      have hmEq : m =ᶠ[𝓝 z.2] m₀ := by
        filter_upwards [Metric.ball_mem_nhds z.2 hσ] with x hx
        have hdist : dist z (z.1,x) < σ := by
          calc
            dist z (z.1,x) = dist z.2 x := by
              exact dist_prod_same_left
            _ < σ := by
              simpa [dist_comm] using (Metric.mem_ball.mp hx)
        simpa [m, m₀] using hMollEqOn z hzK (z.1,x) hdist
      let phaseMap : Pos d → Phase d := fun p => Phase.mk z.2.q p
      have hphaseMapCD : ContDiff ℝ ∞ phaseMap := by
        exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
      have hphaseMap : Continuous phaseMap := hphaseMapCD.continuous
      have hphaseMapPoint : phaseMap z.2.p = z.2 := by
        apply (WithLp.equiv 2 (Pos d × Pos d)).injective
        apply Prod.ext <;> simp [phaseMap, Phase.mk, Phase.q, Phase.p,
          WithLp.equiv_apply, WithLp.ofLp_fst, WithLp.ofLp_snd]
      have hphaseTendsto : Tendsto phaseMap (𝓝 z.2.p) (𝓝 z.2) := by
        rw [← hphaseMapPoint]
        exact hphaseMap.continuousAt
      have hmEqP : ∀ᶠ p in 𝓝 z.2.p, m (phaseMap p) = m₀ (phaseMap p) :=
        hphaseTendsto hmEq
      let mP : Pos d → ℝ := fun p => m (phaseMap p)
      let m₀P : Pos d → ℝ := fun p => m₀ (phaseMap p)
      have hm₀P : ContDiff ℝ ∞ m₀P := hm₀.comp hphaseMapCD
      have hF₀ : HasFDerivAt m₀P (fderiv ℝ m₀P z.2.p) z.2.p :=
        (hm₀P.differentiable (by norm_num)).differentiableAt.hasFDerivAt
      have hF : HasFDerivAt mP (fderiv ℝ m₀P z.2.p) z.2.p :=
        hF₀.congr_of_eventuallyEq hmEqP
      have hfd : fderiv ℝ mP z.2.p = fderiv ℝ m₀P z.2.p := hF.fderiv
      have hgradCoord (f : Pos d → ℝ) (x : Pos d) (i : Fin d) :
          gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
        calc
          gradient f x i = inner ℝ (gradient f x) (EuclideanSpace.single i 1) := by
            rw [EuclideanSpace.inner_single_right]
            simp
          _ = fderiv ℝ f x (EuclideanSpace.single i 1) := inner_gradient_left
      ext i
      change gradient mP z.2.p i = gradient m₀P z.2.p i
      rw [hgradCoord, hgradCoord, hfd]
    have hprodAE : ∀ᵐ z ∂((volume : Measure ℝ).prod (volume : Measure (Phase d))),
        z ∈ K →
        GKEK.gradP (fun w => spacetimePhaseMollify φ (δ n) u w.1 w.2) z =
          (∫ y, k y • G₀ (z.1,z.2-y) ∂volume) := by
      filter_upwards [hformulaProd, hU₀sliceProd] with z hform hslice
      intro hzK
      rw [hgradCutEq z hzK hslice, hform]
    apply (ae_restrict_iff' hK.measurableSet).2
    exact hprodAE
  have hG₀eqAE : ∀ᵐ z ∂(volume.restrict K), G₀ z = G z := by
    apply (ae_restrict_iff' hK.measurableSet).2
    filter_upwards with z hz
    exact hG₀eqOnK z hz
  have hconvAE : ∀ᶠ n in atTop,
      eLpNorm
        (fun z => GKEK.gradP
          (fun w => spacetimePhaseMollify φ (δ n) u w.1 w.2) z - G z)
        2 (volume.restrict K) =
      eLpNorm
        (fun z => (∫ y, phaseMollifier φ (δ n) y • G₀ (z.1,z.2-y) ∂volume) - G₀ z)
        2 (volume.restrict K) := by
    filter_upwards [hgradAE] with n hAE
    apply eLpNorm_congr_ae
    filter_upwards [hAE, hG₀eqAE] with z hzgrad hzG
    rw [hzgrad, hzG]
  have hGmemK : MemLp G 2 (volume.restrict K) := hGmem K hK hKD
  have hconvRev : ∀ᶠ n in atTop,
      eLpNorm
          (fun z => (∫ y, phaseMollifier φ (δ n) y • G₀ (z.1,z.2-y) ∂volume) - G₀ z)
          2 (volume.restrict K) =
        eLpNorm
          (fun z => GKEK.gradP
            (fun w => spacetimePhaseMollify φ (δ n) u w.1 w.2) z - G z)
          2 (volume.restrict K) :=
    Filter.Eventually.mono hconvAE (fun _ h => h.symm)
  exact ⟨hGmemK, hsmallG.congr' hconvRev⟩

private theorem localChainNonlinearLimit_commutatorLimits {d : ℕ}
    (U : Pos d → ℝ) (γ : ℝ) (hγ : 0 < γ) (direction : GKEK.KineticOperatorDirection)
    (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K) (hKsub : K ⊆ D)
    (u : ℝ × Phase d → ℝ) (hu : LocallyMemLpOn (volume.prod volume) D u)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : ℕ → {δ : ℝ // 0 < δ}) (hδlim : Tendsto (fun n => (δ n).1) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (fun z => commutator u direction γ φ (δ n) z.1 z.2) 2
      (volume.restrict K)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm
      (fun z => forceCommutator U φ (δ n) u z.1 z.2) 2
      (volume.restrict K)) atTop (𝓝 0) := by
  have hsmall := kineticForceCommutatorOn U φ hφ direction γ hγ D hD
    (by simpa [GKEK.projQ] using hUloc) u hu K hK hKsub
  constructor
  · apply tendsto_order.2
    constructor
    · intro a ha
      exact False.elim (not_lt_of_ge bot_le ha)
    · intro a ha
      let η : ℝ≥0∞ := min a 1
      have hη : 0 < η := lt_min ha (by norm_num)
      obtain ⟨δ₀, hδ₀, hδsmall⟩ := hsmall η hη
      have hδevent : ∀ᶠ n in atTop, (δ n).1 < δ₀ :=
        hδlim.eventually (Iio_mem_nhds hδ₀)
      filter_upwards [hδevent] with n hn
      have hdata := hδsmall (δ n) hn
      exact lt_of_lt_of_le hdata.2.1 (min_le_left a 1)
  · apply tendsto_order.2
    constructor
    · intro a ha
      exact False.elim (not_lt_of_ge bot_le ha)
    · intro a ha
      let η : ℝ≥0∞ := min a 1
      have hη : 0 < η := lt_min ha (by norm_num)
      obtain ⟨δ₀, hδ₀, hδsmall⟩ := hsmall η hη
      have hδevent : ∀ᶠ n in atTop, (δ n).1 < δ₀ :=
        hδlim.eventually (Iio_mem_nhds hδ₀)
      filter_upwards [hδevent] with n hn
      have hdata := hδsmall (δ n) hn
      exact lt_of_lt_of_le hdata.2.2 (min_le_left a 1)

private theorem localChainNonlinearLimit_eventuallyMemLp
    {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure α} {p : ℝ≥0∞} (f : α → F) (hf : MemLp f p μ)
    (g : ℕ → α → F)
    (hconv : Tendsto (fun n => eLpNorm (g n - f) p μ) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, MemLp (g n) p μ := by
  have hsmall : ∀ᶠ n in atTop, eLpNorm (g n - f) p μ < 1 :=
    hconv.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [hsmall] with n hn
  have hdifference : MemLp (g n - f) p μ :=
    memLp_iff.mpr (lt_trans hn (by norm_num))
  have hadd := hf.add hdifference
  have heq : (fun x => f x + (g n x - f x)) = g n := by
    funext x
    simp
  exact heq ▸ hadd

set_option linter.style.haveILetI false in
/-- Partial result for the nonlinear limit step in the proof of Lemma (ca:lem:local-chain-rule):
local mollification converges for the scalar data and both commutator errors, and the scalar
mollifications are eventually locally square-integrable. -/
theorem localChainRuleNonlinearLimit_basicLimits {d : ℕ}
    (U : Pos d → ℝ) (γ : ℝ) (hγ : 0 < γ)
    (direction : GKEK.KineticOperatorDirection)
    (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K) (hKsub : K ⊆ D)
    (u r : ℝ × Phase d → ℝ)
    (hgraph : LocallyMemLpOn (volume.prod volume) D u ∧
      LocallyMemLpOn (volume.prod volume) D r)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : ℕ → {δ : ℝ // 0 < δ})
    (hδlim : Tendsto (fun n => (δ n).1) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (fun z => spacetimePhaseMollify φ (δ n) u z.1 z.2 - u z) 2
      (volume.restrict K)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm
      (fun z => spacetimePhaseMollify φ (δ n) r z.1 z.2 - r z) 2
      (volume.restrict K)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm
      (fun z => commutator u direction γ φ (δ n) z.1 z.2) 2
      (volume.restrict K)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm
      (fun z => forceCommutator U φ (δ n) u z.1 z.2) 2
      (volume.restrict K)) atTop (𝓝 0) ∧
    MemLp u 2 (volume.restrict K) ∧ MemLp r 2 (volume.restrict K) ∧
    (∀ᶠ n in atTop, MemLp
      (fun z => spacetimePhaseMollify φ (δ n) u z.1 z.2) 2 (volume.restrict K) ∧
      MemLp (fun z => spacetimePhaseMollify φ (δ n) r z.1 z.2) 2
        (volume.restrict K)) := by
  classical
  have huConv := localChainNonlinearLimit_phaseMollifyLp φ hφ δ hδlim D hD K hK hKsub u
    hgraph.1
  have hrConv := localChainNonlinearLimit_phaseMollifyLp φ hφ δ hδlim D hD K hK hKsub r
    hgraph.2
  have hcommForce := localChainNonlinearLimit_commutatorLimits U γ hγ direction D hD
    hUloc K hK hKsub u hgraph.1 φ hφ δ hδlim
  have huMem : MemLp u 2 (volume.restrict K) := hgraph.1 K hK hKsub
  have hrMem : MemLp r 2 (volume.restrict K) := hgraph.2 K hK hKsub
  have huδMem : ∀ᶠ n in atTop, MemLp
      (fun z => spacetimePhaseMollify φ (δ n) u z.1 z.2) 2 (volume.restrict K) :=
    localChainNonlinearLimit_eventuallyMemLp (α := ℝ × Phase d) (F := ℝ)
      (μ := volume.restrict K) (p := 2) u huMem
      (fun n z => spacetimePhaseMollify φ (δ n) u z.1 z.2) huConv
  have hrδMem : ∀ᶠ n in atTop, MemLp
      (fun z => spacetimePhaseMollify φ (δ n) r z.1 z.2) 2 (volume.restrict K) :=
    localChainNonlinearLimit_eventuallyMemLp (α := ℝ × Phase d) (F := ℝ)
      (μ := volume.restrict K) (p := 2) r hrMem
      (fun n z => spacetimePhaseMollify φ (δ n) r z.1 z.2) hrConv
  refine ⟨huConv, ⟨hrConv, ⟨hcommForce.1, ⟨hcommForce.2, ⟨huMem, ⟨hrMem, ?_⟩⟩⟩⟩⟩⟩
  filter_upwards [huδMem, hrδMem] with n hU hR
  exact ⟨hU, hR⟩

/-- The linear and gradient convergence portion of the nonlinear limit step in the proof of Lemma
(ca:lem:local-chain-rule). -/
theorem localChainRuleNonlinearLimit_coreLimits {d : ℕ}
    (U : Pos d → ℝ) (γ : ℝ) (hγ : 0 < γ)
    (direction : GKEK.KineticOperatorDirection)
    (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K) (hKsub : K ⊆ D)
    (u r : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hgraph : LocallyMemLpOn (volume.prod volume) D u ∧
      LocallyMemLpOn (volume.prod volume) D r ∧
      LocallyMemLpOn (volume.prod volume) D G)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn D u G)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : ℕ → {δ : ℝ // 0 < δ})
    (hδlim : Tendsto (fun n => (δ n).1) atTop (𝓝 0)) :
    let uδ : ℕ → ℝ × Phase d → ℝ :=
      fun n z => spacetimePhaseMollify φ (δ n) u z.1 z.2
    let rδ : ℕ → ℝ × Phase d → ℝ :=
      fun n z => spacetimePhaseMollify φ (δ n) r z.1 z.2
    let Cδ : ℕ → ℝ × Phase d → ℝ :=
      fun n z => commutator u direction γ φ (δ n) z.1 z.2
    let Fδ : ℕ → ℝ × Phase d → Pos d :=
      fun n z => forceCommutator U φ (δ n) u z.1 z.2
    Tendsto (fun n => eLpNorm (uδ n - u) 2 (volume.restrict K)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (rδ n - r) 2 (volume.restrict K)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (Cδ n) 2 (volume.restrict K)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (Fδ n) 2 (volume.restrict K)) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, MemLp (uδ n) 2 (volume.restrict K) ∧
      MemLp (GKEK.gradP (uδ n)) 2 (volume.restrict K)) ∧
    MemLp u 2 (volume.restrict K) ∧ MemLp G 2 (volume.restrict K) ∧
    Tendsto (fun n => eLpNorm (fun z => GKEK.gradP (uδ n) z - G z) 2
      (volume.restrict K)) atTop (𝓝 0) := by
  classical
  dsimp
  have hbasic := localChainRuleNonlinearLimit_basicLimits U γ hγ direction D hD hUloc
    K hK hKsub u r ⟨hgraph.1, hgraph.2.1⟩ φ hφ δ hδlim
  rcases hbasic with ⟨huc, hrc, hcomm, hforce, huMem, _hrMem, hmoll⟩
  obtain ⟨hGmem, hGconv⟩ := localChainRuleNonlinearLimit_gradientLimits D hD K hK hKsub
    u G hgraph.1 hgraph.2.2 hG φ hφ δ hδlim
  have hgradMem : ∀ᶠ n in atTop,
      MemLp (fun z => GKEK.gradP
        (fun w => spacetimePhaseMollify φ (δ n) u w.1 w.2) z)
        2 (volume.restrict K) := by
    exact localChainNonlinearLimit_eventuallyMemLp (α := ℝ × Phase d) (F := Pos d)
      (μ := volume.restrict K) (p := 2) G hGmem
      (fun n z => GKEK.gradP
        (fun w => spacetimePhaseMollify φ (δ n) u w.1 w.2) z) hGconv
  refine ⟨huc, hrc, hcomm, hforce, ?_, huMem, hGmem, ?_⟩
  · filter_upwards [hmoll, hgradMem] with n huPair hgrad
    exact ⟨huPair.1, hgrad⟩
  · exact hGconv

private theorem localChainNonlinearLimit_betaPrimeL2
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (u : α → ℝ) (v : ℕ → α → ℝ) (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (M : ℝ) (hM : 0 ≤ M)
    (hu : MemLp u 2 μ) (hv : ∀ᶠ n in atTop, MemLp (v n) 2 μ)
    (huBound : ∀ᵐ x ∂μ, ‖u x‖ ≤ M)
    (hvBound : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖v n x‖ ≤ M)
    (hconv : Tendsto (fun n => eLpNorm (v n - u) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => deriv β (v n x) - deriv β (u x)) 2 μ)
      atTop (𝓝 0) := by
  classical
  let S : Set ℝ := Set.Icc (-M) M
  have hS : IsCompact S := isCompact_Icc
  have hβ' : ContDiff ℝ 1 (deriv β) := hβ.deriv'
  have hβ'' : Continuous (deriv (deriv β)) :=
    hβ'.continuous_deriv (by norm_num)
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn
    (continuous_norm.comp_continuousOn hβ''.continuousOn)
  have hBnonneg : 0 ≤ B := by
    have hzero : (0 : ℝ) ∈ S := by simp [S, hM]
    exact le_trans (norm_nonneg _) (hB 0 hzero)
  let C : NNReal := B.toNNReal
  have hβ''bound : ∀ x ∈ S, ‖deriv (deriv β) x‖₊ ≤ C := by
    intro x hx
    change ‖deriv (deriv β) x‖₊ ≤ B.toNNReal
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal B hBnonneg]
    simpa using hB x hx
  have hLip : LipschitzOnWith C (deriv β) S :=
    Convex.lipschitzOnWith_of_nnNorm_deriv_le
      (fun x _ => hβ.differentiable_deriv_two.differentiableAt)
      hβ''bound (convex_Icc (-M) M)
  have hu' : AEStronglyMeasurable (fun x => deriv β (u x)) μ :=
    hβ'.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable
  have hboundEventually : ∀ᶠ n in atTop,
      ∀ᵐ x ∂μ, ‖deriv β (v n x) - deriv β (u x)‖ ≤
        (C : ℝ) * ‖v n x - u x‖ := by
    filter_upwards [hvBound] with n hn
    filter_upwards [hn, huBound] with x hvx hux
    have hvx' : v n x ∈ S := by
      change -M ≤ v n x ∧ v n x ≤ M
      exact abs_le.mp (by simpa [Real.norm_eq_abs] using hvx)
    have hux' : u x ∈ S := by
      change -M ≤ u x ∧ u x ≤ M
      exact abs_le.mp (by simpa [Real.norm_eq_abs] using hux)
    have hle := hLip.dist_le_mul (v n x) hvx' (u x) hux'
    simpa [Real.dist_eq, dist_eq_norm] using hle
  have hnormEventually : ∀ᶠ n in atTop,
      eLpNorm (fun x => deriv β (v n x) - deriv β (u x)) 2 μ ≤
        ‖(C : ℝ)‖ₑ * eLpNorm (v n - u) 2 μ := by
    filter_upwards [hv, hboundEventually] with n hn hpoint
    have hmeas : AEStronglyMeasurable
        (fun x => deriv β (v n x) - deriv β (u x)) μ :=
      (hβ'.continuous.comp_aestronglyMeasurable hn.aestronglyMeasurable).sub hu'
    have hpoint' : ∀ᵐ x ∂μ,
        ‖deriv β (v n x) - deriv β (u x)‖ ≤
          ‖(C : ℝ) • (v n x - u x)‖ := by
      filter_upwards [hpoint] with x hx
      simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg C.2] using hx
    calc
      eLpNorm (fun x => deriv β (v n x) - deriv β (u x)) 2 μ ≤
          eLpNorm (fun x => (C : ℝ) • (v n x - u x)) 2 μ :=
        eLpNorm_mono_ae hmeas hpoint'
      _ = ‖(C : ℝ)‖ₑ * eLpNorm (v n - u) 2 μ := by
        have hfun : (fun x => (C : ℝ) • (v n x - u x)) =
            (C : ℝ) • (v n - u) := by
          funext x
          simp
        rw [hfun, eLpNorm_const_smul]
  have hscale : Tendsto
      (fun n => ‖(C : ℝ)‖ₑ * eLpNorm (v n - u) 2 μ) atTop (𝓝 0) := by
    have hCtop : ‖(C : ℝ)‖ₑ ≠ (∞ : ℝ≥0∞) := by simp
    simpa using ENNReal.Tendsto.const_mul hconv (Or.inr hCtop)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  filter_upwards [hscale.eventually (Iio_mem_nhds hε), hnormEventually] with n hs hn
  exact (hn.trans_lt hs).le

private theorem localChainNonlinearLimit_betaPrimeBound
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (M : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Set.Icc (-M) M, ‖deriv β x‖ ≤ B := by
  have hβ' : ContDiff ℝ 1 (deriv β) := hβ.deriv'
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_norm.comp_continuousOn hβ'.continuous.continuousOn)
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro x hx
  simpa only [Function.comp_apply, norm_norm] using
    (hB x hx).trans (le_max_left _ _)

private theorem localChainNonlinearLimit_boundedProductL1
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hμ : μ Set.univ < (∞ : ℝ≥0∞))
    (f g : ℕ → α → ℝ) (B : ℝ) (_hB : 0 ≤ B)
    (hf : ∀ᶠ n in atTop, AEStronglyMeasurable (f n) μ)
    (hg : ∀ᶠ n in atTop, MemLp (g n) 2 μ)
    (hbound : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖f n x‖ ≤ B)
    (hconv : Tendsto (fun n => eLpNorm (g n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => f n x * g n x) 1 μ)
      atTop (𝓝 0) := by
  have hvolConst : μ Set.univ ^ (1 / (2 : ℝ)) < (∞ : ℝ≥0∞) :=
    ENNReal.rpow_lt_top_of_nonneg (by positivity : 0 ≤ (1 / (2 : ℝ))) hμ.ne
  have hBtop : ENNReal.ofReal B ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hscale : Tendsto
      (fun n => ENNReal.ofReal B * μ Set.univ ^ (1 / (2 : ℝ)) *
        eLpNorm (g n) 2 μ) atTop (𝓝 0) := by
    have hconst : (ENNReal.ofReal B * μ Set.univ ^ (1 / (2 : ℝ))) ≠
        (∞ : ℝ≥0∞) := ENNReal.mul_ne_top hBtop hvolConst.ne
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      ENNReal.Tendsto.const_mul hconv (Or.inr hconst)
  have hboundProduct : ∀ᶠ n in atTop,
      eLpNorm (fun x => f n x * g n x) 1 μ ≤
        ENNReal.ofReal B * μ Set.univ ^ (1 / (2 : ℝ)) * eLpNorm (g n) 2 μ := by
    filter_upwards [hf, hg, hbound] with n hfn hgn hbn
    have hfTop : MemLp (f n) (⊤ : ℝ≥0∞) μ :=
      memLp_top_of_bound hfn B hbn
    have hfTopNorm : eLpNorm (f n) (⊤ : ℝ≥0∞) μ ≤ ENNReal.ofReal B := by
      have hle := eLpNorm_le_of_ae_bound (p := (⊤ : ℝ≥0∞))
        hfTop.aestronglyMeasurable hbn
      simpa using hle
    have hprodMeas : AEStronglyMeasurable (fun x => f n x * g n x) μ :=
      hfn.mul hgn.aestronglyMeasurable
    have hprodL2 : eLpNorm (fun x => f n x * g n x) 2 μ ≤
        eLpNorm (f n) (⊤ : ℝ≥0∞) μ * eLpNorm (g n) 2 μ := by
      simpa using (eLpNorm_le_eLpNorm_top_mul_eLpNorm_of_pos
        (2 : ℝ≥0∞) (fun x y : ℝ => x * y) (1 : NNReal) continuous_mul
        (f := f n) (g := g n)
        (Filter.Eventually.of_forall fun _ => by simp) (by norm_num))
    have hprodL1 : eLpNorm (fun x => f n x * g n x) 1 μ ≤
        eLpNorm (fun x => f n x * g n x) 2 μ *
          μ Set.univ ^ (1 / (2 : ℝ)) := by
      convert eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (p := (1 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)) (by norm_num) hprodMeas
        using 1
      norm_num
    calc
      eLpNorm (fun x => f n x * g n x) 1 μ ≤
          eLpNorm (fun x => f n x * g n x) 2 μ *
            μ Set.univ ^ (1 / (2 : ℝ)) := hprodL1
      _ ≤ eLpNorm (f n) (⊤ : ℝ≥0∞) μ * eLpNorm (g n) 2 μ *
            μ Set.univ ^ (1 / (2 : ℝ)) := by gcongr
      _ ≤ ENNReal.ofReal B * eLpNorm (g n) 2 μ *
            μ Set.univ ^ (1 / (2 : ℝ)) := by gcongr
      _ = ENNReal.ofReal B * μ Set.univ ^ (1 / (2 : ℝ)) *
            eLpNorm (g n) 2 μ := by ac_rfl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscale
    (Filter.Eventually.of_forall fun _ => bot_le) hboundProduct

private theorem localChainNonlinearLimit_gibbsDensityBound {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (_hε : 0 < ε)
    (D : Set (ℝ × Phase d))
    (hUloc : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ z ∈ K, GKEK.gibbsDensity U ε z.2 ≤ B) ∧
      ContinuousOn (fun z : ℝ × Phase d => GKEK.gibbsDensity U ε z.2) K := by
  let Kp : Set (Phase d) := Prod.snd '' K
  have hKp : IsCompact Kp := hK.image continuous_snd
  have hKpD : Kp ⊆ Prod.snd '' D := by
    rintro x ⟨z, hz, rfl⟩
    exact ⟨z, hKD hz, rfl⟩
  have hqcont : Continuous (Phase.q : Phase d → Pos d) :=
    WithLp.continuous_fst 2 (Pos d) (Pos d)
  have hUqD : ContinuousOn U (Phase.q '' (Prod.snd '' D)) := hUloc.continuousOn
  have hUq : ContinuousOn U (Phase.q '' Kp) := hUqD.mono (by
    rintro q ⟨x, hx, rfl⟩
    exact ⟨x, hKpD hx, rfl⟩)
  have hUcomp : ContinuousOn (fun x : Phase d => U x.q) Kp := by
    apply hUq.comp hqcont.continuousOn
    intro x hx
    exact ⟨x, hx, rfl⟩
  have hkinetic : ContinuousOn (fun x : Phase d => ‖x.p‖ ^ 2 / 2) Kp :=
    (((continuous_norm.comp (WithLp.continuous_snd 2 (Pos d) (Pos d))).pow 2)
      ).div_const 2 |>.continuousOn
  have hham : ContinuousOn (fun x : Phase d => GKEK.ham U x) Kp := by
    change ContinuousOn (fun x : Phase d => U x.q + ‖x.p‖ ^ 2 / 2) Kp
    exact hUcomp.add hkinetic
  have hρ : ContinuousOn (fun x : Phase d => GKEK.gibbsDensity U ε x) Kp := by
    change ContinuousOn (fun x : Phase d => Real.exp (-GKEK.ham U x / ε)) Kp
    exact Real.continuous_exp.comp_continuousOn (hham.neg.div_const ε)
  have hρK : ContinuousOn (fun z : ℝ × Phase d => GKEK.gibbsDensity U ε z.2) K := by
    apply hρ.comp continuous_snd.continuousOn
    intro z hz
    exact ⟨z, hz, rfl⟩
  obtain ⟨c, hc⟩ := hKp.bddAbove_image hρ
  refine ⟨max c 0, le_max_right _ _, ?_, hρK⟩
  intro z hz
  have hzc : z.2 ∈ Kp := ⟨z, hz, rfl⟩
  exact (hc ⟨z.2, hzc, rfl⟩).trans (le_max_left _ _)

private theorem localChainNonlinearLimit_sourceL1
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hμ : μ Set.univ < (∞ : ℝ≥0∞))
    (u : α → ℝ) (v : ℕ → α → ℝ) (r : α → ℝ) (rδ : ℕ → α → ℝ)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (M : ℝ) (hM : 0 ≤ M)
    (hu : MemLp u 2 μ) (hr : MemLp r 2 μ)
    (hv : ∀ᶠ n in atTop, MemLp (v n) 2 μ)
    (hrδ : ∀ᶠ n in atTop, MemLp (rδ n) 2 μ)
    (huBound : ∀ᵐ x ∂μ, ‖u x‖ ≤ M)
    (hvBound : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖v n x‖ ≤ M)
    (huConv : Tendsto (fun n => eLpNorm (v n - u) 2 μ) atTop (𝓝 0))
    (hrConv : Tendsto (fun n => eLpNorm (rδ n - r) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (fun x => deriv β (v n x) * rδ n x - deriv β (u x) * r x) 1 μ)
      atTop (𝓝 0) := by
  classical
  obtain ⟨B, hB, hβBound⟩ := localChainNonlinearLimit_betaPrimeBound β hβ M
  let b : ℕ → α → ℝ := fun n x => deriv β (v n x)
  let b₀ : α → ℝ := fun x => deriv β (u x)
  have hbBound : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖b n x‖ ≤ B := by
    filter_upwards [hvBound] with n hn
    filter_upwards [hn, huBound] with x hvx hux
    have hvx' : v n x ∈ Set.Icc (-M) M := by
      change -M ≤ v n x ∧ v n x ≤ M
      exact abs_le.mp (by simpa [Real.norm_eq_abs] using hvx)
    exact hβBound _ hvx'
  have hβ' : ContDiff ℝ 1 (deriv β) := hβ.deriv'
  have hbMem : ∀ᶠ n in atTop, MemLp (b n) (⊤ : ℝ≥0∞) μ := by
    filter_upwards [hv, hbBound] with n hmem hbound
    exact memLp_top_of_bound
      (hβ'.continuous.comp_aestronglyMeasurable hmem.aestronglyMeasurable) B hbound
  have hβ'conv := localChainNonlinearLimit_betaPrimeL2 μ u v β hβ M hM hu hv
    huBound hvBound huConv
  have hBenn : ENNReal.ofReal B ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hbNorm : ∀ᶠ n in atTop,
      eLpNorm (b n) (∞ : ℝ≥0∞) μ ≤ ENNReal.ofReal B := by
    filter_upwards [hbBound, hbMem] with n hbound hmem
    have hle := eLpNorm_le_of_ae_bound (p := (⊤ : ℝ≥0∞))
      hmem.aestronglyMeasurable hbound
    simpa using hle
  have hrDiffNorm : Tendsto (fun n => eLpNorm (rδ n - r) 2 μ) atTop (𝓝 0) := hrConv
  have hvolConst : μ Set.univ ^ (1 / (2 : ℝ)) < (∞ : ℝ≥0∞) := by
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity : 0 ≤ (1 / (2 : ℝ)))
      hμ.ne
  have hfirstBound : ∀ᶠ n in atTop,
      eLpNorm (fun x => b n x * (rδ n x - r x)) 1 μ ≤
        ENNReal.ofReal B * eLpNorm (rδ n - r) 2 μ * μ Set.univ ^ (1 / (2 : ℝ)) := by
    filter_upwards [hbNorm, hrδ, hv] with n hnBound hnR hnV
    have hdiffMem : MemLp (rδ n - r) 2 μ := hnR.sub hr
    have hdiffMeas := hdiffMem.aestronglyMeasurable
    have hprodMeas : AEStronglyMeasurable (fun x => b n x * (rδ n x - r x)) μ := by
      exact ((hβ'.continuous.comp_aestronglyMeasurable hnV.aestronglyMeasurable).mul hdiffMeas)
    have hmul2 : eLpNorm (fun x => b n x * (rδ n x - r x)) 2 μ ≤
        eLpNorm (b n) (∞ : ℝ≥0∞) μ * eLpNorm (rδ n - r) 2 μ := by
      change eLpNorm (fun x => b n x * (rδ n x - r x)) 2 μ ≤
        eLpNorm (b n) (∞ : ℝ≥0∞) μ *
          eLpNorm (fun x => rδ n x - r x) 2 μ
      simpa using (eLpNorm_le_eLpNorm_top_mul_eLpNorm_of_pos
        (2 : ℝ≥0∞) (fun x y : ℝ => x * y) (1 : NNReal)
        (f := b n) (g := fun x => rδ n x - r x) continuous_mul
        (Filter.Eventually.of_forall fun _ => by simp) (by norm_num))
    have hmeas : AEStronglyMeasurable (fun x => b n x * (rδ n x - r x)) μ := hprodMeas
    have hmul1 : eLpNorm (fun x => b n x * (rδ n x - r x)) 1 μ ≤
        eLpNorm (fun x => b n x * (rδ n x - r x)) 2 μ *
          μ Set.univ ^ (1 / (2 : ℝ)) := by
      convert eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (p := (1 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)) (by norm_num) hmeas
        using 1
      norm_num
    calc
      eLpNorm (fun x => b n x * (rδ n x - r x)) 1 μ ≤
          eLpNorm (fun x => b n x * (rδ n x - r x)) 2 μ *
            μ Set.univ ^ (1 / (2 : ℝ)) := hmul1
      _ ≤ eLpNorm (b n) ∞ μ * eLpNorm (rδ n - r) 2 μ *
            μ Set.univ ^ (1 / (2 : ℝ)) := by gcongr
      _ ≤ ENNReal.ofReal B * eLpNorm (rδ n - r) 2 μ *
            μ Set.univ ^ (1 / (2 : ℝ)) := by gcongr
  have hfirstScale : Tendsto
      (fun n => ENNReal.ofReal B * eLpNorm (rδ n - r) 2 μ *
        μ Set.univ ^ (1 / (2 : ℝ))) atTop (𝓝 0) := by
    have hCtop : (ENNReal.ofReal B * μ Set.univ ^ (1 / (2 : ℝ))) ≠
        (∞ : ℝ≥0∞) :=
      ENNReal.mul_ne_top hBenn hvolConst.ne
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      ENNReal.Tendsto.const_mul hrDiffNorm (Or.inr hCtop)
  have hfirst : Tendsto
      (fun n => eLpNorm (fun x => b n x * (rδ n x - r x)) 1 μ)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfirstScale
      (Filter.Eventually.of_forall fun _ => bot_le) hfirstBound
  have hsecondBound : ∀ᶠ n in atTop,
      eLpNorm (fun x => (b n x - b₀ x) * r x) 1 μ ≤
        eLpNorm (b n - b₀) 2 μ * eLpNorm r 2 μ := by
    have hsmall := hβ'conv.eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
    filter_upwards [hsmall] with n hn
    have hdiff : MemLp (b n - b₀) 2 μ :=
      memLp_iff.mpr (lt_trans hn (by norm_num))
    have hprodMeas : AEStronglyMeasurable (fun x => (b n x - b₀ x) * r x) μ :=
      hdiff.aestronglyMeasurable.mul hr.aestronglyMeasurable
    have hmul : eLpNorm (fun x => (b n x - b₀ x) * r x) 1 μ ≤
        eLpNorm (b n - b₀) 2 μ * eLpNorm r 2 μ := by
      change eLpNorm (fun x => (b n x - b₀ x) * r x) 1 μ ≤
        eLpNorm (fun x => b n x - b₀ x) 2 μ * eLpNorm r 2 μ
      simpa using (eLpNorm_le_eLpNorm_mul_eLpNorm_of_pos
        (fun x y : ℝ => x * y) (1 : NNReal)
        (f := fun x => b n x - b₀ x) (g := r) continuous_mul
        (Filter.Eventually.of_forall fun _ => by simp) (by norm_num))
    exact hmul
  have hsecondScale : Tendsto
      (fun n => eLpNorm (b n - b₀) 2 μ * eLpNorm r 2 μ)
      atTop (𝓝 0) := by
    have hrTop : eLpNorm r 2 μ ≠ (∞ : ℝ≥0∞) := hr.eLpNorm_lt_top.ne
    change Tendsto (fun n => eLpNorm
      (fun x => deriv β (v n x) - deriv β (u x)) 2 μ * eLpNorm r 2 μ)
      atTop (𝓝 0)
    simpa [mul_comm] using ENNReal.Tendsto.const_mul hβ'conv (Or.inr hrTop)
  have hsecond : Tendsto
      (fun n => eLpNorm (fun x => (b n x - b₀ x) * r x) 1 μ)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsecondScale
      (Filter.Eventually.of_forall fun _ => bot_le) hsecondBound
  have hsum : Tendsto
      (fun n => eLpNorm (fun x => b n x * (rδ n x - r x)) 1 μ +
        eLpNorm (fun x => (b n x - b₀ x) * r x) 1 μ) atTop (𝓝 0) := by
    simpa using hfirst.add hsecond
  have hsumBound : ∀ᶠ n in atTop,
      eLpNorm (fun x => b n x * (rδ n x - r x) + (b n x - b₀ x) * r x) 1 μ ≤
        eLpNorm (fun x => b n x * (rδ n x - r x)) 1 μ +
          eLpNorm (fun x => (b n x - b₀ x) * r x) 1 μ := by
    filter_upwards with n
    exact eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 1)
  have hsum' : Tendsto (fun n => eLpNorm
      (fun x => b n x * (rδ n x - r x) + (b n x - b₀ x) * r x) 1 μ)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Filter.Eventually.of_forall fun _ => bot_le) hsumBound
  refine hsum'.congr' ?_
  filter_upwards with n
  apply eLpNorm_congr_ae
  filter_upwards with x
  simp [b, b₀]
  ring

set_option maxHeartbeats 400000 in
-- The proof composes the local approximation, boundedness, and nonlinear product estimates.
/-- Convergence of the nonlinear source term for the nonlinear limit step in the proof of Lemma
(ca:lem:local-chain-rule). -/
theorem localChainRuleNonlinearLimit_sourceLimit {d : ℕ}
    (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K) (hKD : K ⊆ D)
    (u r : ℝ × Phase d → ℝ)
    (hgraph : LocallyMemLpOn (volume.prod volume) D u ∧
      LocallyMemLpOn (volume.prod volume) D r)
    (hbounded : GKEK.LocallyEssentiallyBoundedOn (volume.prod volume) D u)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : ℕ → {δ : ℝ // 0 < δ})
    (hδlim : Tendsto (fun n => (δ n).1) atTop (𝓝 0)) :
    let uδ : ℕ → ℝ × Phase d → ℝ :=
      fun n z => spacetimePhaseMollify φ (δ n) u z.1 z.2
    let rδ : ℕ → ℝ × Phase d → ℝ :=
      fun n z => spacetimePhaseMollify φ (δ n) r z.1 z.2
    Tendsto (fun n => eLpNorm
      (fun z => deriv β (uδ n z) * rδ n z - deriv β (u z) * r z)
      1 (volume.restrict K)) atTop (𝓝 0) := by
  classical
  dsimp
  have huConv := localChainNonlinearLimit_phaseMollifyLp φ hφ δ hδlim
    D hD K hK hKD u hgraph.1
  have hrConv := localChainNonlinearLimit_phaseMollifyLp φ hφ δ hδlim
    D hD K hK hKD r hgraph.2
  have huMem : MemLp u 2 (volume.restrict K) := hgraph.1 K hK hKD
  have hrMem : MemLp r 2 (volume.restrict K) := hgraph.2 K hK hKD
  let v : ℕ → ℝ × Phase d → ℝ :=
    fun n z => spacetimePhaseMollify φ (δ n) u z.1 z.2
  let s : ℕ → ℝ × Phase d → ℝ :=
    fun n z => spacetimePhaseMollify φ (δ n) r z.1 z.2
  have hv : ∀ᶠ n in atTop, MemLp (v n) 2 (volume.restrict K) :=
    localChainNonlinearLimit_eventuallyMemLp (α := ℝ × Phase d) (F := ℝ)
      (μ := volume.restrict K) (p := 2) u huMem v huConv
  have hs : ∀ᶠ n in atTop, MemLp (s n) 2 (volume.restrict K) :=
    localChainNonlinearLimit_eventuallyMemLp (α := ℝ × Phase d) (F := ℝ)
      (μ := volume.restrict K) (p := 2) r hrMem s hrConv
  obtain ⟨Mm, hMm, hboundMoll⟩ := localChainRuleNonlinearLimit_mollificationBound
    D hD K hK hKD u hgraph.1 hbounded φ hφ δ hδlim
  let μ : Measure (ℝ × Phase d) := volume.restrict K
  have huTop : MemLp u (⊤ : ℝ≥0∞) μ := hbounded K hK hKD
  let Mu : ℝ := lpNorm u ⊤ μ
  have hMu : 0 ≤ Mu := lpNorm_nonneg
  have huBound : ∀ᵐ z ∂μ, ‖u z‖ ≤ Mu := by
    simpa [Mu] using (ae_le_lpNorm_exponent_top huTop)
  let M : ℝ := max Mm Mu
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have huBoundM : ∀ᵐ z ∂μ, ‖u z‖ ≤ M := by
    filter_upwards [huBound] with z hz
    exact hz.trans (le_max_right _ _)
  have hvBound : ∀ᶠ n in atTop, ∀ᵐ z ∂μ, ‖v n z‖ ≤ M := by
    filter_upwards [hboundMoll] with n hn
    filter_upwards [hn.1] with z hz
    exact hz.trans (le_max_left _ _)
  exact localChainNonlinearLimit_sourceL1 (μ := μ)
    (by simpa [μ] using hK.measure_lt_top) u v r s β hβ M hM
    huMem hrMem hv hs huBoundM hvBound huConv hrConv


/-- The Gibbs-weighted commutator pairing vanishes for the nonlinear limit step in the proof of
Lemma (ca:lem:local-chain-rule). -/
theorem localChainRuleNonlinearLimit_commutatorPairing {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (direction : GKEK.KineticOperatorDirection)
    (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K) (hKsub : K ⊆ D)
    (u r : ℝ × Phase d → ℝ)
    (hbounded : GKEK.LocallyEssentiallyBoundedOn (volume.prod volume) D u)
    (hgraph : LocallyMemLpOn (volume.prod volume) D u ∧
      LocallyMemLpOn (volume.prod volume) D r)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : ℕ → {δ : ℝ // 0 < δ})
    (hδlim : Tendsto (fun n => (δ n).1) atTop (𝓝 0))
    (ψ : ℝ × Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ) :
    Tendsto (fun n => ∫ z in K,
      ψ z * deriv β (spacetimePhaseMollify φ (δ n) u z.1 z.2) *
        GKEK.gibbsDensity U ε z.2 * commutator u direction γ φ (δ n) z.1 z.2
        ∂(volume.prod volume)) atTop (𝓝 0) := by
  classical
  let μ : Measure (ℝ × Phase d) := volume.restrict K
  have hμ : μ Set.univ < (∞ : ℝ≥0∞) := by
    simpa [μ] using hK.measure_lt_top
  obtain ⟨Bρ, hBρ, hρbound, hρcont⟩ :=
    localChainNonlinearLimit_gibbsDensityBound U ε hε D hUloc K hK hKsub
  obtain ⟨Mm, hMm, hboundMoll⟩ := localChainRuleNonlinearLimit_mollificationBound
    D hD K hK hKsub u hgraph.1 hbounded φ hφ δ hδlim
  let uδ : ℕ → ℝ × Phase d → ℝ := fun n z =>
    spacetimePhaseMollify φ (δ n) u z.1 z.2
  have huTop : MemLp u (⊤ : ℝ≥0∞) μ := hbounded K hK hKsub
  let Mu : ℝ := lpNorm u ⊤ μ
  have huBound : ∀ᵐ z ∂μ, ‖u z‖ ≤ Mu := by
    simpa [Mu] using (ae_le_lpNorm_exponent_top huTop)
  let M : ℝ := max Mm Mu
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hvBound : ∀ᶠ n in atTop, ∀ᵐ z ∂μ, ‖uδ n z‖ ≤ M := by
    filter_upwards [hboundMoll] with n hn
    filter_upwards [hn.1] with z hz
    exact hz.trans (le_max_left _ _)
  obtain ⟨Bβ, hBβ, hβbound⟩ := localChainNonlinearLimit_betaPrimeBound β hβ M
  obtain ⟨Bψ₀, hψbound₀⟩ := hK.exists_bound_of_continuousOn
    (continuous_norm.comp_continuousOn hψ.1.continuous.continuousOn)
  let Bψ : ℝ := max Bψ₀ 0
  have hBψ : 0 ≤ Bψ := by dsimp [Bψ]; positivity
  have hψbound : ∀ z ∈ K, ‖ψ z‖ ≤ Bψ := by
    intro z hz
    calc
      ‖ψ z‖ = ‖‖ψ z‖‖ := by simp
      _ ≤ max Bψ₀ 0 := (hψbound₀ z hz).trans (le_max_left _ _)
  let B : ℝ := Bψ * Bβ * Bρ
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let f : ℕ → ℝ × Phase d → ℝ := fun n z =>
    ψ z * deriv β (uδ n z) * GKEK.gibbsDensity U ε z.2
  let g : ℕ → ℝ × Phase d → ℝ := fun n z =>
    commutator u direction γ φ (δ n) z.1 z.2
  have hβ' : ContDiff ℝ 1 (deriv β) := hβ.deriv'
  have hf : ∀ᶠ n in atTop, AEStronglyMeasurable (f n) μ := by
    filter_upwards [hboundMoll] with n hn
    have hψmeas : AEStronglyMeasurable ψ μ := hψ.1.continuous.aestronglyMeasurable
    have hbmeas : AEStronglyMeasurable (fun z => deriv β (uδ n z)) μ :=
      hβ'.continuous.comp_aestronglyMeasurable hn.2.aestronglyMeasurable
    have hρmeas : AEStronglyMeasurable (fun z => GKEK.gibbsDensity U ε z.2) μ :=
      hρcont.aestronglyMeasurable hK.measurableSet
    change AEStronglyMeasurable
      ((ψ * (fun z => deriv β (uδ n z))) *
        (fun z => GKEK.gibbsDensity U ε z.2)) μ
    exact (hψmeas.mul hbmeas).mul hρmeas
  have hbasic := localChainRuleNonlinearLimit_basicLimits
    U γ hγ direction D hD hUloc K hK hKsub u r hgraph φ hφ δ hδlim
  have hcomm : Tendsto (fun n => eLpNorm (g n) 2 μ) atTop (𝓝 0) := by
    simpa [g, μ] using hbasic.2.2.1
  have hg : ∀ᶠ n in atTop, MemLp (g n) 2 μ := by
    filter_upwards [hcomm.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))]
      with n hn
    exact memLp_iff.mpr (lt_trans hn (by norm_num))
  have hpointBound : ∀ᶠ n in atTop, ∀ᵐ z ∂μ, ‖f n z‖ ≤ B := by
    filter_upwards [hvBound] with n hn
    filter_upwards [hn, ae_restrict_mem hK.measurableSet] with z hz hzk
    have huδrange : uδ n z ∈ Set.Icc (-M) M := by
      change -M ≤ uδ n z ∧ uδ n z ≤ M
      exact abs_le.mp (by simpa [Real.norm_eq_abs] using hz)
    have hβ'norm := hβbound (uδ n z) huδrange
    have hρnorm : ‖GKEK.gibbsDensity U ε z.2‖ ≤ Bρ := by
      rw [Real.norm_eq_abs]
      change |Real.exp (-GKEK.ham U z.2 / ε)| ≤ Bρ
      rw [abs_of_nonneg (le_of_lt (Real.exp_pos _))]
      exact hρbound z hzk
    change ‖ψ z * deriv β (uδ n z) * GKEK.gibbsDensity U ε z.2‖ ≤
      Bψ * Bβ * Bρ
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (hψbound z hzk) hβ'norm
      (norm_nonneg _) hBψ) hρnorm (norm_nonneg _) (mul_nonneg hBψ hBβ)
  have hprodConv := localChainNonlinearLimit_boundedProductL1 hμ f g B hB hf hg
    hpointBound hcomm
  have hprodMem : ∀ᶠ n in atTop, MemLp (fun z => f n z * g n z) 1 μ := by
    filter_upwards [hprodConv.eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))] with n hn
    exact memLp_iff.mpr (lt_trans hn (by norm_num))
  have hprodInt : ∀ᶠ n in atTop, Integrable (fun z => f n z * g n z) μ := by
    filter_upwards [hprodMem] with n hn
    exact memLp_one_iff_integrable.mp hn
  have hprodConv0 : Tendsto
      (fun n => eLpNorm (fun z => f n z * g n z - (0 : ℝ)) 1 μ) atTop (𝓝 0) := by
    apply hprodConv.congr'
    filter_upwards with n
    apply eLpNorm_congr_ae
    filter_upwards with z
    simp
  have hintergral := tendsto_integral_of_L1'
    (μ := μ) (f := fun _ : ℝ × Phase d => 0)
    (F := fun n z => f n z * g n z) hprodInt hprodConv0
  simpa [μ, Measure.volume_eq_prod, f, g, uδ] using hintergral

private theorem localChainNonlinearLimit_weightedCompositionDCT
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (f : ℝ → ℝ) (hf : Continuous f)
    (u : α → ℝ) (v : ℕ → α → ℝ) (g : α → ℝ)
    (hu : AEStronglyMeasurable u μ)
    (hv : ∀ᶠ n in atTop, AEStronglyMeasurable (v n) μ)
    (hg : Integrable g μ)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖f (v n x) - f (u x)‖ ≤ C)
    (hconv : Tendsto (fun n => eLpNorm (v n - u) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (fun x => (f (v n x) - f (u x)) * g x) 1 μ) atTop (𝓝 0) := by
  have hmeasure : TendstoInMeasure μ v atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hconv
  have hpointConverges (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop) :
      ∃ ms : ℕ → ℕ, StrictMono ms ∧
        ∀ᵐ x ∂μ, Tendsto (fun n => f (v (ns (ms n)) x)) atTop (𝓝 (f (u x))) := by
    obtain ⟨ms, hms, hAE⟩ := (hmeasure.comp hns).exists_seq_tendsto_ae
    refine ⟨ms, hms, ?_⟩
    filter_upwards [hAE] with x hx
    exact (hf.continuousAt.tendsto).comp hx
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, hms, hAE⟩ := hpointConverges ns hns
  let nm : ℕ → ℕ := fun n => ns (ms n)
  have hnm : Tendsto nm atTop atTop := hns.comp hms.tendsto_atTop
  have hseqMeas : ∀ᶠ n in atTop, AEStronglyMeasurable (v (nm n)) μ :=
    hnm.eventually hv
  have hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable
      (fun x => ‖(f (v (nm n) x) - f (u x)) * g x‖) μ := by
    filter_upwards [hseqMeas] with n hseq
    exact continuous_norm.comp_aestronglyMeasurable
      (((hf.comp_aestronglyMeasurable hseq).sub
        (hf.comp_aestronglyMeasurable hu)).mul hg.aestronglyMeasurable)
  have hbound' : ∀ᶠ n in atTop, ∀ᵐ x ∂μ,
      ‖‖(f (v (nm n) x) - f (u x)) * g x‖‖ ≤ C * ‖g x‖ := by
    filter_upwards [hnm.eventually hbound] with n hn
    filter_upwards [hn] with x hx
    rw [norm_mul]
    calc
      ‖‖f (v (nm n) x) - f (u x)‖ * ‖g x‖‖ =
          ‖f (v (nm n) x) - f (u x)‖ * ‖g x‖ :=
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ C * ‖g x‖ :=
        mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hmajorant : Integrable (fun x => C * ‖g x‖) μ := hg.norm.const_mul C
  have hpoint : ∀ᵐ x ∂μ,
      Tendsto (fun n => ‖(f (v (nm n) x) - f (u x)) * g x‖) atTop (𝓝 0) := by
    filter_upwards [hAE] with x hx
    have hdiff : Tendsto (fun n => f (v (nm n) x) - f (u x)) atTop (𝓝 0) := by
      have hc : Tendsto (fun _ : ℕ => f (u x)) atTop (𝓝 (f (u x))) :=
        tendsto_const_nhds
      simpa [nm] using hx.sub hc
    have hmul := hdiff.mul (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => g x) atTop (𝓝 (g x)))
    have hnorm := continuous_norm.continuousAt.tendsto.comp hmul
    convert hnorm using 1
    · ext n
      simp [Real.norm_eq_abs, norm_mul]
    · simp
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    (fun x => C * ‖g x‖) hmeas hbound'
    hmajorant hpoint
  have hqInt : ∀ᶠ n in atTop, Integrable
      (fun x => (f (v (nm n) x) - f (u x)) * g x) μ := by
    filter_upwards [hseqMeas, hnm.eventually hbound] with n hseq hn
    apply Integrable.mono' hmajorant
      (((hf.comp_aestronglyMeasurable hseq).sub
        (hf.comp_aestronglyMeasurable hu)).mul hg.aestronglyMeasurable)
    filter_upwards [hn] with x hx
    change ‖(f (v (nm n) x) - f (u x)) * g x‖ ≤ C * ‖g x‖
    rw [norm_mul]
    calc
      ‖f (v (nm n) x) - f (u x)‖ * ‖g x‖ ≤ C * ‖g x‖ :=
        mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      _ = ‖C * ‖g x‖‖ := by
        rw [Real.norm_eq_abs]
        exact (abs_of_nonneg (mul_nonneg hC (norm_nonneg (g x)))).symm
      _ ≤ C * ‖g x‖ := by
        rw [Real.norm_of_nonneg (mul_nonneg hC (norm_nonneg (g x)))]
  have hnormEq : ∀ᶠ n in atTop, eLpNorm
      (fun x => (f (v (nm n) x) - f (u x)) * g x) 1 μ =
        ENNReal.ofReal (∫ x, ‖(f (v (nm n) x) - f (u x)) * g x‖ ∂μ) := by
    filter_upwards [hqInt] with n hq
    calc
      _ = ∫⁻ x, ‖(f (v (nm n) x) - f (u x)) * g x‖ₑ ∂μ :=
        eLpNorm_one_eq_lintegral_eNorm hq.aestronglyMeasurable
      _ = ENNReal.ofReal (∫ x,
          ‖(f (v (nm n) x) - f (u x)) * g x‖ ∂μ) :=
        (ofReal_integral_norm_eq_lintegral_eNorm hq).symm
  have hE := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hDCT
  have hE' : Tendsto (ENNReal.ofReal ∘ fun n =>
      ∫ x, ‖(f (v (nm n) x) - f (u x)) * g x‖ ∂μ) atTop (𝓝 0) := by
    simpa using hE
  refine ⟨ms, ?_⟩
  apply hE'.congr'
  filter_upwards [hnormEq] with n hn
  exact hn.symm

private theorem localChainNonlinearLimit_normSqL1
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} (G : α → E) (Gδ : ℕ → α → E)
    (hG : MemLp G 2 μ)
    (hGδ : ∀ᶠ n in atTop, MemLp (Gδ n) 2 μ)
    (hconv : Tendsto (fun n => eLpNorm (Gδ n - G) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (fun x => ‖Gδ n x‖ ^ 2 - ‖G x‖ ^ 2) 1 μ) atTop (𝓝 0) := by
  classical
  have hdiffConv : Tendsto
      (fun n => eLpNorm (fun x => ‖Gδ n x - G x‖) 2 μ) atTop (𝓝 0) := by
    refine hconv.congr' ?_
    filter_upwards [hGδ] with n hGn
    exact (eLpNorm_norm (Gδ n - G) (hGn.sub hG).aestronglyMeasurable).symm
  have hCtop : (1 + 2 * eLpNorm G 2 μ) ≠ (∞ : ℝ≥0∞) := by
    apply ENNReal.add_ne_top.mpr
    exact ⟨by simp, ENNReal.mul_ne_top (by norm_num) hG.eLpNorm_lt_top.ne⟩
  let C : ℝ≥0∞ := 1 + 2 * eLpNorm G 2 μ
  have hsmallVec : ∀ᶠ n in atTop, eLpNorm (Gδ n - G) 2 μ < 1 :=
    hconv.eventually (Iio_mem_nhds (by norm_num))
  have hsumBound : ∀ᶠ n in atTop,
      eLpNorm (fun x => ‖Gδ n x‖ + ‖G x‖) 2 μ ≤ C := by
    filter_upwards [hGδ, hsmallVec] with n hGn hnVec
    have htriangle : eLpNorm (Gδ n) 2 μ ≤
        eLpNorm (Gδ n - G) 2 μ + eLpNorm G 2 μ := by
      calc
        eLpNorm (Gδ n) 2 μ = eLpNorm ((Gδ n - G) + G) 2 μ := by
          apply eLpNorm_congr_ae
          filter_upwards with x
          simp
        _ ≤ eLpNorm (Gδ n - G) 2 μ + eLpNorm G 2 μ :=
          eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    calc
      eLpNorm (fun x => ‖Gδ n x‖ + ‖G x‖) 2 μ ≤
          eLpNorm (fun x => ‖Gδ n x‖) 2 μ + eLpNorm (fun x => ‖G x‖) 2 μ :=
        eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      _ = eLpNorm (Gδ n) 2 μ + eLpNorm G 2 μ := by
        exact congrArg₂ (· + ·)
          (eLpNorm_norm (Gδ n) hGn.aestronglyMeasurable)
          (eLpNorm_norm G hG.aestronglyMeasurable)
      _ ≤ (eLpNorm (Gδ n - G) 2 μ + eLpNorm G 2 μ) + eLpNorm G 2 μ :=
        add_le_add htriangle le_rfl
      _ ≤ C := by
        dsimp [C]
        calc
          (eLpNorm (Gδ n - G) 2 μ + eLpNorm G 2 μ) + eLpNorm G 2 μ ≤
              (1 + eLpNorm G 2 μ) + eLpNorm G 2 μ :=
            add_le_add (add_le_add hnVec.le le_rfl) le_rfl
          _ = 1 + 2 * eLpNorm G 2 μ := by rw [two_mul]; ring
  have hprodBound : ∀ᶠ n in atTop,
      eLpNorm (fun x => ‖Gδ n x - G x‖ * (‖Gδ n x‖ + ‖G x‖)) 1 μ ≤
        eLpNorm (fun x => ‖Gδ n x - G x‖) 2 μ * C := by
    filter_upwards [hsumBound] with n hn
    calc
      eLpNorm (fun x => ‖Gδ n x - G x‖ * (‖Gδ n x‖ + ‖G x‖)) 1 μ ≤
          eLpNorm (fun x => ‖Gδ n x - G x‖) 2 μ *
            eLpNorm (fun x => ‖Gδ n x‖ + ‖G x‖) 2 μ := by
        simpa using (eLpNorm_le_eLpNorm_mul_eLpNorm_of_pos
          (fun x y : ℝ => x * y) (1 : NNReal) continuous_mul
          (Filter.Eventually.of_forall fun _ => by simp) (by norm_num))
      _ ≤ eLpNorm (fun x => ‖Gδ n x - G x‖) 2 μ * C := by gcongr
  have hpoint : ∀ n x,
      ‖‖Gδ n x‖ ^ 2 - ‖G x‖ ^ 2‖ ≤
        ‖Gδ n x - G x‖ * (‖Gδ n x‖ + ‖G x‖) := by
    intro n x
    let a := ‖Gδ n x‖
    let b := ‖G x‖
    have hab : |a - b| ≤ ‖Gδ n x - G x‖ := abs_norm_sub_norm_le _ _
    have hsum : 0 ≤ a + b := add_nonneg (norm_nonneg _) (norm_nonneg _)
    calc
      ‖a ^ 2 - b ^ 2‖ = |a ^ 2 - b ^ 2| := by rw [Real.norm_eq_abs]
      _ = |(a - b) * (a + b)| := by congr 1; ring
      _ = |a - b| * (a + b) := by rw [abs_mul, abs_of_nonneg hsum]
      _ ≤ ‖Gδ n x - G x‖ * (a + b) :=
        mul_le_mul_of_nonneg_right hab hsum
      _ = ‖Gδ n x - G x‖ * (‖Gδ n x‖ + ‖G x‖) := by rfl
  have hsquareMem : ∀ᶠ n in atTop,
      MemLp (fun x => ‖Gδ n x‖ ^ 2 - ‖G x‖ ^ 2) 1 μ := by
    filter_upwards [hGδ] with n hGn
    have hGnSq : MemLp (fun x => ‖Gδ n x‖ * ‖Gδ n x‖) 1 μ :=
      MemLp.mul (hpqr := ENNReal.HolderConjugate.instTwoTwo) hGn.norm hGn.norm
    have hGSq : MemLp (fun x => ‖G x‖ * ‖G x‖) 1 μ :=
      MemLp.mul (hpqr := ENNReal.HolderConjugate.instTwoTwo) hG.norm hG.norm
    have hsub := hGnSq.sub hGSq
    have hfun : (fun x => ‖Gδ n x‖ ^ 2 - ‖G x‖ ^ 2) =
        (fun x => ‖Gδ n x‖ * ‖Gδ n x‖ - ‖G x‖ * ‖G x‖) := by
      funext x
      simp [pow_two]
    exact hfun ▸ hsub
  have hbound : ∀ᶠ n in atTop,
      eLpNorm (fun x => ‖Gδ n x‖ ^ 2 - ‖G x‖ ^ 2) 1 μ ≤
        eLpNorm (fun x => ‖Gδ n x - G x‖) 2 μ * C := by
    filter_upwards [hsquareMem, hprodBound] with n hn hprod
    calc
      eLpNorm (fun x => ‖Gδ n x‖ ^ 2 - ‖G x‖ ^ 2) 1 μ ≤
          eLpNorm (fun x => ‖Gδ n x - G x‖ *
            (‖Gδ n x‖ + ‖G x‖)) 1 μ := by
        apply eLpNorm_mono_ae hn.aestronglyMeasurable
        filter_upwards with x
        calc
          ‖‖Gδ n x‖ ^ 2 - ‖G x‖ ^ 2‖ ≤
              ‖Gδ n x - G x‖ * (‖Gδ n x‖ + ‖G x‖) := hpoint n x
          _ = ‖‖Gδ n x - G x‖ * (‖Gδ n x‖ + ‖G x‖)‖ := by
            rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
              (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
      _ ≤ eLpNorm (fun x => ‖Gδ n x - G x‖) 2 μ * C := hprod
  have hscale : Tendsto
      (fun n => eLpNorm (fun x => ‖Gδ n x - G x‖) 2 μ * C)
      atTop (𝓝 0) := by
    simpa [mul_comm] using ENNReal.Tendsto.const_mul hdiffConv
      (Or.inr hCtop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscale
    (Filter.Eventually.of_forall fun _ => bot_le) hbound

set_option linter.style.haveILetI false in
private theorem localChainNonlinearLimit_energyDensityL1 {d : ℕ}
    (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K) (hKD : K ⊆ D)
    (u : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hu : LocallyMemLpOn (volume.prod volume) D u)
    (hGmem : LocallyMemLpOn (volume.prod volume) D G)
    (hGweak : GKEK.HasWeakMomentumGradientSpacetimeOn D u G)
    (hbounded : GKEK.LocallyEssentiallyBoundedOn (volume.prod volume) D u)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : ℕ → {δ : ℝ // 0 < δ})
    (hδlim : Tendsto (fun n => (δ n).1) atTop (𝓝 0)) :
    let uδ : ℕ → ℝ × Phase d → ℝ := fun n z =>
      spacetimePhaseMollify φ (δ n) u z.1 z.2
    let Gδ : ℕ → ℝ × Phase d → Pos d := fun n z =>
      GKEK.gradP (uδ n) z
    Tendsto (fun n => eLpNorm
      (fun z => deriv (deriv β) (uδ n z) * ‖Gδ n z‖ ^ 2 -
        deriv (deriv β) (u z) * ‖G z‖ ^ 2)
      1 (volume.restrict K)) atTop (𝓝 0) := by
  classical
  let μ : Measure (ℝ × Phase d) := volume.restrict K
  have hμtop : μ Set.univ < (∞ : ℝ≥0∞) := by
    simpa [μ] using hK.measure_lt_top
  letI instCauchyLocalChainNonlinearLimitFiniteMeasure : IsFiniteMeasure μ :=
    ⟨hμtop⟩
  let uδ : ℕ → ℝ × Phase d → ℝ := fun n z =>
    spacetimePhaseMollify φ (δ n) u z.1 z.2
  let Gδ : ℕ → ℝ × Phase d → Pos d := fun n z => GKEK.gradP (uδ n) z
  have hbasicConv := localChainNonlinearLimit_phaseMollifyLp φ hφ δ hδlim
    D hD K hK hKD u hu
  have hGlimit := localChainRuleNonlinearLimit_gradientLimits D hD K hK hKD
    u G hu hGmem hGweak φ hφ δ hδlim
  have hGmemK : MemLp G 2 μ := hGmem K hK hKD
  have hGconv : Tendsto (fun n => eLpNorm (Gδ n - G) 2 μ) atTop (𝓝 0) := by
    change Tendsto (fun n => eLpNorm
      (fun z => GKEK.gradP
        (fun w => spacetimePhaseMollify φ (δ n) u w.1 w.2) z - G z)
      2 (volume.restrict K)) atTop (𝓝 0)
    exact hGlimit.2
  have hGδ : ∀ᶠ n in atTop, MemLp (Gδ n) 2 μ :=
    localChainNonlinearLimit_eventuallyMemLp G hGmemK Gδ hGconv
  obtain ⟨Mm, hMm, hMoll⟩ := localChainRuleNonlinearLimit_mollificationBound
    D hD K hK hKD u hu hbounded φ hφ δ hδlim
  have huTop : MemLp u (⊤ : ℝ≥0∞) μ := hbounded K hK hKD
  let Mu : ℝ := lpNorm u ⊤ μ
  let M : ℝ := max Mm Mu
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have huBound : ∀ᵐ z ∂μ, ‖u z‖ ≤ M := by
    filter_upwards [ae_le_lpNorm_exponent_top huTop] with z hz
    exact hz.trans (le_max_right _ _)
  have huδBound : ∀ᶠ n in atTop, ∀ᵐ z ∂μ, ‖uδ n z‖ ≤ M := by
    filter_upwards [hMoll] with n hn
    filter_upwards [hn.1] with z hz
    exact hz.trans (le_max_left _ _)
  have huδTop : ∀ᶠ n in atTop, MemLp (uδ n) (⊤ : ℝ≥0∞) μ := by
    filter_upwards [hMoll] with n hn
    exact hn.2
  have huConv : Tendsto (fun n => eLpNorm (uδ n - u) 2 μ) atTop (𝓝 0) := by
    change Tendsto (fun n => eLpNorm
      (fun z => spacetimePhaseMollify φ (δ n) u z.1 z.2 - u z)
      2 (volume.restrict K)) atTop (𝓝 0)
    exact hbasicConv
  let S : Set ℝ := Set.Icc (-M) M
  have hβ' : ContDiff ℝ 1 (deriv β) := hβ.deriv'
  have hβ'' : Continuous (deriv (deriv β)) :=
    hβ'.continuous_deriv (by norm_num)
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_norm.comp_continuousOn hβ''.continuousOn)
  let B : ℝ := max B₀ 0
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hβ''bound : ∀ x ∈ S, ‖deriv (deriv β) x‖ ≤ B := by
    intro x hx
    simpa only [Function.comp_apply, norm_norm] using
      (hB₀ x hx).trans (le_max_left _ _)
  have hrangeU : ∀ᵐ z ∂μ, u z ∈ S := by
    filter_upwards [huBound] with z hz
    exact abs_le.mp (by simpa [Real.norm_eq_abs] using hz)
  have hrangeUδ : ∀ᶠ n in atTop, ∀ᵐ z ∂μ, uδ n z ∈ S := by
    filter_upwards [huδBound] with n hn
    filter_upwards [hn] with z hz
    exact abs_le.mp (by simpa [Real.norm_eq_abs] using hz)
  let A : ℝ × Phase d → ℝ := fun z => deriv (deriv β) (u z)
  let Aδ : ℕ → ℝ × Phase d → ℝ := fun n z => deriv (deriv β) (uδ n z)
  let q : ℝ × Phase d → ℝ := fun z => ‖G z‖ ^ 2
  let qδ : ℕ → ℝ × Phase d → ℝ := fun n z => ‖Gδ n z‖ ^ 2
  have hAδbound : ∀ᶠ n in atTop, ∀ᵐ z ∂μ, ‖Aδ n z‖ ≤ B := by
    filter_upwards [hrangeUδ] with n hn
    filter_upwards [hn] with z hz
    exact hβ''bound _ hz
  have hAdiffBound : ∀ᶠ n in atTop, ∀ᵐ z ∂μ, ‖Aδ n z - A z‖ ≤ 2 * B := by
    filter_upwards [hrangeUδ] with n hn
    filter_upwards [hn, hrangeU] with z hzUδ hzU
    calc
      ‖Aδ n z - A z‖ ≤ ‖Aδ n z‖ + ‖A z‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add (hβ''bound _ hzUδ) (hβ''bound _ hzU)
      _ = 2 * B := by ring
  have hqMem : MemLp q 1 μ := by
    have hprod := MemLp.mul (hpqr := ENNReal.HolderConjugate.instTwoTwo)
      hGmemK.norm hGmemK.norm
    have hfun : q = fun z => ‖G z‖ * ‖G z‖ := by
      funext z
      simp [q, pow_two]
    exact hfun ▸ hprod
  have hqInt : Integrable q μ := memLp_one_iff_integrable.mp hqMem
  have henergyComposition := localChainNonlinearLimit_weightedCompositionDCT
    (deriv (deriv β)) hβ'' u uδ q huTop.aestronglyMeasurable
    (by
      filter_upwards [huδTop] with n hn
      exact hn.aestronglyMeasurable)
    hqInt (2 * B) (by positivity) hAdiffBound huConv
  have hnormSq := localChainNonlinearLimit_normSqL1 G Gδ hGmemK hGδ hGconv
  have hfirstBound : ∀ᶠ n in atTop,
      eLpNorm (fun z => Aδ n z * (qδ n z - q z)) 1 μ ≤
        ENNReal.ofReal B * eLpNorm (fun z => qδ n z - q z) 1 μ := by
    filter_upwards [hAδbound, huδTop] with n hn hmem
    have hAmeas : AEStronglyMeasurable (Aδ n) μ := by
      exact hβ''.comp_aestronglyMeasurable hmem.aestronglyMeasurable
    have hAtop : MemLp (Aδ n) (⊤ : ℝ≥0∞) μ := by
      exact memLp_top_of_bound hAmeas B hn
    have hAnorm : eLpNorm (Aδ n) (⊤ : ℝ≥0∞) μ ≤ ENNReal.ofReal B := by
      simpa using (eLpNorm_le_of_ae_bound (p := (⊤ : ℝ≥0∞))
        hAtop.aestronglyMeasurable hn)
    calc
      _ ≤ eLpNorm (Aδ n) (⊤ : ℝ≥0∞) μ *
          eLpNorm (fun z => qδ n z - q z) 1 μ := by
        simpa using (eLpNorm_le_eLpNorm_top_mul_eLpNorm_of_pos
          (1 : ℝ≥0∞) (fun x y : ℝ => x * y) (1 : NNReal)
          (f := Aδ n) (g := fun z => qδ n z - q z) continuous_mul
          (Filter.Eventually.of_forall fun _ => by simp) (by norm_num))
      _ ≤ ENNReal.ofReal B * eLpNorm (fun z => qδ n z - q z) 1 μ := by
        gcongr
  have hfirst : Tendsto
      (fun n => eLpNorm (fun z => Aδ n z * (qδ n z - q z)) 1 μ)
      atTop (𝓝 0) := by
    have hscale : Tendsto
        (fun n => ENNReal.ofReal B * eLpNorm (fun z => qδ n z - q z) 1 μ)
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hnormSq
        (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscale
      (Filter.Eventually.of_forall fun _ => bot_le) hfirstBound
  have henergyComposition' : Tendsto
      (fun n => eLpNorm (fun z => (Aδ n z - A z) * q z) 1 μ)
      atTop (𝓝 0) := by
    simpa [Aδ, A, q, uδ] using henergyComposition
  have hsum : Tendsto
      (fun n => eLpNorm (fun z => Aδ n z * (qδ n z - q z)) 1 μ +
        eLpNorm (fun z => (Aδ n z - A z) * q z) 1 μ)
      atTop (𝓝 0) := by
    simpa using hfirst.add henergyComposition'
  have htargetBound : ∀ᶠ n in atTop,
      eLpNorm (fun z => Aδ n z * qδ n z - A z * q z) 1 μ ≤
        eLpNorm (fun z => Aδ n z * (qδ n z - q z)) 1 μ +
          eLpNorm (fun z => (Aδ n z - A z) * q z) 1 μ := by
    filter_upwards [] with n
    have hdecomp : (fun z => Aδ n z * qδ n z - A z * q z) =
        (fun z => Aδ n z * (qδ n z - q z) + (Aδ n z - A z) * q z) := by
      funext z
      ring
    rw [hdecomp]
    exact eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Filter.Eventually.of_forall fun _ => bot_le) htargetBound

set_option linter.unusedVariables false in
set_option linter.style.longLine false in
set_option linter.style.haveILetI false in
/-- The nonlinear limit step in the proof of Lemma (ca:lem:local-chain-rule). -/
theorem localChainRuleNonlinearLimit {d : ℕ} (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (direction : GKEK.KineticOperatorDirection) (D : Set (ℝ × Phase d)) (hD : IsOpen D) (hUloc : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U) (K : Set (ℝ × Phase d)) (hK : IsCompact K) (hKsub : K ⊆ D) (u r : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d) (hbounded : GKEK.LocallyEssentiallyBoundedOn volume D u) (hEq : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D → GKEK.OrdinaryParabolicTestPairing direction D U γ ε u ψ = ∫ z in D, r z * ψ z ∂(volume.prod volume)) (hgraph : LocallyMemLpOn (volume.prod volume) D u ∧ LocallyMemLpOn (volume.prod volume) D r ∧ LocallyMemLpOn (volume.prod volume) D G) (hG : GKEK.HasWeakMomentumGradientSpacetimeOn D u G) (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : ℕ → {δ : ℝ // 0 < δ}) (hδlim : Tendsto (fun n => (δ n).1) atTop (𝓝 0)) (hadmissible : ∀ᶠ n in atTop, ∀ z ∈ K, Metric.closedBall z.2 (δ n).1 ⊆ {x : Phase d | (z.1,x) ∈ D}) : let uδ : ℕ → ℝ × Phase d → ℝ := fun n z => spacetimePhaseMollify φ (δ n) u z.1 z.2; let rδ : ℕ → ℝ × Phase d → ℝ := fun n z => spacetimePhaseMollify φ (δ n) r z.1 z.2; let Cδ : ℕ → ℝ × Phase d → ℝ := fun n z => commutator u direction γ φ (δ n) z.1 z.2; let Fδ : ℕ → ℝ × Phase d → Pos d := fun n z => forceCommutator U φ (δ n) u z.1 z.2; Tendsto (fun n => eLpNorm (uδ n - u) 2 (volume.restrict K)) atTop (𝓝 0) ∧ Tendsto (fun n => eLpNorm (rδ n - r) 2 (volume.restrict K)) atTop (𝓝 0) ∧ Tendsto (fun n => eLpNorm (Cδ n) 2 (volume.restrict K)) atTop (𝓝 0) ∧ Tendsto (fun n => eLpNorm (Fδ n) 2 (volume.restrict K)) atTop (𝓝 0) ∧ (∀ᶠ n in atTop, MemLp (uδ n) 2 (volume.restrict K) ∧ MemLp (GKEK.gradP (uδ n)) 2 (volume.restrict K)) ∧ MemLp u 2 (volume.restrict K) ∧ MemLp G 2 (volume.restrict K) ∧ Tendsto (fun n => eLpNorm (fun z => GKEK.gradP (uδ n) z - G z) 2 (volume.restrict K)) atTop (𝓝 0) ∧ Tendsto (fun n => eLpNorm (fun z => deriv (deriv β) (uδ n z) * ‖GKEK.gradP (uδ n) z‖ ^ 2 - deriv (deriv β) (u z) * ‖G z‖ ^ 2) 1 (volume.restrict K)) atTop (𝓝 0) ∧ Tendsto (fun n => eLpNorm (fun z => deriv β (uδ n z) * rδ n z - deriv β (u z) * r z) 1 (volume.restrict K)) atTop (𝓝 0) ∧ (∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ K → Tendsto (fun n => ∫ z in K, ψ z * deriv β (uδ n z) * GKEK.gibbsDensity U ε z.2 * Cδ n z ∂(volume.prod volume)) atTop (𝓝 0)) ∧ (∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ K → Tendsto (fun n => ∫ z in K, inner ℝ (Fδ n z) (GKEK.gradP (fun y => ψ y * deriv β (uδ n y) * GKEK.gibbsDensity U ε y.2) z) ∂(volume.prod volume)) atTop (𝓝 0)) ∧ (∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ K → Tendsto (fun n => ∫ z in K, β (uδ n z) * (-GKEK.dT ψ z - GKEK.gibbsAdjointTestOperator direction U γ ε ψ z) ∂(volume.prod (GKEK.gibbs U ε))) atTop (𝓝 (∫ z in K, β (u z) * (-GKEK.dT ψ z - GKEK.gibbsAdjointTestOperator direction U γ ε ψ z) ∂(volume.prod (GKEK.gibbs U ε))))) := by
  let uδ : ℕ → ℝ × Phase d → ℝ := fun n z => spacetimePhaseMollify φ (δ n) u z.1 z.2
  let rδ : ℕ → ℝ × Phase d → ℝ := fun n z => spacetimePhaseMollify φ (δ n) r z.1 z.2
  let Cδ : ℕ → ℝ × Phase d → ℝ := fun n z => commutator u direction γ φ (δ n) z.1 z.2
  let Fδ : ℕ → ℝ × Phase d → Pos d := fun n z => forceCommutator U φ (δ n) u z.1 z.2
  classical
  obtain ⟨hU, hR, hC, hF, hMoll, hUmem, hGmemK, hGrad⟩ :=
    localChainRuleNonlinearLimit_coreLimits U γ hγ direction D hD hUloc K hK hKsub
      u r G hgraph hG φ hφ δ hδlim
  obtain ⟨Mm, hMm, hMollification⟩ :=
    localChainRuleNonlinearLimit_mollificationBound D hD K hK hKsub
      u hgraph.1 hbounded φ hφ δ hδlim
  let μK : Measure (ℝ × Phase d) := volume.restrict K
  have hμKtop : μK Set.univ < (∞ : ℝ≥0∞) := by
    simpa [μK] using hK.measure_lt_top
  letI instCauchyLocalChainRuleNonlinearLimitFiniteLebesgue : IsFiniteMeasure μK :=
    ⟨hμKtop⟩
  have huTop : MemLp u (⊤ : ℝ≥0∞) μK := hbounded K hK hKsub
  let Mu : ℝ := lpNorm u ⊤ μK
  let M : ℝ := max Mm Mu
  have huBound : ∀ᵐ z ∂μK, ‖u z‖ ≤ M := by
    filter_upwards [ae_le_lpNorm_exponent_top huTop] with z hz
    exact hz.trans (le_max_right _ _)
  have huδBound : ∀ᶠ n in atTop, ∀ᵐ z ∂μK, ‖uδ n z‖ ≤ M := by
    filter_upwards [hMollification] with n hn
    filter_upwards [hn.1] with z hz
    exact hz.trans (le_max_left _ _)
  have huδAEM : ∀ᶠ n in atTop, AEStronglyMeasurable (uδ n) μK := by
    filter_upwards [hMollification] with n hn
    simpa [uδ] using hn.2.aestronglyMeasurable
  have hforceBound : ∀ᶠ n in atTop,
      (∀ᵐ z ∂μK, ‖uδ n z‖ ≤ M) ∧ AEStronglyMeasurable (uδ n) μK := by
    filter_upwards [huδBound, huδAEM] with n hboundN hmeasN
    exact ⟨hboundN, hmeasN⟩
  have hEnergy := localChainNonlinearLimit_energyDensityL1 D hD K hK hKsub
    u G hgraph.1 hgraph.2.2 hG hbounded β hβ φ hφ δ hδlim
  have hSource := localChainRuleNonlinearLimit_sourceLimit D hD K hK hKsub
    u r ⟨hgraph.1, hgraph.2.1⟩ hbounded β hβ φ hφ δ hδlim
  have hPair := localChainRuleNonlinearLimit_commutatorPairing
    U γ ε hγ hε direction D hD hUloc K hK hKsub u r hbounded
    ⟨hgraph.1, hgraph.2.1⟩ β hβ φ hφ δ hδlim
  refine ⟨hU, hR, hC, hF, hMoll, hUmem, hGmemK, hGrad, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [uδ] using hEnergy
  · simpa [uδ, rδ] using hSource
  · intro ψ hψ hψK
    simpa [uδ, Cδ] using hPair ψ hψ
  · intro ψ hψ hψK
    simpa [uδ, Fδ] using
      localChainNonlinearLimit_forcePairing U ε hε D hD hUloc K hK
        u hgraph.1 G hGmemK β hβ ψ hψ.1 φ hφ δ hadmissible M hforceBound hGrad hF
  · intro ψ hψ hψK
    let νK : Measure (ℝ × Phase d) := (volume.prod (GKEK.gibbs U ε)).restrict K
    let op : ℝ × Phase d → ℝ := fun z =>
      -GKEK.dT ψ z - GKEK.gibbsAdjointTestOperator direction U γ ε ψ z
    have hψD : tsupport ψ ⊆ D := fun z hz => hKsub (hψK hz)
    have hdata := localChainNonlinearLimit_gibbsTestData U γ ε hγ hε direction
      D hD hUloc K hK hKsub ψ hψ hψD
    change (∃ C : NNReal, νK ≤ (C : ℝ≥0∞) • μK) ∧ MemLp op 2 νK at hdata
    obtain ⟨⟨C, hdom⟩, hopMem⟩ := hdata
    have hweighted := localChainNonlinearLimit_weightedPairing μK νK C hdom
      u uδ op hopMem β (hβ.of_le (by norm_num)) M
      huTop.aestronglyMeasurable huBound huδBound hU
    simpa [νK, op, uδ] using hweighted

end GKEK.Internal.Cauchy

end
