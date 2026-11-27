/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyWeightedEstimates
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyCutoff.PhaseDifferentialData
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.PhaseDensity

import TauCeti.Analysis.Calculus.Gradient

/-!
# Cutoff force absorption for the strong momentum-gradient limit
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Capacity

private theorem capacityGradientMul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y * g y) x =
      g x • gradient f x + f x • gradient g x := by
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_gradient_left, fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul, inner_add_left, inner_smul_left,
    inner_gradient_left, starRingEnd_apply, star_trivial]
  ring_nf

private theorem capacityGradP_eq_momentumProjection {d : ℕ}
    (g : GKEK.Phase d → ℝ) (hg : ContDiff ℝ 1 g) (x : GKEK.Phase d) :
    GKEK.gradP (fun z => g z.2) (0, x) = Phase.p (gradient g x) := by
  have hinner (p : GKEK.Pos d) :
      inner ℝ p (GKEK.gradP (fun z => g z.2) (0, x)) =
        inner ℝ (Phase.p (gradient g x)) p := by
    have hsplit := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
      g hg x 0 p
    have hgrad : inner ℝ (gradient g x) (Phase.mk 0 p) =
        fderiv ℝ g x (Phase.mk 0 p) := inner_gradient_left
    calc
      inner ℝ p (GKEK.gradP (fun z => g z.2) (0, x)) =
          fderiv ℝ g x (Phase.mk 0 p) := by simpa using hsplit.symm
      _ = inner ℝ (gradient g x) (Phase.mk 0 p) := hgrad.symm
      _ = inner ℝ (Phase.p (gradient g x)) p := by
        rw [WithLp.prod_inner_apply]
        simp [Phase.mk, Phase.p]
  let v := GKEK.gradP (fun z => g z.2) (0, x)
  let w := Phase.p (gradient g x)
  have hinner' (p : GKEK.Pos d) : inner ℝ p v = inner ℝ w p := by
    simpa [v, w] using hinner p
  have hself : inner ℝ (v - w) (v - w) = 0 := by
    simp only [inner_sub_left, inner_sub_right]
    have hv := hinner' v
    have hw := hinner' w
    have hsym := real_inner_comm v w
    nlinarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

private theorem capacityCutoffProductGradient {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (_hε : 0 < ε)
    (χ w : GKEK.Phase d → ℝ) (hχ : ContDiff ℝ ∞ χ) (hw : ContDiff ℝ ∞ w)
    (x : GKEK.Phase d) :
    GKEK.gradP (fun z => χ z.2 * w z.2 * GKEK.gibbsDensity U ε z.2) (0, x) =
      (χ x * GKEK.gibbsDensity U ε x) •
          GKEK.gradP (fun z => w z.2) (0, x) +
        (w x * GKEK.gibbsDensity U ε x) •
          GKEK.gradP (fun z => χ z.2) (0, x) -
        (ε⁻¹ * χ x * w x * GKEK.gibbsDensity U ε x) • x.p := by
  let f : GKEK.Pos d → ℝ := fun p => χ (Phase.mk x.q p)
  let g : GKEK.Pos d → ℝ := fun p => w (Phase.mk x.q p)
  let ρ : GKEK.Pos d → ℝ := fun p => GKEK.gibbsDensity U ε (Phase.mk x.q p)
  let a : ℝ := -ε⁻¹
  let c : ℝ := -U x.q / ε
  have hmk : Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp 2 x
  have hf : ContDiff ℝ 1 f := by
    dsimp [f]
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
    have he : ContDiff ℝ 1 (fun p : GKEK.Pos d => e.symm (x.q, p)) := by fun_prop
    simpa [Function.comp_def, Phase.mk, e] using hχ.of_le (by norm_num) |>.comp he
  have hg : ContDiff ℝ 1 g := by
    dsimp [g]
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
    have he : ContDiff ℝ 1 (fun p : GKEK.Pos d => e.symm (x.q, p)) := by fun_prop
    simpa [Function.comp_def, Phase.mk, e] using hw.of_le (by norm_num) |>.comp he
  let qfun : GKEK.Pos d → ℝ := fun p => a / 2 * ‖p‖ ^ 2 + c
  have hρeq : ρ = fun p => Real.exp (qfun p) := by
    funext p
    simp only [ρ, qfun, a, c, GKEK.gibbsDensity, GKEK.ham, Phase.q, Phase.p,
      Phase.mk]
    field_simp [ne_of_gt _hε]
    ring_nf
  have hquad : HasGradientAt qfun (a • x.p) x.p := by
    simpa [qfun] using TauCeti.hasGradientAt_mul_norm_sq_add a c x.p
  have hρchain : HasGradientAt (Real.exp ∘ qfun)
      (Real.exp (qfun x.p) • (a • x.p)) x.p := by
    exact (Real.hasDerivAt_exp (qfun x.p)).comp_hasGradientAt hquad
  have hρdiff : DifferentiableAt ℝ ρ x.p := by
    rw [hρeq]
    exact hρchain.differentiableAt
  have hρgrad : gradient ρ x.p =
      (Real.exp (qfun x.p)) • (a • x.p) := by
    rw [hρeq]
    exact hρchain.gradient
  have hρvalue : ρ x.p = GKEK.gibbsDensity U ε x := by
    simp [ρ, hmk]
  have hexp : Real.exp (qfun x.p) = GKEK.gibbsDensity U ε x :=
    (congrFun hρeq x.p).symm.trans hρvalue
  have hρgrad' : gradient ρ x.p =
      (-ε⁻¹ * GKEK.gibbsDensity U ε x) • x.p := by
    rw [hρgrad, hexp]
    dsimp [a]
    module
  have hfg : DifferentiableAt ℝ (fun p => f p * g p) x.p :=
    (hf.differentiable (by norm_num) x.p).mul (hg.differentiable (by norm_num) x.p)
  have hfggrad := capacityGradientMul
    (hf.differentiable (by norm_num) x.p)
    (hg.differentiable (by norm_num) x.p)
  have hprodgrad := capacityGradientMul hfg hρdiff
  have hχgrad : gradient f x.p = GKEK.gradP (fun z => χ z.2) (0, x) := rfl
  have hwgrad : gradient g x.p = GKEK.gradP (fun z => w z.2) (0, x) := rfl
  change gradient (fun p => f p * g p * ρ p) x.p = _
  have hfval : f x.p = χ x := by simp [f, hmk]
  have hgval : g x.p = w x := by simp [g, hmk]
  rw [hprodgrad, hfggrad, hρgrad', hχgrad, hwgrad, hfval, hgval, hρvalue]
  module

/-- The strong gradient limit step in the proof of Lemma (ca:lem:kinetic-energy); the compactly
supported force absorption estimate in the proof of the strong gradient limit. -/
theorem kineticGradientLimit_cutoffForceAbsorption {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (χ : GKEK.Phase d → ℝ)
    (hχ : GKEK.IsPhaseTest χ) (hχnonneg : ∀ x, 0 ≤ χ x) (B : ℝ) (hB : 0 ≤ B) :
    ∃ A : ℝ, ∀ (w : GKEK.Phase d → ℝ) (_hw : ContDiff ℝ ∞ w)
      (_hwB : ∀ x ∈ tsupport χ, |w x| ≤ B)
      (F : GKEK.Phase d → GKEK.Pos d)
      (_hF : MemLp F 2 (volume.restrict (tsupport χ)))
      (_hFnorm : eLpNorm F 2 (volume.restrict (tsupport χ)) ≤ 1),
      |∫ x, inner ℝ (F x)
          (GKEK.gradP (fun z => χ z.2 * w z.2 * GKEK.gibbsDensity U ε z.2) (0, x))
        ∂volume| ≤
        γ * ε / 2 *
          (∫ x, χ x * ‖GKEK.gradP (fun z => w z.2) (0, x)‖ ^ 2
            ∂GKEK.gibbs U ε) + A := by
  let S : Set (GKEK.Phase d) := tsupport χ
  let ρ : GKEK.Phase d → ℝ := GKEK.gibbsDensity U ε
  let Bχ : GKEK.Phase d → GKEK.Pos d :=
    fun x => GKEK.gradP (fun z => χ z.2) (0, x)
  let P : GKEK.Phase d → GKEK.Pos d := Phase.p
  have hS : IsCompact S := by
    change IsCompact (tsupport χ)
    exact hχ.2
  have hq : Continuous (Phase.q : GKEK.Phase d → GKEK.Pos d) :=
    WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
  have hp : Continuous (Phase.p : GKEK.Phase d → GKEK.Pos d) :=
    WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
  have hρcont : Continuous ρ := by
    change Continuous (fun x : GKEK.Phase d =>
      Real.exp (-(U x.q + ‖x.p‖ ^ 2 / 2) / ε))
    have hham : Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2) :=
      (hUlip.continuous.comp hq).add ((continuous_norm.comp hp).pow 2 |>.div_const 2)
    exact Real.continuous_exp.comp (hham.neg.div_const ε)
  obtain ⟨M₀, hM₀⟩ := hS.exists_bound_of_continuousOn hρcont.continuousOn
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hρsm : AEStronglyMeasurable ρ (volume.restrict S) :=
    (hρcont.measurable.aestronglyMeasurable).mono_measure Measure.restrict_le_self
  have hρbound : ∀ᵐ x ∂(volume.restrict S), 0 ≤ ρ x ∧ ρ x ≤ M := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    have hpos : 0 < ρ x := by simp [ρ, GKEK.gibbsDensity, Real.exp_pos]
    have hnorm : ‖ρ x‖ ≤ M := by
      exact (hM₀ x hx).trans (le_max_left _ _)
    refine ⟨hpos.le, ?_⟩
    simpa [Real.norm_eq_abs, abs_of_pos hpos] using hnorm
  have hχdata :=
    GKEK.Internal.Cauchy.kineticCauchyPhaseDifferentialData χ hχ
  have hBχcont : Continuous Bχ := by
    dsimp [Bχ]
    exact hχdata.2.1.1
  have hPcont : Continuous P := by
    dsimp [P]
    exact hp
  obtain ⟨C, hC, hForce⟩ :=
    GKEK.Internal.Cauchy.forceEnergyWeightedEstimates
      (μ := volume) S hS γ ε hγ hε χ hχ.1.continuous
      Bχ P hBχcont hPcont M hM
  refine ⟨C * (1 + B), ?_⟩
  intro w _hw _hwB F _hF _hFnorm
  let hw := _hw
  let hwB := _hwB
  let hF := _hF
  let hFnorm := _hFnorm
  let G : GKEK.Phase d → GKEK.Pos d :=
    fun x => GKEK.gradP (fun z => w z.2) (0, x)
  have hgradwcont : Continuous (gradient w) := hw.continuous_gradient (by simp)
  have hGcont : Continuous G := by
    dsimp [G]
    have hw₁ : ContDiff ℝ 1 w := hw.of_le (by norm_num)
    have hG_eq : (fun x => GKEK.gradP (fun z => w z.2) (0, x)) =
        fun x => Phase.p (gradient w x) := by
      funext x
      exact capacityGradP_eq_momentumProjection w hw₁ x
    rw [hG_eq]
    exact hp.comp hgradwcont
  obtain ⟨G₀, hG₀⟩ := hS.exists_bound_of_continuousOn hGcont.continuousOn
  let Gbound : ℝ := max G₀ 0
  have hGbound : ∀ᵐ x ∂(volume.restrict S), ‖G x‖ ≤ Gbound := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    exact (hG₀ x hx).trans (le_max_left _ _)
  let instCapacityCutoffForceAbsorptionFiniteMeasure :
      IsFiniteMeasure (volume.restrict S) := ⟨by
        simpa using hS.measure_lt_top⟩
  have hWsm : AEStronglyMeasurable w (volume.restrict S) :=
    (hw.continuous.measurable.aestronglyMeasurable).mono_measure Measure.restrict_le_self
  have hWbound : ∀ᵐ x ∂(volume.restrict S), ‖w x‖ ≤ B := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    simpa [Real.norm_eq_abs] using hwB x hx
  have hWmem : MemLp w ⊤ (volume.restrict S) := MemLp.of_bound hWsm B hWbound
  have hWnorm : eLpNorm w ⊤ (volume.restrict S) ≤ ENNReal.ofReal B := by
    rw [eLpNorm_exponent_top hWsm]
    exact eLpNormEssSup_le_of_ae_bound hWbound
  have hGsm : AEStronglyMeasurable G (volume.restrict S) :=
    (hGcont.measurable.aestronglyMeasurable).mono_measure Measure.restrict_le_self
  have hGmem : MemLp G 2 (volume.restrict S) := MemLp.of_bound hGsm Gbound hGbound
  have hAbsorbed :=
    (hForce ρ w G F hρsm hρbound hWmem hGmem hF).2 hχnonneg
  have hpoint : ∀ x, (χ x * ρ x) • G x + (w x * ρ x) • Bχ x -
      (ε⁻¹ * χ x * w x * ρ x) • P x =
      GKEK.gradP (fun z => χ z.2 * w z.2 * GKEK.gibbsDensity U ε z.2) (0, x) := by
    intro x
    dsimp [G, Bχ, P, ρ]
    symm
    exact capacityCutoffProductGradient U ε hε χ w hχ.1 hw x
  have hcutoffSupport : ∀ x, x ∉ S →
      inner ℝ (F x) (GKEK.gradP
        (fun z => χ z.2 * w z.2 * GKEK.gibbsDensity U ε z.2) (0, x)) = 0 := by
    intro x hx
    rw [← hpoint]
    have hχzero : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hBχzero : Bχ x = 0 := by
      have hsupp := hχdata.2.1.2
      by_contra hne
      exact hx (hsupp (Function.mem_support.mpr hne))
    simp [hχzero, hBχzero]
  let fpair : GKEK.Phase d → ℝ := fun x =>
    inner ℝ (F x)
      (GKEK.gradP (fun z => χ z.2 * w z.2 * GKEK.gibbsDensity U ε z.2) (0, x))
  have hpairIndicator : fpair =ᵐ[volume] S.indicator fpair := by
    filter_upwards with x
    by_cases hx : x ∈ S
    · simp [hx]
    · simp [hx, fpair, hcutoffSupport x hx]
  have hpairInt :
      (∫ x, fpair x ∂volume) = ∫ x in S, fpair x ∂volume := by
    rw [integral_congr_ae hpairIndicator, integral_indicator hS.measurableSet]
  have hpairBound : |∫ x in S, fpair x ∂volume| ≤
      (γ * ε / 2) * ∫ x in S, χ x * ρ x * ‖G x‖ ^ 2 ∂volume +
        C * ((eLpNorm F 2 (volume.restrict S)).toReal ^ 2 +
          (eLpNorm w ⊤ (volume.restrict S)).toReal *
            (eLpNorm F 2 (volume.restrict S)).toReal) := by
    calc
      |∫ x in S, fpair x ∂volume| =
          |∫ x in S, inner ℝ (F x)
            ((χ x * ρ x) • G x + (w x * ρ x) • Bχ x -
              (ε⁻¹ * χ x * w x * ρ x) • P x) ∂volume| := by
        congr 1
        apply integral_congr_ae
        filter_upwards with x
        simp [fpair, hpoint x]
      _ ≤ (γ * ε / 2) * ∫ x in S, χ x * ρ x * ‖G x‖ ^ 2 ∂volume +
          C * ((eLpNorm F 2 (volume.restrict S)).toReal ^ 2 +
            (eLpNorm w ⊤ (volume.restrict S)).toReal *
              (eLpNorm F 2 (volume.restrict S)).toReal) := hAbsorbed
  have hFnormReal : (eLpNorm F 2 (volume.restrict S)).toReal ≤ 1 := by
    calc
      _ ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.one_ne_top hFnorm
      _ = 1 := by norm_num
  have hWnormReal : (eLpNorm w ⊤ (volume.restrict S)).toReal ≤ B := by
    calc
      _ ≤ (ENNReal.ofReal B).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hWnorm
      _ = B := ENNReal.toReal_ofReal hB
  have hrem :
      C * ((eLpNorm F 2 (volume.restrict S)).toReal ^ 2 +
        (eLpNorm w ⊤ (volume.restrict S)).toReal *
          (eLpNorm F 2 (volume.restrict S)).toReal) ≤ C * (1 + B) := by
    have hFnonneg : 0 ≤ (eLpNorm F 2 (volume.restrict S)).toReal := by positivity
    have hWnonneg : 0 ≤ (eLpNorm w ⊤ (volume.restrict S)).toReal := by positivity
    have hBfactor :
        (eLpNorm w ⊤ (volume.restrict S)).toReal *
          (eLpNorm F 2 (volume.restrict S)).toReal ≤ B := by
      calc
        _ ≤ B * 1 := mul_le_mul hWnormReal hFnormReal hFnonneg hB
        _ = B := by ring_nf
    have hFsq : (eLpNorm F 2 (volume.restrict S)).toReal ^ 2 ≤ 1 := by
      nlinarith
    exact mul_le_mul_of_nonneg_left (add_le_add hFsq hBfactor) hC
  have hρENNRealMeas : AEMeasurable
      (fun x => ENNReal.ofReal (ρ x)) (volume.restrict S) := by
    exact (ENNReal.continuous_ofReal.comp hρcont).measurable.aemeasurable.mono_measure
      Measure.restrict_le_self
  have hρENNRealFinite : ∀ᵐ x ∂(volume.restrict S), ENNReal.ofReal (ρ x) < ⊤ := by
    filter_upwards with x
    exact ENNReal.ofReal_lt_top
  have hDensity := GKEK.Internal.Cauchy.weightedTestsEquivalencePhaseDensityOnCompact
    U ε hε Set.univ (hUlip.continuous.continuousOn.mono (Set.subset_univ _)) S hS
      (Set.subset_univ _)
  let rhoENN : GKEK.Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (ρ x)
  have hDensityEq : (GKEK.gibbs U ε).restrict S = (volume.restrict S).withDensity rhoENN := by
    simpa [rhoENN] using hDensity.2
  let fenergy : GKEK.Phase d → ℝ := fun x => χ x * ‖G x‖ ^ 2
  have henergySupport : ∀ x, x ∉ S → fenergy x = 0 := by
    intro x hx
    simp [fenergy, image_eq_zero_of_notMem_tsupport hx]
  have henergyIndicator : fenergy =ᵐ[GKEK.gibbs U ε] S.indicator fenergy := by
    filter_upwards with x
    by_cases hx : x ∈ S
    · simp [hx]
    · simp [hx, henergySupport x hx]
  have henergyRestrict :
      (∫ x, fenergy x ∂GKEK.gibbs U ε) =
        ∫ x in S, fenergy x ∂GKEK.gibbs U ε := by
    rw [integral_congr_ae henergyIndicator, integral_indicator hS.measurableSet]
  have henergyDensity :
      (∫ x in S, fenergy x ∂GKEK.gibbs U ε) =
        ∫ x in S, ρ x * fenergy x ∂volume := by
    rw [hDensityEq]
    rw [integral_withDensity_eq_integral_toReal_smul₀ hρENNRealMeas hρENNRealFinite]
    apply integral_congr_ae
    filter_upwards with x
    simp only [ρ, GKEK.gibbsDensity, ENNReal.toReal_ofReal
      (le_of_lt (Real.exp_pos _)), smul_eq_mul]
  have hpairBound' : |∫ x, fpair x ∂volume| ≤
      (γ * ε / 2) * (∫ x, fenergy x ∂GKEK.gibbs U ε) + C * (1 + B) := by
    rw [hpairInt, henergyRestrict]
    have hIntComm :
        (∫ x in S, χ x * ρ x * ‖G x‖ ^ 2 ∂volume) =
          ∫ x in S, ρ x * fenergy x ∂volume := by
      apply integral_congr_ae
      filter_upwards with x
      simp [fenergy, mul_assoc, mul_left_comm]
    calc
      |∫ x in S, fpair x ∂volume| ≤
          (γ * ε / 2) * ∫ x in S, χ x * ρ x * ‖G x‖ ^ 2 ∂volume + C * (1 + B) :=
            hpairBound.trans (add_le_add le_rfl hrem)
      _ = (γ * ε / 2) * (∫ x in S, ρ x * fenergy x ∂volume) + C * (1 + B) := by
        rw [hIntComm]
      _ = _ := by rw [← henergyDensity]
  simpa [fpair, fenergy, G] using hpairBound'

end GKEK.Internal.Capacity

end
