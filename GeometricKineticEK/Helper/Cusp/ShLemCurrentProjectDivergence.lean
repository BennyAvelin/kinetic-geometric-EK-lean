/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs
public import GeometricKineticEK.Helper.Capacity.CaLemKineticWeakCapacity
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCutoffApproximation
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyCutoff
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCutoffBounds
public import GeometricKineticEK.Helper.Cusp.ShLemCurrentHalfGaussian

/-! # Projection of the equilibrium equation to configuration space -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Laplacian

set_option linter.style.haveILetI false

namespace GKEK.Internal.Cusp

private theorem cuspProjectInnerGradientMul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (f g : E → ℝ) (hf : ∀ x, DifferentiableAt ℝ f x)
    (hg : ∀ x, DifferentiableAt ℝ g x) (x v : E) :
    inner ℝ v (gradient (fun y => f y * g y) x) =
      f x * inner ℝ v (gradient g x) + g x * inner ℝ v (gradient f x) := by
  rw [real_inner_comm, inner_gradient_left, fderiv_fun_mul (hf x) (hg x)]
  simp only [add_apply]
  change f x * fderiv ℝ g x v + g x * fderiv ℝ f x v = _
  simp [inner_gradient_right]

/-- The project divergence step in the proof of Lemma (sh:lem:current): multiplication by a
configuration test splits the frozen adjoint into the transport contribution and the cutoff adjoint,
with no mixed momentum derivative. -/
theorem cuspProjectAdjOpConfigProduct {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (f : GKEK.Pos d → ℝ)
    (ψ : GKEK.Phase d → ℝ) (hf : ContDiff ℝ ∞ f)
    (hψ : ContDiff ℝ ∞ ψ) (x : GKEK.Phase d) :
    GKEK.adjOp U γ ε (fun z => f z.2.q * ψ z.2) (0, x) =
      -ψ x * inner ℝ x.p (gradient f x.q) +
        f x.q * GKEK.adjOp U γ ε (fun z => ψ z.2) (0, x) := by
  let ψq : GKEK.Pos d → ℝ := fun q => ψ (GKEK.Phase.mk q x.p)
  let ψp : GKEK.Pos d → ℝ := fun p => ψ (GKEK.Phase.mk x.q p)
  have hphaseQ : ContDiff ℝ ∞ (fun q : GKEK.Pos d => GKEK.Phase.mk q x.p) := by
    change ContDiff ℝ ∞ (fun q : GKEK.Pos d => WithLp.toLp 2 (q, x.p))
    exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
  have hphaseP : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) := by
    change ContDiff ℝ ∞ (fun p : GKEK.Pos d => WithLp.toLp 2 (x.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hψq : ContDiff ℝ ∞ ψq := hψ.comp hphaseQ
  have hψp : ContDiff ℝ ∞ ψp := hψ.comp hphaseP
  have hqmul : inner ℝ x.p
      (GKEK.gradQ (fun z => f z.2.q * ψ z.2) (0, x)) =
        f x.q * inner ℝ x.p (GKEK.gradQ (fun z => ψ z.2) (0, x)) +
          ψ x * inner ℝ x.p (gradient f x.q) := by
    change inner ℝ x.p (gradient (fun q => f q * ψq q) x.q) = _
    have hmul := cuspProjectInnerGradientMul f ψq
      (fun q => hf.differentiable (by norm_num) q)
      (fun q => hψq.differentiable (by norm_num) q)
      x.q x.p
    have hx : GKEK.Phase.mk x.q x.p = x := by
      change WithLp.toLp 2 (WithLp.ofLp x) = x
      exact WithLp.toLp_ofLp 2 x
    simpa [ψq, GKEK.gradQ, hx] using hmul
  have hpsmul : (fun p : GKEK.Pos d => f x.q * ψ (GKEK.Phase.mk x.q p)) =
      fun p => f x.q • ψp p := by
    funext p
    simp [ψp, smul_eq_mul]
  have hpgrad : GKEK.gradP (fun z => f z.2.q * ψ z.2) (0, x) =
      f x.q • GKEK.gradP (fun z => ψ z.2) (0, x) := by
    change gradient (fun p => f x.q * ψ (GKEK.Phase.mk x.q p)) x.p = _
    rw [hpsmul]
    change gradient (f x.q • ψp) x.p = f x.q • gradient ψp x.p
    rw [TauCeti.gradient_const_smul]
    rfl
  have hlap : GKEK.lapP (fun z => f z.2.q * ψ z.2) (0, x) =
      f x.q * GKEK.lapP (fun z => ψ z.2) (0, x) := by
    change Δ (fun p => f x.q * ψ (GKEK.Phase.mk x.q p)) x.p = _
    rw [hpsmul]
    change Δ (f x.q • ψp) x.p = f x.q * Δ ψp x.p
    simpa [smul_eq_mul] using
      (InnerProductSpace.laplacian_smul (𝕜 := ℝ) (f := ψp) (x := x.p)
        (f x.q) (hψp.contDiffAt.of_le (by norm_num)))
  simp only [GKEK.adjOp, hqmul, hpgrad, hlap, inner_smul_right]
  ring

private theorem cuspProjectSelectedForwardMeasurableBounded {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (A B : Set (GKEK.Phase d)) :
    Measurable (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) ∧
      ∀ x, 0 ≤ GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x ∧
        GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x ≤ 1 := by
  classical
  unfold GKEK.Internal.Wells.selectedForwardPotential
  cases hdata : GKEK.Internal.Wells.chosenPotentialSelectionData U γ ε A B with
  | none =>
      constructor
      · exact measurable_const
      · intro x
        simp
  | some data =>
      rcases data.fullSpecification with
        ⟨_, _, _, _, hcontinuous, _, hpoint, _, _, _, _, _⟩
      let s : ℕ → {r : ℝ // 0 < r} := fun n => ⟨(n : ℝ) + 1, by positivity⟩
      have hs : Tendsto s atTop atTop := by
        refine tendsto_atTop_atTop.mpr fun b => ⟨⌈b.1⌉₊, fun a ha => ?_⟩
        change b.1 ≤ (a : ℝ) + 1
        have hceil : b.1 ≤ (⌈b.1⌉₊ : ℝ) := Nat.le_ceil _
        have hnat : (⌈b.1⌉₊ : ℝ) ≤ a := by exact_mod_cast ha
        linarith
      have hlim (x : GKEK.Phase d) :
          Tendsto (fun n => data.h (s n) x) atTop (𝓝 (data.hInf x)) :=
        (hpoint x).2.comp hs
      have hmeas : Measurable data.hInf :=
        measurable_of_tendsto_metrizable
          (fun n => (continuous_iff_continuousAt.mpr fun x =>
            (hcontinuous (s n) x).2.1.continuousAt).measurable)
          (tendsto_pi_nhds.mpr hlim)
      have hbound (x : GKEK.Phase d) : 0 ≤ data.hInf x ∧ data.hInf x ≤ 1 := by
        constructor
        · exact ge_of_tendsto' (hpoint x).2 fun k =>
            (hcontinuous k x).2.2.2.2.1
        · exact le_of_tendsto' (hpoint x).2 fun k =>
            (hcontinuous k x).2.2.2.2.2
      constructor
      · simpa [hdata] using hmeas
      · intro x
        simpa [hdata] using hbound x

private theorem cuspProjectPhaseGaussianIntegrable {d : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : GKEK.Phase d => Real.exp (-b * ‖x‖ ^ 2)) := by
  apply Integrable.of_integral_ne_zero
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _).ne'

private theorem cuspProjectHamiltonianContinuous {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hLip : LocallyLipschitz U) : Continuous (GKEK.ham U) := by
  have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).1)
    exact continuous_fst.comp (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).2)
    exact continuous_snd.comp (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous
  change Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
  exact (hLip.continuous.comp hq).add (((continuous_norm.comp hp).pow 2).div_const 2)

private theorem cuspProjectGibbsDensityIntegrable {d : ℕ} (U : GKEK.Pos d → ℝ)
    (ε : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (_hU0 : ∀ q, 0 ≤ U q) (hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U) :
    Integrable (GKEK.gibbsDensity U ε) := by
  rcases hConf with ⟨c, C, hc, hC, hboundU⟩
  let a : ℝ := min c (1 / 2)
  have ha : 0 < a := by
    dsimp [a]
    exact lt_min hc (by norm_num)
  have hhamLower (x : GKEK.Phase d) :
      a * ‖x‖ ^ 2 - C ≤ GKEK.ham U x := by
    have hnorm : ‖x‖ ^ 2 = ‖x.q‖ ^ 2 + ‖x.p‖ ^ 2 := by
      simpa [GKEK.Phase.q, GKEK.Phase.p] using
        (WithLp.prod_norm_sq_eq_of_L2 x)
    rw [hnorm]
    dsimp [GKEK.ham, a]
    nlinarith [hboundU x.q,
      mul_nonneg (sub_nonneg.mpr (min_le_left c (1 / 2))) (sq_nonneg ‖x.q‖),
      mul_nonneg (sub_nonneg.mpr (min_le_right c (1 / 2))) (sq_nonneg ‖x.p‖)]
  have hgaussian :
      Integrable (fun x : GKEK.Phase d => Real.exp (-(a / ε) * ‖x‖ ^ 2)) :=
    cuspProjectPhaseGaussianIntegrable (div_pos ha hε)
  have hmajor : Integrable (fun x : GKEK.Phase d =>
      Real.exp (C / ε) * Real.exp (-(a / ε) * ‖x‖ ^ 2)) :=
    hgaussian.const_mul (Real.exp (C / ε))
  have hcont : Continuous (GKEK.gibbsDensity U ε) := by
    change Continuous (fun x => Real.exp (-GKEK.ham U x / ε))
    exact Real.continuous_exp.comp ((cuspProjectHamiltonianContinuous U hLip).neg.div_const ε)
  refine hmajor.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  change |Real.exp (-GKEK.ham U x / ε)| ≤ _
  rw [abs_of_nonneg (Real.exp_nonneg _)]
  have hquot := div_le_div_of_nonneg_right (hhamLower x) (le_of_lt hε)
  have hexp : -GKEK.ham U x / ε ≤ C / ε + (-(a / ε)) * ‖x‖ ^ 2 := by
    calc
      -GKEK.ham U x / ε = -(GKEK.ham U x / ε) := by ring
      _ ≤ -((a * ‖x‖ ^ 2 - C) / ε) := neg_le_neg hquot
      _ = C / ε + (-(a / ε)) * ‖x‖ ^ 2 := by ring
  calc
    Real.exp (-GKEK.ham U x / ε) ≤
        Real.exp (C / ε + (-(a / ε)) * ‖x‖ ^ 2) := Real.exp_le_exp.mpr hexp
    _ = Real.exp (C / ε) * Real.exp (-(a / ε) * ‖x‖ ^ 2) := by rw [Real.exp_add]

private theorem cuspProjectMomentumGaussianBound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r →
      r * Real.exp (-r ^ 2 / (2 * ε)) ≤ C * Real.exp (-r ^ 2 / (4 * ε)) := by
  refine ⟨max 1 (4 * ε), le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro r hr
  by_cases hr1 : r ≤ 1
  · calc
      r * Real.exp (-r ^ 2 / (2 * ε)) ≤ Real.exp (-r ^ 2 / (2 * ε)) :=
        mul_le_of_le_one_left (Real.exp_nonneg _) hr1
      _ ≤ Real.exp (-r ^ 2 / (4 * ε)) := by
        apply Real.exp_le_exp.mpr
        rw [div_le_div_iff₀ (by positivity : 0 < 2 * ε)
          (by positivity : 0 < 4 * ε)]
        nlinarith [sq_nonneg r, hε]
      _ = (1 : ℝ) * Real.exp (-r ^ 2 / (4 * ε)) := by ring
      _ ≤ max 1 (4 * ε) * Real.exp (-r ^ 2 / (4 * ε)) := by
        exact mul_le_mul_of_nonneg_right
          (show (1 : ℝ) ≤ max 1 (4 * ε) from le_max_left _ _)
          (Real.exp_nonneg _)
  · have hy : 0 ≤ r ^ 2 / (4 * ε) := by positivity
    have hyexp := Real.mul_exp_neg_le_exp_neg_one (r ^ 2 / (4 * ε))
    have hrle : r ≤ r ^ 2 := by nlinarith
    have hexp : Real.exp (-1) ≤ 1 := by
      calc
        Real.exp (-1) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by norm_num)
        _ = 1 := by simp
    have hyexp' : (r ^ 2 / (4 * ε)) * Real.exp (-(r ^ 2 / (4 * ε))) ≤ 1 :=
      le_trans hyexp hexp
    have hratio : r * Real.exp (-r ^ 2 / (4 * ε)) ≤ max 1 (4 * ε) := by
      calc
        r * Real.exp (-r ^ 2 / (4 * ε)) ≤ r ^ 2 * Real.exp (-r ^ 2 / (4 * ε)) :=
          mul_le_mul_of_nonneg_right hrle (Real.exp_nonneg _)
        _ = (4 * ε) * ((r ^ 2 / (4 * ε)) * Real.exp (-(r ^ 2 / (4 * ε)))) := by
          field_simp [ne_of_gt hε]
        _ ≤ (4 * ε) * 1 := mul_le_mul_of_nonneg_left hyexp' (by positivity)
        _ = 4 * ε := by ring
        _ ≤ max 1 (4 * ε) := le_max_right _ _
    calc
      r * Real.exp (-r ^ 2 / (2 * ε)) =
          (r * Real.exp (-r ^ 2 / (4 * ε))) * Real.exp (-r ^ 2 / (4 * ε)) := by
        have hscale : -r ^ 2 / (2 * ε) =
            -r ^ 2 / (4 * ε) + -r ^ 2 / (4 * ε) := by
          field_simp [ne_of_gt hε]
          ring
        rw [hscale, Real.exp_add]
        ring
      _ ≤ max 1 (4 * ε) * Real.exp (-r ^ 2 / (4 * ε)) :=
        mul_le_mul_of_nonneg_right hratio (Real.exp_nonneg _)

private theorem cuspProjectMomentumWeightedGibbsIntegrable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U) :
    Integrable (fun x : GKEK.Phase d => ‖x.p‖ * GKEK.gibbsDensity U ε x) := by
  have hρ : Integrable (GKEK.gibbsDensity U (2 * ε)) :=
    cuspProjectGibbsDensityIntegrable U (2 * ε) (by positivity) hLip hU0 hConf
  obtain ⟨C, hC, hmoment⟩ := cuspProjectMomentumGaussianBound hε
  have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).1)
    exact continuous_fst.comp (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).2)
    exact continuous_snd.comp (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hρcont : Continuous (GKEK.gibbsDensity U ε) :=
    Real.continuous_exp.comp ((cuspProjectHamiltonianContinuous U hLip).neg.div_const ε)
  have hmeas : AEStronglyMeasurable
      (fun x : GKEK.Phase d => ‖x.p‖ * GKEK.gibbsDensity U ε x) := by
    exact ((continuous_norm.comp hp).mul hρcont).aestronglyMeasurable
  refine (hρ.const_mul C).mono' hmeas (ae_of_all _ fun x => ?_)
  have hp := hmoment ‖x.p‖ (norm_nonneg _)
  have hUexp : Real.exp (-U x.q / ε) ≤ Real.exp (-U x.q / (2 * ε)) := by
    apply Real.exp_le_exp.mpr
    rw [div_le_div_iff₀ hε (by positivity : 0 < 2 * ε)]
    nlinarith [hU0 x.q, hε]
  have hpoint :
      ‖x.p‖ * GKEK.gibbsDensity U ε x ≤
        C * GKEK.gibbsDensity U (2 * ε) x := by
    change ‖x.p‖ * Real.exp (-GKEK.ham U x / ε) ≤
      C * Real.exp (-GKEK.ham U x / (2 * ε))
    have hρ₁ : Real.exp (-GKEK.ham U x / ε) =
        Real.exp (-U x.q / ε) * Real.exp (-‖x.p‖ ^ 2 / (2 * ε)) := by
      rw [GKEK.ham]
      rw [show -(U x.q + ‖x.p‖ ^ 2 / 2) / ε =
        -U x.q / ε + -‖x.p‖ ^ 2 / (2 * ε) by ring, Real.exp_add]
    have hρ₂ : Real.exp (-GKEK.ham U x / (2 * ε)) =
        Real.exp (-U x.q / (2 * ε)) * Real.exp (-‖x.p‖ ^ 2 / (4 * ε)) := by
      rw [GKEK.ham]
      rw [show -(U x.q + ‖x.p‖ ^ 2 / 2) / (2 * ε) =
        -U x.q / (2 * ε) + -‖x.p‖ ^ 2 / (4 * ε) by ring, Real.exp_add]
    rw [hρ₁, hρ₂]
    calc
      _ = Real.exp (-U x.q / ε) *
          (‖x.p‖ * Real.exp (-‖x.p‖ ^ 2 / (2 * ε))) := by ring
      _ ≤ Real.exp (-U x.q / (2 * ε)) *
          (C * Real.exp (-‖x.p‖ ^ 2 / (4 * ε))) := by
        apply mul_le_mul hUexp hp
        · exact mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
        · exact Real.exp_nonneg _
      _ = _ := by ring
  have hleft_nonneg : 0 ≤ ‖x.p‖ * GKEK.gibbsDensity U ε x :=
    mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  have hright_nonneg : 0 ≤ C * GKEK.gibbsDensity U (2 * ε) x :=
    mul_nonneg hC (Real.exp_nonneg _)
  simpa only [Real.norm_eq_abs, abs_of_nonneg hleft_nonneg,
    abs_of_nonneg hright_nonneg] using hpoint

private theorem cuspProjectCompactContinuousBound {α : Type*} [TopologicalSpace α]
    [T2Space α] {f : α → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C := by
  have hK : IsCompact (tsupport f) := hfc
  obtain ⟨C, hC⟩ := hK.bddAbove_image (f := fun x => |f x|) hf.continuousOn.abs
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x
  by_cases hx : x ∈ tsupport f
  · have hfx : |f x| ∈ (fun x => |f x|) '' tsupport f := ⟨x, hx, rfl⟩
    exact (hC hfx).trans (le_max_left C 0)
  · have hzero : f x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds
    simp [hzero]

private theorem cuspProjectDominatedIntegralLimit {α ι : Type*}
    [MeasurableSpace α] {μ : Measure α} {l : Filter ι} [l.IsCountablyGenerated]
    (a g : α → ℝ) (ha : Integrable a μ) (F : ι → α → ℝ)
    (hFmeas : ∀ i, AEStronglyMeasurable (F i) μ)
    (hFbound : ∀ i x, |F i x| ≤ 1)
    (hFconv : ∀ x, Tendsto (fun i => F i x) l (𝓝 (g x))) :
    Tendsto (fun i => ∫ x, a x * F i x ∂μ) l (𝓝 (∫ x, a x * g x ∂μ)) := by
  have hprodMeas : ∀ i, AEStronglyMeasurable (fun x => a x * F i x) μ :=
    fun i => ha.aestronglyMeasurable.mul (hFmeas i)
  have hlim : ∀ᵐ x ∂μ,
      Tendsto (fun i => a x * F i x) l (𝓝 (a x * g x)) := by
    filter_upwards [] with x
    exact tendsto_const_nhds.mul (hFconv x)
  have hbound : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖a x * F i x‖ ≤ ‖a x‖ := by
    filter_upwards [] with i
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    nlinarith [abs_nonneg (a x), hFbound i x]
  exact tendsto_integral_filter_of_dominated_convergence
    (bound := fun x => ‖a x‖) (Filter.Eventually.of_forall hprodMeas)
    hbound ha.norm hlim

private theorem cuspProjectGibbsIntegral_eq_density {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U)
    (g : GKEK.Phase d → ℝ) :
    (∫ x, g x ∂GKEK.gibbs U ε) =
      ∫ x, GKEK.gibbsDensity U ε x * g x ∂volume := by
  have hρcont : Continuous (GKEK.gibbsDensity U ε) := by
    exact Real.continuous_exp.comp
      ((cuspProjectHamiltonianContinuous U hLip).neg.div_const ε)
  have hρdensity : Measurable (fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)) :=
    ENNReal.measurable_ofReal.comp hρcont.measurable
  rw [GKEK.gibbs, integral_withDensity_eq_integral_toReal_smul]
  · apply integral_congr_ae
    filter_upwards [] with x
    have hρ : 0 ≤ GKEK.gibbsDensity U ε x := (Real.exp_pos _).le
    change (ENNReal.ofReal (GKEK.gibbsDensity U ε x)).toReal * g x = _
    rw [ENNReal.toReal_ofReal hρ]
  · exact hρdensity
  · filter_upwards [] with x
    exact ENNReal.ofReal_lt_top

private theorem cuspProjectEnergySublevelCompact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U) {R : ℝ} (hR : 0 < R) :
    IsCompact {x : GKEK.Phase d | GKEK.ham U x ≤ 2 * R} := by
  obtain ⟨c, C, hc, hC, hconf⟩ := hConf
  let M : ℝ := Real.sqrt ((2 * R + C) / c + 4 * R)
  have hclosed : IsClosed {x : GKEK.Phase d | GKEK.ham U x ≤ 2 * R} :=
    isClosed_le (cuspProjectHamiltonianContinuous U hLip) continuous_const
  apply (isCompact_closedBall (0 : GKEK.Phase d) M).of_isClosed_subset hclosed
  intro x hx
  have hq : ‖x.q‖ ^ 2 ≤ (2 * R + C) / c := by
    have hlow := hconf x.q
    have hUle : U x.q ≤ 2 * R := by
      have hp0 : 0 ≤ ‖x.p‖ ^ 2 / 2 := by positivity
      change U x.q + ‖x.p‖ ^ 2 / 2 ≤ 2 * R at hx
      linarith
    have hsq : c * ‖x.q‖ ^ 2 ≤ 2 * R + C := by linarith
    apply (le_div_iff₀ hc).2
    calc
      ‖x.q‖ ^ 2 * c = c * ‖x.q‖ ^ 2 := by ring
      _ ≤ 2 * R + C := hsq
  have hp : ‖x.p‖ ^ 2 ≤ 4 * R := by
    change U x.q + ‖x.p‖ ^ 2 / 2 ≤ 2 * R at hx
    nlinarith [hU0 x.q, sq_nonneg ‖x.p‖]
  have hnormsq : ‖x‖ ^ 2 ≤ (2 * R + C) / c + 4 * R := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simpa [GKEK.Phase.q, GKEK.Phase.p] using
      (show ‖x.q‖ ^ 2 + ‖x.p‖ ^ 2 ≤ (2 * R + C) / c + 4 * R by nlinarith)
  have hrad0 : 0 ≤ (2 * R + C) / c + 4 * R := by positivity
  have hrad : ‖x‖ ≤ M := by
    apply (sq_le_sq₀ (norm_nonneg x) (Real.sqrt_nonneg _)).1
    simpa [M, Real.sq_sqrt hrad0] using hnormsq
  simpa [Metric.mem_closedBall, dist_eq_norm] using hrad

private theorem cuspProjectAdjointMeasurable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (ψ : GKEK.Phase d → ℝ)
    (hψ : GKEK.IsPhaseTest ψ) :
    Measurable (fun x => GKEK.adjOp U γ ε (fun z => ψ z.2) (0, x)) := by
  have hdata := GKEK.Internal.Cauchy.kineticCauchyPhaseDifferentialData ψ hψ
  have hqcont : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (fun x : GKEK.Phase d => (WithLp.ofLp x).1)
    exact continuous_fst.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := GKEK.Pos d) (β := GKEK.Pos d))
  have hpcont : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (fun x : GKEK.Phase d => (WithLp.ofLp x).2)
    exact continuous_snd.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := GKEK.Pos d) (β := GKEK.Pos d))
  have hQ : Continuous (fun x => GKEK.gradQ (fun z => ψ z.2) (0, x)) := hdata.1.1
  have hP : Continuous (fun x => GKEK.gradP (fun z => ψ z.2) (0, x)) := hdata.2.1.1
  have hD : Continuous (fun x => GKEK.lapP (fun z => ψ z.2) (0, x)) := hdata.2.2.1
  have hGradU : Measurable (fun x : GKEK.Phase d => gradient U x.q) :=
    (TauCeti.measurable_gradient U).comp hqcont.measurable
  change Measurable (fun x =>
    -inner ℝ x.p (GKEK.gradQ (fun z => ψ z.2) (0, x)) +
      inner ℝ (gradient U x.q - γ • x.p) (GKEK.gradP (fun z => ψ z.2) (0, x)) +
      γ * ε * GKEK.lapP (fun z => ψ z.2) (0, x))
  exact (hpcont.measurable.inner hQ.measurable).neg.add
    ((hGradU.sub (hpcont.measurable.const_smul γ)).inner hP.measurable) |>.add
      (hD.measurable.const_mul (γ * ε))

private theorem cuspProjectL2Holder {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f (2 : ℝ≥0∞) μ) (hg : MemLp g (2 : ℝ≥0∞) μ) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤
      (eLpNorm f (2 : ℝ≥0∞) μ).toReal * (eLpNorm g (2 : ℝ≥0∞) μ).toReal := by
  have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hf
  have hg' : MemLp g (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hg
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf' hg'
  have hfLp : lpNorm f (2 : ℝ≥0∞) μ =
      (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (p := (2 : ℝ≥0∞))
      (μ := μ) (by norm_num) (by norm_num) hf.aestronglyMeasurable]
    norm_num
  have hgLp : lpNorm g (2 : ℝ≥0∞) μ =
      (∫ x, ‖g x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (p := (2 : ℝ≥0∞))
      (μ := μ) (by norm_num) (by norm_num) hg.aestronglyMeasurable]
    norm_num
  calc
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ lpNorm f (2 : ℝ≥0∞) μ * lpNorm g (2 : ℝ≥0∞) μ := by
      rw [hfLp, hgLp]
      exact h
    _ = (eLpNorm f (2 : ℝ≥0∞) μ).toReal *
        (eLpNorm g (2 : ℝ≥0∞) μ).toReal := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]

private theorem cuspProjectMollifier {d : ℕ} :
    ∃ ϑ : GKEK.Pos d → ℝ,
      ContDiff ℝ ∞ ϑ ∧ HasCompactSupport ϑ ∧ (∀ q, 0 ≤ ϑ q) ∧
      (∀ q, ϑ (-q) = ϑ q) ∧ (∫ q, ϑ q ∂volume) = 1 := by
  let b : ContDiffBump (0 : GKEK.Pos d) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let ϑ : GKEK.Pos d → ℝ := b.normed volume
  refine ⟨ϑ, ?_, ?_, ?_, ?_, ?_⟩
  · exact ContDiffBump.contDiff_normed b
  · exact ContDiffBump.hasCompactSupport_normed b
  · intro q
    exact ContDiffBump.nonneg_normed b q
  · intro q
    exact ContDiffBump.normed_neg b q
  · exact ContDiffBump.integral_normed b

private theorem cuspProjectCutoffProfile :
    let χ₀ : ℝ → ℝ := fun s => 1 - Real.smoothTransition (s - 1)
    ContDiff ℝ ∞ χ₀ ∧ Antitone χ₀ ∧
      (∀ s, 0 ≤ s → 0 ≤ χ₀ s ∧ χ₀ s ≤ 1) ∧
      (∀ s, s ∈ Icc (0 : ℝ) 1 → χ₀ s = 1) ∧
      (∀ s, 2 ≤ s → χ₀ s = 0) := by
  dsimp only
  let χ : ℝ → ℝ := fun s => 1 - Real.smoothTransition (s - 1)
  have hsmooth : ContDiff ℝ ∞ χ := by
    dsimp [χ]
    exact contDiff_const.sub
      (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  have hanti : Antitone χ := by
    intro s t hst
    dsimp [χ]
    exact sub_le_sub_left
      (Real.smoothTransition.monotone (sub_le_sub_right hst 1)) _
  have hrange : ∀ s, 0 ≤ s → 0 ≤ χ s ∧ χ s ≤ 1 := by
    intro s _
    constructor <;> dsimp [χ] <;>
      linarith [Real.smoothTransition.le_one (s - 1),
        Real.smoothTransition.nonneg (s - 1)]
  have hone : ∀ s, s ∈ Icc (0 : ℝ) 1 → χ s = 1 := by
    intro s hs
    simp [χ, Real.smoothTransition.zero_of_nonpos, sub_nonpos.mpr hs.2]
  have hzero : ∀ s, 2 ≤ s → χ s = 0 := by
    intro s hs
    have h : 1 ≤ s - 1 := by linarith
    simp [χ, Real.smoothTransition.one_of_one_le h]
  exact ⟨hsmooth, hanti, hrange, hone, hzero⟩

private theorem cuspProjectIntegralRestrict {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (K : Set α) (hK : MeasurableSet K) (g : α → ℝ)
    (hg : ∀ x ∉ K, g x = 0) :
    ∫ x, g x ∂μ = ∫ x in K, g x ∂μ := by
  calc
    ∫ x, g x ∂μ = ∫ x, K.indicator g x ∂μ := by
      congr 1
      funext x
      by_cases hx : x ∈ K
      · simp [hx]
      · simp [hx, hg x hx]
    _ = ∫ x in K, g x ∂μ := by rw [integral_indicator hK]

private theorem cuspProjectEssentiallyBoundedOnOfContinuous {α : Type*}
    [MeasurableSpace α] [TopologicalSpace α] [T2Space α] [BorelSpace α]
    (μ : Measure α) (hμ : IsFiniteMeasure μ) (K : Set α) (hK : IsCompact K)
    (a : α → ℝ) (ha : Continuous a) : GKEK.EssentiallyBoundedOn μ K a := by
  haveI instCuspProjectFiniteMeasure : IsFiniteMeasure μ := hμ
  haveI instCuspProjectRestrictFinite : IsFiniteMeasure (μ.restrict K) := by
    apply isFiniteMeasure_restrict.mpr
    exact ((measure_mono (Set.subset_univ K)).trans_lt
      (measure_lt_top μ Set.univ)).ne
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  change MemLp a ⊤ (μ.restrict K)
  exact MemLp.of_bound (ha.measurable.aestronglyMeasurable.restrict) (max C 0)
    ((ae_restrict_mem hK.measurableSet).mono fun x hx =>
      le_trans (hC x hx) (le_max_left C 0))

private theorem cuspProjectAdjOpZeroOutside {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (K : Set (GKEK.Phase d))
    (ψ : GKEK.Phase d → ℝ) (hψ : GKEK.IsPhaseTest ψ)
    (hψK : tsupport ψ ⊆ K) {x : GKEK.Phase d} (hx : x ∉ K) :
    GKEK.adjOp U γ ε (fun z => ψ z.2) (0, x) = 0 := by
  let Q : GKEK.Phase d → GKEK.Pos d := fun y => GKEK.gradQ (fun z => ψ z.2) (0, y)
  let P : GKEK.Phase d → GKEK.Pos d := fun y => GKEK.gradP (fun z => ψ z.2) (0, y)
  let D : GKEK.Phase d → ℝ := fun y => GKEK.lapP (fun z => ψ z.2) (0, y)
  have hdata := GKEK.Internal.Cauchy.kineticCauchyPhaseDifferentialData ψ hψ
  dsimp only [Q, P, D] at hdata ⊢
  have hQ : Q x = 0 := by
    by_contra hne
    have hmem : x ∈ Function.support Q := Function.mem_support.mpr hne
    exact hx (hψK (hdata.1.2 hmem))
  have hP : P x = 0 := by
    by_contra hne
    have hmem : x ∈ Function.support P := Function.mem_support.mpr hne
    exact hx (hψK (hdata.2.1.2 hmem))
  have hD : D x = 0 := by
    by_contra hne
    have hmem : x ∈ Function.support D := Function.mem_support.mpr hne
    exact hx (hψK (hdata.2.2.2 hmem))
  simp [GKEK.adjOp, Q, P, D, hQ, hP, hD]

private theorem cuspProjectFixedCutoffIdentity {d : ℕ}
    (hdim : 1 ≤ d) (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U)
    (A B : Set (GKEK.Phase d)) (μA μB : Measure (GKEK.Phase d))
    (hμAfin : IsFiniteMeasure μA) (hμBfin : IsFiniteMeasure μB)
    (hforward : ∀ φ, GKEK.IsPhaseTest φ →
      GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε
        (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) φ =
        (∫ x, φ x ∂μA) - ∫ x, φ x ∂μB)
    (f : GKEK.Pos d → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (R : ℝ) (hR : 1 ≤ R) :
    let h := GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
    let χ₀ : ℝ → ℝ := fun s => 1 - Real.smoothTransition (s - 1)
    let χR := GKEK.hamiltonianCutoff χ₀ U R
    let F := GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R
    (∫ x, h x * GKEK.gibbsDensity U ε x *
      inner ℝ x.p (gradient f x.q) * χR x ∂volume) -
      ∫ x, h x * f x.q * GKEK.gibbsDensity U ε x * F x ∂volume =
        (∫ x, f x.q * χR x ∂μA) - ∫ x, f x.q * χR x ∂μB := by
  classical
  letI instCuspProjectMuAFinite : IsFiniteMeasure μA := hμAfin
  letI instCuspProjectMuBFinite : IsFiniteMeasure μB := hμBfin
  let h : GKEK.Phase d → ℝ :=
    GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
  let χ₀ : ℝ → ℝ := fun s => 1 - Real.smoothTransition (s - 1)
  let χR : GKEK.Phase d → ℝ := GKEK.hamiltonianCutoff χ₀ U R
  let F : GKEK.Phase d → ℝ :=
    GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R
  have hConf' : GKEK.Internal.Cauchy.QuadraticallyConfined U := hConf
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  rcases cuspProjectCutoffProfile with
    ⟨hχsmooth, hχmono, hχrange, hχone, hχzero⟩
  rcases cuspProjectMollifier (d := d) with
    ⟨ϑ, hϑsmooth, hϑcompact, hϑnonneg, hϑsymm, hϑmass⟩
  let Uj : ℕ → GKEK.Pos d → ℝ := fun j =>
    GKEK.Internal.Cauchy.smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
  let χRj : ℕ → GKEK.Phase d → ℝ := fun j x =>
    GKEK.hamiltonianCutoff χ₀ (Uj j) R x
  have happ := GKEK.Internal.Cauchy.kineticCutoffApproximation hdim U γ ε
    hγ hε hLip hU0 hConf' χ₀ hχsmooth hχmono hχrange hχone hχzero ϑ
    hϑsmooth hϑcompact hϑnonneg hϑsymm hϑmass R hRpos
  dsimp only at happ
  rcases happ with ⟨K, hKcompact, hKlimit, hKj, hvalue, huniform,
    hgradUniform, htransportZero, htransportFormula, htransportL2,
    htransportPair, hprofile⟩
  have hcutTest (j : ℕ) : GKEK.IsPhaseTest (χRj j) := by
    simpa [χRj, Uj] using (hKj j).2
  have hcutLimit (x : GKEK.Phase d) :
      Tendsto (fun j : ℕ => χRj j x) atTop (𝓝 (χR x)) := by
    apply Metric.tendsto_nhds.2
    intro δ hδ
    filter_upwards [huniform δ hδ] with j hj
    change |χRj j x - χR x| < δ
    simpa [χRj, χR, Uj] using hj x
  have hUj0 (j : ℕ) (q : GKEK.Pos d) : 0 ≤ Uj j q := by
    dsimp [Uj]
    rw [GKEK.Internal.Cauchy.smoothedPotential]
    exact integral_nonneg fun y =>
      mul_nonneg (mul_nonneg (hU0 (q - y)) (by positivity)) (hϑnonneg _)
  have hcutBound (j : ℕ) (x : GKEK.Phase d) : |χRj j x| ≤ 1 := by
    have hham : 0 ≤ GKEK.ham (Uj j) x := by
      rw [GKEK.ham]
      exact add_nonneg (hUj0 j x.q) (by positivity)
    have harg : 0 ≤ GKEK.ham (Uj j) x / R := div_nonneg hham hRpos.le
    simpa [χRj, χ₀, GKEK.hamiltonianCutoff, abs_of_nonneg
      ((hχrange _ harg).1)] using (hχrange _ harg).2
  have hcutLimitBound (x : GKEK.Phase d) : |χR x| ≤ 1 := by
    have hham : 0 ≤ GKEK.ham U x := by
      rw [GKEK.ham]
      exact add_nonneg (hU0 x.q) (by positivity)
    have harg : 0 ≤ GKEK.ham U x / R := div_nonneg hham hRpos.le
    simpa [χR, χ₀, GKEK.hamiltonianCutoff, abs_of_nonneg
      ((hχrange _ harg).1)] using (hχrange _ harg).2
  have hρint : Integrable (GKEK.gibbsDensity U ε) :=
    cuspProjectGibbsDensityIntegrable U ε hε hLip hU0 hConf'
  have hρnonneg (x : GKEK.Phase d) : 0 ≤ GKEK.gibbsDensity U ε x :=
    (Real.exp_pos _).le
  have hρle1 (x : GKEK.Phase d) : GKEK.gibbsDensity U ε x ≤ 1 := by
    have hU := hU0 x.q
    have hp : 0 ≤ ‖x.p‖ ^ 2 / 2 := by positivity
    have hham : 0 ≤ U x.q + ‖x.p‖ ^ 2 / 2 := add_nonneg hU hp
    have hdiv : 0 ≤ (U x.q + ‖x.p‖ ^ 2 / 2) / ε := div_nonneg hham hε.le
    have hExp : -GKEK.ham U x / ε ≤ 0 := by
      rw [GKEK.ham, neg_div]
      exact neg_nonpos.mpr hdiv
    rw [GKEK.gibbsDensity, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr hExp
  have hρsq : Integrable (fun x : GKEK.Phase d =>
      (GKEK.gibbsDensity U ε x) ^ 2) := by
    have hprod : Integrable (fun x : GKEK.Phase d =>
        GKEK.gibbsDensity U ε x * GKEK.gibbsDensity U ε x) := by
      refine hρint.mono'
        (hρint.aestronglyMeasurable.mul hρint.aestronglyMeasurable)
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρnonneg x)]
      calc
        GKEK.gibbsDensity U ε x * GKEK.gibbsDensity U ε x ≤
            1 * GKEK.gibbsDensity U ε x :=
          mul_le_mul_of_nonneg_right (hρle1 x) (hρnonneg x)
        _ = GKEK.gibbsDensity U ε x := by ring
    simpa [pow_two] using hprod
  have hρmem : MemLp (GKEK.gibbsDensity U ε) (2 : ℝ≥0∞) volume :=
    (memLp_two_iff_integrable_sq hρint.aestronglyMeasurable).2 hρsq
  have hhdata := cuspProjectSelectedForwardMeasurableBounded U γ ε A B
  have hhmeas : Measurable h := by simpa [h] using hhdata.1
  have hh01 (x : GKEK.Phase d) : 0 ≤ h x ∧ h x ≤ 1 := by
    simpa [h] using hhdata.2 x
  have hqcont : Continuous (fun x : GKEK.Phase d => x.q) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).1)
    exact continuous_fst.comp
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hpcont : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).2)
    exact continuous_snd.comp
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hphasef : Continuous (fun x : GKEK.Phase d => f x.q) :=
    hf.continuous.comp hqcont
  obtain ⟨Cf, hCf, hfBound⟩ :=
    cuspProjectCompactContinuousBound hf.continuous hfc
  let w : GKEK.Phase d → ℝ := fun x => h x * f x.q * GKEK.gibbsDensity U ε x
  have hwsm : AEStronglyMeasurable w volume := by
    dsimp [w]
    exact (hhmeas.aestronglyMeasurable.mul hphasef.aestronglyMeasurable).mul
      hρint.aestronglyMeasurable
  have hwSqBound (x : GKEK.Phase d) : w x ^ 2 ≤ Cf ^ 2 *
      (GKEK.gibbsDensity U ε x) ^ 2 := by
    have hcoeff : |h x * f x.q| ≤ Cf := by
      rw [abs_mul]
      calc
        |h x| * |f x.q| ≤ 1 * Cf :=
          mul_le_mul (abs_le.mpr ⟨by linarith [(hh01 x).1], (hh01 x).2⟩)
            (hfBound x.q) (abs_nonneg _) (by norm_num)
        _ = Cf := by ring
    dsimp [w]
    have hρ := hρnonneg x
    have hρsq := sq_nonneg (GKEK.gibbsDensity U ε x)
    have hcoeff' : (h x * f x.q) ^ 2 ≤ Cf ^ 2 := by
      exact (sq_le_sq).2 (by simpa [abs_of_nonneg hCf] using hcoeff)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hcoeff' hρsq
  have hwSq : Integrable (fun x : GKEK.Phase d => w x ^ 2) := by
    have hwProd : Integrable (fun x : GKEK.Phase d => w x * w x) := by
      refine (hρsq.const_mul (Cf ^ 2)).mono'
        (hwsm.mul hwsm) ?_
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_mul]
      calc
        |w x| * |w x| = w x ^ 2 := by rw [← pow_two, sq_abs]
        _ ≤ Cf ^ 2 * (GKEK.gibbsDensity U ε x) ^ 2 := hwSqBound x
    simpa [pow_two] using hwProd
  have hwmem : MemLp w (2 : ℝ≥0∞) volume :=
    (memLp_two_iff_integrable_sq hwsm).2 hwSq
  have hgradCont : Continuous (gradient f) := hf.continuous_gradient (by norm_num)
  have hgradCompact : HasCompactSupport (gradient f) := hfc.gradient
  obtain ⟨Cg, hCg, hgradBound⟩ := cuspProjectCompactContinuousBound
    (continuous_norm.comp hgradCont) hgradCompact.norm
  have hpmom : Integrable (fun x : GKEK.Phase d =>
      ‖x.p‖ * GKEK.gibbsDensity U ε x) :=
    cuspProjectMomentumWeightedGibbsIntegrable U ε hε hLip hU0 hConf'
  have hdotCont : Continuous (fun x : GKEK.Phase d =>
      inner ℝ x.p (gradient f x.q)) := by
    exact hpcont.inner (hgradCont.comp hqcont)
  let a : GKEK.Phase d → ℝ := fun x =>
    h x * GKEK.gibbsDensity U ε x * inner ℝ x.p (gradient f x.q)
  have hasm : AEStronglyMeasurable a volume := by
    dsimp [a]
    exact (hhmeas.aestronglyMeasurable.mul hρint.aestronglyMeasurable).mul
      hdotCont.aestronglyMeasurable
  have haInt : Integrable a volume := by
    refine hpmom.const_mul Cg |>.mono' hasm ?_
    filter_upwards [] with x
    change |h x * GKEK.gibbsDensity U ε x *
        inner ℝ x.p (gradient f x.q)| ≤ Cg *
          (‖x.p‖ * GKEK.gibbsDensity U ε x)
    rw [abs_mul, abs_mul]
    have hcoeff : |h x| ≤ 1 := abs_le.mpr ⟨by linarith [(hh01 x).1], (hh01 x).2⟩
    have hdot : |inner ℝ x.p (gradient f x.q)| ≤ ‖x.p‖ * Cg := by
      have hgrad : ‖gradient f x.q‖ ≤ Cg := by
        simpa [abs_of_nonneg (norm_nonneg _)] using hgradBound x.q
      calc
        |inner ℝ x.p (gradient f x.q)| ≤ ‖x.p‖ * ‖gradient f x.q‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖x.p‖ * Cg := mul_le_mul_of_nonneg_left hgrad (norm_nonneg _)
    have hρ := hρnonneg x
    rw [abs_of_nonneg hρ]
    calc
      |h x| * GKEK.gibbsDensity U ε x * |inner ℝ x.p (gradient f x.q)| ≤
          1 * GKEK.gibbsDensity U ε x * (‖x.p‖ * Cg) := by
            gcongr
      _ = Cg * (‖x.p‖ * GKEK.gibbsDensity U ε x) := by ring
  have hL2 := GKEK.Internal.Cauchy.kineticCauchyCutoffStrongL2 hdim U γ ε R
    hγ hε hRpos hLip hU0 hConf' χ₀ hχsmooth hχmono hχrange hχone hχzero
    ϑ hϑsmooth hϑcompact hϑnonneg hϑsymm hϑmass
  obtain ⟨Ccut, hCcut, hcutBounds⟩ := GKEK.Internal.Cauchy.kineticCutoffBounds
    hdim γ ε hγ hε χ₀ hχsmooth hχmono hχrange hχone hχzero
  rcases hcutBounds U hLip hU0 hConf' R hR with
    ⟨_hcutGrad, hFpoint, _hFintBound, hFtail⟩
  have hχ'cont : Continuous (deriv χ₀) :=
    hχsmooth.continuous_deriv (n := ∞) (by norm_num)
  have hχ'diff : ContDiff ℝ ∞ (deriv χ₀) :=
    (contDiff_infty_iff_deriv.mp hχsmooth).2
  have hχ''cont : Continuous (deriv (deriv χ₀)) :=
    hχ'diff.continuous_deriv (n := ∞) (by norm_num)
  have hhamcont : Continuous (GKEK.ham U) :=
    cuspProjectHamiltonianContinuous U hLip
  have hFcont : Continuous F := by
    dsimp only [F, GKEK.hamiltonianCutoffLimitOperatorValue]
    have hs : Continuous (fun x : GKEK.Phase d => GKEK.ham U x / R) :=
      hhamcont.div_const R
    have hχ's : Continuous (fun x : GKEK.Phase d => deriv χ₀
        (GKEK.ham U x / R)) := hχ'cont.comp hs
    have hχ''s : Continuous (fun x : GKEK.Phase d => deriv (deriv χ₀)
        (GKEK.ham U x / R)) := hχ''cont.comp hs
    have hp2 : Continuous (fun x : GKEK.Phase d => ‖x.p‖ ^ 2) :=
      (continuous_norm.comp hpcont).pow 2
    change Continuous (fun x : GKEK.Phase d =>
      γ * deriv χ₀ (GKEK.ham U x / R) * ((d : ℝ) * ε - ‖x.p‖ ^ 2) / R +
        γ * ε * deriv (deriv χ₀) (GKEK.ham U x / R) * ‖x.p‖ ^ 2 / R ^ 2)
    exact (((continuous_const.mul hχ's).mul
      (continuous_const.sub hp2)).div_const R).add
      (((continuous_const.mul hχ''s).mul hp2).div_const (R ^ 2))
  have hFzero (x : GKEK.Phase d) (hx : 2 * R < GKEK.ham U x) : F x = 0 := by
    have hpoint : |F x| ≤ 0 := by
      simpa [F, Set.indicator, not_le_of_gt hx] using hFpoint x
    exact abs_eq_zero.mp (le_antisymm hpoint (abs_nonneg _))
  have hFsupport : Function.support F ⊆ {x : GKEK.Phase d | GKEK.ham U x ≤ 2 * R} := by
    intro x hx
    by_contra hxK
    exact hx (hFzero x (lt_of_not_ge hxK))
  have hFcompact : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact
      (cuspProjectEnergySublevelCompact U hLip hU0 hConf' hRpos) hFsupport
  have hFmem : MemLp F (2 : ℝ≥0∞) volume :=
    hFcont.memLp_of_hasCompactSupport hFcompact
  obtain ⟨Kop, hKop, hKopLimit, hKopj, Cop, hCop, hOpBound⟩ :=
    GKEK.Internal.Cauchy.kineticCauchyCutoffOperatorBound hdim U γ ε R
      hγ hε hRpos hLip hU0 hConf' χ₀ hχsmooth hχmono hχrange hχone hχzero
      ϑ hϑsmooth hϑcompact hϑnonneg hϑsymm hϑmass
  let Oj : ℕ → GKEK.Phase d → ℝ := fun j x =>
    GKEK.adjOp U γ ε (fun z => χRj j z.2) (0, x)
  have hOjmeas (j : ℕ) : Measurable (Oj j) := by
    exact cuspProjectAdjointMeasurable U γ ε (χRj j) (hcutTest j)
  have hOjzero (j : ℕ) {x : GKEK.Phase d} (hx : x ∉ Kop) : Oj j x = 0 := by
    exact cuspProjectAdjOpZeroOutside U γ ε Kop (χRj j) (hcutTest j)
      (hKopj j) hx
  have hOjMem (j : ℕ) : MemLp (Oj j) (2 : ℝ≥0∞) volume := by
    have hrestrict : MemLp (Oj j) (2 : ℝ≥0∞) (volume.restrict Kop) := by
      letI instCuspProjectOpRestrictFinite : IsFiniteMeasure (volume.restrict Kop) :=
        ⟨by simpa using hKop.measure_lt_top⟩
      apply MemLp.of_bound (hOjmeas j).aestronglyMeasurable.restrict Cop
      filter_upwards [ae_restrict_mem hKop.measurableSet] with x hx
      simpa [Real.norm_eq_abs, Oj] using
        le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hOpBound j x hx)
    have hEq : Oj j = Kop.indicator (Oj j) := by
      funext x
      by_cases hx : x ∈ Kop
      · simp [hx]
      · simp [hx, hOjzero j hx]
    rw [hEq, memLp_indicator_iff_restrict hKop.measurableSet.nullMeasurableSet]
    exact hrestrict
  have hqCD : ContDiff ℝ ∞ (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    change ContDiff ℝ ∞ (fun x : GKEK.Phase d => (WithLp.ofLp x).1)
    exact WithLp.contDiff_ofLp.fst
  let φj : ℕ → GKEK.Phase d → ℝ := fun j x => f x.q * χRj j x
  have hφtest (j : ℕ) : GKEK.IsPhaseTest (φj j) := by
    refine ⟨?_, ?_⟩
    · exact (hf.comp hqCD).mul (hcutTest j).1
    · exact (hcutTest j).2.mul_left
  have hsource (j : ℕ) :
      (∫ x, GKEK.gibbsDensity U ε x *
        (h x * (-GKEK.adjOp U γ ε (fun z => φj j z.2) (0, x))) ∂volume) =
        (∫ x, φj j x ∂μA) - ∫ x, φj j x ∂μB := by
    have hpair := hforward (φj j) (hφtest j)
    unfold GKEK.GibbsWeightedPhaseTestPairing at hpair
    rw [setIntegral_univ] at hpair
    rw [cuspProjectGibbsIntegral_eq_density U ε hLip] at hpair
    simpa [GKEK.gibbsAdjointTestOperator, φj] using hpair
  have hpairProduct (j : ℕ) (x : GKEK.Phase d) :
      GKEK.adjOp U γ ε (fun z => φj j z.2) (0, x) =
        -χRj j x * inner ℝ x.p (gradient f x.q) + f x.q * Oj j x := by
    simpa [φj, Oj] using
      cuspProjectAdjOpConfigProduct U γ ε f (χRj j) hf (hcutTest j).1 x
  have hpairSplit (j : ℕ) (x : GKEK.Phase d) :
      GKEK.gibbsDensity U ε x *
          (h x * (-GKEK.adjOp U γ ε (fun z => φj j z.2) (0, x))) =
        a x * χRj j x - w x * Oj j x := by
    rw [hpairProduct]
    dsimp [a, w]
    ring
  have htransInt (j : ℕ) : Integrable (fun x => a x * χRj j x) volume := by
    refine haInt.norm.mono' (haInt.aestronglyMeasurable.mul
      (hcutTest j).1.continuous.aestronglyMeasurable) ?_
    filter_upwards [] with x
    change |a x * χRj j x| ≤ |a x|
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hcutBound j x)
  have hAdjInt (j : ℕ) : Integrable (fun x => w x * Oj j x) volume :=
    memLp_one_iff_integrable.mp (hwmem.mul (hOjMem j))
  have hdecomp (j : ℕ) :
      (∫ x, GKEK.gibbsDensity U ε x *
        (h x * (-GKEK.adjOp U γ ε (fun z => φj j z.2) (0, x))) ∂volume) =
        (∫ x, a x * χRj j x ∂volume) - ∫ x, w x * Oj j x ∂volume := by
    calc
      _ = ∫ x, a x * χRj j x - w x * Oj j x ∂volume := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (hpairSplit j)
      _ = _ := integral_sub (htransInt j) (hAdjInt j)
  have hEqj (j : ℕ) :
      (∫ x, a x * χRj j x ∂volume) - ∫ x, w x * Oj j x ∂volume =
        (∫ x, φj j x ∂μA) - ∫ x, φj j x ∂μB := by
    rw [← hdecomp j]
    exact hsource j
  have htransportLimit : Tendsto
      (fun j => ∫ x, a x * χRj j x ∂volume) atTop
      (𝓝 (∫ x, a x * χR x ∂volume)) :=
    cuspProjectDominatedIntegralLimit a χR haInt (fun j => χRj j)
      (fun j => (hcutTest j).1.continuous.aestronglyMeasurable)
      hcutBound hcutLimit
  have hphasefIntA : Integrable (fun x : GKEK.Phase d => f x.q) μA := by
    letI instCuspProjectMuAFinite : IsFiniteMeasure μA := hμAfin
    apply Integrable.of_bound hphasef.measurable.aestronglyMeasurable Cf
    filter_upwards [] with x
    simpa [Real.norm_eq_abs] using hfBound x.q
  have hphasefIntB : Integrable (fun x : GKEK.Phase d => f x.q) μB := by
    letI instCuspProjectMuBFinite : IsFiniteMeasure μB := hμBfin
    apply Integrable.of_bound hphasef.measurable.aestronglyMeasurable Cf
    filter_upwards [] with x
    simpa [Real.norm_eq_abs] using hfBound x.q
  have hAcutLimit : Tendsto
      (fun j => ∫ x, φj j x ∂μA) atTop (𝓝 (∫ x, f x.q * χR x ∂μA)) :=
    by
      simpa [φj] using cuspProjectDominatedIntegralLimit
        (fun x : GKEK.Phase d => f x.q) (fun x => χR x) hphasefIntA
        (fun j => χRj j) (fun j => ((hcutTest j).1).continuous.aestronglyMeasurable)
        hcutBound hcutLimit
  have hBcutLimit : Tendsto
      (fun j => ∫ x, φj j x ∂μB) atTop (𝓝 (∫ x, f x.q * χR x ∂μB)) :=
    by
      simpa [φj] using cuspProjectDominatedIntegralLimit
        (fun x : GKEK.Phase d => f x.q) (fun x => χR x) hphasefIntB
        (fun j => χRj j) (fun j => ((hcutTest j).1).continuous.aestronglyMeasurable)
        hcutBound hcutLimit
  have hAdjDiffLimit : Tendsto
      (fun j => ∫ x, w x * (Oj j x - F x) ∂volume) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro δ hδ
    let Cw : ℝ := (eLpNorm w (2 : ℝ≥0∞) volume).toReal
    have hCw : 0 ≤ Cw := by dsimp [Cw]; exact ENNReal.toReal_nonneg
    have hden : 0 < Cw + 1 := by dsimp [Cw]; positivity
    let η : ℝ≥0∞ := ENNReal.ofReal (δ / (Cw + 1))
    have hη : 0 < η := by
      dsimp [η]
      exact ENNReal.ofReal_pos.mpr (div_pos hδ hden)
    obtain ⟨Nδ, hNδ⟩ := hL2 η hη
    filter_upwards [Filter.eventually_atTop.2
      ⟨Nδ, fun j hj => (hNδ j hj).2⟩] with j hjNδ
    have hdiffNorm : eLpNorm (fun x => Oj j x - F x) (2 : ℝ≥0∞) volume < η := by
      simpa [Oj, F, χRj, Uj] using hjNδ
    have hηtop : η < ⊤ := by simp [η]
    have hdiffFinite : eLpNorm (fun x => Oj j x - F x) (2 : ℝ≥0∞) volume ≠ ⊤ :=
      (lt_trans hdiffNorm hηtop).ne
    have hdiffReal :
        (eLpNorm (fun x => Oj j x - F x) (2 : ℝ≥0∞) volume).toReal <
          δ / (Cw + 1) := by
      calc
        _ < η.toReal :=
          (ENNReal.toReal_lt_toReal hdiffFinite hηtop.ne).2 hdiffNorm
        _ = δ / (Cw + 1) := by
          dsimp [η]
          rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ δ / (Cw + 1))]
    have hhdiffMem : MemLp (fun x => Oj j x - F x) (2 : ℝ≥0∞) volume :=
      (memLp_iff).2 (lt_trans hdiffNorm hηtop)
    have hprod := cuspProjectL2Holder hwmem hhdiffMem
    have hint : Integrable (fun x => w x * (Oj j x - F x)) volume :=
      memLp_one_iff_integrable.mp (hwmem.mul hhdiffMem)
    have hbound :
        |∫ x, w x * (Oj j x - F x) ∂volume| < δ := by
      have hfrac : Cw * (δ / (Cw + 1)) < δ := by
        have hratio : Cw / (Cw + 1) < 1 := (div_lt_one hden).2 (by linarith)
        calc
          Cw * (δ / (Cw + 1)) = δ * (Cw / (Cw + 1)) := by ring
          _ < δ * 1 := mul_lt_mul_of_pos_left hratio hδ
          _ = δ := by ring
      calc
        |∫ x, w x * (Oj j x - F x) ∂volume| ≤
            ∫ x, ‖w x‖ * ‖Oj j x - F x‖ ∂volume := by
              calc
                _ ≤ ∫ x, |w x * (Oj j x - F x)| ∂volume :=
                  abs_integral_le_integral_abs
                _ = _ := by
                  congr 1
                  funext x
                  simp [Real.norm_eq_abs, abs_mul]
        _ ≤ Cw * (eLpNorm (fun x => Oj j x - F x)
            (2 : ℝ≥0∞) volume).toReal := hprod
        _ < δ := lt_of_le_of_lt
          (mul_le_mul_of_nonneg_left hdiffReal.le hCw) hfrac
    simpa [Real.dist_eq] using hbound
  have hAdjDiffInt (j : ℕ) :
      Integrable (fun x => w x * (Oj j x - F x)) volume :=
    memLp_one_iff_integrable.mp (hwmem.mul ((hOjMem j).sub hFmem))
  have hWFLimitInt : Integrable (fun x => w x * F x) volume :=
    memLp_one_iff_integrable.mp (hwmem.mul hFmem)
  have hAdjSeqEq (j : ℕ) :
      (∫ x, w x * Oj j x ∂volume) =
        (∫ x, w x * (Oj j x - F x) ∂volume) + ∫ x, w x * F x ∂volume := by
    calc
      _ = ∫ x, w x * (Oj j x - F x) + w x * F x ∂volume := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by ring
      _ = _ := integral_add (hAdjDiffInt j) hWFLimitInt
  have hAdjLimit : Tendsto
      (fun j => ∫ x, w x * Oj j x ∂volume) atTop
      (𝓝 (∫ x, w x * F x ∂volume)) := by
    have hlim := (hAdjDiffLimit.add_const (∫ x, w x * F x ∂volume)).congr'
      (Filter.Eventually.of_forall fun j => (hAdjSeqEq j).symm)
    simpa using hlim
  have hEqjLimitLeft : Tendsto
      (fun j => (∫ x, a x * χRj j x ∂volume) - ∫ x, w x * Oj j x ∂volume)
      atTop (𝓝 ((∫ x, a x * χR x ∂volume) - ∫ x, w x * F x ∂volume)) :=
    htransportLimit.sub hAdjLimit
  have hEqjLimitRight : Tendsto
      (fun j => (∫ x, φj j x ∂μA) - ∫ x, φj j x ∂μB) atTop
      (𝓝 ((∫ x, f x.q * χR x ∂μA) - ∫ x, f x.q * χR x ∂μB)) :=
    hAcutLimit.sub hBcutLimit
  have hEqjEventually : ∀ᶠ j in atTop,
      (∫ x, a x * χRj j x ∂volume) - ∫ x, w x * Oj j x ∂volume =
        (∫ x, φj j x ∂μA) - ∫ x, φj j x ∂μB :=
    Filter.Eventually.of_forall hEqj
  have hEqjLimitLeft' := hEqjLimitLeft.congr' hEqjEventually
  have hEqFixed := tendsto_nhds_unique hEqjLimitLeft' hEqjLimitRight
  simpa [a, w, h, χR, χ₀, F] using hEqFixed

private theorem cuspProjectCutoffValueContinuous {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε R : ℝ) (χ₀ : ℝ → ℝ)
    (hLip : LocallyLipschitz U) (hχsmooth : ContDiff ℝ ∞ χ₀) :
    Continuous (GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R) := by
  have hham : Continuous (GKEK.ham U) := cuspProjectHamiltonianContinuous U hLip
  have hχ' : Continuous (deriv χ₀) :=
    hχsmooth.continuous_deriv (n := ∞) (by norm_num)
  have hχ'' : Continuous (deriv (deriv χ₀)) :=
    ((contDiff_infty_iff_deriv.mp hχsmooth).2).continuous_deriv (n := ∞) (by norm_num)
  have hp : Continuous (fun x : GKEK.Phase d => ‖x.p‖) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      ‖(WithLp.ofLp x).2‖)
    exact continuous_norm.comp (continuous_snd.comp
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous)
  have hp2 : Continuous (fun x : GKEK.Phase d => ‖x.p‖ ^ 2) := hp.pow 2
  have hs : Continuous (fun x : GKEK.Phase d => GKEK.ham U x / R) := hham.div_const R
  have hχ's := hχ'.comp hs
  have hχ''s := hχ''.comp hs
  change Continuous (fun x : GKEK.Phase d =>
    γ * deriv χ₀ (GKEK.ham U x / R) * ((d : ℝ) * ε - ‖x.p‖ ^ 2) / R +
      γ * ε * deriv (deriv χ₀) (GKEK.ham U x / R) * ‖x.p‖ ^ 2 / R ^ 2)
  exact (((continuous_const.mul hχ's).mul (continuous_const.sub hp2)).div_const R).add
    (((continuous_const.mul hχ''s).mul hp2).div_const (R ^ 2))

/-- The project divergence step in the proof of Lemma (sh:lem:current): the weighted equilibrium
equation projects to the distributional divergence identity for the selected configuration current
and the same forward source measures. -/
theorem cuspProjectEquilibriumDivergence {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d) (hstand : GKEK.Standing U qa qb)
    (lam γ ε : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (hγ : 0 < γ) (hε : 0 < ε) (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (hAB : Disjoint A B) (μA μB : Measure (GKEK.Phase d))
    (hμAfin : IsFiniteMeasure μA) (hμBfin : IsFiniteMeasure μB)
    (hμAsupp : μA ((frontier A)ᶜ) = 0) (hμBsupp : μB ((frontier B)ᶜ) = 0)
    (hforward : ∀ φ, GKEK.IsPhaseTest φ →
      GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε
        (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) φ =
        (∫ x, φ x ∂μA) - ∫ x, φ x ∂μB) :
    let h := GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
    let j := (cuspCurrentData U ε h).current
    ∀ f : GKEK.Pos d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      -∫ q, inner ℝ (j q) (gradient f q) ∂volume =
        (∫ x, f x ∂(Measure.map GKEK.Phase.q μA)) -
          ∫ x, f x ∂(Measure.map GKEK.Phase.q μB) := by
  classical
  dsimp only
  intro f hf hfc
  let h : GKEK.Phase d → ℝ :=
    GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
  let j : GKEK.Pos d → GKEK.Pos d := (cuspCurrentData U ε h).current
  have hdim : 1 ≤ d := by
    by_contra hdim'
    have hd0 : d = 0 := by omega
    subst d
    exact hstand.ne (Subsingleton.elim _ _)
  obtain ⟨c, hc, C, hconf⟩ := hstand.coercive
  have hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U := by
    refine ⟨c, max C 0, hc, le_max_right _ _, ?_⟩
    intro q
    have hC : C ≤ max C 0 := le_max_left _ _
    exact (sub_le_sub_left hC (c * ‖q‖ ^ 2)).trans (hconf q)
  have hhalf := GKEK.Internal.Cusp.cuspCurrentHalfGaussian U qa qb hstand
    lam γ ε hlevel A B hA hB hAB hγ hε
  have hhalf' : Continuous h ∧
      (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧
      (∀ q, Integrable (fun p : GKEK.Pos d =>
        (h (GKEK.Phase.mk q p) * Real.exp
          (-GKEK.ham U (GKEK.Phase.mk q p) / ε)) • p) volume) ∧
      Continuous j ∧ Integrable j volume ∧
      ∀ q, ‖j q‖ ≤ (cuspCurrentData U ε h).prefactor * Real.exp (-U q / ε) := by
    simpa [h, j] using hhalf
  rcases hhalf' with ⟨hhcont, hh01, hslice, hjcont, hjInt, hjbound⟩
  have hqcont : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).1)
    exact continuous_fst.comp
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hpcont : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).2)
    exact continuous_snd.comp
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hρcont : Continuous (GKEK.gibbsDensity U ε) := by
    exact Real.continuous_exp.comp
      ((cuspProjectHamiltonianContinuous U hstand.lip).neg.div_const ε)
  have hphasef : Continuous (fun x : GKEK.Phase d => f x.q) :=
    hf.continuous.comp hqcont
  let χ₀ : ℝ → ℝ := fun s => 1 - Real.smoothTransition (s - 1)
  rcases cuspProjectCutoffProfile with
    ⟨hχsmooth, hχmono, hχrange, hχone, hχzero⟩
  rcases cuspProjectMollifier (d := d) with
    ⟨ϑ, hϑsmooth, hϑcompact, hϑnonneg, hϑsymm, hϑmass⟩
  have happ := GKEK.Internal.Cauchy.kineticCutoffApproximation hdim U γ ε
    hγ hε hstand.lip hstand.nonneg hConf χ₀ hχsmooth hχmono hχrange hχone hχzero
    ϑ hϑsmooth hϑcompact hϑnonneg hϑsymm hϑmass 1 (by norm_num)
  dsimp only at happ
  rcases happ with ⟨_, _, _, _, _, _, _, _, _, _, _, hprofile⟩
  let radius : ℕ → ℝ := fun n => (n : ℝ) + 1
  let χseq : ℕ → GKEK.Phase d → ℝ := fun n x =>
    GKEK.hamiltonianCutoff χ₀ U (radius n) x
  let Fseq : ℕ → GKEK.Phase d → ℝ := fun n x =>
    GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε (radius n) x
  have hradiusTop : Tendsto radius atTop atTop := by
    simpa [radius] using tendsto_atTop_add_const_right atTop 1
      tendsto_natCast_atTop_atTop
  have hradius (n : ℕ) : 1 ≤ radius n := by
    dsimp [radius]
    have hn : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
    linarith
  have hχseqBound (n : ℕ) (x : GKEK.Phase d) : |χseq n x| ≤ 1 := by
    have hham0 : 0 ≤ GKEK.ham U x := by
      rw [GKEK.ham]
      exact add_nonneg (hstand.nonneg x.q) (by positivity)
    have hRpos : 0 < radius n := lt_of_lt_of_le zero_lt_one (hradius n)
    have harg : 0 ≤ GKEK.ham U x / radius n := div_nonneg hham0 hRpos.le
    have hnonneg : 0 ≤ χseq n x := by
      simpa [χseq, χ₀, GKEK.hamiltonianCutoff] using (hχrange _ harg).1
    have hupp : χseq n x ≤ 1 := by
      simpa [χseq, χ₀, GKEK.hamiltonianCutoff] using (hχrange _ harg).2
    exact abs_le.mpr ⟨by linarith, hupp⟩
  have hχseqCont (n : ℕ) : Continuous (χseq n) := by
    have hham := cuspProjectHamiltonianContinuous U hstand.lip
    exact hχsmooth.continuous.comp (hham.div_const (radius n))
  have hχseqMeas (n : ℕ) : AEStronglyMeasurable (χseq n) volume :=
    (hχseqCont n).aestronglyMeasurable
  have hχseqLimit (x : GKEK.Phase d) :
      Tendsto (fun n => χseq n x) atTop (𝓝 1) := by
    simpa [χseq, radius, Function.comp_def] using (hprofile.2 x).comp hradiusTop
  have hρint : Integrable (GKEK.gibbsDensity U ε) volume :=
    cuspProjectGibbsDensityIntegrable U ε hε hstand.lip hstand.nonneg hConf
  have hpmom : Integrable (fun x : GKEK.Phase d =>
      ‖x.p‖ * GKEK.gibbsDensity U ε x) volume :=
    cuspProjectMomentumWeightedGibbsIntegrable U ε hε hstand.lip hstand.nonneg hConf
  obtain ⟨Cf, hCf, hfBound⟩ := cuspProjectCompactContinuousBound
    hf.continuous hfc
  have hgradCont : Continuous (gradient f) := hf.continuous_gradient (by norm_num)
  have hgradCompact : HasCompactSupport (gradient f) := hfc.gradient
  obtain ⟨Cg, hCg, hgradBound⟩ := cuspProjectCompactContinuousBound
    (continuous_norm.comp hgradCont) hgradCompact.norm
  let a : GKEK.Phase d → ℝ := fun x =>
    h x * GKEK.gibbsDensity U ε x * inner ℝ x.p (gradient f x.q)
  have haInt : Integrable a volume := by
    have hasm : AEStronglyMeasurable a volume := by
      dsimp [a]
      exact (hhcont.measurable.aestronglyMeasurable.mul
        hρint.aestronglyMeasurable).mul
          (hpcont.inner (hgradCont.comp hqcont)).aestronglyMeasurable
    refine hpmom.const_mul Cg |>.mono' hasm ?_
    filter_upwards [] with x
    change |h x * GKEK.gibbsDensity U ε x *
      inner ℝ x.p (gradient f x.q)| ≤ Cg *
        (‖x.p‖ * GKEK.gibbsDensity U ε x)
    rw [abs_mul, abs_mul]
    have hcoeff : |h x| ≤ 1 := abs_le.mpr ⟨by linarith [(hh01 x).1], (hh01 x).2⟩
    have hdot : |inner ℝ x.p (gradient f x.q)| ≤ ‖x.p‖ * Cg := by
      have hgrad : ‖gradient f x.q‖ ≤ Cg := by
        simpa [abs_of_nonneg (norm_nonneg _)] using hgradBound x.q
      calc
        |inner ℝ x.p (gradient f x.q)| ≤ ‖x.p‖ * ‖gradient f x.q‖ :=
          abs_real_inner_le_norm _ _
        _ ≤ ‖x.p‖ * Cg := mul_le_mul_of_nonneg_left hgrad (norm_nonneg _)
    have hρ : 0 ≤ GKEK.gibbsDensity U ε x := Real.exp_nonneg _
    rw [abs_of_nonneg hρ]
    calc
      |h x| * GKEK.gibbsDensity U ε x *
          |inner ℝ x.p (gradient f x.q)| ≤ 1 *
            GKEK.gibbsDensity U ε x * (‖x.p‖ * Cg) := by
              gcongr
      _ = Cg * (‖x.p‖ * GKEK.gibbsDensity U ε x) := by ring
  have hphasefIntA : Integrable (fun x : GKEK.Phase d => f x.q) μA := by
    letI instCuspProjectDivergenceMuA : IsFiniteMeasure μA := hμAfin
    apply Integrable.of_bound hphasef.measurable.aestronglyMeasurable Cf
    filter_upwards [] with x
    simpa [Real.norm_eq_abs] using hfBound x.q
  have hphasefIntB : Integrable (fun x : GKEK.Phase d => f x.q) μB := by
    letI instCuspProjectDivergenceMuB : IsFiniteMeasure μB := hμBfin
    apply Integrable.of_bound hphasef.measurable.aestronglyMeasurable Cf
    filter_upwards [] with x
    simpa [Real.norm_eq_abs] using hfBound x.q
  have htransportLimit : Tendsto
      (fun n => ∫ x, a x * χseq n x ∂volume) atTop (𝓝 (∫ x, a x ∂volume)) := by
    simpa using cuspProjectDominatedIntegralLimit a (fun _ : GKEK.Phase d => 1)
      haInt χseq hχseqMeas hχseqBound hχseqLimit
  have hsourceALimit : Tendsto
      (fun n => ∫ x, f x.q * χseq n x ∂μA) atTop
        (𝓝 (∫ x, f x.q ∂μA)) := by
    simpa using cuspProjectDominatedIntegralLimit (fun x : GKEK.Phase d => f x.q)
      (fun _ => 1) hphasefIntA χseq (fun n =>
        (hχseqCont n).aestronglyMeasurable) hχseqBound hχseqLimit
  have hsourceBLimit : Tendsto
      (fun n => ∫ x, f x.q * χseq n x ∂μB) atTop
        (𝓝 (∫ x, f x.q ∂μB)) := by
    simpa using cuspProjectDominatedIntegralLimit (fun x : GKEK.Phase d => f x.q)
      (fun _ => 1) hphasefIntB χseq (fun n =>
        (hχseqCont n).aestronglyMeasurable) hχseqBound hχseqLimit
  have ⟨Ccut, hCcut, hcutBounds⟩ :=
    GKEK.Internal.Cauchy.kineticCutoffBounds hdim γ ε hγ hε χ₀
      hχsmooth hχmono hχrange hχone hχzero
  have hFbound (n : ℕ) (x : GKEK.Phase d) : |Fseq n x| ≤ Ccut := by
    have hpoint := (hcutBounds U hstand.lip hstand.nonneg hConf
      (radius n) (hradius n)).2.1 x
    have hInd : {x : GKEK.Phase d |
        radius n ≤ GKEK.ham U x ∧ GKEK.ham U x ≤ 2 * radius n}.indicator
        (fun _ => (1 : ℝ)) x ≤ (1 : ℝ) := by
      by_cases hx : radius n ≤ GKEK.ham U x ∧ GKEK.ham U x ≤ 2 * radius n
      · simp [Set.indicator, hx]
      · simp [Set.indicator, hx]
    have hmul := mul_le_mul_of_nonneg_left hInd hCcut
    simpa [Fseq, Set.indicator] using hpoint.trans hmul
  have hFcont (n : ℕ) : Continuous (Fseq n) := by
    exact cuspProjectCutoffValueContinuous U γ ε (radius n) χ₀ hstand.lip hχsmooth
  let w : GKEK.Phase d → ℝ := fun x =>
    h x * f x.q * GKEK.gibbsDensity U ε x
  have hwmeas : AEStronglyMeasurable w volume := by
    dsimp [w]
    exact (hhcont.measurable.aestronglyMeasurable.mul
      (hf.continuous.comp hqcont).aestronglyMeasurable).mul
        hρint.aestronglyMeasurable
  have htailLimit : Tendsto
      (fun n => ∫ x, |Fseq n x| ∂GKEK.gibbs U ε) atTop (𝓝 0) := by
    simpa [Fseq, radius, Function.comp_def] using
      (hcutBounds U hstand.lip hstand.nonneg hConf 1 (by norm_num)).2.2.2.comp
      hradiusTop
  have hcorrectionLimit : Tendsto
      (fun n => ∫ x, w x * Fseq n x ∂volume) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro δ hδ
    have hscaled : Tendsto (fun n => Cf * (∫ x, |Fseq n x| ∂GKEK.gibbs U ε))
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul htailLimit
    filter_upwards [hscaled.eventually (Iio_mem_nhds hδ)] with n hn
    have hρFInt : Integrable (fun x => GKEK.gibbsDensity U ε x * |Fseq n x|) volume := by
      have hmajor := hρint.const_mul Ccut
      refine hmajor.mono' (hρint.aestronglyMeasurable.mul
        ((hFcont n).abs.aestronglyMeasurable)) ?_
      filter_upwards [] with x
      have hρ : 0 ≤ GKEK.gibbsDensity U ε x := Real.exp_nonneg _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hρ,
        abs_of_nonneg (abs_nonneg _)]
      calc
        GKEK.gibbsDensity U ε x * |Fseq n x| ≤
            GKEK.gibbsDensity U ε x * Ccut :=
          mul_le_mul_of_nonneg_left (hFbound n x) hρ
        _ = Ccut * GKEK.gibbsDensity U ε x := by ring
    have hWFInt : Integrable (fun x => w x * Fseq n x) volume := by
      have hmajor := hρint.const_mul (Cf * Ccut)
      refine hmajor.mono' (hwmeas.mul (hFcont n).aestronglyMeasurable) ?_
      filter_upwards [] with x
      have hcoeff : |h x * f x.q| ≤ Cf := by
        rw [abs_mul]
        calc
          |h x| * |f x.q| ≤ 1 * Cf :=
            mul_le_mul (abs_le.mpr ⟨by linarith [(hh01 x).1], (hh01 x).2⟩)
              (hfBound x.q) (abs_nonneg _) (by norm_num)
          _ = Cf := by ring
      have hρ : 0 ≤ GKEK.gibbsDensity U ε x := Real.exp_nonneg _
      have hF := hFbound n x
      change |h x * f x.q * GKEK.gibbsDensity U ε x * Fseq n x| ≤
        Cf * Ccut * GKEK.gibbsDensity U ε x
      rw [abs_mul, abs_mul, abs_of_nonneg hρ]
      calc
        |h x * f x.q| * GKEK.gibbsDensity U ε x * |Fseq n x| ≤
            Cf * GKEK.gibbsDensity U ε x * |Fseq n x| := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hcoeff hρ) (abs_nonneg _)
        _ ≤ Cf * GKEK.gibbsDensity U ε x * Ccut := by
          exact mul_le_mul_of_nonneg_left (hFbound n x)
            (mul_nonneg hCf hρ)
        _ = Cf * Ccut * GKEK.gibbsDensity U ε x := by ring
    have hbound : |∫ x, w x * Fseq n x ∂volume| ≤
        Cf * (∫ x, |Fseq n x| ∂GKEK.gibbs U ε) := by
      calc
        _ ≤ ∫ x, |w x * Fseq n x| ∂volume := abs_integral_le_integral_abs
        _ ≤ ∫ x, Cf * (GKEK.gibbsDensity U ε x * |Fseq n x|) ∂volume := by
          exact integral_mono hWFInt.abs (hρFInt.const_mul Cf) (fun x => by
            change |w x * Fseq n x| ≤
              Cf * (GKEK.gibbsDensity U ε x * |Fseq n x|)
            have hcoeff : |h x * f x.q| ≤ Cf := by
              rw [abs_mul]
              calc
                |h x| * |f x.q| ≤ 1 * Cf :=
                  mul_le_mul (abs_le.mpr ⟨by linarith [(hh01 x).1], (hh01 x).2⟩)
                    (hfBound x.q) (abs_nonneg _) (by norm_num)
                _ = Cf := by ring
            have hρ : 0 ≤ GKEK.gibbsDensity U ε x := Real.exp_nonneg _
            rw [abs_mul, abs_mul, abs_of_nonneg hρ]
            calc
              |h x * f x.q| * GKEK.gibbsDensity U ε x * |Fseq n x| ≤
                  Cf * GKEK.gibbsDensity U ε x * |Fseq n x| :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hcoeff hρ) (abs_nonneg _)
              _ = _ := by ring)
        _ = Cf * ∫ x, GKEK.gibbsDensity U ε x * |Fseq n x| ∂volume := by
          rw [integral_const_mul]
        _ = Cf * (∫ x, |Fseq n x| ∂GKEK.gibbs U ε) := by
          rw [← cuspProjectGibbsIntegral_eq_density U ε hstand.lip]
    have habs : |∫ x, w x * Fseq n x ∂volume| < δ :=
      lt_of_le_of_lt hbound hn
    have hdist : dist (∫ x, w x * Fseq n x ∂volume) 0 < δ := by
      rw [Real.dist_eq]
      simpa only [sub_zero] using habs
    exact hdist
  have hEqn (n : ℕ) :
      (∫ x, a x * χseq n x ∂volume) - ∫ x, w x * Fseq n x ∂volume =
        (∫ x, f x.q * χseq n x ∂μA) - ∫ x, f x.q * χseq n x ∂μB := by
    have h := cuspProjectFixedCutoffIdentity hdim U γ ε hγ hε hstand.lip
      hstand.nonneg hConf A B μA μB hμAfin hμBfin hforward f hf hfc
      (radius n) (hradius n)
    simpa [a, w, h, χ₀, χseq, Fseq, radius] using h
  have hleftLimit : Tendsto
      (fun n => (∫ x, a x * χseq n x ∂volume) -
        ∫ x, w x * Fseq n x ∂volume) atTop
        (𝓝 (∫ x, a x ∂volume)) := by
    simpa using htransportLimit.sub hcorrectionLimit
  have hrightLimit : Tendsto
      (fun n => (∫ x, f x.q * χseq n x ∂μA) -
        ∫ x, f x.q * χseq n x ∂μB) atTop
        (𝓝 ((∫ x, f x.q ∂μA) - ∫ x, f x.q ∂μB)) :=
    hsourceALimit.sub hsourceBLimit
  have hlimEq : (∫ x, a x ∂volume) =
      (∫ x, f x.q ∂μA) - ∫ x, f x.q ∂μB :=
    tendsto_nhds_unique (hleftLimit.congr' (Filter.Eventually.of_forall hEqn))
      hrightLimit
  have hcurrentIdentity :
      ∫ x, a x ∂volume = -∫ q, inner ℝ (j q) (gradient f q) ∂volume := by
    let toPhase : GKEK.Pos d × GKEK.Pos d → GKEK.Phase d :=
      fun z => GKEK.Phase.mk z.1 z.2
    have hmp : MeasurePreserving toPhase (volume.prod volume)
        (volume : Measure (GKEK.Phase d)) := by
      change MeasurePreserving (WithLp.toLp 2)
        (volume : Measure (GKEK.Pos d × GKEK.Pos d)) volume
      simpa only [← Measure.volume_eq_prod] using
        (WithLp.volume_preserving_toLp (GKEK.Pos d) (GKEK.Pos d))
    have hemb : MeasurableEmbedding toPhase := by
      change MeasurableEmbedding (WithLp.toLp 2)
      exact (MeasurableEquiv.toLp 2
        (GKEK.Pos d × GKEK.Pos d)).measurableEmbedding
    have hprodInt : Integrable (fun z : GKEK.Pos d × GKEK.Pos d =>
        h (GKEK.Phase.mk z.1 z.2) *
          GKEK.gibbsDensity U ε (GKEK.Phase.mk z.1 z.2) *
          inner ℝ z.2 (gradient f z.1)) (volume.prod volume) := by
      have heq : (fun z : GKEK.Pos d × GKEK.Pos d =>
          h (GKEK.Phase.mk z.1 z.2) *
            GKEK.gibbsDensity U ε (GKEK.Phase.mk z.1 z.2) *
            inner ℝ z.2 (gradient f z.1)) = a ∘ toPhase := by
        funext z
        simp [a, toPhase, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
      rw [heq]
      exact (hmp.integrable_comp_emb hemb).mpr haInt
    have hphaseProd :
        ∫ x, a x ∂volume = ∫ z : GKEK.Pos d × GKEK.Pos d,
          h (GKEK.Phase.mk z.1 z.2) *
            GKEK.gibbsDensity U ε (GKEK.Phase.mk z.1 z.2) *
            inner ℝ z.2 (gradient f z.1) ∂(volume.prod volume) := by
      symm
      have hprodEq : (fun z : GKEK.Pos d × GKEK.Pos d => a (toPhase z)) =
          fun z => h (GKEK.Phase.mk z.1 z.2) *
            GKEK.gibbsDensity U ε (GKEK.Phase.mk z.1 z.2) *
            inner ℝ z.2 (gradient f z.1) := by
        funext z
        simp [a, toPhase, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
      rw [← hprodEq]
      exact hmp.integral_comp hemb a
    have hprodFubini := integral_prod
      (fun z : GKEK.Pos d × GKEK.Pos d =>
        h (GKEK.Phase.mk z.1 z.2) *
          GKEK.gibbsDensity U ε (GKEK.Phase.mk z.1 z.2) *
          inner ℝ z.2 (gradient f z.1)) hprodInt
    have hsliceEq (q : GKEK.Pos d) :
        ∫ p : GKEK.Pos d,
          h (GKEK.Phase.mk q p) *
            GKEK.gibbsDensity U ε (GKEK.Phase.mk q p) *
            inner ℝ p (gradient f q) ∂volume =
          -inner ℝ (j q) (gradient f q) := by
      let v : GKEK.Pos d := ∫ p : GKEK.Pos d,
        (h (GKEK.Phase.mk q p) *
          GKEK.gibbsDensity U ε (GKEK.Phase.mk q p)) • p ∂volume
      have hcomm := ContinuousLinearMap.integral_comp_comm
        (innerSL ℝ (gradient f q)) (hslice q)
      have hinner : ∫ p : GKEK.Pos d,
          h (GKEK.Phase.mk q p) *
            GKEK.gibbsDensity U ε (GKEK.Phase.mk q p) *
            inner ℝ p (gradient f q) ∂volume = inner ℝ v (gradient f q) := by
        simpa [v, GKEK.gibbsDensity, innerSL_apply_apply, inner_smul_right,
          real_inner_comm, mul_comm, mul_left_comm, mul_assoc] using hcomm
      have hj : j q = -v := by
        rfl
      rw [hj, inner_neg_left, hinner]
      ring
    calc
      _ = ∫ z : GKEK.Pos d × GKEK.Pos d,
          h (GKEK.Phase.mk z.1 z.2) *
            GKEK.gibbsDensity U ε (GKEK.Phase.mk z.1 z.2) *
            inner ℝ z.2 (gradient f z.1) ∂(volume.prod volume) := hphaseProd
      _ = ∫ q : GKEK.Pos d, ∫ p : GKEK.Pos d,
          h (GKEK.Phase.mk q p) *
            GKEK.gibbsDensity U ε (GKEK.Phase.mk q p) *
            inner ℝ p (gradient f q) ∂volume ∂volume := by
        simpa only [Measure.volume_eq_prod] using hprodFubini
      _ = -∫ q, inner ℝ (j q) (gradient f q) ∂volume := by
        rw [integral_congr_ae (Filter.Eventually.of_forall hsliceEq), integral_neg]
  have hqmeas : Measurable GKEK.Phase.q := hqcont.measurable
  have hmapA : (∫ q, f q ∂Measure.map GKEK.Phase.q μA) =
      ∫ x, f x.q ∂μA := by
    exact MeasureTheory.integral_map hqmeas.aemeasurable
      hf.continuous.measurable.aestronglyMeasurable
  have hmapB : (∫ q, f q ∂Measure.map GKEK.Phase.q μB) =
      ∫ x, f x.q ∂μB := by
    exact MeasureTheory.integral_map hqmeas.aemeasurable
      hf.continuous.measurable.aestronglyMeasurable
  have hfinal : -∫ q, inner ℝ (j q) (gradient f q) ∂volume =
      (∫ x, f x.q ∂μA) - ∫ x, f x.q ∂μB := by
    rw [← hcurrentIdentity]
    exact hlimEq
  change -∫ q, inner ℝ (j q) (gradient f q) ∂volume =
    (∫ x, f x ∂Measure.map GKEK.Phase.q μA) -
      ∫ x, f x ∂Measure.map GKEK.Phase.q μB
  rw [hmapA, hmapB]
  exact hfinal

end GKEK.Internal.Cusp

end
