/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCutoffApproximation
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyCutoff

/-!
# Admissible tests for nonsmooth kinetic cutoffs
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Convolution

set_option linter.style.haveILetI false

namespace GKEK.Internal.Cauchy

private theorem kineticUniformIntegralLimit {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (a : α → ℝ) (ha : Integrable a μ)
    (f : ℕ → α → ℝ) (g : α → ℝ)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hUniform : UniformlyConverges f g)
    (C : ℝ)
    (hgBound : ∀ᵐ x ∂μ, |g x| ≤ C) :
    Tendsto (fun n => ∫ x, a x * f n x ∂μ) atTop
      (𝓝 (∫ x, a x * g x ∂μ)) := by
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ᵐ x ∂μ,
      ‖a x * f n x‖ ≤ (C + 1) * |a x| := by
    filter_upwards [hUniform 1 (by norm_num)] with n hn
    filter_upwards [hgBound] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    have hfx : |f n x| ≤ C + 1 := by
      have hdiff := hn x
      have htri : |f n x| ≤ |f n x - g x| + |g x| := by
        calc
          |f n x| = |(f n x - g x) + g x| := by congr 1; ring
          _ ≤ |f n x - g x| + |g x| := abs_add_le _ _
      linarith
    calc
      |a x| * |f n x| ≤ |a x| * (C + 1) := mul_le_mul_of_nonneg_left hfx (abs_nonneg _)
      _ = (C + 1) * |a x| := by ring
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => a x * f n x) atTop (𝓝 (a x * g x)) :=
    Filter.Eventually.of_forall fun x => by
      have hfx : Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
        apply Metric.tendsto_nhds.2
        intro δ hδ
        filter_upwards [hUniform δ hδ] with n hn
        simpa [Real.dist_eq] using hn x
      exact (tendsto_const_nhds.mul hfx)
  exact tendsto_integral_filter_of_dominated_convergence
    (bound := fun x => (C + 1) * |a x|)
    (Filter.Eventually.of_forall fun n => (ha.aestronglyMeasurable.mul (hf n)))
    hbound
    ((ha.norm).const_mul (C + 1))
    hlim

private theorem kineticL2Holder {α : Type*} [MeasurableSpace α]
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

private theorem kineticL2PairingLimit {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (a : α → ℝ) (ha : Integrable a μ)
    (f : ℕ → α → ℝ) (g : α → ℝ)
    (hf : ∀ j, AEStronglyMeasurable (f j) μ) (hg : AEStronglyMeasurable g μ)
    (C : ℝ) (hC : 0 ≤ C)
    (hfBound : ∀ᶠ j : ℕ in atTop, ∀ᵐ x ∂μ, |f j x| ≤ C)
    (hgBound : ∀ᵐ x ∂μ, |g x| ≤ C)
    (hL2 : ∀ η : ℝ≥0∞, 0 < η → ∃ N : ℕ, ∀ j ≥ N,
      eLpNorm (fun x => f j x - g x) 2 μ < η) :
    Tendsto (fun j => ∫ x, a x * f j x ∂μ) atTop
      (𝓝 (∫ x, a x * g x ∂μ)) := by
  classical
  let a₀ : α → ℝ := ha.aestronglyMeasurable.mk a
  have haeq : a =ᵐ[μ] a₀ := ha.aestronglyMeasurable.ae_eq_mk
  have ha₀ : Integrable a₀ μ := ha.congr haeq
  have hameas : Measurable a₀ := ha.aestronglyMeasurable.measurable_mk
  let b : ℕ → SimpleFunc α ℝ := fun n =>
    SimpleFunc.approxOn a₀ hameas (Set.range a₀ ∪ {0}) 0 (by simp) n
  let E : ℕ → ℝ := fun n => ∫ x, |b n x - a₀ x| ∂μ
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa [E, b, Real.norm_eq_abs] using
      (tendsto_integral_norm_approxOn_sub hameas ha₀)
  have hfMem : ∀ᶠ j : ℕ in atTop, MemLp (f j) (2 : ℝ≥0∞) μ := by
    filter_upwards [hfBound] with j hj
    have hbound : ∀ᵐ x ∂μ, ‖f j x‖ ≤ C + 1 := by
      filter_upwards [hj] with x hx
      rw [Real.norm_eq_abs]
      exact hx.trans (by linarith)
    exact MemLp.of_bound (hf j) (C + 1) hbound
  have hgMem : MemLp g (2 : ℝ≥0∞) μ := by
    have hbound : ∀ᵐ x ∂μ, ‖g x‖ ≤ C + 1 := by
      filter_upwards [hgBound] with x hx
      rw [Real.norm_eq_abs]
      exact hx.trans (by linarith)
    exact MemLp.of_bound hg (C + 1) hbound
  have hErrNorm : Tendsto (fun j => eLpNorm (fun x => f j x - g x)
      (2 : ℝ≥0∞) μ) atTop (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · intro a' ha'
      filter_upwards with j
      exact lt_of_lt_of_le ha' bot_le
    · intro η hη
      obtain ⟨N, hN⟩ := hL2 η hη
      filter_upwards [eventually_atTop.2 ⟨N, hN⟩] with j hj
      exact hj
  let aPair : ℕ → ℝ := fun j => ∫ x, a x * f j x ∂μ
  let aLimit : ℝ := ∫ x, a x * g x ∂μ
  have hPairA (j : ℕ) : aPair j = ∫ x, a₀ x * f j x ∂μ := by
    apply integral_congr_ae
    filter_upwards [haeq] with x hx
    rw [hx]
  have hPairLimit : aLimit = ∫ x, a₀ x * g x ∂μ := by
    apply integral_congr_ae
    filter_upwards [haeq] with x hx
    rw [hx]
  have hbMem (n : ℕ) : MemLp (b n) (2 : ℝ≥0∞) μ := by
    have hfinite : (abs '' Set.range (b n)).Finite :=
      (b n).finite_range.image abs
    have hupper : BddAbove (abs '' Set.range (b n)) := hfinite.bddAbove
    obtain ⟨M, hM⟩ := hupper
    have hbound : ∀ x, ‖b n x‖ ≤ max M 0 := by
      intro x
      rw [Real.norm_eq_abs]
      exact (hM (Set.mem_image_of_mem abs (Set.mem_range_self x))).trans
        (le_max_left M 0)
    exact MemLp.of_bound (b n).aestronglyMeasurable (max M 0)
      (Filter.Eventually.of_forall hbound)
  have hbInt (n : ℕ) : Integrable (b n) μ :=
    memLp_one_iff_integrable.mp ((hbMem n).mono_exponent (by norm_num))
  have hErrReal : Tendsto (fun j =>
      (eLpNorm (fun x => f j x - g x) (2 : ℝ≥0∞) μ).toReal)
      atTop (𝓝 0) := by
    change Tendsto (ENNReal.toReal ∘ fun j =>
      eLpNorm (fun x => f j x - g x) 2 μ) atTop (𝓝 (ENNReal.toReal 0))
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hErrNorm
  have hFixedPair (n : ℕ) : Tendsto
      (fun j => ∫ x, b n x * f j x ∂μ) atTop
      (𝓝 (∫ x, b n x * g x ∂μ)) := by
    let bNorm : ℝ := (eLpNorm (b n) (2 : ℝ≥0∞) μ).toReal
    have hProd : Tendsto (fun j => bNorm *
        (eLpNorm (fun x => f j x - g x) (2 : ℝ≥0∞) μ).toReal)
        atTop (𝓝 0) := by
      simpa [bNorm] using (tendsto_const_nhds.mul hErrReal)
    have hdist : ∀ᶠ j : ℕ in atTop,
        dist (∫ x, b n x * f j x ∂μ) (∫ x, b n x * g x ∂μ) ≤
          bNorm * (eLpNorm (fun x => f j x - g x) (2 : ℝ≥0∞) μ).toReal := by
      filter_upwards [hfMem] with j hj
      have hDiff : MemLp (fun x => f j x - g x) (2 : ℝ≥0∞) μ := hj.sub hgMem
      have hbf : Integrable (fun x => b n x * f j x) μ := by
        exact memLp_one_iff_integrable.mp
          (MemLp.mul (hpqr := ENNReal.HolderConjugate.instTwoTwo) (hbMem n) hj)
      have hbg : Integrable (fun x => b n x * g x) μ := by
        exact memLp_one_iff_integrable.mp
          (MemLp.mul (hpqr := ENNReal.HolderConjugate.instTwoTwo) (hbMem n) hgMem)
      have hdiffInt : Integrable (fun x => (f j x - g x) * b n x) μ := by
        exact memLp_one_iff_integrable.mp
          (MemLp.mul (hpqr := ENNReal.HolderConjugate.instTwoTwo) hDiff (hbMem n))
      have hsub : (∫ x, b n x * f j x ∂μ) - ∫ x, b n x * g x ∂μ =
          ∫ x, (f j x - g x) * b n x ∂μ := by
        calc
          _ = ∫ x, (b n x * f j x - b n x * g x) ∂μ :=
            (integral_sub hbf hbg).symm
          _ = ∫ x, (f j x - g x) * b n x ∂μ := by
            congr 1
            funext x
            ring
      rw [Real.dist_eq, hsub]
      calc
        ‖∫ x, (f j x - g x) * b n x ∂μ‖ ≤
            ∫ x, ‖(f j x - g x) * b n x‖ ∂μ := norm_integral_le_integral_norm _
        _ = ∫ x, ‖f j x - g x‖ * ‖b n x‖ ∂μ := by
            congr 1
            funext x
            rw [norm_mul]
        _ ≤ _ := by
            simpa [bNorm, mul_comm] using kineticL2Holder hDiff (hbMem n)
    apply Metric.tendsto_nhds.2
    intro δ hδ
    filter_upwards [hProd.eventually (Iio_mem_nhds hδ), hdist] with j hj hjdist
    exact hjdist.trans_lt (by simpa using hj)
  have hReplace (n : ℕ) (u : α → ℝ) (hu : AEStronglyMeasurable u μ)
      (huBound : ∀ᵐ x ∂μ, |u x| ≤ C) :
      dist (∫ x, a₀ x * u x ∂μ) (∫ x, b n x * u x ∂μ) ≤
        (C + 1) * E n := by
    have huBound' : ∀ᵐ x ∂μ, ‖u x‖ ≤ C + 1 := by
      filter_upwards [huBound] with x hx
      rw [Real.norm_eq_abs]
      exact hx.trans (by linarith)
    have haU : Integrable (fun x => a₀ x * u x) μ := ha₀.mul_bdd hu huBound'
    have hbU : Integrable (fun x => b n x * u x) μ := (hbInt n).mul_bdd hu huBound'
    have hd : Integrable (fun x => a₀ x - b n x) μ := ha₀.sub (hbInt n)
    have hdu : Integrable (fun x => (a₀ x - b n x) * u x) μ := hd.mul_bdd hu huBound'
    have hsub : (∫ x, a₀ x * u x ∂μ) - ∫ x, b n x * u x ∂μ =
        ∫ x, (a₀ x - b n x) * u x ∂μ := by
      calc
        _ = ∫ x, (a₀ x * u x - b n x * u x) ∂μ := (integral_sub haU hbU).symm
        _ = ∫ x, (a₀ x - b n x) * u x ∂μ := by
          congr 1
          funext x
          ring
    have hupperInt : Integrable (fun x => (C + 1) * |a₀ x - b n x|) μ := by
      simpa [mul_comm] using hd.norm.const_mul (C + 1)
    have hleftInt : Integrable (fun x => |a₀ x - b n x| * |u x|) μ := by
      apply hdu.norm.congr
      filter_upwards with x
      simp only [norm_mul, Real.norm_eq_abs]
    have hnorm : ‖∫ x, (a₀ x - b n x) * u x ∂μ‖ ≤
        (C + 1) * E n := by
      calc
        _ ≤ ∫ x, ‖(a₀ x - b n x) * u x‖ ∂μ := norm_integral_le_integral_norm _
        _ = ∫ x, |a₀ x - b n x| * |u x| ∂μ := by
          congr 1
          funext x
          simp only [norm_mul, Real.norm_eq_abs]
        _ ≤ ∫ x, (C + 1) * |a₀ x - b n x| ∂μ :=
          integral_mono_ae hleftInt hupperInt <| by
            filter_upwards [huBound] with x hx
            calc
              |a₀ x - b n x| * |u x| ≤ |a₀ x - b n x| * (C + 1) :=
                mul_le_mul_of_nonneg_left (hx.trans (by linarith)) (abs_nonneg _)
              _ = (C + 1) * |a₀ x - b n x| := by ring
        _ = (C + 1) * E n := by
          rw [integral_const_mul]
          congr 1
          apply integral_congr_ae
          filter_upwards with x
          rw [abs_sub_comm]
    rw [Real.dist_eq, hsub]
    exact hnorm
  have hPair : Tendsto aPair atTop (𝓝 aLimit) := by
    apply Metric.tendsto_nhds.2
    intro δ hδ
    let H : ℝ := C + 1
    have hH : 0 < H := by dsimp [H]; linarith
    let η : ℝ := δ / (3 * H)
    have hη : 0 < η := by dsimp [η]; positivity
    have hηH : H * η = δ / 3 := by
      dsimp [η]
      field_simp
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
      (hE.eventually (Iio_mem_nhds hη))
    let n : ℕ := N₀
    have hEn : E n < η := hN₀ n le_rfl
    have hBoundEvent := hfBound
    have hMiddle := hFixedPair n
    have hMiddleConst : Tendsto (fun _ : ℕ => ∫ x, b n x * g x ∂μ) atTop
        (𝓝 (∫ x, b n x * g x ∂μ)) := tendsto_const_nhds
    have hMiddleDist : Tendsto (fun j => dist
        (∫ x, b n x * f j x ∂μ) (∫ x, b n x * g x ∂μ)) atTop (𝓝 0) := by
      simpa using (hMiddle.dist hMiddleConst)
    filter_upwards [hBoundEvent,
      hMiddleDist.eventually (Iio_mem_nhds (div_pos hδ (by norm_num : (0 : ℝ) < 3)))]
      with j hjBound hjMiddle
    have hleft := hReplace n (f j) (hf j) (hjBound)
    have hright := hReplace n g hg hgBound
    have hleft' : dist (∫ x, a₀ x * f j x ∂μ) (∫ x, b n x * f j x ∂μ) < δ / 3 := by
      calc
        _ ≤ H * E n := by simpa [H] using hleft
        _ < H * η := (mul_lt_mul_of_pos_left hEn hH)
        _ = δ / 3 := hηH
    have hright' : dist (∫ x, b n x * g x ∂μ) (∫ x, a₀ x * g x ∂μ) < δ / 3 := by
      rw [dist_comm]
      calc
        _ ≤ H * E n := by simpa [H] using hright
        _ < H * η := (mul_lt_mul_of_pos_left hEn hH)
        _ = δ / 3 := hηH
    have hmid' : dist (∫ x, b n x * f j x ∂μ) (∫ x, b n x * g x ∂μ) < δ / 3 :=
      by simpa using hjMiddle
    have htotal : dist (∫ x, a₀ x * f j x ∂μ) (∫ x, a₀ x * g x ∂μ) < δ := by
      calc
        _ ≤ dist (∫ x, a₀ x * f j x ∂μ) (∫ x, b n x * f j x ∂μ) +
              dist (∫ x, b n x * f j x ∂μ) (∫ x, a₀ x * g x ∂μ) := dist_triangle _ _ _
        _ ≤ dist (∫ x, a₀ x * f j x ∂μ) (∫ x, b n x * f j x ∂μ) +
              (dist (∫ x, b n x * f j x ∂μ) (∫ x, b n x * g x ∂μ) +
                dist (∫ x, b n x * g x ∂μ) (∫ x, a₀ x * g x ∂μ)) := by
              gcongr
              exact dist_triangle _ _ _
        _ < δ / 3 + (δ / 3 + δ / 3) := add_lt_add hleft' (add_lt_add hmid' hright')
        _ = δ := by ring
    simpa [aPair, aLimit, hPairA j, hPairLimit] using htotal
  exact hPair

private theorem kineticCutoffMomentumGradientFormula {d : ℕ}
    (χ₀ : ℝ → ℝ) (hχsmooth : ContDiff ℝ ∞ χ₀)
    (U : Pos d → ℝ) (R : ℝ) (hR : 0 < R) (x : Phase d) :
    GKEK.gradP (fun z => GKEK.hamiltonianCutoff χ₀ U R z.2) (0, x) =
      (deriv χ₀ (GKEK.ham U x / R) / R) • x.p := by
  change gradient (fun p : Pos d => χ₀ ((U x.q + ‖p‖ ^ 2 / 2) / R)) x.p = _
  let g : Pos d → ℝ := fun p => (U x.q + ‖p‖ ^ 2 / 2) / R
  have hg : HasGradientAt g ((R⁻¹) • x.p) x.p := by
    have h := TauCeti.hasGradientAt_mul_norm_sq_add (R⁻¹) (U x.q / R) x.p
    convert h using 1
    · ext p
      dsimp [g]
      field_simp [ne_of_gt hR]
      ring
  have hχdiff : Differentiable ℝ χ₀ := hχsmooth.differentiable (by simp)
  have hχ' : HasDerivAt χ₀ (deriv χ₀ (g x.p)) (g x.p) :=
    (hχdiff (g x.p)).hasDerivAt
  have hgrad := hχ'.comp_hasGradientAt hg |>.gradient
  have harg : g x.p = GKEK.ham U x / R := by
    simp [g, GKEK.ham, Phase.q, Phase.p]
  rw [harg] at hgrad
  simpa [g, Function.comp_def, div_eq_mul_inv, smul_smul, smul_eq_mul,
    mul_comm, mul_left_comm, mul_assoc, Phase.q, Phase.p, GKEK.ham] using hgrad

private theorem kineticHamiltonianContinuous {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U) :
    Continuous (GKEK.ham U) := by
  have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
    exact continuous_fst.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  have hpcont : Continuous (Phase.p : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).2)
    exact continuous_snd.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  change Continuous (fun x : Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
  exact (hLip.continuous.comp hqcont).add
    ((continuous_norm.comp hpcont).pow 2 |>.div_const 2)

private theorem kineticCoordinateAbsLE {d : ℕ} (v : Pos d) (i : Fin d) :
    |v i| ≤ ‖v‖ := by
  calc
    |v i| = |inner ℝ v (EuclideanSpace.single i (1 : ℝ))| := by
      rw [EuclideanSpace.inner_single_right]
      simp
    _ ≤ ‖v‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := abs_real_inner_le_norm _ _
    _ = ‖v‖ := by simp

private theorem kineticMomentumCoordinateUniform {d : ℕ}
    (F : ℕ → Phase d → Pos d) (G : Phase d → Pos d)
    (hF : UniformlyConverges (fun j x => ‖F j x - G x‖) (fun _ => 0))
    (i : Fin d) :
    UniformlyConverges (fun j x => F j x i) (fun x => G x i) := by
  intro η hη
  filter_upwards [hF η hη] with j hj
  intro x
  have hcoord := kineticCoordinateAbsLE (F j x - G x) i
  have hnorm : ‖F j x - G x‖ < η := by
    simpa [abs_of_nonneg (norm_nonneg _)] using hj x
  calc
    |F j x i - G x i| = |(F j x - G x) i| := by simp
    _ ≤ ‖F j x - G x‖ := hcoord
    _ < η := hnorm

private theorem kineticSmoothedPotentialSmooth {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U) (ϑ : Pos d → ℝ)
    (hϑsmooth : ContDiff ℝ ∞ ϑ) (hϑcompact : HasCompactSupport ϑ)
    (hϑnonneg : ∀ q, 0 ≤ ϑ q) (hϑsymm : ∀ q, ϑ (-q) = ϑ q)
    (hϑmass : ∫ q, ϑ q ∂volume = 1) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hϑsupport : tsupport ϑ ⊆ Metric.closedBall 0 ρ) (j : ℕ) :
    ContDiff ℝ ∞ (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) := by
  let η : Pos d → ℝ := fun y => ((j : ℝ) + 1) ^ d * ϑ (((j : ℝ) + 1) • y)
  let A : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hkernel := weightedTestsConvergenceKernelOfRadius ϑ ρ hρ
    ⟨hϑsmooth, hϑcompact, hϑnonneg, hϑsymm, hϑsupport, hϑmass⟩ j
  have hconv : ContDiff ℝ ∞ (η ⋆[A, volume] U) :=
    hkernel.2.1.contDiff_convolution_left A hkernel.1
      hLip.continuous.locallyIntegrable
  have hEq : (η ⋆[A, volume] U) =
      smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩ := by
    funext q
    simp [smoothedPotential, η, A, convolution_def, smul_eq_mul,
      mul_assoc, mul_comm, mul_left_comm]
  simpa only [hEq] using hconv

/-- The admissible test step in the proof of equation (ca:eq:kinetic-cutoff-bounds); pass smooth
cutoff tests to the limiting cutoff in all compactly supported pairings. -/
theorem kineticCutoffBoundsAdmissibleTest {d : ℕ} (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0
  < γ) (hε : 0 < ε) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q) (hConf :
  QuadraticallyConfined U) (χ₀ : ℝ → ℝ) (hχsmooth : ContDiff ℝ ∞ χ₀) (hχmono : Antitone χ₀)
  (hχrange : ∀ s, 0 ≤ s → 0 ≤ χ₀ s ∧ χ₀ s ≤ 1) (hχone : ∀ s, s ∈ Icc (0 : ℝ) 1 → χ₀ s = 1) (hχzero
  : ∀ s, 2 ≤ s → χ₀ s = 0) (ϑ : Pos d → ℝ) (hϑsmooth : ContDiff ℝ ∞ ϑ) (hϑcompact :
  HasCompactSupport ϑ) (hϑnonneg : ∀ q, 0 ≤ ϑ q) (hϑsymm : ∀ q, ϑ (-q) = ϑ q) (hϑmass : ∫ q, ϑ q
  ∂volume = 1) (R : ℝ) (hR : 0 < R) : ∀ K : Set (Phase d), IsCompact K → (∀ j, tsupport (fun x =>
  GKEK.hamiltonianCutoff χ₀ (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R x) ⊆ K) → tsupport
  (GKEK.hamiltonianCutoff χ₀ U R) ⊆ K → (∀ μ : Measure (Phase d), IsFiniteMeasure (μ.restrict K) →
  ∀ a : Phase d → ℝ, EssentiallyBoundedOn μ K a → Tendsto (fun j : ℕ => ∫ x in K, a x *
  GKEK.hamiltonianCutoff χ₀ (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R x ∂μ) atTop (𝓝 (∫ x
  in K, a x * GKEK.hamiltonianCutoff χ₀ U R x ∂μ))) ∧ (∀ σ : GKEK.SignedRadonMeasureOn K, Tendsto
  (fun j : ℕ => GKEK.signedRadonPairing σ (fun x => GKEK.hamiltonianCutoff χ₀ (smoothedPotential ϑ
  U ⟨j + 1, Nat.succ_pos j⟩) R x)) atTop (𝓝 (GKEK.signedRadonPairing σ (GKEK.hamiltonianCutoff χ₀
  U R))) ∧ (∀ σ : GKEK.SignedRadonMeasureOn K, ∀ i : Fin d, Tendsto (fun j : ℕ =>
  GKEK.signedRadonPairing σ (fun x => GKEK.gradP (fun z => GKEK.hamiltonianCutoff χ₀
  (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R z.2) (0, x) i)) atTop (𝓝
  (GKEK.signedRadonPairing σ (fun x => GKEK.gradP (fun z => GKEK.hamiltonianCutoff χ₀ U R z.2) (0,
  x) i))) ∧ (∀ a : Phase d → ℝ, LocallyIntegrableOn a K volume → ∀ i : Fin d, Tendsto (fun j : ℕ
  => ∫ x in K, a x * GKEK.gradP (fun z => GKEK.hamiltonianCutoff χ₀ (smoothedPotential ϑ U ⟨j + 1,
  Nat.succ_pos j⟩) R z.2) (0,x) i ∂volume) atTop (𝓝 (∫ x in K, a x * GKEK.gradP (fun z =>
  GKEK.hamiltonianCutoff χ₀ U R z.2) (0,x) i ∂volume))) ∧ (∀ a : Phase d → ℝ, LocallyIntegrableOn
  a K volume → Tendsto (fun j : ℕ => ∫ x in K, a x * GKEK.generator U γ ε (fun z =>
  GKEK.hamiltonianCutoff χ₀ (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R z.2) (0, x)
  ∂GKEK.gibbs U ε) atTop (𝓝 (∫ x in K, a x * GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R x
  ∂GKEK.gibbs U ε)) ∧ Tendsto (fun j : ℕ => ∫ x in K, a x *
  GKEK.Internal.Cauchy.hamiltonianTransport U (fun z => GKEK.hamiltonianCutoff χ₀
  (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R z.2) (0,x) ∂GKEK.gibbs U ε) atTop (𝓝 (∫ x in
  K, a x * GKEK.Internal.Cauchy.hamiltonianTransport U (fun z => GKEK.hamiltonianCutoff χ₀ U R
  z.2) (0,x) ∂GKEK.gibbs U ε)) ∧ Tendsto (fun j : ℕ => ∫ x in K, a x * GKEK.adjOp U γ ε (fun z =>
  GKEK.hamiltonianCutoff χ₀ (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R z.2) (0, x)
  ∂GKEK.gibbs U ε) atTop (𝓝 (∫ x in K, a x * GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R x
  ∂GKEK.gibbs U ε))))) := by
  classical
  intro K hK hKj hKU
  letI cKSubtypeCompactSpace : CompactSpace {x : Phase d // x ∈ K} :=
    (isCompact_iff_compactSpace).mp hK
  have happ := kineticCutoffApproximation hd U γ ε hγ hε hLip hU0 hConf χ₀
    hχsmooth hχmono hχrange hχone hχzero ϑ hϑsmooth hϑcompact
    hϑnonneg hϑsymm hϑmass R hR
  dsimp only at happ
  rcases happ with ⟨K₀, hK₀, hKU₀, hKj₀, hvalue, huniform, hmomentum,
    htransportZero, htransportFormula, htransportL2, htransportPair, hprofile⟩
  let Uj : ℕ → Pos d → ℝ := fun j =>
    smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
  let χR : Phase d → ℝ := fun x => GKEK.hamiltonianCutoff χ₀ U R x
  let χRj : ℕ → Phase d → ℝ := fun j x =>
    GKEK.hamiltonianCutoff χ₀ (Uj j) R x
  have hχuniform : UniformlyConverges χRj χR := by
    simpa [χRj, χR, Uj] using huniform
  have hχlimitBound (x : Phase d) : |χR x| ≤ 1 := by
    have hH : 0 ≤ GKEK.ham U x := by
      rw [GKEK.ham]
      exact add_nonneg (hU0 x.q) (by positivity)
    have hχ := hχrange (GKEK.ham U x / R) (div_nonneg hH hR.le)
    change |χ₀ (GKEK.ham U x / R)| ≤ 1
    rw [abs_of_nonneg hχ.1]
    exact hχ.2
  have hχcont : Continuous χR := by
    change Continuous (fun x => χ₀ (GKEK.ham U x / R))
    exact hχsmooth.continuous.comp ((kineticHamiltonianContinuous U hLip).div_const R)
  have hχjcont (j : ℕ) : Continuous (χRj j) := by
    have htest : GKEK.IsPhaseTest (χRj j) := by
      simpa [χRj, Uj] using (hKj₀ j).2
    exact htest.1.continuous
  have hχjmeas (j : ℕ) (μ : Measure (Phase d)) :
      AEStronglyMeasurable (χRj j) μ :=
    (hχjcont j).measurable.aestronglyMeasurable
  have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
    exact continuous_fst.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  have hpcont : Continuous (Phase.p : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).2)
    exact continuous_snd.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  let gradR : Phase d → Pos d := fun x => GKEK.gradP (fun z => χR z.2) (0, x)
  let gradRj : ℕ → Phase d → Pos d := fun j x =>
    GKEK.gradP (fun z => χRj j z.2) (0, x)
  have hgradUniformNorm : UniformlyConverges
      (fun j x => ‖gradRj j x - gradR x‖) (fun _ => 0) := by
    simpa [gradRj, gradR, χRj, χR, Uj] using hmomentum
  have hgradUniformCoord (i : Fin d) :
      UniformlyConverges (fun j x => gradRj j x i) (fun x => gradR x i) :=
    kineticMomentumCoordinateUniform gradRj gradR hgradUniformNorm i
  have hgradRformula : gradR =
      (fun x => (deriv χ₀ (GKEK.ham U x / R) / R) • x.p) := by
    funext x
    exact kineticCutoffMomentumGradientFormula χ₀ hχsmooth U R hR x
  have hgradRcont : Continuous gradR := by
    rw [hgradRformula]
    have hderivcont : Continuous (deriv χ₀) :=
      hχsmooth.continuous_deriv (n := ∞) (by norm_num)
    have hcoef : Continuous (fun x => deriv χ₀ (GKEK.ham U x / R) / R) :=
      (hderivcont.comp ((kineticHamiltonianContinuous U hLip).div_const R)).div_const R
    exact hcoef.smul hpcont
  obtain ⟨ρ, hρ, hϑsupport⟩ :=
    hϑcompact.isCompact.isBounded.subset_closedBall_lt 0 (0 : Pos d)
  have hUjSmooth (j : ℕ) : ContDiff ℝ ∞ (Uj j) := by
    simpa [Uj] using kineticSmoothedPotentialSmooth U hLip ϑ hϑsmooth
      hϑcompact hϑnonneg hϑsymm hϑmass ρ hρ.le hϑsupport j
  have hgradRjcont (j : ℕ) : Continuous (gradRj j) := by
    have hform : gradRj j =
        (fun x => (deriv χ₀ (GKEK.ham (Uj j) x / R) / R) • x.p) := by
      funext x
      exact kineticCutoffMomentumGradientFormula χ₀ hχsmooth (Uj j) R hR x
    rw [hform]
    have hHcont : Continuous (GKEK.ham (Uj j)) := by
      change Continuous (fun x : Phase d => Uj j x.q + ‖x.p‖ ^ 2 / 2)
      exact ((hUjSmooth j).continuous.comp hqcont).add
        ((continuous_norm.comp hpcont).pow 2 |>.div_const 2)
    have hderivcont : Continuous (deriv χ₀) :=
      hχsmooth.continuous_deriv (n := ∞) (by norm_num)
    have hcoef : Continuous (fun x => deriv χ₀ (GKEK.ham (Uj j) x / R) / R) :=
      (hderivcont.comp (hHcont.div_const R)).div_const R
    exact hcoef.smul hpcont
  let genSeq : ℕ → Phase d → ℝ := fun j x =>
    GKEK.generator U γ ε (fun z => χRj j z.2) (0, x)
  let adjSeq : ℕ → Phase d → ℝ := fun j x =>
    GKEK.adjOp U γ ε (fun z => χRj j z.2) (0, x)
  let transSeq : ℕ → Phase d → ℝ := fun j x =>
    GKEK.Internal.Cauchy.hamiltonianTransport U (fun z => χRj j z.2) (0, x)
  let limitSeq : Phase d → ℝ :=
    GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R
  let qCut : ℕ → Phase d → Pos d := fun j x =>
    GKEK.gradQ (fun z => χRj j z.2) (0, x)
  let pCut : ℕ → Phase d → Pos d := fun j x =>
    GKEK.gradP (fun z => χRj j z.2) (0, x)
  let lapCut : ℕ → Phase d → ℝ := fun j x =>
    GKEK.lapP (fun z => χRj j z.2) (0, x)
  have hdiffData (j : ℕ) :=
    kineticCauchyPhaseDifferentialData (χRj j) (hKj₀ j).2
  have hqCutData (j : ℕ) :
      Continuous (qCut j) ∧ Function.support (qCut j) ⊆ tsupport (χRj j) := by
    simpa [qCut] using (hdiffData j).1
  have hpCutData (j : ℕ) :
      Continuous (pCut j) ∧ Function.support (pCut j) ⊆ tsupport (χRj j) := by
    simpa [pCut] using (hdiffData j).2.1
  have hlapCutData (j : ℕ) :
      Continuous (lapCut j) ∧ Function.support (lapCut j) ⊆ tsupport (χRj j) := by
    simpa [lapCut] using (hdiffData j).2.2
  have hGradUmeas : Measurable (fun x : Phase d => gradient U x.q) :=
    (TauCeti.measurable_gradient U).comp hqcont.measurable
  have hGenMeas (j : ℕ) : Measurable (genSeq j) := by
    have hQ := (hqCutData j).1
    have hP := (hpCutData j).1
    have hD := (hlapCutData j).1
    change Measurable (fun x : Phase d =>
      inner ℝ x.p (qCut j x) - inner ℝ (gradient U x.q + γ • x.p) (pCut j x) +
        γ * ε * lapCut j x)
    exact (hpcont.measurable.inner hQ.measurable).sub
      ((hGradUmeas.add (hpcont.measurable.const_smul γ)).inner hP.measurable) |>.add
        (hD.measurable.const_mul (γ * ε))
  have hAdjMeas (j : ℕ) : Measurable (adjSeq j) := by
    have hQ := (hqCutData j).1
    have hP := (hpCutData j).1
    have hD := (hlapCutData j).1
    change Measurable (fun x : Phase d =>
      -inner ℝ x.p (qCut j x) + inner ℝ (gradient U x.q - γ • x.p) (pCut j x) +
        γ * ε * lapCut j x)
    exact (hpcont.measurable.inner hQ.measurable).neg.add
      ((hGradUmeas.sub (hpcont.measurable.const_smul γ)).inner hP.measurable) |>.add
        (hD.measurable.const_mul (γ * ε))
  have hTransportMeas (j : ℕ) : AEStronglyMeasurable (transSeq j) volume := by
    have hgradDiff : Measurable
        (fun x : Phase d => gradient (fun q => Uj j q - U q) x.q) :=
      (TauCeti.measurable_gradient (fun q => Uj j q - U q)).comp hqcont.measurable
    have hHcont : Continuous (GKEK.ham (Uj j)) := by
      change Continuous (fun x : Phase d => Uj j x.q + ‖x.p‖ ^ 2 / 2)
      exact ((hUjSmooth j).continuous.comp hqcont).add
        ((continuous_norm.comp hpcont).pow 2 |>.div_const 2)
    have hderivcont : Continuous (deriv χ₀) :=
      hχsmooth.continuous_deriv (n := ∞) (by norm_num)
    have hmeas : Measurable (fun x : Phase d =>
        deriv χ₀ (GKEK.ham (Uj j) x / R) *
          inner ℝ x.p (gradient (fun q => Uj j q - U q) x.q) / R) := by
      exact ((hderivcont.measurable.comp (hHcont.div_const R).measurable).mul
        (hpcont.measurable.inner hgradDiff)).div_const R
    have hformula : transSeq j =ᵐ[volume] fun x =>
        deriv χ₀ (GKEK.ham (Uj j) x / R) *
          inner ℝ x.p (gradient (fun q => Uj j q - U q) x.q) / R := by
      filter_upwards [htransportFormula j] with x hx
      simpa [transSeq, χRj, Uj] using hx
    exact hmeas.aestronglyMeasurable.congr hformula.symm
  have hOpCompactBound := kineticCauchyCutoffOperatorBound hd U γ ε R hγ hε hR
    hLip hU0 hConf χ₀ hχsmooth hχmono hχrange hχone hχzero ϑ hϑsmooth
    hϑcompact hϑnonneg hϑsymm hϑmass
  rcases hOpCompactBound with ⟨Kop, hKop, hKUop, hKjop, Cop, hCop, hOpBound⟩
  have hGenBound (j : ℕ) (x : Phase d) : |genSeq j x| ≤ Cop := by
    by_cases hx : x ∈ tsupport (χRj j)
    · have hsum := hOpBound j x (by simpa [χRj, Uj] using hKjop j hx)
      have hle : |genSeq j x| ≤
          |GKEK.generator U γ ε (fun z => GKEK.hamiltonianCutoff χ₀ (Uj j) R z.2) (0, x)| := by
        rfl
      calc
        |genSeq j x| ≤ _ := hle
        _ ≤ _ := le_add_of_nonneg_right (abs_nonneg _)
        _ ≤ Cop := hsum
    · have hQ0 : qCut j x = 0 := by
        by_contra hne
        exact hx ((hqCutData j).2 (Function.mem_support.mpr hne))
      have hP0 : pCut j x = 0 := by
        by_contra hne
        exact hx ((hpCutData j).2 (Function.mem_support.mpr hne))
      have hD0 : lapCut j x = 0 := by
        by_contra hne
        exact hx ((hlapCutData j).2 (Function.mem_support.mpr hne))
      have hzero : genSeq j x = 0 := by
        simp [genSeq, GKEK.generator, qCut, pCut, lapCut, hQ0, hP0, hD0]
      simpa [hzero] using hCop
  have hAdjBound (j : ℕ) (x : Phase d) : |adjSeq j x| ≤ Cop := by
    by_cases hx : x ∈ tsupport (χRj j)
    · have hsum := hOpBound j x (by simpa [χRj, Uj] using hKjop j hx)
      have hle : |adjSeq j x| ≤
          |GKEK.adjOp U γ ε (fun z => GKEK.hamiltonianCutoff χ₀ (Uj j) R z.2) (0, x)| := by
        rfl
      calc
        |adjSeq j x| ≤ _ := hle
        _ ≤ _ := le_add_of_nonneg_left (abs_nonneg _)
        _ ≤ Cop := hsum
    · have hQ0 : qCut j x = 0 := by
        by_contra hne
        exact hx ((hqCutData j).2 (Function.mem_support.mpr hne))
      have hP0 : pCut j x = 0 := by
        by_contra hne
        exact hx ((hpCutData j).2 (Function.mem_support.mpr hne))
      have hD0 : lapCut j x = 0 := by
        by_contra hne
        exact hx ((hlapCutData j).2 (Function.mem_support.mpr hne))
      have hzero : adjSeq j x = 0 := by
        simp [adjSeq, GKEK.adjOp, qCut, pCut, lapCut, hQ0, hP0, hD0]
      simpa [hzero] using hCop
  have hTransId (j : ℕ) (x : Phase d) :
      transSeq j x = (genSeq j x - adjSeq j x) / 2 := by
    change inner ℝ x.p (qCut j x) - inner ℝ (gradient U x.q) (pCut j x) =
      (inner ℝ x.p (qCut j x) -
        inner ℝ (gradient U x.q + γ • x.p) (pCut j x) + γ * ε * lapCut j x -
        (-inner ℝ x.p (qCut j x) +
          inner ℝ (gradient U x.q - γ • x.p) (pCut j x) + γ * ε * lapCut j x)) / 2
    simp only [inner_add_left, inner_sub_left, inner_smul_left]
    ring
  have hTransBound (j : ℕ) (x : Phase d) : |transSeq j x| ≤ Cop := by
    rw [hTransId, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      |genSeq j x - adjSeq j x| / 2 ≤
          (|genSeq j x| + |adjSeq j x|) / 2 := by
            have htriangle : |genSeq j x - adjSeq j x| ≤
                |genSeq j x| + |adjSeq j x| := by
              calc
                |genSeq j x - adjSeq j x| ≤
                    |genSeq j x - 0| + |0 - adjSeq j x| := abs_sub_le _ _ _
                _ = |genSeq j x| + |adjSeq j x| := by simp
            exact div_le_div_of_nonneg_right htriangle (by norm_num)
      _ ≤ (Cop + Cop) / 2 := by
            exact div_le_div_of_nonneg_right
              (add_le_add (hGenBound j x) (hAdjBound j x)) (by norm_num)
      _ = Cop := by ring
  let μG : Measure (Phase d) := (GKEK.gibbs U ε).restrict K
  have hGibbsLe : GKEK.gibbs U ε ≤ volume := by
    change volume.withDensity (fun x =>
      ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤ volume
    calc
      volume.withDensity (fun x =>
          ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤
          volume.withDensity (fun _ : Phase d => (1 : ℝ≥0∞)) := by
        exact withDensity_mono (μ := (volume : Measure (Phase d)))
          (f := fun x => ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)))
          (g := fun _ => 1) (ae_of_all _ fun x => by
            apply ENNReal.ofReal_le_one.mpr
            rw [Real.exp_le_one_iff]
            have hham : 0 ≤ GKEK.ham U x := by
              rw [GKEK.ham]
              exact add_nonneg (hU0 x.q) (by positivity)
            have hquot : 0 ≤ GKEK.ham U x / ε := div_nonneg hham hε.le
            have hneg : -GKEK.ham U x / ε = -(GKEK.ham U x / ε) := by ring
            rw [hneg]
            linarith)
      _ = volume := by
        change volume.withDensity (1 : Phase d → ℝ≥0∞) = volume
        exact withDensity_one
  have hμGle : μG ≤ volume.restrict K := by
    exact Measure.restrict_mono_measure hGibbsLe K
  have hμGleVolume : μG ≤ volume := hμGle.trans Measure.restrict_le_self
  letI cCauchyKineticCutoffVolumeRestrictFinite :
      IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  letI cCauchyKineticCutoffGibbsRestrictFinite : IsFiniteMeasure μG :=
    isFiniteMeasure_of_le (volume.restrict K) hμGle
  have hStrong := kineticCauchyCutoffStrongL2 hd U γ ε R hγ hε hR hLip hU0 hConf
    χ₀ hχsmooth hχmono hχrange hχone hχzero ϑ hϑsmooth hϑcompact
    hϑnonneg hϑsymm hϑmass
  have hGradChi : ContDiff ℝ ∞ (deriv χ₀) := by
    exact hχsmooth.deriv'
  have hLimitCont : Continuous limitSeq := by
    have hderivcont : Continuous (deriv χ₀) :=
      hχsmooth.continuous_deriv (n := ∞) (by norm_num)
    have hsecondcont : Continuous (deriv (deriv χ₀)) :=
      hGradChi.continuous_deriv (n := ∞) (by norm_num)
    have hhamcont : Continuous (GKEK.ham U) := kineticHamiltonianContinuous U hLip
    have henergy : Continuous (fun x : Phase d => GKEK.ham U x / R) :=
      hhamcont.div_const R
    have hnormsq : Continuous (fun x : Phase d => ‖x.p‖ ^ 2) :=
      (continuous_norm.comp hpcont).pow 2
    have hterm₁ : Continuous (fun x : Phase d =>
        γ * deriv χ₀ (GKEK.ham U x / R) * ((d : ℝ) * ε - ‖x.p‖ ^ 2) / R) := by
      exact (continuous_const.mul (hderivcont.comp henergy)).mul
        (continuous_const.sub hnormsq) |>.div_const R
    have hterm₂ : Continuous (fun x : Phase d =>
        γ * ε * deriv (deriv χ₀) (GKEK.ham U x / R) * ‖x.p‖ ^ 2 / R ^ 2) := by
      exact ((continuous_const.mul continuous_const).mul
        (hsecondcont.comp henergy)).mul hnormsq |>.div_const (R ^ 2)
    change Continuous (fun x : Phase d =>
      γ * deriv χ₀ (GKEK.ham U x / R) * ((d : ℝ) * ε - ‖x.p‖ ^ 2) / R +
        γ * ε * deriv (deriv χ₀) (GKEK.ham U x / R) * ‖x.p‖ ^ 2 / R ^ 2)
    exact hterm₁.add hterm₂
  obtain ⟨CF₀, hCF₀⟩ := hK.exists_bound_of_continuousOn hLimitCont.continuousOn
  let CF : ℝ := max CF₀ 0
  have hFBound : ∀ᵐ x ∂μG, |limitSeq x| ≤ CF := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    have hxbound := hCF₀ x hx
    rw [Real.norm_eq_abs] at hxbound
    exact hxbound.trans (le_max_left CF₀ 0)
  let CPair : ℝ := max Cop CF
  have hCPair : 0 ≤ CPair := by dsimp [CPair]; positivity
  have hGenBoundPair (j : ℕ) (x : Phase d) : |genSeq j x| ≤ CPair :=
    (hGenBound j x).trans (le_max_left Cop CF)
  have hAdjBoundPair (j : ℕ) (x : Phase d) : |adjSeq j x| ≤ CPair :=
    (hAdjBound j x).trans (le_max_left Cop CF)
  have hTransBoundPair (j : ℕ) (x : Phase d) : |transSeq j x| ≤ CPair :=
    (hTransBound j x).trans (le_max_left Cop CF)
  have hFBoundPair : ∀ᵐ x ∂μG, |limitSeq x| ≤ CPair := by
    filter_upwards [hFBound] with x hx
    exact hx.trans (le_max_right Cop CF)
  refine ⟨?_, ?_⟩
  · intro μ hμ a ha
    change MemLp a ⊤ (μ.restrict K) at ha
    letI cAdmissibleFiniteMeasure : IsFiniteMeasure (μ.restrict K) := hμ
    have haInt : Integrable a (μ.restrict K) :=
      memLp_one_iff_integrable.mp (ha.mono_exponent (by norm_num))
    have hconv := kineticUniformIntegralLimit a haInt χRj χR
      (fun j => hχjmeas j (μ.restrict K)) hχuniform 1
      (Filter.Eventually.of_forall hχlimitBound)
    simpa [χRj, χR, Uj] using hconv
  · intro σ
    have hσcompact : GKEK.IsFiniteCompactlySupportedSignedRadonMeasureOn σ :=
      ⟨Set.univ, isCompact_univ, by simp, by simp⟩
    have hσmass :=
      GKEK.IsFiniteCompactlySupportedSignedRadonMeasureOn.measure_univ_lt_top σ hσcompact
    letI cSignedPositiveFinite : IsFiniteMeasure σ.positive := ⟨hσmass.1⟩
    letI cSignedNegativeFinite : IsFiniteMeasure σ.negative := ⟨hσmass.2⟩
    let fσ : ℕ → {x : Phase d // x ∈ K} → ℝ := fun j x => χRj j x.1
    let gσ : {x : Phase d // x ∈ K} → ℝ := fun x => χR x.1
    have hfσ (μ : Measure {x : Phase d // x ∈ K}) (j : ℕ) :
        AEStronglyMeasurable (fσ j) μ := by
      have hc : Continuous (fσ j) := by
        exact (hχjcont j).comp continuous_subtype_val
      exact hc.measurable.aestronglyMeasurable
    have hUniformσ : UniformlyConverges fσ gσ := by
      intro δ hδ
      filter_upwards [hχuniform δ hδ] with j hj
      intro x
      exact hj x.1
    have hgσBound (x : {x : Phase d // x ∈ K}) : |gσ x| ≤ 1 :=
      hχlimitBound x.1
    have hpos : Tendsto (fun j => ∫ x, fσ j x ∂σ.positive) atTop
        (𝓝 (∫ x, gσ x ∂σ.positive)) := by
      have h := kineticUniformIntegralLimit (fun _ : {x : Phase d // x ∈ K} => 1)
        (integrable_const 1) fσ gσ (hfσ σ.positive) hUniformσ 1
        (Filter.Eventually.of_forall hgσBound)
      simpa [fσ, gσ] using h
    have hneg : Tendsto (fun j => ∫ x, fσ j x ∂σ.negative) atTop
        (𝓝 (∫ x, gσ x ∂σ.negative)) := by
      have h := kineticUniformIntegralLimit (fun _ : {x : Phase d // x ∈ K} => 1)
        (integrable_const 1) fσ gσ (hfσ σ.negative) hUniformσ 1
        (Filter.Eventually.of_forall hgσBound)
      simpa [fσ, gσ] using h
    refine ⟨?_, ?_⟩
    · simpa [GKEK.signedRadonPairing, χRj, χR, Uj, fσ, gσ] using hpos.sub hneg
    · intro σ i
      have hσcompact : GKEK.IsFiniteCompactlySupportedSignedRadonMeasureOn σ :=
        ⟨Set.univ, isCompact_univ, by simp, by simp⟩
      have hσmass :=
        GKEK.IsFiniteCompactlySupportedSignedRadonMeasureOn.measure_univ_lt_top σ hσcompact
      letI cSignedPositiveFiniteGrad : IsFiniteMeasure σ.positive := ⟨hσmass.1⟩
      letI cSignedNegativeFiniteGrad : IsFiniteMeasure σ.negative := ⟨hσmass.2⟩
      let fσ : ℕ → {x : Phase d // x ∈ K} → ℝ := fun j x => gradRj j x.1 i
      let gσ : {x : Phase d // x ∈ K} → ℝ := fun x => gradR x.1 i
      have hfσ (μ : Measure {x : Phase d // x ∈ K}) (j : ℕ) :
          AEStronglyMeasurable (fσ j) μ := by
        have hc : Continuous (fun x : Phase d => gradRj j x i) :=
          (PiLp.continuous_apply 2 _ i).comp (hgradRjcont j)
        exact (hc.comp continuous_subtype_val).measurable.aestronglyMeasurable
      have hUniformσ : UniformlyConverges fσ gσ := by
        intro δ hδ
        filter_upwards [hgradUniformCoord i δ hδ] with j hj
        intro x
        exact hj x.1
      have hcoordCont : Continuous (fun x : Phase d => gradR x i) :=
        (PiLp.continuous_apply 2 _ i).comp hgradRcont
      obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hcoordCont.continuousOn
      let C : ℝ := max C₀ 0
      have hgσBound (x : {x : Phase d // x ∈ K}) : |gσ x| ≤ C := by
        have hx := hC₀ x.1 x.2
        rw [Real.norm_eq_abs] at hx
        exact hx.trans (le_max_left C₀ 0)
      have hpos : Tendsto (fun j => ∫ x, fσ j x ∂σ.positive) atTop
          (𝓝 (∫ x, gσ x ∂σ.positive)) := by
        have h := kineticUniformIntegralLimit (fun _ : {x : Phase d // x ∈ K} => 1)
          (integrable_const 1) fσ gσ (hfσ σ.positive) hUniformσ C
          (Filter.Eventually.of_forall hgσBound)
        simpa [fσ, gσ] using h
      have hneg : Tendsto (fun j => ∫ x, fσ j x ∂σ.negative) atTop
          (𝓝 (∫ x, gσ x ∂σ.negative)) := by
        have h := kineticUniformIntegralLimit (fun _ : {x : Phase d // x ∈ K} => 1)
          (integrable_const 1) fσ gσ (hfσ σ.negative) hUniformσ C
          (Filter.Eventually.of_forall hgσBound)
        simpa [fσ, gσ] using h
      refine ⟨?_, ?_⟩
      · simpa [GKEK.signedRadonPairing, fσ, gσ, gradRj, gradR, χRj, χR, Uj]
          using hpos.sub hneg
      · refine ⟨?_, ?_⟩
        · intro a ha i
          let μK : Measure (Phase d) := volume.restrict K
          have haInt : Integrable a μK := by
            change Integrable a (volume.restrict K)
            exact ha.integrableOn_isCompact hK
          have hcoordCont : Continuous (fun x : Phase d => gradR x i) :=
            (PiLp.continuous_apply 2 _ i).comp hgradRcont
          obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hcoordCont.continuousOn
          let C : ℝ := max C₀ 0
          have hgBound : ∀ᵐ x ∂μK, |gradR x i| ≤ C := by
            filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
            have hxbound := hC₀ x hx
            rw [Real.norm_eq_abs] at hxbound
            exact hxbound.trans (le_max_left C₀ 0)
          have hf (j : ℕ) : AEStronglyMeasurable (gradRj j · i) μK := by
            have hc : Continuous (fun x : Phase d => gradRj j x i) :=
              (PiLp.continuous_apply 2 _ i).comp (hgradRjcont j)
            exact hc.measurable.aestronglyMeasurable
          have hconv := kineticUniformIntegralLimit a haInt
            (fun j x => gradRj j x i) (fun x => gradR x i) hf
            (hgradUniformCoord i) C hgBound
          simpa [μK, gradRj, gradR, χRj, χR, Uj] using hconv
        · have hGenL2 : ∀ η : ℝ≥0∞, 0 < η → ∃ N : ℕ, ∀ j ≥ N,
              eLpNorm (fun x => genSeq j x - limitSeq x) 2 μG < η := by
            intro η hη
            obtain ⟨N, hN⟩ := hStrong η hη
            refine ⟨N, ?_⟩
            intro j hj
            have hmono : eLpNorm (fun x => genSeq j x - limitSeq x) 2 μG ≤
                eLpNorm (fun x => genSeq j x - limitSeq x) 2 volume :=
              eLpNorm_mono_measure _ hμGleVolume
            exact hmono.trans_lt (by simpa [genSeq, limitSeq, Uj] using (hN j hj).1)
          have hAdjL2 : ∀ η : ℝ≥0∞, 0 < η → ∃ N : ℕ, ∀ j ≥ N,
              eLpNorm (fun x => adjSeq j x - limitSeq x) 2 μG < η := by
            intro η hη
            obtain ⟨N, hN⟩ := hStrong η hη
            refine ⟨N, ?_⟩
            intro j hj
            have hmono : eLpNorm (fun x => adjSeq j x - limitSeq x) 2 μG ≤
                eLpNorm (fun x => adjSeq j x - limitSeq x) 2 volume :=
              eLpNorm_mono_measure _ hμGleVolume
            exact hmono.trans_lt (by simpa [adjSeq, limitSeq, Uj] using (hN j hj).2)
          have hTransportL2 : ∀ η : ℝ≥0∞, 0 < η → ∃ N : ℕ, ∀ j ≥ N,
              eLpNorm (fun x => transSeq j x - 0) 2 μG < η := by
            have hTransportVol : Tendsto (fun j => eLpNorm (transSeq j) 2 volume)
                atTop (𝓝 0) := by
              simpa [transSeq, χRj, Uj] using htransportL2
            intro η hη
            obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
              (hTransportVol.eventually (Iio_mem_nhds hη))
            refine ⟨N, ?_⟩
            intro j hj
            have hmono : eLpNorm (transSeq j) 2 μG ≤ eLpNorm (transSeq j) 2 volume :=
              eLpNorm_mono_measure _ hμGleVolume
            simpa [transSeq] using hmono.trans_lt (hN j hj)
          have haGibbs (a : Phase d → ℝ) (ha : LocallyIntegrableOn a K volume) :
              Integrable a μG := by
            have haVol : Integrable a (volume.restrict K) := by
              change IntegrableOn a K volume
              exact ha.integrableOn_isCompact hK
            exact haVol.mono_measure hμGle
          intro a ha
          have haIntG : Integrable a μG := haGibbs a ha
          refine ⟨?_, ?_⟩
          · have hconv := kineticL2PairingLimit a haIntG genSeq limitSeq
              (fun j => (hGenMeas j).aestronglyMeasurable)
              hLimitCont.measurable.aestronglyMeasurable CPair hCPair
              (Filter.Eventually.of_forall fun j =>
                Filter.Eventually.of_forall (hGenBoundPair j)) hFBoundPair hGenL2
            simpa [μG, genSeq, limitSeq, Uj] using hconv
          · refine ⟨?_, ?_⟩
            · have hconv := kineticL2PairingLimit a haIntG transSeq
                (fun _ : Phase d => (0 : ℝ))
                (fun j => (hTransportMeas j).mono_measure hμGleVolume)
                (measurable_const.aestronglyMeasurable :
                  AEStronglyMeasurable (fun _ : Phase d => (0 : ℝ)) μG)
                CPair hCPair
                (Filter.Eventually.of_forall fun j =>
                  Filter.Eventually.of_forall (hTransBoundPair j))
                (Filter.Eventually.of_forall fun _ : Phase d => by
                  simpa using hCPair)
                hTransportL2
              have hzero : (fun x : Phase d =>
                  GKEK.Internal.Cauchy.hamiltonianTransport U
                    (fun z => GKEK.hamiltonianCutoff χ₀ U R z.2) (0, x)) =ᵐ[μG]
                  fun _ => 0 := by
                filter_upwards [htransportZero.filter_mono (ae_mono hμGleVolume)] with x hx
                exact hx
              have htarget :
                  (∫ x in K, a x * GKEK.Internal.Cauchy.hamiltonianTransport U
                    (fun z => GKEK.hamiltonianCutoff χ₀ U R z.2) (0, x) ∂GKEK.gibbs U ε) =
                  ∫ x, a x * (0 : ℝ) ∂μG := by
                change ∫ x, a x *
                    GKEK.Internal.Cauchy.hamiltonianTransport U
                      (fun z => GKEK.hamiltonianCutoff χ₀ U R z.2) (0, x) ∂μG = _
                apply integral_congr_ae
                filter_upwards [hzero] with x hx
                simp [hx]
              rw [htarget]
              simpa [μG, transSeq, χRj, Uj] using hconv
            · have hconv := kineticL2PairingLimit a haIntG adjSeq limitSeq
                (fun j => (hAdjMeas j).aestronglyMeasurable)
                hLimitCont.measurable.aestronglyMeasurable CPair hCPair
                (Filter.Eventually.of_forall fun j =>
                  Filter.Eventually.of_forall (hAdjBoundPair j)) hFBoundPair hAdjL2
              simpa [μG, adjSeq, limitSeq, Uj] using hconv

end GKEK.Internal.Cauchy

end
