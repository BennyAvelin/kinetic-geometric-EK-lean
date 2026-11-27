/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsConvergence.WeightedPositionFormula

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# `L^r` convergence of weighted phase-test position gradients
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal

namespace GKEK.Internal.Cauchy

private def weightedPositionLpDirection {d : ℕ} (i : Fin d) : GKEK.Phase d :=
  GKEK.Phase.mk (EuclideanSpace.single i 1) 0

private theorem weightedPositionLp_gradQ_coord_eq_fderiv {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ 1 φ) (i : Fin d) (x : GKEK.Phase d) :
    GKEK.gradQ (fun z => φ z.2) (0, x) i =
      fderiv ℝ φ x (weightedPositionLpDirection i) := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  let qslice : GKEK.Pos d → ℝ := fun q => φ (GKEK.Phase.mk q x.p)
  have hslice : ContDiff ℝ 1 qslice := by
    let L : GKEK.Pos d →ₗ[ℝ] GKEK.Phase d :=
      (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).symm.toLinearMap.comp
        (LinearMap.inl ℝ (GKEK.Pos d) (GKEK.Pos d))
    let f : GKEK.Pos d → GKEK.Phase d := fun q => GKEK.Phase.mk q x.p
    have hmap (q : GKEK.Pos d) : f q = L q + f 0 := by
      change WithLp.toLp 2 (q, x.p) =
        WithLp.toLp 2 (q, 0) + WithLp.toLp 2 (0, x.p)
      rw [← WithLp.toLp_add]
      congr 1
      ext <;> simp
    let A : GKEK.Pos d →ᵃ[ℝ] GKEK.Phase d := AffineMap.mk' f L 0 (by
      intro q
      simpa using hmap q)
    have hAc : ContDiff ℝ 1 (A : GKEK.Pos d → GKEK.Phase d) :=
      (⟨A, A.continuous_of_finiteDimensional⟩ :
        GKEK.Pos d →ᴬ[ℝ] GKEK.Phase d).contDiff
    simpa [Function.comp_def, A, f, qslice] using hφ.comp hAc
  have hsliceDiff : DifferentiableAt ℝ qslice x.q :=
    (hslice.differentiable (by norm_num)).differentiableAt
  have hφDiff : DifferentiableAt ℝ φ x :=
    (hφ.differentiable (by norm_num)).differentiableAt
  have hcoord : HasDerivAt (fun t : ℝ => qslice (x.q + t • e))
      (fderiv ℝ qslice x.q e) 0 := by
    have hline : HasDerivAt (fun t : ℝ => x.q + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.q
    have hq0 : HasFDerivAt qslice (fderiv ℝ qslice x.q)
        (x.q + (0 : ℝ) • e) := by simpa using hsliceDiff.hasFDerivAt
    simpa [Function.comp_def] using hq0.comp_hasDerivAt 0 hline
  have hphaseLine : HasDerivAt
      (fun t : ℝ => φ (x + t • weightedPositionLpDirection i))
      (fderiv ℝ φ x (weightedPositionLpDirection i)) 0 :=
    hφDiff.hasFDerivAt.hasLineDerivAt (weightedPositionLpDirection i)
  have hphaseCoord (t : ℝ) :
      GKEK.Phase.mk (x.q + t • e) x.p = x + t • weightedPositionLpDirection i := by
    apply WithLp.ofLp_injective
    apply Prod.ext <;>
      simp [weightedPositionLpDirection, GKEK.Phase.mk, GKEK.Phase.q,
        GKEK.Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hfun : (fun t : ℝ => qslice (x.q + t • e)) =
      (fun t => φ (x + t • weightedPositionLpDirection i)) := by
    funext t
    exact congrArg φ (hphaseCoord t)
  change gradient qslice x.q i = fderiv ℝ φ x (weightedPositionLpDirection i)
  rw [show gradient qslice x.q i = fderiv ℝ qslice x.q e by
    calc
      gradient qslice x.q i = inner ℝ (gradient qslice x.q) e := by
        rw [EuclideanSpace.inner_single_right]
        simp
      _ = fderiv ℝ qslice x.q e := inner_gradient_left]
  calc
    fderiv ℝ qslice x.q e = deriv (fun t : ℝ => qslice (x.q + t • e)) 0 :=
      hcoord.deriv.symm
    _ = deriv (fun t : ℝ => φ (x + t • weightedPositionLpDirection i)) 0 := by rw [hfun]
    _ = fderiv ℝ φ x (weightedPositionLpDirection i) := hphaseLine.deriv

private theorem weightedPositionLp_gradQ_continuous {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ 2 φ) :
    Continuous (fun x => GKEK.gradQ (fun z => φ z.2) (0, x)) := by
  have hcoord (i : Fin d) : Continuous (fun x : GKEK.Phase d =>
      GKEK.gradQ (fun z => φ z.2) (0, x) i) := by
    let v := weightedPositionLpDirection i
    have hF : ContDiff ℝ 0 (fun y : GKEK.Phase d × GKEK.Phase d =>
        fderiv ℝ φ y.1 y.2) := hφ.contDiff_fderiv_apply (m := 0) (by norm_num)
    have hmap : ContDiff ℝ 0 (fun x : GKEK.Phase d => (x, v)) := by fun_prop
    have hcomp : ContDiff ℝ 0 (fun x : GKEK.Phase d => fderiv ℝ φ x v) := by
      simpa [Function.comp_def] using hF.comp hmap
    have hcoord' := weightedPositionLp_gradQ_coord_eq_fderiv φ (hφ.of_le (by norm_num)) i
    simpa [v, hcoord'] using hcomp.continuous
  change Continuous (fun x : GKEK.Phase d =>
    WithLp.toLp (2 : ℝ≥0∞) (fun i : Fin d => GKEK.gradQ (fun z => φ z.2) (0, x) i))
  exact (PiLp.continuous_toLp (p := (2 : ℝ≥0∞)) (β := fun _ : Fin d => ℝ)).comp
    (continuous_pi hcoord)

private theorem weightedPositionLp_gradQ_zero_of_notMem_tsupport {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ 1 φ) {x : GKEK.Phase d}
    (hx : x ∉ tsupport φ) : GKEK.gradQ (fun z => φ z.2) (0, x) = 0 := by
  ext i
  rw [weightedPositionLp_gradQ_coord_eq_fderiv φ hφ i x,
    fderiv_of_notMem_tsupport ℝ hx]
  simp [weightedPositionLpDirection]

/- The main convergence proof follows the two-term decomposition in the source proof of Lemma
(ca:lem:weighted-tests). The first term uses the assumed local `L^r` convergence of the potential
gradients; the second uses dominated convergence on the fixed compact support. -/
set_option linter.style.haveILetI false in
/-- A step in the proof of item (item:weighted-tests-convergence): the position gradients of the
Gibbs weighted phase tests converge in every finite `L^r` norm to the weak position gradient of the
limiting weighted test. -/
theorem gibbsWeightedPhaseTest_gradQ_tendsto_eLpNorm {d : ℕ}
    (W : Pos d → ℝ) {L : ℝ≥0} (hW : LipschitzWith L W)
    (Wj : ℕ → Pos d → ℝ) (hWj : ∀ j q, DifferentiableAt ℝ (Wj j) q)
    (ε : ℝ) (hε : 0 < ε) (sign : GKEK.GibbsTestSign)
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseC2Test φ)
    (hval : TendstoUniformlyOn Wj W atTop (Phase.q '' tsupport φ))
    (hgrad : ∀ r : ℝ≥0∞, 1 ≤ r → r < ⊤ →
      Tendsto (fun j : ℕ => eLpNorm
        (fun x : Phase d => gradient (Wj j) x.q - gradient W x.q) r
        (volume.restrict (tsupport φ))) atTop (𝓝 0)) :
    let G : Phase d → Pos d := fun x =>
      Real.exp (sign.exponent * ham W x / ε) •
        (GKEK.gradQ (fun z => φ z.2) (0, x) +
          ((sign.exponent / ε) * φ x) • gradient W x.q)
    Integrable G volume ∧ ∀ r : ℝ≥0∞, 1 ≤ r → r < ⊤ →
      Tendsto (fun j : ℕ => eLpNorm
        (fun x => GKEK.gradQ
          (fun z => GKEK.GibbsWeightedPhaseTest (Wj j) ε sign φ z.2) (0, x) - G x)
        r volume) atTop (𝓝 0) := by
  classical
  dsimp only
  let S : Set (Phase d) := tsupport φ
  have hS : IsCompact S := by
    change IsCompact (tsupport φ)
    exact hφ.2
  let c : ℝ := sign.exponent / ε
  let A : Phase d → Pos d := fun x => GKEK.gradQ (fun z => φ z.2) (0, x)
  let E : Phase d → ℝ := fun x => Real.exp (sign.exponent * ham W x / ε)
  let Ej : ℕ → Phase d → ℝ := fun j x =>
    Real.exp (sign.exponent * ham (Wj j) x / ε)
  let B : Phase d → Pos d := fun x => A x + (c * φ x) • gradient W x.q
  let G : Phase d → Pos d := fun x => E x • B x
  have hφC1 : ContDiff ℝ 1 φ := hφ.1.of_le (by norm_num)
  have hAcont : Continuous A := weightedPositionLp_gradQ_continuous φ hφ.1
  have hφcont : Continuous φ := hφ.1.continuous
  have hWcont : Continuous W := hW.continuous
  have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (Prod.fst ∘ WithLp.ofLp)
    exact continuous_fst.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d))
  have hpcont : Continuous (Phase.p : Phase d → Pos d) := by
    change Continuous (Prod.snd ∘ WithLp.ofLp)
    exact continuous_snd.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d))
  have hhamWcont : Continuous (fun x : Phase d => W x.q + ‖x.p‖ ^ 2 / 2) := by
    exact (hWcont.comp hqcont).add (((continuous_norm.comp hpcont).pow 2).div_const 2)
  have hEcont : Continuous E := by
    dsimp [E, ham]
    exact Real.continuous_exp.comp ((hhamWcont.const_mul sign.exponent).div_const ε)
  have hWjcont (j : ℕ) : Continuous (Wj j) := by
    have hd : Differentiable ℝ (Wj j) := fun q => hWj j q
    exact hd.continuous
  have hhamWjcont (j : ℕ) : Continuous
      (fun x : Phase d => Wj j x.q + ‖x.p‖ ^ 2 / 2) := by
    exact ((hWjcont j).comp hqcont).add (((continuous_norm.comp hpcont).pow 2).div_const 2)
  have hEjcont (j : ℕ) : Continuous (Ej j) := by
    dsimp [Ej, ham]
    exact Real.continuous_exp.comp
      ((hhamWjcont j |>.const_mul sign.exponent).div_const ε)
  have hgradWmeas : Measurable (fun x : Phase d => gradient W x.q) :=
    (TauCeti.measurable_gradient W).comp hqcont.measurable
  have hgradWjmeas (j : ℕ) : Measurable (fun x : Phase d => gradient (Wj j) x.q) :=
    (TauCeti.measurable_gradient (Wj j)).comp hqcont.measurable
  have hBmeas : Measurable B := by
    dsimp [B, A]
    exact hAcont.measurable.add ((measurable_const.mul hφcont.measurable).smul hgradWmeas)
  have hGmeas : Measurable G := by
    dsimp [G]
    exact hEcont.measurable.smul hBmeas
  have hgradWbound (x : Phase d) : ‖gradient W x.q‖ ≤ (L : ℝ) := by
    calc
      ‖gradient W x.q‖ = ‖fderiv ℝ W x.q‖ := by
        rw [gradient]
        exact (InnerProductSpace.toDual ℝ (Pos d)).symm.norm_map _
      _ ≤ L := norm_fderiv_le_of_lipschitz ℝ hW
  have hEbound0 : ∃ ME : ℝ, 0 ≤ ME ∧ ∀ x ∈ S, ‖E x‖ ≤ ME := by
    obtain ⟨M, hM⟩ := hS.bddAbove_image (f := fun x => ‖E x‖) hEcont.norm.continuousOn
    refine ⟨max M 0, le_max_right _ _, ?_⟩
    intro x hx
    exact (hM ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  obtain ⟨ME, hME0, hME⟩ := hEbound0
  have hAbound0 : ∃ MA : ℝ, 0 ≤ MA ∧ ∀ x ∈ S, ‖A x‖ ≤ MA := by
    obtain ⟨M, hM⟩ := hS.bddAbove_image (f := fun x => ‖A x‖) hAcont.norm.continuousOn
    refine ⟨max M 0, le_max_right _ _, ?_⟩
    intro x hx
    exact (hM ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  obtain ⟨MA, hMA0, hMA⟩ := hAbound0
  have hφbound0 : ∃ Mφ : ℝ, 0 ≤ Mφ ∧ ∀ x ∈ S, ‖φ x‖ ≤ Mφ := by
    obtain ⟨M, hM⟩ := hS.bddAbove_image (f := fun x => ‖φ x‖) hφcont.norm.continuousOn
    refine ⟨max M 0, le_max_right _ _, ?_⟩
    intro x hx
    exact (hM ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  obtain ⟨Mφ, hMφ0, hMφ⟩ := hφbound0
  let MB : ℝ := MA + |c| * Mφ * (L : ℝ)
  have hMB0 : 0 ≤ MB := by dsimp [MB]; positivity
  have hBbound (x : Phase d) (hx : x ∈ S) : ‖B x‖ ≤ MB := by
    dsimp [B, A, MB]
    calc
      ‖GKEK.gradQ (fun z => φ z.2) (0, x) + (c * φ x) • gradient W x.q‖ ≤
          ‖GKEK.gradQ (fun z => φ z.2) (0, x)‖ +
            ‖(c * φ x) • gradient W x.q‖ := norm_add_le _ _
      _ = ‖GKEK.gradQ (fun z => φ z.2) (0, x)‖ +
          |c * φ x| * ‖gradient W x.q‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ MA + (|c| * Mφ) * (L : ℝ) := by
        gcongr
        · exact hMA x hx
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hMφ x hx)
            (abs_nonneg c)
        · exact hgradWbound x
      _ = MB := by ring
  have hBmem {r : ℝ≥0∞} (hr : 1 ≤ r) (hrTop : r < ⊤) :
      MemLp B r (volume.restrict S) := by
    letI instCauchyWeightedPositionLpFiniteSupport : IsFiniteMeasure (volume.restrict S) :=
      ⟨by simpa using hS.measure_lt_top⟩
    apply MemLp.of_bound hBmeas.aestronglyMeasurable MB
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    exact hBbound x hx
  have hGbound (x : Phase d) (hx : x ∈ S) : ‖G x‖ ≤ ME * MB := by
    dsimp [G]
    calc
      ‖E x • B x‖ = ‖E x‖ * ‖B x‖ := norm_smul _ _
      _ ≤ ME * MB := mul_le_mul (hME x hx) (hBbound x hx) (norm_nonneg _) hME0
  have hGsupport : Function.support G ⊆ S := by
    intro x hx
    by_contra hxS
    have hφzero : φ x = 0 := image_eq_zero_of_notMem_tsupport hxS
    have hAzero := weightedPositionLp_gradQ_zero_of_notMem_tsupport φ hφC1 hxS
    have : G x = 0 := by simp [G, B, A, hφzero, hAzero]
    exact hx this
  have hGintegrable : Integrable G volume := by
    apply (integrableOn_iff_integrable_of_support_subset hGsupport).mp
    refine IntegrableOn.of_bound hS.measure_lt_top hGmeas.aestronglyMeasurable (ME * MB) ?_
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    exact hGbound x hx
  have hQ : Phase.q '' S = Phase.q '' tsupport φ := by rfl
  have hval_close (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ j : ℕ in atTop, ∀ x ∈ S, dist (Wj j x.q) (W x.q) < δ := by
    have hv := hval {p : ℝ × ℝ | dist p.1 p.2 < δ}
      ((Metric.uniformity_basis_dist.mem_iff).2 ⟨δ, hδ, subset_rfl⟩)
    filter_upwards [hv] with j hj x hx
    have hq : x.q ∈ Phase.q '' tsupport φ := by
      exact ⟨x, by simpa [S] using hx, rfl⟩
    have hpoint := hj x.q hq
    simpa [dist_comm] using hpoint
  have hEj_factor (j : ℕ) (x : Phase d) :
      Ej j x = E x * Real.exp (c * (Wj j x.q - W x.q)) := by
    dsimp [Ej, E, c]
    rw [← Real.exp_add]
    congr 1
    simp only [ham]
    field_simp [ne_of_gt hε]
    ring
  have hEdiff_bound : ∀ᶠ j : ℕ in atTop, ∀ x ∈ S, ‖Ej j x - E x‖ ≤ 2 * ME := by
    have hsmall := hval_close (1 / (|c| + 1)) (by positivity)
    filter_upwards [hsmall] with j hj x hx
    have hdist := hj x hx
    have hpot : |c * (Wj j x.q - W x.q)| ≤ 1 := by
      have hdist' : |Wj j x.q - W x.q| < 1 / (|c| + 1) := by
        simpa [Real.dist_eq] using hdist
      have hc : 0 ≤ |c| := abs_nonneg c
      have hmul := mul_le_mul_of_nonneg_left hdist'.le hc
      have hfrac : |c| * (1 / (|c| + 1)) ≤ 1 := by
        have hden : 0 < |c| + 1 := by positivity
        have heq : |c| * (1 / (|c| + 1)) = |c| / (|c| + 1) := by ring
        rw [heq]
        exact (div_le_one hden).2 (by linarith)
      calc
        |c * (Wj j x.q - W x.q)| = |c| * |Wj j x.q - W x.q| := abs_mul _ _
        _ ≤ |c| * (1 / (|c| + 1)) := hmul
        _ ≤ 1 := hfrac
    have hEdiff : Ej j x - E x = E x *
        (Real.exp (c * (Wj j x.q - W x.q)) - 1) := by
      rw [hEj_factor]
      ring
    calc
      ‖Ej j x - E x‖ = ‖E x‖ * |Real.exp (c * (Wj j x.q - W x.q)) - 1| := by
        rw [hEdiff, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ME * (2 * |c * (Wj j x.q - W x.q)|) := by
        exact mul_le_mul (hME x hx) (Real.abs_exp_sub_one_le hpot)
          (abs_nonneg _) hME0
      _ ≤ 2 * ME := by
        have hdc : |c * (Wj j x.q - W x.q)| ≤ 1 := hpot
        nlinarith [hME0]
  have hFjformula (j : ℕ) (x : Phase d) :
      GKEK.gradQ
        (fun z => GKEK.GibbsWeightedPhaseTest (Wj j) ε sign φ z.2) (0, x) =
      Ej j x • (A x + (c * φ x) • gradient (Wj j) x.q) := by
    simpa [Ej, A, c] using
      (gradQ_gibbsWeightedPhaseTest (Wj j) ε hε sign φ hφC1 x (hWj j x.q))
  have hFjzero (j : ℕ) {x : Phase d} (hx : x ∉ S) :
      GKEK.gradQ
        (fun z => GKEK.GibbsWeightedPhaseTest (Wj j) ε sign φ z.2) (0, x) = 0 := by
    have hφzero : φ x = 0 := image_eq_zero_of_notMem_tsupport (by simpa [S] using hx)
    have hAzero := weightedPositionLp_gradQ_zero_of_notMem_tsupport φ hφC1
      (by simpa [S] using hx)
    rw [hFjformula]
    simp [A, hAzero, hφzero]
  have hGzero {x : Phase d} (hx : x ∉ S) : G x = 0 := by
    have hφzero : φ x = 0 := image_eq_zero_of_notMem_tsupport (by simpa [S] using hx)
    have hAzero := weightedPositionLp_gradQ_zero_of_notMem_tsupport φ hφC1
      (by simpa [S] using hx)
    simp [G, B, A, hφzero, hAzero]
  refine ⟨?_, ?_⟩
  · simpa [G, E, B, A, c] using hGintegrable
  intro r hr hrTop
  let μ : Measure (Phase d) := volume.restrict S
  let Δ : ℕ → Phase d → Pos d := fun j x => gradient (Wj j) x.q - gradient W x.q
  let F : ℕ → Phase d → Pos d := fun j x =>
    Ej j x • ((c * φ x) • Δ j x)
  let H : ℕ → Phase d → Pos d := fun j x => (Ej j x - E x) • B x
  have hΔmeas (j : ℕ) : AEStronglyMeasurable (Δ j) μ := by
    exact ((hgradWjmeas j).sub hgradWmeas).aestronglyMeasurable.mono_measure
      Measure.restrict_le_self
  have hFmeas (j : ℕ) : AEStronglyMeasurable (F j) μ := by
    have hEj : AEStronglyMeasurable (Ej j) μ :=
      hEjcont j |>.aestronglyMeasurable.mono_measure Measure.restrict_le_self
    have hcφμ : AEStronglyMeasurable (fun x => c * φ x) μ := by
      exact (continuous_const.mul hφcont).aestronglyMeasurable.mono_measure
        Measure.restrict_le_self
    exact hEj.smul (hcφμ.smul (hΔmeas j))
  have hHmeas (j : ℕ) : AEStronglyMeasurable (H j) μ := by
    have hEj : AEStronglyMeasurable (Ej j - E) μ :=
      ((hEjcont j).sub hEcont).aestronglyMeasurable.mono_measure Measure.restrict_le_self
    exact hEj.smul (hBmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
  let C₁ : ℝ≥0 := ⟨3 * ME * |c| * Mφ, by positivity⟩
  have hFbound : ∀ᶠ j : ℕ in atTop,
      eLpNorm (F j) r μ ≤ C₁ • eLpNorm (Δ j) r μ := by
    filter_upwards [hEdiff_bound] with j hj
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (hFmeas j) ?_ r
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    change ‖F j x‖₊ ≤ C₁ * ‖Δ j x‖₊
    have hEj : ‖Ej j x‖ ≤ 3 * ME := by
      have hdiff := hj x hx
      calc
        ‖Ej j x‖ = ‖(Ej j x - E x) + E x‖ := by rw [sub_add_cancel]
        _ ≤ ‖Ej j x - E x‖ + ‖E x‖ := norm_add_le _ _
        _ ≤ 2 * ME + ME := add_le_add hdiff (hME x hx)
        _ = 3 * ME := by ring
    have hφx : |φ x| ≤ Mφ := by simpa [Real.norm_eq_abs] using hMφ x hx
    have hcoef : |c * φ x| ≤ |c| * Mφ := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hφx (abs_nonneg c)
    have hreal : ‖F j x‖ ≤ 3 * ME * |c| * Mφ * ‖Δ j x‖ := by
      dsimp [F, Δ]
      rw [norm_smul, norm_smul, Real.norm_eq_abs]
      calc
        |Ej j x| * (|c * φ x| * ‖gradient (Wj j) x.q - gradient W x.q‖) ≤
            (3 * ME) * (|c| * Mφ * ‖gradient (Wj j) x.q - gradient W x.q‖) := by
          calc
            _ ≤ (3 * ME) * (|c * φ x| * ‖gradient (Wj j) x.q - gradient W x.q‖) :=
              mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hEj)
                (mul_nonneg (abs_nonneg _) (norm_nonneg _))
            _ ≤ (3 * ME) * (|c| * Mφ * ‖gradient (Wj j) x.q - gradient W x.q‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)) (by positivity)
        _ = 3 * ME * |c| * Mφ * ‖gradient (Wj j) x.q - gradient W x.q‖ := by ring
    exact_mod_cast hreal
  have hΔconv : Tendsto (fun j : ℕ => eLpNorm (Δ j) r μ) atTop (𝓝 0) := by
    simpa [Δ, μ, S] using hgrad r hr hrTop
  have hFscale : Tendsto
      (fun j : ℕ => (C₁ : ℝ≥0∞) * eLpNorm (Δ j) r μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (ENNReal.Tendsto.const_mul hΔconv
        (Or.inr ENNReal.coe_ne_top))
  have hFconv : Tendsto (fun j : ℕ => eLpNorm (F j) r μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hFscale
      (Filter.Eventually.of_forall fun _ => bot_le)
    simpa [ENNReal.smul_def] using hFbound
  have hHpoint (x : Phase d) (hx : x ∈ S) :
      Tendsto (fun j : ℕ => H j x) atTop (𝓝 0) := by
    have hq : x.q ∈ Phase.q '' tsupport φ := by
      exact ⟨x, by simpa [S] using hx, rfl⟩
    have hWjx := hval.tendsto_at hq
    have hEjx : Tendsto (fun j : ℕ => Ej j x) atTop (𝓝 (E x)) := by
      have hc : Continuous (fun y : ℝ => Real.exp
          (sign.exponent * (y + ‖x.p‖ ^ 2 / 2) / ε)) := by fun_prop
      simpa [Ej, E, ham, Function.comp_def] using hc.continuousAt.tendsto.comp hWjx
    have hc : Continuous (fun y : ℝ => (y - E x) • B x) := by fun_prop
    simpa [H, Function.comp_def] using hc.continuousAt.tendsto.comp hEjx
  have hHlim : ∀ᵐ x ∂μ, Tendsto (fun j : ℕ => H j x) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    exact hHpoint x hx
  let C₂ : ℝ≥0 := ⟨2 * ME, by positivity⟩
  have hHdom : ∀ᶠ j : ℕ in atTop, ∀ᵐ x ∂μ,
      ‖H j x - 0‖ₑ ≤ C₂ * ‖B x‖ₑ := by
    filter_upwards [hEdiff_bound] with j hj
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    have hreal : ‖H j x‖ ≤ (C₂ : ℝ) * ‖B x‖ := by
      dsimp [H]
      rw [norm_smul]
      have hC₂ : (C₂ : ℝ) = 2 * ME := by rfl
      rw [hC₂]
      exact mul_le_mul (hj x hx) (le_rfl) (norm_nonneg _) (by positivity)
    have hbound : ‖H j x‖ₑ ≤ C₂ * ‖B x‖ₑ := by
      rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm]
      exact_mod_cast hreal
    simpa only [sub_zero] using hbound
  have hHconv : Tendsto (fun j : ℕ => eLpNorm (H j) r μ) atTop (𝓝 0) := by
    have h := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto
      (m := μ) (l := atTop) (q := r) (by exact ne_top_of_lt hrTop)
      (Filter.Eventually.of_forall (fun j => hHmeas j)) (hBmem hr hrTop)
      (C := C₂) hHdom hHlim
    convert h using 1
    funext j
    congr 1
    funext x
    simp
  have hlocal : Tendsto
      (fun j : ℕ => eLpNorm
        (fun x => GKEK.gradQ
          (fun z => GKEK.GibbsWeightedPhaseTest (Wj j) ε sign φ z.2) (0, x) - G x)
        r μ) atTop (𝓝 0) := by
    have hdecomp (j : ℕ) (x : Phase d) :
        GKEK.gradQ
          (fun z => GKEK.GibbsWeightedPhaseTest (Wj j) ε sign φ z.2) (0, x) - G x =
          F j x + H j x := by
      rw [hFjformula]
      dsimp [F, H, Δ, G, B]
      rw [show gradient (Wj j) x.q =
        (gradient (Wj j) x.q - gradient W x.q) + gradient W x.q by abel]
      module
    have hsum : Tendsto
        (fun j : ℕ => eLpNorm (F j) r μ + eLpNorm (H j) r μ) atTop (𝓝 0) :=
      by simpa using hFconv.add hHconv
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    · intro j
      positivity
    · intro j
      calc
        eLpNorm (fun x =>
          GKEK.gradQ
            (fun z => GKEK.GibbsWeightedPhaseTest (Wj j) ε sign φ z.2) (0, x) - G x) r μ =
            eLpNorm (F j + H j) r μ := by
              congr 1
              funext x
              exact hdecomp j x
        _ ≤ eLpNorm (F j) r μ + eLpNorm (H j) r μ := eLpNorm_add_le hr
  have hglobal (j : ℕ) :
      eLpNorm
        (fun x => GKEK.gradQ
          (fun z => GKEK.GibbsWeightedPhaseTest (Wj j) ε sign φ z.2) (0, x) - G x)
        r volume =
      eLpNorm
        (fun x => GKEK.gradQ
          (fun z => GKEK.GibbsWeightedPhaseTest (Wj j) ε sign φ z.2) (0, x) - G x)
        r μ := by
    let D : Phase d → Pos d := fun x =>
      GKEK.gradQ
        (fun z => GKEK.GibbsWeightedPhaseTest (Wj j) ε sign φ z.2) (0, x) - G x
    have hDind : D = S.indicator D := by
      funext x
      by_cases hx : x ∈ S
      · simp [hx]
      · simp [D, hx, hFjzero j hx, hGzero hx]
    have hDfunction :
        (fun x => GKEK.gradQ
          (fun z => GKEK.GibbsWeightedPhaseTest (Wj j) ε sign φ z.2) (0, x) - G x) =
          S.indicator D := by
      calc
        (fun x => GKEK.gradQ
            (fun z => GKEK.GibbsWeightedPhaseTest (Wj j) ε sign φ z.2) (0, x) - G x) = D := rfl
        _ = S.indicator D := hDind
    calc
      eLpNorm (fun x => GKEK.gradQ
          (fun z => GKEK.GibbsWeightedPhaseTest (Wj j) ε sign φ z.2) (0, x) - G x)
          r volume = eLpNorm (S.indicator D) r volume := by rw [hDfunction]
      _ = eLpNorm D r (volume.restrict S) :=
        eLpNorm_indicator_eq_eLpNorm_restrict hS.measurableSet.nullMeasurableSet
      _ = eLpNorm (fun x => GKEK.gradQ
          (fun z => GKEK.GibbsWeightedPhaseTest (Wj j) ε sign φ z.2) (0, x) - G x)
          r μ := by rfl
  refine hlocal.congr' ?_
  filter_upwards [] with j
  exact (hglobal j).symm

end GKEK.Internal.Cauchy

end
