/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsConvergence.SmoothPositionIbp
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Weak position gradient under uniform and local `L¹` convergence
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cauchy

private def weakPositionLimitDirection {d : ℕ} (i : Fin d) : GKEK.Phase d :=
  GKEK.Phase.mk (EuclideanSpace.single i 1) 0

private theorem weakPositionLimit_gradQ_coord_eq_fderiv {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ 1 φ) (i : Fin d) (x : GKEK.Phase d) :
    GKEK.gradQ (fun z => φ z.2) (0, x) i =
      fderiv ℝ φ x (weakPositionLimitDirection i) := by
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
      (fun t : ℝ => φ (x + t • weakPositionLimitDirection i))
      (fderiv ℝ φ x (weakPositionLimitDirection i)) 0 :=
    hφDiff.hasFDerivAt.hasLineDerivAt (weakPositionLimitDirection i)
  have hphaseCoord (t : ℝ) :
      GKEK.Phase.mk (x.q + t • e) x.p = x + t • weakPositionLimitDirection i := by
    apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
    apply Prod.ext <;>
      simp [weakPositionLimitDirection, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
        WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hfun : (fun t : ℝ => qslice (x.q + t • e)) =
      (fun t => φ (x + t • weakPositionLimitDirection i)) := by
    funext t
    exact congrArg φ (hphaseCoord t)
  change gradient qslice x.q i = fderiv ℝ φ x (weakPositionLimitDirection i)
  rw [show gradient qslice x.q i = fderiv ℝ qslice x.q e by
    calc
      gradient qslice x.q i = inner ℝ (gradient qslice x.q) e := by
        rw [EuclideanSpace.inner_single_right]
        simp
      _ = fderiv ℝ qslice x.q e := inner_gradient_left]
  calc
    fderiv ℝ qslice x.q e = deriv (fun t : ℝ => qslice (x.q + t • e)) 0 :=
      hcoord.deriv.symm
    _ = deriv (fun t : ℝ => φ (x + t • weakPositionLimitDirection i)) 0 := by rw [hfun]
    _ = fderiv ℝ φ x (weakPositionLimitDirection i) := hphaseLine.deriv

private theorem weakPositionLimit_gradQ_coord_continuous {d : ℕ}
    (f : GKEK.Phase d → ℝ) (hf : ContDiff ℝ 1 f) (i : Fin d) :
    Continuous (fun x => GKEK.gradQ (fun z => f z.2) (0, x) i) := by
  let v := weakPositionLimitDirection i
  have hF : ContDiff ℝ 0 (fun y : GKEK.Phase d × GKEK.Phase d =>
      fderiv ℝ f y.1 y.2) := hf.contDiff_fderiv_apply (m := 0) (by norm_num)
  have hmap : ContDiff ℝ 0 (fun x : GKEK.Phase d => (x, v)) := by fun_prop
  have hcomp : ContDiff ℝ 0 (fun x : GKEK.Phase d => fderiv ℝ f x v) := by
    simpa [Function.comp_def] using hF.comp hmap
  have hcoord := weakPositionLimit_gradQ_coord_eq_fderiv f hf i
  simpa [v, hcoord] using hcomp.continuous

private theorem weakPositionLimit_gradQ_coord_tsupport_subset {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    tsupport (fun x => GKEK.gradQ (fun z => φ z.2) (0, x) i) ⊆ tsupport φ := by
  have hcoord : (fun x => GKEK.gradQ (fun z => φ z.2) (0, x) i) =
      (fun x => fderiv ℝ φ x (weakPositionLimitDirection i)) := by
    funext x
    exact weakPositionLimit_gradQ_coord_eq_fderiv φ (hφ.1.of_le (by norm_num)) i x
  rw [hcoord]
  exact tsupport_fderiv_apply_subset ℝ (weakPositionLimitDirection i)

private theorem weakPositionLimit_gradQ_coord_hasCompactSupport {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    HasCompactSupport (fun x => GKEK.gradQ (fun z => φ z.2) (0, x) i) := by
  have hsupport := weakPositionLimit_gradQ_coord_tsupport_subset φ hφ i
  exact hφ.2.of_isClosed_subset (isClosed_tsupport _) hsupport

private theorem weakPositionLimit_uniformError_tendsto {d : ℕ}
    (f : ℕ → GKEK.Phase d → ℝ) (g : GKEK.Phase d → ℝ)
    (hf : ∀ᶠ n : ℕ in atTop, Continuous (f n)) (hg : Continuous g)
    (hfg : UniformlyConverges f g) :
    Tendsto (fun n => eLpNorm (fun x => f n x - g x) ∞ volume) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact (not_lt_of_ge (bot_le : (0 : ℝ≥0∞) ≤ a) ha).elim
  · intro a ha
    by_cases haTop : a = (∞ : ℝ≥0∞)
    · have hevent := hfg 1 (by norm_num)
      filter_upwards [hevent, hf] with n hn hfn
      have hSM : AEStronglyMeasurable (fun x => f n x - g x) volume :=
        (hfn.sub hg).aestronglyMeasurable
      have hbound : ∀ᵐ x ∂volume, ‖f n x - g x‖ ≤ 1 := by
        filter_upwards [] with x
        simpa [Real.norm_eq_abs] using (hn x).le
      rw [eLpNorm_exponent_top hSM]
      have hlt : ENNReal.ofReal (1 : ℝ) < a := by simp [haTop]
      exact (eLpNormEssSup_le_of_ae_bound hbound).trans_lt hlt
    · have haReal : 0 < a.toReal := ENNReal.toReal_pos (ne_of_gt ha) haTop
      let η : ℝ := a.toReal / 2
      have hη : 0 < η := by dsimp [η]; linarith
      have hevent := hfg η hη
      filter_upwards [hevent, hf] with n hn hfn
      have hSM : AEStronglyMeasurable (fun x => f n x - g x) volume :=
        (hfn.sub hg).aestronglyMeasurable
      have hbound : ∀ᵐ x ∂volume, ‖f n x - g x‖ ≤ η := by
        filter_upwards [] with x
        simpa [Real.norm_eq_abs] using (hn x).le
      have hess : eLpNorm (fun x => f n x - g x) ∞ volume ≤ ENNReal.ofReal η := by
        rw [eLpNorm_exponent_top hSM]
        exact eLpNormEssSup_le_of_ae_bound hbound
      have hηa : ENNReal.ofReal η < a := by
        have haeq : ENNReal.ofReal a.toReal = a := ENNReal.ofReal_toReal haTop
        rw [← haeq]
        exact (ENNReal.ofReal_lt_ofReal_iff haReal).2 (by dsimp [η]; linarith)
      exact lt_of_le_of_lt hess hηa

private theorem weakPositionLimit_uniformProduct_tendsto {d : ℕ}
    (f : ℕ → GKEK.Phase d → ℝ) (g χ : GKEK.Phase d → ℝ)
    (hf : ∀ᶠ n : ℕ in atTop, Continuous (f n)) (hg : Continuous g)
    (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hfg : UniformlyConverges f g) :
    Tendsto (fun n => eLpNorm (fun x => (f n x - g x) * χ x) 1 volume)
      atTop (𝓝 0) := by
  have hχ1 : MemLp χ 1 volume := hχ.memLp_of_hasCompactSupport hχc (μ := volume)
  let C : ℝ≥0∞ := eLpNorm χ 1 volume
  have hCtop : C < (∞ : ℝ≥0∞) := hχ1.eLpNorm_lt_top
  have herror := weakPositionLimit_uniformError_tendsto f g hf hg hfg
  have hupper : Tendsto
      (fun n => eLpNorm (fun x => f n x - g x) (∞ : ℝ≥0∞) volume * C) atTop (𝓝 0) := by
    simpa [C, Function.comp_def] using
      ((ENNReal.continuous_mul_const hCtop.ne).tendsto (0 : ℝ≥0∞)).comp herror
  have hχsm : AEStronglyMeasurable χ volume := hχ.aestronglyMeasurable
  have hmul : ∀ᶠ n : ℕ in atTop,
      eLpNorm (fun x => (f n x - g x) * χ x) 1 volume ≤
        eLpNorm (fun x => f n x - g x) (∞ : ℝ≥0∞) volume * C := by
    filter_upwards [hf] with n hfn
    have herr : AEStronglyMeasurable (fun x => f n x - g x) volume :=
      (hfn.sub hg).aestronglyMeasurable
    have hproduct := eLpNorm_le_eLpNorm_mul_eLpNorm
      (b := fun a b : ℝ => a * b) (p := (⊤ : ℝ≥0∞))
      (q := (1 : ℝ≥0∞)) (r := (1 : ℝ≥0∞)) (c := 1) continuous_mul herr hχsm
      (Filter.Eventually.of_forall fun x => by simp)
    simpa [C, mul_assoc] using hproduct
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun n =>
      (bot_le : (0 : ℝ≥0∞) ≤ eLpNorm (fun x => (f n x - g x) * χ x) 1 volume)) hmul

private theorem weakPositionLimit_vectorProduct_tendsto {d : ℕ}
    (A : ℕ → GKEK.Phase d → GKEK.Pos d) (G : GKEK.Phase d → GKEK.Pos d)
    (χ : GKEK.Phase d → ℝ) (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (i : Fin d)
    (hgrad : Tendsto
      (fun n => eLpNorm (fun x => A n x - G x) 1 volume) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => (A n x - G x) i * χ x) 1 volume)
      atTop (𝓝 0) := by
  have hχtop : MemLp χ (⊤ : ℝ≥0∞) volume :=
    Continuous.memLp_top_of_hasCompactSupport hχ hχc volume
  let C : ℝ≥0∞ := eLpNorm χ (⊤ : ℝ≥0∞) volume
  have hCtop : C < (⊤ : ℝ≥0∞) := hχtop.eLpNorm_lt_top
  have hupper : Tendsto
      (fun n => eLpNorm (fun x => A n x - G x) 1 volume * C) atTop (𝓝 0) := by
    simpa [C, Function.comp_def] using
      ((ENNReal.continuous_mul_const hCtop.ne).tendsto (0 : ℝ≥0∞)).comp hgrad
  have hfinite : ∀ᶠ n : ℕ in atTop,
      eLpNorm (fun x => A n x - G x) 1 volume < (⊤ : ℝ≥0∞) := by
    filter_upwards [hgrad.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))]
      with n hn
    exact lt_trans hn (by norm_num : (1 : ℝ≥0∞) < (⊤ : ℝ≥0∞))
  let π : GKEK.Pos d →L[ℝ] ℝ :=
    PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin d => ℝ) i
  have hcoordMeas : ∀ᶠ n : ℕ in atTop,
      AEStronglyMeasurable (fun x => (A n x - G x) i) volume := by
    filter_upwards [hfinite] with n hn
    have hmeas : AEStronglyMeasurable (fun x => A n x - G x) volume :=
      aestronglyMeasurable_of_eLpNorm_ne_top (ne_of_lt hn)
    have hcomp := π.continuous.comp_aestronglyMeasurable hmeas
    simpa [π, PiLp.proj_apply] using hcomp
  have hcoordLe : ∀ᶠ n : ℕ in atTop,
      eLpNorm (fun x => (A n x - G x) i) 1 volume ≤
        eLpNorm (fun x => A n x - G x) 1 volume := by
    filter_upwards [hcoordMeas] with n hn
    apply eLpNorm_mono_ae hn
    filter_upwards [] with x
    exact PiLp.norm_apply_le (p := (2 : ℝ≥0∞))
      (β := fun _ : Fin d => ℝ) (A n x - G x) i
  have hχsm : AEStronglyMeasurable χ volume := hχ.aestronglyMeasurable
  have hmul : ∀ᶠ n : ℕ in atTop,
      eLpNorm (fun x => (A n x - G x) i * χ x) 1 volume ≤
        eLpNorm (fun x => (A n x - G x) i) 1 volume * C := by
    filter_upwards [hcoordMeas] with n hn
    have hproduct := eLpNorm_le_eLpNorm_mul_eLpNorm
      (b := fun a b : ℝ => a * b) (p := (1 : ℝ≥0∞))
      (q := (⊤ : ℝ≥0∞)) (r := (1 : ℝ≥0∞)) (c := 1)
      continuous_mul hn hχsm (Filter.Eventually.of_forall fun x => by simp)
    simpa [C, mul_assoc] using hproduct
  have hmul' : ∀ᶠ n : ℕ in atTop,
      eLpNorm (fun x => (A n x - G x) i * χ x) 1 volume ≤
        eLpNorm (fun x => A n x - G x) 1 volume * C := by
    filter_upwards [hmul, hcoordLe] with n hn hm
    exact hn.trans (mul_le_mul_of_nonneg_right hm bot_le)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun n =>
      (bot_le : (0 : ℝ≥0∞) ≤ eLpNorm (fun x => (A n x - G x) i * χ x) 1 volume)) hmul'

/-- A step in the proof of item (item:weighted-tests-convergence): a uniform limit of smooth
functions whose position gradients converge in global `L¹` has the indicated local weak position
gradient. -/
theorem hasWeakPositionGradientOn_of_uniform_limit {d : ℕ}
    (D : Set (GKEK.Phase d)) (wj : ℕ → GKEK.Phase d → ℝ)
    (w : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (hG : LocallyIntegrable G volume)
    (hsmooth : ∀ᶠ j : ℕ in atTop, ContDiff ℝ 1 (wj j))
    (hval : UniformlyConverges wj w)
    (hgrad : Tendsto
      (fun j : ℕ => eLpNorm
        (fun x => GKEK.gradQ (fun z => wj j z.2) (0, x) - G x) 1 volume)
      atTop (𝓝 0)) :
    GKEK.Internal.Cauchy.HasWeakPositionGradientOn D w G := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsmooth
  let wTail : ℕ → GKEK.Phase d → ℝ := fun j => if j < N then wj N else wj j
  have hTailSmooth : ∀ j, ContDiff ℝ 1 (wTail j) := by
    intro j
    by_cases hj : j < N
    · simpa [wTail, hj] using hN N (le_refl N)
    · simpa [wTail, hj] using hN j (le_of_not_gt hj)
  have hTailUniform : TendstoUniformly wTail w atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro η hη
    filter_upwards [hval η hη, Filter.eventually_atTop.2 ⟨N, fun j hj => hj⟩]
      with j hjval hjN x
    have hEq : wTail j x = wj j x := by simp [wTail, not_lt.mpr hjN]
    simpa [Real.dist_eq, dist_comm, hEq] using hjval x
  have hwContinuous : Continuous w := by
    apply hTailUniform.continuous
    exact Filter.Frequently.of_forall fun j => (hTailSmooth j).continuous
  have hwLoc : LocallyIntegrableOn w D volume :=
    hwContinuous.locallyIntegrable.locallyIntegrableOn D
  have hGLoc : LocallyIntegrableOn G D volume := hG.locallyIntegrableOn D
  refine ⟨hwLoc, hGLoc, ?_⟩
  intro φ hφ hφsupport i
  let ψq : GKEK.Phase d → ℝ := fun x => GKEK.gradQ (fun z => φ z.2) (0, x) i
  have hψqCont : Continuous ψq := by
    simpa [ψq] using weakPositionLimit_gradQ_coord_continuous φ (hφ.1.of_le (by norm_num)) i
  have hψqCompact : HasCompactSupport ψq := by
    simpa [ψq] using weakPositionLimit_gradQ_coord_hasCompactSupport φ hφ i
  have hwjCont : ∀ᶠ j : ℕ in atTop, Continuous (wj j) :=
    hsmooth.mono fun j hj => hj.continuous
  let FL : ℕ → GKEK.Phase d → ℝ := fun j x => wj j x * ψq x
  let fL : GKEK.Phase d → ℝ := fun x => w x * ψq x
  have hLerr : Tendsto (fun j => eLpNorm (fun x => FL j x - fL x) 1 volume)
      atTop (𝓝 0) := by
    have h := weakPositionLimit_uniformProduct_tendsto wj w ψq hwjCont hwContinuous
      hψqCont hψqCompact hval
    simpa [FL, fL, ← sub_mul] using h
  have hLint : ∀ᶠ j : ℕ in atTop, Integrable (FL j) volume := by
    filter_upwards [hsmooth] with j hj
    have hcont : Continuous (fun x => wj j x * ψq x) := hj.continuous.mul hψqCont
    have hcompact : HasCompactSupport (fun x => wj j x * ψq x) := hψqCompact.mul_left
    simpa [FL] using hcont.integrable_of_hasCompactSupport hcompact
  have hwLI : LocallyIntegrable w volume := hwContinuous.locallyIntegrable
  have hfLint : Integrable fL volume := by
    have h := hwLI.integrable_smul_right_of_hasCompactSupport
      hψqCont hψqCompact
    simpa [fL, smul_eq_mul] using h
  have hLlim : Tendsto (fun j => ∫ x, FL j x ∂volume) atTop (𝓝 (∫ x, fL x ∂volume)) :=
    tendsto_integral_of_L1' fL hLint hLerr
  let A : ℕ → GKEK.Phase d → GKEK.Pos d := fun j x =>
    GKEK.gradQ (fun z => wj j z.2) (0, x)
  let FR : ℕ → GKEK.Phase d → ℝ := fun j x => A j x i * φ x
  let fR : GKEK.Phase d → ℝ := fun x => G x i * φ x
  have hACont : ∀ᶠ j : ℕ in atTop, Continuous (fun x => A j x i) := by
    filter_upwards [hsmooth] with j hj
    simpa [A] using weakPositionLimit_gradQ_coord_continuous (wj j) hj i
  have hRerr : Tendsto (fun j => eLpNorm (fun x => FR j x - fR x) 1 volume)
      atTop (𝓝 0) := by
    have h := weakPositionLimit_vectorProduct_tendsto A G φ hφ.1.continuous hφ.2 i (by
      simpa [A] using hgrad)
    simpa [FR, fR, ← sub_mul] using h
  have hRint : ∀ᶠ j : ℕ in atTop, Integrable (FR j) volume := by
    filter_upwards [hACont] with j hj
    have hcont : Continuous (fun x => A j x i * φ x) := hj.mul hφ.1.continuous
    have hcompact : HasCompactSupport (fun x => A j x i * φ x) := hφ.2.mul_left
    simpa [FR] using hcont.integrable_of_hasCompactSupport hcompact
  let π : GKEK.Pos d →L[ℝ] ℝ :=
    PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin d => ℝ) i
  have hGcoordLocOn : LocallyIntegrableOn (fun x => G x i) Set.univ volume := by
    have h := π.locallyIntegrableOn_comp (hG.locallyIntegrableOn Set.univ)
    simpa [Function.comp_def, π, PiLp.proj_apply] using h
  have hGcoordLoc : LocallyIntegrable (fun x => G x i) volume :=
    locallyIntegrableOn_univ.mp hGcoordLocOn
  have hfRint : Integrable fR volume := by
    have h := hGcoordLoc.integrable_smul_right_of_hasCompactSupport
      hφ.1.continuous hφ.2
    simpa [fR, smul_eq_mul] using h
  have hRlim : Tendsto (fun j => -∫ x, FR j x ∂volume)
      atTop (𝓝 (-∫ x, fR x ∂volume)) := by
    exact (tendsto_integral_of_L1' fR hRint hRerr).neg
  have hIBP : ∀ᶠ j : ℕ in atTop,
      (∫ x, FL j x ∂volume) = -∫ x, FR j x ∂volume := by
    filter_upwards [hsmooth] with j hj
    simpa [FL, FR, A, ψq] using
      GKEK.Internal.Cauchy.integral_mul_gradQ_eq_neg (wj j) φ hj hφ i
  have hseqEq : (fun j => ∫ x, FL j x ∂volume) =ᶠ[atTop]
      (fun j => -∫ x, FR j x ∂volume) := hIBP
  have hfull : (∫ x, fL x ∂volume) = -∫ x, fR x ∂volume := by
    exact tendsto_nhds_unique hLlim (Filter.Tendsto.congr' hseqEq.symm hRlim)
  have hψqSupport : tsupport ψq ⊆ tsupport φ := by
    simpa [ψq] using weakPositionLimit_gradQ_coord_tsupport_subset φ hφ i
  have hψzero : ∀ x, x ∉ D → ψq x = 0 := by
    intro x hxD
    apply image_eq_zero_of_notMem_tsupport
    intro hx
    exact hxD (hφsupport (hψqSupport hx))
  have hφzero : ∀ x, x ∉ D → φ x = 0 := by
    intro x hxD
    exact image_eq_zero_of_notMem_tsupport (fun hx => hxD (hφsupport hx))
  have hLset : (∫ x in D, w x * ψq x ∂volume) = ∫ x, fL x ∂volume := by
    rw [show (fun x => w x * ψq x) = fL by rfl]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (by
      intro x hxD
      simp [hψzero x hxD])
  have hRset : (∫ x in D, G x i * φ x ∂volume) = ∫ x, fR x ∂volume := by
    rw [show (fun x => G x i * φ x) = fR by rfl]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (by
      intro x hxD
      simp [hφzero x hxD])
  rw [hLset, hRset]
  exact hfull

end GKEK.Internal.Cauchy

end

