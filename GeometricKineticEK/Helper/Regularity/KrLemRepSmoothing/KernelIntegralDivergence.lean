/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.Defs
public import GeometricKineticEK.Helper.Regularity.KrLemRepSmoothing.WeightedKernelDerivative

/-! # Momentum divergence of a kernel integral -/

@[expose] public section

open MeasureTheory
open InnerProductSpace
open scoped ContDiff

namespace GKEK.Internal.Regularity

private theorem krLemRepSmoothingKernelDivergence_phaseMkContDiff
    {d : ℕ} : ContDiff ℝ ∞ (fun z : GKEK.Pos d × GKEK.Pos d =>
      GKEK.Phase.mk z.1 z.2) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  change ContDiff ℝ ∞ (e.symm : GKEK.Pos d × GKEK.Pos d → GKEK.Phase d)
  exact e.symm.contDiff

private theorem krLemRepSmoothingKernelDivergence_phaseMkLeftContDiff
    {d : ℕ} (q : GKEK.Pos d) :
    ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk q p) := by
  change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (q, p))
  exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)

private theorem krLemRepSmoothingKernelDivergence_coordinate_integrable
    {d : ℕ} (F : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hF : Integrable F) (i : Fin d) :
    Integrable (fun w => (F w).ofLp i) := by
  let F₀ : ℝ × GKEK.Phase d → GKEK.Pos d := hF.aestronglyMeasurable.mk F
  have hF₀meas : Measurable F₀ := hF.aestronglyMeasurable.measurable_mk
  have hcoordMeas : Measurable (fun w => (F₀ w).ofLp i) := by
    dsimp [F₀]
    fun_prop
  have hcoordAE : (fun w => (F w).ofLp i) =ᵐ[volume]
      (fun w => (F₀ w).ofLp i) := by
    filter_upwards [hF.aestronglyMeasurable.ae_eq_mk] with w hw
    rw [hw]
  apply Integrable.mono' hF.norm
    (hcoordMeas.aestronglyMeasurable.congr hcoordAE.symm)
  filter_upwards with w
  exact PiLp.norm_apply_le (F w) i

private theorem krLemRepSmoothingKernelDivergence_coordinate_compact
    {d : ℕ} (F : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hFc : HasCompactSupport F) (i : Fin d) :
    HasCompactSupport (fun w => (F w).ofLp i) := by
  apply HasCompactSupport.of_support_subset_isCompact hFc
  intro w hw
  apply subset_closure
  apply Function.mem_support.mpr
  intro hzero
  apply hw
  simp [hzero]

/-- **The smoothing step in the proof of the whole-space retarded representation** (representation
smoothing). The momentum divergence of an integral against a smooth scalar kernel is the integral of
the kernel momentum gradient paired with the vector data. -/
theorem momentum_divergence_kernel_integral {d : ℕ}
    (F : ℝ × GKEK.Phase d → GKEK.Pos d) (hF : Integrable F)
    (hFc : HasCompactSupport F)
    (k : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) → ℝ)
    (hk : ContDiff ℝ 1 (Function.uncurry k)) (z : ℝ × GKEK.Phase d) :
    let H : ℝ × GKEK.Phase d → GKEK.Pos d :=
      fun x => ∫ w, k x w • F w ∂volume
    let g : ℝ × GKEK.Phase d → GKEK.Pos d :=
      fun w => GKEK.gradP (fun x => k x w) z
    Integrable (fun w => inner ℝ (F w) (g w)) volume ∧
      (∑ i : Fin d, fderiv ℝ
        (fun p : GKEK.Pos d => H (z.1, GKEK.Phase.mk z.2.q p) i) z.2.p
        (EuclideanSpace.single i 1)) =
        ∫ w, inner ℝ (F w) (g w) ∂volume := by
  classical
  let H : ℝ × GKEK.Phase d → GKEK.Pos d :=
    fun x => ∫ w, k x w • F w ∂volume
  let g : ℝ × GKEK.Phase d → GKEK.Pos d :=
    fun w => GKEK.gradP (fun x => k x w) z
  let K : Set (ℝ × GKEK.Phase d) := tsupport F
  have hKcompact : IsCompact K := by
    change IsCompact (tsupport F)
    exact hFc
  have hKmeas : MeasurableSet K := (isClosed_tsupport F).measurableSet
  have hFzero : ∀ w, w ∉ K → F w = 0 := by
    intro w hw
    by_contra hne
    exact hw (subset_closure (Function.mem_support.mpr hne))
  have hcoordResult : ∀ i : Fin d,
      Integrable (fun w => (F w).ofLp i * (g w).ofLp i) ∧
        fderiv ℝ (fun p : GKEK.Pos d =>
          H (z.1, GKEK.Phase.mk z.2.q p) i) z.2.p (EuclideanSpace.single i 1) =
          ∫ w, (F w).ofLp i * (g w).ofLp i ∂volume := by
    intro i
    let fi : ℝ × GKEK.Phase d → ℝ := fun w => (F w).ofLp i
    let ki : GKEK.Pos d → (ℝ × GKEK.Phase d) → ℝ :=
      fun p w => k (z.1, GKEK.Phase.mk z.2.q p) w
    have hfi : Integrable fi volume :=
      krLemRepSmoothingKernelDivergence_coordinate_integrable F hF i
    have hfci : HasCompactSupport fi :=
      krLemRepSmoothingKernelDivergence_coordinate_compact F hFc i
    have hki : ContDiff ℝ 1 (Function.uncurry ki) := by
      have hp : ContDiff ℝ 1
          (fun x : GKEK.Pos d × (ℝ × GKEK.Phase d) =>
            GKEK.Phase.mk z.2.q x.1) := by
        exact (krLemRepSmoothingKernelDivergence_phaseMkLeftContDiff z.2.q).of_le
          (by norm_num) |>.comp contDiff_fst
      have hfirst : ContDiff ℝ 1
          (fun x : GKEK.Pos d × (ℝ × GKEK.Phase d) =>
            (z.1, GKEK.Phase.mk z.2.q x.1)) := contDiff_const.prodMk hp
      have hmap : ContDiff ℝ 1
          (fun x : GKEK.Pos d × (ℝ × GKEK.Phase d) =>
            ((z.1, GKEK.Phase.mk z.2.q x.1), x.2)) := hfirst.prodMk contDiff_snd
      change ContDiff ℝ 1
        (Function.uncurry k ∘ fun x : GKEK.Pos d × (ℝ × GKEK.Phase d) =>
          ((z.1, GKEK.Phase.mk z.2.q x.1), x.2))
      exact hk.comp hmap
    let D : (ℝ × GKEK.Phase d) → (GKEK.Pos d →L[ℝ] ℝ) :=
      fun w => fi w • fderiv ℝ (fun p => ki p w) z.2.p
    have hderiv := GKEK.Internal.Regularity.hasFDerivAt_weighted_kernel_integral
      fi hfi hfci ki hki z.2.p
    have hD : Integrable D volume := hderiv.1
    have hDderiv : HasFDerivAt
        (fun p : GKEK.Pos d => ∫ w, fi w * ki p w ∂volume)
        (∫ w, D w ∂volume) z.2.p := hderiv.2
    have hgradCoord (w : ℝ × GKEK.Phase d) :
        fderiv ℝ (fun p : GKEK.Pos d => ki p w) z.2.p
          (EuclideanSpace.single i 1) = (g w).ofLp i := by
      change fderiv ℝ (fun p : GKEK.Pos d =>
        k (z.1, GKEK.Phase.mk z.2.q p) w) z.2.p
          (EuclideanSpace.single i 1) =
        (GKEK.gradP (fun x => k x w) z).ofLp i
      have hgradient := inner_gradient_left
        (f := fun p : GKEK.Pos d => k (z.1, GKEK.Phase.mk z.2.q p) w)
        (x := z.2.p) (y := EuclideanSpace.single i 1)
      calc
        _ = inner ℝ
            (gradient (fun p : GKEK.Pos d => k (z.1, GKEK.Phase.mk z.2.q p) w)
              z.2.p) (EuclideanSpace.single i 1) := hgradient.symm
        _ = _ := by
          change inner ℝ
              (gradient (fun p : GKEK.Pos d => k (z.1, GKEK.Phase.mk z.2.q p) w)
                z.2.p) (EuclideanSpace.single i 1) =
            (gradient (fun p : GKEK.Pos d => k (z.1, GKEK.Phase.mk z.2.q p) w)
              z.2.p).ofLp i
          rw [EuclideanSpace.inner_single_right]
          simp
    have hprodInt : Integrable (fun w => fi w * (g w).ofLp i) volume := by
      let eval : (GKEK.Pos d →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ (E' := GKEK.Pos d) ℝ (EuclideanSpace.single i 1)
      have hEvalInt : Integrable
          (fun w => eval (D w)) volume := eval.integrable_comp hD
      have heq : (fun w =>
          eval (D w)) =
          (fun w => fi w * (g w).ofLp i) := by
        funext w
        simp [eval, D, hgradCoord w, smul_eq_mul]
      exact heq ▸ hEvalInt
    have hkernelInt (p : GKEK.Pos d) :
        Integrable (fun w => ki p w • F w) volume := by
      have hkernelContinuous : Continuous (ki p) := by
        have hmap : Continuous
            (fun w : ℝ × GKEK.Phase d => ((z.1, GKEK.Phase.mk z.2.q p), w)) := by
          fun_prop
        exact hk.continuous.comp hmap
      obtain ⟨C, hC⟩ := hKcompact.bddAbove_image
        hkernelContinuous.norm.continuousOn
      let a : ℝ × GKEK.Phase d → ℝ := fun w => if w ∈ K then ki p w else 0
      have haMeas : Measurable a := by
        dsimp [a]
        exact Measurable.ite hKmeas hkernelContinuous.measurable measurable_const
      have haBound : ∀ w, ‖a w‖ ≤ max C 0 := by
        intro w
        by_cases hw : w ∈ K
        · simpa [a, hw] using (hC ⟨w, hw, rfl⟩).trans (le_max_left C 0)
        · simp [a, hw]
      have hbounded := hF.bdd_smul (max C 0) haMeas.aestronglyMeasurable
        (Filter.Eventually.of_forall haBound)
      have heq : (fun w => ki p w • F w) = (fun w => a w • F w) := by
        funext w
        by_cases hw : w ∈ K
        · simp [a, hw]
        · simp [a, hw, hFzero w hw]
      exact heq ▸ hbounded
    have hcoordIntegral (p : GKEK.Pos d) :
        (H (z.1, GKEK.Phase.mk z.2.q p)).ofLp i =
          ∫ w, fi w * ki p w ∂volume := by
      let L : GKEK.Pos d →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
      calc
        (H (z.1, GKEK.Phase.mk z.2.q p)).ofLp i =
            L (∫ w, ki p w • F w ∂volume) := by
              simp [H, ki, L, PiLp.proj_apply]
        _ = ∫ w, L (ki p w • F w) ∂volume :=
              (L.integral_comp_comm (hkernelInt p)).symm
        _ = ∫ w, fi w * ki p w ∂volume := by
              apply integral_congr_ae
              filter_upwards with w
              simp [L, fi, PiLp.proj_apply, smul_eq_mul]
              ring
    have hfun :
        (fun p : GKEK.Pos d => (H (z.1, GKEK.Phase.mk z.2.q p)).ofLp i) =
          (fun p => ∫ w, fi w * ki p w ∂volume) := by
      funext p
      exact hcoordIntegral p
    have hfd : fderiv ℝ
        (fun p : GKEK.Pos d =>
          (H (z.1, GKEK.Phase.mk z.2.q p)).ofLp i) z.2.p =
        ∫ w, D w ∂volume := by
      calc
        _ = fderiv ℝ (fun p : GKEK.Pos d => ∫ w, fi w * ki p w ∂volume) z.2.p := by
              congr 1
        _ = _ := hDderiv.fderiv
    have hEval := ContinuousLinearMap.integral_apply hD (EuclideanSpace.single i 1)
    have hcomponent :
        (fderiv ℝ (fun p : GKEK.Pos d =>
          H (z.1, GKEK.Phase.mk z.2.q p) i) z.2.p) (EuclideanSpace.single i 1) =
          ∫ w, fi w * (g w).ofLp i ∂volume := by
      calc
        _ = (∫ w, D w ∂volume) (EuclideanSpace.single i 1) := by
              rw [hfd]
        _ = ∫ w, D w (EuclideanSpace.single i 1) ∂volume := hEval
        _ = ∫ w, fi w * (g w).ofLp i ∂volume := by
              apply integral_congr_ae
              filter_upwards with w
              simp [D, hgradCoord w, smul_eq_mul]
    exact ⟨hprodInt, hcomponent⟩
  have hinnerInt : Integrable (fun w => inner ℝ (F w) (g w)) volume := by
    have hsum : Integrable (fun w => ∑ i : Fin d,
        (F w).ofLp i * (g w).ofLp i) volume := by
      apply integrable_finsetSum Finset.univ
      intro i hi
      exact (hcoordResult i).1
    apply hsum.congr
    filter_upwards with w
    rw [PiLp.inner_apply]
    simp [mul_comm]
  refine ⟨hinnerInt, ?_⟩
  calc
    (∑ i : Fin d, fderiv ℝ
        (fun p : GKEK.Pos d => H (z.1, GKEK.Phase.mk z.2.q p) i) z.2.p
        (EuclideanSpace.single i 1)) =
      ∑ i : Fin d, ∫ w, (F w).ofLp i * (g w).ofLp i ∂volume := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (hcoordResult i).2
    _ = ∫ w, ∑ i : Fin d, (F w).ofLp i * (g w).ofLp i ∂volume := by
        symm
        exact integral_finsetSum Finset.univ (fun i hi => (hcoordResult i).1)
    _ = ∫ w, inner ℝ (F w) (g w) ∂volume := by
        apply integral_congr_ae
        filter_upwards with w
        rw [PiLp.inner_apply]
        simp [mul_comm]

end GKEK.Internal.Regularity
