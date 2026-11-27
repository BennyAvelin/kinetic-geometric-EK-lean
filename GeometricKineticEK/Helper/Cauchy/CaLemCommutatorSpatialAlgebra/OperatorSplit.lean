/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseFDeriv
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseHessian

import TauCeti.Analysis.Calculus.Gradient

/-!
# Splitting the kinetic operator into drift, force and diffusion pairings
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Laplacian NNReal

namespace GKEK.Internal.Cauchy

private theorem phaseMkP_continuous {d : ℕ} (q : Pos d) :
    Continuous (fun p : Pos d => Phase.mk q p) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
  change Continuous (e.symm ∘ fun p : Pos d => (q, p))
  exact e.symm.continuous.comp (continuous_const.prodMk continuous_id)

private theorem phaseMkQ_continuous {d : ℕ} (p : Pos d) :
    Continuous (fun q : Pos d => Phase.mk q p) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
  change Continuous (e.symm ∘ fun q : Pos d => (q, p))
  exact e.symm.continuous.comp (continuous_id.prodMk continuous_const)

private theorem phaseGradP_eq_phaseP_gradient {d : ℕ} (g : Phase d → ℝ)
    (hg : ContDiff ℝ 1 g) (x : Phase d) :
    GKEK.gradP (fun z => g z.2) (0,x) = GKEK.Phase.p (gradient g x) := by
  have hinner (p : Pos d) :
      inner ℝ p (GKEK.gradP (fun z => g z.2) (0,x)) =
        inner ℝ (GKEK.Phase.p (gradient g x)) p := by
    have hsplit := phase_fderiv_eq_inner_gradQ_add_inner_gradP g hg x 0 p
    have hgrad : inner ℝ (gradient g x) (Phase.mk 0 p) =
        fderiv ℝ g x (Phase.mk 0 p) := inner_gradient_left
    calc
      inner ℝ p (GKEK.gradP (fun z => g z.2) (0,x)) =
          fderiv ℝ g x (Phase.mk 0 p) := by simpa using hsplit.symm
      _ = inner ℝ (gradient g x) (Phase.mk 0 p) := hgrad.symm
      _ = inner ℝ (GKEK.Phase.p (gradient g x)) p := by
        rw [WithLp.prod_inner_apply]
        simp [GKEK.Phase.mk, GKEK.Phase.p]
  let v := GKEK.gradP (fun z => g z.2) (0,x)
  let w := GKEK.Phase.p (gradient g x)
  have hinner' (p : Pos d) : inner ℝ p v = inner ℝ w p := by
    simpa [v, w] using hinner p
  have hself : inner ℝ (v - w) (v - w) = 0 := by
    simp only [inner_sub_left, inner_sub_right]
    have hv := hinner' v
    have hw := hinner' w
    have hsym := real_inner_comm v w
    nlinarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

private theorem phaseGradQ_eq_phaseQ_gradient {d : ℕ} (g : Phase d → ℝ)
    (hg : ContDiff ℝ 1 g) (x : Phase d) :
    GKEK.gradQ (fun z => g z.2) (0,x) = GKEK.Phase.q (gradient g x) := by
  have hinner (q : Pos d) :
      inner ℝ q (GKEK.gradQ (fun z => g z.2) (0,x)) =
        inner ℝ (GKEK.Phase.q (gradient g x)) q := by
    have hsplit := phase_fderiv_eq_inner_gradQ_add_inner_gradP g hg x q 0
    have hgrad : inner ℝ (gradient g x) (Phase.mk q 0) =
        fderiv ℝ g x (Phase.mk q 0) := inner_gradient_left
    calc
      inner ℝ q (GKEK.gradQ (fun z => g z.2) (0,x)) =
          fderiv ℝ g x (Phase.mk q 0) := by simpa using hsplit.symm
      _ = inner ℝ (gradient g x) (Phase.mk q 0) := hgrad.symm
      _ = inner ℝ (GKEK.Phase.q (gradient g x)) q := by
        rw [WithLp.prod_inner_apply]
        simp [GKEK.Phase.mk, GKEK.Phase.q]
  let v := GKEK.gradQ (fun z => g z.2) (0,x)
  let w := GKEK.Phase.q (gradient g x)
  have hinner' (q : Pos d) : inner ℝ q v = inner ℝ w q := by
    simpa [v, w] using hinner q
  have hself : inner ℝ (v - w) (v - w) = 0 := by
    simp only [inner_sub_left, inner_sub_right]
    have hv := hinner' v
    have hw := hinner' w
    have hsym := real_inner_comm v w
    nlinarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

private theorem continuous_phaseGradP {d : ℕ} (g : Phase d → ℝ)
    (hg : ContDiff ℝ 1 g) :
    Continuous (fun x => GKEK.gradP (fun z => g z.2) (0,x)) := by
  have hproj : Continuous (GKEK.Phase.p : Phase d → Pos d) := by
    change Continuous ((Prod.snd : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
    exact continuous_snd.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
  have heq : (fun x => GKEK.gradP (fun z => g z.2) (0,x)) =
      fun x => GKEK.Phase.p (gradient g x) := by
    funext x
    exact phaseGradP_eq_phaseP_gradient g hg x
  rw [heq]
  exact hproj.comp (hg.continuous_gradient (by norm_num))

private theorem continuous_phaseGradQ {d : ℕ} (g : Phase d → ℝ)
    (hg : ContDiff ℝ 1 g) :
    Continuous (fun x => GKEK.gradQ (fun z => g z.2) (0,x)) := by
  have hproj : Continuous (GKEK.Phase.q : Phase d → Pos d) := by
    change Continuous ((Prod.fst : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
    exact continuous_fst.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
  have heq : (fun x => GKEK.gradQ (fun z => g z.2) (0,x)) =
      fun x => GKEK.Phase.q (gradient g x) := by
    funext x
    exact phaseGradQ_eq_phaseQ_gradient g hg x
  rw [heq]
  exact hproj.comp (hg.continuous_gradient (by norm_num))

private theorem continuous_phaseLapP {d : ℕ} (g : Phase d → ℝ)
    (hg : ContDiff ℝ ∞ g) :
    Continuous (fun x => GKEK.lapP (fun z => g z.2) (0,x)) := by
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have hiter : Continuous (iteratedFDeriv ℝ 2 g) :=
    hg2.continuous_iteratedFDeriv (by norm_num)
  have heq : (fun x => GKEK.lapP (fun z => g z.2) (0,x)) =
      fun x => ∑ i : Fin d, iteratedFDeriv ℝ 2 g x
        ![Phase.mk 0 (EuclideanSpace.single i 1), Phase.mk 0 (EuclideanSpace.single i 1)] := by
    funext x
    exact lapP_eq_sum_iteratedFDeriv g hg2 x
  rw [heq]
  have hterm (i : Fin d) : Continuous (fun x =>
      iteratedFDeriv ℝ 2 g x
        ![Phase.mk 0 (EuclideanSpace.single i 1),
          Phase.mk 0 (EuclideanSpace.single i 1)]) := by
    let v : Fin 2 → Phase d :=
      ![Phase.mk 0 (EuclideanSpace.single i 1), Phase.mk 0 (EuclideanSpace.single i 1)]
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Phase d) ℝ v).continuous).comp hiter
  have hsum (s : Finset (Fin d)) : Continuous (fun x =>
      ∑ i ∈ s, iteratedFDeriv ℝ 2 g x
        ![Phase.mk 0 (EuclideanSpace.single i 1),
          Phase.mk 0 (EuclideanSpace.single i 1)]) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
        change Continuous (fun _ : Phase d => (0 : ℝ))
        exact continuous_const
    | @insert i s hi ih =>
        have hsum_eq : (fun x =>
            ∑ j ∈ insert i s, iteratedFDeriv ℝ 2 g x
              ![Phase.mk 0 (EuclideanSpace.single j 1),
                Phase.mk 0 (EuclideanSpace.single j 1)]) =
            (fun x => iteratedFDeriv ℝ 2 g x
              ![Phase.mk 0 (EuclideanSpace.single i 1),
                Phase.mk 0 (EuclideanSpace.single i 1)] +
              ∑ j ∈ s, iteratedFDeriv ℝ 2 g x
                ![Phase.mk 0 (EuclideanSpace.single j 1),
                  Phase.mk 0 (EuclideanSpace.single j 1)]) := by
          funext x
          simp [Finset.sum_insert, hi]
        rw [hsum_eq]
        exact (hterm i).add ih
  exact hsum Finset.univ

private theorem phaseGradP_zero_of_notMem_tsupport {d : ℕ}
    (g : Phase d → ℝ) (x : Phase d)
    (hx : x ∉ tsupport g) : GKEK.gradP (fun z => g z.2) (0,x) = 0 := by
  have hloc : g =ᶠ[𝓝 x] fun _ : Phase d => 0 :=
    notMem_tsupport_iff_eventuallyEq.mp hx
  have hcenter : Phase.mk x.q x.p = x := by
    apply WithLp.ofLp_injective
    rfl
  have hmap : Tendsto (fun p : Pos d => Phase.mk x.q p) (𝓝 x.p) (𝓝 x) := by
    rw [← hcenter]
    exact (phaseMkP_continuous x.q).continuousAt.tendsto
  have hslice : (fun p : Pos d => g (Phase.mk x.q p)) =ᶠ[𝓝 x.p] fun _ => 0 :=
    hloc.comp_tendsto hmap
  change gradient (fun p : Pos d => g (Phase.mk x.q p)) x.p = 0
  rw [hslice.gradient_eq]
  simp

private theorem phaseGradQ_zero_of_notMem_tsupport {d : ℕ}
    (g : Phase d → ℝ) (x : Phase d)
    (hx : x ∉ tsupport g) : GKEK.gradQ (fun z => g z.2) (0,x) = 0 := by
  have hloc : g =ᶠ[𝓝 x] fun _ : Phase d => 0 :=
    notMem_tsupport_iff_eventuallyEq.mp hx
  have hcenter : Phase.mk x.q x.p = x := by
    apply WithLp.ofLp_injective
    rfl
  have hmap : Tendsto (fun q : Pos d => Phase.mk q x.p) (𝓝 x.q) (𝓝 x) := by
    rw [← hcenter]
    exact (phaseMkQ_continuous x.p).continuousAt.tendsto
  have hslice : (fun q : Pos d => g (Phase.mk q x.p)) =ᶠ[𝓝 x.q] fun _ => 0 :=
    hloc.comp_tendsto hmap
  change gradient (fun q : Pos d => g (Phase.mk q x.p)) x.q = 0
  rw [hslice.gradient_eq]
  simp

private theorem phaseLapP_zero_of_notMem_tsupport {d : ℕ}
    (g : Phase d → ℝ) (hg : ContDiff ℝ ∞ g) (x : Phase d)
    (hx : x ∉ tsupport g) : GKEK.lapP (fun z => g z.2) (0,x) = 0 := by
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have hiter : iteratedFDeriv ℝ 2 g x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hx'
    exact hx ((tsupport_iteratedFDeriv_subset (𝕜 := ℝ) (f := g) 2) hx')
  rw [lapP_eq_sum_iteratedFDeriv g hg2 x, hiter]
  simp

private theorem continuous_linearDrift {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ) :
    Continuous (GKEK.Internal.Cauchy.linearDrift (d := d) direction γ) := by
  cases direction with
  | forward =>
      change Continuous (fun x : Phase d => Phase.mk x.p (-γ • x.p))
      let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
      change Continuous (e.symm ∘ (fun z : Pos d × Pos d => (z.2, -γ • z.2)) ∘ e)
      exact e.symm.continuous.comp ((by fun_prop :
        Continuous fun z : Pos d × Pos d => (z.2, -γ • z.2)).comp e.continuous)
  | adjoint =>
      change Continuous (fun x : Phase d => Phase.mk (-x.p) (-γ • x.p))
      let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
      change Continuous (e.symm ∘ (fun z : Pos d × Pos d => (-z.2, -γ • z.2)) ∘ e)
      exact e.symm.continuous.comp ((by fun_prop :
        Continuous fun z : Pos d × Pos d => (-z.2, -γ • z.2)).comp e.continuous)

private theorem phaseLebesgueDriftFormula {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ) (b : Phase d → ℝ)
    (hb : ContDiff ℝ 1 b) (x : Phase d) :
    inner ℝ (linearDrift direction γ x) (gradient b x) =
      if direction = .forward then
        inner ℝ x.p (GKEK.gradQ (fun z => b z.2) (0,x)) -
          γ * inner ℝ x.p (GKEK.gradP (fun z => b z.2) (0,x))
      else
        -inner ℝ x.p (GKEK.gradQ (fun z => b z.2) (0,x)) -
          γ * inner ℝ x.p (GKEK.gradP (fun z => b z.2) (0,x)) := by
  cases direction with
  | forward =>
      simp only [ite_true]
      have hderiv : inner ℝ (linearDrift .forward γ x) (gradient b x) =
          fderiv ℝ b x (Phase.mk x.p (-γ • x.p)) := by
        calc
          inner ℝ (linearDrift .forward γ x) (gradient b x) =
              inner ℝ (gradient b x) (linearDrift .forward γ x) :=
                real_inner_comm (gradient b x) (linearDrift .forward γ x)
          _ = fderiv ℝ b x (linearDrift .forward γ x) := inner_gradient_left
          _ = fderiv ℝ b x (Phase.mk x.p (-γ • x.p)) := rfl
      rw [hderiv]
      have h := phase_fderiv_eq_inner_gradQ_add_inner_gradP b hb x x.p (-γ • x.p)
      simpa [inner_smul_left, inner_neg_left, sub_eq_add_neg] using h
  | adjoint =>
      simp only [reduceCtorEq, ite_false]
      have hderiv : inner ℝ (linearDrift .adjoint γ x) (gradient b x) =
          fderiv ℝ b x (Phase.mk (-x.p) (-γ • x.p)) := by
        calc
          inner ℝ (linearDrift .adjoint γ x) (gradient b x) =
              inner ℝ (gradient b x) (linearDrift .adjoint γ x) :=
                real_inner_comm (gradient b x) (linearDrift .adjoint γ x)
          _ = fderiv ℝ b x (linearDrift .adjoint γ x) := inner_gradient_left
          _ = fderiv ℝ b x (Phase.mk (-x.p) (-γ • x.p)) := rfl
      rw [hderiv]
      have h := phase_fderiv_eq_inner_gradQ_add_inner_gradP b hb x (-x.p) (-γ • x.p)
      simpa [inner_smul_left, inner_neg_left, sub_eq_add_neg] using h

private theorem phaseOperatorFormula {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (direction : GKEK.KineticOperatorDirection)
    (g : Phase d → ℝ) (hg : ContDiff ℝ ∞ g) (x : Phase d) :
    (if direction = .forward then
      GKEK.generator U γ ε (fun z => g z.2) (0,x)
     else GKEK.adjOp U γ ε (fun z => g z.2) (0,x)) =
      fderiv ℝ g x (linearDrift direction γ x) -
        (if direction = .forward then 1 else -1) *
          inner ℝ (gradient U x.q) (GKEK.gradP (fun z => g z.2) (0,x)) +
        γ * ε * GKEK.lapP (fun z => g z.2) (0,x) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  cases direction with
  | forward =>
      have h := phase_fderiv_eq_inner_gradQ_add_inner_gradP g hg1 x x.p (-γ • x.p)
      simp only [ite_true]
      rw [GKEK.generator]
      change inner ℝ x.p (GKEK.gradQ (fun z => g z.2) (0,x)) -
          inner ℝ (gradient U x.q + γ • x.p)
            (GKEK.gradP (fun z => g z.2) (0,x)) +
          γ * ε * GKEK.lapP (fun z => g z.2) (0,x) = _
      rw [show linearDrift GKEK.KineticOperatorDirection.forward γ x =
        Phase.mk x.p (-γ • x.p) by rfl]
      rw [h]
      simp [inner_add_left, inner_smul_left, inner_neg_left]
      ring
  | adjoint =>
      have h := phase_fderiv_eq_inner_gradQ_add_inner_gradP g hg1 x (-x.p) (-γ • x.p)
      simp only [reduceCtorEq, ite_false]
      rw [GKEK.adjOp]
      change -inner ℝ x.p (GKEK.gradQ (fun z => g z.2) (0,x)) +
          inner ℝ (gradient U x.q - γ • x.p)
            (GKEK.gradP (fun z => g z.2) (0,x)) +
          γ * ε * GKEK.lapP (fun z => g z.2) (0,x) = _
      rw [show linearDrift GKEK.KineticOperatorDirection.adjoint γ x =
        Phase.mk (-x.p) (-γ • x.p) by rfl]
      rw [h]
      simp [inner_sub_left, inner_smul_left, inner_neg_left]
      ring

private theorem phaseLebesgueAdjointFormula {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (direction : GKEK.KineticOperatorDirection)
    (b : Phase d → ℝ) (hb : ContDiff ℝ 1 b) (x : Phase d) :
    GKEK.phaseLebesgueAdjointFor direction U γ ε b x =
      -(inner ℝ (linearDrift direction γ x) (gradient b x) -
          γ * (d : ℝ) * b x) +
        (if direction = .forward then 1 else -1) *
          inner ℝ (gradient U x.q) (GKEK.gradP (fun z => b z.2) (0,x)) +
        γ * ε * GKEK.lapP (fun z => b z.2) (0,x) := by
  cases direction with
  | forward =>
      have hDrift0 := phaseLebesgueDriftFormula .forward γ b hb x
      have hDrift : inner ℝ (linearDrift .forward γ x) (gradient b x) =
          inner ℝ x.p (GKEK.gradQ (fun z => b z.2) (0,x)) -
            γ * inner ℝ x.p (GKEK.gradP (fun z => b z.2) (0,x)) := by
        simpa using hDrift0
      simp only [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
        spatialLebesgueAdjoint, ite_true]
      rw [hDrift]
      simp only [inner_add_left, inner_smul_left]
      have hstar : (starRingEnd ℝ) γ = γ :=
        (starRingEnd_apply γ).trans (star_trivial γ)
      rw [hstar, sub_eq_add_neg]
      ring
  | adjoint =>
      have hDrift0 := phaseLebesgueDriftFormula .adjoint γ b hb x
      have hDrift : inner ℝ (linearDrift .adjoint γ x) (gradient b x) =
          -inner ℝ x.p (GKEK.gradQ (fun z => b z.2) (0,x)) -
            γ * inner ℝ x.p (GKEK.gradP (fun z => b z.2) (0,x)) := by
        simpa using hDrift0
      simp only [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
        spatialLebesgueAdjointOfAdjOp, reduceCtorEq, ite_false]
      rw [hDrift]
      simp only [inner_sub_left, inner_smul_left]
      have hstar : (starRingEnd ℝ) γ = γ :=
        (starRingEnd_apply γ).trans (star_trivial γ)
      rw [hstar, sub_eq_add_neg]
      ring

private theorem continuousOn_norm_bound {α E : Type*} [TopologicalSpace α]
    [T2Space α] [NormedAddCommGroup E] {K : Set α} (hK : IsCompact K) (f : α → E)
    (hf : ContinuousOn f K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image (f := fun x => ‖f x‖) hf.norm
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x hx
  have hx' : ‖f x‖ ∈ (fun x => ‖f x‖) '' K := ⟨x, hx, rfl⟩
  exact (hC hx').trans (le_max_left _ _)

private theorem integrable_of_compact_zero_support {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [T2Space α] [OpensMeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasureOnCompacts μ]
    (f : α → ℝ) (K : Set α) (hK : IsCompact K)
    (hzero : ∀ x, x ∉ K → f x = 0) (hf : AEStronglyMeasurable f μ)
    (hbound : ∃ C : ℝ, ∀ x ∈ K, ‖f x‖ ≤ C) : Integrable f μ := by
  obtain ⟨C, hC⟩ := hbound
  let C' := max C 0
  have hbound' : ∀ᵐ x ∂(μ.restrict K), ‖f x‖ ≤ C' := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact (hC x hx).trans (le_max_left _ _)
  have hf' : AEStronglyMeasurable f (μ.restrict K) :=
    hf.mono_measure Measure.restrict_le_self
  have hfi' : IntegrableOn f K μ := IntegrableOn.of_bound hK.measure_lt_top hf' C' hbound'
  have hfi : Integrable (K.indicator f) μ :=
    (integrable_indicator_iff hK.measurableSet).2 hfi'
  have heq : K.indicator f = f := by
    funext x
    by_cases hx : x ∈ K
    · simp [Set.indicator, hx]
    · simp [Set.indicator, hx, hzero x hx]
  simpa [heq] using hfi

private theorem integrable_mul_compact_zero_bound {d : ℕ}
    {f g : Phase d → ℝ} (hf : Integrable f volume) (K : Set (Phase d))
    (_hK : IsCompact K) (hzero : ∀ x, x ∉ K → g x = 0)
    (hg : AEStronglyMeasurable g volume)
    (hbound : ∃ C : ℝ, ∀ x ∈ K, ‖g x‖ ≤ C) : Integrable (fun x => f x * g x) volume := by
  obtain ⟨C, hC⟩ := hbound
  have hall (x : Phase d) : ‖g x‖ ≤ max C 0 := by
    by_cases hx : x ∈ K
    · exact (hC x hx).trans (le_max_left _ _)
    · rw [hzero x hx]
      simp
  exact hf.mul_bdd hg (Filter.Eventually.of_forall hall)

private theorem projQ_isOpen {d : ℕ} (D : Set (Phase d)) (hD : IsOpen D) :
    IsOpen (GKEK.projQ D) := by
  have hopen : IsOpenMap (GKEK.Phase.q : Phase d → Pos d) := by
    change IsOpenMap ((Prod.fst : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
    exact isOpenMap_fst.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).isOpenMap
  exact hopen _ hD

private theorem gradient_bounded_on_compact_of_locallyLipschitzOn {d : ℕ}
    (U : Pos d → ℝ) (S : Set (Pos d)) (hS : IsOpen S)
    (hU : LocallyLipschitzOn S U) (K : Set (Pos d)) (hK : IsCompact K)
    (hKS : K ⊆ S) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ‖gradient U q‖ ≤ C := by
  classical
  let L : {x // x ∈ K} → ℝ≥0 := fun x => Classical.choose (hU (hKS x.property))
  let T : {x // x ∈ K} → Set (Pos d) := fun x =>
    Classical.choose (Classical.choose_spec (hU (hKS x.property)))
  have hT (x : {x // x ∈ K}) : T x ∈ 𝓝 (x : Pos d) := by
    have ht : T x ∈ 𝓝[S] (x : Pos d) :=
      (Classical.choose_spec (Classical.choose_spec (hU (hKS x.property)))).1
    rw [hS.nhdsWithin_eq (hKS x.property)] at ht
    exact ht
  have hLipT (x : {x // x ∈ K}) : LipschitzOnWith (L x) U (T x) :=
    (Classical.choose_spec (Classical.choose_spec (hU (hKS x.property)))).2
  let r : {x // x ∈ K} → ℝ := fun x => Classical.choose (Metric.mem_nhds_iff.mp (hT x))
  have hr (x : {x // x ∈ K}) : 0 < r x :=
    (Classical.choose_spec (Metric.mem_nhds_iff.mp (hT x))).1
  have hball (x : {x // x ∈ K}) : Metric.ball (x : Pos d) (r x) ⊆ T x :=
    (Classical.choose_spec (Metric.mem_nhds_iff.mp (hT x))).2
  have hbound (x : {x // x ∈ K}) (y : Pos d)
      (hy : y ∈ Metric.ball (x : Pos d) (r x)) : ‖gradient U y‖ ≤ (L x : ℝ) := by
    rw [TauCeti.norm_gradient_eq_norm_fderiv]
    exact norm_fderiv_le_of_lipschitzOn ℝ (Metric.isOpen_ball.mem_nhds hy)
      ((hLipT x).mono (hball x))
  obtain ⟨S₀, hS₀⟩ := hK.elim_finite_subcover
    (fun x : {x // x ∈ K} => Metric.ball (x : Pos d) (r x)) (fun _ => Metric.isOpen_ball) (by
      intro q hq
      exact Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hr ⟨q, hq⟩)⟩)
  refine ⟨max (∑ x ∈ S₀, (L x : ℝ)) 0, le_max_right _ _, fun q hq => ?_⟩
  rcases Set.mem_iUnion₂.mp (hS₀ hq) with ⟨x, hxS₀, hqx⟩
  calc
    ‖gradient U q‖ ≤ (L x : ℝ) := hbound x q hqx
    _ ≤ max (∑ x ∈ S₀, (L x : ℝ)) 0 := by
      exact (Finset.single_le_sum (fun y hy => NNReal.coe_nonneg _) hxS₀).trans
        (le_max_left _ _)

private theorem phaseGradientUMeasurable {d : ℕ} (U : Pos d → ℝ) :
    Measurable (fun x : Phase d => gradient U x.q) := by
  have hq : Continuous (GKEK.Phase.q : Phase d → Pos d) := by
    change Continuous ((Prod.fst : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
    exact continuous_fst.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
  exact (TauCeti.measurable_gradient U).comp hq.measurable

private theorem integral_sub_scale_add {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g h : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : Integrable h μ) (c k : ℝ) :
    (∫ x, f x - c * g x + k * h x ∂μ) =
      (∫ x, f x ∂μ) - c * (∫ x, g x ∂μ) + k * (∫ x, h x ∂μ) := by
  calc
    (∫ x, f x - c * g x + k * h x ∂μ) =
        (∫ x, f x - c * g x ∂μ) + ∫ x, k * h x ∂μ := by
      simpa only [Pi.add_apply, Pi.sub_apply] using
        (integral_add (hf.sub (hg.const_mul c)) (hh.const_mul k))
    _ = _ := by
      have hsub : (∫ x, f x - c * g x ∂μ) =
          (∫ x, f x ∂μ) - c * (∫ x, g x ∂μ) := by
        simpa only [Pi.sub_apply, integral_const_mul] using
          (integral_sub hf (hg.const_mul c))
      rw [hsub, integral_const_mul]

private theorem integral_neg_add_scale_add {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g h : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : Integrable h μ) (c k : ℝ) :
    (∫ x, -f x + c * g x + k * h x ∂μ) =
      -(∫ x, f x ∂μ) + c * (∫ x, g x ∂μ) + k * (∫ x, h x ∂μ) := by
  calc
    (∫ x, -f x + c * g x + k * h x ∂μ) =
        (∫ x, -f x + c * g x ∂μ) + ∫ x, k * h x ∂μ := by
      simpa only [Pi.add_apply, Pi.neg_apply] using
        (integral_add (hf.neg.add (hg.const_mul c)) (hh.const_mul k))
    _ = _ := by
      have hfirst : (∫ x, -f x + c * g x ∂μ) =
          -(∫ x, f x ∂μ) + c * (∫ x, g x ∂μ) := by
        simpa only [Pi.add_apply, Pi.neg_apply, integral_neg, integral_const_mul] using
          (integral_add hf.neg (hg.const_mul c))
      rw [hfirst, integral_const_mul]


/-- Splits the selected kinetic operator pairing into its linear drift, rough force and momentum
Laplacian terms (the spatial algebra step in the proof of Lemma (ca:lem:commutator)). -/
theorem kineticOperator_pairing_decompose {d : ℕ}
    (D : Set (Phase d)) (hD : IsOpen D) (U : Pos d → ℝ)
    (hU : LocallyLipschitzOn (GKEK.projQ D) U) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (direction : GKEK.KineticOperatorDirection) (g : Phase d → ℝ)
    (hg : ContDiff ℝ ∞ g) (a b : Phase d → ℝ)
    (ha : GKEK.IsPhaseTest a) (hb : GKEK.IsPhaseTest b)
    (haD : tsupport a ⊆ D) (hbD : tsupport b ⊆ D)
    (f : Phase d → ℝ) (hf : Integrable f volume) :
    (∫ x, a x * (if direction = .forward then
        GKEK.generator U γ ε (fun z => g z.2) (0,x)
      else GKEK.adjOp U γ ε (fun z => g z.2) (0,x)) ∂volume) -
      (∫ y, f y * GKEK.phaseLebesgueAdjointFor direction U γ ε b y ∂volume) =
      ((∫ x, a x * fderiv ℝ g x (linearDrift direction γ x) ∂volume) -
        linearDriftDistributionPairing direction γ f b) +
      (if direction = .forward then 1 else -1) *
        (-(∫ x, a x * inner ℝ (gradient U x.q)
            (GKEK.gradP (fun z => g z.2) (0,x)) ∂volume) -
          (∫ y, f y * inner ℝ (gradient U y.q)
            (GKEK.gradP (fun z => b z.2) (0,y)) ∂volume)) +
      γ * ε * ((∫ x, a x * GKEK.lapP (fun z => g z.2) (0,x) ∂volume) -
        (∫ y, f y * GKEK.lapP (fun z => b z.2) (0,y) ∂volume)) := by
  have _hγε_pos : 0 < γ * ε := mul_pos hγ hε
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have ha1 : ContDiff ℝ 1 a := ha.1.of_le (by norm_num)
  have hb1 : ContDiff ℝ 1 b := hb.1.of_le (by norm_num)
  let Ka := tsupport a
  let Kb := tsupport b
  have hKa : IsCompact Ka := ha.2
  have hKb : IsCompact Kb := hb.2
  have hKaD : Ka ⊆ D := haD
  have hKbD : Kb ⊆ D := hbD
  have hqcont : Continuous (GKEK.Phase.q : Phase d → Pos d) := by
    change Continuous ((Prod.fst : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
    exact continuous_fst.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
  have hKaq : IsCompact (GKEK.projQ Ka) := by
    change IsCompact (GKEK.Phase.q '' Ka)
    exact hKa.image hqcont
  have hKbq : IsCompact (GKEK.projQ Kb) := by
    change IsCompact (GKEK.Phase.q '' Kb)
    exact hKb.image hqcont
  have hKaqD : GKEK.projQ Ka ⊆ GKEK.projQ D := by
    rintro q ⟨x, hx, rfl⟩
    exact ⟨x, hKaD hx, rfl⟩
  have hKbqD : GKEK.projQ Kb ⊆ GKEK.projQ D := by
    rintro q ⟨x, hx, rfl⟩
    exact ⟨x, hKbD hx, rfl⟩
  obtain ⟨CUa, hCUa_nonneg, hCUa⟩ := gradient_bounded_on_compact_of_locallyLipschitzOn
    U (GKEK.projQ D) (projQ_isOpen D hD) hU (GKEK.projQ Ka) hKaq hKaqD
  obtain ⟨CUb, hCUb_nonneg, hCUb⟩ := gradient_bounded_on_compact_of_locallyLipschitzOn
    U (GKEK.projQ D) (projQ_isOpen D hD) hU (GKEK.projQ Kb) hKbq hKbqD
  have hgradUmeas := phaseGradientUMeasurable U
  have hGradPg : Continuous (fun x => GKEK.gradP (fun z => g z.2) (0,x)) :=
    continuous_phaseGradP g hg1
  have hGradPb : Continuous (fun x => GKEK.gradP (fun z => b z.2) (0,x)) :=
    continuous_phaseGradP b hb1
  have hLapG : Continuous (fun x => GKEK.lapP (fun z => g z.2) (0,x)) :=
    continuous_phaseLapP g hg
  have hLapB : Continuous (fun x => GKEK.lapP (fun z => b z.2) (0,x)) :=
    continuous_phaseLapP b hb.1
  have hGradB : Continuous (gradient b) := hb.1.continuous_gradient (by norm_num)
  have hDrift : Continuous (linearDrift direction γ) := continuous_linearDrift (d := d) direction γ
  have hFDerivG : Continuous (fun x => fderiv ℝ g x (linearDrift direction γ x)) := by
    exact (hg.continuous_fderiv (by norm_num)).clm_apply hDrift
  have haBound : ∃ C : ℝ, ∀ x ∈ Ka, ‖a x‖ ≤ C := by
    obtain ⟨C, hC⟩ := continuousOn_norm_bound hKa a ha.1.continuous.continuousOn
    exact ⟨C, hC.2⟩
  have hGradPgBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ka,
      ‖GKEK.gradP (fun z => g z.2) (0,x)‖ ≤ C := by
    obtain ⟨C, hC⟩ := continuousOn_norm_bound hKa _ hGradPg.continuousOn
    exact ⟨C, hC.1, hC.2⟩
  have hGradPbBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Kb,
      ‖GKEK.gradP (fun z => b z.2) (0,x)‖ ≤ C := by
    obtain ⟨C, hC⟩ := continuousOn_norm_bound hKb _ hGradPb.continuousOn
    exact ⟨C, hC.1, hC.2⟩
  have hDriftB : Continuous (fun x =>
      inner ℝ (linearDrift direction γ x) (gradient b x) - γ * (d : ℝ) * b x) := by
    exact (hDrift.inner hGradB).sub (continuous_const.mul hb.1.continuous)
  have hDriftBBound : ∃ C : ℝ, ∀ x ∈ Kb,
      ‖inner ℝ (linearDrift direction γ x) (gradient b x) -
          γ * (d : ℝ) * b x‖ ≤ C := by
    obtain ⟨C, hC⟩ := continuousOn_norm_bound hKb _ hDriftB.continuousOn
    exact ⟨C, hC.2⟩
  have hDriftBZero (x : Phase d) (hx : x ∉ Kb) :
      inner ℝ (linearDrift direction γ x) (gradient b x) - γ * (d : ℝ) * b x = 0 := by
    have hloc : b =ᶠ[𝓝 x] fun _ : Phase d => 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    have hb0 : b x = 0 := by simpa using hloc.self_of_nhds
    have hgrad0 : gradient b x = 0 := by
      rw [hloc.gradient_eq]
      simp
    simp [hb0, hgrad0]
  have hGradPbZero (x : Phase d) (hx : x ∉ Kb) :
      GKEK.gradP (fun z => b z.2) (0,x) = 0 :=
    phaseGradP_zero_of_notMem_tsupport b x hx
  have hLapBZero (x : Phase d) (hx : x ∉ Kb) :
      GKEK.lapP (fun z => b z.2) (0,x) = 0 :=
    phaseLapP_zero_of_notMem_tsupport b hb.1 x hx
  have hboundLapB : ∃ C : ℝ, ∀ x ∈ Kb,
      ‖GKEK.lapP (fun z => b z.2) (0,x)‖ ≤ C := by
    obtain ⟨C, hC⟩ := continuousOn_norm_bound hKb _ hLapB.continuousOn
    exact ⟨C, hC.2⟩
  have hGradientUKa (x : Phase d) (hx : x ∈ Ka) : ‖gradient U x.q‖ ≤ CUa :=
    hCUa x.q ⟨x, hx, rfl⟩
  have hGradientUKb (x : Phase d) (hx : x ∈ Kb) : ‖gradient U x.q‖ ≤ CUb :=
    hCUb x.q ⟨x, hx, rfl⟩
  have hADrift : Integrable (fun x => a x * fderiv ℝ g x (linearDrift direction γ x)) volume := by
    refine integrable_of_compact_zero_support volume _ Ka hKa ?_ ?_ ?_
    · intro x hx
      simp [image_eq_zero_of_notMem_tsupport (fun hs => hx hs)]
    · exact (ha.1.continuous.mul hFDerivG).aestronglyMeasurable
    · obtain ⟨C, hC⟩ := continuousOn_norm_bound hKa _
        ((ha.1.continuous.mul hFDerivG).continuousOn)
      exact ⟨C, hC.2⟩
  have hALap : Integrable (fun x => a x * GKEK.lapP (fun z => g z.2) (0,x)) volume := by
    refine integrable_of_compact_zero_support volume _ Ka hKa ?_ ?_ ?_
    · intro x hx
      simp [image_eq_zero_of_notMem_tsupport (fun hs => hx hs)]
    · exact (ha.1.continuous.mul hLapG).aestronglyMeasurable
    · obtain ⟨C, hC⟩ := continuousOn_norm_bound hKa _
        ((ha.1.continuous.mul hLapG).continuousOn)
      exact ⟨C, hC.2⟩
  have hAForce : Integrable (fun x =>
      a x * inner ℝ (gradient U x.q) (GKEK.gradP (fun z => g z.2) (0,x))) volume := by
    refine integrable_of_compact_zero_support volume _ Ka hKa ?_ ?_ ?_
    · intro x hx
      simp [image_eq_zero_of_notMem_tsupport (fun hs => hx hs)]
    · have hm : Measurable (fun x =>
          a x * inner ℝ (gradient U x.q) (GKEK.gradP (fun z => g z.2) (0,x))) := by
        exact ha.1.continuous.measurable.mul
          (hgradUmeas.inner hGradPg.measurable)
      exact hm.aestronglyMeasurable
    · obtain ⟨Ca, haC, haBound⟩ := continuousOn_norm_bound hKa a ha.1.continuous.continuousOn
      obtain ⟨Cg, hCgNonneg, hgBound⟩ := hGradPgBound
      refine ⟨Ca * (CUa * Cg), fun x hx => ?_⟩
      calc
        ‖a x * inner ℝ (gradient U x.q) (GKEK.gradP (fun z => g z.2) (0,x))‖ =
            ‖a x‖ * ‖inner ℝ (gradient U x.q)
              (GKEK.gradP (fun z => g z.2) (0,x))‖ := norm_mul _ _
        _ ≤ ‖a x‖ * (‖gradient U x.q‖ *
              ‖GKEK.gradP (fun z => g z.2) (0,x)‖) := by
          gcongr
          exact norm_inner_le_norm _ _
        _ ≤ Ca * (CUa * Cg) := by
          gcongr
          exact haBound x hx
          exact hGradientUKa x hx
          exact hgBound x hx
  have hBDrift : Integrable (fun x =>
      f x * (inner ℝ (linearDrift direction γ x) (gradient b x) -
        γ * (d : ℝ) * b x)) volume := by
    exact integrable_mul_compact_zero_bound hf Kb hKb hDriftBZero
      hDriftB.aestronglyMeasurable hDriftBBound
  have hBForce : Integrable (fun x => f x *
      inner ℝ (gradient U x.q) (GKEK.gradP (fun z => b z.2) (0,x))) volume := by
    refine integrable_mul_compact_zero_bound hf Kb hKb ?_ ?_ ?_
    · intro x hx
      rw [hGradPbZero x hx]
      simp
    · have hm : Measurable (fun x =>
          inner ℝ (gradient U x.q) (GKEK.gradP (fun z => b z.2) (0,x))) := by
        exact hgradUmeas.inner hGradPb.measurable
      exact hm.aestronglyMeasurable
    · obtain ⟨Cg, hCgNonneg, hgbound⟩ := hGradPbBound
      refine ⟨CUb * Cg, fun x hx => ?_⟩
      calc
        ‖inner ℝ (gradient U x.q) (GKEK.gradP (fun z => b z.2) (0,x))‖ ≤
            ‖gradient U x.q‖ * ‖GKEK.gradP (fun z => b z.2) (0,x)‖ :=
              norm_inner_le_norm _ _
        _ ≤ CUb * Cg := by
          gcongr
          exact hGradientUKb x hx
          exact hgbound x hx
  have hBLap : Integrable (fun x => f x * GKEK.lapP (fun z => b z.2) (0,x)) volume := by
    exact integrable_mul_compact_zero_bound hf Kb hKb hLapBZero
      hLapB.aestronglyMeasurable hboundLapB
  let s : ℝ := if direction = .forward then 1 else -1
  let k : ℝ := γ * ε
  have hApoint (x : Phase d) :
      a x * (if direction = .forward then
          GKEK.generator U γ ε (fun z => g z.2) (0,x)
        else GKEK.adjOp U γ ε (fun z => g z.2) (0,x)) =
        a x * fderiv ℝ g x (linearDrift direction γ x) -
          s * (a x * inner ℝ (gradient U x.q)
            (GKEK.gradP (fun z => g z.2) (0,x))) +
          k * (a x * GKEK.lapP (fun z => g z.2) (0,x)) := by
    rw [phaseOperatorFormula U γ ε direction g hg x]
    dsimp [s, k]
    ring
  have hADecomp :
      (∫ x, a x * (if direction = .forward then
          GKEK.generator U γ ε (fun z => g z.2) (0,x)
        else GKEK.adjOp U γ ε (fun z => g z.2) (0,x)) ∂volume) =
        (∫ x, a x * fderiv ℝ g x (linearDrift direction γ x) ∂volume) -
          s * (∫ x, a x * inner ℝ (gradient U x.q)
            (GKEK.gradP (fun z => g z.2) (0,x)) ∂volume) +
          k * (∫ x, a x * GKEK.lapP (fun z => g z.2) (0,x) ∂volume) := by
    calc
      _ = ∫ x, (a x * fderiv ℝ g x (linearDrift direction γ x) -
          s * (a x * inner ℝ (gradient U x.q)
            (GKEK.gradP (fun z => g z.2) (0,x))) +
          k * (a x * GKEK.lapP (fun z => g z.2) (0,x))) ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with x
        exact hApoint x
      _ = _ := integral_sub_scale_add hADrift hAForce hALap s k
  have hBpoint (x : Phase d) :
      f x * GKEK.phaseLebesgueAdjointFor direction U γ ε b x =
        -(f x * (inner ℝ (linearDrift direction γ x) (gradient b x) -
          γ * (d : ℝ) * b x)) +
          s * (f x * inner ℝ (gradient U x.q)
            (GKEK.gradP (fun z => b z.2) (0,x))) +
          k * (f x * GKEK.lapP (fun z => b z.2) (0,x)) := by
    rw [phaseLebesgueAdjointFormula U γ ε direction b hb1 x]
    dsimp [s, k]
    ring
  have hBDecomp :
      (∫ x, f x * GKEK.phaseLebesgueAdjointFor direction U γ ε b x ∂volume) =
        -(∫ x, f x * (inner ℝ (linearDrift direction γ x) (gradient b x) -
          γ * (d : ℝ) * b x) ∂volume) +
          s * (∫ x, f x * inner ℝ (gradient U x.q)
            (GKEK.gradP (fun z => b z.2) (0,x)) ∂volume) +
          k * (∫ x, f x * GKEK.lapP (fun z => b z.2) (0,x) ∂volume) := by
    calc
      _ = ∫ x, (-(f x * (inner ℝ (linearDrift direction γ x) (gradient b x) -
          γ * (d : ℝ) * b x)) +
          s * (f x * inner ℝ (gradient U x.q)
            (GKEK.gradP (fun z => b z.2) (0,x))) +
          k * (f x * GKEK.lapP (fun z => b z.2) (0,x))) ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with x
        exact hBpoint x
      _ = _ := integral_neg_add_scale_add hBDrift hBForce hBLap s k
  rw [hADecomp, hBDecomp]
  simp only [linearDriftDistributionPairing]
  dsimp [s, k]
  ring

end GKEK.Internal.Cauchy

end
