/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseHessian
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.LaplacianKernel

/-!
# Transposition of the mollified momentum diffusion
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff Convolution Laplacian

namespace GKEK.Internal.Cauchy

private theorem integral_mul_convolution {d : ℕ} (a k f : Phase d → ℝ)
    (ha : Continuous a) (hac : HasCompactSupport a)
    (hk : Continuous k) (hkc : HasCompactSupport k) (hf : Integrable f volume) :
    Integrable (fun x => a x * (∫ y, f y * k (x-y) ∂volume)) volume ∧
      (∫ x, a x * (∫ y, f y * k (x-y) ∂volume) ∂volume =
        ∫ y, f y * (∫ x, a x * k (x-y) ∂volume) ∂volume) := by
  let K := tsupport a
  let F : Phase d × Phase d → ℝ := fun z => a z.1 * f z.2 * k (z.1-z.2)
  obtain ⟨Ca, hCa⟩ := ha.bounded_above_of_compact_support hac
  obtain ⟨Ck, hCk⟩ := hk.bounded_above_of_compact_support hkc
  have hCa0 : 0 ≤ Ca := le_trans (norm_nonneg _) (hCa 0)
  have hCk0 : 0 ≤ Ck := le_trans (norm_nonneg _) (hCk 0)
  let H : Phase d × Phase d → ℝ := fun z =>
    Ca * Ck * (K.indicator (fun _ : Phase d => (1 : ℝ)) z.1) * ‖f z.2‖
  have hKconst : IntegrableOn (fun _ : Phase d => (1 : ℝ)) K volume :=
    integrableOn_const hac.isCompact.measure_ne_top
  have hKind : Integrable (K.indicator (fun _ : Phase d => (1 : ℝ))) volume :=
    hKconst.integrable_indicator hac.isCompact.measurableSet
  have hH : Integrable H (volume.prod volume) := by
    have hprod := (hKind.mul_prod hf.norm).const_mul (Ca * Ck)
    apply hprod.congr
    filter_upwards with z
    simp [H, mul_assoc]
  have hFmeas : AEStronglyMeasurable F (volume.prod volume) := by
    dsimp [F]
    have h1 : AEStronglyMeasurable
        (fun z : Phase d × Phase d => a z.1) (volume.prod volume) :=
      (ha.comp continuous_fst).aestronglyMeasurable
    have h2 : AEStronglyMeasurable
        (fun z : Phase d × Phase d => f z.2) (volume.prod volume) :=
      hf.aestronglyMeasurable.comp_snd
    have h3 : AEStronglyMeasurable
        (fun z : Phase d × Phase d => k (z.1-z.2)) (volume.prod volume) :=
      (hk.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    exact (h1.mul h2).mul h3
  have hFbound : ∀ z, ‖F z‖ ≤ H z := by
    intro z
    rcases z with ⟨x,y⟩
    by_cases hx : x ∈ K
    · have haBound := hCa x
      have hkBound := hCk (x-y)
      dsimp [F, H, K]
      change x ∈ tsupport a at hx
      rw [Set.indicator_of_mem hx]
      calc
        ‖a x * f y * k (x-y)‖ = ‖a x‖ * ‖f y‖ * ‖k (x-y)‖ := by simp [mul_assoc]
        _ ≤ Ca * ‖f y‖ * Ck := by gcongr
        _ = Ca * Ck * 1 * |f y| := by rw [Real.norm_eq_abs]; ring
    · change x ∉ tsupport a at hx
      have hzero : a x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
      simp [F, H, K, hx, hzero]
  have hF : Integrable F (volume.prod volume) := hH.mono' hFmeas
    (Filter.Eventually.of_forall hFbound)
  have houter : Integrable
      (fun x => a x * (∫ y, f y * k (x-y) ∂volume)) volume := by
    have hsec := hF.integral_prod_left
    apply hsec.congr
    filter_upwards with x
    change (∫ y, a x * f y * k (x-y) ∂volume) =
      a x * (∫ y, f y * k (x-y) ∂volume)
    rw [← integral_const_mul]
    congr 1 with y
    ring
  refine ⟨houter, ?_⟩
  calc
    ∫ x, a x * (∫ y, f y * k (x-y) ∂volume) ∂volume =
        ∫ x, ∫ y, a x * f y * k (x-y) ∂volume ∂volume := by
      congr 1 with x
      rw [← integral_const_mul]
      congr 1 with y
      ring
    _ = ∫ y, ∫ x, a x * f y * k (x-y) ∂volume ∂volume :=
      integral_integral_swap hF
    _ = ∫ y, f y * (∫ x, a x * k (x-y) ∂volume) ∂volume := by
      congr 1 with y
      rw [← integral_const_mul]
      congr 1 with x
      ring

private theorem phaseMollifier_lapP_even {d : ℕ} (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) (x : Phase d) :
    GKEK.lapP (fun z => phaseMollifier φ δ z.2) (0,-x) =
      GKEK.lapP (fun z => phaseMollifier φ δ z.2) (0,x) := by
  let ρ : Phase d → ℝ := phaseMollifier φ δ
  let D₂ : Phase d → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Phase d) ℝ :=
    iteratedFDeriv ℝ 2 ρ
  let eP (i : Fin d) : Phase d := Phase.mk 0 (EuclideanSpace.single i 1)
  have hρC2 : ContDiff ℝ 2 ρ := by
    exact ((phaseMollifier_isPhaseTest_and_support φ hφ δ).1.1).of_le (by norm_num)
  have hρeven : (fun y : Phase d => ρ (-y)) = ρ := by
    funext y
    exact (phaseMollifier_isPhaseTest_and_support φ hφ δ).2.2 y
  let negCLM : Phase d →L[ℝ] Phase d := -ContinuousLinearMap.id ℝ (Phase d)
  have hcomp : ρ ∘ negCLM = ρ := by
    funext y
    simpa [negCLM] using congrFun hρeven y
  have hderiv := negCLM.iteratedFDeriv_comp_right (f := ρ) hρC2 x
    (i := 2) (by norm_num)
  rw [hcomp] at hderiv
  have htrace (i : Fin d) : D₂ x ![eP i, eP i] = D₂ (-x) ![eP i, eP i] := by
    have h := congrArg (fun T : ContinuousMultilinearMap ℝ
        (fun _ : Fin 2 => Phase d) ℝ => T ![eP i, eP i]) hderiv
    have hnegTuple : (fun j : Fin 2 => -![eP i, eP i] j) = ![-eP i, -eP i] := by
      funext j
      fin_cases j <;> simp
    have hcompEval : D₂ x ![eP i, eP i] = D₂ (-x) ![-eP i, -eP i] := by
      simpa [D₂, negCLM, ContinuousMultilinearMap.compContinuousLinearMap_apply,
        hnegTuple] using h
    have htuple1 : Function.update ![eP i, eP i] 0 (-eP i) = ![-eP i, eP i] := by
      funext j
      fin_cases j <;> simp
    have htuple1' : Function.update ![eP i, eP i] 0 (eP i) = ![eP i, eP i] := by
      funext j
      fin_cases j <;> simp
    have hfirst : D₂ (-x) ![-eP i, eP i] = -D₂ (-x) ![eP i, eP i] := by
      have h := (D₂ (-x)).map_update_smul ![eP i, eP i] 0 (-1 : ℝ) (eP i)
      simpa [htuple1, htuple1'] using h
    have htuple2 : Function.update ![-eP i, eP i] 1 (-eP i) = ![-eP i, -eP i] := by
      funext j
      fin_cases j <;> simp
    have htuple2' : Function.update ![-eP i, eP i] 1 (eP i) = ![-eP i, eP i] := by
      funext j
      fin_cases j <;> simp
    have hsecond : D₂ (-x) ![-eP i, -eP i] = -D₂ (-x) ![-eP i, eP i] := by
      have h := (D₂ (-x)).map_update_smul ![-eP i, eP i] 1 (-1 : ℝ) (eP i)
      simpa [htuple2, htuple2'] using h
    rw [hcompEval, hsecond, hfirst]
    ring
  rw [GKEK.Internal.Cauchy.lapP_eq_sum_iteratedFDeriv _ hρC2]
  rw [GKEK.Internal.Cauchy.lapP_eq_sum_iteratedFDeriv _ hρC2]
  apply Finset.sum_congr rfl
  intro i hi
  exact (htrace i).symm

private theorem lapP_phaseMollifier_continuous {d : ℕ} (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    Continuous (fun x => GKEK.lapP (fun z => phaseMollifier φ δ z.2) (0,x)) := by
  let ρ : Phase d → ℝ := phaseMollifier φ δ
  let D₂ : Phase d → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Phase d) ℝ :=
    iteratedFDeriv ℝ 2 ρ
  let eP (i : Fin d) : Phase d := Phase.mk 0 (EuclideanSpace.single i 1)
  have hρC2 : ContDiff ℝ 2 ρ := by
    exact ((phaseMollifier_isPhaseTest_and_support φ hφ δ).1.1).of_le (by norm_num)
  have hD₂cont : Continuous D₂ := hρC2.continuous_iteratedFDeriv (by norm_num)
  rw [funext fun x => GKEK.Internal.Cauchy.lapP_eq_sum_iteratedFDeriv ρ hρC2 x]
  apply continuous_finsetSum
  intro i hi
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Phase d) ℝ
    ![eP i, eP i]).continuous.comp hD₂cont

private theorem lapP_phaseMollifier_compactSupport {d : ℕ} (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    HasCompactSupport (fun x => GKEK.lapP (fun z => phaseMollifier φ δ z.2) (0,x)) := by
  let ρ : Phase d → ℝ := phaseMollifier φ δ
  let D₂ : Phase d → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Phase d) ℝ :=
    iteratedFDeriv ℝ 2 ρ
  let eP (i : Fin d) : Phase d := Phase.mk 0 (EuclideanSpace.single i 1)
  have hρC2 : ContDiff ℝ 2 ρ := by
    exact ((phaseMollifier_isPhaseTest_and_support φ hφ δ).1.1).of_le (by norm_num)
  have hρcompact : HasCompactSupport ρ := (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.2
  have hD₂compact : HasCompactSupport D₂ := hρcompact.iteratedFDeriv 2
  have hsupp : tsupport
      (fun x => GKEK.lapP (fun z => phaseMollifier φ δ z.2) (0,x)) ⊆ tsupport D₂ := by
    apply closure_minimal _ (isClosed_tsupport D₂)
    intro x hx
    by_contra hDx
    have hzero : D₂ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hDx).eq_of_nhds
    have hKzero : GKEK.lapP (fun z => phaseMollifier φ δ z.2) (0,x) = 0 := by
      rw [GKEK.Internal.Cauchy.lapP_eq_sum_iteratedFDeriv ρ hρC2 x]
      simp [D₂, hzero]
    exact (Function.mem_support.mp hx) hKzero
  exact hD₂compact.isCompact.of_isClosed_subset (isClosed_tsupport _) hsupp

/-- Transpose the momentum Laplacian through phase mollification (the spatial algebra step in the
proof of Lemma (ca:lem:commutator)). -/
theorem phaseMollify_lapP_pairing {d : ℕ} (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (f : Phase d → ℝ) (hf : Integrable f volume)
    (a : Phase d → ℝ) (ha : GKEK.IsPhaseTest a) :
    (∫ x, a x * GKEK.lapP (fun z => phaseMollify φ δ f z.2) (0,x) ∂volume) =
      ∫ y, f y * GKEK.lapP (fun z => phaseMollify φ δ a z.2) (0,y) ∂volume := by
  let k : Phase d → ℝ := fun x =>
    GKEK.lapP (fun z => phaseMollifier φ δ z.2) (0,x)
  have hkcont : Continuous k := lapP_phaseMollifier_continuous φ hφ δ
  have hkcompact : HasCompactSupport k := lapP_phaseMollifier_compactSupport φ hφ δ
  have hkeven : ∀ x, k (-x) = k x := by
    intro x
    exact phaseMollifier_lapP_even φ hφ δ x
  have hintA : Integrable a volume := ha.1.continuous.integrable_of_hasCompactSupport ha.2
  have hswap := integral_mul_convolution a k f ha.1.continuous ha.2 hkcont hkcompact hf
  calc
    _ = ∫ x, a x * (∫ y, f y * k (x-y) ∂volume) ∂volume := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        exact congrArg (fun z : ℝ => a x * z)
          (GKEK.Internal.Cauchy.lapP_phaseMollify φ hφ δ f hf x)
    _ = ∫ y, f y * (∫ x, a x * k (x-y) ∂volume) ∂volume := hswap.2
    _ = ∫ y, f y * GKEK.lapP (fun z => phaseMollify φ δ a z.2) (0,y) ∂volume := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        apply congrArg (fun z : ℝ => f y * z)
        calc
          (∫ x, a x * k (x-y) ∂volume) =
              ∫ x, a x * k (y-x) ∂volume := by
            apply integral_congr_ae
            filter_upwards with x
            congr 1
            have harg : x-y = -(y-x) := by abel
            rw [harg, hkeven]
          _ = GKEK.lapP (fun z => phaseMollify φ δ a z.2) (0,y) :=
            (GKEK.Internal.Cauchy.lapP_phaseMollify φ hφ δ a hintA y).symm

end GKEK.Internal.Cauchy

end
