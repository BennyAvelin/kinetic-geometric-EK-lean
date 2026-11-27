/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Almost-everywhere convergence on fibers of product-L¹ limits
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology

namespace GKEK.Internal.Cauchy

private theorem lionsLocalChainFiberIntegralLpBound {α X : Type*}
    [MeasurableSpace α] [MeasurableSpace X] (τ : Measure α) (ν : Measure X) [SFinite ν]
    (g : α × X → ℝ) (hg : Integrable g (τ.prod ν)) :
    eLpNorm (fun s => ∫ x, g (s, x) ∂ν) 1 τ ≤ eLpNorm g 1 (τ.prod ν) := by
  have hI : AEStronglyMeasurable (fun s => ∫ x, g (s, x) ∂ν) τ :=
    hg.aestronglyMeasurable.integral_prod_right'
  rw [eLpNorm_one_eq_lintegral_eNorm hI,
    eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable]
  calc
    (∫⁻ s, ‖∫ x, g (s, x) ∂ν‖ₑ ∂τ) ≤
        ∫⁻ s, ∫⁻ x, ‖g (s, x)‖ₑ ∂ν ∂τ := by
          apply lintegral_mono
          intro s
          exact eNorm_integral_le_lintegral_eNorm (fun x : X => g (s, x))
    _ = ∫⁻ z, ‖g z‖ₑ ∂(τ.prod ν) := by
      symm
      exact lintegral_prod _ hg.aestronglyMeasurable.eNorm

/-- A step in the proof of the localized initial-value chain rule: product-(L^1) convergence gives
one strictly increasing subsequence whose fiber integrals converge almost everywhere. -/
theorem lionsLocalChainFiberLimit {α X : Type*} [MeasurableSpace α] [MeasurableSpace X]
    (τ : Measure α) (ν : Measure X) [SFinite ν] (F : α × X → ℝ)
    (Fₙ : ℕ → α × X → ℝ) (hF : Integrable F (τ.prod ν))
    (hL1 : Tendsto (fun n => eLpNorm (Fₙ n - F) 1 (τ.prod ν)) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ s ∂τ, Tendsto (fun n => ∫ x, Fₙ (σ n) (s, x) ∂ν) atTop
        (𝓝 (∫ x, F (s, x) ∂ν)) := by
  let E : ℕ → α × X → ℝ := fun n z => Fₙ n z - F z
  let I : ℕ → α → ℝ := fun n s => ∫ x, E n (s, x) ∂ν
  have hErrFun : (fun n => eLpNorm (E n) 1 (τ.prod ν)) =
      fun n => eLpNorm (Fₙ n - F) 1 (τ.prod ν) := by
    funext n
    exact congrArg (fun f : α × X → ℝ => eLpNorm f 1 (τ.prod ν)) (by
      funext z
      rfl)
  have hErrNorm : Tendsto (fun n => eLpNorm (E n) 1 (τ.prod ν)) atTop (𝓝 0) := by
    rw [hErrFun]
    exact hL1
  have hBound (n : ℕ) : eLpNorm (I n) 1 τ ≤ eLpNorm (E n) 1 (τ.prod ν) := by
    by_cases hn : MemLp (E n) 1 (τ.prod ν)
    · exact lionsLocalChainFiberIntegralLpBound τ ν (E n)
        (memLp_one_iff_integrable.mp hn)
    · have htop : eLpNorm (E n) 1 (τ.prod ν) = ⊤ := by
        apply le_antisymm le_top
        exact (not_lt.mp (by simpa only [memLp_iff] using hn))
      rw [htop]
      exact le_top
  have hINorm : Tendsto (fun n => eLpNorm (I n) 1 τ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hErrNorm
      (fun n => by positivity) hBound
  have hErrMem : ∀ᶠ n in atTop, MemLp (E n) 1 (τ.prod ν) := by
    filter_upwards [hErrNorm.eventually (eventually_lt_nhds ENNReal.zero_lt_top)] with n hn
    exact memLp_iff.mpr hn
  obtain ⟨N, hN⟩ := (eventually_atTop.1 hErrMem)
  have hShiftNorm : Tendsto (fun n => eLpNorm (I (n + N)) 1 τ) atTop (𝓝 0) :=
    hINorm.comp (tendsto_add_atTop_nat N)
  have hShiftL1 : Tendsto
      (fun n => eLpNorm ((fun s => I (n + N) s) - (fun _ : α => 0)) (1 : ENNReal) τ)
      atTop (𝓝 0) := by
    have hShiftEq : (fun n => eLpNorm
        ((fun s => I (n + N) s) - (fun _ : α => 0)) (1 : ENNReal) τ) =
        fun n => eLpNorm (I (n + N)) 1 τ := by
      funext n
      exact congrArg (fun f : α → ℝ => eLpNorm f 1 τ) (by
        funext s
        simp)
    rw [hShiftEq]
    exact hShiftNorm
  have hShiftMeasure : TendstoInMeasure τ (fun n => I (n + N)) atTop (fun _ => (0 : ℝ)) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := (1 : ENNReal))
      (f := fun n s => I (n + N) s) (g := fun _ : α => 0) (by norm_num) hShiftL1
  obtain ⟨σ₀, hσ₀, hConv⟩ := hShiftMeasure.exists_seq_tendsto_ae
  let σ : ℕ → ℕ := fun n => σ₀ n + N
  have hσ : StrictMono σ := by
    intro m n hmn
    exact Nat.add_lt_add_right (hσ₀ hmn) N
  have hErrInt (n : ℕ) : Integrable (E (σ n)) (τ.prod ν) := by
    apply memLp_one_iff_integrable.mp
    exact hN (σ n) (by dsimp [σ]; omega)
  have hFₙInt (n : ℕ) : Integrable (fun z => Fₙ (σ n) z) (τ.prod ν) := by
    have hEq : (fun z => Fₙ (σ n) z) = fun z => E (σ n) z + F z := by
      funext z
      simp [E]
    rw [hEq]
    exact (hErrInt n).add hF
  have hFfiber : ∀ᵐ s ∂τ, Integrable (fun x => F (s, x)) ν :=
    (integrable_prod_iff hF.aestronglyMeasurable).mp hF |>.1
  have hFₙfiber (n : ℕ) : ∀ᵐ s ∂τ, Integrable (fun x => Fₙ (σ n) (s, x)) ν :=
    (integrable_prod_iff (hFₙInt n).aestronglyMeasurable).mp (hFₙInt n) |>.1
  have hFₙfiberAll : ∀ᵐ s ∂τ, ∀ n, Integrable (fun x => Fₙ (σ n) (s, x)) ν :=
    ae_all_iff.mpr hFₙfiber
  have hConv' : ∀ᵐ s ∂τ, Tendsto (fun n => I (σ n) s) atTop (𝓝 0) := by
    simpa [σ] using hConv
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [hFfiber, hFₙfiberAll, hConv'] with s hsF hsFₙ hsConv
  have hSeqEq : (fun n => ∫ x, Fₙ (σ n) (s, x) ∂ν) =
      fun n => (∫ x, F (s, x) ∂ν) + I (σ n) s := by
    funext n
    have hSub : I (σ n) s =
        (∫ x, Fₙ (σ n) (s, x) ∂ν) - ∫ x, F (s, x) ∂ν := by
      dsimp [I, E]
      exact integral_sub (hsFₙ n) hsF
    linarith
  rw [hSeqEq]
  simpa using (tendsto_const_nhds.add hsConv)

end GKEK.Internal.Cauchy

end
