/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Integral.Prod

/-! # Integrability of averaged path functions -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace GKEK.Internal.Regularity

/-- The velocity drift step in the proof of the kinetic Poincaré inequality with error, following
the averaging step: a uniform bound on the nonnegative section integrals gives an integrable path
average with the same total bound. -/
theorem hpi_integrable_pathAverage_of_lintegral_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (K : α × ℝ → ℝ) (hK : Measurable K) (hK0 : ∀ a, 0 ≤ K a)
    (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      (∫⁻ a, ENNReal.ofReal (K (a, τ)) ∂μ) ≤ ENNReal.ofReal M) :
    let F := fun a => ∫ τ in Set.Icc (0 : ℝ) 1, K (a, τ) ∂volume
    Integrable F μ ∧ (∫ a, F a ∂μ) ≤ M := by
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let k : α × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (K z)
  have hk : Measurable k := ENNReal.measurable_ofReal.comp hK
  have hboundν : ∀ᵐ τ ∂ν, (∫⁻ a, k (a, τ) ∂μ) ≤ ENNReal.ofReal M := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    exact hbound τ hτ
  have hprod : (∫⁻ z, k z ∂μ.prod ν) ≤ ENNReal.ofReal M := by
    calc
      (∫⁻ z, k z ∂μ.prod ν) = ∫⁻ τ, ∫⁻ a, k (a, τ) ∂μ ∂ν :=
        lintegral_prod_symm k hk.aemeasurable
      _ ≤ ∫⁻ τ, ENNReal.ofReal M ∂ν := lintegral_mono_ae hboundν
      _ = ENNReal.ofReal M := by
        simp [ν, Real.volume_Icc]
  have hprod_lt : (∫⁻ z, k z ∂μ.prod ν) < ∞ :=
    hprod.trans_lt ENNReal.ofReal_lt_top
  have hK0prod : 0 ≤ᵐ[μ.prod ν] K := Filter.Eventually.of_forall hK0
  have hKfin : HasFiniteIntegral K (μ.prod ν) :=
    (hasFiniteIntegral_iff_ofReal hK0prod).2 (by simpa [k] using hprod_lt)
  have hKint : Integrable K (μ.prod ν) := ⟨hK.aestronglyMeasurable, hKfin⟩
  have hFint : Integrable (fun a => ∫ τ, K (a, τ) ∂ν) μ := hKint.integral_prod_left
  have hFident : (fun a => ∫ τ in Set.Icc (0 : ℝ) 1, K (a, τ) ∂volume) =
      (fun a => ∫ τ, K (a, τ) ∂ν) := by
    funext a
    rfl
  rw [hFident]
  constructor
  · exact hFint
  · have hnonneg : 0 ≤ᵐ[μ.prod ν] K := hK0prod
    have hreal : ENNReal.ofReal (∫ z, K z ∂μ.prod ν) = ∫⁻ z, k z ∂μ.prod ν := by
      exact ofReal_integral_eq_lintegral_ofReal hKint hnonneg
    have hboundReal : ENNReal.ofReal (∫ z, K z ∂μ.prod ν) ≤ ENNReal.ofReal M :=
      hreal ▸ hprod
    have htotal : (∫ z, K z ∂μ.prod ν) ≤ M :=
      (ENNReal.ofReal_le_ofReal_iff hM).1 hboundReal
    calc
      (∫ a, (∫ τ, K (a, τ) ∂ν) ∂μ) = ∫ z, K z ∂μ.prod ν :=
        (integral_prod K hKint).symm
      _ ≤ M := htotal

end GKEK.Internal.Regularity

end
