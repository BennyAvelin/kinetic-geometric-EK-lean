/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionStationaryLocalGradient.PhaseMollifierMass

/-!
# The mollified source term is bounded by its source mass
-/

@[expose] public section

open MeasureTheory

namespace GKEK.Internal.Cauchy

/-- The stationary local gradient step in the proof of Lemma (ca:lem:pde-kinetic-evolution), :
convolution against the normalized phase mollifier preserves the `L¹` mass bound needed for the
local gradient estimate. -/
theorem stationary_mollified_source_bound {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (r : Phase d → ℝ) (hr : MemLp r ⊤ volume)
    (a : Phase d → ℝ) (ha : Integrable a volume) :
    Integrable (fun y => r y * phaseMollify φ δ a y) volume ∧
      |∫ y, r y * phaseMollify φ δ a y ∂volume| ≤
        (eLpNorm r ⊤ volume).toReal * (∫ x, |a x| ∂volume) := by
  let k : Phase d → ℝ := phaseMollifier φ δ
  have hmass := stationary_phase_mollifier_mass φ hφ δ
  have htest := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hkcont : Continuous k := by
    exact (htest.1.1).continuous
  have hksupport : HasCompactSupport k := htest.1.2
  have hkint : Integrable k volume := hkcont.integrable_of_hasCompactSupport hksupport
  have hk_nonneg : ∀ x, 0 ≤ k x := hmass.1
  have hk_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖k x‖ ≤ M := by
    obtain ⟨M, hM⟩ := hkcont.bounded_above_of_compact_support hksupport
    refine ⟨M, ?_, hM⟩
    exact (norm_nonneg (k 0)).trans (hM 0)
  obtain ⟨M, hM_nonneg, hM⟩ := hk_bound
  have hkernel_integrable (x : Phase d) :
      Integrable (fun y => a y * k (x - y)) volume := by
    have hcont : Continuous (fun y : Phase d => k (x - y)) := by fun_prop
    exact ha.mul_bdd hcont.aestronglyMeasurable
      (ae_of_all _ fun y => hM (x - y))
  have hkernel_abs_integrable (x : Phase d) :
      Integrable (fun y => |a y| * k (x - y)) volume := by
    have hcont : Continuous (fun y : Phase d => k (x - y)) := by fun_prop
    exact ha.abs.mul_bdd hcont.aestronglyMeasurable
      (ae_of_all _ fun y => hM (x - y))
  have hmoll_le_abs (x : Phase d) :
      |phaseMollify φ δ a x| ≤ phaseMollify φ δ (fun y => |a y|) x := by
    calc
      |phaseMollify φ δ a x| =
          |∫ y, a y * k (x - y) ∂volume| := by
            simp [phaseMollify, k]
      _ ≤ ∫ y, |a y * k (x - y)| ∂volume := abs_integral_le_integral_abs
      _ ≤ ∫ y, |a y| * k (x - y) ∂volume := by
            exact integral_mono_ae (hkernel_integrable x).norm
              (hkernel_abs_integrable x)
              (ae_of_all _ fun y => by
                change |a y * k (x - y)| ≤ |a y| * k (x - y)
                rw [abs_mul, abs_of_nonneg (hk_nonneg (x - y))])
      _ = phaseMollify φ δ (fun y => |a y|) x := by
            simp [phaseMollify, k]
  have hmoll_abs_integrable :
      Integrable (fun x => phaseMollify φ δ (fun y => |a y|) x) volume := by
    change Integrable
      (MeasureTheory.convolution (fun y => |a y|) k
        (ContinuousLinearMap.mul ℝ ℝ) volume) volume
    exact ha.abs.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hkint
  have hmoll_abs_integral :
      (∫ x, phaseMollify φ δ (fun y => |a y|) x ∂volume) =
        ∫ y, |a y| ∂volume := by
    change (∫ x, (MeasureTheory.convolution (fun y => |a y|) k
      (ContinuousLinearMap.mul ℝ ℝ) volume) x ∂volume) = _
    rw [MeasureTheory.integral_convolution (L := ContinuousLinearMap.mul ℝ ℝ)
      ha.abs hkint]
    rw [show (∫ x, k x ∂volume) = 1 by simpa [k] using hmass.2]
    simp
  have hmoll_integrable :
      Integrable (fun x => phaseMollify φ δ a x) volume := by
    change Integrable
      (MeasureTheory.convolution a k (ContinuousLinearMap.mul ℝ ℝ) volume) volume
    exact ha.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hkint
  have hsource_integrable :
      Integrable (fun x => r x * phaseMollify φ δ a x) volume := by
    convert hmoll_integrable.mul_of_top_left hr using 1
    ext x
    simp [mul_comm]
  have hr_bound : ∀ᵐ x ∂volume,
      |r x| ≤ (eLpNorm r ⊤ volume).toReal := by
    simpa [lpNorm] using ae_le_lpNorm_exponent_top hr
  have hsource_bound : ∀ᵐ x ∂volume,
      |r x * phaseMollify φ δ a x| ≤
        (eLpNorm r ⊤ volume).toReal *
          phaseMollify φ δ (fun y => |a y|) x := by
    filter_upwards [hr_bound] with x hx
    rw [abs_mul]
    exact mul_le_mul hx (hmoll_le_abs x) (abs_nonneg _) (ENNReal.toReal_nonneg)
  have hconvR_integrable : Integrable
      (fun x => (eLpNorm r ⊤ volume).toReal *
        phaseMollify φ δ (fun y => |a y|) x) volume := by
    simpa [mul_comm] using
      hmoll_abs_integrable.const_mul (eLpNorm r ⊤ volume).toReal
  have hbound_integral := integral_mono_ae hsource_integrable.norm
    hconvR_integrable hsource_bound
  have hbound_integral' :
      (∫ x, |r x * phaseMollify φ δ a x| ∂volume) ≤
        (eLpNorm r ⊤ volume).toReal *
          ∫ x, phaseMollify φ δ (fun y => |a y|) x ∂volume := by
    calc
      (∫ x, |r x * phaseMollify φ δ a x| ∂volume) ≤
          ∫ x, (eLpNorm r ⊤ volume).toReal *
            phaseMollify φ δ (fun y => |a y|) x ∂volume := by
              simpa only [Real.norm_eq_abs] using hbound_integral
      _ = (eLpNorm r ⊤ volume).toReal *
          ∫ x, phaseMollify φ δ (fun y => |a y|) x ∂volume := by
            rw [integral_const_mul]
  refine ⟨hsource_integrable, ?_⟩
  calc
    |∫ x, r x * phaseMollify φ δ a x ∂volume| ≤
        ∫ x, |r x * phaseMollify φ δ a x| ∂volume := abs_integral_le_integral_abs
    _ ≤ (eLpNorm r ⊤ volume).toReal *
        ∫ x, phaseMollify φ δ (fun y => |a y|) x ∂volume := hbound_integral'
    _ = (eLpNorm r ⊤ volume).toReal * ∫ x, |a x| ∂volume := by
          rw [hmoll_abs_integral]

end GKEK.Internal.Cauchy
