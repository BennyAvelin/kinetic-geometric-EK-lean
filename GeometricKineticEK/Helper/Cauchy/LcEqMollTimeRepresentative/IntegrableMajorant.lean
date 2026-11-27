/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Integrability of a time majorant
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Cauchy

/-- The time representative step in the proof of the mollified equation through the initial time;
the interval `L²` bound implies integrability of the real time majorant used in the mollified
representative. -/
theorem lionsIntegrable_timeMajorant (T C : ℝ) (b : ℝ → ℝ≥0∞)
    (hb : MemLp b 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    Integrable ((Ioo (0 : ℝ) T).indicator (fun t => C * (b t).toReal)) volume := by
  let μ := volume.restrict (Ioo (0 : ℝ) T)
  have hbInt : Integrable b μ := MemLp.integrable (by norm_num) hb
  have hbFinite : ∫⁻ t, b t ∂μ < ∞ := by
    simpa [hasFiniteIntegral_iff_eNorm] using hbInt.hasFiniteIntegral
  have hbToReal : Integrable (fun t => (b t).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hbInt.aemeasurable hbFinite.ne
  rw [integrable_indicator_iff measurableSet_Ioo]
  exact hbToReal.const_mul C

end GKEK.Internal.Cauchy
