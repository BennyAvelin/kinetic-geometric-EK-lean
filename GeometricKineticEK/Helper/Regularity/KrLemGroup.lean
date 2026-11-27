/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrEqFubiniInv
public import GeometricKineticEK.Helper.Regularity.KrLemGroupLeftInvariance

/-! # Invariance of Lebesgue measure and kinetic operators

The invariance of Lebesgue measure and of the kinetic operators under the group law. -/

@[expose] public section

open MeasureTheory
open scoped ContDiff ENNReal

namespace GKEK.Internal.Regularity

/-- The invariance of Lebesgue measure and of the kinetic operators under the group law: the group
maps preserve Lebesgue measure, the kinetic operators are left-invariant, and position translations
are central. -/
theorem group {d : ℕ} (a : ℝ × GKEK.Phase d)
    (k h : ℝ × GKEK.Phase d → ℝ≥0∞) (hk : Measurable k) (hh : Measurable h)
    (u : ℝ × GKEK.Phase d → ℝ) (hu : ContDiff ℝ 2 u) :
    let jacobianFacts : Prop :=
      Function.Bijective (fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul a z) ∧
      Function.Bijective (fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul z a) ∧
      Function.Bijective (GKEK.kolmogorovInv (d := d)) ∧
      ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul a z) ∧
      ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul z a) ∧
      ContDiff ℝ ∞ (GKEK.kolmogorovInv (d := d)) ∧
      ∀ z,
        |LinearMap.det (fderiv ℝ (fun w : ℝ × GKEK.Phase d =>
          GKEK.kolmogorovMul a w) z).toLinearMap| = 1 ∧
        |LinearMap.det (fderiv ℝ (fun w : ℝ × GKEK.Phase d =>
          GKEK.kolmogorovMul w a) z).toLinearMap| = 1 ∧
        |LinearMap.det (fderiv ℝ (GKEK.kolmogorovInv (d := d)) z).toLinearMap| = 1
    let fubiniFacts : Prop :=
      (∀ z', ∫⁻ z : ℝ × GKEK.Phase d,
        k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂volume =
          ∫⁻ z : ℝ × GKEK.Phase d, k z ∂volume) ∧
      (∀ z, ∫⁻ z' : ℝ × GKEK.Phase d,
        k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂volume =
          ∫⁻ z' : ℝ × GKEK.Phase d, k z' ∂volume)
    let operatorFacts : Prop :=
      (∀ z : ℝ × GKEK.Phase d,
        GKEK.kineticTransport (fun w => u (GKEK.kolmogorovMul a w)) z =
          GKEK.kineticTransport u (GKEK.kolmogorovMul a z) ∧
        GKEK.gradP (fun w => u (GKEK.kolmogorovMul a w)) z =
          GKEK.gradP u (GKEK.kolmogorovMul a z) ∧
        GKEK.lapP (fun w => u (GKEK.kolmogorovMul a w)) z =
          GKEK.lapP u (GKEK.kolmogorovMul a z) ∧
        (GKEK.kineticTransport (fun w => u (GKEK.kolmogorovMul a w)) z -
          GKEK.lapP (fun w => u (GKEK.kolmogorovMul a w)) z) =
          (GKEK.kineticTransport u (GKEK.kolmogorovMul a z) -
            GKEK.lapP u (GKEK.kolmogorovMul a z))) ∧
      (∀ b : GKEK.Pos d, ∀ z : ℝ × GKEK.Phase d,
        GKEK.kolmogorovMul (0, GKEK.Phase.mk b 0) z =
          GKEK.kolmogorovMul z (0, GKEK.Phase.mk b 0))
    jacobianFacts ∧ fubiniFacts ∧ operatorFacts := by
  have _hhUsed : Measurable h := hh
  exact ⟨groupJacobians a, fubiniInv k hk, groupLeftInvariance a u hu⟩

end GKEK.Internal.Regularity

end
