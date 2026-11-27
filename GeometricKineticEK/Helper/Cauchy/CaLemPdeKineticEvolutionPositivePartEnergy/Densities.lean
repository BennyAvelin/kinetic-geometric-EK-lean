/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Integrability of positive-part energy densities
-/

@[expose] public section

open MeasureTheory

namespace GKEK.Internal.Cauchy

/-- The positive part energy step in the proof of Lemma (ca:lem:pde-kinetic-evolution). -/
theorem positivePartEnergyDensities {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (w g k D A : X → ℝ)
    (hw : MemLp w ⊤ ν) (hg : MemLp g ⊤ ν) (hk : MemLp k ⊤ ν)
    (hD : Integrable D ν)
    (hA : A =ᵐ[ν] fun z => if 0 < w z then D z else 0) :
    MemLp (fun z => max (w z) 0 ^ 2 / 2) ⊤ ν ∧
      Integrable A ν ∧
      Integrable (fun z => k z * max (w z) 0 ^ 2) ν ∧
      Integrable (fun z => g z * max (w z) 0) ν := by
  classical
  have hwPlus : MemLp (fun z => max (w z) 0) ⊤ ν := hw.pos_part
  have hProductSquare :
      ((fun z => max (w z) 0) * (fun z => max (w z) 0)) =
        (fun z => max (w z) 0 ^ 2) := by
    funext z
    simp [pow_two]
  have hwSquare : MemLp (fun z => max (w z) 0 ^ 2) ⊤ ν := by
    rw [← hProductSquare]
    exact hwPlus.mul hwPlus
  have hwEnergy : MemLp (fun z => max (w z) 0 ^ 2 / 2) ⊤ ν := by
    simpa only [div_eq_mul_inv, pow_two] using hwSquare.mul_const (2 : ℝ)⁻¹
  have hkEnergy : Integrable (fun z => k z * max (w z) 0 ^ 2) ν := by
    exact MemLp.integrable (q := ⊤) (by norm_num) (hk.mul hwSquare)
  have hgPositive : Integrable (fun z => g z * max (w z) 0) ν := by
    exact MemLp.integrable (q := ⊤) (by norm_num) (hg.mul hwPlus)
  have hzero : AEStronglyMeasurable (fun _ : X => (0 : ℝ)) ν := aestronglyMeasurable_const
  have hpositive : NullMeasurableSet {z | 0 < w z} ν :=
    nullMeasurableSet_lt hzero.aemeasurable hw.aestronglyMeasurable.aemeasurable
  have hIndicator : Integrable ({z | 0 < w z}.indicator D) ν :=
    hD.indicator₀ hpositive
  have hCondition :
      (fun z => if 0 < w z then D z else 0) =ᵐ[ν] ({z | 0 < w z}.indicator D) := by
    filter_upwards [] with z
    by_cases hz : 0 < w z <;> simp [hz]
  refine ⟨hwEnergy, ?_, hkEnergy, hgPositive⟩
  exact hIndicator.congr (hCondition.symm.trans hA.symm)

end GKEK.Internal.Cauchy
