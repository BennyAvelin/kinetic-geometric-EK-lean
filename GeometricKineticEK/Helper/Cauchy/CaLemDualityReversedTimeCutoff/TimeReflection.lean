/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Time reflection on the cutoff interval
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace GKEK.Internal.Cauchy

private instance instCauchyDualityCutoffTimeReflectionVolumeNegInvariant :
    Measure.IsNegInvariant (volume : Measure ℝ) := by
  refine ⟨?_⟩
  change Measure.map Neg.neg (volume : Measure ℝ) = volume
  exact Measure.map_neg_eq_self volume

/-- The reversed time cutoff step in the proof of Lemma (ca:lem:duality); time reversal preserves
the interval used in the cutoff identity. -/
theorem dualityCutoffTimeReflection (s t : ℝ) :
    MeasurePreserving (fun τ : ℝ => t - τ)
      (volume.restrict (Ioo s (t - s))) (volume.restrict (Ioo s (t - s))) := by
  have hpre : (fun τ : ℝ => t - τ) ⁻¹' Ioo s (t - s) = Ioo s (t - s) := by
    ext τ
    simp only [mem_preimage, mem_Ioo]
    constructor
    · rintro ⟨h₁, h₂⟩
      constructor <;> linarith
    · rintro ⟨h₁, h₂⟩
      constructor <;> linarith
  have hreflect : MeasurePreserving (fun τ : ℝ => t - τ) volume volume :=
    volume.measurePreserving_sub_left t
  have hrestrict := hreflect.restrict_preimage (s := Ioo s (t - s)) measurableSet_Ioo
  simpa only [hpre] using hrestrict

end GKEK.Internal.Cauchy
