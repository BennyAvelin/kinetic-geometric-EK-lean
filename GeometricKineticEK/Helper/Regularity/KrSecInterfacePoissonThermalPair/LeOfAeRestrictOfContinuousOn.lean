/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Order.Lattice

/-! # Continuous extension of an almost everywhere inequality -/

@[expose] public section

open MeasureTheory

namespace GKEK.Internal.Regularity

/-- A step in the proof of the translated strong Harnack pair containing the thermal origin: a
continuous inequality that holds almost everywhere on an open set holds at every point of that set.
-/
theorem le_of_ae_restrict_of_continuousOn {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure] {V : Set X} {f g : X → ℝ}
    (hV : IsOpen V) (hf : ContinuousOn f V) (hg : ContinuousOn g V)
    (hle : ∀ᵐ x ∂μ.restrict V, f x ≤ g x) : ∀ x ∈ V, f x ≤ g x := by
  have hmin : ContinuousOn (fun x => min (f x) (g x)) V := hf.inf hg
  have hae : (fun x => min (f x) (g x)) =ᵐ[μ.restrict V] f := by
    filter_upwards [hle] with x hx
    exact min_eq_left hx
  have heq := MeasureTheory.Measure.eqOn_open_of_ae_eq hae hV hmin hf
  intro x hx
  rw [← heq hx]
  exact min_le_right (f x) (g x)

end GKEK.Internal.Regularity
