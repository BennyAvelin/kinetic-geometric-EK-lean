/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Phase

/-!
# Common equality of almost-everywhere phase slices
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology

namespace GKEK.Internal.Cauchy

/-- The time representative step in the proof of the mollified equation through the initial time;
this is the common-slice uniqueness step in the representative argument. -/
theorem lionsAe_eq_allPhasePoints {d : ℕ} (μ : Measure ℝ)
    (v w : ℝ × Phase d → ℝ)
    (hCont : ∀ᵐ t ∂μ,
      Continuous (fun x : Phase d => v (t, x)) ∧ Continuous (fun x : Phase d => w (t, x)))
    (hEq : ∀ x : Phase d, (fun t => v (t, x)) =ᵐ[μ] (fun t => w (t, x))) :
    ∀ᵐ t ∂μ, ∀ x : Phase d, v (t, x) = w (t, x) := by
  classical
  let xseq : ℕ → Phase d := TopologicalSpace.denseSeq (Phase d)
  have hxseq : DenseRange xseq := by
    change DenseRange (TopologicalSpace.denseSeq (Phase d))
    exact TopologicalSpace.denseRange_denseSeq (Phase d)
  have hseq : ∀ᵐ t ∂μ, ∀ n : ℕ, v (t, xseq n) = w (t, xseq n) := by
    exact ae_all_iff.mpr fun n => hEq (xseq n)
  filter_upwards [hCont, hseq] with t htCont htseq
  have hcomp : (fun n : ℕ => v (t, xseq n)) = fun n : ℕ => w (t, xseq n) := by
    funext n
    exact htseq n
  have hslice : (fun x : Phase d => v (t, x)) = fun x : Phase d => w (t, x) :=
    hxseq.equalizer htCont.1 htCont.2 hcomp
  intro x
  exact congrFun hslice x

end GKEK.Internal.Cauchy
