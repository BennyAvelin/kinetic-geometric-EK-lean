/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs

/-! # Penalty data for the kinetic lifting estimate -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace GKEK.Internal.Capacity

/-- The scaled absorption and forcing data for a step in the proof of equation
(ca:eq:pde-lifting-selection) are essentially bounded, and the forcing agrees almost everywhere with
the absorption times the fixed boundary lifting. -/
theorem pde_lifting_penalty_data {d : ℕ}
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (f : GKEK.Phase d → ℝ) (hf : IsKineticBoundaryLifting A.1 B.1 f)
    (hAint : A.1.indicator (fun _ => (1 : ℝ)) =ᵐ[volume]
      (interior A.1).indicator (fun _ => (1 : ℝ)))
    (k : ℝ) (hk : 0 < k) :
    let κ : GKEK.Phase d → ℝ :=
      fun x => k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x
    let a : GKEK.Phase d → ℝ :=
      fun x => k * A.1.indicator (fun _ => (1 : ℝ)) x
    EssentiallyBoundedOn volume Set.univ κ ∧
      (∀ᵐ x ∂volume, 0 ≤ κ x) ∧
      EssentiallyBoundedOn volume Set.univ a ∧
      a =ᵐ[volume] (fun x => κ x * f x) := by
  classical
  let κ : GKEK.Phase d → ℝ :=
    fun x => k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x
  let a : GKEK.Phase d → ℝ :=
    fun x => k * A.1.indicator (fun _ => (1 : ℝ)) x
  obtain ⟨Ω, hΩ, hAcl⟩ := A.2
  have hAclosed : IsClosed A.1 := by
    rw [hAcl]
    exact isClosed_closure
  obtain ⟨hfTest, OA, OB, hOAopen, hOBopen, hAOA, hBOB, hdisj, hfA, hfB⟩ := hf
  have hκmeas : Measurable κ := by
    dsimp [κ]
    exact measurable_const.mul
      (measurable_const.indicator
        (isOpen_interior.measurableSet.union isOpen_interior.measurableSet))
  have hκbound : EssentiallyBoundedOn volume Set.univ κ := by
    unfold EssentiallyBoundedOn
    apply memLp_top_of_bound
      (hκmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self) k
    filter_upwards with x
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ interior A.1 ∪ interior B.1
    · simp [κ, hx, abs_of_pos hk]
    · simp [κ, hx, hk.le]
  have hκnonneg : ∀ᵐ x ∂volume, 0 ≤ κ x := by
    filter_upwards with x
    by_cases hx : x ∈ interior A.1 ∪ interior B.1
    · simp [κ, hx, hk.le]
    · simp [κ, hx]
  have hameas : Measurable a := by
    dsimp [a]
    exact measurable_const.mul (measurable_const.indicator hAclosed.measurableSet)
  have habound : EssentiallyBoundedOn volume Set.univ a := by
    unfold EssentiallyBoundedOn
    apply memLp_top_of_bound
      (hameas.aestronglyMeasurable.mono_measure Measure.restrict_le_self) k
    filter_upwards with x
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ A.1
    · simp [a, hx, abs_of_pos hk]
    · simp [a, hx, hk.le]
  have hκf : ∀ x, κ x * f x =
      k * (interior A.1).indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hxA : x ∈ interior A.1
    · have hx : x ∈ A.1 := interior_subset hxA
      have hfx : f x = 1 := hfA x (hAOA hx)
      simp [κ, hxA, hfx]
    · by_cases hxB : x ∈ interior B.1
      · have hx : x ∈ B.1 := interior_subset hxB
        have hfx : f x = 0 := hfB x (hBOB hx)
        simp [κ, hxA, hxB, hfx]
      · simp [κ, hxA, hxB]
  have hidentity : a =ᵐ[volume] (fun x => κ x * f x) := by
    filter_upwards [hAint] with x hx
    change k * A.1.indicator (fun _ => (1 : ℝ)) x = κ x * f x
    rw [hx]
    exact (hκf x).symm
  exact ⟨hκbound, hκnonneg, habound, hidentity⟩

end GKEK.Internal.Capacity

end
