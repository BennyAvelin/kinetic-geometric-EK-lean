/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Pos

/-!
# Measurability and compact bounds for the potential gradient
-/

@[expose] public noncomputable section

namespace GKEK.Internal.Cauchy

/-- A step in the proof of equation (ca:eq:kinetic-force-energy-error); the measurable gradient and
its compact bound used in the force-energy estimate. -/
theorem forceEnergyGradientOnCompact {d : ℕ} (U : Pos d → ℝ) (V : Set (Pos d))
    (hV : IsOpen V) (hU : LocallyLipschitzOn V U) (K : Set (Pos d))
    (hK : IsCompact K) (hKV : K ⊆ V) :
    Measurable (gradient U) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ q ∈ K, ‖gradient U q‖ ≤ M := by
  constructor
  · change Measurable (fun q : Pos d =>
      (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ U q))
    exact (InnerProductSpace.toDual ℝ (Pos d)).symm.continuous.measurable.comp
      (measurable_fderiv ℝ U)
  · obtain ⟨δ, hδ, hδV⟩ := hK.exists_cthickening_subset_open hV hKV
    let K₀ : Set (Pos d) := Metric.cthickening δ K
    have hK₀ : IsCompact K₀ := hK.cthickening
    obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK₀
      (hU.mono hδV)
    refine ⟨(L : ℝ), L.2, ?_⟩
    intro q hq
    have hqInterior : q ∈ interior K₀ := by
      apply Metric.thickening_subset_interior_cthickening
      apply Metric.mem_thickening_iff.mpr
      exact ⟨q, hq, by simpa using hδ⟩
    have hLInterior : LipschitzOnWith L U (interior K₀) := hL.mono interior_subset
    have hderiv := norm_fderiv_le_of_lipschitzOn ℝ
      (isOpen_interior.mem_nhds hqInterior) hLInterior
    calc
      ‖gradient U q‖ = ‖fderiv ℝ U q‖ := by
        rw [gradient]
        exact (InnerProductSpace.toDual ℝ (Pos d)).symm.norm_map _
      _ ≤ L := hderiv

end GKEK.Internal.Cauchy
