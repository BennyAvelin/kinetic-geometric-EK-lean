/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.ItemCauchyExistence

/-! # Adjoint evolution with terminal penalties -/

@[expose] public section

open MeasureTheory Set

namespace GKEK.Internal.Wells

private theorem adjointPenaltyEvolution_indicator_norm_le {α : Type*} (k : ℝ)
    (S : Set α) (x : α) :
    ‖k * S.indicator (fun _ => (1 : ℝ)) x‖ ≤ |k| := by
  by_cases hx : x ∈ S
  · simp [Set.indicator_of_mem, hx]
  · simp [Set.indicator, hx]

/-- Equation (eq:adjoint-penalty-evolution). Choose the adjoint whole-space Cauchy evolution with
zero initial data, source `k 1_A`, and absorption `k 1_{A°∪B°}`. -/
theorem adjoint_penalty_evolution {d : ℕ} (hd : 0 < d)
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (_q_a _q_b : GKEK.Pos d) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (_lam : ℝ) (A B : Set (GKEK.Phase d))
    (hA_closed : IsClosed A) (_hB_closed : IsClosed B)
    (_hAB : Disjoint A B) (k : ℝ) (hk : 0 < k) :
    let κ : GKEK.Phase d → ℝ :=
      fun x => k * Set.indicator (interior A ∪ interior B) (fun _ => (1 : ℝ)) x
    ∃ ustar : ℝ → GKEK.Phase d → ℝ,
      GKEK.Internal.Wells.kineticCauchySolution .adjoint U hU_lip
        hU_nonneg hU_confined γ hγ ε hε (fun _ => 0)
        (fun z => k * Set.indicator A (fun _ => (1 : ℝ)) z.2) κ ustar := by
  let κ : GKEK.Phase d → ℝ :=
    fun x => k * Set.indicator (interior A ∪ interior B) (fun _ => (1 : ℝ)) x
  let g : ℝ × GKEK.Phase d → ℝ :=
    fun z => k * Set.indicator A (fun _ => (1 : ℝ)) z.2
  change ∃ ustar : ℝ → GKEK.Phase d → ℝ,
    GKEK.Internal.Wells.kineticCauchySolution .adjoint U hU_lip
      hU_nonneg hU_confined γ hγ ε hε (fun _ => 0) g κ ustar
  have hA_meas : MeasurableSet A := hA_closed.measurableSet
  have hκ_meas_global : Measurable κ := by
    dsimp [κ]
    exact measurable_const.mul <| Measurable.indicator measurable_const
      (measurableSet_interior.union measurableSet_interior)
  have hg_meas_global : Measurable g := by
    dsimp [g]
    exact measurable_const.mul <|
      (Measurable.indicator measurable_const hA_meas).comp measurable_snd
  have hf_meas : GKEK.MeasurableOnDomain Set.univ (fun _ : GKEK.Phase d => (0 : ℝ)) := by
    change Measurable (fun _ : {x : GKEK.Phase d // x ∈ Set.univ} => (0 : ℝ))
    exact measurable_const
  have hκ_meas : GKEK.MeasurableOnDomain Set.univ κ := by
    unfold GKEK.MeasurableOnDomain
    exact hκ_meas_global.comp measurable_subtype_coe
  have hg_meas : GKEK.MeasurableOnDomain
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) g := by
    unfold GKEK.MeasurableOnDomain
    exact hg_meas_global.comp measurable_subtype_coe
  have hf_bound : GKEK.EssentiallyBoundedOn volume Set.univ
      (fun _ : GKEK.Phase d => (0 : ℝ)) := by
    unfold GKEK.EssentiallyBoundedOn
    exact memLp_top_const (μ := volume.restrict Set.univ) (0 : ℝ)
  have hκ_bound : GKEK.EssentiallyBoundedOn volume Set.univ κ := by
    unfold GKEK.EssentiallyBoundedOn
    apply memLp_top_of_bound (μ := volume.restrict Set.univ)
      hκ_meas_global.aestronglyMeasurable |k|
    filter_upwards [] with x
    exact adjointPenaltyEvolution_indicator_norm_le k (interior A ∪ interior B) x
  have hg_bound : GKEK.EssentiallyBoundedOn volume
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) g := by
    unfold GKEK.EssentiallyBoundedOn
    apply memLp_top_of_bound
      (μ := volume.restrict (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
      hg_meas_global.aestronglyMeasurable |k|
    filter_upwards [] with z
    exact adjointPenaltyEvolution_indicator_norm_le k A z.2
  have hκ_nonneg : ∀ᵐ x ∂volume, 0 ≤ κ x := by
    filter_upwards [] with x
    by_cases hx : x ∈ interior A ∪ interior B
    · simp [κ, hx, hk.le]
    · simp [κ, hx]
  obtain ⟨ustar, hustar, _hunique, _hshift⟩ :=
    GKEK.Internal.Wells.cauchy_existence hd .adjoint U hU_lip hU_nonneg
      hU_confined γ ε hγ hε (fun _ => 0) g κ hf_meas hg_meas hκ_meas
      hf_bound hg_bound hκ_bound hκ_nonneg
  exact ⟨ustar, hustar⟩

end GKEK.Internal.Wells
