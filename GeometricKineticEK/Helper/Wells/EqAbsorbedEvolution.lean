/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.ItemCauchyExistence

/-! # Absorbed Cauchy evolution -/

@[expose] public section

open MeasureTheory Set Topology
open scoped ENNReal

namespace GKEK.Internal.Wells

/-- Equation (eq:absorbed-evolution), with the existence argument. The bounded nonnegative
absorption gives a forward Cauchy solution with datum one. -/
theorem absorbed_evolution {d : ℕ} (hd : 0 < d)
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (q_a q_b : GKEK.Pos d)
    (hqa_min : IsLocalMin U q_a) (hqb_min : IsLocalMin U q_b)
    (hqab : q_a ≠ q_b)
    (hminima : ∀ q, IsLocalMin U q → q = q_a ∨ q = q_b)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hε_le : ε ≤ 1)
    (lam : ℝ) (A B : Set (GKEK.Phase d))
    (hA_closed : IsClosed A) (hB_closed : IsClosed B)
    (hAB : Disjoint A B) (R k : ℝ)
    (hR : max (U q_a) (U q_b) < R) (hk : 1 ≤ k) :
    let κ : GKEK.Phase d → ℝ := fun x =>
      k * Set.indicator (interior A ∪ interior B) (fun _ => (1 : ℝ)) x +
        Set.indicator {x | R ≤ GKEK.ham U x} (fun _ => (1 : ℝ)) x
    ∃ varpi : ℝ → GKEK.Phase d → ℝ,
      GKEK.Internal.Wells.kineticCauchySolution .forward U hU_lip hU_nonneg
        hU_confined γ hγ ε hε (fun _ => 1) (fun _ => 0) κ varpi := by
  classical
  have _ := hqa_min
  have _ := hqb_min
  have _ := hqab
  have _ := hminima
  have _ := hε_le
  have _ := lam
  have _ := hA_closed
  have _ := hB_closed
  have _ := hAB
  have _ := hR
  let K : Set (GKEK.Phase d) := interior A ∪ interior B
  let H : Set (GKEK.Phase d) := {x | R ≤ GKEK.ham U x}
  let κ : GKEK.Phase d → ℝ := fun x =>
    k * Set.indicator K (fun _ => (1 : ℝ)) x +
      Set.indicator H (fun _ => (1 : ℝ)) x
  have hKmeas : MeasurableSet K :=
    (isOpen_interior.union isOpen_interior).measurableSet
  have hUcontinuous : Continuous U := hU_lip.continuous
  have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
    WithLp.continuous_fst 2 _ _
  have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
    WithLp.continuous_snd 2 _ _
  have hham : Continuous (GKEK.ham U) := by
    unfold GKEK.ham
    exact (hUcontinuous.comp hq).add
      (((continuous_norm.comp hp).pow 2).div_const 2)
  have hHmeas : MeasurableSet H := by
    have hHclosed : IsClosed H := by
      dsimp [H]
      exact isClosed_Ici.preimage hham
    exact hHclosed.measurableSet
  have hκmeas : Measurable κ := by
    dsimp [κ]
    exact (measurable_const.mul (measurable_const.indicator hKmeas)).add
      (measurable_const.indicator hHmeas)
  have hκDomain : GKEK.MeasurableOnDomain Set.univ κ := by
    change Measurable
      (fun x : {x : GKEK.Phase d // x ∈ (Set.univ : Set (GKEK.Phase d))} => κ x.1)
    exact hκmeas.comp measurable_subtype_coe
  have hκbound : GKEK.EssentiallyBoundedOn volume Set.univ κ := by
    unfold GKEK.EssentiallyBoundedOn
    apply memLp_top_of_bound
      (hκmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self) (k + 1)
    filter_upwards with x
    rw [Real.norm_eq_abs]
    by_cases hxK : x ∈ K <;> by_cases hxH : x ∈ H <;>
      simp [κ, hxK, hxH,
        abs_of_nonneg (show 0 ≤ k by linarith),
        abs_of_nonneg (show 0 ≤ k + 1 by linarith)] <;> linarith
  have hκnonneg : ∀ᵐ x ∂volume, 0 ≤ κ x := by
    filter_upwards with x
    by_cases hxK : x ∈ K <;> by_cases hxH : x ∈ H <;>
      simp [κ, hxK, hxH] <;> linarith
  have hfmeas : GKEK.MeasurableOnDomain Set.univ
      (fun _ : GKEK.Phase d => (1 : ℝ)) := by
    change Measurable
      (fun x : {x : GKEK.Phase d // x ∈ (Set.univ : Set (GKEK.Phase d))} => (1 : ℝ))
    exact measurable_const
  have hgnegs : GKEK.MeasurableOnDomain
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) := by
    change Measurable
      (fun z : {z : ℝ × GKEK.Phase d //
        z ∈ Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))} => (0 : ℝ))
    exact measurable_const
  have hfbound : GKEK.EssentiallyBoundedOn volume Set.univ
      (fun _ : GKEK.Phase d => (1 : ℝ)) := by
    unfold GKEK.EssentiallyBoundedOn
    exact memLp_top_const 1
  have hgbound : GKEK.EssentiallyBoundedOn volume
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) := by
    unfold GKEK.EssentiallyBoundedOn
    exact memLp_top_const 0
  obtain ⟨varpi, hvarpi, _hunique, _htranslate⟩ :=
    GKEK.Internal.Wells.cauchy_existence hd .forward U hU_lip hU_nonneg
      hU_confined γ ε hγ hε (fun _ => 1) (fun _ => 0) κ
      hfmeas hgnegs hκDomain hfbound hgbound hκbound hκnonneg
  exact ⟨varpi, hvarpi⟩

end GKEK.Internal.Wells

end
