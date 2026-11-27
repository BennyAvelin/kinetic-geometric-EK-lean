/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.CaEqPdeLiftingSelection.CauchySub
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolution

/-! # Almost-everywhere Cauchy lifting bound -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Capacity

private theorem pdeLiftingCauchyTestAtInitialZero {d : ℕ} {T : ℝ}
    {ψ : ℝ × GKEK.Phase d → ℝ}
    (hψD : tsupport ψ ⊆ Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))
    (x : GKEK.Phase d) : ψ (0, x) = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hz
  have hz0 : (0 : ℝ) ∈ Ioo 0 T := by
    simpa using (hψD hz).1
  exact (lt_irrefl 0) (Set.mem_Ioo.mp hz0).1

private theorem pdeLiftingCauchyTestTerminalDisjoint {d : ℕ} {T : ℝ}
    {ψ : ℝ × GKEK.Phase d → ℝ}
    (hψD : tsupport ψ ⊆ Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) :
    Disjoint (tsupport ψ) ({T} ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
  apply Set.disjoint_left.mpr
  intro z hzSupport hzTerminal
  have hzT : z.1 = T := by simpa using hzTerminal.1
  have hztop : z.1 < T := (Set.mem_Ioo.mp (hψD hzSupport).1).2
  rw [hzT] at hztop
  exact (lt_irrefl T) hztop

private theorem pdeLiftingCauchySolutionSubSuper {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (γ ε T : ℝ) (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hu : GKEK.IsKineticCauchySolution direction U γ ε T f g κ u) :
    GKEK.IsKineticCauchySubsolution direction U γ ε T f g κ u ∧
      GKEK.IsKineticCauchySupersolution direction U γ ε T f g κ u := by
  have hadm : GKEK.KineticCauchyComparisonAdmissible U ε T f g κ u :=
    ⟨hu.data.1, hu.data.2, hu.bounded, hu.graph,
      ⟨hu.slice_L2, hu.cont_L2⟩, hu.initial⟩
  constructor
  · refine ⟨hadm, ?_⟩
    intro ψ hψ hψD hψnonneg
    have hterminal : Disjoint (tsupport ψ)
        ({T} ×ˢ (Set.univ : Set (GKEK.Phase d))) :=
      pdeLiftingCauchyTestTerminalDisjoint hψD
    have hweak := hu.weak ψ ⟨hψ, hterminal⟩
    have hinitial : (∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards with x
      rw [pdeLiftingCauchyTestAtInitialZero hψD x]
      simp
    rw [hinitial, add_zero] at hweak
    exact le_of_eq hweak
  · refine ⟨hadm, ?_⟩
    intro ψ hψ hψD hψnonneg
    have hterminal : Disjoint (tsupport ψ)
        ({T} ×ˢ (Set.univ : Set (GKEK.Phase d))) :=
      pdeLiftingCauchyTestTerminalDisjoint hψD
    have hweak := hu.weak ψ ⟨hψ, hterminal⟩
    have hinitial : (∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards with x
      rw [pdeLiftingCauchyTestAtInitialZero hψD x]
      simp
    rw [hinitial, add_zero] at hweak
    exact ge_of_eq hweak

/-- A step in the proof of equation (ca:eq:pde-lifting-selection): an almost-everywhere unit bound
on the difference of two initial data bounds the corresponding solution difference by the
homogeneous zero-source solution, in both signs. -/
theorem pde_lifting_cauchy_ae_bound {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U)
    (f₁ f₂ κ : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (u₁ u₂ varpi : ℝ → GKEK.Phase d → ℝ)
    (hu₁ : GKEK.IsKineticCauchySolution direction U γ ε T f₁ g κ u₁)
    (hu₂ : GKEK.IsKineticCauchySolution direction U γ ε T f₂ g κ u₂)
    (hvarpi : GKEK.IsKineticCauchySolution direction U γ ε T
      (fun _ => 1) (fun _ => 0) κ varpi)
    (hf : ∀ᵐ x ∂GKEK.gibbs U ε, |f₁ x - f₂ x| ≤ 1) :
    (u₁ T - u₂ T ≤ᵐ[GKEK.gibbs U ε] varpi T) ∧
      (u₂ T - u₁ T ≤ᵐ[GKEK.gibbs U ε] varpi T) := by
  have hdiff₁₂ := pde_lifting_cauchy_sub direction U γ ε T hγ hε hUlip hU0
    f₁ f₂ g g κ u₁ u₂ hu₁ hu₂
  have hdiff₁₂ : GKEK.IsKineticCauchySolution direction U γ ε T
      (fun x => f₁ x - f₂ x) (fun _ => 0) κ (fun t x => u₁ t x - u₂ t x) := by
    simpa only [sub_self] using hdiff₁₂
  have hdiff₂₁ := pde_lifting_cauchy_sub direction U γ ε T hγ hε hUlip hU0
    f₂ f₁ g g κ u₂ u₁ hu₂ hu₁
  have hdiff₂₁ : GKEK.IsKineticCauchySolution direction U γ ε T
      (fun x => f₂ x - f₁ x) (fun _ => 0) κ (fun t x => u₂ t x - u₁ t x) := by
    simpa only [sub_self] using hdiff₂₁
  have hdiff₁₂classes := pdeLiftingCauchySolutionSubSuper direction U γ ε T
    (fun x => f₁ x - f₂ x) (fun _ => 0) κ (fun t x => u₁ t x - u₂ t x) hdiff₁₂
  have hdiff₂₁classes := pdeLiftingCauchySolutionSubSuper direction U γ ε T
    (fun x => f₂ x - f₁ x) (fun _ => 0) κ (fun t x => u₂ t x - u₁ t x) hdiff₂₁
  have hvarpiclasses := pdeLiftingCauchySolutionSubSuper direction U γ ε T
    (fun _ => 1) (fun _ => 0) κ varpi hvarpi
  have hf₁₂ : ∀ᵐ x ∂GKEK.gibbs U ε, f₁ x - f₂ x ≤ 1 := by
    filter_upwards [hf] with x hx
    exact (abs_le.mp hx).2
  have hf₂₁ : ∀ᵐ x ∂GKEK.gibbs U ε, f₂ x - f₁ x ≤ 1 := by
    filter_upwards [hf] with x hx
    have hx' := (abs_le.mp hx).1
    linarith
  have hT : 0 < T := hu₁.data.1
  have hTmem : T ∈ Icc (0 : ℝ) T := ⟨hT.le, le_rfl⟩
  have hcompare := GKEK.Internal.Cauchy.pdeKineticEvolution hd U γ ε hγ hε hUlip
  have hbound₁₂ := hcompare.2.2.2.1 T hT hU0 hConf direction κ
    (fun x => f₁ x - f₂ x) (fun _ => 1) (fun _ => 0) (fun _ => 0)
    (fun t x => u₁ t x - u₂ t x) varpi hdiff₁₂classes.1 hvarpiclasses.2 hf₁₂
    (Filter.Eventually.of_forall fun _ => le_rfl)
  have hbound₂₁ := hcompare.2.2.2.1 T hT hU0 hConf direction κ
    (fun x => f₂ x - f₁ x) (fun _ => 1) (fun _ => 0) (fun _ => 0)
    (fun t x => u₂ t x - u₁ t x) varpi hdiff₂₁classes.1 hvarpiclasses.2 hf₂₁
    (Filter.Eventually.of_forall fun _ => le_rfl)
  exact ⟨hbound₁₂ T hTmem, hbound₂₁ T hTmem⟩

end GKEK.Internal.Capacity

end
