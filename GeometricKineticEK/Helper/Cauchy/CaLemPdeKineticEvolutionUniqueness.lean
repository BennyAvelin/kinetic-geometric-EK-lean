/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison

/-!
# Uniqueness for the forward kinetic Cauchy equation
-/

@[expose] public section

open MeasureTheory Set

namespace GKEK.Internal.Cauchy

private theorem pdeKineticEvolutionUniqueness_testAtInitialZero {d : ℕ}
    {T : ℝ} {ψ : ℝ × Phase d → ℝ}
    (hψD : tsupport ψ ⊆ Ioo 0 T ×ˢ (Set.univ : Set (Phase d)))
    (x : Phase d) : ψ (0, x) = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hz
  have hz0 : (0 : ℝ) ∈ Ioo 0 T := by
    simpa using (hψD hz).1
  exact (lt_irrefl 0) (Set.mem_Ioo.mp hz0).1

private theorem pdeKineticEvolutionUniqueness_solutionSubsolution
    {d : ℕ} (U : Pos d → ℝ) (γ ε T : ℝ)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (hu : GKEK.IsKineticCauchySolution .forward U γ ε T f g κ u) :
    GKEK.IsKineticCauchySubsolution .forward U γ ε T f g κ u := by
  refine ⟨?_, ?_⟩
  · exact ⟨hu.data.1, hu.data.2, hu.bounded, hu.graph,
      ⟨hu.slice_L2, hu.cont_L2⟩, hu.initial⟩
  · intro ψ hψ hψD hψnonneg
    have hterminal : Disjoint (tsupport ψ)
        ({T} ×ˢ (Set.univ : Set (Phase d))) := by
      apply Set.disjoint_left.mpr
      intro z hzSupport hzTerminal
      have hzT : z.1 = T := by simpa using hzTerminal.1
      have hztop : z.1 < T := (Set.mem_Ioo.mp (hψD hzSupport).1).2
      rw [hzT] at hztop
      exact (lt_irrefl T) hztop
    have hweak := hu.weak ψ ⟨hψ, hterminal⟩
    have hinitial : (∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards with x
      rw [pdeKineticEvolutionUniqueness_testAtInitialZero hψD x]
      simp
    rw [hinitial, add_zero] at hweak
    exact le_of_eq hweak

private theorem pdeKineticEvolutionUniqueness_solutionSupersolution
    {d : ℕ} (U : Pos d → ℝ) (γ ε T : ℝ)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (hu : GKEK.IsKineticCauchySolution .forward U γ ε T f g κ u) :
    GKEK.IsKineticCauchySupersolution .forward U γ ε T f g κ u := by
  refine ⟨?_, ?_⟩
  · exact ⟨hu.data.1, hu.data.2, hu.bounded, hu.graph,
      ⟨hu.slice_L2, hu.cont_L2⟩, hu.initial⟩
  · intro ψ hψ hψD hψnonneg
    have hterminal : Disjoint (tsupport ψ)
        ({T} ×ˢ (Set.univ : Set (Phase d))) := by
      apply Set.disjoint_left.mpr
      intro z hzSupport hzTerminal
      have hzT : z.1 = T := by simpa using hzTerminal.1
      have hztop : z.1 < T := (Set.mem_Ioo.mp (hψD hzSupport).1).2
      rw [hzT] at hztop
      exact (lt_irrefl T) hztop
    have hweak := hu.weak ψ ⟨hψ, hterminal⟩
    have hinitial : (∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards with x
      rw [pdeKineticEvolutionUniqueness_testAtInitialZero hψD x]
      simp
    rw [hinitial, add_zero] at hweak
    exact ge_of_eq hweak

/-- The uniqueness step in the proof of Lemma (ca:lem:pde-kinetic-evolution): apply the
subsolution--supersolution comparison in both directions to obtain equality of the two solution
representatives in Gibbs `L²` at every time in the closed strip. -/
theorem pdeKineticEvolutionUniqueness {d : ℕ} (hd : 1 ≤ d)
    (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u v : ℝ → Phase d → ℝ)
    (hu : GKEK.IsKineticCauchySolution .forward U γ ε T f g κ u)
    (hv : GKEK.IsKineticCauchySolution .forward U γ ε T f g κ v) :
    ∀ t ∈ Icc 0 T, u t =ᵐ[GKEK.gibbs U ε] v t := by
  have huSub := pdeKineticEvolutionUniqueness_solutionSubsolution U γ ε T f g κ u hu
  have huSuper := pdeKineticEvolutionUniqueness_solutionSupersolution U γ ε T f g κ u hu
  have hvSub := pdeKineticEvolutionUniqueness_solutionSubsolution U γ ε T f g κ v hv
  have hvSuper := pdeKineticEvolutionUniqueness_solutionSupersolution U γ ε T f g κ v hv
  have hforward := pdeKineticEvolutionComparison hd U γ ε T hγ hε hT hLip hU0 hConf
    f f g g κ u v huSub hvSuper
    (Filter.Eventually.of_forall fun _ => le_rfl)
    (Filter.Eventually.of_forall fun _ => le_rfl)
  have hbackward := pdeKineticEvolutionComparison hd U γ ε T hγ hε hT hLip hU0 hConf
    f f g g κ v u hvSub huSuper
    (Filter.Eventually.of_forall fun _ => le_rfl)
    (Filter.Eventually.of_forall fun _ => le_rfl)
  intro t ht
  filter_upwards [hforward t ht, hbackward t ht] with x huv hvu
  exact le_antisymm huv hvu

end GKEK.Internal.Cauchy

end
