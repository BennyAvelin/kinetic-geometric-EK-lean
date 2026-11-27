/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolution
public import GeometricKineticEK.Helper.Wells.ItemCauchyComparisonOrderedAbsorption

/-! # Comparison and contraction for the whole-space kinetic Cauchy equation -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Wells

private theorem cauchyComparisonTestInitialZero {d : ℕ} {T : ℝ}
    {ψ : ℝ × GKEK.Phase d → ℝ}
    (hψD : tsupport ψ ⊆ Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))
    (x : GKEK.Phase d) : ψ (0, x) = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hz
  have ht := (hψD hz).1
  exact (not_lt_of_ge le_rfl) ht.1

private theorem cauchyComparisonTestTerminalDisjoint {d : ℕ} {T : ℝ}
    {ψ : ℝ × GKEK.Phase d → ℝ}
    (hψD : tsupport ψ ⊆ Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) :
    Disjoint (tsupport ψ) ({T} ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
  apply Set.disjoint_left.mpr
  intro z hzSupport hzTerminal
  have hzT : z.1 = T := by simpa using hzTerminal.1
  have hztop := (Set.mem_Ioo.mp (hψD hzSupport).1).2
  rw [hzT] at hztop
  exact (lt_irrefl T) hztop

local instance instWellsItemCauchyComparisonGibbsSFinite {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) : SFinite (GKEK.gibbs U ε) := by
  rw [GKEK.gibbs]
  infer_instance

private theorem cauchyComparisonSolutionToSubsolution {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (γ ε T : ℝ) (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hu : GKEK.IsKineticCauchySolution direction U γ ε T f g κ u) :
    GKEK.IsKineticCauchySubsolution direction U γ ε T f g κ u := by
  refine ⟨⟨hu.data.1, hu.data.2, hu.bounded, hu.graph,
    ⟨hu.slice_L2, hu.cont_L2⟩, hu.initial⟩, ?_⟩
  intro ψ hψ hψD hψnonneg
  have hweak := hu.weak ψ ⟨hψ, cauchyComparisonTestTerminalDisjoint hψD⟩
  have hinitial : (∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε) = 0 := by
    have hzero : ∀ x, ψ (0, x) = 0 :=
      fun x => cauchyComparisonTestInitialZero hψD x
    have hzeroAE : (fun x => f x * ψ (0, x)) =ᵐ[GKEK.gibbs U ε]
        (fun _ => 0) := by
      filter_upwards [] with x
      simp [hzero x]
    rw [integral_congr_ae hzeroAE]
    simp
  rw [hweak, hinitial]
  simp

private theorem cauchyComparisonSolutionToSupersolution {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (γ ε T : ℝ) (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hu : GKEK.IsKineticCauchySolution direction U γ ε T f g κ u) :
    GKEK.IsKineticCauchySupersolution direction U γ ε T f g κ u := by
  refine ⟨⟨hu.data.1, hu.data.2, hu.bounded, hu.graph,
    ⟨hu.slice_L2, hu.cont_L2⟩, hu.initial⟩, ?_⟩
  intro ψ hψ hψD hψnonneg
  have hweak := hu.weak ψ ⟨hψ, cauchyComparisonTestTerminalDisjoint hψD⟩
  have hinitial : (∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε) = 0 := by
    have hzero : ∀ x, ψ (0, x) = 0 :=
      fun x => cauchyComparisonTestInitialZero hψD x
    have hzeroAE : (fun x => f x * ψ (0, x)) =ᵐ[GKEK.gibbs U ε]
        (fun _ => 0) := by
      filter_upwards [] with x
      simp [hzero x]
    rw [integral_congr_ae hzeroAE]
    simp
  rw [hweak, hinitial]
  simp

private theorem cauchyComparisonSourceOrderOnStrip' {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ)
    (g₁ g₂ : ℝ × GKEK.Phase d → ℝ)
    (hsource : ∀ᵐ z ∂((volume.prod (GKEK.gibbs U ε)).restrict
      (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)))), g₁ z ≤ g₂ z) :
    ∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)), g₁ z ≤ g₂ z := by
  have hmeasure : (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε) ≤
      (volume.prod (GKEK.gibbs U ε)).restrict
        (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    apply Measure.restrict_mono_set
    rintro ⟨t, x⟩ ht
    exact Set.mem_prod.mpr ⟨Set.mem_Ioi.mpr (Set.mem_Ioo.mp ht.1).1,
      Set.mem_univ x⟩
  exact ae_mono hmeasure hsource

private theorem cauchyComparisonSolutionComponents {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (γ ε T : ℝ) (f₁ f₂ : GKEK.Phase d → ℝ)
    (g₁ g₂ : ℝ × GKEK.Phase d → ℝ) (κ : GKEK.Phase d → ℝ)
    (u₁ u₂ : ℝ → GKEK.Phase d → ℝ)
    (hu₁ : GKEK.IsKineticCauchySolution direction U γ ε T f₁ g₁ κ u₁)
    (hu₂ : GKEK.IsKineticCauchySolution direction U γ ε T f₂ g₂ κ u₂) :
    GKEK.IsKineticCauchySubsolution direction U γ ε T f₁ g₁ κ u₁ ∧
      GKEK.IsKineticCauchySupersolution direction U γ ε T f₂ g₂ κ u₂ := by
  exact ⟨cauchyComparisonSolutionToSubsolution direction U γ ε T f₁ g₁ κ u₁ hu₁,
    cauchyComparisonSolutionToSupersolution direction U γ ε T f₂ g₂ κ u₂ hu₂⟩

/-- Item (item:cauchy-comparison). Ordered data and sources give comparison, common sources and
absorption give positive-part `L²` contraction, and increasing the absorption decreases the
solution. -/
theorem cauchy_comparison {d : ℕ} (hd : 1 ≤ d)
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) :
    (∀ f₁ f₂ : GKEK.Phase d → ℝ,
      ∀ g₁ g₂ : ℝ × GKEK.Phase d → ℝ,
      ∀ κ : GKEK.Phase d → ℝ,
      ∀ u₁ u₂ : ℝ → GKEK.Phase d → ℝ,
        (∀ᵐ x ∂GKEK.gibbs U ε, f₁ x ≤ f₂ x) →
        (∀ᵐ z ∂((volume.prod (GKEK.gibbs U ε)).restrict
          (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)))), g₁ z ≤ g₂ z) →
        GKEK.Internal.Wells.kineticCauchySolution direction U hU_lip
          hU_nonneg hU_confined γ hγ ε hε f₁ g₁ κ u₁ →
        GKEK.Internal.Wells.kineticCauchySolution direction U hU_lip
          hU_nonneg hU_confined γ hγ ε hε f₂ g₂ κ u₂ →
        ∀ t, 0 ≤ t → u₁ t ≤ᵐ[GKEK.gibbs U ε] u₂ t) ∧
    (∀ f₁ f₂ : GKEK.Phase d → ℝ,
      ∀ g : ℝ × GKEK.Phase d → ℝ,
      ∀ κ : GKEK.Phase d → ℝ,
      ∀ u₁ u₂ : ℝ → GKEK.Phase d → ℝ,
        GKEK.Internal.Wells.kineticCauchySolution direction U hU_lip
          hU_nonneg hU_confined γ hγ ε hε f₁ g κ u₁ →
        GKEK.Internal.Wells.kineticCauchySolution direction U hU_lip
          hU_nonneg hU_confined γ hγ ε hε f₂ g κ u₂ →
        ∀ t, 0 ≤ t →
          eLpNorm (fun x => max (u₁ t x - u₂ t x) 0) 2 (GKEK.gibbs U ε) ≤
            eLpNorm (fun x => max (f₁ x - f₂ x) 0) 2 (GKEK.gibbs U ε)) ∧
    (∀ f : GKEK.Phase d → ℝ,
      ∀ g : ℝ × GKEK.Phase d → ℝ,
      ∀ κ₁ κ₂ : GKEK.Phase d → ℝ,
      ∀ u₁ u₂ : ℝ → GKEK.Phase d → ℝ,
        (∀ x, 0 ≤ f x) →
        (∀ᵐ z ∂((volume.prod (GKEK.gibbs U ε)).restrict
          (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)))), 0 ≤ g z) →
        (∀ x, κ₂ x ≤ κ₁ x) →
        GKEK.Internal.Wells.kineticCauchySolution direction U hU_lip
          hU_nonneg hU_confined γ hγ ε hε f g κ₁ u₁ →
        GKEK.Internal.Wells.kineticCauchySolution direction U hU_lip
          hU_nonneg hU_confined γ hγ ε hε f g κ₂ u₂ →
        ∀ t, 0 ≤ t → u₁ t ≤ᵐ[GKEK.gibbs U ε] u₂ t) := by
  classical
  have hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U := hU_confined
  refine ⟨?_, ?_, ?_⟩
  · intro f₁ f₂ g₁ g₂ κ u₁ u₂ hf hg hu₁ hu₂ t ht
    rcases hu₁ with ⟨_, _, _, _, _, _, _, hsol₁⟩
    rcases hu₂ with ⟨_, _, _, _, _, _, _, hsol₂⟩
    let T : ℝ := t + 1
    have hT : 0 < T := by dsimp [T]; linarith
    have htT : t ∈ Icc 0 T := by
      constructor
      · exact ht
      · dsimp [T]
        linarith
    have hu₁T := hsol₁ T hT
    have hu₂T := hsol₂ T hT
    have hEvolution := GKEK.Internal.Cauchy.pdeKineticEvolution
      hd U γ ε hγ hε hU_lip
    have hComparison := hEvolution.2.2.2.1
    have hgT := cauchyComparisonSourceOrderOnStrip' U ε T g₁ g₂ hg
    have hcomponents := cauchyComparisonSolutionComponents
      direction U γ ε T f₁ f₂ g₁ g₂ κ u₁ u₂ hu₁T hu₂T
    exact hComparison T hT hU_nonneg hConf direction κ f₁ f₂ g₁ g₂ u₁ u₂
      hcomponents.1 hcomponents.2 hf hgT t htT
  · intro f₁ f₂ g κ u₁ u₂ hu₁ hu₂ t ht
    rcases hu₁ with ⟨_, _, _, _, _, _, _, hsol₁⟩
    rcases hu₂ with ⟨_, _, _, _, _, _, _, hsol₂⟩
    let T : ℝ := t + 1
    have hT : 0 < T := by dsimp [T]; linarith
    have htT : t ∈ Icc 0 T := by
      constructor
      · exact ht
      · dsimp [T]
        linarith
    have ht₀ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    have hu₁T := hsol₁ T hT
    have hu₂T := hsol₂ T hT
    have hEvolution := GKEK.Internal.Cauchy.pdeKineticEvolution
      hd U γ ε hγ hε hU_lip
    have hContraction := hEvolution.2.2.2.2.1
    have hreal := hContraction T hT hU_nonneg hConf direction κ f₁ f₂ g u₁ u₂
      hu₁T hu₂T t htT
    have hLpAt : MemLp (fun x => max (u₁ t x - u₂ t x) 0)
        (2 : ℝ≥0∞) (GKEK.gibbs U ε) :=
      ((hu₁T.slice_L2 t htT).sub (hu₂T.slice_L2 t htT)).pos_part
    have hLpInitial : MemLp (fun x => max (f₁ x - f₂ x) 0)
        (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
      have hf₁ : MemLp f₁ (2 : ℝ≥0∞) (GKEK.gibbs U ε) :=
        (memLp_congr_ae hu₁T.initial).mp (hu₁T.slice_L2 0 ht₀)
      have hf₂ : MemLp f₂ (2 : ℝ≥0∞) (GKEK.gibbs U ε) :=
        (memLp_congr_ae hu₂T.initial).mp (hu₂T.slice_L2 0 ht₀)
      exact (hf₁.sub hf₂).pos_part
    exact (ENNReal.toReal_le_toReal hLpAt.eLpNorm_ne_top
      hLpInitial.eLpNorm_ne_top).1 hreal
  · intro f g κ₁ κ₂ u₁ u₂ hf hg hκ hu₁ hu₂
    have hfAE : ∀ᵐ x ∂GKEK.gibbs U ε, 0 ≤ f x :=
      Filter.Eventually.of_forall hf
    have hκAE : ∀ᵐ x ∂GKEK.gibbs U ε, κ₂ x ≤ κ₁ x :=
      Filter.Eventually.of_forall hκ
    exact (GKEK.Internal.Wells.cauchy_ordered_absorption hd direction U
      hU_lip hU_nonneg hU_confined γ ε hγ hε f g κ₁ κ₂ u₁ u₂ hfAE hg hκAE
      hu₁ hu₂).2.2.2

end GKEK.Internal.Wells

end
