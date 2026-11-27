/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.ItemCauchyExistenceGlobalEvolution
public import GeometricKineticEK.Helper.Wells.ItemCauchyExistenceTimeTranslation

/-! # Whole-space kinetic Cauchy existence -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Laplacian

namespace GKEK.Internal.Wells

private noncomputable def cauchyExistenceAdjustedSource {d : ℕ}
    (g₀ : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ) :
    ℝ × GKEK.Phase d → ℝ :=
  fun z => if 0 < z.1 then g z else g₀ z.2

private theorem cauchyExistence_adjustedSource_measurable {d : ℕ}
    (g₀ : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (hg : GKEK.MeasurableOnDomain
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) g) :
    GKEK.MeasurableOnDomain
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (cauchyExistenceAdjustedSource g₀ g) := by
  change Measurable (fun z : {z : ℝ × GKEK.Phase d //
    z ∈ Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))} =>
      cauchyExistenceAdjustedSource g₀ g z.1)
  change Measurable (fun z : {z : ℝ × GKEK.Phase d //
    z ∈ Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))} => g z.1) at hg
  have hEq : (fun z : {z : ℝ × GKEK.Phase d //
      z ∈ Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))} =>
        cauchyExistenceAdjustedSource g₀ g z.1) = fun z => g z.1 := by
    funext z
    have hz : 0 < z.1.1 := z.property.1
    simp [cauchyExistenceAdjustedSource, hz]
  rw [hEq]
  exact hg

private theorem cauchyExistence_adjustedSource_bound {d : ℕ}
    (g₀ : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (hg : GKEK.EssentiallyBoundedOn volume
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) g) :
    GKEK.EssentiallyBoundedOn volume
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (cauchyExistenceAdjustedSource g₀ g) := by
  have hEq : cauchyExistenceAdjustedSource g₀ g =ᵐ[
      volume.restrict (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)))] g := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with z hz
    have hz' : 0 < z.1 := hz.1
    simp [cauchyExistenceAdjustedSource, hz']
  unfold GKEK.EssentiallyBoundedOn at *
  exact (memLp_congr_ae hEq).mpr hg

private theorem cauchyExistence_adjustedSource_eq {d : ℕ}
    (g₀ : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (hg₀ : ∀ t : ℝ, 0 < t → ∀ x, g (t, x) = g₀ x) :
    cauchyExistenceAdjustedSource g₀ g = fun z => g₀ z.2 := by
  funext z
  by_cases ht : 0 < z.1
  · simp [cauchyExistenceAdjustedSource, ht, hg₀ z.1 ht z.2]
  · simp [cauchyExistenceAdjustedSource, ht]

private theorem cauchyExistence_solutionCongr {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (f : GKEK.Phase d → ℝ) (g₁ g₂ : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hg₂_meas : GKEK.MeasurableOnDomain
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) g₂)
    (hg₂_bound : GKEK.EssentiallyBoundedOn volume
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) g₂)
    (hEq : ∀ t : ℝ, 0 < t → ∀ x, g₁ (t, x) = g₂ (t, x))
    (hu : kineticCauchySolution direction U hU_lip hU_nonneg hU_confined
      γ hγ ε hε f g₁ κ u) :
    kineticCauchySolution direction U hU_lip hU_nonneg hU_confined
      γ hγ ε hε f g₂ κ u := by
  unfold kineticCauchySolution at hu ⊢
  rcases hu with ⟨hf_meas, hκ_meas, _hg₁_meas, hf_bound, hκ_bound,
    _hg₁_bound, hκ_nonneg, hstrips⟩
  refine ⟨hf_meas, hκ_meas, hg₂_meas, hf_bound, hκ_bound,
    hg₂_bound, hκ_nonneg, ?_⟩
  intro T hT
  rcases hstrips T hT with
    ⟨⟨hT', ⟨hfT, hg₁T, hκT, hκ_nonnegT⟩⟩, hbounded, hinitial,
      hgraph, hsliceL2, hcontL2, hweak₁⟩
  have hEqT : g₁ =ᵐ[volume.restrict
      (Set.Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))] g₂ := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)]
      with z hz
    exact hEq z.1 (Set.mem_Ioo.mp hz.1).1 z.2
  have hg₂T : GKEK.EssentiallyBoundedOn volume
      (Set.Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) g₂ := by
    unfold GKEK.EssentiallyBoundedOn at *
    exact (memLp_congr_ae hEqT).mp hg₁T
  have hweak₂ : GKEK.KineticCauchyWeakForm direction U γ ε T f g₂ κ u := by
    unfold GKEK.KineticCauchyWeakForm at hweak₁ ⊢
    intro ψ hψ
    have hsource :
        ∫ t in Set.Ioo 0 T, ∫ x, g₁ (t, x) * ψ (t, x) ∂GKEK.gibbs U ε ∂volume =
          ∫ t in Set.Ioo 0 T, ∫ x, g₂ (t, x) * ψ (t, x) ∂GKEK.gibbs U ε ∂volume := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      apply integral_congr_ae
      filter_upwards [] with x
      rw [hEq t ht.1 x]
    rw [hweak₁ ψ hψ, hsource]
  exact ⟨⟨hT', ⟨hfT, hg₂T, hκT, hκ_nonnegT⟩⟩, hbounded,
    hinitial, hgraph, hsliceL2, hcontL2, hweak₂⟩

/-- Item (item:cauchy-existence). For each positive-time autonomous source, the same global solution
has its time translate. -/
theorem cauchy_existence {d : ℕ} (hd : 0 < d)
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ)
    (hf_meas : GKEK.MeasurableOnDomain Set.univ f)
    (hg_meas : GKEK.MeasurableOnDomain
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) g)
    (hκ_meas : GKEK.MeasurableOnDomain Set.univ κ)
    (hf_bound : GKEK.EssentiallyBoundedOn volume Set.univ f)
    (hg_bound : GKEK.EssentiallyBoundedOn volume
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) g)
    (hκ_bound : GKEK.EssentiallyBoundedOn volume Set.univ κ)
    (hκ_nonneg : ∀ᵐ x ∂volume, 0 ≤ κ x) :
    ∃ u : ℝ → GKEK.Phase d → ℝ,
      GKEK.Internal.Wells.kineticCauchySolution direction U hU_lip hU_nonneg
        hU_confined γ hγ ε hε f g κ u ∧
      (∀ v, GKEK.Internal.Wells.kineticCauchySolution direction U hU_lip
        hU_nonneg hU_confined γ hγ ε hε f g κ v →
        ∀ t, 0 ≤ t → u t =ᵐ[GKEK.gibbs U ε] v t) ∧
      ∀ g₀ : GKEK.Phase d → ℝ,
        (∀ t : ℝ, 0 < t → ∀ x, g (t, x) = g₀ x) →
        ∀ s : ℝ, 0 < s →
          ∃ f_s : GKEK.Phase d → ℝ,
            Measurable f_s ∧
            (∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f_s x| ≤ C) ∧
            f_s =ᵐ[GKEK.gibbs U ε] u s ∧
            GKEK.Internal.Wells.kineticCauchySolution direction U hU_lip
              hU_nonneg hU_confined γ hγ ε hε f_s (fun z => g₀ z.2) κ
              (fun t => u (t + s)) := by
  obtain ⟨u, hu, hUnique⟩ := GKEK.Internal.Wells.cauchy_global_evolution
    hd direction U hU_lip hU_nonneg hU_confined γ ε hγ hε f g κ
    hf_meas hg_meas hκ_meas hf_bound hg_bound hκ_bound hκ_nonneg
  refine ⟨u, hu, ?_, ?_⟩
  · intro v hv t ht
    exact hUnique v hv t ht
  · intro g₀ hg₀ s hs
    let gAdjusted := cauchyExistenceAdjustedSource g₀ g
    have hgAdjustedMeas := cauchyExistence_adjustedSource_measurable g₀ g hg_meas
    have hgAdjustedBound := cauchyExistence_adjustedSource_bound g₀ g hg_bound
    have hEq : ∀ t : ℝ, 0 < t → ∀ x, g (t, x) = gAdjusted (t, x) := by
      intro t ht x
      simp [gAdjusted, cauchyExistenceAdjustedSource, ht]
    have huAdjusted := cauchyExistence_solutionCongr direction U hU_lip
      hU_nonneg hU_confined γ ε hγ hε f g gAdjusted κ u hgAdjustedMeas
      hgAdjustedBound hEq hu
    have hAdjustedEq := cauchyExistence_adjustedSource_eq g₀ g hg₀
    have huAutonomous : kineticCauchySolution direction U hU_lip hU_nonneg
        hU_confined γ hγ ε hε f (fun z => g₀ z.2) κ u := by
      change kineticCauchySolution direction U hU_lip hU_nonneg hU_confined
        γ hγ ε hε f (cauchyExistenceAdjustedSource g₀ g) κ u at huAdjusted
      simpa only [hAdjustedEq] using huAdjusted
    exact GKEK.Internal.Wells.cauchy_time_translation
      (Nat.succ_le_iff.mpr hd) direction U hU_lip hU_nonneg hU_confined
      γ ε hγ hε f g₀ κ u huAutonomous s hs

end GKEK.Internal.Wells

end
