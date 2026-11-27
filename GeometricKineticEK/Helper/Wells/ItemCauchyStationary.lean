/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolution

/-! # Stationary solutions of the kinetic Cauchy equation -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Wells

/-- Item (item:cauchy-stationary). A bounded stationary weak solution is the whole-space Cauchy
solution with its stationary initial datum and time-independent. -/
theorem cauchy_stationary_solution {d : ℕ} (hd : 1 ≤ d)
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (w g₀ κ : GKEK.Phase d → ℝ)
    (hw_meas : GKEK.MeasurableOnDomain Set.univ w)
    (hg_meas : GKEK.MeasurableOnDomain Set.univ g₀)
    (hκ_meas : GKEK.MeasurableOnDomain Set.univ κ)
    (hw_bound : GKEK.EssentiallyBoundedOn volume Set.univ w)
    (hg_bound : GKEK.EssentiallyBoundedOn volume Set.univ g₀)
    (hκ_bound : GKEK.EssentiallyBoundedOn volume Set.univ κ)
    (hκ_nonneg : ∀ᵐ x ∂volume, 0 ≤ κ x)
    (hgrad : ∃ G : GKEK.Phase d → GKEK.Pos d,
      GKEK.HasWeakMomentumGradientOn Set.univ w G ∧
        MemLp G (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (heq : GKEK.WeakNegativeGeneratorEquationOn direction Set.univ U γ ε w
      (fun x => g₀ x - κ x * w x)) :
    GKEK.Internal.Wells.kineticCauchySolution direction U hU_lip hU_nonneg
      hU_confined γ hγ ε hε w (fun z : ℝ × GKEK.Phase d => g₀ z.2) κ (fun _ => w) := by
  classical
  rcases hgrad with ⟨_, _⟩
  let g : ℝ × GKEK.Phase d → ℝ := fun z => g₀ z.2
  have hgMeas : Measurable g₀ := by
    have hsub : Measurable
        (fun x : {x : GKEK.Phase d // x ∈ (Set.univ : Set (GKEK.Phase d))} => g₀ x.1) := by
      simpa [GKEK.MeasurableOnDomain] using hg_meas
    have hmk : Measurable
        (fun x : GKEK.Phase d =>
          (⟨x, Set.mem_univ x⟩ : {x : GKEK.Phase d // x ∈ Set.univ})) := by
      fun_prop
    have h := hsub.comp hmk
    convert h using 1
    ext x
    rfl
  have hgBound : MemLp g₀ (⊤ : ℝ≥0∞) volume := by
    simpa [GKEK.EssentiallyBoundedOn] using hg_bound
  have hGMeas : Measurable g := by
    exact hgMeas.comp measurable_snd
  have hgBoundAE : ∀ᵐ x ∂volume, ‖g₀ x‖ ≤ lpNorm g₀ ⊤ volume :=
    ae_le_lpNorm_exponent_top hgBound
  have hGBoundAE : ∀ᵐ z ∂volume.restrict
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))),
      ‖g z‖ ≤ lpNorm g₀ ⊤ volume := by
    rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
    rw [Measure.ae_prod_iff_ae_ae (by measurability)]
    filter_upwards with t
    filter_upwards [hgBoundAE] with x hx
    simpa [g] using hx
  have hGBound : GKEK.EssentiallyBoundedOn volume
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))) g := by
    change MemLp g (⊤ : ℝ≥0∞)
      (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))))
    exact memLp_top_of_bound (hGMeas.aestronglyMeasurable.restrict) _ hGBoundAE
  have hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U := hU_confined
  change GKEK.MeasurableOnDomain Set.univ w ∧
    GKEK.MeasurableOnDomain Set.univ κ ∧
    GKEK.MeasurableOnDomain
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))) g ∧
    GKEK.EssentiallyBoundedOn volume Set.univ w ∧
    GKEK.EssentiallyBoundedOn volume Set.univ κ ∧
    GKEK.EssentiallyBoundedOn volume
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))) g ∧
    (∀ᵐ x ∂volume, 0 ≤ κ x) ∧
    ∀ T : ℝ, 0 < T → GKEK.IsKineticCauchySolution direction U γ ε T w
      (fun z : ℝ × GKEK.Phase d => g₀ z.2) κ (fun _ => w)
  refine ⟨hw_meas, hκ_meas, ?_, hw_bound, hκ_bound, hGBound, hκ_nonneg, ?_⟩
  · exact hGMeas.comp measurable_subtype_coe
  · intro T hT
    exact (GKEK.Internal.Cauchy.pdeKineticEvolution hd U γ ε hγ hε hU_lip).2.1
      direction w κ g₀ hw_bound hκ_bound hκ_nonneg hg_bound heq T hT hU_nonneg hConf

end GKEK.Internal.Wells

end
