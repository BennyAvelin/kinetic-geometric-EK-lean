/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrThmDDisjointLayerDichotomy
public import GeometricKineticEK.Helper.Regularity.KrThmDLogarithmicBound

/-! # Measure-to-pointwise decay -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Regularity

/-- The kinetic measure-to-pointwise estimate; its proof follows. -/
theorem measureToPointwiseTheorem {d : ℕ} (hd : 0 < d) (lam Λ : ℝ) : ∃ C : ℝ, 0 
  < C ∧ ∀ δ : ℝ, (hδ : 0 < δ) → (hδ1 : δ < 1) → ∃ μ : ℝ, 0 < μ ∧ μ 
  < 1 ∧ Real.log (1 / μ) ≤ C * Real.rpow δ (-(8 * (d : ℝ) + 15)) * Real.log (2 / 
  δ) ∧ (∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d) (B : ℝ × 
  GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ), 
  GKEK.Internal.Regularity.CoefficientClass lam Λ A B S → GKEK.IsWeakSubsolution 
  (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0)) A B S f → 
  GKEK.IsKineticCylinderH (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0) f → (∀ᵐ z 
  ∂volume.restrict (GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num) (0, GKEK.Phase.mk 
  0 0)), f z ≤ 1) → let r : ℝ := Real.sqrt (δ / 800); (eLpNorm S ⊤ 
  (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 
  0)))).toReal ≤ μ → ENNReal.ofReal δ * volume (GKEK.kineticCylinder (d := d) r (by 
  positivity) (-2 * r ^ 2, GKEK.Phase.mk 0 0)) ≤ volume ({z | f z ≤ 0} ∩ 
  GKEK.kineticCylinder (d := d) r (by positivity) (-2 * r ^ 2, GKEK.Phase.mk 0 0)) → 
  ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d := d) (r / 2) (by positivity) (0, 
  GKEK.Phase.mk 0 0)), f z ≤ 1 - μ) ∧ (∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d 
  →L[ℝ] GKEK.Pos d) (B : ℝ × GKEK.Phase d → GKEK.Pos d) (h : ℝ × GKEK.Phase d 
  → ℝ), GKEK.Internal.Regularity.CoefficientClass lam Λ A B (fun _ => 0) → 
  GKEK.IsWeakSubsolution (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num) (0, 
  GKEK.Phase.mk 0 0)) A B (fun _ => 0) h → GKEK.IsKineticCylinderH (d := d) 1 (by 
  norm_num) (0, GKEK.Phase.mk 0 0) h → (∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder 
  (d := d) (1 / 2) (by norm_num) (0, GKEK.Phase.mk 0 0)), h z ≤ 1) → ENNReal.ofReal δ 
  * volume (GKEK.kineticCylinder (d := d) (1 / 20) (by norm_num) (-2 * (1 / 20 : ℝ) ^ 2, 
  GKEK.Phase.mk 0 0)) ≤ volume ({z | h z ≤ 0} ∩ GKEK.kineticCylinder (d := d) (1 / 
  20) (by norm_num) (-2 * (1 / 20 : ℝ) ^ 2, GKEK.Phase.mk 0 0)) → ∀ᵐ z 
  ∂volume.restrict (GKEK.kineticCylinder (d := d) (1 / 40) (by norm_num) (0, 
  GKEK.Phase.mk 0 0)), h z ≤ 1 - μ) := by
  obtain ⟨_, C, _, hC, hLog⟩ := measureToPointwiseLogBound (d := d) hd lam Λ
  let hSP := smallPositivePart (d := d) hd lam Λ
  let δ' : ℝ := Classical.choose hSP
  let κ : ℝ := Classical.choose (Classical.choose_spec hSP)
  let hIVL := intermediateValueLemma (d := d) lam Λ
  let cθRaw : ℝ := Classical.choose hIVL
  let cνRaw : ℝ := Classical.choose (Classical.choose_spec hIVL)
  let cθ : ℝ := min cθRaw 1
  let cν : ℝ := min cνRaw 1
  refine ⟨C, hC, ?_⟩
  intro δ hδ hδ1
  let rg : ℝ := Real.sqrt (δ / 800)
  let rz : ℝ := 1 / 20
  let θg : ℝ := cθ * (δ * δ') ^ (6 * d + 14) * rg ^ (8 * d + 2) / 4
  let νg : ℝ := cν * (δ * δ') ^ (6 * d + 14) * rg ^ (4 * d + 2)
  let Ng : ℕ := Nat.ceil (1 + νg⁻¹)
  let μg : ℝ := κ * θg ^ Ng / 2
  let θz : ℝ := cθ * (δ * δ') ^ (6 * d + 14) * rz ^ (8 * d + 2) / 4
  let νz : ℝ := cν * (δ * δ') ^ (6 * d + 14) * rz ^ (4 * d + 2)
  let Nz : ℕ := Nat.ceil (1 + νz⁻¹)
  let μz : ℝ := κ * θz ^ Nz / 2
  let μ : ℝ := min μg μz
  have hLogδ := hLog δ hδ hδ1
  rcases hLogδ with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hμg0, hμg1, hμz0, hμz1,
      hμmin0, hμminEq, hLogGExact, hLogZExact, hLogMinExact,
      hLogGBound, hLogZBound, hLogMinBound⟩
  have hμmin : 0 < μ := hμmin0
  have hμlt : μ < 1 := by
    calc
      μ ≤ μg := min_le_left _ _
      _ < 1 := hμg1
  have hD := deGiorgiLevelDichotomy (d := d) hd lam Λ δ hδ hδ1
  refine ⟨μ, hμmin, hμlt, ?_, ?_, ?_⟩
  · exact hLogMinBound
  · intro A B S f hCoef hSub hH hUpper r hSource hDensity
    have hSourceG :
        (eLpNorm S ⊤ (volume.restrict
          (GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0)))).toReal ≤
          κ * (cθ * (δ * δ') ^ (6 * d + 14) * rg ^ (8 * d + 2) / 4) ^
            Nat.ceil (1 + (cν * (δ * δ') ^ (6 * d + 14) * rg ^ (4 * d + 2))⁻¹) / 2 := by
      exact hSource.trans (min_le_left μg μz)
    have hDecay := hD A B S f hCoef hSub hH hUpper r
      (Or.inl ⟨by rfl, hSourceG⟩) hDensity
    rcases hDecay with ⟨_, _, _, hAE⟩
    have hAEg :
        ∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder (d := d) (r / 2) (by positivity)
            (0, GKEK.Phase.mk 0 0)), f z ≤ 1 - μg := by
      exact hAE
    have hμle : μ ≤ μg := by
      dsimp [μ]
      exact min_le_left _ _
    filter_upwards [hAEg] with z hz
    exact hz.trans (sub_le_sub_left hμle 1)
  · intro A B h hCoef hSub hH hUpper hDensity
    have hDecay := hD A B (fun _ => 0) h hCoef hSub hH hUpper rz
      (Or.inr ⟨rfl, rfl⟩) hDensity
    rcases hDecay with ⟨_, _, _, hAE⟩
    have hAEz :
        ∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder (d := d) (rz / 2) (by positivity)
            (0, GKEK.Phase.mk 0 0)), h z ≤ 1 - μz := by
      exact hAE
    have hAEz' :
        ∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder (d := d) (1 / 40) (by norm_num)
            (0, GKEK.Phase.mk 0 0)), h z ≤ 1 - μz := by
      have hrz : rz / 2 = 1 / 40 := by norm_num [rz]
      simpa only [hrz] using hAEz
    have hμle : μ ≤ μz := by
      dsimp [μ]
      exact min_le_right _ _
    filter_upwards [hAEz'] with z hz
    exact hz.trans (sub_le_sub_left hμle 1)

end GKEK.Internal.Regularity
