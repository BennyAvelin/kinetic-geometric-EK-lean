/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.gibbs

/-!
# Positive lower bound for the total dominating source

Equation (eq:localization-alpha-lower): if `φ ≥ 1` on a bounded open set `B` with
`closure B ⊆ {ham U > R}`, then `∫ φ dμ_ε ≥ |B| exp (-sup_{closure B} ham U / ε)`. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Wells

variable {d : ℕ}

/-- The Gibbs measure of a measurable set `B` of finite volume on which `ham U ≤ S` is at least
`|B| exp (-S/ε)`. -/
private theorem gibbs_real_lower (U : GKEK.Pos d → ℝ) (ε S : ℝ) (B : Set (GKEK.Phase d))
    (hB : MeasurableSet B) (hS : ∀ x ∈ B, GKEK.ham U x ≤ S)
    (hfin : GKEK.gibbs U ε B ≠ ⊤) (hε : 0 < ε) :
    (volume B).toReal * Real.exp (-S / ε) ≤ (GKEK.gibbs U ε B).toReal := by
  have hle : ENNReal.ofReal (Real.exp (-S / ε)) * volume B ≤ GKEK.gibbs U ε B := by
    unfold GKEK.gibbs
    rw [withDensity_apply _ hB, ← setLIntegral_const]
    refine setLIntegral_mono' hB fun x hx => ENNReal.ofReal_le_ofReal ?_
    refine Real.exp_le_exp.mpr ?_
    have : GKEK.ham U x / ε ≤ S / ε := div_le_div_of_nonneg_right (hS x hx) hε.le
    rw [neg_div, neg_div]
    linarith
  have h := ENNReal.toReal_mono hfin hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm] at h

set_option linter.unusedVariables false in
/-- **Positive lower bound for the total dominating source** (equation
(eq:localization-alpha-lower)). If `φ ≥ 0` is `μ_ε`-integrable and `φ ≥ 1` on a bounded open set `B`
whose closure is a compact subset of `{ham U > R}`, then
`∫ φ dμ_ε ≥ |B| exp (-sup_{closure B} ham U / ε)`. -/
theorem localization_alpha_lower (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (hUham_cont : Continuous (GKEK.ham U)) (ε R : ℝ) (hε : 0 < ε) (B : Set (GKEK.Phase d))
    (hB_open : IsOpen B) (hB_bounded : Bornology.IsBounded B) (hBcompact : IsCompact (closure B))
    (hBvol : 0 < (volume B).toReal) (hBfinite : volume B < ⊤)
    (hBhigh : closure B ⊆ {x | R < GKEK.ham U x})
    (hHB : BddAbove (GKEK.ham U '' closure B)) (φ : GKEK.Phase d → ℝ)
    (hφ_meas : AEStronglyMeasurable φ (GKEK.gibbs U ε))
    (hφ_integrable : Integrable φ (GKEK.gibbs U ε))
    (hφ_nonneg : ∀ᵐ x ∂(GKEK.gibbs U ε), 0 ≤ φ x) (hφ_B : ∀ x ∈ B, 1 ≤ φ x) :
    ∫ x, φ x ∂(GKEK.gibbs U ε) ≥
      (volume B).toReal * Real.exp (-sSup (GKEK.ham U '' closure B) / ε) := by
  have hsub : B ⊆ {x | 1 ≤ φ x} := fun x hx => hφ_B x hx
  have hsub' : {x | 1 ≤ φ x} ⊆ {x | 1 ≤ ‖φ x‖} := fun x hx => by
    simpa using (show (1 : ℝ) ≤ φ x from hx).trans (le_abs_self _)
  have hfin : GKEK.gibbs U ε {x | 1 ≤ φ x} < ⊤ :=
    (measure_mono hsub').trans_lt (hφ_integrable.measure_norm_ge_lt_top (ε := 1) one_pos)
  have hBfin : GKEK.gibbs U ε B ≠ ⊤ := ((measure_mono hsub).trans_lt hfin).ne
  have h1 : (volume B).toReal * Real.exp (-sSup (GKEK.ham U '' closure B) / ε) ≤
      (GKEK.gibbs U ε B).toReal :=
    gibbs_real_lower U ε _ B hB_open.measurableSet
      (fun x hx => le_csSup hHB ⟨x, subset_closure hx, rfl⟩) hBfin hε
  have h2 : (GKEK.gibbs U ε B).toReal ≤ (GKEK.gibbs U ε).real {x | 1 ≤ φ x} :=
    measureReal_mono hsub hfin.ne
  have h3 := mul_meas_ge_le_integral_of_nonneg hφ_nonneg hφ_integrable 1
  rw [one_mul] at h3
  exact h1.trans (h2.trans h3)

end GKEK.Internal.Wells
