/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs
public import GeometricKineticEK.Helper.Cusp.ShLemProfileOneSidedData
public import GeometricKineticEK.Helper.Cusp.ShEqProfileLimits

/-!
# Longitudinal and transverse tube widths

Equation (sh:eq:width). -/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace GKEK.Internal.Cusp

/-- Proves equation (sh:eq:width). The fixed-coefficient width limit comes from the second
conclusion of `profileLimits`; the four width formulas are definitional. -/
theorem cuspTubeWidthLimit {a₀ : ℝ} (f k : ℝ → ℝ)
    (hfconvex : ConvexOn ℝ Set.univ f) (hfnonneg : ∀ t, 0 ≤ f t) (hfzero : f 0 = 0)
    (hsharp : Filter.Tendsto (fun t : ℝ => f t / t ^ 2) (nhdsWithin 0 (Ioi 0)) atTop)
    (thetaStar γ : ℝ) (hthetaStar : 0 < thetaStar) (hγ : 0 < γ) :
    Filter.Tendsto
        (fun δ : ℝ => thetaStar * γ * cuspProfileAction f δ / f δ)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
      ∀ ε δ (hε : 0 < ε) (hδ : 0 < δ) (hfδ : 0 < f δ),
        let w := cuspTubeWidthData f k (cuspProfileAction f) thetaStar γ ε δ
          hthetaStar hγ hε hδ hfδ
        w.omega = (fun q₁ => ε + f q₁) ∧
          w.transverseWidth = (fun q₁ => ε + k q₁) ∧
          w.theta = thetaStar * γ * cuspProfileAction f δ / f δ ∧
          w.longitudinalEnergy = (fun q₁ p₁ => p₁ ^ 2 / 2 - f q₁) := by
  have hA : (0 : ℝ) < max a₀ 2 :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right a₀ 2)
  have hD : (0 : ℝ) < (1 : ℝ) := by norm_num
  have hDA : (1 : ℝ) < max a₀ 2 :=
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right a₀ 2)
  obtain ⟨_, hratio, _⟩ :=
    profileLimits f hfconvex hfnonneg hfzero hsharp hA hD hDA
  refine ⟨?_, ?_⟩
  · have hconst : Tendsto (fun _ : ℝ => thetaStar * γ)
        (nhdsWithin 0 (Ioi 0)) (nhds (thetaStar * γ)) := tendsto_const_nhds
    simpa only [mul_div_assoc, mul_zero] using hconst.mul hratio
  · intro ε δ hε hδ hfδ
    simp [cuspTubeWidthData]

end GKEK.Internal.Cusp

end
