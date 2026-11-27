/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.ShLemProfileLossScale
public import GeometricKineticEK.Helper.Cusp.ShLemProfileDiffusionIntegral

/-!
# Longitudinal profile and thermal diffusion limits

Equation (sh:eq:profile-limits), with. -/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace GKEK.Internal.Cusp

/-- Proves equation (sh:eq:profile-limits) by combining the longitudinal loss limits and
fixed-endpoint diffusion limit. -/
theorem profileLimits (f : ℝ → ℝ) (hconvex : ConvexOn ℝ Set.univ f)
    (hnonneg : ∀ t, 0 ≤ f t) (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop)
    {a₀ δ : ℝ} (ha₀ : 0 < a₀) (hδ : 0 < δ) (hδa₀ : δ < a₀) :
    Tendsto (fun r : ℝ => cuspProfileAction f r / r ^ 2) (𝓝[>] 0) atTop ∧
      Tendsto (fun r : ℝ => cuspProfileAction f r / f r) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto
        (fun ε : ℝ =>
          ε * ∫ t in Set.Icc (0 : ℝ) δ, Real.rpow (ε + f t) (-(3 / 2 : ℝ)) ∂volume)
        (𝓝[>] 0) (𝓝 0) := by
  rcases profileLossScale f hconvex hnonneg hzero hsharp with ⟨hfirst, hsecond⟩
  exact ⟨hfirst, hsecond,
    profileDiffusionIntegral f hconvex hnonneg hzero hsharp ha₀ hδ hδa₀⟩

end GKEK.Internal.Cusp

end
