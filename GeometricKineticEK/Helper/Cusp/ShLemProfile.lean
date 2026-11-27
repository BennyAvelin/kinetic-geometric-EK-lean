/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.ShEqProfileLimits
public import GeometricKineticEK.Helper.Cusp.ShEqProfileThermal

/-!
# One-sided cusp profile limits

Lemma (sh:lem:profile), with. -/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace GKEK.Internal.Cusp

/-- Proves Lemma (sh:lem:profile) by combining the profile limits and fixed-endpoint thermal limits
established. -/
theorem profileLemma (f : ℝ → ℝ) (hconvex : ConvexOn ℝ Set.univ f)
    (hnonneg : ∀ t, 0 ≤ f t) (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop)
    {a₀ δ : ℝ} (ha₀ : 0 < a₀) (hδ : 0 < δ) (hδa₀ : δ < a₀) :
    Tendsto (fun r : ℝ => cuspProfileAction f r / r ^ 2) (𝓝[>] 0) atTop ∧
      Tendsto (fun r : ℝ => cuspProfileAction f r / f r) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto
        (fun ε : ℝ =>
          ε * ∫ t in Set.Icc (0 : ℝ) δ, Real.rpow (ε + f t) (-(3 / 2 : ℝ)) ∂volume)
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto
        (fun ε : ℝ =>
          ε * ∫ t in Set.Icc (0 : ℝ) δ,
            (Real.sqrt (ε + f t) * (ε + t ^ 2))⁻¹ ∂volume)
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto
        (fun ε : ℝ =>
          Real.sqrt ε * ∫ t in Set.Icc (0 : ℝ) δ, (ε + f t)⁻¹ ∂volume)
        (𝓝[>] 0) (𝓝 0) := by
  rcases profileLimits f hconvex hnonneg hzero hsharp ha₀ hδ hδa₀ with
    ⟨hscale, hratio, hdiffusion⟩
  rcases profileThermal f hconvex hnonneg hzero hsharp ha₀ hδ hδa₀ with
    ⟨htransverse, hlongitudinal⟩
  exact ⟨hscale, hratio, hdiffusion, htransverse, hlongitudinal⟩

end GKEK.Internal.Cusp

end
