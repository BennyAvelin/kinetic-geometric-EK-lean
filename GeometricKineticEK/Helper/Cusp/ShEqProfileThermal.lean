/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.ShLemProfileTransverseThermal
public import GeometricKineticEK.Helper.Cusp.ShLemProfileLongitudinalThermal

/-!
# Thermal profile limits at a fixed endpoint

Equation (sh:eq:profile-thermal), with. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Interval

namespace GKEK.Internal.Cusp

/-- Proves equation (sh:eq:profile-thermal) by combining the transverse and longitudinal thermal
limits. -/
theorem profileThermal (f : ℝ → ℝ) (hconvex : ConvexOn ℝ Set.univ f)
    (hnonneg : ∀ t, 0 ≤ f t) (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop)
    {a₀ δ : ℝ} (ha₀ : 0 < a₀) (hδ : 0 < δ) (hδa₀ : δ < a₀) :
    Tendsto
        (fun ε : ℝ => ε * ∫ t in Set.Icc (0 : ℝ) δ,
          (Real.sqrt (ε + f t) * (ε + t ^ 2))⁻¹ ∂volume)
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto
        (fun ε : ℝ => Real.sqrt ε * ∫ t in Set.Icc (0 : ℝ) δ, (ε + f t)⁻¹ ∂volume)
        (𝓝[>] 0) (𝓝 0) := by
  exact
    ⟨profileTransverseThermal f hconvex hnonneg hzero hsharp ha₀ hδ hδa₀,
      profileLongitudinalThermal f hconvex hnonneg hzero hsharp ha₀ hδ hδa₀⟩

end GKEK.Internal.Cusp

end
