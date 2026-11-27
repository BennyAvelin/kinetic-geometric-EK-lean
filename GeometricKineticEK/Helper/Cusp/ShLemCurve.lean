/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.ShEqCurve
public import GeometricKineticEK.Helper.Cusp.ShLemCurveExitLoss

/-!
# Positive-speed cusp centerline and exit loss

Lemma (sh:lem:curve), with. -/

@[expose] public section

open Filter Set

namespace GKEK.Internal.Cusp

/-- Proves Lemma (sh:lem:curve): a common positive-speed thermal centerline exists on a fixed
interval and has the stated exit loss. -/
theorem cuspCurveAndExitLoss (f : ℝ → ℝ)
    (hfConvex : ConvexOn ℝ Set.univ f) (hf0 : f 0 = 0)
    (hfNonneg : ∀ t, 0 ≤ f t)
    (hsharp : Filter.Tendsto (fun t : ℝ => f t / t ^ 2)
      (nhdsWithin 0 (Ioi 0)) atTop)
    (P γ : ℝ) (hP : 0 < P) (hγ : 0 < γ) :
    ∃ δ₀ c C c₁ ε₀, ∃ Ebar : ℝ → ℝ → ℝ,
      0 < δ₀ ∧ 0 < c ∧ 0 < C ∧ 0 < c₁ ∧ 0 < ε₀ ∧
      ∀ ε ∈ Ioo 0 ε₀,
        Ebar ε 0 = ε * P ^ 2 / 2 ∧
        (∀ t ∈ Icc 0 δ₀,
          HasDerivAt (Ebar ε)
            (γ * (ε / Real.sqrt (2 * (Ebar ε t + f t)) -
              Real.sqrt (2 * (Ebar ε t + f t)))) t) ∧
        (∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 δ₀,
          c * (ε + f t) ≤ 2 * (Ebar ε t + f t) ∧
          2 * (Ebar ε t + f t) ≤ C * (ε + f t)) ∧
        ∀ δ ∈ Ioo 0 δ₀,
          ∃ εδ, 0 < εδ ∧ ∀ ε ∈ Ioo 0 (min ε₀ εδ),
            Ebar ε δ ≤ -c₁ * γ * cuspProfileAction f δ := by
  obtain ⟨δ₀, c, C, ε₀, Ebar, hδ₀, hc, hC, hε₀, hcurve, hspeed⟩ :=
    cuspThermalCenterline f hfConvex hf0 hfNonneg hsharp P γ hP hγ
  have hexit := cuspCurveExitLoss hfConvex hf0 hfNonneg hsharp P γ δ₀ c C ε₀
    hP hγ hδ₀ hc hC hε₀ Ebar hcurve hspeed
  obtain ⟨c₁, hc₁, hloss⟩ := hexit
  refine ⟨δ₀, c, C, c₁, ε₀, Ebar, hδ₀, hc, hC, hc₁, hε₀, ?_⟩
  intro ε hε
  rcases hcurve ε hε with ⟨hinit, hode⟩
  refine ⟨hinit, hode, ?_, ?_⟩
  · intro ε' hε' t ht
    exact ⟨(hspeed ε' hε' t ht).1, (hspeed ε' hε' t ht).2.1⟩
  · intro δ hδ
    exact hloss δ ⟨hδ.1, hδ.2.le⟩

end GKEK.Internal.Cusp

end
