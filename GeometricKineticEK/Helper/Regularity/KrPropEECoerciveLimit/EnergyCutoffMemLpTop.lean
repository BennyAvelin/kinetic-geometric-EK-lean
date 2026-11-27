/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrLemRenormSmoothConvexLimit.KineticTestDerivativeSupports

/-! # Bounded multipliers from the energy cutoff -/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace GKEK.Internal.Regularity

private theorem energyCutoffHasCompactSupportOfTSupportSubset
    {X E F : Type*} [TopologicalSpace X] [R1Space X] [Zero E] [Zero F]
    {f : X → E} {g : X → F} (hf : HasCompactSupport f)
    (hfg : tsupport g ⊆ tsupport f) : HasCompactSupport g := by
  apply HasCompactSupport.of_support_subset_isCompact hf
  apply Function.support_subset_iff'.mpr
  intro x hx
  by_contra hzero
  exact hx (hfg (subset_tsupport _ (by simpa [Function.mem_support] using hzero)))

/-- **The coercive limit step in the proof of the kinetic energy estimate**. A smooth compactly
supported energy cutoff, its momentum gradient, and the transport derivative of its square are
bounded multipliers for every measure. -/
theorem energy_cutoff_memLp_top {d : ℕ} {μ : Measure (ℝ × GKEK.Phase d)}
    {χ : ℝ × GKEK.Phase d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) :
    MemLp χ ⊤ μ ∧ MemLp (GKEK.gradP χ) ⊤ μ ∧
      MemLp (GKEK.kineticTransport (fun z => χ z ^ 2)) ⊤ μ := by
  have hχContinuous : Continuous χ := hχ.continuous
  have hχMem : MemLp χ ⊤ μ := hχContinuous.memLp_top_of_hasCompactSupport hχc μ
  have hχsq : ContDiff ℝ ∞ (fun z => χ z ^ 2) := hχ.pow 2
  have hχsqCompact : HasCompactSupport (fun z => χ z ^ 2) := by
    apply HasCompactSupport.of_support_subset_isCompact hχc
    apply Function.support_subset_iff'.mpr
    intro z hz
    have hzero : χ z = 0 := by
      by_contra hne
      exact hz (subset_tsupport _ (Function.mem_support.2 hne))
    simp [hzero]
  have hderivχ := kinetic_test_derivative_supports hχ
  have hgradCompact : HasCompactSupport (GKEK.gradP χ) :=
    energyCutoffHasCompactSupportOfTSupportSubset hχc hderivχ.2.2
  have hgradMem : MemLp (GKEK.gradP χ) ⊤ μ :=
    hderivχ.2.1.memLp_top_of_hasCompactSupport hgradCompact μ
  have hderivχsq := kinetic_test_derivative_supports hχsq
  have htransportCompact : HasCompactSupport (GKEK.kineticTransport (fun z => χ z ^ 2)) :=
    energyCutoffHasCompactSupportOfTSupportSubset hχsqCompact hderivχsq.1.2
  have htransportMem :
      MemLp (GKEK.kineticTransport (fun z => χ z ^ 2)) ⊤ μ :=
    hderivχsq.1.1.memLp_top_of_hasCompactSupport htransportCompact μ
  exact ⟨hχMem, hgradMem, htransportMem⟩

end GKEK.Internal.Regularity
