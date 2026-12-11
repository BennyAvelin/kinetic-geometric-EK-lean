/-
Copyright (c) 2026 The Tau Ceti contributors, Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Benny Avelin
-/
module

public import GeometricKineticEK.Helper.Vendor.TauCetiLpKernel.Subtype
public import TauCeti.MeasureTheory.Group.Convolution.OpenSubgroup

/-!
# Local Tau Ceti lemmas on convolution and open subgroups

These copies prove that extension by zero commutes with convolution on an open subgroup.
They support the pointwise convolution formula in
`GeometricKineticEK.Helper.Vendor.TauCetiLpKernel`.
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Lp Set
open scoped ENNReal

namespace GKEK.Internal.TauCetiLocal

section LeftTranslation

variable {G S E 𝕜 : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] {μ : Measure G}
  [μ.IsMulLeftInvariant] [SetLike S G] [SubgroupClass S G] {H : S}
  [NormedAddCommGroup E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- Extending `f₀ ∈ Lᵖ(H, μ.comap (↑))` by zero to `G` commutes with left translation by elements
`u : H`. -/
theorem leftTranslation_extendByZeroComapₗᵢ (hH : MeasurableSet (H : Set G)) (u : H)
    (f₀ : Lp E p (μ.comap ((↑) : H → G))) :
    leftTranslation μ p 𝕜 (u : G) (extendByZeroComapₗᵢ 𝕜 μ hH f₀) =
      extendByZeroComapₗᵢ 𝕜 μ hH (leftTranslation (μ.comap ((↑) : H → G)) p 𝕜 u f₀) := by
  have hoff : (leftTranslation μ p 𝕜 (u : G) (extendByZeroComapₗᵢ 𝕜 μ hH f₀) : G → E) =ᵐ[
      μ.restrict (H : Set G)ᶜ] 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hH.compl]
    have h0 := (ae_restrict_iff' hH.compl).1
      (coeFn_extendByZeroComapₗᵢ_restrict_compl (𝕜 := 𝕜) hH f₀)
    filter_upwards [coeFn_leftTranslation (𝕜 := 𝕜) (u : G) (extendByZeroComapₗᵢ 𝕜 μ hH f₀),
      (measurePreserving_mul_left μ (u : G)⁻¹).quasiMeasurePreserving.ae h0] with x hx1 hx2 hxH
    refine hx1.trans (hx2 fun hmem ↦ hxH ?_)
    simpa [mul_inv_cancel_left] using mul_mem u.2 hmem
  rw [← extendByZeroComapₗᵢ_restrictComapCLM_of_ae_restrict_compl_eq_zero (𝕜 := 𝕜) hH hoff,
    restrictComapCLM_leftTranslation, restrictComapCLM_extendByZeroComapₗᵢ]

end LeftTranslation

section ConvolutionL

variable {G E 𝕜 : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsMulLeftInvariant]
  [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {hp : p ≠ ∞}
  [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [μ.IsMulLeftInvariant]
  [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] [SMulCommClass ℝ 𝕜 E] in
private theorem linearIsometry_apply_eq_smul {A : Type*} [MeasurableSpace A] {ν : Measure A}
    (R : Lp E p ν →ₗᵢ[ℝ] Lp E p μ) (L : Lp E p ν →ₗᵢ[𝕜] Lp E p μ)
    (hRL : ∀ v, R v = L v) {a b : 𝕜} {v w : Lp E p ν} {z : Lp E p μ}
    (hv : v = a • w) (hab : a = b) (hw : L w = z) : R v = b • z :=
  (hRL v).trans ((congrArg L hv).trans ((map_smul L a w).trans (congrArg₂ (· • ·) hab hw)))

/-- **Extension by zero commutes with `Lp.convolutionL` on an open subgroup.** -/
theorem extendByZeroComapₗᵢ_convolutionL [CompleteSpace E] (H : OpenSubgroup G)
    (h₀ : Lp 𝕜 1 (μ.comap ((↑) : H → G))) (f₀ : Lp E p (μ.comap ((↑) : H → G))) :
    extendByZeroComapₗᵢ 𝕜 μ H.isOpen.measurableSet
        (convolutionL (μ.comap ((↑) : H → G)) p hp h₀ f₀) =
      convolutionL μ p hp (extendByZeroComapₗᵢ 𝕜 μ H.isOpen.measurableSet h₀)
        (extendByZeroComapₗᵢ 𝕜 μ H.isOpen.measurableSet f₀) := by
  let F : H → Lp E p (μ.comap ((↑) : H → G)) :=
    fun y ↦ h₀ y • leftTranslation (μ.comap ((↑) : H → G)) p 𝕜 y f₀
  have hconv : convolutionL (μ.comap ((↑) : H → G)) p hp h₀ f₀ =
      ∫ y, F y ∂(μ.comap ((↑) : H → G)) :=
    convolutionL_apply (hp := hp) h₀ f₀
  have hoff := (coeFn_extendByZeroComapₗᵢ_restrict_compl (𝕜 := 𝕜) H.isOpen.measurableSet h₀).mono
    fun y hy ↦
      (congrArg (fun k : 𝕜 ↦ k • leftTranslation μ p 𝕜 y
        (extendByZeroComapₗᵢ 𝕜 μ H.isOpen.measurableSet f₀)) hy).trans (zero_smul _ _)
  calc
    _ = extendByZeroComapₗᵢ 𝕜 μ H.isOpen.measurableSet (∫ y : H, F y ∂(μ.comap ((↑) : H → G))) :=
      congrArg (extendByZeroComapₗᵢ 𝕜 μ H.isOpen.measurableSet) hconv
    _ = extendByZeroComapₗᵢ ℝ μ H.isOpen.measurableSet
          (∫ y : H, F y ∂(μ.comap ((↑) : H → G))) :=
      (extendByZeroComapₗᵢ_eq_of_scalars 𝕜 H.isOpen.measurableSet _).symm
    _ = ∫ y : H, extendByZeroComapₗᵢ ℝ μ H.isOpen.measurableSet
          (F y) ∂(μ.comap ((↑) : H → G)) :=
      ((extendByZeroComapₗᵢ (E := E) (p := p) ℝ μ H.isOpen.measurableSet).integral_comp_comm
        (μ := (μ.comap ((↑) : H → G))) F).symm
    _ = ∫ y : H, extendByZeroComapₗᵢ 𝕜 μ H.isOpen.measurableSet h₀ y •
        leftTranslation μ p 𝕜 (y : G) (extendByZeroComapₗᵢ 𝕜 μ H.isOpen.measurableSet f₀)
        ∂(μ.comap ((↑) : H → G)) := by
      apply integral_congr_ae
      exact (coeFn_extendByZeroComapₗᵢ_comp_subtype (𝕜 := 𝕜) H.isOpen.measurableSet h₀).mono
        fun u hu ↦
          linearIsometry_apply_eq_smul
            (extendByZeroComapₗᵢ ℝ μ H.isOpen.measurableSet)
            (extendByZeroComapₗᵢ 𝕜 μ H.isOpen.measurableSet)
            (extendByZeroComapₗᵢ_eq_of_scalars 𝕜 H.isOpen.measurableSet)
            (show F u = h₀ u • leftTranslation (μ.comap ((↑) : H → G)) p 𝕜 u f₀ from rfl)
            hu.symm (leftTranslation_extendByZeroComapₗᵢ H.isOpen.measurableSet u f₀).symm
    _ = ∫ y, extendByZeroComapₗᵢ 𝕜 μ H.isOpen.measurableSet h₀ y •
        leftTranslation μ p 𝕜 y (extendByZeroComapₗᵢ 𝕜 μ H.isOpen.measurableSet f₀) ∂μ :=
      integral_subtype_comap_of_ae_restrict_compl_eq_zero H.isOpen.measurableSet hoff
    _ = _ := (convolutionL_apply (μ := μ) (p := p) (hp := hp)
      (extendByZeroComapₗᵢ 𝕜 μ H.isOpen.measurableSet h₀)
      (extendByZeroComapₗᵢ 𝕜 μ H.isOpen.measurableSet f₀)).symm

end ConvolutionL

end GKEK.Internal.TauCetiLocal
