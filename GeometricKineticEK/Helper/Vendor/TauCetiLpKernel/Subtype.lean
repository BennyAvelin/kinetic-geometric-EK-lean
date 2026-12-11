/-
Copyright (c) 2026 The Tau Ceti contributors, Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Benny Avelin
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Subtype
import all TauCeti.MeasureTheory.Function.Lp.Subtype

/-!
# Local Tau Ceti lemmas on extension by zero

These copies support `GeometricKineticEK.Helper.Vendor.TauCetiLpKernel`. The proof of
`coeFn_extendByZeroComapₗᵢ` uses the body of Tau Ceti's `extendByZeroComapₗᵢ`. The
proof-only import keeps that body hidden when elaborating the convolution proofs.
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Lp Set
open scoped ENNReal

namespace GKEK.Internal.TauCetiLocal

section Subtype

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
  {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : Set α}

private theorem ae_coeFn_castLpₗᵢ_comp {V : Type*} [SeminormedAddCommGroup V] [Module 𝕜 V]
    {ν ν' : Measure α} (h : ν = ν') (L : V →ₗᵢ[𝕜] Lp E p ν) (v : V) :
    (((TauCeti.castLpₗᵢ (𝕜 := 𝕜) h).toLinearIsometry.comp L) v : α → E)
      =ᵐ[ν'] (L v : α → E) :=
  Filter.Eventually.of_forall fun x ↦ by
    simp only [LinearIsometry.coe_comp, Function.comp_apply,
      LinearIsometryEquiv.coe_toLinearIsometry, TauCeti.coeFn_castLpₗᵢ]

/-- `extendByZeroComapₗᵢ` is almost everywhere `Function.extend (↑) f₀ 0`. -/
theorem coeFn_extendByZeroComapₗᵢ (hs : MeasurableSet s)
    (f₀ : Lp E p (μ.comap ((↑) : s → α))) :
    (extendByZeroComapₗᵢ 𝕜 μ hs f₀ : α → E) =ᵐ[μ] Function.extend ((↑) : s → α) (⇑f₀) 0 := by
  let r := (comapSubtypeEquivₗᵢ (E := E) (p := p) 𝕜 μ hs).symm
  let z := TauCeti.extendByZeroLpₗᵢ (F := E) (p := p) 𝕜 μ hs.nullMeasurableSet (subset_univ s)
  let L := z.comp r.toLinearIsometry
  let F := Function.extend ((↑) : s → α) (⇑f₀) 0
  have h1 : (L f₀ : α → E) =ᵐ[μ] s.indicator (⇑(r f₀)) :=
    (ae_imp_of_ae_restrict (TauCeti.coeFn_extendByZeroLpₗᵢ 𝕜 hs.nullMeasurableSet
      (subset_univ s) (r f₀))).mono fun x hx ↦ hx (mem_univ x)
  have h2 : s.indicator (⇑(r f₀)) =ᵐ[μ] s.indicator F :=
    (ae_eq_restrict_iff_indicator_ae_eq hs).1 (coeFn_comapSubtypeEquivₗᵢ_symm (𝕜 := 𝕜) hs f₀)
  have hF : s.indicator F =ᵐ[μ] F := Filter.Eventually.of_forall fun x ↦ by
    by_cases hxs : x ∈ s
    · exact indicator_of_mem hxs F
    · exact (indicator_of_notMem hxs F).trans
        (Function.extend_apply' (f := ((↑) : s → α)) (⇑f₀) 0 x (by simpa using hxs)).symm
  have heq : (TauCeti.castLpₗᵢ (𝕜 := 𝕜) (Measure.restrict_univ (μ := μ))).toLinearIsometry.comp L =
      extendByZeroComapₗᵢ 𝕜 μ hs := rfl
  exact Eq.ndrec (motive := fun A ↦ (A f₀ : α → E) =ᵐ[μ] F)
    ((ae_coeFn_castLpₗᵢ_comp (Measure.restrict_univ (μ := μ)) L f₀).trans
      (h1.trans (h2.trans hF))) heq

/-- Along `(↑) : s → α`, `extendByZeroComapₗᵢ` recovers `f₀` almost everywhere. -/
theorem coeFn_extendByZeroComapₗᵢ_comp_subtype (hs : MeasurableSet s)
    (f₀ : Lp E p (μ.comap ((↑) : s → α))) :
    (extendByZeroComapₗᵢ 𝕜 μ hs f₀ : α → E) ∘ ((↑) : s → α) =ᵐ[μ.comap ((↑) : s → α)] ⇑f₀ := by
  have h := (ae_restrict_iff_subtype hs).1
    (ae_restrict_of_ae (coeFn_extendByZeroComapₗᵢ (𝕜 := 𝕜) hs f₀))
  filter_upwards [h] with x hx
  exact hx.trans (Subtype.coe_injective.extend_apply (⇑f₀) 0 x)

/-- Outside `s`, `extendByZeroComapₗᵢ` vanishes `μ.restrict sᶜ`-almost everywhere. -/
theorem coeFn_extendByZeroComapₗᵢ_restrict_compl (hs : MeasurableSet s)
    (f₀ : Lp E p (μ.comap ((↑) : s → α))) :
    (extendByZeroComapₗᵢ 𝕜 μ hs f₀ : α → E) =ᵐ[μ.restrict sᶜ] 0 := by
  rw [Filter.EventuallyEq, ae_restrict_iff' hs.compl]
  filter_upwards [coeFn_extendByZeroComapₗᵢ (𝕜 := 𝕜) hs f₀] with x hx hxs
  exact hx.trans (Function.extend_apply' _ _ _ (by simpa using hxs))

/-- `extendByZeroComapₗᵢ` does not depend on the scalar ring `𝕜`. -/
theorem extendByZeroComapₗᵢ_eq_of_scalars (𝕜' : Type*) [NormedRing 𝕜'] [Module 𝕜' E]
    [IsBoundedSMul 𝕜' E] (hs : MeasurableSet s) (f₀ : Lp E p (μ.comap ((↑) : s → α))) :
    extendByZeroComapₗᵢ 𝕜 μ hs f₀ = extendByZeroComapₗᵢ 𝕜' μ hs f₀ :=
  Lp.ext <| (coeFn_extendByZeroComapₗᵢ (𝕜 := 𝕜) hs f₀).trans
    (coeFn_extendByZeroComapₗᵢ (𝕜 := 𝕜') hs f₀).symm

/-- Restricting an extension by zero back to `s` recovers the original subtype `Lᵖ` element. -/
theorem restrictComapCLM_extendByZeroComapₗᵢ (hs : MeasurableSet s)
    (f₀ : Lp E p (μ.comap ((↑) : s → α))) :
    restrictComapCLM 𝕜 μ p hs (extendByZeroComapₗᵢ 𝕜 μ hs f₀) = f₀ :=
  Lp.ext <| (coeFn_restrictComapCLM (𝕜 := 𝕜) hs _).trans
    (coeFn_extendByZeroComapₗᵢ_comp_subtype (𝕜 := 𝕜) hs f₀)

/-- Extending the subtype restriction of `f` by zero recovers `f` whenever `f` vanishes almost
everywhere outside `s`. -/
theorem extendByZeroComapₗᵢ_restrictComapCLM_of_ae_restrict_compl_eq_zero (hs : MeasurableSet s)
    {f : Lp E p μ} (hf : (f : α → E) =ᵐ[μ.restrict sᶜ] 0) :
    extendByZeroComapₗᵢ 𝕜 μ hs (restrictComapCLM 𝕜 μ p hs f) = f := by
  refine Lp.ext (ae_of_ae_restrict_of_ae_restrict_compl s ?_ ?_)
  · rw [ae_restrict_iff_subtype hs]
    exact (coeFn_extendByZeroComapₗᵢ_comp_subtype (𝕜 := 𝕜) hs _).trans
      (coeFn_restrictComapCLM (𝕜 := 𝕜) hs f)
  · exact (coeFn_extendByZeroComapₗᵢ_restrict_compl (𝕜 := 𝕜) hs _).trans hf.symm

end Subtype

end GKEK.Internal.TauCetiLocal
