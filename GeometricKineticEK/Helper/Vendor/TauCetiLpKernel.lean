/-
Copyright (c) 2026 The Tau Ceti contributors, Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Benny Avelin
-/
module

public import GeometricKineticEK.Helper.Vendor.TauCetiLpKernel.OpenSubgroup
public import TauCeti.MeasureTheory.Group.Convolution.Pointwise
public import TauCeti.MeasureTheory.Group.OpenSubgroup.Basic
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
import TauCeti.MeasureTheory.Group.OpenSubgroup
import all TauCeti.MeasureTheory.Group.Convolution.Pointwise

/-!
# Local Tau Ceti Lᵖ lemmas for kernel replay

These statement-identical copies use the kernel-friendly proofs from Tau Ceti commit
`0457d53868d89a511852d3c896e2f090f62984ad`. Full-body kernel replay of the Palomar export can
unfold `Measure.restrict_univ` inside the cast in the original proofs. The revised proofs compose
equalities explicitly to avoid that reduction. The local callers keep the original proofs out of
the export's dependency closure.

Remove these modules and restore the callers once the Tau Ceti pin includes the fixes.
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Lp Set
open scoped ENNReal

namespace GKEK.Internal.TauCetiLocal

section LocallyCompact

variable {G 𝕜 E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]

section PointwiseConvolutionL

variable [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [SMulCommClass ℝ 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Pointwise representation of `Lp.convolutionL` on arbitrary locally compact Hausdorff groups.**
On a locally compact Hausdorff group `G` with a regular Haar measure `μ` (without σ-compactness or
second countability), for `1 ≤ p < ∞`, `h ∈ L¹(G, μ; 𝕜)`, and `f ∈ Lᵖ(G, μ; E)`, the operator
convolution `convolutionL μ p hp h f` agrees `μ`-almost everywhere with the pointwise Bochner
integral `x ↦ ∫ y, h y • f (y⁻¹ * x) ∂μ`. -/
theorem convolutionL_ae_eq {hp : p ≠ ∞} (h : Lp 𝕜 1 μ) (f : Lp E p μ) :
    convolutionL μ p hp h f =ᵐ[μ] fun x => ∫ y, h y • f (y⁻¹ * x) ∂μ := by
  by_cases hE : CompleteSpace E
  swap
  · have hzero : convolutionL μ p hp h f = 0 := by
      rcases subsingleton_or_nontrivial (Lp E p μ) with _ | _
      · exact Subsingleton.elim _ _
      · have hLp : ¬CompleteSpace (Lp E p μ) :=
          fun _ => hE (completeSpace_of_completeSpace_Lp E p μ)
        rw [convolutionL_apply, integral_of_not_completeSpace hLp]
    simpa only [hzero, integral_of_not_completeSpace hE, Pi.zero_def] using Lp.coeFn_zero E p μ
  obtain ⟨H, hH, hh_off, hf_off⟩ :=
    exists_openSubgroup_isSigmaCompact_ae_eq_zero_pair hp (L1.integrable_coeFn h) (Lp.memLp f)
  have _ : SigmaCompactSpace H := isSigmaCompact_iff_sigmaCompactSpace.1 hH
  have : (μ.comap ((↑) : H → G)).IsHaarMeasure := OpenSubgroup.instIsHaarMeasureComap μ H
  have : (μ.comap ((↑) : H → G)).Regular := OpenSubgroup.instRegularComap μ H
  have hconv_ext : convolutionL μ p hp h f =
      extendByZeroComapₗᵢ 𝕜 μ H.isOpen.measurableSet (convolutionL (μ.comap ((↑) : H → G)) p hp
        (restrictComapCLM 𝕜 μ 1 H.isOpen.measurableSet h)
        (restrictComapCLM 𝕜 μ p H.isOpen.measurableSet f)) :=
    ((extendByZeroComapₗᵢ_convolutionL H (restrictComapCLM 𝕜 μ 1 H.isOpen.measurableSet h)
      (restrictComapCLM 𝕜 μ p H.isOpen.measurableSet f)).trans
      (congrArg₂ (fun h' f' ↦ convolutionL μ p hp h' f')
        (extendByZeroComapₗᵢ_restrictComapCLM_of_ae_restrict_compl_eq_zero
          H.isOpen.measurableSet hh_off)
        (extendByZeroComapₗᵢ_restrictComapCLM_of_ae_restrict_compl_eq_zero
          H.isOpen.measurableSet hf_off))).symm
  have hcoe : (convolutionL μ p hp h f : G → E) =ᵐ[μ]
      (extendByZeroComapₗᵢ 𝕜 μ H.isOpen.measurableSet (convolutionL (μ.comap ((↑) : H → G)) p hp
        (restrictComapCLM 𝕜 μ 1 H.isOpen.measurableSet h)
        (restrictComapCLM 𝕜 μ p H.isOpen.measurableSet f)) : G → E) :=
    Filter.Eventually.of_forall fun x ↦ congrArg (fun g : Lp E p μ ↦ g x) hconv_ext
  refine hcoe.trans (ae_of_ae_restrict_of_ae_restrict_compl (H : Set G) ?_ ?_)
  · refine (ae_restrict_iff_subtype H.isOpen.measurableSet).2 ?_
    filter_upwards [coeFn_extendByZeroComapₗᵢ_comp_subtype (𝕜 := 𝕜) H.isOpen.measurableSet
        (convolutionL (μ.comap ((↑) : H → G)) p hp
          (restrictComapCLM 𝕜 μ 1 H.isOpen.measurableSet h)
          (restrictComapCLM 𝕜 μ p H.isOpen.measurableSet f)),
      convolutionL_ae_eq_of_sigmaCompact (G := H) (μ := μ.comap ((↑) : H → G)) hp
        (restrictComapCLM 𝕜 μ 1 H.isOpen.measurableSet h)
        (restrictComapCLM 𝕜 μ p H.isOpen.measurableSet f)] with u hu₁ hu₂
    refine hu₁.trans (hu₂.trans ((integral_congr_ae ?_).trans
      (integral_convolution_eq_comap_of_ae_restrict_compl_eq_zero
        H.isOpen.measurableSet hh_off (⇑f) (u : G)).symm))
    filter_upwards [coeFn_restrictComapCLM (𝕜 := 𝕜) H.isOpen.measurableSet h,
      (Measure.quasiMeasurePreserving_inv_mul_of_regular (μ.comap ((↑) : H → G)) u).ae
        (coeFn_restrictComapCLM (𝕜 := 𝕜) H.isOpen.measurableSet f)] with v hv_h hv_f
    exact congrArg₂ (· • ·) hv_h hv_f
  · filter_upwards [coeFn_extendByZeroComapₗᵢ_restrict_compl (𝕜 := 𝕜) H.isOpen.measurableSet
        (convolutionL (μ.comap ((↑) : H → G)) p hp
          (restrictComapCLM 𝕜 μ 1 H.isOpen.measurableSet h)
          (restrictComapCLM 𝕜 μ p H.isOpen.measurableSet f)),
      ae_restrict_mem H.isOpen.measurableSet.compl] with x hx₁ hxH
    exact hx₁.trans (H.integral_smul_inv_mul_eq_zero_of_notMem hh_off hf_off hxH).symm

end PointwiseConvolutionL

/-- On a locally compact Hausdorff group `G` with a regular Haar measure `μ`, `Lp.convolutionL`
applied to `(hh.toL1 h)` and `(hf.toLp f)` for an integrable function `h` and an `Lᵖ` function `f`
(`1 ≤ p < ∞`) is represented `μ`-almost everywhere by `x ↦ ∫ y, h y • f (y⁻¹ * x) ∂μ`. -/
theorem convolutionL_toLp_ae_eq [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {hp : p ≠ ∞} {h : G → 𝕜} (hh : Integrable h μ) {f : G → E} (hf : MemLp f p μ) :
    Lp.convolutionL μ p hp (hh.toL1 h) (hf.toLp f) =ᵐ[μ] fun x => ∫ y, h y • f (y⁻¹ * x) ∂μ := by
  filter_upwards [convolutionL_ae_eq (hp := hp) (hh.toL1 h) (hf.toLp f)] with x hx
  refine hx.trans (integral_congr_ae ?_)
  filter_upwards [hh.coeFn_toL1,
    (Measure.quasiMeasurePreserving_inv_mul_of_regular μ x).ae hf.coeFn_toLp] with y hy_h hy_f
  rw [hy_h, hy_f]

end LocallyCompact

end GKEK.Internal.TauCetiLocal
