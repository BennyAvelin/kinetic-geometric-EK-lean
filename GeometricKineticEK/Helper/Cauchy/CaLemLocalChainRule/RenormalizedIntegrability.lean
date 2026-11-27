/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.WeakSolutions

/-! # Local integrability of renormalized quantities -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Cauchy

private theorem localChainRenormalized_memLpTop_comp {X : Type*}
    [MeasurableSpace X] [TopologicalSpace X]
    (μ : Measure X) (K : Set X) (u : X → ℝ)
    (hu : MemLp u ∞ (μ.restrict K)) (f : ℝ → ℝ) (hf : Continuous f) :
    MemLp (fun x => f (u x)) ∞ (μ.restrict K) := by
  let μK : Measure X := μ.restrict K
  let M : ℝ := lpNorm u ∞ μK
  have hM : 0 ≤ M := lpNorm_nonneg
  have huBound : ∀ᵐ x ∂μK, ‖u x‖ ≤ M := by
    simpa [M] using ae_le_lpNorm_exponent_top hu
  let J : Set ℝ := Set.Icc (-M) M
  have hJ : IsCompact J := isCompact_Icc
  have hJbdd : BddAbove ((fun y => ‖f y‖) '' J) :=
    hJ.bddAbove_image (f := fun y => ‖f y‖) hf.norm.continuousOn
  obtain ⟨C, hC⟩ := bddAbove_def.mp hJbdd
  have hbound : ∀ᵐ x ∂μK, ‖f (u x)‖ ≤ C := by
    filter_upwards [huBound] with x hx
    have hxabs : |u x| ≤ M := by simpa only [Real.norm_eq_abs] using hx
    have hxJ : u x ∈ J := by
      change u x ∈ Set.Icc (-M) M
      exact abs_le.mp hxabs
    exact hC _ (Set.mem_image_of_mem _ hxJ)
  exact memLp_top_of_bound (hf.comp_aestronglyMeasurable hu.aestronglyMeasurable) C hbound

set_option linter.style.haveILetI false in
private theorem localChainRenormalized_integrableOn_compact
    {X E : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (K : Set X) (hK : IsCompact K) (u s : X → ℝ) (G : X → E)
    (hu : MemLp u ∞ (μ.restrict K)) (hs : MemLp s 2 (μ.restrict K))
    (hG : MemLp G 2 (μ.restrict K)) (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) :
    Integrable (fun z => β (u z)) (μ.restrict K) ∧
    Integrable (fun z => deriv β (u z) * s z) (μ.restrict K) ∧
    Integrable (fun z => deriv (deriv β) (u z) * ‖G z‖ ^ 2) (μ.restrict K) := by
  let μK : Measure X := μ.restrict K
  letI instCauchyLocalChainRenormCompactFinite : IsFiniteMeasure μK :=
    ⟨by simpa [μK] using hK.measure_lt_top⟩
  have hβ' : Continuous (deriv β) := hβ.continuous_deriv (by norm_num)
  have hβderiv : ContDiff ℝ 1 (deriv β) := hβ.deriv'
  have hβ'' : Continuous (deriv (deriv β)) := hβderiv.continuous_deriv (by norm_num)
  have hβMem : MemLp (fun z => β (u z)) ∞ μK :=
    localChainRenormalized_memLpTop_comp μ K u hu β hβ.continuous
  have hβInt : Integrable (fun z => β (u z)) μK := hβMem.integrable (by norm_num)
  have hsInt : Integrable s μK := hs.integrable (by norm_num)
  have hβ'Mem : MemLp (fun z => deriv β (u z)) ∞ μK :=
    localChainRenormalized_memLpTop_comp μ K u hu (deriv β) hβ'
  have hβ'Bound := ae_le_lpNorm_exponent_top hβ'Mem
  have hβ'AEStrong : AEStronglyMeasurable (fun z => deriv β (u z)) μK :=
    hβ'.comp_aestronglyMeasurable hu.aestronglyMeasurable
  have hsourceInt : Integrable (fun z => deriv β (u z) * s z) μK :=
    hsInt.bdd_mul hβ'AEStrong hβ'Bound
  have hβ''Mem : MemLp (fun z => deriv (deriv β) (u z)) ∞ μK :=
    localChainRenormalized_memLpTop_comp μ K u hu (deriv (deriv β)) hβ''
  have hβ''Bound := ae_le_lpNorm_exponent_top hβ''Mem
  have hβ''AEStrong : AEStronglyMeasurable (fun z => deriv (deriv β) (u z)) μK :=
    hβ''.comp_aestronglyMeasurable hu.aestronglyMeasurable
  have hgradSqInt : Integrable (fun z => ‖G z‖ ^ 2) μK :=
    hG.integrable_norm_pow (p := 2) (by norm_num)
  have hgradInt : Integrable
      (fun z => deriv (deriv β) (u z) * ‖G z‖ ^ 2) μK :=
    hgradSqInt.bdd_mul hβ''AEStrong hβ''Bound
  exact ⟨hβInt, hsourceInt, hgradInt⟩

/-- A step in the proof of Lemma (ca:lem:local-chain-rule): local integrability of the renormalized
function, source term, and gradient-square term on the open domain. -/
theorem local_chain_renormalized_locallyIntegrable
    {X E : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (D : Set X) (hD : IsOpen D) (u s : X → ℝ) (G : X → E)
    (hu : LocallyEssentiallyBoundedOn μ D u)
    (hs : LocallyMemLpOn μ D s) (hG : LocallyMemLpOn μ D G)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) :
    LocallyIntegrableOn (fun z => β (u z)) D μ ∧
    LocallyIntegrableOn (fun z => deriv β (u z) * s z) D μ ∧
    LocallyIntegrableOn (fun z => deriv (deriv β) (u z) * ‖G z‖ ^ 2) D μ := by
  simp_rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  refine ⟨?_, ?_, ?_⟩
  · intro K hKD hK
    have huK : MemLp u ∞ (μ.restrict K) := hu K hK hKD
    have hsK : MemLp s 2 (μ.restrict K) := hs K hK hKD
    have hGK : MemLp G 2 (μ.restrict K) := hG K hK hKD
    exact (localChainRenormalized_integrableOn_compact μ K hK u s G huK hsK hGK β hβ).1
  · intro K hKD hK
    have huK : MemLp u ∞ (μ.restrict K) := hu K hK hKD
    have hsK : MemLp s 2 (μ.restrict K) := hs K hK hKD
    have hGK : MemLp G 2 (μ.restrict K) := hG K hK hKD
    exact (localChainRenormalized_integrableOn_compact μ K hK u s G huK hsK hGK β hβ).2.1
  · intro K hKD hK
    have huK : MemLp u ∞ (μ.restrict K) := hu K hK hKD
    have hsK : MemLp s 2 (μ.restrict K) := hs K hK hKD
    have hGK : MemLp G 2 (μ.restrict K) := hG K hK hKD
    exact (localChainRenormalized_integrableOn_compact μ K hK u s G huK hsK hGK β hβ).2.2

end GKEK.Internal.Cauchy
