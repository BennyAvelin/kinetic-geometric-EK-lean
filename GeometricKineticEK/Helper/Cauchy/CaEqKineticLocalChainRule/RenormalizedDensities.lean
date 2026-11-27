/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcEqLocalDelta.AdjointCutoff

/-! # Integrability of the renormalized chain-rule densities -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cauchy

private theorem kineticLocalChainRuleRenormalizedMemLpTopComp
    {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (u : X → ℝ) (hu : MemLp u ⊤ μ)
    (f : ℝ → ℝ) (hf : Continuous f) :
    MemLp (fun x => f (u x)) ⊤ μ := by
  let M : ℝ := lpNorm u ⊤ μ
  have huBound : ∀ᵐ x ∂μ, ‖u x‖ ≤ M := by
    simpa [M] using (ae_le_lpNorm_exponent_top hu)
  let J : Set ℝ := Icc (-M) M
  have hJ : IsCompact J := isCompact_Icc
  have hJbdd : BddAbove ((fun y => ‖f y‖) '' J) :=
    hJ.bddAbove_image (f := fun y => ‖f y‖) hf.norm.continuousOn
  obtain ⟨C, hC⟩ := bddAbove_def.mp hJbdd
  have hbound : ∀ᵐ x ∂μ, ‖f (u x)‖ ≤ C := by
    filter_upwards [huBound] with x hx
    have hxabs : |u x| ≤ M := by simpa only [Real.norm_eq_abs] using hx
    have hxJ : u x ∈ J := abs_le.mp hxabs
    exact hC _ (Set.mem_image_of_mem _ hxJ)
  exact memLp_top_of_bound
    (hf.comp_aestronglyMeasurable hu.aestronglyMeasurable) C hbound

private theorem kineticLocalChainRulePhaseTestMemLpTop
    {d : ℕ} (μ : Measure (ℝ × Phase d)) [IsFiniteMeasure μ]
    (χ : Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ) :
    MemLp (fun z : ℝ × Phase d => χ z.2) ⊤ μ := by
  have hχcont : Continuous χ := hχ.1.continuous
  have hK : IsCompact (tsupport χ) := hχ.2.isCompact
  obtain ⟨C, hC⟩ :=
    hK.exists_bound_of_continuousOn hχcont.continuousOn
  have hbound : ∀ z : ℝ × Phase d, ‖χ z.2‖ ≤ max C 0 := by
    intro z
    by_cases hz : z.2 ∈ tsupport χ
    · exact (hC z.2 hz).trans (le_max_left C 0)
    · have hzero : χ z.2 = 0 := by
        by_contra hne
        apply hz
        exact subset_tsupport χ (Function.mem_support.mpr hne)
      simp [hzero]
  exact MemLp.of_bound
    (hχcont.measurable.comp measurable_snd).aestronglyMeasurable
    (max C 0) (ae_of_all _ hbound)

set_option linter.style.haveILetI false in
/-- A step in the proof of equation (ca:eq:kinetic-local-chain-rule): the five renormalized
densities are integrable on the finite time--Gibbs strip. -/
theorem kineticLocalChainRuleRenormalizedDensities {d : ℕ}
    (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) [IsFiniteMeasure (GKEK.gibbs U ε)]
    (u : ℝ → Phase d → ℝ) (g : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hu : MemLp (Function.uncurry u) ⊤
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hg : MemLp g ⊤ ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hκ : MemLp (fun z : ℝ × Phase d => κ z.2) ⊤
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hG : MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (χ : Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ) :
    let μ := (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
    Integrable (fun z => χ z.2 * β (u z.1 z.2)) μ ∧
      Integrable (fun z => β (u z.1 z.2) *
        GKEK.adjOp U γ ε (fun y => χ y.2) (0, z.2)) μ ∧
      Integrable (fun z => χ z.2 * g z * deriv β (u z.1 z.2)) μ ∧
      Integrable (fun z => χ z.2 * κ z.2 * u z.1 z.2 *
        deriv β (u z.1 z.2)) μ ∧
      Integrable (fun z => χ z.2 * deriv (deriv β) (u z.1 z.2) *
        ‖G z‖ ^ 2) μ := by
  classical
  dsimp only
  let μ : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  let w : ℝ × Phase d → ℝ := Function.uncurry u
  let χₛ : ℝ × Phase d → ℝ := fun z => χ z.2
  let κₛ : ℝ × Phase d → ℝ := fun z => κ z.2
  let A : Phase d → ℝ := fun x =>
    GKEK.adjOp U γ ε (fun y => χ y.2) (0, x)
  let Aₛ : ℝ × Phase d → ℝ := fun z => A z.2
  let βu : ℝ × Phase d → ℝ := fun z => β (w z)
  let β'u : ℝ × Phase d → ℝ := fun z => deriv β (w z)
  let β''u : ℝ × Phase d → ℝ := fun z => deriv (deriv β) (w z)
  let dissipationCoefficient : ℝ × Phase d → ℝ := fun z => χₛ z * β''u z
  letI instCauchyRenormalizedStripFinite : IsFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  have hχmem : MemLp χₛ ⊤ μ := by
    simpa [χₛ] using kineticLocalChainRulePhaseTestMemLpTop μ χ hχ
  have hβmem : MemLp βu ⊤ μ := by
    simpa [βu, w] using
      kineticLocalChainRuleRenormalizedMemLpTopComp μ (Function.uncurry u) hu β
        hβ.continuous
  have hβ'cont : Continuous (deriv β) :=
    hβ.continuous_deriv (by norm_num)
  have hβ'mem : MemLp β'u ⊤ μ := by
    simpa [β'u, w] using
      kineticLocalChainRuleRenormalizedMemLpTopComp μ (Function.uncurry u) hu
        (deriv β) hβ'cont
  have hβderiv : ContDiff ℝ 1 (deriv β) := hβ.deriv'
  have hβ''cont : Continuous (deriv (deriv β)) :=
    hβderiv.continuous_deriv (by norm_num)
  have hβ''mem : MemLp β''u ⊤ μ := by
    simpa [β''u, w] using
      kineticLocalChainRuleRenormalizedMemLpTopComp μ (Function.uncurry u) hu
        (deriv (deriv β)) hβ''cont
  have hχgmem : MemLp (fun z => χₛ z * g z) ⊤ μ :=
    MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) hχmem hg
  have hsourceMem : MemLp (fun z => χₛ z * g z * β'u z) ⊤ μ :=
    MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) hχgmem hβ'mem
  have hχκmem : MemLp (fun z => χₛ z * κₛ z) ⊤ μ :=
    MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) hχmem hκ
  have hχκumem : MemLp (fun z => χₛ z * κₛ z * w z) ⊤ μ :=
    MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) hχκmem hu
  have habsorptionMem : MemLp
      (fun z => χₛ z * κₛ z * w z * β'u z) ⊤ μ :=
    MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) hχκumem hβ'mem
  have hfirstMem : MemLp (fun z => χₛ z * βu z) ⊤ μ :=
    MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) hχmem hβmem
  have hχβ''mem : MemLp (fun z => χₛ z * β''u z) ⊤ μ :=
    MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) hχmem hβ''mem
  have hχβ''bound := ae_le_lpNorm_exponent_top hχβ''mem
  have hGsq : Integrable (fun z => ‖G z‖ ^ 2) μ := by
    exact hG.integrable_norm_pow (p := 2) (by norm_num)
  have hdissipation : Integrable
      (fun z => dissipationCoefficient z * ‖G z‖ ^ 2) μ :=
    hGsq.bdd_mul hχβ''mem.aestronglyMeasurable hχβ''bound
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [μ, χₛ, βu, w, Function.uncurry] using
      hfirstMem.integrable (by norm_num)
  · have hAmem : MemLp Aₛ ⊤ μ := by
      have hχC2 : GKEK.IsPhaseC2Test χ :=
        ⟨hχ.1.of_le (by norm_num), hχ.2⟩
      obtain ⟨hAmeas, _, C, hC⟩ :=
        GKEK.Internal.Cauchy.lionsLocalDeltaAdjointCutoff
          U γ ε hγ hε hLip χ hχC2
      have hAₛmeas : Measurable Aₛ := by
        change Measurable (A ∘ Prod.snd)
        exact hAmeas.comp measurable_snd
      have hAₛbound : ∀ z : ℝ × Phase d, ‖Aₛ z‖ ≤ C := by
        intro z
        change ‖A z.2‖ ≤ C
        exact hC z.2
      exact MemLp.of_bound hAₛmeas.aestronglyMeasurable C
        (ae_of_all _ hAₛbound)
    have hAdjMem : MemLp (fun z => βu z * Aₛ z) ⊤ μ :=
      MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) hβmem hAmem
    simpa [μ, βu, Aₛ, A, w, Function.uncurry] using
      hAdjMem.integrable (by norm_num)
  · simpa [μ, χₛ, β'u, w, Function.uncurry] using
      hsourceMem.integrable (by norm_num)
  · simpa [μ, χₛ, κₛ, β'u, w, Function.uncurry] using
      habsorptionMem.integrable (by norm_num)
  · simpa [μ, dissipationCoefficient, χₛ, β''u, w, Function.uncurry] using
      hdissipation

end GKEK.Internal.Cauchy

end
