/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcEqIbp.StationaryGibbsOperatorCompactBounds
public import GeometricKineticEK.Helper.Cauchy.LcEqIbp.StationaryDerivativesCongr

/-!
# Compact support and boundedness of the stationary adjoint cutoff
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Laplacian

namespace GKEK.Internal.Cauchy

private theorem lionsLocalDeltaAdjoint_zero_off_tsupport {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (χ : GKEK.Phase d → ℝ)
    (hχ : ContDiff ℝ 2 χ) (x : GKEK.Phase d) (hx : x ∉ tsupport χ) :
    GKEK.adjOp U γ ε (fun z => χ z.2) (0, x) = 0 := by
  have hzero : χ =ᶠ[𝓝 x] (fun _ : GKEK.Phase d => (0 : ℝ)) := by
    rw [notMem_tsupport_iff_eventuallyEq] at hx
    exact hx
  have hder := lionsStationaryDerivatives_congr χ (fun _ => (0 : ℝ)) x
    hχ.contDiffAt hzero
  unfold GKEK.adjOp
  rw [hder.1, hder.2.1, hder.2.2]
  simp [GKEK.gradQ, GKEK.gradP, GKEK.lapP]

/-- A step in the proof of the localized identity for smooth phase slices; the stationary Gibbs
adjoint of the phase cutoff is measurable, supported in its topological support, and bounded. -/
theorem lionsLocalDeltaAdjointCutoff {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (χ : GKEK.Phase d → ℝ)
    (hχ : GKEK.IsPhaseC2Test χ) :
    let A : GKEK.Phase d → ℝ := fun x =>
      GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
    Measurable A ∧ Function.support A ⊆ tsupport χ ∧
      ∃ C : ℝ, ∀ x, ‖A x‖ ≤ C := by
  let A : GKEK.Phase d → ℝ := fun x =>
    GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
  have hK : IsCompact (tsupport χ) := hχ.2.isCompact
  obtain ⟨_, Cop, hCop, hOperator⟩ :=
    lionsStationaryGibbsOperator_compactBounds U γ ε hγ hε hLip
      (tsupport χ) hK
  have hOp := hOperator .forward χ hχ.1
  have hAmeas : Measurable A := by
    simpa [A, GKEK.gibbsAdjointTestOperator] using hOp.1
  have hAon (x : GKEK.Phase d) (hx : x ∈ tsupport χ) :
      ‖A x‖ ≤ Cop * (‖fderiv ℝ χ x‖ + ‖iteratedFDeriv ℝ 2 χ x‖) := by
    simpa [A, GKEK.gibbsAdjointTestOperator] using hOp.2.1 x hx
  have hAoff (x : GKEK.Phase d) (hx : x ∉ tsupport χ) : A x = 0 := by
    exact lionsLocalDeltaAdjoint_zero_off_tsupport U γ ε χ hχ.1 x hx
  have hderivCont : Continuous (fun x => fderiv ℝ χ x) :=
    hχ.1.continuous_fderiv (by norm_num)
  have hhessianCont : Continuous (fun x => iteratedFDeriv ℝ 2 χ x) :=
    hχ.1.continuous_iteratedFDeriv (by norm_num)
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn hderivCont.continuousOn
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn hhessianCont.continuousOn
  have hD₁ (x : GKEK.Phase d) (hx : x ∈ tsupport χ) :
      ‖fderiv ℝ χ x‖ ≤ max C₁ 0 :=
    (hC₁ x hx).trans (le_max_left C₁ 0)
  have hD₂ (x : GKEK.Phase d) (hx : x ∈ tsupport χ) :
      ‖iteratedFDeriv ℝ 2 χ x‖ ≤ max C₂ 0 :=
    (hC₂ x hx).trans (le_max_left C₂ 0)
  refine ⟨hAmeas, ?_, ?_⟩
  · intro x hx
    change A x ≠ 0 at hx
    by_contra hnot
    exact hx (hAoff x hnot)
  · refine ⟨max (Cop * (max C₁ 0 + max C₂ 0)) 0, ?_⟩
    intro x
    change ‖A x‖ ≤ max (Cop * (max C₁ 0 + max C₂ 0)) 0
    by_cases hx : x ∈ tsupport χ
    · calc
        ‖A x‖ ≤ Cop * (‖fderiv ℝ χ x‖ + ‖iteratedFDeriv ℝ 2 χ x‖) := hAon x hx
        _ ≤ Cop * (max C₁ 0 + max C₂ 0) :=
          mul_le_mul_of_nonneg_left (add_le_add (hD₁ x hx) (hD₂ x hx)) hCop
        _ ≤ max (Cop * (max C₁ 0 + max C₂ 0)) 0 := le_max_left _ _
    · rw [hAoff x hx]
      simp

end GKEK.Internal.Cauchy

end
