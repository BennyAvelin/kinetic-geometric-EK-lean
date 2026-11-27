/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionPositivePartRegularizer

/-!
# Smoothness of the positive-part regularizer
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace GKEK.Internal.Cauchy

/-- The positive-part regularizer built from `Real.smoothTransition` is smooth (the comparison step
in the proof of Lemma (ca:lem:pde-kinetic-evolution)). -/
theorem comparisonRegularizerSmooth (a : {a : ℝ // 0 < a}) :
    ContDiff ℝ ∞ (positivePartRegularizer Real.smoothTransition a) := by
  have hprops := positivePartRegularizerProperties Real.smoothTransition
    Real.smoothTransition.contDiff Real.smoothTransition.monotone
    (fun r hr => Real.smoothTransition.zero_of_nonpos hr)
    (fun r hr => Real.smoothTransition.one_of_one_le hr) a
  have hC2 : ContDiff ℝ 2 (positivePartRegularizer Real.smoothTransition a) := hprops.1
  have hsecond :
      deriv (deriv (positivePartRegularizer Real.smoothTransition a)) =
        fun r => Real.smoothTransition (r / a.1) := hprops.2.1
  have hprofile : ContDiff ℝ ∞ (fun r : ℝ => Real.smoothTransition (r / a.1)) := by
    exact Real.smoothTransition.contDiff.comp (contDiff_id.div_const a.1)
  have hderivSmooth :
      ContDiff ℝ ∞ (deriv (positivePartRegularizer Real.smoothTransition a)) := by
    apply (contDiff_infty_iff_deriv).2
    refine ⟨hC2.differentiable_deriv_two, ?_⟩
    rw [hsecond]
    exact hprofile
  apply (contDiff_infty_iff_deriv).2
  exact ⟨hC2.differentiable (by norm_num), hderivSmooth⟩

end GKEK.Internal.Cauchy
