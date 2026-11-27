/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.KineticOperator

import GeometricKineticEK.Helper.Cauchy.LcEqIbp.StationaryDerivativesCongr

/-!
# Local phase operator transfer
-/

@[expose] public noncomputable section

open Filter MeasureTheory Topology

namespace GKEK.Internal.Cauchy

/-- A step in the proof of equation (ca:eq:kinetic-mollified-equation); local germs of the phase
function and potential transfer the stationary phase operator across the support of the multiplier.
-/
theorem phaseOperator_integral_mul_congr_of_eventuallyEq {d : ℕ}
    (U V : Pos d → ℝ) (_hV : LocallyLipschitz V) (γ ε : ℝ) (_hγ : 0 < γ) (_hε : 0 < ε)
    (direction : GKEK.KineticOperatorDirection) (g G a : Phase d → ℝ)
    (hG : ContDiff ℝ 2 G) (ha : MemLp a 2 volume)
    (hGg : ∀ x ∈ tsupport a, G =ᶠ[𝓝 x] g)
    (hUV : ∀ x ∈ tsupport a, U =ᶠ[𝓝 x.q] V)
    (hA : MemLp (fun x =>
      if direction = .forward then GKEK.generator V γ ε (fun z => G z.2) (0, x)
      else GKEK.adjOp V γ ε (fun z => G z.2) (0, x)) 2 volume) :
    let A : Phase d → ℝ := fun x =>
      if direction = .forward then GKEK.generator V γ ε (fun z => G z.2) (0, x)
      else GKEK.adjOp V γ ε (fun z => G z.2) (0, x)
    let A₀ : Phase d → ℝ := fun x =>
      if direction = .forward then GKEK.generator U γ ε (fun z => g z.2) (0, x)
      else GKEK.adjOp U γ ε (fun z => g z.2) (0, x)
    Integrable (fun x => a x * A₀ x) volume ∧
      (∫ x, A x * a x ∂volume) = ∫ x, a x * A₀ x ∂volume := by
  let A : Phase d → ℝ := fun x =>
    if direction = .forward then GKEK.generator V γ ε (fun z => G z.2) (0, x)
    else GKEK.adjOp V γ ε (fun z => G z.2) (0, x)
  let A₀ : Phase d → ℝ := fun x =>
    if direction = .forward then GKEK.generator U γ ε (fun z => g z.2) (0, x)
    else GKEK.adjOp U γ ε (fun z => g z.2) (0, x)
  change Integrable (fun x => a x * A₀ x) volume ∧
    (∫ x, A x * a x ∂volume) = ∫ x, a x * A₀ x ∂volume
  have hoperator (x : Phase d) (hx : x ∈ tsupport a) : A x = A₀ x := by
    have hder := lionsStationaryDerivatives_congr G g x hG.contDiffAt (hGg x hx)
    have hgrad : gradient U x.q = gradient V x.q := (hUV x hx).gradient_eq
    cases direction with
    | forward =>
        change GKEK.generator V γ ε (fun z => G z.2) (0, x) =
          GKEK.generator U γ ε (fun z => g z.2) (0, x)
        unfold GKEK.generator
        rw [hgrad.symm, hder.1, hder.2.1, hder.2.2]
    | adjoint =>
        change GKEK.adjOp V γ ε (fun z => G z.2) (0, x) =
          GKEK.adjOp U γ ε (fun z => g z.2) (0, x)
        unfold GKEK.adjOp
        rw [hgrad.symm, hder.1, hder.2.1, hder.2.2]
  have hproduct (x : Phase d) : A x * a x = a x * A₀ x := by
    by_cases hx : x ∈ tsupport a
    · rw [hoperator x hx]
      ring
    · have hzero : a x = 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
      simp [hzero]
  change MemLp A 2 volume at hA
  have hmul : Integrable (fun x => A x * a x) volume := hA.integrable_mul ha
  have hmul₀ : Integrable (fun x => a x * A₀ x) volume :=
    hmul.congr (Filter.Eventually.of_forall hproduct)
  refine ⟨hmul₀, ?_⟩
  exact integral_congr_ae (Filter.Eventually.of_forall hproduct)

end GKEK.Internal.Cauchy

end
