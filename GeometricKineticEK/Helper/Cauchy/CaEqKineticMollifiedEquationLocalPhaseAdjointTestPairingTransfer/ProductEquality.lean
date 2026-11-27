/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquationLocalPhaseAdjointTestPairingTransfer.AdjointSupport

/-!
# Equality of phase-adjoint products on a test support
-/

@[expose] public section

open Filter Topology

namespace GKEK.Internal.Cauchy

/-- A step in the proof of equation (ca:eq:kinetic-mollified-equation); the adjoint products agree
when the representatives and potentials agree on the test support as used in the local phase-pairing
proof. -/
theorem mul_phaseLebesgueAdjointFor_eq_of_eqOn {d : ℕ}
    (U V : Pos d → ℝ) (_hV : LocallyLipschitz V) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (direction : GKEK.KineticOperatorDirection)
    (g G a : Phase d → ℝ) (ha : GKEK.IsPhaseTest a)
    (hgG : Set.EqOn g G (tsupport a))
    (hUV : ∀ x ∈ tsupport a, U =ᶠ[𝓝 x.q] V) :
    (fun x => g x * GKEK.phaseLebesgueAdjointFor direction U γ ε a x) =
      fun x => G x * GKEK.phaseLebesgueAdjointFor direction V γ ε a x := by
  funext x
  by_cases hx : x ∈ tsupport a
  · have hgx : g x = G x := hgG hx
    have hgrad : gradient U x.q = gradient V x.q := (hUV x hx).gradient_eq
    have hop : GKEK.phaseLebesgueAdjointFor direction U γ ε a x =
        GKEK.phaseLebesgueAdjointFor direction V γ ε a x := by
      cases direction <;>
        simp [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
          GKEK.spatialLebesgueAdjoint, GKEK.spatialLebesgueAdjointOfAdjOp, hgrad]
    rw [hgx, hop]
  · have hUsubset :=
      GKEK.Internal.Cauchy.phaseLebesgueAdjointFor_support_subset_tsupport
        U γ ε hγ hε direction a ha
    have hVsubset :=
      GKEK.Internal.Cauchy.phaseLebesgueAdjointFor_support_subset_tsupport
        V γ ε hγ hε direction a ha
    have hUzero : GKEK.phaseLebesgueAdjointFor direction U γ ε a x = 0 := by
      by_contra hne
      exact hx (hUsubset (Function.mem_support.mpr hne))
    have hVzero : GKEK.phaseLebesgueAdjointFor direction V γ ε a x = 0 := by
      by_contra hne
      exact hx (hVsubset (Function.mem_support.mpr hne))
    rw [hUzero, hVzero]
    simp

end GKEK.Internal.Cauchy

end
