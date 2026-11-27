/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyCutoff.PhaseDifferentialData

/-!
# Support of the ordinary phase adjoint
-/

@[expose] public section

open Set

namespace GKEK.Internal.Cauchy

/-- A step in the proof of equation (ca:eq:kinetic-mollified-equation); the ordinary phase adjoint
of a compactly supported phase test is supported in that test's topological support. -/
theorem phaseLebesgueAdjointFor_support_subset_tsupport {d : ℕ} (U : Pos d → ℝ)
    (γ ε : ℝ) (_hγ : 0 < γ) (_hε : 0 < ε)
    (direction : GKEK.KineticOperatorDirection) (a : Phase d → ℝ)
    (ha : GKEK.IsPhaseTest a) :
    Function.support (GKEK.phaseLebesgueAdjointFor direction U γ ε a) ⊆ tsupport a := by
  intro x hx
  by_contra hx_not
  obtain ⟨⟨_, hQsupport⟩, ⟨_, hPsupport⟩, ⟨_, hLsupport⟩⟩ :=
    GKEK.Internal.Cauchy.kineticCauchyPhaseDifferentialData a ha
  have hQ : GKEK.gradQ (fun z => a z.2) (0, x) = 0 := by
    by_contra hne
    exact hx_not (hQsupport (Function.mem_support.mpr hne))
  have hP : GKEK.gradP (fun z => a z.2) (0, x) = 0 := by
    by_contra hne
    exact hx_not (hPsupport (Function.mem_support.mpr hne))
  have hL : GKEK.lapP (fun z => a z.2) (0, x) = 0 := by
    by_contra hne
    exact hx_not (hLsupport (Function.mem_support.mpr hne))
  have ha0 : a x = 0 := by
    by_contra hne
    exact hx_not (subset_tsupport a (Function.mem_support.mpr hne))
  have hzero : GKEK.phaseLebesgueAdjointFor direction U γ ε a x = 0 := by
    cases direction <;>
      simp [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
        GKEK.spatialLebesgueAdjoint, GKEK.spatialLebesgueAdjointOfAdjOp,
        hQ, hP, hL, ha0]
  exact (Function.mem_support.mp hx) hzero

end GKEK.Internal.Cauchy

end
