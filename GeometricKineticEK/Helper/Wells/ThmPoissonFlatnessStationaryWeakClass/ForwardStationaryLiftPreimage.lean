/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution

/-!
# Forward stationary lift on the reflected preimage domain

This helper proves the forward stationary kinetic lift used by the stationary weak class step in the
proof of Theorem (thm:poisson-flatness). -/

@[expose] public section

open MeasureTheory Set

namespace GKEK.Internal.Wells

/-- **The stationary weak class step in the proof of Theorem (thm:poisson-flatness).** Lift a
stationary forward equation to the time product over the preimage of the phase domain under position
reflection. -/
theorem poisson_flatness_forward_stationary_lift_preimage {d : ℕ}
    {D : Set (GKEK.Phase d)} {I : Set ℝ} (hI : IsOpen I)
    (U : GKEK.Pos d → ℝ) (hU : LocallyLipschitzOn (GKEK.projQ D) U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    {w r : GKEK.Phase d → ℝ} {G : GKEK.Phase d → GKEK.Pos d}
    (hG : GKEK.HasWeakMomentumGradientOn D w G)
    (hEq : GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε w r) :
    let R : GKEK.Phase d → GKEK.Phase d := fun x => GKEK.Phase.mk (-x.q) x.p
    GKEK.KineticLocalWeakEquation (I ×ˢ (R ⁻¹' D)) γ ε
      (fun z => -(gradient U (R z.2).q + γ • z.2.p))
      (fun z => r (R z.2)) (fun z => w (R z.2)) (fun z => G (R z.2)) := by
  let R : GKEK.Phase d → GKEK.Phase d := fun x => GKEK.Phase.mk (-x.q) x.p
  change GKEK.KineticLocalWeakEquation (I ×ˢ (R ⁻¹' D)) γ ε
    (fun z => -(gradient U (R z.2).q + γ • z.2.p))
    (fun z => r (R z.2)) (fun z => w (R z.2)) (fun z => G (R z.2))
  have hR : Function.Involutive R := by
    intro x
    simp only [R, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, neg_neg]
  have hImage : R '' D = R ⁻¹' D := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [Set.mem_preimage, hR y] using hy
    · intro hx
      refine ⟨R x, ?_, hR x⟩
      simpa only [Set.mem_preimage] using hx
  obtain ⟨_, _, _, _, _, _, h7, _⟩ :=
    GKEK.Internal.Cauchy.kineticLocalEstimatesOperatorSubstitution
      (d := d) U γ ε hγ hε
  have hStationaryPackage := h7 D hG.1 hU w r hEq.2.1 hEq.2.2.1
  have hKinetic :=
    hStationaryPackage.2.2.2.2.1 D hG.1 hU w r G hG hEq I hI
  rw [← hImage]
  simpa [R, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
    neg_add_rev, sub_eq_add_neg, add_comm] using hKinetic

end GKEK.Internal.Wells

end
