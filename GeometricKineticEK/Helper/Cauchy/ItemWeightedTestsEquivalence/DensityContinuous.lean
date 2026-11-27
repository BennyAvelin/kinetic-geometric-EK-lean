/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

/-!
# Continuity and positivity of the Gibbs density
-/

@[expose] public section

open Topology

namespace GKEK.Internal.Cauchy

/-- A step in the proof of item (item:weighted-tests-equivalence): the Gibbs density is continuous
on the domain and strictly positive everywhere when the potential is continuous on the configuration
projection. -/
theorem weightedTestsEquivalenceDensityContinuousOn {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (_hε : 0 < ε) (D : Set (GKEK.Phase d))
    (hU : ContinuousOn U (GKEK.Phase.q '' D)) :
    ContinuousOn (GKEK.gibbsDensity U ε) D ∧
      ∀ x : GKEK.Phase d, 0 < GKEK.gibbsDensity U ε x := by
  constructor
  · have hUq : ContinuousOn (fun x : GKEK.Phase d => U x.q) D := by
      apply hU.comp
      · exact (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).continuousOn
      · intro x hx
        exact ⟨x, hx, rfl⟩
    have hp : ContinuousOn (fun x : GKEK.Phase d => ‖x.p‖) D :=
      (continuous_norm.comp
        (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d))).continuousOn
    have hkin : ContinuousOn (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) D := by
      exact (continuous_pow 2).comp_continuousOn hp |>.div_const 2
    have hham : ContinuousOn
        (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2) D := hUq.add hkin
    have hexp : Continuous (fun y : ℝ => Real.exp (-y / ε)) := by fun_prop
    change ContinuousOn
      (fun x : GKEK.Phase d => Real.exp (-(U x.q + ‖x.p‖ ^ 2 / 2) / ε)) D
    exact hexp.comp_continuousOn hham
  · intro x
    exact Real.exp_pos _

end GKEK.Internal.Cauchy
