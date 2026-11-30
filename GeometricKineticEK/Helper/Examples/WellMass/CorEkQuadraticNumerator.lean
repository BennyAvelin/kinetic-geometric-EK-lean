/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import GeometricKineticEK.Frozen.Defs.QuadMin
public import GeometricKineticEK.Frozen.Defs.quadNumer
public import GeometricKineticEK.Frozen.Defs.wellMass
public import GeometricKineticEK.Helper.Examples.WellMass.EqLaplaceMass

/-! # Quadratic-well numerator -/

@[expose] public section

open Filter MeasureTheory Topology Asymptotics

namespace GKEK.Internal.Examples.WellMass

/-- The numerator step in the proof of Corollary (cor:ek-quadratic), from the proof of Corollary
(cor:ek-quadratic): the frozen well mass is equivalent to the explicit quadratic numerator at each
sufficiently small fixed radius. -/
theorem corEkQuadraticNumerator {d : ℕ} (U : GKEK.Pos d → ℝ) (hU : LocallyLipschitz U)
    (qa : GKEK.Pos d) (Qa : Matrix (Fin d) (Fin d) ℝ) (hQa : GKEK.QuadMin U qa Qa) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (fun ε => GKEK.wellMass U qa r ε) ~[𝓝[>] (0 : ℝ)]
        (fun ε => GKEK.quadNumer U qa Qa ε) := by
  have hLaplace := GKEK.Internal.Examples.WellMass.eqLaplaceMass U hU qa Qa hQa
  filter_upwards [hLaplace] with r hLaplace
  have hscaled :
      (fun ε : ℝ => (2 * Real.pi * ε) ^ ((d : ℝ) / 2) *
        (∫ q in Metric.ball qa r, Real.exp (-U q / ε))) ~[𝓝[>] (0 : ℝ)]
      (fun ε => (2 * Real.pi * ε) ^ ((d : ℝ) / 2) *
        ((2 * Real.pi * ε) ^ ((d : ℝ) / 2) *
          Real.exp (-U qa / ε) / Real.sqrt Qa.det)) :=
    (IsEquivalent.refl).mul hLaplace
  have hleft :
      (fun ε : ℝ => GKEK.wellMass U qa r ε) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun ε => (2 * Real.pi * ε) ^ ((d : ℝ) / 2) *
          (∫ q in Metric.ball qa r, Real.exp (-U q / ε))) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [GKEK.wellMass]
  have hright :
      (fun ε : ℝ => (2 * Real.pi * ε) ^ ((d : ℝ) / 2) *
        ((2 * Real.pi * ε) ^ ((d : ℝ) / 2) *
          Real.exp (-U qa / ε) / Real.sqrt Qa.det)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun ε => GKEK.quadNumer U qa Qa ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [GKEK.quadNumer]
    have hpow :
        (2 * Real.pi * ε) ^ ((d : ℝ) / 2) *
          (2 * Real.pi * ε) ^ ((d : ℝ) / 2) =
        (2 * Real.pi * ε) ^ (d : ℝ) := by
      have hεpos : 0 < ε := hε
      have hbase : 0 < 2 * Real.pi * ε := by positivity
      rw [← Real.rpow_add hbase]
      congr 1
      ring
    calc
      (2 * Real.pi * ε) ^ ((d : ℝ) / 2) *
          ((2 * Real.pi * ε) ^ ((d : ℝ) / 2) * Real.exp (-U qa / ε) /
            Real.sqrt Qa.det) =
          ((2 * Real.pi * ε) ^ ((d : ℝ) / 2) *
            (2 * Real.pi * ε) ^ ((d : ℝ) / 2)) *
            Real.exp (-U qa / ε) / Real.sqrt Qa.det := by ring
      _ = (2 * Real.pi * ε) ^ (d : ℝ) *
          Real.exp (-U qa / ε) / Real.sqrt Qa.det := by rw [hpow]
  exact (hscaled.congr_left hleft.symm).congr_right hright

end GKEK.Internal.Examples.WellMass

end
