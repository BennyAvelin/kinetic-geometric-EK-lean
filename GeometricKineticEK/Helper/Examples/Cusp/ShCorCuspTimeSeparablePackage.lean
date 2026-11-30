/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.quadForm
public import GeometricKineticEK.Helper.Examples.Cusp.EncCuspSeparablePackage

/-!
# Separable package for the cusp-time corollary
-/

@[expose] public section

open Set

namespace GKEK.Internal.Examples.Cusp

/-- The separable package step in the proof of Corollary (sh:cor:cusp-time), with. Exact quadratic
transverse data and a sharp unstable profile yield the frozen separable saddle and fixed-data
package. -/
theorem cuspTimeSeparablePackage {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (geo : GKEK.Internal.Cusp.CuspGeometrySeparation hd U qa qb)
    (hsharp : GKEK.Internal.Cusp.CuspSharpProfile geo.unstable)
    (Qp : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ)
    (hQp : Qp.PosDef)
    (htrans : geo.transverse = GKEK.quadForm Qp)
    (hExact : ∀ s ∈ Ioo (-geo.radius) geo.radius, ∀ y ∈ geo.transverseDomain,
      U (geo.chart.symm (WithLp.toLp 2 (s, y))) =
        geo.height - geo.unstable s + GKEK.quadForm Qp y) :
    GKEK.CuspSaddleSep hd U qa qb ∧
      GKEK.CuspSepData hd U qa qb geo.chart geo.height geo.radius geo.compactRadius
        geo.saddleRadius geo.transverseDomain geo.unstable (GKEK.quadForm Qp) geo.modulus := by
  have _hdetpos : 0 < Qp.det := hQp.det_pos
  have hzero : (0 : ℝ) ∈ Ioo (-geo.radius) geo.radius := by
    constructor <;> linarith [geo.radius_pos]
  have hmix : ∀ s ∈ Ioo (-geo.radius) geo.radius, ∀ y ∈ geo.transverseDomain,
      GKEK.Internal.Cusp.cuspMixedRemainder geo.chart U geo.height
        geo.unstable geo.transverse s y = 0 := by
    intro s hs y hy
    simp only [GKEK.Internal.Cusp.cuspMixedRemainder,
      GKEK.Internal.Cusp.cuspRemainder]
    rw [htrans, hExact s hs y hy, hExact 0 hzero y hy]
    ring
  have hencoded := cuspSepDataEncoding hd U qa qb geo.chart geo.height geo.radius
    geo.compactRadius geo.saddleRadius geo.transverseDomain geo.unstable
    (GKEK.quadForm Qp) geo.modulus
  have hfixed : ∃ geo' : GKEK.Internal.Cusp.CuspGeometrySeparation hd U qa qb,
      geo'.chart = geo.chart ∧ geo'.height = geo.height ∧ geo'.radius = geo.radius ∧
      geo'.compactRadius = geo.compactRadius ∧ geo'.saddleRadius = geo.saddleRadius ∧
      geo'.transverseDomain = geo.transverseDomain ∧ geo'.unstable = geo.unstable ∧
      geo'.transverse = GKEK.quadForm Qp ∧ geo'.modulus = geo.modulus ∧
      GKEK.Internal.Cusp.CuspSharpProfile geo'.unstable ∧
      ∀ s ∈ Ioo (-geo.radius) geo.radius, ∀ y ∈ geo.transverseDomain,
        GKEK.Internal.Cusp.cuspMixedRemainder geo'.chart U geo'.height
          geo'.unstable geo'.transverse s y = 0 := by
    exact ⟨geo, rfl, rfl, rfl, rfl, rfl, rfl, rfl, htrans, rfl, hsharp, hmix⟩
  have hdata : GKEK.CuspSepData hd U qa qb geo.chart geo.height geo.radius
      geo.compactRadius geo.saddleRadius geo.transverseDomain geo.unstable
      (GKEK.quadForm Qp) geo.modulus := hencoded.2.mpr hfixed
  refine ⟨?_, hdata⟩
  exact ⟨geo.chart, geo.height, geo.radius, geo.compactRadius, geo.saddleRadius,
    geo.transverseDomain, geo.unstable, GKEK.quadForm Qp, geo.modulus, hdata⟩

end GKEK.Internal.Examples.Cusp

end
