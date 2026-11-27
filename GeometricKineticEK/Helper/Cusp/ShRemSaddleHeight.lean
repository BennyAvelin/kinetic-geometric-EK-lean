/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.ShRemSaddleHeightSublevelSides
public import GeometricKineticEK.Helper.Cusp.ShRemSaddleHeightAxisConnection
public import GeometricKineticEK.Helper.Cusp.ShRemSaddleHeightCutAdmissibility

/-! # The communication height and canonical cut at the cusp saddle -/

@[expose] public section

open Set Topology
open scoped unitInterval

namespace GKEK.Internal.Cusp

private theorem cuspPathHeightLower {d : ℕ} (U : Pos d → ℝ)
    (hham : Continuous (ham U)) (curve : C(unitInterval, Phase d))
    (xa xb : Phase d) (hcurve0 : curve 0 = xa) (hcurve1 : curve 1 = xb) :
    max (ham U xa) (ham U xb) ≤ ⨆ t : unitInterval, ham U (curve t) := by
  have hcurveCont : Continuous fun t : unitInterval => ham U (curve t) :=
    hham.comp curve.continuous
  have hcurveBdd : BddAbove (Set.range fun t : unitInterval => ham U (curve t)) :=
    (isCompact_range hcurveCont).bddAbove
  apply max_le
  · calc
      ham U xa = ham U (curve 0) := by rw [hcurve0]
      _ ≤ ⨆ t : unitInterval, ham U (curve t) := le_ciSup hcurveBdd 0
  · calc
      ham U xb = ham U (curve 1) := by rw [hcurve1]
      _ ≤ ⨆ t : unitInterval, ham U (curve t) := le_ciSup hcurveBdd 1

/-- Remark (sh:rem:saddle-height): the communication height is the cusp saddle height, strict
sublevel components and the two half slabs have their stated sides, the separator has the saddle
energy and path-crossing properties, and it is an admissible cut at every lower terminal level with
positive projected distances. -/
theorem cuspSaddleHeight {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (hstand : GKEK.Standing U qa qb) :
    GKEK.Raw.commHeight U (Phase.mk qa 0) (Phase.mk qb 0) = geo.height ∧
    (∀ t, t ≤ geo.height → ∀ x, ham U x < t →
      (((connectedComponentIn {y : Phase d | ham U y < t} x) ⊆
          {y | y.q ∈ geo.separatingDomain} ∧
        Phase.mk qa 0 ∈ connectedComponentIn {y : Phase d | ham U y < t} x) ∨
       ((connectedComponentIn {y : Phase d | ham U y < t} x) ⊆
          {y | y.q ∉ closure geo.separatingDomain} ∧
        Phase.mk qb 0 ∈ connectedComponentIn {y : Phase d | ham U y < t} x))) ∧
    (∀ t ∈ Ioo (-geo.radius) 0, ∀ y ∈ geo.transverseDomain,
      geo.chart.symm (WithLp.toLp 2 (t, y)) ∈ geo.separatingDomain) ∧
    (∀ t ∈ Ioo 0 geo.radius, ∀ y ∈ geo.transverseDomain,
      geo.chart.symm (WithLp.toLp 2 (t, y)) ∉ closure geo.separatingDomain) ∧
    (∀ q ∈ frontier geo.separatingDomain, ∀ p : Pos d,
      geo.height ≤ ham U (Phase.mk q p)) ∧
    (∀ curve : C(unitInterval, Phase d),
      curve 0 = Phase.mk qa 0 → curve 1 = Phase.mk qb 0 →
      ∃ t, (curve t).q ∈ frontier geo.separatingDomain ∧
        geo.height ≤ ham U (curve t)) ∧
    ∀ lam, lam < geo.height → ∀ A B : Set (Phase d),
      GKEK.IsLevel U qa qb lam → GKEK.IsTerminal U lam qa A →
      GKEK.IsTerminal U lam qb B → Disjoint A B →
      frontier geo.separatingDomain ∈ GKEK.configCuts hd U A B ∧
        (∃ rA, 0 < rA ∧ ∀ q ∈ GKEK.projQ A,
          rA ≤ Metric.infDist q (frontier geo.separatingDomain)) ∧
        (∃ rB, 0 < rB ∧ ∀ q ∈ GKEK.projQ B,
          rB ≤ Metric.infDist q (frontier geo.separatingDomain)) := by
  have hsub := cuspSublevelSides hd U qa qb geo hstand
  have haxis := cuspAxisConnection hd U qa qb geo hstand
  have hham : Continuous (ham U) := by
    have hUcont : Continuous U := LocallyLipschitz.continuous hstand.lip
    change Continuous (fun x : Phase d =>
      U ((WithLp.ofLp x).1) + ‖(WithLp.ofLp x).2‖ ^ 2 / 2)
    fun_prop
  have hcommUpper : GKEK.Raw.commHeight U (Phase.mk qa 0) (Phase.mk qb 0) ≤ geo.height := by
    rcases haxis.2.2.2 with ⟨curve, hcurve0, hcurve1, hcurve⟩
    have hsup : (⨆ t : unitInterval, ham U (curve t)) ≤ geo.height := by
      apply ciSup_le
      intro t
      exact hcurve t
    have hcommBdd : BddBelow (Set.range fun path :
        {curve : C(unitInterval, Phase d) //
          curve 0 = Phase.mk qa 0 ∧ curve 1 = Phase.mk qb 0} =>
        ⨆ t : unitInterval, ham U (path.1 t)) := by
      refine ⟨max (ham U (Phase.mk qa 0)) (ham U (Phase.mk qb 0)), ?_⟩
      rintro y ⟨path, rfl⟩
      exact cuspPathHeightLower U hham path.1 (Phase.mk qa 0) (Phase.mk qb 0)
        path.2.1 path.2.2
    calc
      GKEK.Raw.commHeight U (Phase.mk qa 0) (Phase.mk qb 0) ≤
          ⨆ t : unitInterval, ham U (curve t) := by
        change sInf (Set.range fun path :
          {curve : C(unitInterval, Phase d) //
            curve 0 = Phase.mk qa 0 ∧ curve 1 = Phase.mk qb 0} =>
          ⨆ t : unitInterval, ham U (path.1 t)) ≤ _
        exact (csInf_le hcommBdd ⟨⟨curve, ⟨hcurve0, hcurve1⟩⟩, rfl⟩)
      _ ≤ geo.height := hsup
  have hheight : GKEK.Raw.commHeight U (Phase.mk qa 0) (Phase.mk qb 0) = geo.height :=
    le_antisymm hcommUpper hsub.1
  refine ⟨hheight, hsub.2.1, haxis.2.1, haxis.2.2.1,
    hsub.2.2.1, hsub.2.2.2, ?_⟩
  intro lam hlam A B hlevel hA hB hAB
  have hcut :=
    cuspCanonicalCutAdmissibility hd U qa qb geo hstand lam hlam A B hA hB hlevel hAB
  exact ⟨hcut.1, hcut.2.2.1, hcut.2.2.2⟩

end GKEK.Internal.Cusp
