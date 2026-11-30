/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Examples.Cusp.ShCorSplitForceWitnesses
public import GeometricKineticEK.Helper.Cusp.ShThmCapacity
public import GeometricKineticEK.Helper.Cusp.ShRemSaddleHeightSublevelSides
public import GeometricKineticEK.Helper.Cusp.ShRemSaddleHeightAxisConnection
public import GeometricKineticEK.Helper.Assembly.EncTerminalDisjointness

/-!
# Capacity at a separable cusp saddle

Corollary (sh:cor:split). -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace GKEK.Internal.Examples.Cusp

/-- Corollary (sh:cor:split): for a zero mixed remainder, the force witnesses and saddle-height
identification allow the capacity theorem to produce the adjoint source pair, its capacity limits,
and both branch limits. -/
theorem cuspSplit {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb)
    (geo : GKEK.Internal.Cusp.CuspGeometrySeparation hd U qa qb)
    (hsharp : GKEK.Internal.Cusp.CuspSharpProfile geo.unstable)
    (lam γ : ℝ) (hlevel : GKEK.IsLevel U qa qb lam) (hγ : 0 < γ)
    (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (hRzero : ∀ s ∈ Ioo (-geo.radius) geo.radius, ∀ y ∈ geo.transverseDomain,
      GKEK.Internal.Cusp.cuspMixedRemainder geo.chart U geo.height geo.unstable
        geo.transverse s y = 0) :
    ∃ ηA ηB : ℝ → Measure (GKEK.Phase d),
      (∀ ε > 0, GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
        (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) (ηA ε) (ηB ε)) ∧
      (∀ ε > 0, GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) < ⊤) ∧
      Filter.Tendsto
        (fun ε => GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) /
          ENNReal.ofReal
            (GKEK.Internal.Cusp.cuspCapacityScale geo.height geo.saddleRadius ε geo.transverse))
        (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      Filter.Tendsto
        (fun ε => GKEK.capCusp hd U A B ε /
          ENNReal.ofReal
            (GKEK.Internal.Cusp.cuspCapacityScale geo.height geo.saddleRadius ε geo.transverse))
        (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      (∀ P T, 0 < P → 0 ≤ T →
        Filter.Tendsto
          (fun ε => GKEK.Internal.Cusp.cuspPositiveBranchSup geo.chart
            (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B)
            {y | geo.transverse y < geo.saddleRadius}
            (GKEK.Internal.Cusp.cuspPlaneData geo.chart U geo.height geo.unstable
              geo.transverse).energy ε P T)
          (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        Filter.Tendsto
          (fun ε => GKEK.Internal.Cusp.cuspNegativeBranchSup geo.chart
            (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B)
            {y | geo.transverse y < geo.saddleRadius}
            (GKEK.Internal.Cusp.cuspPlaneData geo.chart U geo.height geo.unstable
              geo.transverse).energy ε P T)
          (𝓝[>] (0 : ℝ)) (𝓝 0)) := by
  obtain ⟨force, -⟩ :=
    GKEK.Internal.Examples.Cusp.cuspSplitForceWitnesses hd U qa qb geo hsharp hRzero 1 one_pos
  have hterm := GKEK.Internal.Assembly.terminalDisjointness U qa qb hU lam hlevel B hB
  have hAB : Disjoint A B := (hterm.2.2.2 A hA).2.1
  have hsub := GKEK.Internal.Cusp.cuspSublevelSides hd U qa qb geo hU
  have haxis := GKEK.Internal.Cusp.cuspAxisConnection hd U qa qb geo hU
  rcases haxis.2.2.2 with ⟨curve, hcurve0, hcurve1, hcurve⟩
  have hcurveSup :
      (⨆ t : ↑(Set.Icc (0 : ℝ) 1), GKEK.ham U (curve t)) ≤ geo.height :=
    ciSup_le fun t => hcurve t
  let path : Subtype (fun (σ : C(↑(Set.Icc (0 : ℝ) 1), GKEK.Phase d)) =>
      σ 0 = GKEK.Phase.mk qa 0 ∧ σ 1 = GKEK.Phase.mk qb 0) :=
    ⟨curve, ⟨hcurve0, hcurve1⟩⟩
  have hham : Continuous (GKEK.ham U) := by
    have hUcont : Continuous U := LocallyLipschitz.continuous hU.lip
    change Continuous (fun x : GKEK.Phase d =>
      U ((WithLp.ofLp x).1) + ‖(WithLp.ofLp x).2‖ ^ 2 / 2)
    fun_prop
  have hpathLower : ∀ curve : C(↑(Set.Icc (0 : ℝ) 1), GKEK.Phase d),
      curve 0 = GKEK.Phase.mk qa 0 → curve 1 = GKEK.Phase.mk qb 0 →
      max (GKEK.ham U (GKEK.Phase.mk qa 0)) (GKEK.ham U (GKEK.Phase.mk qb 0)) ≤
        ⨆ t : ↑(Set.Icc (0 : ℝ) 1), GKEK.ham U (curve t) := by
    intro curve hcurve0' hcurve1'
    have hcurveCont : Continuous fun t : ↑(Set.Icc (0 : ℝ) 1) => GKEK.ham U (curve t) :=
      hham.comp curve.continuous
    have hcurveBdd : BddAbove (Set.range fun t : ↑(Set.Icc (0 : ℝ) 1) =>
        GKEK.ham U (curve t)) := (isCompact_range hcurveCont).bddAbove
    apply max_le
    · calc
        GKEK.ham U (GKEK.Phase.mk qa 0) = GKEK.ham U (curve 0) := by rw [hcurve0']
        _ ≤ ⨆ t : ↑(Set.Icc (0 : ℝ) 1), GKEK.ham U (curve t) := le_ciSup hcurveBdd 0
    · calc
        GKEK.ham U (GKEK.Phase.mk qb 0) = GKEK.ham U (curve 1) := by rw [hcurve1']
        _ ≤ ⨆ t : ↑(Set.Icc (0 : ℝ) 1), GKEK.ham U (curve t) := le_ciSup hcurveBdd 1
  have hcommBdd : BddBelow (Set.range fun (path : Subtype
      (fun (curve : C(↑(Set.Icc (0 : ℝ) 1), GKEK.Phase d)) =>
        curve 0 = GKEK.Phase.mk qa 0 ∧ curve 1 = GKEK.Phase.mk qb 0)) =>
      ⨆ t : ↑(Set.Icc (0 : ℝ) 1), GKEK.ham U (path.1 t)) := by
    refine ⟨max (GKEK.ham U (GKEK.Phase.mk qa 0))
      (GKEK.ham U (GKEK.Phase.mk qb 0)), ?_⟩
    rintro y ⟨path', rfl⟩
    exact hpathLower path'.1 path'.2.1 path'.2.2
  have hcomm : GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0) ≤
      geo.height := by
    unfold GKEK.Raw.commHeight
    change sInf (Set.range fun (path : Subtype
        (fun (curve : C(↑(Set.Icc (0 : ℝ) 1), GKEK.Phase d)) =>
          curve 0 = GKEK.Phase.mk qa 0 ∧ curve 1 = GKEK.Phase.mk qb 0)) =>
        ⨆ t : ↑(Set.Icc (0 : ℝ) 1), GKEK.ham U (path.1 t)) ≤ geo.height
    exact (csInf_le hcommBdd ⟨path, rfl⟩).trans hcurveSup
  have hheight :
      GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0) = geo.height :=
    le_antisymm hcomm hsub.1
  have hlam : lam < geo.height := by
    rw [← hheight]
    exact hlevel.2
  obtain ⟨μA, μB, ηA, ηB, hpack, hfinite, hmass, hcap, hbranches⟩ :=
    GKEK.Internal.Cusp.cuspCapacityAndBranches hd U qa qb geo hsharp hU lam γ hlam hlevel hγ
      A B hA hB hAB force
  have hadjoint : ∀ ε > 0,
      GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
        (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) (ηA ε) (ηB ε) := by
    intro ε hε
    obtain ⟨-, -, -, -, -, -, -, -, -, hadj, -⟩ := hpack ε hε
    exact hadj
  exact ⟨ηA, ηB, hadjoint, hfinite, hmass, hcap, hbranches⟩

end GKEK.Internal.Examples.Cusp

end
