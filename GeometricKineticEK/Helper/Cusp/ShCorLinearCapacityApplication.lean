/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.ShCorLinearGeneralForceWitnesses
public import GeometricKineticEK.Helper.Cusp.ShRemSaddleHeight
public import GeometricKineticEK.Helper.Cusp.ShThmCapacity

/-! # Capacity application under the linear conditions (proof of Corollary (sh:cor:linear))

.

The common linear derivative bounds and the two profile conditions give the general-force data
(`cuspLinearGeneralForceWitnesses`). The saddle-height identity (`cuspSaddleHeight`) turns the
level guard `IsLevel U qa qb lam` (`lam < commHeight`) into `lam < geo.height`, which is the strict
level guard of `cuspCapacityAndBranches`. That theorem then produces the source measures, the
capacity limits and the two branch limits for the force data just built.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

open scoped ENNReal

namespace GKEK.Internal.Cusp

-- The existential `force` is not mentioned in the conclusion (it is part of the manuscript
-- statement).
set_option linter.unusedVariables false in
/-- The capacity application step in the proof of Corollary (sh:cor:linear): under the common linear
bounds and the two profile conditions for each sign, the general-force data exist and the capacity
asymptotics and both branch limits of Theorem (sh:thm:capacity) hold for the exact Wells selector.
-/
theorem cuspLinearCapacityApplication {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (hsharp : CuspSharpProfile geo.unstable) (hstand : GKEK.Standing U qa qb)
    (lam γ : ℝ) (hlevel : GKEK.IsLevel U qa qb lam) (hγ : 0 < γ)
    (A B : Set (Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B) (hAB : Disjoint A B)
    (a₁ C : ℝ) (ha₁ : 0 < a₁) (ha₁geo : a₁ < geo.radius) (hC : 0 ≤ C)
    (hlinear : ∀ σ, σ ∈ ({-1, 1} : Set ℝ) →
      ∀ᵐ z ∂(volume.restrict (Ioo 0 a₁ ×ˢ geo.transverseDomain)),
        |deriv (fun t => cuspMixedRemainder geo.chart U geo.height geo.unstable
          geo.transverse (σ * t) z.2) z.1| ≤ C * (z.1 + Real.sqrt (geo.transverse z.2)) ∧
        ‖gradient (fun y => cuspMixedRemainder geo.chart U geo.height geo.unstable
          geo.transverse (σ * z.1) y) z.2‖ ≤ C * z.1)
    (hprofile : ∀ σ, σ ∈ ({-1, 1} : Set ℝ) →
      (∫⁻ t in Ioc 0 a₁,
        (ENNReal.ofReal (Real.sqrt (geo.unstable (σ * t))))⁻¹ ∂volume) < (⊤ : ENNReal) ∧
      Filter.Tendsto (fun δ => geo.unstable (σ * δ) /
        cuspProfileAction (fun t => geo.unstable (σ * t)) δ *
          ∫ t in Ioc 0 δ, t / geo.unstable (σ * t) ∂volume)
        (nhdsWithin 0 (Ioo 0 a₁)) (nhds 0)) :
    ∃ force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y),
    ∃ μA μB ηA ηB : ℝ → Measure (Phase d),
      (∀ ε, 0 < ε →
        IsFiniteMeasure (μA ε) ∧ IsFiniteMeasure (μB ε) ∧
        IsFiniteMeasure (ηA ε) ∧ IsFiniteMeasure (ηB ε) ∧
        μA ε ((frontier A)ᶜ) = 0 ∧ μB ε ((frontier B)ᶜ) = 0 ∧
        ηA ε ((frontier A)ᶜ) = 0 ∧ ηB ε ((frontier B)ᶜ) = 0 ∧
        (∀ φ, GKEK.IsPhaseTest φ →
          GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε
            (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) φ =
              (∫ x, φ x ∂(μA ε)) - ∫ x, φ x ∂(μB ε)) ∧
        GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
          (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) (ηA ε) (ηB ε) ∧
        GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) = μA ε (frontier A)) ∧
      (∀ ε, 0 < ε → GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) < ⊤) ∧
      Filter.Tendsto
        (fun ε => GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) /
          ENNReal.ofReal (cuspCapacityScale geo.height geo.saddleRadius ε geo.transverse))
        (nhdsWithin 0 (Ioi 0)) (nhds 1) ∧
      Filter.Tendsto
        (fun ε => GKEK.capCusp hd U A B ε /
          ENNReal.ofReal (cuspCapacityScale geo.height geo.saddleRadius ε geo.transverse))
        (nhdsWithin 0 (Ioi 0)) (nhds 1) ∧
      (∀ P T, 0 < P → 0 ≤ T →
        Filter.Tendsto (fun ε => cuspPositiveBranchSup geo.chart
          (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B)
          {y | geo.transverse y < geo.saddleRadius}
          (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy ε P T)
          (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
        Filter.Tendsto (fun ε => cuspNegativeBranchSup geo.chart
          (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B)
          {y | geo.transverse y < geo.saddleRadius}
          (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy ε P T)
          (nhdsWithin 0 (Ioi 0)) (nhds 0)) := by
  obtain ⟨force, -⟩ := cuspLinearGeneralForceWitnesses hd U hstand.lip qa qb geo hsharp a₁ C ha₁
    ha₁geo hC hlinear hprofile
  have hlam : lam < geo.height := (cuspSaddleHeight hd U qa qb geo hstand).1 ▸ hlevel.2
  exact ⟨force, cuspCapacityAndBranches hd U qa qb geo hsharp hstand lam γ hlam hlevel hγ A B hA
    hB hAB force⟩

end GKEK.Internal.Cusp

end
