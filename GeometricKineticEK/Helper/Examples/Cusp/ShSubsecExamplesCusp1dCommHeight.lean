/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.cusp1dU
public import GeometricKineticEK.Helper.Assembly.EncCommunicationHeight
public import GeometricKineticEK.Helper.Cusp.ShRemSaddleHeightAxisConnection
public import GeometricKineticEK.Helper.Cusp.ShRemSaddleHeightSublevelSides
public import GeometricKineticEK.Helper.Examples.Cusp.ShSubsecExamplesCusp1dCuspGeometry
public import GeometricKineticEK.Helper.Examples.Cusp.ShSubsecExamplesCusp1dCuspSeparation
public import GeometricKineticEK.Helper.Examples.Cusp.ShSubsecExamplesCusp1dStanding

/-! # Communication height of the one-dimensional cusp example -/

@[expose] public section

open Set Topology
open scoped unitInterval

namespace GKEK.Internal.Examples.Cusp

/-- Section (sh:subsec:examples): the communication height between the two marked minima of the
one-dimensional cusp is one. -/
theorem cusp1dCommHeight :
    GKEK.Raw.commHeight GKEK.cusp1dU
      (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0)
      (GKEK.Phase.mk (EuclideanSpace.single 0 1) 0) = 1 := by
  have hd : Module.finrank ℝ (GKEK.Pos 1) = (1 - 1) + 1 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = (1 - 1) + 1
    simp only [finrank_euclideanSpace_fin]
  let xa : GKEK.Phase 1 := GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0
  let xb : GKEK.Phase 1 := GKEK.Phase.mk (EuclideanSpace.single 0 1) 0
  obtain ⟨geo, hgeo⟩ := cusp1dGeometry (hd := hd)
  obtain ⟨sep, hsep⟩ := cusp1dSeparation geo hgeo
  have hsepHeight : sep.height = 1 := hsep.2.1.trans hgeo.1
  have hstanding := cusp1dStanding
  have hsublevel :=
    GKEK.Internal.Cusp.cuspSublevelSides hd GKEK.cusp1dU
      (EuclideanSpace.single 0 (-1 : ℝ)) (EuclideanSpace.single 0 1) sep hstanding
  have haxis :=
    GKEK.Internal.Cusp.cuspAxisConnection hd GKEK.cusp1dU
      (EuclideanSpace.single 0 (-1 : ℝ)) (EuclideanSpace.single 0 1) sep hstanding
  rcases haxis.2.2.2 with ⟨pathWitness, hpath₀, hpath₁, hpathHeight⟩
  have hcontinuous : Continuous GKEK.cusp1dU :=
    LocallyLipschitz.continuous hstanding.lip
  have hpathMaximum :=
    GKEK.Internal.Assembly.communicationHeight_path_maximum
      GKEK.cusp1dU hcontinuous xa xb
  have hpathMax := hpathMaximum.1
  have hcommBdd :
      BddBelow (Set.range fun path :
        {path : C(unitInterval, GKEK.Phase 1) // path 0 = xa ∧ path 1 = xb} =>
          ⨆ t : unitInterval, GKEK.ham GKEK.cusp1dU (path.1 t)) := by
    refine ⟨max (GKEK.ham GKEK.cusp1dU xa)
      (GKEK.ham GKEK.cusp1dU xb), ?_⟩
    rintro y ⟨path, rfl⟩
    obtain ⟨tmax, hmax⟩ := hpathMax path
    have hpathBdd : BddAbove
        (Set.range fun t : unitInterval => GKEK.ham GKEK.cusp1dU (path.1 t)) := by
      refine ⟨GKEK.ham GKEK.cusp1dU (path.1 tmax), ?_⟩
      rintro z ⟨t, rfl⟩
      exact hmax t
    apply max_le
    · calc
        GKEK.ham GKEK.cusp1dU xa =
            GKEK.ham GKEK.cusp1dU (path.1 0) :=
          congrArg (GKEK.ham GKEK.cusp1dU) path.2.1.symm
        _ ≤ ⨆ t : unitInterval, GKEK.ham GKEK.cusp1dU (path.1 t) :=
          le_ciSup hpathBdd 0
    · calc
        GKEK.ham GKEK.cusp1dU xb =
            GKEK.ham GKEK.cusp1dU (path.1 1) :=
          congrArg (GKEK.ham GKEK.cusp1dU) path.2.2.symm
        _ ≤ ⨆ t : unitInterval, GKEK.ham GKEK.cusp1dU (path.1 t) :=
          le_ciSup hpathBdd 1
  have hupper :
      GKEK.Raw.commHeight GKEK.cusp1dU xa xb ≤ sep.height := by
    rw [GKEK.Raw.commHeight]
    change sInf (Set.range fun path :
      {path : C(unitInterval, GKEK.Phase 1) // path 0 = xa ∧ path 1 = xb} =>
        ⨆ t : unitInterval, GKEK.ham GKEK.cusp1dU (path.1 t)) ≤ sep.height
    calc
      sInf (Set.range fun path :
          {path : C(unitInterval, GKEK.Phase 1) // path 0 = xa ∧ path 1 = xb} =>
            ⨆ t : unitInterval, GKEK.ham GKEK.cusp1dU (path.1 t)) ≤
          ⨆ t : unitInterval, GKEK.ham GKEK.cusp1dU (pathWitness t) :=
        csInf_le hcommBdd ⟨⟨pathWitness, ⟨hpath₀, hpath₁⟩⟩, rfl⟩
      _ ≤ sep.height := ciSup_le hpathHeight
  have hlower : 1 ≤ GKEK.Raw.commHeight GKEK.cusp1dU xa xb := by
    rw [← hsepHeight]
    exact hsublevel.1
  change GKEK.Raw.commHeight GKEK.cusp1dU xa xb = 1
  apply le_antisymm
  · exact hupper.trans (le_of_eq hsepHeight)
  · exact hlower

end GKEK.Internal.Examples.Cusp

end
