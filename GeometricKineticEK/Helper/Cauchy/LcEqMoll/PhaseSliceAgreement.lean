/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra
public import GeometricKineticEK.Helper.Cauchy.LcEqSliceBound

/-!
# Pointwise equality of mollified phase slices
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology

namespace GKEK.Internal.Cauchy

/-- A step in the proof of the mollified equation through the initial time: an almost-everywhere
spacetime identity between continuous phase slices holds pointwise on almost every time slice. -/
theorem lionsAe_eq_phaseMollify_slices {d : ℕ} (I : Set ℝ) (hI : IsOpen I)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (w v : ℝ × Phase d → ℝ)
    (hw : LocallyIntegrableOn w (I ×ˢ Set.univ) (volume.prod volume))
    (hSmooth : ∀ t, Continuous (fun x : Phase d => v (t,x)))
    (hEq : ∀ᵐ z ∂(volume.restrict (I ×ˢ Set.univ)),
      v z = spacetimePhaseMollify φ δ w z.1 z.2) :
    ∀ᵐ t ∂(volume.restrict I), ∀ x,
      v (t,x) = spacetimePhaseMollify φ δ w t x := by
  classical
  have hEqProd : ∀ᵐ z ∂((volume.restrict I).prod (volume : Measure (Phase d))),
      v z = spacetimePhaseMollify φ δ w z.1 z.2 := by
    have hbase : (volume.restrict I).prod (volume : Measure (Phase d)) =
        (volume : Measure (ℝ × Phase d)).restrict (I ×ˢ Set.univ) := by
      rw [Measure.restrict_prod_eq_prod_univ]
      rw [← Measure.volume_eq_prod ℝ (Phase d)]
    rw [hbase]
    exact hEq
  have hEqSlices : ∀ᵐ t ∂(volume.restrict I), ∀ᵐ x ∂(volume : Measure (Phase d)),
      v (t,x) = spacetimePhaseMollify φ δ w t x :=
    Measure.ae_ae_of_ae_prod hEqProd
  have hLocSlices := aeLocallyIntegrableOnTimeSlice I Set.univ hI isOpen_univ w hw
  filter_upwards [hEqSlices, hLocSlices] with t htEq htLoc
  have hMollCont : Continuous (fun x : Phase d =>
      spacetimePhaseMollify φ δ w t x) := by
    change Continuous (phaseMollify φ δ (fun y => w (t,y)))
    exact (lionsSliceMollifySmooth φ hφ δ (fun y => w (t,y))
      (locallyIntegrableOn_univ.mp htLoc)).continuous
  have hEqFun : (fun x : Phase d => v (t,x)) =ᵐ[volume]
      (fun x => spacetimePhaseMollify φ δ w t x) := htEq
  have hEqFun' := (hSmooth t).ae_eq_iff_eq volume hMollCont |>.1 hEqFun
  intro x
  exact congrFun hEqFun' x

end GKEK.Internal.Cauchy
