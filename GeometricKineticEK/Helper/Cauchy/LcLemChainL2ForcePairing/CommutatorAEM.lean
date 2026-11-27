/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Measure.Haar.Prod

/-!
# A.e. measurability of the Lions force commutator
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace GKEK.Internal.Cauchy

private theorem lionsForcePairingCommutatorPhaseVolumeIsAddHaar {d : ℕ} :
    MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure (Phase d)) := by
  have hmp : MeasurePreserving (WithLp.toLp 2) (volume.prod volume)
      (volume : Measure (WithLp 2 (Pos d × Pos d))) := by
    change MeasurePreserving (WithLp.toLp 2)
      (volume : Measure (Pos d × Pos d)) volume
    simpa only [← Measure.volume_eq_prod] using
      (WithLp.volume_preserving_toLp (Pos d) (Pos d))
  rw [← hmp.map_eq]
  exact ContinuousLinearEquiv.isAddHaarMeasure_map
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm)
    (volume.prod volume)

set_option linter.style.haveILetI false in
/-- The L² force pairing step in the proof of the initial-value chain rule for the L² weak class,
sourced: local integrability on the slab implies a.e. strong measurability of the force commutator
on every restricted spatial set. -/
theorem lionsForcePairingCommutatorAEM {d : ℕ} (U : Pos d → ℝ)
    (_hLip : LocallyLipschitz U) (T : ℝ) (u : ℝ × Phase d → ℝ)
    (hu : LocallyIntegrableOn u (Ioo 0 T ×ˢ (Set.univ : Set (Phase d)))
      (volume.prod volume)) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {r : ℝ // 0 < r}) (K : Set (Phase d)) :
    AEStronglyMeasurable
      (fun z : ℝ × Phase d => forceCommutator U φ δ u z.1 z.2)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) := by
  letI instCauchyL2ForcePairingCommutatorAEMPhaseHaar :
      MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure (Phase d)) :=
    lionsForcePairingCommutatorPhaseVolumeIsAddHaar
  letI instCauchyL2ForcePairingCommutatorAEMPhaseNegInvariant :
      Measure.IsNegInvariant (volume : Measure (Phase d)) := by
    refine ⟨?_⟩
    change Measure.map Neg.neg (volume : Measure (Phase d)) = volume
    have hmap := Measure.map_addHaar_smul (volume : Measure (Phase d))
      (r := -1) (by norm_num)
    have hfun : (fun x : Phase d => (-1 : ℝ) • x) = Neg.neg := by
      funext x
      simp
    rw [← hfun, hmap]
    simp
  let D : Set (ℝ × Phase d) := Ioo 0 T ×ˢ (Set.univ : Set (Phase d))
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  let μK : Measure (Phase d) := volume.restrict K
  let μ : Measure (ℝ × Phase d) := μt.prod μK
  have hmeasure : μt.prod (volume : Measure (Phase d)) =
      (volume : Measure (ℝ × Phase d)).restrict D := by
    dsimp [μt, D]
    rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod ℝ (Phase d)]
  have huAEM : AEStronglyMeasurable u
      (μt.prod (volume : Measure (Phase d))) := by
    rw [hmeasure]
    exact hu.aestronglyMeasurable
  have hgradMeas : Measurable (fun z : ℝ × Phase d => gradient U z.2.q) := by
    have hq : Measurable (fun z : ℝ × Phase d => z.2.q) := by
      change Measurable (fun z : ℝ × WithLp 2 (Pos d × Pos d) => (WithLp.ofLp z.2).1)
      fun_prop
    have hgrad : Measurable (fun q : Pos d => gradient U q) := by
      change Measurable
        (fun q => (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ U q))
      exact ((InnerProductSpace.toDual ℝ (Pos d)).symm.continuous.measurable).comp
        (measurable_fderiv ℝ U)
    exact hgrad.comp hq
  let g : ℝ × Phase d → Pos d := fun z => u z • gradient U z.2.q
  have hgAEM : AEStronglyMeasurable g
      (μt.prod (volume : Measure (Phase d))) := by
    change AEStronglyMeasurable (fun z => u z • gradient U z.2.q) _
    exact huAEM.smul hgradMeas.aestronglyMeasurable
  have hsub : QuasiMeasurePreserving
      (fun xy : Phase d × Phase d => xy.1 - xy.2)
      (μK.prod (volume : Measure (Phase d))) (volume : Measure (Phase d)) := by
    apply (quasiMeasurePreserving_sub_of_right_invariant
      (μ := (volume : Measure (Phase d))) (ν := (volume : Measure (Phase d)))).mono_left
    have hle : μK.prod (volume : Measure (Phase d)) ≤
        (volume : Measure (Phase d)).prod volume :=
      Measure.prod_mono Measure.restrict_le_self le_rfl
    exact Measure.absolutelyContinuous_of_le hle
  have hmap : QuasiMeasurePreserving
      (Prod.map (id : ℝ → ℝ) (fun xy : Phase d × Phase d => xy.1 - xy.2))
      (μt.prod (μK.prod (volume : Measure (Phase d))))
      (μt.prod (volume : Measure (Phase d))) :=
    (QuasiMeasurePreserving.id μt).prodMap hsub
  have hassoc : QuasiMeasurePreserving
      (MeasurableEquiv.prodAssoc : ((ℝ × Phase d) × Phase d) ≃ᵐ
        ℝ × (Phase d × Phase d))
      ((μt.prod μK).prod (volume : Measure (Phase d)))
      (μt.prod (μK.prod (volume : Measure (Phase d)))) :=
    (measurePreserving_prodAssoc μt μK (volume : Measure (Phase d))).quasiMeasurePreserving
  have hpull : QuasiMeasurePreserving
      (fun z : (ℝ × Phase d) × Phase d => (z.1.1, z.1.2 - z.2))
      ((μt.prod μK).prod (volume : Measure (Phase d)))
      (μt.prod (volume : Measure (Phase d))) := by
    have hcomp := hmap.comp hassoc
    change QuasiMeasurePreserving
      ((Prod.map (id : ℝ → ℝ) (fun xy : Phase d × Phase d => xy.1 - xy.2)) ∘
        MeasurableEquiv.prodAssoc)
      ((μt.prod μK).prod (volume : Measure (Phase d)))
      (μt.prod (volume : Measure (Phase d)))
    exact hcomp
  let k : Phase d → ℝ := phaseMollifier φ δ
  have hkcont : Continuous k := by
    have hkernel :=
      GKEK.Internal.Cauchy.phaseMollifier_isPhaseTest_and_support φ hφ δ
    exact hkernel.1.1.continuous
  have hkAEM : AEStronglyMeasurable
      (fun z : (ℝ × Phase d) × Phase d => k z.2)
      ((μt.prod μK).prod (volume : Measure (Phase d))) := by
    exact (hkcont.measurable.comp measurable_snd).aestronglyMeasurable
  have huPull : AEStronglyMeasurable
      (fun z : (ℝ × Phase d) × Phase d => u (z.1.1, z.1.2 - z.2))
      ((μt.prod μK).prod (volume : Measure (Phase d))) :=
    huAEM.comp_quasiMeasurePreserving hpull
  have huIntegrand : AEStronglyMeasurable
      (fun z : (ℝ × Phase d) × Phase d => k z.2 * u (z.1.1, z.1.2-z.2))
      ((μt.prod μK).prod (volume : Measure (Phase d))) := hkAEM.mul huPull
  have huMollified : AEStronglyMeasurable
      (fun z : ℝ × Phase d =>
        ∫ y, k y * u (z.1,z.2-y) ∂(volume : Measure (Phase d))) μ :=
    huIntegrand.integral_prod_right'
  have hconv (z : ℝ × Phase d) :
      spacetimePhaseMollify φ δ u z.1 z.2 =
        ∫ y, k y * u (z.1,z.2-y) ∂(volume : Measure (Phase d)) := by
    have hchange := integral_sub_left_eq_self
      (fun y : Phase d => k y * u (z.1,z.2-y))
      (volume : Measure (Phase d)) z.2
    calc
      spacetimePhaseMollify φ δ u z.1 z.2 =
          ∫ y, k (z.2-y) * u (z.1,y) ∂(volume : Measure (Phase d)) := by
        rw [spacetimePhaseMollify, phaseMollify]
        apply integral_congr_ae
        exact ae_of_all _ fun y => by simp [k, mul_comm]
      _ = _ := by
        simpa [sub_sub_cancel] using hchange
  have huMollifiedAEM : AEStronglyMeasurable
      (fun z : ℝ × Phase d => spacetimePhaseMollify φ δ u z.1 z.2) μ :=
    huMollified.congr (Filter.Eventually.of_forall fun z => (hconv z).symm)
  have hgPull : AEStronglyMeasurable
      (fun z : (ℝ × Phase d) × Phase d => g (z.1.1, z.1.2-z.2))
      ((μt.prod μK).prod (volume : Measure (Phase d))) :=
    hgAEM.comp_quasiMeasurePreserving hpull
  have hforceIntegrand : AEStronglyMeasurable
      (fun z : (ℝ × Phase d) × Phase d => k z.2 • g (z.1.1, z.1.2-z.2))
      ((μt.prod μK).prod (volume : Measure (Phase d))) := hkAEM.smul hgPull
  have hmollG : AEStronglyMeasurable
      (fun z : ℝ × Phase d =>
        ∫ y, k y • g (z.1,z.2-y) ∂(volume : Measure (Phase d))) μ :=
    hforceIntegrand.integral_prod_right'
  have huAEMK : AEStronglyMeasurable u μ := huAEM.mono_measure (by
    dsimp [μ]
    exact Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hμle : μ ≤ (volume : Measure (ℝ × Phase d)) := by
    dsimp [μ, μt, μK]
    exact Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have hgradMeasK : AEStronglyMeasurable
      (fun z : ℝ × Phase d => gradient U z.2.q) μ :=
    hgradMeas.aestronglyMeasurable.mono_measure hμle
  have hgAEMK : AEStronglyMeasurable g μ := hgAEM.mono_measure (by
    dsimp [μ]
    exact Measure.prod_mono le_rfl Measure.restrict_le_self)
  have huδAEM : AEStronglyMeasurable
      (fun z : ℝ × Phase d => spacetimePhaseMollify φ δ u z.1 z.2) μ := huMollifiedAEM
  have hdecomp (z : ℝ × Phase d) :
      forceCommutator U φ δ u z.1 z.2 =
        (spacetimePhaseMollify φ δ u z.1 z.2 - u z) • gradient U z.2.q + g z -
          (∫ y, k y • g (z.1,z.2-y) ∂(volume : Measure (Phase d))) := by
    have hforceConv :
        (∫ y, (u (z.1,y) * phaseMollifier φ δ (z.2-y)) • gradient U y.q
          ∂(volume : Measure (Phase d))) =
          ∫ y, k y • g (z.1,z.2-y) ∂(volume : Measure (Phase d)) := by
      have hchange := integral_sub_left_eq_self
        (fun y : Phase d => k y • g (z.1,z.2-y))
        (volume : Measure (Phase d)) z.2
      calc
        _ = ∫ y, phaseMollifier φ δ (z.2-y) • g (z.1,y)
            ∂(volume : Measure (Phase d)) := by
          apply integral_congr_ae
          exact ae_of_all _ fun y => by simp [g, smul_smul, mul_comm]
        _ = _ := by simpa [k, sub_sub_cancel] using hchange
    rw [forceCommutator, hconv z, hforceConv]
    simp [g, sub_smul, smul_smul]
  have hdecompAEM : AEStronglyMeasurable
      (fun z : ℝ × Phase d =>
        (spacetimePhaseMollify φ δ u z.1 z.2 - u z) • gradient U z.2.q + g z -
          (∫ y, k y • g (z.1,z.2-y) ∂(volume : Measure (Phase d)))) μ := by
    exact (((huδAEM.sub huAEMK).smul hgradMeasK).add hgAEMK).sub hmollG
  exact hdecompAEM.congr (Filter.Eventually.of_forall fun z => (hdecomp z).symm)

end GKEK.Internal.Cauchy

end
