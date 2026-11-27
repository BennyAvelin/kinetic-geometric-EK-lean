/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Topology.Algebra.Module.Multilinear.Topology
public import GeometricKineticEK.Helper.Cauchy.LcEqMollTimeRepresentative.SliceJetMeasurability
public import GeometricKineticEK.Helper.Cauchy.LcEqMoll.MemLpFromMajorant
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseFDeriv

/-!
# Local `L²` control of the momentum gradient
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace GKEK.Internal.Cauchy

set_option linter.style.haveILetI false in
/-- A step in the proof of the localized identity for smooth phase slices: the momentum gradient of
a function with continuous time slices and a square-integrable compact-set majorant is
square-integrable on the closed slab. -/
theorem lionsLocalDeltaGradientL2 {d : ℕ} (T : ℝ) (hT : 0 < T)
    (K : Set (Phase d)) (hK : IsCompact K) (v : ℝ × Phase d → ℝ)
    (hv : ∀ t ∈ Icc 0 T, ContDiff ℝ 1 (fun x => v (t, x)))
    (htime : ∀ x, ContinuousOn (fun t => v (t, x)) (Icc 0 T))
    (N : ℝ → ℝ) (hN : MemLp N 2 (volume.restrict (Icc 0 T)))
    (hbound : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ∀ x ∈ K, ‖GKEK.gradP v (t, x)‖ ≤ N t) :
    MemLp (GKEK.gradP v) 2
      ((volume.restrict (Icc 0 T)).prod (volume.restrict K)) := by
  letI instCauchyLocalDeltaTimeClamp : Fact (0 ≤ T) := ⟨hT.le⟩
  let clamp : ℝ → Icc (0 : ℝ) T := Set.projIcc 0 T hT.le
  let w : ℝ × Phase d → ℝ := fun z => v (clamp z.1, z.2)
  have hwmeas : Measurable w := by
    have hxcont : ∀ t, Continuous (fun x : Phase d => w (t, x)) := by
      intro t
      exact (hv (clamp t) (clamp t).property).continuous
    have htmeas : ∀ x, Measurable (fun t : ℝ => w (t, x)) := by
      intro x
      have hf : Continuous (fun s : Icc (0 : ℝ) T => v (s.1, x)) :=
        continuousOn_iff_continuous_domRestrict.mp (htime x)
      have hc : Continuous (fun t : ℝ => v ((clamp t).1, x)) := by
        convert hf.comp continuous_projIcc using 1 <;> rfl
      exact hc.measurable
    have hswap : Measurable
        (Function.uncurry (fun x : Phase d => fun t : ℝ => w (t, x))) :=
      measurable_uncurry_of_continuous_of_measurable hxcont htmeas
    exact hswap.comp measurable_swap
  have hwsmooth : ∀ t, ContDiff ℝ 1 (fun x : Phase d => w (t, x)) := by
    intro t
    exact hv (clamp t) (clamp t).property
  have hjet :=
    lionsStronglyMeasurable_phaseSliceIteratedFDeriv w hwmeas 1 hwsmooth
  let gradOfJet : (Phase d [×1]→L[ℝ] ℝ) →L[ℝ] Pos d :=
    ∑ i : Fin d,
      (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i 1)).comp
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Phase d) ℝ
          ![Phase.mk 0 (EuclideanSpace.single i 1)])
  have hgradOfJet : Continuous gradOfJet := gradOfJet.continuous
  have hgradStrong : StronglyMeasurable (GKEK.gradP w) := by
    have hcomp := hgradOfJet.comp_stronglyMeasurable hjet
    have heq : (fun z : ℝ × Phase d => gradOfJet
        (iteratedFDeriv ℝ 1 (fun x : Phase d => w (z.1, x)) z.2)) = GKEK.gradP w := by
      funext z
      ext i
      let g : Phase d → ℝ := fun x => w (z.1, x)
      have hg : ContDiff ℝ 1 g := hwsmooth z.1
      have hphase :=
        phase_fderiv_eq_inner_gradQ_add_inner_gradP g hg z.2 0
          (EuclideanSpace.single i 1)
      have hphase' :
          fderiv ℝ g z.2 (Phase.mk 0 (EuclideanSpace.single i 1)) =
            inner ℝ (EuclideanSpace.single i 1) (GKEK.gradP w z) := by
        simpa [GKEK.gradP, g] using hphase
      have hcoord :
          fderiv ℝ g z.2 (Phase.mk 0 (EuclideanSpace.single i 1)) =
            GKEK.gradP w z i := by
        rw [hphase']
        rw [EuclideanSpace.inner_single_left]
        simp
      rw [show (gradOfJet (iteratedFDeriv ℝ 1 g z.2)) i =
          iteratedFDeriv ℝ 1 g z.2 ![Phase.mk 0 (EuclideanSpace.single i 1)] by
        simp [gradOfJet, Pi.single_apply]]
      simpa [iteratedFDeriv_one_apply] using hcoord
    rw [← heq]
    exact hcomp
  have hgradAEM : AEStronglyMeasurable (GKEK.gradP w)
      ((volume.restrict (Icc 0 T)).prod volume) := by
    have hgradAEMVol : AEStronglyMeasurable (GKEK.gradP w)
        (volume : Measure (ℝ × Phase d)) := hgradStrong.aestronglyMeasurable
    rw [Measure.volume_eq_prod] at hgradAEMVol
    exact hgradAEMVol.mono_measure
      (Measure.prod_mono (Measure.restrict_le_self) le_rfl)
  have hboundW : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ∀ x ∈ K, ‖GKEK.gradP w (t, x)‖ ≤ N t := by
    filter_upwards [hbound, ae_restrict_mem measurableSet_Icc] with t hb ht x hx
    have hclamp : clamp t = ⟨t, ht⟩ := Set.projIcc_of_mem hT.le ht
    have heq : GKEK.gradP w (t, x) = GKEK.gradP v (t, x) := by
      change gradient (fun p => v ((clamp t).1, Phase.mk x.q p)) x.p =
        gradient (fun p => v (t, Phase.mk x.q p)) x.p
      rw [hclamp]
    rw [heq]
    exact hb x hx
  have hmem := lionsMemLp_of_compact_timeMajorant (Icc 0 T) K hK N hN
    (GKEK.gradP w) hgradAEM hboundW
  have hgradEq : ∀ z : ℝ × Phase d, z.1 ∈ Icc 0 T →
      GKEK.gradP w z = GKEK.gradP v z := by
    intro z hz
    have hclamp : clamp z.1 = ⟨z.1, hz⟩ := Set.projIcc_of_mem hT.le hz
    change gradient (fun p => v ((clamp z.1).1, Phase.mk z.2.q p)) z.2.p =
      gradient (fun p => v (z.1, Phase.mk z.2.q p)) z.2.p
    rw [hclamp]
  have hmeasEq : (volume.restrict (Icc 0 T ×ˢ K) : Measure (ℝ × Phase d)) =
      (volume.restrict (Icc 0 T)).prod (volume.restrict K) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have heq : GKEK.gradP w =ᵐ[volume.restrict (Icc 0 T ×ˢ K)] GKEK.gradP v := by
    filter_upwards [ae_restrict_mem
      (MeasurableSet.prod measurableSet_Icc hK.measurableSet)] with z hz
    exact hgradEq z hz.1
  rw [← hmeasEq]
  exact (memLp_congr_ae heq).1 hmem

end GKEK.Internal.Cauchy

end
