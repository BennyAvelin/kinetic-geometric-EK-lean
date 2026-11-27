/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport

/-!
# Compact neighborhoods for phase mollification
-/

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped ContDiff Convolution Pointwise

namespace GKEK.Internal.Cauchy

/-- Phase mollification preserves smooth compact support and has a common compact neighborhood
inside the open domain (the spatial algebra step in the proof of Lemma (ca:lem:commutator)). -/
theorem phaseMollificationNeighborhood {d : ℕ} (D : Set (Phase d)) (hD : IsOpen D)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (a : Phase d → ℝ) (ha : GKEK.IsPhaseTest a)
    (haD : tsupport a ⊆ phaseδInterior D δ.1) :
    GKEK.IsPhaseTest (phaseMollify φ δ a) ∧
      ∃ (r : ℝ) (K : Set (Phase d)), 0 < r ∧ IsCompact K ∧ K ⊆ D ∧
        tsupport a ⊆ K ∧ tsupport (phaseMollify φ δ a) ⊆ K ∧
        Metric.thickening r (tsupport a + Metric.closedBall (0 : Phase d) δ.1) ⊆ K := by
  classical
  have hkernel := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hkernelCompact : HasCompactSupport (phaseMollifier φ δ) := by
    change IsCompact (tsupport (phaseMollifier φ δ))
    exact (isCompact_closedBall (0 : Phase d) δ.1).of_isClosed_subset
      (isClosed_tsupport _) hkernel.2.1
  let S : Set (Phase d) := tsupport a + Metric.closedBall (0 : Phase d) δ.1
  have hSCompact : IsCompact S := ha.2.isCompact.add (isCompact_closedBall 0 δ.1)
  have hSSubset : S ⊆ D := by
    rintro y ⟨x, hx, z, hz, rfl⟩
    have hdist : dist (x + z) x ≤ δ.1 := by
      rw [dist_eq_norm]
      simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
    exact haD hx hdist
  obtain ⟨r, hr, hrS⟩ := hSCompact.exists_cthickening_subset_open hD hSSubset
  let K : Set (Phase d) := Metric.cthickening r S
  have hKCompact : IsCompact K := by
    exact hSCompact.cthickening
  have hKSubset : K ⊆ D := hrS
  have hASubset : tsupport a ⊆ S := by
    intro x hx
    change x ∈ tsupport a + Metric.closedBall (0 : Phase d) δ.1
    refine ⟨x, hx, 0, ?_, by simp⟩
    exact Metric.mem_closedBall.mpr (by simpa using δ.2.le)
  have hASubsetK : tsupport a ⊆ K :=
    hASubset.trans (Metric.self_subset_cthickening (δ := r) S)
  have hMollifyEq : phaseMollify φ δ a =
      a ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] phaseMollifier φ δ := by
    funext x
    rfl
  have haLocallyIntegrable : LocallyIntegrable a volume :=
    ha.1.continuous.locallyIntegrable
  have hMollifySmooth : ContDiff ℝ ∞ (phaseMollify φ δ a) := by
    rw [hMollifyEq]
    exact hkernelCompact.contDiff_convolution_right
      (ContinuousLinearMap.mul ℝ ℝ) haLocallyIntegrable hkernel.1.1
  have hMollifySupport : Function.support (phaseMollify φ δ a) ⊆ S := by
    rw [hMollifyEq]
    exact (support_convolution_subset (ContinuousLinearMap.mul ℝ ℝ)).trans
      (add_subset_add (subset_tsupport a)
        ((subset_tsupport (phaseMollifier φ δ)).trans hkernel.2.1))
  have hMollifyTsupport : tsupport (phaseMollify φ δ a) ⊆ S := by
    change closure (Function.support (phaseMollify φ δ a)) ⊆ S
    exact closure_minimal hMollifySupport hSCompact.isClosed
  have hMollifyTsupportK : tsupport (phaseMollify φ δ a) ⊆ K :=
    hMollifyTsupport.trans (Metric.self_subset_cthickening (δ := r) S)
  refine ⟨⟨hMollifySmooth, ?_⟩, r, K, hr, hKCompact, hKSubset, hASubsetK,
    hMollifyTsupportK, ?_⟩
  · change IsCompact (tsupport (phaseMollify φ δ a))
    exact hKCompact.of_isClosed_subset (isClosed_tsupport _) hMollifyTsupportK
  · exact Metric.thickening_subset_cthickening r S

end GKEK.Internal.Cauchy

end
