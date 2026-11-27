/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution.CompactForceBound

/-!
# Component formula for the mollified force commutator
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff Pointwise

namespace GKEK.Internal.Cauchy

private theorem lionsForceDensityLocallyIntegrable {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U) (w : Phase d → ℝ)
    (hw : LocallyIntegrable w volume) :
    LocallyIntegrable (fun y : Phase d => w y • gradient U y.q) volume := by
  rw [← locallyIntegrableOn_univ]
  rw [locallyIntegrableOn_iff isOpen_univ.isLocallyClosed]
  intro K hKuniv hK
  let Q : Set (Pos d) := Phase.q '' K
  have hqCont : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (Prod.fst ∘ WithLp.ofLp)
    exact continuous_fst.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
  have hQcompact : IsCompact Q := by
    dsimp [Q]
    exact hK.image hqCont
  obtain ⟨Cgrad, hgrad⟩ := exists_norm_gradient_le_on_compact U Set.univ Q
    isOpen_univ hQcompact (Set.subset_univ _) (hLip.locallyLipschitzOn (s := Set.univ))
  let C : ℝ := Cgrad
  have hC : 0 ≤ C := by exact_mod_cast Cgrad.2
  have hW : Integrable w (volume.restrict K) := hw.integrableOn_isCompact hK
  have hgradMeas : Measurable (fun y : Phase d => gradient U y.q) := by
    change Measurable (fun y => (InnerProductSpace.toDual ℝ (Pos d)).symm
      (fderiv ℝ U (Phase.q y)))
    exact (InnerProductSpace.toDual ℝ (Pos d)).symm.continuous.measurable.comp
      ((measurable_fderiv ℝ U).comp hqCont.measurable)
  have hgradAEM : AEStronglyMeasurable (fun y : Phase d => gradient U y.q)
      (volume.restrict K) :=
    hgradMeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  let F : Phase d → Pos d := fun y => w y • gradient U y.q
  have hprodAEM : AEStronglyMeasurable F (volume.restrict K) :=
    hW.aestronglyMeasurable.smul hgradAEM
  have hmajorant : Integrable (fun y => C * ‖w y‖) (volume.restrict K) := by
    simpa [mul_comm] using hW.norm.const_mul C
  apply hmajorant.mono' hprodAEM
  filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
  have hqy : y.q ∈ Q := ⟨y, hy, rfl⟩
  have hgradBound : ‖gradient U y.q‖ ≤ C := by
    exact_mod_cast hgrad y.q hqy
  dsimp [F]
  calc
    ‖w y • gradient U y.q‖ = ‖w y‖ * ‖gradient U y.q‖ := norm_smul _ _
    _ ≤ ‖w y‖ * C := mul_le_mul_of_nonneg_left hgradBound (norm_nonneg _)
    _ = C * ‖w y‖ := by ring

/-- A step in the proof of the mollified equation through the initial time; the componentwise force
convolution identity used in the mollified equation. -/
theorem lionsForceCommutator_componentConvolution {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (w : Phase d → ℝ) (hw : LocallyIntegrable w volume) (i : Fin d) :
    let H := fun y : Phase d => w y * gradient U y.q i
    LocallyIntegrable H volume ∧
      ∀ x : Phase d,
        forceCommutator U φ δ (fun z => w z.2) 0 x i =
          phaseMollify φ δ w x * gradient U x.q i - phaseMollify φ δ H x := by
  dsimp only
  let H : Phase d → ℝ := fun y => w y * gradient U y.q i
  let evi : Pos d →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hforceLoc : LocallyIntegrable (fun y : Phase d => w y • gradient U y.q) volume :=
    lionsForceDensityLocallyIntegrable U hLip w hw
  have hHloc : LocallyIntegrable H volume := by
    have hcomp := evi.locallyIntegrableOn_comp
      (hforceLoc.locallyIntegrableOn Set.univ)
    change LocallyIntegrableOn
      (fun y : Phase d => evi (w y • gradient U y.q)) Set.univ volume at hcomp
    have heq : (fun y : Phase d => evi (w y • gradient U y.q)) = H := by
      funext y
      simp [evi, H, smul_eq_mul]
    rw [heq] at hcomp
    exact locallyIntegrableOn_univ.mp hcomp
  have hkernel : GKEK.IsPhaseTest (phaseMollifier φ δ) ∧
      tsupport (phaseMollifier φ δ) ⊆ Metric.closedBall 0 δ.1 ∧
      ∀ x, phaseMollifier φ δ (-x) = phaseMollifier φ δ x :=
    phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hintCoord (x : Phase d) :
      evi (∫ y, (w y * phaseMollifier φ δ (x-y)) • gradient U y.q ∂volume) =
        ∫ y, H y * phaseMollifier φ δ (x-y) ∂volume := by
    let kx : Phase d → ℝ := fun y => phaseMollifier φ δ (x-y)
    have hkCD : ContDiff ℝ ∞ (phaseMollifier φ δ) := hkernel.1.1
    have hkcont : Continuous kx := by
      exact hkCD.continuous.comp (by fun_prop : Continuous (fun y : Phase d => x-y))
    have hkcompact : HasCompactSupport kx := by
      apply (isCompact_closedBall x δ.1).of_isClosed_subset (isClosed_tsupport kx)
      intro y hy
      have hpre : tsupport (fun y : Phase d => phaseMollifier φ δ (x-y)) ⊆
          (fun y : Phase d => x-y) ⁻¹' tsupport (phaseMollifier φ δ) :=
        tsupport_comp_subset_preimage (phaseMollifier φ δ)
          (by fun_prop : Continuous (fun y : Phase d => x-y))
      have hpre' : tsupport kx ⊆
          (fun y : Phase d => x-y) ⁻¹' tsupport (phaseMollifier φ δ) := by
        simpa [kx] using hpre
      have hmem := hkernel.2.1 (hpre' hy)
      have hnorm : ‖x-y‖ ≤ δ.1 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hmem
      rw [Metric.mem_closedBall, dist_comm]
      simpa [dist_eq_norm] using hnorm
    have hvecInt : Integrable (fun y : Phase d =>
        kx y • (w y • gradient U y.q)) volume :=
      hforceLoc.integrable_smul_left_of_hasCompactSupport hkcont hkcompact
    have hintegrand : (fun y : Phase d =>
        (w y * phaseMollifier φ δ (x-y)) • gradient U y.q) =
        fun y => kx y • (w y • gradient U y.q) := by
      funext y
      simp [kx, smul_smul, mul_comm]
    rw [hintegrand]
    calc
      evi (∫ y, kx y • (w y • gradient U y.q) ∂volume) =
          ∫ y, evi (kx y • (w y • gradient U y.q)) ∂volume :=
        (ContinuousLinearMap.integral_comp_comm evi hvecInt).symm
      _ = ∫ y, H y * phaseMollifier φ δ (x-y) ∂volume := by
        apply integral_congr_ae
        filter_upwards with y
        simp [evi, H, kx, smul_eq_mul, smul_smul, mul_comm]
        ring
  have hcoordInt (x : Phase d) :
      (∫ y, (w y * phaseMollifier φ δ (x-y)) • gradient U y.q ∂volume).ofLp i =
        evi (∫ y, (w y * phaseMollifier φ δ (x-y)) • gradient U y.q ∂volume) := by
    simp [evi]
  have hforceEq (x : Phase d) :
      forceCommutator U φ δ (fun z => w z.2) 0 x i =
        phaseMollify φ δ w x * gradient U x.q i -
          evi (∫ y, (w y * phaseMollifier φ δ (x-y)) • gradient U y.q ∂volume) := by
    simp only [forceCommutator, WithLp.ofLp_sub, Pi.sub_apply]
    rw [show (∫ y, ((fun z : ℝ × Phase d => w z.2) (0,y) *
        phaseMollifier φ δ (x-y)) • gradient U y.q ∂volume).ofLp i =
      evi (∫ y, (w y * phaseMollifier φ δ (x-y)) • gradient U y.q ∂volume) by
        simpa using hcoordInt x]
    simp [spacetimePhaseMollify, smul_eq_mul]
  refine ⟨hHloc, ?_⟩
  intro x
  rw [hforceEq x, hintCoord x]
  rfl

end GKEK.Internal.Cauchy

end
