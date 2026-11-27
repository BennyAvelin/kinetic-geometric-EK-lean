/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.tiltedEllipsoid
public import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
public import TauCeti.Analysis.Calculus.Gradient
import GeometricKineticEK.Helper.Capacity.CaEqKineticSoftEquation
import GeometricKineticEK.Helper.Capacity.CaEqPdeSoftEnergy
import GeometricKineticEK.Helper.Capacity.CaLemKineticSoftTimeLimitPointwise
import GeometricKineticEK.Helper.Capacity.CaLemKineticSoftTerminalBoundariesNull

/-! # Boundary-local estimates for finite-penalty errors -/

@[expose] public noncomputable section

open MeasureTheory Set Topology Filter
open scoped ENNReal NNReal ContDiff Laplacian

namespace GKEK.Internal.Capacity

private def pdeBoundaryMomentumDirection {d : ℕ} (i : Fin d) : GKEK.Phase d :=
  GKEK.Phase.mk 0 (EuclideanSpace.single i 1)

private theorem pdeBoundaryPhaseMomentumPartial_eq_fderiv {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ 1 φ) (i : Fin d)
    (x : GKEK.Phase d) :
    GKEK.phaseMomentumPartial φ i x =
      fderiv ℝ φ x (pdeBoundaryMomentumDirection i) := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  let L : GKEK.Pos d →ₗ[ℝ] GKEK.Phase d :=
    (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).symm.toLinearMap.comp
      (LinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))
  have hmap (p : GKEK.Pos d) : GKEK.Phase.mk x.q p = L p + GKEK.Phase.mk x.q 0 := by
    change WithLp.toLp 2 (x.q, p) =
      WithLp.toLp 2 (0, p) + WithLp.toLp 2 (x.q, 0)
    rw [← WithLp.toLp_add]
    congr 1
    ext <;> simp
  let A : GKEK.Pos d →ᵃ[ℝ] GKEK.Phase d := AffineMap.mk'
    (fun p => GKEK.Phase.mk x.q p) L 0 (by
      intro p
      simpa using hmap p)
  have hAc : ContDiff ℝ 1 (A : GKEK.Pos d → GKEK.Phase d) :=
    (⟨A, A.continuous_of_finiteDimensional⟩ :
      GKEK.Pos d →ᴬ[ℝ] GKEK.Phase d).contDiff
  let pslice : GKEK.Pos d → ℝ := fun p => φ (GKEK.Phase.mk x.q p)
  have hslice : ContDiff ℝ 1 pslice := by
    simpa [Function.comp_def, A, pslice] using hφ.comp hAc
  have hpd : DifferentiableAt ℝ pslice x.p :=
    (hslice.differentiable (by norm_num)).differentiableAt
  have hphase : DifferentiableAt ℝ φ x :=
    (hφ.differentiable (by norm_num)).differentiableAt
  have hcoord : HasDerivAt (fun t : ℝ => pslice (x.p + t • e))
      (fderiv ℝ pslice x.p e) 0 := by
    have hline : HasDerivAt (fun t : ℝ => x.p + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.p
    have hpd0 : HasFDerivAt pslice (fderiv ℝ pslice x.p)
        (x.p + (0 : ℝ) • e) := by simpa using hpd.hasFDerivAt
    simpa [Function.comp_def] using hpd0.comp_hasDerivAt 0 hline
  have hphaseLine : HasDerivAt
      (fun t : ℝ => φ (x + t • pdeBoundaryMomentumDirection i))
      (fderiv ℝ φ x (pdeBoundaryMomentumDirection i)) 0 :=
    hphase.hasFDerivAt.hasLineDerivAt (pdeBoundaryMomentumDirection i)
  have hphaseCoord (t : ℝ) :
      GKEK.Phase.mk x.q (x.p + t • e) =
        x + t • pdeBoundaryMomentumDirection i := by
    apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
    apply Prod.ext <;>
      simp [pdeBoundaryMomentumDirection, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hfun : (fun t : ℝ => pslice (x.p + t • e)) =
      (fun t => φ (x + t • pdeBoundaryMomentumDirection i)) := by
    funext t
    exact congrArg φ (hphaseCoord t)
  have hline : GKEK.phaseMomentumPartial φ i x =
      lineDeriv ℝ φ x (pdeBoundaryMomentumDirection i) := by
    rw [GKEK.phaseMomentumPartial]
    change fderiv ℝ pslice x.p e =
      lineDeriv ℝ φ x (pdeBoundaryMomentumDirection i)
    rw [lineDeriv, ← hfun]
    exact hcoord.deriv.symm
  rw [hline]
  exact hphase.lineDeriv_eq_fderiv

private theorem pdeBoundaryMomentumPartialTest {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    GKEK.IsPhaseTest (GKEK.phaseMomentumPartial φ i) ∧
      tsupport (GKEK.phaseMomentumPartial φ i) ⊆ tsupport φ := by
  have hEq : GKEK.phaseMomentumPartial φ i =
      fun x => fderiv ℝ φ x (pdeBoundaryMomentumDirection i) := by
    funext x
    exact pdeBoundaryPhaseMomentumPartial_eq_fderiv φ (hφ.1.of_le (by norm_num)) i x
  refine ⟨?_, ?_⟩
  · constructor
    · rw [hEq]
      exact (hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    · rw [hEq]
      exact HasCompactSupport.fderiv_apply ℝ hφ.2 _
  · rw [hEq]
    exact tsupport_fderiv_apply_subset ℝ _

private theorem pdeBoundaryMomentumPartial_zero_of_notMem_tsupport {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ 1 φ) (i : Fin d)
    (x : GKEK.Phase d) (hx : x ∉ tsupport φ) :
    GKEK.phaseMomentumPartial φ i x = 0 := by
  rw [pdeBoundaryPhaseMomentumPartial_eq_fderiv φ hφ i x]
  have hzero : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    notMem_tsupport_iff_eventuallyEq.mp hx
  have hfd : fderiv ℝ φ x = 0 := by simpa using hzero.fderiv_eq
  have hfd' := congrArg (fun T : GKEK.Phase d →L[ℝ] ℝ =>
    T (pdeBoundaryMomentumDirection i)) hfd
  simpa using hfd'

private theorem pdeBoundaryMomentumPartial_integral_zero {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    ∫ x, GKEK.phaseMomentumPartial φ i x ∂volume = 0 := by
  let v := pdeBoundaryMomentumDirection i
  have hpTest := pdeBoundaryMomentumPartialTest φ hφ i
  have hφInt : Integrable φ volume :=
    hφ.1.continuous.integrable_of_hasCompactSupport hφ.2
  have hpInt : Integrable (GKEK.phaseMomentumPartial φ i) volume :=
    hpTest.1.1.continuous.integrable_of_hasCompactSupport hpTest.1.2
  have hzero : Integrable (fun x : GKEK.Phase d =>
      fderiv ℝ (fun _ : GKEK.Phase d => (1 : ℝ)) x v * φ x) volume := by
    have hz : (fun x : GKEK.Phase d =>
        fderiv ℝ (fun _ : GKEK.Phase d => (1 : ℝ)) x v * φ x) = fun _ => (0 : ℝ) := by
      funext x
      simp
    rw [hz]
    exact integrable_zero (GKEK.Phase d) ℝ volume
  have hOnePhi : Integrable (fun x : GKEK.Phase d => (1 : ℝ) * φ x) volume := by
    simpa using hφInt
  have hPartialFDeriv : (fun x : GKEK.Phase d => GKEK.phaseMomentumPartial φ i x) =
      fun x => fderiv ℝ φ x v := by
    funext x
    exact pdeBoundaryPhaseMomentumPartial_eq_fderiv φ (hφ.1.of_le (by norm_num)) i x
  have hfg' : Integrable (fun x : GKEK.Phase d =>
      (1 : ℝ) * fderiv ℝ φ x v) volume := by
    simpa only [one_mul, ← hPartialFDeriv] using hpInt
  have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ : GKEK.Phase d => (1 : ℝ)) (g := φ) (v := v)
    hzero hfg' hOnePhi
    (by intro x hx; fun_prop)
    (by intro x hx; exact (hφ.1.differentiable (by norm_num)).differentiableAt)
  have hEq : (fun x => fderiv ℝ φ x v) = GKEK.phaseMomentumPartial φ i := by
    funext x
    exact (pdeBoundaryPhaseMomentumPartial_eq_fderiv φ
      (hφ.1.of_le (by norm_num)) i x).symm
  simpa [v, hEq] using hIBP

private theorem pdeBoundaryGradientBoundOnCompact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (K : Set (GKEK.Pos d)) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ‖gradient U q‖ ≤ C := by
  obtain ⟨r, hr, hrK⟩ := hK.exists_cthickening_subset_open isOpen_univ (subset_univ K)
  let K₀ : Set (GKEK.Pos d) := Metric.cthickening r K
  have hK₀ : IsCompact K₀ := hK.cthickening
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK₀
    (hUlip.locallyLipschitzOn.mono hrK)
  refine ⟨(L : ℝ), L.2, ?_⟩
  intro q hq
  have hqInterior : q ∈ interior K₀ := by
    apply Metric.thickening_subset_interior_cthickening
    apply Metric.mem_thickening_iff.mpr
    exact ⟨q, hq, by simpa using hr⟩
  have hLInterior : LipschitzOnWith L U (interior K₀) := hL.mono interior_subset
  have hderiv := norm_fderiv_le_of_lipschitzOn ℝ
    (isOpen_interior.mem_nhds hqInterior) hLInterior
  calc
    ‖gradient U q‖ = ‖fderiv ℝ U q‖ := by
      rw [gradient]
      exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.norm_map _
    _ ≤ L := hderiv

private theorem pdeBoundaryForcePartial_integral_zero {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    Integrable (fun x => gradient U x.q i * GKEK.phaseMomentumPartial φ i x) volume ∧
      ∫ x, gradient U x.q i * GKEK.phaseMomentumPartial φ i x ∂volume = 0 := by
  classical
  let K : Set (GKEK.Phase d) := tsupport φ
  have hK : IsCompact K := hφ.2.isCompact
  have hqcont : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous ((Prod.fst : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d) ∘ WithLp.ofLp)
    exact continuous_fst.comp
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hKq : IsCompact (GKEK.Phase.q '' K) := hK.image hqcont
  obtain ⟨Cgrad, hCgrad, hgradBound⟩ :=
    pdeBoundaryGradientBoundOnCompact U hUlip (GKEK.Phase.q '' K) hKq
  have hpart := pdeBoundaryMomentumPartialTest φ hφ i
  have hpartCont : Continuous (GKEK.phaseMomentumPartial φ i) := hpart.1.1.continuous
  have hMset : BddAbove ((fun x => ‖GKEK.phaseMomentumPartial φ i x‖) '' K) :=
    hK.bddAbove_image (by fun_prop)
  obtain ⟨M, hM⟩ := hMset
  let Cpart : ℝ := max M 0
  have hCpart : 0 ≤ Cpart := le_max_right _ _
  have hpartBound (x : GKEK.Phase d) (hx : x ∈ K) :
      ‖GKEK.phaseMomentumPartial φ i x‖ ≤ Cpart := by
    have hMx : ‖GKEK.phaseMomentumPartial φ i x‖ ≤ M :=
      hM (Set.mem_image_of_mem _ hx)
    exact hMx.trans (le_max_left _ _)
  have hgradMeas : Measurable (fun x : GKEK.Phase d => gradient U x.q) :=
    (TauCeti.measurable_gradient U).comp hqcont.measurable
  have hgradCoordMeas : Measurable (fun x : GKEK.Phase d => gradient U x.q i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable.comp hgradMeas
  let f : GKEK.Phase d → ℝ := fun x =>
    gradient U x.q i * GKEK.phaseMomentumPartial φ i x
  have hfmeas : Measurable f := by
    dsimp [f]
    exact hgradCoordMeas.mul hpartCont.measurable
  have hfsupport : Function.support f ⊆ K := by
    intro x hx
    have hpartne : GKEK.phaseMomentumPartial φ i x ≠ 0 := by
      intro hz
      apply hx
      simp [f, hz]
    exact hpart.2 (subset_tsupport _ (Function.mem_support.mpr hpartne))
  have hfK : IntegrableOn f K volume := by
    refine IntegrableOn.of_bound hK.measure_lt_top hfmeas.aestronglyMeasurable.restrict
      (Cgrad * Cpart) ?_
    filter_upwards [] with x
    by_cases hx : x ∈ K
    · have hgradI : ‖gradient U x.q i‖ ≤ Cgrad := by
        have hcoord : gradient U x.q i =
            fderiv ℝ U x.q (EuclideanSpace.single i 1) := by
          calc
            gradient U x.q i = inner ℝ (gradient U x.q)
                (EuclideanSpace.single i 1) := by
              rw [EuclideanSpace.inner_single_right]
              simp
            _ = fderiv ℝ U x.q (EuclideanSpace.single i 1) := inner_gradient_left
        have hderiv : |fderiv ℝ U x.q (EuclideanSpace.single i 1)| ≤
            ‖fderiv ℝ U x.q‖ := by
          rw [← Real.norm_eq_abs]
          calc
            ‖fderiv ℝ U x.q (EuclideanSpace.single i 1)‖ ≤
                ‖fderiv ℝ U x.q‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
              (fderiv ℝ U x.q).le_opNorm _
            _ = ‖fderiv ℝ U x.q‖ := by simp
        calc
          ‖gradient U x.q i‖ = |fderiv ℝ U x.q (EuclideanSpace.single i 1)| := by
            rw [hcoord, Real.norm_eq_abs]
          _ ≤ ‖fderiv ℝ U x.q‖ := hderiv
          _ = ‖gradient U x.q‖ := by
            rw [gradient]
            exact ((InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.norm_map _).symm
          _ ≤ Cgrad := hgradBound x.q ⟨x, hx, rfl⟩
      calc
        |gradient U x.q i * GKEK.phaseMomentumPartial φ i x| =
            ‖gradient U x.q i‖ * ‖GKEK.phaseMomentumPartial φ i x‖ := by
          simp [Real.norm_eq_abs, abs_mul]
        _ ≤ Cgrad * Cpart :=
          mul_le_mul hgradI (hpartBound x hx) (norm_nonneg _) hCgrad
    · have hpart0 : GKEK.phaseMomentumPartial φ i x = 0 := by
        by_contra hn
        exact hx (hpart.2 (subset_tsupport _ (Function.mem_support.mpr hn)))
      simp [f, hpart0, mul_nonneg hCgrad hCpart]
  have hfint : Integrable f volume :=
    (integrableOn_iff_integrable_of_support_subset hfsupport).mp hfK
  let toPhase : GKEK.Pos d × GKEK.Pos d → GKEK.Phase d :=
    fun z => GKEK.Phase.mk z.1 z.2
  have hmp : MeasurePreserving toPhase (volume.prod volume)
      (volume : Measure (GKEK.Phase d)) := by
    change MeasurePreserving (WithLp.toLp 2) (volume : Measure (GKEK.Pos d × GKEK.Pos d)) volume
    simpa only [← Measure.volume_eq_prod] using
      (WithLp.volume_preserving_toLp (GKEK.Pos d) (GKEK.Pos d))
  have hemb : MeasurableEmbedding toPhase := by
    change MeasurableEmbedding (WithLp.toLp 2)
    exact (MeasurableEquiv.toLp 2 (GKEK.Pos d × GKEK.Pos d)).measurableEmbedding
  have hfprod : Integrable (fun z : GKEK.Pos d × GKEK.Pos d => f (toPhase z))
      (volume.prod volume) := (hmp.integrable_comp_emb hemb).mpr hfint
  have hsliceZero (q : GKEK.Pos d) :
      ∫ p : GKEK.Pos d, GKEK.phaseMomentumPartial φ i
        (GKEK.Phase.mk q p) ∂volume = 0 := by
    let ψ : GKEK.Pos d → ℝ := fun p => φ (GKEK.Phase.mk q p)
    have hmap : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk q p) := by
      change ContDiff ℝ ∞ (fun p : GKEK.Pos d => WithLp.toLp 2 (q, p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
    have hψ : ContDiff ℝ ∞ ψ := by
      change ContDiff ℝ ∞ (fun p : GKEK.Pos d => φ (GKEK.Phase.mk q p))
      exact hφ.1.comp hmap
    have hψc : HasCompactSupport ψ := by
      have hP : IsCompact (GKEK.Phase.p '' K) :=
        hK.image (by
          change Continuous ((Prod.snd : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d) ∘ WithLp.ofLp)
          exact continuous_snd.comp
            (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous)
      refine HasCompactSupport.of_support_subset_isCompact hP ?_
      intro p hp
      refine ⟨GKEK.Phase.mk q p, ?_, ?_⟩
      · apply subset_tsupport φ
        exact Function.mem_support.mpr (by simpa [ψ] using hp)
      · simp [GKEK.Phase.p, GKEK.Phase.mk]
    have hderiv : (fun p : GKEK.Pos d =>
        GKEK.phaseMomentumPartial φ i (GKEK.Phase.mk q p)) =
        fun p => fderiv ℝ ψ p (EuclideanSpace.single i 1) := by
      funext p
      rfl
    rw [hderiv]
    exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
      (E := GKEK.Pos d) (μ := volume) (hψ.of_le (by norm_num)) hψc
      (EuclideanSpace.single i 1)
  have hzero : ∫ z : GKEK.Pos d × GKEK.Pos d, f (toPhase z) ∂(volume.prod volume) = 0 := by
    rw [integral_prod _ hfprod]
    change (∫ q : GKEK.Pos d, ∫ p : GKEK.Pos d,
      gradient U q i * GKEK.phaseMomentumPartial φ i (GKEK.Phase.mk q p) ∂volume ∂volume) = 0
    have heq : (fun q : GKEK.Pos d =>
        ∫ p : GKEK.Pos d, gradient U q i *
          GKEK.phaseMomentumPartial φ i (GKEK.Phase.mk q p) ∂volume) =
        fun _ => (0 : ℝ) := by
      funext q
      rw [integral_const_mul, hsliceZero]
      simp
    rw [heq]
    simp
  refine ⟨hfint, ?_⟩
  calc
    ∫ x, f x ∂volume =
        ∫ z : GKEK.Pos d × GKEK.Pos d, f (toPhase z) ∂(volume.prod volume) := by
          symm
          exact hmp.integral_comp hemb f
    _ = 0 := hzero

private def pdeBoundaryPositionDirection {d : ℕ} (i : Fin d) : GKEK.Phase d :=
  GKEK.Phase.mk (EuclideanSpace.single i 1) 0

private def pdeBoundaryPositionPartial {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (i : Fin d) (x : GKEK.Phase d) : ℝ :=
  fderiv ℝ (fun q : GKEK.Pos d => φ (GKEK.Phase.mk q x.p)) x.q
    (EuclideanSpace.single i 1)

private theorem pdeBoundaryPositionPartial_eq_fderiv {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ 1 φ) (i : Fin d)
    (x : GKEK.Phase d) :
    pdeBoundaryPositionPartial φ i x =
      fderiv ℝ φ x (pdeBoundaryPositionDirection i) := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  let L : GKEK.Pos d →ₗ[ℝ] GKEK.Phase d :=
    (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).symm.toLinearMap.comp
      (LinearMap.inl ℝ (GKEK.Pos d) (GKEK.Pos d))
  have hmap (q : GKEK.Pos d) : GKEK.Phase.mk q x.p =
      L q + GKEK.Phase.mk 0 x.p := by
    change WithLp.toLp 2 (q, x.p) =
      WithLp.toLp 2 (q, 0) + WithLp.toLp 2 (0, x.p)
    rw [← WithLp.toLp_add]
    congr 1
    ext <;> simp
  let A : GKEK.Pos d →ᵃ[ℝ] GKEK.Phase d := AffineMap.mk'
    (fun q => GKEK.Phase.mk q x.p) L 0 (by
      intro q
      simpa using hmap q)
  have hAc : ContDiff ℝ 1 (A : GKEK.Pos d → GKEK.Phase d) :=
    (⟨A, A.continuous_of_finiteDimensional⟩ :
      GKEK.Pos d →ᴬ[ℝ] GKEK.Phase d).contDiff
  let qslice : GKEK.Pos d → ℝ := fun q => φ (GKEK.Phase.mk q x.p)
  have hslice : ContDiff ℝ 1 qslice := by
    simpa [Function.comp_def, A, qslice] using hφ.comp hAc
  have hqd : DifferentiableAt ℝ qslice x.q :=
    (hslice.differentiable (by norm_num)).differentiableAt
  have hphase : DifferentiableAt ℝ φ x :=
    (hφ.differentiable (by norm_num)).differentiableAt
  have hcoord : HasDerivAt (fun t : ℝ => qslice (x.q + t • e))
      (fderiv ℝ qslice x.q e) 0 := by
    have hline : HasDerivAt (fun t : ℝ => x.q + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.q
    have hqd0 : HasFDerivAt qslice (fderiv ℝ qslice x.q)
        (x.q + (0 : ℝ) • e) := by simpa using hqd.hasFDerivAt
    simpa [Function.comp_def] using hqd0.comp_hasDerivAt 0 hline
  have hphaseLine : HasDerivAt
      (fun t : ℝ => φ (x + t • pdeBoundaryPositionDirection i))
      (fderiv ℝ φ x (pdeBoundaryPositionDirection i)) 0 :=
    hphase.hasFDerivAt.hasLineDerivAt (pdeBoundaryPositionDirection i)
  have hphaseCoord (t : ℝ) :
      GKEK.Phase.mk (x.q + t • e) x.p =
        x + t • pdeBoundaryPositionDirection i := by
    apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
    apply Prod.ext <;>
      simp [pdeBoundaryPositionDirection, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hfun : (fun t : ℝ => qslice (x.q + t • e)) =
      (fun t => φ (x + t • pdeBoundaryPositionDirection i)) := by
    funext t
    exact congrArg φ (hphaseCoord t)
  have hline : pdeBoundaryPositionPartial φ i x =
      lineDeriv ℝ φ x (pdeBoundaryPositionDirection i) := by
    rw [pdeBoundaryPositionPartial]
    change fderiv ℝ qslice x.q e = lineDeriv ℝ φ x
      (pdeBoundaryPositionDirection i)
    rw [lineDeriv, ← hfun]
    exact hcoord.deriv.symm
  rw [hline]
  exact hphase.lineDeriv_eq_fderiv

private theorem pdeBoundaryGradQCoord {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (i : Fin d) (x : GKEK.Phase d) :
    GKEK.gradQ (fun z => φ z.2) (0, x) i = pdeBoundaryPositionPartial φ i x := by
  change gradient (fun q : GKEK.Pos d => φ (GKEK.Phase.mk q x.p)) x.q i = _
  calc
    gradient (fun q : GKEK.Pos d => φ (GKEK.Phase.mk q x.p)) x.q i =
        fderiv ℝ (fun q : GKEK.Pos d => φ (GKEK.Phase.mk q x.p)) x.q
          (EuclideanSpace.single i 1) := by
      calc
        gradient (fun q : GKEK.Pos d => φ (GKEK.Phase.mk q x.p)) x.q i =
            inner ℝ (gradient (fun q : GKEK.Pos d => φ (GKEK.Phase.mk q x.p)) x.q)
              (EuclideanSpace.single i 1) := by
                rw [EuclideanSpace.inner_single_right]
                simp
        _ = fderiv ℝ (fun q : GKEK.Pos d => φ (GKEK.Phase.mk q x.p)) x.q
              (EuclideanSpace.single i 1) := inner_gradient_left
    _ = pdeBoundaryPositionPartial φ i x := rfl

private theorem pdeBoundaryPositionPartialTest {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    GKEK.IsPhaseTest (pdeBoundaryPositionPartial φ i) ∧
      tsupport (pdeBoundaryPositionPartial φ i) ⊆ tsupport φ := by
  have hEq : pdeBoundaryPositionPartial φ i =
      fun x => fderiv ℝ φ x (pdeBoundaryPositionDirection i) := by
    funext x
    exact pdeBoundaryPositionPartial_eq_fderiv φ
      (hφ.1.of_le (by norm_num)) i x
  refine ⟨?_, ?_⟩
  · constructor
    · rw [hEq]
      exact (hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    · rw [hEq]
      exact HasCompactSupport.fderiv_apply ℝ hφ.2 _
  · rw [hEq]
    exact tsupport_fderiv_apply_subset ℝ _

private theorem pdeBoundaryPositionPartial_zero_of_notMem_tsupport {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ 1 φ) (i : Fin d)
    (x : GKEK.Phase d) (hx : x ∉ tsupport φ) :
    pdeBoundaryPositionPartial φ i x = 0 := by
  rw [pdeBoundaryPositionPartial_eq_fderiv φ hφ i x]
  have hloc : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    notMem_tsupport_iff_eventuallyEq.mp hx
  have hfd : fderiv ℝ φ x = 0 := by simpa using hloc.fderiv_eq
  have hEval := congrArg (fun T : GKEK.Phase d →L[ℝ] ℝ =>
    T (pdeBoundaryPositionDirection i)) hfd
  simpa using hEval

private theorem pdeBoundaryPositionWeightedIntegralZero {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    ∫ x, x.p i * pdeBoundaryPositionPartial φ i x ∂volume = 0 := by
  let a : GKEK.Phase d → ℝ := fun x => x.p i
  let v := pdeBoundaryPositionDirection i
  let P : GKEK.Phase d →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin d => ℝ) i).comp
      (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d))
  have haEq : a = P := by
    funext x
    rfl
  have hPv : P v = 0 := by
    simp [P, v, pdeBoundaryPositionDirection, GKEK.Phase.mk]
  have hacont : Continuous a := by
    rw [haEq]
    exact P.continuous
  have haDiff (x : GKEK.Phase d) : DifferentiableAt ℝ a x := by
    rw [haEq]
    exact P.differentiableAt
  have hφInt : Integrable φ volume :=
    hφ.1.continuous.integrable_of_hasCompactSupport hφ.2
  have hpart := pdeBoundaryPositionPartialTest φ hφ i
  have hleftInt : Integrable (fun x => a x * pdeBoundaryPositionPartial φ i x) volume := by
    have hcont : Continuous (fun x => a x * pdeBoundaryPositionPartial φ i x) :=
      hacont.mul hpart.1.1.continuous
    have hcompact : HasCompactSupport
        (fun x => a x * pdeBoundaryPositionPartial φ i x) :=
      HasCompactSupport.of_support_subset_isCompact hφ.2 (by
        intro x hx
        exact hpart.2 (tsupport_mul_subset_right
          (f := a) (g := pdeBoundaryPositionPartial φ i) (subset_tsupport _ hx)))
    exact hcont.integrable_of_hasCompactSupport hcompact
  have haφInt : Integrable (fun x => a x * φ x) volume := by
    have hcont : Continuous (fun x => a x * φ x) := hacont.mul hφ.1.continuous
    have hcompact : HasCompactSupport (fun x => a x * φ x) :=
      HasCompactSupport.of_support_subset_isCompact hφ.2 (by
        intro x hx
        exact tsupport_mul_subset_right
          (f := a) (g := φ) (subset_tsupport _ hx))
    exact hcont.integrable_of_hasCompactSupport hcompact
  have hfdzero (x : GKEK.Phase d) : fderiv ℝ a x v = 0 := by
    have hline : HasDerivAt (fun t : ℝ => a (x + t • v)) 0 0 := by
      have heq : (fun t : ℝ => a (x + t • v)) = fun _ => a x := by
        funext t
        calc
          a (x + t • v) = P (x + t • v) :=
            (congrFun haEq (x + t • v)).symm
          _ = P x := by simp [hPv]
          _ = a x := congrFun haEq x
      rw [heq]
      exact hasDerivAt_const 0 (a x)
    rw [← (haDiff x).lineDeriv_eq_fderiv, lineDeriv]
    exact hline.deriv
  have hzero : Integrable (fun x => fderiv ℝ a x v * φ x) volume := by
    have hz : (fun x : GKEK.Phase d => fderiv ℝ a x v * φ x) = fun _ => (0 : ℝ) := by
      funext x
      simp [hfdzero x]
    rw [hz]
    exact integrable_zero (GKEK.Phase d) ℝ volume
  have hfgInt : Integrable (fun x => a x * fderiv ℝ φ x v) volume := by
    have hEq : (fun x => a x * fderiv ℝ φ x v) =
        fun x => a x * pdeBoundaryPositionPartial φ i x := by
      funext x
      rw [pdeBoundaryPositionPartial_eq_fderiv φ
        (hφ.1.of_le (by norm_num)) i x]
    rw [hEq]
    exact hleftInt
  have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := a) (g := φ) (v := v) hzero hfgInt
    haφInt
    (by intro x hx; exact haDiff x)
    (by intro x hx; exact (hφ.1.differentiable (by norm_num)).differentiableAt)
  have hEq : (fun x => fderiv ℝ φ x v) = pdeBoundaryPositionPartial φ i := by
    funext x
    exact (pdeBoundaryPositionPartial_eq_fderiv φ
      (hφ.1.of_le (by norm_num)) i x).symm
  calc
    ∫ x, x.p i * pdeBoundaryPositionPartial φ i x ∂volume =
        ∫ x, a x * fderiv ℝ φ x v ∂volume := by
          congr 1
          funext x
          change x.p i * pdeBoundaryPositionPartial φ i x =
            x.p i * fderiv ℝ φ x v
          rw [← congrFun hEq x]
    _ = -∫ x, fderiv ℝ a x v * φ x ∂volume := hIBP
    _ = 0 := by simp [hfdzero]

private theorem pdeBoundaryGradPCoord {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (i : Fin d) (x : GKEK.Phase d) :
    GKEK.gradP (fun z => φ z.2) (0, x) i =
      GKEK.phaseMomentumPartial φ i x := by
  change gradient (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p i = _
  calc
    gradient (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p i =
        fderiv ℝ (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p
          (EuclideanSpace.single i 1) := by
      calc
        gradient (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p i =
            inner ℝ (gradient (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p)
              (EuclideanSpace.single i 1) := by
                rw [EuclideanSpace.inner_single_right]
                simp
        _ = fderiv ℝ (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p
              (EuclideanSpace.single i 1) := inner_gradient_left
    _ = GKEK.phaseMomentumPartial φ i x := rfl

private theorem pdeBoundaryMomentumWeightedIntegral {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    ∫ x, x.p i * GKEK.phaseMomentumPartial φ i x ∂volume =
      -∫ x, φ x ∂volume := by
  let a : GKEK.Phase d → ℝ := fun x => x.p i
  let v := pdeBoundaryMomentumDirection i
  let P : GKEK.Phase d →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin d => ℝ) i).comp
      (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d))
  have haEq : a = P := by
    funext x
    rfl
  have hPv : P v = 1 := by
    simp [P, v, pdeBoundaryMomentumDirection, GKEK.Phase.mk]
  have hacont : Continuous a := by
    rw [haEq]
    exact P.continuous
  have haDiff (x : GKEK.Phase d) : DifferentiableAt ℝ a x := by
    rw [haEq]
    exact P.differentiableAt
  have hφInt : Integrable φ volume :=
    hφ.1.continuous.integrable_of_hasCompactSupport hφ.2
  have hpart := pdeBoundaryMomentumPartialTest φ hφ i
  have hleftInt : Integrable (fun x => a x * GKEK.phaseMomentumPartial φ i x) volume := by
    have hcont : Continuous (fun x => a x * GKEK.phaseMomentumPartial φ i x) :=
      hacont.mul hpart.1.1.continuous
    have hcompact : HasCompactSupport
        (fun x => a x * GKEK.phaseMomentumPartial φ i x) :=
      HasCompactSupport.of_support_subset_isCompact hφ.2 (by
        intro x hx
        exact hpart.2 (tsupport_mul_subset_right
          (f := a) (g := GKEK.phaseMomentumPartial φ i) (subset_tsupport _ hx)))
    exact hcont.integrable_of_hasCompactSupport hcompact
  have haφInt : Integrable (fun x => a x * φ x) volume := by
    have hcont : Continuous (fun x => a x * φ x) := hacont.mul hφ.1.continuous
    have hcompact : HasCompactSupport (fun x => a x * φ x) :=
      HasCompactSupport.of_support_subset_isCompact hφ.2 (by
        intro x hx
        exact tsupport_mul_subset_right (f := a) (g := φ) (subset_tsupport _ hx))
    exact hcont.integrable_of_hasCompactSupport hcompact
  have hfd (x : GKEK.Phase d) : fderiv ℝ a x v = 1 := by
    have hline : HasDerivAt (fun t : ℝ => a (x + t • v)) 1 0 := by
      have heq : (fun t : ℝ => a (x + t • v)) = fun t => a x + t := by
        funext t
        calc
          a (x + t • v) = P (x + t • v) := congrFun haEq _
          _ = P x + t := by simp [hPv]
          _ = a x + t := by rw [congrFun haEq x]
      rw [heq]
      exact (hasDerivAt_id 0).const_add (a x)
    rw [← (haDiff x).lineDeriv_eq_fderiv, lineDeriv]
    exact hline.deriv
  have hzero : Integrable (fun x => fderiv ℝ a x v * φ x) volume := by
    have hz : (fun x : GKEK.Phase d => fderiv ℝ a x v * φ x) = φ := by
      funext x
      simp [hfd x]
    rw [hz]
    exact hφInt
  have hfgInt : Integrable (fun x => a x * fderiv ℝ φ x v) volume := by
    have hEq : (fun x => a x * fderiv ℝ φ x v) =
        fun x => a x * GKEK.phaseMomentumPartial φ i x := by
      funext x
      rw [pdeBoundaryPhaseMomentumPartial_eq_fderiv φ
        (hφ.1.of_le (by norm_num)) i x]
    rw [hEq]
    exact hleftInt
  have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := a) (g := φ) (v := v) hzero hfgInt
    haφInt (by intro x hx; exact haDiff x)
    (by intro x hx; exact (hφ.1.differentiable (by norm_num)).differentiableAt)
  calc
    ∫ x, x.p i * GKEK.phaseMomentumPartial φ i x ∂volume =
        ∫ x, a x * fderiv ℝ φ x v ∂volume := by
          congr 1
          funext x
          change x.p i * GKEK.phaseMomentumPartial φ i x =
            x.p i * fderiv ℝ φ x v
          rw [← (pdeBoundaryPhaseMomentumPartial_eq_fderiv φ
            (hφ.1.of_le (by norm_num)) i x)]
    _ = -∫ x, fderiv ℝ a x v * φ x ∂volume := hIBP
    _ = -∫ x, φ x ∂volume := by rw [show
        (fun x => fderiv ℝ a x v * φ x) = φ by
          funext x
          simp [hfd x]]

private theorem pdeBoundaryLapP_eq_sum_partial {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ 2 φ) (x : GKEK.Phase d) :
    GKEK.lapP (fun z => φ z.2) (0, x) =
      ∑ i : Fin d, GKEK.phaseMomentumPartial
        (GKEK.phaseMomentumPartial φ i) i x := by
  classical
  let f : GKEK.Pos d → ℝ := fun p => φ (GKEK.Phase.mk x.q p)
  have hmap : ContDiff ℝ 2 (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) := by
      change ContDiff ℝ 2 (fun p : GKEK.Pos d => WithLp.toLp 2 (x.q, p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hf : ContDiff ℝ 2 f := by
    change ContDiff ℝ 2 (fun p => φ (GKEK.Phase.mk x.q p))
    exact hφ.comp hmap
  change Laplacian.laplacian f x.p = _
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply]
  apply Finset.sum_congr rfl
  intro i hi
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x.p := by
    have hf' : ContDiffAt ℝ 1 (fderiv ℝ f) x.p :=
      hf.contDiffAt.fderiv_right (by norm_num)
    exact hf'.differentiableAt (by norm_num)
  have hcoord : fderiv ℝ (fun p => fderiv ℝ f p e) x.p e =
      fderiv ℝ (fderiv ℝ f) x.p e e := by
    have h := fderiv_clm_apply hdf (differentiableAt_const e)
    simpa using congrArg (fun F : GKEK.Pos d →L[ℝ] ℝ => F e) h
  simpa [GKEK.phaseMomentumPartial, f, e, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk] using hcoord.symm

private theorem pdeBoundaryFinsetSumIntegrable {α ι : Type*}
    [MeasurableSpace α] (μ : Measure α) (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have htail : ∀ i ∈ s, Integrable (f i) μ := by
      intro i hi
      exact hf i (Finset.mem_insert_of_mem hi)
    convert (hf a (Finset.mem_insert_self a s)).add (ih htail) using 1
    ext x
    simp [Finset.sum_insert, ha]

private theorem pdeBoundaryIntegralAdd {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f g : α → ℝ) (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ x, (f + g) x ∂μ = (∫ x, f x ∂μ) + ∫ x, g x ∂μ := by
  exact integral_add hf hg

private theorem pdeBoundaryForwardAdjointIntegralZero {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (γ ε : ℝ)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    Integrable (GKEK.phaseLebesgueAdjointFor .forward U γ ε φ) volume ∧
      ∫ x, GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ∂volume = 0 := by
  classical
  let qterm (i : Fin d) (x : GKEK.Phase d) :=
    pdeBoundaryPositionPartial φ i x * x.p i
  let fterm (i : Fin d) (x : GKEK.Phase d) :=
    GKEK.phaseMomentumPartial φ i x * gradient U x.q i
  let pterm (i : Fin d) (x : GKEK.Phase d) :=
    GKEK.phaseMomentumPartial φ i x * x.p i
  let lterm (i : Fin d) (x : GKEK.Phase d) :=
    GKEK.phaseMomentumPartial (GKEK.phaseMomentumPartial φ i) i x
  have hφC1 : ContDiff ℝ 1 φ := hφ.1.of_le (by norm_num)
  have hφC2 : ContDiff ℝ 2 φ := hφ.1.of_le (by norm_num)
  have hqInt (i : Fin d) : Integrable (qterm i) volume := by
    have hpt := pdeBoundaryPositionPartialTest φ hφ i
    have hcontBase : Continuous
        (fun x : GKEK.Phase d => x.p i * pdeBoundaryPositionPartial φ i x) := by
      dsimp [qterm]
      exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp
        (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous |>.mul
        hpt.1.1.continuous
    have hcont : Continuous (qterm i) := by
      simpa [qterm, mul_comm] using hcontBase
    have hcompactBase : HasCompactSupport
        (fun x : GKEK.Phase d => x.p i * pdeBoundaryPositionPartial φ i x) :=
      HasCompactSupport.of_support_subset_isCompact hφ.2 (by
        intro x hx
        exact hpt.2 (tsupport_mul_subset_right
          (f := fun x : GKEK.Phase d => x.p i)
          (g := pdeBoundaryPositionPartial φ i) (subset_tsupport _ hx)))
    have hcompact : HasCompactSupport (qterm i) := by
      simpa [qterm, mul_comm] using hcompactBase
    exact hcont.integrable_of_hasCompactSupport hcompact
  have hfInt (i : Fin d) : Integrable (fterm i) volume :=
    (pdeBoundaryForcePartial_integral_zero U hUlip φ hφ i).1.congr
      (Filter.Eventually.of_forall fun x => by simp [fterm, mul_comm])
  have hpInt (i : Fin d) : Integrable (pterm i) volume := by
    have hpt := pdeBoundaryMomentumPartialTest φ hφ i
    have hcontBase : Continuous
        (fun x : GKEK.Phase d => x.p i * GKEK.phaseMomentumPartial φ i x) := by
      dsimp [pterm]
      exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp
        (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous |>.mul
        hpt.1.1.continuous
    have hcont : Continuous (pterm i) := by
      simpa [pterm, mul_comm] using hcontBase
    have hcompactBase : HasCompactSupport
        (fun x : GKEK.Phase d => x.p i * GKEK.phaseMomentumPartial φ i x) :=
      HasCompactSupport.of_support_subset_isCompact hφ.2 (by
        intro x hx
        exact hpt.2 (tsupport_mul_subset_right
          (f := fun x : GKEK.Phase d => x.p i)
          (g := GKEK.phaseMomentumPartial φ i) (subset_tsupport _ hx)))
    have hcompact : HasCompactSupport (pterm i) := by
      simpa [pterm, mul_comm] using hcompactBase
    exact hcont.integrable_of_hasCompactSupport hcompact
  have hlInt (i : Fin d) : Integrable (lterm i) volume := by
    have hpt := pdeBoundaryMomentumPartialTest φ hφ i
    have hpt₂ := pdeBoundaryMomentumPartialTest
      (GKEK.phaseMomentumPartial φ i) hpt.1 i
    exact hpt₂.1.1.continuous.integrable_of_hasCompactSupport hpt₂.1.2
  have hφInt : Integrable φ volume := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2
  have hqSum : Integrable (fun x => ∑ i : Fin d, qterm i x) volume := by
    simpa using pdeBoundaryFinsetSumIntegrable volume Finset.univ qterm
      (by intro i hi; exact hqInt i)
  have hfSum : Integrable (fun x => ∑ i : Fin d, fterm i x) volume := by
    simpa using pdeBoundaryFinsetSumIntegrable volume Finset.univ fterm
      (by intro i hi; exact hfInt i)
  have hpSum : Integrable (fun x => ∑ i : Fin d, pterm i x) volume := by
    simpa using pdeBoundaryFinsetSumIntegrable volume Finset.univ pterm
      (by intro i hi; exact hpInt i)
  have hlSum : Integrable (fun x => ∑ i : Fin d, lterm i x) volume := by
    simpa using pdeBoundaryFinsetSumIntegrable volume Finset.univ lterm
      (by intro i hi; exact hlInt i)
  have hqInner (x : GKEK.Phase d) :
      inner ℝ x.p (GKEK.gradQ (fun z => φ z.2) (0, x)) =
        ∑ i : Fin d, qterm i x := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i hi
    simp [qterm, pdeBoundaryGradQCoord]
  have hfInner (x : GKEK.Phase d) :
      inner ℝ (gradient U x.q) (GKEK.gradP (fun z => φ z.2) (0, x)) =
        ∑ i : Fin d, fterm i x := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i hi
    simp [fterm, pdeBoundaryGradPCoord]
  have hpInner (x : GKEK.Phase d) :
      inner ℝ x.p (GKEK.gradP (fun z => φ z.2) (0, x)) =
        ∑ i : Fin d, pterm i x := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i hi
    simp [pterm, pdeBoundaryGradPCoord]
  have hpoint (x : GKEK.Phase d) :
      GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x =
        -(∑ i : Fin d, qterm i x) + (∑ i : Fin d, fterm i x) +
          γ * (∑ i : Fin d, pterm i x) + γ * (d : ℝ) * φ x +
          γ * ε * (∑ i : Fin d, lterm i x) := by
    simp only [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
      GKEK.spatialLebesgueAdjoint]
    rw [inner_add_left, inner_smul_left]
    simp [hqInner x, hfInner x, hpInner x,
      pdeBoundaryLapP_eq_sum_partial φ hφC2 x, qterm, fterm, pterm, lterm]
    ring
  have hadjInt : Integrable (GKEK.phaseLebesgueAdjointFor .forward U γ ε φ) volume := by
    have hsum := hqSum.neg.add hfSum
    have hsum := hsum.add (hpSum.const_mul γ)
    have hsum := hsum.add (hφInt.const_mul (γ * (d : ℝ)))
    have hsum := hsum.add (hlSum.const_mul (γ * ε))
    exact hsum.congr (Filter.Eventually.of_forall fun x => (hpoint x).symm)
  have hqzero : ∫ x, (∑ i : Fin d, qterm i x) ∂volume = 0 := by
    rw [integral_finsetSum Finset.univ (by intro i hi; exact hqInt i)]
    apply Finset.sum_eq_zero
    intro i hi
    simpa [qterm, mul_comm] using pdeBoundaryPositionWeightedIntegralZero φ hφ i
  have hfzero : ∫ x, (∑ i : Fin d, fterm i x) ∂volume = 0 := by
    rw [integral_finsetSum Finset.univ (by intro i hi; exact hfInt i)]
    apply Finset.sum_eq_zero
    intro i hi
    simpa [fterm, mul_comm] using
      (pdeBoundaryForcePartial_integral_zero U hUlip φ hφ i).2
  have hpvalue : ∫ x, (∑ i : Fin d, pterm i x) ∂volume =
      -(d : ℝ) * ∫ x, φ x ∂volume := by
    rw [integral_finsetSum Finset.univ (by intro i hi; exact hpInt i)]
    calc
      (∑ i : Fin d, ∫ x, pterm i x ∂volume) =
          ∑ i : Fin d, -(∫ x, φ x ∂volume) := by
        apply Finset.sum_congr rfl
        intro i hi
        simpa [pterm, mul_comm] using pdeBoundaryMomentumWeightedIntegral φ hφ i
      _ = -(d : ℝ) * ∫ x, φ x ∂volume := by simp
  have hlzero : ∫ x, (∑ i : Fin d, lterm i x) ∂volume = 0 := by
    rw [integral_finsetSum Finset.univ (by intro i hi; exact hlInt i)]
    apply Finset.sum_eq_zero
    intro i hi
    exact pdeBoundaryMomentumPartial_integral_zero
      (GKEK.phaseMomentumPartial φ i)
      (pdeBoundaryMomentumPartialTest φ hφ i).1 i
  let fq : GKEK.Phase d → ℝ := fun x => -(∑ i : Fin d, qterm i x)
  let ff : GKEK.Phase d → ℝ := fun x => ∑ i : Fin d, fterm i x
  let fp : GKEK.Phase d → ℝ := fun x => γ * (∑ i : Fin d, pterm i x)
  let fφ : GKEK.Phase d → ℝ := fun x => γ * (d : ℝ) * φ x
  let fl : GKEK.Phase d → ℝ := fun x => γ * ε * (∑ i : Fin d, lterm i x)
  have hfq : Integrable fq volume := hqSum.neg
  have hff : Integrable ff volume := hfSum
  have hfp : Integrable fp volume := hpSum.const_mul γ
  have hfφ : Integrable fφ volume := hφInt.const_mul (γ * (d : ℝ))
  have hfl : Integrable fl volume := hlSum.const_mul (γ * ε)
  have hprefix₁ : Integrable (fq + ff) volume := hfq.add hff
  have hprefix₂ : Integrable ((fq + ff) + fp) volume := hprefix₁.add hfp
  have hprefix₃ : Integrable (((fq + ff) + fp) + fφ) volume := hprefix₂.add hfφ
  refine ⟨hadjInt, ?_⟩
  calc
    ∫ x, GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ∂volume =
        ∫ x, ((((fq + ff) + fp) + fφ) + fl) x ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with x
      simpa [fq, ff, fp, fφ, fl] using hpoint x
    _ = (∫ x, (((fq + ff) + fp) + fφ) x ∂volume) +
          ∫ x, fl x ∂volume :=
        pdeBoundaryIntegralAdd volume (((fq + ff) + fp) + fφ) fl hprefix₃ hfl
    _ = ((∫ x, ((fq + ff) + fp) x ∂volume) + ∫ x, fφ x ∂volume) +
          ∫ x, fl x ∂volume := by
        rw [pdeBoundaryIntegralAdd volume ((fq + ff) + fp) fφ hprefix₂ hfφ]
    _ = (((∫ x, (fq + ff) x ∂volume) + ∫ x, fp x ∂volume) +
          ∫ x, fφ x ∂volume) + ∫ x, fl x ∂volume := by
        rw [pdeBoundaryIntegralAdd volume (fq + ff) fp hprefix₁ hfp]
    _ = (((∫ x, fq x ∂volume) + ∫ x, ff x ∂volume) +
          ∫ x, fp x ∂volume + ∫ x, fφ x ∂volume) + ∫ x, fl x ∂volume := by
        rw [pdeBoundaryIntegralAdd volume fq ff hfq hff]
    _ = 0 := by
      have hIq : ∫ x, fq x ∂volume = 0 := by
        calc
          ∫ x, fq x ∂volume = -(∫ x, (∑ i : Fin d, qterm i x) ∂volume) := by
            simp only [fq]
            rw [integral_neg]
          _ = 0 := by rw [hqzero]; simp
      have hIf : ∫ x, ff x ∂volume = 0 := by simpa [ff] using hfzero
      have hIp : ∫ x, fp x ∂volume =
          γ * (-(d : ℝ) * ∫ x, φ x ∂volume) := by
        change (∫ x, γ * (∑ i : Fin d, pterm i x) ∂volume) = _
        rw [integral_const_mul, hpvalue]
      have hIφ : ∫ x, fφ x ∂volume =
          γ * (d : ℝ) * ∫ x, φ x ∂volume := by
        change (∫ x, (γ * (d : ℝ)) * φ x ∂volume) = _
        rw [integral_const_mul]
      have hIl : ∫ x, fl x ∂volume = 0 := by
        change (∫ x, (γ * ε) * (∑ i : Fin d, lterm i x) ∂volume) = 0
        rw [integral_const_mul, hlzero]
        simp
      rw [hIq, hIf, hIp, hIφ, hIl]
      ring

private theorem pdeBoundaryRestrictWeakGradient {d : ℕ}
    (V : Set (GKEK.Phase d)) (hVopen : IsOpen V)
    (f : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn Set.univ f G) :
    GKEK.HasWeakMomentumGradientOn V f G := by
  rcases hG with ⟨_, hGsm, hfLoc, hGLoc, hPair⟩
  refine ⟨hVopen, hGsm.mono_measure (Measure.restrict_mono_set volume (by
      intro x hx
      trivial)), ?_, ?_, ?_⟩
  · intro K hK hKV
    exact hfLoc K hK (subset_univ _)
  · intro K hK hKV
    exact hGLoc K hK (subset_univ _)
  · intro φ hφ hφV i
    have hleft : ∫ x in V, f x * GKEK.phaseMomentumPartial φ i x ∂volume =
        ∫ x, f x * GKEK.phaseMomentumPartial φ i x ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hxφ : x ∉ tsupport φ := fun hs => hx (hφV hs)
      simp [pdeBoundaryMomentumPartial_zero_of_notMem_tsupport φ
        (hφ.1.of_le (by norm_num)) i x hxφ]
    have hright : ∫ x in V, G x i * φ x ∂volume =
        ∫ x, G x i * φ x ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hxφ : x ∉ tsupport φ := fun hs => hx (hφV hs)
      have hzero : φ x = 0 := by
        by_contra hne
        exact hxφ (subset_tsupport _ (Function.mem_support.mpr hne))
      simp [hzero]
    calc
      ∫ x in V, f x * GKEK.phaseMomentumPartial φ i x ∂volume =
          ∫ x, f x * GKEK.phaseMomentumPartial φ i x ∂volume := hleft
      _ = -∫ x, G x i * φ x ∂volume := by
        simpa using hPair φ hφ (subset_univ _) i
      _ = -∫ x in V, G x i * φ x ∂volume := by rw [hright]

private theorem pdeBoundaryWeakGradientCongr {d : ℕ}
    (V : Set (GKEK.Phase d)) (f g : GKEK.Phase d → ℝ)
    (G : GKEK.Phase d → GKEK.Pos d)
    (hfg : f =ᵐ[volume.restrict V] g)
    (hG : GKEK.HasWeakMomentumGradientOn V f G) :
    GKEK.HasWeakMomentumGradientOn V g G := by
  rcases hG with ⟨hVopen, hGsm, hfLoc, hGLoc, hPair⟩
  refine ⟨hVopen, hGsm, ?_, hGLoc, ?_⟩
  · intro K hK hKV
    have hfgK : f =ᵐ[volume.restrict K] g :=
      hfg.filter_mono (ae_mono (Measure.restrict_mono_set volume hKV))
    exact (memLp_congr_ae hfgK).1 (hfLoc K hK hKV)
  · intro φ hφ hφV i
    have hfgV : f =ᵐ[volume.restrict V] g := hfg
    have hpair : (fun x => f x * GKEK.phaseMomentumPartial φ i x) =ᵐ[
        volume.restrict V] fun x => g x * GKEK.phaseMomentumPartial φ i x := by
      filter_upwards [hfgV] with x hx
      rw [hx]
    calc
      ∫ x in V, g x * GKEK.phaseMomentumPartial φ i x ∂volume =
          ∫ x in V, f x * GKEK.phaseMomentumPartial φ i x ∂volume :=
        integral_congr_ae hpair.symm
      _ = -∫ x in V, G x i * φ x ∂volume := hPair φ hφ hφV i

set_option linter.style.haveILetI false in
private theorem pdeBoundaryComplementWeakGradient {d : ℕ}
    (V : Set (GKEK.Phase d)) (hVopen : IsOpen V)
    (h : GKEK.Phase d → ℝ) (hhcont : Continuous h)
    (G : GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn V h G) :
    GKEK.HasWeakMomentumGradientOn V (fun x => 1 - h x) (fun x => -G x) := by
  classical
  rcases hG with ⟨_, hGsm, hhLoc, hGLoc, hPair⟩
  refine ⟨hVopen, hGsm.neg, ?_, ?_, ?_⟩
  · intro K hK hKV
    letI instPdeBoundaryComplementFiniteRestrictK :
        IsFiniteMeasure (volume.restrict K) := by
      exact ⟨by simpa using hK.measure_lt_top⟩
    have hOne : MemLp (fun _ : GKEK.Phase d => (1 : ℝ)) 2 (volume.restrict K) :=
      (memLp_const (c := (1 : ℝ)) :
        MemLp (fun _ : GKEK.Phase d => (1 : ℝ)) 2 (volume.restrict K))
    exact hOne.sub (hhLoc K hK hKV)
  · intro K hK hKV
    exact (hGLoc K hK hKV).neg
  · intro φ hφ hφV i
    have hp := pdeBoundaryMomentumPartialTest φ hφ i
    have hpInt : Integrable (GKEK.phaseMomentumPartial φ i) volume :=
      hp.1.1.continuous.integrable_of_hasCompactSupport hp.1.2
    have hhInt : Integrable (fun x => h x * GKEK.phaseMomentumPartial φ i x) volume := by
      have hcont : Continuous (fun x => h x * GKEK.phaseMomentumPartial φ i x) :=
        hhcont.mul hp.1.1.continuous
      have hcompact : HasCompactSupport
          (fun x => h x * GKEK.phaseMomentumPartial φ i x) :=
        HasCompactSupport.of_support_subset_isCompact hφ.2 (by
          intro x hx
          exact hp.2 (tsupport_mul_subset_right
            (f := h) (g := GKEK.phaseMomentumPartial φ i) (subset_tsupport _ hx)))
      exact hcont.integrable_of_hasCompactSupport hcompact
    have hpartialV : ∫ x in V, GKEK.phaseMomentumPartial φ i x ∂volume = 0 := by
      have hfull := pdeBoundaryMomentumPartial_integral_zero φ hφ i
      have hset : ∫ x in V, GKEK.phaseMomentumPartial φ i x ∂volume =
          ∫ x, GKEK.phaseMomentumPartial φ i x ∂volume := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        have hxφ : x ∉ tsupport φ := fun hs => hx (hφV hs)
        exact pdeBoundaryMomentumPartial_zero_of_notMem_tsupport φ
          (hφ.1.of_le (by norm_num)) i x hxφ
      rw [hset]
      exact hfull
    have hPairV : ∫ x in V, h x * GKEK.phaseMomentumPartial φ i x ∂volume =
        -∫ x in V, G x i * φ x ∂volume := hPair φ hφ hφV i
    have hpV : (∫ x in V, GKEK.phaseMomentumPartial φ i x ∂volume) =
        ∫ x, GKEK.phaseMomentumPartial φ i x ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hxφ : x ∉ tsupport φ := fun hs => hx (hφV hs)
      exact pdeBoundaryMomentumPartial_zero_of_notMem_tsupport φ
        (hφ.1.of_le (by norm_num)) i x hxφ
    have hpIntV : Integrable (GKEK.phaseMomentumPartial φ i) (volume.restrict V) :=
      hpInt.mono_measure (by simpa using
        Measure.restrict_mono_set volume (show V ⊆ Set.univ from subset_univ _))
    have hhIntV : Integrable (fun x => h x * GKEK.phaseMomentumPartial φ i x)
        (volume.restrict V) :=
      hhInt.mono_measure (by simpa using
        Measure.restrict_mono_set volume (show V ⊆ Set.univ from subset_univ _))
    calc
      ∫ x in V, (1 - h x) * GKEK.phaseMomentumPartial φ i x ∂volume =
          ∫ x in V, (GKEK.phaseMomentumPartial φ i x -
            h x * GKEK.phaseMomentumPartial φ i x) ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with x
        ring
      _ = ∫ x in V, GKEK.phaseMomentumPartial φ i x ∂volume -
            ∫ x in V, h x * GKEK.phaseMomentumPartial φ i x ∂volume :=
        integral_sub hpIntV hhIntV
      _ = 0 - (-(∫ x in V, G x i * φ x ∂volume)) := by rw [hpartialV, hPairV]
      _ = -∫ x in V, (fun x => -G x i) x * φ x ∂volume := by
        simp [integral_neg]

set_option linter.style.haveILetI false in
private theorem pdeBoundaryLocallyIntegrableRestrict {d : ℕ}
    (V : Set (GKEK.Phase d)) (hVopen : IsOpen V)
    (f : GKEK.Phase d → ℝ) (hf : LocallyIntegrableOn f Set.univ volume) :
    LocallyIntegrableOn f V volume := by
  rw [locallyIntegrableOn_iff hVopen.isLocallyClosed]
  intro K hKV hK
  have hGlobal := (locallyIntegrableOn_iff isOpen_univ.isLocallyClosed).mp hf
  exact hGlobal K (hKV.trans (subset_univ _)) hK

set_option linter.style.haveILetI false in
private theorem pdeBoundaryLocallyIntegrableAE {d : ℕ}
    (V : Set (GKEK.Phase d)) (hVopen : IsOpen V)
    (f g : GKEK.Phase d → ℝ) (hf : LocallyIntegrableOn f V volume)
    (hfg : f =ᵐ[volume.restrict V] g) : LocallyIntegrableOn g V volume := by
  rw [locallyIntegrableOn_iff hVopen.isLocallyClosed]
  intro K hKV hK
  have hfK : Integrable f (volume.restrict K) := by
    rw [locallyIntegrableOn_iff hVopen.isLocallyClosed] at hf
    exact hf K hKV hK
  have hfgK : f =ᵐ[volume.restrict K] g :=
    hfg.filter_mono (ae_mono (Measure.restrict_mono_set volume hKV))
  exact hfK.congr hfgK

private theorem pdeBoundaryIntegralEqUnivOfTest {d : ℕ}
    (V : Set (GKEK.Phase d)) (φ f : GKEK.Phase d → ℝ)
    (hφV : tsupport φ ⊆ V)
    (hzero : ∀ x, x ∉ tsupport φ → f x = 0) :
    ∫ x in V, f x ∂volume = ∫ x in Set.univ, f x ∂volume := by
  simpa only [Measure.restrict_univ] using
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := V) (μ := volume) (f := f) (by
        intro x hx
        have hxφ : x ∉ tsupport φ := fun hs => hx (hφV hs)
        simp [hzero x hxφ]))

private theorem pdeBoundaryForwardAdjointIntegralZeroOn {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (γ ε : ℝ)
    (V : Set (GKEK.Phase d)) (φ : GKEK.Phase d → ℝ)
    (hφ : GKEK.IsPhaseTest φ) (hφV : tsupport φ ⊆ V) :
    ∫ x in V, GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ∂volume = 0 := by
  have hfull := pdeBoundaryForwardAdjointIntegralZero U hUlip γ ε φ hφ
  calc
    ∫ x in V, GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ∂volume =
        ∫ x in Set.univ, GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ∂volume := by
      apply pdeBoundaryIntegralEqUnivOfTest V φ _ hφV
      intro x hx
      have hz : GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x = 0 := by
        by_contra hn
        exact hx (kineticSoftEquation_testAdjointSupport U γ ε φ hφ
          (Function.mem_support.mpr hn))
      exact hz
    _ = 0 := by simpa only [Measure.restrict_univ] using hfull.2

set_option linter.style.haveILetI false in
private theorem pdeBoundaryLocallyMemLpToLocallyIntegrable {d : ℕ}
    (V : Set (GKEK.Phase d)) (hVopen : IsOpen V) (f : GKEK.Phase d → ℝ)
    (hf : GKEK.LocallyMemLpOn volume V f) : LocallyIntegrableOn f V volume := by
  rw [locallyIntegrableOn_iff hVopen.isLocallyClosed]
  intro K hKV hK
  letI instPdeBoundaryFiniteRestrictK : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKV).integrable (by norm_num)

private theorem pdeBoundaryComplementWeakEquationOfAE {d : ℕ}
    (V : Set (GKEK.Phase d)) (hVopen : IsOpen V)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (γ ε : ℝ)
    (h : GKEK.Phase d → ℝ) (hhcont : Continuous h)
    (hhbound : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (r s : GKEK.Phase d → ℝ)
    (heq : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε h r)
    (Gu : GKEK.Phase d → GKEK.Pos d)
    (hcomp : GKEK.HasWeakMomentumGradientOn V (fun x => 1 - h x)
      Gu)
    (hnegSource : (fun x => -r x) =ᵐ[volume.restrict V] s)
    (hzero : ∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ V →
      ∫ x in V, GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ∂volume = 0) :
    GKEK.WeakNegativeGeneratorEquationOn .forward V U γ ε
      (fun x => 1 - h x) s := by
  classical
  refine ⟨hVopen,
    pdeBoundaryLocallyMemLpToLocallyIntegrable V hVopen (fun x => 1 - h x)
      hcomp.2.2.1,
    pdeBoundaryLocallyIntegrableAE V hVopen (-r) s
      ((pdeBoundaryLocallyIntegrableRestrict V hVopen r heq.2.2.1).neg)
      hnegSource, ?_⟩
  intro φ hφ hφV
  let adj : GKEK.Phase d → ℝ :=
    GKEK.phaseLebesgueAdjointFor .forward U γ ε φ
  have hadjInt := pdeBoundaryForwardAdjointIntegralZero U hUlip γ ε φ hφ
  have htest := heq.2.2.2 φ hφ (subset_univ _)
  have hzeroV := hzero φ hφ hφV
  have hAdjV : Integrable (fun x => -adj x) (volume.restrict V) := by
    have hfull := hadjInt.1.neg
    exact hfull.mono_measure (by
      simpa using Measure.restrict_mono_set volume (show V ⊆ Set.univ from subset_univ _))
  have hhAdjV : Integrable (fun x => h x * (-adj x)) (volume.restrict V) := by
    apply Integrable.mono' hAdjV.norm
      (hhcont.aestronglyMeasurable.mul hAdjV.aestronglyMeasurable)
    filter_upwards [] with x
    change ‖h x * (-adj x)‖ ≤ ‖-adj x‖
    rw [Real.norm_eq_abs, abs_mul]
    have hxbound := (hhbound x).2
    have hxnonneg := (hhbound x).1
    have hboundAbs : |h x| ≤ 1 := abs_le.mpr ⟨by linarith, hxbound⟩
    calc
      |h x| * |-adj x| ≤ 1 * |-adj x| :=
        mul_le_mul_of_nonneg_right hboundAbs (abs_nonneg _)
      _ = ‖-adj x‖ := by simp [Real.norm_eq_abs]
  have hleft : ∫ x in V, h x * (-adj x) ∂volume =
      ∫ x in Set.univ, h x * (-adj x) ∂volume := by
    apply pdeBoundaryIntegralEqUnivOfTest V φ _ hφV
    intro x hx
    have hz : adj x = 0 := by
      by_contra hn
      exact hx (kineticSoftEquation_testAdjointSupport U γ ε φ hφ
        (Function.mem_support.mpr hn))
    simp [hz]
  have hsource : ∫ x in V, r x * φ x ∂volume =
      ∫ x in Set.univ, r x * φ x ∂volume := by
    apply pdeBoundaryIntegralEqUnivOfTest V φ _ hφV
    intro x hx
    have hz : φ x = 0 := by
      by_contra hn
      exact hx (subset_tsupport φ (Function.mem_support.mpr hn))
    simp [hz]
  have hnegEq : ∫ x in V, (-r x) * φ x ∂volume =
      ∫ x in V, s x * φ x ∂volume := by
    apply integral_congr_ae
    filter_upwards [hnegSource] with x hx
    rw [hx]
  calc
    ∫ x in V, (1 - h x) * (-adj x) ∂volume =
        (∫ x in V, -adj x ∂volume) - ∫ x in V, h x * (-adj x) ∂volume := by
      calc
        ∫ x in V, (1 - h x) * (-adj x) ∂volume =
            ∫ x in V, (-adj x - h x * (-adj x)) ∂volume := by
          apply integral_congr_ae
          filter_upwards [] with x
          ring
        _ = _ := integral_sub hAdjV hhAdjV
    _ = 0 - ∫ x in V, h x * (-adj x) ∂volume := by rw [integral_neg, hzeroV]; simp
    _ = -∫ x in Set.univ, h x * (-adj x) ∂volume := by rw [hleft]; ring
    _ = -∫ x in Set.univ, r x * φ x ∂volume := by rw [htest]
    _ = ∫ x in V, (-r x) * φ x ∂volume := by
      calc
        -∫ x in Set.univ, r x * φ x ∂volume =
            -∫ x in V, r x * φ x ∂volume := congrArg Neg.neg hsource.symm
        _ = ∫ x in V, (-r x) * φ x ∂volume := by
          rw [← integral_neg]
          congr 1
          funext x
          ring
    _ = ∫ x in V, s x * φ x ∂volume := hnegEq

private theorem pdeBoundaryRestrictWeakEquationOfAE {d : ℕ}
    (V : Set (GKEK.Phase d)) (hVopen : IsOpen V)
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (f g r s : GKEK.Phase d → ℝ)
    (hfg : f =ᵐ[volume.restrict V] g)
    (hEq : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε g r)
    (hrs : r =ᵐ[volume.restrict V] s) :
    GKEK.WeakNegativeGeneratorEquationOn .forward V U γ ε f s := by
  classical
  refine ⟨hVopen,
    pdeBoundaryLocallyIntegrableAE V hVopen g f
      (pdeBoundaryLocallyIntegrableRestrict V hVopen g hEq.2.1) hfg.symm,
    pdeBoundaryLocallyIntegrableAE V hVopen r s
      (pdeBoundaryLocallyIntegrableRestrict V hVopen r hEq.2.2.1) hrs, ?_⟩
  intro φ hφ hφV
  have htest : ∫ x in Set.univ, g x *
      (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume =
      ∫ x in Set.univ, r x * φ x ∂volume :=
    hEq.2.2.2 φ hφ (subset_univ _)
  have hleft : ∫ x in V, g x *
      (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume =
      ∫ x in Set.univ, g x *
        (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume := by
    apply pdeBoundaryIntegralEqUnivOfTest V φ _ hφV
    intro x hx
    have hzero : GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x = 0 := by
      by_contra hn
      exact hx (kineticSoftEquation_testAdjointSupport U γ ε φ hφ
        (Function.mem_support.mpr hn))
    simp [hzero]
  have hright : ∫ x in V, r x * φ x ∂volume =
      ∫ x in Set.univ, r x * φ x ∂volume := by
    apply pdeBoundaryIntegralEqUnivOfTest V φ _ hφV
    intro x hx
    have hzero : φ x = 0 := by
      by_contra hn
      exact hx (subset_tsupport φ (Function.mem_support.mpr hn))
    simp [hzero]
  have hfgV : (fun x => f x *
      (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x)) =ᵐ[volume.restrict V]
      fun x => g x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) := by
    filter_upwards [hfg] with x hx
    rw [hx]
  have hrsV : (fun x => r x * φ x) =ᵐ[volume.restrict V]
      fun x => s x * φ x := by
    filter_upwards [hrs] with x hx
    rw [hx]
  calc
    ∫ x in V, f x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume =
        ∫ x in V, g x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume :=
      integral_congr_ae hfgV
    _ = ∫ x in Set.univ, g x *
        (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume := hleft
    _ = ∫ x in Set.univ, r x * φ x ∂volume := htest
    _ = ∫ x in V, r x * φ x ∂volume := hright.symm
    _ = ∫ x in V, s x * φ x ∂volume := integral_congr_ae hrsV

private theorem pdeBoundaryAComplementSourceAE {d : ℕ}
    (A B V : Set (GKEK.Phase d)) (hVopen : IsOpen V) (hVB : Disjoint V B)
    (k : ℝ) (h : GKEK.Phase d → ℝ) (u : GKEK.Phase d → ℝ)
    (hu : ∀ x, u x = 1 - h x)
    (hAae : A.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) =ᵐ[volume]
      (interior A).indicator (fun _ => (1 : ℝ))) :
    (fun x => -(k * A.indicator (fun _ => (1 : ℝ)) x -
      k * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x * h x)) =ᵐ[
        volume.restrict V]
      fun x => -k * (interior A).indicator (fun _ => (1 : ℝ)) x * u x := by
  have hRestrictLe : volume.restrict V ≤ volume := by
    simpa using Measure.restrict_mono_set volume
      (show V ⊆ Set.univ from subset_univ _)
  filter_upwards [hAae.filter_mono (ae_mono hRestrictLe),
    ae_restrict_mem hVopen.measurableSet] with x hAx hxV
  have hxB : x ∉ interior B := fun hx =>
    (Set.disjoint_left.mp hVB) hxV (interior_subset hx)
  have hAx' : A.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x =
      (interior A).indicator (fun _ => (1 : ℝ)) x := hAx
  change -(k * A.indicator (fun _ => (1 : ℝ)) x -
      k * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x * h x) =
    -k * (interior A).indicator (fun _ => (1 : ℝ)) x * u x
  rw [hAx']
  by_cases hxA : x ∈ interior A
  · rw [Set.indicator_of_mem hxA, Set.indicator_of_mem (Or.inl hxA), hu x]
    norm_num
    ring
  · have hxUnion : x ∉ interior A ∪ interior B := by
      rintro (hx | hx)
      · exact hxA hx
      · exact hxB hx
    rw [Set.indicator_of_notMem hxA, Set.indicator_of_notMem hxUnion]
    simp

private theorem pdeBoundarySubsolutionAWeakEquation {d : ℕ}
    (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε k : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (A B : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (V : Set (GKEK.Phase d)) (hVopen : IsOpen V) (hVB : Disjoint V B.1)
    (h : C(GKEK.Phase d, ℝ)) (u : C(GKEK.Phase d, ℝ))
    (huA : ∀ x, u.1 x = 1 - h.1 x)
    (Gu : GKEK.Phase d → GKEK.Pos d)
    (hGu : GKEK.HasWeakMomentumGradientOn V u.1 Gu)
    (heq : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε h.1
      (fun x => k * A.1.indicator (fun _ => (1 : ℝ)) x -
        k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * h.1 x))
    (hbound : ∀ x, 0 ≤ h.1 x ∧ h.1 x ≤ 1) :
    GKEK.WeakNegativeGeneratorEquationOn .forward V U γ ε u.1
      (fun x => -k * (interior A.1).indicator (fun _ => (1 : ℝ)) x * u.1 x) := by
  classical
  rcases kineticSoftTerminalBoundariesNull hd U hUlip hU0 hUconf γ ε hγ hε
      A.1 B.1 A.2 B.2 with ⟨_, _, _, _, hAae, _, _, _⟩
  let r : GKEK.Phase d → ℝ := fun x =>
    k * A.1.indicator (fun _ => (1 : ℝ)) x -
      k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * h.1 x
  let s : GKEK.Phase d → ℝ := fun x =>
    -k * (interior A.1).indicator (fun _ => (1 : ℝ)) x * u.1 x
  have hsource : (fun x => -r x) =ᵐ[volume.restrict V] s := by
    simpa [r, s] using pdeBoundaryAComplementSourceAE A.1 B.1 V hVopen hVB
      k h.1 u.1 huA hAae
  have hcomp : GKEK.HasWeakMomentumGradientOn V (fun x => 1 - h.1 x) Gu :=
    pdeBoundaryWeakGradientCongr V u.1 (fun x => 1 - h.1 x) Gu
      (Filter.Eventually.of_forall fun x => huA x) hGu
  have hzero : ∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ V →
      ∫ x in V, GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ∂volume = 0 :=
    fun φ hφ hφV => pdeBoundaryForwardAdjointIntegralZeroOn U hUlip γ ε V φ hφ hφV
  have hlocal := pdeBoundaryComplementWeakEquationOfAE V hVopen U hUlip γ ε h.1
    h.continuous hbound r s heq Gu hcomp hsource hzero
  have huEq : (fun x => 1 - h.1 x) = u.1 := funext fun x => (huA x).symm
  rw [huEq] at hlocal
  simpa [s] using hlocal

private theorem pdeBoundaryGibbsL2OnBounded {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (ε : ℝ)
    (V : Set (GKEK.Phase d)) (hVmeas : MeasurableSet V)
    (hVbounded : Bornology.IsBounded V) (z : GKEK.Phase d) (hzV : z ∈ V)
    (G : GKEK.Phase d → GKEK.Pos d)
    (hGmem : MemLp G (2 : ℝ≥0∞) (GKEK.gibbs U ε)) :
    MemLp G (2 : ℝ≥0∞) (volume.restrict V) := by
  have hUcont : Continuous U := hUlip.continuous
  have hUq : Continuous (fun x : GKEK.Phase d => U x.q) :=
    hUcont.comp (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d))
  have hp : Continuous (fun x : GKEK.Phase d => ‖x.p‖) :=
    continuous_norm.comp (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d))
  have hρcont : Continuous (GKEK.gibbsDensity U ε) := by
    change Continuous (fun x : GKEK.Phase d =>
      Real.exp (-(U x.q + ‖x.p‖ ^ 2 / 2) / ε))
    exact Real.continuous_exp.comp (hUq.add ((continuous_pow 2).comp hp |>.div_const 2)
      |>.neg.div_const ε)
  let K : Set (GKEK.Phase d) := closure V
  have hK : IsCompact K := hVbounded.isCompact_closure
  obtain ⟨x, hxK, hmin⟩ := hK.exists_isMinOn
    ⟨z, subset_closure hzV⟩ hρcont.continuousOn
  let c : ℝ≥0∞ := ENNReal.ofReal (GKEK.gibbsDensity U ε x)
  have hρx : 0 < GKEK.gibbsDensity U ε x := by
    simp [GKEK.gibbsDensity, Real.exp_pos]
  have hcp : 0 < c := by
    exact ENNReal.ofReal_pos.mpr hρx
  have hc0 : c ≠ 0 := hcp.ne'
  have hcTop : c ≠ (∞ : ℝ≥0∞) := by simp [c]
  have hcInvTop : c⁻¹ ≠ (∞ : ℝ≥0∞) := by simp [hc0]
  have hρmeas : Measurable (fun y : GKEK.Phase d =>
      ENNReal.ofReal (GKEK.gibbsDensity U ε y)) := hρcont.measurable.ennreal_ofReal
  have hρlow (y : GKEK.Phase d) (hy : y ∈ V) :
      c ≤ ENNReal.ofReal (GKEK.gibbsDensity U ε y) := by
    apply ENNReal.ofReal_le_ofReal
    exact hmin (subset_closure hy)
  have hfactor : ∀ᵐ y ∂volume.restrict V, 1 ≤ c⁻¹ *
      ENNReal.ofReal (GKEK.gibbsDensity U ε y) := by
    filter_upwards [ae_restrict_mem hVmeas] with y hy
    calc
      1 = c⁻¹ * c := by rw [ENNReal.inv_mul_cancel hc0 hcTop]
      _ ≤ c⁻¹ * ENNReal.ofReal (GKEK.gibbsDensity U ε y) := by
        gcongr
        exact hρlow y hy
  have hmeasure : volume.restrict V ≤ c⁻¹ • (GKEK.gibbs U ε).restrict V := by
    calc
      volume.restrict V = (volume.restrict V).withDensity (fun _ => 1) :=
        (withDensity_one).symm
      _ ≤ (volume.restrict V).withDensity
          (fun y => c⁻¹ * ENNReal.ofReal (GKEK.gibbsDensity U ε y)) :=
        withDensity_mono hfactor
      _ = c⁻¹ • ((volume.restrict V).withDensity
          (fun y => ENNReal.ofReal (GKEK.gibbsDensity U ε y))) := by
        rw [← withDensity_smul c⁻¹ hρmeas]
        congr 1
      _ = c⁻¹ • (GKEK.gibbs U ε).restrict V := by
        rw [show (GKEK.gibbs U ε).restrict V =
          (volume.restrict V).withDensity
            (fun y => ENNReal.ofReal (GKEK.gibbsDensity U ε y)) from by
          change (volume.withDensity
            (fun y => ENNReal.ofReal (GKEK.gibbsDensity U ε y))).restrict V = _
          exact restrict_withDensity hVmeas _]
  have hGmemV : MemLp G (2 : ℝ≥0∞) ((GKEK.gibbs U ε).restrict V) :=
    hGmem.mono_measure Measure.restrict_le_self
  exact (hGmemV.smul_measure (c := c⁻¹) hcInvTop).mono_measure hmeasure

private theorem pdeBoundaryGradPContinuousCompact {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    Continuous (fun x => GKEK.gradP (fun z => φ z.2) (0, x)) ∧
      HasCompactSupport (fun x => GKEK.gradP (fun z => φ z.2) (0, x)) := by
  let g : GKEK.Phase d → GKEK.Pos d := fun x => GKEK.gradP (fun z => φ z.2) (0, x)
  have hcoord : Continuous (fun x : GKEK.Phase d => fun i => g x i) :=
    continuous_pi fun i => by
      simpa [g, pdeBoundaryGradPCoord] using
        (pdeBoundaryMomentumPartialTest φ hφ i).1.1.continuous
  have hcont : Continuous g :=
    (PiLp.continuousLinearEquiv (2 : ℝ≥0∞) ℝ (fun _ : Fin d => ℝ)).symm.continuous.comp hcoord
  have hsupport : Function.support g ⊆ tsupport φ := by
    intro x hx
    by_contra hxφ
    have hzero : g x = 0 := by
      ext i
      rw [pdeBoundaryGradPCoord]
      exact pdeBoundaryMomentumPartial_zero_of_notMem_tsupport φ
        (hφ.1.of_le (by norm_num)) i x hxφ
    exact hx (by simp [hzero])
  exact ⟨hcont, HasCompactSupport.of_support_subset_isCompact hφ.2 hsupport⟩

private theorem pdeBoundaryTestL2OnV {d : ℕ}
    (V : Set (GKEK.Phase d)) (φ : GKEK.Phase d → ℝ)
    (hφ : GKEK.IsPhaseTest φ) :
    MemLp φ (2 : ℝ≥0∞) (volume.restrict V) ∧
      MemLp (fun x => GKEK.gradP (fun z => φ z.2) (0, x))
        (2 : ℝ≥0∞) (volume.restrict V) := by
  have hφmem : MemLp φ (2 : ℝ≥0∞) volume :=
    hφ.1.continuous.memLp_of_hasCompactSupport hφ.2
  have hg := pdeBoundaryGradPContinuousCompact φ hφ
  have hgmem : MemLp (fun x => GKEK.gradP (fun z => φ z.2) (0, x))
      (2 : ℝ≥0∞) volume := hg.1.memLp_of_hasCompactSupport hg.2
  exact ⟨hφmem.mono_measure Measure.restrict_le_self,
    hgmem.mono_measure Measure.restrict_le_self⟩

private theorem pdeBoundaryGradQContinuousCompact {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    Continuous (fun x => GKEK.gradQ (fun z => φ z.2) (0, x)) ∧
      HasCompactSupport (fun x => GKEK.gradQ (fun z => φ z.2) (0, x)) := by
  let g : GKEK.Phase d → GKEK.Pos d := fun x => GKEK.gradQ (fun z => φ z.2) (0, x)
  have hcoord : Continuous (fun x : GKEK.Phase d => fun i => g x i) :=
    continuous_pi fun i => by
      simpa [g, pdeBoundaryGradQCoord] using
        (pdeBoundaryPositionPartialTest φ hφ i).1.1.continuous
  have hcont : Continuous g :=
    (PiLp.continuousLinearEquiv (2 : ℝ≥0∞) ℝ (fun _ : Fin d => ℝ)).symm.continuous.comp hcoord
  have hsupport : Function.support g ⊆ tsupport φ := by
    intro x hx
    by_contra hxφ
    have hzero : g x = 0 := by
      ext i
      rw [pdeBoundaryGradQCoord]
      exact pdeBoundaryPositionPartial_zero_of_notMem_tsupport φ
        (hφ.1.of_le (by norm_num)) i x hxφ
    exact hx (by simp [hzero])
  exact ⟨hcont, HasCompactSupport.of_support_subset_isCompact hφ.2 hsupport⟩

private theorem pdeBoundaryLapPContinuousCompact {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    Continuous (fun x => GKEK.lapP (fun z => φ z.2) (0, x)) ∧
      HasCompactSupport (fun x => GKEK.lapP (fun z => φ z.2) (0, x)) := by
  let L : GKEK.Phase d → ℝ := fun x => GKEK.lapP (fun z => φ z.2) (0, x)
  let term (i : Fin d) (x : GKEK.Phase d) :=
    GKEK.phaseMomentumPartial (GKEK.phaseMomentumPartial φ i) i x
  have hterm (i : Fin d) : GKEK.IsPhaseTest (GKEK.phaseMomentumPartial φ i) :=
    (pdeBoundaryMomentumPartialTest φ hφ i).1
  have htermTest (i : Fin d) : GKEK.IsPhaseTest (term i) :=
    (pdeBoundaryMomentumPartialTest (GKEK.phaseMomentumPartial φ i) (hterm i) i).1
  have hsum : L = fun x => ∑ i : Fin d, term i x := by
    funext x
    exact pdeBoundaryLapP_eq_sum_partial φ (hφ.1.of_le (by norm_num)) x
  have hcont : Continuous L := by
    rw [hsum]
    exact continuous_finsetSum _ (fun i hi => (htermTest i).1.continuous)
  have hzero (x : GKEK.Phase d) (hx : x ∉ tsupport φ) : L x = 0 := by
    rw [hsum]
    apply Finset.sum_eq_zero
    intro i hi
    apply pdeBoundaryMomentumPartial_zero_of_notMem_tsupport
      (GKEK.phaseMomentumPartial φ i) ((hterm i).1.of_le (by norm_num)) i x
    intro hs
    exact hx ((pdeBoundaryMomentumPartialTest φ hφ i).2 hs)
  have hsupport : Function.support L ⊆ tsupport φ := by
    intro x hx
    by_contra hxφ
    exact hx (by simp [hzero x hxφ])
  exact ⟨hcont, HasCompactSupport.of_support_subset_isCompact hφ.2 hsupport⟩

private theorem pdeBoundaryLapPairingIBP {d : ℕ}
    (V : Set (GKEK.Phase d)) (u : GKEK.Phase d → ℝ) (hucont : Continuous u)
    (Gu : GKEK.Phase d → GKEK.Pos d)
    (hgrad : GKEK.HasWeakMomentumGradientOn V u Gu)
    (hGvol : MemLp Gu (2 : ℝ≥0∞) (volume.restrict V))
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ)
    (hφV : tsupport φ ⊆ V) :
    ∫ x in V, u x * GKEK.lapP (fun z => φ z.2) (0, x) ∂volume =
      -∫ x in V, inner ℝ (Gu x) (GKEK.gradP (fun z => φ z.2) (0, x)) ∂volume := by
  classical
  rcases hgrad with ⟨_, _, _, _, hPair⟩
  let first (i : Fin d) : GKEK.Phase d → ℝ := GKEK.phaseMomentumPartial φ i
  let second (i : Fin d) : GKEK.Phase d → ℝ := GKEK.phaseMomentumPartial (first i) i
  have hfirst (i : Fin d) : GKEK.IsPhaseTest (first i) :=
    (pdeBoundaryMomentumPartialTest φ hφ i).1
  have hsecond (i : Fin d) : GKEK.IsPhaseTest (second i) :=
    (pdeBoundaryMomentumPartialTest (first i) (hfirst i) i).1
  have hsecondSupport (i : Fin d) : tsupport (second i) ⊆ tsupport φ :=
    (pdeBoundaryMomentumPartialTest (first i) (hfirst i) i).2.trans
      (pdeBoundaryMomentumPartialTest φ hφ i).2
  have hfirstV (i : Fin d) : tsupport (first i) ⊆ V :=
    (pdeBoundaryMomentumPartialTest φ hφ i).2.trans hφV
  have hleft (i : Fin d) : Integrable (fun x => u x * second i x)
      (volume.restrict V) := by
    have hprodCont : Continuous (fun x => u x * second i x) :=
      hucont.mul (hsecond i).1.continuous
    have hprodCompact : HasCompactSupport (fun x => u x * second i x) :=
      HasCompactSupport.of_support_subset_isCompact hφ.2 (by
        intro x hx
        exact hsecondSupport i (tsupport_mul_subset_right (f := u) (g := second i)
          (subset_tsupport _ hx)))
    exact (hprodCont.integrable_of_hasCompactSupport hprodCompact).mono_measure
      Measure.restrict_le_self
  have hright (i : Fin d) : Integrable (fun x => Gu x i * first i x)
      (volume.restrict V) := by
    have hGcoord : MemLp (fun x => Gu x i) (2 : ℝ≥0∞) (volume.restrict V) := by
      have h := hGvol.continuousLinearMap_comp (PiLp.proj (𝕜 := ℝ) 2 _ i)
      simpa [Function.comp_def] using h
    have hfirstMem : MemLp (first i) (2 : ℝ≥0∞) (volume.restrict V) :=
      ((hfirst i).1.continuous.memLp_of_hasCompactSupport (hfirst i).2).mono_measure
        Measure.restrict_le_self
    exact MemLp.integrable_mul hGcoord hfirstMem
  have hleftSum : Integrable (fun x => ∑ i : Fin d, u x * second i x)
      (volume.restrict V) := by
    exact pdeBoundaryFinsetSumIntegrable (volume.restrict V) Finset.univ
      (fun i x => u x * second i x) (by intro i hi; exact hleft i)
  have hrightSum : Integrable (fun x => ∑ i : Fin d, Gu x i * first i x)
      (volume.restrict V) := by
    exact pdeBoundaryFinsetSumIntegrable (volume.restrict V) Finset.univ
      (fun i x => Gu x i * first i x) (by intro i hi; exact hright i)
  have hlap (x : GKEK.Phase d) :
      GKEK.lapP (fun z => φ z.2) (0, x) = ∑ i : Fin d, second i x := by
    exact pdeBoundaryLapP_eq_sum_partial φ (hφ.1.of_le (by norm_num)) x
  have hinner (x : GKEK.Phase d) :
      inner ℝ (Gu x) (GKEK.gradP (fun z => φ z.2) (0, x)) =
        ∑ i : Fin d, Gu x i * first i x := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i hi
    simp [first, pdeBoundaryGradPCoord]; ring
  calc
    ∫ x in V, u x * GKEK.lapP (fun z => φ z.2) (0, x) ∂volume =
        ∫ x in V, ∑ i : Fin d, u x * second i x ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [hlap x, Finset.mul_sum]
    _ = ∑ i : Fin d, ∫ x in V, u x * second i x ∂volume :=
      integral_finsetSum Finset.univ (by intro i hi; exact hleft i)
    _ = ∑ i : Fin d, -(∫ x in V, Gu x i * first i x ∂volume) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hPair (first i) (hfirst i) (hfirstV i) i
    _ = -∫ x in V, inner ℝ (Gu x)
        (GKEK.gradP (fun z => φ z.2) (0, x)) ∂volume := by
      rw [integral_congr_ae (Filter.Eventually.of_forall hinner),
        integral_finsetSum Finset.univ (by intro i hi; exact hright i)]
      simp

private theorem pdeBoundaryContinuousBoundOnCompact {α β : Type*}
    [TopologicalSpace α] [NormedAddGroup β] {K : Set α} (hK : IsCompact K)
    (f : α → β) (hf : ContinuousOn f K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro x hx
  exact (hB x hx).trans (le_max_left _ _)

private theorem pdeBoundaryContinuousCompactBound {α β : Type*}
    [TopologicalSpace α] [NormedAddGroup β] {f : α → β}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨B, hB, hBbound⟩ := pdeBoundaryContinuousBoundOnCompact
    (show IsCompact (tsupport f) by simpa [HasCompactSupport] using hfc)
    f hf.continuousOn
  refine ⟨B, hB, ?_⟩
  intro x
  by_cases hx : x ∈ tsupport f
  · exact hBbound x hx
  · have hzero : f x = 0 := by
      by_contra hn
      exact hx (subset_tsupport f (Function.mem_support.mpr hn))
    simp [hzero, hB]

private theorem pdeBoundaryHolderTwo {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f (2 : ℝ≥0∞) μ) (hg : MemLp g (2 : ℝ≥0∞) μ) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤
      Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hf
  have hg' : MemLp g (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hg
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf' hg'
  simpa [Real.sqrt_eq_rpow] using h

private theorem pdeBoundaryIntegrableBoundedOn {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} {f : α → ℝ} (hs : μ s < ⊤)
    (hf : AEStronglyMeasurable f (μ.restrict s)) (C : ℝ)
    (hbound : ∀ᵐ x ∂μ.restrict s, ‖f x‖ ≤ C) : Integrable f (μ.restrict s) :=
  IntegrableOn.of_bound hs hf C hbound

private theorem pdeBoundaryAbsProductIntegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f (2 : ℝ≥0∞) μ) (hg : MemLp g (2 : ℝ≥0∞) μ) :
    |∫ x, f x * g x ∂μ| ≤
      Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have hbound := pdeBoundaryHolderTwo hf hg
  calc
    |∫ x, f x * g x ∂μ| ≤ ∫ x, |f x * g x| ∂μ := abs_integral_le_integral_abs
    _ = ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp [Real.norm_eq_abs, abs_mul]
    _ ≤ _ := hbound

private theorem pdeBoundaryAbsInnerIntegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : α → E} (hf : MemLp f (2 : ℝ≥0∞) μ) (hg : MemLp g (2 : ℝ≥0∞) μ)
    (hinner : Integrable (fun x => inner ℝ (f x) (g x)) μ) :
    |∫ x, inner ℝ (f x) (g x) ∂μ| ≤
      Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have hnormint : Integrable (fun x => ‖f x‖ * ‖g x‖) μ :=
    MemLp.integrable_mul hf.norm hg.norm
  calc
    |∫ x, inner ℝ (f x) (g x) ∂μ| ≤
        ∫ x, |inner ℝ (f x) (g x)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by
      apply integral_mono_ae hinner.abs hnormint
      filter_upwards [] with x
      exact abs_real_inner_le_norm _ _
    _ ≤ _ := by simpa using pdeBoundaryHolderTwo hf.norm hg.norm

set_option linter.style.haveILetI false in
private theorem pdeBoundarySubsolutionDualTransportEstimate {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (γ ε k : ℝ)
    (V : Set (GKEK.Phase d)) (hVopen : IsOpen V)
    (hVbounded : Bornology.IsBounded V) (z : GKEK.Phase d) (hzV : z ∈ V)
    (u : C(GKEK.Phase d, ℝ)) (huBound : ∀ x, 0 ≤ u.1 x ∧ u.1 x ≤ 1)
    (Gu : GKEK.Phase d → GKEK.Pos d)
    (hgrad : GKEK.HasWeakMomentumGradientOn V u.1 Gu)
    (hGmem : MemLp Gu (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (source : GKEK.Phase d → ℝ) (hsourceMeas : Measurable source)
    (hsourceBound : ∀ x ∈ V, |source x| ≤ k)
    (heq : GKEK.WeakNegativeGeneratorEquationOn .forward V U γ ε u.1 source) :
    ∃ Cdual : ℝ, 0 ≤ Cdual ∧ ∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ V →
      |∫ x in V, u.1 x * inner ℝ (GKEK.Phase.p x)
        (GKEK.gradQ (fun y => φ y.2) (0, x)) ∂volume| ≤
          Cdual * Real.sqrt (∫ x in V, |φ x| ^ 2 +
            ‖GKEK.gradP (fun y => φ y.2) (0, x)‖ ^ 2 ∂volume) := by
  classical
  let μ : Measure (GKEK.Phase d) := volume.restrict V
  have hVfinite : volume V < ⊤ := hVbounded.measure_lt_top
  letI pdeBoundaryDualFiniteRestrictV : IsFiniteMeasure μ := ⟨by simpa [μ] using hVfinite⟩
  have hGvol : MemLp Gu (2 : ℝ≥0∞) μ :=
    pdeBoundaryGibbsL2OnBounded U hUlip ε V hVopen.measurableSet hVbounded z hzV Gu hGmem
  let K : Set (GKEK.Phase d) := closure V
  have hK : IsCompact K := hVbounded.isCompact_closure
  have hqcont : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
    WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
  have hpcont : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
    WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
  have hKq : IsCompact (GKEK.Phase.q '' K) := hK.image hqcont
  obtain ⟨Cf, hCf, hforce⟩ := pdeBoundaryGradientBoundOnCompact U hUlip
    (GKEK.Phase.q '' K) hKq
  obtain ⟨Cp, hCp, hpbound⟩ := pdeBoundaryContinuousBoundOnCompact hK
    GKEK.Phase.p hpcont.continuousOn
  let Dforce : ℝ := Cf + |γ| * Cp
  have hDforce : 0 ≤ Dforce := add_nonneg hCf (mul_nonneg (abs_nonneg _) hCp)
  have hVsubK : V ⊆ K := subset_closure
  have hfieldMeas : Measurable (fun x : GKEK.Phase d =>
      gradient U x.q + γ • x.p) := by
    have hgradMeas : Measurable (fun x : GKEK.Phase d => gradient U x.q) :=
      (TauCeti.measurable_gradient U).comp hqcont.measurable
    exact hgradMeas.add (hpcont.measurable.const_smul γ)
  have hfieldBound (x : GKEK.Phase d) (hx : x ∈ V) :
      ‖gradient U x.q + γ • x.p‖ ≤ Dforce := by
    have hq : x.q ∈ GKEK.Phase.q '' K := ⟨x, hVsubK hx, rfl⟩
    calc
      ‖gradient U x.q + γ • x.p‖ ≤ ‖gradient U x.q‖ + ‖γ • x.p‖ := norm_add_le _ _
      _ = ‖gradient U x.q‖ + |γ| * ‖x.p‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ Cf + |γ| * Cp := add_le_add (hforce x.q hq)
        (mul_le_mul_of_nonneg_left (hpbound x (hVsubK hx)) (abs_nonneg γ))
  have hk0 : 0 ≤ k := (abs_nonneg (source z)).trans (hsourceBound z hzV)
  let sourceConst : GKEK.Phase d → ℝ := fun _ => k
  let driftConst : GKEK.Phase d → ℝ := fun _ => Dforce
  let zeroConst : GKEK.Phase d → ℝ := fun _ => γ * (d : ℝ)
  have hsourceConst : MemLp sourceConst (2 : ℝ≥0∞) μ := by
    simpa [sourceConst] using (memLp_const k : MemLp (fun _ : GKEK.Phase d => k) 2 μ)
  have hdriftConst : MemLp driftConst (2 : ℝ≥0∞) μ := by
    simpa [driftConst] using
      (memLp_const Dforce : MemLp (fun _ : GKEK.Phase d => Dforce) 2 μ)
  have hzeroConst : MemLp zeroConst (2 : ℝ≥0∞) μ := by
    simpa [zeroConst] using
      (memLp_const (γ * (d : ℝ)) : MemLp (fun _ : GKEK.Phase d => γ * (d : ℝ)) 2 μ)
  let Csource : ℝ := Real.sqrt (∫ x, ‖sourceConst x‖ ^ 2 ∂μ)
  let Cdrift : ℝ := Real.sqrt (∫ x, ‖driftConst x‖ ^ 2 ∂μ)
  let Czero : ℝ := Real.sqrt (∫ x, ‖zeroConst x‖ ^ 2 ∂μ)
  let Cdiff : ℝ := |γ * ε| * Real.sqrt (∫ x, ‖Gu x‖ ^ 2 ∂μ)
  let Cdual : ℝ := Csource + Cdrift + Czero + Cdiff
  have hCdual : 0 ≤ Cdual := by
    dsimp [Cdual, Csource, Cdrift, Czero, Cdiff]
    positivity
  refine ⟨Cdual, hCdual, ?_⟩
  intro φ hφ hφV
  let qgrad : GKEK.Phase d → GKEK.Pos d := fun x => GKEK.gradQ (fun y => φ y.2) (0, x)
  let pgrad : GKEK.Phase d → GKEK.Pos d := fun x => GKEK.gradP (fun y => φ y.2) (0, x)
  let lap : GKEK.Phase d → ℝ := fun x => GKEK.lapP (fun y => φ y.2) (0, x)
  let qterm : GKEK.Phase d → ℝ := fun x => inner ℝ x.p (qgrad x)
  let fterm : GKEK.Phase d → ℝ := fun x => inner ℝ (gradient U x.q + γ • x.p) (pgrad x)
  let adj : GKEK.Phase d → ℝ := fun x => GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x
  let adjpair : GKEK.Phase d → ℝ := fun x => u.1 x * (-adj x)
  let transport : GKEK.Phase d → ℝ := fun x => u.1 x * qterm x
  let drift : GKEK.Phase d → ℝ := fun x => u.1 x * fterm x
  let zeroth : GKEK.Phase d → ℝ := fun x => γ * (d : ℝ) * (u.1 x * φ x)
  let diffusion : GKEK.Phase d → ℝ := fun x => (γ * ε) * (u.1 x * lap x)
  let sourcePair : GKEK.Phase d → ℝ := fun x => source x * φ x
  have hqtest := pdeBoundaryGradQContinuousCompact φ hφ
  have hptest := pdeBoundaryGradPContinuousCompact φ hφ
  have hltest := pdeBoundaryLapPContinuousCompact φ hφ
  have hφbound := pdeBoundaryContinuousCompactBound hφ.1.continuous hφ.2
  have hqbound := pdeBoundaryContinuousCompactBound hqtest.1 hqtest.2
  have hpgradbound := pdeBoundaryContinuousCompactBound hptest.1 hptest.2
  have hlbound := pdeBoundaryContinuousCompactBound hltest.1 hltest.2
  have htest := pdeBoundaryTestL2OnV V φ hφ
  rcases hφbound with ⟨Cφ, hCφ, hφall⟩
  rcases hqbound with ⟨Cq, hCq, hqall⟩
  rcases hpgradbound with ⟨Cpg, hCpg, hpgall⟩
  rcases hlbound with ⟨Clap, hClap, hlall⟩
  have hqmeas : Measurable qgrad := hqtest.1.measurable
  have hpgmeas : Measurable pgrad := hptest.1.measurable
  have hlmeas : Measurable lap := hltest.1.measurable
  have hqtermMeas : Measurable qterm := by
    exact continuous_inner.measurable.comp
      (hpcont.measurable.prodMk hqmeas)
  have hftermMeas : Measurable fterm := by
    exact continuous_inner.measurable.comp (hfieldMeas.prodMk hpgmeas)
  have htransportMeas : Measurable transport := by
    exact u.continuous.measurable.mul hqtermMeas
  have hdriftMeas : Measurable drift := u.continuous.measurable.mul hftermMeas
  have hzeroMeas : Measurable zeroth := by
    dsimp [zeroth]
    exact (u.continuous.measurable.mul hφ.1.continuous.measurable).const_mul _
  have hdiffMeas : Measurable diffusion := by
    dsimp [diffusion]
    exact (u.continuous.measurable.mul hlmeas).const_mul _
  have hsourcePairMeas : Measurable sourcePair := hsourceMeas.mul hφ.1.continuous.measurable
  have huabs (x : GKEK.Phase d) : |u.1 x| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(huBound x).1], (huBound x).2⟩
  have hφabs (x : GKEK.Phase d) : |φ x| ≤ Cφ := by
    simpa [Real.norm_eq_abs] using hφall x
  have hlabs (x : GKEK.Phase d) : |lap x| ≤ Clap := by
    simpa [Real.norm_eq_abs] using hlall x
  have hqabs (x : GKEK.Phase d) (hx : x ∈ V) : |qterm x| ≤ Cp * Cq := by
    calc
      |qterm x| ≤ ‖x.p‖ * ‖qgrad x‖ := abs_real_inner_le_norm _ _
      _ ≤ Cp * Cq := mul_le_mul (hpbound x (hVsubK hx))
        (hqall x) (norm_nonneg _) hCp
  have hfabs (x : GKEK.Phase d) (hx : x ∈ V) :
      |fterm x| ≤ Dforce * ‖pgrad x‖ := by
    calc
      |fterm x| ≤ ‖gradient U x.q + γ • x.p‖ * ‖pgrad x‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ Dforce * ‖pgrad x‖ := mul_le_mul (hfieldBound x hx) le_rfl
        (norm_nonneg _) hDforce
  have hfabsCompact (x : GKEK.Phase d) (hx : x ∈ V) :
      |fterm x| ≤ Dforce * Cpg := by
    exact (hfabs x hx).trans (mul_le_mul_of_nonneg_left (hpgall x) hDforce)
  have htransportBound (x : GKEK.Phase d) (hx : x ∈ V) :
      ‖transport x‖ ≤ Cp * Cq := by
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |u.1 x| * |qterm x| ≤ 1 * (Cp * Cq) :=
        mul_le_mul (huabs x) (hqabs x hx) (abs_nonneg _) (by positivity)
      _ = Cp * Cq := one_mul _
  have hdriftBound (x : GKEK.Phase d) (hx : x ∈ V) :
      ‖drift x‖ ≤ Dforce * Cpg := by
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |u.1 x| * |fterm x| ≤ 1 * (Dforce * Cpg) :=
        mul_le_mul (huabs x) (hfabsCompact x hx) (abs_nonneg _) (by positivity)
      _ = Dforce * Cpg := one_mul _
  have hzeroBound (x : GKEK.Phase d) (hx : x ∈ V) :
      ‖zeroth x‖ ≤ ‖γ * (d : ℝ)‖ * Cφ := by
    change ‖γ * (d : ℝ) * (u.1 x * φ x)‖ ≤ ‖γ * (d : ℝ)‖ * Cφ
    calc
      ‖γ * (d : ℝ) * (u.1 x * φ x)‖ =
          ‖γ * (d : ℝ)‖ * (‖u.1 x‖ * ‖φ x‖) := by simp only [norm_mul]
      _ ≤ ‖γ * (d : ℝ)‖ * (1 * Cφ) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (by simpa [Real.norm_eq_abs] using huabs x)
            (by simpa [Real.norm_eq_abs] using hφabs x) (norm_nonneg _) (by positivity))
          (norm_nonneg _)
      _ = ‖γ * (d : ℝ)‖ * Cφ := by ring
  have hdiffBound (x : GKEK.Phase d) (hx : x ∈ V) :
      ‖diffusion x‖ ≤ ‖γ * ε‖ * Clap := by
    change ‖(γ * ε) * (u.1 x * lap x)‖ ≤ ‖γ * ε‖ * Clap
    calc
      ‖(γ * ε) * (u.1 x * lap x)‖ =
          ‖γ * ε‖ * (‖u.1 x‖ * ‖lap x‖) := by simp only [norm_mul]
      _ ≤ ‖γ * ε‖ * (1 * Clap) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (by simpa [Real.norm_eq_abs] using huabs x)
            (by simpa [Real.norm_eq_abs] using hlabs x) (norm_nonneg _) (by positivity))
          (norm_nonneg _)
      _ = ‖γ * ε‖ * Clap := by ring
  have hsourcePairBound (x : GKEK.Phase d) (hx : x ∈ V) :
      ‖sourcePair x‖ ≤ k * Cφ := by
    rw [Real.norm_eq_abs]
    calc
      |source x * φ x| = |source x| * |φ x| := abs_mul _ _
      _ ≤ k * Cφ := mul_le_mul (hsourceBound x hx) (hφabs x) (abs_nonneg _) hk0
  have htransportBoundAE : ∀ᵐ x ∂μ, ‖transport x‖ ≤ Cp * Cq := by
    filter_upwards [ae_restrict_mem hVopen.measurableSet] with x hx
    exact htransportBound x hx
  have hdriftBoundAE : ∀ᵐ x ∂μ, ‖drift x‖ ≤ Dforce * Cpg := by
    filter_upwards [ae_restrict_mem hVopen.measurableSet] with x hx
    exact hdriftBound x hx
  have hzeroBoundAE : ∀ᵐ x ∂μ, ‖zeroth x‖ ≤ ‖γ * (d : ℝ)‖ * Cφ := by
    filter_upwards [ae_restrict_mem hVopen.measurableSet] with x hx
    exact hzeroBound x hx
  have hdiffBoundAE : ∀ᵐ x ∂μ, ‖diffusion x‖ ≤ ‖γ * ε‖ * Clap := by
    filter_upwards [ae_restrict_mem hVopen.measurableSet] with x hx
    exact hdiffBound x hx
  have hsourcePairBoundAE : ∀ᵐ x ∂μ, ‖sourcePair x‖ ≤ k * Cφ := by
    filter_upwards [ae_restrict_mem hVopen.measurableSet] with x hx
    exact hsourcePairBound x hx
  have htransportInt : Integrable transport μ :=
    pdeBoundaryIntegrableBoundedOn hVfinite htransportMeas.aestronglyMeasurable
      (Cp * Cq) htransportBoundAE
  have hdriftInt : Integrable drift μ :=
    pdeBoundaryIntegrableBoundedOn hVfinite hdriftMeas.aestronglyMeasurable
      (Dforce * Cpg) hdriftBoundAE
  have hzeroInt : Integrable zeroth μ :=
    pdeBoundaryIntegrableBoundedOn hVfinite hzeroMeas.aestronglyMeasurable
      (‖γ * (d : ℝ)‖ * Cφ) hzeroBoundAE
  have hdiffInt : Integrable diffusion μ :=
    pdeBoundaryIntegrableBoundedOn hVfinite hdiffMeas.aestronglyMeasurable
      (‖γ * ε‖ * Clap) hdiffBoundAE
  have hsourcePairInt : Integrable sourcePair μ :=
    pdeBoundaryIntegrableBoundedOn hVfinite hsourcePairMeas.aestronglyMeasurable
      (k * Cφ) hsourcePairBoundAE
  have hadjFormula (x : GKEK.Phase d) :
      adj x = -qterm x + fterm x + γ * (d : ℝ) * φ x +
        (γ * ε) * lap x := by
    simp [adj, qterm, fterm, GKEK.phaseLebesgueAdjointFor,
      GKEK.spatialLebesgueAdjointFor, GKEK.spatialLebesgueAdjoint,
      qgrad, pgrad, lap]
  have hadjpairEq (x : GKEK.Phase d) :
      adjpair x = transport x - drift x - zeroth x - diffusion x := by
    dsimp [adjpair, transport, drift, zeroth, diffusion, qterm, fterm]
    rw [hadjFormula x]
    ring
  have hadjpairInt : Integrable adjpair μ := by
    have h := ((htransportInt.sub hdriftInt).sub hzeroInt).sub hdiffInt
    exact h.congr (Filter.Eventually.of_forall fun x => (hadjpairEq x).symm)
  have htransportSplit (x : GKEK.Phase d) :
      transport x = ((adjpair x + drift x) + zeroth x) + diffusion x := by
    rw [hadjpairEq x]
    ring
  have hweak := heq.2.2.2 φ hφ hφV
  have hweakμ : ∫ x, adjpair x ∂μ = ∫ x, sourcePair x ∂μ := by
    simpa [μ, adjpair, adj, sourcePair] using hweak
  have hpairSumInt : Integrable (fun x => adjpair x + drift x) μ := hadjpairInt.add hdriftInt
  have hpairSum2Int : Integrable (fun x => (adjpair x + drift x) + zeroth x) μ :=
    hpairSumInt.add hzeroInt
  have htransportIdentity :
      ∫ x, transport x ∂μ =
        ((∫ x, sourcePair x ∂μ + ∫ x, drift x ∂μ) +
          ∫ x, zeroth x ∂μ) + ∫ x, diffusion x ∂μ := by
    calc
      ∫ x, transport x ∂μ =
          ∫ x, ((adjpair x + drift x) + zeroth x) + diffusion x ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with x
        exact htransportSplit x
      _ = (∫ x, (adjpair x + drift x) + zeroth x ∂μ) +
            ∫ x, diffusion x ∂μ := integral_add hpairSum2Int hdiffInt
      _ = ((∫ x, adjpair x + drift x ∂μ) +
            ∫ x, zeroth x ∂μ) + ∫ x, diffusion x ∂μ := by
        rw [integral_add hpairSumInt hzeroInt]
      _ = ((∫ x, adjpair x ∂μ + ∫ x, drift x ∂μ) +
            ∫ x, zeroth x ∂μ) + ∫ x, diffusion x ∂μ := by
        rw [integral_add hadjpairInt hdriftInt]
      _ = _ := by rw [hweakμ]
  have hLapPair := pdeBoundaryLapPairingIBP V u.1 u.continuous Gu hgrad hGvol φ hφ hφV
  have hLapPairμ :
      ∫ x, u.1 x * lap x ∂μ = -∫ x, inner ℝ (Gu x) (pgrad x) ∂μ := by
    simpa [μ, lap, pgrad] using hLapPair
  have hInnerAESM : AEStronglyMeasurable
      (fun x => inner ℝ (Gu x) (pgrad x)) μ :=
    hGvol.aestronglyMeasurable.inner htest.2.aestronglyMeasurable
  have hNormProdInt : Integrable (fun x => ‖Gu x‖ * ‖pgrad x‖) μ :=
    MemLp.integrable_mul hGvol.norm htest.2.norm
  have hInnerInt : Integrable (fun x => inner ℝ (Gu x) (pgrad x)) μ := by
    apply Integrable.mono' hNormProdInt hInnerAESM
    filter_upwards [] with x
    exact norm_inner_le_norm _ _
  have hInnerBound := pdeBoundaryAbsInnerIntegral hGvol htest.2 hInnerInt
  have hDiffIntegral :
      ∫ x, diffusion x ∂μ = -(γ * ε) * ∫ x, inner ℝ (Gu x) (pgrad x) ∂μ := by
    calc
      ∫ x, diffusion x ∂μ = (γ * ε) * ∫ x, u.1 x * lap x ∂μ := by
        simp [diffusion, integral_const_mul]
      _ = _ := by rw [hLapPairμ]; ring
  have htestAInt : Integrable (fun x => ‖φ x‖ ^ 2) μ := by
    simpa [Real.norm_eq_abs] using htest.1.integrable_sq
  have htestBInt : Integrable (fun x => ‖pgrad x‖ ^ 2) μ := by
    simpa [Real.rpow_natCast] using
      htest.2.integrable_norm_rpow (by norm_num) (by norm_num)
  let a : ℝ := ∫ x, ‖φ x‖ ^ 2 ∂μ
  let b : ℝ := ∫ x, ‖pgrad x‖ ^ 2 ∂μ
  have ha : 0 ≤ a := by
    dsimp [a]
    exact integral_nonneg (fun x => sq_nonneg ‖φ x‖)
  have hb : 0 ≤ b := by
    dsimp [b]
    exact integral_nonneg (fun x => sq_nonneg ‖pgrad x‖)
  have htestSum :
      ∫ x, |φ x| ^ 2 + ‖pgrad x‖ ^ 2 ∂μ = a + b := by
    calc
      ∫ x, |φ x| ^ 2 + ‖pgrad x‖ ^ 2 ∂μ =
          ∫ x, ‖φ x‖ ^ 2 + ‖pgrad x‖ ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with x
        simp [Real.norm_eq_abs]
      _ = a + b := by
        simp only [a, b]
        exact integral_add htestAInt htestBInt
  have hrootA : Real.sqrt a ≤ Real.sqrt (a + b) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right hb)
  have hrootB : Real.sqrt b ≤ Real.sqrt (a + b) := by
    rw [add_comm]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right ha)
  have hsourceAbs : |∫ x, sourcePair x ∂μ| ≤ Csource * Real.sqrt a := by
    have hdomInt : Integrable (fun x => ‖sourceConst x‖ * ‖φ x‖) μ :=
      MemLp.integrable_mul hsourceConst.norm htest.1.norm
    have hdom : ∀ᵐ x ∂μ, |sourcePair x| ≤ ‖sourceConst x‖ * ‖φ x‖ := by
      filter_upwards [ae_restrict_mem hVopen.measurableSet] with x hx
      change |source x * φ x| ≤ ‖k‖ * ‖φ x‖
      rw [Real.norm_eq_abs, abs_of_nonneg hk0, abs_mul]
      exact mul_le_mul_of_nonneg_right (hsourceBound x hx) (abs_nonneg _)
    calc
      |∫ x, sourcePair x ∂μ| ≤ ∫ x, |sourcePair x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, ‖sourceConst x‖ * ‖φ x‖ ∂μ := integral_mono_ae hsourcePairInt.abs hdomInt hdom
      _ ≤ _ := by
        simpa [Csource, a, sourceConst] using pdeBoundaryHolderTwo hsourceConst htest.1
  have hdriftAbs : |∫ x, drift x ∂μ| ≤ Cdrift * Real.sqrt b := by
    have hdomInt : Integrable (fun x => ‖driftConst x‖ * ‖pgrad x‖) μ :=
      MemLp.integrable_mul hdriftConst.norm htest.2.norm
    have hdom : ∀ᵐ x ∂μ, |drift x| ≤ ‖driftConst x‖ * ‖pgrad x‖ := by
      filter_upwards [ae_restrict_mem hVopen.measurableSet] with x hx
      change |u.1 x * fterm x| ≤ ‖Dforce‖ * ‖pgrad x‖
      rw [Real.norm_eq_abs, abs_of_nonneg hDforce, abs_mul]
      calc
        |u.1 x| * |fterm x| ≤ 1 * (Dforce * ‖pgrad x‖) :=
          mul_le_mul (huabs x) (hfabs x hx) (abs_nonneg _) (by positivity)
        _ = Dforce * ‖pgrad x‖ := one_mul _
    calc
      |∫ x, drift x ∂μ| ≤ ∫ x, |drift x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, ‖driftConst x‖ * ‖pgrad x‖ ∂μ := integral_mono_ae hdriftInt.abs hdomInt hdom
      _ ≤ _ := by
        simpa [Cdrift, b, driftConst] using
          pdeBoundaryHolderTwo hdriftConst htest.2.norm
  have hzeroAbs : |∫ x, zeroth x ∂μ| ≤ Czero * Real.sqrt a := by
    have hdomInt : Integrable (fun x => ‖zeroConst x‖ * ‖φ x‖) μ :=
      MemLp.integrable_mul hzeroConst.norm htest.1.norm
    have hdom : ∀ᵐ x ∂μ, |zeroth x| ≤ ‖zeroConst x‖ * ‖φ x‖ := by
      filter_upwards [ae_restrict_mem hVopen.measurableSet] with x hx
      change ‖γ * (d : ℝ) * (u.1 x * φ x)‖ ≤ ‖γ * (d : ℝ)‖ * ‖φ x‖
      calc
        ‖γ * (d : ℝ) * (u.1 x * φ x)‖ =
            ‖γ * (d : ℝ)‖ * (‖u.1 x‖ * ‖φ x‖) := by simp only [norm_mul]
        _ ≤ ‖γ * (d : ℝ)‖ * (1 * ‖φ x‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (by simpa [Real.norm_eq_abs] using huabs x) le_rfl
              (norm_nonneg _) (by positivity)) (norm_nonneg _)
        _ = ‖γ * (d : ℝ)‖ * ‖φ x‖ := by ring
    calc
      |∫ x, zeroth x ∂μ| ≤ ∫ x, |zeroth x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, ‖zeroConst x‖ * ‖φ x‖ ∂μ := integral_mono_ae hzeroInt.abs hdomInt hdom
      _ ≤ _ := by simpa [Czero, a, zeroConst] using pdeBoundaryHolderTwo hzeroConst htest.1
  have hdiffAbs : |∫ x, diffusion x ∂μ| ≤ Cdiff * Real.sqrt b := by
    rw [hDiffIntegral, abs_mul, abs_neg]
    calc
      |γ * ε| * |∫ x, inner ℝ (Gu x) (pgrad x) ∂μ| ≤
          |γ * ε| * (Real.sqrt (∫ x, ‖Gu x‖ ^ 2 ∂μ) * Real.sqrt b) :=
        mul_le_mul_of_nonneg_left hInnerBound (abs_nonneg _)
      _ = Cdiff * Real.sqrt b := by simp [Cdiff, b]; ring
  have htargetTest :
      Real.sqrt (∫ x in V, |φ x| ^ 2 + ‖pgrad x‖ ^ 2 ∂volume) =
        Real.sqrt (a + b) := by
    rw [show (∫ x in V, |φ x| ^ 2 + ‖pgrad x‖ ^ 2 ∂volume) = a + b by
      simpa [μ] using htestSum]
  have hfinal :
      |∫ x, transport x ∂μ| ≤ Cdual * Real.sqrt (a + b) := by
    calc
      |∫ x, transport x ∂μ| ≤
          |∫ x, sourcePair x ∂μ| + |∫ x, drift x ∂μ| +
            |∫ x, zeroth x ∂μ| + |∫ x, diffusion x ∂μ| := by
        rw [htransportIdentity]
        calc
          |((∫ x, sourcePair x ∂μ + ∫ x, drift x ∂μ) +
              ∫ x, zeroth x ∂μ) + ∫ x, diffusion x ∂μ| ≤
              |(∫ x, sourcePair x ∂μ + ∫ x, drift x ∂μ) +
                ∫ x, zeroth x ∂μ| + |∫ x, diffusion x ∂μ| := abs_add_le _ _
          _ ≤ (|(∫ x, sourcePair x ∂μ) + ∫ x, drift x ∂μ| +
                |∫ x, zeroth x ∂μ|) + |∫ x, diffusion x ∂μ| := by
            gcongr
            exact abs_add_le _ _
          _ ≤ (|∫ x, sourcePair x ∂μ| + |∫ x, drift x ∂μ| +
                |∫ x, zeroth x ∂μ|) + |∫ x, diffusion x ∂μ| := by
            gcongr
            exact abs_add_le _ _
          _ = _ := by ring
      _ ≤ Csource * Real.sqrt a + Cdrift * Real.sqrt b +
          Czero * Real.sqrt a + Cdiff * Real.sqrt b := by
        linarith [hsourceAbs, hdriftAbs, hzeroAbs, hdiffAbs]
      _ ≤ Cdual * Real.sqrt (a + b) := by
        dsimp [Cdual]
        have hCsource0 : 0 ≤ Csource := Real.sqrt_nonneg _
        have hCdrift0 : 0 ≤ Cdrift := Real.sqrt_nonneg _
        have hCzero0 : 0 ≤ Czero := Real.sqrt_nonneg _
        have hCdiff0 : 0 ≤ Cdiff := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
        have hAcoeff : Csource * Real.sqrt a + Czero * Real.sqrt a ≤
            (Csource + Czero) * Real.sqrt (a + b) := by
          calc
            Csource * Real.sqrt a + Czero * Real.sqrt a =
                (Csource + Czero) * Real.sqrt a := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hrootA (add_nonneg hCsource0 hCzero0)
        have hBcoeff : Cdrift * Real.sqrt b + Cdiff * Real.sqrt b ≤
            (Cdrift + Cdiff) * Real.sqrt (a + b) := by
          calc
            Cdrift * Real.sqrt b + Cdiff * Real.sqrt b =
                (Cdrift + Cdiff) * Real.sqrt b := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hrootB (add_nonneg hCdrift0 hCdiff0)
        calc
          Csource * Real.sqrt a + Cdrift * Real.sqrt b +
              Czero * Real.sqrt a + Cdiff * Real.sqrt b =
              (Csource * Real.sqrt a + Czero * Real.sqrt a) +
                (Cdrift * Real.sqrt b + Cdiff * Real.sqrt b) := by ring
          _ ≤ (Csource + Czero) * Real.sqrt (a + b) +
                (Cdrift + Cdiff) * Real.sqrt (a + b) := add_le_add hAcoeff hBcoeff
          _ = (Csource + Cdrift + Czero + Cdiff) * Real.sqrt (a + b) := by ring
  rw [← htargetTest] at hfinal
  simpa [μ, transport, qterm, qgrad] using hfinal

/-- The B-terminal case of equation (ca:eq:pde-boundary-subsolutions). Localize the stationary
equation when the neighborhood misses terminal A. -/
theorem pdeBoundarySubsolutionBWeakEquation {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε k : ℝ)
    (A B V : Set (GKEK.Phase d)) (hVopen : IsOpen V) (hVA : Disjoint V A)
    (h : GKEK.Phase d → ℝ) (u : GKEK.Phase d → ℝ)
    (hu : ∀ x, u x = h x)
    (heq : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε h
      (fun x => k * A.indicator (fun _ => (1 : ℝ)) x -
        k * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x * h x)) :
    GKEK.WeakNegativeGeneratorEquationOn .forward V U γ ε u
      (fun x => -k * (interior B).indicator (fun _ => (1 : ℝ)) x * u x) := by
  classical
  let r : GKEK.Phase d → ℝ := fun x =>
    k * A.indicator (fun _ => (1 : ℝ)) x -
      k * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x * h x
  let s : GKEK.Phase d → ℝ := fun x =>
    -k * (interior B).indicator (fun _ => (1 : ℝ)) x * u x
  have hsource : r =ᵐ[volume.restrict V] s := by
    filter_upwards [ae_restrict_mem hVopen.measurableSet] with x hxV
    have hxA : x ∉ A := by
      intro hx
      exact (Set.disjoint_left.mp hVA) hxV hx
    have hxInteriorA : x ∉ interior A := by
      intro hx
      exact hxA (interior_subset hx)
    by_cases hxB : x ∈ interior B
    · have hxUnion : x ∈ interior A ∪ interior B := Or.inr hxB
      change k * A.indicator (fun _ => (1 : ℝ)) x -
          k * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x * h x =
        -k * (interior B).indicator (fun _ => (1 : ℝ)) x * u x
      rw [Set.indicator_of_notMem hxA, Set.indicator_of_mem hxUnion,
        Set.indicator_of_mem hxB]
      rw [hu x]
      ring
    · have hxUnion : x ∉ interior A ∪ interior B := by
        rintro (hx | hx)
        · exact hxInteriorA hx
        · exact hxB hx
      change k * A.indicator (fun _ => (1 : ℝ)) x -
          k * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x * h x =
        -k * (interior B).indicator (fun _ => (1 : ℝ)) x * u x
      rw [Set.indicator_of_notMem hxA, Set.indicator_of_notMem hxUnion,
        Set.indicator_of_notMem hxB]
      simp
  have hlocal := pdeBoundaryRestrictWeakEquationOfAE V hVopen U γ ε u h r s
    (Filter.Eventually.of_forall hu) heq hsource
  simpa [s] using hlocal

private theorem pdeBoundarySubsolutionGradientEnergy {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU0 : ∀ q, 0 ≤ U q) (γ ε k Cε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hk : 0 < k)
    (A B : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (D : Set (GKEK.Phase d)) (hD : D = A.1 ∨ D = B.1)
    (h : C(GKEK.Phase d, ℝ)) (u : C(GKEK.Phase d, ℝ))
    (huA : D = A.1 → ∀ x, u.1 x = 1 - h.1 x)
    (huB : D = B.1 → ∀ x, u.1 x = h.1 x)
    (G : GKEK.Phase d → GKEK.Pos d)
    (hGmem : MemLp G (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (henergy : GKEK.kineticEnergy U γ ε G +
      k * (∫ x in A.1, (1 - h.1 x) ^ 2 ∂GKEK.gibbs U ε) +
      k * (∫ x in B.1, (h.1 x) ^ 2 ∂GKEK.gibbs U ε) ≤ Cε)
    (hbound : ∀ x, 0 ≤ h.1 x ∧ h.1 x ≤ 1) :
    (∀ x, 0 ≤ u.1 x ∧ u.1 x ≤ 1) ∧
      ∫ x in D, (u.1 x) ^ 2 ∂GKEK.gibbs U ε ≤ Cε / k := by
  classical
  have hGibbsLeVolume : GKEK.gibbs U ε ≤ volume := by
    change volume.withDensity (fun x =>
      ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤ volume
    calc
      _ ≤ volume.withDensity (fun _ : GKEK.Phase d => (1 : ℝ≥0∞)) := by
        apply withDensity_mono
        filter_upwards [] with x
        apply ENNReal.ofReal_le_one.mpr
        rw [Real.exp_le_one_iff]
        have hham : 0 ≤ GKEK.ham U x := by
          rw [GKEK.ham]
          exact add_nonneg (hU0 x.q) (by positivity)
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
      _ = volume := by simp
  have hAcompact : IsCompact A.1 := by
    rcases A.2 with ⟨Ω, hΩ, hAeq⟩
    rw [hAeq]
    exact hΩ.1.isCompact_closure
  have hBcompact : IsCompact B.1 := by
    rcases B.2 with ⟨Ω, hΩ, hBeq⟩
    rw [hBeq]
    exact hΩ.1.isCompact_closure
  have hGsqInt : Integrable (fun x => ‖G x‖ ^ 2) (GKEK.gibbs U ε) :=
    hGmem.integrable_norm_pow (p := 2) (by norm_num)
  have hzeroGibbs : Integrable (fun _ : GKEK.Phase d => (0 : ℝ))
      (GKEK.gibbs U ε) := by
    change Integrable (0 : GKEK.Phase d → ℝ) (GKEK.gibbs U ε)
    exact integrable_zero (GKEK.Phase d) ℝ (GKEK.gibbs U ε)
  have hGsqNonneg : 0 ≤ ∫ x, ‖G x‖ ^ 2 ∂GKEK.gibbs U ε := by
    calc
      0 = ∫ x, (0 : ℝ) ∂GKEK.gibbs U ε := by simp
      _ ≤ ∫ x, ‖G x‖ ^ 2 ∂GKEK.gibbs U ε :=
        integral_mono_ae hzeroGibbs hGsqInt
          (Filter.Eventually.of_forall fun x => sq_nonneg ‖G x‖)
  have hkinetic : 0 ≤ GKEK.kineticEnergy U γ ε G := by
    unfold GKEK.kineticEnergy
    exact mul_nonneg (mul_nonneg hγ.le hε.le) hGsqNonneg
  have hAmeasure : GKEK.gibbs U ε A.1 < ⊤ :=
    (hGibbsLeVolume A.1).trans_lt hAcompact.measure_lt_top
  have hBmeasure : GKEK.gibbs U ε B.1 < ⊤ :=
    (hGibbsLeVolume B.1).trans_lt hBcompact.measure_lt_top
  have hAfuncont : Continuous (fun x => (1 - h.1 x) ^ 2) :=
    (continuous_const.sub h.continuous).pow 2
  have hBfuncont : Continuous (fun x => (h.1 x) ^ 2) := h.continuous.pow 2
  have hApenInt : Integrable (fun x => (1 - h.1 x) ^ 2)
      ((GKEK.gibbs U ε).restrict A.1) :=
    hAfuncont.continuousOn.integrableOn_of_subset_isCompact hAcompact
      hAcompact.measurableSet subset_rfl (ne_of_lt hAmeasure)
  have hBpenInt : Integrable (fun x => (h.1 x) ^ 2)
      ((GKEK.gibbs U ε).restrict B.1) :=
    hBfuncont.continuousOn.integrableOn_of_subset_isCompact hBcompact
      hBcompact.measurableSet subset_rfl (ne_of_lt hBmeasure)
  have hzeroA : Integrable (fun _ : GKEK.Phase d => (0 : ℝ))
      ((GKEK.gibbs U ε).restrict A.1) := by
    change Integrable (0 : GKEK.Phase d → ℝ) ((GKEK.gibbs U ε).restrict A.1)
    exact integrable_zero (GKEK.Phase d) ℝ ((GKEK.gibbs U ε).restrict A.1)
  have hzeroB : Integrable (fun _ : GKEK.Phase d => (0 : ℝ))
      ((GKEK.gibbs U ε).restrict B.1) := by
    change Integrable (0 : GKEK.Phase d → ℝ) ((GKEK.gibbs U ε).restrict B.1)
    exact integrable_zero (GKEK.Phase d) ℝ ((GKEK.gibbs U ε).restrict B.1)
  have hpenA : 0 ≤ ∫ x in A.1, (1 - h.1 x) ^ 2 ∂GKEK.gibbs U ε := by
    calc
      0 = ∫ x, (0 : ℝ) ∂(GKEK.gibbs U ε).restrict A.1 := by simp
      _ ≤ ∫ x, (1 - h.1 x) ^ 2 ∂(GKEK.gibbs U ε).restrict A.1 :=
        integral_mono_ae hzeroA hApenInt
          (Filter.Eventually.of_forall fun x => sq_nonneg (1 - h.1 x))
  have hpenB : 0 ≤ ∫ x in B.1, (h.1 x) ^ 2 ∂GKEK.gibbs U ε := by
    calc
      0 = ∫ x, (0 : ℝ) ∂(GKEK.gibbs U ε).restrict B.1 := by simp
      _ ≤ ∫ x, (h.1 x) ^ 2 ∂(GKEK.gibbs U ε).restrict B.1 :=
        integral_mono_ae hzeroB hBpenInt
          (Filter.Eventually.of_forall fun x => sq_nonneg (h.1 x))
  rcases hD with hDA | hDB
  · have hpoint : ∀ x, 0 ≤ u.1 x ∧ u.1 x ≤ 1 := by
      intro x
      rw [huA hDA x]
      exact ⟨by linarith [(hbound x).2], by linarith [(hbound x).1]⟩
    have hInt : (∫ x in D, (u.1 x) ^ 2 ∂GKEK.gibbs U ε) =
        ∫ x in A.1, (1 - h.1 x) ^ 2 ∂GKEK.gibbs U ε := by
      rw [hDA]
      apply integral_congr_ae
      filter_upwards [] with x
      rw [huA hDA x]
    have hboundA : (∫ x in D, (u.1 x) ^ 2 ∂GKEK.gibbs U ε) ≤ Cε / k := by
      rw [hInt]
      apply (le_div_iff₀ hk).2
      nlinarith [henergy, hkinetic, hpenA, hpenB]
    exact ⟨hpoint, hboundA⟩
  · have hpoint : ∀ x, 0 ≤ u.1 x ∧ u.1 x ≤ 1 := by
      intro x
      rw [huB hDB x]
      exact hbound x
    have hInt : (∫ x in D, (u.1 x) ^ 2 ∂GKEK.gibbs U ε) =
        ∫ x in B.1, (h.1 x) ^ 2 ∂GKEK.gibbs U ε := by
      rw [hDB]
      apply integral_congr_ae
      filter_upwards [] with x
      rw [huB hDB x]
    have hboundB : (∫ x in D, (u.1 x) ^ 2 ∂GKEK.gibbs U ε) ≤ Cε / k := by
      rw [hInt]
      apply (le_div_iff₀ hk).2
      nlinarith [henergy, hkinetic, hpenA, hpenB]
    exact ⟨hpoint, hboundB⟩

set_option linter.style.haveILetI false in
/-- Companion export for equation (ca:eq:pde-boundary-subsolutions). It also records volume `L²(V)`
for the same local gradient witness. -/
theorem pdeBoundarySubsolutionsWithVolumeGradient {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε k Cε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hk : 0 < k) (_hCε : 0 ≤ Cε)
    (qa qb : GKEK.Pos d) (lam θA θB rA rB : ℝ)
    (_hθA : 0 < θA) (_hθB : 0 < θB) (_hrA : 0 < rA) (_hrB : 0 < rB)
    (A B : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (_hA : A.1 = GKEK.tiltedEllipsoid qa θA rA)
    (_hB : B.1 = GKEK.tiltedEllipsoid qb θB rB)
    (_hAterm : GKEK.IsTerminal U lam qa A.1)
    (_hBterm : GKEK.IsTerminal U lam qb B.1) (_hqab : qa ≠ qb)
    (hAB : Disjoint A.1 B.1) (D : Set (GKEK.Phase d))
    (hD : D = A.1 ∨ D = B.1) (z : GKEK.Phase d) (_hz : z ∈ frontier D)
    (V : Set (GKEK.Phase d)) (hVopen : IsOpen V)
    (hVbounded : Bornology.IsBounded V) (hzV : z ∈ V)
    (hVA : D = A.1 → Disjoint V B.1) (hVB : D = B.1 → Disjoint V A.1)
    (h : C(GKEK.Phase d, ℝ)) (u : C(GKEK.Phase d, ℝ))
    (huA : D = A.1 → ∀ x, u.1 x = 1 - h.1 x)
    (huB : D = B.1 → ∀ x, u.1 x = h.1 x)
    (G : GKEK.Phase d → GKEK.Pos d)
    (hgrad : GKEK.HasWeakMomentumGradientOn Set.univ h.1 G)
    (hGmem : MemLp G (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (heq : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε h.1
      (fun x => k * A.1.indicator (fun _ => (1 : ℝ)) x -
        k * (interior (A.1 ∪ B.1)).indicator (fun _ => (1 : ℝ)) x * h.1 x))
    (henergy : GKEK.kineticEnergy U γ ε G +
      k * (∫ x in A.1, (1 - h.1 x) ^ 2 ∂GKEK.gibbs U ε) +
      k * (∫ x in B.1, (h.1 x) ^ 2 ∂GKEK.gibbs U ε) ≤ Cε)
    (hbound : ∀ x, 0 ≤ h.1 x ∧ h.1 x ≤ 1) :
    ∃ Gu, GKEK.HasWeakMomentumGradientOn V u.1 Gu ∧
      MemLp Gu (2 : ℝ≥0∞) (volume.restrict V) ∧
      GKEK.WeakNegativeGeneratorEquationOn .forward V U γ ε u.1
        (fun x => -k * (interior D).indicator (fun _ => (1 : ℝ)) x * u.1 x) ∧
      (∀ x, 0 ≤ u.1 x ∧ u.1 x ≤ 1) ∧
      ∫ x in D, (u.1 x) ^ 2 ∂GKEK.gibbs U ε ≤ Cε / k ∧
      ∃ Cdual : ℝ, 0 ≤ Cdual ∧ ∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ V →
        |∫ x in V, u.1 x * inner ℝ (GKEK.Phase.p x)
          (GKEK.gradQ (fun y => φ y.2) (0, x)) ∂volume| ≤
          Cdual * Real.sqrt (∫ x in V, |φ x| ^ 2 +
            ‖GKEK.gradP (fun y => φ y.2) (0, x)‖ ^ 2 ∂volume) := by
  classical
  have hAclosed : IsClosed A.1 := by
    rcases A.2 with ⟨Ω, hΩ, hAeq⟩
    rw [hAeq]
    exact isClosed_closure
  have hBclosed : IsClosed B.1 := by
    rcases B.2 with ⟨Ω, hΩ, hBeq⟩
    rw [hBeq]
    exact isClosed_closure
  have hInterior : interior (A.1 ∪ B.1) = interior A.1 ∪ interior B.1 :=
    interior_union_of_disjoint_closure (by
      simpa only [hAclosed.closure_eq, hBclosed.closure_eq] using hAB)
  rw [hInterior] at heq
  obtain ⟨hpoint, hpenalty⟩ :=
    pdeBoundarySubsolutionGradientEnergy U hU0 γ ε k Cε hγ hε hk A B D hD
      h u huA huB G hGmem henergy hbound
  let source : GKEK.Phase d → ℝ := fun x =>
    -k * (interior D).indicator (fun _ => (1 : ℝ)) x * u.1 x
  have hDmeas : MeasurableSet (interior D) := isOpen_interior.measurableSet
  have hsourceMeas : Measurable source := by
    dsimp [source]
    exact (measurable_const.mul (measurable_const.indicator hDmeas)).mul
      u.continuous.measurable
  have hsourceBound (x : GKEK.Phase d) (hx : x ∈ V) : |source x| ≤ k := by
    by_cases hxD : x ∈ interior D
    · simp only [source, Set.indicator_of_mem hxD]
      rw [show -k * (1 : ℝ) * u.1 x = -(k * u.1 x) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg hk.le (hpoint x).1)]
      calc
        k * u.1 x ≤ k * 1 := mul_le_mul_of_nonneg_left (hpoint x).2 hk.le
        _ = k := by ring
    · simpa [source, Set.indicator_of_notMem hxD] using hk.le
  have hgradV : GKEK.HasWeakMomentumGradientOn V h.1 G :=
    pdeBoundaryRestrictWeakGradient V hVopen h.1 G hgrad
  rcases hD with hDA | hDB
  · let Gu : GKEK.Phase d → GKEK.Pos d := fun x => -G x
    have hGu : GKEK.HasWeakMomentumGradientOn V u.1 Gu := by
      have hcomp := pdeBoundaryComplementWeakGradient V hVopen h.1 h.continuous G hgradV
      exact pdeBoundaryWeakGradientCongr V (fun x => 1 - h.1 x) u.1 Gu
        (Filter.Eventually.of_forall fun x => (huA hDA x).symm) hcomp
    have hGuMem : MemLp Gu (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
      letI pdeBoundarySubsolutionsPosTopology : TopologicalSpace (GKEK.Pos d) :=
        PiLp.topologicalSpace (2 : ℝ≥0∞) (fun _ : Fin d => ℝ)
      change MemLp (fun x => -G x) (2 : ℝ≥0∞) (GKEK.gibbs U ε)
      exact hGmem.neg
    have hGuVol := pdeBoundaryGibbsL2OnBounded U hUlip ε V hVopen.measurableSet
      hVbounded z hzV Gu hGuMem
    have heqLocal : GKEK.WeakNegativeGeneratorEquationOn .forward V U γ ε u.1 source := by
      have hlocal := pdeBoundarySubsolutionAWeakEquation hd U hUlip hU0 hUconf γ ε k
        hγ hε A B V hVopen (hVA hDA) h u (huA hDA) Gu hGu heq hbound
      simpa [source, hDA] using hlocal
    have hdual := pdeBoundarySubsolutionDualTransportEstimate U hUlip γ ε k V hVopen
      hVbounded z hzV u hpoint Gu hGu hGuMem source hsourceMeas hsourceBound heqLocal
    exact ⟨Gu, hGu, hGuVol, heqLocal, hpoint, by simpa [hDA] using hpenalty, hdual⟩
  · let Gu : GKEK.Phase d → GKEK.Pos d := G
    have hGu : GKEK.HasWeakMomentumGradientOn V u.1 Gu :=
      pdeBoundaryWeakGradientCongr V h.1 u.1 Gu
        (Filter.Eventually.of_forall fun x => (huB hDB x).symm) hgradV
    have hGuMem : MemLp Gu (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by simpa [Gu] using hGmem
    have hGuVol := pdeBoundaryGibbsL2OnBounded U hUlip ε V hVopen.measurableSet
      hVbounded z hzV Gu hGuMem
    have heqLocal : GKEK.WeakNegativeGeneratorEquationOn .forward V U γ ε u.1 source := by
      have hu : ∀ x, u.1 x = h.1 x := huB hDB
      have hlocal := pdeBoundarySubsolutionBWeakEquation U γ ε k A.1 B.1 V hVopen
        (hVB hDB) h.1 u.1 hu heq
      simpa [source, hDB] using hlocal
    have hdual := pdeBoundarySubsolutionDualTransportEstimate U hUlip γ ε k V hVopen
      hVbounded z hzV u hpoint Gu hGu hGuMem source hsourceMeas hsourceBound heqLocal
    exact ⟨Gu, hGu, hGuVol, heqLocal, hpoint, by simpa [hDB] using hpenalty, hdual⟩

/-- Equation (ca:eq:pde-boundary-subsolutions). The exact graph target, projected from
`pdeBoundarySubsolutionsWithVolumeGradient`. -/
theorem pdeBoundarySubsolutions {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε k Cε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hk : 0 < k) (_hCε : 0 ≤ Cε)
    (qa qb : GKEK.Pos d) (lam θA θB rA rB : ℝ)
    (_hθA : 0 < θA) (_hθB : 0 < θB) (_hrA : 0 < rA) (_hrB : 0 < rB)
    (A B : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (_hA : A.1 = GKEK.tiltedEllipsoid qa θA rA)
    (_hB : B.1 = GKEK.tiltedEllipsoid qb θB rB)
    (_hAterm : GKEK.IsTerminal U lam qa A.1)
    (_hBterm : GKEK.IsTerminal U lam qb B.1) (_hqab : qa ≠ qb)
    (hAB : Disjoint A.1 B.1) (D : Set (GKEK.Phase d))
    (hD : D = A.1 ∨ D = B.1) (z : GKEK.Phase d) (_hz : z ∈ frontier D)
    (V : Set (GKEK.Phase d)) (hVopen : IsOpen V)
    (hVbounded : Bornology.IsBounded V) (hzV : z ∈ V)
    (hVA : D = A.1 → Disjoint V B.1) (hVB : D = B.1 → Disjoint V A.1)
    (h : C(GKEK.Phase d, ℝ)) (u : C(GKEK.Phase d, ℝ))
    (huA : D = A.1 → ∀ x, u.1 x = 1 - h.1 x)
    (huB : D = B.1 → ∀ x, u.1 x = h.1 x)
    (G : GKEK.Phase d → GKEK.Pos d)
    (hgrad : GKEK.HasWeakMomentumGradientOn Set.univ h.1 G)
    (hGmem : MemLp G (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (heq : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε h.1
      (fun x => k * A.1.indicator (fun _ => (1 : ℝ)) x -
        k * (interior (A.1 ∪ B.1)).indicator (fun _ => (1 : ℝ)) x * h.1 x))
    (henergy : GKEK.kineticEnergy U γ ε G +
      k * (∫ x in A.1, (1 - h.1 x) ^ 2 ∂GKEK.gibbs U ε) +
      k * (∫ x in B.1, (h.1 x) ^ 2 ∂GKEK.gibbs U ε) ≤ Cε)
    (hbound : ∀ x, 0 ≤ h.1 x ∧ h.1 x ≤ 1) :
    ∃ Gu, GKEK.HasWeakMomentumGradientOn V u.1 Gu ∧
      GKEK.WeakNegativeGeneratorEquationOn .forward V U γ ε u.1
        (fun x => -k * (interior D).indicator (fun _ => (1 : ℝ)) x * u.1 x) ∧
      (∀ x, 0 ≤ u.1 x ∧ u.1 x ≤ 1) ∧
      ∫ x in D, (u.1 x) ^ 2 ∂GKEK.gibbs U ε ≤ Cε / k ∧
      ∃ Cdual : ℝ, 0 ≤ Cdual ∧ ∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ V →
        |∫ x in V, u.1 x * inner ℝ (GKEK.Phase.p x)
          (GKEK.gradQ (fun y => φ y.2) (0, x)) ∂volume| ≤
          Cdual * Real.sqrt (∫ x in V, |φ x| ^ 2 +
            ‖GKEK.gradP (fun y => φ y.2) (0, x)‖ ^ 2 ∂volume) := by
  rcases pdeBoundarySubsolutionsWithVolumeGradient hd U hUlip hU0 hUconf γ ε k Cε
      hγ hε hk _hCε qa qb lam θA θB rA rB _hθA _hθB _hrA _hrB A B _hA _hB
      _hAterm _hBterm _hqab hAB D hD z _hz V hVopen hVbounded hzV hVA hVB h u
      huA huB G hgrad hGmem heq henergy hbound with
    ⟨Gu, hGu, _, heqLocal, hrange, hpenalty, hdual⟩
  exact ⟨Gu, hGu, heqLocal, hrange, hpenalty, hdual⟩

end GKEK.Internal.Capacity

end
