/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessContinuity

/-! # Geometric mean and normalized Poisson solution -/

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal Laplacian

namespace GKEK.Internal.Wells

private noncomputable def poissonFlatnessGM_momentumEmbedding {d : ℕ} :
    GKEK.Pos d →L[ℝ] GKEK.Phase d := by
  let E := WithLp.prodContinuousLinearEquiv (2 : ℝ≥0∞) ℝ
    (GKEK.Pos d) (GKEK.Pos d)
  exact E.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))

private noncomputable def poissonFlatnessGM_positionEmbedding {d : ℕ} :
    GKEK.Pos d →L[ℝ] GKEK.Phase d := by
  let E := WithLp.prodContinuousLinearEquiv (2 : ℝ≥0∞) ℝ
    (GKEK.Pos d) (GKEK.Pos d)
  exact E.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (GKEK.Pos d) (GKEK.Pos d))

private theorem poissonFlatnessGM_momentumEmbedding_apply {d : ℕ}
    (p : GKEK.Pos d) :
    poissonFlatnessGM_momentumEmbedding p = GKEK.Phase.mk 0 p := by
  simp [poissonFlatnessGM_momentumEmbedding, GKEK.Phase.mk,
    WithLp.prodContinuousLinearEquiv_symm_apply]

private theorem poissonFlatnessGM_positionEmbedding_apply {d : ℕ}
    (q : GKEK.Pos d) :
    poissonFlatnessGM_positionEmbedding q = GKEK.Phase.mk q 0 := by
  simp [poissonFlatnessGM_positionEmbedding, GKEK.Phase.mk,
    WithLp.prodContinuousLinearEquiv_symm_apply]

private theorem poissonFlatnessGM_momentumSlice_hasFDeriv {d : ℕ}
    (q p : GKEK.Pos d) :
    HasFDerivAt (fun y : GKEK.Pos d => GKEK.Phase.mk q y)
      poissonFlatnessGM_momentumEmbedding p := by
  have h := (poissonFlatnessGM_momentumEmbedding (d := d)).hasFDerivAt (x := p)
  convert h.add_const (GKEK.Phase.mk q 0) using 1
  funext y
  rw [poissonFlatnessGM_momentumEmbedding_apply]
  simp only [GKEK.Phase.mk]
  change WithLp.toLp 2 (q, y) =
    WithLp.toLp 2 (0, y) + WithLp.toLp 2 (q, 0)
  rw [← WithLp.toLp_add]
  congr 1
  ext <;> simp

private theorem poissonFlatnessGM_positionSlice_hasFDeriv {d : ℕ}
    (q p : GKEK.Pos d) :
    HasFDerivAt (fun y : GKEK.Pos d => GKEK.Phase.mk y p)
      poissonFlatnessGM_positionEmbedding q := by
  have h := (poissonFlatnessGM_positionEmbedding (d := d)).hasFDerivAt (x := q)
  convert h.add_const (GKEK.Phase.mk 0 p) using 1
  funext y
  rw [poissonFlatnessGM_positionEmbedding_apply]
  simp only [GKEK.Phase.mk]
  change WithLp.toLp 2 (y, p) =
    WithLp.toLp 2 (y, 0) + WithLp.toLp 2 (0, p)
  rw [← WithLp.toLp_add]
  congr 1
  ext <;> simp

private theorem poissonFlatnessGM_phaseMomentumPartial_eq_fderiv {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (i : Fin d) (x : GKEK.Phase d)
    (hφ : DifferentiableAt ℝ φ x) :
    GKEK.phaseMomentumPartial φ i x =
      fderiv ℝ φ x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
  let E := poissonFlatnessGM_momentumEmbedding (d := d)
  have hE := poissonFlatnessGM_momentumSlice_hasFDeriv x.q x.p
  have hpoint : GKEK.Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp (2 : ℝ≥0∞) x
  have hφx : DifferentiableAt ℝ φ (GKEK.Phase.mk x.q x.p) := by
    simpa only [hpoint] using hφ
  have hcomp := hφx.hasFDerivAt.comp x.p hE
  have hderiv := hcomp.fderiv
  calc
    GKEK.phaseMomentumPartial φ i x =
        fderiv ℝ (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p
          (EuclideanSpace.single i 1) := rfl
    _ = fderiv ℝ φ (GKEK.Phase.mk x.q x.p)
          (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
      change (fderiv ℝ (φ ∘ fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) x.p)
        (EuclideanSpace.single i 1) = _
      rw [hderiv]
      simp only [ContinuousLinearMap.comp_apply]
      congr 1
    _ = fderiv ℝ φ x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
      rw [hpoint]

private noncomputable def poissonFlatnessGM_positionPartial {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (i : Fin d) (x : GKEK.Phase d) : ℝ :=
  fderiv ℝ (fun q : GKEK.Pos d => φ (GKEK.Phase.mk q x.p)) x.q
    (EuclideanSpace.single i 1)

private theorem poissonFlatnessGM_positionPartial_eq_fderiv {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (i : Fin d) (x : GKEK.Phase d)
    (hφ : DifferentiableAt ℝ φ x) :
    poissonFlatnessGM_positionPartial φ i x =
      fderiv ℝ φ x (GKEK.Phase.mk (EuclideanSpace.single i 1) 0) := by
  have hE := poissonFlatnessGM_positionSlice_hasFDeriv x.q x.p
  have hpoint : GKEK.Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp (2 : ℝ≥0∞) x
  have hφx : DifferentiableAt ℝ φ (GKEK.Phase.mk x.q x.p) := by
    simpa only [hpoint] using hφ
  have hcomp := hφx.hasFDerivAt.comp x.q hE
  have hderiv := hcomp.fderiv
  calc
    poissonFlatnessGM_positionPartial φ i x =
        fderiv ℝ (fun q : GKEK.Pos d => φ (GKEK.Phase.mk q x.p)) x.q
          (EuclideanSpace.single i 1) := rfl
    _ = fderiv ℝ φ (GKEK.Phase.mk x.q x.p)
          (GKEK.Phase.mk (EuclideanSpace.single i 1) 0) := by
      change (fderiv ℝ (φ ∘ fun q : GKEK.Pos d => GKEK.Phase.mk q x.p) x.q)
        (EuclideanSpace.single i 1) = _
      rw [hderiv]
      simp only [ContinuousLinearMap.comp_apply]
      congr 1
    _ = fderiv ℝ φ x (GKEK.Phase.mk (EuclideanSpace.single i 1) 0) := by
      rw [hpoint]

private theorem poissonFlatnessGM_positionPartial_zero {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    ∫ x, poissonFlatnessGM_positionPartial φ i x ∂volume = 0 := by
  let v : GKEK.Phase d := GKEK.Phase.mk (EuclideanSpace.single i 1) 0
  have hderivCont : Continuous
      (fun x : GKEK.Phase d => fderiv ℝ φ x v) := by
    have h := hφ.1.continuous_fderiv_apply
      (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)
    exact h.comp (continuous_id.prodMk continuous_const)
  have hderivCompact : HasCompactSupport
      (fun x : GKEK.Phase d => fderiv ℝ φ x v) := hφ.2.fderiv_apply ℝ v
  have hderivInt : Integrable (fun x : GKEK.Phase d => fderiv ℝ φ x v) volume :=
    hderivCont.integrable_of_hasCompactSupport hderivCompact
  have hφInt : Integrable φ volume := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2
  have hφdiff : Differentiable ℝ φ := hφ.1.differentiable (by norm_num)
  have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ : GKEK.Phase d => (1 : ℝ)) (g := φ) (v := v)
    (by simp)
    (by simpa using hderivInt)
    (by simpa using hφInt)
    (by intro x hx; exact differentiableAt_const _)
    (by intro x hx; exact hφdiff.differentiableAt)
  have hpartEq : poissonFlatnessGM_positionPartial φ i =
      fun x => fderiv ℝ φ x v := by
    funext x
    exact poissonFlatnessGM_positionPartial_eq_fderiv φ i x hφdiff.differentiableAt
  rw [hpartEq]
  simpa [v, fderiv_const] using hIBP

private theorem poissonFlatnessGM_integral_phaseMomentumPartial_zero {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    ∫ x, GKEK.phaseMomentumPartial φ i x ∂volume = 0 := by
  let v : GKEK.Phase d := GKEK.Phase.mk 0 (EuclideanSpace.single i 1)
  have hderivCont : Continuous (fun x : GKEK.Phase d => fderiv ℝ φ x v) := by
    have h := hφ.1.continuous_fderiv_apply (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)
    exact h.comp (continuous_id.prodMk continuous_const)
  have hderivCompact : HasCompactSupport (fun x : GKEK.Phase d => fderiv ℝ φ x v) :=
    hφ.2.fderiv_apply ℝ v
  have hderivInt : Integrable (fun x : GKEK.Phase d => fderiv ℝ φ x v) volume :=
    hderivCont.integrable_of_hasCompactSupport hderivCompact
  have hφInt : Integrable φ volume := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2
  have hφdiff : Differentiable ℝ φ := hφ.1.differentiable (by norm_num)
  have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ : GKEK.Phase d => (1 : ℝ)) (g := φ) (v := v)
    (by simp)
    (by simpa using hderivInt)
    (by simpa using hφInt)
    (by intro x hx; exact differentiableAt_const _)
    (by intro x hx; exact hφdiff.differentiableAt)
  have hpartEq : GKEK.phaseMomentumPartial φ i =
      fun x => fderiv ℝ φ x v := by
    funext x
    exact poissonFlatnessGM_phaseMomentumPartial_eq_fderiv φ i x hφdiff.differentiableAt
  rw [hpartEq]
  simpa [v, fderiv_const] using hIBP

private theorem poissonFlatnessGM_integral_eq_integral_of_tsupport_subset
    {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} {f : E → ℝ} {μ : Measure E}
    (hs : MeasurableSet s) (hfi : Integrable f μ) (hfs : tsupport f ⊆ s) :
    ∫ x in s, f x ∂μ = ∫ x, f x ∂μ := by
  have hzero : ∫ x in sᶜ, f x ∂μ = 0 := by
    rw [← integral_indicator hs.compl]
    apply integral_eq_zero_of_ae
    filter_upwards with x
    by_cases hx : x ∈ sᶜ
    · have hfx : f x = 0 := by
        by_contra hne
        exact hx (hfs (subset_closure hne))
      simp [hx, hfx]
    · simp [hx]
  calc
    ∫ x in s, f x ∂μ = (∫ x in s, f x ∂μ) + 0 := by simp
    _ = ∫ x, f x ∂μ := by rw [← hzero]; exact integral_add_compl hs hfi

private theorem poissonFlatnessGM_mul_support_subset
    {α : Type*} [TopologicalSpace α] {s : Set α} {f g : α → ℝ}
    (hg : tsupport g ⊆ s) : Function.support (fun x => f x * g x) ⊆ s := by
  intro x hx
  have hxprod : f x * g x ≠ 0 := by simpa [Function.mem_support] using hx
  have hxg : g x ≠ 0 := by
    intro hzero
    exact hxprod (by simp [hzero])
  exact hg (subset_closure (by simpa [Function.mem_support] using hxg))

private theorem poissonFlatnessGM_forwardAdjoint_tsupport_subset {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (φ : GKEK.Phase d → ℝ)
    (_hφ : GKEK.IsPhaseTest φ) :
    tsupport (fun x => -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ⊆
      tsupport φ := by
  let ψ : ℝ × GKEK.Phase d → ℝ := fun z => φ z.2
  have hpoint (x : GKEK.Phase d) (hx : x ∉ tsupport φ) :
      -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x = 0 := by
    have hGerm := (notMem_tsupport_iff_eventuallyEq.mp hx)
    let qmap : GKEK.Pos d → GKEK.Phase d := fun q => GKEK.Phase.mk q x.p
    let pmap : GKEK.Pos d → GKEK.Phase d := fun p => GKEK.Phase.mk x.q p
    have hqcont : Continuous qmap := by
      change Continuous (fun q : GKEK.Pos d => WithLp.toLp 2 (q, x.p))
      exact (WithLp.prod_continuous_toLp (2 : ℝ≥0∞)
        (α := GKEK.Pos d) (β := GKEK.Pos d)).comp
        (continuous_id.prodMk continuous_const)
    have hpcont : Continuous pmap := by
      change Continuous (fun p : GKEK.Pos d => WithLp.toLp 2 (x.q, p))
      exact (WithLp.prod_continuous_toLp (2 : ℝ≥0∞)
        (α := GKEK.Pos d) (β := GKEK.Pos d)).comp
        (continuous_const.prodMk continuous_id)
    have hqAt : qmap x.q = x := by
      change WithLp.toLp 2 (WithLp.ofLp x) = x
      exact WithLp.toLp_ofLp (2 : ℝ≥0∞) x
    have hpAt : pmap x.p = x := by
      change WithLp.toLp 2 (WithLp.ofLp x) = x
      exact WithLp.toLp_ofLp (2 : ℝ≥0∞) x
    have hqTendsto : Filter.Tendsto qmap (𝓝 x.q) (𝓝 x) := by
      rw [← hqAt]
      exact hqcont.continuousAt.tendsto
    have hpTendsto : Filter.Tendsto pmap (𝓝 x.p) (𝓝 x) := by
      rw [← hpAt]
      exact hpcont.continuousAt.tendsto
    let fq : GKEK.Pos d → ℝ := fun q => φ (GKEK.Phase.mk q x.p)
    let fp : GKEK.Pos d → ℝ := fun p => φ (GKEK.Phase.mk x.q p)
    have hqGerm : fq =ᶠ[𝓝 x.q] 0 := by
      filter_upwards [hGerm.comp_tendsto hqTendsto] with q hq
      simpa [fq] using hq
    have hpGerm : fp =ᶠ[𝓝 x.p] 0 := by
      filter_upwards [hGerm.comp_tendsto hpTendsto] with p hp
      simpa [fp] using hp
    have hqD : fderiv ℝ fq x.q = 0 := by
      rw [hqGerm.fderiv_eq]
      simp
    have hpD : fderiv ℝ fp x.p = 0 := by
      rw [hpGerm.fderiv_eq]
      simp
    have hqGrad : GKEK.gradQ ψ (0, x) = 0 := by
      change gradient fq x.q = 0
      change (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm
        (fderiv ℝ fq x.q) = 0
      rw [hqD]
      simp
    have hpGrad : GKEK.gradP ψ (0, x) = 0 := by
      change gradient fp x.p = 0
      change (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm
        (fderiv ℝ fp x.p) = 0
      rw [hpD]
      simp
    have hpNot : x.p ∉ tsupport fp :=
      notMem_tsupport_iff_eventuallyEq.mpr hpGerm
    have hnotLap : x.p ∉ tsupport (Laplacian.laplacian fp) := by
      intro hmem
      exact hpNot (TauCeti.tsupport_laplacian_subset fp hmem)
    have hLap : GKEK.lapP ψ (0, x) = 0 := by
      change Laplacian.laplacian fp x.p = 0
      simpa using (notMem_tsupport_iff_eventuallyEq.mp hnotLap).eq_of_nhds
    simp [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
      GKEK.spatialLebesgueAdjoint, ψ, hqGrad, hpGrad, hLap,
      hGerm.eq_of_nhds]
  refine closure_minimal ?_ (isClosed_tsupport φ)
  intro x hx
  have hxne :
      -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ≠ 0 := by
    simpa [Function.mem_support] using hx
  by_contra hnot
  exact hxne (hpoint x hnot)

private def poissonFlatnessGM_productHomeomorph {d : ℕ} :
    GKEK.Pos d × GKEK.Pos d ≃ₜ GKEK.Phase d :=
  (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).symm

private theorem poissonFlatnessGM_phaseMk_eq_productHomeomorph {d : ℕ}
    (z : GKEK.Pos d × GKEK.Pos d) :
    GKEK.Phase.mk z.1 z.2 = poissonFlatnessGM_productHomeomorph z := by
  simp [poissonFlatnessGM_productHomeomorph, GKEK.Phase.mk,
    WithLp.homeomorphProd]

private theorem poissonFlatnessGM_phaseMk_measurePreserving {d : ℕ} :
    MeasurePreserving
      (fun z : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk z.1 z.2)
      (volume : Measure (GKEK.Pos d × GKEK.Pos d)) volume := by
  simpa [GKEK.Phase.mk] using
    (WithLp.volume_preserving_toLp (GKEK.Pos d) (GKEK.Pos d))

private theorem poissonFlatnessGM_phaseMk_measurableEmbedding {d : ℕ} :
    MeasurableEmbedding
      (fun z : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk z.1 z.2) := by
  change MeasurableEmbedding (poissonFlatnessGM_productHomeomorph (d := d))
  exact (poissonFlatnessGM_productHomeomorph (d := d)).measurableEmbedding

private theorem poissonFlatnessGM_productTest {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    ContDiff ℝ ∞ (fun z : GKEK.Pos d × GKEK.Pos d => φ (GKEK.Phase.mk z.1 z.2)) ∧
      HasCompactSupport (fun z : GKEK.Pos d × GKEK.Pos d =>
        φ (GKEK.Phase.mk z.1 z.2)) := by
  let e := poissonFlatnessGM_productHomeomorph (d := d)
  have heSmooth : ContDiff ℝ ∞ (poissonFlatnessGM_productHomeomorph (d := d)) := by
    change ContDiff ℝ ∞ (WithLp.toLp (2 : ℝ≥0∞))
    exact WithLp.contDiff_toLp
  have hcomp : ContDiff ℝ ∞ (fun z : GKEK.Pos d × GKEK.Pos d => φ (e z)) :=
    hφ.1.comp heSmooth
  have hKcompact : IsCompact (e.symm '' tsupport φ) :=
    hφ.2.isCompact.image e.symm.continuous
  have hsupport : Function.support (fun z : GKEK.Pos d × GKEK.Pos d => φ (e z)) ⊆
      e.symm '' tsupport φ := by
    intro z hz
    refine ⟨e z, ?_, ?_⟩
    · exact subset_closure (by simpa [Function.mem_support] using hz)
    · simp
  have hcompact : HasCompactSupport (fun z : GKEK.Pos d × GKEK.Pos d => φ (e z)) :=
    HasCompactSupport.of_support_subset_isCompact hKcompact hsupport
  have hMk : (fun z : GKEK.Pos d × GKEK.Pos d => φ (e z)) =
      fun z => φ (GKEK.Phase.mk z.1 z.2) := by
    funext z
    rw [poissonFlatnessGM_phaseMk_eq_productHomeomorph]
  constructor
  · rw [← hMk]
    exact hcomp
  · simpa only [hMk] using hcompact

private theorem poissonFlatnessGM_productQPartial_eq_fderiv {d : ℕ}
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (hη : ContDiff ℝ ∞ η)
    (q p : GKEK.Pos d) (i : Fin d) :
    fderiv ℝ (fun y : GKEK.Pos d => η (y, p)) q (EuclideanSpace.single i 1) =
      fderiv ℝ η (q, p) (EuclideanSpace.single i 1, 0) := by
  let E : GKEK.Pos d →L[ℝ] (GKEK.Pos d × GKEK.Pos d) :=
    ContinuousLinearMap.inl ℝ (GKEK.Pos d) (GKEK.Pos d)
  have hmap : HasFDerivAt (fun y : GKEK.Pos d => (y, p)) E q := by
    convert E.hasFDerivAt.add_const (0, p) using 1
    funext y
    simp [E, ContinuousLinearMap.inl_apply]
  have hcomp := (hη.differentiable (by norm_num) (q, p)).hasFDerivAt.comp q hmap
  calc
    fderiv ℝ (fun y : GKEK.Pos d => η (y, p)) q (EuclideanSpace.single i 1) =
        fderiv ℝ (η ∘ fun y : GKEK.Pos d => (y, p)) q
          (EuclideanSpace.single i 1) := rfl
    _ = fderiv ℝ η (q, p) (E (EuclideanSpace.single i 1)) := by
      rw [hcomp.fderiv]
      simp [ContinuousLinearMap.comp_apply]
    _ = fderiv ℝ η (q, p) (EuclideanSpace.single i 1, 0) := by
      simp [E, ContinuousLinearMap.inl_apply]

private theorem poissonFlatnessGM_productPPartial_eq_fderiv {d : ℕ}
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (hη : ContDiff ℝ ∞ η)
    (q p : GKEK.Pos d) (i : Fin d) :
    fderiv ℝ (fun y : GKEK.Pos d => η (q, y)) p (EuclideanSpace.single i 1) =
      fderiv ℝ η (q, p) (0, EuclideanSpace.single i 1) := by
  let E : GKEK.Pos d →L[ℝ] (GKEK.Pos d × GKEK.Pos d) :=
    ContinuousLinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d)
  have hmap : HasFDerivAt (fun y : GKEK.Pos d => (q, y)) E p := by
    convert E.hasFDerivAt.add_const (q, 0) using 1
    funext y
    simp [E, ContinuousLinearMap.inr_apply]
  have hcomp := (hη.differentiable (by norm_num) (q, p)).hasFDerivAt.comp p hmap
  calc
    fderiv ℝ (fun y : GKEK.Pos d => η (q, y)) p (EuclideanSpace.single i 1) =
        fderiv ℝ (η ∘ fun y : GKEK.Pos d => (q, y)) p
          (EuclideanSpace.single i 1) := rfl
    _ = fderiv ℝ η (q, p) (E (EuclideanSpace.single i 1)) := by
      rw [hcomp.fderiv]
      simp [ContinuousLinearMap.comp_apply]
    _ = fderiv ℝ η (q, p) (0, EuclideanSpace.single i 1) := by
      simp [E, ContinuousLinearMap.inr_apply]

private theorem poissonFlatnessGM_laplacian_eq_sum_partial {d : ℕ}
    (f : GKEK.Pos d → ℝ) (hf : ContDiff ℝ ∞ f) (x : GKEK.Pos d) :
    Laplacian.laplacian f x = ∑ i : Fin d,
      fderiv ℝ (fun y : GKEK.Pos d =>
        fderiv ℝ f y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    f (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
  apply Finset.sum_congr rfl
  intro i hi
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (contDiff_infty_iff_fderiv.mp hf).2.differentiable (by simp) x
  have hconst : DifferentiableAt ℝ (fun _ : GKEK.Pos d =>
      EuclideanSpace.single i (1 : ℝ)) x := differentiableAt_const _
  rw [fderiv_clm_apply hfd hconst]
  simp

private theorem poissonFlatnessGM_partial_eq_gradient_coord {d : ℕ}
    (f : GKEK.Pos d → ℝ) (x : GKEK.Pos d) (i : Fin d) :
    fderiv ℝ f x (EuclideanSpace.single i 1) = gradient f x i := by
  calc
    fderiv ℝ f x (EuclideanSpace.single i 1) =
        inner ℝ (gradient f x) (EuclideanSpace.single i (1 : ℝ)) :=
      (inner_gradient_left (f := f) (x := x)
        (y := EuclideanSpace.single i (1 : ℝ))).symm
    _ = gradient f x i := by
      rw [EuclideanSpace.inner_single_right]
      simp

private theorem poissonFlatnessGM_partial_eq_gradient_coord_ofLp {d : ℕ}
    (f : GKEK.Pos d → ℝ) (x : GKEK.Pos d) (i : Fin d) :
    fderiv ℝ f x (EuclideanSpace.single i 1) = (gradient f x).ofLp i := by
  simpa using poissonFlatnessGM_partial_eq_gradient_coord f x i

private theorem poissonFlatnessGM_inner_pos_eq_sum {d : ℕ}
    (v w : GKEK.Pos d) : inner ℝ v w = ∑ i : Fin d, v i * w i := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

private theorem poissonFlatnessGM_forwardAdjointProduct {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ)
    (q p : GKEK.Pos d) :
    -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ (GKEK.Phase.mk q p) =
      (∑ i : Fin d, p i * fderiv ℝ (fun y => φ (GKEK.Phase.mk y p)) q
        (EuclideanSpace.single i 1)) -
      (∑ i : Fin d, gradient U q i *
        fderiv ℝ (fun y => φ (GKEK.Phase.mk q y)) p (EuclideanSpace.single i 1)) -
      γ * (∑ i : Fin d, p i *
        fderiv ℝ (fun y => φ (GKEK.Phase.mk q y)) p (EuclideanSpace.single i 1)) -
      γ * (d : ℝ) * φ (GKEK.Phase.mk q p) -
      ε * γ * (∑ i : Fin d,
        fderiv ℝ (fun y => fderiv ℝ (fun y' => φ (GKEK.Phase.mk q y')) y
          (EuclideanSpace.single i 1)) p (EuclideanSpace.single i 1)) := by
  have hq : ContDiff ℝ ∞ (fun y : GKEK.Pos d => φ (GKEK.Phase.mk y p)) := by
    have hmap : ContDiff ℝ ∞ (fun y : GKEK.Pos d => GKEK.Phase.mk y p) := by
      change ContDiff ℝ ∞ (fun y : GKEK.Pos d => WithLp.toLp 2 (y, p))
      exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
    exact hφ.1.comp hmap
  have hp : ContDiff ℝ ∞ (fun y : GKEK.Pos d => φ (GKEK.Phase.mk q y)) := by
    have hmap : ContDiff ℝ ∞ (fun y : GKEK.Pos d => GKEK.Phase.mk q y) := by
      change ContDiff ℝ ∞ (fun y : GKEK.Pos d => WithLp.toLp 2 (q, y))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
    exact hφ.1.comp hmap
  have hlap := poissonFlatnessGM_laplacian_eq_sum_partial
    (fun y : GKEK.Pos d => φ (WithLp.toLp 2 (q, y))) hp p
  simp only [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
    GKEK.spatialLebesgueAdjoint, GKEK.gradQ, GKEK.gradP, GKEK.lapP]
  simp only [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_toLp]
  rw [poissonFlatnessGM_inner_pos_eq_sum, poissonFlatnessGM_inner_pos_eq_sum]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [← poissonFlatnessGM_partial_eq_gradient_coord_ofLp
    (fun y => φ (WithLp.toLp 2 (y, p))) q]
  simp_rw [← poissonFlatnessGM_partial_eq_gradient_coord_ofLp
    (fun y => φ (WithLp.toLp 2 (q, y))) p]
  rw [show Laplacian.laplacian
    (fun y : GKEK.Pos d => φ (WithLp.toLp 2 (q, y))) p =
      ∑ i : Fin d,
        fderiv ℝ (fun y => fderiv ℝ (fun y' => φ (WithLp.toLp 2 (q, y'))) y
          (EuclideanSpace.single i 1)) p (EuclideanSpace.single i 1) from hlap]
  simp_rw [add_mul, Finset.sum_add_distrib]
  simp_rw [Finset.mul_sum]
  ring_nf

private theorem poissonFlatnessGM_integral_partial_zero {d : ℕ}
    (f : GKEK.Pos d → ℝ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (i : Fin d) :
    ∫ x, fderiv ℝ f x (EuclideanSpace.single i 1) ∂volume = 0 := by
  let v : GKEK.Pos d := EuclideanSpace.single i 1
  have hderivCont : Continuous (fun x : GKEK.Pos d => fderiv ℝ f x v) := by
    have h := hf.continuous_fderiv_apply
      (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)
    exact h.comp (continuous_id.prodMk continuous_const)
  have hderivCompact : HasCompactSupport (fun x : GKEK.Pos d => fderiv ℝ f x v) :=
    hfc.fderiv_apply ℝ v
  have hderivInt : Integrable (fun x : GKEK.Pos d => fderiv ℝ f x v) volume :=
    hderivCont.integrable_of_hasCompactSupport hderivCompact
  have hfInt : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hfc
  have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ : GKEK.Pos d => (1 : ℝ)) (g := f) (v := v)
    (by simp)
    (by simpa using hderivInt)
    (by simpa using hfInt)
    (by intro x hx; exact differentiableAt_const _)
    (by intro x hx; exact hf.differentiable (by norm_num) x)
  simpa [v, fderiv_const] using hIBP

private theorem poissonFlatnessGM_integral_coordinate_mul_partial {d : ℕ}
    (f : GKEK.Pos d → ℝ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (i : Fin d) :
    ∫ x, x i * fderiv ℝ f x (EuclideanSpace.single i 1) ∂volume =
      -∫ x, f x ∂volume := by
  let v : GKEK.Pos d := EuclideanSpace.single i 1
  have hderivCont : Continuous (fun x : GKEK.Pos d => fderiv ℝ f x v) := by
    have h := hf.continuous_fderiv_apply
      (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)
    exact h.comp (continuous_id.prodMk continuous_const)
  have hderivCompact : HasCompactSupport (fun x : GKEK.Pos d => fderiv ℝ f x v) :=
    hfc.fderiv_apply ℝ v
  have hprodCont : Continuous (fun x : GKEK.Pos d => x i * fderiv ℝ f x v) := by
    exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).mul hderivCont
  have hprodCompact : HasCompactSupport (fun x : GKEK.Pos d => x i * fderiv ℝ f x v) :=
    HasCompactSupport.of_support_subset_isCompact hderivCompact.isCompact
      ((Function.support_mul_subset_right _ _).trans (fun x hx => subset_closure hx))
  have hprodInt : Integrable (fun x : GKEK.Pos d => x i * fderiv ℝ f x v) volume :=
    hprodCont.integrable_of_hasCompactSupport hprodCompact
  have hfInt : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hfc
  have hcoordDiff : ∀ x : GKEK.Pos d,
      DifferentiableAt ℝ (fun y : GKEK.Pos d => y i) x := by
    intro x
    exact (PiLp.hasFDerivAt_apply (p := 2) x i).differentiableAt
  have hcoordDeriv : ∀ x : GKEK.Pos d,
      fderiv ℝ (fun y : GKEK.Pos d => y i) x v = 1 := by
    intro x
    change fderiv ℝ (fun y : PiLp 2 (fun _ : Fin d => ℝ) => y.ofLp i) x v = 1
    rw [(PiLp.hasFDerivAt_apply (p := 2) x i).fderiv]
    simp [v, PiLp.proj_apply]
  have hfdiff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun x : GKEK.Pos d => x i) (g := f) (v := v)
    (by simpa [hcoordDeriv] using hfInt)
    (by simpa using hprodInt)
    (by
      have hfc' : HasCompactSupport (fun x : GKEK.Pos d => x i * f x) :=
        HasCompactSupport.of_support_subset_isCompact hfc.isCompact
          (Function.support_mul_subset_right _ _ |>.trans (fun x hx => subset_closure hx))
      have hcont : Continuous (fun x : GKEK.Pos d => x i * f x) :=
        (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).mul hf.continuous
      exact hcont.integrable_of_hasCompactSupport hfc')
    (by intro x hx; exact hcoordDiff x)
    (by intro x hx; exact hfdiff.differentiableAt)
  simpa [v, hcoordDeriv] using hIBP

private theorem poissonFlatnessGM_gradientBoundOnCompact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (K : Set (GKEK.Pos d)) (hK : IsCompact K) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ q ∈ K, ‖gradient U q‖ ≤ L := by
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

set_option linter.style.haveILetI false in
private theorem poissonFlatnessGM_integral_forcePartial_zero {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    Integrable (fun x => gradient U x.q i * GKEK.phaseMomentumPartial φ i x) volume ∧
      MemLp (fun x => gradient U x.q i * GKEK.phaseMomentumPartial φ i x)
        (2 : ℝ≥0∞) volume ∧
      ∫ x, gradient U x.q i * GKEK.phaseMomentumPartial φ i x ∂volume = 0 := by
  let η : GKEK.Pos d × GKEK.Pos d → ℝ := fun z => φ (GKEK.Phase.mk z.1 z.2)
  have hη := poissonFlatnessGM_productTest φ hφ
  let Kφ : Set (GKEK.Phase d) := tsupport φ
  have hKφ : IsCompact Kφ := hφ.2.isCompact
  let Kprod : Set (GKEK.Pos d × GKEK.Pos d) :=
    poissonFlatnessGM_productHomeomorph.symm '' Kφ
  have hKprod : IsCompact Kprod := hKφ.image
    (poissonFlatnessGM_productHomeomorph.symm.continuous)
  have hsupport : Function.support
      (fun z : GKEK.Pos d × GKEK.Pos d =>
        gradient U z.1 i * GKEK.phaseMomentumPartial φ i (GKEK.Phase.mk z.1 z.2))
      ⊆ Kprod := by
    intro z hz
    have hg : GKEK.phaseMomentumPartial φ i (GKEK.Phase.mk z.1 z.2) ≠ 0 := by
      intro hzero
      apply hz
      simp [hzero]
    have hderiv : fderiv ℝ φ (GKEK.Phase.mk z.1 z.2)
        (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) ≠ 0 := by
      simpa [poissonFlatnessGM_phaseMomentumPartial_eq_fderiv φ i
        (GKEK.Phase.mk z.1 z.2) (hφ.1.differentiable (by norm_num) _)] using hg
    have hxK : GKEK.Phase.mk z.1 z.2 ∈ Kφ := by
      have hsub : tsupport (fun x : GKEK.Phase d => fderiv ℝ φ x
          (GKEK.Phase.mk 0 (EuclideanSpace.single i (1 : ℝ)))) ⊆ Kφ :=
        tsupport_fderiv_apply_subset ℝ _
      apply hsub
      exact subset_closure (by simpa [Function.mem_support] using hderiv)
    refine ⟨GKEK.Phase.mk z.1 z.2, hxK, ?_⟩
    rw [poissonFlatnessGM_phaseMk_eq_productHomeomorph]
    simp [poissonFlatnessGM_productHomeomorph]
  have hgradMeas : Measurable (gradient U) := by
    change Measurable (fun q : GKEK.Pos d =>
      (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm (fderiv ℝ U q))
    exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.continuous.measurable.comp
      (measurable_fderiv ℝ U)
  have hpartialCont : Continuous
      (fun x : GKEK.Phase d => fderiv ℝ φ x
        (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) := by
    have h := hφ.1.continuous_fderiv_apply
      (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)
    exact h.comp (continuous_id.prodMk continuous_const)
  have hpartialEq : GKEK.phaseMomentumPartial φ i =
      fun x => fderiv ℝ φ x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
    funext x
    exact poissonFlatnessGM_phaseMomentumPartial_eq_fderiv φ i x
      (hφ.1.differentiable (by norm_num) x)
  have hpartialCont' : Continuous (GKEK.phaseMomentumPartial φ i) := by
    rw [hpartialEq]
    exact hpartialCont
  have hphaseQCont : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (WithLp.fst : GKEK.Phase d → GKEK.Pos d)
    exact WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
  obtain ⟨L, hL0, hL⟩ := poissonFlatnessGM_gradientBoundOnCompact U hUlip
    (GKEK.Phase.q '' Kφ) (hKφ.image hphaseQCont)
  obtain ⟨B, hB⟩ := hKφ.exists_bound_of_continuousOn
    hpartialCont'.continuousOn
  let B₀ : ℝ := max B 0
  have hB₀_nonneg : 0 ≤ B₀ := le_max_right _ _
  have hB₀ : ∀ x ∈ Kφ, ‖GKEK.phaseMomentumPartial φ i x‖ ≤ B₀ := by
    intro x hx
    exact (hB x hx).trans (le_max_left _ _)
  have hHmeas : Measurable (fun z : GKEK.Pos d × GKEK.Pos d =>
      gradient U z.1 i * GKEK.phaseMomentumPartial φ i (GKEK.Phase.mk z.1 z.2)) := by
    have hq : Measurable (fun z : GKEK.Pos d × GKEK.Pos d => gradient U z.1 i) := by
      exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable.comp
        (hgradMeas.comp measurable_fst)
    have hx : Measurable (fun z : GKEK.Pos d × GKEK.Pos d =>
        GKEK.Phase.mk z.1 z.2) :=
      (poissonFlatnessGM_phaseMk_measurePreserving (d := d)).measurable
    exact hq.mul (hpartialCont'.measurable.comp hx)
  have hKq : ∀ z ∈ Kprod, z.1 ∈ GKEK.Phase.q '' Kφ := by
    intro z hz
    obtain ⟨x, hx, hzx⟩ := hz
    have hzphase : GKEK.Phase.mk z.1 z.2 = x := by
      rw [poissonFlatnessGM_phaseMk_eq_productHomeomorph]
      have heq : x = poissonFlatnessGM_productHomeomorph z := by
        simpa [poissonFlatnessGM_productHomeomorph] using
          congrArg poissonFlatnessGM_productHomeomorph hzx
      exact heq.symm
    refine ⟨x, hx, ?_⟩
    simpa [GKEK.Phase.q, GKEK.Phase.mk] using congrArg GKEK.Phase.q hzphase.symm
  have hbound : ∀ z ∈ Kprod,
      ‖gradient U z.1 i * GKEK.phaseMomentumPartial φ i
        (GKEK.Phase.mk z.1 z.2)‖ ≤ L * B₀ := by
    intro z hz
    have hq := hL z.1 (hKq z hz)
    have hp := hB₀ (GKEK.Phase.mk z.1 z.2) (by
      obtain ⟨x, hx, hzx⟩ := hz
      have hzphase : GKEK.Phase.mk z.1 z.2 = x := by
        rw [poissonFlatnessGM_phaseMk_eq_productHomeomorph]
        have heq : x = poissonFlatnessGM_productHomeomorph z := by
          simpa [poissonFlatnessGM_productHomeomorph] using
            congrArg poissonFlatnessGM_productHomeomorph hzx
        exact heq.symm
      simpa [hzphase] using hx)
    calc
      _ = ‖gradient U z.1 i‖ * ‖GKEK.phaseMomentumPartial φ i
          (GKEK.Phase.mk z.1 z.2)‖ := norm_mul _ _
      _ ≤ ‖gradient U z.1‖ * B₀ := by
        exact mul_le_mul (PiLp.norm_apply_le (x := gradient U z.1) i) hp
          (norm_nonneg _) (norm_nonneg _)
      _ ≤ L * B₀ := mul_le_mul_of_nonneg_right hq hB₀_nonneg
  letI instPoissonFlatnessGMCompactProductMeasure :
      IsFiniteMeasure (volume.restrict Kprod) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ]
    calc
      volume (Set.univ ∩ Kprod) ≤ volume Kprod := measure_mono Set.inter_subset_right
      _ < ⊤ := hKprod.measure_lt_top
  let H : GKEK.Pos d × GKEK.Pos d → ℝ := fun z =>
    gradient U z.1 i * GKEK.phaseMomentumPartial φ i (GKEK.Phase.mk z.1 z.2)
  have hboundAE : ∀ᵐ z ∂(volume.restrict Kprod), ‖H z‖ ≤ L * B₀ := by
    filter_upwards [ae_restrict_mem hKprod.measurableSet] with z hz
    exact hbound z hz
  have hHmem : MemLp H (⊤ : ℝ≥0∞) (volume.restrict Kprod) := by
    exact MemLp.of_bound (hHmeas.aestronglyMeasurable.restrict) (L * B₀) hboundAE
  have hHmemTwo : MemLp H (2 : ℝ≥0∞) (volume.restrict Kprod) :=
    hHmem.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ ⊤)
  have hHmemGlobal : MemLp H (2 : ℝ≥0∞) volume := by
    rw [memLp_iff, ← eLpNorm_restrict_eq_of_support_subset
      hHmeas.aestronglyMeasurable hsupport]
    exact hHmemTwo.eLpNorm_lt_top
  have hHintOn : Integrable H (volume.restrict Kprod) :=
    (hHmem.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ ⊤)).integrable (by norm_num)
  have hHint : Integrable H volume :=
    (integrableOn_iff_integrable_of_support_subset hsupport).mp hHintOn
  have hmp := poissonFlatnessGM_phaseMk_measurePreserving (d := d)
  have hme := poissonFlatnessGM_phaseMk_measurableEmbedding (d := d)
  have hchange : ∫ z : GKEK.Pos d × GKEK.Pos d, H z ∂volume =
      ∫ x : GKEK.Phase d, gradient U x.q i * GKEK.phaseMomentumPartial φ i x ∂volume := by
    simpa [H, GKEK.Phase.q, GKEK.Phase.mk] using hmp.integral_comp hme
      (fun x : GKEK.Phase d => gradient U x.q i * GKEK.phaseMomentumPartial φ i x)
  have hFubini := integral_prod H hHint
  have hsliceZero (q : GKEK.Pos d) :
      ∫ p : GKEK.Pos d, H (q, p) ∂volume = 0 := by
    let ηq : GKEK.Pos d → ℝ := fun p => φ (GKEK.Phase.mk q p)
    have hηq : ContDiff ℝ ∞ ηq := by
      have hmap : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk q p) := by
        change ContDiff ℝ ∞ (fun p : GKEK.Pos d => WithLp.toLp 2 (q, p))
        exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
      exact hφ.1.comp hmap
    let Kp : Set (GKEK.Pos d) := GKEK.Phase.p '' Kφ
    have hKp : IsCompact Kp := hKφ.image (by
      change Continuous (WithLp.snd : GKEK.Phase d → GKEK.Pos d)
      exact WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d))
    have hηqSupport : tsupport ηq ⊆ Kp := by
      apply closure_minimal ?_ hKp.isClosed
      intro p hp
      have hp' : φ (GKEK.Phase.mk q p) ≠ 0 := by simpa [ηq] using hp
      refine ⟨GKEK.Phase.mk q p, ?_, ?_⟩
      · exact subset_closure (by simpa [Function.mem_support] using hp')
      · simp [GKEK.Phase.mk, GKEK.Phase.p]
    have hηqCompact : HasCompactSupport ηq :=
      HasCompactSupport.of_support_subset_isCompact hKp
        (subset_closure.trans hηqSupport)
    have hsliceInt := poissonFlatnessGM_integral_partial_zero ηq hηq hηqCompact i
    have hderiv : ∀ p, GKEK.phaseMomentumPartial φ i (GKEK.Phase.mk q p) =
        fderiv ℝ ηq p (EuclideanSpace.single i 1) := by
      intro p
      rfl
    calc
      ∫ p : GKEK.Pos d, H (q, p) ∂volume =
          gradient U q i * ∫ p, fderiv ℝ ηq p (EuclideanSpace.single i 1) ∂volume := by
        simp only [H]
        rw [show (fun p : GKEK.Pos d =>
          gradient U q i * GKEK.phaseMomentumPartial φ i (GKEK.Phase.mk q p)) =
          fun p => gradient U q i * fderiv ℝ ηq p (EuclideanSpace.single i 1) by
            funext p
            rw [hderiv p]]
        rw [integral_const_mul]
      _ = 0 := by rw [hsliceInt]; simp
  have hforceInt : Integrable
      (fun x : GKEK.Phase d => gradient U x.q i * GKEK.phaseMomentumPartial φ i x) volume := by
    apply (hmp.integrable_comp_emb hme).mp
    change Integrable
      (fun z : GKEK.Pos d × GKEK.Pos d =>
        gradient U (GKEK.Phase.mk z.1 z.2).q i *
          GKEK.phaseMomentumPartial φ i (GKEK.Phase.mk z.1 z.2)) volume
    simpa [H, GKEK.Phase.q, GKEK.Phase.mk] using hHint
  have hforceMem : MemLp
      (fun x : GKEK.Phase d => gradient U x.q i * GKEK.phaseMomentumPartial φ i x)
      (2 : ℝ≥0∞) volume := by
    have hforceProdMem : MemLp
        (fun z : GKEK.Pos d × GKEK.Pos d =>
          gradient U (GKEK.Phase.mk z.1 z.2).q i *
            GKEK.phaseMomentumPartial φ i (GKEK.Phase.mk z.1 z.2))
        (2 : ℝ≥0∞) volume := by
      simpa [H, GKEK.Phase.q, GKEK.Phase.mk] using hHmemGlobal
    rw [← hmp.map_eq]
    exact (hme.memLp_map_measure_iff (g := fun x : GKEK.Phase d =>
      gradient U x.q i * GKEK.phaseMomentumPartial φ i x)).2 hforceProdMem
  refine ⟨hforceInt, hforceMem, ?_⟩
  calc
    ∫ x : GKEK.Phase d,
        gradient U x.q i * GKEK.phaseMomentumPartial φ i x ∂volume =
        ∫ z : GKEK.Pos d × GKEK.Pos d, H z ∂volume := hchange.symm
    _ = 0 := by
      have hFubini' : ∫ z : GKEK.Pos d × GKEK.Pos d, H z ∂volume =
          ∫ q : GKEK.Pos d, ∫ p : GKEK.Pos d, H (q, p) ∂volume ∂volume := by
        simpa only [Measure.volume_eq_prod] using hFubini
      rw [hFubini']
      simp [hsliceZero]

private theorem poissonFlatnessGM_productPcoord_derivQ {d : ℕ}
    (z : GKEK.Pos d × GKEK.Pos d) (i : Fin d) :
    fderiv ℝ (fun w : GKEK.Pos d × GKEK.Pos d => w.2 i) z
      (EuclideanSpace.single i 1, 0) = 0 := by
  let L : GKEK.Pos d × GKEK.Pos d →L[ℝ] ℝ :=
    (PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin d => ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (GKEK.Pos d) (GKEK.Pos d))
  have hf : (fun w : GKEK.Pos d × GKEK.Pos d => w.2 i) = L := by
    funext w
    simp [L, ContinuousLinearMap.comp_apply]
  rw [hf, (L.hasFDerivAt (x := z)).fderiv]
  change (0 : GKEK.Pos d).ofLp i = 0
  simp

private theorem poissonFlatnessGM_productPcoord_derivP {d : ℕ}
    (z : GKEK.Pos d × GKEK.Pos d) (i : Fin d) :
    fderiv ℝ (fun w : GKEK.Pos d × GKEK.Pos d => w.2 i) z
      (0, EuclideanSpace.single i 1) = 1 := by
  let L : GKEK.Pos d × GKEK.Pos d →L[ℝ] ℝ :=
    (PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin d => ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (GKEK.Pos d) (GKEK.Pos d))
  have hf : (fun w : GKEK.Pos d × GKEK.Pos d => w.2 i) = L := by
    funext w
    simp [L, ContinuousLinearMap.comp_apply]
  rw [hf, (L.hasFDerivAt (x := z)).fderiv]
  change (EuclideanSpace.single i (1 : ℝ)).ofLp i = 1
  simp

private theorem poissonFlatnessGM_integral_productPcoord_mul_partialQ_zero {d : ℕ}
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (i : Fin d) :
    ∫ z : GKEK.Pos d × GKEK.Pos d,
      z.2 i * fderiv ℝ η z (EuclideanSpace.single i 1, 0) ∂volume = 0 := by
  let f : GKEK.Pos d × GKEK.Pos d → ℝ := fun z => z.2 i
  let v : GKEK.Pos d × GKEK.Pos d := (EuclideanSpace.single i 1, 0)
  have hfcont : Continuous f := by
    exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp continuous_snd
  have hηInt : Integrable η volume := hη.continuous.integrable_of_hasCompactSupport hηc
  have hderivCont : Continuous (fun z => fderiv ℝ η z v) := by
    exact hη.continuous_fderiv_apply (by norm_num) |>.comp
      (continuous_id.prodMk continuous_const)
  have hderivComp : HasCompactSupport (fun z => fderiv ℝ η z v) := hηc.fderiv_apply ℝ v
  have hprodCont : Continuous (fun z => f z * fderiv ℝ η z v) := hfcont.mul hderivCont
  have hprodComp : HasCompactSupport (fun z => f z * fderiv ℝ η z v) :=
    HasCompactSupport.of_support_subset_isCompact hderivComp.isCompact
      ((Function.support_mul_subset_right _ _).trans (fun z hz => subset_closure hz))
  have hprodInt : Integrable (fun z => f z * fderiv ℝ η z v) volume :=
    hprodCont.integrable_of_hasCompactSupport hprodComp
  have hfgCont : Continuous (fun z => f z * η z) := hfcont.mul hη.continuous
  have hfgComp : HasCompactSupport (fun z => f z * η z) :=
    HasCompactSupport.of_support_subset_isCompact hηc.isCompact
      ((Function.support_mul_subset_right _ _).trans (fun z hz => subset_closure hz))
  have hfgInt : Integrable (fun z => f z * η z) volume :=
    hfgCont.integrable_of_hasCompactSupport hfgComp
  have hcoord : ∀ z, fderiv ℝ f z v = 0 := by
    intro z
    exact poissonFlatnessGM_productPcoord_derivQ z i
  let L : GKEK.Pos d × GKEK.Pos d →L[ℝ] ℝ :=
    (PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin d => ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (GKEK.Pos d) (GKEK.Pos d))
  have hfL : f = L := by
    funext z
    simp [f, L, ContinuousLinearMap.comp_apply]
  have hfdiff : Differentiable ℝ f := by
    intro z
    rw [hfL]
    exact (L.hasFDerivAt (x := z)).differentiableAt
  have hηIntProd : Integrable η (volume.prod volume) := by
    simpa only [Measure.volume_eq_prod] using hηInt
  have hprodIntProd : Integrable (fun z => f z * fderiv ℝ η z v)
      (volume.prod volume) := by
    simpa only [Measure.volume_eq_prod] using hprodInt
  have hfgIntProd : Integrable (fun z => f z * η z) (volume.prod volume) := by
    simpa only [Measure.volume_eq_prod] using hfgInt
  have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume.prod volume) (f := f) (g := η) (v := v)
    (by simp [hcoord])
    (by simpa [f, v] using hprodIntProd)
    (by simpa [f] using hfgIntProd)
    (by intro z hz; exact hfdiff z)
    (by intro z hz; exact hη.differentiable (by norm_num) z)
  calc
    ∫ z, z.2 i * fderiv ℝ η z (EuclideanSpace.single i 1, 0) ∂volume =
        ∫ z, f z * fderiv ℝ η z v ∂volume := by rfl
    _ = -∫ z, fderiv ℝ f z v * η z ∂volume := hIBP
    _ = 0 := by simp [hcoord]

private theorem poissonFlatnessGM_integral_productPcoord_mul_partialP {d : ℕ}
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (i : Fin d) :
    ∫ z : GKEK.Pos d × GKEK.Pos d,
      z.2 i * fderiv ℝ η z (0, EuclideanSpace.single i 1) ∂volume =
        -∫ z, η z ∂volume := by
  let f : GKEK.Pos d × GKEK.Pos d → ℝ := fun z => z.2 i
  let v : GKEK.Pos d × GKEK.Pos d := (0, EuclideanSpace.single i 1)
  have hfcont : Continuous f := by
    exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp continuous_snd
  have hηInt : Integrable η volume := hη.continuous.integrable_of_hasCompactSupport hηc
  have hderivCont : Continuous (fun z => fderiv ℝ η z v) := by
    exact hη.continuous_fderiv_apply (by norm_num) |>.comp
      (continuous_id.prodMk continuous_const)
  have hderivComp : HasCompactSupport (fun z => fderiv ℝ η z v) := hηc.fderiv_apply ℝ v
  have hprodCont : Continuous (fun z => f z * fderiv ℝ η z v) := hfcont.mul hderivCont
  have hprodComp : HasCompactSupport (fun z => f z * fderiv ℝ η z v) :=
    HasCompactSupport.of_support_subset_isCompact hderivComp.isCompact
      ((Function.support_mul_subset_right _ _).trans (fun z hz => subset_closure hz))
  have hprodInt : Integrable (fun z => f z * fderiv ℝ η z v) volume :=
    hprodCont.integrable_of_hasCompactSupport hprodComp
  have hfgCont : Continuous (fun z => f z * η z) := hfcont.mul hη.continuous
  have hfgComp : HasCompactSupport (fun z => f z * η z) :=
    HasCompactSupport.of_support_subset_isCompact hηc.isCompact
      ((Function.support_mul_subset_right _ _).trans (fun z hz => subset_closure hz))
  have hfgInt : Integrable (fun z => f z * η z) volume :=
    hfgCont.integrable_of_hasCompactSupport hfgComp
  have hcoord : ∀ z, fderiv ℝ f z v = 1 := by
    intro z
    exact poissonFlatnessGM_productPcoord_derivP z i
  let L : GKEK.Pos d × GKEK.Pos d →L[ℝ] ℝ :=
    (PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin d => ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (GKEK.Pos d) (GKEK.Pos d))
  have hfL : f = L := by
    funext z
    simp [f, L, ContinuousLinearMap.comp_apply]
  have hfdiff : Differentiable ℝ f := by
    intro z
    rw [hfL]
    exact (L.hasFDerivAt (x := z)).differentiableAt
  have hηIntProd : Integrable η (volume.prod volume) := by
    simpa only [Measure.volume_eq_prod] using hηInt
  have hprodIntProd : Integrable (fun z => f z * fderiv ℝ η z v)
      (volume.prod volume) := by
    simpa only [Measure.volume_eq_prod] using hprodInt
  have hfgIntProd : Integrable (fun z => f z * η z) (volume.prod volume) := by
    simpa only [Measure.volume_eq_prod] using hfgInt
  have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume.prod volume) (f := f) (g := η) (v := v)
    (by simpa [hcoord] using hηIntProd)
    (by simpa [f, v] using hprodIntProd)
    (by simpa [f] using hfgIntProd)
    (by intro z hz; exact hfdiff z)
    (by intro z hz; exact hη.differentiable (by norm_num) z)
  calc
    ∫ z, z.2 i * fderiv ℝ η z (0, EuclideanSpace.single i 1) ∂volume =
        ∫ z, f z * fderiv ℝ η z v ∂volume := by rfl
    _ = -∫ z, fderiv ℝ f z v * η z ∂volume := hIBP
    _ = -∫ z, η z ∂volume := by simp [hcoord]

private theorem poissonFlatnessGM_integral_product_partial_zero {d : ℕ}
    (g : GKEK.Pos d × GKEK.Pos d → ℝ) (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (v : GKEK.Pos d × GKEK.Pos d) :
    ∫ z : GKEK.Pos d × GKEK.Pos d, fderiv ℝ g z v ∂volume = 0 := by
  have hderivCont : Continuous (fun z => fderiv ℝ g z v) := by
    exact hg.continuous_fderiv_apply (by norm_num) |>.comp
      (continuous_id.prodMk continuous_const)
  have hderivComp : HasCompactSupport (fun z => fderiv ℝ g z v) := hgc.fderiv_apply ℝ v
  have hderivInt : Integrable (fun z => fderiv ℝ g z v) volume :=
    hderivCont.integrable_of_hasCompactSupport hderivComp
  have hgInt : Integrable g volume := hg.continuous.integrable_of_hasCompactSupport hgc
  have hgIntProd : Integrable g (volume.prod volume) := by
    simpa only [Measure.volume_eq_prod] using hgInt
  have hderivIntProd : Integrable (fun z => fderiv ℝ g z v) (volume.prod volume) := by
    simpa only [Measure.volume_eq_prod] using hderivInt
  have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume.prod volume) (f := fun _ : GKEK.Pos d × GKEK.Pos d => (1 : ℝ))
    (g := g) (v := v)
    (by simp)
    (by simpa using hderivIntProd)
    (by simpa using hgIntProd)
    (by intro z hz; exact differentiableAt_const _)
    (by intro z hz; exact hg.differentiable (by norm_num) z)
  have hIBP' : ∫ z : GKEK.Pos d × GKEK.Pos d,
      (1 : ℝ) * fderiv ℝ g z v ∂volume =
      -∫ z, fderiv ℝ (fun _ : GKEK.Pos d × GKEK.Pos d => (1 : ℝ)) z v * g z ∂volume := by
    simpa only [Measure.volume_eq_prod] using hIBP
  simpa [fderiv_const] using hIBP'

private theorem poissonFlatnessGM_productSecondPPartial_eq_fderiv {d : ℕ}
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (hη : ContDiff ℝ ∞ η)
    (q p : GKEK.Pos d) (i : Fin d) :
    fderiv ℝ (fun y => fderiv ℝ (fun y' => η (q, y')) y
      (EuclideanSpace.single i 1)) p (EuclideanSpace.single i 1) =
      fderiv ℝ (fun z => fderiv ℝ η z (0, EuclideanSpace.single i 1))
        (q, p) (0, EuclideanSpace.single i 1) := by
  let v : GKEK.Pos d × GKEK.Pos d := (0, EuclideanSpace.single i 1)
  let g : GKEK.Pos d × GKEK.Pos d → ℝ := fun z => fderiv ℝ η z v
  have hg : ContDiff ℝ ∞ g := by
    have h := hη.contDiff_fderiv_apply (m := ∞) (by simp)
    have hcomp : ContDiff ℝ ∞ (fun z : GKEK.Pos d × GKEK.Pos d => (z, v)) :=
      contDiff_id.prodMk contDiff_const
    exact h.comp hcomp
  have hfun : (fun y => fderiv ℝ (fun y' => η (q, y')) y
      (EuclideanSpace.single i 1)) = fun y => g (q, y) := by
    funext y
    exact poissonFlatnessGM_productPPartial_eq_fderiv η hη q y i
  calc
    fderiv ℝ (fun y => fderiv ℝ (fun y' => η (q, y')) y
        (EuclideanSpace.single i 1)) p (EuclideanSpace.single i 1) =
      fderiv ℝ (fun y => g (q, y)) p (EuclideanSpace.single i 1) := by
        rw [hfun]
    _ = fderiv ℝ g (q, p) (0, EuclideanSpace.single i 1) := by
      exact poissonFlatnessGM_productPPartial_eq_fderiv g hg q p i

private theorem poissonFlatnessGM_integrable_product_coord_mul_partial {d : ℕ}
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (i : Fin d)
    (v : GKEK.Pos d × GKEK.Pos d) :
    Integrable (fun z => z.2 i * fderiv ℝ η z v) volume := by
  have hcoord : Continuous (fun z : GKEK.Pos d × GKEK.Pos d => z.2 i) := by
    exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp continuous_snd
  have hderivCont : Continuous (fun z => fderiv ℝ η z v) := by
    exact hη.continuous_fderiv_apply (by norm_num) |>.comp
      (continuous_id.prodMk continuous_const)
  have hderivComp : HasCompactSupport (fun z => fderiv ℝ η z v) := hηc.fderiv_apply ℝ v
  have hprodCont : Continuous (fun z => z.2 i * fderiv ℝ η z v) := hcoord.mul hderivCont
  have hprodComp : HasCompactSupport (fun z => z.2 i * fderiv ℝ η z v) :=
    HasCompactSupport.of_support_subset_isCompact hderivComp.isCompact
      ((Function.support_mul_subset_right _ _).trans (fun z hz => subset_closure hz))
  exact hprodCont.integrable_of_hasCompactSupport hprodComp

private theorem poissonFlatnessGM_memLp_product_coord_mul_partial {d : ℕ}
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (i : Fin d)
    (v : GKEK.Pos d × GKEK.Pos d) :
    MemLp (fun z => z.2 i * fderiv ℝ η z v) (2 : ℝ≥0∞) volume := by
  have hcoord : Continuous (fun z : GKEK.Pos d × GKEK.Pos d => z.2 i) := by
    exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp continuous_snd
  have hderivCont : Continuous (fun z => fderiv ℝ η z v) := by
    exact hη.continuous_fderiv_apply (by norm_num) |>.comp
      (continuous_id.prodMk continuous_const)
  have hderivComp : HasCompactSupport (fun z => fderiv ℝ η z v) := hηc.fderiv_apply ℝ v
  have hprodCont : Continuous (fun z => z.2 i * fderiv ℝ η z v) := hcoord.mul hderivCont
  have hprodComp : HasCompactSupport (fun z => z.2 i * fderiv ℝ η z v) :=
    HasCompactSupport.of_support_subset_isCompact hderivComp.isCompact
      ((Function.support_mul_subset_right _ _).trans (fun z hz => subset_closure hz))
  exact hprodCont.memLp_of_hasCompactSupport hprodComp

private theorem poissonFlatnessGM_integrable_product_secondPPartial {d : ℕ}
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (i : Fin d) :
    Integrable (fun z => fderiv ℝ (fun z' => fderiv ℝ η z'
      (0, EuclideanSpace.single i 1)) z (0, EuclideanSpace.single i 1)) volume := by
  let g : GKEK.Pos d × GKEK.Pos d → ℝ := fun z =>
    fderiv ℝ η z (0, EuclideanSpace.single i 1)
  have hg : ContDiff ℝ ∞ g := by
    have h := hη.contDiff_fderiv_apply (m := ∞) (by simp)
    exact h.comp (contDiff_id.prodMk contDiff_const)
  have hgc : HasCompactSupport g := hηc.fderiv_apply ℝ (0, EuclideanSpace.single i 1)
  have hderivCont : Continuous (fun z => fderiv ℝ g z (0, EuclideanSpace.single i 1)) := by
    exact hg.continuous_fderiv_apply (by norm_num) |>.comp
      (continuous_id.prodMk continuous_const)
  have hderivComp : HasCompactSupport
      (fun z => fderiv ℝ g z (0, EuclideanSpace.single i 1)) :=
    hgc.fderiv_apply ℝ (0, EuclideanSpace.single i 1)
  exact hderivCont.integrable_of_hasCompactSupport hderivComp

private theorem poissonFlatnessGM_memLp_product_secondPPartial {d : ℕ}
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (i : Fin d) :
    MemLp (fun z => fderiv ℝ (fun z' => fderiv ℝ η z'
      (0, EuclideanSpace.single i 1)) z (0, EuclideanSpace.single i 1))
      (2 : ℝ≥0∞) volume := by
  let v : GKEK.Pos d × GKEK.Pos d := (0, EuclideanSpace.single i 1)
  let g : GKEK.Pos d × GKEK.Pos d → ℝ := fun z => fderiv ℝ η z v
  have hg : ContDiff ℝ ∞ g := by
    have h := hη.contDiff_fderiv_apply (m := ∞) (by simp)
    exact h.comp (contDiff_id.prodMk contDiff_const)
  have hgc : HasCompactSupport g := hηc.fderiv_apply ℝ v
  have hderivCont : Continuous (fun z => fderiv ℝ g z v) := by
    exact hg.continuous_fderiv_apply (by norm_num) |>.comp
      (continuous_id.prodMk continuous_const)
  have hderivComp : HasCompactSupport (fun z => fderiv ℝ g z v) := hgc.fderiv_apply ℝ v
  exact hderivCont.memLp_of_hasCompactSupport hderivComp

private theorem poissonFlatnessGM_forwardAdjointProductDeriv {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ)
    (q p : GKEK.Pos d) :
    -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ (GKEK.Phase.mk q p) =
      (∑ i : Fin d, p i * fderiv ℝ
        (fun z : GKEK.Pos d × GKEK.Pos d => φ (GKEK.Phase.mk z.1 z.2))
          (q, p) (EuclideanSpace.single i 1, 0)) -
      (∑ i : Fin d, gradient U q i * fderiv ℝ
        (fun z : GKEK.Pos d × GKEK.Pos d => φ (GKEK.Phase.mk z.1 z.2))
          (q, p) (0, EuclideanSpace.single i 1)) -
      γ * (∑ i : Fin d, p i * fderiv ℝ
        (fun z : GKEK.Pos d × GKEK.Pos d => φ (GKEK.Phase.mk z.1 z.2))
          (q, p) (0, EuclideanSpace.single i 1)) -
      γ * (d : ℝ) * φ (GKEK.Phase.mk q p) -
      ε * γ * (∑ i : Fin d,
        fderiv ℝ (fun z : GKEK.Pos d × GKEK.Pos d =>
          fderiv ℝ (fun z' : GKEK.Pos d × GKEK.Pos d => φ (GKEK.Phase.mk z'.1 z'.2))
            z (0, EuclideanSpace.single i 1))
          (q, p) (0, EuclideanSpace.single i 1)) := by
  have hη := poissonFlatnessGM_productTest φ hφ
  rw [poissonFlatnessGM_forwardAdjointProduct U γ ε φ hφ q p]
  simp_rw [poissonFlatnessGM_productQPartial_eq_fderiv
    (fun z : GKEK.Pos d × GKEK.Pos d => φ (GKEK.Phase.mk z.1 z.2)) hη.1 q p]
  simp_rw [poissonFlatnessGM_productPPartial_eq_fderiv
    (fun z : GKEK.Pos d × GKEK.Pos d => φ (GKEK.Phase.mk z.1 z.2)) hη.1 q p]
  simp_rw [poissonFlatnessGM_productSecondPPartial_eq_fderiv
    (fun z : GKEK.Pos d × GKEK.Pos d => φ (GKEK.Phase.mk z.1 z.2)) hη.1 q p]

private theorem poissonFlatnessGM_integrable_finset_sum {ι α : Type*}
    [MeasurableSpace α] {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have htail : ∀ i ∈ s, Integrable (f i) μ := fun i hi => hf i (by simp [hi])
      have hadd := (hf a (by simp [ha])).add (ih htail)
      convert hadd using 1
      ext x
      simp [Finset.sum_insert, ha]

private theorem poissonFlatnessGM_memLp_finset_sum {ι α : Type*}
    [MeasurableSpace α] {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ)
    (p : ℝ≥0∞) (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x => ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have htail : ∀ i ∈ s, MemLp (f i) p μ := fun i hi => hf i (by simp [hi])
      have hsum := (hf a (by simp [ha])).add (ih htail)
      convert hsum using 1
      ext x
      simp [Finset.sum_insert, ha]

private theorem poissonFlatnessGM_integral_finset_sum {ι α : Type*}
    [MeasurableSpace α] {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have htail : ∀ i ∈ s, Integrable (f i) μ := fun i hi => hf i (by simp [hi])
      calc
        ∫ x, (∑ i ∈ insert a s, f i x) ∂μ =
            ∫ x, (f a x + ∑ i ∈ s, f i x) ∂μ := by
              congr 1
              ext x
              simp [Finset.sum_insert, ha]
        _ = (∫ x, f a x ∂μ) + ∫ x, (∑ i ∈ s, f i x) ∂μ :=
          integral_add (hf a (by simp [ha])) (poissonFlatnessGM_integrable_finset_sum s f htail)
        _ = (∫ x, f a x ∂μ) + ∑ i ∈ s, ∫ x, f i x ∂μ := by rw [ih htail]
        _ = ∑ i ∈ insert a s, ∫ x, f i x ∂μ := by simp [Finset.sum_insert, ha]

private theorem poissonFlatnessGM_integral_forwardAdjoint_zero {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε : ℝ) (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    Integrable (fun x => -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) volume ∧
      MemLp (fun x => -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x)
        (2 : ℝ≥0∞) volume ∧
      ∫ x, -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ∂volume = 0 := by
  let η : GKEK.Pos d × GKEK.Pos d → ℝ := fun z => φ (GKEK.Phase.mk z.1 z.2)
  have hη := poissonFlatnessGM_productTest φ hφ
  let vq (i : Fin d) : GKEK.Pos d × GKEK.Pos d := (EuclideanSpace.single i 1, 0)
  let vp (i : Fin d) : GKEK.Pos d × GKEK.Pos d := (0, EuclideanSpace.single i 1)
  let t (i : Fin d) (z : GKEK.Pos d × GKEK.Pos d) :=
    z.2 i * fderiv ℝ η z (vq i)
  let b (i : Fin d) (z : GKEK.Pos d × GKEK.Pos d) :=
    gradient U z.1 i * fderiv ℝ η z (vp i)
  let s (i : Fin d) (z : GKEK.Pos d × GKEK.Pos d) :=
    z.2 i * fderiv ℝ η z (vp i)
  let l (i : Fin d) (z : GKEK.Pos d × GKEK.Pos d) :=
    fderiv ℝ (fun z' => fderiv ℝ η z' (vp i)) z (vp i)
  let A : GKEK.Pos d × GKEK.Pos d → ℝ := fun z =>
    -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ (GKEK.Phase.mk z.1 z.2)
  have hformula : A = fun z =>
      (∑ i : Fin d, t i z) - (∑ i : Fin d, b i z) -
        γ * (∑ i : Fin d, s i z) - γ * (d : ℝ) * η z -
        ε * γ * (∑ i : Fin d, l i z) := by
    funext z
    have h := poissonFlatnessGM_forwardAdjointProductDeriv U γ ε φ hφ z.1 z.2
    simpa [A, t, b, s, l, η, vq, vp, GKEK.Phase.mk] using h
  have htInt : ∀ i, Integrable (t i) volume := by
    intro i
    exact poissonFlatnessGM_integrable_product_coord_mul_partial η hη.1 hη.2 i (vq i)
  have hbPhase : ∀ i,
      Integrable (fun x : GKEK.Phase d => gradient U x.q i *
        GKEK.phaseMomentumPartial φ i x) volume ∧
      MemLp (fun x : GKEK.Phase d => gradient U x.q i *
        GKEK.phaseMomentumPartial φ i x) (2 : ℝ≥0∞) volume ∧
      ∫ x, gradient U x.q i * GKEK.phaseMomentumPartial φ i x ∂volume = 0 := by
    intro i
    exact poissonFlatnessGM_integral_forcePartial_zero U hUlip φ hφ i
  have hbInt : ∀ i, Integrable (b i) volume := by
    intro i
    have hc := (poissonFlatnessGM_phaseMk_measurePreserving (d := d)).integrable_comp_of_integrable
      (hbPhase i).1
    have heq : b i = fun z : GKEK.Pos d × GKEK.Pos d =>
        gradient U z.1 i * GKEK.phaseMomentumPartial φ i (GKEK.Phase.mk z.1 z.2) := by
      funext z
      change gradient U z.1 i * fderiv ℝ η z (vp i) =
        gradient U z.1 i * fderiv ℝ (fun p => φ (GKEK.Phase.mk z.1 p)) z.2
          (EuclideanSpace.single i 1)
      rw [← poissonFlatnessGM_productPPartial_eq_fderiv η hη.1 z.1 z.2 i]
    rw [heq]
    exact hc
  have hbMem : ∀ i, MemLp (b i) (2 : ℝ≥0∞) volume := by
    intro i
    have hcomp := (hbPhase i).2.1.comp_measurePreserving
      (poissonFlatnessGM_phaseMk_measurePreserving (d := d))
    have heq : b i = fun z : GKEK.Pos d × GKEK.Pos d =>
        gradient U z.1 i * GKEK.phaseMomentumPartial φ i (GKEK.Phase.mk z.1 z.2) := by
      funext z
      change gradient U z.1 i * fderiv ℝ η z (vp i) =
        gradient U z.1 i * fderiv ℝ (fun p => φ (GKEK.Phase.mk z.1 p)) z.2
          (EuclideanSpace.single i 1)
      rw [← poissonFlatnessGM_productPPartial_eq_fderiv η hη.1 z.1 z.2 i]
    rw [heq]
    exact hcomp
  have hsInt : ∀ i, Integrable (s i) volume := by
    intro i
    exact poissonFlatnessGM_integrable_product_coord_mul_partial η hη.1 hη.2 i (vp i)
  have hηInt : Integrable η volume := hη.1.continuous.integrable_of_hasCompactSupport hη.2
  have hlInt : ∀ i, Integrable (l i) volume := by
    intro i
    exact poissonFlatnessGM_integrable_product_secondPPartial η hη.1 hη.2 i
  have htsumInt : Integrable (fun z => ∑ i : Fin d, t i z) volume :=
    poissonFlatnessGM_integrable_finset_sum Finset.univ (fun i => t i)
      (by intro i hi; exact htInt i)
  have hbsumInt : Integrable (fun z => ∑ i : Fin d, b i z) volume :=
    poissonFlatnessGM_integrable_finset_sum Finset.univ (fun i => b i)
      (by intro i hi; exact hbInt i)
  have hssumInt : Integrable (fun z => ∑ i : Fin d, s i z) volume :=
    poissonFlatnessGM_integrable_finset_sum Finset.univ (fun i => s i)
      (by intro i hi; exact hsInt i)
  have hlsumInt : Integrable (fun z => ∑ i : Fin d, l i z) volume :=
    poissonFlatnessGM_integrable_finset_sum Finset.univ (fun i => l i)
      (by intro i hi; exact hlInt i)
  have htsumMem : MemLp (fun z => ∑ i : Fin d, t i z) (2 : ℝ≥0∞) volume :=
    poissonFlatnessGM_memLp_finset_sum Finset.univ (fun i => t i) 2
      (by
        intro i hi
        simpa [t, vq] using
          (poissonFlatnessGM_memLp_product_coord_mul_partial η hη.1 hη.2 i (vq i)))
  have hbsumMem : MemLp (fun z => ∑ i : Fin d, b i z) (2 : ℝ≥0∞) volume :=
    poissonFlatnessGM_memLp_finset_sum Finset.univ (fun i => b i) 2
      (by intro i hi; exact hbMem i)
  have hssumMem : MemLp (fun z => ∑ i : Fin d, s i z) (2 : ℝ≥0∞) volume :=
    poissonFlatnessGM_memLp_finset_sum Finset.univ (fun i => s i) 2
      (by
        intro i hi
        simpa [s, vp] using
          (poissonFlatnessGM_memLp_product_coord_mul_partial η hη.1 hη.2 i (vp i)))
  have hlsumMem : MemLp (fun z => ∑ i : Fin d, l i z) (2 : ℝ≥0∞) volume :=
    poissonFlatnessGM_memLp_finset_sum Finset.univ (fun i => l i) 2
      (by
        intro i hi
        simpa [l, vp] using poissonFlatnessGM_memLp_product_secondPPartial η hη.1 hη.2 i)
  have hηMem : MemLp η (2 : ℝ≥0∞) volume := hη.1.continuous.memLp_of_hasCompactSupport hη.2
  have hAInt : Integrable A volume := by
    rw [hformula]
    exact (((((htsumInt.sub hbsumInt).sub (hssumInt.const_mul γ)).sub
      (hηInt.const_mul (γ * (d : ℝ)))).sub (hlsumInt.const_mul (ε * γ))))
  have hAMem : MemLp A (2 : ℝ≥0∞) volume := by
    rw [hformula]
    exact (((((htsumMem.sub hbsumMem).sub (hssumMem.const_mul γ)).sub
      (hηMem.const_mul (γ * (d : ℝ)))).sub (hlsumMem.const_mul (ε * γ))))
  have htZero : ∀ i, ∫ z, t i z ∂volume = 0 := by
    intro i
    exact poissonFlatnessGM_integral_productPcoord_mul_partialQ_zero η hη.1 hη.2 i
  have hbZero : ∀ i, ∫ z, b i z ∂volume = 0 := by
    intro i
    have hmp := poissonFlatnessGM_phaseMk_measurePreserving (d := d)
    have hme := poissonFlatnessGM_phaseMk_measurableEmbedding (d := d)
    have hchange : ∫ z : GKEK.Pos d × GKEK.Pos d,
        gradient U z.1 i * GKEK.phaseMomentumPartial φ i (GKEK.Phase.mk z.1 z.2) ∂volume =
        ∫ x : GKEK.Phase d, gradient U x.q i * GKEK.phaseMomentumPartial φ i x ∂volume := by
      exact hmp.integral_comp hme
        (fun x : GKEK.Phase d => gradient U x.q i * GKEK.phaseMomentumPartial φ i x)
    calc
      ∫ z, b i z ∂volume =
          ∫ z : GKEK.Pos d × GKEK.Pos d,
            gradient U z.1 i * GKEK.phaseMomentumPartial φ i (GKEK.Phase.mk z.1 z.2) ∂volume := by
              have heq : b i = fun z : GKEK.Pos d × GKEK.Pos d =>
                  gradient U z.1 i * GKEK.phaseMomentumPartial φ i
                    (GKEK.Phase.mk z.1 z.2) := by
                funext z
                change gradient U z.1 i * fderiv ℝ η z (vp i) =
                  gradient U z.1 i * fderiv ℝ (fun p => φ (GKEK.Phase.mk z.1 p)) z.2
                    (EuclideanSpace.single i 1)
                rw [← poissonFlatnessGM_productPPartial_eq_fderiv η hη.1 z.1 z.2 i]
              rw [heq]
      _ = 0 := by rw [hchange]; exact (hbPhase i).2.2
  have hsFormula : ∀ i, ∫ z, s i z ∂volume = -∫ z, η z ∂volume := by
    intro i
    exact poissonFlatnessGM_integral_productPcoord_mul_partialP η hη.1 hη.2 i
  have hlZero : ∀ i, ∫ z, l i z ∂volume = 0 := by
    intro i
    exact poissonFlatnessGM_integral_product_partial_zero
      (fun z => fderiv ℝ η z (vp i))
      (by
        have h := hη.1.contDiff_fderiv_apply (m := ∞) (by simp)
        exact h.comp (contDiff_id.prodMk contDiff_const))
      (hη.2.fderiv_apply ℝ (vp i)) (vp i)
  have htsumZero : ∫ z, (∑ i : Fin d, t i z) ∂volume = 0 := by
    rw [poissonFlatnessGM_integral_finset_sum Finset.univ (fun i => t i)
      (by intro i hi; exact htInt i)]
    simp [htZero]
  have hbsumZero : ∫ z, (∑ i : Fin d, b i z) ∂volume = 0 := by
    rw [poissonFlatnessGM_integral_finset_sum Finset.univ (fun i => b i)
      (by intro i hi; exact hbInt i)]
    simp [hbZero]
  have hssum : ∫ z, (∑ i : Fin d, s i z) ∂volume =
      -(d : ℝ) * ∫ z, η z ∂volume := by
    rw [poissonFlatnessGM_integral_finset_sum Finset.univ (fun i => s i)
      (by intro i hi; exact hsInt i)]
    simp_rw [hsFormula]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hlsumZero : ∫ z, (∑ i : Fin d, l i z) ∂volume = 0 := by
    rw [poissonFlatnessGM_integral_finset_sum Finset.univ (fun i => l i)
      (by intro i hi; exact hlInt i)]
    simp [hlZero]
  refine ⟨?_, ?_, ?_⟩
  · let hmp := poissonFlatnessGM_phaseMk_measurePreserving (d := d)
    let hme := poissonFlatnessGM_phaseMk_measurableEmbedding (d := d)
    have hAcomp : Integrable
        ((fun x : GKEK.Phase d => -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∘
          fun z : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk z.1 z.2) volume ↔
        Integrable (fun x : GKEK.Phase d =>
          -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) volume := by
      exact hmp.integrable_comp_emb (g := fun x : GKEK.Phase d =>
        -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) hme
    have hAIntComp : Integrable
        ((fun x : GKEK.Phase d => -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∘
          fun z : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk z.1 z.2) volume := by
      change Integrable A volume
      exact hAInt
    exact hAcomp.mp hAIntComp
  · let hmp := poissonFlatnessGM_phaseMk_measurePreserving (d := d)
    let hme := poissonFlatnessGM_phaseMk_measurableEmbedding (d := d)
    have hACompMem : MemLp
        ((fun x : GKEK.Phase d => -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∘
          fun z : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk z.1 z.2)
        (2 : ℝ≥0∞) volume := by
      change MemLp A (2 : ℝ≥0∞) volume
      exact hAMem
    rw [← hmp.map_eq]
    exact (hme.memLp_map_measure_iff (g := fun x : GKEK.Phase d =>
      -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x)).2 hACompMem
  · have hchange := (poissonFlatnessGM_phaseMk_measurePreserving (d := d)).integral_comp
      (poissonFlatnessGM_phaseMk_measurableEmbedding (d := d))
      (fun x : GKEK.Phase d => -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x)
    calc
      ∫ x : GKEK.Phase d, -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ∂volume =
          ∫ z : GKEK.Pos d × GKEK.Pos d, A z ∂volume := by
            symm
            simpa [A, GKEK.Phase.mk] using hchange
      _ = 0 := by
        rw [hformula]
        change ∫ z : GKEK.Pos d × GKEK.Pos d,
          (∑ i : Fin d, t i z) - (∑ i : Fin d, b i z) -
            γ * (∑ i : Fin d, s i z) - γ * (d : ℝ) * η z -
              ε * γ * (∑ i : Fin d, l i z) ∂volume = 0
        have hsub1 : ∫ z, (∑ i : Fin d, t i z) - (∑ i : Fin d, b i z) ∂volume =
            (∫ z, ∑ i : Fin d, t i z ∂volume) - (∫ z, ∑ i : Fin d, b i z ∂volume) :=
          integral_sub htsumInt hbsumInt
        have hsub2 : ∫ z, (∑ i : Fin d, t i z) - (∑ i : Fin d, b i z) -
            γ * (∑ i : Fin d, s i z) ∂volume =
            ((∫ z, ∑ i : Fin d, t i z ∂volume) -
              (∫ z, ∑ i : Fin d, b i z ∂volume)) -
              (∫ z, γ * (∑ i : Fin d, s i z) ∂volume) := by
          calc
            _ = (∫ z, (∑ i : Fin d, t i z) - (∑ i : Fin d, b i z) ∂volume) -
                (∫ z, γ * (∑ i : Fin d, s i z) ∂volume) :=
                  integral_sub (htsumInt.sub hbsumInt) (hssumInt.const_mul γ)
            _ = _ := by rw [hsub1]
        have hsub3 : ∫ z, (∑ i : Fin d, t i z) - (∑ i : Fin d, b i z) -
            γ * (∑ i : Fin d, s i z) - γ * (d : ℝ) * η z ∂volume =
            (((∫ z, ∑ i : Fin d, t i z ∂volume) -
              (∫ z, ∑ i : Fin d, b i z ∂volume)) -
              (∫ z, γ * (∑ i : Fin d, s i z) ∂volume)) -
              (∫ z, γ * (d : ℝ) * η z ∂volume) := by
          calc
            _ = (∫ z, (∑ i : Fin d, t i z) - (∑ i : Fin d, b i z) -
                γ * (∑ i : Fin d, s i z) ∂volume) -
                (∫ z, γ * (d : ℝ) * η z ∂volume) :=
                  integral_sub ((htsumInt.sub hbsumInt).sub (hssumInt.const_mul γ))
                    (hηInt.const_mul (γ * (d : ℝ)))
            _ = _ := by rw [hsub2]
        have hsub4 : ∫ z, (∑ i : Fin d, t i z) - (∑ i : Fin d, b i z) -
            γ * (∑ i : Fin d, s i z) - γ * (d : ℝ) * η z -
            ε * γ * (∑ i : Fin d, l i z) ∂volume =
            (((((∫ z, ∑ i : Fin d, t i z ∂volume) -
              (∫ z, ∑ i : Fin d, b i z ∂volume)) -
              (∫ z, γ * (∑ i : Fin d, s i z) ∂volume)) -
              (∫ z, γ * (d : ℝ) * η z ∂volume)) -
              (∫ z, ε * γ * (∑ i : Fin d, l i z) ∂volume)) := by
          calc
            _ = (∫ z, (∑ i : Fin d, t i z) - (∑ i : Fin d, b i z) -
                γ * (∑ i : Fin d, s i z) - γ * (d : ℝ) * η z ∂volume) -
                (∫ z, ε * γ * (∑ i : Fin d, l i z) ∂volume) :=
                  integral_sub ((((htsumInt.sub hbsumInt).sub (hssumInt.const_mul γ)).sub
                    (hηInt.const_mul (γ * (d : ℝ))))) (hlsumInt.const_mul (ε * γ))
            _ = _ := by rw [hsub3]
        rw [hsub4, integral_const_mul, integral_const_mul, integral_const_mul,
          htsumZero, hbsumZero, hssum, hlsumZero]
        ring

-- Retain the positive-dimension premise under its frozen name for named-argument compatibility.
set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
/-- **The geometric mean step in the proof of Theorem (thm:poisson-flatness)**. The geometric-mean
normalization is positive, preserves local momentum Sobolev regularity, and solves the forward weak
equation with constant source equal to the inverse mean. -/
theorem poisson_flatness_geometric_mean {d : ℕ} (hd : 0 < d)
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (D : Set (GKEK.Phase d)) (hD_open : IsOpen D)
    (T : GKEK.Phase d → ℝ) (hT : GKEK.IsLocalPoissonSolution D U γ ε T)
    (hT_nonneg : ∀ᵐ x ∂(volume.restrict D), 0 ≤ T x)
    (x₀ : GKEK.Phase d) (r_q r_p : ℝ) (hrq : 0 < r_q) (hrp : 0 < r_p)
    (hQcompact : IsCompact (closure (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p)))
    (hQsub : closure (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p) ⊆ D)
    (δ : ℝ) (hδ : 0 < δ) :
    let Q := GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p
    let ψδ : GKEK.Phase d → ℝ := fun x => Real.log (T x + δ)
    let Mδ : ℝ := Real.exp ((volume Q).toReal⁻¹ * ∫ x in Q, ψδ x ∂volume)
    let fδ : GKEK.Phase d → ℝ := fun x => (T x + δ) / Mδ
    IntegrableOn ψδ Q volume ∧
      0 < (volume Q).toReal ∧
      0 < Mδ ∧
      (∀ᵐ x ∂(volume.restrict D), 0 ≤ fδ x) ∧
      GKEK.MomentumSobolevOn D fδ ∧
      GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε fδ (fun _ => Mδ⁻¹) := by
  let Q : Set (GKEK.Phase d) := GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p
  let ψδ : GKEK.Phase d → ℝ := fun x => Real.log (T x + δ)
  let Mδ : ℝ := Real.exp ((volume Q).toReal⁻¹ * ∫ x in Q, ψδ x ∂volume)
  let fδ : GKEK.Phase d → ℝ := fun x => (T x + δ) / Mδ
  have hQopen : IsOpen Q := by
    have hqcont : Continuous (fun x : GKEK.Phase d => x.q) := by
      change Continuous (WithLp.fst : GKEK.Phase d → GKEK.Pos d)
      exact WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
    have hpcont : Continuous (fun x : GKEK.Phase d => x.p) := by
      change Continuous (WithLp.snd : GKEK.Phase d → GKEK.Pos d)
      exact WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
    let Qq : Set (GKEK.Phase d) := ⋂ i : Fin d,
      {x | |x.q i - x₀.q i| < r_q}
    let Qp : Set (GKEK.Phase d) := ⋂ i : Fin d,
      {x | |x.p i - x₀.p i| < r_p}
    have hQq : IsOpen Qq := isOpen_iInter_of_finite fun i => by
      let g : GKEK.Phase d → ℝ := fun x => |x.q i - x₀.q i|
      have hg : Continuous g :=
        continuous_abs.comp
          ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp hqcont |>.sub continuous_const)
      change IsOpen (g ⁻¹' Set.Iio r_q)
      exact isOpen_Iio.preimage hg
    have hQp : IsOpen Qp := isOpen_iInter_of_finite fun i => by
      let g : GKEK.Phase d → ℝ := fun x => |x.p i - x₀.p i|
      have hg : Continuous g :=
        continuous_abs.comp
          ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp hpcont |>.sub continuous_const)
      change IsOpen (g ⁻¹' Set.Iio r_p)
      exact isOpen_Iio.preimage hg
    have hQeq : Q = Qq ∩ Qp := by
      ext x
      simp [Q, Qq, Qp, GKEK.Internal.Wells.phaseProductCube]
    rw [hQeq]
    exact hQq.inter hQp
  have hx₀Q : x₀ ∈ Q := by
    simp [Q, GKEK.Internal.Wells.phaseProductCube, hrq, hrp]
  have hQvol_pos : 0 < volume Q := hQopen.measure_pos volume ⟨x₀, hx₀Q⟩
  have hQvol_lt : volume Q < ⊤ := by
    calc
      volume Q ≤ volume (closure Q) := measure_mono subset_closure
      _ < ⊤ := hQcompact.measure_lt_top
  have hQreal_pos : 0 < (volume Q).toReal :=
    ENNReal.toReal_pos hQvol_pos.ne' hQvol_lt.ne
  have hM_pos : 0 < Mδ := by
    simp [Mδ, Real.exp_pos]
  have hDsub : Q ⊆ D := subset_closure.trans hQsub
  have hcont := GKEK.Internal.Wells.poisson_flatness_continuity
    U hU_lip γ ε hγ hε D T hT
  obtain ⟨T', hT'cont, hT'ae, hT'bounded⟩ := hcont
  have hT'bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ closure Q, ‖T' x‖ ≤ C := by
    obtain ⟨R, hR⟩ := (hT'bounded (closure Q) hQcompact hQsub).subset_ball (0 : ℝ)
    refine ⟨max R 1, le_trans (by norm_num) (le_max_right _ _), ?_⟩
    intro x hx
    have hxball : T' x ∈ Metric.ball (0 : ℝ) R := hR ⟨x, hx, rfl⟩
    have hle : ‖T' x‖ ≤ R := by
      have hxball' : ‖T' x‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hxball
      exact le_of_lt hxball'
    exact hle.trans (le_max_left _ _)
  obtain ⟨C, hC_nonneg, hT'bound⟩ := hT'bound
  have hT'aeQ : T' =ᵐ[volume.restrict Q] T := by
    exact hT'ae.filter_mono (ae_mono (Measure.restrict_mono_set volume hDsub))
  have hTnonnegQ : ∀ᵐ x ∂(volume.restrict Q), 0 ≤ T x :=
    hT_nonneg.filter_mono (ae_mono (Measure.restrict_mono_set volume hDsub))
  have hlog_meas : AEStronglyMeasurable ψδ (volume.restrict Q) := by
    -- The local L² representative of T supplies almost-everywhere measurability.
    obtain ⟨G, hG⟩ := hT.1
    have hTmem : MemLp T (2 : ℝ≥0∞) (volume.restrict (closure Q)) := by
      exact hG.2.2.1 (closure Q) hQcompact hQsub
    have hTQ : AEStronglyMeasurable T (volume.restrict Q) := by
      exact hTmem.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono_set volume subset_closure)
    have hTshift : AEMeasurable (fun x => T x + δ) (volume.restrict Q) :=
      hTQ.aemeasurable.add_const δ
    have hψmeas : AEMeasurable ψδ (volume.restrict Q) := by
      simpa [ψδ, Function.comp_def] using Real.measurable_log.comp_aemeasurable hTshift
    exact hψmeas.aestronglyMeasurable
  have hlog_bound : ∀ᵐ x ∂(volume.restrict Q), ‖ψδ x‖ ≤ max |Real.log δ| |Real.log (C + δ)| := by
    filter_upwards [hT'aeQ, hTnonnegQ, ae_restrict_mem hQopen.measurableSet] with x hrep hnonneg hxQ
    have hRnonneg : 0 ≤ T' x := by simpa [hrep] using hnonneg
    have hRle : T' x ≤ C := by
      simpa [Real.norm_eq_abs, abs_of_nonneg hRnonneg] using
        hT'bound x (subset_closure hxQ)
    have hTxnonneg : 0 ≤ T x := by rw [← hrep]; exact hRnonneg
    have hlo : Real.log δ ≤ Real.log (T x + δ) := by
      apply Real.log_le_log hδ
      linarith [hTxnonneg]
    have hhi : Real.log (T x + δ) ≤ Real.log (C + δ) := by
      apply Real.log_le_log (by linarith [hTxnonneg])
      rw [← hrep]
      simpa [add_comm] using add_le_add_right hRle δ
    have hlo' : -max |Real.log δ| |Real.log (C + δ)| ≤ Real.log (T x + δ) :=
      le_trans (neg_le_of_abs_le (le_max_left _ _)) hlo
    have hhi' : Real.log (T x + δ) ≤ max |Real.log δ| |Real.log (C + δ)| :=
      le_trans hhi (le_trans (le_abs_self _) (le_max_right _ _))
    simpa [Real.norm_eq_abs] using (abs_le.mpr ⟨hlo', hhi'⟩)
  have hlog_int : IntegrableOn ψδ Q volume :=
    IntegrableOn.of_bound hQvol_lt hlog_meas _ hlog_bound
  have hMformula : Mδ = Real.exp ((volume Q).toReal⁻¹ * ∫ x in Q, ψδ x ∂volume) := rfl
  have hf_nonneg : ∀ᵐ x ∂(volume.restrict D), 0 ≤ fδ x := by
    filter_upwards [hT_nonneg] with x hx
    have hnum : 0 ≤ T x + δ := by linarith
    exact div_nonneg hnum (le_of_lt hM_pos)
  refine ⟨hlog_int, hQreal_pos, hM_pos, hf_nonneg, ?_⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨G, hG⟩ := hT.1
    let a : ℝ := Mδ⁻¹
    let c : ℝ := δ * Mδ⁻¹
    have hf_affine (x : GKEK.Phase d) : fδ x = a * T x + c := by
      simp [fδ, a, c, div_eq_mul_inv]
      ring
    have hTloc : GKEK.LocallyMemLpOn volume D T := hG.2.2.1
    have hGloc : GKEK.LocallyMemLpOn volume D G := hG.2.2.2.1
    have hf_loc : GKEK.LocallyMemLpOn volume D fδ := by
      intro K hK hKD
      have hKvol : volume K < ⊤ := hK.measure_lt_top
      letI poissonFlatnessGMFiniteRestrictK : IsFiniteMeasure (volume.restrict K) :=
        isFiniteMeasure_restrict.mpr hKvol.ne
      have hTK : MemLp T (2 : ℝ≥0∞) (volume.restrict K) := hTloc K hK hKD
      have hcK : MemLp (fun _ : GKEK.Phase d => c) (2 : ℝ≥0∞)
          (volume.restrict K) := memLp_const c
      have heq : fδ = fun x => a * T x + c := by
        funext x
        exact hf_affine x
      rw [heq]
      exact (hTK.const_mul a).add hcK
    have hGnew_loc : GKEK.LocallyMemLpOn volume D (fun x => a • G x) := by
      intro K hK hKD
      have hKvol : volume K < ⊤ := hK.measure_lt_top
      letI poissonFlatnessGMFiniteRestrictKGrad : IsFiniteMeasure (volume.restrict K) :=
        isFiniteMeasure_restrict.mpr hKvol.ne
      exact (hGloc K hK hKD).const_smul a
    have hGnew_meas : AEStronglyMeasurable (fun x => a • G x) (volume.restrict D) :=
      hG.2.1.const_smul a
    refine ⟨fun x => a • G x, hG.1, hGnew_meas, hf_loc, hGnew_loc, ?_⟩
    intro φ hφ hφsupp i
    let v : GKEK.Phase d := GKEK.Phase.mk 0 (EuclideanSpace.single i 1)
    have hpartEq : GKEK.phaseMomentumPartial φ i =
        fun x => fderiv ℝ φ x v := by
      funext x
      exact poissonFlatnessGM_phaseMomentumPartial_eq_fderiv φ i x
        (hφ.1.differentiable (by norm_num)).differentiableAt
    have hpartCont : Continuous (GKEK.phaseMomentumPartial φ i) := by
      have h := hφ.1.continuous_fderiv_apply (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)
      have h' : Continuous (fun x : GKEK.Phase d => fderiv ℝ φ x v) :=
        h.comp (continuous_id.prodMk continuous_const)
      simpa [hpartEq]
    have hpartCompact : HasCompactSupport (GKEK.phaseMomentumPartial φ i) := by
      rw [hpartEq]
      exact hφ.2.fderiv_apply ℝ v
    have hpartSupport : tsupport (GKEK.phaseMomentumPartial φ i) ⊆ tsupport φ := by
      rw [hpartEq]
      exact tsupport_fderiv_apply_subset ℝ v
    have hpartInt : Integrable (GKEK.phaseMomentumPartial φ i) volume :=
      hpartCont.integrable_of_hasCompactSupport hpartCompact
    have hpartMem : MemLp (GKEK.phaseMomentumPartial φ i) (2 : ℝ≥0∞) volume :=
      hpartCont.memLp_of_hasCompactSupport hpartCompact
    have hφInt : Integrable φ volume := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2
    have hφMem : MemLp φ (2 : ℝ≥0∞) volume := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2
    have hK : IsCompact (tsupport φ) := hφ.2.isCompact
    have hKD : tsupport φ ⊆ D := hφsupp
    have hKvol : volume (tsupport φ) < ⊤ := hK.measure_lt_top
    letI poissonFlatnessGMFiniteTestSupport : IsFiniteMeasure
        (volume.restrict (tsupport φ)) := isFiniteMeasure_restrict.mpr hKvol.ne
    have hTK : MemLp T (2 : ℝ≥0∞) (volume.restrict (tsupport φ)) := hTloc _ hK hKD
    let projI : GKEK.Pos d →L[ℝ] ℝ :=
      PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin d => ℝ) (𝕜 := ℝ) i
    have hGcoordK : MemLp (fun x => G x i) (2 : ℝ≥0∞)
        (volume.restrict (tsupport φ)) := by
      have hcomp := (hGloc _ hK hKD).continuousLinearMap_comp projI
      simpa [projI, PiLp.proj_apply] using hcomp
    have hpartK : MemLp (GKEK.phaseMomentumPartial φ i) (2 : ℝ≥0∞)
        (volume.restrict (tsupport φ)) := hpartMem.mono_measure Measure.restrict_le_self
    have hφK : MemLp φ (2 : ℝ≥0∞) (volume.restrict (tsupport φ)) :=
      hφMem.mono_measure Measure.restrict_le_self
    have hTpartK : Integrable (fun x => T x * GKEK.phaseMomentumPartial φ i x)
        (volume.restrict (tsupport φ)) := hTK.integrable_mul hpartK
    have hGφK : Integrable (fun x => G x i * φ x)
        (volume.restrict (tsupport φ)) := hGcoordK.integrable_mul hφK
    have hTpartSupport : Function.support
        (fun x => T x * GKEK.phaseMomentumPartial φ i x) ⊆ tsupport φ := by
      intro x hx
      simp only [Function.mem_support] at hx
      apply hpartSupport
      exact subset_closure (by
        intro hzero
        exact hx (by rw [hzero]; simp))
    have hGφSupport : Function.support (fun x => G x i * φ x) ⊆ tsupport φ := by
      intro x hx
      simp only [Function.mem_support] at hx
      exact subset_closure (by
        intro hzero
        exact hx (by rw [hzero]; simp))
    have hTpartInt : Integrable (fun x => T x * GKEK.phaseMomentumPartial φ i x) volume :=
      (integrableOn_iff_integrable_of_support_subset hTpartSupport).mp hTpartK
    have hGφInt : Integrable (fun x => G x i * φ x) volume :=
      (integrableOn_iff_integrable_of_support_subset hGφSupport).mp hGφK
    have hzeroD : ∫ x in D, GKEK.phaseMomentumPartial φ i x ∂volume = 0 := by
      rw [poissonFlatnessGM_integral_eq_integral_of_tsupport_subset hG.1.measurableSet
        hpartInt (hpartSupport.trans hφsupp)]
      exact poissonFlatnessGM_integral_phaseMomentumPartial_zero φ hφ i
    have hweak := hG.2.2.2.2 φ hφ hφsupp i
    have hleft : ∫ x in D, fδ x * GKEK.phaseMomentumPartial φ i x ∂volume =
        a * ∫ x in D, T x * GKEK.phaseMomentumPartial φ i x ∂volume := by
      have hTpartD : Integrable (fun x => T x * GKEK.phaseMomentumPartial φ i x)
          (volume.restrict D) := hTpartInt.restrict
      have hpartD : Integrable (GKEK.phaseMomentumPartial φ i)
          (volume.restrict D) := hpartInt.restrict
      have heq : (fun x => fδ x * GKEK.phaseMomentumPartial φ i x) =
          fun x => a * (T x * GKEK.phaseMomentumPartial φ i x) +
            c * GKEK.phaseMomentumPartial φ i x := by
        funext x
        rw [hf_affine x]
        ring
      rw [heq, integral_add (by simpa using hTpartD.const_mul a)
        (by simpa using hpartD.const_mul c), integral_const_mul, integral_const_mul, hzeroD]
      ring
    have hright : ∫ x in D, (a • G x) i * φ x ∂volume =
        a * ∫ x in D, G x i * φ x ∂volume := by
      have heq : (fun x => (a • G x) i * φ x) = fun x => a * (G x i * φ x) := by
        funext x
        simp [smul_eq_mul]
        ring
      rw [heq, integral_const_mul]
    rw [hleft, hweak, hright]
    ring
  · classical
    have hweakT := hT.2
    obtain ⟨G, hG⟩ := hT.1
    let a : ℝ := Mδ⁻¹
    let c : ℝ := δ * Mδ⁻¹
    have hf_affine (x : GKEK.Phase d) : fδ x = a * T x + c := by
      simp [fδ, a, c, div_eq_mul_inv]
      ring
    have hfLI : LocallyIntegrableOn fδ D volume := by
      have hTLI : LocallyIntegrableOn T D volume := hweakT.2.1
      have hscaled : LocallyIntegrableOn (fun x => a * T x) D volume := by
        change LocallyIntegrableOn (a • T) D volume
        exact hTLI.smul a
      have hcLI : LocallyIntegrableOn (fun _ : GKEK.Phase d => c) D volume :=
        locallyIntegrableOn_const c
      have heq : fδ = fun x => a * T x + c := by
        funext x
        exact hf_affine x
      rw [heq]
      exact hscaled.add hcLI
    refine ⟨hD_open, hfLI, locallyIntegrableOn_const a, ?_⟩
    intro φ hφ hφsupp
    have hB : Integrable
        (fun x => -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) volume ∧
        MemLp (fun x => -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x)
          (2 : ℝ≥0∞) volume ∧
        ∫ x, -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ∂volume = 0 :=
      poissonFlatnessGM_integral_forwardAdjoint_zero U hU_lip γ ε φ hφ
    have hBsupport :
        tsupport (fun x => -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ⊆
          tsupport φ := poissonFlatnessGM_forwardAdjoint_tsupport_subset U γ ε φ hφ
    have hK : IsCompact (tsupport φ) := hφ.2.isCompact
    have hKsub : tsupport φ ⊆ D := hφsupp
    have hKvol : volume (tsupport φ) < ⊤ := hK.measure_lt_top
    letI poissonFlatnessGMFiniteTestDomain : IsFiniteMeasure
        (volume.restrict (tsupport φ)) := isFiniteMeasure_restrict.mpr hKvol.ne
    have hTK : MemLp T (2 : ℝ≥0∞) (volume.restrict (tsupport φ)) :=
      hG.2.2.1 (tsupport φ) hK hKsub
    have hBK : MemLp
        (fun x => -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x)
        (2 : ℝ≥0∞) (volume.restrict (tsupport φ)) :=
      hB.2.1.mono_measure Measure.restrict_le_self
    have hTBOn : Integrable
        (fun x => T x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x)
        (volume.restrict (tsupport φ)) := hTK.integrable_mul hBK
    have hTBsupport : Function.support
        (fun x => T x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ⊆ tsupport φ :=
      poissonFlatnessGM_mul_support_subset hBsupport
    have hTB : Integrable
        (fun x => T x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) volume :=
      (integrableOn_iff_integrable_of_support_subset hTBsupport).mp hTBOn
    have hcK : MemLp (fun _ : GKEK.Phase d => c) (2 : ℝ≥0∞)
        (volume.restrict (tsupport φ)) := memLp_const c
    have hfK : MemLp fδ (2 : ℝ≥0∞) (volume.restrict (tsupport φ)) := by
      have heq : fδ = fun x => a * T x + c := by
        funext x
        exact hf_affine x
      rw [heq]
      exact (hTK.const_mul a).add hcK
    have hfBOn : Integrable
        (fun x => fδ x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x)
        (volume.restrict (tsupport φ)) := hfK.integrable_mul hBK
    have hfBsupport : Function.support
        (fun x => fδ x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ⊆
          tsupport φ := poissonFlatnessGM_mul_support_subset hBsupport
    have hfB : Integrable
        (fun x => fδ x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) volume :=
      (integrableOn_iff_integrable_of_support_subset hfBsupport).mp hfBOn
    have hBzeroD :
        ∫ x in D, -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ∂volume = 0 := by
      rw [poissonFlatnessGM_integral_eq_integral_of_tsupport_subset hD_open.measurableSet
        hB.1 (hBsupport.trans hφsupp)]
      exact hB.2.2
    have hTBzeroD : Integrable
        (fun x => T x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x)
        (volume.restrict D) := hTB.restrict
    have hBintD : Integrable
        (fun x => -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x)
        (volume.restrict D) := hB.1.restrict
    have hfBzeroD : Integrable
        (fun x => fδ x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x)
        (volume.restrict D) := hfB.restrict
    have hweakTtest := hweakT.2.2.2 φ hφ hφsupp
    have htestAffine :
        ∫ x in D, fδ x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ∂volume =
          a * ∫ x in D, φ x ∂volume := by
      have heq :
          (fun x => fδ x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) =
            fun x => a * (T x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) +
              c * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x := by
        funext x
        rw [hf_affine x]
        ring
      calc
        ∫ x in D, fδ x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ∂volume =
            ∫ x in D,
              a * (T x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) +
                c * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ∂volume := by
                  rw [heq]
        _ = a * ∫ x in D,
              T x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ∂volume +
                c * ∫ x in D,
                  -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ∂volume := by
              rw [integral_add (by simpa using hTBzeroD.const_mul a)
                (by simpa using hBintD.const_mul c), integral_const_mul, integral_const_mul]
        _ = a * ∫ x in D, φ x ∂volume := by
              rw [hweakTtest, hBzeroD]
              ring_nf
    change ∫ x in D,
        fδ x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ∂volume =
      ∫ x in D, a * φ x ∂volume
    rw [htestAffine, integral_const_mul]

end GKEK.Internal.Wells

end
