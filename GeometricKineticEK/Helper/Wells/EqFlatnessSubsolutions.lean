/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Helper.Wells.Defs
public import GeometricKineticEK.Helper.Wells.ItemCauchyPenalty
public import GeometricKineticEK.Helper.Std.StdLipschitzBoundaryNull
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquationLocalPhaseAdjointTestPairingTransfer.AdjointSupport
public import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
public import TauCeti.Analysis.Calculus.Gradient

/-! # Finite-penalty errors satisfy local absorbed equations

The two finite-penalty errors `w_a = 1 - h*` and `w_b = h*` solve local absorbed adjoint equations
on `Ṽ_a` and `Ṽ_b` (equation (eq:flatness-subsolutions)).

The private helper lemmas of the first sections are adapted from
`GeometricKineticEK/Helper/Capacity/CaLemKineticSoftTerminalBoundariesNull.lean` and
`GeometricKineticEK/Helper/Capacity/CaEqPdeBoundarySubsolutions.lean` (same repository,
Apache 2.0); the integral-zero computation is redone for the adjoint direction.
-/

@[expose] public noncomputable section

open MeasureTheory Set Topology Filter
open scoped ENNReal NNReal ContDiff Laplacian

namespace GKEK.Internal.Wells

private noncomputable def flatnessPhaseEuclideanIso (d : ℕ) :
    GKEK.Phase d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * d)) := by
  have hdim : Module.finrank ℝ (GKEK.Phase d) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * d))) := by
    change Module.finrank ℝ
        (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) = _
    rw [(WithLp.linearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).finrank_eq,
      Module.finrank_prod]
    simp only [finrank_euclideanSpace_fin]
    omega
  let b₁ := stdOrthonormalBasis ℝ (GKEK.Phase d)
  let b₂ := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (2 * d)))
  exact b₁.repr.trans ((b₂.reindex (finCongr hdim.symm)).repr.symm)

private theorem flatnessPhaseTerminalBoundaryNull {d : ℕ} (hd : 1 ≤ d)
    (A : Set (GKEK.Phase d)) (hA : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure A) :
    volume (frontier A) = 0 ∧
      A.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) =ᵐ[volume]
        (interior A).indicator (fun _ => (1 : ℝ)) := by
  classical
  obtain ⟨Ω, hΩ, hAcl⟩ := hA
  let J := (flatnessPhaseEuclideanIso d).toAffineIsometryEquiv
  let O := J '' Ω
  have hO_bounded : Bornology.IsBounded O :=
    J.isometry.lipschitzWith.isBounded_image hΩ.1
  have hO_lipschitz : O.IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (2 * d - 1))) := hΩ.2.2.image J
  have hpositive : 0 < 2 * d := by omega
  have hstd := GKEK.Internal.Std.lipschitzBoundaryNull hpositive O hO_bounded
    hO_lipschitz volume Measure.AbsolutelyContinuous.rfl
  have hmp : MeasurePreserving J (volume : Measure (GKEK.Phase d))
      (volume : Measure (EuclideanSpace ℝ (Fin (2 * d)))) :=
    AffineIsometryEquiv.measurePreserving J
  have himageClosure : J '' closure Ω = closure O := by
    simpa [O] using J.toHomeomorph.image_closure Ω
  have hpreClosure : J ⁻¹' closure O = A := by
    calc
      J ⁻¹' closure O = J ⁻¹' (J '' closure Ω) := by rw [himageClosure]
      _ = closure Ω := by exact Set.preimage_image_eq _ J.injective
      _ = A := hAcl.symm
  have hpreInterior : J ⁻¹' interior (closure O) = interior A := by
    calc
      J ⁻¹' interior (closure O) = interior (J ⁻¹' closure O) :=
        J.toHomeomorph.preimage_interior (closure O)
      _ = interior A := by rw [hpreClosure]
  have himageFrontier : J '' frontier A = frontier (closure O) := by
    calc
      J '' frontier A = J '' frontier Ω := by rw [hAcl, hΩ.2.2.frontier_closure]
      _ = frontier O := by simpa [O] using J.toHomeomorph.image_frontier Ω
      _ = frontier (closure O) := hO_lipschitz.frontier_closure.symm
  have hpreFrontier : J ⁻¹' frontier (closure O) = frontier A := by
    ext x
    constructor
    · intro hx
      have hx' : J x ∈ J '' frontier A := by rw [himageFrontier]; exact hx
      rcases hx' with ⟨y, hy, hxy⟩
      have : y = x := J.injective hxy
      simpa [this] using hy
    · intro hx
      change J x ∈ frontier (closure O)
      rw [← himageFrontier]
      exact ⟨x, hx, rfl⟩
  have hfront : volume (frontier A) = 0 := by
    calc
      volume (frontier A) = volume (J ⁻¹' frontier (closure O)) := by rw [hpreFrontier]
      _ = volume (frontier (closure O)) := hmp.measure_preimage isClosed_frontier.nullMeasurableSet
      _ = 0 := hstd.2.1
  have hOae := hstd.2.2
  have hOleft : Measurable fun y : EuclideanSpace ℝ (Fin (2 * d)) =>
      (closure O).indicator (fun _ => (1 : ℝ)) y :=
    measurable_const.indicator isClosed_closure.measurableSet
  have hOright : Measurable fun y : EuclideanSpace ℝ (Fin (2 * d)) =>
      (interior (closure O)).indicator (fun _ => (1 : ℝ)) y :=
    measurable_const.indicator isOpen_interior.measurableSet
  have hOexceptionMeas : MeasurableSet {y |
      (closure O).indicator (fun _ : EuclideanSpace ℝ (Fin (2 * d)) => (1 : ℝ)) y ≠
        (interior (closure O)).indicator (fun _ => (1 : ℝ)) y} :=
    (measurableSet_eq_fun hOleft hOright).compl
  have hOexception : volume {y |
      (closure O).indicator (fun _ : EuclideanSpace ℝ (Fin (2 * d)) => (1 : ℝ)) y ≠
        (interior (closure O)).indicator (fun _ => (1 : ℝ)) y} = 0 := by
    change ∀ᵐ y ∂volume, _ = _ at hOae
    rw [ae_iff] at hOae
    simpa only [ne_eq] using hOae
  have hpreException : J ⁻¹' {y |
      (closure O).indicator (fun _ : EuclideanSpace ℝ (Fin (2 * d)) => (1 : ℝ)) y ≠
        (interior (closure O)).indicator (fun _ => (1 : ℝ)) y} =
      {x | A.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x ≠
        (interior A).indicator (fun _ => (1 : ℝ)) x} := by
    ext x
    have hmemC : J x ∈ closure O ↔ x ∈ A := by
      change x ∈ J ⁻¹' closure O ↔ x ∈ A
      rw [hpreClosure]
    have hmemI : J x ∈ interior (closure O) ↔ x ∈ interior A := by
      change x ∈ J ⁻¹' interior (closure O) ↔ x ∈ interior A
      rw [hpreInterior]
    have hleft : (closure O).indicator (fun _ => (1 : ℝ)) (J x) =
        A.indicator (fun _ => (1 : ℝ)) x := by
      change (if J x ∈ closure O then (1 : ℝ) else 0) = _
      rw [hmemC]
      simp [Set.indicator]
    have hright : (interior (closure O)).indicator (fun _ => (1 : ℝ)) (J x) =
        (interior A).indicator (fun _ => (1 : ℝ)) x := by
      change (if J x ∈ interior (closure O) then (1 : ℝ) else 0) = _
      rw [hmemI]
      simp [Set.indicator]
    change ((closure O).indicator (fun _ => (1 : ℝ)) (J x) ≠
        (interior (closure O)).indicator (fun _ => (1 : ℝ)) (J x)) ↔ _
    rw [hleft, hright]
    simp only [Set.mem_ofPred_eq]
  have hsourceException : volume {x |
      A.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x ≠
        (interior A).indicator (fun _ => (1 : ℝ)) x} = 0 := by
    rw [← hpreException]
    calc
      volume (J ⁻¹' {y |
          (closure O).indicator (fun _ : EuclideanSpace ℝ (Fin (2 * d)) => (1 : ℝ)) y ≠
            (interior (closure O)).indicator (fun _ => (1 : ℝ)) y}) =
          volume {y |
            (closure O).indicator (fun _ : EuclideanSpace ℝ (Fin (2 * d)) => (1 : ℝ)) y ≠
              (interior (closure O)).indicator (fun _ => (1 : ℝ)) y} :=
        hmp.measure_preimage hOexceptionMeas.nullMeasurableSet
      _ = 0 := hOexception
  refine ⟨hfront, ?_⟩
  change ∀ᵐ x ∂volume, _ = _
  rw [ae_iff]
  simpa only [ne_eq] using hsourceException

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


private theorem flatnessAdjointIntegralZero {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (γ ε : ℝ)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    Integrable (GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ) volume ∧
      ∫ x, GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x ∂volume = 0 := by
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
      GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x =
        (∑ i : Fin d, qterm i x) - (∑ i : Fin d, fterm i x) +
          γ * (∑ i : Fin d, pterm i x) + γ * (d : ℝ) * φ x +
          γ * ε * (∑ i : Fin d, lterm i x) := by
    simp only [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
      GKEK.spatialLebesgueAdjointOfAdjOp]
    rw [inner_sub_left, inner_smul_left]
    simp [hqInner x, hfInner x, hpInner x,
      pdeBoundaryLapP_eq_sum_partial φ hφC2 x, qterm, fterm, pterm, lterm]
    ring
  have hadjInt : Integrable (GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ) volume := by
    have hsum := hqSum.add hfSum.neg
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
  let fq : GKEK.Phase d → ℝ := fun x => ∑ i : Fin d, qterm i x
  let ff : GKEK.Phase d → ℝ := fun x => -(∑ i : Fin d, fterm i x)
  let fp : GKEK.Phase d → ℝ := fun x => γ * (∑ i : Fin d, pterm i x)
  let fφ : GKEK.Phase d → ℝ := fun x => γ * (d : ℝ) * φ x
  let fl : GKEK.Phase d → ℝ := fun x => γ * ε * (∑ i : Fin d, lterm i x)
  have hfq : Integrable fq volume := hqSum
  have hff : Integrable ff volume := hfSum.neg
  have hfp : Integrable fp volume := hpSum.const_mul γ
  have hfφ : Integrable fφ volume := hφInt.const_mul (γ * (d : ℝ))
  have hfl : Integrable fl volume := hlSum.const_mul (γ * ε)
  have hprefix₁ : Integrable (fq + ff) volume := hfq.add hff
  have hprefix₂ : Integrable ((fq + ff) + fp) volume := hprefix₁.add hfp
  have hprefix₃ : Integrable (((fq + ff) + fp) + fφ) volume := hprefix₂.add hfφ
  refine ⟨hadjInt, ?_⟩
  calc
    ∫ x, GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x ∂volume =
        ∫ x, ((((fq + ff) + fp) + fφ) + fl) x ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with x
      simpa [fq, ff, fp, fφ, fl, sub_eq_add_neg] using hpoint x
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
      have hIq : ∫ x, fq x ∂volume = 0 := by simpa [fq] using hqzero
      have hIf : ∫ x, ff x ∂volume = 0 := by
        calc
          ∫ x, ff x ∂volume = -(∫ x, (∑ i : Fin d, fterm i x) ∂volume) := by
            simp only [ff]
            rw [integral_neg]
          _ = 0 := by rw [hfzero]; simp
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

private theorem flatnessAdjointSupport {d : ℕ} (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    Function.support (GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ) ⊆ tsupport φ :=
  GKEK.Internal.Cauchy.phaseLebesgueAdjointFor_support_subset_tsupport U γ ε hγ hε .adjoint φ hφ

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
    letI instFlatnessSubComplementFiniteRestrictK :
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

private theorem flatnessAdjointIntegralZeroOn {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (V : Set (GKEK.Phase d)) (φ : GKEK.Phase d → ℝ)
    (hφ : GKEK.IsPhaseTest φ) (hφV : tsupport φ ⊆ V) :
    ∫ x in V, GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x ∂volume = 0 := by
  have hfull := flatnessAdjointIntegralZero U hUlip γ ε φ hφ
  calc
    ∫ x in V, GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x ∂volume =
        ∫ x in Set.univ, GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x ∂volume := by
      apply pdeBoundaryIntegralEqUnivOfTest V φ _ hφV
      intro x hx
      have hz : GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x = 0 := by
        by_contra hn
        exact hx (flatnessAdjointSupport U γ ε hγ hε φ hφ
          (Function.mem_support.mpr hn))
      exact hz
    _ = 0 := by simpa only [Measure.restrict_univ] using hfull.2

set_option linter.style.haveILetI false in
private theorem pdeBoundaryLocallyMemLpToLocallyIntegrable {d : ℕ}
    (V : Set (GKEK.Phase d)) (hVopen : IsOpen V) (f : GKEK.Phase d → ℝ)
    (hf : GKEK.LocallyMemLpOn volume V f) : LocallyIntegrableOn f V volume := by
  rw [locallyIntegrableOn_iff hVopen.isLocallyClosed]
  intro K hKV hK
  letI instFlatnessSubFiniteRestrictK : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKV).integrable (by norm_num)

private theorem flatnessComplementWeakEquation {d : ℕ}
    (V : Set (GKEK.Phase d)) (hVopen : IsOpen V)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (h : GKEK.Phase d → ℝ) (hhcont : Continuous h)
    (hhbound : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (r s : GKEK.Phase d → ℝ)
    (heq : GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε h r)
    (Gu : GKEK.Phase d → GKEK.Pos d)
    (hcomp : GKEK.HasWeakMomentumGradientOn V (fun x => 1 - h x)
      Gu)
    (hnegSource : (fun x => -r x) =ᵐ[volume.restrict V] s)
    (hzero : ∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ V →
      ∫ x in V, GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x ∂volume = 0) :
    GKEK.WeakNegativeGeneratorEquationOn .adjoint V U γ ε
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
    GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ
  have hadjInt := flatnessAdjointIntegralZero U hUlip γ ε φ hφ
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
      exact hx (flatnessAdjointSupport U γ ε hγ hε φ hφ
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

private theorem flatnessRestrictWeakEquation {d : ℕ}
    (V : Set (GKEK.Phase d)) (hVopen : IsOpen V)
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (f g r s : GKEK.Phase d → ℝ)
    (hfg : f =ᵐ[volume.restrict V] g)
    (hEq : GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε g r)
    (hrs : r =ᵐ[volume.restrict V] s) :
    GKEK.WeakNegativeGeneratorEquationOn .adjoint V U γ ε f s := by
  classical
  refine ⟨hVopen,
    pdeBoundaryLocallyIntegrableAE V hVopen g f
      (pdeBoundaryLocallyIntegrableRestrict V hVopen g hEq.2.1) hfg.symm,
    pdeBoundaryLocallyIntegrableAE V hVopen r s
      (pdeBoundaryLocallyIntegrableRestrict V hVopen r hEq.2.2.1) hrs, ?_⟩
  intro φ hφ hφV
  have htest : ∫ x in Set.univ, g x *
      (-GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x) ∂volume =
      ∫ x in Set.univ, r x * φ x ∂volume :=
    hEq.2.2.2 φ hφ (subset_univ _)
  have hleft : ∫ x in V, g x *
      (-GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x) ∂volume =
      ∫ x in Set.univ, g x *
        (-GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x) ∂volume := by
    apply pdeBoundaryIntegralEqUnivOfTest V φ _ hφV
    intro x hx
    have hzero : GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x = 0 := by
      by_contra hn
      exact hx (flatnessAdjointSupport U γ ε hγ hε φ hφ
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
      (-GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x)) =ᵐ[volume.restrict V]
      fun x => g x * (-GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x) := by
    filter_upwards [hfg] with x hx
    rw [hx]
  have hrsV : (fun x => r x * φ x) =ᵐ[volume.restrict V]
      fun x => s x * φ x := by
    filter_upwards [hrs] with x hx
    rw [hx]
  calc
    ∫ x in V, f x * (-GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x) ∂volume =
        ∫ x in V, g x * (-GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x) ∂volume :=
      integral_congr_ae hfgV
    _ = ∫ x in Set.univ, g x *
        (-GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x) ∂volume := hleft
    _ = ∫ x in Set.univ, r x * φ x ∂volume := htest
    _ = ∫ x in V, r x * φ x ∂volume := hright.symm
    _ = ∫ x in V, s x * φ x ∂volume := integral_congr_ae hrsV


/-- The nonnegative function `h*` has values in `[0,1]`, so `1 - h*` is bounded by one. -/
private theorem flatnessSub_bounded {d : ℕ} (D : Set (GKEK.Phase d)) (f : GKEK.Phase d → ℝ)
    (hf : Continuous f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    GKEK.EssentiallyBoundedOn volume D f ∧
      GKEK.EssentiallyBoundedOn volume D (fun x => 1 - f x) := by
  refine ⟨?_, ?_⟩
  · refine memLp_top_of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hb x).1, (hb x).2]
  · refine memLp_top_of_bound (continuous_const.sub hf).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hb x).1, (hb x).2]

-- The target keeps the full source geometry (separator, neighborhoods, radii) as hypotheses.
set_option linter.style.longLine false in
set_option linter.unusedVariables false in
/-- Equation (eq:flatness-subsolutions). For every `ε > 0` and `k ≥ 1`, the finite-penalty errors
`w_a = 1 - h*` and `w_b = h*` are continuous, bounded in `[0,1]`, have local momentum-Sobolev data
and solve the local absorbed adjoint equations `ℒ*_ε w_a = k 1_A w_a` on `Ṽ_a` and
`ℒ*_ε w_b = k 1_B w_b` on `Ṽ_b`; `Ṽ_a` and `Ṽ_b` are disjoint.

Proof: item (item:cauchy-penalty) gives continuity, the `[0,1]` bounds and the weak gradient of `h*`
together with equation (eq:finite-penalty-equation) on the whole phase space; the frontiers of the
Lipschitz terminals are null (the Lebesgue-nullity of boundaries of bounded Lipschitz domains), so
the interior indicators of the source equation may be replaced by the closed-terminal indicators. On
`Ṽ_b` the source equation reduces to `-ℒ*_ε h* = -k 1_B h*` since `Ṽ_b ∩ A = ∅`; on `Ṽ_a` the source
reduces to `k 1_A (1 - h*)`, and the complement `1 - h*` is a weak solution because the constant `1`
has vanishing Lebesgue adjoint integral. -/
theorem flatness_subsolutions {d : ℕ} (hd : 0 < d) (U : GKEK.Pos d → ℝ) (q_a q_b : GKEK.Pos d) (hStanding : GKEK.Standing U q_a q_b) (γ lam lam₀ : ℝ) (hγ : 0 < γ) (hlam : max (U q_a) (U q_b) < lam ∧ lam < GKEK.Raw.commHeight U (GKEK.Phase.mk q_a 0) (GKEK.Phase.mk q_b 0)) (A B : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D}) (hAB : Disjoint A.1 B.1) (r_a r_b : ℝ) (hra : 0 < r_a) (hrb : 0 < r_b) (hA_ball : Metric.ball (GKEK.Phase.mk q_a 0) r_a ⊆ A.1) (hB_ball : Metric.ball (GKEK.Phase.mk q_b 0) r_b ⊆ B.1) (hA_well : A.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_a 0)) (hB_well : B.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_b 0)) (f : GKEK.Phase d → ℝ) (hf_smooth : ContDiff ℝ ∞ f) (hf_compact : HasCompactSupport f) (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hfKa : ∀ x ∈ connectedComponentIn {x : GKEK.Phase d | GKEK.ham U x ≤ lam} (GKEK.Phase.mk q_a 0), f x = 1) (hfKb : ∀ x ∈ connectedComponentIn {x : GKEK.Phase d | GKEK.ham U x ≤ lam} (GKEK.Phase.mk q_b 0), f x = 0) (Kf : Set (GKEK.Phase d)) (hKf_compact : IsCompact Kf) (hKf_high : Kf ⊆ {x | lam < GKEK.ham U x}) (hKf_deriv : ∀ n : ℕ, 0 < n → tsupport (fun x => iteratedFDeriv ℝ n f x) ⊆ Kf) (Va Vb VaTilde VbTilde : Set (GKEK.Phase d)) (hVa : IsOpen Va ∧ Bornology.IsBounded Va ∧ closure Va ⊆ VaTilde) (hVb : IsOpen Vb ∧ Bornology.IsBounded Vb ∧ closure Vb ⊆ VbTilde) (hVaTilde : IsOpen VaTilde ∧ Bornology.IsBounded VaTilde) (hVbTilde : IsOpen VbTilde ∧ Bornology.IsBounded VbTilde) (hA_outer : A.1 ⊆ VaTilde) (hB_outer : B.1 ⊆ VbTilde) (hfVa : ∀ x ∈ VaTilde, f x = 1) (hfVb : ∀ x ∈ VbTilde, f x = 0) (hlam₀ : lam₀ = max (sSup (GKEK.ham U '' VaTilde)) (sSup (GKEK.ham U '' VbTilde)) ∧ lam₀ < lam) (ε k : ℝ) (hε : 0 < ε) (hk : 1 ≤ k) : let hstar := GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k A.1 B.1; let wa := fun x => 1 - hstar x; let wb := hstar; Disjoint VaTilde VbTilde ∧ (∀ x, 0 ≤ hstar x ∧ hstar x ≤ 1) ∧ Continuous hstar ∧ Continuous wa ∧ Continuous wb ∧ GKEK.WeakNegativeGeneratorEquationOn .adjoint VaTilde U γ ε wa (fun x => -k * A.1.indicator (fun _ => (1 : ℝ)) x * wa x) ∧ GKEK.WeakNegativeGeneratorEquationOn .adjoint VbTilde U γ ε wb (fun x => -k * B.1.indicator (fun _ => (1 : ℝ)) x * wb x) ∧ GKEK.MomentumSobolevOn VaTilde wa ∧ GKEK.MomentumSobolevOn VbTilde wb ∧ GKEK.EssentiallyBoundedOn volume VaTilde wa ∧ GKEK.EssentiallyBoundedOn volume VbTilde wb := by
  classical
  intro hstar wa wb
  obtain ⟨hlip, hnonneg, ⟨c, hc, C, hconf⟩, hne, hmin⟩ := hStanding
  have hUconf : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q :=
    ⟨c, max C 0, hc, le_max_right _ _, fun q => by linarith [hconf q, le_max_left C 0]⟩
  have hqa : IsLocalMin U q_a := by
    have h : q_a ∈ {q | IsLocalMin U q} := by rw [hmin]; simp
    exact h
  have hqb : IsLocalMin U q_b := by
    have h : q_b ∈ {q | IsLocalMin U q} := by rw [hmin]; simp
    exact h
  have hminima : ∀ q, IsLocalMin U q → q = q_a ∨ q = q_b := by
    intro q hq
    have h : q ∈ {q | IsLocalMin U q} := hq
    rw [hmin] at h
    simpa using h
  have hk0 : 0 < k := by linarith
  obtain ⟨hcont, -, hgrad, -, -⟩ := cauchy_penalty_selected_equilibria hd U hlip hnonneg hUconf
    q_a q_b hqa hqb hne hminima γ ε lam r_a r_b hγ hε hra hrb A B hAB hA_ball hB_ball hA_well
    hB_well
  have hcontk : Continuous hstar := (hcont ⟨k, hk0⟩).1
  have hrange : ∀ x, 0 ≤ hstar x ∧ hstar x ≤ 1 := (hcont ⟨k, hk0⟩).2
  obtain ⟨G, hG, -, heq⟩ := hgrad ⟨k, hk0⟩
  have hdisj : Disjoint VaTilde VbTilde := by
    rw [Set.disjoint_left]
    intro x hxa hxb
    have h1 := hfVa x hxa
    have h2 := hfVb x hxb
    linarith
  have hVaB : Disjoint VaTilde B.1 := hdisj.mono_right hB_outer
  have hVbA : Disjoint VbTilde A.1 := hdisj.symm.mono_right hA_outer
  obtain ⟨-, hAae⟩ := flatnessPhaseTerminalBoundaryNull hd A.1 A.2
  obtain ⟨-, hBae⟩ := flatnessPhaseTerminalBoundaryNull hd B.1 B.2
  let r : GKEK.Phase d → ℝ := fun x => k * A.1.indicator (fun _ => (1 : ℝ)) x -
    (k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x) * hstar x
  have heq' : GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε hstar r := heq
  have hwbEq : GKEK.WeakNegativeGeneratorEquationOn .adjoint VbTilde U γ ε wb
      (fun x => -k * B.1.indicator (fun _ => (1 : ℝ)) x * wb x) := by
    refine flatnessRestrictWeakEquation VbTilde hVbTilde.1 U γ ε hγ hε hstar hstar r _
      (Filter.EventuallyEq.refl _ _) heq' ?_
    filter_upwards [ae_restrict_of_ae hBae, ae_restrict_mem hVbTilde.1.measurableSet]
      with x hBx hxV
    have hxA' : x ∉ A.1 := Set.disjoint_left.mp hVbA hxV
    have hxA : x ∉ interior A.1 := fun h => hxA' (interior_subset h)
    have e1 : A.1.indicator (fun _ => (1 : ℝ)) x = 0 := Set.indicator_of_notMem hxA' _
    have e2 : (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x =
        B.1.indicator (fun _ => (1 : ℝ)) x := by
      rw [hBx]
      by_cases hxB : x ∈ interior B.1
      · rw [Set.indicator_of_mem (Or.inr hxB), Set.indicator_of_mem hxB]
      · rw [Set.indicator_of_notMem, Set.indicator_of_notMem hxB]
        rintro (h | h)
        · exact hxA h
        · exact hxB h
    change k * A.1.indicator (fun _ => (1 : ℝ)) x -
      (k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x) * hstar x =
        -k * B.1.indicator (fun _ => (1 : ℝ)) x * hstar x
    rw [e1, e2]
    ring
  have hGva : GKEK.HasWeakMomentumGradientOn VaTilde (fun x => 1 - hstar x) (fun x => -G x) :=
    pdeBoundaryComplementWeakGradient VaTilde hVaTilde.1 hstar hcontk G
      (pdeBoundaryRestrictWeakGradient VaTilde hVaTilde.1 hstar G hG)
  have hnegSource : (fun x => -r x) =ᵐ[volume.restrict VaTilde]
      (fun x => -k * A.1.indicator (fun _ => (1 : ℝ)) x * wa x) := by
    filter_upwards [ae_restrict_of_ae hAae, ae_restrict_mem hVaTilde.1.measurableSet]
      with x hAx hxV
    have hxB' : x ∉ B.1 := Set.disjoint_left.mp hVaB hxV
    have hxB : x ∉ interior B.1 := fun h => hxB' (interior_subset h)
    have e2 : (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x =
        A.1.indicator (fun _ => (1 : ℝ)) x := by
      rw [hAx]
      by_cases hxA : x ∈ interior A.1
      · rw [Set.indicator_of_mem (Or.inl hxA), Set.indicator_of_mem hxA]
      · rw [Set.indicator_of_notMem, Set.indicator_of_notMem hxA]
        rintro (h | h)
        · exact hxA h
        · exact hxB h
    change -(k * A.1.indicator (fun _ => (1 : ℝ)) x -
      (k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x) * hstar x) =
        -k * A.1.indicator (fun _ => (1 : ℝ)) x * (1 - hstar x)
    rw [e2]
    ring
  have hwaEq : GKEK.WeakNegativeGeneratorEquationOn .adjoint VaTilde U γ ε wa
      (fun x => -k * A.1.indicator (fun _ => (1 : ℝ)) x * wa x) :=
    flatnessComplementWeakEquation VaTilde hVaTilde.1 U hlip γ ε hγ hε hstar hcontk hrange r _
      heq' (fun x => -G x) hGva hnegSource
      (fun φ hφ hφV => flatnessAdjointIntegralZeroOn U hlip γ ε hγ hε VaTilde φ hφ hφV)
  exact ⟨hdisj, hrange, hcontk, continuous_const.sub hcontk, hcontk, hwaEq, hwbEq,
    ⟨fun x => -G x, hGva⟩,
    ⟨G, pdeBoundaryRestrictWeakGradient VbTilde hVbTilde.1 hstar G hG⟩,
    (flatnessSub_bounded VaTilde hstar hcontk hrange).2,
    (flatnessSub_bounded VbTilde hstar hcontk hrange).1⟩

end GKEK.Internal.Wells
