/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsConvergence
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseFDeriv
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseHessian
public import TauCeti.Analysis.Calculus.Rademacher

/-!
# Compact support and bounds for the weighted-test phase operators
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace GKEK.Internal.Cauchy

private theorem weightedTestsEquivalencePhaseGradientQContinuous {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseTest φ) :
    Continuous (fun x : Phase d => gradQ (fun z => φ z.2) (0, x)) := by
  have hcoord (i : Fin d) : Continuous (fun x : Phase d =>
      gradQ (fun z => φ z.2) (0, x) i) := by
    let v : Phase d := Phase.mk (EuclideanSpace.single i 1) 0
    have hF : ContDiff ℝ 0
        (fun y : Phase d × Phase d => fderiv ℝ φ y.1 y.2) :=
      hφ.1.contDiff_fderiv_apply (m := 0) (by norm_num)
    have hmap : ContDiff ℝ 0 (fun x : Phase d => (x, v)) := by fun_prop
    have hcomp : ContDiff ℝ 0 (fun x : Phase d => fderiv ℝ φ x v) := by
      simpa [Function.comp_def] using hF.comp hmap
    have hEq (x : Phase d) :
        gradQ (fun z => φ z.2) (0, x) i = fderiv ℝ φ x v := by
      have h := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
        φ (hφ.1.of_le (by norm_num)) x (EuclideanSpace.single i 1) 0
      have hinner : inner ℝ (EuclideanSpace.single i (1 : ℝ))
          (gradQ (fun z => φ z.2) (0, x)) =
          gradQ (fun z => φ z.2) (0, x) i := by
        rw [real_inner_comm, EuclideanSpace.inner_single_right]
        simp
      have h' : fderiv ℝ φ x v =
          inner ℝ (EuclideanSpace.single i (1 : ℝ))
            (gradQ (fun z => φ z.2) (0, x)) := by
        simpa [v, Phase.mk] using h
      simpa [hinner] using h'.symm
    simpa only [hEq] using hcomp.continuous
  change Continuous (fun x : Phase d =>
    WithLp.toLp (2 : ℝ≥0∞) (fun i : Fin d => gradQ (fun z => φ z.2) (0, x) i))
  exact (PiLp.continuous_toLp (p := (2 : ℝ≥0∞))
    (β := fun _ : Fin d => ℝ)).comp (continuous_pi hcoord)

private theorem weightedTestsEquivalencePhaseGradientPContinuous {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseTest φ) :
    Continuous (fun x : Phase d => gradP (fun z => φ z.2) (0, x)) := by
  have hcoord (i : Fin d) : Continuous (fun x : Phase d =>
      gradP (fun z => φ z.2) (0, x) i) := by
    let v : Phase d := Phase.mk 0 (EuclideanSpace.single i 1)
    have hF : ContDiff ℝ 0
        (fun y : Phase d × Phase d => fderiv ℝ φ y.1 y.2) :=
      hφ.1.contDiff_fderiv_apply (m := 0) (by norm_num)
    have hmap : ContDiff ℝ 0 (fun x : Phase d => (x, v)) := by fun_prop
    have hcomp : ContDiff ℝ 0 (fun x : Phase d => fderiv ℝ φ x v) := by
      simpa [Function.comp_def] using hF.comp hmap
    have hEq (x : Phase d) :
        gradP (fun z => φ z.2) (0, x) i = fderiv ℝ φ x v := by
      have h := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
        φ (hφ.1.of_le (by norm_num)) x 0 (EuclideanSpace.single i 1)
      have hinner : inner ℝ (EuclideanSpace.single i (1 : ℝ))
          (gradP (fun z => φ z.2) (0, x)) =
          gradP (fun z => φ z.2) (0, x) i := by
        rw [real_inner_comm, EuclideanSpace.inner_single_right]
        simp
      have h' : fderiv ℝ φ x v =
          inner ℝ (EuclideanSpace.single i (1 : ℝ))
            (gradP (fun z => φ z.2) (0, x)) := by
        simpa [v, Phase.mk] using h
      simpa [hinner] using h'.symm
    simpa only [hEq] using hcomp.continuous
  change Continuous (fun x : Phase d =>
    WithLp.toLp (2 : ℝ≥0∞) (fun i : Fin d => gradP (fun z => φ z.2) (0, x) i))
  exact (PiLp.continuous_toLp (p := (2 : ℝ≥0∞))
    (β := fun _ : Fin d => ℝ)).comp (continuous_pi hcoord)

private theorem weightedTestsEquivalencePhaseLapPContinuous {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseTest φ) :
    Continuous (fun x : Phase d => lapP (fun z => φ z.2) (0, x)) := by
  have hiter : Continuous (fun x : Phase d => iteratedFDeriv ℝ 2 φ x) :=
    hφ.1.continuous_iteratedFDeriv (by norm_num)
  have hcoord (i : Fin d) : Continuous (fun x : Phase d =>
      iteratedFDeriv ℝ 2 φ x
        ![Phase.mk 0 (EuclideanSpace.single i 1),
          Phase.mk 0 (EuclideanSpace.single i 1)]) := by
    let v : Fin 2 → Phase d :=
      ![Phase.mk 0 (EuclideanSpace.single i 1),
        Phase.mk 0 (EuclideanSpace.single i 1)]
    have heval : Continuous
        (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Phase d) ℝ => T v) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Phase d) ℝ v).continuous
    convert heval.comp hiter using 1
    ext x
    rfl
  have hsum : Continuous (fun x : Phase d => ∑ i : Fin d,
      iteratedFDeriv ℝ 2 φ x
        ![Phase.mk 0 (EuclideanSpace.single i 1),
          Phase.mk 0 (EuclideanSpace.single i 1)]) := by
    apply continuous_finsetSum
    intro i hi
    exact hcoord i
  have hEq : (fun x : Phase d => lapP (fun z => φ z.2) (0, x)) =
      (fun x => ∑ i : Fin d, iteratedFDeriv ℝ 2 φ x
        ![Phase.mk 0 (EuclideanSpace.single i 1),
          Phase.mk 0 (EuclideanSpace.single i 1)]) := by
    funext x
    exact GKEK.Internal.Cauchy.lapP_eq_sum_iteratedFDeriv φ
      (hφ.1.of_le (by norm_num)) x
  rw [hEq]
  exact hsum

private theorem weightedTestsEquivalenceGradientBoundOnCompact {d : ℕ}
    (U : Pos d → ℝ) (Ω : Set (Pos d)) (hΩ : IsOpen Ω)
    (hLip : LocallyLipschitzOn Ω U) (K : Set (Pos d)) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ‖gradient U q‖ ≤ C := by
  classical
  let L : {x // x ∈ K} → ℝ≥0 := fun x => Classical.choose (hLip (hKΩ x.property))
  let T : {x // x ∈ K} → Set (Pos d) := fun x =>
    Classical.choose (Classical.choose_spec (hLip (hKΩ x.property)))
  have hT (x : {x // x ∈ K}) : T x ∈ 𝓝 (x : Pos d) := by
    have ht : T x ∈ 𝓝[Ω] (x : Pos d) :=
      (Classical.choose_spec (Classical.choose_spec (hLip (hKΩ x.property)))).1
    rw [hΩ.nhdsWithin_eq (hKΩ x.property)] at ht
    exact ht
  have hLipT (x : {x // x ∈ K}) : LipschitzOnWith (L x) U (T x) :=
    (Classical.choose_spec (Classical.choose_spec (hLip (hKΩ x.property)))).2
  let r : {x // x ∈ K} → ℝ := fun x => Classical.choose (Metric.mem_nhds_iff.mp (hT x))
  have hr (x : {x // x ∈ K}) : 0 < r x :=
    (Classical.choose_spec (Metric.mem_nhds_iff.mp (hT x))).1
  have hball (x : {x // x ∈ K}) : Metric.ball (x : Pos d) (r x) ⊆ T x :=
    (Classical.choose_spec (Metric.mem_nhds_iff.mp (hT x))).2
  have hbound (x : {x // x ∈ K}) (y : Pos d)
      (hy : y ∈ Metric.ball (x : Pos d) (r x)) : ‖gradient U y‖ ≤ (L x : ℝ) := by
    rw [TauCeti.norm_gradient_eq_norm_fderiv]
    exact norm_fderiv_le_of_lipschitzOn ℝ (Metric.isOpen_ball.mem_nhds hy)
      ((hLipT x).mono (hball x))
  obtain ⟨S₀, hS₀⟩ := hK.elim_finite_subcover
    (fun x : {x // x ∈ K} => Metric.ball (x : Pos d) (r x))
    (fun _ => Metric.isOpen_ball) (by
      intro q hq
      exact Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hr ⟨q, hq⟩)⟩)
  refine ⟨max (∑ x ∈ S₀, (L x : ℝ)) 0, le_max_right _ _, fun q hq => ?_⟩
  rcases Set.mem_iUnion₂.mp (hS₀ hq) with ⟨x, hxS₀, hqx⟩
  calc
    ‖gradient U q‖ ≤ (L x : ℝ) := hbound x q hqx
    _ ≤ max (∑ x ∈ S₀, (L x : ℝ)) 0 := by
      exact (Finset.single_le_sum (fun y hy => NNReal.coe_nonneg _) hxS₀).trans
        (le_max_left _ _)

private theorem weightedTestsEquivalenceAbsSumFour
    (a b c e : ℝ) : |a + b + c + e| ≤ |a| + |b| + |c| + |e| := by
  have h1 := abs_add_le a b
  have h2 := abs_add_le (a + b) c
  have h3 := abs_add_le (a + b + c) e
  nlinarith [h1, h2, h3]

private theorem weightedTestsEquivalencePhaseGradQZeroOutside {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ 1 φ) (x : Phase d)
    (hx : x ∉ tsupport φ) : gradQ (fun z => φ z.2) (0, x) = 0 := by
  have hfd : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ hx
  ext i
  have h := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
    φ hφ x (EuclideanSpace.single i 1) 0
  have hcoord : inner ℝ (EuclideanSpace.single i (1 : ℝ))
      (gradQ (fun z => φ z.2) (0, x)) = gradQ (fun z => φ z.2) (0, x) i := by
    rw [real_inner_comm, EuclideanSpace.inner_single_right]
    simp
  have h' : 0 = gradQ (fun z => φ z.2) (0, x) i := by
    simpa [hfd, hcoord, Phase.mk] using h
  exact h'.symm

private theorem weightedTestsEquivalencePhaseGradPZeroOutside {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ 1 φ) (x : Phase d)
    (hx : x ∉ tsupport φ) : gradP (fun z => φ z.2) (0, x) = 0 := by
  have hfd : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ hx
  ext i
  have h := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
    φ hφ x 0 (EuclideanSpace.single i 1)
  have hcoord : inner ℝ (EuclideanSpace.single i (1 : ℝ))
      (gradP (fun z => φ z.2) (0, x)) = gradP (fun z => φ z.2) (0, x) i := by
    rw [real_inner_comm, EuclideanSpace.inner_single_right]
    simp
  have h' : 0 = gradP (fun z => φ z.2) (0, x) i := by
    simpa [hfd, hcoord, Phase.mk] using h
  exact h'.symm

private theorem weightedTestsEquivalencePhaseLapPZeroOutside {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseTest φ) (x : Phase d)
    (hx : x ∉ tsupport φ) : lapP (fun z => φ z.2) (0, x) = 0 := by
  have hderSupport : tsupport (fun y : Phase d => fderiv ℝ φ y) ⊆ tsupport φ := by
    change closure (Function.support (fun y : Phase d => fderiv ℝ φ y)) ⊆ tsupport φ
    apply closure_minimal _ (isClosed_tsupport (f := φ))
    intro y hy
    by_contra hnot
    have hz := fderiv_of_notMem_tsupport ℝ hnot
    exact (Function.mem_support.mp hy) hz
  have hxder : x ∉ tsupport (fun y : Phase d => fderiv ℝ φ y) := by
    intro h
    exact hx (hderSupport h)
  have hsecond : fderiv ℝ (fun y : Phase d => fderiv ℝ φ y) x = 0 :=
    fderiv_of_notMem_tsupport ℝ hxder
  rw [GKEK.Internal.Cauchy.lapP_eq_sum_iteratedFDeriv φ
    (hφ.1.of_le (by norm_num)) x]
  apply Finset.sum_eq_zero
  intro i hi
  simp [iteratedFDeriv_two_apply, hsecond]

private theorem weightedTestsEquivalencePhaseOperatorSupport
    {d : ℕ} (U : Pos d → ℝ) (γ ε : ℝ)
    (direction : KineticOperatorDirection) (φ : Phase d → ℝ)
    (hφ : IsPhaseTest φ) :
    tsupport (fun x => -gibbsAdjointTestOperator direction U γ ε
        (fun z => φ z.2) (0, x)) ⊆ tsupport φ ∧
      tsupport (fun x => -phaseLebesgueAdjointFor direction U γ ε φ x) ⊆ tsupport φ := by
  have hGzero (x : Phase d) (hx : x ∉ tsupport φ) :
      -gibbsAdjointTestOperator direction U γ ε (fun z => φ z.2) (0, x) = 0 := by
    have hφx : φ x = 0 := by
      by_contra hne
      exact hx (subset_tsupport φ (Function.mem_support.mpr hne))
    cases direction <;>
      simp [gibbsAdjointTestOperator, adjOp, generator,
        weightedTestsEquivalencePhaseGradQZeroOutside φ
          (hφ.1.of_le (by norm_num)) x hx,
        weightedTestsEquivalencePhaseGradPZeroOutside φ
          (hφ.1.of_le (by norm_num)) x hx,
        weightedTestsEquivalencePhaseLapPZeroOutside φ hφ x hx]
  have hOzero (x : Phase d) (hx : x ∉ tsupport φ) :
      -phaseLebesgueAdjointFor direction U γ ε φ x = 0 := by
    have hφx : φ x = 0 := by
      by_contra hne
      exact hx (subset_tsupport φ (Function.mem_support.mpr hne))
    cases direction <;>
      simp [phaseLebesgueAdjointFor, spatialLebesgueAdjointFor,
        spatialLebesgueAdjoint, spatialLebesgueAdjointOfAdjOp,
        weightedTestsEquivalencePhaseGradQZeroOutside φ
          (hφ.1.of_le (by norm_num)) x hx,
        weightedTestsEquivalencePhaseGradPZeroOutside φ
          (hφ.1.of_le (by norm_num)) x hx,
        weightedTestsEquivalencePhaseLapPZeroOutside φ hφ x hx, hφx]
  constructor
  · change closure (Function.support (fun x =>
      -gibbsAdjointTestOperator direction U γ ε (fun z => φ z.2) (0, x))) ⊆ tsupport φ
    apply closure_minimal _ (isClosed_tsupport (f := φ))
    intro x hx
    by_contra hnot
    exact (Function.mem_support.mp hx) (hGzero x hnot)
  · change closure (Function.support (fun x =>
      -phaseLebesgueAdjointFor direction U γ ε φ x)) ⊆ tsupport φ
    apply closure_minimal _ (isClosed_tsupport (f := φ))
    intro x hx
    by_contra hnot
    exact (Function.mem_support.mp hx) (hOzero x hnot)

/-- A step in the proof of item (item:weighted-tests-equivalence): both phase operators are
measurable, supported in the test support, and essentially bounded there. -/
theorem weightedTestsEquivalencePhaseOperatorData {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (D : Set (Phase d)) (hD : IsOpen D)
    (hLip : LocallyLipschitzOn (Phase.q '' D) U)
    (direction : KineticOperatorDirection) (φ : Phase d → ℝ)
    (hφ : IsPhaseTest φ) (hφD : tsupport φ ⊆ D) :
    let G : Phase d → ℝ := fun x =>
      -gibbsAdjointTestOperator direction U γ ε (fun z => φ z.2) (0, x)
    let O : Phase d → ℝ := fun x => -phaseLebesgueAdjointFor direction U γ ε φ x
    Measurable G ∧ Measurable O ∧ tsupport G ⊆ tsupport φ ∧ tsupport O ⊆ tsupport φ ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂(volume.restrict (tsupport φ)),
        ‖G x‖ ≤ C ∧ ‖O x‖ ≤ C := by
  classical
  let K : Set (Phase d) := tsupport φ
  let Kq : Set (Pos d) := Phase.q '' K
  let G : Phase d → ℝ := fun x =>
    -gibbsAdjointTestOperator direction U γ ε (fun z => φ z.2) (0, x)
  let O : Phase d → ℝ := fun x => -phaseLebesgueAdjointFor direction U γ ε φ x
  have hK : IsCompact K := hφ.2
  have hKsub : K ⊆ D := by simpa [K] using hφD
  have hKq : IsCompact Kq :=
    hK.image (WithLp.continuous_fst 2 (Pos d) (Pos d))
  have hKqsub : Kq ⊆ Phase.q '' D := by
    rintro q ⟨x, hx, rfl⟩
    exact ⟨x, hKsub hx, rfl⟩
  have hΩ : IsOpen (Phase.q '' D) :=
    weightedTestsConfigurationProjectionOpen D hD
  obtain ⟨CU, hCU, hCUbound⟩ :=
    weightedTestsEquivalenceGradientBoundOnCompact U (Phase.q '' D) hΩ hLip Kq hKq hKqsub
  have hpcont : Continuous (fun x : Phase d => x.p) :=
    WithLp.continuous_snd 2 (Pos d) (Pos d)
  have hqcont := weightedTestsEquivalencePhaseGradientQContinuous φ hφ
  have hgcont := weightedTestsEquivalencePhaseGradientPContinuous φ hφ
  have hlapcont := weightedTestsEquivalencePhaseLapPContinuous φ hφ
  obtain ⟨Bp₀, hBp₀⟩ :=
    hK.exists_bound_of_continuousOn (continuous_norm.comp hpcont).continuousOn
  obtain ⟨Bq₀, hBq₀⟩ :=
    hK.exists_bound_of_continuousOn (continuous_norm.comp hqcont).continuousOn
  obtain ⟨Bg₀, hBg₀⟩ :=
    hK.exists_bound_of_continuousOn (continuous_norm.comp hgcont).continuousOn
  obtain ⟨Bφ₀, hBφ₀⟩ := hK.exists_bound_of_continuousOn
    (continuous_abs.comp hφ.1.continuous).continuousOn
  obtain ⟨BΔ₀, hBΔ₀⟩ :=
    hK.exists_bound_of_continuousOn (continuous_abs.comp hlapcont).continuousOn
  let Bp : ℝ := |Bp₀|
  let Bq : ℝ := |Bq₀|
  let Bg : ℝ := |Bg₀|
  let Bφ : ℝ := |Bφ₀|
  let BΔ : ℝ := |BΔ₀|
  have hBp : 0 ≤ Bp := abs_nonneg _
  have hBq : 0 ≤ Bq := abs_nonneg _
  have hBg : 0 ≤ Bg := abs_nonneg _
  have hBφ : 0 ≤ Bφ := abs_nonneg _
  have hBΔ : 0 ≤ BΔ := abs_nonneg _
  have hmeasGrad : Measurable (fun x : Phase d => gradient U x.q) := by
    exact (TauCeti.measurable_gradient U).comp
      (WithLp.continuous_fst 2 (Pos d) (Pos d)).measurable
  have hpmeas : Measurable (fun x : Phase d => x.p) := hpcont.measurable
  have hqmeas : Measurable (fun x : Phase d => gradQ (fun z => φ z.2) (0, x)) :=
    hqcont.measurable
  have hgmeas : Measurable (fun x : Phase d => gradP (fun z => φ z.2) (0, x)) :=
    hgcont.measurable
  have hφmeas : Measurable φ := hφ.1.continuous.measurable
  have hΔmeas : Measurable (fun x : Phase d => lapP (fun z => φ z.2) (0, x)) :=
    hlapcont.measurable
  have hmeasO : Measurable O := by
    unfold O phaseLebesgueAdjointFor spatialLebesgueAdjointFor
    cases direction <;> dsimp [spatialLebesgueAdjoint, spatialLebesgueAdjointOfAdjOp] <;>
      measurability
  have hmeasG : Measurable G := by
    unfold G gibbsAdjointTestOperator
    cases direction <;> dsimp [adjOp, generator] <;> measurability
  have hsupport := weightedTestsEquivalencePhaseOperatorSupport U γ ε direction φ hφ
  have hpbound (x : Phase d) (hx : x ∈ K) : ‖x.p‖ ≤ Bp := by
    calc
      ‖x.p‖ = ‖‖x.p‖‖ := by simp
      _ ≤ Bp₀ := hBp₀ x hx
      _ ≤ Bp := by dsimp [Bp]; exact le_abs_self _
  have hqbound (x : Phase d) (hx : x ∈ K) :
      ‖gradQ (fun z => φ z.2) (0, x)‖ ≤ Bq := by
    calc
      ‖gradQ (fun z => φ z.2) (0, x)‖ =
          ‖‖gradQ (fun z => φ z.2) (0, x)‖‖ := by simp
      _ ≤ Bq₀ := hBq₀ x hx
      _ ≤ Bq := by dsimp [Bq]; exact le_abs_self _
  have hgbound (x : Phase d) (hx : x ∈ K) :
      ‖gradP (fun z => φ z.2) (0, x)‖ ≤ Bg := by
    calc
      ‖gradP (fun z => φ z.2) (0, x)‖ =
          ‖‖gradP (fun z => φ z.2) (0, x)‖‖ := by simp
      _ ≤ Bg₀ := hBg₀ x hx
      _ ≤ Bg := by dsimp [Bg]; exact le_abs_self _
  have hφbound (x : Phase d) (hx : x ∈ K) : |φ x| ≤ Bφ := by
    calc
      |φ x| = ‖|φ x|‖ := by simp
      _ ≤ Bφ₀ := hBφ₀ x hx
      _ ≤ Bφ := by dsimp [Bφ]; exact le_abs_self _
  have hΔbound (x : Phase d) (hx : x ∈ K) :
      |lapP (fun z => φ z.2) (0, x)| ≤ BΔ := by
    calc
      |lapP (fun z => φ z.2) (0, x)| =
          ‖|lapP (fun z => φ z.2) (0, x)|‖ := by simp
      _ ≤ BΔ₀ := hBΔ₀ x hx
      _ ≤ BΔ := by dsimp [BΔ]; exact le_abs_self _
  let CO : ℝ := Bp * Bq + (CU + γ * Bp) * Bg + γ * (d : ℝ) * Bφ + γ * ε * BΔ
  let CG : ℝ := Bp * Bq + (CU + γ * Bp) * Bg + γ * ε * BΔ
  have hCO : 0 ≤ CO := by dsimp [CO]; positivity
  have hCG : 0 ≤ CG := by dsimp [CG]; positivity
  have hgradUbound (x : Phase d) (hx : x ∈ K) : ‖gradient U x.q‖ ≤ CU :=
    hCUbound x.q ⟨x, hx, rfl⟩
  have hinnerQ (x : Phase d) (hx : x ∈ K) :
      |inner ℝ x.p (gradQ (fun z => φ z.2) (0, x))| ≤ Bp * Bq := by
    calc
      |inner ℝ x.p (gradQ (fun z => φ z.2) (0, x))| ≤
          ‖x.p‖ * ‖gradQ (fun z => φ z.2) (0, x)‖ := abs_real_inner_le_norm _ _
      _ ≤ Bp * Bq := mul_le_mul (hpbound x hx) (hqbound x hx)
        (norm_nonneg _) hBp
  have hdriftPlus (x : Phase d) (hx : x ∈ K) :
      ‖gradient U x.q + γ • x.p‖ ≤ CU + γ * Bp := by
    calc
      ‖gradient U x.q + γ • x.p‖ ≤ ‖gradient U x.q‖ + ‖γ • x.p‖ := norm_add_le _ _
      _ = ‖gradient U x.q‖ + γ * ‖x.p‖ := by rw [norm_smul, Real.norm_of_nonneg hγ.le]
      _ ≤ CU + γ * Bp := add_le_add (hgradUbound x hx)
        (mul_le_mul_of_nonneg_left (hpbound x hx) hγ.le)
  have hdriftMinus (x : Phase d) (hx : x ∈ K) :
      ‖gradient U x.q - γ • x.p‖ ≤ CU + γ * Bp := by
    calc
      ‖gradient U x.q - γ • x.p‖ ≤ ‖gradient U x.q‖ + ‖γ • x.p‖ := norm_sub_le _ _
      _ = ‖gradient U x.q‖ + γ * ‖x.p‖ := by rw [norm_smul, Real.norm_of_nonneg hγ.le]
      _ ≤ CU + γ * Bp := add_le_add (hgradUbound x hx)
        (mul_le_mul_of_nonneg_left (hpbound x hx) hγ.le)
  have hforcePlus (x : Phase d) (hx : x ∈ K) :
      |inner ℝ (gradient U x.q + γ • x.p) (gradP (fun z => φ z.2) (0, x))| ≤
        (CU + γ * Bp) * Bg := by
    calc
      |inner ℝ (gradient U x.q + γ • x.p) (gradP (fun z => φ z.2) (0, x))| ≤
          ‖gradient U x.q + γ • x.p‖ * ‖gradP (fun z => φ z.2) (0, x)‖ :=
            abs_real_inner_le_norm _ _
      _ ≤ (CU + γ * Bp) * Bg := mul_le_mul (hdriftPlus x hx) (hgbound x hx)
        (norm_nonneg _) (by positivity)
  have hforceMinus (x : Phase d) (hx : x ∈ K) :
      |inner ℝ (gradient U x.q - γ • x.p) (gradP (fun z => φ z.2) (0, x))| ≤
        (CU + γ * Bp) * Bg := by
    calc
      |inner ℝ (gradient U x.q - γ • x.p) (gradP (fun z => φ z.2) (0, x))| ≤
          ‖gradient U x.q - γ • x.p‖ * ‖gradP (fun z => φ z.2) (0, x)‖ :=
            abs_real_inner_le_norm _ _
      _ ≤ (CU + γ * Bp) * Bg := mul_le_mul (hdriftMinus x hx) (hgbound x hx)
        (norm_nonneg _) (by positivity)
  have hdiv : 0 ≤ γ * (d : ℝ) := mul_nonneg hγ.le (Nat.cast_nonneg d)
  have hzeroth (x : Phase d) (hx : x ∈ K) :
      |γ * (d : ℝ) * φ x| ≤ γ * (d : ℝ) * Bφ := by
    calc
      |γ * (d : ℝ) * φ x| = (γ * (d : ℝ)) * |φ x| := by rw [abs_mul, abs_of_nonneg hdiv]
      _ ≤ γ * (d : ℝ) * Bφ := mul_le_mul_of_nonneg_left (hφbound x hx) hdiv
  have hdiffusion (x : Phase d) (hx : x ∈ K) :
      |γ * ε * lapP (fun z => φ z.2) (0, x)| ≤ γ * ε * BΔ := by
    calc
      |γ * ε * lapP (fun z => φ z.2) (0, x)| = (γ * ε) *
          |lapP (fun z => φ z.2) (0, x)| := by
            rw [abs_mul, abs_of_nonneg (mul_nonneg hγ.le hε.le)]
      _ ≤ γ * ε * BΔ := mul_le_mul_of_nonneg_left (hΔbound x hx)
        (mul_nonneg hγ.le hε.le)
  have hGbound (x : Phase d) (hx : x ∈ K) : |G x| ≤ CG := by
    cases direction with
    | forward =>
        have hG : G x = inner ℝ x.p (gradQ (fun z => φ z.2) (0, x))
            - inner ℝ (gradient U x.q - γ • x.p)
              (gradP (fun z => φ z.2) (0, x))
            - γ * ε * lapP (fun z => φ z.2) (0, x) := by
          simp [G, gibbsAdjointTestOperator, adjOp]
          ring
        rw [hG]
        calc
          |inner ℝ x.p (gradQ (fun z => φ z.2) (0, x)) -
              inner ℝ (gradient U x.q - γ • x.p)
                (gradP (fun z => φ z.2) (0, x)) -
              γ * ε * lapP (fun z => φ z.2) (0, x)| ≤
              |inner ℝ x.p (gradQ (fun z => φ z.2) (0, x))| +
                |inner ℝ (gradient U x.q - γ • x.p)
                  (gradP (fun z => φ z.2) (0, x))| +
                |γ * ε * lapP (fun z => φ z.2) (0, x)| := by
                  simpa [abs_neg, sub_eq_add_neg, add_assoc] using
                    weightedTestsEquivalenceAbsSumFour
                      (inner ℝ x.p (gradQ (fun z => φ z.2) (0, x)))
                      (-inner ℝ (gradient U x.q - γ • x.p)
                        (gradP (fun z => φ z.2) (0, x)))
                      (-(γ * ε * lapP (fun z => φ z.2) (0, x))) 0
          _ ≤ CG := by
            have hi := hinnerQ x hx
            have hf := hforceMinus x hx
            have hd := hdiffusion x hx
            dsimp [CG]
            nlinarith [hi, hf, hd]
    | adjoint =>
        have hG : G x = -inner ℝ x.p (gradQ (fun z => φ z.2) (0, x))
            + inner ℝ (gradient U x.q + γ • x.p)
              (gradP (fun z => φ z.2) (0, x))
            - γ * ε * lapP (fun z => φ z.2) (0, x) := by
          simp [G, gibbsAdjointTestOperator, generator]
          ring
        rw [hG]
        calc
          |-inner ℝ x.p (gradQ (fun z => φ z.2) (0, x)) +
              inner ℝ (gradient U x.q + γ • x.p)
                (gradP (fun z => φ z.2) (0, x)) -
              γ * ε * lapP (fun z => φ z.2) (0, x)| ≤
              |inner ℝ x.p (gradQ (fun z => φ z.2) (0, x))| +
                |inner ℝ (gradient U x.q + γ • x.p)
                  (gradP (fun z => φ z.2) (0, x))| +
                |γ * ε * lapP (fun z => φ z.2) (0, x)| := by
                  simpa [abs_neg, sub_eq_add_neg, add_assoc] using
                    weightedTestsEquivalenceAbsSumFour
                      (-inner ℝ x.p (gradQ (fun z => φ z.2) (0, x)))
                      (inner ℝ (gradient U x.q + γ • x.p)
                        (gradP (fun z => φ z.2) (0, x)))
                      (-(γ * ε * lapP (fun z => φ z.2) (0, x))) 0
          _ ≤ CG := by
            have hi := hinnerQ x hx
            have hf := hforcePlus x hx
            have hd := hdiffusion x hx
            dsimp [CG]
            nlinarith [hi, hf, hd]
  have hObound (x : Phase d) (hx : x ∈ K) : |O x| ≤ CO := by
    cases direction with
    | forward =>
        have hO : O x = inner ℝ x.p (gradQ (fun z => φ z.2) (0, x))
            - inner ℝ (gradient U x.q + γ • x.p)
              (gradP (fun z => φ z.2) (0, x))
            - γ * (d : ℝ) * φ x - γ * ε * lapP (fun z => φ z.2) (0, x) := by
          simp [O, phaseLebesgueAdjointFor, spatialLebesgueAdjointFor,
            spatialLebesgueAdjoint]
          ring
        rw [hO]
        calc
          |inner ℝ x.p (gradQ (fun z => φ z.2) (0, x)) -
              inner ℝ (gradient U x.q + γ • x.p)
                (gradP (fun z => φ z.2) (0, x)) - γ * (d : ℝ) * φ x -
              γ * ε * lapP (fun z => φ z.2) (0, x)| ≤
              |inner ℝ x.p (gradQ (fun z => φ z.2) (0, x))| +
                |inner ℝ (gradient U x.q + γ • x.p)
                  (gradP (fun z => φ z.2) (0, x))| +
                |γ * (d : ℝ) * φ x| +
                |γ * ε * lapP (fun z => φ z.2) (0, x)| := by
                  simpa [sub_eq_add_neg, abs_neg, add_assoc] using
                    weightedTestsEquivalenceAbsSumFour
                      (inner ℝ x.p (gradQ (fun z => φ z.2) (0, x)))
                      (-inner ℝ (gradient U x.q + γ • x.p)
                        (gradP (fun z => φ z.2) (0, x)))
                      (-(γ * (d : ℝ) * φ x))
                      (-(γ * ε * lapP (fun z => φ z.2) (0, x)))
          _ ≤ CO := by
            have hi := hinnerQ x hx
            have hf := hforcePlus x hx
            have hz := hzeroth x hx
            have hd := hdiffusion x hx
            dsimp [CO]
            nlinarith [hi, hf, hz, hd]
    | adjoint =>
        have hO : O x = -inner ℝ x.p (gradQ (fun z => φ z.2) (0, x))
            + inner ℝ (gradient U x.q - γ • x.p)
              (gradP (fun z => φ z.2) (0, x))
            - γ * (d : ℝ) * φ x - γ * ε * lapP (fun z => φ z.2) (0, x) := by
          simp [O, phaseLebesgueAdjointFor, spatialLebesgueAdjointFor,
            spatialLebesgueAdjointOfAdjOp]
          ring
        rw [hO]
        calc
          |-inner ℝ x.p (gradQ (fun z => φ z.2) (0, x)) +
              inner ℝ (gradient U x.q - γ • x.p)
                (gradP (fun z => φ z.2) (0, x)) - γ * (d : ℝ) * φ x -
              γ * ε * lapP (fun z => φ z.2) (0, x)| ≤
              |inner ℝ x.p (gradQ (fun z => φ z.2) (0, x))| +
                |inner ℝ (gradient U x.q - γ • x.p)
                  (gradP (fun z => φ z.2) (0, x))| +
                |γ * (d : ℝ) * φ x| +
                |γ * ε * lapP (fun z => φ z.2) (0, x)| := by
                  simpa [sub_eq_add_neg, abs_neg, add_assoc] using
                    weightedTestsEquivalenceAbsSumFour
                      (-inner ℝ x.p (gradQ (fun z => φ z.2) (0, x)))
                      (inner ℝ (gradient U x.q - γ • x.p)
                        (gradP (fun z => φ z.2) (0, x)))
                      (-(γ * (d : ℝ) * φ x))
                      (-(γ * ε * lapP (fun z => φ z.2) (0, x)))
          _ ≤ CO := by
            have hi := hinnerQ x hx
            have hf := hforceMinus x hx
            have hz := hzeroth x hx
            have hd := hdiffusion x hx
            dsimp [CO]
            nlinarith [hi, hf, hz, hd]
  change Measurable G ∧ Measurable O ∧ tsupport G ⊆ tsupport φ ∧
    tsupport O ⊆ tsupport φ ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂(volume.restrict (tsupport φ)),
        ‖G x‖ ≤ C ∧ ‖O x‖ ≤ C
  refine ⟨?_, ?_, hsupport.1, hsupport.2, ?_⟩
  · exact hmeasG
  · exact hmeasO
  · refine ⟨max CG CO, le_max_of_le_left hCG, ?_⟩
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    constructor
    · simpa [Real.norm_eq_abs] using (hGbound x hx).trans (le_max_left _ _)
    · simpa [Real.norm_eq_abs] using (hObound x hx).trans (le_max_right _ _)

end GKEK.Internal.Cauchy

end
