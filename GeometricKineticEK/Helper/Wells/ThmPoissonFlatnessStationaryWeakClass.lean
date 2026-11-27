/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.WeakSolutions
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessStationaryWeakClass.ForwardStationaryLiftPreimage

/-!
# Weak kinetic class of the stationary Poisson extension

The local Poisson class controls the position transport in a local negative Sobolev norm and, after
position reflection, gives the stationary kinetic weak equation (the stationary weak class step in
the proof of Theorem (thm:poisson-flatness)). -/

@[expose] public section

open MeasureTheory Set
open Filter Topology
open scoped ContDiff ENNReal NNReal Laplacian

namespace GKEK.Internal.Wells

set_option linter.style.haveILetI false

private theorem poissonFlatnessPhaseMkMeasurePreserving {d : ℕ} :
    MeasurePreserving
      (fun z : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk z.1 z.2)
      (volume : Measure (GKEK.Pos d × GKEK.Pos d)) volume := by
  simpa [GKEK.Phase.mk] using
    (WithLp.volume_preserving_toLp (GKEK.Pos d) (GKEK.Pos d))

private theorem poissonFlatnessPhaseMkContinuous {d : ℕ} :
    Continuous (fun z : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk z.1 z.2) := by
  simpa [GKEK.Phase.mk] using
    (WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d))

/-- **The stationary weak class step in the proof of Theorem (thm:poisson-flatness).** Transfer a
compact-local phase `L²` bound to the position--momentum product coordinates. -/
theorem poisson_flatness_memLp_phase_mk {d : ℕ} {D : Set (GKEK.Phase d)}
    {f : GKEK.Phase d → ℝ} (hf : GKEK.LocallyMemLpOn volume D f)
    (Q : Set (GKEK.Pos d × GKEK.Pos d)) (hQcompact : IsCompact (closure Q))
    (hQD : Set.image
      (fun z : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk z.1 z.2) (closure Q) ⊆ D) :
    MemLp (fun z : GKEK.Pos d × GKEK.Pos d =>
      f (GKEK.Phase.mk z.1 z.2)) 2 (volume.restrict Q) := by
  let toPhase : GKEK.Pos d × GKEK.Pos d → GKEK.Phase d :=
    fun z => GKEK.Phase.mk z.1 z.2
  let K : Set (GKEK.Phase d) := toPhase '' closure Q
  have hKcompact : IsCompact K := by
    exact hQcompact.image poissonFlatnessPhaseMkContinuous
  have hKD : K ⊆ D := by
    simpa only [K, toPhase] using hQD
  have hfK : MemLp f 2 (volume.restrict K) := hf K hKcompact hKD
  have hpres : MeasurePreserving toPhase
      (volume.restrict (toPhase ⁻¹' K)) (volume.restrict K) :=
    poissonFlatnessPhaseMkMeasurePreserving.restrict_preimage hKcompact.measurableSet
  have hfpre : MemLp (fun z => f (toPhase z)) 2
      (volume.restrict (toPhase ⁻¹' K)) := by
    change MemLp (f ∘ toPhase) 2 (volume.restrict (toPhase ⁻¹' K))
    exact hfK.comp_measurePreserving hpres
  have hQpre : Q ⊆ toPhase ⁻¹' K := by
    intro z hz
    exact ⟨z, subset_closure hz, rfl⟩
  exact hfpre.mono_measure (Measure.restrict_mono_set (μ := volume) hQpre)

private theorem poissonFlatnessMemLpPhaseMkVector {d : ℕ}
    {D : Set (GKEK.Phase d)} {f : GKEK.Phase d → GKEK.Pos d}
    (hf : GKEK.LocallyMemLpOn volume D f)
    (Q : Set (GKEK.Pos d × GKEK.Pos d)) (hQcompact : IsCompact (closure Q))
    (hQD : Set.image
      (fun z : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk z.1 z.2)
      (closure Q) ⊆ D) :
    MemLp (fun z : GKEK.Pos d × GKEK.Pos d =>
      f (GKEK.Phase.mk z.1 z.2)) 2 (volume.restrict Q) := by
  let toPhase : GKEK.Pos d × GKEK.Pos d → GKEK.Phase d :=
    fun z => GKEK.Phase.mk z.1 z.2
  let K : Set (GKEK.Phase d) := toPhase '' closure Q
  have hKcompact : IsCompact K := hQcompact.image poissonFlatnessPhaseMkContinuous
  have hKD : K ⊆ D := by simpa only [K, toPhase] using hQD
  have hfK : MemLp f 2 (volume.restrict K) := hf K hKcompact hKD
  have hpres : MeasurePreserving toPhase
      (volume.restrict (toPhase ⁻¹' K)) (volume.restrict K) :=
    poissonFlatnessPhaseMkMeasurePreserving.restrict_preimage hKcompact.measurableSet
  have hfpre : MemLp (fun z => f (toPhase z)) 2
      (volume.restrict (toPhase ⁻¹' K)) := by
    change MemLp (f ∘ toPhase) 2 (volume.restrict (toPhase ⁻¹' K))
    exact hfK.comp_measurePreserving hpres
  have hQpre : Q ⊆ toPhase ⁻¹' K := by
    intro z hz
    exact ⟨z, subset_closure hz, rfl⟩
  exact hfpre.mono_measure (Measure.restrict_mono_set (μ := volume) hQpre)

private theorem poissonFlatnessGradQPairing {d : ℕ}
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (q p : GKEK.Pos d) :
    inner ℝ p (GKEK.gradQ (fun z : ℝ × GKEK.Phase d =>
      η (z.2.q, z.2.p)) (0, GKEK.Phase.mk q p)) =
      fderiv ℝ (fun q' => η (q', p)) q p := by
  simp [GKEK.gradQ, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]

private theorem poissonFlatnessSliceFDeriv {d : ℕ}
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (hη : ContDiff ℝ ∞ η)
    (q p v : GKEK.Pos d) :
    fderiv ℝ (fun q' => η (q', p)) q v = fderiv ℝ η (q, p) (v, 0) := by
  have hη' : HasFDerivAt η (fderiv ℝ η (q, p)) (q, p) :=
    (hη.differentiable (by norm_num) (q, p)).hasFDerivAt
  have hcomp := HasFDerivAt.comp (f := fun q' : GKEK.Pos d => (q', p))
    (g := η) (x := q) hη' (hasFDerivAt_prodMk_left q p)
  have hcomp' : HasFDerivAt (fun q' => η (q', p))
      ((fderiv ℝ η (q, p)).comp (ContinuousLinearMap.inl ℝ
        (GKEK.Pos d) (GKEK.Pos d))) q := by
    change HasFDerivAt (η ∘ (fun q' : GKEK.Pos d => (q', p))) _ _
    exact hcomp
  have h := congrArg (fun L : GKEK.Pos d →L[ℝ] ℝ => L v) hcomp'.fderiv
  simpa using h

private theorem poissonFlatnessQDerivative_continuous {d : ℕ}
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (hη : ContDiff ℝ ∞ η) :
    Continuous (fun z : GKEK.Pos d × GKEK.Pos d =>
      fderiv ℝ (fun q => η (q, z.2)) z.1 z.2) := by
  have hfd : Continuous (fderiv ℝ η) := hη.continuous_fderiv (by norm_num)
  have hvec : Continuous (fun z : GKEK.Pos d × GKEK.Pos d =>
      (z.2, (0 : GKEK.Pos d))) := by
    fun_prop
  have happly : Continuous (fun z : GKEK.Pos d × GKEK.Pos d =>
      (fderiv ℝ η z) (z.2, 0)) := Continuous.clm_apply hfd hvec
  have hEq : (fun z : GKEK.Pos d × GKEK.Pos d =>
      fderiv ℝ (fun q => η (q, z.2)) z.1 z.2) =
      fun z => fderiv ℝ η z (z.2, 0) := by
    funext z
    exact poissonFlatnessSliceFDeriv η hη z.1 z.2 z.2
  rw [hEq]
  exact happly

private theorem poissonFlatnessSlicePGradient_continuous {d : ℕ}
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (hη : ContDiff ℝ ∞ η) :
    Continuous (fun z : GKEK.Pos d × GKEK.Pos d =>
      gradient (fun p => η (z.1, p)) z.2) := by
  have hfd : Continuous (fderiv ℝ η) := hη.continuous_fderiv (by norm_num)
  have hslice : Continuous (fun z : GKEK.Pos d × GKEK.Pos d =>
      fderiv ℝ (fun p => η (z.1, p)) z.2) := by
    have hcomp : Continuous (fun z : GKEK.Pos d × GKEK.Pos d =>
        (fderiv ℝ η z).comp (ContinuousLinearMap.inr ℝ
          (GKEK.Pos d) (GKEK.Pos d))) := hfd.clm_comp continuous_const
    have hEq : (fun z : GKEK.Pos d × GKEK.Pos d =>
        fderiv ℝ (fun p => η (z.1, p)) z.2) =
        fun z => (fderiv ℝ η z).comp (ContinuousLinearMap.inr ℝ
          (GKEK.Pos d) (GKEK.Pos d)) := by
      funext z
      apply ContinuousLinearMap.ext
      intro v
      have hη' : HasFDerivAt η (fderiv ℝ η (z.1, z.2)) (z.1, z.2) :=
        (hη.differentiable (by norm_num) (z.1, z.2)).hasFDerivAt
      have hcomp := HasFDerivAt.comp (f := fun p' : GKEK.Pos d => (z.1, p'))
        (g := η) (x := z.2) hη' (hasFDerivAt_prodMk_right z.1 z.2)
      have hslice' : HasFDerivAt (fun p => η (z.1, p))
          ((fderiv ℝ η (z.1, z.2)).comp (ContinuousLinearMap.inr ℝ
            (GKEK.Pos d) (GKEK.Pos d))) z.2 := by
        change HasFDerivAt (η ∘ (fun p' : GKEK.Pos d => (z.1, p'))) _ _
        exact hcomp
      simpa using congrArg (fun L : GKEK.Pos d →L[ℝ] ℝ => L v) hslice'.fderiv
    rw [hEq]
    exact hcomp
  have hgrad : Continuous (fun z : GKEK.Pos d × GKEK.Pos d =>
      (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm
        (fderiv ℝ (fun p => η (z.1, p)) z.2)) :=
    (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.continuous.comp hslice
  simpa only [gradient] using hgrad

/-- **The stationary weak class step in the proof of Theorem (thm:poisson-flatness).** The combined
test and momentum-gradient norm belongs to local `L²`. -/
theorem poisson_flatness_test_norm_memLp {d : ℕ}
    (Q : Set (GKEK.Pos d × GKEK.Pos d)) (hQopen : IsOpen Q)
    (hQcompact : IsCompact (closure Q))
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (hη : ContDiff ℝ ∞ η) :
    MemLp (fun z : GKEK.Pos d × GKEK.Pos d =>
      Real.sqrt ((η z) ^ 2 +
        ‖gradient (fun p => η (z.1, p)) z.2‖ ^ 2))
      2 (volume.restrict Q) := by
  let n : GKEK.Pos d × GKEK.Pos d → ℝ := fun z =>
    Real.sqrt ((η z) ^ 2 + ‖gradient (fun p => η (z.1, p)) z.2‖ ^ 2)
  have hn : Continuous n := by
    have hgrad := poissonFlatnessSlicePGradient_continuous η hη
    change Continuous (fun z => Real.sqrt
      ((η z) ^ 2 + ‖gradient (fun p => η (z.1, p)) z.2‖ ^ 2))
    fun_prop
  obtain ⟨C, hC⟩ := hQcompact.exists_bound_of_continuousOn hn.continuousOn
  have hμQlt : volume Q < (⊤ : ℝ≥0∞) :=
    (measure_mono subset_closure).trans_lt hQcompact.measure_lt_top
  letI poissonFlatnessFiniteTestDomain : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr hμQlt.ne
  have hnAE : ∀ᵐ z ∂(volume.restrict Q), ‖n z‖ ≤ C := by
    filter_upwards [ae_restrict_mem hQopen.measurableSet] with z hz
    exact hC z (subset_closure hz)
  have hnTop : MemLp n (⊤ : ℝ≥0∞) (volume.restrict Q) :=
    MeasureTheory.memLp_top_of_bound hn.measurable.aestronglyMeasurable C hnAE
  have hnTwo : MemLp n 2 (volume.restrict Q) := hnTop.mono_exponent (by norm_num)
  simpa [n] using hnTwo

private theorem poissonFlatnessGradientLocallyBounded {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → ℝ) (hf : LocallyLipschitz f) (x : E) :
    ∃ s ∈ 𝓝 x, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ s, ‖gradient f y‖ ≤ C := by
  obtain ⟨C, t, htx, hLip⟩ := hf x
  refine ⟨interior t, isOpen_interior.mem_nhds ?_, C, C.coe_nonneg, ?_⟩
  · exact mem_interior_iff_mem_nhds.mpr htx
  · intro y hy
    have hty : t ∈ 𝓝 y := mem_of_superset
      (isOpen_interior.mem_nhds hy) interior_subset
    have hderiv := norm_fderiv_le_of_lipschitzOn ℝ hty hLip
    simpa only [gradient, (InnerProductSpace.toDual ℝ E).symm.norm_map] using hderiv

/-- **The stationary weak class step in the proof of Theorem (thm:poisson-flatness).** A locally
Lipschitz potential has bounded a.e. gradient on compact position sets. -/
theorem poisson_flatness_gradient_bound_on_compact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU : LocallyLipschitz U) (K : Set (GKEK.Pos d))
    (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖gradient U x‖ ≤ C := by
  classical
  have hcover : ∀ i : K, ∃ c : ℝ≥0, ∃ V : Set (GKEK.Pos d),
      IsOpen V ∧ i.1 ∈ V ∧ LipschitzOnWith c U V := by
    intro i
    obtain ⟨c, t, ht, hLip⟩ := hU i.1
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ht
    exact ⟨c, Metric.ball i.1 r, Metric.isOpen_ball, Metric.mem_ball_self hr,
      hLip.mono hball⟩
  choose c V hVopen hxV hLip using hcover
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hVopen (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  let C : ℝ := ∑ i ∈ s, (c i : ℝ)
  refine ⟨C, ?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ => (c i).2
  · intro x hx
    have hxcover : x ∈ ⋃ y ∈ s, V y := hs hx
    simp only [mem_iUnion, mem_iUnion] at hxcover
    obtain ⟨y, hy, hxy⟩ := hxcover
    have hgrad : ‖gradient U x‖ ≤ (c y : ℝ) := by
      calc
        ‖gradient U x‖ = ‖fderiv ℝ U x‖ := by
          simp only [gradient, (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.norm_map]
        _ ≤ (c y : ℝ) := norm_fderiv_le_of_lipschitzOn ℝ
          ((hVopen y).mem_nhds hxy) (hLip y)
    have hle : (c y : ℝ) ≤ C := by
      dsimp [C]
      exact Finset.single_le_sum (fun z hz => (c z).2) hy
    exact hgrad.trans hle

/-- **The stationary weak class step in the proof of Theorem (thm:poisson-flatness).** The drift
`∇U(q) + γp` is bounded on compact position--momentum sets. -/
theorem poisson_flatness_force_bound_on_compact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU : LocallyLipschitz U) (γ : ℝ)
    (Q : Set (GKEK.Pos d × GKEK.Pos d)) (hQ : IsCompact (closure Q)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ closure Q,
      ‖gradient U z.1 + γ • z.2‖ ≤ C := by
  let Kq : Set (GKEK.Pos d) := Prod.fst '' closure Q
  let Kp : Set (GKEK.Pos d) := Prod.snd '' closure Q
  have hKq : IsCompact Kq := hQ.image continuous_fst
  have hKp : IsCompact Kp := hQ.image continuous_snd
  obtain ⟨Cq, hCq, hgrad⟩ := poisson_flatness_gradient_bound_on_compact U hU Kq hKq
  obtain ⟨Cp₀, hp₀⟩ := hKp.bddAbove_image
    (continuous_norm : Continuous (fun p : GKEK.Pos d => ‖p‖)).continuousOn
  let Cp : ℝ := max Cp₀ 0
  have hCp : 0 ≤ Cp := le_max_right _ _
  have hp : ∀ p ∈ Kp, ‖p‖ ≤ Cp := fun p hp =>
    (hp₀ ⟨p, hp, rfl⟩).trans (le_max_left _ _)
  refine ⟨Cq + |γ| * Cp, add_nonneg hCq (mul_nonneg (abs_nonneg γ) hCp), ?_⟩
  intro z hz
  have hzq : z.1 ∈ Kq := ⟨z, hz, rfl⟩
  have hzp : z.2 ∈ Kp := ⟨z, hz, rfl⟩
  calc
    ‖gradient U z.1 + γ • z.2‖ ≤ ‖gradient U z.1‖ + ‖γ • z.2‖ := norm_add_le _ _
    _ ≤ Cq + |γ| * Cp := add_le_add (hgrad z.1 hzq) (by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hp z.2 hzp) (abs_nonneg γ))

/-- **The stationary weak class step in the proof of Theorem (thm:poisson-flatness).** Position
reflection preserves Lebesgue measure on phase space. -/
theorem poisson_flatness_position_reflection_measure_preserving {d : ℕ} :
    MeasurePreserving
      (fun x : GKEK.Phase d => GKEK.Phase.mk (-x.q) x.p) volume volume := by
  let ePhase : GKEK.Phase d ≃ₜ (GKEK.Pos d × GKEK.Pos d) :=
    WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)
  let flip : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d × GKEK.Pos d :=
    fun z => (-z.1, z.2)
  have hcoord : MeasurePreserving (fun x : GKEK.Phase d => (x.q, x.p))
      volume (volume : Measure (GKEK.Pos d × GKEK.Pos d)) := by
    have h := MeasureTheory.MeasurePreserving.symm
      ePhase.toMeasurableEquiv.symm poissonFlatnessPhaseMkMeasurePreserving
    convert h using 1
    funext x
    rfl
  have hflip : MeasurePreserving flip
      (volume : Measure (GKEK.Pos d × GKEK.Pos d)) volume := by
    have hprod := MeasureTheory.MeasurePreserving.prod
      (Measure.measurePreserving_neg (volume : Measure (GKEK.Pos d)))
      (MeasureTheory.MeasurePreserving.id (volume : Measure (GKEK.Pos d)))
    have hprod' : MeasurePreserving flip
        ((volume : Measure (GKEK.Pos d)).prod volume)
        ((volume : Measure (GKEK.Pos d)).prod volume) := by
      convert hprod using 1
      funext z
      rfl
    simpa only [Measure.volume_eq_prod] using hprod'
  have hcomp := poissonFlatnessPhaseMkMeasurePreserving.comp (hflip.comp hcoord)
  have hEq : (fun x : GKEK.Phase d =>
      GKEK.Phase.mk ((flip (x.q, x.p)).1) ((flip (x.q, x.p)).2)) =
      (fun x : GKEK.Phase d => GKEK.Phase.mk (-x.q) x.p) := by
    funext x
    simp [flip]
  have hcomp' : MeasurePreserving
      (fun x : GKEK.Phase d =>
        GKEK.Phase.mk ((flip (x.q, x.p)).1) ((flip (x.q, x.p)).2)) volume volume := by
    change MeasurePreserving
      ((fun z : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk z.1 z.2) ∘
        flip ∘ (fun x : GKEK.Phase d => (x.q, x.p))) volume volume at hcomp
    convert hcomp using 1
    funext x
    rfl
  rw [hEq] at hcomp'
  exact hcomp'

/-- **The stationary weak class step in the proof of Theorem (thm:poisson-flatness).** The position
reflection used to write the stationary extension as a kinetic solution. -/
def poisson_flatness_position_reflection {d : ℕ}
    (x : GKEK.Phase d) : GKEK.Phase d := GKEK.Phase.mk (-x.q) x.p

private theorem poisson_flatness_position_reflection_involutive {d : ℕ} :
    Function.Involutive (poisson_flatness_position_reflection : GKEK.Phase d → GKEK.Phase d) := by
  intro x
  change GKEK.Phase.mk
    (-((GKEK.Phase.mk (-x.q) x.p).q))
    (GKEK.Phase.mk (-x.q) x.p).p = x
  simp only [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk, neg_neg]

private theorem poisson_flatness_position_reflection_continuous {d : ℕ} :
    Continuous (poisson_flatness_position_reflection : GKEK.Phase d → GKEK.Phase d) := by
  change Continuous (fun x : GKEK.Phase d => WithLp.toLp 2 (-x.q, x.p))
  apply (WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp
  have hcoord : Continuous (fun x : GKEK.Phase d => (x.q, x.p)) := by
    change Continuous (fun x : GKEK.Phase d =>
      ((WithLp.ofLp x).1, (WithLp.ofLp x).2))
    exact WithLp.prod_continuous_ofLp 2 (GKEK.Pos d) (GKEK.Pos d)
  exact Continuous.prodMk (continuous_neg.comp continuous_fst) continuous_snd |>.comp hcoord

private def poisson_flatness_position_reflectionHomeomorph {d : ℕ} :
    GKEK.Phase d ≃ₜ GKEK.Phase d where
  toEquiv := {
    toFun := poisson_flatness_position_reflection
    invFun := poisson_flatness_position_reflection
    left_inv := poisson_flatness_position_reflection_involutive
    right_inv := poisson_flatness_position_reflection_involutive }
  continuous_toFun := poisson_flatness_position_reflection_continuous
  continuous_invFun := poisson_flatness_position_reflection_continuous

/-- **The stationary weak class step in the proof of Theorem (thm:poisson-flatness).** Reflection
carries an open phase domain to an open reflected domain. -/
theorem poisson_flatness_position_reflection_preimage_open {d : ℕ}
    {D : Set (GKEK.Phase d)} (hD : IsOpen D) :
    IsOpen (poisson_flatness_position_reflection ⁻¹' D) :=
  hD.preimage poisson_flatness_position_reflection_continuous

private theorem poissonFlatnessMemLpReflection {d : ℕ}
    {D : Set (GKEK.Phase d)} {f : GKEK.Phase d → ℝ}
    (hf : GKEK.LocallyMemLpOn volume D f) (K : Set (GKEK.Phase d))
    (hK : IsCompact K) (hKD : K ⊆ poisson_flatness_position_reflection ⁻¹' D) :
    MemLp (fun x => f (poisson_flatness_position_reflection x)) 2 (volume.restrict K) := by
  let K₀ : Set (GKEK.Phase d) := poisson_flatness_position_reflection '' K
  have hK₀ : IsCompact K₀ := hK.image poisson_flatness_position_reflection_continuous
  have hK₀D : K₀ ⊆ D := by
    rintro x ⟨y, hy, rfl⟩
    exact hKD hy
  have hfK₀ : MemLp f 2 (volume.restrict K₀) := hf K₀ hK₀ hK₀D
  have hpres : MeasurePreserving poisson_flatness_position_reflection
      (volume.restrict (poisson_flatness_position_reflection ⁻¹' K₀))
      (volume.restrict K₀) :=
    poisson_flatness_position_reflection_measure_preserving.restrict_preimage hK₀.measurableSet
  have hfpre : MemLp (fun x => f (poisson_flatness_position_reflection x)) 2
      (volume.restrict (poisson_flatness_position_reflection ⁻¹' K₀)) :=
    hfK₀.comp_measurePreserving hpres
  have hKpre : K ⊆ poisson_flatness_position_reflection ⁻¹' K₀ := by
    rintro x hx
    exact ⟨x, hx, rfl⟩
  exact hfpre.mono_measure (Measure.restrict_mono_set (μ := volume) hKpre)

/-- **The stationary weak class step in the proof of Theorem (thm:poisson-flatness).** Pull back
compact-local `L²` data to compact spacetime sets after position reflection. -/
theorem poisson_flatness_memLp_static_spacetime {d : ℕ}
    {D : Set (GKEK.Phase d)} {f : GKEK.Phase d → ℝ}
    (hf : GKEK.LocallyMemLpOn volume D f)
    (K : Set (ℝ × GKEK.Phase d)) (hK : IsCompact K)
    (hKD : Prod.snd '' K ⊆ poisson_flatness_position_reflection ⁻¹' D) :
    MemLp (fun z => f (poisson_flatness_position_reflection z.2)) 2
      ((volume.prod volume).restrict K) := by
  let Kt : Set ℝ := Prod.fst '' K
  let Kx : Set (GKEK.Phase d) := Prod.snd '' K
  have hKt : IsCompact Kt := hK.image continuous_fst
  have hKx : IsCompact Kx := hK.image continuous_snd
  letI poissonFlatnessFiniteTime : IsFiniteMeasure (volume.restrict Kt) :=
    isFiniteMeasure_restrict.mpr hKt.measure_lt_top.ne
  have hfKx : MemLp (fun x => f (poisson_flatness_position_reflection x)) 2
      (volume.restrict Kx) :=
    poissonFlatnessMemLpReflection hf Kx hKx hKD
  have hfRect : MemLp (fun z : ℝ × GKEK.Phase d =>
      f (poisson_flatness_position_reflection z.2)) 2
      ((volume.restrict Kt).prod (volume.restrict Kx)) :=
    hfKx.comp_snd (volume.restrict Kt)
  have hfRect' : MemLp (fun z : ℝ × GKEK.Phase d =>
      f (poisson_flatness_position_reflection z.2)) 2
      ((volume.prod volume).restrict (Kt ×ˢ Kx)) := by
    rw [← Measure.prod_restrict]
    exact hfRect
  have hKrect : K ⊆ Kt ×ˢ Kx := by
    rintro z hz
    exact ⟨⟨z, hz, rfl⟩, ⟨z, hz, rfl⟩⟩
  exact hfRect'.mono_measure (Measure.restrict_mono_set (μ := volume.prod volume) hKrect)

private def poissonFlatnessPhaseTest {d : ℕ}
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) : GKEK.Phase d → ℝ :=
  fun x => η (x.q, x.p)

private theorem poissonFlatnessPhaseTest_contDiff {d : ℕ}
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (poissonFlatnessPhaseTest η) := by
  change ContDiff ℝ ∞ (η ∘ (WithLp.prodContinuousLinearEquiv 2 ℝ
    (GKEK.Pos d) (GKEK.Pos d)))
  exact hη.comp (WithLp.prodContinuousLinearEquiv 2 ℝ
    (GKEK.Pos d) (GKEK.Pos d)).contDiff

private theorem poissonFlatnessPhaseTest_hasCompactSupport {d : ℕ}
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (hη : HasCompactSupport η) :
    HasCompactSupport (poissonFlatnessPhaseTest η) := by
  change HasCompactSupport (η ∘ (WithLp.homeomorphProd 2
    (GKEK.Pos d) (GKEK.Pos d)))
  exact hη.comp_homeomorph (WithLp.homeomorphProd 2
    (GKEK.Pos d) (GKEK.Pos d))

private theorem poissonFlatnessPhaseTest_tsupport {d : ℕ}
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (Q : Set (GKEK.Pos d × GKEK.Pos d))
    (hη : tsupport η ⊆ Q) :
    tsupport (poissonFlatnessPhaseTest η) ⊆
      Set.image (fun z : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk z.1 z.2) Q := by
  let hhomeo := WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)
  have hcomp : tsupport (poissonFlatnessPhaseTest η) = hhomeo ⁻¹' tsupport η := by
    change tsupport (η ∘ hhomeo) = hhomeo ⁻¹' tsupport η
    exact tsupport_comp_eq_preimage η hhomeo
  intro x hx
  rw [hcomp] at hx
  have hxQ : hhomeo x ∈ Q := hη hx
  exact ⟨hhomeo x, hxQ, by
    change WithLp.toLp 2 (WithLp.fst x, WithLp.snd x) = x
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d)
      (GKEK.Pos d)).toLinearEquiv.left_inv x⟩

private theorem poissonFlatnessSlicePDerivative {d : ℕ}
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (hη : ContDiff ℝ ∞ η)
    (q p v : GKEK.Pos d) :
    fderiv ℝ (fun p' => η (q, p')) p v = fderiv ℝ η (q, p) (0, v) := by
  have hη' : HasFDerivAt η (fderiv ℝ η (q, p)) (q, p) :=
    (hη.differentiable (by norm_num) (q, p)).hasFDerivAt
  have hcomp := HasFDerivAt.comp (f := fun p' : GKEK.Pos d => (q, p'))
    (g := η) (x := p) hη' (hasFDerivAt_prodMk_right q p)
  have hcomp' : HasFDerivAt (fun p' => η (q, p'))
      ((fderiv ℝ η (q, p)).comp (ContinuousLinearMap.inr ℝ
        (GKEK.Pos d) (GKEK.Pos d))) p := by
    change HasFDerivAt (η ∘ (fun p' : GKEK.Pos d => (q, p'))) _ _
    exact hcomp
  have h := congrArg (fun L : GKEK.Pos d →L[ℝ] ℝ => L v) hcomp'.fderiv
  simpa using h

private noncomputable def poissonFlatnessProductMomentumPartial {d : ℕ}
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (i : Fin d) :
    GKEK.Pos d × GKEK.Pos d → ℝ :=
  fun z => fderiv ℝ (fun p => η (z.1, p)) z.2 (EuclideanSpace.single i 1)

private theorem poissonFlatnessProductMomentumPartial_contDiff {d : ℕ}
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (hη : ContDiff ℝ ∞ η) (i : Fin d) :
    ContDiff ℝ ∞ (poissonFlatnessProductMomentumPartial η i) := by
  have hpartial : ContDiff ℝ ∞
      (fun z : GKEK.Pos d × GKEK.Pos d =>
        fderiv ℝ η z (0, EuclideanSpace.single i 1)) := by
    have hpartial' := hη.contDiff_fderiv_apply (m := ∞) (by norm_num)
    let v : GKEK.Pos d × GKEK.Pos d :=
      (0, EuclideanSpace.single i 1)
    have hmap : ContDiff ℝ ∞
        (fun z : GKEK.Pos d × GKEK.Pos d =>
          (z, v)) := by
      fun_prop
    exact hpartial'.comp hmap
  have hEq : poissonFlatnessProductMomentumPartial η i =
      fun z => fderiv ℝ η z (0, EuclideanSpace.single i 1) := by
    funext z
    exact poissonFlatnessSlicePDerivative η hη z.1 z.2 (EuclideanSpace.single i 1)
  rw [hEq]
  exact hpartial

private theorem poissonFlatnessProductMomentumPartial_hasCompactSupport {d : ℕ}
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (i : Fin d) :
    HasCompactSupport (poissonFlatnessProductMomentumPartial η i) := by
  have hpartial := hηc.fderiv_apply ℝ
    ((0 : GKEK.Pos d), EuclideanSpace.single i 1)
  have hEq : poissonFlatnessProductMomentumPartial η i =
      fun z => fderiv ℝ η z (0, EuclideanSpace.single i 1) := by
    funext z
    exact poissonFlatnessSlicePDerivative η hη z.1 z.2 (EuclideanSpace.single i 1)
  rw [hEq]
  exact hpartial

private theorem poissonFlatnessProductMomentumPartial_tsupport {d : ℕ}
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (hη : ContDiff ℝ ∞ η) (i : Fin d) :
    tsupport (poissonFlatnessProductMomentumPartial η i) ⊆ tsupport η := by
  have hEq : poissonFlatnessProductMomentumPartial η i =
      fun z => fderiv ℝ η z (0, EuclideanSpace.single i 1) := by
    funext z
    exact poissonFlatnessSlicePDerivative η hη z.1 z.2 (EuclideanSpace.single i 1)
  rw [hEq]
  exact tsupport_fderiv_apply_subset ℝ (0, EuclideanSpace.single i 1)

private theorem poissonFlatnessPhaseTest_partial_tsupport {d : ℕ}
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (hη : ContDiff ℝ ∞ η) (i : Fin d) :
    tsupport (GKEK.phaseMomentumPartial (poissonFlatnessPhaseTest η) i) ⊆
      tsupport (poissonFlatnessPhaseTest η) := by
  let hhomeo := WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)
  have hpartial : GKEK.phaseMomentumPartial (poissonFlatnessPhaseTest η) i =
      fun x => poissonFlatnessProductMomentumPartial η i (hhomeo x) := by
    funext x
    simp [GKEK.phaseMomentumPartial, poissonFlatnessPhaseTest,
      poissonFlatnessProductMomentumPartial, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p, hhomeo, WithLp.homeomorphProd, WithLp.equiv]
  have hprod : tsupport (poissonFlatnessProductMomentumPartial η i) ⊆ tsupport η :=
    poissonFlatnessProductMomentumPartial_tsupport η hη i
  have hphase : tsupport (poissonFlatnessPhaseTest η) = hhomeo ⁻¹' tsupport η := by
    change tsupport (η ∘ hhomeo) = hhomeo ⁻¹' tsupport η
    exact tsupport_comp_eq_preimage η hhomeo
  rw [hpartial]
  change tsupport (poissonFlatnessProductMomentumPartial η i ∘ hhomeo) ⊆ _
  rw [tsupport_comp_eq_preimage _ hhomeo, hphase]
  exact Set.preimage_mono hprod

private theorem poissonFlatnessPhaseTest_partial_pullback {d : ℕ}
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (i : Fin d)
    (z : GKEK.Pos d × GKEK.Pos d) :
    GKEK.phaseMomentumPartial (poissonFlatnessPhaseTest η) i
        (GKEK.Phase.mk z.1 z.2) = poissonFlatnessProductMomentumPartial η i z := by
  simp [GKEK.phaseMomentumPartial, poissonFlatnessPhaseTest,
    poissonFlatnessProductMomentumPartial, GKEK.Phase.mk,
    GKEK.Phase.q, GKEK.Phase.p]

private theorem poissonFlatness_tsupport_subset_of_eq_zero {α : Type*}
    [TopologicalSpace α] {f : α → ℝ} {S : Set α} (hS : IsClosed S)
    (hzero : ∀ x, x ∉ S → f x = 0) : tsupport f ⊆ S := by
  rw [tsupport]
  refine closure_minimal ?_ hS
  intro x hx
  change f x ≠ 0 at hx
  by_contra hxS
  exact hx (hzero x hxS)

private theorem poissonFlatnessPhaseTest_gradQ_tsupport {d : ℕ}
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (hη : ContDiff ℝ ∞ η) :
    tsupport (fun x : GKEK.Phase d =>
      inner ℝ x.p (GKEK.gradQ (fun z => poissonFlatnessPhaseTest η z.2) (0, x))) ⊆
      tsupport (poissonFlatnessPhaseTest η) := by
  apply poissonFlatness_tsupport_subset_of_eq_zero
    (S := tsupport (poissonFlatnessPhaseTest η)) (isClosed_tsupport _)
  intro x hx
  let hhomeo := WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)
  have hphase : tsupport (poissonFlatnessPhaseTest η) = hhomeo ⁻¹' tsupport η := by
    change tsupport (η ∘ hhomeo) = hhomeo ⁻¹' tsupport η
    exact tsupport_comp_eq_preimage η hhomeo
  have hxη : (x.q, x.p) ∉ tsupport η := by
    intro hmem
    apply hx
    rw [hphase]
    change (WithLp.fst x, WithLp.snd x) ∈ tsupport η
    simpa [GKEK.Phase.q, GKEK.Phase.p] using hmem
  have hgrad := poissonFlatnessGradQPairing η x.q x.p
  have hslice := poissonFlatnessSliceFDeriv η hη x.q x.p x.p
  have hzero : fderiv ℝ η (x.q, x.p) = 0 :=
    fderiv_of_notMem_tsupport ℝ hxη
  have hxEq : GKEK.Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp 2 x
  calc
    inner ℝ x.p (GKEK.gradQ (fun z => poissonFlatnessPhaseTest η z.2) (0, x)) =
        fderiv ℝ (fun q' => η (q', x.p)) x.q x.p := by
          rw [← hxEq]
          simpa [poissonFlatnessPhaseTest, GKEK.Phase.mk,
            GKEK.Phase.q, GKEK.Phase.p] using hgrad
    _ = fderiv ℝ η (x.q, x.p) (x.p, 0) := hslice
    _ = 0 := by rw [hzero]; simp

private theorem poissonFlatnessPhaseTest_gradP_pair_tsupport {d : ℕ}
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (hη : ContDiff ℝ ∞ η)
    (F : GKEK.Phase d → GKEK.Pos d) :
    tsupport (fun x : GKEK.Phase d =>
      inner ℝ (F x) (GKEK.gradP (fun z => poissonFlatnessPhaseTest η z.2) (0, x))) ⊆
      tsupport (poissonFlatnessPhaseTest η) := by
  apply poissonFlatness_tsupport_subset_of_eq_zero
    (S := tsupport (poissonFlatnessPhaseTest η)) (isClosed_tsupport _)
  intro x hx
  let hhomeo := WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)
  have hphase : tsupport (poissonFlatnessPhaseTest η) = hhomeo ⁻¹' tsupport η := by
    change tsupport (η ∘ hhomeo) = hhomeo ⁻¹' tsupport η
    exact tsupport_comp_eq_preimage η hhomeo
  have hxη : (x.q, x.p) ∉ tsupport η := by
    intro hmem
    apply hx
    rw [hphase]
    change (WithLp.fst x, WithLp.snd x) ∈ tsupport η
    simpa [GKEK.Phase.q, GKEK.Phase.p] using hmem
  have hzero : fderiv ℝ η (x.q, x.p) = 0 :=
    fderiv_of_notMem_tsupport ℝ hxη
  have hslice : fderiv ℝ (fun p' => η (x.q, p')) x.p = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [poissonFlatnessSlicePDerivative η hη x.q x.p v, hzero]
    simp
  have hgrad : gradient (fun p' => η (x.q, p')) x.p = 0 := by
    simp [gradient, hslice]
  change inner ℝ (F x) (gradient (fun p' => η (x.q, p')) x.p) = 0
  simp [hgrad]

private theorem poissonFlatness_setIntegral_phaseMk {d : ℕ}
    {D : Set (GKEK.Phase d)} {Q : Set (GKEK.Pos d × GKEK.Pos d)}
    {f : GKEK.Phase d → ℝ} (hD : IsOpen D)
    (hQcompact : IsCompact (closure Q))
    (hQD : Set.image (fun z : GKEK.Pos d × GKEK.Pos d =>
      GKEK.Phase.mk z.1 z.2) (closure Q) ⊆ D)
    (hfsupp : tsupport f ⊆ Set.image (fun z : GKEK.Pos d × GKEK.Pos d =>
      GKEK.Phase.mk z.1 z.2) Q) :
    ∫ x in D, f x ∂volume =
      ∫ z in Q, f (GKEK.Phase.mk z.1 z.2) ∂volume := by
  let toPhase : GKEK.Pos d × GKEK.Pos d → GKEK.Phase d :=
    fun z => GKEK.Phase.mk z.1 z.2
  let S : Set (GKEK.Phase d) := toPhase '' closure Q
  have hScompact : IsCompact S := hQcompact.image poissonFlatnessPhaseMkContinuous
  have hSD : S ⊆ D := by
    simpa [S, toPhase] using hQD
  have hDS : ∫ x in D, f x ∂volume = ∫ x in S, f x ∂volume := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet hSD
    intro x hx
    have hxnot : x ∉ Set.image toPhase Q := by
      intro hxQ
      exact hx.2 (Set.image_mono subset_closure hxQ)
    exact image_eq_zero_of_notMem_tsupport (fun hmem => hxnot (hfsupp hmem))
  have hchange : ∫ x in S, f x ∂volume =
      ∫ z in closure Q, f (toPhase z) ∂volume := by
    simpa [S] using poissonFlatnessPhaseMkMeasurePreserving.setIntegral_image_emb
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).symm.measurableEmbedding
      f (closure Q)
  have hboundary : ∫ z in closure Q, f (toPhase z) ∂volume =
      ∫ z in Q, f (toPhase z) ∂volume := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isClosed_closure.measurableSet
      subset_closure
    intro z hz
    have hznot : toPhase z ∉ Set.image toPhase Q := by
      rintro ⟨w, hw, hEq⟩
      have : w = z := by
        have hcoord := congrArg (fun x : GKEK.Phase d => (x.q, x.p)) hEq
        have hpair : (w.1, w.2) = (z.1, z.2) := by
          simpa [toPhase, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hcoord
        exact Prod.ext_iff.mpr (Prod.ext_iff.mp hpair)
      exact hz.2 (this ▸ hw)
    exact image_eq_zero_of_notMem_tsupport (fun hmem => hznot (hfsupp hmem))
  exact hDS.trans (hchange.trans hboundary)

private theorem poissonFlatnessPairing_integrable {d : ℕ}
    {D : Set (GKEK.Phase d)} {T : GKEK.Phase d → ℝ}
    (hT : GKEK.LocallyMemLpOn volume D T)
    (Q : Set (GKEK.Pos d × GKEK.Pos d))
    (hQcompact : IsCompact (closure Q))
    (hQD : Set.image (fun z : GKEK.Pos d × GKEK.Pos d =>
      GKEK.Phase.mk z.1 z.2) (closure Q) ⊆ D)
    (g : GKEK.Pos d × GKEK.Pos d → ℝ)
    (hg : AEStronglyMeasurable g (volume.restrict Q))
    (C : ℝ) (hC : ∀ᵐ z ∂(volume.restrict Q), ‖g z‖ ≤ C) :
    IntegrableOn (fun z : GKEK.Pos d × GKEK.Pos d =>
      T (GKEK.Phase.mk z.1 z.2) * g z) Q volume := by
  have hTQ : MemLp (fun z : GKEK.Pos d × GKEK.Pos d =>
      T (GKEK.Phase.mk z.1 z.2)) 2 (volume.restrict Q) :=
    poisson_flatness_memLp_phase_mk hT Q hQcompact hQD
  have hμQlt : volume Q < (⊤ : ℝ≥0∞) :=
    (measure_mono subset_closure).trans_lt hQcompact.measure_lt_top
  letI poissonFlatnessFinitePairDomain : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr hμQlt.ne
  have hgTop : MemLp g (⊤ : ℝ≥0∞) (volume.restrict Q) :=
    MeasureTheory.memLp_top_of_bound hg C hC
  have hprod : MemLp (fun z : GKEK.Pos d × GKEK.Pos d =>
      T (GKEK.Phase.mk z.1 z.2) * g z) 2 (volume.restrict Q) := hTQ.mul hgTop
  have hprodOne : MemLp (fun z : GKEK.Pos d × GKEK.Pos d =>
      T (GKEK.Phase.mk z.1 z.2) * g z) 1 (volume.restrict Q) :=
    hprod.mono_exponent (by norm_num)
  change Integrable (fun z : GKEK.Pos d × GKEK.Pos d =>
    T (GKEK.Phase.mk z.1 z.2) * g z) (volume.restrict Q)
  exact memLp_one_iff_integrable.mp hprodOne

private theorem poissonFlatnessContinuousPairing_integrable {d : ℕ}
    {D : Set (GKEK.Phase d)} {T : GKEK.Phase d → ℝ}
    (hT : GKEK.LocallyMemLpOn volume D T)
    (Q : Set (GKEK.Pos d × GKEK.Pos d)) (hQopen : IsOpen Q)
    (hQcompact : IsCompact (closure Q))
    (hQD : Set.image (fun z : GKEK.Pos d × GKEK.Pos d =>
      GKEK.Phase.mk z.1 z.2) (closure Q) ⊆ D)
    (g : GKEK.Pos d × GKEK.Pos d → ℝ) (hg : Continuous g) :
    IntegrableOn (fun z : GKEK.Pos d × GKEK.Pos d =>
      T (GKEK.Phase.mk z.1 z.2) * g z) Q volume := by
  obtain ⟨C, hC⟩ := hQcompact.exists_bound_of_continuousOn hg.continuousOn
  have hμQlt : volume Q < (⊤ : ℝ≥0∞) :=
    (measure_mono subset_closure).trans_lt hQcompact.measure_lt_top
  letI poissonFlatnessFiniteContinuousPairDomain : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr hμQlt.ne
  have hCAE : ∀ᵐ z ∂(volume.restrict Q), ‖g z‖ ≤ C := by
    filter_upwards [ae_restrict_mem hQopen.measurableSet] with z hz
    exact hC z (subset_closure hz)
  exact poissonFlatnessPairing_integrable hT Q hQcompact hQD g
    hg.measurable.aestronglyMeasurable C hCAE

private theorem poissonFlatness_integral_mul_norm_le_eLpNorm
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f g : α → E}
    (hf : MemLp f (2 : ℝ≥0∞) μ) (hg : MemLp g (2 : ℝ≥0∞) μ) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤
      (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have hpq : (2 : ℝ).HolderConjugate 2 :=
    (Real.holderConjugate_iff (p := 2) (q := 2)).2 ⟨by norm_num, by norm_num⟩
  have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hf
  have hg' : MemLp g (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hg
  have h := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq hpq hf' hg'
  have hfInt : 0 ≤ ∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall fun x => by positivity)
  have hgInt : 0 ≤ ∫ x, ‖g x‖ ^ (2 : ℝ) ∂μ :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall fun x => by positivity)
  have hfEq : (eLpNorm f (2 : ℝ≥0∞) μ).toReal =
      (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ ((2 : ℝ)⁻¹) := by
    rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hf]
    have htwo : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    rw [htwo]
    exact ENNReal.toReal_ofReal (Real.rpow_nonneg hfInt ((2 : ℝ)⁻¹))
  have hgEq : (eLpNorm g (2 : ℝ≥0∞) μ).toReal =
      (∫ x, ‖g x‖ ^ (2 : ℝ) ∂μ) ^ ((2 : ℝ)⁻¹) := by
    rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hg]
    have htwo : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    rw [htwo]
    exact ENNReal.toReal_ofReal (Real.rpow_nonneg hgInt ((2 : ℝ)⁻¹))
  rw [hfEq, hgEq]
  simpa [one_div] using h

private theorem poissonFlatness_abs_integral_mul_le_eLpNorm
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f (2 : ℝ≥0∞) μ) (hg : MemLp g (2 : ℝ≥0∞) μ) :
    |∫ x, f x * g x ∂μ| ≤
      (eLpNorm f (2 : ℝ≥0∞) μ).toReal * (eLpNorm g (2 : ℝ≥0∞) μ).toReal := by
  calc
    |∫ x, f x * g x ∂μ| = ‖∫ x, f x * g x ∂μ‖ := by rw [Real.norm_eq_abs]
    _ ≤ ∫ x, ‖f x * g x‖ ∂μ :=
      norm_integral_le_integral_norm (fun x => f x * g x)
    _ = ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by
      congr 1
      funext x
      rw [norm_mul]
    _ ≤ _ := poissonFlatness_integral_mul_norm_le_eLpNorm hf hg

private theorem poissonFlatness_abs_integral_inner_le_eLpNorm
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {μ : Measure α}
    {f g : α → E} (hf : MemLp f (2 : ℝ≥0∞) μ)
    (hg : MemLp g (2 : ℝ≥0∞) μ) :
    |∫ x, inner ℝ (f x) (g x) ∂μ| ≤
      (eLpNorm f (2 : ℝ≥0∞) μ).toReal * (eLpNorm g (2 : ℝ≥0∞) μ).toReal := by
  let f₂ : α →₂[μ] E := hf.toLp f
  let g₂ : α →₂[μ] E := hg.toLp g
  have hrep : (∫ x, inner ℝ (f x) (g x) ∂μ) = inner ℝ f₂ g₂ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    simp only [f₂, g₂, hfx, hgx]
  rw [hrep, ← Real.norm_eq_abs]
  calc
    ‖inner ℝ f₂ g₂‖ ≤ ‖f₂‖ * ‖g₂‖ := norm_inner_le_norm _ _
    _ = (eLpNorm f (2 : ℝ≥0∞) μ).toReal *
        (eLpNorm g (2 : ℝ≥0∞) μ).toReal := by
      simp [f₂, g₂, Lp.norm_toLp]

private theorem poissonFlatness_test_components_le_norm {d : ℕ}
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (z : GKEK.Pos d × GKEK.Pos d) :
    ‖η z‖ ≤ Real.sqrt (η z ^ 2 +
        ‖gradient (fun p => η (z.1, p)) z.2‖ ^ 2) ∧
      ‖gradient (fun p => η (z.1, p)) z.2‖ ≤
        Real.sqrt (η z ^ 2 +
          ‖gradient (fun p => η (z.1, p)) z.2‖ ^ 2) := by
  constructor
  · rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  · exact (Real.le_sqrt (norm_nonneg _) (by positivity)).2
      (le_add_of_nonneg_left (sq_nonneg _))

private theorem poissonFlatness_test_component_memLp {d : ℕ}
    (Q : Set (GKEK.Pos d × GKEK.Pos d)) (hQopen : IsOpen Q)
    (hQcompact : IsCompact (closure Q))
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (hη : ContDiff ℝ ∞ η) :
    let μQ := volume.restrict Q
    let n : GKEK.Pos d × GKEK.Pos d → ℝ := fun z =>
      Real.sqrt (η z ^ 2 +
        ‖gradient (fun p => η (z.1, p)) z.2‖ ^ 2)
    MemLp η 2 μQ ∧
      MemLp (fun z => gradient (fun p => η (z.1, p)) z.2) 2 μQ ∧
      eLpNorm η 2 μQ ≤ eLpNorm n 2 μQ ∧
      eLpNorm (fun z => gradient (fun p => η (z.1, p)) z.2) 2 μQ ≤
        eLpNorm n 2 μQ := by
  dsimp
  let n : GKEK.Pos d × GKEK.Pos d → ℝ := fun z =>
    Real.sqrt (η z ^ 2 +
      ‖gradient (fun p => η (z.1, p)) z.2‖ ^ 2)
  have hn : MemLp n 2 (volume.restrict Q) := by
    simpa [n] using poisson_flatness_test_norm_memLp Q hQopen hQcompact η hη
  have hηmeas : AEStronglyMeasurable η (volume.restrict Q) :=
    hη.continuous.aestronglyMeasurable
  have hgmeas : AEStronglyMeasurable
      (fun z : GKEK.Pos d × GKEK.Pos d =>
        gradient (fun p => η (z.1, p)) z.2) (volume.restrict Q) :=
    (poissonFlatnessSlicePGradient_continuous η hη).aestronglyMeasurable
  have hηdom : ∀ᵐ z ∂(volume.restrict Q), ‖η z‖ ≤ n z := by
    filter_upwards [] with z
    have h := (poissonFlatness_test_components_le_norm η z).1
    simpa [n] using h
  have hgdom : ∀ᵐ z ∂(volume.restrict Q),
      ‖gradient (fun p => η (z.1, p)) z.2‖ ≤ n z := by
    filter_upwards [] with z
    have h := (poissonFlatness_test_components_le_norm η z).2
    simpa [n] using h
  refine ⟨hn.mono' hηmeas hηdom, hn.mono' hgmeas hgdom, ?_, ?_⟩
  · exact eLpNorm_mono_ae hηmeas (Filter.Eventually.of_forall fun z =>
      by simpa [n, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)] using
          (poissonFlatness_test_components_le_norm η z).1)
  · exact eLpNorm_mono_ae hgmeas (Filter.Eventually.of_forall fun z =>
      by simpa [n, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)] using
          (poissonFlatness_test_components_le_norm η z).2)

private theorem poissonFlatness_forcePair_memLp {d : ℕ}
    (U : GKEK.Pos d → ℝ) (_hU : LocallyLipschitz U) (γ : ℝ)
    (Q : Set (GKEK.Pos d × GKEK.Pos d)) (hQopen : IsOpen Q)
    (hQcompact : IsCompact (closure Q)) (M : ℝ) (hM : 0 ≤ M)
    (hforce : ∀ z ∈ closure Q, ‖gradient U z.1 + γ • z.2‖ ≤ M)
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (hη : ContDiff ℝ ∞ η) :
    MemLp (fun z => inner ℝ (gradient U z.1 + γ • z.2)
        (gradient (fun p => η (z.1, p)) z.2)) 2 (volume.restrict Q) ∧
      eLpNorm (fun z => inner ℝ (gradient U z.1 + γ • z.2)
        (gradient (fun p => η (z.1, p)) z.2)) 2 (volume.restrict Q) ≤
        ‖M‖ₑ * eLpNorm
          (fun z : GKEK.Pos d × GKEK.Pos d =>
            Real.sqrt (η z ^ 2 +
              ‖gradient (fun p => η (z.1, p)) z.2‖ ^ 2))
          2 (volume.restrict Q) := by
  let n : GKEK.Pos d × GKEK.Pos d → ℝ := fun z =>
    Real.sqrt (η z ^ 2 +
      ‖gradient (fun p => η (z.1, p)) z.2‖ ^ 2)
  have hn : MemLp n 2 (volume.restrict Q) := by
    simpa [n] using poisson_flatness_test_norm_memLp Q hQopen hQcompact η hη
  have hgradMeas : Measurable (gradient U) := by
    change Measurable ((InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm ∘
      fderiv ℝ U)
    exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.continuous.measurable.comp
      (measurable_fderiv ℝ U)
  have hforceMeas : Measurable
      (fun z : GKEK.Pos d × GKEK.Pos d => gradient U z.1 + γ • z.2) := by
    exact (hgradMeas.comp measurable_fst).add
      ((measurable_const : Measurable (fun _ : GKEK.Pos d × GKEK.Pos d => γ)).smul
        measurable_snd)
  have hgradTestMeas : Measurable
      (fun z : GKEK.Pos d × GKEK.Pos d =>
        gradient (fun p => η (z.1, p)) z.2) :=
    (poissonFlatnessSlicePGradient_continuous η hη).measurable
  have hpairMeas : Measurable
      (fun z : GKEK.Pos d × GKEK.Pos d =>
        inner ℝ (gradient U z.1 + γ • z.2)
          (gradient (fun p => η (z.1, p)) z.2)) :=
    hforceMeas.inner hgradTestMeas
  have hpairAEM : AEStronglyMeasurable
      (fun z : GKEK.Pos d × GKEK.Pos d =>
        inner ℝ (gradient U z.1 + γ • z.2)
          (gradient (fun p => η (z.1, p)) z.2)) (volume.restrict Q) :=
    hpairMeas.aestronglyMeasurable
  have hpairBound : ∀ᵐ z ∂(volume.restrict Q),
      ‖inner ℝ (gradient U z.1 + γ • z.2)
        (gradient (fun p => η (z.1, p)) z.2)‖ ≤ M * n z := by
    filter_upwards [ae_restrict_mem hQopen.measurableSet] with z hz
    have hF := hforce z (subset_closure hz)
    have hgrad := (poissonFlatness_test_components_le_norm η z).2
    calc
      ‖inner ℝ (gradient U z.1 + γ • z.2)
          (gradient (fun p => η (z.1, p)) z.2)‖ ≤
          ‖gradient U z.1 + γ • z.2‖ *
            ‖gradient (fun p => η (z.1, p)) z.2‖ := abs_real_inner_le_norm _ _
      _ ≤ M * n z := mul_le_mul hF hgrad (norm_nonneg _) hM
  have hpairLp : MemLp (fun z : GKEK.Pos d × GKEK.Pos d =>
      inner ℝ (gradient U z.1 + γ • z.2)
        (gradient (fun p => η (z.1, p)) z.2)) 2 (volume.restrict Q) := by
    have hscaled := hn.const_mul M
    have hscaledEq : (fun z : GKEK.Pos d × GKEK.Pos d => M * n z) = M • n := by
      funext z
      simp [smul_eq_mul]
    rw [hscaledEq] at hscaled
    exact hscaled.mono' hpairAEM hpairBound
  have hpairMono : eLpNorm
      (fun z : GKEK.Pos d × GKEK.Pos d =>
        inner ℝ (gradient U z.1 + γ • z.2)
          (gradient (fun p => η (z.1, p)) z.2)) 2 (volume.restrict Q) ≤
      eLpNorm (M • n) 2 (volume.restrict Q) :=
    eLpNorm_mono_ae hpairAEM (hpairBound.mono fun z hz => by
      calc
        ‖inner ℝ (gradient U z.1 + γ • z.2)
            (gradient (fun p => η (z.1, p)) z.2)‖ ≤ M * n z := hz
        _ = ‖(M • n) z‖ := by
          have hnz : 0 ≤ n z := by dsimp [n]; positivity
          calc
            M * n z = |M * n z| := (abs_of_nonneg (mul_nonneg hM hnz)).symm
            _ = ‖(M • n) z‖ := by simp [smul_eq_mul, Real.norm_eq_abs])
  have hpairNorm : eLpNorm
      (fun z : GKEK.Pos d × GKEK.Pos d =>
        inner ℝ (gradient U z.1 + γ • z.2)
          (gradient (fun p => η (z.1, p)) z.2)) 2 (volume.restrict Q) ≤
      ‖M‖ₑ * eLpNorm n 2 (volume.restrict Q) := by
    calc
      _ ≤ eLpNorm (M • n) 2 (volume.restrict Q) := hpairMono
      _ = ‖M‖ₑ * eLpNorm n 2 (volume.restrict Q) := by
        rw [eLpNorm_const_smul]
  exact ⟨hpairLp, by simpa [n] using hpairNorm⟩

private theorem poissonFlatness_sourcePair_bound {d : ℕ}
    (Q : Set (GKEK.Pos d × GKEK.Pos d)) (hQopen : IsOpen Q)
    (hQcompact : IsCompact (closure Q))
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (hη : ContDiff ℝ ∞ η) :
    Integrable η (volume.restrict Q) ∧
      |∫ z in Q, η z ∂volume| ≤
        (eLpNorm (fun _ : GKEK.Pos d × GKEK.Pos d => (1 : ℝ))
          2 (volume.restrict Q)).toReal *
        (eLpNorm (fun z : GKEK.Pos d × GKEK.Pos d =>
          Real.sqrt (η z ^ 2 +
            ‖gradient (fun p => η (z.1, p)) z.2‖ ^ 2))
          2 (volume.restrict Q)).toReal := by
  let μQ : Measure (GKEK.Pos d × GKEK.Pos d) := volume.restrict Q
  have hμQlt : volume Q < (⊤ : ℝ≥0∞) :=
    (measure_mono subset_closure).trans_lt hQcompact.measure_lt_top
  letI poissonFlatnessFiniteSourceDomain : IsFiniteMeasure μQ :=
    isFiniteMeasure_restrict.mpr hμQlt.ne
  have hηLp : MemLp η 2 μQ := by
    exact (poissonFlatness_test_component_memLp Q hQopen hQcompact η hη).1
  have hn : MemLp (fun z : GKEK.Pos d × GKEK.Pos d =>
      Real.sqrt (η z ^ 2 +
        ‖gradient (fun p => η (z.1, p)) z.2‖ ^ 2)) 2 μQ := by
    simpa [μQ] using poisson_flatness_test_norm_memLp Q hQopen hQcompact η hη
  have hηNorm : eLpNorm η 2 μQ ≤
      eLpNorm (fun z : GKEK.Pos d × GKEK.Pos d =>
        Real.sqrt (η z ^ 2 +
          ‖gradient (fun p => η (z.1, p)) z.2‖ ^ 2)) 2 μQ :=
    (poissonFlatness_test_component_memLp Q hQopen hQcompact η hη).2.2.1
  have hone : MemLp (fun _ : GKEK.Pos d × GKEK.Pos d => (1 : ℝ)) 2 μQ :=
    memLp_const 1
  have hηOne : MemLp η 1 μQ := hηLp.mono_exponent (by norm_num)
  refine ⟨memLp_one_iff_integrable.mp hηOne, ?_⟩
  have hholder := poissonFlatness_abs_integral_mul_le_eLpNorm hone hηLp
  have hholder' : |∫ z in Q, η z ∂volume| ≤
      (eLpNorm (fun _ : GKEK.Pos d × GKEK.Pos d => (1 : ℝ))
        2 μQ).toReal * (eLpNorm η 2 μQ).toReal := by
    simpa [μQ] using hholder
  calc
    |∫ z in Q, η z ∂volume| ≤
        (eLpNorm (fun _ : GKEK.Pos d × GKEK.Pos d => (1 : ℝ))
          2 μQ).toReal * (eLpNorm η 2 μQ).toReal := hholder'
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (ne_of_lt hn.eLpNorm_lt_top) hηNorm)
      (ENNReal.toReal_nonneg)

private theorem poissonFlatnessLocallyMemLpOn_coordinate {d : ℕ}
    {D : Set (GKEK.Phase d)} {G : GKEK.Phase d → GKEK.Pos d}
    (hG : GKEK.LocallyMemLpOn volume D G) (i : Fin d) :
    GKEK.LocallyMemLpOn volume D (fun x => G x i) := by
  intro K hK hKD
  have hGK := hG K hK hKD
  have hmeas : AEStronglyMeasurable (fun x => G x i) (volume.restrict K) := by
    exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp_aestronglyMeasurable
      hGK.aestronglyMeasurable
  have hbound : ∀ x, ‖G x i‖ ≤ ‖G x‖ := by
    intro x
    letI : Fact ((1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    exact PiLp.norm_apply_le (G x) i
  exact hGK.norm.mono' hmeas (Filter.Eventually.of_forall hbound)

private theorem poissonFlatness_weak_partial_product {d : ℕ}
    {D : Set (GKEK.Phase d)} {T : GKEK.Phase d → ℝ}
    {G : GKEK.Phase d → GKEK.Pos d}
    (Dq Dp : Set (GKEK.Pos d)) (hD : IsOpen D)
    (hQcompact : IsCompact (closure (Dq ×ˢ Dp))) (hQD : Set.image
      (fun z : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk z.1 z.2)
      (closure (Dq ×ˢ Dp)) ⊆ D)
    (hG : GKEK.HasWeakMomentumGradientOn D T G)
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hηsupp : tsupport η ⊆ Dq ×ˢ Dp)
    (i : Fin d) :
    ∫ z in Dq ×ˢ Dp, T (GKEK.Phase.mk z.1 z.2) *
      poissonFlatnessProductMomentumPartial
        (poissonFlatnessProductMomentumPartial η i) i z ∂volume =
      -∫ z in Dq ×ˢ Dp, G (GKEK.Phase.mk z.1 z.2) i *
        poissonFlatnessProductMomentumPartial η i z ∂volume := by
  let Q : Set (GKEK.Pos d × GKEK.Pos d) := Dq ×ˢ Dp
  let φ : GKEK.Phase d → ℝ := poissonFlatnessPhaseTest η
  let ψ : GKEK.Phase d → ℝ := GKEK.phaseMomentumPartial φ i
  have hφtest : GKEK.IsPhaseTest φ := by
    exact ⟨poissonFlatnessPhaseTest_contDiff η hη,
      poissonFlatnessPhaseTest_hasCompactSupport η hηc⟩
  have hφsupp : tsupport φ ⊆ Set.image
      (fun z : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk z.1 z.2) Q :=
    poissonFlatnessPhaseTest_tsupport η Q hηsupp
  let hhomeo := WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)
  have hψeq : ψ = fun x => poissonFlatnessProductMomentumPartial η i (hhomeo x) := by
    funext x
    simp [ψ, φ, GKEK.phaseMomentumPartial, poissonFlatnessPhaseTest,
      poissonFlatnessProductMomentumPartial, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p, hhomeo, WithLp.homeomorphProd, WithLp.equiv]
  have hhomeoCD : ContDiff ℝ ∞ hhomeo := by
    change ContDiff ℝ ∞
      (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d))
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ
      (GKEK.Pos d) (GKEK.Pos d)).contDiff
  have hψtest : GKEK.IsPhaseTest ψ := by
    constructor
    · rw [hψeq]
      exact (poissonFlatnessProductMomentumPartial_contDiff η hη i).comp hhomeoCD
    · rw [hψeq]
      change HasCompactSupport (poissonFlatnessProductMomentumPartial η i ∘ hhomeo)
      exact (poissonFlatnessProductMomentumPartial_hasCompactSupport η hη hηc i).comp_homeomorph hhomeo
  have hψsupp : tsupport ψ ⊆ Set.image
      (fun z : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk z.1 z.2) Q :=
    (poissonFlatnessPhaseTest_partial_tsupport η hη i).trans hφsupp
  have hψD : tsupport ψ ⊆ D := hψsupp.trans (Set.image_mono subset_closure |>.trans hQD)
  rcases hG with ⟨_, _, _, _, hIBP⟩
  have hIBP' := hIBP ψ hψtest hψD i
  have hleft := poissonFlatness_setIntegral_phaseMk hD hQcompact hQD
    (f := fun x => T x * GKEK.phaseMomentumPartial ψ i x)
    (by
      exact (tsupport_mul_subset_right).trans
        ((poissonFlatnessPhaseTest_partial_tsupport
          (poissonFlatnessProductMomentumPartial η i)
          (poissonFlatnessProductMomentumPartial_contDiff η hη i) i).trans
            (poissonFlatnessPhaseTest_partial_tsupport η hη i) |>.trans hφsupp))
  have hright := poissonFlatness_setIntegral_phaseMk hD hQcompact hQD
    (f := fun x => G x i * ψ x)
    (by exact (tsupport_mul_subset_right).trans hψsupp)
  rw [hleft, hright] at hIBP'
  have hψEq : ψ = poissonFlatnessPhaseTest
      (poissonFlatnessProductMomentumPartial η i) := by
    funext x
    simp [ψ, φ, GKEK.phaseMomentumPartial, poissonFlatnessPhaseTest,
      poissonFlatnessProductMomentumPartial, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p]
  rw [hψEq] at hIBP'
  have hsecondPullback :
      (fun z : GKEK.Pos d × GKEK.Pos d =>
        GKEK.phaseMomentumPartial
          (poissonFlatnessPhaseTest (poissonFlatnessProductMomentumPartial η i)) i
          (GKEK.Phase.mk z.1 z.2)) =
      fun z => poissonFlatnessProductMomentumPartial
        (poissonFlatnessProductMomentumPartial η i) i z := by
    funext z
    exact poissonFlatnessPhaseTest_partial_pullback
      (poissonFlatnessProductMomentumPartial η i) i z
  have hleftProduct :
      ∫ z in Q, T (GKEK.Phase.mk z.1 z.2) *
        GKEK.phaseMomentumPartial
          (poissonFlatnessPhaseTest (poissonFlatnessProductMomentumPartial η i)) i
          (GKEK.Phase.mk z.1 z.2) ∂volume =
      ∫ z in Q, T (GKEK.Phase.mk z.1 z.2) *
        poissonFlatnessProductMomentumPartial
          (poissonFlatnessProductMomentumPartial η i) i z ∂volume := by
    apply integral_congr_ae
    filter_upwards [] with z
    rw [congrFun hsecondPullback z]
  have hrightProduct :
      ∫ z in Q, G (GKEK.Phase.mk z.1 z.2) i *
        poissonFlatnessPhaseTest (poissonFlatnessProductMomentumPartial η i)
          (GKEK.Phase.mk z.1 z.2) ∂volume =
      ∫ z in Q, G (GKEK.Phase.mk z.1 z.2) i *
        poissonFlatnessProductMomentumPartial η i z ∂volume := by
    apply integral_congr_ae
    filter_upwards [] with z
    simp [poissonFlatnessPhaseTest, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p]
  rw [hleftProduct, hrightProduct] at hIBP'
  exact hIBP'

private theorem poissonFlatnessLapP_eq_sum_phaseMomentumPartial {d : ℕ}
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (hη : ContDiff ℝ ∞ η) (x : GKEK.Phase d) :
    GKEK.lapP (fun z => poissonFlatnessPhaseTest η z.2) (0, x) =
      ∑ i : Fin d,
        GKEK.phaseMomentumPartial
          (fun y => GKEK.phaseMomentumPartial
            (poissonFlatnessPhaseTest η) i y) i x := by
  let f : GKEK.Pos d → ℝ := fun p => η (x.q, p)
  have hf : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ (η ∘ fun p : GKEK.Pos d => (x.q, p))
    exact hη.comp (by fun_prop)
  rw [GKEK.lapP]
  change Δ f x.p = _
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
  apply Finset.sum_congr rfl
  intro i hi
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x.p :=
    (contDiff_infty_iff_fderiv.mp hf).2.differentiable
      (by simp) x.p
  have happ := fderiv_clm_apply (c := fun y : GKEK.Pos d => fderiv ℝ f y)
    (u := fun _ => e) hfd (differentiableAt_const e)
  have heval := congrArg (fun L : GKEK.Pos d →L[ℝ] ℝ => L e) happ
  have hsecond :
      fderiv ℝ (fun y => fderiv ℝ f y e) x.p e =
        fderiv ℝ (fderiv ℝ f) x.p e e := by
    simpa [fderiv_const] using heval
  simpa [e, GKEK.phaseMomentumPartial, poissonFlatnessPhaseTest,
    GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, f] using hsecond.symm

private theorem poissonFlatnessLapP_tsupport {d : ℕ}
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (hη : ContDiff ℝ ∞ η) :
    tsupport (fun x : GKEK.Phase d =>
      GKEK.lapP (fun z => poissonFlatnessPhaseTest η z.2) (0, x)) ⊆
      tsupport (poissonFlatnessPhaseTest η) := by
  apply poissonFlatness_tsupport_subset_of_eq_zero
    (f := fun x : GKEK.Phase d =>
      GKEK.lapP (fun z => poissonFlatnessPhaseTest η z.2) (0, x))
    (S := tsupport (poissonFlatnessPhaseTest η)) (isClosed_tsupport _)
  intro x hx
  rw [poissonFlatnessLapP_eq_sum_phaseMomentumPartial η hη x]
  apply Finset.sum_eq_zero
  intro i hi
  have hsecond : tsupport
      (GKEK.phaseMomentumPartial
        (fun y => GKEK.phaseMomentumPartial (poissonFlatnessPhaseTest η) i y) i) ⊆
      tsupport (poissonFlatnessPhaseTest η) := by
    exact (poissonFlatnessPhaseTest_partial_tsupport
      (poissonFlatnessProductMomentumPartial η i)
      (poissonFlatnessProductMomentumPartial_contDiff η hη i) i).trans
      (poissonFlatnessPhaseTest_partial_tsupport η hη i)
  exact image_eq_zero_of_notMem_tsupport (fun hmem => hx (hsecond hmem))


private theorem poissonFlatnessPhaseTestAdjoint_tsupport {d : ℕ}
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (hη : ContDiff ℝ ∞ η)
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) :
    tsupport (fun x : GKEK.Phase d =>
      -GKEK.phaseLebesgueAdjointFor .forward U γ ε
        (poissonFlatnessPhaseTest η) x) ⊆
      tsupport (poissonFlatnessPhaseTest η) := by
  apply poissonFlatness_tsupport_subset_of_eq_zero
    (S := tsupport (poissonFlatnessPhaseTest η)) (isClosed_tsupport _)
  intro x hx
  have hqSupport : tsupport (fun y : GKEK.Phase d => inner ℝ y.p
      (GKEK.gradQ (fun z => poissonFlatnessPhaseTest η z.2) (0, y))) ⊆
      tsupport (poissonFlatnessPhaseTest η) :=
    poissonFlatnessPhaseTest_gradQ_tsupport η hη
  have hxq : x ∉ tsupport (fun y : GKEK.Phase d => inner ℝ y.p
      (GKEK.gradQ (fun z => poissonFlatnessPhaseTest η z.2) (0, y))) := by
    intro hm
    exact hx (hqSupport hm)
  have hq : inner ℝ x.p
      (GKEK.gradQ (fun z => poissonFlatnessPhaseTest η z.2) (0, x)) = 0 :=
    image_eq_zero_of_notMem_tsupport
      (f := fun y : GKEK.Phase d => inner ℝ y.p
        (GKEK.gradQ (fun z => poissonFlatnessPhaseTest η z.2) (0, y))) (x := x) hxq
  have hpSupport : tsupport (fun y : GKEK.Phase d =>
      inner ℝ (gradient U y.q + γ • y.p)
        (GKEK.gradP (fun z => poissonFlatnessPhaseTest η z.2) (0, y))) ⊆
      tsupport (poissonFlatnessPhaseTest η) :=
    poissonFlatnessPhaseTest_gradP_pair_tsupport η hη
      (fun y => gradient U y.q + γ • y.p)
  have hxp : x ∉ tsupport (fun y : GKEK.Phase d =>
      inner ℝ (gradient U y.q + γ • y.p)
        (GKEK.gradP (fun z => poissonFlatnessPhaseTest η z.2) (0, y))) := by
    intro hm
    exact hx (hpSupport hm)
  have hp : inner ℝ (gradient U x.q + γ • x.p)
      (GKEK.gradP (fun z => poissonFlatnessPhaseTest η z.2) (0, x)) = 0 :=
    image_eq_zero_of_notMem_tsupport
      (f := fun y : GKEK.Phase d => inner ℝ (gradient U y.q + γ • y.p)
        (GKEK.gradP (fun z => poissonFlatnessPhaseTest η z.2) (0, y))) (x := x) hxp
  have hηx : poissonFlatnessPhaseTest η x = 0 :=
    image_eq_zero_of_notMem_tsupport hx
  have hlap : GKEK.lapP (fun z => poissonFlatnessPhaseTest η z.2) (0, x) = 0 :=
    image_eq_zero_of_notMem_tsupport
      (f := fun y : GKEK.Phase d => GKEK.lapP
        (fun z => poissonFlatnessPhaseTest η z.2) (0, y)) (x := x)
      (fun hm => hx (poissonFlatnessLapP_tsupport η hη hm))
  simp [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
    GKEK.spatialLebesgueAdjoint, hq, hp, hηx, hlap]

private theorem poissonFlatness_weak_equation_product {d : ℕ}
    {D : Set (GKEK.Phase d)} {T : GKEK.Phase d → ℝ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hD : IsOpen D)
    (hWeak : GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε T (fun _ => 1))
    (Dq Dp : Set (GKEK.Pos d)) (hQcompact : IsCompact (closure (Dq ×ˢ Dp)))
    (hQD : Set.image (fun z : GKEK.Pos d × GKEK.Pos d =>
      GKEK.Phase.mk z.1 z.2) (closure (Dq ×ˢ Dp)) ⊆ D)
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hηsupp : tsupport η ⊆ Dq ×ˢ Dp) :
    ∫ z in Dq ×ˢ Dp,
      T (GKEK.Phase.mk z.1 z.2) *
        (fderiv ℝ (fun q => η (q, z.2)) z.1 z.2 -
          inner ℝ (gradient U z.1 + γ • z.2)
            (gradient (fun p => η (z.1, p)) z.2) -
          γ * (d : ℝ) * η z -
          γ * ε * (Δ (fun p => η (z.1, p)) z.2)) ∂volume =
      ∫ z in Dq ×ˢ Dp, η z ∂volume := by
  let Q : Set (GKEK.Pos d × GKEK.Pos d) := Dq ×ˢ Dp
  let φ : GKEK.Phase d → ℝ := poissonFlatnessPhaseTest η
  rcases hWeak with ⟨_, _, _, hWeakEq⟩
  have hφtest : GKEK.IsPhaseTest φ := by
    exact ⟨poissonFlatnessPhaseTest_contDiff η hη,
      poissonFlatnessPhaseTest_hasCompactSupport η hηc⟩
  have hφsupp : tsupport φ ⊆ Set.image
      (fun z : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk z.1 z.2) Q :=
    poissonFlatnessPhaseTest_tsupport η Q hηsupp
  have hφD : tsupport φ ⊆ D :=
    hφsupp.trans (Set.image_mono subset_closure |>.trans hQD)
  have hWeakEq' := hWeakEq φ hφtest hφD
  have hleftChange := poissonFlatness_setIntegral_phaseMk hD hQcompact hQD
    (f := fun x => T x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x))
    ((tsupport_mul_subset_right).trans
      (poissonFlatnessPhaseTestAdjoint_tsupport η hη U γ ε |>.trans hφsupp))
  have hrightChange := poissonFlatness_setIntegral_phaseMk hD hQcompact hQD
    (f := fun x => φ x) hφsupp
  simp only [one_mul] at hWeakEq'
  rw [hleftChange, hrightChange] at hWeakEq'
  have hformula : ∀ z : GKEK.Pos d × GKEK.Pos d,
      T (GKEK.Phase.mk z.1 z.2) *
        (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ
          (GKEK.Phase.mk z.1 z.2)) =
      T (GKEK.Phase.mk z.1 z.2) *
        (fderiv ℝ (fun q => η (q, z.2)) z.1 z.2 -
          inner ℝ (gradient U z.1 + γ • z.2)
            (gradient (fun p => η (z.1, p)) z.2) -
          γ * (d : ℝ) * η z -
          γ * ε * (Δ (fun p => η (z.1, p)) z.2)) := by
    intro z
    have hq : inner ℝ z.2
        (GKEK.gradQ (fun w => poissonFlatnessPhaseTest η w.2)
          (0, GKEK.Phase.mk z.1 z.2)) =
        fderiv ℝ (fun q => η (q, z.2)) z.1 z.2 := by
      simpa [poissonFlatnessPhaseTest, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p] using poissonFlatnessGradQPairing η z.1 z.2
    have hp : GKEK.gradP (fun w => poissonFlatnessPhaseTest η w.2)
          (0, GKEK.Phase.mk z.1 z.2) =
        gradient (fun p => η (z.1, p)) z.2 := by
      simp [GKEK.gradP, poissonFlatnessPhaseTest, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p]
    have hlap : GKEK.lapP (fun w => poissonFlatnessPhaseTest η w.2)
          (0, GKEK.Phase.mk z.1 z.2) = Δ (fun p => η (z.1, p)) z.2 := by
      simp [GKEK.lapP, poissonFlatnessPhaseTest, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p]
    have hφ : φ (GKEK.Phase.mk z.1 z.2) = η z := by
      simp [φ, poissonFlatnessPhaseTest, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p]
    have hφ' : poissonFlatnessPhaseTest η (GKEK.Phase.mk z.1 z.2) = η z := by
      simpa [φ] using hφ
    simp only [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
      GKEK.spatialLebesgueAdjoint]
    dsimp only [φ]
    simp only [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
      WithLp.ofLp_toLp] at hq hp hlap hφ' ⊢
    rw [hφ', hq, hp, hlap]
    ring
  have hpoint : (fun z : GKEK.Pos d × GKEK.Pos d =>
      T (GKEK.Phase.mk z.1 z.2) *
        (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ
          (GKEK.Phase.mk z.1 z.2))) =
      fun z => T (GKEK.Phase.mk z.1 z.2) *
        (fderiv ℝ (fun q => η (q, z.2)) z.1 z.2 -
          inner ℝ (gradient U z.1 + γ • z.2)
            (gradient (fun p => η (z.1, p)) z.2) -
          γ * (d : ℝ) * η z -
          γ * ε * (Δ (fun p => η (z.1, p)) z.2)) := by
    funext z
    exact hformula z
  rw [hpoint] at hWeakEq'
  simpa [Q, φ, poissonFlatnessPhaseTest, GKEK.Phase.mk,
    GKEK.Phase.q, GKEK.Phase.p] using hWeakEq'

private theorem poissonFlatnessPhaseTest_partial_isTest {d : ℕ}
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (i : Fin d) :
    GKEK.IsPhaseTest (GKEK.phaseMomentumPartial (poissonFlatnessPhaseTest η) i) := by
  let hhomeo := WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)
  have hpartial : GKEK.phaseMomentumPartial (poissonFlatnessPhaseTest η) i =
      fun x => poissonFlatnessProductMomentumPartial η i (hhomeo x) := by
    funext x
    simp [GKEK.phaseMomentumPartial, poissonFlatnessPhaseTest,
      poissonFlatnessProductMomentumPartial, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p, hhomeo, WithLp.homeomorphProd, WithLp.equiv]
  have hhomeoContDiff : ContDiff ℝ ∞ hhomeo := by
    change ContDiff ℝ ∞
      (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d))
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).contDiff
  have hcomp : HasCompactSupport
      (fun x : GKEK.Phase d => poissonFlatnessProductMomentumPartial η i (hhomeo x)) := by
    change HasCompactSupport (poissonFlatnessProductMomentumPartial η i ∘ hhomeo)
    exact poissonFlatnessProductMomentumPartial_hasCompactSupport η hη hηc i |>.comp_homeomorph hhomeo
  refine ⟨?_, ?_⟩
  · rw [hpartial]
    exact (poissonFlatnessProductMomentumPartial_contDiff η hη i).comp hhomeoContDiff
  · rw [hpartial]
    exact hcomp

private theorem poissonFlatness_laplace_slice_eq_sum {d : ℕ}
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (hη : ContDiff ℝ ∞ η)
    (z : GKEK.Pos d × GKEK.Pos d) :
    Δ (fun p => η (z.1, p)) z.2 =
      ∑ i : Fin d,
        poissonFlatnessProductMomentumPartial
          (poissonFlatnessProductMomentumPartial η i) i z := by
  have hlap := poissonFlatnessLapP_eq_sum_phaseMomentumPartial η hη
    (GKEK.Phase.mk z.1 z.2)
  have htest (i : Fin d) :
      (fun y => GKEK.phaseMomentumPartial (poissonFlatnessPhaseTest η) i y) =
        poissonFlatnessPhaseTest (poissonFlatnessProductMomentumPartial η i) := by
    funext y
    simp [GKEK.phaseMomentumPartial, poissonFlatnessPhaseTest,
      poissonFlatnessProductMomentumPartial, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p]
  have hsum :
      (∑ i : Fin d, GKEK.phaseMomentumPartial
        (fun y => GKEK.phaseMomentumPartial (poissonFlatnessPhaseTest η) i y) i
        (GKEK.Phase.mk z.1 z.2)) =
      ∑ i : Fin d, poissonFlatnessProductMomentumPartial
        (poissonFlatnessProductMomentumPartial η i) i z := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [htest i]
    exact poissonFlatnessPhaseTest_partial_pullback
      (poissonFlatnessProductMomentumPartial η i) i z
  rw [hsum] at hlap
  simpa [GKEK.lapP, poissonFlatnessPhaseTest, GKEK.Phase.mk,
    GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_toLp] using hlap

private theorem poissonFlatness_laplace_ibp_product {d : ℕ}
    {D : Set (GKEK.Phase d)} {T : GKEK.Phase d → ℝ}
    {G : GKEK.Phase d → GKEK.Pos d}
    (Dq Dp : Set (GKEK.Pos d)) (hDq : IsOpen Dq) (hDp : IsOpen Dp)
    (hD : IsOpen D)
    (hQcompact : IsCompact (closure (Dq ×ˢ Dp))) (hQD : Set.image
      (fun z : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk z.1 z.2)
      (closure (Dq ×ˢ Dp)) ⊆ D)
    (hG : GKEK.HasWeakMomentumGradientOn D T G)
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hηsupp : tsupport η ⊆ Dq ×ˢ Dp) :
    ∫ z in Dq ×ˢ Dp, T (GKEK.Phase.mk z.1 z.2) *
      Δ (fun p => η (z.1, p)) z.2 ∂volume =
      -∫ z in Dq ×ˢ Dp, inner ℝ (G (GKEK.Phase.mk z.1 z.2))
        (gradient (fun p => η (z.1, p)) z.2) ∂volume := by
  let Q : Set (GKEK.Pos d × GKEK.Pos d) := Dq ×ˢ Dp
  let sec : Fin d → GKEK.Pos d × GKEK.Pos d → ℝ := fun i =>
    poissonFlatnessProductMomentumPartial
      (poissonFlatnessProductMomentumPartial η i) i
  have hsecCont (i : Fin d) : Continuous (sec i) := by
    exact (poissonFlatnessProductMomentumPartial_contDiff
      (poissonFlatnessProductMomentumPartial η i)
      (poissonFlatnessProductMomentumPartial_contDiff η hη i) i).continuous
  have hsumPoint : ∀ z : GKEK.Pos d × GKEK.Pos d,
      Δ (fun p => η (z.1, p)) z.2 = ∑ i : Fin d, sec i z := by
    intro z
    exact poissonFlatness_laplace_slice_eq_sum η hη z
  have hTsec (i : Fin d) : IntegrableOn
      (fun z => T (GKEK.Phase.mk z.1 z.2) * sec i z) Q volume := by
    exact poissonFlatnessContinuousPairing_integrable
      hG.2.2.1 Q (by simpa [Q] using IsOpen.prod hDq hDp)
      hQcompact hQD (sec i) (hsecCont i)
  have hGpart (i : Fin d) : IntegrableOn
      (fun z => G (GKEK.Phase.mk z.1 z.2) i *
        poissonFlatnessProductMomentumPartial η i z) Q volume := by
    have hGcoord := poissonFlatnessLocallyMemLpOn_coordinate hG.2.2.2.1 i
    exact poissonFlatnessContinuousPairing_integrable hGcoord Q
      (by simpa [Q] using IsOpen.prod hDq hDp)
      hQcompact hQD (poissonFlatnessProductMomentumPartial η i)
      (poissonFlatnessProductMomentumPartial_contDiff η hη i).continuous
  have hsumIntegral :
      ∫ z in Q, T (GKEK.Phase.mk z.1 z.2) * (∑ i : Fin d, sec i z) ∂volume =
        ∑ i : Fin d, ∫ z in Q,
          T (GKEK.Phase.mk z.1 z.2) * sec i z ∂volume := by
    rw [← integral_finsetSum Finset.univ (fun i hi => hTsec i)]
    congr 1
    funext z
    simp [Finset.mul_sum]
  have hparts : ∀ i : Fin d,
      ∫ z in Q, T (GKEK.Phase.mk z.1 z.2) * sec i z ∂volume =
        -∫ z in Q, G (GKEK.Phase.mk z.1 z.2) i *
          poissonFlatnessProductMomentumPartial η i z ∂volume := by
    intro i
    exact poissonFlatness_weak_partial_product Dq Dp hD hQcompact hQD hG
      η hη hηc hηsupp i
  have hsumParts :
      (∑ i : Fin d, ∫ z in Q,
        T (GKEK.Phase.mk z.1 z.2) * sec i z ∂volume) =
      -∑ i : Fin d, ∫ z in Q,
        G (GKEK.Phase.mk z.1 z.2) i *
          poissonFlatnessProductMomentumPartial η i z ∂volume := by
    calc
      (∑ i : Fin d, ∫ z in Q,
          T (GKEK.Phase.mk z.1 z.2) * sec i z ∂volume)
        = ∑ i : Fin d, -(∫ z in Q,
            G (GKEK.Phase.mk z.1 z.2) i *
              poissonFlatnessProductMomentumPartial η i z ∂volume) := by
                apply Finset.sum_congr rfl
                intro i hi
                exact hparts i
      _ = -∑ i : Fin d, ∫ z in Q,
            G (GKEK.Phase.mk z.1 z.2) i *
              poissonFlatnessProductMomentumPartial η i z ∂volume := by
                rw [Finset.sum_neg_distrib]
  have hsumGrad :
      (∑ i : Fin d, ∫ z in Q,
        G (GKEK.Phase.mk z.1 z.2) i *
          poissonFlatnessProductMomentumPartial η i z ∂volume) =
      ∫ z in Q, inner ℝ (G (GKEK.Phase.mk z.1 z.2))
        (gradient (fun p => η (z.1, p)) z.2) ∂volume := by
    symm
    rw [← integral_finsetSum Finset.univ (fun i hi => hGpart i)]
    congr 1
    funext z
    have hcoord (i : Fin d) :
        gradient (fun p => η (z.1, p)) z.2 i =
          poissonFlatnessProductMomentumPartial η i z := by
      calc
        gradient (fun p => η (z.1, p)) z.2 i =
            inner ℝ (gradient (fun p => η (z.1, p)) z.2)
              (EuclideanSpace.single i 1) := by
                rw [EuclideanSpace.inner_single_right]
                simp
        _ = fderiv ℝ (fun p => η (z.1, p)) z.2 (EuclideanSpace.single i 1) :=
              inner_gradient_left
        _ = poissonFlatnessProductMomentumPartial η i z := rfl
    simp only [PiLp.inner_apply, Real.inner_apply]
    simp_rw [hcoord]
  calc
    ∫ z in Q, T (GKEK.Phase.mk z.1 z.2) *
        Δ (fun p => η (z.1, p)) z.2 ∂volume
      = ∫ z in Q, T (GKEK.Phase.mk z.1 z.2) *
          (∑ i : Fin d, sec i z) ∂volume := by
            apply integral_congr_ae
            filter_upwards [] with z
            rw [hsumPoint z]
    _ = ∑ i : Fin d, ∫ z in Q,
          T (GKEK.Phase.mk z.1 z.2) * sec i z ∂volume := hsumIntegral
    _ = -∑ i : Fin d, ∫ z in Q,
          G (GKEK.Phase.mk z.1 z.2) i *
            poissonFlatnessProductMomentumPartial η i z ∂volume := hsumParts
    _ = -∫ z in Q, inner ℝ (G (GKEK.Phase.mk z.1 z.2))
          (gradient (fun p => η (z.1, p)) z.2) ∂volume := by rw [hsumGrad]

/-- **The stationary weak class step in the proof of Theorem (thm:poisson-flatness).** The
position-derivative pairing with a locally square-integrable solution is integrable on each compact
product contained in the phase domain. -/
theorem poisson_flatness_pairing_integrable {d : ℕ}
    {D : Set (GKEK.Phase d)} {T : GKEK.Phase d → ℝ}
    (hT : GKEK.LocallyMemLpOn volume D T)
    (Q : Set (GKEK.Pos d × GKEK.Pos d)) (hQopen : IsOpen Q)
    (hQcompact : IsCompact (closure Q))
    (hQD : Set.image
      (fun z : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk z.1 z.2) (closure Q) ⊆ D)
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (hη : ContDiff ℝ ∞ η) :
    IntegrableOn (fun z : GKEK.Pos d × GKEK.Pos d =>
      T (GKEK.Phase.mk z.1 z.2) *
        fderiv ℝ (fun q => η (q, z.2)) z.1 z.2) Q volume := by
  let dq : GKEK.Pos d × GKEK.Pos d → ℝ := fun z =>
    fderiv ℝ (fun q => η (q, z.2)) z.1 z.2
  have hTQ : MemLp (fun z : GKEK.Pos d × GKEK.Pos d =>
      T (GKEK.Phase.mk z.1 z.2)) 2 (volume.restrict Q) :=
    poisson_flatness_memLp_phase_mk hT Q hQcompact hQD
  have hdqCont : Continuous dq := by
    exact poissonFlatnessQDerivative_continuous η hη
  obtain ⟨C, hC⟩ := hQcompact.exists_bound_of_continuousOn hdqCont.continuousOn
  have hμQlt : volume Q < (⊤ : ℝ≥0∞) :=
    (measure_mono subset_closure).trans_lt hQcompact.measure_lt_top
  letI poissonFlatnessFiniteProductDomain : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr hμQlt.ne
  have hdqAE : ∀ᵐ z ∂(volume.restrict Q), ‖dq z‖ ≤ C := by
    filter_upwards [ae_restrict_mem hQopen.measurableSet] with z hz
    exact hC z (subset_closure hz)
  have hdqTop : MemLp dq (⊤ : ℝ≥0∞) (volume.restrict Q) :=
    MeasureTheory.memLp_top_of_bound hdqCont.measurable.aestronglyMeasurable C hdqAE
  have hproduct : MemLp (fun z : GKEK.Pos d × GKEK.Pos d =>
      T (GKEK.Phase.mk z.1 z.2) * dq z) 2 (volume.restrict Q) :=
    hTQ.mul hdqTop
  have hproductOne : MemLp (fun z : GKEK.Pos d × GKEK.Pos d =>
      T (GKEK.Phase.mk z.1 z.2) * dq z) 1 (volume.restrict Q) :=
    hproduct.mono_exponent (by norm_num)
  change Integrable (fun z : GKEK.Pos d × GKEK.Pos d =>
    T (GKEK.Phase.mk z.1 z.2) *
      fderiv ℝ (fun q => η (q, z.2)) z.1 z.2) (volume.restrict Q)
  exact memLp_one_iff_integrable.mp (by simpa [dq] using hproductOne)

private theorem poissonFlatness_transport_identity_product {d : ℕ}
    {D : Set (GKEK.Phase d)} {T : GKEK.Phase d → ℝ}
    {G : GKEK.Phase d → GKEK.Pos d}
    (U : GKEK.Pos d → ℝ) (hU : LocallyLipschitz U) (γ ε : ℝ) (hD : IsOpen D)
    (hWeak : GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε T (fun _ => 1))
    (Dq Dp : Set (GKEK.Pos d)) (hDq : IsOpen Dq) (hDp : IsOpen Dp)
    (hQcompact : IsCompact (closure (Dq ×ˢ Dp)))
    (hQD : Set.image (fun z : GKEK.Pos d × GKEK.Pos d =>
      GKEK.Phase.mk z.1 z.2) (closure (Dq ×ˢ Dp)) ⊆ D)
    (hG : GKEK.HasWeakMomentumGradientOn D T G)
    (η : GKEK.Pos d × GKEK.Pos d → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hηsupp : tsupport η ⊆ Dq ×ˢ Dp) :
    ∫ z in Dq ×ˢ Dp, T (GKEK.Phase.mk z.1 z.2) *
        fderiv ℝ (fun q => η (q, z.2)) z.1 z.2 ∂volume =
      ∫ z in Dq ×ˢ Dp, η z ∂volume +
        ∫ z in Dq ×ˢ Dp, T (GKEK.Phase.mk z.1 z.2) *
          inner ℝ (gradient U z.1 + γ • z.2)
            (gradient (fun p => η (z.1, p)) z.2) ∂volume +
        γ * (d : ℝ) * ∫ z in Dq ×ˢ Dp,
          T (GKEK.Phase.mk z.1 z.2) * η z ∂volume -
        γ * ε * ∫ z in Dq ×ˢ Dp,
          inner ℝ (G (GKEK.Phase.mk z.1 z.2))
            (gradient (fun p => η (z.1, p)) z.2) ∂volume := by
  let Q : Set (GKEK.Pos d × GKEK.Pos d) := Dq ×ˢ Dp
  let μQ : Measure (GKEK.Pos d × GKEK.Pos d) := volume.restrict Q
  let TQ : GKEK.Pos d × GKEK.Pos d → ℝ := fun z => T (GKEK.Phase.mk z.1 z.2)
  let dq : GKEK.Pos d × GKEK.Pos d → ℝ := fun z =>
    fderiv ℝ (fun q => η (q, z.2)) z.1 z.2
  let fp : GKEK.Pos d × GKEK.Pos d → ℝ := fun z =>
    inner ℝ (gradient U z.1 + γ • z.2) (gradient (fun p => η (z.1, p)) z.2)
  let lap : GKEK.Pos d × GKEK.Pos d → ℝ := fun z => Δ (fun p => η (z.1, p)) z.2
  let a : GKEK.Pos d × GKEK.Pos d → ℝ := fun z => TQ z * dq z
  let b : GKEK.Pos d × GKEK.Pos d → ℝ := fun z => TQ z * fp z
  let c : GKEK.Pos d × GKEK.Pos d → ℝ := fun z => γ * (d : ℝ) * (TQ z * η z)
  let l : GKEK.Pos d × GKEK.Pos d → ℝ := fun z => γ * ε * (TQ z * lap z)
  have hTlocal : GKEK.LocallyMemLpOn volume D T := hG.2.2.1
  have hQopen : IsOpen Q := by simpa [Q] using IsOpen.prod hDq hDp
  have hTQ : MemLp TQ 2 μQ := poisson_flatness_memLp_phase_mk hTlocal Q hQcompact hQD
  let n : GKEK.Pos d × GKEK.Pos d → ℝ := fun z =>
    Real.sqrt (η z ^ 2 + ‖gradient (fun p => η (z.1, p)) z.2‖ ^ 2)
  have hηParts := poissonFlatness_test_component_memLp Q hQopen hQcompact η hη
  have hηLp : MemLp η 2 μQ := by simpa [μQ] using hηParts.1
  have hGpLp : MemLp (fun z : GKEK.Pos d × GKEK.Pos d =>
      gradient (fun p => η (z.1, p)) z.2) 2 μQ := by
    simpa [μQ] using hηParts.2.1
  obtain ⟨M, hM, hforce⟩ :=
    poisson_flatness_force_bound_on_compact U hU γ Q hQcompact
  obtain ⟨hPairLp, _⟩ :=
    poissonFlatness_forcePair_memLp U hU γ Q hQopen hQcompact M hM hforce η hη
  have hTeta : IntegrableOn (fun z => TQ z * η z) Q volume := by
    have hmul : MemLp (fun z => TQ z * η z) 1 μQ :=
      MemLp.mul (hpqr := ENNReal.HolderConjugate.instTwoTwo) hTQ hηLp
    exact memLp_one_iff_integrable.mp hmul
  have hTlap : IntegrableOn (fun z => TQ z * lap z) Q volume := by
    let sec : Fin d → GKEK.Pos d × GKEK.Pos d → ℝ := fun i =>
      poissonFlatnessProductMomentumPartial
        (poissonFlatnessProductMomentumPartial η i) i
    have hsecCont (i : Fin d) : Continuous (sec i) := by
      exact (poissonFlatnessProductMomentumPartial_contDiff
        (poissonFlatnessProductMomentumPartial η i)
        (poissonFlatnessProductMomentumPartial_contDiff η hη i) i).continuous
    have hsum : ∀ z, lap z = ∑ i : Fin d, sec i z := by
      intro z
      exact poissonFlatness_laplace_slice_eq_sum η hη z
    have hlapCont : Continuous lap := by
      have heq : lap = fun z => ∑ i : Fin d, sec i z := by
        funext z
        exact hsum z
      rw [heq]
      fun_prop
    exact poissonFlatnessContinuousPairing_integrable hTlocal Q hQopen
      hQcompact hQD lap hlapCont
  have hTf : IntegrableOn (fun z => TQ z * fp z) Q volume := by
    have hmul : MemLp (fun z => TQ z * fp z) 1 μQ :=
      MemLp.mul (hpqr := ENNReal.HolderConjugate.instTwoTwo)
        (by simpa [TQ, μQ] using hTQ) (by simpa [fp, μQ] using hPairLp)
    exact memLp_one_iff_integrable.mp hmul
  have ha : IntegrableOn a Q volume := by
    exact poisson_flatness_pairing_integrable hTlocal Q hQopen hQcompact hQD η hη
  have hb : IntegrableOn b Q volume := by simpa [b, TQ, fp] using hTf
  have hc : IntegrableOn c Q volume := by
    exact hTeta.const_mul (γ * (d : ℝ))
  have hl : IntegrableOn l Q volume := by
    exact hTlap.const_mul (γ * ε)
  have hWeakEq := poissonFlatness_weak_equation_product U γ ε hD hWeak
    Dq Dp hQcompact hQD η hη hηc hηsupp
  have hsplit :
      ∫ z in Q, TQ z * (dq z - fp z - γ * (d : ℝ) * η z - γ * ε * lap z) ∂volume =
        (∫ z in Q, a z ∂volume) - (∫ z in Q, b z ∂volume) -
          (∫ z in Q, c z ∂volume) - (∫ z in Q, l z ∂volume) := by
    change ∫ z, TQ z *
        (dq z - fp z - γ * (d : ℝ) * η z - γ * ε * lap z) ∂μQ =
      (∫ z, a z ∂μQ) - (∫ z, b z ∂μQ) -
        (∫ z, c z ∂μQ) - (∫ z, l z ∂μQ)
    have hfun : (fun z => TQ z *
        (dq z - fp z - γ * (d : ℝ) * η z - γ * ε * lap z)) =
        fun z => ((a z - b z) - c z) - l z := by
      funext z
      dsimp [a, b, c, l]
      ring
    have hsub1 : ∫ z, a z - b z ∂μQ =
        (∫ z, a z ∂μQ) - (∫ z, b z ∂μQ) := integral_sub ha hb
    have hsub2 : ∫ z, (a z - b z) - c z ∂μQ =
        (∫ z, a z - b z ∂μQ) - (∫ z, c z ∂μQ) :=
      integral_sub (ha.sub hb) hc
    have hsub3 : ∫ z, ((a z - b z) - c z) - l z ∂μQ =
        (∫ z, (a z - b z) - c z ∂μQ) - (∫ z, l z ∂μQ) :=
      integral_sub ((ha.sub hb).sub hc) hl
    calc
      _ = ∫ z, ((a z - b z) - c z) - l z ∂μQ := by rw [hfun]
      _ = _ := by rw [hsub3, hsub2, hsub1]
  rw [hsplit] at hWeakEq
  have hLapIBP := poissonFlatness_laplace_ibp_product Dq Dp hDq hDp hD
    hQcompact hQD hG η hη hηc hηsupp
  have hCeq : ∫ z in Q, c z ∂volume =
      γ * (d : ℝ) * ∫ z in Q, TQ z * η z ∂volume := by
    simp [c, integral_const_mul]
  have hLeq : ∫ z in Q, l z ∂volume =
      -γ * ε * ∫ z in Q, inner ℝ (G (GKEK.Phase.mk z.1 z.2))
        (gradient (fun p => η (z.1, p)) z.2) ∂volume := by
    have hLapEq : ∫ z in Q, TQ z * lap z ∂volume =
        -∫ z in Q, inner ℝ (G (GKEK.Phase.mk z.1 z.2))
          (gradient (fun p => η (z.1, p)) z.2) ∂volume := by
      simpa [TQ, lap] using hLapIBP
    calc
      ∫ z in Q, l z ∂volume =
          γ * ε * ∫ z in Q, TQ z * lap z ∂volume := by
            simp [l, integral_const_mul]
      _ = γ * ε * (-∫ z in Q, inner ℝ (G (GKEK.Phase.mk z.1 z.2))
            (gradient (fun p => η (z.1, p)) z.2) ∂volume) := by rw [hLapEq]
      _ = -γ * ε * ∫ z in Q, inner ℝ (G (GKEK.Phase.mk z.1 z.2))
            (gradient (fun p => η (z.1, p)) z.2) ∂volume := by ring
  have hidentity : ∫ z in Q, a z ∂volume =
      ∫ z in Q, η z ∂volume + ∫ z in Q, b z ∂volume +
        γ * (d : ℝ) * ∫ z in Q, TQ z * η z ∂volume -
        γ * ε * ∫ z in Q, inner ℝ (G (GKEK.Phase.mk z.1 z.2))
          (gradient (fun p => η (z.1, p)) z.2) ∂volume := by
    linarith [hWeakEq, hCeq, hLeq]
  simpa [a, b, TQ, dq, fp, Q] using hidentity

private theorem poissonFlatness_transport_bound_product {d : ℕ}
    {D : Set (GKEK.Phase d)} {T : GKEK.Phase d → ℝ}
    {G : GKEK.Phase d → GKEK.Pos d}
    (U : GKEK.Pos d → ℝ) (hU : LocallyLipschitz U) (γ ε : ℝ)
    (hD : IsOpen D)
    (hWeak : GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε T (fun _ => 1))
    (Dq Dp : Set (GKEK.Pos d)) (hDq : IsOpen Dq) (hDp : IsOpen Dp)
    (hQcompact : IsCompact (closure (Dq ×ˢ Dp)))
    (hQD : Set.image (fun z : GKEK.Pos d × GKEK.Pos d =>
      GKEK.Phase.mk z.1 z.2) (closure (Dq ×ˢ Dp)) ⊆ D)
    (hG : GKEK.HasWeakMomentumGradientOn D T G) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ η : GKEK.Pos d × GKEK.Pos d → ℝ,
        ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Dq ×ˢ Dp →
        IntegrableOn (fun z : GKEK.Pos d × GKEK.Pos d =>
          T (GKEK.Phase.mk z.1 z.2) *
            fderiv ℝ (fun q => η (q, z.2)) z.1 z.2) (Dq ×ˢ Dp) volume ∧
        |∫ z in Dq ×ˢ Dp,
          T (GKEK.Phase.mk z.1 z.2) *
            fderiv ℝ (fun q => η (q, z.2)) z.1 z.2 ∂volume|
          ≤ C * (eLpNorm (fun z : GKEK.Pos d × GKEK.Pos d =>
            Real.sqrt (η z ^ 2 +
              ‖gradient (fun p => η (z.1, p)) z.2‖ ^ 2))
            (2 : ℝ≥0∞) (volume.restrict (Dq ×ˢ Dp))).toReal := by
  let Q : Set (GKEK.Pos d × GKEK.Pos d) := Dq ×ˢ Dp
  let μQ : Measure (GKEK.Pos d × GKEK.Pos d) := volume.restrict Q
  let TQ : GKEK.Pos d × GKEK.Pos d → ℝ := fun z =>
    T (GKEK.Phase.mk z.1 z.2)
  have hQopen : IsOpen Q := by simpa [Q] using IsOpen.prod hDq hDp
  have hμQlt : volume Q < (⊤ : ℝ≥0∞) :=
    (measure_mono subset_closure).trans_lt hQcompact.measure_lt_top
  letI poissonFlatnessTransportBoundFiniteDomain : IsFiniteMeasure μQ :=
    isFiniteMeasure_restrict.mpr hμQlt.ne
  have hTlocal : GKEK.LocallyMemLpOn volume D T := hG.2.2.1
  have hTQ : MemLp TQ 2 μQ := by
    exact poisson_flatness_memLp_phase_mk hTlocal Q hQcompact hQD
  have hGlocal : GKEK.LocallyMemLpOn volume D G := hG.2.2.2.1
  have hGQ : MemLp (fun z : GKEK.Pos d × GKEK.Pos d =>
      G (GKEK.Phase.mk z.1 z.2)) 2 μQ := by
    simpa [μQ] using poissonFlatnessMemLpPhaseMkVector (f := G)
      hGlocal Q hQcompact hQD
  obtain ⟨M, hM, hforce⟩ :=
    poisson_flatness_force_bound_on_compact U hU γ Q hQcompact
  let Mreal : ℝ := (‖M‖ₑ).toReal
  let S : ℝ := (eLpNorm (fun _ : GKEK.Pos d × GKEK.Pos d => (1 : ℝ))
    2 μQ).toReal
  let A : ℝ := (eLpNorm TQ 2 μQ).toReal
  let B : ℝ := (eLpNorm (fun z : GKEK.Pos d × GKEK.Pos d =>
    G (GKEK.Phase.mk z.1 z.2)) 2 μQ).toReal
  let C : ℝ := S + A * Mreal + |γ * (d : ℝ)| * A + |γ * ε| * B
  have hC : 0 ≤ C := by
    dsimp [C, S, A, Mreal, B]
    positivity
  refine ⟨C, hC, ?_⟩
  intro η hη hηc hηsupp
  let n : GKEK.Pos d × GKEK.Pos d → ℝ := fun z =>
    Real.sqrt (η z ^ 2 + ‖gradient (fun p => η (z.1, p)) z.2‖ ^ 2)
  have hparts := poissonFlatness_test_component_memLp Q hQopen hQcompact η hη
  have hηLp : MemLp η 2 μQ := by simpa [μQ] using hparts.1
  have hGpLp : MemLp (fun z : GKEK.Pos d × GKEK.Pos d =>
      gradient (fun p => η (z.1, p)) z.2) 2 μQ := by
    simpa [μQ] using hparts.2.1
  have hn : MemLp n 2 μQ := by
    simpa [n, μQ] using poisson_flatness_test_norm_memLp Q hQopen hQcompact η hη
  have hnTop : eLpNorm n 2 μQ < (∞ : ℝ≥0∞) := hn.eLpNorm_lt_top
  have hηNorm : eLpNorm η 2 μQ ≤ eLpNorm n 2 μQ := by
    simpa [n, μQ] using hparts.2.2.1
  have hgradNorm : eLpNorm
      (fun z : GKEK.Pos d × GKEK.Pos d =>
        gradient (fun p => η (z.1, p)) z.2) 2 μQ ≤ eLpNorm n 2 μQ := by
    simpa [n, μQ] using hparts.2.2.2
  have hSource := poissonFlatness_sourcePair_bound Q hQopen hQcompact η hη
  have hforcePair := poissonFlatness_forcePair_memLp U hU γ Q hQopen
    hQcompact M hM hforce η hη
  have hPairLp := hforcePair.1
  have hPairNorm := hforcePair.2
  let fp : GKEK.Pos d × GKEK.Pos d → ℝ := fun z =>
    inner ℝ (gradient U z.1 + γ • z.2)
      (gradient (fun p => η (z.1, p)) z.2)
  have hPairNormReal : (eLpNorm fp 2 μQ).toReal ≤ Mreal * (eLpNorm n 2 μQ).toReal := by
    calc
      (eLpNorm fp 2 μQ).toReal ≤
          (‖M‖ₑ * eLpNorm n 2 μQ).toReal :=
        ENNReal.toReal_mono (by finiteness) (by simpa [fp, n] using hPairNorm)
      _ = Mreal * (eLpNorm n 2 μQ).toReal := by
        simp [Mreal, ENNReal.toReal_mul]
  have hEtaRealNorm : (eLpNorm η 2 μQ).toReal ≤ (eLpNorm n 2 μQ).toReal :=
    ENNReal.toReal_mono (ne_of_lt hnTop) hηNorm
  have hGradRealNorm : (eLpNorm
      (fun z : GKEK.Pos d × GKEK.Pos d =>
        gradient (fun p => η (z.1, p)) z.2) 2 μQ).toReal ≤
        (eLpNorm n 2 μQ).toReal :=
    ENNReal.toReal_mono (ne_of_lt hnTop) hgradNorm
  have hMainInt : IntegrableOn (fun z : GKEK.Pos d × GKEK.Pos d =>
      T (GKEK.Phase.mk z.1 z.2) *
        fderiv ℝ (fun q => η (q, z.2)) z.1 z.2) Q volume :=
    poisson_flatness_pairing_integrable hTlocal Q hQopen hQcompact hQD η hη
  have hTetaProd : MemLp (fun z : GKEK.Pos d × GKEK.Pos d => TQ z * η z)
      1 μQ := MemLp.mul (hpqr := ENNReal.HolderConjugate.instTwoTwo) hTQ hηLp
  have hTetaLp := hTetaProd
  have hTFpProd : MemLp (fun z : GKEK.Pos d × GKEK.Pos d => TQ z * fp z)
      1 μQ := MemLp.mul (hpqr := ENNReal.HolderConjugate.instTwoTwo)
        (by simpa [TQ, μQ] using hTQ) (by simpa [fp, μQ] using hPairLp)
  have hTFpLp := hTFpProd
  have hTetaInt : IntegrableOn (fun z : GKEK.Pos d × GKEK.Pos d => TQ z * η z)
      Q volume := memLp_one_iff_integrable.mp hTetaLp
  have hTFpInt : IntegrableOn (fun z : GKEK.Pos d × GKEK.Pos d => TQ z * fp z)
      Q volume := memLp_one_iff_integrable.mp hTFpLp
  have hIdentity := poissonFlatness_transport_identity_product U hU γ ε hD hWeak
    Dq Dp hDq hDp hQcompact hQD hG η hη hηc hηsupp
  have hTetaBound : |∫ z in Q, TQ z * η z ∂volume| ≤
      A * (eLpNorm n 2 μQ).toReal := by
    have hcs := poissonFlatness_abs_integral_mul_le_eLpNorm hTQ hηLp
    calc
      |∫ z in Q, TQ z * η z ∂volume| ≤
          A * (eLpNorm η 2 μQ).toReal := by
            simpa [TQ, A, μQ] using hcs
      _ ≤ A * (eLpNorm n 2 μQ).toReal :=
        mul_le_mul_of_nonneg_left hEtaRealNorm (ENNReal.toReal_nonneg)
  have hFpBound : |∫ z in Q, TQ z * fp z ∂volume| ≤
      A * Mreal * (eLpNorm n 2 μQ).toReal := by
    have hcs := poissonFlatness_abs_integral_mul_le_eLpNorm hTQ hPairLp
    calc
      |∫ z in Q, TQ z * fp z ∂volume| ≤
          A * (eLpNorm fp 2 μQ).toReal := by
            simpa [TQ, fp, A, μQ] using hcs
      _ ≤ A * (Mreal * (eLpNorm n 2 μQ).toReal) :=
        mul_le_mul_of_nonneg_left hPairNormReal (ENNReal.toReal_nonneg)
      _ = A * Mreal * (eLpNorm n 2 μQ).toReal := by ring
  have hGgradBound : |∫ z in Q,
      inner ℝ (G (GKEK.Phase.mk z.1 z.2))
        (gradient (fun p => η (z.1, p)) z.2) ∂volume| ≤
      B * (eLpNorm n 2 μQ).toReal := by
    have hcs := poissonFlatness_abs_integral_inner_le_eLpNorm hGQ hGpLp
    calc
      |∫ z in Q, inner ℝ (G (GKEK.Phase.mk z.1 z.2))
          (gradient (fun p => η (z.1, p)) z.2) ∂volume| ≤
          B * (eLpNorm (fun z : GKEK.Pos d × GKEK.Pos d =>
            gradient (fun p => η (z.1, p)) z.2) 2 μQ).toReal := by
              simpa [B, μQ] using hcs
      _ ≤ B * (eLpNorm n 2 μQ).toReal :=
        mul_le_mul_of_nonneg_left hGradRealNorm (ENNReal.toReal_nonneg)
  have hTriangle : |(∫ z in Q, η z ∂volume) +
      (∫ z in Q, TQ z * fp z ∂volume) +
      γ * (d : ℝ) * (∫ z in Q, TQ z * η z ∂volume) -
      γ * ε * (∫ z in Q, inner ℝ (G (GKEK.Phase.mk z.1 z.2))
        (gradient (fun p => η (z.1, p)) z.2) ∂volume)| ≤
      |∫ z in Q, η z ∂volume| +
        |∫ z in Q, TQ z * fp z ∂volume| +
        |γ * (d : ℝ)| * |∫ z in Q, TQ z * η z ∂volume| +
        |γ * ε| * |∫ z in Q, inner ℝ (G (GKEK.Phase.mk z.1 z.2))
          (gradient (fun p => η (z.1, p)) z.2) ∂volume| := by
    calc
      _ = |((∫ z in Q, η z ∂volume) +
          (∫ z in Q, TQ z * fp z ∂volume)) +
          ((γ * (d : ℝ) * (∫ z in Q, TQ z * η z ∂volume)) +
            -(γ * ε * (∫ z in Q, inner ℝ (G (GKEK.Phase.mk z.1 z.2))
              (gradient (fun p => η (z.1, p)) z.2) ∂volume)))| := by
            congr 1
            ring
      _ ≤ |(∫ z in Q, η z ∂volume) +
            (∫ z in Q, TQ z * fp z ∂volume)| +
          |(γ * (d : ℝ) * (∫ z in Q, TQ z * η z ∂volume)) +
            -(γ * ε * (∫ z in Q, inner ℝ (G (GKEK.Phase.mk z.1 z.2))
              (gradient (fun p => η (z.1, p)) z.2) ∂volume))| := abs_add_le _ _
      _ ≤ (|(∫ z in Q, η z ∂volume)| +
            |∫ z in Q, TQ z * fp z ∂volume|) +
          (|γ * (d : ℝ) * (∫ z in Q, TQ z * η z ∂volume)| +
            |-(γ * ε * (∫ z in Q, inner ℝ (G (GKEK.Phase.mk z.1 z.2))
              (gradient (fun p => η (z.1, p)) z.2) ∂volume))|) := by
            exact add_le_add (abs_add_le _ _) (abs_add_le _ _)
      _ = _ := by
        rw [show |γ * (d : ℝ) * (∫ z in Q, TQ z * η z ∂volume)| =
          |γ * (d : ℝ)| * |∫ z in Q, TQ z * η z ∂volume| by rw [abs_mul],
          show |-(γ * ε * (∫ z in Q, inner ℝ (G (GKEK.Phase.mk z.1 z.2))
            (gradient (fun p => η (z.1, p)) z.2) ∂volume))| =
          |γ * ε| * |∫ z in Q, inner ℝ (G (GKEK.Phase.mk z.1 z.2))
            (gradient (fun p => η (z.1, p)) z.2) ∂volume| by simp [abs_mul]]
        ring
  have hdrag := mul_le_mul_of_nonneg_left hTetaBound
    (abs_nonneg (γ * (d : ℝ)))
  have hdiff := mul_le_mul_of_nonneg_left hGgradBound (abs_nonneg (γ * ε))
  have hSumBounds :
      (|∫ z in Q, η z ∂volume| +
        |∫ z in Q, TQ z * fp z ∂volume|) +
      (|γ * (d : ℝ)| * |∫ z in Q, TQ z * η z ∂volume| +
        |γ * ε| * |∫ z in Q, inner ℝ (G (GKEK.Phase.mk z.1 z.2))
          (gradient (fun p => η (z.1, p)) z.2) ∂volume|) ≤
      (S * (eLpNorm n 2 μQ).toReal +
        A * Mreal * (eLpNorm n 2 μQ).toReal) +
      (|γ * (d : ℝ)| * (A * (eLpNorm n 2 μQ).toReal) +
        |γ * ε| * (B * (eLpNorm n 2 μQ).toReal)) := by
    exact add_le_add
      (add_le_add (by simpa [S, n, μQ] using hSource.2) hFpBound)
      (add_le_add hdrag hdiff)
  have hBound :
      |∫ z in Q, TQ z * (fderiv ℝ (fun q => η (q, z.2)) z.1 z.2) ∂volume| ≤
        C * (eLpNorm n 2 μQ).toReal := by
    rw [hIdentity]
    calc
      _ ≤ |∫ z in Q, η z ∂volume| +
          |∫ z in Q, TQ z * fp z ∂volume| +
          |γ * (d : ℝ)| * |∫ z in Q, TQ z * η z ∂volume| +
          |γ * ε| * |∫ z in Q, inner ℝ (G (GKEK.Phase.mk z.1 z.2))
            (gradient (fun p => η (z.1, p)) z.2) ∂volume| := hTriangle
      _ ≤ S * (eLpNorm n 2 μQ).toReal +
          A * Mreal * (eLpNorm n 2 μQ).toReal +
          |γ * (d : ℝ)| * (A * (eLpNorm n 2 μQ).toReal) +
          |γ * ε| * (B * (eLpNorm n 2 μQ).toReal) := by
            calc
              _ = (|∫ z in Q, η z ∂volume| +
                    |∫ z in Q, TQ z * fp z ∂volume|) +
                    (|γ * (d : ℝ)| * |∫ z in Q, TQ z * η z ∂volume| +
                      |γ * ε| * |∫ z in Q, inner ℝ (G (GKEK.Phase.mk z.1 z.2))
                        (gradient (fun p => η (z.1, p)) z.2) ∂volume|) := by ring
              _ ≤ (S * (eLpNorm n 2 μQ).toReal +
                    A * Mreal * (eLpNorm n 2 μQ).toReal) +
                    (|γ * (d : ℝ)| * (A * (eLpNorm n 2 μQ).toReal) +
                      |γ * ε| * (B * (eLpNorm n 2 μQ).toReal)) := hSumBounds
              _ = _ := by ring
      _ = C * (eLpNorm n 2 μQ).toReal := by
            dsimp [C]
            ring
  constructor
  · exact hMainInt
  · simpa [TQ, n, μQ] using hBound

private theorem poissonFlatness_stationary_weak_class_spatial {d : ℕ}
    (_hd : 0 < d) (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (γ ε : ℝ) (_hγ : 0 < γ) (_hε : 0 < ε)
    (D : Set (GKEK.Phase d)) (hD_open : IsOpen D)
    (T : GKEK.Phase d → ℝ)
    (hT : GKEK.IsLocalPoissonSolution D U γ ε T) :
    ∃ G₀ : GKEK.Phase d → GKEK.Pos d,
      GKEK.HasWeakMomentumGradientOn D T G₀ ∧
      (∀ Dq Dp : Set (GKEK.Pos d), IsOpen Dq → IsOpen Dp →
        IsCompact (closure (Dq ×ˢ Dp)) →
        Set.image (fun z : GKEK.Pos d × GKEK.Pos d =>
          GKEK.Phase.mk z.1 z.2) (closure (Dq ×ˢ Dp)) ⊆ D →
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ η : GKEK.Pos d × GKEK.Pos d → ℝ,
            ContDiff ℝ ∞ η → HasCompactSupport η →
            tsupport η ⊆ Dq ×ˢ Dp →
            IntegrableOn
              (fun z : GKEK.Pos d × GKEK.Pos d =>
                T (GKEK.Phase.mk z.1 z.2) *
                  fderiv ℝ (fun q => η (q, z.2)) z.1 z.2)
              (Dq ×ˢ Dp) volume ∧
            |∫ z in Dq ×ˢ Dp,
              T (GKEK.Phase.mk z.1 z.2) *
                fderiv ℝ (fun q => η (q, z.2)) z.1 z.2 ∂volume|
              ≤ C * (eLpNorm
                (fun z : GKEK.Pos d × GKEK.Pos d =>
                  Real.sqrt (η z ^ 2 +
                    ‖gradient (fun p => η (z.1, p)) z.2‖ ^ 2))
                (2 : ℝ≥0∞) (volume.restrict (Dq ×ˢ Dp))).toReal) := by
  obtain ⟨G₀, hG₀⟩ := hT.1
  refine ⟨G₀, hG₀, ?_⟩
  intro Dq Dp hDq hDp hQcompact hQD
  exact poissonFlatness_transport_bound_product U hU_lip γ ε hD_open hT.2
    Dq Dp hDq hDp hQcompact hQD hG₀

/-- **The stationary weak class step in the proof of Theorem (thm:poisson-flatness).** The
stationary Poisson weak class supplies one fixed momentum-gradient witness, the uniform
position-transport estimate, and after position reflection the stationary kinetic weak equation. -/
theorem poisson_flatness_stationary_weak_class {d : ℕ}
    (hd : 0 < d) (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (D : Set (GKEK.Phase d)) (hD_open : IsOpen D)
    (T : GKEK.Phase d → ℝ)
    (hT : GKEK.IsLocalPoissonSolution D U γ ε T) :
    ∃ G₀ : GKEK.Phase d → GKEK.Pos d,
      GKEK.HasWeakMomentumGradientOn D T G₀ ∧
      (∀ Dq Dp : Set (GKEK.Pos d), IsOpen Dq → IsOpen Dp →
        IsCompact (closure (Dq ×ˢ Dp)) →
        Set.image (fun z : GKEK.Pos d × GKEK.Pos d =>
          GKEK.Phase.mk z.1 z.2) (closure (Dq ×ˢ Dp)) ⊆ D →
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ η : GKEK.Pos d × GKEK.Pos d → ℝ,
            ContDiff ℝ ∞ η → HasCompactSupport η →
            tsupport η ⊆ Dq ×ˢ Dp →
            IntegrableOn
              (fun z : GKEK.Pos d × GKEK.Pos d =>
                T (GKEK.Phase.mk z.1 z.2) *
                  fderiv ℝ (fun q => η (q, z.2)) z.1 z.2)
              (Dq ×ˢ Dp) volume ∧
            |∫ z in Dq ×ˢ Dp,
              T (GKEK.Phase.mk z.1 z.2) *
                fderiv ℝ (fun q => η (q, z.2)) z.1 z.2 ∂volume|
              ≤ C * (eLpNorm
                (fun z : GKEK.Pos d × GKEK.Pos d =>
                  Real.sqrt (η z ^ 2 +
                    ‖gradient (fun p => η (z.1, p)) z.2‖ ^ 2))
                (2 : ℝ≥0∞) (volume.restrict (Dq ×ˢ Dp))).toReal) ∧
      (let R : GKEK.Phase d → GKEK.Phase d :=
          fun x => GKEK.Phase.mk (-x.q) x.p
       let Dref : Set (GKEK.Phase d) := R ⁻¹' D
       let Dt : Set (ℝ × GKEK.Phase d) := (Set.univ : Set ℝ) ×ˢ Dref
       let u : ℝ × GKEK.Phase d → ℝ := fun z => T (R z.2)
       let G : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => G₀ (R z.2)
       let B : ℝ × GKEK.Phase d → GKEK.Pos d :=
         fun z => -(gradient U (R z.2).q + γ • z.2.p)
       IsOpen Dref ∧
         GKEK.KineticLocalWeakEquation Dt γ ε B (fun _ => 1) u G) := by
  obtain ⟨G₀, hG₀, hSpatial⟩ :=
    poissonFlatness_stationary_weak_class_spatial hd U hU_lip γ ε hγ hε
      D hD_open T hT
  refine ⟨G₀, hG₀, hSpatial, ?_⟩
  let R : GKEK.Phase d → GKEK.Phase d :=
    fun x => GKEK.Phase.mk (-x.q) x.p
  change IsOpen (R ⁻¹' D) ∧
    GKEK.KineticLocalWeakEquation
      ((Set.univ : Set ℝ) ×ˢ (R ⁻¹' D)) γ ε
      (fun z => -(gradient U (R z.2).q + γ • z.2.p))
      (fun _ => 1) (fun z => T (R z.2)) (fun z => G₀ (R z.2))
  constructor
  · exact poisson_flatness_position_reflection_preimage_open hD_open
  · exact poisson_flatness_forward_stationary_lift_preimage
      (I := Set.univ) isOpen_univ U hU_lip.locallyLipschitzOn γ ε hγ hε
      hG₀ hT.2

end GKEK.Internal.Wells

end
