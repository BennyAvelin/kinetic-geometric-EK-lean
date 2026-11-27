/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrEqK1
public import GeometricKineticEK.Helper.Regularity.KrLemFundAdjoint
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Group.Measure

/-! # Moving momentum divergence onto the retarded kernel -/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace GKEK.Internal.Regularity

private instance moveDivergenceSpaceTimeIsAddHaarMeasure {d : ℕ} :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × GKEK.Phase d)) := by
  rw [Measure.volume_eq_prod]
  exact Measure.prod.instIsAddHaarMeasure _ _

private def moveDivergencePhaseShear {d : ℕ} (τ : ℝ) :
    GKEK.Phase d → GKEK.Phase d :=
  fun y => WithLp.toLp 2 (y.ofLp.1 + τ • y.ofLp.2, y.ofLp.2)

private def moveDivergencePhaseMap {d : ℕ} (τ : ℝ) (a : GKEK.Phase d) :
    GKEK.Phase d → GKEK.Phase d :=
  fun y => a + moveDivergencePhaseShear τ (-y)

private theorem moveDivergencePairShearMeasurePreserving {d : ℕ} (τ : ℝ) :
    MeasurePreserving (fun y : GKEK.Pos d × GKEK.Pos d => (y.1 + τ • y.2, y.2))
      ((volume : Measure (GKEK.Pos d)).prod volume) (volume.prod volume) := by
  let μ : Measure (GKEK.Pos d) := volume
  let hswap : MeasurePreserving (Prod.swap : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d × GKEK.Pos d)
      (μ.prod μ) (μ.prod μ) := Measure.measurePreserving_swap
  let hskew : MeasurePreserving
      (fun y : GKEK.Pos d × GKEK.Pos d => (y.1, τ • y.1 + y.2))
      (μ.prod μ) (μ.prod μ) := by
    refine MeasurePreserving.skew_product (μa := μ) (μb := μ) (μc := μ) (μd := μ)
      (g := fun p q => τ • p + q) (MeasurePreserving.id (μ := μ)) ?_ ?_
    · fun_prop
    · filter_upwards [] with p
      exact (measurePreserving_add_left μ (τ • p)).map_eq
  simpa [Function.comp_def, Prod.swap, add_comm] using hswap.comp (hskew.comp hswap)

private theorem moveDivergencePhaseNegMeasurePreserving {d : ℕ} :
    MeasurePreserving (fun y : GKEK.Phase d => -y)
      (volume : Measure (GKEK.Phase d)) volume := by
  let hneg : MeasurePreserving (fun x : GKEK.Pos d => -x)
      (volume : Measure (GKEK.Pos d)) volume :=
    Measure.measurePreserving_neg volume
  let hprod : MeasurePreserving (Prod.map (fun x : GKEK.Pos d => -x)
      (fun x : GKEK.Pos d => -x))
      ((volume : Measure (GKEK.Pos d)).prod volume) (volume.prod volume) := hneg.prod hneg
  have hof : MeasurePreserving (WithLp.ofLp : GKEK.Phase d → GKEK.Pos d × GKEK.Pos d)
      volume ((volume : Measure (GKEK.Pos d)).prod volume) :=
    WithLp.volume_preserving_ofLp (GKEK.Pos d) (GKEK.Pos d)
  have hto : MeasurePreserving (WithLp.toLp 2 : GKEK.Pos d × GKEK.Pos d → GKEK.Phase d)
      ((volume : Measure (GKEK.Pos d)).prod volume) volume :=
    WithLp.volume_preserving_toLp (GKEK.Pos d) (GKEK.Pos d)
  convert hto.comp (hprod.comp hof) using 1
  funext y
  apply WithLp.ofLp_injective
  change -(y.ofLp.1, y.ofLp.2) = Prod.map (fun x : GKEK.Pos d => -x)
    (fun x : GKEK.Pos d => -x) (y.ofLp.1, y.ofLp.2)
  rfl

private theorem moveDivergencePhaseShearMeasurePreserving {d : ℕ} (τ : ℝ) :
    MeasurePreserving (moveDivergencePhaseShear τ)
      (volume : Measure (GKEK.Phase d)) volume := by
  let hp : MeasurePreserving
      (fun y : GKEK.Pos d × GKEK.Pos d => (y.1 + τ • y.2, y.2))
      ((volume : Measure (GKEK.Pos d)).prod volume) (volume.prod volume) :=
    moveDivergencePairShearMeasurePreserving τ
  have hof : MeasurePreserving (WithLp.ofLp : GKEK.Phase d → GKEK.Pos d × GKEK.Pos d)
      volume ((volume : Measure (GKEK.Pos d)).prod volume) :=
    WithLp.volume_preserving_ofLp (GKEK.Pos d) (GKEK.Pos d)
  have hto : MeasurePreserving (WithLp.toLp 2 : GKEK.Pos d × GKEK.Pos d → GKEK.Phase d)
      ((volume : Measure (GKEK.Pos d)).prod volume) volume :=
    WithLp.volume_preserving_toLp (GKEK.Pos d) (GKEK.Pos d)
  convert hto.comp (hp.comp hof) using 1
  ext y
  simp [moveDivergencePhaseShear]

/-- The move divergence step in the proof of the whole-space retarded representation: the fixed-time
phase change of variables in the retarded kernel preserves Lebesgue measure. -/
theorem moveDivergencePhaseChangeOfVariables {d : ℕ} (τ : ℝ) (x v : GKEK.Pos d) :
    MeasurePreserving
      (fun y : GKEK.Phase d =>
        GKEK.Phase.mk (x - y.q - τ • y.p) (v - y.p))
      (volume : Measure (GKEK.Phase d)) volume := by
  let a : GKEK.Phase d := GKEK.Phase.mk x v
  have hmove : MeasurePreserving (moveDivergencePhaseMap τ a)
      (volume : Measure (GKEK.Phase d)) volume :=
    (measurePreserving_add_left volume a).comp
      ((moveDivergencePhaseShearMeasurePreserving τ).comp
        (moveDivergencePhaseNegMeasurePreserving (d := d)))
  convert hmove using 1
  funext y
  apply WithLp.ofLp_injective
  simp [moveDivergencePhaseMap, moveDivergencePhaseShear, a,
    GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  constructor <;> abel

private theorem moveDivergenceFDerivAffineCompApply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : F → ℝ) (L : E →L[ℝ] F) (a : F) (x v : E)
    (hg : DifferentiableAt ℝ g (L x + a)) :
    fderiv ℝ (fun u => g (L u + a)) x v = fderiv ℝ g (L x + a) (L v) := by
  have hA : HasFDerivAt (fun u : E => L u + a) L x :=
    (L.hasFDerivAt (x := x)).add_const a
  rw [show (fun u : E => g (L u + a)) = g ∘ (fun u => L u + a) by rfl,
    fderiv_comp x hg hA.differentiableAt, hA.fderiv]
  rfl

private theorem moveDivergencePSliceFDerivEq {d : ℕ}
    (F : ℝ × GKEK.Phase d → ℝ) (w : ℝ × GKEK.Phase d)
    (v : GKEK.Pos d) (hF : DifferentiableAt ℝ F w) :
    fderiv ℝ (fun p : GKEK.Pos d => F (w.1, GKEK.Phase.mk w.2.q p)) w.2.p v =
      fderiv ℝ F w (0, GKEK.Phase.mk 0 v) := by
  let E := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  let A : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
    E.symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.prod (0 : GKEK.Pos d →L[ℝ] GKEK.Pos d)
        (ContinuousLinearMap.id ℝ (GKEK.Pos d)))
  let L : GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) :=
    ContinuousLinearMap.prod (0 : GKEK.Pos d →L[ℝ] ℝ) A
  let a : ℝ × GKEK.Phase d := (w.1, GKEK.Phase.mk w.2.q 0)
  have hmap (p : GKEK.Pos d) : L p + a = (w.1, GKEK.Phase.mk w.2.q p) := by
    apply Prod.ext
    · simp [L, a]
    · apply WithLp.ofLp_injective
      change (0, p) + (w.2.q, 0) = (w.2.q, p)
      apply Prod.ext
      · ext j
        change (0 + w.2.q).ofLp j = w.2.q.ofLp j
        simp
      · ext j
        change (p + 0).ofLp j = p.ofLp j
        simp
  have hpoint : L w.2.p + a = w := by
    calc
      L w.2.p + a = (w.1, GKEK.Phase.mk w.2.q w.2.p) := hmap w.2.p
      _ = w := by
        apply Prod.ext
        · rfl
        · apply WithLp.ofLp_injective
          rfl
  have hA : DifferentiableAt ℝ F (L w.2.p + a) := by simpa [hpoint] using hF
  have hcomp := moveDivergenceFDerivAffineCompApply F L a w.2.p v hA
  have hfun : (fun p : GKEK.Pos d => F (w.1, GKEK.Phase.mk w.2.q p)) =
      fun p => F (L p + a) := by
    funext p
    rw [hmap]
  rw [hfun, hcomp, hpoint]
  rfl

private theorem moveDivergenceGradientCoordinateEqFDeriv {d : ℕ}
    (F : ℝ × GKEK.Phase d → ℝ) (w : ℝ × GKEK.Phase d)
    (i : Fin d) (hF : DifferentiableAt ℝ F w) :
    GKEK.gradP F w i = fderiv ℝ F w
      (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
  calc
    GKEK.gradP F w i = fderiv ℝ
        (fun p : GKEK.Pos d => F (w.1, GKEK.Phase.mk w.2.q p)) w.2.p
        (EuclideanSpace.single i 1) := by
      rw [GKEK.gradP]
      calc
        gradient (fun p : GKEK.Pos d => F (w.1, GKEK.Phase.mk w.2.q p)) w.2.p i =
            inner ℝ
              (gradient (fun p : GKEK.Pos d => F (w.1, GKEK.Phase.mk w.2.q p)) w.2.p)
              (EuclideanSpace.single i 1) := by
          rw [EuclideanSpace.inner_single_right]
          simp
        _ = fderiv ℝ (fun p : GKEK.Pos d => F (w.1, GKEK.Phase.mk w.2.q p))
            w.2.p (EuclideanSpace.single i 1) := inner_gradient_left
    _ = fderiv ℝ F w (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) :=
      moveDivergencePSliceFDerivEq F w _ hF

private theorem moveDivergenceKolmogorovSource {d : ℕ}
    (z y : ℝ × GKEK.Phase d) :
    GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z =
      (z.1 - y.1,
        GKEK.Phase.mk (z.2.q - y.2.q - (z.1 - y.1) • y.2.p)
          (z.2.p - y.2.p)) := by
  apply Prod.ext
  · simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
    ring
  · apply WithLp.ofLp_injective
    simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv, GKEK.Phase.q,
      GKEK.Phase.p, GKEK.Phase.mk]
    constructor <;> module

private def moveDivergenceSourceMap {d : ℕ} (z : ℝ × GKEK.Phase d) :
    ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun y =>
  GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z

private theorem moveDivergenceSourceMapMeasurePreserving {d : ℕ}
    (z : ℝ × GKEK.Phase d) :
    MeasurePreserving (moveDivergenceSourceMap z)
      (volume : Measure (ℝ × GKEK.Phase d)) volume := by
  let f : ℝ → ℝ := fun t => z.1 - t
  have hf : MeasurePreserving f (volume : Measure ℝ) volume := by
    convert (measurePreserving_add_left (volume : Measure ℝ) z.1).comp
      (Measure.measurePreserving_neg (volume : Measure ℝ)) using 1
    funext t
    dsimp [f]
    ring
  let g : ℝ → GKEK.Phase d → GKEK.Phase d := fun t y =>
    GKEK.Phase.mk (z.2.q - y.q - (z.1 - t) • y.p) (z.2.p - y.p)
  have hskew : MeasurePreserving (fun p : ℝ × GKEK.Phase d => (f p.1, g p.1 p.2))
      ((volume : Measure ℝ).prod volume) (volume.prod volume) := by
    refine MeasurePreserving.skew_product hf ?_ ?_
    · change Measurable (fun p : ℝ × GKEK.Phase d =>
        WithLp.toLp 2
          (z.2.q - p.2.ofLp.1 - (z.1 - p.1) • p.2.ofLp.2,
            z.2.p - p.2.ofLp.2))
      fun_prop
    · filter_upwards [] with t
      exact (moveDivergencePhaseChangeOfVariables (z.1 - t) z.2.q z.2.p).map_eq
  convert hskew using 1
  funext y
  dsimp [moveDivergenceSourceMap]
  rw [moveDivergenceKolmogorovSource]

private theorem moveDivergenceKernelMeasurable {d : ℕ} :
    Measurable (fun z : ℝ × GKEK.Phase d => retardedKernel z.1 z.2) := by
  have hEq : (fun z : ℝ × GKEK.Phase d => retardedKernel z.1 z.2) = fun z =>
      if 0 < z.1 then
        Real.exp (Real.log (3 / (4 * Real.pi ^ 2 * z.1 ^ 4)) * ((d : ℝ) / 2)) *
          Real.exp (-(3 * ‖z.2.q - (z.1 / 2) • z.2.p‖ ^ 2 / z.1 ^ 3 +
            ‖z.2.p‖ ^ 2 / (4 * z.1))) else 0 := by
    funext z
    by_cases ht : 0 < z.1
    · simp [retardedKernel, ht, Real.rpow_def_of_pos
        (by positivity : 0 < 3 / (4 * Real.pi ^ 2 * z.1 ^ 4))]
    · simp [retardedKernel, ht]
  rw [hEq]
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
  have hq : Measurable (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Measurable ((WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)) ∘ Prod.snd)
    exact (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous.measurable.comp
      measurable_snd
  have hp : Measurable (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Measurable ((WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)) ∘ Prod.snd)
    exact (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous.measurable.comp
      measurable_snd
  fun_prop

private theorem moveDivergenceKernelBandIntegrable {d : ℕ} {T : ℝ} :
    Integrable
      (fun z : ℝ × GKEK.Phase d =>
        if 0 < z.1 ∧ z.1 ≤ T then retardedKernel z.1 z.2 else 0)
      (volume : Measure (ℝ × GKEK.Phase d)) := by
  let I : Set (ℝ × GKEK.Phase d) := {z | 0 < z.1 ∧ z.1 ≤ T}
  let F : ℝ × GKEK.Phase d → ℝ := fun z =>
    if z ∈ I then retardedKernel z.1 z.2 else 0
  have hI : MeasurableSet I := by
    dsimp [I]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  have hF : Measurable F := by
    dsimp [F]
    exact Measurable.ite hI moveDivergenceKernelMeasurable measurable_const
  have hsm : AEStronglyMeasurable F ((volume : Measure ℝ).prod volume) :=
    hF.aestronglyMeasurable
  have hsection : ∀ᵐ t ∂(volume : Measure ℝ),
      Integrable (fun y : GKEK.Phase d => F (t, y)) volume := by
    filter_upwards with t
    by_cases ht : t ∈ Set.Ioc 0 T
    · have htime : 0 < t ∧ t ≤ T := by simpa using ht
      have hmass := kernelMassOne (d := d) (t := t) htime.1
      have hint : Integrable (fun y : GKEK.Phase d => retardedKernel t y) volume :=
        integrable_of_integral_eq_one hmass
      simpa [F, I, htime] using hint
    · have hnot : ¬(0 < t ∧ t ≤ T) := by simpa using ht
      simp [F, I, hnot]
  have htimeEq : (fun t : ℝ => ∫ y : GKEK.Phase d, ‖F (t, y)‖ ∂volume) =
      Set.indicator (Set.Ioc 0 T) (fun _ : ℝ => (1 : ℝ)) := by
    funext t
    by_cases ht : t ∈ Set.Ioc 0 T
    · have htime : 0 < t ∧ t ≤ T := by simpa using ht
      have hmass := kernelMassOne (d := d) (t := t) htime.1
      have hnonneg : ∀ y : GKEK.Phase d, 0 ≤ retardedKernel t y :=
        fun y => le_of_lt (kernelPositive htime.1 y)
      calc
        (∫ y : GKEK.Phase d, ‖F (t, y)‖ ∂volume) =
            ∫ y : GKEK.Phase d, retardedKernel t y ∂volume := by
          apply integral_congr_ae
          filter_upwards with y
          simp [F, I, htime, Real.norm_eq_abs, abs_of_nonneg (hnonneg y)]
        _ = 1 := hmass
        _ = Set.indicator (Set.Ioc 0 T) (fun _ : ℝ => (1 : ℝ)) t := by
          simp [Set.indicator, ht]
    · have hnot : ¬(0 < t ∧ t ≤ T) := by simpa using ht
      simp [F, I, hnot, Set.indicator, ht]
  have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc 0 T) volume :=
    integrableOn_const (by simp)
  have htime : Integrable (fun t : ℝ => ∫ y : GKEK.Phase d, ‖F (t, y)‖ ∂volume)
      (volume : Measure ℝ) := by
    rw [htimeEq]
    exact hconst.integrable_indicator measurableSet_Ioc
  have hprod : Integrable F ((volume : Measure ℝ).prod volume) :=
    (integrable_prod_iff hsm).2 ⟨hsection, htime⟩
  have hfull : Integrable F (volume : Measure (ℝ × GKEK.Phase d)) := by
    rw [Measure.volume_eq_prod]
    exact hprod
  have hindicator : Integrable
      (I.indicator (fun z : ℝ × GKEK.Phase d => retardedKernel z.1 z.2))
      (volume : Measure (ℝ × GKEK.Phase d)) := by
    apply hfull.congr
    filter_upwards with z
    by_cases hz : z ∈ I <;> simp [F, hz]
  have hEq : I.indicator (fun z : ℝ × GKEK.Phase d => retardedKernel z.1 z.2) =
      fun z => if 0 < z.1 ∧ z.1 ≤ T then retardedKernel z.1 z.2 else 0 := by
    funext z
    by_cases hz : 0 < z.1 ∧ z.1 ≤ T <;> simp [Set.indicator, I, hz]
  rw [← hEq]
  exact hindicator

private noncomputable def moveDivergenceKernelFormula {d : ℕ}
    (t : ℝ) (y : GKEK.Phase d) : ℝ :=
  Real.rpow (3 / (4 * Real.pi ^ 2 * t ^ 4)) ((d : ℝ) / 2) *
    Real.exp (-(3 * ‖y.q - (t / 2) • y.p‖ ^ 2 / t ^ 3 + ‖y.p‖ ^ 2 / (4 * t)))

private theorem moveDivergenceKernelPositiveContinuous {d : ℕ} :
    Continuous (fun z : {t : ℝ // 0 < t} × GKEK.Phase d =>
      retardedKernel z.1.1 z.2) := by
  have hEq : (fun z : {t : ℝ // 0 < t} × GKEK.Phase d =>
      retardedKernel z.1.1 z.2) = fun z => moveDivergenceKernelFormula z.1.1 z.2 := by
    funext z
    simp [moveDivergenceKernelFormula, retardedKernel, z.1.2]
  rw [hEq]
  have hq : Continuous (fun z : {t : ℝ // 0 < t} × GKEK.Phase d => z.2.q) := by
    change Continuous ((WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)) ∘ Prod.snd)
    exact (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous.comp continuous_snd
  have hp : Continuous (fun z : {t : ℝ // 0 < t} × GKEK.Phase d => z.2.p) := by
    change Continuous ((WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)) ∘ Prod.snd)
    exact (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous.comp continuous_snd
  have hden : Continuous (fun z : {t : ℝ // 0 < t} × GKEK.Phase d =>
      4 * Real.pi ^ 2 * (z.1.1) ^ 4) := by fun_prop
  have hden0 : ∀ z : {t : ℝ // 0 < t} × GKEK.Phase d,
      4 * Real.pi ^ 2 * (z.1.1) ^ 4 ≠ 0 := by
    intro z
    apply ne_of_gt
    exact mul_pos (by positivity) (pow_pos z.1.2 4)
  have hbase : Continuous (fun z : {t : ℝ // 0 < t} × GKEK.Phase d =>
      3 / (4 * Real.pi ^ 2 * (z.1.1) ^ 4)) := continuous_const.div₀ hden hden0
  have hpow : Continuous (fun z : {t : ℝ // 0 < t} × GKEK.Phase d =>
      Real.rpow (3 / (4 * Real.pi ^ 2 * (z.1.1) ^ 4)) ((d : ℝ) / 2)) :=
    hbase.rpow_const (by intro z; right; positivity)
  have hqnum : Continuous (fun z : {t : ℝ // 0 < t} × GKEK.Phase d =>
      3 * ‖z.2.q - (z.1.1 / 2) • z.2.p‖ ^ 2) := by fun_prop
  have hqden : Continuous (fun z : {t : ℝ // 0 < t} × GKEK.Phase d =>
      (z.1.1) ^ 3) := by fun_prop
  have hqden0 : ∀ z : {t : ℝ // 0 < t} × GKEK.Phase d, (z.1.1) ^ 3 ≠ 0 := by
    intro z
    exact pow_ne_zero _ (ne_of_gt z.1.2)
  have hpnum : Continuous (fun z : {t : ℝ // 0 < t} × GKEK.Phase d =>
      ‖z.2.p‖ ^ 2) := by fun_prop
  have hpden : Continuous (fun z : {t : ℝ // 0 < t} × GKEK.Phase d =>
      4 * z.1.1) := by fun_prop
  have hpden0 : ∀ z : {t : ℝ // 0 < t} × GKEK.Phase d, 4 * z.1.1 ≠ 0 := by
    intro z
    exact ne_of_gt (mul_pos (by norm_num) z.1.2)
  have hexp : Continuous (fun z : {t : ℝ // 0 < t} × GKEK.Phase d =>
      Real.exp (-(3 * ‖z.2.q - (z.1.1 / 2) • z.2.p‖ ^ 2 / (z.1.1) ^ 3 +
        ‖z.2.p‖ ^ 2 / (4 * z.1.1)))) := by
    have harg : Continuous (fun z : {t : ℝ // 0 < t} × GKEK.Phase d =>
        -(3 * ‖z.2.q - (z.1.1 / 2) • z.2.p‖ ^ 2 / (z.1.1) ^ 3 +
          ‖z.2.p‖ ^ 2 / (4 * z.1.1))) := by
      exact ((hqnum.div₀ hqden hqden0).add (hpnum.div₀ hpden hpden0)).neg
    exact Real.continuous_exp.comp harg
  change Continuous (fun z : {t : ℝ // 0 < t} × GKEK.Phase d =>
    Real.rpow (3 / (4 * Real.pi ^ 2 * (z.1.1) ^ 4)) ((d : ℝ) / 2) *
      Real.exp (-(3 * ‖z.2.q - (z.1.1 / 2) • z.2.p‖ ^ 2 / (z.1.1) ^ 3 +
        ‖z.2.p‖ ^ 2 / (4 * z.1.1))))
  exact hpow.mul hexp

private theorem moveDivergencePhaseMkContinuous {d : ℕ} :
    Continuous (fun p : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk p.1 p.2) := by
  change Continuous (WithLp.toLp 2 : GKEK.Pos d × GKEK.Pos d → GKEK.Phase d)
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm.continuous

private theorem moveDivergenceGradientCoordinate {d : ℕ}
    (f : GKEK.Pos d → ℝ) (x : GKEK.Pos d) (i : Fin d) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  calc
    gradient f x i = inner ℝ (gradient f x) (EuclideanSpace.single i 1) := by
      rw [EuclideanSpace.inner_single_right]
      simp
    _ = fderiv ℝ f x (EuclideanSpace.single i 1) := inner_gradient_left

private theorem moveDivergenceKernelGradPMeasurable {d : ℕ} :
    Measurable (fun z : ℝ × GKEK.Phase d =>
      GKEK.gradP (fun u => retardedKernel u.1 u.2) z) := by
  let T := {t : ℝ // 0 < t}
  let F : T × GKEK.Pos d → GKEK.Pos d → ℝ := fun a p =>
    retardedKernel a.1.1 (GKEK.Phase.mk a.2 p)
  have hinput : Continuous (fun z : (T × GKEK.Pos d) × GKEK.Pos d =>
      (z.1.1, GKEK.Phase.mk z.1.2 z.2)) := by
    have hphase : Continuous (fun z : (T × GKEK.Pos d) × GKEK.Pos d =>
        GKEK.Phase.mk z.1.2 z.2) := by
      exact moveDivergencePhaseMkContinuous.comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    exact (continuous_fst.comp continuous_fst).prodMk hphase
  have hF : Continuous (Function.uncurry F) := by
    change Continuous (fun z : (T × GKEK.Pos d) × GKEK.Pos d =>
      retardedKernel z.1.1 (GKEK.Phase.mk z.1.2 z.2))
    exact moveDivergenceKernelPositiveContinuous.comp hinput
  let tpos : ℝ → T := fun t => ⟨if 0 < t then t else 1, by
    split_ifs with ht
    · exact ht
    · norm_num⟩
  have htpos : Measurable tpos := by
    apply (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_id measurable_const).subtype_mk
  have hq : Measurable (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Measurable ((WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)) ∘ Prod.snd)
    exact (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous.measurable.comp
      measurable_snd
  have hp : Measurable (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Measurable ((WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)) ∘ Prod.snd)
    exact (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous.measurable.comp
      measurable_snd
  have hparam : Measurable (fun z : ℝ × GKEK.Phase d =>
      ((tpos z.1, z.2.q), z.2.p)) :=
    ((htpos.comp measurable_fst).prodMk hq).prodMk hp
  have hcoord : Measurable (fun z : ℝ × GKEK.Phase d =>
      (GKEK.gradP (fun u => retardedKernel u.1 u.2) z).ofLp) := by
    rw [measurable_pi_iff]
    intro i
    let raw : ℝ × GKEK.Phase d → ℝ := fun z =>
      fderiv ℝ (F (tpos z.1, z.2.q)) z.2.p (EuclideanSpace.single i 1)
    have hraw : Measurable raw := by
      change Measurable (fun z : ℝ × GKEK.Phase d =>
        fderiv ℝ (F (tpos z.1, z.2.q)) z.2.p (EuclideanSpace.single i 1))
      exact (measurable_fderiv_apply_const_with_param ℝ hF
        (EuclideanSpace.single i 1)).comp hparam
    have hpiece : Measurable (fun z : ℝ × GKEK.Phase d =>
        if 0 < z.1 then raw z else 0) :=
      Measurable.ite (measurableSet_lt measurable_const measurable_fst) hraw measurable_const
    have heq : (fun z : ℝ × GKEK.Phase d => if 0 < z.1 then raw z else 0) =
        fun z => GKEK.gradP (fun u => retardedKernel u.1 u.2) z i := by
      funext z
      by_cases ht : 0 < z.1
      · rw [GKEK.gradP, moveDivergenceGradientCoordinate]
        simp [raw, F, tpos, ht]
      · simp [GKEK.gradP, raw, ht, retardedKernel]
    exact heq ▸ hpiece
  have hto : Measurable (fun z : ℝ × GKEK.Phase d =>
      WithLp.toLp 2 ((GKEK.gradP (fun u => retardedKernel u.1 u.2) z).ofLp)) :=
    (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp hcoord
  have heq : (fun z : ℝ × GKEK.Phase d =>
      WithLp.toLp 2 ((GKEK.gradP (fun u => retardedKernel u.1 u.2) z).ofLp)) =
      fun z => GKEK.gradP (fun u => retardedKernel u.1 u.2) z := by
    funext z
    exact WithLp.toLp_ofLp 2 _
  exact heq ▸ hto

private theorem moveDivergenceKernelGradQMeasurable {d : ℕ} :
    Measurable (fun z : ℝ × GKEK.Phase d =>
      GKEK.gradQ (fun u => retardedKernel u.1 u.2) z) := by
  let T := {t : ℝ // 0 < t}
  let F : T × GKEK.Pos d → GKEK.Pos d → ℝ := fun a q =>
    retardedKernel a.1.1 (GKEK.Phase.mk q a.2)
  have hinput : Continuous (fun z : (T × GKEK.Pos d) × GKEK.Pos d =>
      (z.1.1, GKEK.Phase.mk z.2 z.1.2)) := by
    have hphase : Continuous (fun z : (T × GKEK.Pos d) × GKEK.Pos d =>
        GKEK.Phase.mk z.2 z.1.2) := by
      exact moveDivergencePhaseMkContinuous.comp
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
    exact (continuous_fst.comp continuous_fst).prodMk hphase
  have hF : Continuous (Function.uncurry F) := by
    change Continuous (fun z : (T × GKEK.Pos d) × GKEK.Pos d =>
      retardedKernel z.1.1 (GKEK.Phase.mk z.2 z.1.2))
    exact moveDivergenceKernelPositiveContinuous.comp hinput
  let tpos : ℝ → T := fun t => ⟨if 0 < t then t else 1, by
    split_ifs with ht
    · exact ht
    · norm_num⟩
  have htpos : Measurable tpos := by
    apply (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_id measurable_const).subtype_mk
  have hq : Measurable (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Measurable ((WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)) ∘ Prod.snd)
    exact (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous.measurable.comp
      measurable_snd
  have hp : Measurable (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Measurable ((WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)) ∘ Prod.snd)
    exact (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous.measurable.comp
      measurable_snd
  have hparam : Measurable (fun z : ℝ × GKEK.Phase d =>
      ((tpos z.1, z.2.p), z.2.q)) :=
    ((htpos.comp measurable_fst).prodMk hp).prodMk hq
  have hcoord : Measurable (fun z : ℝ × GKEK.Phase d =>
      (GKEK.gradQ (fun u => retardedKernel u.1 u.2) z).ofLp) := by
    rw [measurable_pi_iff]
    intro i
    let raw : ℝ × GKEK.Phase d → ℝ := fun z =>
      fderiv ℝ (F (tpos z.1, z.2.p)) z.2.q (EuclideanSpace.single i 1)
    have hraw : Measurable raw := by
      change Measurable (fun z : ℝ × GKEK.Phase d =>
        fderiv ℝ (F (tpos z.1, z.2.p)) z.2.q (EuclideanSpace.single i 1))
      exact (measurable_fderiv_apply_const_with_param ℝ hF
        (EuclideanSpace.single i 1)).comp hparam
    have hpiece : Measurable (fun z : ℝ × GKEK.Phase d =>
        if 0 < z.1 then raw z else 0) :=
      Measurable.ite (measurableSet_lt measurable_const measurable_fst) hraw measurable_const
    have heq : (fun z : ℝ × GKEK.Phase d => if 0 < z.1 then raw z else 0) =
        fun z => GKEK.gradQ (fun u => retardedKernel u.1 u.2) z i := by
      funext z
      by_cases ht : 0 < z.1
      · rw [GKEK.gradQ, moveDivergenceGradientCoordinate]
        simp [raw, F, tpos, ht]
      · simp [GKEK.gradQ, raw, ht, retardedKernel]
    exact heq ▸ hpiece
  have hto : Measurable (fun z : ℝ × GKEK.Phase d =>
      WithLp.toLp 2 ((GKEK.gradQ (fun u => retardedKernel u.1 u.2) z).ofLp)) :=
    (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp hcoord
  have heq : (fun z : ℝ × GKEK.Phase d =>
      WithLp.toLp 2 ((GKEK.gradQ (fun u => retardedKernel u.1 u.2) z).ofLp)) =
      fun z => GKEK.gradQ (fun u => retardedKernel u.1 u.2) z := by
    funext z
    exact WithLp.toLp_ofLp 2 _
  exact heq ▸ hto

private theorem moveDivergenceKernelVectorMeasurable {d : ℕ} :
    Measurable (fun z : ℝ × GKEK.Phase d =>
      z.1 • GKEK.gradQ (fun u => retardedKernel u.1 u.2) z +
        GKEK.gradP (fun u => retardedKernel u.1 u.2) z) := by
  have hq := moveDivergenceKernelGradQMeasurable (d := d)
  have hp := moveDivergenceKernelGradPMeasurable (d := d)
  fun_prop

private theorem moveDivergenceK1SliceL1Bound {d : ℕ} :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ t : ℝ, 0 < t →
      Integrable (fun y : GKEK.Phase d =>
        (t • GKEK.gradQ (fun u => retardedKernel u.1 u.2) (t, y) +
          GKEK.gradP (fun u => retardedKernel u.1 u.2) (t, y))) volume ∧
      ∫ y : GKEK.Phase d,
        ‖t • GKEK.gradQ (fun u => retardedKernel u.1 u.2) (t, y) +
          GKEK.gradP (fun u => retardedKernel u.1 u.2) (t, y)‖ ∂volume ≤
        C₁ * Real.rpow t (-(1 / 2 : ℝ)) := by
  obtain ⟨C, hC, hbounds⟩ := derivativeKernelBounds (d := d)
  obtain ⟨C₁, hC₁, hbound⟩ := hbounds 1 (by norm_num)
  refine ⟨C₁, hC₁, fun t ht => ?_⟩
  let k₁ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    z.1 • GKEK.gradQ (fun u => retardedKernel u.1 u.2) z +
      GKEK.gradP (fun u => retardedKernel u.1 u.2) z
  have hest := hbound t ht
  have hsm : AEStronglyMeasurable (fun y : GKEK.Phase d => k₁ (t, y)) volume :=
    (moveDivergenceKernelVectorMeasurable.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hfinite : eLpNorm (fun y : GKEK.Phase d => k₁ (t, y)) 1 volume < ⊤ := by
    simpa [k₁] using hest.1
  have hint : Integrable (fun y : GKEK.Phase d => k₁ (t, y)) volume :=
    memLp_one_iff_integrable.mp hfinite
  have hnorm : (∫ y : GKEK.Phase d, ‖k₁ (t, y)‖ ∂volume) =
      (eLpNorm (fun y : GKEK.Phase d => k₁ (t, y)) 1 volume).toReal := by
    rw [integral_norm_eq_lintegral_eNorm hsm,
      ← eLpNorm_one_eq_lintegral_eNorm hsm]
  refine ⟨by simpa [k₁] using hint, ?_⟩
  calc
    (∫ y : GKEK.Phase d, ‖k₁ (t, y)‖ ∂volume) =
        (eLpNorm (fun y : GKEK.Phase d => k₁ (t, y)) 1 volume).toReal := hnorm
    _ ≤ C₁ * Real.rpow t (-(1 / 2 : ℝ)) := by
      simpa [k₁] using hest.2.1

private theorem moveDivergenceK1BandIntegrable {d : ℕ} {T : ℝ} (hT : 0 < T) :
    Integrable
      (fun z : ℝ × GKEK.Phase d =>
        if 0 < z.1 ∧ z.1 ≤ T then
          ‖z.1 • GKEK.gradQ (fun u => retardedKernel u.1 u.2) z +
            GKEK.gradP (fun u => retardedKernel u.1 u.2) z‖ else 0)
      (volume : Measure (ℝ × GKEK.Phase d)) := by
  obtain ⟨C₁, hC₁, hslice⟩ := moveDivergenceK1SliceL1Bound (d := d)
  let I : Set (ℝ × GKEK.Phase d) := {z | 0 < z.1 ∧ z.1 ≤ T}
  let F : ℝ × GKEK.Phase d → ℝ := fun z =>
    if z ∈ I then ‖z.1 • GKEK.gradQ (fun u => retardedKernel u.1 u.2) z +
      GKEK.gradP (fun u => retardedKernel u.1 u.2) z‖ else 0
  have hI : MeasurableSet I := by
    dsimp [I]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  have hF : Measurable F := by
    dsimp [F]
    exact Measurable.ite hI moveDivergenceKernelVectorMeasurable.norm measurable_const
  have hsm : AEStronglyMeasurable F ((volume : Measure ℝ).prod volume) :=
    hF.aestronglyMeasurable
  have hsection : ∀ᵐ t ∂(volume : Measure ℝ),
      Integrable (fun y : GKEK.Phase d => F (t, y)) volume := by
    filter_upwards with t
    by_cases ht : t ∈ Set.Ioc 0 T
    · have htime : 0 < t ∧ t ≤ T := by simpa using ht
      have hint := (hslice t htime.1).1.norm
      simpa [F, I, htime] using hint
    · have hnot : ¬(0 < t ∧ t ≤ T) := by simpa using ht
      simp [F, I, hnot]
  have hpow : IntegrableOn (fun t : ℝ => Real.rpow t (-(1 / 2 : ℝ)))
      (Set.Ioc 0 T) volume := by
    change IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 T) volume
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff hT).2 (by norm_num)
  have hbound : Integrable (fun t : ℝ =>
      if t ∈ Set.Ioc 0 T then C₁ * Real.rpow t (-(1 / 2 : ℝ)) else 0)
      (volume : Measure ℝ) := by
    have hmul : IntegrableOn
        (fun t : ℝ => C₁ * Real.rpow t (-(1 / 2 : ℝ))) (Set.Ioc 0 T) volume :=
      hpow.const_mul C₁
    have hind : Integrable
        ((Set.Ioc 0 T).indicator (fun t : ℝ => C₁ * Real.rpow t (-(1 / 2 : ℝ))) )
        (volume : Measure ℝ) := hmul.integrable_indicator measurableSet_Ioc
    have hEq : (Set.Ioc 0 T).indicator
        (fun t : ℝ => C₁ * Real.rpow t (-(1 / 2 : ℝ))) = fun t =>
          if t ∈ Set.Ioc 0 T then C₁ * Real.rpow t (-(1 / 2 : ℝ)) else 0 := by
      funext t
      by_cases ht : t ∈ Set.Ioc 0 T <;> simp [Set.indicator, ht]
    rw [← hEq]
    exact hind
  have hpoint : ∀ t : ℝ,
      ∫ y : GKEK.Phase d, ‖F (t, y)‖ ∂volume ≤
        if t ∈ Set.Ioc 0 T then C₁ * Real.rpow t (-(1 / 2 : ℝ)) else 0 := by
    intro t
    by_cases ht : t ∈ Set.Ioc 0 T
    · have htime : 0 < t ∧ t ≤ T := by simpa using ht
      have heq : (∫ y : GKEK.Phase d, ‖F (t, y)‖ ∂volume) =
          ∫ y : GKEK.Phase d,
            ‖t • GKEK.gradQ (fun u => retardedKernel u.1 u.2) (t, y) +
              GKEK.gradP (fun u => retardedKernel u.1 u.2) (t, y)‖ ∂volume := by
        apply integral_congr_ae
        filter_upwards with y
        simp [F, I, htime]
      rw [heq]
      exact hslice t htime.1 |>.2.trans_eq (by simp [ht])
    · have hnot : ¬(0 < t ∧ t ≤ T) := by simpa using ht
      simp [F, I, hnot, ht]
  have htimeSM : AEStronglyMeasurable
      (fun t : ℝ => ∫ y : GKEK.Phase d, ‖F (t, y)‖ ∂volume) (volume : Measure ℝ) :=
    hsm.norm.integral_prod_right'
  have htime : Integrable
      (fun t : ℝ => ∫ y : GKEK.Phase d, ‖F (t, y)‖ ∂volume) (volume : Measure ℝ) := by
    apply hbound.mono' htimeSM
    filter_upwards with t
    have hnonneg : 0 ≤ ∫ y : GKEK.Phase d, ‖F (t, y)‖ ∂volume :=
      integral_nonneg_of_ae (ae_of_all _ fun _ => norm_nonneg _)
    calc
      ‖∫ y : GKEK.Phase d, ‖F (t, y)‖ ∂volume‖ =
          ∫ y : GKEK.Phase d, ‖F (t, y)‖ ∂volume := by
        rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      _ ≤ if t ∈ Set.Ioc 0 T then C₁ * Real.rpow t (-(1 / 2 : ℝ)) else 0 := hpoint t
  have hprod : Integrable F ((volume : Measure ℝ).prod volume) :=
    (integrable_prod_iff hsm).2 ⟨hsection, htime⟩
  have hfull : Integrable F (volume : Measure (ℝ × GKEK.Phase d)) := by
    rw [Measure.volume_eq_prod]
    exact hprod
  have hindicator : Integrable
      (I.indicator (fun z : ℝ × GKEK.Phase d =>
        ‖z.1 • GKEK.gradQ (fun u => retardedKernel u.1 u.2) z +
          GKEK.gradP (fun u => retardedKernel u.1 u.2) z‖))
      (volume : Measure (ℝ × GKEK.Phase d)) := by
    apply hfull.congr
    filter_upwards with z
    by_cases hz : z ∈ I <;> simp [F, hz]
  have hEq : I.indicator (fun z : ℝ × GKEK.Phase d =>
      ‖z.1 • GKEK.gradQ (fun u => retardedKernel u.1 u.2) z +
        GKEK.gradP (fun u => retardedKernel u.1 u.2) z‖) = fun z =>
      if 0 < z.1 ∧ z.1 ≤ T then
        ‖z.1 • GKEK.gradQ (fun u => retardedKernel u.1 u.2) z +
          GKEK.gradP (fun u => retardedKernel u.1 u.2) z‖ else 0 := by
    funext z
    by_cases hz : 0 < z.1 ∧ z.1 ≤ T <;> simp [Set.indicator, I, hz]
  rw [← hEq]
  exact hindicator

/-- The move divergence step in the proof of the whole-space retarded representation:
differentiating the retarded kernel in the source momentum coordinate gives minus the corresponding
component of `k₁`. The assertion is stated only for the smooth region `y.t < z.t`; at and after the
time face the kernel is identically zero along momentum lines. -/
theorem moveDivergenceKernelMomentumDerivative {d : ℕ}
    (z y : ℝ × GKEK.Phase d) (hy : y.1 < z.1) (i : Fin d) :
    let G : ℝ × GKEK.Phase d → ℝ := fun u => retardedKernel u.1 u.2
    let k₁ : ℝ × GKEK.Phase d → GKEK.Pos d := fun u =>
      u.1 • GKEK.gradQ G u + GKEK.gradP G u
    fderiv ℝ (fun y' => G (GKEK.kolmogorovMul (GKEK.kolmogorovInv y') z)) y
      (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) =
        -(k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z)) i := by
  let G : ℝ × GKEK.Phase d → ℝ := fun u => retardedKernel u.1 u.2
  let k : ℝ × GKEK.Phase d → ℝ := fun y' =>
    retardedKernel (z.1 - y'.1)
      (GKEK.Phase.mk (z.2.q - y'.2.q - (z.1 - y'.1) • y'.2.p)
        (z.2.p - y'.2.p))
  let w : ℝ × GKEK.Phase d :=
    (z.1 - y.1,
      GKEK.Phase.mk (z.2.q - y.2.q - (z.1 - y.1) • y.2.p)
        (z.2.p - y.2.p))
  have hfund := fundamentalAdjointEquation z y hy
  have hG : ContDiffAt ℝ 2 G w := hfund.1
  have hk : ContDiffAt ℝ 2 k y := hfund.2.1
  have hp := hfund.2.2.2.2.1
  have hfun :
      (fun y' => G (GKEK.kolmogorovMul (GKEK.kolmogorovInv y') z)) = k := by
    funext y'
    rw [moveDivergenceKolmogorovSource]
  have hkdiff : DifferentiableAt ℝ k y := hk.differentiableAt (by norm_num)
  have hcoord := moveDivergenceGradientCoordinateEqFDeriv k y i hkdiff
  have hgrad := congrArg (fun u : GKEK.Pos d => u i) hp
  dsimp only
  rw [hfun, ← hcoord]
  simpa [G, k, w, moveDivergenceKolmogorovSource] using hgrad

private theorem moveDivergenceKernelLineDerivative {d : ℕ}
    (z y : ℝ × GKEK.Phase d) (i : Fin d) :
    let G : ℝ × GKEK.Phase d → ℝ := fun u => retardedKernel u.1 u.2
    let k₁ : ℝ × GKEK.Phase d → GKEK.Pos d := fun u =>
      u.1 • GKEK.gradQ G u + GKEK.gradP G u
    HasLineDerivAt ℝ (fun y' => G (GKEK.kolmogorovMul (GKEK.kolmogorovInv y') z))
      (-(k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z)) i) y
      (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
  let G : ℝ × GKEK.Phase d → ℝ := fun u => retardedKernel u.1 u.2
  let k₁ : ℝ × GKEK.Phase d → GKEK.Pos d := fun u =>
    u.1 • GKEK.gradQ G u + GKEK.gradP G u
  let f : ℝ × GKEK.Phase d → ℝ := fun y' =>
    G (GKEK.kolmogorovMul (GKEK.kolmogorovInv y') z)
  let v : ℝ × GKEK.Phase d :=
    (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))
  by_cases ht : 0 < z.1 - y.1
  · have hy : y.1 < z.1 := by linarith
    let k : ℝ × GKEK.Phase d → ℝ := fun y' =>
      retardedKernel (z.1 - y'.1)
        (GKEK.Phase.mk (z.2.q - y'.2.q - (z.1 - y'.1) • y'.2.p)
          (z.2.p - y'.2.p))
    have hfund := fundamentalAdjointEquation z y hy
    have hk : ContDiffAt ℝ 2 k y := hfund.2.1
    have hfun : f = k := by
      funext y'
      dsimp [f, G, k]
      rw [moveDivergenceKolmogorovSource]
    have hdiff : DifferentiableAt ℝ f y := by
      rw [hfun]
      exact hk.differentiableAt (by norm_num)
    have hline := hdiff.hasFDerivAt.hasLineDerivAt v
    have hder := moveDivergenceKernelMomentumDerivative z y hy i
    rw [hder] at hline
    simpa [f, k₁, G, v] using hline
  · have hτ : z.1 - y.1 ≤ 0 := le_of_not_gt ht
    have hge : z.1 ≤ y.1 := by linarith
    have hzero : ∀ s : ℝ, f (y + s • v) = 0 := by
      intro s
      dsimp [f, G]
      rw [moveDivergenceKolmogorovSource]
      have hn : ¬ y.1 < z.1 := not_lt.mpr hge
      simp [retardedKernel, v, hn]
    have hkzero : (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z)) i = 0 := by
      have hn : ¬ y.1 < z.1 := not_lt.mpr hge
      rw [moveDivergenceKolmogorovSource]
      simp [k₁, G, GKEK.gradQ, GKEK.gradP, retardedKernel, hn]
    change HasDerivAt (fun s : ℝ => f (y + s • v))
      (-(k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z)) i) 0
    rw [hkzero]
    simpa [hzero] using (hasDerivAt_const (x := 0) (c := (0 : ℝ)))

private theorem moveDivergenceComponentContDiff {d : ℕ}
    (H : ℝ × GKEK.Phase d → GKEK.Pos d) (hH : ContDiff ℝ ∞ H) (i : Fin d) :
    ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => H z i) := by
  have hproj : ContDiff ℝ ∞ (fun p : GKEK.Pos d => p i) := by fun_prop
  exact hproj.comp hH

private theorem moveDivergenceComponentTSupport {d : ℕ}
    (H : ℝ × GKEK.Phase d → GKEK.Pos d) (i : Fin d) :
    tsupport (fun z : ℝ × GKEK.Phase d => H z i) ⊆ tsupport H := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  have hcoord : H z i ≠ 0 := by simpa [Function.mem_support] using hz
  have hvector : H z ≠ 0 := by
    intro hzero
    apply hcoord
    simp [hzero]
  have hmem : z ∈ Function.support H := by
    simpa [Function.mem_support] using hvector
  exact subset_closure hmem

private theorem moveDivergenceComponentSupport {d : ℕ}
    (H : ℝ × GKEK.Phase d → GKEK.Pos d) (hcompact : HasCompactSupport H)
    (i : Fin d) : HasCompactSupport (fun z : ℝ × GKEK.Phase d => H z i) :=
  hcompact.of_isClosed_subset (isClosed_tsupport _) (moveDivergenceComponentTSupport H i)

private theorem moveDivergenceSupportRadius {d : ℕ}
    (H : ℝ × GKEK.Phase d → GKEK.Pos d) (hcompact : HasCompactSupport H) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ tsupport H, |z.1| ≤ R := by
  have hproj : IsCompact ((fun z : ℝ × GKEK.Phase d => z.1) '' tsupport H) :=
    hcompact.image continuous_fst
  obtain ⟨a, ha⟩ := hproj.bddBelow
  obtain ⟨b, hb⟩ := hproj.bddAbove
  let R : ℝ := max |a| |b|
  refine ⟨R, le_max_of_le_left (abs_nonneg _), ?_⟩
  intro z hz
  have hzmem : z.1 ∈ (fun w : ℝ × GKEK.Phase d => w.1) '' tsupport H :=
    ⟨z, hz, rfl⟩
  have hlow : a ≤ z.1 := ha hzmem
  have hup : z.1 ≤ b := hb hzmem
  have hlow' : -|a| ≤ z.1 := (neg_abs_le a).trans hlow
  have hup' : z.1 ≤ |b| := hup.trans (le_abs_self b)
  have hlowR : -R ≤ z.1 := (neg_le_neg (le_max_left |a| |b|)).trans hlow'
  have hupR : z.1 ≤ R := hup'.trans (le_max_right |a| |b|)
  have habs : |z.1| ≤ R := abs_le.mpr ⟨hlowR, hupR⟩
  exact habs

private theorem moveDivergenceKernelTimesSupportedContinuousIntegrable {d : ℕ}
    (H : ℝ × GKEK.Phase d → GKEK.Pos d) (hcompact : HasCompactSupport H)
    (z : ℝ × GKEK.Phase d) (h : ℝ × GKEK.Phase d → ℝ) (C : ℝ)
    (hbound : ∀ y, ‖h y‖ ≤ C)
    (hcont : Continuous h) (hsupp : ∀ y, h y ≠ 0 → y ∈ tsupport H) :
    Integrable (fun y => retardedKernel
      (moveDivergenceSourceMap z y).1 (moveDivergenceSourceMap z y).2 * h y)
      (volume : Measure (ℝ × GKEK.Phase d)) := by
  obtain ⟨R, hR0, hR⟩ := moveDivergenceSupportRadius H hcompact
  let T : ℝ := |z.1| + R + 1
  have hT : 0 < T := by dsimp [T]; positivity
  let band : ℝ × GKEK.Phase d → ℝ := fun u =>
    if 0 < u.1 ∧ u.1 ≤ T then retardedKernel u.1 u.2 else 0
  have hband : Integrable band (volume : Measure (ℝ × GKEK.Phase d)) := by
    simpa [band] using moveDivergenceKernelBandIntegrable (d := d) (T := T)
  have hcomp : Integrable (fun y => band (moveDivergenceSourceMap z y))
      (volume : Measure (ℝ × GKEK.Phase d)) :=
    (moveDivergenceSourceMapMeasurePreserving z).integrable_comp_of_integrable hband
  have hmul : Integrable (fun y => band (moveDivergenceSourceMap z y) * h y)
      (volume : Measure (ℝ × GKEK.Phase d)) := by
    apply hcomp.mul_bdd hcont.aestronglyMeasurable
    filter_upwards [] with y
    simpa using hbound y
  apply hmul.congr
  filter_upwards [] with y
  by_cases hy0 : h y = 0
  · simp [hy0]
  · have hy := hsupp y hy0
    have htime : (moveDivergenceSourceMap z y).1 ≤ T := by
      dsimp [moveDivergenceSourceMap]
      rw [moveDivergenceKolmogorovSource]
      dsimp [T]
      have hfst : |y.1| ≤ R := hR y hy
      have hupper : z.1 - y.1 ≤ |z.1| + R := by
        have hz : z.1 ≤ |z.1| := le_abs_self z.1
        have hy' : -R ≤ y.1 := by
          have h' := (abs_le.mp (show |y.1| ≤ R from hfst)).1
          linarith
        linarith
      linarith
    by_cases ht : 0 < (moveDivergenceSourceMap z y).1
    · have hbandcond : 0 < (moveDivergenceSourceMap z y).1 ∧
          (moveDivergenceSourceMap z y).1 ≤ T := ⟨ht, htime⟩
      simp [band, hbandcond]
    · simp [band, retardedKernel, ht]

private theorem moveDivergenceComponentDerivativeBound {d : ℕ}
    (H : ℝ × GKEK.Phase d → GKEK.Pos d) (hH : ContDiff ℝ ∞ H)
    (hcompact : HasCompactSupport H) (i : Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖fderiv ℝ (fun w : ℝ × GKEK.Phase d => H w i) z
      (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))‖ ≤ C := by
  let hi : ℝ × GKEK.Phase d → ℝ := fun z => H z i
  let v : ℝ × GKEK.Phase d :=
    (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))
  have hhi := moveDivergenceComponentContDiff H hH i
  have hc := moveDivergenceComponentSupport H hcompact i
  let D : ℝ × GKEK.Phase d → ℝ := fun z => fderiv ℝ hi z v
  have hDcont : Continuous D := by
    have h := hhi.continuous_fderiv_apply (by norm_num : (∞ : ℕ∞ω) ≠ 0)
    change Continuous (fun z => (fderiv ℝ hi z) v)
    exact h.comp (continuous_id.prodMk continuous_const)
  have hDcompact : HasCompactSupport D := by
    simpa [D, hi, v] using HasCompactSupport.fderiv_apply ℝ hc v
  obtain ⟨C, hC⟩ := hDcont.bounded_above_of_compact_support hDcompact
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro z
  exact (hC z).trans (le_max_right _ _)

private theorem moveDivergenceContinuousCompactSupportBound {α : Type*}
    [TopologicalSpace α] (h : α → ℝ) (hcont : Continuous h)
    (hcompact : HasCompactSupport h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖h z‖ ≤ C := by
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcompact
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro z
  exact (hC z).trans (le_max_right _ _)

private theorem moveDivergenceKernelK1TimesSupportedContinuousIntegrable {d : ℕ}
    (H : ℝ × GKEK.Phase d → GKEK.Pos d) (hcompact : HasCompactSupport H)
    (z : ℝ × GKEK.Phase d) (h : ℝ × GKEK.Phase d → ℝ) (C : ℝ)
    (hbound : ∀ y, ‖h y‖ ≤ C) (hcont : Continuous h)
    (hsupp : ∀ y, h y ≠ 0 → y ∈ tsupport H) (i : Fin d) :
    Integrable (fun y =>
      ((moveDivergenceSourceMap z y).1 •
        GKEK.gradQ (fun u => retardedKernel u.1 u.2) (moveDivergenceSourceMap z y) +
        GKEK.gradP (fun u => retardedKernel u.1 u.2) (moveDivergenceSourceMap z y)) i * h y)
      (volume : Measure (ℝ × GKEK.Phase d)) := by
  obtain ⟨R, hR0, hR⟩ := moveDivergenceSupportRadius H hcompact
  let T : ℝ := |z.1| + R + 1
  have hT : 0 < T := by dsimp [T]; positivity
  let band : ℝ × GKEK.Phase d → ℝ := fun u =>
    if 0 < u.1 ∧ u.1 ≤ T then
      ‖u.1 • GKEK.gradQ (fun v => retardedKernel v.1 v.2) u +
        GKEK.gradP (fun v => retardedKernel v.1 v.2) u‖ else 0
  have hband : Integrable band (volume : Measure (ℝ × GKEK.Phase d)) := by
    simpa [band] using moveDivergenceK1BandIntegrable (d := d) (T := T) hT
  have hφ : MeasurePreserving (moveDivergenceSourceMap z)
      (volume : Measure (ℝ × GKEK.Phase d)) volume :=
    moveDivergenceSourceMapMeasurePreserving z
  have hcomp : Integrable (fun y => band (moveDivergenceSourceMap z y))
      (volume : Measure (ℝ × GKEK.Phase d)) := hφ.integrable_comp_of_integrable hband
  have hC : 0 ≤ C := le_trans (norm_nonneg (h 0)) (hbound 0)
  have hcompC : Integrable (fun y => band (moveDivergenceSourceMap z y) * C)
      (volume : Measure (ℝ × GKEK.Phase d)) := hcomp.mul_const C
  let k : ℝ × GKEK.Phase d → ℝ := fun y =>
    ((moveDivergenceSourceMap z y).1 •
      GKEK.gradQ (fun u => retardedKernel u.1 u.2) (moveDivergenceSourceMap z y) +
      GKEK.gradP (fun u => retardedKernel u.1 u.2) (moveDivergenceSourceMap z y)) i
  have hkmeas : Measurable k := by
    have hvec := moveDivergenceKernelVectorMeasurable.comp hφ.measurable
    change Measurable (fun y => ((moveDivergenceSourceMap z y).1 •
      GKEK.gradQ (fun u => retardedKernel u.1 u.2)
      (moveDivergenceSourceMap z y) + GKEK.gradP (fun u => retardedKernel u.1 u.2)
      (moveDivergenceSourceMap z y)) i)
    simpa [EuclideanSpace.coe_proj, Function.comp_def] using
      (EuclideanSpace.proj i).continuous.measurable.comp hvec
  have hprodMeas : Measurable (fun y => k y * h y) := hkmeas.mul hcont.measurable
  have hInt : Integrable (fun y => k y * h y)
      (volume : Measure (ℝ × GKEK.Phase d)) := by
    apply hcompC.mono' hprodMeas.aestronglyMeasurable
    filter_upwards [] with y
    by_cases hy0 : h y = 0
    · have hband0 : 0 ≤ band (moveDivergenceSourceMap z y) := by
        dsimp [band]
        split_ifs <;> positivity
      have hrhs : 0 ≤ band (moveDivergenceSourceMap z y) * C := mul_nonneg hband0 hC
      simpa [hy0] using hrhs
    · have hy := hsupp y hy0
      have htime : (moveDivergenceSourceMap z y).1 ≤ T := by
        dsimp [moveDivergenceSourceMap]
        rw [moveDivergenceKolmogorovSource]
        dsimp [T]
        have hfst : |y.1| ≤ R := hR y hy
        have hz : z.1 ≤ |z.1| := le_abs_self z.1
        have hy' : -R ≤ y.1 := by
          have := (abs_le.mp hfst).1
          linarith
        linarith
      by_cases ht : 0 < (moveDivergenceSourceMap z y).1
      · have hcond : 0 < (moveDivergenceSourceMap z y).1 ∧
            (moveDivergenceSourceMap z y).1 ≤ T := ⟨ht, htime⟩
        have hcoord : ‖k y‖ ≤
            ‖(moveDivergenceSourceMap z y).1 • GKEK.gradQ (fun u => retardedKernel u.1 u.2)
                (moveDivergenceSourceMap z y) +
              GKEK.gradP (fun u => retardedKernel u.1 u.2)
                (moveDivergenceSourceMap z y)‖ := by
            simpa [k, Real.norm_eq_abs] using
              (PiLp.norm_apply_le (x := (moveDivergenceSourceMap z y).1 • GKEK.gradQ
                (fun u => retardedKernel u.1 u.2) (moveDivergenceSourceMap z y) +
                GKEK.gradP (fun u => retardedKernel u.1 u.2)
                  (moveDivergenceSourceMap z y)) i)
        have hkv : ‖k y‖ ≤ band (moveDivergenceSourceMap z y) := by
          simpa [band, hcond] using hcoord
        calc
          ‖k y * h y‖ = ‖k y‖ * ‖h y‖ := norm_mul _ _
          _ ≤ ‖k y‖ * C := mul_le_mul_of_nonneg_left (hbound y) (norm_nonneg _)
          _ ≤ band (moveDivergenceSourceMap z y) * C :=
            mul_le_mul_of_nonneg_right hkv hC
      · have hzero : k y = 0 := by
          have hge : z.1 ≤ y.1 := by
            have ht' : ¬ 0 < z.1 - y.1 := by
              simpa [moveDivergenceSourceMap, moveDivergenceKolmogorovSource] using ht
            linarith
          change ((moveDivergenceSourceMap z y).1 •
            GKEK.gradQ (fun u => retardedKernel u.1 u.2) (moveDivergenceSourceMap z y) +
            GKEK.gradP (fun u => retardedKernel u.1 u.2) (moveDivergenceSourceMap z y)) i = 0
          dsimp [moveDivergenceSourceMap]
          rw [moveDivergenceKolmogorovSource]
          simp [GKEK.gradQ, GKEK.gradP, retardedKernel,
            not_lt.mpr hge, gradient_fun_const]
        have hband0 : 0 ≤ band (moveDivergenceSourceMap z y) := by
          dsimp [band]
          split_ifs <;> positivity
        have hrhs : 0 ≤ band (moveDivergenceSourceMap z y) * C := mul_nonneg hband0 hC
        simpa [hzero] using hrhs
  simpa [k] using hInt

private theorem moveDivergenceSliceDerivativeEq {d : ℕ}
    (H : ℝ × GKEK.Phase d → GKEK.Pos d) (hH : ContDiff ℝ ∞ H)
    (z : ℝ × GKEK.Phase d) (i : Fin d) :
    fderiv ℝ (fun p : GKEK.Pos d => H (z.1, GKEK.Phase.mk z.2.q p) i)
        z.2.p (EuclideanSpace.single i 1) =
      fderiv ℝ (fun w : ℝ × GKEK.Phase d => H w i) z
        (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
  have hdiff : DifferentiableAt ℝ (fun w : ℝ × GKEK.Phase d => H w i) z :=
    ((moveDivergenceComponentContDiff H hH i).differentiable (by norm_num)) z
  exact moveDivergencePSliceFDerivEq (fun w : ℝ × GKEK.Phase d => H w i) z
    (EuclideanSpace.single i 1) hdiff

private theorem moveDivergenceComponentProductsIntegrable {d : ℕ}
    (H : ℝ × GKEK.Phase d → GKEK.Pos d) (hH : ContDiff ℝ ∞ H)
    (hcompact : HasCompactSupport H) (z : ℝ × GKEK.Phase d) (i : Fin d) :
    Integrable (fun y => retardedKernel (moveDivergenceSourceMap z y).1
        (moveDivergenceSourceMap z y).2 * H y i) volume ∧
    Integrable (fun y => retardedKernel (moveDivergenceSourceMap z y).1
        (moveDivergenceSourceMap z y).2 *
          fderiv ℝ (fun w : ℝ × GKEK.Phase d => H w i) y
            (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) volume ∧
    Integrable (fun y =>
      ((moveDivergenceSourceMap z y).1 •
        GKEK.gradQ (fun u => retardedKernel u.1 u.2) (moveDivergenceSourceMap z y) +
        GKEK.gradP (fun u => retardedKernel u.1 u.2) (moveDivergenceSourceMap z y)) i * H y i)
      volume := by
  let hi : ℝ × GKEK.Phase d → ℝ := fun y => H y i
  let v : ℝ × GKEK.Phase d :=
    (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))
  let D : ℝ × GKEK.Phase d → ℝ := fun y => fderiv ℝ hi y v
  have hhi : ContDiff ℝ ∞ hi := by
    simpa [hi] using moveDivergenceComponentContDiff H hH i
  have hhicompact : HasCompactSupport hi := by
    simpa [hi] using moveDivergenceComponentSupport H hcompact i
  have hDcont : Continuous D := by
    have h := hhi.continuous_fderiv_apply (by norm_num : (∞ : ℕ∞ω) ≠ 0)
    change Continuous (fun y => (fderiv ℝ hi y) v)
    exact h.comp (continuous_id.prodMk continuous_const)
  have hDcompact : HasCompactSupport D := by
    simpa [D, hi, v] using HasCompactSupport.fderiv_apply ℝ hhicompact v
  obtain ⟨C₀, hC₀, hbound₀⟩ :=
    moveDivergenceContinuousCompactSupportBound hi hhi.continuous hhicompact
  obtain ⟨C₁, hC₁, hbound₁⟩ :=
    moveDivergenceContinuousCompactSupportBound D hDcont hDcompact
  have hhisupp : ∀ y, hi y ≠ 0 → y ∈ tsupport H := by
    intro y hy
    have hm : y ∈ Function.support hi := by simpa [Function.mem_support] using hy
    have ht := subset_closure hm
    exact (moveDivergenceComponentTSupport H i) ht
  have hDsupp : ∀ y, D y ≠ 0 → y ∈ tsupport H := by
    intro y hy
    have hm : y ∈ Function.support D := by simpa [Function.mem_support] using hy
    have htD : y ∈ tsupport D := subset_closure hm
    have htHi : y ∈ tsupport hi :=
      (tsupport_fderiv_apply_subset ℝ v) htD
    exact (moveDivergenceComponentTSupport H i) htHi
  have hfirst := moveDivergenceKernelTimesSupportedContinuousIntegrable H hcompact z hi
    C₀ hbound₀ hhi.continuous hhisupp
  have hsecond := moveDivergenceKernelTimesSupportedContinuousIntegrable H hcompact z D
    C₁ hbound₁ hDcont hDsupp
  have hthird := moveDivergenceKernelK1TimesSupportedContinuousIntegrable H hcompact z hi
    C₀ hbound₀ hhi.continuous hhisupp i
  exact ⟨by simpa [hi] using hfirst, by simpa [D, hi, v] using hsecond,
    by simpa [hi] using hthird⟩

private theorem moveDivergenceIntegrableFinsetSum {α ι : Type*}
    [MeasurableSpace α] {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hsum := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hadd : Integrable (fun x => f a x + ∑ i ∈ s, f i x) μ :=
        (hf a (by simp)).add hsum
      exact hadd.congr
        (Filter.Eventually.of_forall fun x => by simp [Finset.sum_insert, ha])

private theorem moveDivergenceIntegralFinsetSum {α ι : Type*}
    [MeasurableSpace α] {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hsum := moveDivergenceIntegrableFinsetSum s f
        (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      calc
        ∫ x, ∑ i ∈ insert a s, f i x ∂μ =
            ∫ x, f a x + ∑ i ∈ s, f i x ∂μ := by
              apply integral_congr_ae
              filter_upwards [] with x
              simp [Finset.sum_insert, ha]
        _ = (∫ x, f a x ∂μ) + ∫ x, ∑ i ∈ s, f i x ∂μ :=
          integral_add (hf a (by simp)) hsum
        _ = ∑ i ∈ insert a s, ∫ x, f i x ∂μ := by
          rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
          simp [Finset.sum_insert, ha]

/-- The move divergence step in the proof of the whole-space retarded representation: for every
smooth compactly supported momentum field, integration by parts transfers its momentum divergence
from the retarded kernel to `k₁`. The two convolution integrals are included as explicit
integrability witnesses for later use. -/
theorem moveDivergenceOntoKernel {d : ℕ}
    (H : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hH : ContDiff ℝ ∞ H) (hcompact : HasCompactSupport H) :
    let G : ℝ × GKEK.Phase d → ℝ := fun z =>
      GKEK.Internal.Regularity.retardedKernel z.1 z.2
    let k₁ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
      z.1 • GKEK.gradQ G z + GKEK.gradP G z
    let divH : ℝ × GKEK.Phase d → ℝ := fun z =>
      ∑ i : Fin d, fderiv ℝ (fun p : GKEK.Pos d =>
        H (z.1, GKEK.Phase.mk z.2.q p) i) z.2.p
        (EuclideanSpace.single i 1)
    ∀ z, ∃ _hI₁ : Integrable
      (fun z' => G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * divH z') volume,
    ∃ _hI₂ : Integrable
      (fun z' => inner ℝ
        (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (H z')) volume,
    ∫ z', G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * divH z' ∂volume =
      ∫ z', inner ℝ
        (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (H z') ∂volume := by
  dsimp only
  intro z
  let φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := moveDivergenceSourceMap z
  let f : ℝ × GKEK.Phase d → ℝ := fun y => retardedKernel (φ y).1 (φ y).2
  let divH : ℝ × GKEK.Phase d → ℝ := fun y =>
    ∑ i : Fin d, fderiv ℝ (fun p : GKEK.Pos d => H (y.1, GKEK.Phase.mk y.2.q p) i)
      y.2.p (EuclideanSpace.single i 1)
  let D : Fin d → ℝ × GKEK.Phase d → ℝ := fun i y =>
    fderiv ℝ (fun w : ℝ × GKEK.Phase d => H w i) y
      (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))
  let K : Fin d → ℝ × GKEK.Phase d → ℝ := fun i y =>
    (φ y).1 • GKEK.gradQ (fun u => retardedKernel u.1 u.2) (φ y) i +
      GKEK.gradP (fun u => retardedKernel u.1 u.2) (φ y) i
  have hprod (i : Fin d) := moveDivergenceComponentProductsIntegrable H hH hcompact z i
  have hDdiv : ∀ y, divH y = ∑ i : Fin d, D i y := by
    intro y
    simp [divH, D, moveDivergenceSliceDerivativeEq H hH]
  have hI₁ : Integrable (fun y => f y * divH y) volume := by
    have hsum : Integrable (fun y => ∑ i : Fin d, f y * D i y) volume :=
      moveDivergenceIntegrableFinsetSum Finset.univ (fun i y => f y * D i y)
        (by intro i hi; exact (hprod i).2.1)
    apply hsum.congr
    filter_upwards [] with y
    rw [hDdiv y, Finset.mul_sum]
  have hI₂ : Integrable (fun y => inner ℝ
      ((φ y).1 • GKEK.gradQ (fun u => retardedKernel u.1 u.2) (φ y) +
        GKEK.gradP (fun u => retardedKernel u.1 u.2) (φ y)) (H y)) volume := by
    have hsum : Integrable (fun y => ∑ i : Fin d, K i y * H y i) volume :=
      moveDivergenceIntegrableFinsetSum Finset.univ (fun i y => K i y * H y i)
        (by intro i hi; exact (hprod i).2.2)
    apply hsum.congr
    filter_upwards [] with y
    simp [K, PiLp.inner_apply, mul_comm]
  have hparts (i : Fin d) :
      ∫ y, f y * D i y ∂volume = ∫ y, K i y * H y i ∂volume := by
    have hp := hprod i
    have hfneg : Integrable (fun y => -K i y * H y i) volume := by
      have hn := hp.2.2.neg
      convert hn using 1
      ext y
      simp [K, φ, moveDivergenceSourceMap]
      ring
    have hline := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := (volume : Measure (ℝ × GKEK.Phase d)))
      (v := (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)))
      (B := ContinuousLinearMap.mul ℝ ℝ)
      hfneg hp.2.1 hp.1
      (by
        intro y hy
        have hl := moveDivergenceKernelLineDerivative z y i
        convert hl using 1
        · ext x
          simp [moveDivergenceSourceMap, moveDivergenceKolmogorovSource]
        · simp [K, φ, moveDivergenceSourceMap, moveDivergenceKolmogorovSource,
            PiLp.smul_apply, PiLp.add_apply])
      (by
        intro y hy
        let hi : ℝ × GKEK.Phase d → ℝ := fun w => H w i
        have hhi : ContDiff ℝ ∞ hi := by
          simpa [hi] using moveDivergenceComponentContDiff H hH i
        have hdiff : DifferentiableAt ℝ hi y :=
          (hhi.differentiable (by norm_num)) y
        simpa [D, hi] using
          hdiff.hasFDerivAt.hasLineDerivAt
            (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)))
    simpa only [ContinuousLinearMap.mul_apply', neg_mul, mul_neg, integral_neg,
      neg_neg] using hline
  have hleft : ∫ y, f y * divH y ∂volume = ∑ i : Fin d, ∫ y, f y * D i y ∂volume := by
    rw [show (fun y => f y * divH y) = fun y => ∑ i : Fin d, f y * D i y by
      funext y
      rw [hDdiv y, Finset.mul_sum]]
    exact moveDivergenceIntegralFinsetSum Finset.univ
      (fun i y => f y * D i y) (by intro i hi; exact (hprod i).2.1)
  have hright :
      ∫ y, inner ℝ
        ((φ y).1 • GKEK.gradQ (fun u => retardedKernel u.1 u.2) (φ y) +
          GKEK.gradP (fun u => retardedKernel u.1 u.2) (φ y)) (H y) ∂volume =
        ∑ i : Fin d, ∫ y, K i y * H y i ∂volume := by
    rw [show (fun y => inner ℝ
        ((φ y).1 • GKEK.gradQ (fun u => retardedKernel u.1 u.2) (φ y) +
          GKEK.gradP (fun u => retardedKernel u.1 u.2) (φ y)) (H y)) =
        fun y => ∑ i : Fin d, K i y * H y i by
      funext y
      simp [K, PiLp.inner_apply, mul_comm]]
    exact moveDivergenceIntegralFinsetSum Finset.univ
      (fun i y => K i y * H y i) (by intro i hi; exact (hprod i).2.2)
  have hsumEq :
      (∑ i : Fin d, ∫ y, f y * D i y ∂volume) =
        ∑ i : Fin d, ∫ y, K i y * H y i ∂volume := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hparts i
  refine ⟨hI₁, hI₂, ?_⟩
  calc
    ∫ y, f y * divH y ∂volume = ∑ i : Fin d, ∫ y, f y * D i y ∂volume := hleft
    _ = ∑ i : Fin d, ∫ y, K i y * H y i ∂volume := hsumEq
    _ = ∫ y, inner ℝ
        ((φ y).1 • GKEK.gradQ (fun u => retardedKernel u.1 u.2) (φ y) +
          GKEK.gradP (fun u => retardedKernel u.1 u.2) (φ y)) (H y) ∂volume := hright.symm

end GKEK.Internal.Regularity

end
