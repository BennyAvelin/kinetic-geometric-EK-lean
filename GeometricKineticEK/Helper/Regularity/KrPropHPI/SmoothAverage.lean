/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrPropHPI.PastDivergence
public import GeometricKineticEK.Helper.Regularity.KrPropHPITrajectory
public import GeometricKineticEK.Helper.Regularity.KrPropHPIVelocityDrift
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Weighted smooth average estimate for the kinetic Poincaré inequality

A step in the proof of the kinetic Poincaré inequality with error. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

namespace GKEK.Internal.Regularity

noncomputable section

private noncomputable def hpiSmoothAverageCoord {d : ℕ} :
    ℝ × (GKEK.Pos d × GKEK.Pos d) → ℝ × GKEK.Phase d :=
  fun z => (z.1, GKEK.Phase.mk z.2.1 z.2.2)

private def hpiSmoothAveragePhaseCoordEquiv {d : ℕ} :
    GKEK.Phase d ≃L[ℝ] (GKEK.Pos d × GKEK.Pos d) :=
  WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)

private def hpiSmoothAveragePhaseQCLM {d : ℕ} :
    GKEK.Phase d →L[ℝ] GKEK.Pos d :=
  (ContinuousLinearMap.fst ℝ (GKEK.Pos d) (GKEK.Pos d)).comp
    hpiSmoothAveragePhaseCoordEquiv.toContinuousLinearMap

private def hpiSmoothAveragePhasePCLM {d : ℕ} :
    GKEK.Phase d →L[ℝ] GKEK.Pos d :=
  (ContinuousLinearMap.snd ℝ (GKEK.Pos d) (GKEK.Pos d)).comp
    hpiSmoothAveragePhaseCoordEquiv.toContinuousLinearMap

private def hpiSmoothAverageMomentumInjection {d : ℕ} :
    GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  hpiSmoothAveragePhaseCoordEquiv.symm.toContinuousLinearMap.comp
    ((0 : GKEK.Pos d →L[ℝ] GKEK.Pos d).prod
      (1 : GKEK.Pos d →L[ℝ] GKEK.Pos d))

private theorem hpiSmoothAverageMomentumInjectionAdd {d : ℕ}
    (q p : GKEK.Pos d) :
    hpiSmoothAverageMomentumInjection p + GKEK.Phase.mk q 0 =
      GKEK.Phase.mk q p := by
  apply hpiSmoothAveragePhaseCoordEquiv.injective
  simp [hpiSmoothAverageMomentumInjection, hpiSmoothAveragePhaseCoordEquiv,
    GKEK.Phase.mk, WithLp.ofLp_add]

private theorem hpiSmoothAverageFDerivAffineCompApply {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : F → G) (L : E →L[ℝ] F) (a : F) (x v : E)
    (hg : DifferentiableAt ℝ g (L x + a)) :
    fderiv ℝ (fun u => g (L u + a)) x v =
      fderiv ℝ g (L x + a) (L v) := by
  have hA : HasFDerivAt (fun u : E => L u + a) L x :=
    (L.hasFDerivAt (x := x)).add_const a
  rw [show (fun u : E => g (L u + a)) = g ∘ (fun u => L u + a) by rfl,
    fderiv_comp x hg hA.differentiableAt, hA.fderiv]
  rfl

private theorem hpiSmoothAverageMomentumSliceFDeriv {d : ℕ}
    (J : ℝ × GKEK.Phase d → GKEK.Pos d)
    (z : ℝ × GKEK.Phase d) (i : Fin d)
    (hJ : DifferentiableAt ℝ J z) :
    fderiv ℝ (fun p : GKEK.Pos d =>
      (J (z.1, GKEK.Phase.mk z.2.q p)).ofLp i) z.2.p
        (EuclideanSpace.single i 1) =
      (fderiv ℝ J z (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))).ofLp i := by
  let L : GKEK.Pos d →L[ℝ] ℝ × GKEK.Phase d :=
    (0 : GKEK.Pos d →L[ℝ] ℝ).prod hpiSmoothAverageMomentumInjection
  let a : ℝ × GKEK.Phase d := (z.1, GKEK.Phase.mk z.2.q 0)
  have hmap (p : GKEK.Pos d) : L p + a = (z.1, GKEK.Phase.mk z.2.q p) := by
    ext
    · simp [L, a]
    · change hpiSmoothAverageMomentumInjection p + GKEK.Phase.mk z.2.q 0 = _
      exact hpiSmoothAverageMomentumInjectionAdd z.2.q p
  have hphase : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
    apply WithLp.ofLp_injective 2
    rfl
  have hpoint : L z.2.p + a = z := by rw [hmap, hphase]
  let g : ℝ × GKEK.Phase d → ℝ := fun x => (J x).ofLp i
  have hg : DifferentiableAt ℝ g z := by
    have hproj : DifferentiableAt ℝ (fun y : GKEK.Pos d => y.ofLp i) (J z) := by
      fun_prop
    exact hproj.comp z hJ
  have hslice :
      (fun p : GKEK.Pos d => (J (z.1, GKEK.Phase.mk z.2.q p)).ofLp i) =
        fun p => g (L p + a) := by
    funext p
    rw [hmap]
  rw [hslice]
  rw [hpiSmoothAverageFDerivAffineCompApply g L a z.2.p
    (EuclideanSpace.single i 1) (by rw [hpoint]; exact hg)]
  rw [hpoint]
  have hL : L (EuclideanSpace.single i 1) =
      (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
    apply Prod.ext
    · simp [L]
    · apply hpiSmoothAveragePhaseCoordEquiv.injective
      simp [L, hpiSmoothAverageMomentumInjection, hpiSmoothAveragePhaseCoordEquiv,
        GKEK.Phase.mk]
  rw [hL]
  let eval_i : GKEK.Pos d →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hcomponent : fderiv ℝ g z (0, GKEK.Phase.mk 0
      (EuclideanSpace.single i 1)) =
      (fderiv ℝ J z (0, GKEK.Phase.mk 0
        (EuclideanSpace.single i 1))).ofLp i := by
    change fderiv ℝ (eval_i ∘ J) z
      (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) = _
    rw [ContinuousLinearMap.fderiv_comp_left (g := eval_i) hJ]
    simp [eval_i, EuclideanSpace.proj, PiLp.proj_apply]
  change fderiv ℝ g z (0, GKEK.Phase.mk 0
    (EuclideanSpace.single i 1)) = _
  exact hcomponent

private def hpiSmoothAverageTraceDirection {d : ℕ} (i : Fin d) :
    ℝ × GKEK.Phase d :=
  (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))

private def hpiSmoothAverageTraceTerm {d : ℕ} (i : Fin d) :
    (ℝ × GKEK.Phase d →L[ℝ] GKEK.Pos d) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap.comp
    ((ContinuousLinearMap.apply ℝ (E' := ℝ × GKEK.Phase d) (GKEK.Pos d))
      (hpiSmoothAverageTraceDirection i))

private def hpiSmoothAverageTrace {d : ℕ} :
    (ℝ × GKEK.Phase d →L[ℝ] GKEK.Pos d) →L[ℝ] ℝ :=
  ∑ i : Fin d, hpiSmoothAverageTraceTerm i

private theorem hpiSmoothAverageTraceApply {d : ℕ}
    (L : ℝ × GKEK.Phase d →L[ℝ] GKEK.Pos d) :
    hpiSmoothAverageTrace L =
      ∑ i : Fin d, (L (hpiSmoothAverageTraceDirection i)).ofLp i := by
  simp [hpiSmoothAverageTrace, hpiSmoothAverageTraceTerm,
    hpiSmoothAverageTraceDirection]

private theorem hpiSmoothAverageDivContinuousOn {d : ℕ}
    (J : ℝ × GKEK.Phase d → GKEK.Pos d)
    (V : Set (ℝ × GKEK.Phase d)) (hV : IsOpen V)
    (hJ : ContDiffOn ℝ 1 J V) (K : Set (ℝ × GKEK.Phase d))
    (hK : K ⊆ V) :
    ContinuousOn (fun z => ∑ i : Fin d,
      fderiv ℝ (fun p : GKEK.Pos d => J (z.1, GKEK.Phase.mk z.2.q p) i)
        z.2.p (EuclideanSpace.single i 1)) K := by
  let divJ : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∑ i : Fin d, fderiv ℝ (fun p : GKEK.Pos d =>
      J (z.1, GKEK.Phase.mk z.2.q p) i) z.2.p (EuclideanSpace.single i 1)
  have hfd : ContinuousOn (fun z => fderiv ℝ J z) V :=
    hJ.continuousOn_fderiv_of_isOpen hV (by norm_num)
  have htrace : ContinuousOn (fun z => hpiSmoothAverageTrace (fderiv ℝ J z)) V :=
    (continuousOn_const : ContinuousOn
      (fun _ : ℝ × GKEK.Phase d => hpiSmoothAverageTrace (d := d)) V).clm_apply hfd
  have hdivEq (z : ℝ × GKEK.Phase d) (hz : z ∈ V) :
      divJ z = hpiSmoothAverageTrace (fderiv ℝ J z) := by
    rw [hpiSmoothAverageTraceApply]
    apply Finset.sum_congr rfl
    intro i hi
    exact hpiSmoothAverageMomentumSliceFDeriv J z i
      ((hJ.differentiableOn (by norm_num) z hz).differentiableAt (hV.mem_nhds hz))
  have hdiv : ContinuousOn divJ K := by
    apply (htrace.mono hK).congr
    intro z hz
    exact hdivEq z (hK hz)
  simpa [divJ] using hdiv

private theorem hpiSmoothAveragePhaseMkContinuous {d : ℕ} :
    Continuous (fun yw : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk yw.1 yw.2) := by
  change Continuous (WithLp.toLp (2 : ENNReal))
  exact WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)

private theorem hpiSmoothAveragePhaseMeasurePreserving {d : ℕ} :
    MeasurePreserving (fun z : GKEK.Pos d × GKEK.Pos d =>
      GKEK.Phase.mk z.1 z.2) (volume.prod volume) (volume : Measure (GKEK.Phase d)) := by
  simpa [GKEK.Phase.mk, Measure.volume_eq_prod] using
    (WithLp.volume_preserving_toLp (GKEK.Pos d) (GKEK.Pos d))

private theorem hpiSmoothAverageCoordMeasurePreserving {d : ℕ} :
    MeasurePreserving (hpiSmoothAverageCoord (d := d))
      (volume : Measure (ℝ × (GKEK.Pos d × GKEK.Pos d)))
      (volume : Measure (ℝ × GKEK.Phase d)) := by
  have hprod : MeasurePreserving (hpiSmoothAverageCoord (d := d))
      ((volume : Measure ℝ).prod (volume : Measure (GKEK.Pos d × GKEK.Pos d)))
      ((volume : Measure ℝ).prod (volume : Measure (GKEK.Phase d))) := by
    exact (MeasurePreserving.id (volume : Measure ℝ)).prod
      hpiSmoothAveragePhaseMeasurePreserving
  simpa only [Measure.volume_eq_prod] using hprod

private theorem hpiSmoothAverageCoordContinuous {d : ℕ} :
    Continuous (hpiSmoothAverageCoord (d := d)) := by
  change Continuous (fun z : ℝ × (GKEK.Pos d × GKEK.Pos d) =>
    (z.1, WithLp.toLp (2 : ENNReal) z.2))
  exact continuous_fst.prodMk <| (WithLp.prod_continuous_toLp 2
    (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd

private theorem hpiSmoothAverageCoordMeasurableEmbedding {d : ℕ} :
    MeasurableEmbedding (hpiSmoothAverageCoord (d := d)) := by
  apply Continuous.measurableEmbedding
  · exact hpiSmoothAverageCoordContinuous
  · intro a b hab
    change (a.1, GKEK.Phase.mk a.2.1 a.2.2) =
      (b.1, GKEK.Phase.mk b.2.1 b.2.2) at hab
    have ht : a.1 = b.1 := congrArg (fun z : ℝ × GKEK.Phase d => z.1) hab
    have hp : GKEK.Phase.mk a.2.1 a.2.2 = GKEK.Phase.mk b.2.1 b.2.2 :=
      congrArg Prod.snd hab
    have hq : a.2.1 = b.2.1 := by
      simpa [GKEK.Phase.mk, GKEK.Phase.q] using congrArg GKEK.Phase.q hp
    have hw : a.2.2 = b.2.2 := by
      simpa [GKEK.Phase.mk, GKEK.Phase.p] using congrArg GKEK.Phase.p hp
    exact Prod.ext ht (Prod.ext hq hw)

private theorem hpiSmoothAverageSetIntegralCoord {d : ℕ}
    (s : Set (ℝ × GKEK.Phase d)) (f : ℝ × GKEK.Phase d → ℝ) :
    (∫ z in s, f z ∂(volume : Measure (ℝ × GKEK.Phase d))) =
      ∫ a in hpiSmoothAverageCoord ⁻¹' s,
        f (hpiSmoothAverageCoord a) ∂(volume : Measure (ℝ × (GKEK.Pos d × GKEK.Pos d))) := by
  symm
  exact (hpiSmoothAverageCoordMeasurePreserving.setIntegral_preimage_emb
    hpiSmoothAverageCoordMeasurableEmbedding f s)

private theorem hpiSmoothAveragePastCoords {d : ℕ} :
    hpiSmoothAverageCoord ⁻¹'
        GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (-2, GKEK.Phase.mk 0 0) =
      Set.Ioc (-3 : ℝ) (-2) ×ˢ
        (Metric.ball (0 : GKEK.Pos d) 1 ×ˢ Metric.ball (0 : GKEK.Pos d) 1) := by
  ext z
  rcases z with ⟨t, xw⟩
  rcases xw with ⟨x, w⟩
  simp only [Set.mem_preimage, hpiSmoothAverageCoord,
    GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
    WithLp.ofLp_toLp, Set.mem_prod, Set.mem_Ioc, Metric.mem_ball,
    dist_zero_right, one_pow, sub_zero, smul_zero]
  norm_num
  constructor
  · rintro ⟨ht, ht₂, hx, hw⟩
    exact ⟨⟨ht, ht₂⟩, hx, hw⟩
  · rintro ⟨⟨ht, ht₂⟩, hx, hw⟩
    exact ⟨ht, ht₂, hx, hw⟩

private theorem hpiSmoothAveragePastFinite {d : ℕ} :
    volume (GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (-2, GKEK.Phase.mk 0 0)) < (⊤ : ENNReal) := by
  have hsub : GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (-2, GKEK.Phase.mk 0 0) ⊆ Metric.closedBall (0 : ℝ × GKEK.Phase d) 4 := by
    intro z hz
    simp only [GKEK.kineticCylinder] at hz
    rcases hz with ⟨ht₀, ht₁, hx, hv⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    apply max_le_iff.mpr
    constructor
    · rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith
    · have hphase : ‖z.2‖ ^ 2 = ‖z.2.q‖ ^ 2 + ‖z.2.p‖ ^ 2 := by
        simpa [GKEK.Phase.q, GKEK.Phase.p] using WithLp.prod_norm_sq_eq_of_L2 z.2
      have hq : ‖z.2.q‖ < 1 := by
        simpa [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hx
      have hp : ‖z.2.p‖ < 1 := by
        simpa [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hv
      have hq2 : ‖z.2.q‖ ^ 2 < 1 := by
        nlinarith [mul_pos (sub_pos.mpr hq) (show 0 < 1 + ‖z.2.q‖ by positivity)]
      have hp2 : ‖z.2.p‖ ^ 2 < 1 := by
        nlinarith [mul_pos (sub_pos.mpr hp) (show 0 < 1 + ‖z.2.p‖ by positivity)]
      have hphase' : ‖z.2‖ < 2 := by
        nlinarith [hphase, hq2, hp2, sq_nonneg (‖z.2‖ - 2)]
      exact hphase'.le.trans (by norm_num)
  exact (measure_mono hsub).trans_lt
    (isCompact_closedBall (0 : ℝ × GKEK.Phase d) 4).measure_lt_top

private theorem hpiSmoothAveragePastPositive {d : ℕ} :
    0 < volume (GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (-2, GKEK.Phase.mk 0 0)) := by
  let c : ℝ × GKEK.Phase d := (-5 / 2, GKEK.Phase.mk 0 0)
  have hball : Metric.ball c (1 / 4 : ℝ) ⊆
      GKEK.kineticCylinder (d := d) 1 (by norm_num) (-2, GKEK.Phase.mk 0 0) := by
    intro z hz
    have hz' : max ‖(z - c).1‖ ‖(z - c).2‖ < 1 / 4 := by
      simpa [Metric.mem_ball, dist_eq_norm, Prod.norm_def] using hz
    have ht₀ : |z.1 - c.1| < 1 / 4 := by
      simpa [Real.norm_eq_abs] using (le_max_left _ _).trans_lt hz'
    have ht : |z.1 + 5 / 2| < 1 / 4 := by
      calc
        |z.1 + 5 / 2| = |z.1 - c.1| := by congr 1; dsimp [c]; ring
        _ < 1 / 4 := ht₀
    have hv₀ : ‖z.2 - c.2‖ < 1 / 4 := (le_max_right _ _).trans_lt hz'
    have hc₂ : c.2 = 0 := by
      apply WithLp.ofLp_injective 2
      simp [c, GKEK.Phase.mk]
    have hv : ‖z.2‖ < 1 / 4 := by simpa [hc₂] using hv₀
    have hv' : ‖z.2‖ < 1 := by linarith
    simp only [GKEK.kineticCylinder, GKEK.Phase.q, WithLp.ofLp_fst,
      GKEK.Phase.mk, sub_zero, sub_neg_eq_add, GKEK.Phase.p, smul_zero,
      WithLp.ofLp_snd, Set.mem_ofPred_eq, one_pow]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have htl := (abs_lt.mp ht).1
      nlinarith
    · have htu := (abs_lt.mp ht).2
      nlinarith
    · exact (WithLp.norm_fst_le (p := 2) (α := GKEK.Pos d)
        (β := GKEK.Pos d) z.2).trans_lt hv'
    · exact (WithLp.norm_snd_le (p := 2) (α := GKEK.Pos d)
        (β := GKEK.Pos d) z.2).trans_lt hv'
  exact Metric.measure_ball_pos volume c (by norm_num) |>.trans_le (measure_mono hball)

private theorem hpiSmoothAverageRegionOpen {d : ℕ} (η : ℝ) :
    IsOpen {z : ℝ × GKEK.Phase d |
      -4 < z.1 ∧ z.1 < -η / 2 ∧ ‖z.2.q‖ < 12 ∧ ‖z.2.p‖ < 4} := by
  have hq' : Continuous (fun z : ℝ × GKEK.Phase d =>
      ‖hpiSmoothAveragePhaseQCLM z.2‖) := by fun_prop
  have hp' : Continuous (fun z : ℝ × GKEK.Phase d =>
      ‖hpiSmoothAveragePhasePCLM z.2‖) := by fun_prop
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.q‖) := by
    apply hq'.congr
    intro z
    simp [hpiSmoothAveragePhaseQCLM, hpiSmoothAveragePhaseCoordEquiv, GKEK.Phase.q]
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.p‖) := by
    apply hp'.congr
    intro z
    simp [hpiSmoothAveragePhasePCLM, hpiSmoothAveragePhaseCoordEquiv, GKEK.Phase.p]
  change IsOpen ({z : ℝ × GKEK.Phase d | z.1 ∈ Set.Ioi (-4)} ∩
    ({z | z.1 ∈ Set.Iio (-η / 2)} ∩
      ({z | ‖z.2.q‖ ∈ Set.Iio 12} ∩ {z | ‖z.2.p‖ ∈ Set.Iio 4})))
  exact (isOpen_Ioi.preimage continuous_fst).inter
    ((isOpen_Iio.preimage continuous_fst).inter
      ((isOpen_Iio.preimage hq).inter (isOpen_Iio.preimage hp)))

private theorem hpiSmoothAverageSupportClosed {d : ℕ} (ϕ : GKEK.Phase d → ℝ)
    (hsupp : Function.support ϕ ⊆
      {y : GKEK.Phase d | ‖y.q‖ < 1 ∧ ‖y.p‖ < 1}) :
    tsupport ϕ ⊆ {y : GKEK.Phase d | ‖y.q‖ ≤ 1 ∧ ‖y.p‖ ≤ 1} := by
  have hq' : Continuous (fun y : GKEK.Phase d =>
      ‖hpiSmoothAveragePhaseQCLM y‖) := by fun_prop
  have hp' : Continuous (fun y : GKEK.Phase d =>
      ‖hpiSmoothAveragePhasePCLM y‖) := by fun_prop
  have hq : Continuous (fun y : GKEK.Phase d => ‖y.q‖) := by
    apply hq'.congr
    intro y
    simp [hpiSmoothAveragePhaseQCLM, hpiSmoothAveragePhaseCoordEquiv, GKEK.Phase.q]
  have hp : Continuous (fun y : GKEK.Phase d => ‖y.p‖) := by
    apply hp'.congr
    intro y
    simp [hpiSmoothAveragePhasePCLM, hpiSmoothAveragePhaseCoordEquiv, GKEK.Phase.p]
  have hclosed : IsClosed {y : GKEK.Phase d | ‖y.q‖ ≤ 1 ∧ ‖y.p‖ ≤ 1} := by
    exact (isClosed_le hq continuous_const).inter (isClosed_le hp continuous_const)
  have hsub : Function.support ϕ ⊆
      {y : GKEK.Phase d | ‖y.q‖ ≤ 1 ∧ ‖y.p‖ ≤ 1} := by
    intro y hy
    rcases hsupp hy with ⟨hq1, hp1⟩
    exact ⟨hq1.le, hp1.le⟩
  intro y hy
  have hycl : y ∈ closure (Function.support ϕ) := by
    simpa [tsupport] using hy
  have hclosure : closure (Function.support ϕ) ⊆
      {y : GKEK.Phase d | ‖y.q‖ ≤ 1 ∧ ‖y.p‖ ≤ 1} :=
    closure_minimal hsub hclosed
  exact hclosure hycl

private theorem hpiSmoothAverageJ1Bound {d : ℕ}
    (ε η : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η)
    (u : ℝ × GKEK.Phase d → ℝ) (ϕ : GKEK.Phase d → ℝ)
    (hϕsmooth : ContDiff ℝ ∞ ϕ)
    (hϕrange : ∀ y, 0 ≤ ϕ y ∧ ϕ y ≤ 1)
    (hu : ContDiffOn ℝ 1 u
      {z : ℝ × GKEK.Phase d |
        -4 < z.1 ∧ z.1 < -η / 2 ∧ ‖z.2.q‖ < 12 ∧ ‖z.2.p‖ < 4})
    (z : ℝ × GKEK.Phase d)
    (hz : z ∈ GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)) (hzη : z.1 ≤ -η) :
    ∫ z' in GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (-2, GKEK.Phase.mk 0 0),
      |u z - u (z.1, GKEK.Phase.mk (z.2.q + ε • z'.2.p) z.2.p)| *
        ϕ z'.2 ∂volume ≤
      (volume (Metric.ball (0 : GKEK.Pos d) 1)).toReal *
        ∫ w in Metric.ball (0 : GKEK.Pos d) 1,
          |u (z.1, GKEK.Phase.mk (z.2.q + ε • w) z.2.p) - u z| ∂volume := by
  classical
  let V : Set (ℝ × GKEK.Phase d) :=
    {z | -4 < z.1 ∧ z.1 < -η / 2 ∧ ‖z.2.q‖ < 12 ∧ ‖z.2.p‖ < 4}
  let B : Set (GKEK.Pos d) := Metric.ball 0 1
  let Bc : Set (GKEK.Pos d) := Metric.closedBall 0 1
  let T : Set ℝ := Set.Ioc (-3 : ℝ) (-2)
  let Tc : Set ℝ := Set.Icc (-3 : ℝ) (-2)
  let P : Set (ℝ × (GKEK.Pos d × GKEK.Pos d)) := T ×ˢ (B ×ˢ B)
  let Pc : Set (ℝ × (GKEK.Pos d × GKEK.Pos d)) := Tc ×ˢ (Bc ×ˢ Bc)
  let μT : Measure ℝ := volume.restrict T
  let μB : Measure (GKEK.Pos d) := volume.restrict B
  let μBB : Measure (GKEK.Pos d × GKEK.Pos d) :=
    (volume : Measure (GKEK.Pos d × GKEK.Pos d)).restrict (B ×ˢ B)
  let μP : Measure (ℝ × (GKEK.Pos d × GKEK.Pos d)) := volume.restrict P
  let arg : ℝ × (GKEK.Pos d × GKEK.Pos d) → ℝ × GKEK.Phase d := fun a =>
    (z.1, GKEK.Phase.mk (z.2.q + ε • a.2.2) z.2.p)
  let F : ℝ × (GKEK.Pos d × GKEK.Pos d) → ℝ := fun a =>
    |u z - u (arg a)| * ϕ (GKEK.Phase.mk a.2.1 a.2.2)
  let H : ℝ × (GKEK.Pos d × GKEK.Pos d) → ℝ := fun a => |u z - u (arg a)|
  let g : GKEK.Pos d → ℝ := fun w =>
    |u z - u (z.1, GKEK.Phase.mk (z.2.q + ε • w) z.2.p)|
  have hzparts := hz
  simp only [GKEK.kineticCylinder] at hzparts
  rcases hzparts with ⟨hzt₀, hzt₁, hzq, hzp⟩
  have hzV : z ∈ V := by
    refine ⟨by linarith, ?_, ?_, ?_⟩
    · linarith [hzη, hη]
    · exact lt_trans (by simpa [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hzq)
        (by norm_num)
    · exact lt_trans (by simpa [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hzp)
        (by norm_num)
  have hVopen : IsOpen V := by
    have hq' : Continuous (fun z : ℝ × GKEK.Phase d =>
        ‖hpiSmoothAveragePhaseQCLM z.2‖) := by fun_prop
    have hp' : Continuous (fun z : ℝ × GKEK.Phase d =>
        ‖hpiSmoothAveragePhasePCLM z.2‖) := by fun_prop
    have hq : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.q‖) := by
      apply hq'.congr
      intro z
      simp [hpiSmoothAveragePhaseQCLM, hpiSmoothAveragePhaseCoordEquiv, GKEK.Phase.q]
    have hp : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.p‖) := by
      apply hp'.congr
      intro z
      simp [hpiSmoothAveragePhasePCLM, hpiSmoothAveragePhaseCoordEquiv, GKEK.Phase.p]
    change IsOpen ({z : ℝ × GKEK.Phase d | z.1 ∈ Set.Ioi (-4)} ∩
      ({z | z.1 ∈ Set.Iio (-η / 2)} ∩
        ({z | ‖z.2.q‖ ∈ Set.Iio 12} ∩ {z | ‖z.2.p‖ ∈ Set.Iio 4})))
    exact (isOpen_Ioi.preimage continuous_fst).inter
      ((isOpen_Iio.preimage continuous_fst).inter
        ((isOpen_Iio.preimage hq).inter (isOpen_Iio.preimage hp)))
  have hBallNorm {w : GKEK.Pos d} (hw : w ∈ Bc) : ‖w‖ ≤ 1 := by
    simpa [Bc, Metric.mem_closedBall, dist_zero_right] using hw
  have hShiftV {w : GKEK.Pos d} (hw : w ∈ Bc) :
      (z.1, GKEK.Phase.mk (z.2.q + ε • w) z.2.p) ∈ V := by
    have hwNorm : ‖ε • w‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      calc
        ε * ‖w‖ ≤ ε * 1 := mul_le_mul_of_nonneg_left (hBallNorm hw) hε.le
        _ < 1 := by simpa using hε1
    have hq' : ‖z.2.q + ε • w‖ < 2 :=
      calc
        ‖z.2.q + ε • w‖ ≤ ‖z.2.q‖ + ‖ε • w‖ := norm_add_le _ _
        _ < 2 := by
          have hzq' : ‖z.2.q‖ < 1 := by
            simpa [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hzq
          linarith
    refine ⟨by linarith, ?_, ?_, ?_⟩
    · linarith [hzη, hη]
    · exact lt_trans hq' (by norm_num)
    · exact lt_trans (by simpa [GKEK.Phase.q, GKEK.Phase.p,
      GKEK.Phase.mk] using hzp) (by norm_num)
  have hPcCompact : IsCompact Pc :=
    isCompact_Icc.prod
      ((isCompact_closedBall (0 : GKEK.Pos d) 1).prod
        (isCompact_closedBall (0 : GKEK.Pos d) 1))
  have hPsub : P ⊆ Pc := by
    exact Set.prod_mono (Set.Ioc_subset_Icc_self)
      (Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall)
  have hArgCont : Continuous arg := by
    have hp : Continuous fun a : ℝ × (GKEK.Pos d × GKEK.Pos d) =>
        (z.2.q + ε • a.2.2, z.2.p) := by fun_prop
    change Continuous (fun a : ℝ × (GKEK.Pos d × GKEK.Pos d) =>
      (z.1, GKEK.Phase.mk (z.2.q + ε • a.2.2) z.2.p))
    exact continuous_const.prodMk (hpiSmoothAveragePhaseMkContinuous.comp hp)
  have hBBmeasure : μBB = μB.prod μB := by
    dsimp [μBB, μB, B]
    rw [Measure.volume_eq_prod (GKEK.Pos d) (GKEK.Pos d), Measure.prod_restrict]
  have hFcont : ContinuousOn F Pc := by
    have hArgV : Set.MapsTo arg Pc V := by
      intro a ha
      have hw : a.2.2 ∈ Bc := ha.2.2
      exact hShiftV hw
    have hucont : ContinuousOn u V := hu.continuousOn
    have huarg : ContinuousOn (fun a : ℝ × (GKEK.Pos d × GKEK.Pos d) =>
        u (arg a)) Pc := hucont.comp hArgCont.continuousOn hArgV
    have hPair : Continuous fun a : ℝ × (GKEK.Pos d × GKEK.Pos d) => (a.2.1, a.2.2) :=
      by fun_prop
    have hPhiArg : Continuous fun a : ℝ × (GKEK.Pos d × GKEK.Pos d) =>
        ϕ (GKEK.Phase.mk a.2.1 a.2.2) :=
      hϕsmooth.continuous.comp (hpiSmoothAveragePhaseMkContinuous.comp hPair)
    have hAbs : ContinuousOn (fun a => |u z - u (arg a)|) Pc :=
      (continuousOn_const.sub huarg).abs
    change ContinuousOn (fun a => |u z - u (arg a)| *
      ϕ (GKEK.Phase.mk a.2.1 a.2.2)) Pc
    exact hAbs.mul
      (hPhiArg.continuousOn.mono (Set.subset_univ _))
  have hHcont : ContinuousOn H Pc := by
    have hArgV : Set.MapsTo arg Pc V := by
      intro a ha
      exact hShiftV ha.2.2
    have huarg : ContinuousOn (fun a : ℝ × (GKEK.Pos d × GKEK.Pos d) =>
        u (arg a)) Pc := hu.continuousOn.comp hArgCont.continuousOn hArgV
    change ContinuousOn (fun a => |u z - u (arg a)|) Pc
    exact (continuousOn_const.sub huarg).abs
  have hFbox : IntegrableOn F Pc volume := hFcont.integrableOn_compact hPcCompact
  have hHbox : IntegrableOn H Pc volume := hHcont.integrableOn_compact hPcCompact
  have hFint : Integrable F μP := by
    change IntegrableOn F P volume
    exact hFbox.mono_set hPsub
  have hHint : Integrable H μP := by
    change IntegrableOn H P volume
    exact hHbox.mono_set hPsub
  have hPmeasure : μP = μT.prod μBB := by
    dsimp [μP, P, μT, μBB]
    calc
      _ = ((volume : Measure ℝ).prod
          (volume : Measure (GKEK.Pos d × GKEK.Pos d))).restrict
            (T ×ˢ (B ×ˢ B)) := by rw [Measure.volume_eq_prod]
      _ = (volume.restrict T).prod
          ((volume : Measure (GKEK.Pos d × GKEK.Pos d)).restrict (B ×ˢ B)) := by
        rw [Measure.prod_restrict]
  rw [hBBmeasure] at hPmeasure
  have hFprod : Integrable F (μT.prod (μB.prod μB)) := by
    rw [← hPmeasure]
    exact hFint
  have hHprod : Integrable H (μT.prod (μB.prod μB)) := by
    rw [← hPmeasure]
    exact hHint
  have hPmeas : MeasurableSet P := by
    dsimp [P, T, B]
    exact measurableSet_Ioc.prod
      (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)
  have hmono : (∫ a, F a ∂μP) ≤ ∫ a, H a ∂μP := by
    apply integral_mono_ae hFint hHint
    filter_upwards [ae_restrict_mem hPmeas] with a ha
    have hrange := hϕrange (GKEK.Phase.mk a.2.1 a.2.2)
    dsimp [F, H]
    exact mul_le_of_le_one_right (abs_nonneg _) hrange.2
  have hFcoord :
      (∫ z' in GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (-2, GKEK.Phase.mk 0 0),
        |u z - u (z.1, GKEK.Phase.mk (z.2.q + ε • z'.2.p) z.2.p)| *
          ϕ z'.2 ∂volume) = ∫ a, F a ∂μP := by
    rw [hpiSmoothAverageSetIntegralCoord]
    rw [hpiSmoothAveragePastCoords]
    change (∫ a in P, F a ∂volume) = ∫ a, F a ∂μP
    rfl
  have hHcoord :
      (∫ a, H a ∂μP) =
        (volume B).toReal * ∫ w in B, g w ∂volume := by
    rw [hPmeasure]
    calc
      (∫ a, H a ∂(μT.prod (μB.prod μB))) =
          ∫ t, ∫ yw, H (t, yw) ∂(μB.prod μB) ∂μT := integral_prod H hHprod
      _ = ∫ t, ∫ y, ∫ w, g w ∂μB ∂μB ∂μT := by
        apply integral_congr_ae
        filter_upwards [hHprod.prod_right_ae] with t ht
        rw [integral_prod (fun yw : GKEK.Pos d × GKEK.Pos d => H (t, yw)) ht]
      _ = (volume B).toReal * ∫ w in B, g w ∂volume := by
        simp [μT, μB, B, T, g, Measure.real]
        norm_num
  rw [hFcoord]
  calc
    (∫ a, F a ∂μP) ≤ ∫ a, H a ∂μP := hmono
    _ = (volume B).toReal * ∫ w in B, g w ∂volume := hHcoord
    _ = _ := by simp [B, g, abs_sub_comm]

end
end GKEK.Internal.Regularity



namespace GKEK.Internal.Regularity

set_option maxHeartbeats 800000 in
-- The frozen target has a long dependent binder list, and the proof checks compact product
-- integrability for several trajectory averages; 800000 avoids repeated normalization timeouts.
/-- Weighted smooth-average estimate for a step in the proof of the kinetic Poincaré inequality with
error. -/
theorem hpi_smooth_weighted_average {d : ℕ} :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ε η Cϕ : ℝ), 0 < ε → ε < 1 → 0 < η → η < 1 → 0 < Cϕ →
        ∀ (u : ℝ × GKEK.Phase d → ℝ)
          (J : ℝ × GKEK.Phase d → GKEK.Pos d)
          (b m : ℝ × GKEK.Phase d → ℝ) (ϕ : GKEK.Phase d → ℝ)
          (hϕsmooth : ContDiff ℝ ∞ ϕ) (hϕc : HasCompactSupport ϕ)
          (hϕsupp : Function.support ϕ ⊆
            {y : GKEK.Phase d | ‖y.q‖ < 1 ∧ ‖y.p‖ < 1})
          (hϕrange : ∀ y, 0 ≤ ϕ y ∧ ϕ y ≤ 1)
          (hϕsymm : ∀ y w : GKEK.Pos d,
            ϕ (GKEK.Phase.mk y w) = ϕ (GKEK.Phase.mk w y))
          (hϕgrad : ∀ y, ‖fderiv ℝ ϕ y‖ ≤ Cϕ / ε),
          let E : Set (ℝ × GKEK.Phase d) :=
            GKEK.kineticCylinder (d := d) 1 (by norm_num)
              (0, GKEK.Phase.mk 0 0) ∩ {z | z.1 ≤ -η}
          let Qpast : Set (ℝ × GKEK.Phase d) :=
            GKEK.kineticCylinder (d := d) 1 (by norm_num)
              (-2, GKEK.Phase.mk 0 0)
          let V : Set (ℝ × GKEK.Phase d) :=
            {z : ℝ × GKEK.Phase d |
              -4 < z.1 ∧ z.1 < -η / 2 ∧ ‖z.2.q‖ < 12 ∧ ‖z.2.p‖ < 4}
          let B₁ : Set (GKEK.Pos d) := Metric.ball 0 1
          ContDiffOn ℝ 1 u V → ContDiffOn ℝ 1 J V → ContinuousOn b V →
            (∀ z, 0 ≤ m z) →
            (∀ z ∈ V, GKEK.kineticTransport u z =
              (∑ i : Fin d,
                fderiv ℝ (fun p : GKEK.Pos d =>
                  J (z.1, GKEK.Phase.mk z.2.q p) i) z.2.p
                    (EuclideanSpace.single i 1)) + b z - m z) →
            IntegrableOn (fun z => ‖GKEK.gradP u z‖) V volume →
            IntegrableOn (fun z => ‖J z‖) V volume →
            IntegrableOn (fun z => |b z|) V volume →
            (∫ z in E,
              max ((∫ z' in Qpast, (u z - u z') * ϕ z'.2 ∂volume) /
                (volume Qpast).toReal) 0 ∂volume) ≤
              C * ((∫ z in E, ∫ w in B₁,
                |u (z.1, GKEK.Phase.mk (z.2.q + ε • w) z.2.p) - u z| ∂volume
                  ∂volume) +
                (∫ z in V, ‖GKEK.gradP u z‖ ∂volume) +
                (∫ z in V, |b z| ∂volume) +
                Cϕ * ε ^ (-((d : ℝ) + 2)) * ∫ z in V, ‖J z‖ ∂volume) := by
  classical
  obtain ⟨Cvel, hCvel, hVelocity⟩ := hpiVelocityDriftBound (d := d)
  obtain ⟨Cdiv, hCdiv, hDivergence⟩ := hpi_past_divergence_integral_bound (d := d)
  let B₁ : Set (GKEK.Pos d) := Metric.ball 0 1
  let Qpast : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 1 (by norm_num) (-2, GKEK.Phase.mk 0 0)
  let M : ℝ := (volume Qpast).toReal
  have hPastPos : 0 < volume Qpast := by
    exact hpiSmoothAveragePastPositive
  have hPastFin : volume Qpast < (⊤ : ENNReal) := by
    exact hpiSmoothAveragePastFinite
  have hMpos : 0 < M := by
    dsimp [M]
    exact ENNReal.toReal_pos hPastPos.ne' hPastFin.ne
  let ballMass : ℝ := (volume B₁).toReal
  have hBallMassPos : 0 < ballMass := by
    dsimp [ballMass, B₁]
    have hp : 0 < volume (Metric.ball (0 : GKEK.Pos d) 1) :=
      Metric.measure_ball_pos volume 0 (by norm_num)
    have hf : volume (Metric.ball (0 : GKEK.Pos d) 1) < (⊤ : ENNReal) := by
      calc
        volume (Metric.ball (0 : GKEK.Pos d) 1) ≤
            volume (Metric.closedBall (0 : GKEK.Pos d) 1) :=
          measure_mono Metric.ball_subset_closedBall
        _ < ⊤ := (isCompact_closedBall (0 : GKEK.Pos d) 1).measure_lt_top
    exact ENNReal.toReal_pos hp.ne' hf.ne
  let C : ℝ := 1 + ballMass / M + Cvel / M + Cdiv / M
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro ε η Cϕ hε hε1 hη hη1 hCϕ u J b m ϕ hϕsmooth hϕc hϕsupp
    hϕrange hϕsymm hϕgrad
  dsimp only
  intro hu hJ hb hm htransport hgradInt hJInt hbInt
  let E : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) ∩ {z | z.1 ≤ -η}
  let V : Set (ℝ × GKEK.Phase d) :=
    {z | -4 < z.1 ∧ z.1 < -η / 2 ∧ ‖z.2.q‖ < 12 ∧ ‖z.2.p‖ < 4}
  let K : Set (ℝ × GKEK.Phase d) :=
    {z | -3 ≤ z.1 ∧ z.1 ≤ -η ∧ ‖z.2.q‖ ≤ 4 ∧ ‖z.2.p‖ ≤ 3}
  have hVopen : IsOpen V := hpiSmoothAverageRegionOpen η
  have hKsubset :
      K ⊆ V := by
    intro z hz
    rcases hz with ⟨ht₀, ht₁, hq, hp⟩
    refine ⟨by linarith, ?_, ?_, ?_⟩
    · linarith [ht₁, hη]
    · exact lt_of_le_of_lt hq (by norm_num)
    · exact lt_of_le_of_lt hp (by norm_num)
  have hq' : Continuous (fun z : ℝ × GKEK.Phase d =>
      ‖hpiSmoothAveragePhaseQCLM z.2‖) := by fun_prop
  have hp' : Continuous (fun z : ℝ × GKEK.Phase d =>
      ‖hpiSmoothAveragePhasePCLM z.2‖) := by fun_prop
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.q‖) := by
    apply hq'.congr
    intro z
    simp [hpiSmoothAveragePhaseQCLM, hpiSmoothAveragePhaseCoordEquiv, GKEK.Phase.q]
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.p‖) := by
    apply hp'.congr
    intro z
    simp [hpiSmoothAveragePhasePCLM, hpiSmoothAveragePhaseCoordEquiv, GKEK.Phase.p]
  have hKclosed : IsClosed K := by
    have hK_eq : K = {z : ℝ × GKEK.Phase d | -3 ≤ z.1} ∩
        ({z | z.1 ≤ -η} ∩ ({z | ‖z.2.q‖ ≤ 4} ∩ {z | ‖z.2.p‖ ≤ 3})) := by
      ext z
      simp [K]
    rw [hK_eq]
    apply IsClosed.inter
    · exact isClosed_le continuous_const continuous_fst
    · apply IsClosed.inter
      · exact isClosed_le continuous_fst continuous_const
      · exact (isClosed_le hq continuous_const).inter
          (isClosed_le hp continuous_const)
  have hKball : K ⊆ Metric.closedBall (0 : ℝ × GKEK.Phase d) 6 := by
    intro z hz
    rcases hz with ⟨ht₀, ht₁, hqz, hpz⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    apply max_le_iff.mpr
    constructor
    · rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hη]
    · have hphase : ‖z.2‖ ^ 2 = ‖z.2.q‖ ^ 2 + ‖z.2.p‖ ^ 2 := by
        simpa [GKEK.Phase.q, GKEK.Phase.p] using WithLp.prod_norm_sq_eq_of_L2 z.2
      have hqSq : ‖z.2.q‖ ^ 2 ≤ 16 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hqz)
          (add_nonneg (norm_nonneg (z.2.q) : 0 ≤ ‖z.2.q‖)
            (by norm_num : (0 : ℝ) ≤ 4))]
      have hpSq : ‖z.2.p‖ ^ 2 ≤ 9 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hpz)
          (add_nonneg (norm_nonneg (z.2.p) : 0 ≤ ‖z.2.p‖)
            (by norm_num : (0 : ℝ) ≤ 3))]
      have hphase' : ‖z.2‖ ≤ 5 := by
        nlinarith [hphase, hqSq, hpSq, sq_nonneg (‖z.2‖ - 5)]
      exact hphase'.trans (by norm_num)
  have hKcompact : IsCompact K :=
    (isCompact_closedBall (0 : ℝ × GKEK.Phase d) 6).of_isClosed_subset
      hKclosed hKball
  let K0 : Set (ℝ × GKEK.Phase d) :=
    {z | -1 ≤ z.1 ∧ z.1 ≤ -η ∧ ‖z.2.q‖ ≤ 1 ∧ ‖z.2.p‖ ≤ 1}
  let L : Set (ℝ × GKEK.Phase d) :=
    {z | -3 ≤ z.1 ∧ z.1 ≤ -2 ∧ ‖z.2.q‖ ≤ 1 ∧ ‖z.2.p‖ ≤ 1}
  have hK0closed : IsClosed K0 := by
    have hEq : K0 = {z : ℝ × GKEK.Phase d | -1 ≤ z.1} ∩
        ({z | z.1 ≤ -η} ∩ ({z | ‖z.2.q‖ ≤ 1} ∩ {z | ‖z.2.p‖ ≤ 1})) := by
      ext z
      simp [K0]
    rw [hEq]
    apply IsClosed.inter
    · exact isClosed_le continuous_const continuous_fst
    · apply IsClosed.inter
      · exact isClosed_le continuous_fst continuous_const
      · exact (isClosed_le hq continuous_const).inter
          (isClosed_le hp continuous_const)
  have hK0subsetV : K0 ⊆ V := by
    intro z hz
    apply hKsubset
    rcases hz with ⟨ht₀, ht₁, hqz, hpz⟩
    exact ⟨by linarith, ht₁, le_trans hqz (by norm_num),
      le_trans hpz (by norm_num)⟩
  have hLclosed : IsClosed L := by
    have hEq : L = {z : ℝ × GKEK.Phase d | -3 ≤ z.1} ∩
        ({z | z.1 ≤ -2} ∩ ({z | ‖z.2.q‖ ≤ 1} ∩ {z | ‖z.2.p‖ ≤ 1})) := by
      ext z
      simp [L]
    rw [hEq]
    apply IsClosed.inter
    · exact isClosed_le continuous_const continuous_fst
    · apply IsClosed.inter
      · exact isClosed_le continuous_fst continuous_const
      · exact (isClosed_le hq continuous_const).inter
          (isClosed_le hp continuous_const)
  have phaseNormLeTwo (z : ℝ × GKEK.Phase d)
      (hqz : ‖z.2.q‖ ≤ 1) (hpz : ‖z.2.p‖ ≤ 1) : ‖z.2‖ ≤ 2 := by
    have hphase : ‖z.2‖ ^ 2 = ‖z.2.q‖ ^ 2 + ‖z.2.p‖ ^ 2 := by
      simpa [GKEK.Phase.q, GKEK.Phase.p] using WithLp.prod_norm_sq_eq_of_L2 z.2
    have hqSq : ‖z.2.q‖ ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hqz)
        (add_nonneg (norm_nonneg z.2.q) (by norm_num : (0 : ℝ) ≤ 1))]
    have hpSq : ‖z.2.p‖ ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hpz)
        (add_nonneg (norm_nonneg z.2.p) (by norm_num : (0 : ℝ) ≤ 1))]
    nlinarith [hphase, hqSq, hpSq, sq_nonneg (‖z.2‖ - 2)]
  have hK0ball : K0 ⊆ Metric.closedBall (0 : ℝ × GKEK.Phase d) 4 := by
    intro z hz
    rcases hz with ⟨ht₀, ht₁, hqz, hpz⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    apply max_le_iff.mpr
    constructor
    · rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [ht₀, ht₁, hη]
    · exact (phaseNormLeTwo z hqz hpz).trans (by norm_num)
  have hLball : L ⊆ Metric.closedBall (0 : ℝ × GKEK.Phase d) 4 := by
    intro z hz
    rcases hz with ⟨ht₀, ht₁, hqz, hpz⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    apply max_le_iff.mpr
    constructor
    · rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [ht₀, ht₁]
    · exact (phaseNormLeTwo z hqz hpz).trans (by norm_num)
  have hK0compact : IsCompact K0 :=
    (isCompact_closedBall (0 : ℝ × GKEK.Phase d) 4).of_isClosed_subset
      hK0closed hK0ball
  have hLcompact : IsCompact L :=
    (isCompact_closedBall (0 : ℝ × GKEK.Phase d) 4).of_isClosed_subset
      hLclosed hLball
  have hEK0 : E ⊆ K0 := by
    intro z hz
    rcases hz with ⟨hz, hzη⟩
    have hz' : -1 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < 1 ∧ ‖z.2.p‖ < 1 := by
      simpa [GKEK.kineticCylinder, GKEK.Phase.mk, GKEK.Phase.q,
        GKEK.Phase.p] using hz
    rcases hz' with ⟨ht₀, _, hqz, hpz⟩
    exact ⟨by linarith, hzη, hqz.le, hpz.le⟩
  have hQpastL : Qpast ⊆ L := by
    intro z hz
    have hz' : -2 - 1 < z.1 ∧ z.1 ≤ -2 ∧ ‖z.2.q‖ < 1 ∧ ‖z.2.p‖ < 1 := by
      simpa [Qpast, GKEK.kineticCylinder, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p] using hz
    rcases hz' with ⟨ht₀, ht₁, hqz, hpz⟩
    exact ⟨by linarith, ht₁, hqz.le, hpz.le⟩
  have hϕtsupp := hpiSmoothAverageSupportClosed ϕ hϕsupp
  have hdivOut := hDivergence ε η Cϕ hε hε1 hη hη1 hCϕ J ϕ
    hϕsmooth hϕtsupp hϕsymm hϕgrad hJ hJInt
  have hvelOut := hVelocity ε η hε hε1.le hη hη1 u b V hVopen hu hb
    ϕ hϕsmooth hϕc hϕrange hϕsupp (by intro z hz; exact hz) hgradInt hbInt
  have hQpastMeas : MeasurableSet Qpast := by
    dsimp only [Qpast]
    simp only [GKEK.kineticCylinder, GKEK.Phase.mk, GKEK.Phase.q,
      GKEK.Phase.p, WithLp.ofLp_toLp, sub_zero, smul_zero]
    norm_num only [one_pow]
    exact (measurableSet_lt continuous_const.measurable continuous_fst.measurable).inter
      ((measurableSet_le continuous_fst.measurable continuous_const.measurable).inter
        ((measurableSet_lt hq.measurable measurable_const).inter
          (measurableSet_lt hp.measurable measurable_const)))
  have hQoneMeas : MeasurableSet
      (GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)) := by
    simp only [GKEK.kineticCylinder, GKEK.Phase.mk, GKEK.Phase.q,
      GKEK.Phase.p, WithLp.ofLp_toLp, sub_zero, smul_zero]
    norm_num only [one_pow]
    exact (measurableSet_lt continuous_const.measurable continuous_fst.measurable).inter
      ((measurableSet_le continuous_fst.measurable continuous_const.measurable).inter
        ((measurableSet_lt hq.measurable measurable_const).inter
          (measurableSet_lt hp.measurable measurable_const)))
  have hEmeas : MeasurableSet E := by
    dsimp [E]
    exact hQoneMeas.inter
      (measurableSet_le continuous_fst.measurable continuous_const.measurable)
  let B₁ : Set (GKEK.Pos d) := Metric.ball 0 1
  let μE : Measure (ℝ × GKEK.Phase d) := volume.restrict E
  let μQ : Measure (ℝ × GKEK.Phase d) := volume.restrict Qpast
  let μB : Measure (GKEK.Pos d) := volume.restrict B₁
  let μ : Measure ((ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d)) := μE.prod μQ
  have hEfinite : volume E < (⊤ : ENNReal) := by
    exact (measure_mono hEK0).trans_lt hK0compact.measure_lt_top
  -- The product-integrability lemmas below need this named local instance.
  set_option linter.style.haveILetI false in
    letI hpiSmoothAverageMeasureEFinite : IsFiniteMeasure μE := by
      constructor
      simpa [μE, Measure.restrict_apply hEmeas] using hEfinite
  have hBfinite : volume B₁ < (⊤ : ENNReal) := by
    simpa [B₁] using measure_ball_lt_top
  let X : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) → GKEK.Pos d :=
    fun z z' => z.2.q + ε • z'.2.p
  let W : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) → GKEK.Pos d :=
    fun z z' => (z.1 - z'.1)⁻¹ • (X z z' - z'.2.q)
  let A : ((ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d)) → ℝ :=
    fun a => |u (a.1.1, GKEK.Phase.mk (X a.1 a.2) a.1.2.p) -
        u (a.1.1, GKEK.Phase.mk (X a.1 a.2) (W a.1 a.2))| +
      |u (a.2.1, GKEK.Phase.mk a.2.2.q (W a.1 a.2)) - u a.2|
  let Db : ((ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d)) → ℝ :=
    fun a => ∫ τ in Set.Icc (0 : ℝ) 1,
      |b (a.2.1 + τ * (a.1.1 - a.2.1),
        GKEK.Phase.mk (a.2.2.q + τ • (X a.1 a.2 - a.2.2.q))
          (W a.1 a.2))| ∂(volume : Measure ℝ)
  obtain ⟨Cterm, hCterm, hTerms⟩ := hpi_velocity_terms_integrable_bound (d := d)
  have hTermsOut := hTerms ε η hε hε1.le hη hη1 u hu hgradInt
  obtain ⟨Cdrift, hCdrift, hDrift⟩ := hpi_drift_average_integrable_bound (d := d)
  have hDriftOut := hDrift ε η hε hε1.le hη hη1 b hb hbInt
  have hAInt : Integrable A μ := by
    simpa [A, μ, μE, μQ, E, Qpast, X, W] using hTermsOut.1
  have hDbInt : Integrable Db μ := by
    simpa [Db, μ, μE, μQ, E, Qpast, X, W] using hDriftOut.1
  let φpair : ((ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d)) → ℝ :=
    fun a => ϕ a.2.2
  have hφpairMeas : AEStronglyMeasurable φpair μ := by
    exact (hϕsmooth.continuous.measurable.comp
      (measurable_snd.comp measurable_snd)).aestronglyMeasurable
  have hφpairBound : ∀ᵐ a ∂μ, ‖φpair a‖ ≤ 1 := by
    filter_upwards with a
    have h := hϕrange a.2.2
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  have hAφInt : Integrable (fun a => A a * φpair a) μ :=
    hAInt.mul_bdd hφpairMeas hφpairBound
  have hDbφInt : Integrable (fun a => Db a * φpair a) μ :=
    hDbInt.mul_bdd hφpairMeas hφpairBound
  let P : ((ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d)) → ℝ :=
    fun a => (A a + 3 * Db a) * φpair a
  have hPInt : Integrable P μ := by
    have hEq : P = (fun a => A a * φpair a) +
        (fun a => 3 * (Db a * φpair a)) := by
      funext a
      dsimp [P]
      ring
    rw [hEq]
    exact hAφInt.add (hDbφInt.const_mul 3)
  have hPavgInt : Integrable (fun z => ∫ z', P (z, z') ∂μQ) μE := by
    simpa [μ] using hPInt.integral_prod_left
  have hPavgSetInt : IntegrableOn
      (fun z => ∫ z' in Qpast, P (z, z') ∂volume) E volume := by
    change Integrable (fun z => ∫ z' in Qpast, P (z, z') ∂volume)
      (volume.restrict E)
    exact hPavgInt
  have hPbound : (∫ z in E, ∫ z' in Qpast, P (z, z') ∂volume ∂volume) ≤
      Cvel * ((∫ z in V, ‖GKEK.gradP u z‖ ∂volume) +
        ∫ z in V, |b z| ∂volume) := by
    simpa [P, φpair, A, Db, μ, μE, μQ, E, Qpast, V, X, W] using hvelOut.2
  let divF : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∑ i : Fin d, fderiv ℝ (fun p : GKEK.Pos d =>
      J (z.1, GKEK.Phase.mk z.2.q p) i) z.2.p (EuclideanSpace.single i 1)
  let γ : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) → ℝ →
      ℝ × GKEK.Phase d := fun z z' τ =>
    (z'.1 + τ * (z.1 - z'.1),
      GKEK.Phase.mk (z'.2.q + τ • (X z z' - z'.2.q)) (W z z'))
  let Dsig : (ℝ × GKEK.Phase d) → ℝ := fun z =>
    ∫ z' in Qpast,
      ((z.1 - z'.1) * ∫ τ in Set.Icc (0 : ℝ) 1,
        divF (γ z z' τ) ∂volume) * ϕ z'.2 ∂volume
  have hDsigInt : IntegrableOn Dsig E volume := by
    simpa [Dsig, divF, γ, E, Qpast, V, X, W] using hdivOut.1
  have hDsigBound : (∫ z in E, |Dsig z| ∂volume) ≤
      Cdiv * Cϕ * ε ^ (-((d : ℝ) + 2)) *
        ∫ z in V, ‖J z‖ ∂volume := by
    simpa [Dsig, divF, γ, E, Qpast, V, X, W] using hdivOut.2
  have hdivFcontV : ContinuousOn divF V :=
    hpiSmoothAverageDivContinuousOn J V hVopen hJ V (Set.Subset.rfl)
  let Dpair : ((ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d)) → ℝ := fun a =>
    ((a.1.1 - a.2.1) * ∫ τ in Set.Icc (0 : ℝ) 1,
      divF (γ a.1 a.2 τ) ∂volume) * ϕ a.2.2
  let K0L : Set ((ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d)) := K0 ×ˢ L
  let K0B : Set ((ℝ × GKEK.Phase d) × GKEK.Pos d) :=
    K0 ×ˢ Metric.closedBall 0 1
  have hK0Lcompact : IsCompact K0L := hK0compact.prod hLcompact
  have hK0Bcompact : IsCompact K0B :=
    hK0compact.prod (isCompact_closedBall (0 : GKEK.Pos d) 1)
  have hEQLmeas : MeasurableSet (E ×ˢ Qpast) := hEmeas.prod hQpastMeas
  have hBmeas : MeasurableSet B₁ := Metric.isOpen_ball.measurableSet
  have hEBmeas : MeasurableSet (E ×ˢ B₁) := hEmeas.prod hBmeas
  have hEQfinite : (volume.prod volume) (E ×ˢ Qpast) < (⊤ : ENNReal) := by
    rw [Measure.prod_prod E Qpast]
    exact ENNReal.mul_lt_top hEfinite hPastFin
  have hEBfinite : (volume.prod volume) (E ×ˢ B₁) < (⊤ : ENNReal) := by
    rw [Measure.prod_prod E B₁]
    exact ENNReal.mul_lt_top hEfinite hBfinite
  let shiftPair : ((ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d)) →
      ℝ × GKEK.Phase d := fun a =>
    (a.1.1, GKEK.Phase.mk (a.1.2.q + ε • a.2.2.p) a.1.2.p)
  have hshiftPairCont : Continuous shiftPair := by
    have hεcont : Continuous (fun _ :
        (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) => ε) := continuous_const
    have hq1 : Continuous fun a : (ℝ × GKEK.Phase d) ×
        (ℝ × GKEK.Phase d) => a.1.2.q := by
      apply (hpiSmoothAveragePhaseQCLM.continuous.comp
        (continuous_snd.comp continuous_fst)).congr
      intro a
      simp [hpiSmoothAveragePhaseQCLM, hpiSmoothAveragePhaseCoordEquiv,
        GKEK.Phase.q]
    have hp1 : Continuous fun a : (ℝ × GKEK.Phase d) ×
        (ℝ × GKEK.Phase d) => a.1.2.p := by
      apply (hpiSmoothAveragePhasePCLM.continuous.comp
        (continuous_snd.comp continuous_fst)).congr
      intro a
      simp [hpiSmoothAveragePhasePCLM, hpiSmoothAveragePhaseCoordEquiv,
        GKEK.Phase.p]
    have hp2 : Continuous fun a : (ℝ × GKEK.Phase d) ×
        (ℝ × GKEK.Phase d) => a.2.2.p := by
      apply (hpiSmoothAveragePhasePCLM.continuous.comp
        (continuous_snd.comp continuous_snd)).congr
      intro a
      simp [hpiSmoothAveragePhasePCLM, hpiSmoothAveragePhaseCoordEquiv,
        GKEK.Phase.p]
    have hp : Continuous fun a : (ℝ × GKEK.Phase d) ×
        (ℝ × GKEK.Phase d) => (a.1.2.q + ε • a.2.2.p, a.1.2.p) :=
      (hq1.add (hεcont.smul hp2)).prodMk hp1
    change Continuous (fun a : (ℝ × GKEK.Phase d) ×
      (ℝ × GKEK.Phase d) => (a.1.1,
        GKEK.Phase.mk (a.1.2.q + ε • a.2.2.p) a.1.2.p))
    exact (continuous_fst.comp continuous_fst).prodMk
      (hpiSmoothAveragePhaseMkContinuous.comp hp)
  have hshiftPairV : Set.MapsTo shiftPair K0L V := by
    intro a ha
    rcases ha with ⟨hz, hz'⟩
    rcases hz with ⟨ht₀, ht₁, hqz, hpz⟩
    rcases hz' with ⟨_, _, _, hpz'⟩
    have hsmul : ‖ε • a.2.2.p‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      calc
        ε * ‖a.2.2.p‖ ≤ ε * 1 := mul_le_mul_of_nonneg_left hpz' hε.le
        _ < 1 := by simpa only [mul_one] using hε1
    have hqshift : ‖a.1.2.q + ε • a.2.2.p‖ < 2 := by
      calc
        ‖a.1.2.q + ε • a.2.2.p‖ ≤ ‖a.1.2.q‖ + ‖ε • a.2.2.p‖ := norm_add_le _ _
        _ < 2 := by linarith
    refine ⟨by linarith, ?_, ?_, ?_⟩
    · linarith [ht₁, hη]
    · exact lt_trans hqshift (by norm_num)
    · exact lt_of_le_of_lt hpz (by norm_num)
  let J1pair : ((ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d)) → ℝ :=
    fun a => |u a.1 - u (shiftPair a)| * ϕ a.2.2
  have hJ1pairCont : ContinuousOn J1pair K0L := by
    have huFst : ContinuousOn (fun a => u a.1) K0L :=
      hu.continuousOn.comp continuousOn_fst
        (by intro a ha; exact hK0subsetV ha.1)
    have huShift : ContinuousOn (fun a => u (shiftPair a)) K0L :=
      hu.continuousOn.comp hshiftPairCont.continuousOn hshiftPairV
    have hphiSnd : Continuous fun a : (ℝ × GKEK.Phase d) ×
        (ℝ × GKEK.Phase d) => ϕ a.2.2 := by fun_prop
    exact (huFst.sub huShift).abs |>.mul hphiSnd.continuousOn
  have hJ1pairInt : Integrable J1pair μ := by
    have hsub : E ×ˢ Qpast ⊆ K0L := Set.prod_mono hEK0 hQpastL
    have hIOn : IntegrableOn J1pair (E ×ˢ Qpast) (volume.prod volume) :=
      hJ1pairCont.integrableOn_of_subset_isCompact hK0Lcompact hEQLmeas
        hsub hEQfinite.ne
    change Integrable J1pair (μE.prod μQ)
    rw [Measure.prod_restrict]
    exact hIOn
  let J1avg : (ℝ × GKEK.Phase d) → ℝ := fun z =>
    ∫ z' in Qpast, |u z - u (shiftPair (z, z'))| * ϕ z'.2 ∂volume
  have hJ1avgInt : IntegrableOn J1avg E volume := by
    have hI : Integrable (fun z => ∫ z', J1pair (z, z') ∂μQ) μE :=
      hJ1pairInt.integral_prod_left
    change Integrable J1avg (volume.restrict E)
    simpa [J1avg, J1pair, μQ, shiftPair] using hI
  let shiftBall : ((ℝ × GKEK.Phase d) × GKEK.Pos d) →
      ℝ × GKEK.Phase d := fun a =>
    (a.1.1, GKEK.Phase.mk (a.1.2.q + ε • a.2) a.1.2.p)
  have hshiftBallCont : Continuous shiftBall := by
    have hεcont : Continuous (fun _ :
        (ℝ × GKEK.Phase d) × GKEK.Pos d => ε) := continuous_const
    have hq1 : Continuous fun a : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
        a.1.2.q := by
      apply (hpiSmoothAveragePhaseQCLM.continuous.comp
        (continuous_snd.comp continuous_fst)).congr
      intro a
      simp [hpiSmoothAveragePhaseQCLM, hpiSmoothAveragePhaseCoordEquiv,
        GKEK.Phase.q]
    have hp1 : Continuous fun a : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
        a.1.2.p := by
      apply (hpiSmoothAveragePhasePCLM.continuous.comp
        (continuous_snd.comp continuous_fst)).congr
      intro a
      simp [hpiSmoothAveragePhasePCLM, hpiSmoothAveragePhaseCoordEquiv,
        GKEK.Phase.p]
    have hp : Continuous fun a : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
        (a.1.2.q + ε • a.2, a.1.2.p) :=
      (hq1.add (hεcont.smul continuous_snd)).prodMk hp1
    change Continuous (fun a : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
      (a.1.1, GKEK.Phase.mk (a.1.2.q + ε • a.2) a.1.2.p))
    exact (continuous_fst.comp continuous_fst).prodMk
      (hpiSmoothAveragePhaseMkContinuous.comp hp)
  have hshiftBallV : Set.MapsTo shiftBall K0B V := by
    intro a ha
    rcases ha with ⟨hz, hw⟩
    rcases hz with ⟨ht₀, ht₁, hqz, hpz⟩
    have hw' : ‖a.2‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hsmul : ‖ε • a.2‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      calc
        ε * ‖a.2‖ ≤ ε * 1 := mul_le_mul_of_nonneg_left hw' hε.le
        _ < 1 := by simpa only [mul_one] using hε1
    have hqshift : ‖a.1.2.q + ε • a.2‖ < 2 := by
      calc
        ‖a.1.2.q + ε • a.2‖ ≤ ‖a.1.2.q‖ + ‖ε • a.2‖ := norm_add_le _ _
        _ < 2 := by linarith
    refine ⟨by linarith, ?_, ?_, ?_⟩
    · linarith [ht₁, hη]
    · exact lt_trans hqshift (by norm_num)
    · exact lt_of_le_of_lt hpz (by norm_num)
  let Hpair : ((ℝ × GKEK.Phase d) × GKEK.Pos d) → ℝ := fun a =>
    |u a.1 - u (shiftBall a)|
  have hHpairCont : ContinuousOn Hpair K0B := by
    have huFst : ContinuousOn (fun a => u a.1) K0B :=
      hu.continuousOn.comp continuousOn_fst
        (by intro a ha; exact hK0subsetV ha.1)
    have huShift : ContinuousOn (fun a => u (shiftBall a)) K0B :=
      hu.continuousOn.comp hshiftBallCont.continuousOn hshiftBallV
    exact (huFst.sub huShift).abs
  have hHpairInt : Integrable Hpair (μE.prod μB) := by
    have hsub : E ×ˢ B₁ ⊆ K0B := Set.prod_mono hEK0 Metric.ball_subset_closedBall
    have hIOn : IntegrableOn Hpair (E ×ˢ B₁) (volume.prod volume) :=
      hHpairCont.integrableOn_of_subset_isCompact hK0Bcompact hEBmeas
        hsub hEBfinite.ne
    change Integrable Hpair (μE.prod μB)
    rw [Measure.prod_restrict]
    exact hIOn
  let Havg : (ℝ × GKEK.Phase d) → ℝ := fun z =>
    ∫ w in B₁, |u (z.1, GKEK.Phase.mk (z.2.q + ε • w) z.2.p) - u z| ∂volume
  have hHavgInt : IntegrableOn Havg E volume := by
    have hI : Integrable (fun z => ∫ w, Hpair (z, w) ∂μB) μE :=
      hHpairInt.integral_prod_left
    have hEq : Havg = fun z => ∫ w, Hpair (z, w) ∂μB := by
      funext z
      dsimp [Havg, Hpair, shiftBall]
      change (∫ w, |u (z.1, GKEK.Phase.mk
          (z.2.q + ε • w) z.2.p) - u z| ∂(volume.restrict B₁)) =
        ∫ w, |u z - u (z.1, GKEK.Phase.mk
          (z.2.q + ε • w) z.2.p)| ∂(volume.restrict B₁)
      apply integral_congr_ae
      filter_upwards with w
      exact abs_sub_comm _ _
    rw [hEq]
    change Integrable (fun z => ∫ w, Hpair (z, w) ∂μB)
      (volume.restrict E)
    exact hI
  have hDsection (z : ℝ × GKEK.Phase d) (hz : z ∈ E) :
      Integrable (fun z' => Dpair (z, z')) μQ := by
    have hz' : z ∈ GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0) ∧ z.1 ≤ -η := hz
    have hzt : -1 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < 1 ∧ ‖z.2.p‖ < 1 := by
      simpa [GKEK.kineticCylinder, GKEK.Phase.mk, GKEK.Phase.q,
        GKEK.Phase.p] using hz'.1
    have hqL : ContinuousOn (fun z' : ℝ × GKEK.Phase d => z'.2.q) L := by
      have hq' : Continuous (fun z' : ℝ × GKEK.Phase d =>
          hpiSmoothAveragePhaseQCLM z'.2) := by fun_prop
      apply hq'.continuousOn.congr
      intro z' hz'
      simp [hpiSmoothAveragePhaseQCLM, hpiSmoothAveragePhaseCoordEquiv,
        GKEK.Phase.q]
    have hpL : ContinuousOn (fun z' : ℝ × GKEK.Phase d => z'.2.p) L := by
      have hp' : Continuous (fun z' : ℝ × GKEK.Phase d =>
          hpiSmoothAveragePhasePCLM z'.2) := by fun_prop
      apply hp'.continuousOn.congr
      intro z' hz'
      simp [hpiSmoothAveragePhasePCLM, hpiSmoothAveragePhaseCoordEquiv,
        GKEK.Phase.p]
    have hgapCont : ContinuousOn (fun z' => z.1 - z'.1) L :=
      continuousOn_const.sub continuousOn_fst
    have hgapNe : ∀ z' ∈ L, z.1 - z'.1 ≠ 0 := by
      intro z' hzL
      rcases hzL with ⟨_, hst, _, _⟩
      linarith [hzt.1]
    have hgapInv : ContinuousOn (fun z' => (z.1 - z'.1)⁻¹) L :=
      continuousOn_inv₀.comp hgapCont hgapNe
    have hεL : ContinuousOn (fun _ : ℝ × GKEK.Phase d => ε) L := continuousOn_const
    have hXcont : ContinuousOn (fun z' => X z z') L :=
      continuousOn_const.add (hεL.smul hpL)
    have hWcont : ContinuousOn (fun z' => W z z') L := by
      exact hgapInv.smul (hXcont.sub hqL)
    let Sτ : Set ((ℝ × GKEK.Phase d) × ℝ) := L ×ˢ Set.Icc (0 : ℝ) 1
    let path : (ℝ × GKEK.Phase d) × ℝ → ℝ × GKEK.Phase d :=
      fun a => γ z a.1 a.2
    have hqOnS : ContinuousOn (fun a : (ℝ × GKEK.Phase d) × ℝ =>
        a.1.2.q + a.2 • (X z a.1 - a.1.2.q)) Sτ := by
      have hq' : ContinuousOn (fun a : (ℝ × GKEK.Phase d) × ℝ =>
          a.1.2.q) Sτ := hqL.comp continuousOn_fst (fun _ ha => ha.1)
      have hX' : ContinuousOn (fun a : (ℝ × GKEK.Phase d) × ℝ =>
          X z a.1) Sτ := hXcont.comp continuousOn_fst (fun _ ha => ha.1)
      exact hq'.add (continuousOn_snd.smul (hX'.sub hq'))
    have hWOnS : ContinuousOn (fun a : (ℝ × GKEK.Phase d) × ℝ =>
        W z a.1) Sτ := hWcont.comp continuousOn_fst (fun _ ha => ha.1)
    have htimeOnS : ContinuousOn (fun a : (ℝ × GKEK.Phase d) × ℝ =>
        a.1.1 + a.2 * (z.1 - a.1.1)) Sτ := by fun_prop
    have hpathCont : ContinuousOn path Sτ := by
      change ContinuousOn (fun a : (ℝ × GKEK.Phase d) × ℝ =>
        (a.1.1 + a.2 * (z.1 - a.1.1),
          GKEK.Phase.mk (a.1.2.q + a.2 • (X z a.1 - a.1.2.q))
            (W z a.1))) Sτ
      exact htimeOnS.prodMk <|
        hpiSmoothAveragePhaseMkContinuous.continuousOn.comp
          (hqOnS.prodMk hWOnS) (fun _ _ => Set.mem_univ _)
    have hpathV : Set.MapsTo path Sτ V := by
      intro a ha
      rcases ha with ⟨hy, hτ⟩
      rcases hz' with ⟨_, hztop⟩
      rcases hzt with ⟨hztlo, _, hqz, _⟩
      rcases hy with ⟨hslo, hshi, hyq, hyp⟩
      have hτ0 := hτ.1
      have hτ1 := hτ.2
      have htimeRep : a.1.1 + a.2 * (z.1 - a.1.1) =
          (1 - a.2) * a.1.1 + a.2 * z.1 := by ring
      have htimeLo : -4 < a.1.1 + a.2 * (z.1 - a.1.1) := by
        rw [htimeRep]
        have h1τ : 0 ≤ 1 - a.2 := by linarith
        nlinarith [mul_nonneg h1τ (show 0 ≤ a.1.1 + 4 by linarith [hslo]),
          mul_nonneg hτ0 (show 0 ≤ z.1 + 4 by linarith [hztlo])]
      have hsupper : a.1.1 < -η / 2 := by
        linarith [hshi, hη1]
      have hztupper : z.1 < -η / 2 := by
        linarith [hztop, hη]
      have htimeHi : a.1.1 + a.2 * (z.1 - a.1.1) < -η / 2 := by
        rw [htimeRep]
        have h1τ : 0 ≤ 1 - a.2 := by linarith
        have hA : 0 < -η / 2 - a.1.1 := by linarith [hsupper]
        have hB : 0 < -η / 2 - z.1 := by linarith [hztupper]
        nlinarith [mul_nonneg h1τ (le_of_lt hA), mul_nonneg hτ0 (le_of_lt hB)]
      have hXnorm : ‖X z a.1‖ < 2 := by
        dsimp [X]
        calc
          ‖z.2.q + ε • a.1.2.p‖ ≤ ‖z.2.q‖ + ‖ε • a.1.2.p‖ := norm_add_le _ _
          _ < 2 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
            have hpp : ‖a.1.2.p‖ ≤ 1 := hyp
            nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hpp), hε1]
      have hWnorm : ‖W z a.1‖ < 3 := by
        have hgap : 1 < z.1 - a.1.1 := by linarith [hztlo, hshi]
        have hgapPos : 0 < z.1 - a.1.1 := by linarith
        have hInv : (z.1 - a.1.1)⁻¹ ≤ 1 :=
          (inv_le_one₀ hgapPos).2 hgap.le
        dsimp [W]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hgapPos)]
        calc
          (z.1 - a.1.1)⁻¹ * ‖X z a.1 - a.1.2.q‖ ≤
              1 * ‖X z a.1 - a.1.2.q‖ :=
            mul_le_mul_of_nonneg_right hInv (norm_nonneg _)
          _ ≤ ‖X z a.1‖ + ‖a.1.2.q‖ := by
            simpa only [one_mul] using norm_sub_le (X z a.1) a.1.2.q
          _ < 3 := by linarith [hXnorm, hyq]
      have hqpath : ‖a.1.2.q + a.2 • (X z a.1 - a.1.2.q)‖ < 12 := by
        calc
          ‖a.1.2.q + a.2 • (X z a.1 - a.1.2.q)‖ ≤
              ‖a.1.2.q‖ + ‖a.2 • (X z a.1 - a.1.2.q)‖ := norm_add_le _ _
          _ = ‖a.1.2.q‖ + |a.2| * ‖X z a.1 - a.1.2.q‖ := by
            rw [norm_smul, Real.norm_eq_abs]
          _ ≤ 1 + 1 * (‖X z a.1‖ + ‖a.1.2.q‖) := by
              rw [abs_of_nonneg hτ0]
              have hdiff := norm_sub_le (X z a.1) a.1.2.q
              calc
                ‖a.1.2.q‖ + a.2 * ‖X z a.1 - a.1.2.q‖ ≤
                    1 + a.2 * (‖X z a.1‖ + ‖a.1.2.q‖) := by
                  gcongr
                _ ≤ 1 + 1 * (‖X z a.1‖ + ‖a.1.2.q‖) := by
                  gcongr
          _ < 5 := by linarith [hXnorm, hyq]
          _ < 12 := by norm_num
      refine ⟨htimeLo, htimeHi, ?_, ?_⟩
      · simpa [path, γ, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hqpath
      · exact lt_trans hWnorm (by norm_num)
    let Fτ : ((ℝ × GKEK.Phase d) × ℝ) → ℝ := fun a =>
      ((z.1 - a.1.1) * divF (path a)) * ϕ a.1.2
    have hdivPath : ContinuousOn (fun a => divF (path a)) Sτ :=
      hdivFcontV.comp hpathCont hpathV
    have hgapPath : ContinuousOn (fun a : (ℝ × GKEK.Phase d) × ℝ =>
        z.1 - a.1.1) Sτ :=
      continuousOn_const.sub ((continuous_fst.comp continuous_fst).continuousOn)
    have hphasePath : ContinuousOn (fun a : (ℝ × GKEK.Phase d) × ℝ =>
        a.1.2) Sτ :=
      continuousOn_snd.comp continuousOn_fst (fun _ _ => Set.mem_univ _)
    have hphiPath : ContinuousOn (fun a : (ℝ × GKEK.Phase d) × ℝ =>
        ϕ a.1.2) Sτ :=
      hϕsmooth.continuous.continuousOn.comp hphasePath (fun _ _ => Set.mem_univ _)
    have hFτcont : ContinuousOn Fτ Sτ := (hgapPath.mul hdivPath).mul hphiPath
    have hQτmeas : MeasurableSet (Qpast ×ˢ Set.Icc (0 : ℝ) 1) :=
      hQpastMeas.prod measurableSet_Icc
    have hQτfinite : (volume.prod volume)
        (Qpast ×ˢ Set.Icc (0 : ℝ) 1) < (⊤ : ENNReal) := by
      rw [Measure.prod_prod Qpast (Set.Icc (0 : ℝ) 1)]
      exact ENNReal.mul_lt_top hPastFin (isCompact_Icc.measure_lt_top)
    have hQτsub : Qpast ×ˢ Set.Icc (0 : ℝ) 1 ⊆ Sτ :=
      Set.prod_mono hQpastL subset_rfl
    have hFτOn : IntegrableOn Fτ (Qpast ×ˢ Set.Icc (0 : ℝ) 1)
        (volume.prod volume) :=
      hFτcont.integrableOn_of_subset_isCompact (hLcompact.prod isCompact_Icc)
        hQτmeas hQτsub hQτfinite.ne
    let μτ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    have hFτInt : Integrable Fτ (μQ.prod μτ) := by
      change Integrable Fτ ((volume.restrict Qpast).prod
        (volume.restrict (Set.Icc (0 : ℝ) 1)))
      rw [Measure.prod_restrict]
      exact hFτOn
    have hFτAvg : Integrable (fun z' => ∫ τ, Fτ (z', τ) ∂μτ) μQ :=
      hFτInt.integral_prod_left
    have hEq : (fun z' => Dpair (z, z')) =
        fun z' => ∫ τ, Fτ (z', τ) ∂μτ := by
      funext z'
      dsimp [Dpair, Fτ, path, μτ]
      change ((z.1 - z'.1) * ∫ τ in Set.Icc (0 : ℝ) 1,
        divF (γ z z' τ) ∂volume) * ϕ z'.2 =
        ∫ τ in Set.Icc (0 : ℝ) 1,
          ((z.1 - z'.1) * divF (γ z z' τ)) * ϕ z'.2 ∂volume
      rw [integral_mul_const, integral_const_mul]
    rw [hEq]
    exact hFτAvg
  have hLsubV : L ⊆ V := by
    intro z hz
    rcases hz with ⟨ht₀, ht₁, hqz, hpz⟩
    refine ⟨by linarith, ?_, ?_, ?_⟩
    · linarith [ht₁, hη1]
    · exact lt_of_le_of_lt hqz (by norm_num)
    · exact lt_of_le_of_lt hpz (by norm_num)
  have huEOn : IntegrableOn u E volume :=
    (hu.continuousOn.mono hK0subsetV).integrableOn_of_subset_isCompact hK0compact hEmeas
      hEK0 hEfinite.ne
  have huQOn : IntegrableOn u Qpast volume :=
    (hu.continuousOn.mono hLsubV).integrableOn_of_subset_isCompact
      hLcompact hQpastMeas hQpastL hPastFin.ne
  have hϕZcont : Continuous (fun z : ℝ × GKEK.Phase d => ϕ z.2) := by
    exact hϕsmooth.continuous.comp continuous_snd
  have hϕQOn : IntegrableOn (fun z : ℝ × GKEK.Phase d => ϕ z.2)
      Qpast volume :=
    hϕZcont.continuousOn.integrableOn_of_subset_isCompact
      hLcompact hQpastMeas hQpastL hPastFin.ne
  have huQInt : Integrable u μQ := by
    change Integrable u (volume.restrict Qpast)
    exact huQOn
  have hϕQInt : Integrable (fun z : ℝ × GKEK.Phase d => ϕ z.2) μQ := by
    change Integrable (fun z : ℝ × GKEK.Phase d => ϕ z.2)
      (volume.restrict Qpast)
    exact hϕQOn
  have hϕQMeas : AEStronglyMeasurable
      (fun z : ℝ × GKEK.Phase d => ϕ z.2) μQ := hϕZcont.measurable.aestronglyMeasurable
  have hϕQBound : ∀ᵐ z ∂μQ, ‖ϕ z.2‖ ≤ 1 := by
    filter_upwards with z
    have hz := hϕrange z.2
    rw [Real.norm_eq_abs, abs_of_nonneg hz.1]
    exact hz.2
  have huϕQInt : Integrable (fun z => u z * ϕ z.2) μQ :=
    huQInt.mul_bdd hϕQMeas hϕQBound
  let cϕ : ℝ := ∫ z' in Qpast, ϕ z'.2 ∂volume
  let cuϕ : ℝ := ∫ z' in Qpast, u z' * ϕ z'.2 ∂volume
  have hinner (z : ℝ × GKEK.Phase d) :
      (∫ z' in Qpast, (u z - u z') * ϕ z'.2 ∂volume) =
        u z * cϕ - cuϕ := by
    calc
      _ = ∫ z' in Qpast, (u z * ϕ z'.2 - u z' * ϕ z'.2) ∂volume := by
        congr 1
        funext z'
        ring
      _ = u z * cϕ - cuϕ := by
        dsimp [cϕ, cuϕ]
        rw [integral_sub (hϕQOn.const_mul (u z)) huϕQInt,
          integral_const_mul]
  let Tavg : (ℝ × GKEK.Phase d) → ℝ := fun z =>
    max ((∫ z' in Qpast, (u z - u z') * ϕ z'.2 ∂volume) / M) 0
  have hTform : Tavg = fun z => max ((u z * cϕ - cuϕ) / M) 0 := by
    funext z
    simp [Tavg, hinner z]
  have huEInt : Integrable u μE := by
    change Integrable u (volume.restrict E)
    exact huEOn
  have hTInt : IntegrableOn Tavg E volume := by
    change Integrable Tavg μE
    rw [hTform]
    exact ((huEInt.mul_const cϕ).sub (integrable_const cuϕ)).div_const M |>.pos_part
  let Vavg : (ℝ × GKEK.Phase d) → ℝ := fun z =>
    ∫ z' in Qpast, P (z, z') ∂volume
  have hVavgInt : IntegrableOn Vavg E volume := by
    change Integrable Vavg μE
    exact hPavgSetInt
  have hDabsInt : IntegrableOn (fun z => |Dsig z|) E volume := by
    change Integrable (fun z => |Dsig z|) (volume.restrict E)
    simpa only [Real.norm_eq_abs] using hDsigInt.norm
  have hRhsInt : IntegrableOn
      (fun z => J1avg z / M + Vavg z / M + |Dsig z| / M) E volume := by
    have h1 : IntegrableOn (fun z => J1avg z / M) E volume := hJ1avgInt.div_const M
    have h2 : IntegrableOn (fun z => Vavg z / M) E volume := hVavgInt.div_const M
    have h3 : IntegrableOn (fun z => |Dsig z| / M) E volume := hDabsInt.div_const M
    exact (h1.add h2).add h3
  have hJ1Sections := hJ1pairInt.prod_right_ae
  have hPSections := hPInt.prod_right_ae
  have hTargetPoint : ∀ᵐ z ∂μE,
      Tavg z ≤ J1avg z / M + Vavg z / M + |Dsig z| / M := by
    filter_upwards [hJ1Sections, hPSections, ae_restrict_mem hEmeas]
      with z hzJ1 hzP hzE
    have hDsec := hDsection z hzE
    have hLhsInt : Integrable (fun z' => (u z - u z') * ϕ z'.2) μQ := by
      have hconst : Integrable (fun z' => u z * ϕ z'.2) μQ := hϕQInt.const_mul (u z)
      have hEq : (fun z' => (u z - u z') * ϕ z'.2) =
          (fun z' => u z * ϕ z'.2 - u z' * ϕ z'.2) := by
        funext z'
        ring
      rw [hEq]
      exact hconst.sub huϕQInt
    have hsumInt : Integrable (fun z' =>
        J1pair (z, z') + P (z, z') + Dpair (z, z')) μQ :=
      (hzJ1.add hzP).add hDsec
    have hterm (z' : ℝ × GKEK.Phase d) (hz' : z' ∈ Qpast) :
        (u z - u z') * ϕ z'.2 ≤
          J1pair (z, z') + P (z, z') + Dpair (z, z') := by
      let gap : ℝ := z.1 - z'.1
      let j1 : ℝ := u z - u (z.1, GKEK.Phase.mk
        (z.2.q + ε • z'.2.p) z.2.p)
      let j2 : ℝ := u (z.1, GKEK.Phase.mk (z.2.q + ε • z'.2.p) z.2.p) -
        u (z.1, GKEK.Phase.mk (z.2.q + ε • z'.2.p)
          ((z.1 - z'.1)⁻¹ • (z.2.q + ε • z'.2.p - z'.2.q)))
      let j3 : ℝ := u (z.1, GKEK.Phase.mk (z.2.q + ε • z'.2.p)
          ((z.1 - z'.1)⁻¹ • (z.2.q + ε • z'.2.p - z'.2.q))) -
        u (z'.1, GKEK.Phase.mk z'.2.q
          ((z.1 - z'.1)⁻¹ • (z.2.q + ε • z'.2.p - z'.2.q)))
      let j4 : ℝ := u (z'.1, GKEK.Phase.mk z'.2.q
          ((z.1 - z'.1)⁻¹ • (z.2.q + ε • z'.2.p - z'.2.q))) - u z'
      obtain ⟨htrajDecomp, _, _, hpaths, _, _, hBint, _, _, hJ3⟩ :=
        hpiTrajectoryDecomposition ε η hε hε1 hη hη1 u J b m hu hJ hb
          htransport hm z hzE.1 hzE.2 z' hz'
      have huMk : u (z.1, GKEK.Phase.mk z.2.q z.2.p) = u z := by
        congr 1
      have hdecomp : j1 + j2 + j3 + j4 = u z - u z' := by
        have h := htrajDecomp
        rw [huMk] at h
        simp [j1, j2, j3, j4]
      have hgapLo : 1 ≤ gap := by
        have hztime : -1 < z.1 ∧ z.1 ≤ 0 := by
          have hh : -1 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < 1 ∧ ‖z.2.p‖ < 1 := by
            simpa [GKEK.kineticCylinder, GKEK.Phase.mk,
              GKEK.Phase.q, GKEK.Phase.p] using hzE.1
          exact ⟨hh.1, hh.2.1⟩
        have hz'time : -3 < z'.1 ∧ z'.1 ≤ -2 := by
          have hh : -2 - 1 < z'.1 ∧ z'.1 ≤ -2 := by
            have hfull : -2 - 1 < z'.1 ∧ z'.1 ≤ -2 ∧
                ‖z'.2.q‖ < 1 ∧ ‖z'.2.p‖ < 1 := by
              simpa [Qpast, GKEK.kineticCylinder, GKEK.Phase.mk,
                GKEK.Phase.q, GKEK.Phase.p] using hz'
            exact ⟨hfull.1, hfull.2.1⟩
          constructor <;> linarith [hh.1]
        dsimp [gap]
        linarith
      have hgapHi : gap ≤ 3 := by
        have hztime : z.1 ≤ 0 := by
          have hh : -1 < z.1 ∧ z.1 ≤ 0 := by
            have hfull : -1 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < 1 ∧ ‖z.2.p‖ < 1 := by
              simpa [GKEK.kineticCylinder, GKEK.Phase.mk,
                GKEK.Phase.q, GKEK.Phase.p] using hzE.1
            exact ⟨hfull.1, hfull.2.1⟩
          exact hh.2
        have hz'time : -3 < z'.1 := by
          have hh : -2 - 1 < z'.1 ∧ z'.1 ≤ -2 := by
            have hfull : -2 - 1 < z'.1 ∧ z'.1 ≤ -2 ∧
                ‖z'.2.q‖ < 1 ∧ ‖z'.2.p‖ < 1 := by
              simpa [Qpast, GKEK.kineticCylinder, GKEK.Phase.mk,
                GKEK.Phase.q, GKEK.Phase.p] using hz'
            exact ⟨hfull.1, hfull.2.1⟩
          linarith [hh.1]
        dsimp [gap]
        linarith
      have hpathCont : ContinuousOn (fun τ : ℝ => γ z z' τ)
          (Set.Icc (0 : ℝ) 1) := by
        have hq : Continuous fun τ : ℝ =>
            z'.2.q + τ • (X z z' - z'.2.q) := by fun_prop
        have hp : Continuous fun _ : ℝ => W z z' := continuous_const
        have hphase : Continuous fun τ : ℝ =>
            GKEK.Phase.mk (z'.2.q + τ • (X z z' - z'.2.q)) (W z z') :=
          hpiSmoothAveragePhaseMkContinuous.comp (hq.prodMk hp)
        have ht : Continuous fun τ : ℝ => z'.1 + τ * (z.1 - z'.1) := by fun_prop
        exact ht.prodMk hphase |>.continuousOn
      have hdivPath : ContinuousOn (fun τ => divF (γ z z' τ))
          (Set.Icc (0 : ℝ) 1) :=
        hdivFcontV.comp hpathCont (by
          intro τ hτ
          exact (hpaths τ hτ).1)
      have hbPath : ContinuousOn (fun τ => b (γ z z' τ))
          (Set.Icc (0 : ℝ) 1) :=
        hb.comp hpathCont (by
          intro τ hτ
          exact (hpaths τ hτ).1)
      have hdivInt : IntegrableOn (fun τ => divF (γ z z' τ))
          (Set.Icc (0 : ℝ) 1) volume := hdivPath.integrableOn_compact isCompact_Icc
      have hbInt' : IntegrableOn (fun τ => b (γ z z' τ))
          (Set.Icc (0 : ℝ) 1) volume := hbPath.integrableOn_compact isCompact_Icc
      have hbAbsInt : IntegrableOn (fun τ => |b (γ z z' τ)|)
          (Set.Icc (0 : ℝ) 1) volume := by
        simpa only [Real.norm_eq_abs] using hBint
      have hdivB : (∫ τ in Set.Icc (0 : ℝ) 1,
          divF (γ z z' τ) + b (γ z z' τ) ∂volume) ≤
          (∫ τ in Set.Icc (0 : ℝ) 1, divF (γ z z' τ) ∂volume) +
            ∫ τ in Set.Icc (0 : ℝ) 1, |b (γ z z' τ)| ∂volume := by
        calc
          _ ≤ ∫ τ in Set.Icc (0 : ℝ) 1,
              divF (γ z z' τ) + |b (γ z z' τ)| ∂volume :=
            integral_mono_ae (hdivInt.add hbInt') (hdivInt.add hbAbsInt)
              (ae_of_all _ fun τ => add_le_add (le_refl _) (le_abs_self _))
          _ = _ := integral_add hdivInt hbAbsInt
      have hJ3upper : j3 ≤ gap * ((∫ τ in Set.Icc (0 : ℝ) 1,
          divF (γ z z' τ) ∂volume) +
            ∫ τ in Set.Icc (0 : ℝ) 1, |b (γ z z' τ)| ∂volume) := by
        have hJ3' := hJ3
        simpa [j3, divF, γ, gap, X, W] using
          (le_trans hJ3' (mul_le_mul_of_nonneg_left hdivB (by positivity)))
      have hbNonneg : 0 ≤ ∫ τ in Set.Icc (0 : ℝ) 1,
          |b (γ z z' τ)| ∂volume :=
        integral_nonneg_of_ae (ae_of_all _ fun _ => abs_nonneg _)
      have hdiff : u z - u z' ≤
          |j1| + |j2| + |j4| + gap *
            (∫ τ in Set.Icc (0 : ℝ) 1, divF (γ z z' τ) ∂volume) +
              3 * ∫ τ in Set.Icc (0 : ℝ) 1, |b (γ z z' τ)| ∂volume := by
        have hdecomp' := hdecomp
        have hJ1le : j1 ≤ |j1| := le_abs_self _
        have hJ2le : j2 ≤ |j2| := le_abs_self _
        have hJ4le : j4 ≤ |j4| := le_abs_self _
        calc
          u z - u z' = j1 + j2 + j3 + j4 := hdecomp'.symm
          _ ≤ |j1| + |j2| + j4 + j3 := by linarith [hJ1le, hJ2le]
          _ ≤ |j1| + |j2| + |j4| + gap *
              (∫ τ in Set.Icc (0 : ℝ) 1, divF (γ z z' τ) ∂volume) +
                gap * ∫ τ in Set.Icc (0 : ℝ) 1, |b (γ z z' τ)| ∂volume := by
            linarith [hJ3upper, hJ4le]
          _ ≤ |j1| + |j2| + |j4| + gap *
              (∫ τ in Set.Icc (0 : ℝ) 1, divF (γ z z' τ) ∂volume) +
                3 * ∫ τ in Set.Icc (0 : ℝ) 1, |b (γ z z' τ)| ∂volume := by
            gcongr
      have hj1Eq : J1pair (z, z') = |j1| * ϕ z'.2 := by
        dsimp [J1pair, j1, shiftPair]
      have hAEq : A (z, z') = |j2| + |j4| := by
        dsimp [A, j2, j4, X, W]
      have hDbEq : Db (z, z') =
          ∫ τ in Set.Icc (0 : ℝ) 1, |b (γ z z' τ)| ∂volume := by
        rfl
      have hDeq : Dpair (z, z') =
          (gap * ∫ τ in Set.Icc (0 : ℝ) 1, divF (γ z z' τ) ∂volume) * ϕ z'.2 := by
        rfl
      have hφ : 0 ≤ ϕ z'.2 := (hϕrange z'.2).1
      have hPnonneg : 0 ≤ A (z, z') + 3 * Db (z, z') := by
        have hA : 0 ≤ A (z, z') := add_nonneg (abs_nonneg _) (abs_nonneg _)
        have hDb : 0 ≤ Db (z, z') := setIntegral_nonneg_of_ae
          (ae_of_all _ fun τ => abs_nonneg _)
        exact add_nonneg hA (mul_nonneg (by norm_num) hDb)
      have hgapb : gap * (∫ τ in Set.Icc (0 : ℝ) 1,
          |b (γ z z' τ)| ∂volume) ≤ 3 *
          ∫ τ in Set.Icc (0 : ℝ) 1, |b (γ z z' τ)| ∂volume :=
        mul_le_mul_of_nonneg_right hgapHi hbNonneg
      calc
        (u z - u z') * ϕ z'.2 ≤
            (|j1| + |j2| + |j4| + gap *
              (∫ τ in Set.Icc (0 : ℝ) 1, divF (γ z z' τ) ∂volume) +
                3 * ∫ τ in Set.Icc (0 : ℝ) 1, |b (γ z z' τ)| ∂volume) * ϕ z'.2 :=
          mul_le_mul_of_nonneg_right hdiff hφ
        _ = J1pair (z, z') + P (z, z') + Dpair (z, z') := by
          change (|j1| + |j2| + |j4| + gap *
              (∫ τ in Set.Icc (0 : ℝ) 1, divF (γ z z' τ) ∂volume) +
              3 * ∫ τ in Set.Icc (0 : ℝ) 1, |b (γ z z' τ)| ∂volume) * ϕ z'.2 =
            J1pair (z, z') +
              (A (z, z') + 3 * Db (z, z')) * ϕ z'.2 + Dpair (z, z')
          rw [hj1Eq, hAEq, hDbEq, hDeq]
          ring
    have htermAE : ∀ᵐ z' ∂μQ, (u z - u z') * ϕ z'.2 ≤
        J1pair (z, z') + P (z, z') + Dpair (z, z') := by
      filter_upwards [ae_restrict_mem hQpastMeas] with z' hz'
      exact hterm z' hz'
    have havg := integral_mono_ae hLhsInt hsumInt htermAE
    have hsumIntegral :
        (∫ z' in Qpast, (u z - u z') * ϕ z'.2 ∂volume) ≤
          J1avg z + Vavg z + Dsig z := by
      calc
        _ = ∫ z', (u z - u z') * ϕ z'.2 ∂μQ := rfl
        _ ≤ ∫ z', J1pair (z, z') + P (z, z') + Dpair (z, z') ∂μQ := havg
        _ = (∫ z', J1pair (z, z') ∂μQ) +
              (∫ z', P (z, z') ∂μQ) + (∫ z', Dpair (z, z') ∂μQ) := by
          calc
            _ = (∫ z', J1pair (z, z') + P (z, z') ∂μQ) +
                  (∫ z', Dpair (z, z') ∂μQ) := integral_add (hzJ1.add hzP) hDsec
            _ = _ := by rw [integral_add hzJ1 hzP]
        _ = J1avg z + Vavg z + Dsig z := by rfl
    have hnum : J1avg z + Vavg z + Dsig z ≤
        J1avg z + Vavg z + |Dsig z| := by linarith [le_abs_self (Dsig z)]
    have hJ1nonneg : 0 ≤ J1avg z := by
      exact setIntegral_nonneg_of_ae (ae_of_all _ fun z' =>
        mul_nonneg (abs_nonneg _) (hϕrange z'.2).1)
    have hVnonneg : 0 ≤ Vavg z := by
      exact setIntegral_nonneg_of_ae (ae_of_all _ fun z' => by
        apply mul_nonneg
        · exact add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
            (mul_nonneg (by norm_num) (setIntegral_nonneg_of_ae
              (ae_of_all _ fun τ => abs_nonneg _)))
        · exact (hϕrange z'.2).1)
    have hRnonneg : 0 ≤ J1avg z / M + Vavg z / M + |Dsig z| / M := by
      positivity
    apply max_le_iff.mpr
    constructor
    · calc
        (∫ z' in Qpast, (u z - u z') * ϕ z'.2 ∂volume) / M ≤
            (J1avg z + Vavg z + Dsig z) / M :=
          div_le_div_of_nonneg_right hsumIntegral hMpos.le
        _ ≤ (J1avg z + Vavg z + |Dsig z|) / M :=
          div_le_div_of_nonneg_right hnum hMpos.le
        _ = J1avg z / M + Vavg z / M + |Dsig z| / M := by ring
    · exact hRnonneg
  have hJ1Point : ∀ z ∈ E, J1avg z ≤ ballMass * Havg z := by
    intro z hz
    rcases hz with ⟨hzCylinder, hzη⟩
    have h := hpiSmoothAverageJ1Bound ε η hε hε1 hη u ϕ hϕsmooth hϕrange hu
      z hzCylinder hzη
    simpa [J1avg, Havg, shiftPair, B₁, ballMass, abs_sub_comm] using h
  have hJ1PointAE : ∀ᵐ z ∂μE, J1avg z ≤ ballMass * Havg z := by
    filter_upwards [ae_restrict_mem hEmeas] with z hz
    exact hJ1Point z hz
  have hJ1Total : (∫ z in E, J1avg z ∂volume) ≤
      ballMass * (∫ z in E, Havg z ∂volume) := by
    calc
      (∫ z in E, J1avg z ∂volume) ≤
          ∫ z in E, ballMass * Havg z ∂volume :=
        integral_mono_ae hJ1avgInt (hHavgInt.const_mul ballMass) hJ1PointAE
      _ = ballMass * (∫ z in E, Havg z ∂volume) := by
        rw [integral_const_mul]
  have hVTotal : (∫ z in E, Vavg z ∂volume) ≤ Cvel *
      ((∫ z in V, ‖GKEK.gradP u z‖ ∂volume) +
       ∫ z in V, |b z| ∂volume) := by
    simpa [Vavg] using hPbound
  let a : ℝ := ∫ z in E, Havg z ∂volume
  let g : ℝ := ∫ z in V, ‖GKEK.gradP u z‖ ∂volume
  let b0 : ℝ := ∫ z in V, |b z| ∂volume
  let j0 : ℝ := ∫ z in V, ‖J z‖ ∂volume
  let k : ℝ := Cϕ * ε ^ (-((d : ℝ) + 2)) * j0
  have ha : 0 ≤ a := by
    dsimp [a, Havg]
    apply setIntegral_nonneg_of_ae
    exact ae_of_all _ fun z => setIntegral_nonneg_of_ae
      (ae_of_all _ fun w => abs_nonneg _)
  have hg : 0 ≤ g := by
    dsimp [g]
    exact setIntegral_nonneg_of_ae (ae_of_all _ fun z => norm_nonneg _)
  have hb0 : 0 ≤ b0 := by
    dsimp [b0]
    exact setIntegral_nonneg_of_ae (ae_of_all _ fun z => abs_nonneg _)
  have hj0 : 0 ≤ j0 := by
    dsimp [j0]
    exact setIntegral_nonneg_of_ae (ae_of_all _ fun z => norm_nonneg _)
  have hk : 0 ≤ k := by
    dsimp [k]
    positivity
  have hJ1Div : (∫ z in E, J1avg z ∂volume) / M ≤ (ballMass / M) * a := by
    calc
      (∫ z in E, J1avg z ∂volume) / M ≤
          (ballMass * (∫ z in E, Havg z ∂volume)) / M :=
        div_le_div_of_nonneg_right hJ1Total hMpos.le
      _ = (ballMass / M) * a := by dsimp [a]; ring
  have hVDiv : (∫ z in E, Vavg z ∂volume) / M ≤ (Cvel / M) * (g + b0) := by
    calc
      (∫ z in E, Vavg z ∂volume) / M ≤
          (Cvel * ((∫ z in V, ‖GKEK.gradP u z‖ ∂volume) +
            ∫ z in V, |b z| ∂volume)) / M :=
        div_le_div_of_nonneg_right hVTotal hMpos.le
      _ = (Cvel / M) * (g + b0) := by dsimp [g, b0]; ring
  have hDDiv : (∫ z in E, |Dsig z| ∂volume) / M ≤ (Cdiv / M) * k := by
    calc
      (∫ z in E, |Dsig z| ∂volume) / M ≤
          (Cdiv * Cϕ * ε ^ (-((d : ℝ) + 2)) *
            (∫ z in V, ‖J z‖ ∂volume)) / M :=
        div_le_div_of_nonneg_right hDsigBound hMpos.le
      _ = (Cdiv / M) * k := by dsimp [k, j0]; ring
  have hRhsSplit : (∫ z in E,
      J1avg z / M + Vavg z / M + |Dsig z| / M ∂volume) =
      (∫ z in E, J1avg z ∂volume) / M +
        (∫ z in E, Vavg z ∂volume) / M +
        (∫ z in E, |Dsig z| ∂volume) / M := by
    change (∫ z, (J1avg z / M + Vavg z / M) + |Dsig z| / M ∂μE) = _
    calc
      _ = (∫ z, J1avg z / M + Vavg z / M ∂μE) +
            (∫ z, |Dsig z| / M ∂μE) :=
        integral_add ((hJ1avgInt.div_const M).add (hVavgInt.div_const M))
          (hDabsInt.div_const M)
      _ = (∫ z, J1avg z / M ∂μE) + (∫ z, Vavg z / M ∂μE) +
            (∫ z, |Dsig z| / M ∂μE) := by
        rw [integral_add (hJ1avgInt.div_const M) (hVavgInt.div_const M)]
      _ = _ := by rw [integral_div, integral_div, integral_div]
  have hMainIntegral : (∫ z in E, Tavg z ∂volume) ≤
      (∫ z in E, J1avg z ∂volume) / M +
        (∫ z in E, Vavg z ∂volume) / M +
        (∫ z in E, |Dsig z| ∂volume) / M := by
    calc
      (∫ z in E, Tavg z ∂volume) ≤
          ∫ z in E, J1avg z / M + Vavg z / M + |Dsig z| / M ∂volume :=
        integral_mono_ae hTInt hRhsInt hTargetPoint
      _ = _ := hRhsSplit
  have hballCoef : ballMass / M ≤ C := by
    dsimp [C]
    have h₀ : 0 ≤ Cvel / M := div_nonneg hCvel.le hMpos.le
    have h₁ : 0 ≤ Cdiv / M := div_nonneg hCdiv.le hMpos.le
    linarith [div_nonneg hBallMassPos.le hMpos.le]
  have hvelCoef : Cvel / M ≤ C := by
    dsimp [C]
    have h₀ : 0 ≤ ballMass / M := div_nonneg hBallMassPos.le hMpos.le
    have h₁ : 0 ≤ Cdiv / M := div_nonneg hCdiv.le hMpos.le
    linarith
  have hdivCoef : Cdiv / M ≤ C := by
    dsimp [C]
    have h₀ : 0 ≤ ballMass / M := div_nonneg hBallMassPos.le hMpos.le
    have h₁ : 0 ≤ Cvel / M := div_nonneg hCvel.le hMpos.le
    linarith
  have hscalar : (ballMass / M) * a + (Cvel / M) * (g + b0) +
      (Cdiv / M) * k ≤ C * (a + g + b0 + k) := by
    calc
      _ ≤ C * a + C * (g + b0) + C * k := by
        apply add_le_add
        · exact add_le_add
            (mul_le_mul_of_nonneg_right hballCoef ha)
            (mul_le_mul_of_nonneg_right hvelCoef (add_nonneg hg hb0))
        · exact mul_le_mul_of_nonneg_right hdivCoef hk
      _ = C * (a + g + b0 + k) := by ring
  calc
    (∫ z in E, Tavg z ∂volume) ≤
        (∫ z in E, J1avg z ∂volume) / M +
          (∫ z in E, Vavg z ∂volume) / M +
          (∫ z in E, |Dsig z| ∂volume) / M := hMainIntegral
    _ ≤ (ballMass / M) * a + (Cvel / M) * (g + b0) +
          (Cdiv / M) * k := by
      exact add_le_add (add_le_add hJ1Div hVDiv) hDDiv
    _ ≤ C * (a + g + b0 + k) := hscalar
    _ = C * ((∫ z in E, ∫ w in B₁,
          |u (z.1, GKEK.Phase.mk (z.2.q + ε • w) z.2.p) - u z| ∂volume ∂volume) +
        ∫ z in V, ‖GKEK.gradP u z‖ ∂volume +
        ∫ z in V, |b z| ∂volume +
        Cϕ * ε ^ (-((d : ℝ) + 2)) * ∫ z in V, ‖J z‖ ∂volume) := by
      simp [a, Havg, g, b0, k, j0, B₁, abs_sub_comm]


end GKEK.Internal.Regularity
