/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrPropHPITrajectory
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.TietzeExtension

/-! # Fubini estimate for past kinetic trajectories

A step in the proof of the kinetic Poincaré inequality with error. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

namespace GKEK.Internal.Regularity

private noncomputable def hpiTrajectoryFubiniCoord {d : ℕ} :
    ℝ × (GKEK.Pos d × GKEK.Pos d) → ℝ × GKEK.Phase d :=
  fun z => (z.1, GKEK.Phase.mk z.2.1 z.2.2)

private theorem hpiTrajectoryFubiniPhaseMeasurePreserving {d : ℕ} :
    MeasurePreserving (fun z : GKEK.Pos d × GKEK.Pos d =>
      GKEK.Phase.mk z.1 z.2) (volume.prod volume) (volume : Measure (GKEK.Phase d)) := by
  simpa [GKEK.Phase.mk, Measure.volume_eq_prod] using
    (WithLp.volume_preserving_toLp (GKEK.Pos d) (GKEK.Pos d))

private theorem hpiTrajectoryFubiniCoordMeasurePreserving {d : ℕ} :
    MeasurePreserving hpiTrajectoryFubiniCoord
      (volume : Measure (ℝ × (GKEK.Pos d × GKEK.Pos d)))
      (volume : Measure (ℝ × GKEK.Phase d)) := by
  have hprod : MeasurePreserving hpiTrajectoryFubiniCoord
      ((volume : Measure ℝ).prod (volume : Measure (GKEK.Pos d × GKEK.Pos d)))
      ((volume : Measure ℝ).prod (volume : Measure (GKEK.Phase d))) := by
    exact (MeasurePreserving.id (volume : Measure ℝ)).prod
      hpiTrajectoryFubiniPhaseMeasurePreserving
  simpa only [Measure.volume_eq_prod] using hprod

private theorem hpiTrajectoryFubiniMkContinuous {d : ℕ} :
    Continuous (fun qv : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk qv.1 qv.2) := by
  change Continuous (WithLp.toLp (2 : ENNReal))
  exact WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)

private theorem hpiTrajectoryFubiniCoordMeasurableEmbedding {d : ℕ} :
    MeasurableEmbedding (hpiTrajectoryFubiniCoord (d := d)) := by
  apply Continuous.measurableEmbedding
  · exact continuous_fst.prodMk
      (hpiTrajectoryFubiniMkContinuous.comp continuous_snd)
  · intro a b hab
    change (a.1, GKEK.Phase.mk a.2.1 a.2.2) =
      (b.1, GKEK.Phase.mk b.2.1 b.2.2) at hab
    have ht : a.1 = b.1 := congrArg (fun z : ℝ × GKEK.Phase d => z.1) hab
    have hphase : GKEK.Phase.mk a.2.1 a.2.2 =
        GKEK.Phase.mk b.2.1 b.2.2 :=
      congrArg (fun z : ℝ × GKEK.Phase d => z.2) hab
    have hq : a.2.1 = b.2.1 := by
      simpa [GKEK.Phase.q, GKEK.Phase.mk] using congrArg GKEK.Phase.q hphase
    have hp : a.2.2 = b.2.2 := by
      simpa [GKEK.Phase.p, GKEK.Phase.mk] using congrArg GKEK.Phase.p hphase
    exact Prod.ext ht (Prod.ext hq hp)

private theorem hpiTrajectoryFubiniSetIntegralCoord {d : ℕ}
    (s : Set (ℝ × GKEK.Phase d)) (f : ℝ × GKEK.Phase d → ℝ) :
    (∫ z in s, f z ∂(volume : Measure (ℝ × GKEK.Phase d))) =
      ∫ a in hpiTrajectoryFubiniCoord ⁻¹' s,
        f (hpiTrajectoryFubiniCoord a) ∂(volume : Measure (ℝ × (GKEK.Pos d × GKEK.Pos d))) := by
  symm
  exact (hpiTrajectoryFubiniCoordMeasurePreserving.setIntegral_preimage_emb
    hpiTrajectoryFubiniCoordMeasurableEmbedding f s)

private theorem hpiTrajectoryFubiniProdRestrict {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure β} {ξ : Measure γ}
    [SFinite μ] [SFinite ν] [SFinite ξ]
    (s : Set α) (t : Set β) (u : Set γ) :
    (μ.restrict s).prod ((ν.restrict t).prod (ξ.restrict u)) =
      (μ.prod (ν.prod ξ)).restrict (s ×ˢ (t ×ˢ u)) := by
  rw [Measure.prod_restrict t u, Measure.prod_restrict s (t ×ˢ u)]

private theorem hpiTrajectoryFubiniECoords {d : ℕ} (η : ℝ) (hη : 0 < η) :
    hpiTrajectoryFubiniCoord ⁻¹'
        (GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0) ∩ {z | z.1 ≤ -η}) =
      Set.Ioc (-1 : ℝ) (-η) ×ˢ
        (Metric.ball (0 : GKEK.Pos d) 1 ×ˢ Metric.ball (0 : GKEK.Pos d) 1) := by
  ext z
  rcases z with ⟨t, xw⟩
  rcases xw with ⟨x, w⟩
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
    hpiTrajectoryFubiniCoord, GKEK.kineticCylinder, GKEK.Phase.q,
    GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_toLp, Metric.mem_ball,
    dist_zero_right, Set.mem_prod, one_pow, sub_zero, smul_zero]
  norm_num
  constructor
  · rintro ⟨⟨ht, ht0, hx, hw⟩, htη⟩
    exact ⟨⟨ht, htη⟩, hx, hw⟩
  · rintro ⟨⟨ht, htη⟩, hx, hw⟩
    exact ⟨⟨ht, le_trans htη (neg_nonpos.mpr hη.le), hx, hw⟩, htη⟩

private theorem hpiTrajectoryFubiniPastCoords {d : ℕ} :
    hpiTrajectoryFubiniCoord ⁻¹'
        GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (-2, GKEK.Phase.mk 0 0) =
      Set.Ioc (-3 : ℝ) (-2) ×ˢ
        (Metric.ball (0 : GKEK.Pos d) 1 ×ˢ Metric.ball (0 : GKEK.Pos d) 1) := by
  ext z
  rcases z with ⟨t, xw⟩
  rcases xw with ⟨x, w⟩
  simp only [Set.mem_preimage, hpiTrajectoryFubiniCoord,
    GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
    WithLp.ofLp_toLp, Set.mem_prod, Set.mem_Ioc, Metric.mem_ball,
    dist_zero_right, one_pow, sub_zero, smul_zero]
  norm_num
  constructor
  · rintro ⟨ht, ht₂, hx, hw⟩
    exact ⟨⟨ht, ht₂⟩, hx, hw⟩
  · rintro ⟨⟨ht, ht₂⟩, hx, hw⟩
    exact ⟨ht, ht₂, hx, hw⟩

private noncomputable def hpiTrajectoryFubiniX {d : ℕ} (ε : ℝ)
    (z z' : ℝ × GKEK.Phase d) : GKEK.Pos d := z.2.q + ε • z'.2.p

private noncomputable def hpiTrajectoryFubiniW {d : ℕ} (ε : ℝ)
    (z z' : ℝ × GKEK.Phase d) : GKEK.Pos d :=
  (z.1 - z'.1)⁻¹ • (hpiTrajectoryFubiniX ε z z' - z'.2.q)

private noncomputable def hpiTrajectoryFubiniPath {d : ℕ} (ε : ℝ)
    (z z' : ℝ × GKEK.Phase d) (τ : ℝ) : ℝ × GKEK.Phase d :=
  (z'.1 + τ * (z.1 - z'.1),
    GKEK.Phase.mk
      (z'.2.q + τ • (hpiTrajectoryFubiniX ε z z' - z'.2.q))
      (hpiTrajectoryFubiniW ε z z'))

private def hpiTrajectoryFubiniK {d : ℕ} (η : ℝ) : Set (ℝ × GKEK.Phase d) :=
  {z : ℝ × GKEK.Phase d | z.1 ∈ Set.Icc (-3 : ℝ) (-η)} ∩
    ({z | z.2.q ∈ Metric.closedBall (0 : GKEK.Pos d) 2} ∩
      {z | z.2.p ∈ Metric.closedBall (0 : GKEK.Pos d) 3})

private noncomputable def hpiTrajectoryFubiniOuterBox {d : ℕ} (η : ℝ) :
    Set (ℝ × (GKEK.Pos d × GKEK.Pos d)) :=
  Set.Icc (-1 : ℝ) (-η) ×ˢ
    (Metric.closedBall (0 : GKEK.Pos d) 1 ×ˢ Metric.closedBall 0 1)

private noncomputable def hpiTrajectoryFubiniPastBox {d : ℕ} :
    Set (ℝ × (GKEK.Pos d × GKEK.Pos d)) :=
  Set.Icc (-3 : ℝ) (-2) ×ˢ
    (Metric.closedBall (0 : GKEK.Pos d) 1 ×ˢ Metric.closedBall 0 1)

private theorem hpiTrajectoryFubiniOuterBoxCompact {d : ℕ} (η : ℝ) :
    IsCompact (hpiTrajectoryFubiniOuterBox (d := d) η) := by
  exact isCompact_Icc.prod
    ((isCompact_closedBall (0 : GKEK.Pos d) 1).prod
      (isCompact_closedBall (0 : GKEK.Pos d) 1))

private theorem hpiTrajectoryFubiniPastBoxCompact {d : ℕ} :
    IsCompact (hpiTrajectoryFubiniPastBox (d := d)) := by
  exact isCompact_Icc.prod
    ((isCompact_closedBall (0 : GKEK.Pos d) 1).prod
      (isCompact_closedBall (0 : GKEK.Pos d) 1))

private noncomputable def hpiTrajectoryFubiniPathCoord {d : ℕ} (ε : ℝ)
    (a b : ℝ × (GKEK.Pos d × GKEK.Pos d)) (τ : ℝ) : ℝ × GKEK.Phase d :=
  hpiTrajectoryFubiniPath ε (hpiTrajectoryFubiniCoord a)
    (hpiTrajectoryFubiniCoord b) τ

private theorem hpiTrajectoryFubiniPathCoordContinuousOn {d : ℕ} {ε η : ℝ}
    (_hη : 0 < η) :
    ContinuousOn (fun p : (ℝ × (GKEK.Pos d × GKEK.Pos d)) ×
        ((ℝ × (GKEK.Pos d × GKEK.Pos d)) × ℝ) =>
      hpiTrajectoryFubiniPathCoord ε p.1 p.2.1 p.2.2)
      (hpiTrajectoryFubiniOuterBox η ×ˢ
        (hpiTrajectoryFubiniPastBox ×ˢ Set.Icc (0 : ℝ) 1)) := by
  let S := hpiTrajectoryFubiniOuterBox (d := d) η ×ˢ
    (hpiTrajectoryFubiniPastBox (d := d) ×ˢ Set.Icc (0 : ℝ) 1)
  let gap : (ℝ × (GKEK.Pos d × GKEK.Pos d)) ×
      ((ℝ × (GKEK.Pos d × GKEK.Pos d)) × ℝ) → ℝ :=
    fun p => p.1.1 - p.2.1.1
  have hgapCont : Continuous gap := by
    change Continuous (fun p : (ℝ × (GKEK.Pos d × GKEK.Pos d)) ×
      ((ℝ × (GKEK.Pos d × GKEK.Pos d)) × ℝ) => p.1.1 - p.2.1.1)
    fun_prop
  have hgapPos : ∀ p ∈ S, 1 ≤ gap p := by
    rintro ⟨a, ⟨b, τ⟩⟩ ⟨ha, ⟨hb, hτ⟩⟩
    rcases ha with ⟨⟨hta, _⟩, _⟩
    rcases hb with ⟨⟨_, hsb⟩, _⟩
    dsimp [gap]
    have : -1 ≤ a.1 := hta
    have : b.1 ≤ -2 := hsb
    linarith
  have hgapInv : ContinuousOn (fun p => (gap p)⁻¹) S :=
    hgapCont.continuousOn.inv₀ fun p hp =>
      ne_of_gt (lt_of_lt_of_le (by norm_num) (hgapPos p hp))
  have hX : Continuous (fun p :
      (ℝ × (GKEK.Pos d × GKEK.Pos d)) ×
        ((ℝ × (GKEK.Pos d × GKEK.Pos d)) × ℝ) =>
      hpiTrajectoryFubiniX ε (hpiTrajectoryFubiniCoord p.1)
        (hpiTrajectoryFubiniCoord p.2.1)) := by
    fun_prop [hpiTrajectoryFubiniX, hpiTrajectoryFubiniCoord,
      GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
  have hY : Continuous (fun p :
      (ℝ × (GKEK.Pos d × GKEK.Pos d)) ×
        ((ℝ × (GKEK.Pos d × GKEK.Pos d)) × ℝ) =>
      (hpiTrajectoryFubiniCoord p.2.1).2.q) := by
    fun_prop [hpiTrajectoryFubiniCoord, GKEK.Phase.q, GKEK.Phase.mk]
  have hW : ContinuousOn (fun p :
      (ℝ × (GKEK.Pos d × GKEK.Pos d)) ×
        ((ℝ × (GKEK.Pos d × GKEK.Pos d)) × ℝ) =>
      hpiTrajectoryFubiniW ε (hpiTrajectoryFubiniCoord p.1)
        (hpiTrajectoryFubiniCoord p.2.1)) S := by
    change ContinuousOn (fun p => (gap p)⁻¹ •
      (hpiTrajectoryFubiniX ε (hpiTrajectoryFubiniCoord p.1)
        (hpiTrajectoryFubiniCoord p.2.1) - (hpiTrajectoryFubiniCoord p.2.1).2.q)) S
    exact hgapInv.smul ((hX.sub hY).continuousOn)
  let timeFn := fun p :
      (ℝ × (GKEK.Pos d × GKEK.Pos d)) ×
        ((ℝ × (GKEK.Pos d × GKEK.Pos d)) × ℝ) =>
      p.2.1.1 + p.2.2 * (p.1.1 - p.2.1.1)
  have htime : Continuous timeFn := by
    change Continuous (fun p : (ℝ × (GKEK.Pos d × GKEK.Pos d)) ×
      ((ℝ × (GKEK.Pos d × GKEK.Pos d)) × ℝ) =>
      p.2.1.1 + p.2.2 * (p.1.1 - p.2.1.1))
    fun_prop
  let posFn := fun p :
      (ℝ × (GKEK.Pos d × GKEK.Pos d)) ×
        ((ℝ × (GKEK.Pos d × GKEK.Pos d)) × ℝ) =>
      (hpiTrajectoryFubiniCoord p.2.1).2.q + p.2.2 •
        (hpiTrajectoryFubiniX ε (hpiTrajectoryFubiniCoord p.1)
          (hpiTrajectoryFubiniCoord p.2.1) - (hpiTrajectoryFubiniCoord p.2.1).2.q)
  have hpos : Continuous posFn := by
    change Continuous (fun p : (ℝ × (GKEK.Pos d × GKEK.Pos d)) ×
      ((ℝ × (GKEK.Pos d × GKEK.Pos d)) × ℝ) =>
      (hpiTrajectoryFubiniCoord p.2.1).2.q + p.2.2 •
        (hpiTrajectoryFubiniX ε (hpiTrajectoryFubiniCoord p.1)
          (hpiTrajectoryFubiniCoord p.2.1) - (hpiTrajectoryFubiniCoord p.2.1).2.q))
    fun_prop [hpiTrajectoryFubiniX, hpiTrajectoryFubiniCoord,
      GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
  have hmk : Continuous (fun qv : GKEK.Pos d × GKEK.Pos d =>
      GKEK.Phase.mk qv.1 qv.2) := by
    change Continuous (WithLp.toLp (2 : ENNReal))
    exact WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)
  have hphase : ContinuousOn (fun p => GKEK.Phase.mk (posFn p)
      (hpiTrajectoryFubiniW ε (hpiTrajectoryFubiniCoord p.1)
        (hpiTrajectoryFubiniCoord p.2.1))) S := by
    exact hmk.comp_continuousOn (hpos.continuousOn.prodMk hW)
  change ContinuousOn (fun p => (timeFn p,
    GKEK.Phase.mk (posFn p)
      (hpiTrajectoryFubiniW ε (hpiTrajectoryFubiniCoord p.1)
        (hpiTrajectoryFubiniCoord p.2.1)))) S
  exact htime.continuousOn.prodMk hphase

private noncomputable def hpiTrajectoryFubiniKernel {d : ℕ} (ε : ℝ)
    (H : ℝ × GKEK.Phase d → ℝ) (ϕ : GKEK.Phase d → ℝ)
    (p : (ℝ × (GKEK.Pos d × GKEK.Pos d)) ×
      ((ℝ × (GKEK.Pos d × GKEK.Pos d)) × ℝ)) : ℝ :=
  (p.1.1 - p.2.1.1) *
    H (hpiTrajectoryFubiniPathCoord ε p.1 p.2.1 p.2.2) *
      ϕ (GKEK.Phase.mk p.2.1.2.1 p.2.1.2.2)

private theorem hpiTrajectoryFubiniKernelContinuousOn {d : ℕ} {ε η : ℝ}
    (hη : 0 < η) (H : ℝ × GKEK.Phase d → ℝ)
    (hH : Continuous H) (ϕ : GKEK.Phase d → ℝ) (hϕ : Continuous ϕ) :
    ContinuousOn (hpiTrajectoryFubiniKernel ε H ϕ)
      (hpiTrajectoryFubiniOuterBox η ×ˢ
        (hpiTrajectoryFubiniPastBox ×ˢ Set.Icc (0 : ℝ) 1)) := by
  let S := hpiTrajectoryFubiniOuterBox (d := d) η ×ˢ
    (hpiTrajectoryFubiniPastBox (d := d) ×ˢ Set.Icc (0 : ℝ) 1)
  have hpath := hpiTrajectoryFubiniPathCoordContinuousOn (d := d) (ε := ε)
    (η := η) hη
  have hgap : Continuous (fun p :
      (ℝ × (GKEK.Pos d × GKEK.Pos d)) ×
        ((ℝ × (GKEK.Pos d × GKEK.Pos d)) × ℝ) => p.1.1 - p.2.1.1) := by
    fun_prop
  have hϕcomp : Continuous (fun p :
      (ℝ × (GKEK.Pos d × GKEK.Pos d)) ×
        ((ℝ × (GKEK.Pos d × GKEK.Pos d)) × ℝ) =>
      ϕ (GKEK.Phase.mk p.2.1.2.1 p.2.1.2.2)) := by
    exact hϕ.comp (hpiTrajectoryFubiniMkContinuous.comp
      (continuous_snd.comp (continuous_fst.comp continuous_snd)))
  change ContinuousOn (fun p => (p.1.1 - p.2.1.1) *
    H (hpiTrajectoryFubiniPathCoord ε p.1 p.2.1 p.2.2) *
      ϕ (GKEK.Phase.mk p.2.1.2.1 p.2.1.2.2)) S
  exact (hgap.continuousOn.mul (hH.comp_continuousOn hpath)).mul
    hϕcomp.continuousOn

private noncomputable def hpiTrajectoryFubiniSpatialAverage {d : ℕ} (ε : ℝ)
    (H : ℝ × GKEK.Phase d → ℝ) (ϕ : GKEK.Phase d → ℝ)
    (a : ℝ × (GKEK.Pos d × GKEK.Pos d)) (s τ : ℝ) : ℝ :=
  ∫ yw in Metric.ball (0 : GKEK.Pos d) 1 ×ˢ Metric.ball 0 1,
    H (hpiTrajectoryFubiniPath ε (hpiTrajectoryFubiniCoord a)
      (hpiTrajectoryFubiniCoord (s, yw)) τ) *
      ϕ (GKEK.Phase.mk yw.1 yw.2) ∂volume

private theorem hpiTrajectoryFubiniKClosed {d : ℕ} (η : ℝ) :
    IsClosed (hpiTrajectoryFubiniK (d := d) η) := by
  have ht : IsClosed {z : ℝ × GKEK.Phase d | z.1 ∈ Set.Icc (-3 : ℝ) (-η)} :=
    isClosed_Icc.preimage continuous_fst
  have hq : IsClosed {z : ℝ × GKEK.Phase d |
      z.2.q ∈ Metric.closedBall (0 : GKEK.Pos d) 2} :=
    Metric.isClosed_closedBall.preimage (by
      exact ((WithLp.continuous_fst (p := (2 : ENNReal))
        (α := GKEK.Pos d) (β := GKEK.Pos d) :
        Continuous (fun z : GKEK.Phase d => WithLp.fst z)).comp continuous_snd))
  have hp : IsClosed {z : ℝ × GKEK.Phase d |
      z.2.p ∈ Metric.closedBall (0 : GKEK.Pos d) 3} :=
    Metric.isClosed_closedBall.preimage (by
      exact ((WithLp.continuous_snd (p := (2 : ENNReal))
        (α := GKEK.Pos d) (β := GKEK.Pos d) :
        Continuous (fun z : GKEK.Phase d => WithLp.snd z)).comp continuous_snd))
  change IsClosed ({z : ℝ × GKEK.Phase d | z.1 ∈ Set.Icc (-3 : ℝ) (-η)} ∩
    ({z | z.2.q ∈ Metric.closedBall (0 : GKEK.Pos d) 2} ∩
      {z | z.2.p ∈ Metric.closedBall (0 : GKEK.Pos d) 3}))
  exact ht.inter (hq.inter hp)

private theorem hpiTrajectoryFubiniExtend {d : ℕ} (η : ℝ)
    (H : ℝ × GKEK.Phase d → ℝ) (hH : ContinuousOn H (hpiTrajectoryFubiniK η)) :
    ∃ Hbar : ℝ × GKEK.Phase d → ℝ, Continuous Hbar ∧
      ∀ z ∈ hpiTrajectoryFubiniK η, Hbar z = H z := by
  let K := hpiTrajectoryFubiniK (d := d) η
  let f : C(K, ℝ) := ⟨fun z => H z.1, by
    exact hH.comp_continuous continuous_subtype_val (fun z => z.2)⟩
  obtain ⟨F, hF⟩ := f.exists_extension' (hpiTrajectoryFubiniKClosed η).isClosedEmbedding_subtypeVal
  refine ⟨F, F.continuous, ?_⟩
  intro z hz
  have h := congrFun hF ⟨z, hz⟩
  exact h

private theorem hpiTrajectoryFubiniPath_mem {d : ℕ} {ε η : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (_hη : 0 < η)
    (z z' : ℝ × GKEK.Phase d)
    (hz : z ∈ GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) ∩ {z | z.1 ≤ -η})
    (hz' : z' ∈ GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (-2, GKEK.Phase.mk 0 0))
    (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    hpiTrajectoryFubiniPath ε z z' τ ∈ hpiTrajectoryFubiniK η := by
  rcases hz with ⟨hz, hzt⟩
  have hz'coords : -1 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < 1 ∧ ‖z.2.p‖ < 1 := by
    simpa [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
      GKEK.Phase.mk] using hz
  have hz'past : -3 < z'.1 ∧ z'.1 ≤ -2 ∧
      ‖z'.2.q‖ < 1 ∧ ‖z'.2.p‖ < 1 := by
    have hraw : -2 - 1 < z'.1 ∧ z'.1 ≤ -2 ∧
        ‖z'.2.q‖ < 1 ∧ ‖z'.2.p‖ < 1 := by
      simpa [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
        GKEK.Phase.mk] using hz'
    norm_num at hraw ⊢
    exact hraw
  rcases hz'coords with ⟨htlo, hthi, hq, hv⟩
  rcases hz'past with ⟨hslo, hshi, hy, hw⟩
  change z.1 ≤ -η at hzt
  have hη1 : η < 1 := by linarith
  have hgap : 1 ≤ z.1 - z'.1 ∧ z.1 - z'.1 ≤ 3 := by constructor <;> linarith
  have htau0 : 0 ≤ τ := hτ.1
  have htau1 : τ ≤ 1 := hτ.2
  have hX : ‖hpiTrajectoryFubiniX ε z z'‖ ≤ 2 := by
    dsimp [hpiTrajectoryFubiniX]
    have heps : |ε| ≤ 1 := by rw [abs_of_pos hε]; exact hε1.le
    calc
      _ ≤ ‖z.2.q‖ + ‖ε • z'.2.p‖ := norm_add_le _ _
      _ = ‖z.2.q‖ + |ε| * ‖z'.2.p‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 2 := by nlinarith [norm_nonneg z'.2.p]
  have hW : ‖hpiTrajectoryFubiniW ε z z'‖ ≤ 3 := by
    dsimp [hpiTrajectoryFubiniW]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith [hgap.1]))]
    have hInv : (z.1 - z'.1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hgap.1
    have hXY : ‖hpiTrajectoryFubiniX ε z z' - z'.2.q‖ ≤ 3 := by
      calc
        _ ≤ ‖hpiTrajectoryFubiniX ε z z'‖ + ‖z'.2.q‖ := norm_sub_le _ _
        _ ≤ 3 := by linarith [hX]
    nlinarith [norm_nonneg (hpiTrajectoryFubiniX ε z z' - z'.2.q)]
  have hpos : ‖z'.2.q + τ •
      (hpiTrajectoryFubiniX ε z z' - z'.2.q)‖ ≤ 2 := by
    have hconv : z'.2.q + τ •
        (hpiTrajectoryFubiniX ε z z' - z'.2.q) =
          (1 - τ) • z'.2.q + τ • hpiTrajectoryFubiniX ε z z' := by
      module
    calc
      _ = ‖(1 - τ) • z'.2.q + τ • hpiTrajectoryFubiniX ε z z'‖ := by rw [hconv]
      _ ≤ ‖(1 - τ) • z'.2.q‖ + ‖τ • hpiTrajectoryFubiniX ε z z'‖ := norm_add_le _ _
      _ = |1 - τ| * ‖z'.2.q‖ + |τ| * ‖hpiTrajectoryFubiniX ε z z'‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (1 - τ) * 1 + τ * 2 := by
        rw [abs_of_nonneg (sub_nonneg.mpr htau1), abs_of_nonneg htau0]
        nlinarith [norm_nonneg z'.2.q, norm_nonneg (hpiTrajectoryFubiniX ε z z')]
      _ ≤ 2 := by nlinarith
  have htime := show -3 ≤ z'.1 + τ * (z.1 - z'.1) ∧
      z'.1 + τ * (z.1 - z'.1) ≤ -η from by
    constructor
    · have hs : 0 ≤ z'.1 + 3 := by linarith [hslo]
      have ht : 0 ≤ z.1 + 3 := by linarith [htlo]
      have ha := mul_nonneg (sub_nonneg.mpr htau1) hs
      have hb := mul_nonneg htau0 ht
      nlinarith
    · have hs : 0 ≤ -η - z'.1 := by linarith [hη1, hshi]
      have ht : 0 ≤ -η - z.1 := by linarith [hzt]
      have ha := mul_nonneg (sub_nonneg.mpr htau1) hs
      have hb := mul_nonneg htau0 ht
      nlinarith
  refine ⟨?_, ?_, ?_⟩
  · simpa [hpiTrajectoryFubiniPath, Set.mem_Icc] using htime
  · simpa [hpiTrajectoryFubiniPath, GKEK.Phase.q, GKEK.Phase.mk,
      Metric.mem_closedBall, dist_zero_right] using hpos
  · simpa [hpiTrajectoryFubiniPath, hpiTrajectoryFubiniW,
      GKEK.Phase.p, GKEK.Phase.mk, Metric.mem_closedBall, dist_zero_right] using hW

private theorem hpiTrajectoryFubiniPathBox_mem {d : ℕ} {ε η : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η)
    (a : ℝ × (GKEK.Pos d × GKEK.Pos d))
    (ha : a ∈ hpiTrajectoryFubiniOuterBox η)
    (b : ℝ × (GKEK.Pos d × GKEK.Pos d))
    (hb : b ∈ hpiTrajectoryFubiniPastBox (d := d))
    (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    hpiTrajectoryFubiniPath ε (hpiTrajectoryFubiniCoord a)
      (hpiTrajectoryFubiniCoord b) τ ∈ hpiTrajectoryFubiniK η := by
  rcases ha with ⟨⟨htlo, htup⟩, ⟨hx, hv⟩⟩
  rcases hb with ⟨⟨hslo, hsup⟩, ⟨hy, hw⟩⟩
  have hx' : ‖a.2.1‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hv' : ‖a.2.2‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
  have hy' : ‖b.2.1‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hw' : ‖b.2.2‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
  have hη1 : η ≤ 1 := by linarith [htlo, htup, hη]
  have hgap : 1 ≤ a.1 - b.1 ∧ a.1 - b.1 ≤ 3 := by constructor <;> linarith
  have htau0 : 0 ≤ τ := hτ.1
  have htau1 : τ ≤ 1 := hτ.2
  have heps : |ε| ≤ 1 := by rw [abs_of_pos hε]; exact hε1.le
  have hX : ‖hpiTrajectoryFubiniX ε
      (hpiTrajectoryFubiniCoord a) (hpiTrajectoryFubiniCoord b)‖ ≤ 2 := by
    dsimp [hpiTrajectoryFubiniX, hpiTrajectoryFubiniCoord]
    calc
      ‖a.2.1 + ε • b.2.2‖ ≤ ‖a.2.1‖ + ‖ε • b.2.2‖ := norm_add_le _ _
      _ = ‖a.2.1‖ + |ε| * ‖b.2.2‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 2 := by nlinarith [norm_nonneg b.2.2]
  have hX' : ‖a.2.1 + ε • b.2.2‖ ≤ 2 := by
    simpa [hpiTrajectoryFubiniX, hpiTrajectoryFubiniCoord,
      GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hX
  have hW : ‖hpiTrajectoryFubiniW ε
      (hpiTrajectoryFubiniCoord a) (hpiTrajectoryFubiniCoord b)‖ ≤ 3 := by
    dsimp [hpiTrajectoryFubiniW, hpiTrajectoryFubiniX, hpiTrajectoryFubiniCoord]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith [hgap.1]))]
    have hInv : (a.1 - b.1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hgap.1
    have hXY : ‖a.2.1 + ε • b.2.2 - b.2.1‖ ≤ 3 := by
      calc
        _ ≤ ‖a.2.1 + ε • b.2.2‖ + ‖b.2.1‖ := norm_sub_le _ _
        _ ≤ 3 := by linarith [hX', hy']
    calc
      (a.1 - b.1)⁻¹ * ‖a.2.1 + ε • b.2.2 - b.2.1‖ ≤ 1 * 3 :=
        mul_le_mul hInv hXY (norm_nonneg _) (by norm_num)
      _ = 3 := by norm_num
  have hpos : ‖b.2.1 + τ •
      (a.2.1 + ε • b.2.2 - b.2.1)‖ ≤ 2 := by
    have hconv : b.2.1 + τ • (a.2.1 + ε • b.2.2 - b.2.1) =
        (1 - τ) • b.2.1 + τ • (a.2.1 + ε • b.2.2) := by module
    calc
      _ = ‖(1 - τ) • b.2.1 + τ • (a.2.1 + ε • b.2.2)‖ := by rw [hconv]
      _ ≤ ‖(1 - τ) • b.2.1‖ + ‖τ • (a.2.1 + ε • b.2.2)‖ := norm_add_le _ _
      _ = |1 - τ| * ‖b.2.1‖ + |τ| * ‖a.2.1 + ε • b.2.2‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (1 - τ) * 1 + τ * 2 := by
        rw [abs_of_nonneg (sub_nonneg.mpr htau1), abs_of_nonneg htau0]
        nlinarith [hy', hX']
      _ ≤ 2 := by nlinarith
  have htime : -3 ≤ b.1 + τ * (a.1 - b.1) ∧
      b.1 + τ * (a.1 - b.1) ≤ -η := by
    constructor
    · have hs : 0 ≤ b.1 + 3 := by linarith [hslo]
      have ht : 0 ≤ a.1 + 3 := by linarith [htlo, hη]
      have h₁ := mul_nonneg (sub_nonneg.mpr htau1) hs
      have h₂ := mul_nonneg htau0 ht
      nlinarith
    · have hs : 0 ≤ -η - b.1 := by linarith [hsup, hη1]
      have ht : 0 ≤ -η - a.1 := by linarith [htup]
      have h₁ := mul_nonneg (sub_nonneg.mpr htau1) hs
      have h₂ := mul_nonneg htau0 ht
      nlinarith
  refine ⟨?_, ?_, ?_⟩
  · simpa [hpiTrajectoryFubiniPath, hpiTrajectoryFubiniCoord, Set.mem_Icc] using htime
  · simpa [hpiTrajectoryFubiniPath, hpiTrajectoryFubiniCoord,
      hpiTrajectoryFubiniX, GKEK.Phase.q, GKEK.Phase.p,
      GKEK.Phase.mk, Metric.mem_closedBall,
      dist_zero_right] using hpos
  · simpa [hpiTrajectoryFubiniPath, hpiTrajectoryFubiniW,
      hpiTrajectoryFubiniX, hpiTrajectoryFubiniCoord,
      GKEK.Phase.p, GKEK.Phase.q, GKEK.Phase.mk,
      Metric.mem_closedBall, dist_zero_right] using hW

/-- A step in the proof of the kinetic Poincaré inequality with error. -/
theorem hpi_trajectory_past_average_fubini {d : ℕ} (ε η : ℝ)
    (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η)
    (H : (ℝ × GKEK.Phase d) → ℝ) (ϕ : GKEK.Phase d → ℝ) (hϕ : Continuous ϕ) :
    let E : Set (ℝ × GKEK.Phase d) :=
      GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0) ∩ {z | z.1 ≤ -η}
    let Qpast : Set (ℝ × GKEK.Phase d) :=
      GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (-2, GKEK.Phase.mk 0 0)
    let B₁ : Set (GKEK.Pos d) := Metric.ball 0 1
    let K : Set (ℝ × GKEK.Phase d) :=
      {z | -3 ≤ z.1 ∧ z.1 ≤ -η ∧ ‖z.2.q‖ ≤ 2 ∧ ‖z.2.p‖ ≤ 3}
    let X : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) → GKEK.Pos d :=
      fun z z' => z.2.q + ε • z'.2.p
    let W : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) → GKEK.Pos d :=
      fun z z' => (z.1 - z'.1)⁻¹ • (X z z' - z'.2.q)
    let γ : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) → ℝ →
        ℝ × GKEK.Phase d := fun z z' τ =>
      (z'.1 + τ * (z.1 - z'.1),
        GKEK.Phase.mk (z'.2.q + τ • (X z z' - z'.2.q)) (W z z'))
    let D : (ℝ × GKEK.Phase d) → ℝ := fun z =>
      ∫ z' in Qpast, ((z.1 - z'.1) *
        ∫ τ in Set.Icc (0 : ℝ) 1, H (γ z z' τ) ∂volume) * ϕ z'.2 ∂volume
    ContinuousOn H K →
      IntegrableOn D E volume ∧
        (∫ z in E, |D z| ∂volume) ≤
          3 * ((volume : Measure (GKEK.Pos d)) B₁).toReal *
            ∫ t in Set.Ioc (-1 : ℝ) (-η),
              ∫ s in Set.Ioc (-3 : ℝ) (-2),
                ∫ τ in Set.Icc (0 : ℝ) 1,
                  ∫ x in B₁,
                    |∫ yw in B₁ ×ˢ B₁,
                      H (γ (t, GKEK.Phase.mk x 0)
                          (s, GKEK.Phase.mk yw.1 yw.2) τ) *
                        ϕ (GKEK.Phase.mk yw.1 yw.2) ∂volume|
                    ∂volume ∂volume ∂volume ∂volume := by
  classical
  intro E Qpast B₁ K X W γ D hH
  let Ecoord : Set (ℝ × (GKEK.Pos d × GKEK.Pos d)) :=
    Set.Ioc (-1 : ℝ) (-η) ×ˢ (B₁ ×ˢ B₁)
  let Pcoord : Set (ℝ × (GKEK.Pos d × GKEK.Pos d)) :=
    Set.Ioc (-3 : ℝ) (-2) ×ˢ (B₁ ×ˢ B₁)
  have hEcoord : hpiTrajectoryFubiniCoord ⁻¹' E = Ecoord := by
    simpa [Ecoord, B₁, E] using hpiTrajectoryFubiniECoords η hη
  have hPcoord : hpiTrajectoryFubiniCoord ⁻¹' Qpast = Pcoord := by
    simpa [Pcoord, B₁, Qpast] using hpiTrajectoryFubiniPastCoords
  have hKeq : K = hpiTrajectoryFubiniK η := by
    ext z
    simp [K, hpiTrajectoryFubiniK, Set.mem_Icc, Metric.mem_closedBall,
      dist_zero_right, and_assoc]
  have hH' : ContinuousOn H (hpiTrajectoryFubiniK η) := by
    simpa [hKeq] using hH
  obtain ⟨Hbar, hHbarCont, hHbarEq⟩ := hpiTrajectoryFubiniExtend η H hH'
  have hEsub : Ecoord ⊆ hpiTrajectoryFubiniOuterBox η := by
    intro a ha
    rcases ha with ⟨⟨hta, htaη⟩, ⟨hx, hv⟩⟩
    exact ⟨⟨hta.le, htaη⟩,
      ⟨Metric.ball_subset_closedBall hx, Metric.ball_subset_closedBall hv⟩⟩
  have hPsub : Pcoord ⊆ hpiTrajectoryFubiniPastBox := by
    intro a ha
    rcases ha with ⟨⟨hta, hta₂⟩, ⟨hx, hv⟩⟩
    exact ⟨⟨hta.le, hta₂⟩,
      ⟨Metric.ball_subset_closedBall hx, Metric.ball_subset_closedBall hv⟩⟩
  let ParamBox : Set ((ℝ × (GKEK.Pos d × GKEK.Pos d)) ×
      ((ℝ × (GKEK.Pos d × GKEK.Pos d)) × ℝ)) :=
    hpiTrajectoryFubiniOuterBox (d := d) η ×ˢ
      (hpiTrajectoryFubiniPastBox (d := d) ×ˢ Set.Icc (0 : ℝ) 1)
  let ParamActual : Set ((ℝ × (GKEK.Pos d × GKEK.Pos d)) ×
      ((ℝ × (GKEK.Pos d × GKEK.Pos d)) × ℝ)) :=
    Ecoord ×ˢ (Pcoord ×ˢ Set.Icc (0 : ℝ) 1)
  have hParamCompact : IsCompact ParamBox :=
    hpiTrajectoryFubiniOuterBoxCompact η |>.prod
      (hpiTrajectoryFubiniPastBoxCompact.prod isCompact_Icc)
  have hParamSub : ParamActual ⊆ ParamBox := by
    exact Set.prod_mono hEsub (Set.prod_mono hPsub (subset_rfl))
  have hKernelCont := hpiTrajectoryFubiniKernelContinuousOn (ε := ε) hη Hbar
    hHbarCont ϕ hϕ
  have hKernelIntOn : IntegrableOn (hpiTrajectoryFubiniKernel ε Hbar ϕ)
      ParamBox volume := hKernelCont.integrableOn_compact hParamCompact
  have hKernelIntActual : IntegrableOn (hpiTrajectoryFubiniKernel ε Hbar ϕ)
      ParamActual volume := hKernelIntOn.mono_set hParamSub
  have hParamMeasure :
      ((volume : Measure (ℝ × (GKEK.Pos d × GKEK.Pos d))).restrict Ecoord).prod
        (((volume : Measure (ℝ × (GKEK.Pos d × GKEK.Pos d))).restrict Pcoord).prod
          ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) =
        (volume : Measure ((ℝ × (GKEK.Pos d × GKEK.Pos d)) ×
          ((ℝ × (GKEK.Pos d × GKEK.Pos d)) × ℝ))).restrict ParamActual := by
    calc
      _ = ((volume : Measure (ℝ × (GKEK.Pos d × GKEK.Pos d))).prod
          ((volume : Measure (ℝ × (GKEK.Pos d × GKEK.Pos d))).prod
            (volume : Measure ℝ))).restrict ParamActual :=
        hpiTrajectoryFubiniProdRestrict Ecoord Pcoord (Set.Icc (0 : ℝ) 1)
      _ = _ := by
        rw [Measure.volume_eq_prod (ℝ × (GKEK.Pos d × GKEK.Pos d))
            ((ℝ × (GKEK.Pos d × GKEK.Pos d)) × ℝ),
          Measure.volume_eq_prod (ℝ × (GKEK.Pos d × GKEK.Pos d)) ℝ]
  have hKernelIntProd : Integrable (hpiTrajectoryFubiniKernel ε Hbar ϕ)
      (((volume : Measure (ℝ × (GKEK.Pos d × GKEK.Pos d))).restrict Ecoord).prod
        (((volume : Measure (ℝ × (GKEK.Pos d × GKEK.Pos d))).restrict Pcoord).prod
          ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))) := by
    rw [hParamMeasure]
    exact hKernelIntActual
  let J : ℝ × (GKEK.Pos d × GKEK.Pos d) → ℝ := fun a =>
    ∫ u, hpiTrajectoryFubiniKernel ε Hbar ϕ (a, u) ∂
      (((volume : Measure (ℝ × (GKEK.Pos d × GKEK.Pos d))).restrict Pcoord).prod
        ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))
  have hJint : Integrable J
      ((volume : Measure (ℝ × (GKEK.Pos d × GKEK.Pos d))).restrict Ecoord) := by
    simpa [J] using hKernelIntProd.integral_prod_left
  have hEmeas : MeasurableSet Ecoord := by
    dsimp [Ecoord, B₁]
    exact measurableSet_Ioc.prod (Metric.isOpen_ball.measurableSet.prod
      Metric.isOpen_ball.measurableSet)
  have hPmeas : MeasurableSet Pcoord := by
    dsimp [Pcoord, B₁]
    exact measurableSet_Ioc.prod (Metric.isOpen_ball.measurableSet.prod
      Metric.isOpen_ball.measurableSet)
  have hKernelSection := hKernelIntProd.prod_right_ae
  have hDcoordEq : (fun a => D (hpiTrajectoryFubiniCoord a)) =ᵐ[
      (volume : Measure (ℝ × (GKEK.Pos d × GKEK.Pos d))).restrict Ecoord] J := by
    filter_upwards [hKernelSection, ae_restrict_mem hEmeas] with a haInt ha
    have hDcoordFormula : D (hpiTrajectoryFubiniCoord a) =
        ∫ b in Pcoord,
          ((a.1 - b.1) *
            ∫ τ in Set.Icc (0 : ℝ) 1,
              H (γ (hpiTrajectoryFubiniCoord a)
                (hpiTrajectoryFubiniCoord b) τ) ∂volume) *
              ϕ (hpiTrajectoryFubiniCoord b).2 ∂volume := by
      change ∫ z' in Qpast,
          ((a.1 - z'.1) *
            ∫ τ in Set.Icc (0 : ℝ) 1,
              H (γ (hpiTrajectoryFubiniCoord a) z' τ) ∂volume) *
              ϕ z'.2 ∂volume = _
      rw [hpiTrajectoryFubiniSetIntegralCoord Qpast]
      rw [hPcoord]
      simp [hpiTrajectoryFubiniCoord]
    have hinner (b : ℝ × (GKEK.Pos d × GKEK.Pos d)) (hb : b ∈ Pcoord) :
        ((a.1 - b.1) *
          ∫ τ in Set.Icc (0 : ℝ) 1,
            H (γ (hpiTrajectoryFubiniCoord a)
              (hpiTrajectoryFubiniCoord b) τ) ∂volume) *
            ϕ (hpiTrajectoryFubiniCoord b).2 =
          ∫ τ in Set.Icc (0 : ℝ) 1,
            hpiTrajectoryFubiniKernel ε Hbar ϕ (a, (b, τ)) ∂volume := by
      have hpathEq (τ : ℝ) :
          γ (hpiTrajectoryFubiniCoord a) (hpiTrajectoryFubiniCoord b) τ =
            hpiTrajectoryFubiniPath ε (hpiTrajectoryFubiniCoord a)
              (hpiTrajectoryFubiniCoord b) τ := by
        simp [γ, X, W, hpiTrajectoryFubiniPath, hpiTrajectoryFubiniX,
          hpiTrajectoryFubiniW, hpiTrajectoryFubiniCoord]
      have hHtau (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
          H (γ (hpiTrajectoryFubiniCoord a)
              (hpiTrajectoryFubiniCoord b) τ) =
            Hbar (hpiTrajectoryFubiniPath ε (hpiTrajectoryFubiniCoord a)
              (hpiTrajectoryFubiniCoord b) τ) := by
        rw [hpathEq]
        exact (hHbarEq _ (hpiTrajectoryFubiniPathBox_mem hε hε1 hη a
          (hEsub ha) b (hPsub hb) τ hτ)).symm
      have hHintegral :
          (∫ τ in Set.Icc (0 : ℝ) 1,
            H (γ (hpiTrajectoryFubiniCoord a)
              (hpiTrajectoryFubiniCoord b) τ) ∂volume) =
            ∫ τ in Set.Icc (0 : ℝ) 1,
              Hbar (hpiTrajectoryFubiniPath ε (hpiTrajectoryFubiniCoord a)
                (hpiTrajectoryFubiniCoord b) τ) ∂volume := by
        exact setIntegral_congr_fun measurableSet_Icc hHtau
      have hkernel :
          (∫ τ in Set.Icc (0 : ℝ) 1,
            hpiTrajectoryFubiniKernel ε Hbar ϕ (a, (b, τ)) ∂volume) =
            ((a.1 - b.1) *
              ∫ τ in Set.Icc (0 : ℝ) 1,
                Hbar (hpiTrajectoryFubiniPath ε
                  (hpiTrajectoryFubiniCoord a)
                  (hpiTrajectoryFubiniCoord b) τ) ∂volume) *
              ϕ (hpiTrajectoryFubiniCoord b).2 := by
        change (∫ τ in Set.Icc (0 : ℝ) 1,
          ((a.1 - b.1) *
            Hbar (hpiTrajectoryFubiniPath ε (hpiTrajectoryFubiniCoord a)
              (hpiTrajectoryFubiniCoord b) τ)) *
            ϕ (hpiTrajectoryFubiniCoord b).2 ∂volume) = _
        rw [integral_mul_const, integral_const_mul]
      rw [hHintegral]
      exact hkernel.symm
    have hDcoordKernel : D (hpiTrajectoryFubiniCoord a) =
        ∫ b, ∫ τ, hpiTrajectoryFubiniKernel ε Hbar ϕ (a, (b, τ))
          ∂((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
          ∂((volume : Measure (ℝ × (GKEK.Pos d × GKEK.Pos d))).restrict Pcoord) := by
      rw [hDcoordFormula]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hPmeas] with b hb
      exact hinner b hb
    have hFubini :
        (∫ u, hpiTrajectoryFubiniKernel ε Hbar ϕ (a, u)
          ∂((volume : Measure (ℝ × (GKEK.Pos d × GKEK.Pos d))).restrict Pcoord).prod
            ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) =
          ∫ b, ∫ τ, hpiTrajectoryFubiniKernel ε Hbar ϕ (a, (b, τ))
            ∂((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
            ∂((volume : Measure (ℝ × (GKEK.Pos d × GKEK.Pos d))).restrict Pcoord) := by
      exact integral_prod (fun u => hpiTrajectoryFubiniKernel ε Hbar ϕ (a, u)) haInt
    change D (hpiTrajectoryFubiniCoord a) = J a
    dsimp [J]
    exact hDcoordKernel.trans hFubini.symm
  have hDcoordInt : Integrable (fun a => D (hpiTrajectoryFubiniCoord a))
      ((volume : Measure (ℝ × (GKEK.Pos d × GKEK.Pos d))).restrict Ecoord) := by
    exact hJint.congr hDcoordEq.symm
  have hDint : IntegrableOn D E (volume : Measure (ℝ × GKEK.Phase d)) := by
    have hDcoordInt' : IntegrableOn (D ∘ hpiTrajectoryFubiniCoord)
        (hpiTrajectoryFubiniCoord ⁻¹' E)
        (volume : Measure (ℝ × (GKEK.Pos d × GKEK.Pos d))) := by
      change Integrable (fun a => D (hpiTrajectoryFubiniCoord a))
        ((volume : Measure (ℝ × (GKEK.Pos d × GKEK.Pos d))).restrict
          (hpiTrajectoryFubiniCoord ⁻¹' E))
      rw [hEcoord]
      exact hDcoordInt
    apply (hpiTrajectoryFubiniCoordMeasurePreserving.integrableOn_comp_preimage
      hpiTrajectoryFubiniCoordMeasurableEmbedding).mp
    exact hDcoordInt'
  have hLHScoord :
      (∫ z in E, |D z| ∂(volume : Measure (ℝ × GKEK.Phase d))) =
        ∫ a in Ecoord, |J a| ∂(volume : Measure (ℝ × (GKEK.Pos d × GKEK.Pos d))) := by
    rw [hpiTrajectoryFubiniSetIntegralCoord E (fun z => |D z|), hEcoord]
    apply integral_congr_ae
    filter_upwards [hDcoordEq] with a ha
    simp [ha]
  let Ptime : Set ℝ := Set.Ioc (-3 : ℝ) (-2)
  let Pspace : Set (GKEK.Pos d × GKEK.Pos d) := B₁ ×ˢ B₁
  let μtime : Measure ℝ := (volume : Measure ℝ).restrict Ptime
  let μspace : Measure (GKEK.Pos d × GKEK.Pos d) :=
    (volume : Measure (GKEK.Pos d × GKEK.Pos d)).restrict Pspace
  let μtau : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  have hPmeasure :
      (volume : Measure (ℝ × (GKEK.Pos d × GKEK.Pos d))).restrict Pcoord =
        μtime.prod μspace := by
    change (volume : Measure (ℝ × (GKEK.Pos d × GKEK.Pos d))).restrict
        (Ptime ×ˢ Pspace) =
      ((volume : Measure ℝ).restrict Ptime).prod
        ((volume : Measure (GKEK.Pos d × GKEK.Pos d)).restrict Pspace)
    calc
      _ = ((volume : Measure ℝ).prod
          (volume : Measure (GKEK.Pos d × GKEK.Pos d))).restrict (Ptime ×ˢ Pspace) := by
        rw [Measure.volume_eq_prod]
      _ = _ := by rw [← Measure.prod_restrict Ptime Pspace]
  have hJrepr : ∀ᵐ a ∂((volume : Measure (ℝ × (GKEK.Pos d × GKEK.Pos d))).restrict Ecoord),
      J a = ∫ s, ∫ τ,
        (a.1 - s) * hpiTrajectoryFubiniSpatialAverage ε Hbar ϕ a s τ
          ∂μtau ∂μtime := by
    filter_upwards [hKernelSection, ae_restrict_mem hEmeas] with a haInt ha
    let e₁ : ((ℝ × (GKEK.Pos d × GKEK.Pos d)) × ℝ) ≃ᵐ
        ℝ × ((GKEK.Pos d × GKEK.Pos d) × ℝ) := MeasurableEquiv.prodAssoc
    let e₂ : ℝ × ((GKEK.Pos d × GKEK.Pos d) × ℝ) ≃ᵐ
        ℝ × (ℝ × (GKEK.Pos d × GKEK.Pos d)) :=
      MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        MeasurableEquiv.prodComm
    let e := e₁.trans e₂
    have hMP₁ := measurePreserving_prodAssoc μtime μspace μtau
    have hMP₂ : MeasurePreserving e₂
        (μtime.prod (μspace.prod μtau)) (μtime.prod (μtau.prod μspace)) := by
      exact (MeasurePreserving.id μtime).prod (Measure.measurePreserving_swap)
    have hMP : MeasurePreserving e
        ((μtime.prod μspace).prod μtau) (μtime.prod (μtau.prod μspace)) := by
      change MeasurePreserving (e₂ ∘ e₁)
        ((μtime.prod μspace).prod μtau) (μtime.prod (μtau.prod μspace))
      exact hMP₂.comp hMP₁
    let F : (ℝ × (ℝ × (GKEK.Pos d × GKEK.Pos d))) → ℝ := fun q =>
      hpiTrajectoryFubiniKernel ε Hbar ϕ (a, ((q.1, q.2.2), q.2.1))
    have hCompEq : F ∘ e = fun u => hpiTrajectoryFubiniKernel ε Hbar ϕ (a, u) := by
      funext u
      rcases u with ⟨⟨s, yw⟩, τ⟩
      rfl
    have hFint : Integrable F (μtime.prod (μtau.prod μspace)) := by
      have hSource : Integrable
          (fun u => hpiTrajectoryFubiniKernel ε Hbar ϕ (a, u))
          ((μtime.prod μspace).prod μtau) := by
        simpa [hPmeasure, μtau] using haInt
      have hSource' : Integrable (F ∘ e) ((μtime.prod μspace).prod μtau) :=
        hSource.congr (Filter.Eventually.of_forall fun u => congrFun hCompEq.symm u)
      exact (hMP.integrable_comp_emb e.measurableEmbedding).mp hSource'
    have hMapInt : J a = ∫ q, F q ∂(μtime.prod (μtau.prod μspace)) := by
      dsimp [J]
      rw [hPmeasure]
      calc
        (∫ u, hpiTrajectoryFubiniKernel ε Hbar ϕ (a, u)
            ∂(μtime.prod μspace).prod μtau) =
            ∫ u, F (e u) ∂(μtime.prod μspace).prod μtau := by
          apply integral_congr_ae
          filter_upwards with u
          exact (congrFun hCompEq u).symm
        _ = ∫ q, F q ∂(μtime.prod (μtau.prod μspace)) := hMP.integral_comp' F
    have hIter :
        (∫ q, F q ∂(μtime.prod (μtau.prod μspace))) =
          ∫ s, ∫ τ, ∫ yw, F (s, (τ, yw)) ∂μspace ∂μtau ∂μtime := by
      calc
        _ = ∫ s, ∫ zt, F (s, zt) ∂(μtau.prod μspace) ∂μtime :=
          integral_prod F hFint
        _ = ∫ s, ∫ τ, ∫ yw, F (s, (τ, yw)) ∂μspace ∂μtau ∂μtime := by
          apply integral_congr_ae
          filter_upwards [hFint.prod_right_ae] with s hs
          exact integral_prod (fun zt => F (s, zt)) hs
    have hSpatial (s τ : ℝ) :
        (∫ yw, F (s, (τ, yw)) ∂μspace) =
          (a.1 - s) * hpiTrajectoryFubiniSpatialAverage ε Hbar ϕ a s τ := by
      change (∫ yw,
        ((a.1 - s) *
          Hbar (hpiTrajectoryFubiniPath ε (hpiTrajectoryFubiniCoord a)
            (hpiTrajectoryFubiniCoord (s, yw)) τ)) *
          ϕ (GKEK.Phase.mk yw.1 yw.2) ∂μspace) =
        (a.1 - s) * (∫ yw,
          Hbar (hpiTrajectoryFubiniPath ε (hpiTrajectoryFubiniCoord a)
            (hpiTrajectoryFubiniCoord (s, yw)) τ) *
            ϕ (GKEK.Phase.mk yw.1 yw.2) ∂μspace)
      calc
        _ = ∫ yw, (a.1 - s) *
              (Hbar (hpiTrajectoryFubiniPath ε (hpiTrajectoryFubiniCoord a)
                (hpiTrajectoryFubiniCoord (s, yw)) τ) *
                ϕ (GKEK.Phase.mk yw.1 yw.2)) ∂μspace := by
          congr 1
          funext yw
          ring
        _ = (a.1 - s) * (∫ yw,
              Hbar (hpiTrajectoryFubiniPath ε (hpiTrajectoryFubiniCoord a)
                (hpiTrajectoryFubiniCoord (s, yw)) τ) *
                ϕ (GKEK.Phase.mk yw.1 yw.2) ∂μspace) := integral_const_mul _ _
        _ = _ := by
          simp [μspace, Pspace, B₁]
    rw [hMapInt, hIter]
    apply integral_congr_ae
    filter_upwards with s
    apply integral_congr_ae
    filter_upwards with τ
    exact hSpatial s τ
  let μouter : Measure (ℝ × (GKEK.Pos d × GKEK.Pos d)) :=
    (volume : Measure (ℝ × (GKEK.Pos d × GKEK.Pos d))).restrict Ecoord
  let μpast : Measure (ℝ × (GKEK.Pos d × GKEK.Pos d)) :=
    (volume : Measure (ℝ × (GKEK.Pos d × GKEK.Pos d))).restrict Pcoord
  have hPtimeMeas : MeasurableSet Ptime := measurableSet_Ioc
  have hPspaceMeas : MeasurableSet Pspace := by
    dsimp [Pspace, B₁]
    exact Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet
  have hPastTimePairMeas : MeasurableSet
      {b : ℝ × (GKEK.Pos d × GKEK.Pos d) | b.1 ∈ Ptime} :=
    hPtimeMeas.preimage measurable_fst
  have hPastTimeAE : ∀ᵐ b ∂(μtime.prod μspace), b.1 ∈ Ptime := by
    rw [Measure.ae_prod_iff_ae_ae hPastTimePairMeas]
    filter_upwards [ae_restrict_mem hPtimeMeas] with s hs
    exact ae_of_all _ fun yw => hs
  have hPastTimeTauMeas : MeasurableSet
      {u : (ℝ × (GKEK.Pos d × GKEK.Pos d)) × ℝ | u.1.1 ∈ Ptime} := by
    exact hPtimeMeas.preimage (measurable_fst.comp measurable_fst)
  have hPastTimeTauAE : ∀ᵐ u ∂((μtime.prod μspace).prod μtau),
      u.1.1 ∈ Ptime := by
    rw [Measure.ae_prod_iff_ae_ae hPastTimeTauMeas]
    filter_upwards [hPastTimeAE] with b hb
    exact ae_of_all _ fun τ => hb
  have hOuterAE : ∀ᵐ a ∂μouter, a ∈ Ecoord := ae_restrict_mem hEmeas
  have hDomainSetMeas : MeasurableSet
      {q : (ℝ × (GKEK.Pos d × GKEK.Pos d)) ×
          ((ℝ × (GKEK.Pos d × GKEK.Pos d)) × ℝ) |
        q.1 ∈ Ecoord ∧ q.2.1.1 ∈ Ptime} := by
    exact (hEmeas.preimage measurable_fst).inter
      (hPtimeMeas.preimage
        (measurable_fst.comp (measurable_fst.comp measurable_snd)))
  have hDomainAE : ∀ᵐ q ∂(μouter.prod ((μtime.prod μspace).prod μtau)),
      q.1 ∈ Ecoord ∧ q.2.1.1 ∈ Ptime := by
    rw [Measure.ae_prod_iff_ae_ae hDomainSetMeas]
    filter_upwards [hOuterAE] with a ha
    filter_upwards [hPastTimeTauAE] with u hu
    exact ⟨ha, hu⟩
  let gapInvGlobal :
      (ℝ × (GKEK.Pos d × GKEK.Pos d)) ×
        ((ℝ × (GKEK.Pos d × GKEK.Pos d)) × ℝ) → ℝ :=
    fun q => (q.1.1 - q.2.1.1)⁻¹
  have hGapInvGlobalAEStrong : AEStronglyMeasurable gapInvGlobal
      (μouter.prod ((μtime.prod μspace).prod μtau)) := by
    exact (by fun_prop : Measurable gapInvGlobal).aestronglyMeasurable
  have hGapInvGlobalBound : ∀ᵐ q ∂(μouter.prod ((μtime.prod μspace).prod μtau)),
      ‖gapInvGlobal q‖ ≤ 1 := by
    filter_upwards [hDomainAE] with q hq
    rcases hq with ⟨ha, hb⟩
    rcases ha with ⟨⟨htlo, htup⟩, _⟩
    rcases hb with ⟨hslo, hsup⟩
    have hgap : 1 ≤ q.1.1 - q.2.1.1 := by linarith
    dsimp [gapInvGlobal]
    rw [abs_of_nonneg (inv_nonneg.mpr (by linarith))]
    exact inv_le_one_of_one_le₀ hgap
  have hKernelIntReordered : Integrable (hpiTrajectoryFubiniKernel ε Hbar ϕ)
      (μouter.prod ((μtime.prod μspace).prod μtau)) := by
    simpa [μouter, μpast, μtime, μspace, μtau, Ptime, Pspace, hPmeasure] using
      hKernelIntProd
  have hNoGapIntGlobal : Integrable
      (fun q => hpiTrajectoryFubiniKernel ε Hbar ϕ q * gapInvGlobal q)
      (μouter.prod ((μtime.prod μspace).prod μtau)) :=
    hKernelIntReordered.mul_bdd hGapInvGlobalAEStrong hGapInvGlobalBound
  let μtarget : Measure
      (((ℝ × (GKEK.Pos d × GKEK.Pos d)) ×
          (ℝ × ℝ)) × (GKEK.Pos d × GKEK.Pos d)) :=
    (μouter.prod (μtime.prod μtau)).prod μspace
  let sh₁ :
      (ℝ × (GKEK.Pos d × GKEK.Pos d)) ×
        ((ℝ × (GKEK.Pos d × GKEK.Pos d)) × ℝ) ≃ᵐ
      (ℝ × (GKEK.Pos d × GKEK.Pos d)) ×
        (ℝ × ((GKEK.Pos d × GKEK.Pos d) × ℝ)) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.prodAssoc
  let sh₂ :
      (ℝ × (GKEK.Pos d × GKEK.Pos d)) ×
        (ℝ × ((GKEK.Pos d × GKEK.Pos d) × ℝ)) ≃ᵐ
      (ℝ × (GKEK.Pos d × GKEK.Pos d)) ×
        (ℝ × (ℝ × (GKEK.Pos d × GKEK.Pos d))) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) <|
      MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.prodComm
  let sh₃ :
      (ℝ × (GKEK.Pos d × GKEK.Pos d)) ×
        (ℝ × (ℝ × (GKEK.Pos d × GKEK.Pos d))) ≃ᵐ
      (ℝ × (GKEK.Pos d × GKEK.Pos d)) ×
        ((ℝ × ℝ) × (GKEK.Pos d × GKEK.Pos d)) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.prodAssoc.symm
  let sh₄ :
      (ℝ × (GKEK.Pos d × GKEK.Pos d)) ×
        ((ℝ × ℝ) × (GKEK.Pos d × GKEK.Pos d)) ≃ᵐ
      ((ℝ × (GKEK.Pos d × GKEK.Pos d)) × (ℝ × ℝ)) ×
        (GKEK.Pos d × GKEK.Pos d) := MeasurableEquiv.prodAssoc.symm
  let shuffle := sh₁.trans (sh₂.trans (sh₃.trans sh₄))
  have hShuffleMP : MeasurePreserving shuffle
      (μouter.prod ((μtime.prod μspace).prod μtau)) μtarget := by
    have hm₁ : MeasurePreserving sh₁
        (μouter.prod ((μtime.prod μspace).prod μtau))
        (μouter.prod (μtime.prod (μspace.prod μtau))):= by
      exact (MeasurePreserving.id μouter).prod
        (measurePreserving_prodAssoc μtime μspace μtau)
    have hm₂ : MeasurePreserving sh₂
        (μouter.prod (μtime.prod (μspace.prod μtau)))
        (μouter.prod (μtime.prod (μtau.prod μspace))) := by
      exact (MeasurePreserving.id μouter).prod
        ((MeasurePreserving.id μtime).prod Measure.measurePreserving_swap)
    have hm₃ : MeasurePreserving sh₃
        (μouter.prod (μtime.prod (μtau.prod μspace)))
        (μouter.prod ((μtime.prod μtau).prod μspace)) := by
      exact (MeasurePreserving.id μouter).prod
        (measurePreserving_prodAssoc μtime μtau μspace).symm
    have hm₄ : MeasurePreserving sh₄
        (μouter.prod ((μtime.prod μtau).prod μspace)) μtarget := by
      exact (measurePreserving_prodAssoc μouter (μtime.prod μtau) μspace).symm
    change MeasurePreserving (sh₄ ∘ sh₃ ∘ sh₂ ∘ sh₁)
      (μouter.prod ((μtime.prod μspace).prod μtau)) μtarget
    exact hm₄.comp (hm₃.comp (hm₂.comp hm₁))
  let Gtarget : (((ℝ × (GKEK.Pos d × GKEK.Pos d)) × (ℝ × ℝ)) ×
      (GKEK.Pos d × GKEK.Pos d)) → ℝ := fun q =>
    Hbar (hpiTrajectoryFubiniPath ε (hpiTrajectoryFubiniCoord q.1.1)
      (hpiTrajectoryFubiniCoord (q.1.2.1, q.2)) q.1.2.2) *
      ϕ (GKEK.Phase.mk q.2.1 q.2.2)
  have hNoGapComp :
      (fun q => hpiTrajectoryFubiniKernel ε Hbar ϕ q * gapInvGlobal q) =ᵐ[
        μouter.prod ((μtime.prod μspace).prod μtau)] (Gtarget ∘ shuffle) := by
    filter_upwards [hDomainAE] with q hq
    rcases q with ⟨a, ⟨⟨s, yw⟩, τ⟩⟩
    rcases hq with ⟨ha, hb⟩
    have hgap : 1 ≤ a.1 - s := by
      rcases ha with ⟨⟨htlo, htup⟩, _⟩
      rcases hb with ⟨hslo, hsup⟩
      linarith
    have hshuffle : shuffle (a, ((s, yw), τ)) = ((a, (s, τ)), yw) := by
      rfl
    change hpiTrajectoryFubiniKernel ε Hbar ϕ (a, ((s, yw), τ)) *
      gapInvGlobal (a, ((s, yw), τ)) =
        Gtarget (shuffle (a, ((s, yw), τ)))
    rw [hshuffle]
    dsimp [gapInvGlobal, hpiTrajectoryFubiniKernel, Gtarget,
      hpiTrajectoryFubiniPathCoord, hpiTrajectoryFubiniPath,
      hpiTrajectoryFubiniCoord]
    have hgapne : a.1 - s ≠ 0 := by linarith
    field_simp
  have hGtargetInt : Integrable Gtarget μtarget := by
    have hCompInt : Integrable (Gtarget ∘ shuffle)
        (μouter.prod ((μtime.prod μspace).prod μtau)) :=
      hNoGapIntGlobal.congr hNoGapComp
    exact (hShuffleMP.integrable_comp_emb shuffle.measurableEmbedding).mp hCompInt
  have hSpatialGlobalInt : Integrable
      (fun q : (ℝ × (GKEK.Pos d × GKEK.Pos d)) × (ℝ × ℝ) =>
        hpiTrajectoryFubiniSpatialAverage ε Hbar ϕ q.1 q.2.1 q.2.2)
      (μouter.prod (μtime.prod μtau)) := by
    have hPartial := hGtargetInt.integral_prod_left
    apply hPartial.congr
    filter_upwards with q
    simp [Gtarget, hpiTrajectoryFubiniSpatialAverage, μspace, Pspace, B₁]
  let R : (ℝ × (GKEK.Pos d × GKEK.Pos d)) → ℝ := fun a =>
    ∫ q, |hpiTrajectoryFubiniSpatialAverage ε Hbar ϕ a q.1 q.2|
      ∂(μtime.prod μtau)
  have hRint : Integrable R μouter := by
    simpa [R] using hSpatialGlobalInt.norm.integral_prod_left
  have hSpatialSection := hSpatialGlobalInt.prod_right_ae
  have hJboundAE : ∀ᵐ a ∂μouter, |J a| ≤ 3 * R a := by
    filter_upwards [hJrepr, hSpatialSection, hOuterAE] with a hrepr hSsection ha
    let gap : (ℝ × ℝ) → ℝ := fun q => a.1 - q.1
    have hGapAEStrong : AEStronglyMeasurable gap (μtime.prod μtau) := by
      exact (by fun_prop : Measurable gap).aestronglyMeasurable
    have hGapBound : ∀ᵐ q ∂(μtime.prod μtau), ‖gap q‖ ≤ 3 := by
      have hGapPairMeas : MeasurableSet
          {q : ℝ × ℝ | ‖gap q‖ ≤ 3} :=
        measurableSet_le (by fun_prop) measurable_const
      rw [Measure.ae_prod_iff_ae_ae hGapPairMeas]
      filter_upwards [ae_restrict_mem hPtimeMeas] with s hs
      exact ae_of_all _ fun τ => by
        have ht : a.1 ≤ 0 := by
          rcases ha with ⟨⟨_, htaη⟩, _⟩
          linarith [hη]
        have htlo : -1 < a.1 := by
          rcases ha with ⟨⟨htlo, _⟩, _⟩
          exact htlo
        have hgap0 : 0 ≤ a.1 - s := by
          rcases hs with ⟨_, hsup⟩
          linarith
        have hgap3 : a.1 - s ≤ 3 := by
          rcases hs with ⟨hslo, _⟩
          linarith
        dsimp [gap]
        rw [abs_of_nonneg hgap0]
        exact hgap3
    have hGapSInt : Integrable (fun q => gap q *
        hpiTrajectoryFubiniSpatialAverage ε Hbar ϕ a q.1 q.2)
        (μtime.prod μtau) := hSsection.bdd_mul hGapAEStrong hGapBound
    have hJprod : J a = ∫ q,
        gap q * hpiTrajectoryFubiniSpatialAverage ε Hbar ϕ a q.1 q.2
        ∂(μtime.prod μtau) := by
      calc
        J a = ∫ s, ∫ τ,
            (a.1 - s) * hpiTrajectoryFubiniSpatialAverage ε Hbar ϕ a s τ
            ∂μtau ∂μtime := hrepr
        _ = _ := (integral_prod _ hGapSInt).symm
    have hSAbsInt : Integrable
        (fun q => |hpiTrajectoryFubiniSpatialAverage ε Hbar ϕ a q.1 q.2|)
        (μtime.prod μtau) := hSsection.norm
    calc
      |J a| = |∫ q,
          gap q * hpiTrajectoryFubiniSpatialAverage ε Hbar ϕ a q.1 q.2
          ∂(μtime.prod μtau)| := by rw [hJprod]
      _ ≤ ∫ q, |gap q *
          hpiTrajectoryFubiniSpatialAverage ε Hbar ϕ a q.1 q.2|
          ∂(μtime.prod μtau) := abs_integral_le_integral_abs
      _ ≤ ∫ q, 3 * |hpiTrajectoryFubiniSpatialAverage ε Hbar ϕ a q.1 q.2|
          ∂(μtime.prod μtau) := by
        apply integral_mono_ae hGapSInt.norm (hSAbsInt.const_mul 3)
        filter_upwards [hGapBound] with q hq
        rw [Real.norm_eq_abs, abs_mul]
        calc
          |gap q| * |hpiTrajectoryFubiniSpatialAverage ε Hbar ϕ a q.1 q.2| ≤
              3 * |hpiTrajectoryFubiniSpatialAverage ε Hbar ϕ a q.1 q.2| :=
            mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hq)
              (abs_nonneg _)
          _ = _ := rfl
      _ = 3 * R a := by
        rw [integral_const_mul]
  let Etime : Set ℝ := Set.Ioc (-1 : ℝ) (-η)
  let μEtime : Measure ℝ := volume.restrict Etime
  let μball : Measure (GKEK.Pos d) := volume.restrict B₁
  let μxv : Measure (GKEK.Pos d × GKEK.Pos d) := μball.prod μball
  let μST : Measure (ℝ × ℝ) := μtime.prod μtau
  have hOuterMeasure : μouter = μEtime.prod μxv := by
    calc
      μouter =
          ((volume : Measure ℝ).prod
            ((volume : Measure (GKEK.Pos d)).prod volume)).restrict
              (Etime ×ˢ (B₁ ×ˢ B₁)) := by
        dsimp [μouter, Ecoord, Etime]
        rw [Measure.volume_eq_prod ℝ (GKEK.Pos d × GKEK.Pos d),
          Measure.volume_eq_prod (GKEK.Pos d) (GKEK.Pos d)]
      _ = μEtime.prod μxv := by
        dsimp [μEtime, μxv, μball]
        rw [Measure.prod_restrict, Measure.prod_restrict]
  have hSourceInt : Integrable
      (fun q : (ℝ × (GKEK.Pos d × GKEK.Pos d)) × (ℝ × ℝ) =>
        |hpiTrajectoryFubiniSpatialAverage ε Hbar ϕ q.1 q.2.1 q.2.2|)
      ((μEtime.prod μxv).prod μST) := by
    rw [← hOuterMeasure]
    simpa [μST] using hSpatialGlobalInt.norm
  let μfinal : Measure (ℝ × (ℝ × (ℝ × (GKEK.Pos d × GKEK.Pos d)))) :=
    μEtime.prod (μtime.prod (μtau.prod μxv))
  let sh₁ :
      ((ℝ × (GKEK.Pos d × GKEK.Pos d)) × (ℝ × ℝ)) ≃ᵐ
        ℝ × ((GKEK.Pos d × GKEK.Pos d) × (ℝ × ℝ)) :=
    MeasurableEquiv.prodAssoc
  let sh₂ :
      (ℝ × ((GKEK.Pos d × GKEK.Pos d) × (ℝ × ℝ))) ≃ᵐ
        ℝ × ((ℝ × ℝ) × (GKEK.Pos d × GKEK.Pos d)) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.prodComm
  let sh₃ :
      (ℝ × ((ℝ × ℝ) × (GKEK.Pos d × GKEK.Pos d))) ≃ᵐ
        ℝ × (ℝ × (ℝ × (GKEK.Pos d × GKEK.Pos d))) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.prodAssoc
  let finalShuffle := sh₁.trans (sh₂.trans sh₃)
  have hFinalMP : MeasurePreserving finalShuffle
      ((μEtime.prod μxv).prod μST) μfinal := by
    have hm₁ : MeasurePreserving sh₁
        ((μEtime.prod μxv).prod μST)
        (μEtime.prod (μxv.prod μST)) :=
      measurePreserving_prodAssoc μEtime μxv μST
    have hm₂ : MeasurePreserving sh₂
        (μEtime.prod (μxv.prod μST))
        (μEtime.prod (μST.prod μxv)) := by
      exact (MeasurePreserving.id μEtime).prod Measure.measurePreserving_swap
    have hm₃ : MeasurePreserving sh₃
        (μEtime.prod (μST.prod μxv)) μfinal := by
      exact (MeasurePreserving.id μEtime).prod
        (measurePreserving_prodAssoc μtime μtau μxv)
    change MeasurePreserving (sh₃ ∘ sh₂ ∘ sh₁)
      ((μEtime.prod μxv).prod μST) μfinal
    exact hm₃.comp (hm₂.comp hm₁)
  let Fsource :
      ((ℝ × (GKEK.Pos d × GKEK.Pos d)) × (ℝ × ℝ)) → ℝ := fun q =>
    |hpiTrajectoryFubiniSpatialAverage ε Hbar ϕ q.1 q.2.1 q.2.2|
  let Ffinal : ℝ × (ℝ × (ℝ × (GKEK.Pos d × GKEK.Pos d))) → ℝ := fun q =>
    |hpiTrajectoryFubiniSpatialAverage ε Hbar ϕ
      (q.1, q.2.2.2) q.2.1 q.2.2.1|
  have hFsourceComp : Fsource =ᵐ[((μEtime.prod μxv).prod μST)]
      (Ffinal ∘ finalShuffle) := by
    filter_upwards with q
    rcases q with ⟨⟨t, xv⟩, ⟨s, τ⟩⟩
    rfl
  have hFfinalInt : Integrable Ffinal μfinal := by
    have hCompInt : Integrable (Ffinal ∘ finalShuffle)
        ((μEtime.prod μxv).prod μST) := hSourceInt.congr hFsourceComp
    exact (hFinalMP.integrable_comp_emb finalShuffle.measurableEmbedding).mp hCompInt
  have hFIntegralEq :
      (∫ q, Fsource q ∂((μEtime.prod μxv).prod μST)) =
        ∫ q, Ffinal q ∂μfinal := by
    calc
      _ = ∫ q, Ffinal (finalShuffle q) ∂((μEtime.prod μxv).prod μST) :=
        integral_congr_ae hFsourceComp
      _ = _ := hFinalMP.integral_comp' Ffinal
  have hRIntegral : (∫ a, R a ∂μouter) =
      ∫ q, Fsource q ∂((μEtime.prod μxv).prod μST) := by
    rw [hOuterMeasure]
    calc
      ∫ a, R a ∂(μEtime.prod μxv) =
          ∫ a, ∫ st, |hpiTrajectoryFubiniSpatialAverage ε Hbar ϕ
            a st.1 st.2| ∂μST ∂(μEtime.prod μxv) := by
        simp only [R, μST]
      _ = _ := (integral_prod Fsource hSourceInt).symm
  have hOuterBound :
      (∫ a in Ecoord, |J a| ∂volume) ≤
        3 * (∫ q, Ffinal q ∂μfinal) := by
    calc
      _ ≤ ∫ a, 3 * R a ∂μouter := by
        simpa [μouter] using
          (integral_mono_ae hJint.norm (hRint.const_mul 3) hJboundAE)
      _ = 3 * (∫ a, R a ∂μouter) := integral_const_mul _ _
      _ = 3 * (∫ q, Fsource q ∂((μEtime.prod μxv).prod μST)) := by
        rw [hRIntegral]
      _ = _ := by rw [hFIntegralEq]
  have hFfinalIter :
      (∫ q, Ffinal q ∂μfinal) =
        ∫ t, ∫ s, ∫ τ,
          ∫ xv, Ffinal (t, (s, (τ, xv))) ∂μxv ∂μtau ∂μtime ∂μEtime := by
    calc
      _ = ∫ t, ∫ r, Ffinal (t, r) ∂(μtime.prod (μtau.prod μxv)) ∂μEtime :=
        integral_prod Ffinal hFfinalInt
      _ = ∫ t, ∫ s, ∫ u, Ffinal (t, (s, u))
            ∂(μtau.prod μxv) ∂μtime ∂μEtime := by
        apply integral_congr_ae
        filter_upwards [hFfinalInt.prod_right_ae] with t ht
        exact integral_prod (fun r => Ffinal (t, r)) ht
      _ = ∫ t, ∫ s, ∫ τ, ∫ xv, Ffinal (t, (s, (τ, xv)))
            ∂μxv ∂μtau ∂μtime ∂μEtime := by
        apply integral_congr_ae
        filter_upwards [hFfinalInt.prod_right_ae] with t ht
        apply integral_congr_ae
        filter_upwards [ht.prod_right_ae] with s hs
        exact integral_prod (fun u => Ffinal (t, (s, u))) hs
  have hVIntegral : ∀ (t s τ : ℝ) (x : GKEK.Pos d) (v : GKEK.Pos d),
      hpiTrajectoryFubiniSpatialAverage ε Hbar ϕ (t, (x, v)) s τ =
        hpiTrajectoryFubiniSpatialAverage ε Hbar ϕ (t, (x, 0)) s τ := by
    intro t s τ x v
    simp [hpiTrajectoryFubiniSpatialAverage, hpiTrajectoryFubiniCoord,
      hpiTrajectoryFubiniPath, hpiTrajectoryFubiniX, hpiTrajectoryFubiniW,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_toLp]
  have hFfinalIterXV :
      (∫ t, ∫ s, ∫ τ, ∫ xv, Ffinal (t, (s, (τ, xv)))
          ∂μxv ∂μtau ∂μtime ∂μEtime) =
        ∫ t, ∫ s, ∫ τ, ∫ x, ∫ v, Ffinal (t, (s, (τ, (x, v))))
          ∂μball ∂μball ∂μtau ∂μtime ∂μEtime := by
    apply integral_congr_ae
    filter_upwards [hFfinalInt.prod_right_ae] with t ht
    apply integral_congr_ae
    filter_upwards [ht.prod_right_ae] with s hs
    apply integral_congr_ae
    filter_upwards [hs.prod_right_ae] with τ hτ
    exact integral_prod (fun xv => Ffinal (t, (s, (τ, xv)))) hτ
  have hConstIntegral (c : ℝ) :
      (∫ v, c ∂μball) = ((volume : Measure (GKEK.Pos d)) B₁).toReal * c := by
    rw [integral_const]
    simp [μball, Measure.real, smul_eq_mul, mul_comm]
  have hVFinalIntegral : ∀ (t s τ : ℝ) (x : GKEK.Pos d),
      (∫ v, Ffinal (t, (s, (τ, (x, v)))) ∂μball) =
        ((volume : Measure (GKEK.Pos d)) B₁).toReal *
          |hpiTrajectoryFubiniSpatialAverage ε Hbar ϕ (t, (x, 0)) s τ| := by
    intro t s τ x
    calc
      _ = ∫ v, |hpiTrajectoryFubiniSpatialAverage ε Hbar ϕ
              (t, (x, 0)) s τ| ∂μball := by
        apply integral_congr_ae
        filter_upwards with v
        simpa [Ffinal] using congrArg abs (hVIntegral t s τ x v)
      _ = _ := hConstIntegral _
  have hFfinalIterV :
      (∫ t, ∫ s, ∫ τ, ∫ x, ∫ v, Ffinal (t, (s, (τ, (x, v))))
          ∂μball ∂μball ∂μtau ∂μtime ∂μEtime) =
        ((volume : Measure (GKEK.Pos d)) B₁).toReal *
          ∫ t, ∫ s, ∫ τ, ∫ x,
            |hpiTrajectoryFubiniSpatialAverage ε Hbar ϕ (t, (x, 0)) s τ|
            ∂μball ∂μtau ∂μtime ∂μEtime := by
    calc
      _ = ∫ t, ∫ s, ∫ τ, ∫ x,
            ((volume : Measure (GKEK.Pos d)) B₁).toReal *
              |hpiTrajectoryFubiniSpatialAverage ε Hbar ϕ (t, (x, 0)) s τ|
            ∂μball ∂μtau ∂μtime ∂μEtime := by
        apply integral_congr_ae
        filter_upwards with t
        apply integral_congr_ae
        filter_upwards with s
        apply integral_congr_ae
        filter_upwards with τ
        apply integral_congr_ae
        filter_upwards with x
        exact hVFinalIntegral t s τ x
      _ = _ := by
        simp_rw [integral_const_mul]
  have hSpatialTargetEq : ∀ (t s τ : ℝ) (x : GKEK.Pos d),
      t ∈ Etime → s ∈ Ptime → τ ∈ Set.Icc (0 : ℝ) 1 → x ∈ B₁ →
        hpiTrajectoryFubiniSpatialAverage ε Hbar ϕ (t, (x, 0)) s τ =
          ∫ yw in B₁ ×ˢ B₁,
            H (γ (t, GKEK.Phase.mk x 0)
              (s, GKEK.Phase.mk yw.1 yw.2) τ) *
              ϕ (GKEK.Phase.mk yw.1 yw.2) ∂volume := by
    intro t s τ x ht hs hτ hx
    unfold hpiTrajectoryFubiniSpatialAverage
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hPspaceMeas] with yw hyw
    have ha : (t, (x, 0)) ∈ hpiTrajectoryFubiniOuterBox η := by
      dsimp [hpiTrajectoryFubiniOuterBox]
      rcases ht with ⟨htlo, htup⟩
      exact ⟨⟨htlo.le, htup⟩,
        ⟨Metric.ball_subset_closedBall hx, by simp [Metric.mem_closedBall]⟩⟩
    have hb : (s, yw) ∈ hpiTrajectoryFubiniPastBox := by
      dsimp [hpiTrajectoryFubiniPastBox]
      rcases hs with ⟨hslo, hsup⟩
      rcases hyw with ⟨hy, hw⟩
      exact ⟨⟨hslo.le, hsup⟩,
        ⟨Metric.ball_subset_closedBall hy, Metric.ball_subset_closedBall hw⟩⟩
    have hpath := hpiTrajectoryFubiniPathBox_mem hε hε1 hη
      (t, (x, 0)) ha (s, yw) hb τ hτ
    rw [hHbarEq _ hpath]
    rfl
  have hSpatialNestedEq :
      (∫ t, ∫ s, ∫ τ, ∫ x,
        |hpiTrajectoryFubiniSpatialAverage ε Hbar ϕ (t, (x, 0)) s τ|
          ∂μball ∂μtau ∂μtime ∂μEtime) =
        ∫ t in Etime, ∫ s in Ptime, ∫ τ in Set.Icc (0 : ℝ) 1,
          ∫ x in B₁,
            |∫ yw in B₁ ×ˢ B₁,
              H (γ (t, GKEK.Phase.mk x 0)
                (s, GKEK.Phase.mk yw.1 yw.2) τ) *
                ϕ (GKEK.Phase.mk yw.1 yw.2) ∂volume|
            ∂volume ∂volume ∂volume ∂volume := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (by
      dsimp [Etime]
      exact measurableSet_Ioc)] with t ht
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hPtimeMeas] with s hs
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet)] with x hx
    have hEq := hSpatialTargetEq t s τ x ht hs hτ hx
    simpa [Etime, Ptime, μEtime, μtime, μtau, μball] using congrArg abs hEq
  have hFinalTarget :
      (∫ q, Ffinal q ∂μfinal) =
        ((volume : Measure (GKEK.Pos d)) B₁).toReal *
          ∫ t in Etime, ∫ s in Ptime, ∫ τ in Set.Icc (0 : ℝ) 1,
            ∫ x in B₁,
              |∫ yw in B₁ ×ˢ B₁,
                H (γ (t, GKEK.Phase.mk x 0)
                  (s, GKEK.Phase.mk yw.1 yw.2) τ) *
                  ϕ (GKEK.Phase.mk yw.1 yw.2) ∂volume|
              ∂volume ∂volume ∂volume ∂volume := by
    calc
      _ = ∫ t, ∫ s, ∫ τ, ∫ xv, Ffinal (t, (s, (τ, xv)))
            ∂μxv ∂μtau ∂μtime ∂μEtime := hFfinalIter
      _ = ∫ t, ∫ s, ∫ τ, ∫ x, ∫ v, Ffinal (t, (s, (τ, (x, v))))
            ∂μball ∂μball ∂μtau ∂μtime ∂μEtime := hFfinalIterXV
      _ = _ := by
        rw [hFfinalIterV]
        exact congrArg (fun z : ℝ =>
          ((volume : Measure (GKEK.Pos d)) B₁).toReal * z) hSpatialNestedEq
  refine ⟨hDint, ?_⟩
  rw [hLHScoord]
  calc
    _ ≤ 3 * (∫ q, Ffinal q ∂μfinal) := hOuterBound
    _ = 3 * (((volume : Measure (GKEK.Pos d)) B₁).toReal *
        ∫ t in Set.Ioc (-1 : ℝ) (-η),
          ∫ s in Set.Ioc (-3 : ℝ) (-2),
            ∫ τ in Set.Icc (0 : ℝ) 1,
              ∫ x in B₁,
                |∫ yw in B₁ ×ˢ B₁,
                  H (γ (t, GKEK.Phase.mk x 0)
                    (s, GKEK.Phase.mk yw.1 yw.2) τ) *
                    ϕ (GKEK.Phase.mk yw.1 yw.2) ∂volume|
                ∂volume ∂volume ∂volume ∂volume) := by
          rw [hFinalTarget]
    _ = _ := by ring

end GKEK.Internal.Regularity
