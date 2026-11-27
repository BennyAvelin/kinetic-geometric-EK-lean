/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrPropHPIVelocityDrift.AffinePair
public import GeometricKineticEK.Helper.Regularity.KrPropHPIVelocityDrift.BoxCoordinates
public import GeometricKineticEK.Foundations.KolmogorovGeometry
import Mathlib.MeasureTheory.Integral.Prod

/-! # Velocity-path lintegral bound -/

@[expose] public section

open MeasureTheory ENNReal

namespace GKEK.Internal.Regularity

private def hpiJ4Ball {d : ℕ} (r : ℝ) : Set (GKEK.Pos d) := {x | ‖x‖ < r}

private def hpiJ4TimePresent (η : ℝ) : Set ℝ :=
  Set.Ioc (-1 : ℝ) 0 ∩ {t | t ≤ -η}

private def hpiJ4TimePast : Set ℝ := Set.Ioc (-3 : ℝ) (-2)

private theorem hpiJ4_cylinder_present {d : ℕ} (η : ℝ) :
    GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0) ∩
        {z : ℝ × GKEK.Phase d | z.1 ≤ -η} =
      {z | z.1 ∈ hpiJ4TimePresent η ∧ z.2.q ∈ hpiJ4Ball 1 ∧
        z.2.p ∈ hpiJ4Ball 1} := by
  ext z
  simp [hpiJ4TimePresent, hpiJ4Ball, GKEK.kineticCylinder,
    GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, Set.mem_Ioc]
  tauto

private theorem hpiJ4_cylinder_past {d : ℕ} :
    GKEK.kineticCylinder (d := d) 1 (by norm_num) (-2, GKEK.Phase.mk 0 0) =
      {z | z.1 ∈ hpiJ4TimePast ∧ z.2.q ∈ hpiJ4Ball 1 ∧
        z.2.p ∈ hpiJ4Ball 1} := by
  ext z
  simp [hpiJ4TimePast, hpiJ4Ball, GKEK.kineticCylinder,
    GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, Set.mem_Ioc]
  norm_num
  tauto

private theorem hpiJ4_measurableSet_ball {d : ℕ} (r : ℝ) :
    MeasurableSet (hpiJ4Ball (d := d) r) := by
  exact measurableSet_lt measurable_norm measurable_const

private theorem hpiJ4_measurable_pastIntegral
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure β) [SFinite μ] (A : Set β) (hA : MeasurableSet A)
    (f : α × β → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun x => ∫⁻ y in A, f (x, y) ∂μ) := by
  classical
  let f' : α × β → ℝ≥0∞ := fun z => if z.2 ∈ A then f z else 0
  have hf' : Measurable f' :=
    Measurable.ite (hA.preimage measurable_snd) hf measurable_const
  have hm := Measurable.lintegral_prod_right' (ν := μ) hf'
  have heq : (fun x => ∫⁻ y in A, f (x, y) ∂μ) =
      fun x => ∫⁻ y, f' (x, y) ∂μ := by
    funext x
    simp only [f']
    rw [← lintegral_indicator hA]
    simp [Set.indicator]
  rw [heq]
  exact hm

private theorem hpiJ4_prodPair
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f : α × β → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ x, ∫⁻ y, f (x, y) ∂ν ∂μ) = ∫⁻ z, f z ∂(μ.prod ν) := by
  exact (lintegral_prod _ hf.aemeasurable).symm

private theorem hpiJ4_prodTriple
    {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (ξ : Measure γ)
    [SFinite μ] [SFinite ν] [SFinite ξ]
    (f : α × (β × γ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, ∫⁻ y, ∫⁻ z, f (x, (y, z)) ∂ξ ∂ν ∂μ) =
      ∫⁻ u, f u ∂(μ.prod (ν.prod ξ)) := by
  calc
    (∫⁻ x, ∫⁻ y, ∫⁻ z, f (x, (y, z)) ∂ξ ∂ν ∂μ) =
        ∫⁻ x, ∫⁻ v, f (x, v) ∂(ν.prod ξ) ∂μ := by
          apply lintegral_congr
          intro x
          exact hpiJ4_prodPair ν ξ (fun yz => f (x, yz)) (hf.comp (by fun_prop))
    _ = ∫⁻ u, f u ∂(μ.prod (ν.prod ξ)) :=
      hpiJ4_prodPair μ (ν.prod ξ) f hf

private theorem hpiJ4_swapPairTriple {d : ℕ}
    (F : (GKEK.Pos d × GKEK.Pos d) × (ℝ × (GKEK.Pos d × GKEK.Pos d)) → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ x in hpiJ4Ball (d := d) 1,
      ∫⁻ v in hpiJ4Ball (d := d) 1,
        ∫⁻ s in hpiJ4TimePast,
          ∫⁻ y in hpiJ4Ball (d := d) 1,
            ∫⁻ w in hpiJ4Ball (d := d) 1,
              F ((x, v), (s, (y, w))) ∂volume ∂volume ∂volume ∂volume ∂volume) =
      ∫⁻ s in hpiJ4TimePast,
        ∫⁻ y in hpiJ4Ball (d := d) 1,
          ∫⁻ w in hpiJ4Ball (d := d) 1,
            ∫⁻ x in hpiJ4Ball (d := d) 1,
              ∫⁻ v in hpiJ4Ball (d := d) 1,
                F ((x, v), (s, (y, w))) ∂volume ∂volume ∂volume ∂volume ∂volume := by
  let μB : Measure (GKEK.Pos d) := volume.restrict (hpiJ4Ball (d := d) 1)
  let μS : Measure ℝ := volume.restrict hpiJ4TimePast
  let μPair : Measure (GKEK.Pos d × GKEK.Pos d) := μB.prod μB
  let μPast : Measure (ℝ × (GKEK.Pos d × GKEK.Pos d)) := μS.prod μPair
  have hleft :
      (∫⁻ x in hpiJ4Ball (d := d) 1,
        ∫⁻ v in hpiJ4Ball (d := d) 1,
          ∫⁻ s in hpiJ4TimePast,
            ∫⁻ y in hpiJ4Ball (d := d) 1,
              ∫⁻ w in hpiJ4Ball (d := d) 1,
                F ((x, v), (s, (y, w))) ∂volume ∂volume ∂volume ∂volume ∂volume) =
        ∫⁻ z, ∫⁻ u, F (z, u) ∂μPast ∂μPair := by
    calc
      _ = ∫⁻ x in hpiJ4Ball (d := d) 1,
            ∫⁻ v in hpiJ4Ball (d := d) 1,
              ∫⁻ u, F ((x, v), u) ∂μPast ∂volume ∂volume := by
                apply lintegral_congr
                intro x
                apply lintegral_congr
                intro v
                simpa [μPast, μPair, μS, μB] using
                  (hpiJ4_prodTriple μS μB μB
                    (fun u => F ((x, v), u)) (hF.comp (by fun_prop)))
      _ = ∫⁻ z, ∫⁻ u, F (z, u) ∂μPast ∂μPair := by
            simpa [μPair, μB] using (hpiJ4_prodPair μB μB
              (fun z => ∫⁻ u, F (z, u) ∂μPast)
              ((Measurable.lintegral_prod_right' (ν := μPast) hF)))
  have hright :
      (∫⁻ s in hpiJ4TimePast,
        ∫⁻ y in hpiJ4Ball (d := d) 1,
          ∫⁻ w in hpiJ4Ball (d := d) 1,
            ∫⁻ x in hpiJ4Ball (d := d) 1,
              ∫⁻ v in hpiJ4Ball (d := d) 1,
                F ((x, v), (s, (y, w))) ∂volume ∂volume ∂volume ∂volume ∂volume) =
      ∫⁻ u, ∫⁻ z, F (z, u) ∂μPair ∂μPast := by
    calc
      _ = ∫⁻ s in hpiJ4TimePast,
            ∫⁻ y in hpiJ4Ball (d := d) 1,
              ∫⁻ w in hpiJ4Ball (d := d) 1,
                ∫⁻ z, F (z, (s, (y, w))) ∂μPair ∂volume ∂volume ∂volume := by
                  apply lintegral_congr
                  intro s
                  apply lintegral_congr
                  intro y
                  apply lintegral_congr
                  intro w
                  simpa [μPair, μB] using (hpiJ4_prodPair μB μB
                    (fun z => F (z, (s, (y, w)))) (hF.comp (by fun_prop)))
      _ = ∫⁻ u, ∫⁻ z, F (z, u) ∂μPair ∂μPast := by
            simpa [μPast, μPair, μS, μB] using (hpiJ4_prodTriple μS μB μB
              (fun u => ∫⁻ z, F (z, u) ∂μPair)
              (Measurable.lintegral_prod_right' (ν := μPair)
                (hF.comp measurable_swap)))
  calc
    _ = ∫⁻ z, ∫⁻ u, F (z, u) ∂μPast ∂μPair := hleft
    _ = ∫⁻ u, ∫⁻ z, F (z, u) ∂μPair ∂μPast := by
      exact lintegral_lintegral_swap (f := fun z u => F (z, u)) hF.aemeasurable
    _ = _ := hright.symm

private noncomputable def hpiJ4CoordValue {d : ℕ} (ε τ t s : ℝ)
    (x y w : GKEK.Pos d) (H : ℝ × GKEK.Phase d → ℝ≥0∞) : ℝ≥0∞ :=
  H (s, GKEK.Phase.mk y
    (τ • ((t - s)⁻¹ • (x + ε • w - y)) + (1 - τ) • w))

private theorem hpiJ4_phaseMk_measurable {d : ℕ} :
    Measurable (fun z : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk z.1 z.2) := by
  change Measurable
    ((WithLp.prodContinuousLinearEquiv 2 ℝ
      (GKEK.Pos d) (GKEK.Pos d)).symm :
        GKEK.Pos d × GKEK.Pos d → GKEK.Phase d)
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ
    (GKEK.Pos d) (GKEK.Pos d)).symm.continuous.measurable

private theorem hpiJ4_coordValue_measurable {d : ℕ} (ε τ t : ℝ)
    (H : ℝ × GKEK.Phase d → ℝ≥0∞) (hH : Measurable H) :
    Measurable (fun a : (GKEK.Pos d × GKEK.Pos d) ×
      (ℝ × (GKEK.Pos d × GKEK.Pos d)) =>
        hpiJ4CoordValue ε τ t a.2.1 a.1.1 a.2.2.1 a.2.2.2 H) := by
  let vel : (GKEK.Pos d × GKEK.Pos d) ×
      (ℝ × (GKEK.Pos d × GKEK.Pos d)) → GKEK.Pos d := fun a =>
    τ • ((t - a.2.1)⁻¹ • (a.1.1 + ε • a.2.2.2 - a.2.2.1)) +
      (1 - τ) • a.2.2.2
  have hvel : Measurable vel := by
    dsimp [vel]
    fun_prop
  have harg : Measurable (fun a : (GKEK.Pos d × GKEK.Pos d) ×
      (ℝ × (GKEK.Pos d × GKEK.Pos d)) =>
        (a.2.1, GKEK.Phase.mk a.2.2.1 (vel a))) := by
    apply Measurable.prodMk
    · fun_prop
    · exact hpiJ4_phaseMk_measurable.comp
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk hvel)
  exact hH.comp harg

private theorem hpiJ4_outputBound {d : ℕ} (η : ℝ) (hη4 : η < 4)
    (H : ℝ × GKEK.Phase d → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ s in hpiJ4TimePast,
      ∫⁻ y in hpiJ4Ball (d := d) 1,
        ∫⁻ p in hpiJ4Ball (d := d) 4,
          H (s, GKEK.Phase.mk y p) ∂volume ∂volume ∂volume) ≤
      ∫⁻ z in {z : ℝ × GKEK.Phase d |
        -4 < z.1 ∧ z.1 < -η / 2 ∧ ‖z.2.q‖ < 12 ∧ ‖z.2.p‖ < 4},
          H z ∂volume := by
  let Bs := hpiJ4Ball (d := d) 1
  let Bp := hpiJ4Ball (d := d) 4
  let Tsmall := hpiJ4TimePast
  have hsmall := hpi_lintegral_timePhase_box Tsmall Bs Bp H hH
  have hsubset :
      {z : ℝ × GKEK.Phase d | z.1 ∈ Tsmall ∧ z.2.q ∈ Bs ∧ z.2.p ∈ Bp} ⊆
        {z : ℝ × GKEK.Phase d |
          -4 < z.1 ∧ z.1 < -η / 2 ∧ ‖z.2.q‖ < 12 ∧ ‖z.2.p‖ < 4} := by
    rintro ⟨s, z⟩ ⟨hs, hq, hp⟩
    rcases hs with ⟨hslo, hshi⟩
    dsimp [Tsmall, hpiJ4TimePast, Bs, Bp, hpiJ4Ball] at hq hp
    refine ⟨?_, ?_, ?_, hp⟩
    · dsimp [hpiJ4TimePast] at hslo
      linarith
    · have hηhalf : -η / 2 > -2 := by linarith
      linarith
    · dsimp [hpiJ4Ball]
      linarith
  calc
    _ = ∫⁻ z in {z : ℝ × GKEK.Phase d |
          z.1 ∈ Tsmall ∧ z.2.q ∈ Bs ∧ z.2.p ∈ Bp}, H z ∂volume := hsmall.symm
    _ ≤ ∫⁻ z in {z : ℝ × GKEK.Phase d |
          -4 < z.1 ∧ z.1 < -η / 2 ∧ ‖z.2.q‖ < 12 ∧ ‖z.2.p‖ < 4},
          H z ∂volume := lintegral_mono_set hsubset

private theorem hpiJ4_expand {d : ℕ} (ε η τ : ℝ)
    (H : ℝ × GKEK.Phase d → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ a, H (let z := a.1; let z' := a.2;
      (z'.1, GKEK.Phase.mk z'.2.q
        (τ • ((z.1 - z'.1)⁻¹ • (z.2.q + ε • z'.2.p - z'.2.q)) +
          (1 - τ) • z'.2.p))) ∂((volume.restrict
        (GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0) ∩
          {z : ℝ × GKEK.Phase d | z.1 ≤ -η})).prod
        (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (-2, GKEK.Phase.mk 0 0))))) =
      (∫⁻ t in hpiJ4TimePresent η,
        ∫⁻ x in hpiJ4Ball (d := d) 1,
          ∫⁻ _v in hpiJ4Ball (d := d) 1,
            ∫⁻ s in hpiJ4TimePast,
              ∫⁻ y in hpiJ4Ball (d := d) 1,
                ∫⁻ w in hpiJ4Ball (d := d) 1,
                  hpiJ4CoordValue ε τ t s x y w H
                    ∂volume ∂volume ∂volume ∂volume ∂volume ∂volume) := by
  let Q := GKEK.kineticCylinder (d := d) 1 (by norm_num)
    (0, GKEK.Phase.mk 0 0) ∩ {z : ℝ × GKEK.Phase d | z.1 ≤ -η}
  let Qpast := GKEK.kineticCylinder (d := d) 1 (by norm_num)
    (-2, GKEK.Phase.mk 0 0)
  let B1 := hpiJ4Ball (d := d) 1
  let T := hpiJ4TimePresent η
  let S := hpiJ4TimePast
  let f : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) → ℝ≥0∞ := fun a =>
    H (a.2.1, GKEK.Phase.mk a.2.2.q
      (τ • ((a.1.1 - a.2.1)⁻¹ • (a.1.2.q + ε • a.2.2.p - a.2.2.q)) +
        (1 - τ) • a.2.2.p))
  have hphaseCoord : Measurable (fun z : GKEK.Phase d => (z.q, z.p)) := by
    change Measurable (WithLp.ofLp : GKEK.Phase d → GKEK.Pos d × GKEK.Pos d)
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ
      (GKEK.Pos d) (GKEK.Pos d)).continuous.measurable
  have hf : Measurable f := by
    have hphaseMk : Measurable
        (fun z : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk z.1 z.2) := by
      change Measurable
        ((WithLp.prodContinuousLinearEquiv 2 ℝ
          (GKEK.Pos d) (GKEK.Pos d)).symm :
            GKEK.Pos d × GKEK.Pos d → GKEK.Phase d)
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ
        (GKEK.Pos d) (GKEK.Pos d)).symm.continuous.measurable
    have hq₁ : Measurable (fun a : (ℝ × GKEK.Phase d) ×
        (ℝ × GKEK.Phase d) => a.1.2.q) := by
      exact measurable_fst.comp
        (hphaseCoord.comp (measurable_snd.comp measurable_fst))
    have hq₂ : Measurable (fun a : (ℝ × GKEK.Phase d) ×
        (ℝ × GKEK.Phase d) => a.2.2.q) := by
      exact measurable_fst.comp
        (hphaseCoord.comp (measurable_snd.comp measurable_snd))
    have hp₂ : Measurable (fun a : (ℝ × GKEK.Phase d) ×
        (ℝ × GKEK.Phase d) => a.2.2.p) := by
      exact measurable_snd.comp
        (hphaseCoord.comp (measurable_snd.comp measurable_snd))
    have hinput : Measurable (fun a : (ℝ × GKEK.Phase d) ×
        (ℝ × GKEK.Phase d) => a.1.2.q + ε • a.2.2.p - a.2.2.q) := by
      exact (hq₁.add (hp₂.const_smul ε)).sub hq₂
    have hgap : Measurable (fun a : (ℝ × GKEK.Phase d) ×
        (ℝ × GKEK.Phase d) => (a.1.1 - a.2.1)⁻¹) := by
      exact measurable_inv.comp
        ((measurable_fst.comp measurable_fst).sub
          (measurable_fst.comp measurable_snd))
    have hvel : Measurable (fun a : (ℝ × GKEK.Phase d) ×
        (ℝ × GKEK.Phase d) =>
        τ • ((a.1.1 - a.2.1)⁻¹ •
          (a.1.2.q + ε • a.2.2.p - a.2.2.q)) + (1 - τ) • a.2.2.p) := by
      exact (hgap.smul hinput).const_smul τ |>.add
        (hp₂.const_smul (1 - τ))
    have harg : Measurable (fun a : (ℝ × GKEK.Phase d) ×
        (ℝ × GKEK.Phase d) =>
        (a.2.1, GKEK.Phase.mk a.2.2.q
          (τ • ((a.1.1 - a.2.1)⁻¹ •
            (a.1.2.q + ε • a.2.2.p - a.2.2.q)) + (1 - τ) • a.2.2.p))) := by
      apply Measurable.prodMk
      · fun_prop
      · exact hphaseMk.comp (hq₂.prodMk hvel)
    exact hH.comp harg
  have hQ : Q = {z : ℝ × GKEK.Phase d |
      z.1 ∈ T ∧ z.2.q ∈ B1 ∧ z.2.p ∈ B1} := by
    simpa [Q, T, B1] using hpiJ4_cylinder_present (d := d) η
  have hQpastCoord : Qpast = {z : ℝ × GKEK.Phase d |
      z.1 ∈ S ∧ z.2.q ∈ B1 ∧ z.2.p ∈ B1} := by
    simpa [Qpast, S, B1] using hpiJ4_cylinder_past (d := d)
  have hq : Measurable (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    exact measurable_fst.comp
      (hphaseCoord.comp measurable_snd)
  have hp : Measurable (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    exact measurable_snd.comp
      (hphaseCoord.comp measurable_snd)
  have hQpastMeas : MeasurableSet Qpast := by
    rw [hQpastCoord]
    exact (measurableSet_Ioc.preimage measurable_fst).inter
      ((hpiJ4_measurableSet_ball (d := d) 1).preimage hq |>.inter
        ((hpiJ4_measurableSet_ball (d := d) 1).preimage hp))
  let g : ℝ × GKEK.Phase d → ℝ≥0∞ := fun z => ∫⁻ z' in Qpast, f (z, z') ∂volume
  have hg : Measurable g :=
    hpiJ4_measurable_pastIntegral volume Qpast hQpastMeas f hf
  calc
    _ = ∫⁻ z in Q, ∫⁻ z' in Qpast, f (z, z') ∂volume ∂volume := by
          exact lintegral_prod _ hf.aemeasurable
    _ = ∫⁻ z in Q, g z ∂volume := by rfl
    _ = ∫⁻ z in {z : ℝ × GKEK.Phase d |
          z.1 ∈ T ∧ z.2.q ∈ B1 ∧ z.2.p ∈ B1}, g z ∂volume := by rw [hQ]
    _ = ∫⁻ t in T, ∫⁻ x in B1, ∫⁻ v in B1,
          g (t, GKEK.Phase.mk x v) ∂volume ∂volume ∂volume :=
          hpi_lintegral_timePhase_box T B1 B1 g hg
    _ = ∫⁻ t in T, ∫⁻ x in B1, ∫⁻ v in B1,
          ∫⁻ s in S, ∫⁻ y in B1, ∫⁻ w in B1,
            hpiJ4CoordValue ε τ t s x y w H
              ∂volume ∂volume ∂volume ∂volume ∂volume ∂volume := by
          apply lintegral_congr
          intro t
          apply lintegral_congr
          intro x
          apply lintegral_congr
          intro v
          have hinner := hpi_lintegral_timePhase_box S B1 B1
            (fun z' => f ((t, GKEK.Phase.mk x v), z'))
            (hf.comp (by fun_prop))
          dsimp [g]
          rw [hQpastCoord]
          simpa [g, f, hpiJ4CoordValue, GKEK.Phase.mk,
            GKEK.Phase.q, GKEK.Phase.p] using hinner

private theorem hpiJ4_momentumBound {d : ℕ} (Δ ε τ : ℝ)
    (hΔ : 1 < Δ) (hΔ3 : Δ ≤ 3) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (y : GKEK.Pos d) (hy : ‖y‖ < 1)
    (H : GKEK.Pos d → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ w in hpiJ4Ball (d := d) 1,
      ∫⁻ x in hpiJ4Ball (d := d) 1,
        H (τ • (Δ⁻¹ • (x + ε • w - y)) + (1 - τ) • w) ∂volume ∂volume) ≤
      ENNReal.ofReal (3 ^ d) * (volume (hpiJ4Ball (d := d) 4)) *
        ∫⁻ z in hpiJ4Ball (d := d) 4, H z ∂volume := by
  let B1 := hpiJ4Ball (d := d) 1
  let B4 := hpiJ4Ball (d := d) 4
  let a : ℝ := Δ⁻¹
  let b : ℝ := ε * Δ⁻¹ - 1
  let c : GKEK.Pos d := -(Δ⁻¹ • y)
  let L : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d :=
    fun z => a • z.2 + b • z.1 + c
  let F : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d × GKEK.Pos d :=
    fun z => (z.1 + τ • L z, L z)
  have hΔpos : 0 < Δ := by linarith
  have hinvpos : 0 < Δ⁻¹ := inv_pos.mpr hΔpos
  have hinvlt : Δ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hΔ
  have ha : a ≠ 0 := by
    dsimp [a]
    exact inv_ne_zero hΔpos.ne'
  have hMaps : Set.MapsTo F (B1 ×ˢ B1) (B4 ×ˢ B4) := by
    intro z hz
    rcases hz with ⟨hw, hx⟩
    have hw' : ‖z.1‖ < 1 := hw
    have hx' : ‖z.2‖ < 1 := hx
    have hεw : ‖ε • z.1‖ ≤ ‖z.1‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
      exact mul_le_of_le_one_left (norm_nonneg _) hε1
    have hnum : ‖z.2 + ε • z.1 - y‖ < 3 := by
      calc
        ‖z.2 + ε • z.1 - y‖ ≤ ‖z.2 + ε • z.1‖ + ‖y‖ := norm_sub_le _ _
        _ ≤ ‖z.2‖ + ‖ε • z.1‖ + ‖y‖ := by gcongr; exact norm_add_le _ _
        _ < 3 := by linarith
    have hW : ‖Δ⁻¹ • (z.2 + ε • z.1 - y)‖ < 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hinvpos]
      calc
        Δ⁻¹ * ‖z.2 + ε • z.1 - y‖ < Δ⁻¹ * 3 :=
          mul_lt_mul_of_pos_left hnum hinvpos
        _ < 3 := by nlinarith
    have hL : L z = Δ⁻¹ • (z.2 + ε • z.1 - y) - z.1 := by
      dsimp [L, a, b, c]
      module
    have hLnorm : ‖L z‖ < 4 := by
      rw [hL]
      calc
        ‖Δ⁻¹ • (z.2 + ε • z.1 - y) - z.1‖ ≤
            ‖Δ⁻¹ • (z.2 + ε • z.1 - y)‖ + ‖z.1‖ := norm_sub_le _ _
        _ < 4 := by linarith
    have hτc : 0 ≤ 1 - τ := by linarith
    have hfirst : z.1 + τ • L z = τ • (Δ⁻¹ • (z.2 + ε • z.1 - y)) +
        (1 - τ) • z.1 := by
      rw [hL]
      module
    have hfirstNorm : ‖z.1 + τ • L z‖ < 4 := by
      rw [hfirst]
      calc
        ‖τ • (Δ⁻¹ • (z.2 + ε • z.1 - y)) + (1 - τ) • z.1‖ ≤
            τ * ‖Δ⁻¹ • (z.2 + ε • z.1 - y)‖ + (1 - τ) * ‖z.1‖ := by
              calc
                _ ≤ ‖τ • (Δ⁻¹ • (z.2 + ε • z.1 - y))‖ +
                    ‖(1 - τ) • z.1‖ := norm_add_le _ _
                _ = _ := by
                    simp [norm_smul, Real.norm_eq_abs,
                      abs_of_nonneg hτ0, abs_of_nonneg hτc]
        _ ≤ τ * 3 + (1 - τ) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hW.le hτ0)
            (mul_le_mul_of_nonneg_left hw'.le hτc)
        _ ≤ 3 := by nlinarith
        _ < 4 := by norm_num
    exact ⟨hfirstNorm, hLnorm⟩
  have hAffine := hpi_setLIntegral_affinePair_le
    (μ := (volume : Measure (GKEK.Pos d))) a b τ c ha (B1 ×ˢ B1)
    (B4 ×ˢ B4) (fun z => H z.1) hMaps
  have hLeft :
      (∫⁻ w in B1, ∫⁻ x in B1,
        H (τ • (Δ⁻¹ • (x + ε • w - y)) + (1 - τ) • w) ∂volume ∂volume) =
      ∫⁻ z in B1 ×ˢ B1, H (F z).1 ∂((volume : Measure (GKEK.Pos d)).prod volume) := by
    rw [← Measure.prod_restrict B1 B1, lintegral_prod]
    · apply lintegral_congr
      intro w
      apply lintegral_congr
      intro x
      have heval : (F (w, x)).1 =
          τ • (Δ⁻¹ • (x + ε • w - y)) + (1 - τ) • w := by
        dsimp [F, L, a, b, c]
        rw [show Δ⁻¹ • x + (ε * Δ⁻¹ - 1) • w + -(Δ⁻¹ • y) =
          Δ⁻¹ • (x + ε • w - y) - w by module]
        module
      exact congrArg H heval.symm
    · fun_prop
  have hdim : Module.finrank ℝ (GKEK.Pos d) = d := by
    simp [GKEK.Pos]
  have hjac : ENNReal.ofReal |(a ^ Module.finrank ℝ (GKEK.Pos d))⁻¹| ≤
      ENNReal.ofReal (3 ^ d) := by
    rw [hdim]
    dsimp [a]
    rw [inv_pow, inv_inv, abs_of_pos (pow_pos hΔpos d)]
    apply ENNReal.ofReal_le_ofReal
    exact pow_le_pow_left₀ (by linarith : 0 ≤ Δ) hΔ3 d
  have hF : Measurable (fun z : GKEK.Pos d × GKEK.Pos d => H z.1) := by
    exact hH.comp measurable_fst
  have hRight :
      (∫⁻ z in B4 ×ˢ B4, H z.1
        ∂((volume : Measure (GKEK.Pos d)).prod volume)) =
      (volume B4) * (∫⁻ z in B4, H z ∂volume) := by
    rw [← Measure.prod_restrict B4 B4, lintegral_prod]
    · calc
        (∫⁻ x in B4, ∫⁻ y in B4, H (x, y).1 ∂volume ∂volume) =
            ∫⁻ x in B4, (volume B4) * H x ∂volume := by
              apply lintegral_congr
              intro x
              change (∫⁻ y, H x ∂(volume.restrict B4)) = _
              rw [lintegral_const]
              simp [mul_comm]
        _ = (volume B4) * (∫⁻ x in B4, H x ∂volume) := by
              exact lintegral_const_mul (volume B4) hH
    · exact hF.aemeasurable
  calc
    _ = ∫⁻ z in B1 ×ˢ B1, H (F z).1
        ∂((volume : Measure (GKEK.Pos d)).prod volume) := hLeft
    _ ≤ ENNReal.ofReal |(a ^ Module.finrank ℝ (GKEK.Pos d))⁻¹| *
        ∫⁻ z in B4 ×ˢ B4, H z.1
          ∂((volume : Measure (GKEK.Pos d)).prod volume) := by
            simpa [F, L] using hAffine
    _ ≤ ENNReal.ofReal (3 ^ d) * (volume B4) *
        ∫⁻ z in B4, H z ∂volume := by
            rw [hRight]
            calc
              _ ≤ ENNReal.ofReal (3 ^ d) *
                  ((volume B4) * ∫⁻ z in B4, H z ∂volume) :=
                    mul_le_mul hjac le_rfl (by positivity) (by positivity)
              _ = ENNReal.ofReal (3 ^ d) * (volume B4) *
                  ∫⁻ z in B4, H z ∂volume := by ac_rfl

private theorem hpiJ4_ball_measure_finite {d : ℕ} (r : ℝ) :
    volume (hpiJ4Ball (d := d) r) < ∞ := by
  have hcompact : IsCompact (Metric.closedBall (0 : GKEK.Pos d) r) :=
    isCompact_closedBall 0 r
  have hball : hpiJ4Ball (d := d) r ⊆ Metric.closedBall (0 : GKEK.Pos d) r := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx.le
  exact (measure_mono hball).trans_lt hcompact.measure_lt_top

/-- The velocity drift step in the proof of the kinetic Poincaré inequality with error. The
fixed-time affine change of variables bounds the velocity path integral by the larger smoothing box.
-/
theorem hpi_lintegral_j4_path_le {d : ℕ} :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε η τ : ℝ), 0 < ε → ε ≤ 1 → 0 < η →
      τ ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (H : ℝ × GKEK.Phase d → ℝ≥0∞), Measurable H →
        let Q := GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0) ∩
          {z : ℝ × GKEK.Phase d | z.1 ≤ -η}
        let Qpast := GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (-2, GKEK.Phase.mk 0 0)
        let U' := {z : ℝ × GKEK.Phase d |
          -4 < z.1 ∧ z.1 < -η / 2 ∧ ‖z.2.q‖ < 12 ∧ ‖z.2.p‖ < 4}
        let X := fun (z z' : ℝ × GKEK.Phase d) => z.2.q + ε • z'.2.p
        let W := fun (z z' : ℝ × GKEK.Phase d) =>
          (z.1 - z'.1)⁻¹ • (X z z' - z'.2.q)
        (∫⁻ a, H (let z := a.1; let z' := a.2;
          (z'.1, GKEK.Phase.mk z'.2.q
            (τ • W z z' + (1 - τ) • z'.2.p)))
          ∂((volume.restrict Q).prod (volume.restrict Qpast))) ≤
          ENNReal.ofReal C * ∫⁻ z in U', H z ∂volume := by
  classical
  let B1 : Set (GKEK.Pos d) := hpiJ4Ball (d := d) 1
  let B4 : Set (GKEK.Pos d) := hpiJ4Ball (d := d) 4
  let m1 : ℝ := (volume B1).toReal
  let m4 : ℝ := (volume B4).toReal
  let C : ℝ := (3 : ℝ) ^ d * (1 + m1) * (1 + m4)
  have hB1finite : volume B1 < ∞ := hpiJ4_ball_measure_finite 1
  have hB4finite : volume B4 < ∞ := hpiJ4_ball_measure_finite 4
  have hm1nonneg : 0 ≤ m1 := ENNReal.toReal_nonneg
  have hm4nonneg : 0 ≤ m4 := ENNReal.toReal_nonneg
  have hpowpos : 0 < (3 : ℝ) ^ d := pow_pos (by norm_num) _
  have hCpos : 0 < C := by
    dsimp [C]
    positivity
  have hB1of : ENNReal.ofReal m1 = volume B1 :=
    ENNReal.ofReal_toReal hB1finite.ne
  have hB4of : ENNReal.ofReal m4 = volume B4 :=
    ENNReal.ofReal_toReal hB4finite.ne
  let c : ℝ≥0∞ := volume B1 * ENNReal.ofReal (3 ^ d) * volume B4
  have hcTop : c ≠ ∞ := by
    dsimp [c]
    apply ENNReal.mul_ne_top
    · apply ENNReal.mul_ne_top
      · exact hB1finite.ne
      · simp
    · exact hB4finite.ne
  have hcBound : c ≤ ENNReal.ofReal C := by
    dsimp [c, C]
    rw [← hB1of, ← hB4of,
      ← ENNReal.ofReal_mul hm1nonneg,
      ← ENNReal.ofReal_mul (mul_nonneg hm1nonneg (le_of_lt hpowpos))]
    apply ENNReal.ofReal_le_ofReal
    calc
      m1 * (3 : ℝ) ^ d * m4 = (3 : ℝ) ^ d * m1 * m4 := by ring
      _ ≤ (3 : ℝ) ^ d * (1 + m1) * (1 + m4) := by
        calc
          (3 : ℝ) ^ d * m1 * m4 ≤ (3 : ℝ) ^ d * (1 + m1) * m4 := by
            apply mul_le_mul_of_nonneg_right
            · exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hpowpos)
            · exact hm4nonneg
          _ ≤ (3 : ℝ) ^ d * (1 + m1) * (1 + m4) := by
            apply mul_le_mul_of_nonneg_left (by linarith)
            positivity
  refine ⟨C, hCpos, ?_⟩
  intro ε η τ hε hε1 hη hτ H hH
  dsimp only
  by_cases hηsmall : η < 1
  · have hη4 : η < 4 := lt_trans hηsmall (by norm_num)
    let T := hpiJ4TimePresent η
    let S := hpiJ4TimePast
    let hcoord (t : ℝ) :
        (GKEK.Pos d × GKEK.Pos d) ×
          (ℝ × (GKEK.Pos d × GKEK.Pos d)) → ℝ≥0∞ :=
      fun a => hpiJ4CoordValue ε τ t a.2.1 a.1.1 a.2.2.1 a.2.2.2 H
    have hTmeas : MeasurableSet T := by
      exact measurableSet_Ioc.inter (measurableSet_le measurable_id measurable_const)
    have hSmeas : MeasurableSet S := measurableSet_Ioc
    have hB1meas : MeasurableSet B1 := hpiJ4_measurableSet_ball 1
    have hexpand := hpiJ4_expand ε η τ H hH
    have hreorder :
        (∫⁻ t in T,
          ∫⁻ x in B1, ∫⁻ v in B1,
            ∫⁻ s in S, ∫⁻ y in B1, ∫⁻ w in B1,
              hpiJ4CoordValue ε τ t s x y w H
                ∂volume ∂volume ∂volume ∂volume ∂volume ∂volume) =
        ∫⁻ t in T,
          ∫⁻ s in S, ∫⁻ y in B1, ∫⁻ w in B1,
            ∫⁻ x in B1, ∫⁻ v in B1,
              hpiJ4CoordValue ε τ t s x y w H
                ∂volume ∂volume ∂volume ∂volume ∂volume ∂volume := by
      apply lintegral_congr
      intro t
      exact hpiJ4_swapPairTriple (d := d) (hcoord t)
        (hpiJ4_coordValue_measurable ε τ t H hH)
    have hlocal : ∀ t ∈ T, ∀ s ∈ S, ∀ y ∈ B1,
        (∫⁻ w in B1, ∫⁻ x in B1, ∫⁻ v in B1,
          hpiJ4CoordValue ε τ t s x y w H ∂volume ∂volume ∂volume) ≤
        c * (∫⁻ p in B4, H (s, GKEK.Phase.mk y p) ∂volume) := by
      intro t ht s hs y hy
      have ht' : t ∈ Set.Ioc (-1 : ℝ) 0 := ht.1
      rcases ht' with ⟨htlo, hthi⟩
      rcases hs with ⟨hslo, hshi⟩
      have hΔ : 1 < t - s := by linarith
      have hΔ3 : t - s ≤ 3 := by linarith
      have hH' : Measurable (fun p : GKEK.Pos d => H (s, GKEK.Phase.mk y p)) := by
        apply hH.comp
        exact measurable_const.prodMk
          (hpiJ4_phaseMk_measurable.comp (measurable_const.prodMk measurable_id))
      have hmomentum := hpiJ4_momentumBound (t - s) ε τ hΔ hΔ3 hε hε1
        hτ.1 hτ.2 y (by simpa [B1, hpiJ4Ball] using hy)
        (fun p => H (s, GKEK.Phase.mk y p)) hH'
      have hvFactor (w x : GKEK.Pos d) :
          (∫⁻ v in B1, hpiJ4CoordValue ε τ t s x y w H ∂volume) =
            volume B1 * hpiJ4CoordValue ε τ t s x y w H := by
        rw [lintegral_const]
        simp [mul_comm]
      have hdouble :
          (∫⁻ w in B1, ∫⁻ x in B1,
            volume B1 * hpiJ4CoordValue ε τ t s x y w H ∂volume ∂volume) =
          volume B1 * (∫⁻ w in B1, ∫⁻ x in B1,
            hpiJ4CoordValue ε τ t s x y w H ∂volume ∂volume) := by
        calc
          _ = ∫⁻ w in B1, volume B1 *
              (∫⁻ x in B1, hpiJ4CoordValue ε τ t s x y w H ∂volume) ∂volume := by
                apply lintegral_congr
                intro w
                exact lintegral_const_mul' (volume B1) _ hB1finite.ne
          _ = _ := lintegral_const_mul' (volume B1) _ hB1finite.ne
      calc
        _ = ∫⁻ w in B1, ∫⁻ x in B1,
              volume B1 * hpiJ4CoordValue ε τ t s x y w H ∂volume ∂volume := by
                apply lintegral_congr
                intro w
                apply lintegral_congr
                intro x
                exact hvFactor w x
        _ = volume B1 * (∫⁻ w in B1, ∫⁻ x in B1,
              hpiJ4CoordValue ε τ t s x y w H ∂volume ∂volume) := hdouble
        _ ≤ volume B1 * (ENNReal.ofReal (3 ^ d) * (volume B4) *
              ∫⁻ p in B4, H (s, GKEK.Phase.mk y p) ∂volume) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                simpa [hpiJ4CoordValue] using hmomentum
        _ = c * (∫⁻ p in B4, H (s, GKEK.Phase.mk y p) ∂volume) := by
              dsimp [c]
              ac_rfl
    have hglobal :
        (∫⁻ t in T, ∫⁻ s in S, ∫⁻ y in B1, ∫⁻ w in B1,
          ∫⁻ x in B1, ∫⁻ v in B1,
            hpiJ4CoordValue ε τ t s x y w H
              ∂volume ∂volume ∂volume ∂volume ∂volume ∂volume) ≤
        ∫⁻ t in T, ∫⁻ s in S, ∫⁻ y in B1,
          c * (∫⁻ p in B4, H (s, GKEK.Phase.mk y p) ∂volume)
            ∂volume ∂volume ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hTmeas] with t ht
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hSmeas] with s hs
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hB1meas] with y hy
      exact hlocal t ht s hs y hy
    have hfactor :
        (∫⁻ t in T, ∫⁻ s in S, ∫⁻ y in B1,
          c * (∫⁻ p in B4, H (s, GKEK.Phase.mk y p) ∂volume)
            ∂volume ∂volume ∂volume) =
        c * (∫⁻ t in T, ∫⁻ s in S, ∫⁻ y in B1, ∫⁻ p in B4,
          H (s, GKEK.Phase.mk y p) ∂volume ∂volume ∂volume ∂volume) := by
      simp_rw [lintegral_const_mul' c _ hcTop]
    have hTsubset : T ⊆ Set.Ioc (-1 : ℝ) 0 := Set.inter_subset_left
    let A : ℝ≥0∞ :=
      ∫⁻ s in S, ∫⁻ y in B1, ∫⁻ p in B4,
        H (s, GKEK.Phase.mk y p) ∂volume ∂volume ∂volume
    have htime :
        (∫⁻ t in T, ∫⁻ s in S, ∫⁻ y in B1, ∫⁻ p in B4,
          H (s, GKEK.Phase.mk y p) ∂volume ∂volume ∂volume ∂volume) ≤
        ∫⁻ s in S, ∫⁻ y in B1, ∫⁻ p in B4,
          H (s, GKEK.Phase.mk y p) ∂volume ∂volume ∂volume := by
      change (∫⁻ t in T, A ∂volume) ≤ A
      calc
        _ ≤ ∫⁻ t in Set.Ioc (-1 : ℝ) 0, A ∂volume :=
          lintegral_mono_set hTsubset
        _ = A := by simp [lintegral_const, Real.volume_Ioc, A]
    have hout := hpiJ4_outputBound η hη4 H hH
    calc
      _ = ∫⁻ t in T, ∫⁻ x in B1, ∫⁻ v in B1,
            ∫⁻ s in S, ∫⁻ y in B1, ∫⁻ w in B1,
              hpiJ4CoordValue ε τ t s x y w H
                ∂volume ∂volume ∂volume ∂volume ∂volume ∂volume := hexpand
      _ = ∫⁻ t in T, ∫⁻ s in S, ∫⁻ y in B1, ∫⁻ w in B1,
            ∫⁻ x in B1, ∫⁻ v in B1,
              hpiJ4CoordValue ε τ t s x y w H
                ∂volume ∂volume ∂volume ∂volume ∂volume ∂volume := hreorder
      _ ≤ ∫⁻ t in T, ∫⁻ s in S, ∫⁻ y in B1,
            c * (∫⁻ p in B4, H (s, GKEK.Phase.mk y p) ∂volume)
              ∂volume ∂volume ∂volume := hglobal
      _ = c * (∫⁻ t in T, ∫⁻ s in S, ∫⁻ y in B1, ∫⁻ p in B4,
            H (s, GKEK.Phase.mk y p) ∂volume ∂volume ∂volume ∂volume) := hfactor
      _ ≤ c * (∫⁻ s in S, ∫⁻ y in B1, ∫⁻ p in B4,
            H (s, GKEK.Phase.mk y p) ∂volume ∂volume ∂volume) := by
              exact mul_le_mul_of_nonneg_left htime (by positivity)
      _ ≤ c * (∫⁻ z in {z : ℝ × GKEK.Phase d |
            -4 < z.1 ∧ z.1 < -η / 2 ∧ ‖z.2.q‖ < 12 ∧ ‖z.2.p‖ < 4},
              H z ∂volume) := mul_le_mul_of_nonneg_left hout (by positivity)
      _ ≤ ENNReal.ofReal C * (∫⁻ z in {z : ℝ × GKEK.Phase d |
            -4 < z.1 ∧ z.1 < -η / 2 ∧ ‖z.2.q‖ < 12 ∧ ‖z.2.p‖ < 4},
              H z ∂volume) := by
              exact mul_le_mul_of_nonneg_right hcBound (by positivity)
  · have hTempty : hpiJ4TimePresent η = ∅ := by
      ext t
      change (t ∈ Set.Ioc (-1 : ℝ) 0 ∧ t ≤ -η) ↔ False
      constructor
      · rintro ⟨⟨htlo, _⟩, htcut⟩
        have hη1 : 1 ≤ η := le_of_not_gt hηsmall
        linarith
      · simp
    have hQempty :
        GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0) ∩ {z : ℝ × GKEK.Phase d | z.1 ≤ -η} = ∅ := by
      rw [hpiJ4_cylinder_present]
      simp [hTempty]
    simp [hQempty]

end GKEK.Internal.Regularity

end
