/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrPropEETerminalTest
public import GeometricKineticEK.Helper.Regularity.KrLemSmooth
public import GeometricKineticEK.Helper.Regularity.KrPropEECoerciveLimit.EnergyCoerciveOnTestDomain
public import GeometricKineticEK.Helper.Regularity.KrPropEECoerciveLimit.EnergyRemoveTerminalTaper

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Holder

/-! # Coercive limit for the kinetic energy estimate

The coercive limit step in the proof of the kinetic energy estimate. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Topology
open scoped ContDiff ENNReal

namespace GKEK.Internal.Regularity

local instance instEECoerciveDecidableProp (p : Prop) : Decidable p :=
  Classical.propDecidable p

set_option linter.style.haveILetI false in
private theorem eeCoerciveLpTendsto
    {α : Type*} {d : ℕ} [MeasurableSpace α]
    (μ : Measure α) (F : Filter ℝ) (u : ℝ → α → GKEK.Pos d) (u₀ : α → GKEK.Pos d)
    (hu : ∀ t, MemLp (u t) (2 : ℝ≥0∞) μ) (hu₀ : MemLp u₀ (2 : ℝ≥0∞) μ)
    (huConv : Tendsto (fun t => eLpNorm (u t - u₀) (2 : ℝ≥0∞) μ) F (𝓝 0)) :
    Tendsto (fun t => (hu t).toLp (u t)) F (𝓝 (hu₀.toLp u₀)) := by
  letI instEECoerciveLpFact : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let U : ℝ → Lp (GKEK.Pos d) (2 : ℝ≥0∞) μ := fun t => (hu t).toLp (u t)
  let U₀ : Lp (GKEK.Pos d) (2 : ℝ≥0∞) μ := hu₀.toLp u₀
  have hU' : Tendsto
      (fun t => eLpNorm ((U t : α → GKEK.Pos d) - (U₀ : α → GKEK.Pos d))
        (2 : ℝ≥0∞) μ) F (𝓝 0) := by
    refine huConv.congr' ?_
    filter_upwards [] with t
    apply eLpNorm_congr_ae
    filter_upwards [(hu t).coeFn_toLp, hu₀.coeFn_toLp,
      Lp.coeFn_sub (U t) U₀] with x hux hu₀x _
    calc
      (u t - u₀) x = u t x - u₀ x := rfl
      _ = (U t : α → GKEK.Pos d) x - (U₀ : α → GKEK.Pos d) x := by
        rw [hux, hu₀x]
      _ = ((U t : α → GKEK.Pos d) - (U₀ : α → GKEK.Pos d)) x := rfl
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm' U U₀).2 hU'

set_option linter.style.haveILetI false in
private theorem eeCoerciveScalarLpTendsto
    {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (F : Filter ℝ) (u : ℝ → α → ℝ) (u₀ : α → ℝ)
    (hu : ∀ t, MemLp (u t) (2 : ℝ≥0∞) μ) (hu₀ : MemLp u₀ (2 : ℝ≥0∞) μ)
    (huConv : Tendsto (fun t => eLpNorm (u t - u₀) (2 : ℝ≥0∞) μ) F (𝓝 0)) :
    Tendsto (fun t => (hu t).toLp (u t)) F (𝓝 (hu₀.toLp u₀)) := by
  letI instEECoerciveLpFact : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let U : ℝ → Lp ℝ (2 : ℝ≥0∞) μ := fun t => (hu t).toLp (u t)
  let U₀ : Lp ℝ (2 : ℝ≥0∞) μ := hu₀.toLp u₀
  have hU' : Tendsto
      (fun t => eLpNorm ((U t : α → ℝ) - (U₀ : α → ℝ)) (2 : ℝ≥0∞) μ) F (𝓝 0) := by
    refine huConv.congr' ?_
    filter_upwards [] with t
    apply eLpNorm_congr_ae
    filter_upwards [(hu t).coeFn_toLp, hu₀.coeFn_toLp,
      Lp.coeFn_sub (U t) U₀] with x hux hu₀x _
    calc
      (u t - u₀) x = u t x - u₀ x := rfl
      _ = (U t : α → ℝ) x - (U₀ : α → ℝ) x := by rw [hux, hu₀x]
      _ = ((U t : α → ℝ) - (U₀ : α → ℝ)) x := rfl
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm' U U₀).2 hU'

set_option linter.style.haveILetI false in
private theorem eeCoerciveScalarPairingTendsto
    {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (F : Filter ℝ)
    (u v : ℝ → α → ℝ) (u₀ v₀ : α → ℝ)
    (hu : ∀ t, MemLp (u t) (2 : ℝ≥0∞) μ)
    (hv : ∀ t, MemLp (v t) (2 : ℝ≥0∞) μ)
    (hu₀ : MemLp u₀ (2 : ℝ≥0∞) μ) (hv₀ : MemLp v₀ (2 : ℝ≥0∞) μ)
    (huConv : Tendsto (fun t => eLpNorm (u t - u₀) (2 : ℝ≥0∞) μ) F (𝓝 0))
    (hvConv : Tendsto (fun t => eLpNorm (v t - v₀) (2 : ℝ≥0∞) μ) F (𝓝 0)) :
    Tendsto (fun t => ∫ x, u t x * v t x ∂μ) F
      (𝓝 (∫ x, u₀ x * v₀ x ∂μ)) := by
  letI instEECoerciveLpFact : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI instEECoerciveL2 : InnerProductSpace ℝ (Lp ℝ (2 : ℝ≥0∞) μ) :=
    MeasureTheory.L2.innerProductSpace (α := α) (E := ℝ) (μ := μ)
  let U : ℝ → Lp ℝ (2 : ℝ≥0∞) μ := fun t => (hu t).toLp (u t)
  let V : ℝ → Lp ℝ (2 : ℝ≥0∞) μ := fun t => (hv t).toLp (v t)
  let U₀ : Lp ℝ (2 : ℝ≥0∞) μ := hu₀.toLp u₀
  let V₀ : Lp ℝ (2 : ℝ≥0∞) μ := hv₀.toLp v₀
  have hU : Tendsto U F (𝓝 U₀) := eeCoerciveScalarLpTendsto μ F u u₀ hu hu₀ huConv
  have hV : Tendsto V F (𝓝 V₀) := eeCoerciveScalarLpTendsto μ F v v₀ hv hv₀ hvConv
  have hpair : Tendsto (fun t => (U t, V t)) F (𝓝 (U₀, V₀)) := by
    simpa only [nhds_prod_eq] using hU.prodMk hV
  have hinner : Tendsto (fun t => inner ℝ (U t) (V t)) F (𝓝 (inner ℝ U₀ V₀)) :=
    (continuous_inner.tendsto (U₀, V₀)).comp hpair
  have hterm (t : ℝ) : inner ℝ (U t) (V t) = ∫ x, u t x * v t x ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hu t).coeFn_toLp, (hv t).coeFn_toLp] with x hux hvx
    simp [U, V, hux, hvx, mul_comm]
  have hterm₀ : inner ℝ U₀ V₀ = ∫ x, u₀ x * v₀ x ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu₀.coeFn_toLp, hv₀.coeFn_toLp] with x hux hvx
    simp [U₀, V₀, hux, hvx, mul_comm]
  simpa only [hterm, hterm₀] using hinner

private theorem eeCoerciveCoordMemLp
    {α : Type*} {d : ℕ} [MeasurableSpace α] (μ : Measure α)
    (u : α → GKEK.Pos d) (hu : MemLp u (2 : ℝ≥0∞) μ) (i : Fin d) :
    MemLp (fun x => u x i) (2 : ℝ≥0∞) μ := by
  apply hu.norm.mono'
  · exact (EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable
      hu.aestronglyMeasurable
  · filter_upwards [] with x
    exact PiLp.norm_apply_le (u x) i

private theorem eeCoerciveCoordStrong
    {α : Type*} {d : ℕ} [MeasurableSpace α]
    (μ : Measure α) (F : Filter ℝ)
    (u : ℝ → α → GKEK.Pos d) (u₀ : α → GKEK.Pos d)
    (hu : ∀ t, MemLp (u t) (2 : ℝ≥0∞) μ) (hu₀ : MemLp u₀ (2 : ℝ≥0∞) μ)
    (huConv : Tendsto (fun t => eLpNorm (u t - u₀) (2 : ℝ≥0∞) μ) F (𝓝 0))
    (i : Fin d) :
    Tendsto (fun t => eLpNorm (fun x => (u t x - u₀ x) i) (2 : ℝ≥0∞) μ) F (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds huConv ?_ ?_
  · exact Filter.Eventually.of_forall fun t => bot_le
  · filter_upwards [] with t
    exact eLpNorm_mono_ae
      ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable
        ((hu t).sub hu₀).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => PiLp.norm_apply_le (u t x - u₀ x) i)

private theorem eeCoerciveCoordPairingTendsto
    {α : Type*} {d : ℕ} [MeasurableSpace α]
    (μ : Measure α) (F : Filter ℝ)
    (u : ℝ → α → GKEK.Pos d) (v : ℝ → α → GKEK.Pos d)
    (u₀ v₀ : α → GKEK.Pos d)
    (hu : ∀ t, MemLp (u t) (2 : ℝ≥0∞) μ)
    (hv : ∀ t, MemLp (v t) (2 : ℝ≥0∞) μ)
    (hu₀ : MemLp u₀ (2 : ℝ≥0∞) μ) (hv₀ : MemLp v₀ (2 : ℝ≥0∞) μ)
    (huConv : Tendsto (fun t => eLpNorm (u t - u₀) (2 : ℝ≥0∞) μ) F (𝓝 0))
    (hvConv : Tendsto (fun t => eLpNorm (v t - v₀) (2 : ℝ≥0∞) μ) F (𝓝 0))
    (i : Fin d) :
    Tendsto (fun t => ∫ x, u t x i * v t x i ∂μ) F
      (𝓝 (∫ x, u₀ x i * v₀ x i ∂μ)) := by
  let ui : ℝ → α → ℝ := fun t x => u t x i
  let vi : ℝ → α → ℝ := fun t x => v t x i
  let ui₀ : α → ℝ := fun x => u₀ x i
  let vi₀ : α → ℝ := fun x => v₀ x i
  have hui : ∀ t, MemLp (ui t) (2 : ℝ≥0∞) μ := fun t =>
    eeCoerciveCoordMemLp μ (u t) (hu t) i
  have hvi : ∀ t, MemLp (vi t) (2 : ℝ≥0∞) μ := fun t =>
    eeCoerciveCoordMemLp μ (v t) (hv t) i
  have hui₀ : MemLp ui₀ (2 : ℝ≥0∞) μ := eeCoerciveCoordMemLp μ u₀ hu₀ i
  have hvi₀ : MemLp vi₀ (2 : ℝ≥0∞) μ := eeCoerciveCoordMemLp μ v₀ hv₀ i
  have huiCoordConv := eeCoerciveCoordStrong μ F u u₀ hu hu₀ huConv i
  have huiEq : (fun t => eLpNorm (ui t - ui₀) (2 : ℝ≥0∞) μ) =
      (fun t => eLpNorm (fun x => (u t x - u₀ x) i) (2 : ℝ≥0∞) μ) := by
    funext t
    apply eLpNorm_congr_ae
    filter_upwards [] with x
    simp [ui, ui₀, PiLp.sub_apply]
  have huiConv : Tendsto (fun t => eLpNorm (ui t - ui₀) (2 : ℝ≥0∞) μ) F (𝓝 0) := by
    rw [huiEq]
    exact huiCoordConv
  have hviCoordConv := eeCoerciveCoordStrong μ F v v₀ hv hv₀ hvConv i
  have hviEq : (fun t => eLpNorm (vi t - vi₀) (2 : ℝ≥0∞) μ) =
      (fun t => eLpNorm (fun x => (v t x - v₀ x) i) (2 : ℝ≥0∞) μ) := by
    funext t
    apply eLpNorm_congr_ae
    filter_upwards [] with x
    simp [vi, vi₀, PiLp.sub_apply]
  have hviConv : Tendsto (fun t => eLpNorm (vi t - vi₀) (2 : ℝ≥0∞) μ) F (𝓝 0) := by
    rw [hviEq]
    exact hviCoordConv
  simpa only [ui, vi, ui₀, vi₀] using eeCoerciveScalarPairingTendsto μ F ui vi ui₀ vi₀
    hui hvi hui₀ hvi₀ huiConv hviConv

private theorem eeCoerciveIntegralFinsetSum
    {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (s : Finset ι)
    (g : ι → α → ℝ) (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ x, ∑ i ∈ s, g i x ∂μ = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have hgs : ∀ j ∈ s, Integrable (g j) μ :=
        fun j hj => hg j (Finset.mem_insert_of_mem hj)
      have hsum : Integrable (fun x => ∑ j ∈ s, g j x) μ := integrable_finsetSum s hgs
      calc
        ∫ x, ∑ j ∈ insert i s, g j x ∂μ =
            ∫ x, g i x + ∑ j ∈ s, g j x ∂μ := by
              congr 1
              funext x
              simp [Finset.sum_insert, hi]
        _ = (∫ x, g i x ∂μ) + ∫ x, ∑ j ∈ s, g j x ∂μ :=
              integral_add (hg i (Finset.mem_insert_self i s)) hsum
        _ = ∑ j ∈ insert i s, ∫ x, g j x ∂μ := by
              rw [ih hgs, Finset.sum_insert hi]

private theorem eeCoerciveLpPairingTendsto
    {α : Type*} {d : ℕ} [MeasurableSpace α]
    (μ : Measure α) (F : Filter ℝ)
    (u : ℝ → α → GKEK.Pos d) (v : ℝ → α → GKEK.Pos d)
    (u₀ v₀ : α → GKEK.Pos d)
    (hu : ∀ t, MemLp (u t) (2 : ℝ≥0∞) μ)
    (hv : ∀ t, MemLp (v t) (2 : ℝ≥0∞) μ)
    (hu₀ : MemLp u₀ (2 : ℝ≥0∞) μ) (hv₀ : MemLp v₀ (2 : ℝ≥0∞) μ)
    (huConv : Tendsto (fun t => eLpNorm (u t - u₀) (2 : ℝ≥0∞) μ) F (𝓝 0))
    (hvConv : Tendsto (fun t => eLpNorm (v t - v₀) (2 : ℝ≥0∞) μ) F (𝓝 0)) :
    Tendsto (fun t => ∫ x, inner ℝ (u t x) (v t x) ∂μ) F
      (𝓝 (∫ x, inner ℝ (u₀ x) (v₀ x) ∂μ)) := by
  have hcoord (i : Fin d) : Tendsto
      (fun t => ∫ x, u t x i * v t x i ∂μ) F
      (𝓝 (∫ x, u₀ x i * v₀ x i ∂μ)) :=
    eeCoerciveCoordPairingTendsto μ F u v u₀ v₀ hu hv hu₀ hv₀ huConv hvConv i
  have hsum : ∀ s : Finset (Fin d), Tendsto
      (fun t => ∑ i ∈ s, ∫ x, u t x i * v t x i ∂μ) F
      (𝓝 (∑ i ∈ s, ∫ x, u₀ x i * v₀ x i ∂μ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) F (𝓝 0))
    | @insert i s hi ih =>
        simpa only [Finset.sum_insert hi] using (hcoord i).add ih
  have hsumUniv := hsum Finset.univ
  have htarget (t : ℝ) :
      (∫ x, inner ℝ (u t x) (v t x) ∂μ) =
        ∑ i ∈ Finset.univ, ∫ x, u t x i * v t x i ∂μ := by
    have hfun : (fun x => inner ℝ (u t x) (v t x)) =
        (fun x => ∑ i ∈ Finset.univ, u t x i * v t x i) := by
      funext x
      simp [PiLp.inner_apply, mul_comm]
    rw [hfun]
    apply eeCoerciveIntegralFinsetSum
    intro i hi
    exact memLp_one_iff_integrable.mp
      ((eeCoerciveCoordMemLp μ (u t) (hu t) i).mul
        (eeCoerciveCoordMemLp μ (v t) (hv t) i))
  have htarget₀ :
      (∫ x, inner ℝ (u₀ x) (v₀ x) ∂μ) =
        ∑ i ∈ Finset.univ, ∫ x, u₀ x i * v₀ x i ∂μ := by
    have hfun : (fun x => inner ℝ (u₀ x) (v₀ x)) =
        (fun x => ∑ i ∈ Finset.univ, u₀ x i * v₀ x i) := by
      funext x
      simp [PiLp.inner_apply, mul_comm]
    rw [hfun]
    apply eeCoerciveIntegralFinsetSum
    intro i hi
    exact memLp_one_iff_integrable.mp
      ((eeCoerciveCoordMemLp μ u₀ hu₀ i).mul
        (eeCoerciveCoordMemLp μ v₀ hv₀ i))
  simpa only [← htarget, ← htarget₀] using hsumUniv

private theorem eeCoerciveLpSmulTendsto
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure α) (F : Filter ℝ) (a : α → ℝ)
    (ha : AEStronglyMeasurable a μ) (M : ℝ)
    (haM : ∀ᵐ x ∂μ, ‖a x‖ ≤ M)
    (u : ℝ → α → E) (u₀ : α → E)
    (hu : ∀ t, MemLp (u t) (2 : ℝ≥0∞) μ) (hu₀ : MemLp u₀ (2 : ℝ≥0∞) μ)
    (huConv : Tendsto (fun t => eLpNorm (u t - u₀) (2 : ℝ≥0∞) μ) F (𝓝 0)) :
    Tendsto (fun t => eLpNorm (fun x => a x • u t x - a x • u₀ x)
      (2 : ℝ≥0∞) μ) F (𝓝 0) := by
  have hscaled : Tendsto
      (fun t => ENNReal.ofReal M * eLpNorm (u t - u₀) (2 : ℝ≥0∞) μ) F (𝓝 0) := by
    simpa using
      (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M) (b := 0) huConv
        (Or.inr (by simp)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscaled ?_ ?_
  · filter_upwards [] with t
    exact bot_le
  · filter_upwards [] with t
    have hdiff : MemLp (fun x => u t x - u₀ x) (2 : ℝ≥0∞) μ := (hu t).sub hu₀
    have hmulMeas : AEStronglyMeasurable
        (fun x => a x • (u t x - u₀ x)) μ := ha.smul hdiff.aestronglyMeasurable
    have hmulBound : ∀ᵐ x ∂μ,
        ‖a x • (u t x - u₀ x)‖ ≤ M * ‖u t x - u₀ x‖ := by
      filter_upwards [haM] with x hax
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right hax (norm_nonneg _)
    have hnorm := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmulMeas hmulBound
      (2 : ℝ≥0∞)
    have heq : (fun x => a x • u t x - a x • u₀ x) =
        fun x => a x • (u t x - u₀ x) := by
      funext x
      rw [smul_sub]
    rw [heq]
    exact hnorm

private theorem eeCoerciveScalarPairingTendstoEventually
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (F : Filter ℝ)
    (u v : ℝ → α → ℝ) (u₀ v₀ : α → ℝ)
    (huEvent : ∀ᶠ t in F, MemLp (u t) (2 : ℝ≥0∞) μ)
    (hvEvent : ∀ᶠ t in F, MemLp (v t) (2 : ℝ≥0∞) μ)
    (hu₀ : MemLp u₀ (2 : ℝ≥0∞) μ) (hv₀ : MemLp v₀ (2 : ℝ≥0∞) μ)
    (huConv : Tendsto (fun t => eLpNorm (u t - u₀) (2 : ℝ≥0∞) μ) F (𝓝 0))
    (hvConv : Tendsto (fun t => eLpNorm (v t - v₀) (2 : ℝ≥0∞) μ) F (𝓝 0)) :
    Tendsto (fun t => ∫ x, u t x * v t x ∂μ) F
      (𝓝 (∫ x, u₀ x * v₀ x ∂μ)) := by
  classical
  let U : ℝ → α → ℝ := fun t => if h : MemLp (u t) (2 : ℝ≥0∞) μ then u t else u₀
  let V : ℝ → α → ℝ := fun t => if h : MemLp (v t) (2 : ℝ≥0∞) μ then v t else v₀
  have hUMem : ∀ t, MemLp (U t) (2 : ℝ≥0∞) μ := by
    intro t
    by_cases h : MemLp (u t) (2 : ℝ≥0∞) μ
    · simp [U, h]
    · simpa [U, h] using hu₀
  have hVMem : ∀ t, MemLp (V t) (2 : ℝ≥0∞) μ := by
    intro t
    by_cases h : MemLp (v t) (2 : ℝ≥0∞) μ
    · simp [V, h]
    · simpa [V, h] using hv₀
  have hUConv : Tendsto (fun t => eLpNorm (U t - u₀) (2 : ℝ≥0∞) μ) F (𝓝 0) := by
    refine huConv.congr' ?_
    filter_upwards [huEvent] with t ht
    simp [U, ht]
  have hVConv : Tendsto (fun t => eLpNorm (V t - v₀) (2 : ℝ≥0∞) μ) F (𝓝 0) := by
    refine hvConv.congr' ?_
    filter_upwards [hvEvent] with t ht
    simp [V, ht]
  have hpair := eeCoerciveScalarPairingTendsto μ F U V u₀ v₀
    hUMem hVMem hu₀ hv₀ hUConv hVConv
  refine hpair.congr' ?_
  filter_upwards [huEvent, hvEvent] with t htu htv
  have hfun : (fun x => U t x * V t x) = (fun x => u t x * v t x) := by
    funext x
    simp [U, V, htu, htv]
  rw [hfun]

private theorem eeCoerciveVectorPairingTendstoEventually
    {α : Type*} {d : ℕ} [MeasurableSpace α] (μ : Measure α) (F : Filter ℝ)
    (u v : ℝ → α → GKEK.Pos d) (u₀ v₀ : α → GKEK.Pos d)
    (huEvent : ∀ᶠ t in F, MemLp (u t) (2 : ℝ≥0∞) μ)
    (hvEvent : ∀ᶠ t in F, MemLp (v t) (2 : ℝ≥0∞) μ)
    (hu₀ : MemLp u₀ (2 : ℝ≥0∞) μ) (hv₀ : MemLp v₀ (2 : ℝ≥0∞) μ)
    (huConv : Tendsto (fun t => eLpNorm (u t - u₀) (2 : ℝ≥0∞) μ) F (𝓝 0))
    (hvConv : Tendsto (fun t => eLpNorm (v t - v₀) (2 : ℝ≥0∞) μ) F (𝓝 0)) :
    Tendsto (fun t => ∫ x, inner ℝ (u t x) (v t x) ∂μ) F
      (𝓝 (∫ x, inner ℝ (u₀ x) (v₀ x) ∂μ)) := by
  classical
  let U : ℝ → α → GKEK.Pos d := fun t => if h : MemLp (u t) (2 : ℝ≥0∞) μ then u t else u₀
  let V : ℝ → α → GKEK.Pos d := fun t => if h : MemLp (v t) (2 : ℝ≥0∞) μ then v t else v₀
  have hUMem : ∀ t, MemLp (U t) (2 : ℝ≥0∞) μ := by
    intro t
    by_cases h : MemLp (u t) (2 : ℝ≥0∞) μ
    · simp [U, h]
    · simpa [U, h] using hu₀
  have hVMem : ∀ t, MemLp (V t) (2 : ℝ≥0∞) μ := by
    intro t
    by_cases h : MemLp (v t) (2 : ℝ≥0∞) μ
    · simp [V, h]
    · simpa [V, h] using hv₀
  have hUConv : Tendsto (fun t => eLpNorm (U t - u₀) (2 : ℝ≥0∞) μ) F (𝓝 0) := by
    refine huConv.congr' ?_
    filter_upwards [huEvent] with t ht
    simp [U, ht]
  have hVConv : Tendsto (fun t => eLpNorm (V t - v₀) (2 : ℝ≥0∞) μ) F (𝓝 0) := by
    refine hvConv.congr' ?_
    filter_upwards [hvEvent] with t ht
    simp [V, ht]
  have hpair := eeCoerciveLpPairingTendsto μ F U V u₀ v₀
    hUMem hVMem hu₀ hv₀ hUConv hVConv
  refine hpair.congr' ?_
  filter_upwards [huEvent, hvEvent] with t htu htv
  have hfun : (fun x => inner ℝ (U t x) (V t x)) =
      (fun x => inner ℝ (u t x) (v t x)) := by
    funext x
    simp [U, V, htu, htv]
  rw [hfun]

private theorem eeCoerciveLpSmulTendstoEventually
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure α) (F : Filter ℝ) (a : α → ℝ)
    (ha : AEStronglyMeasurable a μ) (M : ℝ)
    (haM : ∀ᵐ x ∂μ, ‖a x‖ ≤ M)
    (u : ℝ → α → E) (u₀ : α → E)
    (huEvent : ∀ᶠ t in F, MemLp (u t) (2 : ℝ≥0∞) μ)
    (hu₀ : MemLp u₀ (2 : ℝ≥0∞) μ)
    (huConv : Tendsto (fun t => eLpNorm (u t - u₀) (2 : ℝ≥0∞) μ) F (𝓝 0)) :
    Tendsto (fun t => eLpNorm (fun x => a x • u t x - a x • u₀ x)
      (2 : ℝ≥0∞) μ) F (𝓝 0) := by
  classical
  let U : ℝ → α → E := fun t => if h : MemLp (u t) (2 : ℝ≥0∞) μ then u t else u₀
  have hUMem : ∀ t, MemLp (U t) (2 : ℝ≥0∞) μ := by
    intro t
    by_cases h : MemLp (u t) (2 : ℝ≥0∞) μ
    · simp [U, h]
    · simpa [U, h] using hu₀
  have hUConv : Tendsto (fun t => eLpNorm (U t - u₀) (2 : ℝ≥0∞) μ) F (𝓝 0) := by
    refine huConv.congr' ?_
    filter_upwards [huEvent] with t ht
    simp [U, ht]
  have hmul := eeCoerciveLpSmulTendsto μ F a ha M haM U u₀ hUMem hu₀ hUConv
  refine hmul.congr' ?_
  filter_upwards [huEvent] with t ht
  apply eLpNorm_congr_ae
  filter_upwards [] with x
  simp [U, ht]

set_option linter.style.haveILetI false in
private theorem eeCoerciveLpCLMTendstoEventually
    {α E F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure α) (fil : Filter ℝ) (L : α → E →L[ℝ] F)
    (hL : AEStronglyMeasurable L μ) (M : ℝ)
    (hLbound : ∀ᵐ x ∂μ, ‖L x‖ ≤ M)
    (u : ℝ → α → E) (u₀ : α → E)
    (huEvent : ∀ᶠ t in fil, MemLp (u t) (2 : ℝ≥0∞) μ)
    (hu₀ : MemLp u₀ (2 : ℝ≥0∞) μ)
    (huConv : Tendsto (fun t => eLpNorm (u t - u₀) (2 : ℝ≥0∞) μ) fil (𝓝 0)) :
    Tendsto (fun t => eLpNorm (fun x => L x (u t x) - L x (u₀ x))
      (2 : ℝ≥0∞) μ) fil (𝓝 0) ∧
    MemLp (fun x => L x (u₀ x)) (2 : ℝ≥0∞) μ ∧
    ∀ᶠ t in fil, MemLp (fun x => L x (u t x)) (2 : ℝ≥0∞) μ := by
  classical
  let U : ℝ → α → E := fun t => if h : MemLp (u t) (2 : ℝ≥0∞) μ then u t else u₀
  have hUMem : ∀ t, MemLp (U t) (2 : ℝ≥0∞) μ := by
    intro t
    by_cases h : MemLp (u t) (2 : ℝ≥0∞) μ
    · simp [U, h]
    · simpa [U, h] using hu₀
  have hUConv : Tendsto (fun t => eLpNorm (U t - u₀) (2 : ℝ≥0∞) μ) fil (𝓝 0) := by
    refine huConv.congr' ?_
    filter_upwards [huEvent] with t ht
    simp [U, ht]
  letI instEECoerciveCLMExponentFact : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hLmem : MemLp L ⊤ μ := memLp_top_of_bound hL M hLbound
  have hscaled : Tendsto
      (fun t => ENNReal.ofReal M * eLpNorm (U t - u₀) (2 : ℝ≥0∞) μ)
      fil (𝓝 0) := by
    simpa using (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M) (b := 0) hUConv
      (Or.inr (by simp)))
  have hdiff (t : ℝ) : MemLp (fun x => U t x - u₀ x) (2 : ℝ≥0∞) μ :=
    (hUMem t).sub hu₀
  have hmapmeas (t : ℝ) : AEStronglyMeasurable
      (fun x => L x (U t x - u₀ x)) μ := by
    exact (ContinuousLinearMap.apply ℝ F).flip.aestronglyMeasurable_comp₂
      hLmem.aestronglyMeasurable (hdiff t).aestronglyMeasurable
  have hmapMem (t : ℝ) : MemLp (fun x => L x (U t x - u₀ x))
      (2 : ℝ≥0∞) μ := by
    have hnorm : MemLp (fun x => ‖L x‖ * ‖U t x - u₀ x‖)
        (2 : ℝ≥0∞) μ := hLmem.norm.mul (hdiff t).norm
    apply hnorm.of_le (hmapmeas t)
    filter_upwards with x
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using
      ContinuousLinearMap.le_opNorm (L x) (U t x - u₀ x)
  have hmapBound (t : ℝ) : ∀ᵐ x ∂μ,
      ‖L x (U t x - u₀ x)‖ ≤ M * ‖U t x - u₀ x‖ := by
    filter_upwards [hLbound] with x hx
    calc
      ‖L x (U t x - u₀ x)‖ ≤ ‖L x‖ * ‖U t x - u₀ x‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * ‖U t x - u₀ x‖ :=
        mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hmapConv : Tendsto
      (fun t => eLpNorm (fun x => L x (U t x) - L x (u₀ x))
        (2 : ℝ≥0∞) μ) fil (𝓝 0) := by
    have hle (t : ℝ) : eLpNorm
        (fun x => L x (U t x) - L x (u₀ x)) (2 : ℝ≥0∞) μ ≤
        ENNReal.ofReal M * eLpNorm (U t - u₀) (2 : ℝ≥0∞) μ := by
      have heq : (fun x => L x (U t x) - L x (u₀ x)) =
          fun x => L x (U t x - u₀ x) := by
        funext x
        exact (map_sub (L x) (U t x) (u₀ x)).symm
      rw [heq]
      exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (hmapmeas t) (hmapBound t) (2 : ℝ≥0∞)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hscaled ?_ ?_
    · filter_upwards [] with t
      exact bot_le
    · exact Filter.Eventually.of_forall hle
  have hmap₀meas : AEStronglyMeasurable (fun x => L x (u₀ x)) μ := by
    exact (ContinuousLinearMap.apply ℝ F).flip.aestronglyMeasurable_comp₂
      hLmem.aestronglyMeasurable hu₀.aestronglyMeasurable
  have hmap₀bound : ∀ᵐ x ∂μ,
      ‖L x (u₀ x)‖ ≤ ‖L x‖ * ‖u₀ x‖ := by
    filter_upwards [] with x
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using
      ContinuousLinearMap.le_opNorm (L x) (u₀ x)
  have hmap₀ : MemLp (fun x => L x (u₀ x)) (2 : ℝ≥0∞) μ := by
    have hnorm : MemLp (fun x => ‖L x‖ * ‖u₀ x‖) (2 : ℝ≥0∞) μ :=
      hLmem.norm.mul hu₀.norm
    apply hnorm.of_le hmap₀meas
    filter_upwards [hmap₀bound] with x hx
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using hx
  have hmapEventU : ∀ᶠ t in fil,
      MemLp (fun x => L x (U t x)) (2 : ℝ≥0∞) μ := by
    have hsmall : ∀ᶠ t in fil, eLpNorm
        (fun x => L x (U t x) - L x (u₀ x)) (2 : ℝ≥0∞) μ < 1 :=
      hmapConv.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [hsmall] with t ht
    have hdiff' : MemLp (fun x => L x (U t x) - L x (u₀ x))
        (2 : ℝ≥0∞) μ := by
      simpa only [memLp_iff] using
        lt_trans ht (by simp : (1 : ℝ≥0∞) < (⊤ : ℝ≥0∞))
    have hsum := hdiff'.add hmap₀
    have heq : (fun x => L x (U t x)) =
        (fun x => (L x (U t x) - L x (u₀ x)) + L x (u₀ x)) := by
      funext x
      exact (sub_add_cancel _ _).symm
    rw [heq]
    exact hsum
  refine ⟨?_, hmap₀, ?_⟩
  · refine hmapConv.congr' ?_
    filter_upwards [huEvent] with t ht
    apply eLpNorm_congr_ae
    filter_upwards [] with x
    simp [U, ht]
  · filter_upwards [huEvent, hmapEventU] with t ht hmem
    simpa [U, ht] using hmem

private theorem eeCoerciveFDerivAffineApply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : F → ℝ) (L : E →L[ℝ] F) (a : F) (x v : E)
    (hg : DifferentiableAt ℝ g (L x + a)) :
    fderiv ℝ (fun y => g (L y + a)) x v = fderiv ℝ g (L x + a) (L v) := by
  have hA : HasFDerivAt (fun y : E => L y + a) L x :=
    (L.hasFDerivAt (x := x)).add_const a
  rw [show (fun y : E => g (L y + a)) = g ∘ (fun y => L y + a) by rfl,
    fderiv_comp x hg hA.differentiableAt, hA.fderiv]
  rfl

private def eeCoercivePhasePairLinear {d : ℕ}
    (A B : GKEK.Pos d →L[ℝ] GKEK.Pos d) : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm.toContinuousLinearMap
    ∘L A.prod B

private theorem eeCoercivePhasePairLinearApply {d : ℕ}
    (A B : GKEK.Pos d →L[ℝ] GKEK.Pos d) (x : GKEK.Pos d) :
    eeCoercivePhasePairLinear A B x = GKEK.Phase.mk (A x) (B x) := rfl

private theorem eeCoercivePhaseMkAdd {d : ℕ}
    (q₁ p₁ q₂ p₂ : GKEK.Pos d) :
    GKEK.Phase.mk q₁ p₁ + GKEK.Phase.mk q₂ p₂ =
      GKEK.Phase.mk (q₁ + q₂) (p₁ + p₂) := by
  apply WithLp.ofLp_injective 2
  ext i <;> simp [GKEK.Phase.mk]

private theorem eeCoercivePSliceFDeriv {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (t : ℝ) (q p e : GKEK.Pos d)
    (hφ : DifferentiableAt ℝ φ (t, GKEK.Phase.mk q p)) :
    fderiv ℝ (fun p' : GKEK.Pos d => φ (t, GKEK.Phase.mk q p')) p e =
      fderiv ℝ φ (t, GKEK.Phase.mk q p) (0, GKEK.Phase.mk 0 e) := by
  let A : GKEK.Pos d →L[ℝ] GKEK.Pos d := 0
  let B : GKEK.Pos d →L[ℝ] GKEK.Pos d := ContinuousLinearMap.id ℝ (GKEK.Pos d)
  let L : GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) :=
    (0 : GKEK.Pos d →L[ℝ] ℝ).prod (eeCoercivePhasePairLinear A B)
  let a : ℝ × GKEK.Phase d := (t, GKEK.Phase.mk q 0)
  have hmap (x : GKEK.Pos d) : L x + a = (t, GKEK.Phase.mk q x) := by
    apply Prod.ext
    · simp [L, a]
    · change eeCoercivePhasePairLinear A B x + GKEK.Phase.mk q 0 =
        GKEK.Phase.mk q x
      rw [eeCoercivePhasePairLinearApply, eeCoercivePhaseMkAdd]
      simp [A, B]
  have hpoint : L p + a = (t, GKEK.Phase.mk q p) := hmap p
  have hcomp := eeCoerciveFDerivAffineApply φ L a p e
    (by simpa [hpoint] using hφ)
  have hfun : (fun x : GKEK.Pos d => φ (t, GKEK.Phase.mk q x)) =
      fun x => φ (L x + a) := by
    funext x
    rw [hmap]
  rw [hfun, hcomp, hpoint]
  congr 2

private theorem eeCoerciveGradientCoordinate {d : ℕ}
    (φ : GKEK.Pos d → ℝ) (x : GKEK.Pos d) (i : Fin d) :
    gradient φ x i = fderiv ℝ φ x (EuclideanSpace.single i 1) := by
  calc
    gradient φ x i = inner ℝ (gradient φ x) (EuclideanSpace.single i 1) := by
      rw [EuclideanSpace.inner_single_right]
      simp
    _ = fderiv ℝ φ x (EuclideanSpace.single i 1) := inner_gradient_left

private theorem eeCoerciveGradPCoordinate {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d)
    (hφ : DifferentiableAt ℝ φ z) :
    GKEK.gradP φ z i = fderiv ℝ φ z (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
  rw [GKEK.gradP, eeCoerciveGradientCoordinate]
  exact eeCoercivePSliceFDeriv φ z.1 z.2.q z.2.p
    (EuclideanSpace.single i 1) hφ

private theorem eeCoerciveGradPContinuousOn {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (hU : IsOpen U)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiffOn ℝ ∞ φ U) :
    ContinuousOn (GKEK.gradP φ) U := by
  have hφderiv : ContinuousOn (fun z => fderiv ℝ φ z) U :=
    hφ.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have hcoord (i : Fin d) : ContinuousOn (fun z => GKEK.gradP φ z i) U := by
    have hEval : ContinuousOn
        (fun z => fderiv ℝ φ z (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) U :=
      hφderiv.clm_apply continuousOn_const
    exact hEval.congr (fun z hz =>
      eeCoerciveGradPCoordinate φ z i
        (((hφ z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)))
  have hcoords : ContinuousOn (fun z => fun i : Fin d => GKEK.gradP φ z i) U :=
    continuousOn_pi.mpr hcoord
  have hto : ContinuousOn
      (fun z => WithLp.toLp 2 (fun i : Fin d => GKEK.gradP φ z i)) U :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp_continuousOn hcoords
  have hEq : (fun z => GKEK.gradP φ z) =
      fun z => WithLp.toLp 2 (fun i : Fin d => GKEK.gradP φ z i) := by
    funext z
    apply WithLp.ofLp_injective
    rfl
  change ContinuousOn (fun z => GKEK.gradP φ z) U
  rw [hEq]
  exact hto

private theorem eeCoerciveTimeFDeriv {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hφ : DifferentiableAt ℝ φ z) :
    GKEK.dT φ z = fderiv ℝ φ z (1, GKEK.Phase.mk 0 0) := by
  let L : ℝ →L[ℝ] (ℝ × GKEK.Phase d) :=
    (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] GKEK.Phase d)
  let a : ℝ × GKEK.Phase d := (0, z.2)
  have hpoint : L z.1 + a = z := by simp [L, a]
  have hdiff : DifferentiableAt ℝ φ (L z.1 + a) := by simpa [hpoint] using hφ
  have hfun : (fun t : ℝ => φ (t, z.2)) = fun t => φ (L t + a) := by
    funext t
    simp [L, a]
  rw [GKEK.dT, hfun]
  change deriv (fun t : ℝ => φ (L t + a)) z.1 = _
  rw [(fderiv_apply_one_eq_deriv (f := fun t : ℝ => φ (L t + a)) (x := z.1)).symm]
  rw [eeCoerciveFDerivAffineApply φ L a z.1 1 hdiff]
  have hzero : GKEK.Phase.mk (0 : GKEK.Pos d) 0 = 0 := by
    apply WithLp.ofLp_injective 2
    ext i <;> simp [GKEK.Phase.mk]
  rw [hpoint]
  have hLone : L 1 = (1, GKEK.Phase.mk 0 0) := by simp [L, hzero]
  rw [hLone]

private theorem eeCoerciveQSliceFDeriv {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (t : ℝ) (q p e : GKEK.Pos d)
    (hφ : DifferentiableAt ℝ φ (t, GKEK.Phase.mk q p)) :
    fderiv ℝ (fun q' : GKEK.Pos d => φ (t, GKEK.Phase.mk q' p)) q e =
      fderiv ℝ φ (t, GKEK.Phase.mk q p) (0, GKEK.Phase.mk e 0) := by
  let A : GKEK.Pos d →L[ℝ] GKEK.Pos d := ContinuousLinearMap.id ℝ (GKEK.Pos d)
  let B : GKEK.Pos d →L[ℝ] GKEK.Pos d := 0
  let L : GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) :=
    (0 : GKEK.Pos d →L[ℝ] ℝ).prod (eeCoercivePhasePairLinear A B)
  let a : ℝ × GKEK.Phase d := (t, GKEK.Phase.mk 0 p)
  have hmap (x : GKEK.Pos d) : L x + a = (t, GKEK.Phase.mk x p) := by
    apply Prod.ext
    · simp [L, a]
    · change eeCoercivePhasePairLinear A B x + GKEK.Phase.mk 0 p =
        GKEK.Phase.mk x p
      rw [eeCoercivePhasePairLinearApply, eeCoercivePhaseMkAdd]
      simp [A, B]
  have hpoint : L q + a = (t, GKEK.Phase.mk q p) := hmap q
  have hcomp := eeCoerciveFDerivAffineApply φ L a q e
    (by simpa [hpoint] using hφ)
  have hfun : (fun x : GKEK.Pos d => φ (t, GKEK.Phase.mk x p)) =
      fun x => φ (L x + a) := by
    funext x
    rw [hmap]
  rw [hfun, hcomp, hpoint]
  congr 2

private theorem eeCoerciveGradQCoordinate {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d)
    (hφ : DifferentiableAt ℝ φ z) :
    GKEK.gradQ φ z i =
      fderiv ℝ φ z (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0) := by
  rw [GKEK.gradQ, eeCoerciveGradientCoordinate]
  exact eeCoerciveQSliceFDeriv φ z.1 z.2.q z.2.p
    (EuclideanSpace.single i 1) hφ

private def eeCoerciveMomentumCoordinateCLM {d : ℕ} (i : Fin d) :
    (ℝ × GKEK.Phase d) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp
    ((WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).comp
      (ContinuousLinearMap.snd ℝ ℝ (GKEK.Phase d)))

private theorem eeCoerciveTransportFDeriv {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hφ : DifferentiableAt ℝ φ z) :
    GKEK.kineticTransport φ z =
      fderiv ℝ φ z (1, GKEK.Phase.mk 0 0) +
        ∑ i : Fin d, z.2.p i *
          fderiv ℝ φ z (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0) := by
  rw [GKEK.kineticTransport, eeCoerciveTimeFDeriv φ z hφ]
  have hcoord (i : Fin d) : GKEK.gradQ φ z i =
      fderiv ℝ φ z (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0) :=
    eeCoerciveGradQCoordinate φ z i hφ
  have hinner : inner ℝ z.2.p (GKEK.gradQ φ z) =
      ∑ i : Fin d, z.2.p i *
        fderiv ℝ φ z (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0) := by
    rw [PiLp.inner_apply]
    simp_rw [hcoord]
    apply Finset.sum_congr rfl
    intro i hi
    simp [mul_comm]
  rw [hinner]

private theorem eeCoerciveTransportContinuousOn {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (hU : IsOpen U)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiffOn ℝ ∞ φ U) :
    ContinuousOn (GKEK.kineticTransport φ) U := by
  have hφderiv : ContinuousOn (fun z => fderiv ℝ φ z) U :=
    hφ.continuousOn_fderiv_of_isOpen hU (by norm_num)
  let tdir : ℝ × GKEK.Phase d := (1, GKEK.Phase.mk 0 0)
  let qdir (i : Fin d) : ℝ × GKEK.Phase d :=
    (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0)
  let T : ℝ × GKEK.Phase d → ℝ := fun z =>
    fderiv ℝ φ z tdir + ∑ i : Fin d, z.2.p i * fderiv ℝ φ z (qdir i)
  have htime : ContinuousOn (fun z => fderiv ℝ φ z tdir) U :=
    hφderiv.clm_apply continuousOn_const
  have hmomentum (i : Fin d) :
      ContinuousOn (fun z => fderiv ℝ φ z (qdir i)) U :=
    hφderiv.clm_apply continuousOn_const
  have hp (i : Fin d) : ContinuousOn (fun z => z.2.p i) U := by
    have hfun (z : ℝ × GKEK.Phase d) : z.2.p i = eeCoerciveMomentumCoordinateCLM i z := rfl
    have hEq : (fun z => z.2.p i) = eeCoerciveMomentumCoordinateCLM i := by
      funext z
      exact hfun z
    rw [hEq]
    exact (eeCoerciveMomentumCoordinateCLM i).continuous.continuousOn
  have hTcont : ContinuousOn T U := by
    unfold T
    exact htime.add (continuousOn_finsetSum Finset.univ fun i _ =>
      (hp i).mul (hmomentum i))
  have hEq : EqOn T (GKEK.kineticTransport φ) U := by
    intro z hz
    have hcontAt : ContDiffAt ℝ ∞ φ z :=
      (hφ z hz).contDiffAt (hU.mem_nhds hz)
    have hdiff : DifferentiableAt ℝ φ z := hcontAt.differentiableAt (by norm_num)
    simpa [tdir, qdir] using (eeCoerciveTransportFDeriv φ z hdiff).symm
  exact hTcont.congr hEq.symm

private def eeCoerciveSupportDilationFormula {d : ℕ} (r : ℝ)
    (z : ℝ × GKEK.Phase d) : ℝ × GKEK.Phase d :=
  (r ^ 2 * z.1, GKEK.Phase.mk (r ^ 3 • z.2.q) (r • z.2.p))

private theorem eeCoerciveSupportDilationInverse {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z : ℝ × GKEK.Phase d) :
    GKEK.kineticDilation r hr (GKEK.kineticDilation r⁻¹ (inv_pos.mpr hr) z) = z := by
  apply Prod.ext
  · simp only [GKEK.kineticDilation]
    have hp : r ^ 2 * r⁻¹ ^ 2 = 1 := by field_simp [hr.ne']
    rw [← mul_assoc, hp, one_mul]
  · apply WithLp.ofLp_injective 2
    simp only [GKEK.kineticDilation, GKEK.Phase.mk, GKEK.Phase.q,
      GKEK.Phase.p, WithLp.ofLp_toLp]
    apply Prod.ext
    · rw [smul_smul]
      have hp : r ^ 3 * r⁻¹ ^ 3 = 1 := by field_simp [hr.ne']
      rw [hp, one_smul]
    · simp [smul_smul, mul_inv_cancel₀ hr.ne']

private theorem eeCoerciveSupportScaledKernel {d : ℕ}
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρc : HasCompactSupport ρ)
    (r : ℝ) (hr : 0 < r) :
    ∀ a ∈ tsupport (fun z => Real.rpow r (-(4 * (d : ℝ) + 2)) *
      ρ (GKEK.kineticDilation r⁻¹ (inv_pos.mpr hr) z)),
      ∃ s ∈ tsupport ρ, a = GKEK.kineticDilation r hr s := by
  let k : ℝ × GKEK.Phase d → ℝ := fun z =>
    Real.rpow r (-(4 * (d : ℝ) + 2)) *
      ρ (GKEK.kineticDilation r⁻¹ (inv_pos.mpr hr) z)
  let D : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := GKEK.kineticDilation r hr
  have hD : Continuous D := by
    change Continuous (fun z : ℝ × GKEK.Phase d =>
      (r ^ 2 * z.1, GKEK.Phase.mk (r ^ 3 • z.2.q) (r • z.2.p)))
    fun_prop [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have himage : IsCompact (D '' tsupport ρ) := hρc.isCompact.image hD
  have hsupp : Function.support k ⊆ D '' tsupport ρ := by
    intro a ha
    have hρa : ρ (GKEK.kineticDilation r⁻¹ (inv_pos.mpr hr) a) ≠ 0 := by
      have hka : k a ≠ 0 := Function.mem_support.mp ha
      exact (mul_ne_zero_iff.mp hka).2
    have hs : GKEK.kineticDilation r⁻¹ (inv_pos.mpr hr) a ∈ tsupport ρ :=
      subset_closure (Function.mem_support.mpr hρa)
    exact ⟨GKEK.kineticDilation r⁻¹ (inv_pos.mpr hr) a, hs,
      eeCoerciveSupportDilationInverse r hr a⟩
  intro a ha
  have him : a ∈ D '' tsupport ρ := closure_minimal hsupp himage.isClosed ha
  rcases him with ⟨s, hs, hsa⟩
  exact ⟨s, hs, hsa.symm⟩

private theorem eeCoerciveSmallMollifierSupport {d : ℕ}
    (U K : Set (ℝ × GKEK.Phase d)) (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρc : HasCompactSupport ρ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r (hr : 0 < r), r < r₀ →
      ∀ a ∈ tsupport (fun z => Real.rpow r (-(4 * (d : ℝ) + 2)) *
        ρ (GKEK.kineticDilation r⁻¹ (inv_pos.mpr hr) z)),
      ∀ z ∈ K, GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z ∈ U := by
  classical
  obtain ⟨η, hη, hηU⟩ := hK.exists_cthickening_subset_open hU hKU
  let Φ : ℝ × ((ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d)) →
      ℝ × GKEK.Phase d := fun x =>
    GKEK.kolmogorovMul
      (GKEK.kolmogorovInv (eeCoerciveSupportDilationFormula x.1 x.2.1)) x.2.2
  let C : Set (ℝ × ((ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d))) :=
    Set.Icc 0 1 ×ˢ (tsupport ρ ×ˢ K)
  have hC : IsCompact C := isCompact_Icc.prod (hρc.isCompact.prod hK)
  have hΦ : Continuous Φ := by
    change Continuous (fun x : ℝ × ((ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d)) =>
      GKEK.kolmogorovMul
        (GKEK.kolmogorovInv (eeCoerciveSupportDilationFormula x.1 x.2.1)) x.2.2)
    fun_prop [eeCoerciveSupportDilationFormula, GKEK.kolmogorovMul,
      GKEK.kolmogorovInv, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hUC : UniformContinuousOn Φ C := hC.uniformContinuousOn_of_continuous hΦ.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hUC
  obtain ⟨r₁, hr₁, hmod⟩ := hUC η hη
  refine ⟨min r₁ 1, lt_min hr₁ (by norm_num), ?_⟩
  intro r hr hr₀ a ha z hz
  rcases eeCoerciveSupportScaledKernel ρ hρc r hr a ha with ⟨s, hs, has⟩
  have hr1 : r ≤ 1 := (lt_of_lt_of_le hr₀ (min_le_right ..)).le
  have hx : (r, (s, z)) ∈ C := by
    simp only [C, Set.mem_prod, Set.mem_Icc]
    exact ⟨⟨le_of_lt hr, hr1⟩, hs, hz⟩
  have hy : (0, (s, z)) ∈ C := by simp [C, hs, hz]
  have hdist : dist (r, (s, z)) (0, (s, z)) < r₁ := by
    rw [dist_prod_same_right, Real.dist_eq, sub_zero, abs_of_pos hr]
    exact lt_of_lt_of_le hr₀ (min_le_left ..)
  have hclose := hmod (r, (s, z)) hx (0, (s, z)) hy hdist
  have hzero : eeCoerciveSupportDilationFormula 0 s = 0 := by
    apply Prod.ext
    · simp [eeCoerciveSupportDilationFormula]
    · apply WithLp.ofLp_injective 2
      simp [eeCoerciveSupportDilationFormula, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p]
  have hmul0 : GKEK.kolmogorovMul (0, GKEK.Phase.mk 0 0) z = z := by
    apply Prod.ext
    · simp [GKEK.kolmogorovMul]
    · apply WithLp.ofLp_injective 2
      simp only [GKEK.kolmogorovMul, GKEK.Phase.mk, WithLp.ofLp_toLp,
        GKEK.Phase.q, GKEK.Phase.p]
      exact Prod.ext (by simp) (by simp)
  have hinv0 : GKEK.kolmogorovInv (0 : ℝ × GKEK.Phase d) =
      (0, GKEK.Phase.mk 0 0) := by
    apply Prod.ext
    · simp [GKEK.kolmogorovInv]
    · apply WithLp.ofLp_injective 2
      simp [GKEK.kolmogorovInv, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p]
  have hΦr : Φ (r, (s, z)) = GKEK.kolmogorovMul
      (GKEK.kolmogorovInv (GKEK.kineticDilation r hr s)) z := by
    simp [Φ, eeCoerciveSupportDilationFormula, GKEK.kineticDilation]
  have hΦ0 : Φ (0, (s, z)) = z := by simp [Φ, hzero, hinv0, hmul0]
  rw [hΦr, hΦ0] at hclose
  have hthick : GKEK.kolmogorovMul
      (GKEK.kolmogorovInv (GKEK.kineticDilation r hr s)) z ∈
        Metric.thickening η K := (Metric.mem_thickening_iff).2 ⟨z, hz, hclose⟩
  have hcthick := Metric.thickening_subset_cthickening_of_le le_rfl K hthick
  have hcthick' : GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z ∈
      Metric.cthickening η K := by simpa [has] using hcthick
  exact hηU hcthick'

private theorem eeCoerciveOpenCylinderIsOpen {d : ℕ} (R : ℝ) (hR : 0 < R) :
    IsOpen (GKEK.kineticOpenCylinder (d := d) R hR (0, GKEK.Phase.mk 0 0)) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.q‖) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => ‖(e z.2).1‖)
    exact continuous_norm.comp (continuous_fst.comp (e.continuous.comp continuous_snd))
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.p‖) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => ‖(e z.2).2‖)
    exact continuous_norm.comp (continuous_snd.comp (e.continuous.comp continuous_snd))
  have hOpen : IsOpen {z : ℝ × GKEK.Phase d |
      -R ^ 2 < z.1 ∧ z.1 < 0 ∧ ‖z.2.q‖ < R ^ 3 ∧ ‖z.2.p‖ < R} :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt hq continuous_const).inter (isOpen_lt hp continuous_const)))
  simpa [GKEK.kineticOpenCylinder, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hOpen

-- The following coefficient estimates are the local L² inputs used in the
-- source proof of `groupSmoothingLemma` (KrLemSmooth.lean).
private theorem eeCoerciveCoefficientOpNormBound {d : ℕ} {lam Λ : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ)
    (T : GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (hsym : ∀ x y, inner ℝ (T x) y = inner ℝ x (T y))
    (hquad : ∀ x, lam * ‖x‖ ^ 2 ≤ inner ℝ (T x) x ∧
      inner ℝ (T x) x ≤ Λ * ‖x‖ ^ 2) : ‖T‖ ≤ Λ := by
  have hSym : (T : GKEK.Pos d →ₗ[ℝ] GKEK.Pos d).IsSymmetric := hsym
  rw [T.norm_eq_iSup_rayleighQuotient hSym]
  refine ciSup_le fun x => ?_
  by_cases hx : x = 0
  · simpa [hx] using hΛ
  have hxnorm : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hq : T.rayleighQuotient x = inner ℝ (T x) x / ‖x‖ ^ 2 := by
    simp [ContinuousLinearMap.rayleighQuotient,
      ContinuousLinearMap.reApplyInnerSelf_apply]
  rw [hq]
  apply abs_le.mpr
  constructor
  · have hnonneg : 0 ≤ inner ℝ (T x) x / ‖x‖ ^ 2 :=
      div_nonneg (by nlinarith [(hquad x).1]) (le_of_lt hxnorm)
    nlinarith [hnonneg]
  · exact (div_le_iff₀ hxnorm).2 (hquad x).2

set_option linter.style.haveILetI false in
private theorem eeCoerciveFluxLocallyMemLp {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (lam Λ : ℝ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (g : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hg : GKEK.LocallyMemLpOn volume U g) :
    GKEK.LocallyMemLpOn volume U (fun z => A z (g z)) := by
  rcases hcoef with ⟨hlam, hlamΛ, hAmeas, _hBmeas, _hSmeas, hcoeffAE, _hSbound⟩
  have hΛ0 : 0 ≤ Λ := (le_of_lt hlam).trans hlamΛ
  have hbound : ∀ᵐ z ∂volume, ‖A z‖ ≤ Λ := by
    filter_upwards [hcoeffAE] with z hz
    exact eeCoerciveCoefficientOpNormBound hlam hΛ0 (A z) hz.1
      (fun x => hz.2.1 x)
  intro K hK hKU
  have hgK : MemLp g 2 (volume.restrict K) := hg K hK hKU
  have hboundK : ∀ᵐ z ∂(volume.restrict K), ‖A z‖ ≤ Λ :=
    (ae_restrict_iff' hK.measurableSet).2 (hbound.mono fun z hz _ => hz)
  have hAMem : MemLp A ⊤ (volume.restrict K) :=
    memLp_top_of_bound hAmeas.aestronglyMeasurable Λ hboundK
  have hmeas : AEStronglyMeasurable (fun z => A z (g z)) (volume.restrict K) := by
    exact (ContinuousLinearMap.apply ℝ (GKEK.Pos d)).flip.aestronglyMeasurable_comp₂
      hAMem.aestronglyMeasurable hgK.aestronglyMeasurable
  have hnorm : MemLp (fun z => ‖A z‖ * ‖g z‖) 2 (volume.restrict K) :=
    hAMem.norm.mul hgK.norm
  apply hnorm.of_le hmeas
  filter_upwards with z
  simpa only [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using
    ContinuousLinearMap.le_opNorm (A z) (g z)

set_option linter.style.haveILetI false in
private theorem eeCoerciveLowerLocallyMemLp {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (lam Λ : ℝ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (g : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hg : GKEK.LocallyMemLpOn volume U g) :
    GKEK.LocallyMemLpOn volume U (fun z => inner ℝ (B z) (g z) + S z) := by
  rcases hcoef with ⟨hlam, hlamΛ, _hAmeas, hBmeas, _hSmeas, hcoeffAE, hSbound⟩
  have hΛ0 : 0 ≤ Λ := (le_of_lt hlam).trans hlamΛ
  have hBbound : ∀ᵐ z ∂volume, ‖B z‖ ≤ Λ := by
    filter_upwards [hcoeffAE] with z hz
    exact hz.2.2
  have hSlp : GKEK.LocallyMemLpOn volume U S := by
    have hSvol : MemLp S ⊤ volume := by
      change MemLp S ⊤ (volume.restrict Set.univ) at hSbound
      simpa using hSbound
    intro K hK hKU
    have hSK : MemLp S ⊤ (volume.restrict K) :=
      hSvol.mono_measure Measure.restrict_le_self
    have hKfinite : volume K < (∞ : ℝ≥0∞) := hK.measure_lt_top
    letI instEECoerciveFiniteMeasureOnCompact : IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa using hKfinite⟩
    exact hSK.mono_exponent (by norm_num)
  intro K hK hKU
  have hgK : MemLp g 2 (volume.restrict K) := hg K hK hKU
  have hBboundK : ∀ᵐ z ∂(volume.restrict K), ‖B z‖ ≤ Λ :=
    (ae_restrict_iff' hK.measurableSet).2 (hBbound.mono fun z hz _ => hz)
  have hBMem : MemLp B ⊤ (volume.restrict K) :=
    memLp_top_of_bound hBmeas.aestronglyMeasurable Λ hBboundK
  have hBG : MemLp (fun z => inner ℝ (B z) (g z)) 2 (volume.restrict K) := by
    apply MemLp.of_bilin (inner ℝ) 1 hBMem hgK continuous_inner
    filter_upwards with z
    simpa using nnNorm_inner_le_nnNorm (B z) (g z)
  exact hBG.add (hSlp K hK hKU)

set_option linter.style.haveILetI false in
private theorem eeCoerciveLocallyIntegrableCoordinate {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U)
    (g : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hg : GKEK.LocallyMemLpOn volume U g) (i : Fin d) :
    LocallyIntegrableOn (fun z => g z i) U volume := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed]
  intro K hKU hK
  have hmem := hg K hK hKU
  have hfinite : volume K < (∞ : ℝ≥0∞) := hK.measure_lt_top
  letI instEECoerciveCoordinateFiniteMeasureOnCompact :
      IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hfinite⟩
  have hcoord : MemLp (fun z => g z i) 2 (volume.restrict K) := by
    change MemLp (fun z => EuclideanSpace.proj (𝕜 := ℝ) i (g z))
      2 (volume.restrict K)
    exact hmem.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  exact hcoord.integrable (by norm_num)

private theorem eeCoerciveWeakGradientUnique {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U)
    {f : ℝ × GKEK.Phase d → ℝ}
    {g₁ g₂ : ℝ × GKEK.Phase d → GKEK.Pos d}
    (h₁ : GKEK.HasWeakMomentumGradientSpacetimeOn U f g₁)
    (h₂ : GKEK.HasWeakMomentumGradientSpacetimeOn U f g₂) :
    g₁ =ᵐ[volume.restrict U] g₂ := by
  classical
  have hcoord (g : ℝ × GKEK.Phase d → GKEK.Pos d)
      (hg : GKEK.HasWeakMomentumGradientSpacetimeOn U f g) (i : Fin d) :
      LocallyIntegrableOn (fun z => g z i) U volume :=
    eeCoerciveLocallyIntegrableCoordinate hU g hg.2.2.2.1 i
  have hzero (i : Fin d) : ∀ᵐ z ∂volume, z ∈ U → g₁ z i - g₂ z i = 0 := by
    have hloc : LocallyIntegrableOn (fun z => g₁ z i - g₂ z i) U volume :=
      (hcoord g₁ h₁ i).sub (hcoord g₂ h₂ i)
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    intro φ hφsmooth hφcompact hφsupport
    have hφzero : ∀ z, z ∉ tsupport φ → φ z = 0 := by
      intro z hz
      exact image_eq_zero_of_notMem_tsupport hz
    have hprodInt (g : ℝ × GKEK.Phase d → GKEK.Pos d)
        (hg : LocallyIntegrableOn (fun z => g z i) U volume) :
        Integrable (fun z => g z i * φ z) volume := by
      have hlocprod : LocallyIntegrableOn (fun z => g z i * φ z) U volume :=
        hg.mul_continuousOn hφsmooth.continuous.continuousOn hU.isLocallyClosed
      have hprodK : IntegrableOn (fun z => g z i * φ z) (tsupport φ) volume :=
        hlocprod.integrableOn_compact_subset hφsupport hφcompact
      have hsupp : Function.support (fun z => g z i * φ z) ⊆ tsupport φ := by
        intro z hz
        apply subset_tsupport φ
        apply Function.mem_support.mpr
        intro hzero
        apply hz
        simp [hzero]
      exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hprodK
    have hprod₁ := hprodInt g₁ (hcoord g₁ h₁ i)
    have hprod₂ := hprodInt g₂ (hcoord g₂ h₂ i)
    have htest : GKEK.IsSmoothCompactTimePhaseTest φ := ⟨hφsmooth, hφcompact⟩
    have heq₁ := h₁.2.2.2.2 φ htest hφsupport i
    have heq₂ := h₂.2.2.2.2 φ htest hφsupport i
    have hsetEq : (∫ z in U, g₁ z i * φ z ∂volume) =
        ∫ z in U, g₂ z i * φ z ∂volume := by linarith
    have hwhole₁ : (∫ z in U, g₁ z i * φ z ∂volume) =
        ∫ z, g₁ z i * φ z ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
      intro z hz
      simp [hφzero z (fun hs => hz (hφsupport hs))]
    have hwhole₂ : (∫ z in U, g₂ z i * φ z ∂volume) =
        ∫ z, g₂ z i * φ z ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
      intro z hz
      simp [hφzero z (fun hs => hz (hφsupport hs))]
    have hwholeEq : (∫ z, g₁ z i * φ z ∂volume) =
        ∫ z, g₂ z i * φ z ∂volume := by
      calc
        _ = ∫ z in U, g₁ z i * φ z ∂volume := hwhole₁.symm
        _ = ∫ z in U, g₂ z i * φ z ∂volume := hsetEq
        _ = ∫ z, g₂ z i * φ z ∂volume := hwhole₂
    have hφInt₁ : Integrable (fun z => φ z * g₁ z i) volume := by
      simpa [mul_comm] using hprod₁
    have hφInt₂ : Integrable (fun z => φ z * g₂ z i) volume := by
      simpa [mul_comm] using hprod₂
    change ∫ z, φ z * (g₁ z i - g₂ z i) ∂volume = 0
    rw [show (fun z => φ z * (g₁ z i - g₂ z i)) =
      (fun z => φ z * g₁ z i - φ z * g₂ z i) by funext z; ring]
    rw [integral_sub hφInt₁ hφInt₂]
    simpa [mul_comm] using (sub_eq_zero.mpr hwholeEq)
  have hcoordAE : ∀ i : Fin d, ∀ᵐ z ∂volume, z ∈ U → g₁ z i = g₂ z i := by
    intro i
    filter_upwards [hzero i] with z hz hzU
    exact sub_eq_zero.mp (hz hzU)
  have hall : ∀ᵐ z ∂volume, ∀ i : Fin d, z ∈ U → g₁ z i = g₂ z i :=
    ae_all_iff.2 hcoordAE
  have hvector : ∀ᵐ z ∂volume, z ∈ U → g₁ z = g₂ z := by
    filter_upwards [hall] with z hz hzU
    ext i
    exact hz i hzU
  exact (ae_restrict_iff' hU.measurableSet).2 hvector

private theorem eeCoerciveInvMulMeasurePreserving {d : ℕ}
    (z : ℝ × GKEK.Phase d) :
    MeasurePreserving (fun a : ℝ × GKEK.Phase d =>
      GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) volume volume := by
  let T : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun a =>
    GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z
  have hT : Measurable T := by
    dsimp [T]
    fun_prop [GKEK.kolmogorovMul, GKEK.kolmogorovInv,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  refine ⟨hT, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hT hs]
  let k : (ℝ × GKEK.Phase d) → ℝ≥0∞ := s.indicator fun _ => (1 : ℝ≥0∞)
  have hk : Measurable k := measurable_const.indicator hs
  have hgroup := GKEK.Internal.Regularity.group
    (a := (0, GKEK.Phase.mk 0 0)) k (fun _ => (1 : ℝ≥0∞)) hk measurable_const
    (fun _ => (0 : ℝ)) (contDiff_const :
      ContDiff ℝ (2 : ℕ∞ω) (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)))
  rcases hgroup with ⟨_, ⟨_, hright⟩, _⟩
  have h := hright z
  calc
    volume (T ⁻¹' s) = ∫⁻ a, k (T a) ∂volume := by
      simpa [T, k] using
        (lintegral_indicator_const_comp hT hs (1 : ℝ≥0∞)).symm
    _ = ∫⁻ a, k a ∂volume := h
    _ = volume s := by
      convert (lintegral_indicator_one (μ := volume) hs) using 1

private theorem eeCoerciveMollifiedFluxCongr {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (hU : MeasurableSet U)
    (g₁ g₂ : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hgrad : g₁ =ᵐ[volume.restrict U] g₂)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (ρδ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) :
    (∫ a, ρδ a • (if GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z ∈ U then
      A (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)
        (g₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)) else 0) ∂volume) =
    (∫ a, ρδ a • (if GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z ∈ U then
      A (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)
        (g₂ (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)) else 0) ∂volume) := by
  classical
  let F₁ : ℝ × GKEK.Phase d → GKEK.Pos d := fun x =>
    if x ∈ U then A x (g₁ x) else 0
  let F₂ : ℝ × GKEK.Phase d → GKEK.Pos d := fun x =>
    if x ∈ U then A x (g₂ x) else 0
  have hgrad' : ∀ᵐ x ∂volume, x ∈ U → g₁ x = g₂ x :=
    (ae_restrict_iff' hU).1 hgrad
  have hF : F₁ =ᵐ[volume] F₂ := by
    filter_upwards [hgrad'] with x hx
    by_cases hxu : x ∈ U
    · simp [F₁, F₂, hxu, hx hxu]
    · simp [F₁, F₂, hxu]
  have hcomp : F₁ ∘ (fun a => GKEK.kolmogorovMul
        (GKEK.kolmogorovInv a) z) =ᵐ[volume]
      F₂ ∘ (fun a => GKEK.kolmogorovMul
        (GKEK.kolmogorovInv a) z) :=
    (eeCoerciveInvMulMeasurePreserving z).quasiMeasurePreserving.ae hF
  apply integral_congr_ae
  filter_upwards [hcomp] with a ha
  simp only [Function.comp_apply] at ha
  simp only [F₁, F₂, ha]

private theorem eeCoerciveMollifiedLowerCongr {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (hU : MeasurableSet U)
    (g₁ g₂ : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hgrad : g₁ =ᵐ[volume.restrict U] g₂)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S ρδ : ℝ × GKEK.Phase d → ℝ)
    (z : ℝ × GKEK.Phase d) :
    (∫ a, (if GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z ∈ U then
      inner ℝ (B (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z))
        (g₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)) +
        S (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) else 0) * ρδ a ∂volume) =
    (∫ a, (if GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z ∈ U then
      inner ℝ (B (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z))
        (g₂ (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)) +
        S (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) else 0) * ρδ a ∂volume) := by
  classical
  let H₁ : ℝ × GKEK.Phase d → ℝ := fun x =>
    if x ∈ U then inner ℝ (B x) (g₁ x) + S x else 0
  let H₂ : ℝ × GKEK.Phase d → ℝ := fun x =>
    if x ∈ U then inner ℝ (B x) (g₂ x) + S x else 0
  have hgrad' : ∀ᵐ x ∂volume, x ∈ U → g₁ x = g₂ x :=
    (ae_restrict_iff' hU).1 hgrad
  have hH : H₁ =ᵐ[volume] H₂ := by
    filter_upwards [hgrad'] with x hx
    by_cases hxu : x ∈ U
    · simp [H₁, H₂, hxu, hx hxu]
    · simp [H₁, H₂, hxu]
  have hcomp : H₁ ∘ (fun a => GKEK.kolmogorovMul
        (GKEK.kolmogorovInv a) z) =ᵐ[volume]
      H₂ ∘ (fun a => GKEK.kolmogorovMul
        (GKEK.kolmogorovInv a) z) :=
    (eeCoerciveInvMulMeasurePreserving z).quasiMeasurePreserving.ae hH
  apply integral_congr_ae
  filter_upwards [hcomp] with a ha
  simp only [Function.comp_apply] at ha
  change H₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) * ρδ a =
    H₂ (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) * ρδ a
  exact congrArg (fun x : ℝ => x * ρδ a) ha

private theorem eeCoerciveRawTendstoOfConditional
    (u : ℝ → ℝ≥0∞)
    (h : Tendsto (fun δ => if _hδ : 0 < δ then u δ else 0)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0)) :
    Tendsto u (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hpos : 0 < δ := by simpa using hδ
  simp [hpos]

set_option linter.style.haveILetI false in
private theorem eeCoerciveMemLpEventuallyOfL2Tendsto
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure α) (fil : Filter ℝ) (u : ℝ → α → E) (u₀ : α → E)
    (hu₀ : MemLp u₀ (2 : ℝ≥0∞) μ)
    (huConv : Tendsto (fun t => eLpNorm (u t - u₀) (2 : ℝ≥0∞) μ) fil (𝓝 0)) :
    ∀ᶠ t in fil, MemLp (u t) (2 : ℝ≥0∞) μ := by
  classical
  letI instEECoerciveMemLpExponentFact : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hsmall : ∀ᶠ t in fil, eLpNorm (u t - u₀) (2 : ℝ≥0∞) μ < 1 :=
    huConv.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hsmall] with t ht
  have hdiff : MemLp (u t - u₀) (2 : ℝ≥0∞) μ := by
    rw [memLp_iff]
    exact lt_trans ht (by simp : (1 : ℝ≥0∞) < (⊤ : ℝ≥0∞))
  have hsum := hdiff.add hu₀
  have heq : u t = (u t - u₀) + u₀ := by
    funext x
    exact (sub_add_cancel _ _).symm
  rw [heq]
  exact hsum

private theorem eeCoerciveCompactNormBound
    {α E : Type*} [TopologicalSpace α] [NormedAddCommGroup E]
    (K : Set α) (hK : IsCompact K)
    (u : α → E) (hu : ContinuousOn u K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ‖u x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hu
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro x hx
  exact (hM x hx).trans (le_max_left _ _)

private theorem eeCoerciveTendstoLe
    {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α]
    {F : Filter ℝ} [NeBot F] {u v : ℝ → α} {a b : α}
    (hu : Tendsto u F (𝓝 a)) (hv : Tendsto v F (𝓝 b))
    (hle : ∀ᶠ x in F, u x ≤ v x) : a ≤ b :=
  le_of_tendsto_of_tendsto hu hv hle

private theorem eeCoerciveGradientMul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f g : E → ℝ) (x : E)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y * g y) x =
      g x • gradient f x + f x • gradient g x := by
  unfold gradient
  change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (f * g) x) =
    g x • (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x) +
      f x • (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ g x)
  rw [fderiv_mul hf hg]
  simp only [map_add, map_smul]
  ac_rfl

private theorem eeCoerciveTransportMul {d : ℕ}
    (f g : ℝ × GKEK.Phase d → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (z : ℝ × GKEK.Phase d) :
    GKEK.kineticTransport (fun w => f w * g w) z =
      f z * GKEK.kineticTransport g z +
        g z * GKEK.kineticTransport f z := by
  have htimeMap : ContDiff ℝ ∞ (fun t : ℝ => (t, z.2)) :=
    contDiff_id.prodMk contDiff_const
  have hft : DifferentiableAt ℝ (fun t => f (t, z.2)) z.1 :=
    ((hf.comp htimeMap).differentiable (by norm_num)) z.1
  have hgt : DifferentiableAt ℝ (fun t => g (t, z.2)) z.1 :=
    ((hg.comp htimeMap).differentiable (by norm_num)) z.1
  have hqMap : ContDiff ℝ ∞
      (fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p)) := by
    exact contDiff_const.prodMk <| WithLp.contDiff_toLp.comp
      (contDiff_id.prodMk contDiff_const)
  have hfq : DifferentiableAt ℝ
      (fun q : GKEK.Pos d => f (z.1, GKEK.Phase.mk q z.2.p)) z.2.q :=
    ((hf.comp hqMap).differentiable (by norm_num)) z.2.q
  have hgq : DifferentiableAt ℝ
      (fun q : GKEK.Pos d => g (z.1, GKEK.Phase.mk q z.2.p)) z.2.q :=
    ((hg.comp hqMap).differentiable (by norm_num)) z.2.q
  have hgrad := eeCoerciveGradientMul
    (fun q : GKEK.Pos d => f (z.1, GKEK.Phase.mk q z.2.p))
    (fun q : GKEK.Pos d => g (z.1, GKEK.Phase.mk q z.2.p)) z.2.q hfq hgq
  unfold GKEK.kineticTransport GKEK.dT
  have htimeProduct :
      deriv (fun t => (fun w => f w * g w) (t, z.2)) z.1 =
        deriv ((fun t => f (t, z.2)) * (fun t => g (t, z.2))) z.1 := by
    rfl
  rw [htimeProduct, deriv_mul hft hgt]
  have hgradQ : GKEK.gradQ (fun w => f w * g w) z =
      g z • GKEK.gradQ f z + f z • GKEK.gradQ g z := by
    simpa only [GKEK.gradQ, GKEK.Phase.q, GKEK.Phase.p,
      GKEK.Phase.mk, WithLp.toLp_ofLp] using hgrad
  rw [hgradQ]
  simp only [inner_add_right, inner_smul_right]
  ring

private theorem eeCoerciveGradTaper {d : ℕ} (η : ℝ → ℝ)
    (χ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hχ : ContDiff ℝ ∞ χ) :
    GKEK.gradP (fun w => η w.1 * χ w) z = η z.1 • GKEK.gradP χ z := by
  have hpMap : ContDiff ℝ ∞
      (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) := by
    exact contDiff_const.prodMk <| WithLp.contDiff_toLp.comp
      (contDiff_const.prodMk contDiff_id)
  have hχslice : DifferentiableAt ℝ
      (fun p : GKEK.Pos d => χ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p :=
    ((hχ.comp hpMap).differentiable (by norm_num)) z.2.p
  have hconst : DifferentiableAt ℝ (fun _ : GKEK.Pos d => η z.1) z.2.p :=
    differentiableAt_const (η z.1)
  have hgrad := eeCoerciveGradientMul
    (fun _ : GKEK.Pos d => η z.1)
    (fun p : GKEK.Pos d => χ (z.1, GKEK.Phase.mk z.2.q p))
    z.2.p hconst hχslice
  simpa only [GKEK.gradP, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk, WithLp.toLp_ofLp, gradient_fun_const,
    smul_zero, zero_add] using hgrad

private theorem eeCoerciveTransportTaper {d : ℕ} (η : ℝ → ℝ)
    (χ : ℝ × GKEK.Phase d → ℝ)
    (hη : ContDiff ℝ ∞ η) (hχ : ContDiff ℝ ∞ χ)
    (z : ℝ × GKEK.Phase d) :
    GKEK.kineticTransport (fun w => (η w.1 * χ w) ^ 2) z =
      η z.1 ^ 2 * GKEK.kineticTransport (fun w => χ w ^ 2) z +
        2 * η z.1 * deriv η z.1 * χ z ^ 2 := by
  let e : ℝ × GKEK.Phase d → ℝ := fun w => η w.1
  have he : ContDiff ℝ ∞ e := hη.comp contDiff_fst
  have hTe : GKEK.kineticTransport e z = deriv η z.1 := by
    simp [GKEK.kineticTransport, GKEK.dT, GKEK.gradQ, e]
  have hTχSq : GKEK.kineticTransport (fun w => χ w ^ 2) z =
      2 * χ z * GKEK.kineticTransport χ z := by
    calc
      GKEK.kineticTransport (fun w => χ w ^ 2) z =
          χ z * GKEK.kineticTransport χ z + χ z * GKEK.kineticTransport χ z := by
            simpa only [pow_two] using eeCoerciveTransportMul χ χ hχ hχ z
      _ = 2 * χ z * GKEK.kineticTransport χ z := by ring
  have hTηχ := eeCoerciveTransportMul e χ he hχ z
  calc
    GKEK.kineticTransport (fun w => (η w.1 * χ w) ^ 2) z =
        (η z.1 * χ z) * GKEK.kineticTransport (fun w => η w.1 * χ w) z +
          (η z.1 * χ z) * GKEK.kineticTransport (fun w => η w.1 * χ w) z := by
            simpa only [pow_two] using
              eeCoerciveTransportMul (fun w => η w.1 * χ w)
                (fun w => η w.1 * χ w) (he.mul hχ) (he.mul hχ) z
    _ = η z.1 ^ 2 * (2 * χ z * GKEK.kineticTransport χ z) +
          2 * η z.1 * deriv η z.1 * χ z ^ 2 := by
            rw [hTηχ, hTe]
            ring
    _ = η z.1 ^ 2 * GKEK.kineticTransport (fun w => χ w ^ 2) z +
          2 * η z.1 * deriv η z.1 * χ z ^ 2 := by rw [← hTχSq]

private theorem eeCoerciveTaperTransportLe {a da c x y : ℝ}
    (ha : 0 ≤ a) (haone : a ≤ 1) (hda : da ≤ 0)
    (hy : y = a ^ 2 * x + 2 * a * da * c ^ 2) : y ≤ |x| := by
  have hsecond : 2 * a * da * c ^ 2 ≤ 0 := by
    calc
      2 * a * da * c ^ 2 = (2 * a * c ^ 2) * da := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hda
  have haSq0 : 0 ≤ a ^ 2 := sq_nonneg _
  have haSq1 : a ^ 2 ≤ 1 := by nlinarith
  rw [hy]
  calc
    a ^ 2 * x + 2 * a * da * c ^ 2 ≤ a ^ 2 * x := by linarith
    _ ≤ |x| := by
      calc
        a ^ 2 * x ≤ |a ^ 2 * x| := le_abs_self _
        _ = a ^ 2 * |x| := by rw [abs_mul, abs_of_nonneg haSq0]
        _ ≤ |x| := by nlinarith [abs_nonneg x]

-- The terminal-test export carries a deeply dependent mollifier conclusion.
-- Its dependent target includes four L² pairing limits and the final coercive/taper assembly.
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
set_option linter.unusedTactic false in
set_option maxHeartbeats 600000 in
-- The dependent terminal-test target assembles four limits and two measure-limit estimates.
set_option linter.style.haveILetI false in
set_option linter.style.longLine false in
/-- The coercive limit step in the proof of the kinetic energy estimate. -/
theorem energyCoerciveLimit {d : ℕ} (lam Λ : ℝ) : let hTest := GKEK.Internal.Regularity.energyTerminalTest (d := d) lam Λ; let Cχ : ℝ := Classical.choose hTest; let hTest₁ := Classical.choose_spec hTest; let Cτ : ℝ := Classical.choose hTest₁; let hTest₂ := Classical.choose_spec hTest₁; ∃ C : ℝ, 0 < C ∧ ∀ r R : ℝ, (hr : 0 < r) → (hR : r < R) → let hCut := hTest₂.2.2 r R hr hR; let χ : ℝ × GKEK.Phase d → ℝ := Classical.choose hCut; ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d) (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ), GKEK.Internal.Regularity.CoefficientClass lam Λ A B S → GKEK.IsKineticCylinderH R (lt_trans hr hR) (0, GKEK.Phase.mk 0 0) f → (hsub : GKEK.IsWeakSubsolution (GKEK.kineticOpenCylinder R (lt_trans hr hR) (0, GKEK.Phase.mk 0 0)) A B S f) → (∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder R (lt_trans hr hR) (0, GKEK.Phase.mk 0 0)), 0 ≤ f z) → let QR : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder R (lt_trans hr hR) (0, GKEK.Phase.mk 0 0); let G : ℝ × GKEK.Phase d → GKEK.Pos d := Classical.choose hsub; ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧ (∀ z ∈ GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0), χ z = 1) ∧ tsupport χ ⊆ {z : ℝ × GKEK.Phase d | -R ^ 2 < z.1 ∧ ‖z.2.q‖ < R ^ 3 ∧ ‖z.2.p‖ < R} ∧ (∀ z, ‖GKEK.gradP χ z‖ ≤ Cχ / (R - r)) ∧ (∀ z, |GKEK.kineticTransport χ z| ≤ Cτ * ((R - r)⁻¹ * r⁻¹ + R * (R - r)⁻¹ * r⁻¹ ^ 2)) ∧ (∀ σ : ℝ, 0 < σ → σ < R ^ 2 / 4 → ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ Antitone η ∧ (∀ t, 0 ≤ η t ∧ η t ≤ 1) ∧ (∀ t, t ≤ -2 * σ → η t = 1) ∧ (∀ t, -σ ≤ t → η t = 0) ∧ ∃ U' : Set (ℝ × GKEK.Phase d), IsOpen U' ∧ IsCompact (closure U') ∧ closure U' ⊆ GKEK.kineticOpenCylinder R (lt_trans hr hR) (0, GKEK.Phase.mk 0 0) ∧ let ψ : ℝ × GKEK.Phase d → ℝ := fun z => η z.1 * χ z; tsupport ψ ⊆ U' ∧ (lam / 2) * ∫ z in QR, ψ z ^ 2 * ‖G z‖ ^ 2 ∂volume ≤ C * ∫ z in QR, f z ^ 2 * (|GKEK.kineticTransport (fun w => χ w ^ 2) z| + ‖GKEK.gradP χ z‖ ^ 2 + χ z ^ 2) ∂volume + ∫ z in QR, χ z ^ 2 * f z * |S z| ∂volume) ∧ (lam / 2) * ∫ z in GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0), ‖G z‖ ^ 2 ∂volume ≤ C * ∫ z in QR, f z ^ 2 * (|GKEK.kineticTransport (fun w => χ w ^ 2) z| + ‖GKEK.gradP χ z‖ ^ 2 + χ z ^ 2) ∂volume + ∫ z in QR, χ z ^ 2 * f z * |S z| ∂volume := by
  classical
  intro hTest Cχ hTest₁ Cτ hTest₂
  let C : ℝ := 1 + 8 * (Λ ^ 2 + 1) / max lam 0
  have hCpositive : 0 < C := by
    dsimp [C]
    have hden : 0 ≤ max lam 0 := le_max_right _ _
    have hquot : 0 ≤ 8 * (Λ ^ 2 + 1) / max lam 0 :=
      div_nonneg (by positivity) hden
    linarith only [hquot]
  refine ⟨C, hCpositive, ?_⟩
  intro r R hr hR hCut χ A B S f hcoef hf hsub hnonneg
  dsimp only
  have hCutSpec := Classical.choose_spec hCut
  rcases hCutSpec with ⟨hχsmooth, hχcompact, hχrange, hχone, hχsupport,
    hχgrad, hχtransport, henergy⟩
  refine ⟨hχsmooth, hχcompact, hχrange, hχone, hχsupport,
    hχgrad, hχtransport, ?_⟩
  have hTaperEstimate : ∀ (σ : ℝ), 0 < σ → σ < R ^ 2 / 4 →
      ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ Antitone η ∧
        (∀ t, 0 ≤ η t ∧ η t ≤ 1) ∧
          (∀ t, t ≤ -2 * σ → η t = 1) ∧
            (∀ t, -σ ≤ t → η t = 0) ∧
              ∃ U' : Set (ℝ × GKEK.Phase d), IsOpen U' ∧
                IsCompact (closure U') ∧
                  closure U' ⊆ GKEK.kineticOpenCylinder R
                    (lt_trans hr hR) (0, GKEK.Phase.mk 0 0) ∧
                    let ψ : ℝ × GKEK.Phase d → ℝ := fun z => η z.1 * χ z
                    tsupport ψ ⊆ U' ∧
                      (lam / 2) * ∫ z in GKEK.kineticCylinder R
                          (lt_trans hr hR) (0, GKEK.Phase.mk 0 0),
                          ψ z ^ 2 * ‖Classical.choose hsub z‖ ^ 2 ∂volume ≤
                        C * ∫ z in GKEK.kineticCylinder R
                            (lt_trans hr hR) (0, GKEK.Phase.mk 0 0),
                            f z ^ 2 *
                              (|GKEK.kineticTransport (fun w => χ w ^ 2) z| +
                                ‖GKEK.gradP χ z‖ ^ 2 + χ z ^ 2) ∂volume +
                          ∫ z in GKEK.kineticCylinder R
                              (lt_trans hr hR) (0, GKEK.Phase.mk 0 0),
                              χ z ^ 2 * f z * |S z| ∂volume := by
    intro σ hσ hσR
    have henergy0 := henergy A B S f hcoef hf hsub hnonneg
    rcases hf with ⟨gH, hfQR, hgHQR, hH⟩
    rcases henergy0 with ⟨m, _, _, _, _, htaper⟩
    rcases htaper σ hσ hσR with
      ⟨η, hηsmooth, hηanti, hηrange, hηone, hηzero,
        U', hUopen, hUcompact, hUclosure, hrest⟩
    have hψsupport : tsupport (fun z => η z.1 * χ z) ⊆ U' := by
      simpa only using hrest.1
    rcases hrest with ⟨_, _, ρ, hρsmooth, hρcompact, hρnonneg, hρmass,
      δ₀, hδ₀, hdelta⟩
    let U : Set (ℝ × GKEK.Phase d) :=
      GKEK.kineticOpenCylinder R (lt_trans hr hR) (0, GKEK.Phase.mk 0 0)
    let g : ℝ × GKEK.Phase d → GKEK.Pos d := Classical.choose hsub
    have hweak : GKEK.WeakSubsolutionWithGradient U A B S f g :=
      Classical.choose_spec hsub
    have hU : IsOpen U := eeCoerciveOpenCylinderIsOpen R (lt_trans hr hR)
    have hfH : f ∈ GKEK.HSpace U := ⟨g, hweak.1⟩
    obtain ⟨g₀, m₀, hweak₀, hmregular₀, hmfinite₀, hequation₀, hsmall⟩ :=
      GKEK.Internal.Regularity.groupSmoothingLemma U hU lam Λ A B S f hcoef hfH hsub
        ρ hρsmooth hρcompact hρnonneg hρmass
    obtain ⟨δₛ, hδₛ, hsmallδ⟩ := hsmall U' hUopen hUcompact hUclosure
    let μ : Measure (ℝ × GKEK.Phase d) := volume.restrict U'
    let ρδ : (δ : ℝ) → (hδ : 0 < δ) → ℝ × GKEK.Phase d → ℝ :=
      fun δ hδ z => Real.rpow δ (-(4 * (d : ℝ) + 2)) *
        ρ (GKEK.kineticDilation δ⁻¹ (inv_pos.mpr hδ) z)
    let f₀ : ℝ × GKEK.Phase d → ℝ := fun z => if z ∈ U then f z else 0
    let fδ : (δ : ℝ) → (hδ : 0 < δ) → ℝ × GKEK.Phase d → ℝ :=
      fun δ hδ z => ∫ a, f₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) *
        ρδ δ hδ a ∂volume
    let F₀M : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
      if z ∈ U then A z (g₀ z) else 0
    let G₀M : ℝ × GKEK.Phase d → ℝ := fun z =>
      if z ∈ U then inner ℝ (B z) (g₀ z) + S z else 0
    let gradδ : (δ : ℝ) → (hδ : 0 < δ) → ℝ × GKEK.Phase d → GKEK.Pos d :=
      fun δ hδ z => ∫ a, ρδ δ hδ a •
        g₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) ∂volume
    let fluxδ : (δ : ℝ) → (hδ : 0 < δ) → ℝ × GKEK.Phase d → GKEK.Pos d :=
      fun δ hδ z => ∫ a, ρδ δ hδ a •
        A (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)
          (g₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)) ∂volume
    let lowerδ : (δ : ℝ) → (hδ : 0 < δ) → ℝ × GKEK.Phase d → ℝ :=
      fun δ hδ z => ∫ z',
        G₀M (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) *
          (Real.rpow δ (-(4 * (d : ℝ) + 2)) *
            ρ (GKEK.kineticDilation δ⁻¹ (by positivity) z')) ∂volume
    let fδTotal : ℝ → ℝ × GKEK.Phase d → ℝ := fun δ =>
      if hδ : 0 < δ then fδ δ hδ else f
    let gradδTotal : ℝ → ℝ × GKEK.Phase d → GKEK.Pos d := fun δ =>
      if hδ : 0 < δ then gradδ δ hδ else g₀
    let fluxδTotal : ℝ → ℝ × GKEK.Phase d → GKEK.Pos d := fun δ =>
      if hδ : 0 < δ then fluxδ δ hδ else F₀M
    let lowerδTotal : ℝ → ℝ × GKEK.Phase d → ℝ := fun δ =>
      if hδ : 0 < δ then lowerδ δ hδ else G₀M
    have hδₛpos : 0 < δₛ / 2 := half_pos hδₛ
    have hδₛlt : δₛ / 2 < δₛ := half_lt_self hδₛ
    have hsmallData := hsmallδ (δₛ / 2) hδₛpos hδₛlt
    rcases hsmallData with
      ⟨_, _, _, _, _, _, hgradIdentity, _, hlimf, hlimgrad, hlimF, hlimG, _⟩
    have hlimfCond : Tendsto
        (fun δ => if hδ : 0 < δ then eLpNorm (fδ δ hδ - f) 2 μ else 0)
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      change Tendsto (fun δ => if hδ : 0 < δ then eLpNorm
        (fδ δ hδ - f) 2 μ else 0) (nhdsWithin 0 (Ioi 0)) (𝓝 0) at hlimf
      exact hlimf
    have hlimgradCond : Tendsto
        (fun δ => if hδ : 0 < δ then eLpNorm (gradδ δ hδ - g₀) 2 μ else 0)
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      change Tendsto (fun δ => if hδ : 0 < δ then eLpNorm
        (gradδ δ hδ - g₀) 2 μ else 0) (nhdsWithin 0 (Ioi 0)) (𝓝 0) at hlimgrad
      exact hlimgrad
    have hlimFCond : Tendsto
        (fun δ => if hδ : 0 < δ then eLpNorm (fluxδ δ hδ - F₀M) 2 μ else 0)
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      change Tendsto (fun δ => if hδ : 0 < δ then eLpNorm
        (fluxδ δ hδ - F₀M) 2 μ else 0) (nhdsWithin 0 (Ioi 0)) (𝓝 0) at hlimF
      exact hlimF
    have hlimGCond : Tendsto
        (fun δ => if hδ : 0 < δ then eLpNorm
          (fun z => (∫ z', G₀M (GKEK.kolmogorovMul
            (GKEK.kolmogorovInv z') z) *
            (Real.rpow δ (-(4 * (d : ℝ) + 2)) *
              ρ (GKEK.kineticDilation δ⁻¹ (by positivity) z')) ∂volume) - G₀M z)
          2 μ else 0) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      simpa only [μ, G₀M] using hlimG
    have hlimfTotalCond : Tendsto
        (fun δ => if hδ : 0 < δ then eLpNorm (fδTotal δ - f) 2 μ else 0)
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      refine hlimfCond.congr' ?_
      filter_upwards [] with δ
      by_cases hδ : 0 < δ <;> simp [fδTotal, hδ]
    have hlimgradTotalCond : Tendsto
        (fun δ => if hδ : 0 < δ then eLpNorm (gradδTotal δ - g₀) 2 μ else 0)
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      refine hlimgradCond.congr' ?_
      filter_upwards [] with δ
      by_cases hδ : 0 < δ <;> simp [gradδTotal, hδ]
    have hlimFTotalCond : Tendsto
        (fun δ => if hδ : 0 < δ then eLpNorm (fluxδTotal δ - F₀M) 2 μ else 0)
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      refine hlimFCond.congr' ?_
      filter_upwards [] with δ
      by_cases hδ : 0 < δ <;> simp [fluxδTotal, hδ]
    have hlimGTotalCond : Tendsto
        (fun δ => if hδ : 0 < δ then eLpNorm (lowerδTotal δ - G₀M) 2 μ else 0)
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      refine hlimGCond.congr' ?_
      filter_upwards [] with δ
      by_cases hδ : 0 < δ
      · simp only [hδ, ↓reduceDIte, lowerδTotal, lowerδ]
        congr 1
      · simp [hδ]
    have hlimfRaw := eeCoerciveRawTendstoOfConditional
      (fun δ => eLpNorm (fδTotal δ - f) 2 μ) hlimfTotalCond
    have hlimgradRaw := eeCoerciveRawTendstoOfConditional
      (fun δ => eLpNorm (gradδTotal δ - g₀) 2 μ) hlimgradTotalCond
    have hlimFRaw := eeCoerciveRawTendstoOfConditional
      (fun δ => eLpNorm (fluxδTotal δ - F₀M) 2 μ) hlimFTotalCond
    have hlimGRaw := eeCoerciveRawTendstoOfConditional
      (fun δ => eLpNorm (lowerδTotal δ - G₀M) 2 μ) hlimGTotalCond
    have hfμ : MemLp f 2 μ := by
      have h := hweak₀.1.2.2.1 (closure U') hUcompact hUclosure
      exact h.mono_measure (Measure.restrict_mono_set volume subset_closure)
    have hg₀μ : MemLp g₀ 2 μ := by
      have h := hweak₀.1.2.2.2.1 (closure U') hUcompact hUclosure
      exact h.mono_measure (Measure.restrict_mono_set volume subset_closure)
    have hFluxLocal := eeCoerciveFluxLocallyMemLp U lam Λ A B S hcoef g₀
      hweak₀.1.2.2.2.1
    have hLowerLocal := eeCoerciveLowerLocallyMemLp U lam Λ A B S hcoef g₀
      hweak₀.1.2.2.2.1
    have hFluxμBase : MemLp (fun z => A z (g₀ z)) 2 μ := by
      have h := hFluxLocal (closure U') hUcompact hUclosure
      exact h.mono_measure (Measure.restrict_mono_set volume subset_closure)
    have hLowerμBase : MemLp (fun z => inner ℝ (B z) (g₀ z) + S z) 2 μ := by
      have h := hLowerLocal (closure U') hUcompact hUclosure
      exact h.mono_measure (Measure.restrict_mono_set volume subset_closure)
    have hF₀Mμ : MemLp F₀M 2 μ := by
      apply (memLp_congr_ae ?_).2 hFluxμBase
      filter_upwards [ae_restrict_mem hUopen.measurableSet] with z hz
      have hzU : z ∈ U := hUclosure (subset_closure hz)
      simp [F₀M, hzU]
    have hG₀Mμ : MemLp G₀M 2 μ := by
      apply (memLp_congr_ae ?_).2 hLowerμBase
      filter_upwards [ae_restrict_mem hUopen.measurableSet] with z hz
      have hzU : z ∈ U := hUclosure (subset_closure hz)
      simp [G₀M, hzU]
    have hfEvent := eeCoerciveMemLpEventuallyOfL2Tendsto μ
      (nhdsWithin 0 (Ioi 0)) fδTotal f hfμ hlimfRaw
    have hgradEvent := eeCoerciveMemLpEventuallyOfL2Tendsto μ
      (nhdsWithin 0 (Ioi 0)) gradδTotal g₀ hg₀μ hlimgradRaw
    have hfluxEvent := eeCoerciveMemLpEventuallyOfL2Tendsto μ
      (nhdsWithin 0 (Ioi 0)) fluxδTotal F₀M hF₀Mμ hlimFRaw
    have hlowerEvent := eeCoerciveMemLpEventuallyOfL2Tendsto μ
      (nhdsWithin 0 (Ioi 0)) lowerδTotal G₀M hG₀Mμ hlimGRaw
    have hg₀AE : g₀ =ᵐ[volume.restrict U] g :=
      eeCoerciveWeakGradientUnique hU hweak₀.1 hweak.1
    refine ⟨η, hηsmooth, hηanti, hηrange, hηone, hηzero,
      U', hUopen, hUcompact, hUclosure, hψsupport, ?_⟩
    have hδpos : 0 < δ₀ / 2 := half_pos hδ₀
    have hδlt : δ₀ / 2 < δ₀ := half_lt_self hδ₀
    let F₀ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
      if z ∈ U then A z (g z) else 0
    let G₀ : ℝ × GKEK.Phase d → ℝ := fun z =>
      if z ∈ U then inner ℝ (B z) (g z) + S z else 0
    let Fδ : (δ : ℝ) → (hδ : 0 < δ) → ℝ × GKEK.Phase d → GKEK.Pos d :=
      fun δ hδ z => ∫ a, ρδ δ hδ a •
        F₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) ∂volume
    let Gδ : (δ : ℝ) → (hδ : 0 < δ) → ℝ × GKEK.Phase d → ℝ :=
      fun δ hδ z => ∫ a,
        G₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) * ρδ δ hδ a ∂volume
    have hδdata := hdelta (δ₀ / 2) hδpos hδlt
    rcases hδdata with
      ⟨hfδsmooth, hFδsmooth, hGδsmooth, hmδsmooth, hmδnonneg,
        heqδ, htestδ⟩
    let ψ₀ : ℝ × GKEK.Phase d → ℝ := fun z => η z.1 * χ z
    have hψ₀smooth : ContDiff ℝ ∞ ψ₀ := by
      dsimp [ψ₀]
      exact hηsmooth.comp contDiff_fst |>.mul hχsmooth
    let ψ₂ : ℝ × GKEK.Phase d → ℝ := fun z => ψ₀ z ^ 2
    have hψ₂smooth : ContDiff ℝ ∞ ψ₂ := by
      dsimp [ψ₂]
      exact hψ₀smooth.pow 2
    have hψgradCont : Continuous (GKEK.gradP ψ₀) := by
      apply continuousOn_univ.mp
      exact eeCoerciveGradPContinuousOn Set.univ isOpen_univ ψ₀
        (hψ₀smooth.contDiffOn.mono (subset_univ _))
    have hTψ₂cont : Continuous (GKEK.kineticTransport ψ₂) := by
      apply continuousOn_univ.mp
      exact eeCoerciveTransportContinuousOn Set.univ isOpen_univ ψ₂
        (hψ₂smooth.contDiffOn.mono (subset_univ _))
    let L : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] ℝ :=
      fun z => innerSL ℝ (GKEK.gradP ψ₀ z)
    have hLcont : Continuous L :=
      (innerSL ℝ).continuous.comp hψgradCont
    obtain ⟨Mψ, hMψ, hMψbound⟩ := eeCoerciveCompactNormBound
      (closure U') hUcompact ψ₀ hψ₀smooth.continuous.continuousOn
    obtain ⟨Mψ₂, hMψ₂, hMψ₂bound⟩ := eeCoerciveCompactNormBound
      (closure U') hUcompact ψ₂ hψ₂smooth.continuous.continuousOn
    obtain ⟨MT, hMT, hMTbound⟩ := eeCoerciveCompactNormBound
      (closure U') hUcompact (GKEK.kineticTransport ψ₂) hTψ₂cont.continuousOn
    obtain ⟨ML, hML, hMLbound⟩ := eeCoerciveCompactNormBound
      (closure U') hUcompact L hLcont.continuousOn
    have hLbound (z : ℝ × GKEK.Phase d) (hz : z ∈ closure U') :
        ‖L z‖ ≤ ML := by
      exact hMLbound z hz
    have hTboundAE : ∀ᵐ z ∂μ, ‖GKEK.kineticTransport ψ₂ z‖ ≤ MT := by
      filter_upwards [ae_restrict_mem hUopen.measurableSet] with z hz
      exact hMTbound z (subset_closure hz)
    have hψboundAE : ∀ᵐ z ∂μ, ‖ψ₀ z‖ ≤ Mψ := by
      filter_upwards [ae_restrict_mem hUopen.measurableSet] with z hz
      exact hMψbound z (subset_closure hz)
    have hψ₂boundAE : ∀ᵐ z ∂μ, ‖ψ₂ z‖ ≤ Mψ₂ := by
      filter_upwards [ae_restrict_mem hUopen.measurableSet] with z hz
      exact hMψ₂bound z (subset_closure hz)
    have hLboundAE : ∀ᵐ z ∂μ, ‖L z‖ ≤ ML := by
      filter_upwards [ae_restrict_mem hUopen.measurableSet] with z hz
      exact hLbound z (subset_closure hz)
    have hTmem : MemLp (GKEK.kineticTransport ψ₂) ⊤ μ :=
      memLp_top_of_bound hTψ₂cont.aestronglyMeasurable MT hTboundAE
    have hψmem : MemLp ψ₀ ⊤ μ :=
      memLp_top_of_bound hψ₀smooth.continuous.aestronglyMeasurable Mψ hψboundAE
    have hψ₂mem : MemLp ψ₂ ⊤ μ :=
      memLp_top_of_bound hψ₂smooth.continuous.aestronglyMeasurable Mψ₂ hψ₂boundAE
    have hsmallSupport := eeCoerciveSmallMollifierSupport U (closure U') hU
      hUcompact hUclosure ρ hρcompact
    obtain ⟨δk, hδk, hδsupport⟩ := hsmallSupport
    let F : Filter ℝ := nhdsWithin 0 (Ioi (0 : ℝ))
    let Tψ₂ : ℝ × GKEK.Phase d → ℝ := GKEK.kineticTransport ψ₂
    let I₁ : ℝ → ℝ := fun δ => ∫ z,
      fδTotal δ z * (Tψ₂ z • fδTotal δ z) ∂μ
    let I₂ : ℝ → ℝ := fun δ => ∫ z,
      inner ℝ (ψ₂ z • fluxδTotal δ z) (gradδTotal δ z) ∂μ
    let I₃ : ℝ → ℝ := fun δ => ∫ z,
      (ψ₀ z • fδTotal δ z) * L z (fluxδTotal δ z) ∂μ
    let I₄ : ℝ → ℝ := fun δ => ∫ z,
      (ψ₂ z • fδTotal δ z) * lowerδTotal δ z ∂μ
    let I₁₀ : ℝ := ∫ z, f z * (Tψ₂ z • f z) ∂μ
    let I₂₀ : ℝ := ∫ z, inner ℝ (ψ₂ z • F₀M z) (g₀ z) ∂μ
    let I₃₀ : ℝ := ∫ z, (ψ₀ z • f z) * L z (F₀M z) ∂μ
    let I₄₀ : ℝ := ∫ z, (ψ₂ z • f z) * G₀M z ∂μ
    letI instEECoercivePairHolderFact : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    have hTmulEvent : ∀ᶠ δ in F, MemLp
        (fun z => Tψ₂ z • fδTotal δ z) (2 : ℝ≥0∞) μ := by
      filter_upwards [hfEvent] with δ hδ
      exact MemLp.smul hTmem hδ
    have hTmul0 : MemLp (fun z => Tψ₂ z • f z) (2 : ℝ≥0∞) μ :=
      MemLp.smul hTmem hfμ
    have hTmulConv := eeCoerciveLpSmulTendstoEventually μ F Tψ₂
      hTψ₂cont.aestronglyMeasurable MT hTboundAE fδTotal f hfEvent hfμ hlimfRaw
    have hI₁lim := eeCoerciveScalarPairingTendstoEventually μ F fδTotal
      (fun δ z => Tψ₂ z • fδTotal δ z) f (fun z => Tψ₂ z • f z)
      hfEvent hTmulEvent hfμ hTmul0 hlimfRaw hTmulConv
    have hψ₂fluxEvent : ∀ᶠ δ in F, MemLp
        (fun z => ψ₂ z • fluxδTotal δ z) (2 : ℝ≥0∞) μ := by
      filter_upwards [hfluxEvent] with δ hδ
      exact MemLp.smul hψ₂mem hδ
    have hψ₂flux0 : MemLp (fun z => ψ₂ z • F₀M z) (2 : ℝ≥0∞) μ :=
      MemLp.smul hψ₂mem hF₀Mμ
    have hψ₂fluxConv := eeCoerciveLpSmulTendstoEventually μ F ψ₂
      hψ₂smooth.continuous.aestronglyMeasurable Mψ₂ hψ₂boundAE
      fluxδTotal F₀M hfluxEvent hF₀Mμ hlimFRaw
    have hI₂lim := eeCoerciveVectorPairingTendstoEventually μ F
      (fun δ z => ψ₂ z • fluxδTotal δ z) gradδTotal
      (fun z => ψ₂ z • F₀M z) g₀ hψ₂fluxEvent hgradEvent
      hψ₂flux0 hg₀μ hψ₂fluxConv hlimgradRaw
    have hψfEvent : ∀ᶠ δ in F, MemLp
        (fun z => ψ₀ z • fδTotal δ z) (2 : ℝ≥0∞) μ := by
      filter_upwards [hfEvent] with δ hδ
      exact MemLp.smul hψmem hδ
    have hψf0 : MemLp (fun z => ψ₀ z • f z) (2 : ℝ≥0∞) μ :=
      MemLp.smul hψmem hfμ
    have hψfConv := eeCoerciveLpSmulTendstoEventually μ F ψ₀
      hψ₀smooth.continuous.aestronglyMeasurable Mψ hψboundAE
      fδTotal f hfEvent hfμ hlimfRaw
    have hLconvData := eeCoerciveLpCLMTendstoEventually μ F L
      hLcont.aestronglyMeasurable ML hLboundAE fluxδTotal F₀M
      hfluxEvent hF₀Mμ hlimFRaw
    rcases hLconvData with ⟨hLconv, hLF₀μ, hLfluxEvent⟩
    have hI₃lim := eeCoerciveScalarPairingTendstoEventually μ F
      (fun δ z => ψ₀ z • fδTotal δ z)
      (fun δ z => L z (fluxδTotal δ z))
      (fun z => ψ₀ z • f z) (fun z => L z (F₀M z))
      hψfEvent hLfluxEvent hψf0 hLF₀μ hψfConv hLconv
    have hψ₂fEvent : ∀ᶠ δ in F, MemLp
        (fun z => ψ₂ z • fδTotal δ z) (2 : ℝ≥0∞) μ := by
      filter_upwards [hfEvent] with δ hδ
      exact MemLp.smul hψ₂mem hδ
    have hψ₂f0 : MemLp (fun z => ψ₂ z • f z) (2 : ℝ≥0∞) μ :=
      MemLp.smul hψ₂mem hfμ
    have hψ₂fConv := eeCoerciveLpSmulTendstoEventually μ F ψ₂
      hψ₂smooth.continuous.aestronglyMeasurable Mψ₂ hψ₂boundAE
      fδTotal f hfEvent hfμ hlimfRaw
    have hI₄lim := eeCoerciveScalarPairingTendstoEventually μ F
      (fun δ z => ψ₂ z • fδTotal δ z) lowerδTotal
      (fun z => ψ₂ z • f z) G₀M hψ₂fEvent hlowerEvent
      hψ₂f0 hG₀Mμ hψ₂fConv hlimGRaw
    let δbar : ℝ := min δ₀ (min δₛ δk)
    have hδbar : 0 < δbar := lt_min hδ₀ (lt_min hδₛ hδk)
    have hδbarEvent : ∀ᶠ δ in F, δ < δbar :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hδbar)
    have htestEvent : ∀ᶠ δ in F,
        (-1 / 2 : ℝ) * I₁ δ ≤ -I₂ δ - 2 * I₃ δ + I₄ δ := by
      filter_upwards [hδbarEvent, self_mem_nhdsWithin] with δ hδsmall hδmem
      have hδpos : 0 < δ := by simpa using hδmem
      have hδlt₀ : δ < δ₀ := lt_of_lt_of_le hδsmall (min_le_left _ _)
      have hδltₛ : δ < δₛ := lt_of_lt_of_le hδsmall
        (le_trans (min_le_right _ _) (min_le_left _ _))
      have hδltk : δ < δk := lt_of_lt_of_le hδsmall
        (le_trans (min_le_right _ _) (min_le_right _ _))
      have hsmallDataδ := hsmallδ δ hδpos hδltₛ
      rcases hsmallDataδ with
        ⟨_, _, _, _, _, _, hgradIdentityδ, _, _, _, _, _, _⟩
      have hterminalDataδ := hdelta δ hδpos hδlt₀
      rcases hterminalDataδ with ⟨_, _, _, _, _, _, htestδ⟩
      have hgradEq (z : ℝ × GKEK.Phase d) (hz : z ∈ U') :
          GKEK.gradP (fδ δ hδpos) z = gradδ δ hδpos z := by
        simpa only [gradδ] using hgradIdentityδ z hz
      have hFdirect (z : ℝ × GKEK.Phase d) (hz : z ∈ U') :
          (∫ a, ρδ δ hδpos a •
            (if GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z ∈ U then
              A (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)
                (g₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)) else 0)
            ∂volume) = fluxδ δ hδpos z := by
        unfold fluxδ
        apply integral_congr_ae
        filter_upwards [] with a
        let κ : ℝ × GKEK.Phase d → ℝ := fun w =>
          Real.rpow δ (-(4 * (d : ℝ) + 2)) *
            ρ (GKEK.kineticDilation δ⁻¹ (inv_pos.mpr hδpos) w)
        by_cases ha : a ∈ tsupport κ
        · have hzU := hδsupport δ hδpos hδltk a (by simpa [κ, ρδ] using ha)
            z (subset_closure hz)
          simp [ρδ, hzU]
        · have hκ : ρδ δ hδpos a = 0 := by
            by_contra hn
            exact ha (subset_closure (Function.mem_support.mpr hn))
          simp [hκ]
      have hFδEq (z : ℝ × GKEK.Phase d) (hz : z ∈ U') :
          Fδ δ hδpos z = fluxδ δ hδpos z := by
        have hcongr := eeCoerciveMollifiedFluxCongr U hU.measurableSet
          g g₀ hg₀AE.symm A (ρδ δ hδpos) z
        calc
          Fδ δ hδpos z =
              ∫ a, ρδ δ hδpos a • F₀
                (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) ∂volume := rfl
          _ = ∫ a, ρδ δ hδpos a •
                (if GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z ∈ U then
                  A (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)
                    (g₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)) else 0)
                ∂volume := by
              simpa [F₀] using hcongr
          _ = fluxδ δ hδpos z := hFdirect z hz
      have hGδEq (z : ℝ × GKEK.Phase d) (hz : z ∈ U') :
          Gδ δ hδpos z = lowerδ δ hδpos z := by
        have hcongr := eeCoerciveMollifiedLowerCongr U hU.measurableSet
          g g₀ hg₀AE.symm B S (ρδ δ hδpos) z
        simpa [Gδ, G₀, lowerδ, G₀M, ρδ] using hcongr
      have hfTotalEq (z : ℝ × GKEK.Phase d) : fδTotal δ z = fδ δ hδpos z := by
        simp [fδTotal, hδpos]
      have hgradTotalEq (z : ℝ × GKEK.Phase d) :
          gradδTotal δ z = gradδ δ hδpos z := by simp [gradδTotal, hδpos]
      have hfluxTotalEq (z : ℝ × GKEK.Phase d) :
          fluxδTotal δ z = fluxδ δ hδpos z := by simp [fluxδTotal, hδpos]
      have hlowerTotalEq (z : ℝ × GKEK.Phase d) :
          lowerδTotal δ z = lowerδ δ hδpos z := by simp [lowerδTotal, hδpos]
      have hI₁term :
          (∫ z, (fδ δ hδpos z) ^ 2 * GKEK.kineticTransport ψ₂ z ∂μ) = I₁ δ := by
        dsimp [I₁]
        apply integral_congr_ae
        filter_upwards [] with z
        simp [Tψ₂, hfTotalEq]
        ring_nf
      have hI₂term :
          (∫ z, ψ₂ z * inner ℝ (Fδ δ hδpos z)
            (GKEK.gradP (fδ δ hδpos) z) ∂μ) = I₂ δ := by
        dsimp [I₂]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hUopen.measurableSet] with z hz
        rw [hFδEq z hz, hgradEq z hz]
        rw [hfluxTotalEq z, hgradTotalEq z]
        simp [inner_smul_left]
      have hI₃term :
          (∫ z, ψ₀ z * fδ δ hδpos z *
            inner ℝ (Fδ δ hδpos z) (GKEK.gradP ψ₀ z) ∂μ) = I₃ δ := by
        dsimp [I₃]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hUopen.measurableSet] with z hz
        rw [hFδEq z hz]
        rw [hfluxTotalEq z, hfTotalEq z]
        simp only [L, innerSL_apply_apply, real_inner_comm]
      have hI₄term :
          (∫ z, ψ₂ z * fδ δ hδpos z * Gδ δ hδpos z ∂μ) = I₄ δ := by
        dsimp [I₄]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hUopen.measurableSet] with z hz
        rw [hGδEq z hz]
        rw [hfTotalEq z, hlowerTotalEq z]
      have htestRaw :
          (-1 / 2 : ℝ) * (∫ z, (fδ δ hδpos z) ^ 2 *
            GKEK.kineticTransport ψ₂ z ∂μ) ≤
          -(∫ z, ψ₂ z * inner ℝ (Fδ δ hδpos z)
            (GKEK.gradP (fδ δ hδpos) z) ∂μ) -
          2 * (∫ z, ψ₀ z * fδ δ hδpos z *
            inner ℝ (Fδ δ hδpos z) (GKEK.gradP ψ₀ z) ∂μ) +
          ∫ z, ψ₂ z * fδ δ hδpos z * Gδ δ hδpos z ∂μ := by
        convert htestδ using 1
        all_goals first
        | rfl
        | (congr 1 <;> ring)
        | simp only [μ, U, g, χ, ψ₀, ψ₂, fδ, f₀, Fδ, F₀, Gδ, G₀, ρδ,
            smul_ite, zero_smul, ite_mul, zero_mul]
      rw [hI₁term, hI₂term, hI₃term, hI₄term] at htestRaw
      exact htestRaw
    have hI₁limit : Tendsto (fun δ => (-1 / 2 : ℝ) * I₁ δ) F
        (𝓝 ((-1 / 2 : ℝ) * I₁₀)) := by
      exact tendsto_const_nhds.mul hI₁lim
    have hI₂limit : Tendsto (fun δ => -I₂ δ) F (𝓝 (-I₂₀)) := hI₂lim.neg
    have hI₃constant : Tendsto (fun _ : ℝ => (-2 : ℝ)) F (𝓝 (-2)) :=
      tendsto_const_nhds
    have hI₃limit : Tendsto (fun δ => -2 * I₃ δ) F (𝓝 (-2 * I₃₀)) :=
      hI₃constant.mul hI₃lim
    have hI₄limit : Tendsto (fun δ => I₄ δ) F (𝓝 I₄₀) := hI₄lim
    have hrightLimit : Tendsto (fun δ => -I₂ δ - 2 * I₃ δ + I₄ δ) F
        (𝓝 (-I₂₀ - 2 * I₃₀ + I₄₀)) := by
      have hfun : (fun δ => -I₂ δ - 2 * I₃ δ + I₄ δ) =
          (fun δ => (-I₂ δ) + (-2 * I₃ δ) + I₄ δ) := by
        funext δ
        ring
      have hval : -I₂₀ - 2 * I₃₀ + I₄₀ =
          (-I₂₀) + (-2 * I₃₀) + I₄₀ := by ring
      rw [hfun, hval]
      exact (hI₂limit.add hI₃limit).add hI₄limit
    have htestLimit := eeCoerciveTendstoLe hI₁limit hrightLimit htestEvent
    have hI₂formula : I₂₀ = ∫ z, ψ₂ z *
        inner ℝ (A z (g₀ z)) (g₀ z) ∂μ := by
      dsimp [I₂₀]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hUopen.measurableSet] with z hz
      have hzU : z ∈ U := hUclosure (subset_closure hz)
      simp [F₀M, hzU, inner_smul_left]
    have hI₃formula : I₃₀ = ∫ z, ψ₀ z * f z *
        inner ℝ (A z (g₀ z)) (GKEK.gradP ψ₀ z) ∂μ := by
      dsimp [I₃₀]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hUopen.measurableSet] with z hz
      have hzU : z ∈ U := hUclosure (subset_closure hz)
      simp [F₀M, L, hzU, innerSL_apply_apply, real_inner_comm]
    have hI₄formula : I₄₀ = ∫ z, ψ₂ z * f z *
        (inner ℝ (B z) (g₀ z) + S z) ∂μ := by
      dsimp [I₄₀]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hUopen.measurableSet] with z hz
      have hzU : z ∈ U := hUclosure (subset_closure hz)
      simp [G₀M, hzU]
    rw [hI₂formula, hI₃formula, hI₄formula] at htestLimit
    have hgradTaper (z : ℝ × GKEK.Phase d) :=
      eeCoerciveGradTaper η χ z hχsmooth
    have hTψ₂ (z : ℝ × GKEK.Phase d) :=
      eeCoerciveTransportTaper η χ hηsmooth hχsmooth z
    have hTψ₂le (z : ℝ × GKEK.Phase d) :
        GKEK.kineticTransport ψ₂ z ≤
          |GKEK.kineticTransport (fun w => χ w ^ 2) z| :=
      eeCoerciveTaperTransportLe
        (a := η z.1) (da := deriv η z.1) (c := χ z)
        (x := GKEK.kineticTransport (fun w => χ w ^ 2) z)
        (y := GKEK.kineticTransport ψ₂ z)
        (hηrange z.1).1 (hηrange z.1).2
        (hηanti.deriv_nonpos (x := z.1)) (hTψ₂ z)
    let QR₀ : Set (ℝ × GKEK.Phase d) :=
      GKEK.kineticCylinder R (lt_trans hr hR) (0, GKEK.Phase.mk 0 0)
    have hUinU : U' ⊆ U := fun z hz => hUclosure (subset_closure hz)
    have hUinQR : U' ⊆ QR₀ := by
      intro z hz
      have hzU := hUinU hz
      dsimp [U, QR₀, GKEK.kineticOpenCylinder, GKEK.kineticCylinder,
        GKEK.Phase.mk] at hzU ⊢
      exact ⟨hzU.1, le_of_lt hzU.2.1, hzU.2.2.1, hzU.2.2.2⟩
    have hcyl := centered_kinetic_cylinder_measure (d := d) R (lt_trans hr hR)
    have hQRfinite : volume QR₀ < (∞ : ℝ≥0∞) := by
      simpa [QR₀] using hcyl.2
    letI instEECoerciveFiniteQR : IsFiniteMeasure (volume.restrict QR₀) :=
      ⟨by simpa using hQRfinite⟩
    letI instEECoerciveFiniteUPrime : IsFiniteMeasure μ := by
      refine ⟨?_⟩
      simpa [μ] using (measure_mono hUinQR).trans_lt hQRfinite
    have hμQRle : μ ≤ volume.restrict QR₀ := by
      dsimp [μ]
      exact Measure.restrict_mono_set volume hUinQR
    rcases hcoef with
      ⟨hlam, hlamΛ, _hAmeas, _hBmeas, _hSmeas, hcoeffAE, hSbound⟩
    have hΛ0 : 0 ≤ Λ := (le_of_lt hlam).trans hlamΛ
    have hCge1 : 1 ≤ C := by
      dsimp [C]
      rw [max_eq_left (le_of_lt hlam)]
      have hquot : 0 ≤ 8 * (Λ ^ 2 + 1) / lam := by positivity
      linarith only [hquot]
    have hCΛ : 4 * Λ ^ 2 / lam ≤ C := by
      dsimp [C]
      rw [max_eq_left (le_of_lt hlam)]
      have hnum : 4 * Λ ^ 2 ≤ 8 * (Λ ^ 2 + 1) := by
        calc
          4 * Λ ^ 2 ≤ 8 * Λ ^ 2 :=
            mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg Λ)
          _ ≤ 8 * (Λ ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left
              (le_add_of_nonneg_right (by norm_num)) (by norm_num)
      have hquot := div_le_div_of_nonneg_right hnum (le_of_lt hlam)
      have hnonneg : 0 ≤ 8 * (Λ ^ 2 + 1) / lam := by positivity
      linarith only [hquot, hnonneg]
    have hSvol : MemLp S ⊤ volume := by
      change MemLp S ⊤ (volume.restrict Set.univ) at hSbound
      simpa using hSbound
    have hSQRtop : MemLp S ⊤ (volume.restrict QR₀) :=
      hSvol.mono_measure Measure.restrict_le_self
    have hSQR : MemLp S 2 (volume.restrict QR₀) :=
      hSQRtop.mono_exponent (by norm_num)
    have hSμtop : MemLp S ⊤ μ := hSQRtop.mono_measure hμQRle
    have hSμ : MemLp S 2 μ := hSμtop.mono_exponent (by norm_num)
    have hcoefμ : ∀ᵐ z ∂μ,
        (∀ x y, inner ℝ (A z x) y = inner ℝ x (A z y)) ∧
          (∀ x, lam * ‖x‖ ^ 2 ≤ inner ℝ (A z x) x ∧
            inner ℝ (A z x) x ≤ Λ * ‖x‖ ^ 2) ∧ ‖B z‖ ≤ Λ := by
      apply (ae_restrict_iff' hUopen.measurableSet).2
      filter_upwards [hcoeffAE] with z hz
      exact fun _ => hz
    have hnonnegμ : ∀ᵐ z ∂μ, 0 ≤ f z :=
      hnonneg.filter_mono (ae_mono hμQRle)
    have hgμ : MemLp g 2 μ := by
      have h := hweak.1.2.2.2.1 (closure U') hUcompact hUclosure
      exact h.mono_measure (Measure.restrict_mono_set volume subset_closure)
    have hg₀AEμ : g₀ =ᵐ[μ] g :=
      hg₀AE.filter_mono
        (ae_mono (Measure.restrict_mono_set volume hUinU))
    have hI₁formula : I₁₀ =
        ∫ z, f z ^ 2 * GKEK.kineticTransport ψ₂ z ∂μ := by
      dsimp [I₁₀, Tψ₂]
      apply integral_congr_ae
      filter_upwards [] with z
      ring
    have hI₂replace :
        (∫ z, ψ₂ z * inner ℝ (A z (g₀ z)) (g₀ z) ∂μ) =
          ∫ z, ψ₂ z * inner ℝ (A z (g z)) (g z) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hg₀AEμ] with z hz
      simp [hz]
    have hI₃replace :
        (∫ z, ψ₀ z * f z * inner ℝ (A z (g₀ z))
          (GKEK.gradP ψ₀ z) ∂μ) =
          ∫ z, ψ₀ z * f z * inner ℝ (A z (g z))
            (GKEK.gradP ψ₀ z) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hg₀AEμ] with z hz
      simp [hz]
    have hI₄replace :
        (∫ z, ψ₂ z * f z * (inner ℝ (B z) (g₀ z) + S z) ∂μ) =
          ∫ z, ψ₂ z * f z * (inner ℝ (B z) (g z) + S z) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hg₀AEμ] with z hz
      simp [hz]
    have htestLimitG := htestLimit
    rw [hI₂replace, hI₃replace, hI₄replace] at htestLimitG
    rw [hI₁formula] at htestLimitG
    have hbalance :
        (-1 / 2 : ℝ) *
            (∫ z, f z ^ 2 * GKEK.kineticTransport
              (fun w => ψ₀ w ^ 2) z ∂μ) ≤
          -(∫ z, ψ₀ z ^ 2 * inner ℝ (A z (g z)) (g z) ∂μ) -
            2 * (∫ z, ψ₀ z * f z * inner ℝ (A z (g z))
              (GKEK.gradP ψ₀ z) ∂μ) +
              ∫ z, ψ₀ z ^ 2 * f z * (inner ℝ (B z) (g z) + S z) ∂μ := by
      simpa [ψ₂] using htestLimitG
    have hfluxμ : MemLp (fun z => A z (g z)) 2 μ := by
      have hF₀Meq : F₀M =ᵐ[μ] (fun z => A z (g z)) := by
        filter_upwards [ae_restrict_mem hUopen.measurableSet, hg₀AEμ] with z hz hgz
        have hzU : z ∈ U := hUclosure (subset_closure hz)
        simp [F₀M, hzU, hgz]
      exact (memLp_congr_ae hF₀Meq).1 hF₀Mμ
    have hlowerμ : MemLp (fun z => inner ℝ (B z) (g z) + S z) 2 μ := by
      have hG₀Meq : G₀M =ᵐ[μ] (fun z => inner ℝ (B z) (g z) + S z) := by
        filter_upwards [ae_restrict_mem hUopen.measurableSet, hg₀AEμ] with z hz hgz
        have hzU : z ∈ U := hUclosure (subset_closure hz)
        simp [G₀M, hzU, hgz]
      exact (memLp_congr_ae hG₀Meq).1 hG₀Mμ
    have hlocalEstimate := energy_coercive_on_test_domain
      (μ := μ) (lam := lam) (Λ := Λ) (C := C)
      hlam hΛ0 hCge1 hCΛ hcoefμ hfμ hgμ hSμ hfluxμ hlowerμ
      hχsmooth hχcompact hηsmooth (fun z => (hχrange z).1)
      hηrange hnonnegμ hgradTaper hTψ₂le hbalance
    have hRhsQR := energy_cutoff_rhs_integrable
      (μ := volume.restrict QR₀) hχsmooth hχcompact hfQR hSQR
    rcases hRhsQR with ⟨hQint, hVint⟩
    have hQnonneg : ∀ᵐ z ∂(volume.restrict QR₀),
        0 ≤ f z ^ 2 *
          (|GKEK.kineticTransport (fun w => χ w ^ 2) z| +
            ‖GKEK.gradP χ z‖ ^ 2 + χ z ^ 2) := by
      filter_upwards with z
      positivity
    have hVnonneg : ∀ᵐ z ∂(volume.restrict QR₀),
        0 ≤ χ z ^ 2 * f z * |S z| := by
      filter_upwards [hnonneg] with z hz
      positivity
    have hQmono :
        (∫ z, f z ^ 2 *
          (|GKEK.kineticTransport (fun w => χ w ^ 2) z| +
            ‖GKEK.gradP χ z‖ ^ 2 + χ z ^ 2) ∂μ) ≤
          ∫ z in QR₀, f z ^ 2 *
            (|GKEK.kineticTransport (fun w => χ w ^ 2) z| +
              ‖GKEK.gradP χ z‖ ^ 2 + χ z ^ 2) ∂volume := by
      change (∫ z in U', _ ∂volume) ≤ _
      exact setIntegral_mono_set hQint hQnonneg hUinQR.eventuallySubset
    have hVmono :
        (∫ z, χ z ^ 2 * f z * |S z| ∂μ) ≤
          ∫ z in QR₀, χ z ^ 2 * f z * |S z| ∂volume := by
      change (∫ z in U', _ ∂volume) ≤ _
      exact setIntegral_mono_set hVint hVnonneg hUinQR.eventuallySubset
    have hψzero : ∀ z, z ∉ U' → ψ₀ z = 0 := by
      intro z hz
      by_contra hne
      exact hz (hψsupport (subset_closure (Function.mem_support.mpr hne)))
    have hleftEq :
        (∫ z in QR₀, ψ₀ z ^ 2 * ‖g z‖ ^ 2 ∂volume) =
          ∫ z, ψ₀ z ^ 2 * ‖g z‖ ^ 2 ∂μ := by
      calc
        (∫ z in QR₀, ψ₀ z ^ 2 * ‖g z‖ ^ 2 ∂volume) =
            ∫ z in U, ψ₀ z ^ 2 * ‖g z‖ ^ 2 ∂volume := by
          rw [← hcyl.1]
        _ = ∫ z in U', ψ₀ z ^ 2 * ‖g z‖ ^ 2 ∂volume := by
          apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
            hU.measurableSet hUinU
          intro z hz
          simp [hψzero z hz.2]
        _ = ∫ z, ψ₀ z ^ 2 * ‖g z‖ ^ 2 ∂μ := by simp [μ]
    have hfinalLocal :
        (lam / 2) *
            (∫ z in QR₀, ψ₀ z ^ 2 * ‖g z‖ ^ 2 ∂volume) ≤
          C * (∫ z in QR₀, f z ^ 2 *
            (|GKEK.kineticTransport (fun w => χ w ^ 2) z| +
              ‖GKEK.gradP χ z‖ ^ 2 + χ z ^ 2) ∂volume) +
            ∫ z in QR₀, χ z ^ 2 * f z * |S z| ∂volume := by
      have hq : 0 ≤ C := le_of_lt hCpositive
      calc
        _ = (lam / 2) *
              (∫ z, ψ₀ z ^ 2 * ‖g z‖ ^ 2 ∂μ) := by rw [hleftEq]
        _ ≤ C * (∫ z, f z ^ 2 *
              (|GKEK.kineticTransport (fun w => χ w ^ 2) z| +
                ‖GKEK.gradP χ z‖ ^ 2 + χ z ^ 2) ∂μ) +
              ∫ z, χ z ^ 2 * f z * |S z| ∂μ := hlocalEstimate
        _ ≤ _ := by
          exact add_le_add (mul_le_mul_of_nonneg_left hQmono hq) hVmono
    simpa [QR₀, ψ₀] using hfinalLocal
  refine ⟨hTaperEstimate, ?_⟩
  let QR₀ : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder R (lt_trans hr hR) (0, GKEK.Phase.mk 0 0)
  let K : ℝ :=
    C * (∫ z in QR₀, f z ^ 2 *
      (|GKEK.kineticTransport (fun w => χ w ^ 2) z| +
        ‖GKEK.gradP χ z‖ ^ 2 + χ z ^ 2) ∂volume) +
      ∫ z in QR₀, χ z ^ 2 * f z * |S z| ∂volume
  let U : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder R (lt_trans hr hR) (0, GKEK.Phase.mk 0 0)
  let g : ℝ × GKEK.Phase d → GKEK.Pos d := Classical.choose hsub
  have hweak : GKEK.WeakSubsolutionWithGradient U A B S f g :=
    Classical.choose_spec hsub
  have hU : IsOpen U := eeCoerciveOpenCylinderIsOpen R (lt_trans hr hR)
  rcases hf with ⟨gH, _hfQR, hgHQR, hH⟩
  have hcyl := centered_kinetic_cylinder_measure (d := d) R (lt_trans hr hR)
  have hGHopen : MemLp gH 2 (volume.restrict U) := by
    change MemLp gH 2 (volume.restrict
      (GKEK.kineticOpenCylinder R (lt_trans hr hR) (0, GKEK.Phase.mk 0 0)))
    rw [hcyl.1]
    exact hgHQR
  have hgH_eq_g : gH =ᵐ[volume.restrict U] g :=
    eeCoerciveWeakGradientUnique hU hH hweak.1
  have hgopen : MemLp g 2 (volume.restrict U) :=
    (memLp_congr_ae hgH_eq_g).1 hGHopen
  have hgQR : MemLp g 2 (volume.restrict QR₀) := by
    change MemLp g 2 (volume.restrict
      (GKEK.kineticCylinder R (lt_trans hr hR) (0, GKEK.Phase.mk 0 0)))
    rw [← hcyl.1]
    exact hgopen
  have htaperBound : ∀ (σ : ℝ), 0 < σ → σ < R ^ 2 / 4 →
      ∃ η : ℝ → ℝ, Continuous η ∧ (∀ t, 0 ≤ η t ∧ η t ≤ 1) ∧
        (∀ t ≤ -2 * σ, η t = 1) ∧
          (lam / 2) * (∫ z in QR₀,
            (η z.1 * χ z) ^ 2 * ‖g z‖ ^ 2 ∂volume) ≤ K := by
    intro σ hσ hσR
    rcases hTaperEstimate σ hσ hσR with
      ⟨η, hηsmooth, _hηanti, hηrange, hηone, _hηzero,
        U', _hUopen, _hUcompact, _hUclosure, hrest⟩
    exact ⟨η, hηsmooth.continuous, hηrange, hηone, by
      simpa [K, QR₀] using hrest.2⟩
  exact energy_remove_terminal_taper (d := d) (r := r) (R := R)
    (lam := lam) (K := K) hr hR hcoef.1 hgQR hχsmooth.continuous
    hχrange hχone htaperBound

end GKEK.Internal.Regularity

end
