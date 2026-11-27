/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionStripConstruction
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticLocalHolder
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionStrongTimeContinuity
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionPositiveTimeHolder.GoodSliceSequence
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionPositiveTimeHolder.AeLimitIdentification
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.L2Space

/-! # Positive-time Hölder representative for kinetic evolution -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff InnerProductSpace

namespace GKEK.Internal.Cauchy

/-- The positive time Hölder step in the proof of Lemma (ca:lem:pde-kinetic-evolution). Compatible
local continuous representatives glue to a continuous representative on an open domain. This is the
topological gluing step used in patching the kinetic-cylinder estimates. -/
theorem pdeKineticEvolutionPositiveTimeHolderGlue
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [Measure.IsOpenPosMeasure μ]
    (D : Set X) (hD : IsOpen D) (u : X → ℝ)
    (hpatch : ∀ x ∈ D, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∃ w : X → ℝ, ContinuousOn w V ∧ w =ᵐ[μ.restrict V] u) :
    ∃ v : X → ℝ, ContinuousOn v D ∧
      ∀ x ∈ D, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
        v =ᵐ[μ.restrict (D ∩ V)] u := by
  classical
  let V : {x : X // x ∈ D} → Set X := fun x => Classical.choose (hpatch x.1 x.2)
  have hV (x : {x : X // x ∈ D}) :
      IsOpen (V x) ∧ x.1 ∈ V x ∧
        ∃ w : X → ℝ, ContinuousOn w (V x) ∧ w =ᵐ[μ.restrict (V x)] u :=
    Classical.choose_spec (hpatch x.1 x.2)
  let w (x : {x : X // x ∈ D}) : X → ℝ := Classical.choose (hV x).2.2
  have hw (x : {x : X // x ∈ D}) :
      ContinuousOn (w x) (V x) ∧ w x =ᵐ[μ.restrict (V x)] u :=
    Classical.choose_spec (hV x).2.2
  let v : X → ℝ := fun z => if hz : z ∈ D then w ⟨z, hz⟩ z else 0
  have hagree (x : {x : X // x ∈ D}) : EqOn v (w x) (D ∩ V x) := by
    intro y hy
    let y' : {x : X // x ∈ D} := ⟨y, hy.1⟩
    let O : Set X := V x ∩ V y'
    have hOopen : IsOpen O := (hV x).1.inter (hV y').1
    have hae₁ : w x =ᵐ[μ.restrict O] u :=
      ae_restrict_of_ae_restrict_of_subset (by
        intro z hz
        exact hz.1) (hw x).2
    have hae₂ : w y' =ᵐ[μ.restrict O] u :=
      ae_restrict_of_ae_restrict_of_subset (by
        intro z hz
        exact hz.2) (hw y').2
    have hrep : w x =ᵐ[μ.restrict O] w y' := hae₁.trans hae₂.symm
    have hrepOn : EqOn (w x) (w y') O :=
      Measure.eqOn_open_of_ae_eq hrep hOopen
        ((hw x).1.mono (by intro z hz; exact hz.1))
        ((hw y').1.mono (by intro z hz; exact hz.2))
    have hyO : y ∈ O := ⟨hy.2, (hV y').2.1⟩
    have hpoint := hrepOn hyO
    dsimp [v]
    rw [dite_eq_left hy.1]
    exact hpoint.symm
  have hlocal : ∀ x ∈ D, ∃ t : Set X, IsOpen t ∧ x ∈ t ∧ ContinuousOn v (D ∩ t) := by
    intro x hx
    let x' : {x : X // x ∈ D} := ⟨x, hx⟩
    refine ⟨V x', (hV x').1, (hV x').2.1, ?_⟩
    exact (hw x').1.congr_mono (hagree x') (by intro z hz; exact hz.2)
  refine ⟨v, continuousOn_of_locally_continuousOn hlocal, ?_⟩
  intro x hx
  let x' : {x : X // x ∈ D} := ⟨x, hx⟩
  refine ⟨V x', (hV x').1, (hV x').2.1, ?_⟩
  have hae : w x' =ᵐ[μ.restrict (D ∩ V x')] u :=
    ae_restrict_of_ae_restrict_of_subset (by
      intro z hz
      exact hz.2) (hw x').2
  have hMeas : MeasurableSet (D ∩ V x') :=
    hD.measurableSet.inter (hV x').1.measurableSet
  filter_upwards [hae, ae_restrict_mem hMeas] with z hz hzmem
  exact (hagree x' hzmem).trans hz

private theorem pdeKineticEvolutionPositiveTimeHolderGlueOnDenseInterior
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [Measure.IsOpenPosMeasure μ]
    (D : Set X) (hDmeas : MeasurableSet D)
    (hDense : D ⊆ closure (interior D)) (u : X → ℝ)
    (hpatch : ∀ x ∈ D, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∃ w : X → ℝ, ContinuousOn w (D ∩ V) ∧
        w =ᵐ[μ.restrict (D ∩ V)] u ∧
        ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
          ∀ y y', y ∈ D ∩ V → y' ∈ D ∩ V →
            |w y - w y'| ≤ C * dist y y' ^ α) :
    ∃ v : X → ℝ, ContinuousOn v D ∧
      (∀ x ∈ D, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
        v =ᵐ[μ.restrict (D ∩ V)] u) ∧
      (∀ x ∈ D, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
        ∃ w : X → ℝ, ContinuousOn w (D ∩ V) ∧ EqOn v w (D ∩ V) ∧
          w =ᵐ[μ.restrict (D ∩ V)] u ∧
          ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
            ∀ y y', y ∈ D ∩ V → y' ∈ D ∩ V →
              |w y - w y'| ≤ C * dist y y' ^ α) := by
  classical
  let V : {x : X // x ∈ D} → Set X := fun x => Classical.choose (hpatch x.1 x.2)
  have hV (x : {x : X // x ∈ D}) :
      IsOpen (V x) ∧ x.1 ∈ V x ∧
        ∃ w : X → ℝ, ContinuousOn w (D ∩ V x) ∧
          w =ᵐ[μ.restrict (D ∩ V x)] u ∧
          ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
            ∀ y y', y ∈ D ∩ V x → y' ∈ D ∩ V x →
              |w y - w y'| ≤ C * dist y y' ^ α :=
    Classical.choose_spec (hpatch x.1 x.2)
  let w (x : {x : X // x ∈ D}) : X → ℝ := Classical.choose (hV x).2.2
  have hw (x : {x : X // x ∈ D}) :
      ContinuousOn (w x) (D ∩ V x) ∧ w x =ᵐ[μ.restrict (D ∩ V x)] u ∧
        ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
          ∀ y y', y ∈ D ∩ V x → y' ∈ D ∩ V x →
            |w x y - w x y'| ≤ C * dist y y' ^ α :=
    Classical.choose_spec (hV x).2.2
  let v : X → ℝ := fun z => if hz : z ∈ D then w ⟨z, hz⟩ z else 0
  have hpatchInteriorDense (x y : {x : X // x ∈ D}) :
      D ∩ V x ∩ V y ⊆ closure (interior (D ∩ V x ∩ V y)) := by
    let W : Set X := V x ∩ V y
    have hW : IsOpen W := (hV x).1.inter (hV y).1
    have hsub : W ∩ interior D ⊆ interior (D ∩ V x ∩ V y) := by
      apply interior_maximal (s := D ∩ V x ∩ V y)
      · intro z hz
        exact ⟨⟨interior_subset hz.2, hz.1.1⟩, hz.1.2⟩
      · exact hW.inter isOpen_interior
    have hsub' : interior D ∩ W ⊆ interior (D ∩ V x ∩ V y) := by
      intro z hz
      exact hsub ⟨hz.2, hz.1⟩
    intro z hz
    have hzW : z ∈ W := by simpa [W] using ⟨hz.1.2, hz.2⟩
    have hzDclosure : z ∈ closure (interior D) := hDense hz.1.1
    exact closure_mono hsub' (hW.closure_inter ⟨hzDclosure, hzW⟩)
  have hagree (x : {x : X // x ∈ D}) : EqOn v (w x) (D ∩ V x) := by
    intro y hy
    let y' : {x : X // x ∈ D} := ⟨y, hy.1⟩
    let O : Set X := D ∩ V x ∩ V y'
    have hae₁ : w x =ᵐ[μ.restrict O] u :=
      ae_restrict_of_ae_restrict_of_subset (by
        intro z hz
        exact hz.1) (hw x).2.1
    have hae₂ : w y' =ᵐ[μ.restrict O] u :=
      ae_restrict_of_ae_restrict_of_subset (by
        intro z hz
        exact ⟨hz.1.1, hz.2⟩) (hw y').2.1
    have hrep : w x =ᵐ[μ.restrict O] w y' := hae₁.trans hae₂.symm
    have hrepOn : EqOn (w x) (w y') O :=
      Measure.eqOn_of_ae_eq hrep
        ((hw x).1.mono (by intro z hz; exact hz.1))
        ((hw y').1.mono (by intro z hz; exact ⟨hz.1.1, hz.2⟩))
        (hpatchInteriorDense x y')
    have hyO : y ∈ O := ⟨hy, (hV y').2.1⟩
    have hpoint := hrepOn hyO
    dsimp [v]
    rw [dite_eq_left hy.1]
    exact hpoint.symm
  have hlocal : ∀ x ∈ D, ∃ t : Set X, IsOpen t ∧ x ∈ t ∧
      ContinuousOn v (D ∩ t) := by
    intro x hx
    let x' : {x : X // x ∈ D} := ⟨x, hx⟩
    refine ⟨V x', (hV x').1, (hV x').2.1, ?_⟩
    exact (hw x').1.congr (hagree x')
  refine ⟨v, continuousOn_of_locally_continuousOn hlocal, ?_, ?_⟩
  · intro x hx
    let x' : {x : X // x ∈ D} := ⟨x, hx⟩
    refine ⟨V x', (hV x').1, (hV x').2.1, ?_⟩
    filter_upwards [(hw x').2.1, ae_restrict_mem (hDmeas.inter (hV x').1.measurableSet)]
      with z hz hzmem
    exact (hagree x' hzmem).trans hz
  · intro x hx
    let x' : {x : X // x ∈ D} := ⟨x, hx⟩
    refine ⟨V x', (hV x').1, (hV x').2.1, w x', (hw x').1, hagree x',
      (hw x').2.1, (hw x').2.2⟩

private theorem pdeKineticEvolutionPositiveTimeHolderHolderOnCompact
    {X : Type*} [MetricSpace X] {D S : Set X} (v : X → ℝ)
    (hS : IsCompact S) (hSD : S ⊆ D) (hv : ContinuousOn v D)
    (α C : ℝ) (hα : 0 < α) (hC : 0 < C)
    (V : S → Set X) (hVopen : ∀ x, IsOpen (V x))
    (hVself : ∀ x : S, (x : X) ∈ V x)
    (hVholder : ∀ x : S, ∀ y y' : X, y ∈ S → y' ∈ S →
      y ∈ V x → y' ∈ V x → |v y - v y'| ≤ C * dist y y' ^ α) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ y y', y ∈ S → y' ∈ S →
      |v y - v y'| ≤ C' * dist y y' ^ α := by
  obtain ⟨δ, hδ, hδcover⟩ := lebesgue_number_lemma_of_metric hS hVopen (by
    intro y hy
    refine mem_iUnion.2 ⟨⟨y, hy⟩, ?_⟩
    exact hVself ⟨y, hy⟩)
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (hv.mono hSD)
  let B' : ℝ := max B 0
  have hB' : 0 ≤ B' := le_max_right _ _
  let F : ℝ := 2 * B' / δ ^ α
  have hδpow : 0 < δ ^ α := Real.rpow_pos_of_pos hδ α
  refine ⟨max C F, lt_of_lt_of_le hC (le_max_left _ _), ?_⟩
  intro y y' hy hy'
  by_cases hclose : dist y y' < δ
  · obtain ⟨x, hxball⟩ := hδcover y hy
    have hyV : y ∈ V x := hxball (by simpa [Metric.mem_ball] using hδ)
    have hy'V : y' ∈ V x := hxball (by simpa [Metric.mem_ball, dist_comm] using hclose)
    have hlocal := hVholder x y y' hy hy' hyV hy'V
    exact hlocal.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (dist_nonneg) _))
  · have hdist : δ ≤ dist y y' := le_of_not_gt hclose
    have hpow : δ ^ α ≤ dist y y' ^ α := Real.rpow_le_rpow hδ.le hdist hα.le
    have hboundY : ‖v y‖ ≤ B' := (hB y hy).trans (le_max_left _ _)
    have hboundY' : ‖v y'‖ ≤ B' := (hB y' hy').trans (le_max_left _ _)
    have hdiff : |v y - v y'| ≤ 2 * B' := by
      calc
        |v y - v y'| ≤ |v y| + |v y'| := abs_sub _ _
        _ = ‖v y‖ + ‖v y'‖ := by rw [Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ B' + B' := add_le_add hboundY hboundY'
        _ = 2 * B' := by ring
    have hscaled : F * δ ^ α = 2 * B' := by
      dsimp [F]
      field_simp
    calc
      |v y - v y'| ≤ 2 * B' := hdiff
      _ = F * δ ^ α := hscaled.symm
      _ ≤ F * dist y y' ^ α := mul_le_mul_of_nonneg_left hpow (by
        dsimp [F]
        positivity)
      _ ≤ max C F * dist y y' ^ α :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (dist_nonneg) _)

private theorem pdeKineticEvolutionPositiveTimeHolder_gibbsDensityLowerOnCompact
    {d : ℕ} (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (K : Set (Phase d)) (hK : IsCompact K) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ K, m ≤ GKEK.gibbsDensity U ε x := by
  have hham : Continuous (GKEK.ham U) := by
    have hU : Continuous U := hLip.continuous
    have hq : Continuous (fun x : Phase d => x.q) := by
      change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
      exact continuous_fst.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d))
    have hp : Continuous (fun x : Phase d => x.p) := by
      change Continuous (fun x : Phase d => (WithLp.ofLp x).2)
      exact continuous_snd.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d))
    change Continuous (fun x : Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    exact (hU.comp hq).add ((continuous_norm.comp hp).pow 2 |>.div_const 2)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hham.continuousOn
  let M : ℝ := max B 0
  let m : ℝ := Real.exp (-M / ε)
  have hm : 0 < m := Real.exp_pos _
  refine ⟨m, hm, ?_⟩
  intro x hx
  have henergy : GKEK.ham U x ≤ M := by
    dsimp [M]
    exact (le_trans (le_abs_self _) (le_trans (hB x hx) (le_max_left _ _)))
  have hexp : -M / ε ≤ -GKEK.ham U x / ε := by
    apply (div_le_div_iff_of_pos_right hε).2
    linarith
  dsimp [m, GKEK.gibbsDensity]
  exact Real.exp_le_exp.mpr hexp

private theorem pdeKineticEvolutionPositiveTimeHolder_cylinderPhaseBound
    {d : ℕ} (r : ℝ) (hr : 0 < r) (z₀ : ℝ × Phase d)
    (z : ℝ × Phase d) (hz : z ∈ GKEK.kineticCylinder r hr z₀) :
    ‖z.2 - z₀.2‖ ≤ r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r := by
  have htlo : z₀.1 - r ^ 2 < z.1 := hz.1
  have hthi : z.1 ≤ z₀.1 := hz.2.1
  have htime : |z.1 - z₀.1| ≤ r ^ 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hq : ‖z.2.q - z₀.2.q‖ ≤ r ^ 3 + r ^ 2 * ‖z₀.2.p‖ := by
    calc
      ‖z.2.q - z₀.2.q‖ = ‖(z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p) +
          (z.1 - z₀.1) • z₀.2.p‖ := by congr 1; module
      _ ≤ ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ +
          ‖(z.1 - z₀.1) • z₀.2.p‖ := norm_add_le _ _
      _ ≤ r ^ 3 + r ^ 2 * ‖z₀.2.p‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add hz.2.2.1.le
          (mul_le_mul_of_nonneg_right htime (norm_nonneg z₀.2.p))
  have hp : ‖z.2.p - z₀.2.p‖ ≤ r := hz.2.2.2.le
  have hnormsq : ‖z.2 - z₀.2‖ ^ 2 =
      ‖z.2.q - z₀.2.q‖ ^ 2 + ‖z.2.p - z₀.2.p‖ ^ 2 := by
    simpa [GKEK.Phase.q, GKEK.Phase.p] using
      (WithLp.prod_norm_sq_eq_of_L2 (z.2 - z₀.2))
  have hqnonneg : 0 ≤ r ^ 3 + r ^ 2 * ‖z₀.2.p‖ := by positivity
  have hR : 0 ≤ r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r := by positivity
  have hRpos : 0 < r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r := by positivity
  have hqSq := mul_le_mul hq hq (norm_nonneg _) hqnonneg
  have hpSq := mul_le_mul hp hp (norm_nonneg _) hr.le
  have hsum : ‖z.2.q - z₀.2.q‖ ^ 2 + ‖z.2.p - z₀.2.p‖ ^ 2 ≤
      (r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r) ^ 2 := by
    nlinarith [mul_nonneg hqnonneg hr.le]
  have hn : 0 ≤ ‖z.2 - z₀.2‖ := norm_nonneg _
  by_contra h
  have hlt : r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r < ‖z.2 - z₀.2‖ := lt_of_not_ge h
  have hsum' : (r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r) ^ 2 <
      ‖z.2 - z₀.2‖ ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hlt)
      (add_pos (by linarith : 0 < ‖z.2 - z₀.2‖) hRpos)]
  rw [hnormsq] at hsum'
  exact (not_lt_of_ge hsum) hsum'

private theorem pdeKineticEvolutionPositiveTimeHolder_cylinder_eq_open_ae
    {d : ℕ} (r : ℝ) (hr : 0 < r) (z₀ : ℝ × Phase d) :
    GKEK.kineticCylinder r hr z₀ =ᵐ[volume] GKEK.kineticOpenCylinder r hr z₀ := by
  have htopNull : volume ({z : ℝ × Phase d | z.1 = z₀.1}) = 0 := by
    rw [Measure.volume_eq_prod]
    rw [show ({z : ℝ × Phase d | z.1 = z₀.1} : Set (ℝ × Phase d)) =
      ({z₀.1} : Set ℝ) ×ˢ (Set.univ : Set (Phase d)) by
        ext z
        simp]
    rw [Measure.prod_prod]
    simp
  have htime : ∀ᵐ z : ℝ × Phase d ∂volume, z.1 ≠ z₀.1 := by
    apply ae_iff.mpr
    simpa [not_not] using htopNull
  filter_upwards [htime] with z hz
  change (z₀.1 - r ^ 2 < z.1 ∧ z.1 ≤ z₀.1 ∧
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3 ∧
      ‖z.2.p - z₀.2.p‖ < r) ↔
    (z₀.1 - r ^ 2 < z.1 ∧ z.1 < z₀.1 ∧
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3 ∧
      ‖z.2.p - z₀.2.p‖ < r)
  constructor
  · rintro ⟨hlo, hle, hq, hp⟩
    exact ⟨hlo, lt_of_le_of_ne hle hz, hq, hp⟩
  · rintro ⟨hlo, hlt, hq, hp⟩
    exact ⟨hlo, hlt.le, hq, hp⟩

set_option linter.style.haveILetI false in
private theorem pdeKineticEvolutionPositiveTimeHolder_weightedL2ToLocalLebesgue
    {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (K : Set (Phase d)) (hK : IsCompact K)
    (f : ℝ × Phase d → E)
    (hf : MemLp f 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))) :
    MemLp f 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) := by
  have hKmeas : MeasurableSet K := hK.measurableSet
  obtain ⟨m, hm, hρ⟩ :=
    pdeKineticEvolutionPositiveTimeHolder_gibbsDensityLowerOnCompact U ε hε hLip K hK
  let c : ℝ≥0∞ := (ENNReal.ofReal m)⁻¹
  have hc : c ≠ (∞ : ℝ≥0∞) := by
    dsimp [c]
    exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hm).ne'
  let ρ : Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)
  have hpoint : (fun _ : Phase d => (1 : ℝ≥0∞)) ≤ᵐ[volume.restrict K]
      (fun x => c * ρ x) := by
    filter_upwards [ae_restrict_mem hKmeas] with x hx
    have hmr : ENNReal.ofReal m ≤ ENNReal.ofReal (GKEK.gibbsDensity U ε x) :=
      ENNReal.ofReal_le_ofReal (hρ x hx)
    dsimp [c, ρ]
    calc
      1 = ENNReal.ofReal m * (ENNReal.ofReal m)⁻¹ := by
        rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hm).ne'
          ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (GKEK.gibbsDensity U ε x) * (ENNReal.ofReal m)⁻¹ := by
        gcongr
      _ = (ENNReal.ofReal m)⁻¹ * ENNReal.ofReal (GKEK.gibbsDensity U ε x) := by
        rw [mul_comm]
  have hwith := withDensity_mono (μ := volume.restrict K) hpoint
  have hwith' : volume.restrict K ≤
      (volume.restrict K).withDensity (fun x => c * ρ x) := by
    simpa using hwith
  have hscale := withDensity_smul' (μ := volume.restrict K) c ρ hc
  rw [show (fun x => c * ρ x) = c • ρ by rfl, hscale] at hwith'
  have hrestrict : (volume.restrict K).withDensity ρ = (GKEK.gibbs U ε).restrict K := by
    dsimp [ρ, GKEK.gibbs, GKEK.gibbsDensity]
    rw [restrict_withDensity hKmeas]
  rw [hrestrict] at hwith'
  have hspace : volume.restrict K ≤ c • (GKEK.gibbs U ε).restrict K := by
    simpa [c] using hwith'
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  letI instPositiveTimeHolderGibbsSFiniteForLocalL2 : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  have hprod : μt.prod (volume.restrict K) ≤
      c • (μt.prod (GKEK.gibbs U ε)) := by
    calc
      μt.prod (volume.restrict K) ≤ μt.prod (c • (GKEK.gibbs U ε).restrict K) :=
        Measure.prod_mono le_rfl hspace
      _ = c • (μt.prod ((GKEK.gibbs U ε).restrict K)) := Measure.prod_smul_right c
      _ = c • ((μt.prod (GKEK.gibbs U ε)).restrict (Set.univ ×ˢ K)) := by
        rw [← Measure.prod_restrict (μ := μt) (ν := GKEK.gibbs U ε) Set.univ K]
        simp
      _ ≤ c • (μt.prod (GKEK.gibbs U ε)) := by
        gcongr
        exact Measure.restrict_le_self
  exact (hf.smul_measure hc).mono_measure (by simpa [μt] using hprod)

private theorem pdeKineticEvolutionPositiveTimeHolder_cylinderGradientMemLp
    {d : ℕ} (U : Pos d → ℝ) (ε T r : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hr : 0 < r) (z₀ : ℝ × Phase d)
    (hz₀ : r ^ 2 ≤ z₀.1) (hz₀T : z₀.1 ≤ T)
    (G : ℝ × Phase d → Pos d)
    (hG : MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))) :
    MemLp G 2 (volume.restrict (GKEK.kineticCylinder r hr z₀)) := by
  let R : ℝ := r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r
  let K : Set (Phase d) := Metric.closedBall z₀.2 R
  have hR : 0 < R := by dsimp [R]; positivity
  have hK : IsCompact K := isCompact_closedBall _ _
  have htime : volume.restrict (Icc (0 : ℝ) T) = volume.restrict (Ioo 0 T) := by
    exact Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := T)).symm
  have hIccK : MemLp G 2 ((volume.restrict (Icc 0 T)).prod (volume.restrict K)) := by
    rw [show (volume.restrict (Icc 0 T)).prod (volume.restrict K) =
        (volume.restrict (Ioo 0 T)).prod (volume.restrict K) by rw [htime]]
    exact pdeKineticEvolutionPositiveTimeHolder_weightedL2ToLocalLebesgue
      U ε T hε hLip K hK G hG
  have hsub : GKEK.kineticCylinder r hr z₀ ⊆ Icc 0 T ×ˢ K := by
    intro z hz
    refine ⟨?_, ?_⟩
    · refine ⟨?_, le_trans hz.2.1 hz₀T⟩
      have htimeLo : z₀.1 - r ^ 2 < z.1 := hz.1
      linarith
    · change z.2 ∈ Metric.closedBall z₀.2 R
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (pdeKineticEvolutionPositiveTimeHolder_cylinderPhaseBound r hr z₀ z hz)
  have hrestrict : (volume.restrict (Icc 0 T)).prod (volume.restrict K) =
      volume.restrict (Icc 0 T ×ˢ K) := by
    rw [Measure.prod_restrict, Measure.volume_eq_prod]
  rw [hrestrict] at hIccK
  exact hIccK.mono_measure (Measure.restrict_mono_set volume hsub)

set_option linter.style.haveILetI false in
private theorem pdeKineticEvolutionPositiveTimeHolder_sourceMemLpTopOnCylinder
    {d : ℕ} (T r : ℝ) (hr : 0 < r)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hubounded : EssentiallyBoundedOn volume (Icc 0 T ×ˢ Set.univ)
      (Function.uncurry u))
    (z₀ : ℝ × Phase d) (hz₀ : r ^ 2 ≤ z₀.1) (hz₀T : z₀.1 ≤ T) :
    MemLp (fun z : ℝ × Phase d => g z - κ z.2 * u z.1 z.2) ⊤
      (volume.restrict (GKEK.kineticCylinder r hr z₀)) := by
  let R : ℝ := r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r
  let K : Set (Phase d) := Metric.closedBall z₀.2 R
  let μC : Measure (ℝ × Phase d) :=
    (volume.restrict (Icc 0 T)).prod (volume.restrict K)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hsub : GKEK.kineticCylinder r hr z₀ ⊆ Icc 0 T ×ˢ K := by
    intro z hz
    refine ⟨?_, ?_⟩
    · refine ⟨?_, le_trans hz.2.1 hz₀T⟩
      have htimeLo : z₀.1 - r ^ 2 < z.1 := hz.1
      linarith
    · change z.2 ∈ Metric.closedBall z₀.2 R
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact pdeKineticEvolutionPositiveTimeHolder_cylinderPhaseBound r hr z₀ z hz
  have hIccK : μC = volume.restrict (Icc 0 T ×ˢ K) := by
    dsimp [μC]
    rw [Measure.prod_restrict, Measure.volume_eq_prod]
  letI instPositiveTimeHolderTimeFinite : IsFiniteMeasure (volume.restrict (Icc 0 T)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_Icc_lt_top
  have htime : volume.restrict (Icc (0 : ℝ) T) = volume.restrict (Ioo 0 T) := by
    exact Measure.restrict_congr_set
      (Ioo_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := T)).symm
  have hgIoo : MemLp g ⊤ ((volume.restrict (Ioo 0 T)).prod volume) := by
    simpa [EssentiallyBoundedOn, Measure.volume_eq_prod,
      Measure.restrict_prod_eq_prod_univ] using hdata.2.1
  have hgIcc : MemLp g ⊤ ((volume.restrict (Icc 0 T)).prod volume) := by
    rw [show (volume.restrict (Icc 0 T)).prod volume =
        (volume.restrict (Ioo 0 T)).prod volume by rw [htime]]
    exact hgIoo
  have hgC : MemLp g ⊤ μC := by
    have hprod : MemLp g ⊤
        ((volume.restrict (Icc 0 T)).prod (volume.restrict K)) :=
      hgIcc.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    simpa [μC] using hprod
  have huIcc : MemLp (Function.uncurry u) ⊤
      ((volume.restrict (Icc 0 T)).prod volume) := by
    simpa [EssentiallyBoundedOn, Measure.volume_eq_prod,
      Measure.restrict_prod_eq_prod_univ] using hubounded
  have huC : MemLp (Function.uncurry u) ⊤ μC := by
    have hprod : MemLp (Function.uncurry u) ⊤
        ((volume.restrict (Icc 0 T)).prod (volume.restrict K)) :=
      huIcc.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    simpa [μC] using hprod
  have hκvol : MemLp κ ⊤ volume := by
    simpa [EssentiallyBoundedOn] using hdata.2.2.1
  have hκIcc : MemLp (fun z : ℝ × Phase d => κ z.2) ⊤
      ((volume.restrict (Icc 0 T)).prod volume) := by
    simpa [Function.comp_def] using hκvol.comp_snd (volume.restrict (Icc 0 T))
  have hκC : MemLp (fun z : ℝ × Phase d => κ z.2) ⊤ μC := by
    have hprod : MemLp (fun z : ℝ × Phase d => κ z.2) ⊤
        ((volume.restrict (Icc 0 T)).prod (volume.restrict K)) :=
      hκIcc.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    simpa [μC] using hprod
  have hκuC : MemLp (fun z : ℝ × Phase d => κ z.2 * u z.1 z.2) ⊤ μC := by
    have hmul := MemLp.mul (p := (⊤ : ℝ≥0∞)) (q := (⊤ : ℝ≥0∞))
      (r := (⊤ : ℝ≥0∞)) hκC huC
    change MemLp ((fun z : ℝ × Phase d => κ z.2) * Function.uncurry u) ⊤ μC at hmul
    exact hmul
  have hsC : MemLp (fun z : ℝ × Phase d => g z - κ z.2 * u z.1 z.2) ⊤ μC := by
    exact hgC.sub hκuC
  rw [hIccK] at hsC
  exact hsC.mono_measure (Measure.restrict_mono_set volume hsub)

set_option linter.style.haveILetI false in
private theorem pdeKineticEvolutionPositiveTimeHolder_sourceMemLpTopOnStrip
    {d : ℕ} (T : ℝ)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hubounded : EssentiallyBoundedOn volume (Icc 0 T ×ˢ Set.univ)
      (Function.uncurry u)) :
    MemLp (fun z : ℝ × Phase d => g z - κ z.2 * u z.1 z.2) ⊤
      (volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (Phase d)))) := by
  let μO : Measure (ℝ × Phase d) := (volume.restrict (Ioo 0 T)).prod volume
  letI instPositiveTimeHolderTimeFinite : IsFiniteMeasure (volume.restrict (Icc 0 T)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_Icc_lt_top
  have htime : volume.restrict (Icc (0 : ℝ) T) = volume.restrict (Ioo 0 T) := by
    exact Measure.restrict_congr_set
      (Ioo_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := T)).symm
  have hgO : MemLp g ⊤ μO := by
    simpa [μO, EssentiallyBoundedOn, Measure.volume_eq_prod,
      Measure.restrict_prod_eq_prod_univ] using hdata.2.1
  have huIcc : MemLp (Function.uncurry u) ⊤
      ((volume.restrict (Icc 0 T)).prod volume) := by
    simpa [EssentiallyBoundedOn, Measure.volume_eq_prod,
      Measure.restrict_prod_eq_prod_univ] using hubounded
  have huO : MemLp (Function.uncurry u) ⊤ μO := by
    rw [show μO = (volume.restrict (Icc 0 T)).prod volume by
      dsimp [μO]
      rw [htime]]
    exact huIcc
  have hκvol : MemLp κ ⊤ volume := by
    simpa [EssentiallyBoundedOn] using hdata.2.2.1
  have hκO : MemLp (fun z : ℝ × Phase d => κ z.2) ⊤ μO := by
    simpa [μO, Function.comp_def] using hκvol.comp_snd (volume.restrict (Ioo 0 T))
  have hκuO : MemLp (fun z : ℝ × Phase d => κ z.2 * u z.1 z.2) ⊤ μO := by
    have hmul := MemLp.mul (p := (⊤ : ℝ≥0∞)) (q := (⊤ : ℝ≥0∞))
      (r := (⊤ : ℝ≥0∞)) hκO huO
    change MemLp ((fun z : ℝ × Phase d => κ z.2) * Function.uncurry u) ⊤ μO at hmul
    exact hmul
  have hsO : MemLp (fun z : ℝ × Phase d => g z - κ z.2 * u z.1 z.2) ⊤ μO :=
    hgO.sub hκuO
  have hμO : μO = volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) := by
    dsimp [μO]
    rw [Measure.restrict_prod_eq_prod_univ, Measure.volume_eq_prod]
  simpa only [hμO] using hsO

private theorem pdeKineticEvolutionPositiveTimeHolder_sourceMemLpTopOnClosedStrip
    {d : ℕ} (T : ℝ)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hubounded : EssentiallyBoundedOn volume (Icc 0 T ×ˢ Set.univ)
      (Function.uncurry u)) :
    MemLp (fun z : ℝ × Phase d => g z - κ z.2 * u z.1 z.2) ⊤
      (volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))) := by
  have hsource := pdeKineticEvolutionPositiveTimeHolder_sourceMemLpTopOnStrip
    T f g κ u hdata hubounded
  have htime : volume.restrict (Icc (0 : ℝ) T) = volume.restrict (Ioo 0 T) := by
    exact Measure.restrict_congr_set
      (Ioo_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := T)).symm
  have hprod :
      (volume.restrict (Icc 0 T)).prod (volume : Measure (Phase d)) =
        (volume.restrict (Ioo 0 T)).prod (volume : Measure (Phase d)) := by
    exact congrArg (fun μ : Measure ℝ => μ.prod (volume : Measure (Phase d))) htime
  have hsource' : MemLp (fun z : ℝ × Phase d => g z - κ z.2 * u z.1 z.2) ⊤
      ((volume.restrict (Icc 0 T)).prod (volume : Measure (Phase d))) := by
    have hsource'' : MemLp (fun z : ℝ × Phase d => g z - κ z.2 * u z.1 z.2) ⊤
        ((volume.restrict (Ioo 0 T)).prod (volume : Measure (Phase d))) := by
      simpa only [Measure.restrict_prod_eq_prod_univ, Measure.volume_eq_prod] using hsource
    rw [hprod]
    exact hsource''
  have hprodRestrict :
      (volume.restrict (Icc 0 T)).prod (volume : Measure (Phase d)) =
        volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) := by
    rw [Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
  simpa only [hprodRestrict] using hsource'

private theorem pdeKineticEvolutionPositiveTimeHolder_driftMemLpTopOnCylinder
    {d : ℕ} (U : Pos d → ℝ) (γ T r : ℝ) (hr : 0 < r)
    (hLip : LocallyLipschitz U) (z₀ : ℝ × Phase d)
    (hbottom : r ^ 2 < z₀.1) (hz₀T : z₀.1 ≤ T) :
    GKEK.EssentiallyBoundedVectorOn volume (GKEK.kineticCylinder r hr z₀)
      (fun z => -gradient U (-z.2.q) - γ • z.2.p) := by
  let R : ℝ := r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r
  let K : Set (Phase d) := Metric.closedBall z₀.2 R
  let δ : ℝ := (z₀.1 - r ^ 2) / 2
  let D : Set (ℝ × Phase d) := Ioo 0 (T + 2) ×ˢ (Set.univ : Set (Phase d))
  let Kst : Set (ℝ × Phase d) := Icc δ (T + 1) ×ˢ K
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hKcompact : IsCompact K := isCompact_closedBall _ _
  have hDopen : IsOpen D := isOpen_Ioo.prod isOpen_univ
  have hRimage : spacetimeConfigurationReflection '' D = D := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa [D, spacetimeConfigurationReflection] using hw
    · intro hz
      refine ⟨spacetimeConfigurationReflection z, ?_, ?_⟩
      · simpa [D, spacetimeConfigurationReflection] using hz
      · simp only [spacetimeConfigurationReflection, configurationReflection,
          Phase.mk, Phase.q, Phase.p, neg_neg]
  have hLipAll : LocallyLipschitzOn (Set.univ : Set (Pos d)) U := by
    simpa [LocallyLipschitzOn, LocallyLipschitz] using hLip
  have hLipD : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U :=
    hLipAll.mono (Set.subset_univ _)
  have hKstCompact : IsCompact Kst := by
    dsimp [Kst]
    exact isCompact_Icc.prod hKcompact
  have hKstD : Kst ⊆ D := by
    intro z hz
    refine ⟨?_, Set.mem_univ _⟩
    refine ⟨lt_of_lt_of_le hδ hz.1.1, ?_⟩
    linarith [hz.1.2]
  have hKstR : Kst ⊆ spacetimeConfigurationReflection '' D := by
    rw [hRimage]
    exact hKstD
  have hBcompact :=
    GKEK.Internal.Cauchy.kineticLocalEstimatesOperatorSubstitution_compactDriftBounds
      D hDopen U γ hLipD
  have hBst : GKEK.EssentiallyBoundedVectorOn volume Kst
      (fun z => -gradient U (-z.2.q) - γ • z.2.p) := hBcompact.1 Kst hKstCompact hKstR
  have hsub : GKEK.kineticCylinder r hr z₀ ⊆ Kst := by
    intro z hz
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · have hlo : z₀.1 - r ^ 2 < z.1 := hz.1
        dsimp [δ]
        linarith
      · exact le_trans hz.2.1 (by linarith)
    · change z.2 ∈ Metric.closedBall z₀.2 R
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact pdeKineticEvolutionPositiveTimeHolder_cylinderPhaseBound r hr z₀ z hz
  exact hBst.mono_measure (Measure.restrict_mono_set volume hsub)

set_option linter.style.haveILetI false in
private theorem pdeKineticEvolutionPositiveTimeHolder_locallyIntegrableOfTop
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ ν : Measure X}
    (hμν : μ ≤ ν) [IsLocallyFiniteMeasure ν]
    (D : Set X) (f : X → ℝ)
    (hf : MemLp f ⊤ (μ.restrict D)) : LocallyIntegrableOn f D μ := by
  letI instPositiveTimeHolderMuLocallyFinite : IsLocallyFiniteMeasure μ :=
    Measure.isLocallyFiniteMeasure_of_le hμν
  intro x hx
  obtain ⟨V, hxV, hVopen, hVfinite⟩ := μ.exists_isOpen_measure_lt_top x
  let A : Set X := D ∩ V
  have hmem : MemLp f ⊤ (μ.restrict A) :=
    hf.mono_measure (Measure.restrict_mono_set μ inter_subset_left)
  have hAfin : μ A < ⊤ := (measure_mono (inter_subset_right : A ⊆ V)).trans_lt hVfinite
  haveI instPositiveTimeHolderRestrictFinite : IsFiniteMeasure (μ.restrict A) := by
    refine ⟨?_⟩
    simpa [Measure.restrict_apply_univ] using hAfin
  have hL1 : MemLp f 1 (μ.restrict A) := hmem.mono_exponent (by norm_num)
  refine ⟨A, inter_mem_nhdsWithin D (hVopen.mem_nhds hxV), ?_⟩
  exact memLp_one_iff_integrable.mp hL1

set_option linter.style.haveILetI false in
private theorem pdeKineticEvolutionPositiveTimeHolder_locallyIntegrableOfLocallyMemLp
    {d : ℕ} (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (f : ℝ × Phase d → ℝ) (hf : LocallyMemLpOn volume D f) :
    LocallyIntegrableOn f D volume := by
  rw [MeasureTheory.locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  letI instPositiveTimeHolderCompactRestrictFinite : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKD).integrable (by norm_num)

private theorem pdeKineticEvolutionPositiveTimeHolder_gibbs_le_volume
    {d : ℕ} (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hU0 : ∀ q, 0 ≤ U q) : GKEK.gibbs U ε ≤ volume := by
  change volume.withDensity (fun x =>
    ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤ volume
  calc
    volume.withDensity (fun x =>
        ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤
        volume.withDensity (fun _ : Phase d => (1 : ℝ≥0∞)) := by
      apply withDensity_mono
      filter_upwards [] with x
      apply ENNReal.ofReal_le_one.mpr
      rw [Real.exp_le_one_iff]
      have hham : 0 ≤ GKEK.ham U x := by
        rw [GKEK.ham]
        exact add_nonneg (hU0 x.q) (by positivity)
      have hquot : 0 ≤ GKEK.ham U x / ε := div_nonneg hham hε.le
      have hneg : -GKEK.ham U x / ε = -(GKEK.ham U x / ε) := by ring
      rw [hneg]
      linarith
    _ = volume := by
      change volume.withDensity (1 : Phase d → ℝ≥0∞) = volume
      exact withDensity_one

set_option linter.style.haveILetI false in
private theorem pdeKineticEvolutionPositiveTimeHolder_ordinaryWeak
    {d : ℕ} (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hT : 0 < T) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hubounded : EssentiallyBoundedOn volume (Icc 0 T ×ˢ Set.univ)
      (Function.uncurry u))
    (hweak : GKEK.KineticCauchyWeakForm .forward U γ ε T f g κ u) :
    GKEK.OrdinaryKineticCauchyWeakForm .forward U γ ε T f g κ u ∧
      LocallyIntegrableOn f Set.univ (GKEK.gibbs U ε) ∧
      LocallyIntegrableOn g (Icc 0 T ×ˢ Set.univ)
        (volume.prod (GKEK.gibbs U ε)) ∧
      LocallyIntegrableOn (fun z : ℝ × Phase d => κ z.2 * u z.1 z.2)
        (Icc 0 T ×ˢ Set.univ) (volume.prod (GKEK.gibbs U ε)) ∧
      LocallyIntegrableOn (Function.uncurry u) (Icc 0 T ×ˢ Set.univ)
        (volume.prod (GKEK.gibbs U ε)) := by
  have hGibbsLe : GKEK.gibbs U ε ≤ volume :=
    pdeKineticEvolutionPositiveTimeHolder_gibbs_le_volume U ε hε hU0
  letI instPositiveTimeHolderGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  have hData : GKEK.IsBoundedKineticCauchyData T f g κ := hdata
  have hfdata : MemLp f ⊤ volume := by
    simpa [GKEK.EssentiallyBoundedOn] using hData.1
  have hfmem : MemLp f ⊤ (GKEK.gibbs U ε) := hfdata.mono_measure hGibbsLe
  have hf : LocallyIntegrableOn f Set.univ (GKEK.gibbs U ε) :=
    pdeKineticEvolutionPositiveTimeHolder_locallyIntegrableOfTop hGibbsLe
      Set.univ f (by simpa using hfmem)
  let μC : Measure (ℝ × Phase d) :=
    (volume.restrict (Icc 0 T)).prod (GKEK.gibbs U ε)
  let μO : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  let νO : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod volume
  let νC : Measure (ℝ × Phase d) :=
    volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))
  have hgdata : MemLp g ⊤ νO := by
    simpa [νO, GKEK.EssentiallyBoundedOn, Measure.volume_eq_prod,
      Measure.restrict_prod_eq_prod_univ] using hData.2.1
  have hgO : MemLp g ⊤ μO :=
    hgdata.mono_measure (Measure.prod_mono le_rfl hGibbsLe)
  have htimeAE : Icc (0 : ℝ) T =ᵐ[volume] Ioo 0 T :=
    (Ioo_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := T)).symm
  have htime : volume.restrict (Icc 0 T) = volume.restrict (Ioo 0 T) :=
    Measure.restrict_congr_set htimeAE
  have hμeq : μC = μO := by
    dsimp [μC, μO]
    exact congrArg (fun m : Measure ℝ => m.prod (GKEK.gibbs U ε)) htime
  have hgC : MemLp g ⊤ μC := by
    rw [hμeq]
    exact hgO
  have hg : LocallyIntegrableOn g (Icc 0 T ×ˢ Set.univ)
      (volume.prod (GKEK.gibbs U ε)) := by
    have hdom : (volume.prod (GKEK.gibbs U ε) : Measure (ℝ × Phase d)) ≤
        (volume : Measure (ℝ × Phase d)) := by
      change (volume : Measure ℝ).prod (GKEK.gibbs U ε) ≤
        (volume : Measure ℝ).prod (volume : Measure (Phase d))
      exact Measure.prod_mono le_rfl hGibbsLe
    have hgC' : MemLp g ⊤ ((volume.prod (GKEK.gibbs U ε)).restrict
        (Icc 0 T ×ˢ Set.univ)) := by
      have heq : μC = (volume.prod (GKEK.gibbs U ε)).restrict
          (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) := by
        dsimp [μC]
        rw [Measure.restrict_prod_eq_prod_univ]
      simpa only [heq] using hgC
    exact pdeKineticEvolutionPositiveTimeHolder_locallyIntegrableOfTop hdom
      (Icc 0 T ×ˢ Set.univ) g hgC'
  have huC : MemLp (Function.uncurry u) ⊤ μC := by
    have hdom : μC ≤ νC := by
      have hprod : μC ≤ (volume.restrict (Icc 0 T)).prod volume := by
        dsimp [μC]
        exact Measure.prod_mono le_rfl hGibbsLe
      have heq : νC = (volume.restrict (Icc 0 T)).prod volume := by
        dsimp [νC]
        rw [Measure.volume_eq_prod ℝ (Phase d), ← Measure.prod_restrict]
        simp
      exact hprod.trans (by rw [← heq])
    have hboundedC : MemLp (Function.uncurry u) ⊤ νC := by
      simpa [GKEK.EssentiallyBoundedOn, νC, Measure.volume_eq_prod] using hubounded
    exact hboundedC.mono_measure hdom
  have huInt : LocallyIntegrableOn (Function.uncurry u)
      (Icc 0 T ×ˢ Set.univ) (volume.prod (GKEK.gibbs U ε)) := by
    have hdom : (volume.prod (GKEK.gibbs U ε) : Measure (ℝ × Phase d)) ≤
        (volume : Measure (ℝ × Phase d)) := by
      change (volume : Measure ℝ).prod (GKEK.gibbs U ε) ≤
        (volume : Measure ℝ).prod (volume : Measure (Phase d))
      exact Measure.prod_mono le_rfl hGibbsLe
    have huC' : MemLp (Function.uncurry u) ⊤ ((volume.prod (GKEK.gibbs U ε)).restrict
        (Icc 0 T ×ˢ Set.univ)) := by
      have heq : μC = (volume.prod (GKEK.gibbs U ε)).restrict
          (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) := by
        dsimp [μC]
        rw [Measure.restrict_prod_eq_prod_univ]
      simpa only [heq] using huC
    exact pdeKineticEvolutionPositiveTimeHolder_locallyIntegrableOfTop hdom
      (Icc 0 T ×ˢ Set.univ) (Function.uncurry u) huC'
  have hκmem : MemLp κ ⊤ (GKEK.gibbs U ε) := by
    have hκdata := hData.2.2.1
    change MemLp κ ⊤ (volume.restrict Set.univ) at hκdata
    have hκdataVol : MemLp κ ⊤ volume := by simpa using hκdata
    exact hκdataVol.mono_measure hGibbsLe
  letI instPositiveTimeHolderTimeFinite : IsFiniteMeasure (volume.restrict (Icc 0 T)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_Icc_lt_top
  have hκC : MemLp (fun z : ℝ × Phase d => κ z.2) ⊤ μC := by
    simpa [μC] using hκmem.comp_snd (volume.restrict (Icc 0 T))
  have hκuC : MemLp (fun z : ℝ × Phase d => κ z.2 * u z.1 z.2) ⊤ μC := by
    have hmul := MemLp.mul (p := (⊤ : ℝ≥0∞)) (q := (⊤ : ℝ≥0∞))
      (r := (⊤ : ℝ≥0∞)) hκC huC
    change MemLp ((fun z : ℝ × Phase d => κ z.2) * Function.uncurry u) ⊤ μC
    exact hmul
  have hκu : LocallyIntegrableOn (fun z : ℝ × Phase d => κ z.2 * u z.1 z.2)
      (Icc 0 T ×ˢ Set.univ) (volume.prod (GKEK.gibbs U ε)) := by
    have hdom : (volume.prod (GKEK.gibbs U ε) : Measure (ℝ × Phase d)) ≤
        (volume : Measure (ℝ × Phase d)) := by
      change (volume : Measure ℝ).prod (GKEK.gibbs U ε) ≤
        (volume : Measure ℝ).prod (volume : Measure (Phase d))
      exact Measure.prod_mono le_rfl hGibbsLe
    have hκuC' : MemLp (fun z : ℝ × Phase d => κ z.2 * u z.1 z.2) ⊤
        ((volume.prod (GKEK.gibbs U ε)).restrict (Icc 0 T ×ˢ Set.univ)) := by
      have heq : μC = (volume.prod (GKEK.gibbs U ε)).restrict
          (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) := by
        dsimp [μC]
        rw [Measure.restrict_prod_eq_prod_univ]
      simpa only [heq] using hκuC
    exact pdeKineticEvolutionPositiveTimeHolder_locallyIntegrableOfTop hdom
      (Icc 0 T ×ˢ Set.univ) (fun z => κ z.2 * u z.1 z.2) hκuC'
  have hEquiv := GKEK.Internal.Cauchy.weightedTestsEquivalence U γ ε hγ hε
  have hOrdinary := hEquiv.2.2.1 T hT hLip .forward f g κ u hf hg hκu huInt |>.mp hweak
  exact ⟨hOrdinary, hf, hg, hκu, huInt⟩

private theorem pdeKineticEvolutionPositiveTimeHolder_ordinaryInteriorPairing
    {d : ℕ} (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hT : 0 < T) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hubounded : EssentiallyBoundedOn volume (Icc 0 T ×ˢ Set.univ)
      (Function.uncurry u))
    (hweak : GKEK.KineticCauchyWeakForm .forward U γ ε T f g κ u)
    (ψ : ℝ × Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψsupport : tsupport ψ ⊆ Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) :
    GKEK.OrdinaryParabolicTestPairing .forward
        (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) U γ ε (Function.uncurry u) ψ =
      ∫ z in Ioo 0 T ×ˢ (Set.univ : Set (Phase d)),
        (g z - κ z.2 * u z.1 z.2) * ψ z ∂(volume.prod volume) := by
  classical
  obtain ⟨hOrdinary, hfLocal, hgLocal, hκuLocal, huLocal⟩ :=
    pdeKineticEvolutionPositiveTimeHolder_ordinaryWeak U γ ε T hγ hε hT hLip hU0
      f g κ u hdata hubounded hweak
  let A : Set (ℝ × Phase d) := Ioo 0 T ×ˢ (Set.univ : Set (Phase d))
  let O : (ℝ × Phase d → ℝ) → ℝ := fun η =>
    (∫ t in Ioo 0 T, ∫ x,
      u t x * (-dT η (t, x) - spacetimeLebesgueAdjointFor .forward U γ ε η (t, x) +
        κ x * η (t, x)) ∂volume ∂volume) -
      ((∫ t in Ioo 0 T, ∫ x, g (t, x) * η (t, x) ∂volume ∂volume) +
        ∫ x, f x * η (0, x) ∂volume)
  let Op : (ℝ × Phase d → ℝ) → ℝ := fun η =>
    GKEK.OrdinaryParabolicTestPairing .forward A U γ ε (Function.uncurry u) η +
      (∫ z in A, (κ z.2 * u z.1 z.2) * η z ∂(volume.prod volume)) -
      ((∫ z in A, g z * η z ∂(volume.prod volume)) +
        ∫ x, f x * η (0, x) ∂volume)
  have htraceZero : ∀ x, ψ (0, x) = 0 := by
    intro x
    by_contra hne
    have hsupport : (0, x) ∈ Function.support ψ := Function.mem_support.mpr hne
    have htsupport : (0, x) ∈ tsupport ψ := subset_tsupport ψ hsupport
    exact (lt_irrefl (0 : ℝ)) ((mem_Ioo.mp (hψsupport htsupport).1).1)
  have htraceIntegral : ∫ x, f x * ψ (0, x) ∂volume = 0 := by
    simp [htraceZero]
  have hTerminal : IsFiniteStripCauchyTest T ψ := by
    refine ⟨hψ, ?_⟩
    apply Set.disjoint_left.mpr
    intro z hzψ hzT
    have hzI := hψsupport hzψ
    have hzT' : z.1 = T := by simpa using hzT.1
    have ht : 0 < z.1 ∧ z.1 < T := mem_Ioo.mp hzI.1
    rw [hzT'] at ht
    exact (lt_irrefl T) ht.2
  have hCauchy := hOrdinary ψ hTerminal
  have hOzero : O ψ = 0 := by
    dsimp [O]
    rw [hCauchy, htraceIntegral]
    ring
  have hsplit := GKEK.Internal.Cauchy.weightedTestsEquivalenceStripResidualDecomposition
    U γ ε T hγ hε hT hLip .forward f g κ u hfLocal hgLocal hκuLocal huLocal ψ hψ
  have hOeq : O ψ = Op ψ := by
    simpa [O, Op, A] using hsplit.2
  have hOpzero : Op ψ = 0 := hOeq.symm.trans hOzero
  let K : Set (ℝ × Phase d) := tsupport ψ
  let μA : Measure (ℝ × Phase d) := (volume.prod volume).restrict A
  have hK : IsCompact K := hψ.2
  have hGlocalVol :=
    (GKEK.Internal.Cauchy.weightedTestsEquivalenceStripLocalIntegrability
      U ε T hε hLip g hgLocal K hK).2
  have hκulocalVol :=
    (GKEK.Internal.Cauchy.weightedTestsEquivalenceStripLocalIntegrability
      U ε T hε hLip (fun z : ℝ × Phase d => κ z.2 * u z.1 z.2)
      hκuLocal K hK).2
  have hGψOn : IntegrableOn (fun z : ℝ × Phase d => g z * ψ z) K μA := by
    change IntegrableOn (fun z : ℝ × Phase d => g z * ψ z) K
      ((volume.prod volume).restrict A)
    simpa [A] using hGlocalVol.mul_continuousOn hψ.1.continuous.continuousOn hK
  have hκuψOn : IntegrableOn
      (fun z : ℝ × Phase d => (κ z.2 * u z.1 z.2) * ψ z) K μA := by
    change IntegrableOn (fun z : ℝ × Phase d =>
      (κ z.2 * u z.1 z.2) * ψ z) K ((volume.prod volume).restrict A)
    simpa [A] using hκulocalVol.mul_continuousOn hψ.1.continuous.continuousOn hK
  have hGψSupport : Function.support (fun z : ℝ × Phase d => g z * ψ z) ⊆ K :=
    (subset_tsupport _).trans tsupport_mul_subset_right
  have hκuψSupport : Function.support
      (fun z : ℝ × Phase d => (κ z.2 * u z.1 z.2) * ψ z) ⊆ K :=
    (subset_tsupport _).trans tsupport_mul_subset_right
  have hGψ : Integrable (fun z : ℝ × Phase d => g z * ψ z) μA :=
    (integrableOn_iff_integrable_of_support_subset hGψSupport).mp hGψOn
  have hκuψ : Integrable
      (fun z : ℝ × Phase d => (κ z.2 * u z.1 z.2) * ψ z) μA :=
    (integrableOn_iff_integrable_of_support_subset hκuψSupport).mp hκuψOn
  have hsource :
      (∫ z in A, (g z - κ z.2 * u z.1 z.2) * ψ z ∂(volume.prod volume)) =
        (∫ z in A, g z * ψ z ∂(volume.prod volume)) -
          ∫ z in A, (κ z.2 * u z.1 z.2) * ψ z ∂(volume.prod volume) := by
    rw [show (fun z : ℝ × Phase d => (g z - κ z.2 * u z.1 z.2) * ψ z) =
      fun z => g z * ψ z - (κ z.2 * u z.1 z.2) * ψ z by
        funext z
        ring]
    rw [integral_sub hGψ hκuψ]
  have hpair :
      GKEK.OrdinaryParabolicTestPairing .forward A U γ ε (Function.uncurry u) ψ =
        (∫ z in A, g z * ψ z ∂(volume.prod volume)) -
          ∫ z in A, (κ z.2 * u z.1 z.2) * ψ z ∂(volume.prod volume) := by
    dsimp [Op, A] at hOpzero
    rw [htraceIntegral] at hOpzero
    linarith
  calc
    GKEK.OrdinaryParabolicTestPairing .forward A U γ ε (Function.uncurry u) ψ =
        (∫ z in A, g z * ψ z ∂(volume.prod volume)) -
          ∫ z in A, (κ z.2 * u z.1 z.2) * ψ z ∂(volume.prod volume) := hpair
    _ = ∫ z in A, (g z - κ z.2 * u z.1 z.2) * ψ z ∂(volume.prod volume) := hsource.symm

private theorem pdeKineticEvolutionPositiveTimeHolder_restrictPairing
    {d : ℕ} (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (O D : Set (ℝ × Phase d)) (hO : IsOpen O) (hD : IsOpen D)
    (hDO : D ⊆ O) (hLip : LocallyLipschitzOn (Phase.q '' (Prod.snd '' O)) U)
    (u s : ℝ × Phase d → ℝ)
    (hEq : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ O →
      GKEK.OrdinaryParabolicTestPairing .forward O U γ ε u ψ =
        ∫ z in O, s z * ψ z ∂(volume.prod volume))
    (ψ : ℝ × Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ D) :
    GKEK.OrdinaryParabolicTestPairing .forward D U γ ε u ψ =
      ∫ z in D, s z * ψ z ∂(volume.prod volume) := by
  classical
  let A : ℝ × Phase d → ℝ := fun z =>
    -GKEK.dT ψ z - GKEK.spacetimeLebesgueAdjointFor .forward U γ ε ψ z
  obtain ⟨_, _, _, hAsupport, _⟩ :=
    GKEK.Internal.Cauchy.weightedTestsEquivalenceParabolicOperatorData
      U γ ε hγ hε O hO hLip .forward ψ hψ (hψD.trans hDO)
  have hAφ : A = fun z =>
      -GKEK.dT ψ z - GKEK.spacetimeLebesgueAdjointFor .forward U γ ε ψ z := rfl
  have hproductSupport : tsupport (fun z : ℝ × Phase d => u z * A z) ⊆ D := by
    exact (tsupport_mul_subset_right).trans (by simpa [A] using hAsupport.trans hψD)
  have hsourceSupport : tsupport (fun z : ℝ × Phase d => s z * ψ z) ⊆ D := by
    exact (tsupport_mul_subset_right).trans hψD
  have hproductZero : ∀ z ∉ D, u z * A z = 0 := by
    intro z hz
    have hz' : z ∉ tsupport (fun w : ℝ × Phase d => u w * A w) :=
      fun hm => hz (hproductSupport hm)
    have hnot : z ∉ Function.support (fun w : ℝ × Phase d => u w * A w) := by
      intro hm
      exact hz' ((subset_tsupport (fun w : ℝ × Phase d => u w * A w)) hm)
    by_contra hne
    exact hnot (Function.mem_support.mpr hne)
  have hsourceZero : ∀ z ∉ D, s z * ψ z = 0 := by
    intro z hz
    have hz' : z ∉ tsupport (fun w : ℝ × Phase d => s w * ψ w) :=
      fun hm => hz (hsourceSupport hm)
    have hnot : z ∉ Function.support (fun w : ℝ × Phase d => s w * ψ w) := by
      intro hm
      exact hz' ((subset_tsupport (fun w : ℝ × Phase d => s w * ψ w)) hm)
    by_contra hne
    exact hnot (Function.mem_support.mpr hne)
  have hproductIndicators : O.indicator (fun z : ℝ × Phase d => u z * A z) =
      D.indicator (fun z : ℝ × Phase d => u z * A z) := by
    funext z
    by_cases hz : z ∈ D
    · simp [hz, hDO hz]
    · simp [hz, hproductZero z hz]
  have hsourceIndicators : O.indicator (fun z : ℝ × Phase d => s z * ψ z) =
      D.indicator (fun z : ℝ × Phase d => s z * ψ z) := by
    funext z
    by_cases hz : z ∈ D
    · simp [hz, hDO hz]
    · simp [hz, hsourceZero z hz]
  have hEqO := hEq ψ hψ (hψD.trans hDO)
  change (∫ z in O, u z * A z ∂(volume.prod volume)) =
      ∫ z in O, s z * ψ z ∂(volume.prod volume) at hEqO
  have hproductIntegral : ∫ z in D, u z * A z ∂(volume.prod volume) =
      ∫ z in O, u z * A z ∂(volume.prod volume) := by
    rw [← integral_indicator hD.measurableSet, ← integral_indicator hO.measurableSet,
      hproductIndicators]
  have hsourceIntegral : ∫ z in O, s z * ψ z ∂(volume.prod volume) =
      ∫ z in D, s z * ψ z ∂(volume.prod volume) := by
    rw [← integral_indicator hO.measurableSet, ← integral_indicator hD.measurableSet,
      hsourceIndicators]
  calc
    GKEK.OrdinaryParabolicTestPairing .forward D U γ ε u ψ =
        ∫ z in D, u z * A z ∂(volume.prod volume) := by
          rfl
    _ = ∫ z in O, u z * A z ∂(volume.prod volume) := hproductIntegral
    _ = ∫ z in O, s z * ψ z ∂(volume.prod volume) := hEqO
    _ = ∫ z in D, s z * ψ z ∂(volume.prod volume) := hsourceIntegral

private noncomputable def pdeKineticEvolutionPositiveTimeHolderConfigurationReflectionLinIso
    (d : ℕ) : Phase d ≃ₗᵢ[ℝ] Phase d :=
  LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.neg ℝ)
    (LinearIsometryEquiv.refl ℝ (Pos d))

private theorem pdeKineticEvolutionPositiveTimeHolderConfigurationReflectionLinIso_apply
    {d : ℕ} (x : Phase d) :
    pdeKineticEvolutionPositiveTimeHolderConfigurationReflectionLinIso d x =
      GKEK.Internal.Cauchy.configurationReflection x := by
  unfold pdeKineticEvolutionPositiveTimeHolderConfigurationReflectionLinIso
    GKEK.Internal.Cauchy.configurationReflection
  rw [LinearIsometryEquiv.withLpProdCongr_apply]
  rfl

private theorem pdeKineticEvolutionPositiveTimeHolderConfigurationReflectionContinuous
    (d : ℕ) : Continuous (GKEK.Internal.Cauchy.configurationReflection :
      Phase d → Phase d) := by
  exact (pdeKineticEvolutionPositiveTimeHolderConfigurationReflectionLinIso d).continuous.congr
    (fun x => pdeKineticEvolutionPositiveTimeHolderConfigurationReflectionLinIso_apply x)

private theorem pdeKineticEvolutionPositiveTimeHolderSpacetimeReflectionContinuous
    (d : ℕ) : Continuous (GKEK.Internal.Cauchy.spacetimeConfigurationReflection :
      ℝ × Phase d → ℝ × Phase d) := by
  exact Continuous.prodMk continuous_fst
    ((pdeKineticEvolutionPositiveTimeHolderConfigurationReflectionContinuous d).comp
      continuous_snd)

private theorem pdeKineticEvolutionPositiveTimeHolderSpacetimeReflectionInvolutive
    {d : ℕ} (z : ℝ × Phase d) :
    GKEK.Internal.Cauchy.spacetimeConfigurationReflection
        (GKEK.Internal.Cauchy.spacetimeConfigurationReflection z) = z := by
  change (z.1, GKEK.Internal.Cauchy.configurationReflection
    (GKEK.Internal.Cauchy.configurationReflection z.2)) = z
  apply Prod.ext
  · rfl
  · change WithLp.toLp 2 (-(-z.2.q), z.2.p) = z.2
    rw [← WithLp.toLp_ofLp 2 z.2]
    congr 1
    ext <;> simp [Phase.q, Phase.p]

private theorem pdeKineticEvolutionPositiveTimeHolderConfigurationReflectionPreserving
    (d : ℕ) : MeasurePreserving
      (GKEK.Internal.Cauchy.configurationReflection : Phase d → Phase d) volume volume := by
  have h := LinearIsometryEquiv.measurePreserving
    (pdeKineticEvolutionPositiveTimeHolderConfigurationReflectionLinIso d)
  convert h using 1
  exact funext fun x =>
    pdeKineticEvolutionPositiveTimeHolderConfigurationReflectionLinIso_apply x

private theorem pdeKineticEvolutionPositiveTimeHolderSpacetimeReflectionPreserving
    (d : ℕ) : MeasurePreserving
      (GKEK.Internal.Cauchy.spacetimeConfigurationReflection :
        ℝ × Phase d → ℝ × Phase d) (volume.prod volume) (volume.prod volume) := by
  exact MeasurePreserving.id volume |>.prod
    (pdeKineticEvolutionPositiveTimeHolderConfigurationReflectionPreserving d)

private theorem pdeKineticEvolutionPositiveTimeHolderSpacetimeReflectionVolumePreserving
    (d : ℕ) : MeasurePreserving
      (GKEK.Internal.Cauchy.spacetimeConfigurationReflection :
        ℝ × Phase d → ℝ × Phase d) volume volume := by
  convert pdeKineticEvolutionPositiveTimeHolderSpacetimeReflectionPreserving d using 1

private noncomputable def pdeKineticEvolutionPositiveTimeHolderSpacetimeReflectionMeasurableEquiv
    (d : ℕ) : (ℝ × Phase d) ≃ᵐ (ℝ × Phase d) :=
  MeasurableEquiv.ofInvolutive GKEK.Internal.Cauchy.spacetimeConfigurationReflection
    pdeKineticEvolutionPositiveTimeHolderSpacetimeReflectionInvolutive
    (pdeKineticEvolutionPositiveTimeHolderSpacetimeReflectionContinuous d).measurable

private theorem pdeKineticEvolutionPositiveTimeHolderSpacetimeReflectionContDiff
    (d : ℕ) : ContDiff ℝ ∞
      (GKEK.Internal.Cauchy.spacetimeConfigurationReflection :
        ℝ × Phase d → ℝ × Phase d) := by
  have hEq : (GKEK.Internal.Cauchy.configurationReflection : Phase d → Phase d) =
      pdeKineticEvolutionPositiveTimeHolderConfigurationReflectionLinIso d := by
    funext x
    exact (pdeKineticEvolutionPositiveTimeHolderConfigurationReflectionLinIso_apply x).symm
  rw [show (GKEK.Internal.Cauchy.spacetimeConfigurationReflection :
      ℝ × Phase d → ℝ × Phase d) =
      fun z => (z.1, GKEK.Internal.Cauchy.configurationReflection z.2) by rfl]
  rw [hEq]
  exact contDiff_fst.prodMk
    ((pdeKineticEvolutionPositiveTimeHolderConfigurationReflectionLinIso d).contDiff.comp
      contDiff_snd)

private noncomputable def pdeKineticEvolutionPositiveTimeHolderSpacetimeReflectionHomeomorph
    (d : ℕ) : (ℝ × Phase d) ≃ₜ (ℝ × Phase d) :=
  { toFun := GKEK.Internal.Cauchy.spacetimeConfigurationReflection
    invFun := GKEK.Internal.Cauchy.spacetimeConfigurationReflection
    left_inv := pdeKineticEvolutionPositiveTimeHolderSpacetimeReflectionInvolutive
    right_inv := pdeKineticEvolutionPositiveTimeHolderSpacetimeReflectionInvolutive
    continuous_toFun := pdeKineticEvolutionPositiveTimeHolderSpacetimeReflectionContinuous d
    continuous_invFun := pdeKineticEvolutionPositiveTimeHolderSpacetimeReflectionContinuous d }

private theorem pdeKineticEvolutionPositiveTimeHolder_smoothCompactReflection
    {d : ℕ} (ψ : ℝ × Phase d → ℝ)
    (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ) :
    GKEK.IsSmoothCompactTimePhaseTest
      (fun z => ψ (GKEK.Internal.Cauchy.spacetimeConfigurationReflection z)) := by
  refine ⟨hψ.1.comp (pdeKineticEvolutionPositiveTimeHolderSpacetimeReflectionContDiff d), ?_⟩
  change HasCompactSupport
    (fun z => ψ (pdeKineticEvolutionPositiveTimeHolderSpacetimeReflectionHomeomorph d z))
  exact hψ.2.comp_homeomorph
    (pdeKineticEvolutionPositiveTimeHolderSpacetimeReflectionHomeomorph d)

private theorem pdeKineticEvolutionPositiveTimeHolderSpacetimeReflectionImagePreimage
    {d : ℕ} (D : Set (ℝ × Phase d)) :
    GKEK.Internal.Cauchy.spacetimeConfigurationReflection '' D =
      GKEK.Internal.Cauchy.spacetimeConfigurationReflection ⁻¹' D := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa only [Set.mem_preimage,
      pdeKineticEvolutionPositiveTimeHolderSpacetimeReflectionInvolutive] using hw
  · intro hz
    refine ⟨GKEK.Internal.Cauchy.spacetimeConfigurationReflection z, hz, ?_⟩
    exact pdeKineticEvolutionPositiveTimeHolderSpacetimeReflectionInvolutive z

private theorem pdeKineticEvolutionPositiveTimeHolder_memLpSpacetimeReflection
    {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞}
    (D : Set (ℝ × Phase d)) (f : ℝ × Phase d → E)
    (hf : MemLp f p (volume.restrict D)) :
    MemLp (fun z => f (GKEK.Internal.Cauchy.spacetimeConfigurationReflection z)) p
      (volume.restrict (GKEK.Internal.Cauchy.spacetimeConfigurationReflection '' D)) := by
  have hpres0 := pdeKineticEvolutionPositiveTimeHolderSpacetimeReflectionVolumePreserving d
  let equiv := pdeKineticEvolutionPositiveTimeHolderSpacetimeReflectionMeasurableEquiv d
  have hpres := hpres0.restrict_preimage_emb equiv.measurableEmbedding D
  have hpres' : MeasurePreserving GKEK.Internal.Cauchy.spacetimeConfigurationReflection
      (volume.restrict (GKEK.Internal.Cauchy.spacetimeConfigurationReflection '' D))
      (volume.restrict D) := by
    convert hpres using 1
    exact congrArg (fun S : Set (ℝ × Phase d) => volume.restrict S)
      (pdeKineticEvolutionPositiveTimeHolderSpacetimeReflectionImagePreimage D)
  simpa only [Function.comp_def] using hf.comp_measurePreserving hpres'

private theorem pdeKineticEvolutionPositiveTimeHolder_spacetimePartialSupport
    {d : ℕ} (ψ : ℝ × Phase d → ℝ) (i : Fin d) :
    tsupport (fun z => GKEK.spacetimeMomentumPartial ψ i z) ⊆ tsupport ψ := by
  apply closure_minimal
  · intro z hz
    have hzψ : z ∈ tsupport ψ := by
      by_contra hnot
      have hevent : ψ =ᶠ[nhds z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      let L : Pos d → ℝ × Phase d := fun p => (z.1, Phase.mk z.2.q p)
      have hphase : Continuous (fun p : Pos d => Phase.mk z.2.q p) := by
        change Continuous (fun p : Pos d => WithLp.toLp 2 (z.2.q, p))
        exact (WithLp.prod_continuous_toLp 2 (Pos d) (Pos d)).comp
          (continuous_const.prodMk continuous_id)
      have hL : Continuous L := continuous_const.prodMk hphase
      have hbase : L z.2.p = z := by
        apply Prod.ext rfl
        change WithLp.toLp 2 (z.2.q, z.2.p) = z.2
        exact WithLp.toLp_ofLp 2 z.2
      have hcomp : (fun p : Pos d => ψ (L p)) =ᶠ[nhds z.2.p] 0 := by
        have hevent' : ψ =ᶠ[nhds (L z.2.p)] 0 := by
          rw [hbase]
          exact hevent
        exact hL.continuousAt.tendsto.eventually hevent'
      have hfd : fderiv ℝ (fun p : Pos d => ψ (L p)) z.2.p = 0 := by
        rw [hcomp.fderiv_eq]
        simp
      have hpartial : GKEK.spacetimeMomentumPartial ψ i z = 0 := by
        change fderiv ℝ (fun p : Pos d => ψ (z.1, Phase.mk z.2.q p)) z.2.p
          (EuclideanSpace.single i 1) = 0
        simpa [L] using congrArg
          (fun A : Pos d →L[ℝ] ℝ => A (EuclideanSpace.single i 1)) hfd
      exact (Function.mem_support.mp hz) hpartial
    exact hzψ
  · exact isClosed_tsupport ψ

private theorem pdeKineticEvolutionPositiveTimeHolder_restrictWeakGradient
    {d : ℕ} {O D : Set (ℝ × Phase d)} (hO : IsOpen O) (hD : IsOpen D)
    (hDO : D ⊆ O) (w : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn O w G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn D w G := by
  rcases hG with ⟨_, hGmeas, hwloc, hGloc, hIBP⟩
  refine ⟨hD, ?_, ?_, ?_, ?_⟩
  · exact hGmeas.mono_measure (Measure.restrict_mono_set volume hDO)
  · intro K hK hKD
    exact hwloc K hK (hKD.trans hDO)
  · intro K hK hKD
    exact hGloc K hK (hKD.trans hDO)
  · intro ψ hψ hψsupport i
    have hOIBP := hIBP ψ hψ (hψsupport.trans hDO) i
    have hleftSupport : tsupport
        (fun z => w z * GKEK.spacetimeMomentumPartial ψ i z) ⊆ D :=
      tsupport_mul_subset_right.trans
        (pdeKineticEvolutionPositiveTimeHolder_spacetimePartialSupport ψ i)
        |>.trans hψsupport
    have hleft :
        ∫ z in O, w z * GKEK.spacetimeMomentumPartial ψ i z ∂volume =
          ∫ z in D, w z * GKEK.spacetimeMomentumPartial ψ i z ∂volume := by
      apply MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        hO.measurableSet hDO
      intro z hz
      have hznot : z ∉ Function.support
          (fun z => w z * GKEK.spacetimeMomentumPartial ψ i z) := by
        intro hzmem
        exact hz.2 (hleftSupport
          (subset_tsupport _ (Function.mem_support.mp hzmem)))
      by_contra hne
      exact hznot (Function.mem_support.mpr hne)
    have hrightSupport : tsupport (fun z => G z i * ψ z) ⊆ D :=
      tsupport_mul_subset_right.trans hψsupport
    have hright :
        ∫ z in O, G z i * ψ z ∂volume = ∫ z in D, G z i * ψ z ∂volume := by
      apply MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        hO.measurableSet hDO
      intro z hz
      have hznot : z ∉ Function.support (fun z => G z i * ψ z) := by
        intro hzmem
        exact hz.2 (hrightSupport (subset_tsupport _ (Function.mem_support.mp hzmem)))
      by_contra hne
      exact hznot (Function.mem_support.mpr hne)
    rw [hleft, hright] at hOIBP
    exact hOIBP

private theorem pdeKineticEvolutionPositiveTimeHolder_openCylinderOpen
    {d : ℕ} (r : ℝ) (hr : 0 < r) (z₀ : ℝ × Phase d) :
    IsOpen (GKEK.kineticOpenCylinder r hr z₀) := by
  let Fq : ℝ × Phase d → Pos d := fun z =>
    z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p
  let Fp : ℝ × Phase d → Pos d := fun z => z.2.p - z₀.2.p
  have htlo : IsOpen {z : ℝ × Phase d | z₀.1 - r ^ 2 < z.1} :=
    isOpen_lt continuous_const continuous_fst
  have hthi : IsOpen {z : ℝ × Phase d | z.1 < z₀.1} :=
    isOpen_lt continuous_fst continuous_const
  have hqphase : Continuous (fun z : ℝ × Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × Phase d => (WithLp.ofLp z.2).1)
    exact continuous_fst.comp
      ((WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d)).comp continuous_snd)
  have hpphase : Continuous (fun z : ℝ × Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × Phase d => (WithLp.ofLp z.2).2)
    exact continuous_snd.comp
      ((WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d)).comp continuous_snd)
  have hFq : Continuous Fq := by
    dsimp [Fq]
    exact (hqphase.sub continuous_const).sub ((continuous_fst.sub continuous_const).smul
      continuous_const)
  have hFp : Continuous Fp := by
    dsimp [Fp]
    exact hpphase.sub continuous_const
  have hq : IsOpen {z : ℝ × Phase d | ‖Fq z‖ < r ^ 3} :=
    isOpen_lt (continuous_norm.comp hFq) continuous_const
  have hp : IsOpen {z : ℝ × Phase d | ‖Fp z‖ < r} :=
    isOpen_lt (continuous_norm.comp hFp) continuous_const
  simpa [GKEK.kineticOpenCylinder, Fq, Fp, Set.ofPred_and] using
    htlo.inter (hthi.inter (hq.inter hp))

private theorem pdeKineticEvolutionPositiveTimeHolder_localCylinder
    {d : ℕ} (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (G : ℝ × Phase d → Pos d)
    (hstripPair : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ →
      tsupport ψ ⊆ Ioo 0 T ×ˢ (Set.univ : Set (Phase d)) →
      GKEK.OrdinaryParabolicTestPairing .forward
        (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) U γ ε (Function.uncurry u) ψ =
        ∫ z in Ioo 0 T ×ˢ (Set.univ : Set (Phase d)),
          (g z - κ z.2 * u z.1 z.2) * ψ z ∂(volume.prod volume))
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) (Function.uncurry u) G)
    (hGmem : MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hbounded : EssentiallyBoundedOn volume (Icc 0 T ×ˢ Set.univ)
      (Function.uncurry u))
    (r : ℝ) (hr : 0 < r) (z₀ : ℝ × Phase d)
    (hbottom : r ^ 2 < z₀.1) (hz₀T : z₀.1 ≤ T) :
    GKEK.IsKineticCylinderLocalWeakSolution r hr z₀ γ ε
      (fun z => -gradient U (-z.2.q) - γ • z.2.p)
      (fun z => (g (spacetimeConfigurationReflection z) -
        κ (spacetimeConfigurationReflection z).2 *
          u (spacetimeConfigurationReflection z).1
            (spacetimeConfigurationReflection z).2))
      (fun z => u (spacetimeConfigurationReflection z).1
        (spacetimeConfigurationReflection z).2) := by
  let R : ℝ × Phase d → ℝ × Phase d := spacetimeConfigurationReflection
  let O : Set (ℝ × Phase d) := Ioo 0 T ×ˢ (Set.univ : Set (Phase d))
  let C : Set (ℝ × Phase d) := GKEK.kineticOpenCylinder r hr z₀
  let Cc : Set (ℝ × Phase d) := GKEK.kineticCylinder r hr z₀
  let D : Set (ℝ × Phase d) := R '' C
  let Dc : Set (ℝ × Phase d) := R '' Cc
  let s : ℝ × Phase d → ℝ := fun z => g z - κ z.2 * u z.1 z.2
  have hRcont : Continuous R :=
    pdeKineticEvolutionPositiveTimeHolderSpacetimeReflectionContinuous d
  have hRinv : ∀ z, R (R z) = z :=
    pdeKineticEvolutionPositiveTimeHolderSpacetimeReflectionInvolutive
  have hCopen : IsOpen C := by
    dsimp [C]
    exact pdeKineticEvolutionPositiveTimeHolder_openCylinderOpen r hr z₀
  have hDopen : IsOpen D := by
    dsimp [D]
    rw [pdeKineticEvolutionPositiveTimeHolderSpacetimeReflectionImagePreimage]
    exact hCopen.preimage hRcont
  have hOopen : IsOpen O := by
    dsimp [O]
    exact isOpen_Ioo.prod isOpen_univ
  have hDO : D ⊆ O := by
    intro z hz
    rcases hz with ⟨w, hw, rfl⟩
    refine ⟨?_, Set.mem_univ _⟩
    constructor
    · dsimp [R, spacetimeConfigurationReflection]
      linarith [hw.1, hbottom]
    · dsimp [R, spacetimeConfigurationReflection]
      exact lt_of_lt_of_le hw.2.1 hz₀T
  have hCsub : C ⊆ Cc := by
    intro z hz
    exact ⟨hz.1, hz.2.1.le, hz.2.2.1, hz.2.2.2⟩
  have hDsubDc : D ⊆ Dc := by
    rintro z ⟨w, hw, rfl⟩
    exact ⟨w, hCsub hw, rfl⟩
  have hRimage : R '' D = C := by
    dsimp [D]
    ext z
    constructor
    · rintro ⟨w, ⟨v, hv, rfl⟩, rfl⟩
      simpa only [hRinv] using hv
    · intro hz
      exact ⟨R z, ⟨z, hz, rfl⟩, hRinv z⟩
  have hLipAll : LocallyLipschitzOn (Set.univ : Set (Pos d)) U := by
    simpa [LocallyLipschitzOn, LocallyLipschitz] using hLip
  have hLipO : LocallyLipschitzOn (Phase.q '' (Prod.snd '' O)) U :=
    hLipAll.mono (Set.subset_univ _)
  have hLipD : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U :=
    hLipO.mono (by
      intro q hq
      rcases hq with ⟨x, hx, rfl⟩
      rcases hx with ⟨z, hz, rfl⟩
      exact ⟨z.2, ⟨z, hDO hz, rfl⟩, rfl⟩)
  have hsourceClosed :=
    pdeKineticEvolutionPositiveTimeHolder_sourceMemLpTopOnClosedStrip
      T f g κ u hdata hbounded
  have hDcStrip : Dc ⊆ Icc 0 T ×ˢ (Set.univ : Set (Phase d)) := by
    intro z hz
    rcases hz with ⟨w, hw, rfl⟩
    refine ⟨?_, Set.mem_univ _⟩
    constructor
    · dsimp [R, spacetimeConfigurationReflection]
      have hlo := hw.1
      linarith [hbottom]
    · dsimp [R, spacetimeConfigurationReflection]
      exact le_trans hw.2.1 hz₀T
  have hsourceDc : MemLp s ⊤ (volume.restrict Dc) := by
    have h := hsourceClosed.mono_measure
      (Measure.restrict_mono_set volume hDcStrip)
    simpa only [s] using h
  have hboundedDc : MemLp (Function.uncurry u) ⊤ (volume.restrict Dc) :=
    hbounded.mono_measure (Measure.restrict_mono_set volume hDcStrip)
  let Rb : ℝ := r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r
  let K : Set (Phase d) := Metric.closedBall z₀.2 Rb
  let Kref : Set (Phase d) := GKEK.Internal.Cauchy.configurationReflection '' K
  have hRb : 0 < Rb := by dsimp [Rb]; positivity
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKref : IsCompact Kref :=
    hK.image (pdeKineticEvolutionPositiveTimeHolderConfigurationReflectionContinuous d)
  have hDcBox : Dc ⊆ Icc 0 T ×ˢ Kref := by
    intro z hz
    rcases hz with ⟨w, hw, rfl⟩
    refine ⟨?_, ?_⟩
    · constructor
      · dsimp [R, spacetimeConfigurationReflection]
        have hlo := hw.1
        linarith [hbottom]
      · exact le_trans hw.2.1 hz₀T
    · change GKEK.Internal.Cauchy.configurationReflection w.2 ∈ Kref
      refine ⟨w.2, ?_, rfl⟩
      change ‖w.2 - z₀.2‖ ≤ Rb
      exact pdeKineticEvolutionPositiveTimeHolder_cylinderPhaseBound r hr z₀ w hw
  have hGmemIooK := pdeKineticEvolutionPositiveTimeHolder_weightedL2ToLocalLebesgue
    U ε T hε hLip Kref hKref G hGmem
  have htime : volume.restrict (Icc (0 : ℝ) T) = volume.restrict (Ioo 0 T) := by
    exact Measure.restrict_congr_set
      (Ioo_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := T)).symm
  have hGmemIccK : MemLp G 2
      ((volume.restrict (Icc 0 T)).prod (volume.restrict Kref)) := by
    rw [show (volume.restrict (Icc 0 T)).prod (volume.restrict Kref) =
      (volume.restrict (Ioo 0 T)).prod (volume.restrict Kref) by
        exact congrArg (fun μ : Measure ℝ => μ.prod (volume.restrict Kref)) htime]
    exact hGmemIooK
  have hboxMeasure : (volume.restrict (Icc 0 T)).prod (volume.restrict Kref) =
      volume.restrict (Icc 0 T ×ˢ Kref) := by
    rw [Measure.prod_restrict, Measure.volume_eq_prod]
  have hGmemDc : MemLp G 2 (volume.restrict Dc) := by
    rw [hboxMeasure] at hGmemIccK
    exact hGmemIccK.mono_measure (Measure.restrict_mono_set volume hDcBox)
  have hGmemD : MemLp G 2 (volume.restrict D) :=
    hGmemDc.mono_measure (Measure.restrict_mono_set volume hDsubDc)
  have hGlocalD := pdeKineticEvolutionPositiveTimeHolder_restrictWeakGradient
    hOopen hDopen hDO (Function.uncurry u) G hG
  have hUlocalD := pdeKineticEvolutionPositiveTimeHolder_locallyIntegrableOfLocallyMemLp
    D hDopen (Function.uncurry u) hGlocalD.2.2.1
  have hsourceD : MemLp s ⊤ (volume.restrict D) :=
    hsourceDc.mono_measure (Measure.restrict_mono_set volume hDsubDc)
  have hsourceLocalD := pdeKineticEvolutionPositiveTimeHolder_locallyIntegrableOfTop
    (μ := volume) (ν := volume) le_rfl D s hsourceD
  have hpairD := pdeKineticEvolutionPositiveTimeHolder_restrictPairing
    U γ ε hγ hε O D hOopen hDopen hDO hLipO (Function.uncurry u) s hstripPair
  have hpairInput : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ R '' D →
      GKEK.OrdinaryParabolicTestPairing .forward D U γ ε (Function.uncurry u)
          (fun z => ψ (R z)) = ∫ z in D, s z * ψ (R z) ∂(volume.prod volume) := by
    intro ψ hψ hψsupport
    have hcompSupport : tsupport (fun z => ψ (R z)) ⊆ D := by
      calc
        tsupport (fun z => ψ (R z)) ⊆ R ⁻¹' tsupport ψ :=
          tsupport_comp_subset_preimage ψ hRcont
        _ ⊆ D := by
          intro z hz
          have hzC : R z ∈ C := by
            rw [← hRimage]
            exact hψsupport hz
          exact ⟨R z, hzC, hRinv z⟩
    exact hpairD (fun z => ψ (R z))
      (pdeKineticEvolutionPositiveTimeHolder_smoothCompactReflection ψ hψ)
      hcompSupport
  have hOperator := GKEK.Internal.Cauchy.kineticLocalEstimatesOperatorSubstitution
    U γ ε hγ hε
  have hconv := hOperator.2.2.2.2.2.1 D hDopen hLipD (Function.uncurry u) s G
    hUlocalD hsourceLocalD hGlocalD
  have hKineticEq := hconv.1.mp hpairInput
  have hGref := pdeKineticEvolutionPositiveTimeHolder_memLpSpacetimeReflection
    Dc G hGmemDc
  have hsourceRef := pdeKineticEvolutionPositiveTimeHolder_memLpSpacetimeReflection
    Dc s hsourceDc
  have hboundedRef := pdeKineticEvolutionPositiveTimeHolder_memLpSpacetimeReflection
    Dc (Function.uncurry u) hboundedDc
  have hdouble : R '' Dc = Cc := by
    dsimp [Dc, Cc]
    ext z
    constructor
    · rintro ⟨w, ⟨v, hv, rfl⟩, rfl⟩
      simpa only [hRinv] using hv
    · intro hz
      exact ⟨R z, ⟨z, hz, rfl⟩, hRinv z⟩
  rw [hdouble] at hGref
  rw [hdouble] at hsourceRef hboundedRef
  have hKineticEq' : GKEK.KineticLocalWeakEquation C γ ε
      (fun z => -gradient U (-z.2.q) - γ • z.2.p)
      (fun z => s (R z)) (fun z => (Function.uncurry u) (R z)) (G ∘ R) := by
    have hRfun : (fun z : ℝ × Phase d => (z.1, Phase.mk (-z.2.q) z.2.p)) = R := by
      funext z
      rfl
    have hRimage' : (fun z : ℝ × Phase d => (z.1, Phase.mk (-z.2.q) z.2.p)) '' D = C := by
      calc
        (fun z : ℝ × Phase d => (z.1, Phase.mk (-z.2.q) z.2.p)) '' D = R '' D := by
          rw [hRfun]
        _ = C := hRimage
    rw [hRimage'] at hKineticEq
    simpa [R, Function.comp_def, spacetimeConfigurationReflection,
      configurationReflection] using hKineticEq
  have hGref' : MemLp (G ∘ R) 2 (volume.restrict Cc) := by
    simpa [R, Function.comp_def] using hGref
  have hBclosed := pdeKineticEvolutionPositiveTimeHolder_driftMemLpTopOnCylinder
    U γ T r hr hLip z₀ hbottom hz₀T
  refine ⟨G ∘ R, ?_, ?_, hGref', hBclosed, ?_⟩
  · simpa [C, s, R, Function.uncurry] using hKineticEq'
  · simpa [R, GKEK.EssentiallyBoundedOn, Function.uncurry] using hboundedRef
  · simpa [R, GKEK.EssentiallyBoundedOn, s] using hsourceRef

private theorem pdeKineticEvolutionPositiveTimeHolder_localHolderAt
    {d : ℕ} (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (G : ℝ × Phase d → Pos d)
    (hstripPair : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ →
      tsupport ψ ⊆ Ioo 0 T ×ˢ (Set.univ : Set (Phase d)) →
      GKEK.OrdinaryParabolicTestPairing .forward
        (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) U γ ε (Function.uncurry u) ψ =
        ∫ z in Ioo 0 T ×ˢ (Set.univ : Set (Phase d)),
          (g z - κ z.2 * u z.1 z.2) * ψ z ∂(volume.prod volume))
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) (Function.uncurry u) G)
    (hGmem : MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hbounded : EssentiallyBoundedOn volume (Icc 0 T ×ˢ Set.univ)
      (Function.uncurry u))
    (r₀ r₁ : ℝ) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr : r₁ < r₀)
    (z₀ : ℝ × Phase d) (hbottom : r₀ ^ 2 < z₀.1) (hz₀T : z₀.1 ≤ T) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∃ v : ℝ × Phase d → ℝ,
      ContinuousOn v (GKEK.kineticCylinder r₁ hr₁ z₀) ∧
      (∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r₁ hr₁ z₀),
        v z = u (spacetimeConfigurationReflection z).1
          (spacetimeConfigurationReflection z).2) ∧
      ∀ z z', z ∈ GKEK.kineticCylinder r₁ hr₁ z₀ →
        z' ∈ GKEK.kineticCylinder r₁ hr₁ z₀ →
        |v z - v z'| ≤ C * ‖z - z'‖ ^ α := by
  let B : ℝ × Phase d → Pos d := fun z => -gradient U (-z.2.q) - γ • z.2.p
  let s : ℝ × Phase d → ℝ := fun z =>
    g (spacetimeConfigurationReflection z) -
      κ (spacetimeConfigurationReflection z).2 *
        u (spacetimeConfigurationReflection z).1 (spacetimeConfigurationReflection z).2
  let w : ℝ × Phase d → ℝ := fun z =>
    u (spacetimeConfigurationReflection z).1 (spacetimeConfigurationReflection z).2
  have hlocal := pdeKineticEvolutionPositiveTimeHolder_localCylinder
    U γ ε T hγ hε hLip f g κ u hdata G hstripPair hG hGmem hbounded
    r₀ hr₀ z₀ hbottom hz₀T
  rcases hlocal with ⟨G', hEq, hUbound, hGbound, hBbound, hsbound⟩
  change MemLp B ⊤ (volume.restrict (GKEK.kineticCylinder r₀ hr₀ z₀)) at hBbound
  let M : ℝ := (eLpNorm B ⊤
    (volume.restrict (GKEK.kineticCylinder r₀ hr₀ z₀))).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have htop : eLpNorm B ⊤ (volume.restrict (GKEK.kineticCylinder r₀ hr₀ z₀)) =
      eLpNormEssSup B (volume.restrict (GKEK.kineticCylinder r₀ hr₀ z₀)) :=
    eLpNorm_exponent_top hBbound.aestronglyMeasurable
  have hBae : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r₀ hr₀ z₀),
      ‖B z‖ ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := B)
      (μ := volume.restrict (GKEK.kineticCylinder r₀ hr₀ z₀))] with z hz
    have hz' := ENNReal.toReal_mono
      (ne_of_lt (by rw [← htop]; exact hBbound.eLpNorm_lt_top)) hz
    simpa [M, htop] using hz'
  let zbase : ℝ × Phase d := (0, z₀.2)
  have hzbase : zbase + (z₀.1, 0) = z₀ := by
    ext <;> simp [zbase]
  obtain ⟨α, C, hα, hC, hholder⟩ :=
    GKEK.Internal.Cauchy.kineticLocalHolder hd r₁ r₀ γ ε M hr₁ hr₀ hr
      (mul_pos hγ hε) hM zbase
  have hlocalSol : GKEK.IsKineticCylinderLocalWeakSolution r₀ hr₀ z₀ γ ε B s w :=
    ⟨G', hEq, hUbound, hGbound, hBbound, hsbound⟩
  have hBae' : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder r₀ hr₀ (zbase + (z₀.1, 0))), ‖B z‖ ≤ M := by
    simpa [hzbase] using hBae
  obtain ⟨v, hv, hvae, hbound⟩ := hholder z₀.1 B s w hBae' (by
    simpa [hzbase] using hlocalSol)
  have hv' : ContinuousOn v (GKEK.kineticCylinder r₁ hr₁ z₀) := by
    simpa [hzbase] using hv
  have hvae' : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r₁ hr₁ z₀), v z = w z := by
    simpa [hzbase] using hvae
  have hz₀center : z₀ ∈ GKEK.kineticCylinder r₁ hr₁ z₀ := by
    change z₀.1 - r₁ ^ 2 < z₀.1 ∧ z₀.1 ≤ z₀.1 ∧
      ‖z₀.2.q - z₀.2.q - (z₀.1 - z₀.1) • z₀.2.p‖ < r₁ ^ 3 ∧
      ‖z₀.2.p - z₀.2.p‖ < r₁
    refine ⟨?_, le_rfl, ?_, ?_⟩
    · nlinarith [sq_pos_of_pos hr₁]
    · rw [show z₀.2.q - z₀.2.q - (z₀.1 - z₀.1) • z₀.2.p = 0 by simp]
      simpa using (pow_pos hr₁ 3)
    · rw [show z₀.2.p - z₀.2.p = 0 by simp]
      simpa using hr₁
  have hz₀in : z₀ ∈ GKEK.kineticCylinder r₁ hr₁
      (zbase + (z₀.1, 0)) := by simpa [hzbase] using hz₀center
  have hbound' : ∀ z z', z ∈ GKEK.kineticCylinder r₁ hr₁ z₀ →
      z' ∈ GKEK.kineticCylinder r₁ hr₁ z₀ →
      |v z - v z'| ≤ C *
        (GKEK.Internal.Cauchy.localLpNorm w 2
            (GKEK.kineticCylinder r₀ hr₀ z₀) +
          GKEK.Internal.Cauchy.localLpNorm s ⊤
            (GKEK.kineticCylinder r₀ hr₀ z₀)) * ‖z - z'‖ ^ α := by
    simpa [hzbase] using (hbound z₀ hz₀in).2
  let L : ℝ := GKEK.Internal.Cauchy.localLpNorm w 2
      (GKEK.kineticCylinder r₀ hr₀ z₀) +
    GKEK.Internal.Cauchy.localLpNorm s ⊤ (GKEK.kineticCylinder r₀ hr₀ z₀)
  let C' : ℝ := C * L + 1
  have hL : 0 ≤ L := by
    dsimp [L, GKEK.Internal.Cauchy.localLpNorm]
    positivity
  have hC' : 0 < C' := by dsimp [C']; positivity
  refine ⟨α, C', hα, hC', v, hv', ?_, ?_⟩
  · filter_upwards [hvae'] with z hz
    simpa [w] using hz
  · intro z z' hz hz'
    have hlocalBound := hbound' z z' hz hz'
    calc
      |v z - v z'| ≤ C *
          (GKEK.Internal.Cauchy.localLpNorm w 2
            (GKEK.kineticCylinder r₀ hr₀ z₀) +
            GKEK.Internal.Cauchy.localLpNorm s ⊤
              (GKEK.kineticCylinder r₀ hr₀ z₀)) * ‖z - z'‖ ^ α := hlocalBound
      _ ≤ C' * ‖z - z'‖ ^ α := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
        dsimp [C']
        linarith

private theorem pdeKineticEvolutionPositiveTimeHolder_localPatch
    {d : ℕ} (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (G : ℝ × Phase d → Pos d)
    (hstripPair : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ →
      tsupport ψ ⊆ Ioo 0 T ×ˢ (Set.univ : Set (Phase d)) →
      GKEK.OrdinaryParabolicTestPairing .forward
        (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) U γ ε (Function.uncurry u) ψ =
        ∫ z in Ioo 0 T ×ˢ (Set.univ : Set (Phase d)),
          (g z - κ z.2 * u z.1 z.2) * ψ z ∂(volume.prod volume))
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) (Function.uncurry u) G)
    (hGmem : MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hbounded : EssentiallyBoundedOn volume (Icc 0 T ×ˢ Set.univ)
      (Function.uncurry u))
    {z : ℝ × Phase d} (hz : z ∈ Ioc 0 T ×ˢ (Set.univ : Set (Phase d))) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
      ∃ V : Set (ℝ × Phase d), IsOpen V ∧ z ∈ V ∧
        ∃ w : ℝ × Phase d → ℝ,
          ContinuousOn w (Ioc 0 T ×ˢ Set.univ ∩ V) ∧
          w =ᵐ[volume.restrict (Ioc 0 T ×ˢ Set.univ ∩ V)]
            (fun y => u (spacetimeConfigurationReflection y).1
              (spacetimeConfigurationReflection y).2) ∧
          ∀ y y', y ∈ Ioc 0 T ×ˢ Set.univ ∩ V →
            y' ∈ Ioc 0 T ×ˢ Set.univ ∩ V →
            |w y - w y'| ≤ C * ‖y - y'‖ ^ α := by
  let r₀ : ℝ := min (z.1 / 2) 1
  let r₁ : ℝ := r₀ / 2
  have ht : 0 < z.1 := hz.1.1
  have hTz : z.1 ≤ T := hz.1.2
  have hr₀ : 0 < r₀ := lt_min (by linarith) zero_lt_one
  have hr₁ : 0 < r₁ := by dsimp [r₁]; positivity
  have hr : r₁ < r₀ := by dsimp [r₁]; linarith
  have hr₀sq : r₀ ^ 2 < z.1 := by
    by_cases hsmall : z.1 ≤ 2
    · have hle : r₀ ≤ z.1 / 2 := min_le_left _ _
      have hprod : 0 ≤ z.1 * (2 - z.1) := mul_nonneg ht.le (sub_nonneg.mpr hsmall)
      have hsqprod : 0 ≤ (z.1 / 2 - r₀) * (z.1 / 2 + r₀) :=
        mul_nonneg (sub_nonneg.mpr hle) (by positivity)
      dsimp [r₀]
      nlinarith
    · have hbig : 2 < z.1 := lt_of_not_ge hsmall
      have hle : r₀ ≤ 1 := min_le_right _ _
      have hsq : 0 ≤ r₀ * (1 - r₀) := mul_nonneg hr₀.le (sub_nonneg.mpr hle)
      dsimp [r₀]
      nlinarith
  let δ : ℝ := min (r₁ ^ 2 / 2) ((T - z.1) / 2)
  have hδnonneg : 0 ≤ δ := le_min (by positivity) (by linarith)
  have hδlt : δ < r₁ ^ 2 := by
    dsimp [δ]
    have hsq : 0 < r₁ ^ 2 := sq_pos_of_pos hr₁
    linarith [min_le_left (r₁ ^ 2 / 2) ((T - z.1) / 2)]
  have hδT : z.1 + δ ≤ T := by
    dsimp [δ]
    linarith [min_le_right (r₁ ^ 2 / 2) ((T - z.1) / 2)]
  have hδpos : z.1 < T → 0 < δ := by
    intro hzt
    dsimp [δ]
    apply lt_min
    · positivity
    · linarith
  let center : ℝ × Phase d :=
    (z.1 + δ, Phase.mk (z.2.q + δ • z.2.p) z.2.p)
  have hqcenter : center.2.q = z.2.q + δ • z.2.p := by
    simp [center, Phase.mk, Phase.q]
  have hpcenter : center.2.p = z.2.p := by
    simp [center, Phase.mk, Phase.p]
  let Fq : ℝ × Phase d → Pos d := fun y =>
    y.2.q - center.2.q - (y.1 - center.1) • center.2.p
  let Fp : ℝ × Phase d → Pos d := fun y => y.2.p - center.2.p
  let W : Set (ℝ × Phase d) := {y | center.1 - r₁ ^ 2 < y.1 ∧
    ‖Fq y‖ < r₁ ^ 3 ∧ ‖Fp y‖ < r₁}
  let V : Set (ℝ × Phase d) :=
    if z.1 = T then W else W ∩ {y | y.1 < center.1}
  have hqphase : Continuous (fun y : ℝ × Phase d => y.2.q) := by
    change Continuous (fun y : ℝ × Phase d => (WithLp.ofLp y.2).1)
    exact continuous_fst.comp
      ((WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d)).comp continuous_snd)
  have hpphase : Continuous (fun y : ℝ × Phase d => y.2.p) := by
    change Continuous (fun y : ℝ × Phase d => (WithLp.ofLp y.2).2)
    exact continuous_snd.comp
      ((WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d)).comp continuous_snd)
  have hFq : Continuous Fq := by
    dsimp [Fq]
    exact (hqphase.sub continuous_const).sub ((continuous_fst.sub continuous_const).smul
      continuous_const)
  have hFp : Continuous Fp := by dsimp [Fp]; exact hpphase.sub continuous_const
  have hWopen : IsOpen W := by
    change IsOpen ({y | center.1 - r₁ ^ 2 < y.1} ∩
      ({y | ‖Fq y‖ < r₁ ^ 3} ∩ {y | ‖Fp y‖ < r₁}))
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt (continuous_norm.comp hFq) continuous_const).inter
        (isOpen_lt (continuous_norm.comp hFp) continuous_const))
  have hVopen : IsOpen V := by
    by_cases hterm : z.1 = T
    · simpa [V, hterm] using hWopen
    · simpa [V, hterm] using
        hWopen.inter (isOpen_lt continuous_fst continuous_const)
  have htimeLow : center.1 - r₁ ^ 2 < z.1 := by
    dsimp [center]
    linarith
  have hdispQ : Fq z = 0 := by
    dsimp [Fq]
    rw [hqcenter, hpcenter]
    have htime : z.1 - center.1 = -δ := by dsimp [center]; ring
    rw [htime, neg_smul]
    simp [sub_eq_add_neg, Phase.q, Phase.p]
  have hdispP : Fp z = 0 := by simp [Fp, hpcenter]
  have hWz : z ∈ W := by
    refine ⟨htimeLow, ?_, ?_⟩
    · rw [hdispQ]
      exact norm_zero.trans_lt (pow_pos hr₁ 3)
    · rw [hdispP]
      exact norm_zero.trans_lt hr₁
  have hVz : z ∈ V := by
    by_cases hterm : z.1 = T
    · simpa [V, hterm] using hWz
    · have hupper : z.1 < center.1 := by
        dsimp [center]
        exact lt_add_of_pos_right _ (hδpos (lt_of_le_of_ne hTz hterm))
      simpa [V, hterm] using (show z ∈ W ∩ {y | y.1 < center.1} from ⟨hWz, hupper⟩)
  have hVsub : Ioc 0 T ×ˢ (Set.univ : Set (Phase d)) ∩ V ⊆
      GKEK.kineticCylinder r₁ hr₁ center := by
    intro y hy
    have hyW : y ∈ W := by
      by_cases hterm : z.1 = T
      · simpa [V, hterm] using hy.2
      · have hyV : y ∈ W ∩ {y | y.1 < center.1} := by
          simpa [V, hterm] using hy.2
        exact hyV.1
    have hyupper : y.1 ≤ center.1 := by
      by_cases hterm : z.1 = T
      · have hδzero : δ = 0 := le_antisymm (by
          calc
            δ ≤ (T - z.1) / 2 := min_le_right _ _
            _ = 0 := by rw [hterm]; ring) hδnonneg
        have hcenterT : center.1 = T := by simp [center, hδzero, hterm]
        exact le_trans hy.1.1.2 hcenterT.symm.le
      · have hyV : y ∈ W ∩ {y | y.1 < center.1} := by
          simpa [V, hterm] using hy.2
        exact hyV.2.le
    exact ⟨hyW.1, hyupper, hyW.2.1, hyW.2.2⟩
  have hcenterbottom : r₀ ^ 2 < center.1 := by
    dsimp [center]
    linarith [hr₀sq, hδnonneg]
  have hcenterT : center.1 ≤ T := by dsimp [center]; exact hδT
  obtain ⟨α, C, hα, hC, w, hw, hwae, hwholder⟩ :=
    pdeKineticEvolutionPositiveTimeHolder_localHolderAt hd U γ ε T hγ hε hLip
      f g κ u hdata G hstripPair hG hGmem hbounded r₀ r₁ hr₀ hr₁ hr center
      hcenterbottom hcenterT
  have hwae' : w =ᵐ[volume.restrict (Ioc 0 T ×ˢ (Set.univ : Set (Phase d)) ∩ V)]
      (fun y => u (spacetimeConfigurationReflection y).1
        (spacetimeConfigurationReflection y).2) :=
    ae_restrict_of_ae_restrict_of_subset hVsub hwae
  have hw' : ContinuousOn w (Ioc 0 T ×ˢ (Set.univ : Set (Phase d)) ∩ V) :=
    hw.mono hVsub
  refine ⟨α, C, hα, hC, V, hVopen, hVz, w, hw', hwae', ?_⟩
  intro y y' hy hy'
  exact hwholder y y' (hVsub hy) (hVsub hy')

private theorem pdeKineticEvolutionPositiveTimeHolderHolderOnCompactVarying
    {X : Type*} [MetricSpace X] {D S : Set X} (v : X → ℝ)
    (hS : IsCompact S) (hSD : S ⊆ D) (hv : ContinuousOn v D)
    (V : S → Set X) (hVopen : ∀ x, IsOpen (V x))
    (hVself : ∀ x : S, (x : X) ∈ V x)
    (α C : S → ℝ) (hα : ∀ x, 0 < α x) (hC : ∀ x, 0 < C x)
    (hVholder : ∀ x : S, ∀ y y', y ∈ S → y' ∈ S →
      y ∈ V x → y' ∈ V x → |v y - v y'| ≤ C x * dist y y' ^ α x) :
    ∃ α₀ C₀ : ℝ, 0 < α₀ ∧ 0 < C₀ ∧
      ∀ y y', y ∈ S → y' ∈ S → |v y - v y'| ≤ C₀ * dist y y' ^ α₀ := by
  classical
  by_cases hSn : S.Nonempty
  · obtain ⟨F, hFcover⟩ := hS.elim_finite_subcover V hVopen (by
      intro y hy
      exact Set.mem_iUnion.2 ⟨⟨y, hy⟩, hVself ⟨y, hy⟩⟩)
    have hFne : F.Nonempty := by
      by_contra hF
      have hFempty : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
      obtain ⟨x, hx⟩ := hSn
      have hxcover := hFcover hx
      simp [hFempty] at hxcover
    let α₀ : ℝ := F.inf' hFne α
    let C₀ : ℝ := F.sup' hFne C
    have hα₀ : 0 < α₀ := by
      rw [show α₀ = F.inf' hFne α by rfl, Finset.lt_inf'_iff]
      intro x hx
      exact hα x
    have hC₀ : 0 < C₀ := by
      obtain ⟨x, hx⟩ := hFne
      exact lt_of_lt_of_le (hC x) (Finset.le_sup' (s := F) (f := C) hx)
    have hαle (x : S) (hx : x ∈ F) : α₀ ≤ α x :=
      Finset.inf'_le (s := F) (f := α) hx
    have hCle (x : S) (hx : x ∈ F) : C x ≤ C₀ :=
      Finset.le_sup' (s := F) (f := C) hx
    let W : {x : S // x ∈ F} → Set X := fun i => V i.1
    have hWopen (i : {x : S // x ∈ F}) : IsOpen (W i) := hVopen i.1
    have hWcover : S ⊆ ⋃ i, W i := by
      intro y hy
      obtain ⟨i, hiF, hi⟩ := Set.mem_iUnion₂.mp (hFcover hy)
      exact Set.mem_iUnion.2 ⟨⟨i, hiF⟩, hi⟩
    obtain ⟨δ₀, hδ₀, hδcover₀⟩ := lebesgue_number_lemma_of_metric hS hWopen hWcover
    let δ : ℝ := min δ₀ 1
    have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
    have hδcover : ∀ y ∈ S, ∃ i, Metric.ball y δ ⊆ W i := by
      intro y hy
      obtain ⟨i, hi⟩ := hδcover₀ y hy
      refine ⟨i, ?_⟩
      intro z hz
      apply hi
      have hz' : dist z y < δ := by simpa [Metric.mem_ball] using hz
      exact Metric.mem_ball.mpr (lt_of_lt_of_le hz' (min_le_left δ₀ 1))
    obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (hv.mono hSD)
    let B' : ℝ := max B 0
    have hB' : 0 ≤ B' := le_max_right _ _
    let Ffar : ℝ := 2 * B' / δ ^ α₀
    have hδpow : 0 < δ ^ α₀ := Real.rpow_pos_of_pos hδ α₀
    refine ⟨α₀, max C₀ Ffar, hα₀, lt_of_lt_of_le hC₀ (le_max_left _ _), ?_⟩
    intro y y' hy hy'
    by_cases hclose : dist y y' < δ
    · obtain ⟨i, hi⟩ := hδcover y hy
      obtain ⟨x, hxF⟩ := i
      have hyV : y ∈ V x := hi (by simpa [Metric.mem_ball] using hδ)
      have hy'V : y' ∈ V x := hi (by simpa [Metric.mem_ball, dist_comm] using hclose)
      have hlocal := hVholder x y y' hy hy' hyV hy'V
      have hdist1 : dist y y' ≤ 1 := by
        exact le_of_lt (lt_of_lt_of_le hclose (min_le_right δ₀ 1))
      have hpow : dist y y' ^ α x ≤ dist y y' ^ α₀ :=
        Real.rpow_le_rpow_of_exponent_ge' (dist_nonneg) hdist1 hα₀.le (hαle x hxF)
      calc
        |v y - v y'| ≤ C x * dist y y' ^ α x := hlocal
        _ ≤ C₀ * dist y y' ^ α x :=
          mul_le_mul_of_nonneg_right (hCle x hxF) (Real.rpow_nonneg (dist_nonneg) _)
        _ ≤ C₀ * dist y y' ^ α₀ := mul_le_mul_of_nonneg_left hpow hC₀.le
        _ ≤ max C₀ Ffar * dist y y' ^ α₀ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (dist_nonneg) _)
    · have hdist : δ ≤ dist y y' := le_of_not_gt hclose
      have hpow : δ ^ α₀ ≤ dist y y' ^ α₀ := Real.rpow_le_rpow hδ.le hdist hα₀.le
      have hboundY : ‖v y‖ ≤ B' := (hB y hy).trans (le_max_left _ _)
      have hboundY' : ‖v y'‖ ≤ B' := (hB y' hy').trans (le_max_left _ _)
      have hdiff : |v y - v y'| ≤ 2 * B' := by
        calc
          |v y - v y'| ≤ |v y| + |v y'| := abs_sub _ _
          _ = ‖v y‖ + ‖v y'‖ := by rw [Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ B' + B' := add_le_add hboundY hboundY'
          _ = 2 * B' := by ring
      have hscaled : Ffar * δ ^ α₀ = 2 * B' := by
        dsimp [Ffar]
        field_simp
      calc
        |v y - v y'| ≤ 2 * B' := hdiff
        _ = Ffar * δ ^ α₀ := hscaled.symm
        _ ≤ Ffar * dist y y' ^ α₀ :=
          mul_le_mul_of_nonneg_left hpow (div_nonneg (mul_nonneg (by norm_num) hB') hδpow.le)
        _ ≤ max C₀ Ffar * dist y y' ^ α₀ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (dist_nonneg) _)
  · refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
    intro y y' hy hy'
    exact False.elim (hSn ⟨y, hy⟩)


private theorem pdeKineticEvolutionPositiveTimeHolder_compactHolderOfLocal
    {X : Type*} [MetricSpace X] {D S : Set X} (v : X → ℝ)
    (hS : IsCompact S) (hSD : S ⊆ D) (hv : ContinuousOn v D)
    (hlocal : ∀ x ∈ D, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∃ w : X → ℝ, ContinuousOn w (D ∩ V) ∧ EqOn v w (D ∩ V) ∧
        ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
          ∀ y y', y ∈ D ∩ V → y' ∈ D ∩ V →
            |w y - w y'| ≤ C * dist y y' ^ α) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
      ∀ y y', y ∈ S → y' ∈ S → |v y - v y'| ≤ C * dist y y' ^ α := by
  classical
  have hdata : ∀ x : S, ∃ V : Set X, IsOpen V ∧ (x : X) ∈ V ∧
      ∃ w : X → ℝ, ContinuousOn w (D ∩ V) ∧ EqOn v w (D ∩ V) ∧
        ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
          ∀ y y', y ∈ D ∩ V → y' ∈ D ∩ V →
            |w y - w y'| ≤ C * dist y y' ^ α := by
    intro x
    exact hlocal x.1 (hSD x.2)
  choose V hVopen hVself w hw hEqOn α C hα hC hwholder using hdata
  have hVholder : ∀ x : S, ∀ y y', y ∈ S → y' ∈ S →
      y ∈ V x → y' ∈ V x → |v y - v y'| ≤ C x * dist y y' ^ α x := by
    intro x y y' hy hy' hyV hy'V
    have hyEq := hEqOn x ⟨hSD hy, hyV⟩
    have hy'Eq := hEqOn x ⟨hSD hy', hy'V⟩
    rw [hyEq, hy'Eq]
    exact hwholder x y y' ⟨hSD hy, hyV⟩ ⟨hSD hy', hy'V⟩
  exact pdeKineticEvolutionPositiveTimeHolderHolderOnCompactVarying v hS hSD hv
    V hVopen hVself α C hα hC hVholder

private theorem pdeKineticEvolutionPositiveTimeHolder_aeOnCompactOfLocal
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {D S : Set X} (μ : Measure X)
    (hS : IsCompact S) (hSD : S ⊆ D) (u v : X → ℝ)
    (hlocal : ∀ x ∈ D, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      v =ᵐ[μ.restrict (D ∩ V)] u) :
    v =ᵐ[μ.restrict S] u := by
  classical
  obtain ⟨F, hFcover⟩ := hS.elim_finite_subcover
    (fun x : {x : X // x ∈ D} => Classical.choose (hlocal x.1 x.2))
    (fun x => (Classical.choose_spec (hlocal x.1 x.2)).1)
    (by
      intro y hy
      exact Set.mem_iUnion.2 ⟨⟨y, hSD hy⟩,
        (Classical.choose_spec (hlocal y (hSD hy))).2.1⟩)
  have hpatch (i : {x : {x : X // x ∈ D} // x ∈ F}) :
      v =ᵐ[μ.restrict (D ∩ Classical.choose (hlocal i.1.1 i.1.2))] u :=
    hlocal i.1.1 i.1.2 |>.choose_spec |>.2.2
  have hconditional (i : {x : {x : X // x ∈ D} // x ∈ F}) :
      ∀ᵐ y ∂μ.restrict S,
        y ∈ Classical.choose (hlocal i.1.1 i.1.2) → v y = u y := by
    have hsub : S ∩ Classical.choose (hlocal i.1.1 i.1.2) ⊆
        D ∩ Classical.choose (hlocal i.1.1 i.1.2) := by
      intro y hy
      exact ⟨hSD hy.1, hy.2⟩
    have hpatch' : v =ᵐ[μ.restrict
        (S ∩ Classical.choose (hlocal i.1.1 i.1.2))] u :=
      ae_restrict_of_ae_restrict_of_subset hsub (hpatch i)
    have hpatch'' : ∀ᵐ y ∂μ,
        y ∈ S ∩ Classical.choose (hlocal i.1.1 i.1.2) → v y = u y :=
      (ae_restrict_iff' (hS.measurableSet.inter
        (Classical.choose_spec (hlocal i.1.1 i.1.2)).1.measurableSet)).mp hpatch'
    rw [ae_restrict_iff' hS.measurableSet]
    filter_upwards [hpatch''] with y hy
    intro hyS hyV
    exact hy ⟨hyS, hyV⟩
  have hAll : ∀ᵐ y ∂μ.restrict S, ∀ i : {x : {x : X // x ∈ D} // x ∈ F},
      y ∈ Classical.choose (hlocal i.1.1 i.1.2) → v y = u y :=
    ae_all_iff.mpr hconditional
  filter_upwards [hAll, ae_restrict_mem hS.measurableSet] with y hAll hyS
  obtain ⟨i, hiF, hiV⟩ := Set.mem_iUnion₂.mp (hFcover hyS)
  exact hAll ⟨i, hiF⟩ hiV

private theorem pdeKineticEvolutionPositiveTimeHolder_representativeAndHolder
    {d : ℕ} (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (_hConf : QuadraticallyConfined U)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (hu : GKEK.IsKineticCauchySolution .forward U γ ε T f g κ u) :
    ∃ v : ℝ × Phase d → ℝ,
      ContinuousOn v (Ioc 0 T ×ˢ Set.univ) ∧
      (∀ S : Set (ℝ × Phase d), IsCompact S → S ⊆ Ioc 0 T ×ˢ Set.univ →
        v =ᵐ[volume.restrict S] Function.uncurry u) ∧
      ∀ a b, 0 < a → a < b → b ≤ T → ∀ K : Set (Phase d), IsCompact K →
        ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ z z',
          z.1 ∈ Icc a b → z'.1 ∈ Icc a b → z.2 ∈ K → z'.2 ∈ K →
          |v z - v z'| ≤ C * ‖z - z'‖ ^ α := by
  classical
  let D : Set (ℝ × Phase d) := Ioc 0 T ×ˢ (Set.univ : Set (Phase d))
  let O : Set (ℝ × Phase d) := Ioo 0 T ×ˢ (Set.univ : Set (Phase d))
  let R : ℝ × Phase d → ℝ × Phase d := spacetimeConfigurationReflection
  obtain ⟨G, hUmem, hGmem, hG⟩ := hu.graph
  have hstripPair : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ →
      tsupport ψ ⊆ Ioo 0 T ×ˢ (Set.univ : Set (Phase d)) →
      GKEK.OrdinaryParabolicTestPairing .forward O U γ ε (Function.uncurry u) ψ =
        ∫ z in O, (g z - κ z.2 * u z.1 z.2) * ψ z ∂(volume.prod volume) := by
    intro ψ hψ hψsupport
    exact pdeKineticEvolutionPositiveTimeHolder_ordinaryInteriorPairing
      U γ ε T hγ hε hT hLip hU0 f g κ u hu.data.2 hu.bounded hu.weak ψ hψ hψsupport
  have hDmeas : MeasurableSet D := measurableSet_Ioc.prod MeasurableSet.univ
  have hOinterior : O ⊆ interior D := by
    apply interior_maximal
    · intro z hz
      exact ⟨⟨hz.1.1, hz.1.2.le⟩, hz.2⟩
    · exact isOpen_Ioo.prod isOpen_univ
  have htimeClosure : Ioc 0 T ⊆ closure (Ioo 0 T) := by
    intro t ht
    rw [closure_Ioo (ne_of_lt hT)]
    exact ⟨ht.1.le, ht.2⟩
  have hDclosure : D ⊆ closure O := by
    intro z hz
    rw [closure_prod_eq]
    exact ⟨htimeClosure hz.1, by simp⟩
  have hDdense : D ⊆ closure (interior D) :=
    hDclosure.trans (closure_mono hOinterior)
  have hpatchR : ∀ z ∈ D, ∃ V : Set (ℝ × Phase d), IsOpen V ∧ z ∈ V ∧
      ∃ w : ℝ × Phase d → ℝ, ContinuousOn w (D ∩ V) ∧
        w =ᵐ[volume.restrict (D ∩ V)] (fun y => u (R y).1 (R y).2) ∧
        ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
          ∀ y y', y ∈ D ∩ V → y' ∈ D ∩ V →
            |w y - w y'| ≤ C * ‖y - y'‖ ^ α := by
    intro z hz
    rcases pdeKineticEvolutionPositiveTimeHolder_localPatch hd U γ ε T hγ hε hLip
      f g κ u hu.data.2 G hstripPair hG hGmem hu.bounded hz with
      ⟨α, C, hα, hC, V, hV, hzV, w, hw, hwae, hholder⟩
    exact ⟨V, hV, hzV, w, hw, hwae, α, C, hα, hC, hholder⟩
  obtain ⟨vR, hvR, hAElocalR, hlocalR⟩ :=
    pdeKineticEvolutionPositiveTimeHolderGlueOnDenseInterior
      (volume : Measure (ℝ × Phase d)) D hDmeas hDdense
      (fun z => u (R z).1 (R z).2) hpatchR
  have hRinD : ∀ z ∈ D, R z ∈ D := by
    intro z hz
    simpa [D, R, spacetimeConfigurationReflection] using hz
  have hRcont : Continuous R :=
    pdeKineticEvolutionPositiveTimeHolderSpacetimeReflectionContinuous d
  let v : ℝ × Phase d → ℝ := fun z => vR (R z)
  have hv : ContinuousOn v D := by
    exact hvR.comp hRcont.continuousOn hRinD
  have hRdist (z z' : ℝ × Phase d) : dist (R z) (R z') = dist z z' := by
    have hphase : dist (configurationReflection z.2) (configurationReflection z'.2) =
        dist z.2 z'.2 :=
      (pdeKineticEvolutionPositiveTimeHolderConfigurationReflectionLinIso d).isometry.dist_eq
        z.2 z'.2
    change dist (z.1, configurationReflection z.2)
      (z'.1, configurationReflection z'.2) = dist z z'
    rw [Prod.dist_eq, Prod.dist_eq, hphase]
  have hRnorm (z z' : ℝ × Phase d) : ‖R z - R z'‖ = ‖z - z'‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, hRdist]
  have hlocalAE := hAElocalR
  have hAEcompact : ∀ S : Set (ℝ × Phase d), IsCompact S → S ⊆ D →
      v =ᵐ[volume.restrict S] Function.uncurry u := by
    intro S hS hSD
    let SR := R '' S
    have hSRcompact : IsCompact SR := hS.image hRcont
    have hSRsubset : SR ⊆ D := by
      rintro y ⟨z, hz, rfl⟩
      exact hRinD z (hSD hz)
    have hRae := pdeKineticEvolutionPositiveTimeHolder_aeOnCompactOfLocal
      (volume : Measure (ℝ × Phase d)) hSRcompact hSRsubset
      (fun y => u (R y).1 (R y).2) vR hlocalAE
    have hpre : R ⁻¹' SR = S := by
      ext z
      constructor
      · rintro ⟨y, hy, hzy⟩
        have hzy' := congrArg R hzy
        have hzy'' : z = y := by
          simpa [R, pdeKineticEvolutionPositiveTimeHolderSpacetimeReflectionInvolutive]
            using hzy'.symm
        simpa [hzy''] using hy
      · intro hz
        exact ⟨z, hz, rfl⟩
    have hpres0 := pdeKineticEvolutionPositiveTimeHolderSpacetimeReflectionVolumePreserving d
    let equiv := pdeKineticEvolutionPositiveTimeHolderSpacetimeReflectionMeasurableEquiv d
    have hpres := hpres0.restrict_preimage_emb equiv.measurableEmbedding SR
    have hpres' : MeasurePreserving R (volume.restrict S) (volume.restrict SR) := by
      rw [← hpre]
      exact hpres
    have hRae' := hpres'.quasiMeasurePreserving.ae_eq_comp hRae
    have hRae'' : v =ᵐ[volume.restrict S] Function.uncurry u := by
      filter_upwards [hRae'] with z hz
      have hz' : vR (R z) = u (R (R z)).1 (R (R z)).2 := by
        simpa [Function.comp_def, R, spacetimeConfigurationReflection] using hz
      have hRinv : R (R z) = z := by
        simpa [R] using pdeKineticEvolutionPositiveTimeHolderSpacetimeReflectionInvolutive z
      rw [hRinv] at hz'
      change vR (R z) = u z.1 z.2
      exact hz'
    exact hRae''
  refine ⟨v, hv, hAEcompact, ?_⟩
  intro a b hab hab' hba K hK
  let S : Set (ℝ × Phase d) := Icc a b ×ˢ K
  let SR : Set (ℝ × Phase d) := R '' S
  have hScompact : IsCompact S := isCompact_Icc.prod hK
  have hSRcompact : IsCompact SR := hScompact.image hRcont
  have hSRsubset : SR ⊆ D := by
    rintro y ⟨z, hz, rfl⟩
    exact ⟨⟨lt_of_lt_of_le hab hz.1.1, hz.1.2.trans hba⟩, Set.mem_univ _⟩
  have hlocalCompact : ∀ x ∈ D, ∃ V : Set (ℝ × Phase d), IsOpen V ∧ x ∈ V ∧
      ∃ w : ℝ × Phase d → ℝ, ContinuousOn w (D ∩ V) ∧ EqOn vR w (D ∩ V) ∧
        ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
          ∀ y y', y ∈ D ∩ V → y' ∈ D ∩ V →
            |w y - w y'| ≤ C * dist y y' ^ α := by
    intro x hx
    rcases hlocalR x hx with ⟨V, hV, hxV, w, hw, hEq, _, α, C, hα, hC, hholder⟩
    exact ⟨V, hV, hxV, w, hw, hEq, α, C, hα, hC, hholder⟩
  obtain ⟨α, C, hα, hC, hholder⟩ :=
    pdeKineticEvolutionPositiveTimeHolder_compactHolderOfLocal
      vR hSRcompact hSRsubset hvR hlocalCompact
  refine ⟨α, C, hα, hC, ?_⟩
  intro z z' hz hz' hzK hz'K
  have hzS : (z.1, z.2) ∈ S := ⟨hz, hzK⟩
  have hz'S : (z'.1, z'.2) ∈ S := ⟨hz', hz'K⟩
  have hRz : R (z.1, z.2) ∈ SR := ⟨(z.1, z.2), hzS, rfl⟩
  have hRz' : R (z'.1, z'.2) ∈ SR := ⟨(z'.1, z'.2), hz'S, rfl⟩
  have hbound := hholder (R (z.1, z.2)) (R (z'.1, z'.2)) hRz hRz'
  have hphaseNorm : ‖configurationReflection z.2 - configurationReflection z'.2‖ =
      ‖z.2 - z'.2‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (pdeKineticEvolutionPositiveTimeHolderConfigurationReflectionLinIso d).isometry.dist_eq
      z.2 z'.2
  simpa [v, R, spacetimeConfigurationReflection, Prod.dist_eq, Prod.norm_def,
    dist_eq_norm, hphaseNorm] using hbound

private theorem pdeKineticEvolutionPositiveTimeHolder_squareIntegralTendstoToLp
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : ℕ → X → ℝ) (g : X → ℝ)
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (hsq : Tendsto (fun n => ∫ x, (f n x - g x) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  let F : ℕ → Lp ℝ 2 μ := fun n => (hf n).toLp (f n)
  let G : Lp ℝ 2 μ := hg.toLp g
  have hnormSq (n : ℕ) : ‖F n - G‖ ^ 2 = ∫ x, (f n x - g x) ^ 2 ∂μ := by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ), MeasureTheory.L2.inner_def]
    have hF : F n =ᵐ[μ] f n := by
      dsimp [F]
      exact MemLp.coeFn_toLp (hf n)
    have hpoint : (fun x => ⟪(F n - G) x, (F n - G) x⟫_ℝ) =ᵐ[μ]
        fun x => (f n x - g x) ^ 2 := by
      filter_upwards [Lp.coeFn_sub (F n) G, hF, MemLp.coeFn_toLp hg] with x hx hfx hgx
      rw [hx]
      change ⟪(F n x - G x), (F n x - G x)⟫_ℝ = (f n x - g x) ^ 2
      rw [hfx, hgx]
      simp
    rw [integral_congr_ae hpoint]
    simp
  have hnormsq : Tendsto (fun n => ‖F n - G‖ ^ 2) atTop (𝓝 0) := by
    simpa only [hnormSq] using hsq
  have hnorm : Tendsto (fun n => ‖F n - G‖) atTop (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hnormsq
    convert h using 1 <;> ext n <;> simp [norm_nonneg]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

private theorem pdeKineticEvolutionPositiveTimeHolder_volumeAbsolutelyContinuousOnCompact
    {d : ℕ} (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (K : Set (Phase d)) (hK : IsCompact K) :
    volume.restrict K ≪ (GKEK.gibbs U ε).restrict K := by
  have hKmeas : MeasurableSet K := hK.measurableSet
  obtain ⟨m, hm, hρ⟩ :=
    pdeKineticEvolutionPositiveTimeHolder_gibbsDensityLowerOnCompact
      U ε hε hLip K hK
  let c : ℝ≥0∞ := (ENNReal.ofReal m)⁻¹
  have hc : c ≠ (∞ : ℝ≥0∞) := by
    dsimp [c]
    exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hm).ne'
  let ρ : Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)
  have hpoint : (fun _ : Phase d => (1 : ℝ≥0∞)) ≤ᵐ[volume.restrict K]
      (fun x => c * ρ x) := by
    filter_upwards [ae_restrict_mem hKmeas] with x hx
    have hmr : ENNReal.ofReal m ≤ ENNReal.ofReal (GKEK.gibbsDensity U ε x) :=
      ENNReal.ofReal_le_ofReal (hρ x hx)
    dsimp [c, ρ]
    calc
      1 = ENNReal.ofReal m * (ENNReal.ofReal m)⁻¹ := by
        rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hm).ne'
          ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (GKEK.gibbsDensity U ε x) * (ENNReal.ofReal m)⁻¹ := by
        gcongr
      _ = (ENNReal.ofReal m)⁻¹ * ENNReal.ofReal (GKEK.gibbsDensity U ε x) := by
        rw [mul_comm]
  have hwith := withDensity_mono (μ := volume.restrict K) hpoint
  have hwith' : volume.restrict K ≤
      (volume.restrict K).withDensity (fun x => c * ρ x) := by
    simpa using hwith
  have hscale := withDensity_smul' (μ := volume.restrict K) c ρ hc
  rw [show (fun x => c * ρ x) = c • ρ by rfl, hscale] at hwith'
  have hrestrict : (volume.restrict K).withDensity ρ =
      (GKEK.gibbs U ε).restrict K := by
    dsimp [ρ, GKEK.gibbs, GKEK.gibbsDensity]
    rw [restrict_withDensity hKmeas]
  have hmeasure : volume.restrict K ≤ c • (GKEK.gibbs U ε).restrict K := by
    simpa [c, hrestrict] using hwith'
  exact Measure.absolutelyContinuous_of_le_smul hmeasure

private theorem pdeKineticEvolutionPositiveTimeHolder_volumeAbsolutelyContinuous
    {d : ℕ} (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) : volume ≪ GKEK.gibbs U ε := by
  classical
  let K : ℕ → Set (Phase d) := fun n => Metric.closedBall 0 (n : ℝ)
  have hspan : IsCountablySpanning (Set.range K) := by
    refine ⟨K, fun n => Set.mem_range_self n, ?_⟩
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact ⟨n, by
      change dist x 0 ≤ (n : ℝ)
      rw [dist_zero_right]
      exact_mod_cast hn.le⟩
  refine Measure.AbsolutelyContinuous.mk fun S hS hμS => ?_
  apply hspan.null_of_forall_restrict_null
    (fun A hA => by
      obtain ⟨n, rfl⟩ := hA
      exact (Metric.isClosed_closedBall.measurableSet : MeasurableSet (K n)))
    (fun A hA => by
      obtain ⟨n, rfl⟩ := hA
      have hrestrict : (GKEK.gibbs U ε).restrict (K n) S = 0 :=
        by
          change (GKEK.gibbs U ε).restrict (Metric.closedBall 0 (n : ℝ)) S = 0
          rw [Measure.restrict_apply hS]
          exact measure_mono_null Set.inter_subset_left hμS
      exact pdeKineticEvolutionPositiveTimeHolder_volumeAbsolutelyContinuousOnCompact
        U ε hε hLip (K n) (isCompact_closedBall 0 (n : ℝ)) hrestrict)

/-- The positive time Hölder step in the proof of Lemma (ca:lem:pde-kinetic-evolution). The Cauchy
solution has one continuous positive-time representative with locally uniform parabolic Hölder
bounds on every compact positive-time cylinder. -/
theorem pdeKineticEvolutionPositiveTimeHolder
    {d : ℕ} (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (hu : GKEK.IsKineticCauchySolution .forward U γ ε T f g κ u) :
    ∃ v : ℝ × Phase d → ℝ,
      ContinuousOn v (Ioc 0 T ×ˢ (Set.univ : Set (Phase d))) ∧
      (∀ t, 0 < t → t ≤ T → (fun x => v (t, x)) =ᵐ[volume] u t) ∧
      ∀ a b, 0 < a → a < b → b ≤ T → ∀ K : Set (Phase d), IsCompact K →
        ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ z z',
          z.1 ∈ Icc a b → z'.1 ∈ Icc a b → z.2 ∈ K → z'.2 ∈ K →
          |v z - v z'| ≤ C * ‖z - z'‖ ^ α := by
  obtain ⟨v, hv, hAEcompact, hholder⟩ :=
    pdeKineticEvolutionPositiveTimeHolder_representativeAndHolder
      hd U γ ε T hγ hε hT hLip hU0 hConf f g κ u hu
  have hvolAC := pdeKineticEvolutionPositiveTimeHolder_volumeAbsolutelyContinuous
    U ε hε hLip
  have hsliceIdentification : ∀ t, 0 < t → t ≤ T →
      (fun x => v (t, x)) =ᵐ[volume] u t := by
    intro t ht htT
    let a : ℝ := t / 2
    have ha : 0 < a := by dsimp [a]; linarith
    have hat : a < t := by dsimp [a]; linarith
    have htIcc : t ∈ Icc 0 T := ⟨le_of_lt ht, htT⟩
    have hAE : ∀ K : Set (Phase d), IsCompact K →
        v =ᵐ[volume.restrict (Icc a t ×ˢ K)] Function.uncurry u := by
      intro K hK
      apply hAEcompact
      · exact isCompact_Icc.prod hK
      · rintro ⟨s, x⟩ ⟨hs, hx⟩
        exact ⟨⟨lt_of_lt_of_le ha hs.1, hs.2.trans htT⟩, Set.mem_univ _⟩
    obtain ⟨s, hgood, hst⟩ :=
      pdeKineticHolderGoodSliceSequence a t hat u v hAE
    have hsIcc (n : ℕ) : s n ∈ Icc 0 T := by
      rcases (hgood n).1 with ⟨hsLower, hsUpper⟩
      exact ⟨le_of_lt (lt_trans ha hsLower), hsUpper.le.trans htT⟩
    have hsIoc (n : ℕ) : s n ∈ Ioc 0 T := by
      rcases (hgood n).1 with ⟨hsLower, hsUpper⟩
      exact ⟨lt_trans ha hsLower, hsUpper.le.trans htT⟩
    have hstWithin : Tendsto s atTop (𝓝[Icc 0 T] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨hst, Filter.Eventually.of_forall hsIcc⟩
    have hmem (n : ℕ) : MemLp (u (s n)) 2 (GKEK.gibbs U ε) :=
      hu.slice_L2 (s n) (hsIcc n)
    have hmem0 : MemLp (u t) 2 (GKEK.gibbs U ε) := hu.slice_L2 t htIcc
    have hsq : Tendsto
        (fun n => ∫ x, (u (s n) x - u t x) ^ 2 ∂GKEK.gibbs U ε)
        atTop (𝓝 0) := (hu.cont_L2 t htIcc).comp hstWithin
    have hLp : Tendsto (fun n => (hmem n).toLp (u (s n))) atTop
        (𝓝 (hmem0.toLp (u t))) :=
      pdeKineticEvolutionPositiveTimeHolder_squareIntegralTendstoToLp
        (GKEK.gibbs U ε) (fun n => u (s n)) (u t) hmem hmem0 hsq
    have hvx : ∀ᵐ x ∂volume, Tendsto (fun n => v (s n, x)) atTop (𝓝 (v (t, x))) := by
      have hcurve (x : Phase d) : ContinuousOn (fun r : ℝ => v (r, x)) (Ioc 0 T) := by
        have hmap : MapsTo (fun r : ℝ => (r, x)) (Ioc 0 T)
            (Ioc 0 T ×ˢ (Set.univ : Set (Phase d))) := by
          intro r hr
          exact ⟨hr, Set.mem_univ _⟩
        exact hv.comp (continuous_id.prodMk continuous_const).continuousOn hmap
      have hstIoc : Tendsto s atTop (𝓝[Ioc 0 T] t) :=
        tendsto_nhdsWithin_iff.mpr ⟨hst, Filter.Eventually.of_forall hsIoc⟩
      filter_upwards [] with x
      exact (hcurve x).continuousWithinAt ⟨ht, htT⟩ |>.tendsto.comp hstIoc
    exact aeEqOfLpTwoAndPointwiseLimits
      (GKEK.gibbs U ε) volume hvolAC (fun n x => u (s n) x)
      (fun n x => v (s n, x)) (u t) (fun x => v (t, x))
      hmem hmem0 hLp (fun n => (hgood n).2) hvx
  exact ⟨v, hv, hsliceIdentification, hholder⟩



end GKEK.Internal.Cauchy

end
