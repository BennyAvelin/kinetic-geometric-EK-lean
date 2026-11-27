/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Helper.Diffusive.Defs
public import GeometricKineticEK.Helper.Diffusive.CgPropGlobalGeometryLowPathCrossing
public import GeometricKineticEK.Helper.Diffusive.CgLemFixedComparison
public import GeometricKineticEK.Helper.Diffusive.CgEqTiltedTail
public import GeometricKineticEK.Helper.Std.StdAcWeightedCrossing

/-! # Projection lower bound for low paths -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped Topology

namespace GKEK.Internal.Diffusive

private theorem projectionLowerChartCoordMemIff {d : ℕ}
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (S : Set (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)))) (x : GKEK.Phase d) :
    x ∈ (fun c => z + P c) '' ((WithLp.toLp 2) '' S) ↔
      WithLp.ofLp (P.symm (x - z)) ∈ S := by
  constructor
  · rintro ⟨c, ⟨p, hp, rfl⟩, hxp⟩
    change z + P (WithLp.toLp 2 p) = x at hxp
    have hsub : x - z = P (WithLp.toLp 2 p) := by
      rw [← hxp]
      abel
    have hcoord : P.symm (x - z) = WithLp.toLp 2 p := by
      rw [hsub, P.symm_apply_apply]
    rw [hcoord]
    exact hp
  · intro hx
    refine ⟨WithLp.toLp 2 (WithLp.ofLp (P.symm (x - z))), ?_, ?_⟩
    · exact ⟨WithLp.ofLp (P.symm (x - z)), hx, rfl⟩
    · have hsub : x - z = P (WithLp.toLp 2 (WithLp.ofLp (P.symm (x - z)))) := by
        simp
      calc
        z + P (WithLp.toLp 2 (WithLp.ofLp (P.symm (x - z)))) = z + (x - z) := by
          rw [← hsub]
        _ = x := by abel

private noncomputable def projectionLowerFinOneIso :
    EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := {
    toFun := fun x => x 0
    invFun := fun r => EuclideanSpace.single 0 r
    left_inv := by
      intro x
      ext i
      fin_cases i
      simp [EuclideanSpace.single]
    right_inv := by intro r; simp
    map_add' := by intro x y; rfl
    map_smul' := by intro c x; rfl
  }
  norm_map' := by
    intro x
    rw [Real.norm_eq_abs, EuclideanSpace.norm_eq]
    change |x.ofLp 0| = √(∑ i : Fin 1, ‖x.ofLp i‖ ^ 2)
    rw [Fin.sum_univ_one]
    rw [Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
    simp

private theorem projectionLowerOmegaSmallAtZero (omegaMod : ℝ → ℝ)
    (hOmegaLimit : Tendsto (fun t : ℝ => omegaMod t / t)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) (δ : ℝ) (hδ : 0 < δ)
    (hzero : omegaMod 0 = 0) :
    ∃ tδ : ℝ, 0 < tδ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) tδ, |omegaMod t| ≤ δ * t := by
  have hnhds : Set.Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := by
    apply isOpen_Ioo.mem_nhds
    simp [hδ]
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), omegaMod t / t ∈ Set.Ioo (-δ) δ :=
    hOmegaLimit.eventually hnhds
  have hev' : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Set.Ioi 0 →
      omegaMod t / t ∈ Set.Ioo (-δ) δ :=
    (eventually_nhdsWithin_iff.mp hev)
  obtain ⟨a, ha, hnear⟩ := Metric.eventually_nhds_iff.mp hev'
  refine ⟨a / 2, by positivity, ?_⟩
  intro t ht
  rcases ht with ⟨ht0, htδ⟩
  by_cases htzero : t = 0
  · simp [htzero, hzero]
  have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htzero)
  have hta : t < a := lt_of_le_of_lt htδ (by linarith [ha])
  have hnearT := hnear (by simpa [Real.dist_eq, abs_of_nonneg ht0] using hta) htpos
  have hratio : |omegaMod t / t| < δ := abs_lt.mpr hnearT
  calc
    |omegaMod t| = |omegaMod t / t| * t := by
      rw [abs_div, abs_of_pos htpos]
      field_simp
    _ ≤ δ * t := mul_le_mul_of_nonneg_right hratio.le htpos.le

private theorem projectionLowerRealFixedComparison
    {rstar rtilde : ℝ} (I : Set ℝ) (g omegaMod : ℝ → ℝ)
    (hScale : 0 < rtilde ∧ 100 * rtilde < rstar)
    (hIopen : IsOpen I) (hIbounded : Bornology.IsBounded I)
    (hIconvex : Convex ℝ I) (hIzero : 0 ∈ I)
    (hgI : ∀ s ∈ I, g s < 4 * rtilde)
    (hProfiles : ConvexOn ℝ Set.univ g ∧ (∀ s, 0 ≤ g s) ∧ g 0 = 0)
    (hOmegaLimit : Tendsto (fun t : ℝ => omegaMod t / t)
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hOmegaMonotone : MonotoneOn omegaMod (Set.Icc (0 : ℝ) rstar))
    (hOmegaBound : ∀ t ∈ Set.Icc (0 : ℝ) (4 * rtilde),
      0 ≤ omegaMod t ∧ omegaMod t ≤ t / 8) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < GKEK.Internal.Diffusive.profileIntegral g I ε) ∧
      Tendsto
        (fun ε =>
          (∫ s in I, |Real.exp (-omegaMod (g s) / ε) - 1| *
            Real.exp (-g s / ε)) / GKEK.Internal.Diffusive.profileIntegral g I ε)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin 1)
  let iso := projectionLowerFinOneIso
  let K : Set E := iso ⁻¹' I
  let f : E → ℝ := fun x => g (iso x)
  have hrstar : 0 < rstar := by nlinarith [hScale.1, hScale.2]
  have h4r : 4 * rtilde < rstar := by nlinarith [hScale.1, hScale.2]
  have hgcontOn : ContinuousOn g Set.univ :=
    hProfiles.1.continuousOn isOpen_univ
  have hgcont : Continuous g := continuousOn_univ.mp hgcontOn
  have hIzero' : iso 0 ∈ I := by simpa using hIzero
  have hKopen : IsOpen K := hIopen.preimage iso.continuous
  have hKbounded : Bornology.IsBounded K := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hIbounded
    apply (Metric.isBounded_iff_subset_closedBall (0 : E)).2
    refine ⟨R, ?_⟩
    intro x hx
    have hxI : iso x ∈ I := hx
    have hxR := hR hxI
    rw [Metric.mem_closedBall, dist_zero_right] at hxR ⊢
    simpa [iso.norm_map] using hxR
  have hKconvex : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    change iso (a • x + b • y) ∈ I
    rw [map_add, map_smul, map_smul]
    exact hIconvex hx hy ha hb hab
  have hKzero : (0 : E) ∈ K := by
    change iso 0 ∈ I
    exact hIzero'
  have hfconvex : ConvexOn ℝ Set.univ f := by
    have h := hProfiles.1.comp_linearMap iso.toLinearMap
    change ConvexOn ℝ (iso.toLinearMap ⁻¹' Set.univ) (g ∘ iso.toLinearMap) at h
    simpa [f, E, Function.comp_def] using h
  have hfnonneg : ∀ x : E, 0 ≤ f x := fun x => hProfiles.2.1 (iso x)
  have hfzero : f 0 = 0 := by simp [f, hProfiles.2.2]
  let omegaClip : ℝ → ℝ := fun t => omegaMod (max 0 (min t rstar))
  have hclamp : Monotone (fun t : ℝ => max 0 (min t rstar)) := by
    intro a b hab
    exact max_le_max le_rfl (min_le_min_right rstar hab)
  have hclipRange (t : ℝ) : max 0 (min t rstar) ∈ Set.Icc (0 : ℝ) rstar := by
    constructor
    · exact le_max_left _ _
    · exact max_le_iff.mpr ⟨le_of_lt hrstar, min_le_right _ _⟩
  have hclipMono : Monotone omegaClip := by
    intro a b hab
    exact hOmegaMonotone (hclipRange a) (hclipRange b) (hclamp hab)
  have hclipMeas : Measurable omegaClip := hclipMono.measurable
  let R : E → ℝ := fun x => omegaClip (g (iso x))
  have hRmeas : Measurable R :=
    hclipMeas.comp (hgcont.measurable.comp iso.continuous.measurable)
  have hOmegaZero : omegaMod 0 = 0 := by
    have h := hOmegaBound 0 ⟨le_rfl, by nlinarith [hScale.1]⟩
    exact le_antisymm (by simpa using h.2) (by simpa using h.1)
  have hRbound : ∀ x ∈ K, |R x| ≤ f x / 8 := by
    intro x hx
    have hs : iso x ∈ I := hx
    have hgs0 := hProfiles.2.1 (iso x)
    have hgs4 : g (iso x) ≤ 4 * rtilde := (hgI (iso x) hs).le
    have hω := hOmegaBound (g (iso x)) ⟨hgs0, hgs4⟩
    have hgsr : g (iso x) < rstar := lt_of_le_of_lt hgs4 h4r
    have hclip : max 0 (min (g (iso x)) rstar) = g (iso x) := by
      simp [min_eq_left hgsr.le, max_eq_right hgs0]
    have hRval : R x = omegaMod (g (iso x)) := by
      simp [R, omegaClip, hclip]
    rw [hRval, abs_of_nonneg hω.1]
    simpa [f] using hω.2
  have hRsmall : ∀ δ, 0 < δ → ∃ tδ, 0 < tδ ∧
      ∀ x ∈ K, f x ≤ tδ → |R x| ≤ δ * f x := by
    intro δ hδ
    obtain ⟨tδ, htδ, hsmall⟩ :=
      projectionLowerOmegaSmallAtZero omegaMod hOmegaLimit δ hδ hOmegaZero
    refine ⟨tδ, htδ, ?_⟩
    intro x hx hfx
    have hs : iso x ∈ I := hx
    have hgs0 := hProfiles.2.1 (iso x)
    have hclipRange : g (iso x) ∈ Set.Icc (0 : ℝ) tδ := ⟨hgs0, hfx⟩
    have hsmall' := hsmall (g (iso x)) hclipRange
    have hgsr : g (iso x) < rstar := lt_of_le_of_lt
      (hgI (iso x) hs).le h4r
    have hclip : max 0 (min (g (iso x)) rstar) = g (iso x) := by
      simp [min_eq_left hgsr.le, max_eq_right hgs0]
    have hRval : R x = omegaMod (g (iso x)) := by
      simp [R, omegaClip, hclip]
    rw [hRval]
    simpa [f] using hsmall'
  have hVopen : IsOpen (Set.univ : Set E) := isOpen_univ
  have hVconvex : Convex ℝ (Set.univ : Set E) := convex_univ
  have hKclosure : closure K ⊆ (Set.univ : Set E) := subset_univ _
  have hcmp := GKEK.Internal.Diffusive.fixedComparison
    (N := 1) K Set.univ hKopen hKbounded hKconvex hKzero
    hVopen hKclosure hVconvex f hfconvex (fun x _ => hfnonneg x) hfzero
  have hRstrong : AEStronglyMeasurable R (volume.restrict K) :=
    hRmeas.aemeasurable.aestronglyMeasurable
  obtain ⟨c, ε₀, hc, hε₀, hmass, hcmp⟩ := hcmp
  specialize hcmp R hRstrong hRbound hRsmall
  have hZpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < (∫ x in K, Real.exp (-f x / ε)) := hcmp.1
  have hcmpLimit := hcmp.2
  let err : ℝ → ℝ := fun ε =>
    ∫ x in K, |Real.exp (-R x / ε) - 1| * Real.exp (-f x / ε)
  let errTwo : ℝ → ℝ := fun ε =>
    ∫ x in K,
      (Real.exp (-R x / ε) + (Real.exp (-R x / ε))⁻¹ - 2) *
        Real.exp (-f x / ε)
  have hZmap (ε : ℝ) :
      (∫ x in K, Real.exp (-f x / ε)) = GKEK.Internal.Diffusive.profileIntegral g I ε := by
    let hmp := iso.measurePreserving.restrict_preimage hIopen.measurableSet
    have hmap := hmp.integral_comp iso.toHomeomorph.measurableEmbedding
      (fun s : ℝ => Real.exp (-g s / ε))
    simpa [K, f, GKEK.Internal.Diffusive.profileIntegral] using hmap
  have hErrMap (ε : ℝ) :
      err ε = ∫ s in I,
        |Real.exp (-omegaMod (g s) / ε) - 1| * Real.exp (-g s / ε) := by
    have hmp := iso.measurePreserving.restrict_preimage hIopen.measurableSet
    have hmap := hmp.integral_comp iso.toHomeomorph.measurableEmbedding
      (fun s : ℝ => |Real.exp (-omegaMod (g s) / ε) - 1| * Real.exp (-g s / ε))
    have hclip (s : ℝ) (hs : s ∈ I) :
        omegaClip (g s) = omegaMod (g s) := by
      have hgs0 := hProfiles.2.1 s
      have hgs4 := (hgI s hs).le
      have hgsr : g s < rstar := lt_of_le_of_lt hgs4 h4r
      simp [omegaClip, min_eq_left hgsr.le, max_eq_right hgs0]
    have hKmeas : MeasurableSet K := hKopen.measurableSet
    have hcongr : err ε =
        ∫ x in K, |Real.exp (-omegaMod (g (iso x)) / ε) - 1| *
          Real.exp (-g (iso x) / ε) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hKmeas] with x hx
      have hs : iso x ∈ I := hx
      change |Real.exp (-omegaClip (g (iso x)) / ε) - 1| *
        Real.exp (-g (iso x) / ε) = _
      rw [show omegaClip (g (iso x)) = omegaMod (g (iso x)) from hclip _ hs]
    rw [hcongr]
    simpa [K, f] using hmap
  have hErrTwoNonneg (ε : ℝ) : 0 ≤ errTwo ε := by
    apply integral_nonneg
    intro x
    simp only [Pi.zero_apply]
    change 0 ≤
      (Real.exp (-R x / ε) + (Real.exp (-R x / ε))⁻¹ - 2) *
        Real.exp (-f x / ε)
    have hpos : 0 < Real.exp (-R x / ε) := Real.exp_pos _
    have hsq : 0 ≤ (Real.exp (-R x / ε) - 1) ^ 2 / Real.exp (-R x / ε) :=
      div_nonneg (sq_nonneg _) hpos.le
    have hident :
        Real.exp (-R x / ε) + (Real.exp (-R x / ε))⁻¹ - 2 =
          (Real.exp (-R x / ε) - 1) ^ 2 / Real.exp (-R x / ε) := by
      field_simp
      ring
    rw [hident]
    exact mul_nonneg hsq (Real.exp_nonneg _)
  have hErrNonneg (ε : ℝ) : 0 ≤ err ε := by
    apply integral_nonneg
    intro x
    simp only [Pi.zero_apply]
    positivity
  have hErrorRatio : Tendsto (fun ε => err ε /
      (∫ x in K, Real.exp (-f x / ε))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsum : Tendsto (fun ε =>
        err ε / (∫ x in K, Real.exp (-f x / ε)) +
          errTwo ε / (∫ x in K, Real.exp (-f x / ε)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [err, errTwo] using hcmpLimit
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) _ (𝓝 0)) hsum
    · filter_upwards [hZpos] with ε hZ
      exact div_nonneg (hErrNonneg ε) hZ.le
    · filter_upwards [hZpos] with ε hZ
      have hterm := div_nonneg (hErrTwoNonneg ε) hZ.le
      change err ε / (∫ x in K, Real.exp (-f x / ε)) ≤
        (err ε / (∫ x in K, Real.exp (-f x / ε))) +
          errTwo ε / (∫ x in K, Real.exp (-f x / ε))
      linarith
  have hErrorRatioReal : Tendsto
      (fun ε =>
        (∫ s in I, |Real.exp (-omegaMod (g s) / ε) - 1| *
          Real.exp (-g s / ε)) / GKEK.Internal.Diffusive.profileIntegral g I ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    convert hErrorRatio using 1
    · funext ε
      rw [hErrMap ε, hZmap ε]
  constructor
  · filter_upwards [hZpos] with ε hε
    simpa [hZmap ε] using hε
  · exact hErrorRatioReal

set_option maxHeartbeats 400000 in
-- The tail truncation comparison uses nested integral estimates and needs this local budget.
private theorem projectionLowerCentralProfileLimit
    {rstar rtilde : ℝ} (I : Set ℝ) (g omegaMod : ℝ → ℝ)
    (hScale : 0 < rtilde ∧ 100 * rtilde < rstar)
    (hIopen : IsOpen I) (hIbounded : Bornology.IsBounded I)
    (hIconvex : Convex ℝ I) (hIzero : 0 ∈ I)
    (hcoreI : ∀ s, g s < rtilde / 8 → s ∈ I)
    (hgI : ∀ s ∈ I, g s < 4 * rtilde)
    (hProfiles : ConvexOn ℝ Set.univ g ∧ (∀ s, 0 ≤ g s) ∧ g 0 = 0)
    (hOmegaLimit : Tendsto (fun t : ℝ => omegaMod t / t)
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hOmegaMonotone : MonotoneOn omegaMod (Set.Icc (0 : ℝ) rstar))
    (hOmegaBound : ∀ t ∈ Set.Icc (0 : ℝ) (4 * rtilde),
      0 ≤ omegaMod t ∧ omegaMod t ≤ t / 8) :
    Tendsto
      (fun ε => (∫ s in {s | g s < rtilde / 8},
        Real.exp (-(g s + omegaMod (g s)) / ε)) /
          GKEK.Internal.Diffusive.profileIntegral g I ε)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  classical
  let E := EuclideanSpace ℝ (Fin 1)
  let iso := projectionLowerFinOneIso
  let K : Set E := iso ⁻¹' I
  let f : E → ℝ := fun x => g (iso x)
  have hrstar : 0 < rstar := by nlinarith [hScale.1, hScale.2]
  have h4r : 4 * rtilde < rstar := by nlinarith [hScale.1, hScale.2]
  have hgcontOn : ContinuousOn g Set.univ :=
    hProfiles.1.continuousOn isOpen_univ
  have hgcont : Continuous g := continuousOn_univ.mp hgcontOn
  have hKopen : IsOpen K := hIopen.preimage iso.continuous
  have hKzero : (0 : E) ∈ K := by
    change iso 0 ∈ I
    simpa using hIzero
  have hKconvex : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    change iso (a • x + b • y) ∈ I
    rw [map_add, map_smul, map_smul]
    exact hIconvex hx hy ha hb hab
  have hKbounded : Bornology.IsBounded K := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hIbounded
    apply (Metric.isBounded_iff_subset_closedBall (0 : E)).2
    refine ⟨R, ?_⟩
    intro x hx
    have hxR := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at hxR ⊢
    simpa [iso.norm_map] using hxR
  have hfconvex : ConvexOn ℝ Set.univ f := by
    have h := hProfiles.1.comp_linearMap iso.toLinearMap
    change ConvexOn ℝ (iso.toLinearMap ⁻¹' Set.univ) (g ∘ iso.toLinearMap) at h
    simpa [f, E, Function.comp_def] using h
  have hfnonneg : ∀ x : E, 0 ≤ f x := fun x => hProfiles.2.1 (iso x)
  have hfzero : f 0 = 0 := by simp [f, hProfiles.2.2]
  have hcmp := projectionLowerRealFixedComparison I g omegaMod hScale hIopen
    hIbounded hIconvex hIzero hgI hProfiles hOmegaLimit hOmegaMonotone hOmegaBound
  rcases hcmp with ⟨hZpos, hError⟩
  have hZmap (ε : ℝ) :
      (∫ x in K, Real.exp (-f x / ε)) =
        GKEK.Internal.Diffusive.profileIntegral g I ε := by
    let hmp := iso.measurePreserving.restrict_preimage hIopen.measurableSet
    have hmap := hmp.integral_comp iso.toHomeomorph.measurableEmbedding
      (fun s : ℝ => Real.exp (-g s / ε))
    simpa [K, f, GKEK.Internal.Diffusive.profileIntegral] using hmap
  let coreS : Set ℝ := {s | g s < rtilde / 8}
  let core : Set E := {x ∈ K | f x < rtilde / 8}
  have hcoreOpen : IsOpen core := by
    exact hKopen.inter (isOpen_lt (hgcont.comp iso.continuous) continuous_const)
  have hcoreMeas : MeasurableSet core := hcoreOpen.measurableSet
  have hcoreSopen : IsOpen coreS := by
    exact isOpen_lt hgcont continuous_const
  have hcoreSubK : core ⊆ K := fun _ hx => hx.1
  have hcoreEq : core = iso ⁻¹' coreS := by
    ext x
    constructor
    · rintro ⟨hxK, hxf⟩
      exact hxf
    · intro hx
      refine ⟨?_, hx⟩
      exact hcoreI (iso x) hx
  have hcoreMap (ε : ℝ) :
      (∫ x in core, Real.exp (-(f x + omegaMod (f x)) / ε)) =
        ∫ s in coreS, Real.exp (-(g s + omegaMod (g s)) / ε) := by
    have hmp := iso.measurePreserving.restrict_preimage hcoreSopen.measurableSet
    have hmap := hmp.integral_comp iso.toHomeomorph.measurableEmbedding
      (fun s : ℝ => Real.exp (-(g s + omegaMod (g s)) / ε))
    have hset : core = iso ⁻¹' coreS := hcoreEq
    simpa [hset, f] using hmap
  have hOmegaNonnegOnK : ∀ x ∈ K, 0 ≤ omegaMod (f x) := by
    intro x hx
    have hs : iso x ∈ I := hx
    have h0 := hProfiles.2.1 (iso x)
    have h4 := (hgI (iso x) hs).le
    exact (hOmegaBound (g (iso x)) ⟨h0, h4⟩).1
  have hOmegaZero : omegaMod 0 = 0 := by
    have h := hOmegaBound 0 ⟨le_rfl, by nlinarith [hScale.1]⟩
    exact le_antisymm (by simpa using h.2) (by simpa using h.1)
  have hclipRange (t : ℝ) : max 0 (min t rstar) ∈ Set.Icc (0 : ℝ) rstar := by
    constructor
    · exact le_max_left _ _
    · exact max_le (le_of_lt hrstar) (min_le_right _ _)
  have hclipMono : Monotone (fun t : ℝ => max 0 (min t rstar)) := by
    intro a b hab
    exact max_le_max le_rfl (min_le_min_right rstar hab)
  let omegaClip : ℝ → ℝ := fun t => omegaMod (max 0 (min t rstar))
  have hOmegaClipMono : Monotone omegaClip := by
    intro a b hab
    exact hOmegaMonotone (hclipRange a) (hclipRange b) (hclipMono hab)
  have hOmegaClipMeas : Measurable omegaClip := hOmegaClipMono.measurable
  have hOmegaClipNonneg : ∀ t, 0 ≤ omegaClip t := by
    intro t
    have harg := hOmegaMonotone ⟨le_rfl, le_of_lt hrstar⟩ (hclipRange t)
      (le_max_left 0 (min t rstar))
    simpa [hOmegaZero] using harg
  have hclipEqK : ∀ x ∈ K, max 0 (min (f x) rstar) = f x := by
    intro x hx
    have h0 : 0 ≤ f x := hfnonneg x
    have h4 : f x < 4 * rtilde := hgI (iso x) hx
    have hlt : f x < rstar := lt_trans h4 h4r
    simp [min_eq_left hlt.le, max_eq_right h0]
  have hfcont : Continuous f := hgcont.comp iso.continuous
  have hOmegaFmeas : Measurable (fun x : E => omegaClip (f x)) :=
    hOmegaClipMeas.comp hfcont.measurable
  have hOmegaFnonneg : ∀ x ∈ K, 0 ≤ omegaClip (f x) :=
    fun x _ => hOmegaClipNonneg _
  let base (ε : ℝ) (x : E) := Real.exp (-f x / ε)
  let pert (ε : ℝ) (x : E) := Real.exp (-(f x + omegaClip (f x)) / ε)
  let errE (ε : ℝ) (x : E) :=
    |Real.exp (-omegaClip (f x) / ε) - 1| * Real.exp (-f x / ε)
  have hbaseMeas (ε : ℝ) : Measurable (base ε) := by
    apply Real.measurable_exp.comp
    exact (hfcont.neg.div_const ε).measurable
  have hpertMeas (ε : ℝ) : Measurable (pert ε) := by
    apply Real.measurable_exp.comp
    exact ((hfcont.measurable.add hOmegaFmeas).neg.div_const ε)
  have herrMeas (ε : ℝ) : Measurable (errE ε) := by
    apply (measurable_abs.comp ?_).mul (hbaseMeas ε)
    exact (Real.measurable_exp.comp (hOmegaFmeas.neg.div_const ε)).sub measurable_const
  have hbaseInt (ε : ℝ) (hZ : 0 < GKEK.Internal.Diffusive.profileIntegral g I ε) :
      IntegrableOn (base ε) K volume := by
    apply Integrable.of_integral_ne_zero
    have hne : (∫ x in K, base ε x) ≠ 0 := by
      rw [show (∫ x in K, base ε x) =
        GKEK.Internal.Diffusive.profileIntegral g I ε by
          simpa [base] using hZmap ε]
      exact ne_of_gt hZ
    simpa [base] using hne
  have hpertLeBase (ε : ℝ) (hε : 0 < ε) (x : E) (hx : x ∈ K) :
      0 ≤ pert ε x ∧ pert ε x ≤ base ε x := by
    have hω := hOmegaFnonneg x hx
    have harg : -(f x + omegaClip (f x)) / ε ≤ -f x / ε := by
      apply (div_le_div_iff_of_pos_right hε).2
      nlinarith
    exact ⟨Real.exp_nonneg _, Real.exp_le_exp.mpr harg⟩
  have hpertLeBaseGlobal (ε : ℝ) (hε : 0 < ε) (x : E) :
      0 ≤ pert ε x ∧ pert ε x ≤ base ε x := by
    have hω := hOmegaClipNonneg (f x)
    have harg : -(f x + omegaClip (f x)) / ε ≤ -f x / ε := by
      apply (div_le_div_iff_of_pos_right hε).2
      nlinarith
    exact ⟨Real.exp_nonneg _, Real.exp_le_exp.mpr harg⟩
  have herrLeBase (ε : ℝ) (hε : 0 < ε) (x : E) (hx : x ∈ K) :
      0 ≤ errE ε x ∧ errE ε x ≤ base ε x := by
    have hω := hOmegaFnonneg x hx
    have hθ : 0 ≤ Real.exp (-omegaClip (f x) / ε) ∧
        Real.exp (-omegaClip (f x) / ε) ≤ 1 := by
      constructor
      · exact Real.exp_nonneg _
      · apply Real.exp_le_one_iff.mpr
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hε.le
    have habs : |Real.exp (-omegaClip (f x) / ε) - 1| =
        1 - Real.exp (-omegaClip (f x) / ε) := by
      rw [abs_of_nonpos]
      · ring
      · linarith [hθ.2]
    constructor
    · positivity
    · change |Real.exp (-omegaClip (f x) / ε) - 1| *
        Real.exp (-f x / ε) ≤ Real.exp (-f x / ε)
      rw [habs]
      exact mul_le_of_le_one_left (Real.exp_nonneg _) (by linarith [hθ.1])
  have hErrMapE (ε : ℝ) :
      (∫ x in K, errE ε x) =
        ∫ s in I, |Real.exp (-omegaMod (g s) / ε) - 1| *
          Real.exp (-g s / ε) := by
    let hmp := iso.measurePreserving.restrict_preimage hIopen.measurableSet
    have hmap := hmp.integral_comp iso.toHomeomorph.measurableEmbedding
      (fun s : ℝ => |Real.exp (-omegaMod (g s) / ε) - 1| * Real.exp (-g s / ε))
    have hKmeas : MeasurableSet K := hKopen.measurableSet
    have hcongr : errE ε =ᵐ[volume.restrict K]
        (fun x : E => |Real.exp (-omegaMod (g (iso x)) / ε) - 1| *
          Real.exp (-g (iso x) / ε)) := by
      filter_upwards [ae_restrict_mem hKmeas] with x hx
      have hclip := hclipEqK x hx
      change |Real.exp (-omegaClip (f x) / ε) - 1| * Real.exp (-f x / ε) = _
      rw [show omegaClip (f x) = omegaMod (f x) by simp [omegaClip, hclip]]
    calc
      (∫ x in K, errE ε x) =
          ∫ x in K, |Real.exp (-omegaMod (g (iso x)) / ε) - 1| *
            Real.exp (-g (iso x) / ε) := integral_congr_ae hcongr
      _ = _ := by simpa [K] using hmap
  have hErrorRatioE : Tendsto
      (fun ε => (∫ x in K, errE ε x) / (∫ x in K, base ε x))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    convert hError using 1
    funext ε
    rw [hErrMapE ε, hZmap ε]
  let tailSoft : Set E := {x ∈ K | rtilde / 16 < f x}
  let tailHard : Set E := K \ core
  have htailSoftSubK : tailSoft ⊆ K := fun _ hx => hx.1
  have htailHardSubK : tailHard ⊆ K := fun _ hx => hx.1
  have htailHardSubSoft : tailHard ⊆ tailSoft := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    have hnot : ¬ f x < rtilde / 8 := by
      intro h
      exact hx.2 ⟨hx.1, h⟩
    linarith [hnot]
  have hExpZero : Tendsto (fun ε : ℝ => Real.exp (-(rtilde / 64) * ε⁻¹))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hinv : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
      tendsto_inv_nhdsGT_zero
    have harg : Tendsto (fun ε : ℝ => -(rtilde / 64) * ε⁻¹)
        (𝓝[>] (0 : ℝ)) atBot := by
      apply (tendsto_const_mul_atBot_of_neg (by
        have hpos : 0 < rtilde / 64 := div_pos hScale.1 (by norm_num)
        linarith)).2
      exact hinv
    exact Real.tendsto_exp_atBot.comp harg
  have htailLimit : Tendsto
      (fun ε : ℝ => (4 : ℝ) * Real.exp (-(rtilde / 64) * ε⁻¹))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hExpZero)
  have hfconvexK : ConvexOn ℝ K f := by
    refine ⟨hKconvex, ?_⟩
    intro x hx y hy a b ha hb hab
    exact hfconvex.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  let ZK : ℝ → ℝ := fun ε => ∫ x in K, base ε x
  let corePert : ℝ → ℝ := fun ε => ∫ x in core, pert ε x
  let coreBase : ℝ → ℝ := fun ε => ∫ x in core, base ε x
  let coreErr : ℝ → ℝ := fun ε => ∫ x in core, errE ε x
  let tailBase : ℝ → ℝ := fun ε => ∫ x in tailHard, base ε x
  let softBase : ℝ → ℝ := fun ε => ∫ x in tailSoft, base ε x
  let errRatio : ℝ → ℝ := fun ε => (∫ x in K, errE ε x) / ZK ε
  let tailRatio : ℝ → ℝ := fun ε => tailBase ε / ZK ε
  have hprofilePos (ε : ℝ) (hZ : 0 < ZK ε) :
      0 < GKEK.Internal.Diffusive.profileIntegral g I ε := by
    rw [← hZmap ε]
    simpa [ZK, base] using hZ
  have htailSoftOpen : IsOpen tailSoft :=
    hKopen.inter (isOpen_lt continuous_const hfcont)
  have htailSoftMeas : MeasurableSet tailSoft := htailSoftOpen.measurableSet
  have htailHardMeas : MeasurableSet tailHard :=
    (hKopen.measurableSet.diff hcoreMeas)
  have hZKpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ZK ε := by
    filter_upwards [hZpos] with ε hε
    simpa [ZK, base, hZmap ε] using hε
  have htailBound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 ≤ tailRatio ε ∧ tailRatio ε ≤ (4 : ℝ) * Real.exp (-(rtilde / 64) * ε⁻¹) := by
    filter_upwards [self_mem_nhdsWithin, hZKpos] with ε hε hZ
    have hbaseK := hbaseInt ε (hprofilePos ε hZ)
    have hbaseSoft : IntegrableOn (base ε) tailSoft volume :=
      hbaseK.mono_set htailSoftSubK
    have hsoftNonneg : 0 ≤ᵐ[volume.restrict tailSoft] base ε := by
      filter_upwards [ae_restrict_mem htailSoftMeas] with x hx
      exact Real.exp_nonneg _
    have hcompTail : tailBase ε ≤ softBase ε := by
      apply setIntegral_mono_set hbaseSoft hsoftNonneg
      exact Filter.Eventually.of_forall (fun x hx => htailHardSubSoft hx)
    have htail := tiltedTail (N := 1) K hKopen hKconvex hKzero f hfconvexK
      (fun x _ => hfnonneg x) hfzero ε (by simpa using hε)
      (by simpa [ZK, base] using hZ)
      0 (by norm_num) (rtilde / 16) (div_pos hScale.1 (by norm_num))
    have htailEstimate : softBase ε / ZK ε ≤
        (4 : ℝ) * Real.exp (-(rtilde / 64) * ε⁻¹) := by
      have hfirst := htail.1
      have hsecond := htail.2
      have harg : -(rtilde / 16) / (4 * ε) = -(rtilde / 64) * ε⁻¹ := by
        have hεpos : 0 < ε := by simpa using hε
        field_simp [ne_of_gt hεpos]
        ring
      calc
        softBase ε / ZK ε ≤
            Real.exp (-(rtilde / 16) / (4 * ε)) *
              (∫ x in K, Real.exp (-(1 / 4 : ℝ) * f x / ε)) / ZK ε := by
          simpa [softBase, tailSoft, ZK, base, harg] using hfirst
        _ ≤ (4 : ℝ) * Real.exp (-(rtilde / 16) / (4 * ε)) := by
          simpa [harg] using hsecond
        _ = (4 : ℝ) * Real.exp (-(rtilde / 64) * ε⁻¹) := by rw [harg]
    have htailNonneg : 0 ≤ tailBase ε := by
      apply integral_nonneg
      intro x
      exact Real.exp_nonneg _
    constructor
    · exact div_nonneg htailNonneg hZ.le
    · exact (div_le_div_iff_of_pos_right hZ).2 hcompTail |>.trans htailEstimate
  have htailRatioLimit : Tendsto tailRatio (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) _ (𝓝 0)) htailLimit
    · filter_upwards [hZKpos] with ε hZ
      exact div_nonneg (integral_nonneg (fun x => Real.exp_nonneg _)) hZ.le
    · filter_upwards [htailBound] with ε hε
      exact hε.2
  have hErrFullInt (ε : ℝ) (hε : 0 < ε) (hZ : 0 < ZK ε) :
      IntegrableOn (errE ε) K volume := by
    have hfull := hbaseInt ε (hprofilePos ε hZ)
    have herrFull : IntegrableOn (errE ε) K volume := by
      apply hfull.mono' (herrMeas ε).aestronglyMeasurable
      filter_upwards [ae_restrict_mem hKopen.measurableSet] with x hx
      have h := herrLeBase ε hε x hx
      simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
    exact herrFull
  have hErrCoreInt (ε : ℝ) (hε : 0 < ε) (hZ : 0 < ZK ε) :
      IntegrableOn (errE ε) core volume :=
    (hErrFullInt ε hε hZ).mono_set hcoreSubK
  have hPertCoreInt (ε : ℝ) (hε : 0 < ε) (hZ : 0 < ZK ε) :
      IntegrableOn (pert ε) core volume := by
    have hfull := hbaseInt ε (hprofilePos ε hZ)
    have hpFull : IntegrableOn (pert ε) K volume := by
      apply hfull.mono' (hpertMeas ε).aestronglyMeasurable
      filter_upwards [ae_restrict_mem hKopen.measurableSet] with x hx
      have h := hpertLeBase ε hε x hx
      simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
    exact hpFull.mono_set hcoreSubK
  have hBaseCoreInt (ε : ℝ) (hZ : 0 < ZK ε) :
      IntegrableOn (base ε) core volume :=
    (hbaseInt ε (hprofilePos ε hZ)).mono_set hcoreSubK
  have hBaseTailInt (ε : ℝ) (hZ : 0 < ZK ε) :
      IntegrableOn (base ε) tailHard volume :=
    (hbaseInt ε (hprofilePos ε hZ)).mono_set htailHardSubK
  have hBaseSoftInt (ε : ℝ) (hZ : 0 < ZK ε) :
      IntegrableOn (base ε) tailSoft volume :=
    (hbaseInt ε (hprofilePos ε hZ)).mono_set htailSoftSubK
  have hBaseSplit (ε : ℝ) (hZ : 0 < ZK ε) :
      coreBase ε + tailBase ε = ZK ε := by
    have hmuCore : (volume.restrict K).restrict core = volume.restrict core := by
      rw [Measure.restrict_restrict hcoreMeas]
      congr 1
      ext x
      simp only [Set.mem_inter_iff]
      constructor
      · intro hx
        exact hx.1
      · intro hx
        exact ⟨hx, hcoreSubK hx⟩
    have hmuTail : (volume.restrict K).restrict coreᶜ =
        volume.restrict (K \ core) := by
      rw [Measure.restrict_restrict hcoreMeas.compl]
      congr 1
      ext x
      simp [Set.mem_sdiff, and_comm]
    have hsplit := integral_add_compl (μ := volume.restrict K)
      (s := core) hcoreMeas (hbaseInt ε (hprofilePos ε hZ))
    change (∫ x, base ε x ∂((volume.restrict K).restrict core)) +
        ∫ x, base ε x ∂((volume.restrict K).restrict coreᶜ) =
          ∫ x, base ε x ∂(volume.restrict K) at hsplit
    rw [hmuCore, hmuTail] at hsplit
    simpa [coreBase, tailBase, ZK, tailHard] using hsplit
  have hPertPlusErr (ε : ℝ) (hε : 0 < ε) (x : E) (hx : x ∈ K) :
      pert ε x + errE ε x = base ε x := by
    have hω := hOmegaFnonneg x hx
    have hθ : 0 ≤ Real.exp (-omegaClip (f x) / ε) ∧
        Real.exp (-omegaClip (f x) / ε) ≤ 1 := by
      constructor
      · exact Real.exp_nonneg _
      · apply Real.exp_le_one_iff.mpr
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hε.le
    have habs : |Real.exp (-omegaClip (f x) / ε) - 1| =
        1 - Real.exp (-omegaClip (f x) / ε) := by
      rw [abs_of_nonpos]
      · ring
      · linarith [hθ.2]
    have harg : -(f x + omegaClip (f x)) / ε =
        (-f x / ε) + (-omegaClip (f x) / ε) := by ring
    simp only [pert, base, errE, harg, Real.exp_add, habs]
    ring
  have hCorePertPlusErr (ε : ℝ) (hε : 0 < ε) (hZ : 0 < ZK ε) :
      corePert ε + coreErr ε = coreBase ε := by
    have hpoint : ∀ x ∈ core, pert ε x + errE ε x = base ε x := by
      intro x hx
      exact hPertPlusErr ε hε x hx.1
    have hcongr := setIntegral_congr_ae (μ := volume) hcoreMeas
      (Filter.Eventually.of_forall fun x hx => hpoint x hx)
    have hp := hPertCoreInt ε hε hZ
    have he := hErrCoreInt ε hε hZ
    rw [integral_add hp he] at hcongr
    simpa [corePert, coreErr, coreBase] using hcongr
  have hCorePertMap (ε : ℝ) :
      corePert ε = ∫ s in coreS, Real.exp (-(g s + omegaMod (g s)) / ε) := by
    have hcongr : (∫ x in core, pert ε x) =
        ∫ x in core, Real.exp (-(f x + omegaMod (f x)) / ε) := by
      apply setIntegral_congr_ae hcoreMeas
      filter_upwards with x
      intro hx
      have hclip := hclipEqK x (hcoreSubK hx)
      change Real.exp (-(f x + omegaClip (f x)) / ε) = _
      rw [show omegaClip (f x) = omegaMod (f x) by simp [omegaClip, hclip]]
    calc
      corePert ε = ∫ x in core, pert ε x := rfl
      _ = ∫ x in core, Real.exp (-(f x + omegaMod (f x)) / ε) := hcongr
      _ = ∫ s in coreS, Real.exp (-(g s + omegaMod (g s)) / ε) := hcoreMap ε
  have hBounds : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      1 - errRatio ε - tailRatio ε ≤ corePert ε / ZK ε ∧
        corePert ε / ZK ε ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, hZKpos, htailBound] with ε hε hZ htail
    have hε' : 0 < ε := by simpa using hε
    have hE := hErrCoreInt ε hε' hZ
    have hP := hPertCoreInt ε hε' hZ
    have hB := hBaseCoreInt ε hZ
    have hT := hBaseTailInt ε hZ
    have hSoft := hBaseSoftInt ε hZ
    have hBsplit := hBaseSplit ε hZ
    have hPsum := hCorePertPlusErr ε hε' hZ
    have htailCompare : tailBase ε ≤ softBase ε := by
      apply setIntegral_mono_set hSoft
      · filter_upwards [ae_restrict_mem htailSoftMeas] with x hx
        exact Real.exp_nonneg _
      · exact Filter.Eventually.of_forall (fun x hx => htailHardSubSoft hx)
    have hcoreErrLE : coreErr ε ≤ ∫ x in K, errE ε x := by
      apply setIntegral_mono_set (hErrFullInt ε hε' hZ)
      · filter_upwards [ae_restrict_mem hKopen.measurableSet] with x hx
        exact (herrLeBase ε hε' x hx).1
      · exact Filter.Eventually.of_forall (fun x hx => hcoreSubK hx)
    have hcorePLE : corePert ε ≤ coreBase ε := by
      apply setIntegral_mono_ae hP hB
      exact Filter.Eventually.of_forall (fun x => (hpertLeBaseGlobal ε hε' x).2)
    have hcoreBaseLE : coreBase ε ≤ ZK ε := by
      apply setIntegral_mono_set (hbaseInt ε (hprofilePos ε hZ))
      · filter_upwards [ae_restrict_mem hKopen.measurableSet] with x hx
        exact Real.exp_nonneg _
      · exact Filter.Eventually.of_forall (fun x hx => hcoreSubK hx)
    have hsum : corePert ε + coreErr ε + tailBase ε = ZK ε := by
      calc
        corePert ε + coreErr ε + tailBase ε = coreBase ε + tailBase ε := by
          rw [hPsum]
        _ = ZK ε := hBsplit
    have hlowerNumer : ZK ε - (∫ x in K, errE ε x) - softBase ε ≤ corePert ε := by
      linarith
    have hratioLower : 1 - errRatio ε - tailRatio ε ≤ corePert ε / ZK ε := by
      rw [le_div_iff₀ hZ]
      dsimp [errRatio, tailRatio, ZK] at *
      field_simp [ne_of_gt hZ]
      nlinarith [hlowerNumer]
    have hratioUpper : corePert ε / ZK ε ≤ 1 := by
      rw [div_le_iff₀ hZ]
      simpa only [one_mul] using hcorePLE.trans hcoreBaseLE
    exact ⟨hratioLower, hratioUpper⟩
  have herrTailLimit : Tendsto (fun ε => errRatio ε + tailRatio ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hErrorRatioE.add htailRatioLimit
    simpa [errRatio, ZK, base] using h
  have hratio : Tendsto (fun ε => corePert ε / ZK ε)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hlowLimit : Tendsto (fun ε => 1 - (errRatio ε + tailRatio ε))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub herrTailLimit)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      hlowLimit
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) _ (𝓝 1))
    · filter_upwards [hBounds] with ε h
      convert h.1 using 1
      ring
    · filter_upwards [hBounds] with ε h
      exact h.2
  have hfunEq :
      (fun ε => (∫ s in coreS, Real.exp (-(g s + omegaMod (g s)) / ε)) /
        GKEK.Internal.Diffusive.profileIntegral g I ε) =
      (fun ε => corePert ε / ZK ε) := by
    funext ε
    calc
      (∫ s in coreS, Real.exp (-(g s + omegaMod (g s)) / ε)) /
          GKEK.Internal.Diffusive.profileIntegral g I ε =
        corePert ε / GKEK.Internal.Diffusive.profileIntegral g I ε := by
          rw [← hCorePertMap ε]
      _ = corePert ε / ZK ε := by
        congr 1
        simpa [ZK, base] using (hZmap ε).symm
  rw [hfunEq]
  exact hratio

set_option maxHeartbeats 400000 in
-- The projection argument combines the crossing estimate with the chart-speed comparison.
/-- The projection lower step in the proof of Proposition (cg:prop:global-geometry): every low
connecting path pays at least the tilted longitudinal profile mass, and that mass is asymptotic to
the full profile integral. -/
theorem globalProjectionLower {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hStanding : GKEK.Standing U qa qb)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (z : GKEK.Phase d) (N A B : Set (GKEK.Phase d))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ) (I : Set ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (phi₀ : ℝ → ℝ) (scMinus scPlus : ℝ)
    (Hstar rstar ε : ℝ) (hε : 0 < ε)
    (sigma : ℝ → GKEK.Phase d) (rtilde : ℝ)
    (hScale : 0 < rtilde ∧ 100 * rtilde < rstar)
    (hProfiles : ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ G ∧
      (∀ s, 0 ≤ g s) ∧ (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0 ∧
      Bornology.IsBounded {s | g s < 4 * rtilde} ∧
      Bornology.IsBounded {y | G y < rtilde})
    (hAccess : GKEK.Internal.Diffusive.AccessGeometry U z P g G rtilde Hstar I Y N A B
      phi₀ scMinus scPlus)
    (hSplit : ∀ s y, s ∈ I → y ∈ Y →
      GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) ≥
        Hstar - g s - omegaMod (g s))
    (hLateral : ∀ s y, g s ≤ rtilde / 8 → G y = rtilde →
      GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) ≥ Hstar + 47 * rtilde / 64)
    (hOmegaLimit : Tendsto (fun t : ℝ => omegaMod t / t)
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hOmegaMonotone : MonotoneOn omegaMod (Set.Icc (0 : ℝ) rstar))
    (hOmegaBound : ∀ t ∈ Set.Icc (0 : ℝ) (4 * rtilde),
      0 ≤ omegaMod t ∧ omegaMod t ≤ t / 8)
    (hPath : AbsolutelyContinuousOnInterval sigma 0 1 ∧ sigma 0 ∈ A ∧ sigma 1 ∈ B)
    (hLow : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      GKEK.ham U (sigma t) < Hstar + rtilde / 4) :
    (∫ t in Set.Icc (0 : ℝ) 1,
      Real.exp (GKEK.ham U (sigma t) / ε) * ‖P.symm (deriv sigma t)‖) ≥
      Real.exp (Hstar / ε) *
        (∫ s in {s | g s < rtilde / 8},
          Real.exp (-(g s + omegaMod (g s)) / ε)) ∧
      Tendsto
        (fun ε => (∫ s in {s | g s < rtilde / 8},
          Real.exp (-(g s + omegaMod (g s)) / ε)) /
            GKEK.Internal.Diffusive.profileIntegral g I ε)
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  classical
  rcases hProfiles with ⟨hgConv, hGConv, hgNonneg, hGNonneg, hgZero, hGZero,
    hgBound, hGBound⟩
  have hAccess' := hAccess
  rcases hAccess with ⟨tMinus, sMinus, sPlus, tPlus, _, _, _, _, _, hIEnds,
    hIcut, hYcut, hScCut, hN, hPhiSmooth, hPhiRange, hPhiLeft, hPhiRight,
    hPhiStrict, hPhiZero, _, _, _, hTail⟩
  have hIopen : IsOpen I := by
    rw [hIEnds]
    exact isOpen_Ioo
  have hIbounded : Bornology.IsBounded I := by
    rw [hIcut]
    exact hgBound
  have hIconvex : Convex ℝ I := by
    rw [hIEnds]
    exact (convex_Ioo sMinus sPlus : Convex ℝ (Set.Ioo sMinus sPlus))
  have hIzero : (0 : ℝ) ∈ I := by
    rw [hIcut]
    simp only [Set.mem_ofPred_eq, hgZero]
    positivity
  have hcoreI : ∀ s, g s < rtilde / 8 → s ∈ I := by
    intro s hs
    rw [hIcut]
    simp only [Set.mem_ofPred_eq]
    nlinarith [hScale.1, hs]
  have hgI : ∀ s ∈ I, g s < 4 * rtilde := by
    intro s hs
    rw [hIcut] at hs
    exact hs
  have hprofiles1 : ConvexOn ℝ Set.univ g ∧ (∀ s, 0 ≤ g s) ∧ g 0 = 0 :=
    ⟨hgConv, hgNonneg, hgZero⟩
  have hmassLimit := projectionLowerCentralProfileLimit I g omegaMod hScale
    hIopen hIbounded hIconvex hIzero hcoreI hgI hprofiles1
    hOmegaLimit hOmegaMonotone hOmegaBound
  let L : GKEK.Chart (2 * d - 1) →L[ℝ] ℝ :=
    WithLp.fstL 2 ℝ ℝ (EuclideanSpace ℝ (Fin (2 * d - 1)))
  let T : GKEK.Phase d →L[ℝ] ℝ := L.comp P.symm.toContinuousLinearMap
  let scalar : ℝ → ℝ := fun t => T (sigma t - z)
  have hcoordScalar (t : ℝ) :
      scalar t = (WithLp.ofLp (P.symm (sigma t - z))).1 := by
    simp [scalar, T, L, WithLp.fstL]
  let chartCoords : ℝ → ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) :=
    fun t => WithLp.ofLp (P.symm (sigma t - z))
  have hchartRecon (t : ℝ) :
      sigma t = z + P (WithLp.toLp 2 (chartCoords t)) := by
    have hsub : sigma t - z = P (WithLp.toLp 2 (chartCoords t)) := by
      simp [chartCoords]
    calc
      sigma t = z + (sigma t - z) := by abel
      _ = z + P (WithLp.toLp 2 (chartCoords t)) := by rw [hsub]
  have hcontPath : ContinuousOn sigma (Set.Icc (0 : ℝ) 1) := by
    simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hPath.1.continuousOn
  have hcross := GKEK.Internal.Diffusive.globalLowPathCrossing U hStanding.lip z P
    g G I Y N A B phi₀ scMinus scPlus rstar Hstar sigma rtilde hScale hAccess'
    ⟨hgConv, hGConv, hgNonneg, hGNonneg, hgZero, hGZero⟩
    ⟨hcontPath, hPath.2.1, hPath.2.2⟩ hLateral hLow
  rcases hcross with ⟨t0, t1, ht0, ht1, ht01, hFace0, hFace1, hInterior⟩
  have hfaceCoord0 :=
    (projectionLowerChartCoordMemIff z P ({scMinus} ×ˢ closure Y) (sigma t0)).mp hFace0
  have hfaceCoord1 :=
    (projectionLowerChartCoordMemIff z P ({scPlus} ×ˢ closure Y) (sigma t1)).mp hFace1
  have hscalar0 : scalar t0 = scMinus := by
    calc
      scalar t0 = (chartCoords t0).1 := by
        simp [scalar, T, L, chartCoords, WithLp.fstL]
      _ = scMinus := by
        have hmap := P.symm.map_sub (sigma t0) z
        have hfirst := congrArg (fun c : GKEK.Chart (2 * d - 1) => c.ofLp.1) hmap
        have hface : (P.symm (sigma t0)).ofLp.1 - (P.symm z).ofLp.1 = scMinus := by
          simpa using hfaceCoord0.1
        calc
          (chartCoords t0).1 =
              (P.symm (sigma t0 - z)).ofLp.1 := rfl
          _ = (P.symm (sigma t0)).ofLp.1 - (P.symm z).ofLp.1 := hfirst
          _ = scMinus := hface
  have hscalar1 : scalar t1 = scPlus := by
    calc
      scalar t1 = (chartCoords t1).1 := by
        simp [scalar, T, L, chartCoords, WithLp.fstL]
      _ = scPlus := by
        have hmap := P.symm.map_sub (sigma t1) z
        have hfirst := congrArg (fun c : GKEK.Chart (2 * d - 1) => c.ofLp.1) hmap
        have hface : (P.symm (sigma t1)).ofLp.1 - (P.symm z).ofLp.1 = scPlus := by
          simpa using hfaceCoord1.1
        calc
          (chartCoords t1).1 =
              (P.symm (sigma t1 - z)).ofLp.1 := rfl
          _ = (P.symm (sigma t1)).ofLp.1 - (P.symm z).ofLp.1 := hfirst
          _ = scPlus := hface
  let coreS : Set ℝ := {s | g s < rtilde / 8}
  have hcoordInterior (t : ℝ) (ht : t ∈ Set.Ioo t0 t1) :
      chartCoords t ∈ coreS ×ˢ Y := by
    apply (projectionLowerChartCoordMemIff z P (coreS ×ˢ Y) (sigma t)).1
    exact hInterior t ht
  have hscalarInterior (t : ℝ) (ht : t ∈ Set.Ioo t0 t1) :
      scalar t ∈ coreS := by
    have hc := (hcoordInterior t ht).1
    simpa [coreS, chartCoords, hcoordScalar] using hc
  have htransverseInterior (t : ℝ) (ht : t ∈ Set.Ioo t0 t1) :
      (chartCoords t).2 ∈ Y := (hcoordInterior t ht).2
  have hzeroCore : (0 : ℝ) ∈ coreS := by
    dsimp [coreS]
    rw [hgZero]
    positivity
  have hzeroSc : (0 : ℝ) ∈ Set.Ioo scMinus scPlus := by
    rw [← hScCut]
    exact hzeroCore
  have hsc : scMinus ≤ scPlus := hzeroSc.1.le.trans hzeroSc.2.le
  have hOmegaZero : omegaMod 0 = 0 := by
    have h := hOmegaBound 0 ⟨le_rfl, by nlinarith [hScale.1]⟩
    exact le_antisymm (by simpa using h.2) (by simpa using h.1)
  have hrstar : 0 < rstar := by nlinarith [hScale.1, hScale.2]
  have hclipRange (t : ℝ) : max 0 (min t rstar) ∈ Set.Icc (0 : ℝ) rstar := by
    constructor
    · exact le_max_left _ _
    · exact max_le (le_of_lt hrstar) (min_le_right _ _)
  have hclipMono : Monotone (fun t : ℝ => max 0 (min t rstar)) := by
    intro a b hab
    exact max_le_max le_rfl (min_le_min_right rstar hab)
  let omegaClip : ℝ → ℝ := fun t => omegaMod (max 0 (min t rstar))
  have hOmegaClipMono : Monotone omegaClip := by
    intro a b hab
    exact hOmegaMonotone (hclipRange a) (hclipRange b) (hclipMono hab)
  have hOmegaClipMeas : Measurable omegaClip := hOmegaClipMono.measurable
  have hOmegaClipNonneg : ∀ t, 0 ≤ omegaClip t := by
    intro t
    have harg := hOmegaMonotone ⟨le_rfl, le_of_lt hrstar⟩ (hclipRange t)
      (le_max_left 0 (min t rstar))
    simpa [hOmegaZero] using harg
  let weight : ℝ → ℝ := fun s =>
    Real.exp (-(g s + omegaClip (g s)) / ε)
  have hgContOn : ContinuousOn g Set.univ := hgConv.continuousOn isOpen_univ
  have hgCont : Continuous g := continuousOn_univ.mp hgContOn
  have hweightMeas : Measurable weight := by
    apply Real.measurable_exp.comp
    exact (hgCont.measurable.add (hOmegaClipMeas.comp hgCont.measurable)).neg.div_const ε
  have hweightBounds (s : ℝ) : 0 < weight s ∧ weight s ≤ 1 := by
    have harg : -(g s + omegaClip (g s)) / ε ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [hgNonneg s, hOmegaClipNonneg (g s)]) hε.le
    exact ⟨Real.exp_pos _, (Real.exp_le_one_iff.mpr harg)⟩
  have hweightCore (s : ℝ) (hs : s ∈ coreS) :
      weight s = Real.exp (-(g s + omegaMod (g s)) / ε) := by
    have hgs0 := hgNonneg s
    change g s < rtilde / 8 at hs
    have hgslt : g s < rstar := lt_of_lt_of_le hs (by nlinarith [hScale.1, hScale.2])
    have hclip : max 0 (min (g s) rstar) = g s := by
      simp [min_eq_left hgslt.le, max_eq_right hgs0]
    simp [weight, omegaClip, hclip]
  have hscAC : AbsolutelyContinuousOnInterval scalar t0 t1 := by
    have hSigmaSeg : AbsolutelyContinuousOnInterval sigma t0 t1 := by
      apply hPath.1.mono
      rw [uIcc_of_le ht01.le, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Icc_subset_Icc ht0.1 ht1.2
    have hTsig : AbsolutelyContinuousOnInterval (fun t => T (sigma t)) t0 t1 :=
      T.lipschitzWith.comp_absolutelyContinuousOnInterval hSigmaSeg
    have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => T z) t0 t1 :=
      (LipschitzWith.const (T z)).lipschitzOnWith.absolutelyContinuousOnInterval
    have h := hTsig.sub hconst
    have heq : scalar = (fun t => T (sigma t)) - fun _ : ℝ => T z := by
      funext t
      simp [scalar, map_sub]
    rw [heq]
    exact h
  have hDiff : ∀ᵐ t ∂volume, t ∈ Set.uIcc t0 t1 → DifferentiableAt ℝ sigma t :=
    hPath.1.mono (by
      rw [uIcc_of_le ht01.le, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Icc_subset_Icc ht0.1 ht1.2) |>.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  have hIooMeas : MeasurableSet (Set.Ioo t0 t1) := measurableSet_Ioo
  have hderivEqIoo : ∀ᵐ t ∂volume.restrict (Set.Ioo t0 t1),
      deriv scalar t = T (deriv sigma t) := by
    rw [ae_restrict_iff' hIooMeas]
    filter_upwards [hDiff] with t hdt
    intro ht
    have hdt' := hdt (by
      rw [uIcc_of_le ht01.le]
      exact ⟨ht.1.le, ht.2.le⟩)
    have hsub := hdt'.hasDerivAt.sub_const z
    have hscalar := T.hasFDerivAt.comp_hasDerivAt t hsub
    have hvalue := hscalar.deriv
    simpa [scalar, Function.comp_def] using hvalue
  have hTbound (v : GKEK.Phase d) : |T v| ≤ ‖P.symm v‖ := by
    calc
      |T v| = ‖(P.symm v).fst‖ := by simp [T, L, WithLp.fstL, Real.norm_eq_abs]
      _ ≤ ‖P.symm v‖ := WithLp.norm_fst_le ℝ (P.symm v)
  have hderivBoundIoo : ∀ᵐ t ∂volume.restrict (Set.Ioo t0 t1),
      |deriv scalar t| ≤ ‖P.symm (deriv sigma t)‖ := by
    filter_upwards [hderivEqIoo] with t hderiv
    rw [hderiv]
    exact hTbound (deriv sigma t)
  let lowerSpeed : ℝ → ℝ := fun t => weight (scalar t) * |deriv scalar t|
  let fullWeight : ℝ → ℝ := fun t => Real.exp (GKEK.ham U (sigma t) / ε)
  let fullIntegrand : ℝ → ℝ := fun t => fullWeight t * ‖P.symm (deriv sigma t)‖
  let lowerIntegrand : ℝ → ℝ := fun t => Real.exp (Hstar / ε) * lowerSpeed t
  have hWeightCross := GKEK.Internal.Std.acWeightedCrossing ht01.le scalar hscAC
    hscalar0 hscalar1 hsc weight hweightMeas.aemeasurable
    (fun s _ => (hweightBounds s).1.le)
    ⟨1, fun s _ => abs_le.mpr ⟨by linarith [(hweightBounds s).1], (hweightBounds s).2⟩⟩
  have hlowSpeedIcc : IntegrableOn lowerSpeed (Set.Icc t0 t1) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht01.le).mp hWeightCross.1
  have hlowIntegrable : IntegrableOn lowerIntegrand (Set.Ioo t0 t1) volume := by
    have hlowIoo := hlowSpeedIcc.mono_set (Ioo_subset_Icc_self)
    change IntegrableOn (fun t => Real.exp (Hstar / ε) * lowerSpeed t)
      (Set.Ioo t0 t1) volume
    exact hlowIoo.const_mul (Real.exp (Hstar / ε))
  have hUcont : Continuous U := hStanding.lip.continuous
  have hqCont : Continuous (fun x : GKEK.Phase d => x.q) := by
    let Q : GKEK.Phase d →L[ℝ] GKEK.Pos d := WithLp.fstL 2 ℝ _ _
    change Continuous (fun x => Q x)
    exact Q.continuous
  have hpCont : Continuous (fun x : GKEK.Phase d => x.p) := by
    let Q : GKEK.Phase d →L[ℝ] GKEK.Pos d := WithLp.sndL 2 ℝ _ _
    change Continuous (fun x => Q x)
    exact Q.continuous
  have hkinCont : Continuous (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) := by
    exact (continuous_norm.comp hpCont).pow 2 |>.div_const 2
  have hhamCont : Continuous (GKEK.ham U) := by
    change Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    exact (hUcont.comp hqCont).add hkinCont
  have hsigmaCont : ContinuousOn sigma (Set.Icc (0 : ℝ) 1) := hcontPath
  have hhamPathCont : ContinuousOn (fun t => GKEK.ham U (sigma t))
      (Set.Icc (0 : ℝ) 1) := by
    exact hhamCont.continuousOn.comp hsigmaCont (by intro t ht; exact Set.mem_univ _)
  have hExpCont : ContinuousOn fullWeight (Set.Icc (0 : ℝ) 1) := by
    change ContinuousOn (fun t => Real.exp (GKEK.ham U (sigma t) / ε))
      (Set.Icc (0 : ℝ) 1)
    exact Real.continuous_exp.continuousOn.comp (hhamPathCont.div_const ε)
      (by intro t ht; exact Set.mem_univ _)
  have hderivIcc : IntegrableOn (deriv sigma) (Set.Icc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
      hPath.1.intervalIntegrable_deriv_of_finiteDimensional
  have hchartDeriv : IntegrableOn (fun t => P.symm (deriv sigma t))
      (Set.Icc (0 : ℝ) 1) volume :=
    P.symm.toContinuousLinearMap.integrable_comp hderivIcc
  have hspeedIcc : IntegrableOn (fun t => ‖P.symm (deriv sigma t)‖)
      (Set.Icc (0 : ℝ) 1) volume := hchartDeriv.norm
  have hfullIntegrable : IntegrableOn fullIntegrand (Set.Icc (0 : ℝ) 1) volume := by
    have hmul := hspeedIcc.mul_continuousOn hExpCont isCompact_Icc
    simpa [fullIntegrand, fullWeight, mul_comm] using hmul
  have hIooSubset : Set.Ioo t0 t1 ⊆ Set.Icc (0 : ℝ) 1 := by
    intro t ht
    exact ⟨le_trans ht0.1 ht.1.le, le_trans ht.2.le ht1.2⟩
  have hfullIoo : IntegrableOn fullIntegrand (Set.Ioo t0 t1) volume :=
    hfullIntegrable.mono_set hIooSubset
  have hscalarIooNonneg : ∀ t ∈ Set.Ioo t0 t1, 0 ≤ lowerIntegrand t := by
    intro t ht
    exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))
  have hpointAE : lowerIntegrand ≤ᵐ[volume.restrict (Set.Ioo t0 t1)] fullIntegrand := by
    filter_upwards [ae_restrict_mem hIooMeas, hderivEqIoo] with t ht hderiv
    have hcoords := hcoordInterior t ht
    have hsCore : scalar t ∈ coreS := by
      have hc := hcoords.1
      simpa [coreS, chartCoords, hcoordScalar] using hc
    have hys : (chartCoords t).2 ∈ Y := hcoords.2
    have hsI : scalar t ∈ I := hcoreI (scalar t) hsCore
    have hhamLower : GKEK.ham U (sigma t) ≥
        Hstar - g (scalar t) - omegaMod (g (scalar t)) := by
      rw [hchartRecon t]
      exact hSplit (scalar t) (chartCoords t).2 hsI hys
    have hclipWeight := hweightCore (scalar t) hsCore
    have hexpWeight : Real.exp (Hstar / ε) * weight (scalar t) =
        Real.exp ((Hstar - g (scalar t) - omegaMod (g (scalar t))) / ε) := by
      rw [hclipWeight, ← Real.exp_add]
      congr 1
      ring
    have hexpLower : Real.exp (Hstar / ε) * weight (scalar t) ≤
        Real.exp (GKEK.ham U (sigma t) / ε) := by
      rw [hexpWeight]
      apply Real.exp_le_exp.mpr
      exact (div_le_div_iff_of_pos_right hε).2 hhamLower
    have hderivSpeed := hTbound (deriv sigma t)
    rw [← hderiv] at hderivSpeed
    change Real.exp (Hstar / ε) *
        (weight (scalar t) * |deriv scalar t|) ≤
      Real.exp (GKEK.ham U (sigma t) / ε) * ‖P.symm (deriv sigma t)‖
    calc
      _ ≤ Real.exp (Hstar / ε) *
          (weight (scalar t) * ‖P.symm (deriv sigma t)‖) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hderivSpeed (Real.exp_nonneg _))
          (Real.exp_nonneg _)
      _ = (Real.exp (Hstar / ε) * weight (scalar t)) *
          ‖P.symm (deriv sigma t)‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hexpLower (norm_nonneg _)
  have hIooCompare :
      (∫ t in Set.Ioo t0 t1, lowerIntegrand t) ≤
        ∫ t in Set.Ioo t0 t1, fullIntegrand t := by
    exact integral_mono_ae hlowIntegrable hfullIoo hpointAE
  have hfullIccGeIoo :
      (∫ t in Set.Icc (0 : ℝ) 1, fullIntegrand t) ≥
        ∫ t in Set.Ioo t0 t1, fullIntegrand t := by
    apply setIntegral_mono_set hfullIntegrable
    · filter_upwards [ae_restrict_mem isCompact_Icc.measurableSet] with t ht
      exact mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
    · exact Filter.Eventually.of_forall fun t ht => hIooSubset ht
  have hcentralIntegral :
      (∫ s in coreS, weight s) =
        ∫ s in coreS, Real.exp (-(g s + omegaMod (g s)) / ε) := by
    apply setIntegral_congr_ae (μ := volume) (isOpen_lt hgCont continuous_const).measurableSet
    filter_upwards with s hs
    exact hweightCore s hs
  have hcrossLower := hWeightCross.2
  rw [intervalIntegral.integral_of_le ht01.le,
    integral_Ioc_eq_integral_Ioo] at hcrossLower
  rw [intervalIntegral.integral_of_le hsc,
    integral_Ioc_eq_integral_Ioo] at hcrossLower
  rw [← hScCut, hcentralIntegral] at hcrossLower
  have hscaledCross : Real.exp (Hstar / ε) *
      (∫ t in Set.Ioo t0 t1, lowerSpeed t) ≥
        Real.exp (Hstar / ε) *
          (∫ s in coreS, Real.exp (-(g s + omegaMod (g s)) / ε)) :=
    mul_le_mul_of_nonneg_left hcrossLower (Real.exp_nonneg _)
  have hlowerIntegral :
      (∫ t in Set.Ioo t0 t1, lowerIntegrand t) =
        Real.exp (Hstar / ε) * (∫ t in Set.Ioo t0 t1, lowerSpeed t) := by
    simp [lowerIntegrand, lowerSpeed, integral_const_mul]
  have hfullLower :
      (∫ t in Set.Icc (0 : ℝ) 1, fullIntegrand t) ≥
        Real.exp (Hstar / ε) *
          (∫ s in coreS, Real.exp (-(g s + omegaMod (g s)) / ε)) := by
    calc
      (∫ t in Set.Icc (0 : ℝ) 1, fullIntegrand t) ≥
          ∫ t in Set.Ioo t0 t1, fullIntegrand t := hfullIccGeIoo
      _ ≥ ∫ t in Set.Ioo t0 t1, lowerIntegrand t := hIooCompare
      _ = Real.exp (Hstar / ε) * (∫ t in Set.Ioo t0 t1, lowerSpeed t) := hlowerIntegral
      _ ≥ Real.exp (Hstar / ε) *
          (∫ s in coreS, Real.exp (-(g s + omegaMod (g s)) / ε)) := hscaledCross
  have hmassLimit' : Tendsto
      (fun ε => (∫ s in coreS, Real.exp (-(g s + omegaMod (g s)) / ε)) /
        GKEK.Internal.Diffusive.profileIntegral g I ε)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    exact hmassLimit
  constructor
  · simpa [fullIntegrand, fullWeight, coreS] using hfullLower
  · exact hmassLimit'

end GKEK.Internal.Diffusive

end
