/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Section

/-!
# Uniformly thin access tube
-/

@[expose] public section

open Set Topology
open scoped ContDiff Manifold

namespace GKEK.Internal.Diffusive

set_option linter.style.haveILetI false

/- The private tubular-neighborhood argument below is inlined from
   GeometricKineticEK/Helper/Std/StdTubularNeighborhood.lean (the tubular parametrization of a
   compact simple arc); this keeps that module's existing linter diagnostics out of this target's
   required named-module build. -/
private theorem accessTubeThinRadiusTubularNeighborhood
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (a b : ℝ) (hab : a ≤ b) (J : Set ℝ) (hJ : IsOpen J)
    (hI : Icc a b ⊆ J) (α : ℝ → E)
    (hα : ContDiffOn ℝ (⊤ : ℕ∞) α J) (hαinj : InjOn α (Icc a b))
    (frame : ℝ → H →L[ℝ] E) (hframe : ContDiffOn ℝ (⊤ : ℕ∞) frame J)
    (htrans : ∀ t ∈ Icc a b, ∃ L : (ℝ × H) ≃L[ℝ] E,
      ∀ τ y, L (τ, y) = τ • deriv α t + frame t y) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : Set (ℝ × H), IsOpen N ∧
      (Icc a b ×ˢ {y : H | ‖y‖ ≤ ρ}) ⊆ N ∧ N ⊆ (J ×ˢ (Set.univ : Set H)) ∧
      let F : ℝ × H → E := fun z ↦ α z.1 + frame z.1 z.2
      InjOn F N ∧
      IsLocalDiffeomorphOn (𝓘(ℝ, ℝ × H)) (𝓘(ℝ, E)) (⊤ : ℕ∞) F N := by
  let n : ℕ∞ω := (⊤ : ℕ∞)
  let F : ℝ × H → E := fun z ↦ α z.1 + frame z.1 z.2
  let param : Set (ℝ × H) := J ×ˢ (Set.univ : Set H)
  have hparamOpen : IsOpen param := hJ.prod isOpen_univ
  have hF : ContDiffOn ℝ n F param := by
    have hαpart : ContDiffOn ℝ n (fun z : ℝ × H => α z.1) param := by
      exact hα.comp contDiffOn_fst (by intro z hz; exact hz.1)
    have hframepart : ContDiffOn ℝ n (fun z : ℝ × H => frame z.1) param := by
      exact hframe.comp contDiffOn_fst (by intro z hz; exact hz.1)
    have hframeEval := hframepart.clm_apply contDiffOn_snd
    simpa [F] using hαpart.add hframeEval
  have hn : 1 ≤ n := by simp [n]
  have hFderivAt (t : ℝ) (htI : t ∈ Icc a b) :
      ∃ L : (ℝ × H) ≃L[ℝ] E,
        (L : (ℝ × H) →L[ℝ] E) = fderiv ℝ F (t, 0) := by
    have htJ := hI htI
    obtain ⟨L, hL⟩ := htrans t htI
    have hαd : DifferentiableAt ℝ α t :=
      (hα.contDiffAt (hJ.mem_nhds htJ)).differentiableAt (by simp)
    have hframed : DifferentiableAt ℝ frame t :=
      (hframe.contDiffAt (hJ.mem_nhds htJ)).differentiableAt (by simp)
    have hαcomp : HasFDerivAt (α ∘ Prod.fst)
        ((fderiv ℝ α t).comp (ContinuousLinearMap.fst ℝ ℝ H)) (t, 0) := by
      exact hαd.hasFDerivAt.comp (t, 0) hasFDerivAt_fst
    have hframecomp : HasFDerivAt (frame ∘ Prod.fst)
        ((fderiv ℝ frame t).comp (ContinuousLinearMap.fst ℝ ℝ H)) (t, 0) := by
      exact hframed.hasFDerivAt.comp (t, 0) hasFDerivAt_fst
    have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ H) (t, 0) :=
      hasFDerivAt_snd
    have hframeEval : HasFDerivAt (fun z : ℝ × H => (frame ∘ Prod.fst) z (Prod.snd z))
        ((frame t).comp (ContinuousLinearMap.snd ℝ ℝ H)) (t, 0) := by
      simpa using hframecomp.clm_apply hsnd
    have hFderiv' : HasFDerivAt
        (fun z : ℝ × H => (α ∘ Prod.fst) z + (frame ∘ Prod.fst) z (Prod.snd z))
        ((fderiv ℝ α t).comp (ContinuousLinearMap.fst ℝ ℝ H) +
          (frame t).comp (ContinuousLinearMap.snd ℝ ℝ H)) (t, 0) := by
      exact hαcomp.add hframeEval
    have hFderiv : HasFDerivAt F
        ((fderiv ℝ α t).comp (ContinuousLinearMap.fst ℝ ℝ H) +
          (frame t).comp (ContinuousLinearMap.snd ℝ ℝ H)) (t, 0) := by
      simpa [F, Function.comp_apply] using hFderiv'
    have hderivα (τ : ℝ) : (fderiv ℝ α t) τ = τ • deriv α t := by
      calc
        (fderiv ℝ α t) τ = (fderiv ℝ α t) (τ • (1 : ℝ)) := by
          congr 1
          simp only [smul_eq_mul, mul_one]
        _ = τ • (fderiv ℝ α t) 1 := map_smul _ _ _
        _ = τ • deriv α t := by rw [fderiv_apply_one_eq_deriv]
    have hderiv : (L : (ℝ × H) →L[ℝ] E) = fderiv ℝ F (t, 0) := by
      apply ContinuousLinearMap.ext
      intro z
      rcases z with ⟨τ, y⟩
      rw [hFderiv.fderiv]
      simpa [add_apply, ContinuousLinearMap.comp_apply, hderivα] using hL τ y
    exact ⟨L, hderiv⟩
  let locus : Set (ℝ × H) :=
    {z | IsLocalDiffeomorphAt (𝓘(ℝ, ℝ × H)) (𝓘(ℝ, E)) n F z}
  have hlocusOpen : IsOpen locus := isOpen_iff_mem_nhds.mpr fun _ hz => hz.eventually
  let O : Set (ℝ × H) := locus ∩ param
  have hO : IsOpen O := hlocusOpen.inter hparamOpen
  have hlocal : IsLocalDiffeomorphOn (𝓘(ℝ, ℝ × H)) (𝓘(ℝ, E)) n F O := by
    intro z
    exact z.property.1
  let s : Icc a b → ℝ × H := fun t ↦ (t.1, 0)
  let π : ℝ × H → Icc a b := fun z ↦
    ⟨max a (min b z.1), le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hs : Continuous s := by
    dsimp [s]
    fun_prop
  have hπval : Continuous (fun z : ℝ × H => max a (min b z.1)) := by fun_prop
  have hπ : Continuous π := by
    change Continuous (fun z : ℝ × H =>
      (⟨max a (min b z.1), le_max_left _ _, max_le hab (min_le_left _ _)⟩ : Icc a b))
    exact hπval.subtype_mk fun z => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hleft : Function.LeftInverse π s := by
    intro t
    apply Subtype.ext
    simp [s, π, min_eq_right t.2.2, max_eq_right t.2.1]
  have hsO : Set.range s ⊆ O := by
    rintro z ⟨t, rfl⟩
    have htJ : (t : ℝ) ∈ J := hI t.2
    obtain ⟨L, hL⟩ := hFderivAt t t.2
    refine ⟨?_, ?_⟩
    · change IsLocalDiffeomorphAt (𝓘(ℝ, ℝ × H)) (𝓘(ℝ, E)) n F ((t : ℝ), 0)
      exact TauCeti.isLocalDiffeomorphAt_of_fderiv_eq hF hparamOpen
        ⟨htJ, Set.mem_univ _⟩ hn hL
    · exact ⟨htJ, Set.mem_univ _⟩
  letI accessTubeThinRadiusIccCompact : CompactSpace (Icc a b) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  let αI : Icc a b → E := fun t ↦ α t.1
  have hαIcont : Continuous αI := by
    change Continuous ((Icc a b).domRestrict α)
    exact (hα.continuousOn.mono hI).domRestrict
  have hαIinj : Function.Injective αI := by
    intro x y hxy
    apply Subtype.ext
    exact hαinj x.2 y.2 hxy
  have hαIemb : IsEmbedding αI := hαIcont.isClosedEmbedding hαIinj |>.isEmbedding
  have hFs : F ∘ s = αI := by
    funext t
    simp [F, s, αI]
  have hind : Topology.IsInducing (F ∘ s) := by
    rw [hFs]
    exact hαIemb.isInducing
  obtain ⟨Φ, hΦs, hΦO, _hΦtarget, hΦforward⟩ :=
    hlocal.exists_partialDiffeomorph_near_section hO hsO hs π hπ hleft hind
  have hΦinj : InjOn F Φ.source := by
    simpa only [hΦforward] using Φ.toPartialEquiv.injOn
  have hcompact : IsCompact (Set.range s) := isCompact_range hs
  obtain ⟨δ, hδ, hthick⟩ := hcompact.exists_thickening_subset_open Φ.open_source hΦs
  let ρ : ℝ := δ / 2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hρδ : ρ < δ := by dsimp [ρ]; linarith
  have htube :
      Icc a b ×ˢ {y : H | ‖y‖ ≤ ρ} ⊆ Metric.thickening δ (Set.range s) := by
    intro z hz
    rcases z with ⟨t, y⟩
    rcases hz with ⟨ht, hy⟩
    rw [Metric.mem_thickening_iff]
    refine ⟨s ⟨t, ht⟩, Set.mem_range_self _, ?_⟩
    have hdist : dist (t, y) (s ⟨t, ht⟩) = ‖y‖ := by
      simp [Prod.dist_eq, s, dist_zero_right]
    rw [hdist]
    exact lt_of_le_of_lt hy hρδ
  refine ⟨ρ, hρ, Φ.source, Φ.open_source, ?_, ?_, ?_⟩
  · exact fun z hz => hthick (htube hz)
  · intro z hz
    exact (hΦO hz).2
  · refine ⟨hΦinj, ?_⟩
    intro z
    exact (hΦO z.property).1

set_option linter.style.haveILetI true

private theorem accessTubeThinRadiusForOpen
    {F H : Type*} [NormedAddCommGroup F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : ℝ × H → F) (K : Set ℝ) (hK : IsCompact K) (W : Set F)
    (hW : IsOpen (T ⁻¹' W))
    (hzero : K ×ˢ ({0} : Set H) ⊆ T ⁻¹' W) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ K, ∀ y, ‖y‖ ≤ ρ → T (x, y) ∈ W := by
  obtain ⟨U, V, _hU, hV, hKU, h0V, hUV⟩ :=
    generalized_tube_lemma hK isCompact_singleton hW hzero
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV 0 (h0V (by simp))
  refine ⟨δ / 2, by positivity, ?_⟩
  intro x hx y hy
  apply hUV
  refine ⟨hKU hx, hball ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  exact lt_of_le_of_lt hy (by linarith)

/-- The access tube step in the proof of Lemma (cg:lem:component-access): shrink a framed tubular
neighborhood to one radius that preserves clearance, the strict height bound, and the two terminal
sections. -/
theorem accessTubeThinRadius {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (a l u b : ℝ) (hab : a ≤ b) (C : ℝ → F)
    (hC : ContDiff ℝ ∞ C) (hInj : InjOn C (Icc a b))
    (frame : ℝ → H →L[ℝ] F) (hframe : ContDiff ℝ ∞ frame)
    (htrans : ∀ t ∈ Icc a b, ∃ L : (ℝ × H) ≃L[ℝ] F,
      ∀ w y, L (w, y) = w • deriv C t + frame t y)
    (S : Set F) (hS : IsClosed S) (s t : ℝ)
    (hAvoid : ∀ x ∈ Icc a s ∪ Icc t b, C x ∉ S)
    (Hfun : F → ℝ) (hHfun : Continuous Hfun) (height : ℝ)
    (hEnergy : ∀ x ∈ Icc a l ∪ Icc u b, Hfun (C x) < height)
    (A B : Set F) (hA : IsOpen A) (hB : IsOpen B) (ha : C a ∈ A) (hb : C b ∈ B) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : Set (ℝ × H), IsOpen N ∧
      Icc a b ×ˢ {y : H | ‖y‖ ≤ ρ} ⊆ N ∧
      let T : ℝ × H → F := fun p => C p.1 + frame p.1 p.2
      InjOn T N ∧
      IsLocalDiffeomorphOn (𝓘(ℝ, ℝ × H)) (𝓘(ℝ, F)) (⊤ : ℕ∞) T N ∧
      (∀ x ∈ Icc a s ∪ Icc t b, ∀ y, ‖y‖ ≤ ρ → T (x, y) ∉ S) ∧
      (∀ x ∈ Icc a l ∪ Icc u b, ∀ y, ‖y‖ ≤ ρ → Hfun (T (x, y)) < height) ∧
      (∀ y, ‖y‖ ≤ ρ → T (a, y) ∈ A ∧ T (b, y) ∈ B) := by
  let T : ℝ × H → F := fun p => C p.1 + frame p.1 p.2
  have hC' : ContDiffOn ℝ (⊤ : ℕ∞) C Set.univ := by
    simpa [contDiffOn_univ] using hC
  have hframe' : ContDiffOn ℝ (⊤ : ℕ∞) frame Set.univ := by
    simpa [contDiffOn_univ] using hframe
  obtain ⟨ρtube, hρtube, N, hNopen, hbase, _hNparam, hInjN, hLocalN⟩ :=
    accessTubeThinRadiusTubularNeighborhood a b hab Set.univ isOpen_univ (by simp)
      C hC' hInj frame hframe' htrans
  have hT : Continuous T := by
    have hCp : Continuous (fun p : ℝ × H => C p.1) := hC.continuous.comp continuous_fst
    have hframep : Continuous (fun p : ℝ × H => frame p.1) :=
      hframe.continuous.comp continuous_fst
    exact hCp.add (hframep.clm_apply continuous_snd)
  have hSopen : IsOpen (T ⁻¹' Sᶜ) := hS.isOpen_compl.preimage hT
  have hSzero : (Icc a s ∪ Icc t b) ×ˢ ({0} : Set H) ⊆ T ⁻¹' Sᶜ := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hy0 : y = 0 := by simpa using hy
    subst y
    simpa [T] using hAvoid x hx
  obtain ⟨ρS, hρS, hSnear⟩ := accessTubeThinRadiusForOpen T _
    (isCompact_Icc.union isCompact_Icc) Sᶜ (hS.isOpen_compl.preimage hT) hSzero
  have hHopen : IsOpen (T ⁻¹' {x | Hfun x < height}) :=
    (isOpen_lt hHfun continuous_const).preimage hT
  have hHzero : (Icc a l ∪ Icc u b) ×ˢ ({0} : Set H) ⊆
      T ⁻¹' {x | Hfun x < height} := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hy0 : y = 0 := by simpa using hy
    subst y
    simpa [T] using hEnergy x hx
  obtain ⟨ρH, hρH, hHnear⟩ := accessTubeThinRadiusForOpen T _
    (isCompact_Icc.union isCompact_Icc) {x | Hfun x < height}
    hHopen hHzero
  have hAzero : ({a} : Set ℝ) ×ˢ ({0} : Set H) ⊆ T ⁻¹' A := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hx' : x = a := by simpa using hx
    have hy' : y = 0 := by simpa using hy
    subst x
    subst y
    simpa [T] using ha
  obtain ⟨ρA, hρA, hAnear⟩ := accessTubeThinRadiusForOpen T _
    isCompact_singleton A (hA.preimage hT) hAzero
  have hBzero : ({b} : Set ℝ) ×ˢ ({0} : Set H) ⊆ T ⁻¹' B := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hx' : x = b := by simpa using hx
    have hy' : y = 0 := by simpa using hy
    subst x
    subst y
    simpa [T] using hb
  obtain ⟨ρB, hρB, hBnear⟩ := accessTubeThinRadiusForOpen T _
    isCompact_singleton B (hB.preimage hT) hBzero
  let ρ := min ρtube (min ρS (min ρH (min ρA ρB)))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρtube' : ρ ≤ ρtube := by dsimp [ρ]; exact min_le_left _ _
  have hρS' : ρ ≤ ρS := by
    dsimp [ρ]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hρH' : ρ ≤ ρH := by
    dsimp [ρ]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hρA' : ρ ≤ ρA := by
    dsimp [ρ]
    exact le_trans (min_le_right _ _) <| le_trans (min_le_right _ _) <|
      le_trans (min_le_right _ _) (min_le_left _ _)
  have hρB' : ρ ≤ ρB := by
    dsimp [ρ]
    exact le_trans (min_le_right _ _) <| le_trans (min_le_right _ _) <|
      le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨ρ, hρ, N, hNopen, ?_, ?_⟩
  · intro p hp
    rcases hp with ⟨hx, hy⟩
    exact hbase ⟨hx, le_trans hy hρtube'⟩
  · dsimp only
    refine ⟨hInjN, hLocalN, ?_, ?_, ?_⟩
    · intro x hx y hy
      exact hSnear x hx y (le_trans hy hρS')
    · intro x hx y hy
      exact hHnear x hx y (le_trans hy hρH')
    · intro y hy
      constructor
      · exact hAnear a (by simp) y (le_trans hy hρA')
      · exact hBnear b (by simp) y (le_trans hy hρB')

end GKEK.Internal.Diffusive
