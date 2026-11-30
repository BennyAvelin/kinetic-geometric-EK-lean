/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.MetricSpace.Bounded

/-! # Transverse Gibbs domain for the power saddle -/

@[expose] public section

open MeasureTheory Set Topology

namespace GKEK.Internal.Examples.Power

/-- The transverse gibbs domain step in the proof of Corollary (cor:ek-power-saddle): under the
frozen D7 global convexity and bounded positive-sublevel hypotheses, each smaller positive strict
sublevel is an open, bounded convex neighborhood with compact closure; the transverse Gibbs weight
is integrable there and has strictly positive integral. -/
theorem powerTransverseGibbsDomain {d : ℕ} (_hd : 1 < d)
    (Uperp : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (hconv : ConvexOn ℝ Set.univ Uperp) (_hnonneg : ∀ y, 0 ≤ Uperp y)
    (hzero : Uperp 0 = 0) (ρmax : ℝ) (_hρmax : 0 < ρmax)
    (hbounded : Bornology.IsBounded {y | Uperp y < ρmax}) :
    ∀ τ, 0 < τ → τ ≤ ρmax → ∀ ε, 0 < ε →
      let K : Set (EuclideanSpace ℝ (Fin (d - 1))) := {y | Uperp y < τ}
      IsOpen K ∧ Convex ℝ K ∧ (0 : EuclideanSpace ℝ (Fin (d - 1))) ∈ K ∧
        Bornology.IsBounded K ∧ IsCompact (closure K) ∧
        IntegrableOn (fun y => Real.exp (-Uperp y / ε)) K volume ∧
        0 < ∫ y in K, Real.exp (-Uperp y / ε) := by
  intro τ hτ hτmax ε hε
  let K : Set (EuclideanSpace ℝ (Fin (d - 1))) := {y | Uperp y < τ}
  change IsOpen K ∧ Convex ℝ K ∧ (0 : EuclideanSpace ℝ (Fin (d - 1))) ∈ K ∧
    Bornology.IsBounded K ∧ IsCompact (closure K) ∧
    IntegrableOn (fun y => Real.exp (-Uperp y / ε)) K volume ∧
    0 < ∫ y in K, Real.exp (-Uperp y / ε)
  have hcont : Continuous Uperp := by
    rw [← continuousOn_univ]
    exact hconv.continuousOn isOpen_univ
  have hKopen : IsOpen K := by
    change IsOpen (Uperp ⁻¹' Set.Iio τ)
    exact isOpen_Iio.preimage hcont
  have hKconvex : Convex ℝ K := by
    simpa [K] using hconv.convex_lt τ
  have hzeroK : (0 : EuclideanSpace ℝ (Fin (d - 1))) ∈ K := by
    change Uperp 0 < τ
    rw [hzero]
    exact hτ
  have hKsub : K ⊆ {y | Uperp y < ρmax} := by
    intro y hy
    exact lt_of_lt_of_le hy hτmax
  have hKbounded : Bornology.IsBounded K := hbounded.subset hKsub
  have hKcompact : IsCompact (closure K) := hKbounded.isCompact_closure
  let weight : EuclideanSpace ℝ (Fin (d - 1)) → ℝ :=
    fun y => Real.exp (-Uperp y / ε)
  have hweight : Continuous weight := by
    dsimp [weight]
    exact Real.continuous_exp.comp (hcont.neg.div_const ε)
  have hKweight : IntegrableOn weight K volume := by
    apply (ContinuousOn.integrableOn_compact hKcompact hweight.continuousOn).mono_set
    exact subset_closure
  have hweight_nonneg : 0 ≤ᵐ[volume.restrict K] weight :=
    Filter.Eventually.of_forall fun y => (Real.exp_pos _).le
  have hweight_support : Function.support weight = Set.univ := by
    ext y
    simp [weight, Function.support, Real.exp_ne_zero]
  have hKweight_pos : 0 < ∫ y in K, weight y := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae hweight_nonneg hKweight).2
    rw [hweight_support, univ_inter]
    exact hKopen.measure_pos volume ⟨0, hzeroK⟩
  exact ⟨hKopen, hKconvex, hzeroK, hKbounded, hKcompact, hKweight, hKweight_pos⟩

end GKEK.Internal.Examples.Power

end
