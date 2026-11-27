/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Absolute continuity and differentiation along lines

Absolute continuity and differentiation along lines extracts the first-coordinate weak derivative
and its almost-everywhere fiber formula. -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Topology

namespace GKEK.Internal.Std

local instance instStdLipschitzLineSectionsProdVolumeIsAddHaar {m : ℕ} :
    (volume : Measure (ℝ × EuclideanSpace ℝ (Fin m))).IsAddHaarMeasure := by
  simpa only [Measure.volume_eq_prod] using
    (Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ)
      (volume : Measure (EuclideanSpace ℝ (Fin m))))

private theorem lipschitzLineSections_absCont
    {m : ℕ} (I : Opens ℝ) (Y : Opens (EuclideanSpace ℝ (Fin m)))
    (u : ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (hu : LocallyLipschitzOn ((I : Set ℝ) ×ˢ (Y : Set (EuclideanSpace ℝ (Fin m)))) u)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ (Y : Set (EuclideanSpace ℝ (Fin m))))
    {a b : ℝ} (hab : a ≤ b) (hIcc : Icc a b ⊆ (I : Set ℝ)) :
    AbsolutelyContinuousOnInterval (fun t ↦ u (t, y)) a b := by
  let line : ℝ → ℝ × EuclideanSpace ℝ (Fin m) := fun t ↦ (t, y)
  let Kset : Set (ℝ × EuclideanSpace ℝ (Fin m)) := line '' Icc a b
  have hKset : IsCompact Kset := by
    apply isCompact_Icc.image
    exact continuous_id.prodMk continuous_const
  have hKsubset : Kset ⊆ (I : Set ℝ) ×ˢ (Y : Set (EuclideanSpace ℝ (Fin m))) := by
    rintro z ⟨t, ht, rfl⟩
    exact ⟨hIcc ht, hy⟩
  obtain ⟨K, hLip⟩ := hu.mono hKsubset |>.exists_lipschitzOnWith_of_compact hKset
  have hLipLine : LipschitzOnWith K (fun t ↦ u (t, y)) (Icc a b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht s hs
    have ht' : line t ∈ Kset := ⟨t, ht, rfl⟩
    have hs' : line s ∈ Kset := ⟨s, hs, rfl⟩
    have h := hLip.dist_le_mul (line t) ht' (line s) hs'
    simpa [line, dist_prod_same_right] using h
  have hLipU : LipschitzOnWith K (fun t ↦ u (t, y)) (uIcc a b) := by
    simpa only [uIcc_of_le hab] using hLipLine
  exact hLipU.absolutelyContinuousOnInterval

private theorem lipschitzLineSections_lineDeriv_eq_deriv
    {m : ℕ} (u : ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (t : ℝ)
    (ht : DifferentiableAt ℝ (fun s ↦ u (s, y)) t) :
    lineDeriv ℝ u (t, y) (1, 0) = deriv (fun s ↦ u (s, y)) t := by
  have hAt : HasDerivAt (fun s ↦ u (s, y)) (deriv (fun s ↦ u (s, y)) t) (t + 0) := by
    simpa using ht.hasDerivAt
  have hshift := hAt.comp_const_add t 0
  have hline : HasLineDerivAt ℝ u (deriv (fun s ↦ u (s, y)) t) (t, y) (1, 0) := by
    change HasDerivAt (fun s : ℝ ↦ u ((t, y) + s • (1, 0))) _ 0
    simpa using hshift
  exact hline.lineDeriv

/-- Absolute continuity and differentiation along lines: locally Lipschitz functions have a weak
first-coordinate derivative, absolutely continuous time sections, and the fiber integral formula for
every weak-derivative representative. -/
theorem lipschitzLineSections {m : ℕ} (I : Opens ℝ)
    (Y : Opens (EuclideanSpace ℝ (Fin m)))
    (u : ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (hu : LocallyLipschitzOn ((I : Set ℝ) ×ˢ (Y : Set (EuclideanSpace ℝ (Fin m)))) u) :
    (∃ g : ℝ × EuclideanSpace ℝ (Fin m) → ℝ,
      TauCeti.HasWeakLineDerivOn volume
        ⟨(I : Set ℝ) ×ˢ (Y : Set (EuclideanSpace ℝ (Fin m))), I.2.prod Y.2⟩
        u g (1, 0)) ∧
    (∀ y ∈ (Y : Set (EuclideanSpace ℝ (Fin m))), ∀ a b : ℝ, a ≤ b →
      Icc a b ⊆ (I : Set ℝ) →
        AbsolutelyContinuousOnInterval (fun t ↦ u (t, y)) a b) ∧
    ∀ g : ℝ × EuclideanSpace ℝ (Fin m) → ℝ,
      TauCeti.HasWeakLineDerivOn volume
        ⟨(I : Set ℝ) ×ˢ (Y : Set (EuclideanSpace ℝ (Fin m))), I.2.prod Y.2⟩
        u g (1, 0) →
      ∀ᵐ y ∂(volume.restrict (Y : Set (EuclideanSpace ℝ (Fin m)))),
        ∀ a b : ℝ, a ≤ b → Icc a b ⊆ (I : Set ℝ) →
          IntervalIntegrable (fun t ↦ g (t, y)) volume a b ∧
          u (b, y) - u (a, y) = (∫ t in a..b, g (t, y)) := by
  let Ω : Opens (ℝ × EuclideanSpace ℝ (Fin m)) :=
    ⟨(I : Set ℝ) ×ˢ (Y : Set (EuclideanSpace ℝ (Fin m))), I.2.prod Y.2⟩
  let v : ℝ × EuclideanSpace ℝ (Fin m) := (1, 0)
  let g₀ : ℝ × EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ lineDeriv ℝ u z v
  have hdiff : ∀ᵐ z ∂(volume : Measure (ℝ × EuclideanSpace ℝ (Fin m))),
      z ∈ (Ω : Set (ℝ × EuclideanSpace ℝ (Fin m))) → DifferentiableAt ℝ u z := by
    exact hu.ae_differentiableAt_of_mem (μ := volume) Ω.2
  have hline : ∀ᵐ z ∂(volume : Measure (ℝ × EuclideanSpace ℝ (Fin m))),
      z ∈ (Ω : Set (ℝ × EuclideanSpace ℝ (Fin m))) →
        HasLineDerivAt ℝ u (g₀ z) z v := by
    filter_upwards [hdiff] with z hz hzΩ
    have hzD := hz hzΩ
    have hval : g₀ z = (fderiv ℝ u z) v := by
      simpa [g₀, v] using hzD.lineDeriv_eq_fderiv (v := v)
    rw [hval]
    exact hzD.hasFDerivAt.hasLineDerivAt v
  have hweak₀ : TauCeti.HasWeakLineDerivOn volume Ω u g₀ v :=
    hu.hasWeakLineDerivOn (μ := volume) (u' := g₀) (v := v) hline
  refine ⟨⟨g₀, hweak₀⟩, ?_, ?_⟩
  · intro y hy a b hab hIcc
    exact lipschitzLineSections_absCont I Y u hu hy hab hIcc
  · intro g hg
    have hEq : g =ᵐ[volume.restrict (Ω : Set (ℝ × EuclideanSpace ℝ (Fin m)))] g₀ :=
      hg.ae_eq hweak₀
    have hProdMeasure : (volume.restrict (I : Set ℝ)).prod
        (volume.restrict (Y : Set (EuclideanSpace ℝ (Fin m)))) =
          (volume : Measure (ℝ × EuclideanSpace ℝ (Fin m))).restrict
            ((I : Set ℝ) ×ˢ (Y : Set (EuclideanSpace ℝ (Fin m)))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hProdEq : ∀ᵐ z ∂((volume.restrict (I : Set ℝ)).prod
        (volume.restrict (Y : Set (EuclideanSpace ℝ (Fin m))))), g z = g₀ z := by
      rw [hProdMeasure]
      exact hEq
    have hSwapEq : ∀ᵐ z ∂((volume.restrict (Y : Set (EuclideanSpace ℝ (Fin m)))).prod
        (volume.restrict (I : Set ℝ))), g (z.2, z.1) = g₀ (z.2, z.1) := by
      exact (Measure.measurePreserving_swap
        (μ := volume.restrict (Y : Set (EuclideanSpace ℝ (Fin m))))
        (ν := volume.restrict (I : Set ℝ))).quasiMeasurePreserving.ae hProdEq
    have hFibEq := Measure.ae_ae_of_ae_prod hSwapEq
    filter_upwards [hFibEq, MeasureTheory.ae_restrict_mem Y.2.measurableSet] with y hyF hy
    intro a b hab hIcc
    let w : ℝ → ℝ := fun t ↦ u (t, y)
    have hAC : AbsolutelyContinuousOnInterval w a b :=
      lipschitzLineSections_absCont I Y u hu hy hab hIcc
    have hEqI : ∀ᵐ t ∂(volume : Measure ℝ),
        t ∈ (I : Set ℝ) → g (t, y) = g₀ (t, y) := by
      exact (MeasureTheory.ae_restrict_iff' I.2.measurableSet).mp hyF
    have hEqInterval : (fun t : ℝ ↦ g (t, y)) =ᵐ[volume.restrict (uIoc a b)]
        fun t ↦ deriv w t := by
      apply (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).2
      filter_upwards [hEqI, hAC.ae_differentiableAt] with t hgt hdt ht
      have htIcc : t ∈ Icc a b := by
        rw [uIoc_of_le hab] at ht
        exact Ioc_subset_Icc_self ht
      have htI : t ∈ (I : Set ℝ) := hIcc htIcc
      have hderiv : g₀ (t, y) = deriv w t := by
        exact lipschitzLineSections_lineDeriv_eq_deriv u y t (hdt (uIoc_subset_uIcc ht))
      exact (hgt htI).trans hderiv
    refine ⟨hAC.intervalIntegrable_deriv.congr_ae hEqInterval.symm, ?_⟩
    calc
      u (b, y) - u (a, y) = w b - w a := rfl
      _ = ∫ t in a..b, deriv w t := hAC.integral_deriv_eq_sub.symm
      _ = ∫ t in a..b, g (t, y) :=
        (intervalIntegral.integral_congr_ae_restrict hEqInterval).symm

end GKEK.Internal.Std
