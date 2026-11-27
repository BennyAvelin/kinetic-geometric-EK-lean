/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib

/-! The cutoff average error is controlled by the remainder and its tail. -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open MeasureTheory

private lemma kineticCsNormAverageBound_integrable {N : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin N))) (hKb : Bornology.IsBounded K)
    (g : EuclideanSpace ℝ (Fin N) → ℝ) (hg : Continuous g) :
    IntegrableOn g K volume := by
  have hKcompact : IsCompact (closure K) := hKb.isCompact_closure
  exact (hg.continuousOn.integrableOn_compact hKcompact).mono_set subset_closure

private lemma kineticCsNormAverageBound_pointwise {N : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin N)))
    (f A w b : EuclideanSpace ℝ (Fin N) → ℝ) (t : ℝ)
    (hb : ∀ x ∈ K, 0 ≤ b x)
    (hwr : ∀ x ∈ K, w x ∈ Set.Icc (0 : ℝ) 1)
    (hw1 : ∀ x ∈ K, f x ≤ t → w x = 1)
    (x : EuclideanSpace ℝ (Fin N)) (hx : x ∈ K) :
    |w x * A x * b x - b x| ≤ |A x - 1| * b x +
      ({y ∈ K | t < f y}.indicator b) x := by
  have hwx := hwr x hx
  have hbx : 0 ≤ b x := hb x hx
  by_cases htail : t < f x
  · have hscalar : |w x * A x - 1| ≤ |A x - 1| + 1 := by
      calc
        |w x * A x - 1| = |w x * (A x - 1) + (w x - 1)| := by
          congr 1
          ring
        _ ≤ |w x * (A x - 1)| + |w x - 1| := abs_add_le _ _
        _ = w x * |A x - 1| + (1 - w x) := by
          rw [abs_mul, abs_of_nonneg hwx.1, abs_of_nonpos (sub_nonpos.mpr hwx.2)]
          ring
        _ ≤ |A x - 1| + 1 := by
          apply add_le_add
          · simpa only [one_mul] using
              (mul_le_mul_of_nonneg_right hwx.2 (abs_nonneg (A x - 1)))
          · linarith [hwx.1]
    have htailSet : x ∈ {y ∈ K | t < f y} := ⟨hx, htail⟩
    calc
      |w x * A x * b x - b x| = |w x * A x - 1| * b x := by
        rw [show w x * A x * b x - b x = (w x * A x - 1) * b x by ring,
          abs_mul, abs_of_nonneg hbx]
      _ ≤ (|A x - 1| + 1) * b x := mul_le_mul_of_nonneg_right hscalar hbx
      _ = |A x - 1| * b x + b x := by ring
      _ = |A x - 1| * b x + ({y ∈ K | t < f y}.indicator b) x := by
        simp [Set.indicator_of_mem htailSet]
  · have hfx : f x ≤ t := le_of_not_gt htail
    have hwx1 : w x = 1 := hw1 x hx hfx
    have htailSet : x ∉ {y ∈ K | t < f y} := by simp [htail]
    rw [Set.indicator_of_notMem htailSet, hwx1]
    calc
      |1 * A x * b x - b x| = |(A x - 1) * b x| := by
        congr 1
        ring
      _ = |A x - 1| * b x := by rw [abs_mul, abs_of_nonneg hbx]
      _ ≤ |A x - 1| * b x + 0 := by simp

/-- A step in the proof of equation (cp:eq:kinetic-cs-norm): the weighted cutoff average differs
from the uncut mass by at most the remainder error and the mass on the cutoff tail. -/
theorem kineticCsNormAverageBound {N : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin N))) (hKm : MeasurableSet K)
    (hKb : Bornology.IsBounded K)
    (f R w : EuclideanSpace ℝ (Fin N) → ℝ) (hf : Continuous f) (hR : Continuous R)
    (hw : Continuous w) (hwr : ∀ x ∈ K, w x ∈ Set.Icc (0 : ℝ) 1)
    (t ε : ℝ) (hε : 0 < ε) (hw1 : ∀ x ∈ K, f x ≤ t → w x = 1) :
    let b := fun x => Real.exp (-f x / ε)
    let A := fun x => Real.exp (-R x / ε)
    |(∫ x in K, w x * A x * b x) - (∫ x in K, b x)| ≤
      (∫ x in K, |A x - 1| * b x) + ∫ x in {x ∈ K | t < f x}, b x := by
  have _hεpos : 0 < ε := hε
  let b : EuclideanSpace ℝ (Fin N) → ℝ := fun x => Real.exp (-f x / ε)
  let A : EuclideanSpace ℝ (Fin N) → ℝ := fun x => Real.exp (-R x / ε)
  let μ : Measure (EuclideanSpace ℝ (Fin N)) := volume.restrict K
  let tail : Set (EuclideanSpace ℝ (Fin N)) := {x ∈ K | t < f x}
  let p : EuclideanSpace ℝ (Fin N) → ℝ := fun x => w x * A x * b x
  let err : EuclideanSpace ℝ (Fin N) → ℝ := fun x => |A x - 1| * b x
  change |(∫ x in K, p x) - (∫ x in K, b x)| ≤
    (∫ x in K, err x) + ∫ x in tail, b x
  have hbcont : Continuous b :=
    Real.continuous_exp.comp ((continuous_neg.comp hf).div_const ε)
  have hAcont : Continuous A :=
    Real.continuous_exp.comp ((continuous_neg.comp hR).div_const ε)
  have hpcont : Continuous p := (hw.mul hAcont).mul hbcont
  have herrcont : Continuous err := by
    dsimp [err]
    exact (continuous_abs.comp (hAcont.sub continuous_const)).mul hbcont
  have hdiffcont : Continuous (fun x => p x - b x) := hpcont.sub hbcont
  have hpInt : Integrable p μ := by
    change IntegrableOn p K volume
    exact kineticCsNormAverageBound_integrable K hKb p hpcont
  have hbInt : Integrable b μ := by
    change IntegrableOn b K volume
    exact kineticCsNormAverageBound_integrable K hKb b hbcont
  have herrInt : Integrable err μ := by
    change IntegrableOn err K volume
    exact kineticCsNormAverageBound_integrable K hKb err herrcont
  have hdiffInt : Integrable (fun x => p x - b x) μ := by
    exact hpInt.sub hbInt
  have htailMeas : MeasurableSet tail := by
    exact hKm.inter (isOpen_lt continuous_const hf).measurableSet
  have htailInt : Integrable (tail.indicator b) μ := hbInt.indicator htailMeas
  have hsumInt : Integrable (fun x => err x + tail.indicator b x) μ :=
    herrInt.add htailInt
  have hpoint : (fun x => |p x - b x|) ≤ᵐ[μ]
      fun x => err x + tail.indicator b x := by
    filter_upwards [ae_restrict_mem hKm] with x hx
    exact kineticCsNormAverageBound_pointwise K f A w b t
      (fun y hy => Real.exp_nonneg _) hwr hw1 x hx
  have hmono : (∫ x, |p x - b x| ∂μ) ≤
      (∫ x, err x ∂μ) + ∫ x, tail.indicator b x ∂μ := by
    rw [← integral_add herrInt htailInt]
    exact integral_mono_ae (by simpa only [Real.norm_eq_abs] using hdiffInt.norm)
      hsumInt hpoint
  have htailIntegral : (∫ x, tail.indicator b x ∂μ) = ∫ x in tail, b x := by
    change (∫ x in K, tail.indicator b x) = _
    rw [setIntegral_indicator htailMeas]
    have hset : K ∩ tail = tail := Set.inter_eq_right.mpr (by
      intro x hx
      exact hx.1)
    rw [hset]
  rw [← integral_sub hpInt hbInt]
  change |∫ x, (p x - b x) ∂μ| ≤ _
  calc
    |∫ x, (p x - b x) ∂μ| ≤ ∫ x, |p x - b x| ∂μ := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (fun x => p x - b x))
    _ ≤ (∫ x, err x ∂μ) + ∫ x, tail.indicator b x ∂μ := hmono
    _ = (∫ x in K, err x) + ∫ x in tail, b x := by
      rw [show (∫ x, err x ∂μ) = ∫ x in K, err x from rfl, htailIntegral]

end GKEK.Internal.Diffusive
