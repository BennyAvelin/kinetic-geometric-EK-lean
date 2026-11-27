/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib

/-!
# Weighted section bound for the kinetic Cauchy--Schwarz path mass
-/

@[expose] public section

open MeasureTheory Set

namespace GKEK.Internal.Diffusive

/-- The weighted path integral differs from the weighted section by at most the integrated defect, a
step in the proof of equation (cp:eq:kinetic-cs-path-mass). -/
theorem kineticCsWeightedKernelSectionBound {m : ℕ} {I A : Set ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin m))} (hI : MeasurableSet I) (hY : MeasurableSet Y)
    (p : ℝ → ℝ) (hp : IntegrableOn p I volume) (hpNonneg : ∀ s ∈ I, 0 ≤ p s)
    (hpMass : (∫ s in I, p s) = 1) (chi : EuclideanSpace ℝ (Fin m) → ℝ)
    (hchi : ∀ y ∈ Y, chi y ∈ Set.Icc (0 : ℝ) 1)
    (F B : ℝ × EuclideanSpace ℝ (Fin m) → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hPath : IntegrableOn (fun c => chi c.2 * p c.1 * F c) (I ×ˢ Y) volume)
    (hSection : IntegrableOn (fun y => chi y * F (0, y)) Y volume)
    (hB : IntegrableOn B (A ×ˢ Y) volume)
    (hBNonneg : ∀ᵐ y ∂(volume.restrict Y), ∀ᵐ t ∂(volume.restrict A), 0 ≤ B (t, y))
    (hSegment : ∀ y ∈ Y, ∀ s ∈ I, p s ≠ 0 →
      Set.Icc (min 0 s) (max 0 s) ⊆ A)
    (hVariation : ∀ y ∈ Y, ∀ s ∈ I, p s ≠ 0 →
      |F (s, y) - F (0, y)| ≤ ε⁻¹ *
        ∫ t in Set.Icc (min 0 s) (max 0 s), B (t, y)) :
    |(∫ s in I, ∫ y in Y, chi y * p s * F (s, y)) -
      (∫ y in Y, chi y * F (0, y))| ≤ (∫ c in A ×ˢ Y, B c) / ε := by
  let μI : Measure ℝ := volume.restrict I
  let μA : Measure ℝ := volume.restrict A
  let μY : Measure (EuclideanSpace ℝ (Fin m)) := volume.restrict Y
  let S : EuclideanSpace ℝ (Fin m) → ℝ := fun y => chi y * F (0, y)
  let K : ℝ × EuclideanSpace ℝ (Fin m) → ℝ := fun c => chi c.2 * p c.1 * F c
  let K0 : ℝ × EuclideanSpace ℝ (Fin m) → ℝ := fun c => p c.1 * S c.2
  let W : EuclideanSpace ℝ (Fin m) → ℝ := fun y => ∫ t, B (t, y) ∂μA
  have hK : Integrable K (μI.prod μY) := by
    change Integrable K (volume.restrict (I ×ˢ Y)) at hPath
    rw [Measure.volume_eq_prod ℝ (EuclideanSpace ℝ (Fin m)),
      ← Measure.prod_restrict I Y] at hPath
    exact hPath
  have hS : Integrable S μY := hSection
  have hBprod : Integrable B (μA.prod μY) := by
    change Integrable B (volume.restrict (A ×ˢ Y)) at hB
    rw [Measure.volume_eq_prod ℝ (EuclideanSpace ℝ (Fin m)),
      ← Measure.prod_restrict A Y] at hB
    exact hB
  have hK0 : Integrable K0 (μI.prod μY) := by
    change Integrable (fun c => p c.1 * S c.2) (μI.prod μY)
    exact hp.mul_prod hS
  have hW : Integrable W μY := by
    change Integrable (fun y => ∫ t, B (t, y) ∂μA) μY
    exact hBprod.integral_prod_right
  have hBslice : ∀ᵐ y ∂μY, Integrable (fun t => B (t, y)) μA :=
    hBprod.prod_left_ae
  have hKernelBound : ∀ᵐ y ∂μY, ∀ s ∈ I,
      |K (s, y) - K0 (s, y)| ≤ p s * (ε⁻¹ * W y) := by
    filter_upwards [hBNonneg, hBslice, ae_restrict_mem hY] with y hyBnonneg hyBint hyY
    intro s hs
    by_cases hps : p s = 0
    · simp [K, K0, S, hps]
    · have hchi0 : 0 ≤ chi y := (hchi y hyY).1
      have hchi1 : chi y ≤ 1 := (hchi y hyY).2
      have hp0 : 0 ≤ p s := hpNonneg s hs
      let J : Set ℝ := Set.Icc (min 0 s) (max 0 s)
      have hJ : J ⊆ A := hSegment y hyY s hs hps
      have hBintOn : IntegrableOn (fun t => B (t, y)) A volume := by
        change Integrable (fun t => B (t, y)) μA
        exact hyBint
      have hJbound : (∫ t in J, B (t, y)) ≤ W y := by
        change (∫ t in J, B (t, y) ∂volume) ≤ ∫ t, B (t, y) ∂μA
        apply setIntegral_mono_set hBintOn hyBnonneg
        exact Filter.Eventually.of_forall fun t ht => hJ ht
      have hvar := hVariation y hyY s hs hps
      have hinv : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε.le
      have hvarNonneg : 0 ≤ ε⁻¹ * ∫ t in J, B (t, y) :=
        (abs_nonneg _).trans hvar
      have hfactor : 0 ≤ p s * (ε⁻¹ * ∫ t in J, B (t, y)) :=
        mul_nonneg hp0 hvarNonneg
      have halg : K (s, y) - K0 (s, y) =
          chi y * p s * (F (s, y) - F (0, y)) := by
        simp only [K, K0, S]
        ring
      calc
        |K (s, y) - K0 (s, y)| = chi y * p s * |F (s, y) - F (0, y)| := by
          rw [halg, abs_mul, abs_of_nonneg (mul_nonneg hchi0 hp0)]
        _ ≤ chi y * p s * (ε⁻¹ * ∫ t in J, B (t, y)) :=
          mul_le_mul_of_nonneg_left hvar (mul_nonneg hchi0 hp0)
        _ = chi y * (p s * (ε⁻¹ * ∫ t in J, B (t, y))) := by ring
        _ ≤ 1 * (p s * (ε⁻¹ * ∫ t in J, B (t, y))) :=
          mul_le_mul_of_nonneg_right hchi1 hfactor
        _ = p s * (ε⁻¹ * ∫ t in J, B (t, y)) := by ring
        _ ≤ p s * (ε⁻¹ * W y) := by
          apply mul_le_mul_of_nonneg_left
          · exact mul_le_mul_of_nonneg_left hJbound hinv
          · exact hp0
  have hPouter : Integrable (fun s => ∫ y, K (s, y) ∂μY) μI :=
    hK.integral_prod_left
  have hQouter : Integrable (fun s => ∫ y, K0 (s, y) ∂μY) μI :=
    hK0.integral_prod_left
  have hQeval : (∫ s, ∫ y, K0 (s, y) ∂μY ∂μI) = ∫ y, S y ∂μY := by
    calc
      (∫ s, ∫ y, K0 (s, y) ∂μY ∂μI) = ∫ c, K0 c ∂(μI.prod μY) :=
        (integral_prod K0 hK0).symm
      _ = (∫ s, p s ∂μI) * ∫ y, S y ∂μY := by
        change (∫ c, p c.1 * S c.2 ∂(μI.prod μY)) = _
        exact integral_prod_mul p S
      _ = ∫ y, S y ∂μY := by
        rw [show (∫ s, p s ∂μI) = 1 from hpMass]
        ring
  have hInnerBound : ∀ᵐ s ∂μI,
      |(∫ y, K (s, y) ∂μY) - (∫ y, K0 (s, y) ∂μY)| ≤
        p s * (ε⁻¹ * ∫ y, W y ∂μY) := by
    filter_upwards [hK.prod_right_ae, ae_restrict_mem hI] with s hKs hs
    have hK0s : Integrable (fun y => K0 (s, y)) μY := by
      change Integrable (fun y => p s * S y) μY
      exact hS.const_mul (p s)
    have hdiff : Integrable (fun y => K (s, y) - K0 (s, y)) μY := hKs.sub hK0s
    have hnorm : Integrable (fun y => |K (s, y) - K0 (s, y)|) μY := by
      simpa only [Real.norm_eq_abs] using hdiff.norm
    have hmajor : Integrable (fun y => p s * (ε⁻¹ * W y)) μY := by
      simpa only [mul_assoc] using hW.const_mul (p s * ε⁻¹)
    have hpoint : ∀ᵐ y ∂μY,
        |K (s, y) - K0 (s, y)| ≤ p s * (ε⁻¹ * W y) := by
      filter_upwards [hKernelBound] with y hy
      exact hy s hs
    calc
      |(∫ y, K (s, y) ∂μY) - (∫ y, K0 (s, y) ∂μY)| ≤
          ∫ y, |K (s, y) - K0 (s, y)| ∂μY := by
        rw [← integral_sub hKs hK0s]
        exact abs_integral_le_integral_abs
      _ ≤ ∫ y, p s * (ε⁻¹ * W y) ∂μY := integral_mono_ae hnorm hmajor hpoint
      _ = p s * (ε⁻¹ * ∫ y, W y ∂μY) := by
        calc
          (∫ y, p s * (ε⁻¹ * W y) ∂μY) =
              (p s * ε⁻¹) * ∫ y, W y ∂μY := by
            simp only [show (fun y => p s * (ε⁻¹ * W y)) =
                (fun y => (p s * ε⁻¹) * W y) from by funext y; ring]
            exact integral_const_mul (p s * ε⁻¹) W
          _ = p s * (ε⁻¹ * ∫ y, W y ∂μY) := by ring
  have houterMajor : Integrable
      (fun s => p s * (ε⁻¹ * ∫ y, W y ∂μY)) μI := by
    simpa only [mul_comm] using hp.mul_const (ε⁻¹ * ∫ y, W y ∂μY)
  have houterDiff : Integrable
      (fun s => (∫ y, K (s, y) ∂μY) - (∫ y, K0 (s, y) ∂μY)) μI :=
    hPouter.sub hQouter
  have hOuter :
      |(∫ s, ∫ y, K (s, y) ∂μY ∂μI) - (∫ y, S y ∂μY)| ≤
        ε⁻¹ * ∫ y, W y ∂μY := by
    rw [← hQeval]
    calc
      |(∫ s, ∫ y, K (s, y) ∂μY ∂μI) -
          (∫ s, ∫ y, K0 (s, y) ∂μY ∂μI)| =
          |∫ s, (∫ y, K (s, y) ∂μY) - (∫ y, K0 (s, y) ∂μY) ∂μI| := by
        rw [integral_sub hPouter hQouter]
      _ ≤ ∫ s, |(∫ y, K (s, y) ∂μY) - (∫ y, K0 (s, y) ∂μY)| ∂μI :=
        abs_integral_le_integral_abs
      _ ≤ ∫ s, p s * (ε⁻¹ * ∫ y, W y ∂μY) ∂μI :=
        integral_mono_ae houterDiff.norm houterMajor hInnerBound
      _ = ε⁻¹ * ∫ y, W y ∂μY := by
        rw [integral_mul_const, hpMass]
        ring
  have hBtotal : (∫ c in A ×ˢ Y, B c ∂volume) = ∫ y, W y ∂μY := by
    rw [Measure.volume_eq_prod ℝ (EuclideanSpace ℝ (Fin m)),
      ← Measure.prod_restrict A Y]
    simpa only [W] using (integral_prod_symm B hBprod)
  change |(∫ s, ∫ y, K (s, y) ∂μY ∂μI) - ∫ y, S y ∂μY| ≤ _
  calc
    |(∫ s, ∫ y, K (s, y) ∂μY ∂μI) - ∫ y, S y ∂μY| ≤
        ε⁻¹ * ∫ y, W y ∂μY := hOuter
    _ = (∫ c in A ×ˢ Y, B c ∂volume) / ε := by
      rw [← hBtotal, div_eq_mul_inv]
      ring

end GKEK.Internal.Diffusive
