/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsNorm.RemainderError
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsNorm.CutoffTail
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsNorm.AverageBound

/-! The normalized coordinate average for the kinetic Cauchy--Schwarz trial field. -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open Filter MeasureTheory Topology

/-- A step in the proof of equation (cp:eq:kinetic-cs-norm): the remainder comparison and
cutoff-tail estimate imply that the normalized cutoff average tends to one. -/
theorem kineticCsNormCoordinateAverage {N : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin N))) (hKo : IsOpen K)
    (hKb : Bornology.IsBounded K) (hKc : Convex ℝ K)
    (hK0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ K)
    (f R : EuclideanSpace ℝ (Fin N) → ℝ) (hf : ConvexOn ℝ Set.univ f)
    (hfn : ∀ x, 0 ≤ f x) (hf0 : f 0 = 0) (hR : Continuous R)
    (hRb : ∀ x ∈ K, |R x| ≤ f x / 8)
    (hRs : ∀ η : ℝ, 0 < η → ∃ t : ℝ, 0 < t ∧
      ∀ x ∈ K, f x ≤ t → |R x| ≤ η * f x)
    (t : ℝ → ℝ) (ht : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < t ε)
    (htRatio : Tendsto (fun ε => t ε / ε) (𝓝[>] (0 : ℝ)) atTop)
    (w : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (hw : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Continuous (w ε) ∧
      (∀ x ∈ K, w ε x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ K, f x ≤ t ε → w ε x = 1)) :
    Tendsto
      (fun ε =>
        (∫ x in K,
          w ε x * Real.exp (-R x / ε) * Real.exp (-f x / ε)) /
          (∫ x in K, Real.exp (-f x / ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let Z : ℝ → ℝ := fun ε => ∫ x in K, Real.exp (-f x / ε)
  let M : ℝ → ℝ := fun ε =>
    ∫ x in K, w ε x * Real.exp (-R x / ε) * Real.exp (-f x / ε)
  let E : ℝ → ℝ := fun ε =>
    ∫ x in K, |Real.exp (-R x / ε) - 1| * Real.exp (-f x / ε)
  let T : ℝ → ℝ := fun ε =>
    ∫ x in {x ∈ K | t ε < f x}, Real.exp (-f x / ε)
  have hRem := kineticCsNormRemainderError K hKo hKb hKc hK0 f R hf hfn hf0
    hR.measurable hRb hRs
  have hZ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Z ε := by
    simpa only [Z] using hRem.1
  have hE : Tendsto (fun ε => E ε / Z ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [E, Z] using hRem.2
  have hfK : ConvexOn ℝ K f := hf.subset (Set.subset_univ K) hKc
  have hT : Tendsto (fun ε => T ε / Z ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [T, Z] using
      (kineticCsNormCutoffTail K hKo hKc hK0 f hfK
        (fun x _ => hfn x) hf0 hZ t ht htRatio)
  have hfcontOn : ContinuousOn f Set.univ := hf.continuousOn isOpen_univ
  have hfcont : Continuous f := continuousOn_univ.mp hfcontOn
  have hMZ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |M ε - Z ε| ≤ E ε + T ε := by
    filter_upwards [hw, self_mem_nhdsWithin] with ε hW hε
    have hbound := kineticCsNormAverageBound K hKo.measurableSet hKb f R (w ε)
      hfcont hR hW.1 hW.2.1 (t ε) ε hε hW.2.2
    simpa only [M, Z, E, T] using hbound
  have hError : Tendsto (fun ε => E ε / Z ε + T ε / Z ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hE.add hT
  have hQ : Tendsto (fun ε => |M ε - Z ε| / Z ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply squeeze_zero'
    · filter_upwards [hZ] with ε hZε
      exact div_nonneg (abs_nonneg _) hZε.le
    · filter_upwards [hZ, hMZ] with ε hZε hMZε
      calc
        |M ε - Z ε| / Z ε ≤ (E ε + T ε) / Z ε :=
          (div_le_div_iff_of_pos_right hZε).2 hMZε
        _ = E ε / Z ε + T ε / Z ε := add_div _ _ _
    · exact hError
  let Q : ℝ → ℝ := fun ε => M ε / Z ε
  have hNorm : Tendsto (fun ε => ‖Q ε - 1‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hEq : (fun ε => |M ε - Z ε| / Z ε) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun ε => ‖Q ε - 1‖) := by
      filter_upwards [hZ] with ε hZε
      dsimp [Q]
      calc
        |M ε - Z ε| / Z ε = |(M ε - Z ε) / Z ε| := by
          rw [abs_div, abs_of_pos hZε]
        _ = |M ε / Z ε - 1| := by
          congr 1
          field_simp [ne_of_gt hZε]
        _ = ‖M ε / Z ε - 1‖ := (Real.norm_eq_abs _).symm
    exact hQ.congr' hEq
  have hQone : Tendsto Q (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hNorm
  simpa only [Q, M, Z] using hQone

end GKEK.Internal.Diffusive
