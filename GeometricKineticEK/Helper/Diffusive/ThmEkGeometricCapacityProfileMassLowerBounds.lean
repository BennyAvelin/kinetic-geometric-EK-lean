/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Helper.Diffusive.CgLemFixedComparisonPolynomialLowerBound

/-! # Polynomial lower bounds for the two profile masses -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open MeasureTheory

private theorem fixedProfileSublevelLowerBound {N : ℕ}
    (F : EuclideanSpace ℝ (Fin N) → ℝ) (r₀ rstar : ℝ)
    (hr : 0 < rstar ∧ rstar < r₀) (hFconv : ConvexOn ℝ Set.univ F)
    (hFnonneg : ∀ x, 0 ≤ F x) (hFzero : F 0 = 0)
    (hFbounded : Bornology.IsBounded {x | F x < r₀}) :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ →
      c * ε ^ N ≤ ∫ x in {x | F x < rstar}, Real.exp (-F x / ε) := by
  let K : Set (EuclideanSpace ℝ (Fin N)) := {x | F x < rstar}
  let V : Set (EuclideanSpace ℝ (Fin N)) := {x | F x < r₀}
  have hFcont : Continuous F := continuousOn_univ.mp (hFconv.continuousOn isOpen_univ)
  have hKopen : IsOpen K := by
    simpa [K] using isOpen_lt hFcont continuous_const
  have hVopen : IsOpen V := by
    simpa [V] using isOpen_lt hFcont continuous_const
  have hKbounded : Bornology.IsBounded K := by
    apply hFbounded.subset
    intro x hx
    change F x < r₀
    exact lt_trans hx hr.2
  have hKconvex : Convex ℝ K := by
    simpa [K] using hFconv.quasiconvexOn.convex_lt rstar
  have hVconvex : Convex ℝ V := by
    simpa [V] using hFconv.quasiconvexOn.convex_lt r₀
  have hKzero : (0 : EuclideanSpace ℝ (Fin N)) ∈ K := by
    change F 0 < rstar
    rw [hFzero]
    exact hr.1
  have hKclosure : closure K ⊆ V := by
    have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin N) | F x ≤ rstar} :=
      isClosed_le hFcont continuous_const
    have hsubset : K ⊆ {x : EuclideanSpace ℝ (Fin N) | F x ≤ rstar} := by
      intro x hx
      change F x < rstar at hx
      exact le_of_lt hx
    have hclosure : closure K ⊆ {x : EuclideanSpace ℝ (Fin N) | F x ≤ rstar} :=
      closure_minimal hsubset hclosed
    intro x hx
    change F x < r₀
    exact lt_of_le_of_lt (hclosure hx) hr.2
  have hFV : ConvexOn ℝ V F := hFconv.subset (Set.subset_univ V) hVconvex
  exact fixedComparison_polynomialLowerBound K V hKopen hKbounded hKconvex hKzero
    hVopen hKclosure hVconvex F hFV (fun x _ => hFnonneg x) hFzero

private abbrev oneDimensionalEuclidean := EuclideanSpace ℝ (Fin 1)

private def oneDimensionalCoordinate : oneDimensionalEuclidean ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
    (MeasurableEquiv.funUnique (Fin 1) ℝ)

private theorem oneDimensionalCoordinate_measurePreserving :
    MeasurePreserving oneDimensionalCoordinate volume volume := by
  exact (PiLp.volume_preserving_ofLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)

private theorem oneDimensionalEuclidean_norm (x : oneDimensionalEuclidean) :
    ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Real.norm_eq_abs,
    add_zero, Real.sqrt_sq_eq_abs, abs_abs]

private def oneDimensionalCoordinateLinear : oneDimensionalEuclidean →ₗ[ℝ] ℝ where
  toFun := fun x => x 0
  map_add' x y := by simp
  map_smul' c x := by simp

@[simp] private theorem oneDimensionalCoordinateLinear_apply (x : oneDimensionalEuclidean) :
    oneDimensionalCoordinateLinear x = x 0 := rfl

private theorem oneDimensionalCoordinate_apply (x : oneDimensionalEuclidean) :
    oneDimensionalCoordinate x = x 0 := by
  simp [oneDimensionalCoordinate]

/-- The profile mass lower bounds step in the proof of Theorem (thm:ek-geometric-capacity): the
longitudinal and transverse profile Gibbs masses have fixed polynomial lower bounds for all
sufficiently small positive temperatures. -/
theorem profileMassLowerBounds {d : ℕ} (hd : 0 < d)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (r₀ rstar : ℝ) (hr : 0 < rstar ∧ 4 * rstar < r₀)
    (hgconv : ConvexOn ℝ Set.univ g) (hGconv : ConvexOn ℝ Set.univ G)
    (hgnonneg : ∀ s, 0 ≤ g s) (hGnonneg : ∀ y, 0 ≤ G y)
    (hgzero : g 0 = 0) (hGzero : G 0 = 0)
    (hgbounded : Bornology.IsBounded {s | g s < r₀})
    (hGBounded : Bornology.IsBounded {y | G y < r₀}) :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ →
      c * ε ≤ ∫ s in {s | g s < 4 * rstar}, Real.exp (-g s / ε) ∧
      c * ε ^ (2 * d - 1) ≤
        ∫ y in {y | G y < rstar}, Real.exp (-G y / ε) := by
  have hdim : 0 < 2 * d - 1 := by omega
  have hrstar₀ : rstar < r₀ := by
    linarith [hr.1, hr.2]
  obtain ⟨cg, εg, hcg, hεg, hgLower⟩ :=
    fixedProfileSublevelLowerBound (g ∘ oneDimensionalCoordinateLinear)
      r₀ rstar ⟨hr.1, hrstar₀⟩
      (by simpa [Function.comp_def] using hgconv.comp_linearMap oneDimensionalCoordinateLinear)
      (fun x => hgnonneg (oneDimensionalCoordinateLinear x))
      (by simpa using hgzero)
      (by
        rcases isBounded_iff_forall_norm_le.mp hgbounded with ⟨C, hC⟩
        apply isBounded_iff_forall_norm_le.mpr
        refine ⟨C, ?_⟩
        intro x hx
        have hx' : g (oneDimensionalCoordinateLinear x) < r₀ := by
          simpa [Function.comp_def] using hx
        have hcoord := hC (oneDimensionalCoordinateLinear x) hx'
        rw [oneDimensionalEuclidean_norm]
        change |x 0| ≤ C
        have hcoordEq : oneDimensionalCoordinateLinear x = x 0 := rfl
        rw [hcoordEq] at hcoord
        exact hcoord)
  obtain ⟨cG, εG, hcG, hεG, hGLower⟩ :=
    fixedProfileSublevelLowerBound G r₀ rstar ⟨hr.1, hrstar₀⟩
      hGconv hGnonneg hGzero hGBounded
  let c := min cg cG
  let ε₀ := min εg εG
  refine ⟨c, ε₀, lt_min hcg hcG, lt_min hεg hεG, ?_⟩
  intro ε hε hε₀
  have hεpow : 0 < ε ^ (2 * d - 1) := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hdim.ne'
    rw [hn, pow_succ]
    exact mul_pos (pow_pos hε n) hε
  have hεg' : ε < εg := lt_of_lt_of_le hε₀ (min_le_left _ _)
  have hεG' : ε < εG := lt_of_lt_of_le hε₀ (min_le_right _ _)
  have hgLower' := hgLower ε hε hεg'
  have hGLower' := hGLower ε hε hεG'
  have hcoordIntegral :
      (∫ x in {x : oneDimensionalEuclidean |
          (g ∘ oneDimensionalCoordinateLinear) x < rstar},
        Real.exp (-(g ∘ oneDimensionalCoordinateLinear) x / ε)) =
      ∫ s in {s : ℝ | g s < rstar}, Real.exp (-g s / ε) := by
      simpa [oneDimensionalCoordinate_apply, Function.comp_apply] using
      (oneDimensionalCoordinate_measurePreserving.setIntegral_preimage_emb
        oneDimensionalCoordinate.measurableEmbedding
        (fun s : ℝ => Real.exp (-g s / ε)) {s | g s < rstar})
  have htargetBounded : Bornology.IsBounded {s : ℝ | g s < 4 * rstar} := by
    apply hgbounded.subset
    intro s hs
    change g s < 4 * rstar at hs
    exact lt_trans hs (by nlinarith [hr.1, hr.2])
  have hgcont : Continuous g := continuousOn_univ.mp (hgconv.continuousOn isOpen_univ)
  have hExpCont : Continuous (fun s : ℝ => Real.exp (-g s / ε)) := by fun_prop
  have hExpMeas : AEStronglyMeasurable (fun s : ℝ => Real.exp (-g s / ε))
      (volume.restrict {s : ℝ | g s < 4 * rstar}) := hExpCont.aestronglyMeasurable
  have hExpBound : ∀ᵐ s ∂(volume.restrict {s : ℝ | g s < 4 * rstar}),
      ‖Real.exp (-g s / ε)‖ ≤ 1 := by
    filter_upwards with s
    have harg : -g s / ε ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hgnonneg s)) hε.le
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using
      (Real.exp_le_one_iff.mpr harg)
  have htargetInt : IntegrableOn (fun s : ℝ => Real.exp (-g s / ε))
      {s | g s < 4 * rstar} volume :=
    IntegrableOn.of_bound htargetBounded.measure_lt_top hExpMeas 1 hExpBound
  have hExpNonneg : 0 ≤ᵐ[volume.restrict {s : ℝ | g s < 4 * rstar}]
      (fun s : ℝ => Real.exp (-g s / ε)) := by
    filter_upwards with s
    exact le_of_lt (Real.exp_pos _)
  have hsub : {s : ℝ | g s < rstar} ≤ᵐ[volume] {s | g s < 4 * rstar} := by
    apply Filter.Eventually.of_forall
    intro s hs
    change g s < rstar at hs
    exact lt_trans hs (by nlinarith [hr.1])
  constructor
  · calc
      c * ε ≤ cg * ε :=
        mul_le_mul_of_nonneg_right (min_le_left cg cG) hε.le
      _ ≤ ∫ x in {x : oneDimensionalEuclidean |
          (g ∘ oneDimensionalCoordinateLinear) x < rstar},
          Real.exp (-(g ∘ oneDimensionalCoordinateLinear) x / ε) := by
            simpa only [pow_one] using hgLower'
      _ = ∫ s in {s : ℝ | g s < rstar}, Real.exp (-g s / ε) := hcoordIntegral
      _ ≤ ∫ s in {s | g s < 4 * rstar}, Real.exp (-g s / ε) :=
        setIntegral_mono_set htargetInt hExpNonneg hsub
  · calc
      c * ε ^ (2 * d - 1) ≤ cG * ε ^ (2 * d - 1) :=
        mul_le_mul_of_nonneg_right (min_le_right cg cG)
          hεpow.le
      _ ≤ ∫ y in {y | G y < rstar}, Real.exp (-G y / ε) := hGLower'

end GKEK.Internal.Diffusive
