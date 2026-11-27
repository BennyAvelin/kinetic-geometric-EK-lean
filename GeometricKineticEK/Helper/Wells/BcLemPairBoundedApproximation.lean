/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
import GeometricKineticEK.Helper.Wells.BcLemPairBoundedApproximation.CapDerivativeConvergence
import GeometricKineticEK.Helper.Wells.BcLemPairBoundedApproximation.CoordinateSubsequence
import GeometricKineticEK.Helper.Wells.BcLemPairBoundedApproximation.L2Diagonal
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Coordinates
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.MeasureTheory.Function.UnifTight

/-!
# Bounded smooth approximation in a cube

The approximation step in the bounded approximation step in the proof of the extension of the moment
pairing to bounded H₀¹ tests. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal

namespace GKEK.Internal.Wells

private theorem pairPositionCube_isOpen {d : ℕ} (c : GKEK.Pos d) (r : ℝ) :
    IsOpen {x : GKEK.Pos d | ∀ i : Fin d, |x i - c i| < r} := by
  have hcoord (i : Fin d) : Continuous (fun x : GKEK.Pos d => x i) := by
    change Continuous (fun x : PiLp 2 (fun _ : Fin d => ℝ) => x.ofLp i)
    exact PiLp.continuous_apply 2 _ i
  have hi (i : Fin d) : IsOpen {x : GKEK.Pos d | |x i - c i| < r} :=
    isOpen_lt (continuous_abs.comp ((hcoord i).sub continuous_const)) continuous_const
  have hset : {x : GKEK.Pos d | ∀ i : Fin d, |x i - c i| < r} =
      ⋂ i : Fin d, {x : GKEK.Pos d | |x i - c i| < r} := by
    ext x
    simp
  rw [hset]
  exact isOpen_iInter_of_finite hi

private theorem pair_eLpNorm_le_sum_components {d : ℕ} {μ : Measure (GKEK.Pos d)}
    (f : GKEK.Pos d → GKEK.Pos d) (hf : MemLp f (2 : ℝ≥0∞) μ) :
    eLpNorm f 2 μ ≤ ∑ j : Fin d, eLpNorm (fun x => f x j) 2 μ := by
  have hpoint (x : GKEK.Pos d) : ‖f x‖ ≤ ∑ j : Fin d, |f x j| := by
    let v : GKEK.Pos d := ∑ j : Fin d, EuclideanSpace.single j (f x j)
    have hdecomp : f x = v := by
      ext i
      simp [v]
    calc
      ‖f x‖ = ‖v‖ := congrArg norm hdecomp
      _ ≤ ∑ j : Fin d, ‖EuclideanSpace.single j (f x j)‖ := by
        change ‖∑ j : Fin d, EuclideanSpace.single j (f x j)‖ ≤ _
        exact norm_sum_le _ _
      _ = ∑ j : Fin d, |f x j| := by simp [EuclideanSpace.single]
  have hsum_nonneg (x : GKEK.Pos d) : 0 ≤ ∑ j : Fin d, |f x j| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc
    eLpNorm f 2 μ ≤ eLpNorm (fun x => ∑ j : Fin d, |f x j|) 2 μ := by
      apply eLpNorm_mono hf.aestronglyMeasurable
      intro x
      rw [Real.norm_of_nonneg (hsum_nonneg x)]
      exact hpoint x
    _ ≤ ∑ j : Fin d, eLpNorm (fun x => |f x j|) 2 μ := by
      have hsumfun : (fun x => ∑ j : Fin d, |f x j|) =
          ∑ j : Fin d, fun x => |f x j| := by
        funext x
        simp
      rw [hsumfun]
      exact eLpNorm_sum_le (μ := μ) (p := (2 : ℝ≥0∞)) (by norm_num)
    _ = ∑ j : Fin d, eLpNorm (fun x => f x j) 2 μ := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj : Continuous (fun x : GKEK.Pos d => x j) := by
        change Continuous (fun x : PiLp 2 (fun _ : Fin d => ℝ) => x.ofLp j)
        exact PiLp.continuous_apply 2 _ j
      have hcoord : AEStronglyMeasurable (fun x => f x j) μ :=
        hj.comp_aestronglyMeasurable hf.aestronglyMeasurable
      have habs : AEStronglyMeasurable (fun x => |f x j|) μ :=
        continuous_abs.comp_aestronglyMeasurable hcoord
      exact eLpNorm_congr_norm_ae habs hcoord
        (Filter.Eventually.of_forall fun x => by simp)

private theorem pair_indicator_value_memLp {d : ℕ} (Q : Set (GKEK.Pos d))
    (hQ : IsOpen Q) (W : GKEK.Pos d → GKEK.Pos d)
    (DW : Fin d → Fin d → GKEK.Pos d → ℝ)
    (hW : GKEK.Internal.Wells.HasH01Closure Q W DW) :
    (∀ i, MemLp (Q.indicator (fun x => W x i)) (2 : ℝ≥0∞) volume) ∧
      ∀ i j, MemLp (Q.indicator (DW i j)) (2 : ℝ≥0∞) volume := by
  rcases hW with ⟨ψ, hψ, hvalue, hderiv⟩
  have hQm : MeasurableSet Q := hQ.measurableSet
  have hvalue' (i : Fin d) :
      Tendsto (fun n => eLpNorm
        ((fun x => Q.indicator (ψ n i) x) -
          (fun x => Q.indicator (fun y => W y i) x))
        (2 : ℝ≥0∞) volume) atTop (𝓝 0) := by
    have heq (n : ℕ) :
        (fun x => Q.indicator (ψ n i) x - Q.indicator (fun y => W y i) x) =
          Q.indicator (fun x => ψ n i x - W x i) := by
      funext x
      by_cases hx : x ∈ Q <;> simp [hx]
    have hnorm (n : ℕ) :
        eLpNorm ((fun x => Q.indicator (ψ n i) x) -
          (fun x => Q.indicator (fun y => W y i) x)) (2 : ℝ≥0∞) volume =
          eLpNorm (fun x => ψ n i x - W x i) (2 : ℝ≥0∞) (volume.restrict Q) := by
      calc
        _ = eLpNorm (Q.indicator (fun x => ψ n i x - W x i)) (2 : ℝ≥0∞) volume := by
          congr 1
          exact heq n
        _ = _ := eLpNorm_indicator_eq_eLpNorm_restrict hQm.nullMeasurableSet
    simpa only [hnorm] using hvalue i
  have hderiv' (i j : Fin d) :
      Tendsto (fun n => eLpNorm
        ((fun x => Q.indicator
          (fun y => fderiv ℝ (ψ n i) y (EuclideanSpace.single j 1)) x) -
          Q.indicator (DW i j)) (2 : ℝ≥0∞) volume) atTop (𝓝 0) := by
    have heq (n : ℕ) :
        (fun x => Q.indicator (fun y => fderiv ℝ (ψ n i) y
          (EuclideanSpace.single j 1)) x - Q.indicator (DW i j) x) =
          Q.indicator (fun x => fderiv ℝ (ψ n i) x (EuclideanSpace.single j 1) -
            DW i j x) := by
      funext x
      by_cases hx : x ∈ Q <;> simp [hx]
    have hnorm (n : ℕ) :
        eLpNorm
          ((fun x => Q.indicator
            (fun y => fderiv ℝ (ψ n i) y (EuclideanSpace.single j 1)) x) -
            Q.indicator (DW i j)) (2 : ℝ≥0∞) volume =
          eLpNorm (fun x => fderiv ℝ (ψ n i) x (EuclideanSpace.single j 1) -
            DW i j x) (2 : ℝ≥0∞) (volume.restrict Q) := by
      calc
        _ = eLpNorm (Q.indicator (fun x => fderiv ℝ (ψ n i) x
          (EuclideanSpace.single j 1) - DW i j x)) (2 : ℝ≥0∞) volume := by
          congr 1
          exact heq n
        _ = _ := eLpNorm_indicator_eq_eLpNorm_restrict hQm.nullMeasurableSet
    simpa only [hnorm] using hderiv i j
  constructor
  · intro i
    apply Lp.memLp_of_cauchy_tendsto (p := (2 : ℝ≥0∞)) (by norm_num)
      (f := fun n x => Q.indicator (fun y => ψ n i y) x)
      (f_lim := fun x => Q.indicator (fun y => W y i) x)
    · intro n
      exact ((hψ n i).1.continuous.memLp_of_hasCompactSupport (hψ n i).2.1).indicator
        hQm.nullMeasurableSet
    · simpa only [Pi.sub_apply] using hvalue' i
  · intro i j
    apply Lp.memLp_of_cauchy_tendsto (p := (2 : ℝ≥0∞)) (by norm_num)
      (f := fun n x => Q.indicator
        (fun y => fderiv ℝ (ψ n i) y (EuclideanSpace.single j 1)) x)
      (f_lim := Q.indicator (DW i j))
    · intro n
      have hsupp : HasCompactSupport
          (fun x => fderiv ℝ (ψ n i) x (EuclideanSpace.single j 1)) := by
        exact HasCompactSupport.fderiv_apply ℝ (hψ n i).2.1
          (EuclideanSpace.single j 1)
      have hcont : Continuous
          (fun x => fderiv ℝ (ψ n i) x (EuclideanSpace.single j 1)) :=
        ((hψ n i).1.continuous_fderiv (by simp)).clm_apply continuous_const
      exact (hcont.memLp_of_hasCompactSupport hsupp).indicator hQm.nullMeasurableSet
    · simpa only [Pi.sub_apply] using hderiv' i j

/-- The zero extensions of a field in the cube's `H₀¹` closure and of its weak derivatives are
ambient `L²` functions. This is the integrability part of the bounded approximation step in the
proof of the extension of the moment pairing to bounded H₀¹ tests, sourced. -/
theorem bc_pair_bounded_approximation_memLp {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    (W : GKEK.Pos d → GKEK.Pos d)
    (DW : Fin d → Fin d → GKEK.Pos d → ℝ)
    (hW_H01 : GKEK.Internal.Wells.HasH01Closure Q W DW) :
    (∀ i, MemLp (Q.indicator (fun x => W x i)) (2 : ℝ≥0∞) volume) ∧
      ∀ i j, MemLp (Q.indicator (DW i j)) (2 : ℝ≥0∞) volume := by
  have hQopen : IsOpen Q := by
    rw [hQ]
    exact pairPositionCube_isOpen c (ℓ / 2)
  exact pair_indicator_value_memLp Q hQopen W DW hW_H01

private theorem pair_tendsto_integral_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : ℕ → α → ℝ) (fLim g : α → ℝ)
    (hf : ∀ n, MemLp (f n) (2 : ℝ≥0∞) μ) (hfLim : MemLp fLim (2 : ℝ≥0∞) μ)
    (hg : MemLp g (2 : ℝ≥0∞) μ)
    (hconv : Tendsto (fun n => eLpNorm (f n - fLim) (2 : ℝ≥0∞) μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x * g x ∂μ) atTop (𝓝 (∫ x, fLim x * g x ∂μ)) := by
  let u : ℕ → Lp ℝ (2 : ℝ≥0∞) μ := fun n => (hf n).toLp (f n)
  let uLim : Lp ℝ (2 : ℝ≥0∞) μ := hfLim.toLp fLim
  have hu : Tendsto u atTop (𝓝 uLim) := by
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf fLim hfLim).2 hconv
  have hpair : Tendsto (fun n => (u n, hg.toLp g)) atTop (𝓝 (uLim, hg.toLp g)) := by
    simpa only [nhds_prod_eq] using hu.prodMk (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => hg.toLp g) atTop (𝓝 (hg.toLp g)))
  have hinner : Tendsto (fun n => ⟪u n, hg.toLp g⟫_ℝ) atTop
      (𝓝 ⟪uLim, hg.toLp g⟫_ℝ) :=
    (continuous_inner.tendsto (uLim, hg.toLp g)).comp hpair
  have hterm (n : ℕ) : ⟪u n, hg.toLp g⟫_ℝ = ∫ x, f n x * g x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hf n).coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    simp [u, hfx, hgx, mul_comm]
  have htermLim : ⟪uLim, hg.toLp g⟫_ℝ = ∫ x, fLim x * g x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hfLim.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    simp [uLim, hfx, hgx, mul_comm]
  simpa only [hterm, htermLim] using hinner

private theorem pair_indicator_eq_self_of_tsupport_subset {α : Type*} [TopologicalSpace α]
    {Q : Set α} {f : α → ℝ} (h : tsupport f ⊆ Q) : Q.indicator f = f := by
  funext x
  by_cases hx : x ∈ Q
  · simp [hx]
  · have hfx : f x = 0 := by
      by_contra hne
      exact hx (h (subset_tsupport f (by simpa [Function.mem_support] using hne)))
    simp [hx, hfx]

/-- The zero extension of a field in `HasH01Closure` has the asserted global weak partial
derivatives. This is the weak-derivative clause of the bounded approximation step in the proof of
the extension of the moment pairing to bounded H₀¹ tests, sourced. -/
theorem bc_pair_bounded_approximation_weakDerivative {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    (W : GKEK.Pos d → GKEK.Pos d)
    (DW : Fin d → Fin d → GKEK.Pos d → ℝ)
    (hW_H01 : GKEK.Internal.Wells.HasH01Closure Q W DW) :
    ∀ i j (φ : GKEK.Pos d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, (Q.indicator (fun y => W y i) x) *
          fderiv ℝ φ x (EuclideanSpace.single j 1) ∂volume =
        -∫ x, (Q.indicator (DW i j) x) * φ x ∂volume := by
  rcases hW_H01 with ⟨ψ, hψ, hvalue, hderiv⟩
  have hQopen : IsOpen Q := by
    rw [hQ]
    exact pairPositionCube_isOpen c (ℓ / 2)
  have hQm : MeasurableSet Q := hQopen.measurableSet
  have hvalue' (i : Fin d) :
      Tendsto (fun n => eLpNorm
        ((fun x => Q.indicator (ψ n i) x) - Q.indicator (fun y => W y i))
        (2 : ℝ≥0∞) volume) atTop (𝓝 0) := by
    have heq (n : ℕ) :
        (fun x => Q.indicator (ψ n i) x - Q.indicator (fun y => W y i) x) =
          Q.indicator (fun x => ψ n i x - W x i) := by
      funext x
      by_cases hx : x ∈ Q <;> simp [hx]
    have hnorm (n : ℕ) :
        eLpNorm ((fun x => Q.indicator (ψ n i) x) - Q.indicator (fun y => W y i))
          (2 : ℝ≥0∞) volume =
        eLpNorm (fun x => ψ n i x - W x i) (2 : ℝ≥0∞) (volume.restrict Q) := by
      calc
        _ = eLpNorm (Q.indicator (fun x => ψ n i x - W x i)) (2 : ℝ≥0∞) volume := by
          congr 1
          exact heq n
        _ = _ := eLpNorm_indicator_eq_eLpNorm_restrict hQm.nullMeasurableSet
    simpa only [hnorm] using hvalue i
  have hderiv' (i j : Fin d) :
      Tendsto (fun n => eLpNorm
        ((fun x => Q.indicator (fun y =>
          fderiv ℝ (ψ n i) y (EuclideanSpace.single j 1)) x) - Q.indicator (DW i j))
        (2 : ℝ≥0∞) volume) atTop (𝓝 0) := by
    have heq (n : ℕ) :
        (fun x => Q.indicator
          (fun y => fderiv ℝ (ψ n i) y (EuclideanSpace.single j 1)) x -
          Q.indicator (DW i j) x) =
          Q.indicator (fun x => fderiv ℝ (ψ n i) x (EuclideanSpace.single j 1) - DW i j x) := by
      funext x
      by_cases hx : x ∈ Q <;> simp [hx]
    have hnorm (n : ℕ) :
        eLpNorm
          ((fun x => Q.indicator (fun y =>
            fderiv ℝ (ψ n i) y (EuclideanSpace.single j 1)) x) - Q.indicator (DW i j))
          (2 : ℝ≥0∞) volume =
        eLpNorm (fun x => fderiv ℝ (ψ n i) x (EuclideanSpace.single j 1) - DW i j x)
          (2 : ℝ≥0∞) (volume.restrict Q) := by
      calc
        _ = eLpNorm (Q.indicator (fun x =>
          fderiv ℝ (ψ n i) x (EuclideanSpace.single j 1) - DW i j x))
            (2 : ℝ≥0∞) volume := by
            congr 1
            exact heq n
        _ = _ := eLpNorm_indicator_eq_eLpNorm_restrict hQm.nullMeasurableSet
    simpa only [hnorm] using hderiv i j
  have hMem := pair_indicator_value_memLp Q hQopen W DW
    (by exact ⟨ψ, hψ, hvalue, hderiv⟩)
  intro i j φ hφ hφc
  let e : GKEK.Pos d := EuclideanSpace.single j 1
  let dφ : GKEK.Pos d → ℝ := fun x => fderiv ℝ φ x e
  have hdφc : HasCompactSupport dφ := hφc.fderiv_apply ℝ e
  have hdφ : Continuous dφ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφMem : MemLp dφ (2 : ℝ≥0∞) volume := hdφ.memLp_of_hasCompactSupport hdφc
  have hψMem (n : ℕ) : MemLp (fun x => Q.indicator (ψ n i) x) (2 : ℝ≥0∞) volume := by
    exact ((hψ n i).1.continuous.memLp_of_hasCompactSupport (hψ n i).2.1).indicator
      hQm.nullMeasurableSet
  have hDψMem (n : ℕ) :
      MemLp (fun x => Q.indicator (fun y => fderiv ℝ (ψ n i) y e) x)
        (2 : ℝ≥0∞) volume := by
    have hs : HasCompactSupport (fun x => fderiv ℝ (ψ n i) x e) :=
      (hψ n i).2.1.fderiv_apply ℝ e
    have hc : Continuous (fun x => fderiv ℝ (ψ n i) x e) :=
      ((hψ n i).1.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (hc.memLp_of_hasCompactSupport hs).indicator hQm.nullMeasurableSet
  have hψ0 (n : ℕ) : Q.indicator (ψ n i) = ψ n i :=
    pair_indicator_eq_self_of_tsupport_subset (hψ n i).2.2
  have hDψ0 (n : ℕ) : Q.indicator (fun x => fderiv ℝ (ψ n i) x e) =
      (fun x => fderiv ℝ (ψ n i) x e) :=
    pair_indicator_eq_self_of_tsupport_subset <|
      (tsupport_fderiv_apply_subset ℝ e).trans (hψ n i).2.2
  have hψDψInt (n : ℕ) :
      Integrable (fun x => fderiv ℝ (ψ n i) x e * φ x) volume := by
    have hc := ((hψ n i).1.continuous_fderiv (by simp)).clm_apply
      (continuous_const : Continuous fun _ : GKEK.Pos d => e)
    exact (hc.mul hφ.continuous).integrable_of_hasCompactSupport
      ((hψ n i).2.1.fderiv_apply ℝ e).mul_right
  have hψφDInt (n : ℕ) :
      Integrable (fun x => ψ n i x * dφ x) volume := by
    exact ((hψ n i).1.continuous.mul hdφ).integrable_of_hasCompactSupport
      ((hψ n i).2.1.mul_right)
  have hψφInt (n : ℕ) : Integrable (fun x => ψ n i x * φ x) volume := by
    exact ((hψ n i).1.continuous.mul hφ.continuous).integrable_of_hasCompactSupport
      ((hψ n i).2.1.mul_right)
  have hibp (n : ℕ) :
      ∫ x, ψ n i x * dφ x ∂volume =
        -∫ x, fderiv ℝ (ψ n i) x e * φ x ∂volume := by
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (hψDψInt n) (hψφDInt n) (hψφInt n)
      (fun x _ => (hψ n i).1.differentiable (by simp) x)
      (fun x _ => hφ.differentiable (by simp) x)
  have hleft := pair_tendsto_integral_mul
    (f := fun n x => Q.indicator (ψ n i) x) (fLim := Q.indicator (fun x => W x i))
    dφ hψMem (hMem.1 i) hdφMem (hvalue' i)
  have hright := pair_tendsto_integral_mul
    (f := fun n x => Q.indicator (fun y => fderiv ℝ (ψ n i) y e) x)
    (fLim := Q.indicator (DW i j)) φ hDψMem (hMem.2 i j)
    (hφ.continuous.memLp_of_hasCompactSupport hφc) (hderiv' i j)
  have hleft' : Tendsto (fun n => ∫ x, ψ n i x * dφ x ∂volume) atTop
      (𝓝 (∫ x, Q.indicator (fun y => W y i) x * dφ x ∂volume)) := by
    simpa only [hψ0] using hleft
  have hright' : Tendsto (fun n => ∫ x, fderiv ℝ (ψ n i) x e * φ x ∂volume) atTop
      (𝓝 (∫ x, Q.indicator (DW i j) x * φ x ∂volume)) := by
    simpa only [hDψ0] using hright
  have hleftEq :
      (fun n => ∫ x, ψ n i x * dφ x ∂volume) =
        fun n => -∫ x, fderiv ℝ (ψ n i) x e * φ x ∂volume := by
    funext n
    exact hibp n
  have hrightNeg : Tendsto
      (fun n => -∫ x, fderiv ℝ (ψ n i) x e * φ x ∂volume) atTop
      (𝓝 (-∫ x, Q.indicator (DW i j) x * φ x ∂volume)) :=
    hright'.neg
  have hleftEq' := hleftEq ▸ hleft'
  have hlimEq := tendsto_nhds_unique hleftEq' hrightNeg
  simpa [dφ, e] using hlimEq

private theorem pair_memLp_vectorGradient {d : ℕ} (Q : Set (GKEK.Pos d))
    (DW : Fin d → Fin d → GKEK.Pos d → ℝ) (i : Fin d)
    (hDW : ∀ j, MemLp (Q.indicator (DW i j)) (2 : ℝ≥0∞) volume) :
    MemLp (fun x => ∑ j : Fin d,
      Q.indicator (DW i j) x • EuclideanSpace.single j (1 : ℝ)) (2 : ℝ≥0∞) volume := by
  classical
  let g : Fin d → GKEK.Pos d → ℝ := fun j => Q.indicator (DW i j)
  have hterm (j : Fin d) : MemLp
      (fun x => g j x • EuclideanSpace.single j (1 : ℝ)) (2 : ℝ≥0∞) volume := by
    let L : ℝ →L[ℝ] GKEK.Pos d :=
      ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single j (1 : ℝ))
    simpa [g, L] using (hDW j).continuousLinearMap_comp L
  convert memLp_finsetSum (Finset.univ : Finset (Fin d)) (fun j _ => hterm j) using 1

private theorem pair_memLp_components {d : ℕ} {μ : Measure (GKEK.Pos d)}
    (f : Fin d → GKEK.Pos d → ℝ)
    (hf : ∀ i, MemLp (f i) (2 : ℝ≥0∞) μ) :
    MemLp (fun x => ∑ i : Fin d, f i x • EuclideanSpace.single i (1 : ℝ))
      (2 : ℝ≥0∞) μ := by
  classical
  have hterm (i : Fin d) : MemLp
      (fun x => f i x • EuclideanSpace.single i (1 : ℝ)) (2 : ℝ≥0∞) μ := by
    let L : ℝ →L[ℝ] GKEK.Pos d :=
      ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))
    simpa [L] using (hf i).continuousLinearMap_comp L
  exact memLp_finsetSum (Finset.univ : Finset (Fin d)) (fun i _ => hterm i)

private theorem pair_vector_basis_expansion {d : ℕ} (v : GKEK.Pos d) :
    v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
  let w : GKEK.Pos d := ∑ i : Fin d, EuclideanSpace.single i (v i)
  have hw : v = w := by
    ext i
    simp [w]
  have hterm (i : Fin d) : EuclideanSpace.single i (v i) =
      v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    by_cases hij : j = i
    · subst j
      simp
    · simp [hij]
  calc
    v = w := hw
    _ = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
      dsimp [w]
      exact Finset.sum_congr rfl (fun i _ => hterm i)

private def pairDerivativeColumn {d : ℕ} (V : GKEK.Pos d → GKEK.Pos d) (j : Fin d) :
    GKEK.Pos d → GKEK.Pos d := fun x => WithLp.toLp 2
      (fun i => fderiv ℝ (fun y => V y i) x (EuclideanSpace.single j 1))

private def pairWeakDerivativeColumn {d : ℕ} (Q : Set (GKEK.Pos d))
    (DW : Fin d → Fin d → GKEK.Pos d → ℝ) (j : Fin d) :
    GKEK.Pos d → GKEK.Pos d := fun x => WithLp.toLp 2 (fun i => Q.indicator (DW i j) x)

private theorem pair_derivativeColumn_eq_fderiv {d : ℕ} (V : GKEK.Pos d → GKEK.Pos d)
    (hV : ContDiff ℝ 1 V) (j : Fin d) :
    pairDerivativeColumn V j = fun x => fderiv ℝ V x (EuclideanSpace.single j 1) := by
  funext x
  ext i
  have hDiff : DifferentiableAt ℝ V x := hV.differentiable_one.differentiableAt
  let L : GKEK.Pos d →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toContinuousLinearMap
  have hcomp := congrArg (fun T : GKEK.Pos d →L[ℝ] ℝ => T (EuclideanSpace.single j 1))
    (ContinuousLinearMap.fderiv_comp_left (g := L) hDiff)
  have hfun : L ∘ V = fun y => V y i := by
    funext y
    simp [L]
  rw [hfun] at hcomp
  simpa [pairDerivativeColumn, L, WithLp.toLp] using hcomp

private theorem pair_zeroExtension_bound_ae {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    (W : GKEK.Pos d → GKEK.Pos d) (B : ℝ) (hB : 0 ≤ B)
    (hW_bound : ∀ᵐ x ∂(volume.restrict Q), ‖W x‖ ≤ B) :
    ∀ᵐ x ∂volume, ‖Q.indicator W x‖ ≤ B := by
  have hQopen : IsOpen Q := by
    rw [hQ]
    exact pairPositionCube_isOpen c (ℓ / 2)
  filter_upwards [(ae_restrict_iff' hQopen.measurableSet).1 hW_bound] with x hx
  by_cases hxQ : x ∈ Q
  · simpa [hxQ] using hx hxQ
  · simpa [hxQ] using hB

private theorem pair_zeroExtension_value_memLp {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    (W : GKEK.Pos d → GKEK.Pos d) (DW : Fin d → Fin d → GKEK.Pos d → ℝ)
    (hW_H01 : GKEK.Internal.Wells.HasH01Closure Q W DW) :
    MemLp (Q.indicator W) 2 volume := by
  have hmem := bc_pair_bounded_approximation_memLp c ℓ Q hQ W DW hW_H01
  let U : GKEK.Pos d → GKEK.Pos d := Q.indicator W
  have hsum := pair_memLp_components
    (fun i x => Q.indicator (fun y => W y i) x) hmem.1
  have heq : U = fun x =>
      ∑ i : Fin d, Q.indicator (fun y => W y i) x • EuclideanSpace.single i (1 : ℝ) := by
    funext x
    by_cases hxQ : x ∈ Q
    · calc
        U x = W x := by simp [U, hxQ]
        _ = ∑ i : Fin d, W x i • EuclideanSpace.single i (1 : ℝ) :=
          pair_vector_basis_expansion (W x)
        _ = ∑ i : Fin d,
            Q.indicator (fun y => W y i) x • EuclideanSpace.single i (1 : ℝ) := by
              simp [hxQ]
    · simp [U, hxQ]
  change MemLp U 2 volume
  rw [heq]
  exact hsum

private theorem pairWeakDerivativeColumn_memLp {d : ℕ} (Q : Set (GKEK.Pos d))
    (DW : Fin d → Fin d → GKEK.Pos d → ℝ) (j : Fin d)
    (hDW : ∀ i, MemLp (Q.indicator (DW i j)) 2 volume) :
    MemLp (pairWeakDerivativeColumn Q DW j) 2 volume := by
  have hsum := pair_memLp_components (fun i => Q.indicator (DW i j)) hDW
  have heq : pairWeakDerivativeColumn Q DW j = fun x =>
      ∑ i : Fin d, Q.indicator (DW i j) x • EuclideanSpace.single i (1 : ℝ) := by
    funext x
    exact pair_vector_basis_expansion (pairWeakDerivativeColumn Q DW j x)
  rw [heq]
  exact hsum

private def pairVectorApprox {d : ℕ} (ψ : ℕ → Fin d → GKEK.Pos d → ℝ)
    (n : ℕ) : GKEK.Pos d → GKEK.Pos d := fun x =>
  ∑ i : Fin d, ψ n i x • EuclideanSpace.single i (1 : ℝ)

-- This finite-dimensional assembly tracks both value and all coordinate derivative limits,
-- then extracts one a.e.-convergent subsequence; the extra budget is local to this bridge.
set_option maxHeartbeats 400000 in
private theorem pair_zeroExtension_smooth_ae_sequence {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    (W : GKEK.Pos d → GKEK.Pos d) (DW : Fin d → Fin d → GKEK.Pos d → ℝ)
    (hW : GKEK.Internal.Wells.HasH01Closure Q W DW) :
    ∃ V : ℕ → GKEK.Pos d → GKEK.Pos d,
      (∀ n, ContDiff ℝ ∞ (V n) ∧ HasCompactSupport (V n) ∧ tsupport (V n) ⊆ Q) ∧
      (∀ i, Tendsto (fun n => eLpNorm
        (fun x => Q.indicator (fun y => (V n y) i) x - Q.indicator (fun y => W y i) x)
        (2 : ℝ≥0∞) volume) atTop (𝓝 0)) ∧
      Tendsto (fun n => eLpNorm (fun x => V n x - Q.indicator W x)
        (2 : ℝ≥0∞) volume) atTop (𝓝 0) ∧
      (∀ j, Tendsto (fun n => eLpNorm
        (pairDerivativeColumn (V n) j - pairWeakDerivativeColumn Q DW j)
        (2 : ℝ≥0∞) volume) atTop (𝓝 0)) ∧
      (∀ i j, Tendsto (fun n => eLpNorm
        (fun x => fderiv ℝ (fun y => (V n y) i) x (EuclideanSpace.single j 1) -
          Q.indicator (DW i j) x) (2 : ℝ≥0∞) volume) atTop (𝓝 0)) ∧
      (∀ᵐ x ∂volume, Tendsto (fun n => V n x) atTop (𝓝 (Q.indicator W x)) ) := by
  classical
  rcases hW with ⟨ψ, hψ, hvalue, hderiv⟩
  have hQopen : IsOpen Q := by
    rw [hQ]
    exact pairPositionCube_isOpen c (ℓ / 2)
  have hQm : MeasurableSet Q := hQopen.measurableSet
  let V : ℕ → GKEK.Pos d → GKEK.Pos d := pairVectorApprox ψ
  have hcoord (n : ℕ) (i : Fin d) (x : GKEK.Pos d) : V n x i = ψ n i x := by
    simp [V, pairVectorApprox, EuclideanSpace.single, Pi.single_apply]
  have hVbasic (n : ℕ) : ContDiff ℝ ∞ (V n) ∧ HasCompactSupport (V n) ∧
      tsupport (V n) ⊆ Q := by
    have hcont : ContDiff ℝ ∞ (V n) := by
      change ContDiff ℝ ∞ (fun x =>
        ∑ i : Fin d, ψ n i x • EuclideanSpace.single i (1 : ℝ))
      exact ContDiff.sum (s := Finset.univ) (fun i _ => (hψ n i).1.smul contDiff_const)
    let K : Set (GKEK.Pos d) := ⋃ i : Fin d, tsupport (ψ n i)
    have hKc : IsCompact K := by
      apply isCompact_iUnion
      intro i
      exact (hψ n i).2.1.isCompact
    have hKQ : K ⊆ Q := by
      intro x hx
      rcases mem_iUnion.mp hx with ⟨i, hi⟩
      exact (hψ n i).2.2 hi
    have hzero (x : GKEK.Pos d) (hx : x ∉ K) : V n x = 0 := by
      ext i
      have hxi : x ∉ tsupport (ψ n i) := fun hx' => hx (mem_iUnion.mpr ⟨i, hx'⟩)
      rw [hcoord n i x]
      exact image_eq_zero_of_notMem_tsupport hxi
    have hcompact : HasCompactSupport (V n) := HasCompactSupport.intro hKc hzero
    have hsupp : Function.support (V n) ⊆ K := by
      intro x hx
      by_contra hxK
      exact hx (by simp [hzero x hxK])
    have hts : tsupport (V n) ⊆ K := closure_minimal hsupp hKc.isClosed
    exact ⟨hcont, hcompact, hts.trans hKQ⟩
  have hvalue' (i : Fin d) : Tendsto (fun n => eLpNorm
      (fun x => Q.indicator (fun y => V n y i) x - Q.indicator (fun y => W y i) x)
      (2 : ℝ≥0∞) volume) atTop (𝓝 0) := by
    have heq (n : ℕ) :
        (fun x => Q.indicator (fun y => V n y i) x - Q.indicator (fun y => W y i) x) =
          Q.indicator (fun x => ψ n i x - W x i) := by
      funext x
      by_cases hx : x ∈ Q <;> simp [hx, hcoord]
    have hnorm (n : ℕ) : eLpNorm
        (fun x => Q.indicator (fun y => V n y i) x - Q.indicator (fun y => W y i) x)
        (2 : ℝ≥0∞) volume =
        eLpNorm (fun x => ψ n i x - W x i) (2 : ℝ≥0∞) (volume.restrict Q) := by
      rw [heq, eLpNorm_indicator_eq_eLpNorm_restrict hQm.nullMeasurableSet]
    simpa only [hnorm] using hvalue i
  have hderiv' (i j : Fin d) : Tendsto (fun n => eLpNorm
      (fun x => fderiv ℝ (fun y => V n y i) x (EuclideanSpace.single j 1) -
        Q.indicator (DW i j) x) (2 : ℝ≥0∞) volume) atTop (𝓝 0) := by
    have hψc (n : ℕ) : HasCompactSupport (fun x => fderiv ℝ (ψ n i) x
        (EuclideanSpace.single j 1)) :=
      (hψ n i).2.1.fderiv_apply ℝ (EuclideanSpace.single j 1)
    have hψts (n : ℕ) : tsupport (fun x => fderiv ℝ (ψ n i) x
        (EuclideanSpace.single j 1)) ⊆ Q :=
      (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j 1)).trans
        (hψ n i).2.2
    have heq (n : ℕ) :
        (fun x => fderiv ℝ (fun y => V n y i) x (EuclideanSpace.single j 1) -
          Q.indicator (DW i j) x) =
          Q.indicator (fun x => fderiv ℝ (ψ n i) x (EuclideanSpace.single j 1) - DW i j x) := by
      funext x
      by_cases hx : x ∈ Q
      · simp [hx, show (fun y => V n y i) = ψ n i from funext fun y => hcoord n i y]
      · have hψ0 : ψ n i x = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hx ((hψ n i).2.2 hs))
        have hxD : x ∉ tsupport (fun y => fderiv ℝ (ψ n i) y
            (EuclideanSpace.single j 1)) := fun hs => hx (hψts n hs)
        have hD0 : (fun y => fderiv ℝ (ψ n i) y (EuclideanSpace.single j 1)) x = 0 :=
          image_eq_zero_of_notMem_tsupport
            (f := fun y => fderiv ℝ (ψ n i) y (EuclideanSpace.single j 1)) hxD
        simp [hx, hD0, hcoord]
    have hnorm (n : ℕ) : eLpNorm
        (fun x => fderiv ℝ (fun y => V n y i) x (EuclideanSpace.single j 1) -
          Q.indicator (DW i j) x) (2 : ℝ≥0∞) volume =
        eLpNorm (fun x => fderiv ℝ (ψ n i) x (EuclideanSpace.single j 1) - DW i j x)
          (2 : ℝ≥0∞) (volume.restrict Q) := by
      rw [heq, eLpNorm_indicator_eq_eLpNorm_restrict hQm.nullMeasurableSet]
    simpa only [hnorm] using hderiv i j
  have hderivColumn (j : Fin d) : Tendsto (fun n => eLpNorm
      (pairDerivativeColumn (V n) j - pairWeakDerivativeColumn Q DW j)
      (2 : ℝ≥0∞) volume) atTop (𝓝 0) := by
    have hscalarMem (n : ℕ) (i : Fin d) : MemLp
        (fun x => fderiv ℝ (fun y => V n y i) x (EuclideanSpace.single j 1) -
          Q.indicator (DW i j) x) (2 : ℝ≥0∞) volume := by
      have hderivMem : MemLp
          (fun x => fderiv ℝ (ψ n i) x (EuclideanSpace.single j 1))
          (2 : ℝ≥0∞) volume :=
        (((hψ n i).1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
          ((hψ n i).2.1.fderiv_apply ℝ (EuclideanSpace.single j 1))
      have hDWmem := (bc_pair_bounded_approximation_memLp c ℓ Q hQ W DW
        ⟨ψ, hψ, hvalue, hderiv⟩).2 i j
      have heq (x : GKEK.Pos d) : fderiv ℝ (fun y => V n y i) x
          (EuclideanSpace.single j 1) = fderiv ℝ (ψ n i) x
            (EuclideanSpace.single j 1) := by
        have hfun : (fun y => V n y i) = ψ n i := funext fun y => hcoord n i y
        rw [hfun]
      exact (memLp_congr_ae (Eventually.of_forall heq)).2 hderivMem |>.sub hDWmem
    have hcolMem (n : ℕ) : MemLp
        (pairDerivativeColumn (V n) j - pairWeakDerivativeColumn Q DW j)
        (2 : ℝ≥0∞) volume := by
      have hfun : (pairDerivativeColumn (V n) j - pairWeakDerivativeColumn Q DW j) =
          (fun x => ∑ i : Fin d,
            (fderiv ℝ (fun y => V n y i) x (EuclideanSpace.single j 1) -
              Q.indicator (DW i j) x) • EuclideanSpace.single i (1 : ℝ)) := by
        funext x
        simpa [pairDerivativeColumn, pairWeakDerivativeColumn, WithLp.toLp] using
          (pair_vector_basis_expansion
            (pairDerivativeColumn (V n) j x - pairWeakDerivativeColumn Q DW j x))
      rw [hfun]
      exact pair_memLp_components _ (hscalarMem n)
    have hsum : Tendsto (fun n => ∑ i : Fin d,
        eLpNorm (fun x => fderiv ℝ (fun y => V n y i) x (EuclideanSpace.single j 1) -
          Q.indicator (DW i j) x) (2 : ℝ≥0∞) volume) atTop (𝓝 0) := by
      classical
      have hs (s : Finset (Fin d)) : Tendsto (fun n => ∑ i ∈ s,
          eLpNorm (fun x => fderiv ℝ (fun y => V n y i) x (EuclideanSpace.single j 1) -
            Q.indicator (DW i j) x) (2 : ℝ≥0∞) volume) atTop
          (𝓝 (∑ i ∈ s, (0 : ℝ≥0∞))) := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
          simpa [Finset.sum_insert hi] using (hderiv' i j).add ih
      simpa using hs Finset.univ
    have hbound (n : ℕ) : eLpNorm
        (pairDerivativeColumn (V n) j - pairWeakDerivativeColumn Q DW j)
        (2 : ℝ≥0∞) volume ≤
          ∑ i : Fin d, eLpNorm (fun x => fderiv ℝ (fun y => V n y i) x
            (EuclideanSpace.single j 1) - Q.indicator (DW i j) x)
            (2 : ℝ≥0∞) volume := by
      simpa [pairDerivativeColumn, pairWeakDerivativeColumn] using
        pair_eLpNorm_le_sum_components
          (pairDerivativeColumn (V n) j - pairWeakDerivativeColumn Q DW j) (hcolMem n)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => by positivity) hbound
  let U : GKEK.Pos d → GKEK.Pos d := Q.indicator W
  have hUcoord (i : Fin d) (x : GKEK.Pos d) :
      U x i = Q.indicator (fun y => W y i) x := by
    by_cases hx : x ∈ Q <;> simp [U, hx]
  have hcoordMem (n : ℕ) (i : Fin d) :
      MemLp (fun x => ψ n i x - U x i) (2 : ℝ≥0∞) volume := by
    have hψmem : MemLp (ψ n i) (2 : ℝ≥0∞) volume :=
      (hψ n i).1.continuous.memLp_of_hasCompactSupport (hψ n i).2.1
    have hUmem : MemLp (fun x => Q.indicator (fun y => W y i) x)
        (2 : ℝ≥0∞) volume :=
      (bc_pair_bounded_approximation_memLp c ℓ Q hQ W DW ⟨ψ, hψ, hvalue, hderiv⟩).1 i
    have hUmem' : MemLp (U · i) (2 : ℝ≥0∞) volume := by
      exact (memLp_congr_ae (Eventually.of_forall (hUcoord i))).2 hUmem
    exact hψmem.sub hUmem'
  have hdiffMem (n : ℕ) : MemLp (fun x => V n x - U x) (2 : ℝ≥0∞) volume := by
    have hfun : (fun x => V n x - U x) =
        (fun x => ∑ i : Fin d, (ψ n i x - U x i) • EuclideanSpace.single i (1 : ℝ)) := by
      funext x
      ext i
      simp [V, pairVectorApprox, EuclideanSpace.single, Pi.single_apply]
    rw [hfun]
    exact pair_memLp_components (fun i x => ψ n i x - U x i) (hcoordMem n)
  have hvectorBound (n : ℕ) : eLpNorm (fun x => V n x - U x) (2 : ℝ≥0∞) volume ≤
      ∑ i : Fin d, eLpNorm (fun x => ψ n i x - U x i) (2 : ℝ≥0∞) volume := by
    simpa [hcoord] using pair_eLpNorm_le_sum_components (fun x => V n x - U x) (hdiffMem n)
  have hcoordTendsto (i : Fin d) : Tendsto
      (fun n => eLpNorm (fun x => ψ n i x - U x i) (2 : ℝ≥0∞) volume) atTop (𝓝 0) := by
    have hψind (n : ℕ) : Q.indicator (fun x => ψ n i x) = fun x => ψ n i x :=
      pair_indicator_eq_self_of_tsupport_subset (hψ n i).2.2
    have hconv (n : ℕ) : eLpNorm (fun x => ψ n i x - U x i) (2 : ℝ≥0∞) volume =
        eLpNorm (fun x => Q.indicator (fun y => V n y i) x -
          Q.indicator (fun y => W y i) x) (2 : ℝ≥0∞) volume := by
      calc
        _ = eLpNorm (fun x => Q.indicator (fun y => ψ n i y) x -
            Q.indicator (fun y => W y i) x) (2 : ℝ≥0∞) volume := by
          congr 1
          funext x
          rw [hψind n, ← hUcoord i x]
        _ = _ := by
          congr 1
          funext x
          simp [hcoord]
    simpa only [hconv] using hvalue' i
  have hsum : Tendsto (fun n => ∑ i : Fin d,
      eLpNorm (fun x => ψ n i x - U x i) (2 : ℝ≥0∞) volume) atTop (𝓝 0) := by
    classical
    have hs (s : Finset (Fin d)) : Tendsto (fun n => ∑ i ∈ s,
        eLpNorm (fun x => ψ n i x - U x i) (2 : ℝ≥0∞) volume) atTop
        (𝓝 (∑ i ∈ s, (0 : ℝ≥0∞))) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        simpa [Finset.sum_insert hi] using (hcoordTendsto i).add ih
    simpa using hs Finset.univ
  have hL2 : Tendsto (fun n => eLpNorm (fun x => V n x - U x)
      (2 : ℝ≥0∞) volume) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => by positivity) hvectorBound
  have hmeasure : TendstoInMeasure volume V atTop U :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := (2 : ℝ≥0∞)) (by norm_num) hL2
  obtain ⟨ns, hns, hns_ae⟩ := hmeasure.exists_seq_tendsto_ae
  refine ⟨fun n => V (ns n), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact hVbasic (ns n)
  · intro i
    exact (hvalue' i).comp hns.tendsto_atTop
  · exact hL2.comp hns.tendsto_atTop
  · intro j
    exact (hderivColumn j).comp hns.tendsto_atTop
  · intro i j
    exact (hderiv' i j).comp hns.tendsto_atTop
  · exact hns_ae

private def pairRadialCapBump (R B : ℝ) (hR : 0 < R) (hRB : R < B) :
    ContDiffBump (0 : ℝ) :=
  ⟨R ^ 2, B ^ 2, by positivity, by nlinarith⟩

private def pairRadialCap {d : ℕ} (R B : ℝ) (hR : 0 < R) (hRB : R < B) :
    GKEK.Pos d → GKEK.Pos d := fun z =>
  (pairRadialCapBump R B hR hRB) (‖z‖ ^ 2) • z

private theorem pairRadialCap_contDiff {d : ℕ} (R B : ℝ) (hR : 0 < R) (hRB : R < B) :
  ContDiff ℝ ∞ (pairRadialCap (d := d) R B hR hRB) := by
  have hn : ContDiff ℝ ∞ (fun z : GKEK.Pos d => ‖z‖ ^ 2) := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    fun_prop
  change ContDiff ℝ ∞
    (fun z : GKEK.Pos d => (pairRadialCapBump R B hR hRB) (‖z‖ ^ 2) • z)
  exact ((pairRadialCapBump R B hR hRB).contDiff.comp hn).smul contDiff_id

private theorem pairRadialCap_norm_le {d : ℕ} (R B : ℝ) (hR : 0 < R) (hRB : R < B)
    (z : GKEK.Pos d) : ‖pairRadialCap R B hR hRB z‖ ≤ B := by
  let θ := pairRadialCapBump R B hR hRB
  have hB : 0 < B := hR.trans hRB
  by_cases hz : ‖z‖ ^ 2 ∈ Metric.ball (0 : ℝ) (B ^ 2)
  · have hzB : ‖z‖ ≤ B := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hz
      rw [abs_of_nonneg (sq_nonneg ‖z‖)] at hz
      nlinarith [sq_nonneg (‖z‖ - B)]
    calc
      ‖pairRadialCap R B hR hRB z‖ = |θ (‖z‖ ^ 2)| * ‖z‖ := norm_smul _ _
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right (by
        rw [abs_of_nonneg (θ.nonneg)]
        exact θ.le_one) (norm_nonneg _)
      _ ≤ B := by simpa using hzB
  · have hzB : B ^ 2 ≤ dist (‖z‖ ^ 2) 0 := by
      rw [Real.dist_eq, sub_zero]
      have hs : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hz
      exact le_of_not_gt hz
    have hθ : θ (‖z‖ ^ 2) = 0 := θ.zero_of_le_dist hzB
    simpa [pairRadialCap, θ, hθ] using (le_of_lt (hR.trans hRB))

private theorem pairRadialCap_eq_self_of_norm_lt {d : ℕ} (R B : ℝ) (hR : 0 < R)
    (hRB : R < B) {z : GKEK.Pos d} (hz : ‖z‖ < R) :
    pairRadialCap (d := d) R B hR hRB z = z := by
  have hs : ‖z‖ ^ 2 ∈ Metric.closedBall (0 : ℝ) (R ^ 2) := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    rw [abs_of_nonneg (sq_nonneg ‖z‖)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hz.le)
      (add_nonneg hR.le (norm_nonneg z))]
  simp [pairRadialCap,
    (pairRadialCapBump R B hR hRB).one_of_mem_closedBall hs]

private def pairBoundedRadialCap {d : ℕ} (B ε : ℝ) (hB : 0 ≤ B) (hε : 0 < ε) :
    GKEK.Pos d → GKEK.Pos d := fun z =>
  (B / (B + ε)) • pairRadialCap (B + ε / 2) (B + ε)
    (by linarith) (by linarith) z

private theorem pairBoundedRadialCap_norm_le {d : ℕ} (B ε : ℝ)
    (hB : 0 ≤ B) (hε : 0 < ε) (z : GKEK.Pos d) :
    ‖pairBoundedRadialCap B ε hB hε z‖ ≤ B := by
  have hS : 0 < B + ε := by linarith
  have hscale : 0 ≤ B / (B + ε) := div_nonneg hB hS.le
  calc
    ‖pairBoundedRadialCap B ε hB hε z‖ =
        (B / (B + ε)) * ‖pairRadialCap (B + ε / 2) (B + ε)
          (by linarith) (by linarith) z‖ := by
            rw [pairBoundedRadialCap, norm_smul, Real.norm_eq_abs, abs_of_nonneg hscale]
    _ ≤ (B / (B + ε)) * (B + ε) :=
      mul_le_mul_of_nonneg_left (pairRadialCap_norm_le _ _ _ _ z) hscale
    _ = B := by field_simp

private theorem pairBoundedRadialCap_norm_le_self {d : ℕ} (B ε : ℝ)
    (hB : 0 ≤ B) (hε : 0 < ε) (z : GKEK.Pos d) :
    ‖pairBoundedRadialCap B ε hB hε z‖ ≤ ‖z‖ := by
  have hden : 0 < B + ε := by linarith
  have ha : 0 ≤ B / (B + ε) := div_nonneg hB hden.le
  have ha1 : B / (B + ε) ≤ 1 := (div_le_one hden).2 (by linarith)
  let θ := pairRadialCapBump (B + ε / 2) (B + ε) (by linarith) (by linarith)
  have hθ : 0 ≤ θ (‖z‖ ^ 2) ∧ θ (‖z‖ ^ 2) ≤ 1 := ⟨θ.nonneg, θ.le_one⟩
  calc
    ‖pairBoundedRadialCap B ε hB hε z‖ =
        (B / (B + ε)) * ‖pairRadialCap (B + ε / 2) (B + ε)
          (by linarith) (by linarith) z‖ := by
            rw [pairBoundedRadialCap, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    _ = (B / (B + ε)) * (θ (‖z‖ ^ 2) * ‖z‖) := by
          rw [pairRadialCap, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
    _ ≤ B / (B + ε) * ‖z‖ := by
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hθ.2 (norm_nonneg z)) ha)
    _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ha1 (norm_nonneg _)
    _ = ‖z‖ := one_mul _

private theorem pairBoundedRadialCap_eq_smul_of_norm_le {d : ℕ} (B ε : ℝ)
    (hB : 0 ≤ B) (hε : 0 < ε) {z : GKEK.Pos d} (hz : ‖z‖ ≤ B) :
    pairBoundedRadialCap B ε hB hε z = (B / (B + ε)) • z := by
  have hR : 0 < B + ε / 2 := by linarith
  have hRS : B + ε / 2 < B + ε := by linarith
  have hz' : ‖z‖ < B + ε / 2 := lt_of_le_of_lt hz (by linarith)
  simp only [pairBoundedRadialCap]
  rw [pairRadialCap_eq_self_of_norm_lt (B + ε / 2) (B + ε) hR hRS hz']

private theorem pairBoundedRadialCap_zeroExtension_eq_ae {d : ℕ}
    (c : GKEK.Pos d) (ℓ : ℝ) (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    (W : GKEK.Pos d → GKEK.Pos d) (B ε : ℝ) (hB : 0 ≤ B) (hε : 0 < ε)
    (hW_bound : ∀ᵐ x ∂(volume.restrict Q), ‖W x‖ ≤ B) :
    (pairBoundedRadialCap B ε hB hε ∘ (Q.indicator W)) =ᵐ[volume]
      fun x => (B / (B + ε)) • Q.indicator W x := by
  filter_upwards [pair_zeroExtension_bound_ae c ℓ Q hQ W B hB hW_bound] with x hx
  exact pairBoundedRadialCap_eq_smul_of_norm_le B ε hB hε hx

private theorem pairBoundedRadialCap_eq_smul_of_norm_lt_inner {d : ℕ} (B ε : ℝ)
    (hB : 0 ≤ B) (hε : 0 < ε) {z : GKEK.Pos d} (hz : ‖z‖ < B + ε / 2) :
    pairBoundedRadialCap B ε hB hε z = (B / (B + ε)) • z := by
  have hR : 0 < B + ε / 2 := by linarith
  have hRS : B + ε / 2 < B + ε := by linarith
  simp only [pairBoundedRadialCap]
  rw [pairRadialCap_eq_self_of_norm_lt (B + ε / 2) (B + ε) hR hRS hz]

private theorem pairBoundedRadialCap_fderiv_of_norm_le {d : ℕ} (B ε : ℝ)
    (hB : 0 ≤ B) (hε : 0 < ε) {z : GKEK.Pos d} (hz : ‖z‖ ≤ B) :
    fderiv ℝ (pairBoundedRadialCap B ε hB hε) z =
      (B / (B + ε)) • ContinuousLinearMap.id ℝ (GKEK.Pos d) := by
  let R : ℝ := B + ε / 2
  let a : ℝ := B / (B + ε)
  have hgap : 0 < R - ‖z‖ := by dsimp [R]; linarith
  have hlocal : pairBoundedRadialCap B ε hB hε =ᶠ[𝓝 z] fun y => a • y := by
    filter_upwards [Metric.ball_mem_nhds z hgap] with y hy
    have hy' : ‖y - z‖ < R - ‖z‖ := by
      simpa [Metric.mem_ball, dist_eq_norm, Real.dist_eq] using hy
    have htriangle : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := by
      calc
        ‖y‖ = ‖(y - z) + z‖ := by congr 1; abel
        _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
    have hyR : ‖y‖ < R := by dsimp [R] at hy' ⊢; linarith
    simpa [a] using pairBoundedRadialCap_eq_smul_of_norm_lt_inner B ε hB hε hyR
  have hlin : HasFDerivAt (fun y : GKEK.Pos d => a • y)
      (a • ContinuousLinearMap.id ℝ (GKEK.Pos d)) z := by
    change HasFDerivAt (a • (id : GKEK.Pos d → GKEK.Pos d))
      (a • ContinuousLinearMap.id ℝ (GKEK.Pos d)) z
    exact (hasFDerivAt_id z).const_smul a
  have hP := hlin.congr_of_eventuallyEq hlocal
  simpa [a] using hP.fderiv

private theorem pairBoundedRadialCap_smoothSupport {d : ℕ} {Q : Set (GKEK.Pos d)}
    (B ε : ℝ) (hB : 0 ≤ B) (hε : 0 < ε) (ψ : GKEK.Pos d → GKEK.Pos d)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψQ : tsupport ψ ⊆ Q) :
    ContDiff ℝ ∞ (pairBoundedRadialCap B ε hB hε ∘ ψ) ∧
      HasCompactSupport (pairBoundedRadialCap B ε hB hε ∘ ψ) ∧
      tsupport (pairBoundedRadialCap B ε hB hε ∘ ψ) ⊆ Q ∧
      ∀ x, ‖pairBoundedRadialCap B ε hB hε (ψ x)‖ ≤ B := by
  refine ⟨?_, ?_, ?_, fun x => pairBoundedRadialCap_norm_le B ε hB hε (ψ x)⟩
  · change ContDiff ℝ ∞ (fun x => (B / (B + ε)) •
      pairRadialCap (B + ε / 2) (B + ε) (by linarith) (by linarith) (ψ x))
    have hcap := (pairRadialCap_contDiff (B + ε / 2) (B + ε) (by linarith) (by linarith)).comp hψ
    exact (contDiff_const : ContDiff ℝ ∞ (fun _ : GKEK.Pos d => (B / (B + ε) : ℝ))).smul hcap
  · have hzero : pairBoundedRadialCap B ε hB hε (0 : GKEK.Pos d) = 0 := by
      rw [pairBoundedRadialCap_eq_smul_of_norm_le B ε hB hε
        (show ‖(0 : GKEK.Pos d)‖ ≤ B by simpa using hB)]
      simp
    refine HasCompactSupport.intro hψc.isCompact fun x hx => ?_
    rw [Function.comp_apply, image_eq_zero_of_notMem_tsupport hx, hzero]
  · have hzero (x : GKEK.Pos d) (hx : x ∉ tsupport ψ) :
        pairBoundedRadialCap B ε hB hε (ψ x) = 0 := by
      rw [image_eq_zero_of_notMem_tsupport hx]
      simpa only [smul_zero] using pairBoundedRadialCap_eq_smul_of_norm_le B ε hB hε
        (show ‖(0 : GKEK.Pos d)‖ ≤ B by simpa using hB)
    have hsupp : Function.support (pairBoundedRadialCap B ε hB hε ∘ ψ) ⊆ tsupport ψ := by
      intro x hx
      by_contra hxψ
      apply hx
      simp [Function.comp_apply, hzero x hxψ]
    exact (closure_minimal hsupp (isClosed_tsupport ψ)).trans hψQ

private theorem pairBoundedRadialCap_contDiff {d : ℕ} (B ε : ℝ)
    (hB : 0 ≤ B) (hε : 0 < ε) :
    ContDiff ℝ ∞ (pairBoundedRadialCap (d := d) B ε hB hε) := by
  change ContDiff ℝ ∞ (fun z => (B / (B + ε)) •
    pairRadialCap (B + ε / 2) (B + ε) (by linarith) (by linarith) z)
  exact (contDiff_const : ContDiff ℝ ∞ (fun _ : GKEK.Pos d => (B / (B + ε) : ℝ))).smul
    (pairRadialCap_contDiff (B + ε / 2) (B + ε) (by linarith) (by linarith))

private theorem pair_boundedCap_value_tendsto {d : ℕ} (B ε : ℝ)
    (hB : 0 ≤ B) (hε : 0 < ε) (V : ℕ → GKEK.Pos d → GKEK.Pos d)
    (U : GKEK.Pos d → GKEK.Pos d)
    (hVmem : ∀ n, MemLp (V n) (2 : ℝ≥0∞) volume) (hUmem : MemLp U 2 volume)
    (hVt : Tendsto (fun n => eLpNorm (V n - U) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (pairBoundedRadialCap B ε hB hε ∘ V n -
        pairBoundedRadialCap B ε hB hε ∘ U) 2 volume) atTop (𝓝 0) := by
  exact MeasureTheory.tendsto_eLpNorm_comp_sub_comp_of_tendsto
    (by norm_num : 1 ≤ (2 : ℝ≥0∞))
    (by norm_num : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞))
    (pairBoundedRadialCap_contDiff (d := d) B ε hB hε).continuous
    (pairBoundedRadialCap_norm_le_self B ε hB hε)
    hVmem hUmem hVt

private theorem pair_boundedCap_fixed_sequence {d : ℕ} {Q : Set (GKEK.Pos d)}
    (B ε : ℝ) (hB : 0 ≤ B) (hε : 0 < ε)
    (V : ℕ → GKEK.Pos d → GKEK.Pos d) (U : GKEK.Pos d → GKEK.Pos d)
    (hVbasic : ∀ n, ContDiff ℝ ∞ (V n) ∧ HasCompactSupport (V n) ∧ tsupport (V n) ⊆ Q)
    (hVmem : ∀ n, MemLp (V n) (2 : ℝ≥0∞) volume) (hUmem : MemLp U 2 volume)
    (hVt : Tendsto (fun n => eLpNorm (V n - U) 2 volume) atTop (𝓝 0)) :
    (∀ n, ContDiff ℝ ∞ (pairBoundedRadialCap B ε hB hε ∘ V n) ∧
      HasCompactSupport (pairBoundedRadialCap B ε hB hε ∘ V n) ∧
      tsupport (pairBoundedRadialCap B ε hB hε ∘ V n) ⊆ Q ∧
      ∀ x, ‖pairBoundedRadialCap B ε hB hε (V n x)‖ ≤ B) ∧
    Tendsto (fun n => eLpNorm
      (pairBoundedRadialCap B ε hB hε ∘ V n -
        pairBoundedRadialCap B ε hB hε ∘ U) 2 volume) atTop (𝓝 0) := by
  refine ⟨?_, pair_boundedCap_value_tendsto B ε hB hε V U hVmem hUmem hVt⟩
  intro n
  exact pairBoundedRadialCap_smoothSupport B ε hB hε (V n)
    (hVbasic n).1 (hVbasic n).2.1 (hVbasic n).2.2

private theorem pairBoundedRadialCap_hasCompactSupport {d : ℕ} (B ε : ℝ)
    (hB : 0 ≤ B) (hε : 0 < ε) :
    HasCompactSupport (pairBoundedRadialCap (d := d) B ε hB hε) := by
  let S : ℝ := B + ε
  let K : Set (GKEK.Pos d) := Metric.closedBall 0 S
  have hK : IsCompact K := by exact isCompact_closedBall 0 S
  refine HasCompactSupport.intro hK ?_
  intro z hz
  have hnot : ¬ ‖z‖ ≤ S := by
    simpa [K, Metric.mem_closedBall, dist_zero_right] using hz
  have hS : S ≤ ‖z‖ := le_of_lt (lt_of_not_ge hnot)
  have hsquare : S ^ 2 ≤ dist (‖z‖ ^ 2) 0 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (‖z‖ - S)]
  have hzero : pairRadialCap (B + ε / 2) (B + ε) (by linarith) (by linarith) z = 0 := by
    have hθ := (pairRadialCapBump (B + ε / 2) (B + ε) (by linarith) (by linarith)).zero_of_le_dist
      hsquare
    simp [pairRadialCap, hθ]
  simp [pairBoundedRadialCap, hzero]

private theorem pairBoundedRadialCap_fderiv_bound {d : ℕ} (B ε : ℝ)
    (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : GKEK.Pos d,
      ‖fderiv ℝ (pairBoundedRadialCap B ε hB hε) z‖ ≤ C := by
  have hP := pairBoundedRadialCap_contDiff (d := d) B ε hB hε
  have hPc := pairBoundedRadialCap_hasCompactSupport (d := d) B ε hB hε
  have hcont : Continuous (fderiv ℝ (pairBoundedRadialCap B ε hB hε)) :=
    hP.continuous_fderiv (by simp)
  have hnorm : Continuous (fun z => ‖fderiv ℝ (pairBoundedRadialCap B ε hB hε) z‖) :=
    hcont.norm
  have hcompact : HasCompactSupport
      (fun z => ‖fderiv ℝ (pairBoundedRadialCap B ε hB hε) z‖) :=
    (hPc.fderiv ℝ).norm
  obtain ⟨C, hC⟩ := hnorm.bounded_above_of_compact_support hcompact
  refine ⟨C, ?_, fun z => ?_⟩
  · exact (norm_nonneg _).trans (by simpa using hC 0)
  · simpa using hC z

private theorem pair_zeroExtension_component_hasW1p {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    (W : GKEK.Pos d → GKEK.Pos d) (DW : Fin d → Fin d → GKEK.Pos d → ℝ)
    (hW_H01 : GKEK.Internal.Wells.HasH01Closure Q W DW) :
    ∀ i : Fin d, ∃ u : TauCeti.W1p volume ⊤ (2 : ℝ≥0∞),
      TauCeti.W1p.value u =ᵐ[volume] Q.indicator (fun x => W x i) ∧
      TauCeti.W1p.gradient u =ᵐ[volume]
        fun x => ∑ j : Fin d, Q.indicator (DW i j) x • EuclideanSpace.single j (1 : ℝ) := by
  classical
  have hmem := bc_pair_bounded_approximation_memLp c ℓ Q hQ W DW hW_H01
  have hweak := bc_pair_bounded_approximation_weakDerivative c ℓ Q hQ W DW hW_H01
  intro i
  let f : GKEK.Pos d → ℝ := Q.indicator (fun x => W x i)
  let G : GKEK.Pos d → GKEK.Pos d := fun x =>
    ∑ j : Fin d, Q.indicator (DW i j) x • EuclideanSpace.single j (1 : ℝ)
  let T : GKEK.Pos d →L[ℝ] StrongDual ℝ (GKEK.Pos d) :=
    (InnerProductSpace.toDualMap ℝ (GKEK.Pos d)).toContinuousLinearMap
  let D : GKEK.Pos d → StrongDual ℝ (GKEK.Pos d) := fun x => T (G x)
  have hGmem : MemLp G (2 : ℝ≥0∞) volume := pair_memLp_vectorGradient Q DW i
    (fun j => hmem.2 i j)
  have hDmem : MemLp D (2 : ℝ≥0∞) volume := by
    simpa [D, G] using hGmem.continuousLinearMap_comp T
  have huGlobal : LocallyIntegrableOn f Set.univ volume :=
    ((hmem.1 i).locallyIntegrable Fact.out).locallyIntegrableOn Set.univ
  have hline (j : Fin d) :
      TauCeti.HasWeakLineDerivOn volume ⊤ f (fun x => D x (EuclideanSpace.single j 1))
        (EuclideanSpace.single j 1) := by
    have hderiv : ∀ x, D x (EuclideanSpace.single j 1) = Q.indicator (DW i j) x := by
      intro x
      change ⟪G x, EuclideanSpace.single j 1⟫_ℝ = _
      rw [EuclideanSpace.inner_single_right]
      simp [G, EuclideanSpace.single, Pi.single_apply]
    have hdu : LocallyIntegrableOn (fun x => D x (EuclideanSpace.single j 1)) Set.univ volume := by
      have hDlocal : LocallyIntegrableOn (Q.indicator (DW i j)) Set.univ volume :=
        ((hmem.2 i j).locallyIntegrable Fact.out).locallyIntegrableOn Set.univ
      rw [show (fun x => D x (EuclideanSpace.single j 1)) = Q.indicator (DW i j) from
        funext hderiv]
      exact hDlocal
    rw [TauCeti.hasWeakLineDerivOn_iff huGlobal hdu]
    intro φ hφ hφc hφs
    have hidentity := hweak i j φ hφ hφc
    have htest : (fun x => Q.indicator (fun y => W y i) x) = f := rfl
    have hlineEq : ∀ x, lineDeriv ℝ φ x (EuclideanSpace.single j 1) =
        fderiv ℝ φ x (EuclideanSpace.single j 1) := by
      intro x
      exact (hφ.differentiable (by simp) x).lineDeriv_eq_fderiv
    have hleft : (∫ x, lineDeriv ℝ φ x (EuclideanSpace.single j 1) • f x ∂volume) =
        ∫ x, fderiv ℝ φ x (EuclideanSpace.single j 1) * f x ∂volume := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hlineEq x, smul_eq_mul]
    have hright : (∫ x, φ x • D x (EuclideanSpace.single j 1) ∂volume) =
        ∫ x, Q.indicator (DW i j) x * φ x ∂volume := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hderiv x, smul_eq_mul, mul_comm]
    rw [hleft, hright]
    simpa [mul_comm] using hidentity
  have hweakF : TauCeti.HasWeakFDerivOn volume ⊤ f D :=
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.hasWeakFDerivOn_of_forall
      huGlobal (by
        intro j
        simpa only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] using hline j)
  have hmemTop : MemLp f (2 : ℝ≥0∞) (volume.restrict (Set.univ : Set (GKEK.Pos d))) := by
    simpa [f] using hmem.1 i
  have hDmemTop : MemLp D (2 : ℝ≥0∞)
      (volume.restrict (Set.univ : Set (GKEK.Pos d))) := by
    simpa [D] using hDmem
  obtain ⟨u, hu, hgrad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    hmemTop hDmemTop hweakF
  refine ⟨u, ?_, ?_⟩
  · simpa [f, TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using hu
  · have hD_eq (x : GKEK.Pos d) : D x = InnerProductSpace.toDual ℝ (GKEK.Pos d) (G x) := by
      change InnerProductSpace.toDualMap ℝ (GKEK.Pos d) (G x) = _
      rw [← InnerProductSpace.toDual_apply_eq_toDualMap_apply]
    have hgradVol : TauCeti.W1p.gradient u =ᵐ[volume]
        fun x => (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm (D x) := by
      simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using hgrad
    have hgrad' : TauCeti.W1p.gradient u =ᵐ[volume] G := by
      filter_upwards [hgradVol] with x hx
      rw [hD_eq x] at hx
      simpa using hx
    filter_upwards [hgrad'] with x hx
    simpa [G] using hx

private theorem pair_zeroExtension_derivative_zero_of_value_zero {d : ℕ}
    (c : GKEK.Pos d) (ℓ : ℝ) (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    (W : GKEK.Pos d → GKEK.Pos d) (DW : Fin d → Fin d → GKEK.Pos d → ℝ)
    (hW_H01 : GKEK.Internal.Wells.HasH01Closure Q W DW) (i : Fin d)
    (hvalue0 : Q.indicator (fun x => W x i) =ᵐ[volume] (0 : GKEK.Pos d → ℝ)) :
    ∀ j, Q.indicator (DW i j) =ᵐ[volume] (0 : GKEK.Pos d → ℝ) := by
  obtain ⟨u, hu, hgrad⟩ :=
    pair_zeroExtension_component_hasW1p c ℓ Q hQ W DW hW_H01 i
  have huv : TauCeti.W1p.value u =ᵐ[volume] (0 : GKEK.Pos d → ℝ) := hu.trans hvalue0
  let u0 : TauCeti.W1p (volume : Measure (GKEK.Pos d)) ⊤ (2 : ℝ≥0∞) := 0
  have hu0value : TauCeti.W1p.value u0 = 0 := by simp [u0]
  have hzeroLP : TauCeti.W1p.value u0 =ᵐ[volume.restrict (Set.univ : Set (GKEK.Pos d))]
      (0 : GKEK.Pos d → ℝ) := by
    rw [hu0value]
    exact Lp.coeFn_zero ℝ (2 : ℝ≥0∞)
      (volume.restrict (Set.univ : Set (GKEK.Pos d)))
  have hzeroVol : TauCeti.W1p.value u0 =ᵐ[volume] (0 : GKEK.Pos d → ℝ) := by
    simpa only [Measure.restrict_univ] using hzeroLP
  have huv0 : TauCeti.W1p.value u =ᵐ[volume] TauCeti.W1p.value u0 := huv.trans hzeroVol.symm
  have huvRestrict : TauCeti.W1p.value u =ᵐ[volume.restrict (Set.univ : Set (GKEK.Pos d))]
      TauCeti.W1p.value u0 := ae_restrict_of_ae huv0
  have hu0 : u = 0 := TauCeti.W1p.ext_value (Lp.ext huvRestrict)
  have hgradEq : TauCeti.W1p.gradient u = 0 := by
    simpa using congrArg TauCeti.W1p.gradient hu0
  have hgrad0top : TauCeti.W1p.gradient u =ᵐ[volume.restrict Set.univ]
      (fun _ : GKEK.Pos d => 0) := by
    rw [hgradEq]
    exact Lp.coeFn_zero (GKEK.Pos d) (2 : ℝ≥0∞) (volume.restrict Set.univ)
  have hgrad0 : TauCeti.W1p.gradient u =ᵐ[volume] (fun _ : GKEK.Pos d => 0) := by
    simpa only [Measure.restrict_univ] using hgrad0top
  have hsum0 : (fun x => ∑ j : Fin d,
      Q.indicator (DW i j) x • EuclideanSpace.single j (1 : ℝ)) =ᵐ[volume]
      (fun _ : GKEK.Pos d => 0) := hgrad.symm.trans hgrad0
  intro j
  filter_upwards [hsum0] with x hx
  have hcomponent := congrArg (fun z : GKEK.Pos d => z j) hx
  simpa [EuclideanSpace.single, Pi.single_apply] using hcomponent

set_option maxHeartbeats 400000 in
private theorem pair_bounded_smooth_approximation_pos {d : ℕ}
    (c : GKEK.Pos d) (ℓ : ℝ) (_hℓ : 0 < ℓ) (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    (W : GKEK.Pos d → GKEK.Pos d) (DW : Fin d → Fin d → GKEK.Pos d → ℝ)
    (hW_H01 : GKEK.Internal.Wells.HasH01Closure Q W DW)
    (B : ℝ) (hB : 0 ≤ B) (hBpos : 0 < B)
    (hW_bound : ∀ᵐ x ∂(volume.restrict Q), ‖W x‖ ≤ B) :
    ∃ Wm : ℕ → GKEK.Pos d → GKEK.Pos d,
      (∀ m, ContDiff ℝ ∞ (Wm m) ∧ HasCompactSupport (Wm m) ∧
        tsupport (Wm m) ⊆ Q ∧ ∀ x, ‖Wm m x‖ ≤ B) ∧
      (∀ i, Tendsto (fun m => eLpNorm
        (fun x => Q.indicator (fun y => (Wm m y) i) x -
          Q.indicator (fun y => W y i) x) 2 volume) atTop (𝓝 0)) ∧
      (∀ i j, Tendsto (fun m => eLpNorm
        (fun x => fderiv ℝ (fun y => (Wm m y) i) x (EuclideanSpace.single j 1) -
          Q.indicator (DW i j) x) 2 volume) atTop (𝓝 0)) ∧
      (∀ᵐ x ∂volume, Tendsto (fun m => Wm m x) atTop (𝓝 (Q.indicator W x))) := by
  classical
  let U : GKEK.Pos d → GKEK.Pos d := Q.indicator W
  have hQopen : IsOpen Q := by
    rw [hQ]
    exact pairPositionCube_isOpen c (ℓ / 2)
  have hQm : MeasurableSet Q := hQopen.measurableSet
  obtain ⟨V, hVbasic, hVscalar, hVvalue, hVderivative, hVscalarDerivative, hVae⟩ :=
    pair_zeroExtension_smooth_ae_sequence c ℓ Q hQ W DW hW_H01
  have hmem := bc_pair_bounded_approximation_memLp c ℓ Q hQ W DW hW_H01
  have hUmem : MemLp U 2 volume := pair_zeroExtension_value_memLp c ℓ Q hQ W DW hW_H01
  have hDmem (j : Fin d) :
      MemLp (pairWeakDerivativeColumn Q DW j) 2 volume :=
    pairWeakDerivativeColumn_memLp Q DW j (fun i => hmem.2 i j)
  have hVmem (n : ℕ) : MemLp (V n) 2 volume :=
    (hVbasic n).1.continuous.memLp_of_hasCompactSupport (hVbasic n).2.1
  have hUbound : ∀ᵐ x ∂volume, ‖U x‖ ≤ B :=
    pair_zeroExtension_bound_ae c ℓ Q hQ W B hB hW_bound
  let ε : ℕ → ℝ := fun k => (((k + 1 : ℕ) : ℝ)⁻¹)
  have hε (k : ℕ) : 0 < ε k := by
    dsimp [ε]
    positivity
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := by
    have hbase : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop := by
      exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    simpa [ε, Function.comp_def] using tendsto_inv_atTop_zero.comp hbase
  let a : ℕ → ℝ := fun k => B / (B + ε k)
  have ha : Tendsto a atTop (𝓝 1) := by
    have hden : Tendsto (fun k => B + ε k) atTop (𝓝 B) := by
      have hconst : Tendsto (fun _ : ℕ => B) atTop (𝓝 B) := tendsto_const_nhds
      simpa only [add_zero] using hconst.add hε_tendsto
    have hquot : Tendsto (fun k => B / (B + ε k)) atTop (𝓝 (B / B)) :=
      tendsto_const_nhds.div hden hBpos.ne'
    simpa [a, div_self hBpos.ne'] using hquot
  let P : ℕ → GKEK.Pos d → GKEK.Pos d := fun k =>
    pairBoundedRadialCap B (ε k) hB (hε k)
  let Uindex : Option (Fin d) → GKEK.Pos d → GKEK.Pos d := fun q =>
    match q with
    | none => U
    | some j => pairWeakDerivativeColumn Q DW j
  let F : ℕ → ℕ → Option (Fin d) → GKEK.Pos d → GKEK.Pos d := fun k n q =>
    match q with
    | none => P k ∘ V n
    | some j => pairDerivativeColumn (P k ∘ V n) j
  have hUindex (q : Option (Fin d)) : MemLp (Uindex q) 2 volume := by
    cases q with
    | none => exact hUmem
    | some j => exact hDmem j
  have hfixed (k : ℕ) := pair_boundedCap_fixed_sequence B (ε k) hB (hε k)
    V U hVbasic hVmem hUmem hVvalue
  have hcapU (k : ℕ) : P k ∘ U =ᵐ[volume] a k • U := by
    have h := pairBoundedRadialCap_zeroExtension_eq_ae
      c ℓ Q hQ W B (ε k) hB (hε k) hW_bound
    filter_upwards [h] with x hx
    simpa [U, P, a, Function.comp_apply, Pi.smul_apply] using hx
  have hvalueScaled (k : ℕ) : Tendsto
      (fun n => eLpNorm (P k ∘ V n - a k • U) 2 volume) atTop (𝓝 0) := by
    have hnorm (n : ℕ) : eLpNorm (P k ∘ V n - a k • U) 2 volume =
        eLpNorm (P k ∘ V n - P k ∘ U) 2 volume := by
      apply eLpNorm_congr_ae
      filter_upwards [hcapU k] with x hx
      change P k (V n x) - a k • U x = P k (V n x) - P k (U x)
      have hx' : P k (U x) = a k • U x := by
        simpa [Function.comp_apply] using hx
      rw [hx']
    exact ((hfixed k).2.congr' (Filter.Eventually.of_forall fun n => (hnorm n).symm))
  have hinner : ∀ k q, Tendsto
      (fun n => eLpNorm (F k n q - a k • Uindex q) 2 volume) atTop (𝓝 0) := by
    intro k q
    cases q with
    | none =>
        simpa [F, Uindex, P] using hvalueScaled k
    | some j =>
        obtain ⟨C, hC0, hC⟩ := pairBoundedRadialCap_fderiv_bound B (ε k) hB (hε k)
        let Cnn : ℝ≥0 := ⟨C, hC0⟩
        have hCnn (z : GKEK.Pos d) :
            ‖fderiv ℝ (P k) z‖ ≤ Cnn := by
          exact_mod_cast hC z
        have hP1 : ContDiff ℝ 1 (P k) := by
          exact (pairBoundedRadialCap_contDiff B (ε k) hB (hε k)).of_le (by norm_num)
        have hV1 (n : ℕ) : ContDiff ℝ 1 (V n) :=
          (hVbasic n).1.of_le (by norm_num)
        have hP_at : ∀ᵐ x ∂volume,
            fderiv ℝ (P k) (U x) = a k • ContinuousLinearMap.id ℝ (GKEK.Pos d) := by
          filter_upwards [hUbound] with x hx
          simpa [P, a] using pairBoundedRadialCap_fderiv_of_norm_le B (ε k) hB (hε k) hx
        have hconv (n : ℕ) : eLpNorm
            (fun x => fderiv ℝ (V n) x (EuclideanSpace.single j 1) -
              pairWeakDerivativeColumn Q DW j x) 2 volume =
            eLpNorm (pairDerivativeColumn (V n) j - pairWeakDerivativeColumn Q DW j)
              2 volume := by
          apply eLpNorm_congr_ae
          filter_upwards with x
          change fderiv ℝ (V n) x (EuclideanSpace.single j 1) -
            pairWeakDerivativeColumn Q DW j x =
            pairDerivativeColumn (V n) j x - pairWeakDerivativeColumn Q DW j x
          rw [← congrFun (pair_derivativeColumn_eq_fderiv (V n) (hV1 n) j) x]
        have hconv' : Tendsto (fun n => eLpNorm
            (fun x => fderiv ℝ (V n) x (EuclideanSpace.single j 1) -
              pairWeakDerivativeColumn Q DW j x) 2 volume) atTop (𝓝 0) := by
          simpa only [hconv] using hVderivative j
        have hcapderiv := bc_tendsto_eLpNorm_derivative_column_comp
          (P k) hP1 V hV1 U (pairWeakDerivativeColumn Q DW j)
          (EuclideanSpace.single j 1) (a k) Cnn hCnn hP_at hVae (hDmem j) hconv'
        have hcapV1 (n : ℕ) : ContDiff ℝ 1 (P k ∘ V n) := by
          exact ((hfixed k).1 n).1.of_le (by norm_num)
        have hnorm (n : ℕ) : eLpNorm
            (pairDerivativeColumn (P k ∘ V n) j - a k • pairWeakDerivativeColumn Q DW j)
            2 volume =
            eLpNorm (fun x => fderiv ℝ (P k ∘ V n) x (EuclideanSpace.single j 1) -
              a k • pairWeakDerivativeColumn Q DW j x) 2 volume := by
          apply eLpNorm_congr_ae
          filter_upwards with x
          change pairDerivativeColumn (P k ∘ V n) j x -
            a k • pairWeakDerivativeColumn Q DW j x =
            fderiv ℝ (P k ∘ V n) x (EuclideanSpace.single j 1) -
              a k • pairWeakDerivativeColumn Q DW j x
          rw [congrFun (pair_derivativeColumn_eq_fderiv (P k ∘ V n) (hcapV1 n) j) x]
        have hcapderiv' : Tendsto
            (fun n => eLpNorm
              (pairDerivativeColumn (P k ∘ V n) j -
                a k • pairWeakDerivativeColumn Q DW j) 2 volume)
            atTop (𝓝 0) := by
          exact hcapderiv.congr' (Filter.Eventually.of_forall fun n => (hnorm n).symm)
        simpa [F, Uindex] using hcapderiv'
  obtain ⟨σ, hdiag⟩ := bc_exists_diagonal_eLpNorm_smul F Uindex a hUindex ha hinner
  let Vbar : ℕ → GKEK.Pos d → GKEK.Pos d := fun k => P k ∘ V (σ k)
  let Jbar : ℕ → Fin d → GKEK.Pos d → GKEK.Pos d := fun k j =>
    pairDerivativeColumn (Vbar k) j
  have hVbar : Tendsto (fun k => eLpNorm (Vbar k - U) 2 volume) atTop (𝓝 0) := by
    simpa [Vbar, F, Uindex] using hdiag none
  have hJbar (j : Fin d) : Tendsto
      (fun k => eLpNorm (Jbar k j - pairWeakDerivativeColumn Q DW j) 2 volume)
      atTop (𝓝 0) := by
    simpa [Jbar, Vbar, F, Uindex] using hdiag (some j)
  obtain ⟨τ, hτ, hvalue, hderivative, hae⟩ :=
    bc_exists_subseq_coordinate_tendsto Q hQm W Vbar Jbar
      (fun j => pairWeakDerivativeColumn Q DW j) hVbar hJbar
  refine ⟨fun m => Vbar (τ m), ?_, ?_, ?_, ?_⟩
  · intro m
    simpa [Vbar] using (hfixed (τ m)).1 (σ (τ m))
  · intro i
    simpa using hvalue i
  · intro i j
    simpa [Jbar, pairDerivativeColumn, pairWeakDerivativeColumn, WithLp.toLp] using
      hderivative i j
  · simpa using hae

private theorem pair_bounded_smooth_approximation_zero {d : ℕ}
    (c : GKEK.Pos d) (ℓ : ℝ) (_hℓ : 0 < ℓ) (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    (W : GKEK.Pos d → GKEK.Pos d) (DW : Fin d → Fin d → GKEK.Pos d → ℝ)
    (hW_H01 : GKEK.Internal.Wells.HasH01Closure Q W DW)
    (hW_bound : ∀ᵐ x ∂(volume.restrict Q), ‖W x‖ ≤ 0) :
    ∃ Wm : ℕ → GKEK.Pos d → GKEK.Pos d,
      (∀ m, ContDiff ℝ ∞ (Wm m) ∧ HasCompactSupport (Wm m) ∧
        tsupport (Wm m) ⊆ Q ∧ ∀ x, ‖Wm m x‖ ≤ 0) ∧
      (∀ i, Tendsto (fun m => eLpNorm
        (fun x => Q.indicator (fun y => (Wm m y) i) x -
          Q.indicator (fun y => W y i) x) 2 volume) atTop (𝓝 0)) ∧
      (∀ i j, Tendsto (fun m => eLpNorm
        (fun x => fderiv ℝ (fun y => (Wm m y) i) x (EuclideanSpace.single j 1) -
          Q.indicator (DW i j) x) 2 volume) atTop (𝓝 0)) ∧
      (∀ᵐ x ∂volume, Tendsto (fun m => Wm m x) atTop (𝓝 (Q.indicator W x))) := by
  classical
  let U : GKEK.Pos d → GKEK.Pos d := Q.indicator W
  have hUzero : U =ᵐ[volume] (0 : GKEK.Pos d → GKEK.Pos d) := by
    have hbound := pair_zeroExtension_bound_ae c ℓ Q hQ W 0 (le_refl 0) hW_bound
    filter_upwards [hbound] with x hx
    exact norm_eq_zero.mp (le_antisymm hx (norm_nonneg _))
  have hvalue0 (i : Fin d) :
      Q.indicator (fun x => W x i) =ᵐ[volume] (0 : GKEK.Pos d → ℝ) := by
    filter_upwards [hUzero] with x hx
    by_cases hxQ : x ∈ Q
    · have hi := congrArg (fun z : GKEK.Pos d => z i) hx
      simpa [U, hxQ] using hi
    · simp [hxQ]
  have hderivative0 (i : Fin d) (j : Fin d) :
      Q.indicator (DW i j) =ᵐ[volume] (0 : GKEK.Pos d → ℝ) :=
    pair_zeroExtension_derivative_zero_of_value_zero c ℓ Q hQ W DW hW_H01 i (hvalue0 i) j
  let Wm : ℕ → GKEK.Pos d → GKEK.Pos d := fun _ _ => 0
  refine ⟨Wm, ?_, ?_, ?_, ?_⟩
  · intro m
    exact ⟨by simpa [Wm] using (contDiff_const : ContDiff ℝ ∞ (fun _ : GKEK.Pos d => (0 : GKEK.Pos d))),
      HasCompactSupport.zero, by simp [Wm], by simp [Wm]⟩
  · intro i
    have hz (m : ℕ) : eLpNorm
        (fun x => Q.indicator (fun y => (Wm m y) i) x -
          Q.indicator (fun y => W y i) x) 2 volume = 0 := by
      calc
        _ = eLpNorm (fun _ : GKEK.Pos d => (0 : ℝ)) 2 volume := by
          apply eLpNorm_congr_ae
          filter_upwards [hvalue0 i] with x hx
          simp [Wm, hx]
        _ = 0 := by simp
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0)).congr'
    filter_upwards with m
    exact (hz m).symm
  · intro i j
    have hz (m : ℕ) : eLpNorm
        (fun x => fderiv ℝ (fun y => (Wm m y) i) x (EuclideanSpace.single j 1) -
          Q.indicator (DW i j) x) 2 volume = 0 := by
      calc
        _ = eLpNorm (fun _ : GKEK.Pos d => (0 : ℝ)) 2 volume := by
          apply eLpNorm_congr_ae
          filter_upwards [hderivative0 i j] with x hx
          simp [Wm, hx]
        _ = 0 := by simp
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0)).congr'
    filter_upwards with m
    exact (hz m).symm
  · filter_upwards [hUzero] with x hx
    have hxU : U x = 0 := hx
    have htarget : Q.indicator W x = 0 := by simpa [U] using hxU
    rw [htarget]
    change Tendsto (fun _ : ℕ => (0 : GKEK.Pos d)) atTop (𝓝 0)
    exact tendsto_const_nhds

private theorem pair_bounded_approximation_sequence {d : ℕ}
    (c : GKEK.Pos d) (ℓ : ℝ) (hℓ : 0 < ℓ) (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    (W : GKEK.Pos d → GKEK.Pos d) (DW : Fin d → Fin d → GKEK.Pos d → ℝ)
    (hW_H01 : GKEK.Internal.Wells.HasH01Closure Q W DW)
    (B : ℝ) (hB : 0 ≤ B)
    (hW_bound : ∀ᵐ x ∂(volume.restrict Q), ‖W x‖ ≤ B) :
    ∃ Wm : ℕ → GKEK.Pos d → GKEK.Pos d,
      (∀ m, ContDiff ℝ ∞ (Wm m) ∧ HasCompactSupport (Wm m) ∧
        tsupport (Wm m) ⊆ Q ∧ ∀ x, ‖Wm m x‖ ≤ B) ∧
      (∀ i, Tendsto (fun m => eLpNorm
        (fun x => Q.indicator (fun y => (Wm m y) i) x -
          Q.indicator (fun y => W y i) x) 2 volume) atTop (𝓝 0)) ∧
      (∀ i j, Tendsto (fun m => eLpNorm
        (fun x => fderiv ℝ (fun y => (Wm m y) i) x (EuclideanSpace.single j 1) -
          Q.indicator (DW i j) x) 2 volume) atTop (𝓝 0)) ∧
      (∀ᵐ x ∂volume, Tendsto (fun m => Wm m x) atTop (𝓝 (Q.indicator W x))) := by
  rcases eq_or_lt_of_le hB with hBzero | hBpos
  · subst B
    exact pair_bounded_smooth_approximation_zero c ℓ hℓ Q hQ W DW hW_H01 hW_bound
  · exact pair_bounded_smooth_approximation_pos c ℓ hℓ Q hQ W DW hW_H01 B hB hBpos hW_bound

/-- The zero extension of a bounded `H₀¹` field on a cube has bounded smooth approximants with
ambient `L²` convergence of values and derivatives and almost-everywhere convergence. This is the
bounded approximation step in the proof of the extension of the moment pairing to bounded H₀¹ tests,
sourced. -/
theorem bc_pair_bounded_approximation {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    (W : GKEK.Pos d → GKEK.Pos d) (DW : Fin d → Fin d → GKEK.Pos d → ℝ)
    (hW_H01 : GKEK.Internal.Wells.HasH01Closure Q W DW)
    (B : ℝ) (hB : 0 ≤ B)
    (hW_bound : ∀ᵐ x ∂(volume.restrict Q), ‖W x‖ ≤ B) :
    ∃ Wm : ℕ → GKEK.Pos d → GKEK.Pos d,
      (∀ m, ContDiff ℝ ∞ (Wm m) ∧ HasCompactSupport (Wm m) ∧
        tsupport (Wm m) ⊆ Q ∧ ∀ x, ‖Wm m x‖ ≤ B) ∧
      (∀ i, Tendsto (fun m => eLpNorm
        (fun x => Q.indicator (fun y => (Wm m y) i) x -
          Q.indicator (fun y => W y i) x) (2 : ℝ≥0∞) volume) atTop (𝓝 0)) ∧
      (∀ i j, Tendsto (fun m => eLpNorm
        (fun x => fderiv ℝ (fun y => (Wm m y) i) x (EuclideanSpace.single j 1) -
          Q.indicator (DW i j) x) (2 : ℝ≥0∞) volume) atTop (𝓝 0)) ∧
      (∀ᵐ x ∂volume, Tendsto (fun m => Wm m x) atTop (𝓝 (Q.indicator W x))) ∧
      tsupport (Q.indicator W) ⊆ closure Q ∧
      (∀ i, MemLp (Q.indicator (fun x => W x i)) (2 : ℝ≥0∞) volume) ∧
      (∀ i j, MemLp (Q.indicator (DW i j)) (2 : ℝ≥0∞) volume) ∧
      (∀ i j φ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ x, (Q.indicator (fun y => W y i) x) *
          fderiv ℝ φ x (EuclideanSpace.single j 1) ∂volume =
        -∫ x, (Q.indicator (DW i j) x) * φ x ∂volume) := by
  obtain ⟨Wm, hsequence, hvalue, hderivative, hae⟩ :=
    pair_bounded_approximation_sequence c ℓ hℓ Q hQ W DW hW_H01 B hB hW_bound
  have hmem := bc_pair_bounded_approximation_memLp c ℓ Q hQ W DW hW_H01
  have hweak := bc_pair_bounded_approximation_weakDerivative c ℓ Q hQ W DW hW_H01
  have hsupp : tsupport (Q.indicator W) ⊆ closure Q := by
    apply closure_minimal
    · intro x hx
      by_contra hxQ
      have hxnot : x ∉ Q := fun hx' => hxQ (subset_closure hx')
      exact hx (by simp [hxnot])
    · exact isClosed_closure
  refine ⟨Wm, hsequence, hvalue, hderivative, hae,
    hsupp, hmem.1, hmem.2, ?_⟩
  intro i j φ hφ hφc
  exact hweak i j φ hφ hφc

/-- The zero extension of a field on the cube is topologically supported in the closed cube. This is
the support clause of the bounded approximation step in the proof of the extension of the moment
pairing to bounded H₀¹ tests, sourced. -/
theorem bc_pair_bounded_approximation_support {d : ℕ} (Q : Set (GKEK.Pos d))
    (W : GKEK.Pos d → GKEK.Pos d) :
    tsupport (Q.indicator W) ⊆ closure Q := by
  apply closure_minimal
  · intro x hx
    by_contra hxQ
    have hxnot : x ∉ Q := fun hx' => hxQ (subset_closure hx')
    exact hx (by simp [hxnot])
  · exact isClosed_closure

end GKEK.Internal.Wells
