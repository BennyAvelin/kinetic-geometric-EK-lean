/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib

/-!
# Polynomial lower bound for a fixed-neighborhood Gibbs mass
-/

@[expose] public section

namespace GKEK.Internal.Diffusive

open MeasureTheory
open scoped Pointwise Topology

/-- The polynomial lower bound step in the proof of Lemma (cg:lem:fixed-comparison). A finite convex
profile that vanishes at the origin has a polynomial lower bound for its Gibbs mass on a fixed open
convex neighborhood of the origin. -/
theorem fixedComparison_polynomialLowerBound {N : ℕ}
    (K V : Set (EuclideanSpace ℝ (Fin N)))
    (hKopen : IsOpen K) (hKbounded : Bornology.IsBounded K) (hKconvex : Convex ℝ K)
    (hKzero : (0 : EuclideanSpace ℝ (Fin N)) ∈ K)
    (hVopen : IsOpen V) (hKclosure : closure K ⊆ V) (hVconvex : Convex ℝ V)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (hfconvex : ConvexOn ℝ V f)
    (hfnonneg : ∀ x ∈ V, 0 ≤ f x) (hfzero : f 0 = 0) :
    ∃ c_f ε₀ : ℝ, 0 < c_f ∧ 0 < ε₀ ∧
      ∀ ε, 0 < ε → ε < ε₀ →
        c_f * ε ^ N ≤ ∫ x in K, Real.exp (-f x / ε) := by
  let E := EuclideanSpace ℝ (Fin N)
  have hKV : K ⊆ V := subset_closure.trans hKclosure
  have hfV : ConvexOn ℝ V f := ⟨hVconvex, hfconvex.2⟩
  have hfK : ConvexOn ℝ K f := hfV.subset hKV hKconvex
  obtain ⟨L, t, ht, hLip⟩ := hfK.locallyLipschitzOn hKopen hKzero
  rw [hKopen.nhdsWithin_eq hKzero] at ht
  have h0V : (0 : E) ∈ V := hKclosure (subset_closure hKzero)
  have hneigh := Filter.inter_mem ht
    (Filter.inter_mem (hKopen.mem_nhds hKzero) (hVopen.mem_nhds h0V))
  have hKVinter : K ∩ V = K := Set.inter_eq_left.mpr hKV
  have hneigh' : t ∩ K ∈ 𝓝 (0 : E) := by simpa [hKVinter] using hneigh
  obtain ⟨r, hr, hrball⟩ := Metric.mem_nhds_iff.mp hneigh'
  have hL : 0 ≤ (L : ℝ) := L.2
  let M : ℝ := (L : ℝ) + 1
  have hM : 0 < M := by dsimp [M]; linarith
  let A : ℝ := Real.exp (-1) * (volume (Metric.ball (0 : E) 1)).toReal
  have hunitPos : 0 < volume (Metric.ball (0 : E) 1) :=
    Metric.measure_ball_pos volume 0 one_pos
  have hunitTop : volume (Metric.ball (0 : E) 1) < ⊤ := measure_ball_lt_top
  have hunitReal : 0 < (volume (Metric.ball (0 : E) 1)).toReal :=
    ENNReal.toReal_pos (ne_of_gt hunitPos) hunitTop.ne
  have hA : 0 < A := by
    dsimp [A]
    positivity
  refine ⟨A / M ^ N, r * M, div_pos hA (pow_pos hM N), mul_pos hr hM, ?_⟩
  intro ε hε hε₀
  let ρ : ℝ := ε / M
  have hρ : 0 < ρ := by dsimp [ρ]; exact div_pos hε hM
  have hρr : ρ < r := by
    apply (div_lt_iff₀ hM).2
    simpa [ρ, mul_comm] using hε₀
  have hballK : Metric.ball (0 : E) ρ ⊆ K := by
    intro x hx
    exact (hrball ((Metric.ball_subset_ball hρr.le) hx)).2
  have h0t : (0 : E) ∈ t := by
    exact (hrball (Metric.mem_ball_self hr)).1
  let g : E → ℝ := fun x => Real.exp (-f x / ε)
  have hgCont : ContinuousOn g K := by
    dsimp [g]
    exact Real.continuous_exp.comp_continuousOn
      ((hfK.continuousOn hKopen).neg.div_const ε)
  have hgMeas : AEStronglyMeasurable g (volume.restrict K) :=
    hgCont.aestronglyMeasurable hKopen.measurableSet
  have hKfinite : volume K ≠ ⊤ := (hKbounded.measure_lt_top).ne
  have hgBound : ∀ᵐ x ∂(volume.restrict K), ‖g x‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem hKopen.measurableSet] with x hx
    have hfx : 0 ≤ f x := hfnonneg x (hKV hx)
    have harg : -f x / ε ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
    simpa [g, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using
      (Real.exp_le_one_iff.mpr harg)
  have hgInt : IntegrableOn g K volume := by
    have hgBound' : ∀ᵐ x ∂((volume.restrict K).restrict Set.univ), ‖g x‖ ≤ 1 := by
      rw [Measure.restrict_univ]
      exact hgBound
    have h : IntegrableOn g Set.univ (volume.restrict K) :=
      Measure.integrableOn_of_bounded (μ := volume.restrict K) (s := Set.univ)
        (by simpa using hKfinite) hgMeas hgBound'
    simpa [IntegrableOn] using h
  have hgNonneg : 0 ≤ᵐ[volume.restrict K] g := by
    filter_upwards with x
    exact le_of_lt (Real.exp_pos _)
  have hset :
      (∫ x in Metric.ball (0 : E) ρ, g x) ≤ ∫ x in K, g x :=
    setIntegral_mono_set hgInt hgNonneg (Filter.Eventually.of_forall hballK)
  have hpoint : ∀ x ∈ Metric.ball (0 : E) ρ, Real.exp (-1) ≤ g x := by
    intro x hx
    have hxK : x ∈ K := hballK hx
    have hxt : x ∈ t := (hrball ((Metric.ball_subset_ball hρr.le) hx)).1
    have hdist := hLip.dist_le_mul x hxt 0 h0t
    have hfx : f x ≤ (L : ℝ) * dist x 0 := by
      have hfx0 : 0 ≤ f x := hfnonneg x (hKV hxK)
      simpa [hfzero, abs_of_nonneg hfx0] using hdist
    have hdistx : dist x 0 < ρ := by simpa using hx
    have hfxε : f x ≤ ε := by
      calc
        f x ≤ (L : ℝ) * dist x 0 := hfx
        _ ≤ M * dist x 0 := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) dist_nonneg
        _ ≤ M * ρ := mul_le_mul_of_nonneg_left hdistx.le hM.le
        _ = ε := by dsimp [ρ]; field_simp
    apply Real.exp_le_exp.mpr
    have hdiv : f x / ε ≤ 1 := div_le_one_of_le₀ hfxε hε.le
    simpa only [neg_div] using neg_le_neg hdiv
  have hballInt : IntegrableOn g (Metric.ball (0 : E) ρ) volume := hgInt.mono_set hballK
  have hballLower : A * ρ ^ N ≤ ∫ x in Metric.ball (0 : E) ρ, g x := by
    have hmono :
        (∫ x in Metric.ball (0 : E) ρ, (fun _ : E => Real.exp (-1)) x) ≤
          ∫ x in Metric.ball (0 : E) ρ, g x := by
      apply setIntegral_mono_of_nonneg
      · intro x hx
        exact le_of_lt (Real.exp_pos _)
      · exact hpoint
      · exact hballInt
    have hvolume : (volume (Metric.ball (0 : E) ρ)).toReal =
        ρ ^ N * (volume (Metric.ball (0 : E) 1)).toReal := by
      have hballEq : Metric.ball (0 : E) ρ = ρ • Metric.ball (0 : E) 1 := by
        calc
          Metric.ball (0 : E) ρ = Metric.ball (ρ • (0 : E)) (‖ρ‖ * 1) := by
            simp [Real.norm_of_nonneg hρ.le]
          _ = ρ • Metric.ball (0 : E) 1 := (_root_.smul_ball hρ.ne' (0 : E) 1).symm
      rw [hballEq, Measure.addHaar_smul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (abs_nonneg _)]
      rw [finrank_euclideanSpace_fin, abs_of_nonneg (pow_nonneg hρ.le N)]
    calc
      A * ρ ^ N = Real.exp (-1) * (volume (Metric.ball (0 : E) ρ)).toReal := by
        rw [hvolume]
        dsimp [A]
        ring
      _ = ∫ x in Metric.ball (0 : E) ρ, (fun _ : E => Real.exp (-1)) x := by
        rw [setIntegral_const, measureReal_def, smul_eq_mul]
        ring
      _ ≤ ∫ x in Metric.ball (0 : E) ρ, g x := hmono
  calc
    (A / M ^ N) * ε ^ N = A * ρ ^ N := by
      ring
    _ ≤ ∫ x in Metric.ball (0 : E) ρ, g x := hballLower
    _ ≤ ∫ x in K, g x := hset
    _ = ∫ x in K, Real.exp (-f x / ε) := by rfl

end GKEK.Internal.Diffusive
