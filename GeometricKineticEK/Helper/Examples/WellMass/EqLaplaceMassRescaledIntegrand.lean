/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Function.Jacobian
public import GeometricKineticEK.Frozen.Defs.QuadMin
public import GeometricKineticEK.Helper.Examples.WellMass.EqLaplaceMassQuadraticLowerBound

/-! # Rescaled integrand for the quadratic-well Laplace asymptotic -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology
open scoped Matrix

namespace GKEK.Internal.Examples.WellMass

private def eqLaplaceMassQuadForm {d : ℕ} (Qa : Matrix (Fin d) (Fin d) ℝ)
    (z : GKEK.Pos d) : ℝ :=
  WithLp.ofLp z ⬝ᵥ Qa *ᵥ WithLp.ofLp z

private def eqLaplaceMassRemainder {d : ℕ} (U : GKEK.Pos d → ℝ)
    (qa : GKEK.Pos d) (Qa : Matrix (Fin d) (Fin d) ℝ) (z : GKEK.Pos d) : ℝ :=
  U (qa + z) - U qa - (1 / 2) * eqLaplaceMassQuadForm Qa z

private theorem eqLaplaceMassQuadForm_smul {d : ℕ} (Qa : Matrix (Fin d) (Fin d) ℝ)
    (a : ℝ) (z : GKEK.Pos d) :
    eqLaplaceMassQuadForm Qa (a • z) = a ^ 2 * eqLaplaceMassQuadForm Qa z := by
  simp [eqLaplaceMassQuadForm, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
  ring_nf

private theorem eqLaplaceMassRescaledRemainder_tendsto {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa : GKEK.Pos d)
    (Qa : Matrix (Fin d) (Fin d) ℝ) (hQa : GKEK.QuadMin U qa Qa)
    (y : GKEK.Pos d) :
    Tendsto (fun ε : ℝ =>
      eqLaplaceMassRemainder U qa Qa (Real.sqrt ε • y) / ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  by_cases hy : y = 0
  · subst y
    have hz (ε : ℝ) : Real.sqrt ε • (0 : GKEK.Pos d) = 0 := by simp
    simp [eqLaplaceMassRemainder, eqLaplaceMassQuadForm, hz]
  · have hmap : Tendsto (fun ε : ℝ => Real.sqrt ε • y)
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : GKEK.Pos d)) := by
      have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        have hcont : Tendsto Real.sqrt (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
          simpa only [Real.sqrt_zero] using
            (Real.continuous_sqrt.continuousAt : ContinuousAt Real.sqrt 0).tendsto
        exact hcont.mono_left nhdsWithin_le_nhds
      simpa using hsqrt.smul_const y
    have hlittle := hQa.2.comp_tendsto hmap
    have hratio := hlittle.tendsto_div_nhds_zero
    have hnorm (ε : ℝ) (hε : 0 < ε) :
        ‖Real.sqrt ε • y‖ ^ 2 = ε * ‖y‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt hε.le]
    have hscale : Tendsto
        (fun ε : ℝ => ‖Real.sqrt ε • y‖ ^ 2 / ε)
        (𝓝[>] (0 : ℝ)) (𝓝 (‖y‖ ^ 2)) := by
      apply (tendsto_congr' ?_).2
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => ‖y‖ ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 (‖y‖ ^ 2)))
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [hnorm ε hε]
      exact mul_div_cancel_left₀ (‖y‖ ^ 2) hε.ne'
    have hmul := hratio.mul hscale
    have hmulZero : Tendsto
        (fun ε : ℝ =>
          ((U (qa + Real.sqrt ε • y) - U qa -
              (1 / 2) * eqLaplaceMassQuadForm Qa (Real.sqrt ε • y)) /
              ‖Real.sqrt ε • y‖ ^ 2) *
            (‖Real.sqrt ε • y‖ ^ 2 / ε))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [Function.comp_apply, eqLaplaceMassQuadForm, zero_mul] using hmul
    have hrem : Tendsto
        (fun ε : ℝ => eqLaplaceMassRemainder U qa Qa
          (Real.sqrt ε • y) / ε)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      apply hmulZero.congr'
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hz : Real.sqrt ε • y ≠ 0 := smul_ne_zero (Real.sqrt_pos.2 hε).ne' hy
      have hnz : ‖Real.sqrt ε • y‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      change
        ((U (qa + Real.sqrt ε • y) - U qa -
            (1 / 2) * eqLaplaceMassQuadForm Qa (Real.sqrt ε • y)) /
            ‖Real.sqrt ε • y‖ ^ 2) * (‖Real.sqrt ε • y‖ ^ 2 / ε) =
          eqLaplaceMassRemainder U qa Qa (Real.sqrt ε • y) / ε
      dsimp [eqLaplaceMassRemainder]
      field_simp [hnz, hε.ne']
    exact hrem

private theorem eqLaplaceMassIntegralRescaling {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa : GKEK.Pos d) (r ε : ℝ)
    (hε : 0 < ε) :
    (∫ q in Metric.ball qa r, Real.exp (-U q / ε)) =
      ε ^ ((d : ℝ) / 2) * Real.exp (-U qa / ε) *
        ∫ y : GKEK.Pos d,
          (if ‖Real.sqrt ε • y‖ < r then
            Real.exp (-(U (qa + Real.sqrt ε • y) - U qa) / ε) else 0) := by
  let s : ℝ := Real.sqrt ε
  let B : Set (GKEK.Pos d) := Metric.ball (0 : GKEK.Pos d) (r / s)
  let F : GKEK.Pos d → GKEK.Pos d := fun y => qa + s • y
  have hs : 0 < s := by simp [s, Real.sqrt_pos.2 hε]
  have hB : MeasurableSet B := by
    change MeasurableSet (Metric.ball (0 : GKEK.Pos d) (r / s))
    exact measurableSet_ball
  have hmem (y : GKEK.Pos d) :
      ‖s • y‖ < r ↔ y ∈ B := by
    change ‖s • y‖ < r ↔ dist y 0 < r / s
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    constructor
    · intro hy
      have hy' : ‖y‖ * s < r := by simpa [mul_comm] using hy
      exact (lt_div_iff₀ hs).2 hy'
    · intro hy
      have hy' := (lt_div_iff₀ hs).1 hy
      nlinarith only [hy']
  have himage : F '' B = Metric.ball qa r := by
    ext q
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : ‖s • y‖ < r := (hmem y).2 hy
      simpa [F, dist_eq_norm] using hy'
    · intro hq
      refine ⟨s⁻¹ • (q - qa), ?_, ?_⟩
      · apply (hmem _).1
        have hcancel : s • (s⁻¹ • (q - qa)) = q - qa := by
          simp [smul_smul, hs.ne']
        simpa [hcancel, dist_eq_norm] using hq
      · simp [F, smul_smul, hs.ne']
  have hderiv : ∀ y ∈ B,
      HasFDerivWithinAt F (s • ContinuousLinearMap.id ℝ (GKEK.Pos d)) B y := by
    intro y hy
    have h : HasFDerivAt F (s • ContinuousLinearMap.id ℝ (GKEK.Pos d)) y := by
      simpa [F, smul_apply] using
        (((hasFDerivAt_id (𝕜 := ℝ) y).const_smul (R := ℝ) s).const_add qa)
    exact h.hasFDerivWithinAt
  have hinj : Set.InjOn F B := by
    intro x hx y hy hxy
    have hsmul : s • x = s • y := by
      have hsub := congrArg (fun z : GKEK.Pos d => z - qa) hxy
      simpa [F] using hsub
    apply_fun (fun z : GKEK.Pos d => s⁻¹ • z) at hsmul
    simpa [smul_smul, hs.ne'] using hsmul
  have hdet : |(s • ContinuousLinearMap.id ℝ (GKEK.Pos d)).det| = s ^ d := by
    change |LinearMap.det (s •
      (ContinuousLinearMap.id ℝ (GKEK.Pos d) : GKEK.Pos d →ₗ[ℝ] GKEK.Pos d))| = s ^ d
    have hId : (ContinuousLinearMap.id ℝ (GKEK.Pos d) :
        GKEK.Pos d →ₗ[ℝ] GKEK.Pos d) =
          (LinearMap.id : GKEK.Pos d →ₗ[ℝ] GKEK.Pos d) := by
      ext x
      rfl
    rw [hId, LinearMap.det_smul, LinearMap.det_id]
    simp [abs_of_pos hs]
  have hpref : s ^ d = ε ^ ((d : ℝ) / 2) := by
    dsimp [s]
    rw [← Real.rpow_natCast (Real.sqrt ε) d]
    exact (Real.rpow_div_two_eq_sqrt (x := ε) (r := (d : ℝ)) hε.le).symm
  rw [← himage]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hB hderiv hinj]
  simp only [hdet, smul_eq_mul]
  calc
    (∫ y in B, s ^ d * Real.exp (-U (F y) / ε)) =
        ∫ y in B, (s ^ d * Real.exp (-U qa / ε)) *
          Real.exp (-(U (F y) - U qa) / ε) := by
      apply setIntegral_congr_fun hB
      intro y hy
      have hexp : -U (F y) / ε = -U qa / ε - (U (F y) - U qa) / ε := by
        field_simp
        ring_nf
      change s ^ d * Real.exp (-U (F y) / ε) =
        (s ^ d * Real.exp (-U qa / ε)) * Real.exp (-(U (F y) - U qa) / ε)
      rw [hexp, sub_eq_add_neg, Real.exp_add]
      ring_nf
    _ = (s ^ d * Real.exp (-U qa / ε)) *
        ∫ y in B, Real.exp (-(U (F y) - U qa) / ε) := by
      rw [integral_const_mul]
    _ = (s ^ d * Real.exp (-U qa / ε)) *
        ∫ y : GKEK.Pos d,
          (if ‖s • y‖ < r then Real.exp (-(U (F y) - U qa) / ε) else 0) := by
      congr 1
      calc
        (∫ y in B, Real.exp (-(U (F y) - U qa) / ε)) =
            ∫ y in B, (if ‖s • y‖ < r then
              Real.exp (-(U (F y) - U qa) / ε) else 0) := by
          apply setIntegral_congr_fun hB
          intro y hy
          have hy' : ‖s • y‖ < r := (hmem y).2 hy
          simp [hy']
        _ = ∫ y : GKEK.Pos d,
            (if ‖s • y‖ < r then Real.exp (-(U (F y) - U qa) / ε) else 0) :=
          setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
            have hnot : ¬ ‖s • y‖ < r := fun h => hy ((hmem y).1 h)
            simp [hnot])
  rw [hpref]

private theorem eqLaplaceMassRescaledBound {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa : GKEK.Pos d) (r c ρ : ℝ)
    (hc : 0 < c) (hlower : ∀ z : GKEK.Pos d, ‖z‖ < ρ →
      c * ‖z‖ ^ 2 ≤ U (qa + z) - U qa)
    (hrρ : r < ρ) (ε : ℝ) (hε : 0 < ε)
    (y : GKEK.Pos d) :
    0 ≤ (if ‖Real.sqrt ε • y‖ < r then
      Real.exp (-(U (qa + Real.sqrt ε • y) - U qa) / ε) else 0) ∧
      (if ‖Real.sqrt ε • y‖ < r then
        Real.exp (-(U (qa + Real.sqrt ε • y) - U qa) / ε) else 0) ≤
          Real.exp (-c * ‖y‖ ^ 2) := by
  by_cases hy : ‖Real.sqrt ε • y‖ < r
  · have hlocal : c * ‖Real.sqrt ε • y‖ ^ 2 ≤
        U (qa + Real.sqrt ε • y) - U qa :=
      hlower _ (lt_trans hy hrρ)
    have hscale : ‖Real.sqrt ε • y‖ ^ 2 = ε * ‖y‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt hε.le]
    have hexp : -(U (qa + Real.sqrt ε • y) - U qa) / ε ≤ -c * ‖y‖ ^ 2 := by
      have hdiv := div_le_div_of_nonneg_right hlocal hε.le
      have hdiv' : c * ‖y‖ ^ 2 ≤
          (U (qa + Real.sqrt ε • y) - U qa) / ε := by
        calc
          c * ‖y‖ ^ 2 = (c * ‖Real.sqrt ε • y‖ ^ 2) / ε := by
            rw [hscale]
            field_simp [hε.ne']
          _ ≤ (U (qa + Real.sqrt ε • y) - U qa) / ε := hdiv
      simpa only [neg_div, neg_mul] using neg_le_neg hdiv'
    constructor
    · rw [ite_eq_left hy]
      exact (Real.exp_pos _).le
    · rw [ite_eq_left hy]
      exact Real.exp_le_exp.mpr hexp
  · simp [hy, Real.exp_nonneg]

/-- The rescaled integrand step in the proof of equation (eq:laplace-mass); manuscript theorem
proof. For the quadratic minimum, the fixed-well rescaling gives the integral identity, Gaussian
majorant, and pointwise zero-temperature limit. -/
theorem eqLaplaceMassRescaledIntegrand {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU : LocallyLipschitz U) (qa : GKEK.Pos d)
    (Qa : Matrix (Fin d) (Fin d) ℝ) (hQa : GKEK.QuadMin U qa Qa) :
    ∃ c ρ : ℝ, 0 < c ∧ 0 < ρ ∧
      (∀ z : GKEK.Pos d, ‖z‖ < ρ → c * ‖z‖ ^ 2 ≤ U (qa + z) - U qa) ∧
      ∀ r : ℝ, 0 < r → r < ρ →
        let f := fun (ε : ℝ) (y : GKEK.Pos d) =>
          if ‖Real.sqrt ε • y‖ < r then
            Real.exp (-(U (qa + Real.sqrt ε • y) - U qa) / ε) else 0
        (∀ ε : ℝ, 0 < ε →
          ((∫ q in Metric.ball qa r, Real.exp (-U q / ε)) =
            ε ^ ((d : ℝ) / 2) * Real.exp (-U qa / ε) * ∫ y : GKEK.Pos d, f ε y ∧
            ∀ y, 0 ≤ f ε y ∧ f ε y ≤ Real.exp (-c * ‖y‖ ^ 2))) ∧
          ∀ y, Tendsto (fun ε : ℝ => f ε y) (𝓝[>] (0 : ℝ))
            (𝓝 (Real.exp (-(1 / 2) *
              (WithLp.ofLp y ⬝ᵥ Qa *ᵥ WithLp.ofLp y)))) := by
  have _hU := hU
  obtain ⟨c, ρ, hc, hρ, hlower⟩ :=
    eqLaplaceMassQuadraticLowerBound U qa Qa hQa
  refine ⟨c, ρ, hc, hρ, hlower, ?_⟩
  intro r hr hrρ
  refine ⟨?_, ?_⟩
  · intro ε hε
    refine ⟨?_, ?_⟩
    · exact eqLaplaceMassIntegralRescaling U qa r ε hε
    · intro y
      exact eqLaplaceMassRescaledBound U qa r c ρ hc hlower hrρ ε hε y
  · intro y
    have hquot : Tendsto (fun ε : ℝ =>
        (U (qa + Real.sqrt ε • y) - U qa) / ε)
        (𝓝[>] (0 : ℝ))
        (𝓝 ((1 / 2) * eqLaplaceMassQuadForm Qa y)) := by
      have hrem := eqLaplaceMassRescaledRemainder_tendsto U qa Qa hQa y
      have hquad (ε : ℝ) (hε : 0 < ε) :
          eqLaplaceMassQuadForm Qa (Real.sqrt ε • y) =
            ε * eqLaplaceMassQuadForm Qa y := by
        rw [eqLaplaceMassQuadForm_smul]
        rw [Real.sq_sqrt hε.le]
      have hbase : Tendsto
          (fun ε : ℝ => (1 / 2) * eqLaplaceMassQuadForm Qa y +
            eqLaplaceMassRemainder U qa Qa (Real.sqrt ε • y) / ε)
          (𝓝[>] (0 : ℝ))
          (𝓝 ((1 / 2) * eqLaplaceMassQuadForm Qa y)) := by
        simpa using (tendsto_const_nhds.add hrem)
      apply hbase.congr'
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        rw [eqLaplaceMassRemainder, hquad ε hε]
        field_simp [hε.ne']
        ring_nf
    have hexp : Tendsto (fun ε : ℝ =>
        Real.exp (-((U (qa + Real.sqrt ε • y) - U qa) / ε)))
        (𝓝[>] (0 : ℝ))
        (𝓝 (Real.exp (-(1 / 2) * eqLaplaceMassQuadForm Qa y))) := by
      have hneg := hquot.neg
      have hconv := Real.continuous_exp.continuousAt.tendsto.comp hneg
      have harg : -((1 / 2) * eqLaplaceMassQuadForm Qa y) =
          -(1 / 2) * eqLaplaceMassQuadForm Qa y := by ring_nf
      rw [harg] at hconv
      exact hconv
    have hinside : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖Real.sqrt ε • y‖ < r := by
      have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        have hcont : Tendsto Real.sqrt (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
          simpa only [Real.sqrt_zero] using
            (Real.continuous_sqrt.continuousAt : ContinuousAt Real.sqrt 0).tendsto
        exact hcont.mono_left nhdsWithin_le_nhds
      have ht : Tendsto (fun ε : ℝ => Real.sqrt ε • y)
          (𝓝[>] (0 : ℝ)) (𝓝 (0 : GKEK.Pos d)) := by
        simpa using hsqrt.smul_const y
      filter_upwards [Metric.tendsto_nhds.1 ht r hr] with ε hε
      simpa using hε
    have heq : (fun ε : ℝ =>
        if ‖Real.sqrt ε • y‖ < r then
          Real.exp (-(U (qa + Real.sqrt ε • y) - U qa) / ε) else 0) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun ε => Real.exp (-((U (qa + Real.sqrt ε • y) - U qa) / ε))) := by
      filter_upwards [hinside, self_mem_nhdsWithin] with ε hε hεpos
      rw [ite_eq_left hε]
      field_simp [hεpos.ne']
    have hlimit := (tendsto_congr' heq).2 hexp
    simpa [eqLaplaceMassQuadForm] using hlimit

end GKEK.Internal.Examples.WellMass

end
