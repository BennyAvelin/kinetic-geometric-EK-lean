/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticDivergenceFiniteWeight
import TauCeti.Analysis.Calculus.Gradient

/-!
# Energy cutoff tail bounds
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Cauchy

private theorem kineticCutoffProfileDerivativeBounds {χ₀ : ℝ → ℝ}
    (hχsmooth : ContDiff ℝ ∞ χ₀) (hχzero : ∀ s, 2 ≤ s → χ₀ s = 0) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ s, 0 ≤ s → |deriv χ₀ s| ≤ A ∧ |deriv (deriv χ₀) s| ≤ B := by
  have hχderiv : Continuous (deriv χ₀) :=
    hχsmooth.continuous_deriv (n := ∞) (by norm_num)
  have hχsmooth' : ContDiff ℝ ∞ (deriv χ₀) :=
    (contDiff_infty_iff_deriv.mp hχsmooth).2
  have hχderiv' : Continuous (deriv (deriv χ₀)) :=
    hχsmooth'.continuous_deriv (n := ∞) (by norm_num)
  obtain ⟨A₀, hA₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hχderiv.continuousOn
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hχderiv'.continuousOn
  refine ⟨max A₀ 0, max B₀ 0, le_max_right _ _, le_max_right _ _, ?_⟩
  intro s hs
  by_cases hs2 : s ≤ 2
  · have hsI : s ∈ Icc (0 : ℝ) 2 := ⟨hs, hs2⟩
    constructor
    · have htmp := (hA₀ s hsI).trans (le_max_left A₀ 0)
      simpa only [Real.norm_eq_abs] using htmp
    · have htmp := (hB₀ s hsI).trans (le_max_left B₀ 0)
      simpa only [Real.norm_eq_abs] using htmp
  · have hs2' : 2 < s := lt_of_not_ge hs2
    have hev : χ₀ =ᶠ[𝓝 s] (fun _ : ℝ => 0) := by
      filter_upwards [eventually_gt_nhds hs2'] with y hy
      exact hχzero y (le_of_lt hy)
    have hd := (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
    have hfirst : deriv χ₀ s = 0 := by simpa using hd.deriv
    have hev' : deriv χ₀ =ᶠ[𝓝 s] (fun _ : ℝ => 0) := by
      filter_upwards [hev.deriv] with y hy
      simpa using hy
    have hd' := (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev'
    have hsecond : deriv (deriv χ₀) s = 0 := by simpa using hd'.deriv
    simp [hfirst, hsecond]

private theorem kineticCutoffProfileDerivativesZeroBelowOne {χ₀ : ℝ → ℝ}
    (hχmono : Antitone χ₀)
    (hχone : ∀ s, s ∈ Icc (0 : ℝ) 1 → χ₀ s = 1)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    deriv χ₀ s = 0 ∧ (s = 0 ∨ deriv (deriv χ₀) s = 0) := by
  by_cases hs : s = 0
  · subst s
    have hmin : IsLocalMin χ₀ 0 := by
      change ∀ᶠ y in 𝓝 0, χ₀ 0 ≤ χ₀ y
      rw [Metric.eventually_nhds_iff]
      refine ⟨1, by norm_num, ?_⟩
      intro y hy
      have hyabs : |y| < 1 := by simpa [Real.dist_eq] using hy
      by_cases hy0 : y ≤ 0
      · exact hχmono hy0
      · have hyI : y ∈ Icc (0 : ℝ) 1 := by
          refine ⟨le_of_not_ge hy0, ?_⟩
          exact le_of_lt (by nlinarith [abs_lt.mp hyabs])
        rw [hχone 0 (by norm_num), hχone y hyI]
    exact ⟨hmin.deriv_eq_zero, Or.inl rfl⟩
  · have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
    have hev : χ₀ =ᶠ[𝓝 s] (fun _ : ℝ => 1) := by
      filter_upwards [eventually_gt_nhds hspos, eventually_lt_nhds hs1] with y hy0 hy1
      exact hχone y ⟨le_of_lt hy0, le_of_lt hy1⟩
    have hd := (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev
    have hfirst : deriv χ₀ s = 0 := by simpa using hd.deriv
    have hev' : deriv χ₀ =ᶠ[𝓝 s] (fun _ : ℝ => 0) := by
      filter_upwards [hev.deriv] with y hy
      simpa using hy
    have hd' := (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev'
    have hsecond : deriv (deriv χ₀) s = 0 := by simpa using hd'.deriv
    exact ⟨hfirst, Or.inr hsecond⟩

private theorem kineticCutoffProfileDerivativesZeroAboveTwo {χ₀ : ℝ → ℝ}
    (hχzero : ∀ s, 2 ≤ s → χ₀ s = 0)
    {s : ℝ} (hs : 2 < s) :
    deriv χ₀ s = 0 ∧ deriv (deriv χ₀) s = 0 := by
  have hev : χ₀ =ᶠ[𝓝 s] (fun _ : ℝ => 0) := by
    filter_upwards [eventually_gt_nhds hs] with y hy
    exact hχzero y (le_of_lt hy)
  have hd := (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  have hfirst : deriv χ₀ s = 0 := by simpa using hd.deriv
  have hev' : deriv χ₀ =ᶠ[𝓝 s] (fun _ : ℝ => 0) := by
    filter_upwards [hev.deriv] with y hy
    simpa using hy
  have hd' := (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev'
  have hsecond : deriv (deriv χ₀) s = 0 := by simpa using hd'.deriv
  exact ⟨hfirst, hsecond⟩

private theorem kineticCutoffMomentumGradientFormula {d : ℕ}
    (χ₀ : ℝ → ℝ) (hχsmooth : ContDiff ℝ ∞ χ₀)
    (U : Pos d → ℝ) (R : ℝ) (hR : 0 < R) (x : Phase d) :
    GKEK.gradP (fun z => GKEK.hamiltonianCutoff χ₀ U R z.2) (0, x) =
      (deriv χ₀ (GKEK.ham U x / R) / R) • x.p := by
  change gradient (fun p : Pos d => χ₀ ((U x.q + ‖p‖ ^ 2 / 2) / R)) x.p = _
  let g : Pos d → ℝ := fun p => (U x.q + ‖p‖ ^ 2 / 2) / R
  have hg : HasGradientAt g ((R⁻¹) • x.p) x.p := by
    have h := TauCeti.hasGradientAt_mul_norm_sq_add (R⁻¹) (U x.q / R) x.p
    convert h using 1
    · ext p
      dsimp [g]
      field_simp [ne_of_gt hR]
      ring
  have hχdiff : Differentiable ℝ χ₀ := hχsmooth.differentiable (by simp)
  have hχ' : HasDerivAt χ₀ (deriv χ₀ (g x.p)) (g x.p) :=
    (hχdiff (g x.p)).hasDerivAt
  have hgrad := hχ'.comp_hasGradientAt hg |>.gradient
  have harg : g x.p = GKEK.ham U x / R := by
    simp [g, GKEK.ham, Phase.q, Phase.p]
  rw [harg] at hgrad
  simpa [g, Function.comp_def, div_eq_mul_inv, smul_smul, smul_eq_mul,
    mul_comm, mul_left_comm, mul_assoc, Phase.q, Phase.p, GKEK.ham] using hgrad

private theorem kineticCutoffHamiltonianContinuous {d : ℕ} (U : Pos d → ℝ)
    (hLip : LocallyLipschitz U) : Continuous (GKEK.ham U) := by
  have hq : LipschitzWith 1 (GKEK.Phase.q : Phase d → Pos d) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change ‖(WithLp.ofLp x).1 - (WithLp.ofLp y).1‖ ≤ 1 * ‖x - y‖
    rw [one_mul, ← WithLp.ofLp_sub (p := (2 : ℝ≥0∞))]
    exact WithLp.norm_fst_le (p := (2 : ℝ≥0∞)) (α := Pos d) (β := Pos d) (x - y)
  have hp : LipschitzWith 1 (GKEK.Phase.p : Phase d → Pos d) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change ‖(WithLp.ofLp x).2 - (WithLp.ofLp y).2‖ ≤ 1 * ‖x - y‖
    rw [one_mul, ← WithLp.ofLp_sub (p := (2 : ℝ≥0∞))]
    exact WithLp.norm_snd_le (p := (2 : ℝ≥0∞)) (α := Pos d) (β := Pos d) (x - y)
  have hU : Continuous U := hLip.continuous
  have hUq : Continuous (fun x : Phase d => U x.q) := hU.comp hq.continuous
  have hpNorm : Continuous (fun x : Phase d => ‖x.p‖) := continuous_norm.comp hp.continuous
  change Continuous (fun x : Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
  exact hUq.add ((hpNorm.pow 2).div_const 2)

private theorem kineticCutoffValueContinuous {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U) (γ ε R : ℝ)
    (χ₀ : ℝ → ℝ) (hχsmooth : ContDiff ℝ ∞ χ₀) :
    Continuous (GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R) := by
  have hH := kineticCutoffHamiltonianContinuous U hLip
  have hχsmooth' : ContDiff ℝ ∞ (deriv χ₀) :=
    (contDiff_infty_iff_deriv.mp hχsmooth).2
  have hχ' : Continuous (deriv χ₀) :=
    hχsmooth.continuous_deriv (n := ∞) (by norm_num)
  have hχ'' : Continuous (deriv (deriv χ₀)) :=
    hχsmooth'.continuous_deriv (n := ∞) (by norm_num)
  have hp : Continuous (fun x : Phase d => ‖x.p‖ ^ 2) := by
    have hpLip : LipschitzWith 1 (GKEK.Phase.p : Phase d → Pos d) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      change ‖(WithLp.ofLp x).2 - (WithLp.ofLp y).2‖ ≤ 1 * ‖x - y‖
      rw [one_mul, ← WithLp.ofLp_sub (p := (2 : ℝ≥0∞))]
      exact WithLp.norm_snd_le (p := (2 : ℝ≥0∞)) (α := Pos d) (β := Pos d) (x - y)
    exact (continuous_norm.comp hpLip.continuous).pow 2
  have hs : Continuous (fun x : Phase d => GKEK.ham U x / R) := hH.div_const R
  have hχ's : Continuous (fun x : Phase d => deriv χ₀ (GKEK.ham U x / R)) := hχ'.comp hs
  have hχ''s : Continuous
      (fun x : Phase d => deriv (deriv χ₀) (GKEK.ham U x / R)) := hχ''.comp hs
  unfold GKEK.hamiltonianCutoffLimitOperatorValue
  dsimp only
  fun_prop

private theorem kineticCutoffUniformPointwiseBounds {d : ℕ}
    (hd : 1 ≤ d) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (χ₀ : ℝ → ℝ) (hχsmooth : ContDiff ℝ ∞ χ₀)
    (hχmono : Antitone χ₀)
    (hχone : ∀ s, s ∈ Icc (0 : ℝ) 1 → χ₀ s = 1)
    (hχzero : ∀ s, 2 ≤ s → χ₀ s = 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ U : Pos d → ℝ, LocallyLipschitz U → (∀ q, 0 ≤ U q) →
        ∀ R : ℝ, 1 ≤ R → ∀ x : Phase d,
          ‖GKEK.gradP (fun z => GKEK.hamiltonianCutoff χ₀ U R z.2) (0, x)‖ ≤
            C * R ^ (-(1 / 2 : ℝ)) ∧
          |GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R x| ≤
            C * Set.indicator {x | R ≤ GKEK.ham U x ∧ GKEK.ham U x ≤ 2 * R}
              (fun _ => 1) x := by
  obtain ⟨A, B, hA, hB, hderiv⟩ := kineticCutoffProfileDerivativeBounds hχsmooth hχzero
  let Cgrad : ℝ := 2 * A
  let Cop : ℝ := γ * A * ((d : ℝ) * ε + 4) + 4 * γ * ε * B
  let C : ℝ := max Cgrad Cop
  have hCgrad : 0 ≤ Cgrad := by dsimp [Cgrad]; positivity
  have hCop : 0 ≤ Cop := by dsimp [Cop]; positivity
  have hCnonneg : 0 ≤ C := le_max_of_le_left hCgrad
  refine ⟨C, le_max_of_le_left hCgrad, ?_⟩
  intro U hLip hU0 R hRone x
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hRone
  have hHnonneg : 0 ≤ GKEK.ham U x := by
    rw [GKEK.ham]
    positivity [hU0 x.q]
  have hgradFormula := kineticCutoffMomentumGradientFormula χ₀ hχsmooth U R hRpos x
  have hnormFormula :
      ‖GKEK.gradP (fun z => GKEK.hamiltonianCutoff χ₀ U R z.2) (0, x)‖ =
        |deriv χ₀ (GKEK.ham U x / R) / R| * ‖x.p‖ := by
    rw [hgradFormula, norm_smul, Real.norm_eq_abs]
  have hgradBound :
      ‖GKEK.gradP (fun z => GKEK.hamiltonianCutoff χ₀ U R z.2) (0, x)‖ ≤
        C * R ^ (-(1 / 2 : ℝ)) := by
    let s : ℝ := GKEK.ham U x / R
    have hs0 : 0 ≤ s := by dsimp [s]; exact div_nonneg hHnonneg hRpos.le
    by_cases hlow : R ≤ GKEK.ham U x
    · by_cases hhigh : GKEK.ham U x ≤ 2 * R
      · have hkin : ‖x.p‖ ^ 2 ≤ 4 * R := by
          rw [GKEK.ham] at hhigh
          have hU := hU0 x.q
          nlinarith [sq_nonneg ‖x.p‖]
        have hpnorm : ‖x.p‖ ≤ 2 * Real.sqrt R := by
          have hpnonneg : 0 ≤ ‖x.p‖ := norm_nonneg _
          have hsqrt_nonneg : 0 ≤ Real.sqrt R := Real.sqrt_nonneg _
          nlinarith [sq_nonneg (‖x.p‖ - 2 * Real.sqrt R), Real.sq_sqrt hRpos.le]
        have hsI : s ∈ Icc (1 : ℝ) 2 := by
          dsimp [s]
          constructor
          · apply (le_div_iff₀ hRpos).2
            simpa using hlow
          · apply (div_le_iff₀ hRpos).2
            exact hhigh
        have hprof := hderiv s (div_nonneg hHnonneg hRpos.le)
        have hderivBound : |deriv χ₀ s / R| ≤ A / R := by
          rw [abs_div, abs_of_pos hRpos]
          exact div_le_div_of_nonneg_right hprof.1 hRpos.le
        have hsqrt : 0 < Real.sqrt R := Real.sqrt_pos.2 hRpos
        calc
          ‖GKEK.gradP (fun z => GKEK.hamiltonianCutoff χ₀ U R z.2) (0, x)‖ =
              |deriv χ₀ s / R| * ‖x.p‖ := by simpa [s] using hnormFormula
          _ ≤ (A / R) * ‖x.p‖ := mul_le_mul_of_nonneg_right hderivBound (norm_nonneg _)
          _ ≤ (A / R) * (2 * Real.sqrt R) :=
            mul_le_mul_of_nonneg_left hpnorm (div_nonneg hA hRpos.le)
          _ = Cgrad * R ^ (-(1 / 2 : ℝ)) := by
            dsimp [Cgrad]
            rw [Real.rpow_neg hRpos.le, Real.sqrt_eq_rpow]
            field_simp [ne_of_gt hRpos, ne_of_gt hsqrt]
            rw [← Real.sqrt_eq_rpow R, Real.sq_sqrt hRpos.le]
          _ ≤ C * R ^ (-(1 / 2 : ℝ)) := by
            change Cgrad * R ^ (-(1 / 2 : ℝ)) ≤
              max Cgrad Cop * R ^ (-(1 / 2 : ℝ))
            exact mul_le_mul_of_nonneg_right (le_max_left _ _)
              (Real.rpow_nonneg hRpos.le _)
      · have hs : 2 < s := by
          dsimp [s]
          apply (lt_div_iff₀ hRpos).2
          linarith
        have hz := kineticCutoffProfileDerivativesZeroAboveTwo hχzero hs
        rw [hgradFormula, hz.1]
        simpa using mul_nonneg hCnonneg (Real.rpow_nonneg hRpos.le _)
    · have hs : s < 1 := by
        dsimp [s]
        apply (div_lt_iff₀ hRpos).2
        linarith
      obtain ⟨hfirst, _⟩ := kineticCutoffProfileDerivativesZeroBelowOne
        hχmono hχone hs0 hs
      rw [hgradFormula, hfirst]
      simpa using mul_nonneg hCnonneg (Real.rpow_nonneg hRpos.le _)
  have hoperatorBound :
      |GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R x| ≤
        C * Set.indicator {x | R ≤ GKEK.ham U x ∧ GKEK.ham U x ≤ 2 * R}
          (fun _ => 1) x := by
    by_cases hlow : R ≤ GKEK.ham U x
    · by_cases hhigh : GKEK.ham U x ≤ 2 * R
      · have hsI : GKEK.ham U x / R ∈ Icc (1 : ℝ) 2 := by
          constructor
          · apply (le_div_iff₀ hRpos).2
            simpa using hlow
          · apply (div_le_iff₀ hRpos).2
            exact hhigh
        have hprof := hderiv (GKEK.ham U x / R) (div_nonneg hHnonneg hRpos.le)
        have hkin : ‖x.p‖ ^ 2 ≤ 4 * R := by
          rw [GKEK.ham] at hhigh
          have hU := hU0 x.q
          nlinarith [sq_nonneg ‖x.p‖]
        have hkinR : (‖x.p‖ ^ 2) / R ≤ 4 := by
          apply (div_le_iff₀ hRpos).2
          nlinarith
        have hkinR2 : (‖x.p‖ ^ 2) / R ^ 2 ≤ 4 := by
          apply (div_le_iff₀ (sq_pos_of_pos hRpos)).2
          nlinarith [sq_nonneg (R - 1)]
        have hdε : 0 ≤ (d : ℝ) * ε := by positivity
        have hratio : ((d : ℝ) * ε + ‖x.p‖ ^ 2) / R ≤ (d : ℝ) * ε + 4 := by
          calc
            ((d : ℝ) * ε + ‖x.p‖ ^ 2) / R =
                (d : ℝ) * ε / R + ‖x.p‖ ^ 2 / R := by ring
            _ ≤ (d : ℝ) * ε + 4 :=
              add_le_add (div_le_self hdε hRone) hkinR
        have hterm1 :
            |γ * deriv χ₀ (GKEK.ham U x / R) *
              ((d : ℝ) * ε - ‖x.p‖ ^ 2) / R| ≤
              γ * A * ((d : ℝ) * ε + 4) := by
          have habs : |(d : ℝ) * ε - ‖x.p‖ ^ 2| ≤
              (d : ℝ) * ε + ‖x.p‖ ^ 2 := by
            rw [abs_le]
            constructor <;> nlinarith [hdε, sq_nonneg ‖x.p‖]
          calc
            _ = γ * |deriv χ₀ (GKEK.ham U x / R)| *
                |(d : ℝ) * ε - ‖x.p‖ ^ 2| / R := by
              rw [abs_div, abs_mul, abs_mul, abs_of_pos hγ, abs_of_pos hRpos]
            _ ≤ γ * A * ((d : ℝ) * ε + ‖x.p‖ ^ 2) / R := by
              apply div_le_div_of_nonneg_right _ hRpos.le
              gcongr
              exact hprof.1
            _ ≤ γ * A * ((d : ℝ) * ε + 4) := by
              calc
                γ * A * ((d : ℝ) * ε + ‖x.p‖ ^ 2) / R =
                    γ * A * (((d : ℝ) * ε + ‖x.p‖ ^ 2) / R) := by ring
                _ ≤ γ * A * ((d : ℝ) * ε + 4) :=
                  mul_le_mul_of_nonneg_left hratio (by positivity)
        have hterm2 :
            |γ * ε * deriv (deriv χ₀) (GKEK.ham U x / R) *
              ‖x.p‖ ^ 2 / R ^ 2| ≤ 4 * γ * ε * B := by
          calc
            _ = γ * ε * |deriv (deriv χ₀) (GKEK.ham U x / R)| *
                (‖x.p‖ ^ 2 / R ^ 2) := by
              rw [abs_div, abs_mul, abs_mul, abs_of_pos (mul_pos hγ hε),
                abs_of_nonneg (sq_nonneg ‖x.p‖), abs_of_nonneg (sq_nonneg R)]
              ring
            _ ≤ γ * ε * B * 4 := by
              gcongr
              exact hprof.2
            _ = 4 * γ * ε * B := by ring
        have hraw :
            |GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R x| ≤ Cop := by
          change |γ * deriv χ₀ (GKEK.ham U x / R) *
              ((d : ℝ) * ε - ‖x.p‖ ^ 2) / R +
            γ * ε * deriv (deriv χ₀) (GKEK.ham U x / R) *
              ‖x.p‖ ^ 2 / R ^ 2| ≤ Cop
          calc
            _ ≤ |γ * deriv χ₀ (GKEK.ham U x / R) *
                  ((d : ℝ) * ε - ‖x.p‖ ^ 2) / R| +
                |γ * ε * deriv (deriv χ₀) (GKEK.ham U x / R) *
                  ‖x.p‖ ^ 2 / R ^ 2| := abs_add_le _ _
            _ ≤ Cop := by dsimp [Cop]; linarith [hterm1, hterm2]
        change |GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R x| ≤
          C * Set.indicator {x | R ≤ GKEK.ham U x ∧ GKEK.ham U x ≤ 2 * R}
            (fun _ => 1) x
        have hrawC : |GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R x| ≤ C :=
          hraw.trans (by dsimp [C]; exact le_max_right Cgrad Cop)
        simpa [Set.indicator, hlow, hhigh] using hrawC
      · have hs : 2 < GKEK.ham U x / R := by
          apply (lt_div_iff₀ hRpos).2
          linarith
        have hz := kineticCutoffProfileDerivativesZeroAboveTwo hχzero hs
        change |γ * deriv χ₀ (GKEK.ham U x / R) *
            ((d : ℝ) * ε - ‖x.p‖ ^ 2) / R +
          γ * ε * deriv (deriv χ₀) (GKEK.ham U x / R) *
            ‖x.p‖ ^ 2 / R ^ 2| ≤ _
        rw [hz.1, hz.2]
        simp [Set.indicator, hlow, hhigh]
    · have hs : GKEK.ham U x / R < 1 := by
        apply (div_lt_iff₀ hRpos).2
        linarith
      have hz := kineticCutoffProfileDerivativesZeroBelowOne hχmono hχone
        (div_nonneg hHnonneg hRpos.le) hs
      have hval : GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R x = 0 := by
        change γ * deriv χ₀ (GKEK.ham U x / R) *
            ((d : ℝ) * ε - ‖x.p‖ ^ 2) / R +
          γ * ε * deriv (deriv χ₀) (GKEK.ham U x / R) *
            ‖x.p‖ ^ 2 / R ^ 2 = 0
        rw [hz.1]
        rcases hz.2 with hs0 | hs2
        · have hH0 : GKEK.ham U x = 0 := by
            simpa [ne_of_gt hRpos] using hs0
          have hp0 : ‖x.p‖ ^ 2 = 0 := by
            rw [GKEK.ham] at hH0
            nlinarith [hU0 x.q, sq_nonneg ‖x.p‖]
          simp [hs0, hp0]
        · simp [hs2]
      simp [hval, Set.indicator, hlow]
  exact ⟨hgradBound, hoperatorBound⟩

/-- Energy cutoff derivative, shell operator, and Gibbs tail bounds (equation
(ca:eq:kinetic-cutoff-bounds)). -/
theorem kineticCutoffBounds {d : ℕ} (hd : 1 ≤ d) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (χ₀ : ℝ → ℝ)
    (hχsmooth : ContDiff ℝ ∞ χ₀) (hχmono : Antitone χ₀)
    (hχrange : ∀ s, 0 ≤ s → 0 ≤ χ₀ s ∧ χ₀ s ≤ 1)
    (hχone : ∀ s, s ∈ Icc (0 : ℝ) 1 → χ₀ s = 1)
    (hχzero : ∀ s, 2 ≤ s → χ₀ s = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : Pos d → ℝ, LocallyLipschitz U →
      (∀ q, 0 ≤ U q) → QuadraticallyConfined U → ∀ R : ℝ, 1 ≤ R →
        (∀ x, ‖GKEK.gradP (fun z => GKEK.hamiltonianCutoff χ₀ U R z.2)
          (0, x)‖ ≤ C * R ^ (-(1 / 2 : ℝ))) ∧
        (∀ x, |GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R x| ≤
          C * Set.indicator {x | R ≤ GKEK.ham U x ∧ GKEK.ham U x ≤ 2 * R}
            (fun _ => 1) x) ∧
        (∫ x, |GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R x|
          ∂GKEK.gibbs U ε ≤
          C * ((GKEK.gibbs U ε) {x | R ≤ GKEK.ham U x ∧
            GKEK.ham U x ≤ 2 * R}).toReal) ∧
        Tendsto (fun R : ℝ => ∫ x,
          |GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R x|
          ∂GKEK.gibbs U ε) atTop (𝓝 0) := by
  have _hχrangeAtZero := hχrange 0 (le_rfl)
  obtain ⟨C, hC, hpoint⟩ := kineticCutoffUniformPointwiseBounds hd γ ε hγ hε
    χ₀ hχsmooth hχmono hχone hχzero
  refine ⟨C, hC, ?_⟩
  intro U hLip hU0 hConf R hRone
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hRone
  have hmass := (kineticDivergenceFiniteWeight hd U ε hε hLip hU0 hConf).1
  let μ : Measure (Phase d) := GKEK.gibbs U ε
  have hμfinite : μ Set.univ < ⊤ := by
    simpa [μ, GKEK.gibbsTotalMass] using hmass
  have hμSetFinite (S : Set (Phase d)) : μ S < ⊤ := by
    exact (measure_mono (Set.subset_univ S)).trans_lt hμfinite
  have hhamcont := kineticCutoffHamiltonianContinuous U hLip
  have hvaluecont : ∀ r : ℝ,
      Continuous (GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε r) :=
    fun r => kineticCutoffValueContinuous U hLip γ ε r χ₀ hχsmooth
  let shell : ℝ → Set (Phase d) := fun r =>
    {x | r ≤ GKEK.ham U x ∧ GKEK.ham U x ≤ 2 * r}
  have hshellMeas : ∀ r, MeasurableSet (shell r) := by
    intro r
    exact (measurableSet_le measurable_const hhamcont.measurable).inter
      (measurableSet_le hhamcont.measurable measurable_const)
  have hFmeas : ∀ r, AEStronglyMeasurable
      (GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε r) μ := by
    intro r
    exact (hvaluecont r).aestronglyMeasurable
  have htail : Tendsto (fun r : ℝ => μ {x | r ≤ GKEK.ham U x}) atTop (𝓝 0) := by
    let tail : ℝ → Set (Phase d) := fun r => {x | r ≤ GKEK.ham U x}
    change Tendsto (μ ∘ tail) atTop (𝓝 0)
    have htailMeas : ∀ r, NullMeasurableSet (tail r) μ := by
      intro r
      exact (measurableSet_le measurable_const hhamcont.measurable).nullMeasurableSet
    have htailAnti : Antitone tail := by
      intro r s hrs x hx
      exact hrs.trans hx
    have htailLimit : ⋂ r : ℝ, tail r = ∅ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_empty_iff_false]
      constructor
      · intro hx
        have h := hx (GKEK.ham U x + 1)
        change GKEK.ham U x + 1 ≤ GKEK.ham U x at h
        linarith
      · intro hx
        exact False.elim hx
    have htailMeasure := tendsto_measure_iInter_atTop htailMeas htailAnti
      ⟨0, (hμSetFinite (tail 0)).ne⟩
    simpa [htailLimit] using htailMeasure
  have htailReal : Tendsto (fun r : ℝ => (μ {x | r ≤ GKEK.ham U x}).toReal)
      atTop (𝓝 0) := by
    change Tendsto (ENNReal.toReal ∘ (fun r : ℝ => μ {x | r ≤ GKEK.ham U x}))
      atTop (𝓝 (ENNReal.toReal 0))
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htail
  have htailScaled : Tendsto
      (fun r : ℝ => C * (μ {x | r ≤ GKEK.ham U x}).toReal) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul htailReal)
  have hIntegralBound (r : ℝ) (hr : 1 ≤ r) :
      ∫ x, |GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε r x| ∂μ ≤
        C * (μ (shell r)).toReal := by
    let S : Set (Phase d) := shell r
    have hpointS : ∀ x, |GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε r x| ≤
        S.indicator (fun _ => C) x := by
      intro x
      have hx := (hpoint U hLip hU0 r hr x).2
      simpa [S, shell, Set.indicator] using hx
    have hind : Integrable (S.indicator (fun _ : Phase d => C)) μ := by
      rw [integrable_indicator_iff (hshellMeas r)]
      exact integrableOn_const (hμSetFinite S).ne
    have hFint : Integrable
        (GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε r) μ := by
      apply hind.mono' (hFmeas r)
      filter_upwards with x
      simpa only [Real.norm_eq_abs] using (hpointS x)
    have hFabs : Integrable
        (fun x => |GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε r x|) μ :=
      hFint.abs
    calc
      ∫ x, |GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε r x| ∂μ ≤
          ∫ x, S.indicator (fun _ => C) x ∂μ :=
        integral_mono_ae hFabs hind (ae_of_all μ hpointS)
      _ = ∫ x in S, C ∂μ := integral_indicator (hshellMeas r)
      _ = C * (μ S).toReal := by
        rw [setIntegral_const]
        simp [measureReal_def, smul_eq_mul, mul_comm]
      _ = C * (μ (shell r)).toReal := by rfl
  have htailShell : ∀ r : ℝ,
      (μ (shell r)).toReal ≤ (μ {x | r ≤ GKEK.ham U x}).toReal := by
    intro r
    apply ENNReal.toReal_mono (hμSetFinite {x | r ≤ GKEK.ham U x}).ne
    exact measure_mono fun x hx => hx.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    exact (hpoint U hLip hU0 R hRone x).1
  · intro x
    simpa [shell] using (hpoint U hLip hU0 R hRone x).2
  · simpa [shell] using hIntegralBound R hRone
  · have hnonneg : ∀ r : ℝ,
        0 ≤ ∫ x, |GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε r x| ∂μ :=
      fun r => integral_nonneg fun _ => abs_nonneg _
    have hupper : ∀ᶠ r : ℝ in atTop,
        (∫ x, |GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε r x| ∂μ) ≤
          C * (μ {x | r ≤ GKEK.ham U x}).toReal := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      calc
        _ ≤ C * (μ (shell r)).toReal := hIntegralBound r hr
        _ ≤ C * (μ {x | r ≤ GKEK.ham U x}).toReal :=
          mul_le_mul_of_nonneg_left (htailShell r) hC
    have hlower : ∀ᶠ r : ℝ in atTop,
        0 ≤ ∫ x, |GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε r x| ∂μ :=
      Eventually.of_forall hnonneg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      htailScaled hlower hupper

end GKEK.Internal.Cauchy

end

