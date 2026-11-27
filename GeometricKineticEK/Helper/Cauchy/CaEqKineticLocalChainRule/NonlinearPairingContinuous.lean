/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Phase

/-! # Continuity of localized nonlinear pairings -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal NNReal

namespace GKEK.Internal.Cauchy

private theorem nonlinearPairingWeightedIntegral {d : ℕ} (ν : Measure (Phase d))
    (χ : Phase d → ℝ) (hχ : Continuous χ) (hχ0 : ∀ x, 0 ≤ χ x)
    (f : Phase d → ℝ) :
    (∫ x, f x ∂ν.withDensity (fun x => ENNReal.ofReal (χ x))) =
      ∫ x, χ x * f x ∂ν := by
  calc
    ∫ x, f x ∂ν.withDensity (fun x => ENNReal.ofReal (χ x)) =
        ∫ x, (ENNReal.ofReal (χ x)).toReal * f x ∂ν := by
      simpa only [Function.comp_apply, smul_eq_mul] using
        (integral_withDensity_eq_integral_toReal_smul
          (f := fun x => ENNReal.ofReal (χ x))
          (μ := ν) (ENNReal.measurable_ofReal.comp hχ.measurable)
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f)
    _ = ∫ x, χ x * f x ∂ν := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [ENNReal.toReal_ofReal (hχ0 x)]

private theorem nonlinearPairingBetaBounds (β : ℝ → ℝ) (hβ : ContDiff ℝ 1 β)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ L C : ℝ≥0, (∀ x ∈ Icc (-B) B, ‖deriv β x‖₊ ≤ L) ∧
      (∀ x ∈ Icc (-B) B, ‖β x‖ ≤ C) := by
  let K : Set ℝ := Icc (-B) B
  have hK : IsCompact K := isCompact_Icc
  have hKne : K.Nonempty := ⟨0, by simp [K, hB]⟩
  have hdcont : ContinuousOn (fun x => ‖deriv β x‖₊) K := by
    exact (continuous_nnNorm.comp hβ.continuous_deriv_one).continuousOn
  obtain ⟨x, hxK, hxmax⟩ := hK.exists_isMaxOn hKne hdcont
  have hbcont : ContinuousOn (fun x => ‖β x‖) K :=
    (continuous_norm.comp hβ.continuous).continuousOn
  obtain ⟨y, hyK, hymax⟩ := hK.exists_isMaxOn hKne hbcont
  refine ⟨‖deriv β x‖₊, ⟨‖β y‖, norm_nonneg _⟩, ?_, ?_⟩
  · intro z hz
    exact hxmax hz
  · intro z hz
    exact hymax hz

private theorem nonlinearPairingDerivativeLipschitz {β : ℝ → ℝ} {B : ℝ}
    (hβ : ContDiff ℝ 1 β) (L : ℝ≥0)
    (hL : ∀ x ∈ Icc (-B) B, ‖deriv β x‖₊ ≤ L)
    {a b : ℝ} (ha : a ∈ Icc (-B) B) (hb : b ∈ Icc (-B) B) :
    ‖β a - β b‖ ≤ (L : ℝ) * ‖a - b‖ := by
  have hdiff : ∀ x ∈ Icc (-B) B, DifferentiableAt ℝ β x := by
    intro x hx
    exact (hβ.differentiable (by norm_num)) x
  have hLip : LipschitzOnWith L β (Icc (-B) B) :=
    (convex_Icc (-B) B).lipschitzOnWith_of_nnNorm_deriv_le hdiff hL
  have := hLip.dist_le_mul a ha b hb
  simpa [Real.dist_eq, dist_eq_norm, norm_sub_rev] using this

set_option linter.style.haveILetI false in
/-- A step in the proof of equation (ca:eq:kinetic-local-chain-rule); the localized nonlinear
pairing is continuous from weak `L²` continuity and continuity of its weighted quadratic norm. -/
theorem kineticLocalChainRuleNonlinearPairingContinuous {d : ℕ} (ν : Measure (Phase d))
    [IsFiniteMeasure ν] (T : ℝ) (u : ℝ → Phase d → ℝ)
    (hu : ∀ t ∈ Icc 0 T, MemLp (u t) 2 ν)
    (hweak : ∀ v : Lp ℝ 2 ν,
      ContinuousOn (fun t : ℝ => ∫ x, v x * u t x ∂ν) (Icc 0 T))
    (χ : Phase d → ℝ) (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hχ0 : ∀ x, 0 ≤ χ x) (M : ℝ)
    (hbound : ∀ t ∈ Icc 0 T,
      ∀ᵐ x ∂ν.restrict (tsupport χ), ‖u t x‖ ≤ M)
    (hSq : ContinuousOn (fun t => ∫ x, χ x * ((u t x) ^ 2 / 2) ∂ν) (Icc 0 T))
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 1 β) :
    (∀ t ∈ Icc 0 T, Integrable (fun x => χ x * β (u t x)) ν) ∧
      ContinuousOn (fun t => ∫ x, χ x * β (u t x) ∂ν) (Icc 0 T) := by
  classical
  obtain ⟨Cχ, hCχ⟩ := hχ.bounded_above_of_compact_support hχc
  let Cχ' : ℝ := max Cχ 0
  have hCχ' : 0 ≤ Cχ' := le_max_right _ _
  have hχbound : ∀ x, χ x ≤ Cχ' := by
    intro x
    calc
      χ x ≤ |χ x| := le_abs_self _
      _ = ‖χ x‖ := by rw [Real.norm_eq_abs]
      _ ≤ Cχ := hCχ x
      _ ≤ Cχ' := le_max_left _ _
  let ρ : Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (χ x)
  let μ : Measure (Phase d) := ν.withDensity ρ
  have hρmeas : Measurable ρ := ENNReal.measurable_ofReal.comp hχ.measurable
  have hρbound : ∀ x, ρ x ≤ ENNReal.ofReal Cχ' := by
    intro x
    exact ENNReal.ofReal_le_ofReal (hχbound x)
  have hμle : μ ≤ ENNReal.ofReal Cχ' • ν := by
    dsimp [μ]
    calc
      ν.withDensity ρ ≤ ν.withDensity (fun _ => ENNReal.ofReal Cχ') :=
        withDensity_mono (Filter.Eventually.of_forall hρbound)
      _ = ENNReal.ofReal Cχ' • ν := by rw [withDensity_const]
  letI instCauchyKineticLocalChainRuleNonlinearPairingScaledFinite :
      IsFiniteMeasure (ENNReal.ofReal Cχ' • ν) :=
    Measure.smul_finite ν ENNReal.ofReal_ne_top
  letI instCauchyKineticLocalChainRuleNonlinearPairingFiniteWeightedMeasure :
      IsFiniteMeasure μ := isFiniteMeasure_of_le _ hμle
  have hχLp : MemLp χ ⊤ ν := hχ.memLp_top_of_hasCompactSupport hχc ν
  have hχtest (t : ℝ) (ht : t ∈ Icc 0 T) :
      MemLp (fun x => χ x * u t x) 2 ν := by
    have h : MemLp (fun x => χ x • u t x) 2 ν :=
      MemLp.smul (p := ⊤) (q := 2) (r := 2) hχLp (hu t ht)
    simpa only [smul_eq_mul] using h
  have hboundNu (t : ℝ) (ht : t ∈ Icc 0 T) :
      ∀ᵐ x ∂ν, x ∈ tsupport χ → ‖u t x‖ ≤ M := by
    exact (ae_restrict_iff' hχc.isClosed.measurableSet).1 (hbound t ht)
  have hboundMu (t : ℝ) (ht : t ∈ Icc 0 T) :
      ∀ᵐ x ∂μ, ‖u t x‖ ≤ max M 0 := by
    rw [ae_withDensity_iff hρmeas]
    filter_upwards [hboundNu t ht] with x hx hρx
    have hxχ : χ x ≠ 0 := by
      intro hzero
      simp [ρ, hzero] at hρx
    have hxK : x ∈ tsupport χ := subset_tsupport χ (by simpa using hxχ)
    exact (hx hxK).trans (le_max_left _ _)
  have hboundMuIcc (t : ℝ) (ht : t ∈ Icc 0 T) :
      ∀ᵐ x ∂μ, u t x ∈ Icc (-(max M 0)) (max M 0) := by
    rw [ae_withDensity_iff hρmeas]
    filter_upwards [hboundNu t ht] with x hx hρx
    have hxχ : χ x ≠ 0 := by
      intro hzero
      simp [ρ, hzero] at hρx
    have hxK : x ∈ tsupport χ := subset_tsupport χ (by simpa using hxχ)
    have hnorm : ‖u t x‖ ≤ max M 0 := (hx hxK).trans (le_max_left _ _)
    have habs : |u t x| ≤ max M 0 := by simpa [Real.norm_eq_abs] using hnorm
    exact abs_le.mp habs
  have hβbounds := nonlinearPairingBetaBounds β hβ (max M 0) (le_max_right _ _)
  rcases hβbounds with ⟨L, Cβ, hL, hβb⟩
  have huμ (t : ℝ) (ht : t ∈ Icc 0 T) : MemLp (u t) 2 μ :=
    MemLp.of_bound
      ((hu t ht).aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous ν ρ))
      (max M 0) (hboundMu t ht)
  have hβμ (t : ℝ) (ht : t ∈ Icc 0 T) : Integrable (fun x => β (u t x)) μ := by
    have hsm : AEStronglyMeasurable (fun x => β (u t x)) μ :=
      hβ.continuous.comp_aestronglyMeasurable
        ((hu t ht).aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous ν ρ))
    have hboundedβ : ∀ᵐ x ∂μ, ‖β (u t x)‖ ≤ Cβ := by
      filter_upwards [hboundMuIcc t ht] with x hx
      exact hβb (u t x) hx
    exact memLp_one_iff_integrable.mp (MemLp.of_bound hsm Cβ hboundedβ)
  have hIntegrable (t : ℝ) (ht : t ∈ Icc 0 T) :
      Integrable (fun x => χ x * β (u t x)) ν := by
    have hweighted := (integrable_withDensity_iff_integrable_smul' hρmeas
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).1 (hβμ t ht)
    refine hweighted.congr ?_
    filter_upwards [] with x
    simp [ρ, ENNReal.toReal_ofReal (hχ0 x), smul_eq_mul]
  have hIntegrableOut : ∀ t ∈ Icc 0 T,
      Integrable (fun x => χ x * β (u t x)) ν := fun t ht => hIntegrable t ht
  refine ⟨hIntegrableOut, ?_⟩
  intro t ht
  let N : ℝ → ℝ := fun s => ∫ x, χ x * β (u s x) ∂ν
  let q : ℝ → ℝ := fun s => ∫ x, χ x * ((u s x) ^ 2 / 2) ∂ν
  let c : ℝ → ℝ := fun s => ∫ x, χ x * (u t x * u s x) ∂ν
  let D : ℝ → ℝ := fun s => ∫ x, (u s x - u t x) ^ 2 ∂μ
  have htest := hχtest t ht
  let v : Lp ℝ 2 ν := htest.toLp (fun x => χ x * u t x)
  have hcCont : ContinuousOn c (Icc 0 T) := by
    have hv := hweak v
    refine hv.congr ?_
    intro s hs
    have hEq : (fun x => v x * u s x) =ᵐ[ν] (fun x => χ x * u t x * u s x) := by
      filter_upwards [htest.coeFn_toLp] with x hx
      rw [hx]
    exact integral_congr_ae (by
      filter_upwards [hEq] with x hx
      simpa [mul_assoc] using hx.symm)
  have hqDens (s : ℝ) :
      ∫ x, (u s x) ^ 2 ∂μ = 2 * q s := by
    rw [nonlinearPairingWeightedIntegral ν χ hχ hχ0]
    calc
      (∫ x, χ x * (u s x) ^ 2 ∂ν) =
          ∫ x, 2 * (χ x * ((u s x) ^ 2 / 2)) ∂ν := by
            congr 1
            funext x
            ring
      _ = 2 * q s := by rw [integral_const_mul]
  have hcDens (s : ℝ) :
      ∫ x, u t x * u s x ∂μ = c s := by
    rw [nonlinearPairingWeightedIntegral ν χ hχ hχ0]
  have hDexp (s : ℝ) (hs : s ∈ Icc 0 T) : D s = 2 * q s + 2 * q t - 2 * c s := by
    have huS := huμ s hs
    have hdiff : MemLp (fun x => u s x - u t x) 2 μ := huS.sub (huμ t ht)
    have hsquare : Integrable (fun x => (u s x) ^ 2) μ := huS.integrable_sq
    have htsquare : Integrable (fun x => (u t x) ^ 2) μ := (huμ t ht).integrable_sq
    have hcross : Integrable (fun x => u t x * u s x) μ :=
      (huμ t ht).integrable_mul huS
    have hsum : Integrable (fun x => (u s x) ^ 2 + (u t x) ^ 2) μ :=
      hsquare.add htsquare
    have hcross2 : Integrable (fun x => 2 * (u t x * u s x)) μ := hcross.const_mul 2
    calc
      D s = ∫ x, ((u s x) ^ 2 + (u t x) ^ 2 - 2 * (u t x * u s x)) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with x
        ring
      _ = (∫ x, (u s x) ^ 2 ∂μ) + (∫ x, (u t x) ^ 2 ∂μ) -
          2 * (∫ x, u t x * u s x ∂μ) := by
        calc
          _ = (∫ x, (u s x) ^ 2 + (u t x) ^ 2 ∂μ) -
              ∫ x, 2 * (u t x * u s x) ∂μ := integral_sub hsum hcross2
          _ = _ := by rw [integral_add hsquare htsquare, integral_const_mul]
      _ = 2 * q s + 2 * q t - 2 * c s := by rw [hqDens s, hqDens t, hcDens s]
  have hDcont : ContinuousOn D (Icc 0 T) := by
    have hqcont : ContinuousOn q (Icc 0 T) := by
      change ContinuousOn (fun s => ∫ x, χ x * ((u s x) ^ 2 / 2) ∂ν) _
      exact hSq
    have hright : ContinuousOn (fun s => 2 * q s + 2 * q t - 2 * c s) (Icc 0 T) :=
      (continuousOn_const.mul hqcont).add continuousOn_const |>.sub (continuousOn_const.mul hcCont)
    refine hright.congr ?_
    intro s hs
    exact hDexp s hs
  have hDzero : D t = 0 := by simp [D]
  have hDtend : Tendsto D (𝓝[Icc 0 T] t) (𝓝 0) := by
    simpa [hDzero] using (hDcont t ht).tendsto
  have hQslice (s : ℝ) (hs : s ∈ Icc 0 T) :
      MemLp (fun x => u s x - u t x) 2 μ := huμ s hs |>.sub (huμ t ht)
  have hconstant : MemLp (fun _ : Phase d => (1 : ℝ)) (ENNReal.ofReal 2) μ :=
    memLp_const 1
  have hL1 (s : ℝ) : 0 ≤ ∫ x, |u s x - u t x| ∂μ :=
    integral_nonneg fun _ => abs_nonneg _
  have hCS (s : ℝ) (hs : s ∈ Icc 0 T) :
      (∫ x, |u s x - u t x| ∂μ) ≤
        (μ.real Set.univ) ^ (1 / 2 : ℝ) * (D s) ^ (1 / 2 : ℝ) := by
    have hnorm : MemLp (fun x => |u s x - u t x|) (ENNReal.ofReal 2) μ := by
      simpa [Real.norm_eq_abs] using (hQslice s hs).norm
    have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg
      (μ := μ) (p := 2) (q := 2) (f := fun _ : Phase d => (1 : ℝ))
      (g := fun x => |u s x - u t x|)
      (Real.HolderConjugate.two_two : (2 : ℝ).HolderConjugate 2)
      (Filter.Eventually.of_forall fun _ => zero_le_one)
      (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      hconstant hnorm
    have hnormsq : ∫ x, |u s x - u t x| ^ (2 : ℝ) ∂μ = D s := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp
    calc
      ∫ x, |u s x - u t x| ∂μ = ∫ x, (1 : ℝ) * |u s x - u t x| ∂μ := by
        congr 1
        funext x
        ring
      _ ≤ (∫ x, (1 : ℝ) ^ (2 : ℝ) ∂μ) ^ (1 / 2) *
          (∫ x, |u s x - u t x| ^ (2 : ℝ) ∂μ) ^ (1 / 2) := hCS
      _ = (μ.real Set.univ) ^ (1 / 2 : ℝ) * (D s) ^ (1 / 2 : ℝ) := by
        rw [hnormsq]
        simp [integral_const]
  have hL1tend : Tendsto (fun s => ∫ x, |u s x - u t x| ∂μ)
      (𝓝[Icc 0 T] t) (𝓝 0) := by
    have hpow : Tendsto (fun s => D s ^ (1 / 2 : ℝ))
        (𝓝[Icc 0 T] t) (𝓝 0) := by
      have hcomp := (Real.continuousAt_rpow_const 0 (1 / 2 : ℝ)
        (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))).tendsto.comp hDtend
      have hfun : (fun s : ℝ => D s ^ (1 / 2 : ℝ)) =
          (fun x : ℝ => x ^ (1 / 2 : ℝ)) ∘ D := by
        funext s
        rfl
      rw [hfun]
      simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using hcomp
    have hupper : Tendsto (fun s => (μ.real Set.univ) ^ (1 / 2 : ℝ) * D s ^ (1 / 2 : ℝ))
        (𝓝[Icc 0 T] t) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hpow
    have hupperEvent : ∀ᶠ s in 𝓝[Icc 0 T] t,
        (∫ x, |u s x - u t x| ∂μ) ≤
          (μ.real Set.univ) ^ (1 / 2 : ℝ) * D s ^ (1 / 2 : ℝ) := by
      filter_upwards [(self_mem_nhdsWithin : Icc 0 T ∈ 𝓝[Icc 0 T] t)] with s hs
      exact hCS s hs
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall fun s => hL1 s) hupperEvent
  have hNmu (s : ℝ) (hs : s ∈ Icc 0 T) : N s = ∫ x, β (u s x) ∂μ := by
    dsimp [N]
    exact (nonlinearPairingWeightedIntegral ν χ hχ hχ0 (fun x => β (u s x))).symm
  have hN : ∀ s ∈ Icc 0 T, N s = ∫ x, β (u s x) ∂μ := fun s hs => hNmu s hs
  have hNdiff (s : ℝ) (hs : s ∈ Icc 0 T) :
      ‖N s - N t‖ ≤ (L : ℝ) * (∫ x, |u s x - u t x| ∂μ) := by
    have hβdiff : Integrable (fun x => β (u s x) - β (u t x)) μ :=
      (hβμ s hs).sub (hβμ t ht)
    have huDiff := hQslice s hs
    have hpoint : ∀ᵐ x ∂μ,
        ‖β (u s x) - β (u t x)‖ ≤ (L : ℝ) * ‖u s x - u t x‖ := by
      filter_upwards [hboundMuIcc s hs, hboundMuIcc t ht] with x hsx htx
      apply nonlinearPairingDerivativeLipschitz hβ L hL
      · exact hsx
      · exact htx
    have hdiffL1 : Integrable (fun x => |u s x - u t x|) μ := by
      have hmem1 : MemLp (fun x => u s x - u t x) 1 μ :=
        hQslice s hs |>.mono_exponent (by norm_num)
      simpa only [Real.norm_eq_abs] using
        (memLp_one_iff_integrable.mp hmem1).norm
    calc
      ‖N s - N t‖ = ‖∫ x, (β (u s x) - β (u t x)) ∂μ‖ := by
        rw [hNmu s hs, hNmu t ht, integral_sub (hβμ s hs) (hβμ t ht)]
      _ ≤
          ∫ x, ‖β (u s x) - β (u t x)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, (L : ℝ) * ‖u s x - u t x‖ ∂μ :=
        integral_mono_ae hβdiff.norm (hdiffL1.const_mul (L : ℝ)) hpoint
      _ = (L : ℝ) * ∫ x, |u s x - u t x| ∂μ := by
        calc
          ∫ x, (L : ℝ) * ‖u s x - u t x‖ ∂μ =
              ∫ x, (L : ℝ) * |u s x - u t x| ∂μ := by
            apply integral_congr_ae
            filter_upwards [] with x
            simp [Real.norm_eq_abs]
          _ = (L : ℝ) * ∫ x, |u s x - u t x| ∂μ := by rw [integral_const_mul]
  change Tendsto N (𝓝[Icc 0 T] t) (𝓝 (N t))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hmajor : Tendsto (fun s => (L : ℝ) * ∫ x, |u s x - u t x| ∂μ)
      (𝓝[Icc 0 T] t) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hL1tend
  have hmajorEvent : ∀ᶠ s in 𝓝[Icc 0 T] t, ‖N s - N t‖ ≤
      (L : ℝ) * ∫ x, |u s x - u t x| ∂μ := by
    filter_upwards [(self_mem_nhdsWithin : Icc 0 T ∈ 𝓝[Icc 0 T] t)] with s hs
    exact hNdiff s hs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmajor
    (Filter.Eventually.of_forall fun s => norm_nonneg _ ) hmajorEvent

end GKEK.Internal.Cauchy
