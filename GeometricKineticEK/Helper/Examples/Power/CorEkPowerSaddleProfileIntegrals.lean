/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CgLemFixedComparisonPolynomialLowerBound
public import GeometricKineticEK.Helper.Diffusive.CgEqTiltedTail
public import GeometricKineticEK.Helper.Examples.Power.ShSubsecFlatPowerChartTransport
public import GeometricKineticEK.Helper.Examples.Power.CorEkPowerSaddleTransverseGibbsDomain
public import GeometricKineticEK.Helper.Examples.Std.StdGammaPowerIntegral
public import GeometricKineticEK.Helper.Examples.Std.StdEuclideanFinZeroVolume
public import GeometricKineticEK.Frozen.Defs.psProfiles
public import GeometricKineticEK.Frozen.Defs.psZtr

/-! # Fixed-cutoff profile integrals for the power saddle -/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Asymptotics

namespace GKEK.Internal.Examples.Power

private theorem powerLongitudinalCutoffEquiv {c m r : ℝ} (hc : 0 < c)
    (hm : 0 < m) (hr : 0 < r) :
    (fun ε : ℝ => ∫ s in {s : ℝ | c * |s| ^ m < 4 * r},
      Real.exp (-(c * |s| ^ m) / ε)) ~[𝓝[>] (0 : ℝ)]
      (fun ε => 2 * Real.Gamma (1 + 1 / m) * ε ^ (1 / m) / c ^ (1 / m)) := by
  let f : ℝ → ℝ := fun s => c * |s| ^ m
  let S : Set ℝ := {s | f s < 4 * r}
  let I : ℝ → ℝ := fun ε => ∫ s in S, Real.exp (-f s / ε)
  let F : ℝ → ℝ := fun ε => 2 * Real.Gamma (1 + 1 / m) * ε ^ (1 / m) / c ^ (1 / m)
  have hfcont : Continuous f := by
    exact continuous_const.mul ((Real.continuous_rpow_const hm.le).comp continuous_abs)
  have hS : IsOpen S := by
    change IsOpen (f ⁻¹' Set.Iio (4 * r))
    exact isOpen_Iio.preimage hfcont
  have hSm : MeasurableSet S := hS.measurableSet
  have hfull (ε : ℝ) (hε : 0 < ε) :
      (∫ s : ℝ, Real.exp (-f s / ε)) = F ε := by
    have hγ := GKEK.Internal.Examples.Std.gammaPowerIntegral
      (c := c / ε) (β := m) (div_pos hc hε) hm
    have harg (s : ℝ) : -f s / ε = -(c / ε) * Real.rpow |s| m := by
      dsimp [f]
      ring
    have hval : (fun s : ℝ => Real.exp (-f s / ε)) =
        fun s => Real.exp (-(c / ε) * Real.rpow |s| m) := by
      funext s
      rw [harg]
    have hpow : (c / ε) ^ (-1 / m) = ε ^ (1 / m) / c ^ (1 / m) := by
      calc
        (c / ε) ^ (-1 / m) = c ^ (-1 / m) / ε ^ (-1 / m) :=
          Real.div_rpow hc.le hε.le (-1 / m)
        _ = ε ^ (1 / m) / c ^ (1 / m) := by
          have hexp : (-1 / m : ℝ) = -(1 / m) := by ring
          rw [hexp, Real.rpow_neg hc.le, Real.rpow_neg hε.le]
          field_simp
    calc
      (∫ s : ℝ, Real.exp (-f s / ε)) =
          ∫ s : ℝ, Real.exp (-(c / ε) * Real.rpow |s| m) := by rw [hval]
      _ = 2 * Real.rpow (c / ε) (-1 / m) * Real.Gamma (1 + 1 / m) := hγ.2.2.1
      _ = F ε := by
        change 2 * (c / ε) ^ (-1 / m) * Real.Gamma (1 + 1 / m) = F ε
        rw [hpow]
        dsimp [F]
        ring
  have htail (ε : ℝ) (hε : 0 < ε) :
      0 ≤ ∫ s in Sᶜ, Real.exp (-f s / ε) ∧
        (∫ s in Sᶜ, Real.exp (-f s / ε)) ≤
          Real.exp (-2 * r / ε) * Real.rpow 2 (1 / m) * F ε := by
    have hγ := GKEK.Internal.Examples.Std.gammaPowerIntegral
      (c := c / (2 * ε)) (β := m) (by positivity) hm
    have hhalf : Integrable (fun s : ℝ => Real.exp (-f s / (2 * ε))) volume := by
      have harg (s : ℝ) : -f s / (2 * ε) = -(c / (2 * ε)) * Real.rpow |s| m := by
        dsimp [f]
        ring
      have hval : (fun s : ℝ => Real.exp (-f s / (2 * ε))) =
          fun s => Real.exp (-(c / (2 * ε)) * Real.rpow |s| m) := by
        funext s
        rw [harg]
      exact hγ.2.1.congr
        (Filter.Eventually.of_forall fun s => (congrFun hval s).symm)
    have hfullHalf :
        (∫ s : ℝ, Real.exp (-f s / (2 * ε))) =
          Real.rpow 2 (1 / m) * F ε := by
      rw [hfull (2 * ε) (by positivity)]
      dsimp [F]
      rw [Real.mul_rpow (by norm_num) hε.le]
      ring
    have hIε : Integrable (fun s : ℝ => Real.exp (-f s / ε)) volume := by
      have h := GKEK.Internal.Examples.Std.gammaPowerIntegral
        (c := c / ε) (β := m) (div_pos hc hε) hm
      have harg (s : ℝ) : -f s / ε = -(c / ε) * Real.rpow |s| m := by
        dsimp [f]
        ring
      have hval : (fun s : ℝ => Real.exp (-f s / ε)) =
          fun s => Real.exp (-(c / ε) * Real.rpow |s| m) := by
        funext s
        rw [harg]
      exact h.2.1.congr
        (Filter.Eventually.of_forall fun s => (congrFun hval s).symm)
    have hpoint (s : ℝ) (hs : s ∈ Sᶜ) :
        Real.exp (-f s / ε) ≤
          Real.exp (-2 * r / ε) * Real.exp (-f s / (2 * ε)) := by
      have hlarge : 4 * r ≤ f s := le_of_not_gt (by simpa [S] using hs)
      have hsplit : -f s / ε = -f s / (2 * ε) + -f s / (2 * ε) := by
        field_simp
        ring
      have harg : -f s / (2 * ε) ≤ -2 * r / ε := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        have hden : 0 < (2 * ε)⁻¹ := inv_pos.mpr (by positivity)
        have : -f s ≤ -(4 * r) := by linarith
        calc
          -f s * (2 * ε)⁻¹ ≤ -(4 * r) * (2 * ε)⁻¹ := mul_le_mul_of_nonneg_right this hden.le
          _ = -2 * r / ε := by field_simp; ring
      rw [hsplit]
      calc
        Real.exp (-f s / (2 * ε) + -f s / (2 * ε)) =
            Real.exp (-f s / (2 * ε)) * Real.exp (-f s / (2 * ε)) := Real.exp_add _ _
        _ ≤ Real.exp (-2 * r / ε) * Real.exp (-f s / (2 * ε)) := by
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr harg) (Real.exp_nonneg _)
    have htaille :
        (∫ s in Sᶜ, Real.exp (-f s / ε)) ≤
          ∫ s in Sᶜ, Real.exp (-2 * r / ε) * Real.exp (-f s / (2 * ε)) :=
      setIntegral_mono_on hIε.restrict (hhalf.const_mul _).restrict hSm.compl hpoint
    have htailall :
        (∫ s in Sᶜ, Real.exp (-2 * r / ε) * Real.exp (-f s / (2 * ε))) ≤
          ∫ s : ℝ, Real.exp (-2 * r / ε) * Real.exp (-f s / (2 * ε)) := by
      apply setIntegral_le_integral (hhalf.const_mul _)
      exact Filter.Eventually.of_forall fun s => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
    constructor
    · apply setIntegral_nonneg hSm.compl
      intro s hs
      exact Real.exp_nonneg _
    · calc
        (∫ s in Sᶜ, Real.exp (-f s / ε)) ≤
            ∫ s in Sᶜ, Real.exp (-2 * r / ε) * Real.exp (-f s / (2 * ε)) := htaille
        _ ≤ ∫ s : ℝ, Real.exp (-2 * r / ε) * Real.exp (-f s / (2 * ε)) := htailall
        _ = Real.exp (-2 * r / ε) * ∫ s : ℝ, Real.exp (-f s / (2 * ε)) := integral_const_mul _ _
        _ = Real.exp (-2 * r / ε) * (Real.rpow 2 (1 / m) * F ε) := by rw [hfullHalf]
        _ = Real.exp (-2 * r / ε) * Real.rpow 2 (1 / m) * F ε := by ring
  have hFpos (ε : ℝ) (hε : 0 < ε) : 0 < F ε := by
    dsimp [F]
    positivity
  have hdecay : Tendsto (fun ε : ℝ => Real.exp (-2 * r / ε))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hinv : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
    have harg : Tendsto (fun ε : ℝ => (2 * r) / ε) (𝓝[>] (0 : ℝ)) atTop := by
      simpa only [div_eq_mul_inv] using hinv.const_mul_atTop' (by positivity : 0 < 2 * r)
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp harg
    have heq : (fun ε : ℝ => Real.exp (-((2 * r) / ε))) =ᶠ[𝓝[>] (0 : ℝ)]
        fun ε => Real.exp (-2 * r / ε) := by
      filter_upwards [] with ε
      congr 1
      ring
    exact (Filter.tendsto_congr' heq).mp h
  have hratioTail : Tendsto (fun ε : ℝ =>
      (∫ s in Sᶜ, Real.exp (-f s / ε)) / F ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hmajorant : Tendsto (fun ε : ℝ =>
        Real.rpow 2 (1 / m) * Real.exp (-2 * r / ε))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using hdecay.const_mul (Real.rpow 2 (1 / m))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmajorant
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact div_nonneg (htail ε hε).1 (le_of_lt (hFpos ε hε))
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      simpa only [mul_comm] using (div_le_iff₀ (hFpos ε hε)).2 (htail ε hε).2
  have hsplit (ε : ℝ) (hε : 0 < ε) :
      I ε + (∫ s in Sᶜ, Real.exp (-f s / ε)) = F ε := by
    have hInt : Integrable (fun s : ℝ => Real.exp (-f s / ε)) volume := by
      have h := GKEK.Internal.Examples.Std.gammaPowerIntegral
        (c := c / ε) (β := m) (div_pos hc hε) hm
      have harg (s : ℝ) : -f s / ε = -(c / ε) * Real.rpow |s| m := by
        dsimp [f]
        ring
      have hval : (fun s : ℝ => Real.exp (-f s / ε)) =
          fun s => Real.exp (-(c / ε) * Real.rpow |s| m) := by
        funext s
        rw [harg]
      exact h.2.1.congr
        (Filter.Eventually.of_forall fun s => (congrFun hval s).symm)
    have hs := integral_add_compl hSm hInt
    simpa [I, S] using hs.trans (hfull ε hε)
  have hratio : Tendsto (fun ε : ℝ => I ε / F ε)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have heq : (fun ε : ℝ => I ε / F ε) =ᶠ[𝓝[>] (0 : ℝ)]
        fun ε => 1 - (∫ s in Sᶜ, Real.exp (-f s / ε)) / F ε := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have h := hsplit ε hε
      have hF := hFpos ε hε
      have hI : I ε = F ε - (∫ s in Sᶜ, Real.exp (-f s / ε)) := by linarith only [h]
      rw [hI]
      field_simp
    rw [Filter.tendsto_congr' heq]
    simpa using tendsto_const_nhds.sub hratioTail
  have hFne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ne_of_gt (hFpos ε hε)
  have hEquiv : I ~[𝓝[>] (0 : ℝ)] F := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one hFne]
    exact hratio
  simpa [I, S, f, F] using hEquiv

private theorem powerConvexSublevelBounded {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (hconv : ConvexOn ℝ Set.univ f) (hzero : f 0 = 0)
    (ρmax : ℝ) (hρmax : 0 < ρmax)
    (hbounded : Bornology.IsBounded {x | f x < ρmax})
    (τ : ℝ) (hτ : 0 < τ) :
    Bornology.IsBounded {x | f x < τ} := by
  rcases isBounded_iff_forall_norm_le.mp hbounded with ⟨C, hC⟩
  let a : ℝ := ρmax / (2 * (τ + ρmax))
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by
    dsimp [a]
    rw [div_le_iff₀ (by positivity : 0 < 2 * (τ + ρmax))]
    nlinarith [hτ, hρmax]
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨C / a, ?_⟩
  intro x hx
  have hconvex : f (a • x) ≤ a * f x := by
    have h := hconv.2 (Set.mem_univ (0 : EuclideanSpace ℝ (Fin N)))
      (Set.mem_univ x)
      (sub_nonneg.mpr ha1) ha.le (by ring)
    simpa [hzero] using h
  have hscaled : f (a • x) < ρmax := by
    calc
      f (a • x) ≤ a * f x := hconvex
      _ < a * τ := mul_lt_mul_of_pos_left (by simpa using hx) ha
      _ < ρmax := by
        have hfrac : τ / (τ + ρmax) < 1 := by
          rw [div_lt_one (by positivity : 0 < τ + ρmax)]
          linarith
        calc
          a * τ = ρmax / 2 * (τ / (τ + ρmax)) := by
            dsimp [a]
            field_simp
          _ < ρmax / 2 := by
            simpa only [mul_one] using
              (mul_lt_mul_of_pos_left hfrac
                (div_pos hρmax (show (0 : ℝ) < 2 by norm_num)))
          _ < ρmax := by linarith [hρmax]
  have hnorm := hC (a • x) hscaled
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha] at hnorm
  exact (le_div_iff₀ ha).2 (by simpa [mul_comm] using hnorm)

private theorem powerRectIntegrable {N : ℕ}
    (f : ℝ → ℝ) (g h : EuclideanSpace ℝ (Fin N) → ℝ)
    (A : Set ℝ) (B C : Set (EuclideanSpace ℝ (Fin N)))
    (hf : IntegrableOn f A volume) (hg : IntegrableOn g B volume)
    (hh : IntegrableOn h C volume) :
    IntegrableOn (fun x : ℝ × (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) =>
      f x.1 * (g x.2.1 * h x.2.2)) (A ×ˢ (B ×ˢ C))
      (volume.prod (volume.prod volume)) := by
  rw [IntegrableOn, ← Measure.prod_restrict A (B ×ˢ C), ← Measure.prod_restrict B C]
  exact hf.mul_prod (hg.mul_prod hh)

private theorem powerRectIntegral {N : ℕ}
    (f : ℝ → ℝ) (g h : EuclideanSpace ℝ (Fin N) → ℝ)
    (A : Set ℝ) (B C : Set (EuclideanSpace ℝ (Fin N))) :
    (∫ x in A ×ˢ (B ×ˢ C),
      f x.1 * (g x.2.1 * h x.2.2) ∂(volume.prod (volume.prod volume))) =
      (∫ t in A, f t) * (∫ q in B, g q) * (∫ p in C, h p) := by
  rw [setIntegral_prod_mul f (fun z => g z.1 * h z.2) A (B ×ˢ C)]
  rw [setIntegral_prod_mul g h B C]
  ring

private theorem powerExpPolyDecay (a : ℝ) (ha : 0 < a) (n : ℕ) :
    Tendsto (fun ε : ℝ => Real.exp (-a / ε) / ε ^ n)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hinv : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero
  have harg : Tendsto (fun ε : ℝ => a / ε) (𝓝[>] (0 : ℝ)) atTop := by
    simpa only [div_eq_mul_inv] using hinv.const_mul_atTop' ha
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp harg
  have hscale : Tendsto (fun ε : ℝ => a⁻¹ ^ n *
      ((a / ε) ^ n * Real.exp (-(a / ε))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using h.const_mul (a⁻¹ ^ n)
  have heq (ε : ℝ) : Real.exp (-a / ε) / ε ^ n =
      a⁻¹ ^ n * ((a / ε) ^ n * Real.exp (-(a / ε))) := by
    have hbase : a⁻¹ * (a / ε) = ε⁻¹ := by
      rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
    have hpow : a⁻¹ ^ n * (a / ε) ^ n = ε⁻¹ ^ n := by
      rw [← mul_pow, hbase]
    calc
      Real.exp (-a / ε) / ε ^ n = Real.exp (-(a / ε)) * ε⁻¹ ^ n := by
        have harg : -a / ε = -(a / ε) := by ring
        rw [harg, div_eq_mul_inv, ← inv_pow]
      _ = a⁻¹ ^ n * ((a / ε) ^ n * Real.exp (-(a / ε))) := by
        rw [← mul_assoc, hpow]
        ring
  have hcongr : (fun ε : ℝ => Real.exp (-a / ε) / ε ^ n) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε => a⁻¹ ^ n * ((a / ε) ^ n * Real.exp (-(a / ε))) :=
    Filter.Eventually.of_forall heq
  exact (Filter.tendsto_congr' hcongr).mpr hscale

private theorem powerGaussianDoubleScale {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    (∫ x : V, Real.exp (-c * ‖x‖ ^ 2 / (2 * ε))) ≤
      (4 : ℝ) ^ Module.finrank ℝ V *
        (∫ x : V, Real.exp (-c * ‖x‖ ^ 2 / ε)) := by
  let k : ℝ := Module.finrank ℝ V / 2
  have hfull : (∫ x : V, Real.exp (-c * ‖x‖ ^ 2 / ε)) =
      (Real.pi / (c / ε)) ^ k := by
    have h := GaussianFourier.integral_rexp_neg_mul_sq_norm
      (V := V) (b := c / ε) (div_pos hc hε)
    have hfun : (fun x : V => Real.exp (-c * ‖x‖ ^ 2 / ε)) =
        fun x => Real.exp (-(c / ε) * ‖x‖ ^ 2) := by
      funext x
      congr 1
      field_simp
    rw [hfun]
    simpa [k] using h
  have hhalf : (∫ x : V, Real.exp (-c * ‖x‖ ^ 2 / (2 * ε))) =
      (Real.pi / (c / (2 * ε))) ^ k := by
    have h := GaussianFourier.integral_rexp_neg_mul_sq_norm
      (V := V) (b := c / (2 * ε)) (div_pos hc (by positivity))
    have hfun : (fun x : V => Real.exp (-c * ‖x‖ ^ 2 / (2 * ε))) =
        fun x => Real.exp (-(c / (2 * ε)) * ‖x‖ ^ 2) := by
      funext x
      congr 1
      field_simp
    rw [hfun]
    simpa [k] using h
  have hbase : Real.pi / (c / (2 * ε)) = 2 * (Real.pi / (c / ε)) := by
    field_simp
  have hscale :
      (Real.pi / (c / (2 * ε))) ^ k =
        (2 : ℝ) ^ k * (Real.pi / (c / ε)) ^ k := by
    rw [hbase, Real.mul_rpow (by norm_num) (by positivity)]
  have hexp : k ≤ 2 * (Module.finrank ℝ V : ℝ) := by
    dsimp [k]
    have hN : (0 : ℝ) ≤ (Module.finrank ℝ V : ℝ) := Nat.cast_nonneg _
    linarith only [hN]
  have hpow : (2 : ℝ) ^ k ≤ (4 : ℝ) ^ Module.finrank ℝ V := by
    calc
      (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 * (Module.finrank ℝ V : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = (4 : ℝ) ^ Module.finrank ℝ V := by
        rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) (2 : ℝ)
          (Module.finrank ℝ V : ℝ)]
        rw [Real.rpow_natCast]
        norm_num
  rw [hhalf, hfull, hscale]
  exact mul_le_mul_of_nonneg_right hpow (by positivity)

private theorem powerGaussianIntegrable {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (c : ℝ) (hc : 0 < c) :
    Integrable (fun x : V => Real.exp (-c * ‖x‖ ^ 2)) volume := by
  have hcomplex : Integrable (fun x : V =>
      Complex.exp (-(c : ℂ) * (‖x‖ ^ 2 : ℝ))) volume := by
    convert GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := V) (b := (c : ℂ)) (c := 0) (w := 0) (by exact_mod_cast hc) using 1; simp
  have hre := hcomplex.re
  apply Integrable.congr hre
  exact Filter.Eventually.of_forall fun x => by
    change (Complex.exp (-(c : ℂ) * (‖x‖ ^ 2 : ℝ))).re =
      Real.exp (-c * ‖x‖ ^ 2)
    have harg : -(c : ℂ) * (‖x‖ ^ 2 : ℝ) = (↑(-c * ‖x‖ ^ 2) : ℂ) := by
      push_cast
      ring
    rw [harg, ← Complex.ofReal_exp]
    simp only [Complex.ofReal_re]

private theorem powerQuadraticProductCutoffEquiv {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (hconv : ConvexOn ℝ Set.univ f) (hnonneg : ∀ y, 0 ≤ f y)
    (hzero : f 0 = 0) (ρmax : ℝ) (hρmax : 0 < ρmax)
    (hbounded : Bornology.IsBounded {y | f y < ρmax})
    (a b r : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    ∀ ρ, 0 < ρ → ρ < ρmax → ρ < r / 4 →
      IsOpen {y : EuclideanSpace ℝ (Fin N) | f y < ρ} →
      (∀ ε, 0 < ε → IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) =>
        Real.exp (-f y / ε)) {y | f y < ρ} volume) →
      (∀ ε, 0 < ε → 0 < ∫ y in {y : EuclideanSpace ℝ (Fin N) | f y < ρ},
        Real.exp (-f y / ε)) →
      (fun ε : ℝ => ∫ x in {x : ℝ ×
        (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) |
          a * x.1 ^ 2 + f x.2.1 + b * ‖x.2.2‖ ^ 2 < r},
          Real.exp (-(a * x.1 ^ 2 + f x.2.1 + b * ‖x.2.2‖ ^ 2) / ε)
          ∂(volume.prod (volume.prod volume))) ~[𝓝[>] (0 : ℝ)]
        (fun ε => (∫ t : ℝ, Real.exp (-a * t ^ 2 / ε)) *
          (∫ y in {y | f y < ρ}, Real.exp (-f y / ε)) *
          (∫ p : EuclideanSpace ℝ (Fin N), Real.exp (-b * ‖p‖ ^ 2 / ε))) := by
  intro ρ hρ hρmax' hρr hKρOpen hweightρ hZρpos
  let V := EuclideanSpace ℝ (Fin N)
  let Kstar : Set V := {y | f y < r}
  let Kρ : Set V := {y | f y < ρ}
  let Kinner : Set V := {y | f y < ρ / 2}
  have hfcont : Continuous f := by
    rw [← continuousOn_univ]
    exact hconv.continuousOn isOpen_univ
  have hKstarOpen : IsOpen Kstar := by
    change IsOpen (f ⁻¹' Set.Iio r)
    exact isOpen_Iio.preimage hfcont
  have hKinnerOpen : IsOpen Kinner := by
    change IsOpen (f ⁻¹' Set.Iio (ρ / 2))
    exact isOpen_Iio.preimage hfcont
  have hKstarConvex : Convex ℝ Kstar := by
    simpa [Kstar] using hconv.convex_lt r
  have hKρConvex : Convex ℝ Kρ := by
    simpa [Kρ] using hconv.convex_lt ρ
  have hKinnerConvex : Convex ℝ Kinner := by
    simpa [Kinner] using hconv.convex_lt (ρ / 2)
  have hKstarZero : (0 : V) ∈ Kstar := by
    change f 0 < r
    rw [hzero]
    exact hr
  have hKρZero : (0 : V) ∈ Kρ := by
    change f 0 < ρ
    rw [hzero]
    exact hρ
  have hKinnerZero : (0 : V) ∈ Kinner := by
    change f 0 < ρ / 2
    rw [hzero]
    linarith
  have hKstarBound : Bornology.IsBounded Kstar := by
    apply powerConvexSublevelBounded f hconv hzero ρmax hρmax hbounded r hr
  have hKinnerBound : Bornology.IsBounded Kinner := by
    apply powerConvexSublevelBounded f hconv hzero ρmax hρmax hbounded (ρ / 2) (by linarith)
  have hKstarCompact : IsCompact (closure Kstar) := hKstarBound.isCompact_closure
  have hKstarFinite : volume Kstar ≠ ⊤ := hKstarBound.measure_lt_top.ne
  have hρltR : ρ < r := by
    calc
      ρ < r / 4 := hρr
      _ < r := by linarith
  have hKρsubstar : Kρ ⊆ Kstar := by
    intro y hy
    change f y < r
    exact lt_trans hy hρltR
  have hKinnersubρ : Kinner ⊆ Kρ := by
    intro y hy
    change f y < ρ / 2 at hy
    change f y < ρ
    linarith
  have hclosureInner : closure Kinner ⊆ Kρ := by
    have hclosed : IsClosed {y : V | f y ≤ ρ / 2} :=
      isClosed_le hfcont continuous_const
    have hsub : Kinner ⊆ {y : V | f y ≤ ρ / 2} := by
      intro y hy
      change f y < ρ / 2 at hy
      exact le_of_lt hy
    have hcl := closure_minimal hsub hclosed
    intro y hy
    have hy' := hcl hy
    change f y ≤ ρ / 2 at hy'
    change f y < ρ
    exact lt_of_le_of_lt hy' (by linarith)
  have hweightCont (ε : ℝ) : Continuous (fun y : V => Real.exp (-f y / ε)) := by
    exact Real.continuous_exp.comp (hfcont.neg.div_const ε)
  have hweightStar (ε : ℝ) : IntegrableOn
      (fun y : V => Real.exp (-f y / ε)) Kstar volume := by
    apply (ContinuousOn.integrableOn_compact hKstarCompact
      (hweightCont ε).continuousOn).mono_set
    exact subset_closure
  have hweightρnonneg (ε : ℝ) :
      0 ≤ᵐ[volume.restrict Kρ] (fun y : V => Real.exp (-f y / ε)) :=
    Filter.Eventually.of_forall fun y => (Real.exp_nonneg _)
  have hfKρ : ConvexOn ℝ Kρ f := by
    refine ⟨hKρConvex, ?_⟩
    intro x hx y hy u v hu hv huv
    exact hconv.2 (Set.mem_univ x) (Set.mem_univ y) hu hv huv
  have hfKinner : ConvexOn ℝ Kinner f := by
    refine ⟨hKinnerConvex, ?_⟩
    intro x hx y hy u v hu hv huv
    exact hconv.2 (Set.mem_univ x) (Set.mem_univ y) hu hv huv
  have hnonnegKρ : ∀ y ∈ Kρ, 0 ≤ f y := fun y _ => hnonneg y
  obtain ⟨cLower, εLower, hcLower, hεLower, hpoly⟩ :=
    GKEK.Internal.Diffusive.fixedComparison_polynomialLowerBound
      Kinner Kρ hKinnerOpen hKinnerBound hKinnerConvex hKinnerZero
      hKρOpen hclosureInner hKρConvex f hfKρ hnonnegKρ hzero
  have hZρlower (ε : ℝ) (hε : 0 < ε) (hεsmall : ε < εLower) :
      cLower * ε ^ N ≤ ∫ y in Kρ, Real.exp (-f y / ε) := by
    calc
      cLower * ε ^ N ≤ ∫ y in Kinner, Real.exp (-f y / ε) := hpoly ε hε hεsmall
      _ ≤ ∫ y in Kρ, Real.exp (-f y / ε) := by
        apply setIntegral_mono_set (hweightρ ε hε)
        · exact hweightρnonneg ε
        · exact Filter.Eventually.of_forall hKinnersubρ
  let W := fun (ε : ℝ) (x : ℝ × (V × V)) =>
    Real.exp (-a * x.1 ^ 2 / ε) *
      (Real.exp (-f x.2.1 / ε) * Real.exp (-b * ‖x.2.2‖ ^ 2 / ε))
  let Whalf := fun (ε : ℝ) (x : ℝ × (V × V)) =>
    Real.exp (-a * x.1 ^ 2 / (2 * ε)) *
      (Real.exp (-f x.2.1 / ε) * Real.exp (-b * ‖x.2.2‖ ^ 2 / (2 * ε)))
  let D : Set (ℝ × (V × V)) := Set.univ ×ˢ (Kρ ×ˢ Set.univ)
  let M : Set (ℝ × (V × V)) := Set.univ ×ˢ (Kstar ×ˢ Set.univ)
  let B : Set V := Kstar \ Kρ
  let R : Set (ℝ × (V × V)) := Set.univ ×ˢ (B ×ˢ Set.univ)
  let Y : Set (ℝ × (V × V)) := {x |
    a * x.1 ^ 2 + f x.2.1 + b * ‖x.2.2‖ ^ 2 < r}
  have hDmeas : MeasurableSet D :=
    MeasurableSet.univ.prod (hKρOpen.measurableSet.prod MeasurableSet.univ)
  let Zt (ε : ℝ) := ∫ t : ℝ, Real.exp (-a * t ^ 2 / ε)
  let Zq (ε : ℝ) := ∫ y in Kρ, Real.exp (-f y / ε)
  let Zp (ε : ℝ) := ∫ p : V, Real.exp (-b * ‖p‖ ^ 2 / ε)
  let J (ε : ℝ) := Zt ε * Zq ε * Zp ε
  have henergy (ε : ℝ) (x : ℝ × (V × V)) :
      Real.exp (-(a * x.1 ^ 2 + f x.2.1 + b * ‖x.2.2‖ ^ 2) / ε) = W ε x := by
    dsimp [W]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hZtpos (ε : ℝ) (hε : 0 < ε) : 0 < Zt ε := by
    have h := GaussianFourier.integral_rexp_neg_mul_sq_norm
      (V := ℝ) (b := a / ε) (div_pos ha hε)
    have hfun : (fun t : ℝ => Real.exp (-a * t ^ 2 / ε)) =
        fun t => Real.exp (-(a / ε) * ‖t‖ ^ 2) := by
      funext t
      simp only [Real.norm_eq_abs, sq_abs]
      congr 1
      field_simp
    rw [show Zt ε = ∫ t : ℝ, Real.exp (-(a / ε) * ‖t‖ ^ 2) by
      dsimp [Zt]
      exact integral_congr_ae (Filter.Eventually.of_forall fun t => congrFun hfun t)]
    rw [h]
    positivity
  have hZppos (ε : ℝ) (hε : 0 < ε) : 0 < Zp ε := by
    have h := GaussianFourier.integral_rexp_neg_mul_sq_norm
      (V := V) (b := b / ε) (div_pos hb hε)
    have hfun : (fun p : V => Real.exp (-b * ‖p‖ ^ 2 / ε)) =
        fun p => Real.exp (-(b / ε) * ‖p‖ ^ 2) := by
      funext p
      congr 1
      field_simp
    rw [show Zp ε = ∫ p : V, Real.exp (-(b / ε) * ‖p‖ ^ 2) by
      dsimp [Zp]
      exact integral_congr_ae (Filter.Eventually.of_forall fun p => congrFun hfun p)]
    rw [h]
    positivity
  have hJpos (ε : ℝ) (hε : 0 < ε) : 0 < J ε := by
    dsimp [J]
    exact mul_pos (mul_pos (hZtpos ε hε) (hZρpos ε hε)) (hZppos ε hε)
  have hYopen : IsOpen Y := by
    have hcontEnergy : Continuous (fun x : ℝ × (V × V) =>
        a * x.1 ^ 2 + f x.2.1 + b * ‖x.2.2‖ ^ 2) := by fun_prop
    exact isOpen_lt hcontEnergy continuous_const
  have hρltR : ρ < r := by linarith
  have hYsubsetM : Y ⊆ M := by
    intro x hx
    have hfx : f x.2.1 < r := by
      dsimp [Y] at hx
      have ht : 0 ≤ a * x.1 ^ 2 := mul_nonneg ha.le (sq_nonneg _)
      have hp : 0 ≤ b * ‖x.2.2‖ ^ 2 := mul_nonneg hb.le (sq_nonneg _)
      linarith
    exact Set.mem_prod.mpr ⟨Set.mem_univ _, Set.mem_prod.mpr ⟨hfx, Set.mem_univ _⟩⟩
  have hDsubsetM : D ⊆ M := by
    intro x hx
    rcases Set.mem_prod.mp hx with ⟨_, hq⟩
    rcases Set.mem_prod.mp hq with ⟨hq, _⟩
    exact Set.mem_prod.mpr ⟨Set.mem_univ _, Set.mem_prod.mpr
      ⟨hKρsubstar hq, Set.mem_univ _⟩⟩
  have hRsubsetM : R ⊆ M := by
    intro x hx
    rcases Set.mem_prod.mp hx with ⟨_, hq⟩
    rcases Set.mem_prod.mp hq with ⟨hq, _⟩
    exact Set.mem_prod.mpr ⟨Set.mem_univ _, Set.mem_prod.mpr
      ⟨hq.1, Set.mem_univ _⟩⟩
  have hBsubset : B ⊆ Kstar := Set.sdiff_subset
  have htimeInt (ε : ℝ) (hε : 0 < ε) :
      Integrable (fun t : ℝ => Real.exp (-a * t ^ 2 / ε)) volume := by
    have h := powerGaussianIntegrable (V := ℝ) (a / ε) (div_pos ha hε)
    have hfun : (fun t : ℝ => Real.exp (-a * t ^ 2 / ε)) =
        fun t => Real.exp (-(a / ε) * ‖t‖ ^ 2) := by
      funext t
      simp only [Real.norm_eq_abs, sq_abs]
      congr 1
      field_simp
    exact h.congr (Filter.Eventually.of_forall fun t => (congrFun hfun t).symm)
  have hpInt (ε : ℝ) (hε : 0 < ε) :
      Integrable (fun p : V => Real.exp (-b * ‖p‖ ^ 2 / ε)) volume := by
    have h := powerGaussianIntegrable (V := V) (b / ε) (div_pos hb hε)
    have hfun : (fun p : V => Real.exp (-b * ‖p‖ ^ 2 / ε)) =
        fun p => Real.exp (-(b / ε) * ‖p‖ ^ 2) := by
      funext p
      congr 1
      field_simp
    exact h.congr (Filter.Eventually.of_forall fun p => (congrFun hfun p).symm)
  have htimeHalfInt (ε : ℝ) (hε : 0 < ε) :
      Integrable (fun t : ℝ => Real.exp (-a * t ^ 2 / (2 * ε))) volume := by
    have h := powerGaussianIntegrable (V := ℝ) (a / (2 * ε)) (by positivity)
    have hfun : (fun t : ℝ => Real.exp (-a * t ^ 2 / (2 * ε))) =
        fun t => Real.exp (-(a / (2 * ε)) * ‖t‖ ^ 2) := by
      funext t
      simp only [Real.norm_eq_abs, sq_abs]
      congr 1
      field_simp
    exact h.congr (Filter.Eventually.of_forall fun t => (congrFun hfun t).symm)
  have hpHalfInt (ε : ℝ) (hε : 0 < ε) :
      Integrable (fun p : V => Real.exp (-b * ‖p‖ ^ 2 / (2 * ε))) volume := by
    have h := powerGaussianIntegrable (V := V) (b / (2 * ε)) (by positivity)
    have hfun : (fun p : V => Real.exp (-b * ‖p‖ ^ 2 / (2 * ε))) =
        fun p => Real.exp (-(b / (2 * ε)) * ‖p‖ ^ 2) := by
      funext p
      congr 1
      field_simp
    exact h.congr (Filter.Eventually.of_forall fun p => (congrFun hfun p).symm)
  have hMInt (ε : ℝ) (hε : 0 < ε) : IntegrableOn (W ε) M
      (volume.prod (volume.prod volume)) := by
    rw [show W ε = fun x => Real.exp (-a * x.1 ^ 2 / ε) *
        (Real.exp (-f x.2.1 / ε) * Real.exp (-b * ‖x.2.2‖ ^ 2 / ε)) by rfl]
    exact powerRectIntegrable _ _ _ Set.univ Kstar Set.univ
      (htimeInt ε hε).integrableOn (hweightStar ε) (hpInt ε hε).integrableOn
  have hYInt (ε : ℝ) (hε : 0 < ε) : IntegrableOn (W ε) Y
      (volume.prod (volume.prod volume)) := by
    apply (hMInt ε hε).mono_set hYsubsetM
  have hDInt (ε : ℝ) (hε : 0 < ε) : IntegrableOn (W ε) D
      (volume.prod (volume.prod volume)) := by
    apply (hMInt ε hε).mono_set hDsubsetM
  have hRInt (ε : ℝ) (hε : 0 < ε) : IntegrableOn (W ε) R
      (volume.prod (volume.prod volume)) := by
    apply (hMInt ε hε).mono_set hRsubsetM
  have hDvalue (ε : ℝ) (hε : 0 < ε) :
      (∫ x in D, W ε x ∂(volume.prod (volume.prod volume))) = J ε := by
    rw [show W ε = fun x => Real.exp (-a * x.1 ^ 2 / ε) *
        (Real.exp (-f x.2.1 / ε) * Real.exp (-b * ‖x.2.2‖ ^ 2 / ε)) by rfl]
    have h := powerRectIntegral (fun t : ℝ => Real.exp (-a * t ^ 2 / ε))
      (fun y : V => Real.exp (-f y / ε))
      (fun p : V => Real.exp (-b * ‖p‖ ^ 2 / ε)) Set.univ Kρ Set.univ
    simpa [D, J, Zt, Zq, Zp, Measure.restrict_univ] using h
  let Ttime (ε : ℝ) := ∫ t : ℝ, Real.exp (-a * t ^ 2 / (2 * ε))
  let Tmom (ε : ℝ) := ∫ p : V, Real.exp (-b * ‖p‖ ^ 2 / (2 * ε))
  have hTtimeScale (ε : ℝ) (hε : 0 < ε) : Ttime ε ≤ 4 * Zt ε := by
    have h := powerGaussianDoubleScale (V := ℝ) a ε ha hε
    have hfun (t : ℝ) : Real.exp (-a * ‖t‖ ^ 2 / (2 * ε)) =
        Real.exp (-a * t ^ 2 / (2 * ε)) := by simp [Real.norm_eq_abs, sq_abs]
    have hfun' (t : ℝ) : Real.exp (-a * ‖t‖ ^ 2 / ε) =
        Real.exp (-a * t ^ 2 / ε) := by simp [Real.norm_eq_abs, sq_abs]
    simpa [Ttime, Zt, hfun, hfun', Module.finrank_self] using h
  have hTmomScale (ε : ℝ) (hε : 0 < ε) : Tmom ε ≤
      (4 : ℝ) ^ N * Zp ε := by
    have h := powerGaussianDoubleScale (V := V) b ε hb hε
    have hrank : Module.finrank ℝ V = N := by
      dsimp [V]
      exact finrank_euclideanSpace_fin
    simpa [Tmom, Zp, hrank] using h
  have hTinBound (ε : ℝ) (hε : 0 < ε) :
      (∫ x in D \ Y, W ε x ∂(volume.prod (volume.prod volume))) ≤
        Real.exp (-(r - ρ) / (2 * ε)) * (4 * (4 : ℝ) ^ N) * J ε := by
    let δ := r - ρ
    let H : ℝ × (V × V) → ℝ := fun x =>
      Real.exp (-a * x.1 ^ 2 / (2 * ε)) *
        (Real.exp (-f x.2.1 / ε) * Real.exp (-b * ‖x.2.2‖ ^ 2 / (2 * ε)))
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hHInt : IntegrableOn H D (volume.prod (volume.prod volume)) := by
      exact powerRectIntegrable _ _ _ Set.univ Kρ Set.univ
        (htimeHalfInt ε hε).integrableOn (hweightρ ε hε)
        (hpHalfInt ε hε).integrableOn
    have hpoint : ∀ x ∈ D \ Y, W ε x ≤
        Real.exp (-δ / (2 * ε)) * H x := by
      intro x hx
      have hxD : x ∈ D := hx.1
      have hxnotY : x ∉ Y := hx.2
      rcases Set.mem_prod.mp hxD with ⟨_, hq⟩
      rcases Set.mem_prod.mp hq with ⟨hq, _⟩
      have hsum : r ≤ a * x.1 ^ 2 + f x.2.1 + b * ‖x.2.2‖ ^ 2 := by
        dsimp [Y] at hxnotY
        exact le_of_not_gt hxnotY
      have hA : δ ≤ a * x.1 ^ 2 + b * ‖x.2.2‖ ^ 2 := by
        have hfq : f x.2.1 < ρ := hq
        dsimp [δ]
        linarith
      have harg : -(a * x.1 ^ 2 + b * ‖x.2.2‖ ^ 2) / ε ≤
          -δ / (2 * ε) - (a * x.1 ^ 2 + b * ‖x.2.2‖ ^ 2) / (2 * ε) := by
        have hbase : δ / (2 * ε) +
            (a * x.1 ^ 2 + b * ‖x.2.2‖ ^ 2) / (2 * ε) ≤
              (a * x.1 ^ 2 + b * ‖x.2.2‖ ^ 2) / ε := by
          field_simp [ne_of_gt hε]
          nlinarith [hA]
        calc
          -(a * x.1 ^ 2 + b * ‖x.2.2‖ ^ 2) / ε =
              -((a * x.1 ^ 2 + b * ‖x.2.2‖ ^ 2) / ε) := by ring
          _ ≤ -(δ / (2 * ε) +
              (a * x.1 ^ 2 + b * ‖x.2.2‖ ^ 2) / (2 * ε)) := neg_le_neg hbase
          _ = -δ / (2 * ε) -
              (a * x.1 ^ 2 + b * ‖x.2.2‖ ^ 2) / (2 * ε) := by ring
      have hsplit : W ε x = Real.exp (-(a * x.1 ^ 2 + b * ‖x.2.2‖ ^ 2) / ε) *
          Real.exp (-f x.2.1 / ε) := by
        dsimp [W]
        simp only [← Real.exp_add]
        congr 1
        field_simp
        ring
      rw [hsplit]
      have hExp : Real.exp (-(a * x.1 ^ 2 + b * ‖x.2.2‖ ^ 2) / ε) ≤
          Real.exp (-δ / (2 * ε)) *
            Real.exp (-(a * x.1 ^ 2 + b * ‖x.2.2‖ ^ 2) / (2 * ε)) := by
        calc
          Real.exp (-(a * x.1 ^ 2 + b * ‖x.2.2‖ ^ 2) / ε) ≤
              Real.exp (-δ / (2 * ε) -
                (a * x.1 ^ 2 + b * ‖x.2.2‖ ^ 2) / (2 * ε)) :=
            Real.exp_le_exp.mpr harg
          _ = _ := by
            have heq : -δ / (2 * ε) -
                (a * x.1 ^ 2 + b * ‖x.2.2‖ ^ 2) / (2 * ε) =
                -δ / (2 * ε) +
                  -((a * x.1 ^ 2 + b * ‖x.2.2‖ ^ 2) / (2 * ε)) := by ring
            rw [heq, Real.exp_add]
            apply congrArg (fun z : ℝ =>
              Real.exp (-δ / (2 * ε)) * Real.exp z)
            ring
      have hqnonneg : 0 ≤ Real.exp (-f x.2.1 / ε) := Real.exp_nonneg _
      calc
        Real.exp (-(a * x.1 ^ 2 + b * ‖x.2.2‖ ^ 2) / ε) *
            Real.exp (-f x.2.1 / ε) ≤
          (Real.exp (-δ / (2 * ε)) *
            Real.exp (-(a * x.1 ^ 2 + b * ‖x.2.2‖ ^ 2) / (2 * ε))) *
            Real.exp (-f x.2.1 / ε) := mul_le_mul_of_nonneg_right hExp hqnonneg
        _ = Real.exp (-δ / (2 * ε)) * H x := by
          dsimp [H]
          simp only [← Real.exp_add]
          congr 1
          field_simp
          ring
    have hlocal : (∫ x in D \ Y, W ε x ∂(volume.prod (volume.prod volume))) ≤
        ∫ x in D \ Y, Real.exp (-δ / (2 * ε)) * H x
          ∂(volume.prod (volume.prod volume)) := by
      have hmajorInt : IntegrableOn
          (fun x => Real.exp (-δ / (2 * ε)) * H x) D
          (volume.prod (volume.prod volume)) := by
        simpa only [IntegrableOn] using
          (hHInt.const_mul (Real.exp (-δ / (2 * ε))))
      apply setIntegral_mono_on
        ((hDInt ε hε).mono_set Set.sdiff_subset)
        (hmajorInt.mono_set Set.sdiff_subset)
        (MeasurableSet.diff hDmeas hYopen.measurableSet)
      exact hpoint
    have hrectangle :
        (∫ x in D, H x ∂(volume.prod (volume.prod volume))) =
          Ttime ε * Zq ε * Tmom ε := by
      have h := powerRectIntegral (fun t : ℝ => Real.exp (-a * t ^ 2 / (2 * ε)))
        (fun y : V => Real.exp (-f y / ε))
        (fun p : V => Real.exp (-b * ‖p‖ ^ 2 / (2 * ε))) Set.univ Kρ Set.univ
      simpa [H, D, Ttime, Zq, Tmom, Measure.restrict_univ] using h
    have hscaled : Ttime ε * Zq ε * Tmom ε ≤
        (4 * (4 : ℝ) ^ N) * J ε := by
      dsimp [J]
      have hqnonneg : 0 ≤ Zq ε := (hZρpos ε hε).le
      have htime := hTtimeScale ε hε
      have hp := hTmomScale ε hε
      calc
        Ttime ε * Zq ε * Tmom ε ≤ (4 * Zt ε) * Zq ε * ((4 : ℝ)^N * Zp ε) := by
          gcongr
        _ = (4 * (4 : ℝ) ^ N) * (Zt ε * Zq ε * Zp ε) := by ring
    calc
      (∫ x in D \ Y, W ε x ∂(volume.prod (volume.prod volume))) ≤
          ∫ x in D \ Y, Real.exp (-δ / (2 * ε)) * H x
            ∂(volume.prod (volume.prod volume)) := hlocal
      _ ≤ Real.exp (-δ / (2 * ε)) *
          (∫ x in D, H x ∂(volume.prod (volume.prod volume))) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          (by
            exact setIntegral_mono_set (s := D \ Y) (t := D) hHInt
              (Filter.Eventually.of_forall fun x =>
                mul_nonneg (Real.exp_nonneg _) <| mul_nonneg
                  (Real.exp_nonneg _) (Real.exp_nonneg _))
              (Filter.Eventually.of_forall fun x hx => hx.1))
          (Real.exp_nonneg _)
      _ ≤ Real.exp (-δ / (2 * ε)) * ((4 * (4 : ℝ)^N) * J ε) :=
        mul_le_mul_of_nonneg_left (by rw [hrectangle]; exact hscaled) (Real.exp_nonneg _)
      _ = Real.exp (-(r - ρ) / (2 * ε)) * (4 * (4 : ℝ)^N) * J ε := by
        dsimp [δ]
        ring
  have hZρlowerEventually : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      cLower * ε ^ N ≤ Zq ε := by
    filter_upwards [Ioo_mem_nhdsGT hεLower] with ε hεbounds
    exact hZρlower ε hεbounds.1 hεbounds.2
  have hTinRatio (ε : ℝ) (hε : 0 < ε) :
      (∫ x in D \ Y, W ε x ∂(volume.prod (volume.prod volume))) / J ε ≤
        (4 * (4 : ℝ) ^ N) * Real.exp (-(r - ρ) / (2 * ε)) := by
    have hJ := hJpos ε hε
    rw [div_le_iff₀ hJ]
    simpa [mul_assoc, mul_left_comm, mul_comm] using hTinBound ε hε
  have hToutBound (ε : ℝ) (hε : 0 < ε) :
      (∫ x in Y \ D, W ε x ∂(volume.prod (volume.prod volume))) ≤
        Zt ε * ((volume Kstar).toReal * Real.exp (-ρ / ε)) * Zp ε := by
    have hsubset : Y \ D ⊆ R := by
      intro x hx
      rcases hx with ⟨hxY, hxnotD⟩
      rcases Set.mem_prod.mp (hYsubsetM hxY) with ⟨_, hrest⟩
      rcases Set.mem_prod.mp hrest with ⟨hqstar, _⟩
      have hqnot : x.2.1 ∉ Kρ := by
        intro hq
        apply hxnotD
        exact Set.mem_prod.mpr ⟨Set.mem_univ _, Set.mem_prod.mpr
          ⟨hq, Set.mem_univ _⟩⟩
      exact Set.mem_prod.mpr ⟨Set.mem_univ _, Set.mem_prod.mpr
        ⟨⟨hqstar, hqnot⟩, Set.mem_univ _⟩⟩
    have htail :
        (∫ x in Y \ D, W ε x ∂(volume.prod (volume.prod volume))) ≤
          ∫ x in R, W ε x ∂(volume.prod (volume.prod volume)) := by
      apply setIntegral_mono_set (hRInt ε hε)
      · exact ae_of_all _ fun x =>
          mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
      · exact Filter.Eventually.of_forall hsubset
    have hrectangle : (∫ x in R, W ε x ∂(volume.prod (volume.prod volume))) =
        Zt ε * (∫ y in B, Real.exp (-f y / ε)) * Zp ε := by
      have h := powerRectIntegral (fun t : ℝ => Real.exp (-a * t ^ 2 / ε))
        (fun y : V => Real.exp (-f y / ε))
        (fun p : V => Real.exp (-b * ‖p‖ ^ 2 / ε)) Set.univ B Set.univ
      simpa [W, R, Zt, Zp, Measure.restrict_univ] using h
    have hBbound : (∫ y in B, Real.exp (-f y / ε)) ≤
        (volume Kstar).toReal * Real.exp (-ρ / ε) := by
      have hBfinite : volume B ≠ ⊤ := ne_top_of_le_ne_top hKstarFinite
        (measure_mono hBsubset)
      have hconst : IntegrableOn (fun _ : V => Real.exp (-ρ / ε)) B volume :=
        integrableOn_const hBfinite
      have hweight : IntegrableOn (fun y : V => Real.exp (-f y / ε)) B volume :=
        (hweightStar ε).mono_set hBsubset
      calc
        (∫ y in B, Real.exp (-f y / ε)) ≤
            ∫ y in B, Real.exp (-ρ / ε) := by
          apply setIntegral_mono_on hweight hconst
            (MeasurableSet.diff hKstarOpen.measurableSet hKρOpen.measurableSet)
          intro y hy
          have hfy : ρ ≤ f y := le_of_not_gt hy.2
          exact Real.exp_le_exp.mpr
            ((div_le_div_iff_of_pos_right hε).2 (by linarith))
        _ = (volume B).toReal * Real.exp (-ρ / ε) := by
          rw [setIntegral_const, Measure.real_def]
          exact smul_eq_mul _ _
        _ ≤ (volume Kstar).toReal * Real.exp (-ρ / ε) := by
          exact mul_le_mul_of_nonneg_right
            (ENNReal.toReal_mono hKstarFinite (measure_mono hBsubset))
            (Real.exp_nonneg _)
    calc
      (∫ x in Y \ D, W ε x ∂(volume.prod (volume.prod volume))) ≤ _ := htail
      _ = Zt ε * (∫ y in B, Real.exp (-f y / ε)) * Zp ε := hrectangle
      _ ≤ Zt ε * ((volume Kstar).toReal * Real.exp (-ρ / ε)) * Zp ε := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hBbound (hZtpos ε hε).le)
          (hZppos ε hε).le
  have hToutRatio (ε : ℝ) (hε : 0 < ε) (hεsmall : ε < εLower) :
      (∫ x in Y \ D, W ε x ∂(volume.prod (volume.prod volume))) / J ε ≤
        ((volume Kstar).toReal / cLower) * (Real.exp (-ρ / ε) / ε ^ N) := by
    have hJ : 0 < J ε := hJpos ε hε
    have hZt : 0 < Zt ε := hZtpos ε hε
    have hZq : 0 < Zq ε := hZρpos ε hε
    have hZp : 0 < Zp ε := hZppos ε hε
    have hlower : cLower * ε ^ N ≤ Zq ε := hZρlower ε hε hεsmall
    have hden : 0 < cLower * ε ^ N := mul_pos hcLower (pow_pos hε N)
    have hqcomp : (volume Kstar).toReal * Real.exp (-ρ / ε) ≤
        (((volume Kstar).toReal / cLower) *
          (Real.exp (-ρ / ε) / ε ^ N)) * Zq ε := by
      have hratio : 1 ≤ Zq ε / (cLower * ε ^ N) :=
        (one_le_div₀ hden).2 hlower
      have hnonneg : 0 ≤ (volume Kstar).toReal * Real.exp (-ρ / ε) :=
        mul_nonneg ENNReal.toReal_nonneg (Real.exp_nonneg _)
      calc
        (volume Kstar).toReal * Real.exp (-ρ / ε) =
            ((volume Kstar).toReal * Real.exp (-ρ / ε)) * 1 := by ring
        _ ≤ ((volume Kstar).toReal * Real.exp (-ρ / ε)) *
            (Zq ε / (cLower * ε ^ N)) := mul_le_mul_of_nonneg_left hratio hnonneg
        _ = (((volume Kstar).toReal / cLower) *
            (Real.exp (-ρ / ε) / ε ^ N)) * Zq ε := by
          field_simp [ne_of_gt hcLower, ne_of_gt hε]
    apply (div_le_iff₀ hJ).2
    calc
      (∫ x in Y \ D, W ε x ∂(volume.prod (volume.prod volume))) ≤
          Zt ε * ((volume Kstar).toReal * Real.exp (-ρ / ε)) * Zp ε := hToutBound ε hε
      _ ≤ Zt ε * ((((volume Kstar).toReal / cLower) *
            (Real.exp (-ρ / ε) / ε ^ N)) * Zq ε) * Zp ε := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hqcomp hZt.le) hZp.le
      _ = (((volume Kstar).toReal / cLower) *
          (Real.exp (-ρ / ε) / ε ^ N)) * J ε := by dsimp [J]; ring
  have hsplitD (ε : ℝ) (hε : 0 < ε) :
      J ε = (∫ x in D ∩ Y, W ε x ∂(volume.prod (volume.prod volume))) +
        (∫ x in D \ Y, W ε x ∂(volume.prod (volume.prod volume))) := by
    rw [← hDvalue ε hε]
    have hsets : D ∩ Y ∪ D \ Y = D := by ext x; simp
    conv_lhs => rw [← hsets]
    apply setIntegral_union
    · exact Set.disjoint_left.mpr (by intro x hx hy; exact hy.2 hx.2)
    · exact MeasurableSet.diff hDmeas hYopen.measurableSet
    · exact (hDInt ε hε).mono_set (Set.inter_subset_left)
    · exact (hDInt ε hε).mono_set Set.sdiff_subset
  have hsplitY (ε : ℝ) (hε : 0 < ε) :
      (∫ x in Y, W ε x ∂(volume.prod (volume.prod volume))) =
        (∫ x in Y ∩ D, W ε x ∂(volume.prod (volume.prod volume))) +
        (∫ x in Y \ D, W ε x ∂(volume.prod (volume.prod volume))) := by
    have hsets : Y ∩ D ∪ Y \ D = Y := by ext x; simp
    conv_lhs => rw [← hsets]
    apply setIntegral_union
    · exact Set.disjoint_left.mpr (by intro x hx hy; exact hy.2 hx.2)
    · exact MeasurableSet.diff hYopen.measurableSet hDmeas
    · exact (hYInt ε hε).mono_set Set.inter_subset_left
    · exact (hYInt ε hε).mono_set Set.sdiff_subset
  have hIlower (ε : ℝ) (hε : 0 < ε) :
      J ε - (∫ x in D \ Y, W ε x ∂(volume.prod (volume.prod volume))) ≤
        ∫ x in Y, W ε x ∂(volume.prod (volume.prod volume)) := by
    have hA : (∫ x in D ∩ Y, W ε x ∂(volume.prod (volume.prod volume))) ≤
        ∫ x in Y, W ε x ∂(volume.prod (volume.prod volume)) := by
      apply setIntegral_mono_set (hYInt ε hε)
      · exact Filter.Eventually.of_forall fun x =>
          mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
      · exact Filter.Eventually.of_forall Set.inter_subset_right
    rw [hsplitD ε hε]
    linarith
  have hIupper (ε : ℝ) (hε : 0 < ε) :
      ∫ x in Y, W ε x ∂(volume.prod (volume.prod volume)) ≤
        J ε + (∫ x in Y \ D, W ε x ∂(volume.prod (volume.prod volume))) := by
    have hA : (∫ x in Y ∩ D, W ε x ∂(volume.prod (volume.prod volume))) ≤ J ε := by
      rw [← hDvalue ε hε]
      apply setIntegral_mono_set (hDInt ε hε)
      · exact Filter.Eventually.of_forall fun x =>
          mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
      · exact Filter.Eventually.of_forall Set.inter_subset_right
    rw [hsplitY ε hε]
    exact add_le_add hA le_rfl
  have hTinTendsto : Tendsto (fun ε : ℝ =>
      (∫ x in D \ Y, W ε x ∂(volume.prod (volume.prod volume))) / J ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hdecay := powerExpPolyDecay ((r - ρ) / 2) (by linarith) 0
    have hmajor : Tendsto (fun ε : ℝ => (4 * (4 : ℝ)^N) *
        Real.exp (-(r - ρ) / (2 * ε))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have heq : (fun ε : ℝ => (4 * (4 : ℝ)^N) *
          Real.exp (-(r - ρ) / (2 * ε))) =ᶠ[𝓝[>] (0 : ℝ)]
          fun ε => (4 * (4 : ℝ)^N) *
            (Real.exp (-((r - ρ) / 2) / ε) / ε ^ 0) := by
        filter_upwards [] with ε
        simp only [pow_zero, div_one]
        congr 1
        field_simp
      have h' : Tendsto (fun ε : ℝ =>
          (4 * (4 : ℝ)^N) * (Real.exp (-((r - ρ) / 2) / ε) / ε ^ 0))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [pow_zero, div_one, mul_zero] using
          hdecay.const_mul (4 * (4 : ℝ)^N)
      exact (Filter.tendsto_congr' heq).mpr h'
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmajor
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact div_nonneg (setIntegral_nonneg (MeasurableSet.diff hDmeas
        hYopen.measurableSet) (fun x _ =>
          mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))))
        (hJpos ε hε).le
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hTinRatio ε hε
  have hToutTendsto : Tendsto (fun ε : ℝ =>
      (∫ x in Y \ D, W ε x ∂(volume.prod (volume.prod volume))) / J ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hdecay := powerExpPolyDecay ρ hρ N
    have hmajor : Tendsto (fun ε : ℝ => ((volume Kstar).toReal / cLower) *
        (Real.exp (-ρ / ε) / ε ^ N)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using hdecay.const_mul ((volume Kstar).toReal / cLower)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmajor
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact div_nonneg (setIntegral_nonneg (MeasurableSet.diff hYopen.measurableSet
        hDmeas) (fun x _ =>
          mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))))
        (hJpos ε hε).le
    · filter_upwards [Ioo_mem_nhdsGT hεLower] with ε hεbounds
      exact hToutRatio ε hεbounds.1 hεbounds.2
  have hratio : Tendsto (fun ε : ℝ =>
      (∫ x in Y, W ε x ∂(volume.prod (volume.prod volume))) / J ε)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hlow : Tendsto (fun ε : ℝ => 1 -
        (∫ x in D \ Y, W ε x ∂(volume.prod (volume.prod volume))) / J ε)
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hTinTendsto
    have hup : Tendsto (fun ε : ℝ => 1 +
        (∫ x in Y \ D, W ε x ∂(volume.prod (volume.prod volume))) / J ε)
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using tendsto_const_nhds.add hToutTendsto
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hJ := hJpos ε hε
      have h := hIlower ε hε
      calc
        1 - (∫ x in D \ Y, W ε x ∂(volume.prod (volume.prod volume))) / J ε ≤
            (J ε - (∫ x in D \ Y, W ε x ∂(volume.prod (volume.prod volume))) ) / J ε := by
          field_simp [ne_of_gt hJ]
          exact le_rfl
        _ ≤ (∫ x in Y, W ε x ∂(volume.prod (volume.prod volume))) / J ε :=
          (div_le_div_iff_of_pos_right hJ).2 h
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hJ := hJpos ε hε
      have h := hIupper ε hε
      calc
        (∫ x in Y, W ε x ∂(volume.prod (volume.prod volume))) / J ε ≤
            (J ε + (∫ x in Y \ D, W ε x ∂(volume.prod (volume.prod volume))) ) / J ε :=
          (div_le_div_iff_of_pos_right hJ).2 h
        _ = 1 + (∫ x in Y \ D, W ε x ∂(volume.prod (volume.prod volume))) / J ε := by
          field_simp [ne_of_gt hJ]
  have hJne : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), J ε ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ne_of_gt (hJpos ε hε)
  rw [Asymptotics.isEquivalent_iff_tendsto_one hJne]
  have hIntEq (ε : ℝ) :
      (∫ x in Y, Real.exp (-(a * x.1 ^ 2 + f x.2.1 +
        b * ‖x.2.2‖ ^ 2) / ε) ∂(volume.prod (volume.prod volume))) =
        ∫ x in Y, W ε x ∂(volume.prod (volume.prod volume)) := by
    apply setIntegral_congr_fun hYopen.measurableSet
    intro x hx
    exact henergy ε x
  have hIntEq' :
      (fun ε : ℝ =>
        (∫ x in Y, Real.exp (-(a * x.1 ^ 2 + f x.2.1 +
          b * ‖x.2.2‖ ^ 2) / ε) ∂(volume.prod (volume.prod volume))) / J ε) =ᶠ[
          𝓝[>] (0 : ℝ)]
      (fun ε : ℝ =>
        (∫ x in Y, W ε x ∂(volume.prod (volume.prod volume))) / J ε) := by
    filter_upwards [] with ε
    rw [hIntEq ε]
  exact (Filter.tendsto_congr' hIntEq').mpr hratio

/-- The profile integrals step in the proof of Corollary (cor:ek-power-saddle). The two fixed
power-profile sublevels have their gamma and transverse Gibbs asymptotics. -/
theorem powerProfileIntegrals {d : ℕ} (hd0 : 0 < d) (γ Λ m : ℝ)
    (hγ : 0 < γ) (hΛ : 0 < Λ) (hm : 2 < m)
    (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1))
    (Uperp : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (hUconv : ConvexOn ℝ Set.univ Uperp) (hUnonneg : ∀ y, 0 ≤ Uperp y)
    (hUzero : Uperp 0 = 0) (ρmax : ℝ) (hρmax : 0 < ρmax)
    (hUbounded : Bornology.IsBounded {y | Uperp y < ρmax})
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (hchart : GKEK.DiffChart γ (GKEK.psNormal γ (GKEK.psDir Ψ)) E P
      (γ / (1 + γ ^ 2))) (rstar : ℝ) (hrstar : 0 < rstar) :
    ∃ ρ₀ > 0, ρ₀ ≤ ρmax ∧ ∀ ρ ∈ Set.Ioo 0 ρ₀,
      let g := (GKEK.psProfiles γ Λ m Ψ Uperp E).1
      let G := (GKEK.psProfiles γ Λ m Ψ Uperp E).2
      (fun ε => ∫ s in {s | g s < 4 * rstar}, Real.exp (-g s / ε)) ~[
        𝓝[>] (0 : ℝ)]
        (fun ε => 2 * Real.Gamma (1 + 1 / m) * ε ^ (1 / m) /
          (Λ ^ (1 / m) * (GKEK.psL γ / γ))) ∧
      (fun ε => ∫ y in {y | G y < rstar}, Real.exp (-G y / ε)) ~[
        𝓝[>] (0 : ℝ)]
        (fun ε => (GKEK.psL γ / γ) * Real.sqrt (2 * Real.pi * ε) *
          GKEK.psZtr Uperp ρ ε) := by
  let L : ℝ := GKEK.psL γ
  let α : ℝ := L / γ
  let cLong : ℝ := Λ * α ^ m
  let cTime : ℝ := γ ^ 2 / (2 * L ^ 2)
  have hL : 0 < L := by dsimp [L, GKEK.psL]; positivity
  have hα : 0 < α := by dsimp [α]; exact div_pos hL hγ
  have hcLong : 0 < cLong := by dsimp [cLong]; positivity
  have hcTime : 0 < cTime := by dsimp [cTime]; positivity
  have hrootα : (α ^ m) ^ (1 / m) = α := by
    rw [← Real.rpow_mul hα.le m (1 / m)]
    have hmprod : m * (1 / m) = 1 := by field_simp [ne_of_gt hm]
    rw [hmprod, Real.rpow_one]
  have hroot : cLong ^ (1 / m) = Λ ^ (1 / m) * α := by
    dsimp [cLong]
    rw [Real.mul_rpow hΛ.le (Real.rpow_nonneg hα.le m), hrootα]
  let ρ₀ : ℝ := min ρmax (rstar / 4)
  have hρ₀ : 0 < ρ₀ := by dsimp [ρ₀]; positivity
  have hρ₀max : ρ₀ ≤ ρmax := min_le_left _ _
  refine ⟨ρ₀, hρ₀, hρ₀max, ?_⟩
  intro ρ hρ
  have hρpos : 0 < ρ := hρ.1
  have hρsmall : ρ < rstar / 4 := lt_of_lt_of_le hρ.2 (min_le_right _ _)
  have hρltstar : ρ < rstar := by linarith
  let g : ℝ → ℝ := (GKEK.psProfiles γ Λ m Ψ Uperp E).1
  let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
    (GKEK.psProfiles γ Λ m Ψ Uperp E).2
  constructor
  · have hlong := powerLongitudinalCutoffEquiv
      (c := cLong) (m := m) (r := rstar) hcLong (by linarith [hm]) hrstar
    have hright :
        (fun ε => 2 * Real.Gamma (1 + 1 / m) * ε ^ (1 / m) / cLong ^ (1 / m)) =ᶠ[
          𝓝[>] (0 : ℝ)]
        (fun ε => 2 * Real.Gamma (1 + 1 / m) * ε ^ (1 / m) /
          (Λ ^ (1 / m) * α)) := by
      filter_upwards [] with ε
      rw [hroot]
    have h := hlong.congr_right hright
    simpa [g, cLong, α, L, GKEK.psProfiles] using h
  · have htransport := GKEK.Internal.Examples.Power.powerChartTransport
      hd0 γ hγ Λ m hΛ hm Ψ Uperp E P hchart
    dsimp only at htransport
    rcases htransport with
      ⟨E₀, P₀, hchart₀, hframe₀, hdet₀, Φ₀, hΦ₀, F, hFMP, hEtrans, hPtrans,
        hcoordsMP, hcoords, hparts, hprofile, hstable, hsublevel, hintegral,
        himg, hFintegral, hham⟩
    let V := EuclideanSpace ℝ (Fin (d - 1))
    let coords : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ × (V × V) :=
      fun y =>
        let outer := WithLp.ofLp (Φ₀ (F y))
        let inner := WithLp.ofLp outer.2
        (outer.1, inner)
    change MeasurePreserving coords volume (volume.prod (volume.prod volume)) at hcoordsMP
    change (∀ y, coords y = (inner ℝ (E₀ (F y))
      (GKEK.psTransverse γ (GKEK.psDir Ψ)),
      ((WithLp.ofLp (Ψ.linearIsometryEquiv (E₀ (F y)).q)).2,
        (WithLp.ofLp (Ψ.linearIsometryEquiv (E₀ (F y)).p)).2))) at hcoords
    let Kρ : Set V := {q | Uperp q < ρ}
    let Kstar : Set V := {q | Uperp q < rstar}
    let M : Set (ℝ × (V × V)) := Set.univ ×ˢ (Kstar ×ˢ Set.univ)
    let Ymul : Set (ℝ × (V × V)) := {x |
      cTime * x.1 ^ 2 + Uperp x.2.1 + (1 / 2 : ℝ) * ‖x.2.2‖ ^ 2 < rstar}
    let Ydiv : Set (ℝ × (V × V)) := {x |
      cTime * x.1 ^ 2 + Uperp x.2.1 + ‖x.2.2‖ ^ 2 / 2 < rstar}
    have hYenergy (x : ℝ × (V × V)) :
        cTime * x.1 ^ 2 + Uperp x.2.1 + (1 / 2 : ℝ) * ‖x.2.2‖ ^ 2 =
          cTime * x.1 ^ 2 + Uperp x.2.1 + ‖x.2.2‖ ^ 2 / 2 := by ring
    have hYsets : Ymul = Ydiv := by
      ext x
      simp only [Ymul, Ydiv, Set.mem_ofPred_eq]
      rw [hYenergy]
    have hUcont : Continuous Uperp := by
      rw [← continuousOn_univ]
      exact hUconv.continuousOn isOpen_univ
    have hKρOpen : IsOpen Kρ := by
      change IsOpen (Uperp ⁻¹' Set.Iio ρ)
      exact isOpen_Iio.preimage hUcont
    have hρGibbs (ε : ℝ) (hε : 0 < ε) :
        IntegrableOn (fun q : V => Real.exp (-Uperp q / ε)) Kρ volume ∧
          0 < ∫ q in Kρ, Real.exp (-Uperp q / ε) := by
      by_cases hdOne : d = 1
      · subst d
        have hdim0 : 1 - 1 = 0 := by omega
        have hVsub : Subsingleton V := by
          change Subsingleton (EuclideanSpace ℝ (Fin (1 - 1)))
          rw [hdim0]
          infer_instance
        have hKρeq : Kρ = Set.univ := by
          ext q
          change Uperp q < ρ ↔ True
          rw [hVsub.elim q (0 : V), hUzero]
          simp [hρpos]
        have hzeroVol := GKEK.Internal.Examples.Std.euclideanFinZeroVolume
        have hEval := hzeroVol.2.1
          (fun q : V => Real.exp (-Uperp q / ε))
        constructor
        · rw [hKρeq]
          exact hEval.1.integrableOn
        · rw [hKρeq, setIntegral_univ]
          rw [hEval.2, hUzero]
          simp
      · have hdOne : 1 < d := by omega
        have h := GKEK.Internal.Examples.Power.powerTransverseGibbsDomain
          (d := d) hdOne Uperp hUconv hUnonneg hUzero ρmax hρmax hUbounded
          ρ hρpos (le_of_lt (lt_of_lt_of_le hρ.2 hρ₀max)) ε hε
        simpa [Kρ] using ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
    have hYdivOpen : IsOpen Ydiv := by
      change IsOpen ((fun x : ℝ × (V × V) =>
        cTime * x.1 ^ 2 + Uperp x.2.1 + ‖x.2.2‖ ^ 2 / 2) ⁻¹' Set.Iio rstar)
      exact isOpen_Iio.preimage (by fun_prop)
    have hYmulOpen : IsOpen Ymul := by
      rw [hYsets]
      exact hYdivOpen
    have hGcoord (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
        G y = cTime * (coords y).1 ^ 2 + Uperp (coords y).2.1 +
          ‖(coords y).2.2‖ ^ 2 / 2 := by
      have hGy := (hprofile 0 y).2.1
      change (GKEK.psProfiles γ Λ m Ψ Uperp E).2 y =
        (GKEK.psProfiles γ Λ m Ψ Uperp E₀).2 (F y) at hGy
      rw [show G y = (GKEK.psProfiles γ Λ m Ψ Uperp E).2 y by rfl]
      rw [hGy]
      simp only [GKEK.psProfiles]
      rw [hcoords y]
    have hGsetMeas : MeasurableSet {y | G y < rstar} := by
      rw [hsublevel rstar]
      exact MeasurableSet.preimage hYdivOpen.measurableSet hcoordsMP.measurable
    have hKstarBound : Bornology.IsBounded Kstar := by
      apply powerConvexSublevelBounded Uperp hUconv hUzero
        ρmax hρmax hUbounded rstar hrstar
    have hKstarCompact : IsCompact (closure Kstar) := hKstarBound.isCompact_closure
    have hweightStar (ε : ℝ) : IntegrableOn
        (fun q : V => Real.exp (-Uperp q / ε)) Kstar volume := by
      have hcont : Continuous (fun q : V => Real.exp (-Uperp q / ε)) :=
        Real.continuous_exp.comp (hUcont.neg.div_const ε)
      exact (ContinuousOn.integrableOn_compact hKstarCompact hcont.continuousOn).mono_set
        subset_closure
    have htimeInt (ε : ℝ) (hε : 0 < ε) :
        Integrable (fun t : ℝ => Real.exp (-cTime * t ^ 2 / ε)) volume := by
      have h := powerGaussianIntegrable (V := ℝ) (cTime / ε) (div_pos hcTime hε)
      have hfun : (fun t : ℝ => Real.exp (-cTime * t ^ 2 / ε)) =
          fun t => Real.exp (-(cTime / ε) * ‖t‖ ^ 2) := by
        funext t
        simp only [Real.norm_eq_abs, sq_abs]
        congr 1
        field_simp
      exact h.congr (Filter.Eventually.of_forall fun t =>
        (congrFun hfun t).symm)
    have hpInt (ε : ℝ) (hε : 0 < ε) :
        Integrable (fun p : V => Real.exp (-(1 / 2 : ℝ) * ‖p‖ ^ 2 / ε)) volume := by
      have h := powerGaussianIntegrable (V := V) ((1 / 2 : ℝ) / ε)
        (div_pos (by norm_num) hε)
      have hfun : (fun p : V => Real.exp (-(1 / 2 : ℝ) * ‖p‖ ^ 2 / ε)) =
          fun p => Real.exp (-((1 / 2 : ℝ) / ε) * ‖p‖ ^ 2) := by
        funext p
        congr 1
        field_simp
      exact h.congr (Filter.Eventually.of_forall fun p =>
        (congrFun hfun p).symm)
    have hfactor (ε : ℝ) (x : ℝ × (V × V)) :
        Real.exp (-(cTime * x.1 ^ 2 + Uperp x.2.1 +
          (1 / 2 : ℝ) * ‖x.2.2‖ ^ 2) / ε) =
          Real.exp (-cTime * x.1 ^ 2 / ε) *
            (Real.exp (-Uperp x.2.1 / ε) *
              Real.exp (-(1 / 2 : ℝ) * ‖x.2.2‖ ^ 2 / ε)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp
      ring
    have hYsubsetM : Ymul ⊆ M := by
      intro x hx
      have hU : Uperp x.2.1 < rstar := by
        have ht : 0 ≤ cTime * x.1 ^ 2 := mul_nonneg hcTime.le (sq_nonneg _)
        have hq : 0 ≤ Uperp x.2.1 := hUnonneg _
        have hp : 0 ≤ (1 / 2 : ℝ) * ‖x.2.2‖ ^ 2 :=
          mul_nonneg (by norm_num) (sq_nonneg _)
        dsimp [Ymul] at hx
        linarith
      exact Set.mem_prod.mpr ⟨Set.mem_univ _,
        Set.mem_prod.mpr ⟨hU, Set.mem_univ _⟩⟩
    have hfactorInt (ε : ℝ) (hε : 0 < ε) : IntegrableOn
        (fun x : ℝ × (V × V) => Real.exp (-cTime * x.1 ^ 2 / ε) *
          (Real.exp (-Uperp x.2.1 / ε) *
            Real.exp (-(1 / 2 : ℝ) * ‖x.2.2‖ ^ 2 / ε))) M
        (volume.prod (volume.prod volume)) := by
      exact powerRectIntegrable _ _ _ Set.univ Kstar Set.univ
        (htimeInt ε hε).integrableOn (hweightStar ε) (hpInt ε hε).integrableOn
    have henergyInt (ε : ℝ) (hε : 0 < ε) : IntegrableOn
        (fun x : ℝ × (V × V) => Real.exp (-(cTime * x.1 ^ 2 + Uperp x.2.1 +
          ‖x.2.2‖ ^ 2 / 2) / ε)) Ydiv
        (volume.prod (volume.prod volume)) := by
      rw [← hYsets]
      have hfactorY := (hfactorInt ε hε).mono_set hYsubsetM
      exact hfactorY.congr (Filter.Eventually.of_forall fun x =>
        (by
          calc
            _ = Real.exp (-(cTime * x.1 ^ 2 + Uperp x.2.1 +
                (1 / 2 : ℝ) * ‖x.2.2‖ ^ 2) / ε) := (hfactor ε x).symm
            _ = Real.exp (-(cTime * x.1 ^ 2 + Uperp x.2.1 +
                ‖x.2.2‖ ^ 2 / 2) / ε) :=
              congrArg Real.exp (by ring)))
    have hprofileInt (ε : ℝ) (hε : 0 < ε) :
        (∫ y in {y | G y < rstar}, Real.exp (-G y / ε)) =
          ∫ x in Ydiv, Real.exp (-(cTime * x.1 ^ 2 + Uperp x.2.1 +
            ‖x.2.2‖ ^ 2 / 2) / ε) ∂(volume.prod (volume.prod volume)) := by
      let f : ℝ × (V × V) → ℝ := fun x => Real.exp (-(cTime * x.1 ^ 2 +
        Uperp x.2.1 + ‖x.2.2‖ ^ 2 / 2) / ε)
      have hT := hintegral rstar f (henergyInt ε hε)
      calc
        (∫ y in {y | G y < rstar}, Real.exp (-G y / ε)) =
            ∫ y in {y | G y < rstar}, f (coords y) := by
              apply setIntegral_congr_fun hGsetMeas
              intro y hy
              dsimp [f]
              rw [hGcoord y]
        _ = ∫ x in Ydiv, f x ∂(volume.prod (volume.prod volume)) := hT
        _ = _ := rfl
    have henergyIntEq (ε : ℝ) :
        (∫ x in Ydiv, Real.exp (-(cTime * x.1 ^ 2 + Uperp x.2.1 +
          ‖x.2.2‖ ^ 2 / 2) / ε) ∂(volume.prod (volume.prod volume))) =
        ∫ x in Ymul, Real.exp (-(cTime * x.1 ^ 2 + Uperp x.2.1 +
          (1 / 2 : ℝ) * ‖x.2.2‖ ^ 2) / ε)
          ∂(volume.prod (volume.prod volume)) := by
      rw [hYsets]
      apply setIntegral_congr_fun hYdivOpen.measurableSet
      intro x hx
      exact congrArg Real.exp (by ring)
    have hprod := powerQuadraticProductCutoffEquiv
      (N := d - 1) Uperp hUconv hUnonneg hUzero ρmax hρmax hUbounded
      cTime (1 / 2) rstar hcTime (by norm_num) hrstar ρ hρpos
      (lt_of_lt_of_le hρ.2 hρ₀max) hρsmall hKρOpen
      (fun ε hε => (hρGibbs ε hε).1)
      (fun ε hε => (hρGibbs ε hε).2)
    have hleft : (fun ε : ℝ =>
        ∫ y in {y | G y < rstar}, Real.exp (-G y / ε)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun ε : ℝ => ∫ x in Ymul, Real.exp (-(cTime * x.1 ^ 2 +
          Uperp x.2.1 + (1 / 2 : ℝ) * ‖x.2.2‖ ^ 2) / ε)
          ∂(volume.prod (volume.prod volume))) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [hprofileInt ε hε, henergyIntEq ε]
    have hprod' := hprod.congr_left hleft.symm
    have htime (ε : ℝ) (hε : 0 < ε) :
        (∫ t : ℝ, Real.exp (-cTime * t ^ 2 / ε)) = α *
          Real.sqrt (2 * Real.pi * ε) := by
      have hb : 0 < cTime / ε := div_pos hcTime hε
      have hfun : (fun t : ℝ => Real.exp (-cTime * t ^ 2 / ε)) =
          fun t => Real.exp (-(cTime / ε) * t ^ 2) := by
        funext t
        congr 1
        field_simp
      rw [show (∫ t : ℝ, Real.exp (-cTime * t ^ 2 / ε)) =
        ∫ t : ℝ, Real.exp (-(cTime / ε) * t ^ 2) from
          integral_congr_ae (Filter.Eventually.of_forall fun t => congrFun hfun t)]
      rw [integral_gaussian]
      have harg : Real.pi / (cTime / ε) = α ^ 2 * (2 * Real.pi * ε) := by
        dsimp [cTime, α, L, GKEK.psL]
        field_simp [ne_of_gt hγ, ne_of_gt hε]
      rw [harg, Real.sqrt_mul (sq_nonneg α)]
      rw [Real.sqrt_sq_eq_abs, abs_of_pos hα]
    have hpformula (ε : ℝ) (hε : 0 < ε) :
        (∫ p : V, Real.exp (-(1 / 2 : ℝ) * ‖p‖ ^ 2 / ε)) =
          (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2) := by
      have hb : 0 < ((1 / 2 : ℝ) / ε) := div_pos (by norm_num) hε
      have h := GaussianFourier.integral_rexp_neg_mul_sq_norm
        (V := V) (b := (1 / 2 : ℝ) / ε) hb
      have hfun : (fun p : V => Real.exp (-(1 / 2 : ℝ) * ‖p‖ ^ 2 / ε)) =
          fun p => Real.exp (-((1 / 2 : ℝ) / ε) * ‖p‖ ^ 2) := by
        funext p
        congr 1
        field_simp
      have hIntEq : (∫ p : V, Real.exp (-(1 / 2 : ℝ) * ‖p‖ ^ 2 / ε)) =
          ∫ p : V, Real.exp (-((1 / 2 : ℝ) / ε) * ‖p‖ ^ 2) :=
        integral_congr_ae (Filter.Eventually.of_forall fun p => congrFun hfun p)
      have hdim : (Module.finrank ℝ V : ℝ) = (d : ℝ) - 1 := by
        dsimp [V]
        rw [finrank_euclideanSpace_fin, Nat.cast_sub hd0]
        norm_num
      have harg : Real.pi / ((1 / 2 : ℝ) / ε) = 2 * Real.pi * ε := by
        field_simp [ne_of_gt hε]
      calc
        (∫ p : V, Real.exp (-(1 / 2 : ℝ) * ‖p‖ ^ 2 / ε)) =
            ∫ p : V, Real.exp (-((1 / 2 : ℝ) / ε) * ‖p‖ ^ 2) := hIntEq
        _ = (Real.pi / ((1 / 2 : ℝ) / ε)) ^ ((Module.finrank ℝ V : ℝ) / 2) := h
        _ = (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2) := by rw [harg, hdim]
    have hright : (fun ε : ℝ =>
        (∫ t : ℝ, Real.exp (-cTime * t ^ 2 / ε)) *
          (∫ q in {q | Uperp q < ρ}, Real.exp (-Uperp q / ε)) *
          (∫ p : V, Real.exp (-(1 / 2 : ℝ) * ‖p‖ ^ 2 / ε))) =ᶠ[
            𝓝[>] (0 : ℝ)]
        (fun ε : ℝ => α * Real.sqrt (2 * Real.pi * ε) *
          GKEK.psZtr Uperp ρ ε) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [htime ε hε, hpformula ε hε, GKEK.psZtr]
      ring
    exact hprod'.congr_right hright

end GKEK.Internal.Examples.Power

end
