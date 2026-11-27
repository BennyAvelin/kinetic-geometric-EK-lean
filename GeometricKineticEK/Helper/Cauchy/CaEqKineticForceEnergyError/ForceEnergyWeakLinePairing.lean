/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.MomentumSobolev
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder

/-!
# Weak line pairing for the kinetic force energy estimate
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal ContDiff

-- Local instances are given unique explicit names.
set_option linter.style.haveILetI false

namespace GKEK.Internal.Cauchy

/-- A step in the proof of equation (ca:eq:kinetic-force-energy-error); the compactly supported
weak-line integration-by-parts identity used. -/
theorem forceEnergyWeakLinePairing
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (D : TopologicalSpace.Opens E) (K : Set E) (hK : IsCompact K)
    (hKD : K ⊆ D) (v : E)
    (a a' f f' : E → ℝ)
    (ha : TauCeti.HasWeakLineDerivOn μ D a a' v)
    (hf : TauCeti.HasWeakLineDerivOn μ D f f' v)
    (ha₂ : LocallyMemLpOn μ D a) (ha'₂ : LocallyMemLpOn μ D a')
    (hf₂ : LocallyMemLpOn μ D f) (hf'₂ : LocallyMemLpOn μ D f')
    (haK : tsupport a ⊆ K) (ha'K : tsupport a' ⊆ K) :
    ∫ x in K, a x * f' x ∂μ = -∫ x in K, f x * a' x ∂μ := by
  let H : E → ℝ := fun x => a' x * f x + a x * f' x
  letI instCauchyForceEnergyWeakLinePairingLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) :=
    ⟨by norm_num⟩
  have hprod : TauCeti.HasWeakLineDerivOn μ D (fun x => a x * f x) H v := by
    dsimp only [H]
    simpa only [ContinuousLinearMap.mul_apply'] using
      ha.bilin_of_memLp (ContinuousLinearMap.mul ℝ ℝ)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        (by rw [ENNReal.inv_two_add_inv_two])
        (by rw [ENNReal.inv_two_add_inv_two])
        (by rw [ENNReal.inv_two_add_inv_two])
        hf ha₂ ha'₂ hf₂ hf'₂
  obtain ⟨ψ, hψ, -, hψone, hψc, hψD⟩ :=
    hK.exists_contDiff_cutoff_eventuallyEq_one D.isOpen hKD
  have hψK : ∀ x ∈ K, ψ x = 1 := by
    intro x hx
    exact mem_of_mem_nhds (hψone x hx)
  have hline : ∀ x ∈ K, lineDeriv ℝ ψ x v = 0 := by
    intro x hx
    change deriv (fun t : ℝ => ψ (x + t • v)) 0 = 0
    have heqbase : (fun y : E => ψ y) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [hψone x hx] with y hy
      exact hy
    have hcontAt : ContinuousAt (fun t : ℝ => x + t • v) 0 := by fun_prop
    have hcont : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
      simpa only [zero_smul, add_zero] using hcontAt.tendsto
    have heq : (fun t : ℝ => ψ (x + t • v)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : ℝ) :=
      heqbase.comp_tendsto hcont
    rw [heq.deriv_eq]
    simp
  have ha0 : ∀ x ∉ K, a x = 0 := by
    intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun hxs => hx (haK hxs))
  have ha'0 : ∀ x ∉ K, a' x = 0 := by
    intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun hxs => hx (ha'K hxs))
  have hleft : (fun x => lineDeriv ℝ ψ x v * (a x * f x)) =ᵐ[μ] fun _ => (0 : ℝ) := by
    filter_upwards with x
    by_cases hx : x ∈ K
    · simp [hline x hx]
    · simp [ha0 x hx]
  have hright : (fun x => ψ x * H x) =ᵐ[μ] K.indicator H := by
    filter_upwards with x
    by_cases hx : x ∈ K
    · simp [hx, hψK x hx]
    · simp [hx, H, ha0 x hx, ha'0 x hx]
  have htest := (TauCeti.hasWeakLineDerivOn_iff
      hprod.locallyIntegrableOn hprod.locallyIntegrableOn_deriv).mp hprod
      ψ hψ hψc hψD
  have htest' :
      ∫ x, lineDeriv ℝ ψ x v * (a x * f x) ∂μ =
        -∫ x, ψ x * H x ∂μ := by
    simpa only [smul_eq_mul] using htest
  have hrightIntegral : ∫ x, ψ x * H x ∂μ = ∫ x in K, H x ∂μ := by
    calc
      ∫ x, ψ x * H x ∂μ = ∫ x, K.indicator H x ∂μ := integral_congr_ae hright
      _ = ∫ x in K, H x ∂μ := integral_indicator hK.measurableSet
  have hHintegral : ∫ x in K, H x ∂μ = 0 := by
    have hzero : ∫ x, lineDeriv ℝ ψ x v * (a x * f x) ∂μ = 0 := by
      rw [integral_congr_ae hleft]
      simp
    rw [hzero, hrightIntegral] at htest'
    linarith
  letI instCauchyForceEnergyWeakLinePairingFiniteMeasure : IsFiniteMeasure (μ.restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hterm₁Lp : MemLp (fun x => a' x * f x) 1 (μ.restrict K) :=
    (ha'₂ K hK hKD).mul (hf₂ K hK hKD) (hpqr := by
      refine ⟨?_⟩
      rw [ENNReal.inv_two_add_inv_two]
      simp)
  have hterm₂Lp : MemLp (fun x => a x * f' x) 1 (μ.restrict K) :=
    (ha₂ K hK hKD).mul (hf'₂ K hK hKD) (hpqr := by
      refine ⟨?_⟩
      rw [ENNReal.inv_two_add_inv_two]
      simp)
  have hterm₁ : Integrable (fun x => a' x * f x) (μ.restrict K) :=
    hterm₁Lp.integrable (by norm_num)
  have hterm₂ : Integrable (fun x => a x * f' x) (μ.restrict K) :=
    hterm₂Lp.integrable (by norm_num)
  have hsplit :
      ∫ x in K, H x ∂μ =
        ∫ x in K, a' x * f x ∂μ + ∫ x in K, a x * f' x ∂μ := by
    simp only [H]
    exact integral_add hterm₁ hterm₂
  rw [hsplit] at hHintegral
  have hcomm :
      ∫ x in K, a' x * f x ∂μ = ∫ x in K, f x * a' x ∂μ := by
    apply integral_congr_ae
    filter_upwards with x
    ring
  rw [hcomm] at hHintegral
  linarith

end GKEK.Internal.Cauchy
