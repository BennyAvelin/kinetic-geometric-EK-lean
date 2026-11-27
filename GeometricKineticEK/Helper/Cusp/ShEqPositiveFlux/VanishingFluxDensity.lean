/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.ShLemComparisonZeroExtension

/-! # Vanishing of the positive flux density -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cusp

private noncomputable def cuspPositiveFluxVanishingTest (a b : ℝ) : ℝ → ℝ :=
  fun t => cuspZeroExtensionTruncation a t * (1 - Real.smoothTransition (t - b))

private theorem cuspPositiveFluxVanishingTest_smooth (a b : ℝ) :
    ContDiff ℝ ∞ (cuspPositiveFluxVanishingTest a b) := by
  have hcut : ContDiff ℝ ∞ (fun t : ℝ => 1 - Real.smoothTransition (t - b)) := by
    exact contDiff_const.sub <| Real.smoothTransition.contDiff.comp
      (contDiff_id.sub contDiff_const)
  exact (cuspZeroExtensionTruncation_properties a).1.mul hcut

private theorem cuspPositiveFluxVanishingTest_nonneg (a b t : ℝ) :
    0 ≤ cuspPositiveFluxVanishingTest a b t := by
  have htrunc : 0 ≤ cuspZeroExtensionTruncation a t := by
    by_cases ht : t ≤ a
    · rw [(cuspZeroExtensionTruncation_properties a).2.2.2.1 t ht]
    · have hmono := (cuspZeroExtensionTruncation_properties a).2.2.1
        (by simp : a ∈ (Set.univ : Set ℝ)) (by simp : t ∈ (Set.univ : Set ℝ))
        (le_of_not_ge ht)
      rw [(cuspZeroExtensionTruncation_properties a).2.2.2.1 a le_rfl] at hmono
      exact hmono
  have hcut : 0 ≤ 1 - Real.smoothTransition (t - b) := by
    linarith [Real.smoothTransition.le_one (t - b)]
  exact mul_nonneg htrunc hcut

private theorem cuspPositiveFluxVanishingTest_support (a b : ℝ) :
    tsupport (cuspPositiveFluxVanishingTest a b) ⊆ Icc a (b + 1) := by
  have hleft : tsupport (cuspPositiveFluxVanishingTest a b) ⊆ Ici a := by
    intro t ht
    by_contra hta
    have hta : t < a := lt_of_not_ge hta
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) ht
    filter_upwards [Iio_mem_nhds hta] with r hr
    simp [cuspPositiveFluxVanishingTest,
      (cuspZeroExtensionTruncation_properties a).2.2.2.1 r hr.le]
  have hright : tsupport (cuspPositiveFluxVanishingTest a b) ⊆ Iic (b + 1) := by
    intro t ht
    by_contra htb
    have htb : b + 1 < t := lt_of_not_ge htb
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) ht
    filter_upwards [Ioi_mem_nhds htb] with r hr
    change b + 1 < r at hr
    have hone : Real.smoothTransition (r - b) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    simp [cuspPositiveFluxVanishingTest, hone]
  intro t ht
  exact ⟨hleft ht, hright ht⟩

private theorem cuspPositiveFluxVanishingTest_compactSupport (a b : ℝ) :
    HasCompactSupport (cuspPositiveFluxVanishingTest a b) := by
  change IsCompact (tsupport (cuspPositiveFluxVanishingTest a b))
  exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (cuspPositiveFluxVanishingTest_support a b)

private theorem cuspPositiveFluxVanishingTest_support_above (ζ a b : ℝ) (hζa : ζ < a) :
    tsupport (cuspPositiveFluxVanishingTest a b) ⊆ Ioi ζ := by
  intro t ht
  exact lt_of_lt_of_le hζa (cuspPositiveFluxVanishingTest_support a b ht).1

private theorem cuspPositiveFluxVanishingTest_deriv (a b t : ℝ) (ht : t < b) :
    HasDerivAt (cuspPositiveFluxVanishingTest a b)
      (Real.smoothTransition (t - a)) t := by
  have heq : cuspPositiveFluxVanishingTest a b =ᶠ[𝓝 t]
      cuspZeroExtensionTruncation a := by
    filter_upwards [Iio_mem_nhds ht] with r hr
    simp [cuspPositiveFluxVanishingTest,
      Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hr.le)]
  have hg : Continuous (fun r : ℝ => Real.smoothTransition (r - a)) :=
    Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const)
  have htrunc : HasDerivAt (cuspZeroExtensionTruncation a)
      (Real.smoothTransition (t - a)) t := by
    change HasDerivAt (fun r => ∫ s in a..r, Real.smoothTransition (s - a)) _ _
    exact intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable a t)
      (hg.aestronglyMeasurable.stronglyMeasurableAtFilter)
      (hg.continuousAt)
  exact htrunc.congr_of_eventuallyEq heq

/-- A step in the proof of equation (sh:eq:positive-flux); positive flux density vanishes below the
zero collar. -/
theorem cuspPositiveFluxDensityZero {d : ℕ} (ζ b : ℝ) (s F S : Phase d → ℝ)
    (hs : Continuous s) (hFcont : ContinuousOn F {x | ζ < s x})
    (hFnn : ∀ x, ζ < s x → 0 ≤ F x)
    (hFcollar : ∀ x, ζ < s x → b ≤ s x → F x = 0)
    (hSnn : ∀ᵐ x ∂(volume.restrict {x | ζ < s x}), 0 ≤ S x)
    (hpair : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioi ζ →
      IntegrableOn (fun x => F x * deriv ψ (s x)) {x | ζ < s x} volume ∧
      IntegrableOn (fun x => S x * ψ (s x)) {x | ζ < s x} volume ∧
      (∫ x in {x | ζ < s x}, F x * deriv ψ (s x) ∂volume) =
        -(∫ x in {x | ζ < s x}, S x * ψ (s x) ∂volume)) :
    ∀ x, ζ < s x → s x < b → F x = 0 := by
  intro x hxζ hxb
  let a : ℝ := (ζ + s x) / 2
  have hζa : ζ < a := by dsimp [a]; linarith
  have hax : a < s x := by dsimp [a]; linarith
  let ψ := cuspPositiveFluxVanishingTest a b
  have hψsmooth : ContDiff ℝ ∞ ψ := cuspPositiveFluxVanishingTest_smooth a b
  have hψcompact : HasCompactSupport ψ :=
    cuspPositiveFluxVanishingTest_compactSupport a b
  have hψsupport : tsupport ψ ⊆ Ioi ζ :=
    cuspPositiveFluxVanishingTest_support_above ζ a b hζa
  have hpair' := hpair ψ hψsmooth hψcompact hψsupport
  have hfirstInt : IntegrableOn (fun y => F y * deriv ψ (s y))
      {y | ζ < s y} volume := hpair'.1
  have hsecondInt : IntegrableOn (fun y => S y * ψ (s y))
      {y | ζ < s y} volume := hpair'.2.1
  have hDopen : IsOpen {y : Phase d | ζ < s y} := isOpen_lt continuous_const hs
  have hfirstNonneg : ∀ᵐ y ∂(volume.restrict {y | ζ < s y}),
      0 ≤ F y * deriv ψ (s y) := by
    filter_upwards [ae_restrict_mem hDopen.measurableSet] with y hy
    by_cases hyb : b ≤ s y
    · rw [hFcollar y hy hyb, zero_mul]
    · have hderiv : deriv ψ (s y) = Real.smoothTransition (s y - a) := by
        exact (cuspPositiveFluxVanishingTest_deriv a b (s y) (lt_of_not_ge hyb)).deriv
      rw [hderiv]
      exact mul_nonneg (hFnn y hy) (Real.smoothTransition.nonneg _)
  have hsecondNonneg : ∀ᵐ y ∂(volume.restrict {y | ζ < s y}),
      0 ≤ S y * ψ (s y) := by
    filter_upwards [hSnn] with y hSy
    exact mul_nonneg hSy (cuspPositiveFluxVanishingTest_nonneg a b (s y))
  have hfirstIntegralNonneg := integral_nonneg_of_ae hfirstNonneg
  have hsecondIntegralNonneg := integral_nonneg_of_ae hsecondNonneg
  have hpairing := hpair'.2.2
  have hfirstIntegralZero :
      (∫ y in {y | ζ < s y}, F y * deriv ψ (s y) ∂volume) = 0 := by
    linarith
  have hfirstZeroAE :=
    (integral_eq_zero_iff_of_nonneg_ae hfirstNonneg hfirstInt).mp hfirstIntegralZero
  have hproductCont : ContinuousOn (fun y => F y * deriv ψ (s y))
      {y | ζ < s y} := by
    apply hFcont.mul
    exact (hψsmooth.continuous_deriv (by norm_num)).comp_continuousOn hs.continuousOn
  have hproductZero := MeasureTheory.Measure.eqOn_open_of_ae_eq hfirstZeroAE
    hDopen hproductCont continuousOn_const
  have hpointZero := hproductZero hxζ
  have hderivPos : 0 < deriv ψ (s x) := by
    rw [(cuspPositiveFluxVanishingTest_deriv a b (s x) hxb).deriv]
    exact Real.smoothTransition.pos_of_pos (sub_pos.mpr hax)
  rcases mul_eq_zero.mp hpointZero with hFx | hderivZero
  · exact hFx
  · linarith

end GKEK.Internal.Cusp
