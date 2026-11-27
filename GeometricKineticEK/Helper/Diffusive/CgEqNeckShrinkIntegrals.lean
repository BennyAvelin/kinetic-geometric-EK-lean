/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Helper.Diffusive.CgEqProfileIntegrals

/-! # Gibbs profile integrals at a smaller fixed scale -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open MeasureTheory Filter
open scoped Topology

private theorem neckShrinkProfileRatio {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} (f : E → ℝ) (R r : ℝ) (hR : 0 < R) (hr : 0 < r) (hrR : r < R)
    (hfconv : ConvexOn ℝ Set.univ f) (hfzero : f 0 = 0)
    (hKmeasureFinite : μ {x | f x < R} < ⊤)
    (hOpenPos : ∀ U : Set E, IsOpen U → U.Nonempty → 0 < μ U)
    (hInt : ∀ ε, 0 < ε → IntegrableOn (fun x => Real.exp (-f x / ε))
      {x | f x < R} μ) :
    Tendsto (fun ε : ℝ =>
      (∫ x in {x | f x < r}, Real.exp (-f x / ε) ∂μ) /
        (∫ x in {x | f x < R}, Real.exp (-f x / ε) ∂μ))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let K : Set E := {x | f x < R}
  let S : Set E := {x | f x < r}
  let V : Set E := {x | f x < r / 2}
  let F : ℝ → E → ℝ := fun ε x => Real.exp (-f x / ε)
  let c : ℝ := μ.real K / μ.real V
  let decay : ℝ → ℝ := fun ε => c * Real.exp (-(r / 2) * ε⁻¹)
  have hfcont : Continuous f := continuousOn_univ.mp (hfconv.continuousOn isOpen_univ)
  have hKopen : IsOpen K := by
    dsimp [K]
    exact hfcont.isOpen_preimage _ isOpen_Iio
  have hSopen : IsOpen S := by
    dsimp [S]
    exact hfcont.isOpen_preimage _ isOpen_Iio
  have hVopen : IsOpen V := by
    dsimp [V]
    exact hfcont.isOpen_preimage _ isOpen_Iio
  have hKzero : (0 : E) ∈ K := by
    simp only [K, Set.mem_ofPred_eq]
    rw [hfzero]
    exact hR
  have hVzero : (0 : E) ∈ V := by
    simp only [V, Set.mem_ofPred_eq]
    rw [hfzero]
    linarith
  have hKnonempty : K.Nonempty := ⟨0, hKzero⟩
  have hVnonempty : V.Nonempty := ⟨0, hVzero⟩
  have hKpos : 0 < μ K := hOpenPos K hKopen hKnonempty
  have hVpos : 0 < μ V := hOpenPos V hVopen hVnonempty
  have hSK : S ⊆ K := fun x hx => lt_trans hx hrR
  have hVK : V ⊆ K := by
    intro x hx
    change f x < r / 2 at hx
    exact lt_trans hx (by linarith [hrR])
  have hVS : V ⊆ S := by
    intro x hx
    change f x < r / 2 at hx
    exact lt_trans hx (by linarith [hr])
  have hKfinite : μ K < ⊤ := by simpa [K] using hKmeasureFinite
  have hVfinite : μ V < ⊤ := lt_of_le_of_lt (measure_mono hVK) hKfinite
  have hVmasspos : 0 < μ.real V := ENNReal.toReal_pos hVpos.ne' hVfinite.ne
  have hdecay : Tendsto decay (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hr2 : 0 < r / 2 := by linarith
    have hpos : Tendsto (fun ε : ℝ => (r / 2) * ε⁻¹)
        (𝓝[>] (0 : ℝ)) atTop :=
      (tendsto_const_mul_atTop_of_pos hr2).mpr tendsto_inv_nhdsGT_zero
    have harg : Tendsto (fun ε : ℝ => -((r / 2) * ε⁻¹))
        (𝓝[>] (0 : ℝ)) atBot := tendsto_neg_atTop_atBot.comp hpos
    have hexp : Tendsto (fun ε : ℝ => Real.exp (-((r / 2) * ε⁻¹)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := Real.tendsto_exp_atBot.comp harg
    simpa [decay] using hexp.const_mul c
  have hratioBounds : ∀ ε, 0 < ε →
      1 - decay ε ≤
        (∫ x in S, F ε x ∂μ) / (∫ x in K, F ε x ∂μ) ∧
      (∫ x in S, F ε x ∂μ) / (∫ x in K, F ε x ∂μ) ≤ 1 := by
    intro ε hε
    have hIntK : IntegrableOn (F ε) K μ := by
      simpa [F, K] using hInt ε hε
    have hFnonneg : 0 ≤ᵐ[μ.restrict K] F ε := by
      filter_upwards with x
      exact Real.exp_nonneg _
    have hFsupport : Function.support (F ε) = Set.univ := by
      ext x
      simp [F, Function.mem_support]
    have hZpos : 0 < ∫ x in K, F ε x ∂μ := by
      apply (setIntegral_pos_iff_support_of_nonneg_ae hFnonneg hIntK).2
      simpa [hFsupport] using hKpos
    have hratioUpper :
        (∫ x in S, F ε x ∂μ) / (∫ x in K, F ε x ∂μ) ≤ 1 := by
      apply (div_le_iff₀ hZpos).2
      have hmono := setIntegral_mono_set (s := S) (t := K) hIntK hFnonneg
        (Filter.Eventually.of_forall fun x hx => hSK hx)
      simpa only [one_mul] using hmono
    let D : Set E := K \ S
    have hDK : D ⊆ K := fun _ hx => hx.1
    have hDmeas : MeasurableSet D := hKopen.measurableSet.diff hSopen.measurableSet
    have hDfinite : μ D < ⊤ := lt_of_le_of_lt (measure_mono hDK) hKfinite
    have hIntD : IntegrableOn (F ε) D μ := hIntK.mono_set hDK
    have hIntV : IntegrableOn (F ε) V μ := hIntK.mono_set hVK
    have hVlower :
        Real.exp (-(r / 2) / ε) * μ.real V ≤ ∫ x in V, F ε x ∂μ := by
      apply setIntegral_ge_of_const_le_real (s := V) (μ := μ) (f := F ε)
        (c := Real.exp (-(r / 2) / ε)) hVopen.measurableSet hVfinite.ne
        (fun x hx => ?_) hIntV
      have hx' : f x < r / 2 := by simpa [V] using hx
      have harg : -(r / 2) / ε ≤ -f x / ε := by
        apply (div_le_div_iff_of_pos_right hε).2
        linarith
      exact Real.exp_le_exp.mpr harg
    have hVleK : ∫ x in V, F ε x ∂μ ≤ ∫ x in K, F ε x ∂μ :=
      setIntegral_mono_set (s := V) (t := K) hIntK hFnonneg
        (Filter.Eventually.of_forall fun x hx => hVK hx)
    have hZlower :
        μ.real V * Real.exp (-(r / 2) / ε) ≤ ∫ x in K, F ε x ∂μ := by
      calc
        μ.real V * Real.exp (-(r / 2) / ε) =
            Real.exp (-(r / 2) / ε) * μ.real V := mul_comm _ _
        _ ≤ ∫ x in V, F ε x ∂μ := hVlower
        _ ≤ ∫ x in K, F ε x ∂μ := hVleK
    have hDupper :
        (∫ x in D, F ε x ∂μ) ≤ μ.real K * Real.exp (-r / ε) := by
      calc
        (∫ x in D, F ε x ∂μ) ≤
            ∫ x in D, (fun _ : E => Real.exp (-r / ε)) x ∂μ := by
          apply setIntegral_mono_on hIntD (integrableOn_const hDfinite.ne) hDmeas
          intro x hx
          have hxS : ¬ f x < r := fun hx' => hx.2 (by simpa [S] using hx')
          have harg : -f x / ε ≤ -r / ε := by
            apply (div_le_div_iff_of_pos_right hε).2
            linarith [le_of_not_gt hxS]
          exact Real.exp_le_exp.mpr harg
        _ = μ.real D * Real.exp (-r / ε) := by
          rw [setIntegral_const, smul_eq_mul]
        _ ≤ μ.real K * Real.exp (-r / ε) := by
          exact mul_le_mul_of_nonneg_right (measureReal_mono hDK hKfinite.ne)
            (Real.exp_nonneg _)
    have hExpSplit : Real.exp (-r / ε) =
        Real.exp (-(r / 2) / ε) * Real.exp (-(r / 2) / ε) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [ne_of_gt hε]
      ring
    have hHalfExp : Real.exp (-(r / 2) / ε) = Real.exp (-(r / 2) * ε⁻¹) := by
      congr 1
    have hdecayCoeff : decay ε = c * Real.exp (-(r / 2) / ε) := by
      dsimp [decay, c]
      rw [hHalfExp]
    have hidentity :
        μ.real K * Real.exp (-r / ε) =
          decay ε * (μ.real V * Real.exp (-(r / 2) / ε)) := by
      calc
        μ.real K * Real.exp (-r / ε) =
            μ.real K * (Real.exp (-(r / 2) / ε) * Real.exp (-(r / 2) / ε)) := by
          rw [hExpSplit]
        _ = (μ.real K / μ.real V * Real.exp (-(r / 2) / ε)) *
              (μ.real V * Real.exp (-(r / 2) / ε)) := by
          field_simp [ne_of_gt hVmasspos]
        _ = decay ε * (μ.real V * Real.exp (-(r / 2) / ε)) := by
          rw [hdecayCoeff]
    have hcmul : 0 ≤ decay ε := mul_nonneg
      (div_nonneg measureReal_nonneg (le_of_lt hVmasspos))
      (Real.exp_nonneg _)
    have hratioTail :
        (∫ x in D, F ε x ∂μ) / (∫ x in K, F ε x ∂μ) ≤ decay ε := by
      apply (div_le_iff₀ hZpos).2
      calc
        (∫ x in D, F ε x ∂μ) ≤ μ.real K * Real.exp (-r / ε) := hDupper
        _ = decay ε * (μ.real V * Real.exp (-(r / 2) / ε)) := hidentity
        _ ≤ decay ε * (∫ x in K, F ε x ∂μ) := mul_le_mul_of_nonneg_left hZlower hcmul
    have hsplit :
        ∫ x in K, F ε x ∂μ = (∫ x in S, F ε x ∂μ) + (∫ x in D, F ε x ∂μ) := by
      have hsum := integral_add_compl (μ := μ.restrict K) hSopen.measurableSet
        hIntK.integrable
      have hleft :
          (∫ x in S, F ε x ∂(μ.restrict K)) = ∫ x in S, F ε x ∂μ := by
        rw [Measure.restrict_restrict hSopen.measurableSet, Set.inter_comm,
          Set.inter_eq_right.mpr hSK]
      have hright :
          (∫ x in Sᶜ, F ε x ∂(μ.restrict K)) = ∫ x in D, F ε x ∂μ := by
        rw [Measure.restrict_restrict (hSopen.measurableSet.compl), Set.inter_comm]
        have hsets : K ∩ Sᶜ = D := by
          ext x
          simp [D]
        rw [hsets]
      simpa [hleft, hright] using hsum.symm
    have hratioLower :
        1 - (∫ x in D, F ε x ∂μ) / (∫ x in K, F ε x ∂μ) =
          (∫ x in S, F ε x ∂μ) / (∫ x in K, F ε x ∂μ) := by
      have hsumPos : 0 < (∫ x in S, F ε x ∂μ) + (∫ x in D, F ε x ∂μ) := by
        rw [← hsplit]
        exact hZpos
      rw [hsplit]
      field_simp [ne_of_gt hsumPos]
      ring
    constructor
    · rw [← hratioLower]
      linarith
    · exact hratioUpper
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    have hsmall : 0 < 1 - b := sub_pos.mpr hb
    filter_upwards [hdecay.eventually (Iio_mem_nhds hsmall), self_mem_nhdsWithin]
      with ε hεdecay hε
    have hbound := hratioBounds ε hε
    linarith
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hbound := hratioBounds ε hε
    exact lt_of_le_of_lt hbound.2 hb

/-- Equation (cg:eq:neck-shrink-integrals). At every fixed smaller scale, the longitudinal and
transverse Gibbs profile masses on the reduced sublevels have the same leading mass as on the
original sublevels. -/
theorem neckShrinkIntegrals {m : ℕ} (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin m) → ℝ) (r0 rstar rtilde : ℝ)
    (hrstar : 0 < rstar) (h4r : 4 * rstar < r0)
    (hrt : 0 < rtilde ∧ rtilde < rstar)
    (hgconv : ConvexOn ℝ Set.univ g) (hGconv : ConvexOn ℝ Set.univ G)
    (hgnonneg : ∀ s, 0 ≤ g s) (hGnonneg : ∀ y, 0 ≤ G y)
    (hgzero : g 0 = 0) (hGzero : G 0 = 0)
    (hgbounded : Bornology.IsBounded {s | g s < r0})
    (hGBounded : Bornology.IsBounded {y | G y < r0}) :
    Tendsto (fun ε : ℝ =>
      (∫ s in {s | g s < 4 * rtilde}, Real.exp (-g s / ε)) /
        (∫ s in {s | g s < 4 * rstar}, Real.exp (-g s / ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
    Tendsto (fun ε : ℝ =>
      (∫ y in {y | G y < rtilde}, Real.exp (-G y / ε)) /
        (∫ y in {y | G y < rstar}, Real.exp (-G y / ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hLongBounded : Bornology.IsBounded {s : ℝ | g s < 4 * rstar} :=
    hgbounded.subset fun s hs => lt_trans hs h4r
  have hTransBounded : Bornology.IsBounded {y | G y < rstar} :=
    hGBounded.subset fun y hy => by
      change G y < rstar at hy
      exact lt_trans hy (by linarith [h4r, hrstar])
  have hLongInt : ∀ ε, 0 < ε →
      IntegrableOn (fun s : ℝ => Real.exp (-g s / ε))
        {s | g s < 4 * rstar} volume := by
    intro ε hε
    exact (profileIntegrals g (4 * rstar) ε hε (by positivity) hgconv hgnonneg
      hgzero hLongBounded {s | g s < 4 * rstar} rfl).2
  have hTransInt : ∀ ε, 0 < ε →
      IntegrableOn (fun y => Real.exp (-G y / ε))
        {y | G y < rstar} volume := by
    intro ε hε
    have hGcont : Continuous G := continuousOn_univ.mp (hGconv.continuousOn isOpen_univ)
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin m) => Real.exp (-G y / ε)) := by
      fun_prop
    have hmeas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin m) =>
        Real.exp (-G y / ε)) (volume.restrict {y | G y < rstar}) :=
      hcont.aestronglyMeasurable
    have hbound : ∀ᵐ y ∂(volume.restrict {y | G y < rstar}),
        ‖Real.exp (-G y / ε)‖ ≤ 1 := by
      filter_upwards with y
      have harg : -G y / ε ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hGnonneg y)) hε.le
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using
        (Real.exp_le_one_iff.mpr harg)
    exact IntegrableOn.of_bound hTransBounded.measure_lt_top hmeas 1 hbound
  constructor
  · have hRpos : 0 < 4 * rstar := mul_pos (by norm_num) hrstar
    have hrpos : 0 < 4 * rtilde := mul_pos (by norm_num) hrt.1
    have hsmall : 4 * rtilde < 4 * rstar := mul_lt_mul_of_pos_left hrt.2 (by norm_num)
    have hOpenPos : ∀ S : Set ℝ, IsOpen S → S.Nonempty → 0 < volume S :=
      fun S hS hne => hS.measure_pos volume hne
    exact neckShrinkProfileRatio (μ := volume) g (4 * rstar) (4 * rtilde) hRpos hrpos hsmall
      hgconv hgzero hLongBounded.measure_lt_top hOpenPos hLongInt
  · have hOpenPos : ∀ S : Set (EuclideanSpace ℝ (Fin m)), IsOpen S →
        S.Nonempty → 0 < volume S := fun S hS hne => hS.measure_pos volume hne
    exact neckShrinkProfileRatio (μ := volume) G rstar rtilde hrstar hrt.1 hrt.2 hGconv
      hGzero hTransBounded.measure_lt_top hOpenPos hTransInt

end GKEK.Internal.Diffusive
