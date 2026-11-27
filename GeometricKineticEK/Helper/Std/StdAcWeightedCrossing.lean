/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Basic

import Mathlib.Analysis.ConstantSpeed
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.Analysis.InnerProductSpace.NormDet

/-!
# Weighted crossing by an absolutely continuous scalar path
-/

@[expose] public noncomputable section

-- Local instances are named explicitly; the style linter otherwise recommends anonymous ones.
set_option linter.style.haveILetI false

open MeasureTheory Set
open scoped Topology

private def acCrossingLength (s : ℝ → ℝ) (a t : ℝ) : ℝ :=
  ∫ x in a..t, |deriv s x|

private theorem acCrossingLength_sub_le_of_le {a b : ℝ} (hab : a ≤ b) (s : ℝ → ℝ)
    (hs : AbsolutelyContinuousOnInterval s a b) {t u : ℝ} (htu : t ≤ u)
    (ht : t ∈ Icc a b) (hu : u ∈ Icc a b) :
    |s t - s u| ≤ acCrossingLength s a u - acCrossingLength s a t := by
  have hint : IntervalIntegrable (fun x ↦ |deriv s x|) volume a b :=
    hs.intervalIntegrable_deriv.abs
  have hsub {x y : ℝ} (hxy : x ≤ y) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
      |s x - s y| ≤ ∫ z in x..y, |deriv s z| := by
    have hsxy : AbsolutelyContinuousOnInterval s x y := by
      apply hs.mono
      rw [uIcc_of_le hxy, uIcc_of_le hab]
      exact Icc_subset_Icc hx.1 hy.2
    have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ s x) x y :=
      (LipschitzWith.const (s x)).lipschitzOnWith.absolutelyContinuousOnInterval
    have hdist := hsxy.norm_sub_le_integral_norm_deriv_sub hconst rfl (right_mem_Icc.mpr hxy)
    simp only [Real.norm_eq_abs, deriv_const, sub_zero] at hdist
    rw [abs_sub_comm]
    exact hdist
  have hF : acCrossingLength s a u - acCrossingLength s a t =
      ∫ x in t..u, |deriv s x| := by
    dsimp [acCrossingLength]
    exact intervalIntegral.integral_interval_sub_left
      (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hab]; exact hu)))
      (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hab]; exact ht)))
  calc
    |s t - s u| ≤ ∫ x in t..u, |deriv s x| := hsub htu ht hu
    _ = acCrossingLength s a u - acCrossingLength s a t := hF.symm

private theorem acCrossingLength_abs_sub_le {a b : ℝ} (hab : a ≤ b) (s : ℝ → ℝ)
    (hs : AbsolutelyContinuousOnInterval s a b) {t u : ℝ}
    (ht : t ∈ Icc a b) (hu : u ∈ Icc a b) :
    |s t - s u| ≤ |acCrossingLength s a t - acCrossingLength s a u| := by
  rcases le_total t u with h | h
  · have hle := acCrossingLength_sub_le_of_le hab s hs h ht hu
    have hnonneg : 0 ≤ acCrossingLength s a u - acCrossingLength s a t :=
      (abs_nonneg _).trans hle
    calc
      |s t - s u| ≤ acCrossingLength s a u - acCrossingLength s a t := hle
      _ = |acCrossingLength s a u - acCrossingLength s a t| :=
        (abs_of_nonneg hnonneg).symm
      _ = |acCrossingLength s a t - acCrossingLength s a u| :=
        abs_sub_comm _ _
  · have hle := acCrossingLength_sub_le_of_le hab s hs h hu ht
    have hnonneg : 0 ≤ acCrossingLength s a t - acCrossingLength s a u :=
      (abs_nonneg _).trans hle
    rw [abs_sub_comm (s t) (s u)]
    calc
      |s u - s t| ≤ acCrossingLength s a t - acCrossingLength s a u := hle
      _ = |acCrossingLength s a t - acCrossingLength s a u| :=
        (abs_of_nonneg hnonneg).symm

private theorem exists_acCrossingArcPath {a b : ℝ} (hab : a ≤ b) (s : ℝ → ℝ)
    (hs : AbsolutelyContinuousOnInterval s a b) :
    ∃ ψ : ℝ → ℝ, LipschitzWith 1 ψ ∧
      (∀ t ∈ Icc a b, ψ (acCrossingLength s a t) = s t) ∧
      (∀ r ∈ Icc 0 (acCrossingLength s a b),
        ∃ t ∈ Icc a b, acCrossingLength s a t = r) := by
  let L := acCrossingLength s a b
  let J := Icc (0 : ℝ) L
  have hspeed : IntervalIntegrable (fun x ↦ |deriv s x|) volume a b :=
    hs.intervalIntegrable_deriv.abs
  have hF : AbsolutelyContinuousOnInterval (acCrossingLength s a) a b := by
    have ha : a ∈ uIcc a b := by
      rw [uIcc_of_le hab]
      exact ⟨le_rfl, hab⟩
    change AbsolutelyContinuousOnInterval (fun t ↦ ∫ x in a..t, |deriv s x|) a b
    exact hspeed.absolutelyContinuousOnInterval_intervalIntegral' ha
  have hFa : acCrossingLength s a a = 0 := by simp [acCrossingLength]
  have hFb : acCrossingLength s a b = L := rfl
  have hFmono : MonotoneOn (acCrossingLength s a) (Icc a b) := by
    intro x hx y hy hxy
    have hdiff : acCrossingLength s a y - acCrossingLength s a x =
        ∫ z in x..y, |deriv s z| := by
      dsimp [acCrossingLength]
      exact intervalIntegral.integral_interval_sub_left
        (hspeed.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hab]; exact hy)))
        (hspeed.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hab]; exact hx)))
    have hnonneg : 0 ≤ ∫ z in x..y, |deriv s z| :=
      intervalIntegral.integral_nonneg hxy fun _ _ ↦ abs_nonneg _
    exact sub_nonneg.mp (by rw [hdiff]; exact hnonneg)
  have hFcont : ContinuousOn (acCrossingLength s a) (Icc a b) := by
    simpa only [uIcc_of_le hab] using hF.continuousOn
  have hLnonneg : 0 ≤ L := by
    change 0 ≤ ∫ x in a..b, |deriv s x|
    exact intervalIntegral.integral_nonneg hab fun _ _ ↦ abs_nonneg _
  have hFimage : ∀ r ∈ J, ∃ t ∈ Icc a b, acCrossingLength s a t = r := by
    intro r hr
    have hr' : r ∈ Icc (acCrossingLength s a a) (acCrossingLength s a b) := by
      rw [hFa, hFb]
      exact hr
    exact (intermediate_value_Icc hab hFcont hr')
  let proj : ℝ → ℝ := fun r ↦ max 0 (min r L)
  have hprojLip : LipschitzWith 1 proj := by
    simpa [proj] using (LipschitzWith.id.min_const L).const_max 0
  have hprojMem (r : ℝ) : proj r ∈ J := by
    change 0 ≤ proj r ∧ proj r ≤ L
    constructor
    · exact le_max_left _ _
    · exact max_le hLnonneg (min_le_right _ _)
  have hproj_self {r : ℝ} (hr : r ∈ J) : proj r = r := by
    simp [proj, hr.1, hr.2]
  let τ : ℝ → ℝ := fun r => Classical.choose (hFimage (proj r) (hprojMem r))
  have hτ (r : ℝ) : τ r ∈ Icc a b ∧ acCrossingLength s a (τ r) = proj r :=
    Classical.choose_spec (hFimage (proj r) (hprojMem r))
  let ψ : ℝ → ℝ := fun r ↦ s (τ r)
  have hψLip' : LipschitzWith (Real.toNNReal 1) ψ := by
    apply LipschitzWith.of_dist_le' (K := (1 : ℝ))
    intro r q
    calc
      dist (s (τ r)) (s (τ q)) ≤
          |acCrossingLength s a (τ r) - acCrossingLength s a (τ q)| := by
        rw [Real.dist_eq]
        exact acCrossingLength_abs_sub_le hab s hs (hτ r).1 (hτ q).1
      _ = dist (proj r) (proj q) := by rw [Real.dist_eq, (hτ r).2, (hτ q).2]
      _ ≤ 1 * dist r q := hprojLip.dist_le_mul r q
  have hψLip : LipschitzWith 1 ψ := by simpa using hψLip'
  refine ⟨ψ, hψLip, ?_, ?_⟩
  intro t ht
  have hτt := hτ (acCrossingLength s a t)
  have hprojt : proj (acCrossingLength s a t) = acCrossingLength s a t := by
    apply hproj_self
    constructor
    · rw [← hFa]
      exact hFmono (left_mem_Icc.mpr hab) ht ht.1
    · rw [← hFb]
      exact hFmono ht (right_mem_Icc.mpr hab) ht.2
  have hsame : s (τ (acCrossingLength s a t)) = s t := by
    rcases le_total (τ (acCrossingLength s a t)) t with h | h
    · have hdist := acCrossingLength_sub_le_of_le hab s hs h hτt.1 ht
      rw [hτt.2, hprojt, sub_self] at hdist
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hdist (abs_nonneg _)))
    · have hdist := acCrossingLength_sub_le_of_le hab s hs h ht hτt.1
      rw [hτt.2, hprojt, sub_self] at hdist
      rw [abs_sub_comm] at hdist
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hdist (abs_nonneg _)))
  exact hsame
  · intro r hr
    exact hFimage r hr

private theorem weightedVariationMap_eq_withDensity {a b : ℝ} (hab : a ≤ b) (s : ℝ → ℝ)
    (hs : AbsolutelyContinuousOnInterval s a b) :
    ∃ ψ : ℝ → ℝ, LipschitzWith 1 ψ ∧
      (∀ t ∈ Icc a b, ψ (acCrossingLength s a t) = s t) ∧
      (∀ r ∈ Icc 0 (acCrossingLength s a b),
        ∃ t ∈ Icc a b, acCrossingLength s a t = r) ∧
      ∃ R : Set ℝ, MeasurableSet R ∧ R ⊆ Icc 0 (acCrossingLength s a b) ∧
        (∀ᵐ r ∂volume.restrict (Icc 0 (acCrossingLength s a b)), r ∈ R) ∧
        Measure.map s ((volume.restrict (Icc a b)).withDensity
          (fun t ↦ ENNReal.ofReal |deriv s t|)) =
          Measure.map ψ (volume.restrict (Icc 0 (acCrossingLength s a b))) ∧
        Measure.map s ((volume.restrict (Icc a b)).withDensity
          (fun t ↦ ENNReal.ofReal |deriv s t|)) =
          volume.withDensity (fun r ↦ (R ∩ ψ ⁻¹' {r}).encard) := by
  obtain ⟨ψ, hψlip, hfactor, hFsurj⟩ := exists_acCrossingArcPath hab s hs
  let F := acCrossingLength s a
  let L := acCrossingLength s a b
  let J := Icc (0 : ℝ) L
  let base := volume.restrict (Icc a b)
  let ν := base.withDensity (fun t ↦ ENNReal.ofReal |deriv s t|)
  have hνbase : ν ≪ base := withDensity_absolutelyContinuous base _
  have hspeed : IntervalIntegrable (fun x ↦ |deriv s x|) volume a b :=
    hs.intervalIntegrable_deriv.abs
  have hFac : AbsolutelyContinuousOnInterval F a b := by
    have ha : a ∈ uIcc a b := by
      rw [uIcc_of_le hab]
      exact ⟨le_rfl, hab⟩
    change AbsolutelyContinuousOnInterval (fun t ↦ ∫ x in a..t, |deriv s x|) a b
    exact hspeed.absolutelyContinuousOnInterval_intervalIntegral' ha
  have hFa : F a = 0 := by simp [F, acCrossingLength]
  have hFb : F b = L := rfl
  have hFmono : MonotoneOn F (Icc a b) := by
    intro x hx y hy hxy
    have hdiff : F y - F x = ∫ z in x..y, |deriv s z| := by
      dsimp [F, acCrossingLength]
      exact intervalIntegral.integral_interval_sub_left
        (hspeed.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hab]; exact hy)))
        (hspeed.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hab]; exact hx)))
    have hnonneg : 0 ≤ ∫ z in x..y, |deriv s z| :=
      intervalIntegral.integral_nonneg hxy fun _ _ ↦ abs_nonneg _
    exact sub_nonneg.mp (by rw [hdiff]; exact hnonneg)
  have hFcont : ContinuousOn F (Icc a b) := by
    simpa only [uIcc_of_le hab] using hFac.continuousOn
  have hLnonneg : 0 ≤ L := by
    change 0 ≤ ∫ x in a..b, |deriv s x|
    exact intervalIntegral.integral_nonneg hab fun _ _ ↦ abs_nonneg _
  have haU : a ∈ uIcc a b := by
    rw [uIcc_of_le hab]
    exact ⟨le_rfl, hab⟩
  have hFderivBase : ∀ᵐ t ∂base, deriv F t = |deriv s t| := by
    change ∀ᵐ t ∂base,
      deriv (fun x ↦ ∫ z in a..x, |deriv s z|) t = |deriv s t|
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hspeed] with t ht htI
    have htU : t ∈ uIcc a b := by simpa only [uIcc_of_le hab] using htI
    have h := ht htU a haU
    exact h.deriv
  have hFderivν : ∀ᵐ t ∂ν, deriv F t = |deriv s t| :=
    (withDensity_absolutelyContinuous base _).ae_le hFderivBase
  have hFdiffBase : ∀ᵐ t ∂base, DifferentiableAt ℝ F t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hFac.ae_differentiableAt] with t ht htI
    apply ht
    simpa only [uIcc_of_le hab] using htI
  have hFdiffν : ∀ᵐ t ∂ν, DifferentiableAt ℝ F t := hνbase.ae_le hFdiffBase
  have hνmem : ∀ᵐ t ∂ν, t ∈ Icc a b :=
    hνbase.ae_le (ae_restrict_mem measurableSet_Icc)
  have hFderivDensity :
      (fun t ↦ ENNReal.ofReal (deriv F t)) =ᵐ[base]
        (fun t ↦ ENNReal.ofReal |deriv s t|) := by
    filter_upwards [hFderivBase] with t ht
    rw [ht]
  have hνF : base.withDensity (fun t ↦ ENNReal.ofReal (deriv F t)) = ν :=
    withDensity_congr_ae hFderivDensity
  have hmapF : Measure.map F ν = volume.restrict J := by
    have hmap := hFac.map_withDensity_deriv_of_monotoneOn hab hFmono
    rw [hνF] at hmap
    rw [hFa, hFb] at hmap
    simpa only [J] using hmap
  have hFcont' : ContinuousOn F (Icc a b) := hFcont
  have hFae : AEMeasurable F ν := by
    apply (hFcont'.aemeasurable measurableSet_Icc).mono_ac
    exact hνbase
  have hψmeas : Measurable ψ := hψlip.continuous.measurable
  have hfactorAE : s =ᵐ[ν] ψ ∘ F := by
    filter_upwards [hνmem] with t ht
    exact (hfactor t ht).symm
  have hmapPath : Measure.map s ν = Measure.map ψ (volume.restrict J) := by
    calc
      Measure.map s ν = Measure.map (ψ ∘ F) ν := Measure.map_congr hfactorAE
      _ = Measure.map ψ (Measure.map F ν) :=
        (hψmeas.aemeasurable.map_map_of_aemeasurable hFae).symm
      _ = Measure.map ψ (volume.restrict J) := by rw [hmapF]
  have hψdiffJ : ∀ᵐ r ∂volume.restrict J, DifferentiableAt ℝ ψ r := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [LipschitzWith.ae_differentiableAt (μ := volume) hψlip] with r hr hrJ
    exact hr
  have hψdiffF : ∀ᵐ t ∂ν, DifferentiableAt ℝ ψ (F t) := by
    have hψdiffMap : ∀ᵐ r ∂Measure.map F ν, DifferentiableAt ℝ ψ r := by
      rw [hmapF]
      exact hψdiffJ
    exact (MeasureTheory.ae_map_iff hFae
      (measurableSet_of_differentiableAt ℝ ψ)).1 hψdiffMap
  have hInteriorBase : ∀ᵐ t ∂base, t ∈ Ioo a b := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [volume.ae_ne a, volume.ae_ne b] with t hta htb ht
    exact ⟨lt_of_le_of_ne ht.1 hta.symm, lt_of_le_of_ne ht.2 htb⟩
  have hInteriorν : ∀ᵐ t ∂ν, t ∈ Ioo a b := hνbase.ae_le hInteriorBase
  have hνspeedNe : ∀ᵐ t ∂ν, |deriv s t| ≠ 0 := by
    change ∀ᵐ t ∂base.withDensity (fun t ↦ ENNReal.ofReal |deriv s t|),
      |deriv s t| ≠ 0
    have h := (MeasureTheory.ae_withDensity_iff (μ := base)
      (f := fun t ↦ ENNReal.ofReal |deriv s t|) (p := fun t ↦ |deriv s t| ≠ 0)
      (ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp (measurable_deriv s))))
    apply h.2
    filter_upwards with t ht hzero
    exact ht (by simp [hzero])
  have hunitF : ∀ᵐ t ∂ν, |deriv ψ (F t)| = 1 := by
    filter_upwards [hFderivν, hFdiffν, hψdiffF, hInteriorν, hνspeedNe]
      with t hFder hFdiff hψdiff htint hspeedNe
    have hEq : (ψ ∘ F) =ᶠ[𝓝 t] s := by
      filter_upwards [Icc_mem_nhds htint.1 htint.2] with x hx
      exact hfactor x hx
    have hchain := deriv_comp t hψdiff hFdiff
    rw [hEq.deriv_eq, hFder] at hchain
    have habs := congrArg abs hchain
    have hmul : |deriv ψ (F t)| * |deriv s t| = |deriv s t| := by
      simpa only [abs_mul, abs_abs] using habs.symm
    have hcancel : |deriv ψ (F t)| * |deriv s t| = 1 * |deriv s t| := by
      rw [one_mul]
      exact hmul
    have habs := mul_right_cancel₀ hspeedNe hcancel
    exact habs
  have hunitMap : ∀ᵐ r ∂Measure.map F ν, |deriv ψ r| = 1 :=
    (MeasureTheory.ae_map_iff hFae (measurableSet_eq_fun
      (continuous_abs.measurable.comp (measurable_deriv ψ)) measurable_const)).2 hunitF
  have hunitJ : ∀ᵐ r ∂volume.restrict J, |deriv ψ r| = 1 := by
    rw [← hmapF]
    exact hunitMap
  let R : Set ℝ := {r | r ∈ J ∧ |deriv ψ r| = 1}
  have hRmeas : MeasurableSet R := by
    change MeasurableSet (Icc 0 L ∩ {r | |deriv ψ r| = 1})
    exact measurableSet_Icc.inter (measurableSet_eq_fun
      (continuous_abs.measurable.comp (measurable_deriv ψ)) measurable_const)
  have hRsub : R ⊆ J := fun _ hr ↦ hr.1
  have hRfull : ∀ᵐ r ∂volume.restrict J, r ∈ R := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hunitJ] with r hrJ hderiv
    exact ⟨hrJ, hderiv⟩
  have hRae : R =ᵐ[volume] J := by
    have hJR : ∀ᵐ r ∂volume, r ∈ J → r ∈ R :=
      (ae_restrict_iff' measurableSet_Icc).1 hRfull
    filter_upwards [hJR] with r hr
    constructor
    · intro hrR
      exact hrR.1
    · intro hrJ
      exact hr hrJ
  have hdetNorm (r : ℝ) :
      (fderiv ℝ ψ r).normDet = |deriv ψ r| := by
    rw [LinearMap.normDet_eq_norm_apply_one]
    change ‖(fderiv ℝ ψ r : ℝ → ℝ) 1‖ = |deriv ψ r|
    rw [fderiv_apply_one_eq_deriv, Real.norm_eq_abs]
  have hRdiff (r : ℝ) (hr : r ∈ R) : DifferentiableAt ℝ ψ r := by
    by_contra h
    have hzero := deriv_zero_of_not_differentiableAt h
    change r ∈ J ∧ |deriv ψ r| = 1 at hr
    rw [hzero] at hr
    norm_num at hr
  have hRdet (r : ℝ) (hr : r ∈ R) : (fderiv ℝ ψ r).det ≠ 0 := by
    have hnorm : (fderiv ℝ ψ r).normDet ≠ 0 := by
      rw [hdetNorm r, hr.2]
      norm_num
    have hdetabs : |(fderiv ℝ ψ r).det| ≠ 0 := by
      simpa only [LinearMap.normDet_eq_abs_det] using hnorm
    exact abs_ne_zero.mp hdetabs
  have hRweight : ∀ᵐ r ∂volume.restrict R,
      ENNReal.ofReal |(fderiv ℝ ψ r).det| = 1 := by
    filter_upwards [ae_restrict_mem hRmeas] with r hr
    have hdetnorm : |(fderiv ℝ ψ r).det| = 1 := by
      calc
        |(fderiv ℝ ψ r).det| = (fderiv ℝ ψ r).normDet :=
          (LinearMap.normDet_eq_abs_det _).symm
        _ = |deriv ψ r| := hdetNorm r
        _ = 1 := hr.2
    rw [hdetnorm]
    norm_num
  have hRweighted : (volume.restrict R).withDensity
      (fun r ↦ ENNReal.ofReal |(fderiv ℝ ψ r).det|) = volume.restrict R := by
    rw [withDensity_congr_ae hRweight]
    simp
  have hRrestrict : volume.restrict R = volume.restrict J :=
    Measure.restrict_congr_set hRae
  have harea := TauCeti.map_withDensity_abs_det_fderiv_eq_withDensity_encard
    hRmeas hψmeas hRdiff hRdet
  refine ⟨ψ, hψlip, hfactor, hFsurj, R, hRmeas, hRsub, hRfull, hmapPath, ?_⟩
  calc
    Measure.map s ν = Measure.map ψ (volume.restrict J) := hmapPath
    _ = Measure.map ψ (volume.restrict R) := by rw [hRrestrict]
    _ = Measure.map ψ ((volume.restrict R).withDensity
        (fun r ↦ ENNReal.ofReal |(fderiv ℝ ψ r).det|)) := by rw [hRweighted]
    _ = volume.withDensity (fun r ↦ (R ∩ ψ ⁻¹' {r}).encard) := harea

private theorem weightedVariationMap_absolutelyContinuous {a b : ℝ} (hab : a ≤ b)
    (s : ℝ → ℝ) (hs : AbsolutelyContinuousOnInterval s a b) :
    Measure.map s ((volume.restrict (Icc a b)).withDensity
      (fun t ↦ ENNReal.ofReal |deriv s t|)) ≪
      volume.restrict (s '' Icc a b) := by
  let ν := (volume.restrict (Icc a b)).withDensity
    (fun t ↦ ENNReal.ofReal |deriv s t|)
  obtain ⟨ψ, hψlip, hfactor, hFsurj, R, hRmeas, hRsub, hRfull, hpath, hmap⟩ :=
    weightedVariationMap_eq_withDensity hab s hs
  have hscont : ContinuousOn s (Icc a b) := by
    simpa only [uIcc_of_le hab] using hs.continuousOn
  have htraceCompact : IsCompact (s '' Icc a b) :=
    isCompact_Icc.image_of_continuousOn hscont
  have htraceMeas : MeasurableSet (s '' Icc a b) := htraceCompact.measurableSet
  let J := Icc (0 : ℝ) (acCrossingLength s a b)
  have hJpre : J ⊆ ψ ⁻¹' (s '' Icc a b) := by
    intro r hr
    obtain ⟨t, ht, hFt⟩ := hFsurj r hr
    rw [← hFt]
    exact ⟨t, ht, (hfactor t ht).symm⟩
  have hsourceRestr :
      (volume.restrict J).restrict (ψ ⁻¹' (s '' Icc a b)) = volume.restrict J := by
    have hsourceAE : ψ ⁻¹' (s '' Icc a b) =ᵐ[volume.restrict J] univ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      exact ⟨(fun _ ↦ trivial), (fun _ ↦ hJpre hr)⟩
    rw [Measure.restrict_congr_set hsourceAE, Measure.restrict_univ]
  have hμrestrict :
      (Measure.map s ν).restrict (s '' Icc a b) = Measure.map s ν := by
    calc
      (Measure.map s ν).restrict (s '' Icc a b) =
          (Measure.map ψ (volume.restrict J)).restrict (s '' Icc a b) := by rw [hpath]
      _ = Measure.map ψ ((volume.restrict J).restrict (ψ ⁻¹' (s '' Icc a b))) :=
        Measure.restrict_map hψlip.continuous.measurable htraceMeas
      _ = Measure.map ψ (volume.restrict J) := by rw [hsourceRestr]
      _ = Measure.map s ν := hpath.symm
  have hμvol : Measure.map s ν ≪ volume := by
    rw [hmap]
    exact withDensity_absolutelyContinuous volume _
  intro A hA
  rw [← hμrestrict, Measure.restrict_apply' htraceMeas]
  apply hμvol
  rw [Measure.restrict_apply' htraceMeas] at hA
  exact hA

private theorem weightedVariationMap_crossing_lower {a b u v : ℝ} (hab : a ≤ b)
    (s : ℝ → ℝ) (hs : AbsolutelyContinuousOnInterval s a b) (hu : s a = u)
    (hv : s b = v) (_huv : u ≤ v) :
    volume.restrict (Icc u v) ≤
      Measure.map s ((volume.restrict (Icc a b)).withDensity
        (fun t ↦ ENNReal.ofReal |deriv s t|)) := by
  let ν := (volume.restrict (Icc a b)).withDensity
    (fun t ↦ ENNReal.ofReal |deriv s t|)
  obtain ⟨ψ, hψlip, hfactor, hFsurj, R, hRmeas, hRsub, hRfull, hpath, hmap⟩ :=
    weightedVariationMap_eq_withDensity hab s hs
  let J := Icc (0 : ℝ) (acCrossingLength s a b)
  let κ : ℝ → ENNReal := fun r ↦ (R ∩ ψ ⁻¹' {r}).encard
  have hscont : ContinuousOn s (Icc a b) := by
    simpa only [uIcc_of_le hab] using hs.continuousOn
  have htrace : Icc u v ⊆ s '' Icc a b := by
    intro r hr
    have hr' : r ∈ Icc (s a) (s b) := by simpa [hu, hv] using hr
    exact intermediate_value_Icc hab hscont hr'
  have hRdiffNull : volume (J \ R) = 0 := by
    have hzero : (volume.restrict J) {r | r ∉ R} = 0 := by
      exact (ae_iff.mp hRfull)
    rw [Measure.restrict_apply' measurableSet_Icc] at hzero
    have hset : ({r | r ∉ R} ∩ J) = J \ R := by
      ext r
      simp [and_comm]
    rw [hset] at hzero
    simpa [J] using hzero
  have hbadNull : volume (ψ '' (J \ R)) = 0 := by
    exact hψlip.lipschitzOnWith.addHaar_image_eq_zero volume volume le_rfl hRdiffNull
  have hnotBad : ∀ᵐ r ∂volume.restrict (Icc u v), r ∉ ψ '' (J \ R) := by
    rw [ae_iff]
    simp only [not_not]
    rw [Measure.restrict_apply' measurableSet_Icc]
    apply measure_mono_null
    · intro r hr
      exact hr.1
    · exact hbadNull
  have hκae : ∀ᵐ r ∂volume.restrict (Icc u v), 1 ≤ κ r := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hnotBad] with r hr hrnot
    have hrtrace : r ∈ s '' Icc a b := htrace hr
    obtain ⟨t, ht, hst⟩ := hrtrace
    have hrJ : acCrossingLength s a t ∈ J := by
      constructor
      · change 0 ≤ ∫ x in a..t, |deriv s x|
        exact intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ abs_nonneg _
      · have hmono := acCrossingLength_sub_le_of_le hab s hs ht.2 ht
          (right_mem_Icc.mpr hab)
        have hnonneg : 0 ≤ acCrossingLength s a b - acCrossingLength s a t :=
          (abs_nonneg _).trans hmono
        exact sub_nonneg.mp hnonneg
    have hψr : ψ (acCrossingLength s a t) = r := by
      rw [hfactor t ht, hst]
    have hzR : acCrossingLength s a t ∈ R := by
      by_contra hz
      apply hrnot
      exact ⟨acCrossingLength s a t, ⟨hrJ, hz⟩, hψr⟩
    have hne : (R ∩ ψ ⁻¹' {r}).Nonempty := ⟨acCrossingLength s a t, hzR, hψr⟩
    have hencard : (1 : ℕ∞) ≤ (R ∩ ψ ⁻¹' {r}).encard :=
      Set.one_le_encard_iff_nonempty.mpr hne
    simpa using ENat.toENNReal_mono hencard
  have hκbase : ∀ᵐ r ∂volume, r ∈ Icc u v → 1 ≤ κ r :=
    (ae_restrict_iff' measurableSet_Icc).1 hκae
  have hdensity : (Icc u v).indicator (1 : ℝ → ENNReal) ≤ᵐ[volume] κ := by
    filter_upwards [hκbase] with r hr
    by_cases hmem : r ∈ Icc u v
    · simpa [Set.indicator_of_mem hmem] using hr hmem
    · simp [Set.indicator_of_notMem hmem]
  have hmeasure : volume.withDensity ((Icc u v).indicator (1 : ℝ → ENNReal)) ≤
      volume.withDensity κ := withDensity_mono hdensity
  rw [hmap]
  simpa only [withDensity_indicator_one measurableSet_Icc] using hmeasure

namespace GKEK.Internal.Std

/-- The weighted crossing inequality for continuous weights. This is the continuous case of the
weighted crossing estimate for absolutely continuous paths. The full statement only assumes
almost-everywhere measurability on the path trace. -/
theorem acWeightedCrossingContinuous {a b u v : ℝ} (hab : a ≤ b) (s : ℝ → ℝ)
    (hs : AbsolutelyContinuousOnInterval s a b) (hu : s a = u) (hv : s b = v)
    (_huv : u ≤ v) (w : ℝ → ℝ) (hw : Continuous w)
    (hwpos : ∀ r ∈ s '' Icc a b, 0 ≤ w r) :
    IntervalIntegrable (fun t ↦ w (s t) * |deriv s t|) volume a b ∧
      (∫ t in a..b, w (s t) * |deriv s t|) ≥ (∫ r in u..v, w r) := by
  have hscont : ContinuousOn s (uIcc a b) := hs.continuousOn
  have hcomp : ContinuousOn (fun t ↦ w (s t)) (uIcc a b) :=
    hw.comp_continuousOn hscont
  have hderiv : IntervalIntegrable (fun t ↦ |deriv s t|) volume a b :=
    hs.intervalIntegrable_deriv.abs
  have hint : IntervalIntegrable (fun t ↦ w (s t) * |deriv s t|) volume a b := by
    simpa only [mul_comm] using hderiv.continuousOn_mul hcomp
  have hsigned : IntervalIntegrable (fun t ↦ w (s t) * deriv s t) volume a b := by
    simpa only [mul_comm] using hs.intervalIntegrable_deriv.continuousOn_mul hcomp
  have hmono : (∫ t in a..b, w (s t) * deriv s t) ≤
      ∫ t in a..b, w (s t) * |deriv s t| := by
    apply intervalIntegral.integral_mono_on hab hsigned hint
    intro t ht
    have hwt : 0 ≤ w (s t) := hwpos (s t) ⟨t, ht, rfl⟩
    exact mul_le_mul_of_nonneg_left (le_abs_self _) hwt
  have hsubst := hs.integral_comp_mul_deriv_of_continuous hw
  constructor
  · exact hint
  · calc
      (∫ r in u..v, w r) = ∫ t in a..b, w (s t) * deriv s t := by
        rw [← hu, ← hv, hsubst]
      _ ≤ ∫ t in a..b, w (s t) * |deriv s t| := hmono

/-- Proves the weighted crossing estimate for absolutely continuous paths: an absolutely continuous
path accumulates at least the integral of every bounded, nonnegative, almost-everywhere measurable
weight on its trace. -/
theorem acWeightedCrossing {a b u v : ℝ} (hab : a ≤ b) (s : ℝ → ℝ)
    (hs : AbsolutelyContinuousOnInterval s a b) (hu : s a = u) (hv : s b = v)
    (huv : u ≤ v) (w : ℝ → ℝ)
    (hwmeas : AEMeasurable w (volume.restrict (s '' Icc a b)))
    (hwpos : ∀ r ∈ s '' Icc a b, 0 ≤ w r)
    (hwbdd : ∃ C : ℝ, ∀ r ∈ s '' Icc a b, |w r| ≤ C) :
    IntervalIntegrable (fun t ↦ w (s t) * |deriv s t|) volume a b ∧
      (∫ t in a..b, w (s t) * |deriv s t|) ≥ (∫ r in u..v, w r) := by
  let base := volume.restrict (Icc a b)
  let ρ : ℝ → ENNReal := fun t ↦ ENNReal.ofReal |deriv s t|
  let ν := base.withDensity ρ
  let μ := Measure.map s ν
  let J := Icc (0 : ℝ) (acCrossingLength s a b)
  have hνbase : ν ≪ base := withDensity_absolutelyContinuous base ρ
  obtain ⟨ψ, hψlip, hfactor, hFsurj, R, hRmeas, hRsub, hRfull, hpath, hmap⟩ :=
    weightedVariationMap_eq_withDensity hab s hs
  have hLnonneg : 0 ≤ acCrossingLength s a b := by
    change 0 ≤ ∫ t in a..b, |deriv s t|
    exact intervalIntegral.integral_nonneg hab fun _ _ ↦ abs_nonneg _
  have hJne : volume J ≠ (⊤ : ENNReal) := by
    rw [show J = Icc 0 (acCrossingLength s a b) by rfl, Real.volume_Icc]
    simp
  letI acWeightedCrossingArcFinite : IsFiniteMeasure (volume.restrict J) :=
    (isFiniteMeasure_restrict).2 hJne
  letI acWeightedCrossingArcMapFinite : IsFiniteMeasure
      (Measure.map ψ (volume.restrict J)) := Measure.isFiniteMeasure_map _ _
  letI acWeightedCrossingVariationFinite : IsFiniteMeasure μ := by
    change IsFiniteMeasure (Measure.map s ν)
    rw [hpath]
    infer_instance
  have hscont : ContinuousOn s (Icc a b) := by
    simpa only [uIcc_of_le hab] using hs.continuousOn
  have htraceCompact : IsCompact (s '' Icc a b) :=
    isCompact_Icc.image_of_continuousOn hscont
  have htraceMeas : MeasurableSet (s '' Icc a b) := htraceCompact.measurableSet
  have hμtrace : μ ≪ volume.restrict (s '' Icc a b) :=
    weightedVariationMap_absolutelyContinuous hab s hs
  have htraceAE : ∀ᵐ r ∂μ, r ∈ s '' Icc a b :=
    hμtrace.ae_le (ae_restrict_mem htraceMeas)
  have hwμ : AEMeasurable w μ := hwmeas.mono_ac hμtrace
  obtain ⟨C, hC⟩ := hwbdd
  let C' := max C 0
  have hwboundAE : ∀ᵐ r ∂μ, ‖w r‖ ≤ C' := by
    filter_upwards [htraceAE] with r hr
    rw [Real.norm_eq_abs]
    exact (hC r hr).trans (le_max_left C 0)
  have hwi : Integrable w μ :=
    Integrable.of_bound hwμ.aestronglyMeasurable C' hwboundAE
  have hwposμ : 0 ≤ᵐ[μ] w := by
    filter_upwards [htraceAE] with r hr
    exact hwpos r hr
  have hsbase : AEMeasurable s base := hscont.aemeasurable measurableSet_Icc
  have hsν : AEMeasurable s ν := hsbase.mono_ac hνbase
  have hcompInt : Integrable (w ∘ s) ν :=
    (integrable_map_measure hwi.aestronglyMeasurable hsν).1 hwi
  have hρmeas : Measurable ρ := by
    dsimp [ρ]
    exact ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp (measurable_deriv s))
  have hρtop : ∀ᵐ t ∂base, ρ t < (⊤ : ENNReal) := by
    filter_upwards with t
    simp [ρ]
  have hbaseInt : Integrable (fun t ↦ w (s t) * |deriv s t|) base := by
    have h := (integrable_withDensity_iff hρmeas hρtop).1 hcompInt
    simpa [ρ] using h
  have hint : IntervalIntegrable (fun t ↦ w (s t) * |deriv s t|) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact hbaseInt
  have hbaseIntegral :
      (∫ t, w (s t) * |deriv s t| ∂base) = (∫ t, w (s t) ∂ν) := by
    have hνdef : ν = base.withDensity ρ := rfl
    rw [hνdef, integral_withDensity_eq_integral_toReal_smul hρmeas hρtop]
    congr 1
    funext t
    simp [ρ, smul_eq_mul, mul_comm]
  have hmapIntegral : (∫ r, w r ∂μ) = ∫ t, w (s t) ∂ν :=
    integral_map hsν hwi.aestronglyMeasurable
  have hIocEq : volume.restrict (Ioc a b) = base := by
    dsimp [base]
    exact Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume) (a := a) (b := b))
  have hpathIntegral :
      (∫ t in a..b, w (s t) * |deriv s t|) = ∫ r, w r ∂μ := by
    calc
      (∫ t in a..b, w (s t) * |deriv s t|) =
          ∫ t, w (s t) * |deriv s t| ∂base := by
        rw [intervalIntegral.integral_of_le hab]
        change (∫ t, w (s t) * |deriv s t| ∂volume.restrict (Ioc a b)) = _
        rw [hIocEq]
      _ = ∫ t, w (s t) ∂ν := hbaseIntegral
      _ = ∫ r, w r ∂μ := hmapIntegral.symm
  have htargetIocEq : volume.restrict (Ioc u v) = volume.restrict (Icc u v) :=
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume) (a := u) (b := v))
  have htargetIntegral : (∫ r in u..v, w r) = ∫ r, w r ∂volume.restrict (Icc u v) := by
    rw [intervalIntegral.integral_of_le huv]
    change (∫ r, w r ∂volume.restrict (Ioc u v)) = _
    rw [htargetIocEq]
  have hlower := weightedVariationMap_crossing_lower hab s hs hu hv huv
  have hmono := integral_mono_measure hlower hwposμ hwi
  refine ⟨hint, ?_⟩
  rw [htargetIntegral, hpathIntegral]
  exact hmono

end GKEK.Internal.Std
