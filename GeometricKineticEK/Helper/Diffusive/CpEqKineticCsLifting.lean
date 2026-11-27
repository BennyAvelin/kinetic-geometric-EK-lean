/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Helper.Diffusive.Defs

/-!
# Regularity and gluing for the kinetic capacity lifting
-/

@[expose] public section

open Set MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal Topology

namespace GKEK.Internal.Diffusive


private theorem kineticCsLifting_locallyLipschitz_smul
    {E F : Type*} [PseudoMetricSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → ℝ} {g : E → F}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz fun x => f x • g x := by
  intro x
  obtain ⟨Kf, tf, htf, hfLip⟩ := hf x
  obtain ⟨Kg, tg, htg, hgLip⟩ := hg x
  let t := tf ∩ tg ∩ Metric.ball x 1
  have ht : t ∈ 𝓝 x := by
    dsimp [t]
    exact Filter.inter_mem (Filter.inter_mem htf htg) (Metric.ball_mem_nhds x zero_lt_one)
  have hfBound {z : E} (hz : z ∈ t) : ‖f z‖ ≤ ‖f x‖ + (Kf : ℝ) := by
    have hzt : z ∈ tf := hz.1.1
    have hzb : z ∈ Metric.ball x 1 := hz.2
    have hdist := hfLip.dist_le_mul z hzt x (mem_of_mem_nhds htf)
    have hdiff : ‖f z - f x‖ ≤ (Kf : ℝ) * dist z x := by
      simpa only [dist_eq_norm] using hdist
    have hnorm : ‖f z‖ ≤ ‖f z - f x‖ + ‖f x‖ := by
      calc
        ‖f z‖ = ‖(f z - f x) + f x‖ := by congr 1; abel
        _ ≤ ‖f z - f x‖ + ‖f x‖ := norm_add_le _ _
    have hunit : dist z x < 1 := by simpa [dist_comm] using hzb
    nlinarith
  have hgBound {z : E} (hz : z ∈ t) : ‖g z‖ ≤ ‖g x‖ + (Kg : ℝ) := by
    have hzt : z ∈ tg := hz.1.2
    have hzb : z ∈ Metric.ball x 1 := hz.2
    have hdist := hgLip.dist_le_mul z hzt x (mem_of_mem_nhds htg)
    have hdiff : ‖g z - g x‖ ≤ (Kg : ℝ) * dist z x := by
      simpa only [dist_eq_norm] using hdist
    have hnorm : ‖g z‖ ≤ ‖g z - g x‖ + ‖g x‖ := by
      calc
        ‖g z‖ = ‖(g z - g x) + g x‖ := by congr 1; abel
        _ ≤ ‖g z - g x‖ + ‖g x‖ := norm_add_le _ _
    have hunit : dist z x < 1 := by simpa [dist_comm] using hzb
    nlinarith
  let C : ℝ≥0 := Kf * (‖g x‖₊ + Kg) + Kg * (‖f x‖₊ + Kf)
  have hCformula : (C : ℝ) = (Kf : ℝ) * (‖g x‖ + Kg) + (Kg : ℝ) * (‖f x‖ + Kf) := by
    simp [C, coe_nnNorm]
  refine ⟨C, t, ht, ?_⟩
  intro z hz w hw
  have hfzw := hfLip.dist_le_mul z hz.1.1 w hw.1.1
  have hgzw := hgLip.dist_le_mul z hz.1.2 w hw.1.2
  have hfirst : ‖f z‖ * dist (g z) (g w) ≤
      (‖f x‖ + (Kf : ℝ)) * ((Kg : ℝ) * dist z w) := by
    calc
      ‖f z‖ * dist (g z) (g w) ≤ ‖f z‖ * ((Kg : ℝ) * dist z w) :=
        mul_le_mul_of_nonneg_left hgzw (norm_nonneg _)
      _ ≤ (‖f x‖ + (Kf : ℝ)) * ((Kg : ℝ) * dist z w) := by
        gcongr
        exact hfBound hz
  have hsecond : dist (f z) (f w) * ‖g w‖ ≤
      ((Kf : ℝ) * dist z w) * (‖g x‖ + (Kg : ℝ)) := by
    calc
      dist (f z) (f w) * ‖g w‖ ≤ ((Kf : ℝ) * dist z w) * ‖g w‖ :=
        mul_le_mul_of_nonneg_right hfzw (norm_nonneg _)
      _ ≤ ((Kf : ℝ) * dist z w) * (‖g x‖ + (Kg : ℝ)) := by
        gcongr
        exact hgBound hw
  have hdist : dist (f z • g z) (f w • g w) ≤ (C : ℝ) * dist z w := by
    calc
      dist (f z • g z) (f w • g w) ≤
          dist (f z • g z) (f z • g w) + dist (f z • g w) (f w • g w) :=
        dist_triangle _ _ _
      _ ≤ ‖f z‖ * dist (g z) (g w) + dist (f z) (f w) * ‖g w‖ :=
        add_le_add (by simpa [dist_eq_norm] using dist_smul_pair (f z) (g z) (g w))
          (by simpa [dist_eq_norm] using dist_pair_smul (f z) (f w) (g w))
      _ ≤ (‖f x‖ + (Kf : ℝ)) * ((Kg : ℝ) * dist z w) +
          ((Kf : ℝ) * dist z w) * (‖g x‖ + (Kg : ℝ)) := add_le_add hfirst hsecond
      _ = (C : ℝ) * dist z w := by rw [hCformula]; ring
  calc
    edist (f z • g z) (f w • g w) = ENNReal.ofReal (dist (f z • g z) (f w • g w)) := by
      simp only [edist_dist]
    _ ≤ ENNReal.ofReal ((C : ℝ) * dist z w) := ENNReal.ofReal_le_ofReal hdist
    _ = C * edist z w := by
      calc
        ENNReal.ofReal ((C : ℝ) * dist z w) =
            ENNReal.ofReal (C : ℝ) * ENNReal.ofReal (dist z w) :=
          ENNReal.ofReal_mul C.2
        _ = C * edist z w := by simp only [ENNReal.ofReal_coe_nnreal, edist_dist]

private theorem kineticCsLifting_lipschitz_of_compactSupport
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] {f : E → F}
    (hloc : LocallyLipschitz f) (hcompact : HasCompactSupport f) :
    ∃ C : ℝ≥0, LipschitzOnWith C f Set.univ := by
  classical
  have htsupport : IsCompact (tsupport f) := by
    exact hcompact
  obtain ⟨R, hR, hball⟩ := htsupport.isBounded.subset_ball_lt (0 : ℝ) (0 : E)
  let K : Set E := Metric.closedBall 0 R
  have hKcompact : IsCompact K := by
    exact isCompact_closedBall 0 R
  have hlocK : LocallyLipschitzOn K f := hloc.locallyLipschitzOn
  obtain ⟨C, hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hKcompact hlocK
  have houtside (x : E) (hx : x ∈ K) (y : E) (hy : y ∉ K) :
      dist (f x) (f y) ≤ (C : ℝ) * dist x y := by
    have hyNorm : R < ‖y‖ := by
      have hy' : ¬ dist y (0 : E) ≤ R := by
        simpa [K, Metric.mem_closedBall, dist_comm] using hy
      simpa [dist_eq_norm] using (lt_of_not_ge hy')
    have hxNorm : ‖x‖ ≤ R := by
      have hx' : dist x (0 : E) ≤ R := Metric.mem_closedBall.mp hx
      simpa [dist_eq_norm] using hx'
    have hpath : ContinuousOn (fun t : ℝ => ‖x + t • (y - x)‖) (Set.Icc 0 1) := by
      fun_prop
    have hRmem : R ∈ Set.Icc ‖x‖ ‖y‖ := ⟨hxNorm, hyNorm.le⟩
    obtain ⟨t, ht, hnorm⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
      hpath (by simpa using hRmem)
    let z : E := x + t • (y - x)
    have hzNorm : ‖z‖ = R := hnorm
    have hzK : z ∈ K := by
      apply Metric.mem_closedBall.mpr
      simpa [dist_eq_norm] using hzNorm.le
    have hzt : z ∉ tsupport f := by
      intro hz
      have hzball := hball hz
      have : ‖z‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hzball
      linarith
    have hfy : f y = 0 := by
      have hyts : y ∉ tsupport f := by
        intro hyts
        have hyball := hball hyts
        have : ‖y‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hyball
        linarith
      exact (notMem_tsupport_iff_eventuallyEq.mp hyts).self_of_nhds
    have hfz : f z = 0 := (notMem_tsupport_iff_eventuallyEq.mp hzt).self_of_nhds
    have hdist : dist x z ≤ dist x y := by
      have hsub : z - x = t • (y - x) := by simp [z]
      have htNorm : ‖t‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact ht.2
      calc
        dist x z = ‖t • (y - x)‖ := by
          rw [dist_eq_norm, norm_sub_rev, ← hsub]
        _ = ‖t‖ * ‖y - x‖ := norm_smul _ _
        _ ≤ ‖y - x‖ := by nlinarith [norm_nonneg (y - x)]
        _ = dist x y := by
          calc
            ‖y - x‖ = ‖x - y‖ := norm_sub_rev _ _
            _ = dist x y := (dist_eq_norm x y).symm
    calc
      dist (f x) (f y) = dist (f x) (f z) := by rw [hfz, hfy]
      _ ≤ (C : ℝ) * dist x z := hC.dist_le_mul x hx z hzK
      _ ≤ (C : ℝ) * dist x y := mul_le_mul_of_nonneg_left hdist C.2
  refine ⟨C, ?_⟩
  intro x hx y hy
  have hdist : dist (f x) (f y) ≤ (C : ℝ) * dist x y := by
    by_cases hxK : x ∈ K
    · by_cases hyK : y ∈ K
      · exact hC.dist_le_mul x hxK y hyK
      · exact houtside x hxK y hyK
    · by_cases hyK : y ∈ K
      · simpa [dist_comm] using houtside y hyK x hxK
      · have hxTS : x ∉ tsupport f := by
          intro h
          have hb := hball h
          have hnorm : dist x (0 : E) < R := by simpa [Metric.mem_ball] using hb
          exact hxK (Metric.mem_closedBall.mpr (le_of_lt hnorm))
        have hyTS : y ∉ tsupport f := by
          intro h
          have hb := hball h
          have hnorm : dist y (0 : E) < R := by simpa [Metric.mem_ball] using hb
          exact hyK (Metric.mem_closedBall.mpr (le_of_lt hnorm))
        have hfx : f x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hxTS).self_of_nhds
        have hfy : f y = 0 := (notMem_tsupport_iff_eventuallyEq.mp hyTS).self_of_nhds
        simpa [hfx, hfy] using
          mul_nonneg (show 0 ≤ (C : ℝ) from C.2) (dist_nonneg : 0 ≤ dist x y)
  calc
    edist (f x) (f y) = ENNReal.ofReal (dist (f x) (f y)) := by
      simp only [edist_dist]
    _ ≤ ENNReal.ofReal ((C : ℝ) * dist x y) := ENNReal.ofReal_le_ofReal hdist
    _ = C * edist x y := by
      calc
        ENNReal.ofReal ((C : ℝ) * dist x y) =
            ENNReal.ofReal (C : ℝ) * ENNReal.ofReal (dist x y) :=
          ENNReal.ofReal_mul C.2
        _ = C * edist x y := by
              simp only [ENNReal.ofReal_coe_nnreal, edist_dist]

private theorem kineticCsLifting_cutoffExtension_contDiff
    (theta : KineticProfileCutoff) :
    ContDiff ℝ 1 (fun t => if t < 0 then 1 else theta.toFun t) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  by_cases ht : t < 0
  · have heq : (fun x => if x < 0 then (1 : ℝ) else theta.toFun x) =ᶠ[𝓝 t]
        fun _ => 1 := by
      filter_upwards [Iio_mem_nhds ht] with x hx
      have hx' : x < 0 := by simpa using hx
      simp [hx']
    exact contDiff_const.contDiffAt.congr_of_eventuallyEq heq
  · by_cases ht0 : t = 0
    · subst t
      have heq : (fun x => if x < 0 then (1 : ℝ) else theta.toFun x) =ᶠ[𝓝 0]
          fun _ => 1 := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with x hx
        by_cases hxneg : x < 0
        · simp [hxneg]
        · have hxnonneg : 0 ≤ x := le_of_not_gt hxneg
          have hxnorm : |x| < 1 := by
            simpa [Metric.mem_ball, Real.dist_eq] using hx
          have hxle : x ≤ 1 := (le_abs_self x).trans (le_of_lt hxnorm)
          simp [hxneg, theta.one x ⟨hxnonneg, hxle⟩]
      exact contDiff_const.contDiffAt.congr_of_eventuallyEq heq
    · have htpos : 0 < t := lt_of_le_of_ne (le_of_not_gt ht) (Ne.symm ht0)
      have htheta : ContDiffAt ℝ 1 theta.toFun t :=
        (theta.smooth.of_le (by simp)).contDiffAt (Ici_mem_nhds htpos)
      have heq : (fun x => if x < 0 then (1 : ℝ) else theta.toFun x) =ᶠ[𝓝 t]
          theta.toFun := by
        filter_upwards [Ioi_mem_nhds htpos] with x hx
        simp [not_lt.mpr hx.le]
      exact htheta.congr_of_eventuallyEq heq

private theorem kineticCsLifting_kernel_regular
    (theta : KineticProfileCutoff) (g : ℝ → ℝ) (delta epsilon r0 : ℝ)
    (_hε : 0 < epsilon) (hdelta : 0 < delta) (hcut : 2 * delta < r0)
    (hglip : LocallyLipschitz g) (hgnonneg : ∀ s, 0 ≤ g s)
    (hbounded : Bornology.IsBounded {s | g s < r0}) :
    let k : ℝ → ℝ := fun s => theta.toFun (g s / delta) * Real.exp (-g s / epsilon)
    Continuous k ∧ LocallyLipschitz k ∧ (∀ s, 0 ≤ k s) ∧
      (∀ s, 2 * delta ≤ g s → k s = 0) ∧ HasCompactSupport k := by
  classical
  let ext : ℝ → ℝ := fun t => if t < 0 then 1 else theta.toFun t
  let k : ℝ → ℝ := fun s => theta.toFun (g s / delta) * Real.exp (-g s / epsilon)
  have hext : ContDiff ℝ 1 ext := by
    simpa [ext] using kineticCsLifting_cutoffExtension_contDiff theta
  have harg : LocallyLipschitz (fun s => g s / delta) := by
    have hscale : LipschitzWith ‖delta⁻¹‖₊ (fun x : ℝ => delta⁻¹ • x) :=
      lipschitzWith_smul delta⁻¹
    have hcomp := hscale.locallyLipschitz.comp hglip
    simpa [Function.comp_def, div_eq_mul_inv, smul_eq_mul, mul_comm] using hcomp
  have hcutoff : LocallyLipschitz (fun s => theta.toFun (g s / delta)) := by
    have hcomp := hext.locallyLipschitz.comp harg
    have heq : (ext ∘ fun s => g s / delta) = fun s => theta.toFun (g s / delta) := by
      funext s
      have hnonneg : 0 ≤ g s / delta := div_nonneg (hgnonneg s) hdelta.le
      simp [ext, not_lt.mpr hnonneg]
    rw [← heq]
    exact hcomp
  have hexpArg : LocallyLipschitz (fun s => -g s / epsilon) := by
    have hscale : LipschitzWith ‖-(epsilon⁻¹)‖₊
        (fun x : ℝ => -(epsilon⁻¹) • x) := lipschitzWith_smul (-(epsilon⁻¹))
    have hcomp := hscale.locallyLipschitz.comp hglip
    simpa [Function.comp_def, div_eq_mul_inv, smul_eq_mul, mul_comm,
      mul_left_comm, mul_assoc] using hcomp
  have hexp : LocallyLipschitz (fun s => Real.exp (-g s / epsilon)) :=
    Real.contDiff_exp.locallyLipschitz.comp hexpArg
  have hprod : LocallyLipschitz k := by
    simpa only [smul_eq_mul, k] using
      kineticCsLifting_locallyLipschitz_smul hcutoff hexp
  have hcont : Continuous k := hprod.continuous
  have hpos : ∀ s, 0 ≤ k s := by
    intro s
    have hargNonneg : 0 ≤ g s / delta := div_nonneg (hgnonneg s) hdelta.le
    have htheta := theta.range (g s / delta) hargNonneg
    exact mul_nonneg htheta.1 (Real.exp_pos _).le
  have hzero : ∀ s, 2 * delta ≤ g s → k s = 0 := by
    intro s hs
    have hratio : 2 ≤ g s / delta := (le_div_iff₀ hdelta).2 (by nlinarith)
    simp [k, theta.zero (g s / delta) hratio]
  let K : Set ℝ := {s | g s ≤ 2 * delta}
  have hKclosed : IsClosed K := by
    exact isClosed_le hglip.continuous continuous_const
  have hKbounded : Bornology.IsBounded K := by
    apply hbounded.subset
    intro s hs
    change g s ≤ 2 * delta at hs
    exact lt_of_le_of_lt hs hcut
  have hKcompact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKclosed hKbounded
  have hsupport : Function.support k ⊆ K := by
    intro s hs
    by_contra hnot
    have hsge : 2 * delta ≤ g s := le_of_not_ge hnot
    exact hs (hzero s hsge)
  have hcompact : HasCompactSupport k :=
    HasCompactSupport.of_support_subset_isCompact hKcompact hsupport
  exact ⟨hcont, hprod, hpos, hzero, hcompact⟩

private theorem kineticCsLifting_positiveIntegral
    (k : ℝ → ℝ) (I : Set ℝ)
    (hcont : Continuous k) (hcompact : HasCompactSupport k)
    (hpos : ∀ s, 0 ≤ k s) (hk0 : k 0 = 1)
    (hIopen : IsOpen I) (hI0 : 0 ∈ I) :
    0 < ∫ s in I, k s := by
  have hIntegrable : IntegrableOn k I volume :=
    (hcont.integrable_of_hasCompactSupport hcompact).integrableOn
  let O : Set ℝ := {s | 0 < k s} ∩ I
  have hOopen : IsOpen O := by
    exact (isOpen_lt continuous_const hcont).inter hIopen
  have hOsub : O ⊆ Function.support k ∩ I := by
    rintro s ⟨hs, hIs⟩
    exact ⟨hs.ne', hIs⟩
  have hO0 : 0 ∈ O := by
    exact ⟨by simp [hk0], hI0⟩
  have hOmeasure : 0 < volume O := hOopen.measure_pos volume ⟨0, hO0⟩
  have hSupportMeasure : 0 < volume (Function.support k ∩ I) :=
    lt_of_lt_of_le hOmeasure (measure_mono hOsub)
  exact (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall hpos) hIntegrable).2 hSupportMeasure


/-- Regularity of the normalized primitive used in equation (cp:eq:kinetic-cs-lifting): a continuous
locally Lipschitz compactly supported nonnegative kernel supported inside the bridge gives a `C¹`
profile with globally Lipschitz derivative and constant tails. -/
theorem kineticCsLiftingNormalizedPrimitiveRegularity
    (k : ℝ → ℝ) (L sMinus sPlus : ℝ)
    (hLpos : 0 < L) (hL : L = ∫ t in sMinus..sPlus, k t)
    (hcont : Continuous k) (hloc : LocallyLipschitz k)
    (hcompact : HasCompactSupport k) (hpos : ∀ s, 0 ≤ k s)
    (hsupport : Function.support k ⊆ Set.Ioo sMinus sPlus) :
    let F : ℝ → ℝ := fun s => (∫ t in s..sPlus, k t) / L
    ContDiff ℝ 1 F ∧ (∃ C, LipschitzOnWith C (deriv F) Set.univ) ∧
      (∀ s ≤ sMinus, F s = 1) ∧ (∀ s ≥ sPlus, F s = 0) ∧
      (∀ s ∈ Set.Icc sMinus sPlus, F s ∈ Set.Icc (0 : ℝ) 1) := by
  classical
  let F : ℝ → ℝ := fun s => (∫ t in s..sPlus, k t) / L
  have hderiv : ∀ s, HasDerivAt F (-k s / L) s := by
    intro s
    have hbase := intervalIntegral.integral_hasDerivAt_left
      (hcont.intervalIntegrable s sPlus)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 s)) hcont.continuousAt
    have hdiv := hbase.div_const L
    simpa [F] using hdiv
  have hderivEq : deriv F = fun s => -k s / L := by
    funext s
    exact (hderiv s).deriv
  have hderivLip : ∃ C : ℝ≥0, LipschitzOnWith C (deriv F) Set.univ := by
    obtain ⟨Ck, hk⟩ := kineticCsLifting_lipschitz_of_compactSupport hloc hcompact
    let a : ℝ := -L⁻¹
    have ha : (fun s => -k s / L) = fun s => a • k s := by
      funext s
      simp [a, div_eq_mul_inv, mul_comm]
    have hs : LipschitzWith ‖a‖₊ (fun y : ℝ => a • y) := lipschitzWith_smul a
    have hk' : LipschitzWith Ck k := lipschitzOnWith_univ.mp hk
    refine ⟨‖a‖₊ * Ck, ?_⟩
    rw [hderivEq, ha]
    exact (hs.comp hk').lipschitzOnWith
  have hderivCont : Continuous (deriv F) := by
    rw [hderivEq]
    fun_prop
  have hC1 : ContDiff ℝ 1 F := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨?_, hderivCont⟩
    intro s
    exact (hderiv s).differentiableAt
  have htotalSupport : Function.support k ⊆ Set.Ioc sMinus sPlus :=
    fun s hs => ⟨(hsupport hs).1, (hsupport hs).2.le⟩
  have htotal : ∫ t in sMinus..sPlus, k t = ∫ t, k t :=
    intervalIntegral.integral_eq_integral_of_support_subset htotalSupport
  have hleft (s : ℝ) (hs : s ≤ sMinus) : F s = 1 := by
    have hsupp : Function.support k ⊆ Set.Ioc s sPlus := by
      intro t ht
      exact ⟨lt_of_le_of_lt hs (hsupport ht).1, (hsupport ht).2.le⟩
    have hnum : ∫ t in s..sPlus, k t = ∫ t, k t :=
      intervalIntegral.integral_eq_integral_of_support_subset hsupp
    change (∫ t in s..sPlus, k t) / L = 1
    rw [hnum, ← htotal, hL]
    apply div_self
    exact ne_of_gt (by rw [← hL]; exact hLpos)
  have hright (s : ℝ) (hs : sPlus ≤ s) : F s = 0 := by
    have hz : Set.EqOn k (fun _ => (0 : ℝ)) (Set.uIcc sPlus s) := by
      intro t ht
      rw [Set.uIcc_of_le hs] at ht
      have htge : sPlus ≤ t := ht.1
      have htnot : t ∉ Function.support k := by
        intro htk
        exact (not_lt_of_ge htge) (hsupport htk).2
      simpa [Function.mem_support] using htnot
    have hzero : ∫ t in sPlus..s, k t = 0 := by
      rw [intervalIntegral.integral_congr hz]
      simp
    change (∫ t in s..sPlus, k t) / L = 0
    rw [intervalIntegral.integral_symm, hzero]
    simp
  have hrange (s : ℝ) (hs : s ∈ Set.Icc sMinus sPlus) : F s ∈ Set.Icc (0 : ℝ) 1 := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) sMinus s)
      (hcont.intervalIntegrable (μ := volume) s sPlus)
    have hfirst : 0 ≤ ∫ t in sMinus..s, k t :=
      intervalIntegral.integral_nonneg hs.1 (fun t _ => hpos t)
    have hsecond : 0 ≤ ∫ t in s..sPlus, k t :=
      intervalIntegral.integral_nonneg hs.2 (fun t _ => hpos t)
    have htotalEq : ∫ t in sMinus..sPlus, k t = L := hL.symm
    constructor
    · change 0 ≤ (∫ t in s..sPlus, k t) / L
      exact div_nonneg hsecond hLpos.le
    · change (∫ t in s..sPlus, k t) / L ≤ 1
      rw [htotalEq] at hsplit
      have hnumle : ∫ t in s..sPlus, k t ≤ L := by linarith
      exact (div_le_one_of_le₀ hnumle hLpos.le)
  exact ⟨hC1, hderivLip, hleft, hright, hrange⟩

/-- The cutoff profile in equation (cp:eq:kinetic-cs-lifting) has a positive normalizer, is `C¹`
with globally Lipschitz derivative, and has the required range and tails at positive temperature
once its kernel is confined inside the bridge. -/
theorem kineticCsLiftingProfileRegularity
    (theta : KineticProfileCutoff) (g : ℝ → ℝ) (delta : ℝ → ℝ)
    (I : Set ℝ) (sMinus sPlus scMinus scPlus r0 rtilde epsilon : ℝ)
    (hIends : I = Set.Ioo sMinus sPlus)
    (hIprofile : I = {s | g s < 4 * rtilde})
    (hε : 0 < epsilon) (hdelta : 0 < delta epsilon)
    (hcutRadius : 2 * delta epsilon < r0)
    (hcutBridge : 2 * delta epsilon < 4 * rtilde)
    (hcutCore : 2 * delta epsilon < rtilde / 8)
    (hCore : {s | g s < rtilde / 8} = Set.Ioo scMinus scPlus)
    (hglip : LocallyLipschitz g) (hgnonneg : ∀ s, 0 ≤ g s)
    (hgzero : g 0 = 0) (hbounded : Bornology.IsBounded {s | g s < r0}) :
    let profiles := kineticCsProfileTerms theta g delta I sMinus sPlus epsilon
    0 < profiles.2.1 ∧ ContDiff ℝ 1 profiles.2.2 ∧
      (∃ C, LipschitzOnWith C (deriv profiles.2.2) Set.univ) ∧
      (∀ s, profiles.2.2 s ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ s ≤ sMinus, profiles.2.2 s = 1) ∧
      (∀ s ≥ sPlus, profiles.2.2 s = 0) ∧
      (∀ s ≤ scMinus, profiles.2.2 s = 1) ∧
      (∀ s ≥ scPlus, profiles.2.2 s = 0) := by
  classical
  let profiles := kineticCsProfileTerms theta g delta I sMinus sPlus epsilon
  let L := profiles.2.1
  let fLong := profiles.2.2
  let k : ℝ → ℝ := fun s => theta.toFun (g s / delta epsilon) * Real.exp (-g s / epsilon)
  let F : ℝ → ℝ := fun s => (∫ t in s..sPlus, k t) / L
  have hkFacts := kineticCsLifting_kernel_regular theta g (delta epsilon) epsilon r0
    hε hdelta hcutRadius hglip hgnonneg hbounded
  rcases hkFacts with ⟨hkcont, hkloc, hkpos, hkzero, hkcompact⟩
  have hIopen : IsOpen I := by
    rw [hIprofile]
    exact isOpen_lt hglip.continuous continuous_const
  have hI0 : 0 ∈ I := by
    rw [hIprofile]
    change g 0 < 4 * rtilde
    rw [hgzero]
    linarith
  have hk0 : k 0 = 1 := by
    simp [k, hgzero, theta.one 0 (by norm_num)]
  have hLpos : 0 < L := by
    have h := kineticCsLifting_positiveIntegral k I hkcont hkcompact hkpos hk0 hIopen hI0
    simpa [L, profiles, k, kineticCsProfileTerms] using h
  have hSupportI : Function.support k ⊆ Set.Ioo sMinus sPlus := by
    intro s hs
    have hkne : k s ≠ 0 := hs
    have hgs : g s < 2 * delta epsilon := by
      by_contra hnot
      exact hkne (hkzero s (le_of_not_gt hnot))
    have hsI : s ∈ I := by
      rw [hIprofile]
      change g s < 4 * rtilde
      exact lt_trans hgs hcutBridge
    rw [hIends] at hsI
    exact hsI
  have hSupportCore : Function.support k ⊆ Set.Ioo scMinus scPlus := by
    intro s hs
    have hkne : k s ≠ 0 := hs
    have hgs : g s < 2 * delta epsilon := by
      by_contra hnot
      exact hkne (hkzero s (le_of_not_gt hnot))
    have hsCore : s ∈ {s | g s < rtilde / 8} := by
      change g s < rtilde / 8
      exact lt_trans hgs hcutCore
    rw [hCore] at hsCore
    exact hsCore
  have hsetWhole : ∫ s in I, k s = ∫ s, k s :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) fun s hs => by
      by_contra hkne
      have hks : s ∈ Function.support k := hkne
      have hsI : s ∈ I := by
        rw [hIends]
        exact hSupportI hks
      exact hs hsI
  have hintervalWhole : ∫ t in sMinus..sPlus, k t = ∫ t, k t :=
    intervalIntegral.integral_eq_integral_of_support_subset fun t ht =>
      ⟨(hSupportI ht).1, (hSupportI ht).2.le⟩
  have hLdef : L = ∫ s in I, k s := by
    simp [L, profiles, k, kineticCsProfileTerms]
  have hL : L = ∫ t in sMinus..sPlus, k t := by
    calc
      L = ∫ s in I, k s := hLdef
      _ = ∫ s, k s := hsetWhole
      _ = ∫ t in sMinus..sPlus, k t := hintervalWhole.symm
  have hLwhole : L = ∫ s, k s := hLdef.trans hsetWhole
  have hrtilde : 0 < rtilde := by nlinarith [hdelta, hcutCore]
  have hCore0 : (0 : ℝ) ∈ Set.Ioo scMinus scPlus := by
    have hlevel : (0 : ℝ) ∈ {s | g s < rtilde / 8} := by
      change g 0 < rtilde / 8
      rw [hgzero]
      exact (by positivity : 0 < rtilde / 8)
    rw [← hCore]
    exact hlevel
  have hBridgeCore : Set.Ioo scMinus scPlus ⊆ Set.Ioo sMinus sPlus := by
    intro s hs
    have hlevel : g s < rtilde / 8 := by
      have hs' : s ∈ {s | g s < rtilde / 8} := by rw [hCore]; exact hs
      exact hs'
    have hbridge : g s < 4 * rtilde := lt_trans hlevel (by nlinarith)
    have hsI : s ∈ I := by rw [hIprofile]; exact hbridge
    rw [hIends] at hsI
    exact hsI
  have hCoreOrder : sMinus ≤ scMinus ∧ scPlus ≤ sPlus :=
    (Ioo_subset_Ioo_iff (lt_trans hCore0.1 hCore0.2)).mp hBridgeCore
  have hprimitive := kineticCsLiftingNormalizedPrimitiveRegularity k L sMinus sPlus
    hLpos hL hkcont hkloc hkcompact hkpos hSupportI
  rcases hprimitive with ⟨hFcont, hFderivLip, hFleft, hFright, hFrange⟩
  have hCoreLeft : ∀ s ≤ scMinus, F s = 1 := by
    intro s hs
    have hsSupport : Function.support k ⊆ Set.Ioc s sPlus := by
      intro t ht
      have htcore := hSupportCore ht
      exact ⟨lt_of_le_of_lt hs htcore.1,
        le_of_lt (lt_of_lt_of_le htcore.2 hCoreOrder.2)⟩
    have hnum : ∫ t in s..sPlus, k t = ∫ t, k t :=
      intervalIntegral.integral_eq_integral_of_support_subset hsSupport
    change (∫ t in s..sPlus, k t) / L = 1
    rw [hnum, ← hLwhole]
    exact div_self (ne_of_gt hLpos)
  have hCoreRight : ∀ s ≥ scPlus, F s = 0 := by
    intro s hs
    by_cases hsPlus : sPlus ≤ s
    · exact hFright s hsPlus
    · have hsle : s ≤ sPlus := le_of_not_ge hsPlus
      have hz : Set.EqOn k (fun _ => (0 : ℝ)) (Set.uIcc s sPlus) := by
        intro t ht
        have ht' : t ∈ Set.Icc s sPlus := by
          simpa [Set.uIcc_of_le hsle] using ht
        have htnot : t ∉ Function.support k := by
          intro htk
          exact (not_lt_of_ge (le_trans hs ht'.1)) (hSupportCore htk).2
        simpa [Function.mem_support] using htnot
      have hnum : ∫ t in s..sPlus, k t = 0 := by
        rw [intervalIntegral.integral_congr hz]
        simp
      change (∫ t in s..sPlus, k t) / L = 0
      rw [hnum]
      simp
  have hI0' : (0 : ℝ) ∈ Set.Ioo sMinus sPlus := by
    simpa [hIends] using hI0
  have hEndsStrict : sMinus < sPlus := lt_trans hI0'.1 hI0'.2
  have hout (s : ℝ) (hs : s ∉ I) : s ≤ sMinus ∨ sPlus ≤ s := by
    by_cases hleft : s ≤ sMinus
    · exact Or.inl hleft
    · right
      by_contra hright
      apply hs
      rw [hIends]
      exact ⟨lt_of_not_ge hleft, lt_of_not_ge hright⟩
  have hff : fLong = F := by
    funext s
    by_cases hsI : s ∈ I
    · simp only [kineticCsProfileTerms, hsI, ↓reduceIte, fLong, profiles, F, k]
      rw [← hLdef]
    · rcases hout s hsI with hleft | hright
      · simp only [kineticCsProfileTerms, hsI, ↓reduceIte, hleft, fLong, profiles]
        exact (hFleft s hleft).symm
      · have hnotleft : ¬s ≤ sMinus := by
          intro hsleft
          linarith
        simp only [kineticCsProfileTerms, hsI, ↓reduceIte, hnotleft, fLong, profiles]
        exact (hFright s hright).symm
  have hfC1 : ContDiff ℝ 1 fLong := by
    rw [hff]
    exact hFcont
  have hfderivLip : ∃ C, LipschitzOnWith C (deriv fLong) Set.univ := by
    obtain ⟨C, hC⟩ := hFderivLip
    exact ⟨C, by simpa only [hff] using hC⟩
  have hfrange : ∀ s, fLong s ∈ Set.Icc (0 : ℝ) 1 := by
    intro s
    rw [hff]
    by_cases hleft : s ≤ sMinus
    · have hval : F s = 1 := by simpa [F] using hFleft s hleft
      rw [hval]
      norm_num
    · by_cases hright : sPlus ≤ s
      · have hval : F s = 0 := by simpa [F] using hFright s hright
        rw [hval]
        norm_num
      · exact hFrange s ⟨le_of_lt (lt_of_not_ge hleft),
          le_of_lt (lt_of_not_ge hright)⟩
  have hfleft : ∀ s ≤ sMinus, fLong s = 1 := by
    intro s hs
    rw [hff]
    exact hFleft s hs
  have hfright : ∀ s ≥ sPlus, fLong s = 0 := by
    intro s hs
    rw [hff]
    exact hFright s hs
  have hfCoreLeft : ∀ s ≤ scMinus, fLong s = 1 := by
    intro s hs
    rw [hff]
    exact hCoreLeft s hs
  have hfCoreRight : ∀ s ≥ scPlus, fLong s = 0 := by
    intro s hs
    rw [hff]
    exact hCoreRight s hs
  exact ⟨hLpos, hfC1, hfderivLip, hfrange, hfleft, hfright,
    hfCoreLeft, hfCoreRight⟩

private theorem kineticCsLifting_chartCorrection_compactSupport
    {d : ℕ} (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (q : ℝ → ℝ) (chi : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (hq : HasCompactSupport q) (hchi : HasCompactSupport chi) :
    HasCompactSupport (fun x : GKEK.Phase d =>
      q (WithLp.ofLp (P.symm (x - z))).1 * chi (WithLp.ofLp (P.symm (x - z))).2) ∧
    tsupport (fun x : GKEK.Phase d =>
      q (WithLp.ofLp (P.symm (x - z))).1 * chi (WithLp.ofLp (P.symm (x - z))).2) ⊆
      (fun c => z + P c) '' ((WithLp.toLp 2) '' (tsupport q ×ˢ tsupport chi)) := by
  classical
  let correction : GKEK.Phase d → ℝ := fun x =>
    q (WithLp.ofLp (P.symm (x - z))).1 * chi (WithLp.ofLp (P.symm (x - z))).2
  let T : Set (GKEK.Chart (2 * d - 1)) :=
    (WithLp.toLp 2) '' (tsupport q ×ˢ tsupport chi)
  let K : Set (GKEK.Phase d) := (fun c => z + P c) '' T
  have hProduct : IsCompact (tsupport q ×ˢ tsupport chi) := hq.prod hchi
  have hT : IsCompact T := by
    apply hProduct.image
    fun_prop
  have hK : IsCompact K := by
    apply hT.image
    fun_prop
  have hsupport : Function.support correction ⊆ K := by
    intro x hx
    let c : GKEK.Chart (2 * d - 1) := P.symm (x - z)
    let sy := WithLp.ofLp c
    have hxne : q sy.1 * chi sy.2 ≠ 0 := by
      simpa [correction, c, sy] using hx
    have hqne : q sy.1 ≠ 0 := by
      intro hzero
      exact hxne (by simp [hzero])
    have hchine : chi sy.2 ≠ 0 := by
      intro hzero
      exact hxne (by simp [hzero])
    have hqts : sy.1 ∈ tsupport q := subset_tsupport _ hqne
    have hchits : sy.2 ∈ tsupport chi := subset_tsupport _ hchine
    have hpair : (WithLp.toLp 2 (sy.1, sy.2)) ∈ T :=
      ⟨(sy.1, sy.2), ⟨hqts, hchits⟩, rfl⟩
    have hsy : WithLp.toLp 2 (sy.1, sy.2) = c := by
      change WithLp.toLp 2 (WithLp.ofLp c) = c
      exact WithLp.toLp_ofLp 2 c
    have hxEq : z + P (WithLp.toLp 2 (sy.1, sy.2)) = x := by
      calc
        z + P (WithLp.toLp 2 (sy.1, sy.2)) = z + P c := by rw [hsy]
        _ = z + (x - z) := by simp [c]
        _ = x := by abel
    exact ⟨WithLp.toLp 2 (sy.1, sy.2), hpair, hxEq⟩
  have hcompact : HasCompactSupport correction :=
    HasCompactSupport.of_support_subset_isCompact hK hsupport
  have htsupport : tsupport correction ⊆ K := by
    rw [tsupport]
    exact closure_minimal hsupport hK.isClosed
  exact ⟨by simpa [correction] using hcompact, htsupport⟩

set_option maxHeartbeats 350000 in
-- This derivative proof expands nested `WithLp` coordinate maps and their Fréchet derivatives.
set_option linter.style.haveILetI false in
private theorem kineticCsLifting_chartCorrection_regular
    {d : ℕ} (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (q : ℝ → ℝ) (chi : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (hq : ContDiff ℝ 1 q)
    (hqlip : ∃ C, LipschitzOnWith C (deriv q) Set.univ)
    (hchi : ContDiff ℝ ∞ chi) :
    ContDiff ℝ 1 (fun x : GKEK.Phase d =>
      q (WithLp.ofLp (P.symm (x - z))).1 * chi (WithLp.ofLp (P.symm (x - z))).2) ∧
    LocallyLipschitz (fderiv ℝ (fun x : GKEK.Phase d =>
      q (WithLp.ofLp (P.symm (x - z))).1 * chi (WithLp.ofLp (P.symm (x - z))).2)) := by
  letI kineticCsLiftingChartPhaseContinuousSMul :
      ContinuousSMul ℝ (GKEK.Phase d) := IsBoundedSMul.continuousSMul
  let S : GKEK.Phase d →L[ℝ] ℝ :=
    (WithLp.fstL 2 ℝ ℝ (EuclideanSpace ℝ (Fin (2 * d - 1)))).comp
      P.symm.toContinuousLinearMap
  let T : GKEK.Phase d →L[ℝ] EuclideanSpace ℝ (Fin (2 * d - 1)) :=
    (WithLp.sndL 2 ℝ ℝ (EuclideanSpace ℝ (Fin (2 * d - 1)))).comp
      P.symm.toContinuousLinearMap
  let s : GKEK.Phase d → ℝ := fun x => S (x - z)
  let y : GKEK.Phase d → EuclideanSpace ℝ (Fin (2 * d - 1)) := fun x => T (x - z)
  let a := q ∘ s
  let b := chi ∘ y
  let f := fun x : GKEK.Phase d => a x * b x
  have hs : ContDiff ℝ ∞ s := by
    dsimp [s]
    exact S.contDiff.comp (contDiff_id.sub contDiff_const)
  have hy : ContDiff ℝ ∞ y := by
    dsimp [y]
    exact T.contDiff.comp (contDiff_id.sub contDiff_const)
  have hs1 : ContDiff ℝ 1 s := hs.of_le (by norm_num)
  have hy1 : ContDiff ℝ 1 y := hy.of_le (by norm_num)
  have ha : ContDiff ℝ 1 a := hq.comp hs1
  have hb : ContDiff ℝ 1 b := (hchi.of_le (by norm_num)).comp hy1
  have hbSmooth : ContDiff ℝ ∞ b := hchi.comp hy
  have hf : ContDiff ℝ 1 f := by
    dsimp [f]
    exact ha.mul hb
  have hsLoc : LocallyLipschitz s := hs1.locallyLipschitz
  have haLoc : LocallyLipschitz a := ha.locallyLipschitz
  have hbLoc : LocallyLipschitz b := hb.locallyLipschitz
  have hbDerC1 : ContDiff ℝ 1 (fderiv ℝ b) := by
    exact (contDiff_succ_iff_fderiv (n := 1)).mp
      (hbSmooth.of_le (by norm_num)) |>.2.2
  have hbDerLoc : LocallyLipschitz (fderiv ℝ b) := hbDerC1.locallyLipschitz
  obtain ⟨C, hC⟩ := hqlip
  have hqDerLip : LipschitzWith C (deriv q) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact hC.dist_le_mul x (by simp) y (by simp)
  have hqCompLoc : LocallyLipschitz (deriv q ∘ s) :=
    hqDerLip.locallyLipschitz.comp hsLoc
  have hds (x : GKEK.Phase d) : HasFDerivAt s S x := by
    dsimp [s]
    exact (hasFDerivAt_comp_sub (f := fun v : GKEK.Phase d => S v) (f' := S) z).2
      (ContinuousLinearMap.hasFDerivAt (f := S) (x := x - z))
  have hdaForm (x : GKEK.Phase d) :
      fderiv ℝ a x = deriv q (s x) • S := by
    have hcomp : HasFDerivAt a ((fderiv ℝ q (s x)).comp S) x := by
      dsimp [a]
      exact (hq.differentiable one_ne_zero (s x)).hasFDerivAt.comp x (hds x)
    rw [hcomp.fderiv]
    ext v
    rw [ContinuousLinearMap.comp_apply, fderiv_eq_deriv_mul, smul_apply]
    ring
  have hdaLoc : LocallyLipschitz (fderiv ℝ a) := by
    have h := kineticCsLifting_locallyLipschitz_smul hqCompLoc
      (show LocallyLipschitz fun _ : GKEK.Phase d => S from
        (contDiff_const : ContDiff ℝ 1 (fun _ : GKEK.Phase d => S)).locallyLipschitz)
    have heq : (fderiv ℝ a) = fun x => deriv q (s x) • S := by
      funext x
      exact hdaForm x
    rw [heq]
    exact h
  have hform (x : GKEK.Phase d) :
      fderiv ℝ f x = a x • fderiv ℝ b x + b x • fderiv ℝ a x := by
    dsimp [f]
    exact fderiv_mul (ha.differentiable one_ne_zero x)
      (hb.differentiable one_ne_zero x)
  have hfirst : LocallyLipschitz (fun x => a x • fderiv ℝ b x) :=
    kineticCsLifting_locallyLipschitz_smul haLoc hbDerLoc
  have hsecond : LocallyLipschitz (fun x => b x • fderiv ℝ a x) :=
    kineticCsLifting_locallyLipschitz_smul hbLoc hdaLoc
  have hsum := hfirst.add hsecond
  have heq : (fderiv ℝ f) = fun x => a x • fderiv ℝ b x + b x • fderiv ℝ a x := by
    funext x
    exact hform x
  have hcoordinates : (fun x : GKEK.Phase d =>
      q (WithLp.ofLp (P.symm (x - z))).1 * chi (WithLp.ofLp (P.symm (x - z))).2) = f := by
    funext x
    dsimp [f, a, b, Function.comp_def, s, y, S, T]
    rfl
  constructor
  · simpa only [hcoordinates] using hf
  · simpa only [hcoordinates, heq] using hsum

private theorem kineticCsLifting_derivLipschitz_of_smooth_tails
    (phi₀ : ℝ → ℝ) (scMinus scPlus : ℝ)
    (hphi : ContDiff ℝ ∞ phi₀)
    (hleft : ∀ s ≤ scMinus, phi₀ s = 1)
    (hright : ∀ s ≥ scPlus, phi₀ s = 0) :
    ∃ C, LipschitzOnWith C (deriv phi₀) Set.univ := by
  have hphi2 : ContDiff ℝ 2 phi₀ := hphi.of_le (by norm_num)
  have hphiDerC1 : ContDiff ℝ 1 (deriv phi₀) := by
    have hD : ContDiff ℝ 1 (fderiv ℝ phi₀) :=
      (contDiff_succ_iff_fderiv (n := 1)).mp hphi2 |>.2.2
    have hA : ContDiff ℝ 1 (fun s : ℝ => (fderiv ℝ phi₀ s) (1 : ℝ)) :=
      hD.clm_apply contDiff_const
    convert hA using 1
    funext s
    rfl
  have hsupport : Function.support (deriv phi₀) ⊆ Set.Icc scMinus scPlus := by
    intro s hs
    constructor
    · by_contra h
      have hlt : s < scMinus := lt_of_not_ge h
      have heq : phi₀ =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt] with x hx
        exact hleft x (le_of_lt hx)
      have hder : deriv phi₀ s = 0 :=
        (hasDerivAt_const (c := (1 : ℝ)) s).congr_of_eventuallyEq heq |>.deriv
      exact hs hder
    · by_contra h
      have hlt : scPlus < s := lt_of_not_ge h
      have heq : phi₀ =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hlt] with x hx
        exact hright x (le_of_lt hx)
      have hder : deriv phi₀ s = 0 :=
        (hasDerivAt_const (c := (0 : ℝ)) s).congr_of_eventuallyEq heq |>.deriv
      exact hs hder
  have hcompact : HasCompactSupport (deriv phi₀) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupport
  exact kineticCsLifting_lipschitz_of_compactSupport hphiDerC1.locallyLipschitz hcompact

private theorem kineticCsLifting_smallEpsilon
    (delta : ℝ → ℝ) (r0 rtilde : ℝ) (hr0 : 0 < r0) (hrtilde : 0 < rtilde)
    (hdelta : Filter.Tendsto delta (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ →
      2 * delta ε < r0 ∧ 2 * delta ε < 4 * rtilde ∧
      2 * delta ε < rtilde / 8 := by
  let m := min (r0 / 2) (rtilde / 16)
  have hm : 0 < m := by
    dsimp [m]
    positivity
  have hevent : ∀ᶠ ε in 𝓝[>] (0 : ℝ), delta ε < m :=
    hdelta.eventually (Iio_mem_nhds hm)
  have hevent' : ∀ᶠ ε in 𝓝 (0 : ℝ), ε ∈ Set.Ioi 0 → delta ε < m :=
    eventually_nhdsWithin_iff.mp hevent
  obtain ⟨ε₀, hε₀, hsmall⟩ := Metric.eventually_nhds_iff.mp hevent'
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεlt
  have hsmallε : delta ε < m := by
    apply hsmall
    · simpa [Real.dist_eq, abs_of_pos hε] using hεlt
    · exact hε
  have hleft : delta ε < r0 / 2 := lt_of_lt_of_le hsmallε (min_le_left _ _)
  have hright : delta ε < rtilde / 16 := lt_of_lt_of_le hsmallε (min_le_right _ _)
  constructor <;> [nlinarith; constructor <;> nlinarith]

private theorem kineticCsLifting_openBridge {d : ℕ}
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hI : IsOpen I) (hY : IsOpen Y) :
    IsOpen ((fun c => z + P c) '' ((WithLp.toLp 2) '' (I ×ˢ Y))) := by
  let chartSet := (WithLp.toLp 2) '' (I ×ˢ Y)
  have hprod : IsOpen (I ×ˢ Y) := hI.prod hY
  have hchart : IsOpen chartSet := by
    dsimp [chartSet]
    change IsOpen ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
      (EuclideanSpace ℝ (Fin (2 * d - 1)))).symm '' (I ×ˢ Y))
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
      (EuclideanSpace ℝ (Fin (2 * d - 1)))).symm.isOpenMap (I ×ˢ Y) hprod
  have hP : IsOpen (P '' chartSet) := P.isOpenMap chartSet hchart
  have hImage : (fun c => z + P c) '' chartSet =
      Homeomorph.addLeft z '' (P '' chartSet) := by
    ext x
    simp [chartSet, Set.image_image]
  rw [hImage]
  exact (Homeomorph.addLeft z).isOpenMap _ hP



/-- Fixed separator data extracted from the access geometry for equation (cp:eq:kinetic-cs-lifting).
-/
theorem kineticCsLiftingAccessSeparator {d : ℕ}
    (U : GKEK.Pos d → ℝ) (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (r Hstar : ℝ) (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (N A B : Set (GKEK.Phase d)) (phi₀ : ℝ → ℝ) (scMinus scPlus : ℝ)
    (hAccess : AccessGeometry U z P g G r Hstar I Y N A B phi₀ scMinus scPlus) :
    ∃ zeta : GKEK.Phase d → ℝ,
      HasCompactSupport zeta ∧ ContDiff ℝ 2 zeta ∧
      (∀ x, zeta x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ A, zeta x = 1) ∧ (∀ x ∈ B, zeta x = 0) ∧
      (∃ OA OB : Set (GKEK.Phase d), IsOpen OA ∧ IsOpen OB ∧
        A ⊆ OA ∧ B ⊆ OB ∧ Disjoint OA OB ∧
        (∀ x ∈ OA, zeta x = 1) ∧ (∀ x ∈ OB, zeta x = 0)) ∧
      (∀ s ∈ I, ∀ y ∈ Y, zeta (z + P (WithLp.toLp 2 (s, y))) = phi₀ s) ∧
      tsupport (gradient zeta) \ N ⊆ {x | Hstar + r / 4 ≤ GKEK.ham U x} := by
  rcases hAccess with ⟨tMinus, sMinus, sPlus, tPlus,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    Ψ, Ψinv, O, V, zeta, hTermNeighborhoods, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hZetaCompact, hZetaSmooth, hZetaRange, hZetaBridge, hZetaGradient, _⟩
  rcases hTermNeighborhoods with ⟨OA, OB, hOAopen, hOBopen, hAsub, hBsub,
    hDisjoint, hOA, hOB⟩
  refine ⟨zeta, hZetaCompact, ?_, hZetaRange,
    (fun x hx => hOA x (hAsub hx)), (fun x hx => hOB x (hBsub hx)),
    ⟨OA, OB, hOAopen, hOBopen, hAsub, hBsub, hDisjoint, hOA, hOB⟩,
    hZetaBridge, hZetaGradient⟩
  simpa only [contDiffOn_univ] using hZetaSmooth

private theorem kineticCsLifting_convexCombination_range
    (a b c : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    a + b * (c - a) ∈ Set.Icc (0 : ℝ) 1 := by
  have hrewrite : a + b * (c - a) = (1 - b) * a + b * c := by ring
  rw [hrewrite]
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hb.2) ha.1)
      (mul_nonneg hb.1 hc.1)
  · calc
      (1 - b) * a + b * c ≤ (1 - b) * 1 + b * 1 :=
        add_le_add
          (mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.mpr hb.2))
          (mul_le_mul_of_nonneg_left hc.2 hb.1)
      _ = 1 := by ring

private theorem kineticCsLifting_range
    {d : ℕ} (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (chi : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (fLong phi₀ : ℝ → ℝ) (zeta : GKEK.Phase d → ℝ)
    (hchi : ∀ y, chi y ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ s, fLong s ∈ Set.Icc (0 : ℝ) 1)
    (hphi : ∀ s, phi₀ s ∈ Set.Icc (0 : ℝ) 1)
    (hzeta : ∀ x, zeta x ∈ Set.Icc (0 : ℝ) 1) :
    ∀ x, kineticCsLifting z P I Y chi fLong phi₀ zeta x ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  intro x
  let N : Set (GKEK.Phase d) :=
    (fun c => z + P c) '' ((WithLp.toLp 2) '' (I ×ˢ Y))
  change (if x ∈ N then
      let c := P.symm (x - z)
      let sy := WithLp.ofLp c
      phi₀ sy.1 + chi sy.2 * (fLong sy.1 - phi₀ sy.1)
    else zeta x) ∈ Set.Icc (0 : ℝ) 1
  by_cases hx : x ∈ N
  · rw [ite_eq_left hx]
    exact kineticCsLifting_convexCombination_range (phi₀ (WithLp.ofLp (P.symm (x - z))).1)
      (chi (WithLp.ofLp (P.symm (x - z))).2)
      (fLong (WithLp.ofLp (P.symm (x - z))).1)
      (hphi _) (hchi _) (hf _)
  · rw [ite_eq_right hx]
    exact hzeta x

private theorem kineticCsLifting_gluingNeighborhoods
    {E : Type*} [TopologicalSpace E]
    (N A B : Set E) (zeta correction : E → ℝ)
    (hNopen : IsOpen N) (hTerm : ∃ OA OB : Set E,
      IsOpen OA ∧ IsOpen OB ∧ A ⊆ OA ∧ B ⊆ OB ∧ Disjoint OA OB ∧
      (∀ x ∈ OA, zeta x = 1) ∧ (∀ x ∈ OB, zeta x = 0))
    (hAB : Disjoint (A ∪ B) (closure N))
    (hsupport : tsupport correction ⊆ N) :
    ∃ OA OB Wglue : Set E,
      IsOpen OA ∧ IsOpen OB ∧ IsOpen Wglue ∧
      A ⊆ OA ∧ B ⊆ OB ∧ Disjoint OA OB ∧
      (∀ x ∈ OA, zeta x = 1) ∧ (∀ x ∈ OB, zeta x = 0) ∧
      (∀ x ∈ OA, zeta x + correction x = zeta x) ∧
      (∀ x ∈ OB, zeta x + correction x = zeta x) ∧
      frontier N ⊆ Wglue ∧
      (∀ x ∈ Wglue, zeta x + correction x = zeta x) := by
  classical
  rcases hTerm with ⟨OA₀, OB₀, hOA₀, hOB₀, hA₀, hB₀, hDisjoint, hOAval, hOBval⟩
  let W : Set E := (tsupport correction)ᶜ
  have hWopen : IsOpen W := isOpen_compl_iff.mpr (isClosed_tsupport correction)
  have hAaway : A ⊆ W := by
    intro x hx hxsupport
    have hxN : x ∈ N := hsupport hxsupport
    exact (Set.disjoint_left.mp hAB) (Or.inl hx) (subset_closure hxN)
  have hBaway : B ⊆ W := by
    intro x hx hxsupport
    have hxN : x ∈ N := hsupport hxsupport
    exact (Set.disjoint_left.mp hAB) (Or.inr hx) (subset_closure hxN)
  let OA := OA₀ ∩ W
  let OB := OB₀ ∩ W
  have hOA : IsOpen OA := hOA₀.inter hWopen
  have hOB : IsOpen OB := hOB₀.inter hWopen
  have hAsub : A ⊆ OA := fun x hx => ⟨hA₀ hx, hAaway hx⟩
  have hBsub : B ⊆ OB := fun x hx => ⟨hB₀ hx, hBaway hx⟩
  have hDisjoint' : Disjoint OA OB := by
    apply Set.disjoint_left.mpr
    intro x hxA hxB
    exact (Set.disjoint_left.mp hDisjoint) hxA.1 hxB.1
  have hFrontier : frontier N ⊆ W := by
    intro x hx hxsupport
    have hxN : x ∈ N := hsupport hxsupport
    exact (Set.disjoint_left.mp ((disjoint_frontier_iff_isOpen).2 hNopen)) hx hxN
  refine ⟨OA, OB, W, hOA, hOB, hWopen, hAsub, hBsub, hDisjoint',
    ?_, ?_, ?_, ?_, hFrontier, ?_⟩
  · intro x hx
    exact hOAval x hx.1
  · intro x hx
    exact hOBval x hx.1
  · intro x hx
    have hxzero := (notMem_tsupport_iff_eventuallyEq.mp hx.2).self_of_nhds
    simp [hxzero]
  · intro x hx
    have hxzero := (notMem_tsupport_iff_eventuallyEq.mp hx.2).self_of_nhds
    simp [hxzero]
  · intro x hx
    change x ∉ tsupport correction at hx
    have hxzero := (notMem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds
    simp [hxzero]

set_option linter.style.haveILetI false in
/-- The fixed separator admits the small-defect kinetic lift with a compactly supported `C^{1,1}`
correction, equation (cp:eq:kinetic-cs-lifting). -/
theorem kineticCsLiftingProperties {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (_hγ : 0 < γ)
    (qa qb : GKEK.Pos d) (lam : ℝ) (_hLevel : GKEK.IsLevel U qa qb lam)
    (_hStanding : GKEK.Standing U qa qb)
    (A B : Set (GKEK.Phase d))
    (_hA : GKEK.IsTerminal U lam qa A) (_hB : GKEK.IsTerminal U lam qb B)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY)
    (rtilde : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < rstar)
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (N : Set (GKEK.Phase d)) (phi₀ : ℝ → ℝ) (scMinus scPlus : ℝ)
    (hAccess : AccessGeometry U z P (selectedSaddleLongitudinalProfile hSaddle)
      (selectedSaddleTransverseProfile hSaddle) rtilde Hstar I Y N A B phi₀ scMinus scPlus)
    (theta : KineticProfileCutoff) (sMinus sPlus : ℝ)
    (hEnds : I = Set.Ioo sMinus sPlus ∧
      I = {s | (selectedSaddleLongitudinalProfile hSaddle) s < 4 * rtilde} ∧
      (selectedSaddleLongitudinalProfile hSaddle) sMinus = 4 * rtilde ∧
      (selectedSaddleLongitudinalProfile hSaddle) sPlus = 4 * rtilde)
    (chi : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (hchi : ContDiff ℝ ∞ chi ∧ HasCompactSupport chi ∧ tsupport chi ⊆ Y ∧
      (∀ y, chi y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ y, (selectedSaddleTransverseProfile hSaddle) y ≤ rtilde / 2 → chi y = 1) ∧
      (∀ y, 3 * rtilde / 4 ≤ (selectedSaddleTransverseProfile hSaddle) y → chi y = 0)) :
    let delta := selectedSaddleDefectScale hSaddle
    let profiles := fun ε => kineticCsProfileTerms theta
      (selectedSaddleLongitudinalProfile hSaddle) delta I sMinus sPlus ε
    ∃ zeta : GKEK.Phase d → ℝ,
      HasCompactSupport zeta ∧ ContDiff ℝ 2 zeta ∧
      (∀ x, zeta x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ A, zeta x = 1) ∧ (∀ x ∈ B, zeta x = 0) ∧
      (∃ OA OB : Set (GKEK.Phase d), IsOpen OA ∧ IsOpen OB ∧
        A ⊆ OA ∧ B ⊆ OB ∧ Disjoint OA OB ∧
        (∀ x ∈ OA, zeta x = 1) ∧ (∀ x ∈ OB, zeta x = 0)) ∧
      (∀ s ∈ I, ∀ y ∈ Y,
        zeta (z + P (WithLp.toLp 2 (s, y))) = phi₀ s) ∧
      tsupport (gradient zeta) \ N ⊆
        {x | Hstar + rtilde / 4 ≤ GKEK.ham U x} ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ →
        ∃ u : GKEK.Phase d → ℝ,
          u = kineticCsLifting z P I Y chi (profiles ε).2.2 phi₀ zeta ∧
          HasCompactSupport u ∧ ContDiff ℝ 1 u ∧
          (∀ x, u x ∈ Set.Icc (0 : ℝ) 1) ∧
          (∃ C, LipschitzOnWith C (fderiv ℝ u) Set.univ) ∧
          (∃ K₀, IsCompact K₀ ∧ ∀ x ∉ K₀, u x = zeta x) ∧
          (∃ OA OB : Set (GKEK.Phase d), IsOpen OA ∧ IsOpen OB ∧
            A ⊆ OA ∧ B ⊆ OB ∧ Disjoint OA OB ∧
            (∀ x ∈ OA, u x = 1) ∧ (∀ x ∈ OB, u x = 0)) ∧
          ∃ Wglue : Set (GKEK.Phase d), IsOpen Wglue ∧ frontier N ⊆ Wglue ∧
            ∀ x ∈ Wglue, u x = zeta x := by
  classical
  letI kineticCsLiftingPropertiesPhaseContinuousSMul :
      ContinuousSMul ℝ (GKEK.Phase d) := IsBoundedSMul.continuousSMul
  dsimp only
  let g := selectedSaddleLongitudinalProfile hSaddle
  let G := selectedSaddleTransverseProfile hSaddle
  let delta := selectedSaddleDefectScale hSaddle
  let r0 := selectedSaddleProfileRadius hSaddle
  let profiles := fun ε => kineticCsProfileTerms theta g delta I sMinus sPlus ε
  have hAssumptions := selectedSaddleProfileAssumptions hSaddle
  have hr0 : 0 < r0 := by simpa [r0, g, G] using hAssumptions.1
  have hgConv : ConvexOn ℝ Set.univ g := by simpa [g] using hAssumptions.2.1
  have hGConv : ConvexOn ℝ Set.univ G := by simpa [G] using hAssumptions.2.2.1
  have hgnonneg : ∀ s, 0 ≤ g s := by simpa [g] using hAssumptions.2.2.2
  have hgLip : LocallyLipschitz g := hgConv.locallyLipschitz
  have hTail := selectedSaddleProfileTail4 hSaddle
  have hgzero : g 0 = 0 := by simpa [g, r0, G] using hTail.2.1
  have hgbounded : Bornology.IsBounded {s | g s < r0} := by
    simpa [g, r0, G] using hTail.2.2.2
  have hAccessOriginal := hAccess
  rcases hAccess with ⟨_, _, _, _, _, _, _, _, _, _, _, hYprofile, hCore, hN,
    hphiSmooth, hphiRange, hphiLeft, hphiRight, _, _, _, hAvoid, _, _⟩
  rcases kineticCsLiftingAccessSeparator U z P g G rtilde Hstar I Y N A B phi₀
    scMinus scPlus hAccessOriginal with
    ⟨zeta, hZcompact, hZsmooth, hZrange, hZA, hZB, hZterms,
      hZbridge, hZgradient⟩
  have hAB : Disjoint (A ∪ B) (closure N) :=
    Set.disjoint_iff_inter_eq_empty.mpr hAvoid
  have hgcont : Continuous g := by
    have h := hgConv.continuousOn isOpen_univ
    simpa only [continuousOn_univ] using h
  have hGcont : Continuous G := by
    have h := hGConv.continuousOn isOpen_univ
    simpa only [continuousOn_univ] using h
  have hIopen : IsOpen I := by
    rw [hEnds.2.1]
    exact isOpen_lt hgcont continuous_const
  have hYopen : IsOpen Y := by
    rw [show Y = {y | G y < rtilde} from by simpa [G] using hYprofile]
    exact isOpen_lt hGcont continuous_const
  have hNopen : IsOpen N := by
    have h := kineticCsLifting_openBridge z P I Y hIopen hYopen
    simpa only [hN] using h
  have hdeltaTend : Filter.Tendsto delta (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [delta] using (selectedSaddleDefectScale_spec hSaddle).2.2.1
  obtain ⟨ε₀, hε₀, hsmall⟩ :=
    kineticCsLifting_smallEpsilon delta r0 rtilde hr0 hScale.1 hdeltaTend
  refine ⟨zeta, hZcompact, hZsmooth, hZrange, hZA, hZB, hZterms,
    hZbridge, hZgradient, ε₀, hε₀, ?_⟩
  intro ε hε hεlt
  let fLong := profiles ε |>.2.2
  have hdeltaPos : 0 < delta ε := (selectedSaddleDefectScale_spec hSaddle).1 ε hε
  have hcuts := hsmall ε hε hεlt
  rcases kineticCsLiftingProfileRegularity theta g delta I sMinus sPlus scMinus scPlus
      r0 rtilde ε hEnds.1 hEnds.2.1 hε hdeltaPos hcuts.1 hcuts.2.1 hcuts.2.2
      hCore hgLip hgnonneg hgzero hgbounded with
    ⟨hLpos, hfC1, hfDerLip, hfRange, hfLeft, hfRight, hfCoreLeft, hfCoreRight⟩
  let q : ℝ → ℝ := fun s => fLong s - phi₀ s
  have hphi1 : ContDiff ℝ 1 phi₀ := hphiSmooth.of_le (by norm_num)
  have hqC1 : ContDiff ℝ 1 q := by
    dsimp [q]
    exact hfC1.sub hphi1
  have hqSupport : Function.support q ⊆ Set.Icc scMinus scPlus := by
    intro s hs
    constructor
    · by_contra h
      have hsleft : s ≤ scMinus := le_of_lt (lt_of_not_ge h)
      have hzero : fLong s - phi₀ s = 0 := by
        have hfl : fLong s = 1 := by simpa only [fLong] using hfCoreLeft s hsleft
        rw [hfl, hphiLeft s hsleft]
        ring
      exact hs (by simpa [q] using hzero)
    · by_contra h
      have hsright : scPlus ≤ s := by
        by_contra h'
        exact h (le_of_lt (lt_of_not_ge h'))
      have hzero : fLong s - phi₀ s = 0 := by
        have hfl : fLong s = 0 := by simpa only [fLong] using hfCoreRight s hsright
        rw [hfl, hphiRight s hsright]
        ring
      exact hs (by simpa [q] using hzero)
  have hqCompact : HasCompactSupport q :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hqSupport
  obtain ⟨C₁, hfLip⟩ := hfDerLip
  obtain ⟨C₂, hphiLip⟩ := kineticCsLifting_derivLipschitz_of_smooth_tails
    phi₀ scMinus scPlus hphiSmooth hphiLeft hphiRight
  have hqDerEq : deriv q = fun s => deriv fLong s - deriv phi₀ s := by
    funext s
    dsimp [q]
    exact deriv_sub (hfC1.differentiable one_ne_zero s)
      (hphi1.differentiable one_ne_zero s)
  have hqDerLip : ∃ C, LipschitzOnWith C (deriv q) Set.univ := by
    refine ⟨C₁ + C₂, ?_⟩
    have hfLip' : LipschitzOnWith C₁ (deriv fLong) Set.univ := by
      simpa only [fLong] using hfLip
    rw [hqDerEq]
    exact hfLip'.sub hphiLip
  let correction : GKEK.Phase d → ℝ := fun x =>
    q (WithLp.ofLp (P.symm (x - z))).1 * chi (WithLp.ofLp (P.symm (x - z))).2
  rcases kineticCsLifting_chartCorrection_compactSupport z P q chi hqCompact hchi.2.1 with
    ⟨hCorrectionCompact, hCorrectionSupport⟩
  have hCorrectionRegular := kineticCsLifting_chartCorrection_regular z P q chi
    hqC1 hqDerLip hchi.1
  have hCorrectionC1 : ContDiff ℝ 1 correction := by
    simpa only [correction] using hCorrectionRegular.1
  have hCorrectionDerLoc : LocallyLipschitz (fderiv ℝ correction) := by
    simpa only [correction] using hCorrectionRegular.2
  have hqTsIcc : tsupport q ⊆ Set.Icc scMinus scPlus := by
    rw [tsupport]
    exact closure_minimal hqSupport isClosed_Icc
  have hzeroCore : 0 ∈ {s | g s < rtilde / 8} := by
    change g 0 < rtilde / 8
    rw [hgzero]
    linarith [hScale.1]
  have hzeroCore' : 0 ∈ Set.Ioo scMinus scPlus := by
    rw [hCore] at hzeroCore
    exact hzeroCore
  have hsc : scMinus < scPlus := lt_trans hzeroCore'.1 hzeroCore'.2
  have hcoreClosure : closure (Set.Ioo scMinus scPlus) =
      Set.Icc scMinus scPlus := closure_Ioo (ne_of_lt hsc)
  have hsmallClosed : IsClosed {s | g s ≤ rtilde / 8} :=
    isClosed_le hgcont continuous_const
  have hsmallClosure : closure {s | g s < rtilde / 8} ⊆
      {s | g s ≤ rtilde / 8} := by
    apply closure_minimal
    · intro s hs
      change g s < rtilde / 8 at hs
      exact le_of_lt hs
    · exact hsmallClosed
  have hqTsCore : tsupport q ⊆ closure {s | g s < rtilde / 8} := by
    intro s hs
    have hsIcc := hqTsIcc hs
    have hsClosure : s ∈ closure (Set.Ioo scMinus scPlus) := by
      rw [hcoreClosure]
      exact hsIcc
    simpa only [← hCore] using hsClosure
  have hqTsI : tsupport q ⊆ I := by
    intro s hs
    have hgs := hsmallClosure (hqTsCore hs)
    change g s ≤ rtilde / 8 at hgs
    rw [hEnds.2.1]
    change g s < 4 * rtilde
    nlinarith [hScale.1]
  have hprodSupport : tsupport q ×ˢ tsupport chi ⊆ I ×ˢ Y :=
    Set.prod_mono hqTsI hchi.2.2.1
  have hCorrectionSupportN : tsupport correction ⊆ N := by
    have himage :
        (fun c => z + P c) '' ((WithLp.toLp 2) '' (tsupport q ×ˢ tsupport chi)) ⊆ N := by
      rw [hN]
      exact Set.image_mono (Set.image_mono hprodSupport)
    exact fun x hx => himage (hCorrectionSupport hx)
  let u := kineticCsLifting z P I Y chi fLong phi₀ zeta
  have hUeq : u = fun x => zeta x + correction x := by
    funext x
    let bridge := (fun c : GKEK.Chart (2 * d - 1) => z + P c) ''
      ((WithLp.toLp 2) '' (I ×ˢ Y))
    by_cases hxN : x ∈ N
    · have hxChart : x ∈ bridge := by
        simpa only [hN] using hxN
      have hxInBridge : x ∈ bridge := hxChart
      rcases hxChart with ⟨c, hc, hxc⟩
      rcases hc with ⟨v, hv, hvc⟩
      rcases v with ⟨s, y⟩
      have hcoord : P.symm (x - z) = WithLp.toLp 2 (s, y) := by
        rw [← hxc, hvc]
        simp
      have hxEq : z + P (WithLp.toLp 2 (s, y)) = x :=
        (congrArg (fun c => z + P c) hvc).trans hxc
      have hfirstCoord : (WithLp.ofLp (P.symm (x - z))).1 = s := by
        rw [hcoord]
      have hsecondCoord : (WithLp.ofLp (P.symm (x - z))).2 = y := by
        rw [hcoord]
      have hzetaVal : zeta x = phi₀ s := by
        have hz := hZbridge s hv.1 y hv.2
        rw [hxEq] at hz
        exact hz
      have hcorrVal : correction x = (fLong s - phi₀ s) * chi y := by
        change q (WithLp.ofLp (P.symm (x - z))).1 *
          chi (WithLp.ofLp (P.symm (x - z))).2 = _
        rw [hfirstCoord, hsecondCoord]
      have huVal : u x = phi₀ s + chi y * (fLong s - phi₀ s) := by
        change (if x ∈ bridge then
          let c := P.symm (x - z)
          let sy := WithLp.ofLp c
          phi₀ sy.1 + chi sy.2 * (fLong sy.1 - phi₀ sy.1)
          else zeta x) = _
        simp [hxInBridge, hcoord]
      calc
        u x = phi₀ s + chi y * (fLong s - phi₀ s) := huVal
        _ = zeta x + correction x := by rw [hzetaVal, hcorrVal]; ring
    · have hcorr : correction x = 0 := by
        by_contra hne
        have hxs : x ∈ Function.support correction := hne
        exact hxN (hCorrectionSupportN (subset_tsupport correction hxs))
      have hxChart : x ∉ bridge := by
        intro hx
        apply hxN
        simpa only [hN] using hx
      change (if x ∈ bridge then
        let c := P.symm (x - z)
        let sy := WithLp.ofLp c
        phi₀ sy.1 + chi sy.2 * (fLong sy.1 - phi₀ sy.1)
        else zeta x) = zeta x + correction x
      simp [hxChart, hcorr]
  have hUcompact : HasCompactSupport u := by
    have hCorrCompact : HasCompactSupport correction := by
      simpa only [correction] using hCorrectionCompact
    have hsumCompact : HasCompactSupport (zeta + correction) := hZcompact.add hCorrCompact
    rw [hUeq]
    change HasCompactSupport (zeta + correction)
    exact hsumCompact
  have hUregular : ContDiff ℝ 1 u := by
    have hsum : ContDiff ℝ 1 (fun x => zeta x + correction x) :=
      (hZsmooth.of_le (by norm_num)).add hCorrectionC1
    simpa only [hUeq] using hsum
  have hUrange : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1 := by
    exact kineticCsLifting_range z P I Y chi fLong phi₀ zeta
      hchi.2.2.2.1 hfRange hphiRange hZrange
  have hUderLoc : LocallyLipschitz (fderiv ℝ u) := by
    have hZderC1 : ContDiff ℝ 1 (fderiv ℝ zeta) := by
      exact (contDiff_succ_iff_fderiv (n := 1)).mp
        (hZsmooth.of_le (by norm_num)) |>.2.2
    have hsumDer : LocallyLipschitz
        (fun x => fderiv ℝ zeta x + fderiv ℝ correction x) :=
      hZderC1.locallyLipschitz.add hCorrectionDerLoc
    have hderEq : fderiv ℝ (fun x => zeta x + correction x) =
        fun x => fderiv ℝ zeta x + fderiv ℝ correction x := by
      funext x
      exact fderiv_add
        ((hZsmooth.of_le (by norm_num)).differentiable one_ne_zero x)
        ((hCorrectionC1.differentiable one_ne_zero) x)
    have hUeq' : u = fun x => zeta x + correction x := hUeq
    simpa only [hUeq', hderEq] using hsumDer
  have hUderCompact : HasCompactSupport (fderiv ℝ u) := hUcompact.fderiv (𝕜 := ℝ)
  obtain ⟨Clip, hClip⟩ := kineticCsLifting_lipschitz_of_compactSupport
    hUderLoc hUderCompact
  rcases kineticCsLifting_gluingNeighborhoods N A B zeta correction hNopen hZterms hAB
      hCorrectionSupportN with
    ⟨OA, OB, Wglue, hOAopen, hOBopen, hWopen, hAsub, hBsub, hDisjoint,
      hOAval, hOBval, hOAcorr, hOBcorr, hFrontier, hWcorr⟩
  refine ⟨u, rfl, hUcompact, hUregular, hUrange, ⟨Clip, hClip⟩,
    ⟨tsupport correction, hCorrectionCompact, ?_⟩,
    ⟨OA, OB, hOAopen, hOBopen, hAsub, hBsub, hDisjoint, ?_, ?_⟩,
    ⟨Wglue, hWopen, hFrontier, ?_⟩⟩
  · intro x hx
    have hcorr := (notMem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds
    rw [hUeq]
    simp [hcorr]
  · intro x hx
    calc
      u x = zeta x + correction x := congrFun hUeq x
      _ = zeta x := hOAcorr x hx
      _ = 1 := hOAval x hx
  · intro x hx
    calc
      u x = zeta x + correction x := congrFun hUeq x
      _ = zeta x := hOBcorr x hx
      _ = 0 := hOBval x hx
  · intro x hx
    calc
      u x = zeta x + correction x := congrFun hUeq x
      _ = zeta x := hWcorr x hx

end GKEK.Internal.Diffusive

end
