/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
public import GeometricKineticEK.Helper.Wells.BcThmBogKernelBounds
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Smooth truncated Bogovskii averages on the unit cube
-/

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped ContDiff

namespace GKEK.Internal.Wells


private theorem iteratedFDeriv_slice
    {H A E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (O : Set A) (hO : IsOpen O) (f : H × A → E)
    (hf : ContDiffOn ℝ ∞ f (Set.univ ×ˢ O)) (a : A) (ha : a ∈ O)
    (x : H) (m : ℕ) :
    (iteratedFDeriv ℝ m f (x, a)).compContinuousLinearMap
      (fun _ => ContinuousLinearMap.inl ℝ H A) =
      iteratedFDeriv ℝ m (fun y => f (y, a)) x := by
  let c : H × A := (0, a)
  let shift : H × A → H × A := fun z => z + c
  let S : Set (H × A) := {z | shift z ∈ Set.univ ×ˢ O}
  let fs : H × A → E := fun z => f (shift z)
  have hS : IsOpen S := by
    apply IsOpen.preimage (by fun_prop)
    exact isOpen_univ.prod hO
  have hfs : ContDiffOn ℝ ∞ fs S := by
    apply hf.comp (by fun_prop)
    intro z hz
    exact hz
  have hpre : (ContinuousLinearMap.inl ℝ H A) ⁻¹' S = Set.univ := by
    ext y
    change shift (ContinuousLinearMap.inl ℝ H A y) ∈ Set.univ ×ˢ O ↔ y ∈ Set.univ
    simpa [shift, c] using ha
  have hxS : (ContinuousLinearMap.inl ℝ H A) x ∈ S := by
    change shift (ContinuousLinearMap.inl ℝ H A x) ∈ Set.univ ×ˢ O
    simpa [shift, c] using ha
  have hcomp0 := (ContinuousLinearMap.inl ℝ H A).iteratedFDerivWithin_comp_right
    hfs hS.uniqueDiffOn (by simp [hpre])
    (x := x) hxS (i := m) (by simp)
  have hcomp : iteratedFDerivWithin ℝ m (fs ∘ ⇑(ContinuousLinearMap.inl ℝ H A)) Set.univ x =
      (iteratedFDerivWithin ℝ m fs S
        ((ContinuousLinearMap.inl ℝ H A) x)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ H A) := by
    simpa [hpre] using hcomp0
  have hright : iteratedFDerivWithin ℝ m fs S
      ((ContinuousLinearMap.inl ℝ H A) x) = iteratedFDeriv ℝ m f (x, a) := by
    rw [iteratedFDerivWithin_of_isOpen m hS hxS]
    change iteratedFDeriv ℝ m (fun z : H × A => f (z + (0, a))) (x, 0) = _
    rw [iteratedFDeriv_comp_add_right]
    simp
  have hleft : iteratedFDeriv ℝ m (fs ∘ ⇑(ContinuousLinearMap.inl ℝ H A)) x =
      iteratedFDeriv ℝ m (fun y => f (y, a)) x := by
    congr 1
    funext y
    simp [fs, shift, c]
  rw [iteratedFDerivWithin_univ] at hcomp
  rw [hright] at hcomp
  rw [hleft] at hcomp
  exact hcomp.symm

private theorem paramIntegral_iteratedFDeriv
    {H A : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [MeasurableSpace A]
    [OpensMeasurableSpace A]
    {μ : Measure A} {O k s : Set A}
    (hO : IsOpen O) (hk : IsCompact k) (hkO : k ⊆ O) (hsk : s ⊆ k)
    (hsmeas : MeasurableSet s) (hsfin : μ s ≠ ⊤)
    (hssep : TopologicalSpace.IsSeparable s)
    (F : H → A → ℝ)
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Set.univ ×ˢ O))
    (x : H) (hball : IsCompact (Metric.closedBall x 1)) (m : ℕ) :
    iteratedFDeriv ℝ m (fun z => ∫ a in s, F z a ∂μ) x =
      ∫ a in s, iteratedFDeriv ℝ m (fun z => F z a) x ∂μ := by
  let u : Set H := Metric.ball x 1
  let dom : Set (H × A) := Set.univ ×ˢ O
  let p : (H × A) → FormalMultilinearSeries ℝ (H × A) ℝ :=
    ftaylorSeriesWithin ℝ (Function.uncurry F) dom
  have hu : IsOpen u := Metric.isOpen_ball
  have hdom : IsOpen dom := isOpen_univ.prod hO
  have hTaylor : HasFTaylorSeriesUpToOn (∞ : ℕ∞ω) (Function.uncurry F) p dom := by
    simpa [p, dom] using hF.ftaylorSeriesWithin hdom.uniqueDiffOn
  have hpcont (i : ℕ) : ContinuousOn (fun w => p w i) dom := by
    simpa [p, dom, ftaylorSeriesWithin] using
      hF.continuousOn_iteratedFDerivWithin (m := i) (by simp) hdom.uniqueDiffOn
  have hboundExists (i : ℕ) : ∃ C : ℝ, ∀ w ∈ Metric.closedBall x 1 ×ˢ k,
      ‖p w i‖ ≤ C :=
    (hball.prod hk).exists_bound_of_continuousOn
      ((hpcont i).mono (Set.prod_mono (by intro z hz; exact Set.mem_univ _ ) hkO))
  let C : ℕ → ℝ := fun i => Classical.choose (hboundExists i)
  have hC (i : ℕ) : ∀ w ∈ Metric.closedBall x 1 ×ˢ k, ‖p w i‖ ≤ C i :=
    Classical.choose_spec (hboundExists i)
  have hBound : ∀ z ∈ u, ∀ a ∈ s, ∀ i : ℕ, (i : ℕ∞ω) ≤ ∞ → ‖p (z, a) i‖ ≤ C i := by
    intro z hz a ha i hi
    apply hC i
    refine ⟨Metric.mem_closedBall.mpr (le_of_lt (Metric.mem_ball.mp hz)), hsk ha⟩
  have hTaylorInt := hasFTaylorSeriesUpToOn_setIntegral_of_le_const
    (𝕜 := ℝ) (s := u) (t := s) (n := (∞ : ℕ∞ω)) (C := C)
    (μ := μ) (F := F) (p := p) hu hssep hsmeas hsfin
    (hTaylor.mono (Set.prod_mono (by intro z hz; trivial) (hsk.trans hkO))) hBound
  have hxball : x ∈ u := Metric.mem_ball_self (by norm_num)
  have hderivTaylor := hTaylorInt.eq_iteratedFDerivWithin_of_uniqueDiffOn
    (m := m) (by simp) hu.uniqueDiffOn hxball
  rw [iteratedFDerivWithin_of_isOpen m hu hxball] at hderivTaylor
  rw [← hderivTaylor]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hsmeas] with a has
  have haO : a ∈ O := hkO (hsk has)
  have hpa : p (x, a) m = iteratedFDeriv ℝ m (Function.uncurry F) (x, a) := by
    have h := hTaylor.eq_iteratedFDerivWithin_of_uniqueDiffOn
      (x := (x, a)) (m := m) (by simp) hdom.uniqueDiffOn (by simp [dom, haO])
    rw [iteratedFDerivWithin_of_isOpen m hdom (by simp [dom, haO])] at h
    exact h
  have hslice := iteratedFDeriv_slice O hO (Function.uncurry F)
    (by simpa [dom] using hF) a haO x m
  simpa [p, hpa] using hslice

private theorem iteratedFDeriv_segment_profile
    {d : ℕ} (φ : GKEK.Pos d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (t : ℝ) (y x : GKEK.Pos d) (m : ℕ) :
    iteratedFDeriv ℝ m (fun z => φ (y + t⁻¹ • (z - y))) x =
      (t⁻¹) ^ m • iteratedFDeriv ℝ m φ (y + t⁻¹ • (x - y)) := by
  let c : GKEK.Pos d := y - t⁻¹ • y
  let φc : GKEK.Pos d → ℝ := fun z => φ (c + z)
  have hφc : ContDiff ℝ ∞ φc := by fun_prop
  have hfun : (fun z => φ (y + t⁻¹ • (z - y))) = fun z => φc (t⁻¹ • z) := by
    funext z
    congr 1
    dsimp [φc, c]
    rw [smul_sub]
    abel
  rw [hfun, iteratedFDeriv_comp_const_smul (i := m) (a := t⁻¹)
    (hφc.of_le (by simp))]
  change (t⁻¹) ^ m • iteratedFDeriv ℝ m (fun z => φ (c + z)) (t⁻¹ • x) = _
  rw [iteratedFDeriv_comp_add_left (𝕜 := ℝ) m c (t⁻¹ • x)]
  congr 2
  dsimp [c]
  rw [smul_sub]
  abel

private theorem bogAverage_joint_smooth
    {d : ℕ} (profile h : GKEK.Pos d → ℝ)
    (hprofile : ContDiff ℝ ∞ profile) (hh : ContDiff ℝ ∞ h) :
    ContDiffOn ℝ ∞
      (fun z : GKEK.Pos d × (ℝ × GKEK.Pos d) =>
        profile (z.2.2 + z.2.1⁻¹ • (z.1 - z.2.2)) * h z.2.2 / z.2.1 ^ d)
      (Set.univ ×ˢ (Set.Ioi 0 ×ˢ Set.univ)) := by
  fun_prop (disch := aesop)

private theorem iteratedFDeriv_segment_weighted
    {d : ℕ} (profile h : GKEK.Pos d → ℝ)
    (hprofile : ContDiff ℝ ∞ profile)
    (t : ℝ) (y x : GKEK.Pos d) (m : ℕ)
    (v : Fin m → GKEK.Pos d) :
    iteratedFDeriv ℝ m
      (fun z : GKEK.Pos d => profile (y + t⁻¹ • (z-y)) * h y / t ^ d) x v =
        (t⁻¹) ^ m * iteratedFDeriv ℝ m profile (y + t⁻¹ • (x-y)) v * h y / t ^ d := by
  let f : GKEK.Pos d → ℝ := fun z => profile (y + t⁻¹ • (z-y))
  have hf : ContDiff ℝ ∞ f := by fun_prop
  have hfAt : ContDiffAt ℝ (m : ℕ∞ω) f x := hf.contDiffAt.of_le (by simp)
  have hmul := iteratedFDeriv_smul_const_apply
    (𝕜 := ℝ) (i := m) (f := f) (v := h y / t ^ d) hfAt
  have hprof := iteratedFDeriv_segment_profile profile hprofile t y x m
  have hprofv := congrArg (fun D => D v) hprof
  have hfun : (fun z : GKEK.Pos d => profile (y + t⁻¹ • (z-y)) * h y / t ^ d) =
      fun z => f z * (h y / t ^ d) := by
    funext z
    simp [f]
    ring
  rw [hfun]
  calc
    iteratedFDeriv ℝ m (fun z : GKEK.Pos d => f z * (h y / t ^ d)) x v
        = (iteratedFDeriv ℝ m (fun z => f z • (h y / t ^ d)) x) v := by rfl
    _ = ((ContinuousLinearMap.id ℝ ℝ).smulRight (h y / t ^ d)
          |>.compContinuousMultilinearMap (iteratedFDeriv ℝ m f x)) v := by rw [hmul]
    _ = (t⁻¹) ^ m * iteratedFDeriv ℝ m profile (y + t⁻¹ • (x-y)) v * h y / t ^ d := by
      have hv : iteratedFDeriv ℝ m f x v = (t⁻¹) ^ m *
          iteratedFDeriv ℝ m profile (y + t⁻¹ • (x-y)) v := by
        simpa [f] using hprofv
      simp [ContinuousLinearMap.smulRight_apply, hv, smul_eq_mul]
      ring

private def unitBogCube {d : ℕ} : Set (GKEK.Pos d) :=
  {x | ∀ i : Fin d, |x i| < 1 / 2}

private theorem unitBogCube_open {d : ℕ} : IsOpen (unitBogCube (d := d)) := by
  have hEq : unitBogCube = ⋂ i : Fin d, {x : GKEK.Pos d | x i ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)} := by
    ext x
    simp [unitBogCube, abs_lt]
  rw [hEq]
  apply isOpen_iInter_of_finite
  intro i
  change IsOpen ((fun x : GKEK.Pos d => x i) ⁻¹' Set.Ioo (-(1 / 2 : ℝ)) (1 / 2))
  have hIoo : IsOpen (Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) := isOpen_Ioo
  have hcoord : Continuous (fun x : GKEK.Pos d => x i) := by
    simpa using (PiLp.continuous_apply (2 : ENNReal) (fun _ : Fin d => ℝ) i)
  exact hcoord.isOpen_preimage _ hIoo

private theorem unitBogCube_measurable {d : ℕ} : MeasurableSet (unitBogCube (d := d)) :=
  unitBogCube_open.measurableSet

private theorem unitBogCube_setIntegral_support_eq
    {d : ℕ} (h : GKEK.Pos d → ℝ) (hh_support : tsupport h ⊆ unitBogCube)
    (a : GKEK.Pos d → ℝ) :
    ∫ y in unitBogCube, a y * h y ∂volume =
      ∫ y in tsupport h, a y * h y ∂volume := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero unitBogCube_measurable hh_support
  intro y hy
  simp [image_eq_zero_of_notMem_tsupport hy.2]

private def bogAverageFn {d : ℕ} (J : Set ℝ) (profile h : GKEK.Pos d → ℝ) :
    GKEK.Pos d → ℝ := fun x =>
      ∫ t in J, (∫ y in unitBogCube,
        profile (y + t⁻¹ • (x-y)) * h y ∂volume) / t ^ d ∂volume

private def bogAverageIntegrand {d : ℕ} (profile h : GKEK.Pos d → ℝ) :
    GKEK.Pos d → (ℝ × GKEK.Pos d) → ℝ := fun x a =>
      profile (a.2 + a.1⁻¹ • (x-a.2)) * h a.2 / a.1 ^ d

set_option maxHeartbeats 400000 in -- Product-space differentiability expands substantial instance data.
private theorem bogAverageFn_eq_prodIntegral
    {d : ℕ} (ε : ℝ) (hε : 0 < ε) (J : Set ℝ)
    (hJ : J ⊆ Set.Icc ε 1) (hJmeas : MeasurableSet J)
    (profile h : GKEK.Pos d → ℝ)
    (hprofile_smooth : ContDiff ℝ ∞ profile)
    (_hprofile_compact : HasCompactSupport profile)
    (_hprofile_support : tsupport profile ⊆ Metric.ball (0 : GKEK.Pos d) (1 / 2))
    (hh_smooth : ContDiff ℝ ∞ h) (hh_compact : HasCompactSupport h)
    (hh_support : tsupport h ⊆ unitBogCube) (x : GKEK.Pos d) :
    bogAverageFn J profile h x =
      ∫ a in J ×ˢ tsupport h, bogAverageIntegrand profile h x a ∂(volume.prod volume) := by
  let O : Set (ℝ × GKEK.Pos d) := Set.Ioi 0 ×ˢ Set.univ
  let k : Set (ℝ × GKEK.Pos d) := Set.Icc ε 1 ×ˢ tsupport h
  let s : Set (ℝ × GKEK.Pos d) := J ×ˢ tsupport h
  have hk : IsCompact k := isCompact_Icc.prod hh_compact
  have hkO : k ⊆ O := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    exact ⟨lt_of_lt_of_le hε ht.1, Set.mem_univ _⟩
  have hsk : s ⊆ k := Set.prod_mono hJ (Subset.rfl)
  have hsmeas : MeasurableSet s := hJmeas.prod (isClosed_tsupport h).measurableSet
  have hsfin : (volume.prod volume) s ≠ ⊤ := by
    apply ne_of_lt
    calc
      (volume.prod volume) s ≤ (volume.prod volume) k := measure_mono hsk
      _ < ⊤ := hk.measure_lt_top
  have hssep : TopologicalSpace.IsSeparable s := hk.isSeparable.mono hsk
  have hjoint : ContDiffOn ℝ ∞ (Function.uncurry (bogAverageIntegrand profile h))
      (Set.univ ×ˢ O) := by
    change ContDiffOn ℝ ∞
      (fun z : GKEK.Pos d × (ℝ × GKEK.Pos d) =>
        profile (z.2.2 + z.2.1⁻¹ • (z.1-z.2.2)) * h z.2.2 / z.2.1 ^ d)
      (Set.univ ×ˢ (Set.Ioi 0 ×ˢ Set.univ))
    exact bogAverage_joint_smooth profile h hprofile_smooth hh_smooth
  have hjointK : ContDiffOn ℝ ∞ (Function.uncurry (bogAverageIntegrand profile h))
      (Set.univ ×ˢ k) := hjoint.mono (Set.prod_mono (by intro z hz; trivial) hkO)
  have hfiniteIntegral (x : GKEK.Pos d) :
      IntegrableOn (bogAverageIntegrand profile h x) s (volume.prod volume) := by
    have hcont : ContinuousOn (bogAverageIntegrand profile h x) k := by
      change ContinuousOn
        (fun a : ℝ × GKEK.Pos d =>
          profile (a.2 + a.1⁻¹ • (x-a.2)) * h a.2 / a.1 ^ d) k
      have htC : ContinuousOn (fun a : ℝ × GKEK.Pos d => a.1) k :=
        continuous_fst.continuousOn
      have hyC : ContinuousOn (fun a : ℝ × GKEK.Pos d => a.2) k :=
        continuous_snd.continuousOn
      have htpos : ∀ a ∈ k, 0 < a.1 := fun a ha => lt_of_lt_of_le hε ha.1.1
      have htInv : ContinuousOn (fun a : ℝ × GKEK.Pos d => a.1⁻¹) k :=
        htC.inv₀ (fun a ha => (htpos a ha).ne')
      have hxmy : ContinuousOn (fun a : ℝ × GKEK.Pos d => x - a.2) k :=
        continuousOn_const.sub hyC
      have harg : ContinuousOn
          (fun a : ℝ × GKEK.Pos d => a.2 + a.1⁻¹ • (x-a.2)) k :=
        hyC.add (htInv.smul hxmy)
      have hprof : ContinuousOn
          (fun a : ℝ × GKEK.Pos d => profile (a.2 + a.1⁻¹ • (x-a.2))) k :=
        hprofile_smooth.continuous.continuousOn.comp harg
          (by intro a ha; exact Set.mem_univ _)
      have hh : ContinuousOn (fun a : ℝ × GKEK.Pos d => h a.2) k :=
        hh_smooth.continuous.continuousOn.comp hyC
          (by intro a ha; exact Set.mem_univ _)
      have hden : ContinuousOn (fun a : ℝ × GKEK.Pos d => a.1 ^ d) k := htC.pow d
      exact (hprof.mul hh).div hden (fun a ha => pow_ne_zero _ (htpos a ha).ne')
    exact (hcont.integrableOn_compact hk).mono_set hsk
  calc
    bogAverageFn J profile h x =
        ∫ t in J, ∫ y in tsupport h,
          bogAverageIntegrand profile h x (t, y) ∂volume ∂volume := by
      change (∫ t in J, (∫ y in unitBogCube,
          profile (y + t⁻¹ • (x-y)) * h y ∂volume) / t ^ d ∂volume) = _
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hJmeas] with t ht
      have hinner :
          ∫ y in tsupport h,
            profile (y + t⁻¹ • (x-y)) * h y / t ^ d ∂volume =
          (∫ y in unitBogCube, profile (y + t⁻¹ • (x-y)) * h y ∂volume) / t ^ d := by
        rw [integral_div]
        exact congrArg (fun z : ℝ => z / t ^ d)
          (unitBogCube_setIntegral_support_eq h hh_support
            (fun y => profile (y + t⁻¹ • (x-y)))).symm
      exact hinner.symm
    _ = ∫ a in J ×ˢ tsupport h,
          bogAverageIntegrand profile h x a ∂(volume.prod volume) :=
        (setIntegral_prod (fun a => bogAverageIntegrand profile h x a)
          (hfiniteIntegral x)).symm

set_option maxHeartbeats 400000 in -- The parametric-integral theorem elaborates compact Taylor bounds.
private theorem bogAverageFn_smooth
    {d : ℕ} (ε : ℝ) (hε : 0 < ε) (J : Set ℝ)
    (hJ : J ⊆ Set.Icc ε 1) (hJmeas : MeasurableSet J)
    (profile h : GKEK.Pos d → ℝ)
    (hprofile_smooth : ContDiff ℝ ∞ profile)
    (hprofile_compact : HasCompactSupport profile)
    (hprofile_support : tsupport profile ⊆ Metric.ball (0 : GKEK.Pos d) (1 / 2))
    (hh_smooth : ContDiff ℝ ∞ h) (hh_compact : HasCompactSupport h)
    (hh_support : tsupport h ⊆ unitBogCube) :
    ContDiff ℝ ∞ (bogAverageFn J profile h) := by
  let O : Set (ℝ × GKEK.Pos d) := Set.Ioi 0 ×ˢ Set.univ
  let k : Set (ℝ × GKEK.Pos d) := Set.Icc ε 1 ×ˢ tsupport h
  let s : Set (ℝ × GKEK.Pos d) := J ×ˢ tsupport h
  have hk : IsCompact k := isCompact_Icc.prod hh_compact
  have hkO : k ⊆ O := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    exact ⟨lt_of_lt_of_le hε ht.1, Set.mem_univ _⟩
  have hsk : s ⊆ k := Set.prod_mono hJ (Subset.rfl)
  have hsfin : (volume.prod volume) s ≠ ⊤ := by
    apply ne_of_lt
    exact (measure_mono hsk).trans_lt hk.measure_lt_top
  have hjoint : ContDiffOn ℝ ∞ (Function.uncurry (bogAverageIntegrand profile h))
      (Set.univ ×ˢ O) := by
    change ContDiffOn ℝ ∞
      (fun z : GKEK.Pos d × (ℝ × GKEK.Pos d) =>
        profile (z.2.2 + z.2.1⁻¹ • (z.1-z.2.2)) * h z.2.2 / z.2.1 ^ d)
      (Set.univ ×ˢ (Set.Ioi 0 ×ˢ Set.univ))
    exact bogAverage_joint_smooth profile h hprofile_smooth hh_smooth
  have hjointK : ContDiffOn ℝ ∞ (Function.uncurry (bogAverageIntegrand profile h))
      (Set.univ ×ˢ k) := hjoint.mono (Set.prod_mono (by intro z hz; trivial) hkO)
  have hparam : ContDiff ℝ ∞ (fun x =>
      ∫ a in s, bogAverageIntegrand profile h x a ∂(volume.prod volume)) := by
    exact contDiffOn_univ.1 <|
      ContDiffOn.parametric_integral isOpen_univ hk hsk hjointK hsfin
  have hEq : bogAverageFn J profile h = fun x =>
      ∫ a in s, bogAverageIntegrand profile h x a ∂(volume.prod volume) := by
    funext x
    exact bogAverageFn_eq_prodIntegral ε hε J hJ hJmeas profile h
      hprofile_smooth hprofile_compact hprofile_support hh_smooth hh_compact hh_support x
  rw [hEq]
  exact hparam

private theorem paramIntegral_iteratedFDeriv_apply_test
    {H A : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [MeasurableSpace A]
    [OpensMeasurableSpace A] [T2Space A]
    [TopologicalSpace.PseudoMetrizableSpace A]
    {μ : Measure A} {O k s : Set A}
    [IsFiniteMeasureOnCompacts μ]
    (hO : IsOpen O) (hk : IsCompact k) (hkO : k ⊆ O) (hsk : s ⊆ k)
    (hsmeas : MeasurableSet s) (hsfin : μ s ≠ ⊤)
    (hssep : TopologicalSpace.IsSeparable s)
    (F : H → A → ℝ)
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Set.univ ×ˢ O))
    (x : H) (hball : IsCompact (Metric.closedBall x 1))
    (m : ℕ) (v : Fin m → H) :
    (iteratedFDeriv ℝ m (fun z => ∫ a in s, F z a ∂μ) x) v =
      ∫ a in s, (iteratedFDeriv ℝ m (fun z => F z a) x) v ∂μ := by
  have hCLM := paramIntegral_iteratedFDeriv hO hk hkO hsk hsmeas hsfin hssep F hF x hball m
  let dom : Set (H × A) := Set.univ ×ˢ O
  have hdom : IsOpen dom := isOpen_univ.prod hO
  have hjointD : ContinuousOn
      (fun w : H × A => iteratedFDeriv ℝ m (Function.uncurry F) w) dom := by
    have hwithin := hF.continuousOn_iteratedFDerivWithin (m := m) (by simp)
      hdom.uniqueDiffOn
    apply hwithin.congr
    intro w hw
    exact (iteratedFDerivWithin_of_isOpen m hdom hw).symm
  have hmap : ContinuousOn (fun a : A => (x,a)) k := by fun_prop
  have hmaps : MapsTo (fun a : A => (x,a)) k dom := by
    intro a ha
    exact ⟨Set.mem_univ _, hkO ha⟩
  have hjointCurve := hjointD.comp hmap hmaps
  have hcompose : Continuous
      (fun D : ContinuousMultilinearMap ℝ (fun _ : Fin m => H × A) ℝ =>
        D.compContinuousLinearMap (fun _ => ContinuousLinearMap.inl ℝ H A)) := by
    fun_prop
  have hcontD : ContinuousOn
      (fun a : A => iteratedFDeriv ℝ m (fun z => F z a) x) k := by
    have hc : ContinuousOn
        (fun a : A =>
          (iteratedFDeriv ℝ m (Function.uncurry F) (x,a)).compContinuousLinearMap
            (fun _ => ContinuousLinearMap.inl ℝ H A)) k :=
      hcompose.comp_continuousOn hjointCurve
    apply hc.congr
    intro a ha
    exact (iteratedFDeriv_slice O hO (Function.uncurry F)
      (by simpa [dom] using hF) a (hkO ha) x m).symm
  have hDint : IntegrableOn
      (fun a : A => iteratedFDeriv ℝ m (fun z => F z a) x) s μ :=
    (hcontD.integrableOn_compact hk).mono_set hsk
  have hEval := ContinuousMultilinearMap.integral_apply hDint.integrable v
  calc
    (iteratedFDeriv ℝ m (fun z => ∫ a in s, F z a ∂μ) x) v =
        (∫ a in s, iteratedFDeriv ℝ m (fun z => F z a) x ∂μ) v :=
      congrArg (fun D => D v) hCLM
    _ = ∫ a in s, (iteratedFDeriv ℝ m (fun z => F z a) x) v ∂μ := by
      exact hEval

private def bogAverageDerivativeIntegrand {d : ℕ} (profile h : GKEK.Pos d → ℝ)
    (m : ℕ) (v : Fin m → GKEK.Pos d) : GKEK.Pos d → (ℝ × GKEK.Pos d) → ℝ :=
  fun x a => (a.1⁻¹) ^ m *
    iteratedFDeriv ℝ m profile (a.2 + a.1⁻¹ • (x-a.2)) v * h a.2 / a.1 ^ d

set_option maxHeartbeats 400000 in -- The order-indexed Taylor bound needs this elaboration cap.
private theorem bogAverageFn_iteratedFDeriv
    {d : ℕ} (ε : ℝ) (hε : 0 < ε) (J : Set ℝ)
    (hJ : J ⊆ Set.Icc ε 1) (hJmeas : MeasurableSet J)
    (profile h : GKEK.Pos d → ℝ)
    (hprofile_smooth : ContDiff ℝ ∞ profile)
    (hprofile_compact : HasCompactSupport profile)
    (hprofile_support : tsupport profile ⊆ Metric.ball (0 : GKEK.Pos d) (1 / 2))
    (hh_smooth : ContDiff ℝ ∞ h) (hh_compact : HasCompactSupport h)
    (hh_support : tsupport h ⊆ unitBogCube)
    (m : ℕ) (v : Fin m → GKEK.Pos d) (x : GKEK.Pos d) :
    iteratedFDeriv ℝ m (bogAverageFn J profile h) x v =
      ∫ t in J, (∫ y in unitBogCube,
        (t⁻¹) ^ m * iteratedFDeriv ℝ m profile
          (y + t⁻¹ • (x-y)) v * h y ∂volume) / t ^ d ∂volume := by
  let O : Set (ℝ × GKEK.Pos d) := Set.Ioi 0 ×ˢ Set.univ
  let k : Set (ℝ × GKEK.Pos d) := Set.Icc ε 1 ×ˢ tsupport h
  let s : Set (ℝ × GKEK.Pos d) := J ×ˢ tsupport h
  have hk : IsCompact k := isCompact_Icc.prod hh_compact
  have hkO : k ⊆ O := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    exact ⟨lt_of_lt_of_le hε ht.1, Set.mem_univ _⟩
  have hsk : s ⊆ k := Set.prod_mono hJ (Subset.rfl)
  have hsmeas : MeasurableSet s := hJmeas.prod (isClosed_tsupport h).measurableSet
  have hsfin : (volume.prod volume) s ≠ ⊤ := by
    apply ne_of_lt
    exact (measure_mono hsk).trans_lt hk.measure_lt_top
  have hjoint : ContDiffOn ℝ ∞ (Function.uncurry (bogAverageIntegrand profile h))
      (Set.univ ×ˢ O) := by
    change ContDiffOn ℝ ∞
      (fun z : GKEK.Pos d × (ℝ × GKEK.Pos d) =>
        profile (z.2.2 + z.2.1⁻¹ • (z.1-z.2.2)) * h z.2.2 / z.2.1 ^ d)
      (Set.univ ×ˢ (Set.Ioi 0 ×ˢ Set.univ))
    exact bogAverage_joint_smooth profile h hprofile_smooth hh_smooth
  have hEq : bogAverageFn J profile h = fun z =>
      ∫ a in s, bogAverageIntegrand profile h z a ∂(volume.prod volume) := by
    funext z
    exact bogAverageFn_eq_prodIntegral ε hε J hJ hJmeas profile h
      hprofile_smooth hprofile_compact hprofile_support hh_smooth hh_compact hh_support z
  have hderivInt (x : GKEK.Pos d) :
      IntegrableOn (bogAverageDerivativeIntegrand profile h m v x) s
        (volume.prod volume) := by
    have htC : ContinuousOn (fun a : ℝ × GKEK.Pos d => a.1) k := continuous_fst.continuousOn
    have hyC : ContinuousOn (fun a : ℝ × GKEK.Pos d => a.2) k := continuous_snd.continuousOn
    have htpos : ∀ a ∈ k, 0 < a.1 := fun a ha => lt_of_lt_of_le hε ha.1.1
    have htInv : ContinuousOn (fun a : ℝ × GKEK.Pos d => a.1⁻¹) k :=
      htC.inv₀ (fun a ha => (htpos a ha).ne')
    have hxmy : ContinuousOn (fun a : ℝ × GKEK.Pos d => x - a.2) k :=
      continuousOn_const.sub hyC
    have harg : ContinuousOn
        (fun a : ℝ × GKEK.Pos d => a.2 + a.1⁻¹ • (x-a.2)) k :=
      hyC.add (htInv.smul hxmy)
    have hD : Continuous fun z : GKEK.Pos d => iteratedFDeriv ℝ m profile z :=
      hprofile_smooth.continuous_iteratedFDeriv (by simp)
    have hDv : Continuous fun z : GKEK.Pos d => iteratedFDeriv ℝ m profile z v := by
      fun_prop
    have hDarg : ContinuousOn
        (fun a : ℝ × GKEK.Pos d => iteratedFDeriv ℝ m profile
          (a.2 + a.1⁻¹ • (x-a.2)) v) k :=
      hDv.continuousOn.comp harg (by intro a ha; exact Set.mem_univ _)
    have hh : ContinuousOn (fun a : ℝ × GKEK.Pos d => h a.2) k :=
      hh_smooth.continuous.continuousOn.comp hyC (by intro a ha; exact Set.mem_univ _)
    have hpowInv : ContinuousOn (fun a : ℝ × GKEK.Pos d => (a.1⁻¹) ^ m) k := htInv.pow m
    have hden : ContinuousOn (fun a : ℝ × GKEK.Pos d => a.1 ^ d) k := htC.pow d
    have hcont : ContinuousOn (bogAverageDerivativeIntegrand profile h m v x) k := by
      change ContinuousOn
        (fun a : ℝ × GKEK.Pos d =>
          (a.1⁻¹) ^ m * iteratedFDeriv ℝ m profile
            (a.2 + a.1⁻¹ • (x-a.2)) v * h a.2 / a.1 ^ d) k
      exact ((hpowInv.mul hDarg).mul hh).div hden
        (fun a ha => pow_ne_zero _ (htpos a ha).ne')
    exact (hcont.integrableOn_compact hk).mono_set hsk
  have hprodToNested :
      (∫ a in s, bogAverageDerivativeIntegrand profile h m v x a ∂(volume.prod volume)) =
        ∫ t in J, ∫ y in tsupport h,
          bogAverageDerivativeIntegrand profile h m v x (t,y) ∂volume ∂volume :=
    setIntegral_prod (fun a => bogAverageDerivativeIntegrand profile h m v x a) (hderivInt x)
  calc
    iteratedFDeriv ℝ m (bogAverageFn J profile h) x v =
        (iteratedFDeriv ℝ m
          (fun z => ∫ a in s, bogAverageIntegrand profile h z a ∂(volume.prod volume)) x) v := by
      rw [hEq]
    _ = ∫ a in s,
          (iteratedFDeriv ℝ m (fun z => bogAverageIntegrand profile h z a) x) v
          ∂(volume.prod volume) :=
      paramIntegral_iteratedFDeriv_apply_test
        (O := O) (k := k) (s := s) (μ := volume.prod volume)
        (by exact isOpen_Ioi.prod isOpen_univ) hk hkO hsk hsmeas hsfin
        (hk.isSeparable.mono hsk) (bogAverageIntegrand profile h) hjoint x
        (isCompact_closedBall x 1) m v
    _ = ∫ a in s, bogAverageDerivativeIntegrand profile h m v x a
          ∂(volume.prod volume) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hsmeas] with a ha
      rcases a with ⟨t, y⟩
      simpa [bogAverageIntegrand, bogAverageDerivativeIntegrand] using
        iteratedFDeriv_segment_weighted profile h hprofile_smooth t y x m v
    _ = ∫ t in J, ∫ y in tsupport h,
          bogAverageDerivativeIntegrand profile h m v x (t,y) ∂volume ∂volume := hprodToNested
    _ = ∫ t in J, (∫ y in unitBogCube,
          (t⁻¹) ^ m * iteratedFDeriv ℝ m profile
            (y + t⁻¹ • (x-y)) v * h y ∂volume) / t ^ d ∂volume := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hJmeas] with t ht
      have hinner :
          ∫ y in tsupport h,
            (t⁻¹) ^ m * iteratedFDeriv ℝ m profile
              (y + t⁻¹ • (x-y)) v * h y / t ^ d ∂volume =
          (∫ y in unitBogCube,
            (t⁻¹) ^ m * iteratedFDeriv ℝ m profile
              (y + t⁻¹ • (x-y)) v * h y ∂volume) / t ^ d := by
        rw [integral_div]
        exact congrArg (fun z : ℝ => z / t ^ d)
          (unitBogCube_setIntegral_support_eq h hh_support
            (fun y => (t⁻¹) ^ m * iteratedFDeriv ℝ m profile
              (y + t⁻¹ • (x-y)) v)).symm
      exact hinner


-- The segment support set is compact by the kernel geometry lemma.
private theorem bogAverageFn_compact_support
    {d : ℕ} (ε : ℝ) (hε : 0 < ε) (J : Set ℝ)
    (hJ : J ⊆ Set.Icc ε 1) (hJmeas : MeasurableSet J)
    (profile h : GKEK.Pos d → ℝ)
    (hprofile_smooth : ContDiff ℝ ∞ profile)
    (hprofile_compact : HasCompactSupport profile)
    (hprofile_support : tsupport profile ⊆ Metric.ball (0 : GKEK.Pos d) (1 / 2))
    (hh_smooth : ContDiff ℝ ∞ h) (hh_compact : HasCompactSupport h)
    (hh_support : tsupport h ⊆ unitBogCube) :
    HasCompactSupport (bogAverageFn J profile h) ∧
      tsupport (bogAverageFn J profile h) ⊆ unitBogCube := by
  let seg : ℝ × (GKEK.Pos d × GKEK.Pos d) → GKEK.Pos d := fun p =>
    (1-p.1) • p.2.1 + p.1 • p.2.2
  let S : Set (GKEK.Pos d) := Set.image seg
    (Set.Icc (0 : ℝ) 1 ×ˢ (tsupport h ×ˢ tsupport profile))
  have hQ : unitBogCube (d := d) =
      {x | ∀ i : Fin d, |x i - (0 : GKEK.Pos d) i| < (1 : ℝ) / 2} := by
    ext x
    simp [unitBogCube]
  have hgeometry := bc_bog_kernel_bounds_geometry (0 : GKEK.Pos d) 1
    (unitBogCube (d := d)) hQ profile hprofile_compact hprofile_support
  have hgeomSet := hgeometry.2 (tsupport h) hh_compact hh_support
  have hScompact : IsCompact S := by
    dsimp [S, seg]
    exact hgeomSet.1
  have hSQ : S ⊆ unitBogCube := by
    dsimp [S, seg]
    exact hgeomSet.2
  have hzero (x : GKEK.Pos d) (hx : x ∉ S) : bogAverageFn J profile h x = 0 := by
    rw [bogAverageFn_eq_prodIntegral ε hε J hJ hJmeas profile h
      hprofile_smooth hprofile_compact hprofile_support hh_smooth hh_compact hh_support x]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro a ha
    rcases a with ⟨t,y⟩
    change t ∈ J ∧ y ∈ tsupport h at ha
    rcases ha with ⟨ht,hyt⟩
    by_cases hhy : h y = 0
    · simp [bogAverageIntegrand, hhy]
    by_cases hprof : profile (y + t⁻¹ • (x-y)) = 0
    · simp [bogAverageIntegrand, hprof]
    have hyts : y ∈ tsupport h := subset_tsupport h (Function.mem_support.2 hhy)
    let z : GKEK.Pos d := y + t⁻¹ • (x-y)
    have hzts : z ∈ tsupport profile :=
      subset_tsupport profile (Function.mem_support.2 hprof)
    have htI := hJ ht
    have htpos : 0 < t := lt_of_lt_of_le hε htI.1
    have htcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt htpos, htI.2⟩
    have hsegment : (1-t) • y + t • z = x := by
      calc
        (1-t) • y + t • z = ((1-t)+t) • y + (t*t⁻¹) • (x-y) := by
          dsimp [z]
          module
        _ = y + (x-y) := by
          rw [show (1-t)+t=1 by ring, mul_inv_cancel₀ htpos.ne']
          simp
        _ = x := by abel
    have hxS : x ∈ S := by
      refine ⟨(t,(y,z)), ⟨htcc, hyts, hzts⟩, ?_⟩
      exact hsegment
    exact (hx hxS).elim
  have hsupport : tsupport (bogAverageFn J profile h) ⊆ S := by
    change closure (Function.support (bogAverageFn J profile h)) ⊆ S
    apply closure_minimal
    · intro x hx
      by_contra hxS
      exact (Function.mem_support.mp hx) (hzero x hxS)
    · exact hScompact.isClosed
  exact ⟨hScompact.of_isClosed_subset (isClosed_tsupport _) hsupport,
    hsupport.trans hSQ⟩

private theorem bogAverageFn_eq_prodIntegral_over
    {d : ℕ} (ε : ℝ) (hε : 0 < ε) (J : Set ℝ) (L : Set (GKEK.Pos d))
    (hJ : J ⊆ Set.Icc ε 1)
    (hJmeas : MeasurableSet J) (hLmeas : MeasurableSet L)
    (profile h : GKEK.Pos d → ℝ)
    (hprofile_smooth : ContDiff ℝ ∞ profile)
    (hprofile_compact : HasCompactSupport profile)
    (hprofile_support : tsupport profile ⊆ Metric.ball (0 : GKEK.Pos d) (1 / 2))
    (hh_smooth : ContDiff ℝ ∞ h) (hh_compact : HasCompactSupport h)
    (hh_support : tsupport h ⊆ unitBogCube) (hL : tsupport h ⊆ L)
    (x : GKEK.Pos d) :
    bogAverageFn J profile h x =
      ∫ a in J ×ˢ L, bogAverageIntegrand profile h x a ∂(volume.prod volume) := by
  rw [bogAverageFn_eq_prodIntegral ε hε J hJ hJmeas profile h
    hprofile_smooth hprofile_compact hprofile_support hh_smooth hh_compact hh_support x]
  apply Eq.symm
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (hJmeas.prod hLmeas) (Set.prod_mono (Subset.rfl) hL)
  intro a ha
  rcases a with ⟨t,y⟩
  change (t ∈ J ∧ y ∈ L) ∧ ¬ (t ∈ J ∧ y ∈ tsupport h) at ha
  have hnot : y ∉ tsupport h := by
    intro hy
    exact ha.2 ⟨ha.1.1, hy⟩
  simp [bogAverageIntegrand, image_eq_zero_of_notMem_tsupport hnot]

private theorem unitBogCube_setIntegral_smul_support_eq
    {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : GKEK.Pos d → ℝ) (hh_support : tsupport h ⊆ unitBogCube)
    (a : GKEK.Pos d → E) :
    ∫ y in unitBogCube, h y • a y ∂volume =
      ∫ y in tsupport h, h y • a y ∂volume := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero unitBogCube_measurable hh_support
  intro y hy
  simp [image_eq_zero_of_notMem_tsupport hy.2]

private theorem bogTruncatedField_component_identity
    {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (ψ g : GKEK.Pos d → ℝ)
    (hψ_smooth : ContDiff ℝ ∞ ψ) (hψ_compact : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ Metric.ball (0 : GKEK.Pos d) (1 / 2))
    (hg_smooth : ContDiff ℝ ∞ g) (hg_compact : HasCompactSupport g)
    (hg_support : tsupport g ⊆ unitBogCube)
    (x : GKEK.Pos d) (j : Fin d) :
    (∫ y in unitBogCube, g y • (if x = y then 0 else
      ∫ t in Set.Icc ε 1,
        (ψ (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x-y)) ∂volume) ∂volume) j =
      bogAverageFn (Set.Icc ε 1) (fun z => z j * ψ z) g x -
        bogAverageFn (Set.Icc ε 1) ψ (fun y => y j * g y) x := by
  let K : Set ℝ := Set.Icc ε 1
  let Sg : Set (GKEK.Pos d) := tsupport g
  let θ : GKEK.Pos d → ℝ := fun z => z j * ψ z
  let h₂ : GKEK.Pos d → ℝ := fun y => y j * g y
  let fvec : GKEK.Pos d × ℝ → GKEK.Pos d := fun p =>
    g p.1 • ((ψ (p.1 + p.2⁻¹ • (x-p.1)) * (p.2 ^ d)⁻¹) •
      (p.2⁻¹ • (x-p.1)))
  have hθ_smooth : ContDiff ℝ ∞ θ := by
    dsimp [θ]
    fun_prop
  have hθ_compact : HasCompactSupport θ := by
    dsimp [θ]
    exact hψ_compact.mul_left
  have hθ_support : tsupport θ ⊆ Metric.ball (0 : GKEK.Pos d) (1 / 2) := by
    dsimp [θ]
    exact (tsupport_mul_subset_right).trans hψ_support
  have h₂_smooth : ContDiff ℝ ∞ h₂ := by
    dsimp [h₂]
    fun_prop
  have h₂_compact : HasCompactSupport h₂ := by
    dsimp [h₂]
    exact hg_compact.mul_left
  have h₂_support : tsupport h₂ ⊆ unitBogCube := by
    dsimp [h₂]
    exact (tsupport_mul_subset_right).trans hg_support
  have h₂_Sg : tsupport h₂ ⊆ Sg := by
    dsimp [h₂, Sg]
    exact tsupport_mul_subset_right
  have hKmeas : MeasurableSet K := measurableSet_Icc
  have hSgmeas : MeasurableSet Sg := (isClosed_tsupport g).measurableSet
  have hKscompact : IsCompact (K ×ˢ Sg) := isCompact_Icc.prod hg_compact
  have hSkcompact : IsCompact (Sg ×ˢ K) := hg_compact.prod isCompact_Icc
  have hpow {t : ℝ} (ht : t ∈ K) : t ^ (-(d : ℝ)) = (t ^ d)⁻¹ := by
    rw [Real.rpow_neg (le_of_lt (lt_of_lt_of_le hε ht.1)), Real.rpow_natCast]
  have hvec_cont : ContinuousOn fvec (Sg ×ˢ K) := by
    have htC : ContinuousOn (fun p : GKEK.Pos d × ℝ => p.2) (Sg ×ˢ K) :=
      continuous_snd.continuousOn
    have hyC : ContinuousOn (fun p : GKEK.Pos d × ℝ => p.1) (Sg ×ˢ K) :=
      continuous_fst.continuousOn
    have htpos : ∀ p ∈ Sg ×ˢ K, 0 < p.2 := by
      rintro ⟨y,t⟩ ⟨hy,ht⟩
      exact lt_of_lt_of_le hε ht.1
    have htInv : ContinuousOn (fun p : GKEK.Pos d × ℝ => p.2⁻¹) (Sg ×ˢ K) :=
      htC.inv₀ (fun p hp => (htpos p hp).ne')
    have hyx : ContinuousOn (fun p : GKEK.Pos d × ℝ => x-p.1) (Sg ×ˢ K) :=
      continuousOn_const.sub hyC
    have harg : ContinuousOn
        (fun p : GKEK.Pos d × ℝ => p.1 + p.2⁻¹ • (x-p.1)) (Sg ×ˢ K) :=
      hyC.add (htInv.smul hyx)
    have hψ : ContinuousOn
        (fun p : GKEK.Pos d × ℝ => ψ (p.1 + p.2⁻¹ • (x-p.1))) (Sg ×ˢ K) :=
      hψ_smooth.continuous.continuousOn.comp harg (by intro p hp; exact Set.mem_univ _)
    have hden : ContinuousOn (fun p : GKEK.Pos d × ℝ => p.2 ^ d) (Sg ×ˢ K) :=
      htC.pow d
    have hdenInv : ContinuousOn (fun p : GKEK.Pos d × ℝ => (p.2 ^ d)⁻¹) (Sg ×ˢ K) :=
      hden.inv₀ (by
        rintro ⟨y,t⟩ ⟨hy,ht⟩
        exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le hε ht.1)))
    have hvec : ContinuousOn
        (fun p : GKEK.Pos d × ℝ => p.2⁻¹ • (x-p.1)) (Sg ×ˢ K) := htInv.smul hyx
    have hcore : ContinuousOn
        (fun p : GKEK.Pos d × ℝ =>
          (ψ (p.1 + p.2⁻¹ • (x-p.1)) * (p.2 ^ d)⁻¹) •
            (p.2⁻¹ • (x-p.1))) (Sg ×ˢ K) := (hψ.mul hdenInv).smul hvec
    have hg : ContinuousOn (fun p : GKEK.Pos d × ℝ => g p.1) (Sg ×ˢ K) :=
      hg_smooth.continuous.continuousOn.comp hyC (by intro p hp; exact Set.mem_univ _)
    change ContinuousOn
      (fun p : GKEK.Pos d × ℝ => g p.1 •
        ((ψ (p.1 + p.2⁻¹ • (x-p.1)) * (p.2 ^ d)⁻¹) •
          (p.2⁻¹ • (x-p.1)))) (Sg ×ˢ K)
    exact hg.smul hcore
  have hvec_int : IntegrableOn fvec (Sg ×ˢ K) (volume.prod volume) :=
    hvec_cont.integrableOn_compact hSkcompact
  have hpoint (y : GKEK.Pos d) :
      g y • (if x = y then 0 else
        ∫ t in K, (ψ (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x-y)) ∂volume) =
        ∫ t in K, fvec (y,t) ∂volume := by
    by_cases hxy : x = y
    · simp [hxy, fvec]
    · rw [ite_eq_right hxy]
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hKmeas] with t ht
      simp [fvec, hpow ht]
  have houter0 :
      (∫ y in unitBogCube, g y • (if x = y then 0 else
        ∫ t in K, (ψ (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x-y)) ∂volume) ∂volume) =
      ∫ y in unitBogCube, ∫ t in K, fvec (y,t) ∂volume ∂volume := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem unitBogCube_measurable] with y hy
    exact hpoint y
  have houterS :
      ∫ y in unitBogCube, ∫ t in K, fvec (y,t) ∂volume ∂volume =
        ∫ y in Sg, ∫ t in K, fvec (y,t) ∂volume ∂volume := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero unitBogCube_measurable hg_support
    intro y hy
    have hgy : g y = 0 := by
      by_contra hne
      exact hy.2 (subset_tsupport g (Function.mem_support.2 hne))
    simp [fvec, hgy]
  have hprod :
      ∫ y in Sg, ∫ t in K, fvec (y,t) ∂volume ∂volume =
        ∫ p in Sg ×ˢ K, fvec p ∂(volume.prod volume) :=
    (setIntegral_prod (fun p => fvec p) hvec_int).symm
  have hproj :
      (∫ p in Sg ×ˢ K, fvec p ∂(volume.prod volume)) j =
        ∫ p in Sg ×ˢ K, (fvec p) j ∂(volume.prod volume) := by
    have h := (EuclideanSpace.proj j).integral_comp_comm hvec_int.integrable
    simpa [EuclideanSpace.proj, PiLp.proj_apply] using h.symm
  have hu :
      (∫ y in unitBogCube, g y • (if x = y then 0 else
        ∫ t in K, (ψ (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x-y)) ∂volume) ∂volume) j =
        ∫ p in K ×ˢ Sg, (fvec p.swap) j ∂(volume.prod volume) := by
    calc
      _ = (∫ p in Sg ×ˢ K, fvec p ∂(volume.prod volume)) j := by
        rw [houter0, houterS, hprod]
      _ = ∫ p in Sg ×ˢ K, (fvec p) j ∂(volume.prod volume) := hproj
      _ = ∫ p in K ×ˢ Sg, (fvec p.swap) j ∂(volume.prod volume) := by
        simpa using (setIntegral_prod_swap Sg K (fun p : GKEK.Pos d × ℝ => (fvec p) j)).symm
  have hV₁ : bogAverageFn K θ g x =
      ∫ p in K ×ˢ Sg, bogAverageIntegrand θ g x p ∂(volume.prod volume) := by
    exact bogAverageFn_eq_prodIntegral_over ε hε K Sg (Subset.rfl) hKmeas hSgmeas
      θ g hθ_smooth hθ_compact hθ_support hg_smooth hg_compact hg_support (Subset.rfl) x
  have hV₂ : bogAverageFn K ψ h₂ x =
      ∫ p in K ×ˢ Sg, bogAverageIntegrand ψ h₂ x p ∂(volume.prod volume) := by
    exact bogAverageFn_eq_prodIntegral_over ε hε K Sg (Subset.rfl) hKmeas hSgmeas
      ψ h₂ hψ_smooth hψ_compact hψ_support h₂_smooth h₂_compact h₂_support h₂_Sg x
  have hcontAvg (profile h : GKEK.Pos d → ℝ) (hprof : Continuous profile)
      (hh : Continuous h) : ContinuousOn (bogAverageIntegrand profile h x) (K ×ˢ Sg) := by
    change ContinuousOn
      (fun p : ℝ × GKEK.Pos d =>
        profile (p.2 + p.1⁻¹ • (x-p.2)) * h p.2 / p.1 ^ d) (K ×ˢ Sg)
    have htC : ContinuousOn (fun p : ℝ × GKEK.Pos d => p.1) (K ×ˢ Sg) :=
      continuous_fst.continuousOn
    have hyC : ContinuousOn (fun p : ℝ × GKEK.Pos d => p.2) (K ×ˢ Sg) :=
      continuous_snd.continuousOn
    have htpos : ∀ p ∈ K ×ˢ Sg, 0 < p.1 := by
      rintro ⟨t,y⟩ ⟨ht,hy⟩
      exact lt_of_lt_of_le hε ht.1
    have htInv : ContinuousOn (fun p : ℝ × GKEK.Pos d => p.1⁻¹) (K ×ˢ Sg) :=
      htC.inv₀ (fun p hp => (htpos p hp).ne')
    have hyx : ContinuousOn (fun p : ℝ × GKEK.Pos d => x-p.2) (K ×ˢ Sg) :=
      continuousOn_const.sub hyC
    have harg : ContinuousOn
        (fun p : ℝ × GKEK.Pos d => p.2+p.1⁻¹ • (x-p.2)) (K ×ˢ Sg) :=
      hyC.add (htInv.smul hyx)
    have hpc : ContinuousOn (fun p : ℝ × GKEK.Pos d => profile (p.2+p.1⁻¹ • (x-p.2)))
        (K ×ˢ Sg) := hprof.continuousOn.comp harg (by intro p hp; exact Set.mem_univ _)
    have hhc : ContinuousOn (fun p : ℝ × GKEK.Pos d => h p.2) (K ×ˢ Sg) :=
      hh.continuousOn.comp hyC (by intro p hp; exact Set.mem_univ _)
    have hden : ContinuousOn (fun p : ℝ × GKEK.Pos d => p.1 ^ d) (K ×ˢ Sg) := htC.pow d
    have hcont : ContinuousOn
        (fun p : ℝ × GKEK.Pos d =>
          profile (p.2 + p.1⁻¹ • (x-p.2)) * h p.2 / p.1 ^ d) (K ×ˢ Sg) := by
      exact (hpc.mul hhc).div hden (fun p hp => pow_ne_zero _ (htpos p hp).ne')
    exact hcont
  have hInt₁ : IntegrableOn (bogAverageIntegrand θ g x) (K ×ˢ Sg)
      (volume.prod volume) :=
    (hcontAvg θ g hθ_smooth.continuous hg_smooth.continuous).integrableOn_compact hKscompact
  have hInt₂ : IntegrableOn (bogAverageIntegrand ψ h₂ x) (K ×ˢ Sg)
      (volume.prod volume) :=
    (hcontAvg ψ h₂ hψ_smooth.continuous h₂_smooth.continuous).integrableOn_compact hKscompact
  have hAlgebra (t : ℝ) (y : GKEK.Pos d) :
      bogAverageIntegrand θ g x (t,y) - bogAverageIntegrand ψ h₂ x (t,y) =
        (fvec (y,t)) j := by
    let z : GKEK.Pos d := y + t⁻¹ • (x-y)
    have hzj : z j - y j = (t⁻¹ • (x-y)) j := by
      simp [z]
    change ((z j * ψ z * g y) / t ^ d) -
      (ψ z * (y j * g y) / t ^ d) =
      (g y • ((ψ z * (t ^ d)⁻¹) • (t⁻¹ • (x-y)))) j
    rw [show (g y • ((ψ z * (t ^ d)⁻¹) • (t⁻¹ • (x-y)))) j =
      g y * (ψ z * (t ^ d)⁻¹) * (t⁻¹ • (x-y)) j by
        simp [smul_eq_mul]
        ring]
    rw [← hzj]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  have hdiff : bogAverageFn K θ g x - bogAverageFn K ψ h₂ x =
      ∫ p in K ×ˢ Sg, (fvec p.swap) j ∂(volume.prod volume) := by
    rw [hV₁, hV₂]
    rw [← integral_sub hInt₁.integrable hInt₂.integrable]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (hKmeas.prod hSgmeas)] with p hp
    rcases p with ⟨t,y⟩
    exact hAlgebra t y
  exact hu.trans hdiff.symm

/-- (the smooth truncations step in the proof of the Bogovskii right inverse on a cube.) For
measurable subintervals of `[ε,1]`, the Bogovskii averaging operator has the stated iterated
derivative formula. Its averages and the truncated field are smooth and compactly supported in the
cube, and the truncated field components are the difference of the two averages in the source
identity. -/
theorem bc_bog_smooth_truncations
    {d : ℕ} (hd : 0 < d) (ε : ℝ) (hε : 0 < ε) (hε_half : ε < 1 / 2)
    (I : Set ℝ) (hI_interval : Set.OrdConnected I) (hI_meas : MeasurableSet I)
    (hI : I ⊆ Set.Icc ε 1) (φ ψ g : GKEK.Pos d → ℝ)
    (hφ_smooth : ContDiff ℝ ∞ φ) (hφ_compact : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ Metric.ball (0 : GKEK.Pos d) (1 / 2))
    (hg_smooth : ContDiff ℝ ∞ g) (hg_compact : HasCompactSupport g)
    (hψ_smooth : ContDiff ℝ ∞ ψ) (hψ_compact : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ Metric.ball (0 : GKEK.Pos d) (1 / 2))
    (hg_support : tsupport g ⊆
      {x : GKEK.Pos d | ∀ i : Fin d, |x i| < 1 / 2}) :
    let Q₁ : Set (GKEK.Pos d) := {x | ∀ i : Fin d, |x i| < 1 / 2}
    let V : Set ℝ → (GKEK.Pos d → ℝ) → (GKEK.Pos d → ℝ) → GKEK.Pos d → ℝ :=
      fun J omegaProfile h x => ∫ t in J,
        (∫ y in Q₁, omegaProfile (y + t⁻¹ • (x-y)) * h y ∂volume) / t ^ d ∂volume
    let Gε : GKEK.Pos d → GKEK.Pos d → GKEK.Pos d := fun x y =>
      if x = y then 0 else ∫ t in Set.Icc ε 1,
        (ψ (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x-y)) ∂volume
    let uε : GKEK.Pos d → GKEK.Pos d := fun x =>
      ∫ y in Q₁, g y • Gε x y ∂volume
    (∀ J ⊆ Set.Icc ε 1, MeasurableSet J →
      ∀ omegaProfile h : GKEK.Pos d → ℝ,
        ContDiff ℝ ∞ omegaProfile → HasCompactSupport omegaProfile →
        tsupport omegaProfile ⊆ Metric.ball (0 : GKEK.Pos d) (1 / 2) →
        ContDiff ℝ ∞ h → HasCompactSupport h → tsupport h ⊆ Q₁ →
        ∀ m : ℕ, ∀ v : Fin m → GKEK.Pos d, ∀ x,
          iteratedFDeriv ℝ m (V J omegaProfile h) x v =
            ∫ t in J, (∫ y in Q₁,
              (t⁻¹) ^ m *
                (iteratedFDeriv ℝ m omegaProfile (y + t⁻¹ • (x-y)) v) * h y
              ∂volume) / t ^ d ∂volume) ∧
    ContDiff ℝ ∞ (V I φ g) ∧
    HasCompactSupport (V I φ g) ∧
    tsupport (V I φ g) ⊆ Q₁ ∧
    ∀ (x : GKEK.Pos d) (j : Fin d),
      fderiv ℝ (V I φ g) x (EuclideanSpace.single j 1) =
        ∫ t in I, (∫ y in Q₁,
          fderiv ℝ φ (y + t⁻¹ • (x-y)) (t⁻¹ • EuclideanSpace.single j 1) * g y
          ∂volume) / t ^ d ∂volume ∧
    ContDiff ℝ ∞ uε ∧ HasCompactSupport uε ∧ tsupport uε ⊆ Q₁ ∧
    (∀ (x : GKEK.Pos d) (j : Fin d),
      uε x j = V (Set.Icc ε 1) (fun z => z j * ψ z) g x -
        V (Set.Icc ε 1) ψ (fun y => y j * g y) x) := by
  classical
  have _hdUsed := hd
  have _hεhalfUsed := hε_half
  have _hIintervalUsed := hI_interval
  let Q₁ : Set (GKEK.Pos d) := {x | ∀ i : Fin d, |x i| < 1 / 2}
  let V : Set ℝ → (GKEK.Pos d → ℝ) → (GKEK.Pos d → ℝ) → GKEK.Pos d → ℝ :=
    fun J omegaProfile h x => ∫ t in J,
      (∫ y in Q₁, omegaProfile (y + t⁻¹ • (x-y)) * h y ∂volume) / t ^ d ∂volume
  let Gε : GKEK.Pos d → GKEK.Pos d → GKEK.Pos d := fun x y =>
    if x = y then 0 else ∫ t in Set.Icc ε 1,
      (ψ (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) • (t⁻¹ • (x-y)) ∂volume
  let uε : GKEK.Pos d → GKEK.Pos d := fun x =>
    ∫ y in Q₁, g y • Gε x y ∂volume
  have hQ : unitBogCube (d := d) = Q₁ := by rfl
  have hQgeo : unitBogCube (d := d) =
      {x | ∀ i : Fin d, |x i - (0 : GKEK.Pos d) i| < (1 : ℝ) / 2} := by
    ext x
    simp [unitBogCube]
  have hg_support_cube : tsupport g ⊆ unitBogCube := by
    simpa [unitBogCube] using hg_support
  constructor
  · intro J hJ hJmeas omegaProfile h hprof_smooth hprof_compact hprof_support
      hh_smooth hh_compact hh_support m v x
    change iteratedFDeriv ℝ m (bogAverageFn J omegaProfile h) x v = _
    exact bogAverageFn_iteratedFDeriv ε hε J hJ hJmeas omegaProfile h
      hprof_smooth hprof_compact hprof_support hh_smooth hh_compact
      (by simpa [unitBogCube] using hh_support) m v x
  constructor
  · change ContDiff ℝ ∞ (bogAverageFn I φ g)
    exact bogAverageFn_smooth ε hε I hI hI_meas φ g hφ_smooth hφ_compact
      hφ_support hg_smooth hg_compact hg_support_cube
  constructor
  · change HasCompactSupport (bogAverageFn I φ g)
    exact (bogAverageFn_compact_support ε hε I hI hI_meas φ g
      hφ_smooth hφ_compact hφ_support hg_smooth hg_compact hg_support_cube).1
  constructor
  · change tsupport (bogAverageFn I φ g) ⊆ unitBogCube
    exact (bogAverageFn_compact_support ε hε I hI hI_meas φ g
      hφ_smooth hφ_compact hφ_support hg_smooth hg_compact hg_support_cube).2
  intro x j
  constructor
  · change fderiv ℝ (bogAverageFn I φ g) x (EuclideanSpace.single j 1) = _
    let v : Fin 1 → GKEK.Pos d := fun _ => EuclideanSpace.single j 1
    have hiter := bogAverageFn_iteratedFDeriv ε hε I hI hI_meas φ g
      hφ_smooth hφ_compact hφ_support hg_smooth hg_compact hg_support_cube
      1 v x
    have hderiv : fderiv ℝ (bogAverageFn I φ g) x (EuclideanSpace.single j 1) =
        iteratedFDeriv ℝ 1 (bogAverageFn I φ g) x v := by
      symm
      simp [v]
    calc
      fderiv ℝ (bogAverageFn I φ g) x (EuclideanSpace.single j 1) =
          iteratedFDeriv ℝ 1 (bogAverageFn I φ g) x v := hderiv
      _ = ∫ t in I, (∫ y in unitBogCube,
            (t⁻¹) ^ 1 *
              iteratedFDeriv ℝ 1 φ (y + t⁻¹ • (x-y)) v * g y ∂volume) / t ^ d ∂volume := hiter
      _ = ∫ t in I, (∫ y in unitBogCube,
            fderiv ℝ φ (y + t⁻¹ • (x-y))
              (t⁻¹ • EuclideanSpace.single j 1) * g y ∂volume) / t ^ d ∂volume := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hI_meas] with t ht
        congr 1
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem unitBogCube_measurable] with y hy
        simp [v, iteratedFDeriv_one_apply, map_smul, smul_eq_mul]
  constructor
  · let hcoordSmooth : ∀ j : Fin d,
        ContDiff ℝ ∞ (fun x : GKEK.Pos d => uε x j) := by
      intro j
      let h₂ : GKEK.Pos d → ℝ := fun y => y j * g y
      have h₂_smooth : ContDiff ℝ ∞ h₂ := by
        dsimp [h₂]
        fun_prop
      have h₂_compact : HasCompactSupport h₂ := by
        dsimp [h₂]
        exact hg_compact.mul_left
      have h₂_support : tsupport h₂ ⊆ unitBogCube := by
        dsimp [h₂]
        exact (tsupport_mul_subset_right).trans hg_support_cube
      have hθ_smooth : ContDiff ℝ ∞ (fun z : GKEK.Pos d => z j * ψ z) := by
        fun_prop
      have hθ_compact : HasCompactSupport (fun z : GKEK.Pos d => z j * ψ z) :=
        hψ_compact.mul_left
      have hθ_support : tsupport (fun z : GKEK.Pos d => z j * ψ z) ⊆
          Metric.ball (0 : GKEK.Pos d) (1 / 2) :=
        (tsupport_mul_subset_right).trans hψ_support
      have hVθ : ContDiff ℝ ∞
          (bogAverageFn (Set.Icc ε 1) (fun z => z j * ψ z) g) :=
        bogAverageFn_smooth ε hε (Set.Icc ε 1) (Subset.rfl) measurableSet_Icc
          (fun z => z j * ψ z) g hθ_smooth hθ_compact hθ_support
          hg_smooth hg_compact hg_support_cube
      have hVψ : ContDiff ℝ ∞ (bogAverageFn (Set.Icc ε 1) ψ h₂) :=
        bogAverageFn_smooth ε hε (Set.Icc ε 1) (Subset.rfl) measurableSet_Icc
          ψ h₂ hψ_smooth hψ_compact hψ_support h₂_smooth h₂_compact h₂_support
      have heq : (fun x : GKEK.Pos d => uε x j) =
          fun x => bogAverageFn (Set.Icc ε 1) (fun z => z j * ψ z) g x -
            bogAverageFn (Set.Icc ε 1) ψ h₂ x := by
        funext x
        change (∫ y in unitBogCube, g y • (if x = y then 0 else
          ∫ t in Set.Icc ε 1,
            (ψ (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
              (t⁻¹ • (x-y)) ∂volume) ∂volume) j = _
        exact bogTruncatedField_component_identity ε hε ψ g hψ_smooth hψ_compact
          hψ_support hg_smooth hg_compact hg_support_cube x j
      rw [heq]
      exact hVθ.sub hVψ
    let e : GKEK.Pos d ≃L[ℝ] (Fin d → ℝ) :=
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv
    have hcoords : ContDiff ℝ ∞ (fun x => e (uε x)) := by
      apply contDiff_pi.mpr
      intro j
      simpa [e, WithLp.linearEquiv] using hcoordSmooth j
    have hcomp : ContDiff ℝ ∞ (fun x => e.symm (e (uε x))) :=
      ContDiff.continuousLinearMap_comp e.symm.toContinuousLinearMap hcoords
    have hEq : (fun x => e.symm (e (uε x))) = uε := by
      funext x
      exact e.symm_apply_apply (uε x)
    rw [hEq] at hcomp
    exact hcomp
  constructor
  · have hfields := bc_bog_kernel_bounds_compact_support
      (0 : GKEK.Pos d) 1 ε hε (unitBogCube (d := d)) hQgeo ψ
      hψ_smooth hψ_compact hψ_support g ⟨hg_compact, hg_support_cube⟩
    change HasCompactSupport (fun x : GKEK.Pos d =>
      ∫ y in unitBogCube, g y • (if x = y then 0 else
        ∫ t in Set.Icc ε 1,
          (ψ (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
            (t⁻¹ • (x-y)) ∂volume) ∂volume)
    exact hfields.2.2.1
  constructor
  · have hfields := bc_bog_kernel_bounds_compact_support
      (0 : GKEK.Pos d) 1 ε hε (unitBogCube (d := d)) hQgeo ψ
      hψ_smooth hψ_compact hψ_support g ⟨hg_compact, hg_support_cube⟩
    change tsupport (fun x : GKEK.Pos d =>
      ∫ y in unitBogCube, g y • (if x = y then 0 else
        ∫ t in Set.Icc ε 1,
          (ψ (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
            (t⁻¹ • (x-y)) ∂volume) ∂volume) ⊆ unitBogCube
    exact hfields.2.2.2
  · intro x j
    change (∫ y in unitBogCube, g y • (if x = y then 0 else
      ∫ t in Set.Icc ε 1,
        (ψ (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x-y)) ∂volume) ∂volume) j = _
    exact bogTruncatedField_component_identity ε hε ψ g hψ_smooth hψ_compact
      hψ_support hg_smooth hg_compact hg_support_cube x j
end GKEK.Internal.Wells
