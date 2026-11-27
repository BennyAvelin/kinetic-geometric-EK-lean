/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
public import GeometricKineticEK.Helper.Capacity.CaLemPdeAbsorptionDecayDecreasingTimeLimit
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyEnergy
public import GeometricKineticEK.Helper.Wells.EqCauchyTimeIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-! # Vanishing dissipation and stationary limit for absorbed evolutions -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Capacity

private theorem pdeAbsorptionZeroDissipation_eLpNormToRealSqrt
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ)
    (hf : MemLp f (2 : ℝ≥0∞) μ) :
    (eLpNorm f (2 : ℝ≥0∞) μ).toReal = Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  rw [toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (p := (2 : ℝ≥0∞))
      (by norm_num) (by simp) hf.aestronglyMeasurable,
    Real.sqrt_eq_rpow]
  congr 1
  · apply integral_congr_ae
    filter_upwards [] with x
    simp [Real.norm_eq_abs]
  · norm_num

private theorem pdeAbsorptionZeroDissipation_eLpNormSqSqrt
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ)
    (hf : MemLp f (2 : ℝ≥0∞) μ) :
    eLpNorm f (2 : ℝ≥0∞) μ =
      ENNReal.ofReal (Real.sqrt (∫ x, f x ^ 2 ∂μ)) := by
  rw [← ENNReal.ofReal_toReal hf.eLpNorm_ne_top,
    pdeAbsorptionZeroDissipation_eLpNormToRealSqrt μ f hf]

set_option linter.style.haveILetI false in
private theorem pdeAbsorptionZeroDissipationWeakContinuity
    {d : ℕ} (U : GKEK.Pos d → ℝ) (γ ε T : ℝ)
    (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hu : GKEK.IsKineticCauchySolution .forward U γ ε T f g κ u) :
    GKEK.Internal.Cauchy.WeaklyContinuousL2OnStrip U ε T u := by
  let μ : Measure (GKEK.Phase d) := GKEK.gibbs U ε
  have hmem (t : ℝ) (ht : t ∈ Icc 0 T) : MemLp (u t) 2 μ := by
    simpa [μ] using hu.slice_L2 t ht
  let uStrip : ℝ → GKEK.Phase d → ℝ := fun t => if t ∈ Icc 0 T then u t else 0
  have hmemStrip (t : ℝ) : MemLp (uStrip t) 2 μ := by
    by_cases ht : t ∈ Icc 0 T
    · simp only [uStrip, ite_eq_left ht]
      exact hmem t ht
    · simp only [uStrip, ite_eq_right ht]
      exact MemLp.zero
  let V : ℝ → Lp ℝ 2 μ := fun t => (hmemStrip t).toLp (uStrip t)
  refine ⟨?_, ?_⟩
  · intro t ht
    exact hmem t ht
  · intro w
    letI instCapacityPdeAbsorptionZeroDissipationInner :
        InnerProductSpace ℝ (Lp ℝ 2 μ) := L2.innerProductSpace
    have hV : ContinuousOn V (Icc 0 T) := by
      intro t ht
      have hsq := hu.cont_L2 t ht
      have hroot : Tendsto
          (fun s => Real.sqrt (∫ x, (u s x - u t x) ^ 2 ∂μ))
          (𝓝[Icc 0 T] t) (𝓝 0) := by
        have hrootG : Tendsto
            (fun s => Real.sqrt (∫ x, (u s x - u t x) ^ 2
              ∂GKEK.gibbs U ε)) (𝓝[Icc 0 T] t) (𝓝 0) := by
          have hrootComp := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
          have hfun : (fun s => Real.sqrt (∫ x, (u s x - u t x) ^ 2
              ∂GKEK.gibbs U ε)) =
              Real.sqrt ∘ (fun s => ∫ x, (u s x - u t x) ^ 2
                ∂GKEK.gibbs U ε) := by
            funext s
            rfl
          rw [hfun]
          simpa only [Real.sqrt_zero] using hrootComp
        simpa only [μ] using hrootG
      have hmemDiff (s : ℝ) (hs : s ∈ Icc 0 T) :
          MemLp (fun x => u s x - u t x) 2 μ := (hmem s hs).sub (hmem t ht)
      have heq (s : ℝ) (hs : s ∈ Icc 0 T) :
          eLpNorm (fun x => u s x - u t x) 2 μ =
            ENNReal.ofReal (Real.sqrt (∫ x, (u s x - u t x) ^ 2 ∂μ)) :=
        pdeAbsorptionZeroDissipation_eLpNormSqSqrt μ _ (hmemDiff s hs)
      have hnorm : Tendsto (fun s => eLpNorm (uStrip s - u t) 2 μ)
          (𝓝[Icc 0 T] t) (𝓝 0) := by
        have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hroot
        have hEqEventually :
            (fun s => eLpNorm (uStrip s - u t) 2 μ) =ᶠ[𝓝[Icc 0 T] t]
              (fun s => ENNReal.ofReal
                (Real.sqrt (∫ x, (u s x - u t x) ^ 2 ∂μ))) := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          have hstrip : uStrip s = u s := by
            change (if s ∈ Icc 0 T then u s else 0) = u s
            exact ite_eq_left hs
          rw [hstrip]
          exact heq s hs
        have h' := Tendsto.congr' hEqEventually.symm h
        simpa only [ENNReal.ofReal_zero] using h'
      have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
        (f := uStrip) hmemStrip (u t) (hmem t ht)).2 hnorm
      have htarget : (hmemStrip t).toLp (uStrip t) = (hmem t ht).toLp (u t) := by
        apply MemLp.toLp_congr (hmemStrip t) (hmem t ht)
        filter_upwards [] with x
        have hstrip : uStrip t = u t := by
          change (if t ∈ Icc 0 T then u t else 0) = u t
          exact ite_eq_left ht
        rw [hstrip]
      change Tendsto V (𝓝[Icc 0 T] t) (𝓝 (V t))
      simpa only [V, htarget] using hLp
    have hpair : ContinuousOn (fun s => inner ℝ w (V s)) (Icc 0 T) := by
      change ContinuousOn ((innerSL ℝ w) ∘ V) (Icc 0 T)
      exact (innerSL ℝ w).continuous.continuousOn.comp hV (fun _ _ => Set.mem_univ _)
    have hpairEq (s : ℝ) (hs : s ∈ Icc 0 T) :
        (∫ x, w x * u s x ∂μ) = inner ℝ w (V s) := by
      rw [L2.inner_def]
      have hVeq : V s = (hmem s hs).toLp (u s) := by
        apply MemLp.toLp_congr (hmemStrip s) (hmem s hs)
        filter_upwards [] with x
        have hstrip : uStrip s = u s := by
          change (if s ∈ Icc 0 T then u s else 0) = u s
          exact ite_eq_left hs
        rw [hstrip]
      rw [hVeq]
      apply integral_congr_ae
      filter_upwards [(hmem s hs).coeFn_toLp] with x hx
      rw [hx, Real.inner_apply]
    simpa only [Function.comp_apply, innerSL_apply_apply ℝ] using
      hpair.congr fun s hs => hpairEq s hs

private theorem pdeAbsorptionZeroDissipationInitialStrong
    {d : ℕ} (U : GKEK.Pos d → ℝ) (γ ε T : ℝ) (hT : 0 < T)
    (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hu : GKEK.IsKineticCauchySolution .forward U γ ε T f g κ u) :
    Tendsto (fun t : ℝ => eLpNorm (fun x => u t x - f x) 2
      (GKEK.gibbs U ε)) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  let μ : Measure (GKEK.Phase d) := GKEK.gibbs U ε
  let ℓ : Filter ℝ := nhdsWithin 0 (Ioi 0)
  have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hfMem : MemLp f 2 μ := by
    exact (memLp_congr_ae hu.initial).1 (by simpa [μ] using hu.slice_L2 0 hzero)
  have hIccEventually : ∀ᶠ t : ℝ in ℓ, t ∈ Icc 0 T := by
    have hupper : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t < T := Iio_mem_nhds hT
    have hupperWithin : ∀ᶠ t : ℝ in ℓ, t < T :=
      hupper.filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hupperWithin] with t ht0 htT
    exact ⟨le_of_lt ht0, htT.le⟩
  have hidZero : Tendsto id ℓ (𝓝 (0 : ℝ)) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hIdWithin : Tendsto id ℓ (𝓝[Icc 0 T] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hidZero, hIccEventually⟩
  have hsqWithin : Tendsto
      (fun t : ℝ => ∫ x, (u t x - u 0 x) ^ 2 ∂μ) ℓ (𝓝 0) := by
    simpa [ℓ, μ] using (hu.cont_L2 0 hzero).comp hIdWithin
  have hrootWithin : Tendsto
      (fun t : ℝ => Real.sqrt (∫ x, (u t x - u 0 x) ^ 2 ∂μ)) ℓ (𝓝 0) := by
    have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hsqWithin
    have hroot' : Tendsto
        (fun t => Real.sqrt (∫ x, (u t x - u 0 x) ^ 2 ∂μ)) ℓ
        (𝓝 (Real.sqrt 0)) := by
      simpa only [Function.comp_def] using hroot
    simpa only [Real.sqrt_zero] using hroot'
  have hIntEq (t : ℝ) :
      (∫ x, (u t x - f x) ^ 2 ∂μ) =
        ∫ x, (u t x - u 0 x) ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [hu.initial] with x hx
    rw [← hx]
  have hIntEventually :
      (fun t : ℝ => ∫ x, (u t x - f x) ^ 2 ∂μ) =ᶠ[ℓ]
        (fun t : ℝ => ∫ x, (u t x - u 0 x) ^ 2 ∂μ) :=
    Filter.Eventually.of_forall hIntEq
  have hrootF : Tendsto
      (fun t : ℝ => Real.sqrt (∫ x, (u t x - f x) ^ 2 ∂μ)) ℓ (𝓝 0) := by
    exact hrootWithin.congr' (hIntEventually.symm.mono fun t ht => by
      simpa using congrArg Real.sqrt ht)
  have hEq :
      (fun t : ℝ => eLpNorm (fun x => u t x - f x) 2 μ) =ᶠ[ℓ]
        (fun t : ℝ => ENNReal.ofReal
          (Real.sqrt (∫ x, (u t x - f x) ^ 2 ∂μ))) := by
    filter_upwards [hIccEventually] with t ht
    have hut : MemLp (u t) 2 μ := by simpa [μ] using hu.slice_L2 t ht
    have hdiff : MemLp (fun x => u t x - f x) 2 μ := hut.sub hfMem
    exact pdeAbsorptionZeroDissipation_eLpNormSqSqrt μ _ hdiff
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hrootF
  have h' := Tendsto.congr' hEq.symm h
  simpa only [ENNReal.ofReal_zero] using h'

private theorem pdeAbsorptionZeroDissipationPointwiseBounds
    {d : ℕ} (U : GKEK.Pos d → ℝ) (ε : ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hdecreasing : ∀ t s, 0 < t → 0 < s → ∀ x,
      0 ≤ u (t + s) x ∧ u (t + s) x ≤ u t x ∧ u t x ≤ 1)
    (hinitial : u 0 =ᵐ[GKEK.gibbs U ε] fun _ => 1) :
    (∀ t, 0 < t → ∀ x, 0 ≤ u t x ∧ u t x ≤ 1) ∧
      (∀ t, 0 ≤ t → ∀ᵐ x ∂GKEK.gibbs U ε, |u t x| ≤ 1) := by
  constructor
  · intro t ht x
    have hlow := hdecreasing (t / 2) (t / 2) (by linarith) (by linarith) x
    rw [show t / 2 + t / 2 = t by ring] at hlow
    have hupp := hdecreasing t 1 ht (by norm_num) x
    exact ⟨hlow.1, hupp.2.2⟩
  · intro t ht
    by_cases ht0 : t = 0
    · subst t
      filter_upwards [hinitial] with x hx
      rw [hx]
      norm_num
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      filter_upwards [] with x
      have hlow := hdecreasing (t / 2) (t / 2) (by linarith) (by linarith) x
      have hupp := hdecreasing t 1 htpos (by norm_num) x
      exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem pdeAbsorptionZeroDissipationLionsOutput
    {d : ℕ} (U : GKEK.Pos d → ℝ) (γ ε T j : ℝ) (hT : 0 < T)
    (A B : Set (GKEK.Phase d)) (u : ℝ → GKEK.Phase d → ℝ)
    (hu : GKEK.IsKineticCauchySolution .forward U γ ε T
      (fun _ => 1) (fun _ => 0)
      (fun x => j * (interior A ∪ interior B).indicator (fun _ => 1) x) u)
    (hdecreasing : ∀ t s, 0 < t → 0 < s → ∀ x,
      0 ≤ u (t + s) x ∧ u (t + s) x ≤ u t x ∧ u t x ≤ 1) :
    GKEK.Internal.Cauchy.LionsFiniteStripOutput U γ ε T
      (fun _ => 1) (fun _ => 0)
      (fun x => j * (interior A ∪ interior B).indicator (fun _ => 1) x) u := by
  have hbounds := pdeAbsorptionZeroDissipationPointwiseBounds U ε u
    hdecreasing hu.initial
  have hweakCont := pdeAbsorptionZeroDissipationWeakContinuity U γ ε T
    (fun _ => 1) (fun _ => 0)
    (fun x => j * (interior A ∪ interior B).indicator (fun _ => 1) x) u hu
  have hstrong := pdeAbsorptionZeroDissipationInitialStrong U γ ε T hT
    (fun _ => 1) (fun _ => 0)
    (fun x => j * (interior A ∪ interior B).indicator (fun _ => 1) x) u hu
  have hnormOne :
      (eLpNorm (fun _ : GKEK.Phase d => (1 : ℝ)) ⊤ volume).toReal = 1 := by
    rw [eLpNorm_exponent_top (aestronglyMeasurable_const :
      AEStronglyMeasurable (fun _ : GKEK.Phase d => (1 : ℝ)) volume)]
    have hvolne : (volume : Measure (GKEK.Phase d)) ≠ 0 := by
      intro hz
      have hpos := Metric.measure_ball_pos (volume : Measure (GKEK.Phase d))
        (0 : GKEK.Phase d) (by norm_num : (0 : ℝ) < 1)
      rw [hz] at hpos
      simp at hpos
    rw [eLpNormEssSup_const (c := (1 : ℝ)) hvolne]
    simp
  have hnormZero :
      (eLpNorm (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) ⊤
        ((volume.restrict (Ioo 0 T)).prod volume)).toReal = 0 := by
    simp
  refine ⟨hu.weak, hu.bounded, hu.graph, hweakCont, hu.initial, ?_, hstrong⟩
  intro t ht
  have hpoint := hbounds.2 t ht.1
  filter_upwards [hpoint] with x hx
  rw [hnormOne, hnormZero]
  simpa using hx

set_option linter.style.haveILetI false in
private theorem pdeAbsorptionZeroDissipationLocallyIntegrableOfLocallyMemLp
    {d : ℕ} (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (f : ℝ × GKEK.Phase d → β)
    (hf : GKEK.LocallyMemLpOn volume D f) : LocallyIntegrableOn f D volume := by
  apply (locallyIntegrableOn_iff
    (hs := ⟨D, Set.univ, hD, isClosed_univ, by simp⟩)).2
  intro K hKD hK
  haveI instCapacityPdeAbsorptionZeroDissipationFiniteRestrict :
      IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKD).integrable (by norm_num)

private theorem pdeAbsorptionZeroDissipationCoordinateLocallyMemLp
    {d : ℕ} (D : Set (ℝ × GKEK.Phase d))
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.LocallyMemLpOn volume D G) (i : Fin d) :
    GKEK.LocallyMemLpOn volume D (fun z => G z i) := by
  intro K hK hKD
  let coord : GKEK.Pos d →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hcoord := (hG K hK hKD).continuousLinearMap_comp coord
  simpa [coord, EuclideanSpace.proj, PiLp.proj_apply] using hcoord

private theorem pdeAbsorptionZeroDissipationPartialEqLineDeriv
    {d : ℕ} (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ 1 φ)
    (i : Fin d) (z : ℝ × GKEK.Phase d) :
    lineDeriv ℝ φ z (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) =
      GKEK.spacetimeMomentumPartial φ i z := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  let slice : GKEK.Pos d → ℝ := fun p => φ (z.1, GKEK.Phase.mk z.2.q p)
  let direction : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 e)
  have hphase : ContDiff ℝ 1 (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
    change ContDiff ℝ 1 (fun p => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hmap : ContDiff ℝ 1 (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) :=
    contDiff_const.prodMk hphase
  have hsliceCD : ContDiff ℝ 1 slice := hφ.comp hmap
  have hslice : DifferentiableAt ℝ slice z.2.p :=
    (hsliceCD.differentiable (by norm_num)).differentiableAt
  have hcurve : HasDerivAt (fun t : ℝ => z.2.p + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z.2.p
  have hslice0 : z.2.p + (0 : ℝ) • e = z.2.p := by simp
  have hslice' : DifferentiableAt ℝ slice (z.2.p + (0 : ℝ) • e) := by
    simpa only [hslice0] using hslice
  have hcomp := hslice'.hasFDerivAt.comp_hasDerivAt 0 hcurve
  have hpath (t : ℝ) : z + t • direction =
      (z.1, GKEK.Phase.mk z.2.q (z.2.p + t • e)) := by
    apply Prod.ext
    · simp [direction]
    · apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
      apply Prod.ext <;> simp [direction, GKEK.Phase.mk, GKEK.Phase.q,
        GKEK.Phase.p, e, WithLp.ofLp_add, WithLp.ofLp_smul]
  have hline : HasDerivAt (fun t : ℝ => φ (z + t • direction))
      (fderiv ℝ slice z.2.p e) 0 := by
    convert hcomp using 1
    · funext t
      exact congrArg φ (hpath t)
    · simp
  change deriv (fun t : ℝ => φ
      (z + t • (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)))) 0 = _
  have hline' : deriv (fun t : ℝ => φ
      (z + t • (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)))) 0 =
        fderiv ℝ slice z.2.p e := by
    simpa [direction] using hline.deriv
  rw [hline']
  rfl

private theorem pdeAbsorptionZeroDissipationPartialZeroOff
    {d : ℕ} (ψ : ℝ × GKEK.Phase d → ℝ) (_hψ : ContDiff ℝ 1 ψ)
    (i : Fin d) {z : ℝ × GKEK.Phase d} (hz : z ∉ tsupport ψ) :
    GKEK.spacetimeMomentumPartial ψ i z = 0 := by
  let f : GKEK.Pos d → ℝ := fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)
  have hmap : Continuous (fun p : GKEK.Pos d =>
      (z.1, GKEK.Phase.mk z.2.q p)) := by
    change Continuous (fun p : GKEK.Pos d =>
      (z.1, WithLp.toLp 2 (z.2.q, p)))
    exact continuous_const.prodMk <|
      (WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp
        (continuous_const.prodMk continuous_id)
  have hslice : z.2.p ∉ tsupport f := by
    intro hp
    have hpull := tsupport_comp_subset_preimage ψ hmap hp
    have hmk : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
      apply WithLp.ofLp_injective
      rfl
    exact hz (by simpa [f, hmk] using hpull)
  change fderiv ℝ f z.2.p (EuclideanSpace.single i 1) = 0
  rw [fderiv_of_notMem_tsupport ℝ hslice]
  simp

private theorem pdeAbsorptionZeroDissipationWeakMomentumLine
    {d : ℕ} (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    (u : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hu : GKEK.LocallyMemLpOn volume D u)
    (hG : GKEK.LocallyMemLpOn volume D G)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn D u G) (i : Fin d) :
    TauCeti.HasWeakLineDerivOn volume ⟨D, hD⟩ u (fun z => G z i)
      (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
  have huLoc := pdeAbsorptionZeroDissipationLocallyIntegrableOfLocallyMemLp
    D hD u hu
  have hGCoordMem := pdeAbsorptionZeroDissipationCoordinateLocallyMemLp D G hG i
  have hGCoordLoc := pdeAbsorptionZeroDissipationLocallyIntegrableOfLocallyMemLp
    D hD (fun z => G z i) hGCoordMem
  apply (TauCeti.hasWeakLineDerivOn_iff_testFunction (μ := volume)
    (Ω := ⟨D, hD⟩) (u := u) (u' := fun z => G z i)
    (v := (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)))).2
  refine ⟨inferInstance, huLoc, hGCoordLoc, ?_⟩
  intro ψ
  have hψ : GKEK.IsSmoothCompactTimePhaseTest
      (ψ : ℝ × GKEK.Phase d → ℝ) := ⟨ψ.contDiff, ψ.hasCompactSupport⟩
  have hid := hweak.2.2.2.2 ψ hψ ψ.tsupport_subset i
  have hid' :
      ∫ z in D, lineDeriv ℝ (ψ : ℝ × GKEK.Phase d → ℝ) z
          (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) * u z ∂volume =
        -∫ z in D, ψ z * G z i ∂volume := by
    calc
      ∫ z in D, lineDeriv ℝ (ψ : ℝ × GKEK.Phase d → ℝ) z
          (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) * u z ∂volume =
          ∫ z in D, u z * GKEK.spacetimeMomentumPartial
            (ψ : ℝ × GKEK.Phase d → ℝ) i z ∂volume := by
        apply setIntegral_congr_fun hD.measurableSet
        intro z hz
        have hpart := pdeAbsorptionZeroDissipationPartialEqLineDeriv
          (ψ : ℝ × GKEK.Phase d → ℝ) (ψ.contDiff.of_le (by norm_num)) i z
        change lineDeriv ℝ (ψ : ℝ × GKEK.Phase d → ℝ) z
            (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) * u z =
          u z * GKEK.spacetimeMomentumPartial
            (ψ : ℝ × GKEK.Phase d → ℝ) i z
        rw [hpart]
        ring
      _ = -∫ z in D, G z i * ψ z ∂volume := hid
      _ = -∫ z in D, ψ z * G z i ∂volume := by
        congr 1
        apply setIntegral_congr_fun hD.measurableSet
        intro z hz
        ring
  calc
    ∫ z, lineDeriv ℝ (ψ : ℝ × GKEK.Phase d → ℝ) z
        (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) • u z ∂volume =
        ∫ z in D, lineDeriv ℝ (ψ : ℝ × GKEK.Phase d → ℝ) z
          (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) • u z ∂volume := by
      symm
      exact TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
        ψ (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))
    _ = -∫ z in D, ψ z • (G z i) ∂volume := by
      simpa only [smul_eq_mul] using hid'
    _ = -∫ z, ψ z • (G z i) ∂volume := by
      apply congrArg Neg.neg
      exact TauCeti.setIntegral_smul_eq_integral_smul
        (μ := volume) (Ω := ⟨D, hD⟩) (w := fun z => G z i) ψ

private theorem pdeAbsorptionZeroDissipationWeakGradientAeEq
    {d : ℕ} (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    (u : ℝ × GKEK.Phase d → ℝ)
    (G₁ G₂ : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hu : GKEK.LocallyMemLpOn volume D u)
    (hG₁ : GKEK.LocallyMemLpOn volume D G₁)
    (hG₂ : GKEK.LocallyMemLpOn volume D G₂)
    (hweak₁ : GKEK.HasWeakMomentumGradientSpacetimeOn D u G₁)
    (hweak₂ : GKEK.HasWeakMomentumGradientSpacetimeOn D u G₂) :
    G₁ =ᵐ[volume.restrict D] G₂ := by
  have hcoord : ∀ i : Fin d,
      (fun z => G₁ z i) =ᵐ[volume.restrict D] (fun z => G₂ z i) := by
    intro i
    exact (pdeAbsorptionZeroDissipationWeakMomentumLine D hD u G₁
      hu hG₁ hweak₁ i).ae_eq
      (pdeAbsorptionZeroDissipationWeakMomentumLine D hD u G₂
        hu hG₂ hweak₂ i)
  filter_upwards [ae_all_iff.2 hcoord] with z hz
  ext i
  exact hz i

private theorem pdeAbsorptionZeroDissipationRestrictWeakGradient {d : ℕ}
    (D₁ D₂ : Set (ℝ × GKEK.Phase d)) (hD₁ : IsOpen D₁)
    (hsub : D₁ ⊆ D₂) (u : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn D₂ u G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn D₁ u G := by
  rcases hweak with ⟨_, hGmeas, huLoc, hGLoc, hIBP⟩
  refine ⟨hD₁, ?_, ?_, ?_, ?_⟩
  · exact hGmeas.mono_measure (Measure.restrict_mono_set volume hsub)
  · intro K hK hKD
    exact huLoc K hK (fun z hz => hsub (hKD hz))
  · intro K hK hKD
    exact hGLoc K hK (fun z hz => hsub (hKD hz))
  · intro ψ hψ hψD i
    have hpartialZero (z : ℝ × GKEK.Phase d) (hz : z ∉ D₁) :
        GKEK.spacetimeMomentumPartial ψ i z = 0 := by
      have hnot : z ∉ tsupport ψ := fun hp => hz (hψD hp)
      let f : GKEK.Pos d → ℝ := fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)
      have hmap : Continuous (fun p : GKEK.Pos d =>
          (z.1, GKEK.Phase.mk z.2.q p)) := by
        change Continuous (fun p : GKEK.Pos d =>
          (z.1, WithLp.toLp 2 (z.2.q, p)))
        exact continuous_const.prodMk <|
          (WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp
            (continuous_const.prodMk continuous_id)
      have hslice : z.2.p ∉ tsupport f := by
        intro hp
        have hpull := tsupport_comp_subset_preimage ψ hmap hp
        have hmk : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
          apply WithLp.ofLp_injective
          rfl
        exact hnot (by simpa [f, hmk] using hpull)
      change fderiv ℝ f z.2.p (EuclideanSpace.single i 1) = 0
      rw [fderiv_of_notMem_tsupport ℝ hslice]
      simp
    have hpartialSupport : ∀ z ∉ D₁,
        GKEK.spacetimeMomentumPartial ψ i z = 0 := hpartialZero
    have hpartialZero₂ (z : ℝ × GKEK.Phase d) (hz : z ∉ D₂) :
        GKEK.spacetimeMomentumPartial ψ i z = 0 :=
      hpartialZero z (fun hz₁ => hz (hsub hz₁))
    have hleft₁ :
        (∫ z in D₁, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume) =
          ∫ z, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := D₁)
        (fun z hz => by simp [hpartialZero z hz])
    have hleft₂ :
        (∫ z in D₂, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume) =
          ∫ z, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := D₂)
        (fun z hz => by simp [hpartialZero₂ z hz])
    have hψZero (z : ℝ × GKEK.Phase d) (hz : z ∉ D₁) : ψ z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hts => hz (hψD hts))
    have hψZero₂ (z : ℝ × GKEK.Phase d) (hz : z ∉ D₂) : ψ z = 0 :=
      hψZero z (fun hz₁ => hz (hsub hz₁))
    have hright₁ :
        (∫ z in D₁, G z i * ψ z ∂volume) = ∫ z, G z i * ψ z ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := D₁)
        (fun z hz => by simp [hψZero z hz])
    have hright₂ :
        (∫ z in D₂, G z i * ψ z ∂volume) = ∫ z, G z i * ψ z ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := D₂)
        (fun z hz => by simp [hψZero₂ z hz])
    have hleft :
        (∫ z in D₁, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume) =
          ∫ z in D₂, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume :=
      hleft₁.trans hleft₂.symm
    have hright :
        (∫ z in D₁, G z i * ψ z ∂volume) =
          ∫ z in D₂, G z i * ψ z ∂volume := hright₁.trans hright₂.symm
    rw [hleft, hright]
    exact hIBP ψ hψ (hψD.trans hsub) i

private theorem pdeAbsorptionZeroDissipationGlobalGradientRepresentative {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (κ : GKEK.Phase d → ℝ)
    (u : ℝ → GKEK.Phase d → ℝ)
    (hstrip : ∀ T, 0 < T → GKEK.IsKineticCauchySolution .forward U γ ε T
      (fun _ => 1) (fun _ => 0) κ u) :
    ∃ G : ℝ × GKEK.Phase d → GKEK.Pos d, Measurable G ∧
      (∀ T, 0 < T → ∀ N : ℕ, N = Nat.ceil T →
        G =ᵐ[volume.restrict (Set.Ioo 0 T ×ˢ Set.univ)]
          Classical.choose ((hstrip ((N : ℝ) + 1) (by positivity)).graph)) ∧
      ∀ n : ℕ, G =ᵐ[volume.restrict
        (Set.Ioo 0 ((n : ℝ) + 1) ×ˢ Set.univ)]
          Classical.choose ((hstrip ((n : ℝ) + 1)
            (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)).graph) := by
  classical
  let stripSolution (n : ℕ) := hstrip ((n : ℝ) + 1) (by positivity)
  let stripDomain (n : ℕ) : Set (ℝ × GKEK.Phase d) :=
    Set.Ioo 0 ((n : ℝ) + 1) ×ˢ Set.univ
  let stripGradient (n : ℕ) : ℝ × GKEK.Phase d → GKEK.Pos d :=
    Classical.choose (stripSolution n).graph
  have hstripGraph (n : ℕ) :
      MemLp (stripGradient n) (2 : ℝ≥0∞)
          ((volume.restrict (Set.Ioo 0 ((n : ℝ) + 1))).prod (GKEK.gibbs U ε)) ∧
        GKEK.HasWeakMomentumGradientSpacetimeOn (stripDomain n)
          (Function.uncurry u) (stripGradient n) := by
    rcases Classical.choose_spec (stripSolution n).graph with
      ⟨_, hG, hweak⟩
    exact ⟨hG, hweak⟩
  let stripGradientMeas (n : ℕ) : ℝ × GKEK.Phase d → GKEK.Pos d :=
    AEStronglyMeasurable.mk (stripGradient n) (hstripGraph n).2.2.1
  have hstripGradientMeas (n : ℕ) : Measurable (stripGradientMeas n) :=
    (hstripGraph n).2.2.1.measurable_mk
  let rep (n : ℕ) : ℝ × GKEK.Phase d → GKEK.Pos d :=
    (stripDomain n).piecewise (stripGradientMeas n) 0
  have hrepMeas (n : ℕ) : Measurable (rep n) := by
    apply Measurable.piecewise (s := stripDomain n)
      (f := stripGradientMeas n) (g := fun _ => (0 : GKEK.Pos d))
    · simpa [stripDomain] using
        (measurableSet_Ioo.prod MeasurableSet.univ : MeasurableSet
          (Set.Ioo 0 ((n : ℝ) + 1) ×ˢ (Set.univ : Set (GKEK.Phase d))))
    · exact hstripGradientMeas n
    · exact measurable_const
  let pickTime : ℝ × GKEK.Phase d → ℕ := fun z => Nat.ceil (max z.1 0)
  have hpickMeas : Measurable pickTime :=
    Nat.ceil_mono.measurable.comp (measurable_fst.max measurable_const)
  have hpredMeas (n : ℕ) : MeasurableSet {z : ℝ × GKEK.Phase d | n = pickTime z} := by
    convert (measurableSet_singleton n).preimage hpickMeas using 1
    ext z
    simp [eq_comm]
  let cover (z : ℝ × GKEK.Phase d) : ∃ n, n = pickTime z := ⟨pickTime z, rfl⟩
  let globalGradient : ℝ × GKEK.Phase d → GKEK.Pos d :=
    fun z => rep (Nat.find (cover z)) z
  have hglobalMeas : Measurable globalGradient := by
    simpa [globalGradient] using Measurable.find hrepMeas hpredMeas cover
  have hfindIndex (z : ℝ × GKEK.Phase d) :
      Nat.find (cover z) = pickTime z := Nat.find_spec (cover z)
  have hrepEqGradient (n : ℕ) :
      rep n =ᵐ[volume.restrict (stripDomain n)] stripGradient n := by
    have hae := ((hstripGraph n).2.2.1).ae_eq_mk.symm
    filter_upwards [hae, ae_restrict_mem
      (measurableSet_Ioo.prod MeasurableSet.univ)] with z hmeas hz
    simp [rep, stripDomain, hz, stripGradientMeas, hmeas]
  have hcompat (n N : ℕ) (hnN : n ≤ N) :
      rep n =ᵐ[volume.restrict (stripDomain n)] rep N := by
    have hsub : stripDomain n ⊆ stripDomain N := by
      intro z hz
      exact ⟨⟨hz.1.1, lt_of_lt_of_le hz.1.2
        (by exact_mod_cast Nat.add_le_add_right hnN 1)⟩, Set.mem_univ _⟩
    have hweakN := pdeAbsorptionZeroDissipationRestrictWeakGradient
      (stripDomain n) (stripDomain N)
      (isOpen_Ioo.prod isOpen_univ) hsub (Function.uncurry u)
      (stripGradient N) (hstripGraph N).2
    have hgradEq := pdeAbsorptionZeroDissipationWeakGradientAeEq
      (stripDomain n) (isOpen_Ioo.prod isOpen_univ) (Function.uncurry u)
      (stripGradient n) (stripGradient N)
      (by
        intro K hK hKD
        exact (hstripGraph n).2.2.2.1 K hK hKD)
      (hstripGraph n).2.2.2.2.1 (hweakN.2.2.2.1)
      (hstripGraph n).2 (hweakN)
    have hleft := hrepEqGradient n
    have hright := (Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono_set volume hsub)).ae_eq (hrepEqGradient N)
    filter_upwards [hleft, hgradEq, hright] with z h₁ h₂ h₃
    exact h₁.trans (h₂.trans h₃.symm)
  have hglobalEq (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : N = Nat.ceil T) :
      globalGradient =ᵐ[volume.restrict (Set.Ioo 0 T ×ˢ Set.univ)] rep N := by
    let D : Set (ℝ × GKEK.Phase d) := Set.Ioo 0 T ×ˢ Set.univ
    let E (n : ℕ) : Set (ℝ × GKEK.Phase d) := D ∩ {z | pickTime z = n}
    have hDmeas : MeasurableSet D := measurableSet_Ioo.prod MeasurableSet.univ
    have hEmeas (n : ℕ) : MeasurableSet (E n) := by
      have hp : MeasurableSet {z : ℝ × GKEK.Phase d | pickTime z = n} := by
        simpa [eq_comm] using hpredMeas n
      exact hDmeas.inter hp
    have hEsub (n : ℕ) (z : ℝ × GKEK.Phase d) (hz : z ∈ E n) :
        z ∈ stripDomain n := by
      rcases hz with ⟨⟨⟨ht, _⟩, _⟩, hpick⟩
      have hn : n = Nat.ceil z.1 := by
        dsimp [pickTime] at hpick
        rw [max_eq_left ht.le] at hpick
        exact hpick.symm
      rw [hn]
      change z.1 ∈ Set.Ioo 0 ((Nat.ceil z.1 : ℝ) + 1) ∧ z.2 ∈ Set.univ
      constructor
      · refine ⟨ht, ?_⟩
        have hceil : z.1 ≤ (Nat.ceil z.1 : ℝ) := Nat.le_ceil z.1
        linarith
      · exact Set.mem_univ _
    have hNbound (z : ℝ × GKEK.Phase d) (hz : z ∈ D) : pickTime z ≤ N := by
      have ⟨ht0, htT⟩ := hz.1
      dsimp [pickTime]
      rw [max_eq_left ht0.le, hN]
      exact Nat.ceil_mono htT.le
    have hpiece (n : ℕ) :
        ∀ᵐ z ∂volume.restrict D, z ∈ E n → rep n z = rep N z := by
      by_cases hnN : n ≤ N
      · have hsub : E n ⊆ stripDomain n := fun z hz => hEsub n z hz
        have hcompatE : rep n =ᵐ[volume.restrict (E n)] rep N :=
          (Measure.absolutelyContinuous_of_le
            (Measure.restrict_mono_set volume hsub)).ae_eq (hcompat n N hnN)
        have hImp := (ae_restrict_iff' (μ := volume) (s := E n)
          (p := fun z => rep n z = rep N z) (hEmeas n)).1 hcompatE
        have hImpD := hImp.filter_mono (ae_restrict_le (μ := volume) (s := D))
        filter_upwards [hImpD] with z hzImp
        exact hzImp
      · have hEempty : E n = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro z hz
          have hpick : pickTime z = n := hz.2
          exact hnN (by rw [← hpick]; exact hNbound z hz.1)
        simp [hEempty]
    have hall : ∀ᵐ z ∂volume.restrict D, ∀ n, z ∈ E n → rep n z = rep N z :=
      ae_all_iff.2 hpiece
    filter_upwards [hall, ae_restrict_mem hDmeas] with z hz hzD
    have hsel : z ∈ E (pickTime z) := by simp [E, D, hzD]
    have hselected : globalGradient z = rep (pickTime z) z := by
      change rep (Nat.find (cover z)) z = rep (pickTime z) z
      rw [hfindIndex]
    rw [hselected]
    exact hz (pickTime z) hsel
  refine ⟨globalGradient, hglobalMeas, ?_, ?_⟩
  · intro T hT N hN
    have hsub : Set.Ioo 0 T ×ˢ Set.univ ⊆ stripDomain N := by
      intro z hz
      have hTN : T ≤ (N : ℝ) + 1 := by
        rw [hN]
        have hceil : T ≤ (Nat.ceil T : ℝ) := Nat.le_ceil T
        linarith
      exact ⟨⟨hz.1.1, lt_of_lt_of_le hz.1.2 hTN⟩, Set.mem_univ _⟩
    have hrepN := (Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono_set volume hsub)).ae_eq (hrepEqGradient N)
    exact (hglobalEq T hT N hN).trans hrepN
  · intro n
    let T : ℝ := (n : ℝ) + 1
    have hT : 0 < T := by dsimp [T]; positivity
    have hceil : n + 1 = Nat.ceil T := by
      dsimp [T]
      rw [Nat.ceil_add_one (Nat.cast_nonneg n)]
      simp
    have hglobal := hglobalEq T hT (n + 1) hceil
    have hcompat' := hcompat n (n + 1) (by omega)
    have hrep := hrepEqGradient n
    filter_upwards [hglobal, hcompat', hrep] with z hg hc hr
    change globalGradient z = stripGradient n z
    exact hg.trans (hc.symm.trans hr)

private instance instCapacityPdeAbsorptionZeroDissipationGibbsSFinite
    {d : ℕ} (U : GKEK.Pos d → ℝ) (ε : ℝ) :
    SFinite (GKEK.gibbs U ε) := by
  rw [GKEK.gibbs]
  infer_instance

private theorem pdeAbsorptionZeroDissipationVolumeProdRestrict {d : ℕ}
    (I : Set ℝ) :
    (volume.restrict I).prod (volume : Measure (GKEK.Phase d)) =
      (volume : Measure (ℝ × GKEK.Phase d)).restrict
        (I ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
  have h := Measure.prod_restrict (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (GKEK.Phase d))) I Set.univ
  simpa only [Measure.restrict_univ,
    ← Measure.volume_eq_prod ℝ (GKEK.Phase d)] using h

private theorem pdeAbsorptionZeroDissipationGlobalGradientFields {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε j : ℝ)
    (A B : Set (GKEK.Phase d))
    (u : ℝ → GKEK.Phase d → ℝ)
    (hstrip : ∀ T, 0 < T → GKEK.IsKineticCauchySolution .forward U γ ε T
      (fun _ => 1) (fun _ => 0)
      (fun x => j * (interior A ∪ interior B).indicator (fun _ => 1) x) u) :
    ∃ G : ℝ × GKEK.Phase d → GKEK.Pos d,
      Measurable G ∧
      GKEK.HasWeakMomentumGradientSpacetimeOn
        (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) (Function.uncurry u) G ∧
      (∀ T, 0 < T → MemLp G (2 : ℝ≥0∞)
        ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))) ∧
      (∀ n : ℕ,
        G =ᵐ[volume.restrict (Ioo 0 ((n : ℝ) + 1) ×ˢ Set.univ)]
          Classical.choose ((hstrip ((n : ℝ) + 1) (by positivity)).graph)) := by
  classical
  let κ : GKEK.Phase d → ℝ := fun x =>
    j * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x
  obtain ⟨G, hGmeas, hGrepT, hGrepStrip⟩ :=
    pdeAbsorptionZeroDissipationGlobalGradientRepresentative U γ ε κ u hstrip
  let D : Set (ℝ × GKEK.Phase d) := Ioi 0 ×ˢ Set.univ
  have hD : IsOpen D := isOpen_Ioi.prod isOpen_univ
  have hVolGibbs : GKEK.gibbs U ε ≪ (volume : Measure (GKEK.Phase d)) := by
    rw [GKEK.gibbs]
    exact MeasureTheory.withDensity_absolutelyContinuous volume _
  have hUloc : GKEK.LocallyMemLpOn volume D (Function.uncurry u) := by
    intro K hK hKD
    let times := Prod.fst '' K
    have htimes : IsCompact times := hK.image continuous_fst
    obtain ⟨M, hM⟩ := htimes.bddAbove
    let N := Nat.ceil (max M 0)
    have hKN : K ⊆ Ioo 0 ((N : ℝ) + 1) ×ˢ Set.univ := by
      intro z hz
      have hzD := hKD hz
      have hzM : z.1 ≤ M := hM ⟨z, hz, rfl⟩
      have hMN : M ≤ (N : ℝ) := le_trans (le_max_left M 0) (Nat.le_ceil _)
      exact ⟨⟨hzD.1, lt_of_le_of_lt (hzM.trans hMN) (by linarith)⟩,
        Set.mem_univ _⟩
    let sol := hstrip ((N : ℝ) + 1) (by positivity)
    let H : ℝ × GKEK.Phase d → GKEK.Pos d := Classical.choose sol.graph
    have hweak : GKEK.HasWeakMomentumGradientSpacetimeOn
        (Ioo 0 ((N : ℝ) + 1) ×ˢ Set.univ) (Function.uncurry u) H := by
      exact (Classical.choose_spec sol.graph).2.2
    exact hweak.2.2.1 K hK hKN
  have hGloc : GKEK.LocallyMemLpOn volume D G := by
    intro K hK hKD
    let times := Prod.fst '' K
    have htimes : IsCompact times := hK.image continuous_fst
    obtain ⟨M, hM⟩ := htimes.bddAbove
    let N := Nat.ceil (max M 0)
    have hKN : K ⊆ Ioo 0 ((N : ℝ) + 1) ×ˢ Set.univ := by
      intro z hz
      have hzD := hKD hz
      have hzM : z.1 ≤ M := hM ⟨z, hz, rfl⟩
      have hMN : M ≤ (N : ℝ) := le_trans (le_max_left M 0) (Nat.le_ceil _)
      exact ⟨⟨hzD.1, lt_of_le_of_lt (hzM.trans hMN) (by linarith)⟩,
        Set.mem_univ _⟩
    let sol := hstrip ((N : ℝ) + 1) (by positivity)
    let H : ℝ × GKEK.Phase d → GKEK.Pos d := Classical.choose sol.graph
    have hweak : GKEK.HasWeakMomentumGradientSpacetimeOn
        (Ioo 0 ((N : ℝ) + 1) ×ˢ Set.univ) (Function.uncurry u) H := by
      exact (Classical.choose_spec sol.graph).2.2
    have hGae : G =ᵐ[volume.restrict K] H := by
      exact (Measure.absolutelyContinuous_of_le
        (Measure.restrict_mono_set volume hKN)).ae_eq (hGrepStrip N)
    exact (memLp_congr_ae hGae).2 (hweak.2.2.2.1 K hK hKN)
  have hGmeasD : AEStronglyMeasurable G (volume.restrict D) :=
    hGmeas.aestronglyMeasurable.mono_measure (Measure.restrict_le_self)
  have hGweak : GKEK.HasWeakMomentumGradientSpacetimeOn D
      (Function.uncurry u) G := by
    refine ⟨hD, hGmeasD, hUloc, hGloc, ?_⟩
    intro ψ hψ hψD i
    let times := Prod.fst '' tsupport ψ
    have htimes : IsCompact times := hψ.2.image continuous_fst
    obtain ⟨M, hM⟩ := htimes.bddAbove
    let T := max 1 (M + 1)
    have hT : 0 < T := by dsimp [T]; positivity
    have hsupport : ∀ z ∈ tsupport ψ, z.1 < T := by
      intro z hz
      have hzM : z.1 ≤ M := hM ⟨z, hz, rfl⟩
      dsimp [T]
      linarith [le_max_right (1 : ℝ) (M + 1)]
    let N := Nat.ceil T
    let S := (N : ℝ) + 1
    have hS : 0 < S := by dsimp [S]; positivity
    let sol := hstrip S hS
    let H : ℝ × GKEK.Phase d → GKEK.Pos d := Classical.choose sol.graph
    have hweak : GKEK.HasWeakMomentumGradientSpacetimeOn
        (Ioo 0 S ×ˢ Set.univ) (Function.uncurry u) H := by
      exact (Classical.choose_spec sol.graph).2.2
    have hpsiS : tsupport ψ ⊆ Ioo 0 S ×ˢ Set.univ := by
      intro z hz
      have hzD := hψD hz
      exact ⟨⟨hzD.1, lt_of_lt_of_le (hsupport z hz) (by
        have hTN : T ≤ (N : ℝ) := Nat.le_ceil T
        dsimp [S]
        linarith)⟩, Set.mem_univ _⟩
    have hgradAE : G =ᵐ[volume.restrict (Ioo 0 S ×ˢ Set.univ)] H := by
      simpa [S, N] using hGrepStrip N
    have hpartialZero (z : ℝ × GKEK.Phase d) (hz : z ∉ Ioo 0 S ×ˢ Set.univ) :
        GKEK.spacetimeMomentumPartial ψ i z = 0 :=
      pdeAbsorptionZeroDissipationPartialZeroOff ψ
        (hψ.1.of_le (by norm_num)) i
        (fun hts => hz ⟨(hpsiS hts).1, Set.mem_univ _⟩)
    have hpsiZero (z : ℝ × GKEK.Phase d) (hz : z ∉ Ioo 0 S ×ˢ Set.univ) :
        ψ z = 0 := image_eq_zero_of_notMem_tsupport (fun hts => hz (hpsiS hts))
    have hleftD :
        (∫ z in D, Function.uncurry u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume) =
          ∫ z, Function.uncurry u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
      intro z hz
      have hzS : z ∉ Ioo 0 S ×ˢ Set.univ := fun hzs =>
        hz ⟨hzs.1.1, Set.mem_univ _⟩
      exact mul_eq_zero_of_right _ (hpartialZero z hzS)
    have hleftS :
        (∫ z in Ioo 0 S ×ˢ Set.univ,
          Function.uncurry u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume) =
          ∫ z, Function.uncurry u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := Ioo 0 S ×ˢ Set.univ)
      intro z hz
      exact mul_eq_zero_of_right _ (hpartialZero z hz)
    have hrightD :
        (∫ z in D, G z i * ψ z ∂volume) = ∫ z, G z i * ψ z ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
      intro z hz
      have hzS : z ∉ Ioo 0 S ×ˢ Set.univ := fun hzs =>
        hz ⟨hzs.1.1, Set.mem_univ _⟩
      simp [hpsiZero z hzS]
    have hrightS :
        (∫ z in Ioo 0 S ×ˢ Set.univ, G z i * ψ z ∂volume) =
          ∫ z, G z i * ψ z ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := Ioo 0 S ×ˢ Set.univ)
      intro z hz
      simp [hpsiZero z hz]
    have hGreplace :
        (∫ z in Ioo 0 S ×ˢ Set.univ, G z i * ψ z ∂volume) =
          ∫ z in Ioo 0 S ×ˢ Set.univ, H z i * ψ z ∂volume := by
      apply integral_congr_ae
      filter_upwards [hgradAE] with z hz
      rw [hz]
    calc
      (∫ z in D, Function.uncurry u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume) =
          ∫ z in Ioo 0 S ×ˢ Set.univ,
            Function.uncurry u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume :=
        hleftD.trans hleftS.symm
      _ = -∫ z in Ioo 0 S ×ˢ Set.univ, H z i * ψ z ∂volume :=
        hweak.2.2.2.2 ψ hψ hpsiS i
      _ = -∫ z in D, G z i * ψ z ∂volume := by
        have hR :
            (∫ z in D, G z i * ψ z ∂volume) =
              ∫ z in Ioo 0 S ×ˢ Set.univ, H z i * ψ z ∂volume :=
          hrightD.trans (hrightS.symm.trans hGreplace)
        exact congrArg Neg.neg hR.symm
  have hGmem : ∀ T, 0 < T → MemLp G (2 : ℝ≥0∞)
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
    intro T hT
    let N := Nat.ceil T
    let S := (N : ℝ) + 1
    have hS : 0 < S := by dsimp [S]; positivity
    let sol := hstrip S hS
    let H : ℝ × GKEK.Phase d → GKEK.Pos d := Classical.choose sol.graph
    have hHmem : MemLp H (2 : ℝ≥0∞)
        ((volume.restrict (Ioo 0 S)).prod (GKEK.gibbs U ε)) :=
      (Classical.choose_spec sol.graph).2.1
    have htime : volume.restrict (Ioo 0 T) ≤ volume.restrict (Ioo 0 S) :=
      Measure.restrict_mono_set volume (by
        intro t ht
        refine ⟨ht.1, ?_⟩
        have hceil : T ≤ (N : ℝ) := Nat.le_ceil T
        dsimp [S]
        linarith [ht.2])
    have hHsmall : MemLp H (2 : ℝ≥0∞)
        ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) :=
      hHmem.mono_measure (Measure.prod_mono htime le_rfl)
    have hEqVol : G =ᵐ[volume.restrict (Ioo 0 T ×ˢ Set.univ)] H := by
      have h := hGrepT T hT N rfl
      simpa [N, S] using h
    have hEqVol' : G =ᵐ[(volume.restrict (Ioo 0 T)).prod volume] H := by
      rw [pdeAbsorptionZeroDissipationVolumeProdRestrict]
      exact hEqVol
    have hProdAC :
        (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε) ≪
          (volume.restrict (Ioo 0 T)).prod (volume : Measure (GKEK.Phase d)) :=
      Measure.AbsolutelyContinuous.prod
        (Measure.AbsolutelyContinuous.refl _) hVolGibbs
    have hEqGibbs := hProdAC.ae_eq hEqVol'
    exact (memLp_congr_ae hEqGibbs).2 hHsmall
  exact ⟨G, hGmeas, hGweak, ⟨hGmem, hGrepStrip⟩⟩

private theorem pdeAbsorptionZeroDissipationL2NormLimit {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (κ : GKEK.Phase d → ℝ)
    (v : ℝ → GKEK.Phase d → ℝ) (h : GKEK.Phase d → ℝ)
    (hstrip : ∀ T, 0 < T → GKEK.IsKineticCauchySolution .forward U γ ε T
      (fun _ => 1) (fun _ => 0) κ v)
    (hL2 : Tendsto (fun t => ∫ x, (v t x - h x) ^ 2 ∂GKEK.gibbs U ε)
      atTop (𝓝 0))
    (hmem : MemLp h (2 : ℝ≥0∞) (GKEK.gibbs U ε)) :
    Tendsto (fun t => ∫ x, (v t x) ^ 2 ∂GKEK.gibbs U ε)
      atTop (𝓝 (∫ x, (h x) ^ 2 ∂GKEK.gibbs U ε)) := by
  let μ : Measure (GKEK.Phase d) := GKEK.gibbs U ε
  let vExt : ℝ → GKEK.Phase d → ℝ := fun t => if 0 < t then v t else 0
  have hvMem (t : ℝ) : MemLp (vExt t) (2 : ℝ≥0∞) μ := by
    by_cases ht : 0 < t
    · have hsol := hstrip (t + 1) (by linarith)
      have htime : t ∈ Icc 0 (t + 1) := ⟨ht.le, by linarith⟩
      simpa [vExt, ht, μ] using hsol.slice_L2 t htime
    · simp [vExt, ht]
  let V : ℝ → Lp ℝ 2 μ := fun t => (hvMem t).toLp (vExt t)
  let H : Lp ℝ 2 μ := hmem.toLp h
  have hdiffSq : Tendsto
      (fun t => ∫ x, (vExt t x - h x) ^ 2 ∂μ) atTop (𝓝 0) := by
    have hEq : (fun t => ∫ x, (vExt t x - h x) ^ 2 ∂μ) =ᶠ[atTop]
        (fun t => ∫ x, (v t x - h x) ^ 2 ∂GKEK.gibbs U ε) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simp [vExt, ht, μ]
    exact hL2.congr' hEq.symm
  have hroot : Tendsto
      (fun t => Real.sqrt (∫ x, (vExt t x - h x) ^ 2 ∂μ)) atTop (𝓝 0) := by
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hdiffSq
    have hsqrt' : Tendsto
        (fun t => Real.sqrt (∫ x, (vExt t x - h x) ^ 2 ∂μ))
        atTop (𝓝 (Real.sqrt 0)) := by
      convert hsqrt using 1
      rfl
    simpa only [Real.sqrt_zero] using hsqrt'
  have hnormDiff : Tendsto
      (fun t => eLpNorm (fun x => vExt t x - h x) (2 : ℝ≥0∞) μ)
      atTop (𝓝 0) := by
    have hEq : (fun t => eLpNorm (fun x => vExt t x - h x) (2 : ℝ≥0∞) μ) =ᶠ[atTop]
        (fun t => ENNReal.ofReal
          (Real.sqrt (∫ x, (vExt t x - h x) ^ 2 ∂μ))) := by
      filter_upwards with t
      exact pdeAbsorptionZeroDissipation_eLpNormSqSqrt μ _ ((hvMem t).sub hmem)
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hroot
    have h' := h.congr' hEq.symm
    simpa only [ENNReal.ofReal_zero] using h'
  have hLp : Tendsto V atTop (𝓝 H) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (f := vExt) hvMem h hmem).2 hnormDiff
  have hnorm : Tendsto (fun t => ‖V t‖) atTop (𝓝 ‖H‖) :=
    continuous_norm.continuousAt.tendsto.comp hLp
  have hsqV (t : ℝ) :
      (∫ x, (vExt t x) ^ 2 ∂μ) = ‖V t‖ ^ 2 := by
    have hnonneg : 0 ≤ ∫ x, (vExt t x) ^ 2 ∂μ :=
      integral_nonneg fun x => sq_nonneg (vExt t x)
    calc
      (∫ x, (vExt t x) ^ 2 ∂μ) =
          (Real.sqrt (∫ x, (vExt t x) ^ 2 ∂μ)) ^ 2 :=
        (Real.sq_sqrt hnonneg).symm
      _ = ((eLpNorm (vExt t) (2 : ℝ≥0∞) μ).toReal) ^ 2 := by
        rw [pdeAbsorptionZeroDissipation_eLpNormToRealSqrt μ (vExt t) (hvMem t)]
      _ = ‖V t‖ ^ 2 := by
        rw [Lp.norm_toLp]
  have hsqH :
      (∫ x, (h x) ^ 2 ∂μ) = ‖H‖ ^ 2 := by
    have hnonneg : 0 ≤ ∫ x, (h x) ^ 2 ∂μ :=
      integral_nonneg fun x => sq_nonneg (h x)
    calc
      (∫ x, (h x) ^ 2 ∂μ) =
          (Real.sqrt (∫ x, (h x) ^ 2 ∂μ)) ^ 2 :=
        (Real.sq_sqrt hnonneg).symm
      _ = ((eLpNorm h (2 : ℝ≥0∞) μ).toReal) ^ 2 := by
        rw [pdeAbsorptionZeroDissipation_eLpNormToRealSqrt μ h hmem]
      _ = ‖H‖ ^ 2 := by rw [Lp.norm_toLp]
  have hnormSq : Tendsto (fun t => ‖V t‖ ^ 2) atTop (𝓝 (‖H‖ ^ 2)) := by
    exact (continuous_id.pow 2).continuousAt.tendsto.comp hnorm
  have hExt : Tendsto
      (fun t => ∫ x, (vExt t x) ^ 2 ∂μ) atTop
      (𝓝 (∫ x, (h x) ^ 2 ∂μ)) := by
    rw [hsqH]
    exact hnormSq.congr' (Filter.Eventually.of_forall fun t => (hsqV t).symm)
  have hEq : (fun t => ∫ x, (vExt t x) ^ 2 ∂μ) =ᶠ[atTop]
      (fun t => ∫ x, (v t x) ^ 2 ∂GKEK.gibbs U ε) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp [vExt, ht, μ]
  exact hExt.congr' hEq

private theorem pdeAbsorptionZeroDissipationGlobalSolution {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hUnonneg : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε j : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hj : 0 < j)
    (A B : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (v : ℝ → GKEK.Phase d → ℝ)
    (hstrip : ∀ T, 0 < T → GKEK.IsKineticCauchySolution .forward U γ ε T
      (fun _ => 1) (fun _ => 0)
      (fun x => j * (interior A.1 ∪ interior B.1).indicator (fun _ => 1) x) v) :
    GKEK.Internal.Wells.kineticCauchySolution .forward U hUlip hUnonneg hUconf
      γ hγ ε hε (fun _ => 1) (fun _ => 0)
      (fun x => j * (interior A.1 ∪ interior B.1).indicator (fun _ => 1) x) v := by
  classical
  let S : Set (GKEK.Phase d) := interior A.1 ∪ interior B.1
  let κ : GKEK.Phase d → ℝ := fun x => j * S.indicator (fun _ => (1 : ℝ)) x
  have hSopen : IsOpen S := isOpen_interior.union isOpen_interior
  have hSmeas : MeasurableSet S := hSopen.measurableSet
  have hκmeas : Measurable κ := by
    dsimp [κ]
    exact measurable_const.mul (measurable_const.indicator hSmeas)
  have hκDomain : GKEK.MeasurableOnDomain Set.univ κ := by
    change Measurable (fun x : {x // x ∈ (Set.univ : Set (GKEK.Phase d))} => κ x.1)
    exact hκmeas.comp measurable_subtype_coe
  have hκBound : GKEK.EssentiallyBoundedOn volume Set.univ κ := by
    unfold GKEK.EssentiallyBoundedOn
    apply memLp_top_of_bound
      (hκmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self) j
    filter_upwards with x
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ S <;>
      simp [κ, hx, abs_of_pos hj, hj.le]
  have hκNonneg : ∀ᵐ x ∂volume, 0 ≤ κ x := by
    filter_upwards with x
    by_cases hx : x ∈ S <;> simp [κ, hx, hj.le]
  have hfDomain : GKEK.MeasurableOnDomain Set.univ
      (fun _ : GKEK.Phase d => (1 : ℝ)) := by
    change Measurable (fun x : {x // x ∈ (Set.univ : Set (GKEK.Phase d))} => (1 : ℝ))
    exact measurable_const
  have hgDomain : GKEK.MeasurableOnDomain
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) := by
    change Measurable (fun z : {z : ℝ × GKEK.Phase d //
      z ∈ Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))} => (0 : ℝ))
    exact measurable_const
  have hfBound : GKEK.EssentiallyBoundedOn volume Set.univ
      (fun _ : GKEK.Phase d => (1 : ℝ)) := by
    unfold GKEK.EssentiallyBoundedOn
    exact memLp_top_const 1
  have hgBound : GKEK.EssentiallyBoundedOn volume
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) := by
    unfold GKEK.EssentiallyBoundedOn
    exact memLp_top_const 0
  refine ⟨hfDomain, hκDomain, hgDomain, hfBound, hκBound, hgBound, hκNonneg, ?_⟩
  intro T hT
  simpa [S, κ] using hstrip T hT

private theorem pdeAbsorptionZeroDissipationLimitBelowTime {d : ℕ}
    (v : ℝ → GKEK.Phase d → ℝ) (h : GKEK.Phase d → ℝ)
    (hdecreasing : ∀ t s, 0 < t → 0 < s → ∀ x,
      0 ≤ v (t + s) x ∧ v (t + s) x ≤ v t x ∧ v t x ≤ 1)
    (hpoint : ∀ x, Tendsto (fun t => v t x) atTop (𝓝 (h x)))
    (t : ℝ) (ht : 0 < t) (x : GKEK.Phase d) : h x ≤ v t x := by
  have hEventually : ∀ᶠ s : ℝ in atTop, v s x ≤ v t x := by
    filter_upwards [eventually_ge_atTop (t + 1)] with s hs
    have hs' : 0 < s - t := by linarith
    have hmono := hdecreasing t (s - t) ht hs' x
    have heq : t + (s - t) = s := by ring
    simpa [heq] using hmono.2.1
  exact le_of_tendsto (hpoint x) hEventually

private theorem pdeAbsorptionZeroDissipationLimitBounds {d : ℕ}
    (v : ℝ → GKEK.Phase d → ℝ) (h : GKEK.Phase d → ℝ)
    (hdecreasing : ∀ t s, 0 < t → 0 < s → ∀ x,
      0 ≤ v (t + s) x ∧ v (t + s) x ≤ v t x ∧ v t x ≤ 1)
    (hpoint : ∀ x, Tendsto (fun t => v t x) atTop (𝓝 (h x))) :
    (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧
    (∀ t, 0 < t → ∀ x, 0 ≤ v t x ∧ v t x ≤ 1) := by
  constructor
  · intro x
    have hlow : ∀ᶠ t : ℝ in atTop, 0 ≤ v t x := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht' : 0 < t := by linarith
      have hmono := hdecreasing t 1 ht' zero_lt_one x
      exact le_trans hmono.1 hmono.2.1
    have hhigh : ∀ᶠ t : ℝ in atTop, v t x ≤ 1 := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      exact (hdecreasing t 1 (by linarith) zero_lt_one x).2.2
    exact ⟨ge_of_tendsto (hpoint x) hlow, le_of_tendsto (hpoint x) hhigh⟩
  · intro t ht x
    have hmono := hdecreasing t 1 ht zero_lt_one x
    exact ⟨le_trans hmono.1 hmono.2.1, hmono.2.2⟩

private theorem pdeAbsorptionZeroDissipationWindowAverageBounds {d : ℕ}
    (v : ℝ → GKEK.Phase d → ℝ) (h : GKEK.Phase d → ℝ)
    (hcont : ContinuousOn (Function.uncurry v)
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
    (hdecreasing : ∀ t s, 0 < t → 0 < s → ∀ x,
      0 ≤ v (t + s) x ∧ v (t + s) x ≤ v t x ∧ v t x ≤ 1)
    (hpoint : ∀ x, Tendsto (fun t => v t x) atTop (𝓝 (h x)))
    (T : ℝ) (hT : 0 < T) (x : GKEK.Phase d) :
    h x ≤ (∫ t in Icc T (T + 1), v t x ∂volume) ∧
      (∫ t in Icc T (T + 1), v t x ∂volume) ≤ v T x := by
  have hmap : ContinuousOn (fun t : ℝ => (t, x)) (Icc T (T + 1)) :=
    (continuous_id.prodMk continuous_const).continuousOn
  have hmaps : MapsTo (fun t : ℝ => (t, x)) (Icc T (T + 1))
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    intro t ht
    exact ⟨lt_of_lt_of_le hT ht.1, Set.mem_univ _⟩
  have hvcont : ContinuousOn (fun t => v t x) (Icc T (T + 1)) := by
    have hc := hcont.comp hmap hmaps
    change ContinuousOn (Function.uncurry v ∘ fun t => (t, x)) (Icc T (T + 1)) at hc
    exact hc
  have hvint : IntegrableOn (fun t => v t x) (Icc T (T + 1)) volume :=
    hvcont.integrableOn_compact isCompact_Icc
  have hconstInt : IntegrableOn (fun _ : ℝ => h x) (Icc T (T + 1)) volume :=
    integrableOn_const measure_Icc_lt_top.ne
  have hconst : ∫ t in Icc T (T + 1), h x ∂volume = h x := by
    rw [setIntegral_const, smul_eq_mul]
    simp
  have hlowPoint : ∀ t ∈ Icc T (T + 1), h x ≤ v t x := by
    intro t ht
    exact pdeAbsorptionZeroDissipationLimitBelowTime v h hdecreasing hpoint t
      (lt_of_lt_of_le hT ht.1) x
  have hhighPoint : ∀ t ∈ Icc T (T + 1), v t x ≤ v T x := by
    intro t ht
    by_cases hEq : t = T
    · simp [hEq]
    · have hlt : T < t := lt_of_le_of_ne ht.1 (Ne.symm hEq)
      have hts : 0 < t - T := by linarith
      have hmono := hdecreasing T (t - T) hT hts x
      have heq : T + (t - T) = t := by ring
      simpa [heq] using hmono.2.1
  have hlow := setIntegral_mono_on hconstInt hvint measurableSet_Icc hlowPoint
  have hhighInt : IntegrableOn (fun _ : ℝ => v T x) (Icc T (T + 1)) volume :=
    integrableOn_const measure_Icc_lt_top.ne
  have hhigh := setIntegral_mono_on hvint hhighInt measurableSet_Icc hhighPoint
  constructor
  · rw [← hconst]
    exact hlow
  · calc
      (∫ t in Icc T (T + 1), v t x ∂volume) ≤
          ∫ t in Icc T (T + 1), v T x ∂volume := hhigh
      _ = v T x := by
        rw [setIntegral_const, smul_eq_mul]
        simp

private theorem pdeAbsorptionZeroDissipationWindowAverageTendsto {d : ℕ}
    (v : ℝ → GKEK.Phase d → ℝ) (h : GKEK.Phase d → ℝ)
    (hcont : ContinuousOn (Function.uncurry v)
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
    (hdecreasing : ∀ t s, 0 < t → 0 < s → ∀ x,
      0 ≤ v (t + s) x ∧ v (t + s) x ≤ v t x ∧ v t x ≤ 1)
    (hpoint : ∀ x, Tendsto (fun t => v t x) atTop (𝓝 (h x)))
    (x : GKEK.Phase d) :
    Tendsto (fun T => ∫ t in Icc T (T + 1), v t x ∂volume) atTop (𝓝 (h x)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => h x) atTop (𝓝 (h x)))
    (hpoint x)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact (pdeAbsorptionZeroDissipationWindowAverageBounds v h hcont hdecreasing
      hpoint T hT x).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact (pdeAbsorptionZeroDissipationWindowAverageBounds v h hcont hdecreasing
      hpoint T hT x).2

private theorem pdeAbsorptionZeroDissipationVolumeGibbsCompact {d : ℕ}
    (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hUlip : LocallyLipschitz U) (hUnonneg : ∀ q, 0 ≤ U q)
    (hconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧
      volume.restrict K ≤ c • (GKEK.gibbs U ε).restrict K := by
  classical
  rcases hconf with ⟨a₀, ha₀, C₀, hC₀, hconf⟩
  let hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U :=
    ⟨a₀, C₀, ha₀, hC₀, hconf⟩
  obtain ⟨a, b, ha, _, hρ⟩ :=
    (GKEK.Internal.Cauchy.kineticDivergenceFiniteWeight
      hd U ε hε hUlip hUnonneg hConf).2 K hK
  let ρ : GKEK.Phase d → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)
  let c : ℝ≥0∞ := (ENNReal.ofReal a)⁻¹
  have hc : c ≠ ⊤ := by
    dsimp [c]
    exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ha).ne'
  have hpoint : (fun _ : GKEK.Phase d => (1 : ℝ≥0∞)) ≤ᵐ[volume.restrict K]
      (fun x => c * ρ x) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    have haρ : ENNReal.ofReal a ≤ ENNReal.ofReal (GKEK.gibbsDensity U ε x) :=
      ENNReal.ofReal_le_ofReal (hρ x hx).1
    dsimp [c, ρ]
    calc
      1 = ENNReal.ofReal a * (ENNReal.ofReal a)⁻¹ := by
        rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr ha).ne'
          ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (GKEK.gibbsDensity U ε x) * (ENNReal.ofReal a)⁻¹ := by
        gcongr
      _ = (ENNReal.ofReal a)⁻¹ * ENNReal.ofReal (GKEK.gibbsDensity U ε x) := by
        rw [mul_comm]
  have hwith := withDensity_mono (μ := volume.restrict K) hpoint
  have hwith' : volume.restrict K ≤
      (volume.restrict K).withDensity (fun x => c * ρ x) := by
    simpa using hwith
  have hscale := withDensity_smul' (μ := volume.restrict K) c ρ hc
  rw [show (fun x => c * ρ x) = c • ρ by rfl, hscale] at hwith'
  have hrestrict : (volume.restrict K).withDensity ρ = (GKEK.gibbs U ε).restrict K := by
    dsimp [ρ, GKEK.gibbs, GKEK.gibbsDensity]
    rw [restrict_withDensity hK.measurableSet]
  rw [hrestrict] at hwith'
  exact ⟨c, hc, hwith'⟩

private theorem pdeAbsorptionZeroDissipationGibbsLeVolume {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hU0 : ∀ q, 0 ≤ U q) : GKEK.gibbs U ε ≤ volume := by
  change volume.withDensity (fun x =>
    ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤ volume
  calc
    volume.withDensity (fun x =>
        ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤
        volume.withDensity (fun _ : GKEK.Phase d => (1 : ℝ≥0∞)) := by
      apply withDensity_mono
      filter_upwards [] with x
      apply ENNReal.ofReal_le_one.mpr
      rw [Real.exp_le_one_iff]
      have hham : 0 ≤ GKEK.ham U x := by
        rw [GKEK.ham]
        exact add_nonneg (hU0 x.q) (by positivity)
      have hquot : 0 ≤ GKEK.ham U x / ε := div_nonneg hham hε.le
      have hneg : -GKEK.ham U x / ε = -(GKEK.ham U x / ε) := by ring
      rw [hneg]
      linarith
    _ = volume := by
      change volume.withDensity (1 : GKEK.Phase d → ℝ≥0∞) = volume
      exact withDensity_one

private theorem pdeAbsorptionZeroDissipationGibbsStripToVolumeLocal {d : ℕ}
    (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (ε S : ℝ) (hε : 0 < ε)
    (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : MemLp G (2 : ℝ≥0∞)
      ((volume.restrict (Ioo 0 S)).prod (GKEK.gibbs U ε))) :
    GKEK.LocallyMemLpOn volume
      (Ioo 0 S ×ˢ (Set.univ : Set (GKEK.Phase d))) G := by
  intro K hK hKD
  let Kt := Prod.fst '' K
  let Kx := Prod.snd '' K
  have hKt : IsCompact Kt := hK.image continuous_fst
  have hKx : IsCompact Kx := hK.image continuous_snd
  have hKtSub : Kt ⊆ Ioo 0 S := by
    rintro t ⟨z, hz, rfl⟩
    exact (hKD hz).1
  have hKRect : K ⊆ Kt ×ˢ Kx := by
    rintro ⟨t, x⟩ hz
    exact ⟨⟨(t, x), hz, rfl⟩, ⟨(t, x), hz, rfl⟩⟩
  have hrect : (volume.restrict Kt).prod (volume.restrict Kx) =
      (volume.prod volume).restrict (Kt ×ˢ Kx) := by
    simpa using (Measure.prod_restrict (μ := volume) (ν := volume) Kt Kx)
  obtain ⟨c, hc, hphase⟩ :=
    pdeAbsorptionZeroDissipationVolumeGibbsCompact hd U ε hε hUlip hU0
      hconf Kx hKx
  have hphase' : volume.restrict Kx ≤ c • GKEK.gibbs U ε := by
    calc
      volume.restrict Kx ≤ c • (GKEK.gibbs U ε).restrict Kx := hphase
      _ ≤ c • GKEK.gibbs U ε := by
        apply Measure.le_iff.2
        intro E hE
        simp only [smul_apply]
        gcongr
        exact Measure.restrict_le_self
  have htime : volume.restrict Kt ≤ volume.restrict (Ioo 0 S) :=
    Measure.restrict_mono_set volume hKtSub
  have hprod : (volume.restrict Kt).prod (volume.restrict Kx) ≤
      c • ((volume.restrict (Ioo 0 S)).prod (GKEK.gibbs U ε)) := by
    calc
      (volume.restrict Kt).prod (volume.restrict Kx) ≤
          (volume.restrict (Ioo 0 S)).prod (c • GKEK.gibbs U ε) :=
        Measure.prod_mono htime hphase'
      _ = c • ((volume.restrict (Ioo 0 S)).prod (GKEK.gibbs U ε)) :=
        Measure.prod_smul_right c
  have hKmeasure : volume.restrict K ≤
      (volume.restrict Kt).prod (volume.restrict Kx) := by
    rw [hrect]
    exact Measure.restrict_mono_set (volume.prod volume) hKRect
  exact hG.of_measure_le_smul hc (hKmeasure.trans hprod)

set_option linter.style.haveILetI false in
/-- Supporting export for the zero dissipation limit step in the proof of Lemma
(ca:lem:pde-absorption-decay): one fixed spacetime weak-gradient representative has the local Gibbs
`L²` bounds and its unit-window dissipation-plus-absorption energy tends to zero. The full
stationary limit bundle is exported by `pdeAbsorptionZeroDissipationLimit`. -/
theorem pdeAbsorptionZeroDissipationWindowEnergy {d : ℕ}
    (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hUnonneg : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε j : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (_hj : 0 < j)
    (A B : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (v : ℝ → GKEK.Phase d → ℝ) (h : GKEK.Phase d → ℝ)
    (hstrip : ∀ T, 0 < T → GKEK.IsKineticCauchySolution .forward U γ ε T
      (fun _ => 1) (fun _ => 0)
      (fun x => j * (interior A.1 ∪ interior B.1).indicator (fun _ => 1) x) v)
    (hdecreasing : ∀ t s, 0 < t → 0 < s → ∀ x,
      0 ≤ v (t + s) x ∧ v (t + s) x ≤ v t x ∧ v t x ≤ 1)
    (hL2 : Tendsto (fun t => ∫ x, (v t x - h x) ^ 2 ∂GKEK.gibbs U ε)
      atTop (𝓝 0))
    (hmem : MemLp h (2 : ℝ≥0∞) (GKEK.gibbs U ε)) :
    ∃ G : ℝ × GKEK.Phase d → GKEK.Pos d,
      GKEK.HasWeakMomentumGradientSpacetimeOn
        (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) (Function.uncurry v) G ∧
      (∀ T, 0 < T → MemLp G (2 : ℝ≥0∞)
        ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))) ∧
      Tendsto (fun T => ∫ t in Icc T (T + 1),
        (γ * ε * (∫ x, ‖G (t, x)‖ ^ 2 ∂GKEK.gibbs U ε) +
          j * (∫ x in (interior A.1 ∪ interior B.1), (v t x) ^ 2
            ∂GKEK.gibbs U ε)) ∂volume) atTop (𝓝 0) ∧
      (∀ T, 0 < T →
        Integrable (fun t => ∫ x, ‖G (t, x)‖ ^ 2 ∂GKEK.gibbs U ε)
          (volume.restrict (Icc T (T + 1))) ∧
        Integrable (fun t => γ * ε *
          (∫ x, ‖G (t, x)‖ ^ 2 ∂GKEK.gibbs U ε) +
          j * (∫ x in (interior A.1 ∪ interior B.1), (v t x) ^ 2
            ∂GKEK.gibbs U ε)) (volume.restrict (Icc T (T + 1)))) ∧
      ∀ n : ℕ,
        G =ᵐ[volume.restrict (Ioo 0 ((n : ℝ) + 1) ×ˢ Set.univ)]
          Classical.choose ((hstrip ((n : ℝ) + 1) (by positivity)).graph) := by
  classical
  let κ : GKEK.Phase d → ℝ := fun x =>
    j * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x
  let Sset : Set (GKEK.Phase d) := interior A.1 ∪ interior B.1
  obtain ⟨G, hGmeas, hGweak, ⟨hGmem, hGrepStrip⟩⟩ :=
    pdeAbsorptionZeroDissipationGlobalGradientFields U γ ε j A.1 B.1 v hstrip
  obtain ⟨c, hc, C, hC, hconfLower⟩ := hUconf
  let hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U :=
    ⟨c, C, hc, hC, hconfLower⟩
  have hbounds := pdeAbsorptionZeroDissipationPointwiseBounds U ε v
    hdecreasing (hstrip 1 (by norm_num)).initial
  have hSmeas : MeasurableSet Sset :=
    isOpen_interior.union isOpen_interior |>.measurableSet
  have hκmeas : Measurable κ := by
    dsimp [κ, Sset]
    exact measurable_const.mul (measurable_const.indicator hSmeas)
  have hκpenalty (t : ℝ) :
      (∫ x, κ x * (v t x) ^ 2 ∂GKEK.gibbs U ε) =
        j * (∫ x in Sset, (v t x) ^ 2 ∂GKEK.gibbs U ε) := by
    calc
      (∫ x, κ x * (v t x) ^ 2 ∂GKEK.gibbs U ε) =
          ∫ x, Sset.indicator (fun y => j * (v t y) ^ 2) x
            ∂GKEK.gibbs U ε := by
              apply integral_congr_ae
              filter_upwards with x
              by_cases hx : x ∈ Sset <;> simp [κ, Sset, hx]
      _ = ∫ x in Sset, j * (v t x) ^ 2 ∂GKEK.gibbs U ε :=
            integral_indicator hSmeas
      _ = j * (∫ x in Sset, (v t x) ^ 2 ∂GKEK.gibbs U ε) := by
            rw [integral_const_mul]
  have hNormSq := pdeAbsorptionZeroDissipationL2NormLimit U γ ε κ v h
    hstrip hL2 hmem
  have hshift : Tendsto (fun T : ℝ => T + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_id
  have hNormSqShift := hNormSq.comp hshift
  have hNormSqDiff : Tendsto
      (fun T =>
        (∫ x, (v T x) ^ 2 ∂GKEK.gibbs U ε) -
          ∫ x, (v (T + 1) x) ^ 2 ∂GKEK.gibbs U ε)
      atTop (𝓝 0) := by
    simpa using hNormSq.sub hNormSqShift
  have hHalfDiff : Tendsto
      (fun T => (1 / 2) *
        ((∫ x, (v T x) ^ 2 ∂GKEK.gibbs U ε) -
          ∫ x, (v (T + 1) x) ^ 2 ∂GKEK.gibbs U ε))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 / 2 : ℝ))
      atTop (𝓝 (1 / 2))).mul hNormSqDiff
  let energyDensity : ℝ → ℝ := fun t =>
    γ * ε * (∫ x, ‖G (t, x)‖ ^ 2 ∂GKEK.gibbs U ε) +
      ∫ x, κ x * (v t x) ^ 2 ∂GKEK.gibbs U ε
  have hEnergyWindow (T : ℝ) (hT : 0 < T) :
      (∫ t in Icc T (T + 1),
        (γ * ε * (∫ x, ‖G (t, x)‖ ^ 2 ∂GKEK.gibbs U ε) +
          j * (∫ x in Sset, (v t x) ^ 2 ∂GKEK.gibbs U ε)) ∂volume) =
        (1 / 2) *
          ((∫ x, (v T x) ^ 2 ∂GKEK.gibbs U ε) -
            ∫ x, (v (T + 1) x) ^ 2 ∂GKEK.gibbs U ε) ∧
      Integrable
        (fun t => ∫ x, ‖G (t, x)‖ ^ 2 ∂GKEK.gibbs U ε)
        (volume.restrict (Icc T (T + 1))) ∧
      Integrable
        (fun t => γ * ε * (∫ x, ‖G (t, x)‖ ^ 2 ∂GKEK.gibbs U ε) +
          j * (∫ x in Sset, (v t x) ^ 2 ∂GKEK.gibbs U ε))
        (volume.restrict (Icc T (T + 1))) := by
    let S := T + 2
    have hS : 0 < S := by dsimp [S]; linarith
    let sol := hstrip S hS
    let hdata := sol.data.2
    let hLions := pdeAbsorptionZeroDissipationLionsOutput U γ ε S j hS
      A.1 B.1 v sol hdecreasing
    have hGmemS := hGmem S hS
    have hsub : Ioo 0 S ×ˢ (Set.univ : Set (GKEK.Phase d)) ⊆
        Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)) := by
      intro z hz
      exact ⟨hz.1.1, Set.mem_univ _⟩
    have hGweakS := pdeAbsorptionZeroDissipationRestrictWeakGradient
      (Ioo 0 S ×ˢ Set.univ) (Ioi 0 ×ˢ Set.univ)
      (isOpen_Ioo.prod isOpen_univ) hsub (Function.uncurry v) G hGweak
    have hEnergy := GKEK.Internal.Cauchy.kineticCauchyEnergy
      hd U γ ε S hγ hε hS hUlip hUnonneg hConf (fun _ => (1 : ℝ))
      (fun _ => (0 : ℝ)) κ v hdata hLions G hGmemS hGweakS
    let μx := GKEK.gibbs U ε
    let μt := volume.restrict (Ioo 0 S)
    let μprod := μt.prod μx
    let H : ℝ × GKEK.Phase d → GKEK.Pos d := Classical.choose sol.graph
    have hGraph := Classical.choose_spec sol.graph
    have huMem : MemLp (Function.uncurry v) (2 : ℝ≥0∞) μprod := by
      simpa [μprod, μt, μx] using hGraph.1
    letI instZeroDissipationFiniteGibbs : IsFiniteMeasure μx :=
      GKEK.Internal.Cauchy.kineticCauchyEnergyGibbsFinite U ε hε hUlip hConf
    letI instZeroDissipationFiniteTime : IsFiniteMeasure μt := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ]
      exact measure_Ioo_lt_top
    letI instZeroDissipationFiniteProduct : IsFiniteMeasure μprod := by
      dsimp [μprod]
      infer_instance
    have htimeAE : ∀ᵐ z ∂μprod, z.1 ∈ Ioo 0 S := by
      rw [Measure.ae_prod_iff_ae_ae (μ := μt) (ν := μx)
        (by measurability : MeasurableSet {z : ℝ × GKEK.Phase d | z.1 ∈ Ioo 0 S})]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      filter_upwards with x
      exact ht
    have huTop : MemLp (Function.uncurry v) ⊤ μprod := by
      apply MemLp.of_bound huMem.aestronglyMeasurable 1
      filter_upwards [htimeAE] with z hz
      have hv := hbounds.1 z.1 hz.1 z.2
      change ‖v z.1 z.2‖ ≤ 1
      simpa using abs_le.mpr ⟨by linarith, hv.2⟩
    have hκTop : MemLp (fun z : ℝ × GKEK.Phase d => κ z.2) ⊤ μprod := by
      have hκsm : AEStronglyMeasurable
          (fun z : ℝ × GKEK.Phase d => κ z.2) μprod :=
        (hκmeas.comp measurable_snd).aestronglyMeasurable
      apply MemLp.of_bound hκsm ‖j‖
      filter_upwards with z
      dsimp [κ, Sset]
      by_cases hz : z.2 ∈ interior A.1 ∪ interior B.1 <;> simp [hz]
    have huSqTop : MemLp
        (fun z : ℝ × GKEK.Phase d => (Function.uncurry v z) ^ 2) ⊤ μprod := by
      have hmul := MemLp.mul (p := (⊤ : ℝ≥0∞)) (q := ⊤) (r := ⊤)
        huTop huTop
      have heq : (fun z : ℝ × GKEK.Phase d => (Function.uncurry v z) ^ 2) =
          fun z => Function.uncurry v z * Function.uncurry v z := by
        funext z
        ring
      rw [heq]
      exact hmul
    have hpenTop : MemLp
        (fun z : ℝ × GKEK.Phase d => κ z.2 * (Function.uncurry v z) ^ 2)
        ⊤ μprod := by
      have hmul := MemLp.mul (p := (⊤ : ℝ≥0∞)) (q := ⊤) (r := ⊤)
        hκTop huSqTop
      exact hmul
    have hpenProd : Integrable
        (fun z : ℝ × GKEK.Phase d => κ z.2 * (Function.uncurry v z) ^ 2)
        μprod := memLp_one_iff_integrable.mp (hpenTop.mono_exponent (by norm_num))
    have hgradProd : Integrable (fun z : ℝ × GKEK.Phase d => ‖G z‖ ^ 2)
        μprod := by
      simpa [μprod, μt, μx] using hGmemS.integrable_norm_rpow
        (by norm_num) (by norm_num)
    have hpenTime : Integrable
        (fun t => ∫ x, κ x * (v t x) ^ 2 ∂μx) μt := by
      simpa [μprod, μt, μx, Function.uncurry] using hpenProd.integral_prod_left
    have hgradTime : Integrable
        (fun t => ∫ x, ‖G (t, x)‖ ^ 2 ∂μx) μt := by
      simpa [μprod, μt, μx] using hgradProd.integral_prod_left
    have hEnergyIntegrable : Integrable energyDensity μt := by
      change Integrable (fun t => γ * ε *
        (∫ x, ‖G (t, x)‖ ^ 2 ∂μx) +
        ∫ x, κ x * (v t x) ^ 2 ∂μx) μt
      exact (hgradTime.const_mul (γ * ε)).add hpenTime
    have hEnergyAt (t : ℝ) (ht0 : 0 ≤ t) (htS : t ≤ S) :
        (1 / 2) * ∫ x, (v t x) ^ 2 ∂μx +
          ∫ s in Ioo 0 t, energyDensity s ∂volume =
        (1 / 2) * ∫ x, (1 : ℝ) ^ 2 ∂μx := by
      simpa [energyDensity, μx, κ] using hEnergy t ⟨ht0, htS⟩
    have hTplus : T + 1 ≤ S := by dsimp [S]; linarith
    have hTS : T ≤ S := by linarith
    have hEnergyT := hEnergyAt T (le_of_lt hT) hTS
    have hEnergyT1 := hEnergyAt (T + 1) (by linarith) hTplus
    have htimeWindowSub : volume.restrict (Ioo 0 (T + 1)) ≤ μt :=
      Measure.restrict_mono_set volume (by
        intro t ht
        exact ⟨ht.1, lt_of_lt_of_le ht.2 (by dsimp [S]; linarith)⟩)
    have hFintWindow : IntegrableOn energyDensity (Ioo 0 (T + 1)) volume :=
      hEnergyIntegrable.mono_measure htimeWindowSub
    have hIF0T : IntervalIntegrable energyDensity volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2
        (hFintWindow.mono_set (Ioo_subset_Ioo_right (by linarith)))
    have hIFT1 : IntervalIntegrable energyDensity volume T (T + 1) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).2
        (hFintWindow.mono_set (Ioo_subset_Ioo_left (by linarith)))
    have hsplitIntervals := intervalIntegral.integral_add_adjacent_intervals hIF0T hIFT1
    have hIoo0T :
        (∫ s in Ioo 0 T, energyDensity s ∂volume) =
          ∫ s in (0 : ℝ)..T, energyDensity s ∂volume := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le]
    have hIooT1 :
        (∫ s in Ioo T (T + 1), energyDensity s ∂volume) =
          ∫ s in T..(T + 1), energyDensity s ∂volume := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
    have hIoo0T1 :
        (∫ s in Ioo 0 (T + 1), energyDensity s ∂volume) =
          ∫ s in (0 : ℝ)..(T + 1), energyDensity s ∂volume := by
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith)]
    have hsplit :
        (∫ s in Ioo 0 T, energyDensity s ∂volume) +
          ∫ s in Ioo T (T + 1), energyDensity s ∂volume =
        ∫ s in Ioo 0 (T + 1), energyDensity s ∂volume := by
      rw [hIoo0T, hIooT1, hIoo0T1]
      exact hsplitIntervals
    have hWindowOpen :
        (∫ s in Ioo T (T + 1), energyDensity s ∂volume) =
          (1 / 2) *
            ((∫ x, (v T x) ^ 2 ∂μx) - ∫ x, (v (T + 1) x) ^ 2 ∂μx) := by
      linarith [hEnergyT, hEnergyT1, hsplit]
    have hWindowIndicator :
        (∫ t in Ioo T (T + 1), energyDensity t ∂volume) =
          ∫ t in Ioo T (T + 1),
            (γ * ε * (∫ x, ‖G (t, x)‖ ^ 2 ∂GKEK.gibbs U ε) +
              j * (∫ x in Sset, (v t x) ^ 2 ∂GKEK.gibbs U ε)) ∂volume := by
      apply integral_congr_ae
      filter_upwards with t
      simp only [energyDensity, Sset]
      rw [hκpenalty t]
    have hWindowEq :
      (∫ t in Icc T (T + 1),
        (γ * ε * (∫ x, ‖G (t, x)‖ ^ 2 ∂GKEK.gibbs U ε) +
          j * (∫ x in Sset, (v t x) ^ 2 ∂GKEK.gibbs U ε)) ∂volume) =
        (1 / 2) *
          ((∫ x, (v T x) ^ 2 ∂μx) - ∫ x, (v (T + 1) x) ^ 2 ∂μx) := by
      calc
        (∫ t in Icc T (T + 1),
          (γ * ε * (∫ x, ‖G (t, x)‖ ^ 2 ∂GKEK.gibbs U ε) +
            j * (∫ x in Sset, (v t x) ^ 2 ∂GKEK.gibbs U ε)) ∂volume) =
            ∫ t in Ioo T (T + 1),
              (γ * ε * (∫ x, ‖G (t, x)‖ ^ 2 ∂GKEK.gibbs U ε) +
                j * (∫ x in Sset, (v t x) ^ 2 ∂GKEK.gibbs U ε)) ∂volume :=
        setIntegral_congr_set Ioo_ae_eq_Icc.symm
        _ = ∫ t in Ioo T (T + 1), energyDensity t ∂volume := hWindowIndicator.symm
        _ = (1 / 2) *
            ((∫ x, (v T x) ^ 2 ∂μx) - ∫ x, (v (T + 1) x) ^ 2 ∂μx) := hWindowOpen
    have hIccSub : Icc T (T + 1) ⊆ Ioo 0 S := by
      intro t ht
      exact ⟨lt_of_lt_of_le hT ht.1,
        lt_of_le_of_lt ht.2 (by dsimp [S]; linarith)⟩
    have hIccMeasure : volume.restrict (Icc T (T + 1)) ≤ μt :=
      Measure.restrict_mono_set volume hIccSub
    have hGradIcc : Integrable
        (fun t => ∫ x, ‖G (t, x)‖ ^ 2 ∂GKEK.gibbs U ε)
        (volume.restrict (Icc T (T + 1))) := hgradTime.mono_measure hIccMeasure
    have hEnergyIcc : Integrable energyDensity
        (volume.restrict (Icc T (T + 1))) :=
      hEnergyIntegrable.mono_measure hIccMeasure
    have hTargetAE : (fun t => γ * ε *
        (∫ x, ‖G (t, x)‖ ^ 2 ∂GKEK.gibbs U ε) +
        j * (∫ x in Sset, (v t x) ^ 2 ∂GKEK.gibbs U ε)) =ᵐ[
          volume.restrict (Icc T (T + 1))] energyDensity := by
      filter_upwards with t
      simp only [energyDensity, Sset]
      rw [hκpenalty t]
    exact ⟨hWindowEq, hGradIcc, hEnergyIcc.congr hTargetAE.symm⟩
  have hWindowLimit : Tendsto (fun T =>
      ∫ t in Icc T (T + 1),
        (γ * ε * (∫ x, ‖G (t, x)‖ ^ 2 ∂GKEK.gibbs U ε) +
          j * (∫ x in Sset, (v t x) ^ 2 ∂GKEK.gibbs U ε)) ∂volume)
      atTop (𝓝 0) := by
    have hEq : (fun T =>
        ∫ t in Icc T (T + 1),
          (γ * ε * (∫ x, ‖G (t, x)‖ ^ 2 ∂GKEK.gibbs U ε) +
            j * (∫ x in Sset, (v t x) ^ 2 ∂GKEK.gibbs U ε)) ∂volume) =ᶠ[atTop]
        (fun T => (1 / 2) *
          ((∫ x, (v T x) ^ 2 ∂GKEK.gibbs U ε) -
            ∫ x, (v (T + 1) x) ^ 2 ∂GKEK.gibbs U ε)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact (hEnergyWindow T hT).1
    exact hHalfDiff.congr' hEq.symm
  have hWindowIntegrable : ∀ T, 0 < T →
      Integrable (fun t => ∫ x, ‖G (t, x)‖ ^ 2 ∂GKEK.gibbs U ε)
        (volume.restrict (Icc T (T + 1))) ∧
      Integrable (fun t => γ * ε *
        (∫ x, ‖G (t, x)‖ ^ 2 ∂GKEK.gibbs U ε) +
        j * (∫ x in Sset, (v t x) ^ 2 ∂GKEK.gibbs U ε))
        (volume.restrict (Icc T (T + 1))) := by
    intro T hT
    exact ⟨(hEnergyWindow T hT).2.1, (hEnergyWindow T hT).2.2⟩
  exact ⟨G, hGweak, hGmem, hWindowLimit, hWindowIntegrable, hGrepStrip⟩

/-- The zero dissipation limit step in the proof of Lemma (ca:lem:pde-absorption-decay): the
limiting profile vanishes almost everywhere on the absorption set. -/
theorem pdeAbsorptionZeroDissipationVanishingOnAbsorptionSet {d : ℕ}
    (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hUnonneg : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε j : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hj : 0 < j)
    (A B : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (v : ℝ → GKEK.Phase d → ℝ) (h : GKEK.Phase d → ℝ)
    (hstrip : ∀ T, 0 < T → GKEK.IsKineticCauchySolution .forward U γ ε T
      (fun _ => 1) (fun _ => 0)
      (fun x => j * (interior A.1 ∪ interior B.1).indicator (fun _ => 1) x) v)
    (hdecreasing : ∀ t s, 0 < t → 0 < s → ∀ x,
      0 ≤ v (t + s) x ∧ v (t + s) x ≤ v t x ∧ v t x ≤ 1)
    (hpoint : ∀ x, Tendsto (fun t => v t x) atTop (𝓝 (h x)))
    (hL2 : Tendsto (fun t => ∫ x, (v t x - h x) ^ 2 ∂GKEK.gibbs U ε)
      atTop (𝓝 0))
    (hmem : MemLp h (2 : ℝ≥0∞) (GKEK.gibbs U ε)) :
    ∀ᵐ x ∂GKEK.gibbs U ε,
      x ∈ interior A.1 ∪ interior B.1 → h x = 0 := by
  classical
  let S : Set (GKEK.Phase d) := interior A.1 ∪ interior B.1
  let μ : Measure (GKEK.Phase d) := GKEK.gibbs U ε
  have hSmeas : MeasurableSet S := isOpen_interior.union isOpen_interior |>.measurableSet
  obtain ⟨G, hGsp, hGmem, hWindow, hWindowInt, hGrep⟩ :=
    pdeAbsorptionZeroDissipationWindowEnergy hd U hUlip hUnonneg hUconf
      γ ε j hγ hε hj A B v h hstrip hdecreasing hL2 hmem
  have hlimBounds := pdeAbsorptionZeroDissipationLimitBounds v h hdecreasing hpoint
  have hHsq : Integrable (fun x => h x ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using
      hmem.integrable_norm_rpow (by norm_num) (by norm_num)
  have hAbsorptionBound (T : ℝ) (hT : 0 < T) :
      j * (∫ x in S, h x ^ 2 ∂μ) ≤
        ∫ t in Icc T (T + 1),
          (γ * ε * (∫ x, ‖G (t, x)‖ ^ 2 ∂μ) +
            j * (∫ x in S, (v t x) ^ 2 ∂μ)) ∂volume := by
    let gradFn : ℝ → ℝ := fun t => ∫ x, ‖G (t, x)‖ ^ 2 ∂μ
    let penFn : ℝ → ℝ := fun t => j * (∫ x in S, (v t x) ^ 2 ∂μ)
    let totalFn : ℝ → ℝ := fun t => γ * ε * gradFn t + penFn t
    have hgradInt : Integrable gradFn (volume.restrict (Icc T (T + 1))) := by
      simpa [gradFn, μ] using (hWindowInt T hT).1
    have htotalInt : Integrable totalFn (volume.restrict (Icc T (T + 1))) := by
      simpa [totalFn, gradFn, penFn, μ] using (hWindowInt T hT).2
    have hpenInt : Integrable penFn (volume.restrict (Icc T (T + 1))) := by
      apply (htotalInt.sub (hgradInt.const_mul (γ * ε))).congr
      filter_upwards [] with t
      dsimp [totalFn, gradFn, penFn]
      ring
    have hconstInt : IntegrableOn (fun _ : ℝ => j * (∫ x in S, h x ^ 2 ∂μ))
        (Icc T (T + 1)) volume := integrableOn_const measure_Icc_lt_top.ne
    have hpenOn : IntegrableOn penFn (Icc T (T + 1)) volume := hpenInt
    have hphaseLe (t : ℝ) (ht : t ∈ Icc T (T + 1)) :
        j * (∫ x in S, h x ^ 2 ∂μ) ≤ penFn t := by
      have hvMem : MemLp (v t) (2 : ℝ≥0∞) μ := by
        let T' := T + 2
        have hT' : 0 < T' := by dsimp [T']; linarith
        have hsol := hstrip T' hT'
        have htSlice : t ∈ Icc 0 T' := by
          refine ⟨le_trans (le_of_lt hT) ht.1, ?_⟩
          dsimp [T']
          linarith [ht.2]
        simpa [μ] using hsol.slice_L2 t htSlice
      have hvSq : Integrable (fun x => (v t x) ^ 2) μ := by
        simpa [Real.norm_eq_abs, sq_abs] using
          hvMem.integrable_norm_rpow (by norm_num) (by norm_num)
      have hHOn : IntegrableOn (fun x => h x ^ 2) S μ :=
        hHsq.mono_measure Measure.restrict_le_self
      have hvOn : IntegrableOn (fun x => (v t x) ^ 2) S μ :=
        hvSq.mono_measure Measure.restrict_le_self
      have hpointwise : ∀ x ∈ S, h x ^ 2 ≤ (v t x) ^ 2 := by
        intro x hx
        have hh0 := (hlimBounds.1 x).1
        have hv0 := (hlimBounds.2 t (lt_of_lt_of_le hT ht.1) x).1
        have hhV := pdeAbsorptionZeroDissipationLimitBelowTime
          v h hdecreasing hpoint t (lt_of_lt_of_le hT ht.1) x
        nlinarith [mul_le_mul_of_nonneg_left hhV hh0,
          mul_le_mul_of_nonneg_right hhV hv0]
      have hphaseIntegral := setIntegral_mono_on hHOn hvOn hSmeas hpointwise
      dsimp [penFn]
      exact mul_le_mul_of_nonneg_left hphaseIntegral hj.le
    have hcompare := setIntegral_mono_on hconstInt hpenOn measurableSet_Icc hphaseLe
    have hconstEq :
        (∫ t in Icc T (T + 1),
          j * (∫ x in S, h x ^ 2 ∂μ) ∂volume) =
            j * (∫ x in S, h x ^ 2 ∂μ) := by
      rw [setIntegral_const, smul_eq_mul]
      simp
    have hcompare' : j * (∫ x in S, h x ^ 2 ∂μ) ≤
        ∫ t in Icc T (T + 1), penFn t ∂volume := by
      rw [← hconstEq]
      exact hcompare
    have hgradNonneg :
        0 ≤ ∫ t in Icc T (T + 1), gradFn t ∂volume :=
      setIntegral_nonneg measurableSet_Icc
        (fun t ht => integral_nonneg fun x => sq_nonneg _)
    have hEnergySplit :
        (∫ t in Icc T (T + 1), totalFn t ∂volume) =
          γ * ε * (∫ t in Icc T (T + 1), gradFn t ∂volume) +
            ∫ t in Icc T (T + 1), penFn t ∂volume := by
      calc
        _ = ∫ t in Icc T (T + 1), (γ * ε * gradFn t + penFn t) ∂volume := by
          apply integral_congr_ae
          filter_upwards [] with t
          rfl
        _ = _ := by
          rw [integral_add (hgradInt.const_mul (γ * ε)) hpenInt,
            integral_const_mul]
    calc
      _ ≤ ∫ t in Icc T (T + 1), penFn t ∂volume := hcompare'
      _ ≤ γ * ε * (∫ t in Icc T (T + 1), gradFn t ∂volume) +
          ∫ t in Icc T (T + 1), penFn t ∂volume := by
        exact le_add_of_nonneg_left
          (mul_nonneg (mul_nonneg hγ.le hε.le) hgradNonneg)
      _ = ∫ t in Icc T (T + 1), totalFn t ∂volume := hEnergySplit.symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with t
        rfl
  let Tseq : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hTseq : Tendsto Tseq atTop atTop := by
    dsimp [Tseq]
    exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hWindowSeq := hWindow.comp hTseq
  have hAbsorbLeZero : j * (∫ x in S, h x ^ 2 ∂μ) ≤ 0 :=
    ge_of_tendsto hWindowSeq (Filter.Eventually.of_forall fun n =>
      hAbsorptionBound (Tseq n) (by dsimp [Tseq]; positivity))
  have hAbsorbNonneg : 0 ≤ j * (∫ x in S, h x ^ 2 ∂μ) :=
    mul_nonneg hj.le (integral_nonneg fun x => sq_nonneg _)
  have hAbsorbZero : (∫ x in S, h x ^ 2 ∂μ) = 0 := by
    have hprod : j * (∫ x in S, h x ^ 2 ∂μ) = 0 :=
      le_antisymm hAbsorbLeZero hAbsorbNonneg
    exact (mul_eq_zero.mp hprod).resolve_left hj.ne'
  have hHRestrict : Integrable (fun x => h x ^ 2) (μ.restrict S) :=
    hHsq.mono_measure Measure.restrict_le_self
  have hIntegralRestrict : (∫ x, h x ^ 2 ∂μ.restrict S) = 0 := by
    exact hAbsorbZero
  have hSqZero := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ (fun x => sq_nonneg (h x))) hHRestrict).mp hIntegralRestrict
  have hZeroRestrict : ∀ᵐ x ∂μ.restrict S, h x = 0 := by
    filter_upwards [hSqZero] with x hx
    by_contra hn
    have hpos : 0 < h x ^ 2 := sq_pos_of_ne_zero hn
    rw [hx] at hpos
    exact (lt_irrefl 0 hpos)
  exact (ae_restrict_iff' hSmeas).1 hZeroRestrict

private theorem pdeAbsorptionZeroDissipation_integral_eq_setIntegral
    {d : ℕ} (K : Set (GKEK.Phase d)) (f : GKEK.Phase d → ℝ)
    (hK : IsClosed K) (hSupport : Function.support f ⊆ K) :
    ∫ x, f x ∂volume = ∫ x in K, f x ∂volume := by
  have htsupport : tsupport f ⊆ K := by
    change closure (Function.support f) ⊆ K
    exact closure_minimal hSupport hK
  rw [← MeasureTheory.setIntegral_univ]
  apply MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    MeasurableSet.univ (subset_univ K)
  intro x hx
  exact image_eq_zero_of_notMem_tsupport (fun h => hx.2 (htsupport h))

private theorem pdeAbsorptionZeroDissipation_dominatedWindowAveragePairing
    {d : ℕ} (K : Set (GKEK.Phase d)) (W : ℕ → GKEK.Phase d → ℝ)
    (h : GKEK.Phase d → ℝ) (f b : GKEK.Phase d → ℝ)
    (hWmeas : ∀ n, AEStronglyMeasurable (W n) (volume.restrict K))
    (hWbound : ∀ n, ∀ᵐ x ∂(volume.restrict K), ‖W n x‖ ≤ 1)
    (hWlimit : ∀ x, Tendsto (fun n => W n x) atTop (𝓝 (h x)))
    (hfmeas : AEStronglyMeasurable f (volume.restrict K))
    (hfb : ∀ᵐ x ∂(volume.restrict K), ‖f x‖ ≤ b x)
    (hbint : Integrable b (volume.restrict K)) :
    Tendsto (fun n => ∫ x in K, W n x * f x ∂volume) atTop
      (𝓝 (∫ x in K, h x * f x ∂volume)) := by
  have hprodMeas : ∀ n, AEStronglyMeasurable (fun x => W n x * f x)
      (volume.restrict K) := fun n => (hWmeas n).mul hfmeas
  have hprodBound : ∀ n, ∀ᵐ x ∂(volume.restrict K),
      ‖W n x * f x‖ ≤ b x := by
    intro n
    filter_upwards [hWbound n, hfb] with x hxW hxf
    rw [norm_mul]
    calc
      ‖W n x‖ * ‖f x‖ ≤ 1 * ‖f x‖ :=
        mul_le_mul_of_nonneg_right hxW (norm_nonneg _)
      _ = ‖f x‖ := one_mul _
      _ ≤ b x := hxf
  have hprodLimit : ∀ᵐ x ∂(volume.restrict K),
      Tendsto (fun n => W n x * f x) atTop (𝓝 (h x * f x)) := by
    filter_upwards [] with x
    have h := (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => f x) atTop (𝓝 (f x))).mul (hWlimit x)
    simpa only [mul_comm] using h
  exact MeasureTheory.tendsto_integral_of_dominated_convergence b
    hprodMeas hbint hprodBound hprodLimit

private theorem pdeAbsorptionZeroDissipationVolumeAbsContGibbs {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U) :
    volume ≪ GKEK.gibbs U ε := by
  have hρ : AEMeasurable
      (fun x : GKEK.Phase d => ENNReal.ofReal
        (Real.exp (-GKEK.ham U x / ε))) volume := by
    have hU : Continuous U := hLip.continuous
    have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.continuous_fst 2 _ _
    have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.continuous_snd 2 _ _
    have hham : Continuous (GKEK.ham U) := by
      unfold GKEK.ham
      exact (hU.comp hq).add (((continuous_norm.comp hp).pow 2).div_const 2)
    exact (ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp (hham.neg.div_const ε))).measurable.aemeasurable
  have hρpos : ∀ᵐ x ∂volume,
      ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)) ≠ 0 := by
    filter_upwards with x
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.exp_pos _
  have h := MeasureTheory.withDensity_absolutelyContinuous' hρ hρpos
  simpa [GKEK.gibbs] using h

private theorem pdeAbsorptionZeroDissipationContinuousSlice {d : ℕ}
    (v : ℝ → GKEK.Phase d → ℝ)
    (hcont : ContinuousOn (Function.uncurry v)
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
    (t : ℝ) (ht : 0 < t) : Continuous (v t) := by
  have hmap : ContinuousOn (fun x : GKEK.Phase d => (t, x)) Set.univ := by
    fun_prop
  have hmaps : MapsTo (fun x : GKEK.Phase d => (t, x)) Set.univ
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    intro x _
    exact ⟨ht, Set.mem_univ _⟩
  have hslice : ContinuousOn (v t) Set.univ := by
    convert hcont.comp hmap hmaps using 1
    ext x
    rfl
  exact continuousOn_univ.mp hslice

set_option linter.style.haveILetI false in
private theorem pdeAbsorptionZeroDissipationLimitGeneratorEquation {d : ℕ}
    (_hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε j : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hj : 0 < j)
    (A B : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (v : ℝ → GKEK.Phase d → ℝ) (h : GKEK.Phase d → ℝ)
    (hstrip : ∀ T, 0 < T → GKEK.IsKineticCauchySolution .forward U γ ε T
      (fun _ => 1) (fun _ => 0)
      (fun x => j * (interior A.1 ∪ interior B.1).indicator (fun _ => 1) x) v)
    (hcont : ContinuousOn (Function.uncurry v)
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
    (hdecreasing : ∀ t s, 0 < t → 0 < s → ∀ x,
      0 ≤ v (t + s) x ∧ v (t + s) x ≤ v t x ∧ v t x ≤ 1)
    (hpoint : ∀ x, Tendsto (fun t => v t x) atTop (𝓝 (h x)))
    (hvanish : ∀ᵐ x ∂GKEK.gibbs U ε,
      x ∈ interior A.1 ∪ interior B.1 → h x = 0)
    (hmem : MemLp h (2 : ℝ≥0∞) (GKEK.gibbs U ε)) :
    GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε h
      (fun _ => 0) := by
  classical
  let μ : Measure (GKEK.Phase d) := GKEK.gibbs U ε
  let Sset : Set (GKEK.Phase d) := interior A.1 ∪ interior B.1
  let κ : GKEK.Phase d → ℝ := fun x => j * Sset.indicator (fun _ => (1 : ℝ)) x
  let Tseq : ℕ → ℝ := fun n => (n : ℝ) + 1
  let W : ℕ → GKEK.Phase d → ℝ := fun n x =>
    ∫ t in Icc (Tseq n) (Tseq n + 1), v t x ∂volume
  obtain ⟨c, hc, C, hC, hconf⟩ := hUconf
  let hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U :=
    ⟨c, C, hc, hC, hconf⟩
  have hConfInput : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := ⟨c, C, hc, hC, hconf⟩
  have hGlobal := pdeAbsorptionZeroDissipationGlobalSolution U hUlip hU0
    hConfInput γ ε j hγ hε hj A B v hstrip
  have hAvgData (n : ℕ) := by
    have hT : 0 < Tseq n + 2 := by dsimp [Tseq]; positivity
    simpa [W, Tseq, κ, μ, integral_zero, sub_eq_add_neg, add_assoc] using
      (GKEK.Internal.Wells.cauchy_time_integral .forward U hUlip hU0
        hConfInput γ ε (Tseq n + 2) hγ hε hT (fun _ => 1) (fun _ => 0)
        κ v hGlobal (Tseq n) (Tseq n + 1) (by dsimp [Tseq]; positivity)
        (by dsimp [Tseq]; linarith) (by dsimp [Tseq]; linarith))
  have hLimBounds := pdeAbsorptionZeroDissipationLimitBounds v h
    hdecreasing hpoint
  have hTseq : Tendsto Tseq atTop atTop := by
    dsimp [Tseq]
    exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hWlimit (x : GKEK.Phase d) :
      Tendsto (fun n => W n x) atTop (𝓝 (h x)) := by
    have h := pdeAbsorptionZeroDissipationWindowAverageTendsto
      v h hcont hdecreasing hpoint x
    convert h.comp hTseq using 1
    funext n
    simp [W, Tseq, add_assoc]
  have hWbound (n : ℕ) : ∀ x, ‖W n x‖ ≤ 1 := by
    intro x
    have hT : 0 < Tseq n := by dsimp [Tseq]; positivity
    have hwindow := pdeAbsorptionZeroDissipationWindowAverageBounds
      v h hcont hdecreasing hpoint (Tseq n) hT x
    have hslice := hLimBounds.2 (Tseq n) hT x
    have hWnonneg : 0 ≤ W n x := (hLimBounds.1 x).1.trans hwindow.1
    rw [Real.norm_eq_abs, abs_of_nonneg hWnonneg]
    exact hwindow.2.trans hslice.2
  have hVolAC : volume ≪ μ := by
    dsimp [μ]
    exact pdeAbsorptionZeroDissipationVolumeAbsContGibbs U ε hUlip
  have hLocInt : LocallyIntegrableOn h Set.univ volume := by
    rw [locallyIntegrableOn_iff isOpen_univ.isLocallyClosed]
    intro K hKU hK
    letI instCapacityPdeAbsorptionGeneratorLocalFinite :
        IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    have hsm : AEStronglyMeasurable h volume :=
      hmem.aestronglyMeasurable.mono_ac hVolAC
    have hbound : ∀ᵐ x ∂(volume.restrict K), ‖h x‖ ≤ 1 := by
      filter_upwards [Filter.Eventually.of_forall (fun x => (hLimBounds.1 x).2)] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (hLimBounds.1 x).1]
      exact hx
    have hlocalMem : MemLp h (2 : ℝ≥0∞) (volume.restrict K) := by
      apply MemLp.of_bound hsm.restrict 1
      exact hbound
    exact hlocalMem.integrable (by norm_num)
  have hZeroVol : ∀ᵐ x ∂volume, x ∈ Sset → h x = 0 := by
    apply ae_iff.mpr
    apply hVolAC
    exact ae_iff.mp hvanish
  have hκmeas : Measurable κ := by
    dsimp [κ, Sset]
    exact measurable_const.mul (measurable_const.indicator
      (isOpen_interior.union isOpen_interior).measurableSet)
  have hULoc : LocallyLipschitzOn (GKEK.Phase.q '' Set.univ) U := by
    simpa [GKEK.projQ] using hUlip.locallyLipschitzOn
  have hFinite : IsFiniteMeasure μ := by
    dsimp [μ]
    exact GKEK.Internal.Cauchy.kineticCauchyEnergyGibbsFinite U ε hε hUlip hConf
  letI instCapacityPdeAbsorptionGeneratorGibbsFinite : IsFiniteMeasure μ := hFinite
  have hKφ (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
      IsCompact (tsupport φ) := hφ.2
  refine ⟨isOpen_univ, hLocInt, locallyIntegrableOn_zero, ?_⟩
  intro φ hφ hφsupport
  let K : Set (GKEK.Phase d) := tsupport φ
  have hK : IsCompact K := hφ.2
  have hKclosed : IsClosed K := hK.isClosed
  letI instCapacityPdeAbsorptionGeneratorTestFinite :
      IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have hZeroVolK : ∀ᵐ x ∂(volume.restrict K), x ∈ Sset → h x = 0 :=
    (ae_restrict_iff' hK.measurableSet).2 (by
      filter_upwards [hZeroVol] with x hx _
      exact hx)
  have hφmeas : AEStronglyMeasurable φ (volume.restrict K) :=
    hφ.1.continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  obtain ⟨_, hOmeas, _, hOsupport, ⟨COp, hCOp, hOpbound⟩⟩ :=
    GKEK.Internal.Cauchy.weightedTestsEquivalencePhaseOperatorData U γ ε hγ hε
      Set.univ isOpen_univ hULoc .forward φ hφ (subset_univ _)
  let O : GKEK.Phase d → ℝ := fun x =>
    -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x
  have hOmeas' : AEStronglyMeasurable O (volume.restrict K) :=
    hOmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hOpbound' : ∀ᵐ x ∂(volume.restrict K), ‖O x‖ ≤ COp := by
    filter_upwards [hOpbound] with x hx
    exact hx.2
  have hOpInt : Integrable (fun _ : GKEK.Phase d => COp) (volume.restrict K) := by
    letI instCapacityPdeAbsorptionGeneratorCompactFinite :
        IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    exact integrable_const COp
  have hAvgMeas : ∀ n, AEStronglyMeasurable (W n) (volume.restrict K) := by
    intro n
    rcases (hAvgData n).2 with ⟨_, _, _, hBarData⟩
    rcases hBarData with ⟨_, _, hWweak, _, _⟩
    rcases hWweak with ⟨_, _, hWloc, _, _⟩
    simpa [W, Tseq, add_assoc] using (hWloc K hK (subset_univ _)).aestronglyMeasurable
  have hAvgPointBound (n : ℕ) : ∀ᵐ x ∂(volume.restrict K), ‖W n x‖ ≤ 1 :=
    Filter.Eventually.of_forall (hWbound n)
  have hLeftLimit := pdeAbsorptionZeroDissipation_dominatedWindowAveragePairing
    K W h O (fun _ => COp) hAvgMeas hAvgPointBound hWlimit hOmeas'
    hOpbound' hOpInt
  obtain ⟨Cφ, hCφ⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2
  let Cφ' : ℝ := |Cφ|
  let bφ : GKEK.Phase d → ℝ := fun _ => Cφ'
  have hbφ : ∀ᵐ x ∂(volume.restrict K), 0 ≤ bφ x :=
    Filter.Eventually.of_forall (fun _ => abs_nonneg Cφ)
  have hbφInt : Integrable bφ (volume.restrict K) := by
    letI instCapacityPdeAbsorptionGeneratorCompactFinite' :
        IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    exact integrable_const Cφ'
  have hφbound : ∀ᵐ x ∂(volume.restrict K), ‖φ x‖ ≤ bφ x := by
    filter_upwards [] with x
    exact (hCφ x).trans (le_abs_self Cφ)
  have hVmeas (n : ℕ) : AEStronglyMeasurable (fun x => v (Tseq n) x)
      (volume.restrict K) :=
    (pdeAbsorptionZeroDissipationContinuousSlice v hcont (Tseq n)
      (by dsimp [Tseq]; positivity)).measurable.aestronglyMeasurable.mono_measure
        Measure.restrict_le_self
  have hVbound (n : ℕ) : ∀ᵐ x ∂(volume.restrict K), ‖v (Tseq n) x‖ ≤ 1 := by
    filter_upwards [] with x
    have hv := hLimBounds.2 (Tseq n) (by dsimp [Tseq]; positivity) x
    rw [Real.norm_eq_abs, abs_of_nonneg hv.1]
    exact hv.2
  have hVlimit (x : GKEK.Phase d) :
      Tendsto (fun n => v (Tseq n) x) atTop (𝓝 (h x)) := (hpoint x).comp hTseq
  have hEndpointLeft := pdeAbsorptionZeroDissipation_dominatedWindowAveragePairing
    K (fun n x => v (Tseq n) x) h φ bφ hVmeas hVbound hVlimit hφmeas
    hφbound hbφInt
  have hTseqPlus : Tendsto (fun n => Tseq n + 1) atTop atTop := by
    exact tendsto_atTop_add_const_right atTop 1 hTseq
  have hVlimitPlus (x : GKEK.Phase d) :
      Tendsto (fun n => v (Tseq n + 1) x) atTop (𝓝 (h x)) :=
    (hpoint x).comp hTseqPlus
  have hVmeasPlus (n : ℕ) : AEStronglyMeasurable (fun x => v (Tseq n + 1) x)
      (volume.restrict K) :=
    (pdeAbsorptionZeroDissipationContinuousSlice v hcont (Tseq n + 1)
      (by dsimp [Tseq]; positivity)).measurable.aestronglyMeasurable.mono_measure
        Measure.restrict_le_self
  have hVboundPlus (n : ℕ) : ∀ᵐ x ∂(volume.restrict K),
      ‖v (Tseq n + 1) x‖ ≤ 1 := by
    filter_upwards [] with x
    have hv := hLimBounds.2 (Tseq n + 1) (by dsimp [Tseq]; positivity) x
    rw [Real.norm_eq_abs, abs_of_nonneg hv.1]
    exact hv.2
  have hEndpointRight := pdeAbsorptionZeroDissipation_dominatedWindowAveragePairing
    K (fun n x => v (Tseq n + 1) x) h φ bφ hVmeasPlus
    hVboundPlus hVlimitPlus
    hφmeas hφbound hbφInt
  let fpen : GKEK.Phase d → ℝ := fun x => κ x * φ x
  have hfpenMeas : AEStronglyMeasurable fpen (volume.restrict K) :=
    (hκmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self).mul hφmeas
  let bpen : GKEK.Phase d → ℝ := fun _ => j * Cφ'
  have hbpenInt : Integrable bpen (volume.restrict K) := by
    letI instCapacityPdeAbsorptionGeneratorCompactFinite'' :
        IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    exact integrable_const (j * Cφ')
  have hfpenBound : ∀ᵐ x ∂(volume.restrict K), ‖fpen x‖ ≤ bpen x := by
    filter_upwards [hφbound] with x hφx
    by_cases hx : x ∈ Sset
    · change |j * (Sset.indicator (fun _ => (1 : ℝ)) x) * φ x| ≤ j * Cφ'
      rw [indicator_of_mem hx, mul_one, abs_mul, abs_of_pos hj]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hφx) hj.le
    · change |j * (Sset.indicator (fun _ => (1 : ℝ)) x) * φ x| ≤ j * Cφ'
      rw [indicator_of_notMem hx]
      simp only [mul_zero, zero_mul, abs_zero]
      change 0 ≤ j * |Cφ|
      exact mul_nonneg hj.le (abs_nonneg Cφ)
  have hpenTendsto := pdeAbsorptionZeroDissipation_dominatedWindowAveragePairing
    K W h fpen bpen hAvgMeas hAvgPointBound hWlimit hfpenMeas hfpenBound hbpenInt
  have hpenLimitZero : (∫ x in K, h x * fpen x ∂volume) = 0 := by
    have hzero : h * fpen =ᵐ[volume.restrict K] fun _ => (0 : ℝ) := by
      filter_upwards [hZeroVolK] with x hx
      by_cases hxS : x ∈ Sset
      · simp [fpen, κ, Sset, hxS, hx hxS]
      · simp [fpen, κ, Sset, hxS]
    change (∫ x, h x * fpen x ∂(volume.restrict K)) = 0
    calc
      (∫ x, h x * fpen x ∂(volume.restrict K)) = ∫ x, 0 ∂(volume.restrict K) :=
        integral_congr_ae hzero
      _ = 0 := by simp
  have hOpLimit : ∫ x in K, h x * O x ∂volume = 0 := by
    let L : ℕ → ℝ := fun n => ∫ x in K, W n x * O x ∂volume
    let R₁ : ℕ → ℝ := fun n => ∫ x in K, v (Tseq n) x * φ x ∂volume
    let R₂ : ℕ → ℝ := fun n => ∫ x in K, v (Tseq n + 1) x * φ x ∂volume
    let P : ℕ → ℝ := fun n => ∫ x in K, W n x * fpen x ∂volume
    have hEq n : L n = R₁ n - R₂ n - P n := by
      have hEqRaw := (hAvgData n).1.2.2.2 φ hφ (subset_univ _)
      rw [MeasureTheory.setIntegral_univ, MeasureTheory.setIntegral_univ] at hEqRaw
      have hLSupport : Function.support (fun x => W n x * O x) ⊆ K := by
        intro x hx
        have hOx : O x ≠ 0 := by
          intro hz
          exact (Function.mem_support.mp hx) (by simp [hz])
        exact hOsupport (subset_tsupport O (Function.mem_support.mpr hOx))
      have hR₁Support : Function.support (fun x => v (Tseq n) x * φ x) ⊆ K := by
        intro x hx
        exact subset_tsupport φ (Function.mem_support.mpr (by
          intro hz
          exact (Function.mem_support.mp hx) (by simp [hz])))
      have hR₂Support : Function.support (fun x => v (Tseq n + 1) x * φ x) ⊆ K := by
        intro x hx
        exact subset_tsupport φ (Function.mem_support.mpr (by
          intro hz
          exact (Function.mem_support.mp hx) (by simp [hz])))
      have hPSupport : Function.support (fun x => κ x * W n x * φ x) ⊆ K := by
        intro x hx
        exact subset_tsupport φ (Function.mem_support.mpr (by
          intro hz
          exact (Function.mem_support.mp hx) (by simp [hz])))
      have hL := pdeAbsorptionZeroDissipation_integral_eq_setIntegral K _ hKclosed hLSupport
      have hR₁ := pdeAbsorptionZeroDissipation_integral_eq_setIntegral K _ hKclosed hR₁Support
      have hR₂ := pdeAbsorptionZeroDissipation_integral_eq_setIntegral K _ hKclosed hR₂Support
      have hP := pdeAbsorptionZeroDissipation_integral_eq_setIntegral K _ hKclosed hPSupport
      have hEqRaw' : (∫ x, W n x * O x ∂volume) =
          ∫ x, (v (Tseq n) x - v (Tseq n + 1) x - κ x * W n x) * φ x ∂volume := by
        simpa [W, Tseq, κ, O, add_assoc, sub_eq_add_neg] using hEqRaw
      have hsource : (fun x => (v (Tseq n) x - v (Tseq n + 1) x -
          κ x * W n x) * φ x) = fun x => v (Tseq n) x * φ x -
          v (Tseq n + 1) x * φ x - W n x * fpen x := by
        funext x
        dsimp [fpen]
        ring
      rw [hL, hsource] at hEqRaw'
      have hR₁Int : Integrable (fun x => v (Tseq n) x * φ x)
          (volume.restrict K) := by
        have hmem' : MemLp (fun x => v (Tseq n) x * φ x) 2
            (volume.restrict K) := by
          apply MemLp.of_bound ((hVmeas n).mul hφmeas) Cφ'
          filter_upwards [hVbound n, hφbound] with x hv hφx
          calc
            ‖((fun x => v (Tseq n) x) * φ) x‖ =
                ‖v (Tseq n) x‖ * ‖φ x‖ := by simp [norm_mul]
            _ ≤ 1 * ‖φ x‖ :=
              mul_le_mul_of_nonneg_right hv (norm_nonneg _)
            _ ≤ Cφ' := by simpa [bφ, Cφ'] using hφx
        exact hmem'.integrable (by norm_num)
      have hR₂Int : Integrable (fun x => v (Tseq n + 1) x * φ x)
          (volume.restrict K) := by
        have hmem' : MemLp (fun x => v (Tseq n + 1) x * φ x) 2
            (volume.restrict K) := by
          apply MemLp.of_bound ((hVmeasPlus n).mul hφmeas) Cφ'
          filter_upwards [hVboundPlus n, hφbound] with x hv hφx
          calc
            ‖((fun x => v (Tseq n + 1) x) * φ) x‖ =
                ‖v (Tseq n + 1) x‖ * ‖φ x‖ := by simp [norm_mul]
            _ ≤ 1 * ‖φ x‖ :=
              mul_le_mul_of_nonneg_right hv (norm_nonneg _)
            _ ≤ Cφ' := by simpa [bφ, Cφ'] using hφx
        exact hmem'.integrable (by norm_num)
      have hPInt : Integrable (fun x => W n x * fpen x)
          (volume.restrict K) := by
        have hmem' : MemLp (fun x => W n x * fpen x) 2
            (volume.restrict K) := by
          apply MemLp.of_bound ((hAvgMeas n).mul hfpenMeas) (j * Cφ')
          filter_upwards [hAvgPointBound n, hfpenBound] with x hW hf
          calc
            ‖(W n * fpen) x‖ = ‖W n x‖ * ‖fpen x‖ := by simp [norm_mul]
            _ ≤ 1 * ‖fpen x‖ :=
              mul_le_mul_of_nonneg_right hW (norm_nonneg _)
            _ ≤ j * Cφ' := by simpa [bpen] using hf
        exact hmem'.integrable (by norm_num)
      have hR₁Full : Integrable (fun x => v (Tseq n) x * φ x) volume :=
        (integrableOn_iff_integrable_of_support_subset hR₁Support).mp hR₁Int
      have hR₂Full : Integrable (fun x => v (Tseq n + 1) x * φ x) volume :=
        (integrableOn_iff_integrable_of_support_subset hR₂Support).mp hR₂Int
      have hPFull : Integrable (fun x => W n x * fpen x) volume := by
        have hPSupport' : Function.support (fun x => W n x * fpen x) ⊆ K := by
          simpa [fpen, mul_assoc, mul_left_comm, mul_comm] using hPSupport
        exact (integrableOn_iff_integrable_of_support_subset hPSupport').mp hPInt
      have hP' := pdeAbsorptionZeroDissipation_integral_eq_setIntegral
        K (fun x => W n x * fpen x) hKclosed (by
          simpa [fpen, mul_assoc, mul_left_comm, mul_comm] using hPSupport)
      have hSplitFull :
          (∫ x, v (Tseq n) x * φ x ∂volume) -
            ∫ x, v (Tseq n + 1) x * φ x ∂volume -
            ∫ x, W n x * fpen x ∂volume =
          ∫ x, (v (Tseq n) x * φ x -
            v (Tseq n + 1) x * φ x - W n x * fpen x) ∂volume := by
        have hfg := integral_sub hR₁Full hR₂Full
        have hfgp := integral_sub (hR₁Full.sub hR₂Full) hPFull
        calc
          _ = (∫ x, (v (Tseq n) x * φ x - v (Tseq n + 1) x * φ x) ∂volume) -
              ∫ x, W n x * fpen x ∂volume := by rw [hfg]
          _ = _ := hfgp.symm
      rw [← hSplitFull, hR₁, hR₂, hP'] at hEqRaw'
      dsimp [L, R₁, R₂, P] at *
      exact hEqRaw'
    have hLlim : Tendsto L atTop
        (𝓝 (∫ x in K, h x * O x ∂volume)) := by simpa [L] using hLeftLimit
    have hR₁lim : Tendsto R₁ atTop (𝓝 (∫ x in K, h x * φ x ∂volume)) := by
      simpa [R₁] using hEndpointLeft
    have hR₂lim : Tendsto R₂ atTop (𝓝 (∫ x in K, h x * φ x ∂volume)) := by
      simpa [R₂] using hEndpointRight
    have hPlim : Tendsto P atTop (𝓝 0) := by
      simpa [P, hpenLimitZero] using hpenTendsto
    have hRlim : Tendsto (fun n => R₁ n - R₂ n - P n) atTop (𝓝 0) := by
      have hdiff := hR₁lim.sub hR₂lim
      simpa using hdiff.sub hPlim
    have hEqLimit : (fun n : ℕ => L n) =ᶠ[atTop]
        (fun n => R₁ n - R₂ n - P n) :=
      Filter.Eventually.of_forall hEq
    have hLlim' : Tendsto (fun n => R₁ n - R₂ n - P n) atTop
        (𝓝 (∫ x in K, h x * O x ∂volume)) := hLlim.congr' hEqLimit
    exact tendsto_nhds_unique hLlim' hRlim
  have hleftSupport : Function.support (fun x => h x * O x) ⊆ K := by
    intro x hx
    have hOx : O x ≠ 0 := by
      intro hz
      exact (Function.mem_support.mp hx) (by simp [hz])
    exact hOsupport (subset_tsupport O (Function.mem_support.mpr hOx))
  have hleft := pdeAbsorptionZeroDissipation_integral_eq_setIntegral K _ hKclosed hleftSupport
  have hright : (∫ x in Set.univ, (fun _ : GKEK.Phase d => 0) x * φ x ∂volume) = 0 := by
    simp
  calc
    (∫ x in Set.univ, h x *
        (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume) =
        ∫ x, h x * O x ∂volume := by rw [MeasureTheory.setIntegral_univ]
    _ = ∫ x in K, h x * O x ∂volume := hleft
    _ = 0 := hOpLimit
    _ = ∫ x in Set.univ, (fun _ : GKEK.Phase d => (0 : ℝ)) x * φ x ∂volume := by simp

private theorem pdeAbsorptionZeroDissipationPhasePartialTest {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    GKEK.IsPhaseTest (GKEK.phaseMomentumPartial φ i) ∧
      tsupport (GKEK.phaseMomentumPartial φ i) ⊆ tsupport φ := by
  have hEq : GKEK.phaseMomentumPartial φ i =
      fun x => fderiv ℝ φ x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
    funext x
    have hsplit := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
      φ (hφ.1.of_le (by norm_num)) x 0 (EuclideanSpace.single i 1)
    have hcoord : GKEK.phaseMomentumPartial φ i x =
        (GKEK.gradP (fun z => φ z.2) (0, x)) i := by
      change fderiv ℝ (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p
          (EuclideanSpace.single i 1) =
        (gradient (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p) i
      have hinner : inner ℝ (EuclideanSpace.single i 1)
          (gradient (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p) =
          fderiv ℝ (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p
            (EuclideanSpace.single i 1) := by
        rw [real_inner_comm]
        exact inner_gradient_left
      calc
        _ = inner ℝ (EuclideanSpace.single i 1)
            (gradient (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p) := hinner.symm
        _ = _ := by rw [EuclideanSpace.inner_single_left]; simp
    calc
      GKEK.phaseMomentumPartial φ i x =
          (GKEK.gradP (fun z => φ z.2) (0, x)) i := hcoord
      _ = inner ℝ (EuclideanSpace.single i 1)
          (GKEK.gradP (fun z => φ z.2) (0, x)) := by
            rw [EuclideanSpace.inner_single_left]
            simp
      _ = fderiv ℝ φ x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
            have hs := hsplit
            simp only [inner_zero_left, zero_add] at hs
            exact hs.symm
  constructor
  · constructor
    · rw [hEq]
      exact (hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    · rw [hEq]
      exact HasCompactSupport.fderiv_apply ℝ hφ.2 _
  · rw [hEq]
    exact tsupport_fderiv_apply_subset ℝ _

set_option linter.style.haveILetI false in
private theorem pdeAbsorptionZeroDissipationLimitZeroMomentumGradient {d : ℕ}
    (_hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε j : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hj : 0 < j)
    (A B : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (v : ℝ → GKEK.Phase d → ℝ) (h : GKEK.Phase d → ℝ)
    (hstrip : ∀ T, 0 < T → GKEK.IsKineticCauchySolution .forward U γ ε T
      (fun _ => 1) (fun _ => 0)
      (fun x => j * (interior A.1 ∪ interior B.1).indicator (fun _ => 1) x) v)
    (hcont : ContinuousOn (Function.uncurry v)
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
    (hdecreasing : ∀ t s, 0 < t → 0 < s → ∀ x,
      0 ≤ v (t + s) x ∧ v (t + s) x ≤ v t x ∧ v t x ≤ 1)
    (hpoint : ∀ x, Tendsto (fun t => v t x) atTop (𝓝 (h x)))
    (_hL2 : Tendsto (fun t => ∫ x, (v t x - h x) ^ 2 ∂GKEK.gibbs U ε)
      atTop (𝓝 0))
    (hmem : MemLp h (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hGweak : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) (Function.uncurry v) G)
    (hGmem : ∀ T, 0 < T → MemLp G (2 : ℝ≥0∞)
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hWindow : Tendsto (fun T => ∫ t in Icc T (T + 1),
      (γ * ε * (∫ x, ‖G (t, x)‖ ^ 2 ∂GKEK.gibbs U ε) +
        j * (∫ x in (interior A.1 ∪ interior B.1), (v t x) ^ 2
          ∂GKEK.gibbs U ε)) ∂volume) atTop (𝓝 0))
    (hWindowInt : ∀ T, 0 < T →
      Integrable (fun t => ∫ x, ‖G (t, x)‖ ^ 2 ∂GKEK.gibbs U ε)
        (volume.restrict (Icc T (T + 1))) ∧
      Integrable (fun t => γ * ε *
        (∫ x, ‖G (t, x)‖ ^ 2 ∂GKEK.gibbs U ε) +
        j * (∫ x in (interior A.1 ∪ interior B.1), (v t x) ^ 2
          ∂GKEK.gibbs U ε)) (volume.restrict (Icc T (T + 1))))
    (_hGrep : ∀ n : ℕ, G =ᵐ[volume.restrict
      (Ioo 0 ((n : ℝ) + 1) ×ˢ Set.univ)]
      Classical.choose ((hstrip ((n : ℝ) + 1) (by positivity)).graph)) :
    GKEK.HasWeakMomentumGradientOn Set.univ h (fun _ => 0) := by
  classical
  let μ : Measure (GKEK.Phase d) := GKEK.gibbs U ε
  let Tseq : ℕ → ℝ := fun n => (n : ℝ) + 1
  let W : ℕ → GKEK.Phase d → ℝ := fun n x =>
    ∫ t in Icc (Tseq n) (Tseq n + 1), v t x ∂volume
  obtain ⟨c₀, hc₀, C₀, hC₀, hconf⟩ := hUconf
  let hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U :=
    ⟨c₀, C₀, hc₀, hC₀, hconf⟩
  have hConfInput : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := ⟨c₀, C₀, hc₀, hC₀, hconf⟩
  have hGlobal := pdeAbsorptionZeroDissipationGlobalSolution U hUlip hU0
    hConfInput γ ε j hγ hε hj A B v hstrip
  have hAvgData (n : ℕ) := by
    have hT : 0 < Tseq n + 2 := by dsimp [Tseq]; positivity
    simpa [W, Tseq, integral_zero, sub_eq_add_neg, add_assoc] using
      (GKEK.Internal.Wells.cauchy_time_integral .forward U hUlip hU0
        hConfInput γ ε (Tseq n + 2) hγ hε hT (fun _ => 1) (fun _ => 0)
        (fun x => j * (interior A.1 ∪ interior B.1).indicator (fun _ => 1) x)
        v hGlobal (Tseq n) (Tseq n + 1) (by dsimp [Tseq]; positivity)
        (by dsimp [Tseq]; linarith) (by dsimp [Tseq]; linarith))
  have hGuData (n : ℕ) := Classical.choose_spec ((hAvgData n).2)
  let Gu : ℕ → ℝ × GKEK.Phase d → GKEK.Pos d :=
    fun n => Classical.choose ((hAvgData n).2)
  have hAvgGradientExists (n : ℕ) := (hGuData n).2.2
  let Gbar : ℕ → GKEK.Phase d → GKEK.Pos d :=
    fun n => Classical.choose (hAvgGradientExists n)
  have hAvgGradientData (n : ℕ) := Classical.choose_spec (hAvgGradientExists n)
  have hTseq : Tendsto Tseq atTop atTop := by
    dsimp [Tseq]
    exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hWlimit (x : GKEK.Phase d) :
      Tendsto (fun n => W n x) atTop (𝓝 (h x)) := by
    have h := pdeAbsorptionZeroDissipationWindowAverageTendsto
      v h hcont hdecreasing hpoint x
    convert h.comp hTseq using 1
    funext n
    simp [W, Tseq, add_assoc]
  let gradWindow : ℝ → ℝ := fun T =>
    ∫ t in Icc T (T + 1), ∫ x, ‖G (t, x)‖ ^ 2 ∂μ ∂volume
  let totalWindow : ℝ → ℝ := fun T =>
    ∫ t in Icc T (T + 1),
      (γ * ε * (∫ x, ‖G (t, x)‖ ^ 2 ∂μ) +
        j * (∫ x in (interior A.1 ∪ interior B.1), (v t x) ^ 2 ∂μ)) ∂volume
  have hGradNonneg (T : ℝ) : 0 ≤ gradWindow T := by
    apply integral_nonneg
    intro t
    exact integral_nonneg fun x => sq_nonneg ‖G (t, x)‖
  have hScaledLe (T : ℝ) (hT : 0 < T) :
      γ * ε * gradWindow T ≤ totalWindow T := by
    let gradFn : ℝ → ℝ := fun t => ∫ x, ‖G (t, x)‖ ^ 2 ∂μ
    let totalFn : ℝ → ℝ := fun t => γ * ε * gradFn t +
      j * (∫ x in (interior A.1 ∪ interior B.1), (v t x) ^ 2 ∂μ)
    have hpointwise (t : ℝ) :
        γ * ε * gradFn t ≤ totalFn t := by
      change γ * ε * (∫ x, ‖G (t, x)‖ ^ 2 ∂μ) ≤
          γ * ε * (∫ x, ‖G (t, x)‖ ^ 2 ∂μ) +
            j * (∫ x in (interior A.1 ∪ interior B.1), (v t x) ^ 2 ∂μ)
      apply le_add_of_nonneg_right
      exact mul_nonneg hj.le (integral_nonneg fun x => sq_nonneg (v t x))
    rcases hWindowInt T hT with ⟨hGradInt, hTotalInt⟩
    have hScaledInt : Integrable (fun t => γ * ε * gradFn t)
        (volume.restrict (Icc T (T + 1))) := by
      simpa [gradFn, μ] using hGradInt.const_mul (γ * ε)
    have hmono := integral_mono_ae hScaledInt hTotalInt
      (ae_of_all _ hpointwise)
    calc
      γ * ε * gradWindow T =
          ∫ t in Icc T (T + 1), γ * ε * gradFn t ∂volume := by
        simp [gradWindow, gradFn, integral_const_mul]
      _ ≤ ∫ t in Icc T (T + 1), totalFn t ∂volume := hmono
      _ = totalWindow T := by rfl
  have hWindowTotal : Tendsto totalWindow atTop (𝓝 0) := by
    simpa [totalWindow, μ] using hWindow
  have hScaledLimit : Tendsto (fun T => γ * ε * gradWindow T)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0)) hWindowTotal
    · filter_upwards [] with T
      exact mul_nonneg (mul_nonneg hγ.le hε.le) (hGradNonneg T)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact hScaledLe T hT
  have hGradLimit : Tendsto gradWindow atTop (𝓝 0) := by
    have h := hScaledLimit.const_mul ((γ * ε)⁻¹)
    have h' : Tendsto (fun T => (γ * ε)⁻¹ * (γ * ε * gradWindow T))
        atTop (𝓝 0) := by simpa using h
    have hSeqEq : (fun T => (γ * ε)⁻¹ * (γ * ε * gradWindow T)) =ᶠ[atTop]
        gradWindow := by
      filter_upwards [] with T
      field_simp [(mul_pos hγ hε).ne']
    exact h'.congr' hSeqEq
  have hGradSeqLimit : Tendsto (fun n => gradWindow (Tseq n)) atTop (𝓝 0) :=
    hGradLimit.comp hTseq
  have hVolAC : volume ≪ μ := by
    dsimp [μ]
    exact pdeAbsorptionZeroDissipationVolumeAbsContGibbs U ε hUlip
  let Dpos : Set (ℝ × GKEK.Phase d) := Ioi 0 ×ˢ Set.univ
  have hDpos : IsOpen Dpos := isOpen_Ioi.prod isOpen_univ
  have hμAC : μ ≪ (volume : Measure (GKEK.Phase d)) := by
    dsimp [μ]
    rw [GKEK.gibbs]
    exact MeasureTheory.withDensity_absolutelyContinuous volume _
  have hZeroLocal : GKEK.LocallyMemLpOn volume Set.univ h := by
    intro K hK _
    letI instCapacityPdeAbsorptionZeroGradientFinite :
        IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    have hlimBounds := pdeAbsorptionZeroDissipationLimitBounds v h hdecreasing hpoint
    have hsm : AEStronglyMeasurable h volume := hmem.aestronglyMeasurable.mono_ac hVolAC
    have hbound : ∀ᵐ x ∂(volume.restrict K), ‖h x‖ ≤ 1 := by
      filter_upwards [Filter.Eventually.of_forall (fun x => (hlimBounds.1 x).2)] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (hlimBounds.1 x).1]
      exact hx
    apply MemLp.of_bound hsm.restrict 1
    exact hbound
  have hGibbsCompact (K : Set (GKEK.Phase d)) (hK : IsCompact K) :=
    pdeAbsorptionZeroDissipationVolumeGibbsCompact _hd U ε hε hUlip hU0
      ⟨c₀, hc₀, C₀, hC₀, hconf⟩ K hK
  have hBarEnergyBound (n : ℕ) :
      (∫ x, ‖Gbar n x‖ ^ 2 ∂μ) ≤ gradWindow (Tseq n) := by
    have hT : 0 < Tseq n + 2 := by dsimp [Tseq]; positivity
    let S : ℝ := Tseq n + 2
    let D : Set (ℝ × GKEK.Phase d) := Ioo 0 S ×ˢ Set.univ
    let M : Measure (ℝ × GKEK.Phase d) :=
      (volume.restrict (Icc (Tseq n) (Tseq n + 1))).prod μ
    have hDopen : IsOpen D := isOpen_Ioo.prod isOpen_univ
    have hstripSub : D ⊆ Dpos := by
      intro z hz
      exact ⟨hz.1.1, Set.mem_univ _⟩
    have hGweakS := pdeAbsorptionZeroDissipationRestrictWeakGradient
      D Dpos hDopen hstripSub (Function.uncurry v) G hGweak
    have hTimeSub : Icc (Tseq n) (Tseq n + 1) ⊆ Ioo 0 S := by
      intro t ht
      exact ⟨lt_of_lt_of_le (by dsimp [Tseq]; positivity) ht.1,
        lt_of_le_of_lt ht.2 (by dsimp [S, Tseq]; linarith)⟩
    have hTimeLe : volume.restrict (Icc (Tseq n) (Tseq n + 1)) ≤
        volume.restrict (Ioo 0 S) := Measure.restrict_mono_set volume hTimeSub
    have hMle : M ≤ (volume.restrict (Ioo 0 S)).prod μ := by
      exact Measure.prod_mono hTimeLe le_rfl
    have hGuWeak : GKEK.HasWeakMomentumGradientSpacetimeOn D
        (Function.uncurry v) (Gu n) := by
      simpa [D, S, W, Tseq, add_assoc] using (hGuData n).2.1
    have hGweakS' := hGweakS
    have hGuWeak' := hGuWeak
    rcases hGweakS with ⟨_, _, hUlocG, hGloc, _⟩
    rcases hGuWeak with ⟨_, _, hUlocGu, hGuloc, _⟩
    have hGaeVol : G =ᵐ[volume.restrict D] Gu n :=
      pdeAbsorptionZeroDissipationWeakGradientAeEq D hDopen
        (Function.uncurry v) G (Gu n) hUlocGu hGloc hGuloc hGweakS' hGuWeak'
    have hGaeProdVol : G =ᵐ[(volume.restrict (Ioo 0 S)).prod
        (volume : Measure (GKEK.Phase d))] Gu n := by
      rw [pdeAbsorptionZeroDissipationVolumeProdRestrict]
      exact hGaeVol
    have hGaeProdGibbs : G =ᵐ[(volume.restrict (Ioo 0 S)).prod μ] Gu n :=
      (Measure.AbsolutelyContinuous.prod
        (Measure.AbsolutelyContinuous.refl _) hμAC).ae_eq hGaeProdVol
    have hGaeM : G =ᵐ[M] Gu n :=
      (Measure.absolutelyContinuous_of_le hMle).ae_eq hGaeProdGibbs
    have hGuMemOpen : MemLp (Gu n) 2 ((volume.restrict (Ioo 0 S)).prod μ) := by
      simpa [S, Tseq, μ, add_assoc] using (hGuData n).1
    have hGuMemM : MemLp (Gu n) 2 M := hGuMemOpen.mono_measure hMle
    have hGmemM : MemLp G 2 M := by
      simpa [M, S, μ] using (hGmem S hT).mono_measure hMle
    have hGuSq : Integrable (fun z => ‖Gu n z‖ ^ 2) M := by
      simpa [Real.rpow_natCast] using hGuMemM.integrable_norm_rpow
        (by norm_num) (by norm_num)
    have hGSq : Integrable (fun z => ‖G z‖ ^ 2) M := by
      simpa [Real.rpow_natCast] using hGmemM.integrable_norm_rpow
        (by norm_num) (by norm_num)
    have hEnergyEq : (∫ z, ‖Gu n z‖ ^ 2 ∂M) = ∫ z, ‖G z‖ ^ 2 ∂M := by
      apply integral_congr_ae
      filter_upwards [hGaeM] with z hz
      rw [← hz]
    have hGuFubini : (∫ z, ‖Gu n z‖ ^ 2 ∂M) =
        ∫ t in Icc (Tseq n) (Tseq n + 1),
          ∫ x, ‖Gu n (t, x)‖ ^ 2 ∂μ ∂volume := by
      simpa [M, μ] using (integral_prod _ hGuSq)
    have hGFubini : (∫ z, ‖G z‖ ^ 2 ∂M) =
        ∫ t in Icc (Tseq n) (Tseq n + 1),
          ∫ x, ‖G (t, x)‖ ^ 2 ∂μ ∂volume := by
      simpa [M, μ] using (integral_prod _ hGSq)
    have hwindowEnergy :
        (∫ t in Icc (Tseq n) (Tseq n + 1),
          ∫ x, ‖Gu n (t, x)‖ ^ 2 ∂μ ∂volume) = gradWindow (Tseq n) := by
      rw [← hGuFubini, hEnergyEq, hGFubini]
    have hAvgBound := (hAvgGradientData n).2.2.2
    have hAvgBound' : (∫ x, ‖Gbar n x‖ ^ 2 ∂μ) ≤
        (∫ t in Icc (Tseq n) (Tseq n + 1),
          ∫ x, ‖Gu n (t, x)‖ ^ 2 ∂μ ∂volume) := by
      simpa [Gbar, Gu, μ, Tseq, add_assoc] using hAvgBound
    calc
      (∫ x, ‖Gbar n x‖ ^ 2 ∂μ) ≤
          (∫ t in Icc (Tseq n) (Tseq n + 1),
            ∫ x, ‖Gu n (t, x)‖ ^ 2 ∂μ ∂volume) := hAvgBound'
      _ = gradWindow (Tseq n) := hwindowEnergy
  have hlimBounds := pdeAbsorptionZeroDissipationLimitBounds v h hdecreasing hpoint
  refine ⟨isOpen_univ, aestronglyMeasurable_const, hZeroLocal,
    ?_, ?_⟩
  · intro K hK _
    exact MemLp.zero
  · intro φ hφ hφsupport i
    let K : Set (GKEK.Phase d) := tsupport φ
    let P : GKEK.Phase d → ℝ := GKEK.phaseMomentumPartial φ i
    have hK : IsCompact K := hφ.2
    have hPtest := pdeAbsorptionZeroDissipationPhasePartialTest φ hφ i
    have hKclosed : IsClosed K := hK.isClosed
    letI instCapacityPdeAbsorptionZeroGradientTestFinite :
        IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    obtain ⟨cK, hcK, hdom⟩ := hGibbsCompact K hK
    obtain ⟨Cφ, hCφ⟩ := hPtest.1.1.continuous.bounded_above_of_compact_support
      hPtest.1.2
    let Bφ : GKEK.Phase d → ℝ := fun _ => |Cφ|
    have hPmeas : AEStronglyMeasurable P (volume.restrict K) :=
      hPtest.1.1.continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self
    have hPbound : ∀ᵐ x ∂(volume.restrict K), ‖P x‖ ≤ Bφ x := by
      filter_upwards [] with x
      simpa [P, Bφ, Real.norm_eq_abs] using (hCφ x).trans (le_abs_self Cφ)
    have hBφInt : Integrable Bφ (volume.restrict K) := integrable_const _
    have hPInt : MemLp P 2 (volume.restrict K) := by
      apply MemLp.of_bound hPmeas |Cφ|
      exact hPbound
    have hPInt' : Integrable P (volume.restrict K) := hPInt.integrable (by norm_num)
    obtain ⟨Ctest, hCtest⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2
    have hPhiMeas : AEStronglyMeasurable φ (volume.restrict K) :=
      hφ.1.continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self
    have hPhiBound : ∀ᵐ x ∂(volume.restrict K), ‖φ x‖ ≤ |Ctest| := by
      filter_upwards [] with x
      exact (hCtest x).trans (le_abs_self Ctest)
    have hPhiMem : MemLp φ 2 (volume.restrict K) := by
      apply MemLp.of_bound hPhiMeas |Ctest|
      exact hPhiBound
    have hBarEnergyMemVol (n : ℕ) : MemLp (Gbar n) 2 (volume.restrict K) := by
      have hBarMemμ : MemLp (Gbar n) 2 (μ.restrict K) :=
        (hAvgGradientData n).1.mono_measure Measure.restrict_le_self
      exact hBarMemμ.of_measure_le_smul hcK hdom
    have hWmeas (n : ℕ) : AEStronglyMeasurable (W n) (volume.restrict K) := by
      rcases hAvgGradientData n with ⟨_, hWweak, _, _⟩
      rcases hWweak with ⟨_, _, hWloc, _, _⟩
      simpa [W, Tseq, add_assoc] using (hWloc K hK (subset_univ _)).aestronglyMeasurable
    have hWbound (n : ℕ) : ∀ᵐ x ∂(volume.restrict K), ‖W n x‖ ≤ 1 := by
      filter_upwards [] with x
      have hwindow := pdeAbsorptionZeroDissipationWindowAverageBounds
        v h hcont hdecreasing hpoint (Tseq n) (by dsimp [Tseq]; positivity) x
      have hslice := hlimBounds.2 (Tseq n) (by dsimp [Tseq]; positivity) x
      have hnonneg : 0 ≤ W n x := (hlimBounds.1 x).1.trans hwindow.1
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      exact hwindow.2.trans hslice.2
    have hLeftLimit := pdeAbsorptionZeroDissipation_dominatedWindowAveragePairing
      K W h P Bφ hWmeas hWbound hWlimit hPmeas hPbound hBφInt
    have hBarSqBound (n : ℕ) :
        (∫ x in K, ‖Gbar n x‖ ^ 2 ∂volume) ≤
          cK.toReal * (∫ x, ‖Gbar n x‖ ^ 2 ∂μ) := by
      have hBarMemμ : MemLp (Gbar n) 2 (μ.restrict K) :=
        (hAvgGradientData n).1.mono_measure Measure.restrict_le_self
      have hBarSqμK : Integrable (fun x => ‖Gbar n x‖ ^ 2) (μ.restrict K) := by
        simpa [Real.rpow_natCast] using hBarMemμ.integrable_norm_rpow
          (by norm_num) (by norm_num)
      have hBarMemVol := hBarEnergyMemVol n
      have hBarSqVol : Integrable (fun x => ‖Gbar n x‖ ^ 2) (volume.restrict K) := by
        simpa [Real.rpow_natCast] using hBarMemVol.integrable_norm_rpow
          (by norm_num) (by norm_num)
      have hnonnegScaled : 0 ≤ᵐ[cK • (μ.restrict K)]
          fun x => ‖Gbar n x‖ ^ 2 := ae_of_all _ (fun _ => sq_nonneg _)
      have hmono := integral_mono_measure hdom hnonnegScaled
        (hBarSqμK.smul_measure hcK)
      have hscaled : (∫ x, ‖Gbar n x‖ ^ 2 ∂(cK • (μ.restrict K))) =
          cK.toReal * (∫ x, ‖Gbar n x‖ ^ 2 ∂(μ.restrict K)) := by
        rw [integral_smul_measure]
        simp
      rw [hscaled] at hmono
      have hKtoFull : (∫ x, ‖Gbar n x‖ ^ 2 ∂(μ.restrict K)) ≤
          ∫ x, ‖Gbar n x‖ ^ 2 ∂μ := by
        apply integral_mono_measure Measure.restrict_le_self
          (ae_of_all μ (fun _ => sq_nonneg _))
        simpa [Real.rpow_natCast] using ((hAvgGradientData n).1.integrable_norm_rpow
          (by norm_num) (by norm_num))
      exact hmono.trans (mul_le_mul_of_nonneg_left hKtoFull ENNReal.toReal_nonneg)
    have hBarUpper (n : ℕ) :
        (∫ x in K, ‖Gbar n x‖ ^ 2 ∂volume) ≤
          cK.toReal * gradWindow (Tseq n) := by
      exact (hBarSqBound n).trans
        (mul_le_mul_of_nonneg_left (hBarEnergyBound n) ENNReal.toReal_nonneg)
    have hBarEnergyZero : Tendsto
        (fun n => ∫ x in K, ‖Gbar n x‖ ^ 2 ∂volume) atTop (𝓝 0) := by
      have hUpper : Tendsto (fun n => cK.toReal * gradWindow (Tseq n))
          atTop (𝓝 0) := by
        simpa [mul_comm] using hGradSeqLimit.const_mul cK.toReal
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)) hUpper
      · filter_upwards [] with n
        exact integral_nonneg fun x => sq_nonneg ‖Gbar n x‖
      · filter_upwards [] with n
        exact hBarUpper n
    have hSqrtBarEnergyZero : Tendsto
        (fun n => Real.sqrt (∫ x in K, ‖Gbar n x‖ ^ 2 ∂volume)) atTop (𝓝 0) := by
      have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hBarEnergyZero
      change Tendsto (Real.sqrt ∘ (fun n => ∫ x in K, ‖Gbar n x‖ ^ 2 ∂volume))
        atTop (𝓝 0)
      simpa only [Real.sqrt_zero] using hs
    have hPhiSqNonneg : 0 ≤ ∫ x in K, ‖φ x‖ ^ 2 ∂volume :=
      integral_nonneg fun x => sq_nonneg _
    let cPhi : ℝ := Real.sqrt (∫ x in K, ‖φ x‖ ^ 2 ∂volume)
    have hcPhi : 0 ≤ cPhi := Real.sqrt_nonneg _
    let pairBound : ℕ → ℝ := fun n =>
      Real.sqrt (∫ x in K, ‖Gbar n x‖ ^ 2 ∂volume) * cPhi
    have hpairBoundLimit : Tendsto pairBound atTop (𝓝 0) := by
      have h := hSqrtBarEnergyZero.mul
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => cPhi) atTop (𝓝 cPhi))
      simpa [pairBound] using h
    have hPairInt (n : ℕ) : Integrable
        (fun x => Gbar n x i * φ x) (volume.restrict K) := by
      let coord : GKEK.Pos d →L[ℝ] ℝ :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
      have hcoordMem : MemLp (fun x => Gbar n x i) 2 (volume.restrict K) := by
        have hc := (hBarEnergyMemVol n).continuousLinearMap_comp coord
        simpa [coord, EuclideanSpace.proj, PiLp.proj_apply] using hc
      have hmul := MemLp.mul (p := 2) (q := 2) (r := 1) hPhiMem hcoordMem
      have hmulAE : (φ * (fun x => Gbar n x i)) =ᵐ[volume.restrict K]
          (fun x => Gbar n x i * φ x) := by
        filter_upwards [] with x
        simp [Pi.mul_apply, mul_comm]
      have hmul' : MemLp (fun x => Gbar n x i * φ x) 1
          (volume.restrict K) := (memLp_congr_ae hmulAE).1 hmul
      exact memLp_one_iff_integrable.mp hmul'
    have hNormProdInt (n : ℕ) : Integrable
        (fun x => ‖Gbar n x‖ * ‖φ x‖) (volume.restrict K) := by
      have hmul := MemLp.mul (p := 2) (q := 2) (r := 1)
        hPhiMem.norm (hBarEnergyMemVol n).norm
      have hmulAE : ((fun x => ‖φ x‖) * (fun x => ‖Gbar n x‖)) =ᵐ[
          volume.restrict K] (fun x => ‖Gbar n x‖ * ‖φ x‖) := by
        filter_upwards [] with x
        simp [Pi.mul_apply, mul_comm]
      have hmul' : MemLp (fun x => ‖Gbar n x‖ * ‖φ x‖) 1
          (volume.restrict K) := (memLp_congr_ae hmulAE).1 hmul
      exact memLp_one_iff_integrable.mp hmul'
    have hBarEnergyMemVol (n : ℕ) : MemLp (Gbar n) 2 (volume.restrict K) := by
      have hBarMemμ : MemLp (Gbar n) 2 (μ.restrict K) :=
        (hAvgGradientData n).1.mono_measure Measure.restrict_le_self
      exact hBarMemμ.of_measure_le_smul hcK hdom
    have hPairBound (n : ℕ) :
        |∫ x in K, Gbar n x i * φ x ∂volume| ≤ pairBound n := by
      have hHolder : ∫ x, ‖Gbar n x‖ * ‖φ x‖ ∂(volume.restrict K) ≤
          (∫ x, ‖Gbar n x‖ ^ (2 : ℝ) ∂(volume.restrict K)) ^ (1 / 2 : ℝ) *
            (∫ x, ‖φ x‖ ^ (2 : ℝ) ∂(volume.restrict K)) ^ (1 / 2 : ℝ) := by
        apply integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2) (by
          rw [Real.holderConjugate_iff]
          norm_num)
        · exact ae_of_all _ (fun _ => norm_nonneg _)
        · exact ae_of_all _ (fun _ => norm_nonneg _)
        · simpa using (hBarEnergyMemVol n).norm
        · simpa using hPhiMem.norm
      have hcoordBound (x : GKEK.Phase d) : ‖Gbar n x i‖ ≤ ‖Gbar n x‖ :=
        PiLp.norm_apply_le (Gbar n x) i
      calc
        |∫ x in K, Gbar n x i * φ x ∂volume| ≤
            ∫ x, ‖Gbar n x i * φ x‖ ∂(volume.restrict K) :=
          abs_integral_le_integral_abs
        _ = ∫ x, ‖Gbar n x i‖ * ‖φ x‖ ∂(volume.restrict K) := by
          apply integral_congr_ae
          filter_upwards [] with x
          exact norm_mul _ _
        _ ≤ ∫ x, ‖Gbar n x‖ * ‖φ x‖ ∂(volume.restrict K) := by
          have hcoordNormInt : Integrable
              (fun x => ‖Gbar n x i‖ * ‖φ x‖) (volume.restrict K) := by
            have hEq : (fun x => ‖Gbar n x i * φ x‖) =ᵐ[volume.restrict K]
                (fun x => ‖Gbar n x i‖ * ‖φ x‖) :=
              Filter.Eventually.of_forall fun x => norm_mul _ _
            exact (hPairInt n).norm.congr hEq
          apply integral_mono_ae hcoordNormInt (hNormProdInt n)
          filter_upwards [] with x
          exact mul_le_mul_of_nonneg_right (hcoordBound x) (norm_nonneg _)
        _ ≤ pairBound n := by
          have hHolder' := hHolder
          have hnormBar : ∫ x, ‖Gbar n x‖ ^ (2 : ℝ) ∂(volume.restrict K) =
              ∫ x in K, ‖Gbar n x‖ ^ 2 ∂volume := by
            apply integral_congr_ae
            filter_upwards [] with x
            exact Real.rpow_natCast ‖Gbar n x‖ 2
          have hnormPhi : ∫ x, ‖φ x‖ ^ (2 : ℝ) ∂(volume.restrict K) =
              ∫ x in K, ‖φ x‖ ^ 2 ∂volume := by
            apply integral_congr_ae
            filter_upwards [] with x
            exact Real.rpow_natCast ‖φ x‖ 2
          rw [hnormBar, hnormPhi] at hHolder'
          simpa [pairBound, cPhi, Real.sqrt_eq_rpow] using hHolder'
    let L : ℕ → ℝ := fun n => ∫ x in K, W n x * P x ∂volume
    let R : ℕ → ℝ := fun n => ∫ x in K, Gbar n x i * φ x ∂volume
    have hRLimit : Tendsto R atTop (𝓝 0) := by
      have hLower : Tendsto (fun n => -pairBound n) atTop (𝓝 0) := by
        simpa using hpairBoundLimit.neg
      have h := tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower hpairBoundLimit
        (Filter.Eventually.of_forall fun n =>
          neg_le_of_abs_le (by simpa [R] using hPairBound n))
        (Filter.Eventually.of_forall fun n =>
          le_of_abs_le (by simpa [R] using hPairBound n))
      simpa [R] using h
    have hLLimit : Tendsto L atTop
        (𝓝 (∫ x in K, h x * P x ∂volume)) := by
      simpa [L] using hLeftLimit
    have hPsupport : tsupport P ⊆ K := by simpa [P, K] using hPtest.2
    have hLSupport (n : ℕ) : Function.support (fun x => W n x * P x) ⊆ K := by
      intro x hx
      have hPx : P x ≠ 0 := by
        intro hz
        exact (Function.mem_support.mp hx) (by simp [hz])
      exact hPsupport (subset_tsupport P (Function.mem_support.mpr hPx))
    have hRSupport (n : ℕ) : Function.support (fun x => Gbar n x i * φ x) ⊆ K := by
      intro x hx
      have hφx : φ x ≠ 0 := by
        intro hz
        exact (Function.mem_support.mp hx) (by simp [hz])
      exact subset_tsupport φ (Function.mem_support.mpr hφx)
    have hWeakAverage (n : ℕ) : L n = -R n := by
      rcases (hAvgGradientData n).2.1 with ⟨_, _, _, _, hWeak⟩
      have hWeak' : (∫ x in Set.univ, W n x * P x ∂volume) =
          -∫ x in Set.univ, Gbar n x i * φ x ∂volume := by
        simpa [W, Tseq, Gbar, P, add_assoc] using hWeak φ hφ (subset_univ _) i
      have hL := pdeAbsorptionZeroDissipation_integral_eq_setIntegral
        K (fun x => W n x * P x) hKclosed (hLSupport n)
      have hR := pdeAbsorptionZeroDissipation_integral_eq_setIntegral
        K (fun x => Gbar n x i * φ x) hKclosed (hRSupport n)
      have hL' : (∫ x in K, W n x * P x ∂volume) =
          ∫ x in Set.univ, W n x * P x ∂volume := by
        calc
          (∫ x in K, W n x * P x ∂volume) = ∫ x, W n x * P x ∂volume := hL.symm
          _ = ∫ x in Set.univ, W n x * P x ∂volume := by
            rw [MeasureTheory.setIntegral_univ]
      have hR' : (∫ x in Set.univ, Gbar n x i * φ x ∂volume) =
          ∫ x in K, Gbar n x i * φ x ∂volume := by
        calc
          (∫ x in Set.univ, Gbar n x i * φ x ∂volume) =
              ∫ x, Gbar n x i * φ x ∂volume := by
            rw [MeasureTheory.setIntegral_univ]
          _ = ∫ x in K, Gbar n x i * φ x ∂volume := hR
      dsimp [L, R]
      calc
        (∫ x in K, W n x * P x ∂volume) =
            ∫ x in Set.univ, W n x * P x ∂volume := hL'
        _ = -∫ x in Set.univ, Gbar n x i * φ x ∂volume := hWeak'
        _ = -∫ x in K, Gbar n x i * φ x ∂volume := by rw [hR']
    have hLZero : Tendsto L atTop (𝓝 0) := by
      have hEq : (fun n => -R n) =ᶠ[atTop] L :=
        Filter.Eventually.of_forall fun n => (hWeakAverage n).symm
      have h := hRLimit.neg.congr' hEq
      simpa [L] using h
    have hLimitIntegral : (∫ x in K, h x * P x ∂volume) = 0 :=
      tendsto_nhds_unique hLLimit hLZero
    have hHsupport : Function.support (fun x => h x * P x) ⊆ K := by
      intro x hx
      have hPx : P x ≠ 0 := by
        intro hz
        exact (Function.mem_support.mp hx) (by simp [hz])
      exact hPsupport (subset_tsupport P (Function.mem_support.mpr hPx))
    have hH := pdeAbsorptionZeroDissipation_integral_eq_setIntegral
      K (fun x => h x * P x) hKclosed hHsupport
    simpa [P] using hH.trans hLimitIntegral

/-- The zero dissipation limit step in the proof of Lemma (ca:lem:pde-absorption-decay): the fixed
limiting evolution has zero momentum gradient, vanishes on the absorption set, and solves the
homogeneous stationary equation. -/
theorem pdeAbsorptionZeroDissipationLimit {d : ℕ}
    (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hUnonneg : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε j : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hj : 0 < j)
    (A B : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D}) (_hAB : Disjoint A.1 B.1)
    (v : ℝ → GKEK.Phase d → ℝ) (h : GKEK.Phase d → ℝ)
    (hstrip : ∀ T, 0 < T → GKEK.IsKineticCauchySolution .forward U γ ε T
      (fun _ => 1) (fun _ => 0)
      (fun x => j * (interior A.1 ∪ interior B.1).indicator (fun _ => 1) x) v)
    (hcont : ContinuousOn (Function.uncurry v)
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
    (hdecreasing : ∀ t s, 0 < t → 0 < s → ∀ x,
      0 ≤ v (t + s) x ∧ v (t + s) x ≤ v t x ∧ v t x ≤ 1)
    (hpoint : ∀ x, Tendsto (fun t => v t x) atTop (𝓝 (h x)))
    (hL2 : Tendsto (fun t => ∫ x, (v t x - h x) ^ 2 ∂GKEK.gibbs U ε)
      atTop (𝓝 0))
    (hmem : MemLp h (2 : ℝ≥0∞) (GKEK.gibbs U ε)) :
    ∃ G : ℝ × GKEK.Phase d → GKEK.Pos d,
      GKEK.HasWeakMomentumGradientSpacetimeOn
        (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) (Function.uncurry v) G ∧
      (∀ T, 0 < T → MemLp G (2 : ℝ≥0∞)
        ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))) ∧
      Tendsto (fun T => ∫ t in Icc T (T + 1),
        (γ * ε * (∫ x, ‖G (t, x)‖ ^ 2 ∂GKEK.gibbs U ε) +
          j * (∫ x in (interior A.1 ∪ interior B.1), (v t x) ^ 2
            ∂GKEK.gibbs U ε)) ∂volume) atTop (𝓝 0) ∧
      ∃ Gv : GKEK.Phase d → GKEK.Pos d,
        GKEK.HasWeakMomentumGradientOn Set.univ h Gv ∧
        Gv =ᵐ[GKEK.gibbs U ε] (fun _ => 0) ∧
        (∀ᵐ x ∂GKEK.gibbs U ε,
          x ∈ interior A.1 ∪ interior B.1 → h x = 0) ∧
        GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε h (fun _ => 0) := by
  obtain ⟨G, hGweak, hGmem, hWindow, hWindowInt, hGrep⟩ :=
    pdeAbsorptionZeroDissipationWindowEnergy hd U hUlip hUnonneg hUconf
      γ ε j hγ hε hj A B v h hstrip hdecreasing hL2 hmem
  have hVanish := pdeAbsorptionZeroDissipationVanishingOnAbsorptionSet
    hd U hUlip hUnonneg hUconf γ ε j hγ hε hj A B v h hstrip hdecreasing
      hpoint hL2 hmem
  have hGenerator := pdeAbsorptionZeroDissipationLimitGeneratorEquation
    hd U hUlip hUnonneg hUconf γ ε j hγ hε hj A B v h hstrip hcont hdecreasing
      hpoint hVanish hmem
  have hGradient := pdeAbsorptionZeroDissipationLimitZeroMomentumGradient
    hd U hUlip hUnonneg hUconf γ ε j hγ hε hj A B v h hstrip hcont hdecreasing
      hpoint hL2 hmem G hGweak hGmem hWindow hWindowInt hGrep
  refine ⟨G, hGweak, hGmem, hWindow, ?_⟩
  refine ⟨(fun _ => 0), hGradient, ?_, hVanish, hGenerator⟩
  exact Filter.Eventually.of_forall fun _ => rfl

end GKEK.Internal.Capacity

end

