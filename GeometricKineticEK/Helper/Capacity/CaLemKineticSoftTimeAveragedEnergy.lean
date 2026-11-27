/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
public import GeometricKineticEK.Helper.Cauchy.Defs
import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyEnergy
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolution
import GeometricKineticEK.Helper.Capacity.CaLemKineticSoftTimeMonotonicity
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# Time-averaged energy for the kinetic soft penalty

The fixed-penalty unit-window energy estimate and weak compactness of averaged gradients.
-/

@[expose] public noncomputable section

namespace GKEK.Internal.Capacity

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

private theorem kineticSoftTimeAveragedEnergy_eLpNormToRealSqrt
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

private theorem kineticSoftTimeAveragedEnergy_eLpNormSqSqrt
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ)
    (hf : MemLp f (2 : ℝ≥0∞) μ) :
    eLpNorm f (2 : ℝ≥0∞) μ =
      ENNReal.ofReal (Real.sqrt (∫ x, f x ^ 2 ∂μ)) := by
  rw [← ENNReal.ofReal_toReal hf.eLpNorm_ne_top,
    kineticSoftTimeAveragedEnergy_eLpNormToRealSqrt μ f hf]

set_option linter.style.haveILetI false in
private theorem kineticSoftTimeAveragedEnergyWeakContinuity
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
  · intro v
    letI instKineticSoftTimeAveragedEnergyInner : InnerProductSpace ℝ (Lp ℝ 2 μ) :=
      L2.innerProductSpace
    have hV : ContinuousOn V (Icc 0 T) := by
      intro t ht
      have hsq := hu.cont_L2 t ht
      have hroot : Tendsto
          (fun s => Real.sqrt (∫ x, (u s x - u t x) ^ 2 ∂μ))
          (𝓝[Icc 0 T] t) (𝓝 0) := by
        have hrootG : Tendsto
            (fun s => Real.sqrt (∫ x, (u s x - u t x) ^ 2 ∂GKEK.gibbs U ε))
            (𝓝[Icc 0 T] t) (𝓝 0) := by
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
            ENNReal.ofReal (Real.sqrt (∫ x, (u s x - u t x) ^ 2 ∂μ)) := by
        exact kineticSoftTimeAveragedEnergy_eLpNormSqSqrt μ _ (hmemDiff s hs)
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
    have hpair : ContinuousOn (fun s => inner ℝ v (V s)) (Icc 0 T) := by
      change ContinuousOn ((innerSL ℝ v) ∘ V) (Icc 0 T)
      exact (innerSL ℝ v).continuous.continuousOn.comp hV (fun _ _ => Set.mem_univ _)
    have hpairEq (s : ℝ) (hs : s ∈ Icc 0 T) :
        (∫ x, v x * u s x ∂μ) = inner ℝ v (V s) := by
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

private theorem kineticSoftTimeAveragedEnergyInitialStrong
    {d : ℕ} (U : GKEK.Pos d → ℝ) (γ ε T : ℝ) (hT : 0 < T)
    (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hu : GKEK.IsKineticCauchySolution .forward U γ ε T f g κ u) :
    Tendsto (fun t : ℝ => eLpNorm (fun x => u t x - f x) 2 (GKEK.gibbs U ε))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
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
        (fun t : ℝ => Real.sqrt (∫ x, (u t x - u 0 x) ^ 2 ∂μ)) ℓ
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
    exact kineticSoftTimeAveragedEnergy_eLpNormSqSqrt μ _ hdiff
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hrootF
  have h' := Tendsto.congr' hEq.symm h
  simpa only [ENNReal.ofReal_zero] using h'

/-- The time averaged energy step in the proof of Lemma (ca:lem:kinetic-soft). The finite-strip
evolution theorem and uniqueness transfer its affine source bound to the continuous penalty
representative, supplying the finite-strip input to the Cauchy energy identity. -/
theorem kineticSoftPenaltyLionsFiniteStripOutput
    {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (k : {r : ℝ // 0 < r})
    (u uStar : ℝ → GKEK.Phase d → ℝ)
    (hpen : IsKineticParabolicPenalty hd U hUlip hU0 hUconf γ ε A B hAB k u uStar) :
    GKEK.Internal.Cauchy.LionsFiniteStripOutput U γ ε T
      (fun _ => 0)
      (fun z => k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2)
      (fun x => k.1 * (interior A.1 ∪ interior B.1).indicator
        (fun _ => (1 : ℝ)) x) u := by
  classical
  let f : GKEK.Phase d → ℝ := fun _ => 0
  let g : ℝ × GKEK.Phase d → ℝ := fun z =>
    k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2
  let κ : GKEK.Phase d → ℝ := fun x =>
    k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x
  rcases hUconf with ⟨c, hc, C, hC, hconf⟩
  let hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U := ⟨c, C, hc, hC, hconf⟩
  have hu : GKEK.IsKineticCauchySolution .forward U γ ε T f g κ u :=
    (hpen.2.2 T hT).1
  have hdata : GKEK.IsBoundedKineticCauchyData T f g κ := hu.data.2
  have hevolution := GKEK.Internal.Cauchy.pdeKineticEvolution
    hd U γ ε hγ hε hUlip
  obtain ⟨v, _hv, huniq, hbound, _henergy, _hcontinuity, _hrep⟩ :=
    hevolution.2.2.1 T hT hU0 hConf f g κ hdata .forward
  have hboundU : ∀ t, t ∈ Icc 0 T → ∀ᵐ x ∂GKEK.gibbs U ε,
      |u t x| ≤ (eLpNorm f ⊤ volume).toReal +
        t * (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal := by
    intro t ht
    filter_upwards [huniq u hu t ht, hbound t ht] with x hx hbx
    rw [← hx]
    exact hbx
  have hweak : GKEK.LionsWeakForm U γ ε T f g κ u := hu.weak
  have hweakCont : GKEK.Internal.Cauchy.WeaklyContinuousL2OnStrip U ε T u :=
    kineticSoftTimeAveragedEnergyWeakContinuity U γ ε T f g κ u hu
  have hstrong := kineticSoftTimeAveragedEnergyInitialStrong U γ ε T hT f g κ u hu
  exact ⟨hweak, hu.bounded, hu.graph, hweakCont, hu.initial, hboundU, hstrong⟩

private theorem kineticSoftTimeAveragedEnergy_partialEqLineDeriv {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d)
    (z : ℝ × GKEK.Phase d) :
    GKEK.spacetimeMomentumPartial ψ i z =
      lineDeriv ℝ ψ z (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  let slice : GKEK.Pos d → ℝ := fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)
  let direction : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 e)
  have hphase : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hmap : ContDiff ℝ ∞ (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) :=
    contDiff_const.prodMk hphase
  have hsliceCD : ContDiff ℝ ∞ slice := hψ.comp hmap
  have hslice : DifferentiableAt ℝ slice z.2.p :=
    (hsliceCD.differentiable (by simp)).differentiableAt
  have hcurve : HasDerivAt (fun t : ℝ => z.2.p + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z.2.p
  have hslice0 : z.2.p + (0 : ℝ) • e = z.2.p := by simp
  have hslice' : DifferentiableAt ℝ slice (z.2.p + (0 : ℝ) • e) := by
    simpa only [hslice0] using hslice
  have hcomp := hslice'.hasFDerivAt.comp_hasDerivAt 0 hcurve
  have hpath (t : ℝ) :
      z + t • direction = (z.1, GKEK.Phase.mk z.2.q (z.2.p + t • e)) := by
    apply Prod.ext
    · simp [direction]
    · apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
      apply Prod.ext <;>
        simp [direction, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, e,
          WithLp.ofLp_add, WithLp.ofLp_smul]
  have hline : HasDerivAt (fun t : ℝ => ψ (z + t • direction))
      (fderiv ℝ slice z.2.p e) 0 := by
    convert hcomp using 1
    · funext t
      exact congrArg ψ (hpath t)
    · simp
  change fderiv ℝ slice z.2.p e = _
  rw [← hline.deriv]
  rfl

set_option linter.style.haveILetI false in
private theorem kineticSoftTimeAveragedEnergy_locallyIntegrableOfLocallyMemLp
    {d : ℕ} {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    (f : ℝ × GKEK.Phase d → β)
    (hf : GKEK.LocallyMemLpOn volume D f) : LocallyIntegrableOn f D volume := by
  apply (locallyIntegrableOn_iff
    (hs := ⟨D, Set.univ, hD, isClosed_univ, by simp⟩)).2
  intro K hKD hK
  haveI instKineticSoftTimeAveragedEnergyFiniteRestrict :
      IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKD).integrable (by norm_num)

private theorem kineticSoftTimeAveragedEnergy_coordinateLocallyMemLp {d : ℕ}
    (D : Set (ℝ × GKEK.Phase d)) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.LocallyMemLpOn volume D G) (i : Fin d) :
    GKEK.LocallyMemLpOn volume D (fun z => G z i) := by
  intro K hK hKD
  let coord : GKEK.Pos d →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hcoord := (hG K hK hKD).continuousLinearMap_comp coord
  simpa [coord, EuclideanSpace.proj, PiLp.proj_apply] using hcoord

private theorem kineticSoftTimeAveragedEnergy_weakMomentumLine {d : ℕ}
    (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    (u : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hu : GKEK.LocallyMemLpOn volume D u) (hG : GKEK.LocallyMemLpOn volume D G)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn D u G) (i : Fin d) :
    TauCeti.HasWeakLineDerivOn volume ⟨D, hD⟩ u (fun z => G z i)
      (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
  have huLoc := kineticSoftTimeAveragedEnergy_locallyIntegrableOfLocallyMemLp D hD u hu
  have hGCoordMem := kineticSoftTimeAveragedEnergy_coordinateLocallyMemLp D G hG i
  have hGCoordLoc := kineticSoftTimeAveragedEnergy_locallyIntegrableOfLocallyMemLp D hD
    (fun z => G z i) hGCoordMem
  apply (TauCeti.hasWeakLineDerivOn_iff_testFunction (μ := volume)
    (Ω := ⟨D, hD⟩) (u := u) (u' := fun z => G z i)
    (v := (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)))).2
  refine ⟨inferInstance, huLoc, hGCoordLoc, ?_⟩
  intro ψ
  have hψ : GKEK.IsSmoothCompactTimePhaseTest (ψ : ℝ × GKEK.Phase d → ℝ) :=
    ⟨ψ.contDiff, ψ.hasCompactSupport⟩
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
        have hpart := kineticSoftTimeAveragedEnergy_partialEqLineDeriv
          (ψ : ℝ × GKEK.Phase d → ℝ) ψ.contDiff i z
        change lineDeriv ℝ (ψ : ℝ × GKEK.Phase d → ℝ) z
            (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) * u z =
          u z * GKEK.spacetimeMomentumPartial (ψ : ℝ × GKEK.Phase d → ℝ) i z
        rw [← hpart]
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

private theorem kineticSoftTimeAveragedEnergy_weakGradientAeEq {d : ℕ}
    (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    (u : ℝ × GKEK.Phase d → ℝ) (G₁ G₂ : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hu : GKEK.LocallyMemLpOn volume D u)
    (hG₁ : GKEK.LocallyMemLpOn volume D G₁)
    (hG₂ : GKEK.LocallyMemLpOn volume D G₂)
    (hweak₁ : GKEK.HasWeakMomentumGradientSpacetimeOn D u G₁)
    (hweak₂ : GKEK.HasWeakMomentumGradientSpacetimeOn D u G₂) :
    G₁ =ᵐ[volume.restrict D] G₂ := by
  have hcoord : ∀ i : Fin d,
      (fun z => G₁ z i) =ᵐ[volume.restrict D] (fun z => G₂ z i) := by
    intro i
    exact (kineticSoftTimeAveragedEnergy_weakMomentumLine D hD u G₁ hu hG₁ hweak₁ i).ae_eq
      (kineticSoftTimeAveragedEnergy_weakMomentumLine D hD u G₂ hu hG₂ hweak₂ i)
  filter_upwards [ae_all_iff.2 hcoord] with z hz
  ext i
  exact hz i

private theorem kineticSoftTimeAveragedEnergy_partialZeroOutside {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (i : Fin d) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport ψ) : GKEK.spacetimeMomentumPartial ψ i z = 0 := by
  let f : GKEK.Pos d → ℝ := fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)
  have hmap : Continuous (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) := by
    change Continuous (fun p => (z.1, WithLp.toLp 2 (z.2.q, p)))
    exact continuous_const.prodMk <|
      (WithLp.prod_continuous_toLp (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d)).comp
        (continuous_const.prodMk continuous_id)
  have hslice : z.2.p ∉ tsupport f := by
    intro hp
    have hpull : z.2.p ∈
        (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) ⁻¹' tsupport ψ :=
      tsupport_comp_subset_preimage ψ hmap hp
    have hmk : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
      apply WithLp.ofLp_injective
      rfl
    exact hz (by simpa [f, hmk] using hpull)
  change fderiv ℝ f z.2.p (EuclideanSpace.single i 1) = 0
  rw [fderiv_of_notMem_tsupport ℝ hslice]
  simp

private theorem kineticSoftTimeAveragedEnergy_restrictWeakGradient {d : ℕ}
    (D₁ D₂ : Set (ℝ × GKEK.Phase d)) (hD₁ : IsOpen D₁)
    (hD₂ : IsOpen D₂) (hsub : D₁ ⊆ D₂)
    (u : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn D₂ u G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn D₁ u G := by
  rcases hweak with ⟨_, hGsm, huLoc, hGLoc, hIBP⟩
  have hle : volume.restrict D₁ ≤ volume.restrict D₂ :=
    Measure.restrict_mono_set volume hsub
  have huLoc' : GKEK.LocallyMemLpOn volume D₁ u := by
    intro K hK hKD
    exact huLoc K hK (fun z hz => hsub (hKD hz))
  have hGLoc' : GKEK.LocallyMemLpOn volume D₁ G := by
    intro K hK hKD
    exact hGLoc K hK (fun z hz => hsub (hKD hz))
  refine ⟨hD₁, hGsm.mono_measure hle, huLoc', hGLoc', ?_⟩
  intro φ hφ hφD i
  have hleft :
      ∫ z in D₂, u z * GKEK.spacetimeMomentumPartial φ i z ∂volume =
        ∫ z in D₁, u z * GKEK.spacetimeMomentumPartial φ i z ∂volume := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD₂.measurableSet hsub
    intro z hz
    have hzφ : z ∉ tsupport φ := fun hts => hz.2 (hφD hts)
    simp [kineticSoftTimeAveragedEnergy_partialZeroOutside φ i z hzφ]
  have hright :
      ∫ z in D₂, G z i * φ z ∂volume = ∫ z in D₁, G z i * φ z ∂volume := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD₂.measurableSet hsub
    intro z hz
    have hzφ : z ∉ tsupport φ := fun hts => hz.2 (hφD hts)
    simp [image_eq_zero_of_notMem_tsupport hzφ]
  rw [← hleft, ← hright]
  exact hIBP φ hφ (Set.Subset.trans hφD hsub) i

private theorem kineticSoftTimeAveragedEnergy_weakGradientCongr {d : ℕ}
    (D : Set (ℝ × GKEK.Phase d))
    (u v : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hEq : u =ᵐ[volume.restrict D] v)
    (hV : GKEK.HasWeakMomentumGradientSpacetimeOn D v G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn D u G := by
  rcases hV with ⟨hDopen, hGmeas, hVloc, hGloc, hIBP⟩
  refine ⟨hDopen, hGmeas, ?_, hGloc, ?_⟩
  · intro K hK hKD
    have hle : volume.restrict K ≤ volume.restrict D :=
      Measure.restrict_mono_set volume hKD
    have hEqK := (Measure.absolutelyContinuous_of_le hle).ae_eq hEq
    exact (memLp_congr_ae hEqK).mpr (hVloc K hK hKD)
  · intro φ hφ hφD i
    have hcongr :
        ∫ z in D, u z * GKEK.spacetimeMomentumPartial φ i z ∂volume =
          ∫ z in D, v z * GKEK.spacetimeMomentumPartial φ i z ∂volume := by
      apply integral_congr_ae
      filter_upwards [hEq] with z hz
      rw [hz]
    rw [hcongr]
    exact hIBP φ hφ hφD i

private theorem kineticSoftTimeAveragedEnergy_weakGradientRepCongr {d : ℕ}
    (D : Set (ℝ × GKEK.Phase d))
    (u : ℝ × GKEK.Phase d → ℝ) (G₁ G₂ : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hEq : G₁ =ᵐ[volume.restrict D] G₂)
    (hG₂ : GKEK.HasWeakMomentumGradientSpacetimeOn D u G₂) :
    GKEK.HasWeakMomentumGradientSpacetimeOn D u G₁ := by
  rcases hG₂ with ⟨hDopen, hGmeas, huLoc, hG₂loc, hIBP⟩
  refine ⟨hDopen, hGmeas.congr hEq.symm, huLoc, ?_, ?_⟩
  · intro K hK hKD
    have hle : volume.restrict K ≤ volume.restrict D :=
      Measure.restrict_mono_set volume hKD
    have hEqK := (Measure.absolutelyContinuous_of_le hle).ae_eq hEq
    exact (memLp_congr_ae hEqK).mpr (hG₂loc K hK hKD)
  · intro φ hφ hφD i
    have hcongr :
        ∫ z in D, G₁ z i * φ z ∂volume = ∫ z in D, G₂ z i * φ z ∂volume := by
      apply integral_congr_ae
      filter_upwards [hEq] with z hz
      rw [hz]
    rw [hcongr]
    exact hIBP φ hφ hφD i

private theorem kineticSoftTimeAveragedEnergy_stripGradients {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hsol : ∀ T, 0 < T →
      GKEK.IsKineticCauchySolution .forward U γ ε T f g κ u) :
    ∃ G : ℕ → ℝ × GKEK.Phase d → GKEK.Pos d,
      ∀ n, MemLp (G n) 2
        ((volume.restrict (Ioo 0 ((n : ℝ) + 1))).prod (GKEK.gibbs U ε)) ∧
        GKEK.HasWeakMomentumGradientSpacetimeOn
          (Ioo 0 ((n : ℝ) + 1) ×ˢ (Set.univ : Set (GKEK.Phase d)))
          (Function.uncurry u) (G n) := by
  have hex : ∀ n : ℕ, ∃ G : ℝ × GKEK.Phase d → GKEK.Pos d,
      MemLp G 2 ((volume.restrict (Ioo 0 ((n : ℝ) + 1))).prod (GKEK.gibbs U ε)) ∧
      GKEK.HasWeakMomentumGradientSpacetimeOn
        (Ioo 0 ((n : ℝ) + 1) ×ˢ (Set.univ : Set (GKEK.Phase d)))
        (Function.uncurry u) G := by
    intro n
    let T : ℝ := (n : ℝ) + 1
    have hT : 0 < T := by dsimp [T]; positivity
    rcases (hsol T hT).graph with ⟨_, _, hGmem, hGweak⟩
    exact ⟨_, by simpa [T] using hGmem, by simpa [T] using hGweak⟩
  choose G hGmem hGweak using hex
  exact ⟨G, fun n => ⟨hGmem n, hGweak n⟩⟩

private noncomputable def kineticSoftTimeAveragedEnergyPatchedGradient {d : ℕ}
    (G : ℕ → ℝ × GKEK.Phase d → GKEK.Pos d) :
    ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
  if 0 < z.1 then G (Nat.ceil z.1) z else 0

private theorem kineticSoftTimeAveragedEnergy_patchEqStrip {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ)
    (u : ℝ × GKEK.Phase d → ℝ)
    (G : ℕ → ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : ∀ n, MemLp (G n) 2
      ((volume.restrict (Ioo 0 ((n : ℝ) + 1))).prod (GKEK.gibbs U ε)) ∧
      GKEK.HasWeakMomentumGradientSpacetimeOn
        (Ioo 0 ((n : ℝ) + 1) ×ˢ (Set.univ : Set (GKEK.Phase d))) u (G n))
    (n : ℕ) :
    (kineticSoftTimeAveragedEnergyPatchedGradient G) =ᵐ[
      volume.restrict (Ioo 0 (n : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)))]
      G n := by
  classical
  let Dn : Set (ℝ × GKEK.Phase d) := Ioo 0 (n : ℝ) ×ˢ Set.univ
  let μ : Measure (ℝ × GKEK.Phase d) := volume.restrict Dn
  let E : ℕ → Set (ℝ × GKEK.Phase d) := fun m =>
    {z | Nat.ceil z.1 = m}
  have hceilMeas : Measurable (fun z : ℝ × GKEK.Phase d => Nat.ceil z.1) :=
    Nat.ceil_mono.measurable.comp measurable_fst
  have hEm (m : ℕ) : MeasurableSet (E m) := by
    dsimp [E]
    exact (measurableSet_singleton m).preimage hceilMeas
  have hcell : ∀ m, ∀ᵐ z ∂μ, z ∈ E m → G m z = G n z := by
    intro m
    by_cases hmn : m ≤ n
    · let Dm : Set (ℝ × GKEK.Phase d) := Ioo 0 ((m : ℝ) + 1) ×ˢ Set.univ
      have hsub : Dm ⊆ Ioo 0 ((n : ℝ) + 1) ×ˢ Set.univ := by
        rintro z ⟨⟨ht0, htend⟩, hx⟩
        exact ⟨⟨ht0, lt_of_lt_of_le htend (by exact_mod_cast Nat.add_le_add_right hmn 1)⟩, hx⟩
      have hDmOpen : IsOpen Dm := by dsimp [Dm]; exact isOpen_Ioo.prod isOpen_univ
      have hDnOpen : IsOpen (Ioo 0 ((n : ℝ) + 1) ×ˢ Set.univ) :=
        isOpen_Ioo.prod (isOpen_univ : IsOpen (Set.univ : Set (GKEK.Phase d)))
      have hGm := (hG m).2
      have hGn := kineticSoftTimeAveragedEnergy_restrictWeakGradient
        Dm (Ioo 0 ((n : ℝ) + 1) ×ˢ Set.univ) hDmOpen hDnOpen hsub u (G n) (hG n).2
      have huniq := kineticSoftTimeAveragedEnergy_weakGradientAeEq
        Dm hDmOpen u (G m) (G n)
        hGm.2.2.1 hGm.2.2.2.1 hGn.2.2.2.1 hGm hGn
      have hcellSub : Dn ∩ E m ⊆ Dm := by
        rintro z ⟨hz, hzm⟩
        change Nat.ceil z.1 = m at hzm
        have ht0 : 0 < z.1 := (Set.mem_Ioo.mp hz.1).1
        have hceil : z.1 ≤ (m : ℝ) := by
          have h := Nat.le_ceil z.1
          rw [← hzm]
          exact h
        refine ⟨⟨ht0, ?_⟩, Set.mem_univ _⟩
        have hmLt : (m : ℝ) < (m : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_self m
        linarith
      have hle := Measure.restrict_mono_set volume hcellSub
      have hEqInter : G m =ᵐ[volume.restrict (Dn ∩ E m)] G n :=
        (Measure.absolutelyContinuous_of_le hle).ae_eq huniq
      have hEqCell : G m =ᵐ[μ.restrict (E m)] G n := by
        simpa [μ, Measure.restrict_restrict (hEm m), inter_comm] using hEqInter
      exact (ae_restrict_iff' (hEm m)).mp hEqCell
    · filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with z hz
      intro hzm
      have ht : z.1 < (n : ℝ) := (Set.mem_Ioo.mp hz.1).2
      have hceil : Nat.ceil z.1 ≤ n := (Nat.ceil_le).2 ht.le
      change Nat.ceil z.1 = m at hzm
      exact (hmn (hzm ▸ hceil)).elim
  have hcarrier : ∀ᵐ z ∂μ, z ∈ Dn := ae_restrict_mem (by
    dsimp [Dn]
    exact (measurableSet_Ioo.prod MeasurableSet.univ))
  have hforall : ∀ᵐ z ∂μ, ∀ m, z ∈ E m →
      kineticSoftTimeAveragedEnergyPatchedGradient G z = G n z := by
    apply ae_all_iff.2
    intro m
    filter_upwards [hcell m, hcarrier] with z hz hc hzm
    change Nat.ceil z.1 = m at hzm
    have hpos : 0 < z.1 := (Set.mem_Ioo.mp hc.1).1
    have hpatch : kineticSoftTimeAveragedEnergyPatchedGradient G z = G m z := by
      simp [kineticSoftTimeAveragedEnergyPatchedGradient, hpos, hzm]
    exact hpatch.trans (hz hzm)
  filter_upwards [hforall, hcarrier] with z hz hc
  have hpos : 0 < z.1 := (Set.mem_Ioo.mp hc.1).1
  exact hz (Nat.ceil z.1) (by simp [E])

private theorem kineticSoftTimeAveragedEnergy_volumeProdRestrict {d : ℕ}
    (I : Set ℝ) :
    (volume.restrict I).prod (volume : Measure (GKEK.Phase d)) =
      (volume : Measure (ℝ × GKEK.Phase d)).restrict
        (I ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
  have h := Measure.prod_restrict (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (GKEK.Phase d))) I Set.univ
  simpa only [Measure.restrict_univ, ← Measure.volume_eq_prod ℝ (GKEK.Phase d)] using h

private theorem kineticSoftTimeAveragedEnergy_positiveTimeStripUnion {d : ℕ} :
    (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))) =
      ⋃ n : ℕ, Set.Ioo (0 : ℝ) ((n : ℝ) + 1) ×ˢ
        (Set.univ : Set (GKEK.Phase d)) := by
  ext z
  constructor
  · rintro ⟨ht, hx⟩
    obtain ⟨n, hn⟩ := exists_nat_gt z.1
    refine Set.mem_iUnion.2 ⟨n, ⟨⟨ht, ?_⟩, hx⟩⟩
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  · rintro hz
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
    exact ⟨hn.1.1, hn.2⟩

private theorem kineticSoftTimeAveragedEnergy_compactTimeBound {d : ℕ}
    (K : Set (ℝ × GKEK.Phase d)) (hK : IsCompact K)
    (hKD : K ⊆ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))) :
    ∃ n : ℕ, K ⊆ Set.Ioo (0 : ℝ) ((n : ℝ) + 1) ×ˢ
      (Set.univ : Set (GKEK.Phase d)) := by
  obtain ⟨M, hM⟩ := hK.bddAbove_image (f := fun z : ℝ × GKEK.Phase d => z.1)
    continuous_fst.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt M
  refine ⟨n, ?_⟩
  intro z hz
  have ht0 : 0 < z.1 := (hKD hz).1
  have hupper : z.1 ≤ M := hM ⟨z, hz, rfl⟩
  have hnat : (M : ℝ) < n := hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  exact ⟨⟨ht0, by linarith⟩, Set.mem_univ _⟩

set_option linter.style.haveILetI false in
private theorem kineticSoftTimeAveragedEnergyPatchedGradientOutput {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (_hε : 0 < ε)
    (u : ℝ × GKEK.Phase d → ℝ)
    (G : ℕ → ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : ∀ n, MemLp (G n) 2
      ((volume.restrict (Ioo 0 ((n : ℝ) + 1))).prod (GKEK.gibbs U ε)) ∧
      GKEK.HasWeakMomentumGradientSpacetimeOn
        (Ioo 0 ((n : ℝ) + 1) ×ˢ (Set.univ : Set (GKEK.Phase d))) u (G n)) :
    ∃ Gsp : ℝ × GKEK.Phase d → GKEK.Pos d,
      GKEK.HasWeakMomentumGradientSpacetimeOn
        (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))) u Gsp ∧
      ∀ T, 0 < T → MemLp Gsp 2
        ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
  classical
  let Gsp := kineticSoftTimeAveragedEnergyPatchedGradient G
  let D : Set (ℝ × GKEK.Phase d) :=
    Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))
  have hDopen : IsOpen D := isOpen_Ioi.prod isOpen_univ
  letI instKineticSoftTimeAveragedEnergyGibbsSFinite :
      SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  have hGibbsAbs : GKEK.gibbs U ε ≪ (volume : Measure (GKEK.Phase d)) := by
    rw [GKEK.gibbs]
    exact withDensity_absolutelyContinuous volume _
  have hLocalU : GKEK.LocallyMemLpOn volume D u := by
    intro K hK hKD
    obtain ⟨n, hn⟩ := kineticSoftTimeAveragedEnergy_compactTimeBound K hK hKD
    have hWeak := (hG n).2
    have hn' : K ⊆ Ioo 0 ((n : ℝ) + 1) ×ˢ Set.univ := hn
    exact hWeak.2.2.1 K hK hn'
  have hLocalG : GKEK.LocallyMemLpOn volume D Gsp := by
    intro K hK hKD
    obtain ⟨n, hn⟩ := kineticSoftTimeAveragedEnergy_compactTimeBound K hK hKD
    have hEqStrip := kineticSoftTimeAveragedEnergy_patchEqStrip U ε u G hG (n + 1)
    have hEqStrip' : Gsp =ᵐ[volume.restrict
        (Ioo 0 ((n : ℝ) + 1) ×ˢ Set.univ)] G (n + 1) := by
      simpa [Gsp] using hEqStrip
    have hEqK : Gsp =ᵐ[volume.restrict K] G (n + 1) :=
      (Measure.absolutelyContinuous_of_le
        (Measure.restrict_mono_set volume hn)).ae_eq hEqStrip'
    have hnG : K ⊆ Ioo 0 (((n + 1 : ℕ) : ℝ) + 1) ×ˢ Set.univ := by
      intro z hz
      rcases hn hz with ⟨⟨ht0, ht⟩, hx⟩
      refine ⟨⟨ht0, ?_⟩, hx⟩
      have hnstep : (n : ℝ) + 1 < ((n + 1 : ℕ) : ℝ) + 1 := by
        norm_num [Nat.cast_add]
      exact lt_trans ht hnstep
    have hGlocal := ((hG (n + 1)).2).2.2.2.1 K hK hnG
    exact (memLp_congr_ae hEqK).mpr hGlocal
  have hGsm : AEStronglyMeasurable Gsp (volume.restrict D) := by
    change AEStronglyMeasurable Gsp
      (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))))
    rw [kineticSoftTimeAveragedEnergy_positiveTimeStripUnion]
    apply aestronglyMeasurable_iUnion_iff.mpr
    intro n
    have hEqStrip := kineticSoftTimeAveragedEnergy_patchEqStrip U ε u G hG (n + 1)
    have hEqStrip' : Gsp =ᵐ[volume.restrict
        (Set.Ioo (0 : ℝ) ((n : ℝ) + 1) ×ˢ Set.univ)] G (n + 1) := by
      simpa [Gsp] using hEqStrip
    have hGsmN := ((hG (n + 1)).2).2.1
    have hle : volume.restrict
        (Set.Ioo (0 : ℝ) ((n : ℝ) + 1) ×ˢ Set.univ) ≤
        volume.restrict
          (Set.Ioo (0 : ℝ) (((n + 1 : ℕ) : ℝ) + 1) ×ˢ Set.univ) :=
      Measure.restrict_mono_set (μ := (volume : Measure (ℝ × GKEK.Phase d))) (by
        rintro z ⟨⟨ht0, htn⟩, hx⟩
        have hnstep : (n : ℝ) + 1 < ((n + 1 : ℕ) : ℝ) + 1 := by
          norm_num [Nat.cast_add]
        exact ⟨⟨ht0, lt_trans htn hnstep⟩, hx⟩)
    have hGsmN' := hGsmN.mono_measure hle
    exact hGsmN'.congr hEqStrip'.symm
  have hIBP : ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ D → ∀ i,
      ∫ z in D, u z * GKEK.spacetimeMomentumPartial φ i z ∂volume =
        -∫ z in D, Gsp z i * φ z ∂volume := by
    intro φ hφ hφD i
    have hK : IsCompact (tsupport φ) := hφ.2
    obtain ⟨n, hn⟩ := kineticSoftTimeAveragedEnergy_compactTimeBound
      (tsupport φ) hK hφD
    let Dn : Set (ℝ × GKEK.Phase d) := Ioo 0 ((n : ℝ) + 1) ×ˢ Set.univ
    have hDnOpen : IsOpen Dn := by dsimp [Dn]; exact isOpen_Ioo.prod isOpen_univ
    have hDnSub : Dn ⊆ D := by
      rintro z ⟨⟨ht, _⟩, hx⟩
      exact ⟨ht, hx⟩
    let D2 : Set (ℝ × GKEK.Phase d) :=
      Ioo 0 (((n + 1 : ℕ) : ℝ) + 1) ×ˢ Set.univ
    have hD2Open : IsOpen D2 := by dsimp [D2]; exact isOpen_Ioo.prod isOpen_univ
    have hGWeak := kineticSoftTimeAveragedEnergy_restrictWeakGradient
      Dn D2 hDnOpen hD2Open
      (by
        rintro z ⟨⟨ht, hz⟩, hx⟩
        have hnstep : (n : ℝ) + 1 < ((n + 1 : ℕ) : ℝ) + 1 := by
          norm_num [Nat.cast_add]
        exact ⟨⟨ht, lt_trans hz hnstep⟩, hx⟩)
      u (G (n + 1)) (hG (n + 1)).2
    have hEqStrip := kineticSoftTimeAveragedEnergy_patchEqStrip U ε u G hG (n + 1)
    have hEqStrip' : Gsp =ᵐ[volume.restrict Dn] G (n + 1) := by
      simpa [Gsp, Dn] using hEqStrip
    have hGWeakPatch := kineticSoftTimeAveragedEnergy_weakGradientRepCongr
      Dn u Gsp (G (n + 1)) hEqStrip' hGWeak
    have hφDn : tsupport φ ⊆ Dn := hn
    have hleft :
        ∫ z in D, u z * GKEK.spacetimeMomentumPartial φ i z ∂volume =
          ∫ z in Dn, u z * GKEK.spacetimeMomentumPartial φ i z ∂volume := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hDopen.measurableSet hDnSub
      intro z hz
      have hzφ : z ∉ tsupport φ := fun hts => hz.2 (hφDn hts)
      simp [kineticSoftTimeAveragedEnergy_partialZeroOutside φ i z hzφ]
    have hright :
        ∫ z in D, Gsp z i * φ z ∂volume = ∫ z in Dn, Gsp z i * φ z ∂volume := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hDopen.measurableSet hDnSub
      intro z hz
      have hzφ : z ∉ tsupport φ := fun hts => hz.2 (hφDn hts)
      simp [image_eq_zero_of_notMem_tsupport hzφ]
    rw [hleft, hright]
    exact hGWeakPatch.2.2.2.2 φ hφ hφDn i
  have hWeak : GKEK.HasWeakMomentumGradientSpacetimeOn D u Gsp :=
    ⟨hDopen, hGsm, hLocalU, hLocalG, hIBP⟩
  refine ⟨Gsp, hWeak, ?_⟩
  intro T hT
  let n : ℕ := Nat.ceil T + 1
  have hTn : T < (n : ℝ) := by
    dsimp [n]
    exact lt_of_le_of_lt (Nat.le_ceil T)
      (by exact_mod_cast Nat.lt_succ_self (Nat.ceil T))
  have htimeSub : Ioo 0 T ⊆ Ioo 0 (n : ℝ) := by
    intro t ht
    exact ⟨(Set.mem_Ioo.mp ht).1, lt_trans (Set.mem_Ioo.mp ht).2 hTn⟩
  have hEqStrip := kineticSoftTimeAveragedEnergy_patchEqStrip U ε u G hG n
  have hEqProd : Gsp =ᵐ[(volume.restrict (Ioo 0 (n : ℝ))).prod volume] G n := by
    have hEqProd' := hEqStrip
    rw [← kineticSoftTimeAveragedEnergy_volumeProdRestrict (d := d) (Ioo 0 (n : ℝ))]
      at hEqProd'
    simpa [Gsp] using hEqProd'
  have htimeAbs : volume.restrict (Ioo 0 T) ≪ volume.restrict (Ioo 0 (n : ℝ)) :=
    Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set volume htimeSub)
  have hProdAbs := htimeAbs.prod hGibbsAbs
  have hEqGibbs : Gsp =ᵐ[(volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)] G n :=
    hProdAbs.ae_eq hEqProd
  have hprodLe :
      (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε) ≤
        (volume.restrict (Ioo 0 ((n : ℝ) + 1))).prod (GKEK.gibbs U ε) :=
      Measure.prod_mono (Measure.restrict_mono_set volume (by
      intro t ht
      have hTnplus : T < (n : ℝ) + 1 := by
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      exact ⟨(Set.mem_Ioo.mp ht).1, lt_trans (Set.mem_Ioo.mp ht).2 hTnplus⟩)) le_rfl
  exact (memLp_congr_ae hEqGibbs).mpr ((hG n).1.mono_measure hprodLe)

private theorem kineticSoftTimeAveragedEnergySpacetimeGradient {d : ℕ}
    (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (_hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (_hγ : 0 < γ) (hε : 0 < ε)
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (k : {r : ℝ // 0 < r})
    (u uStar : ℝ → GKEK.Phase d → ℝ)
    (hpen : IsKineticParabolicPenalty hd U hUlip _hU0 hUconf γ ε A B hAB k u uStar) :
    ∃ Gsp : ℝ × GKEK.Phase d → GKEK.Pos d,
      GKEK.HasWeakMomentumGradientSpacetimeOn
        (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)))
        (Function.uncurry u) Gsp ∧
      ∀ T, 0 < T → MemLp Gsp (2 : ℝ≥0∞)
        ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
  let f : GKEK.Phase d → ℝ := fun _ => 0
  let g : ℝ × GKEK.Phase d → ℝ := fun z =>
    k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2
  let κ : GKEK.Phase d → ℝ := fun x =>
    k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x
  have hsol : ∀ T, 0 < T →
      GKEK.IsKineticCauchySolution .forward U γ ε T f g κ u := by
    intro T hT
    exact (hpen.2.2 T hT).1
  obtain ⟨G, hG⟩ := kineticSoftTimeAveragedEnergy_stripGradients
    U γ ε f g κ u hsol
  exact kineticSoftTimeAveragedEnergyPatchedGradientOutput
    U ε hε (Function.uncurry u) G hG

set_option linter.style.haveILetI false in
private theorem kineticSoftTimeAveragedEnergyIntegrability {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (_hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε T : ℝ) (hε : 0 < ε) (_hT : 0 < T)
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (k : {r : ℝ // 0 < r}) (u : ℝ → GKEK.Phase d → ℝ)
    (hmon : ∀ t s, 0 < t → 0 < s → ∀ x,
      0 ≤ u t x ∧ u t x ≤ u (t + s) x ∧ u (t + s) x ≤ 1)
    (hstrip : GKEK.Internal.Cauchy.LionsFiniteStripOutput U γ ε T
      (fun _ => 0)
      (fun z => k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2)
      (fun x => k.1 * (interior A.1 ∪ interior B.1).indicator
        (fun _ => (1 : ℝ)) x) u)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hGmem : MemLp G (2 : ℝ≥0∞)
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))) :
    Integrable (fun z : ℝ × GKEK.Phase d => (u z.1 z.2) ^ 2)
        ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) ∧
      Integrable (fun z =>
        k.1 * (interior A.1 ∪ interior B.1).indicator
          (fun _ => (1 : ℝ)) z.2 * (u z.1 z.2) ^ 2)
        ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) ∧
      Integrable (fun z =>
        k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2 * u z.1 z.2)
        ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) ∧
      Integrable (fun z => ‖G z‖ ^ 2)
        ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
  classical
  let μ : Measure (ℝ × GKEK.Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  rcases hUconf with ⟨c, hc, C, hC, hconf⟩
  let hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U := ⟨c, C, hc, hC, hconf⟩
  letI instKineticSoftTimeAveragedEnergyGibbsFinite :
      IsFiniteMeasure (GKEK.gibbs U ε) :=
    GKEK.Internal.Cauchy.kineticCauchyEnergyGibbsFinite U ε hε hUlip hConf
  letI instKineticSoftTimeAveragedEnergyTimeFinite :
      IsFiniteMeasure (volume.restrict (Ioo 0 T)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top
  letI instKineticSoftTimeAveragedEnergyProductFinite : IsFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  rcases hstrip with ⟨_, _, hgraph, _, _, _, _⟩
  obtain ⟨_, hu₂, _, _⟩ := hgraph
  have hμEq : μ = (volume.prod (GKEK.gibbs U ε)).restrict
      (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    dsimp [μ]
    rw [Measure.restrict_prod_eq_prod_univ]
  have huBound : ∀ᵐ z ∂μ, ‖u z.1 z.2‖ ≤ 1 := by
    rw [hμEq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with z hz
    have hpos : 0 < z.1 := hz.1.1
    have hmono := hmon z.1 1 hpos (by norm_num) z.2
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    constructor
    · linarith [hmono.1]
    · exact hmono.2.1.trans hmono.2.2
  have huTop : MemLp (fun z : ℝ × GKEK.Phase d => u z.1 z.2)
      (⊤ : ℝ≥0∞) μ := MemLp.of_bound hu₂.aestronglyMeasurable 1 huBound
  have hAclosed : IsClosed A.1 := by
    obtain ⟨Ω, _, hAeq⟩ := A.2
    rw [hAeq]
    exact isClosed_closure
  have hAmeas : MeasurableSet A.1 := hAclosed.measurableSet
  have hgMeas : Measurable (fun z : ℝ × GKEK.Phase d =>
      k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2) := by
    exact (measurable_const.mul (measurable_const.indicator hAmeas)).comp measurable_snd
  have hgBound : ∀ z : ℝ × GKEK.Phase d,
      ‖k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2‖ ≤ k.1 := by
    intro z
    by_cases hz : z.2 ∈ A.1
    · simp [Set.indicator_of_mem hz, abs_of_nonneg k.2.le]
    · simp [Set.indicator_of_notMem hz, k.2.le]
  have hgTop : MemLp (fun z : ℝ × GKEK.Phase d =>
      k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2) (⊤ : ℝ≥0∞) μ :=
    MemLp.of_bound hgMeas.aestronglyMeasurable k.1 (ae_of_all _ hgBound)
  have hKmeas : MeasurableSet (interior A.1 ∪ interior B.1) :=
    isOpen_interior.measurableSet.union isOpen_interior.measurableSet
  have hκMeas : Measurable (fun z : ℝ × GKEK.Phase d =>
      k.1 * (interior A.1 ∪ interior B.1).indicator
        (fun _ => (1 : ℝ)) z.2) := by
    exact (measurable_const.mul (measurable_const.indicator hKmeas)).comp measurable_snd
  have hκBound : ∀ z : ℝ × GKEK.Phase d,
      ‖k.1 * (interior A.1 ∪ interior B.1).indicator
        (fun _ => (1 : ℝ)) z.2‖ ≤ k.1 := by
    intro z
    by_cases hz : z.2 ∈ interior A.1 ∪ interior B.1
    · simp [Set.indicator_of_mem hz, abs_of_nonneg k.2.le]
    · simp [Set.indicator_of_notMem hz, k.2.le]
  have hκTop : MemLp (fun z : ℝ × GKEK.Phase d =>
      k.1 * (interior A.1 ∪ interior B.1).indicator
        (fun _ => (1 : ℝ)) z.2) (⊤ : ℝ≥0∞) μ :=
    MemLp.of_bound hκMeas.aestronglyMeasurable k.1 (ae_of_all _ hκBound)
  have hUsq : Integrable (fun z : ℝ × GKEK.Phase d => (u z.1 z.2) ^ 2) μ := by
    simpa [μ, Function.uncurry, Real.norm_eq_abs] using
      hu₂.integrable_norm_rpow (by norm_num) (by norm_num)
  have hκuSqTop : MemLp (fun z : ℝ × GKEK.Phase d =>
      k.1 * (interior A.1 ∪ interior B.1).indicator
        (fun _ => (1 : ℝ)) z.2 * (u z.1 z.2) ^ 2) (⊤ : ℝ≥0∞) μ := by
    have huSqTop : MemLp (fun z : ℝ × GKEK.Phase d => (u z.1 z.2) ^ 2)
        (⊤ : ℝ≥0∞) μ := by
      have hmul := MemLp.mul (p := (⊤ : ℝ≥0∞)) (q := (⊤ : ℝ≥0∞))
        (r := (⊤ : ℝ≥0∞)) huTop huTop
      have heq : (fun z : ℝ × GKEK.Phase d => (u z.1 z.2) ^ 2) =
          fun z => u z.1 z.2 * u z.1 z.2 := by
        funext z
        ring
      rw [heq]
      exact hmul
    exact MemLp.mul (p := (⊤ : ℝ≥0∞)) (q := (⊤ : ℝ≥0∞))
      (r := (⊤ : ℝ≥0∞)) hκTop huSqTop
  have hguTop : MemLp (fun z : ℝ × GKEK.Phase d =>
      k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2 * u z.1 z.2)
      (⊤ : ℝ≥0∞) μ :=
    MemLp.mul (p := (⊤ : ℝ≥0∞)) (q := (⊤ : ℝ≥0∞))
      (r := (⊤ : ℝ≥0∞)) hgTop huTop
  have hκuSq : Integrable (fun z : ℝ × GKEK.Phase d =>
      k.1 * (interior A.1 ∪ interior B.1).indicator
        (fun _ => (1 : ℝ)) z.2 * (u z.1 z.2) ^ 2) μ :=
    memLp_one_iff_integrable.mp (hκuSqTop.mono_exponent (by norm_num))
  have hgu : Integrable (fun z : ℝ × GKEK.Phase d =>
      k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2 * u z.1 z.2) μ :=
    memLp_one_iff_integrable.mp (hguTop.mono_exponent (by norm_num))
  have hGsq : Integrable (fun z : ℝ × GKEK.Phase d => ‖G z‖ ^ 2) μ := by
    simpa [μ, Real.norm_eq_abs] using hGmem.integrable_norm_rpow (by norm_num) (by norm_num)
  exact ⟨hUsq, hκuSq, hgu, hGsq⟩

private theorem kineticSoftTimeAveragedEnergyPrefixSplit
    (T : ℝ) (hT : 0 < T) (f : ℝ → ℝ)
    (hf : Integrable f (volume.restrict (Ioo 0 (T + 1)))) :
    (∫ s in Ioo 0 (T + 1), f s ∂volume) =
      (∫ s in Ioo 0 T, f s ∂volume) +
        (∫ s in Ioo T (T + 1), f s ∂volume) := by
  have h0T : Ioo 0 T ⊆ Ioo 0 (T + 1) := by
    intro s hs
    exact ⟨hs.1, by linarith [hs.2]⟩
  have hTplus : T ≤ T + 1 := by linarith
  have h0Tplus : 0 ≤ T + 1 := by linarith
  have hleft : Integrable f (volume.restrict (Ioo 0 T)) :=
    hf.mono_measure (Measure.restrict_mono_set volume h0T)
  have hrightSet : Ioo T (T + 1) ⊆ Ioo 0 (T + 1) := by
    intro s hs
    exact ⟨lt_trans hT hs.1, hs.2⟩
  have hright : Integrable f (volume.restrict (Ioo T (T + 1))) :=
    hf.mono_measure (Measure.restrict_mono_set volume hrightSet)
  have hleftI : IntervalIntegrable f volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
    exact hleft
  have hrightI : IntervalIntegrable f volume T (T + 1) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hTplus]
    exact hright
  have hfullI : IntervalIntegrable f volume 0 (T + 1) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h0Tplus]
    exact hf
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hleftI hrightI
  have hleftSet : (∫ s in Ioo 0 T, f s ∂volume) = ∫ s in 0..T, f s ∂volume := by
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
  have hrightSet : (∫ s in Ioo T (T + 1), f s ∂volume) =
      ∫ s in T..(T + 1), f s ∂volume := by
    rw [intervalIntegral.integral_of_le hTplus, integral_Ioc_eq_integral_Ioo]
  have hfullSet : (∫ s in Ioo 0 (T + 1), f s ∂volume) =
      ∫ s in 0..(T + 1), f s ∂volume := by
    rw [intervalIntegral.integral_of_le h0Tplus, integral_Ioc_eq_integral_Ioo]
  rw [hleftSet, hrightSet, hfullSet]
  exact hsplit.symm

set_option linter.style.haveILetI false in
private theorem kineticSoftTimeAveragedEnergySourceWindowBound {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (ε T : ℝ) (hε : 0 < ε) (hT : 0 < T)
    (A : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (k : {r : ℝ // 0 < r}) (u : ℝ → GKEK.Phase d → ℝ)
    (hmon : ∀ t s, 0 < t → 0 < s → ∀ x,
      0 ≤ u t x ∧ u t x ≤ u (t + s) x ∧ u (t + s) x ≤ 1)
    (hsource : Integrable
      (fun z : ℝ × GKEK.Phase d =>
        k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2 * u z.1 z.2)
      ((volume.restrict (Ioo 0 (T + 1))).prod (GKEK.gibbs U ε))) :
    (∫ s in Ioo T (T + 1),
      ∫ x, k.1 * A.1.indicator (fun _ => (1 : ℝ)) x * u s x
        ∂GKEK.gibbs U ε ∂volume) ≤
      k.1 * ENNReal.toReal (GKEK.gibbs U ε A.1) := by
  classical
  let μ : Measure (GKEK.Phase d) := GKEK.gibbs U ε
  let μT : Measure ℝ := volume.restrict (Ioo T (T + 1))
  let μprod : Measure (ℝ × GKEK.Phase d) := μT.prod μ
  let b : ℝ × GKEK.Phase d → ℝ := fun z =>
    k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2
  rcases hUconf with ⟨c, hc, C, hC, hconf⟩
  let hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U := ⟨c, C, hc, hC, hconf⟩
  letI instKineticSoftTimeAveragedEnergyWindowGibbsFinite : IsFiniteMeasure μ :=
    GKEK.Internal.Cauchy.kineticCauchyEnergyGibbsFinite U ε hε hUlip hConf
  letI instKineticSoftTimeAveragedEnergyWindowTimeFinite : IsFiniteMeasure μT := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top
  letI instKineticSoftTimeAveragedEnergyWindowProductFinite : IsFiniteMeasure μprod := by
    dsimp [μprod]
    infer_instance
  have hAclosed : IsClosed A.1 := by
    obtain ⟨Ω, _, hA⟩ := A.2
    rw [hA]
    exact isClosed_closure
  have hAmeas : MeasurableSet A.1 := hAclosed.measurableSet
  have hbMeas : Measurable b := by
    dsimp [b]
    exact (measurable_const.mul (measurable_const.indicator hAmeas)).comp measurable_snd
  have hbBound : ∀ z, ‖b z‖ ≤ k.1 := by
    intro z
    by_cases hz : z.2 ∈ A.1
    · simp [b, Set.indicator_of_mem hz, abs_of_nonneg k.2.le]
    · simp [b, Set.indicator_of_notMem hz, k.2.le]
  have hbMem : MemLp b 1 μprod :=
    MemLp.of_bound hbMeas.aestronglyMeasurable k.1 (ae_of_all _ hbBound)
  have hbInt : Integrable b μprod := memLp_one_iff_integrable.mp hbMem
  have hwindowSub : Ioo T (T + 1) ⊆ Ioo 0 (T + 1) := by
    intro t ht
    exact ⟨lt_trans hT ht.1, ht.2⟩
  have hsourceWindow : Integrable
      (fun z : ℝ × GKEK.Phase d =>
        k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2 * u z.1 z.2) μprod := by
    have hle : μprod ≤
        (volume.restrict (Ioo 0 (T + 1))).prod μ := by
      dsimp [μprod, μT, μ]
      exact Measure.prod_mono
        (Measure.restrict_mono_set volume hwindowSub) le_rfl
    exact hsource.mono_measure hle
  have hpoint : ∀ᵐ z ∂μprod,
      k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2 * u z.1 z.2 ≤ b z := by
    have hμprodEq : μprod =
        (volume.prod μ).restrict (Ioo T (T + 1) ×ˢ Set.univ) := by
      dsimp [μprod, μT]
      rw [Measure.restrict_prod_eq_prod_univ]
    rw [hμprodEq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with z hz
    have hmonz := hmon z.1 1 (lt_trans hT hz.1.1) (by norm_num) z.2
    by_cases hzA : z.2 ∈ A.1
    · have huupper : u z.1 z.2 ≤ 1 := hmonz.2.1.trans hmonz.2.2
      simpa [b, Set.indicator_of_mem hzA] using
        (mul_le_mul_of_nonneg_left huupper k.2.le)
    · simp [b, Set.indicator_of_notMem hzA]
  have hprodle := integral_mono_ae hsourceWindow hbInt hpoint
  have hsourceProd :
      (∫ s in Ioo T (T + 1),
        ∫ x, k.1 * A.1.indicator (fun _ => (1 : ℝ)) x * u s x
          ∂μ ∂volume) =
      ∫ z, k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2 * u z.1 z.2 ∂μprod := by
    simpa [μ, μT, μprod] using
      (integral_prod
        (fun z : ℝ × GKEK.Phase d =>
          k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2 * u z.1 z.2)
        hsourceWindow).symm
  have hbProd :
      (∫ z, b z ∂μprod) = k.1 * ENNReal.toReal (μ A.1) := by
    rw [integral_prod b hbInt]
    have hinner : ∀ t : ℝ,
        (∫ x, b (t, x) ∂μ) = k.1 * ENNReal.toReal (μ A.1) := by
      intro t
      have hset :
          (∫ x, A.1.indicator (fun _ => (1 : ℝ)) x ∂μ) = ENNReal.toReal (μ A.1) := by
        calc
          (∫ x, A.1.indicator (fun _ => (1 : ℝ)) x ∂μ) = μ.real A.1 :=
            integral_indicator_one hAmeas
          _ = ENNReal.toReal (μ A.1) := rfl
      simp [b, integral_const_mul, hset]
    rw [show (fun t : ℝ => ∫ x, b (t, x) ∂μ) =
      fun _ => k.1 * ENNReal.toReal (μ A.1) from funext hinner]
    simp [μT, integral_const]
  calc
    (∫ s in Ioo T (T + 1),
      ∫ x, k.1 * A.1.indicator (fun _ => (1 : ℝ)) x * u s x
        ∂GKEK.gibbs U ε ∂volume) =
        ∫ z, k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2 * u z.1 z.2 ∂μprod := by
      simpa [μ] using hsourceProd
    _ ≤ ∫ z, b z ∂μprod := hprodle
    _ = k.1 * ENNReal.toReal (GKEK.gibbs U ε A.1) := by
      simpa [μ] using hbProd

set_option linter.style.haveILetI false in
private theorem kineticSoftTimeAveragedEnergyUnitWindowBound {d : ℕ}
    (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (k : {r : ℝ // 0 < r})
    (u uStar : ℝ → GKEK.Phase d → ℝ)
    (hpen : IsKineticParabolicPenalty hd U hUlip hU0 hUconf γ ε A B hAB k u uStar)
    (hmon : ∀ t s, 0 < t → 0 < s → ∀ x,
      0 ≤ u t x ∧ u t x ≤ u (t + s) x ∧ u (t + s) x ≤ 1)
    (Gsp : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hGweak : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (Function.uncurry u) Gsp)
    (hGmem : ∀ T, 0 < T → MemLp Gsp (2 : ℝ≥0∞)
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))) :
    ∀ T, 0 < T →
      (∫ t in Icc T (T+1),
        GKEK.kineticEnergy U γ ε (fun x => Gsp (t,x)) ∂volume) ≤
        k.1 * ENNReal.toReal (GKEK.gibbs U ε A.1) := by
  intro T hT
  classical
  let T' : ℝ := T + 1
  have hT' : 0 < T' := by dsimp [T']; linarith
  have hTT' : T ≤ T' := by dsimp [T']; linarith
  let f : GKEK.Phase d → ℝ := fun _ => 0
  let g : ℝ × GKEK.Phase d → ℝ := fun z =>
    k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2
  let κ : GKEK.Phase d → ℝ := fun x =>
    k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x
  letI instKineticSoftTimeAveragedEnergyGibbsSFinite :
      SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  have hstrip := kineticSoftPenaltyLionsFiniteStripOutput
    hd U hUlip hU0 hUconf γ ε T' hγ hε hT' A B hAB k u uStar hpen
  have hGmem' := hGmem T' hT'
  let D' : Set (ℝ × GKEK.Phase d) :=
    Ioo 0 T' ×ˢ (Set.univ : Set (GKEK.Phase d))
  have hD'open : IsOpen D' := by dsimp [D']; exact isOpen_Ioo.prod isOpen_univ
  have hDsub : D' ⊆ Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)) := by
    rintro z ⟨⟨hz, _⟩, hx⟩
    exact ⟨hz, hx⟩
  have hGweak' := kineticSoftTimeAveragedEnergy_restrictWeakGradient
    D' (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)))
    hD'open (isOpen_Ioi.prod isOpen_univ) hDsub (Function.uncurry u) Gsp hGweak
  have hInts := kineticSoftTimeAveragedEnergyIntegrability
    U hUlip hU0 hUconf γ ε T' hε hT' A B k u hmon hstrip Gsp hGmem'
  have hDtime : Integrable
      (fun s => γ * ε * (∫ x, ‖Gsp (s,x)‖ ^ 2 ∂GKEK.gibbs U ε) +
        ∫ x, κ x * (u s x) ^ 2 ∂GKEK.gibbs U ε)
      (volume.restrict (Ioo 0 T')) := by
    have hGtime : Integrable
        (fun s => ∫ x, ‖Gsp (s,x)‖ ^ 2 ∂GKEK.gibbs U ε)
        (volume.restrict (Ioo 0 T')) := by
      simpa [Function.uncurry] using hInts.2.2.2.integral_prod_left
    have hκtime : Integrable
        (fun s => ∫ x, κ x * (u s x) ^ 2 ∂GKEK.gibbs U ε)
        (volume.restrict (Ioo 0 T')) := by
      simpa [Function.uncurry, κ] using hInts.2.1.integral_prod_left
    exact (hGtime.const_mul (γ * ε)).add hκtime
  have hStime : Integrable
      (fun s => ∫ x, g (s,x) * u s x ∂GKEK.gibbs U ε)
      (volume.restrict (Ioo 0 T')) := by
    simpa [Function.uncurry, g] using hInts.2.2.1.integral_prod_left
  let D : ℝ → ℝ := fun s =>
    γ * ε * (∫ x, ‖Gsp (s,x)‖ ^ 2 ∂GKEK.gibbs U ε) +
      ∫ x, κ x * (u s x) ^ 2 ∂GKEK.gibbs U ε
  let S : ℝ → ℝ := fun s => ∫ x, g (s,x) * u s x ∂GKEK.gibbs U ε
  have hDsplit := kineticSoftTimeAveragedEnergyPrefixSplit T hT D (by
    simpa [D] using hDtime)
  have hSsplit := kineticSoftTimeAveragedEnergyPrefixSplit T hT S (by
    simpa [S] using hStime)
  rcases hUconf with ⟨c, hc, C, hC, hconf⟩
  let hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U := ⟨c, C, hc, hC, hconf⟩
  have hdata : GKEK.IsBoundedKineticCauchyData T' f g κ :=
    ((hpen.2.2 T' hT').1).data.2
  have henergy := GKEK.Internal.Cauchy.kineticCauchyEnergy
    hd U γ ε T' hγ hε hT' hUlip hU0 hConf f g κ u hdata hstrip
    Gsp hGmem' hGweak'
  let E : ℝ → ℝ := fun t =>
    (1 / 2) * ∫ x, (u t x) ^ 2 ∂GKEK.gibbs U ε
  have hEqEnd :
      E T' + (∫ s in Ioo 0 T', D s ∂volume) =
        ∫ s in Ioo 0 T', S s ∂volume := by
    have h := henergy T' ⟨le_of_lt hT', le_rfl⟩
    simpa [E, D, S, f, g, κ, mul_assoc] using h
  have hEqT :
      E T + (∫ s in Ioo 0 T, D s ∂volume) =
        ∫ s in Ioo 0 T, S s ∂volume := by
    have h := henergy T ⟨le_of_lt hT, hTT'⟩
    simpa [E, D, S, f, g, κ, mul_assoc] using h
  rw [hDsplit, hSsplit] at hEqEnd
  have hbalance :
      (E T' - E T) + (∫ s in Ioo T T', D s ∂volume) =
        ∫ s in Ioo T T', S s ∂volume := by
    dsimp [T'] at hEqEnd hEqT ⊢
    linarith
  have hsource := kineticSoftTimeAveragedEnergySourceWindowBound
    U hUlip ⟨c, hc, C, hC, hconf⟩ ε T hε hT A k u hmon (by
      simpa [g, Function.uncurry, T'] using hInts.2.2.1)
  have hEIncrease : E T ≤ E T' := by
    have hcont := hstrip.2.2.2.1
    have hmemT := hcont.1 T ⟨le_of_lt hT, hTT'⟩
    have hmemT' := hcont.1 T' ⟨le_of_lt hT', le_rfl⟩
    have hsqT : Integrable (fun x => (u T x) ^ 2) (GKEK.gibbs U ε) := by
      simpa [Real.norm_eq_abs] using
        hmemT.integrable_norm_rpow (by norm_num) (by norm_num)
    have hsqT' : Integrable (fun x => (u T' x) ^ 2) (GKEK.gibbs U ε) := by
      simpa [Real.norm_eq_abs] using
        hmemT'.integrable_norm_rpow (by norm_num) (by norm_num)
    have hsqPoint : ∀ x, (u T x) ^ 2 ≤ (u T' x) ^ 2 := by
      intro x
      have hmx := hmon T 1 hT (by norm_num) x
      have hupper : u T x ≤ u T' x := by
        dsimp [T']
        exact hmx.2.1
      have hnonneg : 0 ≤ u T x := hmx.1
      have hmx' := hmon (T + 1) 1 (by linarith) (by norm_num) x
      have hnonneg' : 0 ≤ u T' x := by
        simpa [T'] using hmx'.1
      nlinarith
    have hsqInt := integral_mono hsqT hsqT' hsqPoint
    dsimp [E]
    nlinarith [hsqInt]
  have hAbsNonneg :
      0 ≤ ∫ s in Ioo T T', ∫ x, κ x * (u s x) ^ 2
        ∂GKEK.gibbs U ε ∂volume := by
    apply setIntegral_nonneg_of_ae_restrict
    exact Filter.Eventually.of_forall fun s =>
      integral_nonneg fun x => mul_nonneg
        (mul_nonneg k.2.le (by
          by_cases hx : x ∈ interior A.1 ∪ interior B.1 <;>
            simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]))
        (sq_nonneg (u s x))
  have hDwindow :
      (∫ s in Ioo T T', D s ∂volume) =
        (∫ s in Ioo T T',
          γ * ε * (∫ x, ‖Gsp (s,x)‖ ^ 2 ∂GKEK.gibbs U ε) ∂volume) +
        (∫ s in Ioo T T',
          ∫ x, κ x * (u s x) ^ 2 ∂GKEK.gibbs U ε ∂volume) := by
    have hGwindow : Integrable
        (fun s => γ * ε * (∫ x, ‖Gsp (s,x)‖ ^ 2 ∂GKEK.gibbs U ε))
        (volume.restrict (Ioo T T')) :=
      (by
        have hsub : Ioo T T' ⊆ Ioo 0 T' := by
          intro s hs
          exact ⟨lt_trans hT hs.1, hs.2⟩
        exact (by
          have hGtime : Integrable
              (fun s => ∫ x, ‖Gsp (s,x)‖ ^ 2 ∂GKEK.gibbs U ε)
              (volume.restrict (Ioo 0 T')) := by
            simpa [Function.uncurry] using hInts.2.2.2.integral_prod_left
          exact (hGtime.const_mul (γ * ε)).mono_measure
            (Measure.restrict_mono_set volume hsub)))
    have hκwindow : Integrable
        (fun s => ∫ x, κ x * (u s x) ^ 2 ∂GKEK.gibbs U ε)
        (volume.restrict (Ioo T T')) := by
      have hsub : Ioo T T' ⊆ Ioo 0 T' := by
        intro s hs
        exact ⟨lt_trans hT hs.1, hs.2⟩
      have hκtime : Integrable
          (fun s => ∫ x, κ x * (u s x) ^ 2 ∂GKEK.gibbs U ε)
          (volume.restrict (Ioo 0 T')) := by
        simpa [Function.uncurry, κ] using hInts.2.1.integral_prod_left
      exact hκtime.mono_measure (Measure.restrict_mono_set volume hsub)
    simp only [D]
    exact integral_add hGwindow hκwindow
  have hkinetic :
      (∫ t in Icc T T',
        GKEK.kineticEnergy U γ ε (fun x => Gsp (t,x)) ∂volume) =
      ∫ s in Ioo T T',
        γ * ε * (∫ x, ‖Gsp (s,x)‖ ^ 2 ∂GKEK.gibbs U ε) ∂volume := by
    rw [integral_Icc_eq_integral_Ioo]
    simp [GKEK.kineticEnergy]
  calc
    (∫ t in Icc T (T+1),
      GKEK.kineticEnergy U γ ε (fun x => Gsp (t,x)) ∂volume) =
        (∫ s in Ioo T T',
          γ * ε * (∫ x, ‖Gsp (s,x)‖ ^ 2 ∂GKEK.gibbs U ε) ∂volume) := by
      simpa [T'] using hkinetic
    _ ≤ ∫ s in Ioo T T', D s ∂volume := by
      rw [hDwindow]
      linarith [hAbsNonneg]
    _ ≤ ∫ s in Ioo T T', S s ∂volume := by
      linarith [hbalance, hEIncrease]
    _ ≤ k.1 * ENNReal.toReal (GKEK.gibbs U ε A.1) := by
      simpa [T', S, g] using hsource

set_option linter.style.haveILetI false in
private theorem kineticSoftTimeAveragedEnergyAverageLp {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ν : Measure (GKEK.Phase d)) [SFinite ν]
    (T c a b : ℝ) (hca : c ≤ a) (hab : a < b) (hb : b ≤ T)
    (G : ℝ × GKEK.Phase d → E)
    (hG : MemLp G (2 : ℝ≥0∞) ((volume.restrict (Ioo c T)).prod ν)) :
    ∃ H : GKEK.Phase d → E,
      MemLp H (2 : ℝ≥0∞) ν ∧
      H =ᵐ[ν] (fun x => ∫ t in Icc a b, G (t, x) ∂volume) ∧
      (∫ x, ‖H x‖ ^ 2 ∂ν) ≤
        (b - a) * (∫ t in Icc a b, ∫ x, ‖G (t, x)‖ ^ 2 ∂ν ∂volume) := by
  let μt : Measure ℝ := volume.restrict (Ioo a b)
  have habs : Ioo a b ⊆ Ioo c T := by
    intro t ht
    exact ⟨lt_of_le_of_lt hca ht.1, lt_of_lt_of_le ht.2 hb⟩
  have hμle : μt ≤ volume.restrict (Ioo c T) :=
    Measure.restrict_mono_set volume habs
  have hprodle : μt.prod ν ≤ (volume.restrict (Ioo c T)).prod ν :=
    Measure.prod_mono hμle le_rfl
  have hGsm : AEStronglyMeasurable G (μt.prod ν) :=
    hG.aestronglyMeasurable.mono_measure hprodle
  have hGsq0 : Integrable (fun z => ‖G z‖ ^ 2)
      ((volume.restrict (Ioo c T)).prod ν) := by
    simpa using hG.integrable_norm_rpow (by norm_num) (by norm_num)
  have hGsq : Integrable (fun z => ‖G z‖ ^ 2) (μt.prod ν) :=
    hGsq0.mono_measure hprodle
  let H : GKEK.Phase d → E := fun x => ∫ t, G (t, x) ∂μt
  have hHsm : AEStronglyMeasurable H ν := by
    simpa [H] using hGsm.prod_swap.integral_prod_right'
  have hHsqMajor : Integrable (fun x => ∫ t, ‖G (t, x)‖ ^ 2 ∂μt) ν :=
    hGsq.swap.integral_prod_left
  have hsections : ∀ᵐ x ∂ν,
      AEStronglyMeasurable (fun t => G (t, x)) μt ∧
      Integrable (fun t => ‖G (t, x)‖ ^ 2) μt := by
    filter_upwards [hGsm.prod_swap.prodMk_left, hGsq.prod_left_ae] with x hx1 hx2
    exact ⟨hx1, hx2⟩
  have hpoint : ∀ᵐ x ∂ν,
      ‖H x‖ ^ 2 ≤ (b - a) * ∫ t, ‖G (t, x)‖ ^ 2 ∂μt := by
    filter_upwards [hsections] with x hx
    let _instKineticSoftTimeAveragedEnergySectionTimeFinite : IsFiniteMeasure μt :=
      ⟨by simp [μt]⟩
    have hsec : MemLp (fun t => G (t, x)) (2 : ℝ≥0∞) μt :=
      (memLp_two_iff_integrable_sq_norm hx.1).2 hx.2
    have hsecInt : Integrable (fun t => G (t, x)) μt :=
      hsec.integrable (by norm_num)
    have hnorm_le : ‖∫ t, G (t, x) ∂μt‖ ≤ ∫ t, ‖G (t, x)‖ ∂μt :=
      norm_integral_le_integral_norm _
    have hcs : ∫ t, ‖G (t, x)‖ * 1 ∂μt ≤
        (∫ t, ‖G (t, x)‖ ^ (2 : ℝ) ∂μt) ^ (1 / 2 : ℝ) *
          (∫ t, (1 : ℝ) ^ (2 : ℝ) ∂μt) ^ (1 / 2 : ℝ) := by
      apply integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2) (by
        rw [Real.holderConjugate_iff]
        norm_num)
      · exact ae_of_all _ (fun _ => norm_nonneg _)
      · exact ae_of_all _ (fun _ => zero_le_one)
      · simpa using hsec.norm
      · exact memLp_const (1 : ℝ)
    have hI_nonneg : 0 ≤ ∫ t, ‖G (t, x)‖ ^ 2 ∂μt :=
      integral_nonneg (fun _ => sq_nonneg _)
    have hmeasure : μt.real Set.univ = b - a := by
      simp [μt, hab.le]
    have hL : ∫ t, (1 : ℝ) ^ 2 ∂μt = b - a := by
      simp [hmeasure]
    have hL_nonneg : 0 ≤ b - a := le_of_lt (sub_pos.mpr hab)
    have hcs' : (∫ t, ‖G (t, x)‖ ∂μt) ≤
        (∫ t, ‖G (t, x)‖ ^ 2 ∂μt) ^ (1 / 2 : ℝ) *
          (b - a) ^ (1 / 2 : ℝ) := by
      simpa [integral_mul_const, Real.rpow_natCast, hmeasure] using hcs
    calc
      ‖H x‖ ^ 2 ≤
          ((∫ t, ‖G (t, x)‖ ^ 2 ∂μt) ^ (1 / 2 : ℝ) *
            (b - a) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
        exact hnorm_le.trans hcs'
      _ = (b - a) * ∫ t, ‖G (t, x)‖ ^ 2 ∂μt := by
        rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hI_nonneg,
          ← Real.sqrt_eq_rpow, Real.sq_sqrt hL_nonneg]
        ring
  have hMajor : Integrable
      (fun x => (b - a) * ∫ t, ‖G (t, x)‖ ^ 2 ∂μt) ν :=
    hHsqMajor.const_mul (b - a)
  have hHsqMeas : AEStronglyMeasurable (fun x => ‖H x‖ ^ 2) ν :=
    (hHsm.norm.aemeasurable.pow_const (2 : ℕ)).aestronglyMeasurable
  have hHsq : Integrable (fun x => ‖H x‖ ^ 2) ν :=
    hMajor.mono' hHsqMeas <| hpoint.mono fun x hx => by
      have hR : 0 ≤ (b - a) * ∫ t, ‖G (t, x)‖ ^ 2 ∂μt :=
        mul_nonneg (sub_nonneg.mpr hab.le) (integral_nonneg (fun _ => sq_nonneg _))
      simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖H x‖)),
        abs_of_nonneg hR] using hx
  have hFubini :
      (∫ x, ∫ t, ‖G (t, x)‖ ^ 2 ∂μt ∂ν) =
        ∫ t, ∫ x, ‖G (t, x)‖ ^ 2 ∂ν ∂μt := by
    calc
      _ = ∫ z, ‖G z‖ ^ 2 ∂(μt.prod ν) := (integral_prod_symm _ hGsq).symm
      _ = _ := integral_prod _ hGsq
  have hbound : (∫ x, ‖H x‖ ^ 2 ∂ν) ≤
      (b - a) * (∫ t, ∫ x, ‖G (t, x)‖ ^ 2 ∂ν ∂μt) := by
    calc
      (∫ x, ‖H x‖ ^ 2 ∂ν) ≤
          ∫ x, (b - a) * ∫ t, ‖G (t, x)‖ ^ 2 ∂μt ∂ν :=
        integral_mono_ae hHsq hMajor hpoint
      _ = (b - a) * ∫ x, ∫ t, ‖G (t, x)‖ ^ 2 ∂μt ∂ν :=
        integral_const_mul _ _
      _ = _ := congrArg ((b - a) * ·) hFubini
  have hEq : H =ᵐ[ν] (fun x => ∫ t in Icc a b, G (t, x) ∂volume) := by
    filter_upwards [] with x
    simp [H, μt, integral_Icc_eq_integral_Ioo]
  refine ⟨H, (memLp_two_iff_integrable_sq_norm hHsm).2 hHsq, hEq, ?_⟩
  simpa [μt, integral_Icc_eq_integral_Ioo] using hbound

set_option linter.style.haveILetI false in
private theorem kineticSoftTimeAveragedEnergyAverageL2Limit {d : ℕ}
    (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (k : {r : ℝ // 0 < r})
    (u uStar : ℝ → GKEK.Phase d → ℝ) (h : GKEK.Phase d → ℝ)
    (hpen : IsKineticParabolicPenalty hd U hUlip hU0 hUconf γ ε A B hAB k u uStar)
    (hcont : ContinuousOn (Function.uncurry u)
      (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))))
    (hL2 : Tendsto
      (fun t => ∫ x, (u t x - h x) ^ 2 ∂GKEK.gibbs U ε)
      atTop (𝓝 0))
    (hmem : MemLp h (2 : ℝ≥0∞) (GKEK.gibbs U ε)) :
    Tendsto
      (fun T => ∫ x,
        ((∫ t in Icc T (T+1), u t x ∂volume) - h x) ^ 2
          ∂GKEK.gibbs U ε)
      atTop (𝓝 0) := by
  classical
  let μ : Measure (GKEK.Phase d) := GKEK.gibbs U ε
  let q : ℝ → ℝ := fun t => ∫ x, (u t x - h x) ^ 2 ∂μ
  have hμSFinite : SFinite μ := by
    dsimp [μ, GKEK.gibbs]
    infer_instance
  have hqnonneg : ∀ t, 0 ≤ q t := fun t => integral_nonneg fun x => sq_nonneg _
  have hlimit : ∀ δ, 0 < δ → ∀ᶠ t in atTop, q t < δ := by
    intro δ hδ
    exact (tendsto_order.1 (by simpa [q, μ] using hL2)).2 δ hδ
  refine Metric.tendsto_atTop.2 ?_
  intro δ hδ
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlimit (δ / 2) (by positivity))
  refine ⟨max N 1, ?_⟩
  intro T hT
  have hTpos : 0 < T := by
    have hT1 : max N 1 ≤ T := hT
    linarith [le_max_right N 1]
  have hT' : 0 < T + 1 := by linarith
  have hstrip := kineticSoftPenaltyLionsFiniteStripOutput
    hd U hUlip hU0 hUconf γ ε (T+1) hγ hε hT' A B hAB k u uStar hpen
  rcases hstrip with ⟨_, _, hgraph, _, _, _, _⟩
  obtain ⟨_, hu₂, _, _⟩ := hgraph
  let μT : Measure ℝ := volume.restrict (Ioo 0 (T+1))
  let μprod : Measure (ℝ × GKEK.Phase d) := μT.prod μ
  let w : ℝ × GKEK.Phase d → ℝ := fun z => Function.uncurry u z - h z.2
  have hmemprod : MemLp (fun z : ℝ × GKEK.Phase d => h z.2)
      (2 : ℝ≥0∞) μprod := by
    letI instKineticSoftTimeAveragedEnergyTimeSFinite : SFinite μT := by
      infer_instance
    simpa [μprod, μT, μ] using hmem.comp_snd μT
  have hw : MemLp w (2 : ℝ≥0∞) μprod := by
    have hu : MemLp (Function.uncurry u)
        (2 : ℝ≥0∞) μprod := by
      simpa [μprod, μT, μ] using hu₂
    exact hu.sub hmemprod
  have hwSq : Integrable (fun z : ℝ × GKEK.Phase d => ‖w z‖ ^ 2) μprod := by
    simpa [Real.norm_eq_abs] using hw.integrable_norm_rpow (by norm_num) (by norm_num)
  have hqTime : Integrable (fun t => ∫ x, (u t x - h x) ^ 2 ∂μ) μT := by
    simpa [w, μT, μ, Function.uncurry, Real.norm_eq_abs] using hwSq.integral_prod_left
  have hAvg := kineticSoftTimeAveragedEnergyAverageLp
    μ (T+1) 0 T (T+1) (by linarith) (by linarith) le_rfl w
    (by simpa [w, μprod, μT, μ, Function.uncurry] using hw)
  obtain ⟨H, hH, hHeq, hHbound⟩ := hAvg
  have hsectionInt (x : GKEK.Phase d) :
      Integrable (fun t => u t x) (volume.restrict (Icc T (T+1))) := by
    have hline : ContinuousOn (fun t => u t x) (Icc T (T+1)) := by
      have hmap : ContinuousOn (fun t : ℝ => (t, x)) (Icc T (T+1)) :=
        (continuous_id.prodMk continuous_const).continuousOn
      have hmaps : MapsTo (fun t : ℝ => (t, x)) (Icc T (T+1))
          (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
        intro t ht
        exact ⟨lt_of_lt_of_le hTpos ht.1, Set.mem_univ _⟩
      convert hcont.comp hmap hmaps using 1
      ext t
      rfl
    exact hline.integrableOn_compact isCompact_Icc
  have havgEq (x : GKEK.Phase d) :
      (∫ t in Icc T (T+1), w (t,x) ∂volume) =
        (∫ t in Icc T (T+1), u t x ∂volume) - h x := by
    have hconst : Integrable (fun _ : ℝ => h x) (volume.restrict (Icc T (T+1))) :=
      integrable_const _
    rw [show (fun t : ℝ => w (t,x)) = fun t => u t x - h x by rfl]
    rw [integral_sub (hsectionInt x) hconst]
    simp [integral_const]
  have hHeqTarget : H =ᵐ[μ] (fun x =>
      (∫ t in Icc T (T+1), u t x ∂volume) - h x) := by
    filter_upwards [hHeq] with x hx
    calc
      H x = ∫ t in Icc T (T+1), w (t,x) ∂volume := hx
      _ = (∫ t in Icc T (T+1), u t x ∂volume) - h x := havgEq x
  have hsqEq :
      (fun x => ‖H x‖ ^ 2) =ᵐ[μ]
        (fun x => ((∫ t in Icc T (T+1), u t x ∂volume) - h x) ^ 2) := by
    filter_upwards [hHeqTarget] with x hx
    rw [hx]
    rw [Real.norm_eq_abs]
    exact sq_abs _
  have havgInt : Integrable
      (fun x => ((∫ t in Icc T (T+1), u t x ∂volume) - h x) ^ 2) μ := by
    have hHsq : Integrable (fun x => ‖H x‖ ^ 2) μ := by
      simpa [Real.norm_eq_abs] using hH.integrable_norm_rpow (by norm_num) (by norm_num)
    exact hHsq.congr hsqEq
  have havgBound :
      (∫ x, ((∫ t in Icc T (T+1), u t x ∂volume) - h x) ^ 2 ∂μ) ≤
        ∫ t in Icc T (T+1), q t ∂volume := by
    calc
      _ = ∫ x, ‖H x‖ ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [hHeqTarget] with x hx
        rw [hx, Real.norm_eq_abs]
        rw [← sq_abs]
      _ ≤ ∫ t in Icc T (T+1), ∫ x, ‖w (t,x)‖ ^ 2 ∂μ ∂volume := by
        simpa only [show T + 1 - T = 1 by ring, one_mul] using hHbound
      _ = ∫ t in Icc T (T+1), q t ∂volume := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro t ht
        apply integral_congr_ae
        filter_upwards [] with x
        simp [w, Real.norm_eq_abs]
  have hqIooWindow : Integrable q (volume.restrict (Ioo T (T+1))) := by
    have hsub : Ioo T (T+1) ⊆ Ioo 0 (T+1) := by
      intro t ht
      exact ⟨lt_trans hTpos ht.1, ht.2⟩
    exact hqTime.mono_measure (Measure.restrict_mono_set volume hsub)
  have hqIntWindow : Integrable q (volume.restrict (Icc T (T+1))) := by
    change IntegrableOn q (Icc T (T+1)) volume
    rw [integrableOn_Icc_iff_integrableOn_Ioo]
    simpa only [IntegrableOn] using hqIooWindow
  have hqConst : Integrable (fun _ : ℝ => δ / 2)
      (volume.restrict (Icc T (T+1))) := integrable_const _
  have hqBound : ∫ t in Icc T (T+1), q t ∂volume ≤ δ / 2 := by
    calc
      ∫ t in Icc T (T+1), q t ∂volume ≤
          ∫ t in Icc T (T+1), (fun _ : ℝ => δ / 2) t ∂volume := by
        apply integral_mono_ae hqIntWindow hqConst
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have htn : N ≤ t := le_trans (le_trans (le_max_left N 1) hT) ht.1
        exact le_of_lt (hN t htn)
      _ = δ / 2 := by simp [integral_const]
  have hnonneg :
      0 ≤ ∫ x, ((∫ t in Icc T (T+1), u t x ∂volume) - h x) ^ 2 ∂μ :=
    integral_nonneg fun _ => sq_nonneg _
  have hbound : |∫ x,
      ((∫ t in Icc T (T+1), u t x ∂volume) - h x) ^ 2 ∂μ| < δ := by
    rw [abs_of_nonneg hnonneg]
    linarith [havgBound, hqBound]
  simpa [μ, Real.dist_eq] using hbound

private theorem kineticSoftTimeAveragedEnergyGibbsDensityIntegral {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U)
    (f : GKEK.Phase d → ℝ) :
    (∫ x, f x ∂GKEK.gibbs U ε) =
      ∫ x, GKEK.gibbsDensity U ε x * f x ∂volume := by
  have hU : Continuous U := hUlip.continuous
  have hq : Continuous (fun x : GKEK.Phase d => x.q) :=
    WithLp.continuous_fst 2 _ _
  have hp : Continuous (fun x : GKEK.Phase d => x.p) :=
    WithLp.continuous_snd 2 _ _
  have hham : Continuous (GKEK.ham U) := by
    unfold GKEK.ham
    exact (hU.comp hq).add (((continuous_norm.comp hp).pow 2).div_const 2)
  have hρ : Continuous (GKEK.gibbsDensity U ε) := by
    change Continuous (fun x => Real.exp (-GKEK.ham U x / ε))
    exact Real.continuous_exp.comp (hham.neg.div_const ε)
  have hρmeas : Measurable (fun x : GKEK.Phase d =>
      ENNReal.ofReal (GKEK.gibbsDensity U ε x)) :=
    hρ.measurable.ennreal_ofReal
  have hρtop : ∀ᵐ x ∂volume,
      ENNReal.ofReal (GKEK.gibbsDensity U ε x) < (⊤ : ℝ≥0∞) := by
    filter_upwards [] with x
    exact ENNReal.ofReal_lt_top
  change ∫ x, f x ∂volume.withDensity (fun x =>
    ENNReal.ofReal (GKEK.gibbsDensity U ε x)) = _
  rw [integral_withDensity_eq_integral_toReal_smul hρmeas hρtop f]
  apply integral_congr_ae
  filter_upwards [] with x
  change (ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))).toReal * f x = _
  rw [ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))]
  rfl

private theorem kineticSoftTimeAveragedEnergyVolumeGibbsCompact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hUlip : LocallyLipschitz U) (K : Set (GKEK.Phase d))
    (hK : IsCompact K) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ volume.restrict K ≤ c • GKEK.gibbs U ε := by
  have hU : Continuous U := hUlip.continuous
  have hq : Continuous (fun x : GKEK.Phase d => x.q) :=
    WithLp.continuous_fst 2 _ _
  have hp : Continuous (fun x : GKEK.Phase d => x.p) :=
    WithLp.continuous_snd 2 _ _
  have hham : Continuous (GKEK.ham U) := by
    unfold GKEK.ham
    exact (hU.comp hq).add (((continuous_norm.comp hp).pow 2).div_const 2)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hham.continuousOn
  let M : ℝ := max B 0
  let m : ℝ := Real.exp (-M / ε)
  have hm : 0 < m := Real.exp_pos _
  have hρ : ∀ x ∈ K, m ≤ GKEK.gibbsDensity U ε x := by
    intro x hx
    dsimp [m, GKEK.gibbsDensity]
    apply Real.exp_le_exp.mpr
    apply (div_le_div_iff_of_pos_right hε).2
    have hhamx : GKEK.ham U x ≤ M :=
      (le_abs_self _).trans ((hB x hx).trans (le_max_left _ _))
    linarith
  let ρ : GKEK.Phase d → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)
  let ρm : GKEK.Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (m⁻¹) * ρ x
  have hρcont : Continuous (GKEK.gibbsDensity U ε) := by
    change Continuous (fun x => Real.exp (-GKEK.ham U x / ε))
    exact Real.continuous_exp.comp (hham.neg.div_const ε)
  have hρmeas : Measurable ρ := ENNReal.measurable_ofReal.comp hρcont.measurable
  have hc : ENNReal.ofReal (m⁻¹) ≠ ⊤ := by simp
  have hpoint : ∀ x, K.indicator (fun _ : GKEK.Phase d => (1 : ℝ≥0∞)) x ≤ ρm x := by
    intro x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      have hreal : 1 ≤ m⁻¹ * GKEK.gibbsDensity U ε x := by
        calc
          1 = m⁻¹ * m := by field_simp [ne_of_gt hm]
          _ ≤ m⁻¹ * GKEK.gibbsDensity U ε x :=
            mul_le_mul_of_nonneg_left (hρ x hx) (inv_nonneg.mpr hm.le)
      have hnonneg : 0 ≤ m⁻¹ := inv_nonneg.mpr hm.le
      change (1 : ℝ≥0∞) ≤ ENNReal.ofReal (m⁻¹) *
        ENNReal.ofReal (GKEK.gibbsDensity U ε x)
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul hnonneg]
      exact ENNReal.ofReal_le_ofReal hreal
    · simp [Set.indicator, hx, ρm, ρ]
  have hmeasure : volume.restrict K ≤ ENNReal.ofReal (m⁻¹) • GKEK.gibbs U ε := by
    calc
      volume.restrict K = volume.withDensity (K.indicator fun _ => (1 : ℝ≥0∞)) :=
        (MeasureTheory.withDensity_indicator_one hK.measurableSet).symm
      _ ≤ volume.withDensity ρm :=
        MeasureTheory.withDensity_mono (ae_of_all _ hpoint)
      _ = ENNReal.ofReal (m⁻¹) • GKEK.gibbs U ε := by
        change volume.withDensity (ENNReal.ofReal (m⁻¹) • ρ) = _
        rw [MeasureTheory.withDensity_smul _ hρmeas]
        simp [ρ, GKEK.gibbs, GKEK.gibbsDensity]
  exact ⟨ENNReal.ofReal (m⁻¹), hc, hmeasure⟩

private theorem kineticSoftTimeAveragedEnergyVolumeAbsolutelyContinuousGibbs {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U) :
    volume ≪ GKEK.gibbs U ε := by
  have hU : Continuous U := hUlip.continuous
  have hq : Continuous (fun x : GKEK.Phase d => x.q) :=
    WithLp.continuous_fst 2 _ _
  have hp : Continuous (fun x : GKEK.Phase d => x.p) :=
    WithLp.continuous_snd 2 _ _
  have hham : Continuous (GKEK.ham U) := by
    unfold GKEK.ham
    exact (hU.comp hq).add (((continuous_norm.comp hp).pow 2).div_const 2)
  have hρ : AEMeasurable (fun x : GKEK.Phase d =>
      ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) volume := by
    exact (ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp (hham.neg.div_const ε))).measurable.aemeasurable
  have hρpos : ∀ᵐ x ∂volume,
      ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)) ≠ 0 := by
    filter_upwards [] with x
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.exp_pos _
  simpa [GKEK.gibbs] using MeasureTheory.withDensity_absolutelyContinuous' hρ hρpos

private theorem kineticSoftTimeAveragedEnergyGibbsLeVolume {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hU0 : ∀ q, 0 ≤ U q) : GKEK.gibbs U ε ≤ volume := by
  change volume.withDensity (fun x =>
    ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤ volume
  calc
    volume.withDensity (fun x =>
        ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤
        volume.withDensity (fun _ : GKEK.Phase d => (1 : ℝ≥0∞)) := by
      apply MeasureTheory.withDensity_mono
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
      exact MeasureTheory.withDensity_one

private theorem kineticSoftTimeAveragedEnergy_phaseMomentumPartialTest {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    GKEK.IsPhaseTest (GKEK.phaseMomentumPartial φ i) ∧
      tsupport (GKEK.phaseMomentumPartial φ i) ⊆ tsupport φ := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by norm_num)
  have hsplit := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
    φ hφ1
  have hcoord (x : GKEK.Phase d) :
      GKEK.phaseMomentumPartial φ i x =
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
  have hEq : GKEK.phaseMomentumPartial φ i = fun x =>
      fderiv ℝ φ x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
    funext x
    calc
      _ = (GKEK.gradP (fun z => φ z.2) (0, x)) i := hcoord x
      _ = inner ℝ (EuclideanSpace.single i 1)
          (GKEK.gradP (fun z => φ z.2) (0, x)) := by
        rw [EuclideanSpace.inner_single_left]
        simp
      _ = _ := by
        have hsplit' := hsplit x 0 (EuclideanSpace.single i 1)
        simp only [inner_zero_left, zero_add] at hsplit'
        exact hsplit'.symm
  refine ⟨?_, ?_⟩
  · constructor
    · rw [hEq]
      exact (hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    · rw [hEq]
      exact HasCompactSupport.fderiv_apply ℝ hφ.2 _
  · rw [hEq]
    exact tsupport_fderiv_apply_subset ℝ _

private theorem kineticSoftTimeAveragedEnergy_spacetimePartialFactor {d : ℕ}
    (θ : ℝ → ℝ) (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (i : Fin d) (t : ℝ) (x : GKEK.Phase d) :
    GKEK.spacetimeMomentumPartial (fun z => θ z.1 * φ z.2) i (t, x) =
      θ t * GKEK.phaseMomentumPartial φ i x := by
  have hslice : DifferentiableAt ℝ
      (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p := by
    exact ((hφ.comp (by
      change ContDiff ℝ ∞ (fun p : GKEK.Pos d => WithLp.toLp 2 (x.q, p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id))).differentiable
        (by simp)).differentiableAt
  change fderiv ℝ (fun p : GKEK.Pos d =>
      θ t * φ (GKEK.Phase.mk x.q p)) x.p (EuclideanSpace.single i 1) = _
  rw [fderiv_const_mul hslice]
  simp [GKEK.phaseMomentumPartial, smul_eq_mul]

private theorem kineticSoftTimeAveragedEnergyFubiniIcc {d : ℕ} (T a b : ℝ)
    (ha : 0 ≤ a) (_hab : a < b) (hb : b ≤ T)
    (F : ℝ × GKEK.Phase d → ℝ)
    (hF : Integrable F ((volume.restrict (Ioo 0 T)).prod volume)) :
    (∫ x, ∫ t in Icc a b, F (t, x) ∂volume ∂volume) =
      (∫ t in Icc a b, ∫ x, F (t, x) ∂volume ∂volume) := by
  let μT : Measure ℝ := volume.restrict (Ioo 0 T)
  let μI : Measure ℝ := volume.restrict (Icc a b)
  have hIoo : Ioo a b ⊆ Ioo 0 T := by
    intro t ht
    exact ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩
  have hIeq : μI = volume.restrict (Ioo a b) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
  have hIle : μI ≤ μT := by
    rw [hIeq]
    exact Measure.restrict_mono_set volume hIoo
  have hprodle : μI.prod (volume : Measure (GKEK.Phase d)) ≤
      μT.prod (volume : Measure (GKEK.Phase d)) :=
    Measure.prod_mono hIle le_rfl
  have hFI : Integrable F (μI.prod volume) := hF.mono_measure hprodle
  calc
    _ = ∫ z, F z ∂(μI.prod volume) := by
      simpa [μI] using (integral_prod_symm F hFI).symm
    _ = _ := by simpa [μI] using (integral_prod F hFI)

private theorem kineticSoftTimeAveragedEnergy_integralEqOfTSupportSubset
    {f : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hfs : tsupport f ⊆ s) :
    ∫ t, f t ∂volume = ∫ t in s, f t ∂volume := by
  have hEq : f =ᵐ[volume] s.indicator f := by
    filter_upwards [] with t
    by_cases ht : t ∈ s
    · simp [ht]
    · have hnot : t ∉ tsupport f := fun h => ht (hfs h)
      have hnotSupport : t ∉ Function.support f := by
        intro h
        exact hnot (subset_tsupport (f := f) h)
      simp [Set.indicator, ht, Function.notMem_support.mp hnotSupport]
  rw [← MeasureTheory.integral_indicator hs]
  exact MeasureTheory.integral_congr_ae hEq

set_option linter.style.haveILetI false in
private theorem kineticSoftTimeAveragedEnergy_integrableGradientTestProduct {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε)
    (hUlip : LocallyLipschitz U)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : MemLp G (2 : ℝ≥0∞)
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    Integrable (fun z : ℝ × GKEK.Phase d => G z i * φ z.2)
      ((volume.restrict (Ioo 0 T)).prod volume) := by
  let K := tsupport φ
  have hK : IsCompact K := hφ.2
  obtain ⟨c, hc, hvol⟩ :=
    kineticSoftTimeAveragedEnergyVolumeGibbsCompact U ε hε hUlip K hK
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  let νK : Measure (GKEK.Phase d) := volume.restrict K
  letI instKineticSoftTimeAveragedEnergyGradientGibbsSFinite :
      SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  have hprodle : μt.prod νK ≤ c • (μt.prod (GKEK.gibbs U ε)) := by
    calc
      _ ≤ μt.prod (c • GKEK.gibbs U ε) := Measure.prod_mono le_rfl hvol
      _ = c • (μt.prod (GKEK.gibbs U ε)) := Measure.prod_smul_right c
  have hGK : MemLp G (2 : ℝ≥0∞) (μt.prod νK) :=
    hG.of_measure_le_smul hc hprodle
  have hGKi : MemLp (fun z : ℝ × GKEK.Phase d => G z i)
      (2 : ℝ≥0∞) (μt.prod νK) := by
    change MemLp (fun z => (EuclideanSpace.proj (𝕜 := ℝ) i) (G z))
      (2 : ℝ≥0∞) (μt.prod νK)
    exact hGK.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hφtop : MemLp φ (⊤ : ℝ≥0∞) volume :=
    hφ.1.continuous.memLp_top_of_hasCompactSupport hφ.2 volume
  letI instKineticSoftTimeAveragedEnergyCompactVolumeFinite : IsFiniteMeasure νK :=
    ⟨by simpa [νK] using hK.measure_lt_top⟩
  have hφKtop : MemLp φ (⊤ : ℝ≥0∞) νK :=
    hφtop.mono_measure Measure.restrict_le_self
  have hφK : MemLp φ (2 : ℝ≥0∞) νK := hφKtop.mono_exponent (by norm_num)
  have hφLift : MemLp (fun z : ℝ × GKEK.Phase d => φ z.2)
      (2 : ℝ≥0∞) (μt.prod νK) := hφK.comp_snd μt
  have hprodLp : MemLp (fun z : ℝ × GKEK.Phase d => G z i * φ z.2)
      (1 : ℝ≥0∞) (μt.prod νK) :=
    MemLp.mul (hpqr := ENNReal.HolderConjugate.instTwoTwo) hGKi hφLift
  have hprodInt : Integrable (fun z : ℝ × GKEK.Phase d => G z i * φ z.2)
      (μt.prod νK) := memLp_one_iff_integrable.mp hprodLp
  have hrestrict : μt.prod νK = (μt.prod volume).restrict (Set.univ ×ˢ K) := by
    simpa [νK] using (Measure.prod_restrict (μ := μt) (ν := volume)
      (Set.univ : Set ℝ) K)
  have hOn : IntegrableOn (fun z : ℝ × GKEK.Phase d => G z i * φ z.2)
      (Set.univ ×ˢ K) (μt.prod volume) := by
    change Integrable (fun z : ℝ × GKEK.Phase d => G z i * φ z.2)
      ((μt.prod volume).restrict (Set.univ ×ˢ K))
    rw [← hrestrict]
    exact hprodInt
  have hsupport : Function.support (fun z : ℝ × GKEK.Phase d => G z i * φ z.2)
      ⊆ Set.univ ×ˢ K := by
    rintro ⟨t, x⟩ hx
    have hφx : φ x ≠ 0 := by
      intro hzero
      exact (Function.mem_support.mp hx) (by simp [hzero])
    exact ⟨Set.mem_univ _, subset_tsupport φ hφx⟩
  exact (integrableOn_iff_integrable_of_support_subset hsupport).mp hOn

set_option linter.style.haveILetI false in
private theorem kineticSoftTimeAveragedEnergyTimeAverageLocallyMemLp {d : ℕ}
    (T a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (u : ℝ → GKEK.Phase d → ℝ)
    (huTop : MemLp (Function.uncurry u) (⊤ : ℝ≥0∞)
      ((volume.restrict (Ioo 0 T)).prod volume))
    (W : GKEK.Phase d → ℝ)
    (hW : ∀ x, W x = ∫ t in Icc a b, u t x ∂volume) :
    GKEK.LocallyMemLpOn volume Set.univ W := by
  intro K hK _
  let μT : Measure ℝ := volume.restrict (Ioo 0 T)
  let νK : Measure (GKEK.Phase d) := volume.restrict K
  have hprodle : μT.prod νK ≤ μT.prod volume :=
    Measure.prod_mono le_rfl Measure.restrict_le_self
  have hUtopK : MemLp (Function.uncurry u) (⊤ : ℝ≥0∞) (μT.prod νK) :=
    huTop.mono_measure hprodle
  letI instKineticSoftTimeAveragedEnergyTimeFinite : IsFiniteMeasure μT :=
    ⟨by simp [μT]⟩
  letI instKineticSoftTimeAveragedEnergySpaceFinite : IsFiniteMeasure νK :=
    ⟨by simpa [νK] using hK.measure_lt_top⟩
  letI instKineticSoftTimeAveragedEnergyProductFinite : IsFiniteMeasure (μT.prod νK) := by
    dsimp [μT, νK]
    infer_instance
  have hUtwoK : MemLp (Function.uncurry u) (2 : ℝ≥0∞) (μT.prod νK) :=
    hUtopK.mono_exponent (by norm_num)
  letI instKineticSoftTimeAveragedEnergySpaceSFinite : SFinite νK := by
    infer_instance
  obtain ⟨H, hH, hHeq, _⟩ := kineticSoftTimeAveragedEnergyAverageLp
    νK T 0 a b (by linarith) hab hb (Function.uncurry u) hUtwoK
  have hHW : H =ᵐ[νK] W := by
    filter_upwards [hHeq] with x hx
    calc
      H x = ∫ t in Icc a b, u t x ∂volume := hx
      _ = W x := (hW x).symm
  exact (memLp_congr_ae hHW).1 hH

set_option linter.style.haveILetI false in
private theorem kineticSoftTimeAveragedEnergy_integrableMulPhaseFunction {d : ℕ}
    (T : ℝ) (F : ℝ × GKEK.Phase d → ℝ)
    (hF : MemLp F (⊤ : ℝ≥0∞)
      ((volume.restrict (Ioo 0 T)).prod volume))
    (b : GKEK.Phase d → ℝ) (hb : MemLp b (⊤ : ℝ≥0∞) volume)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K)
    (hbsupport : Function.support b ⊆ K) :
    Integrable (fun z : ℝ × GKEK.Phase d => F z * b z.2)
      ((volume.restrict (Ioo 0 T)).prod volume) := by
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  let ν : Measure (GKEK.Phase d) := volume.restrict K
  let μK : Measure (ℝ × GKEK.Phase d) := μt.prod ν
  have hKmeasure : μK ≤ (volume.restrict (Ioo 0 T)).prod volume := by
    dsimp [μK, μt, ν]
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have hFK : MemLp F (⊤ : ℝ≥0∞) μK := hF.mono_measure hKmeasure
  have hsnd : QuasiMeasurePreserving (Prod.snd : ℝ × GKEK.Phase d → GKEK.Phase d)
      μK ν := by
    simpa [μK, μt, ν] using
      (Measure.quasiMeasurePreserving_snd (μ := μt) (ν := ν))
  have hbν : MemLp b (⊤ : ℝ≥0∞) ν := hb.mono_measure Measure.restrict_le_self
  have hbLift : MemLp (fun z : ℝ × GKEK.Phase d => b z.2)
      (⊤ : ℝ≥0∞) μK := by
    have hbsm : AEStronglyMeasurable b ν := hbν.aestronglyMeasurable
    have hbliftSm : AEStronglyMeasurable (fun z : ℝ × GKEK.Phase d => b z.2) μK :=
      hbsm.comp_quasiMeasurePreserving hsnd
    have haeBound : ∀ᵐ x ∂ν, ‖b x‖ ≤ lpNorm b (⊤ : ℝ≥0∞) volume :=
      ae_mono Measure.restrict_le_self (ae_le_lpNorm_exponent_top hb)
    have hbBound : ∀ᵐ z ∂μK, ‖b z.2‖ ≤ lpNorm b (⊤ : ℝ≥0∞) volume := by
      filter_upwards [hsnd.ae haeBound] with z hz
      exact hz
    exact memLp_top_of_bound hbliftSm _ hbBound
  have hprod : MemLp (fun z : ℝ × GKEK.Phase d => F z * b z.2)
      (⊤ : ℝ≥0∞) μK := by
    change MemLp (F * (fun z : ℝ × GKEK.Phase d => b z.2)) (⊤ : ℝ≥0∞) μK
    exact hFK.mul hbLift
  letI instKineticSoftTimeAveragedEnergyFiniteTime : IsFiniteMeasure μt :=
    ⟨by simp [μt]⟩
  letI instKineticSoftTimeAveragedEnergyFiniteSpace : IsFiniteMeasure ν :=
    ⟨by simpa [ν] using hK.measure_lt_top⟩
  letI instKineticSoftTimeAveragedEnergyFiniteProduct : IsFiniteMeasure μK := by
    dsimp [μK]
    infer_instance
  have hprodInt : Integrable (fun z : ℝ × GKEK.Phase d => F z * b z.2) μK :=
    hprod.integrable (by norm_num)
  have hrestrict : μK =
      ((volume.restrict (Ioo 0 T)).prod volume).restrict (Set.univ ×ˢ K) := by
    simpa [μK, μt, ν] using (Measure.prod_restrict (μ := volume.restrict (Ioo 0 T))
      (ν := volume) (Set.univ : Set ℝ) K)
  have hOn : IntegrableOn (fun z : ℝ × GKEK.Phase d => F z * b z.2)
      (Set.univ ×ˢ K) ((volume.restrict (Ioo 0 T)).prod volume) := by
    change Integrable (fun z : ℝ × GKEK.Phase d => F z * b z.2)
      (((volume.restrict (Ioo 0 T)).prod volume).restrict (Set.univ ×ˢ K))
    rw [← hrestrict]
    exact hprodInt
  have hsupport : Function.support (fun z : ℝ × GKEK.Phase d => F z * b z.2)
      ⊆ Set.univ ×ˢ K := by
    rintro ⟨t, x⟩ hx
    have hbz : b x ≠ 0 := by
      intro hz
      exact (Function.mem_support.mp hx) (by simp [hz])
    exact ⟨Set.mem_univ _, hbsupport (Function.mem_support.mpr hbz)⟩
  exact (integrableOn_iff_integrable_of_support_subset hsupport).mp hOn

set_option linter.style.haveILetI false in
private theorem kineticSoftTimeAveragedEnergyAverageWeakGradient {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (_hU0 : ∀ q, 0 ≤ U q) (ε T : ℝ) (hε : 0 < ε) (hT : 0 < T)
    (u : ℝ → GKEK.Phase d → ℝ)
    (huTop : MemLp (Function.uncurry u) (⊤ : ℝ≥0∞)
      ((volume.restrict (Ioo 0 (T + 1))).prod volume))
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hGmem : MemLp G (2 : ℝ≥0∞)
      ((volume.restrict (Ioo 0 (T + 1))).prod (GKEK.gibbs U ε)))
    (hGweak : HasWeakMomentumGradientSpacetimeOn
      (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (Function.uncurry u) G) :
    ∃ Gavg : GKEK.Phase d → GKEK.Pos d,
      HasWeakMomentumGradientOn Set.univ
        (fun x => ∫ t in Icc T (T + 1), u t x ∂volume) Gavg ∧
      MemLp Gavg (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧
      (∫ x, ‖Gavg x‖ ^ 2 ∂GKEK.gibbs U ε) ≤
        ∫ t in Icc T (T + 1),
          ∫ x, ‖G (t, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume := by
  classical
  let ν : Measure (GKEK.Phase d) := GKEK.gibbs U ε
  let μT : Measure ℝ := volume.restrict (Ioo 0 (T + 1))
  let μA : Measure (ℝ × GKEK.Phase d) := μT.prod volume
  let W : GKEK.Phase d → ℝ := fun x => ∫ t in Icc T (T + 1), u t x ∂volume
  letI instKineticSoftTimeAveragedEnergyGibbsSFinite : SFinite ν := by
    dsimp [ν, GKEK.gibbs]
    infer_instance
  have hGmem' : MemLp G (2 : ℝ≥0∞) (μT.prod ν) := by
    simpa [μT, ν] using hGmem
  have havg := kineticSoftTimeAveragedEnergyAverageLp ν (T + 1) 0 T (T + 1)
    (by linarith) (by linarith) le_rfl G hGmem'
  obtain ⟨H, hHmem, hHave, hHbound⟩ := havg
  have hVolAC : volume ≪ ν := by
    simpa [ν] using kineticSoftTimeAveragedEnergyVolumeAbsolutelyContinuousGibbs
      U ε hUlip
  have hHmeas : AEStronglyMeasurable H volume :=
    hHmem.aestronglyMeasurable.mono_ac hVolAC
  have hHmeasUniv : AEStronglyMeasurable H (volume.restrict Set.univ) := by
    simpa [Measure.restrict_univ] using hHmeas
  have hWloc : LocallyMemLpOn volume Set.univ W :=
    kineticSoftTimeAveragedEnergyTimeAverageLocallyMemLp (T + 1) T (T + 1)
      (le_of_lt hT) (by linarith) le_rfl u huTop W (fun _ => rfl)
  have hHloc : LocallyMemLpOn volume Set.univ H := by
    intro K hK _
    obtain ⟨c, hc, hKmeasure⟩ :=
      kineticSoftTimeAveragedEnergyVolumeGibbsCompact U ε hε hUlip K hK
    exact hHmem.of_measure_le_smul hc hKmeasure
  have hweakStrip : HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 (T + 1) ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (Function.uncurry u) G :=
    kineticSoftTimeAveragedEnergy_restrictWeakGradient
      (Ioo 0 (T + 1) ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (isOpen_Ioo.prod isOpen_univ) (isOpen_Ioi.prod isOpen_univ)
      (by
        rintro ⟨t, x⟩ ⟨ht, hx⟩
        exact ⟨ht.1, hx⟩)
      (Function.uncurry u) G hGweak
  have hGweak' := hweakStrip.2.2.2.2
  have hGWloc : LocallyMemLpOn volume Set.univ H := hHloc
  refine ⟨H, ?_, hHmem, ?_⟩
  · refine ⟨isOpen_univ, hHmeasUniv, hWloc, hGWloc, ?_⟩
    intro φ hφ hφsupport i
    rcases kineticSoftTimeAveragedEnergy_phaseMomentumPartialTest φ hφ i with
      ⟨hPtest, hPsupport⟩
    let P : GKEK.Phase d → ℝ := GKEK.phaseMomentumPartial φ i
    let Afun : ℝ × GKEK.Phase d → ℝ :=
      fun z => u z.1 z.2 * P z.2
    let Bfun : ℝ × GKEK.Phase d → ℝ :=
      fun z => G z i * φ z.2
    let At : ℝ → ℝ := fun t => ∫ x, u t x * P x ∂volume
    let Bt : ℝ → ℝ := fun t => ∫ x, G (t, x) i * φ x ∂volume
    let S : ℝ → ℝ := fun t => At t + Bt t
    have hPtop : MemLp P (⊤ : ℝ≥0∞) volume := by
      simpa [P] using hPtest.1.continuous.memLp_top_of_hasCompactSupport
        hPtest.2 volume
    have hPsupportFun : Function.support P ⊆ tsupport φ :=
      subset_tsupport P |>.trans hPsupport
    have hAprod : Integrable Afun μA := by
      exact kineticSoftTimeAveragedEnergy_integrableMulPhaseFunction
        (T + 1) (Function.uncurry u) huTop P hPtop (tsupport φ) hφ.2
        hPsupportFun
    have hBprod : Integrable Bfun μA := by
      simpa [Bfun, μA, μT] using
        kineticSoftTimeAveragedEnergy_integrableGradientTestProduct
          U ε (T + 1) hε hUlip G hGmem φ hφ i
    have hAt : Integrable At μT := by
      simpa [At, Afun, μA, μT] using hAprod.integral_prod_left
    have hBt : Integrable Bt μT := by
      simpa [Bt, Bfun, μA, μT] using hBprod.integral_prod_left
    have hSt : Integrable S μT := hAt.add hBt
    have htestIdentity : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
        tsupport θ ⊆ Ioo 0 (T + 1) → ∫ t, θ t * S t ∂volume = 0 := by
      intro θ hθ hθcompact hθsupport
      let ψ : ℝ × GKEK.Phase d → ℝ := fun z => θ z.1 * φ z.2
      have hψcd : ContDiff ℝ ∞ ψ := by
        dsimp [ψ]
        exact (hθ.comp contDiff_fst).mul (hφ.1.comp contDiff_snd)
      have hψsupport : Function.support ψ ⊆
          tsupport θ ×ˢ tsupport φ := by
        intro z hz
        have hzts : z ∈ tsupport ψ := subset_tsupport ψ hz
        constructor
        · have hleft : z ∈ tsupport
              (fun y : ℝ × GKEK.Phase d => θ y.1) := by
            simpa [ψ] using tsupport_mul_subset_left hzts
          exact tsupport_comp_subset_preimage θ continuous_fst hleft
        · have hright : z ∈ tsupport
              (fun y : ℝ × GKEK.Phase d => φ y.2) := by
            simpa [ψ] using tsupport_mul_subset_right hzts
          exact tsupport_comp_subset_preimage φ continuous_snd hright
      have hψcompact : HasCompactSupport ψ :=
        HasCompactSupport.of_support_subset_isCompact (hθcompact.prod hφ.2) hψsupport
      have hψtest : IsSmoothCompactTimePhaseTest ψ := ⟨hψcd, hψcompact⟩
      have hψD : tsupport ψ ⊆ Ioo 0 (T + 1) ×ˢ
          (Set.univ : Set (GKEK.Phase d)) := by
        intro z hz
        have hleft : z ∈ tsupport
            (fun y : ℝ × GKEK.Phase d => θ y.1) :=
          tsupport_mul_subset_left hz
        exact ⟨hθsupport (tsupport_comp_subset_preimage θ continuous_fst hleft),
          Set.mem_univ _⟩
      have hphaseFactor := kineticSoftTimeAveragedEnergy_spacetimePartialFactor
        θ φ hφ.1 i
      have hweak := hGweak' ψ hψtest hψD i
      obtain ⟨Cθ, hCθ⟩ := hθ.continuous.bounded_above_of_compact_support hθcompact
      have hθmeas : AEStronglyMeasurable
          (fun z : ℝ × GKEK.Phase d => θ z.1) μA :=
        (hθ.continuous.comp continuous_fst).aestronglyMeasurable
      have hθbd : ∀ᵐ z ∂μA, ‖θ z.1‖ ≤ Cθ :=
        Filter.Eventually.of_forall fun z => hCθ z.1
      have hAθ : Integrable (fun z => θ z.1 * Afun z) μA := by
        exact (hAprod.bdd_mul hθmeas hθbd).congr (by
          filter_upwards [] with z
          ring)
      have hBθ : Integrable (fun z => θ z.1 * Bfun z) μA := by
        exact (hBprod.bdd_mul hθmeas hθbd).congr (by
          filter_upwards [] with z
          ring)
      have hμeq : μA = (volume.prod volume).restrict
          (Ioo 0 (T + 1) ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
        simpa [μA, μT] using
          (Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume)
            (Ioo 0 (T + 1)))
      have hweak' : (∫ z, θ z.1 * Afun z ∂μA) =
          -∫ z, θ z.1 * Bfun z ∂μA := by
        have hleft : (∫ z in Ioo 0 (T + 1) ×ˢ
            (Set.univ : Set (GKEK.Phase d)),
            Function.uncurry u z * GKEK.spacetimeMomentumPartial ψ i z
              ∂(volume.prod volume)) = ∫ z, θ z.1 * Afun z ∂μA := by
          rw [← hμeq]
          apply integral_congr_ae
          filter_upwards [] with z
          rw [hphaseFactor z.1 z.2]
          rcases z with ⟨t, x⟩
          simp only [Function.uncurry_apply_pair, Afun]
          change u t x * (θ t * P x) = θ t * (u t x * P x)
          ring
        have hright : (∫ z in Ioo 0 (T + 1) ×ˢ
            (Set.univ : Set (GKEK.Phase d)),
            G z i * ψ z ∂(volume.prod volume)) =
              ∫ z, θ z.1 * Bfun z ∂μA := by
          rw [← hμeq]
          apply integral_congr_ae
          filter_upwards [] with z
          dsimp [Bfun, ψ]
          ring
        calc
          _ = ∫ z in Ioo 0 (T + 1) ×ˢ
              (Set.univ : Set (GKEK.Phase d)),
              Function.uncurry u z * GKEK.spacetimeMomentumPartial ψ i z
                ∂(volume.prod volume) := hleft.symm
          _ = -∫ z in Ioo 0 (T + 1) ×ˢ
              (Set.univ : Set (GKEK.Phase d)),
              G z i * ψ z ∂(volume.prod volume) := hweak
          _ = _ := by rw [hright]
      have hAiter : (∫ z, θ z.1 * Afun z ∂μA) =
          ∫ t, θ t * At t ∂μT := by
        calc
          _ = ∫ t, ∫ x, θ t * Afun (t, x) ∂volume ∂μT :=
            integral_prod _ hAθ
          _ = _ := by simp [At, Afun, integral_const_mul]
      have hBiter : (∫ z, θ z.1 * Bfun z ∂μA) =
          ∫ t, θ t * Bt t ∂μT := by
        calc
          _ = ∫ t, ∫ x, θ t * Bfun (t, x) ∂volume ∂μT :=
            integral_prod _ hBθ
          _ = _ := by simp [Bt, Bfun, integral_const_mul]
      have htime : (∫ t, θ t * At t ∂μT) +
          (∫ t, θ t * Bt t ∂μT) = 0 := by
        rw [← hAiter, ← hBiter]
        linarith [hweak']
      have hθAt : Integrable (fun t => θ t * At t) μT := by
        simpa [At, Afun, μA, μT, integral_const_mul] using hAθ.integral_prod_left
      have hθBt : Integrable (fun t => θ t * Bt t) μT := by
        simpa [Bt, Bfun, μA, μT, integral_const_mul] using hBθ.integral_prod_left
      have htestT : ∫ t, θ t * S t ∂μT = 0 := by
        calc
          _ = ∫ t, θ t * At t + θ t * Bt t ∂μT := by
            apply integral_congr_ae
            filter_upwards [] with t
            simp [S]
            ring
          _ = _ := by rw [integral_add hθAt hθBt]; exact htime
      have htestRestricted : ∫ t in Ioo 0 (T + 1), θ t * S t ∂volume = 0 := by
        simpa [μT] using htestT
      have hsupportS : tsupport (fun t => θ t * S t) ⊆ Ioo 0 (T + 1) :=
        tsupport_mul_subset_left.trans hθsupport
      have hglobal : ∫ t, θ t * S t ∂volume =
          ∫ t in Ioo 0 (T + 1), θ t * S t ∂volume := by
        exact kineticSoftTimeAveragedEnergy_integralEqOfTSupportSubset
          measurableSet_Ioo hsupportS
      exact hglobal.trans htestRestricted
    have hSOn : IntegrableOn S (Ioo 0 (T + 1)) volume := by
      simpa [μT, IntegrableOn] using hSt
    have hSli : LocallyIntegrableOn S (Ioo 0 (T + 1)) volume :=
      hSOn.locallyIntegrableOn
    have hSzero := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hSli
      (by
        intro θ hθ hθcompact hθsupport
        simpa [smul_eq_mul] using htestIdentity θ hθ hθcompact hθsupport)
    have hSAE : S =ᵐ[volume.restrict (Ioo 0 (T + 1))] 0 := by
      apply (ae_restrict_iff' measurableSet_Ioo).2
      filter_upwards [hSzero] with t ht
      exact ht
    have hSaeIcc : S =ᵐ[volume.restrict (Icc T (T + 1))] 0 := by
      have hIeq : volume.restrict (Icc T (T + 1)) =
          volume.restrict (Ioo T (T + 1)) :=
        Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
      have hIle : volume.restrict (Ioo T (T + 1)) ≤
          volume.restrict (Ioo 0 (T + 1)) :=
        Measure.restrict_mono_set volume (by
          intro t ht
          exact ⟨lt_trans hT ht.1, ht.2⟩)
      rw [hIeq]
      exact hSAE.filter_mono (ae_mono hIle)
    have hAtIcc : Integrable At (volume.restrict (Icc T (T + 1))) := by
      have hIeq : volume.restrict (Icc T (T + 1)) =
          volume.restrict (Ioo T (T + 1)) :=
        Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
      rw [hIeq]
      exact hAt.mono_measure (Measure.restrict_mono_set volume (by
        intro t ht
        exact ⟨lt_trans hT ht.1, ht.2⟩))
    have hBtIcc : Integrable Bt (volume.restrict (Icc T (T + 1))) := by
      have hIeq : volume.restrict (Icc T (T + 1)) =
          volume.restrict (Ioo T (T + 1)) :=
        Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
      rw [hIeq]
      exact hBt.mono_measure (Measure.restrict_mono_set volume (by
        intro t ht
        exact ⟨lt_trans hT ht.1, ht.2⟩))
    have hTimePair : (∫ t in Icc T (T + 1), At t ∂volume) =
        -∫ t in Icc T (T + 1), Bt t ∂volume := by
      have hsum : (∫ t in Icc T (T + 1), S t ∂volume) = 0 := by
        calc
          _ = ∫ t in Icc T (T + 1), (0 : ℝ) ∂volume := by
            apply integral_congr_ae
            exact hSaeIcc
          _ = 0 := by simp
      dsimp [S] at hsum
      rw [integral_add hAtIcc hBtIcc] at hsum
      linarith
    have hFubA := kineticSoftTimeAveragedEnergyFubiniIcc
      (T + 1) T (T + 1) (le_of_lt hT) (by linarith) le_rfl Afun hAprod
    have hFubB := kineticSoftTimeAveragedEnergyFubiniIcc
      (T + 1) T (T + 1) (le_of_lt hT) (by linarith) le_rfl Bfun hBprod
    have hleftW : (∫ x, W x * P x ∂volume) =
        ∫ t in Icc T (T + 1), At t ∂volume := by
      calc
        _ = ∫ x, ∫ t in Icc T (T + 1), u t x * P x ∂volume ∂volume := by
          apply integral_congr_ae
          filter_upwards [] with x
          rw [show W x = ∫ t in Icc T (T + 1), u t x ∂volume from rfl]
          simp [integral_mul_const]
        _ = _ := by simpa [At, Afun] using hFubA
    have hHaveVol : H =ᵐ[volume]
        (fun x => ∫ t in Icc T (T + 1), G (t, x) ∂volume) := by
      apply ae_iff.mpr
      apply hVolAC
      exact ae_iff.mp hHave
    have hGsections : ∀ᵐ x ∂ν,
        AEStronglyMeasurable (fun t => G (t, x))
          (volume.restrict (Ioo T (T + 1))) ∧
        Integrable (fun t => ‖G (t, x)‖ ^ 2)
          (volume.restrict (Ioo T (T + 1)) : Measure ℝ) := by
      let μt : Measure ℝ := volume.restrict (Ioo T (T + 1))
      have htime : Ioo T (T + 1) ⊆ Ioo 0 (T + 1) := by
        intro t ht
        exact ⟨lt_trans hT ht.1, ht.2⟩
      have hprodle : μt.prod ν ≤ μT.prod ν :=
        Measure.prod_mono (Measure.restrict_mono_set volume htime) le_rfl
      have hGsm : AEStronglyMeasurable G (μt.prod ν) :=
        hGmem.aestronglyMeasurable.mono_measure hprodle
      have hGsq0 : Integrable (fun z => ‖G z‖ ^ 2) (μT.prod ν) := by
        simpa using hGmem.integrable_norm_rpow (by norm_num) (by norm_num)
      have hGsq : Integrable (fun z => ‖G z‖ ^ 2) (μt.prod ν) :=
        hGsq0.mono_measure hprodle
      filter_upwards [hGsm.prod_swap.prodMk_left, hGsq.prod_left_ae] with x hx1 hx2
      exact ⟨hx1, hx2⟩
    have hGsectionsVol : ∀ᵐ x ∂volume,
        AEStronglyMeasurable (fun t => G (t, x))
          (volume.restrict (Ioo T (T + 1))) ∧
        Integrable (fun t => ‖G (t, x)‖ ^ 2)
          (volume.restrict (Ioo T (T + 1)) : Measure ℝ) := by
      apply ae_iff.mpr
      apply hVolAC
      exact ae_iff.mp hGsections
    have hAvgB : (∫ x,
        (∫ t in Icc T (T + 1), G (t, x) ∂volume) i * φ x ∂volume) =
        ∫ x, ∫ t in Icc T (T + 1), Bfun (t, x) ∂volume ∂volume := by
      apply integral_congr_ae
      filter_upwards [hGsectionsVol] with x hx
      let μI : Measure ℝ := volume.restrict (Icc T (T + 1))
      have hIeq : μI = volume.restrict (Ioo T (T + 1)) :=
        Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
      have hsmI : AEStronglyMeasurable (fun t => G (t, x)) μI := by
        rw [hIeq]
        exact hx.1
      have hsqI : Integrable (fun t => ‖G (t, x)‖ ^ 2) μI := by
        rw [hIeq]
        exact hx.2
      letI instKineticSoftTimeAveragedEnergySectionFinite : IsFiniteMeasure μI :=
        ⟨by simp [μI]⟩
      have hsecMem : MemLp (fun t => G (t, x)) (2 : ℝ≥0∞) μI :=
        (memLp_two_iff_integrable_sq_norm hsmI).2 hsqI
      have hsecInt : Integrable (fun t => G (t, x)) μI :=
        hsecMem.integrable (by norm_num)
      have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hsecInt
      have hprojCoordμ : (∫ t, (G (t, x)).ofLp i ∂μI) =
          (∫ t, G (t, x) ∂μI).ofLp i := by
        simpa only [EuclideanSpace.coe_proj] using hproj
      have hprojCoord : (∫ t in Icc T (T + 1), (G (t, x)).ofLp i ∂volume) =
          (∫ t in Icc T (T + 1), G (t, x) ∂volume).ofLp i := by
        simpa [μI] using hprojCoordμ
      change ((∫ t in Icc T (T + 1), G (t, x) ∂volume).ofLp i) * φ x =
        ∫ t in Icc T (T + 1), Bfun (t, x) ∂volume
      calc
        _ = (∫ t in Icc T (T + 1), (G (t, x)).ofLp i ∂volume) * φ x := by
          rw [hprojCoord]
        _ = ∫ t in Icc T (T + 1), (G (t, x)).ofLp i * φ x ∂volume := by
          symm
          exact integral_mul_const (μ := volume.restrict (Icc T (T + 1)))
            (φ x) (fun t => (G (t, x)).ofLp i)
        _ = ∫ t in Icc T (T + 1), Bfun (t, x) ∂volume := by
          apply integral_congr_ae
          filter_upwards [] with t
          simp [Bfun]
    have hrightW : (∫ x, H x i * φ x ∂volume) =
        ∫ t in Icc T (T + 1), Bt t ∂volume := by
      calc
        _ = ∫ x,
            (∫ t in Icc T (T + 1), G (t, x) ∂volume) i * φ x ∂volume := by
          apply integral_congr_ae
          filter_upwards [hHaveVol] with x hx
          rw [hx]
        _ = ∫ x, ∫ t in Icc T (T + 1), Bfun (t, x) ∂volume ∂volume := hAvgB
        _ = ∫ t in Icc T (T + 1), Bt t ∂volume := by
          simpa [Bt, Bfun] using hFubB
    have hWeakTest : ∫ x, W x * P x ∂volume = -∫ x, H x i * φ x ∂volume := by
      rw [hleftW, hTimePair, hrightW]
    simpa [P] using hWeakTest
  · have hbound : (∫ x, ‖H x‖ ^ 2 ∂ν) ≤
        ∫ t in Icc T (T + 1), ∫ x, ‖G (t, x)‖ ^ 2 ∂ν ∂volume := by
      simpa [show (T + 1) - T = 1 by ring] using hHbound
    simpa [ν] using hbound

private theorem kineticSoftTimeAveragedEnergyStripUtop {d : ℕ}
    (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (_hγ : 0 < γ) (_hε : 0 < ε)
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (k : {r : ℝ // 0 < r})
    (u uStar : ℝ → GKEK.Phase d → ℝ)
    (hpen : IsKineticParabolicPenalty hd U hUlip hU0 hUconf γ ε A B hAB k u uStar)
    (T : ℝ) (hT : 0 < T) :
    MemLp (Function.uncurry u) (⊤ : ℝ≥0∞)
      ((volume.restrict (Ioo 0 (T + 1))).prod volume) := by
  let S : ℝ := T + 1
  have hS : 0 < S := by dsimp [S]; linarith
  have hsol : GKEK.IsKineticCauchySolution .forward U γ ε S
      (fun _ => 0)
      (fun z => k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2)
      (fun x => k.1 * (interior A.1 ∪ interior B.1).indicator
        (fun _ => (1 : ℝ)) x) u := (hpen.2.2 S hS).1
  have hbounded : MemLp (Function.uncurry u) (⊤ : ℝ≥0∞)
      (volume.restrict (Icc 0 S ×ˢ (Set.univ : Set (GKEK.Phase d)))) := by
    exact hsol.bounded
  have hprodEq : (volume.restrict (Ioo 0 S)).prod volume =
      (volume.prod volume).restrict
        (Ioo 0 S ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    simpa using (Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume)
      (Ioo 0 S))
  have hle : (volume.restrict (Ioo 0 S)).prod volume ≤
      volume.restrict (Icc 0 S ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    rw [hprodEq]
    apply Measure.restrict_mono_set
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨⟨le_of_lt ht.1, le_of_lt ht.2⟩, hx⟩
  simpa [S] using hbounded.mono_measure hle

set_option linter.style.haveILetI false in

set_option linter.style.haveILetI false in
private theorem kineticSoftTimeAveragedEnergyWeakLimit {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (ε : ℝ) (hε : 0 < ε) (u : ℝ → GKEK.Phase d → ℝ)
    (h : GKEK.Phase d → ℝ) (hmem : MemLp h 2 (GKEK.gibbs U ε))
    (Tseq : ℕ → ℝ) (hTseq : Tendsto Tseq atTop atTop)
    (Gavg : ℕ → GKEK.Phase d → GKEK.Pos d)
    (hAvgUMem : ∀ n, MemLp
      (fun x => ∫ t in Icc (Tseq n) (Tseq n + 1), u t x ∂volume)
      2 (GKEK.gibbs U ε))
    (hAvgGrad : ∀ n,
      HasWeakMomentumGradientOn Set.univ
        (fun x => ∫ t in Icc (Tseq n) (Tseq n + 1), u t x ∂volume)
          (Gavg n) ∧
      MemLp (Gavg n) 2 (GKEK.gibbs U ε))
    (hAvgL2 : Tendsto
      (fun T => ∫ x,
        ((∫ t in Icc T (T + 1), u t x ∂volume) - h x) ^ 2
          ∂GKEK.gibbs U ε) atTop (𝓝 0))
    (hBound : ∃ C : ℝ, ∀ n,
      ∫ x, ‖Gavg n x‖ ^ 2 ∂GKEK.gibbs U ε ≤ C) :
    ∃ Gh : GKEK.Phase d → GKEK.Pos d,
      HasWeakMomentumGradientOn Set.univ h Gh ∧
      MemLp Gh 2 (GKEK.gibbs U ε) ∧
      ∃ κ : ℕ → ℕ, StrictMono κ ∧
        ∀ V : GKEK.Phase d → GKEK.Pos d,
          MemLp V 2 (GKEK.gibbs U ε) →
          Tendsto
            (fun n => ∫ x, inner ℝ (Gavg (κ n) x) (V x)
              ∂GKEK.gibbs U ε)
            atTop
            (𝓝 (∫ x, inner ℝ (Gh x) (V x) ∂GKEK.gibbs U ε)) := by
  classical
  let μ : Measure (GKEK.Phase d) := GKEK.gibbs U ε
  let H := Lp (GKEK.Pos d) 2 μ
  let HS := Lp ℝ 2 μ
  letI instKineticSoftTimeAveragedEnergyHilbertH :
      InnerProductSpace ℝ H := L2.innerProductSpace
  letI instKineticSoftTimeAveragedEnergyHilbertHS :
      InnerProductSpace ℝ HS := L2.innerProductSpace
  rcases hUconf with ⟨c, hc, C₀, hC₀, hconf⟩
  let hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U :=
    ⟨c, C₀, hc, hC₀, hconf⟩
  letI instKineticSoftTimeAveragedEnergyGibbsFinite : IsFiniteMeasure μ := by
    exact GKEK.Internal.Cauchy.kineticCauchyEnergyGibbsFinite U ε hε hUlip hConf
  let uAvg : ℕ → GKEK.Phase d → ℝ := fun n x =>
    ∫ t in Icc (Tseq n) (Tseq n + 1), u t x ∂volume
  let uLp : ℕ → HS := fun n => (hAvgUMem n).toLp (uAvg n)
  let hLp : HS := hmem.toLp h
  let gLp : ℕ → H := fun n => (hAvgGrad n).2.toLp (Gavg n)
  have hSqTendsto : Tendsto
      (fun n => ∫ x, (uAvg n x - h x) ^ 2 ∂μ) atTop (𝓝 0) := by
    change Tendsto
      ((fun T => ∫ x, ((∫ t in Icc T (T + 1), u t x ∂volume) - h x) ^ 2
        ∂GKEK.gibbs U ε) ∘ Tseq) atTop (𝓝 0)
    exact hAvgL2.comp hTseq
  have hRootTendsto : Tendsto
      (fun n => Real.sqrt (∫ x, (uAvg n x - h x) ^ 2 ∂μ)) atTop (𝓝 0) := by
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hSqTendsto
    change Tendsto
      ((fun r : ℝ => Real.sqrt r) ∘
        (fun n => ∫ x, (uAvg n x - h x) ^ 2 ∂μ)) atTop (𝓝 0)
    simpa only [Function.comp_apply, Real.sqrt_zero] using hsqrt
  have hDiffMem : ∀ n, MemLp (fun x => uAvg n x - h x) 2 μ := by
    intro n
    exact (hAvgUMem n).sub hmem
  have hNormEq (n : ℕ) :
      eLpNorm (fun x => uAvg n x - h x) 2 μ =
        ENNReal.ofReal (Real.sqrt
          (∫ x, (uAvg n x - h x) ^ 2 ∂μ)) :=
    kineticSoftTimeAveragedEnergy_eLpNormSqSqrt μ _ (hDiffMem n)
  have hNormTendsto : Tendsto
      (fun n => eLpNorm (fun x => uAvg n x - h x) 2 μ) atTop (𝓝 0) := by
    have hEq : (fun n => eLpNorm (fun x => uAvg n x - h x) 2 μ) =ᶠ[atTop]
        (fun n => ENNReal.ofReal
          (Real.sqrt (∫ x, (uAvg n x - h x) ^ 2 ∂μ))) :=
      Filter.Eventually.of_forall hNormEq
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hRootTendsto
    have h' := Tendsto.congr' hEq.symm h
    simpa only [ENNReal.ofReal_zero] using h'
  have huLpTendsto : Tendsto uLp atTop (𝓝 hLp) := by
    change Tendsto (fun n => (hAvgUMem n).toLp (uAvg n)) atTop
      (𝓝 (hmem.toLp h))
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (f := uAvg) hAvgUMem h hmem).2 hNormTendsto
  have hnorm_sq (n : ℕ) :
      ‖gLp n‖ ^ 2 = ∫ x, ‖Gavg n x‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hco : gLp n =ᵐ[μ] Gavg n := by
      simpa [gLp] using (hAvgGrad n).2.coeFn_toLp
    apply integral_congr_ae
    filter_upwards [hco] with x hx
    rw [hx, real_inner_self_eq_norm_sq]
  obtain ⟨Cbound, hCbound⟩ := hBound
  let R : ℝ := Real.sqrt (max 0 Cbound)
  have hgBound : ∀ n, ‖gLp n‖ ≤ R := by
    intro n
    have hsq : ‖gLp n‖ ^ 2 ≤ max 0 Cbound := by
      rw [hnorm_sq]
      exact (hCbound n).trans (le_max_right 0 Cbound)
    dsimp [R]
    nlinarith [Real.sq_sqrt (le_max_left 0 Cbound),
      Real.sqrt_nonneg (max 0 Cbound),
      sq_nonneg (‖gLp n‖ - Real.sqrt (max 0 Cbound))]
  have hReflexive : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hWeakCompact : IsCompact
      (toWeakSpace ℝ H '' Metric.closedBall (0 : H) R) :=
    TauCeti.isCompact_toWeakSpace_closedBall hReflexive 0 R
  have hWeakSeqCompact : IsSeqCompact
      (toWeakSpace ℝ H '' Metric.closedBall (0 : H) R) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hWeakCompact
  have hweakMem : ∀ n,
      toWeakSpace ℝ H (gLp n) ∈
        toWeakSpace ℝ H '' Metric.closedBall (0 : H) R := by
    intro n
    exact ⟨gLp n, by simpa [Metric.mem_closedBall, dist_eq_norm] using hgBound n,
      rfl⟩
  obtain ⟨z, hz, κ, hκ, hweakSubseq⟩ :=
    hWeakSeqCompact.subseq_of_frequently_in (Filter.Eventually.of_forall hweakMem).frequently
  obtain ⟨gLimit, hgLimitBall, hzgLimit⟩ := hz
  have hweak : Tendsto
      (fun n => toWeakSpace ℝ H (gLp (κ n))) atTop
      (𝓝 (toWeakSpace ℝ H gLimit)) := by
    rw [hzgLimit]
    change Tendsto ((fun n => toWeakSpace ℝ H (gLp n)) ∘ κ) atTop (𝓝 z)
    exact hweakSubseq
  let Gh : GKEK.Phase d → GKEK.Pos d := fun x => gLimit x
  have hGhMem : MemLp Gh 2 μ := by
    simpa [Gh] using Lp.memLp gLimit
  have hVolAC : volume ≪ μ := by
    simpa [μ] using kineticSoftTimeAveragedEnergyVolumeAbsolutelyContinuousGibbs U ε hUlip
  have hGhMeas : AEStronglyMeasurable Gh volume :=
    hGhMem.aestronglyMeasurable.mono_ac hVolAC
  have hGhMeasUniv : AEStronglyMeasurable Gh (volume.restrict Set.univ) := by
    simpa [Measure.restrict_univ] using hGhMeas
  have hLocalMemLp (f : GKEK.Phase d → GKEK.Pos d)
      (hf : MemLp f 2 μ) : GKEK.LocallyMemLpOn volume Set.univ f := by
    intro K hK _
    obtain ⟨cK, hcK, hKmeas⟩ :=
      kineticSoftTimeAveragedEnergyVolumeGibbsCompact U ε hε hUlip K hK
    exact hf.of_measure_le_smul hcK hKmeas
  have hHLocal : GKEK.LocallyMemLpOn volume Set.univ h := by
    intro K hK _
    obtain ⟨cK, hcK, hKmeas⟩ :=
      kineticSoftTimeAveragedEnergyVolumeGibbsCompact U ε hε hUlip K hK
    exact hmem.of_measure_le_smul hcK hKmeas
  have hGhLocal := hLocalMemLp Gh hGhMem
  have hGhWeak : HasWeakMomentumGradientOn Set.univ h Gh := by
    refine ⟨isOpen_univ, hGhMeasUniv, hHLocal, hGhLocal, ?_⟩
    intro φ hφ hφsupport i
    obtain ⟨hPtest, hPsupport⟩ :=
      kineticSoftTimeAveragedEnergy_phaseMomentumPartialTest φ hφ i
    let ρ : GKEK.Phase d → ℝ := GKEK.gibbsDensity U ε
    let b : GKEK.Phase d → ℝ := GKEK.phaseMomentumPartial φ i
    let q : GKEK.Phase d → ℝ := fun x => b x / ρ x
    let e : GKEK.Pos d := EuclideanSpace.single i 1
    let v : GKEK.Phase d → GKEK.Pos d := fun x => (φ x / ρ x) • e
    have hρcont : Continuous ρ := by
      have hU : Continuous U := hUlip.continuous
      have hq : Continuous (fun x : GKEK.Phase d => x.q) :=
        WithLp.continuous_fst 2 _ _
      have hp : Continuous (fun x : GKEK.Phase d => x.p) :=
        WithLp.continuous_snd 2 _ _
      have hham : Continuous (GKEK.ham U) := by
        unfold GKEK.ham
        exact (hU.comp hq).add (((continuous_norm.comp hp).pow 2).div_const 2)
      change Continuous (fun x => Real.exp (-GKEK.ham U x / ε))
      exact Real.continuous_exp.comp (hham.neg.div_const ε)
    have hρpos (x : GKEK.Phase d) : 0 < ρ x := by
      change 0 < Real.exp (-GKEK.ham U x / ε)
      exact Real.exp_pos _
    have hbcont : Continuous b := hPtest.1.continuous
    have hqcont : Continuous q := hbcont.div hρcont (fun x => ne_of_gt (hρpos x))
    have hqsupport : HasCompactSupport q := by
      apply HasCompactSupport.of_support_subset_isCompact hφ.2
      intro x hx
      have hbx : b x ≠ 0 := by
        intro hb0
        apply hx
        simp [q, hb0]
      exact hPsupport (subset_tsupport b (Function.mem_support.mpr hbx))
    have hqTop : MemLp q (⊤ : ℝ≥0∞) volume :=
      hqcont.memLp_top_of_hasCompactSupport hqsupport volume
    have hq2 : MemLp q 2 volume := hqcont.memLp_of_hasCompactSupport hqsupport
    have hqμ : MemLp q 2 μ := hq2.mono_measure
      (kineticSoftTimeAveragedEnergyGibbsLeVolume U ε hε hU0)
    have hvcont : Continuous v := by
      dsimp [v]
      exact (hφ.1.continuous.div hρcont (fun x => ne_of_gt (hρpos x))).smul
        continuous_const
    have hvsupport : HasCompactSupport v := by
      apply HasCompactSupport.of_support_subset_isCompact hφ.2
      intro x hx
      have hφx : φ x ≠ 0 := by
        intro hzero
        apply hx
        simp [v, hzero]
      exact subset_tsupport φ hφx
    have hvTop : MemLp v (⊤ : ℝ≥0∞) volume :=
      hvcont.memLp_top_of_hasCompactSupport hvsupport volume
    have hv2 : MemLp v 2 volume := hvcont.memLp_of_hasCompactSupport hvsupport
    have hvμ : MemLp v 2 μ := hv2.mono_measure
      (kineticSoftTimeAveragedEnergyGibbsLeVolume U ε hε hU0)
    let qLp : HS := hqμ.toLp q
    let vLp : H := hvμ.toLp v
    let Fscalar : StrongDual ℝ HS := InnerProductSpace.toDual ℝ HS qLp
    let Fvector : StrongDual ℝ H := InnerProductSpace.toDual ℝ H vLp
    have hscalarPair (f : GKEK.Phase d → ℝ) (hf : MemLp f 2 μ) :
        Fscalar (hf.toLp f) = ∫ x, q x * f x ∂μ := by
      change inner ℝ qLp (hf.toLp f) = _
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hqμ.coeFn_toLp, hf.coeFn_toLp] with x hq hf
      rw [hq, hf, Real.inner_apply]
    have hvectorPair (F : GKEK.Phase d → GKEK.Pos d)
        (hF : MemLp F 2 μ) :
        Fvector (hF.toLp F) = ∫ x, (φ x / ρ x) * F x i ∂μ := by
      change inner ℝ vLp (hF.toLp F) = _
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hvμ.coeFn_toLp, hF.coeFn_toLp] with x hv hF
      rw [hv, hF, inner_smul_left]
      simp [e, EuclideanSpace.inner_single_left]
    have hscalarToVolume (f : GKEK.Phase d → ℝ) :
        (∫ x, q x * f x ∂μ) = ∫ x, f x * b x ∂volume := by
      rw [kineticSoftTimeAveragedEnergyGibbsDensityIntegral U ε hUlip
        (fun x => q x * f x)]
      apply integral_congr_ae
      filter_upwards [] with x
      have hρx : ρ x ≠ 0 := (hρpos x).ne'
      change ρ x * (b x / ρ x * f x) = f x * b x
      field_simp [hρx]
    have hvectorToVolume (F : GKEK.Phase d → GKEK.Pos d) :
        (∫ x, (φ x / ρ x) * F x i ∂μ) =
          ∫ x, F x i * φ x ∂volume := by
      rw [kineticSoftTimeAveragedEnergyGibbsDensityIntegral U ε hUlip
        (fun x => (φ x / ρ x) * F x i)]
      apply integral_congr_ae
      filter_upwards [] with x
      have hρx : ρ x ≠ 0 := (hρpos x).ne'
      change ρ x * (φ x / ρ x * F x i) = F x i * φ x
      field_simp [hρx]
    have hidentity (n : ℕ) :
        Fscalar (uLp (κ n)) = -Fvector (gLp (κ n)) := by
      have hweakTest := (hAvgGrad (κ n)).1.2.2.2.2 φ hφ
        (by intro x hx; exact Set.mem_univ x) i
      calc
        _ = ∫ x, q x * uAvg (κ n) x ∂μ :=
          hscalarPair (uAvg (κ n)) (hAvgUMem (κ n))
        _ = ∫ x, uAvg (κ n) x * b x ∂volume := hscalarToVolume _
        _ = -∫ x, Gavg (κ n) x i * φ x ∂volume := by
          simpa [uAvg, b, GKEK.phaseMomentumPartial,
            MeasureTheory.setIntegral_univ] using hweakTest
        _ = -Fvector (gLp (κ n)) := by
          rw [hvectorPair (Gavg (κ n)) ((hAvgGrad (κ n)).2)]
          congr 1
          exact (hvectorToVolume (Gavg (κ n))).symm
    have hκTendsto : Tendsto κ atTop atTop := hκ.tendsto_atTop
    have huSubseq : Tendsto (fun n => uLp (κ n)) atTop (𝓝 hLp) :=
      huLpTendsto.comp hκTendsto
    have hleftLimit : Tendsto (fun n => Fscalar (uLp (κ n))) atTop
        (𝓝 (Fscalar hLp)) := (Fscalar.continuous.tendsto hLp).comp huSubseq
    have hrightLimit : Tendsto (fun n => Fvector (gLp (κ n))) atTop
        (𝓝 (Fvector gLimit)) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak) Fvector
    have hrightNegLimit : Tendsto (fun n => -Fvector (gLp (κ n))) atTop
        (𝓝 (-Fvector gLimit)) := hrightLimit.neg
    have hpairLimit := tendsto_nhds_unique
      (by
        have hEq : (fun n => Fscalar (uLp (κ n))) =
            fun n => -Fvector (gLp (κ n)) := funext hidentity
        rw [hEq] at hleftLimit
        exact hleftLimit)
      hrightNegLimit
    have hleftPair : Fscalar hLp = ∫ x, q x * h x ∂μ := by
      simpa [hLp] using hscalarPair h hmem
    have hrightPair : Fvector gLimit =
        ∫ x, (φ x / ρ x) * Gh x i ∂μ := by
      have htoLp : (hGhMem.toLp Gh : H) = gLimit := by
        exact Lp.toLp_coeFn gLimit hGhMem
      rw [← htoLp]
      simpa [Gh] using hvectorPair Gh hGhMem
    have hscalarEquation :
        (∫ x, q x * h x ∂μ) =
          -(∫ x, (φ x / ρ x) * Gh x i ∂μ) := by
      rw [← hleftPair, ← hrightPair]
      exact hpairLimit
    rw [hscalarToVolume h, hvectorToVolume Gh] at hscalarEquation
    simpa [b] using hscalarEquation
  refine ⟨Gh, hGhWeak, hGhMem, κ, hκ, ?_⟩
  intro V hV
  let vLp : H := hV.toLp V
  let F : StrongDual ℝ H := InnerProductSpace.toDual ℝ H vLp
  have hpair (Ffun : GKEK.Phase d → GKEK.Pos d) (hF : MemLp Ffun 2 μ) :
      F (hF.toLp Ffun) = ∫ x, inner ℝ (Ffun x) (V x) ∂μ := by
    change inner ℝ vLp (hF.toLp Ffun) = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hV.coeFn_toLp, hF.coeFn_toLp] with x hV hF
    rw [hV, hF, real_inner_comm]
  have hweak' : Tendsto
      (fun n => toWeakSpace ℝ H (gLp (κ n))) atTop
      (𝓝 (toWeakSpace ℝ H gLimit)) := hweak
  have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak') F
  have hEq (n : ℕ) : F (gLp (κ n)) =
      ∫ x, inner ℝ (Gavg (κ n) x) (V x) ∂μ := by
    simpa using hpair (Gavg (κ n)) ((hAvgGrad (κ n)).2)
  have hlim : F gLimit = ∫ x, inner ℝ (Gh x) (V x) ∂μ := by
    have htoLp : (hGhMem.toLp Gh : H) = gLimit := Lp.toLp_coeFn gLimit hGhMem
    rw [← htoLp]
    simpa [Gh] using hpair Gh hGhMem
  have hEvalF : Tendsto (fun n => F (gLp (κ n))) atTop
      (𝓝 (∫ x, inner ℝ (Gh x) (V x) ∂μ)) := by
    simpa only [hlim] using heval
  have hEqEventually : (fun n => F (gLp (κ n))) =ᶠ[atTop]
      (fun n => ∫ x, inner ℝ (Gavg (κ n) x) (V x)
        ∂GKEK.gibbs U ε) := by
    filter_upwards [] with n
    simpa [μ] using hEq n
  exact Tendsto.congr' hEqEventually hEvalF

set_option linter.style.haveILetI false in
/-- The time averaged energy step in the proof of Lemma (ca:lem:kinetic-soft). The fixed-penalty
evolutions have finite unit-window kinetic energy, and their time averages converge strongly in
Gibbs `L²` with a weakly convergent subsequence of momentum gradients. -/
theorem kineticSoftTimeAveragedEnergy {d : ℕ}
    (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (k : {r : ℝ // 0 < r})
    (u uStar : ℝ → GKEK.Phase d → ℝ) (h : GKEK.Phase d → ℝ)
    (hpen : IsKineticParabolicPenalty hd U hUlip hU0 hUconf γ ε A B hAB k u uStar)
    (hcont : ContinuousOn (Function.uncurry u)
      (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))))
    (hmon : ∀ t s, 0 < t → 0 < s → ∀ x,
      0 ≤ u t x ∧ u t x ≤ u (t + s) x ∧ u (t + s) x ≤ 1)
    (_hpoint : ∀ x, Tendsto (fun t => u t x) atTop (𝓝 (h x)))
    (hL2 : Tendsto (fun t => ∫ x, (u t x - h x) ^ 2 ∂GKEK.gibbs U ε)
      atTop (𝓝 0))
    (hmem : MemLp h (2 : ℝ≥0∞) (GKEK.gibbs U ε)) :
    ∃ Gsp : ℝ × GKEK.Phase d → GKEK.Pos d,
      HasWeakMomentumGradientSpacetimeOn
        (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)))
        (Function.uncurry u) Gsp ∧
      (∀ T, 0 < T → MemLp Gsp (2 : ℝ≥0∞)
        ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))) ∧
      ∃ Gh : GKEK.Phase d → GKEK.Pos d,
        HasWeakMomentumGradientOn Set.univ h Gh ∧
        MemLp Gh (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧
        (∀ T, 0 < T →
          ∫ t in Icc T (T + 1),
            GKEK.kineticEnergy U γ ε (fun x => Gsp (t, x)) ∂volume ≤
              k.1 * ENNReal.toReal (GKEK.gibbs U ε A.1)) ∧
        Tendsto
          (fun T => ∫ x,
            ((∫ t in Icc T (T + 1), u t x ∂volume) - h x) ^ 2
              ∂GKEK.gibbs U ε) atTop (𝓝 0) ∧
        ∃ Tseq : ℕ → ℝ, Tendsto Tseq atTop atTop ∧
          ∃ Gavg : ℕ → GKEK.Phase d → GKEK.Pos d,
            (∀ n,
              HasWeakMomentumGradientOn Set.univ
                (fun x => ∫ t in Icc (Tseq n) (Tseq n + 1), u t x ∂volume)
                (Gavg n) ∧
              MemLp (Gavg n) (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧
              ∫ x, ‖Gavg n x‖ ^ 2 ∂GKEK.gibbs U ε ≤
                ∫ t in Icc (Tseq n) (Tseq n + 1),
                  ∫ x, ‖Gsp (t, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume) ∧
            ∃ κ : ℕ → ℕ, StrictMono κ ∧
              ∀ V : GKEK.Phase d → GKEK.Pos d,
                MemLp V (2 : ℝ≥0∞) (GKEK.gibbs U ε) →
                Tendsto
                  (fun n => ∫ x, inner ℝ (Gavg (κ n) x) (V x)
                    ∂GKEK.gibbs U ε)
                  atTop
                  (𝓝 (∫ x, inner ℝ (Gh x) (V x) ∂GKEK.gibbs U ε)) := by
  classical
  let f : GKEK.Phase d → ℝ := fun _ => 0
  let g : ℝ × GKEK.Phase d → ℝ := fun z =>
    k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2
  let κabs : GKEK.Phase d → ℝ := fun x =>
    k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x
  have hsp := kineticSoftTimeAveragedEnergySpacetimeGradient
    hd U hUlip hU0 hUconf γ ε hγ hε A B hAB k u uStar hpen
  obtain ⟨Gsp, hGspWeak, hGspMem⟩ := hsp
  have hwindow := kineticSoftTimeAveragedEnergyUnitWindowBound
    hd U hUlip hU0 hUconf γ ε hγ hε A B hAB k u uStar hpen hmon
    Gsp hGspWeak hGspMem
  have hAvgL2 := kineticSoftTimeAveragedEnergyAverageL2Limit
    hd U hUlip hU0 hUconf γ ε hγ hε A B hAB k u uStar h hpen hcont hL2 hmem
  let Tseq : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hTseq : Tendsto Tseq atTop atTop := by
    dsimp [Tseq]
    exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hTpos (n : ℕ) : 0 < Tseq n := by
    dsimp [Tseq]
    positivity
  have hAvgUMem : ∀ n, MemLp
      (fun x => ∫ t in Icc (Tseq n) (Tseq n + 1), u t x ∂volume)
      2 (GKEK.gibbs U ε) := by
    intro n
    let S : ℝ := Tseq n + 1
    have hS : 0 < S := by dsimp [S]; linarith [hTpos n]
    have hstrip := kineticSoftPenaltyLionsFiniteStripOutput
      hd U hUlip hU0 hUconf γ ε S hγ hε hS A B hAB k u uStar hpen
    rcases hstrip with ⟨_, _, hgraph, _, _, _, _⟩
    obtain ⟨_, hu₂, _, _⟩ := hgraph
    let μ : Measure (GKEK.Phase d) := GKEK.gibbs U ε
    letI instKineticSoftTimeAveragedEnergyAverageGibbsSFinite : SFinite μ := by
      dsimp [μ, GKEK.gibbs]
      infer_instance
    have havg := kineticSoftTimeAveragedEnergyAverageLp μ S 0 (Tseq n)
      (Tseq n + 1) (by linarith [hTpos n]) (by norm_num) le_rfl
      (Function.uncurry u) (by simpa [S, μ] using hu₂)
    obtain ⟨H, hH, hHeq, _⟩ := havg
    have hHeq' : H =ᵐ[μ]
        (fun x => ∫ t in Icc (Tseq n) (Tseq n + 1), u t x ∂volume) := by
      filter_upwards [hHeq] with x hx
      exact hx
    have hH' : MemLp H 2 μ := by simpa using hH
    have hW : MemLp
        (fun x => ∫ t in Icc (Tseq n) (Tseq n + 1), u t x ∂volume) 2 μ :=
      (memLp_congr_ae hHeq').1 hH'
    simpa [μ] using hW
  have hAvgData : ∀ n, ∃ Gavg : GKEK.Phase d → GKEK.Pos d,
      HasWeakMomentumGradientOn Set.univ
        (fun x => ∫ t in Icc (Tseq n) (Tseq n + 1), u t x ∂volume) Gavg ∧
      MemLp Gavg (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧
      ∫ x, ‖Gavg x‖ ^ 2 ∂GKEK.gibbs U ε ≤
        ∫ t in Icc (Tseq n) (Tseq n + 1),
          ∫ x, ‖Gsp (t, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume := by
    intro n
    have hT' : 0 < Tseq n + 1 := by linarith [hTpos n]
    have huTop := kineticSoftTimeAveragedEnergyStripUtop
      hd U hUlip hU0 hUconf γ ε hγ hε A B hAB k u uStar hpen
      (Tseq n) (hTpos n)
    exact kineticSoftTimeAveragedEnergyAverageWeakGradient
      U hUlip hU0 ε (Tseq n) hε (hTpos n) u huTop Gsp
      (hGspMem (Tseq n + 1) hT') hGspWeak
  choose Gavg hAvgData using hAvgData
  have hAvgGrad : ∀ n,
      HasWeakMomentumGradientOn Set.univ
        (fun x => ∫ t in Icc (Tseq n) (Tseq n + 1), u t x ∂volume)
          (Gavg n) ∧
      MemLp (Gavg n) (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
    intro n
    exact ⟨(hAvgData n).1, (hAvgData n).2.1⟩
  let Cbound : ℝ :=
    k.1 * ENNReal.toReal (GKEK.gibbs U ε A.1) / (γ * ε)
  have hGavgBound : ∀ n,
      ∫ x, ‖Gavg n x‖ ^ 2 ∂GKEK.gibbs U ε ≤ Cbound := by
    intro n
    have hwindow' := hwindow (Tseq n) (hTpos n)
    have hEnergyEq :
        (∫ t in Icc (Tseq n) (Tseq n + 1),
          GKEK.kineticEnergy U γ ε (fun x => Gsp (t, x)) ∂volume) =
        γ * ε * (∫ t in Icc (Tseq n) (Tseq n + 1),
          ∫ x, ‖Gsp (t, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume) := by
      simp [GKEK.kineticEnergy, integral_const_mul]
    rw [hEnergyEq] at hwindow'
    have hpos : 0 < γ * ε := mul_pos hγ hε
    change (∫ x, ‖Gavg n x‖ ^ 2 ∂GKEK.gibbs U ε) ≤ Cbound
    calc
      _ ≤ ∫ t in Icc (Tseq n) (Tseq n + 1),
            ∫ x, ‖Gsp (t, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume :=
        (hAvgData n).2.2
      _ ≤ Cbound := by
        rw [le_div_iff₀ hpos]
        change (∫ t in Icc (Tseq n) (Tseq n + 1),
            ∫ x, ‖Gsp (t, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume) * (γ * ε) ≤
          k.1 * ENNReal.toReal (GKEK.gibbs U ε A.1)
        nlinarith [hwindow']
  have hWeakLimit := kineticSoftTimeAveragedEnergyWeakLimit
    U hUlip hU0 hUconf ε hε u h hmem Tseq hTseq Gavg hAvgUMem hAvgGrad
    hAvgL2 ⟨Cbound, hGavgBound⟩
  rcases hWeakLimit with ⟨Gh, hGhWeak, hGhMem, hSubseq⟩
  rcases hSubseq with ⟨κ, hκ, hWeakConv⟩
  refine ⟨Gsp, hGspWeak, hGspMem, Gh, hGhWeak, hGhMem, hwindow,
    hAvgL2, Tseq, hTseq, Gavg, hAvgData, κ, hκ, ?_⟩
  exact hWeakConv

end GKEK.Internal.Capacity

end
