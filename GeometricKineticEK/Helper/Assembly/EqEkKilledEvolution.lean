/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.ItemCauchyExistence
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionKilledData
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionPositiveTimeHolder
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.IsPenalizedSolution
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-! # Cauchy evolution killed at a terminal -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Distributions Laplacian

namespace GKEK.Internal.Assembly

private instance instAssemblyEkKilledGibbsSFinite {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) : SFinite (GKEK.gibbs U ε) := by
  rw [GKEK.gibbs]
  infer_instance

private theorem existenceSpecialization_partialEqLineDeriv {d : ℕ}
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
      apply Prod.ext <;> simp [direction, GKEK.Phase.mk, GKEK.Phase.q,
        GKEK.Phase.p, e, WithLp.ofLp_add, WithLp.ofLp_smul]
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
private theorem existenceSpecialization_locallyIntegrableOfLocallyMemLp {d : ℕ}
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D) (f : ℝ × GKEK.Phase d → β)
    (hf : GKEK.LocallyMemLpOn volume D f) : LocallyIntegrableOn f D volume := by
  apply (locallyIntegrableOn_iff
    (hs := ⟨D, Set.univ, hD, isClosed_univ, by simp⟩)).2
  intro K hKD hK
  haveI instAssemblyExistenceSpecializationFiniteRestrict :
      IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKD).integrable (by norm_num)

private theorem existenceSpecialization_coordinateLocallyMemLp {d : ℕ}
    (D : Set (ℝ × GKEK.Phase d)) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.LocallyMemLpOn volume D G) (i : Fin d) :
    GKEK.LocallyMemLpOn volume D (fun z => G z i) := by
  intro K hK hKD
  let coord : GKEK.Pos d →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hcoord := (hG K hK hKD).continuousLinearMap_comp coord
  simpa [coord, EuclideanSpace.proj, PiLp.proj_apply] using hcoord

private theorem existenceSpecialization_weakMomentumLine {d : ℕ}
    (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    (u : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hu : GKEK.LocallyMemLpOn volume D u) (hG : GKEK.LocallyMemLpOn volume D G)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn D u G) (i : Fin d) :
    TauCeti.HasWeakLineDerivOn volume ⟨D, hD⟩ u (fun z => G z i)
      (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
  have huLoc := existenceSpecialization_locallyIntegrableOfLocallyMemLp D hD u hu
  have hGCoordMem := existenceSpecialization_coordinateLocallyMemLp D G hG i
  have hGCoordLoc := existenceSpecialization_locallyIntegrableOfLocallyMemLp D hD
    (fun z => G z i) hGCoordMem
  apply (TauCeti.hasWeakLineDerivOn_iff_testFunction (μ := volume)
    (Ω := ⟨D, hD⟩) (u := u) (u' := fun z => G z i)
    (v := (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))).2)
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
        have hpart := existenceSpecialization_partialEqLineDeriv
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

private theorem existenceSpecialization_weakGradientAeEq {d : ℕ}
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
    exact (existenceSpecialization_weakMomentumLine D hD u G₁ hu hG₁ hweak₁ i).ae_eq
      (existenceSpecialization_weakMomentumLine D hD u G₂ hu hG₂ hweak₂ i)
  filter_upwards [ae_all_iff.2 hcoord] with z hz
  ext i
  exact hz i

private theorem existenceSpecialization_restrictWeakGradient {d : ℕ}
    (D₁ D₂ : Set (ℝ × GKEK.Phase d)) (hD₁ : IsOpen D₁)
    (hsub : D₁ ⊆ D₂) (u : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn D₂ u G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn D₁ u G := by
  rcases hweak with ⟨_, hGmeas, huLoc, hGLoc, hIBP⟩
  refine ⟨hD₁, ?_, ?_, ?_, ?_⟩
  · have hle : volume.restrict D₁ ≤ volume.restrict D₂ :=
      Measure.restrict_mono_set volume hsub
    exact hGmeas.mono_measure hle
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
    have hψzero (z : ℝ × GKEK.Phase d) (hz : z ∉ D₁) : ψ z = 0 := by
      by_contra hne
      exact hz (hψD (subset_tsupport ψ (by simpa [Function.mem_support] using hne)))
    have hleft (z : ℝ × GKEK.Phase d) (hz : z ∉ D₁) :
        u z * GKEK.spacetimeMomentumPartial ψ i z = 0 := by
      rw [hpartialZero z hz]
      ring
    have hright (z : ℝ × GKEK.Phase d) (hz : z ∉ D₁) :
        G z i * ψ z = 0 := by rw [hψzero z hz, mul_zero]
    have hleftEq : ∫ z in D₂, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume =
        ∫ z in D₁, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume := by
      calc
        ∫ z in D₂, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume =
            ∫ z, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume :=
          setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun z hz => hleft z (fun h => hz (hsub h)))
        _ = ∫ z in D₁, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun z hz => hleft z hz)).symm
    have hrightEq : ∫ z in D₂, G z i * ψ z ∂volume =
        ∫ z in D₁, G z i * ψ z ∂volume := by
      calc
        ∫ z in D₂, G z i * ψ z ∂volume = ∫ z, G z i * ψ z ∂volume :=
          setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun z hz => hright z (fun h => hz (hsub h)))
        _ = ∫ z in D₁, G z i * ψ z ∂volume :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun z hz => hright z hz)).symm
    rw [← hleftEq, ← hrightEq]
    exact hIBP ψ hψ (hψD.trans hsub) i

private theorem existenceSpecialization_weakGradientCongr {d : ℕ}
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

private theorem existenceSpecialization_measurableOnUniv {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (f : α → β) (hf : Measurable f) :
    GKEK.MeasurableOnDomain Set.univ f := by
  change Measurable (fun x : {x // x ∈ (Set.univ : Set α)} => f x.1)
  exact hf.comp measurable_subtype_coe

private theorem existenceSpecialization_measurableOnPositiveStrip {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (hf : Measurable f) :
    GKEK.MeasurableOnDomain (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) f := by
  change Measurable (fun z : {z : ℝ × GKEK.Phase d //
    z ∈ Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))} => f z.1)
  exact hf.comp measurable_subtype_coe

private theorem existenceSpecialization_productAE {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    (F : α × β → ℝ) (v : α → β → ℝ)
    (hF : Measurable F)
    (hv : AEStronglyMeasurable (Function.uncurry v) (μ.prod ν))
    (hSlice : ∀ᵐ a ∂μ, F ∘ (fun b => (a, b)) =ᵐ[ν] v a) :
    Function.uncurry (fun a b => F (a, b)) =ᵐ[μ.prod ν] Function.uncurry v := by
  let vM := AEStronglyMeasurable.mk (Function.uncurry v) hv
  have hvM : Measurable vM := hv.measurable_mk
  have hvAE : Function.uncurry v =ᵐ[μ.prod ν] vM := hv.ae_eq_mk
  have hvSection := MeasureTheory.Measure.ae_ae_eq_curry_of_prod hvAE
  have hsections : ∀ᵐ a ∂μ,
      F ∘ (fun b => (a, b)) =ᵐ[ν] (fun b => vM (a, b)) := by
    filter_upwards [hSlice, hvSection] with a hFa hVa
    change v a =ᵐ[ν] (fun b => vM (a, b)) at hVa
    exact hFa.trans hVa
  have hEqMeas : MeasurableSet {z : α × β | F z = vM z} :=
    measurableSet_eq_fun hF hvM
  have hEq := (MeasureTheory.Measure.ae_prod_iff_ae_ae hEqMeas).2 hsections
  filter_upwards [hEq, hvAE] with z hFz hvz
  exact hFz.trans hvz.symm

private theorem existenceSpecialization_continuityWithinIci
    {f : ℝ → ℝ} {T t₀ : ℝ} (hT : t₀ < T) :
    Tendsto f (𝓝[Set.Icc 0 T] t₀) (𝓝 0) →
      Tendsto f (𝓝[Set.Ici 0] t₀) (𝓝 0) := by
  intro hf
  have hevent : Set.Icc 0 T =ᶠ[𝓝 t₀] Set.Ici 0 := by
    filter_upwards [Iio_mem_nhds hT] with t ht
    simp only [Set.mem_Icc, Set.mem_Ici]
    constructor
    · intro h
      exact h.1
    · intro h
      exact ⟨h, le_of_lt ht⟩
  have hfilters : 𝓝[Set.Icc 0 T] t₀ = 𝓝[Set.Ici 0] t₀ :=
    nhdsWithin_eq_iff_eventuallyEqSet.mpr hevent
  simpa only [hfilters] using hf

set_option linter.style.haveILetI false in
private theorem existenceSpecialization_constantWeakGradient {d : ℕ}
    (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D) (a : ℝ) :
    GKEK.HasWeakMomentumGradientSpacetimeOn D (fun _ => a) (fun _ => 0) := by
  refine ⟨hD, aestronglyMeasurable_const, ?_, ?_, ?_⟩
  · intro K hK hKD
    haveI instAssemblyExistenceSpecializationConstFinite : IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa using hK.measure_lt_top⟩
    exact memLp_const a
  · intro K hK hKD
    haveI instAssemblyExistenceSpecializationConstFinite : IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa using hK.measure_lt_top⟩
    exact memLp_const 0
  · intro ψ hψ hψD i
    let v : ℝ × GKEK.Phase d :=
      (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))
    let φ : 𝓓(⟨D, hD⟩, ℝ) := ⟨ψ, hψ.1, hψ.2, hψD⟩
    have hline : TauCeti.HasWeakLineDerivOn volume ⟨D, hD⟩
        (fun _ : ℝ × GKEK.Phase d => a) (fun _ => (0 : ℝ)) v :=
      TauCeti.hasWeakLineDerivOn_const a
    have hid := hline.integral_lineDeriv_smul_eq_neg_integral_smul φ
    have hleft := TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
      (μ := volume) (Ω := ⟨D, hD⟩) (w := fun _ : ℝ × GKEK.Phase d => a) φ v
    have hright := TauCeti.setIntegral_smul_eq_integral_smul
      (μ := volume) (Ω := ⟨D, hD⟩) (w := fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) φ
    have hidSet := hid
    rw [← hleft, ← hright] at hidSet
    have hid' : ∫ z in D, lineDeriv ℝ ψ z v * a ∂volume =
        -∫ z in D, ψ z * (0 : ℝ) ∂volume := by
      change (∫ z in D, lineDeriv ℝ ψ z v * a ∂volume) =
        -(∫ z in D, ψ z * (0 : ℝ) ∂volume) at hidSet
      exact hidSet
    have hpartial : ∀ z, GKEK.spacetimeMomentumPartial ψ i z = lineDeriv ℝ ψ z v := by
      intro z
      change GKEK.spacetimeMomentumPartial ψ i z =
        lineDeriv ℝ ψ z (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))
      exact existenceSpecialization_partialEqLineDeriv ψ hψ.1 i z
    calc
      ∫ z in D, (fun _ : ℝ × GKEK.Phase d => a) z *
          GKEK.spacetimeMomentumPartial ψ i z ∂volume =
          ∫ z in D, lineDeriv ℝ ψ z v * a ∂volume := by
            apply setIntegral_congr_fun hD.measurableSet
            intro z hz
            change (fun _ : ℝ × GKEK.Phase d => a) z *
              GKEK.spacetimeMomentumPartial ψ i z = lineDeriv ℝ ψ z v * a
            rw [hpartial z]
            ring
      _ = -∫ z in D, ψ z * (0 : ℝ) ∂volume := by
        exact hid'
      _ = -∫ z in D, (fun _ : ℝ × GKEK.Phase d => (0 : GKEK.Pos d)) z i * ψ z ∂volume := by
        apply congrArg Neg.neg
        apply setIntegral_congr_fun hD.measurableSet
        intro z hz
        have hz0 : ((fun _ : ℝ × GKEK.Phase d => (0 : GKEK.Pos d)) z).ofLp i = 0 := by
          simp
        change ψ z * (0 : ℝ) =
          ((fun _ : ℝ × GKEK.Phase d => (0 : GKEK.Pos d)) z).ofLp i * ψ z
        rw [hz0]
        ring

private theorem existenceSpecialization_zeroSubsolution {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε T : ℝ) (hT : 0 < T)
    (κ : GKEK.Phase d → ℝ)
    (hκBound : GKEK.EssentiallyBoundedOn volume Set.univ κ)
    (hκNonneg : ∀ᵐ x ∂volume, 0 ≤ κ x) :
    GKEK.IsKineticCauchySubsolution .forward U γ ε T (fun _ => 0)
      (fun _ => 0) κ (fun _ _ => 0) := by
  let D : Set (ℝ × GKEK.Phase d) := Set.Ioo 0 T ×ˢ Set.univ
  have hD : IsOpen D := by dsimp [D]; exact isOpen_Ioo.prod isOpen_univ
  have hdata : GKEK.IsBoundedKineticCauchyData T (fun _ => (0 : ℝ))
      (fun _ => (0 : ℝ)) κ := by
    refine ⟨?_, ?_, hκBound, hκNonneg⟩
    · simp [GKEK.EssentiallyBoundedOn]
    · simp [GKEK.EssentiallyBoundedOn]
  have hweakGrad := existenceSpecialization_constantWeakGradient D hD 0
  have hadm : GKEK.KineticCauchyComparisonAdmissible U ε T
      (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) κ (fun _ _ => 0) := by
    refine ⟨hT, hdata, ?_, ?_, ?_, ?_⟩
    · change MemLp (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) ⊤
        (volume.restrict (Set.Icc 0 T ×ˢ Set.univ))
      exact MemLp.zero
    · refine ⟨fun _ => 0, ?_, ?_, hweakGrad⟩
      · exact MemLp.zero
      · exact MemLp.zero
    · refine ⟨?_, ?_⟩
      · intro t ht
        exact MemLp.zero
      · intro t ht
        simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ))
          (𝓝[Set.Icc 0 T] t) (𝓝 0))
    · simp
  refine ⟨hadm, ?_⟩
  intro ψ hψ hψD hψnonneg
  simp

private theorem existenceSpecialization_solutionComparisonClasses {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε T : ℝ)
    (f : GKEK.Phase d → ℝ) (κ : GKEK.Phase d → ℝ)
    (u : ℝ → GKEK.Phase d → ℝ)
    (hSol : GKEK.IsKineticCauchySolution .forward U γ ε T f
      (fun _ => 0) κ u) :
    GKEK.IsKineticCauchySubsolution .forward U γ ε T f (fun _ => 0) κ u ∧
      GKEK.IsKineticCauchySupersolution .forward U γ ε T f (fun _ => 0) κ u := by
  have hT : 0 < T := hSol.data.1
  have hadm : GKEK.KineticCauchyComparisonAdmissible U ε T f
      (fun _ => 0) κ u := by
    refine ⟨hT, hSol.data.2, hSol.bounded, hSol.graph,
      ⟨hSol.slice_L2, hSol.cont_L2⟩, hSol.initial⟩
  have hclasses (isSuper : Bool) :
      (if isSuper then
        GKEK.IsKineticCauchySupersolution .forward U γ ε T f (fun _ => 0) κ u
      else GKEK.IsKineticCauchySubsolution .forward U γ ε T f (fun _ => 0) κ u) := by
    cases isSuper
    · refine ⟨hadm, ?_⟩
      intro ψ hψ hψD hψnonneg
      have htest : GKEK.IsFiniteStripCauchyTest T ψ := by
        refine ⟨hψ, Set.disjoint_left.mpr ?_⟩
        intro z hz hzT
        rcases hψD hz with ⟨⟨_, hzTop⟩, _⟩
        rcases hzT with ⟨hzEq, _⟩
        have hzEq' : z.1 = T := by simpa using hzEq
        rw [hzEq'] at hzTop
        exact (lt_irrefl T) hzTop
      have hψzero (x : GKEK.Phase d) : ψ (0, x) = 0 := by
        by_contra hne
        have hmem := subset_tsupport ψ (Function.mem_support.mpr hne)
        have hmemIoo := hψD hmem
        exact (lt_irrefl (0 : ℝ)) hmemIoo.1.1
      have hinit : ∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε = 0 := by
        simp [hψzero]
      have hweak := hSol.weak ψ htest
      rw [hinit] at hweak
      have hsource : ∫ t in Set.Ioo 0 T, ∫ x, (0 : ℝ) * ψ (t, x)
          ∂GKEK.gibbs U ε ∂volume = 0 := by simp
      rw [hsource] at hweak
      simpa [GKEK.gibbsAdjointTestOperator] using le_of_eq hweak
    · refine ⟨hadm, ?_⟩
      intro ψ hψ hψD hψnonneg
      have htest : GKEK.IsFiniteStripCauchyTest T ψ := by
        refine ⟨hψ, Set.disjoint_left.mpr ?_⟩
        intro z hz hzT
        rcases hψD hz with ⟨⟨_, hzTop⟩, _⟩
        rcases hzT with ⟨hzEq, _⟩
        have hzEq' : z.1 = T := by simpa using hzEq
        rw [hzEq'] at hzTop
        exact (lt_irrefl T) hzTop
      have hψzero (x : GKEK.Phase d) : ψ (0, x) = 0 := by
        by_contra hne
        have hmem := subset_tsupport ψ (Function.mem_support.mpr hne)
        have hmemIoo := hψD hmem
        exact (lt_irrefl (0 : ℝ)) hmemIoo.1.1
      have hinit : ∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε = 0 := by
        simp [hψzero]
      have hweak := hSol.weak ψ htest
      rw [hinit] at hweak
      have hsource : ∫ t in Set.Ioo 0 T, ∫ x, (0 : ℝ) * ψ (t, x)
          ∂GKEK.gibbs U ε ∂volume = 0 := by simp
      rw [hsource] at hweak
      simpa [GKEK.gibbsAdjointTestOperator] using ge_of_eq hweak
  exact ⟨hclasses false, hclasses true⟩

private theorem existenceSpecialization_nonnegativeAE {d : ℕ}
    (hd : 0 < d) (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (f : GKEK.Phase d → ℝ) (κ : GKEK.Phase d → ℝ)
    (hκBound : GKEK.EssentiallyBoundedOn volume Set.univ κ)
    (hκNonneg : ∀ᵐ x ∂volume, 0 ≤ κ x)
    (u : ℝ → GKEK.Phase d → ℝ)
    (hSol : GKEK.Internal.Wells.kineticCauchySolution .forward U hUlip
      hU0 hConf γ hγ ε hε f (fun _ => 0) κ u)
    (hfNonneg : ∀ x, 0 ≤ f x) :
    ∀ t ≥ 0, 0 ≤ᵐ[GKEK.gibbs U ε] u t := by
  intro t ht
  by_cases ht0 : t = 0
  · subst t
    have hstrip := hSol.2.2.2.2.2.2.2 1 (by norm_num)
    have hinit := hstrip.initial
    filter_upwards [hinit] with x hx
    rw [hx]
    exact hfNonneg x
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    let T := t + 1
    have hT : 0 < T := by dsimp [T]; linarith
    have htT : t ∈ Set.Icc 0 T := by
      refine ⟨ht, ?_⟩
      dsimp [T]
      linarith
    have hstrip := hSol.2.2.2.2.2.2.2 T hT
    have hclasses := existenceSpecialization_solutionComparisonClasses
      U γ ε T f κ u hstrip
    have hzero := existenceSpecialization_zeroSubsolution U γ ε T hT κ
      hκBound hκNonneg
    have hf0 : ∀ᵐ x ∂GKEK.gibbs U ε, (fun _ : GKEK.Phase d => (0 : ℝ)) x ≤ f x := by
      filter_upwards [] with x
      exact hfNonneg x
    have hg0 : ∀ᵐ z ∂((volume.restrict (Set.Ioo 0 T)).prod
        (GKEK.gibbs U ε)), (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) z ≤ 0 := by
      filter_upwards [] with z
      exact le_rfl
    have hcmp := GKEK.Internal.Cauchy.pdeKineticEvolutionComparison
      (Nat.succ_le_iff.mpr hd) U γ ε T hγ hε hT hUlip hU0 hConf
      (fun _ => 0) f (fun _ => 0) (fun _ => 0) κ (fun _ _ => 0) u
      hzero hclasses.2 hf0 hg0
    have hle := hcmp t htT
    filter_upwards [hle] with x hx
    exact hx

private theorem existenceSpecialization_volumeAbsolutelyContinuousGibbs {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U) :
    volume ≪ GKEK.gibbs U ε := by
  have hρcont : Continuous (GKEK.gibbsDensity U ε) := by
    have hU : Continuous U := hUlip.continuous
    have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        (WithLp.ofLp x).1)
      fun_prop
    have hp : Continuous (fun x : GKEK.Phase d => ‖x.p‖) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        ‖(WithLp.ofLp x).2‖)
      fun_prop
    have hham : Continuous (GKEK.ham U) := by
      unfold GKEK.ham
      exact (hU.comp hq).add (((continuous_pow 2).comp hp).div_const 2)
    unfold GKEK.gibbsDensity
    exact Real.continuous_exp.comp (hham.neg.div_const ε)
  have hρ : AEMeasurable
      (fun x : GKEK.Phase d => ENNReal.ofReal (GKEK.gibbsDensity U ε x)) volume :=
    (ENNReal.continuous_ofReal.comp hρcont).measurable.aemeasurable
  have hρpos : ∀ᵐ x ∂volume,
      ENNReal.ofReal (GKEK.gibbsDensity U ε x) ≠ 0 := by
    filter_upwards with x
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    unfold GKEK.gibbsDensity
    exact Real.exp_pos _
  rw [GKEK.gibbs]
  exact MeasureTheory.withDensity_absolutelyContinuous' hρ hρpos

set_option linter.style.haveILetI false in
private theorem existenceSpecialization_continuousNonnegativeOfAE {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U)
    (v : GKEK.Phase d → ℝ) (hv : Continuous v)
    (hva : 0 ≤ᵐ[GKEK.gibbs U ε] v) : ∀ x, 0 ≤ v x := by
  letI instAssemblyExistenceSpecializationGibbsOpenPos :
      MeasureTheory.Measure.IsOpenPosMeasure (GKEK.gibbs U ε) :=
    (existenceSpecialization_volumeAbsolutelyContinuousGibbs U ε hUlip).isOpenPosMeasure
  intro x
  by_contra hnot
  have hxneg : v x < 0 := lt_of_not_ge hnot
  let S : Set (GKEK.Phase d) := {y | v y < 0}
  have hSopen : IsOpen S := isOpen_lt hv continuous_const
  have hSnonempty : S.Nonempty := ⟨x, hxneg⟩
  have hSpos : 0 < GKEK.gibbs U ε S :=
    hSopen.measure_pos (GKEK.gibbs U ε) hSnonempty
  have hSnull : GKEK.gibbs U ε S = 0 := by
    have hzero : GKEK.gibbs U ε {y | ¬ 0 ≤ v y} = 0 := ae_iff.mp hva
    have hset : {y | ¬ 0 ≤ v y} = S := by
      ext y
      simp [S, not_le]
    rw [← hset]
    exact hzero
  exact (ne_of_gt hSpos) hSnull

private theorem existenceSpecialization_nonnegativePointwise {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U)
    (f : GKEK.Phase d → ℝ) (hfNonneg : ∀ x, 0 ≤ f x)
    (u w : ℝ → GKEK.Phase d → ℝ)
    (hAE : ∀ t ≥ 0, w t =ᵐ[GKEK.gibbs U ε] u t)
    (hzero : ∀ x, w 0 x = f x)
    (hcont : ContinuousOn (Function.uncurry w)
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
    (hNonnegAE : ∀ t ≥ 0, 0 ≤ᵐ[GKEK.gibbs U ε] u t) :
    ∀ t ≥ 0, ∀ x, 0 ≤ w t x := by
  intro t ht x
  by_cases ht0 : t = 0
  · subst t
    rw [hzero x]
    exact hfNonneg x
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hmap : MapsTo (fun y : GKEK.Phase d => (t, y))
        (Set.univ : Set (GKEK.Phase d))
        (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
      intro y _
      exact ⟨htpos, Set.mem_univ _⟩
    have hslice : Continuous (fun y : GKEK.Phase d => w t y) := by
      have hslice' := hcont.comp (continuous_const.prodMk continuous_id).continuousOn hmap
      have hslice'' := continuousOn_univ.mp hslice'
      change Continuous (fun y : GKEK.Phase d => w t y) at hslice''
      exact hslice''
    have haew : 0 ≤ᵐ[GKEK.gibbs U ε] (w t) := by
      filter_upwards [hAE t (le_of_lt htpos), hNonnegAE t (le_of_lt htpos)]
        with y hy hu
      rw [hy]
      exact hu
    exact existenceSpecialization_continuousNonnegativeOfAE U ε hUlip (w t)
      hslice haew x

private theorem existenceSpecialization_phaseMkSelf {d : ℕ}
    (x : GKEK.Phase d) : GKEK.Phase.mk x.q x.p = x := by
  apply WithLp.ofLp_injective
  rfl

private theorem existenceSpecialization_differentialCongr {d : ℕ}
    (f g : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hfg : f =ᶠ[𝓝 z] g) :
    GKEK.dT f z = GKEK.dT g z ∧ GKEK.gradQ f z = GKEK.gradQ g z ∧
      GKEK.gradP f z = GKEK.gradP g z ∧ GKEK.lapP f z = GKEK.lapP g z := by
  have ht : (fun t : ℝ => f (t, z.2)) =ᶠ[𝓝 z.1]
      (fun t => g (t, z.2)) := by
    have hc : ContinuousAt (fun t : ℝ => (t, z.2)) z.1 := by fun_prop
    exact hfg.comp_tendsto (by simpa using hc.tendsto)
  have hq : (fun q : GKEK.Pos d => f (z.1, GKEK.Phase.mk q z.2.p)) =ᶠ[𝓝 z.2.q]
      (fun q => g (z.1, GKEK.Phase.mk q z.2.p)) := by
    have hc : ContinuousAt (fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p)) z.2.q := by
      change ContinuousAt (fun q => (z.1, WithLp.toLp 2 (q, z.2.p))) z.2.q
      fun_prop
    have hm : Tendsto (fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p))
        (𝓝 z.2.q) (𝓝 z) := by
      simpa [existenceSpecialization_phaseMkSelf] using hc.tendsto
    exact hfg.comp_tendsto hm
  have hp : (fun p : GKEK.Pos d => f (z.1, GKEK.Phase.mk z.2.q p)) =ᶠ[𝓝 z.2.p]
      (fun p => g (z.1, GKEK.Phase.mk z.2.q p)) := by
    have hc : ContinuousAt (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) z.2.p := by
      change ContinuousAt (fun p => (z.1, WithLp.toLp 2 (z.2.q, p))) z.2.p
      fun_prop
    have hm : Tendsto (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p))
        (𝓝 z.2.p) (𝓝 z) := by
      simpa [existenceSpecialization_phaseMkSelf] using hc.tendsto
    exact hfg.comp_tendsto hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · change deriv (fun t : ℝ => f (t, z.2)) z.1 = _
    exact ht.deriv_eq
  · change gradient (fun q : GKEK.Pos d => f (z.1, GKEK.Phase.mk q z.2.p)) z.2.q = _
    exact hq.gradient_eq
  · change gradient (fun p : GKEK.Pos d => f (z.1, GKEK.Phase.mk z.2.q p)) z.2.p = _
    exact hp.gradient_eq
  · change Δ (fun p : GKEK.Pos d => f (z.1, GKEK.Phase.mk z.2.q p)) z.2.p = _
    exact (InnerProductSpace.laplacian_congr_nhds hp).eq_of_nhds

private theorem existenceSpecialization_dT_tsupport {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) : tsupport (GKEK.dT ψ) ⊆ tsupport ψ := by
  change closure (Function.support (GKEK.dT ψ)) ⊆ tsupport ψ
  apply closure_minimal
  · intro z hz
    by_contra hnot
    have hlocal : ψ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hcongr := existenceSpecialization_differentialCongr ψ 0 z hlocal
    have hzero : GKEK.dT (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) z = 0 := by
      simp [GKEK.dT]
    have hne : GKEK.dT ψ z ≠ 0 := by simpa [Function.mem_support] using hz
    exact hne (hcongr.1.trans hzero)
  · exact isClosed_tsupport (f := ψ)

private theorem existenceSpecialization_adjOp_tsupport {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (ψ : ℝ × GKEK.Phase d → ℝ) :
    tsupport (GKEK.adjOp U γ ε ψ) ⊆ tsupport ψ := by
  change closure (Function.support (GKEK.adjOp U γ ε ψ)) ⊆ tsupport ψ
  apply closure_minimal
  · intro z hz
    by_contra hnot
    have hlocal : ψ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hcongr := existenceSpecialization_differentialCongr ψ 0 z hlocal
    have hzero : GKEK.adjOp U γ ε (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) z = 0 := by
      simp [GKEK.adjOp, GKEK.gradQ, GKEK.gradP, GKEK.lapP, gradient]
    have hne : GKEK.adjOp U γ ε ψ z ≠ 0 := by simpa [Function.mem_support] using hz
    apply hne
    have hq := hcongr.2.1
    change gradient (fun q : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q =
      gradient (fun q : GKEK.Pos d => 0) z.2.q at hq
    have hp := hcongr.2.2.1
    change gradient (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p =
      gradient (fun p : GKEK.Pos d => 0) z.2.p at hp
    have hlap := hcongr.2.2.2
    change Δ (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p =
      Δ (fun p : GKEK.Pos d => (0 : ℝ)) z.2.p at hlap
    have hfun : (0 : ℝ × GKEK.Phase d → ℝ) = fun _ => 0 := by
      funext y
      simp
    calc
      GKEK.adjOp U γ ε ψ z = GKEK.adjOp U γ ε (0 : ℝ × GKEK.Phase d → ℝ) z := by
        unfold GKEK.adjOp GKEK.gradQ GKEK.gradP GKEK.lapP
        rw [hq, hp, hlap]
        simp
      _ = GKEK.adjOp U γ ε (fun _ => (0 : ℝ)) z := by rw [hfun]
      _ = 0 := by simpa using hzero
  · exact isClosed_tsupport (f := ψ)

private theorem existenceSpecialization_wholeLineWeak {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε k : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (B : Set (GKEK.Phase d)) (f : GKEK.Phase d → ℝ) (κ : GKEK.Phase d → ℝ)
    (hκ : ∀ x, κ x = k * B.indicator (fun _ => 1) x)
    (u w : ℝ → GKEK.Phase d → ℝ)
    (hAE : ∀ t ≥ 0, w t =ᵐ[GKEK.gibbs U ε] u t)
    (hSol : GKEK.Internal.Wells.kineticCauchySolution .forward U
      hUlip hU0 hConf γ hγ ε hε f (fun _ => 0) κ u) :
    ∀ ψ, GKEK.IsTest ψ →
      ∫ t in Set.Ioi 0, ∫ x, w t x *
        (-GKEK.dT ψ (t, x) - GKEK.adjOp U γ ε ψ (t, x) +
          k * B.indicator (fun _ => 1) x * ψ (t, x)) ∂GKEK.gibbs U ε ∂volume =
        ∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε := by
  intro ψ hψ
  classical
  let times : Set ℝ := Prod.fst '' tsupport ψ
  have htimes : IsCompact times := hψ.2.image continuous_fst
  obtain ⟨M, hM⟩ := htimes.bddAbove
  let T : ℝ := max 1 (M + 1)
  have hT : 0 < T := by dsimp [T]; positivity
  have hsupportT : ∀ z ∈ tsupport ψ, z.1 < T := by
    intro z hz
    change ∀ y ∈ times, y ≤ M at hM
    have hM' : z.1 ≤ M := hM z.1 ⟨z, hz, rfl⟩
    dsimp [T]
    linarith [le_max_right (1 : ℝ) (M + 1)]
  have htest : GKEK.IsFiniteStripCauchyTest T ψ := by
    refine ⟨hψ, Set.disjoint_left.mpr ?_⟩
    intro z hz hzT
    have hzEq : z.1 = T := by simpa using hzT
    have hlt := hsupportT z hz
    rw [hzEq] at hlt
    exact (lt_irrefl T) hlt
  let A : ℝ × GKEK.Phase d → ℝ := fun z =>
    -GKEK.dT ψ z - GKEK.adjOp U γ ε ψ z +
      k * B.indicator (fun _ => 1) z.2 * ψ z
  let F : ℝ → ℝ := fun t => ∫ x, w t x * A (t, x) ∂GKEK.gibbs U ε
  have hleft : ∫ t in Set.Ioo 0 T, F t ∂volume =
      ∫ t in Set.Ioo 0 T, (∫ x, u t x * A (t, x) ∂GKEK.gibbs U ε) ∂volume := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    apply integral_congr_ae
    filter_upwards [hAE t (le_of_lt ht.1)] with x hx
    rw [hx]
  have hweak := hSol.2.2.2.2.2.2.2 T hT |>.weak ψ htest
  have hstripWeak : ∫ t in Set.Ioo 0 T,
      (∫ x, u t x * A (t, x) ∂GKEK.gibbs U ε) ∂volume =
      ∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε := by
    have hweak' : ∫ t in Set.Ioo 0 T, ∫ x, u t x *
        (-GKEK.dT ψ (t, x) - GKEK.adjOp U γ ε ψ (t, x) + κ x * ψ (t, x))
        ∂GKEK.gibbs U ε ∂volume = ∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε := by
      simpa [GKEK.gibbsAdjointTestOperator, GKEK.KineticOperatorDirection.forward] using hweak
    simpa [A, hκ] using hweak'
  have htail : ∀ t, T ≤ t → F t = 0 := by
    intro t ht
    have hzero (x : GKEK.Phase d) : A (t, x) = 0 := by
      have hznot : (t, x) ∉ tsupport ψ := by
        intro hz
        have hlt := hsupportT (t, x) hz
        exact (not_lt_of_ge ht) hlt
      have hψ : ψ (t, x) = 0 := by
        by_contra hne
        exact hznot (subset_tsupport ψ (by simpa [Function.mem_support] using hne))
      have hdt : GKEK.dT ψ (t, x) = 0 := by
        by_contra hne
        exact hznot (existenceSpecialization_dT_tsupport ψ
          (subset_tsupport (GKEK.dT ψ) (by simpa [Function.mem_support] using hne)))
      have hop : GKEK.adjOp U γ ε ψ (t, x) = 0 := by
        by_contra hne
        exact hznot (existenceSpecialization_adjOp_tsupport U γ ε ψ
          (subset_tsupport (GKEK.adjOp U γ ε ψ)
            (by simpa [Function.mem_support] using hne)))
      simp [A, hψ, hdt, hop]
    simp only [F]
    have heq : (fun x => w t x * A (t, x)) = fun _ => 0 := by
      funext x
      simp [hzero x]
    rw [heq]
    simp
  have hset : (Set.Ioi 0).indicator F = (Set.Ioo 0 T).indicator F := by
    funext t
    by_cases ht0 : 0 < t
    · by_cases htT : t < T
      · simp [Set.indicator, ht0, htT]
      · have hTt : T ≤ t := le_of_not_gt htT
        simp [Set.indicator, ht0, htT, htail t hTt]
    · simp [Set.indicator, ht0]
  rw [← integral_indicator measurableSet_Ioi, hset, integral_indicator measurableSet_Ioo]
  exact hleft.trans hstripWeak

private theorem existenceSpecialization_upperPointwise {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U)
    (u w : ℝ → GKEK.Phase d → ℝ)
    (hAE : ∀ t ≥ 0, w t =ᵐ[GKEK.gibbs U ε] u t)
    (hzero : ∀ x, w 0 x ≤ 1)
    (hcont : ContinuousOn (Function.uncurry w)
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
    (hUpperAE : ∀ t ≥ 0, u t ≤ᵐ[GKEK.gibbs U ε] (fun _ => 1)) :
    ∀ t ≥ 0, ∀ x, w t x ≤ 1 := by
  intro t ht x
  by_cases ht0 : t = 0
  · subst t
    exact hzero x
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hmap : MapsTo (fun y : GKEK.Phase d => (t, y))
        (Set.univ : Set (GKEK.Phase d))
        (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
      intro y _
      exact ⟨htpos, Set.mem_univ _⟩
    have hslice : Continuous (fun y : GKEK.Phase d => w t y) := by
      have hslice' := hcont.comp (continuous_const.prodMk continuous_id).continuousOn hmap
      exact continuousOn_univ.mp hslice'
    have hUpperSlice : w t ≤ᵐ[GKEK.gibbs U ε] (fun _ => 1) := by
      have hu := hUpperAE t (le_of_lt htpos)
      filter_upwards [hAE t (le_of_lt htpos), hu] with y hy hUy
      rw [hy]
      exact hUy
    have hnonneg : 0 ≤ᵐ[GKEK.gibbs U ε] (fun y => 1 - w t y) := by
      filter_upwards [hUpperSlice] with y hy
      change 0 ≤ 1 - w t y
      exact sub_nonneg.mpr hy
    have hcontinuity : Continuous (fun y : GKEK.Phase d => 1 - w t y) :=
      continuous_const.sub hslice
    have hpoint := existenceSpecialization_continuousNonnegativeOfAE
      U ε hUlip (fun y => 1 - w t y) hcontinuity hnonneg x
    nlinarith

private theorem existenceSpecialization_sectionBounds {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U)
    (f : GKEK.Phase d → ℝ) (hfNonneg : ∀ x, 0 ≤ f x)
    (hzero : ∀ x, f x ≤ 1)
    (u w : ℝ → GKEK.Phase d → ℝ)
    (hWzero : ∀ x, w 0 x = f x)
    (hAE : ∀ t ≥ 0, w t =ᵐ[GKEK.gibbs U ε] u t)
    (hcont : ContinuousOn (Function.uncurry w)
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
    (hNonnegAE : ∀ t ≥ 0, 0 ≤ᵐ[GKEK.gibbs U ε] u t)
    (hUpperAE : ∀ t ≥ 0, u t ≤ᵐ[GKEK.gibbs U ε] (fun _ => 1)) :
    ∀ t ≥ 0, ∀ x, 0 ≤ w t x ∧ w t x ≤ 1 := by
  have hLower := existenceSpecialization_nonnegativePointwise U ε hUlip
    f hfNonneg u w hAE hWzero hcont hNonnegAE
  have hWzeroUpper : ∀ x, w 0 x ≤ 1 := by
    intro x
    rw [hWzero x]
    exact hzero x
  have hUpper := existenceSpecialization_upperPointwise U ε hUlip u w hAE
    hWzeroUpper hcont hUpperAE
  intro t ht x
  exact ⟨hLower t ht x, hUpper t ht x⟩

private theorem existenceSpecialization_gradientBoundOnCompact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (K : Set (GKEK.Pos d)) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ‖gradient U q‖ ≤ C := by
  obtain ⟨r, hr, hrK⟩ := hK.exists_cthickening_subset_open isOpen_univ (subset_univ K)
  let K₀ : Set (GKEK.Pos d) := Metric.cthickening r K
  have hK₀ : IsCompact K₀ := hK.cthickening
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK₀
    (hUlip.locallyLipschitzOn.mono hrK)
  refine ⟨L, L.2, ?_⟩
  intro q hq
  have hqInterior : q ∈ interior K₀ := by
    apply Metric.thickening_subset_interior_cthickening
    apply Metric.mem_thickening_iff.mpr
    exact ⟨q, hq, by simpa using hr⟩
  have hLInterior : LipschitzOnWith L U (interior K₀) := hL.mono interior_subset
  have hderiv := norm_fderiv_le_of_lipschitzOn ℝ
    (isOpen_interior.mem_nhds hqInterior) hLInterior
  calc
    ‖gradient U q‖ = ‖fderiv ℝ U q‖ := by
      rw [gradient]
      exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.norm_map _
    _ ≤ L := hderiv

private theorem existenceSpecialization_volumeProdRestrict {d : ℕ} (I : Set ℝ) :
    (volume.restrict I).prod (volume : Measure (GKEK.Phase d)) =
      (volume : Measure (ℝ × GKEK.Phase d)).restrict
        (I ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
  have h := Measure.prod_restrict (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (GKEK.Phase d))) I Set.univ
  simpa only [Measure.restrict_univ,
    ← Measure.volume_eq_prod ℝ (GKEK.Phase d)] using h

private theorem existenceSpecialization_momentumEnergyIcc {d : ℕ}
    (μ : Measure (GKEK.Phase d)) [SFinite μ]
    (T : ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : MemLp G 2 ((volume.restrict (Set.Ioo 0 T)).prod μ)) :
    ∫⁻ t in Set.Icc 0 T, ∫⁻ x, ‖G (t, x)‖ₑ ^ 2 ∂μ < (⊤ : ℝ≥0∞) := by
  have hOpenFinite :
      ∫⁻ z, ‖G z‖ₑ ^ (2 : ℝ) ∂((volume.restrict (Set.Ioo 0 T)).prod μ) < ⊤ :=
    lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      hG.eLpNorm_lt_top
  have hOpenFiniteNat :
      ∫⁻ z, ‖G z‖ₑ ^ (2 : ℕ) ∂((volume.restrict (Set.Ioo 0 T)).prod μ) < ⊤ := by
    calc
      _ = ∫⁻ z, ‖G z‖ₑ ^ (2 : ℝ) ∂((volume.restrict (Set.Ioo 0 T)).prod μ) := by
        apply lintegral_congr
        intro z
        simp
      _ < ⊤ := hOpenFinite
  have hTonelli :
      ∫⁻ z, ‖G z‖ₑ ^ (2 : ℕ) ∂((volume.restrict (Set.Ioo 0 T)).prod μ) =
        ∫⁻ t in Set.Ioo 0 T, ∫⁻ x, ‖G (t, x)‖ₑ ^ (2 : ℕ) ∂μ ∂volume :=
    MeasureTheory.lintegral_prod
      (μ := volume.restrict (Set.Ioo 0 T)) (ν := μ)
      (fun z : ℝ × GKEK.Phase d => ‖G z‖ₑ ^ (2 : ℕ))
      ((hG.aestronglyMeasurable.eNorm).pow_const 2)
  rw [← MeasureTheory.restrict_Ioo_eq_restrict_Icc, ← hTonelli]
  exact hOpenFiniteNat

private theorem existenceSpecialization_gradPCoord {d : ℕ}
    (f : GKEK.Pos d → ℝ) (x : GKEK.Pos d) (i : Fin d) :
    fderiv ℝ f x (EuclideanSpace.single i 1) = gradient f x i := by
  calc
    fderiv ℝ f x (EuclideanSpace.single i 1) =
        inner ℝ (gradient f x) (EuclideanSpace.single i (1 : ℝ)) :=
      (inner_gradient_left (f := f) (x := x)
        (y := EuclideanSpace.single i (1 : ℝ))).symm
    _ = gradient f x i := by
      rw [EuclideanSpace.inner_single_right]
      simp

private theorem existenceSpecialization_gradPComponent {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d) :
    GKEK.gradP ψ z i = GKEK.spacetimeMomentumPartial ψ i z := by
  unfold GKEK.gradP GKEK.spacetimeMomentumPartial
  change gradient (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p))
      z.2.p i = _
  exact (existenceSpecialization_gradPCoord
    (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p i).symm

private theorem existenceSpecialization_gradPSmooth {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (GKEK.gradP φ) := by
  let f : (ℝ × GKEK.Phase d) → GKEK.Pos d → ℝ :=
    fun z p => φ (z.1, GKEK.Phase.mk z.2.q p)
  have hq : ContDiff ℝ ∞ (fun z : GKEK.Phase d => z.q) := by
    change ContDiff ℝ ∞ (fun z : GKEK.Phase d => (WithLp.ofLp z).1)
    exact WithLp.contDiff_ofLp.fst
  have hpair : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => (zp.1.2.q, zp.2)) := by
    exact (hq.comp (by fun_prop)).prodMk (by fun_prop)
  have hphase : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => GKEK.Phase.mk zp.1.2.q zp.2) := by
    change ContDiff ℝ ∞ (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
      WithLp.toLp 2 (zp.1.2.q, zp.2))
    exact WithLp.contDiff_toLp.comp hpair
  have hslice : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
        (zp.1.1, GKEK.Phase.mk zp.1.2.q zp.2)) := by
    have ht : ContDiff ℝ ∞
        (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => zp.1.1) := by fun_prop
    exact ht.prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := hφ.comp hslice
  have hp : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    have hpair : ContDiff ℝ ∞
        (fun z : ℝ × GKEK.Phase d => WithLp.ofLp z.2) :=
      WithLp.contDiff_ofLp.comp contDiff_snd
    exact hpair.snd
  have hpartial (i : Fin d) : ContDiff ℝ ∞
      (fun z : ℝ × GKEK.Phase d =>
        fderiv ℝ (f z) z.2.p (EuclideanSpace.single i 1)) := by
    exact hjoint.fderiv_apply hp contDiff_const (by simp)
  apply (contDiff_piLp (2 : ℝ≥0∞)).2
  intro i
  have hcoord : (fun z : ℝ × GKEK.Phase d =>
      fderiv ℝ (f z) z.2.p (EuclideanSpace.single i 1)) =
      (fun z => GKEK.gradP φ z i) := by
    funext z
    exact existenceSpecialization_gradPCoord (f z) z.2.p i
  rw [← hcoord]
  exact hpartial i

private theorem existenceSpecialization_gradPZeroOff {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport ψ) : GKEK.gradP ψ z = 0 := by
  have hlocal : ψ =ᶠ[𝓝 z] (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) :=
    notMem_tsupport_iff_eventuallyEq.mp hz
  have hcongr := existenceSpecialization_differentialCongr ψ 0 z hlocal
  have hzero : GKEK.gradP (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) z = 0 := by
    simp [GKEK.gradP]
  exact hcongr.2.2.1.trans hzero

private theorem existenceSpecialization_tsupportOfZeroOff {α β : Type*}
    [TopologicalSpace α] [T2Space α] [Zero β] {f : α → ℝ} {g : α → β}
    (hzero : ∀ x, x ∉ tsupport f → g x = 0) : tsupport g ⊆ tsupport f := by
  change closure (Function.support g) ⊆ tsupport f
  apply closure_minimal
  · intro x hx
    by_contra hxf
    have hg0 := hzero x hxf
    have hne : g x ≠ 0 := by simpa [Function.mem_support] using hx
    exact hne hg0
  · exact isClosed_tsupport (f := f)

private theorem existenceSpecialization_wholeLineMomentumIbp {d : ℕ}
    (D : Set (ℝ × GKEK.Phase d))
    (u w : ℝ × GKEK.Phase d → ℝ)
    (H G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hWeak : GKEK.HasWeakMomentumGradientSpacetimeOn D u H)
    (hW : w =ᵐ[volume.restrict D] u)
    (hG : G =ᵐ[volume.restrict D] H)
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : GKEK.IsTest ψ)
    (hSupp : tsupport ψ ⊆ D) :
    ∫ z, w z • GKEK.gradP ψ z ∂volume =
      -∫ z, ψ z • G z ∂volume := by
  classical
  let K : Set (ℝ × GKEK.Phase d) := tsupport ψ
  let fL : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => u z • GKEK.gradP ψ z
  let fR : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => ψ z • H z
  have hK : IsCompact K := hψ.2
  have hGradSmooth : ContDiff ℝ ∞ (GKEK.gradP ψ) :=
    existenceSpecialization_gradPSmooth ψ hψ.1
  have hGradCont : Continuous (GKEK.gradP ψ) := hGradSmooth.continuous
  have hGradSupport : tsupport (GKEK.gradP ψ) ⊆ K :=
    existenceSpecialization_tsupportOfZeroOff
      (fun z hz => existenceSpecialization_gradPZeroOff ψ z hz)
  have hGradZero : ∀ z ∉ D, GKEK.gradP ψ z = 0 := by
    intro z hz
    exact image_eq_zero_of_notMem_tsupport (fun hz' => hz (hSupp (hGradSupport hz')))
  have hψZero : ∀ z ∉ D, ψ z = 0 := by
    intro z hz
    exact image_eq_zero_of_notMem_tsupport (fun hz' => hz (hSupp hz'))
  have huLoc : LocallyIntegrableOn u D volume :=
    existenceSpecialization_locallyIntegrableOfLocallyMemLp D hWeak.1 u hWeak.2.2.1
  have hHLoc : LocallyIntegrableOn H D volume :=
    existenceSpecialization_locallyIntegrableOfLocallyMemLp D hWeak.1 H hWeak.2.2.2.1
  have hfLLoc : LocallyIntegrableOn fL D volume := by
    exact LocallyIntegrableOn.smul_continuousOn hWeak.1.isLocallyClosed huLoc
      hGradCont.continuousOn
  have hfRLoc : LocallyIntegrableOn fR D volume := by
    exact LocallyIntegrableOn.continuousOn_smul hWeak.1.isLocallyClosed hHLoc
      hψ.1.continuous.continuousOn
  have hfLOn : IntegrableOn fL K volume := hfLLoc.integrableOn_compact_subset hSupp hK
  have hfROn : IntegrableOn fR K volume := hfRLoc.integrableOn_compact_subset hSupp hK
  have hfLSupport : Function.support fL ⊆ K :=
    (subset_tsupport fL).trans
      (tsupport_smul_subset_right u (GKEK.gradP ψ) |>.trans hGradSupport)
  have hfRSupport : Function.support fR ⊆ K :=
    (subset_tsupport fR).trans (tsupport_smul_subset_left ψ H)
  have hfLInt : Integrable fL volume :=
    (integrableOn_iff_integrable_of_support_subset hfLSupport).mp hfLOn
  have hfRInt : Integrable fR volume :=
    (integrableOn_iff_integrable_of_support_subset hfRSupport).mp hfROn
  have hWVol : ∀ᵐ z ∂volume, z ∈ D → w z = u z :=
    (ae_restrict_iff' hWeak.1.measurableSet).mp hW
  have hGVol : ∀ᵐ z ∂volume, z ∈ D → G z = H z :=
    (ae_restrict_iff' hWeak.1.measurableSet).mp hG
  have hLeftAE : (fun z => w z • GKEK.gradP ψ z) =ᵐ[volume] fL := by
    filter_upwards [hWVol] with z hz
    by_cases hzD : z ∈ D
    · simp [fL, hz hzD]
    · simp [fL, hGradZero z hzD]
  have hRightAE : (fun z => ψ z • G z) =ᵐ[volume] fR := by
    filter_upwards [hGVol] with z hz
    by_cases hzD : z ∈ D
    · simp [fR, hz hzD]
    · simp [fR, hψZero z hzD]
  have hBase : (∫ z, fL z ∂volume) = -(∫ z, fR z ∂volume) := by
    ext i
    change (EuclideanSpace.proj i) (∫ z, fL z ∂volume) =
      (EuclideanSpace.proj i) (-(∫ z, fR z ∂volume))
    simp only [map_neg]
    rw [← ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i) hfLInt,
      ← ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i) hfRInt]
    have hweak := hWeak.2.2.2.2 ψ hψ hSupp i
    have hfullLeft :
        ∫ z, u z * GKEK.gradP ψ z i ∂volume =
          ∫ z in D, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume := by
      calc
        ∫ z, u z * GKEK.gradP ψ z i ∂volume =
            ∫ z in D, u z * GKEK.gradP ψ z i ∂volume := by
              symm
              apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
              intro z hz
              simp [hGradZero z hz]
        _ = ∫ z in D, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume := by
              apply setIntegral_congr_fun hWeak.1.measurableSet
              intro z hz
              exact congrArg (fun a : ℝ => u z * a)
                (existenceSpecialization_gradPComponent ψ z i)
    have hfullRight : ∫ z, ψ z * H z i ∂volume = ∫ z in D, H z i * ψ z ∂volume := by
      calc
        ∫ z, ψ z * H z i ∂volume = ∫ z, H z i * ψ z ∂volume := by
          apply integral_congr_ae
          filter_upwards with z
          ring
        _ = ∫ z in D, H z i * ψ z ∂volume := by
          symm
          apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
          intro z hz
          simp [hψZero z hz]
    have hcoord : ∫ z, (EuclideanSpace.proj i) (fL z) ∂volume =
        -∫ z, (EuclideanSpace.proj i) (fR z) ∂volume := by
      change ∫ z, u z * GKEK.gradP ψ z i ∂volume =
        -∫ z, ψ z * H z i ∂volume
      rw [hfullLeft, hfullRight]
      exact hweak
    exact hcoord
  calc
    ∫ z, w z • GKEK.gradP ψ z ∂volume = ∫ z, fL z ∂volume :=
      integral_congr_ae hLeftAE
    _ = -(∫ z, fR z ∂volume) := hBase
    _ = -∫ z, ψ z • G z ∂volume := by
      congr 1
      exact (integral_congr_ae hRightAE).symm

private theorem existenceSpecialization_globalGradientRepresentative {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (f : GKEK.Phase d → ℝ) (κ : GKEK.Phase d → ℝ)
    (u : ℝ → GKEK.Phase d → ℝ)
    (hSol : GKEK.Internal.Wells.kineticCauchySolution .forward U hUlip
      hU0 hConf γ hγ ε hε f (fun _ => 0) κ u) :
    ∃ G : ℝ × GKEK.Phase d → GKEK.Pos d,
      Measurable G ∧
      ∀ T, 0 < T → ∀ N : ℕ, N = Nat.ceil T →
        G =ᵐ[volume.restrict (Set.Ioo 0 T ×ˢ Set.univ)]
          Classical.choose ((hSol.2.2.2.2.2.2.2 ((N : ℝ) + 1) (by positivity)).graph) := by
  classical
  let stripSolution (n : ℕ) := hSol.2.2.2.2.2.2.2 ((n : ℝ) + 1) (by positivity)
  let stripDomain (n : ℕ) : Set (ℝ × GKEK.Phase d) :=
    Set.Ioo 0 ((n : ℝ) + 1) ×ˢ Set.univ
  let stripGradient (n : ℕ) : ℝ × GKEK.Phase d → GKEK.Pos d :=
    Classical.choose (stripSolution n).graph
  have hstripGraph (n : ℕ) :
      MemLp (stripGradient n) (2 : ℝ≥0∞)
          ((volume.restrict (Set.Ioo 0 ((n : ℝ) + 1))).prod (GKEK.gibbs U ε)) ∧
        GKEK.HasWeakMomentumGradientSpacetimeOn (stripDomain n)
          (Function.uncurry u) (stripGradient n) := by
    rcases Classical.choose_spec (stripSolution n).graph with ⟨_, hG, hweak⟩
    exact ⟨hG, hweak⟩
  have stripGradientMem (n : ℕ) := (hstripGraph n).1
  have stripGradientWeak (n : ℕ) := (hstripGraph n).2
  let stripGradientMeas (n : ℕ) : ℝ × GKEK.Phase d → GKEK.Pos d :=
    AEStronglyMeasurable.mk (stripGradient n) (stripGradientWeak n).2.1
  have hstripGradientMeas (n : ℕ) : Measurable (stripGradientMeas n) :=
    (stripGradientWeak n).2.1.measurable_mk
  let rep (n : ℕ) : ℝ × GKEK.Phase d → GKEK.Pos d :=
    (stripDomain n).piecewise (stripGradientMeas n) 0
  have hrepMeas (n : ℕ) : Measurable (rep n) := by
    apply Measurable.piecewise
      (s := stripDomain n) (f := stripGradientMeas n) (g := fun _ => (0 : GKEK.Pos d))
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
    have hae := (stripGradientWeak n).2.1.ae_eq_mk.symm
    filter_upwards [hae, ae_restrict_mem
      (measurableSet_Ioo.prod MeasurableSet.univ)] with z hmeas hz
    simp [rep, stripDomain, hz, stripGradientMeas, hmeas]
  have hcompat (n N : ℕ) (hnN : n ≤ N) :
      rep n =ᵐ[volume.restrict (stripDomain n)] rep N := by
    have hsub : stripDomain n ⊆ stripDomain N := by
      intro z hz
      exact ⟨⟨hz.1.1, lt_of_lt_of_le hz.1.2
        (by exact_mod_cast Nat.add_le_add_right hnN 1)⟩,
        Set.mem_univ _⟩
    have hweakN := existenceSpecialization_restrictWeakGradient
      (stripDomain n) (stripDomain N)
      (isOpen_Ioo.prod isOpen_univ) hsub (Function.uncurry u)
      (stripGradient N) (stripGradientWeak N)
    have hweakn := stripGradientWeak n
    have hgradEq := existenceSpecialization_weakGradientAeEq
      (stripDomain n) (isOpen_Ioo.prod isOpen_univ) (Function.uncurry u)
      (stripGradient n) (stripGradient N)
      hweakn.2.2.1 hweakn.2.2.2.1 hweakN.2.2.2.1 hweakn hweakN
    have hleft := hrepEqGradient n
    have hright := (Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono_set volume hsub)).ae_eq (hrepEqGradient N)
    filter_upwards [hleft, hgradEq, hright] with z h₁ h₂ h₃
    exact h₁.trans (h₂.trans h₃.symm)
  have hglobalEq (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : N = Nat.ceil T) :
      globalGradient =ᵐ[volume.restrict (Set.Ioo 0 T ×ˢ Set.univ)] rep N := by
    let D : Set (ℝ × GKEK.Phase d) := Set.Ioo 0 T ×ˢ Set.univ
    let E (n : ℕ) : Set (ℝ × GKEK.Phase d) :=
      D ∩ {z | pickTime z = n}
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
        have hsucc : (Nat.ceil z.1 : ℝ) < (Nat.ceil z.1 : ℝ) + 1 := by linarith
        exact lt_of_le_of_lt hceil hsucc
      · exact Set.mem_univ _
    have hNbound (z : ℝ × GKEK.Phase d) (hz : z ∈ D) : pickTime z ≤ N := by
      have ⟨ht0, htT⟩ := hz.1
      dsimp [pickTime]
      rw [max_eq_left ht0.le, hN]
      exact Nat.ceil_mono htT.le
    have hpiece (n : ℕ) :
        ∀ᵐ z ∂volume.restrict D, z ∈ E n → rep n z = rep N z := by
      by_cases hnN : n ≤ N
      · have hsub : E n ⊆ stripDomain n := by
          intro z hz
          exact hEsub n z hz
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
    have hsel : z ∈ E (pickTime z) := by
      simp [E, D, hzD]
    have hselected : globalGradient z = rep (pickTime z) z := by
      change rep (Nat.find (cover z)) z = rep (pickTime z) z
      rw [hfindIndex]
    rw [hselected]
    exact hz (pickTime z) hsel
  exact ⟨globalGradient, hglobalMeas, by
    intro T hT N hN
    have hsub : Set.Ioo 0 T ×ˢ Set.univ ⊆ stripDomain N := by
      intro z hz
      have hTN : T ≤ (N : ℝ) + 1 := by
        rw [hN]
        have hceil : T ≤ (Nat.ceil T : ℝ) := Nat.le_ceil T
        linarith
      exact ⟨⟨hz.1.1, lt_of_lt_of_le hz.1.2 hTN⟩, Set.mem_univ _⟩
    have hrepN := (Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono_set volume hsub)).ae_eq (hrepEqGradient N)
    exact (hglobalEq T hT N hN).trans hrepN⟩


private theorem existenceSpecialization_globalGradientFields {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (f κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (w : ℝ → GKEK.Phase d → ℝ)
    (hwmeas : Measurable (Function.uncurry w))
    (hAE : ∀ t ≥ 0, w t =ᵐ[GKEK.gibbs U ε] u t)
    (hSol : GKEK.Internal.Wells.kineticCauchySolution .forward U hUlip
      hU0 hConf γ hγ ε hε f (fun _ => 0) κ u) :
    ∃ G : ℝ → GKEK.Phase d → GKEK.Pos d,
      Measurable (Function.uncurry G) ∧
      (∀ T ≥ (0 : ℝ),
        ∫⁻ t in Set.Icc 0 T, ∫⁻ x, ‖G t x‖ₑ ^ 2 ∂GKEK.gibbs U ε < (∞ : ℝ≥0∞)) ∧
      ∀ ψ, GKEK.IsTest ψ →
        tsupport ψ ⊆ Set.Ioi 0 ×ˢ Set.univ →
        ∫ z, w z.1 z.2 • GKEK.gradP ψ z ∂volume =
          -∫ z, ψ z • G z.1 z.2 ∂volume := by
  classical
  obtain ⟨G₀, hG₀meas, hG₀rep⟩ :=
    existenceSpecialization_globalGradientRepresentative U γ ε hγ hε hUlip hU0
      hConf f κ u hSol
  let G : ℝ → GKEK.Phase d → GKEK.Pos d := fun t x => G₀ (t, x)
  have hGmeas : Measurable (Function.uncurry G) := by
    change Measurable G₀
    exact hG₀meas
  have hGibbsAC : GKEK.gibbs U ε ≪ (volume : Measure (GKEK.Phase d)) := by
    rw [GKEK.gibbs]
    exact MeasureTheory.withDensity_absolutelyContinuous volume _
  have hVolAC := existenceSpecialization_volumeAbsolutelyContinuousGibbs U ε hUlip
  have hEnergy : ∀ T ≥ (0 : ℝ),
      ∫⁻ t in Set.Icc 0 T, ∫⁻ x, ‖G t x‖ₑ ^ 2 ∂GKEK.gibbs U ε < (∞ : ℝ≥0∞) := by
    intro T hT
    by_cases hT0 : T = 0
    · simp [hT0]
    · have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
      let N := Nat.ceil T
      let S := (N : ℝ) + 1
      have hS : 0 < S := by dsimp [S]; positivity
      let hstrip := hSol.2.2.2.2.2.2.2 S hS
      let H : ℝ × GKEK.Phase d → GKEK.Pos d := Classical.choose hstrip.graph
      have hGraph := Classical.choose_spec hstrip.graph
      have hHmem : MemLp H (2 : ℝ≥0∞)
          ((volume.restrict (Set.Ioo 0 S)).prod (GKEK.gibbs U ε)) := hGraph.2.1
      have htime : volume.restrict (Set.Ioo 0 T) ≤ volume.restrict (Set.Ioo 0 S) :=
        Measure.restrict_mono_set volume (by
          intro t ht
          refine ⟨ht.1, ?_⟩
          have hceil : T ≤ (Nat.ceil T : ℝ) := Nat.le_ceil T
          dsimp [S, N]
          linarith [ht.2])
      have hHsmall : MemLp H (2 : ℝ≥0∞)
          ((volume.restrict (Set.Ioo 0 T)).prod (GKEK.gibbs U ε)) :=
        hHmem.mono_measure (Measure.prod_mono htime le_rfl)
      have hEqVol : Function.uncurry G =ᵐ[volume.restrict
          (Set.Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))] H := by
        change G₀ =ᵐ[volume.restrict
          (Set.Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))] H
        have hN : N = Nat.ceil T := rfl
        simpa only [H, hstrip, S, N] using hG₀rep T hTpos N hN
      have hProdVol :
          (volume.restrict (Set.Ioo 0 T)).prod (volume : Measure (GKEK.Phase d)) =
            volume.restrict (Set.Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) :=
        existenceSpecialization_volumeProdRestrict (Set.Ioo 0 T)
      have hEqVol' : Function.uncurry G =ᵐ[
          (volume.restrict (Set.Ioo 0 T)).prod (volume : Measure (GKEK.Phase d))] H := by
        rw [hProdVol]
        exact hEqVol
      have hProdAC :
          (volume.restrict (Set.Ioo 0 T)).prod (GKEK.gibbs U ε) ≪
            (volume.restrict (Set.Ioo 0 T)).prod (volume : Measure (GKEK.Phase d)) :=
        Measure.AbsolutelyContinuous.prod
          (Measure.AbsolutelyContinuous.refl _) hGibbsAC
      have hEqGibbs := hProdAC.ae_eq hEqVol'
      have hGmem : MemLp (Function.uncurry G) (2 : ℝ≥0∞)
          ((volume.restrict (Set.Ioo 0 T)).prod (GKEK.gibbs U ε)) :=
        (memLp_congr_ae hEqGibbs).mpr hHsmall
      exact existenceSpecialization_momentumEnergyIcc
        (GKEK.gibbs U ε) T (Function.uncurry G) hGmem
  refine ⟨G, hGmeas, hEnergy, ?_⟩
  intro ψ hψ hψsupp
  let times := Prod.fst '' tsupport ψ
  have htimes : IsCompact times := hψ.2.image continuous_fst
  obtain ⟨M, hM⟩ := htimes.bddAbove
  let T := max 1 (M + 1)
  have hT : 0 < T := by dsimp [T]; positivity
  have hsupport : ∀ z ∈ tsupport ψ, z.1 < T := by
    intro z hz
    have hzM : z.1 ≤ M := hM (show z.1 ∈ times from ⟨z, hz, rfl⟩)
    dsimp [T]
    linarith [le_max_right (1 : ℝ) (M + 1)]
  let N := Nat.ceil T
  let S := (N : ℝ) + 1
  have hS : 0 < S := by dsimp [S]; positivity
  let hstrip := hSol.2.2.2.2.2.2.2 S hS
  let H : ℝ × GKEK.Phase d → GKEK.Pos d := Classical.choose hstrip.graph
  have hGraph := Classical.choose_spec hstrip.graph
  have hWeakS := hGraph.2.2
  let D := Set.Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))
  let DS := Set.Ioo 0 S ×ˢ (Set.univ : Set (GKEK.Phase d))
  have hsub : D ⊆ DS := by
    intro z hz
    refine ⟨⟨hz.1.1, ?_⟩, Set.mem_univ _⟩
    have hceil : T ≤ (Nat.ceil T : ℝ) := Nat.le_ceil T
    dsimp [S, N]
    linarith [hz.1.2]
  have hWeak := existenceSpecialization_restrictWeakGradient D DS
    (isOpen_Ioo.prod isOpen_univ) hsub (Function.uncurry u) H hWeakS
  have hUmem : MemLp (Function.uncurry u) (2 : ℝ≥0∞)
      ((volume.restrict (Set.Ioo 0 S)).prod (GKEK.gibbs U ε)) := hGraph.1
  have htime : volume.restrict (Set.Ioo 0 T) ≤ volume.restrict (Set.Ioo 0 S) :=
    Measure.restrict_mono_set volume (by
      intro t ht
      refine ⟨ht.1, ?_⟩
      have hceil : T ≤ (Nat.ceil T : ℝ) := Nat.le_ceil T
      dsimp [S, N]
      linarith [ht.2])
  have hUmemSmall := hUmem.mono_measure (Measure.prod_mono htime le_rfl)
  have hProdAC :
      (volume.restrict (Set.Ioo 0 T)).prod (volume : Measure (GKEK.Phase d)) ≪
        (volume.restrict (Set.Ioo 0 T)).prod (GKEK.gibbs U ε) :=
    Measure.AbsolutelyContinuous.prod
      (Measure.AbsolutelyContinuous.refl _) hVolAC
  have hUae : AEStronglyMeasurable (Function.uncurry u)
      ((volume.restrict (Set.Ioo 0 T)).prod (volume : Measure (GKEK.Phase d))) :=
    hUmemSmall.aestronglyMeasurable.mono_ac hProdAC
  let uM := AEStronglyMeasurable.mk (Function.uncurry u) hUae
  have huM : Measurable uM := hUae.measurable_mk
  have huAE : Function.uncurry u =ᵐ[
      (volume.restrict (Set.Ioo 0 T)).prod (volume : Measure (GKEK.Phase d))] uM :=
    hUae.ae_eq_mk
  have huSections := Measure.ae_ae_eq_curry_of_prod huAE
  have hSlice : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      (fun x => w t x) =ᵐ[volume] u t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hgt := hAE t (le_of_lt ht.1)
    exact hVolAC.ae_eq hgt
  have hSections : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      (fun x => w t x) =ᵐ[volume] (fun x => uM (t, x)) := by
    filter_upwards [hSlice, huSections] with t hwt hut
    change u t =ᵐ[volume] (fun x => uM (t, x)) at hut
    exact hwt.trans hut
  have hEqMeas : MeasurableSet {z : ℝ × GKEK.Phase d |
      Function.uncurry w z = uM z} := measurableSet_eq_fun hwmeas huM
  have hEq := (Measure.ae_prod_iff_ae_ae hEqMeas).2 hSections
  have hWaeProduct : Function.uncurry w =ᵐ[
      (volume.restrict (Set.Ioo 0 T)).prod (volume : Measure (GKEK.Phase d))]
      Function.uncurry u := by
    filter_upwards [hEq, huAE] with z hwz huz
    change w z.1 z.2 = uM (z.1, z.2) at hwz
    change u z.1 z.2 = uM (z.1, z.2) at huz
    exact hwz.trans huz.symm
  have hProdVol :
      (volume.restrict (Set.Ioo 0 T)).prod (volume : Measure (GKEK.Phase d)) =
        volume.restrict D := by
    simpa [D] using existenceSpecialization_volumeProdRestrict (Set.Ioo 0 T)
  have hWae : Function.uncurry w =ᵐ[volume.restrict D] (Function.uncurry u) := by
    rw [← hProdVol]
    exact hWaeProduct
  have hGae : (Function.uncurry G) =ᵐ[volume.restrict D] H := by
    have hrep := hG₀rep T hT N rfl
    change G₀ =ᵐ[volume.restrict D] H
    simpa only [G, D, H, hstrip, S, N] using hrep
  have hψD : tsupport ψ ⊆ D := by
    intro z hz
    refine ⟨⟨(hψsupp hz).1, hsupport z hz⟩, Set.mem_univ _⟩
  exact existenceSpecialization_wholeLineMomentumIbp
    D (Function.uncurry u) (Function.uncurry w) H (Function.uncurry G)
    hWeak hWae hGae ψ hψ hψD

private theorem existenceSpecialization_positiveContinuousRep {d : ℕ}
    (hd : 0 < d) (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hUlip : LocallyLipschitz U) (hUnonneg : ∀ q, 0 ≤ U q)
    (hConf : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (f : GKEK.Phase d → ℝ) (κ : GKEK.Phase d → ℝ)
    (u : ℝ → GKEK.Phase d → ℝ)
    (hSol : GKEK.Internal.Wells.kineticCauchySolution .forward U hUlip
      hUnonneg hConf γ hγ ε hε f (fun _ => 0) κ u) :
    ∃ v : ℝ × GKEK.Phase d → ℝ,
      ContinuousOn v (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) ∧
      ∀ t, 0 < t → (fun x => v (t, x)) =ᵐ[volume] u t := by
  classical
  let Ntime : ℝ → ℕ := fun t => Nat.ceil t
  have hStrip (n : ℕ) :
      GKEK.IsKineticCauchySolution .forward U γ ε ((n : ℝ) + 1)
        f (fun _ => 0) κ u := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hT : 0 < (n : ℝ) + 1 := by linarith
    exact hSol.2.2.2.2.2.2.2 ((n : ℝ) + 1) hT
  let holder (n : ℕ) := GKEK.Internal.Cauchy.pdeKineticEvolutionPositiveTimeHolder
    (Nat.succ_le_iff.mpr hd) U γ ε ((n : ℝ) + 1) hγ hε (by positivity)
    hUlip hUnonneg hConf f (fun _ => 0) κ u (hStrip n)
  let rep (n : ℕ) : ℝ × GKEK.Phase d → ℝ := Classical.choose (holder n)
  have hrep (n : ℕ) :
      ContinuousOn (rep n) (Set.Ioc 0 ((n : ℝ) + 1) ×ˢ Set.univ) ∧
      ∀ t, 0 < t → t ≤ (n : ℝ) + 1 → (fun x => (rep n) (t, x)) =ᵐ[volume] u t :=
    ⟨(Classical.choose_spec (holder n)).1,
      (Classical.choose_spec (holder n)).2.1⟩
  have hrepContinuousAtTime (n : ℕ) {t : ℝ}
      (ht : 0 < t) (htn : t ≤ (n : ℝ) + 1) :
      Continuous (fun x : GKEK.Phase d => rep n (t, x)) := by
    have hmap : MapsTo (fun x : GKEK.Phase d => (t, x))
        (Set.univ : Set (GKEK.Phase d))
        (Set.Ioc 0 ((n : ℝ) + 1) ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
      intro x _
      exact ⟨⟨ht, htn⟩, Set.mem_univ _⟩
    exact continuousOn_univ.mp
      ((hrep n).1.comp (continuous_const.prodMk continuous_id).continuousOn hmap)
  have hcompat {n m : ℕ} {t : ℝ} (ht : 0 < t)
      (htn : t ≤ (n : ℝ) + 1) (htm : t ≤ (m : ℝ) + 1) :
      ∀ x, rep n (t, x) = rep m (t, x) := by
    have hae : (fun x => rep n (t, x)) =ᵐ[volume] (fun x => rep m (t, x)) :=
      (hrep n).2 t ht htn |>.trans ((hrep m).2 t ht htm).symm
    have hfun := Measure.eq_of_ae_eq hae
      (hrepContinuousAtTime n ht htn) (hrepContinuousAtTime m ht htm)
    intro x
    exact congrFun hfun x
  let v : ℝ × GKEK.Phase d → ℝ := fun z =>
    if hz : 0 < z.1 then rep (Ntime z.1) z else 0
  have hvSlice (t : ℝ) (ht : 0 < t) :
      (fun x => v (t, x)) =ᵐ[volume] u t := by
    let n := Ntime t
    have htn : t ≤ (n : ℝ) + 1 := by
      dsimp [n, Ntime]
      exact le_trans (Nat.le_ceil t) (by exact_mod_cast Nat.le_succ (Nat.ceil t))
    have hslice := (hrep n).2 t ht htn
    have heq : (fun x => v (t, x)) = (fun x => rep n (t, x)) := by
      funext x
      simp [v, n, Ntime, ht]
    rw [heq]
    exact hslice
  have hvLocal : ∀ z, z ∈ Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)) →
      ∃ V : Set (ℝ × GKEK.Phase d), IsOpen V ∧ z ∈ V ∧
        ContinuousOn v (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)) ∩ V) := by
    intro z hz
    let M : ℕ := Ntime z.1
    let V : Set (ℝ × GKEK.Phase d) :=
      Set.Ioo (z.1 / 2) ((M : ℝ) + 1) ×ˢ (Set.univ : Set (GKEK.Phase d))
    have hzV : z ∈ V := by
      dsimp [V]
      refine ⟨⟨?_, ?_⟩, Set.mem_univ _⟩
      · have hzt : 0 < z.1 := Set.mem_Ioi.mp hz.1
        linarith
      · have hzceil : z.1 ≤ (M : ℝ) := by
          dsimp [M, Ntime]
          exact Nat.le_ceil z.1
        linarith
    have hVopen : IsOpen V := by
      dsimp [V]
      exact isOpen_Ioo.prod isOpen_univ
    have hMtime (y : ℝ × GKEK.Phase d) (hy : y ∈ V) :
        0 < y.1 ∧ y.1 ≤ (M : ℝ) + 1 := by
      rcases Set.mem_Ioo.mp hy.1 with ⟨hlo, hhi⟩
      have hzt : 0 < z.1 := Set.mem_Ioi.mp hz.1
      exact ⟨by linarith, hhi.le⟩
    have hEqOn : EqOn v (rep M) V := by
      intro y hy
      have hyt := hMtime y hy
      dsimp [v]
      simp only [hyt.1]
      apply hcompat hyt.1
      · have hceil : y.1 ≤ (Ntime y.1 : ℝ) := by
          dsimp [Ntime]
          exact Nat.le_ceil y.1
        exact le_trans hceil (by linarith)
      · exact hyt.2
    refine ⟨V, hVopen, hzV, ?_⟩
    have hsub : Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)) ∩ V ⊆
        Set.Ioc 0 ((M : ℝ) + 1) ×ˢ (Set.univ : Set (GKEK.Phase d)) := by
      intro y hy
      exact ⟨⟨hy.1.1, (hMtime y hy.2).2⟩, Set.mem_univ _⟩
    exact ((hrep M).1.congr_mono (fun y hy => hEqOn hy.2) hsub)
  have hcontinuous : ContinuousOn v
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) :=
    continuousOn_of_locally_continuousOn (fun z hz => hvLocal z hz)
  exact ⟨v, hcontinuous, hvSlice⟩

private theorem existenceSpecialization_sectionRepresentative {d : ℕ}
    (hd : 0 < d) (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hUlip : LocallyLipschitz U) (hUnonneg : ∀ q, 0 ≤ U q)
    (hConf : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (f : GKEK.Phase d → ℝ) (κ : GKEK.Phase d → ℝ)
    (hf : Measurable f)
    (u : ℝ → GKEK.Phase d → ℝ)
    (hInit : u 0 =ᵐ[GKEK.gibbs U ε] f)
    (hSol : GKEK.Internal.Wells.kineticCauchySolution .forward U hUlip
      hUnonneg hConf γ hγ ε hε f (fun _ => 0) κ u) :
    ∃ w : ℝ → GKEK.Phase d → ℝ,
      Measurable (Function.uncurry w) ∧
      (∀ t ≥ 0, w t =ᵐ[GKEK.gibbs U ε] u t) ∧
      (∀ t₀ ≥ 0, Tendsto (fun t => ∫ x,
        (w t x - w t₀ x) ^ 2 ∂GKEK.gibbs U ε) (𝓝[Set.Ici 0] t₀) (𝓝 0)) ∧
      (∀ x, w 0 x = f x) ∧
      (∀ t < 0, ∀ x, w t x = 0) ∧
      ContinuousOn (Function.uncurry w)
        (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
  classical
  obtain ⟨v, hvCont, hvAE⟩ := existenceSpecialization_positiveContinuousRep
    hd U γ ε hγ hε hUlip hUnonneg hConf f κ u hSol
  let D : Set (ℝ × GKEK.Phase d) := Set.Ioi 0 ×ˢ Set.univ
  have hD : IsOpen D := by dsimp [D]; exact isOpen_Ioi.prod isOpen_univ
  let vext : ℝ × GKEK.Phase d → ℝ := D.piecewise v 0
  have hvextMeas : Measurable vext := by
    exact hvCont.measurable_piecewise continuousOn_const hD.measurableSet
  let W : ℝ × GKEK.Phase d → ℝ := fun z => if z.1 = 0 then f z.2 else vext z
  have hzeroSet : MeasurableSet {z : ℝ × GKEK.Phase d | z.1 = 0} :=
    (measurableSet_singleton (0 : ℝ)).preimage measurable_fst
  have hWmeas : Measurable W :=
    Measurable.ite hzeroSet (hf.comp measurable_snd) hvextMeas
  let w : ℝ → GKEK.Phase d → ℝ := fun t x => W (t, x)
  have hwMeas : Measurable (Function.uncurry w) := by
    change Measurable W
    exact hWmeas
  have hWinit (x : GKEK.Phase d) : W (0, x) = f x := by
    simp [W]
  have hWneg (t : ℝ) (ht : t < 0) (x : GKEK.Phase d) : W (t, x) = 0 := by
    have hnot : (t, x) ∉ D := by
      change ¬ (t ∈ Set.Ioi 0 ∧ x ∈ Set.univ)
      simp only [Set.mem_Ioi, Set.mem_univ, and_true]
      exact not_lt_of_ge ht.le
    simp [W, ne_of_lt ht, vext, hnot]
  have hvextEq (z : ℝ × GKEK.Phase d) (hz : z ∈ D) : vext z = v z := by
    simp [vext, hz]
  have hWEq (z : ℝ × GKEK.Phase d) (hz : z ∈ D) : W z = v z := by
    have ht : 0 < z.1 := hz.1
    simp [W, ne_of_gt ht, hvextEq z hz]
  have hWcont : ContinuousOn W D := hvCont.congr hWEq
  have hgibbsAC : GKEK.gibbs U ε ≪ volume := by
    rw [GKEK.gibbs]
    exact MeasureTheory.withDensity_absolutelyContinuous volume _
  have hwAE (t : ℝ) (ht : 0 ≤ t) : w t =ᵐ[GKEK.gibbs U ε] u t := by
    by_cases ht0 : t = 0
    · subst t
      have heq : w 0 = f := by
        funext x
        exact hWinit x
      rw [heq]
      exact hInit.symm
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have haeVol : (fun x => v (t, x)) =ᵐ[volume] u t := hvAE t htpos
      have haeGibbs := hgibbsAC.ae_eq haeVol
      have heq : w t = fun x => v (t, x) := by
        funext x
        exact hWEq (t, x) ⟨htpos, Set.mem_univ _⟩
      rw [heq]
      exact haeGibbs
  have hcontL2 (t₀ : ℝ) (ht₀ : 0 ≤ t₀) :
      Tendsto (fun t => ∫ x, (w t x - w t₀ x) ^ 2 ∂GKEK.gibbs U ε)
        (𝓝[Set.Ici 0] t₀) (𝓝 0) := by
    let T := t₀ + 1
    have hT : 0 < T := by dsimp [T]; linarith
    have htT : t₀ < T := by dsimp [T]; linarith
    have hstrip := hSol.2.2.2.2.2.2.2 T hT
    have hcontStrip := hstrip.cont_L2 t₀ ⟨ht₀, le_of_lt htT⟩
    have hcont := existenceSpecialization_continuityWithinIci htT hcontStrip
    apply hcont.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 ≤ t := by simpa using ht
    have hwt := hwAE t ht0
    have hwt₀ := hwAE t₀ ht₀
    apply integral_congr_ae
    filter_upwards [hwt, hwt₀] with x htx ht₀x
    rw [htx, ht₀x]
  have hwzero (x : GKEK.Phase d) : w 0 x = f x := hWinit x
  have hwnegative (t : ℝ) (ht : t < 0) (x : GKEK.Phase d) : w t x = 0 :=
    hWneg t ht x
  have hwpositiveContinuous : ContinuousOn (Function.uncurry w) D := by
    change ContinuousOn W D
    exact hWcont
  exact ⟨w, hwMeas, hwAE, hcontL2, hwzero, hwnegative, hwpositiveContinuous⟩

private theorem existenceSpecialization_packageWithoutGradient {d : ℕ}
    (hd : 0 < d) (U : GKEK.Pos d → ℝ) (γ ε k : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε)
    (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (B : Set (GKEK.Phase d)) (f : GKEK.Phase d → ℝ) (κ : GKEK.Phase d → ℝ)
    (hf : Measurable f) (hfNonneg : ∀ x, 0 ≤ f x) (hfOne : ∀ x, f x ≤ 1)
    (hκ : ∀ x, κ x = k * B.indicator (fun _ => 1) x)
    (hκBound : GKEK.EssentiallyBoundedOn volume Set.univ κ)
    (hκNonneg : ∀ᵐ x ∂volume, 0 ≤ κ x)
    (u : ℝ → GKEK.Phase d → ℝ) (hInit : u 0 =ᵐ[GKEK.gibbs U ε] f)
    (hSol : GKEK.Internal.Wells.kineticCauchySolution .forward U hUlip
      hU0 hConf γ hγ ε hε f (fun _ => 0) κ u)
    (hUpperAE : ∀ t ≥ 0, u t ≤ᵐ[GKEK.gibbs U ε] (fun _ => 1)) :
    ∃ w : ℝ → GKEK.Phase d → ℝ,
      Measurable (Function.uncurry w) ∧
      (∀ t ≥ 0, w t =ᵐ[GKEK.gibbs U ε] u t) ∧
      (∃ C, ∀ t ≥ 0, ∀ x, |w t x| ≤ C) ∧
      (∀ t₀ ≥ 0, Tendsto (fun t => ∫ x,
        (w t x - w t₀ x) ^ 2 ∂GKEK.gibbs U ε) (𝓝[Set.Ici 0] t₀) (𝓝 0)) ∧
      (∀ x, w 0 x = f x) ∧
      (∀ ψ, GKEK.IsTest ψ →
        ∫ t in Set.Ioi 0, ∫ x, w t x *
          (-GKEK.dT ψ (t, x) - GKEK.adjOp U γ ε ψ (t, x) +
            k * B.indicator (fun _ => 1) x * ψ (t, x)) ∂GKEK.gibbs U ε ∂volume =
          ∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε) ∧
      ContinuousOn (Function.uncurry w)
        (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) ∧
      (∀ t ≥ 0, ∀ x, 0 ≤ w t x ∧ w t x ≤ 1) ∧
      (∀ t < 0, ∀ x, w t x = 0) := by
  obtain ⟨w, hwmeas, hwae, hwcontL2, hwzero, hwnegative, hwcontinuous⟩ :=
    existenceSpecialization_sectionRepresentative hd U γ ε hγ hε hUlip hU0 hConf
      f κ hf u hInit hSol
  have hfAE := existenceSpecialization_nonnegativeAE hd U γ ε hγ hε hUlip hU0
    hConf f κ hκBound hκNonneg u hSol hfNonneg
  have hbounds := existenceSpecialization_sectionBounds U ε hUlip
    f hfNonneg hfOne u w hwzero hwae hwcontinuous hfAE hUpperAE
  have hbounded : ∃ C, ∀ t ≥ 0, ∀ x, |w t x| ≤ C := by
    refine ⟨1, ?_⟩
    intro t ht x
    rcases hbounds t ht x with ⟨hlo, hhi⟩
    exact abs_le.mpr ⟨by linarith, hhi⟩
  have hweak := existenceSpecialization_wholeLineWeak U γ ε k hγ hε hUlip hU0
    hConf B f κ hκ u w hwae hSol
  exact ⟨w, hwmeas, hwae, hbounded, hwcontL2, hwzero, hweak, hwcontinuous,
    hbounds, hwnegative⟩

private theorem existenceSpecialization_upperAEComparison {d : ℕ}
    (hd : 0 < d) (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hConf : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (f : GKEK.Phase d → ℝ) (κ : GKEK.Phase d → ℝ)
    (u : ℝ → GKEK.Phase d → ℝ)
    (hSol : GKEK.Internal.Wells.kineticCauchySolution .forward U hUlip
      hU0 hConf γ hγ ε hε f (fun _ => 0) κ u)
    (hfOne : ∀ x, f x ≤ 1)
    (hOne : ∀ T, 0 < T → GKEK.IsKineticCauchySupersolution .forward U γ ε T
      (fun _ => 1) (fun _ => 0) κ (fun _ _ => 1)) :
    ∀ t ≥ 0, u t ≤ᵐ[GKEK.gibbs U ε] (fun _ => 1) := by
  intro t ht
  let T := t + 1
  have hT : 0 < T := by dsimp [T]; linarith
  have htT : t ∈ Set.Icc 0 T := by
    refine ⟨ht, ?_⟩
    dsimp [T]
    linarith
  have hstrip := hSol.2.2.2.2.2.2.2 T hT
  have hclasses := existenceSpecialization_solutionComparisonClasses
    U γ ε T f κ u hstrip
  have hf : ∀ᵐ x ∂GKEK.gibbs U ε, f x ≤ (fun _ => (1 : ℝ)) x := by
    filter_upwards [] with x
    exact hfOne x
  have hg : ∀ᵐ z ∂((volume.restrict (Set.Ioo 0 T)).prod
      (GKEK.gibbs U ε)), (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) z ≤ 0 := by
    filter_upwards [] with z
    exact le_rfl
  have hcmp := GKEK.Internal.Cauchy.pdeKineticEvolutionComparison
    (Nat.succ_le_iff.mpr hd) U γ ε T hγ hε hT hUlip hU0 hConf
    f (fun _ => 1) (fun _ => 0) (fun _ => 0) κ u (fun _ _ => 1)
    hclasses.1 (hOne T hT) hf hg
  exact hcmp t htT

private theorem existenceSpecialization_terminalMeasurable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (lam : ℝ) (qb : GKEK.Pos d)
    (B : Set (GKEK.Phase d))
    (hB : GKEK.IsTerminal U lam qb B) : MeasurableSet B := by
  rcases hB.1 with ⟨θ, r, hθ, hr, hEq⟩
  rw [hEq]
  change MeasurableSet {x : GKEK.Phase d |
    ‖x.q - qb‖ ^ 2 + ‖x.p + θ • (x.q - qb)‖ ^ 2 ≤ r ^ 2}
  have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
    change Continuous (WithLp.fst (p := (2 : ℝ≥0∞)))
    exact WithLp.continuous_fst (p := 2) (α := GKEK.Pos d) (β := GKEK.Pos d)
  have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (WithLp.snd (p := (2 : ℝ≥0∞)))
    exact WithLp.continuous_snd (p := 2) (α := GKEK.Pos d) (β := GKEK.Pos d)
  have hleft : Continuous (fun x : GKEK.Phase d => ‖x.q - qb‖ ^ 2) :=
    (continuous_norm.comp (hq.sub continuous_const)).pow 2
  have hqsub : Continuous (fun x : GKEK.Phase d => x.q - qb) :=
    hq.sub continuous_const
  have hpshear : Continuous (fun x : GKEK.Phase d => θ • (x.q - qb)) :=
    (continuous_const : Continuous (fun _ : GKEK.Phase d => θ)).smul hqsub
  have hrightInner : Continuous (fun x : GKEK.Phase d => x.p + θ • (x.q - qb)) :=
    hp.add hpshear
  have hright : Continuous (fun x : GKEK.Phase d => ‖x.p + θ • (x.q - qb)‖ ^ 2) :=
    (continuous_norm.comp hrightInner).pow 2
  exact (isClosed_le (hleft.add hright) continuous_const).measurableSet

private theorem existenceSpecialization_confinement {d : ℕ} {qa qb : GKEK.Pos d}
    (U : GKEK.Pos d → ℝ) (hU : GKEK.Standing U qa qb) :
    GKEK.Internal.Cauchy.QuadraticallyConfined U := by
  rcases hU.coercive with ⟨c, hc, C, hC⟩
  refine ⟨c, max C 0, hc, le_max_right _ _, ?_⟩
  intro q
  have hC' : C ≤ max C 0 := le_max_left _ _
  linarith [hC q]

private def existenceSpecialization_phasePDirection {d : ℕ} (i : Fin d) :
    GKEK.Phase d := GKEK.Phase.mk 0 (EuclideanSpace.single i 1)

private def existenceSpecialization_phaseQDirection {d : ℕ} (i : Fin d) :
    GKEK.Phase d := GKEK.Phase.mk (EuclideanSpace.single i 1) 0

private theorem existenceSpecialization_phaseMomentumPartialEqLineDeriv {d : ℕ}
    (ψ : GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d)
    (x : GKEK.Phase d) :
    GKEK.phaseMomentumPartial ψ i x =
      lineDeriv ℝ ψ x (existenceSpecialization_phasePDirection i) := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  let pslice : GKEK.Pos d → ℝ := fun p => ψ (GKEK.Phase.mk x.q p)
  have hpslice : ContDiff ℝ ∞ pslice := by
    have hmap : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) := by
      change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (x.q, p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
    exact hψ.comp hmap
  have hpd : DifferentiableAt ℝ pslice x.p :=
    (hpslice.differentiable (by simp)).differentiableAt
  have hψd : DifferentiableAt ℝ ψ x :=
    (hψ.differentiable (by simp)).differentiableAt
  have hcurve : HasDerivAt (fun t : ℝ => x.p + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.p
  have hpd0 : HasFDerivAt pslice (fderiv ℝ pslice x.p)
      (x.p + (0 : ℝ) • e) := by simpa using hpd.hasFDerivAt
  have hcoord : HasDerivAt (fun t : ℝ => pslice (x.p + t • e))
      (fderiv ℝ pslice x.p e) 0 := by
    simpa [Function.comp_def] using hpd0.comp_hasDerivAt 0 hcurve
  have hphaseCoord (t : ℝ) :
      GKEK.Phase.mk x.q (x.p + t • e) =
        x + t • existenceSpecialization_phasePDirection i := by
    apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
    apply Prod.ext <;>
      simp [existenceSpecialization_phasePDirection, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hfun : (fun t : ℝ => pslice (x.p + t • e)) =
      fun t => ψ (x + t • existenceSpecialization_phasePDirection i) := by
    funext t
    exact congrArg ψ (hphaseCoord t)
  change fderiv ℝ pslice x.p e =
    lineDeriv ℝ ψ x (existenceSpecialization_phasePDirection i)
  rw [lineDeriv, ← hfun]
  exact hcoord.deriv.symm

private theorem existenceSpecialization_phaseGradQCoordEqFDeriv {d : ℕ}
    (ψ : GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d)
    (x : GKEK.Phase d) :
    GKEK.gradQ (fun z => ψ z.2) (0, x) i =
      fderiv ℝ ψ x (existenceSpecialization_phaseQDirection i) := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  let qslice : GKEK.Pos d → ℝ := fun q => ψ (GKEK.Phase.mk q x.p)
  have hqslice : ContDiff ℝ ∞ qslice := by
    have hmap : ContDiff ℝ ∞ (fun q : GKEK.Pos d => GKEK.Phase.mk q x.p) := by
      change ContDiff ℝ ∞ (fun q => WithLp.toLp 2 (q, x.p))
      exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
    exact hψ.comp hmap
  have hqd : DifferentiableAt ℝ qslice x.q :=
    (hqslice.differentiable (by simp)).differentiableAt
  have hψd : DifferentiableAt ℝ ψ x :=
    (hψ.differentiable (by simp)).differentiableAt
  have hcurve : HasDerivAt (fun t : ℝ => x.q + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.q
  have hqd0 : HasFDerivAt qslice (fderiv ℝ qslice x.q)
      (x.q + (0 : ℝ) • e) := by simpa using hqd.hasFDerivAt
  have hcoord : HasDerivAt (fun t : ℝ => qslice (x.q + t • e))
      (fderiv ℝ qslice x.q e) 0 := by
    simpa [Function.comp_def] using hqd0.comp_hasDerivAt 0 hcurve
  have hphaseCoord (t : ℝ) :
      GKEK.Phase.mk (x.q + t • e) x.p =
        x + t • existenceSpecialization_phaseQDirection i := by
    apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
    apply Prod.ext <;>
      simp [existenceSpecialization_phaseQDirection, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hfun : (fun t : ℝ => qslice (x.q + t • e)) =
      fun t => ψ (x + t • existenceSpecialization_phaseQDirection i) := by
    funext t
    exact congrArg ψ (hphaseCoord t)
  change gradient qslice x.q i = _
  rw [show gradient qslice x.q i = fderiv ℝ qslice x.q e by
    calc
      gradient qslice x.q i = inner ℝ (gradient qslice x.q) e := by
        rw [EuclideanSpace.inner_single_right]
        simp
      _ = fderiv ℝ qslice x.q e := inner_gradient_left]
  calc
    fderiv ℝ qslice x.q e = lineDeriv ℝ ψ x
        (existenceSpecialization_phaseQDirection i) := by
      rw [lineDeriv, ← hfun]
      exact hcoord.deriv.symm
    _ = fderiv ℝ ψ x (existenceSpecialization_phaseQDirection i) :=
      (hψd.lineDeriv_eq_fderiv)

private theorem existenceSpecialization_phaseGradQContinuous {d : ℕ}
    (ψ : GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    Continuous (fun x : GKEK.Phase d =>
      GKEK.gradQ (fun z => ψ z.2) (0, x)) := by
  have hc (i : Fin d) : Continuous (fun x : GKEK.Phase d =>
      GKEK.gradQ (fun z => ψ z.2) (0, x) i) := by
    have heq : (fun x : GKEK.Phase d =>
        GKEK.gradQ (fun z => ψ z.2) (0, x) i) =
        fun x => fderiv ℝ ψ x (existenceSpecialization_phaseQDirection i) := by
      funext x
      exact existenceSpecialization_phaseGradQCoordEqFDeriv ψ hψ i x
    rw [heq]
    exact (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hpi : Continuous (fun x : GKEK.Phase d =>
      fun i : Fin d => GKEK.gradQ (fun z => ψ z.2) (0, x) i) := continuous_pi hc
  have heq : (fun x : GKEK.Phase d =>
      GKEK.gradQ (fun z => ψ z.2) (0, x)) =
      fun x => WithLp.toLp 2 (fun i : Fin d =>
        GKEK.gradQ (fun z => ψ z.2) (0, x) i) := by
    funext x
    apply WithLp.ofLp_injective
    rfl
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp hpi

private theorem existenceSpecialization_phaseGradPContinuous {d : ℕ}
    (ψ : GKEK.Phase d → ℝ) (hψ : GKEK.IsPhaseTest ψ) :
    Continuous (fun x : GKEK.Phase d =>
      GKEK.gradP (fun z => ψ z.2) (0, x)) := by
  have hc (i : Fin d) : Continuous (fun x : GKEK.Phase d =>
      GKEK.gradP (fun z => ψ z.2) (0, x) i) := by
    have heq : (fun x : GKEK.Phase d =>
        GKEK.gradP (fun z => ψ z.2) (0, x) i) =
        fun x => fderiv ℝ ψ x (existenceSpecialization_phasePDirection i) := by
      funext x
      calc
        GKEK.gradP (fun z => ψ z.2) (0, x) i =
            GKEK.phaseMomentumPartial ψ i x := by
              change gradient (fun p : GKEK.Pos d => ψ (GKEK.Phase.mk x.q p))
                x.p i = _
              calc
                gradient (fun p : GKEK.Pos d => ψ (GKEK.Phase.mk x.q p)) x.p i =
                    inner ℝ (gradient (fun p : GKEK.Pos d =>
                      ψ (GKEK.Phase.mk x.q p)) x.p) (EuclideanSpace.single i 1) := by
                      rw [EuclideanSpace.inner_single_right]
                      simp
                _ = fderiv ℝ (fun p : GKEK.Pos d =>
                    ψ (GKEK.Phase.mk x.q p)) x.p (EuclideanSpace.single i 1) :=
                      inner_gradient_left
                _ = GKEK.phaseMomentumPartial ψ i x := rfl
        _ = lineDeriv ℝ ψ x (existenceSpecialization_phasePDirection i) :=
              existenceSpecialization_phaseMomentumPartialEqLineDeriv
                ψ hψ.1 i x
        _ = fderiv ℝ ψ x (existenceSpecialization_phasePDirection i) :=
              (hψ.1.differentiable (by norm_num)).differentiableAt
                |>.lineDeriv_eq_fderiv
    rw [heq]
    exact (hψ.1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hpi : Continuous (fun x : GKEK.Phase d =>
      fun i : Fin d => GKEK.gradP (fun z => ψ z.2) (0, x) i) := continuous_pi hc
  have heq : (fun x : GKEK.Phase d =>
      GKEK.gradP (fun z => ψ z.2) (0, x)) =
      fun x => WithLp.toLp 2 (fun i : Fin d =>
        GKEK.gradP (fun z => ψ z.2) (0, x) i) := by
    funext x
    apply WithLp.ofLp_injective
    rfl
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp hpi

private theorem existenceSpecialization_phaseTestCutoff {d : ℕ}
    (χ : GKEK.Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ) :
    ∃ η : GKEK.Phase d → ℝ,
      GKEK.IsPhaseTest η ∧
      (∀ x ∈ tsupport χ, η x = 1) ∧
      (∀ x ∈ tsupport χ, fderiv ℝ η x = 0) ∧
      ∃ V : Set (GKEK.Phase d), IsOpen V ∧ tsupport χ ⊆ V ∧
        ∀ x ∈ V, η x = 1 := by
  let K := tsupport χ
  obtain ⟨r, hr⟩ := hχ.2.isBounded.subset_ball (0 : GKEK.Phase d)
  let R : ℝ := max r 1
  have hR : 0 < R := by dsimp [R]; exact lt_of_lt_of_le zero_lt_one (le_max_right r 1)
  have hKball : K ⊆ Metric.closedBall (0 : GKEK.Phase d) R := by
    intro x hx
    apply Metric.mem_closedBall.mpr
    exact (Metric.mem_ball.mp (hr hx)).le.trans (le_max_left r 1)
  have hKopen : K ⊆ Metric.ball (0 : GKEK.Phase d) R := by
    intro x hx
    apply Metric.mem_ball.mpr
    exact (Metric.mem_ball.mp (hr hx)).trans_le (le_max_left r 1)
  have hopen : IsOpen (Metric.ball (0 : GKEK.Phase d) (R + 1)) := Metric.isOpen_ball
  have hopenR : IsOpen (Metric.ball (0 : GKEK.Phase d) R) := Metric.isOpen_ball
  have hclosed : IsClosed (Metric.closedBall (0 : GKEK.Phase d) R) :=
    Metric.isClosed_closedBall
  have hsub : Metric.closedBall (0 : GKEK.Phase d) R ⊆
      Metric.ball (0 : GKEK.Phase d) (R + 1) :=
    Metric.closedBall_subset_ball (by linarith)
  obtain ⟨η, hηcd, -, hηsupp, hηone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hopen hclosed hsub
  have hηcompact : HasCompactSupport η := by
    change IsCompact (closure (Function.support η))
    rw [hηsupp]
    exact (isCompact_closedBall (0 : GKEK.Phase d) (R + 1)).of_isClosed_subset
      isClosed_closure (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
  refine ⟨η, ⟨hηcd, hηcompact⟩, ?_, ?_, ?_⟩
  · intro x hx
    exact (hηone x).1 (hKball hx)
  · intro x hx
    have hxball : x ∈ Metric.ball (0 : GKEK.Phase d) R := by
      apply Metric.mem_ball.mpr
      exact (Metric.mem_ball.mp (hr hx)).trans_le (le_max_left r 1)
    have heq : η =ᶠ[𝓝 x] fun _ : GKEK.Phase d => (1 : ℝ) := by
      filter_upwards [hopenR.mem_nhds hxball] with y hy
      exact (hηone y).1 (Metric.mem_closedBall.mpr hy.le)
    rw [heq.fderiv_eq]
    simp
  · refine ⟨Metric.ball 0 R, hopenR, hKopen, ?_⟩
    intro x hx
    exact (hηone x).1 (Metric.mem_closedBall.mpr hx.le)

private theorem existenceSpecialization_phaseHamiltonianZeroOutside {d : ℕ}
    (U : GKEK.Pos d → ℝ) (χ : GKEK.Phase d → ℝ)
    (_hχ : GKEK.IsPhaseTest χ) (x : GKEK.Phase d)
    (hx : x ∉ tsupport χ) :
    GKEK.Internal.Cauchy.hamiltonianTransport U (fun z => χ z.2) (0, x) = 0 := by
  have hlocalχ : χ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    notMem_tsupport_iff_eventuallyEq.mp hx
  have hlocal : (fun z : ℝ × GKEK.Phase d => χ z.2) =ᶠ[𝓝 (0, x)]
      fun _ => (0 : ℝ) := by
    exact hlocalχ.comp_tendsto continuous_snd.continuousAt.tendsto
  have hdiff := existenceSpecialization_differentialCongr
    (fun z : ℝ × GKEK.Phase d => χ z.2) (fun _ => (0 : ℝ)) (0, x) hlocal
  unfold GKEK.Internal.Cauchy.hamiltonianTransport
  rw [hdiff.2.1, hdiff.2.2.1]
  simp [GKEK.gradQ, GKEK.gradP]

private theorem existenceSpecialization_phaseDissipationZeroOutside {d : ℕ}
    (γ ε : ℝ) (χ : GKEK.Phase d → ℝ) (_hχ : GKEK.IsPhaseTest χ)
    (x : GKEK.Phase d) (hx : x ∉ tsupport χ) :
    γ * ε * GKEK.lapP (fun z => χ z.2) (0, x) -
      γ * inner ℝ x.p (GKEK.gradP (fun z => χ z.2) (0, x)) = 0 := by
  have hlocalχ : χ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    notMem_tsupport_iff_eventuallyEq.mp hx
  have hlocal : (fun z : ℝ × GKEK.Phase d => χ z.2) =ᶠ[𝓝 (0, x)]
      fun _ => (0 : ℝ) := by
    exact hlocalχ.comp_tendsto continuous_snd.continuousAt.tendsto
  have hdiff := existenceSpecialization_differentialCongr
    (fun z : ℝ × GKEK.Phase d => χ z.2) (fun _ => (0 : ℝ)) (0, x) hlocal
  rw [hdiff.2.2.2, hdiff.2.2.1]
  simp [GKEK.lapP, GKEK.gradP]

private theorem existenceSpecialization_normBoundOnCompact {α β : Type*}
    [TopologicalSpace α] [T2Space α] [NormedAddCommGroup β] [NormedSpace ℝ β]
    {K : Set α} (hK : IsCompact K) (f : α → β) (hf : Continuous f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨R, hR⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : β)).mp (hK.image hf).isBounded
  refine ⟨max R 0, le_max_right _ _, ?_⟩
  intro x hx
  have hxf : f x ∈ Metric.closedBall (0 : β) R := hR ⟨x, hx, rfl⟩
  have hdist : dist (f x) 0 ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hxf
  simpa [dist_zero_right] using le_trans hdist (le_max_left R 0)

private theorem existenceSpecialization_phaseGradPZeroOutside {d : ℕ}
    (χ : GKEK.Phase d → ℝ) (x : GKEK.Phase d)
    (hx : x ∉ tsupport χ) :
    GKEK.gradP (fun z => χ z.2) (0, x) = 0 := by
  have hlocalχ : χ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    notMem_tsupport_iff_eventuallyEq.mp hx
  have hlocal : (fun z : ℝ × GKEK.Phase d => χ z.2) =ᶠ[𝓝 (0, x)]
      fun _ => (0 : ℝ) := by
    exact hlocalχ.comp_tendsto continuous_snd.continuousAt.tendsto
  have hdiff := existenceSpecialization_differentialCongr
    (fun z : ℝ × GKEK.Phase d => χ z.2) (fun _ => (0 : ℝ)) (0, x) hlocal
  rw [hdiff.2.2.1]
  simp [GKEK.gradP]

private theorem existenceSpecialization_gradientMeasurable {d : ℕ}
    (U : GKEK.Pos d → ℝ) :
    Measurable (fun x : GKEK.Phase d => gradient U x.q) := by
  change Measurable (fun x : GKEK.Phase d =>
    (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm (fderiv ℝ U x.q))
  exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.continuous.measurable.comp
    ((measurable_fderiv ℝ U).comp
      (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).measurable)

set_option linter.style.haveILetI false in
private theorem existenceSpecialization_phaseAdjointIntegralZero {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hUlip : LocallyLipschitz U) (hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U)
    (χ : GKEK.Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ) :
    Integrable (fun x => GKEK.adjOp U γ ε (fun z => χ z.2) (0, x))
        (GKEK.gibbs U ε) ∧
      ∫ x, GKEK.adjOp U γ ε (fun z => χ z.2) (0, x) ∂GKEK.gibbs U ε = 0 := by
  classical
  let K : Set (GKEK.Phase d) := tsupport χ
  have hK : IsCompact K := hχ.2
  obtain ⟨η, hη, hηK, hηderiv, hηopen⟩ :=
    existenceSpecialization_phaseTestCutoff χ hχ
  rcases hηopen with ⟨V, hVopen, hKV, hVone⟩
  let H : GKEK.Phase d → ℝ := fun x =>
    GKEK.Internal.Cauchy.hamiltonianTransport U (fun z => χ z.2) (0, x)
  let D : GKEK.Phase d → ℝ := fun x =>
    γ * ε * GKEK.lapP (fun z => χ z.2) (0, x) -
      γ * inner ℝ x.p (GKEK.gradP (fun z => χ z.2) (0, x))
  let Hη : GKEK.Phase d → ℝ := fun x =>
    GKEK.Internal.Cauchy.hamiltonianTransport U (fun z => η z.2) (0, x)
  have hHsupport : Function.support H ⊆ K := by
    intro x hx
    by_contra hxK
    exact (Function.mem_support.mp hx)
      (existenceSpecialization_phaseHamiltonianZeroOutside U χ hχ x hxK)
  have hDsupport : Function.support D ⊆ K := by
    intro x hx
    by_contra hxK
    exact (Function.mem_support.mp hx)
      (existenceSpecialization_phaseDissipationZeroOutside γ ε χ hχ x hxK)
  have hGradPχsupport :
      Function.support (fun x => GKEK.gradP (fun z => χ z.2) (0, x)) ⊆ K := by
    intro x hx
    by_contra hxK
    exact (Function.mem_support.mp hx)
      (existenceSpecialization_phaseGradPZeroOutside χ x hxK)
  have hGradQcont : Continuous (fun x : GKEK.Phase d =>
      GKEK.gradQ (fun z => χ z.2) (0, x)) :=
    existenceSpecialization_phaseGradQContinuous χ hχ.1
  have hGradPcont : Continuous (fun x : GKEK.Phase d =>
      GKEK.gradP (fun z => χ z.2) (0, x)) :=
    existenceSpecialization_phaseGradPContinuous χ hχ
  have hLapcont : Continuous (fun x : GKEK.Phase d =>
      GKEK.lapP (fun z => χ z.2) (0, x)) := by
    rw [show (fun x : GKEK.Phase d => GKEK.lapP (fun z => χ z.2) (0, x)) =
        fun x => ∑ i : Fin d,
          (iteratedFDeriv ℝ 2 χ x)
            ![existenceSpecialization_phasePDirection i,
              existenceSpecialization_phasePDirection i] by
      funext x
      exact GKEK.Internal.Cauchy.lapP_eq_sum_iteratedFDeriv χ
        (hχ.1.of_le (by norm_num)) x]
    apply continuous_finsetSum
    intro i hi
    have hiter : Continuous (iteratedFDeriv ℝ 2 χ) :=
      hχ.1.continuous_iteratedFDeriv (by norm_num)
    let v : Fin 2 → GKEK.Phase d :=
      ![existenceSpecialization_phasePDirection i,
        existenceSpecialization_phasePDirection i]
    have heval : Continuous
        (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => GKEK.Phase d) ℝ => T v) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => GKEK.Phase d) ℝ v).continuous
    convert heval.comp hiter using 1
    ext x
    rfl
  have hpcont : Continuous (fun x : GKEK.Phase d => x.p) :=
    WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
  have hρcont : Continuous (GKEK.gibbsDensity U ε) := by
    have hU : Continuous U := hUlip.continuous
    have hq : Continuous (fun x : GKEK.Phase d => x.q) :=
      WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
    have hp : Continuous (fun x : GKEK.Phase d => ‖x.p‖) :=
      continuous_norm.comp hpcont
    have hUq : Continuous (fun x : GKEK.Phase d => U x.q) := hU.comp hq
    have hham : Continuous (GKEK.ham U) := by
      unfold GKEK.ham
      exact hUq.add (((continuous_pow 2).comp hp).div_const 2)
    unfold GKEK.gibbsDensity
    exact Real.continuous_exp.comp (hham.neg.div_const ε)
  have hHmeas : Measurable H := by
    dsimp [H]
    have hp : Measurable (fun x : GKEK.Phase d => x.p) := hpcont.measurable
    have hU : Measurable (fun x : GKEK.Phase d => gradient U x.q) :=
      existenceSpecialization_gradientMeasurable U
    exact (hp.inner hGradQcont.measurable).sub
      (hU.inner hGradPcont.measurable)
  have hHcontTerms : Continuous (fun x : GKEK.Phase d =>
      inner ℝ x.p (GKEK.gradQ (fun z => χ z.2) (0, x))) :=
    hpcont.inner hGradQcont
  have hDcont : Continuous D := by
    dsimp [D]
    exact (continuous_const.mul hLapcont).sub
      (continuous_const.mul (hpcont.inner hGradPcont))
  let Kq : Set (GKEK.Pos d) := GKEK.Phase.q '' K
  have hKq : IsCompact Kq :=
    hK.image (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d))
  obtain ⟨BU, hBU, hUbound⟩ :=
    existenceSpecialization_gradientBoundOnCompact U hUlip Kq hKq
  obtain ⟨Bp, hBp, hpbound⟩ :=
    existenceSpecialization_normBoundOnCompact hK (fun x : GKEK.Phase d => x.p) hpcont
  obtain ⟨Bq, hBq, hQbound⟩ :=
    existenceSpecialization_normBoundOnCompact hK
      (fun x => GKEK.gradQ (fun z => χ z.2) (0, x)) hGradQcont
  obtain ⟨BgradP, hBgradP, hPbound⟩ :=
    existenceSpecialization_normBoundOnCompact hK
      (fun x => GKEK.gradP (fun z => χ z.2) (0, x)) hGradPcont
  obtain ⟨Blap, hBlap, hLapbound⟩ :=
    existenceSpecialization_normBoundOnCompact hK
      (fun x => GKEK.lapP (fun z => χ z.2) (0, x)) hLapcont
  have hUbound' (x : GKEK.Phase d) (hx : x ∈ K) :
      ‖gradient U x.q‖ ≤ BU := hUbound x.q ⟨x, hx, rfl⟩
  let CH : ℝ := Bp * Bq + BU * BgradP
  let CD : ℝ := |γ * ε| * Blap + |γ| * (Bp * BgradP)
  have hCH : 0 ≤ CH := by
    dsimp [CH]
    positivity
  have hCD : 0 ≤ CD := by
    dsimp [CD]
    positivity
  have hHbound (x : GKEK.Phase d) (hx : x ∈ K) : ‖H x‖ ≤ CH := by
    have hfirst : ‖inner ℝ x.p
        (GKEK.gradQ (fun z => χ z.2) (0, x))‖ ≤ Bp * Bq := by
      calc
        _ ≤ ‖x.p‖ * ‖GKEK.gradQ (fun z => χ z.2) (0, x)‖ := norm_inner_le_norm _ _
        _ ≤ Bp * Bq := mul_le_mul (hpbound x hx) (hQbound x hx)
            (norm_nonneg _) hBp
    have hsecond : ‖inner ℝ (gradient U x.q)
        (GKEK.gradP (fun z => χ z.2) (0, x))‖ ≤ BU * BgradP := by
      calc
        _ ≤ ‖gradient U x.q‖ *
          ‖GKEK.gradP (fun z => χ z.2) (0, x)‖ := norm_inner_le_norm _ _
        _ ≤ BU * BgradP := mul_le_mul (hUbound' x hx) (hPbound x hx)
            (norm_nonneg _) hBU
    calc
      ‖H x‖ ≤ ‖inner ℝ x.p (GKEK.gradQ (fun z => χ z.2) (0, x))‖ +
          ‖inner ℝ (gradient U x.q) (GKEK.gradP (fun z => χ z.2) (0, x))‖ :=
        norm_sub_le _ _
      _ ≤ CH := by dsimp [CH]; exact add_le_add hfirst hsecond
  have hDbound (x : GKEK.Phase d) (hx : x ∈ K) : ‖D x‖ ≤ CD := by
    have hinner : ‖inner ℝ x.p (GKEK.gradP (fun z => χ z.2) (0, x))‖ ≤
        Bp * BgradP := by
      calc
        _ ≤ ‖x.p‖ * ‖GKEK.gradP (fun z => χ z.2) (0, x)‖ := norm_inner_le_norm _ _
        _ ≤ Bp * BgradP := mul_le_mul (hpbound x hx) (hPbound x hx)
            (norm_nonneg _) hBp
    calc
      ‖D x‖ ≤ |γ * ε| * ‖GKEK.lapP (fun z => χ z.2) (0, x)‖ +
          |γ| * ‖inner ℝ x.p (GKEK.gradP (fun z => χ z.2) (0, x))‖ := by
            dsimp [D]
            calc
              _ ≤ ‖γ * ε * GKEK.lapP (fun z => χ z.2) (0, x)‖ +
                ‖γ * inner ℝ x.p (GKEK.gradP (fun z => χ z.2) (0, x))‖ := norm_sub_le _ _
              _ = _ := by
                simp only [norm_mul, Real.norm_eq_abs]
                rw [abs_mul]
      _ ≤ CD := by
        dsimp [CD]
        exact add_le_add (mul_le_mul_of_nonneg_left (hLapbound x hx) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hinner (abs_nonneg _))
  have hHglobal : ∀ x, ‖H x‖ ≤ CH := by
    intro x
    by_cases hx : x ∈ K
    · exact hHbound x hx
    · have hzero := existenceSpecialization_phaseHamiltonianZeroOutside U χ hχ x hx
      simp [H, hzero, hCH]
  have hDglobal : ∀ x, ‖D x‖ ≤ CD := by
    intro x
    by_cases hx : x ∈ K
    · exact hDbound x hx
    · have hzero := existenceSpecialization_phaseDissipationZeroOutside γ ε χ hχ x hx
      simp [D, hzero, hCD]
  haveI instAssemblyEkKilledPhaseGibbsFinite :
      IsFiniteMeasure (GKEK.gibbs U ε) :=
    GKEK.Internal.Cauchy.pdeKineticEvolutionComparisonGibbsFinite
      U ε hε hUlip hConf
  have hHint : Integrable H (GKEK.gibbs U ε) :=
    Integrable.of_bound hHmeas.aestronglyMeasurable CH (ae_of_all _ hHglobal)
  have hDint : Integrable D (GKEK.gibbs U ε) :=
    Integrable.of_bound hDcont.measurable.aestronglyMeasurable CD
      (ae_of_all _ hDglobal)
  have hAdjEq (x : GKEK.Phase d) :
      GKEK.adjOp U γ ε (fun z => χ z.2) (0, x) = -H x + D x := by
    simp [GKEK.adjOp, GKEK.Internal.Cauchy.hamiltonianTransport, H, D,
      GKEK.gradQ, GKEK.gradP, GKEK.lapP]
    ring
  have hAdjInt : Integrable
      (fun x => GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)) (GKEK.gibbs U ε) := by
    apply (hHint.neg.add hDint).congr
    exact ae_of_all _ (fun x => (hAdjEq x).symm)
  let Hη' : GKEK.Phase d → ℝ := fun x =>
    GKEK.Internal.Cauchy.hamiltonianTransport U (fun z => η z.2) (0, x)
  have hHηzero (x : GKEK.Phase d) (hx : x ∈ K) : Hη' x = 0 := by
    have hxV : x ∈ V := hKV hx
    have hVmem : {z : ℝ × GKEK.Phase d | z.2 ∈ V} ∈ 𝓝 (0, x) := by
      exact continuous_snd.continuousAt.preimage_mem_nhds (hVopen.mem_nhds hxV)
    have hlocal : (fun z : ℝ × GKEK.Phase d => η z.2) =ᶠ[𝓝 (0, x)]
        fun _ => (1 : ℝ) := by
      filter_upwards [hVmem] with z hz
      exact hVone z.2 hz
    have hdiff := existenceSpecialization_differentialCongr
      (fun z : ℝ × GKEK.Phase d => η z.2) (fun _ => (1 : ℝ)) (0, x) hlocal
    unfold Hη' GKEK.Internal.Cauchy.hamiltonianTransport
    rw [hdiff.2.1, hdiff.2.2.1]
    simp [GKEK.gradQ, GKEK.gradP]
  have hχHηzero : (fun x => χ x * Hη' x) = fun _ => 0 := by
    funext x
    by_cases hx : x ∈ K
    · simp [hHηzero x hx]
    · have hxχ : χ x = 0 := by
        by_contra hne
        exact hx (subset_tsupport χ (Function.mem_support.mpr hne))
      simp [hxχ]
  have hHeta : ∫ x, η x * H x ∂GKEK.gibbs U ε = 0 := by
    have hPair := GKEK.Internal.Cauchy.pdeK1CoreEnergyWeightedIbp
      U γ ε hγ hε hUlip η χ hη hχ
    calc
      ∫ x, η x * H x ∂GKEK.gibbs U ε =
          -∫ x, χ x * Hη' x ∂GKEK.gibbs U ε := by
            simpa [H, Hη'] using hPair.1
      _ = 0 := by rw [hχHηzero]; simp
  have hHzero : ∫ x, H x ∂GKEK.gibbs U ε = 0 := by
    calc
      ∫ x, H x ∂GKEK.gibbs U ε = ∫ x, η x * H x ∂GKEK.gibbs U ε := by
        apply integral_congr_ae
        filter_upwards with x
        by_cases hx : x ∈ K
        · simp [hηK x hx]
        · have hzero := existenceSpecialization_phaseHamiltonianZeroOutside U χ hχ x hx
          simp [H, hzero]
      _ = 0 := hHeta
  have hGradPηzero (x : GKEK.Phase d) (hx : x ∈ K) :
      GKEK.gradP (fun z => η z.2) (0, x) = 0 := by
    have hxV : x ∈ V := hKV hx
    have hVmem : {z : ℝ × GKEK.Phase d | z.2 ∈ V} ∈ 𝓝 (0, x) := by
      exact continuous_snd.continuousAt.preimage_mem_nhds (hVopen.mem_nhds hxV)
    have hlocal : (fun z : ℝ × GKEK.Phase d => η z.2) =ᶠ[𝓝 (0, x)]
        fun _ => (1 : ℝ) := by
      filter_upwards [hVmem] with z hz
      exact hVone z.2 hz
    have hdiff := existenceSpecialization_differentialCongr
      (fun z : ℝ × GKEK.Phase d => η z.2) (fun _ => (1 : ℝ)) (0, x) hlocal
    rw [hdiff.2.2.1]
    simp [GKEK.gradP]
  have hGradPairZero (x : GKEK.Phase d) :
      inner ℝ (GKEK.gradP (fun z => η z.2) (0, x))
        (GKEK.gradP (fun z => χ z.2) (0, x)) = 0 := by
    by_cases hx : x ∈ K
    · simp [hGradPηzero x hx]
    · have hzero := existenceSpecialization_phaseGradPZeroOutside χ x hx
      simp [hzero]
  have hDeta : ∫ x, η x * D x ∂GKEK.gibbs U ε = 0 := by
    have hPair := GKEK.Internal.Cauchy.pdeK1CoreEnergyWeightedIbp
      U γ ε hγ hε hUlip η χ hη hχ
    calc
      ∫ x, η x * D x ∂GKEK.gibbs U ε =
          -γ * ε * ∫ x, inner ℝ
            (GKEK.gradP (fun z => η z.2) (0, x))
            (GKEK.gradP (fun z => χ z.2) (0, x)) ∂GKEK.gibbs U ε := by
              simpa [D] using hPair.2
      _ = 0 := by
        have hzero : (fun x => inner ℝ
            (GKEK.gradP (fun z => η z.2) (0, x))
            (GKEK.gradP (fun z => χ z.2) (0, x)) : GKEK.Phase d → ℝ) =
            fun _ => 0 := funext hGradPairZero
        rw [hzero]
        simp
  have hDzero : ∫ x, D x ∂GKEK.gibbs U ε = 0 := by
    calc
      ∫ x, D x ∂GKEK.gibbs U ε = ∫ x, η x * D x ∂GKEK.gibbs U ε := by
        apply integral_congr_ae
        filter_upwards with x
        by_cases hx : x ∈ K
        · simp [hηK x hx]
        · have hzero := existenceSpecialization_phaseDissipationZeroOutside
            γ ε χ hχ x hx
          simp [D, hzero]
      _ = 0 := hDeta
  refine ⟨hAdjInt, ?_⟩
  have hAdjEqFun : (fun x => GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)) =
      fun x => -H x + D x := funext hAdjEq
  calc
    ∫ x, GKEK.adjOp U γ ε (fun z => χ z.2) (0, x) ∂GKEK.gibbs U ε =
        ∫ x, -H x + D x ∂GKEK.gibbs U ε := by rw [hAdjEqFun]
    _ = (∫ x, -H x ∂GKEK.gibbs U ε) +
        ∫ x, D x ∂GKEK.gibbs U ε := integral_add hHint.neg hDint
    _ = 0 := by rw [integral_neg, hHzero, hDzero]; simp

private theorem existenceSpecialization_phaseSliceTest {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (t : ℝ) : GKEK.IsPhaseTest (fun x => ψ (t, x)) := by
  refine ⟨hψ.1.comp (by fun_prop), ?_⟩
  change IsCompact (tsupport (fun x : GKEK.Phase d => ψ (t, x)))
  have hKx : IsCompact (Prod.snd '' tsupport ψ) := hψ.2.image continuous_snd
  have hsupport : tsupport (fun x : GKEK.Phase d => ψ (t, x)) ⊆
      Prod.snd '' tsupport ψ := by
    intro x hx
    have hpull : x ∈ (fun x : GKEK.Phase d => (t, x)) ⁻¹' tsupport ψ :=
      tsupport_comp_subset_preimage ψ (by fun_prop) hx
    exact ⟨(t, x), hpull, rfl⟩
  exact hKx.of_isClosed_subset
    (isClosed_tsupport (f := fun x : GKEK.Phase d => ψ (t, x))) hsupport

private theorem existenceSpecialization_timePartialContDiff {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (GKEK.dT ψ) := by
  let f : (ℝ × GKEK.Phase d) → ℝ → ℝ := fun z t => ψ (t, z.2)
  have hslice : ContDiff ℝ ∞ (Function.uncurry f) := by
    apply hψ.comp
    exact contDiff_snd.prodMk (by fun_prop)
  have htime : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      fderiv ℝ (f z) z.1 (1 : ℝ)) :=
    hslice.fderiv_apply (by fun_prop) contDiff_const (by simp)
  have heq : GKEK.dT ψ = fun z => fderiv ℝ (f z) z.1 (1 : ℝ) := by
    funext z
    change deriv (f z) z.1 = fderiv ℝ (f z) z.1 (1 : ℝ)
    exact (fderiv_apply_one_eq_deriv (f := f z) (x := z.1)).symm
  rw [heq]
  exact htime

private theorem existenceSpecialization_timeDerivativeIntegralZero {d : ℕ}
    (T : ℝ) (hT : 0 < T) (ψ : ℝ × GKEK.Phase d → ℝ)
    (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ Set.Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))
    (x : GKEK.Phase d) :
    ∫ t in Set.Ioo 0 T, GKEK.dT ψ (t, x) ∂volume = 0 := by
  let line : ℝ → ℝ := fun t => ψ (t, x)
  have hlineCont : ContDiff ℝ ∞ line :=
    hψ.1.comp (contDiff_id.prodMk contDiff_const)
  have hlineDerivIntegrable : IntervalIntegrable (deriv line) volume 0 T :=
    (hlineCont.continuous_deriv (by norm_num)).intervalIntegrable 0 T
  have hzero (s : ℝ) (hs : s = 0 ∨ s = T) : line s = 0 := by
    by_contra hne
    have hmem : (s, x) ∈ Function.support ψ := Function.mem_support.mpr hne
    have hts : (s, x) ∈ tsupport ψ := subset_tsupport ψ hmem
    have hstrip := hψD hts
    rcases hs with rfl | rfl
    · exact (not_lt_of_ge le_rfl) hstrip.1.1
    · exact (not_lt_of_ge le_rfl) hstrip.1.2
  calc
    ∫ t in Set.Ioo 0 T, GKEK.dT ψ (t, x) ∂volume =
        ∫ t in Set.Ioc 0 T, GKEK.dT ψ (t, x) ∂volume :=
          (integral_Ioc_eq_integral_Ioo).symm
    _ = ∫ t in 0..T, GKEK.dT ψ (t, x) ∂volume :=
          (intervalIntegral.integral_of_le hT.le).symm
    _ = line T - line 0 := by
      calc
        _ = ∫ t in 0..T, deriv line t ∂volume := by
          apply intervalIntegral.integral_congr
          intro t _
          rfl
        _ = line T - line 0 :=
          intervalIntegral.integral_deriv_eq_sub
            (fun t _ => hlineCont.differentiable (by norm_num) t)
            hlineDerivIntegrable
    _ = 0 := by rw [hzero T (Or.inr rfl), hzero 0 (Or.inl rfl), sub_self]

set_option linter.style.haveILetI false in
private theorem existenceSpecialization_timeDerivativeProductIntegralZero {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε)
    (hUlip : LocallyLipschitz U) (hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U)
    (hT : 0 < T) (ψ : ℝ × GKEK.Phase d → ℝ)
    (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ Set.Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) :
    ∫ t in Set.Ioo 0 T, ∫ x, GKEK.dT ψ (t, x) ∂GKEK.gibbs U ε ∂volume = 0 := by
  let μ := volume.restrict (Set.Ioo 0 T)
  let ν := GKEK.gibbs U ε
  let f : ℝ × GKEK.Phase d → ℝ := GKEK.dT ψ
  haveI instAssemblyEqEkKilledTimeProductFinite : IsFiniteMeasure (μ.prod ν) :=
    GKEK.Internal.Cauchy.pdeKineticEvolutionComparisonStripFinite
      U ε T hε hUlip hConf
  have hcompact : HasCompactSupport f := hψ.2.of_isClosed_subset
    (isClosed_tsupport (f := f)) (existenceSpecialization_dT_tsupport ψ)
  have hcont : Continuous f :=
    (existenceSpecialization_timePartialContDiff ψ hψ.1).continuous
  have hfint : Integrable f (μ.prod ν) := hcont.integrable_of_hasCompactSupport hcompact
  have htime (x : GKEK.Phase d) :
      ∫ t in Set.Ioo 0 T, f (t, x) ∂volume = 0 := by
    simpa [f] using existenceSpecialization_timeDerivativeIntegralZero T hT ψ hψ hψD x
  calc
    ∫ t in Set.Ioo 0 T, ∫ x, f (t, x) ∂ν ∂volume = ∫ z, f z ∂(μ.prod ν) :=
      (integral_prod f hfint).symm
    _ = ∫ x, ∫ t in Set.Ioo 0 T, f (t, x) ∂volume ∂ν :=
      integral_prod_symm f hfint
    _ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [] with x
      exact htime x

set_option linter.style.haveILetI false in
private theorem existenceSpecialization_constantOneSupersolution {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε k T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hk : 0 < k) (hT : 0 < T)
    (hUlip : LocallyLipschitz U) (hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U)
    (B : Set (GKEK.Phase d)) (hB : MeasurableSet B) :
    GKEK.IsKineticCauchySupersolution .forward U γ ε T
      (fun _ => 1) (fun _ => 0)
      (fun x => k * B.indicator (fun _ => 1) x) (fun _ _ => 1) := by
  classical
  let κ : GKEK.Phase d → ℝ := fun x => k * B.indicator (fun _ => 1) x
  let D : Set (ℝ × GKEK.Phase d) := Set.Ioo 0 T ×ˢ Set.univ
  have hD : IsOpen D := by dsimp [D]; exact isOpen_Ioo.prod isOpen_univ
  haveI instAssemblyEqEkKilledSupersolutionGibbsFinite :
      IsFiniteMeasure (GKEK.gibbs U ε) :=
    GKEK.Internal.Cauchy.pdeKineticEvolutionComparisonGibbsFinite U ε hε hUlip hConf
  haveI instAssemblyEqEkKilledSupersolutionStripFinite :
      IsFiniteMeasure ((volume.restrict (Set.Ioo 0 T)).prod (GKEK.gibbs U ε)) :=
    GKEK.Internal.Cauchy.pdeKineticEvolutionComparisonStripFinite
      U ε T hε hUlip hConf
  have hκMeas : Measurable κ := by
    dsimp [κ]
    exact measurable_const.mul (Measurable.indicator measurable_const hB)
  have hκbound : ∀ x, |κ x| ≤ k := by
    intro x
    by_cases hx : x ∈ B
    · simp [κ, hx, abs_of_pos hk]
    · simp [κ, hx, hk.le]
  have hκnonneg : ∀ x, 0 ≤ κ x := by
    intro x
    by_cases hx : x ∈ B
    · simp [κ, hx, hk.le]
    · simp [κ, hx]
  have hdata : GKEK.IsBoundedKineticCauchyData T (fun _ => (1 : ℝ))
      (fun _ : ℝ × GKEK.Phase d => 0) κ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold GKEK.EssentiallyBoundedOn
      exact memLp_top_of_bound aestronglyMeasurable_const 1
        (by filter_upwards [] with x; simp)
    · change MemLp (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) ⊤
        (volume.restrict (Set.Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))))
      exact MemLp.zero
    · unfold GKEK.EssentiallyBoundedOn
      apply memLp_top_of_bound hκMeas.aestronglyMeasurable k
      filter_upwards [] with x
      rw [Real.norm_eq_abs]
      exact hκbound x
    · filter_upwards [] with x
      exact hκnonneg x
  have hbounded : GKEK.EssentiallyBoundedOn volume
      (Set.Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (fun _ : ℝ × GKEK.Phase d => (1 : ℝ)) := by
    unfold GKEK.EssentiallyBoundedOn
    change MemLp (fun _ : ℝ × GKEK.Phase d => (1 : ℝ)) ⊤
      (volume.restrict (Set.Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))))
    exact memLp_top_of_bound aestronglyMeasurable_const 1
      (by filter_upwards [] with z; simp)
  have hweakGrad := existenceSpecialization_constantWeakGradient D hD 1
  have hadm : GKEK.KineticCauchyComparisonAdmissible U ε T
      (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)) κ (fun _ _ => (1 : ℝ)) := by
    refine ⟨hT, hdata, hbounded, ?_, ?_, ?_⟩
    · refine ⟨fun _ => 0, ?_, ?_, hweakGrad⟩
      · exact memLp_const 1
      · exact MemLp.zero
    · refine ⟨?_, ?_⟩
      · intro t ht
        exact memLp_const 1
      · intro t ht
        simpa [sub_self] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ))
          (𝓝[Set.Icc 0 T] t) (𝓝 0))
    · filter_upwards [] with x
      rfl
  have hψstrip (ψ : ℝ × GKEK.Phase d → ℝ)
      (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
      (hψD : tsupport ψ ⊆ Set.Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) :
      ∀ t, Integrable (fun x => GKEK.dT ψ (t, x)) (GKEK.gibbs U ε) := by
    intro t
    have hK : IsCompact (Prod.snd '' tsupport ψ) := hψ.2.image continuous_snd
    have hsupp : tsupport (fun x : GKEK.Phase d => GKEK.dT ψ (t, x)) ⊆
        Prod.snd '' tsupport ψ := by
      intro x hx
      have hpull : x ∈ (fun x : GKEK.Phase d => (t, x)) ⁻¹' tsupport (GKEK.dT ψ) :=
        tsupport_comp_subset_preimage (GKEK.dT ψ) (by fun_prop) hx
      exact ⟨(t, x), (existenceSpecialization_dT_tsupport ψ) hpull, rfl⟩
    have hsliceCont : Continuous (fun x : GKEK.Phase d => GKEK.dT ψ (t, x)) :=
      (existenceSpecialization_timePartialContDiff ψ hψ.1).continuous.comp
        (continuous_const.prodMk continuous_id)
    have hcompact : HasCompactSupport (fun x : GKEK.Phase d => GKEK.dT ψ (t, x)) :=
      hK.of_isClosed_subset (isClosed_tsupport _) hsupp
    exact hsliceCont.integrable_of_hasCompactSupport hcompact
  refine ⟨hadm, ?_⟩
  intro ψ hψ hψD hψnonneg
  have hχslice (t : ℝ) : GKEK.IsPhaseTest (fun x => ψ (t, x)) :=
    existenceSpecialization_phaseSliceTest ψ hψ t
  have hdtInt (t : ℝ) : Integrable (fun x => GKEK.dT ψ (t, x))
      (GKEK.gibbs U ε) := hψstrip ψ hψ hψD t
  have hadjInt (t : ℝ) : Integrable
      (fun x => GKEK.adjOp U γ ε ψ (t, x)) (GKEK.gibbs U ε) := by
    have h := existenceSpecialization_phaseAdjointIntegralZero U γ ε hγ hε
      hUlip hConf (fun x => ψ (t, x)) (hχslice t)
    exact h.1.congr (ae_of_all _ (fun _ => rfl))
  have hadjZero (t : ℝ) : ∫ x, GKEK.adjOp U γ ε ψ (t, x)
      ∂GKEK.gibbs U ε = 0 := by
    have h := existenceSpecialization_phaseAdjointIntegralZero U γ ε hγ hε
      hUlip hConf (fun x => ψ (t, x)) (hχslice t)
    convert h.2 using 1
    apply integral_congr_ae
    filter_upwards [] with x
    rfl
  have hsourceBound : ∃ C : ℝ, 0 ≤ C ∧
      ∀ z : ℝ × GKEK.Phase d, |ψ z| ≤ C := by
    obtain ⟨C, hC, hbound⟩ :=
      existenceSpecialization_normBoundOnCompact hψ.2 ψ hψ.1.continuous
    refine ⟨C, hC, ?_⟩
    intro z
    by_cases hz : z ∈ tsupport ψ
    · simpa [Real.norm_eq_abs] using hbound z hz
    · have hzSupport : z ∉ Function.support ψ := fun hm => hz (subset_tsupport ψ hm)
      have hzero : ψ z = 0 := not_ne_iff.mp (by simpa [Function.mem_support] using hzSupport)
      simp [hzero, hC]
  rcases hsourceBound with ⟨C, hC, hψbound⟩
  have hsourceMeas : Measurable (fun z : ℝ × GKEK.Phase d => κ z.2 * ψ z) :=
    hκMeas.comp measurable_snd |>.mul hψ.1.continuous.measurable
  have hsourceProductInt : Integrable (fun z : ℝ × GKEK.Phase d => κ z.2 * ψ z)
      ((volume.restrict (Set.Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
    apply Integrable.of_bound hsourceMeas.aestronglyMeasurable (k * C)
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |κ z.2| * |ψ z| ≤ k * C := mul_le_mul (hκbound z.2) (hψbound z)
        (abs_nonneg _) hk.le
      _ = k * C := rfl
  have hdtProductInt : Integrable (GKEK.dT ψ)
      ((volume.restrict (Set.Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
    have hcompact : HasCompactSupport (GKEK.dT ψ) := hψ.2.of_isClosed_subset
      (isClosed_tsupport _) (existenceSpecialization_dT_tsupport ψ)
    exact (existenceSpecialization_timePartialContDiff ψ hψ.1).continuous
      |>.integrable_of_hasCompactSupport hcompact
  have hsourceTimeInt := hsourceProductInt.integral_prod_left
  have hdtTimeInt := hdtProductInt.integral_prod_left
  have hsourceNonneg (t : ℝ) : 0 ≤ ∫ x, κ x * ψ (t, x) ∂GKEK.gibbs U ε := by
    apply integral_nonneg
    intro x
    exact mul_nonneg (hκnonneg x) (hψnonneg (t, x))
  have hphase (t : ℝ) :
      ∫ x, (fun _ : GKEK.Phase d => (1 : ℝ)) x *
          (-GKEK.dT ψ (t, x) - GKEK.adjOp U γ ε ψ (t, x) + κ x * ψ (t, x))
          ∂GKEK.gibbs U ε =
        -(∫ x, GKEK.dT ψ (t, x) ∂GKEK.gibbs U ε) +
          ∫ x, κ x * ψ (t, x) ∂GKEK.gibbs U ε := by
    have hsourceSliceInt : Integrable (fun x => κ x * ψ (t, x))
        (GKEK.gibbs U ε) := by
      have hsliceCont : Continuous (fun x : GKEK.Phase d => ψ (t, x)) :=
        hψ.1.continuous.comp (continuous_const.prodMk continuous_id)
      have hmeas : Measurable (fun x : GKEK.Phase d => κ x * ψ (t, x)) :=
        hκMeas.mul hsliceCont.measurable
      apply Integrable.of_bound hmeas.aestronglyMeasurable (k * C)
      filter_upwards [] with x
      change |κ x * ψ (t, x)| ≤ k * C
      rw [abs_mul]
      calc
        |κ x| * |ψ (t, x)| ≤ k * C := mul_le_mul (hκbound x) (hψbound (t, x))
          (abs_nonneg _) hk.le
        _ = k * C := rfl
    calc
      _ = ∫ x, (-GKEK.dT ψ (t, x)) + (-GKEK.adjOp U γ ε ψ (t, x)) +
          κ x * ψ (t, x) ∂GKEK.gibbs U ε := by
            apply integral_congr_ae
            filter_upwards [] with x
            ring
      _ = (∫ x, -GKEK.dT ψ (t, x) ∂GKEK.gibbs U ε) +
          (∫ x, -GKEK.adjOp U γ ε ψ (t, x) ∂GKEK.gibbs U ε) +
          ∫ x, κ x * ψ (t, x) ∂GKEK.gibbs U ε := by
        have hAB := integral_add (hdtInt t).neg (hadjInt t).neg
        have hABC := integral_add ((hdtInt t).neg.add (hadjInt t).neg) hsourceSliceInt
        calc
          ∫ x, ((-GKEK.dT ψ (t, x)) + (-GKEK.adjOp U γ ε ψ (t, x))) +
              κ x * ψ (t, x) ∂GKEK.gibbs U ε =
              (∫ x, -GKEK.dT ψ (t, x) + -GKEK.adjOp U γ ε ψ (t, x)
                ∂GKEK.gibbs U ε) +
              ∫ x, κ x * ψ (t, x) ∂GKEK.gibbs U ε := hABC
          _ = ((∫ x, -GKEK.dT ψ (t, x) ∂GKEK.gibbs U ε) +
                ∫ x, -GKEK.adjOp U γ ε ψ (t, x) ∂GKEK.gibbs U ε) +
                ∫ x, κ x * ψ (t, x) ∂GKEK.gibbs U ε := by
            exact congrArg (fun q : ℝ => q +
              ∫ x, κ x * ψ (t, x) ∂GKEK.gibbs U ε) hAB
          _ = _ := by ring
      _ = _ := by simp [integral_neg, hadjZero t]
  have htimeZero := existenceSpecialization_timeDerivativeProductIntegralZero
    U ε T hε hUlip hConf hT ψ hψ hψD
  calc
    ∫ t in Set.Ioo 0 T, ∫ x,
        (fun _ : GKEK.Phase d => (1 : ℝ)) x *
          (-GKEK.dT ψ (t, x) - GKEK.adjOp U γ ε ψ (t, x) + κ x * ψ (t, x))
        ∂GKEK.gibbs U ε ∂volume =
      ∫ t in Set.Ioo 0 T,
        (-(∫ x, GKEK.dT ψ (t, x) ∂GKEK.gibbs U ε) +
          ∫ x, κ x * ψ (t, x) ∂GKEK.gibbs U ε) ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with t
        exact hphase t
    _ = -(∫ t in Set.Ioo 0 T, ∫ x, GKEK.dT ψ (t, x)
          ∂GKEK.gibbs U ε ∂volume) +
        ∫ t in Set.Ioo 0 T, ∫ x, κ x * ψ (t, x) ∂GKEK.gibbs U ε ∂volume := by
        have hAdd := integral_add hdtTimeInt.neg hsourceTimeInt
        calc
          _ = (∫ t in Set.Ioo 0 T, -(∫ x, GKEK.dT ψ (t, x)
                ∂GKEK.gibbs U ε)) +
              ∫ t in Set.Ioo 0 T, ∫ x, κ x * ψ (t, x)
                ∂GKEK.gibbs U ε ∂volume := hAdd
          _ = _ := by rw [integral_neg]
    _ ≥ 0 := by
      rw [htimeZero]
      simp only [neg_zero, zero_add]
      apply integral_nonneg
      intro t
      exact hsourceNonneg t
    _ = ∫ t in Set.Ioo 0 T, ∫ x,
          (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) (t, x) * ψ (t, x)
          ∂GKEK.gibbs U ε ∂volume := by simp

/-- Proves equation (eq:ek-killed-evolution): every admissible killed Cauchy datum has one fixed
family of frozen penalized solutions. -/
theorem killedEvolution_exists {d : ℕ}
    (hd : 0 < d) (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ : ℝ) (hγ : 0 < γ)
    (lam : ℝ) (hlvl : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B) :
    ∃ w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ,
      ∀ ε > 0, ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k) := by
  have _hlevel : GKEK.IsLevel U qa qb lam := hlvl
  classical
  have hBmeas : MeasurableSet B := existenceSpecialization_terminalMeasurable U lam qb B hB
  have hConf := existenceSpecialization_confinement U hU
  let f : GKEK.Phase d → ℝ := Bᶜ.indicator (fun _ => 1)
  let g : ℝ × GKEK.Phase d → ℝ := fun _ => 0
  let κ (k : ℝ) : GKEK.Phase d → ℝ := fun x => k * B.indicator (fun _ => 1) x
  have hfMeas : Measurable f := by
    dsimp [f]
    exact Measurable.indicator measurable_const hBmeas.compl
  have hgMeas : Measurable g := measurable_const
  have hκMeas (k : ℝ) : Measurable (κ k) := by
    dsimp [κ]
    exact measurable_const.mul (Measurable.indicator measurable_const hBmeas)
  have hData (ε k : ℝ) (hk : 0 < k) :
      ∀ T, 0 < T → GKEK.IsBoundedKineticCauchyData T f g (κ k) := by
    intro T hT
    simpa [f, g, κ] using
      GKEK.Internal.Cauchy.pdeKineticEvolutionKilledData
        (Nat.succ_le_iff.mpr hd) B hBmeas k hk T hT
  have hgBound : GKEK.EssentiallyBoundedOn volume
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) g := by
    change MemLp g ⊤ (volume.restrict
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
    exact MemLp.zero
  have hFamily (ε : ℝ) (hε : 0 < ε) (k : ℝ) (hk : 0 < k) :
      ∃ w : ℝ → GKEK.Phase d → ℝ, GKEK.IsPenalizedSolution U γ ε B k w := by
    let κk := κ k
    have hdatum := hData ε k hk 1 (by norm_num)
    rcases hdatum with ⟨hfBound, _hgBoundStrip, hκBound, hκNonneg⟩
    have hGlobal := GKEK.Internal.Wells.cauchy_existence hd .forward U
      hU.lip hU.nonneg hConf γ ε hγ hε f g κk
      (existenceSpecialization_measurableOnUniv f hfMeas)
      (existenceSpecialization_measurableOnPositiveStrip g hgMeas)
      (existenceSpecialization_measurableOnUniv κk (hκMeas k))
      hfBound hgBound hκBound hκNonneg
    obtain ⟨u, hSol, _hUnique, _hShift⟩ := hGlobal
    have hfNonneg : ∀ x, 0 ≤ f x := by
      intro x
      by_cases hx : x ∈ Bᶜ <;> simp [f, hx]
    have hfOne : ∀ x, f x ≤ 1 := by
      intro x
      by_cases hx : x ∈ Bᶜ <;> simp [f, hx]
    have hOne (T : ℝ) (hT : 0 < T) :
        GKEK.IsKineticCauchySupersolution .forward U γ ε T
          (fun _ => 1) (fun _ => 0) κk (fun _ _ => 1) := by
      convert existenceSpecialization_constantOneSupersolution U γ ε k T
        hγ hε hk hT hU.lip hConf B hBmeas using 1
    have hInit : u 0 =ᵐ[GKEK.gibbs U ε] f := by
      exact (hSol.2.2.2.2.2.2.2 1 (by norm_num)).initial
    have hUpper := existenceSpecialization_upperAEComparison hd U γ ε hγ hε
      hU.lip hU.nonneg hConf f κk u hSol hfOne
      hOne
    have hκFormula : ∀ x, κk x = k * B.indicator (fun _ => 1) x := by
      intro x
      rfl
    obtain ⟨w, hwmeas, hwae, hbounded, hwcontL2, hwzero, hweak,
        hwcontinuous, hbounds, hwnegative⟩ :=
      existenceSpecialization_packageWithoutGradient hd U γ ε k hγ hε
        hU.lip hU.nonneg hConf B f κk hfMeas hfNonneg hfOne hκFormula
        hκBound hκNonneg u hInit hSol hUpper
    obtain ⟨G, hGmeas, hGenergy, hGweak⟩ :=
      existenceSpecialization_globalGradientFields U γ ε hγ hε
        hU.lip hU.nonneg hConf f κk u w hwmeas hwae hSol
    have hInitAE : w 0 =ᵐ[GKEK.gibbs U ε] (Bᶜ).indicator (fun _ => 1) := by
      filter_upwards [] with x
      simpa [f] using hwzero x
    have hPenalized : GKEK.IsPenalizedSolution U γ ε B k w := by
      refine ⟨hwmeas, hbounded, hwcontL2, hInitAE,
        ⟨G, hGmeas, hGenergy, hGweak⟩, hweak, hwcontinuous⟩
    exact ⟨w, hPenalized⟩
  refine ⟨fun ε k => if hε : 0 < ε then if hk : 0 < k then
      Classical.choose (hFamily ε hε k hk)
    else (fun _ _ => 0) else (fun _ _ => 0), ?_⟩
  intro ε hε k hk
  simp only [dite_eq_left hε, dite_eq_left hk]
  exact Classical.choose_spec (hFamily ε hε k hk)


end GKEK.Internal.Assembly

end
