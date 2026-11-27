/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.ItemCauchyExistenceGlobalEvolution
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionKilledData
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionPositiveTimeHolder
import GeometricKineticEK.Helper.Assembly.EncAePartialDerivatives
import GeometricKineticEK.Helper.Assembly.EncExistenceSpecialization.KilledUpperAeOfCauchyStrip
import GeometricKineticEK.Helper.Assembly.EncExistenceSpecialization.MomentumEnergyIccOfMemLpIoo
import GeometricKineticEK.Helper.Assembly.EncExistenceSpecialization.WholeLineMomentumIbpOfStrip
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-! # Borel killed evolution from the global Cauchy problem -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Distributions Laplacian

namespace GKEK.Internal.Assembly

private instance instAssemblyExistenceSpecializationGibbsSFinite {d : ℕ}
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

private theorem existenceSpecialization_upperAE {d : ℕ}
    (hd : 0 < d) (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (f κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hSol : GKEK.Internal.Wells.kineticCauchySolution .forward U hUlip
      hU0 hConf γ hγ ε hε f (fun _ => 0) κ u)
    (hf : ∀ x, |f x| ≤ 1) :
    ∀ t ≥ 0, u t ≤ᵐ[GKEK.gibbs U ε] (fun _ => 1) := by
  intro t ht
  let T := t + 1
  have hT : 0 < T := by dsimp [T]; linarith
  have hstrip := hSol.2.2.2.2.2.2.2 T hT
  have hbound := GKEK.Internal.Assembly.killed_upper_ae_of_cauchy_strip
    hd U γ ε T hγ hε hUlip hU0 hConf f κ u hf hstrip
  exact hbound t ⟨ht, by dsimp [T]; linarith⟩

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
      exact GKEK.Internal.Assembly.momentum_energy_icc_of_memLp_ioo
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
  exact GKEK.Internal.Assembly.whole_line_momentum_ibp_of_strip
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
    (hInit : ∀ x, u 0 x = f x)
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
      filter_upwards [] with x
      exact (hInit x).symm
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
    (u : ℝ → GKEK.Phase d → ℝ) (hInit : ∀ x, u 0 x = f x)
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

/-- Supporting fixed-parameter Cauchy family for the specialization of the Cauchy lemma to Borel
sets and global time, using the Cauchy existence source and frozen specialization
(`penalized_exists.lean`). It supplies a confined solution with exact indicator trace and uniqueness
at every nonnegative time; `existenceSpecialization` packages its chosen representative into the
frozen global target. -/
theorem existenceSpecializationCauchyFamily {d : ℕ}
    (hd : 0 < d) (U : GKEK.Pos d → ℝ) (γ : ℝ) (hγ : 0 < γ)
    (hUlip : LocallyLipschitz U) (hUnonneg : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (B : Set (GKEK.Phase d)) (hB : MeasurableSet B)
    (ε : ℝ) (hε : 0 < ε) (k : ℝ) (hk : 0 < k) :
    ∃ hConf : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
        ∀ q, c * ‖q‖ ^ 2 - C ≤ U q,
      ∃ u : ℝ → GKEK.Phase d → ℝ,
        GKEK.Internal.Wells.kineticCauchySolution .forward U hUlip hUnonneg
          hConf γ hγ ε hε
          (Bᶜ.indicator (fun _ => 1)) (fun _ => 0)
          (fun x => k * B.indicator (fun _ => 1) x) u ∧
        (∀ x, u 0 x = (Bᶜ).indicator (fun _ => 1) x) ∧
        ∀ v, GKEK.Internal.Wells.kineticCauchySolution .forward U hUlip
          hUnonneg hConf γ hγ ε hε (Bᶜ.indicator (fun _ => 1)) (fun _ => 0)
          (fun x => k * B.indicator (fun _ => 1) x) v →
          ∀ t, 0 ≤ t → u t =ᵐ[GKEK.gibbs U ε] v t := by
  classical
  obtain ⟨c, hc, C, hC⟩ := hUconf
  let C' : ℝ := max C 0
  have hConf : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    refine ⟨c, C', hc, le_max_right _ _, ?_⟩
    intro q
    dsimp [C']
    have hCle : C ≤ max C 0 := le_max_left _ _
    linarith [hC q]
  let f : GKEK.Phase d → ℝ := Bᶜ.indicator (fun _ => 1)
  let g : ℝ × GKEK.Phase d → ℝ := fun _ => 0
  let κ : GKEK.Phase d → ℝ := fun x => k * B.indicator (fun _ => 1) x
  have hfMeas : Measurable f := by
    dsimp [f]
    exact Measurable.indicator measurable_const hB.compl
  have hgMeas : Measurable g := measurable_const
  have hκMeas : Measurable κ := by
    dsimp [κ]
    exact measurable_const.mul (Measurable.indicator measurable_const hB)
  have hData := GKEK.Internal.Cauchy.pdeKineticEvolutionKilledData
    (Nat.succ_le_iff.mpr hd) B hB k hk (1 : ℝ) (by norm_num)
  rcases hData with ⟨hfBound, hgBound, hκBound, hκNonneg⟩
  have hgBoundAll : GKEK.EssentiallyBoundedOn volume
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) g := by
    change MemLp g ⊤ (volume.restrict
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
    simp [g]
  have hGlobal := GKEK.Internal.Wells.cauchy_global_evolution hd .forward U
    hUlip hUnonneg hConf γ ε hγ hε f g κ
    (existenceSpecialization_measurableOnUniv f hfMeas)
    (existenceSpecialization_measurableOnPositiveStrip g hgMeas)
    (existenceSpecialization_measurableOnUniv κ hκMeas)
    hfBound hgBoundAll hκBound hκNonneg
  rcases hGlobal with ⟨u₀, hsol₀, _hunique⟩
  let u : ℝ → GKEK.Phase d → ℝ := fun t x => if t = 0 then f x else u₀ t x
  have hDiffAE (T : ℝ) (hT : 0 < T) :
      Function.uncurry u =ᵐ[volume.restrict
        (Set.Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))] Function.uncurry u₀ := by
    have htime : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), t ≠ 0 := by
      have hsingle : (volume : Measure ℝ) ({(0 : ℝ)} : Set ℝ) = 0 := by simp
      have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (0 : ℝ) := by
        exact (ae_iff).2 (by simp [hsingle])
      filter_upwards [ae_restrict_of_ae hae] with t ht
      exact ht
    have hprod : ∀ᵐ z ∂((volume.restrict (Set.Icc 0 T)).prod
        (volume : Measure (GKEK.Phase d))), z.1 ≠ 0 := by
      have hs : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
          ∀ᵐ x ∂(volume : Measure (GKEK.Phase d)), (t, x).1 ≠ 0 := by
        filter_upwards [htime] with t ht
        filter_upwards [] with x
        exact ht
      rw [Measure.ae_prod_iff_ae_ae (by measurability)]
      exact hs
    have hEq : Function.uncurry u =ᵐ[((volume.restrict (Set.Icc 0 T)).prod
        (volume : Measure (GKEK.Phase d)))] Function.uncurry u₀ := by
      filter_upwards [hprod] with z hz
      change (if z.1 = 0 then f z.2 else u₀ z.1 z.2) = u₀ z.1 z.2
      simp [hz]
    have hμ :
        (volume.restrict (Set.Icc 0 T)).prod (volume : Measure (GKEK.Phase d)) =
          (volume : Measure (ℝ × GKEK.Phase d)).restrict
            (Set.Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
      have h := Measure.prod_restrict (μ := (volume : Measure ℝ))
        (ν := (volume : Measure (GKEK.Phase d))) (Set.Icc 0 T) Set.univ
      simpa only [Measure.restrict_univ,
        ← Measure.volume_eq_prod ℝ (GKEK.Phase d)] using h
    rw [hμ] at hEq
    simpa using hEq
  have hEqOpen (T : ℝ) (hT : 0 < T) :
      Function.uncurry u =ᵐ[volume.restrict
        (Set.Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))] Function.uncurry u₀ := by
    have hsub : Set.Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)) ⊆
        Set.Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)) := by
      intro z hz
      exact ⟨⟨le_of_lt hz.1.1, hz.1.2.le⟩, trivial⟩
    exact (Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono_set volume hsub)).ae_eq (hDiffAE T hT)
  have hEqOpenGibbs (T : ℝ) (hT : 0 < T) :
      Function.uncurry u =ᵐ[((volume.restrict (Set.Ioo 0 T)).prod
        (GKEK.gibbs U ε))] Function.uncurry u₀ := by
    have hProdEq :
        (volume.restrict (Set.Ioo 0 T)).prod (GKEK.gibbs U ε) =
          (volume.prod (GKEK.gibbs U ε)).restrict
            (Set.Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
      have h := Measure.prod_restrict (μ := (volume : Measure ℝ))
        (ν := GKEK.gibbs U ε) (Set.Ioo 0 T) Set.univ
      simpa only [Measure.restrict_univ] using h
    have hEq : Function.uncurry u =ᵐ[(volume.prod (GKEK.gibbs U ε)).restrict
        (Set.Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))] Function.uncurry u₀ := by
      filter_upwards [ae_restrict_mem
        (measurableSet_Ioo.prod MeasurableSet.univ)] with z hz
      have ht0 : z.1 ≠ 0 := ne_of_gt hz.1.1
      change (if z.1 = 0 then f z.2 else u₀ z.1 z.2) = u₀ z.1 z.2
      simp [ht0]
    rw [hProdEq]
    exact hEq
  have hSol : GKEK.Internal.Wells.kineticCauchySolution .forward U hUlip
      hUnonneg hConf γ hγ ε hε f g κ u := by
    rcases hsol₀ with ⟨hfM, hκM, hgM, hfB, hκB, hgB, hκN, hfinite₀⟩
    refine ⟨hfM, hκM, hgM, hfB, hκB, hgB, hκN, ?_⟩
    intro T hT
    have hbase := hfinite₀ T hT
    have hEq := hDiffAE T hT
    have hEqOpen' := hEqOpen T hT
    have hEqOpenGibbs' := hEqOpenGibbs T hT
    rcases hbase with ⟨hdata, hbounded, hinit, hgraph, hslice, hcont, hweak⟩
    rcases hgraph with ⟨G, huMem, hGmem, hGweak⟩
    have hGweak' := existenceSpecialization_weakGradientCongr
      (Set.Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (Function.uncurry u) (Function.uncurry u₀) G hEqOpen' hGweak
    have hgraph' : GKEK.KineticCauchyGraphSpace U ε T u := by
      refine ⟨G, ?_, hGmem, hGweak'⟩
      exact (memLp_congr_ae hEqOpenGibbs').mpr huMem
    have hinitPointAE : u₀ 0 =ᵐ[GKEK.gibbs U ε] f := hinit
    have hfLp : MemLp f 2 (GKEK.gibbs U ε) := by
      have hzeroLp := hslice 0 (by exact ⟨le_rfl, le_of_lt hT⟩)
      exact (memLp_congr_ae hinitPointAE).mp hzeroLp
    refine ⟨hdata, ?_, ?_, hgraph', ?_, ?_, ?_⟩
    · exact (memLp_congr_ae hEq).mpr hbounded
    · simp [u]
    · intro t ht
      by_cases ht0 : t = 0
      · subst t
        simpa [u] using hfLp
      · have hslice := hslice t ht
        simpa [u, ht0] using hslice
    · intro t₀ ht₀
      apply hcont t₀ ht₀ |>.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htimeEq (s : ℝ) :
          u s =ᵐ[GKEK.gibbs U ε] u₀ s := by
        by_cases hs0 : s = 0
        · subst s
          simpa [u] using hinitPointAE.symm
        · simp [u, hs0]
      apply integral_congr_ae
      filter_upwards [htimeEq t, htimeEq t₀] with x htx ht₀x
      rw [htx, ht₀x]
    · intro ψ hψ
      have hleft :
          ∫ t in Set.Ioo 0 T, ∫ x, u t x *
              (-GKEK.dT ψ (t, x) - GKEK.gibbsAdjointTestOperator
                .forward U γ ε ψ (t, x) + κ x * ψ (t, x))
              ∂GKEK.gibbs U ε ∂volume =
            ∫ t in Set.Ioo 0 T, ∫ x, u₀ t x *
              (-GKEK.dT ψ (t, x) - GKEK.gibbsAdjointTestOperator
                .forward U γ ε ψ (t, x) + κ x * ψ (t, x))
              ∂GKEK.gibbs U ε ∂volume := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro t ht
        have ht0 : t ≠ 0 := ne_of_gt ht.1
        simp [u, ht0]
      rw [hleft]
      exact hweak ψ hψ
  refine ⟨hConf, u, hSol, ?_, ?_⟩
  · intro x
    simp [u, f]
  · intro v hv t ht
    by_cases ht0 : t = 0
    · subst t
      rcases hv with ⟨_, _, _, _, _, _, _, hfinite⟩
      have hvInit : v 0 =ᵐ[GKEK.gibbs U ε] f :=
        (hfinite 1 (by norm_num)).initial
      filter_upwards [hvInit] with x hx
      simp [u, hx]
    · have htime : u t = u₀ t := by simp [u, ht0]
      rw [htime]
      exact _hunique v hv t ht


private theorem existenceSpecialization_oneSection {d : ℕ}
    (hd : 0 < d) (U : GKEK.Pos d → ℝ) (γ : ℝ) (hγ : 0 < γ)
    (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (B : Set (GKEK.Phase d)) (hB : MeasurableSet B)
    (ε : ℝ) (hε : 0 < ε) (k : ℝ) (hk : 0 < k) :
    ∃ w : ℝ → GKEK.Phase d → ℝ,
      GKEK.IsPenalizedSolution U γ ε B k w ∧
      (∀ t ≥ 0, ∀ x, 0 ≤ w t x ∧ w t x ≤ 1) ∧
      (∀ x, w 0 x = (Bᶜ).indicator (fun _ => 1) x) ∧
      (∀ t < 0, ∀ x, w t x = 0) := by
  classical
  obtain ⟨hConf, u, hSol, hInit, _hUnique⟩ :=
    existenceSpecializationCauchyFamily hd U γ hγ hUlip hU0 hUconf B hB ε hε k hk
  let f : GKEK.Phase d → ℝ := Bᶜ.indicator (fun _ => 1)
  let κ : GKEK.Phase d → ℝ := fun x => k * B.indicator (fun _ => 1) x
  have hfMeas : Measurable f := by
    dsimp [f]
    exact Measurable.indicator measurable_const hB.compl
  have hfNonneg : ∀ x, 0 ≤ f x := by
    intro x
    by_cases hx : x ∈ Bᶜ <;> simp [f, hx]
  have hfOne : ∀ x, f x ≤ 1 := by
    intro x
    by_cases hx : x ∈ Bᶜ <;> simp [f, hx]
  have hfAbs : ∀ x, |f x| ≤ 1 := by
    intro x
    exact abs_le.mpr ⟨by linarith [hfNonneg x], hfOne x⟩
  have hData := GKEK.Internal.Cauchy.pdeKineticEvolutionKilledData
    (Nat.succ_le_iff.mpr hd) B hB k hk (1 : ℝ) (by norm_num)
  rcases hData with ⟨_hfBound, _hgBound, hκBound₀, hκNonneg₀⟩
  have hκBound : GKEK.EssentiallyBoundedOn volume Set.univ κ := by
    simpa [κ] using hκBound₀
  have hκNonneg : ∀ᵐ x ∂volume, 0 ≤ κ x := by
    simpa [κ] using hκNonneg₀
  have hκ : ∀ x, κ x = k * B.indicator (fun _ => 1) x := by
    intro x
    rfl
  have hInit' : ∀ x, u 0 x = f x := by
    simpa [f] using hInit
  have hUpper := existenceSpecialization_upperAE hd U γ ε hγ hε hUlip hU0
    hConf f κ u hSol hfAbs
  obtain ⟨w, hwmeas, hwae, hbounded, hwcontL2, hwzero, hweak, hwcont,
      hbounds, hwnegative⟩ :=
    existenceSpecialization_packageWithoutGradient hd U γ ε k hγ hε hUlip hU0
      hConf B f κ hfMeas hfNonneg hfOne hκ hκBound hκNonneg u hInit' hSol hUpper
  obtain ⟨G, hGmeas, hGenergy, hGweak⟩ :=
    existenceSpecialization_globalGradientFields U γ ε hγ hε hUlip hU0 hConf
      f κ u w hwmeas hwae hSol
  have hInitAE : w 0 =ᵐ[GKEK.gibbs U ε] (Bᶜ).indicator (fun _ => 1) := by
    filter_upwards [] with x
    simpa [f] using hwzero x
  have hPenalized : GKEK.IsPenalizedSolution U γ ε B k w := by
    refine ⟨hwmeas, hbounded, hwcontL2, hInitAE,
      ⟨G, hGmeas, hGenergy, hGweak⟩, hweak, hwcont⟩
  refine ⟨w, hPenalized, hbounds, ?_, hwnegative⟩
  intro x
  simpa [f] using hwzero x

/-- The Borel, global-time specialization of the Cauchy existence result. One family is selected for
all positive ε and k. -/
theorem existenceSpecialization {d : ℕ} (hd : 0 < d)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (hγ : 0 < γ)
    (hUlip : LocallyLipschitz U) (hUnonneg : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (B : Set (GKEK.Phase d)) (hB : MeasurableSet B) :
    ∃ w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ,
      ∀ ε, 0 < ε → ∀ k, 0 < k →
        GKEK.IsPenalizedSolution U γ ε B k (w ε k) ∧
        (∀ t ≥ 0, ∀ x, 0 ≤ w ε k t x ∧ w ε k t x ≤ 1) ∧
        (∀ x, w ε k 0 x = (Bᶜ).indicator (fun _ => 1) x) ∧
        (∀ t < 0, ∀ x, w ε k t x = 0) := by
  classical
  refine ⟨fun ε k => if hε : 0 < ε then if hk : 0 < k then
      Classical.choose (existenceSpecialization_oneSection hd U γ hγ hUlip
        hUnonneg hUconf B hB ε hε k hk)
    else (fun _ _ => 0) else (fun _ _ => 0), ?_⟩
  intro ε hε k hk
  simp only [dite_eq_left hε, dite_eq_left hk]
  exact Classical.choose_spec (existenceSpecialization_oneSection hd U γ hγ hUlip
    hUnonneg hUconf B hB ε hε k hk)

end GKEK.Internal.Assembly

end
