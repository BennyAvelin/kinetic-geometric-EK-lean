/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation
import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceCommutator
import GeometricKineticEK.Helper.Cauchy.CaEqPdeK1CoreEnergyWeightedIbp
import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionStationaryLocalGradient.CutoffGradientBound
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionStationaryLocalGradient.PhaseMollifyLocalL2
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionStationaryLocalGradient.LocalWeakGradientLimit
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionStationaryLocalGradient.MomentumSobolevBallGluing

/-!
# Local momentum energy for stationary solutions
-/

@[expose] public section

open MeasureTheory Set
open Filter Topology
open scoped ENNReal Convolution ContDiff

namespace GKEK.Internal.Cauchy

/-- The stationary local gradient step in the proof of Lemma (ca:lem:pde-kinetic-evolution): global
essential boundedness gives the local `L²` inputs for the stationary mollification argument. -/
theorem pdeKineticEvolutionStationaryLocalGradient_localL2 {d : ℕ}
    (w r : Phase d → ℝ)
    (hbounded : EssentiallyBoundedOn volume Set.univ w ∧
      EssentiallyBoundedOn volume Set.univ r) :
    LocallyMemLpOn volume Set.univ w ∧ LocallyMemLpOn volume Set.univ r := by
  constructor
  · intro K hK _hKsub
    have hw : MemLp w (⊤ : ℝ≥0∞) volume := by
      simpa [EssentiallyBoundedOn] using hbounded.1
    let instCauchyStationaryLocalGradientWCompactFinite :
        IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa using hK.measure_lt_top⟩
    have hwK : MemLp w (⊤ : ℝ≥0∞) (volume.restrict K) :=
      hw.mono_measure Measure.restrict_le_self
    exact hwK.mono_exponent (by norm_num)
  · intro K hK _hKsub
    have hr : MemLp r (⊤ : ℝ≥0∞) volume := by
      simpa [EssentiallyBoundedOn] using hbounded.2
    let instCauchyStationaryLocalGradientRCompactFinite :
        IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa using hK.measure_lt_top⟩
    have hrK : MemLp r (⊤ : ℝ≥0∞) (volume.restrict K) :=
      hr.mono_measure Measure.restrict_le_self
    exact hrK.mono_exponent (by norm_num)

private theorem stationaryLocalGradient_constantSpacetimeLocallyMemLp {d : ℕ}
    (w : Phase d → ℝ) (hw : LocallyMemLpOn volume Set.univ w) :
    LocallyMemLpOn (volume.prod volume) Set.univ
      (fun z : ℝ × Phase d => w z.2) := by
  intro K hK hKsub
  let Kt : Set ℝ := Prod.fst '' K
  let Kx : Set (Phase d) := Prod.snd '' K
  have hKt : IsCompact Kt := hK.image continuous_fst
  have hKx : IsCompact Kx := hK.image continuous_snd
  have hW : MemLp w (2 : ℝ≥0∞) (volume.restrict Kx) :=
    hw Kx hKx (Set.subset_univ Kx)
  let instCauchyStationaryLocalGradientTimeFinite :
      IsFiniteMeasure (volume.restrict Kt) :=
    ⟨by simpa using hKt.measure_lt_top⟩
  have hProduct : MemLp (fun z : ℝ × Phase d => w z.2) (2 : ℝ≥0∞)
      ((volume.restrict Kt).prod (volume.restrict Kx)) :=
    hW.comp_snd (volume.restrict Kt)
  have hKrect : K ⊆ Kt ×ˢ Kx := by
    rintro z hz
    exact ⟨⟨z, hz, rfl⟩, ⟨z, hz, rfl⟩⟩
  have hrect : (volume.restrict Kt).prod (volume.restrict Kx) =
      (volume.prod volume).restrict (Kt ×ˢ Kx) := by
    rw [← Measure.prod_restrict]
  have hmeasure : (volume.prod volume).restrict K ≤
      (volume.restrict Kt).prod (volume.restrict Kx) := by
    calc
      (volume.prod volume).restrict K ≤
          (volume.prod volume).restrict (Kt ×ˢ Kx) :=
        Measure.restrict_mono_set (μ := volume.prod volume) hKrect
      _ = (volume.restrict Kt).prod (volume.restrict Kx) := hrect.symm
  exact hProduct.mono_measure hmeasure

private theorem stationaryLocalGradient_forceErrorsOnCompact {d : ℕ}
    (U : Pos d → ℝ) (γ : ℝ) (hγ : 0 < γ) (hLip : LocallyLipschitz U)
    (w : Phase d → ℝ)
    (hw : LocallyMemLpOn volume Set.univ w)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K) :
    ∀ η : ℝ≥0∞, 0 < η → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : {δ : ℝ // 0 < δ}, δ.1 < δ₀ →
        eLpNorm (fun z => commutator (fun y : ℝ × Phase d => w y.2)
          .forward γ φ δ z.1 z.2) 2 (volume.restrict K) < η ∧
        eLpNorm (fun z => forceCommutator U φ δ
          (fun y : ℝ × Phase d => w y.2) z.1 z.2) 2
            (volume.restrict K) < η := by
  intro η hη
  let Ω : Set (ℝ × Phase d) := Set.univ
  let W : ℝ × Phase d → ℝ := fun z => w z.2
  have hWLoc : LocallyMemLpOn (volume.prod volume) Ω W := by
    simpa [Ω, W] using
      stationaryLocalGradient_constantSpacetimeLocallyMemLp w hw
  have hUloc : LocallyLipschitzOn (GKEK.projQ (Prod.snd '' Ω)) U := by
    apply hLip.locallyLipschitzOn.mono
    exact Set.subset_univ _
  obtain ⟨δ₀, hδ₀, hsmall⟩ :=
    GKEK.Internal.Cauchy.kineticForceCommutatorOn U φ hφ .forward γ hγ
      Ω isOpen_univ hUloc W hWLoc K hK (Set.subset_univ K) η hη
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ hδ
  obtain ⟨_hcollar, hcomm, hforce⟩ := hsmall δ hδ
  simpa [W] using And.intro hcomm hforce

private theorem stationaryLocalGradient_eLpNormTimeLift {d : ℕ}
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (J : Set ℝ) (K : Set (Phase d))
    (hJmass : (volume.restrict J) Set.univ = 1)
    (f : Phase d → β) (hf : AEStronglyMeasurable f (volume.restrict K)) :
    eLpNorm (fun z : ℝ × Phase d => f z.2) 2
        ((volume.restrict J).prod (volume.restrict K)) =
      eLpNorm f 2 (volume.restrict K) := by
  have hprod : AEStronglyMeasurable (fun z : ℝ × Phase d => f z.2)
      ((volume.restrict J).prod (volume.restrict K)) := hf.comp_snd
  have hlin : (∫⁻ z : ℝ × Phase d, ‖f z.2‖ₑ ^ (2 : ℝ) ∂
      (volume.restrict J).prod (volume.restrict K)) =
      (volume.restrict J) Set.univ *
        ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂(volume.restrict K) := by
    simpa using (lintegral_prod_mul (μ := volume.restrict J)
      (ν := volume.restrict K) (f := fun _ : ℝ => (1 : ℝ≥0∞))
      (g := fun x : Phase d => ‖f x‖ₑ ^ (2 : ℝ)) aemeasurable_const
      (hf.eNorm.pow_const (2 : ℝ)))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hprod,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hf]
  simp only [ENNReal.toReal_ofNat]
  rw [hlin, hJmass]
  norm_num

private theorem stationaryLocalGradient_phaseForceErrorsOnCompact {d : ℕ}
    (U : Pos d → ℝ) (γ : ℝ) (hγ : 0 < γ) (hLip : LocallyLipschitz U)
    (w : Phase d → ℝ)
    (hw : LocallyMemLpOn volume Set.univ w)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (K : Set (Phase d)) (hK : IsCompact K) :
    ∀ η : ℝ≥0∞, 0 < η → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : {δ : ℝ // 0 < δ}, δ.1 < δ₀ →
        eLpNorm (fun x => commutator (fun y : ℝ × Phase d => w y.2)
          .forward γ φ δ 0 x) 2 (volume.restrict K) < η ∧
        eLpNorm (fun x => forceCommutator U φ δ
          (fun y : ℝ × Phase d => w y.2) 0 x) 2 (volume.restrict K) < η := by
  intro η hη
  let η' : ℝ≥0∞ := min η 1
  have hη' : 0 < η' := lt_min hη (by norm_num)
  let J : Set ℝ := Set.Icc (0 : ℝ) 1
  let Kst : Set (ℝ × Phase d) := J ×ˢ K
  let wst : ℝ × Phase d → ℝ := fun z => w z.2
  have hJcompact : IsCompact J := isCompact_Icc
  have hJmass : (volume.restrict J) Set.univ = 1 := by simp [J]
  have hJne : (volume.restrict J) ≠ 0 := by
    intro hzero
    have : (volume.restrict J) Set.univ = 0 := by rw [hzero]; simp
    rw [hJmass] at this
    norm_num at this
  have hKst : IsCompact Kst := hJcompact.prod hK
  have hrestrict : (volume.restrict J).prod (volume.restrict K) =
      (volume : Measure (ℝ × Phase d)).restrict Kst := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ (Phase d)]
  obtain ⟨δ₀, hδ₀, hsmall⟩ :=
    stationaryLocalGradient_forceErrorsOnCompact U γ hγ hLip w hw φ hφ
      Kst hKst η' hη'
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ hδ
  obtain ⟨hcommSt, hforceSt⟩ := hsmall δ hδ
  let fcomm : Phase d → ℝ := fun x =>
    commutator wst .forward γ φ δ 0 x
  let fforce : Phase d → Pos d := fun x =>
    forceCommutator U φ δ wst 0 x
  let fstcomm : ℝ × Phase d → ℝ := fun z =>
    commutator wst .forward γ φ δ z.1 z.2
  let fstforce : ℝ × Phase d → Pos d := fun z =>
    forceCommutator U φ δ wst z.1 z.2
  have hcommBound : eLpNorm fstcomm 2
      ((volume.restrict J).prod (volume.restrict K)) < η' := by
    rw [← hrestrict] at hcommSt
    simpa [fstcomm, wst, commutator] using hcommSt
  have hforceBound : eLpNorm fstforce 2
      ((volume.restrict J).prod (volume.restrict K)) < η' := by
    rw [← hrestrict] at hforceSt
    simpa [fstforce, wst, forceCommutator, spacetimePhaseMollify,
      phaseMollify] using hforceSt
  have hηtop : η' < (∞ : ℝ≥0∞) :=
    lt_of_le_of_lt (min_le_right η 1) (by simp)
  have hcommStAEStrong : AEStronglyMeasurable fstcomm
      ((volume.restrict J).prod (volume.restrict K)) :=
    aestronglyMeasurable_of_eLpNorm_ne_top (ne_of_lt (lt_trans hcommBound hηtop))
  have hforceStAEStrong : AEStronglyMeasurable fstforce
      ((volume.restrict J).prod (volume.restrict K)) :=
    aestronglyMeasurable_of_eLpNorm_ne_top (ne_of_lt (lt_trans hforceBound hηtop))
  have hcommAEStrong : AEStronglyMeasurable fcomm (volume.restrict K) := by
    apply (AEStronglyMeasurable.comp_snd_iff
      (μ := volume.restrict J) (ν := volume.restrict K) hJne).mp
    simpa [fstcomm, fcomm, wst, commutator] using hcommStAEStrong
  have hforceAEStrong : AEStronglyMeasurable fforce (volume.restrict K) := by
    apply (AEStronglyMeasurable.comp_snd_iff
      (μ := volume.restrict J) (ν := volume.restrict K) hJne).mp
    simpa [fstforce, fforce, wst, forceCommutator, spacetimePhaseMollify,
      phaseMollify] using hforceStAEStrong
  have hcommNorm := stationaryLocalGradient_eLpNormTimeLift J K hJmass
    fcomm hcommAEStrong
  have hforceNorm := stationaryLocalGradient_eLpNormTimeLift J K hJmass
    fforce hforceAEStrong
  constructor
  · rw [← hcommNorm]
    exact lt_of_lt_of_le hcommBound (min_le_left η 1)
  · rw [← hforceNorm]
    exact lt_of_lt_of_le hforceBound (min_le_left η 1)

private theorem stationaryLocalGradient_mollifiedEquation {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (w r : Phase d → ℝ)
    (hw : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε w r)
    (hbounded : EssentiallyBoundedOn volume Set.univ w ∧
      EssentiallyBoundedOn volume Set.univ r)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (a : Phase d → ℝ)
    (ha : GKEK.IsPhaseTest a)
    (haδ : tsupport a ⊆ phaseδInterior Set.univ δ.1) :
    GKEK.OrdinaryPhaseTestPairing .forward (phaseδInterior Set.univ δ.1)
        U γ ε (phaseMollify φ δ w) a =
      (∫ y in Set.univ, r y *
        (∫ x, a x * phaseMollifier φ δ (x-y) ∂volume) ∂volume) -
        (∫ x, a x * commutator (fun z : ℝ × Phase d => w z.2)
          .forward γ φ δ 0 x ∂volume) -
        ∫ x, inner ℝ (forceCommutator U φ δ
          (fun z : ℝ × Phase d => w z.2) 0 x)
          (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume := by
  have hUloc : LocallyLipschitzOn (GKEK.projQ Set.univ) U := by
    simpa [GKEK.projQ] using hLip.locallyLipschitzOn
  have hwLoc :=
    (pdeKineticEvolutionStationaryLocalGradient_localL2 w r hbounded).1
  have hMollified := GKEK.Internal.Cauchy.kineticMollifiedEquation
    U γ ε hγ hε .forward φ hφ δ
  simpa using hMollified.2.2.2.1 Set.univ isOpen_univ hUloc w r hwLoc
    hw.2.2.1 hw δ a ha haδ

private theorem stationaryLocalGradient_mollify_smooth {d : ℕ}
    (w : Phase d → ℝ) (hLoc : LocallyMemLpOn volume Set.univ w)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) :
    ContDiff ℝ ∞ (phaseMollify φ δ w) := by
  have hwLoc : LocallyIntegrableOn w Set.univ volume :=
    locallyIntegrableOn_of_locallyMemLpOn volume Set.univ isOpen_univ w hLoc
  have hwLI : LocallyIntegrable w volume := locallyIntegrableOn_univ.mp hwLoc
  have hkernel := phaseMollifier_isPhaseTest_and_support φ hφ δ
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hconv : phaseMollify φ δ w = w ⋆[L, volume] phaseMollifier φ δ := by
    funext x
    rfl
  rw [hconv]
  exact hkernel.1.2.contDiff_convolution_right L hwLI hkernel.1.1

private theorem stationaryLocalGradient_mollifiedGeneratorPairing {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (w r : Phase d → ℝ)
    (hw : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε w r)
    (hbounded : EssentiallyBoundedOn volume Set.univ w ∧
      EssentiallyBoundedOn volume Set.univ r)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (a : Phase d → ℝ) (ha : GKEK.IsPhaseTest a) :
    ∫ x, a x * (-GKEK.generator U γ ε
      (fun z => phaseMollify φ δ w z.2) (0, x)) ∂volume =
        (∫ y in Set.univ, r y * phaseMollify φ δ a y ∂volume) -
          ∫ x, a x * commutator (fun z : ℝ × Phase d => w z.2)
            .forward γ φ δ 0 x ∂volume -
          ∫ x, inner ℝ (forceCommutator U φ δ
            (fun z : ℝ × Phase d => w z.2) 0 x)
            (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume := by
  let D : Set (Phase d) := phaseδInterior (Set.univ : Set (Phase d)) δ.1
  have hD : phaseδInterior (Set.univ : Set (Phase d)) δ.1 = Set.univ := by
    ext x
    simp [phaseδInterior]
  have haD : tsupport a ⊆ D := by
    change tsupport a ⊆ phaseδInterior (Set.univ : Set (Phase d)) δ.1
    rw [hD]
    exact Set.subset_univ _
  have hMollified := stationaryLocalGradient_mollifiedEquation U γ ε hγ hε
    hLip w r hw hbounded φ hφ δ a ha haD
  rw [hD] at hMollified
  have hUloc : LocallyLipschitzOn (GKEK.projQ Set.univ) U := by
    simpa [GKEK.projQ] using hLip.locallyLipschitzOn
  have hbSmooth : ContDiffOn ℝ ∞ (phaseMollify φ δ w) Set.univ := by
    exact (stationaryLocalGradient_mollify_smooth w
      ((pdeKineticEvolutionStationaryLocalGradient_localL2 w r hbounded).1)
      φ hφ δ).contDiffOn
  have hPairing := GKEK.Internal.Cauchy.phaseLebesgueAdjoint_pairing_of_contDiffOn
    U γ ε hγ hε .forward Set.univ isOpen_univ hUloc
    (phaseMollify φ δ w) hbSmooth a ha (by intro x hx; trivial)
  have hneg : (fun x => a x * (-GKEK.generator U γ ε
      (fun z => phaseMollify φ δ w z.2) (0,x))) =
      fun x => -(a x * GKEK.generator U γ ε
        (fun z => phaseMollify φ δ w z.2) (0,x)) := by
    funext x
    ring
  rw [hneg, integral_neg]
  have hsource : (∫ y in Set.univ, r y *
        (∫ x, a x * phaseMollifier φ δ (x-y) ∂volume) ∂volume) =
      ∫ y in Set.univ, r y * phaseMollify φ δ a y ∂volume := by
    apply setIntegral_congr_ae (by simp)
    filter_upwards with y hy
    rw [← kineticMollifiedEquation_phaseConvolution_even φ a hφ δ y]
  calc
    -(∫ x, a x * GKEK.generator U γ ε
        (fun z => phaseMollify φ δ w z.2) (0,x) ∂volume) =
      GKEK.OrdinaryPhaseTestPairing .forward Set.univ U γ ε
        (phaseMollify φ δ w) a := hPairing.symm
    _ = ((∫ y in Set.univ, r y *
        (∫ x, a x * phaseMollifier φ δ (x-y) ∂volume) ∂volume) -
        ∫ x, a x * commutator (fun z : ℝ × Phase d => w z.2)
          .forward γ φ δ 0 x ∂volume) -
        ∫ x, inner ℝ (forceCommutator U φ δ
          (fun z : ℝ × Phase d => w z.2) 0 x)
          (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume := hMollified
    _ = _ := by rw [hsource]

private theorem stationaryLocalGradient_gradP_eq_momentumProjection {d : ℕ}
    (f : Phase d → ℝ) (hf : ContDiff ℝ 1 f) (x : Phase d) :
    GKEK.gradP (fun z => f z.2) (0, x) = Phase.p (gradient f x) := by
  ext i
  have hsplit := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
    f hf x 0 (EuclideanSpace.single i 1)
  have hfd : fderiv ℝ f x (Phase.mk 0 (EuclideanSpace.single i 1)) =
      inner ℝ (EuclideanSpace.single i 1)
        (GKEK.gradP (fun z => f z.2) (0, x)) := by
    simpa using hsplit
  calc
    (GKEK.gradP (fun z => f z.2) (0, x)) i =
        inner ℝ (EuclideanSpace.single i 1)
          (GKEK.gradP (fun z => f z.2) (0, x)) := by
            rw [EuclideanSpace.inner_single_left]
            simp
    _ = fderiv ℝ f x (Phase.mk 0 (EuclideanSpace.single i 1)) := hfd.symm
    _ = inner ℝ (Phase.mk 0 (EuclideanSpace.single i 1)) (gradient f x) := by
          rw [real_inner_comm]
          exact inner_gradient_left.symm
    _ = inner ℝ (EuclideanSpace.single i 1) (Phase.p (gradient f x)) := by
          change inner ℝ (WithLp.toLp 2 (0, EuclideanSpace.single i 1))
            (gradient f x) = _
          rw [WithLp.prod_inner_apply]
          simp [Phase.p]
    _ = (Phase.p (gradient f x)) i := by
          rw [EuclideanSpace.inner_single_left]
          simp

private theorem stationaryLocalGradient_mollifiedGradContinuous {d : ℕ}
    (w : Phase d → ℝ) (hLoc : LocallyMemLpOn volume Set.univ w)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) :
    Continuous (fun x => GKEK.gradP
      (fun z => phaseMollify φ δ w z.2) (0, x)) := by
  let f : Phase d → ℝ := phaseMollify φ δ w
  have hf : ContDiff ℝ 1 f := by
    exact (stationaryLocalGradient_mollify_smooth w hLoc φ hφ δ).of_le (by norm_num)
  have hgradient : Continuous (gradient f) := by
    change Continuous ((InnerProductSpace.toDual ℝ (Phase d)).symm ∘ fderiv ℝ f)
    exact (InnerProductSpace.toDual ℝ (Phase d)).symm.continuous.comp
      (hf.continuous_fderiv (by norm_num))
  have hp : Continuous (Phase.p : Phase d → Pos d) := by
    change Continuous ((Prod.snd : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
    exact continuous_snd.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
  have heq : (fun x => GKEK.gradP (fun z => f z.2) (0, x)) =
      fun x => Phase.p (gradient f x) := by
    funext x
    exact stationaryLocalGradient_gradP_eq_momentumProjection f hf x
  rw [show (fun x => GKEK.gradP
      (fun z => phaseMollify φ δ w z.2) (0, x)) =
      (fun x => GKEK.gradP (fun z => f z.2) (0, x)) by rfl, heq]
  exact hp.comp hgradient

private theorem stationaryLocalGradient_mollifiedGradLocallyMemLp {d : ℕ}
    (w : Phase d → ℝ) (hLoc : LocallyMemLpOn volume Set.univ w)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) :
    LocallyMemLpOn volume Set.univ
      (fun x => GKEK.gradP (fun z => phaseMollify φ δ w z.2) (0, x)) := by
  intro K hK hKsub
  let g : Phase d → Pos d := fun x =>
    GKEK.gradP (fun z => phaseMollify φ δ w z.2) (0, x)
  have hg : Continuous g := stationaryLocalGradient_mollifiedGradContinuous
    w hLoc φ hφ δ
  obtain ⟨C, hC⟩ := hK.bddAbove_image (f := fun x => ‖g x‖) hg.continuousOn.norm
  let instCauchyStationaryLocalGradientMollifiedCompactFinite :
      IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  have hbound : ∀ᵐ x ∂(volume.restrict K), ‖g x‖ ≤ C := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hC ⟨x, hx, rfl⟩
  exact MemLp.of_bound (hg.aestronglyMeasurable.restrict) C hbound

private theorem stationaryLocalGradient_continuousLocallyMemLp {d : ℕ}
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (f : Phase d → β) (hf : Continuous f) :
    LocallyMemLpOn volume Set.univ f := by
  intro K hK hKsub
  obtain ⟨C, hC⟩ := hK.bddAbove_image (f := fun x => ‖f x‖) hf.continuousOn.norm
  let instCauchyStationaryLocalGradientContinuousCompactFinite :
      IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  have hbound : ∀ᵐ x ∂(volume.restrict K), ‖f x‖ ≤ C := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hC ⟨x, hx, rfl⟩
  exact MemLp.of_bound (hf.aestronglyMeasurable.restrict) C hbound

private theorem stationaryLocalGradient_phasePartial_eq_fullFDeriv {d : ℕ}
    (f : Phase d → ℝ) (hf : ContDiff ℝ 1 f) (i : Fin d) (x : Phase d) :
    GKEK.phaseMomentumPartial f i x =
      fderiv ℝ f x (Phase.mk 0 (EuclideanSpace.single i 1)) := by
  have hsplit := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
    f hf x 0 (EuclideanSpace.single i 1)
  have hcoord : GKEK.phaseMomentumPartial f i x =
      (GKEK.gradP (fun z => f z.2) (0, x)) i := by
    change fderiv ℝ (fun p : Pos d => f (Phase.mk x.q p)) x.p
        (EuclideanSpace.single i 1) =
      (gradient (fun p : Pos d => f (Phase.mk x.q p)) x.p) i
    have hinner : inner ℝ (EuclideanSpace.single i 1)
        (gradient (fun p : Pos d => f (Phase.mk x.q p)) x.p) =
        fderiv ℝ (fun p : Pos d => f (Phase.mk x.q p)) x.p
          (EuclideanSpace.single i 1) := by
      rw [real_inner_comm]
      exact inner_gradient_left
    calc
      fderiv ℝ (fun p : Pos d => f (Phase.mk x.q p)) x.p
          (EuclideanSpace.single i 1) =
          inner ℝ (EuclideanSpace.single i 1)
            (gradient (fun p : Pos d => f (Phase.mk x.q p)) x.p) := hinner.symm
      _ = (gradient (fun p : Pos d => f (Phase.mk x.q p)) x.p) i := by
        rw [EuclideanSpace.inner_single_left]
        simp
  calc
    GKEK.phaseMomentumPartial f i x =
        (GKEK.gradP (fun z => f z.2) (0, x)) i := hcoord
    _ = inner ℝ (EuclideanSpace.single i 1)
        (GKEK.gradP (fun z => f z.2) (0, x)) := by
          rw [EuclideanSpace.inner_single_left]
          simp
    _ = fderiv ℝ f x (Phase.mk 0 (EuclideanSpace.single i 1)) := by
          have hsplit' := hsplit
          simp only [inner_zero_left, zero_add] at hsplit'
          exact hsplit'.symm

private theorem stationaryLocalGradient_smoothWeakGradient {d : ℕ}
    (f : Phase d → ℝ) (hf : ContDiff ℝ ∞ f)
    (hLocF : LocallyMemLpOn volume Set.univ f)
    (hLocG : LocallyMemLpOn volume Set.univ
      (fun x => GKEK.gradP (fun z => f z.2) (0, x))) :
    GKEK.HasWeakMomentumGradientOn Set.univ f
      (fun x => GKEK.gradP (fun z => f z.2) (0, x)) := by
  refine ⟨isOpen_univ, ?_, hLocF, hLocG, ?_⟩
  · have hgradient : Continuous (gradient f) := by
      change Continuous ((InnerProductSpace.toDual ℝ (Phase d)).symm ∘ fderiv ℝ f)
      exact (InnerProductSpace.toDual ℝ (Phase d)).symm.continuous.comp
        (hf.continuous_fderiv (by simp))
    have hp : Continuous (Phase.p : Phase d → Pos d) := by
      change Continuous ((Prod.snd : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
      exact continuous_snd.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
    have heq : (fun x => GKEK.gradP (fun z => f z.2) (0, x)) =
        fun x => Phase.p (gradient f x) := by
      funext x
      exact stationaryLocalGradient_gradP_eq_momentumProjection f
        (hf.of_le (by norm_num)) x
    rw [heq]
    exact (hp.comp hgradient).aestronglyMeasurable
  · intro φ hφ hφD i
    have hv : ContDiff ℝ 1 φ := hφ.1.of_le (by norm_num)
    let v : Phase d := Phase.mk 0 (EuclideanSpace.single i 1)
    have hderivf : Continuous (fun x => fderiv ℝ f x v) :=
      (hf.continuous_fderiv (by simp)).clm_apply continuous_const
    have hderivφ : Continuous (fun x => fderiv ℝ φ x v) :=
      (hv.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hfφ : Integrable (fun x => f x * φ x) volume :=
      (hf.continuous.mul hφ.1.continuous).integrable_of_hasCompactSupport
        hφ.2.mul_left
    have hf'φ' : Integrable (fun x => fderiv ℝ f x v * φ x) volume :=
      (hderivf.mul hφ.1.continuous).integrable_of_hasCompactSupport
        hφ.2.mul_left
    have hfφ' : Integrable (fun x => f x * fderiv ℝ φ x v) volume :=
      (hf.continuous.mul hderivφ).integrable_of_hasCompactSupport
        (hφ.2.fderiv_apply (𝕜 := ℝ) v).mul_left
    have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := f) (g := φ) (v := v) hf'φ' hfφ' hfφ
      (fun x hx => hf.differentiable (by simp) x)
      (fun x hx => hφ.1.differentiable (by norm_num) x)
    have hpartial (x : Phase d) : GKEK.phaseMomentumPartial φ i x =
        fderiv ℝ φ x v :=
      stationaryLocalGradient_phasePartial_eq_fullFDeriv φ hv i x
    have hgradPartial (x : Phase d) :
        (GKEK.gradP (fun z => f z.2) (0, x)) i =
          GKEK.phaseMomentumPartial f i x := by
      have hgrad := stationaryLocalGradient_gradP_eq_momentumProjection f
        (hf.of_le (by norm_num)) x
      rw [hgrad]
      have hsplit := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
        f (hf.of_le (by norm_num)) x 0 (EuclideanSpace.single i 1)
      have hsplit' := hsplit
      simp only [inner_zero_left, zero_add] at hsplit'
      have hgradF :
          (GKEK.gradP (fun z => f z.2) (0, x)) i =
            fderiv ℝ f x (Phase.mk 0 (EuclideanSpace.single i 1)) := by
        calc
          (GKEK.gradP (fun z => f z.2) (0, x)) i =
              inner ℝ (EuclideanSpace.single i 1)
                (GKEK.gradP (fun z => f z.2) (0, x)) := by
                  rw [EuclideanSpace.inner_single_left]
                  simp
          _ = fderiv ℝ f x (Phase.mk 0 (EuclideanSpace.single i 1)) := hsplit'.symm
      have hpartialF := stationaryLocalGradient_phasePartial_eq_fullFDeriv f
        (hf.of_le (by norm_num)) i x
      calc
        (Phase.p (gradient f x)) i =
            (GKEK.gradP (fun z => f z.2) (0, x)) i :=
              congrArg (fun G : Pos d => G i) hgrad.symm
        _ = GKEK.phaseMomentumPartial f i x := hgradF.trans hpartialF.symm
    have hgradDir (x : Phase d) :
        (GKEK.gradP (fun z => f z.2) (0, x)) i = fderiv ℝ f x v := by
      exact (hgradPartial x).trans
        (stationaryLocalGradient_phasePartial_eq_fullFDeriv f
          (hf.of_le (by norm_num)) i x)
    simp only [setIntegral_univ]
    have hLhs : (∫ x, f x * GKEK.phaseMomentumPartial φ i x ∂volume) =
        ∫ x, f x * fderiv ℝ φ x v ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [hpartial]
    have hRhs : (∫ x, (GKEK.gradP (fun z => f z.2) (0, x)) i * φ x ∂volume) =
        ∫ x, fderiv ℝ f x v * φ x ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [hgradDir]
    rw [hLhs, hRhs]
    exact hparts

private theorem stationaryLocalGradient_mollifiedWeakGradient {d : ℕ}
    (w : Phase d → ℝ) (hLoc : LocallyMemLpOn volume Set.univ w)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) :
    GKEK.HasWeakMomentumGradientOn Set.univ (phaseMollify φ δ w)
      (fun x => GKEK.gradP (fun z => phaseMollify φ δ w z.2) (0, x)) := by
  have hSmooth := stationaryLocalGradient_mollify_smooth w hLoc φ hφ δ
  have hLocF : LocallyMemLpOn volume Set.univ (phaseMollify φ δ w) :=
    stationaryLocalGradient_continuousLocallyMemLp (phaseMollify φ δ w)
      hSmooth.continuous
  have hLocG := stationaryLocalGradient_mollifiedGradLocallyMemLp w hLoc φ hφ δ
  exact stationaryLocalGradient_smoothWeakGradient (phaseMollify φ δ w)
    hSmooth hLocF hLocG

private theorem stationaryLocalGradient_gibbsDensityContinuous {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U) :
    Continuous (GKEK.gibbsDensity U ε) := by
  have hU : Continuous U := hLip.continuous
  have hUq : Continuous (fun x : Phase d => U x.q) :=
    hU.comp (WithLp.continuous_fst 2 (Pos d) (Pos d))
  have hp : Continuous (fun x : Phase d => ‖x.p‖) :=
    continuous_norm.comp (WithLp.continuous_snd 2 (Pos d) (Pos d))
  have hkin : Continuous (fun x : Phase d => ‖x.p‖ ^ 2 / 2) :=
    ((continuous_pow 2).comp hp).div_const 2
  have hham : Continuous (fun x : Phase d => U x.q + ‖x.p‖ ^ 2 / 2) :=
    hUq.add hkin
  have hexp : Continuous (fun y : ℝ => Real.exp (-y / ε)) := by fun_prop
  change Continuous (fun x : Phase d => Real.exp (-(U x.q + ‖x.p‖ ^ 2 / 2) / ε))
  exact hexp.comp hham

private theorem stationaryLocalGradient_gibbsDensityPositive {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (x : Phase d) :
    0 < GKEK.gibbsDensity U ε x := by
  rw [GKEK.gibbsDensity]
  exact Real.exp_pos _

private theorem stationaryLocalGradient_gibbsDensityLowerOnCompact {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U)
    (K : Set (Phase d)) (hK : IsCompact K) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ K, m ≤ GKEK.gibbsDensity U ε x := by
  apply hK.exists_forall_le'
    (stationaryLocalGradient_gibbsDensityContinuous U ε hLip).continuousOn
  intro x _hx
  exact stationaryLocalGradient_gibbsDensityPositive U ε x

private theorem stationaryLocalGradient_weightedBoundToUnweighted
    {d : ℕ} (U : Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U)
    (K : Set (Phase d)) (hK : IsCompact K) (g : Phase d → Pos d)
    (hg : Continuous g)
    (C : ℝ)
    (hC : ∫ x in K, GKEK.gibbsDensity U ε x * ‖g x‖ ^ 2 ∂volume ≤ C) :
    ∃ m : ℝ, 0 < m ∧
      ∫ x in K, ‖g x‖ ^ 2 ∂volume ≤ C / m := by
  have hg2 : Continuous (fun x => ‖g x‖ ^ 2) := (continuous_norm.comp hg).pow 2
  have hρg : Continuous (fun x => GKEK.gibbsDensity U ε x * ‖g x‖ ^ 2) :=
    (stationaryLocalGradient_gibbsDensityContinuous U ε hLip).mul hg2
  have hgInt : IntegrableOn (fun x => ‖g x‖ ^ 2) K volume :=
    hg2.locallyIntegrable.integrableOn_isCompact hK
  have hρgInt : IntegrableOn
      (fun x => GKEK.gibbsDensity U ε x * ‖g x‖ ^ 2) K volume :=
    hρg.locallyIntegrable.integrableOn_isCompact hK
  obtain ⟨m, hm, hmK⟩ :=
    stationaryLocalGradient_gibbsDensityLowerOnCompact U ε hLip K hK
  have hpoint : ∀ᵐ x ∂(volume.restrict K),
      ‖g x‖ ^ 2 ≤ m⁻¹ *
        (GKEK.gibbsDensity U ε x * ‖g x‖ ^ 2) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    have hratio : 1 ≤ m⁻¹ * GKEK.gibbsDensity U ε x := by
      have hratio' : 1 ≤ GKEK.gibbsDensity U ε x / m :=
        (le_div_iff₀ hm).2 (by simpa using hmK x hx)
      simpa [div_eq_mul_inv, mul_comm] using hratio'
    calc
      ‖g x‖ ^ 2 = 1 * ‖g x‖ ^ 2 := by ring
      _ ≤ (m⁻¹ * GKEK.gibbsDensity U ε x) * ‖g x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
      _ = m⁻¹ * (GKEK.gibbsDensity U ε x * ‖g x‖ ^ 2) := by ring
  have hmono := integral_mono_ae hgInt (hρgInt.const_mul m⁻¹) hpoint
  rw [integral_const_mul] at hmono
  have hmInv : 0 ≤ m⁻¹ := le_of_lt (inv_pos.mpr hm)
  refine ⟨m, hm, ?_⟩
  calc
    ∫ x in K, ‖g x‖ ^ 2 ∂volume ≤
        m⁻¹ * (∫ x in K, GKEK.gibbsDensity U ε x * ‖g x‖ ^ 2 ∂volume) := hmono
    _ ≤ m⁻¹ * C := mul_le_mul_of_nonneg_left hC hmInv
    _ = C / m := by rw [div_eq_mul_inv]; ring

private theorem stationaryLocalGradient_continuousEssentiallyBoundedOnCompact
    {d : ℕ} (K : Set (Phase d)) (hK : IsCompact K)
    (f : Phase d → ℝ) (hf : Continuous f) :
    EssentiallyBoundedOn volume K f := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image (f := fun x => ‖f x‖) hf.continuousOn.norm
  let instCauchyStationaryLocalGradientBoundedCompactFinite :
      IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  have hbound : ∀ᵐ x ∂(volume.restrict K), ‖f x‖ ≤ C := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hC ⟨x, hx, rfl⟩
  change MemLp f ⊤ (volume.restrict K)
  exact MemLp.of_bound (hf.aestronglyMeasurable.restrict) C hbound

private theorem stationaryLocalGradient_weakSubsequence
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (u : ℕ → H) (B : ℝ)
    (hB : ∀ n, ‖u n‖ ≤ B) :
    ∃ subseq : ℕ → ℕ, StrictMono subseq ∧ ∃ lim : H, ∀ y : H,
      Tendsto (fun n => inner ℝ (u (subseq n)) y) atTop (𝓝 (inner ℝ lim y)) := by
  let R := InnerProductSpace.toDual ℝ H
  let J : H → WeakDual ℝ H := fun x => StrongDual.toWeakDual (R x)
  let S : Set (WeakDual ℝ H) :=
    (WeakDual.toStrongDual : WeakDual ℝ H → StrongDual ℝ H) ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ H) B
  have hS : IsSeqCompact S := by
    simpa [S] using WeakDual.isSeqCompact_closedBall ℝ H 0 B
  have hmem : ∀ n, J (u n) ∈ S := by
    intro n
    change WeakDual.toStrongDual (J (u n)) ∈ Metric.closedBall (0 : StrongDual ℝ H) B
    rw [Metric.mem_closedBall, dist_eq_norm]
    simp only [sub_zero]
    change ‖WeakDual.toStrongDual (J (u n))‖ ≤ B
    simp only [J, StrongDual.toStrongDual_toWeakDual]
    change ‖R (u n)‖ ≤ B
    simpa [R] using hB n
  obtain ⟨z, _hz, subseq, hsubseq, ht⟩ :=
    hS.subseq_of_frequently_in
      (Filter.Eventually.frequently (Filter.Eventually.of_forall hmem))
  let lim : H := R.symm (WeakDual.toStrongDual z)
  refine ⟨subseq, hsubseq, lim, ?_⟩
  intro y
  have heval := (WeakDual.eval_continuous y).tendsto z |>.comp ht
  have hseq : (fun n => inner ℝ (u (subseq n)) y) =
      fun n => J (u (subseq n)) y := by
    funext n
    simp [J, R, InnerProductSpace.toDual_apply_apply]
  have hlim : inner ℝ lim y = z y := by
    simp [lim, R, InnerProductSpace.toDual_symm_apply]
  rw [hseq, hlim]
  exact heval

private theorem stationaryLocalGradient_potentialDifferentiableAe {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U) :
    ∀ᵐ x : Phase d ∂volume, DifferentiableAt ℝ U x.q := by
  have hq : ∀ᵐ q : Pos d ∂(volume : Measure (Pos d)),
      DifferentiableAt ℝ U q := by
    exact (hLip.locallyLipschitzOn.ae_differentiableAt_of_mem
      (μ := volume) isOpen_univ).mono (fun q hq => hq (Set.mem_univ q))
  let P : Pos d × Pos d → Prop := fun z => DifferentiableAt ℝ U z.1
  have hPmeas : MeasurableSet {z : Pos d × Pos d | P z} := by
    exact (measurableSet_of_differentiableAt ℝ U).preimage measurable_fst
  have hprod : ∀ᵐ z : Pos d × Pos d ∂(volume.prod volume), P z := by
    rw [Measure.ae_prod_iff_ae_ae hPmeas]
    filter_upwards [hq] with q hq
    exact Filter.Eventually.of_forall fun p => hq
  have hmp : MeasurePreserving
      (WithLp.ofLp : Phase d → Pos d × Pos d) volume (volume.prod volume) := by
    have h := WithLp.volume_preserving_ofLp (Pos d) (Pos d)
    refine ⟨h.measurable, ?_⟩
    calc
      volume.map (WithLp.ofLp : Phase d → Pos d × Pos d) = volume := h.map_eq
      _ = volume.prod volume := Measure.volume_eq_prod (Pos d) (Pos d)
  have hphase : ∀ᵐ x : Phase d ∂volume,
      DifferentiableAt ℝ U (WithLp.ofLp x).1 :=
    hmp.quasiMeasurePreserving.ae hprod
  filter_upwards [hphase] with x hx
  simpa [Phase.q] using hx

private theorem stationaryLocalGradient_phaseMollifierMass {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) :
    (∀ x, 0 ≤ phaseMollifier φ δ x) ∧
      (∫ x, phaseMollifier φ δ x ∂volume = 1) := by
  let a : ℝ := δ.1⁻¹
  have ha : 0 < a := by simp [a, δ.2]
  have hnonneg : ∀ x, 0 ≤ phaseMollifier φ δ x := by
    intro x
    simp only [phaseMollifier]
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr δ.2.le) _)
      (hφ.2.1 ((δ.1⁻¹) • x))
  have hfinrank : Module.finrank ℝ (Phase d) = 2 * d := by
    calc
      Module.finrank ℝ (Phase d) = Module.finrank ℝ (Pos d × Pos d) :=
        (WithLp.linearEquiv 2 ℝ (Pos d × Pos d)).finrank_eq
      _ = Module.finrank ℝ (Pos d) + Module.finrank ℝ (Pos d) := Module.finrank_prod
      _ = 2 * d := by simp [Pos, two_mul]
  have hmass : ∫ x, phaseMollifier φ δ x ∂volume = 1 := by
    have hscale := Measure.integral_comp_smul (μ := (volume : Measure (Phase d))) φ a
    have hpow : 0 < a ^ (2 * d) := pow_pos ha _
    rw [show (∫ x, phaseMollifier φ δ x ∂volume) =
        a ^ (2 * d) * ∫ x, φ (a • x) ∂volume by
          simp [phaseMollifier, a, ← integral_const_mul]]
    rw [hscale, hfinrank, hφ.2.2.2.2]
    simp only [smul_eq_mul]
    rw [abs_of_pos (inv_pos.mpr hpow)]
    simp [mul_inv_cancel₀ (pow_ne_zero _ ha.ne')]
  exact ⟨hnonneg, hmass⟩

set_option linter.style.haveILetI false in
private theorem stationaryLocalGradient_phaseVolumeHaar {d : ℕ} :
    Measure.IsAddHaarMeasure (volume : Measure (Phase d)) := by
  letI instCauchyStationaryLocalGradientPosHaar :
      Measure.IsAddHaarMeasure (volume : Measure (Pos d)) := by infer_instance
  letI instCauchyStationaryLocalGradientProdHaar :
      Measure.IsAddHaarMeasure
        ((volume : Measure (Pos d)).prod (volume : Measure (Pos d))) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Pos d))
      (volume : Measure (Pos d))
  letI instCauchyStationaryLocalGradientPairHaar :
      Measure.IsAddHaarMeasure (volume : Measure (Pos d × Pos d)) := by
    simpa only [← Measure.volume_eq_prod] using instCauchyStationaryLocalGradientProdHaar
  have hmp : MeasurePreserving (WithLp.toLp 2)
      ((volume : Measure (Pos d)).prod volume) (volume : Measure (Phase d)) :=
    WithLp.volume_preserving_toLp (Pos d) (Pos d)
  rw [← hmp.map_eq]
  exact ContinuousLinearEquiv.isAddHaarMeasure_map
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm)
    (volume.prod volume)

set_option linter.style.haveILetI false in
private instance instCauchyStationaryLocalGradientVolumeNegInvariant {d : ℕ} :
    Measure.IsNegInvariant (volume : Measure (Phase d)) := by
  letI instCauchyStationaryLocalGradientVolumeHaar :
      Measure.IsAddHaarMeasure (volume : Measure (Phase d)) :=
    stationaryLocalGradient_phaseVolumeHaar
  refine ⟨?_⟩
  change Measure.map Neg.neg (volume : Measure (Phase d)) = volume
  have hmap := Measure.map_addHaar_smul (volume : Measure (Phase d))
    (r := (-1 : ℝ)) (by norm_num)
  have hfun : (fun x : Phase d => (-1 : ℝ) • x) = Neg.neg := by
    funext x
    simp
  rw [← hfun, hmap]
  simp

private theorem stationaryLocalGradient_phaseMollifyUniformBound {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (f : Phase d → ℝ) (hf : MemLp f ⊤ volume)
    (δ : {δ : ℝ // 0 < δ}) (x : Phase d) :
    |phaseMollify φ δ f x| ≤ (eLpNorm f ⊤ volume).toReal := by
  let k : Phase d → ℝ := phaseMollifier φ δ
  let B : ℝ := (eLpNorm f ⊤ volume).toReal
  have hkernel := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hk : Integrable k volume := by
    apply hkernel.1.1.continuous.integrable_of_hasCompactSupport
    exact hkernel.1.2
  have hmass := stationaryLocalGradient_phaseMollifierMass φ hφ δ
  have hkx : Integrable (fun y => k (x-y)) volume :=
    (Measure.measurePreserving_sub_left (volume : Measure (Phase d)) x).integrable_comp
      hk.aestronglyMeasurable |>.mpr hk
  have hmassx : ∫ y, k (x-y) ∂volume = 1 := by
    rw [integral_sub_left_eq_self k volume x]
    exact hmass.2
  have hprod : Integrable (fun y => f y * k (x-y)) volume := by
    have heq : (fun y => f y * k (x-y)) = (fun y => k (x-y) * f y) := by
      funext y
      ring
    rw [heq]
    exact hkx.mul_of_top_left hf
  have hbound : ∀ᵐ y ∂volume, |f y| ≤ B := by
    have hess := ae_le_eLpNormEssSup (f := f) (μ := volume)
    have htop : eLpNorm f ⊤ volume ≠ ⊤ := hf.eLpNorm_ne_top
    filter_upwards [hess] with y hy
    have hessEq : eLpNorm f ⊤ volume = eLpNormEssSup f volume :=
      eLpNorm_exponent_top hf.aestronglyMeasurable
    have hy' : ‖f y‖ₑ ≤ eLpNorm f ⊤ volume := by
      rw [hessEq]
      exact hy
    have hy'' := ENNReal.toReal_mono htop hy'
    simpa [B, Real.norm_eq_abs] using hy''
  have hBkernel : Integrable (fun y => B * k (x-y)) volume := hkx.const_mul B
  have hpoint : ∀ᵐ y ∂volume,
      |f y * k (x-y)| ≤ B * k (x-y) := by
    filter_upwards [hbound] with y hy
    rw [abs_mul, abs_of_nonneg (hmass.1 (x-y))]
    exact mul_le_mul_of_nonneg_right hy (hmass.1 (x-y))
  have hmajor := integral_mono_ae hprod.norm hBkernel hpoint
  have habs : |∫ y, f y * k (x-y) ∂volume| ≤
      ∫ y, |f y * k (x-y)| ∂volume := abs_integral_le_integral_abs
  have hmajor' : ∫ y, |f y * k (x-y)| ∂volume ≤ B := by
    calc
      ∫ y, |f y * k (x-y)| ∂volume ≤ ∫ y, B * k (x-y) ∂volume := hmajor
      _ = B := by rw [integral_const_mul, hmassx, mul_one]
  simpa [k, phaseMollify, B] using habs.trans hmajor'

set_option maxHeartbeats 400000 in
-- Mathlib expands the phase-to-momentum slice derivatives in this coordinatewise Green identity.
private theorem stationaryLocalGradient_compactLaplacianPairing {d : ℕ}
    (f : Phase d → ℝ) (hf : IsPhaseTest f) :
    Integrable (fun x => f x * GKEK.lapP (fun z => f z.2) (0, x)) volume ∧
      (∫ x, f x * GKEK.lapP (fun z => f z.2) (0, x) ∂volume) =
        -∫ x, ‖GKEK.gradP (fun z => f z.2) (0, x)‖ ^ 2 ∂volume := by
  let v : Fin d → Phase d := fun i => Phase.mk 0 (EuclideanSpace.single i 1)
  let D : Fin d → Phase d → ℝ := fun i x => fderiv ℝ f x (v i)
  have hf₂ : ContDiff ℝ 2 f := hf.1.of_le (by norm_num)
  have hDsmooth (i : Fin d) : ContDiff ℝ 1 (D i) := by
    change ContDiff ℝ 1 (fun x => fderiv ℝ f x (v i))
    have hD : ContDiff ℝ 1 (fun x => fderiv ℝ f x (v i)) :=
      (hf₂.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    exact hD.of_le (by norm_num)
  have hDcompact (i : Fin d) : HasCompactSupport (D i) := by
    change HasCompactSupport (fun x => fderiv ℝ f x (v i))
    exact hf.2.fderiv_apply (𝕜 := ℝ) (v i)
  have hD'continuous (i : Fin d) : Continuous
      (fun x => fderiv ℝ (D i) x (v i)) := by
    exact ((hDsmooth i).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hD'compact (i : Fin d) : HasCompactSupport
      (fun x => fderiv ℝ (D i) x (v i)) :=
    (hDcompact i).fderiv_apply (𝕜 := ℝ) (v i)
  have hparts (i : Fin d) :
      (∫ x, f x * fderiv ℝ (D i) x (v i) ∂volume) =
        -∫ x, D i x * D i x ∂volume := by
    have hleft : Integrable (fun x => D i x * D i x) volume := by
      exact ((hDsmooth i).continuous.mul (hDsmooth i).continuous)
        |>.integrable_of_hasCompactSupport (hDcompact i).mul_left
    have hright : Integrable
        (fun x => fderiv ℝ (D i) x (v i) * f x) volume := by
      exact (hD'continuous i).mul hf.1.continuous
        |>.integrable_of_hasCompactSupport hf.2.mul_left
    have hfg : Integrable (fun x => D i x * f x) volume := by
      exact ((hDsmooth i).continuous.mul hf.1.continuous)
        |>.integrable_of_hasCompactSupport hf.2.mul_left
    have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := D i) (g := f) (v := v i) hright hleft hfg
      (fun x hx => (hDsmooth i).differentiable (by simp) x)
      (fun x hx => hf.1.differentiable (by norm_num) x)
    calc
      _ = ∫ x, fderiv ℝ (D i) x (v i) * f x ∂volume := by
        apply integral_congr_ae
        filter_upwards with x
        ring
      _ = -∫ x, D i x * D i x ∂volume := by
        have hparts' := hparts
        rw [show (fun x => D i x * fderiv ℝ f x (v i)) =
          fun x => D i x * D i x from by funext x; rfl] at hparts'
        rw [show (fun x => fderiv ℝ (D i) x (v i) * f x) =
          fun x => f x * fderiv ℝ (D i) x (v i) from by funext x; ring] at hparts'
        linarith
  have hlap (x : Phase d) :
      GKEK.lapP (fun z => f z.2) (0, x) =
        ∑ i : Fin d, fderiv ℝ (D i) x (v i) := by
    rw [GKEK.Internal.Cauchy.lapP_eq_sum_iteratedFDeriv f
      (hf.1.of_le (by norm_num)) x]
    apply Finset.sum_congr rfl
    intro i hi
    have hsecond : iteratedFDeriv ℝ 2 f x ![v i, v i] =
        fderiv ℝ (D i) x (v i) := by
      have hfdC : ContDiff ℝ 1 (fun y => fderiv ℝ f y) :=
        hf₂.fderiv_right (m := 1) (by norm_num)
      have hfd : DifferentiableAt ℝ (fun y => fderiv ℝ f y) x :=
        hfdC.differentiable (by norm_num) x
      calc
        iteratedFDeriv ℝ 2 f x ![v i, v i] =
            fderiv ℝ (fun y => fderiv ℝ f y) x (v i) (v i) := by
              rw [iteratedFDeriv_succ_apply_right]
              have hm : Fin.init ![v i, v i] = fun _ : Fin 1 => v i := by
                ext j
                fin_cases j
                rfl
              rw [hm]
              simp
        _ = fderiv ℝ (D i) x (v i) := by
              symm
              rw [show D i = fun y => (fderiv ℝ f y) (v i) from rfl]
              rw [fderiv_clm_apply hfd (differentiableAt_const (v i))]
              simp [ContinuousLinearMap.flip_apply]
    simpa [v] using hsecond
  have hgradCoord (i : Fin d) (x : Phase d) :
      (GKEK.gradP (fun z => f z.2) (0, x)) i = D i x := by
    have hsplit := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
      f (hf.1.of_le (by norm_num)) x 0 (EuclideanSpace.single i 1)
    have hsplit' := hsplit
    simp only [inner_zero_left, zero_add] at hsplit'
    have hcoord :
        (GKEK.gradP (fun z => f z.2) (0, x)) i =
          fderiv ℝ f x (v i) := by
      have hinner := hsplit'.symm
      rw [EuclideanSpace.inner_single_left] at hinner
      simpa [v, D] using hinner
    exact hcoord
  have hnorm (x : Phase d) :
      ‖GKEK.gradP (fun z => f z.2) (0, x)‖ ^ 2 =
        ∑ i : Fin d, D i x * D i x := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp_rw [hgradCoord]
    simp [D, pow_two]
  have hleftInt : Integrable
      (fun x => f x * GKEK.lapP (fun z => f z.2) (0, x)) volume := by
    have htermInt (i : Fin d) : Integrable
        (fun x => f x * fderiv ℝ (D i) x (v i)) volume :=
      (hf.1.continuous.mul (hD'continuous i)).integrable_of_hasCompactSupport
        hf.2.mul_right
    have hsumInt : Integrable
        (fun x => ∑ i : Fin d, f x * fderiv ℝ (D i) x (v i)) volume :=
      integrable_finsetSum _ (fun i _ => htermInt i)
    have heq : (fun x => f x * GKEK.lapP (fun z => f z.2) (0, x)) =
        fun x => ∑ i : Fin d, f x * fderiv ℝ (D i) x (v i) := by
      funext x
      rw [hlap x, Finset.mul_sum]
    rw [heq]
    exact hsumInt
  have hDsqInt (i : Fin d) : Integrable (fun x => D i x * D i x) volume := by
    exact ((hDsmooth i).continuous.mul (hDsmooth i).continuous)
      |>.integrable_of_hasCompactSupport (hDcompact i).mul_left
  refine ⟨hleftInt, ?_⟩
  calc
    _ = ∫ x, ∑ i : Fin d,
        f x * fderiv ℝ (D i) x (v i) ∂volume := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hlap x, Finset.mul_sum]
    _ = ∑ i : Fin d,
        ∫ x, f x * fderiv ℝ (D i) x (v i) ∂volume := by
      rw [integral_finsetSum]
      intro i hi
      exact (hf.1.continuous.mul (hD'continuous i)).integrable_of_hasCompactSupport
        hf.2.mul_right
    _ = ∑ i : Fin d, (-∫ x, D i x * D i x ∂volume) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hparts i
    _ = -∑ i : Fin d, ∫ x, D i x * D i x ∂volume := by
      simp
    _ = -∫ x, ‖GKEK.gradP (fun z => f z.2) (0, x)‖ ^ 2 ∂volume := by
      congr 1
      calc
        ∑ i : Fin d, ∫ x, D i x * D i x ∂volume =
            ∫ x, ∑ i : Fin d, D i x * D i x ∂volume := by
              rw [integral_finsetSum]
              intro i hi
              exact hDsqInt i
        _ = ∫ x, ‖GKEK.gradP (fun z => f z.2) (0, x)‖ ^ 2 ∂volume := by
              apply integral_congr_ae
              filter_upwards with x
              rw [hnorm]

set_option linter.style.haveILetI false in
private theorem stationaryLocalGradient_compactGeneratorEnergy {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (f : Phase d → ℝ)
    (hf : GKEK.IsPhaseTest f) :
    (∫ x, f x * (-GKEK.generator U γ ε (fun z => f z.2) (0, x)) ∂volume) =
      γ * ε * (∫ x, ‖GKEK.gradP (fun z => f z.2) (0, x)‖ ^ 2 ∂volume) -
        γ * (d : ℝ) / 2 * (∫ x, f x ^ 2 ∂volume) := by
  let H : Phase d → ℝ := fun x =>
    hamiltonianTransport U (fun z => f z.2) (0, x)
  let P : Phase d → Pos d := fun x => GKEK.gradP (fun z => f z.2) (0, x)
  let F : Phase d → ℝ := fun x => inner ℝ x.p (P x)
  let L : Phase d → ℝ := fun x => GKEK.lapP (fun z => f z.2) (0, x)
  let I : ℝ := ∫ x, f x * F x ∂volume
  let J : ℝ := ∫ x, f x * f x ∂volume
  let E : ℝ := ∫ x, ‖P x‖ ^ 2 ∂volume
  let lower : Phase d → ℝ := fun x => f x * (-γ * F x) + f x * (γ * ε * L x)
  letI instCauchyStationaryLocalGradientLpTwoFact : Fact (1 ≤ (2 : ℝ≥0∞)) :=
    ⟨by norm_num⟩
  have hPData := GKEK.Internal.Cauchy.kineticCauchyPhaseDifferentialData f hf
  obtain ⟨_, ⟨hPcont, _⟩, _⟩ := hPData
  have hpcont : Continuous (Phase.p : Phase d → Pos d) := by
    change Continuous ((Prod.snd : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
    exact continuous_snd.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
  have hFcont : Continuous F := by
    exact continuous_inner.comp (hpcont.prodMk hPcont)
  have hIint : Integrable (fun x => f x * F x) volume :=
    (hf.1.continuous.mul hFcont).integrable_of_hasCompactSupport hf.2.mul_right
  have hJint : Integrable (fun x => f x * f x) volume :=
    (hf.1.continuous.mul hf.1.continuous).integrable_of_hasCompactSupport hf.2.mul_left
  have hfriction := GKEK.Internal.Cauchy.kineticCauchyLebesgueFrictionPairing
    f f hf hf
  dsimp only at hfriction
  have hfrictionLeft :
      (∫ x, (-inner ℝ x.p (P x)) * f x ∂volume) = -I := by
    calc
      _ = ∫ x, -(f x * F x) ∂volume := by
        apply integral_congr_ae
        filter_upwards with x
        simp only [F]
        ring
      _ = -I := by rw [integral_neg]
  have hfrictionRight :
      (∫ x, f x * (F x + (d : ℝ) * f x) ∂volume) =
        I + (d : ℝ) * J := by
    calc
      _ = ∫ x, (f x * F x + (d : ℝ) * (f x * f x)) ∂volume := by
        apply integral_congr_ae
        filter_upwards with x
        ring
      _ = I + (d : ℝ) * J := by
        rw [integral_add hIint (hJint.const_mul (d : ℝ)), integral_const_mul]
  have hIvalue : I = -((d : ℝ) / 2) * J := by
    have hEq : -I = I + (d : ℝ) * J := by
      calc
        -I = ∫ x, (-inner ℝ x.p (P x)) * f x ∂volume := hfrictionLeft.symm
        _ = ∫ x, f x * (F x + (d : ℝ) * f x) ∂volume := by
          simpa [P] using hfriction
        _ = I + (d : ℝ) * J := hfrictionRight
    linarith
  have htransport := GKEK.Internal.Cauchy.kineticCauchyLebesgueTransportPairing
    U hLip f f hf hf
  dsimp only at htransport
  have htransportSymm :
      (∫ x, H x * f x ∂volume) = ∫ x, f x * H x ∂volume := by
    apply integral_congr_ae
    filter_upwards with x
    ring
  have htransportZero : (∫ x, f x * H x ∂volume) = 0 := by
    rw [← htransportSymm]
    linarith [htransport]
  obtain ⟨hLapInt, hLap⟩ := stationaryLocalGradient_compactLaplacianPairing f hf
  have hgenMem : MemLp
      (fun x : Phase d => GKEK.generator U γ ε (fun z => f z.2) (0, x)) 2 volume := by
    have h := GKEK.Internal.Cauchy.kineticCauchySmoothLebesguePairing U γ ε
      hγ hε hLip f f hf hf .forward
    simpa using h.1
  have hfMem : MemLp f 2 volume := hf.1.continuous.memLp_of_hasCompactSupport hf.2
  have hgenInt : Integrable
      (fun x => f x * GKEK.generator U γ ε (fun z => f z.2) (0, x)) volume :=
    hfMem.integrable_mul hgenMem
  have hfricInt : Integrable (fun x => f x * (-γ * F x)) volume := by
    have heq : (fun x => f x * (-γ * F x)) = fun x => -γ * (f x * F x) := by
      funext x
      ring
    rw [heq]
    exact hIint.const_mul (-γ)
  have hdiffInt : Integrable (fun x => f x * (γ * ε * L x)) volume := by
    have heq : (fun x => f x * (γ * ε * L x)) =
        fun x => (γ * ε) * (f x * L x) := by
      funext x
      ring
    rw [heq]
    exact hLapInt.const_mul (γ * ε)
  have hlowerInt : Integrable lower volume := by
    change Integrable
      ((fun x => f x * (-γ * F x)) + (fun x => f x * (γ * ε * L x))) volume
    exact hfricInt.add hdiffInt
  have hHInt : Integrable (fun x => f x * H x) volume := by
    have heq : (fun x => f x * H x) = fun x =>
        f x * GKEK.generator U γ ε (fun z => f z.2) (0, x) - lower x := by
      funext x
      simp [H, F, L, lower, GKEK.generator, hamiltonianTransport]
      simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]
      simp only [inner_gradient_left]
      ring
    rw [heq]
    exact hgenInt.sub hlowerInt
  have hmain :
      (∫ x, f x * GKEK.generator U γ ε (fun z => f z.2) (0, x) ∂volume) =
        (γ * (d : ℝ) / 2) * J - γ * ε * E := by
    have hdecomp : (∫ x, f x * GKEK.generator U γ ε
        (fun z => f z.2) (0, x) ∂volume) =
        (∫ x, f x * H x ∂volume) + ∫ x, lower x ∂volume := by
      calc
        _ = ∫ x, (f x * H x + lower x) ∂volume := by
          apply integral_congr_ae
          filter_upwards with x
          simp [H, F, L, lower, GKEK.generator, hamiltonianTransport]
          simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]
          simp only [inner_gradient_left]
          ring
        _ = _ := integral_add hHInt hlowerInt
    have hlower : (∫ x, lower x ∂volume) = -γ * I + γ * ε * (∫ x, f x * L x ∂volume) := by
      dsimp [lower]
      rw [integral_add hfricInt hdiffInt]
      rw [show (fun x => f x * (-γ * F x)) = fun x => -γ * (f x * F x) from by
        funext x; ring]
      rw [show (fun x => f x * (γ * ε * L x)) =
        fun x => (γ * ε) * (f x * L x) from by funext x; ring]
      rw [integral_const_mul, integral_const_mul]
    calc
      _ = (∫ x, f x * H x ∂volume) + ∫ x, lower x ∂volume := hdecomp
      _ = 0 + (-γ * I + γ * ε * (∫ x, f x * L x ∂volume)) := by
        rw [htransportZero, hlower]
      _ = (γ * (d : ℝ) / 2) * J - γ * ε * E := by
        rw [hIvalue, hLap]
        dsimp [E]
        ring
  calc
    _ = -∫ x, f x * GKEK.generator U γ ε (fun z => f z.2) (0, x) ∂volume := by
      rw [show (fun x => f x * (-GKEK.generator U γ ε (fun z => f z.2) (0, x))) =
        fun x => -(f x * GKEK.generator U γ ε (fun z => f z.2) (0, x)) from by
          funext x; ring]
      rw [integral_neg]
    _ = -((γ * (d : ℝ) / 2) * J - γ * ε * E) := by rw [hmain]
    _ = γ * ε * (∫ x, ‖GKEK.gradP (fun z => f z.2) (0, x)‖ ^ 2 ∂volume) -
        γ * (d : ℝ) / 2 * (∫ x, f x ^ 2 ∂volume) := by
          dsimp [E, J, P]
          ring

private theorem stationaryLocalGradient_mollifiedForceAbsorption
    {d : ℕ} (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (w : Phase d → ℝ)
    (hw : LocallyMemLpOn volume Set.univ w)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (χ : Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ)
    (K : Set (Phase d)) (hK : IsCompact K) (hχK : tsupport χ ⊆ K) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      MemLp (fun x => forceCommutator U φ δ (fun z : ℝ × Phase d => w z.2) 0 x)
        2 (volume.restrict K) ∧
      MemLp (fun x => momentumDivergence
        (fun z : ℝ × Phase d => forceCommutator U φ δ
          (fun y : ℝ × Phase d => w y.2) 0 z.2) (0, x))
        2 (volume.restrict K) ∧
      ∃ Q : Phase d → Pos d,
        HasWeakMomentumGradientOn Set.univ
          (fun x => χ x * phaseMollify φ δ w x * GKEK.gibbsDensity U ε x) Q ∧
        MemLp Q 2 (volume.restrict K) ∧
        ∫ x in K, χ x * phaseMollify φ δ w x * GKEK.gibbsDensity U ε x *
          momentumDivergence (fun z : ℝ × Phase d => forceCommutator U φ δ
            (fun y : ℝ × Phase d => w y.2) 0 z.2) (0, x) ∂volume =
          -∫ x in K, inner ℝ
            (forceCommutator U φ δ (fun z : ℝ × Phase d => w z.2) 0 x) (Q x) ∂volume ∧
        ∀ _hχnonneg : ∀ x, 0 ≤ χ x,
          |∫ x in K, inner ℝ
              (forceCommutator U φ δ (fun z : ℝ × Phase d => w z.2) 0 x) (Q x)
                ∂volume| ≤
            (γ * ε / 2) * ∫ x in K,
              χ x * GKEK.gibbsDensity U ε x *
                ‖GKEK.gradP (fun z => phaseMollify φ δ w z.2) (0, x)‖ ^ 2 ∂volume +
            C₀ * ((eLpNorm
                (fun x => forceCommutator U φ δ
                  (fun z : ℝ × Phase d => w z.2) 0 x)
                2 (volume.restrict K)).toReal ^ 2 +
              (eLpNorm (phaseMollify φ δ w) ⊤ (volume.restrict K)).toReal *
                (eLpNorm
                  (fun x => forceCommutator U φ δ
                    (fun z : ℝ × Phase d => w z.2) 0 x)
                  2 (volume.restrict K)).toReal) := by
  let ρ : Phase d → ℝ := GKEK.gibbsDensity U ε
  let F : Phase d → Pos d := fun x =>
    forceCommutator U φ δ (fun z : ℝ × Phase d => w z.2) 0 x
  let Fst : ℝ × Phase d → Pos d := fun z =>
    forceCommutator U φ δ (fun y : ℝ × Phase d => w y.2) z.1 z.2
  let a : Phase d → ℝ := phaseMollify φ δ w
  let G : Phase d → Pos d := fun x =>
    GKEK.gradP (fun z => phaseMollify φ δ w z.2) (0, x)
  have hρ : Continuous ρ := stationaryLocalGradient_gibbsDensityContinuous U ε hLip
  obtain ⟨Mρ, hρbound⟩ := hK.bddAbove_image (f := fun x => ‖ρ x‖)
    hρ.continuousOn.norm
  let Mρ' := max Mρ 0
  have hMρ' : 0 ≤ Mρ' := le_max_right _ _
  have hρbound' : ∀ x ∈ K, ρ x ≤ Mρ' := by
    intro x hx
    exact (le_abs_self _).trans (hρbound ⟨x, hx, rfl⟩ |>.trans (le_max_left _ _))
  have hLocF : LocallyMemLpOn volume Set.univ a :=
    stationaryLocalGradient_continuousLocallyMemLp a
      (stationaryLocalGradient_mollify_smooth w hw φ hφ δ).continuous
  have hLocG : LocallyMemLpOn volume Set.univ G :=
    stationaryLocalGradient_mollifiedGradLocallyMemLp w hw φ hφ δ
  have hWeak : HasWeakMomentumGradientOn Set.univ a G :=
    stationaryLocalGradient_mollifiedWeakGradient w hw φ hφ δ
  have hGmem : MemLp G 2 (volume.restrict K) := hLocG K hK (Set.subset_univ K)
  have hAbounded : EssentiallyBoundedOn volume K a :=
    stationaryLocalGradient_continuousEssentiallyBoundedOnCompact K hK a
      (stationaryLocalGradient_mollify_smooth w hw φ hφ δ).continuous
  have hUloc : LocallyLipschitzOn (GKEK.projQ Set.univ) U := by
    simpa [GKEK.projQ] using hLip.locallyLipschitzOn
  have hguard : ∀ x ∈ K, Metric.closedBall x δ.1 ⊆ Set.univ := by
    intro x hx y hy
    trivial
  let χst : ℝ × Phase d → ℝ := fun _ => 0
  have hχst : GKEK.IsSmoothCompactTimePhaseTest χst := by
    refine ⟨?_, ?_⟩
    · fun_prop
    · change IsCompact (tsupport χst)
      simp [χst]
  let Kst : Set (ℝ × Phase d) := ∅
  have hKst : IsCompact Kst := isCompact_empty
  have hχstK : tsupport χst ⊆ Kst := by simp [χst, Kst]
  obtain ⟨_hParabolic, hStationary⟩ :=
    GKEK.Internal.Cauchy.kineticForceEnergyError γ ε hγ hε χst hχst
      Kst hKst hχstK 0 (by norm_num)
  obtain ⟨C₀, hC₀, hEstimate⟩ := hStationary χ hχ K hK hχK Mρ' hMρ'
  have hEstimate := hEstimate U Set.univ isOpen_univ (Set.subset_univ K) hUloc φ hφ δ hguard a G
    w hw
    (fun x hx => hρbound' x hx) hAbounded hWeak hGmem
  obtain ⟨hF, hDiv, _hFsmooth, Q, hQweak, _hQae, hQ, hIdentity, _hRawBound,
      hAbsorb⟩ := hEstimate
  refine ⟨C₀, hC₀, ?_, ?_, Q, hQweak, hQ, ?_, ?_⟩
  · simpa [F] using hF
  · simpa [Fst] using hDiv
  · simpa [ρ, a, G, F, Fst] using hIdentity
  · intro hχnonneg
    simpa [ρ, a, G, F, Fst] using hAbsorb hχnonneg

/-- The stationary local gradient step in the proof of Lemma (ca:lem:pde-kinetic-evolution): a
stationary weak generator solution with globally bounded solution and source has one global weak
momentum gradient, and its small phase mollifications have uniform local momentum-gradient bounds.
-/
theorem pdeKineticEvolutionStationaryLocalGradient
    {d : ℕ} (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (w r : Phase d → ℝ)
    (hw : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε w r)
    (hbounded : EssentiallyBoundedOn volume Set.univ w ∧
      EssentiallyBoundedOn volume Set.univ r)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) :
    MomentumSobolevOn (Set.univ : Set (Phase d)) w ∧
      ∀ K : Set (Phase d), IsCompact K →
        ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧
          ∀ δ : {δ : ℝ // 0 < δ}, δ.1 < δ₀ →
            ∫ x in K,
              ‖GKEK.gradP (fun z => phaseMollify φ δ w z.2) (0, x)‖ ^ 2
                ∂volume ≤ C := by
  have hwMem : MemLp w ⊤ volume := by
    simpa [EssentiallyBoundedOn] using hbounded.1
  have hrMem : MemLp r ⊤ volume := by
    simpa [EssentiallyBoundedOn] using hbounded.2
  have hwLoc : LocallyMemLpOn volume Set.univ w :=
    (pdeKineticEvolutionStationaryLocalGradient_localL2 w r hbounded).1
  let B : ℝ := (eLpNorm w ⊤ volume).toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hUniform : ∀ K : Set (Phase d), IsCompact K →
      ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧
        ∀ δ : {δ : ℝ // 0 < δ}, δ.1 < δ₀ →
          ∫ x in K,
            ‖GKEK.gradP (fun z => phaseMollify φ δ w z.2) (0, x)‖ ^ 2
              ∂volume ≤ C := by
    intro K hK
    obtain ⟨η, hη, C, hC, hcutoff⟩ :=
      stationary_cutoff_gradient_bound U γ ε hγ hε hLip r hrMem B hB K hK
    obtain ⟨δ₀, hδ₀, herrors⟩ :=
      stationaryLocalGradient_phaseForceErrorsOnCompact U γ hγ hLip w hwLoc φ hφ
        (tsupport η) hη.2 1 (by norm_num)
    refine ⟨C, δ₀, hC, hδ₀, ?_⟩
    intro δ hδ
    let f : Phase d → ℝ := phaseMollify φ δ w
    let b : Phase d → ℝ := fun x =>
      commutator (fun z : ℝ × Phase d => w z.2) .forward γ φ δ 0 x
    let F : Phase d → Pos d := fun x =>
      forceCommutator U φ δ (fun z : ℝ × Phase d => w z.2) 0 x
    have hf : ContDiff ℝ ∞ f := by
      exact stationaryLocalGradient_mollify_smooth w hwLoc φ hφ δ
    have hfB : ∀ x ∈ tsupport η, |f x| ≤ B := by
      intro x hx
      exact stationaryLocalGradient_phaseMollifyUniformBound φ hφ w hwMem δ x
    obtain ⟨hb, hF⟩ := herrors δ hδ
    have hbBound : eLpNorm b 2 (volume.restrict (tsupport η)) ≤ 1 := by
      exact_mod_cast hb.le
    have hFBound : eLpNorm F 2 (volume.restrict (tsupport η)) ≤ 1 := by
      exact_mod_cast hF.le
    let a : Phase d → ℝ := fun x => η x ^ 2 * f x
    have haSmooth : ContDiff ℝ ∞ a := by
      dsimp [a]
      exact (hη.1.pow 2).mul hf
    let χ : Phase d → ℝ := fun x => η x ^ 2
    have hχsupport : tsupport χ ⊆ tsupport η := by
      change tsupport (fun x => η x ^ 2) ⊆ tsupport η
      simpa [pow_two] using
        (tsupport_mul_subset_left : tsupport (fun x => η x * η x) ⊆ tsupport η)
    have hχcompact : HasCompactSupport χ := by
      apply HasCompactSupport.of_support_subset_isCompact hη.2
      exact (subset_tsupport χ).trans hχsupport
    have haCompact : HasCompactSupport a := by
      exact HasCompactSupport.mul_right (f := χ) (f' := f) hχcompact
    have ha : IsPhaseTest a := ⟨haSmooth, haCompact⟩
    have hpair := stationaryLocalGradient_mollifiedGeneratorPairing U γ ε hγ hε hLip
      w r hw hbounded φ hφ δ a ha
    have hbound := hcutoff φ hφ δ f hf hfB b F hbBound hFBound
    apply hbound
    simpa [a, b, F, f] using hpair
  let δseq : ℕ → {δ : ℝ // 0 < δ} := fun n =>
    ⟨1 / ((n : ℝ) + 1), by positivity⟩
  have hδseq : Tendsto (fun n => (δseq n).1) atTop (𝓝 0) := by
    have hseqEq : (fun n : ℕ => (δseq n).1) =
        fun n : ℕ => 1 / ((n : ℝ) + 1) := by
      funext n
      simp [δseq]
    rw [hseqEq]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hballs : ∀ n : ℕ,
      MomentumSobolevOn (Metric.ball (0 : Phase d) ((n : ℝ) + 1)) w := by
    intro n
    let K : Set (Phase d) := Metric.closedBall 0 ((n : ℝ) + 1)
    let O : Set (Phase d) := Metric.ball 0 ((n : ℝ) + 1)
    have hK : IsCompact K := isCompact_closedBall _ _
    have hO : IsOpen O := Metric.isOpen_ball
    have hOK : O ⊆ K := by
      intro x hx
      exact Metric.mem_closedBall.mpr (Metric.mem_ball.mp hx).le
    have hwK : MemLp w 2 (volume.restrict K) :=
      hwLoc K hK (Set.subset_univ K)
    let u : ℕ → Phase d → ℝ := fun m x => phaseMollify φ (δseq m) w x
    let G : ℕ → Phase d → Pos d := fun m x =>
      GKEK.gradP (fun z => phaseMollify φ (δseq m) w z.2) (0, x)
    have hgrad : ∀ m, HasWeakMomentumGradientOn Set.univ (u m) (G m) := by
      intro m
      exact stationaryLocalGradient_mollifiedWeakGradient w hwLoc φ hφ (δseq m)
    have hconv := stationary_phase_mollify_tendsto_local_l2 φ hφ w hwLoc
      δseq hδseq K hK
    obtain ⟨C, δ₀, hC, hδ₀, hboundδ⟩ := hUniform K hK
    have hsmall : ∀ᶠ m in atTop, (δseq m).1 < δ₀ := by
      exact hδseq.eventually (Iio_mem_nhds hδ₀)
    have hbound : ∃ C : ℝ, ∀ᶠ m in atTop,
        ∫ x in K, ‖G m x‖ ^ 2 ∂volume ≤ C := by
      refine ⟨C, ?_⟩
      filter_upwards [hsmall] with m hm
      exact hboundδ (δseq m) hm
    exact stationary_weak_gradient_on_open_of_local_l2_limit K O hK hO hOK
      w hwK u G hgrad hconv hbound
  constructor
  · exact stationary_momentum_sobolev_on_univ_of_balls w hballs
  · exact hUniform

end GKEK.Internal.Cauchy

end
