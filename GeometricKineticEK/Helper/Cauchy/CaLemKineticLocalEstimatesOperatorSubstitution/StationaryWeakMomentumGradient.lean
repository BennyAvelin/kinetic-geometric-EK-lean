/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.MomentumSobolev
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyTimeProductLocallyMemLp
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution.StationaryCompactFubini
public import GeometricKineticEK.Helper.Wells.EqThermalRescaled.TestDerivatives

/-!
# Weak momentum gradients of stationary time lifts
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cauchy

variable {d : ℕ}

set_option linter.style.haveILetI false in
private theorem cauchyStationaryWeakGradientLocallyIntegrable
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    {D : Set (Phase d)} (hD : IsOpen D) (f : Phase d → β)
    (hf : GKEK.LocallyMemLpOn volume D f) :
    LocallyIntegrableOn f D volume := by
  rw [MeasureTheory.locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  letI instCauchyStationaryWeakGradientFiniteRestrict :
      IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKD).integrable (by norm_num)

private theorem cauchyStationaryWeakGradientPartialEqGradP
    (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) (i : Fin d) :
    GKEK.gradP ψ z i = GKEK.spacetimeMomentumPartial ψ i z := by
  unfold GKEK.gradP GKEK.spacetimeMomentumPartial
  change (gradient (fun p : Pos d => ψ (z.1, Phase.mk z.2.q p)) z.2.p) i = _
  calc
    (gradient (fun p : Pos d => ψ (z.1, Phase.mk z.2.q p)) z.2.p) i =
        inner ℝ (gradient (fun p : Pos d => ψ (z.1, Phase.mk z.2.q p)) z.2.p)
          (EuclideanSpace.single i 1) := by
            rw [EuclideanSpace.inner_single_right]
            simp
    _ = fderiv ℝ (fun p : Pos d => ψ (z.1, Phase.mk z.2.q p)) z.2.p
          (EuclideanSpace.single i 1) := inner_gradient_left

private theorem cauchyStationaryWeakGradientPartialTsupport
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d) :
    tsupport (fun z => GKEK.spacetimeMomentumPartial ψ i z) ⊆ tsupport ψ := by
  have hderiv := GKEK.Internal.Wells.thermal_test_derivatives ψ hψ
  have hgradSupport : tsupport (GKEK.gradP ψ) ⊆ tsupport ψ := hderiv.2.2.1.2
  have hgradZero : ∀ z ∉ tsupport ψ, GKEK.gradP ψ z = 0 := by
    intro z hz
    have hz' : z ∉ tsupport (GKEK.gradP ψ) := fun h => hz (hgradSupport h)
    by_contra hne
    exact hz' (subset_tsupport _ (by simpa [Function.mem_support] using hne))
  change closure (Function.support fun z => GKEK.spacetimeMomentumPartial ψ i z) ⊆ _
  apply closure_minimal
  · intro z hz
    by_contra hzψ
    have hzero : GKEK.spacetimeMomentumPartial ψ i z = 0 := by
      rw [← cauchyStationaryWeakGradientPartialEqGradP]
      simp [hgradZero z hzψ]
    have hne : GKEK.spacetimeMomentumPartial ψ i z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne hzero
  · exact isClosed_tsupport (f := ψ)

/-- The operator substitution step in the proof of Lemma (ca:lem:kinetic-local-estimates); adjoining
time to a stationary phase function preserves its specified weak momentum gradient. -/
theorem hasWeakMomentumGradientSpacetimeOn_stationary {I : Set ℝ} {D : Set (Phase d)}
    (hI : IsOpen I) (w : Phase d → ℝ) (G : Phase d → Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn D w G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn (I ×ˢ D)
      (fun z => w z.2) (fun z => G z.2) := by
  refine ⟨hI.prod hG.1, ?_, ?_, ?_, ?_⟩
  · have hprod : AEStronglyMeasurable (fun z : ℝ × Phase d => G z.2)
        ((volume.restrict I).prod (volume.restrict D)) := hG.2.1.comp_snd
    have hmeasure : volume.restrict (I ×ˢ D) =
        (volume.restrict I).prod (volume.restrict D) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    rw [hmeasure]
    exact hprod
  · have hlocalAll :=
      (GKEK.Internal.Cauchy.forceEnergyTimeProductLocallyMemLp D w (fun _ => (1 : ℝ))
        continuous_const ⟨0, by norm_num⟩).mp hG.2.2.1
    intro K hK hKI
    have hKall : K ⊆ (Set.univ : Set ℝ) ×ˢ D := by
      intro z hz
      exact ⟨Set.mem_univ z.1, (hKI hz).2⟩
    simpa using hlocalAll K hK hKall
  · have hlocalAll :=
      (GKEK.Internal.Cauchy.forceEnergyTimeProductLocallyMemLp D G (fun _ => (1 : ℝ))
        continuous_const ⟨0, by norm_num⟩).mp hG.2.2.2.1
    intro K hK hKI
    have hKall : K ⊆ (Set.univ : Set ℝ) ×ˢ D := by
      intro z hz
      exact ⟨Set.mem_univ z.1, (hKI hz).2⟩
    simpa using hlocalAll K hK hKall
  · intro ψ hψ hψD i
    have hderiv := GKEK.Internal.Wells.thermal_test_derivatives ψ hψ.1
    have hgradCont : Continuous (GKEK.gradP ψ) := hderiv.2.2.1.1.continuous
    have hcoordCont : Continuous (fun v : Pos d => v i) := by fun_prop
    have hpartialCont : Continuous (fun z : ℝ × Phase d =>
        GKEK.spacetimeMomentumPartial ψ i z) := by
      have heq : (fun z : ℝ × Phase d => GKEK.spacetimeMomentumPartial ψ i z) =
          fun z => GKEK.gradP ψ z i := by
        funext z
        exact (cauchyStationaryWeakGradientPartialEqGradP ψ z i).symm
      rw [heq]
      exact hcoordCont.comp hgradCont
    have hpartialSupport :
        tsupport (fun z : ℝ × Phase d => GKEK.spacetimeMomentumPartial ψ i z) ⊆
          tsupport ψ := cauchyStationaryWeakGradientPartialTsupport ψ hψ.1 i
    have hpartialMeas : Measurable (fun z : ℝ × Phase d =>
        GKEK.spacetimeMomentumPartial ψ i z) := hpartialCont.measurable
    have hψMeas : Measurable ψ := hψ.1.continuous.measurable
    have hpartialBound : ∃ C : ℝ, ∀ z ∈ tsupport ψ,
        ‖GKEK.spacetimeMomentumPartial ψ i z‖ ≤ C :=
      hψ.2.exists_bound_of_continuousOn hpartialCont.continuousOn
    have hψBound : ∃ C : ℝ, ∀ z ∈ tsupport ψ, ‖ψ z‖ ≤ C :=
      hψ.2.exists_bound_of_continuousOn hψ.1.continuous.continuousOn
    have hpartialZero : ∀ z ∉ tsupport ψ,
        GKEK.spacetimeMomentumPartial ψ i z = 0 := by
      intro z hz
      by_contra hne
      exact hz (hpartialSupport
        (subset_tsupport _ (by simpa [Function.mem_support] using hne)))
    have hψZero : ∀ z ∉ tsupport ψ, ψ z = 0 := by
      intro z hz
      by_contra hne
      exact hz (subset_tsupport _ (by simpa [Function.mem_support] using hne))
    have hwLoc : LocallyIntegrableOn w D volume :=
      cauchyStationaryWeakGradientLocallyIntegrable hG.1 w hG.2.2.1
    have hGLocVector : LocallyIntegrableOn G D volume :=
      cauchyStationaryWeakGradientLocallyIntegrable hG.1 G hG.2.2.2.1
    let coord : Pos d →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have hGILoc : LocallyIntegrableOn (fun x : Phase d => G x i) D volume := by
      have h := coord.locallyIntegrableOn_comp hGLocVector
      change LocallyIntegrableOn (fun x : Phase d => coord (G x)) D volume
      exact h
    have hleftFubini :=
      GKEK.Internal.Cauchy.stationary_mul_setIntegral_eq_integral_slices
        w hwLoc (fun z => GKEK.spacetimeMomentumPartial ψ i z) hpartialMeas
        (tsupport ψ) hψ.2 hψD hpartialZero hpartialBound
    have hrightFubini :=
      GKEK.Internal.Cauchy.stationary_mul_setIntegral_eq_integral_slices
        (fun x : Phase d => G x i) hGILoc ψ hψMeas (tsupport ψ) hψ.2 hψD hψZero hψBound
    have hslice (t : ℝ) :
        ∫ x in D, w x * GKEK.spacetimeMomentumPartial ψ i (t, x) ∂volume =
          -∫ x in D, G x i * ψ (t, x) ∂volume := by
      let ψt : Phase d → ℝ := fun x => ψ (t, x)
      have hψtSmooth : ContDiff ℝ ∞ ψt := hψ.1.comp (by fun_prop)
      have hψtSupport : tsupport ψt ⊆ Prod.snd '' tsupport ψ := by
        intro x hx
        have hpull : x ∈ (fun x : Phase d => (t, x)) ⁻¹' tsupport ψ :=
          tsupport_comp_subset_preimage ψ (by fun_prop) hx
        exact ⟨(t, x), hpull, rfl⟩
      have hψtCompact : HasCompactSupport ψt := by
        change IsCompact (tsupport ψt)
        exact (hψ.2.image continuous_snd).of_isClosed_subset
          (isClosed_tsupport (f := ψt)) hψtSupport
      have hψtD : tsupport ψt ⊆ D := by
        intro x hx
        obtain ⟨z, hz, rfl⟩ := hψtSupport hx
        exact (hψD hz).2
      have hweak := hG.2.2.2.2 ψt ⟨hψtSmooth, hψtCompact⟩ hψtD i
      have hpartialSlice (x : Phase d) :
          GKEK.phaseMomentumPartial ψt i x =
            GKEK.spacetimeMomentumPartial ψ i (t, x) := rfl
      calc
        ∫ x in D, w x * GKEK.spacetimeMomentumPartial ψ i (t, x) ∂volume =
            ∫ x in D, w x * GKEK.phaseMomentumPartial ψt i x ∂volume := by
              apply setIntegral_congr_fun hG.1.measurableSet
              intro x hx
              exact congrArg (fun y : ℝ => w x * y) (hpartialSlice x).symm
        _ = -∫ x in D, G x i * ψ (t, x) ∂volume := hweak
    have hspacetimeIdentity :
        (∫ z in I ×ˢ D, w z.2 * GKEK.spacetimeMomentumPartial ψ i z
            ∂(volume.prod volume)) =
          -∫ z in I ×ˢ D, G z.2 i * ψ z ∂(volume.prod volume) := by
      calc
        _ = ∫ t in I, (∫ x in D,
              w x * GKEK.spacetimeMomentumPartial ψ i (t, x) ∂volume) ∂volume :=
              hleftFubini.2.2
        _ = -∫ t in I, (∫ x in D, G x i * ψ (t, x) ∂volume) ∂volume := by
              rw [← integral_neg]
              apply integral_congr_ae
              filter_upwards with t
              exact hslice t
        _ = -∫ z in I ×ˢ D, G z.2 i * ψ z ∂(volume.prod volume) := by
              rw [hrightFubini.2.2]
    simpa only [Measure.volume_eq_prod] using hspacetimeIdentity

end GKEK.Internal.Cauchy

end
