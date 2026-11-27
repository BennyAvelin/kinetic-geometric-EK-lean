/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.TimePairingTranslates
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.TimeTestTranslate
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.TestOperatorData
public import GeometricKineticEK.Helper.Wells.EqThermalRescaled.TestDerivatives

/-!
# Time mollification of the ordinary parabolic equation
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace GKEK.Internal.Cauchy

private theorem cauchyTimeEquation_continuousCompactSupport_bound
    {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B := by
  obtain ⟨B₀, hB₀⟩ := hfc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max B₀ 0, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hB₀ x hx).trans (le_max_left _ _)
  · have hzero : f x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hx'
      exact hx hx'
    simp [hzero]

/-- A step in the proof of equation (ca:eq:kinetic-mollified-equation): time convolution preserves
the ordinary parabolic weak equation, with the vector flux convolved in time as well. -/
theorem ordinaryParabolicPairing_timeMollify {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (direction : GKEK.KineticOperatorDirection)
    (I : Set ℝ) (D D' : Set (Phase d)) (hD' : IsOpen D') (hD'D : D' ⊆ D)
    (hLip : LocallyLipschitzOn (GKEK.projQ D') U)
    (u s : ℝ × Phase d → ℝ) (F : ℝ × Phase d → Pos d) (c : ℝ)
    (hu : LocallyIntegrableOn u (I ×ˢ D') (volume.prod volume))
    (hs : LocallyIntegrableOn s (I ×ˢ D') (volume.prod volume))
    (hF : LocallyIntegrableOn F (I ×ˢ D') (volume.prod volume))
    (hEq : ∀ a, GKEK.IsSmoothCompactTimePhaseTest a → tsupport a ⊆ I ×ˢ D' →
      GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε u a =
        (∫ z in I ×ˢ D, s z * a z ∂(volume.prod volume)) -
          c * ∫ z in I ×ˢ D, inner ℝ (F z) (GKEK.gradP a z)
            ∂(volume.prod volume))
    (θ : ℝ → ℝ) (hθ : Continuous θ) (hθc : HasCompactSupport θ)
    (J : Set ℝ) (hJI : J ⊆ I)
    (hshift : ∀ t ∈ J, ∀ a ∈ tsupport θ, t - a ∈ I)
    (ψ : ℝ × Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ J ×ˢ D') :
    GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε
        (fun z => spacetimeTimeMollify θ u z.1 z.2) ψ =
      (∫ z in I ×ˢ D, spacetimeTimeMollify θ s z.1 z.2 * ψ z
          ∂(volume.prod volume)) -
        c * ∫ z in I ×ˢ D,
          inner ℝ (∫ a, θ (z.1-a) • F (a,z.2) ∂volume)
            (GKEK.gradP ψ z) ∂(volume.prod volume) := by
  classical
  let testOperator : (ℝ × Phase d → ℝ) → ℝ × Phase d → ℝ := fun f z =>
    -GKEK.dT f z - GKEK.spacetimeLebesgueAdjointFor direction U γ ε f z
  let P : ℝ × Phase d → ℝ := testOperator ψ
  let ψshift : ℝ → ℝ × Phase d → ℝ := fun a z => ψ (z.1 + a, z.2)
  let Lmul : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let Linner : Pos d →L[ℝ] Pos d →L[ℝ] ℝ := innerSL ℝ
  have htestData := GKEK.Internal.Cauchy.parabolicLebesgueTestOperators_compactData
    U γ ε hγ hε direction D' hD' hLip ψ hψ (by
      intro z hz
      exact mem_prod.mpr ⟨mem_univ _, (mem_prod.mp (hψD hz)).2⟩)
  have hPstrong : StronglyMeasurable P := by
    simpa [P, testOperator, GKEK.spacetimeLebesgueAdjointFor] using htestData.2.1
  have hPsupport : tsupport P ⊆ tsupport ψ := by
    simpa [P, testOperator, GKEK.spacetimeLebesgueAdjointFor] using htestData.2.2.2.1
  have hPbound : ∃ B : ℝ, ∀ z, ‖P z‖ ≤ B := by
    obtain ⟨B, hB⟩ := htestData.2.2.2.2
    refine ⟨B, ?_⟩
    intro z
    simpa [P, testOperator, GKEK.spacetimeLebesgueAdjointFor] using (hB z).2
  obtain ⟨Bψ, hBψ⟩ :=
    cauchyTimeEquation_continuousCompactSupport_bound hψ.1.continuous hψ.2
  have hψstrong : StronglyMeasurable ψ := hψ.1.continuous.stronglyMeasurable
  have hgradData := GKEK.Internal.Wells.thermal_test_derivatives ψ hψ.1
  have hgradCont : Continuous (GKEK.gradP ψ) := hgradData.2.2.1.1.continuous
  have hgradSupport : tsupport (GKEK.gradP ψ) ⊆ tsupport ψ := hgradData.2.2.1.2
  have hgradStrong : StronglyMeasurable (GKEK.gradP ψ) := hgradCont.stronglyMeasurable
  have hgradCompact : HasCompactSupport (GKEK.gradP ψ) := by
    change IsCompact (tsupport (GKEK.gradP ψ))
    exact hψ.2.of_isClosed_subset (isClosed_tsupport _) hgradSupport
  obtain ⟨Bgrad₀, hBgrad₀⟩ := hψ.2.exists_bound_of_continuousOn hgradCont.continuousOn
  let Bgrad : ℝ := max Bgrad₀ 0
  have hBgrad : ∀ z, ‖GKEK.gradP ψ z‖ ≤ Bgrad := by
    intro z
    by_cases hz : z ∈ tsupport (GKEK.gradP ψ)
    · exact (hBgrad₀ z (hgradSupport hz)).trans (le_max_left _ _)
    · have hzero : GKEK.gradP ψ z = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hz'
        exact hz hz'
      simp [hzero, Bgrad]
  have hPcompact : HasCompactSupport P := by
    change IsCompact (tsupport P)
    exact hψ.2.of_isClosed_subset (isClosed_tsupport _) hPsupport
  obtain ⟨BP, hBP⟩ := hPbound
  let rU : ℝ → ℝ := fun a => θ a *
    (∫ z in I ×ˢ D, u z * P (z.1+a,z.2) ∂(volume.prod volume))
  let rS : ℝ → ℝ := fun a => θ a *
    (∫ z in I ×ˢ D, s z * ψ (z.1+a,z.2) ∂(volume.prod volume))
  let rF : ℝ → ℝ := fun a => θ a *
    (∫ z in I ×ˢ D, inner ℝ (F z) (GKEK.gradP ψ (z.1+a,z.2))
      ∂(volume.prod volume))
  have hUtransfer :=
    GKEK.Internal.Cauchy.spacetimeTimeMollify_pairing_translates
      (I := I) (D := D) (D' := D') hD'D θ hθ hθc J hJI hshift
      u hu Lmul P hPstrong hPcompact (hPsupport.trans hψD) BP hBP
  have hStransfer :=
    GKEK.Internal.Cauchy.spacetimeTimeMollify_pairing_translates
      (I := I) (D := D) (D' := D') hD'D θ hθ hθc J hJI hshift
      s hs Lmul ψ hψstrong hψ.2 hψD Bψ hBψ
  have hFtransfer :=
    GKEK.Internal.Cauchy.spacetimeTimeMollify_pairing_translates
      (I := I) (D := D) (D' := D') hD'D θ hθ hθc J hJI hshift
      F hF Linner (GKEK.gradP ψ) hgradStrong hgradCompact
      (hgradSupport.trans hψD) Bgrad hBgrad
  rcases hUtransfer with ⟨_, hUr, hUeq⟩
  rcases hStransfer with ⟨_, hSr, hSeq⟩
  rcases hFtransfer with ⟨_, hFr, hFeq⟩
  have htranslated (a : ℝ) (ha : a ∈ tsupport θ) :
      GKEK.IsSmoothCompactTimePhaseTest (ψshift a) ∧
        tsupport (ψshift a) ⊆ I ×ˢ D' ∧
        ∀ t : ℝ, ∀ x : Phase d,
          GKEK.dT (ψshift a) (t, x) = GKEK.dT ψ (t+a, x) ∧
          GKEK.gradQ (ψshift a) (t, x) = GKEK.gradQ ψ (t+a, x) ∧
          GKEK.gradP (ψshift a) (t, x) = GKEK.gradP ψ (t+a, x) ∧
          GKEK.lapP (ψshift a) (t, x) = GKEK.lapP ψ (t+a, x) := by
    simpa [ψshift] using GKEK.Internal.Cauchy.parabolicTest_timeTranslate
      I J D' a (by
        intro t ht
        exact hshift t ht a ha) ψ hψ hψD
  have hPshift (a : ℝ) (ha : a ∈ tsupport θ) (z : ℝ × Phase d) :
      testOperator (ψshift a) z = P (z.1+a,z.2) := by
    rcases htranslated a ha with ⟨_, _, hderiv⟩
    rcases hderiv z.1 z.2 with ⟨hdt, hq, hp, hlap⟩
    cases direction <;>
      simp [testOperator, P, GKEK.spacetimeLebesgueAdjointFor,
        ψshift, hdt, hq, hp, hlap]
  have hGradShift (a : ℝ) (ha : a ∈ tsupport θ) (z : ℝ × Phase d) :
      GKEK.gradP (ψshift a) z = GKEK.gradP ψ (z.1+a,z.2) := by
    rcases htranslated a ha with ⟨_, _, hderiv⟩
    exact (hderiv z.1 z.2).2.2.1
  have hPairShift (a : ℝ) (ha : a ∈ tsupport θ) :
      GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε u (ψshift a) =
        ∫ z in I ×ˢ D, u z * P (z.1+a,z.2) ∂(volume.prod volume) := by
    unfold GKEK.OrdinaryParabolicTestPairing
    apply integral_congr_ae
    filter_upwards with z
    simpa [testOperator] using congrArg (fun x : ℝ => u z * x) (hPshift a ha z)
  have hShiftEquation (a : ℝ) (ha : a ∈ tsupport θ) :
      (∫ z in I ×ˢ D, u z * P (z.1+a,z.2) ∂(volume.prod volume)) =
        (∫ z in I ×ˢ D, s z * ψ (z.1+a,z.2) ∂(volume.prod volume)) -
          c * ∫ z in I ×ˢ D,
            inner ℝ (F z) (GKEK.gradP ψ (z.1+a,z.2))
              ∂(volume.prod volume) := by
    have hEqShift := hEq (ψshift a) (htranslated a ha).1 (htranslated a ha).2.1
    rw [hPairShift a ha] at hEqShift
    simpa [ψshift, hGradShift a ha] using hEqShift
  have hRpoint (a : ℝ) (ha : a ∈ tsupport θ) :
      rU a = rS a - c * rF a := by
    dsimp [rU, rS, rF]
    rw [hShiftEquation a ha]
    ring
  have hRae : rU =ᵐ[volume] fun a => rS a - c * rF a := by
    filter_upwards with a
    by_cases ha : a ∈ tsupport θ
    · exact hRpoint a ha
    · have hθzero : θ a = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        exact ha
      simp [rU, rS, rF, hθzero]
  have hRintegral : (∫ a, rU a ∂volume) = ∫ a, (rS a - c * rF a) ∂volume :=
    integral_congr_ae hRae
  have hRhsIntegral : (∫ a, rS a ∂volume) - c * ∫ a, rF a ∂volume =
      ∫ a, (rS a - c * rF a) ∂volume := by
    have hFscaled : Integrable (fun a => c * rF a) volume := hFr.const_mul c
    calc
      (∫ a, rS a ∂volume) - c * ∫ a, rF a ∂volume =
          (∫ a, rS a ∂volume) - ∫ a, c * rF a ∂volume := by
            rw [integral_const_mul]
      _ = ∫ a, (rS a - c * rF a) ∂volume :=
        (integral_sub hSr hFscaled).symm
  have hUtransferEq :
      GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε
          (fun z => spacetimeTimeMollify θ u z.1 z.2) ψ =
        ∫ a, rU a ∂volume := by
    simpa [GKEK.OrdinaryParabolicTestPairing, P, testOperator, Lmul,
      spacetimeTimeMollify, mul_comm] using hUeq
  have hStransferEq :
      (∫ z in I ×ˢ D, spacetimeTimeMollify θ s z.1 z.2 * ψ z
          ∂(volume.prod volume)) = ∫ a, rS a ∂volume := by
    simpa [Lmul, rS, spacetimeTimeMollify, mul_comm] using hSeq
  have hFtransferEq :
      (∫ z in I ×ˢ D,
          inner ℝ (∫ a, θ (z.1-a) • F (a,z.2) ∂volume)
            (GKEK.gradP ψ z) ∂(volume.prod volume)) = ∫ a, rF a ∂volume := by
    have hLinner (x y : Pos d) : Linner x y = inner ℝ x y := by
      exact innerSL_apply_apply (𝕜 := ℝ) (E := Pos d) x y
    have hFeqInner := hFeq
    simp only [hLinner] at hFeqInner
    simpa only [rF] using hFeqInner
  calc
    GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε
        (fun z => spacetimeTimeMollify θ u z.1 z.2) ψ =
        ∫ a, rU a ∂volume := hUtransferEq
    _ = ∫ a, (rS a - c * rF a) ∂volume := hRintegral
    _ = (∫ a, rS a ∂volume) - c * ∫ a, rF a ∂volume := hRhsIntegral.symm
    _ = (∫ z in I ×ˢ D, spacetimeTimeMollify θ s z.1 z.2 * ψ z
          ∂(volume.prod volume)) -
        c * ∫ z in I ×ˢ D,
          inner ℝ (∫ a, θ (z.1-a) • F (a,z.2) ∂volume)
            (GKEK.gradP ψ z) ∂(volume.prod volume) := by
      rw [← hStransferEq, ← hFtransferEq]
end GKEK.Internal.Cauchy

end
