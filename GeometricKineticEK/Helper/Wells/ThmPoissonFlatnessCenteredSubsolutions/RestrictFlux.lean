/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrLemRenormSmoothConvexLimit.KineticTestDerivativeSupports
public import GeometricKineticEK.Foundations.WeakSolutions

/-! # Restriction of the centered Poisson flux inequality -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace GKEK.Internal.Wells

private theorem poissonCenteredRestrictSetIntegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {I O : Set α} (hO : MeasurableSet O) (hIO : I ⊆ O)
    (F : α → ℝ) (hF : ∀ x ∈ O \ I, F x = 0) :
    ∫ x in O, F x ∂μ = ∫ x in I, F x ∂μ :=
  setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hO hIO hF

private theorem poissonCenteredRestrictPartialEqGradP {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d) :
    GKEK.spacetimeMomentumPartial φ i z = GKEK.gradP φ z i := by
  change fderiv ℝ (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p
      (EuclideanSpace.single i 1) =
    gradient (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p i
  calc
    _ = inner ℝ
        (gradient (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p)
        (EuclideanSpace.single i 1) := inner_gradient_left.symm
    _ = _ := by rw [EuclideanSpace.inner_single_right]; simp

private theorem poissonCenteredRestrictWeakGradient {d : ℕ}
    {I O : Set (ℝ × GKEK.Phase d)} (hI : IsOpen I) (hIO : I ⊆ O)
    {u : ℝ × GKEK.Phase d → ℝ} {G : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn O u G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn I u G := by
  rcases hG with ⟨hO, hGmeas, huLoc, hGLoc, htest⟩
  refine ⟨hI, hGmeas.mono_measure (Measure.restrict_mono_set volume hIO), ?_, ?_, ?_⟩
  · intro K hK hKI
    exact huLoc K hK (hKI.trans hIO)
  · intro K hK hKI
    exact hGLoc K hK (hKI.trans hIO)
  · intro φ hφ hφI i
    have hφO : tsupport φ ⊆ O := hφI.trans hIO
    have hid := htest φ hφ hφO i
    have hleft := poissonCenteredRestrictSetIntegral (μ := volume) hO.measurableSet hIO
        (fun z => u z * GKEK.spacetimeMomentumPartial φ i z) (by
          intro z hz
          have hzφ : z ∉ tsupport φ := fun hz' => hz.2 (hφI hz')
          have hderivs :=
            GKEK.Internal.Regularity.kinetic_test_derivative_supports hφ.1
          have hpartial : GKEK.spacetimeMomentumPartial φ i z = 0 := by
            rw [poissonCenteredRestrictPartialEqGradP]
            have hgrad : GKEK.gradP φ z = 0 := by
              by_contra hne
              exact hzφ (hderivs.2.2
                (subset_tsupport _ (Function.mem_support.2 hne)))
            simp [hgrad]
          rw [hpartial, mul_zero])
    have hright := poissonCenteredRestrictSetIntegral (μ := volume) hO.measurableSet hIO
        (fun z => G z i * φ z) (by
          intro z hz
          have hzφ : z ∉ tsupport φ := fun hz' => hz.2 (hφI hz')
          have hφzero : φ z = 0 := by
            by_contra hne
            exact hzφ (subset_tsupport φ (Function.mem_support.2 hne))
          rw [hφzero, mul_zero])
    calc
      ∫ z in I, u z * GKEK.spacetimeMomentumPartial φ i z ∂volume =
          ∫ z in O, u z * GKEK.spacetimeMomentumPartial φ i z ∂volume := hleft.symm
      _ = -∫ z in O, G z i * φ z ∂volume := hid
      _ = -∫ z in I, G z i * φ z ∂volume := by rw [hright]

/-- **The centered subsolutions step in the proof of Theorem (thm:poisson-flatness)** (derivative
support follows ). Restrict a weak subsolution to an open set whose compactly contained tests lie in
the original domain, keeping its gradient representative, and obtain the gradient's `L²` bound on
the compact carrier. -/
theorem poisson_centered_restrict_flux {d : ℕ}
    (I K O : Set (ℝ × GKEK.Phase d)) (hI : IsOpen I) (hIK : I ⊆ K)
    (hK : IsCompact (closure K)) (hKO : closure K ⊆ O)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S u : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hsub : GKEK.WeakSubsolutionWithGradient O A B S u G)
    (hflux : LocallyIntegrableOn (fun z => A z (G z)) O volume)
    (hlower : LocallyIntegrableOn (fun z => inner ℝ (B z) (G z) + S z) O volume) :
    GKEK.WeakSubsolutionWithGradient I A B S u G ∧
      MemLp G (2 : ℝ≥0∞) (volume.restrict K) := by
  rcases hsub with ⟨hweak, hineq⟩
  have hIO : I ⊆ O := hIK.trans (subset_closure.trans hKO)
  refine ⟨?_, ?_⟩
  · refine ⟨poissonCenteredRestrictWeakGradient hI hIO hweak, ?_⟩
    intro φ hφ hφI hφnonneg
    have hφO : tsupport φ ⊆ O := hφI.trans hIO
    have hderivs := GKEK.Internal.Regularity.kinetic_test_derivative_supports hφ.1
    have _hfluxOnTestSupport :
        IntegrableOn (fun z => A z (G z)) (tsupport φ) volume :=
      hflux.integrableOn_compact_subset hφO hφ.2
    have _hlowerOnTestSupport :
        IntegrableOn (fun z => inner ℝ (B z) (G z) + S z) (tsupport φ) volume :=
      hlower.integrableOn_compact_subset hφO hφ.2
    have hineqO := hineq φ hφ hφO hφnonneg
    have htransport := poissonCenteredRestrictSetIntegral (μ := volume)
        hweak.1.measurableSet hIO
        (fun z => u z * GKEK.kineticTransport φ z) (by
          intro z hz
          have hzφ : z ∉ tsupport φ := fun hz' => hz.2 (hφI hz')
          have hzero : GKEK.kineticTransport φ z = 0 := by
            by_contra hne
            exact hzφ (hderivs.1.2
              (subset_tsupport _ (Function.mem_support.2 hne)))
          rw [hzero, mul_zero])
    have hfluxRestrict := poissonCenteredRestrictSetIntegral (μ := volume)
        hweak.1.measurableSet hIO
        (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) (by
          intro z hz
          have hzφ : z ∉ tsupport φ := fun hz' => hz.2 (hφI hz')
          have hzero : GKEK.gradP φ z = 0 := by
            by_contra hne
            exact hzφ (hderivs.2.2
              (subset_tsupport _ (Function.mem_support.2 hne)))
          simp [hzero])
    have hlowerRestrict := poissonCenteredRestrictSetIntegral (μ := volume)
        hweak.1.measurableSet hIO
        (fun z => (inner ℝ (B z) (G z) + S z) * φ z) (by
          intro z hz
          have hzφ : z ∉ tsupport φ := fun hz' => hz.2 (hφI hz')
          have hzero : φ z = 0 := by
            by_contra hne
            exact hzφ (subset_tsupport φ (Function.mem_support.2 hne))
          simp [hzero])
    calc
      -∫ z in I, u z * GKEK.kineticTransport φ z ∂volume =
          -∫ z in O, u z * GKEK.kineticTransport φ z ∂volume := by rw [htransport]
      _ ≤ -∫ z in O, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume +
          ∫ z in O, (inner ℝ (B z) (G z) + S z) * φ z ∂volume := hineqO
      _ = -∫ z in I, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume +
          ∫ z in I, (inner ℝ (B z) (G z) + S z) * φ z ∂volume := by
            rw [hfluxRestrict, hlowerRestrict]
  · have hGclosure : MemLp G (2 : ℝ≥0∞) (volume.restrict (closure K)) :=
      hweak.2.2.2.1 (closure K) hK hKO
    exact hGclosure.mono_measure (Measure.restrict_mono_set volume subset_closure)

end GKEK.Internal.Wells

end
