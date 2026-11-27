/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessCenteredSubsolutions.PositivePartEquation
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessCenteredSubsolutions.RestrictFlux

/-! # Cylinder truncations for centered Poisson subsolutions -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
set_option linter.style.haveILetI false

namespace GKEK.Internal.Wells

@[fun_prop]
private theorem poissonCenteredPhaseQContinuous {d : ℕ} :
    Continuous (GKEK.Phase.q (d := d)) := by
  change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.fst x)
  exact WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)

@[fun_prop]
private theorem poissonCenteredPhasePContinuous {d : ℕ} :
    Continuous (GKEK.Phase.p (d := d)) := by
  change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.snd x)
  exact WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)

private theorem poissonCenteredKineticCylinder_measurableSet {d : ℕ}
    (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    MeasurableSet (GKEK.kineticCylinder r hr z₀) := by
  have hq : Measurable fun z : ℝ × GKEK.Phase d =>
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ := by
    fun_prop
  have hp : Measurable fun z : ℝ × GKEK.Phase d => ‖z.2.p - z₀.2.p‖ := by
    fun_prop
  dsimp [GKEK.kineticCylinder]
  measurability

private theorem poissonCenteredKineticOpenCylinder_isOpen {d : ℕ}
    (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    IsOpen (GKEK.kineticOpenCylinder r hr z₀) := by
  have ht : Continuous fun z : ℝ × GKEK.Phase d => z.1 := continuous_fst
  have hq : Continuous fun z : ℝ × GKEK.Phase d =>
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ := by
    fun_prop
  have hp : Continuous fun z : ℝ × GKEK.Phase d => ‖z.2.p - z₀.2.p‖ := by
    fun_prop
  have hset : GKEK.kineticOpenCylinder r hr z₀ =
      {z : ℝ × GKEK.Phase d | z₀.1 - r ^ 2 < z.1} ∩
        ({z | z.1 < z₀.1} ∩
          ({z | ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3} ∩
            {z | ‖z.2.p - z₀.2.p‖ < r})) := by
    ext z
    simp [GKEK.kineticOpenCylinder, Set.mem_inter_iff]
  rw [hset]
  exact (isOpen_lt continuous_const ht).inter
    ((isOpen_lt ht continuous_const).inter
      ((isOpen_lt hq continuous_const).inter (isOpen_lt hp continuous_const)))

private theorem poissonCenteredOpenCylinder_subset_cylinder {d : ℕ}
    (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    GKEK.kineticOpenCylinder r hr z₀ ⊆ GKEK.kineticCylinder r hr z₀ := by
  intro z hz
  rcases hz with ⟨ht₀, ht₁, hq, hp⟩
  exact ⟨ht₀, le_of_lt ht₁, hq, hp⟩

private theorem poissonCenteredMaxMaxSub {a C : ℝ} (hC : 0 ≤ C) :
    max (max a 0 - C) 0 = max (a - C) 0 := by
  by_cases ha : a ≤ 0
  · simp [max_eq_right ha, max_eq_right (show -C ≤ 0 by linarith),
      max_eq_right (show a - C ≤ 0 by linarith)]
  · have ha' : 0 < a := lt_of_not_ge ha
    simp [max_eq_left (le_of_lt ha')]

private theorem poissonCenteredTruncationFluxLocallyIntegrable {d : ℕ}
    (O : Set (ℝ × GKEK.Phase d)) (hO : IsOpen O) (γ : ℝ)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (hBmeas : Measurable B)
    (Bstar : ℝ) (hB : ∀ᵐ z ∂volume.restrict O, ‖B z‖ ≤ Bstar)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.LocallyMemLpOn volume O G) :
    LocallyIntegrableOn
        (fun z => (γ • ContinuousLinearMap.id ℝ (GKEK.Pos d)) (G z)) O volume ∧
      LocallyIntegrableOn (fun z => inner ℝ (B z) (G z)) O volume := by
  have hflux : LocallyIntegrableOn (fun z => γ • G z) O volume :=
    (locallyIntegrableOn_iff hO.isLocallyClosed).2 fun J hJO hJ => by
      let μJ := volume.restrict J
      have hGJ : MemLp G (2 : ℝ≥0∞) μJ := hG J hJ hJO
      have hJfinite : volume J < (∞ : ℝ≥0∞) := hJ.measure_lt_top
      have hBglobal : ∀ᵐ z ∂volume, z ∈ O → ‖B z‖ ≤ Bstar :=
        (ae_restrict_iff' hO.measurableSet).1 hB
      have hBboundJ : ∀ᵐ z ∂μJ, ‖B z‖ ≤ max Bstar 0 :=
        (ae_restrict_iff' hJ.measurableSet).2 <| hBglobal.mono fun z hz =>
          fun hzJ => (hz (hJO hzJ)).trans (le_max_left Bstar 0)
      letI instPoissonCenteredTruncationsFiniteMeasureJ : IsFiniteMeasure μJ := by
        exact ⟨by simpa [μJ] using hJfinite⟩
      have hfluxJ : MemLp (fun z => γ • G z) (2 : ℝ≥0∞) μJ := hGJ.const_smul γ
      have hfluxJ₁ : MemLp (fun z => γ • G z) 1 μJ :=
        hfluxJ.mono_exponent (by norm_num)
      exact memLp_one_iff_integrable.mp hfluxJ₁
  have hlower : LocallyIntegrableOn (fun z => inner ℝ (B z) (G z)) O volume :=
    (locallyIntegrableOn_iff hO.isLocallyClosed).2 fun J hJO hJ => by
      let μJ := volume.restrict J
      have hGJ : MemLp G (2 : ℝ≥0∞) μJ := hG J hJ hJO
      have hBglobal : ∀ᵐ z ∂volume, z ∈ O → ‖B z‖ ≤ Bstar :=
        (ae_restrict_iff' hO.measurableSet).1 hB
      have hBboundJ : ∀ᵐ z ∂μJ, ‖B z‖ ≤ max Bstar 0 :=
        (ae_restrict_iff' hJ.measurableSet).2 <| hBglobal.mono fun z hz =>
          fun hzJ => (hz (hJO hzJ)).trans (le_max_left Bstar 0)
      have hBmeasJ : AEStronglyMeasurable B μJ :=
        hBmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
      have hBJ : MemLp B ⊤ μJ := memLp_top_of_bound hBmeasJ (max Bstar 0) hBboundJ
      have hlowerJ : MemLp (fun z => inner ℝ (B z) (G z)) (2 : ℝ≥0∞) μJ := by
        apply MemLp.of_bilin (inner ℝ) 2 hBJ hGJ continuous_inner
        filter_upwards with z
        calc
          ‖inner ℝ (B z) (G z)‖₊ ≤ ‖B z‖₊ * ‖G z‖₊ :=
            nnNorm_inner_le_nnNorm (𝕜 := ℝ) (B z) (G z)
          _ ≤ 2 * ‖B z‖₊ * ‖G z‖₊ := by
            calc
              ‖B z‖₊ * ‖G z‖₊ =
                  (1 : NNReal) * ‖B z‖₊ * ‖G z‖₊ := by simp
              _ ≤ 2 * ‖B z‖₊ * ‖G z‖₊ := by gcongr; norm_num
      have hJfinite : volume J < (∞ : ℝ≥0∞) := hJ.measure_lt_top
      letI instPoissonCenteredTruncationsFiniteMeasureJ : IsFiniteMeasure μJ := by
        exact ⟨by simpa [μJ] using hJfinite⟩
      exact memLp_one_iff_integrable.mp (hlowerJ.mono_exponent (by norm_num))
  change LocallyIntegrableOn (fun z => γ • G z) O volume at hflux
  exact ⟨hflux, hlower⟩

/-- **The centered subsolutions step in the proof of Theorem (thm:poisson-flatness)**. Positive
parts of a continuous weak solution with nonpositive constant source are zero-source upper
subsolutions on the kinetic cylinder, including all nonnegative level truncations. -/
theorem poisson_centered_cylinder_truncations {d : ℕ}
    (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d)
    (O : Set (ℝ × GKEK.Phase d))
    (hK : IsCompact (closure (GKEK.kineticCylinder r hr z₀)))
    (hKO : closure (GKEK.kineticCylinder r hr z₀) ⊆ O)
    (γ : ℝ) (hγ : 0 < γ)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (hBmeas : Measurable B)
    (Bstar : ℝ) (hB : ∀ᵐ z ∂volume.restrict O, ‖B z‖ ≤ Bstar)
    (u : ℝ × GKEK.Phase d → ℝ) (hu : ContinuousOn u O)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (s : ℝ) (hs : s ≤ 0)
    (heq : GKEK.KineticLocalWeakEquation O γ 1 B (fun _ => s) u G) :
    GKEK.IsKineticCylinderUpperBoundSubsolution r hr z₀ γ 1 B
      (fun z => max (u z) 0) := by
  let I := GKEK.kineticOpenCylinder r hr z₀
  let K := GKEK.kineticCylinder r hr z₀
  let A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d :=
    fun _ => γ • ContinuousLinearMap.id ℝ (GKEK.Pos d)
  let uplus : ℝ × GKEK.Phase d → ℝ := fun z => max (u z) 0
  have hI : IsOpen I := poissonCenteredKineticOpenCylinder_isOpen r hr z₀
  have hIK : I ⊆ K := poissonCenteredOpenCylinder_subset_cylinder r hr z₀
  have hKO' : closure K ⊆ O := hKO
  have hKsubO : K ⊆ O := subset_closure.trans hKO'
  have hO : IsOpen O := heq.1.1
  have hplus0 : GKEK.IsWeakSubsolution O A B (fun _ => 0) uplus := by
    simpa [A, uplus, mul_one, sub_zero] using
      GKEK.Internal.Wells.poisson_centered_positive_part_equation
        O γ hγ B hBmeas Bstar hB u G s hs heq 0
  obtain ⟨G₀, hsub₀⟩ := hplus0
  have hloc₀ := poissonCenteredTruncationFluxLocallyIntegrable O hO γ B hBmeas Bstar hB
    G₀ hsub₀.1.2.2.2.1
  have hrestrict₀ := GKEK.Internal.Wells.poisson_centered_restrict_flux
    I K O hI hIK hK hKO' A B (fun _ => 0) uplus G₀ hsub₀
    hloc₀.1 (by simpa using hloc₀.2)
  rcases hrestrict₀ with ⟨hsubI₀, hG₀K⟩
  have huplusCont : ContinuousOn uplus O := by
    intro z hz
    exact (hu z hz).max continuousWithinAt_const
  have huplusAEM : AEStronglyMeasurable uplus (volume.restrict K) :=
    huplusCont.aestronglyMeasurable hO.measurableSet |>.mono_measure
      (Measure.restrict_mono_set volume hKsubO)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (huplusCont.mono hKO')
  have huplusBound : ∀ᵐ z ∂volume.restrict K, ‖uplus z‖ ≤ M := by
    filter_upwards [ae_restrict_mem (poissonCenteredKineticCylinder_measurableSet r hr z₀)]
      with z hz
    exact hM z (subset_closure hz)
  have huplusTop : GKEK.EssentiallyBoundedOn volume K uplus :=
    memLp_top_of_bound huplusAEM M huplusBound
  have hBglobal : ∀ᵐ z ∂volume, z ∈ O → ‖B z‖ ≤ Bstar :=
    (ae_restrict_iff' hO.measurableSet).1 hB
  have hBboundK : ∀ᵐ z ∂volume.restrict K, ‖B z‖ ≤ max Bstar 0 :=
    (ae_restrict_iff' (poissonCenteredKineticCylinder_measurableSet r hr z₀)).2 <|
      hBglobal.mono fun z hz => fun hzK =>
        (hz (hKsubO hzK)).trans (le_max_left Bstar 0)
  have hBmeasK : AEStronglyMeasurable B (volume.restrict K) :=
    hBmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hBtopK : GKEK.EssentiallyBoundedVectorOn volume K B :=
    memLp_top_of_bound hBmeasK (max Bstar 0) hBboundK
  refine ⟨?_, ⟨G₀, ?_⟩⟩
  · filter_upwards with z
    exact le_max_right (u z) 0
  · refine ⟨?_, huplusTop, hG₀K, hBtopK, ?_⟩
    · simpa [A, mul_one, uplus] using hsubI₀
    · intro C hC
      have hplusC := GKEK.Internal.Wells.poisson_centered_positive_part_equation
        O γ hγ B hBmeas Bstar hB u G s hs heq C
      obtain ⟨G_C, hsub_C⟩ := hplusC
      have hloc_C := poissonCenteredTruncationFluxLocallyIntegrable O hO γ B hBmeas Bstar hB
        G_C hsub_C.1.2.2.2.1
      have hrestrict_C := GKEK.Internal.Wells.poisson_centered_restrict_flux
        I K O hI hIK hK hKO' A B (fun _ => 0) (fun z => max (u z - C) 0)
        G_C hsub_C hloc_C.1 (by simpa using hloc_C.2)
      rcases hrestrict_C with ⟨hsubI_C, hG_CK⟩
      exact ⟨G_C, by
        simpa [A, mul_one, uplus, poissonCenteredMaxMaxSub hC] using hsubI_C,
        hG_CK⟩

end GKEK.Internal.Wells

end
