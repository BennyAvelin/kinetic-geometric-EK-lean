/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.WeakSolutions
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution.AdjointFluxPairing
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution.CompactForceBound

/-!
# Conversion of the adjoint parabolic pairing to the local kinetic flux equation
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Cauchy

private theorem ordinaryAdjointFluxConversion_phaseQIsOpenMap (d : ℕ) :
    IsOpenMap (Phase.q : Phase d → Pos d) := by
  change IsOpenMap
    (Prod.fst ∘ (WithLp.homeomorphProd (2 : ℝ≥0∞) (Pos d) (Pos d)))
  exact IsOpenMap.comp isOpenMap_fst
    (WithLp.homeomorphProd (2 : ℝ≥0∞) (Pos d) (Pos d)).isOpenMap

private theorem ordinaryAdjointFluxConversion_phaseQContinuous (d : ℕ) :
    Continuous (Phase.q : Phase d → Pos d) := by
  change Continuous
    (Prod.fst ∘ (WithLp.homeomorphProd (2 : ℝ≥0∞) (Pos d) (Pos d)))
  exact continuous_fst.comp
    (WithLp.homeomorphProd (2 : ℝ≥0∞) (Pos d) (Pos d)).continuous

private theorem ordinaryAdjointFluxConversion_phasePContinuous (d : ℕ) :
    Continuous (Phase.p : Phase d → Pos d) := by
  change Continuous
    (Prod.snd ∘ (WithLp.homeomorphProd (2 : ℝ≥0∞) (Pos d) (Pos d)))
  exact continuous_snd.comp
    (WithLp.homeomorphProd (2 : ℝ≥0∞) (Pos d) (Pos d)).continuous

private theorem ordinaryAdjointFluxConversion_measurableGradient {d : ℕ}
    (U : Pos d → ℝ) : Measurable (gradient U) := by
  change Measurable (fun q => (InnerProductSpace.toDual ℝ (Pos d)).symm
    (fderiv ℝ U q))
  exact (InnerProductSpace.toDual ℝ (Pos d)).symm.continuous.measurable.comp
    (measurable_fderiv ℝ U)

private theorem ordinaryAdjointFluxConversion_drift_memLp_top_on_compact {d : ℕ}
    (D : Set (ℝ × Phase d)) (hD : IsOpen D) (U : Pos d → ℝ) (γ : ℝ)
    (hLip : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K) (hKD : K ⊆ D) :
    MemLp (fun z => gradient U z.2.q - γ • z.2.p) ⊤ (volume.restrict K) := by
  let E : Set (Pos d) := Phase.q '' (Prod.snd '' D)
  let Q : Set (Pos d) := Phase.q '' (Prod.snd '' K)
  have hEopen : IsOpen E := by
    exact ordinaryAdjointFluxConversion_phaseQIsOpenMap d _
      (isOpenMap_snd _ hD)
  have hQcompact : IsCompact Q := by
    exact (hK.image continuous_snd).image
      (ordinaryAdjointFluxConversion_phaseQContinuous d)
  have hQE : Q ⊆ E := by
    rintro q ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z.2, ⟨z, hKD hz, rfl⟩, rfl⟩
  obtain ⟨Cgrad, hgrad⟩ :=
    GKEK.Internal.Cauchy.exists_norm_gradient_le_on_compact U E Q hEopen
      hQcompact hQE hLip
  have hpContinuous : Continuous (fun z : ℝ × Phase d => z.2.p) :=
    (ordinaryAdjointFluxConversion_phasePContinuous d).comp continuous_snd
  obtain ⟨Cp₀, hpBound₀⟩ := hK.exists_bound_of_continuousOn hpContinuous.continuousOn
  let Cp : ℝ := max Cp₀ 0
  have hCp : 0 ≤ Cp := le_max_right _ _
  have hpBound : ∀ z ∈ K, ‖z.2.p‖ ≤ Cp := by
    intro z hz
    exact (hpBound₀ z hz).trans (le_max_left _ _)
  let C : ℝ := (Cgrad : ℝ) + |γ| * Cp
  have hC : 0 ≤ C := add_nonneg (by exact_mod_cast Cgrad.2)
    (mul_nonneg (abs_nonneg γ) hCp)
  have hqContinuous : Continuous (fun z : ℝ × Phase d => z.2.q) :=
    (ordinaryAdjointFluxConversion_phaseQContinuous d).comp continuous_snd
  have hBmeas : Measurable (fun z : ℝ × Phase d =>
      gradient U z.2.q - γ • z.2.p) := by
    exact (ordinaryAdjointFluxConversion_measurableGradient U).comp
      hqContinuous.measurable |>.sub (hpContinuous.measurable.const_smul γ)
  have hbound : ∀ z ∈ K,
      ‖gradient U z.2.q - γ • z.2.p‖ ≤ C := by
    intro z hz
    have hq : z.2.q ∈ Q := ⟨z.2, ⟨z, hz, rfl⟩, rfl⟩
    have hgrad' : ‖gradient U z.2.q‖ ≤ (Cgrad : ℝ) := by
      exact_mod_cast hgrad z.2.q hq
    calc
      ‖gradient U z.2.q - γ • z.2.p‖ ≤
          ‖gradient U z.2.q‖ + ‖γ • z.2.p‖ := norm_sub_le _ _
      _ = ‖gradient U z.2.q‖ + |γ| * ‖z.2.p‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (Cgrad : ℝ) + |γ| * Cp :=
        add_le_add hgrad' (mul_le_mul_of_nonneg_left (hpBound z hz) (abs_nonneg γ))
      _ = C := rfl
  apply memLp_top_of_bound (μ := volume.restrict K) hBmeas.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  exact hbound z hz

private theorem ordinaryAdjointFluxConversion_locallyIntegrableInner {d : ℕ}
    (D : Set (ℝ × Phase d)) (hD : IsOpen D) (U : Pos d → ℝ) (γ : ℝ)
    (hLip : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U)
    (G : ℝ × Phase d → Pos d)
    (hG : GKEK.LocallyMemLpOn volume D G) :
    LocallyIntegrableOn
      (fun z => inner ℝ (gradient U z.2.q - γ • z.2.p) (G z)) D volume := by
  rw [MeasureTheory.locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  let μK : Measure (ℝ × Phase d) := volume.restrict K
  have hBmem : MemLp (fun z => gradient U z.2.q - γ • z.2.p) ⊤ μK :=
    ordinaryAdjointFluxConversion_drift_memLp_top_on_compact D hD U γ hLip K hK hKD
  have hGmem : MemLp G 2 μK := hG K hK hKD
  have hInner2 : MemLp (fun z =>
      inner ℝ (gradient U z.2.q - γ • z.2.p) (G z)) 2 μK := by
    refine MemLp.of_bilin (fun x y : Pos d => inner ℝ x y) 1 hBmem hGmem ?_ ?_
    · change Continuous (fun p : Pos d × Pos d => inner ℝ p.1 p.2)
      exact continuous_inner
    · filter_upwards [] with z
      simpa only [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm,
        NNReal.coe_one, one_mul] using
        (norm_inner_le_norm (𝕜 := ℝ)
          (gradient U z.2.q - γ • z.2.p) (G z))
  have hμfinite : μK Set.univ ≠ (∞ : ℝ≥0∞) := by
    simpa [μK] using hK.measure_ne_top
  have hInner1 : MemLp (fun z =>
      inner ℝ (gradient U z.2.q - γ • z.2.p) (G z)) 1 μK :=
    hInner2.mono_exponent_of_measure_support_ne_top
      (fun x hx => (hx (Set.mem_univ x)).elim) hμfinite (by norm_num)
  exact memLp_one_iff_integrable.mp hInner1

private theorem ordinaryAdjointFluxConversion_integrableMulTest {d : ℕ}
    {D : Set (ℝ × Phase d)} (f ψ : ℝ × Phase d → ℝ)
    (hf : LocallyIntegrableOn f D volume)
    (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ D) :
    Integrable (fun z => f z * ψ z) (volume.restrict D) := by
  let K : Set (ℝ × Phase d) := tsupport ψ
  have hKcompact : IsCompact K := by
    simpa [K, HasCompactSupport] using hψ.2
  have hKD : K ⊆ D := by
    simpa [K] using hψD
  have hψzero : ∀ z ∉ K, ψ z = 0 := by
    intro z hz
    apply image_eq_zero_of_notMem_tsupport
    exact hz
  have hψcontinuous : Continuous ψ := hψ.1.continuous
  have hmulK : IntegrableOn (fun z => f z * ψ z) K volume :=
    (hf.integrableOn_compact_subset hKD hKcompact).mul_continuousOn
      hψcontinuous.continuousOn hKcompact
  have hmulVolume : Integrable (fun z => f z * ψ z) volume :=
    hmulK.integrable_of_forall_notMem_eq_zero (by
      intro z hz
      simp [hψzero z hz])
  exact hmulVolume.mono_measure Measure.restrict_le_self

private theorem ordinaryAdjointFluxConversion_integral_add {d : ℕ}
    {D : Set (ℝ × Phase d)} (hD : IsOpen D) (f g ψ : ℝ × Phase d → ℝ)
    (hf : LocallyIntegrableOn f D volume) (hg : LocallyIntegrableOn g D volume)
    (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ D) :
    (∫ z in D, (f z + g z) * ψ z ∂volume) =
      (∫ z in D, f z * ψ z ∂volume) + (∫ z in D, g z * ψ z ∂volume) := by
  have hfi := ordinaryAdjointFluxConversion_integrableMulTest f ψ hf hψ hψD
  have hgi := ordinaryAdjointFluxConversion_integrableMulTest g ψ hg hψ hψD
  calc
    (∫ z in D, (f z + g z) * ψ z ∂volume) =
        ∫ z in D, f z * ψ z + g z * ψ z ∂volume := by
          apply setIntegral_congr_fun hD.measurableSet
          intro z hz
          ring
    _ = _ := integral_add hfi hgi

private theorem ordinaryAdjointFluxConversion_prodVolume_integral {d : ℕ}
    (D : Set (ℝ × Phase d)) (f : ℝ × Phase d → ℝ) :
    (∫ z in D, f z ∂(volume.prod volume)) = ∫ z in D, f z ∂volume := by
  rw [← Measure.volume_eq_prod]

/-- The operator substitution step in the proof of Lemma (ca:lem:kinetic-local-estimates); converts
the ordinary adjoint pairing to the local kinetic flux equation and its distributional inequality
forms. -/
theorem ordinaryParabolicPairing_adjoint_flux_conversions {d : ℕ}
    {D : Set (ℝ × Phase d)} (U : Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U)
    (u s : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hs : LocallyIntegrableOn s D volume)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn D u G) :
    let B : ℝ × Phase d → Pos d := fun z => gradient U z.2.q - γ • z.2.p
    ((∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D →
        GKEK.OrdinaryParabolicTestPairing .adjoint D U γ ε u ψ =
          ∫ z in D, s z * ψ z ∂(volume.prod volume)) ↔
      GKEK.KineticLocalWeakEquation D γ ε B s u G) ∧
    ∀ (kind : GKEK.DistributionInequalityKind) (ψ : ℝ × Phase d → ℝ),
      GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D →
      (kind.Holds (GKEK.OrdinaryParabolicTestPairing .adjoint D U γ ε u ψ)
        (∫ z in D, s z * ψ z ∂(volume.prod volume)) ↔
       kind.Holds
        (-∫ z in D, u z * GKEK.kineticTransport ψ z ∂volume)
        (-γ * ε * (∫ z in D, inner ℝ (G z) (GKEK.gradP ψ z) ∂volume) +
          ∫ z in D, (inner ℝ (B z) (G z) + s z) * ψ z ∂volume)) := by
  let B : ℝ × Phase d → Pos d := fun z => gradient U z.2.q - γ • z.2.p
  have hDrift : LocallyIntegrableOn
      (fun z => inner ℝ (B z) (G z)) D volume := by
    exact ordinaryAdjointFluxConversion_locallyIntegrableInner D hG.1 U γ hLip G
      hG.2.2.2.1
  refine ⟨?_, ?_⟩
  · constructor
    · intro hpair
      refine ⟨hG, hDrift, hs, ?_⟩
      intro ψ hψ hψD
      have hpairId :=
        GKEK.Internal.Cauchy.ordinaryParabolicPairing_adjoint_eq_kineticFlux
          U γ ε hγ hε hLip u G hG ψ hψ hψD
      have hsource := ordinaryAdjointFluxConversion_prodVolume_integral D
        (fun z => s z * ψ z)
      have hsum := ordinaryAdjointFluxConversion_integral_add hG.1
        (fun z => inner ℝ (B z) (G z)) s ψ hDrift hs hψ hψD
      have hgiven := hpair ψ hψ hψD
      rw [hpairId, hsource] at hgiven
      linear_combination hgiven - hsum
    · intro heq ψ hψ hψD
      have hpairId :=
        GKEK.Internal.Cauchy.ordinaryParabolicPairing_adjoint_eq_kineticFlux
          U γ ε hγ hε hLip u G hG ψ hψ hψD
      have hsource := ordinaryAdjointFluxConversion_prodVolume_integral D
        (fun z => s z * ψ z)
      have hsum := ordinaryAdjointFluxConversion_integral_add hG.1
        (fun z => inner ℝ (B z) (G z)) s ψ hDrift hs hψ hψD
      have hflux := heq.2.2.2 ψ hψ hψD
      have hvolume :
          GKEK.OrdinaryParabolicTestPairing .adjoint D U γ ε u ψ =
            ∫ z in D, s z * ψ z ∂volume := by
        rw [hpairId]
        linear_combination hflux + hsum
      exact hvolume.trans hsource.symm
  · intro kind ψ hψ hψD
    have hpairId :=
      GKEK.Internal.Cauchy.ordinaryParabolicPairing_adjoint_eq_kineticFlux
        U γ ε hγ hε hLip u G hG ψ hψ hψD
    have hsource := ordinaryAdjointFluxConversion_prodVolume_integral D
      (fun z => s z * ψ z)
    have hsum := ordinaryAdjointFluxConversion_integral_add hG.1
      (fun z => inner ℝ (B z) (G z)) s ψ hDrift hs hψ hψD
    cases kind with
    | subsolution =>
        dsimp [GKEK.DistributionInequalityKind.Holds]
        constructor <;> intro h <;> linarith [h, hpairId, hsource, hsum]
    | supersolution =>
        dsimp [GKEK.DistributionInequalityKind.Holds]
        constructor <;> intro h <;> linarith [h, hpairId, hsource, hsum]

end GKEK.Internal.Cauchy

end
