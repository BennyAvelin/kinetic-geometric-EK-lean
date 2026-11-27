/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.WeakSolutions
public import GeometricKineticEK.Helper.Wells.EqThermalRescaled.TestDerivatives
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution.MomentumDivergenceIBP
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution.MomentumForceIBP
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution.MomentumLaplacianIBP

/-!
# Adjoint flux pairing for local kinetic estimates
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cauchy

private theorem ordinaryAdjointFluxPhaseQIsOpenMap (d : ℕ) :
    IsOpenMap (Phase.q : Phase d → Pos d) := by
  change IsOpenMap
    (Prod.fst ∘ (WithLp.homeomorphProd (2 : ℝ≥0∞) (Pos d) (Pos d)))
  exact IsOpenMap.comp isOpenMap_fst
    (WithLp.homeomorphProd (2 : ℝ≥0∞) (Pos d) (Pos d)).isOpenMap

private theorem ordinaryAdjointFluxPhaseQContinuous (d : ℕ) :
    Continuous (Phase.q : Phase d → Pos d) := by
  change Continuous
    (Prod.fst ∘ (WithLp.homeomorphProd (2 : ℝ≥0∞) (Pos d) (Pos d)))
  exact continuous_fst.comp
    (WithLp.homeomorphProd (2 : ℝ≥0∞) (Pos d) (Pos d)).continuous

private theorem ordinaryAdjointFluxPhasePContinuous (d : ℕ) :
    Continuous (Phase.p : Phase d → Pos d) := by
  change Continuous
    (Prod.snd ∘ (WithLp.homeomorphProd (2 : ℝ≥0∞) (Pos d) (Pos d)))
  exact continuous_snd.comp
    (WithLp.homeomorphProd (2 : ℝ≥0∞) (Pos d) (Pos d)).continuous

private theorem ordinaryAdjointFluxConfigurationProjectionOpen {d : ℕ}
    (D : Set (ℝ × Phase d)) (hD : IsOpen D) :
    IsOpen (Phase.q '' (Prod.snd '' D)) := by
  exact ordinaryAdjointFluxPhaseQIsOpenMap d (Prod.snd '' D) (isOpenMap_snd _ hD)

private theorem ordinaryAdjointFluxMeasurableGradient {d : ℕ} (U : Pos d → ℝ) :
    Measurable (gradient U) := by
  change Measurable (fun q => (InnerProductSpace.toDual ℝ (Pos d)).symm
    (fderiv ℝ U q))
  exact (InnerProductSpace.toDual ℝ (Pos d)).symm.continuous.measurable.comp
    (measurable_fderiv ℝ U)

set_option linter.style.haveILetI false in
private theorem ordinaryAdjointFlux_integrableMulBoundedOnCompact {d : ℕ}
    {D K : Set (ℝ × Phase d)} (f g : ℝ × Phase d → ℝ)
    (hf : GKEK.LocallyMemLpOn volume D f)
    (hK : IsCompact K) (hKD : K ⊆ D)
    (hg : Measurable g) (C : ℝ)
    (hgbound : ∀ z ∈ K, ‖g z‖ ≤ C)
    (hzero : ∀ z ∉ K, g z = 0) :
    Integrable (fun z => f z * g z) (volume.restrict D) := by
  let μK : Measure (ℝ × Phase d) := volume.restrict K
  letI ordinaryAdjointFluxPairingFiniteScalarSupport : IsFiniteMeasure μK := by
    refine ⟨?_⟩
    simpa [μK] using hK.measure_lt_top
  have hfK : MemLp f 2 μK := hf K hK hKD
  have hgboundAE : ∀ᵐ z ∂μK, ‖g z‖ ≤ C := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact hgbound z hz
  have hgTop : MemLp g ⊤ μK :=
    MeasureTheory.memLp_top_of_bound hg.aestronglyMeasurable C hgboundAE
  have hprod2 : MemLp (fun z => f z * g z) 2 μK := hfK.mul hgTop
  have hprod1 : MemLp (fun z => f z * g z) 1 μK :=
    hprod2.mono_exponent (by norm_num)
  have hprodK : Integrable (fun z => f z * g z) μK :=
    memLp_one_iff_integrable.mp hprod1
  have hprodOn : IntegrableOn (fun z => f z * g z) K volume := hprodK
  have hprodVolume : Integrable (fun z => f z * g z) volume := by
    apply hprodOn.integrable_of_forall_notMem_eq_zero
    intro z hz
    simp [hzero z hz]
  exact hprodVolume.mono_measure Measure.restrict_le_self

private theorem ordinaryAdjointFlux_integrableMulContinuous {d : ℕ}
    {D K : Set (ℝ × Phase d)} (f g : ℝ × Phase d → ℝ)
    (hf : GKEK.LocallyMemLpOn volume D f)
    (hK : IsCompact K) (hKD : K ⊆ D)
    (hg : Continuous g) (hzero : ∀ z ∉ K, g z = 0) :
    Integrable (fun z => f z * g z) (volume.restrict D) := by
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  let C : ℝ := max C₀ 0
  have hbound : ∀ z ∈ K, ‖g z‖ ≤ C := by
    intro z hz
    exact (hC₀ z hz).trans (le_max_left _ _)
  exact ordinaryAdjointFlux_integrableMulBoundedOnCompact f g hf hK hKD
    hg.measurable C hbound hzero

set_option linter.style.haveILetI false in
private theorem ordinaryAdjointFlux_integrableInnerBoundedOnCompact {d : ℕ}
    {D K : Set (ℝ × Phase d)} (G H : ℝ × Phase d → Pos d)
    (hG : GKEK.LocallyMemLpOn volume D G)
    (hK : IsCompact K) (hKD : K ⊆ D)
    (hH : Measurable H) (C : ℝ)
    (hHbound : ∀ z ∈ K, ‖H z‖ ≤ C)
    (hzero : ∀ z ∉ K, H z = 0) :
    Integrable (fun z => inner ℝ (G z) (H z)) (volume.restrict D) := by
  let μK : Measure (ℝ × Phase d) := volume.restrict K
  letI ordinaryAdjointFluxPairingFiniteInnerSupport : IsFiniteMeasure μK := by
    refine ⟨?_⟩
    simpa [μK] using hK.measure_lt_top
  have hGK : MemLp G 2 μK := hG K hK hKD
  have hHboundAE : ∀ᵐ z ∂μK, ‖H z‖ ≤ C := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact hHbound z hz
  have hHTop : MemLp H ⊤ μK :=
    MeasureTheory.memLp_top_of_bound hH.aestronglyMeasurable C hHboundAE
  have hnorm : MemLp (fun z => ‖G z‖ * ‖H z‖) 2 μK := hGK.norm.mul hHTop.norm
  have hinner2 : MemLp (fun z => inner ℝ (G z) (H z)) 2 μK := by
    apply hnorm.of_le (hGK.aestronglyMeasurable.inner hHTop.aestronglyMeasurable)
    filter_upwards with z
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using
      abs_real_inner_le_norm (G z) (H z)
  have hinner1 : MemLp (fun z => inner ℝ (G z) (H z)) 1 μK :=
    hinner2.mono_exponent (by norm_num)
  have hinnerK : Integrable (fun z => inner ℝ (G z) (H z)) μK :=
    memLp_one_iff_integrable.mp hinner1
  have hinnerOn : IntegrableOn (fun z => inner ℝ (G z) (H z)) K volume := hinnerK
  have hinnerVolume : Integrable (fun z => inner ℝ (G z) (H z)) volume := by
    apply hinnerOn.integrable_of_forall_notMem_eq_zero
    intro z hz
    simp [hzero z hz]
  exact hinnerVolume.mono_measure Measure.restrict_le_self

private theorem ordinaryAdjointFlux_integrableInnerContinuous {d : ℕ}
    {D K : Set (ℝ × Phase d)} (G H : ℝ × Phase d → Pos d)
    (hG : GKEK.LocallyMemLpOn volume D G)
    (hK : IsCompact K) (hKD : K ⊆ D)
    (hH : Continuous H) (hzero : ∀ z ∉ K, H z = 0) :
    Integrable (fun z => inner ℝ (G z) (H z)) (volume.restrict D) := by
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hH.continuousOn
  let C : ℝ := max C₀ 0
  have hbound : ∀ z ∈ K, ‖H z‖ ≤ C := by
    intro z hz
    exact (hC₀ z hz).trans (le_max_left _ _)
  exact ordinaryAdjointFlux_integrableInnerBoundedOnCompact G H hG hK hKD
    hH.measurable C hbound hzero

/-- The operator substitution step in the proof of Lemma (ca:lem:kinetic-local-estimates); the
ordinary adjoint pairing equals its kinetic flux form. -/
theorem ordinaryParabolicPairing_adjoint_eq_kineticFlux {d : ℕ}
    {D : Set (ℝ × Phase d)} (U : Pos d → ℝ) (γ ε : ℝ)
    (_hγ : 0 < γ) (_hε : 0 < ε)
    (hLip : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U)
    (u : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn D u G)
    (ψ : ℝ × Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ D) :
    GKEK.OrdinaryParabolicTestPairing .adjoint D U γ ε u ψ =
      -(∫ z in D, u z * GKEK.kineticTransport ψ z ∂volume)
        + γ * ε * (∫ z in D, inner ℝ (G z) (GKEK.gradP ψ z) ∂volume)
        - ∫ z in D,
          inner ℝ (gradient U z.2.q - γ • z.2.p) (G z) * ψ z ∂volume := by
  let K : Set (ℝ × Phase d) := tsupport ψ
  let P : ℝ × Phase d → ℝ := fun z => inner ℝ z.2.p (GKEK.gradP ψ z)
  let Q : ℝ × Phase d → ℝ := fun z => inner ℝ z.2.p (GKEK.gradQ ψ z)
  let V : ℝ × Phase d → ℝ := fun z =>
    inner ℝ (gradient U z.2.q) (GKEK.gradP ψ z)
  let Z : ℝ × Phase d → ℝ := fun z => ψ z
  let L : ℝ × Phase d → ℝ := fun z => GKEK.lapP ψ z
  have hKcompact : IsCompact K := by
    simpa [K, HasCompactSupport] using hψ.2
  have hKD : K ⊆ D := by
    simpa [K] using hψD
  have hderivs := GKEK.Internal.Wells.thermal_test_derivatives ψ hψ.1
  have hψzero : ∀ z ∉ K, ψ z = 0 := by
    intro z hz
    apply image_eq_zero_of_notMem_tsupport
    exact hz
  have hdTzero : ∀ z ∉ K, GKEK.dT ψ z = 0 := by
    intro z hz
    apply image_eq_zero_of_notMem_tsupport
    exact fun h => hz (hderivs.1.2 h)
  have hgradQzero : ∀ z ∉ K, GKEK.gradQ ψ z = 0 := by
    intro z hz
    apply image_eq_zero_of_notMem_tsupport
    exact fun h => hz (hderivs.2.1.2 h)
  have hgradPzero : ∀ z ∉ K, GKEK.gradP ψ z = 0 := by
    intro z hz
    apply image_eq_zero_of_notMem_tsupport
    exact fun h => hz (hderivs.2.2.1.2 h)
  have hlapZero : ∀ z ∉ K, GKEK.lapP ψ z = 0 := by
    intro z hz
    apply image_eq_zero_of_notMem_tsupport
    exact fun h => hz (hderivs.2.2.2.2 h)
  have hqContinuous : Continuous (fun z : ℝ × Phase d => z.2.q) :=
    (ordinaryAdjointFluxPhaseQContinuous d).comp continuous_snd
  have hpContinuous : Continuous (fun z : ℝ × Phase d => z.2.p) :=
    (ordinaryAdjointFluxPhasePContinuous d).comp continuous_snd
  have hgradPContinuous : Continuous (GKEK.gradP ψ) := hderivs.2.2.1.1.continuous
  have hgradQContinuous : Continuous (GKEK.gradQ ψ) := hderivs.2.1.1.continuous
  have hdtContinuous : Continuous (GKEK.dT ψ) := hderivs.1.1.continuous
  have hlapContinuous : Continuous (GKEK.lapP ψ) := hderivs.2.2.2.1
  have hPcontinuous : Continuous P := hpContinuous.inner hgradPContinuous
  have hQcontinuous : Continuous Q := hpContinuous.inner hgradQContinuous
  have hPzero : ∀ z ∉ K, P z = 0 := by
    intro z hz
    simp [P, hgradPzero z hz]
  have hQzero : ∀ z ∉ K, Q z = 0 := by
    intro z hz
    simp [Q, hgradQzero z hz]
  have htransportZero : ∀ z ∉ K, GKEK.kineticTransport ψ z = 0 := by
    intro z hz
    simp [GKEK.kineticTransport, hdTzero z hz, hgradQzero z hz]
  have hZcontinuous : Continuous Z := hψ.1.continuous
  have hZzero : ∀ z ∉ K, Z z = 0 := hψzero
  have hLzero : ∀ z ∉ K, L z = 0 := hlapZero
  have huLoc : GKEK.LocallyMemLpOn volume D u := hG.2.2.1
  have hTInt : Integrable (fun z => u z * GKEK.dT ψ z) (volume.restrict D) :=
    ordinaryAdjointFlux_integrableMulContinuous u (GKEK.dT ψ) huLoc
      hKcompact hKD hdtContinuous hdTzero
  have hQInt : Integrable (fun z => u z * Q z) (volume.restrict D) :=
    ordinaryAdjointFlux_integrableMulContinuous u Q huLoc
      hKcompact hKD hQcontinuous hQzero
  have hPInt : Integrable (fun z => u z * P z) (volume.restrict D) :=
    ordinaryAdjointFlux_integrableMulContinuous u P huLoc
      hKcompact hKD hPcontinuous hPzero
  have hZInt : Integrable (fun z => u z * Z z) (volume.restrict D) :=
    ordinaryAdjointFlux_integrableMulContinuous u Z huLoc
      hKcompact hKD hZcontinuous hZzero
  have hLInt : Integrable (fun z => u z * L z) (volume.restrict D) :=
    ordinaryAdjointFlux_integrableMulContinuous u L huLoc
      hKcompact hKD hlapContinuous hLzero
  have hEopen : IsOpen (Phase.q '' (Prod.snd '' D)) :=
    ordinaryAdjointFluxConfigurationProjectionOpen D hG.1
  let Kq : Set (Pos d) := Phase.q '' (Prod.snd '' K)
  have hKqCompact : IsCompact Kq := by
    exact (hKcompact.image continuous_snd).image (ordinaryAdjointFluxPhaseQContinuous d)
  have hKqE : Kq ⊆ Phase.q '' (Prod.snd '' D) := by
    intro q hq
    rcases hq with ⟨x, hx, rfl⟩
    rcases hx with ⟨z, hz, rfl⟩
    exact ⟨z.2, ⟨z, hKD hz, rfl⟩, rfl⟩
  obtain ⟨Cgrad, hgradBound⟩ :=
    exists_norm_gradient_le_on_compact U (Phase.q '' (Prod.snd '' D)) Kq
      hEopen hKqCompact hKqE hLip
  have hgradUmeas : Measurable (fun z : ℝ × Phase d => gradient U z.2.q) :=
    (ordinaryAdjointFluxMeasurableGradient U).comp hqContinuous.measurable
  have hgradPmeas : Measurable (GKEK.gradP ψ) := hgradPContinuous.measurable
  have hVmeas : Measurable V := by
    exact continuous_inner.measurable.comp (hgradUmeas.prodMk hgradPmeas)
  obtain ⟨Cψ₀, hψBound₀⟩ :=
    hKcompact.exists_bound_of_continuousOn hZcontinuous.continuousOn
  let Cψ : ℝ := max Cψ₀ 0
  have hCψnonneg : 0 ≤ Cψ := le_max_right _ _
  have hψBound : ∀ z ∈ K, ‖ψ z‖ ≤ Cψ := by
    intro z hz
    exact (hψBound₀ z hz).trans (le_max_left _ _)
  obtain ⟨Cp₀, hpBound₀⟩ := hKcompact.exists_bound_of_continuousOn hpContinuous.continuousOn
  let Cp : ℝ := max Cp₀ 0
  have hCpnonneg : 0 ≤ Cp := le_max_right _ _
  have hpBound : ∀ z ∈ K, ‖z.2.p‖ ≤ Cp := by
    intro z hz
    exact (hpBound₀ z hz).trans (le_max_left _ _)
  obtain ⟨CgradP₀, hgradPBound₀⟩ :=
    hKcompact.exists_bound_of_continuousOn hgradPContinuous.continuousOn
  let CgradP : ℝ := max CgradP₀ 0
  have hCgradPnonneg : 0 ≤ CgradP := le_max_right _ _
  have hgradPBound : ∀ z ∈ K, ‖GKEK.gradP ψ z‖ ≤ CgradP := by
    intro z hz
    exact (hgradPBound₀ z hz).trans (le_max_left _ _)
  have hgradUbound : ∀ z ∈ K, ‖gradient U z.2.q‖ ≤ (Cgrad : ℝ) := by
    intro z hz
    apply hgradBound (z.2.q)
    exact ⟨z.2, ⟨z, hz, rfl⟩, rfl⟩
  have hVbound : ∀ z ∈ K, ‖V z‖ ≤ (Cgrad : ℝ) * CgradP := by
    intro z hz
    calc
      ‖V z‖ ≤ ‖gradient U z.2.q‖ * ‖GKEK.gradP ψ z‖ := norm_inner_le_norm _ _
      _ ≤ (Cgrad : ℝ) * CgradP :=
        mul_le_mul (hgradUbound z hz) (hgradPBound z hz)
          (norm_nonneg _) (by exact_mod_cast Cgrad.2)
  have hVInt : Integrable (fun z => u z * V z) (volume.restrict D) :=
    ordinaryAdjointFlux_integrableMulBoundedOnCompact u V huLoc
      hKcompact hKD hVmeas ((Cgrad : ℝ) * CgradP) hVbound (by
        intro z hz
        simp [V, hgradPzero z hz])
  have hGlocal : GKEK.LocallyMemLpOn volume D G := hG.2.2.2.1
  let Hgrad : ℝ × Phase d → Pos d := fun z => ψ z • gradient U z.2.q
  let Hp : ℝ × Phase d → Pos d := fun z => ψ z • z.2.p
  let Hforce : ℝ × Phase d → Pos d := fun z =>
    ψ z • (gradient U z.2.q - γ • z.2.p)
  have hHgradMeas : Measurable Hgrad :=
    (hZcontinuous.measurable).smul hgradUmeas
  have hHpMeas : Measurable Hp := (hZcontinuous.measurable).smul hpContinuous.measurable
  have hHforceMeas : Measurable Hforce := by
    exact (hZcontinuous.measurable).smul
      (hgradUmeas.sub (hpContinuous.measurable.const_smul γ))
  have hHgradzero : ∀ z ∉ K, Hgrad z = 0 := by
    intro z hz
    simp [Hgrad, hψzero z hz]
  have hHpzero : ∀ z ∉ K, Hp z = 0 := by
    intro z hz
    simp [Hp, hψzero z hz]
  have hHforcezero : ∀ z ∉ K, Hforce z = 0 := by
    intro z hz
    simp [Hforce, hψzero z hz]
  let Cdrift : ℝ := (Cgrad : ℝ) + |γ| * Cp
  have hCdriftnonneg : 0 ≤ Cdrift :=
    add_nonneg (by exact_mod_cast Cgrad.2)
      (mul_nonneg (abs_nonneg γ) hCpnonneg)
  have hdriftBound : ∀ z ∈ K,
      ‖gradient U z.2.q - γ • z.2.p‖ ≤ Cdrift := by
    intro z hz
    calc
      ‖gradient U z.2.q - γ • z.2.p‖ ≤
          ‖gradient U z.2.q‖ + ‖γ • z.2.p‖ := norm_sub_le _ _
      _ = ‖gradient U z.2.q‖ + |γ| * ‖z.2.p‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ Cdrift := by
        dsimp [Cdrift]
        exact add_le_add (hgradUbound z hz)
          (mul_le_mul_of_nonneg_left (hpBound z hz) (abs_nonneg γ))
  have hHgradBound : ∀ z ∈ K, ‖Hgrad z‖ ≤ Cψ * (Cgrad : ℝ) := by
    intro z hz
    calc
      ‖Hgrad z‖ = ‖ψ z‖ * ‖gradient U z.2.q‖ := norm_smul _ _
      _ ≤ Cψ * (Cgrad : ℝ) :=
        mul_le_mul (hψBound z hz) (hgradUbound z hz)
          (norm_nonneg _) hCψnonneg
  have hHpBound : ∀ z ∈ K, ‖Hp z‖ ≤ Cψ * Cp := by
    intro z hz
    calc
      ‖Hp z‖ = ‖ψ z‖ * ‖z.2.p‖ := norm_smul _ _
      _ ≤ Cψ * Cp :=
        mul_le_mul (hψBound z hz) (hpBound z hz) (norm_nonneg _) hCψnonneg
  have hHforceBound : ∀ z ∈ K, ‖Hforce z‖ ≤ Cψ * Cdrift := by
    intro z hz
    calc
      ‖Hforce z‖ = ‖ψ z‖ * ‖gradient U z.2.q - γ • z.2.p‖ := norm_smul _ _
      _ ≤ Cψ * Cdrift :=
        mul_le_mul (hψBound z hz) (hdriftBound z hz) (norm_nonneg _) hCψnonneg
  have hGradWeightedInt :
      Integrable (fun z => inner ℝ (G z) (Hgrad z)) (volume.restrict D) :=
    ordinaryAdjointFlux_integrableInnerBoundedOnCompact G Hgrad hGlocal
      hKcompact hKD hHgradMeas (Cψ * (Cgrad : ℝ)) hHgradBound hHgradzero
  have hPWeightedInt :
      Integrable (fun z => inner ℝ (G z) (Hp z)) (volume.restrict D) :=
    ordinaryAdjointFlux_integrableInnerBoundedOnCompact G Hp hGlocal
      hKcompact hKD hHpMeas (Cψ * Cp) hHpBound hHpzero
  have hForceWeightedInt :
      Integrable (fun z => inner ℝ (G z) (Hforce z)) (volume.restrict D) :=
    ordinaryAdjointFlux_integrableInnerBoundedOnCompact G Hforce hGlocal
      hKcompact hKD hHforceMeas (Cψ * Cdrift) hHforceBound hHforcezero
  have hGradRhsInt : Integrable
      (fun z => inner ℝ (G z) (gradient U z.2.q) * ψ z) (volume.restrict D) :=
    hGradWeightedInt.congr (Filter.Eventually.of_forall fun z => by
      simp [Hgrad, real_inner_smul_right, mul_comm])
  have hPRhsInt : Integrable
      (fun z => inner ℝ (G z) z.2.p * ψ z) (volume.restrict D) :=
    hPWeightedInt.congr (Filter.Eventually.of_forall fun z => by
      simp [Hp, real_inner_smul_right, mul_comm])
  have hForceRhsInt : Integrable
      (fun z => inner ℝ (gradient U z.2.q - γ • z.2.p) (G z) * ψ z)
        (volume.restrict D) :=
    hForceWeightedInt.congr (Filter.Eventually.of_forall fun z => by
      simp [Hforce, real_inner_smul_right, real_inner_comm, mul_comm])
  have hTTransport :
      (∫ z in D, u z * GKEK.kineticTransport ψ z ∂volume) =
        (∫ z in D, u z * GKEK.dT ψ z ∂volume) +
          (∫ z in D, u z * Q z ∂volume) := by
    calc
      _ = ∫ z in D, u z * (GKEK.dT ψ z + Q z) ∂volume := by
        apply setIntegral_congr_fun hG.1.measurableSet
        intro z hz
        simp [GKEK.kineticTransport, Q]
      _ = ∫ z in D, u z * GKEK.dT ψ z + u z * Q z ∂volume := by
        apply setIntegral_congr_fun hG.1.measurableSet
        intro z hz
        ring
      _ = _ := integral_add hTInt hQInt
  have hFriction :=
    GKEK.Internal.Cauchy.weakMomentumGradientSpacetime_momentumDivergence_ibp
      hG ψ hψ hψD
  have hFrictionExpanded :
      (∫ z in D, u z * P z ∂volume) +
          (d : ℝ) * (∫ z in D, u z * Z z ∂volume) =
        -∫ z in D, inner ℝ (G z) z.2.p * ψ z ∂volume := by
    calc
      _ = (∫ z in D, u z * P z ∂volume) +
          (∫ z in D, (d : ℝ) * (u z * Z z) ∂volume) := by
        rw [integral_const_mul]
      _ = ∫ z in D, u z * P z + (d : ℝ) * (u z * Z z) ∂volume :=
        (integral_add hPInt (hZInt.const_mul (d : ℝ))).symm
      _ = ∫ z in D, u z * (inner ℝ z.2.p (GKEK.gradP ψ z) + (d : ℝ) * ψ z)
          ∂volume := by
        apply setIntegral_congr_fun hG.1.measurableSet
        intro z hz
        simp only [P, Z]
        ring
      _ = _ := hFriction
  have hForceIBP :=
    GKEK.Internal.Cauchy.weakMomentumGradientSpacetime_gradientPotential_ibp
      U hLip hG ψ hψ hψD
  have hLapIBP :=
    GKEK.Internal.Cauchy.weakMomentumGradientSpacetime_lapP_ibp hG ψ hψ hψD
  have hForceTarget :
      (∫ z in D, inner ℝ (G z) (gradient U z.2.q) * ψ z ∂volume) -
          γ * (∫ z in D, inner ℝ (G z) z.2.p * ψ z ∂volume) =
        ∫ z in D,
          inner ℝ (gradient U z.2.q - γ • z.2.p) (G z) * ψ z ∂volume := by
    calc
      _ = ∫ z in D,
          (inner ℝ (G z) (gradient U z.2.q) * ψ z) -
            γ * (inner ℝ (G z) z.2.p * ψ z) ∂volume := by
        rw [integral_sub hGradRhsInt (hPRhsInt.const_mul γ), integral_const_mul]
      _ = _ := by
        apply setIntegral_congr_fun hG.1.measurableSet
        intro z hz
        simp only [inner_sub_right, real_inner_smul_right, real_inner_comm]
        ring
  have hFrictionScale :
      -γ * (∫ z in D, u z * P z ∂volume)
          - γ * (d : ℝ) * (∫ z in D, u z * Z z ∂volume) =
        γ * (∫ z in D, inner ℝ (G z) z.2.p * ψ z ∂volume) := by
    calc
      _ = -γ * ((∫ z in D, u z * P z ∂volume) +
          (d : ℝ) * (∫ z in D, u z * Z z ∂volume)) := by ring
      _ = -γ * (-∫ z in D, inner ℝ (G z) z.2.p * ψ z ∂volume) := by
        rw [hFrictionExpanded]
      _ = _ := by ring
  have hForceTargetNeg :
      -(∫ z in D, inner ℝ (G z) (gradient U z.2.q) * ψ z ∂volume)
          + γ * (∫ z in D, inner ℝ (G z) z.2.p * ψ z ∂volume) =
        -∫ z in D,
          inner ℝ (gradient U z.2.q - γ • z.2.p) (G z) * ψ z ∂volume := by
    linear_combination -hForceTarget
  have hT1 : Integrable (fun z => -(u z * GKEK.dT ψ z)) (volume.restrict D) :=
    hTInt.neg
  have hQ1 : Integrable (fun z => -(u z * Q z)) (volume.restrict D) := hQInt.neg
  have hV1 : Integrable (fun z => u z * V z) (volume.restrict D) := hVInt
  have hP1 : Integrable (fun z => (-γ) * (u z * P z)) (volume.restrict D) :=
    hPInt.const_mul (-γ)
  have hZ1 : Integrable (fun z => (-(γ * (d : ℝ))) * (u z * Z z))
      (volume.restrict D) := hZInt.const_mul (-(γ * (d : ℝ)))
  have hL1 : Integrable (fun z => (-(γ * ε)) * (u z * L z))
      (volume.restrict D) := hLInt.const_mul (-(γ * ε))
  let t1 : ℝ × Phase d → ℝ := fun z => -(u z * GKEK.dT ψ z)
  let t2 : ℝ × Phase d → ℝ := fun z => -(u z * Q z)
  let t3 : ℝ × Phase d → ℝ := fun z => u z * V z
  let t4 : ℝ × Phase d → ℝ := fun z => (-γ) * (u z * P z)
  let t5 : ℝ × Phase d → ℝ := fun z => (-(γ * (d : ℝ))) * (u z * Z z)
  let t6 : ℝ × Phase d → ℝ := fun z => (-(γ * ε)) * (u z * L z)
  have ht1 : Integrable t1 (volume.restrict D) := hT1
  have ht2 : Integrable t2 (volume.restrict D) := hQ1
  have ht3 : Integrable t3 (volume.restrict D) := hV1
  have ht4 : Integrable t4 (volume.restrict D) := hP1
  have ht5 : Integrable t5 (volume.restrict D) := hZ1
  have ht6 : Integrable t6 (volume.restrict D) := hL1
  have ht56 : Integrable (fun z => t5 z + t6 z) (volume.restrict D) := ht5.add ht6
  have ht456 : Integrable (fun z => t4 z + (t5 z + t6 z))
      (volume.restrict D) := ht4.add ht56
  have ht3456 : Integrable (fun z => t3 z + (t4 z + (t5 z + t6 z)))
      (volume.restrict D) := ht3.add ht456
  have ht23456 : Integrable (fun z => t2 z + (t3 z + (t4 z + (t5 z + t6 z))))
      (volume.restrict D) := ht2.add ht3456
  have hpairingArithmetic :
      GKEK.OrdinaryParabolicTestPairing .adjoint D U γ ε u ψ =
        (∫ z in D, t1 z + (t2 z + (t3 z + (t4 z + (t5 z + t6 z)))) ∂volume) := by
    unfold GKEK.OrdinaryParabolicTestPairing
    rw [← Measure.volume_eq_prod]
    apply setIntegral_congr_fun hG.1.measurableSet
    intro z hz
    simp only [GKEK.spacetimeLebesgueAdjointFor]
    simp only [t1, t2, t3, t4, t5, t6, P, Q, V, Z, L]
    rw [inner_sub_left, real_inner_smul_left]
    ring
  have hpairingTerms :
      (∫ z in D, t1 z + (t2 z + (t3 z + (t4 z + (t5 z + t6 z)))) ∂volume) =
        -(∫ z in D, u z * GKEK.dT ψ z ∂volume)
          - (∫ z in D, u z * Q z ∂volume)
          + (∫ z in D, u z * V z ∂volume)
          - γ * (∫ z in D, u z * P z ∂volume)
          - γ * (d : ℝ) * (∫ z in D, u z * Z z ∂volume)
          - γ * ε * (∫ z in D, u z * L z ∂volume) := by
    calc
      _ = (∫ z in D, t1 z ∂volume) +
          (∫ z in D, t2 z ∂volume) +
          (∫ z in D, t3 z ∂volume) +
          (∫ z in D, t4 z ∂volume) +
          (∫ z in D, t5 z ∂volume) +
          (∫ z in D, t6 z ∂volume) := by
        rw [integral_add ht1 ht23456,
          integral_add ht2 ht3456,
          integral_add ht3 ht456,
          integral_add ht4 ht56,
          integral_add ht5 ht6]
        ring
      _ = _ := by
        simp only [t1, t2, t3, t4, t5, t6, integral_neg, integral_const_mul]
        ring
  calc
    GKEK.OrdinaryParabolicTestPairing .adjoint D U γ ε u ψ =
        -(∫ z in D, u z * GKEK.dT ψ z ∂volume)
          - (∫ z in D, u z * Q z ∂volume)
          + (∫ z in D, u z * V z ∂volume)
          - γ * (∫ z in D, u z * P z ∂volume)
          - γ * (d : ℝ) * (∫ z in D, u z * Z z ∂volume)
          - γ * ε * (∫ z in D, u z * L z ∂volume) := by
      rw [hpairingArithmetic, hpairingTerms]
    _ = -(∫ z in D, u z * GKEK.kineticTransport ψ z ∂volume)
          + γ * ε * (∫ z in D, inner ℝ (G z) (GKEK.gradP ψ z) ∂volume)
          - ∫ z in D,
            inner ℝ (gradient U z.2.q - γ • z.2.p) (G z) * ψ z ∂volume := by
      rw [hForceIBP, hLapIBP]
      rw [hTTransport]
      linear_combination hFrictionScale + hForceTargetNeg

end GKEK.Internal.Cauchy

end
