/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs
public import GeometricKineticEK.Foundations.WeakSolutions
public import Mathlib.Analysis.Normed.Affine.Isometry
import GeometricKineticEK.Helper.Cusp.ShLemComparisonZeroExtension
import GeometricKineticEK.Helper.Cauchy.CaLemWeightedTests
import GeometricKineticEK.Helper.Cusp.ShEqPositiveFlux.CompactBandIntegrability
import GeometricKineticEK.Helper.Cusp.ShEqPositiveFlux.CutoffTest
import GeometricKineticEK.Helper.Cusp.ShEqPositiveFlux.LongitudinalPairing
import GeometricKineticEK.Helper.Cusp.ShEqPositiveFlux.SliceAeZero
import GeometricKineticEK.Helper.Cusp.ShEqPositiveFlux.SourceAeZero
import GeometricKineticEK.Helper.Cusp.ShEqPositiveFlux.VanishingFluxDensity

/-! # Distributional monotonicity of the positive cusp flux -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Laplacian

namespace GKEK.Internal.Cusp

/-- Equation (sh:eq:positive-flux): the affine Cusp chart preserves Lebesgue measure when the phase
coordinates are written in longitudinal/transverse form. -/
theorem cuspPositiveFluxChartMeasurePreserving {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) :
    MeasurePreserving
      (fun z : (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ×
        (ℝ × EuclideanSpace ℝ (Fin (d - 1))) =>
          cuspChartPhase Ψ z.1.1 z.1.2 z.2.1 z.2.2)
      (volume : Measure ((ℝ × EuclideanSpace ℝ (Fin (d - 1))) ×
        (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) (volume : Measure (Phase d)) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let A := ℝ × E
  let toChart : A → Chart (d - 1) := WithLp.toLp 2
  have hto : MeasurePreserving toChart (volume : Measure A)
      (volume : Measure (Chart (d - 1))) := WithLp.volume_preserving_toLp ℝ E
  have hchart : MeasurePreserving (fun z : A × A => (toChart z.1, toChart z.2))
      (volume : Measure (A × A)) (volume : Measure (Chart (d - 1) × Chart (d - 1))) := by
    have h := hto.prod hto
    rw [Measure.volume_eq_prod A A, Measure.volume_eq_prod (Chart (d - 1)) (Chart (d - 1))]
    exact h
  have hq : MeasurePreserving (Ψ.symm : Chart (d - 1) → Pos d)
      (volume : Measure (Chart (d - 1))) (volume : Measure (Pos d)) := by
    have hlin : MeasurePreserving (Ψ.symm.linearIsometryEquiv : Chart (d - 1) → Pos d)
        volume volume := LinearIsometryEquiv.measurePreserving _
    have hshift : MeasurePreserving (fun q : Pos d => q + Ψ.symm 0) volume volume :=
      measurePreserving_add_right volume (Ψ.symm 0)
    have h := hshift.comp hlin
    convert h using 1
    funext c
    have hc := Ψ.symm.map_vadd (0 : Chart (d - 1)) c
    simpa using hc
  have hp : MeasurePreserving
      (Ψ.linearIsometryEquiv.symm : Chart (d - 1) → Pos d) volume volume :=
    LinearIsometryEquiv.measurePreserving _
  have hcoords : MeasurePreserving
      (fun z : Chart (d - 1) × Chart (d - 1) => (Ψ.symm z.1,
        Ψ.linearIsometryEquiv.symm z.2))
      (volume : Measure (Chart (d - 1) × Chart (d - 1)))
      (volume : Measure (Pos d × Pos d)) := by
    rw [Measure.volume_eq_prod (Chart (d - 1)) (Chart (d - 1)),
      Measure.volume_eq_prod (Pos d) (Pos d)]
    exact hq.prod hp
  have hphase : MeasurePreserving (WithLp.toLp 2 : Pos d × Pos d → Phase d)
      (volume : Measure (Pos d × Pos d)) (volume : Measure (Phase d)) :=
    WithLp.volume_preserving_toLp (Pos d) (Pos d)
  have h := hphase.comp (hcoords.comp hchart)
  convert h using 1
  funext z
  rfl

/-- Equation (sh:eq:positive-flux): adjoining the longitudinal variable to transverse and momentum
coordinates gives the same measure-preserving Cusp chart. -/
theorem cuspPositiveFluxSliceMeasurePreserving {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) :
    MeasurePreserving
      (fun z : ℝ × (EuclideanSpace ℝ (Fin (d - 1)) ×
          (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) =>
        cuspChartPhase Ψ z.1 z.2.1 z.2.2.1 z.2.2.2)
      (volume : Measure (ℝ × (EuclideanSpace ℝ (Fin (d - 1)) ×
        (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))) (volume : Measure (Phase d)) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let A := ℝ × E
  have hassoc : MeasurePreserving
      ((MeasurableEquiv.prodAssoc : (ℝ × E) × (ℝ × E) ≃ᵐ ℝ × E × (ℝ × E)).symm) := by
    exact (MeasureTheory.volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := E)
      (γ₁ := ℝ × E)).symm
  have h := (cuspPositiveFluxChartMeasurePreserving Ψ).comp hassoc
  convert h using 1
  funext z
  rfl

private theorem cuspPositiveFluxLocallyFiniteDensity {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} (f : α → ℝ)
    (hf : LocallyIntegrable f μ) : IsLocallyFiniteMeasure
      (μ.withDensity fun x => ENNReal.ofReal |f x|) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨s, hs, hsInt⟩ := hf x
  obtain ⟨V, ⟨hxV, hVopen⟩, hVs⟩ := (nhds_basis_opens x).mem_iff.mp hs
  refine ⟨V, hVopen.mem_nhds hxV, ?_⟩
  rw [withDensity_apply _ hVopen.measurableSet]
  have hfinite := (hsInt.mono_set hVs).hasFiniteIntegral
  change (∫⁻ y, ‖f y‖ₑ ∂μ.restrict V) < ⊤ at hfinite
  have heq : (fun y => ENNReal.ofReal |f y|) = fun y => ‖f y‖ₑ := by
    funext y
    exact (Real.eNorm_eq_ofReal_abs (f y)).symm
  calc
    ∫⁻ y in V, ENNReal.ofReal |f y| ∂μ = ∫⁻ y in V, ‖f y‖ₑ ∂μ := by
      rw [heq]
    _ < ⊤ := hfinite


private noncomputable def cuspPositiveFluxSourceDensityMeasure {d : ℕ} (D : Set (GKEK.Phase d))
    (Q ρ : GKEK.Phase d → ℝ) : Measure {x // x ∈ D} :=
  (Measure.comap Subtype.val volume).withDensity
    (fun x => ENNReal.ofReal (|Q x.val| * ρ x.val))

private noncomputable def cuspPositiveFluxSignedSource {d : ℕ} (D : Set (GKEK.Phase d))
    (hD : IsOpen D) (Q ρ : GKEK.Phase d → ℝ)
    (hQloc : LocallyIntegrableOn Q D volume) (hρ : ContinuousOn ρ D)
    (hρnonneg : ∀ x ∈ D, 0 ≤ ρ x) : GKEK.SignedRadonMeasureOn D := by
  let μ₀ : Measure {x // x ∈ D} := Measure.comap Subtype.val volume
  let f : {x // x ∈ D} → ℝ := fun x => |Q x.val| * ρ x.val
  haveI cuspPositiveFluxSubtypeLocallyCompact : LocallyCompactSpace {x // x ∈ D} :=
    hD.locallyCompactSpace
  have hρsubOn : ContinuousOn (fun x : {x // x ∈ D} => ρ x.val) Set.univ := by
    apply hρ.comp continuous_subtype_val.continuousOn
    intro x hx
    exact x.property
  have hQsub : LocallyIntegrable (fun x : {x // x ∈ D} => Q x.val) μ₀ :=
    (locallyIntegrable_comap hD.measurableSet).2 hQloc
  have hρsub : Continuous (fun x : {x // x ∈ D} => ρ x.val) := by
    simpa only [continuousOn_univ] using hρsubOn
  have hfloc : LocallyIntegrable f μ₀ := by
    dsimp [f]
    have hQabs : LocallyIntegrable (fun x : {x // x ∈ D} => |Q x.val|) μ₀ := by
      apply hQsub.mono_eNorm (continuous_abs.comp_aestronglyMeasurable hQsub.aestronglyMeasurable)
      filter_upwards [] with x
      simp
    exact hQabs.mul_continuous hρsub
  have hfnonneg (x : {x // x ∈ D}) : 0 ≤ f x :=
    mul_nonneg (abs_nonneg _) (hρnonneg x.val x.property)
  let μ : Measure {x // x ∈ D} := cuspPositiveFluxSourceDensityMeasure D Q ρ
  have hμlocal : IsLocallyFiniteMeasure μ := by
    dsimp [μ]
    rw [cuspPositiveFluxSourceDensityMeasure]
    have hEq : (fun x : {x // x ∈ D} => ENNReal.ofReal (f x)) =
        fun x => ENNReal.ofReal |f x| := by
      funext x
      rw [abs_of_nonneg (hfnonneg x)]
    rw [hEq]
    exact cuspPositiveFluxLocallyFiniteDensity f hfloc
  letI : IsLocallyFiniteMeasure μ := hμlocal
  have hμregular : Measure.Regular μ := by
    dsimp [μ]
    infer_instance
  refine ⟨0, μ, ?_, hμregular, ?_⟩
  · infer_instance
  · exact Measure.MutuallySingular.zero_left

set_option linter.style.haveILetI false in
private theorem cuspPositiveFluxSourceDensityMeasure_integral {d : ℕ} (D : Set (GKEK.Phase d))
    (hD : IsOpen D) (Q ρ : GKEK.Phase d → ℝ)
    (hQloc : LocallyIntegrableOn Q D volume) (hρ : ContinuousOn ρ D)
    (hρpos : ∀ x, 0 < ρ x) (φ : GKEK.Phase d → ℝ) :
    (∫ x : {x // x ∈ D}, φ x.val ∂cuspPositiveFluxSourceDensityMeasure D Q ρ) =
      ∫ x : {x // x ∈ D}, |Q x.val| * ρ x.val * φ x.val ∂(Measure.comap Subtype.val volume) := by
  let μ₀ : Measure {x // x ∈ D} := Measure.comap Subtype.val volume
  let f : {x // x ∈ D} → ℝ := fun x => |Q x.val| * ρ x.val
  haveI cuspPositiveFluxSubtypeLocallyCompact : LocallyCompactSpace {x // x ∈ D} :=
    hD.locallyCompactSpace
  have hρsub : Continuous (fun x : {x // x ∈ D} => ρ x.val) := by
    have hcont : ContinuousOn (fun x : {x // x ∈ D} => ρ x.val) Set.univ := by
      apply hρ.comp continuous_subtype_val.continuousOn
      intro x hx
      exact x.property
    simpa only [continuousOn_univ] using hcont
  have hQsub : LocallyIntegrable (fun x : {x // x ∈ D} => Q x.val) μ₀ :=
    (locallyIntegrable_comap hD.measurableSet).2 hQloc
  have hfloc : LocallyIntegrable f μ₀ := by
    dsimp [f]
    have hQabs : LocallyIntegrable (fun x : {x // x ∈ D} => |Q x.val|) μ₀ := by
      apply hQsub.mono_eNorm
        (continuous_abs.comp_aestronglyMeasurable hQsub.aestronglyMeasurable)
      filter_upwards [] with x
      simp
    exact hQabs.mul_continuous hρsub
  have hdenMeas : AEMeasurable (fun x : {x // x ∈ D} => ENNReal.ofReal (f x)) μ₀ :=
    (ENNReal.continuous_ofReal.comp_aestronglyMeasurable hfloc.aestronglyMeasurable).aemeasurable
  change (∫ x : {x // x ∈ D}, φ x.val ∂
      μ₀.withDensity (fun x => ENNReal.ofReal (f x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀ hdenMeas
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [] with x
  have hnonneg : 0 ≤ f x := mul_nonneg (abs_nonneg _) ((hρpos x.val).le)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal hnonneg]
  dsimp [f]

private theorem cuspPositiveFluxSignedSource_weightedPairing {d : ℕ} (D : Set (GKEK.Phase d))
    (hD : IsOpen D) (Q : GKEK.Phase d → ℝ)
    (hQloc : LocallyIntegrableOn Q D volume)
    (hQnn : ∀ᵐ x ∂(volume.restrict D), 0 ≤ Q x)
    (ρ : GKEK.Phase d → ℝ) (hρ : ContinuousOn ρ D)
    (hρpos : ∀ x, 0 < ρ x) (φ : GKEK.Phase d → ℝ) :
    GKEK.signedRadonPairing
      (cuspPositiveFluxSignedSource D hD Q ρ hQloc hρ (fun x _hx => (hρpos x).le)) φ =
      ∫ x in D, (-Q x) * ρ x * φ x ∂volume := by
  let μ₀ : Measure {x // x ∈ D} := Measure.comap Subtype.val volume
  have hQnnSub : ∀ᵐ x : {x // x ∈ D} ∂μ₀, 0 ≤ Q x.val :=
    (ae_restrict_iff_subtype hD.measurableSet).1 hQnn
  have hsrc : (∫ x : {x // x ∈ D}, |Q x.val| * ρ x.val * φ x.val ∂μ₀) =
      ∫ x in D, Q x * ρ x * φ x ∂volume := by
    rw [integral_subtype_comap hD.measurableSet (fun x => |Q x| * ρ x * φ x)]
    apply integral_congr_ae
    filter_upwards [hQnn] with x hx
    rw [abs_of_nonneg hx]
  unfold GKEK.signedRadonPairing
  change (∫ x : {x // x ∈ D}, φ x.val ∂(0 : Measure {x // x ∈ D})) -
      ∫ x : {x // x ∈ D}, φ x.val ∂cuspPositiveFluxSourceDensityMeasure D Q ρ = _
  rw [integral_zero_measure, zero_sub,
    cuspPositiveFluxSourceDensityMeasure_integral D hD Q ρ hQloc hρ hρpos φ, hsrc]
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards [] with x
  ring

set_option linter.style.haveILetI false in
private theorem cuspPositiveFluxSignedSource_pairing {d : ℕ} (D : Set (GKEK.Phase d))
    (hD : IsOpen D) (U : GKEK.Pos d → ℝ) (ε : ℝ) (Q : GKEK.Phase d → ℝ)
    (hQloc : LocallyIntegrableOn Q D volume)
    (hQnn : ∀ᵐ x ∂(volume.restrict D), 0 ≤ Q x)
    (hρ : ContinuousOn (GKEK.gibbsDensity U ε) D)
    (hρpos : ∀ x, 0 < GKEK.gibbsDensity U ε x)
    (φ : GKEK.Phase d → ℝ) :
    GKEK.OrdinaryPhaseSourcePairing
      (cuspPositiveFluxSignedSource D hD Q (GKEK.gibbsDensity U ε) hQloc hρ
        (fun x _hx => (hρpos x).le)) U ε φ =
      ∫ x in D, (-Q x) * φ x ∂volume := by
  let ρ := GKEK.gibbsDensity U ε
  let μ₀ : Measure {x // x ∈ D} := Measure.comap Subtype.val volume
  let f : {x // x ∈ D} → ℝ := fun x => |Q x.val| * ρ x.val
  let μ : Measure {x // x ∈ D} := cuspPositiveFluxSourceDensityMeasure D Q ρ
  haveI cuspPositiveFluxSubtypeLocallyCompact : LocallyCompactSpace {x // x ∈ D} :=
    hD.locallyCompactSpace
  have hQsub : LocallyIntegrable (fun x : {x // x ∈ D} => Q x.val) μ₀ :=
    (locallyIntegrable_comap hD.measurableSet).2 hQloc
  have hρsub : Continuous (fun x : {x // x ∈ D} => ρ x.val) := by
    have hcont : ContinuousOn (fun x : {x // x ∈ D} => ρ x.val) Set.univ := by
      apply hρ.comp continuous_subtype_val.continuousOn
      intro x hx
      exact x.property
    simpa only [continuousOn_univ] using hcont
  have hfloc : LocallyIntegrable f μ₀ := by
    dsimp [f]
    have hQabs : LocallyIntegrable (fun x : {x // x ∈ D} => |Q x.val|) μ₀ := by
      apply hQsub.mono_eNorm
        (continuous_abs.comp_aestronglyMeasurable hQsub.aestronglyMeasurable)
      filter_upwards [] with x
      simp
    exact hQabs.mul_continuous hρsub
  have hdenMeas : AEMeasurable (fun x : {x // x ∈ D} => ENNReal.ofReal (f x)) μ₀ :=
    (ENNReal.continuous_ofReal.comp_aestronglyMeasurable hfloc.aestronglyMeasurable).aemeasurable
  have hpair : (∫ x : {x // x ∈ D}, φ x.val / ρ x.val ∂μ) =
      ∫ x : {x // x ∈ D}, |Q x.val| * φ x.val ∂μ₀ := by
    change (∫ x : {x // x ∈ D}, φ x.val / ρ x.val ∂
      μ₀.withDensity (fun x => ENNReal.ofReal (f x))) = _
    rw [integral_withDensity_eq_integral_toReal_smul₀ hdenMeas
      (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [] with x
    have hnonneg : 0 ≤ f x := mul_nonneg (abs_nonneg _) ((hρpos x.val).le)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal hnonneg]
    dsimp [f]
    calc
      |Q x.val| * ρ x.val * (φ x.val / ρ x.val) =
          |Q x.val| * ρ x.val * (φ x.val * (ρ x.val)⁻¹) := by rw [div_eq_mul_inv]
      _ = |Q x.val| * φ x.val * (ρ x.val * (ρ x.val)⁻¹) := by ring
      _ = |Q x.val| * φ x.val := by
        rw [mul_inv_cancel₀ (ne_of_gt (hρpos x.val)), mul_one]
  have hQnnSub : ∀ᵐ x : {x // x ∈ D} ∂μ₀, 0 ≤ Q x.val :=
    (ae_restrict_iff_subtype hD.measurableSet).1 hQnn
  have hsrc : (∫ x : {x // x ∈ D}, |Q x.val| * φ x.val ∂μ₀) =
      ∫ x in D, Q x * φ x ∂volume := by
    rw [integral_subtype_comap hD.measurableSet (fun x => |Q x| * φ x)]
    apply integral_congr_ae
    filter_upwards [hQnn] with x hx
    rw [abs_of_nonneg hx]
  unfold GKEK.OrdinaryPhaseSourcePairing GKEK.signedRadonPairing
  change (∫ x : {x // x ∈ D}, φ x.val / ρ x.val ∂(0 : Measure {x // x ∈ D})) -
      ∫ x : {x // x ∈ D}, φ x.val / ρ x.val ∂cuspPositiveFluxSourceDensityMeasure D Q ρ = _
  rw [integral_zero_measure, zero_sub]
  rw [hpair, hsrc]
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards [] with x
  ring

private theorem cuspPositiveFluxWeightedEquation {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (D : Set (GKEK.Phase d)) (hD : IsOpen D) (u Q : GKEK.Phase d → ℝ)
    (hsource : GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε u (-Q))
    (hQloc : LocallyIntegrableOn Q D volume)
    (hQnn : ∀ᵐ x ∂(volume.restrict D), 0 ≤ Q x)
    (hρ : ContinuousOn (GKEK.gibbsDensity U ε) D)
    (hρpos : ∀ x, 0 < GKEK.gibbsDensity U ε x) :
    GKEK.GibbsWeightedDistributionEquationOn .forward D U γ ε u
      (cuspPositiveFluxSignedSource D hD Q (GKEK.gibbsDensity U ε) hQloc hρ
        (fun x _hx => (hρpos x).le)) := by
  let σ := cuspPositiveFluxSignedSource D hD Q (GKEK.gibbsDensity U ε) hQloc hρ
    (fun x _hx => (hρpos x).le)
  have hord : GKEK.OrdinaryDistributionEquationOn .forward D U γ ε u σ := by
    refine ⟨hD, hsource.2.1, ?_⟩
    intro φ hφ hφD
    rw [show GKEK.OrdinaryPhaseTestPairing .forward D U γ ε u φ =
      ∫ x in D, u x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume
        by rfl]
    rw [hsource.2.2.2 φ hφ hφD]
    simpa [σ, GKEK.OrdinaryPhaseSourcePairing] using
      (cuspPositiveFluxSignedSource_pairing D hD U ε Q hQloc hQnn hρ hρpos φ).symm
  have hLip : LocallyLipschitzOn (GKEK.Phase.q '' D) U :=
    hUlip.locallyLipschitzOn
  exact ((GKEK.Internal.Cauchy.weightedTests U γ ε hγ hε).1
    .forward D hD hLip u hsource.2.1 σ).1.mpr hord

private theorem cuspPositiveFluxSmoothCutoff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Set E) (hK : IsCompact K) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      ∀ z, z ∈ K → ∀ᶠ w in 𝓝 z, χ w = 1 := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn continuous_norm.continuousOn
  let R : ℝ := |B| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hBnorm : ∀ z ∈ K, ‖z‖ ≤ B := by
    intro z hz
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)] using hB z hz
  have hsubset : Metric.closedBall (0 : E) R ⊆ Metric.ball 0 (R + 1) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    have hz' : ‖z‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz
    linarith
  obtain ⟨χ, hχdiff, -, hχsupport, hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff Metric.isOpen_ball Metric.isClosed_closedBall
      hsubset
  have hχsupportBound : Function.support χ ⊆ Metric.closedBall (0 : E) (R + 1) := by
    rw [hχsupport]
    exact Metric.ball_subset_closedBall
  have hχcompact : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E) (R + 1)) hχsupportBound
  refine ⟨χ, hχdiff, hχcompact, ?_⟩
  intro z hz
  have hzR : ‖z‖ ≤ |B| := (hBnorm z hz).trans (le_abs_self _)
  filter_upwards [Metric.ball_mem_nhds z (show (0 : ℝ) < 1 by norm_num)] with w hw
  have hw' : ‖w - z‖ < 1 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hwR : ‖w‖ ≤ R := by
    have htriangle : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
      calc
        ‖w‖ = ‖(w - z) + z‖ := by congr 1; abel
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
    dsimp [R]
    linarith
  have hwclosed : w ∈ Metric.closedBall (0 : E) R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hwR
  exact (hχone w).mp hwclosed

private noncomputable def cuspPositiveFluxCoordinatesHomeomorph {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) :
    Phase d ≃ₜ ℝ × (EuclideanSpace ℝ (Fin (d - 1)) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let h₀ := WithLp.homeomorphProd 2 (Pos d) (Pos d)
  let h₁ := (Ψ.toHomeomorph).prodCongr Ψ.linearIsometryEquiv.toHomeomorph
  let h₂ := (WithLp.homeomorphProd 2 ℝ E).prodCongr
    (WithLp.homeomorphProd 2 ℝ E)
  exact h₀.trans (h₁.trans (h₂.trans (Homeomorph.prodAssoc ℝ E (ℝ × E))) )

private noncomputable def cuspPositiveFluxCoordinates {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) (x : Phase d) :
    ℝ × (EuclideanSpace ℝ (Fin (d - 1)) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
  let q := WithLp.ofLp (Ψ x.q)
  let p := WithLp.ofLp (Ψ.linearIsometryEquiv x.p)
  (q.1, (q.2, (p.1, p.2)))

private theorem cuspPositiveFluxCoordinates_eq_homeomorph {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) (x : Phase d) :
    cuspPositiveFluxCoordinatesHomeomorph Ψ x = cuspPositiveFluxCoordinates Ψ x := by
  rfl

private theorem cuspPositiveFluxChartCoordinates {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (s : ℝ) (y : EuclideanSpace ℝ (Fin (d - 1)))
    (p₁ : ℝ) (p' : EuclideanSpace ℝ (Fin (d - 1))) :
    cuspPositiveFluxCoordinates Ψ (cuspChartPhase Ψ s y p₁ p') = (s, (y, (p₁, p'))) := by
  simp [cuspPositiveFluxCoordinates, cuspChartPhase, Phase.mk, Phase.q, Phase.p]

private theorem cuspPositiveFluxParametricIntegralContinuous {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (U : Pos d → ℝ) (ε ζ : ℝ) (u : Phase d → ℝ)
    (hcont : ContinuousOn u {x | ζ < (cuspPositiveFluxCoordinates Ψ x).1})
    (hρ : ContinuousOn (GKEK.gibbsDensity U ε)
      {x | ζ < (cuspPositiveFluxCoordinates Ψ x).1})
    (I : Set ℝ) (K : Set (EuclideanSpace ℝ (Fin (d - 1)) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))
    (hI : ∀ s ∈ I, ζ < s) (hK : IsCompact K)
    (hvanish : ∀ s ∈ I, ∀ z ∉ K, u (cuspChartPhase Ψ s z.1 z.2.1 z.2.2) = 0) :
    ContinuousOn (fun s => ∫ z in K,
      z.2.1 * u (cuspChartPhase Ψ s z.1 z.2.1 z.2.2) *
        GKEK.gibbsDensity U ε (cuspChartPhase Ψ s z.1 z.2.1 z.2.2) ∂volume) I := by
  let W := EuclideanSpace ℝ (Fin (d - 1)) ×
    (ℝ × EuclideanSpace ℝ (Fin (d - 1)))
  let C : ℝ × W → Phase d := fun z =>
    cuspChartPhase Ψ z.1 z.2.1 z.2.2.1 z.2.2.2
  have hC : Continuous C := by
    let H := cuspPositiveFluxCoordinatesHomeomorph Ψ
    have heq : C = H.symm := by
      funext z
      apply H.injective
      rw [cuspPositiveFluxCoordinates_eq_homeomorph, H.apply_symm_apply]
      simpa [C] using cuspPositiveFluxChartCoordinates Ψ
        z.1 z.2.1 z.2.2.1 z.2.2.2
    rw [heq]
    exact H.symm.continuous
  let F : ℝ → W → ℝ := fun s z =>
    z.2.1 * u (C (s, z)) * GKEK.gibbsDensity U ε (C (s, z))
  have hmap : MapsTo C (I ×ˢ Set.univ)
      {x | ζ < (cuspPositiveFluxCoordinates Ψ x).1} := by
    rintro ⟨s, z⟩ ⟨hs, -⟩
    change ζ < (cuspPositiveFluxCoordinates Ψ
      (cuspChartPhase Ψ s z.1 z.2.1 z.2.2)).1
    rw [cuspPositiveFluxChartCoordinates]
    exact hI s hs
  have hu : ContinuousOn (fun z : ℝ × W => u (C z)) (I ×ˢ Set.univ) :=
    hcont.comp hC.continuousOn hmap
  have hρ' : ContinuousOn (fun z : ℝ × W =>
      GKEK.gibbsDensity U ε (C z)) (I ×ˢ Set.univ) :=
    hρ.comp hC.continuousOn hmap
  have hp₁ : ContinuousOn (fun z : ℝ × W => z.2.2.1) (I ×ˢ Set.univ) := by
    exact (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousOn
  have hF : ContinuousOn F.uncurry (I ×ˢ Set.univ) := by
    change ContinuousOn (fun z : ℝ × W => z.2.2.1 * u (C z) *
      GKEK.gibbsDensity U ε (C z)) (I ×ˢ Set.univ)
    exact (hp₁.mul hu).mul hρ'
  exact continuousOn_integral_of_compact_support hK hF (by
    intro s z hs hz
    change z.2.1 * u (cuspChartPhase Ψ s z.1 z.2.1 z.2.2) *
      GKEK.gibbsDensity U ε (cuspChartPhase Ψ s z.1 z.2.1 z.2.2) = 0
    rw [hvanish s hs z hz]
    simp)

private theorem cuspPositiveFluxChartTest {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (χ : EuclideanSpace ℝ (Fin (d - 1)) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    GKEK.IsPhaseTest (fun x => ψ (cuspPositiveFluxCoordinates Ψ x).1 *
      χ (cuspPositiveFluxCoordinates Ψ x).2) := by
  let H := cuspPositiveFluxCoordinatesHomeomorph Ψ
  let F : ℝ × (EuclideanSpace ℝ (Fin (d - 1)) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) → ℝ := fun z => ψ z.1 * χ z.2
  have hF : ContDiff ℝ ∞ F := by
    exact (hψ.comp contDiff_fst).mul (hχ.comp contDiff_snd)
  have hFc : HasCompactSupport F := by
    apply HasCompactSupport.of_support_subset_isCompact
      (hψc.isCompact.prod hχc.isCompact)
    rintro ⟨s, z⟩ hs
    have hsψ : ψ s ≠ 0 := by
      intro hz
      exact hs (by simp [F, hz])
    have hzχ : χ z ≠ 0 := by
      intro hz
      exact hs (by simp [F, hz])
    exact ⟨subset_tsupport ψ (Function.mem_support.mpr hsψ),
      subset_tsupport χ (Function.mem_support.mpr hzχ)⟩
  have hH : ContDiff ℝ ∞ (H : Phase d →
      ℝ × (EuclideanSpace ℝ (Fin (d - 1)) ×
        (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) := by
    let E := EuclideanSpace ℝ (Fin (d - 1))
    have hΨ : ContDiff ℝ ∞ (Ψ : Pos d → Chart (d - 1)) := by
      exact (⟨Ψ, Ψ.continuous⟩ : Pos d →ᴬ[ℝ] Chart (d - 1)).contDiff
    have hL : ContDiff ℝ ∞ (Ψ.linearIsometryEquiv : Pos d → Chart (d - 1)) :=
      Ψ.linearIsometryEquiv.contDiff
    have hdecode : ContDiff ℝ ∞ (WithLp.ofLp : Chart (d - 1) → ℝ × E) :=
      WithLp.contDiff_ofLp
    have hphaseq : ContDiff ℝ ∞ (Phase.q : Phase d → Pos d) :=
      WithLp.contDiff_ofLp.fst
    have hphasep : ContDiff ℝ ∞ (Phase.p : Phase d → Pos d) :=
      WithLp.contDiff_ofLp.snd
    have hq : ContDiff ℝ ∞ (fun x : Phase d => (WithLp.ofLp (Ψ x.q) : ℝ × E)) :=
      hdecode.comp (hΨ.comp hphaseq)
    have hp : ContDiff ℝ ∞
        (fun x : Phase d => (WithLp.ofLp (Ψ.linearIsometryEquiv x.p) : ℝ × E)) :=
      hdecode.comp (hL.comp hphasep)
    have h₁ := hq.fst
    have h₂ := hq.snd.prodMk (hp.fst.prodMk hp.snd)
    have hExplicit := h₁.prodMk h₂
    convert hExplicit using 1
    funext x
    rfl
  have heq : (fun x => ψ (cuspPositiveFluxCoordinates Ψ x).1 *
      χ (cuspPositiveFluxCoordinates Ψ x).2) = F ∘ H := by
    funext x
    simp [F, H, cuspPositiveFluxCoordinates_eq_homeomorph]
  rw [heq]
  constructor
  · exact hF.comp hH
  · exact hFc.comp_homeomorph H

private noncomputable def cuspPositiveFluxLongCoordinate {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) (x : Phase d) : ℝ :=
  (cuspPositiveFluxCoordinates Ψ x).1

private noncomputable def cuspPositiveFluxMomentumLongCoordinate {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) (x : Phase d) : ℝ :=
  ((cuspPositiveFluxCoordinates Ψ x).2.2).1

private theorem cuspPositiveFluxLongCoordinate_add {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) (q v : Pos d) :
    (WithLp.ofLp (Ψ (q + v))).1 =
      (WithLp.ofLp (Ψ q)).1 + (WithLp.ofLp (Ψ.linearIsometryEquiv v)).1 := by
  have h := Ψ.map_vadd q v
  change (WithLp.ofLp (Ψ (q + v))).1 = _
  rw [show q + v = v +ᵥ q by simp [add_comm]]
  rw [h]
  simp [WithLp.ofLp_add, add_comm]

private theorem cuspPositiveFluxLaplacian_eventuallyConst {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {x c} (hf : f =ᶠ[𝓝 x] fun _ => c) :
    Laplacian.laplacian f x = 0 := by
  have hiter : iteratedFDeriv ℝ 2 f x = iteratedFDeriv ℝ 2 (fun _ : E => c) x := by
    have hx : f x = c := hf.self_of_nhds
    have h' : f =ᶠ[𝓝[Set.univ] x] fun _ => c := hf.filter_mono inf_le_left
    have h := h'.iteratedFDerivWithin_eq (𝕜 := ℝ) hx 2
    simpa [iteratedFDerivWithin_univ] using h
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis f]
  change (∑ i,
      (iteratedFDeriv ℝ 2 f x) ![(stdOrthonormalBasis ℝ E) i,
        (stdOrthonormalBasis ℝ E) i]) = 0
  rw [hiter]
  simp [iteratedFDeriv_const_of_ne (by norm_num : 2 ≠ 0)]

private theorem cuspPositiveFluxChartTestAdjoint {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ)
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (χ : EuclideanSpace ℝ (Fin (d - 1)) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ)
    (x : Phase d) (hχone : ∀ᶠ z in 𝓝 (cuspPositiveFluxCoordinates Ψ x).2,
      χ z = 1) :
    GKEK.gibbsAdjointTestOperator .forward U γ ε
      (fun z => ψ (cuspPositiveFluxLongCoordinate Ψ z.2) *
        χ (cuspPositiveFluxCoordinates Ψ z.2).2) (0, x) =
      -cuspPositiveFluxMomentumLongCoordinate Ψ x *
        deriv ψ (cuspPositiveFluxLongCoordinate Ψ x) := by
  let s := cuspPositiveFluxLongCoordinate Ψ x
  let p₁ := cuspPositiveFluxMomentumLongCoordinate Ψ x
  let φ : Phase d → ℝ := fun y =>
    ψ (cuspPositiveFluxLongCoordinate Ψ y) * χ (cuspPositiveFluxCoordinates Ψ y).2
  let φ₀ : Phase d → ℝ := fun y => ψ (cuspPositiveFluxLongCoordinate Ψ y)
  let φq : Pos d → ℝ := fun q => φ (Phase.mk q x.p)
  let φq₀ : Pos d → ℝ := fun q => φ₀ (Phase.mk q x.p)
  let φp : Pos d → ℝ := fun p => φ (Phase.mk x.q p)
  have hcoordsCont : Continuous (cuspPositiveFluxCoordinates Ψ) := by
    convert (cuspPositiveFluxCoordinatesHomeomorph Ψ).continuous using 1
    funext y
    exact (cuspPositiveFluxCoordinates_eq_homeomorph Ψ y).symm
  have hmapq : Continuous (fun q : Pos d => Phase.mk q x.p) := by
    change Continuous (fun q : Pos d => WithLp.toLp 2 (q, x.p))
    exact (WithLp.prod_continuous_toLp 2 (Pos d) (Pos d)).comp
      (continuous_id.prodMk continuous_const)
  have hmapp : Continuous (fun p : Pos d => Phase.mk x.q p) := by
    change Continuous (fun p : Pos d => WithLp.toLp 2 (x.q, p))
    exact (WithLp.prod_continuous_toLp 2 (Pos d) (Pos d)).comp
      (continuous_const.prodMk continuous_id)
  have hcoordq : Continuous
      (fun q : Pos d => (cuspPositiveFluxCoordinates Ψ (Phase.mk q x.p)).2) :=
    continuous_snd.comp (hcoordsCont.comp hmapq)
  have hcoordp : Continuous
      (fun p : Pos d => (cuspPositiveFluxCoordinates Ψ (Phase.mk x.q p)).2) :=
    continuous_snd.comp (hcoordsCont.comp hmapp)
  have hχq : ∀ᶠ q in 𝓝 x.q,
      χ (cuspPositiveFluxCoordinates Ψ (Phase.mk q x.p)).2 = 1 :=
    hcoordq.continuousAt.tendsto.eventually hχone
  have hχp : ∀ᶠ p in 𝓝 x.p,
      χ (cuspPositiveFluxCoordinates Ψ (Phase.mk x.q p)).2 = 1 :=
    hcoordp.continuousAt.tendsto.eventually hχone
  have hφq : φq =ᶠ[𝓝 x.q] φq₀ := by
    filter_upwards [hχq] with q hq
    simp [φq, φq₀, φ, φ₀, hq]
  have hφp : φp =ᶠ[𝓝 x.p] fun _ => ψ s := by
    filter_upwards [hχp] with p hp
    have hlong : cuspPositiveFluxLongCoordinate Ψ (Phase.mk x.q p) = s := by
      simp [s, cuspPositiveFluxLongCoordinate, cuspPositiveFluxCoordinates,
        Phase.mk, Phase.q]
    simp [φp, φ, hp, hlong]
  have hqfun : ContDiff ℝ ∞ φq₀ := by
    have hΨ : ContDiff ℝ ∞ (Ψ : Pos d → Chart (d - 1)) := by
      exact (⟨Ψ, Ψ.continuous⟩ : Pos d →ᴬ[ℝ] Chart (d - 1)).contDiff
    have hlong : ContDiff ℝ ∞ (fun q : Pos d => (WithLp.ofLp (Ψ q)).1) := by
      exact (WithLp.contDiff_ofLp.fst).comp hΨ
    change ContDiff ℝ ∞ (ψ ∘ fun q : Pos d => (WithLp.ofLp (Ψ q)).1)
    exact hψ.comp hlong
  have hψd : HasDerivAt ψ (deriv ψ s) s :=
    (hψ.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hsline (t : ℝ) :
      cuspPositiveFluxLongCoordinate Ψ (Phase.mk (x.q + t • x.p) x.p) = s + t * p₁ := by
    change (WithLp.ofLp (Ψ (x.q + t • x.p))).1 = s + t * p₁
    rw [cuspPositiveFluxLongCoordinate_add]
    have hscale : (WithLp.ofLp (Ψ.linearIsometryEquiv (t • x.p))).1 = t * p₁ := by
      simp [p₁, cuspPositiveFluxMomentumLongCoordinate, cuspPositiveFluxCoordinates,
        Phase.p, WithLp.ofLp_smul, smul_eq_mul]
    rw [hscale]
    rfl
  have hcurve : HasDerivAt (fun t : ℝ => s + t * p₁) p₁ 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).const_mul p₁
    have h' := h.const_add s
    simpa [mul_comm] using h'
  have hψd' : HasDerivAt ψ (deriv ψ s) (s + (0 : ℝ) * p₁) := by
    simpa using hψd
  have hψcurve := hψd'.comp 0 hcurve
  have hqdiff : DifferentiableAt ℝ φq₀ x.q :=
    (hqfun.differentiable (by norm_num)).differentiableAt
  have hline₀ := hqdiff.hasFDerivAt.hasLineDerivAt x.p
  have hline₀' : HasDerivAt (fun t : ℝ => φq₀ (x.q + t • x.p))
      (fderiv ℝ φq₀ x.q x.p) 0 := by
    simpa [HasLineDerivAt] using hline₀
  have hlineEq : (fun t : ℝ => φq₀ (x.q + t • x.p)) =
      (fun t => ψ (s + t * p₁)) := by
    funext t
    simp [φq₀, φ₀, hsline t]
  have hlineψ : HasDerivAt (fun t : ℝ => φq₀ (x.q + t • x.p))
      (deriv ψ s * p₁) 0 := by
    rw [hlineEq]
    exact hψcurve
  have hderiv : fderiv ℝ φq₀ x.q x.p = deriv ψ s * p₁ :=
    hline₀'.unique hlineψ
  have hqderiv : HasFDerivAt φq (fderiv ℝ φq₀ x.q) x.q := by
    exact hqdiff.hasFDerivAt.congr_of_eventuallyEq hφq
  have hgradq : gradient φq x.q = gradient φq₀ x.q := by
    apply (InnerProductSpace.toDual ℝ (Pos d)).injective
    rw [toDual_gradient, toDual_gradient]
    exact hqderiv.fderiv
  have hgradqPair : inner ℝ x.p (gradient φq x.q) = deriv ψ s * p₁ := by
    rw [hgradq, real_inner_comm, inner_gradient_left, hderiv]
  have hpconst : HasFDerivAt (fun _ : Pos d => ψ s)
      (0 : Pos d →L[ℝ] ℝ) x.p := by
    simpa using (hasFDerivAt_const (ψ s) x.p)
  have hpderiv : HasFDerivAt φp (0 : Pos d →L[ℝ] ℝ) x.p :=
    hpconst.congr_of_eventuallyEq hφp
  have hgradp : gradient φp x.p = 0 := by
    apply (InnerProductSpace.toDual ℝ (Pos d)).injective
    rw [toDual_gradient]
    simpa using hpderiv.fderiv
  have hlap : Laplacian.laplacian φp x.p = 0 :=
    cuspPositiveFluxLaplacian_eventuallyConst hφp
  unfold GKEK.gibbsAdjointTestOperator GKEK.adjOp
  change -inner ℝ x.p (gradient φq x.q) +
      inner ℝ (gradient U x.q - γ • x.p) (gradient φp x.p) +
        γ * ε * Laplacian.laplacian φp x.p = _
  rw [hgradqPair, hgradp, hlap]
  dsimp [s, p₁]
  simp
  ring

/-- Equation (sh:eq:positive-flux): the Gibbs-weighted longitudinal flux has nonnegative
distributional derivative and vanishes at the exit collar. -/
theorem cuspPositiveFluxMonotonicity {d : ℕ}
    (U : Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε ζ δ : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hζδ : ζ < δ)
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (u Qk : Phase d → ℝ)
    (hzero : ∀ x, (WithLp.ofLp (Ψ x.q)).1 ≤ ζ → u x = 0 ∧ Qk x = 0)
    (hcollar : ∃ ρ, 0 < ρ ∧ ∀ x,
      δ - ρ ≤ (WithLp.ofLp (Ψ x.q)).1 → u x = 0 ∧ Qk x = 0)
    (hcont : ContinuousOn u {x | ζ < (WithLp.ofLp (Ψ x.q)).1})
    (hbounded : ∀ x, 0 ≤ u x)
    (G : Phase d → Pos d)
    (hgrad : GKEK.HasWeakMomentumGradientOn
      {x | ζ < (WithLp.ofLp (Ψ x.q)).1} u G)
    (hsource : GKEK.WeakNegativeGeneratorEquationOn .forward
      {x | ζ < (WithLp.ofLp (Ψ x.q)).1} U γ ε u (-Qk))
    (hQloc : LocallyIntegrableOn Qk
      {x | ζ < (WithLp.ofLp (Ψ x.q)).1} volume)
    (hQnn : ∀ᵐ x ∂(volume.restrict {x | ζ < (WithLp.ofLp (Ψ x.q)).1}),
      0 ≤ Qk x)
    (hpositive : ∀ x,
      (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1 ≤ 0 → u x = 0 ∧ Qk x = 0)
    (hcommon : ∀ I : Set ℝ, IsCompact I → I ⊆ Ioi ζ →
      ∃ K : Set (EuclideanSpace ℝ (Fin (d - 1)) × ℝ ×
        EuclideanSpace ℝ (Fin (d - 1))),
        IsCompact K ∧ ∀ x, (WithLp.ofLp (Ψ x.q)).1 ∈ I →
          ((WithLp.ofLp (Ψ x.q)).2,
            (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1,
            (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).2) ∉ K →
              u x = 0 ∧ Qk x = 0) :
    let R : ℝ → ℝ := fun s =>
      ∫ y, (∫ p₁, (∫ p',
        Qk (cuspChartPhase Ψ s y p₁ p') *
          Real.exp (-ham U (cuspChartPhase Ψ s y p₁ p') / ε)
        ∂volume) ∂volume) ∂volume
    ∃ Acont : ℝ → ℝ,
      ContinuousOn Acont (Ioi ζ) ∧
      LocallyIntegrable R volume ∧
      (∀ s, ζ < s → Acont s =
        ∫ y, (∫ p₁, (∫ p',
          p₁ * u (cuspChartPhase Ψ s y p₁ p') *
            Real.exp (-ham U (cuspChartPhase Ψ s y p₁ p') / ε)
          ∂volume) ∂volume) ∂volume) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioi ζ →
        -∫ s, Acont s * deriv φ s ∂volume =
          ∫ s, φ s * R s ∂volume) ∧
      MonotoneOn Acont (Ioi ζ) ∧
      ∃ ρ, 0 < ρ ∧
        (∀ x, δ - ρ ≤ (WithLp.ofLp (Ψ x.q)).1 → u x = 0 ∧ Qk x = 0) ∧
        ∀ s, δ - ρ ≤ s → Acont s = 0 := by
  dsimp only
  have _hζδ := hζδ
  have _hgrad := hgrad
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let D : Set (Phase d) := {x | ζ < (WithLp.ofLp (Ψ x.q)).1}
  let q₁ : Phase d → ℝ := fun x => (WithLp.ofLp (Ψ x.q)).1
  let p₁ : Phase d → ℝ := fun x =>
    (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1
  let ρ : Phase d → ℝ := GKEK.gibbsDensity U ε
  let F : Phase d → ℝ := fun x => p₁ x * u x * ρ x
  let S : Phase d → ℝ := fun x => Qk x * ρ x
  let R : ℝ → ℝ := fun s =>
    ∫ y, (∫ p₁, (∫ p',
      Qk (cuspChartPhase Ψ s y p₁ p') *
        GKEK.gibbsDensity U ε (cuspChartPhase Ψ s y p₁ p') ∂volume) ∂volume) ∂volume
  let Acont : ℝ → ℝ := fun s =>
    ∫ y, (∫ p₁, (∫ p',
      p₁ * u (cuspChartPhase Ψ s y p₁ p') *
        GKEK.gibbsDensity U ε (cuspChartPhase Ψ s y p₁ p') ∂volume) ∂volume) ∂volume
  have hphaseq : Continuous (fun x : Phase d => x.q) := by
    change Continuous (WithLp.fst : Phase d → Pos d)
    exact WithLp.continuous_fst 2 (Pos d) (Pos d)
  have hqchart : Continuous (fun x : Phase d => WithLp.ofLp (Ψ x.q)) := by
    change Continuous ((WithLp.ofLp : Chart (d - 1) → ℝ × E) ∘ Ψ ∘
      fun x : Phase d => x.q)
    exact (WithLp.prod_continuous_ofLp 2 ℝ E).comp (Ψ.continuous.comp hphaseq)
  have hq₁cont : Continuous q₁ := continuous_fst.comp hqchart
  have hD : IsOpen D := by
    exact isOpen_lt continuous_const hq₁cont
  have hphasep : Continuous (fun x : Phase d => x.p) := by
    change Continuous (WithLp.snd : Phase d → Pos d)
    exact WithLp.continuous_snd 2 (Pos d) (Pos d)
  have hpchart : Continuous
      (fun x : Phase d => WithLp.ofLp (Ψ.linearIsometryEquiv x.p)) := by
    change Continuous ((WithLp.ofLp : Chart (d - 1) → ℝ × E) ∘
      Ψ.linearIsometryEquiv ∘ fun x : Phase d => x.p)
    exact (WithLp.prod_continuous_ofLp 2 ℝ E).comp
      (Ψ.linearIsometryEquiv.continuous.comp hphasep)
  have hp₁cont : Continuous p₁ := continuous_fst.comp hpchart
  have hUproj : ContinuousOn U (Phase.q '' (Set.univ : Set (Phase d))) := by
    exact hUlip.continuous.continuousOn.mono (Set.subset_univ _)
  have hρcontOn : ContinuousOn (GKEK.gibbsDensity U ε) Set.univ :=
    (GKEK.Internal.Cauchy.weightedTestsEquivalenceDensityContinuousOn
      U ε hε Set.univ hUproj).1
  have hρcont : Continuous ρ := by
    exact continuousOn_univ.mp (by simpa [ρ] using hρcontOn)
  have hρpos : ∀ x, 0 < ρ x := by
    simpa [ρ] using
      (GKEK.Internal.Cauchy.weightedTestsEquivalenceDensityContinuousOn
        U ε hε Set.univ hUproj).2
  have hweightedEq := cuspPositiveFluxWeightedEquation U hUlip γ ε hγ hε
    D hD u Qk hsource hQloc hQnn hρcont.continuousOn hρpos
  have hweighted : ∀ Φ : Phase d → ℝ, GKEK.IsPhaseTest Φ →
      tsupport Φ ⊆ D →
      GKEK.GibbsWeightedPhaseTestPairing .forward D U γ ε u Φ =
        ∫ x in D, (-Qk x) * GKEK.gibbsDensity U ε x * Φ x ∂volume := by
    intro Φ hΦ hΦD
    rw [hweightedEq.2.2 Φ hΦ hΦD]
    exact cuspPositiveFluxSignedSource_weightedPairing D hD Qk hQloc hQnn
      (GKEK.gibbsDensity U ε) hρcont.continuousOn hρpos Φ
  have hlong := cuspPositiveFluxLongitudinalPairing U hUlip γ ε ζ hγ hε
    Ψ u Qk hsource.2.1 hQloc hweighted hcommon
  have hpair : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioi ζ →
      IntegrableOn (fun x => F x * deriv ψ (q₁ x)) D volume ∧
      IntegrableOn (fun x => S x * ψ (q₁ x)) D volume ∧
      (∫ x in D, F x * deriv ψ (q₁ x) ∂volume) =
        -(∫ x in D, S x * ψ (q₁ x) ∂volume) := by
    intro ψ hψ hψc hψD
    simpa [D, F, S, q₁, p₁, ρ] using hlong ψ hψ hψc hψD
  have hFcont : ContinuousOn F D := by
    change ContinuousOn (p₁ * u * ρ) D
    exact (hp₁cont.continuousOn.mul hcont).mul hρcont.continuousOn
  have hFnn : ∀ x, ζ < q₁ x → 0 ≤ F x := by
    intro x hx
    by_cases hp : p₁ x ≤ 0
    · have hu0 := (hpositive x (by simpa [p₁] using hp)).1
      simp [F, hu0]
    · have hp' : 0 < p₁ x := lt_of_not_ge hp
      exact mul_nonneg (mul_nonneg hp'.le (hbounded x)) (hρpos x).le
  obtain ⟨r, hrpos, hrcollar⟩ := hcollar
  let b : ℝ := δ - r
  have hFcollar : ∀ x, ζ < q₁ x → b ≤ q₁ x → F x = 0 := by
    intro x hx hb
    have hu0 := (hrcollar x (by simpa [b, q₁] using hb)).1
    simp [F, hu0]
  have hSnn : ∀ᵐ x ∂(volume.restrict D), 0 ≤ S x := by
    filter_upwards [hQnn] with x hx
    exact mul_nonneg hx (hρpos x).le
  have hFzeroMid := cuspPositiveFluxDensityZero ζ b q₁ F S hq₁cont
    hFcont hFnn hFcollar hSnn hpair
  have hFzero : ∀ x, x ∈ D → F x = 0 := by
    intro x hx
    by_cases hxb : q₁ x < b
    · exact hFzeroMid x (by simpa [D, q₁] using hx) hxb
    · have hb : b ≤ q₁ x := le_of_not_gt hxb
      have hu0 := (hrcollar x (by simpa [b, q₁] using hb)).1
      simp [F, hu0]
  have huD : ∀ x, x ∈ D → u x = 0 := by
    intro x hx
    by_cases hp : p₁ x ≤ 0
    · exact (hpositive x (by simpa [p₁] using hp)).1
    · have hp' : 0 < p₁ x := lt_of_not_ge hp
      have hmul : p₁ x * u x * ρ x = 0 := by
        simpa [F] using hFzero x hx
      have hleft : p₁ x * u x = 0 := by
        rcases mul_eq_zero.mp hmul with h | h
        · exact h
        · exact False.elim ((ne_of_gt (hρpos x)) h)
      rcases mul_eq_zero.mp hleft with hp0 | hu0
      · exact False.elim ((ne_of_gt hp') hp0)
      · exact hu0
  have huAll : ∀ x, u x = 0 := by
    intro x
    by_cases hx : ζ < q₁ x
    · exact huD x (by simpa [D, q₁] using hx)
    · exact (hzero x (by simpa [q₁] using le_of_not_gt hx)).1
  have hAzero : ∀ s, Acont s = 0 := by
    intro s
    simp [Acont, huAll]
  have hQzeroD := cuspPositiveFluxSourceAeZero U hUlip γ ε hγ hε
    D u Qk hsource huD
  have hQzeroOn : ∀ᵐ x ∂volume, x ∈ D → Qk x = 0 :=
    (ae_restrict_iff' hD.measurableSet).mp hQzeroD
  have hQzeroAll : ∀ᵐ x ∂(volume : Measure (Phase d)), Qk x = 0 := by
    filter_upwards [hQzeroOn] with x hx
    by_cases hxD : ζ < q₁ x
    · exact hx (by simpa [D, q₁] using hxD)
    · exact (hzero x (by simpa [q₁] using le_of_not_gt hxD)).2
  have hSzero : (fun x => Qk x * ρ x) =ᵐ[volume] 0 := by
    filter_upwards [hQzeroAll] with x hx
    simp [hx]
  have hRzero : R =ᵐ[volume] 0 := by
    have hslice := cuspPositiveFluxSliceAeZero Ψ (fun x => Qk x * ρ x)
      (cuspPositiveFluxSliceMeasurePreserving Ψ) hSzero
    simpa [R, ρ, GKEK.gibbsDensity] using hslice
  have hAeq : Acont = fun _ : ℝ => (0 : ℝ) := funext hAzero
  refine ⟨Acont, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hAeq]
    exact continuousOn_const
  · change LocallyIntegrable R volume
    exact (locallyIntegrable_congr hRzero).2 (locallyIntegrable_const 0)
  · intro s hs
    simp [Acont, GKEK.gibbsDensity]
  · intro φ hφ hφc hφD
    have hleft : (fun s => Acont s * deriv φ s) =ᵐ[volume] 0 := by
      filter_upwards [] with s
      simp [hAzero s]
    have hright : (fun s => φ s * R s) =ᵐ[volume] 0 := by
      filter_upwards [hRzero] with s hs
      simp [hs]
    calc
      -∫ s, Acont s * deriv φ s ∂volume = 0 := by
        rw [integral_congr_ae hleft]
        simp
      _ = ∫ s, φ s * R s ∂volume := by
        rw [integral_congr_ae hright]
        simp
  · intro s hs t ht hst
    rw [hAzero s, hAzero t]
  · refine ⟨r, hrpos, hrcollar, ?_⟩
    intro s hs
    exact hAzero s

end GKEK.Internal.Cusp

end
