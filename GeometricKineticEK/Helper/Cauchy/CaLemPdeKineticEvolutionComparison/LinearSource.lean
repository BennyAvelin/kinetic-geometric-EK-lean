/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyGradientOnCompact
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.ForcePairing

/-!
# Linear source correction for kinetic comparison
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace GKEK.Internal.Cauchy

private theorem comparisonLinearSourceRestrictCompact
    {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    {μ : Measure α} {D K : Set α} (f : α → ℝ)
    (hsupp : Function.support f ⊆ K)
    (hf : IntegrableOn f K (μ.restrict D)) :
    Integrable f (μ.restrict D) := by
  exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hf

/-- The comparison step in the proof of Lemma (ca:lem:pde-kinetic-evolution): subtracting the weak
force-gradient pairing from the source preserves the ordinary parabolic subsolution inequality. -/
theorem comparisonLinearSource {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U)
    (D : Set (ℝ × Phase d)) (w r : ℝ × Phase d → ℝ)
    (G : ℝ × Phase d → Pos d)
    (hr : EssentiallyBoundedOn volume D r)
    (hG : HasWeakMomentumGradientSpacetimeOn D w G)
    (hO : ∀ ψ : ℝ × Phase d → ℝ, IsSmoothCompactTimePhaseTest ψ →
      tsupport ψ ⊆ D → (∀ z, 0 ≤ ψ z) →
      OrdinaryParabolicTestPairing .forward D U γ ε w ψ ≤
        ∫ z in D, r z * ψ z)
    : ∀ ψ : ℝ × Phase d → ℝ, IsSmoothCompactTimePhaseTest ψ →
      tsupport ψ ⊆ D → (∀ z, 0 ≤ ψ z) →
      OrdinaryParabolicTestPairing .forward D (fun _ => 0) γ ε w ψ ≤
        ∫ z in D, (r z - inner ℝ (gradient U z.2.q) (G z)) * ψ z := by
  intro ψ hψ hψD hψnonneg
  let K : Set (ℝ × Phase d) := tsupport ψ
  let μK : Measure (ℝ × Phase d) := volume.restrict K
  have hK : IsCompact K := by
    simpa [K, HasCompactSupport] using hψ.2
  have hKmeas : MeasurableSet K := hK.measurableSet
  have hKD : K ⊆ D := hψD
  set_option linter.style.haveILetI false in
  letI instCauchyComparisonLinearSourceFiniteK : IsFiniteMeasure μK := by
    refine ⟨?_⟩
    simpa [μK] using hK.measure_lt_top
  have hrD : MemLp r ⊤ (volume.restrict D) := by
    change MemLp r ⊤ (volume.restrict D) at hr
    exact hr
  have hrK : MemLp r ⊤ μK := by
    change MemLp r ⊤ (volume.restrict K)
    exact hrD.mono_measure (Measure.restrict_mono hKD le_rfl)
  obtain ⟨Bψ, hBψ⟩ := hK.exists_bound_of_continuousOn hψ.1.continuous.continuousOn
  let Cψ : ℝ := |Bψ| + 1
  have hCψ : 0 < Cψ := by dsimp [Cψ]; positivity
  have hψbound : ∀ᵐ z ∂μK, ‖ψ z‖ ≤ Cψ := by
    filter_upwards [ae_restrict_mem hKmeas] with z hz
    dsimp [μK]
    calc
      ‖ψ z‖ ≤ Bψ := hBψ z hz
      _ ≤ |Bψ| + 1 := by linarith [le_abs_self Bψ]
  have hψtop : MemLp ψ ⊤ μK :=
    memLp_top_of_bound hψ.1.continuous.measurable.aestronglyMeasurable Cψ hψbound
  have hrψtop : MemLp (fun z => r z * ψ z) ⊤ μK := hrK.mul hψtop
  have hrψone : MemLp (fun z => r z * ψ z) 1 μK :=
    hrψtop.mono_exponent (by norm_num)
  have hrψOnK : IntegrableOn (fun z => r z * ψ z) K volume := by
    change Integrable (fun z => r z * ψ z) μK
    exact memLp_one_iff_integrable.mp hrψone
  have hLipU : LocallyLipschitzOn (Set.univ : Set (Pos d)) U :=
    hLip.locallyLipschitzOn (s := Set.univ)
  let Kphase : Set (Phase d) := Prod.snd '' K
  let Kq : Set (Pos d) := Phase.q '' Kphase
  have hKphase : IsCompact Kphase := hK.image continuous_snd
  have hqcont : Continuous (fun x : Phase d => x.q) :=
    WithLp.continuous_fst 2 (Pos d) (Pos d)
  have hKq : IsCompact Kq := hKphase.image hqcont
  have hUdata := forceEnergyGradientOnCompact U Set.univ isOpen_univ hLipU
    Kq hKq (Set.subset_univ _)
  obtain ⟨M, hM0, hMU⟩ := hUdata.2
  have hgradUMeas : Measurable (fun z : ℝ × Phase d => gradient U z.2.q) :=
    hUdata.1.comp (hqcont.measurable.comp continuous_snd.measurable)
  have hGlocal : MemLp G 2 μK := hG.2.2.2.1 K hK hKD
  have hgradBound : ∀ z ∈ K, ‖gradient U z.2.q‖ ≤ M := by
    intro z hz
    have hzphase : z.2 ∈ Kphase := ⟨z, hz, rfl⟩
    have hzq : z.2.q ∈ Kq := ⟨z.2, hzphase, rfl⟩
    exact hMU z.2.q hzq
  have hforceMeas : AEStronglyMeasurable
      (fun z => inner ℝ (gradient U z.2.q) (G z) * ψ z) μK := by
    have hgradK : AEStronglyMeasurable (fun z : ℝ × Phase d => gradient U z.2.q) μK :=
      hgradUMeas.aestronglyMeasurable
    have hGK : AEStronglyMeasurable G μK := by
      exact hG.2.1.mono_measure (Measure.restrict_mono hKD le_rfl)
    exact (hgradK.inner hGK).mul hψ.1.continuous.measurable.aestronglyMeasurable
  have hforceBound : ∀ᵐ z ∂μK,
      ‖inner ℝ (gradient U z.2.q) (G z) * ψ z‖ ≤
        (‖M‖ * ‖Cψ‖) * ‖G z‖ := by
    filter_upwards [ae_restrict_mem hKmeas] with z hz
    have hψz : ‖ψ z‖ ≤ Cψ := hBψ z hz |>.trans (by linarith [le_abs_self Bψ])
    calc
      ‖inner ℝ (gradient U z.2.q) (G z) * ψ z‖ =
          ‖inner ℝ (gradient U z.2.q) (G z)‖ * ‖ψ z‖ := norm_mul _ _
      _ ≤ (‖gradient U z.2.q‖ * ‖G z‖) * Cψ := by
        gcongr
        exact norm_inner_le_norm (𝕜 := ℝ) _ _
      _ ≤ ‖M‖ * ‖Cψ‖ * ‖G z‖ := by
        calc
          (‖gradient U z.2.q‖ * ‖G z‖) * Cψ ≤ (M * ‖G z‖) * Cψ := by
            gcongr
            exact hgradBound z hz
          _ = (M * Cψ) * ‖G z‖ := by ring
          _ = (‖M‖ * ‖Cψ‖) * ‖G z‖ := by
            rw [Real.norm_eq_abs, abs_of_nonneg hM0,
              Real.norm_eq_abs, abs_of_nonneg (le_of_lt hCψ)]
  have hforceBoundInt :
      Integrable (fun z => (‖M‖ * ‖Cψ‖) * ‖G z‖) μK := by
    have hnorm : Integrable (fun z => ‖G z‖) μK := hGlocal.norm.integrable (by norm_num)
    simpa [mul_assoc, mul_left_comm, mul_comm] using hnorm.const_mul (‖M‖ * ‖Cψ‖)
  have hforceOnK : IntegrableOn
      (fun z => inner ℝ (gradient U z.2.q) (G z) * ψ z) K volume := by
    change Integrable (fun z => inner ℝ (gradient U z.2.q) (G z) * ψ z) μK
    exact hforceBoundInt.mono hforceMeas (by
      filter_upwards [hforceBound] with z hz
      have hnonneg : 0 ≤ (‖M‖ * ‖Cψ‖) * ‖G z‖ := by positivity
      calc
        ‖inner ℝ (gradient U z.2.q) (G z) * ψ z‖ ≤
            (‖M‖ * ‖Cψ‖) * ‖G z‖ := hz
        _ = ‖(‖M‖ * ‖Cψ‖) * ‖G z‖‖ := by
          rw [Real.norm_of_nonneg hnonneg])
  have hrψOnDCompact : IntegrableOn (fun z => r z * ψ z) K (volume.restrict D) := by
    change Integrable (fun z => r z * ψ z) ((volume.restrict D).restrict K)
    rw [Measure.restrict_restrict (μ := volume) (s := K) (t := D) hKmeas]
    rw [inter_eq_left.mpr hKD]
    exact hrψOnK
  have hrψsupport : Function.support (fun z => r z * ψ z) ⊆ K := by
    apply Function.support_subset_iff'.mpr
    intro z hz
    have hψzero : ψ z = 0 := image_eq_zero_of_notMem_tsupport (by simpa [K] using hz)
    simp [hψzero]
  have hrψOnD : Integrable (fun z => r z * ψ z) (volume.restrict D) :=
    comparisonLinearSourceRestrictCompact _ hrψsupport hrψOnDCompact
  have hforceOnDCompact : IntegrableOn
      (fun z => inner ℝ (gradient U z.2.q) (G z) * ψ z) K (volume.restrict D) := by
    change Integrable
      (fun z => inner ℝ (gradient U z.2.q) (G z) * ψ z)
        ((volume.restrict D).restrict K)
    rw [Measure.restrict_restrict (μ := volume) (s := K) (t := D) hKmeas]
    rw [inter_eq_left.mpr hKD]
    exact hforceOnK
  have hforceSupport : Function.support
      (fun z => inner ℝ (gradient U z.2.q) (G z) * ψ z) ⊆ K := by
    apply Function.support_subset_iff'.mpr
    intro z hz
    have hψzero : ψ z = 0 := image_eq_zero_of_notMem_tsupport (by simpa [K] using hz)
    simp [hψzero]
  have hforceOnD : Integrable
      (fun z => inner ℝ (gradient U z.2.q) (G z) * ψ z) (volume.restrict D) := by
    exact comparisonLinearSourceRestrictCompact _ hforceSupport hforceOnDCompact
  have hforcePair := comparisonForcePairing U γ ε hγ hε hLip D w G hG ψ hψ hψD
  have hsource := hO ψ hψ hψD hψnonneg
  have hsubtract :
      (∫ z in D, (r z - inner ℝ (gradient U z.2.q) (G z)) * ψ z) =
        (∫ z in D, r z * ψ z) -
          (∫ z in D, inner ℝ (gradient U z.2.q) (G z) * ψ z) := by
    calc
      _ = ∫ z in D,
          (r z * ψ z - inner ℝ (gradient U z.2.q) (G z) * ψ z) := by
        apply setIntegral_congr_fun hG.1.measurableSet
        intro z hz
        ring
      _ = _ := integral_sub hrψOnD hforceOnD
  rw [hforcePair] at hsource
  rw [hsubtract]
  linarith

end GKEK.Internal.Cauchy

end
