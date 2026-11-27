/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.ProductDensity
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.ParabolicOperatorBounds
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyGibbsMultiplier

/-!
# Gibbs test data on a compact spacetime set
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Cauchy

set_option linter.style.haveILetI false in
/-- The nonlinear limit step in the proof of Lemma (ca:lem:local-chain-rule), from the proof of the
nonlinear limit step in the proof of Lemma (ca:lem:local-chain-rule). On a compact spacetime set,
the Gibbs product is dominated by Lebesgue measure, and the formal test operator belongs to its
weighted `L²` space. -/
theorem localChainNonlinearLimit_gibbsTestData {d : ℕ} (U : Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (direction : GKEK.KineticOperatorDirection)
    (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K) (hKD : K ⊆ D)
    (ψ : ℝ × Phase d → ℝ) (hψ : IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ D) :
    let μ : Measure (ℝ × Phase d) := volume.restrict K
    let ν : Measure (ℝ × Phase d) := (volume.prod (gibbs U ε)).restrict K
    (∃ C : NNReal, ν ≤ (C : ℝ≥0∞) • μ) ∧
      MemLp (fun z => -dT ψ z - gibbsAdjointTestOperator direction U γ ε ψ z) 2 ν := by
  classical
  let μ : Measure (ℝ × Phase d) := volume.restrict K
  let ν : Measure (ℝ × Phase d) := (volume.prod (gibbs U ε)).restrict K
  change (∃ C : NNReal, ν ≤ (C : ℝ≥0∞) • μ) ∧
    MemLp (fun z => -dT ψ z - gibbsAdjointTestOperator direction U γ ε ψ z) 2 ν
  let Kp : Set (Phase d) := Prod.snd '' K
  let H : Set (ℝ × Phase d) := Set.univ ×ˢ Kp
  let ρ : ℝ × Phase d → ℝ≥0∞ :=
    fun z => ENNReal.ofReal (gibbsDensity U ε z.2)
  let μ₀ : Measure (ℝ × Phase d) := volume.prod volume
  have hKp : IsCompact Kp := hK.image continuous_snd
  have hKpD : Kp ⊆ Prod.snd '' D := by
    rintro x ⟨z, hz, rfl⟩
    exact ⟨z, hKD hz, rfl⟩
  have hProduct := weightedTestsEquivalenceProductDensityOnCompactBase U ε hε
    (Prod.snd '' D) hUloc.continuousOn Kp hKp hKpD volume
  have hH : K ⊆ H := by
    rintro z hz
    exact ⟨mem_univ z.1, ⟨z, hz, rfl⟩⟩
  have hDensityH : (volume.prod (gibbs U ε)).restrict H =
      (μ₀.restrict H).withDensity ρ := by
    simpa [H, Kp, ρ, μ₀] using hProduct.2
  have hUforce : LocallyLipschitzOn (GKEK.projQ (Prod.snd '' D)) U := by
    simpa [GKEK.projQ] using hUloc
  have hMultiplier := forceEnergyGibbsMultiplier U ε hε D hD hUforce
    (fun _ : ℝ × Phase d => (1 : ℝ)) contDiff_const
  have hρrealCont : ContinuousOn (fun z : ℝ × Phase d =>
      gibbsDensity U ε z.2) D := by
    simpa using hMultiplier.1
  obtain ⟨Bρ, hBρ⟩ := hK.exists_bound_of_continuousOn (hρrealCont.mono hKD)
  let M : ℝ := |Bρ| + 1
  have hM : 0 < M := by
    dsimp [M]
    positivity
  let C : NNReal := ⟨M, hM.le⟩
  have hCcast : ENNReal.ofReal M = (C : ℝ≥0∞) := by
    change ENNReal.ofReal M = ENNReal.ofNNReal (NNReal.mk M hM.le)
    exact ENNReal.ofReal_eq_coe_nnreal hM.le
  have hρbound : ∀ z ∈ K, gibbsDensity U ε z.2 ≤ M := by
    intro z hz
    have hnorm := hBρ z hz
    calc
      gibbsDensity U ε z.2 ≤ |gibbsDensity U ε z.2| := le_abs_self _
      _ = ‖gibbsDensity U ε z.2‖ := (Real.norm_eq_abs _).symm
      _ ≤ Bρ := hnorm
      _ ≤ |Bρ| := le_abs_self _
      _ ≤ M := by simp [M]
  have hDensityBound : ρ ≤ᵐ[μ₀.restrict K] fun _ => (C : ℝ≥0∞) := by
    apply (ae_restrict_iff' hK.measurableSet).2
    filter_upwards with z hz
    change ENNReal.ofReal (gibbsDensity U ε z.2) ≤ (C : ℝ≥0∞)
    calc
      ENNReal.ofReal (gibbsDensity U ε z.2) ≤ ENNReal.ofReal M :=
        ENNReal.ofReal_le_ofReal (hρbound z hz)
      _ = (C : ℝ≥0∞) := hCcast
  have hDensityK : ν = (μ₀.restrict K).withDensity ρ := by
    calc
      ν = ((volume.prod (gibbs U ε)).restrict H).restrict K := by
        dsimp [ν]
        exact (Measure.restrict_restrict_of_subset hH).symm
      _ = ((μ₀.restrict H).withDensity ρ).restrict K := by rw [hDensityH]
      _ = ((μ₀.restrict H).restrict K).withDensity ρ :=
        MeasureTheory.restrict_withDensity hK.measurableSet ρ
      _ = (μ₀.restrict K).withDensity ρ := by
        rw [Measure.restrict_restrict_of_subset hH]
  have hDomination : ν ≤ (C : ℝ≥0∞) • μ := by
    rw [hDensityK]
    have hwith := withDensity_mono hDensityBound
    simpa [μ, μ₀, Measure.volume_eq_prod, withDensity_const] using hwith
  let S : Set (ℝ × Phase d) := tsupport ψ
  let F : ℝ × Phase d → ℝ := fun z =>
    -dT ψ z - gibbsAdjointTestOperator direction U γ ε ψ z
  have hOperator := weightedTestsEquivalenceParabolicOperatorData U γ ε hγ hε
    D hD hUloc direction ψ hψ hψD
  rcases hOperator with ⟨hFmeas, _, hFsupport, _, B, hBnonneg, hFbound⟩
  have hSmeas : MeasurableSet S := hψ.2.measurableSet
  have hFboundS : ∀ᵐ z ∂((volume.prod volume).restrict S), ‖F z‖ ≤ B := by
    simpa [F, S] using hFbound.mono (fun z hz => hz.1)
  have hFboundAmbient : ∀ᵐ z ∂(volume.prod volume),
      z ∈ S → ‖F z‖ ≤ B := by
    rw [ae_restrict_iff' hSmeas] at hFboundS
    filter_upwards [hFboundS] with z hz hzS
    exact hz hzS
  have hFboundLeb : ∀ᵐ z ∂(volume : Measure (ℝ × Phase d)),
      z ∈ K → ‖F z‖ ≤ B := by
    have hFboundProduct : ∀ᵐ z ∂(volume.prod volume),
        z ∈ K → ‖F z‖ ≤ B := by
      filter_upwards [hFboundAmbient] with z hz hzK
      by_cases hzS : z ∈ S
      · exact hz hzS
      · have hFzero : F z = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hz => hzS (hFsupport hz))
        simpa [hFzero] using hBnonneg
    simpa only [Measure.volume_eq_prod] using hFboundProduct
  have hFboundμ : ∀ᵐ z ∂μ, ‖F z‖ ≤ B :=
    (ae_restrict_iff' hK.measurableSet).2 hFboundLeb
  letI instCauchyLocalChainNonlinearLimitFiniteLebesgue : IsFiniteMeasure μ := by
    exact isFiniteMeasure_restrict.mpr (hK.measure_lt_top.ne)
  letI instCauchyLocalChainNonlinearLimitFiniteScaled :
      IsFiniteMeasure ((C : ℝ≥0∞) • μ) :=
    Measure.smul_finite μ ENNReal.coe_ne_top
  letI instCauchyLocalChainNonlinearLimitFiniteGibbs : IsFiniteMeasure ν :=
    isFiniteMeasure_of_le ((C : ℝ≥0∞) • μ) hDomination
  have hFboundν : ∀ᵐ z ∂ν, ‖F z‖ ≤ B :=
    (Measure.absolutelyContinuous_of_le_smul hDomination).ae_le hFboundμ
  have hFtop : MemLp F ⊤ ν :=
    memLp_top_of_bound hFmeas.aestronglyMeasurable B hFboundν
  refine ⟨⟨C, hDomination⟩, ?_⟩
  simpa [F] using hFtop.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ ⊤)

end GKEK.Internal.Cauchy

end
