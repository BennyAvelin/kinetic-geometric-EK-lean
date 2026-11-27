/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRule.CompactGibbsDensity
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.ParabolicPairingLimits

import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Ordinary parabolic identity from its Gibbs weighted form
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cauchy

private theorem localChainRule_integral_eq_of_supportedOn {α : Type*}
    [TopologicalSpace α] [MeasurableSpace α]
    (μ : Measure α) (A K : Set α) (hA : MeasurableSet A) (hKA : K ⊆ A)
    (f g : α → ℝ) (hSupport : tsupport g ⊆ K) :
    (∫ x in A, f x * g x ∂μ) = ∫ x in K, f x * g x ∂μ := by
  have hzero : ∀ x ∈ A \ (A ∩ K), f x * g x = 0 := by
    intro x hx
    have hxK : x ∉ K := fun hK => hx.2 ⟨hx.1, hK⟩
    have hnot : x ∉ tsupport g := fun h => hxK (hSupport h)
    have hg : g x = 0 := image_eq_zero_of_notMem_tsupport hnot
    simp [hg]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hA
    (by intro x hx; exact hx.1) hzero]
  rw [inter_eq_right.mpr hKA]

/-- A step in the proof of Lemma (ca:lem:local-chain-rule): the weighted parabolic source identity
implies its ordinary Lebesgue form, using the compact Gibbs density and parabolic pairing limits. -/
theorem local_chain_ordinary_of_weighted {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (direction : KineticOperatorDirection) (D : Set (ℝ × Phase d))
    (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U)
    (f r : ℝ × Phase d → ℝ)
    (hf : LocallyIntegrableOn f D (volume.prod volume))
    (hr : LocallyIntegrableOn r D (volume.prod volume))
    (hweighted : ∀ ψ, IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D →
      GibbsWeightedParabolicTestPairing direction D U γ ε f ψ =
        ∫ z in D, r z * ψ z ∂(volume.prod (gibbs U ε)))
    (ψ : ℝ × Phase d → ℝ) (hψ : IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ D) :
    OrdinaryParabolicTestPairing direction D U γ ε f ψ =
      ∫ z in D, r z * ψ z ∂(volume.prod volume) := by
  classical
  let μV : Measure (ℝ × Phase d) := volume.prod volume
  let μG : Measure (ℝ × Phase d) := volume.prod (gibbs U ε)
  let K : Set (ℝ × Phase d) := tsupport ψ
  let ρ : ℝ × Phase d → ℝ := fun z => gibbsDensity U ε z.2
  let ρENN : ℝ × Phase d → ℝ≥0∞ := fun z => ENNReal.ofReal (ρ z)
  let w : ℝ × Phase d → ℝ := fun z => ρ z * r z
  have hK : IsCompact K := hψ.2
  have hKmeas : MeasurableSet K := hK.measurableSet
  have hKD : K ⊆ D := hψD
  have hUcont : ContinuousOn U (Phase.q '' (Prod.snd '' K)) :=
    hUloc.continuousOn.mono (image_mono (image_mono hKD))
  have hdensity := local_chain_compact_gibbs_density U ε hε K hK hUcont
  have hρENNmeas : AEMeasurable ρENN (μV.restrict K) := by
    simpa [ρENN, ρ, μV] using hdensity.1
  have hmeasure : μG.restrict K = (μV.restrict K).withDensity ρENN := by
    simpa [ρENN, ρ, μG, μV] using hdensity.2
  have hρpos (z : ℝ × Phase d) : 0 < ρ z := by
    dsimp [ρ]
    exact Real.exp_pos _
  have hρENNfinite : ∀ᵐ z ∂(μV.restrict K), ρENN z < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have htoReal (z : ℝ × Phase d) : (ρENN z).toReal = ρ z := by
    dsimp [ρENN]
    exact ENNReal.toReal_ofReal (le_of_lt (hρpos z))
  have hq : Continuous (fun z : ℝ × Phase d => z.2.q) :=
    (WithLp.continuous_fst 2 (Pos d) (Pos d)).comp continuous_snd
  have hp : Continuous (fun z : ℝ × Phase d => z.2.p) :=
    (WithLp.continuous_snd 2 (Pos d) (Pos d)).comp continuous_snd
  have hUq : ContinuousOn (fun z : ℝ × Phase d => U z.2.q) K := by
    apply hUcont.comp hq.continuousOn
    intro z hz
    exact ⟨z.2, ⟨z, hz, rfl⟩, rfl⟩
  have hkin : ContinuousOn (fun z : ℝ × Phase d => ‖z.2.p‖ ^ 2 / 2) K :=
    ((continuous_pow 2).comp_continuousOn (continuous_norm.comp hp).continuousOn).div_const 2
  have hham : ContinuousOn
      (fun z : ℝ × Phase d => U z.2.q + ‖z.2.p‖ ^ 2 / 2) K := hUq.add hkin
  have hρcontinuous : ContinuousOn ρ K := by
    change ContinuousOn
      (fun z : ℝ × Phase d => Real.exp (-(U z.2.q + ‖z.2.p‖ ^ 2 / 2) / ε)) K
    have hexp : Continuous (fun y : ℝ => Real.exp (-y / ε)) := by fun_prop
    exact hexp.comp_continuousOn hham
  have hrK : IntegrableOn r K μV := by
    simpa [μV] using hr.integrableOn_compact_subset hKD hK
  have hρr : IntegrableOn w K μV := by
    change IntegrableOn (fun z : ℝ × Phase d => ρ z * r z) K μV
    simpa [w, mul_comm] using hrK.mul_continuousOn hρcontinuous hK
  obtain ⟨vPlus, vMinus, htests, hUniformPlus, _hUniformMinus, hpairings⟩ :=
    weightedTestsEquivalenceParabolicPairingLimits U γ ε hγ hε D hD hUloc
      direction ψ hψ hψD
  have hfK : IntegrableOn f K μV := by
    simpa [μV] using hf.integrableOn_compact_subset hKD hK
  have hfKD : IntegrableOn f K (μV.restrict D) := by
    change Integrable f ((μV.restrict D).restrict K)
    rw [Measure.restrict_restrict (μ := μV) (s := K) (t := D) hKmeas]
    rw [inter_eq_left.mpr hKD]
    exact hfK
  have hoperatorLimit :=
    hpairings D hD.measurableSet (subset_rfl : D ⊆ D) f hfKD
  have hlimitIntegrand :
      (fun z : ℝ × Phase d => (ψ z / ρ z) * w z) = fun z => r z * ψ z := by
    funext z
    dsimp [w]
    field_simp [ne_of_gt (hρpos z)]
  have hsourceLimitIntegrable :
      IntegrableOn (fun z : ℝ × Phase d => (ψ z / ρ z) * w z) K μV := by
    have hrψ : IntegrableOn (fun z : ℝ × Phase d => r z * ψ z) K μV := by
      exact hrK.mul_continuousOn hψ.1.continuous.continuousOn hK
    rw [hlimitIntegrand]
    exact hrψ
  have htestIntegrable (j : ℕ) :
      IntegrableOn (fun z : ℝ × Phase d => vPlus j z * w z) K μV := by
    have h := hρr.mul_continuousOn (htests j).1.1.continuous.continuousOn hK
    simpa [mul_comm] using h
  have htestMeasurable : ∀ᶠ j in atTop,
      AEStronglyMeasurable (fun z : ℝ × Phase d => vPlus j z * w z)
        (μV.restrict K) := by
    filter_upwards [] with j
    exact (htestIntegrable j).aestronglyMeasurable
  have hsourceLimit :=
    hUniformPlus.tendsto_integral_smul_of_integrable htestMeasurable hρr
      hsourceLimitIntegrable
  have hsourceTarget :
      (∫ z in K, (ψ z / ρ z) * w z ∂μV) =
        ∫ z in D, r z * ψ z ∂μV := by
    calc
      (∫ z in K, (ψ z / ρ z) * w z ∂μV) =
          ∫ z in K, r z * ψ z ∂μV := by
            rw [hlimitIntegrand]
      _ = ∫ z in D, r z * ψ z ∂μV :=
        (localChainRule_integral_eq_of_supportedOn μV D K hD.measurableSet hKD
          r ψ subset_rfl).symm
  have hsourcePairingLimit :
      Tendsto (fun j => ∫ z in D, r z * vPlus j z ∂μG) atTop
        (𝓝 (∫ z in D, r z * ψ z ∂μV)) := by
    have hReweight (j : ℕ) :
        (∫ z in D, r z * vPlus j z ∂μG) =
          ∫ z, vPlus j z * w z ∂(μV.restrict K) := by
      calc
        (∫ z in D, r z * vPlus j z ∂μG) =
            ∫ z in K, r z * vPlus j z ∂μG :=
          localChainRule_integral_eq_of_supportedOn μG D K hD.measurableSet hKD
            r (vPlus j) (htests j).2.2.1
        _ = ∫ z, vPlus j z * w z ∂(μV.restrict K) := by
          rw [hmeasure, integral_withDensity_eq_integral_toReal_smul₀
            hρENNmeas hρENNfinite]
          apply integral_congr_ae
          filter_upwards [] with z
          simp only [smul_eq_mul, htoReal]
          dsimp [w]
          ring
    simpa only [hReweight, hsourceTarget, smul_eq_mul, ρ, w] using hsourceLimit
  have hweightedSeq (j : ℕ) :
      GibbsWeightedParabolicTestPairing direction D U γ ε f (vPlus j) =
        ∫ z in D, r z * vPlus j z ∂μG :=
    hweighted (vPlus j) (htests j).1 ((htests j).2.2.1.trans hψD)
  have hweightedLimit :
      Tendsto (fun j => GibbsWeightedParabolicTestPairing direction D U γ ε f
          (vPlus j)) atTop (𝓝 (∫ z in D, r z * ψ z ∂μV)) := by
    simpa only [hweightedSeq] using hsourcePairingLimit
  have hpairingEq := tendsto_nhds_unique hoperatorLimit.1 hweightedLimit
  simpa [μV] using hpairingEq

end GKEK.Internal.Cauchy

end
