/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
public import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.DensityContinuous
import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.PhaseDensity

/-! # Gibbs-weighted pairings of mollifications -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ENNReal Convolution

namespace GKEK.Internal.Wells

private theorem poissonGibbsMollifierDensityContinuous {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U) (ε : ℝ) (hε : 0 < ε) :
    Continuous (GKEK.gibbsDensity U ε) := by
  have hUproj : ContinuousOn U
      (GKEK.Phase.q '' (Set.univ : Set (GKEK.Phase d))) :=
    hU_lip.continuous.continuousOn.mono (Set.subset_univ _)
  have hρ := GKEK.Internal.Cauchy.weightedTestsEquivalenceDensityContinuousOn
    U ε hε Set.univ hUproj
  exact continuousOn_univ.mp hρ.1

private theorem poissonGibbsMollifierPairing_toLebesgue {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U) (ε : ℝ) (hε : 0 < ε)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K)
    {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : A →L[ℝ] F →L[ℝ] ℝ) (a : GKEK.Phase d → A) (f : GKEK.Phase d → F) :
    (∫ x in K, B (a x) (f x) ∂GKEK.gibbs U ε) =
      ∫ x, B (K.indicator (fun x => GKEK.gibbsDensity U ε x • a x) x)
        (f x) ∂volume := by
  let ρ : GKEK.Phase d → ℝ := GKEK.gibbsDensity U ε
  let ρe : GKEK.Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (ρ x)
  have hUproj : ContinuousOn U
      (GKEK.Phase.q '' (Set.univ : Set (GKEK.Phase d))) :=
    hU_lip.continuous.continuousOn.mono (Set.subset_univ _)
  have hDensity := GKEK.Internal.Cauchy.weightedTestsEquivalencePhaseDensityOnCompact
    U ε hε Set.univ hUproj K hK (Set.subset_univ _)
  have hρae : AEMeasurable ρe (volume.restrict K) := by
    simpa [ρe, ρ] using hDensity.1
  have hmeasure : (GKEK.gibbs U ε).restrict K =
      (volume.restrict K).withDensity ρe := by
    simpa [ρe, ρ] using hDensity.2
  rw [hmeasure]
  rw [integral_withDensity_eq_integral_toReal_smul₀ hρae
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  change (∫ x in K, (ρe x).toReal • B (a x) (f x) ∂volume) = _
  calc
    (∫ x in K, (ρe x).toReal • B (a x) (f x) ∂volume) =
        ∫ x in K, ρ x * B (a x) (f x) ∂volume := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      have hρpos : 0 < ρ x := by
        dsimp [ρ, GKEK.gibbsDensity]
        exact Real.exp_pos _
      change (ENNReal.ofReal (ρ x)).toReal • B (a x) (f x) = _
      rw [ENNReal.toReal_ofReal hρpos.le]
      simp only [smul_eq_mul]
    _ = ∫ x, K.indicator (fun x => ρ x * B (a x) (f x)) x ∂volume := by
      rw [← integral_indicator hK.measurableSet]
    _ = ∫ x, B (K.indicator (fun x => ρ x • a x) x) (f x) ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : x ∈ K
      · simp [hx, map_smul, smul_eq_mul]
      · simp [hx]

/-- The Gibbs pairing of a bounded-field mollification converges on each compact set. This is the
pairing step for the weighted log test step in the proof of Theorem (thm:poisson-flatness), using
the density equivalence. -/
theorem tendsto_poisson_gibbs_bilin_normed_convolution {d : ℕ} {A F : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (ε : ℝ) (hε : 0 < ε) (K : Set (GKEK.Phase d)) (hK : IsCompact K)
    (B : A →L[ℝ] F →L[ℝ] ℝ) (a : GKEK.Phase d → A)
    (ha : IntegrableOn a K volume) (f : GKEK.Phase d → F)
    (hf : MemLp f ∞ volume) (b : ℕ → ContDiffBump (0 : GKEK.Phase d))
    (hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0)) :
    Tendsto
      (fun n => ∫ x in K,
        B (a x) (((b n).normed volume ⋆[lsmul ℝ ℝ, volume] f) x)
          ∂GKEK.gibbs U ε)
      atTop
      (𝓝 (∫ x in K, B (a x) (f x) ∂GKEK.gibbs U ε)) := by
  let ρ : GKEK.Phase d → ℝ := GKEK.gibbsDensity U ε
  have hρcont : Continuous ρ := poissonGibbsMollifierDensityContinuous U hU_lip ε hε
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hρcont.continuousOn
  let C : ℝ := |C₀| + 1
  have hρbound : ∀ᵐ x ∂(volume.restrict K), ‖ρ x‖ ≤ C := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact le_trans (hC₀ x hx) (by dsimp [C]; linarith [le_abs_self C₀])
  have ha' : Integrable a (volume.restrict K) := by
    change Integrable a (volume.restrict K) at ha
    exact ha
  have hρmeas : AEStronglyMeasurable ρ (volume.restrict K) :=
    hρcont.measurable.aestronglyMeasurable.restrict
  have hρa : Integrable (fun x => ρ x • a x) (volume.restrict K) :=
    ha'.bdd_smul C hρmeas hρbound
  have hcoef : Integrable (K.indicator (fun x => ρ x • a x)) volume := by
    rw [integrable_indicator_iff hK.measurableSet]
    exact hρa
  have hlim := B.tendsto_integral_bilin_normed_convolution_top hb hcoef hf
  have hsource (n : ℕ) :
      (∫ x in K, B (a x)
        (((b n).normed volume ⋆[lsmul ℝ ℝ, volume] f) x)
          ∂GKEK.gibbs U ε) =
        ∫ x, B (K.indicator (fun x => ρ x • a x) x)
          (((b n).normed volume ⋆[lsmul ℝ ℝ, volume] f) x) ∂volume := by
    simpa only [ρ] using poissonGibbsMollifierPairing_toLebesgue
      U hU_lip ε hε K hK B a
        (((b n).normed volume ⋆[lsmul ℝ ℝ, volume] f))
  have htarget :
      (∫ x in K, B (a x) (f x) ∂GKEK.gibbs U ε) =
        ∫ x, B (K.indicator (fun x => ρ x • a x) x) (f x) ∂volume := by
    simpa only [ρ] using poissonGibbsMollifierPairing_toLebesgue
      U hU_lip ε hε K hK B a f
  simpa only [hsource, htarget] using hlim

end GKEK.Internal.Wells

end
