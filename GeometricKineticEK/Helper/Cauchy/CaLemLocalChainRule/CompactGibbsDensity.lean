/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.ProductDensity

/-!
# Compact Gibbs density on a spacetime compact set
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Cauchy

/-- A step in the proof of Lemma (ca:lem:local-chain-rule): the spacetime Gibbs measure restricted
to a compact set has density `gibbsDensity` with respect to product Lebesgue measure. -/
theorem local_chain_compact_gibbs_density {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (K : Set (ℝ × Phase d))
    (hK : IsCompact K)
    (hU : ContinuousOn U (Phase.q '' (Prod.snd '' K))) :
    let ρ := fun z : ℝ × Phase d => ENNReal.ofReal (gibbsDensity U ε z.2)
    AEMeasurable ρ ((volume.prod volume).restrict K) ∧
      (volume.prod (gibbs U ε)).restrict K =
        ((volume.prod volume).restrict K).withDensity ρ := by
  classical
  let K₀ : Set (Phase d) := Prod.snd '' K
  let H : Set (ℝ × Phase d) := Set.univ ×ˢ K₀
  let ρ : ℝ × Phase d → ℝ≥0∞ :=
    fun z => ENNReal.ofReal (gibbsDensity U ε z.2)
  have hK₀ : IsCompact K₀ := by
    exact hK.image continuous_snd
  have hDensity :=
    weightedTestsEquivalenceProductDensityOnCompactBase U ε hε K₀ hU K₀ hK₀
      (fun _ hx => hx) volume
  have hKH : K ⊆ H := by
    rintro z hz
    exact ⟨Set.mem_univ z.1, ⟨z, hz, rfl⟩⟩
  have hρH : AEMeasurable ρ ((volume.prod volume).restrict H) := by
    simpa [ρ, H, K₀] using hDensity.1
  have hμHK : (volume.prod volume).restrict K ≤ (volume.prod volume).restrict H :=
    Measure.restrict_mono hKH le_rfl
  have hρK : AEMeasurable ρ ((volume.prod volume).restrict K) :=
    hρH.mono_ac (Measure.absolutelyContinuous_of_le hμHK)
  have hKmeas : MeasurableSet K := hK.measurableSet
  have hDensityK : (volume.prod (gibbs U ε)).restrict K =
      ((volume.prod volume).restrict K).withDensity ρ := by
    calc
      (volume.prod (gibbs U ε)).restrict K =
          ((volume.prod (gibbs U ε)).restrict H).restrict K := by
            symm
            exact Measure.restrict_restrict_of_subset hKH
      _ = (((volume.prod volume).restrict H).withDensity ρ).restrict K := by
            rw [hDensity.2]
      _ = (((volume.prod volume).restrict H).restrict K).withDensity ρ :=
            MeasureTheory.restrict_withDensity hKmeas ρ
      _ = ((volume.prod volume).restrict K).withDensity ρ := by
            exact congrArg (fun μ => μ.withDensity ρ)
              (Measure.restrict_restrict_of_subset hKH)
  exact ⟨hρK, hDensityK⟩

end GKEK.Internal.Cauchy

end
