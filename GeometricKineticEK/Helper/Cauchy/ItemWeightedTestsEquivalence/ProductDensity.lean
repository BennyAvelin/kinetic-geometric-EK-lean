/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.PhaseDensity
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Compact Gibbs density on a spacetime product
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace GKEK.Internal.Cauchy

/-- A step in the proof of item (item:weighted-tests-equivalence): the Gibbs measure on a compact
spatial base has its expected density with respect to product Lebesgue measure. -/
theorem weightedTestsEquivalenceProductDensityOnCompactBase {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (D : Set (Phase d))
    (hU : ContinuousOn U (Phase.q '' D)) (K : Set (Phase d))
    (hK : IsCompact K) (hKD : K ⊆ D) (μ : Measure ℝ) [SFinite μ] :
    let ρ := fun z : ℝ × Phase d => ENNReal.ofReal (gibbsDensity U ε z.2)
    AEMeasurable ρ ((μ.prod volume).restrict (Set.univ ×ˢ K)) ∧
      (μ.prod (gibbs U ε)).restrict (Set.univ ×ˢ K) =
        ((μ.prod volume).restrict (Set.univ ×ˢ K)).withDensity ρ := by
  classical
  have cauchyWeightedTestsEquivalenceProductDensitySigmaFinite :
      SigmaFinite (gibbs U ε) := by
    rw [gibbs]
    infer_instance
  let ρK : Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (gibbsDensity U ε x)
  have hphase :=
    weightedTestsEquivalencePhaseDensityOnCompact U ε hε D hU K hK hKD
  have hρK : AEMeasurable ρK (volume.restrict K) := by
    change AEMeasurable
      (fun x : Phase d => ENNReal.ofReal (gibbsDensity U ε x)) (volume.restrict K)
    exact hphase.1
  have hmeasureK :
      (gibbs U ε).restrict K = (volume.restrict K).withDensity ρK := by
    change (gibbs U ε).restrict K =
      (volume.restrict K).withDensity
        (fun x : Phase d => ENNReal.ofReal (gibbsDensity U ε x))
    exact hphase.2
  have hρprod :
      AEMeasurable (fun z : ℝ × Phase d => ρK z.2)
        (μ.prod (volume.restrict K)) :=
    hρK.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := volume.restrict K))
  have hbase :
      μ.prod (volume.restrict K) = (μ.prod volume).restrict (Set.univ ×ˢ K) := by
    simpa only [Measure.restrict_univ] using
      (Measure.prod_restrict (μ := μ) (ν := volume) Set.univ K)
  refine ⟨?_, ?_⟩
  · change AEMeasurable
      (fun z : ℝ × Phase d => ρK z.2)
      ((μ.prod volume).restrict (Set.univ ×ˢ K))
    rw [← hbase]
    exact hρprod
  · change (μ.prod (gibbs U ε)).restrict (Set.univ ×ˢ K) =
      ((μ.prod volume).restrict (Set.univ ×ˢ K)).withDensity
        (fun z : ℝ × Phase d => ρK z.2)
    calc
      (μ.prod (gibbs U ε)).restrict (Set.univ ×ˢ K) =
          μ.prod ((gibbs U ε).restrict K) := by
            rw [← Measure.prod_restrict (μ := μ) (ν := gibbs U ε)
              Set.univ K, Measure.restrict_univ]
      _ = μ.prod ((volume.restrict K).withDensity ρK) := by
        rw [hmeasureK]
      _ = (μ.prod (volume.restrict K)).withDensity
          (fun z : ℝ × Phase d => ρK z.2) :=
        MeasureTheory.prod_withDensity_right₀ hρK
      _ = ((μ.prod volume).restrict (Set.univ ×ˢ K)).withDensity
          (fun z : ℝ × Phase d => ρK z.2) := by
        rw [hbase]
      _ = ((μ.prod volume).restrict (Set.univ ×ˢ K)).withDensity
          (fun z : ℝ × Phase d => ρK z.2) := rfl

end GKEK.Internal.Cauchy

end
