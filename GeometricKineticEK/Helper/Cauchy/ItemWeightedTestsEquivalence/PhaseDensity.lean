/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.WeakSolutions

/-!
# Compact Gibbs density on phase space
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace GKEK.Internal.Cauchy

/-- A step in the proof of item (item:weighted-tests-equivalence): the Gibbs density is measurable
on compact phase sets, and the restricted Gibbs measure has that density with respect to restricted
Lebesgue measure. -/
theorem weightedTestsEquivalencePhaseDensityOnCompact {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (_hε : 0 < ε) (D : Set (Phase d))
    (hU : ContinuousOn U (Phase.q '' D)) (K : Set (Phase d))
    (hK : IsCompact K) (hKD : K ⊆ D) :
    let ρ := fun x => ENNReal.ofReal (gibbsDensity U ε x)
    AEMeasurable ρ (volume.restrict K) ∧
      (gibbs U ε).restrict K = (volume.restrict K).withDensity ρ := by
  classical
  let ρ : Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (gibbsDensity U ε x)
  have hq : Continuous (Phase.q : Phase d → Pos d) :=
    WithLp.continuous_fst 2 (Pos d) (Pos d)
  have hp : Continuous (Phase.p : Phase d → Pos d) :=
    WithLp.continuous_snd 2 (Pos d) (Pos d)
  have hUcomp : ContinuousOn (fun x : Phase d => U x.q) K := by
    apply hU.comp hq.continuousOn
    intro x hx
    exact ⟨x, hKD hx, rfl⟩
  have hkinetic : ContinuousOn (fun x : Phase d => ‖x.p‖ ^ 2 / 2) K :=
    (((continuous_norm.comp hp).pow 2).div_const 2).continuousOn
  have hham : ContinuousOn (fun x : Phase d => ham U x) K := by
    convert hUcomp.add hkinetic using 1
    ext x
    rfl
  have hρreal : ContinuousOn (fun x : Phase d => gibbsDensity U ε x) K := by
    change ContinuousOn (fun x : Phase d => Real.exp (-ham U x / ε)) K
    exact Real.continuous_exp.comp_continuousOn (hham.neg.div_const ε)
  have hρcont : ContinuousOn ρ K := by
    change ContinuousOn
      (fun x : Phase d => ENNReal.ofReal (gibbsDensity U ε x)) K
    exact ENNReal.continuous_ofReal.comp_continuousOn hρreal
  have hρext : Measurable (K.piecewise ρ 0) :=
    hρcont.measurable_piecewise continuousOn_const hK.measurableSet
  have hρeq : ρ =ᵐ[volume.restrict K] K.piecewise ρ 0 := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    simp [hx]
  refine ⟨(aemeasurable_congr hρeq).2 hρext.aemeasurable, ?_⟩
  rw [gibbs, restrict_withDensity hK.measurableSet]
  rfl

end GKEK.Internal.Cauchy

end
