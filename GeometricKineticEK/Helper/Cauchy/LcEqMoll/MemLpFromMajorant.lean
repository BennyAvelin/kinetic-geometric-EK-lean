/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.MomentumSobolev

/-!
# Local `L²` control from a time majorant
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Cauchy

set_option linter.style.haveILetI false in
/-- A step in the proof of the mollified equation through the initial time: a compact spatial
restriction of a function bounded by a time `L²` majorant is locally `L²` (proof of the mollified
equation through the initial time). -/
theorem lionsMemLp_of_compact_timeMajorant {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (I : Set ℝ) (K : Set (Phase d)) (hK : IsCompact K) (M : ℝ → ℝ)
    (hM : MemLp M 2 (volume.restrict I)) (a : ℝ × Phase d → E)
    (ha : AEStronglyMeasurable a ((volume.restrict I).prod volume))
    (hBound : ∀ᵐ t ∂(volume.restrict I), ∀ x ∈ K, ‖a (t, x)‖ ≤ M t) :
    MemLp a 2 (volume.restrict (I ×ˢ K)) := by
  have hprod :
      (volume : Measure (ℝ × Phase d)).restrict (I ×ˢ K) =
        (volume.restrict I).prod (volume.restrict K) := by
    rw [Measure.volume_eq_prod]
    exact (Measure.prod_restrict I K).symm
  rw [hprod]
  let μ : Measure ℝ := volume.restrict I
  let ν : Measure (Phase d) := volume.restrict K
  change MemLp a 2 (μ.prod ν)
  have hKfinite : ν Set.univ < ∞ := by
    dsimp [ν]
    rw [Measure.restrict_apply_univ]
    simpa using hK.measure_lt_top
  haveI instCauchyMollifiedEquationMemLpFromMajorantFinitePhaseRestrict : IsFiniteMeasure ν :=
    ⟨hKfinite⟩
  have hMprod : MemLp (fun z : ℝ × Phase d => M z.1) 2 (μ.prod ν) :=
    hM.comp_fst ν
  have ha' : AEStronglyMeasurable a (μ.prod ν) := by
    apply ha.mono_measure
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have hBound' : ∀ᵐ z ∂(μ.prod ν), ‖a z‖ ≤ ‖M z.1‖ := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hBound,
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hK.measurableSet)] with z ht hx
    exact (ht z.2 hx).trans (le_abs_self (M z.1))
  exact hMprod.of_le ha' hBound'

end GKEK.Internal.Cauchy

end
