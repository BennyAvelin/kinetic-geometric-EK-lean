/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.WeakSolutions

/-!
# Local integrability of stationary time lifts
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology

namespace GKEK.Internal.Cauchy

set_option linter.style.haveILetI false in
/-- The operator substitution step in the proof of Lemma (ca:lem:kinetic-local-estimates); adjoining
time preserves local integrability of a stationary phase function. -/
theorem locallyIntegrableOn_snd_time_prod {d : ℕ} {I : Set ℝ} {D : Set (Phase d)}
    (f : Phase d → ℝ) (hf : LocallyIntegrableOn f D volume) :
    LocallyIntegrableOn (fun z : ℝ × Phase d => f z.2) (I ×ˢ D) (volume.prod volume) := by
  intro z hz
  rcases Set.mem_prod.mp hz with ⟨ht, hx⟩
  rcases hf z.2 hx with ⟨P, hP, hPint⟩
  let T : Set ℝ := Set.Icc (z.1 - 1) (z.1 + 1)
  have hT : T ∈ 𝓝[I] z.1 := by
    apply mem_nhdsWithin_of_mem_nhds
    exact Icc_mem_nhds (by linarith) (by linarith)
  have hTP : T ×ˢ P ∈ 𝓝[I ×ˢ D] z := by
    apply mem_nhdsWithin_prod_iff.mpr
    exact ⟨T, hT, P, hP, subset_rfl⟩
  have hTcompact : IsCompact T := isCompact_Icc
  haveI cauchyStationaryLocalIntegrabilityFiniteTimeRestrict :
      IsFiniteMeasure (volume.restrict T) :=
    ⟨by simpa using hTcompact.measure_lt_top⟩
  refine ⟨T ×ˢ P, hTP, ?_⟩
  rw [IntegrableOn, ← Measure.prod_restrict]
  exact Integrable.comp_snd hPint (volume.restrict T)

end GKEK.Internal.Cauchy
