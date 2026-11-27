/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.MomentumSobolev

/-!
# Compact `L²` control from a time majorant
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Cauchy

set_option linter.style.haveILetI false in
/-- The mollified chain step in the proof of Lemma (ca:lem:local-chain-rule): a compact spacetime
restriction of a function bounded by a time `L²` majorant is in `L²` (proof of the mollified chain
step in the proof of Lemma (ca:lem:local-chain-rule)). -/
theorem localChainMollifiedMemLpOnCompact {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (K : Set (ℝ × Phase d)) (hK : IsCompact K) (B : ℝ × Phase d → E)
    (hB : AEStronglyMeasurable B (volume.restrict K))
    (hBound : ∃ M : ℝ → ℝ, MemLp M 2 volume ∧
      ∀ᵐ t ∂volume, ∀ x ∈ Prod.snd '' K, ‖B (t, x)‖ ≤ M t) :
    MemLp B 2 (volume.restrict K) := by
  obtain ⟨M, hM, hBound⟩ := hBound
  let X : Set (Phase d) := Prod.snd '' K
  have hX : IsCompact X := hK.image continuous_snd
  have hKrect : K ⊆ (Set.univ : Set ℝ) ×ˢ X := by
    rintro ⟨t, x⟩ hz
    exact ⟨Set.mem_univ t, ⟨(t, x), hz, rfl⟩⟩
  let ν : Measure (Phase d) := volume.restrict X
  have hrect : (volume : Measure (ℝ × Phase d)).restrict
      ((Set.univ : Set ℝ) ×ˢ X) = (volume : Measure ℝ).prod ν := by
    calc
      _ = ((volume : Measure ℝ).prod (volume : Measure (Phase d))).restrict
          (Set.univ ×ˢ X) := by rw [← Measure.volume_eq_prod ℝ (Phase d)]
      _ = (volume.restrict (Set.univ : Set ℝ)).prod (volume.restrict X) :=
          (Measure.prod_restrict _ _).symm
      _ = (volume : Measure ℝ).prod ν := by simp [ν]
  have hKmeasure : volume.restrict K ≤ (volume : Measure ℝ).prod ν := by
    calc
      volume.restrict K ≤ volume.restrict ((Set.univ : Set ℝ) ×ˢ X) :=
        Measure.restrict_mono_set _ hKrect
      _ = (volume : Measure ℝ).prod ν := hrect
  have hνfinite : ν Set.univ < ∞ := by
    dsimp [ν]
    rw [Measure.restrict_apply_univ]
    exact hX.measure_lt_top
  letI localChainMollifiedMemLpOnCompactFinitePhase : IsFiniteMeasure ν := ⟨hνfinite⟩
  have hMprod : MemLp (fun z : ℝ × Phase d => M z.1) 2 ((volume : Measure ℝ).prod ν) :=
    hM.comp_fst ν
  have hBoundProd : ∀ᵐ z ∂((volume : Measure ℝ).prod ν),
      ‖B z‖ ≤ ‖M z.1‖ := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hBound,
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hX.measurableSet)] with z ht hx
    exact (ht z.2 hx).trans (le_abs_self (M z.1))
  have hMrestrict : MemLp (fun z : ℝ × Phase d => M z.1) 2 (volume.restrict K) :=
    hMprod.mono_measure hKmeasure
  have hBoundRestrict : ∀ᵐ z ∂(volume.restrict K), ‖B z‖ ≤ ‖M z.1‖ :=
    ae_mono hKmeasure hBoundProd
  exact hMrestrict.of_le hB hBoundRestrict

end GKEK.Internal.Cauchy

end
