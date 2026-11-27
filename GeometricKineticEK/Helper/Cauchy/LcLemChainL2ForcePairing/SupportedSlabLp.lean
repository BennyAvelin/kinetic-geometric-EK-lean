/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.MomentumSobolev

/-!
# Extending supported slab norms
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace GKEK.Internal.Cauchy

/-- The L² force pairing step in the proof of the initial-value chain rule for the L² weak class,
supporting the full-slab argument: a function supported spatially in `K` has the same `L²` norm on
the slab over `K` and any measurable larger slab over `K'`. -/
theorem lionsForcePairingSupportedSlabLp {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (T : ℝ) (K K' : Set (Phase d)) (hK : MeasurableSet K) (hK' : MeasurableSet K')
    (hKK' : K ⊆ K') (f : ℝ × Phase d → E)
    (hf : MemLp f 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)))
    (hsupp : ∀ z, z.2 ∉ K → f z = 0) :
    let μ' := (volume.prod volume).restrict (Ioo 0 T ×ˢ K')
    MemLp f 2 μ' ∧
      eLpNorm f 2 μ' = eLpNorm f 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) := by
  classical
  let S : Set (ℝ × Phase d) := Ioo 0 T ×ˢ K
  let S' : Set (ℝ × Phase d) := Ioo 0 T ×ˢ K'
  let μ' : Measure (ℝ × Phase d) := (volume.prod volume).restrict S'
  have hS : MeasurableSet S := measurableSet_Ioo.prod hK
  have hS' : MeasurableSet S' := measurableSet_Ioo.prod hK'
  have hSS' : S ⊆ S' := Set.prod_mono (Subset.rfl) hKK'
  have hμ : (volume.restrict (Ioo 0 T)).prod (volume.restrict K) =
      (volume : Measure (ℝ × Phase d)).restrict S := by
    dsimp [S]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ (Phase d)]
  have hμ' : μ' = (volume : Measure (ℝ × Phase d)).restrict S' := by
    dsimp [μ', S']
    rw [← Measure.volume_eq_prod ℝ (Phase d)]
  have hμRestrict :
      (volume.restrict (Ioo 0 T)).prod (volume.restrict K) = μ'.restrict S := by
    rw [hμ', Measure.restrict_restrict_of_subset hSS', hμ]
  have hfae : f =ᵐ[μ'] S.indicator f := by
    filter_upwards [MeasureTheory.ae_restrict_mem hS'] with z hz
    rcases hz with ⟨hzT, _⟩
    by_cases hzK : z.2 ∈ K
    · have hzS : z ∈ S := ⟨hzT, hzK⟩
      rw [Set.indicator_of_mem hzS]
    · have hzero := hsupp z hzK
      have hzS : z ∉ S := by
        rintro ⟨_, hx⟩
        exact hzK hx
      rw [Set.indicator_of_notMem hzS, hzero]
  have hmemIndicator : MemLp (S.indicator f) 2 μ' := by
    rw [memLp_indicator_iff_restrict hS.nullMeasurableSet, ← hμRestrict]
    exact hf
  have hmem : MemLp f 2 μ' := (memLp_congr_ae hfae).2 hmemIndicator
  have hnorm : eLpNorm f 2 μ' = eLpNorm (S.indicator f) 2 μ' :=
    eLpNorm_congr_ae (p := 2) hfae
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet] at hnorm
  rw [← hμRestrict] at hnorm
  simpa only [μ'] using And.intro hmem hnorm

end Cauchy

end Internal

end GKEK

end
