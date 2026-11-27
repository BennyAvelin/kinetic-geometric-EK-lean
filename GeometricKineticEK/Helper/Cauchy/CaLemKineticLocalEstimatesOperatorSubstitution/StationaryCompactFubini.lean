/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.WeakSolutions

/-!
# Compactly supported Fubini for stationary functions
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace GKEK.Internal.Cauchy

/-- For a stationary locally integrable factor and a bounded measurable multiplier with compact
support, the product integral over a time-phase rectangle is the iterated integral (the operator
substitution step in the proof of Lemma (ca:lem:kinetic-local-estimates), source application). -/
theorem stationary_mul_setIntegral_eq_integral_slices {d : ℕ} {I : Set ℝ}
    {D : Set (Phase d)} (f : Phase d → ℝ) (hf : LocallyIntegrableOn f D volume)
    (a : ℝ × Phase d → ℝ) (ha : Measurable a) (K : Set (ℝ × Phase d))
    (hK : IsCompact K) (hKD : K ⊆ I ×ˢ D) (hzero : ∀ z ∉ K, a z = 0)
    (hbound : ∃ C : ℝ, ∀ z ∈ K, ‖a z‖ ≤ C) :
    IntegrableOn (fun z => f z.2 * a z) (I ×ˢ D) (volume.prod volume) ∧
      IntegrableOn (fun t => ∫ x in D, f x * a (t, x) ∂volume) I volume ∧
      (∫ z in I ×ˢ D, f z.2 * a z ∂(volume.prod volume)) =
        ∫ t in I, (∫ x in D, f x * a (t, x) ∂volume) ∂volume := by
  classical
  let T : Set ℝ := Prod.fst '' K
  let P : Set (Phase d) := Prod.snd '' K
  let timeCut : ℝ → ℝ := T.indicator (fun _ => (1 : ℝ))
  let phaseCut : Phase d → ℝ := P.indicator f
  have hTcompact : IsCompact T := by
    exact hK.image continuous_fst
  have hPcompact : IsCompact P := by
    exact hK.image continuous_snd
  have hPD : P ⊆ D := by
    rintro x ⟨z, hz, rfl⟩
    exact (hKD hz).2
  have hfP : IntegrableOn f P volume :=
    hf.integrableOn_compact_subset hPD hPcompact
  have htimeCut : Integrable timeCut volume := by
    have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) T volume :=
      integrableOn_const (ne_of_lt hTcompact.measure_lt_top)
    exact hconst.integrable_indicator hTcompact.measurableSet
  have hphaseCut : Integrable phaseCut volume :=
    hfP.integrable_indicator hPcompact.measurableSet
  have hbase : Integrable (fun z : ℝ × Phase d => timeCut z.1 * phaseCut z.2)
      (volume.prod volume) := by
    exact htimeCut.mul_prod hphaseCut
  obtain ⟨C, hC⟩ := hbound
  have haBound : ∀ z, ‖a z‖ ≤ max C 0 := by
    intro z
    by_cases hz : z ∈ K
    · exact (hC z hz).trans (le_max_left C 0)
    · rw [hzero z hz]
      simp
  have hmul : Integrable
      (fun z : ℝ × Phase d => (timeCut z.1 * phaseCut z.2) * a z)
      (volume.prod volume) :=
    hbase.mul_bdd ha.aestronglyMeasurable (Filter.Eventually.of_forall haBound)
  have hKTP : K ⊆ T ×ˢ P := by
    rintro z hz
    exact ⟨⟨z, hz, rfl⟩, ⟨z, hz, rfl⟩⟩
  have hprod : Integrable (fun z : ℝ × Phase d => f z.2 * a z)
      (volume.prod volume) := by
    apply hmul.congr
    filter_upwards with z
    by_cases hz : z ∈ T ×ˢ P
    · rcases hz with ⟨ht, hp⟩
      simp [timeCut, phaseCut, ht, hp]
    · rcases not_and_or.mp hz with ht | hp
      · have hzK : z ∉ K := fun hzK => ht ((hKTP hzK).1)
        simp [timeCut, phaseCut, ht, hzero z hzK]
      · have hzK : z ∉ K := fun hzK => hp ((hKTP hzK).2)
        simp [timeCut, phaseCut, hp, hzero z hzK]
  have hsection (t : ℝ) :
      (∫ x in D, f x * a (t, x) ∂volume) =
        ∫ x, f x * a (t, x) ∂volume := by
    by_cases ht : t ∈ I
    · apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hxK : (t, x) ∉ K := by
        intro hxK
        exact hx ((hKD hxK).2)
      rw [hzero (t, x) hxK]
      simp
    · have hzeroSlice : ∀ x, a (t, x) = 0 := by
        intro x
        apply hzero
        intro hxK
        exact ht ((hKD hxK).1)
      simp [hzeroSlice]
  have hinner : Integrable (fun t : ℝ => ∫ x, f x * a (t, x) ∂volume) volume :=
    hprod.integral_prod_left
  have hinnerD : Integrable
      (fun t : ℝ => ∫ x in D, f x * a (t, x) ∂volume) volume := by
    apply hinner.congr
    filter_upwards with t
    exact (hsection t).symm
  have hrect :
      (∫ z in I ×ˢ D, f z.2 * a z ∂(volume.prod volume)) =
        ∫ z, f z.2 * a z ∂(volume.prod volume) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hzK : z ∉ K := fun hzK => hz (hKD hzK)
    rw [hzero z hzK]
    simp
  have houter :
      (∫ t in I, (∫ x, f x * a (t, x) ∂volume) ∂volume) =
        ∫ t, (∫ x, f x * a (t, x) ∂volume) ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have hzeroSlice : ∀ x, a (t, x) = 0 := by
      intro x
      apply hzero
      intro hzK
      exact ht ((hKD hzK).1)
    simp [hzeroSlice]
  have houterSections :
      (∫ t in I, (∫ x, f x * a (t, x) ∂volume) ∂volume) =
        ∫ t in I, (∫ x in D, f x * a (t, x) ∂volume) ∂volume := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t => (hsection t).symm
  refine ⟨hprod.integrableOn, hinnerD.integrableOn, ?_⟩
  calc
    (∫ z in I ×ˢ D, f z.2 * a z ∂(volume.prod volume)) =
        ∫ z, f z.2 * a z ∂(volume.prod volume) := hrect
    _ = ∫ t, (∫ x, f x * a (t, x) ∂volume) ∂volume := integral_prod _ hprod
    _ = ∫ t in I, (∫ x, f x * a (t, x) ∂volume) ∂volume := houter.symm
    _ = ∫ t in I, (∫ x in D, f x * a (t, x) ∂volume) ∂volume := houterSections

end GKEK.Internal.Cauchy
