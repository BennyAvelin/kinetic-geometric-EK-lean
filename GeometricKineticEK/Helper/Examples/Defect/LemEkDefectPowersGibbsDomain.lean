/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.DiffProfiles

/-!
# Gibbs-domain consequences of `DiffProfiles`
-/

@[expose] public noncomputable section

namespace GKEK.Internal.Examples.Defect

open MeasureTheory

/-- The gibbs domain step in the proof of Lemma (lem:ek-defect-powers). -/
theorem gibbs_domain {d : ℕ} (U : Pos d → ℝ) (z : Phase d)
    (P : Chart (2 * d - 1) ≃L[ℝ] Phase d) (Hs rs r₀ : ℝ)
    (I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (ω : ℝ → ℝ)
    (hprof : GKEK.DiffProfiles U z P Hs rs I r₀ g G ω) :
    IsOpen I.1 ∧ Bornology.IsBounded I.1 ∧ Convex ℝ I.1 ∧ (0 : ℝ) ∈ I.1 ∧
    IsOpen I.2 ∧ Bornology.IsBounded I.2 ∧ Convex ℝ I.2 ∧
    (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) ∈ I.2 ∧ Continuous g ∧ Continuous G ∧
    ∀ ε : ℝ, 0 < ε →
      0 < (∫ y in I.2, Real.exp (-G y / ε)) ∧
      IntegrableOn (fun y => Real.exp (-G y / ε)) I.2 := by
  rcases hprof with
    ⟨_, hg_convex, hG_convex, hg_nonneg, hG_nonneg, hg_zero, hG_zero,
      hg_bounded, hG_bounded, htail⟩
  rcases htail with ⟨_, htail⟩
  rcases htail with ⟨_, _, _, _, _, hrs, h4rs, _, hI⟩
  have hg_contOn : ContinuousOn g Set.univ := hg_convex.continuousOn isOpen_univ
  have hG_contOn : ContinuousOn G Set.univ := hG_convex.continuousOn isOpen_univ
  have hg_cont : Continuous g := by
    simpa only [continuousOn_univ] using hg_contOn
  have hG_cont : Continuous G := by
    simpa only [continuousOn_univ] using hG_contOn
  have hrs₀ : rs < r₀ := by nlinarith [hrs, h4rs]
  have hI_open : IsOpen I.1 := by
    rw [hI]
    change IsOpen (g ⁻¹' Set.Iio (4 * rs))
    exact hg_cont.isOpen_preimage (Set.Iio (4 * rs)) isOpen_Iio
  have hI_bounded : Bornology.IsBounded I.1 := by
    rw [hI]
    apply hg_bounded.subset
    intro s hs
    exact lt_trans hs h4rs
  have hI_convex : Convex ℝ I.1 := by
    rw [hI]
    simpa using hg_convex.convex_lt (4 * rs)
  have hI_zero : (0 : ℝ) ∈ I.1 := by
    rw [hI]
    change g 0 < 4 * rs
    rw [hg_zero]
    positivity
  have hY_open : IsOpen I.2 := by
    rw [hI]
    change IsOpen (G ⁻¹' Set.Iio rs)
    exact hG_cont.isOpen_preimage (Set.Iio rs) isOpen_Iio
  have hY_bounded : Bornology.IsBounded I.2 := by
    rw [hI]
    apply hG_bounded.subset
    intro y hy
    exact lt_trans hy hrs₀
  have hY_convex : Convex ℝ I.2 := by
    rw [hI]
    simpa using hG_convex.convex_lt rs
  have hY_zero : (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) ∈ I.2 := by
    rw [hI]
    change G 0 < rs
    rw [hG_zero]
    exact hrs
  have hY_volume : volume I.2 < ⊤ := by
    obtain ⟨R, hR⟩ := hY_bounded.subset_closedBall
      (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))
    exact (measure_mono hR).trans_lt (isCompact_closedBall _ R).measure_lt_top
  refine ⟨hI_open, hI_bounded, hI_convex, hI_zero, hY_open, hY_bounded,
    hY_convex, hY_zero, hg_cont, hG_cont, ?_⟩
  intro ε hε
  let f : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun y => Real.exp (-G y / ε)
  have hf_cont : Continuous f := by
    dsimp [f]
    exact Real.continuous_exp.comp (hG_cont.neg.div_const ε)
  have hf_bound : ∀ y, ‖f y‖ ≤ 1 := by
    intro y
    have h_exp_arg : -G y / ε ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hG_nonneg y)) hε.le
    change ‖Real.exp (-G y / ε)‖ ≤ 1
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr h_exp_arg
  have hf_integrable : IntegrableOn f I.2 :=
    IntegrableOn.of_bound hY_volume hf_cont.aestronglyMeasurable 1
      (ae_of_all _ hf_bound)
  have hf_support : Function.support f = Set.univ := by
    ext y
    simp [Function.mem_support, f, Real.exp_ne_zero]
  have hY_measure_pos : 0 < volume (Function.support f ∩ I.2) := by
    rw [hf_support, Set.univ_inter]
    exact hY_open.measure_pos volume ⟨0, hY_zero⟩
  refine ⟨?_, hf_integrable⟩
  apply (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun y => (Real.exp_pos _).le) hf_integrable).2
  exact hY_measure_pos

end GKEK.Internal.Examples.Defect

end
