/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs

/-!
# Strict communication-height gap
-/

@[expose] public noncomputable section

namespace GKEK.Internal.Wells

open Set

/-- The strict height gap step in the proof of Lemma (lem:separator): two distinct strict local
minima of a continuous phase Hamiltonian have communication height strictly above both endpoint
heights. -/
theorem separator_strict_height_gap {d : ℕ} (H : ContinuousMap (GKEK.Phase d) ℝ)
    (x_a x_b : GKEK.Phase d) (hxab : x_a ≠ x_b)
    (hxa_strict : ∃ r : ℝ, 0 < r ∧ ∀ x, dist x x_a < r → x ≠ x_a → H x_a < H x)
    (hxb_strict : ∃ r : ℝ, 0 < r ∧ ∀ x, dist x x_b < r → x ≠ x_b → H x_b < H x) :
    GKEK.Internal.Wells.phaseCommunicationHeight H x_a x_b > max (H x_a) (H x_b) := by
  obtain ⟨Ra, hRa, hRa_strict⟩ := hxa_strict
  obtain ⟨Rb, hRb, hRb_strict⟩ := hxb_strict
  have hdist : 0 < dist x_a x_b := dist_pos.mpr hxab
  let ra : ℝ := min (Ra / 2) (dist x_a x_b / 3)
  let rb : ℝ := min (Rb / 2) (dist x_a x_b / 3)
  have hra_pos : 0 < ra := by
    dsimp [ra]
    exact lt_min (by linarith) (by linarith)
  have hrb_pos : 0 < rb := by
    dsimp [rb]
    exact lt_min (by linarith) (by linarith)
  have hra_lt_Ra : ra < Ra := by
    dsimp [ra]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hrb_lt_Rb : rb < Rb := by
    dsimp [rb]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hra_lt_dist : ra < dist x_a x_b := by
    dsimp [ra]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hrb_lt_dist : rb < dist x_a x_b := by
    dsimp [rb]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hxa_sphere : ∀ y ∈ Metric.sphere x_a ra, H x_a < H y := by
    intro y hy
    have hyd : dist y x_a = ra := hy
    have hyd' : dist y x_a < Ra := by rw [hyd]; exact hra_lt_Ra
    have hy_ne : y ≠ x_a := by
      intro heq
      subst y
      rw [dist_self] at hyd
      linarith
    exact hRa_strict y hyd' hy_ne
  have hxb_sphere : ∀ y ∈ Metric.sphere x_b rb, H x_b < H y := by
    intro y hy
    have hyd : dist y x_b = rb := hy
    have hyd' : dist y x_b < Rb := by rw [hyd]; exact hrb_lt_Rb
    have hy_ne : y ≠ x_b := by
      intro heq
      subst y
      rw [dist_self] at hyd
      linarith
    exact hRb_strict y hyd' hy_ne
  obtain ⟨ca, hca, hca_sphere⟩ :=
    (isCompact_sphere x_a ra).exists_forall_le' H.continuous.continuousOn hxa_sphere
  obtain ⟨cb, hcb, hcb_sphere⟩ :=
    (isCompact_sphere x_b rb).exists_forall_le' H.continuous.continuousOn hxb_sphere
  have hgap : max (H x_a) (H x_b) < max ca cb :=
    max_lt (hca.trans_le (le_max_left _ _)) (hcb.trans_le (le_max_right _ _))
  have hpath_bound : max ca cb ≤ GKEK.Internal.Wells.phaseCommunicationHeight H x_a x_b := by
    unfold GKEK.Internal.Wells.phaseCommunicationHeight
    let Paths :=
      {σ : ContinuousMap unitInterval (GKEK.Phase d) // σ 0 = x_a ∧ σ 1 = x_b}
    change max ca cb ≤ sInf (Set.range (fun σ : Paths =>
      ⨆ t : unitInterval, H (σ.1 t)))
    obtain ⟨γ⟩ := PathConnectedSpace.joined x_a x_b
    let linePath : Paths := ⟨γ.toContinuousMap, ⟨γ.source', γ.target'⟩⟩
    have hpaths : (Set.range (fun σ : Paths =>
        ⨆ t : unitInterval, H (σ.1 t))).Nonempty :=
      ⟨⨆ t : unitInterval, H (linePath.1 t), ⟨linePath, rfl⟩⟩
    apply le_csInf hpaths
    intro y hy
    rcases hy with ⟨σ, rfl⟩
    rcases σ.2 with ⟨hstart, hfinish⟩
    have hsup_cont : Continuous (fun t : unitInterval => H (σ.1 t)) := by
      exact H.continuous.comp σ.1.continuous_toFun
    have hsup_compact : IsCompact
        ((fun t : unitInterval => H (σ.1 t)) '' (Set.univ : Set unitInterval)) :=
      isCompact_univ.image_of_continuousOn hsup_cont.continuousOn
    have hsup_bdd : BddAbove (Set.range (fun t : unitInterval => H (σ.1 t))) := by
      simpa only [Set.image_univ] using hsup_compact.bddAbove
    let fa : unitInterval → ℝ := fun t => dist (σ.1 t) x_a
    have hfa_cont : Continuous fa := by
      exact continuous_dist.comp (σ.1.continuous_toFun.prodMk continuous_const)
    have hfa_start : fa 0 = 0 := by simp [fa, hstart]
    have hra_mem : ra ∈ Icc (fa 0) (fa 1) := by
      constructor
      · rw [hfa_start]
        exact le_of_lt hra_pos
      · dsimp [fa]
        rw [hfinish, dist_comm]
        exact le_of_lt hra_lt_dist
    have hra_range : ra ∈ Set.range fa := intermediate_value_univ 0 1 hfa_cont hra_mem
    obtain ⟨ta, hta⟩ := hra_range
    have hya_sphere : σ.1 ta ∈ Metric.sphere x_a ra := hta
    have hca_le : ca ≤ ⨆ t : unitInterval, H (σ.1 t) :=
      (hca_sphere (σ.1 ta) hya_sphere).trans (le_csSup hsup_bdd ⟨ta, rfl⟩)
    let fb : unitInterval → ℝ := fun t => dist (σ.1 t) x_b
    have hfb_cont : Continuous fb := by
      exact continuous_dist.comp (σ.1.continuous_toFun.prodMk continuous_const)
    have hfb_start : rb ≤ fb 0 := by
      dsimp [fb]
      rw [hstart]
      exact le_of_lt hrb_lt_dist
    have hfb_finish : fb 1 = 0 := by simp [fb, hfinish]
    have hrb_mem : rb ∈ Icc (fb 1) (fb 0) := by
      constructor
      · rw [hfb_finish]
        exact le_of_lt hrb_pos
      · exact hfb_start
    have hrb_range : rb ∈ Set.range fb := intermediate_value_univ 1 0 hfb_cont hrb_mem
    obtain ⟨tb, htb⟩ := hrb_range
    have hyb_sphere : σ.1 tb ∈ Metric.sphere x_b rb := htb
    have hcb_le : cb ≤ ⨆ t : unitInterval, H (σ.1 t) :=
      (hcb_sphere (σ.1 tb) hyb_sphere).trans (le_csSup hsup_bdd ⟨tb, rfl⟩)
    exact (max_le hca_le hcb_le)
  exact lt_of_lt_of_le hgap hpath_bound

end GKEK.Internal.Wells

end
