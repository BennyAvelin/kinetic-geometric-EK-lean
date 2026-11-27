/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

/-!
# Local Lipschitz extension for weighted-test convergence
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal

namespace GKEK.Internal.Cauchy

private theorem smoothedPotential_eq_of_small_support {d : ℕ}
    (U W ϑ : GKEK.Pos d → ℝ) (Q : Set (GKEK.Pos d)) (δ : ℝ)
    (hϑsupport : tsupport ϑ ⊆ Metric.closedBall 0 1)
    (hUW : Set.EqOn U W (Metric.cthickening δ Q))
    (j : ℕ) (hj : 1 / ((j : ℝ) + 1) ≤ δ) (q : GKEK.Pos d) (hq : q ∈ Q) :
    smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩ q =
      smoothedPotential ϑ W ⟨j + 1, Nat.succ_pos j⟩ q := by
  unfold smoothedPotential
  apply integral_congr_ae
  filter_upwards [] with y
  let n : ℝ := (j : ℝ) + 1
  have hn : 0 < n := by dsimp [n]; positivity
  by_cases hϑ : ϑ (n • y) = 0
  · simp [n, hϑ]
  · have hts : n • y ∈ tsupport ϑ := subset_tsupport ϑ hϑ
    have hball : n • y ∈ Metric.closedBall (0 : GKEK.Pos d) 1 := hϑsupport hts
    have hnorm : n * ‖y‖ ≤ 1 := by
      have hnorm' : ‖n • y‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hball
      simpa [norm_smul, Real.norm_of_nonneg hn.le] using hnorm'
    have hy : ‖y‖ ≤ 1 / n := (le_div_iff₀ hn).2 (by nlinarith)
    have hyn : 1 / n ≤ δ := by simpa [n] using hj
    have hdist : dist (q - y) q ≤ δ := by
      rw [dist_eq_norm]
      simpa [norm_neg] using hy.trans hyn
    have hmem : q - y ∈ Metric.cthickening δ Q :=
      Metric.mem_cthickening_of_dist_le (q - y) q δ Q hq hdist
    have hval := hUW hmem
    simp only [hval]

/-- A step in the proof of item (item:weighted-tests-convergence): a locally Lipschitz potential on
an open set has a global Lipschitz extension agreeing near a compact set, so its sufficiently fine
smoothings agree there. -/
theorem weightedTests_localizePotential {d : ℕ} (U : GKEK.Pos d → ℝ)
    (Ω Q : Set (GKEK.Pos d)) (hΩ : IsOpen Ω) (hQ : IsCompact Q) (hQΩ : Q ⊆ Ω)
    (hU : LocallyLipschitzOn Ω U) (ϑ : GKEK.Pos d → ℝ) (hϑ : Continuous ϑ)
    (hϑsupport : tsupport ϑ ⊆ Metric.closedBall 0 1) :
    ∃ (W : GKEK.Pos d → ℝ) (L : ℝ≥0), LipschitzWith L W ∧ Set.EqOn U W Q ∧
      ∀ᶠ j : ℕ in atTop,
        Set.EqOn (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩)
          (smoothedPotential ϑ W ⟨j + 1, Nat.succ_pos j⟩) Q := by
  have _hϑ : Continuous ϑ := hϑ
  obtain ⟨δΩ, hδΩ, hδΩΩ⟩ := hQ.exists_cthickening_subset_open hΩ hQΩ
  obtain ⟨δK, hδK, hKδ⟩ := hQ.exists_isCompact_cthickening
  let δ := min δΩ δK
  have hδ : 0 < δ := lt_min hδΩ hδK
  have hQthickΩ : Metric.cthickening δ Q ⊆ Ω :=
    (Metric.cthickening_mono (min_le_left _ _) Q).trans hδΩΩ
  have hQthickCompact : IsCompact (Metric.cthickening δ Q) := by
    apply hKδ.of_isClosed_subset Metric.isClosed_cthickening
    exact Metric.cthickening_mono (min_le_right _ _) Q
  obtain ⟨L, hL⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hQthickCompact
      (hU.mono hQthickΩ)
  obtain ⟨W, hWlip, hW⟩ := hL.extend_real
  have hWQ : Set.EqOn U W Q := by
    intro q hq
    exact hW (Metric.self_subset_cthickening (δ := δ) Q hq)
  have hsmall : ∀ᶠ j : ℕ in atTop, 1 / ((j : ℝ) + 1) ≤ δ := by
    obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
    have hN' : δ⁻¹ < (N : ℝ) := by exact_mod_cast hN
    filter_upwards [eventually_ge_atTop N] with j hj
    have hj' : δ⁻¹ < (j : ℝ) + 1 := by
      have hcast : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      linarith
    have hj'' : 1 / ((j : ℝ) + 1) ≤ 1 / δ⁻¹ :=
      one_div_le_one_div_of_le (inv_pos.mpr hδ) hj'.le
    simpa using hj''
  refine ⟨W, L, hWlip, hWQ, ?_⟩
  filter_upwards [hsmall] with j hj
  intro q hq
  exact smoothedPotential_eq_of_small_support U W ϑ Q δ hϑsupport hW j hj q hq

end GKEK.Internal.Cauchy

end
