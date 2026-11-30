/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.PowerMin

/-!
# Half-power lower bound for a power well
-/

@[expose] public section

open Filter Topology Asymptotics

namespace GKEK.Internal.Examples.WellMass

/-- The half lower bound step in the proof of Corollary (cor:ek-power): the power expansion gives a
uniform half-power lower bound in a neighborhood of the fixed minimum. -/
theorem corEkPowerHalfLowerBound {d : ℕ} (U : GKEK.Pos d → ℝ) (qa : GKEK.Pos d)
    (c β : Fin d → ℝ) (hP : GKEK.PowerMin U qa c β) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : GKEK.Pos d, ‖y‖ < δ →
      (1 / 2) * (∑ j, c j * |WithLp.ofLp y j| ^ β j) ≤ U (qa + y) - U qa := by
  classical
  rcases hP with ⟨hc, hβ, hlittle⟩
  let ψ : GKEK.Pos d → ℝ := fun y => ∑ j, |WithLp.ofLp y j| ^ β j
  let φ : GKEK.Pos d → ℝ := fun y => ∑ j, c j * |WithLp.ofLp y j| ^ β j
  let rem : GKEK.Pos d → ℝ := fun y => U (qa + y) - U qa - φ y
  change rem =o[𝓝 0] ψ at hlittle
  by_cases hd : d = 0
  · subst d
    refine ⟨1, by norm_num, ?_⟩
    intro y hy
    have hy0 : y = 0 := Subsingleton.elim _ _
    subst y
    simp
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    obtain ⟨j₀, hjmem, hjmin⟩ :=
      Finset.univ.exists_min_image c (Finset.univ_nonempty_iff.mpr ⟨⟨0, hdpos⟩⟩)
    have hcmin : 0 < c j₀ := hc j₀
    have hη : 0 < c j₀ / 2 := by positivity
    have hsmall : ∀ᶠ y : GKEK.Pos d in 𝓝 0,
        |rem y| ≤ (c j₀ / 2) * ψ y := by
      have hsmall := hlittle.def hη
      filter_upwards [hsmall] with y hy
      have hψnonneg : 0 ≤ ψ y := by
        dsimp [ψ]
        positivity
      simpa only [Real.norm_eq_abs, abs_of_nonneg hψnonneg] using hy
    obtain ⟨δ, hδpos, hδbound⟩ := Metric.eventually_nhds_iff.mp hsmall
    refine ⟨δ, hδpos, ?_⟩
    intro y hy
    have hyDist : dist y (0 : GKEK.Pos d) < δ := by
      simpa only [dist_eq_norm, sub_zero] using hy
    have hremAbs := hδbound hyDist
    have hrem : -(c j₀ / 2 * ψ y) ≤ rem y := (abs_le.mp hremAbs).1
    have hcoeffsum : c j₀ * ψ y ≤ φ y := by
      dsimp [ψ, φ]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_right (hjmin j (Finset.mem_univ _)) (by positivity)
    have hsplit : U (qa + y) - U qa = φ y + rem y := by
      dsimp [φ, rem]
      ring
    change (1 / 2) * φ y ≤ U (qa + y) - U qa
    linarith only [hcoeffsum, hrem, hsplit]

end GKEK.Internal.Examples.WellMass

end
