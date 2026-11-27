/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.KolmogorovGeometry

/-! # A bounded open neighborhood of the centered unit cylinder -/

@[expose] public section

open Set Topology

namespace GKEK.Internal.Wells

/-- **The centered subsolutions step in the proof of Theorem (thm:poisson-flatness).** The centered
unit kinetic cylinder has compact closure inside a bounded open neighborhood; this fixed
neighborhood is used in the centered subsolution argument. -/
theorem poisson_centered_unit_neighborhood {d : ℕ} :
    let K := GKEK.kineticCylinder 1 (by norm_num) (1 / 8, (0 : GKEK.Phase d))
    ∃ O : Set (ℝ × GKEK.Phase d), IsOpen O ∧ Bornology.IsBounded O ∧
      IsCompact (closure K) ∧ closure K ⊆ O := by
  let K : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder 1 (by norm_num) (1 / 8, (0 : GKEK.Phase d))
  have hK : K ⊆ Metric.closedBall (0 : ℝ × GKEK.Phase d) 2 := by
    intro z hz
    change dist z 0 ≤ 2
    rw [dist_zero_right, Prod.norm_mk]
    change 1 / 8 - (1 : ℝ) ^ 2 < z.1 ∧ z.1 ≤ 1 / 8 ∧
        ‖z.2.q - GKEK.Phase.q 0 - (z.1 - 1 / 8) • GKEK.Phase.p 0‖ <
          (1 : ℝ) ^ 3 ∧
        ‖z.2.p - GKEK.Phase.p 0‖ < 1 at hz
    rcases hz with ⟨htlo, hthi, hq, hp⟩
    have ht : ‖z.1‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> norm_num at htlo hthi ⊢ <;> linarith
    have hq' : ‖z.2.q‖ < 1 := by
      simpa [GKEK.Phase.q, GKEK.Phase.p] using hq
    have hp' : ‖z.2.p‖ < 1 := by
      simpa [GKEK.Phase.q, GKEK.Phase.p] using hp
    have hx : ‖z.2‖ ≤ 2 := by
      calc
        ‖z.2‖ = ‖GKEK.Phase.mk z.2.q 0 + GKEK.Phase.mk 0 z.2.p‖ := by
          congr 1
          calc
            z.2 = GKEK.Phase.mk z.2.q z.2.p := by
              apply WithLp.ofLp_injective 2
              change WithLp.ofLp z.2 = ((WithLp.ofLp z.2).1, (WithLp.ofLp z.2).2)
              exact (Prod.eta _).symm
            _ = GKEK.Phase.mk z.2.q 0 + GKEK.Phase.mk 0 z.2.p := by
              apply WithLp.ofLp_injective 2
              simp only [GKEK.Phase.mk, WithLp.ofLp_add, WithLp.ofLp_toLp]
              exact Prod.ext (by simp) (by simp)
        _ ≤ ‖GKEK.Phase.mk z.2.q 0‖ + ‖GKEK.Phase.mk 0 z.2.p‖ := norm_add_le _ _
        _ = ‖z.2.q‖ + ‖z.2.p‖ := by
          simp [GKEK.Phase.mk, WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]
        _ ≤ 2 := by linarith
    exact max_le (ht.trans (by norm_num)) hx
  have hclosure : closure K ⊆ Metric.closedBall (0 : ℝ × GKEK.Phase d) 2 :=
    closure_minimal hK Metric.isClosed_closedBall
  have hcompact : IsCompact (closure K) :=
    (isCompact_closedBall (0 : ℝ × GKEK.Phase d) 2).of_isClosed_subset
      isClosed_closure hclosure
  refine ⟨Metric.ball (0 : ℝ × GKEK.Phase d) 4, Metric.isOpen_ball, Metric.isBounded_ball,
    hcompact, ?_⟩
  intro z hz
  have hz' : ‖z‖ ≤ 2 := by
    have h := hclosure hz
    simpa [Metric.mem_closedBall, dist_zero_right] using h
  change dist z 0 < 4
  rw [dist_zero_right]
  linarith

end GKEK.Internal.Wells

end
