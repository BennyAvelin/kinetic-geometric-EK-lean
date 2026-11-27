/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

/-!
# Geometry of the phase interior for mollification
-/

@[expose] public noncomputable section

open scoped Pointwise

namespace GKEK.Internal.Cauchy

/-- A step in the proof of equation (ca:eq:kinetic-mollified-equation); the radius-δ phase interior
is open, lies in the original domain, and its compact subsets thicken by the mollifier ball inside
that domain. -/
theorem phaseδInterior_geometry {d : ℕ} (D : Set (Phase d)) (hD : IsOpen D)
    (δ : {δ : ℝ // 0 < δ}) :
    IsOpen (phaseδInterior D δ.1) ∧ phaseδInterior D δ.1 ⊆ D ∧
      ∀ K : Set (Phase d), IsCompact K → K ⊆ phaseδInterior D δ.1 →
        IsCompact (K + Metric.closedBall (0 : Phase d) δ.1) ∧
          K + Metric.closedBall (0 : Phase d) δ.1 ⊆ D := by
  constructor
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    have hBallCompact : IsCompact (Metric.closedBall x δ.1) := isCompact_closedBall x δ.1
    obtain ⟨η, hη, hηD⟩ :=
      hBallCompact.exists_cthickening_subset_open hD hx
    apply Filter.mem_of_superset (Metric.ball_mem_nhds x hη)
    intro y hy
    change Metric.closedBall y δ.1 ⊆ D
    intro z hz
    have hxy : dist x y < η := by simpa [dist_comm] using Metric.mem_ball.mp hy
    have hyz : dist y z ≤ δ.1 := by
      simpa [dist_comm] using Metric.mem_closedBall.mp hz
    have hxz : dist x z ≤ δ.1 + dist x y := by
      calc
        dist x z ≤ dist x y + dist y z := dist_triangle x y z
        _ ≤ dist x y + δ.1 := by linarith [hyz]
        _ = δ.1 + dist x y := by ring
    have hsum : Metric.closedBall x δ.1 + Metric.closedBall (0 : Phase d) (dist x y) =
        Metric.closedBall x (δ.1 + dist x y) := by
      simpa only [add_zero] using
        closedBall_add_closedBall δ.2.le (dist_nonneg) x (0 : Phase d)
    have hzsum : z ∈ Metric.closedBall x δ.1 +
        Metric.closedBall (0 : Phase d) (dist x y) := by
      rw [hsum]
      exact Metric.mem_closedBall.mpr (by simpa [dist_comm, add_comm] using hxz)
    rcases Set.mem_add.mp hzsum with ⟨a, ha, b, hb, hab⟩
    apply hηD
    apply Metric.mem_cthickening_of_dist_le z a η (Metric.closedBall x δ.1) ha
    calc
      dist z a = dist b 0 := by rw [← hab]; simp [dist_eq_norm]
      _ ≤ dist x y := Metric.mem_closedBall.mp hb
      _ ≤ η := hxy.le
  · constructor
    · intro x hx
      change Metric.closedBall x δ.1 ⊆ D at hx
      exact hx (Metric.mem_closedBall_self δ.2.le)
    · intro K hK hKinterior
      constructor
      · exact hK.add (isCompact_closedBall (0 : Phase d) δ.1)
      · intro z hz
        rcases Set.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
        have hxD : Metric.closedBall x δ.1 ⊆ D := hKinterior hx
        apply hxD
        have hdist : dist x (x + y) = dist 0 y := by simp [dist_eq_norm]
        rw [Metric.mem_closedBall]
        calc
          dist (x + y) x = dist x (x + y) := dist_comm _ _
          _ = dist 0 y := hdist
          _ = dist y 0 := dist_comm _ _
          _ ≤ δ.1 := Metric.mem_closedBall.mp hy

end GKEK.Internal.Cauchy

end
