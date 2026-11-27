/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.LemSublevelAccessMinimumInComponent
public import GeometricKineticEK.Helper.Std.StdOpenConnectedPolygonal

/-!
# Sublevel components and low-energy polygonal access
-/

@[expose] public noncomputable section

namespace GKEK.Internal.Wells

/-- Every component of a strict sublevel contains one of the two listed local minima, and every
point can be joined to one of them by a polygonal path staying below an arbitrarily small energy
increase (Lemma (lem:sublevel-access)). -/
theorem sublevel_access {d : ℕ} (H : GKEK.Phase d → ℝ)
    (hH_continuous : Continuous H)
    (hH_sublevels_compact : ∀ t : ℝ, IsCompact {x | H x ≤ t})
    (x_a x_b : GKEK.Phase d) (hxa : IsLocalMin H x_a) (hxb : IsLocalMin H x_b)
    (hxab : x_a ≠ x_b)
    (honly : ∀ x, IsLocalMin H x → x = x_a ∨ x = x_b) :
    (∀ t x, H x < t →
      ∃ y, y ∈ connectedComponentIn {z | H z < t} x ∧ (y = x_a ∨ y = x_b)) ∧
    (∀ x η, 0 < η →
      ∃ y, (y = x_a ∨ y = x_b) ∧ ∃ N : ℕ, ∃ v : ℕ → GKEK.Phase d,
        v 0 = x ∧ v N = y ∧
          ∀ i, i < N → segment ℝ (v i) (v (i + 1)) ⊆ {z | H z < H x + η}) := by
  have _ := hxa
  have _ := hxb
  have _ := hxab
  constructor
  · intro t x hxt
    obtain ⟨_, y, hyC, _, hymin⟩ :=
      GKEK.Internal.Wells.sublevel_component_minimum H hH_continuous
        hH_sublevels_compact t x hxt
    exact ⟨y, hyC, honly y hymin⟩
  · intro x η hη
    have hxlt : H x < H x + η := by linarith
    let U : Set (GKEK.Phase d) := {z | H z < H x + η}
    let C : Set (GKEK.Phase d) := connectedComponentIn U x
    have hxC : x ∈ C := mem_connectedComponentIn hxlt
    have hCsubset : C ⊆ U := connectedComponentIn_subset U x
    have hUopen : IsOpen U := isOpen_lt hH_continuous continuous_const
    have hCopen : IsOpen C := by
      simpa only [C, U] using hUopen.connectedComponentIn
    have hCconnected : IsConnected C :=
      (isConnected_connectedComponentIn_iff).2 (hCsubset hxC)
    obtain ⟨_, y, hyC, _, hymin⟩ :=
      GKEK.Internal.Wells.sublevel_component_minimum H hH_continuous
        hH_sublevels_compact (H x + η) x hxlt
    obtain ⟨N, v, hv0, hvN, hsegments⟩ :=
      GKEK.Internal.Std.openConnectedPolygonal C hCopen hCconnected hxC hyC
    refine ⟨y, honly y hymin, N, v, hv0, hvN, ?_⟩
    intro i hi
    exact (hsegments i hi).trans hCsubset

end GKEK.Internal.Wells

end
