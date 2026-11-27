/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Pos

/-!
# Strictness of the two local minima
-/

@[expose] public noncomputable section

open Filter Topology

namespace GKEK.Internal.Standing

private theorem strictLocalMinOfIsolatedLocalMinima {α : Type*} [MetricSpace α]
    (f : α → ℝ) (a b : α) (hab : a ≠ b)
    (hmin : ∀ x, IsLocalMin f x → x = a ∨ x = b)
    (ha : IsLocalMin f a) :
    ∃ s ∈ nhds a, ∀ y ∈ s, y ≠ a → f a < f y := by
  change ∀ᶠ y in 𝓝 a, f a ≤ f y at ha
  obtain ⟨r, hr, hnear⟩ := Metric.eventually_nhds_iff.mp ha
  have hdist : 0 < dist a b := dist_pos.mpr hab
  let ρ := min r (dist a b / 2)
  have hρ : 0 < ρ := by
    dsimp [ρ]
    exact lt_min hr (half_pos hdist)
  have hρr : ρ ≤ r := min_le_left _ _
  have hρb : ρ ≤ dist a b / 2 := min_le_right _ _
  refine ⟨Metric.ball a ρ, Metric.ball_mem_nhds a hρ, ?_⟩
  intro y hy hya
  have hyDist : dist y a < ρ := Metric.mem_ball.mp hy
  have hyr : dist y a < r := lt_of_lt_of_le hyDist hρr
  have hyb : y ≠ b := by
    intro hyEq
    subst y
    have hlt : dist a b < dist a b / 2 := by
      calc
        dist a b = dist b a := dist_comm _ _
        _ < ρ := hyDist
        _ ≤ dist a b / 2 := hρb
    linarith [dist_pos.mpr hab]
  have hle : f a ≤ f y := hnear hyr
  by_contra hnot
  have heq : f a = f y := le_antisymm hle (le_of_not_gt hnot)
  have hyLocal : IsLocalMin f y := by
    change ∀ᶠ z in 𝓝 y, f y ≤ f z
    rw [Metric.eventually_nhds_iff]
    refine ⟨r - dist y a, sub_pos.mpr hyr, ?_⟩
    intro z hzy
    have hzr : dist z a < r := by
      have htriangle := dist_triangle z y a
      linarith
    calc
      f y = f a := heq.symm
      _ ≤ f z := hnear hzr
  rcases hmin y hyLocal with hya' | hyb'
  · exact hya hya'
  · exact hyb hyb'

/-- The exact two-minimum hypothesis makes both marked minima strict (the strict minima step in the
proof of the standing assumptions). -/
theorem strictMinima {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hqab : qa ≠ qb)
    (hminima : {q : GKEK.Pos d | IsLocalMin U q} = {qa, qb}) :
    ∀ q ∈ ({qa, qb} : Set (GKEK.Pos d)),
      ∃ s ∈ nhds q, ∀ y ∈ s, y ≠ q → U q < U y := by
  have hqa : IsLocalMin U qa := by
    have hmem : qa ∈ {q : GKEK.Pos d | IsLocalMin U q} := by
      rw [hminima]
      simp
    exact hmem
  have hqb : IsLocalMin U qb := by
    have hmem : qb ∈ {q : GKEK.Pos d | IsLocalMin U q} := by
      rw [hminima]
      simp
    exact hmem
  have hmin : ∀ x, IsLocalMin U x → x = qa ∨ x = qb := by
    intro x hx
    have hxmem : x ∈ {q : GKEK.Pos d | IsLocalMin U q} := hx
    rw [hminima] at hxmem
    simpa using hxmem
  intro q hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with hq | hq
  · subst q
    exact strictLocalMinOfIsolatedLocalMinima U qa qb hqab hmin hqa
  · subst q
    exact strictLocalMinOfIsolatedLocalMinima U qb qa hqab.symm
      (fun x hx => (hmin x hx).elim Or.inr Or.inl) hqb

end GKEK.Internal.Standing

end
