/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.EqEkNeckBounds
public import GeometricKineticEK.Helper.Diffusive.Defs
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessSimpleAccessArcs.AccessChartImageClosure

/-!
# Strict sides of the access separator
-/

@[expose] public section

open Set

namespace GKEK.Internal.Diffusive

/-- The simple access arcs step in the proof of Lemma (cg:lem:component-access), a helper for the
access-arc argument. Below the saddle height, the separator's strict superlevel and sublevel sets
cover the phase space. -/
theorem accessStrictSides {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d) (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar r₀ : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource hd U γ qa qb z n E P
      Hstar a rstar r₀ IY g G omegaMod)
    (ζ : GKEK.Phase d → ℝ) (φ : ℝ → ℝ) (hζ : Continuous ζ)
    (hChart : ∀ s ∈ closure IY.1, ∀ y ∈ closure IY.2,
      ζ (z + P (WithLp.toLp 2 (s, y))) = φ s)
    (hleft : ∀ s < 0, 1 / 2 < φ s) (hright : ∀ s > 0, φ s < 1 / 2)
    (hOutside : ∀ x, GKEK.ham U x < Hstar →
      x ∉ closure ((fun c => z + P c) ''
        ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2))) → (ζ x = 0 ∨ ζ x = 1)) :
    let Vminus := {x | 1 / 2 < ζ x}
    let Vplus := {x | ζ x < 1 / 2}
    IsOpen Vminus ∧ IsOpen Vplus ∧ Disjoint Vminus Vplus ∧
      {x | GKEK.ham U x < Hstar} ⊆ Vminus ∪ Vplus ∧
      (∀ s ∈ closure IY.1, s < 0 → z + P (WithLp.toLp 2 (s, 0)) ∈ Vminus) ∧
      (∀ s ∈ closure IY.1, 0 < s → z + P (WithLp.toLp 2 (s, 0)) ∈ Vplus) := by
  let Vminus : Set (GKEK.Phase d) := {x | 1 / 2 < ζ x}
  let Vplus : Set (GKEK.Phase d) := {x | ζ x < 1 / 2}
  have hOpenMinus : IsOpen Vminus := by
    change IsOpen (ζ ⁻¹' Ioi (1 / 2))
    exact isOpen_Ioi.preimage hζ
  have hOpenPlus : IsOpen Vplus := by
    change IsOpen (ζ ⁻¹' Iio (1 / 2))
    exact isOpen_Iio.preimage hζ
  have hDisjoint : Disjoint Vminus Vplus := by
    rw [Set.disjoint_left]
    intro x hxminus hxplus
    change 1 / 2 < ζ x at hxminus
    change ζ x < 1 / 2 at hxplus
    exact (not_lt_of_ge (le_of_lt hxminus)) hxplus
  rcases hGeometry.profiles1 with ⟨_, hgconv, hGconv, _⟩
  rcases hGeometry.profiles2 with ⟨hGnonneg, hg0, hG0, _⟩
  rcases hGeometry.profiles4 with ⟨_, _, hApprox, hrstar⟩
  rcases hGeometry.profiles5 with ⟨h4r, hmod, hI, _⟩
  have hI1 : IY.1 = {s | g s < 4 * rstar} := congrArg Prod.fst hI
  have hI2 : IY.2 = {y | G y < rstar} := congrArg Prod.snd hI
  let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
    GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hstar - g s + G y)
  let Φ : GKEK.Chart (2 * d - 1) → GKEK.Phase d := fun c => z + P c
  have hsplit : ∀ s y, g s < r₀ → G y < r₀ →
      GKEK.ham U (Φ (WithLp.toLp 2 (s, y))) = Hstar - g s + G y + R s y := by
    intro s y _ _
    dsimp [Φ, R]
    ring
  have hR : ∀ s y, g s < r₀ → G y < r₀ →
      |R s y| ≤ omegaMod (g s) + omegaMod (G y) := by
    intro s y hs hy
    exact hApprox s y hs hy
  have hmodulus : ∀ t, 0 ≤ t → t ≤ 4 * rstar → omegaMod t ≤ t / 8 := by
    intro t ht0 ht4
    exact hmod t ⟨ht0, ht4⟩
  have hGcont : Continuous G := by
    rw [← continuousOn_univ]
    exact hGconv.continuousOn isOpen_univ
  have hGclosed : IsClosed {y | G y ≤ rstar} :=
    isClosed_Iic.preimage hGcont
  have hBridgeCover :
      {x | GKEK.ham U x < Hstar} ⊆ Vminus ∪ Vplus := by
    intro x hx
    by_cases hxOutside : x ∉ closure
        ((fun c => z + P c) '' ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2)))
    · rcases hOutside x hx hxOutside with hx0 | hx1
      · right
        change ζ x < 1 / 2
        rw [hx0]
        norm_num
      · left
        change 1 / 2 < ζ x
        rw [hx1]
        norm_num
    · have hxChart : x ∈
          (fun c => z + P c) '' ((WithLp.toLp 2) ''
            (closure IY.1 ×ˢ closure IY.2)) := by
        rw [← GKEK.Internal.Diffusive.accessChartImage_closure]
        exact Classical.not_not.mp hxOutside
      rcases hxChart with ⟨c, hc, rfl⟩
      rcases hc with ⟨p, hp, rfl⟩
      rcases p with ⟨s, y⟩
      rcases hp with ⟨hs, hy⟩
      have hySub : y ∈ closure {y | G y < rstar} := by
        rw [← hI2]
        exact hy
      have hSublevel : {y | G y < rstar} ⊆ {y | G y ≤ rstar} := by
        intro y hy
        change G y ≤ rstar
        exact le_of_lt hy
      have hGy : G y ≤ rstar :=
        closure_minimal hSublevel hGclosed hySub
      have hζφ : ζ (z + P (WithLp.toLp 2 (s, y))) = φ s := hChart s hs y hy
      have hNotHalf : ζ (z + P (WithLp.toLp 2 (s, y))) ≠ 1 / 2 := by
        intro hhalf
        have hφhalf : φ s = 1 / 2 := hζφ.symm.trans hhalf
        have hs0 : s = 0 := by
          by_contra hsne
          rcases lt_or_gt_of_ne hsne with hsneg | hspos
          · have hleft' := hleft s hsneg
            linarith
          · have hright' := hright s hspos
            linarith
        have hneck := GKEK.Internal.Assembly.neckEnergy_bounds U g G R omegaMod
          r₀ rstar Hstar hrstar h4r Φ hsplit hR hmodulus
          (s := 0) (y := y) (by rw [hg0]) (by rw [hg0]; positivity)
          (hGnonneg y) hGy
        have henergy : Hstar ≤ GKEK.ham U (z + P (WithLp.toLp 2 (0, y))) := by
          have hneck' : Hstar - 9 * g 0 / 8 + 7 * G y / 8 ≤
              GKEK.ham U (z + P (WithLp.toLp 2 (0, y))) := by
            simpa [Φ] using hneck.1
          rw [hg0] at hneck'
          nlinarith [hGnonneg y]
        rw [hs0] at hhalf
        rw [hs0] at hx
        exact (not_lt_of_ge henergy) hx
      have hside : ζ (z + P (WithLp.toLp 2 (s, y))) < 1 / 2 ∨
          1 / 2 < ζ (z + P (WithLp.toLp 2 (s, y))) := by
        exact lt_or_gt_of_ne hNotHalf
      rcases hside with hlt | hgt
      · right
        change ζ (z + P (WithLp.toLp 2 (s, y))) < 1 / 2
        exact hlt
      · left
        change 1 / 2 < ζ (z + P (WithLp.toLp 2 (s, y)))
        exact hgt
  have hZeroInY : (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) ∈ closure IY.2 := by
    apply subset_closure
    rw [hI2]
    change G 0 < rstar
    rw [hG0]
    exact hrstar
  have hLeftAxis : ∀ s ∈ closure IY.1, s < 0 →
      z + P (WithLp.toLp 2 (s, 0)) ∈ Vminus := by
    intro s hs hsneg
    change 1 / 2 < ζ (z + P (WithLp.toLp 2 (s, 0)))
    rw [hChart s hs 0 hZeroInY]
    exact hleft s hsneg
  have hRightAxis : ∀ s ∈ closure IY.1, 0 < s →
      z + P (WithLp.toLp 2 (s, 0)) ∈ Vplus := by
    intro s hs hspos
    change ζ (z + P (WithLp.toLp 2 (s, 0))) < 1 / 2
    rw [hChart s hs 0 hZeroInY]
    exact hright s hspos
  exact ⟨hOpenMinus, hOpenPlus, hDisjoint, hBridgeCover, hLeftAxis, hRightAxis⟩

end GKEK.Internal.Diffusive

end
