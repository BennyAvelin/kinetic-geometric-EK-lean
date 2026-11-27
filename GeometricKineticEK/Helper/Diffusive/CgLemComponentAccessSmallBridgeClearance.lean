/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.Defs
public import GeometricKineticEK.Helper.Assembly.EqEkNeckBounds
public import GeometricKineticEK.Frozen.Defs.Standing

/-!
# Clearance of the smaller bridge from the low-energy islands
-/

@[expose] public section

namespace GKEK.Internal.Diffusive

open Set

/-- The small bridge clearance step in the proof of Lemma (cg:lem:component-access): choose a
smaller bridge scale whose closed bridge stays above the selected low-energy islands. -/
theorem smallBridgeClearance {d : ℕ} (U : GKEK.Pos d → ℝ) (γ : ℝ) (_hγ : 0 < γ)
    (qa qb : GKEK.Pos d) (_hStanding : GKEK.Standing U qa qb)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar : ℝ) (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (r₀ : ℝ) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (omegaMod : ℝ → ℝ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource hd U γ qa qb z n E P
      Hstar a rstar r₀ IY g G omegaMod) :
    ∃ δ₀ δ : ℝ, 0 < δ₀ ∧ 0 < δ ∧ δ < δ₀ ∧ δ < rstar ∧
      ∃ sMinus sPlus : ℝ, IY.1 = Set.Ioo sMinus sPlus ∧
      ∃ Ominus Oplus : Set (GKEK.Phase d),
        Ominus = connectedComponentIn {x | GKEK.ham U x < Hstar - δ₀}
          (GKEK.Phase.mk qa 0) ∧
        Oplus = connectedComponentIn {x | GKEK.ham U x < Hstar - δ₀}
          (GKEK.Phase.mk qb 0) ∧
        (fun c => z + P c) '' ((WithLp.toLp 2) '' ({sMinus} ×ˢ closure IY.2)) ⊆ Ominus ∧
        (fun c => z + P c) '' ((WithLp.toLp 2) '' ({sPlus} ×ˢ closure IY.2)) ⊆ Oplus ∧
        Ominus ⊆ {x | GKEK.ham U x < Hstar - δ} ∧
        Oplus ⊆ {x | GKEK.ham U x < Hstar - δ} ∧
        ∀ rtilde, 0 < rtilde → 100 * rtilde < min rstar δ →
          let Ntilde : Set (GKEK.Phase d) :=
            (fun c => z + P c) '' ((WithLp.toLp 2) ''
              ({s | g s < 4 * rtilde} ×ˢ {y | G y < rtilde}))
          (∀ x ∈ closure Ntilde, Hstar - 9 * rtilde / 2 ≤ GKEK.ham U x) ∧
          Hstar - 9 * rtilde / 2 > Hstar - δ ∧
          Disjoint (closure Ntilde) {x | GKEK.ham U x < Hstar - δ} := by
  rcases hGeometry.profiles1 with ⟨hr₀, hgconv, hGconv, hgnonneg⟩
  rcases hGeometry.profiles2 with ⟨hGnonneg, hgzero, hGzero, hgbounded⟩
  rcases hGeometry.profiles3 with ⟨hGBounded, hH, hωmono, hωnonneg⟩
  rcases hGeometry.profiles4 with ⟨hωzero, hωlimit, hsplitBound, hrspos⟩
  rcases hGeometry.profiles5 with ⟨h4rs, hωsmall, hBridge, hGlobal⟩
  rcases hGlobal with ⟨_, _, _, hComponents, _⟩
  rcases hComponents with
    ⟨δ₀, hδ₀, sMinus, sPlus, hIoo, hMinusFace, hPlusFace⟩
  let δ : ℝ := min δ₀ rstar / 2
  have hδpos : 0 < δ := by
    dsimp [δ]
    positivity
  have hδlt₀ : δ < δ₀ := by
    dsimp [δ]
    have hminpos : 0 < min δ₀ rstar := lt_min hδ₀ hrspos
    linarith [min_le_left δ₀ rstar]
  have hδltstar : δ < rstar := by
    dsimp [δ]
    have hminpos : 0 < min δ₀ rstar := lt_min hδ₀ hrspos
    linarith [min_le_right δ₀ rstar]
  refine ⟨δ₀, δ, hδ₀, hδpos, hδlt₀, hδltstar, sMinus, sPlus, hIoo,
    ?_⟩
  let Ominus : Set (GKEK.Phase d) :=
    connectedComponentIn {x | GKEK.ham U x < Hstar - δ₀} (GKEK.Phase.mk qa 0)
  let Oplus : Set (GKEK.Phase d) :=
    connectedComponentIn {x | GKEK.ham U x < Hstar - δ₀} (GKEK.Phase.mk qb 0)
  have hOminus : Ominus ⊆ {x | GKEK.ham U x < Hstar - δ} := by
    intro x hx
    have hx₀ : GKEK.ham U x < Hstar - δ₀ :=
      connectedComponentIn_subset _ _ hx
    change GKEK.ham U x < Hstar - δ
    linarith
  have hOplus : Oplus ⊆ {x | GKEK.ham U x < Hstar - δ} := by
    intro x hx
    have hx₀ : GKEK.ham U x < Hstar - δ₀ :=
      connectedComponentIn_subset _ _ hx
    change GKEK.ham U x < Hstar - δ
    linarith
  refine ⟨Ominus, Oplus, rfl, rfl, hMinusFace, hPlusFace, hOminus, hOplus, ?_⟩
  intro rtilde hrtilde hscale
  let Nsmall : Set (GKEK.Phase d) :=
    (fun c => z + P c) '' ((WithLp.toLp 2) ''
      ({s | g s < 4 * rtilde} ×ˢ {y | G y < rtilde}))
  change (∀ x ∈ closure Nsmall,
      Hstar - 9 * rtilde / 2 ≤ GKEK.ham U x) ∧
    Hstar - 9 * rtilde / 2 > Hstar - δ ∧
    Disjoint (closure Nsmall) {x | GKEK.ham U x < Hstar - δ}
  have hrtltstar : rtilde < rstar := by
    calc
      rtilde < 100 * rtilde := by nlinarith
      _ < min rstar δ := hscale
      _ ≤ rstar := min_le_left _ _
  have hrtltδ : 100 * rtilde < δ := lt_of_lt_of_le hscale (min_le_right _ _)
  have hgap : Hstar - 9 * rtilde / 2 > Hstar - δ := by
    nlinarith
  let coord : GKEK.Phase d → ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) :=
    fun x => WithLp.ofLp (P.symm (x - z))
  let C : Set (GKEK.Phase d) :=
    {x | g (coord x).1 ≤ 4 * rtilde ∧ G (coord x).2 ≤ rtilde}
  have hgcont : Continuous g :=
    continuousOn_univ.mp (hgconv.continuousOn isOpen_univ)
  have hGcont : Continuous G :=
    continuousOn_univ.mp (hGconv.continuousOn isOpen_univ)
  have hcoord : Continuous coord := by
    fun_prop
  have hcoordG : Continuous (fun x => g (coord x).1) :=
    hgcont.comp (continuous_fst.comp hcoord)
  have hcoordY : Continuous (fun x => G (coord x).2) :=
    hGcont.comp (continuous_snd.comp hcoord)
  have hCclosed : IsClosed C := by
    change IsClosed {x | g (coord x).1 ≤ 4 * rtilde ∧
      G (coord x).2 ≤ rtilde}
    exact (isClosed_le hcoordG continuous_const).inter
      (isClosed_le hcoordY continuous_const)
  have hNsmallC : Nsmall ⊆ C := by
    rintro x ⟨c, hc, rfl⟩
    rcases hc with ⟨u, hu, rfl⟩
    rcases hu with ⟨hs, hy⟩
    simpa [C, coord] using And.intro (le_of_lt hs) (le_of_lt hy)
  have hclosureC : closure Nsmall ⊆ C := closure_minimal hNsmallC hCclosed
  let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
    GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hstar - g s + G y)
  have hsplit : ∀ s y, g s < r₀ → G y < r₀ →
      GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) =
        Hstar - g s + G y + R s y := by
    intro s y hs hy
    dsimp [R]
    ring
  have hR : ∀ s y, g s < r₀ → G y < r₀ →
      |R s y| ≤ omegaMod (g s) + omegaMod (G y) := by
    intro s y hs hy
    simpa [R] using hsplitBound s y hs hy
  have hmodulus : ∀ t, 0 ≤ t → t ≤ 4 * rstar → omegaMod t ≤ t / 8 := by
    intro t ht0 ht
    exact hωsmall t ⟨ht0, ht⟩
  have hneck : ∀ s y, g s ≤ 4 * rtilde → G y ≤ rtilde →
      Hstar - 9 * g s / 8 + 7 * G y / 8 ≤
        GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) := by
    intro s y hgs hGy
    have hgs0 : 0 ≤ g s := hgnonneg s
    have hGy0 : 0 ≤ G y := hGnonneg y
    have hgsStar : g s ≤ 4 * rstar := by nlinarith
    have hGyStar : G y ≤ rstar := le_trans hGy (le_of_lt hrtltstar)
    exact (GKEK.Internal.Assembly.neckEnergy_bounds U g G R omegaMod r₀ rstar
      Hstar hrspos h4rs (fun c => z + P c) hsplit hR hmodulus
      hgs0 hgsStar hGy0 hGyStar).1
  have hEnergy : ∀ x ∈ closure Nsmall,
      Hstar - 9 * rtilde / 2 ≤ GKEK.ham U x := by
    intro x hx
    have hxC := hclosureC hx
    let u := coord x
    let s := u.1
    let y := u.2
    have hgs : g s ≤ 4 * rtilde := by
      simpa [C, u, s, coord] using hxC.1
    have hGy : G y ≤ rtilde := by
      simpa [C, u, y, coord] using hxC.2
    have hxrepr : x = z + P (WithLp.toLp 2 (s, y)) := by
      dsimp [s, y, u, coord]
      calc
        x = z + (x - z) := by abel
        _ = z + P (P.symm (x - z)) := by rw [P.apply_symm_apply]
        _ = z + P (WithLp.toLp 2 (WithLp.ofLp (P.symm (x - z)))) := by simp
    have hpoint := hneck s y hgs hGy
    have hprofile : Hstar - 9 * rtilde / 2 ≤
        Hstar - 9 * g s / 8 + 7 * G y / 8 := by
      nlinarith [hgs, hGnonneg y]
    rw [hxrepr]
    exact hprofile.trans hpoint
  refine ⟨hEnergy, hgap, ?_⟩
  rw [Set.disjoint_left]
  intro x hxN hxLow
  have hxHigh := hEnergy x hxN
  change GKEK.ham U x < Hstar - δ at hxLow
  linarith

end GKEK.Internal.Diffusive
