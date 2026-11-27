/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.EqEkNeck
public import GeometricKineticEK.Helper.Assembly.EqEkNeckLongitudinalCutoff
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessCompactSeparator
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessSimpleAccessArcs.AccessChartImageClosure

/-!
# Continuous separator model on the compact bridge
-/

@[expose] public section

namespace GKEK.Internal.Diffusive

open Set
open scoped ContDiff

/-- The simple access arcs step in the proof of Lemma (cg:lem:component-access): the compact
separator restricts to a longitudinal profile on the closed bridge, with the prescribed strict signs
and binary values below the saddle height outside the bridge. -/
theorem accessCompactSeparatorModel {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (hγ : 0 < γ)
    (qa qb : GKEK.Pos d) (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hStanding : GKEK.Standing U qa qb) (lam : ℝ)
    (hLevel : GKEK.IsLevel U qa qb lam)
    (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (hAB : Disjoint A B)
    (hPlacement : Disjoint (A ∪ B)
        (closure ((fun c => z + P c) '' ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2)))) ∧
      ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hstar - rstar)
    (r₀ : ℝ) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource
      hd U γ qa qb z n E P Hstar a rstar r₀ IY g G omegaMod) :
    let N : Set (GKEK.Phase d) :=
      (fun c => z + P c) '' ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2))
    ∃ ζ : GKEK.Phase d → ℝ, ∃ φ : ℝ → ℝ,
      Continuous ζ ∧
      (∀ s ∈ closure IY.1, ∀ y ∈ closure IY.2,
        ζ (z + P (WithLp.toLp 2 (s, y))) = φ s) ∧
      (∀ s < 0, 1 / 2 < φ s) ∧
      (∀ s > 0, φ s < 1 / 2) ∧
      (∀ x, GKEK.ham U x < Hstar → x ∉ closure N → ζ x = 0 ∨ ζ x = 1) := by
  classical
  let Φ : GKEK.Chart (2 * d - 1) → GKEK.Phase d := fun c => z + P c
  rcases hGeometry.profiles1 with ⟨hr₀, hgconv, hGconv, hgnonneg⟩
  rcases hGeometry.profiles2 with ⟨hGnonneg, hgzero, hGzero, hgbounded⟩
  rcases hGeometry.profiles3 with ⟨hGBounded, _, _, _⟩
  rcases hGeometry.profiles4 with ⟨_, _, _, hrstar⟩
  rcases hGeometry.profiles5 with ⟨h4r, hωsmall, _⟩
  let D := GKEK.Internal.Assembly.ekNeckData g G omegaMod r₀ rstar
    hgconv hGconv hgnonneg hGnonneg hgzero hGzero hgbounded hGBounded
    hr₀ hrstar h4r hωsmall Φ
  have hEnds := GKEK.Internal.Assembly.ekNeckEndpoints z g G omegaMod r₀ rstar
    hgconv hGconv hgnonneg hGnonneg hgzero hGzero hgbounded hGBounded
    hr₀ hrstar h4r hωsmall P
  rcases hEnds with ⟨_, _, _, hIc, hscMinus, hscPlus, _⟩
  have hCentral : {s | g s < rstar / 8} = Set.Ioo D.scMinus D.scPlus := by
    simpa [D, GKEK.Internal.Assembly.ekNeckData] using hIc
  obtain ⟨φ, hφsmooth, hφrange, hφleft, hφright, hφanti, hφzero, hφderiv⟩ :=
    GKEK.Internal.Assembly.longitudinalCutoff_exists hscMinus hscPlus
  have hPhi :
      ContDiff ℝ ∞ φ ∧
      (∀ s, φ s ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ s ∈ Set.Iic D.scMinus, φ s = 1) ∧
      (∀ s ∈ Set.Ici D.scPlus, φ s = 0) ∧
      {s | g s < rstar / 8} = Set.Ioo D.scMinus D.scPlus ∧
      StrictAntiOn φ (Set.Ioo D.scMinus D.scPlus) ∧
      φ 0 = 1 / 2 ∧ deriv φ 0 < 0 := by
    exact ⟨hφsmooth, hφrange, hφleft, hφright, hCentral, hφanti, hφzero, hφderiv⟩
  have hSeparator := GKEK.Internal.Diffusive.compactSeparator
    hd U γ hγ qa qb z n E P Hstar a rstar IY hStanding lam hLevel A B hA hB hAB
    hPlacement r₀ g G omegaMod hGeometry φ D.scMinus D.scPlus hPhi
  rcases hSeparator with
    ⟨F, _, _, _, hFcomponents, _, beta, f0, ζ,
      _, _, _, _, hβone, _, _, _, _, _, hζdef, _, hζsmooth,
      _, _, _, _, hζbridge, _⟩
  have hζcontinuous : Continuous ζ := hζsmooth.continuous
  refine ⟨ζ, φ, hζcontinuous, ?_, ?_, ?_, ?_⟩
  · intro s hs y hy
    let x : GKEK.Phase d := z + P (WithLp.toLp 2 (s, y))
    have hclosureImage :=
      GKEK.Internal.Diffusive.accessChartImage_closure z P IY.1 IY.2
    have hx : x ∈ closure
        ((fun c => z + P c) '' ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2))) := by
      change z + P (WithLp.toLp 2 (s, y)) ∈ _
      rw [hclosureImage]
      exact ⟨WithLp.toLp 2 (s, y), ⟨(s, y), ⟨hs, hy⟩, rfl⟩, rfl⟩
    obtain ⟨s', hs', y', hy', hrepr, hζvalue⟩ := hζbridge x hx
    have hP : P (WithLp.toLp 2 (s, y)) = P (WithLp.toLp 2 (s', y')) := by
      apply add_left_cancel
      exact hrepr
    have hcoords : (s, y) = (s', y') :=
      WithLp.toLp_injective 2 (P.injective hP)
    have hs' : s' = s := (congrArg Prod.fst hcoords).symm
    simpa [x, hs'] using hζvalue
  · intro s hs
    by_cases htail : s ≤ D.scMinus
    · rw [hφleft s htail]
      norm_num
    · have hs' : D.scMinus < s := lt_of_not_ge htail
      have hs0 : s < 0 := hs
      have h0 : 0 ∈ Set.Ioo D.scMinus D.scPlus := ⟨hscMinus, hscPlus⟩
      have hsI : s ∈ Set.Ioo D.scMinus D.scPlus := by
        constructor
        · exact hs'
        · exact hs0.trans hscPlus
      have hlt := hφanti hsI h0 hs0
      rw [hφzero] at hlt
      exact hlt
  · intro s hs
    by_cases htail : D.scPlus ≤ s
    · rw [hφright s htail]
      norm_num
    · have hs' : s < D.scPlus := lt_of_not_ge htail
      have hs0 : 0 < s := hs
      have h0 : 0 ∈ Set.Ioo D.scMinus D.scPlus := ⟨hscMinus, hscPlus⟩
      have hsI : s ∈ Set.Ioo D.scMinus D.scPlus := by
        constructor
        · exact hscMinus.trans hs0
        · exact hs'
      have hlt := hφanti h0 hsI hs0
      rw [hφzero] at hlt
      exact hlt
  · intro x hxEnergy hxOutside
    let W : Set (GKEK.Phase d) := {x | GKEK.ham U x < Hstar + rstar / 8}
    let N : Set (GKEK.Phase d) :=
      (fun c => z + P c) '' ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2))
    let sideSets := GKEK.Internal.Assembly.ekSideSets U z n
      (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0) Hstar rstar N φ
    have hxW : x ∈ W := by
      change GKEK.ham U x < Hstar + rstar / 8
      linarith
    have hβx : beta x = 1 := hβone x (by linarith)
    have hcomponents := hFcomponents x ⟨hxW, hxOutside⟩
    rcases hcomponents with ⟨hvalues, _⟩
    let C := connectedComponentIn (W \ closure N) x
    have hxC : x ∈ C := mem_connectedComponentIn ⟨hxW, hxOutside⟩
    have hζx : ζ x = F x := by
      rw [hζdef]
      have hxcondition : x ∈ {x | GKEK.ham U x < Hstar + rstar / 8} := by
        change GKEK.ham U x < Hstar + rstar / 8
        linarith
      change (if x ∈ {x | GKEK.ham U x < Hstar + rstar / 8}
        then beta x * F x else 0) + (1 - beta x) * f0 x = F x
      simp only [hxcondition, ite_true, hβx, one_mul, sub_self, zero_mul, add_zero]
    by_cases hleft : (closure C ∩ sideSets.1).Nonempty
    · have hFx : F x = 1 := (hvalues x hxC).1 hleft
      rw [hζx]
      exact Or.inr hFx
    · have hFx : F x = 0 := (hvalues x hxC).2 hleft
      rw [hζx]
      exact Or.inl hFx

end GKEK.Internal.Diffusive
