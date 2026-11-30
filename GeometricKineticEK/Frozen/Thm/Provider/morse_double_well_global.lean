/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.Phase_mk
public import GeometricKineticEK.Frozen.Defs.Chart
public import GeometricKineticEK.Frozen.Defs.commHeight
public import GeometricKineticEK.Frozen.Defs.tiltedEllipsoid
public import GeometricKineticEK.Frozen.Defs.DiffChart
public import GeometricKineticEK.Frozen.Defs.DiffGlobal
public import GeometricKineticEK.Frozen.Defs.DiffPlacement
public import GeometricKineticEK.Frozen.Defs.qsRate
public import GeometricKineticEK.Frozen.Defs.qsNormal
public import GeometricKineticEK.Frozen.Defs.qsDiff
public import GeometricKineticEK.Frozen.Defs.hamHessForm
public import GeometricKineticEK.Frozen.Defs.hessMat
public import GeometricKineticEK.Frozen.Defs.MorseDoubleWell
import GeometricKineticEK.Helper.Examples.Quadratic.LemEkMorseGlobalConstants
import GeometricKineticEK.Helper.Examples.Quadratic.LemEkMorseGlobalPlacement
import GeometricKineticEK.Helper.Examples.Quadratic.LemEkMorseGlobalConnection
import GeometricKineticEK.Helper.Examples.Quadratic.LemEkMorseGlobalSeparation

/-!
# Provider for the frozen anchor `GKEK.morse_double_well_global`

The provider proves `GKEK.Internal.morse_double_well_global` with the type of the frozen anchor
`GeometricKineticEK/Frozen/Thm/morse_double_well_global.lean`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Asymptotics GKEK
open scoped ENNReal NNReal Laplacian
open GKEK.Raw
open scoped Matrix

set_option linter.style.longLine false

namespace GKEK.Internal

variable {d : ℕ}

/-- Lemma (lem:ek-morse-global), sourced: a single unstable orientation works for every positive
friction and admissible chart, with global separation and placement at all sufficiently small bridge
scales. -/
theorem morse_double_well_global (U : Pos d → ℝ) (qa qb qs : Pos d) (lam1 : ℝ) (e₀ : Pos d)
    (hM : MorseDoubleWell U qa qb qs lam1 e₀) :
    ∃ e : Pos d, (e = e₀ ∨ e = -e₀) ∧
      ∀ γ > 0, ∀ (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] Phase d)
        (P : Chart (2 * d - 1) ≃L[ℝ] Phase d),
        DiffChart γ (qsNormal γ lam1 e) E P (qsDiff γ lam1) →
        let g : ℝ → ℝ := fun s => qsRate γ lam1 / (2 * qsDiff γ lam1) * s ^ 2
        let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
          fun y => (1 / 2) * hamHessForm (hessMat U qs) (E y)
        let Hs := Raw.commHeight U (Phase.mk qa 0) (Phase.mk qb 0)
        ∃ r₁ > 0, ∀ rs ∈ Ioc 0 r₁,
          DiffGlobal U qa qb (Phase.mk qs 0) (qsNormal γ lam1 e) P Hs rs
            ({s | g s < 4 * rs}, {y | G y < rs}) g ∧
          ∀ θA > 0, ∀ θB > 0, ∃ ϱ > 0, ∀ rA ∈ Ioo 0 ϱ, ∀ rB ∈ Ioo 0 ϱ,
            DiffPlacement U (Phase.mk qs 0) P Hs rs ({s | g s < 4 * rs}, {y | G y < rs})
              (tiltedEllipsoid qa θA rA) ∧
            DiffPlacement U (Phase.mk qs 0) P Hs rs ({s | g s < 4 * rs}, {y | G y < rs})
              (tiltedEllipsoid qb θB rB) := by
  classical
  dsimp only
  have hConstants :=
    GKEK.Internal.Examples.Quadratic.lemEkMorseGlobalConstants U qa qb qs lam1 e₀ hM
  rcases hConstants with ⟨e, he, hForChart⟩
  refine ⟨e, he, ?_⟩
  intro γ hγ E P hChart
  have hForChart := hForChart γ hγ E P hChart
  dsimp only at hForChart
  let Hs : ℝ := Raw.commHeight U (Phase.mk qa 0) (Phase.mk qb 0)
  let μ : ℝ := GKEK.qsRate γ lam1
  let a : ℝ := GKEK.qsDiff γ lam1
  let z : Phase d := Phase.mk qs 0
  let n : Phase d := GKEK.qsNormal γ lam1 e
  let g : ℝ → ℝ := fun s => μ / (2 * a) * s ^ 2
  let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
    fun y => (1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y)
  let Φ : Chart (2 * d - 1) → Phase d := fun c => z + P c
  let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
    fun s y => GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
  rcases hForChart with ⟨_, _, _, ρ₁, c₀, hRest⟩
  rcases hRest with ⟨dist₀, _, _, _, r₁, hRest⟩
  let ρ₂ : ℝ := ρ₁ / 4
  let UBox : ℝ → Set (Phase d) := fun ρ =>
    Φ '' (WithLp.toLp 2 '' ({s | g s < ρ} ×ˢ {y | G y < ρ}))
  let sOf : Phase d → ℝ := fun x => inner ℝ n (x - z)
  let L : Set (Phase d) := {x | GKEK.ham U x < Hs}
  let Ca : Set (Phase d) := connectedComponentIn L (Phase.mk qa 0)
  let Cb : Set (Phase d) := connectedComponentIn L (Phase.mk qb 0)
  let Sminus : Set (Phase d) := UBox ρ₁ ∩ {x | GKEK.ham U x < Hs} ∩ {x | sOf x < 0}
  let Splus : Set (Phase d) := UBox ρ₁ ∩ {x | GKEK.ham U x < Hs} ∩ {x | 0 < sOf x}
  rcases hRest with ⟨_, hRest⟩
  rcases hRest with ⟨_, hRest⟩
  rcases hRest with ⟨_, hRest⟩
  rcases hRest with ⟨hρ₁, hRest⟩
  rcases hRest with ⟨hc₀, hRest⟩
  rcases hRest with ⟨hdist₀, hRest⟩
  rcases hRest with ⟨_, hRest⟩
  rcases hRest with ⟨_, hRest⟩
  rcases hRest with ⟨_, hRest⟩
  rcases hRest with ⟨_, hRest⟩
  rcases hRest with ⟨hr₁, hRest⟩
  rcases hRest with ⟨_, hRest⟩
  rcases hRest with ⟨_, hRest⟩
  rcases hRest with ⟨_, hRest⟩
  rcases hRest with ⟨hRbound, hRest⟩
  rcases hRest with ⟨hqaBox, hRest⟩
  rcases hRest with ⟨hqbBox, hRest⟩
  rcases hRest with ⟨hSminus, hRest⟩
  rcases hRest with ⟨hSplus, hRest⟩
  rcases hRest with ⟨_, hRest⟩
  rcases hRest with ⟨_, hRest⟩
  rcases hRest with ⟨hOrientationSmall, hRest⟩
  rcases hRest with ⟨hAnnular, hRest⟩
  rcases hRest with ⟨hNear, hRest⟩
  rcases hRest with ⟨hCrossB, hRest⟩
  rcases hRest with ⟨hCrossA, hRest⟩
  rcases hRest with ⟨hCenterB, hRest⟩
  rcases hRest with ⟨hCenterA, hAllScales⟩
  have hScaleData : ∀ rstar ∈ Ioc 0 r₁,
      4 * rstar < ρ₂ ∧ rstar / 8 ≤ 3 * ρ₂ / 8 ∧
        max (U qa) (U qb) < Hs - 2 * rstar := by
    intro rstar hrstar
    have h := hAllScales rstar hrstar
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have hSmall : 0 < ρ₁ ∧ ρ₂ = ρ₁ / 4 ∧ 0 < r₁ ∧
      ∀ rstar ∈ Ioc 0 r₁,
        4 * rstar < ρ₂ ∧ rstar / 8 ≤ 3 * ρ₂ / 8 ∧
          max (U qa) (U qb) < Hs - 2 * rstar := by
    exact ⟨hρ₁, rfl, hr₁, hScaleData⟩
  have hLocal : ∀ s y, g s < ρ₁ → G y < ρ₁ →
      (Hs - (9 / 8 : ℝ) * g s + (7 / 8 : ℝ) * G y ≤
          GKEK.ham U (z + P (WithLp.toLp 2 (s, y)))) ∧
        (GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) ≤
          Hs - (7 / 8 : ℝ) * g s + (9 / 8 : ℝ) * G y) := by
    intro s y hs hy
    have hAbs : |GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)| ≤
        (g s + G y) / 8 := by
      simpa only [R] using hRbound s y hs hy
    rcases abs_le.mp hAbs with ⟨hLo, hHi⟩
    have hEq : GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) =
        (Hs - g s + G y) +
          (GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)) := by
      ring
    constructor
    · linarith only [hEq, hLo]
    · linarith only [hEq, hHi]
  have hρside : 0 < ρ₁ / 2 := by positivity
  have hρsideLt : ρ₁ / 2 < ρ₁ := by linarith
  have hρsideMem : ρ₁ / 2 ∈ Ioo (0 : ℝ) ρ₁ := ⟨hρside, hρsideLt⟩
  have hOrientAt := hOrientationSmall (ρ₁ / 2) hρsideMem
  have hCaSide : closure Ca ∩ UBox (ρ₁ / 2) ⊆ {x | sOf x ≤ 0} := by
    intro x hx
    exact hOrientAt.1 ⟨hx.1, subset_closure hx.2⟩
  have hCbSide : closure Cb ∩ UBox (ρ₁ / 2) ⊆ {x | 0 ≤ sOf x} := by
    intro x hx
    exact hOrientAt.2 ⟨hx.1, subset_closure hx.2⟩
  have hPlacementSmall : ρ₂ = ρ₁ / 4 ∧
      ∀ rstar ∈ Ioc 0 r₁, 4 * rstar < ρ₂ ∧
        max (U qa) (U qb) < Hs - 2 * rstar := by
    refine ⟨rfl, ?_⟩
    intro rstar hrstar
    have h := hScaleData rstar hrstar
    exact ⟨h.1, h.2.2⟩
  have hPlacement :=
    GKEK.Internal.Examples.Quadratic.lemEkMorseGlobalPlacement U qa qb qs lam1 e₀ e hM he γ hγ E P hChart
      ρ₁ ρ₁ ρ₂ dist₀ r₁ hρ₁ hρ₁ (by dsimp [ρ₂]; positivity) hdist₀ hr₁ le_rfl
      ⟨hqaBox, hqbBox⟩ hPlacementSmall
  have hAnnular' : ∀ r x, 0 < r → r ≤ 3 * (ρ₁ / 4) / 8 →
      GKEK.ham U x < Hs + r → x ∈ closure (UBox (ρ₁ / 2)) →
        x ∉ UBox ρ₂ → c₀ ≤ |inner ℝ n (x - z)| := by
    intro r x hr hrsmall hlevel hx hxinner
    exact hAnnular r x hr hrsmall hlevel ⟨hx, hxinner⟩
  refine ⟨r₁, hr₁, ?_⟩
  intro rstar hrstar
  let I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))) :=
    ({s | g s < 4 * rstar}, {y | G y < rstar})
  have hRS := hAllScales rstar hrstar
  rcases hRS with ⟨h4rstar, hrstarCover, hWell, hCoverRaw, hqaN, hqbN, _⟩
  have hWell' : max (U qa) (U qb) < Hs - rstar := by
    have hrstar0 : 0 < rstar := hrstar.1
    linarith only [hWell, hrstar0]
  have hCover : ∀ x, GKEK.ham U x < Hs + rstar / 8 →
      ((∃ y ∈ closure Ca, dist x y < dist₀) ∨
        (∃ y ∈ closure Cb, dist x y < dist₀)) := by
    intro x hx
    obtain ⟨y, hy, hdist⟩ := hCoverRaw x hx
    rcases hy with hy | hy
    · exact Or.inl ⟨y, hy, hdist⟩
    · exact Or.inr ⟨y, hy, hdist⟩
  have hConnection :=
    GKEK.Internal.Examples.Quadratic.lemEkMorseGlobalConnection U qa qb qs lam1 e₀ e hM he γ hγ E P hChart
      ρ₁ ρ₂ r₁ hSmall (ρ₁ / 2) (by
        refine ⟨hρside, hρsideLt, ?_⟩
        dsimp only
        exact ⟨hSminus, hSplus, hCaSide, hCbSide⟩)
      (fun s y hs hy => (hLocal s y hs hy).2)
  rcases hConnection rstar hrstar with ⟨δ₀, hδ₀, sMinus, sPlus, hFaceData⟩
  rcases hFaceData with ⟨hInterval, hFaceData⟩
  rcases hFaceData with ⟨_, hFaceData⟩
  rcases hFaceData with ⟨_, hFaceData⟩
  rcases hFaceData with ⟨_, hFaceData⟩
  rcases hFaceData with ⟨_, hFaceData⟩
  rcases hFaceData with ⟨_, hFaceData⟩
  rcases hFaceData with ⟨_, hFaceData⟩
  rcases hFaceData with ⟨_, hFaceData⟩
  rcases hFaceData with ⟨hFaceMinus, hFaceData⟩
  rcases hFaceData with ⟨hFacePlus, _⟩
  have hSeparation :=
    GKEK.Internal.Examples.Quadratic.lemEkMorseGlobalSeparation U qa qb qs lam1 e₀ e hM he γ hγ E P hChart
      r₁ rstar ρ₁ c₀ dist₀
      ⟨hrstar.1, hrstar.2, hρ₁, hc₀, hdist₀, h4rstar, hrstarCover⟩
      hCover hNear ⟨hCrossB, hCrossA⟩ ⟨hCenterB, hCenterA⟩ ⟨hqaBox, hqbBox⟩
      hLocal
      (UBox (ρ₁ / 2)) (UBox ρ₂) rfl rfl hAnnular'
  have hConnectionGlobal :
      ∃ δ₀ > 0, ∃ sMinus sPlus : ℝ,
        I.1 = Ioo sMinus sPlus ∧
        (fun c => z + P c) '' (WithLp.toLp 2 '' ({sMinus} ×ˢ closure I.2)) ⊆
          connectedComponentIn {x | GKEK.ham U x < Hs - δ₀} (Phase.mk qa 0) ∧
        (fun c => z + P c) '' (WithLp.toLp 2 '' ({sPlus} ×ˢ closure I.2)) ⊆
          connectedComponentIn {x | GKEK.ham U x < Hs - δ₀} (Phase.mk qb 0) := by
    refine ⟨δ₀, hδ₀, sMinus, sPlus, ?_⟩
    refine ⟨?_, ?_⟩
    · exact hInterval
    · refine ⟨?_, ?_⟩
      · exact hFaceMinus
      · exact hFacePlus
  have hSeparationFinal := fun x hx => (hSeparation.2 x hx).2.2.2.2.2
  have hGlobal : GKEK.DiffGlobal U qa qb z n P Hs rstar I g := by
    dsimp only [GKEK.DiffGlobal]
    refine ⟨hqaN, hqbN, hWell', hConnectionGlobal, ?_⟩
    simpa only [Hs, μ, a, z, n, g, G, I, GKEK.bridge] using hSeparationFinal
  refine ⟨hGlobal, ?_⟩
  intro θA hθA θB hθB
  obtain ⟨ϱ, hϱ, hPlacementForRadii⟩ :=
    hPlacement rstar hrstar θA hθA θB hθB
  refine ⟨ϱ, hϱ, ?_⟩
  intro rA hrA rB hrB
  have hPlaced := hPlacementForRadii rA hrA rB hrB
  exact ⟨hPlaced.2.2.2.1, hPlaced.2.2.2.2.1⟩
end GKEK.Internal

end
