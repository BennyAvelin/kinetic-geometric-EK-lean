/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.DiffGlobal
public import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleConnection
public import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleCenterClearance
public import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleSeparation
public import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleCutoff
public import GeometricKineticEK.Helper.Examples.Quadratic.EncDiffusiveSideSetEncoding

/-!
# Global conditions for the corner example
-/

@[expose] public section

open Set Topology

namespace GKEK.Internal.Examples.Corner

/-- The global conditions step in the proof of Proposition (prop:ek-global-corner-example): the
corner bridge and cutoff satisfy the frozen global conditions. -/
theorem globalConditions (γ rs : ℝ) (hγ : 0 < γ) (hrs : 0 < rs)
    (P : GKEK.Chart 1 ≃L[ℝ] GKEK.Phase 1)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin 1)))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin 1) → ℝ) (ω : ℝ → ℝ) (r₀ : ℝ)
    (n : GKEK.Phase 1) (φ₀ : ℝ → ℝ)
    (hn : n = GKEK.psNormal γ (EuclideanSpace.single 0 1))
    (hProfiles : @GKEK.DiffProfiles 1 GKEK.cornerU 0 P 1 rs IY r₀ g G ω)
    (hRectangle : IY = ({s | g s < 4 * rs}, {y | G y < rs}))
    (hCenters : GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0 ∉
          closure (@GKEK.bridge 1 0 P IY) ∧
        GKEK.Phase.mk (EuclideanSpace.single 0 1) 0 ∉
          closure (@GKEK.bridge 1 0 P IY) ∧
        max (GKEK.cornerU (EuclideanSpace.single 0 (-1)))
            (GKEK.cornerU (EuclideanSpace.single 0 1)) < 1 - rs)
    (hConnection : ∃ δ₀ > 0, ∃ sm sp : ℝ, IY.1 = Ioo sm sp ∧
      let Y := {y : EuclideanSpace ℝ (Fin 1) | G y < rs}
      let Fm := (fun c : GKEK.Chart 1 => P c) ''
        (WithLp.toLp 2 '' ({sm} ×ˢ closure Y))
      let Fp := (fun c : GKEK.Chart 1 => P c) ''
        (WithLp.toLp 2 '' ({sp} ×ˢ closure Y))
      Fm ⊆ connectedComponentIn
        {x | GKEK.ham GKEK.cornerU x < 1 - δ₀}
        (GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0) ∧
      Fp ⊆ connectedComponentIn
        {x | GKEK.ham GKEK.cornerU x < 1 - δ₀}
        (GKEK.Phase.mk (EuclideanSpace.single 0 1) 0))
    (hSeparation : ∀ x ∈
        {x : GKEK.Phase 1 | GKEK.ham GKEK.cornerU x < 1 + rs / 8} \
          closure (@GKEK.bridge 1 0 P IY),
      ¬ ((closure (connectedComponentIn
          ({x | GKEK.ham GKEK.cornerU x < 1 + rs / 8} \
            closure (@GKEK.bridge 1 0 P IY)) x) ∩
          (GKEK.Internal.Assembly.ekSideSets GKEK.cornerU 0 n
            (GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0)
            (GKEK.Phase.mk (EuclideanSpace.single 0 1) 0) 1 rs
            (@GKEK.bridge 1 0 P IY) φ₀).1).Nonempty ∧
        (closure (connectedComponentIn
          ({x | GKEK.ham GKEK.cornerU x < 1 + rs / 8} \
            closure (@GKEK.bridge 1 0 P IY)) x) ∩
          (GKEK.Internal.Assembly.ekSideSets GKEK.cornerU 0 n
            (GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0)
            (GKEK.Phase.mk (EuclideanSpace.single 0 1) 0) 1 rs
            (@GKEK.bridge 1 0 P IY) φ₀).2).Nonempty))
    (hIc : {s : ℝ | g s < rs / 8} = Ioo
      (-(rs / 8) ^ (1 / 4 : ℝ) / (Real.sqrt (1 + γ ^ 2) / γ))
      ((rs / 8) ^ (1 / 4 : ℝ) / (Real.sqrt (1 + γ ^ 2) / γ)))
    (hCutoff : (∀ s, φ₀ s ∈ Icc (0 : ℝ) 1) ∧
      (∀ s, s ≤ -(rs / 8) ^ (1 / 4 : ℝ) /
        (Real.sqrt (1 + γ ^ 2) / γ) → φ₀ s = 1) ∧
      (∀ s, (rs / 8) ^ (1 / 4 : ℝ) /
        (Real.sqrt (1 + γ ^ 2) / γ) ≤ s → φ₀ s = 0) ∧
      StrictAntiOn φ₀ (Ioo
        (-(rs / 8) ^ (1 / 4 : ℝ) / (Real.sqrt (1 + γ ^ 2) / γ))
        ((rs / 8) ^ (1 / 4 : ℝ) / (Real.sqrt (1 + γ ^ 2) / γ)))) :
    let qa : GKEK.Pos 1 := EuclideanSpace.single 0 (-1)
    let qb : GKEK.Pos 1 := EuclideanSpace.single 0 1
    GKEK.DiffGlobal GKEK.cornerU qa qb 0 n P 1 rs IY g := by
  have _hnUse := hn
  have _hProfilesUse := hProfiles
  dsimp only
  -- The target contains the center, connection and separation clauses in its frozen form.
  refine ⟨hCenters.1, hCenters.2.1, hCenters.2.2, ?_, ?_⟩
  · rcases hConnection with ⟨δ₀, hδ₀, sm, sp, hInterval, hMinus, hPlus⟩
    refine ⟨δ₀, hδ₀, sm, sp, hInterval, ?_, ?_⟩
    · simpa only [hRectangle, zero_add] using hMinus
    · simpa only [hRectangle, zero_add] using hPlus
  · intro x hx
    let α : ℝ := Real.sqrt (1 + γ ^ 2) / γ
    have hα : 0 < α := by
      dsimp [α]
      positivity
    let sMinus : ℝ := -((rs / 8) ^ (1 / 4 : ℝ)) / α
    let sPlus : ℝ := ((rs / 8) ^ (1 / 4 : ℝ)) / α
    have hEnds : sMinus < sPlus := by
      dsimp [sMinus, sPlus]
      have hpow : 0 < (rs / 8) ^ (1 / 4 : ℝ) :=
        Real.rpow_pos_of_pos (by positivity) _
      have hratio : 0 < (rs / 8) ^ (1 / 4 : ℝ) / α := div_pos hpow hα
      rw [neg_div]
      linarith only [hratio]
    have hRange : ∀ s, φ₀ s ∈ Icc (0 : ℝ) 1 := hCutoff.1
    have hLeft : ∀ s ≤ sMinus, φ₀ s = 1 := by
      intro s hs
      apply hCutoff.2.1 s
      simpa [sMinus, α] using hs
    have hRight : ∀ s ≥ sPlus, φ₀ s = 0 := by
      intro s hs
      apply hCutoff.2.2.1 s
      simpa [sPlus, α] using hs
    have hStrict : StrictAntiOn φ₀ (Ioo sMinus sPlus) := by
      simpa [sMinus, sPlus, α] using hCutoff.2.2.2
    have hEncoding := GKEK.Internal.Examples.Quadratic.encDiffusiveSideSetEncoding
      GKEK.cornerU (EuclideanSpace.single 0 (-1))
      (EuclideanSpace.single 0 1) 0 n P 1 rs IY g G φ₀ sMinus sPlus
      hRectangle hIc hEnds hRange hLeft hRight hStrict
    rcases hEncoding with ⟨_, hRaw, hMeet⟩
    have hRawSep := hSeparation x hx
    intro hBoth
    apply hRawSep
    have hFrozenMeet :
        ((closure (connectedComponentIn
          ({y | GKEK.ham GKEK.cornerU y < 1 + rs / 8} \
            closure (@GKEK.bridge 1 0 P IY)) x) ∩
          (GKEK.Internal.Assembly.ekSideSets GKEK.cornerU 0 n
            (GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0)
            (GKEK.Phase.mk (EuclideanSpace.single 0 1) 0) 1 rs
            (@GKEK.bridge 1 0 P IY) φ₀).1).Nonempty ∧
        (closure (connectedComponentIn
          ({y | GKEK.ham GKEK.cornerU y < 1 + rs / 8} \
            closure (@GKEK.bridge 1 0 P IY)) x) ∩
          (GKEK.Internal.Assembly.ekSideSets GKEK.cornerU 0 n
            (GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0)
            (GKEK.Phase.mk (EuclideanSpace.single 0 1) 0) 1 rs
            (@GKEK.bridge 1 0 P IY) φ₀).2).Nonempty) := by
      apply (hMeet (connectedComponentIn
        ({y | GKEK.ham GKEK.cornerU y < 1 + rs / 8} \
          closure (@GKEK.bridge 1 0 P IY)) x)).2
      exact hBoth
    simpa only [hRaw] using hFrozenMeet

end GKEK.Internal.Examples.Corner

end
