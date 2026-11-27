/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CpLemKineticCsAccessExteriorCubeChains.LatticeCover
public import GeometricKineticEK.Helper.Diffusive.CpLemKineticCsAccessExteriorCubeChains.FiniteChains

/-! # Anchor insertion for exterior kinetic cube chains -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open Set Topology MeasureTheory

private theorem kineticCsExteriorAnchoredOverlapScale {d : ℕ} (c δ : ℝ)
    (hc : 0 < c) (hδ : 0 < δ) :
    ENNReal.ofReal ((4 * c) ^ (2 * d) * δ ^ (2 * (d : ℝ))) =
      ENNReal.ofReal (2 * (2 * (c * δ))) ^ d *
        ENNReal.ofReal (2 * (2 * (c * δ))) ^ d := by
  have hExp : 2 * (d : ℝ) = ((2 * d : ℕ) : ℝ) := by push_cast; ring
  have hreal : (4 * c) ^ (2 * d) * δ ^ (2 * (d : ℝ)) =
      (4 * (c * δ)) ^ (2 * d) := by
    rw [hExp, Real.rpow_natCast]
    rw [← mul_pow]
    congr 1
    ring
  have hprod : ENNReal.ofReal (4 * (c * δ)) ^ d *
      ENNReal.ofReal (4 * (c * δ)) ^ d =
      ENNReal.ofReal ((4 * (c * δ)) ^ (2 * d)) := by
    calc
      _ = ENNReal.ofReal (4 * (c * δ)) ^ (d + d) := by rw [← pow_add]
      _ = ENNReal.ofReal (4 * (c * δ)) ^ (2 * d) := by congr 1; omega
      _ = ENNReal.ofReal ((4 * (c * δ)) ^ (2 * d)) :=
        (ENNReal.ofReal_pow (by positivity) (2 * d)).symm
  calc
    ENNReal.ofReal ((4 * c) ^ (2 * d) * δ ^ (2 * (d : ℝ))) =
        ENNReal.ofReal ((4 * (c * δ)) ^ (2 * d)) := by rw [hreal]
    _ = ENNReal.ofReal (4 * (c * δ)) ^ d *
        ENNReal.ofReal (4 * (c * δ)) ^ d := hprod.symm
    _ = ENNReal.ofReal (2 * (2 * (c * δ))) ^ d *
        ENNReal.ofReal (2 * (2 * (c * δ))) ^ d := by
          simp only [show (4 : ℝ) * (c * δ) = 2 * (2 * (c * δ)) by ring]

set_option linter.style.haveILetI false in
/-- The exterior cube chains step in the proof of Lemma (cp:lem:kinetic-cs-access): add a fixed
anchor cube to the bounded lattice cover and retain uniform exterior bounds and finite overlap
chains. -/
theorem kineticCsExteriorAnchoredCover {d : ℕ} (R c δ : ℝ)
    (hR : 0 ≤ R) (hc : 0 < c) (hδ : 0 < δ) (hδone : δ ≤ 1)
    (S : Set (GKEK.Phase d)) (hS : IsPreconnected S)
    (hBound : ∀ x ∈ S,
      (∀ i : Fin d, |x.q i| ≤ R) ∧ (∀ i : Fin d, |x.p i| ≤ R))
    (x₀ : GKEK.Phase d) (hx₀ : x₀ ∈ S)
    (height : GKEK.Phase d → ℝ) (level rise : ℝ)
    (Kcenters T : Set (GKEK.Phase d))
    (hLow : ∀ y ∈ S, height y ≤ level)
    (hPlacement : ∀ a y : GKEK.Phase d,
      y ∈ S → y ∈ GKEK.Internal.Wells.phaseProductCube a (c * δ) (c * δ) →
      let Q := GKEK.Internal.Wells.phaseProductCube a
        (2 * (2 * (c * δ))) (2 * (2 * (c * δ)))
      a ∈ Kcenters ∧ IsCompact (closure Q) ∧ closure Q ⊆ Tᶜ ∧
        ∀ x ∈ Q, height x ≤ height y + rise) :
    let ρ := c * δ
    let anchor : GKEK.Phase d × ℝ × ℝ := (x₀, (2 * ρ, 2 * ρ))
    let bound := ((2 * R / c + 5) ^ (2 * d) + 1) *
      δ ^ (-(2 * (d : ℝ)))
    ∃ F : Finset (GKEK.Phase d × ℝ × ℝ),
      anchor ∈ F ∧ (F.card : ℝ) ≤ bound ∧
      (∀ a ∈ F, a.2.1 = 2 * ρ ∧ a.2.2 = 2 * ρ) ∧
      (∀ x ∈ S, ∃ a ∈ F,
        x ∈ GKEK.Internal.Wells.phaseProductCube a.1 a.2.1 a.2.2) ∧
      (∀ a ∈ F,
        let Q := GKEK.Internal.Wells.phaseProductCube a.1
          (2 * a.2.1) (2 * a.2.2)
        a.1 ∈ Kcenters ∧ IsCompact (closure Q) ∧ closure Q ⊆ Tᶜ ∧
          ∀ x ∈ Q, Disjoint Q T ∧ height x ≤ level + rise) ∧
      ∀ a ∈ F, ∃ m : ℕ, (m : ℝ) ≤ bound ∧
        ∃ chain : Fin (m + 1) → GKEK.Phase d × ℝ × ℝ,
          chain 0 = anchor ∧ chain ⟨m, Nat.lt_succ_self m⟩ = a ∧
          (∀ i, chain i ∈ F) ∧
          ∀ i : Fin m,
            ENNReal.ofReal ((4 * c) ^ (2 * d) * δ ^ (2 * (d : ℝ))) ≤
              volume
                (GKEK.Internal.Wells.phaseProductCube (chain i.castSucc).1
                    (2 * (chain i.castSucc).2.1) (2 * (chain i.castSucc).2.2) ∩
                  GKEK.Internal.Wells.phaseProductCube (chain i.succ).1
                    (2 * (chain i.succ).2.1) (2 * (chain i.succ).2.2)) := by
  dsimp only
  let ρ : ℝ := c * δ
  have hρ : 0 < ρ := mul_pos hc hδ
  let anchor : GKEK.Phase d × ℝ × ℝ := (x₀, (2 * ρ, 2 * ρ))
  let bound : ℝ := ((2 * R / c + 5) ^ (2 * d) + 1) *
    δ ^ (-(2 * (d : ℝ)))
  letI instDiffusiveAnchoredCoverDecidableEq :
      DecidableEq (GKEK.Phase d × ℝ × ℝ) := Classical.decEq _
  obtain ⟨F₀, hF₀, hCover₀, hCard₀⟩ :=
    kineticCsExteriorLatticeCover R c δ hR hc hδ hδone S hBound
  let F : Finset (GKEK.Phase d × ℝ × ℝ) := insert anchor F₀
  have hRadius : ∀ a ∈ F, a.2.1 = 2 * ρ ∧ a.2.2 = 2 * ρ := by
    intro a ha
    rcases Finset.mem_insert.mp (by simpa [F] using ha) with haAnchor | ha₀
    · subst a
      exact ⟨rfl, rfl⟩
    · exact ⟨(hF₀ a ha₀).1, (hF₀ a ha₀).2.1⟩
  have hAnchorHit : x₀ ∈ GKEK.Internal.Wells.phaseProductCube x₀ ρ ρ := by
    rw [GKEK.Internal.Wells.mem_phaseProductCube]
    exact ⟨fun _ => by simpa using hρ, fun _ => by simpa using hρ⟩
  have hPlacePair (a : GKEK.Phase d × ℝ × ℝ)
      (haq : a.2.1 = 2 * ρ) (hap : a.2.2 = 2 * ρ)
      (y : GKEK.Phase d) (hy : y ∈ S)
      (hsmall : y ∈ GKEK.Internal.Wells.phaseProductCube a.1 ρ ρ) :
      a.1 ∈ Kcenters ∧
        IsCompact (closure (GKEK.Internal.Wells.phaseProductCube a.1
          (2 * a.2.1) (2 * a.2.2))) ∧
        closure (GKEK.Internal.Wells.phaseProductCube a.1
          (2 * a.2.1) (2 * a.2.2)) ⊆ Tᶜ ∧
        ∀ x ∈ GKEK.Internal.Wells.phaseProductCube a.1
          (2 * a.2.1) (2 * a.2.2),
          Disjoint (GKEK.Internal.Wells.phaseProductCube a.1
            (2 * a.2.1) (2 * a.2.2)) T ∧ height x ≤ level + rise := by
    have hPlaced := hPlacement a.1 y hy hsmall
    dsimp only at hPlaced
    rcases hPlaced with ⟨hCenter, hCompact, hClosure, hHeight⟩
    have hClosure' : closure (GKEK.Internal.Wells.phaseProductCube a.1
        (2 * a.2.1) (2 * a.2.2)) ⊆ Tᶜ := by
      simpa [ρ, haq, hap] using hClosure
    refine ⟨hCenter, ?_, hClosure', ?_⟩
    · simpa [ρ, haq, hap] using hCompact
    · intro x hx
      refine ⟨?_, ?_⟩
      · apply Set.disjoint_left.mpr
        intro z hzQ hzT
        exact (hClosure' (subset_closure hzQ)) hzT
      · have hx' : x ∈ GKEK.Internal.Wells.phaseProductCube a.1
          (2 * (2 * (c * δ))) (2 * (2 * (c * δ))) := by
            simpa [ρ, haq, hap] using hx
        exact (hHeight x hx').trans (by nlinarith [hLow y hy])
  have hPlaced : ∀ a ∈ F,
      a.1 ∈ Kcenters ∧
        IsCompact (closure (GKEK.Internal.Wells.phaseProductCube a.1
          (2 * a.2.1) (2 * a.2.2))) ∧
        closure (GKEK.Internal.Wells.phaseProductCube a.1
          (2 * a.2.1) (2 * a.2.2)) ⊆ Tᶜ ∧
        ∀ x ∈ GKEK.Internal.Wells.phaseProductCube a.1
          (2 * a.2.1) (2 * a.2.2),
          Disjoint (GKEK.Internal.Wells.phaseProductCube a.1
            (2 * a.2.1) (2 * a.2.2)) T ∧ height x ≤ level + rise := by
    intro a ha
    have ⟨haq, hap⟩ := hRadius a ha
    rcases Finset.mem_insert.mp (by simpa [F] using ha) with haAnchor | ha₀
    · have hae : a = anchor := haAnchor
      subst a
      exact hPlacePair anchor (by rfl) (by rfl) x₀ hx₀ hAnchorHit
    · obtain ⟨_, _, hhit⟩ := hF₀ a ha₀
      obtain ⟨y, hy, hsmall⟩ := hhit
      exact hPlacePair a haq hap y hy hsmall
  have hCard : (F.card : ℝ) ≤ bound := by
    calc
      (F.card : ℝ) ≤ ((F₀.card + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_insert_le anchor F₀)
      _ ≤ bound := by simpa [bound] using hCard₀
  have hCover : ∀ x ∈ S,
      ∃ a ∈ F, x ∈ GKEK.Internal.Wells.phaseProductCube a.1 a.2.1 a.2.2 := by
    intro x hx
    obtain ⟨a, ha, hsmall⟩ := hCover₀ x hx
    refine ⟨a, Finset.mem_insert_of_mem ha, ?_⟩
    have hrad := hF₀ a ha
    have haq := hrad.1
    have hap := hrad.2.1
    rw [GKEK.Internal.Wells.mem_phaseProductCube] at hsmall ⊢
    rcases hsmall with ⟨hxq, hxp⟩
    constructor
    · intro i
      calc
        |x.q i - a.1.q i| < ρ := hxq i
        _ ≤ a.2.1 := by rw [haq]; dsimp [ρ]; nlinarith [mul_pos hc hδ]
    · intro i
      calc
        |x.p i - a.1.p i| < ρ := hxp i
        _ ≤ a.2.2 := by rw [hap]; dsimp [ρ]; nlinarith [mul_pos hc hδ]
  have hChains :=
    kineticCsExteriorFiniteChains S hS ρ hρ F₀
      (by
        intro a ha
        exact ⟨(hF₀ a ha).1, (hF₀ a ha).2.1, (hF₀ a ha).2.2⟩)
      (by
        intro x hx
        exact hCover₀ x hx)
      x₀ hx₀
  have hChainResult : ∀ a ∈ F, ∃ m : ℕ, (m : ℝ) ≤ bound ∧
      ∃ chain : Fin (m + 1) → GKEK.Phase d × ℝ × ℝ,
        chain 0 = anchor ∧ chain ⟨m, Nat.lt_succ_self m⟩ = a ∧
        (∀ i, chain i ∈ F) ∧
        ∀ i : Fin m,
          ENNReal.ofReal ((4 * c) ^ (2 * d) * δ ^ (2 * (d : ℝ))) ≤
            volume
              (GKEK.Internal.Wells.phaseProductCube (chain i.castSucc).1
                  (2 * (chain i.castSucc).2.1) (2 * (chain i.castSucc).2.2) ∩
                GKEK.Internal.Wells.phaseProductCube (chain i.succ).1
                  (2 * (chain i.succ).2.1) (2 * (chain i.succ).2.2)) := by
    intro a ha
    have haC : a ∈ insert anchor F₀ := by simpa [F] using ha
    obtain ⟨m, hm, chain, hstart, hfinish, hchain, hoverlap⟩ := hChains a haC
    have hmBound : (m : ℝ) ≤ bound := by
      exact (show (m : ℝ) ≤ ((F₀.card + 1 : ℕ) : ℝ) by exact_mod_cast hm).trans
        (by simpa [bound] using hCard₀)
    refine ⟨m, hmBound, chain, hstart, hfinish, ?_, ?_⟩
    · intro i
      change chain i ∈ insert anchor F₀
      exact hchain i
    · intro i
      rw [kineticCsExteriorAnchoredOverlapScale c δ hc hδ]
      exact hoverlap i
  refine ⟨F, ?_, hCard, ?_, ?_, ?_, hChainResult⟩
  · exact Finset.mem_insert_self anchor F₀
  · exact hRadius
  · exact hCover
  · intro a ha
    simpa using hPlaced a ha

end GKEK.Internal.Diffusive

end
