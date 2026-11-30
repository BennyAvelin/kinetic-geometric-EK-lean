/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.DiffPlacement
public import GeometricKineticEK.Frozen.Defs.DiffusiveSaddle
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.Phase_mk
public import GeometricKineticEK.Frozen.Defs.bridge
public import GeometricKineticEK.Frozen.Defs.cornerU
public import GeometricKineticEK.Frozen.Defs.ham
public import GeometricKineticEK.Frozen.Defs.tiltedEllipsoid
public import GeometricKineticEK.Helper.Examples.Corner.EqTerminalsShrink
public import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExamplePointwiseNeighborhood

/-! # Starting-terminal placement for the global corner example -/

@[expose] public section

open Filter Topology Asymptotics Set

namespace GKEK.Internal.Examples.Corner

private lemma cornerTerminalHamContinuous :
    Continuous (GKEK.ham GKEK.cornerU : GKEK.Phase 1 → ℝ) := by
  change Continuous (fun x : GKEK.Phase 1 =>
    GKEK.cornerU x.q + ‖x.p‖ ^ 2 / 2)
  have hU : Continuous (GKEK.cornerU : GKEK.Pos 1 → ℝ) := by
    change Continuous (fun q : GKEK.Pos 1 => |1 - WithLp.ofLp q 0 ^ 4|)
    fun_prop
  fun_prop [GKEK.Phase.q, GKEK.Phase.p]

/-- The terminal placement step in the proof of Proposition (prop:ek-global-corner-example). -/
theorem terminalPlacement (γ θA lam rstar : ℝ) (hγ : 0 < γ) (hθA : 0 < θA)
    (hlam : lam ∈ Ioo (0 : ℝ) 1) (P : GKEK.Chart 1 ≃L[ℝ] GKEK.Phase 1)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin 1))) (V₀ : Set (GKEK.Phase 1))
    (hV₀ : IsOpen V₀ ∧ GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0 ∈ V₀)
    (B W : Set (GKEK.Phase 1))
    (hB : GKEK.IsTerminal GKEK.cornerU lam (EuclideanSpace.single 0 1) B ∧
      GKEK.DiffPlacement GKEK.cornerU 0 P 1 rstar IY B ∧
      Disjoint (closure V₀) B ∧ B ⊆ W ∧
      (∀ x ∈ B, GKEK.ham GKEK.cornerU x < 1 - 2 * rstar))
    (hd : Module.finrank ℝ (GKEK.Phase 1) = (2 * 1 - 1) + 1)
    (E : EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] GKEK.Phase 1)
    (hSaddle : GKEK.DiffusiveSaddle hd GKEK.cornerU γ
      (EuclideanSpace.single 0 (-1)) (EuclideanSpace.single 0 1) 0
      (GKEK.psNormal γ (EuclideanSpace.single 0 1)) E P 1
      (γ / (1 + γ ^ 2)) rstar IY)
    (hU : GKEK.Standing GKEK.cornerU
      (EuclideanSpace.single 0 (-1)) (EuclideanSpace.single 0 1))
    (hLevel : GKEK.IsLevel GKEK.cornerU
      (EuclideanSpace.single 0 (-1)) (EuclideanSpace.single 0 1) lam) :
    ∃ V_B, V_B ∈ 𝓝 (GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0) ∧
      ∃ ϱA, 0 < ϱA ∧ ∀ rA ∈ Ioo (0 : ℝ) ϱA,
        let A := GKEK.tiltedEllipsoid (EuclideanSpace.single 0 (-1)) θA rA
        A ⊆ V₀ ∩ V_B ∧
        GKEK.IsTerminal GKEK.cornerU lam (EuclideanSpace.single 0 (-1)) A ∧
        GKEK.DiffPlacement GKEK.cornerU 0 P 1 rstar IY A ∧
        (∀ x ∈ A, GKEK.ham GKEK.cornerU x < 1 - 2 * rstar) ∧
        ∀ w : ℝ → ℝ → ℝ → GKEK.Phase 1 → ℝ,
          (∀ ε > 0, ∀ k > 0,
            GKEK.IsPenalizedSolution GKEK.cornerU γ ε B k (w ε k)) →
          (∀ᶠ ε in 𝓝[>] (0 : ℝ),
            GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0) < ⊤) ∧
          (∀ᶠ ε in 𝓝[>] (0 : ℝ),
            0 < GKEK.capDiff hd GKEK.cornerU P 1 (γ / (1 + γ ^ 2)) A B ε ∧
            GKEK.capDiff hd GKEK.cornerU P 1 (γ / (1 + γ ^ 2)) A B ε < ⊤) ∧
          ((fun ε =>
            (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0)).toReal) ~[
              𝓝[>] (0 : ℝ)] fun ε =>
            GKEK.powerNumer GKEK.cornerU (EuclideanSpace.single 0 (-1))
              (fun _ => 4) (fun _ => 1) ε /
              (GKEK.capDiff hd GKEK.cornerU P 1 (γ / (1 + γ ^ 2)) A B ε).toReal) := by
  classical
  let qa : GKEK.Pos 1 := EuclideanSpace.single 0 (-1)
  let qb : GKEK.Pos 1 := EuclideanSpace.single 0 1
  let xa : GKEK.Phase 1 := GKEK.Phase.mk qa 0
  let xb : GKEK.Phase 1 := GKEK.Phase.mk qb 0
  have hxaHam : GKEK.ham GKEK.cornerU xa = 0 := by
    norm_num [GKEK.ham, GKEK.cornerU, xa, qa,
      GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
  have hxbHam : GKEK.ham GKEK.cornerU xb = 0 := by
    norm_num [GKEK.ham, GKEK.cornerU, xb, qb,
      GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
  rcases hB.1.1 with ⟨θB, rB, _, hrB, hB_eq⟩
  have hxbB : xb ∈ B := by
    rw [hB_eq]
    simpa [GKEK.tiltedEllipsoid, xb, qb, GKEK.Phase.q, GKEK.Phase.p,
      GKEK.Phase.mk] using (sq_nonneg rB)
  have hxbEnergy := hB.2.2.2.2 xb hxbB
  have htargetPos : 0 < 1 - 2 * rstar := by
    rw [hxbHam] at hxbEnergy
    exact hxbEnergy
  rcases hSaddle.profiles with ⟨r₀, g, G, ω, hprofile⟩
  rcases hprofile with ⟨_, _, _, _, _, _, _, _, _, hrest⟩
  rcases hrest with ⟨_, _, _, _, _, _, hrest⟩
  rcases hrest with ⟨hnonneg, hrest⟩
  rcases hrest with ⟨_, hrest⟩
  rcases hrest with ⟨_, hrest⟩
  rcases hrest with ⟨_, hrest⟩
  rcases hrest with ⟨hglobal, _⟩
  have hrstar : 0 < rstar := hnonneg
  have hxaNotBridge : xa ∉ closure (@GKEK.bridge 1 0 P IY) := by
    simpa only [GKEK.bridge, zero_add] using hglobal.1
  obtain ⟨V_B, hVB, ϱPoint, hϱPoint, hPointShrink, hCallback⟩ :=
    GKEK.Internal.Examples.Corner.pointwiseNeighborhood hd γ hγ θA hθA V₀ hV₀ lam hLevel B hB.1 hU
  have hsmallCenter : GKEK.ham GKEK.cornerU xa < 1 - 2 * rstar := by
    rw [hxaHam]
    exact htargetPos
  have hlamCenter : GKEK.ham GKEK.cornerU xa < lam := by
    rw [hxaHam]
    exact hlam.1
  let smallEnergy : Set (GKEK.Phase 1) :=
    {x | GKEK.ham GKEK.cornerU x < 1 - 2 * rstar}
  let levelEnergy : Set (GKEK.Phase 1) :=
    {x | GKEK.ham GKEK.cornerU x < lam}
  let awayFromBridge : Set (GKEK.Phase 1) :=
    (closure (@GKEK.bridge 1 0 P IY))ᶜ
  let V : Set (GKEK.Phase 1) := smallEnergy ∩ (levelEnergy ∩ awayFromBridge)
  have hsmallMem : smallEnergy ∈ 𝓝 xa := by
    exact (isOpen_lt cornerTerminalHamContinuous continuous_const).mem_nhds hsmallCenter
  have hlevelMem : levelEnergy ∈ 𝓝 xa := by
    exact (isOpen_lt cornerTerminalHamContinuous continuous_const).mem_nhds hlamCenter
  have hbridgeMem : awayFromBridge ∈ 𝓝 xa :=
    isClosed_closure.isOpen_compl.mem_nhds hxaNotBridge
  have hVnhds : V ∈ 𝓝 xa := by
    dsimp [V]
    exact Filter.inter_mem hsmallMem (Filter.inter_mem hlevelMem hbridgeMem)
  obtain ⟨ϱGeo, hϱGeo, hGeoShrink⟩ :=
    GKEK.Internal.Examples.Corner.terminalsShrink qa θA hθA V hVnhds
  let ϱA := min ϱPoint ϱGeo
  have hϱA : 0 < ϱA := lt_min hϱPoint hϱGeo
  refine ⟨V_B, hVB, ϱA, hϱA, ?_⟩
  intro rA hrA
  let A : Set (GKEK.Phase 1) := GKEK.tiltedEllipsoid qa θA rA
  have hrPoint : rA < ϱPoint := lt_of_lt_of_le hrA.2 (min_le_left _ _)
  have hrGeo : rA < ϱGeo := lt_of_lt_of_le hrA.2 (min_le_right _ _)
  have hPoint := hPointShrink rA ⟨hrA.1, hrPoint⟩
  have hGeo := hGeoShrink rA hrA.1 hrGeo
  have hAsubBoth : A ⊆ V₀ ∩ V_B := by
    simpa only [A] using hPoint
  have hAcenter : xa ∈ A := by
    simpa only [A] using hGeo.1
  have hAconnected : IsConnected A := by
    simpa only [A] using hGeo.2.1
  have hAgeo : A ⊆ V := by
    simpa only [A] using hGeo.2.2
  have hAenergy : ∀ x ∈ A, GKEK.ham GKEK.cornerU x < 1 - 2 * rstar := by
    intro x hx
    exact (hAgeo hx).1
  have hAlevel : A ⊆ {x | GKEK.ham GKEK.cornerU x ≤ lam} := by
    intro x hx
    have hxlevel := (hAgeo hx).2.1
    change GKEK.ham GKEK.cornerU x < lam at hxlevel
    exact le_of_lt hxlevel
  have hAwell : A ⊆ GKEK.well GKEK.cornerU lam xa := by
    change A ⊆ connectedComponentIn {x | GKEK.ham GKEK.cornerU x ≤ lam} xa
    intro x hx
    exact hAconnected.isPreconnected.subset_connectedComponentIn hAcenter hAlevel hx
  have hAterminal :
      GKEK.IsTerminal GKEK.cornerU lam qa A := by
    change (∃ θ r, 0 < θ ∧ 0 < r ∧ A = GKEK.tiltedEllipsoid qa θ r) ∧
      A ⊆ GKEK.well GKEK.cornerU lam xa
    exact ⟨⟨θA, rA, hθA, hrA.1, rfl⟩, hAwell⟩
  have hAdisjoint : Disjoint A (closure (@GKEK.bridge 1 0 P IY)) := by
    rw [Set.disjoint_left]
    intro x hx hxBridge
    exact (hAgeo hx).2.2 hxBridge
  have hAplacement :
      GKEK.DiffPlacement GKEK.cornerU 0 P 1 rstar IY A := by
    change Disjoint A (closure (@GKEK.bridge 1 0 P IY)) ∧
      ∀ x ∈ A, GKEK.ham GKEK.cornerU x ≤ 1 - rstar
    refine ⟨hAdisjoint, ?_⟩
    intro x hx
    have hxEnergy := hAenergy x hx
    linarith only [hxEnergy, hrstar]
  refine ⟨hAsubBoth, hAterminal, hAplacement, hAenergy, ?_⟩
  intro w hw
  have hAsubVB : A ⊆ V_B := fun x hx => (hAsubBoth hx).2
  exact hCallback E P rstar IY hSaddle hB.1 hB.2.1 hB.2.1.1 hB.2.1.2
    A hAsubVB hAterminal hAplacement.1 hAplacement.2 w hw

end GKEK.Internal.Examples.Corner

end
