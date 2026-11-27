/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsAccess

/-! # Kinetic side-layer access estimate -/

@[expose] public section

open MeasureTheory Set Topology

namespace GKEK.Internal.Diffusive

private theorem kineticCsAccessHamiltonianContinuous {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hUcont : Continuous U) : Continuous (GKEK.ham U) := by
  change Continuous (fun x : GKEK.Phase d =>
    U ((WithLp.ofLp x).1) + ‖(WithLp.ofLp x).2‖ ^ 2 / 2)
  fun_prop

private theorem kineticCsAccessPathSupEndpoints {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU : Continuous U) (xa xb : GKEK.Phase d)
    (σ : C(unitInterval, GKEK.Phase d)) (hσzero : σ 0 = xa) (hσone : σ 1 = xb) :
    max (GKEK.ham U xa) (GKEK.ham U xb) ≤
      ⨆ t : unitInterval, GKEK.ham U (σ t) := by
  have hboundedImage : BddAbove
      ((fun t : unitInterval => GKEK.ham U (σ t)) '' (Set.univ : Set unitInterval)) :=
    isCompact_univ.bddAbove_image
      ((kineticCsAccessHamiltonianContinuous U hU).comp σ.continuous).continuousOn
  have hbounded : BddAbove (Set.range fun t : unitInterval => GKEK.ham U (σ t)) :=
    hboundedImage.mono (by
      rintro y ⟨t, rfl⟩
      exact ⟨t, Set.mem_univ _, rfl⟩)
  apply max_le
  · calc
      GKEK.ham U xa = GKEK.ham U (σ 0) := by rw [hσzero]
      _ ≤ ⨆ t : unitInterval, GKEK.ham U (σ t) := le_ciSup hbounded 0
  · calc
      GKEK.ham U xb = GKEK.ham U (σ 1) := by rw [hσone]
      _ ≤ ⨆ t : unitInterval, GKEK.ham U (σ t) := le_ciSup hbounded 1

private theorem kineticCsAccessWellsDisjointOfLevel {d : ℕ} (U : GKEK.Pos d → ℝ)
    (qa qb : GKEK.Pos d) (hStanding : GKEK.Standing U qa qb) (lam : ℝ)
    (hlevel : GKEK.IsLevel U qa qb lam) :
    Disjoint (GKEK.well U lam (GKEK.Phase.mk qa 0))
      (GKEK.well U lam (GKEK.Phase.mk qb 0)) := by
  let xa : GKEK.Phase d := GKEK.Phase.mk qa 0
  let xb : GKEK.Phase d := GKEK.Phase.mk qb 0
  let sublevel : Set (GKEK.Phase d) := {x | GKEK.ham U x ≤ lam}
  let mid : ℝ := (lam + GKEK.Raw.commHeight U xa xb) / 2
  let openSublevel : Set (GKEK.Phase d) := {x | GKEK.ham U x < mid}
  have hqaLam : U qa < lam := lt_of_le_of_lt (le_max_left _ _) hlevel.1
  have hqbLam : U qb < lam := lt_of_le_of_lt (le_max_right _ _) hlevel.1
  have hxaSublevel : xa ∈ sublevel := by
    dsimp [sublevel, xa]
    simpa [GKEK.ham, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using (le_of_lt hqaLam)
  have hxbSublevel : xb ∈ sublevel := by
    dsimp [sublevel, xb]
    simpa [GKEK.ham, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using (le_of_lt hqbLam)
  have hlamMid : lam < mid := by
    dsimp [mid]
    linarith [hlevel.2]
  have hmidHeight : mid < GKEK.Raw.commHeight U xa xb := by
    dsimp [mid]
    linarith [hlevel.2]
  have hsublevelOpen : IsOpen openSublevel :=
    isOpen_lt (kineticCsAccessHamiltonianContinuous U
      (LocallyLipschitz.continuous hStanding.lip)) continuous_const
  have hsublevelSubset : sublevel ⊆ openSublevel := by
    intro x hx
    exact lt_of_le_of_lt hx hlamMid
  have hxaOpen : xa ∈ openSublevel := hsublevelSubset hxaSublevel
  have hxbOpen : xb ∈ openSublevel := hsublevelSubset hxbSublevel
  apply Set.disjoint_left.mpr
  intro x hxaWell hxbWell
  have hcomponentsEq : GKEK.well U lam xa = GKEK.well U lam xb := by
    change connectedComponentIn sublevel xa = connectedComponentIn sublevel xb
    exact (connectedComponentIn_eq hxaWell).trans (connectedComponentIn_eq hxbWell).symm
  have hxbInQaWell : xb ∈ GKEK.well U lam xa := by
    rw [hcomponentsEq]
    exact mem_connectedComponentIn hxbSublevel
  have hqaWellInOpen : GKEK.well U lam xa ⊆ openSublevel := by
    change connectedComponentIn sublevel xa ⊆ openSublevel
    exact (connectedComponentIn_subset sublevel xa).trans hsublevelSubset
  have hqaWellPreconnected : IsPreconnected (GKEK.well U lam xa) := by
    change IsPreconnected (connectedComponentIn sublevel xa)
    exact isPreconnected_connectedComponentIn
  have hqaWellInOpenComponent :
      GKEK.well U lam xa ⊆ connectedComponentIn openSublevel xa :=
    hqaWellPreconnected.subset_connectedComponentIn
      (mem_connectedComponentIn hxaSublevel) hqaWellInOpen
  have hxbInOpenComponent : xb ∈ connectedComponentIn openSublevel xa :=
    hqaWellInOpenComponent hxbInQaWell
  have hopenComponentOpen : IsOpen (connectedComponentIn openSublevel xa) :=
    hsublevelOpen.connectedComponentIn
  have hopenComponentConnected : IsConnected (connectedComponentIn openSublevel xa) :=
    isConnected_connectedComponentIn_iff.mpr hxaOpen
  have hopenComponentPathConnected : IsPathConnected (connectedComponentIn openSublevel xa) :=
    hopenComponentOpen.isConnected_iff_isPathConnected.mp hopenComponentConnected
  have hjoinedInComponent : JoinedIn (connectedComponentIn openSublevel xa) xa xb :=
    hopenComponentPathConnected.joinedIn xa (mem_connectedComponentIn hxaOpen)
      xb hxbInOpenComponent
  obtain ⟨σPath, hσPath⟩ :=
    hjoinedInComponent.mono (connectedComponentIn_subset openSublevel xa)
  let σ : C(unitInterval, GKEK.Phase d) := σPath.toContinuousMap
  have hσzero : σ 0 = xa := by simp [σ]
  have hσone : σ 1 = xb := by simp [σ]
  have hσBelowMid : ∀ t : unitInterval, GKEK.ham U (σ t) < mid := by
    intro t
    exact hσPath t
  let σEndpoints : {τ : C(unitInterval, GKEK.Phase d) // τ 0 = xa ∧ τ 1 = xb} :=
    ⟨σ, ⟨hσzero, hσone⟩⟩
  obtain ⟨tmax, htmax, hmax⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty
      ((kineticCsAccessHamiltonianContinuous U
        (LocallyLipschitz.continuous hStanding.lip)).comp σ.continuous).continuousOn
  have hsupLe : (⨆ t : unitInterval, GKEK.ham U (σ t)) ≤ GKEK.ham U (σ tmax) := by
    apply ciSup_le
    intro t
    exact hmax (Set.mem_univ t)
  have hsupLt : (⨆ t : unitInterval, GKEK.ham U (σ t)) < mid :=
    lt_of_le_of_lt hsupLe (hσBelowMid tmax)
  have hheightBddBelow : BddBelow (Set.range fun
      τ : {τ : C(unitInterval, GKEK.Phase d) // τ 0 = xa ∧ τ 1 = xb} =>
        ⨆ t : unitInterval, GKEK.ham U (τ.1 t)) := by
    refine ⟨max (GKEK.ham U xa) (GKEK.ham U xb), ?_⟩
    rintro y ⟨τ, rfl⟩
    exact kineticCsAccessPathSupEndpoints U
      (LocallyLipschitz.continuous hStanding.lip) xa xb τ.1 τ.2.1 τ.2.2
  have hheightLe : GKEK.Raw.commHeight U xa xb ≤
      ⨆ t : unitInterval, GKEK.ham U (σ t) := by
    change sInf (Set.range fun
      τ : {τ : C(unitInterval, GKEK.Phase d) // τ 0 = xa ∧ τ 1 = xb} =>
        ⨆ t : unitInterval, GKEK.ham U (τ.1 t)) ≤ _
    exact csInf_le hheightBddBelow ⟨σEndpoints, rfl⟩
  exact (not_lt_of_ge hheightLe) (lt_trans hsupLt hmidHeight)

/-- Lemma (cp:lem:kinetic-cs-access). The common-level condition separates the terminal wells; the
side-layer estimate then gives both bounds with the same constants and source capacity mass. -/
theorem kineticCsAccess {d : ℕ} (U : GKEK.Pos d → ℝ) (γ : ℝ) (hγ : 0 < γ)
    (qa qb : GKEK.Pos d) (hStanding : GKEK.Standing U qa qb) (lam : ℝ)
    (hLevel : GKEK.IsLevel U qa qb lam) (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (a Hstar rstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY)
    (hTerminalPlacement : Disjoint (A ∪ B)
        (closure ((fun c => z + P c) '' ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2)))) ∧
      ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hstar - rstar) :
    ∃ C N b δ₁ : ℝ, 0 < C ∧ 0 ≤ N ∧ 0 < b ∧ 0 < δ₁ ∧
      ∀ (etaA etaB : ℝ → Measure (GKEK.Phase d)),
        (∀ ε, 0 < ε → GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
          (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) (etaA ε) (etaB ε)) →
        ∀ δ ε, 0 < δ → δ ≤ δ₁ → 0 < ε → ε ≤ 1 →
          Real.sqrt (∫ x in GKEK.Internal.Diffusive.kineticCsLayerMinus z P
              (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle)
              (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) δ,
              |GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x - 1| ^ 2 ∂volume) +
            Real.sqrt (∫ x in GKEK.Internal.Diffusive.kineticCsLayerPlus z P
              (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle)
              (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) δ,
              |GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x| ^ 2 ∂volume) ≤
              C * δ ^ (-N) * ε ^ (-(1 / 2 : ℝ)) *
                Real.exp ((Hstar - b * δ) / (2 * ε)) *
                  Real.sqrt (ENNReal.toReal
                    (GKEK.Internal.Assembly.sourceCapacityMass A (etaA ε))) := by
  have hAB : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro x hxA hxB
    have hWells := kineticCsAccessWellsDisjointOfLevel U qa qb hStanding lam hLevel
    exact hWells.notMem_of_mem_left (hA.2 hxA) (hB.2 hxB)
  exact GKEK.Internal.Diffusive.kineticCsAccessEstimate U γ hγ qa qb hStanding lam hLevel
    A B hA hB hAB hd z n E P a Hstar rstar IY hSaddle hTerminalPlacement

end GKEK.Internal.Diffusive

end
