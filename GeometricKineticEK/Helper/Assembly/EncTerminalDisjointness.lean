/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.Standing

import GeometricKineticEK.Helper.Assembly.EncCommunicationHeight

/-!
# Assembly terminal disjointness

At a level below the communication height, the two connected components of the closed
Hamiltonian sublevel are disjoint. The admissible terminal sets inherit the corresponding
closedness and separation properties.
-/

@[expose] public noncomputable section

open Set Topology

namespace GKEK.Internal.Assembly

private theorem ham_continuous_of_locallyLipschitz {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU : LocallyLipschitz U) : Continuous (GKEK.ham U) := by
  have _hUcont : Continuous U := LocallyLipschitz.continuous hU
  change Continuous (fun x : GKEK.Phase d =>
    U ((WithLp.ofLp x).1) + ‖(WithLp.ofLp x).2‖ ^ 2 / 2)
  fun_prop

private theorem pathSup_endpoints {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU : Continuous U) (xa xb : GKEK.Phase d)
    (σ : C(unitInterval, GKEK.Phase d)) (hσzero : σ 0 = xa) (hσone : σ 1 = xb) :
    max (GKEK.ham U xa) (GKEK.ham U xb) ≤
      ⨆ t : unitInterval, GKEK.ham U (σ t) := by
  obtain ⟨tmax, hmax⟩ :=
    (communicationHeight_path_maximum U hU xa xb).1 ⟨σ, ⟨hσzero, hσone⟩⟩
  have hpathBdd : BddAbove (Set.range fun t : unitInterval => GKEK.ham U (σ t)) := by
    refine ⟨GKEK.ham U (σ tmax), ?_⟩
    rintro y ⟨t, rfl⟩
    exact hmax t
  have hsupLe : (⨆ t : unitInterval, GKEK.ham U (σ t)) ≤ GKEK.ham U (σ tmax) :=
    ciSup_le hmax
  apply max_le
  · calc
      GKEK.ham U xa = GKEK.ham U (σ 0) := by rw [hσzero]
      _ ≤ ⨆ t : unitInterval, GKEK.ham U (σ t) := le_ciSup hpathBdd 0
  · calc
      GKEK.ham U xb = GKEK.ham U (σ 1) := by rw [hσone]
      _ ≤ ⨆ t : unitInterval, GKEK.ham U (σ t) := le_ciSup hpathBdd 1

private theorem tiltedEllipsoid_isClosed {d : ℕ} (q : GKEK.Pos d) (θ r : ℝ) :
    IsClosed (GKEK.tiltedEllipsoid q θ r) := by
  rw [GKEK.tiltedEllipsoid]
  change IsClosed {x : GKEK.Phase d |
    ‖(WithLp.ofLp x).1 - q‖ ^ 2 +
      ‖(WithLp.ofLp x).2 + θ • ((WithLp.ofLp x).1 - q)‖ ^ 2 ≤ r ^ 2}
  apply isClosed_le
  · fun_prop
  · exact continuous_const

private theorem terminal_isClosed {d : ℕ} (U : GKEK.Pos d → ℝ) (lam : ℝ)
    (q : GKEK.Pos d) (A : Set (GKEK.Phase d)) (hA : GKEK.IsTerminal U lam q A) :
    IsClosed A := by
  rcases hA.1 with ⟨θ, r, hθ, hr, hAeq⟩
  rw [hAeq]
  exact tiltedEllipsoid_isClosed q θ r

private theorem wells_disjoint_of_isLevel {d : ℕ} (U : GKEK.Pos d → ℝ)
    (qa qb : GKEK.Pos d) (hU : GKEK.Standing U qa qb) (lam : ℝ)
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
  have hsublevelOpen : IsOpen openSublevel := by
    apply isOpen_lt (ham_continuous_of_locallyLipschitz U hU.lip) continuous_const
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
  have hjoinedInComponent :
      JoinedIn (connectedComponentIn openSublevel xa) xa xb :=
    hopenComponentPathConnected.joinedIn xa (mem_connectedComponentIn hxaOpen)
      xb hxbInOpenComponent
  obtain ⟨σPath, hσPath⟩ := hjoinedInComponent.mono (connectedComponentIn_subset openSublevel xa)
  let σ : C(unitInterval, GKEK.Phase d) := σPath.toContinuousMap
  have hσzero : σ 0 = xa := by
    simp [σ]
  have hσone : σ 1 = xb := by
    simp [σ]
  let σEndpoints : {τ : C(unitInterval, GKEK.Phase d) // τ 0 = xa ∧ τ 1 = xb} :=
    ⟨σ, ⟨hσzero, hσone⟩⟩
  have hσBelowMid : ∀ t : unitInterval, GKEK.ham U (σ t) < mid := by
    intro t
    exact hσPath t
  obtain ⟨tmax, hmax⟩ :=
    (communicationHeight_path_maximum U
      (LocallyLipschitz.continuous hU.lip) xa xb).1
      σEndpoints
  have hpathBdd : BddAbove (Set.range fun t : unitInterval => GKEK.ham U (σ t)) := by
    refine ⟨GKEK.ham U (σ tmax), ?_⟩
    rintro y ⟨t, rfl⟩
    exact hmax t
  have hsupLe : (⨆ t : unitInterval, GKEK.ham U (σ t)) ≤ GKEK.ham U (σ tmax) :=
    ciSup_le hmax
  have hsupLt : (⨆ t : unitInterval, GKEK.ham U (σ t)) < mid :=
    lt_of_le_of_lt hsupLe (hσBelowMid tmax)
  have hheightLe : GKEK.Raw.commHeight U xa xb ≤
      ⨆ t : unitInterval, GKEK.ham U (σ t) := by
    have hUcont := LocallyLipschitz.continuous hU.lip
    have hheightBddBelow : BddBelow (Set.range fun
        τ : {τ : C(unitInterval, GKEK.Phase d) // τ 0 = xa ∧ τ 1 = xb} =>
          ⨆ t : unitInterval, GKEK.ham U (τ.1 t)) := by
      refine ⟨max (GKEK.ham U xa) (GKEK.ham U xb), ?_⟩
      rintro y ⟨τ, rfl⟩
      exact pathSup_endpoints U hUcont xa xb τ.1 τ.2.1 τ.2.2
    change sInf (Set.range fun
      τ : {τ : C(unitInterval, GKEK.Phase d) // τ 0 = xa ∧ τ 1 = xb} =>
        ⨆ t : unitInterval, GKEK.ham U (τ.1 t)) ≤ _
    exact csInf_le hheightBddBelow ⟨σEndpoints, rfl⟩
  exact (not_lt_of_ge hheightLe) (lt_trans hsupLt hmidHeight)

/-- At a common admissible level, the two wells are disjoint and every admissible terminal is closed
and avoids the opposite minimum. -/
theorem terminalDisjointness {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (lam : ℝ)
    (hlevel : GKEK.IsLevel U qa qb lam) (B : Set (GKEK.Phase d))
    (hB : GKEK.IsTerminal U lam qb B) :
    Disjoint (GKEK.well U lam (GKEK.Phase.mk qa 0))
        (GKEK.well U lam (GKEK.Phase.mk qb 0)) ∧
      IsClosed B ∧ GKEK.Phase.mk qa 0 ∉ B ∧
      ∀ A : Set (GKEK.Phase d), GKEK.IsTerminal U lam qa A →
        IsClosed A ∧ Disjoint A B ∧ GKEK.Phase.mk qb 0 ∉ A := by
  let xa : GKEK.Phase d := GKEK.Phase.mk qa 0
  let xb : GKEK.Phase d := GKEK.Phase.mk qb 0
  have hwellDisjoint := wells_disjoint_of_isLevel U qa qb hU lam hlevel
  have hxaWell : xa ∈ GKEK.well U lam xa := by
    apply mem_connectedComponentIn
    have hqaLam : U qa < lam := lt_of_le_of_lt (le_max_left _ _) hlevel.1
    dsimp [xa]
    simpa [GKEK.ham, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using (le_of_lt hqaLam)
  have hxbWell : xb ∈ GKEK.well U lam xb := by
    apply mem_connectedComponentIn
    have hqbLam : U qb < lam := lt_of_le_of_lt (le_max_right _ _) hlevel.1
    dsimp [xb]
    simpa [GKEK.ham, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using (le_of_lt hqbLam)
  have hBclosed : IsClosed B := terminal_isClosed U lam qb B hB
  have hxaNotB : xa ∉ B := by
    intro hxaB
    exact hwellDisjoint.notMem_of_mem_left hxaWell (hB.2 hxaB)
  refine ⟨hwellDisjoint, hBclosed, ?_, ?_⟩
  · simpa [xa] using hxaNotB
  · intro A hA
    have hAclosed : IsClosed A := terminal_isClosed U lam qa A hA
    have hABdisjoint : Disjoint A B := by
      apply Set.disjoint_left.mpr
      intro x hxA hxB
      exact hwellDisjoint.notMem_of_mem_left (hA.2 hxA) (hB.2 hxB)
    have hxbNotA : xb ∉ A := by
      intro hxbA
      exact hwellDisjoint.notMem_of_mem_right hxbWell (hA.2 hxbA)
    exact ⟨hAclosed, hABdisjoint, by simpa [xb] using hxbNotA⟩

end GKEK.Internal.Assembly

end
