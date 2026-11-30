/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.CorEkUniformChooseNeighborhood
public import GeometricKineticEK.Helper.Assembly.EncTerminalDisjointness
public import GeometricKineticEK.Frozen.Defs.QuadMin

/-! # Geometric neighborhood for the one-dimensional quartic saddle -/

@[expose] public noncomputable section

open Set Topology

namespace GKEK.Internal.Examples.Power

/-- The V₀ closure step in the proof of Remark (cp:cor:kinetic-quartic) (frozen quartic saddle:
choose an open neighborhood of the marked well whose closure is inside the selected leveling cube
and, whenever the proposed terminal is admissible, avoids that terminal. -/
theorem quarticV0Closure (U : GKEK.Pos 1 → ℝ) (qa qb : GKEK.Pos 1)
    (hU : GKEK.Standing U qa qb) (Qa : ℝ)
    (hQa : GKEK.QuadMin U qa (Matrix.of fun _ _ => Qa))
    (B' : Set (GKEK.Phase 1)) :
    ∃ Vgeom ∈ 𝓝 (GKEK.Phase.mk qa 0), IsOpen Vgeom ∧
      ((∃ lam₀, GKEK.IsLevel U qa qb lam₀ ∧ GKEK.IsTerminal U lam₀ qb B') →
        ∃ ρ b₁ b₂ b₃ rq rp : ℝ, ∃ Q₀ : Set (GKEK.Phase 1), ∃ Δ₀ : ℝ,
          0 < ρ ∧
          Disjoint (Metric.closedBall (GKEK.Phase.mk qa 0) ρ) B' ∧
          GKEK.ham U (GKEK.Phase.mk qa 0) < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧
          0 < rq ∧ 0 < rp ∧
          Q₀ = GKEK.Internal.Wells.phaseProductCube (GKEK.Phase.mk qa 0) rq rp ∧
          IsOpen Q₀ ∧ closure Vgeom ⊆ Q₀ ∧
          closure Q₀ ⊆ {x | GKEK.ham U x < b₁} ∧
          Δ₀ = b₁ - sSup (GKEK.ham U '' Q₀) ∧ 0 < Δ₀ ∧
          (∀ x ∈ Metric.closedBall (GKEK.Phase.mk qa 0) ρ,
            GKEK.ham U (GKEK.Phase.mk qa 0) ≤ GKEK.ham U x ∧
              (GKEK.ham U x = GKEK.ham U (GKEK.Phase.mk qa 0) →
                x = GKEK.Phase.mk qa 0)) ∧
          b₃ < sInf (GKEK.ham U '' Metric.sphere (GKEK.Phase.mk qa 0) ρ) ∧
          Disjoint (closure Vgeom) B') := by
  classical
  let _ := hQa
  let xa : GKEK.Phase 1 := GKEK.Phase.mk qa 0
  by_cases hAdmissible :
      ∃ lam₀, GKEK.IsLevel U qa qb lam₀ ∧ GKEK.IsTerminal U lam₀ qb B'
  · obtain ⟨lam₀, hlevel, hB⟩ := hAdmissible
    obtain ⟨_, hBclosed, hBavoid, _⟩ :=
      GKEK.Internal.Assembly.terminalDisjointness U qa qb hU lam₀ hlevel B' hB
    obtain ⟨ρ, b₁, b₂, b₃, rq, rp, Q₀, V₀, Δ₀,
        hρ, hballDisjoint, hballMinimum, hham, hb12, hb23, hb3sphere,
        hrq, hrp, hQeq, hQopen, hVopen, hxaV, hVQ, hQlow, hDelta, hDeltaPos⟩ :=
      GKEK.Internal.Assembly.ekUniform_chooseNeighborhood
        (by norm_num : 0 < 1) U qa qb hU B' hBclosed hBavoid
    have hSopen : IsOpen (V₀ ∩ B'ᶜ) := hVopen.inter hBclosed.isOpen_compl
    have hxaS : xa ∈ V₀ ∩ B'ᶜ := ⟨hxaV, hBavoid⟩
    have hSmem : V₀ ∩ B'ᶜ ∈ 𝓝 xa := hSopen.mem_nhds hxaS
    obtain ⟨N, hNmem, hNclosed, hNS⟩ := exists_mem_nhds_isClosed_subset hSmem
    let Vgeom : Set (GKEK.Phase 1) := interior N
    have hxaInterior : xa ∈ Vgeom := by
      change xa ∈ interior N
      exact mem_interior_iff_mem_nhds.mpr hNmem
    have hVgeomOpen : IsOpen Vgeom := isOpen_interior
    have hVgeomMem : Vgeom ∈ 𝓝 xa := hVgeomOpen.mem_nhds hxaInterior
    have hclosureVgeomN : closure Vgeom ⊆ N := by
      change closure (interior N) ⊆ N
      exact closure_minimal interior_subset hNclosed
    have hclosureVgeomQ : closure Vgeom ⊆ Q₀ := by
      intro x hx
      exact hVQ (subset_closure (hNS (hclosureVgeomN hx)).1)
    have hclosureVgeomB : closure Vgeom ⊆ B'ᶜ := by
      intro x hx
      exact (hNS (hclosureVgeomN hx)).2
    refine ⟨Vgeom, ?_, hVgeomOpen, fun _ => ?_⟩
    · simpa [xa] using hVgeomMem
    · refine ⟨ρ, b₁, b₂, b₃, rq, rp, Q₀, Δ₀, hρ, hballDisjoint, hham, hb12,
        hb23, hrq, hrp, hQeq, hQopen, hclosureVgeomQ, hQlow, hDelta, hDeltaPos,
        hballMinimum, hb3sphere, ?_⟩
      exact Set.disjoint_left.mpr fun x hx hxB => hclosureVgeomB hx hxB
  · let Vgeom : Set (GKEK.Phase 1) := Metric.ball xa 1
    have hxaV : xa ∈ Vgeom := Metric.mem_ball_self (by norm_num)
    have hVgeomOpen : IsOpen Vgeom := Metric.isOpen_ball
    have hVgeomMem : Vgeom ∈ 𝓝 xa := hVgeomOpen.mem_nhds hxaV
    refine ⟨Vgeom, ?_, hVgeomOpen, fun h => ?_⟩
    · simpa [xa] using hVgeomMem
    · exact False.elim (hAdmissible h)

end GKEK.Internal.Examples.Power
