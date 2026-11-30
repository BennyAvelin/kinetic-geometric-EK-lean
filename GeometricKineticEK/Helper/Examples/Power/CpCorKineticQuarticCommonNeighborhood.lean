/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Thm.ek_diffusive_quadratic_well
public import GeometricKineticEK.Helper.Assembly.CorEkUniform
public import GeometricKineticEK.Helper.Examples.Power.CpCorKineticQuarticV0Closure

/-! # Common neighborhood for the one-dimensional quartic saddle -/

@[expose] public noncomputable section

open Asymptotics Filter Set Topology
open scoped ENNReal

namespace GKEK.Internal.Examples.Power

/-- The common neighborhood step in the proof of Remark (cp:cor:kinetic-quartic), from the frozen
quartic saddle : combine the quadratic-well estimate with one open neighborhood that also supports
the quartic geometry and the conditional uniform-leveling estimate. -/
theorem quarticCommonNeighborhood
    (hd : Module.finrank ℝ (GKEK.Phase 1) = (2 * 1 - 1) + 1)
    (U : GKEK.Pos 1 → ℝ) (γ : ℝ) (hγ : 0 < γ)
    (qa qb : GKEK.Pos 1) (hU : GKEK.Standing U qa qb)
    (Qa : ℝ) (hQa : GKEK.QuadMin U qa (Matrix.of fun _ _ => Qa))
    (B' : Set (GKEK.Phase 1)) :
    ∃ Vq ∈ 𝓝 (GKEK.Phase.mk qa 0),
      (∀ lam, GKEK.IsLevel U qa qb lam →
        ∀ (_hB : GKEK.IsTerminal U lam qb B'),
        ∀ z' n' : GKEK.Phase 1,
        ∀ E' : EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] GKEK.Phase 1,
        ∀ P' : GKEK.Chart 1 ≃L[ℝ] GKEK.Phase 1,
        ∀ Hs' a' rs' : ℝ,
        ∀ IY : Set ℝ × Set (EuclideanSpace ℝ (Fin 1)),
        (hS : GKEK.DiffusiveSaddle hd U γ qa qb z' n' E' P' Hs' a' rs' IY) →
        Disjoint B' (closure ((fun c => z' + P' c) ''
          (WithLp.toLp 2 '' (IY.1 ×ˢ IY.2)))) →
        (∀ x ∈ B', GKEK.ham U x ≤ Hs' - rs') →
        ∀ A' ⊆ Vq, GKEK.IsTerminal U lam qa A' →
        Disjoint A' (closure ((fun c => z' + P' c) ''
          (WithLp.toLp 2 '' (IY.1 ×ˢ IY.2)))) →
        (∀ x ∈ A', GKEK.ham U x ≤ Hs' - rs') →
        ∀ w : ℝ → ℝ → ℝ → GKEK.Phase 1 → ℝ,
        (∀ ε > 0, ∀ k > 0,
          GKEK.IsPenalizedSolution U γ ε B' k (w ε k)) →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ),
          GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0) < ⊤) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ),
          0 < GKEK.capDiff hd U P' Hs' a' A' B' ε ∧
            GKEK.capDiff hd U P' Hs' a' A' B' ε < ⊤) ∧
        (fun ε => (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
          (fun ε => GKEK.quadNumer U qa (Matrix.of fun _ _ => Qa) ε /
            (GKEK.capDiff hd U P' Hs' a' A' B' ε).toReal) ∧
        (fun ε => (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
          (fun ε => GKEK.quadNumer U qa (Matrix.of fun _ _ => Qa) ε *
            (GKEK.Raw.distP U (P'.symm : GKEK.Phase 1 →L[ℝ] GKEK.Chart 1) A' B' ε).toReal /
            (ε * a' * Real.exp (Hs' / ε) * (GKEK.cutP hd U P' A' B' ε).toReal))) ∧
      ∃ Vgeom ∈ 𝓝 (GKEK.Phase.mk qa 0), IsOpen Vgeom ∧
        ∃ V₀ ∈ 𝓝 (GKEK.Phase.mk qa 0), IsOpen V₀ ∧
          closure V₀ ⊆ Vq ∩ Vgeom ∧
          ((∃ lam₀, GKEK.IsLevel U qa qb lam₀ ∧
              GKEK.IsTerminal U lam₀ qb B') →
            ∃ ρ b₁ b₂ b₃ rq rp : ℝ,
            ∃ Q₀ : Set (GKEK.Phase 1),
            ∃ Δgeom : ℝ,
              0 < ρ ∧
              Disjoint (Metric.closedBall (GKEK.Phase.mk qa 0) ρ) B' ∧
              GKEK.ham U (GKEK.Phase.mk qa 0) < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧
              0 < rq ∧ 0 < rp ∧
              Q₀ = GKEK.Internal.Wells.phaseProductCube
                (GKEK.Phase.mk qa 0) rq rp ∧
              IsOpen Q₀ ∧ closure Vgeom ⊆ Q₀ ∧
              closure Q₀ ⊆ {x | GKEK.ham U x < b₁} ∧
              Δgeom = b₁ - sSup (GKEK.ham U '' Q₀) ∧ 0 < Δgeom ∧
              (∀ x ∈ Metric.closedBall (GKEK.Phase.mk qa 0) ρ,
                GKEK.ham U (GKEK.Phase.mk qa 0) ≤ GKEK.ham U x ∧
                  (GKEK.ham U x = GKEK.ham U (GKEK.Phase.mk qa 0) →
                    x = GKEK.Phase.mk qa 0)) ∧
              b₃ < sInf (GKEK.ham U '' Metric.sphere (GKEK.Phase.mk qa 0) ρ) ∧
              Disjoint (closure Vgeom) B') ∧
          ((∃ lam₀, GKEK.IsLevel U qa qb lam₀ ∧
              GKEK.IsTerminal U lam₀ qb B') →
            ∃ Vlev ∈ 𝓝 (GKEK.Phase.mk qa 0), IsOpen Vlev ∧ Vlev ⊆ B'ᶜ ∧
              closure V₀ ⊆ Vlev ∧
              ∃ Δlev : ℝ, 0 < Δlev ∧
              ∀ lam, GKEK.IsLevel U qa qb lam →
                ∀ (_hB : GKEK.IsTerminal U lam qb B'),
                ∀ z' n' : GKEK.Phase 1,
                ∀ E' : EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] GKEK.Phase 1,
                ∀ P' : GKEK.Chart 1 ≃L[ℝ] GKEK.Phase 1,
                ∀ Hs' a' rs' : ℝ,
                ∀ IY : Set ℝ × Set (EuclideanSpace ℝ (Fin 1)),
                (hS : GKEK.DiffusiveSaddle hd U γ qa qb z' n' E' P' Hs' a' rs' IY) →
                ∀ c₀, 0 < c₀ → c₀ < Δlev / 4 →
                ∃ Clev ε₀ : ℝ, 0 < Clev ∧ 0 < ε₀ ∧
                  ∀ w : ℝ → ℝ → ℝ → GKEK.Phase 1 → ℝ,
                  (∀ ε > 0, ∀ k > 0,
                    GKEK.IsPenalizedSolution U γ ε B' k (w ε k)) →
                  ∀ ε, 0 < ε → ε < ε₀ →
                    let rawT : GKEK.Phase 1 → ℝ≥0∞ :=
                      fun x => GKEK.Raw.hitTime (w ε) x
                    let T : GKEK.Phase 1 → ℝ := fun x => (rawT x).toReal
                    rawT (GKEK.Phase.mk qa 0) < ⊤ ∧
                      0 < T (GKEK.Phase.mk qa 0) ∧ ContinuousOn T Vlev ∧
                      ∀ x ∈ Vlev,
                        rawT x < ⊤ ∧
                          |T x / T (GKEK.Phase.mk qa 0) - 1| ≤
                            Clev * Real.exp (-c₀ / ε)) := by
  classical
  let xa : GKEK.Phase 1 := GKEK.Phase.mk qa 0
  obtain ⟨Vq, hVq, hquadratic⟩ :=
    GKEK.ek_diffusive_quadratic_well 1 (by norm_num) hd U qa qb hU
      (Matrix.of fun _ _ => Qa) hQa B'
  obtain ⟨Vgeom, hVgeom, hVgeomOpen, hgeometry⟩ :=
    GKEK.Internal.Examples.Power.quarticV0Closure U qa qb hU Qa hQa B'
  refine ⟨Vq, hVq, ?_, Vgeom, ?_, ?_, ?_⟩
  · intro lam hlevel hB z' n' E' P' Hs' a' rs' IY hS hBdisj hBenergy
      A' hAsub hA hAdisj hAenergy w hw
    exact hquadratic lam hlevel hB γ hγ z' n' E' P' Hs' a' rs' IY hS
      hBdisj hBenergy A' hAsub hA hAdisj hAenergy w hw
  · exact hVgeom
  · exact hVgeomOpen
  · by_cases hadm : ∃ lam₀, GKEK.IsLevel U qa qb lam₀ ∧
        GKEK.IsTerminal U lam₀ qb B'
    · obtain ⟨ρ, b₁, b₂, b₃, rq, rp, Q₀, Vlev, Δlev, hprops⟩ :=
        GKEK.Internal.Assembly.corEKUniform (d := 1) (by norm_num) U qa qb hU B'
          hadm
      rcases hprops with ⟨_, _, _, _, _, _, _, _, _, hprops⟩
      rcases hprops with
        ⟨_, _, hVlevOpen, hxaVlev, _, hVlevAvoid, _, _, hΔlev, hleveling⟩
      have hVlevNhd : Vlev ∈ 𝓝 xa := hVlevOpen.mem_nhds hxaVlev
      have hNhood : Vq ∩ Vgeom ∩ Vlev ∈ 𝓝 xa :=
        Filter.inter_mem (Filter.inter_mem hVq hVgeom) hVlevNhd
      obtain ⟨N, hNmem, hNclosed, hNsubset⟩ :=
        exists_mem_nhds_isClosed_subset hNhood
      let V₀ : Set (GKEK.Phase 1) := interior N
      have hV₀open : IsOpen V₀ := isOpen_interior
      have hxaV₀ : xa ∈ V₀ := by
        change xa ∈ interior N
        exact mem_interior_iff_mem_nhds.mpr hNmem
      have hV₀mem : V₀ ∈ 𝓝 xa := hV₀open.mem_nhds hxaV₀
      have hclosureV₀ : closure V₀ ⊆ N := by
        change closure (interior N) ⊆ N
        exact closure_minimal interior_subset hNclosed
      have hclosureV₀subset : closure V₀ ⊆ Vq ∩ Vgeom ∩ Vlev :=
        fun _ hx => hNsubset (hclosureV₀ hx)
      have hleveling' :
          ∀ lam, GKEK.IsLevel U qa qb lam →
            ∀ (hB : GKEK.IsTerminal U lam qb B'),
            ∀ z' n' : GKEK.Phase 1,
            ∀ E' : EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] GKEK.Phase 1,
            ∀ P' : GKEK.Chart 1 ≃L[ℝ] GKEK.Phase 1,
            ∀ Hs' a' rs' : ℝ,
            ∀ IY : Set ℝ × Set (EuclideanSpace ℝ (Fin 1)),
            GKEK.DiffusiveSaddle hd U γ qa qb z' n' E' P' Hs' a' rs' IY →
            ∀ c₀, 0 < c₀ → c₀ < Δlev / 4 →
            ∃ Clev ε₀ : ℝ, 0 < Clev ∧ 0 < ε₀ ∧
              ∀ w : ℝ → ℝ → ℝ → GKEK.Phase 1 → ℝ,
              (∀ ε > 0, ∀ k > 0,
                GKEK.IsPenalizedSolution U γ ε B' k (w ε k)) →
              ∀ ε, 0 < ε → ε < ε₀ →
                let rawT : GKEK.Phase 1 → ℝ≥0∞ :=
                  fun x => GKEK.Raw.hitTime (w ε) x
                let T : GKEK.Phase 1 → ℝ := fun x => (rawT x).toReal
                rawT (GKEK.Phase.mk qa 0) < ⊤ ∧
                  0 < T (GKEK.Phase.mk qa 0) ∧ ContinuousOn T Vlev ∧
                  ∀ x ∈ Vlev,
                    rawT x < ⊤ ∧
                      |T x / T (GKEK.Phase.mk qa 0) - 1| ≤
                        Clev * Real.exp (-c₀ / ε) := by
        intro lam hlevel hB z' n' E' P' Hs' a' rs' IY hS c₀ hc₀ hc₀Δ
        have hcase :
            (∃ hdP : Module.finrank ℝ (GKEK.Pos 1) = (1 - 1) + 1,
              GKEK.CuspSaddle hdP U qa qb) ∨
            (∃ hdP : Module.finrank ℝ (GKEK.Pos 1) = (1 - 1) + 1,
              GKEK.Internal.Assembly.SeparableCuspSaddle hdP U qa qb) ∨
            ∃ hdΦ : Module.finrank ℝ (GKEK.Phase 1) = (2 * 1 - 1) + 1,
              ∃ z n : GKEK.Phase 1,
              ∃ E : EuclideanSpace ℝ (Fin (2 * 1 - 1)) →ₗᵢ[ℝ] GKEK.Phase 1,
              ∃ P : GKEK.Chart (2 * 1 - 1) ≃L[ℝ] GKEK.Phase 1,
              ∃ Hs a rs : ℝ, ∃ I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * 1 - 1))),
                GKEK.DiffusiveSaddle hdΦ U γ qa qb z n E P Hs a rs I :=
          Or.inr (Or.inr ⟨hd, z', n', E', P', Hs', a', rs', IY, hS⟩)
        exact hleveling γ hγ lam hlevel hB hcase c₀ hc₀ hc₀Δ
      refine ⟨V₀, hV₀mem, hV₀open, ?_⟩
      refine ⟨?_, ?_, ?_⟩
      · exact fun _ hx => (hclosureV₀subset hx).1
      · intro _
        exact hgeometry hadm
      · intro _
        refine ⟨Vlev, hVlevNhd, hVlevOpen, hVlevAvoid, ?_, Δlev,
          ?_, hleveling'⟩
        · exact fun _ hx => (hclosureV₀subset hx).2
        · exact hΔlev
    · have hNhood : Vq ∩ Vgeom ∈ 𝓝 xa := Filter.inter_mem hVq hVgeom
      obtain ⟨N, hNmem, hNclosed, hNsubset⟩ :=
        exists_mem_nhds_isClosed_subset hNhood
      let V₀ : Set (GKEK.Phase 1) := interior N
      have hV₀open : IsOpen V₀ := isOpen_interior
      have hxaV₀ : xa ∈ V₀ := by
        change xa ∈ interior N
        exact mem_interior_iff_mem_nhds.mpr hNmem
      have hV₀mem : V₀ ∈ 𝓝 xa := hV₀open.mem_nhds hxaV₀
      have hclosureV₀ : closure V₀ ⊆ N := by
        change closure (interior N) ⊆ N
        exact closure_minimal interior_subset hNclosed
      have hclosureV₀subset : closure V₀ ⊆ Vq ∩ Vgeom :=
        fun _ hx => hNsubset (hclosureV₀ hx)
      refine ⟨V₀, hV₀mem, hV₀open, ?_⟩
      refine ⟨hclosureV₀subset, ?_, ?_⟩
      · intro hadm'
        exact False.elim (hadm hadm')
      · intro hadm'
        exact False.elim (hadm hadm')

end GKEK.Internal.Examples.Power
