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
public import GeometricKineticEK.Frozen.Defs.ham
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.IsPenalizedSolution
public import GeometricKineticEK.Frozen.Defs.hitTime
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.capDiff
public import GeometricKineticEK.Frozen.Defs.quadNumer
public import GeometricKineticEK.Frozen.Defs.QuadMin
public import GeometricKineticEK.Frozen.Defs.DiffChart
public import GeometricKineticEK.Frozen.Defs.DiffusiveSaddle
public import GeometricKineticEK.Frozen.Defs.DiffPlacement
public import GeometricKineticEK.Frozen.Defs.qsNormal
public import GeometricKineticEK.Frozen.Defs.qsDiff
public import GeometricKineticEK.Helper.Wells.Defs
import GeometricKineticEK.Frozen.Thm.Provider.ek_diffusive_quadratic_well
import GeometricKineticEK.Helper.Assembly.EncV0LevelIndependence
import GeometricKineticEK.Helper.Assembly.CorEkUniform

/-! # Common neighborhood for the quadratic saddle callbacks -/

@[expose] public section

open Filter Topology Set Asymptotics GKEK
open scoped ENNReal NNReal Laplacian
open GKEK.Raw
open scoped Matrix

set_option linter.style.longLine false

namespace GKEK.Internal.Examples.Quadratic

/-- The common neighborhood step in the proof of Proposition (prop:ek-quadratic) and frozen. -/
theorem propEkQuadraticCommonNeighborhood {d : ℕ} (hd0 : 0 < d) (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1) (U : GKEK.Pos d → ℝ) (qa qb qs : GKEK.Pos d) (hStanding : GKEK.Standing U qa qb) (Qa : Matrix (Fin d) (Fin d) ℝ) (hQa : GKEK.QuadMin U qa Qa) (B : Set (GKEK.Phase d)) (γ : ℝ) (hγ : 0 < γ) (lam1 : ℝ) (e : GKEK.Pos d) (Hs : ℝ) (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (_hChart : GKEK.DiffChart γ (GKEK.qsNormal γ lam1 e) E P (GKEK.qsDiff γ lam1)) : ∃ V₀ ∈ 𝓝 (GKEK.Phase.mk qa 0), IsOpen V₀ ∧ ((¬ (∃ lam, GKEK.IsLevel U qa qb lam ∧ GKEK.IsTerminal U lam qb B)) ∨ (V₀ ⊆ Bᶜ ∧ ∃ Vquad Vlev : Set (GKEK.Phase d), Vquad ∈ 𝓝 (GKEK.Phase.mk qa 0) ∧ IsOpen Vquad ∧ V₀ ⊆ Vquad ∧ V₀ ⊆ Vlev ∧ ∃ ρ b₁ b₂ b₃ rq rp : ℝ, ∃ Q₀ : Set (GKEK.Phase d), ∃ Δ₀ : ℝ, IsClosed B ∧ GKEK.Phase.mk qa 0 ∉ B ∧ 0 < ρ ∧ Disjoint (Metric.closedBall (GKEK.Phase.mk qa 0) ρ) B ∧ (∀ x ∈ Metric.closedBall (GKEK.Phase.mk qa 0) ρ, GKEK.ham U (GKEK.Phase.mk qa 0) ≤ GKEK.ham U x ∧ (GKEK.ham U x = GKEK.ham U (GKEK.Phase.mk qa 0) → x = GKEK.Phase.mk qa 0)) ∧ GKEK.ham U (GKEK.Phase.mk qa 0) < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧ b₃ < sInf (GKEK.ham U '' Metric.sphere (GKEK.Phase.mk qa 0) ρ) ∧ 0 < rq ∧ 0 < rp ∧ Q₀ = GKEK.Internal.Wells.phaseProductCube (GKEK.Phase.mk qa 0) rq rp ∧ IsOpen Q₀ ∧ IsOpen Vlev ∧ GKEK.Phase.mk qa 0 ∈ Vlev ∧ closure Vlev ⊆ Q₀ ∧ Vlev ⊆ Bᶜ ∧ closure Q₀ ⊆ {x | GKEK.ham U x < b₁} ∧ Δ₀ = b₁ - sSup (GKEK.ham U '' Q₀) ∧ 0 < Δ₀ ∧ (∀ lam : ℝ, GKEK.IsLevel U qa qb lam → GKEK.IsTerminal U lam qb B → ∀ rs : ℝ, ∀ I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))), GKEK.DiffusiveSaddle hd U γ qa qb (GKEK.Phase.mk qs 0) (GKEK.qsNormal γ lam1 e) E P Hs (GKEK.qsDiff γ lam1) rs I → GKEK.DiffPlacement U (GKEK.Phase.mk qs 0) P Hs rs I B → ∀ A : Set (GKEK.Phase d), A ⊆ V₀ → GKEK.IsTerminal U lam qa A → GKEK.DiffPlacement U (GKEK.Phase.mk qs 0) P Hs rs I A → ∀ w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ, (∀ ε > 0, ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) → (∀ᶠ ε in 𝓝[>] (0 : ℝ), GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0) < ⊤) ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < GKEK.capDiff hd U P Hs (GKEK.qsDiff γ lam1) A B ε ∧ GKEK.capDiff hd U P Hs (GKEK.qsDiff γ lam1) A B ε < ⊤) ∧ (fun ε => (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)] (fun ε => GKEK.quadNumer U qa Qa ε / (GKEK.capDiff hd U P Hs (GKEK.qsDiff γ lam1) A B ε).toReal)) ∧ (∀ lam : ℝ, GKEK.IsLevel U qa qb lam → GKEK.IsTerminal U lam qb B → ∀ rs : ℝ, ∀ I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))), GKEK.DiffusiveSaddle hd U γ qa qb (GKEK.Phase.mk qs 0) (GKEK.qsNormal γ lam1 e) E P Hs (GKEK.qsDiff γ lam1) rs I → ∀ c, 0 < c → c < Δ₀ / 4 → ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ, (∀ ε > 0, ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) → ∀ ε, 0 < ε → ε < ε₀ → let rawT : GKEK.Phase d → ℝ≥0∞ := fun x => GKEK.Raw.hitTime (w ε) x; let T : GKEK.Phase d → ℝ := fun x => (rawT x).toReal; rawT (GKEK.Phase.mk qa 0) < ⊤ ∧ 0 < T (GKEK.Phase.mk qa 0) ∧ ContinuousOn T V₀ ∧ ∀ x ∈ V₀, rawT x < ⊤ ∧ |T x / T (GKEK.Phase.mk qa 0) - 1| ≤ C * Real.exp (-c / ε)))) := by
  classical
  let xa : GKEK.Phase d := GKEK.Phase.mk qa 0
  let z : GKEK.Phase d := GKEK.Phase.mk qs 0
  have hIndependent :=
    GKEK.Internal.Assembly.v0LevelIndependence U qa qb hStanding B
  by_cases hAdmissible : ∃ lam, GKEK.IsLevel U qa qb lam ∧ GKEK.IsTerminal U lam qb B
  · rcases hIndependent with hNoLevel | hIndependentGeometry
    · exact False.elim (hNoLevel hAdmissible)
    · have hClosedNotB : IsClosed B ∧ xa ∉ B := by
        rcases hIndependentGeometry with
          ⟨ρI, b₁I, b₂I, b₃I, rqI, rpI, ΔI, QI, VI, hGeometryI⟩
        exact ⟨hGeometryI.1, hGeometryI.2.1⟩
      obtain ⟨Wquad, hWquad, hQuadratic⟩ :=
        GKEK.Internal.ek_diffusive_quadratic_well d hd0 hd U qa qb hStanding Qa hQa B
      let Vquad : Set (GKEK.Phase d) := interior Wquad
      have hVquadOpen : IsOpen Vquad := isOpen_interior
      have hxaVquad : xa ∈ Vquad := mem_interior_iff_mem_nhds.mpr hWquad
      have hVquad : Vquad ∈ 𝓝 xa := IsOpen.mem_nhds hVquadOpen hxaVquad
      have hVquadRaw : Vquad ⊆ Wquad := interior_subset
      obtain ⟨ρ, b₁, b₂, b₃, rq, rp, Q₀, Vlev, Δ₀, hUniformData⟩ :=
        GKEK.Internal.Assembly.corEKUniform hd0 U qa qb hStanding B hAdmissible
      rcases hUniformData with ⟨hρ, hrest⟩
      rcases hrest with ⟨hdisj, hrest⟩
      rcases hrest with ⟨hmin, hrest⟩
      rcases hrest with ⟨hcenterLess, hrest⟩
      rcases hrest with ⟨hb₁₂, hrest⟩
      rcases hrest with ⟨hb₂₃, hrest⟩
      rcases hrest with ⟨hb₃sphere, hrest⟩
      rcases hrest with ⟨hrq, hrest⟩
      rcases hrest with ⟨hrp, hrest⟩
      rcases hrest with ⟨hQeq, hrest⟩
      rcases hrest with ⟨hQopen, hrest⟩
      rcases hrest with ⟨hVlevOpen, hrest⟩
      rcases hrest with ⟨hxaVlev, hrest⟩
      rcases hrest with ⟨hVlevClosure, hrest⟩
      rcases hrest with ⟨hVlevAvoid, hrest⟩
      rcases hrest with ⟨hQclosure, hrest⟩
      rcases hrest with ⟨hΔeq, hrest⟩
      rcases hrest with ⟨hΔpos, hLevelCallback⟩
      let V₀ : Set (GKEK.Phase d) := Vquad ∩ Vlev
      have hV₀Open : IsOpen V₀ := hVquadOpen.inter hVlevOpen
      have hxaV₀ : xa ∈ V₀ := ⟨hxaVquad, hxaVlev⟩
      have hV₀ : V₀ ∈ 𝓝 xa := IsOpen.mem_nhds hV₀Open hxaV₀
      have hV₀quad : V₀ ⊆ Vquad := Set.inter_subset_left
      have hV₀lev : V₀ ⊆ Vlev := Set.inter_subset_right
      have hV₀avoid : V₀ ⊆ Bᶜ := hV₀lev.trans hVlevAvoid
      refine ⟨V₀, hV₀, hV₀Open, Or.inr ?_⟩
      refine ⟨hV₀avoid, Vquad, Vlev, hVquad, hVquadOpen, hV₀quad, hV₀lev,
        ρ, b₁, b₂, b₃, rq, rp, Q₀, Δ₀, ?_⟩
      refine ⟨hClosedNotB.1, hClosedNotB.2, hρ, hdisj, hmin, hcenterLess,
        hb₁₂, hb₂₃, hb₃sphere, hrq, hrp, hQeq, hQopen, hVlevOpen, hxaVlev,
        hVlevClosure, hVlevAvoid, hQclosure, hΔeq, hΔpos, ?_, ?_⟩
      · intro lam hLevel hB rs I hSaddle hBPlacement A hAsub hA hAPlacement w hw
        have hBdata :
            Disjoint B (closure ((fun c => z + P c) ''
              (WithLp.toLp 2 '' (I.1 ×ˢ I.2)))) ∧
              (∀ x ∈ B, GKEK.ham U x ≤ Hs - rs) := by
          simpa only [GKEK.DiffPlacement, GKEK.bridge, xa] using hBPlacement
        have hAdata :
            Disjoint A (closure ((fun c => z + P c) ''
              (WithLp.toLp 2 '' (I.1 ×ˢ I.2)))) ∧
              (∀ x ∈ A, GKEK.ham U x ≤ Hs - rs) := by
          simpa only [GKEK.DiffPlacement, GKEK.bridge, xa] using hAPlacement
        rcases hQuadratic lam hLevel hB γ hγ z (GKEK.qsNormal γ lam1 e)
          E P Hs (GKEK.qsDiff γ lam1) rs I hSaddle hBdata.1 hBdata.2
          A (hAsub.trans (hV₀quad.trans hVquadRaw)) hA hAdata.1 hAdata.2 w hw with
          ⟨hFinite, hCapacity, hTime, _hDrift⟩
        exact ⟨hFinite, hCapacity, hTime⟩
      · intro lam hLevel hB rs I hSaddle c hc hcdelta
        have hcase :
            (∃ hdP : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1,
              GKEK.CuspSaddle hdP U qa qb) ∨
            (∃ hdP : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1,
              GKEK.Internal.Assembly.SeparableCuspSaddle hdP U qa qb) ∨
            ∃ hdΦ : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1,
              ∃ z n : GKEK.Phase d,
              ∃ E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d,
              ∃ P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d,
              ∃ Hs a rs : ℝ, ∃ I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))),
                GKEK.DiffusiveSaddle hdΦ U γ qa qb z n E P Hs a rs I := by
          exact Or.inr (Or.inr ⟨hd, z, GKEK.qsNormal γ lam1 e, E, P,
            Hs, GKEK.qsDiff γ lam1, rs, I, hSaddle⟩)
        obtain ⟨C, ε₀, hC, hε₀, hBound⟩ :=
          hLevelCallback γ hγ lam hLevel hB hcase c hc hcdelta
        refine ⟨C, ε₀, hC, hε₀, ?_⟩
        intro w hw ε hε hεsmall
        obtain ⟨hCenterFinite, hCenterPositive, hContinuous, hPointwise⟩ :=
          hBound w hw ε hε hεsmall
        refine ⟨hCenterFinite, hCenterPositive, hContinuous.mono hV₀lev, ?_⟩
        intro x hx
        exact hPointwise x (hV₀lev hx)
  · let V₀ : Set (GKEK.Phase d) := Metric.ball xa 1
    refine ⟨V₀, Metric.ball_mem_nhds xa (by norm_num), Metric.isOpen_ball,
      Or.inl hAdmissible⟩

end GKEK.Internal.Examples.Quadratic

end
