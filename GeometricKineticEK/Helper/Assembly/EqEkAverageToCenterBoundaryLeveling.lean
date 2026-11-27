/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.hitTime

/-! # Boundary restriction of the relative leveling estimate

The boundary leveling step in the proof of equation (eq:ek-average-to-center). -/

@[expose] public section

open Set Topology

namespace GKEK.Internal.Assembly

private theorem averageToCenterBoundaryLeveling_terminalClosed {d : ℕ}
    (U : GKEK.Pos d → ℝ) (lam : ℝ) (qa : GKEK.Pos d) (A : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) : IsClosed A := by
  obtain ⟨θ, r, hθ, hr, hAeq⟩ := hA.1
  rw [hAeq, GKEK.tiltedEllipsoid]
  apply isClosed_le
  · have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
      change Continuous
        (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => (WithLp.ofLp x).1)
      exact continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)
    have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
      change Continuous
        (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => (WithLp.ofLp x).2)
      exact continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)
    have hq' : Continuous (fun x : GKEK.Phase d => x.q - qa) :=
      hq.sub continuous_const
    have hp' : Continuous (fun x : GKEK.Phase d => x.p + θ • (x.q - qa)) :=
      hp.add (hq'.const_smul θ)
    exact ((continuous_norm.comp hq').pow 2).add ((continuous_norm.comp hp').pow 2)
  · exact continuous_const

set_option linter.unusedVariables false in
/-- The boundary leveling step in the proof of equation (eq:ek-average-to-center): restrict the
relative hitting-time estimate and its finite-time identification from `V₀` to `frontier A`. -/
theorem averageToCenterBoundaryLeveling {d : ℕ} (U : GKEK.Pos d → ℝ)
    (qa : GKEK.Pos d) (lam : ℝ) (A V₀ : Set (GKEK.Phase d)) (Δ₀ c₀ C ε₀ : ℝ)
    (hA : GKEK.IsTerminal U lam qa A) (hAV : A ⊆ V₀) (hc₀ : 0 < c₀)
    (hcΔ : c₀ < Δ₀ / 4) (hC : 0 < C) (hε₀ : 0 < ε₀)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ) (T : ℝ → GKEK.Phase d → ℝ)
    (hTcont : ∀ ε, 0 < ε → ε < ε₀ → ContinuousOn (T ε) V₀)
    (hTident : ∀ ε, 0 < ε → ε < ε₀ → ∀ x ∈ V₀,
      GKEK.Raw.hitTime (w ε) x < ⊤ ∧
        T ε x = (GKEK.Raw.hitTime (w ε) x).toReal)
    (hTcenter : ∀ ε, 0 < ε → ε < ε₀ → 0 < T ε (GKEK.Phase.mk qa 0))
    (hlevel : ∀ ε, 0 < ε → ε < ε₀ → ∀ x ∈ V₀,
      |T ε x / T ε (GKEK.Phase.mk qa 0) - 1| ≤ C * Real.exp (-c₀ / ε)) :
    ∀ ε, 0 < ε → ε < ε₀ → ∀ x ∈ frontier A,
      GKEK.Raw.hitTime (w ε) x < ⊤ ∧
        T ε x = (GKEK.Raw.hitTime (w ε) x).toReal ∧
          |T ε x / T ε (GKEK.Phase.mk qa 0) - 1| ≤ C * Real.exp (-c₀ / ε) := by
  have hAclosed := averageToCenterBoundaryLeveling_terminalClosed U lam qa A hA
  intro ε hε hεlt x hxfrontier
  have hxA : x ∈ A := by
    have hxclosure : x ∈ closure A := frontier_subset_closure hxfrontier
    simpa [hAclosed.closure_eq] using hxclosure
  have hxV : x ∈ V₀ := hAV hxA
  have hident := hTident ε hε hεlt x hxV
  exact ⟨hident.1, hident.2, hlevel ε hε hεlt x hxV⟩

end GKEK.Internal.Assembly

end
