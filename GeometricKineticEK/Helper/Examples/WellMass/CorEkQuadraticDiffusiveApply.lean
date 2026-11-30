/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import GeometricKineticEK.Frozen.Thm.ek_diffusive
public import GeometricKineticEK.Helper.Examples.WellMass.CorEkQuadraticNumerator

/-! # Quadratic-well numerator in the diffusive theorem -/

@[expose] public section

open Filter Topology Asymptotics
open scoped ENNReal

noncomputable section

namespace GKEK.Internal.Examples.WellMass

/-- The diffusive apply step in the proof of Corollary (cor:ek-quadratic): apply the diffusive base
theorem at a fixed radius shared with the quadratic numerator result. -/
theorem corEkQuadraticDiffusiveApply (d : ℕ) (hd0 : 0 < d)
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d) (hU : GKEK.Standing U qa qb)
    (Qa : Matrix (Fin d) (Fin d) ℝ) (hQa : GKEK.QuadMin U qa Qa)
    (B : Set (GKEK.Phase d)) :
    ∃ V₀ ∈ 𝓝 (GKEK.Phase.mk qa 0),
      ∀ lam : ℝ, GKEK.IsLevel U qa qb lam → GKEK.IsTerminal U lam qb B → ∀ γ > 0,
        ∀ (z n : GKEK.Phase d)
          (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
          (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (Hs a rs : ℝ)
          (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))),
          GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs IY →
          Disjoint B
            (closure ((fun c => z + P c) ''
              (WithLp.toLp 2 '' (IY.1 ×ˢ IY.2)))) →
          (∀ x ∈ B, GKEK.ham U x ≤ Hs - rs) →
          ∀ A ⊆ V₀, GKEK.IsTerminal U lam qa A →
            Disjoint A
              (closure ((fun c => z + P c) ''
                (WithLp.toLp 2 '' (IY.1 ×ˢ IY.2)))) →
            (∀ x ∈ A, GKEK.ham U x ≤ Hs - rs) →
            ∀ w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ,
              (∀ ε > 0, ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) →
              (∀ᶠ ε in 𝓝[>] (0 : ℝ),
                GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0) < ∞) ∧
              (∀ᶠ ε in 𝓝[>] (0 : ℝ),
                0 < GKEK.capDiff hd U P Hs a A B ε ∧
                  GKEK.capDiff hd U P Hs a A B ε < ∞) ∧
              (fun ε => (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0)).toReal) ~[
                𝓝[>] (0 : ℝ)]
                (fun ε => GKEK.quadNumer U qa Qa ε /
                  (GKEK.capDiff hd U P Hs a A B ε).toReal) := by
  obtain ⟨V₀, hV₀, hbase⟩ := GKEK.ek_diffusive d hd0 hd U qa qb hU B
  refine ⟨V₀, hV₀, ?_⟩
  intro lam hlevel hBterm γ hγ z n E P Hs a rs IY hsaddle hBdisj hBenergy A hAsub
    hAterm hAdisj hAenergy w hw
  obtain ⟨hfinite, hcap, hbaseRadius⟩ :=
    hbase lam hlevel hBterm γ hγ z n E P Hs a rs IY hsaddle hBdisj hBenergy A hAsub
      hAterm hAdisj hAenergy w hw
  refine ⟨hfinite, hcap, ?_⟩
  have hnumerator :=
    GKEK.Internal.Examples.WellMass.corEkQuadraticNumerator U hU.lip qa Qa hQa
  obtain ⟨r, hbaseAtRadius, hnumeratorAtRadius⟩ :=
    (hbaseRadius.and hnumerator).exists
  exact hbaseAtRadius.trans
    (hnumeratorAtRadius.div IsEquivalent.refl)

end GKEK.Internal.Examples.WellMass

end
