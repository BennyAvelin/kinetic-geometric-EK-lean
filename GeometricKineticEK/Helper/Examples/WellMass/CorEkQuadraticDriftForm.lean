/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.QuadMin
public import GeometricKineticEK.Frozen.Defs.quadNumer
public import GeometricKineticEK.Helper.Assembly.EncTerminalDisjointness
public import GeometricKineticEK.Helper.Examples.WellMass.CorEkQuadraticDriftData
public import GeometricKineticEK.Helper.Wells.EqGeometricCapacity

/-! # Real-valued drift form of the quadratic-well law -/

@[expose] public section

open Filter Set Topology Asymptotics

set_option linter.style.longLine false

namespace GKEK.Internal.Examples.WellMass

/-- The drift form step in the proof of Corollary (cor:ek-quadratic): the two real-valued right-hand
sides agree eventually, so their asymptotic statements are equivalent. -/
theorem corEkQuadraticDriftForm {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d) (hU : GKEK.Standing U qa qb)
    (Qa : Matrix (Fin d) (Fin d) ℝ) (hQa : GKEK.QuadMin U qa Qa)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam) (γ : ℝ) (hγ : 0 < γ)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (Hs a rs : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs IY)
    (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (hBchart : Disjoint B
      (closure ((fun c => z + P c) '' (WithLp.toLp 2 '' (IY.1 ×ˢ IY.2)))))
    (hBenergy : ∀ x ∈ B, GKEK.ham U x ≤ Hs - rs)
    (hAchart : Disjoint A
      (closure ((fun c => z + P c) '' (WithLp.toLp 2 '' (IY.1 ×ˢ IY.2)))))
    (hAenergy : ∀ x ∈ A, GKEK.ham U x ≤ Hs - rs) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ),
      GKEK.quadNumer U qa Qa ε / (GKEK.capDiff hd U P Hs a A B ε).toReal =
        GKEK.quadNumer U qa Qa ε *
          (GKEK.Raw.distP U
            (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε).toReal /
          (ε * a * Real.exp (Hs / ε) * (GKEK.cutP hd U P A B ε).toReal)) ∧
      ∀ f : ℝ → ℝ,
        (fun ε => f ε) ~[𝓝[>] (0 : ℝ)]
          (fun ε => GKEK.quadNumer U qa Qa ε /
            (GKEK.capDiff hd U P Hs a A B ε).toReal) ↔
        (fun ε => f ε) ~[𝓝[>] (0 : ℝ)]
          (fun ε => GKEK.quadNumer U qa Qa ε *
            (GKEK.Raw.distP U
              (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε).toReal /
            (ε * a * Real.exp (Hs / ε) * (GKEK.cutP hd U P A B ε).toReal)) := by
  have _hQa := hQa
  have hAB : Disjoint A B :=
    ((GKEK.Internal.Assembly.terminalDisjointness U qa qb hU lam hlevel B hB).2.2.2 A hA).2.1
  have hData := GKEK.Internal.Examples.WellMass.corEkQuadraticDriftData
    hd U qa qb hU lam hlevel γ hγ z n E P Hs a rs IY hS A B hA hB
    hBchart hBenergy hAchart hAenergy
  have hCoefficient : a = γ * ‖n.p‖ ^ 2 := hS.chart.2.2.2.1
  have hHs : Hs = GKEK.ham U z := by
    rcases hS.profiles with ⟨r₀, g, G, ω, hprofiles⟩
    rcases hprofiles with ⟨_, _, _, _, hprofiles⟩
    rcases hprofiles with ⟨_, _, _, _, hprofiles⟩
    rcases hprofiles with ⟨_, hHs, _⟩
    exact hHs
  have hChart : ∀ s y,
      P (WithLp.toLp 2 (s, y)) =
        s • ((γ * ‖n.p‖ ^ 2)⁻¹ • GKEK.Mγ γ n) + E y := by
    simpa only [← hCoefficient] using hS.chart.2.2.2.2
  have hEquality : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      GKEK.quadNumer U qa Qa ε / (GKEK.capDiff hd U P Hs a A B ε).toReal =
        GKEK.quadNumer U qa Qa ε *
          (GKEK.Raw.distP U
            (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε).toReal /
          (ε * a * Real.exp (Hs / ε) * (GKEK.cutP hd U P A B ε).toReal) := by
    filter_upwards [hData, self_mem_nhdsWithin] with ε hεdata hε
    rcases hεdata with ⟨hdist, hdistFinite, hcut, hcutFinite⟩
    have hCapacity := GKEK.Internal.Wells.geometric_capacity_source
      hd U qa qb hU γ hγ z n E P Hs hS.chart.1 hS.chart.2.1 hS.chart.2.2.1 hHs hChart
      lam ε hε A B hA hB hAB
    have hCapacityFormula : GKEK.capDiff hd U P Hs a A B ε =
        ENNReal.ofReal (ε * a * Real.exp (Hs / ε)) *
          GKEK.cutP hd U P A B ε /
            GKEK.Raw.distP U
              (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε := by
      simpa only [← hCoefficient] using hCapacity.2.2.2.2
    have ha : 0 < a := by
      rw [hCoefficient]
      exact mul_pos hγ (sq_pos_of_pos (norm_pos_iff.mpr hS.chart.2.1))
    have hScale : 0 < ε * a * Real.exp (Hs / ε) :=
      mul_pos (mul_pos hε ha) (Real.exp_pos _)
    have hDistReal : 0 <
        (GKEK.Raw.distP U
          (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε).toReal :=
      ENNReal.toReal_pos hdist.ne' (ne_top_of_lt hdistFinite)
    have hCutReal : 0 < (GKEK.cutP hd U P A B ε).toReal :=
      ENNReal.toReal_pos hcut.ne' (ne_top_of_lt hcutFinite)
    have hCapacityReal : (GKEK.capDiff hd U P Hs a A B ε).toReal =
        (ε * a * Real.exp (Hs / ε)) * (GKEK.cutP hd U P A B ε).toReal /
          (GKEK.Raw.distP U
            (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε).toReal := by
      rw [hCapacityFormula, ENNReal.toReal_div, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hScale.le]
    rw [hCapacityReal]
    field_simp [hScale.ne', hDistReal.ne', hCutReal.ne']
  refine ⟨hEquality, ?_⟩
  intro f
  constructor
  · intro hf
    exact hf.trans_eventuallyEq hEquality
  · intro hf
    exact hf.trans_eventuallyEq (hEquality.mono fun _ h => h.symm)

end GKEK.Internal.Examples.WellMass

end
