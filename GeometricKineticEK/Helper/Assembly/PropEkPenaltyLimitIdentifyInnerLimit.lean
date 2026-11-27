/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Helper.Assembly.EqEkTSelection
public import GeometricKineticEK.Helper.Assembly.PropEkPenaltyLimitTimeIntegralConvergence

/-! # Identification of the finite-time inner limit -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GKEK.Internal.Assembly

private instance instAssemblyIdentifyInnerAtTopNeBot :
    (atTop : Filter {k : ℝ // 0 < k}).NeBot := by
  have : Nonempty {k : ℝ // 0 < k} := ⟨⟨1, one_pos⟩⟩
  infer_instance

/-- Pointwise convergence of the finite-rate time integrals at an exterior point, obtained from
the locally uniform convergence on the compact singleton `{x}`. -/
private theorem identifyInner_pointwiseTendsto {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k))
    {T : ℝ} (hT : 0 < T) {x : GKEK.Phase d} (hx : x ∉ B) :
    Tendsto (fun k : {k : ℝ // 0 < k} => ∫ t in (0 : ℝ)..T, w ε k.1 t x) atTop
      (𝓝 (∫ t in (0 : ℝ)..T, ⨅ k : {k : ℝ // 0 < k}, w ε k.1 t x)) ∧
    0 ≤ ∫ t in (0 : ℝ)..T, ⨅ k : {k : ℝ // 0 < k}, w ε k.1 t x := by
  obtain ⟨-, hbounds, -, hloc, -⟩ := penaltyLimitTimeIntegralConvergence U qa qb hU γ ε hγ hε
    lam hlevel B hB w hw T hT
  refine ⟨?_, (hbounds x).1⟩
  rw [Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [hloc δ hδ {x} isCompact_singleton (by simpa using hx)] with k hk
  rw [Real.dist_eq]
  exact hk x rfl

/-- The identify inner limit step in the proof of Proposition (prop:ek-penalty-limit): for every
`T > 0` and every phase point `x` outside `B`, the time integral `u_T(x)` of the canonical pointwise
infimum `w_ε(t) = ⨅_k w_{k,ε}(t)` equals the real value of the inner infimum
`⨅_k ofReal (∫₀ᵀ w_{k,ε}(t,x) dt)` of the selected mean hitting time. -/
theorem penaltyLimitIdentifyInnerLimit {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) :
    ∀ T, 0 < T → ∀ x ∉ B,
      GKEK.Internal.Assembly.killedTimeIntegral
        (fun t y => ⨅ k : {k : ℝ // 0 < k}, w ε k.1 t y) T x =
      (⨅ k : {k : ℝ // 0 < k}, ENNReal.ofReal (∫ t in (0 : ℝ)..T, w ε k.1 t x)).toReal := by
  intro T hT x hx
  obtain ⟨hlim, hnonneg⟩ := identifyInner_pointwiseTendsto U qa qb hU γ ε hγ hε lam hlevel B hB
    w hw hT hx
  have hord := (tSelectionOrderedLimits U qa qb hU γ ε hγ hε lam hlevel B hB (w ε) hw).2.2.1
    ⟨T, hT.le⟩ x
  obtain ⟨-, -, hinner⟩ := hord
  have hofReal : Tendsto (fun k : {k : ℝ // 0 < k} =>
      ENNReal.ofReal (∫ t in (0 : ℝ)..T, w ε k.1 t x)) atTop
      (𝓝 (ENNReal.ofReal (∫ t in (0 : ℝ)..T, ⨅ k : {k : ℝ // 0 < k}, w ε k.1 t x))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp hlim
  have heq : (⨅ k : {k : ℝ // 0 < k}, ENNReal.ofReal (∫ t in (0 : ℝ)..T, w ε k.1 t x)) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..T, ⨅ k : {k : ℝ // 0 < k}, w ε k.1 t x) :=
    tendsto_nhds_unique hinner hofReal
  change (∫ t in (0 : ℝ)..T, ⨅ k : {k : ℝ // 0 < k}, w ε k.1 t x) =
    (⨅ k : {k : ℝ // 0 < k}, ENNReal.ofReal (∫ t in (0 : ℝ)..T, w ε k.1 t x)).toReal
  rw [heq, ENNReal.toReal_ofReal hnonneg]

end GKEK.Internal.Assembly

end
