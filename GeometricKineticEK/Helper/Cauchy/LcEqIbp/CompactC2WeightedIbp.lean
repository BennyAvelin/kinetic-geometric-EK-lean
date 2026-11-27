/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcEqIbp.StationaryWeightedPairingsTendsto
public import GeometricKineticEK.Helper.Cauchy.LcEqIbp.SmoothWeightedAdjoint

import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation

/-!
# Weighted integration by parts for compactly supported C² tests
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set Topology
open scoped ContDiff

namespace GKEK.Internal.Cauchy

/-- A step in the proof of the localized weighted integration by parts. -/
theorem lionsCompactC2WeightedIbp {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (f χ : GKEK.Phase d → ℝ)
    (hf : GKEK.IsPhaseC2Test f) (hχ : GKEK.IsPhaseTest χ) :
    ∫ x, χ x * GKEK.generator U γ ε (fun z => f z.2) (0, x)
        ∂GKEK.gibbs U ε =
      ∫ x, f x * GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
        ∂GKEK.gibbs U ε := by
  obtain ⟨fSeq, K, hK, _hKU, hSeq, hlim⟩ :=
    hf.1.exists_contDiff_hasCompactSupport_tendstoUniformly_iteratedFDeriv
      hf.2 isOpen_univ (by simp)
  have hχC2 : GKEK.IsPhaseC2Test χ :=
    ⟨hχ.1.of_le (by norm_num), hχ.2⟩
  have hlimOn : ∀ k : ℕ, k ≤ 2 →
      TendstoUniformlyOn (fun n => iteratedFDeriv ℝ k (fSeq n))
        (iteratedFDeriv ℝ k f) atTop (tsupport χ) := by
    intro k hk
    have hk' : (k : ℕ∞) ≤ (2 : ℕ∞) := by exact_mod_cast hk
    exact (hlim k hk').tendstoUniformlyOn
  have hPairings := lionsStationaryWeightedPairings_tendsto
    U γ ε hγ hε hLip f χ hf.1 hχC2 fSeq
    (fun n => (hSeq n).1.of_le (by norm_num)) hlimOn
  have hApproxTest (n : ℕ) : GKEK.IsPhaseTest (fSeq n) := by
    refine ⟨(hSeq n).1, ?_⟩
    exact hK.of_isClosed_subset (isClosed_tsupport (fSeq n)) (hSeq n).2
  have hAdjoint (n : ℕ) :=
    lionsSmoothWeightedAdjoint U γ ε hγ hε hLip (fSeq n) χ
      (hApproxTest n) hχ
  have hleft : Tendsto
      (fun n => ∫ x, χ x * GKEK.generator U γ ε (fun z => fSeq n z.2) (0, x)
        ∂GKEK.gibbs U ε) atTop
      (𝓝 (∫ x, χ x * GKEK.generator U γ ε (fun z => f z.2) (0, x)
        ∂GKEK.gibbs U ε)) := hPairings.1
  have hright : Tendsto
      (fun n => ∫ x, fSeq n x * GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
        ∂GKEK.gibbs U ε) atTop
      (𝓝 (∫ x, f x * GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
        ∂GKEK.gibbs U ε)) := hPairings.2
  exact tendsto_nhds_unique
    (hleft.congr' (Filter.Eventually.of_forall hAdjoint)) hright

end GKEK.Internal.Cauchy

end
