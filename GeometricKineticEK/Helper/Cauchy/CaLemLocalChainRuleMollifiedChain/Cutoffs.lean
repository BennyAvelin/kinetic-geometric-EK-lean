/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.PhaseInterior

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Cutoffs for the mollified local chain rule
-/

@[expose] public noncomputable section

open scoped ContDiff
open Filter Topology

namespace GKEK.Internal.Cauchy

/-- The mollified chain step in the proof of Lemma (ca:lem:local-chain-rule); compactly supported
smooth time and phase cutoffs exist around a compact space-time set. -/
theorem localChainMollifiedCutoffs {d : ℕ} (I : Set ℝ) (D : Set (Phase d))
    (hI : IsOpen I) (hD : IsOpen D) (K : Set (ℝ × Phase d)) (hK : IsCompact K)
    (hKI : Prod.fst '' K ⊆ I) (δ : {δ : ℝ // 0 < δ})
    (hδ : ∀ z ∈ K, Metric.closedBall z.2 δ.1 ⊆ D) :
    ∃ (α : ℝ → ℝ) (χ : Phase d → ℝ),
      ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ I ∧
        ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
          tsupport χ ⊆ phaseδInterior D δ.1 ∧
            (∀ z ∈ K, (∀ᶠ t in 𝓝 z.1, α t = 1) ∧ (∀ᶠ x in 𝓝 z.2, χ x = 1)) := by
  have hInterior := phaseδInterior_geometry D hD δ
  let Kt : Set ℝ := Prod.fst '' K
  have hKt : IsCompact Kt := hK.image continuous_fst
  obtain ⟨α, hαsmooth, _, hαone, hαcompact, hαsupport⟩ :=
    hKt.exists_contDiff_cutoff_eventuallyEq_one hI hKI
  let Kx : Set (Phase d) := Prod.snd '' K
  have hKx : IsCompact Kx := hK.image continuous_snd
  have hKxInterior : Kx ⊆ phaseδInterior D δ.1 := by
    rintro x ⟨z, hz, rfl⟩
    change Metric.closedBall z.2 δ.1 ⊆ D
    exact hδ z hz
  obtain ⟨χ, hχsmooth, _, hχone, hχcompact, hχsupport⟩ :=
    hKx.exists_contDiff_cutoff_eventuallyEq_one hInterior.1 hKxInterior
  refine ⟨α, χ, hαsmooth, hαcompact, hαsupport, hχsmooth, hχcompact, hχsupport, ?_⟩
  intro z hz
  constructor
  · exact hαone z.1 ⟨z, hz, rfl⟩
  · exact hχone z.2 ⟨z, hz, rfl⟩

end GKEK.Internal.Cauchy
