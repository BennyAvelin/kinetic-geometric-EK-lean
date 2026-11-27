/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Continuity from prefix identities
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace GKEK.Internal.Cauchy

/-- A step in the proof of equation (ca:eq:kinetic-local-chain-rule) (manuscript): eventual a.e.
prefix identities pass to the closed strip and imply continuity of the limiting energy. -/
theorem kineticLocalChainRuleContinuityFromPrefixes
    (T : ℝ) (hT : 0 < T) (Eₙ Pₙ : ℕ → ℝ → ℝ) (E P : ℝ → ℝ) (c : ℕ → ℝ)
    (hEₙ : ∀ᶠ n in atTop, ContinuousOn (Eₙ n) (Icc 0 T))
    (hPₙ : ∀ᶠ n in atTop, ContinuousOn (Pₙ n) (Icc 0 T))
    (hP : ContinuousOn P (Icc 0 T))
    (hId : ∀ᶠ n in atTop,
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), Eₙ n t = c n + Pₙ n t)
    (hE : ∀ t ∈ Icc 0 T, Tendsto (fun n => Eₙ n t) atTop (𝓝 (E t)))
    (hLim : ∀ t ∈ Icc 0 T, Tendsto (fun n => Pₙ n t) atTop (𝓝 (P t))) :
    ContinuousOn E (Icc 0 T) := by
  have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hprefix : ∀ᶠ n in atTop,
      ∀ t ∈ Icc 0 T, Eₙ n t - Eₙ n 0 = Pₙ n t - Pₙ n 0 := by
    filter_upwards [hEₙ, hPₙ, hId] with n hnE hnP hnId
    have hnIdIcc : Eₙ n =ᵐ[volume.restrict (Icc 0 T)]
        (fun t => c n + Pₙ n t) := by
      rw [← MeasureTheory.restrict_Ioo_eq_restrict_Icc]
      exact hnId
    have hsum : ContinuousOn (fun t : ℝ => c n + Pₙ n t) (Icc 0 T) :=
      continuousOn_const.add hnP
    have hEqOn := Measure.eqOn_Icc_of_ae_eq volume (ne_of_lt hT) hnIdIcc hnE hsum
    intro t ht
    rw [hEqOn ht, hEqOn hzero]
    ring
  have hformula : ∀ t ∈ Icc 0 T, E t = E 0 + P t - P 0 := by
    intro t ht
    have hEsub : Tendsto (fun n => Eₙ n t - Eₙ n 0) atTop
        (𝓝 (E t - E 0)) := (hE t ht).sub (hE 0 hzero)
    have hPsub : Tendsto (fun n => Pₙ n t - Pₙ n 0) atTop
        (𝓝 (P t - P 0)) := (hLim t ht).sub (hLim 0 hzero)
    have hseqEq : (fun n => Eₙ n t - Eₙ n 0) =ᶠ[atTop]
        (fun n => Pₙ n t - Pₙ n 0) := by
      filter_upwards [hprefix] with n hn
      exact hn t ht
    have hlimits := tendsto_nhds_unique (hEsub.congr' hseqEq) hPsub
    linarith
  have hcont : ContinuousOn (fun t : ℝ => E 0 + P t - P 0) (Icc 0 T) :=
    (continuousOn_const.add hP).sub continuousOn_const
  exact hcont.congr (fun t ht => hformula t ht)

end GKEK.Internal.Cauchy
