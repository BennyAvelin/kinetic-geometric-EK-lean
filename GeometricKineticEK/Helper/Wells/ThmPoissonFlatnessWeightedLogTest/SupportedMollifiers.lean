/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
public import TauCeti.Analysis.Calculus.BumpFunction.Convolution

/-! # Compactly supported smooth approximations for the Poisson log test -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open ContinuousLinearMap
open scoped ContDiff Convolution Pointwise

set_option linter.style.haveILetI false

namespace GKEK.Internal.Wells

/-- The weighted log test step in the proof of Theorem (thm:poisson-flatness); (mollification of
compactly supported tests in the weighted logarithmic identity). -/
theorem exists_supported_poisson_mollifiers {d : ℕ}
    (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (f : GKEK.Phase d → ℝ) (hf : Continuous f) (hfcompact : HasCompactSupport f)
    (hfD : tsupport f ⊆ D) :
    ∃ K : Set (GKEK.Phase d), IsCompact K ∧ tsupport f ⊆ K ∧ K ⊆ D ∧
      ∃ b : ℕ → ContDiffBump (0 : GKEK.Phase d),
        Tendsto (fun n => (b n).rOut) atTop (𝓝 0) ∧
        ∀ n, let φ := (b n).normed volume ⋆[lsmul ℝ ℝ, volume] f;
          GKEK.IsPhaseTest φ ∧ tsupport φ ⊆ K := by
  have hScompact : IsCompact (tsupport f) := hfcompact
  obtain ⟨rD, hrD, hrDsubset⟩ :=
    hScompact.exists_cthickening_subset_open hD hfD
  obtain ⟨rC, hrC, hrCcompact⟩ := hScompact.exists_isCompact_cthickening
  let r := min rD rC
  have hr : 0 < r := lt_min hrD hrC
  let K := Metric.cthickening r (tsupport f)
  have hKcompact : IsCompact K := by
    exact hrCcompact.of_isClosed_subset Metric.isClosed_cthickening
      (Metric.cthickening_mono (min_le_right rD rC) (tsupport f))
  have hSK : tsupport f ⊆ K := Metric.self_subset_cthickening (tsupport f)
  have hKD : K ⊆ D :=
    (Metric.cthickening_mono (min_le_left rD rC) (tsupport f)).trans hrDsubset
  let b : ℕ → ContDiffBump (0 : GKEK.Phase d) := fun n =>
    ContDiffBump.shrinking (c := (0 : GKEK.Phase d)) hr n
  have hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := by
    simpa [b] using
      (ContDiffBump.tendsto_rOut_shrinking (c := (0 : GKEK.Phase d)) hr)
  refine ⟨K, hKcompact, hSK, hKD, b, hb, ?_⟩
  intro n
  let φ := (b n).normed volume ⋆[lsmul ℝ ℝ, volume] f
  letI instWellsSupportedMollifiersVolumeNeg :
      (volume : Measure (GKEK.Phase d)).IsNegInvariant := by
    refine ⟨?_⟩
    change Measure.map Neg.neg (volume : Measure (GKEK.Phase d)) = volume
    exact (LinearIsometryEquiv.measurePreserving (LinearIsometryEquiv.neg ℝ)).map_eq
  have hφsmooth : ContDiff ℝ ∞ φ := by
    exact (b n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (b n).contDiff_normed
      hf.locallyIntegrable
  have hφsupport : tsupport φ ⊆ K := by
    have hsum : tsupport φ ⊆
        Metric.closedBall (0 : GKEK.Phase d) (b n).rOut + tsupport f := by
      exact ContDiffBump.tsupport_normed_convolution_subset
        (μ := volume) (g := f) (b n)
    intro x hx
    rcases Set.mem_add.mp (hsum hx) with ⟨y, hy, z, hz, hyz⟩
    have hyNorm : ‖y‖ ≤ (b n).rOut := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hradius : (b n).rOut ≤ r := by
      dsimp [b]
      rw [ContDiffBump.rOut_shrinking]
      have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by
        exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
      exact div_le_self hr.le hn
    have hdist : dist x z ≤ r := by
      rw [dist_eq_norm]
      have hcancel : x - z = y := by
        calc
          x - z = (y + z) - z := congrArg (fun a : GKEK.Phase d => a - z) hyz.symm
          _ = y := add_sub_cancel_right y z
      calc
        ‖x - z‖ = ‖y‖ := congrArg norm hcancel
        _ ≤ (b n).rOut := hyNorm
        _ ≤ r := hradius
    exact Metric.mem_cthickening_of_dist_le x z r (tsupport f) hz hdist
  have hφcompact : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact hKcompact
      (subset_tsupport φ |>.trans hφsupport)
  change GKEK.IsPhaseTest φ ∧ tsupport φ ⊆ K
  exact ⟨⟨hφsmooth, hφcompact⟩, hφsupport⟩

end GKEK.Internal.Wells
