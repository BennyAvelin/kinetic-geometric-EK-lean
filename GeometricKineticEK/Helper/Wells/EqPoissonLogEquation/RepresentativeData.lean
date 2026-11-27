/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.WeakSolutions

/-! # Transfer of local Poisson solution data to a continuous representative -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace GKEK.Internal.Wells

/-- **A step in the proof of equation (eq:poisson-log-equation).** An almost-everywhere equal
continuous representative retains the local Poisson weak solution data and is locally essentially
bounded. -/
theorem poisson_log_representative_data {d : ℕ}
    (U : GKEK.Pos d → ℝ) (_hU_lip : LocallyLipschitz U)
    (γ ε : ℝ) (_hγ : 0 < γ) (_hε : 0 < ε)
    (D : Set (GKEK.Phase d)) (T w : GKEK.Phase d → ℝ)
    (hT : GKEK.IsLocalPoissonSolution D U γ ε T)
    (hw : ContinuousOn w D)
    (hwt : w =ᵐ[volume.restrict D] T) :
    GKEK.IsLocalPoissonSolution D U γ ε w ∧
      GKEK.LocallyEssentiallyBoundedOn volume D w := by
  obtain ⟨G, hG⟩ := hT.1
  have hwloc : GKEK.LocallyMemLpOn volume D w := by
    intro K hK hKD
    have hwtK : w =ᵐ[volume.restrict K] T :=
      hwt.filter_mono (ae_mono (Measure.restrict_mono_set volume hKD))
    exact (memLp_congr_ae hwtK).2 (hG.2.2.1 K hK hKD)
  have hG' : GKEK.HasWeakMomentumGradientOn D w G := by
    refine ⟨hG.1, hG.2.1, hwloc, hG.2.2.2.1, ?_⟩
    intro φ hφ hφD i
    have hpairAE :
        (fun x => w x * GKEK.phaseMomentumPartial φ i x) =ᵐ[volume.restrict D]
          (fun x => T x * GKEK.phaseMomentumPartial φ i x) := by
      filter_upwards [hwt] with x hx
      rw [hx]
    calc
      ∫ x in D, w x * GKEK.phaseMomentumPartial φ i x ∂volume =
          ∫ x in D, T x * GKEK.phaseMomentumPartial φ i x ∂volume :=
        integral_congr_ae hpairAE
      _ = -∫ x in D, G x i * φ x ∂volume := hG.2.2.2.2 φ hφ hφD i
  have hEq : GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε w (fun _ => 1) := by
    refine ⟨hT.2.1, LocallyIntegrableOn.congr hwt.symm hT.2.2.1,
      hT.2.2.2.1, ?_⟩
    intro φ hφ hφD
    have htestAE :
        (fun x => w x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x)) =ᵐ[
          volume.restrict D]
          (fun x => T x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x)) := by
      filter_upwards [hwt] with x hx
      rw [hx]
    calc
      ∫ x in D, w x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume =
          ∫ x in D, T x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume :=
        integral_congr_ae htestAE
      _ = ∫ x in D, (fun _ => (1 : ℝ)) x * φ x ∂volume := hT.2.2.2.2 φ hφ hφD
  have hwbounded : GKEK.LocallyEssentiallyBoundedOn volume D w := by
    intro K hK hKD
    have hwK : ContinuousOn w K := hw.mono hKD
    obtain ⟨B, hB⟩ := hK.bddAbove_image (f := fun x => ‖w x‖) hwK.norm
    have hbound : ∀ᵐ x ∂volume.restrict K, ‖w x‖ ≤ B := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact hB ⟨x, hx, rfl⟩
    exact memLp_top_of_bound (hwK.aestronglyMeasurable hK.measurableSet) B hbound
  exact ⟨⟨⟨G, hG'⟩, hEq⟩, hwbounded⟩

end GKEK.Internal.Wells

end
