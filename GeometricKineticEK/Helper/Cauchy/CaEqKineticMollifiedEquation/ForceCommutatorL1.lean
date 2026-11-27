/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.PhaseInterior
import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.PhaseKernelL1
import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyGradientOnCompact
import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport

/-!
# Local integrability of the force commutator
-/

@[expose] public section

open MeasureTheory Set
open scoped Pointwise

namespace GKEK.Internal.Cauchy

private theorem locallyIntegrableOn_spacetimeForceProduct {d : ℕ}
    (U : Pos d → ℝ) (D : Set (Phase d)) (hD : IsOpen D)
    (hLip : LocallyLipschitzOn (GKEK.projQ D) U)
    (I : Set ℝ) (hI : IsOpen I) (f : ℝ × Phase d → ℝ)
    (hf : LocallyIntegrableOn f (I ×ˢ D) (volume.prod volume)) :
    LocallyIntegrableOn (fun z => f z • gradient U z.2.q)
      (I ×ˢ D) (volume.prod volume) := by
  classical
  have hqOpen : IsOpenMap (Phase.q : Phase d → Pos d) := by
    change IsOpenMap (Prod.fst ∘ WithLp.ofLp)
    exact isOpenMap_fst.comp
      (WithLp.homeomorphProd 2 (Pos d) (Pos d)).isOpenMap
  have hV : IsOpen (GKEK.projQ D) := by
    change IsOpen (Phase.q '' D)
    exact hqOpen D hD
  have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (Prod.fst ∘ WithLp.ofLp)
    exact continuous_fst.comp
      (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
  rw [locallyIntegrableOn_iff (hI.prod hD).isLocallyClosed]
  intro K hKD hK
  let Q : Set (Pos d) := Phase.q '' (Prod.snd '' K)
  have hQ : IsCompact Q := by
    dsimp [Q]
    exact (hK.image continuous_snd).image hqcont
  have hQV : Q ⊆ GKEK.projQ D := by
    intro q hq
    rcases hq with ⟨x, hx, rfl⟩
    rcases hx with ⟨z, hz, rfl⟩
    exact ⟨z.2, (hKD hz).2, rfl⟩
  obtain ⟨hgradMeas, M, _, hgradBound⟩ :=
    forceEnergyGradientOnCompact U (GKEK.projQ D) hV hLip Q hQ hQV
  have hW := hf.integrableOn_compact_subset hKD hK
  have hgradAEM : AEStronglyMeasurable
      (fun z : ℝ × Phase d => gradient U z.2.q)
      ((volume.prod volume).restrict K) := by
    have hgradAEM0 : AEStronglyMeasurable
        (fun z : ℝ × Phase d => gradient U z.2.q) (volume.prod volume) :=
      (hgradMeas.comp (hqcont.comp continuous_snd).measurable).aestronglyMeasurable
    exact hgradAEM0.mono_measure
      (Measure.restrict_le_self (μ := volume.prod volume) (s := K))
  have hprodAEM : AEStronglyMeasurable
      (fun z : ℝ × Phase d => f z • gradient U z.2.q)
      ((volume.prod volume).restrict K) := hW.aestronglyMeasurable.smul hgradAEM
  have hmajorant : Integrable (fun z => M * ‖f z‖)
      ((volume.prod volume).restrict K) := by
    convert hW.norm.smul M using 1
  apply hmajorant.mono' hprodAEM
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  have hqz : z.2.q ∈ Q := by
    exact ⟨z.2, ⟨z, hz, rfl⟩, rfl⟩
  calc
    ‖f z • gradient U z.2.q‖ = ‖f z‖ * ‖gradient U z.2.q‖ := norm_smul _ _
    _ ≤ ‖f z‖ * M := mul_le_mul_of_nonneg_left
      (hgradBound z.2.q hqz) (norm_nonneg _)
    _ = M * ‖f z‖ := mul_comm _ _

/-- A step in the proof of equation (ca:eq:kinetic-mollified-equation); the force commutator is
locally integrable on the interior convolution cylinder. -/
theorem locallyIntegrableOn_spacetimeForceCommutator {d : ℕ}
    (U : Pos d → ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (I : Set ℝ) (hI : IsOpen I)
    (D : Set (Phase d)) (hD : IsOpen D)
    (hLip : LocallyLipschitzOn (GKEK.projQ D) U)
    (w : ℝ × Phase d → ℝ)
    (hw : LocallyIntegrableOn w (I ×ˢ D) (volume.prod volume)) :
    LocallyIntegrableOn
      (fun z => forceCommutator U φ δ w z.1 z.2)
      (I ×ˢ phaseδInterior D δ.1) (volume.prod volume) := by
  classical
  obtain ⟨_, hkernelSupport, _⟩ := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hkernelContinuous : Continuous (phaseMollifier φ δ) := by
    change Continuous (fun x : Phase d =>
      (δ.1⁻¹) ^ (2 * d) * φ ((δ.1⁻¹) • x))
    exact continuous_const.mul (hφ.1.1.continuous.comp (by fun_prop))
  have hInterior := phaseδInterior_geometry D hD δ
  have hLipInterior : LocallyLipschitzOn
      (GKEK.projQ (phaseδInterior D δ.1)) U :=
    hLip.mono (Set.image_mono hInterior.2.1)
  have hwMollified := locallyIntegrableOn_spacetimePhaseKernel
    I hI D hD δ (phaseMollifier φ δ) hkernelContinuous hkernelSupport w hw
  have hwMollified' : LocallyIntegrableOn
      (fun z => spacetimePhaseMollify φ δ w z.1 z.2)
      (I ×ˢ phaseδInterior D δ.1) (volume.prod volume) := by
    apply hwMollified.congr
    filter_upwards with z
    change (∫ y, phaseMollifier φ δ (z.2 - y) • w (z.1, y) ∂volume) =
      ∫ y, w (z.1, y) * phaseMollifier φ δ (z.2 - y) ∂volume
    apply integral_congr_ae
    filter_upwards with y
    simp [smul_eq_mul, mul_comm]
  have hFirst := locallyIntegrableOn_spacetimeForceProduct U
    (phaseδInterior D δ.1) hInterior.1 hLipInterior I hI
    (fun z => spacetimePhaseMollify φ δ w z.1 z.2) hwMollified'
  have hwForce := locallyIntegrableOn_spacetimeForceProduct U D hD hLip I hI w hw
  let g : ℝ × Phase d → Pos d := fun z => w z • gradient U z.2.q
  have hgConv := locallyIntegrableOn_spacetimePhaseKernel
    I hI D hD δ (phaseMollifier φ δ) hkernelContinuous hkernelSupport g hwForce
  have hconvEq (z : ℝ × Phase d) :
      (∫ y, phaseMollifier φ δ (z.2 - y) • g (z.1, y) ∂volume) =
        ∫ y, (w (z.1, y) * phaseMollifier φ δ (z.2 - y)) •
          gradient U y.q ∂volume := by
    apply integral_congr_ae
    filter_upwards with y
    dsimp [g]
    rw [smul_smul]
    congr 1
    ring
  have hsecond : LocallyIntegrableOn
      (fun z => ∫ y,
        (w (z.1, y) * phaseMollifier φ δ (z.2 - y)) • gradient U y.q ∂volume)
      (I ×ˢ phaseδInterior D δ.1) (volume.prod volume) := by
    apply hgConv.congr
    filter_upwards with z
    exact hconvEq z
  have hcommutator :
      (fun z : ℝ × Phase d => forceCommutator U φ δ w z.1 z.2) =
        (fun z : ℝ × Phase d => spacetimePhaseMollify φ δ w z.1 z.2 • gradient U z.2.q -
          ∫ y, (w (z.1, y) * phaseMollifier φ δ (z.2 - y)) •
            gradient U y.q ∂volume) := by
    funext z
    rfl
  rw [hcommutator]
  exact hFirst.sub hsecond

end GKEK.Internal.Cauchy

end
