/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.EqEkChartIdentities
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Volume preservation of the kinetic Cauchy--Schwarz affine chart
-/

@[expose] public section

open MeasureTheory

namespace GKEK.Internal.Diffusive

private theorem kineticCsAffineVolumeLinearMapMeasurePreserving {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃L[ℝ] F) (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hnorm : e.toLinearMap.normDet = 1) : MeasurePreserving e volume volume := by
  refine ⟨e.continuous.measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply e.continuous.measurable hs]
  have hi := e.toLinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume
    (e ⁻¹' s)
  have himage : e.toLinearMap '' (e ⁻¹' s) = s := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      change e (e.symm x) ∈ s
      simpa using hx
  rw [himage, hnorm] at hi
  simp only [ENNReal.ofReal_one, one_mul] at hi
  have hmeasure : Measure.euclideanHausdorffMeasure (Module.finrank ℝ E) =
      (volume : Measure F) := by
    rw [hdim, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  rw [hmeasure] at hi
  simpa using hi.symm

private theorem kineticCsAffineVolumeChartMeasurePreserving {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (γ : ℝ) (hγ : 0 < γ) (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (a : ℝ)
    (hP : ∀ s y,
      P (WithLp.toLp 2 (s, y)) = s • (a⁻¹ • GKEK.Mγ γ n) + E y)
    (hn : ‖n‖ = 1) (hnp : n.p ≠ 0)
    (hE : ∀ y, inner ℝ n (E y) = 0)
    (ha : a = γ * ‖n.p‖ ^ 2) :
    MeasurePreserving (fun c : GKEK.Chart (2 * d - 1) => z + P c) volume volume := by
  have hphase : Module.finrank ℝ (GKEK.Phase d) = d + d := by
    calc
      Module.finrank ℝ (GKEK.Phase d) = Module.finrank ℝ (GKEK.Pos d × GKEK.Pos d) :=
        (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).finrank_eq
      _ = d + d := by simp [GKEK.Pos, Module.finrank_prod]
  have hchartDim : Module.finrank ℝ (GKEK.Chart (2 * d - 1)) = 2 * d := by
    calc
      Module.finrank ℝ (GKEK.Chart (2 * d - 1)) =
          Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) :=
        (WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)))).finrank_eq
      _ = 1 + (2 * d - 1) := by simp
      _ = 2 * d := by omega
  have hphaseDim : Module.finrank ℝ (GKEK.Phase d) = 2 * d := by
    rw [hd]
    omega
  have hdim : Module.finrank ℝ (GKEK.Chart (2 * d - 1)) =
      Module.finrank ℝ (GKEK.Phase d) := hchartDim.trans hphaseDim.symm
  have hPnorm := GKEK.Internal.Assembly.ekChartNormDet
    γ hγ n E P a hn hnp hE ha hP
  have hPMP := kineticCsAffineVolumeLinearMapMeasurePreserving P hdim hPnorm
  have htrans : MeasurePreserving (fun x : GKEK.Phase d => z + x) volume volume :=
    measurePreserving_add_left volume z
  exact htrans.comp hPMP

/-- A step in the proof of equation (cp:eq:kinetic-cs-norm): the unit-Jacobian affine chart
substitution from the identities step in the proof of equation (eq:ek-chart). -/
theorem kineticCsNormAffineVolume {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (γ : ℝ) (hγ : 0 < γ) (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (a : ℝ)
    (hn : ‖n‖ = 1) (hnp : n.p ≠ 0)
    (hE : ∀ y, inner ℝ n (E y) = 0)
    (ha : a = γ * ‖n.p‖ ^ 2)
    (hP : ∀ s y,
      P (WithLp.toLp 2 (s, y)) = s • (a⁻¹ • GKEK.Mγ γ n) + E y) :
    MeasurePreserving
      (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
        z + P (WithLp.toLp 2 c)) volume volume := by
  have hchart := kineticCsAffineVolumeChartMeasurePreserving
    hd γ hγ z n E P a hP hn hnp hE ha
  exact hchart.comp (WithLp.volume_preserving_toLp ℝ
    (EuclideanSpace ℝ (Fin (2 * d - 1))))

end GKEK.Internal.Diffusive
