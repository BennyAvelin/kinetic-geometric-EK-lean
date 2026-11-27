/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.MomentumSobolev
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Coordinatewise weak momentum derivatives in spacetime
-/

@[expose] public noncomputable section

open MeasureTheory Set TestFunction
open scoped ContDiff Distributions

namespace GKEK.Internal.Cauchy

private theorem forceEnergyWeakMomentumLines_partial_eq_lineDeriv {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d)
    (z : ℝ × Phase d) :
    GKEK.spacetimeMomentumPartial ψ i z =
      lineDeriv ℝ ψ z (0, Phase.mk 0 (EuclideanSpace.single i 1)) := by
  let e : Pos d := EuclideanSpace.single i 1
  let slice : Pos d → ℝ := fun p => ψ (z.1, Phase.mk z.2.q p)
  let direction : ℝ × Phase d := (0, Phase.mk 0 e)
  have hphase : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk z.2.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hmap : ContDiff ℝ ∞ (fun p : Pos d => (z.1, Phase.mk z.2.q p)) :=
    contDiff_const.prodMk hphase
  have hsliceCD : ContDiff ℝ ∞ slice := hψ.comp hmap
  have hslice : DifferentiableAt ℝ slice z.2.p :=
    (hsliceCD.differentiable (by simp)).differentiableAt
  have hcurve : HasDerivAt (fun t : ℝ => z.2.p + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z.2.p
  have hslice0 : z.2.p + (0 : ℝ) • e = z.2.p := by simp
  have hslice' : DifferentiableAt ℝ slice (z.2.p + (0 : ℝ) • e) := by
    simpa only [hslice0] using hslice
  have hcomp := hslice'.hasFDerivAt.comp_hasDerivAt 0 hcurve
  have hpath (t : ℝ) :
      z + t • direction = (z.1, Phase.mk z.2.q (z.2.p + t • e)) := by
    apply Prod.ext
    · simp [direction]
    · apply (WithLp.equiv 2 (Pos d × Pos d)).injective
      apply Prod.ext <;> simp [direction, Phase.mk, Phase.q, Phase.p, e,
        WithLp.ofLp_add, WithLp.ofLp_smul]
  have hline : HasDerivAt (fun t : ℝ => ψ (z + t • direction))
      (fderiv ℝ slice z.2.p e) 0 := by
    convert hcomp using 1
    · funext t
      exact congrArg ψ (hpath t)
    · simp
  change fderiv ℝ slice z.2.p e = _
  rw [← hline.deriv]
  rfl

set_option linter.style.haveILetI false in
private theorem forceEnergyWeakMomentumLines_locallyIntegrable
    {d : ℕ} {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (f : ℝ × Phase d → β)
    (hf : GKEK.LocallyMemLpOn volume D f) :
    LocallyIntegrableOn f D volume := by
  apply (locallyIntegrableOn_iff
    (hs := ⟨D, Set.univ, hD, isClosed_univ, by simp⟩)).2
  intro K hKD hK
  haveI instForceEnergyWeakMomentumLinesFiniteRestrict :
      IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKD).integrable (by norm_num)

private theorem forceEnergyWeakMomentumLines_coordLocallyMemLp
    {d : ℕ} (D : Set (ℝ × Phase d)) (G : ℝ × Phase d → Pos d)
    (hG : GKEK.LocallyMemLpOn volume D G) (i : Fin d) :
    GKEK.LocallyMemLpOn volume D (fun z => G z i) := by
  intro K hK hKD
  let coord : Pos d →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hcoord := (hG K hK hKD).continuousLinearMap_comp coord
  simpa [coord, EuclideanSpace.proj, PiLp.proj_apply] using hcoord

/-- A step in the proof of equation (ca:eq:kinetic-force-energy-error); the coordinatewise
characterization of the spacetime weak momentum gradient used in the force-energy estimate. -/
theorem forceEnergyWeakMomentumLines {d : ℕ}
    (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (u : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hu : GKEK.LocallyMemLpOn volume D u)
    (hG : GKEK.LocallyMemLpOn volume D G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn D u G ↔
      ∀ i : Fin d,
        TauCeti.HasWeakLineDerivOn volume ⟨D, hD⟩ u (fun z => G z i)
          (0, Phase.mk 0 (EuclideanSpace.single i 1)) := by
  constructor
  · intro hweak i
    have huLoc := forceEnergyWeakMomentumLines_locallyIntegrable D hD u hu
    have hGCoordMem := forceEnergyWeakMomentumLines_coordLocallyMemLp D G hG i
    have hGCoordLoc := forceEnergyWeakMomentumLines_locallyIntegrable D hD
      (fun z => G z i) hGCoordMem
    apply (TauCeti.hasWeakLineDerivOn_iff_testFunction (μ := volume)
      (Ω := ⟨D, hD⟩) (u := u) (u' := fun z => G z i)
      (v := (0, Phase.mk 0 (EuclideanSpace.single i 1)))).2
    refine ⟨inferInstance, huLoc, hGCoordLoc, ?_⟩
    intro φ
    have hφ : GKEK.IsSmoothCompactTimePhaseTest (φ : ℝ × Phase d → ℝ) :=
      ⟨φ.contDiff, φ.hasCompactSupport⟩
    have hid := hweak.2.2.2.2 φ hφ φ.tsupport_subset i
    have hid' :
        ∫ z in D,
          lineDeriv ℝ (φ : ℝ × Phase d → ℝ) z
            (0, Phase.mk 0 (EuclideanSpace.single i 1)) * u z
          ∂volume =
          -∫ z in D, φ z * G z i ∂volume := by
      calc
        ∫ z in D,
            lineDeriv ℝ (φ : ℝ × Phase d → ℝ) z
              (0, Phase.mk 0 (EuclideanSpace.single i 1)) * u z
            ∂volume =
            ∫ z in D,
              u z * GKEK.spacetimeMomentumPartial
                (φ : ℝ × Phase d → ℝ) i z ∂volume := by
          apply setIntegral_congr_fun hD.measurableSet
          intro z hz
          have hpart := forceEnergyWeakMomentumLines_partial_eq_lineDeriv
            (φ : ℝ × Phase d → ℝ) φ.contDiff i z
          change
            lineDeriv ℝ (φ : ℝ × Phase d → ℝ) z
                (0, Phase.mk 0 (EuclideanSpace.single i 1)) * u z =
              u z * GKEK.spacetimeMomentumPartial
                (φ : ℝ × Phase d → ℝ) i z
          rw [← hpart]
          ring
        _ = -∫ z in D, G z i * φ z ∂volume := hid
        _ = -∫ z in D, φ z * G z i ∂volume := by
          congr 1
          apply setIntegral_congr_fun hD.measurableSet
          intro z hz
          ring
    calc
      ∫ z, lineDeriv ℝ (φ : ℝ × Phase d → ℝ) z
          (0, Phase.mk 0 (EuclideanSpace.single i 1)) • u z ∂volume =
          ∫ z in D, lineDeriv ℝ (φ : ℝ × Phase d → ℝ) z
            (0, Phase.mk 0 (EuclideanSpace.single i 1)) • u z ∂volume := by
          symm
          exact TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
            φ (0, Phase.mk 0 (EuclideanSpace.single i 1))
      _ = -∫ z in D, φ z • (G z i) ∂volume := by
          simpa only [smul_eq_mul] using hid'
      _ = -∫ z, φ z • (G z i) ∂volume := by
          apply congrArg Neg.neg
          exact TauCeti.setIntegral_smul_eq_integral_smul
            (μ := volume) (Ω := ⟨D, hD⟩) (w := fun z => G z i) φ
  · intro hline
    have huLoc := forceEnergyWeakMomentumLines_locallyIntegrable D hD u hu
    have hGLoc := forceEnergyWeakMomentumLines_locallyIntegrable D hD G hG
    have hGAE : AEStronglyMeasurable G (volume.restrict D) :=
      hGLoc.aestronglyMeasurable
    refine ⟨hD, hGAE, hu, hG, ?_⟩
    intro φ hφ hφD i
    have hraw := (TauCeti.hasWeakLineDerivOn_iff_testFunction
      (μ := volume) (Ω := ⟨D, hD⟩) (u := u) (u' := fun z => G z i)
      (v := (0, Phase.mk 0 (EuclideanSpace.single i 1)))).1 (hline i)
    let φD : 𝓓(⟨D, hD⟩, ℝ) := ⟨φ, hφ.1, hφ.2, hφD⟩
    have hid := hraw.2.2.2 φD
    have hidSet :
        ∫ z in D, lineDeriv ℝ (φ : ℝ × Phase d → ℝ) z
          (0, Phase.mk 0 (EuclideanSpace.single i 1)) • u z ∂volume =
          -∫ z in D, φ z • (G z i) ∂volume := by
      calc
        ∫ z in D, lineDeriv ℝ (φ : ℝ × Phase d → ℝ) z
            (0, Phase.mk 0 (EuclideanSpace.single i 1)) • u z ∂volume =
            ∫ z, lineDeriv ℝ (φD : ℝ × Phase d → ℝ) z
              (0, Phase.mk 0 (EuclideanSpace.single i 1)) • u z ∂volume :=
                TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
                  φD (0, Phase.mk 0 (EuclideanSpace.single i 1))
        _ = -∫ z, (φD : ℝ × Phase d → ℝ) z • (G z i) ∂volume := hid
        _ = -∫ z in D, φ z • (G z i) ∂volume := by
            rw [← TauCeti.setIntegral_smul_eq_integral_smul φD]
            apply congrArg Neg.neg
            apply setIntegral_congr_fun hD.measurableSet
            intro z hz
            rfl
    have hidSet' :
        ∫ z in D, lineDeriv ℝ (φ : ℝ × Phase d → ℝ) z
          (0, Phase.mk 0 (EuclideanSpace.single i 1)) * u z ∂volume =
          -∫ z in D, φ z * G z i ∂volume := by
      simpa only [smul_eq_mul] using hidSet
    have hline' :
        ∫ z in D, u z * GKEK.spacetimeMomentumPartial φ i z ∂volume =
          -∫ z in D, G z i * φ z ∂volume := by
      calc
        ∫ z in D, u z * GKEK.spacetimeMomentumPartial φ i z ∂volume =
            ∫ z in D, lineDeriv ℝ (φ : ℝ × Phase d → ℝ) z
              (0, Phase.mk 0 (EuclideanSpace.single i 1)) * u z ∂volume := by
          apply setIntegral_congr_fun hD.measurableSet
          intro z hz
          have hpart := forceEnergyWeakMomentumLines_partial_eq_lineDeriv
            φ hφ.1 i z
          change u z * GKEK.spacetimeMomentumPartial φ i z =
            lineDeriv ℝ (φ : ℝ × Phase d → ℝ) z
              (0, Phase.mk 0 (EuclideanSpace.single i 1)) * u z
          rw [hpart]
          ring
        _ = -∫ z in D, φ z * G z i ∂volume := hidSet'
        _ = -∫ z in D, G z i * φ z ∂volume := by
          congr 1
          apply setIntegral_congr_fun hD.measurableSet
          intro z hz
          ring
    exact hline'

end GKEK.Internal.Cauchy

end
