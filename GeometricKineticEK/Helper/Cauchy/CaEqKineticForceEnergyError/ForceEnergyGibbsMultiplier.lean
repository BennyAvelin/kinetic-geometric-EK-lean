/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.projQ
public import GeometricKineticEK.Foundations.WeakSolutions
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyMomentumCutoff
public import TauCeti.MeasureTheory.Measure.Haar.Prod
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# Gibbs multiplier momentum derivative
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace GKEK.Internal.Cauchy

private theorem forceEnergyGibbsMultiplier_gradPComponent {d : ℕ}
    (χ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) (i : Fin d) :
    GKEK.gradP χ z i =
      fderiv ℝ (fun p : Pos d => χ (z.1, Phase.mk z.2.q p)) z.2.p
        (EuclideanSpace.single i 1) := by
  unfold GKEK.gradP
  change (gradient (fun p : Pos d => χ (z.1, Phase.mk z.2.q p)) z.2.p) i = _
  calc
    (gradient (fun p : Pos d => χ (z.1, Phase.mk z.2.q p)) z.2.p) i =
        inner ℝ (gradient (fun p : Pos d => χ (z.1, Phase.mk z.2.q p)) z.2.p)
          (EuclideanSpace.single i 1) := by
            rw [EuclideanSpace.inner_single_right]
            simp
    _ = fderiv ℝ (fun p : Pos d => χ (z.1, Phase.mk z.2.q p)) z.2.p
          (EuclideanSpace.single i 1) := inner_gradient_left

private theorem forceEnergyGibbsMultiplier_chiLine {d : ℕ}
    (χ : ℝ × Phase d → ℝ) (hχ : ContDiff ℝ ∞ χ) (z : ℝ × Phase d)
    (i : Fin d) :
    HasLineDerivAt ℝ χ (GKEK.gradP χ z i) z
      (0, Phase.mk 0 (EuclideanSpace.single i 1)) := by
  let e : Pos d := EuclideanSpace.single i 1
  let direction : ℝ × Phase d := (0, Phase.mk 0 e)
  let slice : Pos d → ℝ := fun p => χ (z.1, Phase.mk z.2.q p)
  have hphase : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk z.2.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hmap : ContDiff ℝ ∞ (fun p : Pos d => (z.1, Phase.mk z.2.q p)) :=
    contDiff_const.prodMk hphase
  have hslice : ContDiff ℝ ∞ slice := hχ.comp hmap
  have hsliceDiff : DifferentiableAt ℝ slice z.2.p :=
    (hslice.differentiable (by simp)).differentiableAt
  have hslice0 : z.2.p + (0 : ℝ) • e = z.2.p := by simp
  have hsliceDiff0 : DifferentiableAt ℝ slice (z.2.p + (0 : ℝ) • e) := by
    simpa only [hslice0] using hsliceDiff
  have hcurve : HasDerivAt (fun t : ℝ => z.2.p + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z.2.p
  have hcomp := hsliceDiff0.hasFDerivAt.comp_hasDerivAt 0 hcurve
  have hpath (t : ℝ) :
      z + t • direction = (z.1, Phase.mk z.2.q (z.2.p + t • e)) := by
    apply Prod.ext
    · simp [direction]
    · apply (WithLp.equiv 2 (Pos d × Pos d)).injective
      apply Prod.ext
      · simp [direction, e, Phase.mk, Phase.q, Phase.p, WithLp.ofLp_add,
          WithLp.ofLp_smul]
      · simp [direction, e, Phase.mk, Phase.q, Phase.p, WithLp.ofLp_add,
          WithLp.ofLp_smul]
  have hgrad := forceEnergyGibbsMultiplier_gradPComponent χ z i
  change HasDerivAt (fun t : ℝ => χ (z + t • direction))
    (GKEK.gradP χ z i) 0
  convert hcomp using 1
  · funext t
    simp [slice, hpath t]
  · simpa only [slice, e, hslice0] using hgrad

private theorem forceEnergyGibbsMultiplier_densityLine {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (z : ℝ × Phase d) (i : Fin d) :
    HasLineDerivAt ℝ (fun y : ℝ × Phase d => GKEK.gibbsDensity U ε y.2)
      (-ε⁻¹ * GKEK.gibbsDensity U ε z.2 * z.2.p i) z
      (0, Phase.mk 0 (EuclideanSpace.single i 1)) := by
  let e : Pos d := EuclideanSpace.single i 1
  let direction : ℝ × Phase d := (0, Phase.mk 0 e)
  have hcurve : HasDerivAt (fun t : ℝ => z.2.p + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z.2.p
  have hnorm := hcurve.norm_sq
  have hkin : HasDerivAt (fun t : ℝ => ‖z.2.p + t • e‖ ^ 2 / 2) (z.2.p i) 0 := by
    convert hnorm.div_const 2 using 1
    simp [e, EuclideanSpace.inner_single_right]
  have hham : HasDerivAt
      (fun t : ℝ => U z.2.q + ‖z.2.p + t • e‖ ^ 2 / 2) (z.2.p i) 0 := by
    convert (hasDerivAt_const 0 (U z.2.q)).add hkin using 1
    simp
  have harg : HasDerivAt
      (fun t : ℝ => -(U z.2.q + ‖z.2.p + t • e‖ ^ 2 / 2) / ε)
      (-ε⁻¹ * z.2.p i) 0 := by
    convert hham.neg.div_const ε using 1
    field_simp [ne_of_gt hε]
  have harg0 : -(U z.2.q + ‖z.2.p + (0 : ℝ) • e‖ ^ 2 / 2) / ε =
      -(U z.2.q + ‖z.2.p‖ ^ 2 / 2) / ε := by simp
  have hexp := (Real.hasDerivAt_exp
    (-(U z.2.q + ‖z.2.p + (0 : ℝ) • e‖ ^ 2 / 2) / ε)).comp 0 harg
  rw [harg0] at hexp
  have hpath (t : ℝ) :
      z + t • direction = (z.1, Phase.mk z.2.q (z.2.p + t • e)) := by
    apply Prod.ext
    · simp [direction]
    · apply (WithLp.equiv 2 (Pos d × Pos d)).injective
      apply Prod.ext
      · simp [direction, e, Phase.mk, Phase.q, Phase.p, WithLp.ofLp_add,
          WithLp.ofLp_smul]
      · simp [direction, e, Phase.mk, Phase.q, Phase.p, WithLp.ofLp_add,
          WithLp.ofLp_smul]
  change HasDerivAt
    (fun t : ℝ => GKEK.gibbsDensity U ε (z + t • direction).2)
    (-ε⁻¹ * GKEK.gibbsDensity U ε z.2 * z.2.p i) 0
  convert hexp using 1
  · funext t
    rw [hpath t]
    simp [GKEK.gibbsDensity, GKEK.ham, Phase.mk, Phase.q, Phase.p]
  · simp [GKEK.gibbsDensity, GKEK.ham]
    ring

/-- A step in the proof of equation (ca:eq:kinetic-force-energy-error); the Gibbs multiplier is
continuous and has the displayed weak momentum derivative (with the derivative formula used). -/
theorem forceEnergyGibbsMultiplier {d : ℕ} (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (hU : LocallyLipschitzOn (GKEK.projQ (Prod.snd '' D)) U)
    (χ : ℝ × Phase d → ℝ) (hχ : ContDiff ℝ ∞ χ) :
    let ρ : ℝ × Phase d → ℝ := fun z => GKEK.gibbsDensity U ε z.2
    let m : ℝ × Phase d → ℝ := fun z => χ z * ρ z
    let B : ℝ × Phase d → Pos d := fun z =>
      ρ z • GKEK.gradP χ z - (ε⁻¹ * χ z * ρ z) • z.2.p
    ContinuousOn ρ D ∧ ContinuousOn m D ∧ ContinuousOn B D ∧
      ∀ i : Fin d, TauCeti.HasWeakLineDerivOn volume ⟨D, hD⟩ m
        (fun z => B z i) (0, Phase.mk 0 (EuclideanSpace.single i 1)) := by
  dsimp only
  let ρ : ℝ × Phase d → ℝ := fun z => GKEK.gibbsDensity U ε z.2
  let m : ℝ × Phase d → ℝ := fun z => χ z * ρ z
  let B : ℝ × Phase d → Pos d := fun z =>
    ρ z • GKEK.gradP χ z - (ε⁻¹ * χ z * ρ z) • z.2.p
  have hq : Continuous (fun z : ℝ × Phase d => z.2.q) :=
    (WithLp.continuous_fst 2 (Pos d) (Pos d)).comp continuous_snd
  have hp : Continuous (fun z : ℝ × Phase d => z.2.p) :=
    (WithLp.continuous_snd 2 (Pos d) (Pos d)).comp continuous_snd
  have hqmem : Set.MapsTo (fun z : ℝ × Phase d => z.2.q) D
      (GKEK.projQ (Prod.snd '' D)) := by
    intro z hz
    change z.2.q ∈ Phase.q '' (Prod.snd '' D)
    exact ⟨z.2, ⟨z, hz, rfl⟩, rfl⟩
  have hqcont : ContinuousOn (fun z : ℝ × Phase d => U z.2.q) D := by
    apply hU.continuousOn.comp
    · exact hq.continuousOn
    · exact hqmem
  have hhamcont : ContinuousOn (fun z : ℝ × Phase d => GKEK.ham U z.2) D := by
    change ContinuousOn (fun z => U z.2.q + ‖z.2.p‖ ^ 2 / 2) D
    have hkin : Continuous (fun z : ℝ × Phase d => ‖z.2.p‖ ^ 2 / 2) :=
      ((continuous_pow 2).comp (continuous_norm.comp hp)).div_const 2
    exact hqcont.add hkin.continuousOn
  have hρcont : ContinuousOn ρ D := by
    change ContinuousOn (fun z => Real.exp (-GKEK.ham U z.2 / ε)) D
    exact (hhamcont.neg.div_const ε).rexp
  have hχcont : ContinuousOn χ D := hχ.continuous.continuousOn
  have hmcont : ContinuousOn m D := by
    change ContinuousOn (fun z => χ z * ρ z) D
    exact hχcont.mul hρcont
  have hgradcont : Continuous (GKEK.gradP χ) :=
    (forceEnergyMomentumCutoff χ hχ).1
  have hscalarcont : ContinuousOn (fun z => ε⁻¹ * χ z * ρ z) D := by
    exact (continuousOn_const.mul hχcont).mul hρcont
  have hBcont : ContinuousOn B D := by
    change ContinuousOn
      (fun z => ρ z • GKEK.gradP χ z - (ε⁻¹ * χ z * ρ z) • z.2.p) D
    exact (hρcont.smul hgradcont.continuousOn).sub
      (hscalarcont.smul hp.continuousOn)
  have hBcoord (i : Fin d) : ContinuousOn (fun z => B z i) D := by
    let coord : Pos d →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have hcoord : ContinuousOn (fun z => coord (B z)) D :=
      coord.continuous.comp_continuousOn hBcont
    simpa [coord, EuclideanSpace.proj, PiLp.proj_apply] using hcoord
  refine ⟨hρcont, hmcont, hBcont, ?_⟩
  intro i
  apply TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
  · exact hmcont.locallyIntegrableOn hD.measurableSet
  · exact (hBcoord i).locallyIntegrableOn hD.measurableSet
  · intro z hz
    have hχline := forceEnergyGibbsMultiplier_chiLine χ hχ z i
    have hρline := forceEnergyGibbsMultiplier_densityLine U ε hε z i
    have hχderiv : HasDerivAt (fun t : ℝ => χ (z + t •
        (0, Phase.mk 0 (EuclideanSpace.single i 1)))) (GKEK.gradP χ z i) 0 := hχline
    have hρderiv : HasDerivAt (fun t : ℝ => ρ (z + t •
        (0, Phase.mk 0 (EuclideanSpace.single i 1))))
        (-ε⁻¹ * ρ z * z.2.p i) 0 := by
      change HasDerivAt
        (fun t : ℝ => GKEK.gibbsDensity U ε (z + t •
          (0, Phase.mk 0 (EuclideanSpace.single i 1))).2)
        _ 0
      exact hρline
    change HasLineDerivAt ℝ m (B z i) z
      (0, Phase.mk 0 (EuclideanSpace.single i 1))
    change HasDerivAt
      (fun t : ℝ => m (z + t • (0, Phase.mk 0 (EuclideanSpace.single i 1))))
      (B z i) 0
    convert hχderiv.mul hρderiv using 1
    · simp [B]
      ring

end GKEK.Internal.Cauchy

end
