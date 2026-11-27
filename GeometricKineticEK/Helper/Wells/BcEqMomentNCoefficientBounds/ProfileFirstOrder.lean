/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Pos
public import TauCeti.Analysis.Calculus.Gradient
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.ConstMulAction
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# First-order profile scaling

The first derivative norms of a compactly supported profile under the affine rescaling used in
the moment coefficient estimate.
-/

@[expose] public noncomputable section

open ENNReal MeasureTheory Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Wells

private theorem bcProfileFDerivCompAffine {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (α : ℝ) (c x : E) :
    fderiv ℝ (fun y => f (α • (y - c))) x = α • fderiv ℝ f (α • (x - c)) := by
  calc
    fderiv ℝ (fun y => f (α • (y - c))) x =
        fderiv ℝ (fun y => f (α • y)) (x - c) := by
      simpa only [Function.comp_apply] using
        (fderiv_comp_sub (𝕜 := ℝ) (E := E) (F := F)
          (f := fun y => f (α • y)) (x := x) c)
    _ = α • fderiv ℝ f (α • (x - c)) := by
      rw [fderiv_comp_smul (f := f) (x := x - c) α]

private theorem bcProfileGradientCompAffine {d : ℕ} (f : GKEK.Pos d → ℝ)
    (α : ℝ) (c x : GKEK.Pos d) :
    gradient (fun y => f (α • (y - c))) x = α • gradient f (α • (x - c)) := by
  have hderiv := bcProfileFDerivCompAffine f α c x
  apply (InnerProductSpace.toDual ℝ (GKEK.Pos d)).injective
  rw [toDual_gradient, map_smul, toDual_gradient]
  exact hderiv

private theorem bcProfileELpNormCompAffine {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [ContinuousENorm E] (f : GKEK.Pos d → E) (hf : Continuous f)
    (c : GKEK.Pos d) (ℓ : ℝ) (hℓ : 0 < ℓ) (p : ℝ≥0∞) :
    eLpNorm (fun x => f ((1 / ℓ) • (x - c))) p volume =
      ENNReal.ofReal (ℓ ^ ((d : ℝ) / p.toReal)) * eLpNorm f p volume := by
  let g : GKEK.Pos d → E := fun x => f (ℓ⁻¹ • x)
  let t : GKEK.Pos d → GKEK.Pos d := fun x => x - c
  have htrans : MeasurePreserving t (volume : Measure (GKEK.Pos d)) volume := by
    simpa [t, sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure (GKEK.Pos d)) (-c))
  have hg : AEStronglyMeasurable g volume := by
    apply (hf.comp (continuous_const_smul ℓ⁻¹)).aestronglyMeasurable
  have hcomp : (fun x : GKEK.Pos d => f ((1 / ℓ) • (x - c))) = g ∘ t := by
    funext x
    simp [g, t, one_div]
  rw [hcomp, eLpNorm_comp_measurePreserving hg htrans]
  rw [Measure.eLpNorm_comp_inv_smul (μ := (volume : Measure (GKEK.Pos d)))
    f (ne_of_gt hℓ) p]
  simp [finrank_euclideanSpace, abs_of_pos hℓ]

private theorem bcProfileNatScaleEqRpow {d : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (1 / ℓ) ^ d = ℓ ^ (-(d : ℝ)) := by
  calc
    (1 / ℓ) ^ d = (ℓ ^ (-1 : ℝ)) ^ (d : ℝ) := by
      rw [one_div, Real.rpow_natCast, Real.rpow_neg_one]
    _ = ℓ ^ ((-1 : ℝ) * (d : ℝ)) :=
      (Real.rpow_mul (le_of_lt hℓ) (-1) (d : ℝ)).symm
    _ = ℓ ^ (-(d : ℝ)) := by congr 1; ring

private theorem bcProfileScaleFirst {d : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (1 / ℓ) ^ d * (1 / ℓ) * ℓ ^ ((d : ℝ) / 2) =
      ℓ ^ (-(d : ℝ) / 2 - 1) := by
  rw [bcProfileNatScaleEqRpow hℓ,
    show 1 / ℓ = ℓ ^ (-1 : ℝ) by rw [Real.rpow_neg_one, one_div]]
  rw [← Real.rpow_add hℓ, ← Real.rpow_add hℓ]
  congr 1
  ring

private theorem bcProfileScaleTop {d : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (1 / ℓ) ^ d * (1 / ℓ) = ℓ ^ (-(d : ℝ) - 1) := by
  rw [bcProfileNatScaleEqRpow hℓ,
    show 1 / ℓ = ℓ ^ (-1 : ℝ) by rw [Real.rpow_neg_one, one_div],
    ← Real.rpow_add hℓ]
  congr 1

/-- The first derivative norms of the rescaled compactly supported profile obey the scaling bounds
used in the moment coefficient estimate (the explicit momentum coefficient bounds for the Bogovskii
moment estimate). -/
theorem bc_moment_profile_first_order {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (f : GKEK.Pos d → ℝ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (ν : Measure (GKEK.Pos d)) (hν : ν ≤ volume) :
    let ζ : GKEK.Pos d → ℝ := fun p => (1 / ℓ) ^ d * f ((1 / ℓ) • (p - c))
    let Z₁ := (eLpNorm (fun p => ‖gradient f p‖) 2 volume).toReal
    let Zinf := (eLpNorm (fun p => ‖gradient f p‖) ⊤ volume).toReal
    MemLp ζ 2 ν ∧
      eLpNorm (fun p => ‖gradient ζ p‖) 2 ν ≤
        ENNReal.ofReal (Z₁ * ℓ ^ (-(d : ℝ) / 2 - 1)) ∧
      eLpNorm (fun p => ‖gradient ζ p‖) ⊤ ν ≤
        ENNReal.ofReal (Zinf * ℓ ^ (-(d : ℝ) - 1)) := by
  dsimp only
  let α : ℝ := 1 / ℓ
  let ζ : GKEK.Pos d → ℝ := fun p => (1 / ℓ) ^ d * f ((1 / ℓ) • (p - c))
  let Z₁ : ℝ := (eLpNorm (fun p => ‖gradient f p‖) 2 volume).toReal
  let Zinf : ℝ := (eLpNorm (fun p => ‖gradient f p‖) ⊤ volume).toReal
  have hα : 0 < α := by dsimp [α]; exact one_div_pos.mpr hℓ
  have hαne : α ≠ 0 := ne_of_gt hα
  have hζcont : Continuous ζ := by
    dsimp [ζ]
    fun_prop
  have hζcompact : HasCompactSupport ζ := by
    let e : GKEK.Pos d ≃ₜ GKEK.Pos d :=
      (Homeomorph.addRight (-c)).trans (Homeomorph.smulOfNeZero α hαne)
    have hcomp : HasCompactSupport (fun p : GKEK.Pos d => f (α • (p - c))) := by
      simpa [e, α, Function.comp_def, sub_eq_add_neg] using hfc.comp_homeomorph e
    have hmul : HasCompactSupport
        ((fun _ : GKEK.Pos d => (1 / ℓ) ^ d) •
          (fun p : GKEK.Pos d => f (α • (p - c)))) := hcomp.smul_left
    have hζeq : ζ = (fun _ : GKEK.Pos d => (1 / ℓ) ^ d) •
        (fun p : GKEK.Pos d => f (α • (p - c))) := by
      funext p
      simp [ζ, α, smul_eq_mul]
    rw [hζeq]
    exact hmul
  have hζmemVolume : MemLp ζ 2 volume := hζcont.memLp_of_hasCompactSupport hζcompact
  have hζmem : MemLp ζ 2 ν := hζmemVolume.mono_measure hν
  have hgradfCont : Continuous (fun p : GKEK.Pos d => ‖gradient f p‖) :=
    (hf.continuous_gradient one_ne_zero).norm
  have hgradfCompact : HasCompactSupport (fun p : GKEK.Pos d => ‖gradient f p‖) :=
    hfc.gradient.norm
  have hgradfMem2 : MemLp (fun p : GKEK.Pos d => ‖gradient f p‖) 2 volume :=
    hgradfCont.memLp_of_hasCompactSupport hgradfCompact
  have hgradfMemTop : MemLp (fun p : GKEK.Pos d => ‖gradient f p‖) (⊤ : ℝ≥0∞) volume :=
    hgradfCont.memLp_of_hasCompactSupport hgradfCompact
  have hgradf2finite :
      eLpNorm (fun p : GKEK.Pos d => ‖gradient f p‖) 2 volume ≠ (∞ : ℝ≥0∞) :=
    hgradfMem2.eLpNorm_ne_top
  have hgradfTopFinite :
      eLpNorm (fun p : GKEK.Pos d => ‖gradient f p‖) (⊤ : ℝ≥0∞) volume ≠
        (∞ : ℝ≥0∞) :=
    hgradfMemTop.eLpNorm_ne_top
  have hgradζ : ∀ p, gradient ζ p =
      ((1 / ℓ) ^ d * (1 / ℓ)) • gradient f ((1 / ℓ) • (p - c)) := by
    intro p
    have hbase := bcProfileGradientCompAffine (f := f) (α := 1 / ℓ) (c := c) (x := p)
    dsimp [ζ]
    rw [show (fun y : GKEK.Pos d => (1 / ℓ) ^ d * f ((1 / ℓ) • (y - c))) =
      (1 / ℓ) ^ d • (fun y : GKEK.Pos d => f ((1 / ℓ) • (y - c))) by
        funext y
        simp [smul_eq_mul]]
    rw [TauCeti.gradient_const_smul, hbase, smul_smul]
    congr 1
  have hgradζNorm : ∀ p, ‖gradient ζ p‖ =
      ((1 / ℓ) ^ d * (1 / ℓ)) * ‖gradient f ((1 / ℓ) • (p - c))‖ := by
    intro p
    rw [hgradζ p, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos (pow_pos (one_div_pos.mpr hℓ) _) (one_div_pos.mpr hℓ))]
  have hgradζCont : Continuous (fun p : GKEK.Pos d => ‖gradient ζ p‖) := by
    rw [show (fun p : GKEK.Pos d => ‖gradient ζ p‖) =
      fun p => ((1 / ℓ) ^ d * (1 / ℓ)) * ‖gradient f ((1 / ℓ) • (p - c))‖ by
        funext p
        exact hgradζNorm p]
    apply continuous_const.mul
    exact hgradfCont.comp (by fun_prop)
  have hgradζMem2Volume : MemLp (fun p : GKEK.Pos d => ‖gradient ζ p‖) 2 volume :=
    hgradζCont.memLp_of_hasCompactSupport (hζcompact.gradient.norm)
  have hgradζMemTopVolume :
      MemLp (fun p : GKEK.Pos d => ‖gradient ζ p‖) (⊤ : ℝ≥0∞) volume :=
    hgradζCont.memLp_of_hasCompactSupport (hζcompact.gradient.norm)
  have hgradζMem2 : MemLp (fun p : GKEK.Pos d => ‖gradient ζ p‖) 2 ν :=
    hgradζMem2Volume.mono_measure hν
  have hgradζMemTop :
      MemLp (fun p : GKEK.Pos d => ‖gradient ζ p‖) (⊤ : ℝ≥0∞) ν :=
    hgradζMemTopVolume.mono_measure hν
  have hscale2 : eLpNorm (fun p : GKEK.Pos d => ‖gradient ζ p‖) 2 volume =
      ENNReal.ofReal ((1 / ℓ) ^ d * (1 / ℓ) * ℓ ^ ((d : ℝ) / 2)) *
        eLpNorm (fun p : GKEK.Pos d => ‖gradient f p‖) 2 volume := by
    let K : ℝ := (1 / ℓ) ^ d * (1 / ℓ)
    let J : ℝ := ℓ ^ ((d : ℝ) / 2)
    have hK : 0 ≤ K := by positivity
    have hfunc : (fun p : GKEK.Pos d => ‖gradient ζ p‖) =
        K • (fun p => ‖gradient f ((1 / ℓ) • (p - c))‖) := by
      funext p
      rw [hgradζNorm]
      simp [K, smul_eq_mul]
    rw [hfunc, eLpNorm_const_smul, Real.eNorm_eq_ofReal hK,
      bcProfileELpNormCompAffine (f := fun p : GKEK.Pos d => ‖gradient f p‖)
        hgradfCont c ℓ hℓ (2 : ℝ≥0∞)]
    change ENNReal.ofReal K *
        (ENNReal.ofReal J * eLpNorm (fun p : GKEK.Pos d => ‖gradient f p‖) 2 volume) = _
    rw [← mul_assoc, ENNReal.ofReal_mul hK, ENNReal.ofReal_mul (by positivity)]
  have hscaleTop :
      eLpNorm (fun p : GKEK.Pos d => ‖gradient ζ p‖) (⊤ : ℝ≥0∞) volume =
        ENNReal.ofReal ((1 / ℓ) ^ d * (1 / ℓ)) *
          eLpNorm (fun p : GKEK.Pos d => ‖gradient f p‖) (⊤ : ℝ≥0∞) volume := by
    let K : ℝ := (1 / ℓ) ^ d * (1 / ℓ)
    have hK : 0 ≤ K := by positivity
    have hfunc : (fun p : GKEK.Pos d => ‖gradient ζ p‖) =
        K • (fun p => ‖gradient f ((1 / ℓ) • (p - c))‖) := by
      funext p
      rw [hgradζNorm]
      simp [K, smul_eq_mul]
    rw [hfunc, eLpNorm_const_smul, Real.eNorm_eq_ofReal hK,
      bcProfileELpNormCompAffine (f := fun p : GKEK.Pos d => ‖gradient f p‖)
        hgradfCont c ℓ hℓ (⊤ : ℝ≥0∞)]
    have hpow : ℓ ^ ((d : ℝ) / (⊤ : ℝ≥0∞).toReal) = 1 := by simp
    rw [hpow, ENNReal.ofReal_one, one_mul]
  have hscale2' : eLpNorm (fun p : GKEK.Pos d => ‖gradient ζ p‖) 2 volume =
      ENNReal.ofReal (Z₁ * ℓ ^ (-(d : ℝ) / 2 - 1)) := by
    have hnorm : eLpNorm (fun p : GKEK.Pos d => ‖gradient f p‖) 2 volume =
        ENNReal.ofReal Z₁ := by
      dsimp [Z₁]
      exact (ENNReal.ofReal_toReal hgradf2finite).symm
    rw [hscale2, hnorm]
    calc
      ENNReal.ofReal ((1 / ℓ) ^ d * (1 / ℓ) * ℓ ^ ((d : ℝ) / 2)) *
          ENNReal.ofReal Z₁ =
        ENNReal.ofReal (((1 / ℓ) ^ d * (1 / ℓ) * ℓ ^ ((d : ℝ) / 2)) * Z₁) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal (Z₁ * ℓ ^ (-(d : ℝ) / 2 - 1)) := by
        congr 1
        rw [bcProfileScaleFirst hℓ]
        ring
  have hscaleTop' :
      eLpNorm (fun p : GKEK.Pos d => ‖gradient ζ p‖) (⊤ : ℝ≥0∞) volume =
      ENNReal.ofReal (Zinf * ℓ ^ (-(d : ℝ) - 1)) := by
    have hnorm :
        eLpNorm (fun p : GKEK.Pos d => ‖gradient f p‖) (⊤ : ℝ≥0∞) volume =
          ENNReal.ofReal Zinf := by
      dsimp [Zinf]
      exact (ENNReal.ofReal_toReal hgradfTopFinite).symm
    rw [hscaleTop, hnorm]
    calc
      ENNReal.ofReal ((1 / ℓ) ^ d * (1 / ℓ)) * ENNReal.ofReal Zinf =
        ENNReal.ofReal (((1 / ℓ) ^ d * (1 / ℓ)) * Zinf) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal (Zinf * ℓ ^ (-(d : ℝ) - 1)) := by
        congr 1
        rw [bcProfileScaleTop hℓ]
        ring
  refine ⟨hζmem, ?_, ?_⟩
  · exact (eLpNorm_mono_measure _ hν).trans_eq hscale2'
  · exact (eLpNorm_mono_measure _ hν).trans_eq hscaleTop'

end GKEK.Internal.Wells
