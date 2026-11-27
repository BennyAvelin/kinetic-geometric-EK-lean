/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrSecSettingCylinders
public import GeometricKineticEK.Helper.Regularity.KrLemGroupLeftInvariance
public import GeometricKineticEK.Helper.Regularity.KrDefWeak

/-! # Pullback and weak kinetic rescaling -/

@[expose] public section

open MeasureTheory
open Set
open scoped ContDiff ENNReal

namespace GKEK.Internal.Regularity

private def pullbackPhaseDilationLinearMap {d : ℕ} (r : ℝ) :
    GKEK.Phase d →ₗ[ℝ] GKEK.Phase d :=
  let e : GKEK.Phase d ≃ₗ[ℝ] (GKEK.Pos d × GKEK.Pos d) :=
    WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)
  let g : (GKEK.Pos d × GKEK.Pos d) →ₗ[ℝ] (GKEK.Pos d × GKEK.Pos d) :=
    LinearMap.prodMap ((r ^ 3) • (1 : GKEK.Pos d →ₗ[ℝ] GKEK.Pos d))
      (r • (1 : GKEK.Pos d →ₗ[ℝ] GKEK.Pos d))
  e.symm.toLinearMap.comp (g.comp e.toLinearMap)

private theorem pullbackPhaseDilation_apply {d : ℕ} (r : ℝ)
    (z : GKEK.Phase d) :
    pullbackPhaseDilationLinearMap r z =
      GKEK.Phase.mk (r ^ 3 • z.q) (r • z.p) := by
  simp [pullbackPhaseDilationLinearMap, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]

private theorem pullbackPhaseDilation_det {d : ℕ} (r : ℝ) :
    LinearMap.det (pullbackPhaseDilationLinearMap (d := d) r) =
      (r ^ 3) ^ d * r ^ d := by
  let e : GKEK.Phase d ≃ₗ[ℝ] (GKEK.Pos d × GKEK.Pos d) :=
    WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)
  let g : (GKEK.Pos d × GKEK.Pos d) →ₗ[ℝ] (GKEK.Pos d × GKEK.Pos d) :=
    LinearMap.prodMap ((r ^ 3) • (1 : GKEK.Pos d →ₗ[ℝ] GKEK.Pos d))
      (r • (1 : GKEK.Pos d →ₗ[ℝ] GKEK.Pos d))
  have hconj :
      LinearMap.det (e.symm.toLinearMap.comp (g.comp e.toLinearMap)) = LinearMap.det g := by
    simpa using (LinearMap.det_conj g e.symm)
  change LinearMap.det (e.symm.toLinearMap.comp (g.comp e.toLinearMap)) = _
  rw [hconj, LinearMap.det_prodMap]
  simp [LinearMap.det_smul, GKEK.Pos]

private def pullbackDilationLinearMap {d : ℕ} (r : ℝ) :
    (ℝ × GKEK.Phase d) →ₗ[ℝ] (ℝ × GKEK.Phase d) :=
  LinearMap.prodMap ((r ^ 2) • (1 : ℝ →ₗ[ℝ] ℝ))
    (pullbackPhaseDilationLinearMap r)

private theorem pullbackDilationLinearMap_apply {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z : ℝ × GKEK.Phase d) :
    pullbackDilationLinearMap r z = GKEK.kineticDilation r hr z := by
  simp [pullbackDilationLinearMap, GKEK.kineticDilation, pullbackPhaseDilation_apply]

private theorem pullbackDilationLinearMap_det {d : ℕ} (r : ℝ) :
    LinearMap.det (pullbackDilationLinearMap (d := d) r) = r ^ (4 * d + 2) := by
  change LinearMap.det (LinearMap.prodMap ((r ^ 2) • (1 : ℝ →ₗ[ℝ] ℝ))
      (pullbackPhaseDilationLinearMap r)) = _
  rw [LinearMap.det_prodMap, pullbackPhaseDilation_det (d := d)]
  simp only [LinearMap.det_ring, LinearMap.smul_apply, one_apply_eq_self,
    smul_eq_mul, mul_one]
  rw [← pow_mul]
  calc
    r ^ 2 * (r ^ (3 * d) * r ^ d) = r ^ 2 * r ^ (3 * d + d) := by rw [← pow_add]
    _ = r ^ (2 + (3 * d + d)) := by rw [← pow_add]
    _ = r ^ (4 * d + 2) := by congr 1; omega

private def pullbackLeftTranslateSkew {d : ℕ} (z₀ : ℝ × GKEK.Phase d) :
    ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
      (z₀.1 + z.1, GKEK.Phase.mk (z₀.2.q + z.1 • z₀.2.p) z₀.2.p + z.2)

private theorem pullbackLeftTranslate_eq_skew {d : ℕ}
    (z₀ z : ℝ × GKEK.Phase d) :
    GKEK.kolmogorovLeftTranslate z₀ z = pullbackLeftTranslateSkew z₀ z := by
  have hm := (GKEK.Internal.Regularity.groupLaw z₀ z).1
  rw [GKEK.kolmogorovLeftTranslate, hm]
  simp only [pullbackLeftTranslateSkew, GKEK.Phase.mk, GKEK.Phase.q,
    GKEK.Phase.p]
  apply Prod.ext
  · rfl
  · apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.ofLp_add]
    apply Prod.ext
    · change WithLp.fst z₀.2 + WithLp.fst z.2 + z.1 • WithLp.snd z₀.2 =
        (WithLp.fst z₀.2 + z.1 • WithLp.snd z₀.2) + WithLp.fst z.2
      module
    · rfl

private theorem pullbackLeftTranslate_measurePreserving {d : ℕ}
    (z₀ : ℝ × GKEK.Phase d) :
    MeasurePreserving (GKEK.kolmogorovLeftTranslate z₀) volume volume := by
  let g : ℝ → GKEK.Phase d → GKEK.Phase d := fun t x =>
    GKEK.Phase.mk (z₀.2.q + t • z₀.2.p) z₀.2.p + x
  let f : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    (z₀.1 + z.1, g z.1 z.2)
  have hprod : MeasurePreserving f
      ((volume : Measure ℝ).prod (volume : Measure (GKEK.Phase d)))
      ((volume : Measure ℝ).prod (volume : Measure (GKEK.Phase d))) := by
    refine MeasurePreserving.skew_product
      (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) z₀.1)
      (by
        change Measurable (Function.uncurry (fun (t : ℝ) (x : GKEK.Phase d) =>
          GKEK.Phase.mk (z₀.2.q + t • z₀.2.p) z₀.2.p + x))
        fun_prop [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]) ?_
    exact Filter.Eventually.of_forall fun t =>
      (MeasureTheory.measurePreserving_add_left (volume : Measure (GKEK.Phase d))
        (GKEK.Phase.mk (z₀.2.q + t • z₀.2.p) z₀.2.p)).map_eq
  have hfun : GKEK.kolmogorovLeftTranslate z₀ = f := by
    funext z
    simpa [f, g, pullbackLeftTranslateSkew] using pullbackLeftTranslate_eq_skew z₀ z
  refine ⟨?_, ?_⟩
  · rw [hfun]
    change Measurable (fun z : ℝ × GKEK.Phase d =>
      (z₀.1 + z.1, GKEK.Phase.mk (z₀.2.q + z.1 • z₀.2.p) z₀.2.p + z.2))
    fun_prop [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  · rw [MeasureTheory.Measure.volume_eq_prod, hfun]
    exact hprod.map_eq

private theorem pullbackDilation_map_volume {d : ℕ} (r : ℝ) (hr : 0 < r) :
    Measure.map (GKEK.kineticDilation (d := d) r hr) volume =
      ENNReal.ofReal (r⁻¹ ^ (4 * d + 2)) • volume := by
  let μ : Measure (ℝ × GKEK.Phase d) :=
    (volume : Measure ℝ).prod (volume : Measure (GKEK.Phase d))
  have hvol : (volume : Measure (ℝ × GKEK.Phase d)) = μ :=
    MeasureTheory.Measure.volume_eq_prod ℝ (GKEK.Phase d)
  set_option linter.style.haveILetI false in
  haveI instPullbackDilationHaar : Measure.IsAddHaarMeasure μ := by
    dsimp [μ]
    infer_instance
  have hfun : (pullbackDilationLinearMap (d := d) r :
      (ℝ × GKEK.Phase d) → _) = GKEK.kineticDilation r hr := by
    funext z
    exact pullbackDilationLinearMap_apply r hr z
  have hdet : LinearMap.det (pullbackDilationLinearMap (d := d) r) ≠ 0 := by
    rw [pullbackDilationLinearMap_det]
    exact pow_ne_zero _ (ne_of_gt hr)
  calc
    Measure.map (GKEK.kineticDilation (d := d) r hr) volume =
        Measure.map (pullbackDilationLinearMap (d := d) r) μ := by rw [hvol, ← hfun]
    _ = ENNReal.ofReal |(LinearMap.det (pullbackDilationLinearMap (d := d) r))⁻¹| • μ :=
      Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet
    _ = ENNReal.ofReal (r⁻¹ ^ (4 * d + 2)) • volume := by
      rw [pullbackDilationLinearMap_det, abs_of_pos
        (inv_pos.mpr (pow_pos hr _)), ← hvol, inv_pow]

/-- The left pullback and the kinetic rescaling: the global Jacobian formula for the centered
kinetic dilation followed by left translation. -/
theorem pullbackMapVolume {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ : ℝ × GKEK.Phase d) :
    Measure.map (fun z => GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation ρ hρ z)) volume =
      ENNReal.ofReal (ρ⁻¹ ^ (4 * d + 2)) • volume := by
  change Measure.map (GKEK.kolmogorovLeftTranslate z₀ ∘
    GKEK.kineticDilation ρ hρ) volume = _
  rw [← MeasureTheory.Measure.map_map
    (pullbackLeftTranslate_measurePreserving z₀).measurable
    (by fun_prop [GKEK.kineticDilation, GKEK.Phase.mk, GKEK.Phase.q,
      GKEK.Phase.p])]
  rw [pullbackDilation_map_volume ρ hρ, Measure.map_smul _
    (pullbackLeftTranslate_measurePreserving z₀).measurable.aemeasurable,
    (pullbackLeftTranslate_measurePreserving z₀).map_eq]

/-- The left pullback and the kinetic rescaling: the Jacobian formula for preimages under the
kinetic pullback map. -/
theorem pullbackPreimageVolume {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ : ℝ × GKEK.Phase d) (E : Set (ℝ × GKEK.Phase d))
    (hE : MeasurableSet E) :
    volume ((fun z => GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation ρ hρ z)) ⁻¹' E) =
        ENNReal.ofReal (ρ⁻¹ ^ (4 * d + 2)) * volume E := by
  let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z)
  have hΦ : Measurable Φ := by
    fun_prop [GKEK.kolmogorovMul, GKEK.kineticDilation,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hm := congrArg (fun μ : Measure (ℝ × GKEK.Phase d) => μ E)
    (pullbackMapVolume ρ hρ z₀)
  rw [Measure.map_apply hΦ hE, smul_apply, smul_eq_mul] at hm
  exact hm

private theorem pullback_map_restrict {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ : ℝ × GKEK.Phase d) (E : Set (ℝ × GKEK.Phase d))
    (hE : MeasurableSet E) :
    Measure.map (fun z => GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation ρ hρ z))
        (volume.restrict ((fun z => GKEK.kolmogorovMul z₀
          (GKEK.kineticDilation ρ hρ z)) ⁻¹' E)) =
      ENNReal.ofReal (ρ⁻¹ ^ (4 * d + 2)) • volume.restrict E := by
  let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z)
  have hΦ : Measurable Φ := by
    fun_prop [GKEK.kolmogorovMul, GKEK.kineticDilation,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  apply Measure.ext
  intro F hF
  have hsets : Φ ⁻¹' F ∩ Φ ⁻¹' E = Φ ⁻¹' (E ∩ F) := by
    ext z
    simp [and_comm]
  calc
    Measure.map Φ (volume.restrict (Φ ⁻¹' E)) F =
        volume (Φ ⁻¹' F ∩ Φ ⁻¹' E) := by
          rw [Measure.map_apply hΦ hF,
            Measure.restrict_apply (hΦ hF)]
    _ = ENNReal.ofReal (ρ⁻¹ ^ (4 * d + 2)) * volume (E ∩ F) := by
      rw [hsets, pullbackPreimageVolume ρ hρ z₀ (E ∩ F) (hE.inter hF)]
    _ = (ENNReal.ofReal (ρ⁻¹ ^ (4 * d + 2)) • volume.restrict E) F := by
      rw [smul_apply, Measure.restrict_apply hF, smul_eq_mul]
      rw [Set.inter_comm E F]

private theorem pullbackMemLpTwo {d : ℕ} {β : Type*}
    [NormedAddCommGroup β] [NormedSpace ℝ β] [MeasurableSpace β] [BorelSpace β]
    (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ : ℝ × GKEK.Phase d) (E : Set (ℝ × GKEK.Phase d))
    (hE : MeasurableSet E) (F : ℝ × GKEK.Phase d → β)
    (hF : MemLp F 2 (volume.restrict E)) :
    MemLp (fun z => F (GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation ρ hρ z)))
      (2 : ℝ≥0∞) (volume.restrict ((fun z => GKEK.kolmogorovMul z₀
        (GKEK.kineticDilation ρ hρ z)) ⁻¹' E)) ∧
    eLpNorm (fun z => F (GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation ρ hρ z))) 2
      (volume.restrict ((fun z => GKEK.kolmogorovMul z₀
        (GKEK.kineticDilation ρ hρ z)) ⁻¹' E)) =
      (ENNReal.ofReal (ρ⁻¹ ^ (4 * d + 2))) ^
          (1 / (2 : ℝ≥0∞)).toReal * eLpNorm F 2 (volume.restrict E) := by
  let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z)
  have hΦ : Measurable Φ := by
    fun_prop [GKEK.kolmogorovMul, GKEK.kineticDilation,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hmap := pullback_map_restrict ρ hρ z₀ E hE
  have hFmap : AEStronglyMeasurable F (Measure.map Φ
      (volume.restrict (Φ ⁻¹' E))) := by
    rw [hmap]
    exact hF.aestronglyMeasurable.mono_ac Measure.smul_absolutelyContinuous
  have hnorm := eLpNorm_map_measure (p := (2 : ℝ≥0∞)) hFmap hΦ.aemeasurable
  have hnorm' : eLpNorm (F ∘ Φ) 2
      (volume.restrict (Φ ⁻¹' E)) =
        (ENNReal.ofReal (ρ⁻¹ ^ (4 * d + 2))) ^
          (1 / (2 : ℝ≥0∞)).toReal * eLpNorm F 2 (volume.restrict E) := by
    calc
      eLpNorm (F ∘ Φ) 2 (volume.restrict (Φ ⁻¹' E)) =
          eLpNorm F 2 (Measure.map Φ (volume.restrict (Φ ⁻¹' E))) := hnorm.symm
      _ = _ := by
        rw [hmap, eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num)]
        simp only [smul_eq_mul]
  have hfac : (ENNReal.ofReal (ρ⁻¹ ^ (4 * d + 2))) ^
      (1 / (2 : ℝ≥0∞)).toReal < ⊤ := by
    apply ENNReal.rpow_lt_top_of_nonneg
    · positivity
    · exact ENNReal.ofReal_ne_top
  have hmem : MemLp (F ∘ Φ) 2 (volume.restrict (Φ ⁻¹' E)) := by
    rw [memLp_iff, hnorm']
    exact ENNReal.mul_lt_top hfac hF.eLpNorm_lt_top
  constructor
  · simpa [Function.comp_def, Φ] using hmem
  · simpa [Function.comp_def, Φ] using hnorm'

private theorem pullbackL2Factor {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ) :
    ((ENNReal.ofReal (ρ⁻¹ ^ (4 * d + 2))) ^
      (1 / (2 : ℝ≥0∞)).toReal).toReal =
        ρ ^ (-(2 * (d : ℝ) + 1)) := by
  rw [← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ ρ⁻¹ ^ (4 * d + 2))]
  have hexp : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
  rw [hexp, ← Real.rpow_natCast]
  have hinv : ρ⁻¹ = ρ ^ (-1 : ℝ) := by
    rw [Real.rpow_neg (le_of_lt hρ), Real.rpow_one]
  rw [← Real.rpow_mul (le_of_lt (inv_pos.mpr hρ)), hinv,
    ← Real.rpow_mul (le_of_lt hρ)]
  congr 1
  push_cast
  ring

/-- The left pullback and the kinetic rescaling: the (L^2) norm of a pullback on a measurable window
has the exact Jacobian factor. -/
theorem pullbackL2Norm {d : ℕ} {β : Type*}
    [NormedAddCommGroup β] [NormedSpace ℝ β] [MeasurableSpace β] [BorelSpace β]
    (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ : ℝ × GKEK.Phase d) (E : Set (ℝ × GKEK.Phase d))
    (hE : MeasurableSet E) (F : ℝ × GKEK.Phase d → β)
    (hF : MemLp F 2 (volume.restrict E)) :
    (eLpNorm (fun z => F (GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation ρ hρ z))) 2
      (volume.restrict ((fun z => GKEK.kolmogorovMul z₀
        (GKEK.kineticDilation ρ hρ z)) ⁻¹' E))).toReal =
      ρ ^ (-(2 * (d : ℝ) + 1)) * (eLpNorm F 2 (volume.restrict E)).toReal := by
  have hnorm := (pullbackMemLpTwo ρ hρ z₀ E hE F hF).2
  rw [hnorm, ENNReal.toReal_mul, pullbackL2Factor ρ hρ]

private theorem pullbackMemLpPos {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ : ℝ × GKEK.Phase d) (E : Set (ℝ × GKEK.Phase d))
    (hE : MeasurableSet E) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : MemLp G 2 (volume.restrict E)) :
    MemLp (fun z => G (GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation ρ hρ z))) 2
      (volume.restrict ((fun z => GKEK.kolmogorovMul z₀
        (GKEK.kineticDilation ρ hρ z)) ⁻¹' E)) := by
  apply MemLp.of_eval_piLp
  intro i
  let L : GKEK.Pos d →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hcoord : MemLp (fun y => G y i) 2 (volume.restrict E) := by
    have h := hG.continuousLinearMap_comp L
    simpa [L, EuclideanSpace.proj, PiLp.proj_apply] using h
  have hpull := (pullbackMemLpTwo ρ hρ z₀ E hE (fun y => G y i) hcoord).1
  simpa only [PiLp.proj_apply] using hpull

private theorem pullbackScaledMemLpPos {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ : ℝ × GKEK.Phase d) (E : Set (ℝ × GKEK.Phase d))
    (hE : MeasurableSet E) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : MemLp G 2 (volume.restrict E)) :
    MemLp (fun z => ρ • G (GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation ρ hρ z))) 2
      (volume.restrict ((fun z => GKEK.kolmogorovMul z₀
        (GKEK.kineticDilation ρ hρ z)) ⁻¹' E)) ∧
    (eLpNorm (fun z => ρ • G (GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation ρ hρ z))) 2
      (volume.restrict ((fun z => GKEK.kolmogorovMul z₀
        (GKEK.kineticDilation ρ hρ z)) ⁻¹' E))).toReal =
      ρ ^ (-(2 * (d : ℝ))) * (eLpNorm G 2 (volume.restrict E)).toReal := by
  have hmem : MemLp (fun z => ρ • G (GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation ρ hρ z))) 2
      (volume.restrict ((fun z => GKEK.kolmogorovMul z₀
        (GKEK.kineticDilation ρ hρ z)) ⁻¹' E)) := by
    apply MemLp.of_eval_piLp
    intro i
    let L : GKEK.Pos d →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have hcoord : MemLp (fun y => G y i) 2 (volume.restrict E) := by
      have h := hG.continuousLinearMap_comp L
      simpa [L, EuclideanSpace.proj, PiLp.proj_apply] using h
    have hpull := (pullbackMemLpTwo ρ hρ z₀ E hE (fun y => G y i) hcoord).1
    have hscaled := hpull.const_mul ρ
    simpa only [WithLp.ofLp_smul, PiLp.proj_apply, Pi.smul_apply,
      smul_eq_mul] using hscaled
  have hnorm := pullbackL2Norm ρ hρ z₀ E hE G hG
  have hnorm' : (eLpNorm (G ∘ fun z => GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation ρ hρ z)) 2
      (volume.restrict ((fun z => GKEK.kolmogorovMul z₀
        (GKEK.kineticDilation ρ hρ z)) ⁻¹' E))).toReal =
      ρ ^ (-(2 * (d : ℝ) + 1)) * (eLpNorm G 2 (volume.restrict E)).toReal := by
    simpa [Function.comp_def] using hnorm
  have hρcombine : ρ * ρ ^ (-(2 * (d : ℝ) + 1)) =
      ρ ^ (-(2 * (d : ℝ))) := by
    calc
      ρ * ρ ^ (-(2 * (d : ℝ) + 1)) =
          ρ ^ (1 : ℝ) * ρ ^ (-(2 * (d : ℝ) + 1)) := by simp
      _ = ρ ^ (1 + (-(2 * (d : ℝ) + 1))) := by rw [← Real.rpow_add hρ]
      _ = ρ ^ (-(2 * (d : ℝ))) := by congr 1; ring
  refine ⟨?_, ?_⟩
  · simpa [Function.comp_def] using hmem
  · change (eLpNorm (ρ • (G ∘ fun z => GKEK.kolmogorovMul z₀
        (GKEK.kineticDilation ρ hρ z))) 2
        (volume.restrict ((fun z => GKEK.kolmogorovMul z₀
          (GKEK.kineticDilation ρ hρ z)) ⁻¹' E))).toReal = _
    have hρenorm : ‖ρ‖ₑ = ENNReal.ofReal ρ := Real.eNorm_eq_ofReal (le_of_lt hρ)
    rw [eLpNorm_const_smul, hρenorm, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (le_of_lt hρ), hnorm']
    rw [← mul_assoc, hρcombine]

/-- The left pullback and the kinetic rescaling: rescaling the coefficients preserves the
coefficient class with the stated upper bound. -/
theorem pullbackCoefficientClass {d : ℕ} (lam Λ ρ : ℝ)
    (hρ : 0 < ρ) (z₀ : ℝ × GKEK.Phase d)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S : ℝ × GKEK.Phase d → ℝ)
    (hcoef : CoefficientClass lam Λ A B S) :
    let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
      GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z)
    let Aρ : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d := fun z => A (Φ z)
    let Bρ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => ρ • B (Φ z)
    let Sρ : ℝ × GKEK.Phase d → ℝ := fun z => ρ ^ 2 * S (Φ z)
    CoefficientClass lam (max Λ (ρ * Λ)) Aρ Bρ Sρ := by
  let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z)
  let Aρ : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d := fun z => A (Φ z)
  let Bρ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => ρ • B (Φ z)
  let Sρ : ℝ × GKEK.Phase d → ℝ := fun z => ρ ^ 2 * S (Φ z)
  rcases hcoef with ⟨hlam, hlamΛ, hA, hB, hS, hbounds, hSBound⟩
  have hΦ : Measurable Φ := by
    fun_prop [GKEK.kolmogorovMul, GKEK.kineticDilation,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hqmp : QuasiMeasurePreserving Φ volume volume := by
    refine ⟨hΦ.aemeasurable, ?_⟩
    rw [pullbackMapVolume ρ hρ z₀]
    exact Measure.smul_absolutelyContinuous
  have hboundComp : ∀ᵐ z ∂volume,
      (∀ ξ η, inner ℝ (A (Φ z) ξ) η = inner ℝ ξ (A (Φ z) η)) ∧
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A (Φ z) ξ) ξ ∧
        inner ℝ (A (Φ z) ξ) ξ ≤ Λ * ‖ξ‖ ^ 2) ∧ ‖B (Φ z)‖ ≤ Λ := by
    have hboundMap : ∀ᵐ z ∂(Measure.map Φ volume),
        (∀ ξ η, inner ℝ (A z ξ) η = inner ℝ ξ (A z η)) ∧
        (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ ∧
          inner ℝ (A z ξ) ξ ≤ Λ * ‖ξ‖ ^ 2) ∧ ‖B z‖ ≤ Λ := by
      exact hbounds.filter_mono
        (Measure.ae_le_iff_absolutelyContinuous.mpr hqmp.absolutelyContinuous)
    exact (Measure.tendsto_ae_map hΦ.aemeasurable).eventually hboundMap
  have hΛpos : 0 < Λ := lt_of_lt_of_le hlam hlamΛ
  have hlamScaled : lam ≤ max Λ (ρ * Λ) := le_trans hlamΛ (le_max_left _ _)
  have hAρ : Measurable Aρ := by
    dsimp [Aρ, Φ]
    exact hA.comp hΦ
  have hBρ : Measurable Bρ := by
    dsimp [Bρ, Φ]
    exact (measurable_const : Measurable (fun _ : ℝ × GKEK.Phase d => ρ)).smul
      (hB.comp hΦ)
  have hSρ : Measurable Sρ := by
    dsimp [Sρ, Φ]
    exact (measurable_const : Measurable (fun _ : ℝ × GKEK.Phase d => ρ ^ 2)).mul
      (hS.comp hΦ)
  have hScomp : MemLp (S ∘ Φ) ⊤ volume := by
    have hSGlobal : MemLp S ⊤ volume := by
      simpa [GKEK.EssentiallyBoundedOn] using hSBound
    have hSmap : MemLp S ⊤ (Measure.map Φ volume) := by
      rw [pullbackMapVolume ρ hρ z₀]
      exact hSGlobal.smul_measure (by finiteness)
    exact hSmap.comp_of_map hΦ.aemeasurable
  have hSscaled : MemLp Sρ ⊤ volume := by
    simpa [Sρ, Function.comp_apply, Φ] using hScomp.const_mul (ρ ^ 2)
  change CoefficientClass lam (max Λ (ρ * Λ)) Aρ Bρ Sρ
  refine ⟨hlam, hlamScaled, hAρ, hBρ, hSρ, ?_, ?_⟩
  · filter_upwards [hboundComp] with z hz
    rcases hz with ⟨hsym, hell, hdrift⟩
    refine ⟨hsym, ?_, ?_⟩
    · intro ξ
      rcases hell ξ with ⟨hlower, hupper⟩
      exact ⟨hlower, le_trans hupper
        (mul_le_mul_of_nonneg_right (le_max_left Λ (ρ * Λ)) (sq_nonneg ‖ξ‖))⟩
    · calc
        ‖Bρ z‖ = ‖ρ • B (Φ z)‖ := rfl
        _ = ρ * ‖B (Φ z)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
        _ ≤ ρ * Λ := mul_le_mul_of_nonneg_left hdrift (le_of_lt hρ)
        _ ≤ max Λ (ρ * Λ) := le_max_right _ _
  · simpa [GKEK.EssentiallyBoundedOn, Sρ] using hSscaled

private theorem pullbackMemLpTop {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ : ℝ × GKEK.Phase d) (E : Set (ℝ × GKEK.Phase d))
    (hE : MeasurableSet E) (F : ℝ × GKEK.Phase d → ℝ)
    (hF : MemLp F ⊤ (volume.restrict E)) :
    MemLp (F ∘ fun z => GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation ρ hρ z)) ⊤
      (volume.restrict ((fun z => GKEK.kolmogorovMul z₀
        (GKEK.kineticDilation ρ hρ z)) ⁻¹' E)) ∧
    eLpNorm (F ∘ fun z => GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation ρ hρ z)) ⊤
      (volume.restrict ((fun z => GKEK.kolmogorovMul z₀
        (GKEK.kineticDilation ρ hρ z)) ⁻¹' E)) =
      eLpNorm F ⊤ (volume.restrict E) := by
  let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z)
  have hΦ : Measurable Φ := by
    fun_prop [GKEK.kolmogorovMul, GKEK.kineticDilation,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hmap := pullback_map_restrict ρ hρ z₀ E hE
  have hFmap : AEStronglyMeasurable F (Measure.map Φ
      (volume.restrict (Φ ⁻¹' E))) := by
    rw [hmap]
    exact hF.aestronglyMeasurable.mono_ac Measure.smul_absolutelyContinuous
  have hnormMap := eLpNorm_map_measure (p := (⊤ : ℝ≥0∞))
    hFmap hΦ.aemeasurable
  have hc : ENNReal.ofReal (ρ⁻¹ ^ (4 * d + 2)) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  have hFsmul := hFmap
  rw [hmap] at hFsmul
  have hnormScale : eLpNorm F ⊤ (Measure.map Φ
      (volume.restrict (Φ ⁻¹' E))) = eLpNorm F ⊤ (volume.restrict E) := by
    rw [hmap, eLpNorm_exponent_top hFsmul,
      eLpNorm_exponent_top hF.aestronglyMeasurable]
    exact eLpNormEssSup_ennreal_smul_measure hc F
  have hnorm : eLpNorm (F ∘ Φ) ⊤ (volume.restrict (Φ ⁻¹' E)) =
      eLpNorm F ⊤ (volume.restrict E) := hnormMap.symm.trans hnormScale
  have hmem : MemLp (F ∘ Φ) ⊤ (volume.restrict (Φ ⁻¹' E)) := by
    rw [memLp_iff, hnorm]
    exact hF.eLpNorm_lt_top
  exact ⟨by simpa [Function.comp_def, Φ] using hmem,
    by simpa [Function.comp_def, Φ] using hnorm⟩

/-- The left pullback and the kinetic rescaling: the source field (S_ρ=ρ^2(S\circ Φ)) has the exact
(L^\infty) norm on a pulled-back measurable window. -/
theorem pullbackScaledTopNorm {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ : ℝ × GKEK.Phase d) (E : Set (ℝ × GKEK.Phase d))
    (hE : MeasurableSet E) (S : ℝ × GKEK.Phase d → ℝ)
    (hS : MemLp S ⊤ volume) :
    MemLp S ⊤ (volume.restrict E) ∧
    MemLp (fun z => ρ ^ 2 * S (GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation ρ hρ z))) ⊤
      (volume.restrict ((fun z => GKEK.kolmogorovMul z₀
        (GKEK.kineticDilation ρ hρ z)) ⁻¹' E)) ∧
    (eLpNorm (fun z => ρ ^ 2 * S (GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation ρ hρ z))) ⊤
      (volume.restrict ((fun z => GKEK.kolmogorovMul z₀
        (GKEK.kineticDilation ρ hρ z)) ⁻¹' E))).toReal =
      ρ ^ 2 * (eLpNorm S ⊤ (volume.restrict E)).toReal := by
  have hSOn : MemLp S ⊤ (volume.restrict E) := hS.mono_measure Measure.restrict_le_self
  have hpull := pullbackMemLpTop ρ hρ z₀ E hE S hSOn
  have hscaled := hpull.1.const_mul (ρ ^ 2)
  refine ⟨hSOn, ?_, ?_⟩
  · simpa [Function.comp_def] using hscaled
  · change (eLpNorm ((ρ ^ 2) • (S ∘ fun z => GKEK.kolmogorovMul z₀
        (GKEK.kineticDilation ρ hρ z))) ⊤
        (volume.restrict ((fun z => GKEK.kolmogorovMul z₀
          (GKEK.kineticDilation ρ hρ z)) ⁻¹' E))).toReal = _
    rw [eLpNorm_const_smul, ENNReal.toReal_mul,
      Real.eNorm_eq_ofReal (sq_nonneg ρ), ENNReal.toReal_ofReal (sq_nonneg ρ), hpull.2]

private theorem pullbackInvMulLeft {d : ℕ} (z₀ z : ℝ × GKEK.Phase d) :
    GKEK.kolmogorovMul (GKEK.kolmogorovInv z₀)
      (GKEK.kolmogorovMul z₀ z) = z := by
  ext
  · simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
  · apply WithLp.ofLp_injective 2
    simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv, GKEK.Phase.mk,
      GKEK.Phase.q, WithLp.ofLp_fst, GKEK.Phase.p, WithLp.ofLp_snd,
      neg_add_cancel_left, smul_neg]
    apply Prod.ext
    · change -WithLp.fst z₀.2 + z₀.1 • WithLp.snd z₀.2 +
        (WithLp.fst z₀.2 + WithLp.fst z.2 + z.1 • WithLp.snd z₀.2) +
        -((z₀.1 + z.1) • WithLp.snd z₀.2) = WithLp.fst z.2
      module
    · rfl

private theorem pullbackMulInvLeft {d : ℕ} (z₀ z : ℝ × GKEK.Phase d) :
    GKEK.kolmogorovMul z₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z₀) z) = z := by
  ext
  · simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
  · apply (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).injective
    simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv, GKEK.Phase.mk,
      GKEK.Phase.q, WithLp.ofLp_fst, GKEK.Phase.p, WithLp.ofLp_snd, smul_neg,
      add_neg_cancel_left, WithLp.linearEquiv_apply, AddEquiv.toEquiv_eq_coe,
      Equiv.toFun_as_coe, EquivLike.coe_coe, WithLp.addEquiv_apply]
    apply Prod.ext
    · change (WithLp.fst z₀.2 +
          (-WithLp.fst z₀.2 + z₀.1 • WithLp.snd z₀.2 + WithLp.fst z.2 +
            -(z.1 • WithLp.snd z₀.2)) +
          (-z₀.1 + z.1) • WithLp.snd z₀.2) = WithLp.fst z.2
      module
    · rfl

private def pullbackMap {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ : ℝ × GKEK.Phase d) :
    ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
  GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z)

private noncomputable def pullbackMapInv {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ : ℝ × GKEK.Phase d) :
    ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
  GKEK.kineticDilation ρ⁻¹ (by positivity)
    (GKEK.kolmogorovMul (GKEK.kolmogorovInv z₀) z)

private theorem pullbackMapInv_left {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ z : ℝ × GKEK.Phase d) :
    pullbackMapInv ρ hρ z₀ (pullbackMap ρ hρ z₀ z) = z := by
  dsimp [pullbackMapInv, pullbackMap]
  rw [pullbackInvMulLeft]
  exact (cylinders ρ hρ z₀).2.1 z |>.2

private theorem pullbackMapInv_right {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ z : ℝ × GKEK.Phase d) :
    pullbackMap ρ hρ z₀ (pullbackMapInv ρ hρ z₀ z) = z := by
  dsimp [pullbackMapInv, pullbackMap]
  have hδ := (cylinders ρ hρ z₀).2.1
    (GKEK.kolmogorovMul (GKEK.kolmogorovInv z₀) z)
  rw [hδ.1]
  exact pullbackMulInvLeft z₀ z

private noncomputable def pullbackMapHomeomorph {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ : ℝ × GKEK.Phase d) :
    Homeomorph (ℝ × GKEK.Phase d) (ℝ × GKEK.Phase d) where
  toFun := pullbackMap ρ hρ z₀
  invFun := pullbackMapInv ρ hρ z₀
  left_inv := pullbackMapInv_left ρ hρ z₀
  right_inv := pullbackMapInv_right ρ hρ z₀
  continuous_toFun := by
    fun_prop [pullbackMap, GKEK.kolmogorovMul, GKEK.kineticDilation,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  continuous_invFun := by
    fun_prop [pullbackMapInv, GKEK.kolmogorovMul, GKEK.kolmogorovInv,
      GKEK.kineticDilation, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]

private theorem pullbackPhaseQ_contDiff {d : ℕ} :
    ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.q) := by
  change ContDiff ℝ ∞ (fun x : GKEK.Phase d => (WithLp.ofLp x).1)
  exact WithLp.contDiff_ofLp.fst

private theorem pullbackPhaseP_contDiff {d : ℕ} :
    ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.p) := by
  change ContDiff ℝ ∞ (fun x : GKEK.Phase d => (WithLp.ofLp x).2)
  exact WithLp.contDiff_ofLp.snd

private theorem pullbackSpaceQ_contDiff {d : ℕ} :
    ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.q) :=
  (pullbackPhaseQ_contDiff (d := d)).comp (by fun_prop)

private theorem pullbackSpaceP_contDiff {d : ℕ} :
    ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p) :=
  (pullbackPhaseP_contDiff (d := d)).comp (by fun_prop)

private theorem pullbackMap_contDiff {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ : ℝ × GKEK.Phase d) :
    ContDiff ℝ ∞ (pullbackMap ρ hρ z₀) := by
  change ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
    (z₀.1 + ρ ^ 2 * z.1, WithLp.toLp 2
      (z₀.2.q + ρ ^ 3 • z.2.q + (ρ ^ 2 * z.1) • z₀.2.p,
        z₀.2.p + ρ • z.2.p)))
  have htime : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z₀.1 + ρ ^ 2 * z.1) := by
    fun_prop
  have hq : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.q) :=
    pullbackSpaceQ_contDiff
  have hp : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p) :=
    pullbackSpaceP_contDiff
  have hqbase : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      z₀.2.q + ρ ^ 3 • z.2.q) :=
    contDiff_const.add (ContDiff.const_smul (ρ ^ 3) hq)
  have hqcross : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      (ρ ^ 2 * z.1) • z₀.2.p) := by
    exact (by fun_prop : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => ρ ^ 2 * z.1)).smul_const _
  have hpcoord : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      z₀.2.p + ρ • z.2.p) :=
    contDiff_const.add (ContDiff.const_smul ρ hp)
  have hphase : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      (z₀.2.q + ρ ^ 3 • z.2.q + (ρ ^ 2 * z.1) • z₀.2.p,
        z₀.2.p + ρ • z.2.p)) := by
    exact hqbase.add hqcross |>.prodMk hpcoord
  exact htime.prodMk (WithLp.contDiff_toLp.comp hphase)

private theorem pullbackMapInv_contDiff {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ : ℝ × GKEK.Phase d) :
    ContDiff ℝ ∞ (pullbackMapInv ρ hρ z₀) := by
  change ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
    ((ρ⁻¹) ^ 2 * ((GKEK.kolmogorovInv z₀).1 + z.1), WithLp.toLp 2
      ((ρ⁻¹) ^ 3 • ((GKEK.kolmogorovInv z₀).2.q + z.2.q +
          z.1 • (GKEK.kolmogorovInv z₀).2.p),
        ρ⁻¹ • ((GKEK.kolmogorovInv z₀).2.p + z.2.p))))
  have htime : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      (ρ⁻¹) ^ 2 * ((GKEK.kolmogorovInv z₀).1 + z.1)) := by fun_prop
  have hq : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.q) :=
    pullbackSpaceQ_contDiff
  have hp : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p) :=
    pullbackSpaceP_contDiff
  have hqbase : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      (GKEK.kolmogorovInv z₀).2.q + z.2.q) := contDiff_const.add hq
  have hqcross : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      z.1 • (GKEK.kolmogorovInv z₀).2.p) := by
    exact (by fun_prop : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.1)).smul_const _
  have hqcoord : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      (ρ⁻¹) ^ 3 • ((GKEK.kolmogorovInv z₀).2.q + z.2.q +
        z.1 • (GKEK.kolmogorovInv z₀).2.p)) :=
    ContDiff.const_smul ((ρ⁻¹) ^ 3) (hqbase.add hqcross)
  have hpcoord : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      ρ⁻¹ • ((GKEK.kolmogorovInv z₀).2.p + z.2.p)) :=
    ContDiff.const_smul (ρ⁻¹) (contDiff_const.add hp)
  have hphase : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      ((ρ⁻¹) ^ 3 • ((GKEK.kolmogorovInv z₀).2.q + z.2.q +
          z.1 • (GKEK.kolmogorovInv z₀).2.p),
        ρ⁻¹ • ((GKEK.kolmogorovInv z₀).2.p + z.2.p))) := by
    exact hqcoord.prodMk hpcoord
  exact htime.prodMk (WithLp.contDiff_toLp.comp hphase)

private theorem pullbackTest {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ : ℝ × GKEK.Phase d) (φ : ℝ × GKEK.Phase d → ℝ)
    (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) :
    GKEK.IsSmoothCompactTimePhaseTest
      (fun z => φ (pullbackMapInv ρ hρ z₀ z)) ∧
    tsupport (fun z => φ (pullbackMapInv ρ hρ z₀ z)) =
      pullbackMap ρ hρ z₀ '' tsupport φ := by
  rcases hφ with ⟨hφsmooth, hφcompact⟩
  let Φ := pullbackMap ρ hρ z₀
  let H := pullbackMapHomeomorph ρ hρ z₀
  have hsupport : Function.support (fun z => φ (H.symm z)) = Φ '' Function.support φ := by
    ext z
    change (φ (H.symm z) ≠ 0) ↔ ∃ x, φ x ≠ 0 ∧ Φ x = z
    constructor
    · intro hz
      exact ⟨H.symm z, hz, by
        change pullbackMap ρ hρ z₀ (pullbackMapInv ρ hρ z₀ z) = z
        exact pullbackMapInv_right ρ hρ z₀ z⟩
    · rintro ⟨x, hx, hxz⟩
      rw [← hxz]
      have hleft : H.symm (Φ x) = x := by
        change pullbackMapInv ρ hρ z₀ (pullbackMap ρ hρ z₀ x) = x
        exact pullbackMapInv_left ρ hρ z₀ x
      rw [hleft]
      exact hx
  have htsupport : tsupport (fun z => φ (H.symm z)) = Φ '' tsupport φ := by
    calc
      tsupport (fun z => φ (H.symm z)) = closure (Function.support (fun z => φ (H.symm z))) := rfl
      _ = closure (Φ '' Function.support φ) := by rw [hsupport]
      _ = Φ '' closure (Function.support φ) :=
        (pullbackMapHomeomorph ρ hρ z₀).image_closure (Function.support φ) |>.symm
      _ = Φ '' tsupport φ := rfl
  refine ⟨?_, htsupport⟩
  constructor
  · exact hφsmooth.comp (pullbackMapInv_contDiff ρ hρ z₀)
  · change HasCompactSupport (fun z => φ (H.symm z))
    rw [HasCompactSupport, htsupport]
    exact hφcompact.image (pullbackMap_contDiff ρ hρ z₀).continuous

private theorem pullbackMapInv_slice {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ z : ℝ × GKEK.Phase d) (p : GKEK.Pos d) :
    pullbackMapInv ρ hρ z₀
      ((pullbackMap ρ hρ z₀ z).1, GKEK.Phase.mk (pullbackMap ρ hρ z₀ z).2.q p) =
      (z.1, GKEK.Phase.mk z.2.q (ρ⁻¹ • (p - z₀.2.p))) := by
  let z' : ℝ × GKEK.Phase d :=
    (z.1, GKEK.Phase.mk z.2.q (ρ⁻¹ • (p - z₀.2.p)))
  have hmap : pullbackMap ρ hρ z₀ z' =
      ((pullbackMap ρ hρ z₀ z).1, GKEK.Phase.mk (pullbackMap ρ hρ z₀ z).2.q p) := by
    ext
    · simp [z', pullbackMap, GKEK.kolmogorovMul, GKEK.kineticDilation]
    · apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
      simp only [z', pullbackMap, GKEK.kolmogorovMul, GKEK.kineticDilation,
        GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.equiv_apply,
        WithLp.ofLp_fst, WithLp.ofLp_snd]
      apply Prod.ext
      · module
      · simp [smul_smul, mul_inv_cancel₀ (ne_of_gt hρ)]
  calc
    pullbackMapInv ρ hρ z₀
        ((pullbackMap ρ hρ z₀ z).1, GKEK.Phase.mk (pullbackMap ρ hρ z₀ z).2.q p) =
        pullbackMapInv ρ hρ z₀ (pullbackMap ρ hρ z₀ z') := by rw [hmap]
    _ = z' := pullbackMapInv_left ρ hρ z₀ z'
    _ = (z.1, GKEK.Phase.mk z.2.q (ρ⁻¹ • (p - z₀.2.p))) := rfl

private theorem pullbackDilationTimeSlice {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z : ℝ × GKEK.Phase d) (t : ℝ) :
    pullbackMapInv ρ hρ (0, GKEK.Phase.mk 0 0)
      (t, (GKEK.kineticDilation ρ hρ z).2) =
      ((ρ⁻¹) ^ 2 * t, z.2) := by
  apply Prod.ext
  · simp [pullbackMapInv, GKEK.kolmogorovInv, GKEK.kolmogorovMul,
      GKEK.kineticDilation, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  · apply WithLp.ofLp_injective 2
    simp [pullbackMapInv, GKEK.kolmogorovInv, GKEK.kolmogorovMul,
      GKEK.kineticDilation, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
      hρ.ne']
    apply Prod.ext <;> rfl

private theorem pullbackDilationPositionSlice {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z : ℝ × GKEK.Phase d) (q : GKEK.Pos d) :
    pullbackMapInv ρ hρ (0, GKEK.Phase.mk 0 0)
      ((GKEK.kineticDilation ρ hρ z).1,
        GKEK.Phase.mk q (GKEK.kineticDilation ρ hρ z).2.p) =
      (z.1, GKEK.Phase.mk ((ρ⁻¹) ^ 3 • q) z.2.p) := by
  apply Prod.ext
  · simp [pullbackMapInv, GKEK.kolmogorovInv, GKEK.kolmogorovMul,
      GKEK.kineticDilation, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
    field_simp [hρ.ne']
  · apply WithLp.ofLp_injective 2
    simp [pullbackMapInv, GKEK.kolmogorovInv, GKEK.kolmogorovMul,
      GKEK.kineticDilation, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
      hρ.ne']

private theorem pullbackDilationTimeDerivative {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (φ : ℝ × GKEK.Phase d → ℝ)
    (z : ℝ × GKEK.Phase d) :
    GKEK.dT (fun y => φ (pullbackMapInv ρ hρ
      (0, GKEK.Phase.mk 0 0) y)) (GKEK.kineticDilation ρ hρ z) =
      (ρ⁻¹) ^ 2 * GKEK.dT φ z := by
  have hslice : (fun t => (fun y => φ (pullbackMapInv ρ hρ
      (0, GKEK.Phase.mk 0 0) y)) (t, (GKEK.kineticDilation ρ hρ z).2)) =
      (fun t => φ ((ρ⁻¹) ^ 2 * t, z.2)) := by
    funext t
    change φ (pullbackMapInv ρ hρ (0, GKEK.Phase.mk 0 0)
      (t, (GKEK.kineticDilation ρ hρ z).2)) = _
    rw [pullbackDilationTimeSlice]
  have hpoint : (ρ⁻¹) ^ 2 * (GKEK.kineticDilation ρ hρ z).1 = z.1 := by
    simp [GKEK.kineticDilation]
    field_simp [hρ.ne']
  unfold GKEK.dT
  rw [hslice]
  change deriv (fun t => φ ((ρ⁻¹) ^ 2 * t, z.2))
      (GKEK.kineticDilation ρ hρ z).1 = _
  rw [deriv_comp_mul_left ((ρ⁻¹) ^ 2) (fun u => φ (u, z.2))
    (GKEK.kineticDilation ρ hρ z).1]
  rw [smul_eq_mul, hpoint]

private theorem gradientCoordinate_eq_fderiv {d : ℕ}
    (g : GKEK.Pos d → ℝ) (x : GKEK.Pos d) (i : Fin d) :
    gradient g x i = fderiv ℝ g x (EuclideanSpace.single i 1) := by
  calc
    gradient g x i = inner ℝ (gradient g x) (EuclideanSpace.single i 1) := by
      rw [EuclideanSpace.inner_single_right]
      simp
    _ = fderiv ℝ g x (EuclideanSpace.single i 1) := inner_gradient_left

private theorem pullbackDilationGradQ {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (z : ℝ × GKEK.Phase d) :
    GKEK.gradQ (fun y => φ (pullbackMapInv ρ hρ
      (0, GKEK.Phase.mk 0 0) y)) (GKEK.kineticDilation ρ hρ z) =
      (ρ⁻¹) ^ 3 • GKEK.gradQ φ z := by
  let δz := GKEK.kineticDilation ρ hρ z
  let c := (ρ⁻¹) ^ 3
  let g : GKEK.Pos d → ℝ := fun q => φ (z.1, GKEK.Phase.mk q z.2.p)
  let L : GKEK.Pos d →L[ℝ] GKEK.Pos d := c • ContinuousLinearMap.id ℝ _
  have hg : Differentiable ℝ g := by
    have hφ' : Differentiable ℝ φ := hφ.differentiable (by norm_num)
    have hpair : ContDiff ℝ ∞
        (fun q : GKEK.Pos d => (q, z.2.p)) := contDiff_id.prodMk contDiff_const
    have hphase : ContDiff ℝ ∞ (fun q : GKEK.Pos d => GKEK.Phase.mk q z.2.p) := by
      change ContDiff ℝ ∞ (fun q : GKEK.Pos d => WithLp.toLp 2 (q, z.2.p))
      exact WithLp.contDiff_toLp.comp hpair
    have hmap : ContDiff ℝ ∞ (fun q : GKEK.Pos d =>
        (z.1, GKEK.Phase.mk q z.2.p)) := contDiff_const.prodMk hphase
    exact hφ'.comp (hmap.differentiable (by norm_num))
  have hpoint : L δz.2.q = z.2.q := by
    simp [L, c, δz, GKEK.kineticDilation, GKEK.Phase.mk,
      GKEK.Phase.q, hρ.ne']
  have harg : (fun q => φ (pullbackMapInv ρ hρ
      (0, GKEK.Phase.mk 0 0) (δz.1, GKEK.Phase.mk q δz.2.p))) =
      fun q => g (L q) := by
    funext q
    rw [pullbackDilationPositionSlice]
    simp [g, L, c]
  have hL : HasFDerivAt (fun q : GKEK.Pos d => L q) L δz.2.q :=
    L.hasFDerivAt (x := δz.2.q)
  have houter : DifferentiableAt ℝ g (L δz.2.q) := hg (L δz.2.q)
  have hchain := fderiv_comp (g := g) (f := fun q => L q) (x := δz.2.q)
    houter hL.differentiableAt
  ext i
  unfold GKEK.gradQ
  rw [harg]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [gradientCoordinate_eq_fderiv, gradientCoordinate_eq_fderiv]
  change fderiv ℝ (g ∘ L) δz.2.q
      (EuclideanSpace.single i 1) = _
  rw [hchain, hL.fderiv, hpoint]
  change fderiv ℝ g z.2.q (c • EuclideanSpace.single i 1) =
    c * fderiv ℝ g z.2.q (EuclideanSpace.single i 1)
  rw [map_smul, smul_eq_mul]

private theorem pullbackDilationTransport {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (z : ℝ × GKEK.Phase d) :
    GKEK.kineticTransport (fun y => φ (pullbackMapInv ρ hρ
      (0, GKEK.Phase.mk 0 0) y)) (GKEK.kineticDilation ρ hρ z) =
      (ρ⁻¹) ^ 2 * GKEK.kineticTransport φ z := by
  rw [GKEK.kineticTransport,
    pullbackDilationTimeDerivative ρ hρ φ z,
    pullbackDilationGradQ ρ hρ φ hφ z]
  have hp : (GKEK.kineticDilation ρ hρ z).2.p = ρ • z.2.p := by
    simp [GKEK.kineticDilation, GKEK.Phase.mk, GKEK.Phase.p,
      WithLp.ofLp_toLp]
  rw [hp]
  simp only [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
  rw [GKEK.kineticTransport]
  field_simp [hρ.ne']

private theorem pullbackKineticTransport {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ : ℝ × GKEK.Phase d) (φ : ℝ × GKEK.Phase d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (z : ℝ × GKEK.Phase d) :
    GKEK.kineticTransport (fun y => φ (pullbackMapInv ρ hρ z₀ y))
        (pullbackMap ρ hρ z₀ z) =
      ρ⁻¹ ^ 2 * GKEK.kineticTransport φ z := by
  let θ : ℝ × GKEK.Phase d → ℝ := fun y =>
    φ (pullbackMapInv ρ hρ (0, GKEK.Phase.mk 0 0) y)
  have hθ : ContDiff ℝ 2 θ := by
    exact (hφ.comp (pullbackMapInv_contDiff ρ hρ
      (0, GKEK.Phase.mk 0 0))).of_le (by norm_num)
  have hfun : (fun w => θ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z₀) w)) =
      (fun y => φ (pullbackMapInv ρ hρ z₀ y)) := by
    funext y
    simp [θ, pullbackMapInv, GKEK.kolmogorovMul,
      GKEK.kolmogorovInv, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hleft := (GKEK.Internal.Regularity.groupLeftInvariance
    (GKEK.kolmogorovInv z₀) θ hθ).1 (pullbackMap ρ hρ z₀ z)
  rw [hfun] at hleft
  rw [hleft.1]
  change GKEK.kineticTransport θ
      (GKEK.kolmogorovMul (GKEK.kolmogorovInv z₀)
        (GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z))) = _
  rw [pullbackInvMulLeft]
  exact pullbackDilationTransport ρ hρ φ hφ z

private theorem pullbackMomentumPartial {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ : ℝ × GKEK.Phase d) (φ : ℝ × GKEK.Phase d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (z : ℝ × GKEK.Phase d) (i : Fin d) :
    GKEK.spacetimeMomentumPartial (fun y => φ (pullbackMapInv ρ hρ z₀ y)) i
      (pullbackMap ρ hρ z₀ z) =
      ρ⁻¹ * GKEK.spacetimeMomentumPartial φ i z := by
  let Φ := pullbackMap ρ hρ z₀
  have harg : (fun p : GKEK.Pos d =>
      φ (pullbackMapInv ρ hρ z₀
        ((Φ z).1, GKEK.Phase.mk (Φ z).2.q p))) =
      fun p => φ (z.1, GKEK.Phase.mk z.2.q (ρ⁻¹ • (p - z₀.2.p))) := by
    funext p
    congr 1
    exact pullbackMapInv_slice ρ hρ z₀ z p
  have hmapdiff : DifferentiableAt ℝ
      (fun p : GKEK.Pos d => ρ⁻¹ • (p - z₀.2.p)) (Φ z).2.p := by
    fun_prop
  have houterdiff : DifferentiableAt ℝ
      (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p := by
    have hφdiff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
    have hpair : ContDiff ℝ ∞ (fun p : GKEK.Pos d => (z.2.q, p)) := by fun_prop
    have hphase : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
      change ContDiff ℝ ∞ (fun p : GKEK.Pos d => WithLp.toLp 2 (z.2.q, p))
      exact WithLp.contDiff_toLp.comp hpair
    have hline : ContDiff ℝ ∞
        (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) :=
      contDiff_const.prodMk hphase
    exact hφdiff.differentiableAt.comp z.2.p
      ((hline.differentiable (by norm_num)).differentiableAt)
  have hpoint : ρ⁻¹ • ((Φ z).2.p - z₀.2.p) = z.2.p := by
    simp [Φ, pullbackMap, GKEK.kolmogorovMul, GKEK.kineticDilation,
      GKEK.Phase.mk, GKEK.Phase.p, hρ.ne']
  have houterdiffAt : DifferentiableAt ℝ
      (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p))
      (ρ⁻¹ • ((Φ z).2.p - z₀.2.p)) := by rw [hpoint]; exact houterdiff
  have hchain := fderiv_comp (f := fun p : GKEK.Pos d => ρ⁻¹ • (p - z₀.2.p))
    (x := (Φ z).2.p) houterdiffAt hmapdiff
  have hmapderiv : fderiv ℝ (fun p : GKEK.Pos d => ρ⁻¹ • (p - z₀.2.p))
      (Φ z).2.p = ρ⁻¹ • ContinuousLinearMap.id ℝ (GKEK.Pos d) := by
    change fderiv ℝ (ρ⁻¹ • (fun p : GKEK.Pos d => p - z₀.2.p)) (Φ z).2.p = _
    rw [fderiv_const_smul (f := fun p : GKEK.Pos d => p - z₀.2.p) (by fun_prop)]
    rw [fderiv_sub_const (f := fun p : GKEK.Pos d => p) z₀.2.p]
    simp
  unfold GKEK.spacetimeMomentumPartial
  rw [harg]
  change (fderiv ℝ ((fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) ∘
      (fun p => ρ⁻¹ • (p - z₀.2.p))) (Φ z).2.p (EuclideanSpace.single i 1)) = _
  rw [hchain, hmapderiv]
  simp [smul_eq_mul, hpoint]

private theorem pullbackGradP {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ : ℝ × GKEK.Phase d) (φ : ℝ × GKEK.Phase d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (z : ℝ × GKEK.Phase d) :
    GKEK.gradP (fun y => φ (pullbackMapInv ρ hρ z₀ y))
        (pullbackMap ρ hρ z₀ z) = ρ⁻¹ • GKEK.gradP φ z := by
  ext i
  have hleft : GKEK.gradP (fun y => φ (pullbackMapInv ρ hρ z₀ y))
      (pullbackMap ρ hρ z₀ z) i =
      GKEK.spacetimeMomentumPartial
        (fun y => φ (pullbackMapInv ρ hρ z₀ y)) i (pullbackMap ρ hρ z₀ z) := by
    rw [GKEK.gradP, gradientCoordinate_eq_fderiv]
    rfl
  have hright : GKEK.gradP φ z i = GKEK.spacetimeMomentumPartial φ i z := by
    rw [GKEK.gradP, gradientCoordinate_eq_fderiv]
    rfl
  rw [hleft]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hright]
  exact pullbackMomentumPartial ρ hρ z₀ φ hφ z i

set_option linter.style.haveILetI false in
private theorem pullbackWeakGradientUnique {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U)
    {f : ℝ × GKEK.Phase d → ℝ}
    {G₁ G₂ : ℝ × GKEK.Phase d → GKEK.Pos d}
    (h₁ : GKEK.HasWeakMomentumGradientSpacetimeOn U f G₁)
    (h₂ : GKEK.HasWeakMomentumGradientSpacetimeOn U f G₂) :
    G₁ =ᵐ[volume.restrict U] G₂ := by
  have hcoord (i : Fin d) :
      ∀ᵐ z ∂volume, z ∈ U → G₁ z i = G₂ z i := by
    have hlocCoord (G : ℝ × GKEK.Phase d → GKEK.Pos d)
        (hG : GKEK.HasWeakMomentumGradientSpacetimeOn U f G) :
        LocallyIntegrableOn (fun z => G z i) U volume := by
      rw [locallyIntegrableOn_iff hU.isLocallyClosed]
      intro K hKU hK
      have hKmem := hG.2.2.2.1 K hK hKU
      have hKfinite : volume K < (∞ : ℝ≥0∞) := hK.measure_lt_top
      letI pullbackUniqueComponentFinite : IsFiniteMeasure (volume.restrict K) :=
        ⟨by simpa using hKfinite⟩
      have hKcoord : MemLp (fun z => G z i) 2 (volume.restrict K) := by
        change MemLp (fun z => EuclideanSpace.proj (𝕜 := ℝ) i (G z))
          2 (volume.restrict K)
        exact hKmem.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
      exact hKcoord.integrable (by norm_num)
    have hloc : LocallyIntegrableOn (fun z => G₁ z i - G₂ z i) U volume :=
      (hlocCoord G₁ h₁).sub (hlocCoord G₂ h₂)
    have hzero : ∀ᵐ z ∂volume, z ∈ U → G₁ z i - G₂ z i = 0 :=
      hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (by
        intro ψ hψsmooth hψcompact hψsupport
        have hprod (G : ℝ × GKEK.Phase d → GKEK.Pos d)
            (hG : LocallyIntegrableOn (fun z => G z i) U volume) :
            Integrable (fun z => G z i * ψ z) volume := by
          have hlocprod : LocallyIntegrableOn (fun z => G z i * ψ z) U volume :=
            hG.mul_continuousOn hψsmooth.continuous.continuousOn hU.isLocallyClosed
          have hprodK : IntegrableOn (fun z => G z i * ψ z) (tsupport ψ) volume :=
            hlocprod.integrableOn_compact_subset hψsupport hψcompact
          have hsupp : Function.support (fun z => G z i * ψ z) ⊆ tsupport ψ := by
            intro z hz
            apply subset_tsupport ψ
            apply Function.mem_support.mpr
            intro hψz
            apply hz
            simp [hψz]
          exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hprodK
        have h1Int := hprod G₁ (hlocCoord G₁ h₁)
        have h2Int := hprod G₂ (hlocCoord G₂ h₂)
        have h1 := h₁.2.2.2.2 ψ ⟨hψsmooth, hψcompact⟩ hψsupport i
        have h2 := h₂.2.2.2.2 ψ ⟨hψsmooth, hψcompact⟩ hψsupport i
        have hset : ∫ z in U, (G₁ z i - G₂ z i) * ψ z ∂volume = 0 := by
          rw [show (fun z => (G₁ z i - G₂ z i) * ψ z) =
            (fun z => G₁ z i * ψ z - G₂ z i * ψ z) by funext z; ring]
          rw [integral_sub h1Int.integrableOn h2Int.integrableOn]
          have h1' : (∫ z in U, G₁ z i * ψ z ∂volume) =
              -(∫ z in U, f z * GKEK.spacetimeMomentumPartial ψ i z ∂volume) := by linarith
          have h2' : (∫ z in U, G₂ z i * ψ z ∂volume) =
              -(∫ z in U, f z * GKEK.spacetimeMomentumPartial ψ i z ∂volume) := by linarith
          rw [h1', h2']
          ring
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)]
        · simpa [smul_eq_mul, mul_comm] using hset
        · intro z hz
          have hψz : ψ z = 0 := image_eq_zero_of_notMem_tsupport
            (fun hs => hz (hψsupport hs))
          simp [hψz])
    filter_upwards [hzero] with z hz
    intro hzU
    exact sub_eq_zero.mp (hz hzU)
  have hAll : ∀ᵐ z ∂volume, ∀ i, z ∈ U → G₁ z i = G₂ z i :=
    ae_all_iff.2 hcoord
  apply (ae_restrict_iff' hU.measurableSet).2
  filter_upwards [hAll] with z hz
  intro hzU
  ext i
  exact hz i hzU

private theorem pullbackSubsolutionUseGradient {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (hU : IsOpen U)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (G₀ : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG₀ : GKEK.HasWeakMomentumGradientSpacetimeOn U f G₀)
    (hsub : GKEK.IsWeakSubsolution U A B S f) :
    GKEK.WeakSubsolutionWithGradient U A B S f G₀ := by
  rcases hsub with ⟨G, hG, hineq⟩
  have hae := pullbackWeakGradientUnique hU hG hG₀
  refine ⟨hG₀, ?_⟩
  intro φ hφ hφU hφnonneg
  have hdiff :
      ∫ z in U, inner ℝ (A z (G₀ z)) (GKEK.gradP φ z) ∂volume =
        ∫ z in U, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume := by
    apply integral_congr_ae
    filter_upwards [hae] with z hz
    simp [hz]
  have hdrift :
      ∫ z in U, (inner ℝ (B z) (G₀ z) + S z) * φ z ∂volume =
        ∫ z in U, (inner ℝ (B z) (G z) + S z) * φ z ∂volume := by
    apply integral_congr_ae
    filter_upwards [hae] with z hz
    simp [hz]
  have h := hineq φ hφ hφU hφnonneg
  rw [hdiff, hdrift]
  exact h

private theorem pullbackWeakGradientNeg {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (f : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn U f G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn U (fun z => -f z)
      (fun z => -G z) := by
  rcases hG with ⟨hU, hGmeas, hfLoc, hGLoc, hIBP⟩
  refine ⟨hU, hGmeas.neg, ?_, ?_, ?_⟩
  · intro K hK hKU
    exact (hfLoc K hK hKU).neg
  · intro K hK hKU
    exact (hGLoc K hK hKU).neg
  intro φ hφ hφU i
  calc
    ∫ z in U, (-f z) * GKEK.spacetimeMomentumPartial φ i z ∂volume =
        -(∫ z in U, f z * GKEK.spacetimeMomentumPartial φ i z ∂volume) := by
          simp only [neg_mul, integral_neg]
    _ = -(-∫ z in U, G z i * φ z ∂volume) := by rw [hIBP φ hφ hφU i]
    _ = -∫ z in U, (-G z) i * φ z ∂volume := by
      have hfun : (fun z => (-G z) i * φ z) =
          (fun z => -((G z) i * φ z)) := by
        funext z
        simp
      rw [hfun, integral_neg]

private theorem pullbackIntegralNegDriftSub {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d) (S φ : ℝ × GKEK.Phase d → ℝ) :
    (∫ z in U, (inner ℝ (B z) ((-G) z) + -S z) * φ z ∂volume) =
      -(∫ z in U, (inner ℝ (B z) (G z) + S z) * φ z ∂volume) := by
  have hfun : (fun z => (inner ℝ (B z) ((-G) z) + -S z) * φ z) =
      (fun z => -((inner ℝ (B z) (G z) + S z) * φ z)) := by
    funext z
    change (inner ℝ (B z) (-G z) + -S z) * φ z = _
    simp only [inner_neg_right]
    ring
  rw [hfun, integral_neg]

private theorem pullbackIntegralNegDriftSuper {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d) (S φ : ℝ × GKEK.Phase d → ℝ) :
    (∫ z in U, (inner ℝ (B z) ((-G) z) + S z) * φ z ∂volume) =
      -(∫ z in U, (inner ℝ (B z) (G z) + -S z) * φ z ∂volume) := by
  have hfun : (fun z => (inner ℝ (B z) ((-G) z) + S z) * φ z) =
      (fun z => -((inner ℝ (B z) (G z) + -S z) * φ z)) := by
    funext z
    change (inner ℝ (B z) (-G z) + S z) * φ z = _
    simp only [inner_neg_right]
    ring
  rw [hfun, integral_neg]

private theorem pullbackWeakSupersolutionIffNegSubsolution {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d))
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S f : ℝ × GKEK.Phase d → ℝ) :
    GKEK.IsWeakSupersolution U A B S f ↔
      GKEK.IsWeakSubsolution U A B (fun z => -S z) (fun z => -f z) := by
  constructor
  · rintro ⟨G, hG, hineq⟩
    refine ⟨fun z => -G z, pullbackWeakGradientNeg U f G hG, ?_⟩
    intro φ hφ hφU hφnonneg
    have h := hineq φ hφ hφU hφnonneg
    have hneg := neg_le_neg h
    have hnorm :
        (∫ z in U, (inner ℝ (B z) (G z) + S z) * φ z ∂volume) +
          ∫ z in U, f z * GKEK.kineticTransport φ z ∂volume ≤
        ∫ z in U, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume := by
      simpa [integral_neg, neg_mul, inner_neg_left, inner_neg_right] using hneg
    change -∫ z in U, (-f z) * GKEK.kineticTransport φ z ∂volume ≤
      -∫ z in U, inner ℝ (A z ((-G) z)) (GKEK.gradP φ z) ∂volume +
        ∫ z in U, (inner ℝ (B z) ((-G) z) + -S z) * φ z ∂volume
    have htransport :
        -∫ z in U, (-f z) * GKEK.kineticTransport φ z ∂volume =
          ∫ z in U, f z * GKEK.kineticTransport φ z ∂volume := by
      simp [neg_mul, integral_neg]
    have hdiffusion :
        ∫ z in U, inner ℝ (A z ((-G) z)) (GKEK.gradP φ z) ∂volume =
          -(∫ z in U, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume) := by
      have hfun : (fun z => inner ℝ (A z ((-G) z)) (GKEK.gradP φ z)) =
          (fun z => -inner ℝ (A z (G z)) (GKEK.gradP φ z)) := by
        funext z
        change inner ℝ (A z (-G z)) (GKEK.gradP φ z) = _
        simp
      rw [hfun, integral_neg]
    rw [htransport, hdiffusion, pullbackIntegralNegDriftSub U B G S φ]
    simp only [neg_neg]
    linarith
  · rintro ⟨G, hG, hineq⟩
    have hG' : GKEK.HasWeakMomentumGradientSpacetimeOn U f (fun z => -G z) := by
      simpa using pullbackWeakGradientNeg U (fun z => -f z) G hG
    refine ⟨fun z => -G z, hG', ?_⟩
    intro φ hφ hφU hφnonneg
    have h := hineq φ hφ hφU hφnonneg
    have hneg := neg_le_neg h
    have hnorm :
        ∫ z in U, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume +
          ∫ z in U, f z * GKEK.kineticTransport φ z ∂volume ≤
        ∫ z in U, (inner ℝ (B z) (G z) + -S z) * φ z ∂volume := by
      simpa [integral_neg, neg_mul, inner_neg_left, inner_neg_right] using hneg
    change -∫ z in U, f z * GKEK.kineticTransport φ z ∂volume ≥
      -∫ z in U, inner ℝ (A z ((-G) z)) (GKEK.gradP φ z) ∂volume +
        ∫ z in U, (inner ℝ (B z) ((-G) z) + S z) * φ z ∂volume
    have hdiffusion :
        ∫ z in U, inner ℝ (A z ((-G) z)) (GKEK.gradP φ z) ∂volume =
          -(∫ z in U, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume) := by
      have hfun : (fun z => inner ℝ (A z ((-G) z)) (GKEK.gradP φ z)) =
          (fun z => -inner ℝ (A z (G z)) (GKEK.gradP φ z)) := by
        funext z
        change inner ℝ (A z (-G z)) (GKEK.gradP φ z) = _
        simp
      rw [hfun, integral_neg]
    rw [hdiffusion, pullbackIntegralNegDriftSuper U B G S φ]
    simp only [neg_neg]
    linarith

private theorem pullbackCoefficientNegSource {d : ℕ}
    (lam Λ : ℝ) (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S) :
    GKEK.Internal.Regularity.CoefficientClass lam Λ A B (fun z => -S z) := by
  rcases hcoef with ⟨hlam, hlamΛ, hA, hB, hS, hcoefAE, hSbound⟩
  refine ⟨hlam, hlamΛ, hA, hB, hS.neg, hcoefAE, ?_⟩
  change MemLp (-S) ⊤ (volume.restrict Set.univ)
  exact hSbound.neg

private theorem pullbackLeftTranslateInjective {d : ℕ}
    (z₀ : ℝ × GKEK.Phase d) :
    Function.Injective (GKEK.kolmogorovLeftTranslate z₀) := by
  intro x y h
  have h' := congrArg (GKEK.kolmogorovMul (GKEK.kolmogorovInv z₀)) h
  simpa [GKEK.kolmogorovLeftTranslate, pullbackInvMulLeft] using h'

private theorem pullbackMapInjective {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ : ℝ × GKEK.Phase d) :
    Function.Injective (fun z => GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation ρ hρ z)) := by
  intro x y h
  have hδ := pullbackLeftTranslateInjective z₀ h
  have hinv := (cylinders ρ hρ z₀).2.1
  have h' := congrArg (GKEK.kineticDilation ρ⁻¹ (by positivity)) hδ
  simpa only [(hinv x).2, (hinv y).2] using h'

/-- The left pullback and the kinetic rescaling: the pullback map sends the unit backward cylinder
exactly to the source cylinder. -/
theorem pullbackCylinderPreimage {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ : ℝ × GKEK.Phase d) :
    (fun z => GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation ρ hρ z)) ⁻¹' GKEK.kineticCylinder ρ hρ z₀ =
      GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0) := by
  let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z)
  have himage := (cylinders ρ hρ z₀).2.2.1
  have himage' : GKEK.kineticCylinder ρ hρ z₀ =
      Φ '' GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0) := by
    simpa [Φ, GKEK.kolmogorovLeftTranslate, Set.image_image] using himage
  rw [himage']
  exact Set.preimage_image_eq _ (pullbackMapInjective ρ hρ z₀)

private theorem pullbackCylinderPreimageScale {d : ℕ} (ρ r : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    pullbackMap ρ hρ z₀ ⁻¹' GKEK.kineticCylinder r hr z₀ =
      GKEK.kineticCylinder (r / ρ) (by positivity)
        (0, GKEK.Phase.mk 0 0) := by
  let s : ℝ := r / ρ
  have hs : 0 < s := div_pos hr hρ
  have hprod : ρ * s = r := by
    dsimp [s]
    field_simp [ne_of_gt hρ]
  let zero : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 0)
  have hδ : ∀ z : ℝ × GKEK.Phase d, GKEK.kineticDilation ρ hρ
      (GKEK.kineticDilation s hs z) = GKEK.kineticDilation r hr z := by
    intro z
    ext
    · simp only [GKEK.kineticDilation]
      calc
        ρ ^ 2 * (s ^ 2 * z.1) = (ρ ^ 2 * s ^ 2) * z.1 := by ring
        _ = (ρ * s) ^ 2 * z.1 := by rw [← mul_pow]
        _ = r ^ 2 * z.1 := by rw [hprod]
    · apply WithLp.ofLp_injective 2
      simp only [GKEK.kineticDilation, GKEK.Phase.mk, GKEK.Phase.q,
        GKEK.Phase.p, WithLp.ofLp_toLp]
      apply Prod.ext
      · change ρ ^ 3 • (s ^ 3 • WithLp.fst z.2) = r ^ 3 • WithLp.fst z.2
        rw [smul_smul]
        calc
          (ρ ^ 3 * s ^ 3) • WithLp.fst z.2 = (ρ * s) ^ 3 • WithLp.fst z.2 := by
            rw [← mul_pow]
          _ = r ^ 3 • WithLp.fst z.2 := by rw [hprod]
      · change ρ • (s • WithLp.snd z.2) = r • WithLp.snd z.2
        rw [smul_smul, hprod]
  have hzero : GKEK.kolmogorovLeftTranslate zero = id := by
    funext z
    apply Prod.ext
    · simp [zero, GKEK.kolmogorovLeftTranslate, GKEK.kolmogorovMul]
    · apply WithLp.ofLp_injective 2
      simp only [zero, GKEK.kolmogorovLeftTranslate, GKEK.kolmogorovMul,
        GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_toLp,
        zero_add, smul_zero, add_zero, Function.id_def]
  have hQs := (cylinders s hs zero).2.2.1
  have hQs' : GKEK.kineticCylinder s hs zero =
      GKEK.kineticDilation s hs ''
        GKEK.kineticCylinder (d := d) 1 (by norm_num) zero := by
    simpa [hzero] using hQs
  have hQr := (cylinders r hr z₀).2.2.1
  have hcomp : (fun x => pullbackMap ρ hρ z₀
      (GKEK.kineticDilation s hs x)) =
      (fun x => GKEK.kolmogorovLeftTranslate z₀
        (GKEK.kineticDilation r hr x)) := by
    funext x
    simp only [pullbackMap, GKEK.kolmogorovLeftTranslate]
    rw [hδ]
  have himage : pullbackMap ρ hρ z₀ ''
      GKEK.kineticCylinder s hs zero = GKEK.kineticCylinder r hr z₀ := by
    rw [hQs']
    calc
      pullbackMap ρ hρ z₀ ''
          (GKEK.kineticDilation s hs ''
            GKEK.kineticCylinder (d := d) 1 (by norm_num) zero) =
          (fun x => pullbackMap ρ hρ z₀ (GKEK.kineticDilation s hs x)) ''
            GKEK.kineticCylinder (d := d) 1 (by norm_num) zero :=
              Set.image_image _ _ _
      _ = (fun x => GKEK.kolmogorovLeftTranslate z₀
            (GKEK.kineticDilation r hr x)) ''
              GKEK.kineticCylinder (d := d) 1 (by norm_num) zero := by rw [hcomp]
      _ = GKEK.kineticCylinder r hr z₀ := by
            rw [hQr]
            exact (Set.image_image _ _ _).symm
  rw [← himage]
  exact Set.preimage_image_eq _ (pullbackMapInjective ρ hρ z₀)

private theorem pullbackCylinderMeasurableSet {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    MeasurableSet (GKEK.kineticCylinder r hr z₀) := by
  simp only [GKEK.kineticCylinder, Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
        (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))

/-- The left pullback and the kinetic rescaling: the function and its exact (L^2) norm pull back
from the full source cylinder. -/
theorem pullbackCylinderL2 {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ : ℝ × GKEK.Phase d) (f : ℝ × GKEK.Phase d → ℝ)
    (hH : GKEK.IsKineticCylinderH ρ hρ z₀ f) :
    MemLp f 2 (volume.restrict (GKEK.kineticCylinder ρ hρ z₀)) ∧
    MemLp (fun z => f (GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation ρ hρ z))) 2
      (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0))) ∧
    (eLpNorm (fun z => f (GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation ρ hρ z))) 2
      (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)))).toReal =
      ρ ^ (-(2 * (d : ℝ) + 1)) *
        (eLpNorm f 2 (volume.restrict (GKEK.kineticCylinder ρ hρ z₀))).toReal := by
  rcases hH with ⟨G, hf, hG, hweak⟩
  have hE : MeasurableSet (GKEK.kineticCylinder ρ hρ z₀) :=
    pullbackCylinderMeasurableSet ρ hρ z₀
  have hset := pullbackCylinderPreimage ρ hρ z₀
  have hLp := pullbackMemLpTwo ρ hρ z₀ (GKEK.kineticCylinder ρ hρ z₀)
    hE f hf
  have hnorm := pullbackL2Norm ρ hρ z₀ (GKEK.kineticCylinder ρ hρ z₀)
    hE f hf
  refine ⟨hf, ?_, ?_⟩
  · simpa only [hset] using hLp.1
  · simpa only [hset] using hnorm

/-- The left pullback and the kinetic rescaling: the source term and its exact (L^\infty) norm pull
back from the full cylinder. -/
theorem pullbackCylinderSourceTop {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ : ℝ × GKEK.Phase d) (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S : ℝ × GKEK.Phase d → ℝ)
    (lam Λ : ℝ) (hcoef : CoefficientClass lam Λ A B S) :
    MemLp S ⊤ (volume.restrict (GKEK.kineticCylinder ρ hρ z₀)) ∧
    MemLp (fun z => ρ ^ 2 * S (GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation ρ hρ z))) ⊤
      (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0))) ∧
    (eLpNorm (fun z => ρ ^ 2 * S (GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation ρ hρ z))) ⊤
      (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)))).toReal =
      ρ ^ 2 * (eLpNorm S ⊤
        (volume.restrict (GKEK.kineticCylinder ρ hρ z₀))).toReal := by
  rcases hcoef with ⟨_, _, _, _, _, _, hS⟩
  have hSglobal : MemLp S ⊤ volume := by
    simpa [GKEK.EssentiallyBoundedOn] using hS
  have hE : MeasurableSet (GKEK.kineticCylinder ρ hρ z₀) :=
    pullbackCylinderMeasurableSet ρ hρ z₀
  have hset := pullbackCylinderPreimage ρ hρ z₀
  have htop := pullbackScaledTopNorm ρ hρ z₀
    (GKEK.kineticCylinder ρ hρ z₀) hE S hSglobal
  refine ⟨htop.1, ?_, ?_⟩
  · simpa only [hset] using htop.2.1
  · simpa only [hset] using htop.2.2

private theorem pullbackOpenCylinderPreimage {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ : ℝ × GKEK.Phase d) :
    (fun z => GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation ρ hρ z)) ⁻¹' GKEK.kineticOpenCylinder ρ hρ z₀ =
      GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0) := by
  ext z
  have hmul := (GKEK.Internal.Regularity.groupLaw z₀
    (GKEK.kineticDilation ρ hρ z)).1
  simp only [Set.mem_preimage]
  rw [hmul]
  simp only [GKEK.kineticOpenCylinder, GKEK.Phase.q,
    WithLp.ofLp_fst, GKEK.Phase.p, WithLp.ofLp_snd, GKEK.Phase.mk,
    GKEK.kineticDilation, WithLp.toLp_fst, WithLp.toLp_snd,
    Set.mem_ofPred_eq, zero_sub, sub_zero, smul_zero] at ⊢
  constructor
  · rintro ⟨ht, htop, hq, hp⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hp2 : 0 < ρ ^ 2 := pow_pos hρ 2
      nlinarith
    · have hp2 : 0 < ρ ^ 2 := pow_pos hρ 2
      nlinarith
    · have hqeq :
        WithLp.fst z₀.2 + ρ ^ 3 • WithLp.fst z.2 +
          (ρ ^ 2 * z.1) • WithLp.snd z₀.2 - WithLp.fst z₀.2 -
          (ρ ^ 2 * z.1) • WithLp.snd z₀.2 = ρ ^ 3 • WithLp.fst z.2 := by
        module
      have htimeq : z₀.1 + ρ ^ 2 * z.1 - z₀.1 = ρ ^ 2 * z.1 := by ring
      rw [htimeq, hqeq] at hq
      have hq' : |ρ ^ 3| * ‖WithLp.fst z.2‖ < ρ ^ 3 := by
        simpa [norm_smul, Real.norm_eq_abs] using hq
      have hq' : ρ ^ 3 * ‖WithLp.fst z.2‖ < ρ ^ 3 * 1 := by
        simpa [abs_of_pos (pow_pos hρ 3)] using hq'
      have hqnorm := lt_of_mul_lt_mul_left hq' (le_of_lt (pow_pos hρ 3))
      simpa using hqnorm
    · have hpeq : WithLp.snd z₀.2 + ρ • WithLp.snd z.2 -
        WithLp.snd z₀.2 = ρ • WithLp.snd z.2 := by module
      rw [hpeq] at hp
      have hp' : ρ * ‖WithLp.snd z.2‖ < ρ * 1 := by
        simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hρ] using hp
      have hpnorm := lt_of_mul_lt_mul_left hp' (le_of_lt hρ)
      simpa using hpnorm
  · rintro ⟨ht, htop, hq, hp⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hp2 : 0 < ρ ^ 2 := pow_pos hρ 2
      nlinarith
    · have hp2 : 0 < ρ ^ 2 := pow_pos hρ 2
      nlinarith
    · have hqeq :
        WithLp.fst z₀.2 + ρ ^ 3 • WithLp.fst z.2 +
          (ρ ^ 2 * z.1) • WithLp.snd z₀.2 - WithLp.fst z₀.2 -
          (ρ ^ 2 * z.1) • WithLp.snd z₀.2 = ρ ^ 3 • WithLp.fst z.2 := by
        module
      have htimeq : z₀.1 + ρ ^ 2 * z.1 - z₀.1 = ρ ^ 2 * z.1 := by ring
      have hq' : ρ ^ 3 * ‖WithLp.fst z.2‖ < ρ ^ 3 * 1 :=
        mul_lt_mul_of_pos_left (by simpa only [one_pow] using hq) (pow_pos hρ 3)
      rw [htimeq, hqeq]
      simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hρ] using hq'
    · have hpeq : WithLp.snd z₀.2 + ρ • WithLp.snd z.2 -
        WithLp.snd z₀.2 = ρ • WithLp.snd z.2 := by module
      rw [hpeq]
      have hp' : ρ * ‖WithLp.snd z.2‖ < ρ * 1 :=
        mul_lt_mul_of_pos_left hp hρ
      simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hρ] using hp'


private theorem pullbackOpenCylinder_isOpen {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) : IsOpen (GKEK.kineticOpenCylinder r hr z₀) := by
  have htime₁ : IsOpen {z : ℝ × GKEK.Phase d | z₀.1 - r ^ 2 < z.1} :=
    isOpen_lt continuous_const continuous_fst
  have htime₂ : IsOpen {z : ℝ × GKEK.Phase d | z.1 < z₀.1} :=
    isOpen_lt continuous_fst continuous_const
  have hq : Continuous fun z : ℝ × GKEK.Phase d => z.2.q := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.fst z.2)
    exact (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hp : Continuous fun z : ℝ × GKEK.Phase d => z.2.p := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.snd z.2)
    exact (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hposVec : Continuous fun z : ℝ × GKEK.Phase d =>
      z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p := by fun_prop
  have hpos : Continuous fun z : ℝ × GKEK.Phase d =>
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ := continuous_norm.comp hposVec
  have hvelVec : Continuous fun z : ℝ × GKEK.Phase d => z.2.p - z₀.2.p := by fun_prop
  have hvel : Continuous fun z : ℝ × GKEK.Phase d => ‖z.2.p - z₀.2.p‖ :=
    continuous_norm.comp hvelVec
  have hposOpen : IsOpen {z : ℝ × GKEK.Phase d |
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3} :=
    isOpen_lt hpos continuous_const
  have hvelOpen : IsOpen {z : ℝ × GKEK.Phase d | ‖z.2.p - z₀.2.p‖ < r} :=
    isOpen_lt hvel continuous_const
  change IsOpen ({z : ℝ × GKEK.Phase d | z₀.1 - r ^ 2 < z.1} ∩
    ({z : ℝ × GKEK.Phase d | z.1 < z₀.1} ∩
      ({z : ℝ × GKEK.Phase d |
        ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3} ∩
        {z : ℝ × GKEK.Phase d | ‖z.2.p - z₀.2.p‖ < r})) )
  exact htime₁.inter (htime₂.inter (hposOpen.inter hvelOpen))

private theorem pullbackOpenCylinder_subset_closed {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    GKEK.kineticOpenCylinder r hr z₀ ⊆ GKEK.kineticCylinder r hr z₀ := by
  intro z hz
  simp only [GKEK.kineticOpenCylinder, GKEK.kineticCylinder,
    Set.mem_ofPred_eq] at hz ⊢
  rcases hz with ⟨ht, htop, hq, hp⟩
  exact ⟨ht, le_of_lt htop, hq, hp⟩

private theorem pullbackPartial_contDiff {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    ContDiff ℝ ∞ (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
  let f : (ℝ × GKEK.Phase d) → GKEK.Pos d → ℝ := fun z p =>
    φ (z.1, GKEK.Phase.mk z.2.q p)
  have hq' : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => zp.1.2.q) :=
    pullbackSpaceQ_contDiff.comp (by fun_prop)
  have hpair : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => (zp.1.2.q, zp.2)) :=
    hq'.prodMk (by fun_prop)
  have hphase : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => GKEK.Phase.mk zp.1.2.q zp.2) := by
    change ContDiff ℝ ∞ (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
      WithLp.toLp 2 (zp.1.2.q, zp.2))
    exact WithLp.contDiff_toLp.comp hpair
  have hmap : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
        (zp.1.1, GKEK.Phase.mk zp.1.2.q zp.2)) := by
    have ht : ContDiff ℝ ∞
        (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => zp.1.1) := by fun_prop
    exact ht.prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := hφ.comp hmap
  have hpz : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p) :=
    pullbackSpaceP_contDiff
  have hk : ContDiff ℝ ∞
      (fun _ : ℝ × GKEK.Phase d => EuclideanSpace.single i (1 : ℝ)) := contDiff_const
  have hpartial : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      fderiv ℝ (f z) z.2.p (EuclideanSpace.single i 1)) :=
    hjoint.fderiv_apply hpz hk (by norm_num)
  simpa [GKEK.spacetimeMomentumPartial, f] using hpartial

private theorem pullbackPartial_zero_of_not_tsupport {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d)
    (hz : z ∉ tsupport φ) : GKEK.spacetimeMomentumPartial φ i z = 0 := by
  let slice : GKEK.Pos d → ℝ := fun p => φ (z.1, GKEK.Phase.mk z.2.q p)
  have hpair : ContDiff ℝ ∞ (fun p : GKEK.Pos d => (z.2.q, p)) :=
    contDiff_const.prodMk contDiff_id
  have hphase : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp hpair
  have hmap : Continuous (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) :=
    continuous_const.prodMk hphase.continuous
  have hslice : z.2.p ∉ tsupport slice := by
    intro hp
    have hpull : z.2.p ∈ (fun p : GKEK.Pos d =>
        (z.1, GKEK.Phase.mk z.2.q p)) ⁻¹' tsupport φ :=
      tsupport_comp_subset_preimage φ hmap hp
    have hmk : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
      apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
      apply Prod.ext
      · simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
          WithLp.equiv_apply, WithLp.ofLp_fst]
      · simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
          WithLp.equiv_apply, WithLp.ofLp_snd]
    exact hz (by simpa [hmk] using hpull)
  change fderiv ℝ slice z.2.p (EuclideanSpace.single i 1) = 0
  rw [fderiv_of_notMem_tsupport ℝ hslice]
  simp

private theorem pullbackPartial_tsupport_subset {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (i : Fin d) :
    tsupport (fun z => GKEK.spacetimeMomentumPartial φ i z) ⊆ tsupport φ := by
  change closure (Function.support fun z => GKEK.spacetimeMomentumPartial φ i z) ⊆ _
  apply closure_minimal
  · intro z hz
    by_contra hzφ
    have hzero := pullbackPartial_zero_of_not_tsupport φ z i hzφ
    have hne : GKEK.spacetimeMomentumPartial φ i z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne hzero
  · exact isClosed_tsupport (f := φ)

private theorem pullbackPartial_hasCompactSupport {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) (i : Fin d) :
    HasCompactSupport (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (by simpa [HasCompactSupport] using hφ.2)
  exact (subset_tsupport _).trans (pullbackPartial_tsupport_subset φ i)

private theorem pullback_window_integral {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ : ℝ × GKEK.Phase d) (E : Set (ℝ × GKEK.Phase d))
    (hE : MeasurableSet E) (F : ℝ × GKEK.Phase d → ℝ)
    (hF : IntegrableOn F E volume) :
    (∫ z in ((fun z => GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation ρ hρ z)) ⁻¹' E),
        F (GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z)) ∂volume) =
      (ρ⁻¹ ^ (4 * d + 2)) * (∫ z in E, F z ∂volume) := by
  let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z)
  have hΦ : Measurable Φ := by
    fun_prop [GKEK.kolmogorovMul, GKEK.kineticDilation,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hmap := pullback_map_restrict ρ hρ z₀ E hE
  have hFmap : AEStronglyMeasurable F (Measure.map Φ (volume.restrict (Φ ⁻¹' E))) := by
    rw [hmap]
    exact hF.aestronglyMeasurable.mono_ac Measure.smul_absolutelyContinuous
  have hcomp := MeasureTheory.integral_map hΦ.aemeasurable hFmap
  calc
    (∫ z in Φ ⁻¹' E, F (Φ z) ∂volume) =
        ∫ y, F y ∂Measure.map Φ (volume.restrict (Φ ⁻¹' E)) := hcomp.symm
    _ = (ENNReal.ofReal (ρ⁻¹ ^ (4 * d + 2))).toReal *
        (∫ z in E, F z ∂volume) := by
      rw [hmap, integral_smul_measure, smul_eq_mul]
    _ = (ρ⁻¹ ^ (4 * d + 2)) * (∫ z in E, F z ∂volume) := by
      congr 1
      rw [ENNReal.toReal_ofReal]
      positivity


/-- The left pullback and the kinetic rescaling: transport a weak momentum-gradient representative
through the pullback on any open domain. -/
theorem pullbackWeakMomentumGradientOn {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ : ℝ × GKEK.Phase d) (U : Set (ℝ × GKEK.Phase d))
    (f : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn U f G) :
    let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
      GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z)
    GKEK.HasWeakMomentumGradientSpacetimeOn (Φ ⁻¹' U)
      (fun z => f (Φ z)) (fun z => ρ • G (Φ z)) := by
  let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z)
  let Uρ := U
  let U₁ := Φ ⁻¹' U
  let fρ : ℝ × GKEK.Phase d → ℝ := fun z => f (Φ z)
  let Gρ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => ρ • G (Φ z)
  rcases hweak with ⟨hUρ, hGmeas, hfLoc, hGLoc, hIBP⟩
  have hΦ : Measurable Φ := by
    fun_prop [GKEK.kolmogorovMul, GKEK.kineticDilation,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hpreU : Φ ⁻¹' Uρ = U₁ := by rfl
  have hU₁open : IsOpen U₁ := hUρ.preimage (pullbackMapHomeomorph ρ hρ z₀).continuous
  have hUρmeas : MeasurableSet Uρ := hUρ.measurableSet
  have hmap := pullback_map_restrict ρ hρ z₀ Uρ hUρmeas
  have hGmap : AEStronglyMeasurable G (Measure.map Φ
      (volume.restrict (Φ ⁻¹' Uρ))) := by
    rw [hmap]
    exact hGmeas.mono_ac Measure.smul_absolutelyContinuous
  have hGρmeas : AEStronglyMeasurable Gρ (volume.restrict U₁) := by
    have h := hGmap.comp_aemeasurable hΦ.aemeasurable
    change AEStronglyMeasurable (fun z => ρ • G (Φ z)) (volume.restrict U₁)
    exact h.const_smul ρ
  refine ⟨hU₁open, hGρmeas, ?_, ?_, ?_⟩
  · intro K hKcompact hKU₁
    let P := Φ '' K
    have hPcompact : IsCompact P := hKcompact.image
      (pullbackMapHomeomorph ρ hρ z₀).continuous
    have hPsub : P ⊆ Uρ := by
      rintro y ⟨x, hxK, rfl⟩
      have hxpre : x ∈ Φ ⁻¹' Uρ := by
        rw [hpreU]
        exact hKU₁ hxK
      exact hxpre
    have hfP : MemLp f 2 (volume.restrict P) := hfLoc P hPcompact hPsub
    have hPmeas : MeasurableSet P := hPcompact.measurableSet
    have hfpull := (pullbackMemLpTwo ρ hρ z₀ P hPmeas f hfP).1
    have hKsub : K ⊆ Φ ⁻¹' P := by
      intro x hxK
      exact ⟨x, hxK, rfl⟩
    exact hfpull.mono_measure (Measure.restrict_mono hKsub le_rfl)
  · intro K hKcompact hKU₁
    let P := Φ '' K
    have hPcompact : IsCompact P := hKcompact.image
      (pullbackMapHomeomorph ρ hρ z₀).continuous
    have hPsub : P ⊆ Uρ := by
      rintro y ⟨x, hxK, rfl⟩
      have hxpre : x ∈ Φ ⁻¹' Uρ := by
        rw [hpreU]
        exact hKU₁ hxK
      exact hxpre
    have hGonP : MemLp G 2 (volume.restrict P) := hGLoc P hPcompact hPsub
    have hPmeas : MeasurableSet P := hPcompact.measurableSet
    have hGpullP := (pullbackScaledMemLpPos ρ hρ z₀ P hPmeas G hGonP).1
    have hKsub : K ⊆ Φ ⁻¹' P := by
      intro x hxK
      exact ⟨x, hxK, rfl⟩
    exact hGpullP.mono_measure (Measure.restrict_mono hKsub le_rfl)
  · intro φ hφ hφU₁ i
    let S := tsupport φ
    let P := Φ '' S
    let ψ : ℝ × GKEK.Phase d → ℝ := fun y => φ (pullbackMapInv ρ hρ z₀ y)
    have hScompact : IsCompact S := by simpa [S, HasCompactSupport] using hφ.2
    have hPcompact : IsCompact P := hScompact.image
      (pullbackMapHomeomorph ρ hρ z₀).continuous
    have hSsub : S ⊆ U₁ := hφU₁
    have hPsub : P ⊆ Uρ := by
      rintro y ⟨x, hxS, rfl⟩
      have hxpre : x ∈ Φ ⁻¹' Uρ := by
        rw [hpreU]
        exact hSsub hxS
      exact hxpre
    have hPmeas : MeasurableSet P := hPcompact.measurableSet
    have htest := pullbackTest ρ hρ z₀ φ hφ
    have hψtest : GKEK.IsSmoothCompactTimePhaseTest ψ := by
      simpa [ψ] using htest.1
    have hψsupport : tsupport ψ = P := by
      calc
        tsupport ψ = pullbackMap ρ hρ z₀ '' tsupport φ := by
          simpa [ψ] using htest.2
        _ = P := by
          change pullbackMap ρ hρ z₀ '' tsupport φ = Φ '' tsupport φ
          rfl
    have hpartialCont := pullbackPartial_contDiff ψ hψtest.1 i
    have hpartialCompact := pullbackPartial_hasCompactSupport ψ hψtest i
    have hpartialLp : MemLp (fun y => GKEK.spacetimeMomentumPartial ψ i y)
        2 volume := hpartialCont.continuous.memLp_of_hasCompactSupport hpartialCompact
    have hψLp : MemLp ψ 2 volume :=
      hψtest.1.continuous.memLp_of_hasCompactSupport hψtest.2
    have hpartialP : MemLp (fun y => GKEK.spacetimeMomentumPartial ψ i y)
        2 (volume.restrict P) := hpartialLp.mono_measure Measure.restrict_le_self
    have hψP : MemLp ψ 2 (volume.restrict P) := hψLp.mono_measure Measure.restrict_le_self
    have hfP : MemLp f 2 (volume.restrict P) := hfLoc P hPcompact hPsub
    have hGP : MemLp G 2 (volume.restrict P) := hGLoc P hPcompact hPsub
    have hGcoordP : MemLp (fun y => G y i) 2 (volume.restrict P) := by
      let L : GKEK.Pos d →L[ℝ] ℝ :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
      have h := hGP.continuousLinearMap_comp L
      simpa [L, EuclideanSpace.proj, PiLp.proj_apply] using h
    have hleftL1 : MemLp (fun y => f y * GKEK.spacetimeMomentumPartial ψ i y)
        1 (volume.restrict P) :=
      MemLp.mul (hpqr := ENNReal.HolderConjugate.instTwoTwo) hfP hpartialP
    have hrightL1 : MemLp (fun y => G y i * ψ y) 1 (volume.restrict P) :=
      MemLp.mul (hpqr := ENNReal.HolderConjugate.instTwoTwo) hGcoordP hψP
    have hleftInt : IntegrableOn
        (fun y => f y * GKEK.spacetimeMomentumPartial ψ i y) P volume :=
      memLp_one_iff_integrable.mp hleftL1
    have hrightInt : IntegrableOn (fun y => G y i * ψ y) P volume :=
      memLp_one_iff_integrable.mp hrightL1
    have hweakEq := hIBP ψ hψtest (by rw [hψsupport]; exact hPsub) i
    have hweakEqP :
        (∫ y in P, f y * GKEK.spacetimeMomentumPartial ψ i y ∂volume) =
          -∫ y in P, G y i * ψ y ∂volume := by
      calc
        (∫ y in P, f y * GKEK.spacetimeMomentumPartial ψ i y ∂volume) =
            ∫ y in Uρ, f y * GKEK.spacetimeMomentumPartial ψ i y ∂volume := by
              symm
              apply MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
                hUρ.measurableSet hPsub
              intro y hy
              have hyψ : y ∉ tsupport ψ := by rw [hψsupport]; exact hy.2
              rw [pullbackPartial_zero_of_not_tsupport ψ y i hyψ]
              ring
        _ = -∫ y in Uρ, G y i * ψ y ∂volume := hweakEq
        _ = -∫ y in P, G y i * ψ y ∂volume := by
              congr 1
              apply MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
                hUρ.measurableSet hPsub
              intro y hy
              have hyψ : y ∉ tsupport ψ := by rw [hψsupport]; exact hy.2
              have hzero : ψ y = 0 := image_eq_zero_of_notMem_tsupport hyψ
              simp [hzero]
    have hsetpre : Φ ⁻¹' P = S := by
      rw [show P = Φ '' S by rfl]
      exact Set.preimage_image_eq _ (pullbackMapInjective ρ hρ z₀)
    have hleftCV := pullback_window_integral ρ hρ z₀ P hPmeas
      (fun y => f y * GKEK.spacetimeMomentumPartial ψ i y) hleftInt
    have hrightCV := pullback_window_integral ρ hρ z₀ P hPmeas
      (fun y => G y i * ψ y) hrightInt
    have hψcomp : ∀ z, ψ (Φ z) = φ z := by
      intro z
      change φ (pullbackMapInv ρ hρ z₀ (pullbackMap ρ hρ z₀ z)) = φ z
      rw [pullbackMapInv_left]
    have hpartialChain : ∀ z,
        GKEK.spacetimeMomentumPartial ψ i (Φ z) =
          ρ⁻¹ * GKEK.spacetimeMomentumPartial φ i z := by
      intro z
      simpa [ψ, Φ, pullbackMap] using pullbackMomentumPartial ρ hρ z₀ φ hφ.1 z i
    have hleftS :
        (∫ z in S, f (Φ z) * GKEK.spacetimeMomentumPartial ψ i (Φ z) ∂volume) =
          (ρ⁻¹ ^ (4 * d + 2)) *
            ∫ y in P, f y * GKEK.spacetimeMomentumPartial ψ i y ∂volume := by
      calc
        (∫ z in S, f (Φ z) * GKEK.spacetimeMomentumPartial ψ i (Φ z) ∂volume) =
            ∫ z in Φ ⁻¹' P, f (Φ z) * GKEK.spacetimeMomentumPartial ψ i (Φ z) ∂volume := by
              rw [hsetpre]
        _ = _ := by
          change (∫ z in (fun z => GKEK.kolmogorovMul z₀
            (GKEK.kineticDilation ρ hρ z)) ⁻¹' P,
            f (GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z)) *
              GKEK.spacetimeMomentumPartial ψ i
                (GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z)) ∂volume) = _
          exact hleftCV
    have hrightS :
        (∫ z in S, G (Φ z) i * ψ (Φ z) ∂volume) =
          (ρ⁻¹ ^ (4 * d + 2)) * ∫ y in P, G y i * ψ y ∂volume := by
      calc
        (∫ z in S, G (Φ z) i * ψ (Φ z) ∂volume) =
            ∫ z in Φ ⁻¹' P, G (Φ z) i * ψ (Φ z) ∂volume := by rw [hsetpre]
        _ = _ := by
          change (∫ z in (fun z => GKEK.kolmogorovMul z₀
            (GKEK.kineticDilation ρ hρ z)) ⁻¹' P,
            G (GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z)) i *
              ψ (GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z)) ∂volume) = _
          exact hrightCV
    have hleftS' :
        (∫ z in S, f (Φ z) * GKEK.spacetimeMomentumPartial φ i z ∂volume) =
          ρ * ((ρ⁻¹ ^ (4 * d + 2)) *
            ∫ y in P, f y * GKEK.spacetimeMomentumPartial ψ i y ∂volume) := by
      calc
        (∫ z in S, f (Φ z) * GKEK.spacetimeMomentumPartial φ i z ∂volume) =
            ρ * ∫ z in S, f (Φ z) *
              GKEK.spacetimeMomentumPartial ψ i (Φ z) ∂volume := by
                rw [← integral_const_mul]
                apply integral_congr_ae
                filter_upwards [] with z
                rw [hpartialChain]
                field_simp [ne_of_gt hρ]
        _ = ρ * ((ρ⁻¹ ^ (4 * d + 2)) *
              ∫ y in P, f y * GKEK.spacetimeMomentumPartial ψ i y ∂volume) := by
                rw [hleftS]
    have hrightS' :
        (∫ z in S, G (Φ z) i * φ z ∂volume) =
          (ρ⁻¹ ^ (4 * d + 2)) *
            ∫ y in P, G y i * ψ y ∂volume := by
      calc
        (∫ z in S, G (Φ z) i * φ z ∂volume) =
            ∫ z in S, G (Φ z) i * ψ (Φ z) ∂volume := by
              apply integral_congr_ae
              filter_upwards [] with z
              rw [hψcomp]
        _ = _ := hrightS
    have hSleftEq :
        (∫ z in S, f (Φ z) * GKEK.spacetimeMomentumPartial φ i z ∂volume) =
          -ρ * (∫ z in S, G (Φ z) i * φ z ∂volume) := by
      rw [hleftS']
      rw [hweakEqP, hrightS']
      ring
    have hleftU :
        (∫ z in U₁, fρ z * GKEK.spacetimeMomentumPartial φ i z ∂volume) =
          ∫ z in S, fρ z * GKEK.spacetimeMomentumPartial φ i z ∂volume := by
      apply MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        hU₁open.measurableSet hSsub
      intro z hz
      have hzφ : z ∉ tsupport φ := hz.2
      rw [pullbackPartial_zero_of_not_tsupport φ z i hzφ]
      ring
    have hrightU :
        (∫ z in U₁, Gρ z i * φ z ∂volume) =
          ∫ z in S, Gρ z i * φ z ∂volume := by
      apply MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        hU₁open.measurableSet hSsub
      intro z hz
      have hzφ : z ∉ tsupport φ := hz.2
      have hzero : φ z = 0 := image_eq_zero_of_notMem_tsupport hzφ
      simp [hzero]
    change (∫ z in U₁, fρ z * GKEK.spacetimeMomentumPartial φ i z ∂volume) =
      -∫ z in U₁, (Gρ z).ofLp i * φ z ∂volume
    rw [hleftU, hrightU]
    change (∫ z in S, f (Φ z) * GKEK.spacetimeMomentumPartial φ i z ∂volume) =
      -∫ z in S, (ρ • G (Φ z)).ofLp i * φ z ∂volume
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_assoc]
    rw [hSleftEq]
    rw [integral_const_mul]
    ring

/-- The left pullback and the kinetic rescaling: pull back a weak momentum-gradient representative
to the unit cylinder and identify its exact `L²` norm. -/
theorem pullbackWeakMomentumGradient {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ : ℝ × GKEK.Phase d) (f : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : MemLp G 2 (volume.restrict (GKEK.kineticCylinder ρ hρ z₀)))
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn
      (GKEK.kineticOpenCylinder ρ hρ z₀) f G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn
      (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0))
      (fun z => f (GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z)))
      (fun z => ρ • G (GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z))) ∧
    MemLp (fun z => ρ • G (GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation ρ hρ z))) 2
      (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0))) ∧
    (eLpNorm (fun z => ρ • G
      (GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z))) 2
      (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)))).toReal =
      ρ ^ (-(2 * (d : ℝ))) *
        (eLpNorm G 2 (volume.restrict (GKEK.kineticCylinder ρ hρ z₀))).toReal := by
  let Φ := pullbackMap ρ hρ z₀
  let Qρ := GKEK.kineticCylinder ρ hρ z₀
  let Q₁ := GKEK.kineticCylinder (d := d) 1 (by norm_num)
    (0, GKEK.Phase.mk 0 0)
  let Gρ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => ρ • G (Φ z)
  have hQρ : MeasurableSet Qρ := pullbackCylinderMeasurableSet ρ hρ z₀
  have hQ₁ : MeasurableSet Q₁ := pullbackCylinderMeasurableSet 1 (by norm_num) _
  have hpreQ := pullbackCylinderPreimage ρ hρ z₀
  have hGpull := pullbackScaledMemLpPos ρ hρ z₀ Qρ hQρ G hG
  have hGρQ : MemLp Gρ 2 (volume.restrict Q₁) := by
    simpa [Gρ, Φ, pullbackMap, Qρ, Q₁, hpreQ] using hGpull.1
  have hGρnorm : (eLpNorm Gρ 2 (volume.restrict Q₁)).toReal =
      ρ ^ (-(2 * (d : ℝ))) * (eLpNorm G 2 (volume.restrict Qρ)).toReal := by
    simpa [Gρ, Φ, pullbackMap, Qρ, Q₁, hpreQ] using hGpull.2
  have hweakρ := pullbackWeakMomentumGradientOn ρ hρ z₀
    (GKEK.kineticOpenCylinder ρ hρ z₀) f G hweak
  refine ⟨?_, ?_, ?_⟩
  · simpa only [pullbackMap, pullbackOpenCylinderPreimage ρ hρ z₀] using hweakρ
  · simpa [Gρ, Φ, pullbackMap, Qρ, Q₁, hpreQ] using hGρQ
  · simpa [Gρ, Φ, pullbackMap, Qρ, Q₁, hpreQ] using hGρnorm

private theorem pullbackIntegralScalar {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ : ℝ × GKEK.Phase d) (E U : Set (ℝ × GKEK.Phase d))
    (hE : MeasurableSet E) (F : ℝ × GKEK.Phase d → ℝ)
    (hF : IntegrableOn F E volume)
    (hpre : (fun z => GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation ρ hρ z)) ⁻¹' E = U)
    (k : ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (hg : ∀ z, g z = k * F (GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation ρ hρ z))) :
    (∫ z in U, g z ∂volume) =
      k * (ρ⁻¹ ^ (4 * d + 2)) * (∫ z in E, F z ∂volume) := by
  calc
    (∫ z in U, g z ∂volume) =
        k * (∫ z in U, F (GKEK.kolmogorovMul z₀
          (GKEK.kineticDilation ρ hρ z)) ∂volume) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with z
      exact hg z
    _ = k * ((ρ⁻¹ ^ (4 * d + 2)) * (∫ z in E, F z ∂volume)) := by
      rw [← hpre]
      rw [pullback_window_integral ρ hρ z₀ E hE F hF]
    _ = _ := by ring

/-- The left pullback and the kinetic rescaling: transport a fixed-gradient weak subsolution through
the kinetic pullback on any open domain. -/
theorem pullbackWeakSubsolutionOn {d : ℕ}
    (ρ : ℝ) (hρ : 0 < ρ) (z₀ : ℝ × GKEK.Phase d)
    (U : Set (ℝ × GKEK.Phase d))
    (lam Λ : ℝ) (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hsub : GKEK.WeakSubsolutionWithGradient U A B S f G) :
    let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
      GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z)
    GKEK.WeakSubsolutionWithGradient (Φ ⁻¹' U) (fun z => A (Φ z))
      (fun z => ρ • B (Φ z)) (fun z => ρ ^ 2 * S (Φ z))
      (fun z => f (Φ z)) (fun z => ρ • G (Φ z)) := by
  let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z)
  let Uρ := U
  let U₁ := Φ ⁻¹' U
  let fρ := fun z => f (Φ z)
  let Gρ := fun z => ρ • G (Φ z)
  let Aρ := fun z => A (Φ z)
  let Bρ := fun z => ρ • B (Φ z)
  let Sρ := fun z => ρ ^ 2 * S (Φ z)
  have hpreU : Φ ⁻¹' Uρ = U₁ := by rfl
  rcases hsub with ⟨hweak, hineq⟩
  have hUρopen : IsOpen Uρ := hweak.1
  have hUρmeas : MeasurableSet Uρ := hUρopen.measurableSet
  have hweakρ := pullbackWeakMomentumGradientOn ρ hρ z₀ U f G hweak
  change GKEK.WeakSubsolutionWithGradient U₁ Aρ Bρ Sρ fρ Gρ
  refine ⟨?_, ?_⟩
  · simpa [U₁, fρ, Gρ, Φ, pullbackMap] using hweakρ
  intro φ hφ hφU₁ hφnonneg
  let ψ := fun y => φ (pullbackMapInv ρ hρ z₀ y)
  have htest := pullbackTest ρ hρ z₀ φ hφ
  have hψtest : GKEK.IsSmoothCompactTimePhaseTest ψ := by simpa [ψ] using htest.1
  have hψsupport : tsupport ψ = Φ '' tsupport φ := by
    rw [htest.2]
    rfl
  have hψU : tsupport ψ ⊆ Uρ := by
    rw [hψsupport]
    rintro y ⟨z, hz, rfl⟩
    have : z ∈ Φ ⁻¹' Uρ := by rw [hpreU]; exact hφU₁ hz
    exact this
  have hψnonneg : ∀ y, 0 ≤ ψ y := by
    intro y
    exact hφnonneg (pullbackMapInv ρ hρ z₀ y)
  rcases hweak with ⟨hUweak, hGmeas, hfLoc, hGLoc, hIBP⟩
  have hK : IsCompact (tsupport ψ) := by
    simpa [HasCompactSupport] using hψtest.2
  have hfK : MemLp f 2 (volume.restrict (tsupport ψ)) := hfLoc _ hK hψU
  have hGK : MemLp G 2 (volume.restrict (tsupport ψ)) := hGLoc _ hK hψU
  have htransportInt := GKEK.Internal.Regularity.subsolutionTransportPairingIntegrable
    f ψ hψtest hfK
  have hpairInt := GKEK.Internal.Regularity.subsolutionPairingsIntegrableOn
    lam Λ A B S hcoef G ψ hψtest hGK
  have hsourceT : IntegrableOn
      (fun y => f y * GKEK.kineticTransport ψ y) Uρ volume :=
    htransportInt.integrableOn
  have hsourceD : IntegrableOn
      (fun y => inner ℝ (A y (G y)) (GKEK.gradP ψ y)) Uρ volume :=
    hpairInt.1.integrableOn
  have hsourceR : IntegrableOn
      (fun y => (inner ℝ (B y) (G y) + S y) * ψ y) Uρ volume :=
    hpairInt.2.integrableOn
  have hψΦ : ∀ z, ψ (Φ z) = φ z := by
    intro z
    change φ (pullbackMapInv ρ hρ z₀ (pullbackMap ρ hρ z₀ z)) = φ z
    rw [pullbackMapInv_left]
  have hTpoint : ∀ z, fρ z * GKEK.kineticTransport φ z =
      ρ ^ 2 * ((fun y => f y * GKEK.kineticTransport ψ y) (Φ z)) := by
    intro z
    change f (Φ z) * GKEK.kineticTransport φ z =
      ρ ^ 2 * (f (Φ z) * GKEK.kineticTransport
        (fun y => φ (pullbackMapInv ρ hρ z₀ y)) (pullbackMap ρ hρ z₀ z))
    rw [pullbackKineticTransport ρ hρ z₀ φ hφ.1 z]
    field_simp [ne_of_gt hρ]
  have hDpoint : ∀ z,
      inner ℝ (Aρ z (Gρ z)) (GKEK.gradP φ z) =
        ρ ^ 2 * ((fun y => inner ℝ (A y (G y)) (GKEK.gradP ψ y)) (Φ z)) := by
    intro z
    have hgp := pullbackGradP ρ hρ z₀ φ hφ.1 z
    change inner ℝ (A (Φ z) (ρ • G (Φ z))) (GKEK.gradP φ z) =
      ρ ^ 2 * inner ℝ (A (Φ z) (G (Φ z)))
        (GKEK.gradP (fun y => φ (pullbackMapInv ρ hρ z₀ y))
          (pullbackMap ρ hρ z₀ z))
    rw [map_smul, hgp]
    simp only [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    field_simp [ne_of_gt hρ]
  have hRpoint : ∀ z,
      (inner ℝ (Bρ z) (Gρ z) + Sρ z) * φ z =
        ρ ^ 2 * ((fun y => (inner ℝ (B y) (G y) + S y) * ψ y) (Φ z)) := by
    intro z
    simp only [Bρ, Gρ, Sρ]
    rw [hψΦ z]
    simp only [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    ring
  have hIT := pullbackIntegralScalar ρ hρ z₀ Uρ U₁ hUρmeas
    (fun y => f y * GKEK.kineticTransport ψ y) hsourceT hpreU
    (ρ ^ 2)
    (fun z => fρ z * GKEK.kineticTransport φ z) hTpoint
  have hID := pullbackIntegralScalar ρ hρ z₀ Uρ U₁ hUρmeas
    (fun y => inner ℝ (A y (G y)) (GKEK.gradP ψ y)) hsourceD hpreU
    (ρ ^ 2)
    (fun z => inner ℝ (Aρ z (Gρ z)) (GKEK.gradP φ z)) hDpoint
  have hIR := pullbackIntegralScalar ρ hρ z₀ Uρ U₁ hUρmeas
    (fun y => (inner ℝ (B y) (G y) + S y) * ψ y) hsourceR hpreU
    (ρ ^ 2)
    (fun z => (inner ℝ (Bρ z) (Gρ z) + Sρ z) * φ z) hRpoint
  have hsourceIneq := hineq ψ hψtest hψU hψnonneg
  rw [hIT, hID, hIR]
  have hscale : 0 < ρ ^ 2 * (ρ⁻¹ ^ (4 * d + 2)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hsourceIneq (le_of_lt hscale)]


private theorem pullbackWeakSubsolutionForward {d : ℕ}
    (ρ : ℝ) (hρ : 0 < ρ) (z₀ : ℝ × GKEK.Phase d)
    (lam Λ : ℝ) (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hsub : GKEK.WeakSubsolutionWithGradient
      (GKEK.kineticOpenCylinder ρ hρ z₀) A B S f G) :
    GKEK.WeakSubsolutionWithGradient
      (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0))
      (fun z => A (GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z)))
      (fun z => ρ • B (GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z)))
      (fun z => ρ ^ 2 * S (GKEK.kolmogorovMul z₀
        (GKEK.kineticDilation ρ hρ z)))
      (fun z => f (GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z)))
      (fun z => ρ • G (GKEK.kolmogorovMul z₀
        (GKEK.kineticDilation ρ hρ z))) := by
  have h := pullbackWeakSubsolutionOn ρ hρ z₀
    (GKEK.kineticOpenCylinder ρ hρ z₀) lam Λ A B S f hcoef G hsub
  simpa only [pullbackMap, pullbackOpenCylinderPreimage ρ hρ z₀] using h

private theorem pullbackMapInv_inverseCenter {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ : ℝ × GKEK.Phase d) :
    pullbackMapInv ρ hρ z₀ =
      pullbackMap ρ⁻¹ (by positivity)
        (GKEK.kineticDilation ρ⁻¹ (by positivity) (GKEK.kolmogorovInv z₀)) := by
  funext z
  change GKEK.kineticDilation ρ⁻¹ (by positivity)
      (GKEK.kolmogorovMul (GKEK.kolmogorovInv z₀) z) =
    GKEK.kolmogorovMul
      (GKEK.kineticDilation ρ⁻¹ (by positivity) (GKEK.kolmogorovInv z₀))
      (GKEK.kineticDilation ρ⁻¹ (by positivity) z)
  exact (cylinders ρ⁻¹ (by positivity) (GKEK.kolmogorovInv z₀)).1 _ _

private theorem pullbackInverseWeakSubsolution {d : ℕ}
    (ρ : ℝ) (hρ : 0 < ρ) (z₀ : ℝ × GKEK.Phase d)
    (lam Λ : ℝ) (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (hcoefρ : GKEK.Internal.Regularity.CoefficientClass lam Λ
      (fun z => A (pullbackMap ρ hρ z₀ z))
      (fun z => ρ • B (pullbackMap ρ hρ z₀ z))
      (fun z => ρ ^ 2 * S (pullbackMap ρ hρ z₀ z)))
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn
      (GKEK.kineticOpenCylinder ρ hρ z₀) f G)
    (hsubρ : GKEK.WeakSubsolutionWithGradient
      (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0))
      (fun z => A (pullbackMap ρ hρ z₀ z))
      (fun z => ρ • B (pullbackMap ρ hρ z₀ z))
      (fun z => ρ ^ 2 * S (pullbackMap ρ hρ z₀ z))
      (fun z => f (pullbackMap ρ hρ z₀ z))
      (fun z => ρ • G (pullbackMap ρ hρ z₀ z))) :
    GKEK.WeakSubsolutionWithGradient
      (GKEK.kineticOpenCylinder ρ hρ z₀) A B S f G := by
  let σ := ρ⁻¹
  have hσ : 0 < σ := inv_pos.mpr hρ
  let z₁ := GKEK.kineticDilation σ hσ (GKEK.kolmogorovInv z₀)
  let Ψ := pullbackMap σ hσ z₁
  let Uρ := GKEK.kineticOpenCylinder ρ hρ z₀
  let U₁ := GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
    (0, GKEK.Phase.mk 0 0)
  let Φ := pullbackMap ρ hρ z₀
  have hmap : ∀ x, Ψ x = pullbackMapInv ρ hρ z₀ x := by
    intro x
    have h := congrFun (pullbackMapInv_inverseCenter ρ hρ z₀) x
    simpa [Ψ, z₁, σ] using h.symm
  have hmapInv : ∀ x, pullbackMapInv σ hσ z₁ x = Φ x := by
    intro x
    have hleft : Ψ (pullbackMapInv σ hσ z₁ x) = x :=
      pullbackMapInv_right σ hσ z₁ x
    have hright : Ψ (Φ x) = x := by
      calc
        Ψ (Φ x) = pullbackMapInv ρ hρ z₀ (Φ x) := hmap (Φ x)
        _ = x := pullbackMapInv_left ρ hρ z₀ x
    apply pullbackMapInjective σ hσ z₁
    exact hleft.trans hright.symm
  have hΦΨ : ∀ x, Φ (Ψ x) = x := by
    intro x
    rw [hmap]
    exact pullbackMapInv_right ρ hρ z₀ x
  have hΨΦ : ∀ x, Ψ (Φ x) = x := by
    intro x
    rw [hmap]
    exact pullbackMapInv_left ρ hρ z₀ x
  have hpreForward : Φ ⁻¹' Uρ = U₁ := by
    change (fun x => GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation ρ hρ x)) ⁻¹' Uρ = U₁
    exact pullbackOpenCylinderPreimage ρ hρ z₀
  have hpreUρ : Ψ ⁻¹' U₁ = Uρ := by
    ext x
    change Ψ x ∈ U₁ ↔ x ∈ Uρ
    constructor
    · intro hx
      have hx' : Ψ x ∈ Φ ⁻¹' Uρ := by rw [hpreForward]; exact hx
      change Φ (Ψ x) ∈ Uρ at hx'
      simpa [hΦΨ x] using hx'
    · intro hx
      have hx' : Φ (Ψ x) ∈ Uρ := by simpa [hΦΨ x] using hx
      have hx'' : Ψ x ∈ Φ ⁻¹' Uρ := hx'
      simpa [hpreForward] using hx''
  have hU₁open : IsOpen U₁ := pullbackOpenCylinder_isOpen 1 (by norm_num) _
  have hU₁meas : MeasurableSet U₁ := hU₁open.measurableSet
  have hUρopen : IsOpen Uρ := pullbackOpenCylinder_isOpen ρ hρ z₀
  rcases hsubρ with ⟨⟨_hU, _hGmeas, hfLoc, hGρLoc, _hIBP⟩, hineqρ⟩
  refine ⟨hweak, ?_⟩
  intro φ hφ hφU hφnonneg
  let ψ := fun x => φ (pullbackMapInv σ hσ z₁ x)
  have htest := pullbackTest σ hσ z₁ φ hφ
  have hψtest : GKEK.IsSmoothCompactTimePhaseTest ψ := by simpa [ψ] using htest.1
  have hψsupport : tsupport ψ = Ψ '' tsupport φ := by simpa [ψ, Ψ] using htest.2
  have hψU : tsupport ψ ⊆ U₁ := by
    rw [hψsupport]
    rintro x ⟨y, hy, rfl⟩
    have : y ∈ Ψ ⁻¹' U₁ := by rw [hpreUρ]; exact hφU hy
    exact this
  have hK : IsCompact (tsupport ψ) := by
    simpa [HasCompactSupport] using hψtest.2
  have hfK : MemLp (fun x => f (Φ x)) 2 (volume.restrict (tsupport ψ)) :=
    hfLoc _ hK hψU
  have hGρK : MemLp (fun x => ρ • G (Φ x)) 2
      (volume.restrict (tsupport ψ)) := hGρLoc _ hK hψU
  have htransportInt := GKEK.Internal.Regularity.subsolutionTransportPairingIntegrable
    (fun x => f (Φ x)) ψ hψtest hfK
  have hpairInt := GKEK.Internal.Regularity.subsolutionPairingsIntegrableOn
    lam Λ (fun x => A (Φ x)) (fun x => ρ • B (Φ x))
    (fun x => ρ ^ 2 * S (Φ x)) hcoefρ (fun x => ρ • G (Φ x)) ψ hψtest hGρK
  have htargetT : IntegrableOn
      (fun x => f (Φ x) * GKEK.kineticTransport ψ x) U₁ volume := by
    exact htransportInt.integrableOn
  have htargetD : IntegrableOn
      (fun x => inner ℝ (A (Φ x) (ρ • G (Φ x))) (GKEK.gradP ψ x)) U₁ volume := by
    exact hpairInt.1.integrableOn
  have htargetR : IntegrableOn
      (fun x => (inner ℝ (ρ • B (Φ x)) (ρ • G (Φ x)) +
        ρ ^ 2 * S (Φ x)) * ψ x) U₁ volume := by
    exact hpairInt.2.integrableOn
  have hψΨ : ∀ y, ψ (Ψ y) = φ y := by
    intro y
    change φ (pullbackMapInv σ hσ z₁ (pullbackMap σ hσ z₁ y)) = φ y
    rw [pullbackMapInv_left]
  have hTpoint : ∀ y,
      f y * GKEK.kineticTransport φ y =
        (ρ⁻¹) ^ 2 * ((fun x => f (Φ x) * GKEK.kineticTransport ψ x) (Ψ y)) := by
    intro y
    change f y * GKEK.kineticTransport φ y =
      (ρ⁻¹) ^ 2 * (f (Φ (Ψ y)) * GKEK.kineticTransport
        (fun x => φ (pullbackMapInv σ hσ z₁ x)) (pullbackMap σ hσ z₁ y))
    rw [hΦΨ y, pullbackKineticTransport σ hσ z₁ φ hφ.1 y]
    simp only [σ, inv_inv]
    field_simp [ne_of_gt hρ]
  have hDpoint : ∀ y,
      inner ℝ (A y (G y)) (GKEK.gradP φ y) =
        (ρ⁻¹) ^ 2 * ((fun x => inner ℝ (A (Φ x) (ρ • G (Φ x)))
          (GKEK.gradP ψ x)) (Ψ y)) := by
    intro y
    have hgp := pullbackGradP σ hσ z₁ φ hφ.1 y
    change inner ℝ (A y (G y)) (GKEK.gradP φ y) =
      (ρ⁻¹) ^ 2 * inner ℝ (A (Φ (Ψ y)) (ρ • G (Φ (Ψ y))))
        (GKEK.gradP (fun x => φ (pullbackMapInv σ hσ z₁ x)) (pullbackMap σ hσ z₁ y))
    rw [hΦΨ y, hgp]
    rw [map_smul]
    simp only [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    simp only [σ, inv_inv]
    field_simp [ne_of_gt hρ]
  have hRpoint : ∀ y,
      (inner ℝ (B y) (G y) + S y) * φ y =
        (ρ⁻¹) ^ 2 * ((fun x =>
          (inner ℝ (ρ • B (Φ x)) (ρ • G (Φ x)) + ρ ^ 2 * S (Φ x)) * ψ x)
            (Ψ y)) := by
    intro y
    simp only [hΦΨ y, hψΨ y]
    simp only [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    field_simp [ne_of_gt hρ]
  have hIT := pullbackIntegralScalar σ hσ z₁ U₁ Uρ hU₁meas
    (fun x => f (Φ x) * GKEK.kineticTransport ψ x)
    htargetT hpreUρ ((ρ⁻¹) ^ 2)
    (fun y => f y * GKEK.kineticTransport φ y) hTpoint
  have hID := pullbackIntegralScalar σ hσ z₁ U₁ Uρ hU₁meas
    (fun x => inner ℝ (A (Φ x) (ρ • G (Φ x))) (GKEK.gradP ψ x))
    htargetD hpreUρ ((ρ⁻¹) ^ 2)
    (fun y => inner ℝ (A y (G y)) (GKEK.gradP φ y)) hDpoint
  have hIR := pullbackIntegralScalar σ hσ z₁ U₁ Uρ hU₁meas
    (fun x => (inner ℝ (ρ • B (Φ x)) (ρ • G (Φ x)) +
      ρ ^ 2 * S (Φ x)) * ψ x)
    htargetR hpreUρ ((ρ⁻¹) ^ 2)
    (fun y => (inner ℝ (B y) (G y) + S y) * φ y) hRpoint
  have hψeval : ∀ x, ψ x = φ (Φ x) := by
    intro x
    change φ (pullbackMapInv σ hσ z₁ x) = φ (Φ x)
    rw [hmapInv]
  have hineq := hineqρ ψ hψtest hψU (by
    intro x
    rw [hψeval x]
    exact hφnonneg (Φ x))
  rw [hIT, hID, hIR]
  have hscale : 0 < (ρ⁻¹) ^ 2 * (σ⁻¹ ^ (4 * d + 2)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hineq (le_of_lt hscale)]

private theorem pullbackWeakSubsolutionIff {d : ℕ}
    (ρ : ℝ) (hρ : 0 < ρ) (z₀ : ℝ × GKEK.Phase d)
    (lam Λ : ℝ) (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (hH : GKEK.IsKineticCylinderH ρ hρ z₀ f) :
    GKEK.IsWeakSubsolution (GKEK.kineticOpenCylinder ρ hρ z₀) A B S f ↔
      GKEK.IsWeakSubsolution
        (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0))
        (fun z => A (pullbackMap ρ hρ z₀ z))
        (fun z => ρ • B (pullbackMap ρ hρ z₀ z))
        (fun z => ρ ^ 2 * S (pullbackMap ρ hρ z₀ z))
        (fun z => f (pullbackMap ρ hρ z₀ z)) := by
  rcases hH with ⟨G₀, hf, hG₀, hweak₀⟩
  let Φ := pullbackMap ρ hρ z₀
  let Uρ := GKEK.kineticOpenCylinder ρ hρ z₀
  let U₁ := GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
    (0, GKEK.Phase.mk 0 0)
  let fρ := fun z => f (Φ z)
  let Gρ := fun z => ρ • G₀ (Φ z)
  let Aρ := fun z => A (Φ z)
  let Bρ := fun z => ρ • B (Φ z)
  let Sρ := fun z => ρ ^ 2 * S (Φ z)
  have hweakρ := pullbackWeakMomentumGradient ρ hρ z₀ f G₀ hG₀ hweak₀
  have hcoefρ := pullbackCoefficientClass lam Λ ρ hρ z₀ A B S hcoef
  have hUρ : IsOpen Uρ := pullbackOpenCylinder_isOpen ρ hρ z₀
  have hU₁ : IsOpen U₁ := pullbackOpenCylinder_isOpen 1 (by norm_num) _
  change GKEK.IsWeakSubsolution Uρ A B S f ↔
    GKEK.IsWeakSubsolution U₁ Aρ Bρ Sρ fρ
  constructor
  · intro hsub
    have hfixed := pullbackSubsolutionUseGradient Uρ hUρ A B S f G₀ hweak₀ hsub
    have hforward := pullbackWeakSubsolutionForward ρ hρ z₀ lam Λ A B S f
      hcoef G₀ hfixed
    exact ⟨Gρ, by simpa [Gρ, fρ, Aρ, Bρ, Sρ, Φ, pullbackMap, U₁] using hforward⟩
  · intro hsubρ
    have hfixedρ := pullbackSubsolutionUseGradient U₁ hU₁ Aρ Bρ Sρ fρ Gρ
      hweakρ.1 hsubρ
    have hback := pullbackInverseWeakSubsolution ρ hρ z₀ lam
      (max Λ (ρ * Λ)) A B S f hcoefρ G₀ hweak₀ hfixedρ
    exact ⟨G₀, by simpa [Gρ, fρ, Aρ, Bρ, Sρ, Φ, pullbackMap, Uρ, U₁] using hback⟩

private theorem pullbackWeakSupersolutionIff {d : ℕ}
    (ρ : ℝ) (hρ : 0 < ρ) (z₀ : ℝ × GKEK.Phase d)
    (lam Λ : ℝ) (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (hH : GKEK.IsKineticCylinderH ρ hρ z₀ f) :
    GKEK.IsWeakSupersolution (GKEK.kineticOpenCylinder ρ hρ z₀) A B S f ↔
      GKEK.IsWeakSupersolution
        (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0))
        (fun z => A (pullbackMap ρ hρ z₀ z))
        (fun z => ρ • B (pullbackMap ρ hρ z₀ z))
        (fun z => ρ ^ 2 * S (pullbackMap ρ hρ z₀ z))
        (fun z => f (pullbackMap ρ hρ z₀ z)) := by
  let Φ := pullbackMap ρ hρ z₀
  let Uρ := GKEK.kineticOpenCylinder ρ hρ z₀
  let U₁ := GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
    (0, GKEK.Phase.mk 0 0)
  let fρ := fun z => f (Φ z)
  let Aρ := fun z => A (Φ z)
  let Bρ := fun z => ρ • B (Φ z)
  let Sρ := fun z => ρ ^ 2 * S (Φ z)
  have hHneg : GKEK.IsKineticCylinderH ρ hρ z₀ (fun z => -f z) := by
    rcases hH with ⟨G, hf, hG, hweak⟩
    exact ⟨fun z => -G z, hf.neg, hG.neg,
      pullbackWeakGradientNeg (GKEK.kineticOpenCylinder ρ hρ z₀) f G hweak⟩
  have hcoefNeg := pullbackCoefficientNegSource lam Λ A B S hcoef
  have hsubIff := pullbackWeakSubsolutionIff ρ hρ z₀ lam Λ A B
    (fun z => -S z) (fun z => -f z) hcoefNeg hHneg
  calc
    GKEK.IsWeakSupersolution Uρ A B S f ↔
        GKEK.IsWeakSubsolution Uρ A B (fun z => -S z) (fun z => -f z) :=
      pullbackWeakSupersolutionIffNegSubsolution Uρ A B S f
    _ ↔ GKEK.IsWeakSubsolution U₁ Aρ Bρ (fun z => -Sρ z) (fun z => -fρ z) := by
      simpa [Uρ, U₁, Aρ, Bρ, Sρ, fρ, Φ, pullbackMap, mul_neg] using hsubIff
    _ ↔ GKEK.IsWeakSupersolution U₁ Aρ Bρ Sρ fρ :=
      (pullbackWeakSupersolutionIffNegSubsolution U₁ Aρ Bρ Sρ fρ).symm

/-- The left pullback and the kinetic rescaling: package the function and weak-gradient cylinder
pullbacks with one fixed source witness and its fixed scaled representative on the unit cylinder. -/
theorem pullbackCylinderH {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ : ℝ × GKEK.Phase d) (f : ℝ × GKEK.Phase d → ℝ)
    (hH : GKEK.IsKineticCylinderH ρ hρ z₀ f) :
    let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
      GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z)
    let fρ : ℝ × GKEK.Phase d → ℝ := fun z => f (Φ z)
    MemLp f 2 (volume.restrict (GKEK.kineticCylinder ρ hρ z₀)) ∧
    MemLp fρ 2 (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0))) ∧
    (eLpNorm fρ 2
      (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)))).toReal =
      ρ ^ (-(2 * (d : ℝ) + 1)) *
        (eLpNorm f 2 (volume.restrict (GKEK.kineticCylinder ρ hρ z₀))).toReal ∧
    (∃ G₀ Gρ : ℝ × GKEK.Phase d → GKEK.Pos d,
      GKEK.HasWeakMomentumGradientSpacetimeOn (GKEK.kineticOpenCylinder ρ hρ z₀) f G₀ ∧
      MemLp G₀ 2 (volume.restrict (GKEK.kineticCylinder ρ hρ z₀)) ∧
      GKEK.HasWeakMomentumGradientSpacetimeOn
        (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)) fρ Gρ ∧
      MemLp Gρ 2 (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0))) ∧
      (∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)), Gρ z = ρ • G₀ (Φ z)) ∧
      (eLpNorm Gρ 2
        (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)))).toReal =
        ρ ^ (-(2 * (d : ℝ))) *
          (eLpNorm G₀ 2 (volume.restrict (GKEK.kineticCylinder ρ hρ z₀))).toReal ∧
      GKEK.IsKineticCylinderH (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0) fρ) := by
  have hL2 := pullbackCylinderL2 ρ hρ z₀ f hH
  dsimp only
  rcases hH with ⟨G₀, hf, hG₀, hweak₀⟩
  let fρ : ℝ × GKEK.Phase d → ℝ := fun z =>
    f (GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z))
  let Gρ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    ρ • G₀ (GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z))
  have hgrad := pullbackWeakMomentumGradient ρ hρ z₀ f G₀ hG₀ hweak₀
  refine ⟨hf, ?_, ?_, ⟨G₀, Gρ, hweak₀, hG₀, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa [fρ] using hL2.2.1
  · simpa [fρ] using hL2.2.2
  · simpa [Gρ, fρ] using hgrad.1
  · simpa [Gρ] using hgrad.2.1
  · filter_upwards with z
    rfl
  · simpa [Gρ] using hgrad.2.2
  · exact ⟨Gρ, hL2.2.1, hgrad.2.1, hgrad.1⟩

/-- The left pullback and the kinetic rescaling: volume and normalized-integral transport on an
arbitrary measurable positive finite window, assuming integrability on the window and its pullback.
-/
theorem pullbackWindowAverage {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ : ℝ × GKEK.Phase d) (E : Set (ℝ × GKEK.Phase d))
    (hE : MeasurableSet E) (hEpos : 0 < (volume E).toReal)
    (hEfinite : volume E < ⊤) (F : ℝ × GKEK.Phase d → ℝ)
    (hF : IntegrableOn F E volume)
    (_hFρ : IntegrableOn (fun z => F (GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation ρ hρ z)))
      ((fun z => GKEK.kolmogorovMul z₀
        (GKEK.kineticDilation ρ hρ z)) ⁻¹' E) volume) :
    let Eρ := (fun z => GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation ρ hρ z)) ⁻¹' E
    MeasurableSet Eρ ∧ 0 < (volume Eρ).toReal ∧ volume Eρ < ⊤ ∧
      (∫ z in E, F z ∂volume) / (volume E).toReal =
        (∫ z in Eρ, F (GKEK.kolmogorovMul z₀
          (GKEK.kineticDilation ρ hρ z)) ∂volume) / (volume Eρ).toReal := by
  let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z)
  let Eρ := Φ ⁻¹' E
  have hΦ : Measurable Φ := by
    fun_prop [GKEK.kolmogorovMul, GKEK.kineticDilation,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hPreVol := pullbackPreimageVolume ρ hρ z₀ E hE
  have hEvolpos : 0 < volume E := (ENNReal.toReal_pos_iff.mp hEpos).1
  have hPrePos : 0 < volume Eρ := by
    rw [hPreVol]
    exact ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity)))
      (ne_of_gt hEvolpos)
  have hPreFinite : volume Eρ < ⊤ := by
    rw [hPreVol]
    exact ENNReal.mul_lt_top (ENNReal.ofReal_lt_top) hEfinite
  have hPreRealPos : 0 < (volume Eρ).toReal :=
    ENNReal.toReal_pos hPrePos.ne' hPreFinite.ne
  have hPreReal : (volume Eρ).toReal =
      (ρ⁻¹ ^ (4 * d + 2)) * (volume E).toReal := by
    rw [hPreVol, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (le_of_lt (by positivity))]
  have hInt := pullback_window_integral ρ hρ z₀ E hE F hF
  have hscale : 0 < ρ⁻¹ ^ (4 * d + 2) := by positivity
  have hden : (volume E).toReal ≠ 0 := ne_of_gt hEpos
  refine ⟨hE.preimage hΦ, hPreRealPos, hPreFinite, ?_⟩
  change (∫ z in E, F z ∂volume) / (volume E).toReal =
    (∫ z in Eρ, F (Φ z) ∂volume) / (volume Eρ).toReal
  rw [hPreReal]
  field_simp [hden, ne_of_gt hscale]
  rw [hInt]
  ring

private theorem pullbackUnitCylinderVolume {d : ℕ} :
    0 < volume (GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)) ∧
      volume (GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)) < ⊤ := by
  let z₀ : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 0)
  let Q : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder 1 (by norm_num) z₀
  have hbounded : Bornology.IsBounded Q := by
    apply Metric.isBounded_iff.mpr
    refine ⟨4, ?_⟩
    intro x hx y hy
    have hmem (w : ℝ × GKEK.Phase d) (hw : w ∈ Q) :
        -1 < w.1 ∧ w.1 ≤ 0 ∧ ‖w.2.q‖ < 1 ∧ ‖w.2.p‖ < 1 := by
      simpa [Q, z₀, GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
        GKEK.Phase.mk, WithLp.ofLp_toLp] using hw
    have hnorm (w : ℝ × GKEK.Phase d) (hw : w ∈ Q) : ‖w‖ ≤ 2 := by
      have hw' := hmem w hw
      have ht : |w.1| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      have hdecomp : w.2 = WithLp.toLp 2 (w.2.q, (0 : GKEK.Pos d)) +
          WithLp.toLp 2 ((0 : GKEK.Pos d), w.2.p) := by
        apply WithLp.ofLp_injective 2
        simp only [WithLp.ofLp_add, GKEK.Phase.q, GKEK.Phase.p]
        ext <;> simp
      have hp : ‖w.2‖ ≤ 2 := by
        calc
          ‖w.2‖ = ‖WithLp.toLp 2 (w.2.q, (0 : GKEK.Pos d)) +
              WithLp.toLp 2 ((0 : GKEK.Pos d), w.2.p)‖ := by rw [← hdecomp]
          _ ≤ ‖WithLp.toLp 2 (w.2.q, (0 : GKEK.Pos d))‖ +
              ‖WithLp.toLp 2 ((0 : GKEK.Pos d), w.2.p)‖ := norm_add_le _ _
          _ = ‖w.2.q‖ + ‖w.2.p‖ := by simp
          _ ≤ 2 := by linarith
      rw [Prod.norm_def, Real.norm_eq_abs]
      exact max_le_iff.mpr ⟨ht.trans (by norm_num), hp⟩
    calc
      dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
      _ = ‖x‖ + ‖y‖ := by simp [dist_eq_norm]
      _ ≤ 4 := by linarith [hnorm x hx, hnorm y hy]
  have hfinite : volume Q < ⊤ := hbounded.measure_lt_top
  let U : Set (ℝ × GKEK.Phase d) := GKEK.kineticOpenCylinder 1 (by norm_num) z₀
  have hopen : IsOpen U := pullbackOpenCylinder_isOpen 1 (by norm_num) z₀
  have hpoint : (- (1 / 2 : ℝ), GKEK.Phase.mk 0 0) ∈ U := by
    norm_num [U, z₀, GKEK.kineticOpenCylinder, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p]
  have hUpos : 0 < volume U := hopen.measure_pos volume ⟨_, hpoint⟩
  have hUQ : U ⊆ Q := pullbackOpenCylinder_subset_closed 1 (by norm_num) z₀
  have hpos : 0 < volume Q := hUpos.trans_le (measure_mono hUQ)
  exact ⟨hpos, hfinite⟩

private theorem pullbackCylinderRadiusMono {d : ℕ} (r R : ℝ)
    (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R)
    (z₀ : ℝ × GKEK.Phase d) :
    GKEK.kineticCylinder r hr z₀ ⊆ GKEK.kineticCylinder R hR z₀ := by
  intro z hz
  simp only [GKEK.kineticCylinder, Set.mem_ofPred_eq] at hz ⊢
  rcases hz with ⟨ht, htop, hq, hp⟩
  refine ⟨?_, htop, ?_, ?_⟩
  · nlinarith [sq_nonneg (R - r)]
  · exact lt_of_lt_of_le hq (by nlinarith [sq_nonneg (R - r)])
  · exact lt_of_lt_of_le hp hrR

private theorem pullbackCylinderAEPullback {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ : ℝ × GKEK.Phase d) (r : ℝ) (hr : 0 < r)
    (P : ℝ × GKEK.Phase d → Prop) :
    (∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr z₀), P z) ↔
      ∀ᵐ z ∂volume.restrict
        (GKEK.kineticCylinder (r / ρ) (by positivity) (0, GKEK.Phase.mk 0 0)),
          P (pullbackMap ρ hρ z₀ z) := by
  let Qcenter := GKEK.kineticCylinder r hr z₀
  let Qpull : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (r / ρ) (by positivity)
    (0, GKEK.Phase.mk 0 0)
  let Φ := pullbackMap ρ hρ z₀
  let μ := volume.restrict Qcenter
  let ν := volume.restrict Qpull
  let c : ℝ≥0∞ := ENNReal.ofReal (ρ⁻¹ ^ (4 * d + 2))
  have hQmeas : MeasurableSet Qcenter := pullbackCylinderMeasurableSet r hr z₀
  have hpre : Φ ⁻¹' Qcenter = Qpull :=
    pullbackCylinderPreimageScale ρ r hρ hr z₀
  have hmap : Measure.map Φ ν = c • μ := by
    have hm₀ := pullback_map_restrict ρ hρ z₀ Qcenter hQmeas
    change Measure.map (pullbackMap ρ hρ z₀)
        (volume.restrict (pullbackMap ρ hρ z₀ ⁻¹' Qcenter)) =
      ENNReal.ofReal (ρ⁻¹ ^ (4 * d + 2)) • volume.restrict Qcenter at hm₀
    rw [hpre] at hm₀
    simpa [Φ, μ, ν, c] using hm₀
  have hc : c ≠ 0 := by
    change ENNReal.ofReal (ρ⁻¹ ^ (4 * d + 2)) ≠ 0
    exact (ENNReal.ofReal_pos.mpr (pow_pos (inv_pos.mpr hρ) _)).ne'
  let e : (ℝ × GKEK.Phase d) ≃ᵐ (ℝ × GKEK.Phase d) :=
    (pullbackMapHomeomorph ρ hρ z₀).toMeasurableEquiv
  have hqp : QuasiMeasurePreserving e ν (c • μ) := by
    refine ⟨e.measurable.aemeasurable, ?_⟩
    change Measure.map Φ ν ≪ c • μ
    rw [hmap]
  have hinv : QuasiMeasurePreserving e.symm (c • μ) ν := by
    rw [← hmap]
    exact MeasurableEquiv.quasiMeasurePreserving_symm ν e
  change (∀ᵐ z ∂μ, P z) ↔ ∀ᵐ z ∂ν, P (e z)
  constructor
  · intro hP
    have hP' : ∀ᵐ z ∂c • μ, P z :=
      (Measure.ae_ennreal_smul_measure_iff hc).2 hP
    exact hqp.tendsto_ae hP'
  · intro hP
    have hP' : ∀ᵐ z ∂c • μ, P (e (e.symm z)) := hinv.tendsto_ae hP
    have hP'' : ∀ᵐ z ∂c • μ, P z := by
      filter_upwards [hP'] with z hz
      simpa using hz
    exact (Measure.ae_ennreal_smul_measure_iff hc).1 hP''

private theorem pullbackSmallCylinderPackage {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ : ℝ × GKEK.Phase d) (f : ℝ × GKEK.Phase d → ℝ)
    (hf : MemLp f 2 (volume.restrict (GKEK.kineticCylinder ρ hρ z₀)))
    (hfρ : MemLp (fun z => f (pullbackMap ρ hρ z₀ z)) 2
      (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)))) :
    ∀ r : ℝ, (hr : 0 < r) → (hrρ : r ≤ ρ) →
      let Qcenter := GKEK.kineticCylinder r hr z₀
      let Qpull := GKEK.kineticCylinder (r / ρ) (by positivity)
        (0, GKEK.Phase.mk 0 0)
      IntegrableOn f Qcenter volume ∧
      IntegrableOn (fun z => f (pullbackMap ρ hρ z₀ z)) Qpull volume ∧
      0 < (volume Qcenter).toReal ∧ 0 < (volume Qpull).toReal ∧
      volume Qcenter < ⊤ ∧ volume Qpull < ⊤ ∧
      (∫ z in Qcenter, f z ∂volume) / (volume Qcenter).toReal =
        (∫ z in Qpull, f (pullbackMap ρ hρ z₀ z) ∂volume) / (volume Qpull).toReal ∧
      (∀ b : ℝ,
        ((∀ᵐ z ∂volume.restrict Qcenter, f z ≤ b) ↔
          (∀ᵐ z ∂volume.restrict Qpull, f (pullbackMap ρ hρ z₀ z) ≤ b))) ∧
      ∀ b : ℝ,
        ((∀ᵐ z ∂volume.restrict Qcenter, b ≤ f z) ↔
          (∀ᵐ z ∂volume.restrict Qpull, b ≤ f (pullbackMap ρ hρ z₀ z))) := by
  intro r hr hrρ
  let Qcenter := GKEK.kineticCylinder r hr z₀
  let s := r / ρ
  let Qpull : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder s (by positivity)
    (0, GKEK.Phase.mk 0 0)
  have hs : 0 < s := div_pos hr hρ
  have hsρ : s ≤ 1 := (div_le_one hρ).2 hrρ
  have hcenterSub : Qcenter ⊆ GKEK.kineticCylinder ρ hρ z₀ :=
    pullbackCylinderRadiusMono r ρ hr hρ hrρ z₀
  have hpullSub : Qpull ⊆ GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) := by
    exact pullbackCylinderRadiusMono s 1 hs (by norm_num) hsρ _
  have hunit := pullbackUnitCylinderVolume (d := d)
  have hρvolume : volume (GKEK.kineticCylinder ρ hρ z₀) < ⊤ := by
    rw [(cylinders ρ hρ z₀).2.2.2]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hunit.2
  have h1volume : volume (GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)) < ⊤ := hunit.2
  set_option linter.style.haveILetI false in
  letI instPullbackSourceCylinderFinite :
      IsFiniteMeasure (volume.restrict (GKEK.kineticCylinder ρ hρ z₀)) :=
    (isFiniteMeasure_restrict).2 hρvolume.ne
  set_option linter.style.haveILetI false in
  letI instPullbackUnitCylinderFinite :
      IsFiniteMeasure (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0))) := (isFiniteMeasure_restrict).2 h1volume.ne
  have hIfull : Integrable f (volume.restrict (GKEK.kineticCylinder ρ hρ z₀)) :=
    hf.integrable (by norm_num)
  have hIpullFull : Integrable (fun z => f (pullbackMap ρ hρ z₀ z))
      (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0))) := hfρ.integrable (by norm_num)
  have hIcenter : IntegrableOn f Qcenter volume := by
    exact hIfull.mono_measure (Measure.restrict_mono hcenterSub le_rfl)
  have hIpull : IntegrableOn (fun z => f (pullbackMap ρ hρ z₀ z)) Qpull volume := by
    exact hIpullFull.mono_measure (Measure.restrict_mono hpullSub le_rfl)
  have hcenterVolume : volume Qcenter =
      ENNReal.ofReal (r ^ (4 * d + 2)) *
        volume (GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)) := (cylinders r hr z₀).2.2.2
  have hpullVolume : volume Qpull =
      ENNReal.ofReal (s ^ (4 * d + 2)) *
        volume (GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)) := (cylinders s hs _).2.2.2
  have hcenterPos : 0 < volume Qcenter := by
    rw [hcenterVolume]
    exact ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity)))
      (ne_of_gt hunit.1)
  have hcenterFinite : volume Qcenter < ⊤ := by
    rw [hcenterVolume]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hunit.2
  have hpullPos : 0 < volume Qpull := by
    rw [hpullVolume]
    exact ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity)))
      (ne_of_gt hunit.1)
  have hpullFinite : volume Qpull < ⊤ := by
    rw [hpullVolume]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hunit.2
  have hcenterRealPos : 0 < (volume Qcenter).toReal :=
    ENNReal.toReal_pos hcenterPos.ne' hcenterFinite.ne
  have hpullRealPos : 0 < (volume Qpull).toReal :=
    ENNReal.toReal_pos hpullPos.ne' hpullFinite.ne
  have hIpull' : IntegrableOn (fun z => f (GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation ρ hρ z))) Qpull volume := by
    simpa [pullbackMap] using hIpull
  have hpre : pullbackMap ρ hρ z₀ ⁻¹' Qcenter = Qpull :=
    pullbackCylinderPreimageScale ρ r hρ hr z₀
  have hpre' : (fun z => GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation ρ hρ z)) ⁻¹' Qcenter = Qpull := by
    change pullbackMap ρ hρ z₀ ⁻¹' Qcenter = Qpull
    exact hpre
  have hpre'' : (fun z => GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation ρ hρ z)) ⁻¹' Qcenter =
        GKEK.kineticCylinder (r / ρ) (by positivity)
          (0, GKEK.Phase.mk 0 0) := by
    simpa [Qpull, s] using hpre'
  have hcompFun : (fun z => f (pullbackMap ρ hρ z₀ z)) =
      (fun z => f (GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z))) := by
    funext z
    rfl
  have hIpullWindow : IntegrableOn (fun z => f (GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation ρ hρ z)))
      ((fun z => GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z)) ⁻¹' Qcenter)
      volume := by
    rw [hpre']
    exact hIpull'
  have havg := pullbackWindowAverage ρ hρ z₀ Qcenter
    (pullbackCylinderMeasurableSet r hr z₀) hcenterRealPos hcenterFinite f hIcenter hIpullWindow
  have hupper (b : ℝ) :
      (∀ᵐ z ∂volume.restrict Qcenter, f z ≤ b) ↔
        ∀ᵐ z ∂volume.restrict Qpull, f (pullbackMap ρ hρ z₀ z) ≤ b := by
    simpa [Qcenter, Qpull, pullbackMap] using
      (pullbackCylinderAEPullback ρ hρ z₀ r hr (fun z => f z ≤ b))
  have hlower (b : ℝ) :
      (∀ᵐ z ∂volume.restrict Qcenter, b ≤ f z) ↔
        ∀ᵐ z ∂volume.restrict Qpull, b ≤ f (pullbackMap ρ hρ z₀ z) := by
    simpa [Qcenter, Qpull, pullbackMap] using
      (pullbackCylinderAEPullback ρ hρ z₀ r hr (fun z => b ≤ f z))
  refine ⟨hIcenter, hIpull, hcenterRealPos, hpullRealPos, hcenterFinite,
    hpullFinite, ?_, ?_, ?_⟩
  · rw [← hpre'', hcompFun]
    exact havg.2.2.2
  · exact hupper
  · exact hlower

/-- The left pullback and the kinetic rescaling: the full centered kinetic pullback, including its
weak-form equivalences, coefficient bounds, fixed gradient witnesses, exact norms, and every
smaller-cylinder average and level-set clause. -/
theorem kineticPullback {d : ℕ} (lam Λ ρ : ℝ) (hρ : 0 < ρ)
    (z₀ : ℝ × GKEK.Phase d)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S f : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (hH : GKEK.IsKineticCylinderH ρ hρ z₀ f) :
    let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
      GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z)
    let Uρ : Set (ℝ × GKEK.Phase d) := GKEK.kineticOpenCylinder ρ hρ z₀
    let U₁ : Set (ℝ × GKEK.Phase d) :=
      GKEK.kineticOpenCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0)
    let Aρ : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d := fun z => A (Φ z)
    let Bρ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => ρ • B (Φ z)
    let Sρ : ℝ × GKEK.Phase d → ℝ := fun z => ρ ^ 2 * S (Φ z)
    let fρ : ℝ × GKEK.Phase d → ℝ := fun z => f (Φ z)
    Measure.map Φ volume = ENNReal.ofReal (ρ⁻¹ ^ (4 * d + 2)) • volume ∧
    (∀ E : Set (ℝ × GKEK.Phase d), MeasurableSet E →
      0 < (volume E).toReal → volume E < ⊤ →
      let Eρ : Set (ℝ × GKEK.Phase d) := Φ ⁻¹' E
      MeasurableSet Eρ ∧ 0 < (volume Eρ).toReal ∧ volume Eρ < ⊤ ∧
      ∀ F : ℝ × GKEK.Phase d → ℝ, IntegrableOn F E volume →
        IntegrableOn (fun z => F (Φ z)) Eρ volume →
        (∫ z in E, F z ∂volume) / (volume E).toReal =
          (∫ z in Eρ, F (Φ z) ∂volume) / (volume Eρ).toReal) ∧
    GKEK.Internal.Regularity.CoefficientClass lam (max Λ (ρ * Λ)) Aρ Bρ Sρ ∧
    (GKEK.IsWeakSubsolution Uρ A B S f ↔
      GKEK.IsWeakSubsolution U₁ Aρ Bρ Sρ fρ) ∧
    (GKEK.IsWeakSupersolution Uρ A B S f ↔
      GKEK.IsWeakSupersolution U₁ Aρ Bρ Sρ fρ) ∧
    (GKEK.IsWeakSolution Uρ A B S f ↔
      GKEK.IsWeakSolution U₁ Aρ Bρ Sρ fρ) ∧
    GKEK.IsKineticCylinderH (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) fρ ∧
    MemLp f 2 (volume.restrict (GKEK.kineticCylinder ρ hρ z₀)) ∧
    MemLp fρ 2 (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0))) ∧
    (eLpNorm fρ 2 (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)))).toReal =
      ρ ^ (-(2 * (d : ℝ) + 1)) *
        (eLpNorm f 2 (volume.restrict (GKEK.kineticCylinder ρ hρ z₀))).toReal ∧
    MemLp S ⊤ (volume.restrict (GKEK.kineticCylinder ρ hρ z₀)) ∧
    MemLp Sρ ⊤ (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0))) ∧
    (eLpNorm Sρ ⊤ (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)))).toReal =
      ρ ^ 2 * (eLpNorm S ⊤
        (volume.restrict (GKEK.kineticCylinder ρ hρ z₀))).toReal ∧
    (∃ G₀ Gρ : ℝ × GKEK.Phase d → GKEK.Pos d,
      GKEK.HasWeakMomentumGradientSpacetimeOn Uρ f G₀ ∧
      MemLp G₀ 2 (volume.restrict (GKEK.kineticCylinder ρ hρ z₀)) ∧
      GKEK.HasWeakMomentumGradientSpacetimeOn U₁ fρ Gρ ∧
      MemLp Gρ 2 (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0))) ∧
      (∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)), Gρ z = ρ • G₀ (Φ z)) ∧
      (eLpNorm Gρ 2 (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)))).toReal =
        ρ ^ (-(2 * (d : ℝ))) *
          (eLpNorm G₀ 2 (volume.restrict (GKEK.kineticCylinder ρ hρ z₀))).toReal) ∧
    ∀ r : ℝ, (hr : 0 < r) → (hrρ : r ≤ ρ) →
      let Qcenter : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder r hr z₀
      let Qpull : Set (ℝ × GKEK.Phase d) :=
        GKEK.kineticCylinder (r / ρ) (by positivity) (0, GKEK.Phase.mk 0 0)
      IntegrableOn f Qcenter volume ∧
      IntegrableOn fρ Qpull volume ∧
      0 < (volume Qcenter).toReal ∧ 0 < (volume Qpull).toReal ∧
      volume Qcenter < ⊤ ∧ volume Qpull < ⊤ ∧
      (∫ z in Qcenter, f z ∂volume) / (volume Qcenter).toReal =
        (∫ z in Qpull, fρ z ∂volume) / (volume Qpull).toReal ∧
      ∀ b : ℝ,
        ((∀ᵐ z ∂volume.restrict Qcenter, f z ≤ b) ↔
          (∀ᵐ z ∂volume.restrict Qpull, fρ z ≤ b)) ∧
        ∀ a : ℝ,
          ((∀ᵐ z ∂volume.restrict Qcenter, a ≤ f z) ↔
            (∀ᵐ z ∂volume.restrict Qpull, a ≤ fρ z)) := by
  let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z)
  let Uρ := GKEK.kineticOpenCylinder ρ hρ z₀
  let U₁ := GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
    (0, GKEK.Phase.mk 0 0)
  let Aρ := fun z => A (Φ z)
  let Bρ := fun z => ρ • B (Φ z)
  let Sρ := fun z => ρ ^ 2 * S (Φ z)
  let fρ := fun z => f (Φ z)
  have hmap := pullbackMapVolume ρ hρ z₀
  have hcoefρ := pullbackCoefficientClass lam Λ ρ hρ z₀ A B S hcoef
  have hsub := pullbackWeakSubsolutionIff ρ hρ z₀ lam Λ A B S f hcoef hH
  have hsuper := pullbackWeakSupersolutionIff ρ hρ z₀ lam Λ A B S f hcoef hH
  have hsolution : GKEK.IsWeakSolution Uρ A B S f ↔
      GKEK.IsWeakSolution U₁ Aρ Bρ Sρ fρ := by
    change (GKEK.IsWeakSubsolution Uρ A B S f ∧
        GKEK.IsWeakSupersolution Uρ A B S f) ↔
      (GKEK.IsWeakSubsolution U₁ Aρ Bρ Sρ fρ ∧
        GKEK.IsWeakSupersolution U₁ Aρ Bρ Sρ fρ)
    exact and_congr hsub hsuper
  rcases pullbackCylinderH ρ hρ z₀ f hH with
    ⟨hf, hfρ, hfnorm, hgradient⟩
  rcases hgradient with
    ⟨G₀, Gρ, hweak₀, hG₀, hweakρ, hGρ, hGae, hGnorm, hHρ⟩
  have hsource := pullbackCylinderSourceTop ρ hρ z₀ A B S lam Λ hcoef
  rcases hsource with ⟨hS, hSρ, hSnorm⟩
  have hsmall := pullbackSmallCylinderPackage ρ hρ z₀ f hf hfρ
  have hmap' : Measure.map Φ volume =
      ENNReal.ofReal (ρ⁻¹ ^ (4 * d + 2)) • volume := by
    simpa [Φ, pullbackMap] using hmap
  have hcoefρ' : GKEK.Internal.Regularity.CoefficientClass
      lam (max Λ (ρ * Λ)) Aρ Bρ Sρ := by
    simpa [Φ, Aρ, Bρ, Sρ, pullbackMap] using hcoefρ
  have hsub' : GKEK.IsWeakSubsolution Uρ A B S f ↔
      GKEK.IsWeakSubsolution U₁ Aρ Bρ Sρ fρ := by
    simpa [Φ, Uρ, U₁, Aρ, Bρ, Sρ, fρ, pullbackMap] using hsub
  have hsuper' : GKEK.IsWeakSupersolution Uρ A B S f ↔
      GKEK.IsWeakSupersolution U₁ Aρ Bρ Sρ fρ := by
    simpa [Φ, Uρ, U₁, Aρ, Bρ, Sρ, fρ, pullbackMap] using hsuper
  have hsolution' : GKEK.IsWeakSolution Uρ A B S f ↔
      GKEK.IsWeakSolution U₁ Aρ Bρ Sρ fρ := by
    simpa [Φ, Uρ, U₁, Aρ, Bρ, Sρ, fρ] using hsolution
  have hHρ' : GKEK.IsKineticCylinderH (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) fρ := by
    simpa [Φ, fρ, pullbackMap] using hHρ
  have hsmall' : ∀ r : ℝ, (hr : 0 < r) → (hrρ : r ≤ ρ) →
      let Qcenter : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder r hr z₀
      let Qpull : Set (ℝ × GKEK.Phase d) :=
        GKEK.kineticCylinder (r / ρ) (by positivity) (0, GKEK.Phase.mk 0 0)
      IntegrableOn f Qcenter volume ∧
      IntegrableOn fρ Qpull volume ∧
      0 < (volume Qcenter).toReal ∧ 0 < (volume Qpull).toReal ∧
      volume Qcenter < ⊤ ∧ volume Qpull < ⊤ ∧
      (∫ z in Qcenter, f z ∂volume) / (volume Qcenter).toReal =
        (∫ z in Qpull, fρ z ∂volume) / (volume Qpull).toReal ∧
      (∀ b : ℝ,
        ((∀ᵐ z ∂volume.restrict Qcenter, f z ≤ b) ↔
          (∀ᵐ z ∂volume.restrict Qpull, fρ z ≤ b))) ∧
      ∀ b : ℝ,
        ((∀ᵐ z ∂volume.restrict Qcenter, b ≤ f z) ↔
          (∀ᵐ z ∂volume.restrict Qpull, b ≤ fρ z)) := by
    simpa [Φ, fρ, pullbackMap] using hsmall
  have hwindow' : ∀ E : Set (ℝ × GKEK.Phase d), MeasurableSet E →
      0 < (volume E).toReal → volume E < ⊤ →
      let Eρ : Set (ℝ × GKEK.Phase d) := Φ ⁻¹' E
      MeasurableSet Eρ ∧ 0 < (volume Eρ).toReal ∧ volume Eρ < ⊤ ∧
      ∀ F : ℝ × GKEK.Phase d → ℝ, IntegrableOn F E volume →
        IntegrableOn (fun z => F (Φ z)) Eρ volume →
        (∫ z in E, F z ∂volume) / (volume E).toReal =
          (∫ z in Eρ, F (Φ z) ∂volume) / (volume Eρ).toReal := by
    intro E hE hEpos hEfinite
    let Eρ : Set (ℝ × GKEK.Phase d) := Φ ⁻¹' E
    have hΦ : Measurable Φ := by
      fun_prop [GKEK.kolmogorovMul, GKEK.kineticDilation,
        GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
    have hPreVol := pullbackPreimageVolume ρ hρ z₀ E hE
    have hEvolpos : 0 < volume E := (ENNReal.toReal_pos_iff.mp hEpos).1
    have hPrePos : 0 < volume Eρ := by
      rw [show Eρ = Φ ⁻¹' E from rfl, hPreVol]
      exact ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity)))
        (ne_of_gt hEvolpos)
    have hPreFinite : volume Eρ < ⊤ := by
      rw [show Eρ = Φ ⁻¹' E from rfl, hPreVol]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hEfinite
    have hPreRealPos : 0 < (volume Eρ).toReal :=
      ENNReal.toReal_pos hPrePos.ne' hPreFinite.ne
    refine ⟨hE.preimage hΦ, hPreRealPos, hPreFinite, ?_⟩
    intro F hF hFρ
    have havg := pullbackWindowAverage ρ hρ z₀ E hE hEpos hEfinite F hF hFρ
    simpa [Φ, pullbackMap] using havg.2.2.2
  refine ⟨hmap', hwindow', hcoefρ', hsub', hsuper', hsolution', hHρ',
    hf, ?_, hfnorm, hS, ?_, hSnorm, ?_, ?_⟩
  · simpa [Φ, fρ, pullbackMap] using hfρ
  · simpa [Φ, Sρ, pullbackMap] using hSρ
  · exact ⟨G₀, Gρ, hweak₀, hG₀, by
      simpa [Φ, U₁, fρ, pullbackMap] using hweakρ,
      hGρ, by simpa [Φ, pullbackMap] using hGae, hGnorm⟩
  · intro r hr hrρ
    rcases hsmall' r hr hrρ with ⟨hIc, hIp, hpc, hpp, hfc, hfp, ha, hu, hl⟩
    exact ⟨hIc, hIp, hpc, hpp, hfc, hfp, ha, fun b => ⟨hu b, hl⟩⟩

end GKEK.Internal.Regularity

end
