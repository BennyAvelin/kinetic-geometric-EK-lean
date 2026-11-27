/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrPropIVLRemoveSource
public import GeometricKineticEK.Helper.Regularity.KrSecSettingPullback
public import GeometricKineticEK.Helper.Regularity.KrPropIVLRescaledPoincare.CylinderVolumeBounds
public import GeometricKineticEK.Helper.Regularity.KrPropIVLRescaledPoincare.DilationWindows
public import GeometricKineticEK.Helper.Regularity.KrPropIVLRescaledPoincare.RestrictedMap
public import GeometricKineticEK.Helper.Regularity.KrPropIVLRescaledPoincare.PhysicalGradient
public import GeometricKineticEK.Helper.Regularity.KrPropIVLRescaledPoincare.DeviationPullback
public import GeometricKineticEK.Helper.Regularity.KrPropIVLRescaledPoincare.GradientScaling
public import GeometricKineticEK.Helper.Regularity.KrPropIVLRescaledPoincare.UnitHPI

/-! # Rescaled Poincaré inequality for the positive part -/

@[expose] public section

open Filter MeasureTheory Set Topology TestFunction
open scoped ContDiff ENNReal

namespace GKEK.Internal.Regularity

private theorem ivlRescaledVectorMemLpPullback {d : ℕ} {p : ℝ≥0∞}
    (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d)
    (E : Set (ℝ × GKEK.Phase d)) (hE : MeasurableSet E)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : MemLp G p (volume.restrict E)) :
    let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
      GKEK.kolmogorovMul z₀ (GKEK.kineticDilation r hr z)
    MemLp (fun z => G (Φ z)) p (volume.restrict (Φ ⁻¹' E)) := by
  dsimp only
  let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    GKEK.kolmogorovMul z₀ (GKEK.kineticDilation r hr z)
  have hmap : Measure.map Φ (volume.restrict (Φ ⁻¹' E)) =
      ENNReal.ofReal (r⁻¹ ^ (4 * d + 2)) • volume.restrict E := by
    simpa only [Φ] using ivlPullbackMapRestrict r hr z₀ E hE
  have hGmap : MemLp G p (Measure.map Φ (volume.restrict (Φ ⁻¹' E))) := by
    rw [hmap]
    exact hG.smul_measure (by simp)
  have hΦ : Measurable Φ := by
    fun_prop [GKEK.kolmogorovMul, GKEK.kineticDilation,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  exact hGmap.comp_of_map hΦ.aemeasurable

private theorem ivlRescaledAEPreimage {d : ℕ}
    (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d)
    (E : Set (ℝ × GKEK.Phase d)) (hE : MeasurableSet E)
    (P : ℝ × GKEK.Phase d → Prop)
    (hP : ∀ᵐ z ∂volume.restrict E, P z) :
    let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
      GKEK.kolmogorovMul z₀ (GKEK.kineticDilation r hr z)
    ∀ᵐ z ∂volume.restrict (Φ ⁻¹' E), P (Φ z) := by
  dsimp only
  let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    GKEK.kolmogorovMul z₀ (GKEK.kineticDilation r hr z)
  have hmap : Measure.map Φ (volume.restrict (Φ ⁻¹' E)) =
      ENNReal.ofReal (r⁻¹ ^ (4 * d + 2)) • volume.restrict E := by
    simpa only [Φ] using ivlPullbackMapRestrict r hr z₀ E hE
  have hc : ENNReal.ofReal (r⁻¹ ^ (4 * d + 2)) ≠ 0 := by positivity
  have hPmap : ∀ᵐ z ∂Measure.map Φ (volume.restrict (Φ ⁻¹' E)), P z := by
    rw [hmap]
    exact (Measure.ae_ennreal_smul_measure_iff hc).2 hP
  have hΦ : Measurable Φ := by
    fun_prop [GKEK.kolmogorovMul, GKEK.kineticDilation,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  exact (Measure.tendsto_ae_map hΦ.aemeasurable).eventually hPmap

set_option linter.style.haveILetI false in
/-- **The rescaled poincare step in the proof of the kinetic intermediate value lemma**. Rescaling
HPI gives the past-to-present positive deviation estimate on `Q_r`. -/
theorem rescaledPoincareForPositivePart {d : ℕ} (lam Λ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ε : ℝ, (hr : 0 < r) → r ≤ 1 / 20 →
      0 < ε → ε < 1 →
      let Q₅r : Set (ℝ × GKEK.Phase d) :=
        GKEK.kineticCylinder (5 * r) (by positivity)
          (0, GKEK.Phase.mk 0 0)
      let U₅r : Set (ℝ × GKEK.Phase d) :=
        GKEK.kineticOpenCylinder (5 * r) (by positivity)
          (0, GKEK.Phase.mk 0 0)
      let Qr : Set (ℝ × GKEK.Phase d) :=
        GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0)
      let Qpast : Set (ℝ × GKEK.Phase d) :=
        GKEK.kineticCylinder r hr (-2 * r ^ 2, GKEK.Phase.mk 0 0)
      ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
        (B : ℝ × GKEK.Phase d → GKEK.Pos d)
        (f : ℝ × GKEK.Phase d → ℝ) (Gf : ℝ × GKEK.Phase d → GKEK.Pos d),
        GKEK.Internal.Regularity.CoefficientClass lam Λ A B (fun _ => 0) →
        GKEK.IsKineticCylinderH (5 * r) (by positivity)
          (0, GKEK.Phase.mk 0 0) f →
        GKEK.IsWeakSubsolution U₅r A B (fun _ => 0) f →
        GKEK.HasWeakMomentumGradientSpacetimeOn U₅r f Gf →
        (∀ᵐ z ∂volume.restrict Q₅r, 0 ≤ f z ∧ f z ≤ 1) →
        (∫ z in Qr,
          max (f z - (∫ w in Qpast, f w ∂volume) / (volume Qpast).toReal) 0
          ∂volume) / (volume Qr).toReal ≤
          C * Real.rpow ε (-((d : ℝ) + 2)) *
              Real.rpow r (1 - (4 * (d : ℝ) + 2)) *
                ∫ z in Q₅r, ‖Gf z‖ ∂volume +
            C * Real.rpow ε (1 / 3 : ℝ) := by
  obtain ⟨C, hC, hUnitPoincare⟩ :=
    ivlUnitPoincareForBoundedSubsolution (d := d) lam Λ
  refine ⟨C, hC, ?_⟩
  intro r ε hr hr1 hε hε1
  dsimp only
  intro A B f Gf hcoef hH hsub hGweak hbounds
  let z₀ : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 0)
  let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    GKEK.kolmogorovMul z₀ (GKEK.kineticDilation r hr z)
  let QfiveR : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (5 * r) (by positivity) z₀
  let UfiveR : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder (5 * r) (by positivity) z₀
  let Qone : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder 1 (by norm_num) z₀
  let Qminus : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder 1 (by norm_num) (-2, GKEK.Phase.mk 0 0)
  let Qfive : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder 5 (by norm_num) z₀
  let Ufive : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder 5 (by norm_num) z₀
  let fr : ℝ × GKEK.Phase d → ℝ := fun z => f (Φ z)
  let Gr : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => r • Gf (Φ z)
  have h5r : 0 < 5 * r := by positivity
  have hwindows := ivlDilationWindows (d := d) r hr
  have hpreLarge : Φ ⁻¹' QfiveR = Qfive := by
    simpa [Φ, QfiveR, Qfive, z₀] using hwindows.1
  have hpreOpen : Φ ⁻¹' UfiveR = Ufive := by
    simpa [Φ, UfiveR, Ufive, z₀] using hwindows.2.1
  have hQrSubset :
      GKEK.kineticCylinder (d := d) r hr z₀ ⊆ QfiveR := by
    simpa [QfiveR, z₀] using hwindows.2.2.2.2.1
  have hQpastSubset :
      GKEK.kineticCylinder (d := d) r hr
        (-2 * r ^ 2, GKEK.Phase.mk 0 0) ⊆ QfiveR := by
    simpa [QfiveR, z₀] using hwindows.2.2.2.2.2
  have hQfiveBounds := ivlCylinderVolumeBounds (d := d) (5 * r) h5r z₀
  have hQfiveMeas : MeasurableSet QfiveR := by
    simpa [QfiveR, z₀] using hQfiveBounds.1
  letI instIvlRescaledPhysicalFiveFinite :
      IsFiniteMeasure (volume.restrict QfiveR) := by
    refine ⟨?_⟩
    simpa [QfiveR, Measure.restrict_apply_univ] using hQfiveBounds.2.2
  have hphysical := ivlCylinderUseWeakGradient
    (d := d) lam Λ (5 * r) h5r A B f Gf hH hcoef hsub hGweak
  rcases hH with ⟨_GH, hf2, _hGH2, _hGHweak⟩
  have hfFive : Integrable f (volume.restrict QfiveR) :=
    hf2.integrable (by norm_num)
  have hfPresent : IntegrableOn f
      (GKEK.kineticCylinder (d := d) r hr z₀) volume := by
    change Integrable f (volume.restrict
      (GKEK.kineticCylinder (d := d) r hr z₀))
    exact hfFive.mono_measure
      (Measure.restrict_mono_set volume hQrSubset)
  have hfPast : IntegrableOn f
      (GKEK.kineticCylinder (d := d) r hr
        (-2 * r ^ 2, GKEK.Phase.mk 0 0)) volume := by
    change Integrable f (volume.restrict
      (GKEK.kineticCylinder (d := d) r hr
        (-2 * r ^ 2, GKEK.Phase.mk 0 0)))
    exact hfFive.mono_measure
      (Measure.restrict_mono_set volume hQpastSubset)
  have hDeviation := ivlPositiveDeviationPullback r hr f hfPresent hfPast
  have hDeviationEq :
      (∫ z in GKEK.kineticCylinder (d := d) r hr z₀,
        max (f z -
          (∫ w in GKEK.kineticCylinder (d := d) r hr
            (-2 * r ^ 2, GKEK.Phase.mk 0 0), f w ∂volume) /
          (volume (GKEK.kineticCylinder (d := d) r hr
            (-2 * r ^ 2, GKEK.Phase.mk 0 0))).toReal) 0 ∂volume) /
        (volume (GKEK.kineticCylinder (d := d) r hr z₀)).toReal =
      (∫ z in Qone,
        max (fr z - (∫ w in Qminus, fr w ∂volume) /
          (volume Qminus).toReal) 0 ∂volume) / (volume Qone).toReal := by
    simpa [Φ, fr, Qone, Qminus, z₀] using hDeviation
  have hGf2 : MemLp Gf 2 (volume.restrict QfiveR) := by
    simpa [QfiveR, z₀] using hphysical.1
  have hGfInt : IntegrableOn Gf QfiveR volume := by
    change Integrable Gf (volume.restrict QfiveR)
    exact hGf2.integrable (by norm_num)
  have hcoefLambda : 0 < Λ := lt_of_lt_of_le hcoef.1 hcoef.2.1
  have hrLeOne : r ≤ 1 := le_trans hr1 (by norm_num)
  have hrLambda : r * Λ ≤ Λ := by
    calc
      r * Λ ≤ 1 * Λ := mul_le_mul_of_nonneg_right hrLeOne hcoefLambda.le
      _ = Λ := one_mul Λ
  have hcoefPull := pullbackCoefficientClass
    (d := d) lam Λ r hr z₀ A B (fun _ => 0) hcoef
  have hcoefUnit :
      GKEK.Internal.Regularity.CoefficientClass lam Λ
        (fun z => A (Φ z)) (fun z => r • B (Φ z)) (fun _ => 0) := by
    simpa [Φ, max_eq_left hrLambda] using hcoefPull
  have hsubPull := pullbackWeakSubsolutionOn
    (d := d) r hr z₀ UfiveR lam Λ A B (fun _ => 0) f hcoef Gf hphysical.2
  have hsubUnit :
      GKEK.WeakSubsolutionWithGradient Ufive
        (fun z => A (Φ z)) (fun z => r • B (Φ z)) (fun _ => 0) fr Gr := by
    rw [← hpreOpen]
    simpa [Φ, fr, Gr, Function.comp_def, Pi.smul_apply, Pi.zero_apply] using hsubPull
  have hGpre := ivlRescaledVectorMemLpPullback
    r hr z₀ QfiveR hQfiveMeas Gf hGf2
  have hGrUnit : MemLp Gr 2 (volume.restrict Qfive) := by
    have h := hGpre.const_smul' r
    rw [hpreLarge] at h
    have hfun : (r • fun z => Gf (Φ z)) =ᵐ[volume.restrict Qfive] Gr := by
      filter_upwards [] with z
      rfl
    exact (memLp_congr_ae hfun).1 h
  have hboundsPre := ivlRescaledAEPreimage
    r hr z₀ QfiveR hQfiveMeas (fun z => 0 ≤ f z ∧ f z ≤ 1) hbounds
  have hboundsUnit : ∀ᵐ z ∂volume.restrict Qfive,
      0 ≤ fr z ∧ fr z ≤ 1 := by
    simpa [fr, Φ, hpreLarge] using hboundsPre
  have hUnitEstimate := hUnitPoincare ε hε hε1
    (fun z => A (Φ z)) (fun z => r • B (Φ z)) fr Gr
    hcoefUnit hsubUnit hGrUnit hboundsUnit
  have hGradientScaling := ivlMomentumL1Pullback
    (d := d) r hr z₀ QfiveR hQfiveMeas Gf hGfInt
  have hGradientScaling' :
      (eLpNorm Gr 1 (volume.restrict Qfive)).toReal =
        Real.rpow r (1 - (4 * (d : ℝ) + 2)) *
          ∫ z in QfiveR, ‖Gf z‖ ∂volume := by
    change (eLpNorm (fun z => r • Gf (Φ z)) 1
      (volume.restrict Qfive)).toReal = _
    rw [← hpreLarge]
    simpa [Φ, Pi.smul_apply] using hGradientScaling
  rw [hDeviationEq]
  calc
    (∫ z in Qone,
      max (fr z - (∫ w in Qminus, fr w ∂volume) /
        (volume Qminus).toReal) 0 ∂volume) / (volume Qone).toReal ≤
      C * Real.rpow ε (-((d : ℝ) + 2)) *
          (eLpNorm Gr 1 (volume.restrict Qfive)).toReal +
        C * Real.rpow ε (1 / 3 : ℝ) := hUnitEstimate
    _ = C * Real.rpow ε (-((d : ℝ) + 2)) *
          Real.rpow r (1 - (4 * (d : ℝ) + 2)) *
            ∫ z in QfiveR, ‖Gf z‖ ∂volume +
        C * Real.rpow ε (1 / 3 : ℝ) := by
      rw [hGradientScaling']
      ring

end GKEK.Internal.Regularity
