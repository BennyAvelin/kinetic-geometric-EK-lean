/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrSecSettingPullback
public import GeometricKineticEK.Helper.Regularity.KrPropIVLRescaledPoincare.CylinderVolumeBounds
public import GeometricKineticEK.Helper.Regularity.KrPropIVLRescaledPoincare.DilationWindows
public import GeometricKineticEK.Helper.Regularity.KrPropIVLRescaledPoincare.RestrictedMap

/-! # Pullback of the IVL positive deviation -/

@[expose] public section

open MeasureTheory

namespace GKEK.Internal.Regularity

private theorem ivlDeviationPullbackIntegrable {d : ℕ}
    (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d)
    (E : Set (ℝ × GKEK.Phase d)) (hE : MeasurableSet E)
    (F : ℝ × GKEK.Phase d → ℝ) (hF : IntegrableOn F E volume) :
    let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
      GKEK.kolmogorovMul z₀ (GKEK.kineticDilation r hr z)
    IntegrableOn (fun z => F (Φ z)) (Φ ⁻¹' E) volume := by
  dsimp only
  let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    GKEK.kolmogorovMul z₀ (GKEK.kineticDilation r hr z)
  have hmap := ivlPullbackMapRestrict r hr z₀ E hE
  have hFmap : Integrable F (Measure.map Φ (volume.restrict (Φ ⁻¹' E))) := by
    rw [hmap]
    exact hF.smul_measure (by simp)
  have hΦ : Measurable Φ := by
    fun_prop [GKEK.kolmogorovMul, GKEK.kineticDilation,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  exact hFmap.comp_aemeasurable hΦ.aemeasurable

private theorem ivlDeviationIntegrableMaxSubConst {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (f : α → ℝ) (a : ℝ)
    (hf : Integrable f μ) : Integrable (fun x => max (f x - a) 0) μ := by
  have hmeas : AEStronglyMeasurable (fun x => max (f x - a) 0) μ :=
    ((continuous_id.sub continuous_const).max continuous_const)
      |>.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hbound : ∀ᵐ x ∂μ, ‖max (f x - a) 0‖ ≤ ‖f x‖ + |a| := by
    filter_upwards [] with x
    by_cases h : 0 ≤ f x - a
    · rw [max_eq_left h]
      change |f x - a| ≤ |f x| + |a|
      apply abs_le.mpr
      constructor
      · have h₁ : -|f x| ≤ f x := neg_abs_le (f x)
        have h₂ : a ≤ |a| := le_abs_self a
        linarith
      · have h₁ : f x ≤ |f x| := le_abs_self (f x)
        have h₂ : -a ≤ |a| := neg_le_abs a
        linarith
    · rw [max_eq_right (le_of_not_ge h)]
      simp only [norm_zero]
      positivity
  exact (hf.norm.add (integrable_const |a|)).mono' hmeas hbound

set_option linter.style.haveILetI false in
/-- The rescaled poincare step in the proof of the kinetic intermediate value lemma. The normalized
positive deviation from the past average is unchanged by the centered kinetic dilation. -/
theorem ivlPositiveDeviationPullback {d : ℕ} (r : ℝ) (hr : 0 < r)
    (f : ℝ × GKEK.Phase d → ℝ) :
    let z₀ : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 0)
    let Qr := GKEK.kineticCylinder r hr z₀
    let Qpast := GKEK.kineticCylinder r hr (-2 * r ^ 2, GKEK.Phase.mk 0 0)
    let Qone := GKEK.kineticCylinder 1 (by norm_num) z₀
    let Qminus := GKEK.kineticCylinder 1 (by norm_num) (-2, GKEK.Phase.mk 0 0)
    let fr := fun z => f (GKEK.kolmogorovMul z₀ (GKEK.kineticDilation r hr z))
    IntegrableOn f Qr volume → IntegrableOn f Qpast volume →
      (∫ z in Qr,
        max (f z - (∫ w in Qpast, f w ∂volume) / (volume Qpast).toReal) 0
        ∂volume) / (volume Qr).toReal =
      (∫ z in Qone,
        max (fr z - (∫ w in Qminus, fr w ∂volume) / (volume Qminus).toReal) 0
        ∂volume) / (volume Qone).toReal := by
  dsimp only
  intro hQrInt hPastInt
  let z₀ : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 0)
  let Qr : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder r hr z₀
  let Qpast : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder r hr (-2 * r ^ 2, GKEK.Phase.mk 0 0)
  let Qone : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder 1 (by norm_num) z₀
  let Qminus : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder 1 (by norm_num) (-2, GKEK.Phase.mk 0 0)
  let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    GKEK.kolmogorovMul z₀ (GKEK.kineticDilation r hr z)
  let fr : ℝ × GKEK.Phase d → ℝ := fun z => f (Φ z)
  have hwindows := ivlDilationWindows (d := d) r hr
  have hQrPre : Φ ⁻¹' Qr = Qone := by
    simpa [Φ, Qr, Qone, z₀] using hwindows.2.2.1
  have hPastPre : Φ ⁻¹' Qpast = Qminus := by
    simpa [Φ, Qpast, Qminus, z₀] using hwindows.2.2.2.1
  have hQrBounds := ivlCylinderVolumeBounds r hr z₀
  have hPastBounds := ivlCylinderVolumeBounds (d := d) r hr
    (-2 * r ^ 2, GKEK.Phase.mk 0 0)
  have hQoneBounds := ivlCylinderVolumeBounds (d := d) 1 (by norm_num) z₀
  have hQminusBounds := ivlCylinderVolumeBounds (d := d) 1 (by norm_num)
    (-2, GKEK.Phase.mk 0 0)
  have hPastPullInt : IntegrableOn (fun z => f (Φ z)) (Φ ⁻¹' Qpast) volume := by
    have h := ivlDeviationPullbackIntegrable r hr z₀ Qpast hPastBounds.1 f hPastInt
    simpa [Φ, z₀] using h
  have hPastAverage := pullbackWindowAverage r hr z₀ Qpast hPastBounds.1
    hPastBounds.2.1 hPastBounds.2.2 f hPastInt (by
      change IntegrableOn (fun z => f (Φ z)) (Φ ⁻¹' Qpast) volume
      exact hPastPullInt)
  have hmean : (∫ w in Qpast, f w ∂volume) / (volume Qpast).toReal =
      (∫ w in Qminus, fr w ∂volume) / (volume Qminus).toReal := by
    have hh := hPastAverage.2.2.2
    change (∫ w in Qpast, f w ∂volume) / (volume Qpast).toReal =
      (∫ z in Φ ⁻¹' Qpast, f (Φ z) ∂volume) /
        (volume (Φ ⁻¹' Qpast)).toReal at hh
    rw [hPastPre] at hh
    simpa [fr] using hh
  let a : ℝ := (∫ w in Qpast, f w ∂volume) / (volume Qpast).toReal
  letI instDeviationPullbackPresentFinite : IsFiniteMeasure (volume.restrict Qr) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hQrBounds.2.2⟩
  have hdevInt : IntegrableOn (fun z => max (f z - a) 0) Qr volume := by
    exact ivlDeviationIntegrableMaxSubConst f a hQrInt
  have hdevPullInt : IntegrableOn (fun z => max (fr z - a) 0) Qone volume := by
    have h := ivlDeviationPullbackIntegrable r hr z₀ Qr hQrBounds.1
      (fun z => max (f z - a) 0) hdevInt
    simpa [Φ, Qr, Qone, z₀, fr, hQrPre] using h
  have hdevPullIntPre :
      IntegrableOn (fun z => max (f (Φ z) - a) 0) (Φ ⁻¹' Qr) volume := by
    rw [hQrPre]
    simpa [fr] using hdevPullInt
  have hpresentAverage := pullbackWindowAverage r hr z₀ Qr hQrBounds.1
    hQrBounds.2.1 hQrBounds.2.2 (fun z => max (f z - a) 0) hdevInt
      (by
        change IntegrableOn (fun z => max (f (Φ z) - a) 0) (Φ ⁻¹' Qr) volume
        exact hdevPullIntPre)
  have hpresentAverage' :
      (∫ z in Qr, max (f z - a) 0 ∂volume) / (volume Qr).toReal =
        (∫ z in Qone, max (fr z - a) 0 ∂volume) / (volume Qone).toReal := by
    simpa [Φ, Qr, Qone, z₀, fr, hQrPre] using hpresentAverage.2.2.2
  calc
    (∫ z in Qr,
        max (f z - (∫ w in Qpast, f w ∂volume) / (volume Qpast).toReal) 0
        ∂volume) / (volume Qr).toReal =
      (∫ z in Qr, max (f z - a) 0 ∂volume) / (volume Qr).toReal := by
        simp [a]
    _ = (∫ z in Qone, max (fr z - a) 0 ∂volume) / (volume Qone).toReal :=
      hpresentAverage'
    _ = (∫ z in Qone,
        max (fr z - (∫ w in Qminus, fr w ∂volume) / (volume Qminus).toReal) 0
        ∂volume) / (volume Qone).toReal := by
          congr 1
          apply setIntegral_congr_ae
          · exact hQoneBounds.1
          · filter_upwards [] with z hz
            simp [a, hmean]

end GKEK.Internal.Regularity

end
