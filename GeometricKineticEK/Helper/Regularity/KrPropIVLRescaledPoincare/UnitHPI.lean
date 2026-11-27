/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrPropHPI
public import GeometricKineticEK.Helper.Regularity.KrPropIVLRescaledPoincare.CylinderVolumeBounds
public import GeometricKineticEK.Helper.Regularity.KrPropIVLRescaledPoincare.DilationWindows

/-! # Unit-scale Poincaré estimate for bounded subsolutions -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Regularity

private theorem ivlUnitHpiTopFaceNull {d : ℕ} :
    volume {z : ℝ × GKEK.Phase d | z.1 = 0} = 0 := by
  rw [Measure.volume_eq_prod]
  rw [show {z : ℝ × GKEK.Phase d | z.1 = 0} = ({0} : Set ℝ) ×ˢ Set.univ by
    ext z
    simp]
  rw [Measure.prod_prod]
  simp

private theorem ivlUnitHpiCylinderEqOpenAe {d : ℕ}
    (Q : Set (ℝ × GKEK.Phase d)) (U : Set (ℝ × GKEK.Phase d))
    (hQ : Q = GKEK.kineticCylinder (d := d) 5 (by norm_num)
      (0, GKEK.Phase.mk 0 0))
    (hU : U = GKEK.kineticOpenCylinder (d := d) 5 (by norm_num)
      (0, GKEK.Phase.mk 0 0)) : Q =ᵐ[volume] U := by
  have hnotTop : ∀ᵐ z : ℝ × GKEK.Phase d ∂volume, z.1 ≠ 0 := by
    rw [ae_iff]
    simpa using ivlUnitHpiTopFaceNull (d := d)
  filter_upwards [hnotTop] with z hz
  constructor
  · intro hzQ
    have hzQ' : -(5 : ℝ) ^ 2 < z.1 ∧ z.1 ≤ 0 ∧
        ‖z.2.q‖ < 5 ^ 3 ∧ ‖z.2.p‖ < 5 := by
      simpa [hQ, GKEK.kineticCylinder, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p] using hzQ
    have ht : z.1 < 0 := lt_of_le_of_ne hzQ'.2.1 hz
    simpa [hU, GKEK.kineticOpenCylinder, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p] using
        ⟨hzQ'.1, ht, hzQ'.2.2.1, hzQ'.2.2.2⟩
  · intro hzU
    have hzU' : -(5 : ℝ) ^ 2 < z.1 ∧ z.1 < 0 ∧
        ‖z.2.q‖ < 5 ^ 3 ∧ ‖z.2.p‖ < 5 := by
      simpa [hU, GKEK.kineticOpenCylinder, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p] using hzU
    simpa [hQ, GKEK.kineticCylinder, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p] using
        ⟨hzU'.1, hzU'.2.1.le, hzU'.2.2.1, hzU'.2.2.2⟩

set_option linter.style.haveILetI false in
private theorem ivlUnitHpiLocallyMemLpAEM {d : ℕ}
    {Q U : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U)
    (hQeqU : Q =ᵐ[volume] U) (f : ℝ × GKEK.Phase d → ℝ)
    (hf : GKEK.LocallyMemLpOn volume U f) :
    AEStronglyMeasurable f (volume.restrict Q) := by
  have hloc : LocallyIntegrableOn f U volume := by
    rw [locallyIntegrableOn_iff hU.isLocallyClosed]
    intro K hKU hK
    have hKmem := hf K hK hKU
    let instIvlUnitHpiCompactFinite : IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa using hK.measure_lt_top⟩
    exact hKmem.integrable (by norm_num)
  have haeU : AEStronglyMeasurable f (volume.restrict U) :=
    hloc.aestronglyMeasurable
  have hrestrict : volume.restrict Q = volume.restrict U :=
    Measure.restrict_congr_set hQeqU
  rw [hrestrict]
  exact haeU

set_option linter.style.haveILetI false in
private theorem ivlUnitHpiBoundedL2 {d : ℕ}
    {Q : Set (ℝ × GKEK.Phase d)}
    (hQfinite : volume Q < ⊤) (f : ℝ × GKEK.Phase d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict Q))
    (hfrange : ∀ᵐ z ∂volume.restrict Q, f z ∈ Set.Icc (0 : ℝ) 1) :
    MemLp f 2 (volume.restrict Q) := by
  letI instIvlUnitHpiBoundedFinite : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hQfinite⟩
  exact memLp_of_bounded hfrange hf 2

private theorem ivlUnitHpiBoundedNorm {d : ℕ}
    {Q : Set (ℝ × GKEK.Phase d)}
    (hQfinite : volume Q < ⊤) (f : ℝ × GKEK.Phase d → ℝ)
    (hf : MemLp f 2 (volume.restrict Q))
    (hfrange : ∀ᵐ z ∂volume.restrict Q, f z ∈ Set.Icc (0 : ℝ) 1) :
    (eLpNorm f 2 (volume.restrict Q)).toReal ≤
      (volume Q).toReal ^ (1 / 2 : ℝ) := by
  let μ : Measure (ℝ × GKEK.Phase d) := volume.restrict Q
  have hnormBound : ∀ᵐ z ∂μ, ‖f z‖ ≤ 1 := by
    filter_upwards [hfrange] with z hz
    rw [Real.norm_eq_abs]
    rw [abs_le]
    exact ⟨by linarith [hz.1], hz.2⟩
  have henormBound : ∀ᵐ z ∂μ, ‖f z‖ₑ ≤ 1 := by
    filter_upwards [hnormBound] with z hz
    rw [Real.eNorm_eq_ofReal_abs]
    have habs : |f z| ≤ 1 := by simpa [Real.norm_eq_abs] using hz
    simpa using ENNReal.ofReal_le_ofReal habs
  have hnormENN : eLpNorm f 2 μ ≤
      (volume Q) ^ ((2 : ℝ≥0∞).toReal)⁻¹ := by
    simpa [ENNReal.smul_def] using
      (eLpNorm_le_of_ae_eNorm_bound (p := (2 : ℝ≥0∞)) hf.aestronglyMeasurable
        henormBound)
  have hpow : ((2 : ℝ≥0∞).toReal)⁻¹ = (1 / 2 : ℝ) := by norm_num
  have hpowNeTop : (volume Q) ^ ((2 : ℝ≥0∞).toReal)⁻¹ ≠ ⊤ := by
    rw [hpow]
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      hQfinite.ne
  have hreal := ENNReal.toReal_mono hpowNeTop hnormENN
  rw [← ENNReal.toReal_rpow, hpow] at hreal
  exact hreal

set_option linter.style.haveILetI false

/-- The rescaled poincare step in the proof of the kinetic intermediate value lemma; unit-scale
estimate obtained from the Poincaré inequality, for the rescaling step. -/
theorem ivlUnitPoincareForBoundedSubsolution {d : ℕ} (lam Λ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
      let z₀ : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 0)
      let Qone := GKEK.kineticCylinder 1 (by norm_num) z₀
      let Qminus := GKEK.kineticCylinder 1 (by norm_num) (-2, GKEK.Phase.mk 0 0)
      let Qfive := GKEK.kineticCylinder 5 (by norm_num) z₀
      let Ufive := GKEK.kineticOpenCylinder 5 (by norm_num) z₀
      ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
        (B : ℝ × GKEK.Phase d → GKEK.Pos d)
        (f : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d),
        GKEK.Internal.Regularity.CoefficientClass lam Λ A B (fun _ => 0) →
        GKEK.WeakSubsolutionWithGradient Ufive A B (fun _ => 0) f G →
        MemLp G 2 (volume.restrict Qfive) →
        (∀ᵐ z ∂volume.restrict Qfive, 0 ≤ f z ∧ f z ≤ 1) →
        (∫ z in Qone,
          max (f z - (∫ w in Qminus, f w ∂volume) / (volume Qminus).toReal) 0
          ∂volume) / (volume Qone).toReal ≤
          C * Real.rpow ε (-((d : ℝ) + 2)) *
            (eLpNorm G 1 (volume.restrict Qfive)).toReal +
          C * Real.rpow ε (1 / 3 : ℝ) := by
  obtain ⟨CH, hCH, hHPI⟩ := poincareInequality (d := d) lam Λ
  let z₀ : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 0)
  let Qone := GKEK.kineticCylinder (d := d) 1 (by norm_num) z₀
  let Qminus := GKEK.kineticCylinder (d := d) 1 (by norm_num)
    (-2, GKEK.Phase.mk 0 0)
  let Qfive := GKEK.kineticCylinder (d := d) 5 (by norm_num) z₀
  let Ufive := GKEK.kineticOpenCylinder (d := d) 5 (by norm_num) z₀
  have hQoneBounds : MeasurableSet Qone ∧ 0 < (volume Qone).toReal ∧
      volume Qone < ⊤ := by
    simpa [Qone, z₀] using
      (ivlCylinderVolumeBounds (d := d) 1 (by norm_num) z₀)
  have hQminusBounds : MeasurableSet Qminus ∧ 0 < (volume Qminus).toReal ∧
      volume Qminus < ⊤ := by
    simpa [Qminus] using
      (ivlCylinderVolumeBounds (d := d) 1 (by norm_num)
        (-2, GKEK.Phase.mk 0 0))
  have hQfiveBounds : MeasurableSet Qfive ∧ 0 < (volume Qfive).toReal ∧
      volume Qfive < ⊤ := by
    simpa [Qfive, z₀] using
      (ivlCylinderVolumeBounds (d := d) 5 (by norm_num) z₀)
  have hwindows : Qone ⊆ Qfive ∧ Qminus ⊆ Qfive := by
    simpa [Qone, Qminus, Qfive, z₀] using
      (ivlDilationWindows (d := d) 1 (by norm_num)).2.2.2.2
  let k : ℝ := CH / (volume Qone).toReal
  let s : ℝ := (volume Qfive).toReal ^ (1 / 2 : ℝ)
  let C : ℝ := k * (1 + s)
  refine ⟨C, ?_, ?_⟩
  · have hk : 0 < k := by
      dsimp [k]
      exact div_pos hCH hQoneBounds.2.1
    have hs : 0 ≤ s := by dsimp [s]; positivity
    change 0 < k * (1 + s)
    exact mul_pos hk (by linarith)
  · intro ε hε hε1
    dsimp only
    intro A B f G hcoef hweak hG hrange
    let μfive : Measure (ℝ × GKEK.Phase d) := volume.restrict Qfive
    let μone : Measure (ℝ × GKEK.Phase d) := volume.restrict Qone
    let μminus : Measure (ℝ × GKEK.Phase d) := volume.restrict Qminus
    letI instIvlUnitHpiQfiveFinite : IsFiniteMeasure μfive := by
      refine ⟨?_⟩
      simpa [μfive, Measure.restrict_apply_univ] using hQfiveBounds.2.2
    letI instIvlUnitHpiQoneFinite : IsFiniteMeasure μone := by
      refine ⟨?_⟩
      simpa [μone, Measure.restrict_apply_univ] using hQoneBounds.2.2
    have hμonefive : μone ≤ μfive :=
      Measure.restrict_mono_set volume hwindows.1
    have hμminusfive : μminus ≤ μfive :=
      Measure.restrict_mono_set volume hwindows.2
    have hrangeFive : ∀ᵐ z ∂μfive, f z ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [μfive] using hrange
    have hnonnegFive : ∀ᵐ z ∂μfive, 0 ≤ f z :=
      hrangeFive.mono fun _ hz => hz.1
    have hUopen : IsOpen Ufive := hweak.1.1
    have hQeqU : Qfive =ᵐ[volume] Ufive :=
      ivlUnitHpiCylinderEqOpenAe Qfive Ufive rfl rfl
    have hfAEMeasurable : AEStronglyMeasurable f μfive :=
      ivlUnitHpiLocallyMemLpAEM hUopen hQeqU f hweak.1.2.2.1
    have hfL2 : MemLp f 2 μfive := by
      apply ivlUnitHpiBoundedL2 hQfiveBounds.2.2 f
        hfAEMeasurable
      simpa [μfive] using hrange
    have hGfive : MemLp G 2 μfive := by simpa [μfive] using hG
    have hfNorm : (eLpNorm f 2 μfive).toReal ≤ s := by
      have h := ivlUnitHpiBoundedNorm hQfiveBounds.2.2
        f hfL2 (by simpa [μfive] using hrange)
      simpa [s, μfive, Measure.restrict_apply hQfiveBounds.1] using h
    have hfInt : Integrable f μfive := hfL2.integrable (by norm_num)
    have hfIntMinus : Integrable f μminus := hfInt.mono_measure hμminusfive
    have hnonnegMinus : ∀ᵐ z ∂μminus, 0 ≤ f z :=
      hnonnegFive.filter_mono (ae_mono hμminusfive)
    have hmeanNonneg : 0 ≤ ∫ z in Qminus, f z ∂volume :=
      integral_nonneg_of_ae hnonnegMinus
    have hmeanVol : 0 < (volume Qminus).toReal := hQminusBounds.2.1
    let fAvg : ℝ := (volume Qminus).toReal⁻¹ *
      ∫ z in Qminus, f z ∂volume
    have hfAvgNonneg : 0 ≤ fAvg := by
      dsimp [fAvg]
      positivity
    let u : ℝ × GKEK.Phase d → ℝ := fun z => max (f z - fAvg) 0
    have hrangeOne : ∀ᵐ z ∂μone, f z ∈ Set.Icc (0 : ℝ) 1 :=
      hrangeFive.filter_mono (ae_mono hμonefive)
    have huRange : ∀ᵐ z ∂μone, u z ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [hrangeOne] with z hz
      constructor
      · exact le_max_right _ _
      · dsimp [u]
        exact max_le (by linarith [hz.2, hfAvgNonneg]) (by norm_num)
    have hfAEMeasurableOne : AEStronglyMeasurable f μone :=
      hfAEMeasurable.mono_ac (Measure.absolutelyContinuous_of_le hμonefive)
    have huAEMeasurable : AEStronglyMeasurable u μone := by
      exact ((continuous_id.sub continuous_const).max continuous_const)
        |>.comp_aestronglyMeasurable hfAEMeasurableOne
    have huL1 : MemLp u 1 μone := memLp_of_bounded huRange huAEMeasurable 1
    have huInt : Integrable u μone := huL1.integrable (by norm_num)
    have huNonneg : ∀ᵐ z ∂μone, 0 ≤ u z :=
      huRange.mono fun _ hz => hz.1
    have huIntegralNorm : (∫ z in Qone, u z ∂volume) =
        (eLpNorm u 1 μone).toReal := by
      change (∫ z, u z ∂μone) = _
      calc
        (∫ z, u z ∂μone) = ∫ z, ‖u z‖ ∂μone := by
          apply integral_congr_ae
          filter_upwards [huNonneg] with z hz
          rw [Real.norm_eq_abs, abs_of_nonneg hz]
        _ = (eLpNorm u 1 μone).toReal := by
          rw [← lpNorm_one_eq_integral_norm huL1.aestronglyMeasurable]
          rfl
    have hHPI' := hHPI ε hε hε1 A B f G hcoef hweak hfL2 hGfive hnonnegFive
    have hHPIu : eLpNorm u 1 μone ≤ ENNReal.ofReal CH *
        (ENNReal.ofReal (Real.rpow ε (-((d : ℝ) + 2))) *
          eLpNorm G 1 μfive +
        ENNReal.ofReal (Real.rpow ε (1 / 3 : ℝ)) *
          eLpNorm f 2 μfive) := by
      simpa [u, fAvg, μone, μfive, Qone, Qminus, Qfive] using hHPI'
    have hGone : MemLp G 1 μfive := hGfive.mono_exponent (by norm_num)
    let a : ℝ := Real.rpow ε (-((d : ℝ) + 2))
    let b : ℝ := Real.rpow ε (1 / 3 : ℝ)
    have ha : 0 ≤ a := by dsimp [a]; exact Real.rpow_nonneg hε.le _
    have hb : 0 ≤ b := by dsimp [b]; exact Real.rpow_nonneg hε.le _
    have htermG : ENNReal.ofReal a * eLpNorm G 1 μfive ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hGone.eLpNorm_ne_top
    have htermF : ENNReal.ofReal b * eLpNorm f 2 μfive ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfL2.eLpNorm_ne_top
    have hsum : ENNReal.ofReal a * eLpNorm G 1 μfive +
        ENNReal.ofReal b * eLpNorm f 2 μfive ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨htermG, htermF⟩
    have htotal : ENNReal.ofReal CH *
        (ENNReal.ofReal a * eLpNorm G 1 μfive +
          ENNReal.ofReal b * eLpNorm f 2 μfive) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum
    have hrealHPI : (eLpNorm u 1 μone).toReal ≤
        CH * (a * (eLpNorm G 1 μfive).toReal +
          b * (eLpNorm f 2 μfive).toReal) := by
      have h := ENNReal.toReal_mono htotal hHPIu
      rw [ENNReal.toReal_mul,
        ENNReal.toReal_add htermG htermF,
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hCH.le,
        ENNReal.toReal_ofReal ha,
        ENNReal.toReal_ofReal hb] at h
      simpa [a, b] using h
    have havg : (∫ z in Qminus, f z ∂volume) / (volume Qminus).toReal = fAvg := by
      dsimp [fAvg]
      rw [div_eq_mul_inv]
      ring
    have htargetIntegral :
        (∫ z in Qone,
          max (f z - (∫ w in Qminus, f w ∂volume) / (volume Qminus).toReal) 0
          ∂volume) = ∫ z in Qone, u z ∂volume := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by simp [u, havg]
    have hk : 0 < k := by
      dsimp [k]
      exact div_pos hCH hQoneBounds.2.1
    have hs : 0 ≤ s := by dsimp [s]; positivity
    have hkC : k ≤ C := by
      dsimp [C]
      nlinarith [mul_nonneg (le_of_lt hk) hs]
    have hksC : k * s ≤ C := by
      dsimp [C]
      nlinarith [mul_nonneg (le_of_lt hk) hs]
    have hgnonneg : 0 ≤ (eLpNorm G 1 μfive).toReal := ENNReal.toReal_nonneg
    have hcoeff : k * (a * (eLpNorm G 1 μfive).toReal +
        b * (eLpNorm f 2 μfive).toReal) ≤
        C * a * (eLpNorm G 1 μfive).toReal + C * b := by
      have hcoefG : k * a * (eLpNorm G 1 μfive).toReal ≤
          C * a * (eLpNorm G 1 μfive).toReal := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hkC ha) hgnonneg
      have hcoefF : k * (eLpNorm f 2 μfive).toReal ≤ C :=
        (mul_le_mul_of_nonneg_left hfNorm (le_of_lt hk)).trans hksC
      calc
        k * (a * (eLpNorm G 1 μfive).toReal +
            b * (eLpNorm f 2 μfive).toReal) =
            k * a * (eLpNorm G 1 μfive).toReal +
              b * (k * (eLpNorm f 2 μfive).toReal) := by ring
        _ ≤ C * a * (eLpNorm G 1 μfive).toReal + b * C :=
          add_le_add hcoefG (mul_le_mul_of_nonneg_left hcoefF hb)
        _ = C * a * (eLpNorm G 1 μfive).toReal + C * b := by ring
    have hdiv :
        (∫ z in Qone, u z ∂volume) / (volume Qone).toReal ≤
          k * (a * (eLpNorm G 1 μfive).toReal +
            b * (eLpNorm f 2 μfive).toReal) := by
      rw [huIntegralNorm]
      calc
        (eLpNorm u 1 μone).toReal / (volume Qone).toReal ≤
            (CH * (a * (eLpNorm G 1 μfive).toReal +
              b * (eLpNorm f 2 μfive).toReal)) / (volume Qone).toReal :=
          div_le_div_of_nonneg_right hrealHPI hQoneBounds.2.1.le
        _ = k * (a * (eLpNorm G 1 μfive).toReal +
            b * (eLpNorm f 2 μfive).toReal) := by
          dsimp [k]
          ring
    calc
      (∫ z in Qone,
        max (f z - (∫ w in Qminus, f w ∂volume) / (volume Qminus).toReal) 0
        ∂volume) / (volume Qone).toReal =
          (∫ z in Qone, u z ∂volume) / (volume Qone).toReal := by rw [htargetIntegral]
      _ ≤ k * (a * (eLpNorm G 1 μfive).toReal +
          b * (eLpNorm f 2 μfive).toReal) := hdiv
      _ ≤ C * a * (eLpNorm G 1 μfive).toReal + C * b := hcoeff
      _ = C * Real.rpow ε (-((d : ℝ) + 2)) *
            (eLpNorm G 1 (volume.restrict Qfive)).toReal +
          C * Real.rpow ε (1 / 3 : ℝ) := by
            simp [a, b, μfive]

end GKEK.Internal.Regularity

end
