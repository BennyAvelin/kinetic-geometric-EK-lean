/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.LemKineticUpperTruncations
public import GeometricKineticEK.Helper.Wells.LemThermalRescaling

/-!
# Uniform thermal weak subsolution class
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GKEK.Internal.Wells

private theorem kineticUpperTopFace_null {d : ℕ} :
    volume {z : ℝ × GKEK.Phase d | z.1 = (1 / 8 : ℝ)} = 0 := by
  rw [show {z : ℝ × GKEK.Phase d | z.1 = (1 / 8 : ℝ)} =
      ({(1 / 8 : ℝ)} : Set ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)) by
        ext z
        simp]
  rw [MeasureTheory.Measure.volume_eq_prod ℝ (GKEK.Phase d),
    MeasureTheory.Measure.prod_prod]
  simp

private theorem kineticUpperOpenCylinder_ae_closed {d : ℕ} :
    kineticUpperCylinder (d := d) 1 =ᵐ[volume]
      GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (1 / 8, (0 : GKEK.Phase d)) := by
  have hnotTop : ∀ᵐ z : ℝ × GKEK.Phase d ∂volume,
      z.1 ≠ (1 / 8 : ℝ) := by
    rw [ae_iff]
    simpa using kineticUpperTopFace_null (d := d)
  filter_upwards [hnotTop] with (z : ℝ × GKEK.Phase d) hz
  simp only [kineticUpperCylinder, GKEK.kineticCylinder,
    GKEK.Phase.q, GKEK.Phase.p, one_div]
  constructor
  · rintro ⟨htlo, hthi, hq, hp⟩
    refine ⟨htlo, hthi.le, ?_, ?_⟩
    · simpa only [WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero,
        sub_zero, smul_zero] using hq
    · simpa only [WithLp.ofLp_zero, Prod.snd_zero, sub_zero] using hp
  · rintro ⟨htlo, hthi, hq, hp⟩
    refine ⟨htlo, lt_of_le_of_ne hthi (by simpa using hz), ?_, ?_⟩
    · simpa only [WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero,
        sub_zero, smul_zero] using hq
    · simpa only [WithLp.ofLp_zero, Prod.snd_zero, sub_zero] using hp

private theorem kineticUpperMemLp_closed_of_open {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {f : ℝ × GKEK.Phase d → E} {p : ℝ≥0∞}
    (hf : MemLp f p (volume.restrict (kineticUpperCylinder (d := d) 1))) :
    MemLp f p (volume.restrict (GKEK.kineticCylinder (d := d) 1
      (by norm_num) (1 / 8, (0 : GKEK.Phase d)))) := by
  rw [← MeasureTheory.Measure.restrict_congr_set
    (kineticUpperOpenCylinder_ae_closed (d := d))]
  exact hf

private theorem kineticUpperAE_closed_of_open {d : ℕ}
    {P : ℝ × GKEK.Phase d → Prop}
    (hP : ∀ᵐ z ∂(volume.restrict (kineticUpperCylinder (d := d) 1)), P z) :
    ∀ᵐ z ∂(volume.restrict (GKEK.kineticCylinder (d := d) 1
      (by norm_num) (1 / 8, (0 : GKEK.Phase d)))), P z := by
  rw [← MeasureTheory.Measure.restrict_congr_set
    (kineticUpperOpenCylinder_ae_closed (d := d))]
  exact hP

private theorem kineticUpperThermalPhase_measurable {d : ℕ}
    (x₀ : GKEK.Phase d) (ε : ℝ) (hε : 0 < ε) (hεle : ε ≤ 1) :
    Measurable (fun y : ℝ × GKEK.Phase d =>
      (thermalRescaling x₀ 1 ε (Or.inl rfl) hε hεle y).2) := by
  have hq : Continuous (fun y : ℝ × GKEK.Phase d => y.2.q) := by
    change Continuous (fun y : ℝ × GKEK.Phase d =>
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) y.2).1)
    fun_prop
  have hp : Continuous (fun y : ℝ × GKEK.Phase d => y.2.p) := by
    change Continuous (fun y : ℝ × GKEK.Phase d =>
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) y.2).2)
    fun_prop
  let F : ℝ × GKEK.Phase d → GKEK.Phase d := fun y =>
    (thermalRescaling x₀ 1 ε (Or.inl rfl) hε hεle y).2
  have hF_eq : F = fun y => GKEK.Phase.mk
      (x₀.q + (ε * y.1) • x₀.p + ε ^ 2 • y.2.q)
      (x₀.p + ε • y.2.p) := by
    funext y
    simp [F, thermalRescaling, GKEK.Phase.mk, one_mul]
  have hcont : Continuous F := by
    rw [hF_eq]
    change Continuous (fun y : ℝ × GKEK.Phase d => WithLp.toLp 2
      (x₀.q + (ε * y.1) • x₀.p + ε ^ 2 • y.2.q,
        x₀.p + ε • y.2.p))
    fun_prop
  exact hcont.measurable

private theorem kineticUpperThermalPullback_ae_notMem {d : ℕ}
    (Q : Set (ℝ × GKEK.Phase d)) (D : Set (GKEK.Phase d))
    (Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d)
    (ε : ℝ)
    (hprojection : ∀ Ephase : Set (GKEK.Phase d),
      (∀ z ∈ Q, (Φ z).2 ∈ Ephase) →
      ∀ φ : GKEK.Phase d → ℝ≥0∞, AEMeasurable φ (volume.restrict Ephase) →
        ∫⁻ z, φ (Φ z).2 ∂(volume.restrict Q) ≤
          ENNReal.ofReal (1 / ε ^ (3 * d)) *
            ∫⁻ x, φ x ∂(volume.restrict Ephase))
    (himage : ∀ z ∈ Q, (Φ z).2 ∈ D)
    (A : Set (GKEK.Phase d))
    (hA_null : (volume.restrict D) A = 0)
    (hA_nullMeas : NullMeasurableSet A (volume.restrict D))
    (hcomp : AEMeasurable
      (fun z => (A.indicator fun _ => (1 : ℝ≥0∞)) ((Φ z).2))
      (volume.restrict Q)) :
    ∀ᵐ z ∂(volume.restrict Q), (Φ z).2 ∉ A := by
  let φ : GKEK.Phase d → ℝ≥0∞ := A.indicator fun _ => 1
  have hφ : AEMeasurable φ (volume.restrict D) := by
    exact (aemeasurable_indicator_const_iff (1 : ℝ≥0∞)).2 hA_nullMeas
  have hφzero : ∫⁻ x, φ x ∂(volume.restrict D) = 0 := by
    calc
      ∫⁻ x, φ x ∂(volume.restrict D) = (volume.restrict D) A := by
        exact lintegral_indicator_one₀ hA_nullMeas
      _ = 0 := hA_null
  have hpush := hprojection D himage φ hφ
  have hleft : ∫⁻ z, φ (Φ z).2 ∂(volume.restrict Q) = 0 := by
    have hle : ∫⁻ z, φ (Φ z).2 ∂(volume.restrict Q) ≤ 0 := by
      simpa [hφzero] using hpush
    exact le_antisymm hle (by positivity)
  have hzero : (fun z => φ ((Φ z).2)) =ᵐ[volume.restrict Q] 0 :=
    (lintegral_eq_zero_iff' hcomp).mp hleft
  filter_upwards [hzero] with z hz
  by_contra hzA
  have hone : φ ((Φ z).2) = 1 := by simp [φ, hzA]
  rw [hz] at hone
  norm_num at hone

private theorem kineticUpperThermalPullback_eNorm_bound {d : ℕ}
    (Q : Set (ℝ × GKEK.Phase d)) (D : Set (GKEK.Phase d))
    (Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d)
    (ε : ℝ)
    (hprojection : ∀ Ephase : Set (GKEK.Phase d),
      (∀ z ∈ Q, (Φ z).2 ∈ Ephase) →
      ∀ φ : GKEK.Phase d → ℝ≥0∞, AEMeasurable φ (volume.restrict Ephase) →
        ∫⁻ z, φ (Φ z).2 ∂(volume.restrict Q) ≤
          ENNReal.ofReal (1 / ε ^ (3 * d)) *
            ∫⁻ x, φ x ∂(volume.restrict Ephase))
    (himage : ∀ z ∈ Q, (Φ z).2 ∈ D)
    (f : GKEK.Phase d → ℝ)
    (hf : MemLp f (⊤ : ℝ≥0∞) (volume.restrict D))
    (hZ : MemLp (fun z => f ((Φ z).2)) (2 : ℝ≥0∞)
      (volume.restrict Q)) :
    ∀ᵐ z ∂(volume.restrict Q),
      ‖f ((Φ z).2)‖ₑ ≤ eLpNormEssSup f (volume.restrict D) := by
  let bad : Set (GKEK.Phase d) :=
    {x | eLpNormEssSup f (volume.restrict D) < ‖f x‖ₑ}
  have hnorm : AEMeasurable (fun x => ‖f x‖ₑ) (volume.restrict D) :=
    hf.aestronglyMeasurable.eNorm
  have hbadMeas : NullMeasurableSet bad (volume.restrict D) := by
    exact hnorm.nullMeasurableSet_preimage isOpen_Ioi.measurableSet
  have hbadNull : (volume.restrict D) bad = 0 := by
    have hgood := eNorm_ae_le_eLpNormEssSup f (volume.restrict D)
    rw [ae_iff] at hgood
    simpa [bad, not_le] using hgood
  let badPull : Set (ℝ × GKEK.Phase d) :=
    {z | eLpNormEssSup f (volume.restrict D) < ‖f ((Φ z).2)‖ₑ}
  have hbadPullMeas : NullMeasurableSet badPull (volume.restrict Q) := by
    exact hZ.aestronglyMeasurable.eNorm.nullMeasurableSet_preimage
      isOpen_Ioi.measurableSet
  have hcomp : AEMeasurable
      (fun z => bad.indicator (fun _ => (1 : ℝ≥0∞)) ((Φ z).2))
      (volume.restrict Q) := by
    have h' : AEMeasurable (badPull.indicator (fun _ => (1 : ℝ≥0∞)))
        (volume.restrict Q) :=
      (aemeasurable_indicator_const_iff (1 : ℝ≥0∞)).2 hbadPullMeas
    convert h' using 1
    funext z
    by_cases hz : eLpNormEssSup f (volume.restrict D) < ‖f ((Φ z).2)‖ₑ
    · simp [badPull, bad, hz]
    · simp [badPull, bad, hz]
  have hnot := kineticUpperThermalPullback_ae_notMem Q D Φ ε hprojection
    himage bad hbadNull hbadMeas hcomp
  filter_upwards [hnot] with z hz
  simpa [bad, not_lt] using hz

set_option linter.style.longLine false in
set_option linter.unusedVariables false in
/-- The thermal subsolution step in the proof of Lemma (lem:kinetic-upper): one temperature
threshold and one drift bound give the zero-source thermal subsolution class on the fixed translated
unit cylinder, uniformly over its center and all physical data. -/
theorem kinetic_upper_thermal_subsolution {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (D₀ D₁ : Set (GKEK.Phase d))
    (hD₀_open : IsOpen D₀) (hD₁_open : IsOpen D₁)
    (hD₁_bounded : Bornology.IsBounded D₁)
    (hD₀_compact : IsCompact (closure D₀)) (hD₀D₁ : closure D₀ ⊆ D₁)
    (γ : ℝ) (hγ : 0 < γ) :
    ∃ ε₀ Bstar : ℝ, ∃ hε₀le : ε₀ ≤ 1,
      0 < ε₀ ∧ 0 ≤ Bstar ∧
      ∀ (x₀ : GKEK.Phase d) (hx₀ : x₀ ∈ closure D₀)
        (ε : ℝ) (hε : 0 < ε) (hεsmall : ε ≤ ε₀)
        (κ w : GKEK.Phase d → ℝ)
        (hκ_nonneg : ∀ᵐ x ∂(volume.restrict D₁), 0 ≤ κ x)
        (hκ_bounded : GKEK.EssentiallyBoundedOn volume D₁ κ)
        (hW_nonneg : ∀ᵐ x ∂(volume.restrict D₁), 0 ≤ w x)
        (hW_bounded : GKEK.EssentiallyBoundedOn volume D₁ w)
        (G : GKEK.Phase d → GKEK.Pos d)
        (hG : GKEK.HasWeakMomentumGradientOn D₁ w G)
        (hEq : GKEK.WeakNegativeGeneratorEquationOn .adjoint D₁ U γ ε w
          (fun x => -κ x * w x)),
        let Φ := thermalRescaling x₀ 1 ε (Or.inl rfl) hε
          (le_trans hεsmall hε₀le)
        let Q := kineticUpperCylinder (d := d) 1
        let Z : ℝ × GKEK.Phase d → ℝ := fun z => w (Φ z).2
        let B : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
          gradient U (Φ z).2.q - γ • (Φ z).2.p
        (∀ᵐ z ∂(volume.restrict Q), ‖B z‖ ≤ Bstar) ∧
          GKEK.IsKineticCylinderUpperBoundSubsolution 1 (by norm_num)
            (1 / 8, (0 : GKEK.Phase d)) γ 1 B Z := by
  let Q : Set (ℝ × GKEK.Phase d) := kineticUpperCylinder (d := d) 1
  have hQ_open : IsOpen Q := by
    dsimp [Q, kineticUpperCylinder]
    change IsOpen {z : ℝ × GKEK.Phase d |
      1 / 8 - (1 : ℝ) ^ 2 < z.1 ∧ z.1 < 1 / 8 ∧
        ‖z.2.q‖ < (1 : ℝ) ^ 3 ∧ ‖z.2.p‖ < 1}
    have hq : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.q‖) := by
      fun_prop [GKEK.Phase.q]
    have hp : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.p‖) := by
      fun_prop [GKEK.Phase.p]
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt hq continuous_const).inter (isOpen_lt hp continuous_const)))
  have hQ_bounded : Bornology.IsBounded Q := by
    have hQsub : Q ⊆ Metric.closedBall (0 : ℝ × GKEK.Phase d) 3 := by
      intro z hz
      dsimp [Q, kineticUpperCylinder] at hz
      change 1 / 8 - (1 : ℝ) ^ 2 < z.1 ∧ z.1 < 1 / 8 ∧
        ‖z.2.q‖ < (1 : ℝ) ^ 3 ∧ ‖z.2.p‖ < 1 at hz
      rcases hz with ⟨htlo, hthi, hq, hp⟩
      change dist z 0 ≤ 3
      rw [dist_zero_right, Prod.norm_mk]
      have ht : ‖z.1‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith
      have hx : ‖z.2‖ ≤ 2 := by
        calc
          ‖z.2‖ = ‖GKEK.Phase.mk z.2.q 0 + GKEK.Phase.mk 0 z.2.p‖ := by
            congr 1
            calc
              z.2 = GKEK.Phase.mk z.2.q z.2.p := by
                apply WithLp.ofLp_injective 2
                change WithLp.ofLp z.2 =
                  ((WithLp.ofLp z.2).1, (WithLp.ofLp z.2).2)
                exact (Prod.eta _).symm
              _ = GKEK.Phase.mk z.2.q 0 + GKEK.Phase.mk 0 z.2.p := by
                apply WithLp.ofLp_injective 2
                simp only [GKEK.Phase.mk, WithLp.ofLp_add,
                  WithLp.ofLp_toLp]
                exact Prod.ext (by simp) (by simp)
          _ ≤ ‖GKEK.Phase.mk z.2.q 0‖ + ‖GKEK.Phase.mk 0 z.2.p‖ := norm_add_le _ _
          _ = ‖z.2.q‖ + ‖z.2.p‖ := by
            simp [GKEK.Phase.mk, WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]
          _ ≤ 2 := by linarith
      exact max_le (by linarith) (by linarith)
    exact Metric.isBounded_closedBall.subset hQsub
  have hQ_time : volume (Prod.fst '' Q) ≤ ENNReal.ofReal 1 := by
    have himage : Prod.fst '' Q ⊆ Set.Ioo (-(7 / 8 : ℝ)) (1 / 8 : ℝ) := by
      rintro t ⟨z, hz, rfl⟩
      dsimp [Q, kineticUpperCylinder] at hz
      change 1 / 8 - (1 : ℝ) ^ 2 < z.1 ∧ z.1 < 1 / 8 ∧
        ‖z.2.q‖ < (1 : ℝ) ^ 3 ∧ ‖z.2.p‖ < 1 at hz
      constructor
      · nlinarith [hz.1]
      · exact hz.2.1
    calc
      volume (Prod.fst '' Q) ≤ volume (Set.Ioo (-(7 / 8 : ℝ)) (1 / 8 : ℝ)) :=
        measure_mono himage
      _ = ENNReal.ofReal 1 := by norm_num [Real.volume_Ioo]
  obtain ⟨K', hK'compact, hK'D₁, ε₀, hε₀pos, hε₀le, Bstar, hBstar,
      hthermalProjection, hthermalNorm, hthermal⟩ :=
    thermal_rescaling_lemma U hU_lip γ hγ (closure D₀) D₁ hD₀_compact hD₀D₁
      hD₁_open Q hQ_open hQ_bounded 1 (by norm_num) hQ_time
  refine ⟨ε₀, Bstar, hε₀le, hε₀pos, hBstar, ?_⟩
  intro x₀ hx₀ ε hε hεsmall κ w hκ_nonneg hκ_bounded hW_nonneg hW_bounded G hG hEq
  let Φ := thermalRescaling x₀ 1 ε (Or.inl rfl) hε (le_trans hεsmall hε₀le)
  let Z : ℝ × GKEK.Phase d → ℝ := fun z => w (Φ z).2
  let B : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    gradient U (Φ z).2.q - γ • (Φ z).2.p
  have hΦmeas : Measurable (fun z : ℝ × GKEK.Phase d => (Φ z).2) := by
    simpa [Φ] using kineticUpperThermalPhase_measurable x₀ ε hε
      (le_trans hεsmall hε₀le)
  have hproj := hthermalNorm x₀ hx₀ 1 (Or.inl rfl) ε hε hεsmall
  have himageD₁ : ∀ z ∈ Q, (Φ z).2 ∈ D₁ := by
    intro z hz
    exact hK'D₁ (hthermalProjection x₀ hx₀ 1 (Or.inl rfl) ε hε hεsmall z hz)
  have hthermalData := hthermal x₀ hx₀ .adjoint 1 (Or.inl rfl)
    (Or.inr ⟨rfl, rfl⟩) ε hε hεsmall
  rcases hthermalData with ⟨_, hBbound, _, ⟨hineqBranch, _⟩⟩
  have hSob : GKEK.MomentumSobolevOn D₁ w := ⟨G, hG⟩
  have htrunc := kinetic_upper_truncations U hU_lip γ ε hγ hε D₁ hD₁_open
    w κ hW_bounded hκ_bounded hW_nonneg hκ_nonneg hSob hEq
  have hunitEq : kineticUpperCylinder (d := d) 1 =
      GKEK.kineticOpenCylinder 1 (by norm_num)
        (1 / 8, (0 : GKEK.Phase d)) :=
    kineticUpperCylinder_eq_kineticOpenCylinder 1 (by norm_num)
  have hmain : ∃ G₀ : ℝ × GKEK.Phase d → GKEK.Pos d,
      GKEK.WeakSubsolutionWithGradient
        (GKEK.kineticOpenCylinder 1 (by norm_num)
          (1 / 8, (0 : GKEK.Phase d)))
        (fun _ => γ • ContinuousLinearMap.id ℝ (GKEK.Pos d)) B (fun _ => 0) Z G₀ ∧
      MemLp G₀ (2 : ℝ≥0∞) (volume.restrict Q) ∧
      MemLp Z (2 : ℝ≥0∞) (volume.restrict Q) := by
    obtain ⟨G₀, hZ₀, hG₀, hweak⟩ := hineqBranch w (fun _ => 0) hSob
      (by intro K hK hKD; exact memLp_top_const (0 : ℝ))
      (by
        intro φ hφ hφD hφnonneg
        have hle := htrunc.1 φ hφ hφD hφnonneg
        simpa using hle)
    refine ⟨G₀, ?_, hG₀, hZ₀⟩
    simpa [Q, hunitEq, Z, Φ, mul_one] using hweak
  rcases hmain with ⟨G₀, hweak₀, hG₀, hZtwo⟩
  have hbadWnull : (volume.restrict D₁) {x | w x < 0} = 0 := by
    have hgood := hW_nonneg
    rw [ae_iff] at hgood
    simpa [not_le] using hgood
  have hbadWmeas : NullMeasurableSet {x | w x < 0} (volume.restrict D₁) :=
    hW_bounded.aestronglyMeasurable.aemeasurable.nullMeasurableSet_preimage
      isOpen_Iio.measurableSet
  let badWpull : Set (ℝ × GKEK.Phase d) := {z | Z z < 0}
  have hbadWpullMeas : NullMeasurableSet badWpull (volume.restrict Q) := by
    have hZmeas : AEMeasurable Z (volume.restrict Q) :=
      hZtwo.aestronglyMeasurable.aemeasurable
    exact hZmeas.nullMeasurableSet_preimage isOpen_Iio.measurableSet
  have hWcomp : AEMeasurable
      (fun z => ({x | w x < 0}.indicator (fun _ => (1 : ℝ≥0∞))) ((Φ z).2))
      (volume.restrict Q) := by
    have h' : AEMeasurable (badWpull.indicator (fun _ => (1 : ℝ≥0∞)))
        (volume.restrict Q) :=
      (aemeasurable_indicator_const_iff (1 : ℝ≥0∞)).2 hbadWpullMeas
    convert h' using 1
    funext z
    by_cases hz : w ((Φ z).2) < 0
    · simp [badWpull, Z, hz]
    · simp [badWpull, Z, hz]
  have hWpull_nonneg := kineticUpperThermalPullback_ae_notMem Q D₁ Φ ε
    hproj himageD₁ {x | w x < 0} hbadWnull hbadWmeas hWcomp
  have hWboundSup : eLpNormEssSup w (volume.restrict D₁) < ⊤ := by
    rw [← eLpNorm_exponent_top hW_bounded.aestronglyMeasurable]
    exact hW_bounded.eLpNorm_lt_top
  have hWpull_bound := kineticUpperThermalPullback_eNorm_bound Q D₁ Φ ε
    hproj himageD₁ w hW_bounded hZtwo
  have hZtop : GKEK.EssentiallyBoundedOn volume Q Z := by
    change MemLp Z ⊤ (volume.restrict Q)
    apply memLp_top_of_bound_eNorm hZtwo.aestronglyMeasurable
      (eLpNormEssSup w (volume.restrict D₁)).toNNReal
    filter_upwards [hWpull_bound] with z hz
    rw [← ENNReal.coe_toNNReal hWboundSup.ne]
    have hz' : (‖w ((Φ z).2)‖₊ : ℝ≥0∞) ≤
        (eLpNormEssSup w (volume.restrict D₁)).toNNReal := by
      simpa [eNorm_eq_nnNorm, ENNReal.coe_toNNReal hWboundSup.ne] using hz
    simpa [Z] using hz'
  have hBmeas : Measurable B := by
    have hgrad : Measurable (gradient U) := by
      change Measurable (fun x =>
        (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm (fderiv ℝ U x))
      exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.continuous.measurable.comp
        (measurable_fderiv ℝ U)
    have hq : Measurable (fun z : ℝ × GKEK.Phase d => (Φ z).2.q) := by
      have hq' : Continuous fun x : GKEK.Phase d => x.q := by fun_prop [GKEK.Phase.q]
      exact hq'.measurable.comp hΦmeas
    have hp : Measurable (fun z : ℝ × GKEK.Phase d => (Φ z).2.p) := by
      have hp' : Continuous fun x : GKEK.Phase d => x.p := by fun_prop [GKEK.Phase.p]
      exact hp'.measurable.comp hΦmeas
    change Measurable (fun z =>
      gradient U ((Φ z).2.q) - γ • (Φ z).2.p)
    exact (hgrad.comp hq).sub
      ((measurable_const : Measurable (fun _ : ℝ × GKEK.Phase d => γ)).smul hp)
  have hBtop : GKEK.EssentiallyBoundedVectorOn volume Q B := by
    change MemLp B ⊤ (volume.restrict Q)
    apply memLp_top_of_bound hBmeas.aestronglyMeasurable Bstar
    simpa [B, Φ, one_smul] using hBbound
  have hBtopClosed : GKEK.EssentiallyBoundedVectorOn volume
      (GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (1 / 8, (0 : GKEK.Phase d))) B := by
    change MemLp B ⊤ (volume.restrict Q) at hBtop
    exact kineticUpperMemLp_closed_of_open hBtop
  have hZtopClosed : GKEK.EssentiallyBoundedOn volume
      (GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (1 / 8, (0 : GKEK.Phase d))) Z := by
    change MemLp Z ⊤ (volume.restrict Q) at hZtop
    exact kineticUpperMemLp_closed_of_open hZtop
  have hZnonnegOpen : ∀ᵐ z ∂(volume.restrict Q), 0 ≤ Z z := by
    filter_upwards [hWpull_nonneg] with z hz
    exact le_of_not_gt (by simpa using hz)
  have hZnonnegClosed := kineticUpperAE_closed_of_open hZnonnegOpen
  refine ⟨?_, ?_⟩
  · simpa [B, Φ, one_smul] using hBbound
  · refine ⟨hZnonnegClosed, ⟨G₀, ?_⟩⟩
    refine ⟨(by simpa [mul_one] using hweak₀), hZtopClosed,
      kineticUpperMemLp_closed_of_open hG₀,
      hBtopClosed, ?_⟩
    · intro C hC
      have htruncSob : GKEK.MomentumSobolevOn D₁ (fun x => max (w x - C) 0) :=
        (htrunc.2 C).1
      have htruncIneq := (htrunc.2 C).2
      obtain ⟨G_C, hZC, hGC, hweakC⟩ :=
        hineqBranch (fun x => max (w x - C) 0) (fun _ => 0) htruncSob
          (by intro K hK hKD; exact memLp_top_const (0 : ℝ))
          (by
            intro φ hφ hφD hφnonneg
            have hle := htruncIneq φ hφ hφD hφnonneg
            simpa using hle)
      refine ⟨G_C, ?_, kineticUpperMemLp_closed_of_open hGC⟩
      simpa [Q, hunitEq, Z, Φ, mul_one] using hweakC

end GKEK.Internal.Wells

end
