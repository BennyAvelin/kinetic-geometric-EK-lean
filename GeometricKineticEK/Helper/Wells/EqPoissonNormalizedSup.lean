/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqPoissonNormalizedL2
public import GeometricKineticEK.Helper.Wells.EqPoissonNormalization
public import GeometricKineticEK.Helper.Wells.EqPoissonNormalizedSupManuscriptUpperRoute
public import GeometricKineticEK.Helper.Wells.EqThermalNorm
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessCenteredSubsolutions
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessContinuity
public import GeometricKineticEK.Helper.Wells.EqPoissonLogLocalEnergy
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessThermalHarnackNotes.CutoffEnergy
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessInteriorComponent
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessGeometricMean
public import GeometricKineticEK.Helper.Wells.EqPoissonLogEquation.RepresentativeData

/-! # Normalized pointwise deviation on the interior phase set -/

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped ENNReal

namespace GKEK.Internal.Wells

private theorem poissonNormalizedSup_kineticUpperCylinder_open {d : ℕ} (r : ℝ) :
    IsOpen (kineticUpperCylinder (d := d) r) := by
  change IsOpen {z : ℝ × GKEK.Phase d |
    1 / 8 - r ^ 2 < z.1 ∧ z.1 < 1 / 8 ∧ ‖z.2.q‖ < r ^ 3 ∧ ‖z.2.p‖ < r}
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.q‖) := by
    fun_prop [GKEK.Phase.q]
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.p‖) := by
    fun_prop [GKEK.Phase.p]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt hq continuous_const).inter (isOpen_lt hp continuous_const)))

private theorem poissonNormalizedSup_upperCylinder_bounded {d : ℕ} :
    Bornology.IsBounded (kineticUpperCylinder (d := d) 1) := by
  apply (Metric.isBounded_iff_subset_closedBall (0 : ℝ × GKEK.Phase d)).2
  refine ⟨3, ?_⟩
  intro z hz
  change 1 / 8 - (1 : ℝ) ^ 2 < z.1 ∧ z.1 < 1 / 8 ∧
    ‖z.2.q‖ < (1 : ℝ) ^ 3 ∧ ‖z.2.p‖ < 1 at hz
  have ht : ‖z.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> norm_num at hz ⊢ <;> linarith
  have hphase : ‖z.2‖ ≤ 2 := by
    have hsq : ‖z.2‖ ^ 2 = ‖z.2.q‖ ^ 2 + ‖z.2.p‖ ^ 2 := by
      simpa [GKEK.Phase.q, GKEK.Phase.p] using
        WithLp.prod_norm_sq_eq_of_L2 z.2
    have hq : 0 ≤ ‖z.2.q‖ := norm_nonneg _
    have hp : 0 ≤ ‖z.2.p‖ := norm_nonneg _
    have hx : 0 ≤ ‖z.2‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖z.2‖ - 2)]
  have hnorm : ‖z‖ ≤ 3 := by
    rw [norm_prod_le_iff]
    exact ⟨ht.trans (by norm_num), hphase.trans (by norm_num)⟩
  simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm

private theorem poissonNormalizedSup_upperCylinder_timeMeasure_le {d : ℕ} :
    volume (Prod.fst '' kineticUpperCylinder (d := d) 1) ≤ ENNReal.ofReal 1 := by
  have hsubset : Prod.fst '' kineticUpperCylinder (d := d) 1 ⊆
      Set.Ioo (1 / 8 - (1 : ℝ) ^ 2) (1 / 8) := by
    rintro t ⟨z, hz, rfl⟩
    change 1 / 8 - (1 : ℝ) ^ 2 < z.1 ∧ z.1 < 1 / 8 ∧ _ at hz
    exact ⟨hz.1, hz.2.1⟩
  calc
    volume (Prod.fst '' kineticUpperCylinder (d := d) 1) ≤
        volume (Set.Ioo (1 / 8 - (1 : ℝ) ^ 2) (1 / 8)) := measure_mono hsubset
    _ = ENNReal.ofReal 1 := by rw [Real.volume_Ioo]; norm_num

private theorem poissonNormalizedSup_upper_subset_closed {d : ℕ} (r : ℝ) (hr : 0 < r) :
    kineticUpperCylinder (d := d) r ⊆
      GKEK.kineticCylinder r hr (1 / 8, (0 : GKEK.Phase d)) := by
  rw [kineticUpperCylinder_eq_kineticOpenCylinder r hr]
  intro z hz
  simp only [GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p,
    Set.mem_ofPred_eq] at hz
  simp only [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
    Set.mem_ofPred_eq]
  exact ⟨hz.1, hz.2.1.le, hz.2.2.1, hz.2.2.2⟩

private theorem poissonNormalizedSup_thermalPhaseContinuous {d : ℕ}
    (xbar : GKEK.Phase d) (ε : ℝ) (hε : 0 < ε) (hεle : ε ≤ 1) :
    Continuous (fun z : ℝ × GKEK.Phase d =>
      (thermalRescaling xbar (-1) ε (Or.inr rfl) hε hεle z).2) := by
  change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.toLp 2
    (xbar.q + ((-1 : ℝ) * ε * z.1) • xbar.p + ((-1 : ℝ) * ε ^ 2) • z.2.q,
      xbar.p + ε • z.2.p))
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) :=
    (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) :=
    (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hqf : Continuous (fun z : ℝ × GKEK.Phase d =>
      xbar.q + ((-1 : ℝ) * ε * z.1) • xbar.p +
        ((-1 : ℝ) * ε ^ 2) • z.2.q) := by
    have hshear : Continuous (fun z : ℝ × GKEK.Phase d =>
        ((-1 : ℝ) * ε * z.1) • xbar.p) :=
      (continuous_const.mul continuous_fst).smul continuous_const
    have hscale : Continuous (fun z : ℝ × GKEK.Phase d =>
        ((-1 : ℝ) * ε ^ 2) • z.2.q) :=
      hq.const_smul ((-1 : ℝ) * ε ^ 2)
    exact (continuous_const.add hshear).add hscale
  have hpf : Continuous (fun z : ℝ × GKEK.Phase d => xbar.p + ε • z.2.p) :=
    continuous_const.add (hp.const_smul ε)
  exact (WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp
    (hqf.prodMk hpf)

private theorem poissonNormalizedSup_eLpNormTwo_toReal {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : MemLp f (2 : ℝ≥0∞) μ) :
    (eLpNorm f 2 μ).toReal = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  rw [ENNReal.toReal_ofReal (by positivity)]
  simp [Real.sqrt_eq_rpow]

private theorem poissonNormalizedSup_pullbackL2 {d : ℕ}
    (xbar : GKEK.Phase d) (ε : ℝ) (hε : 0 < ε) (hεle : ε ≤ 1)
    (Q : Set (ℝ × GKEK.Phase d)) (hQopen : IsOpen Q)
    (hQbounded : Bornology.IsBounded Q) (hQtime : volume (Prod.fst '' Q) ≤ ENNReal.ofReal 1)
    (E : Set (GKEK.Phase d))
    (hprojection : ∀ z ∈ Q,
      (thermalRescaling xbar (-1) ε (Or.inr rfl) hε hεle z).2 ∈ E)
    (w : GKEK.Phase d → ℝ) (hw : MemLp w (2 : ℝ≥0∞) (volume.restrict E)) :
    MemLp (fun z => w (thermalRescaling xbar (-1) ε (Or.inr rfl) hε hεle z).2)
        (2 : ℝ≥0∞) (volume.restrict Q) ∧
      (eLpNorm (fun z => w (thermalRescaling xbar (-1) ε (Or.inr rfl) hε hεle z).2)
        2 (volume.restrict Q)).toReal ≤
        ε ^ (-(3 * (d : ℝ) / 2)) * (eLpNorm w 2 (volume.restrict E)).toReal := by
  classical
  let F : ℝ × GKEK.Phase d → GKEK.Phase d := fun z =>
    (thermalRescaling xbar (-1) ε (Or.inr rfl) hε hεle z).2
  have hF : Measurable F := by
    have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) :=
      (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
    have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) :=
      (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
    have hcont : Continuous F := by
      change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.toLp 2
        (xbar.q + ((-1 : ℝ) * ε * z.1) • xbar.p + ((-1 : ℝ) * ε ^ 2) • z.2.q,
          xbar.p + ε • z.2.p))
      have hqf : Continuous (fun z : ℝ × GKEK.Phase d =>
          xbar.q + ((-1 : ℝ) * ε * z.1) • xbar.p +
            ((-1 : ℝ) * ε ^ 2) • z.2.q) := by
        have hshear : Continuous (fun z : ℝ × GKEK.Phase d =>
            ((-1 : ℝ) * ε * z.1) • xbar.p) :=
          (continuous_const.mul continuous_fst).smul continuous_const
        have hscale : Continuous (fun z : ℝ × GKEK.Phase d =>
            ((-1 : ℝ) * ε ^ 2) • z.2.q) :=
          hq.const_smul ((-1 : ℝ) * ε ^ 2)
        exact (continuous_const.add hshear).add hscale
      have hpf : Continuous (fun z : ℝ × GKEK.Phase d =>
          xbar.p + ε • z.2.p) :=
        continuous_const.add (hp.const_smul ε)
      exact (WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp
        (hqf.prodMk hpf)
    exact hcont.measurable
  let c : ℝ≥0∞ := ENNReal.ofReal (1 / ε ^ (3 * d : ℕ))
  have hmap : Measure.map F (volume.restrict Q) ≤ c • volume.restrict E := by
    rw [Measure.le_iff]
    intro s hs
    let φ : GKEK.Phase d → ℝ≥0∞ := s.indicator 1
    have hφ : AEMeasurable φ (volume.restrict E) :=
      (measurable_const.indicator hs).aemeasurable
    have hthermal := thermal_norm xbar (-1) ε 1 (Or.inr rfl) hε hεle one_pos
      Q hQopen hQbounded hQtime E hprojection φ hφ
    have hleft : ∫⁻ z, φ (F z) ∂(volume.restrict Q) = Measure.map F (volume.restrict Q) s := by
      change ∫⁻ z, (F ⁻¹' s).indicator 1 z ∂(volume.restrict Q) = _
      rw [lintegral_indicator_one (hs.preimage hF), Measure.map_apply hF hs]
    have hright : ∫⁻ x, φ x ∂(volume.restrict E) = (volume.restrict E) s := by
      change ∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) x ∂(volume.restrict E) = _
      exact lintegral_indicator_one hs
    rw [hleft, hright] at hthermal
    simpa [F, c, smul_apply, smul_eq_mul] using hthermal
  have hscaled : MemLp w (2 : ℝ≥0∞) (c • volume.restrict E) := by
    apply hw.smul_measure
    exact ENNReal.ofReal_ne_top
  have hmapMem : MemLp w (2 : ℝ≥0∞) (Measure.map F (volume.restrict Q)) :=
    hscaled.mono_measure hmap
  have hpull : MemLp (fun z => w (F z)) (2 : ℝ≥0∞) (volume.restrict Q) :=
    hmapMem.comp_of_map hF.aemeasurable
  have hwSq : Integrable (fun x => w x ^ 2) (volume.restrict E) := by
    have h := (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hpullSq : Integrable (fun z => (w (F z)) ^ 2) (volume.restrict Q) := by
    have h := (memLp_two_iff_integrable_sq_norm hpull.aestronglyMeasurable).mp hpull
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hφAEM : AEMeasurable (fun x : GKEK.Phase d => ENNReal.ofReal (w x ^ 2))
      (volume.restrict E) := by
    have houter : Measurable (fun y : ℝ => ENNReal.ofReal (y ^ 2)) := by fun_prop
    exact houter.comp_aemeasurable hw.aestronglyMeasurable.aemeasurable
  have hthermal := thermal_norm xbar (-1) ε 1 (Or.inr rfl) hε hεle one_pos
    Q hQopen hQbounded hQtime E hprojection (fun x => ENNReal.ofReal (w x ^ 2)) hφAEM
  have hleftNonneg : 0 ≤ᵐ[volume.restrict Q] (fun z => (w (F z)) ^ 2) :=
    ae_of_all _ (fun _ => sq_nonneg _)
  have hrightNonneg : 0 ≤ᵐ[volume.restrict E] (fun x => w x ^ 2) :=
    ae_of_all _ (fun _ => sq_nonneg _)
  have hleftEq := ofReal_integral_eq_lintegral_ofReal hpullSq hleftNonneg
  have hrightEq := ofReal_integral_eq_lintegral_ofReal hwSq hrightNonneg
  have hcR : 0 ≤ (1 : ℝ) / ε ^ (3 * d : ℕ) := by positivity
  have hboundENN :
      ENNReal.ofReal (∫ z in Q, (w (F z)) ^ 2 ∂volume) ≤
        ENNReal.ofReal ((1 : ℝ) / ε ^ (3 * d : ℕ) *
          ∫ x in E, w x ^ 2 ∂volume) := by
    calc
      _ = ∫⁻ z in Q, ENNReal.ofReal ((w (F z)) ^ 2) ∂volume := hleftEq
      _ ≤ ENNReal.ofReal ((1 : ℝ) / ε ^ (3 * d : ℕ)) *
          ∫⁻ x in E, ENNReal.ofReal (w x ^ 2) ∂volume := hthermal
      _ = _ := by rw [← hrightEq, ← ENNReal.ofReal_mul hcR]
  have hrealNonneg : 0 ≤ (1 : ℝ) / ε ^ (3 * d : ℕ) *
      ∫ x in E, w x ^ 2 ∂volume := by positivity
  have hbound : ∫ z in Q, (w (F z)) ^ 2 ∂volume ≤
      (1 : ℝ) / ε ^ (3 * d : ℕ) * ∫ x in E, w x ^ 2 ∂volume :=
    (ENNReal.ofReal_le_ofReal_iff hrealNonneg).mp hboundENN
  have hpow : (1 : ℝ) / ε ^ (3 * d : ℕ) = ε ^ (-(3 * (d : ℝ))) := by
    have hpow' : ε ^ (3 * (d : ℝ)) = ε ^ (3 * d : ℕ) := by
      rw [show 3 * (d : ℝ) = ((3 * d : ℕ) : ℝ) by norm_num]
      exact Real.rpow_natCast ε (3 * d)
    rw [one_div, ← hpow']
    exact (Real.rpow_neg hε.le _).symm
  have hbound' : ∫ z in Q, ‖w (F z)‖ ^ 2 ∂volume ≤
      ε ^ (-(3 * (d : ℝ))) * ∫ x in E, ‖w x‖ ^ 2 ∂volume := by
    simpa [Real.norm_eq_abs, sq_abs, hpow] using hbound
  have hsqrt : Real.sqrt (∫ z in Q, ‖w (F z)‖ ^ 2 ∂volume) ≤
      Real.sqrt (ε ^ (-(3 * (d : ℝ))) * ∫ x in E, ‖w x‖ ^ 2 ∂volume) :=
    Real.sqrt_le_sqrt hbound'
  have hfactor : Real.sqrt (ε ^ (-(3 * (d : ℝ))) *
      ∫ x in E, ‖w x‖ ^ 2 ∂volume) =
      ε ^ (-(3 * (d : ℝ) / 2)) *
        Real.sqrt (∫ x in E, ‖w x‖ ^ 2 ∂volume) := by
    rw [Real.sqrt_mul (Real.rpow_nonneg hε.le _)]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hε.le]
    congr 1
    ring_nf
  have htarget := poissonNormalizedSup_eLpNormTwo_toReal hpull
  have hsource := poissonNormalizedSup_eLpNormTwo_toReal hw
  refine ⟨hpull, ?_⟩
  rw [htarget, hsource]
  calc
    _ ≤ Real.sqrt (ε ^ (-(3 * (d : ℝ))) *
        ∫ x in E, ‖w x‖ ^ 2 ∂volume) := hsqrt
    _ = _ := hfactor

private theorem poissonNormalizedSup_continuous_le_of_ae {d : ℕ}
    {Q : Set (ℝ × GKEK.Phase d)} (hQopen : IsOpen Q)
    {f : ℝ × GKEK.Phase d → ℝ} (hf : ContinuousOn f Q)
    {z₀ : ℝ × GKEK.Phase d} (hz₀ : z₀ ∈ Q) {A : ℝ}
    (hA : ∀ᵐ z ∂(volume.restrict Q), f z ≤ A) : f z₀ ≤ A := by
  by_contra hnot
  have hstrict : A < f z₀ := lt_of_not_ge hnot
  have hfAt : ContinuousAt f z₀ := hf.continuousAt (hQopen.mem_nhds hz₀)
  have hpre : {z | A < f z} ∈ 𝓝 z₀ :=
    hfAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hstrict)
  have hboth : Q ∩ {z | A < f z} ∈ 𝓝 z₀ :=
    Filter.inter_mem (hQopen.mem_nhds hz₀) hpre
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hboth
  have hballQ : Metric.ball z₀ r ⊆ Q := fun z hz => (hball hz).1
  have hfalse : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ r)), False := by
    filter_upwards [hA.filter_mono (ae_mono
      (Measure.restrict_mono_set volume hballQ)), ae_restrict_mem measurableSet_ball]
      with z hz hzball
    exact (not_le_of_gt (hball hzball).2) hz
  have hzero : volume (Metric.ball z₀ r) = 0 := by
    have hzero' : (volume.restrict (Metric.ball z₀ r)) Set.univ = 0 := by
      rw [ae_iff] at hfalse
      simpa using hfalse
    simpa [Measure.restrict_apply_univ] using hzero'
  exact (ne_of_gt (Metric.measure_ball_pos volume z₀ hr)) hzero

private theorem poissonNormalizedSup_constL2_toReal {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (_hfinite : μ Set.univ < ⊤) (a : ℝ) :
    (eLpNorm (fun _ : α => a) 2 μ).toReal =
      |a| * Real.sqrt (μ Set.univ).toReal := by
  rw [eLpNorm_const' a (by norm_num) (by norm_num), ENNReal.toReal_mul]
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg a),
    ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
  norm_num

private theorem poissonNormalizedSup_constL2_memLp {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (hfinite : μ Set.univ < ⊤) (a : ℝ) :
    MemLp (fun _ : α => a) (2 : ℝ≥0∞) μ := by
  rw [memLp_const_iff (by norm_num) (by norm_num)]
  exact Or.inr hfinite

set_option maxHeartbeats 400000 in
-- This composition of the cutoff, normalized L², and upper-route inputs exceeds the default.
/-- **Equation (eq:poisson-normalized-sup)**. The common fixed-pair kinetic upper estimate gives the
normalized pointwise deviation on `V`; the local L² and reciprocal estimates give its exponential
consequence. -/
theorem poisson_normalized_sup
    {d : ℕ} (hd : 0 < d) (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (γ : ℝ) (hγ : 0 < γ) (q₀ : GKEK.Pos d)
    (hU_strict : ∃ r : ℝ, 0 < r ∧ ∀ q, ‖q - q₀‖ < r → q ≠ q₀ → U q₀ < U q)
    (D : Set (GKEK.Phase d)) (hD_open : IsOpen D)
    (hx₀D : GKEK.Phase.mk q₀ 0 ∈ D) (ϱ : ℝ) (hϱ : 0 < ϱ)
    (hballD : Metric.closedBall (GKEK.Phase.mk q₀ 0) ϱ ⊆ D)
    (hbarrier : ∀ x ∈ Metric.closedBall (GKEK.Phase.mk q₀ 0) ϱ,
      x ≠ GKEK.Phase.mk q₀ 0 →
        GKEK.ham U (GKEK.Phase.mk q₀ 0) < GKEK.ham U x)
    (b₁ b₂ b₃ r_q r_p : ℝ) (xQ : GKEK.Phase d)
    (hlevels : GKEK.ham U (GKEK.Phase.mk q₀ 0) < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧
      ∀ x, dist x (GKEK.Phase.mk q₀ 0) = ϱ → b₃ < GKEK.ham U x)
    (h_rq : 0 < r_q) (h_rp : 0 < r_p)
    (Q V : Set (GKEK.Phase d))
    (hQ : Q = GKEK.Internal.Wells.phaseProductCube xQ r_q r_p)
    (hQ_open : IsOpen Q) (hx₀Q : GKEK.Phase.mk q₀ 0 ∈ Q)
    (hQsub : closure Q ⊆ {x | GKEK.ham U x < b₁})
    (hV_open : IsOpen V) (hx₀V : GKEK.Phase.mk q₀ 0 ∈ V)
    (hVQ : closure V ⊆ Q)
    (hΔ : 0 < b₁ - sSup (Set.image (GKEK.ham U) Q))
    (V' : Set (GKEK.Phase d)) (hV'_open : IsOpen V')
    (hV'_bounded : Bornology.IsBounded V')
    (hVclosure' : closure V ⊆ V') (hV'Q : closure V' ⊆ Q) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
        ∀ ε : ℝ, 0 < ε → ε < ε₀ →
          ∀ T : GKEK.Phase d → ℝ,
            GKEK.IsLocalPoissonSolution D U γ ε T →
            (∀ᵐ x ∂(volume.restrict D), 0 ≤ T x) →
              ∃ T' : GKEK.Phase d → ℝ,
                ContinuousOn T' D ∧
                (∀ᵐ x ∂(volume.restrict D), T' x = T x) ∧
                (∀ x ∈ D, 0 ≤ T' x) ∧
                ∀ δ : ℝ, 0 < δ →
                  (let Mδ : ℝ := Real.exp
                    ((volume Q).toReal⁻¹ * ∫ x in Q,
                      Real.log (T' x + δ) ∂volume);
                  MemLp (fun x => (T' x + δ) / Mδ - 1)
                    (2 : ℝ≥0∞) (volume.restrict V') ∧
                  (∀ x ∈ V,
                    |(T' x + δ) / Mδ - 1| ≤
                      C * (ε ^ (-(3 * (d : ℝ) / 2)) *
                        (eLpNorm (fun x => (T' x + δ) / Mδ - 1)
                          2 (volume.restrict V')).toReal + ε * Mδ⁻¹)) ∧
                  (∀ x ∈ V,
                    |(T' x + δ) / Mδ - 1| ≤
                      C * ε ^ (-(3 * (d : ℝ) / 2)) *
                        Real.exp (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) /
                          (4 * ε))))) := by
  classical
  let x₀ : GKEK.Phase d := GKEK.Phase.mk q₀ 0
  let W : Set (GKEK.Phase d) :=
    connectedComponentIn {x | GKEK.ham U x < b₃} x₀
  have hPhaseQ : Continuous (fun x : GKEK.Phase d => x.q) := by
    change Continuous (WithLp.fst : GKEK.Phase d → GKEK.Pos d)
    exact WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
  have hPhaseP : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (WithLp.snd : GKEK.Phase d → GKEK.Pos d)
    exact WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
  have hHamCont : Continuous (GKEK.ham U) := by
    change Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    have hkin : Continuous (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) :=
      (continuous_norm.comp hPhaseP).pow 2 |>.div_const 2
    exact (hU_lip.continuous.comp hPhaseQ).add hkin
  have hWopen : IsOpen W := by
    dsimp [W]
    exact (isOpen_lt hHamCont continuous_const).connectedComponentIn
  obtain ⟨hQW, hfrontier, hWball⟩ :=
    GKEK.Internal.Wells.poisson_flatness_interior_component
      U hU_lip γ hγ q₀ hU_strict ϱ hϱ D hD_open hx₀D hballD hbarrier
      b₁ b₂ b₃ r_q r_p xQ hlevels h_rq h_rp Q V hQ hQ_open hx₀Q hQsub
      hV_open hx₀V hVQ hΔ
  change closure Q ⊆ W at hQW
  have hQball : closure Q ⊆ Metric.ball x₀ ϱ := by
    intro x hx
    exact hWball (subset_closure (hQW hx))
  have hQ_D : closure Q ⊆ D :=
    hQball.trans (Metric.ball_subset_closedBall.trans hballD)
  have hWD : W ⊆ D := by
    intro x hx
    exact hballD (Metric.ball_subset_closedBall (hWball (subset_closure hx)))
  have hWcompact : IsCompact (closure W) := by
    apply (ProperSpace.isCompact_closedBall x₀ ϱ).of_isClosed_subset isClosed_closure
    exact hWball.trans Metric.ball_subset_closedBall
  have hQcompact : IsCompact (closure Q) := by
    apply (ProperSpace.isCompact_closedBall x₀ ϱ).of_isClosed_subset isClosed_closure
    exact hQball.trans Metric.ball_subset_closedBall
  obtain ⟨χ, C₀, hχQ, hC₀, hcutoff⟩ :=
    GKEK.Internal.Wells.poisson_harnack_cutoff_energy U hU_lip γ hγ D W Q
      hD_open hWopen hWcompact hWD b₁ b₂ b₃ hlevels.2.1 hlevels.2.2.1
      hfrontier hQsub hQW
  obtain ⟨Clocal, hClocal, hloglocal⟩ :=
    GKEK.Internal.Wells.poisson_log_local_energy U hU_lip γ hγ q₀ hU_strict
      D hD_open hx₀D ϱ hϱ hballD hbarrier b₁ b₂ b₃ r_q r_p xQ hlevels
      h_rq h_rp Q hQ_D hQ hQ_open hQsub hΔ χ hχQ C₀ hC₀
  obtain ⟨CL2, hCL2, εL2, hεL2, hεL2le, hnormalizedL2⟩ :=
    GKEK.Internal.Wells.poisson_normalized_l2 hd U hU_lip γ hγ q₀ hU_strict
      D hD_open hx₀D ϱ hϱ hballD hbarrier b₁ b₂ b₃ r_q r_p xQ hlevels
      h_rq h_rp Q V hQ hQ_open hx₀Q hQsub hV_open hx₀V hVQ hΔ
      V' hV'_open hV'_bounded hVclosure' hV'Q
  have hlevels3 : GKEK.ham U x₀ < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ := by
    simpa [x₀] using ⟨hlevels.1, hlevels.2.1, hlevels.2.2.1⟩
  obtain ⟨Bstar, hBstar, εCS, hεCS, hεCSle, hcenterGeometry, hcenterSolutions⟩ :=
    GKEK.Internal.Wells.poisson_flatness_centered_subsolutions U hU_lip γ hγ
      D Q V V' hD_open q₀ x₀ rfl hV'_bounded hV'_open hVclosure' hV'Q
      hQcompact hQ_D b₁ b₂ b₃ r_q r_p hlevels3 xQ hQ h_rq h_rp hQsub
  let Qminus : Set (ℝ × GKEK.Phase d) :=
    kineticUpperCylinder (d := d) (1 / 2)
  let Qplus : Set (ℝ × GKEK.Phase d) :=
    kineticUpperCylinder (d := d) 1
  obtain ⟨Croute, hCroute, hupperRoute⟩ :=
    GKEK.Internal.Wells.poisson_normalized_sup_manuscript_upper_route
      (Nat.succ_le_iff.mpr hd) γ Bstar hγ hBstar Qminus Qplus ⟨rfl, rfl⟩
  have hQplusBounded : Bornology.IsBounded Qplus :=
    poissonNormalizedSup_upperCylinder_bounded
  rcases (Metric.isBounded_iff_subset_closedBall (0 : ℝ × GKEK.Phase d)).mp
      hQplusBounded with ⟨Rplus, hQplusBall⟩
  have hQplusBallFinite : volume (Metric.closedBall (0 : ℝ × GKEK.Phase d) Rplus) < ⊤ :=
    (ProperSpace.isCompact_closedBall (0 : ℝ × GKEK.Phase d) Rplus).measure_lt_top
  have hQplusFinite : volume Qplus < ⊤ :=
    (measure_mono hQplusBall).trans_lt hQplusBallFinite
  have hQvolFinite : volume Q < ⊤ := by
    calc
      volume Q ≤ volume (closure Q) := measure_mono subset_closure
      _ < ⊤ := hQcompact.measure_lt_top
  have hQmeasurePos : 0 < volume Q :=
    hQ_open.measure_pos volume ⟨x₀, by simpa [x₀] using hx₀Q⟩
  have hQrealPos : 0 < (volume Q).toReal :=
    ENNReal.toReal_pos hQmeasurePos.ne' hQvolFinite.ne
  set_option linter.style.haveILetI false in
  letI instWellsPoissonNormalizedSupFiniteOuter :
      IsFiniteMeasure (volume.restrict Qplus) := by
    refine ⟨?_⟩
    simpa [Measure.restrict_apply_univ] using hQplusFinite
  let Kvol : ℝ := max 1 (Real.sqrt (volume Qplus).toReal)
  let Cfinal : ℝ := Croute * Kvol *
    max 1 (CL2 + Clocal / (volume Q).toReal)
  let ε₀ : ℝ := min εL2 εCS
  have hε₀ : 0 < ε₀ := lt_min hεL2 hεCS
  have hε₀le : ε₀ ≤ 1 := le_trans (min_le_left _ _) hεL2le
  have hCfinal : 0 ≤ Cfinal := by
    dsimp [Cfinal, Kvol]
    have hvol : 0 ≤ (volume Q).toReal := hQrealPos.le
    positivity
  refine ⟨Cfinal, hCfinal, ε₀, hε₀, hε₀le, ?_⟩
  · intro ε hε hεsmall T hT hTnonneg
    have hεle : ε ≤ 1 := le_trans (le_of_lt hεsmall) hε₀le
    have hεsmallL2 : ε < εL2 := lt_of_lt_of_le hεsmall (min_le_left _ _)
    have hεsmallCS : ε < εCS := lt_of_lt_of_le hεsmall (min_le_right _ _)
    obtain ⟨Tprime, hTprimeCont, hTprimeAE, hTprimeNonneg, hsubsolutions⟩ :=
      hcenterSolutions ε hε hεsmallCS T hT hTnonneg
    have hTprimeNonnegAE : ∀ᵐ x ∂(volume.restrict D), 0 ≤ Tprime x := by
      filter_upwards [ae_restrict_mem hD_open.measurableSet] with x hx
      exact hTprimeNonneg x hx
    have hTprimeLocal : GKEK.IsLocalPoissonSolution D U γ ε Tprime :=
      (GKEK.Internal.Wells.poisson_log_representative_data U hU_lip γ ε hγ hε
        D T Tprime hT hTprimeCont hTprimeAE).1
    obtain ⟨TL2, hTL2Cont, hTL2AE, hTL2Nonneg, hL2ForPrime⟩ :=
      hnormalizedL2 ε hε hεsmallL2 Tprime hTprimeLocal
        hTprimeNonnegAE
    have hTL2PrimeAE : TL2 =ᵐ[volume.restrict D] Tprime := hTL2AE
    have hTL2PrimeEq : EqOn TL2 Tprime D :=
      Measure.eqOn_open_of_ae_eq hTL2PrimeAE hD_open hTL2Cont hTprimeCont
    obtain ⟨Tcut, hTcutCont, hTcutAE, hTcutNonneg, hcutDelta⟩ :=
      hcutoff ε hε hεle T hT hTnonneg
    have hTcutPrimeAE : Tcut =ᵐ[volume.restrict D] Tprime := by
      filter_upwards [hTcutAE, hTprimeAE] with x hxcut hxprime
      exact hxcut.trans hxprime.symm
    have hTcutPrimeEq : EqOn Tcut Tprime D :=
      Measure.eqOn_open_of_ae_eq hTcutPrimeAE hD_open hTcutCont hTprimeCont
    refine ⟨Tprime, hTprimeCont, hTprimeAE, hTprimeNonneg, ?_⟩
    intro δ hδ
    let Mδ : ℝ := Real.exp ((volume Q).toReal⁻¹ *
      ∫ x in Q, Real.log (Tprime x + δ) ∂volume)
    let fδ : GKEK.Phase d → ℝ := fun x => (Tprime x + δ) / Mδ
    change
      MemLp (fun x => fδ x - 1) (2 : ℝ≥0∞) (volume.restrict V') ∧
        (∀ x ∈ V, |fδ x - 1| ≤ Cfinal *
          (ε ^ (-(3 * (d : ℝ) / 2)) *
            (eLpNorm (fun x => fδ x - 1) 2 (volume.restrict V')).toReal +
            ε * Mδ⁻¹)) ∧
        (∀ x ∈ V, |fδ x - 1| ≤ Cfinal * ε ^ (-(3 * (d : ℝ) / 2)) *
          Real.exp (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (4 * ε))))
    obtain ⟨G, hrecipCut, hgradCut, henergyCut⟩ := hcutDelta δ hδ
    have hrecipPrimeWeighted :
        IntegrableOn (fun x => χ x ^ 2 / (Tprime x + δ)) D (GKEK.gibbs U ε) := by
      apply hrecipCut.congr
      filter_upwards [ae_restrict_mem hD_open.measurableSet] with x hx
      simp [hTcutPrimeEq hx]
    have henergyPrime :
        (∫ x in D,
          (χ x ^ 2 / (Tprime x + δ) + (γ * ε / 2) * χ x ^ 2 * ‖G x‖ ^ 2)
          ∂GKEK.gibbs U ε) ≤ C₀ * ε * Real.exp (-b₁ / ε) := by
      calc
        _ = ∫ x in D,
            (χ x ^ 2 / (Tcut x + δ) + (γ * ε / 2) * χ x ^ 2 * ‖G x‖ ^ 2)
              ∂GKEK.gibbs U ε := by
                apply setIntegral_congr_fun hD_open.measurableSet
                intro x hx
                simp [hTcutPrimeEq hx]
        _ ≤ _ := henergyCut
    have hlocal := hloglocal ε hε hεle Tprime hTprimeNonneg δ hδ G
      hrecipPrimeWeighted hgradCut henergyPrime
    have hQcubeCompact : IsCompact
        (closure (GKEK.Internal.Wells.phaseProductCube xQ r_q r_p)) := by
      simpa [hQ] using hQcompact
    have hQcubeD :
        closure (GKEK.Internal.Wells.phaseProductCube xQ r_q r_p) ⊆ D := by
      simpa [hQ] using hQ_D
    have hgeo := GKEK.Internal.Wells.poisson_flatness_geometric_mean hd U hU_lip
      γ ε hγ hε D hD_open Tprime hTprimeLocal hTprimeNonnegAE
      xQ r_q r_p h_rq h_rp hQcubeCompact hQcubeD δ hδ
    have hlogIntegrable : IntegrableOn
        (fun x => Real.log (Tprime x + δ)) Q volume := by
      simpa [hQ] using hgeo.1
    have hrecipIntegrable : IntegrableOn
        (fun x => 1 / (Tprime x + δ)) Q volume := hlocal.2.1
    have hrecipBound :
        (∫ x in Q, 1 / (Tprime x + δ) ∂volume) ≤
          Clocal * ε * Real.exp (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / ε)) :=
      hlocal.2.2.2
    have hExpEq :
        Real.exp (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / ε)) =
          Real.exp (-(b₁ - sSup (Set.image (GKEK.ham U) Q)) / ε) := by
      congr 1
      rw [← neg_div]
    have hrecipBoundNorm :
        (∫ x in Q, 1 / (Tprime x + δ) ∂volume) ≤
          Clocal * ε *
            Real.exp (-(b₁ - sSup (Set.image (GKEK.ham U) Q)) / ε) := by
      rw [hExpEq] at hrecipBound
      exact hrecipBound
    have hnormalization := GKEK.Internal.Wells.poisson_normalization Q hQrealPos
      hQvolFinite Tprime (fun x hx => hTprimeNonneg x (hQ_D (subset_closure hx))) δ hδ
      ε (b₁ - sSup (Set.image (GKEK.ham U) Q)) Clocal hε hΔ hClocal
      hrecipIntegrable hlogIntegrable hrecipBoundNorm
    have hMinv : Mδ⁻¹ ≤
        (Clocal / (volume Q).toReal) * ε *
          Real.exp (-(b₁ - sSup (Set.image (GKEK.ham U) Q)) / ε) := by
      simpa [Mδ] using hnormalization.2.2
    let M2 : ℝ := Real.exp ((volume Q).toReal⁻¹ *
      ∫ x in Q, Real.log (TL2 x + δ) ∂volume)
    have hlogEq :
        (∫ x in Q, Real.log (TL2 x + δ) ∂volume) =
          ∫ x in Q, Real.log (Tprime x + δ) ∂volume := by
      apply setIntegral_congr_fun hQ_open.measurableSet
      intro x hx
      exact congrArg (fun y : ℝ => Real.log (y + δ))
        (hTL2PrimeEq (hQ_D (subset_closure hx)))
    have hM2Eq : M2 = Mδ := by
      simp [M2, Mδ, hlogEq]
    have hL2raw := hL2ForPrime δ hδ
    change eLpNorm (fun x => (TL2 x + δ) / M2 - 1) 2
        (volume.restrict V') ≤
      ENNReal.ofReal (CL2 * Real.exp
        (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (4 * ε)))) at hL2raw
    rw [hM2Eq] at hL2raw
    have hV'D : V' ⊆ D := by
      intro x hx
      exact hQ_D (subset_closure (hV'Q (subset_closure hx)))
    have hfEq : (fun x => fδ x - 1) =ᵐ[volume.restrict V']
        (fun x => (TL2 x + δ) / Mδ - 1) := by
      filter_upwards [ae_restrict_mem hV'_open.measurableSet] with x hx
      dsimp [fδ]
      rw [hTL2PrimeEq (hV'D hx)]
    have hL2target : eLpNorm (fun x => fδ x - 1) 2
        (volume.restrict V') ≤
      ENNReal.ofReal (CL2 * Real.exp
        (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (4 * ε)))) := by
      rw [eLpNorm_congr_ae hfEq]
      exact hL2raw
    have hfprimeCont : ContinuousOn (fun x => fδ x - 1) V' := by
      dsimp [fδ, Mδ]
      exact ((hTprimeCont.mono hV'D).add continuousOn_const).div_const _ |>.sub
        continuousOn_const
    have hfprimeMem : MemLp (fun x => fδ x - 1) (2 : ℝ≥0∞)
        (volume.restrict V') := by
      rw [memLp_iff]
      exact lt_of_le_of_lt hL2target (by simp)
    have hprimeMem : MemLp (fun x => fδ x - 1) (2 : ℝ≥0∞)
        (volume.restrict V') := hfprimeMem
    have hL2real : (eLpNorm (fun x => fδ x - 1) 2
        (volume.restrict V')).toReal ≤
        CL2 * Real.exp (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (4 * ε))) := by
      calc
        _ ≤ (ENNReal.ofReal (CL2 * Real.exp
              (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (4 * ε))))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hL2target
        _ = _ := ENNReal.toReal_ofReal
          (mul_nonneg hCL2 (Real.exp_pos _).le)
    have hpointBase : ∀ x ∈ V,
        |fδ x - 1| ≤ Croute *
          (ε ^ (-(3 * (d : ℝ) / 2)) *
            (eLpNorm (fun y => fδ y - 1) 2 (volume.restrict V')).toReal +
            Kvol * ε * Mδ⁻¹) := by
      intro x hx
      let xbar : GKEK.Phase d := x
      have hxbar : xbar ∈ closure V := subset_closure hx
      let Φ := GKEK.Internal.Wells.thermalRescaling xbar (-1) ε
        (Or.inr rfl) hε hεle
      let w : GKEK.Phase d → ℝ := fun y => fδ y - 1
      let P : ℝ × GKEK.Phase d → ℝ := fun z => w (Φ z).2
      let ramp : ℝ × GKEK.Phase d → ℝ := fun z => ε * Mδ⁻¹ * z.1
      let Z : ℝ × GKEK.Phase d → ℝ := fun z => fδ (Φ z).2
      let Z₁ : ℝ × GKEK.Phase d → ℝ := fun z => max (P z - ramp z) 0
      let Z₂ : ℝ × GKEK.Phase d → ℝ := fun z => max (-P z) 0
      let B : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
        -gradient U (Φ z).2.q - γ • (Φ z).2.p
      have hgeomX := hcenterGeometry ε hε hεsmallCS xbar hxbar
      have hQplusOpen : IsOpen Qplus :=
        poissonNormalizedSup_kineticUpperCylinder_open (d := d) 1
      have hQminusOpen : IsOpen Qminus :=
        poissonNormalizedSup_kineticUpperCylinder_open (d := d) (1 / 2)
      have hQminusPlus : Qminus ⊆ Qplus :=
        kinetic_upper_cylinder_properties (d := d) |>.2
      have hQplusClosed :=
        poissonNormalizedSup_upper_subset_closed (d := d) 1 (by norm_num)
      have hprojectionPlus : ∀ z ∈ Qplus, (Φ z).2 ∈ V' := by
        intro z hz
        exact hgeomX.1 z (hQplusClosed hz)
      have hprojectionMinus : ∀ z ∈ Qminus, (Φ z).2 ∈ V' := by
        intro z hz
        exact hprojectionPlus z (hQminusPlus hz)
      have hBclosed : ∀ᵐ z ∂(volume.restrict
          (GKEK.kineticCylinder 1 (by norm_num)
            (1 / 8, (0 : GKEK.Phase d)))), ‖B z‖ ≤ Bstar := by
        simpa [B, Φ] using hgeomX.2
      have hBplus : ∀ᵐ z ∂(volume.restrict Qplus), ‖B z‖ ≤ Bstar := by
        exact hBclosed.filter_mono (ae_mono
          (Measure.restrict_mono_set volume hQplusClosed))
      have hsubsX := hsubsolutions δ hδ xbar hxbar
      have hZ₁eq : Z₁ = fun z => max (Z z - 1 - ramp z) 0 := by
        funext z
        simp [Z₁, P, w, Z]
      have hZ₂eq : Z₂ = fun z => max (1 - Z z) 0 := by
        funext z
        simp [Z₂, P, w, Z]
      have hsub₁ : GKEK.IsKineticCylinderUpperBoundSubsolution 1 (by norm_num)
          (1 / 8, (0 : GKEK.Phase d)) γ 1 B Z₁ := by
        simpa [hZ₁eq, Z, Φ, fδ, Mδ] using hsubsX.1
      have hsub₂ : GKEK.IsKineticCylinderUpperBoundSubsolution 1 (by norm_num)
          (1 / 8, (0 : GKEK.Phase d)) γ 1 B Z₂ := by
        simpa [hZ₂eq, Z, Φ, fδ, Mδ] using hsubsX.2
      obtain ⟨hess₁, hess₂⟩ := hupperRoute Z₁ Z₂ B hBplus hsub₁ hsub₂
      obtain ⟨G₁, _, hZ₁bounded, _, _, _⟩ := hsub₁.2
      obtain ⟨G₂, _, hZ₂bounded, _, _, _⟩ := hsub₂.2
      have hQminusClosed : Qminus ⊆
          GKEK.kineticCylinder 1 (by norm_num)
            (1 / 8, (0 : GKEK.Phase d)) := by
        intro z hz
        exact hQplusClosed (hQminusPlus hz)
      change MemLp Z₁ ⊤
          (volume.restrict (GKEK.kineticCylinder 1 (by norm_num)
            (1 / 8, (0 : GKEK.Phase d)))) at hZ₁bounded
      change MemLp Z₂ ⊤
          (volume.restrict (GKEK.kineticCylinder 1 (by norm_num)
            (1 / 8, (0 : GKEK.Phase d)))) at hZ₂bounded
      have hZ₁top : MemLp Z₁ ⊤ (volume.restrict Qminus) :=
        hZ₁bounded.mono_measure (Measure.restrict_mono hQminusClosed le_rfl)
      have hZ₂top : MemLp Z₂ ⊤ (volume.restrict Qminus) :=
        hZ₂bounded.mono_measure (Measure.restrict_mono hQminusClosed le_rfl)
      have hboundedUnder₁ : Filter.IsBoundedUnder (· ≤ ·)
          (ae (volume.restrict Qminus)) Z₁ := by
        refine ⟨lpNorm Z₁ ⊤ (volume.restrict Qminus), ?_⟩
        change ∀ᶠ z in Filter.map Z₁ (ae (volume.restrict Qminus)),
          z ≤ lpNorm Z₁ ⊤ (volume.restrict Qminus)
        rw [Filter.eventually_map]
        filter_upwards [ae_le_lpNorm_exponent_top hZ₁top] with z hz
        exact (le_abs_self (Z₁ z)).trans (by simpa [Real.norm_eq_abs] using hz)
      have hboundedUnder₂ : Filter.IsBoundedUnder (· ≤ ·)
          (ae (volume.restrict Qminus)) Z₂ := by
        refine ⟨lpNorm Z₂ ⊤ (volume.restrict Qminus), ?_⟩
        change ∀ᶠ z in Filter.map Z₂ (ae (volume.restrict Qminus)),
          z ≤ lpNorm Z₂ ⊤ (volume.restrict Qminus)
        rw [Filter.eventually_map]
        filter_upwards [ae_le_lpNorm_exponent_top hZ₂top] with z hz
        exact (le_abs_self (Z₂ z)).trans (by simpa [Real.norm_eq_abs] using hz)
      have hAE₁ : ∀ᵐ z ∂(volume.restrict Qminus),
          Z₁ z ≤ Croute * (eLpNorm Z₁ 2 (volume.restrict Qplus)).toReal := by
        filter_upwards [ae_le_essSup hboundedUnder₁] with z hz
        exact hz.trans hess₁
      have hAE₂ : ∀ᵐ z ∂(volume.restrict Qminus),
          Z₂ z ≤ Croute * (eLpNorm Z₂ 2 (volume.restrict Qplus)).toReal := by
        filter_upwards [ae_le_essSup hboundedUnder₂] with z hz
        exact hz.trans hess₂
      have hΦcont : Continuous (fun z : ℝ × GKEK.Phase d => (Φ z).2) := by
        simpa [Φ] using poissonNormalizedSup_thermalPhaseContinuous xbar ε hε hεle
      have hPcont : ContinuousOn P Qminus := by
        dsimp [P, w]
        exact hfprimeCont.comp hΦcont.continuousOn hprojectionMinus
      have hrampCont : Continuous (fun z : ℝ × GKEK.Phase d => ramp z) := by
        dsimp [ramp]
        exact continuous_const.mul continuous_fst
      have hmaxCont : Continuous (fun t : ℝ => max t 0) :=
        continuous_id.max continuous_const
      have hZ₁cont : ContinuousOn Z₁ Qminus := by
        dsimp [Z₁]
        exact hmaxCont.comp_continuousOn (hPcont.sub hrampCont.continuousOn)
      have hZ₂cont : ContinuousOn Z₂ Qminus := by
        dsimp [Z₂]
        exact hmaxCont.comp_continuousOn
          (hPcont.neg)
      let z₀ : ℝ × GKEK.Phase d := (0, 0)
      have hz₀ : z₀ ∈ Qminus := by
        change (0 : ℝ × GKEK.Phase d) ∈
          kineticUpperCylinder (d := d) (1 / 2)
        exact interior_subset (kinetic_upper_cylinder_properties (d := d)).1
      have hpoint₁ := poissonNormalizedSup_continuous_le_of_ae
        hQminusOpen hZ₁cont hz₀ hAE₁
      have hpoint₂ := poissonNormalizedSup_continuous_le_of_ae
        hQminusOpen hZ₂cont hz₀ hAE₂
      have hΦ0 : (Φ z₀).2 = x := by
        have hΦ0' : (Φ z₀).2 = GKEK.Phase.mk xbar.q xbar.p := by
          simp [Φ, z₀, GKEK.Internal.Wells.thermalRescaling,
            GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
        have hmk : GKEK.Phase.mk x.q x.p = x := by
          change WithLp.toLp 2 (WithLp.ofLp x) = x
          exact WithLp.toLp_ofLp 2 x
        simpa [xbar] using hΦ0'.trans hmk
      have hZ₁at : Z₁ z₀ = max (fδ x - 1) 0 := by
        simp [Z₁, P, w, ramp, fδ, z₀, hΦ0]
      have hZ₂at : Z₂ z₀ = max (1 - fδ x) 0 := by
        simp [Z₂, P, w, fδ, z₀, hΦ0]
      rw [hZ₁at] at hpoint₁
      rw [hZ₂at] at hpoint₂
      have hpoint₁' : max (fδ x - 1) 0 ≤
          Croute * (eLpNorm Z₁ 2 (volume.restrict Qplus)).toReal := hpoint₁
      have hpoint₂' : max (1 - fδ x) 0 ≤
          Croute * (eLpNorm Z₂ 2 (volume.restrict Qplus)).toReal := hpoint₂
      let μ : Measure (ℝ × GKEK.Phase d) := volume.restrict Qplus
      let fac : ℝ := ε ^ (-(3 * (d : ℝ) / 2))
      let H : ℝ := ε * Mδ⁻¹
      have hQplusClosedCylinder :=
        poissonNormalizedSup_upper_subset_closed (d := d) 1 (by norm_num)
      have hZ₁topPlus : MemLp Z₁ ⊤ μ := by
        change MemLp Z₁ ⊤ (volume.restrict Qplus)
        change MemLp Z₁ ⊤
          (volume.restrict (GKEK.kineticCylinder 1 (by norm_num)
            (1 / 8, (0 : GKEK.Phase d)))) at hZ₁bounded
        exact hZ₁bounded.mono_measure
          (Measure.restrict_mono hQplusClosedCylinder le_rfl)
      have hZ₂topPlus : MemLp Z₂ ⊤ μ := by
        change MemLp Z₂ ⊤ (volume.restrict Qplus)
        change MemLp Z₂ ⊤
          (volume.restrict (GKEK.kineticCylinder 1 (by norm_num)
            (1 / 8, (0 : GKEK.Phase d)))) at hZ₂bounded
        exact hZ₂bounded.mono_measure
          (Measure.restrict_mono hQplusClosedCylinder le_rfl)
      have hZ₁L2 : MemLp Z₁ 2 μ := hZ₁topPlus.mono_exponent (by norm_num)
      have hZ₂L2 : MemLp Z₂ 2 μ := hZ₂topPlus.mono_exponent (by norm_num)
      have hpull := poissonNormalizedSup_pullbackL2 xbar ε hε hεle Qplus
        hQplusOpen hQplusBounded poissonNormalizedSup_upperCylinder_timeMeasure_le
        V' hprojectionPlus w hprimeMem
      have hPmem : MemLp P 2 μ := by
        change MemLp (fun z => w (Φ z).2) 2 (volume.restrict Qplus)
        exact hpull.1
      have hpullNorm : (eLpNorm P 2 μ).toReal ≤ fac *
          (eLpNorm (fun y => fδ y - 1) 2
            (volume.restrict V')).toReal := by
        change (eLpNorm (fun z => w (Φ z).2) 2
            (volume.restrict Qplus)).toReal ≤
          ε ^ (-(3 * (d : ℝ) / 2)) * (eLpNorm w 2
            (volume.restrict V')).toReal
        simpa [w] using hpull.2
      have hMδpos : 0 < Mδ := by
        dsimp [Mδ]
        exact Real.exp_pos _
      have hHnonneg : 0 ≤ H := by
        dsimp [H]
        exact mul_nonneg hε.le (inv_nonneg.mpr hMδpos.le)
      have hfacnonneg : 0 ≤ fac := by
        dsimp [fac]
        exact Real.rpow_nonneg hε.le _
      have htbound : ∀ z ∈ Qplus, |z.1| ≤ 1 := by
        intro z hz
        change 1 / 8 - (1 : ℝ) ^ 2 < z.1 ∧ z.1 < 1 / 8 ∧ _ at hz
        rw [abs_le]
        constructor <;> norm_num at hz ⊢ <;> linarith
      have hrampBound : ∀ z ∈ Qplus, ‖ramp z‖ ≤ H := by
        intro z hz
        rw [Real.norm_eq_abs]
        calc
          |ε * Mδ⁻¹ * z.1| = H * |z.1| := by
            rw [abs_mul, abs_of_nonneg (show 0 ≤ ε * Mδ⁻¹ by exact hHnonneg)]
          _ ≤ H * 1 := mul_le_mul_of_nonneg_left (htbound z hz) hHnonneg
          _ = H := by ring
      have hrampAE : ∀ᵐ z ∂μ, ‖ramp z‖ ≤ H := by
        filter_upwards [ae_restrict_mem hQplusOpen.measurableSet] with z hz
        exact hrampBound z hz
      have hrampMem : MemLp ramp 2 μ :=
        MemLp.of_bound (hrampCont.aestronglyMeasurable.restrict) H hrampAE
      have hconstMem := poissonNormalizedSup_constL2_memLp μ
        (by simpa [μ, Measure.restrict_apply_univ] using hQplusFinite) H
      have hrampCompare : eLpNorm ramp 2 μ ≤
          eLpNorm (fun _ : ℝ × GKEK.Phase d => H) 2 μ := by
        apply eLpNorm_mono_ae_real hrampMem.aestronglyMeasurable
        filter_upwards [hrampAE] with z hz
        simpa [Real.norm_eq_abs, abs_of_nonneg hHnonneg] using hz
      have hconstNorm : (eLpNorm (fun _ : ℝ × GKEK.Phase d => H) 2 μ).toReal =
          H * Real.sqrt (volume Qplus).toReal := by
        have hμuniv : μ Set.univ = volume Qplus := by
          simp [μ]
        have hconstNorm' := poissonNormalizedSup_constL2_toReal μ
          (by simpa [μ, Measure.restrict_apply_univ] using hQplusFinite) H
        calc
          _ = |H| * Real.sqrt (μ Set.univ).toReal := hconstNorm'
          _ = H * Real.sqrt (volume Qplus).toReal := by
            rw [hμuniv, abs_of_nonneg hHnonneg]
      have hrampNorm : (eLpNorm ramp 2 μ).toReal ≤ H * Kvol := by
        have hmono := ENNReal.toReal_mono hconstMem.eLpNorm_ne_top hrampCompare
        rw [hconstNorm] at hmono
        exact hmono.trans (mul_le_mul_of_nonneg_left
          (le_max_right 1 (Real.sqrt (volume Qplus).toReal)) hHnonneg)
      have hPullSub : MemLp (fun z => P z - ramp z) 2 μ := hPmem.sub hrampMem
      have htriangle : eLpNorm (fun z => P z - ramp z) 2 μ ≤
          eLpNorm P 2 μ + eLpNorm ramp 2 μ := by
        calc
          eLpNorm (fun z => P z - ramp z) 2 μ =
              eLpNorm (fun z => P z + -ramp z) 2 μ := by
                congr 1
          _ ≤ eLpNorm P 2 μ + eLpNorm (fun z => -ramp z) 2 μ :=
            eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
          _ = eLpNorm P 2 μ + eLpNorm ramp 2 μ := by
            change eLpNorm P 2 μ + eLpNorm (-ramp) 2 μ = _
            rw [eLpNorm_neg]
      have hZ₁point : ∀ᵐ z ∂μ,
          ‖Z₁ z‖ ≤ ‖P z - ramp z‖ := by
        filter_upwards [] with z
        change ‖max (P z - ramp z) 0‖ ≤ ‖P z - ramp z‖
        have hmax (u : ℝ) : ‖max u 0‖ ≤ ‖u‖ := by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right u 0)]
          exact max_le (le_abs_self u) (abs_nonneg u)
        exact hmax _
      have hZ₂point : ∀ᵐ z ∂μ, ‖Z₂ z‖ ≤ ‖P z‖ := by
        filter_upwards [] with z
        change ‖max (-P z) 0‖ ≤ ‖P z‖
        have hmax (u : ℝ) : ‖max u 0‖ ≤ ‖u‖ := by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right u 0)]
          exact max_le (le_abs_self u) (abs_nonneg u)
        exact (hmax (-P z)).trans_eq (norm_neg _)
      have hZ₁normENN : eLpNorm Z₁ 2 μ ≤
          eLpNorm (fun z => ‖P z - ramp z‖) 2 μ :=
        eLpNorm_mono_ae_real (p := 2) hZ₁L2.aestronglyMeasurable hZ₁point
      have hZ₁ENN : eLpNorm Z₁ 2 μ ≤
          eLpNorm (fun z => P z - ramp z) 2 μ := by
        calc
          _ ≤ eLpNorm (fun z => ‖P z - ramp z‖) 2 μ := hZ₁normENN
          _ = _ := by
            simpa only [Real.norm_eq_abs] using
              (eLpNorm_norm (fun z => P z - ramp z)
                hPullSub.aestronglyMeasurable)
      have hZ₂normENN : eLpNorm Z₂ 2 μ ≤
          eLpNorm (fun z => ‖P z‖) 2 μ :=
        eLpNorm_mono_ae_real (p := 2) hZ₂L2.aestronglyMeasurable hZ₂point
      have hZ₂ENN : eLpNorm Z₂ 2 μ ≤ eLpNorm P 2 μ := by
        calc
          _ ≤ eLpNorm (fun z => ‖P z‖) 2 μ := hZ₂normENN
          _ = _ := by
            simpa only [Real.norm_eq_abs] using
              (eLpNorm_norm P hPmem.aestronglyMeasurable)
      have hZ₁real : (eLpNorm Z₁ 2 μ).toReal ≤
          fac * (eLpNorm (fun y => fδ y - 1) 2
            (volume.restrict V')).toReal + Kvol * H := by
        calc
          _ ≤ (eLpNorm (fun z => P z - ramp z) 2 μ).toReal :=
            ENNReal.toReal_mono hPullSub.eLpNorm_ne_top hZ₁ENN
          _ ≤ (eLpNorm P 2 μ + eLpNorm ramp 2 μ).toReal :=
            ENNReal.toReal_mono
              (ENNReal.add_ne_top.mpr ⟨hPmem.eLpNorm_ne_top,
                hrampMem.eLpNorm_ne_top⟩) htriangle
          _ = (eLpNorm P 2 μ).toReal + (eLpNorm ramp 2 μ).toReal := by
            rw [ENNReal.toReal_add hPmem.eLpNorm_ne_top hrampMem.eLpNorm_ne_top]
          _ ≤ _ := by
            exact add_le_add (by simpa [mul_comm] using hpullNorm)
              (by simpa [mul_comm] using hrampNorm)
      have hZ₂real : (eLpNorm Z₂ 2 μ).toReal ≤
          fac * (eLpNorm (fun y => fδ y - 1) 2
            (volume.restrict V')).toReal := by
        calc
          _ ≤ (eLpNorm P 2 μ).toReal :=
            ENNReal.toReal_mono hPmem.eLpNorm_ne_top hZ₂ENN
          _ ≤ _ := hpullNorm
      have hpointAbs : |fδ x - 1| ≤ Croute *
          (fac * (eLpNorm (fun y => fδ y - 1) 2
            (volume.restrict V')).toReal + Kvol * H) := by
        by_cases hxsign : 0 ≤ fδ x - 1
        · rw [abs_of_nonneg hxsign]
          have hmax : max (fδ x - 1) 0 = fδ x - 1 := max_eq_left hxsign
          calc
            fδ x - 1 = max (fδ x - 1) 0 := hmax.symm
            _ ≤ Croute * (eLpNorm Z₁ 2 μ).toReal := by
              simpa [μ] using hpoint₁'
            _ ≤ _ := mul_le_mul_of_nonneg_left hZ₁real hCroute
        · have hxneg : fδ x - 1 < 0 := lt_of_not_ge hxsign
          have hpositive : 0 ≤ 1 - fδ x := by linarith
          rw [abs_of_neg hxneg]
          have hmax : max (1 - fδ x) 0 = 1 - fδ x := max_eq_left hpositive
          calc
            -(fδ x - 1) = 1 - fδ x := by ring
            _ = max (1 - fδ x) 0 := hmax.symm
            _ ≤ Croute * (eLpNorm Z₂ 2 μ).toReal := by
              simpa [μ] using hpoint₂'
            _ ≤ Croute *
                (fac * (eLpNorm (fun y => fδ y - 1) 2
                  (volume.restrict V')).toReal + Kvol * H) := by
              have hsumNonneg : 0 ≤ Kvol * H :=
                mul_nonneg (le_trans (by norm_num) (le_max_left 1 _)) hHnonneg
              calc
                _ ≤ Croute *
                    (fac * (eLpNorm (fun y => fδ y - 1) 2
                      (volume.restrict V')).toReal) :=
                  mul_le_mul_of_nonneg_left hZ₂real hCroute
                _ ≤ _ := mul_le_mul_of_nonneg_left
                  (le_add_of_nonneg_right hsumNonneg) hCroute
      simpa [fac, H, mul_assoc] using hpointAbs
    let L : ℝ := (eLpNorm (fun x => fδ x - 1) 2
      (volume.restrict V')).toReal
    let fac : ℝ := ε ^ (-(3 * (d : ℝ) / 2))
    let H : ℝ := ε * Mδ⁻¹
    have hLnonneg : 0 ≤ L := by
      exact ENNReal.toReal_nonneg
    have hfacnonneg : 0 ≤ fac := by
      dsimp [fac]
      exact Real.rpow_nonneg hε.le _
    have hHnonneg : 0 ≤ H := by
      dsimp [H]
      exact mul_nonneg hε.le (inv_nonneg.mpr (Real.exp_pos _).le)
    have hfacLnonneg : 0 ≤ fac * L := mul_nonneg hfacnonneg hLnonneg
    have hKvolge1 : 1 ≤ Kvol := le_max_left _ _
    have hKvolnonneg : 0 ≤ Kvol := le_trans (by norm_num) hKvolge1
    have hCrouteKnonneg : 0 ≤ Croute * Kvol := mul_nonneg hCroute hKvolnonneg
    have hinsideScale : fac * L + Kvol * H ≤ Kvol * (fac * L + H) := by
      calc
        fac * L + Kvol * H ≤ Kvol * (fac * L) + Kvol * H := by
          exact add_le_add
            (calc
              fac * L = 1 * (fac * L) := by ring
              _ ≤ Kvol * (fac * L) :=
                mul_le_mul_of_nonneg_right hKvolge1 hfacLnonneg)
            le_rfl
        _ = Kvol * (fac * L + H) := by ring
    have hCrouteKle : Croute * Kvol ≤ Cfinal := by
      dsimp [Cfinal]
      calc
        Croute * Kvol = Croute * Kvol * 1 := by ring
        _ ≤ Croute * Kvol * max 1 (CL2 + Clocal / (volume Q).toReal) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) hCrouteKnonneg
    refine ⟨hprimeMem, ?_, ?_⟩
    · intro x hx
      have hpoint := hpointBase x hx
      have hscaled : |fδ x - 1| ≤ Croute * Kvol * (fac * L + H) := by
        calc
          |fδ x - 1| ≤ Croute * (fac * L + Kvol * H) := by
            simpa [fac, H, L, mul_assoc] using hpoint
          _ ≤ Croute * (Kvol * (fac * L + H)) :=
            mul_le_mul_of_nonneg_left hinsideScale hCroute
          _ = Croute * Kvol * (fac * L + H) := by ring
      exact hscaled.trans (mul_le_mul_of_nonneg_right hCrouteKle
        (add_nonneg hfacLnonneg hHnonneg))
    · intro x hx
      let A : ℝ := Clocal / (volume Q).toReal
      let gap : ℝ := b₁ - sSup (Set.image (GKEK.ham U) Q)
      let E4 : ℝ := Real.exp (-(gap / (4 * ε)))
      have hAnonneg : 0 ≤ A := by
        dsimp [A]
        exact div_nonneg hClocal hQrealPos.le
      have hgap : 0 < gap := by simpa [gap] using hΔ
      have hfacone : 1 ≤ fac := by
        dsimp [fac]
        exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hεle
          (neg_nonpos.mpr (by positivity))
      have hεsq : ε ^ 2 ≤ 1 := by
        calc
          ε ^ 2 = ε * ε := by ring
          _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hεle hε.le
          _ ≤ 1 := by simpa using hεle
      have hquarterNonneg : 0 ≤ gap / (4 * ε) :=
        div_nonneg hgap.le (by positivity)
      have hratio : gap / ε = 4 * (gap / (4 * ε)) := by
        field_simp [ne_of_gt hε]
      have hExpCmp : Real.exp (-(gap / ε)) ≤ E4 := by
        apply Real.exp_le_exp.mpr
        rw [hratio]
        nlinarith only [hquarterNonneg]
      have hcoeffExp : ε ^ 2 * Real.exp (-(gap / ε)) ≤ fac * E4 := by
        calc
          ε ^ 2 * Real.exp (-(gap / ε)) ≤
              1 * Real.exp (-(gap / ε)) :=
            mul_le_mul_of_nonneg_right hεsq (Real.exp_pos _).le
          _ ≤ E4 := by simpa [E4] using hExpCmp
          _ ≤ fac * E4 := by
            calc
              E4 = 1 * E4 := by ring
              _ ≤ fac * E4 := mul_le_mul_of_nonneg_right hfacone
                (Real.exp_pos _).le
      have hεMinv : H ≤ A * fac * E4 := by
        have hscaled := mul_le_mul_of_nonneg_left hMinv hε.le
        have hExpGap :
            Real.exp (-(b₁ - sSup (Set.image (GKEK.ham U) Q)) / ε) =
              Real.exp (-(gap / ε)) := by
          congr 1
          rw [← neg_div]
        rw [hExpGap] at hscaled
        calc
          H ≤ ε * ((Clocal / (volume Q).toReal) * ε *
              Real.exp (-(gap / ε))) := by
            simpa [H, gap, mul_assoc] using hscaled
          _ = A * (ε ^ 2 * Real.exp (-(gap / ε))) := by
            dsimp [A]
            ring
          _ ≤ A * (fac * E4) := mul_le_mul_of_nonneg_left hcoeffExp hAnonneg
          _ = A * fac * E4 := by ring
      have hLterm : fac * L ≤ CL2 * (fac * E4) := by
        calc
          fac * L ≤ fac * (CL2 * E4) := mul_le_mul_of_nonneg_left
            (by simpa [L, E4, gap] using hL2real) hfacnonneg
          _ = CL2 * (fac * E4) := by ring
      have hsumExp : fac * L + H ≤ (CL2 + A) * (fac * E4) := by
        calc
          fac * L + H ≤ CL2 * (fac * E4) + A * (fac * E4) :=
            add_le_add hLterm (by simpa [mul_assoc] using hεMinv)
          _ = (CL2 + A) * (fac * E4) := by ring
      have hpointScaled : |fδ x - 1| ≤ Croute * Kvol *
          ((CL2 + A) * (fac * E4)) := by
        have hpoint := hpointBase x hx
        calc
          |fδ x - 1| ≤ Croute * (fac * L + Kvol * H) := by
            simpa [fac, H, L, mul_assoc] using hpoint
          _ ≤ Croute * (Kvol * (fac * L + H)) :=
            mul_le_mul_of_nonneg_left hinsideScale hCroute
          _ = Croute * Kvol * (fac * L + H) := by ring
          _ ≤ Croute * Kvol * ((CL2 + A) * (fac * E4)) :=
            mul_le_mul_of_nonneg_left hsumExp hCrouteKnonneg
      have hcoefle : CL2 + A ≤ max 1 (CL2 + A) := le_max_right _ _
      have hfacE4nonneg : 0 ≤ fac * E4 :=
        mul_nonneg hfacnonneg (Real.exp_pos _).le
      calc
        |fδ x - 1| ≤ Croute * Kvol * ((CL2 + A) * (fac * E4)) := hpointScaled
        _ ≤ Croute * Kvol * (max 1 (CL2 + A) * (fac * E4)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcoefle hfacE4nonneg) hCrouteKnonneg
        _ = Cfinal * fac * E4 := by
          dsimp [Cfinal, A, E4]
          ring

end GKEK.Internal.Wells

end
