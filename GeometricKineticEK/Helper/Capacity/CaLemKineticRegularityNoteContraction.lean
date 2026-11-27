/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.CaLemKineticRegularityNotePastFraction
public import GeometricKineticEK.Helper.Capacity.CaEqPdeBoundarySubsolutions
public import GeometricKineticEK.Helper.Capacity.CaLemKineticRegularityNoteUpperTransfer
public import GeometricKineticEK.Helper.Regularity.KrThmD
public import GeometricKineticEK.Helper.Capacity.CaEqPdeBoundaryScaling
public import GeometricKineticEK.Helper.Capacity.CaLemKineticWeakCapacityFullPenaltyCauchy
public import GeometricKineticEK.Helper.Regularity.KrSecSettingFluxOperations
public import GeometricKineticEK.Helper.Regularity.KrSecSettingPullback

/-! # Finite-penalty contraction and iteration

The note contraction step in the proof of Lemma (ca:lem:kinetic-regularity). -/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

namespace GKEK.Internal.Capacity

/-- Auxiliary phase norm estimate for the note contraction step in the proof of Lemma
(ca:lem:kinetic-regularity). -/
theorem kineticRegularityNoteContractionPhaseNormBound {d : ℕ} (q p : GKEK.Pos d) :
    ‖GKEK.Phase.mk q p‖ ≤ ‖q‖ + ‖p‖ := by
  rw [WithLp.prod_norm_eq_add_idemFst (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [GKEK.Phase.mk, WithLp.idemFst_apply, WithLp.idemSnd_apply,
    WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]
  change (‖q‖ ^ (2 : ℝ) + ‖p‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ ‖q‖ + ‖p‖
  rw [← Real.sqrt_eq_rpow]
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · have hq : 0 ≤ ‖q‖ := norm_nonneg _
    have hp : 0 ≤ ‖p‖ := norm_nonneg _
    have hqp : 0 ≤ ‖q‖ * ‖p‖ := mul_nonneg hq hp
    have hq2 : ‖q‖ ^ (2 : ℝ) = ‖q‖ ^ (2 : ℕ) := by
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have hp2 : ‖p‖ ^ (2 : ℝ) = ‖p‖ ^ (2 : ℕ) := by
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    rw [hq2, hp2]
    nlinarith [hqp]

private theorem ncoGibbsDensityLowerOnBall {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (ε : ℝ) (hε : 0 < ε) (R : ℝ) (hR : 0 ≤ R) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : GKEK.Phase d,
      ‖x‖ ≤ R → c ≤ GKEK.gibbsDensity U ε x := by
  let K : Set (GKEK.Pos d) := Metric.closedBall 0 R
  have hKcompact : IsCompact K := by
    simpa [K] using isCompact_closedBall (0 : GKEK.Pos d) R
  obtain ⟨C, hC⟩ := hKcompact.bddAbove_image hUlip.continuous.continuousOn
  let C' := max C 0
  let c := Real.exp (-(C' + R ^ 2 / 2) / ε)
  refine ⟨c, Real.exp_pos _, ?_⟩
  intro x hx
  have hnormSq : ‖x‖ ^ 2 = ‖x.q‖ ^ 2 + ‖x.p‖ ^ 2 := by
    simpa [GKEK.Phase.q, GKEK.Phase.p] using WithLp.prod_norm_sq_eq_of_L2 x
  have hxq : ‖x.q‖ ≤ R := by
    have hR2 : ‖x‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg x]
    nlinarith [sq_nonneg ‖x.p‖]
  have hxp : ‖x.p‖ ≤ R := by
    have hR2 : ‖x‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg x]
    nlinarith [sq_nonneg ‖x.q‖]
  have hxqK : x.q ∈ K := by
    simpa [K, Metric.mem_closedBall, dist_zero_right] using hxq
  have hU : U x.q ≤ C' := le_trans (hC ⟨x.q, hxqK, rfl⟩) (le_max_left _ _)
  have hqham : GKEK.ham U x ≤ C' + R ^ 2 / 2 := by
    dsimp [GKEK.ham]
    have hp2 : ‖x.p‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg x.p]
    nlinarith
  have hexp : -(GKEK.ham U x) / ε ≥ -(C' + R ^ 2 / 2) / ε := by
    rw [ge_iff_le]
    exact div_le_div_of_nonneg_right (neg_le_neg hqham) hε.le
  rw [GKEK.gibbsDensity]
  exact Real.exp_le_exp.mpr hexp

private theorem ncoGibbsDensityLeOne {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU0 : ∀ q, 0 ≤ U q) (ε : ℝ) (hε : 0 < ε)
    (x : GKEK.Phase d) : GKEK.gibbsDensity U ε x ≤ 1 := by
  have hham : 0 ≤ GKEK.ham U x := by
    dsimp [GKEK.ham]
    nlinarith [hU0 x.q, sq_nonneg ‖x.p‖]
  rw [GKEK.gibbsDensity]
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le

private theorem ncoGibbsFiniteOn {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU0 : ∀ q, 0 ≤ U q) (ε : ℝ) (hε : 0 < ε)
    (D : Set (GKEK.Phase d)) (hD : MeasurableSet D)
    (hDvol : volume D < ⊤) : GKEK.gibbs U ε D < ⊤ := by
  rw [GKEK.gibbs, withDensity_apply _ hD]
  calc
    ∫⁻ x in D, ENNReal.ofReal (GKEK.gibbsDensity U ε x) ∂volume ≤
        ∫⁻ x in D, (1 : ℝ≥0∞) ∂volume := by
          apply lintegral_mono_ae
          apply (ae_restrict_iff' hD).2
          filter_upwards with x hx
          exact ENNReal.ofReal_le_one.mpr (ncoGibbsDensityLeOne U hU0 ε hε x)
    _ = volume D := by simp [lintegral_const]
    _ < ⊤ := hDvol

private theorem ncoGibbsMeasureLowerOnBall {d : ℕ} (U : GKEK.Pos d → ℝ)
    (ε c R : ℝ)
    (hρ : ∀ x : GKEK.Phase d, ‖x‖ ≤ R →
      c ≤ GKEK.gibbsDensity U ε x)
    (T : Set (GKEK.Phase d)) (hT : MeasurableSet T)
    (hTK : ∀ x ∈ T, ‖x‖ ≤ R) :
    ENNReal.ofReal c * volume T ≤ GKEK.gibbs U ε T := by
  let ρ : GKEK.Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)
  have hρT : ∀ᵐ x ∂volume.restrict T, ENNReal.ofReal c ≤ ρ x := by
    apply (ae_restrict_iff' hT).2
    filter_upwards with x hx
    exact ENNReal.ofReal_le_ofReal (hρ x (hTK x hx))
  calc
    ENNReal.ofReal c * volume T = ∫⁻ x in T, ENNReal.ofReal c ∂volume := by
      rw [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ∫⁻ x in T, ρ x ∂volume := lintegral_mono_ae hρT
    _ = GKEK.gibbs U ε T := by
      change ∫⁻ x in T, ρ x ∂volume = (volume.withDensity ρ) T
      rw [withDensity_apply ρ hT]

private theorem ncoGibbsEnergyBadVolume {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU0 : ∀ q, 0 ≤ U q)
    (ε : ℝ) (hε : 0 < ε) (D : Set (GKEK.Phase d))
    (hDmeas : MeasurableSet D) (hDvol : volume D < ⊤)
    (g : C(GKEK.Phase d, ℝ))
    (hgRange : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (R : ℝ)
    (hImage : ∀ x, x ∈ D → ∀ β, β < g x → ‖x‖ ≤ R)
    (β Cε k c : ℝ) (hβ : 0 < β) (hc : 0 < c)
    (hρ : ∀ x : GKEK.Phase d, ‖x‖ ≤ R →
      c ≤ GKEK.gibbsDensity U ε x)
    (henergy : ∫ x in D, (g x) ^ 2 ∂GKEK.gibbs U ε ≤ Cε / k) :
    volume {x | x ∈ D ∧ β < g x} ≤
      (ENNReal.ofReal c)⁻¹ *
        (ENNReal.ofReal (Cε / k) / ENNReal.ofReal (β ^ 2)) := by
  let μ : Measure (GKEK.Phase d) := GKEK.gibbs U ε
  let μD : Measure (GKEK.Phase d) := μ.restrict D
  let T : Set (GKEK.Phase d) := {x | x ∈ D ∧ β < g x}
  have hTmeas : MeasurableSet T := by
    dsimp [T]
    exact hDmeas.inter (measurableSet_lt measurable_const g.continuous.measurable)
  have hμDtop : μ D < ⊤ := by
    exact ncoGibbsFiniteOn U hU0 ε hε D hDmeas hDvol
  have hμDfinite : IsFiniteMeasure μD := ⟨by simpa [μD] using hμDtop⟩
  let := hμDfinite
  have hg2bound : ∀ᵐ x ∂μD, (g x) ^ 2 ∈ Set.Icc 0 1 := by
    filter_upwards with x
    obtain ⟨hx0, hx1⟩ := hgRange x
    constructor
    · positivity
    · nlinarith
  have hg2meas : AEStronglyMeasurable (fun x => (g x) ^ 2) μD :=
    (g.continuous.pow 2).aestronglyMeasurable.restrict
  have hg2mem : MemLp (fun x => (g x) ^ 2) (1 : ℝ≥0∞) μD :=
    memLp_of_bounded hg2bound hg2meas 1
  have hg2int : Integrable (fun x => (g x) ^ 2) μD := hg2mem.integrable (by norm_num)
  have henergy' : ∫ x, (g x) ^ 2 ∂μD ≤ Cε / k := by
    simpa [μ, μD] using henergy
  have hnonneg : 0 ≤ᵐ[μD] fun x => (g x) ^ 2 :=
    Filter.Eventually.of_forall fun x => sq_nonneg _
  have hlin : ENNReal.ofReal (∫ x, (g x) ^ 2 ∂μD) =
      ∫⁻ x, ENNReal.ofReal ((g x) ^ 2) ∂μD :=
    ofReal_integral_eq_lintegral_ofReal hg2int hnonneg
  have hlinle : ∫⁻ x, ENNReal.ofReal ((g x) ^ 2) ∂μD ≤ ENNReal.ofReal (Cε / k) := by
    rw [← hlin]
    exact ENNReal.ofReal_le_ofReal henergy'
  let a : ℝ≥0∞ := ENNReal.ofReal (β ^ 2)
  have ha0 : a ≠ 0 := by
    apply (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hβ)).ne'
  have hatop : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmarkmeas : Measurable (fun x => ENNReal.ofReal ((g x) ^ 2)) := by
    fun_prop
  have hmark := meas_ge_le_lintegral_div (μ := μD)
    hmarkmeas.aemeasurable (ε := a) ha0 hatop
  have hTmark : T ⊆ {x | a ≤ ENNReal.ofReal ((g x) ^ 2)} := by
    intro x hx
    obtain ⟨hxD, hxβ⟩ := hx
    obtain ⟨hx0, _⟩ := hgRange x
    have hsq : β ^ 2 ≤ (g x) ^ 2 := by nlinarith [sq_nonneg (g x - β)]
    exact ENNReal.ofReal_le_ofReal hsq
  have hμTeq : μ T = μD T := by
    calc
      μ T = μ (T ∩ D) := by congr 1; ext x; simp [T]
      _ = μD T := by rw [Measure.restrict_apply hTmeas]
  have hμT : μ T ≤ ENNReal.ofReal (Cε / k) / a := by
    calc
      μ T = μD T := hμTeq
      _ ≤ μD {x | a ≤ ENNReal.ofReal ((g x) ^ 2)} := measure_mono hTmark
      _ ≤ (∫⁻ x, ENNReal.ofReal ((g x) ^ 2) ∂μD) / a := hmark
      _ ≤ ENNReal.ofReal (Cε / k) / a := ENNReal.div_le_div_right hlinle a
  have hTlower : ENNReal.ofReal c * volume T ≤ μ T := by
    have h := ncoGibbsMeasureLowerOnBall U ε c R hρ T hTmeas (by
      intro x hx
      exact hImage x hx.1 β hx.2)
    simpa [μ] using h
  have hcne : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hctop : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  calc
    volume T = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * volume T) := by
      symm
      rw [← mul_assoc, ENNReal.inv_mul_cancel hcne hctop, one_mul]
    _ ≤ (ENNReal.ofReal c)⁻¹ *
        (ENNReal.ofReal (Cε / k) / ENNReal.ofReal (β ^ 2)) := by
      calc
        (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * volume T) =
            (ENNReal.ofReal c * volume T) * (ENNReal.ofReal c)⁻¹ := mul_comm _ _
        _ ≤ (ENNReal.ofReal (Cε / k) / ENNReal.ofReal (β ^ 2)) *
            (ENNReal.ofReal c)⁻¹ := mul_le_mul_left (hTlower.trans hμT) _
        _ = (ENNReal.ofReal c)⁻¹ *
            (ENNReal.ofReal (Cε / k) / ENNReal.ofReal (β ^ 2)) := mul_comm _ _

private theorem ncoCylinderRadiusMono {d : ℕ} {r R : ℝ} (hr : 0 < r)
    (hR : r ≤ R) :
    GKEK.kineticCylinder (d := d) r hr (0, (0 : GKEK.Phase d)) ⊆
      GKEK.kineticCylinder R (lt_of_lt_of_le hr hR) (0, (0 : GKEK.Phase d)) := by
  intro w hw
  have hw' : -r ^ 2 < w.1 ∧ w.1 ≤ 0 ∧ ‖w.2.q‖ < r ^ 3 ∧ ‖w.2.p‖ < r := by
    simpa [GKEK.kineticCylinder, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hw
  rcases hw' with ⟨ht, htop, hq, hp⟩
  have hr2 : r ^ 2 ≤ R ^ 2 := by gcongr
  have hr3 : r ^ 3 ≤ R ^ 3 := by gcongr
  have hw'' : -R ^ 2 < w.1 ∧ w.1 ≤ 0 ∧ ‖w.2.q‖ < R ^ 3 ∧ ‖w.2.p‖ < R :=
    ⟨by nlinarith, htop, lt_of_lt_of_le hq hr3, lt_of_lt_of_le hp hR⟩
  simpa [GKEK.kineticCylinder, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hw''

private noncomputable def ncoDriftExtension {d : ℕ}
    (Q : Set (ℝ × GKEK.Phase d)) (B : ℝ × GKEK.Phase d → GKEK.Pos d) :
    ℝ × GKEK.Phase d → GKEK.Pos d := by
  classical
  exact fun w => if w ∈ Q then B w else 0

private theorem ncoCoefficientClass {d : ℕ} (lam Bz ell : ℝ)
    (hlam : 0 < lam) (hBz : 0 ≤ Bz) (hell1 : ell ≤ 1)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (hBmeas : Measurable B)
    (hBbound : ∀ᵐ w ∂volume.restrict
      (GKEK.kineticCylinder 4 (by norm_num) (0, (0 : GKEK.Phase d))),
        ‖B w‖ ≤ ell * Bz) :
    GKEK.Internal.Regularity.CoefficientClass lam (max lam Bz)
      (fun _ => lam • ContinuousLinearMap.id ℝ (GKEK.Pos d))
      (ncoDriftExtension
        (GKEK.kineticCylinder 4 (by norm_num) (0, (0 : GKEK.Phase d))) B)
      (fun _ => 0) := by
  classical
  let Q4 : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder 4 (by norm_num) (0, (0 : GKEK.Phase d))
  have hQ4meas : MeasurableSet Q4 := by
    simp only [Q4, GKEK.kineticCylinder, Set.ofPred_and]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_const).inter
        ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
          (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))
  have hBbound' : ∀ᵐ w ∂volume, w ∈ Q4 → ‖B w‖ ≤ ell * Bz := by
    simpa [Q4] using (ae_restrict_iff' hQ4meas).1 hBbound
  have hBextMeas : Measurable (ncoDriftExtension
      (GKEK.kineticCylinder 4 (by norm_num) (0, (0 : GKEK.Phase d))) B) := by
    exact Measurable.ite hQ4meas hBmeas measurable_const
  have hnorm : ∀ᵐ w ∂volume, ‖ncoDriftExtension Q4 B w‖ ≤ max lam Bz := by
    filter_upwards [hBbound'] with w hw
    by_cases hwQ : w ∈ Q4
    · have hle : ell * Bz ≤ Bz := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hell1) hBz]
      calc
        ‖ncoDriftExtension Q4 B w‖ = ‖B w‖ := by simp [ncoDriftExtension, hwQ]
        _ ≤ ell * Bz := hw hwQ
        _ ≤ Bz := hle
        _ ≤ max lam Bz := le_max_right _ _
    · have hmax : 0 ≤ max lam Bz := le_trans (le_of_lt hlam) (le_max_left _ _)
      simpa [ncoDriftExtension, hwQ] using hmax
  have hstruct : ∀ᵐ w ∂volume,
      (∀ ξ η, inner ℝ ((lam • ContinuousLinearMap.id ℝ (GKEK.Pos d)) ξ) η =
        inner ℝ ξ ((lam • ContinuousLinearMap.id ℝ (GKEK.Pos d)) η)) ∧
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤
          inner ℝ ((lam • ContinuousLinearMap.id ℝ (GKEK.Pos d)) ξ) ξ ∧
        inner ℝ ((lam • ContinuousLinearMap.id ℝ (GKEK.Pos d)) ξ) ξ ≤
          max lam Bz * ‖ξ‖ ^ 2) ∧ ‖ncoDriftExtension Q4 B w‖ ≤ max lam Bz := by
    filter_upwards [hnorm] with w hBw
    refine ⟨?_, ?_, hBw⟩
    · intro ξ η
      simp [smul_apply, inner_smul_left, inner_smul_right]
    · intro ξ
      have hsq : 0 ≤ ‖ξ‖ ^ 2 := sq_nonneg _
      constructor
      · simp [smul_apply, inner_smul_left]
      · have hmul : lam * ‖ξ‖ ^ 2 ≤ max lam Bz * ‖ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hsq
        simpa [smul_apply, inner_smul_left] using hmul
  refine ⟨hlam, le_max_left _ _, measurable_const, hBextMeas, measurable_const,
    hstruct, ?_⟩
  simp [GKEK.EssentiallyBoundedOn]

private theorem ncoOpenCylinderIsOpen {d : ℕ} (r : ℝ) (hr : 0 < r) :
    IsOpen (GKEK.kineticOpenCylinder (d := d) r hr (0, (0 : GKEK.Phase d))) := by
  have htime₁ : IsOpen {w : ℝ × GKEK.Phase d | -r ^ 2 < w.1} :=
    isOpen_lt continuous_const continuous_fst
  have htime₂ : IsOpen {w : ℝ × GKEK.Phase d | w.1 < 0} :=
    isOpen_lt continuous_fst continuous_const
  have hq : Continuous fun w : ℝ × GKEK.Phase d => w.2.q := by
    change Continuous (fun w : ℝ × GKEK.Phase d => WithLp.fst w.2)
    exact (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hp : Continuous fun w : ℝ × GKEK.Phase d => w.2.p := by
    change Continuous (fun w : ℝ × GKEK.Phase d => WithLp.snd w.2)
    exact (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hqOpen : IsOpen {w : ℝ × GKEK.Phase d | ‖w.2.q‖ < r ^ 3} :=
    isOpen_lt (continuous_norm.comp hq) continuous_const
  have hpOpen : IsOpen {w : ℝ × GKEK.Phase d | ‖w.2.p‖ < r} :=
    isOpen_lt (continuous_norm.comp hp) continuous_const
  have hset : GKEK.kineticOpenCylinder (d := d) r hr
      (0, (0 : GKEK.Phase d)) =
      {w | -r ^ 2 < w.1 ∧ w.1 < 0 ∧ ‖w.2.q‖ < r ^ 3 ∧ ‖w.2.p‖ < r} := by
    ext w
    simp [GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p]
  rw [hset]
  exact htime₁.inter (htime₂.inter (hqOpen.inter hpOpen))

private theorem ncoOpenOneSubsetClosedTwo {d : ℕ} :
    GKEK.kineticOpenCylinder 1 (by norm_num) (0, (0 : GKEK.Phase d)) ⊆
      GKEK.kineticCylinder 2 (by norm_num) (0, (0 : GKEK.Phase d)) := by
  intro w hw
  have hw' : -1 ^ 2 < w.1 ∧ w.1 < 0 ∧ ‖w.2.q‖ < 1 ^ 3 ∧ ‖w.2.p‖ < 1 := by
    simpa [GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p] using hw
  rcases hw' with ⟨ht, htop, hq, hp⟩
  have ht' : -(2 : ℝ) ^ 2 < w.1 := by
    calc
      -(2 : ℝ) ^ 2 < -1 := by norm_num
      _ < w.1 := by simpa using ht
  have hq' : ‖w.2.q‖ < (2 : ℝ) ^ 3 := lt_of_lt_of_le hq (by norm_num)
  have hp' : ‖w.2.p‖ < 2 := lt_of_lt_of_le hp (by norm_num)
  have hw'' : -(2 : ℝ) ^ 2 < w.1 ∧ w.1 ≤ 0 ∧ ‖w.2.q‖ < (2 : ℝ) ^ 3 ∧ ‖w.2.p‖ < 2 :=
    ⟨ht', htop.le, hq', hp'⟩
  simpa [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p] using hw''

private theorem ncoOpenOneSubsetOpenTwo {d : ℕ} :
    GKEK.kineticOpenCylinder 1 (by norm_num) (0, (0 : GKEK.Phase d)) ⊆
      GKEK.kineticOpenCylinder 2 (by norm_num) (0, (0 : GKEK.Phase d)) := by
  intro w hw
  have hw' : -1 ^ 2 < w.1 ∧ w.1 < 0 ∧ ‖w.2.q‖ < 1 ^ 3 ∧ ‖w.2.p‖ < 1 := by
    simpa [GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p] using hw
  rcases hw' with ⟨ht, htop, hq, hp⟩
  have ht' : -(2 : ℝ) ^ 2 < w.1 := by
    calc
      -(2 : ℝ) ^ 2 < -1 := by norm_num
      _ < w.1 := by simpa using ht
  have hq' : ‖w.2.q‖ < (2 : ℝ) ^ 3 := lt_of_lt_of_le hq (by norm_num)
  have hp' : ‖w.2.p‖ < 2 := lt_of_lt_of_le hp (by norm_num)
  have hw'' : -(2 : ℝ) ^ 2 < w.1 ∧ w.1 < 0 ∧ ‖w.2.q‖ < (2 : ℝ) ^ 3 ∧ ‖w.2.p‖ < 2 :=
    ⟨ht', htop, hq', hp'⟩
  simpa [GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p] using hw''

private theorem ncoCylinderTwoMeasurable {d : ℕ} :
    MeasurableSet (GKEK.kineticCylinder 2 (by norm_num) (0, (0 : GKEK.Phase d))) := by
  simp only [GKEK.kineticCylinder, Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
        (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))

private theorem ncoKineticCylinderMeasurable {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    MeasurableSet (GKEK.kineticCylinder r hr z₀) := by
  simp only [GKEK.kineticCylinder, Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
        (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))

private theorem ncoCylinderTwoFiniteMeasure {d : ℕ} :
    volume (GKEK.kineticCylinder 2 (by norm_num) (0, (0 : GKEK.Phase d))) < ⊤ := by
  let Q : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder 2 (by norm_num) (0, (0 : GKEK.Phase d))
  have hQball : Q ⊆ Metric.closedBall (0 : ℝ × GKEK.Phase d) 12 := by
    intro w hw
    have hw' : -(2 : ℝ) ^ 2 < w.1 ∧ w.1 ≤ 0 ∧ ‖w.2.q‖ < (2 : ℝ) ^ 3 ∧ ‖w.2.p‖ < 2 := by
      simpa [Q, GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p] using hw
    rcases hw' with ⟨ht, htop, hq, hp⟩
    have htime : ‖w.1‖ ≤ 4 := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hrepr : w.2 = GKEK.Phase.mk w.2.q w.2.p := by
      change w.2 = WithLp.toLp 2 (WithLp.fst w.2, WithLp.snd w.2)
      exact (WithLp.toLp_ofLp (p := 2) w.2).symm
    have hphase : ‖w.2‖ ≤ ‖w.2.q‖ + ‖w.2.p‖ := by
      rw [hrepr]
      exact kineticRegularityNoteContractionPhaseNormBound w.2.q w.2.p
    have hphase' : ‖w.2‖ < 10 := by linarith
    rw [Metric.mem_closedBall, dist_zero_right, norm_prod_le_iff]
    exact ⟨htime.trans (by norm_num), hphase'.le.trans (by norm_num)⟩
  have hball : IsCompact (Metric.closedBall (0 : ℝ × GKEK.Phase d) 12) :=
    isCompact_closedBall (0 : ℝ × GKEK.Phase d) 12
  exact lt_of_le_of_lt (measure_mono hQball) hball.measure_lt_top

private theorem ncoGradPComponent {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (w : ℝ × GKEK.Phase d) (i : Fin d) :
    GKEK.gradP φ w i = GKEK.spacetimeMomentumPartial φ i w := by
  unfold GKEK.gradP GKEK.spacetimeMomentumPartial
  calc
    (gradient (fun p : GKEK.Pos d => φ (w.1, GKEK.Phase.mk w.2.q p)) w.2.p) i =
        inner ℝ (gradient (fun p : GKEK.Pos d => φ (w.1, GKEK.Phase.mk w.2.q p)) w.2.p)
          (EuclideanSpace.single i 1) := by
            rw [EuclideanSpace.inner_single_right]
            simp
    _ = fderiv ℝ (fun p : GKEK.Pos d => φ (w.1, GKEK.Phase.mk w.2.q p))
        w.2.p (EuclideanSpace.single i 1) := inner_gradient_left

private theorem ncoWeakGradientRestrict {d : ℕ}
    {U V : Set (ℝ × GKEK.Phase d)} (hVU : V ⊆ U) (hV : IsOpen V)
    {f : ℝ × GKEK.Phase d → ℝ} {G : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn U f G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn V f G := by
  refine ⟨hV, hG.2.1.mono_measure (Measure.restrict_mono_set volume hVU), ?_, ?_, ?_⟩
  · intro K hK hKV
    exact hG.2.2.1 K hK (hKV.trans hVU)
  · intro K hK hKV
    exact hG.2.2.2.1 K hK (hKV.trans hVU)
  · intro φ hφ hφV i
    have htest := GKEK.Internal.Regularity.kinetic_test_derivative_supports hφ.1
    have htransport : Function.support
        (fun w => f w * GKEK.kineticTransport φ w) ⊆ V := by
      apply Function.support_subset_iff'.2
      intro w hw
      have hzero : GKEK.kineticTransport φ w = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hs
        exact hw (hφV (htest.1.2 hs))
      simp [hzero]
    have hpartial : Function.support
        (fun w => f w * GKEK.spacetimeMomentumPartial φ i w) ⊆ V := by
      apply Function.support_subset_iff'.2
      intro w hw
      have hnotφ : w ∉ tsupport φ := fun hs => hw (hφV hs)
      have hzero : GKEK.spacetimeMomentumPartial φ i w = 0 := by
        have hgradzero : GKEK.gradP φ w = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hs'
          exact hnotφ (htest.2.2 hs')
        rw [← ncoGradPComponent]
        simp [hgradzero]
      simp [hzero]
    have hright : Function.support (fun w => G w i * φ w) ⊆ V := by
      apply Function.support_subset_iff'.2
      intro w hw
      have hzero : φ w = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hs
        exact hw (hφV hs)
      simp [hzero]
    have hleftEq : ∫ w in U, f w * GKEK.spacetimeMomentumPartial φ i w ∂volume =
        ∫ w in V, f w * GKEK.spacetimeMomentumPartial φ i w ∂volume :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
        hG.1.measurableSet hVU
        (fun w hw => by
          have hnot : w ∉ V := hw.2
          have hzero : f w * GKEK.spacetimeMomentumPartial φ i w = 0 := by
            by_contra hn
            exact hnot (hpartial (Function.mem_support.mpr hn))
          exact hzero)
    have hrightEq : ∫ w in U, G w i * φ w ∂volume = ∫ w in V, G w i * φ w ∂volume :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
        hG.1.measurableSet hVU
        (fun w hw => by
          have hnot : w ∉ V := hw.2
          have hzero : G w i * φ w = 0 := by
            by_contra hn
            exact hnot (hright (Function.mem_support.mpr hn))
          exact hzero)
    calc
      ∫ w in V, f w * GKEK.spacetimeMomentumPartial φ i w ∂volume =
          ∫ w in U, f w * GKEK.spacetimeMomentumPartial φ i w ∂volume := hleftEq.symm
      _ = -∫ w in U, G w i * φ w ∂volume :=
        hG.2.2.2.2 φ hφ (hφV.trans hVU) i
      _ = -∫ w in V, G w i * φ w ∂volume := by rw [hrightEq]

private theorem ncoWeakSubsolutionRestrict {d : ℕ}
    {U V : Set (ℝ × GKEK.Phase d)} (hVU : V ⊆ U) (hV : IsOpen V)
    {A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d}
    {B : ℝ × GKEK.Phase d → GKEK.Pos d} {S f : ℝ × GKEK.Phase d → ℝ}
    (hsub : GKEK.IsWeakSubsolution U A B S f) :
    GKEK.IsWeakSubsolution V A B S f := by
  rcases hsub with ⟨G, hG, hineq⟩
  refine ⟨G, ncoWeakGradientRestrict hVU hV hG, ?_⟩
  intro φ hφ hφV hφnonneg
  have htest := GKEK.Internal.Regularity.kinetic_test_derivative_supports hφ.1
  have htransport : Function.support
      (fun w => f w * GKEK.kineticTransport φ w) ⊆ V := by
    apply Function.support_subset_iff'.2
    intro w hw
    have hzero : GKEK.kineticTransport φ w = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hs
      exact hw (hφV (htest.1.2 hs))
    simp [hzero]
  have hdiffusion : Function.support
      (fun w => inner ℝ (A w (G w)) (GKEK.gradP φ w)) ⊆ V := by
    apply Function.support_subset_iff'.2
    intro w hw
    have hzero : GKEK.gradP φ w = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hs
      exact hw (hφV (htest.2.2 hs))
    simp [hzero]
  have hsource : Function.support
      (fun w => (inner ℝ (B w) (G w) + S w) * φ w) ⊆ V := by
    apply Function.support_subset_iff'.2
    intro w hw
    have hzero : φ w = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hs
      exact hw (hφV hs)
    simp [hzero]
  have htransportEq := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (μ := volume) hG.1.measurableSet hVU (fun w hw => by
      have hnot : w ∉ V := hw.2
      have hzero : f w * GKEK.kineticTransport φ w = 0 := by
        by_contra hn
        exact hnot (htransport (Function.mem_support.mpr hn))
      exact hzero)
  have hdiffusionEq := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (μ := volume) hG.1.measurableSet hVU (fun w hw => by
      have hnot : w ∉ V := hw.2
      have hzero : inner ℝ (A w (G w)) (GKEK.gradP φ w) = 0 := by
        by_contra hn
        exact hnot (hdiffusion (Function.mem_support.mpr hn))
      exact hzero)
  have hsourceEq := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (μ := volume) hG.1.measurableSet hVU (fun w hw => by
      have hnot : w ∉ V := hw.2
      have hzero : (inner ℝ (B w) (G w) + S w) * φ w = 0 := by
        by_contra hn
        exact hnot (hsource (Function.mem_support.mpr hn))
      exact hzero)
  have hineq' := hineq φ hφ (hφV.trans hVU) hφnonneg
  rw [← htransportEq, ← hdiffusionEq, ← hsourceEq]
  exact hineq'

private theorem ncoWeakSubsolutionDriftCongr {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} (hUmeas : MeasurableSet U)
    {A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d}
    {B₁ B₂ : ℝ × GKEK.Phase d → GKEK.Pos d}
    {S f : ℝ × GKEK.Phase d → ℝ}
    (hB : ∀ z ∈ U, B₁ z = B₂ z)
    (hsub : GKEK.IsWeakSubsolution U A B₁ S f) :
    GKEK.IsWeakSubsolution U A B₂ S f := by
  rcases hsub with ⟨G, hG, hineq⟩
  refine ⟨G, hG, ?_⟩
  intro φ hφ hφU hφnonneg
  have hsource : ∫ z in U, (inner ℝ (B₁ z) (G z) + S z) * φ z ∂volume =
      ∫ z in U, (inner ℝ (B₂ z) (G z) + S z) * φ z ∂volume := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hUmeas] with z hz
    rw [hB z hz]
  simpa only [hsource] using hineq φ hφ hφU hφnonneg

private theorem ncoSubsolutionPairingsIntegrable {d : ℕ}
    (lam Λ : ℝ) (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    {U : Set (ℝ × GKEK.Phase d)} {G : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hG : GKEK.WeakSubsolutionWithGradient U A B S f G)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (hφU : tsupport φ ⊆ U) :
    IntegrableOn (fun z => f z * GKEK.kineticTransport φ z) U volume ∧
      IntegrableOn (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) U volume ∧
      IntegrableOn (fun z => (inner ℝ (B z) (G z) + S z) * φ z) U volume := by
  let K : Set (ℝ × GKEK.Phase d) := tsupport φ
  have hK : IsCompact K := by simpa [K, HasCompactSupport] using hφ.2
  have hfmem : MemLp f (2 : ℝ≥0∞) (volume.restrict K) := hG.1.2.2.1 K hK hφU
  have hGmem : MemLp G (2 : ℝ≥0∞) (volume.restrict K) := hG.1.2.2.2.1 K hK hφU
  have htransport := GKEK.Internal.Regularity.subsolutionTransportPairingIntegrable
    f φ hφ hfmem
  have hpairings := GKEK.Internal.Regularity.subsolutionPairingsIntegrableOn
    lam Λ A B S hcoef G φ hφ hGmem
  exact ⟨htransport.integrableOn, hpairings.1.integrableOn, hpairings.2.integrableOn⟩

private instance ncoTimePhaseHaar {d : ℕ} :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × GKEK.Phase d)) := by
  rw [Measure.volume_eq_prod]
  exact Measure.prod.instIsAddHaarMeasure _ _

private def ncoPhaseQReflection {d : ℕ} (x : GKEK.Phase d) : GKEK.Phase d :=
  GKEK.Phase.mk (-x.q) x.p

private theorem ncoPhaseQReflectionMeasurePreserving {d : ℕ} :
    MeasurePreserving (ncoPhaseQReflection (d := d))
      (volume : Measure (GKEK.Phase d)) volume := by
  let σ : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d × GKEK.Pos d :=
    Prod.map Neg.neg id
  have hσ : MeasurePreserving σ
      (volume : Measure (GKEK.Pos d × GKEK.Pos d)) volume := by
    exact (Measure.measurePreserving_neg (volume : Measure (GKEK.Pos d))).prod
      (MeasurePreserving.id volume)
  have hOf := WithLp.volume_preserving_ofLp (GKEK.Pos d) (GKEK.Pos d)
  have hTo := WithLp.volume_preserving_toLp (GKEK.Pos d) (GKEK.Pos d)
  have hfun : ncoPhaseQReflection (d := d) =
      WithLp.toLp 2 ∘ σ ∘ (WithLp.ofLp : GKEK.Phase d → GKEK.Pos d × GKEK.Pos d) := by
    funext x
    apply WithLp.ofLp_injective
    change (-WithLp.fst x, WithLp.snd x) = (-WithLp.fst x, WithLp.snd x)
    rfl
  rw [hfun]
  exact hTo.comp (hσ.comp hOf)

private def ncoSpacetimeReflection {d : ℕ} (w : ℝ × GKEK.Phase d) :
    ℝ × GKEK.Phase d := (-w.1, ncoPhaseQReflection w.2)

private theorem ncoSpacetimeReflectionMeasurePreserving {d : ℕ} :
    MeasurePreserving (ncoSpacetimeReflection (d := d))
      (volume : Measure (ℝ × GKEK.Phase d)) volume := by
  have ht := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hp := ncoPhaseQReflectionMeasurePreserving (d := d)
  have hp' : MeasurePreserving (ncoSpacetimeReflection (d := d))
      ((volume : Measure ℝ).prod (volume : Measure (GKEK.Phase d)))
      ((volume : Measure ℝ).prod (volume : Measure (GKEK.Phase d))) := by
    change MeasurePreserving (Prod.map Neg.neg (ncoPhaseQReflection (d := d))) _ _
    exact ht.prod hp
  simpa only [Measure.volume_eq_prod] using hp'

private def ncoPastAffine {d : ℕ} (ell : ℝ) (hell : 0 < ell)
    (z : GKEK.Phase d) (w : ℝ × GKEK.Phase d) : ℝ × GKEK.Phase d :=
  GKEK.kolmogorovMul (0, z)
    (GKEK.kineticDilation ell hell (ncoSpacetimeReflection w))

private theorem ncoPastAffinePhase {d : ℕ} (ell : ℝ) (hell : 0 < ell)
    (z : GKEK.Phase d) (w : ℝ × GKEK.Phase d) :
    (ncoPastAffine ell hell z w).2 =
      GKEK.Phase.mk
        (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q)
        (z.p + ell • w.2.p) := by
  apply WithLp.ofLp_injective
  simp [ncoPastAffine, ncoSpacetimeReflection, ncoPhaseQReflection,
    GKEK.kolmogorovMul, GKEK.kineticDilation, GKEK.Phase.mk,
    GKEK.Phase.q, GKEK.Phase.p]
  module

private theorem ncoPastAffinePreimageVolume {d : ℕ} (ell : ℝ) (hell : 0 < ell)
    (z : GKEK.Phase d) (S : Set (ℝ × GKEK.Phase d)) (hS : MeasurableSet S) :
    volume ((ncoPastAffine ell hell z) ⁻¹' S) =
      ENNReal.ofReal (ell⁻¹ ^ (4 * d + 2)) * volume S := by
  let f : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun w =>
    GKEK.kolmogorovMul (0, z) (GKEK.kineticDilation ell hell w)
  have hf : Measurable f := by
    change Measurable (fun w => GKEK.kolmogorovMul (0, z)
      (GKEK.kineticDilation ell hell w))
    fun_prop [GKEK.kolmogorovMul, GKEK.kineticDilation,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hS' : NullMeasurableSet (f ⁻¹' S) volume := (hf hS).nullMeasurableSet
  have hpre := ncoSpacetimeReflectionMeasurePreserving (d := d)
    |>.measure_preimage hS'
  have hpre' : (ncoPastAffine ell hell z) ⁻¹' S =
      ncoSpacetimeReflection ⁻¹' (f ⁻¹' S) := by
    ext w
    rfl
  rw [hpre']
  rw [hpre]
  exact GKEK.Internal.Regularity.pullbackPreimageVolume ell hell (0, z) S hS

private def ncoPastCylinder {d : ℕ} : Set (ℝ × GKEK.Phase d) :=
  GKEK.kineticCylinder (1 / 20) (by norm_num)
    (-2 * (1 / 20 : ℝ) ^ 2, (0 : GKEK.Phase d))

private theorem ncoPastCylinderMeasurable {d : ℕ} :
    MeasurableSet (ncoPastCylinder (d := d)) := by
  simp only [ncoPastCylinder, GKEK.kineticCylinder, Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
        (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))

private theorem ncoPastCylinderVolumePos {d : ℕ} :
    0 < volume (ncoPastCylinder (d := d)) := by
  let O : Set (ℝ × GKEK.Phase d) :=
    {w | -(3 : ℝ) * (1 / 20 : ℝ) ^ 2 < w.1 ∧
      w.1 < -(2 : ℝ) * (1 / 20 : ℝ) ^ 2 ∧
      ‖w.2.q‖ < (1 / 20 : ℝ) ^ 3 ∧ ‖w.2.p‖ < 1 / 20}
  have htime₁ : IsOpen {w : ℝ × GKEK.Phase d |
      -(3 : ℝ) * (1 / 20 : ℝ) ^ 2 < w.1} :=
    isOpen_lt continuous_const continuous_fst
  have htime₂ : IsOpen {w : ℝ × GKEK.Phase d |
      w.1 < -(2 : ℝ) * (1 / 20 : ℝ) ^ 2} :=
    isOpen_lt continuous_fst continuous_const
  have hq : Continuous fun w : ℝ × GKEK.Phase d => w.2.q := by
    change Continuous (fun w : ℝ × GKEK.Phase d => WithLp.fst w.2)
    exact (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hp : Continuous fun w : ℝ × GKEK.Phase d => w.2.p := by
    change Continuous (fun w : ℝ × GKEK.Phase d => WithLp.snd w.2)
    exact (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hO : IsOpen O := by
    dsimp [O]
    exact htime₁.inter (htime₂.inter
      ((isOpen_lt (continuous_norm.comp hq) continuous_const).inter
        (isOpen_lt (continuous_norm.comp hp) continuous_const)))
  have hOsub : O ⊆ ncoPastCylinder := by
    intro w hw
    have ht : -(2 : ℝ) * (1 / 20 : ℝ) ^ 2 - (1 / 20 : ℝ) ^ 2 < w.1 := by
      nlinarith [hw.1]
    have hmem : -(2 : ℝ) * (1 / 20 : ℝ) ^ 2 - (1 / 20 : ℝ) ^ 2 < w.1 ∧
        w.1 ≤ -(2 : ℝ) * (1 / 20 : ℝ) ^ 2 ∧
        ‖w.2.q‖ < (1 / 20 : ℝ) ^ 3 ∧ ‖w.2.p‖ < 1 / 20 :=
      ⟨ht, hw.2.1.le, hw.2.2⟩
    simpa [ncoPastCylinder, GKEK.kineticCylinder, GKEK.Phase.q,
      GKEK.Phase.p, GKEK.Phase.mk] using hmem
  have hpoint : ((-(5 / 2 : ℝ) * (1 / 20 : ℝ) ^ 2), (0 : GKEK.Phase d)) ∈ O := by
    change -(3 : ℝ) * (1 / 20 : ℝ) ^ 2 < _ ∧
      _ < -(2 : ℝ) * (1 / 20 : ℝ) ^ 2 ∧
      ‖(0 : GKEK.Phase d).q‖ < (1 / 20 : ℝ) ^ 3 ∧
      ‖(0 : GKEK.Phase d).p‖ < 1 / 20
    simp [GKEK.Phase.q, GKEK.Phase.p]
    norm_num
  exact lt_of_lt_of_le (hO.measure_pos volume ⟨_, hpoint⟩) (measure_mono hOsub)

private theorem ncoPastCylinderVolumeLtTop {d : ℕ} :
    volume (ncoPastCylinder (d := d)) < ⊤ := by
  have hsubset : ncoPastCylinder (d := d) ⊆
      Metric.closedBall (0 : ℝ × GKEK.Phase d) 1 := by
    intro w hw
    have hw0 : -(2 : ℝ) * (1 / 20 : ℝ) ^ 2 - (1 / 20 : ℝ) ^ 2 < w.1 ∧
        w.1 ≤ -(2 : ℝ) * (1 / 20 : ℝ) ^ 2 ∧
        ‖w.2.q‖ < (1 / 20 : ℝ) ^ 3 ∧ ‖w.2.p‖ < 1 / 20 := by
      simpa [ncoPastCylinder, GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
        GKEK.Phase.mk, and_assoc] using hw
    have ht3 : -(3 : ℝ) * (1 / 20 : ℝ) ^ 2 < w.1 := by nlinarith [hw0.1]
    rcases hw0 with ⟨_, htop, hq, hp⟩
    have htime : ‖w.1‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [ht3, htop]
    have hphase : ‖w.2‖ ≤ ‖w.2.q‖ + ‖w.2.p‖ :=
      kineticRegularityNoteContractionPhaseNormBound w.2.q w.2.p
    have hphase' : ‖w.2‖ ≤ 1 := by norm_num at hq hp ⊢; linarith
    rw [Metric.mem_closedBall, dist_zero_right, norm_prod_le_iff]
    exact ⟨htime, hphase'⟩
  exact lt_of_le_of_lt (measure_mono hsubset)
    (isCompact_closedBall (0 : ℝ × GKEK.Phase d) 1).measure_lt_top

private theorem ncoPastAffinePhaseNormBound {d : ℕ} (ell : ℝ) (hell : 0 < ell)
    (hell1 : ell ≤ 1) (z : GKEK.Phase d) (w : ℝ × GKEK.Phase d)
    (hw : w ∈ ncoPastCylinder) :
    ‖(ncoPastAffine ell hell z w).2‖ ≤
      5 + 2 * (‖z.q‖ + ‖z.p‖) := by
  have hw' : -(3 : ℝ) * (1 / 20 : ℝ) ^ 2 < w.1 ∧
      w.1 ≤ -(2 : ℝ) * (1 / 20 : ℝ) ^ 2 ∧
      ‖w.2.q‖ < (1 / 20 : ℝ) ^ 3 ∧ ‖w.2.p‖ < 1 / 20 := by
    have hw0 : -(2 : ℝ) * (1 / 20 : ℝ) ^ 2 - (1 / 20 : ℝ) ^ 2 < w.1 ∧
        w.1 ≤ -(2 : ℝ) * (1 / 20 : ℝ) ^ 2 ∧
        ‖w.2.q‖ < (1 / 20 : ℝ) ^ 3 ∧ ‖w.2.p‖ < 1 / 20 := by
      simpa [ncoPastCylinder, GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
        GKEK.Phase.mk, and_assoc] using hw
    exact ⟨by nlinarith [hw0.1], hw0.2.1, hw0.2.2.1, hw0.2.2.2⟩
  have ht : |w.1| ≤ 1 := by
    rw [abs_le]
    constructor <;> norm_num at hw' ⊢ <;> linarith
  have hq : ‖(ncoPastAffine ell hell z w).2.q‖ ≤ ‖z.q‖ + ‖z.p‖ + 1 := by
    rw [ncoPastAffinePhase]
    change ‖z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q‖ ≤ _
    have hcoef : |ell ^ 2 * w.1| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ell)]
      have he2 : ell ^ 2 ≤ 1 := by nlinarith [hell, hell1]
      calc
        ell ^ 2 * |w.1| ≤ ell ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left ht (sq_nonneg ell)
        _ ≤ 1 := by simpa using he2
    have hell3 : 0 ≤ ell ^ 3 ∧ ell ^ 3 ≤ 1 := by
      constructor
      · positivity
      · calc
          ell ^ 3 = ell ^ 2 * ell := by ring
          _ ≤ 1 * ell := mul_le_mul_of_nonneg_right (by nlinarith [hell, hell1]) hell.le
          _ ≤ 1 := by simpa using hell1
    have hterm : ‖(ell ^ 2 * w.1) • z.p‖ ≤ ‖z.p‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |ell ^ 2 * w.1| * ‖z.p‖ ≤ 1 * ‖z.p‖ :=
        mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
      _ = ‖z.p‖ := one_mul _
    have htermq : ‖ell ^ 3 • w.2.q‖ ≤ 1 := by
      rw [norm_smul]
      have ha : |ell ^ 3| ≤ 1 := by rw [abs_of_nonneg hell3.1]; exact hell3.2
      have hb : ‖w.2.q‖ ≤ 1 := hw'.2.2.1.le.trans (by norm_num)
      calc |ell ^ 3| * ‖w.2.q‖ ≤ 1 * 1 :=
        mul_le_mul ha hb (norm_nonneg _) (by norm_num)
      _ = 1 := one_mul _
    calc
      ‖z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q‖ ≤
          ‖z.q‖ + ‖(ell ^ 2 * w.1) • z.p‖ + ‖ell ^ 3 • w.2.q‖ := by
        calc
          ‖(z.q - (ell ^ 2 * w.1) • z.p) - ell ^ 3 • w.2.q‖ ≤
              ‖z.q - (ell ^ 2 * w.1) • z.p‖ + ‖ell ^ 3 • w.2.q‖ := norm_sub_le _ _
          _ ≤ (‖z.q‖ + ‖(ell ^ 2 * w.1) • z.p‖) + ‖ell ^ 3 • w.2.q‖ := by
            gcongr
            exact norm_sub_le _ _
      _ ≤ ‖z.q‖ + ‖z.p‖ + 1 := by linarith
  have hp : ‖(ncoPastAffine ell hell z w).2.p‖ ≤ ‖z.p‖ + 1 := by
    rw [ncoPastAffinePhase]
    change ‖z.p + ell • w.2.p‖ ≤ _
    have hterm : ‖ell • w.2.p‖ ≤ 1 := by
      rw [norm_smul]
      have ha : |ell| ≤ 1 := abs_le.2 ⟨by linarith [hell], hell1⟩
      have hb : ‖w.2.p‖ ≤ 1 := hw'.2.2.2.le.trans (by norm_num)
      calc |ell| * ‖w.2.p‖ ≤ 1 * 1 :=
        mul_le_mul ha hb (norm_nonneg _) (by norm_num)
      _ = 1 := one_mul _
    calc ‖z.p + ell • w.2.p‖ ≤ ‖z.p‖ + ‖ell • w.2.p‖ := norm_add_le _ _
      _ ≤ ‖z.p‖ + 1 := by simpa [add_comm] using add_le_add_left hterm ‖z.p‖
  have hphase := kineticRegularityNoteContractionPhaseNormBound
    (ncoPastAffine ell hell z w).2.q (ncoPastAffine ell hell z w).2.p
  calc
    ‖(ncoPastAffine ell hell z w).2‖ ≤
        ‖(ncoPastAffine ell hell z w).2.q‖ +
          ‖(ncoPastAffine ell hell z w).2.p‖ := hphase
    _ ≤ 5 + 2 * (‖z.q‖ + ‖z.p‖) := by
      nlinarith [hq, hp, norm_nonneg z.q, norm_nonneg z.p]

private theorem ncoPastGoodVolumeEventually {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q) (ε : ℝ) (hε : 0 < ε)
    (D : Set (GKEK.Phase d)) (hDmeas : MeasurableSet D) (hDcompact : IsCompact D)
    (hDvol : volume D < ⊤) (z : GKEK.Phase d) (ell : ℝ) (hell : 0 < ell)
    (_hell1 : ell ≤ 1) (β δ₀ Cε : ℝ) (hβ : 0 < β) (hδ₀ : 0 < δ₀)
    (_hCε : 0 ≤ Cε) (k : {r : ℝ // 0 < r} → {r : ℝ // 0 < r})
    (hkinf : Tendsto (fun j => (k j).1) atTop atTop)
    (g : {r : ℝ // 0 < r} → C(GKEK.Phase d, ℝ))
    (hgrange : ∀ j x, 0 ≤ (g j).1 x ∧ (g j).1 x ≤ 1)
    (henergy : ∀ j, ∫ x in D, ((g j).1 x) ^ 2 ∂GKEK.gibbs U ε ≤ Cε / (k j).1)
    (hgeometry : ENNReal.ofReal δ₀ * volume (ncoPastCylinder (d := d)) ≤
      volume {w ∈ ncoPastCylinder | (ncoPastAffine ell hell z w).2 ∈ D}) :
    ∀ᶠ j in atTop,
      ENNReal.ofReal (δ₀ / 2) * volume (ncoPastCylinder (d := d)) ≤
        volume {w ∈ ncoPastCylinder |
          (ncoPastAffine ell hell z w).2 ∈ D ∧
            (g j).1 ((ncoPastAffine ell hell z w).2) ≤ β} := by
  obtain ⟨C, hC⟩ := hDcompact.bddAbove_image continuous_norm.continuousOn
  let R : ℝ := max C 0
  have hR : 0 ≤ R := by positivity
  obtain ⟨c, hc, hρ⟩ := ncoGibbsDensityLowerOnBall U hUlip ε hε R hR
  let J : Set ℝ := Set.Icc (ell ^ 2 * (1 / 20 : ℝ) ^ 2)
    (3 * ell ^ 2 * (1 / 20 : ℝ) ^ 2)
  have hJmeas : MeasurableSet J := by simp [J, measurableSet_Icc]
  have hJvol : volume J = ENNReal.ofReal (2 * ell ^ 2 * (1 / 20 : ℝ) ^ 2) := by
    rw [Real.volume_Icc]
    congr 1
    ring
  have hJtop : volume J < ⊤ := by rw [hJvol]; exact ENNReal.ofReal_lt_top
  let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := ncoPastAffine ell hell z
  let P : Set (ℝ × GKEK.Phase d) := {w ∈ ncoPastCylinder | (Φ w).2 ∈ D}
  let Bad : {r : ℝ // 0 < r} → Set (ℝ × GKEK.Phase d) := fun j =>
    {w ∈ ncoPastCylinder | (Φ w).2 ∈ D ∧ β < (g j).1 (Φ w).2}
  let Good : {r : ℝ // 0 < r} → Set (ℝ × GKEK.Phase d) := fun j =>
    {w ∈ ncoPastCylinder | (Φ w).2 ∈ D ∧ (g j).1 (Φ w).2 ≤ β}
  have hΦmeas : Measurable Φ := by
    have hΦeq : Φ = fun w =>
        (ell ^ 2 * (-w.1), GKEK.Phase.mk
          (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q)
          (z.p + ell • w.2.p)) := by
      funext w
      apply Prod.ext
      · simp [Φ, ncoPastAffine, ncoSpacetimeReflection,
          GKEK.kineticDilation, GKEK.kolmogorovMul]
      · exact ncoPastAffinePhase ell hell z w
    rw [hΦeq]
    have htime : Measurable (fun w : ℝ × GKEK.Phase d => ell ^ 2 * (-w.1)) :=
      measurable_const.mul (measurable_neg.comp measurable_fst)
    have hOf : Measurable (fun w : ℝ × GKEK.Phase d => WithLp.ofLp w.2) :=
      Measurable.comp (WithLp.measurable_ofLp 2
        (GKEK.Pos d × GKEK.Pos d)) measurable_snd
    have hwq : Measurable (fun w : ℝ × GKEK.Phase d => w.2.q) := by
      change Measurable (fun w : ℝ × GKEK.Phase d => WithLp.fst w.2)
      exact measurable_fst.comp hOf
    have hwp : Measurable (fun w : ℝ × GKEK.Phase d => w.2.p) := by
      change Measurable (fun w : ℝ × GKEK.Phase d => WithLp.snd w.2)
      exact measurable_snd.comp hOf
    have hcoef : Measurable (fun w : ℝ × GKEK.Phase d => ell ^ 2 * w.1) :=
      measurable_const.mul measurable_fst
    have hqterm : Measurable (fun w : ℝ × GKEK.Phase d =>
        (ell ^ 2 * w.1) • z.p) := hcoef.smul measurable_const
    have hqcoef₂ : Measurable (fun _ : ℝ × GKEK.Phase d => ell ^ 3) := measurable_const
    have hqterm₂ : Measurable (fun w : ℝ × GKEK.Phase d => ell ^ 3 • w.2.q) :=
      hqcoef₂.smul hwq
    have hq : Measurable (fun w : ℝ × GKEK.Phase d =>
        z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q) :=
      (measurable_const.sub hqterm).sub hqterm₂
    have hpcoef : Measurable (fun _ : ℝ × GKEK.Phase d => ell) := measurable_const
    have hpterm : Measurable (fun w : ℝ × GKEK.Phase d => ell • w.2.p) :=
      hpcoef.smul hwp
    have hp : Measurable (fun w : ℝ × GKEK.Phase d => z.p + ell • w.2.p) :=
      measurable_const.add hpterm
    have hphase : Measurable (fun w : ℝ × GKEK.Phase d =>
        GKEK.Phase.mk (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q)
          (z.p + ell • w.2.p)) := by
      change Measurable (fun w : ℝ × GKEK.Phase d => WithLp.toLp 2
        (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q,
          z.p + ell • w.2.p))
      exact (WithLp.measurable_toLp 2
        (GKEK.Pos d × GKEK.Pos d)).comp (hq.prodMk hp)
    exact htime.prodMk hphase
  have hPmeas : MeasurableSet P := by
    dsimp [P]
    exact ncoPastCylinderMeasurable.inter
      (hDmeas.preimage (measurable_snd.comp hΦmeas))
  have hPsub : P ⊆ ncoPastCylinder := by intro w hw; exact hw.1
  have hPtop : volume P ≠ ⊤ := ne_of_lt <| lt_of_le_of_lt
    (measure_mono hPsub) ncoPastCylinderVolumeLtTop
  have hreal : Tendsto (fun j => Cε / (k j).1) atTop (𝓝 0) := by
    have hinv : Tendsto (fun j => (k j).1⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hkinf
    simpa [div_eq_mul_inv, mul_comm] using hinv.const_mul Cε
  have ha0 : ENNReal.ofReal (β ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hβ)).ne'
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  let K : ℝ≥0∞ := ENNReal.ofReal (ell⁻¹ ^ (4 * d + 2)) * volume J *
    (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal (β ^ 2))⁻¹
  have hKtop : K ≠ ⊤ := by
    apply ENNReal.mul_ne_top
    · apply ENNReal.mul_ne_top
      · apply ENNReal.mul_ne_top <;> simp [hJtop.ne, ENNReal.ofReal_ne_top]
      · exact (ENNReal.inv_ne_top.mpr hc0)
    · exact ENNReal.inv_ne_top.mpr ha0
  have hRHS : Tendsto (fun j => K * ENNReal.ofReal (Cε / (k j).1))
      atTop (𝓝 0) := by
    have hcast : Tendsto (fun j => ENNReal.ofReal (Cε / (k j).1)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hreal
    have hmul := (ENNReal.continuousAt_const_mul (a := K) (b := 0)
      (Or.inl hKtop)).tendsto.comp hcast
    have hfun : (fun j => K * ENNReal.ofReal (Cε / (k j).1)) =
        (fun x => K * x) ∘ (fun j => ENNReal.ofReal (Cε / (k j).1)) := rfl
    rw [hfun]
    simpa using hmul
  have hbadBound : ∀ j, volume (Bad j) ≤ K * ENNReal.ofReal (Cε / (k j).1) := by
    intro j
    have hTmeas : MeasurableSet {x : GKEK.Phase d | x ∈ D ∧ β < (g j).1 x} :=
      hDmeas.inter (measurableSet_lt measurable_const (g j).continuous.measurable)
    have hImage : ∀ x, x ∈ D → ∀ b, b < (g j).1 x → ‖x‖ ≤ R := by
      intro x hx b hb
      exact le_trans (hC ⟨x, hx, rfl⟩) (le_max_left _ _)
    have hTbound := ncoGibbsEnergyBadVolume U hU0 ε hε D hDmeas hDvol
      (g j) (hgrange j) R hImage β Cε (k j).1 c hβ hc hρ (henergy j)
    let S : Set (ℝ × GKEK.Phase d) := J ×ˢ {x : GKEK.Phase d | x ∈ D ∧ β < (g j).1 x}
    have hSmeas : MeasurableSet S := hJmeas.prod hTmeas
    have hBadSub : Bad j ⊆ Φ ⁻¹' S := by
      intro w hw
      rcases hw with ⟨hwE, hwD, hwβ⟩
      have htime : (Φ w).1 = ell ^ 2 * (-w.1) := by
        simp [Φ, ncoPastAffine, ncoSpacetimeReflection,
          GKEK.kineticDilation, GKEK.kolmogorovMul]
      have hlag : 2 * (1 / 20 : ℝ) ^ 2 ≤ -w.1 ∧ -w.1 <
          3 * (1 / 20 : ℝ) ^ 2 := by
        have hw0 : -(2 : ℝ) * (1 / 20 : ℝ) ^ 2 - (1 / 20 : ℝ) ^ 2 < w.1 ∧
            w.1 ≤ -(2 : ℝ) * (1 / 20 : ℝ) ^ 2 ∧
            ‖w.2.q‖ < (1 / 20 : ℝ) ^ 3 ∧ ‖w.2.p‖ < 1 / 20 := by
          simpa [ncoPastCylinder, GKEK.kineticCylinder, GKEK.Phase.mk,
            GKEK.Phase.q, GKEK.Phase.p, and_assoc] using hwE
        constructor <;> nlinarith [hw0.1, hw0.2.1]
      have htimeJ : (Φ w).1 ∈ J := by
        rw [htime]
        dsimp [J]
        constructor
        · exact mul_le_mul_of_nonneg_left (by nlinarith [hlag.1]) (sq_nonneg ell)
        · calc
            ell ^ 2 * (-w.1) ≤ ell ^ 2 * (3 * (1 / 20 : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hlag.2.le (sq_nonneg ell)
            _ = 3 * ell ^ 2 * (1 / 20 : ℝ) ^ 2 := by ring
      exact ⟨htimeJ, hwD, hwβ⟩
    have hPre : volume (Φ ⁻¹' S) =
        ENNReal.ofReal (ell⁻¹ ^ (4 * d + 2)) * volume S :=
      ncoPastAffinePreimageVolume ell hell z S hSmeas
    have hprod : volume S = volume J * volume {x : GKEK.Phase d | x ∈ D ∧ β < (g j).1 x} := by
      dsimp [S]
      rw [Measure.volume_eq_prod, Measure.prod_prod]
    have hbound : volume (Bad j) ≤
        ENNReal.ofReal (ell⁻¹ ^ (4 * d + 2)) * volume J *
          ((ENNReal.ofReal c)⁻¹ *
            (ENNReal.ofReal (Cε / (k j).1) / ENNReal.ofReal (β ^ 2))) := by
      calc
        volume (Bad j) ≤ volume (Φ ⁻¹' S) := measure_mono hBadSub
        _ = ENNReal.ofReal (ell⁻¹ ^ (4 * d + 2)) *
            (volume J * volume {x : GKEK.Phase d | x ∈ D ∧ β < (g j).1 x}) := by
          rw [hPre, hprod]
        _ = ENNReal.ofReal (ell⁻¹ ^ (4 * d + 2)) * volume J *
            volume {x : GKEK.Phase d | x ∈ D ∧ β < (g j).1 x} := by ring
        _ ≤ ENNReal.ofReal (ell⁻¹ ^ (4 * d + 2)) * volume J *
            ((ENNReal.ofReal c)⁻¹ *
              (ENNReal.ofReal (Cε / (k j).1) / ENNReal.ofReal (β ^ 2))) := by
          apply mul_le_mul_of_nonneg_left hTbound
          simp
    calc
      volume (Bad j) ≤
          ENNReal.ofReal (ell⁻¹ ^ (4 * d + 2)) * volume J *
            ((ENNReal.ofReal c)⁻¹ *
              (ENNReal.ofReal (Cε / (k j).1) / ENNReal.ofReal (β ^ 2))) := hbound
      _ = K * ENNReal.ofReal (Cε / (k j).1) := by
        dsimp [K]
        simp only [div_eq_mul_inv]
        ac_rfl
  have hBadTendsto : Tendsto (fun j => volume (Bad j)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRHS
      (fun _ => bot_le) hbadBound
  let target : ℝ≥0∞ := ENNReal.ofReal (δ₀ / 2) * volume (ncoPastCylinder (d := d))
  have htargetpos : 0 < target := by
    dsimp [target]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      (ne_of_gt ncoPastCylinderVolumePos)
  have hsmall : ∀ᶠ j in atTop, volume (Bad j) ≤ target := by
    filter_upwards [hBadTendsto.eventually (Iio_mem_nhds htargetpos)] with j hj
    exact hj.le
  filter_upwards [hsmall] with j hj
  have hPgeom := hgeometry
  have hBadSubP : Bad j ⊆ P := by intro w hw; exact ⟨hw.1, hw.2.1⟩
  have hBmeas : MeasurableSet (Bad j) := by
    have hphase : Measurable (fun w : ℝ × GKEK.Phase d => (Φ w).2) :=
      measurable_snd.comp hΦmeas
    have hbadval : Measurable (fun w : ℝ × GKEK.Phase d => (g j).1 (Φ w).2) :=
      (g j).continuous.measurable.comp hphase
    have hbadset : MeasurableSet {w : ℝ × GKEK.Phase d |
        β < (g j).1 (Φ w).2} := measurableSet_lt
      (measurable_const : Measurable (fun _ : ℝ × GKEK.Phase d => β)) hbadval
    have h := ncoPastCylinderMeasurable.inter
      ((hDmeas.preimage hphase).inter hbadset)
    change MeasurableSet (ncoPastCylinder ∩
      ((fun w : ℝ × GKEK.Phase d => (Φ w).2) ⁻¹' D ∩
        {w | β < (g j).1 (Φ w).2}))
    exact h
  have hBtop : volume (Bad j) ≠ ⊤ := ne_of_lt <| lt_of_le_of_lt
    (measure_mono (hBadSubP.trans hPsub)) ncoPastCylinderVolumeLtTop
  have hsum : volume (Bad j) + target ≤ volume P := by
    have htargettwice : target + target = ENNReal.ofReal δ₀ *
        volume (ncoPastCylinder (d := d)) := by
      dsimp [target]
      rw [← add_mul, ← ENNReal.ofReal_add (by linarith : 0 ≤ δ₀ / 2)
        (by linarith : 0 ≤ δ₀ / 2)]
      congr 1
      ring_nf
    calc
      volume (Bad j) + target = target + volume (Bad j) := add_comm _ _
      _ ≤ target + target := add_le_add_right hj target
      _ = ENNReal.ofReal δ₀ * volume (ncoPastCylinder (d := d)) := htargettwice
      _ ≤ volume P := hPgeom
  have hgoodSet : Good j = P \ Bad j := by
    ext w
    change (w ∈ ncoPastCylinder ∧ (Φ w).2 ∈ D ∧
        (g j).1 (Φ w).2 ≤ β) ↔
      (w ∈ ncoPastCylinder ∧ (Φ w).2 ∈ D) ∧
        ¬(w ∈ ncoPastCylinder ∧ (Φ w).2 ∈ D ∧ β < (g j).1 (Φ w).2)
    constructor
    · rintro ⟨hw, hD, hg⟩
      refine ⟨⟨hw, hD⟩, ?_⟩
      rintro ⟨_, _, hbad⟩
      exact (not_lt_of_ge hg) hbad
    · rintro ⟨⟨hw, hD⟩, hnot⟩
      refine ⟨hw, hD, ?_⟩
      by_contra h
      exact hnot ⟨hw, hD, lt_of_not_ge h⟩
  have hgoodMeasure : volume (Good j) = volume P - volume (Bad j) := by
    rw [hgoodSet]
    exact MeasureTheory.measure_sdiff hBadSubP hBmeas.nullMeasurableSet hBtop
  have htarget : target ≤ volume (Good j) := by
    rw [hgoodMeasure]
    exact ENNReal.le_sub_of_add_le_left hBtop (by simpa [add_comm] using hsum)
  change target ≤ volume (Good j)
  exact htarget

private def ncoPMomentumInjection {d : ℕ} :
    GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm :
      GKEK.Pos d × GKEK.Pos d →L[ℝ] GKEK.Phase d).comp
    (ContinuousLinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))

private theorem ncoPhaseMkAdd {d : ℕ} (q₁ q₂ p₁ p₂ : GKEK.Pos d) :
    GKEK.Phase.mk (q₁ + q₂) (p₁ + p₂) =
      GKEK.Phase.mk q₁ p₁ + GKEK.Phase.mk q₂ p₂ := by
  apply WithLp.ofLp_injective
  simp [GKEK.Phase.mk, WithLp.ofLp_add]

private theorem ncoPMomentumInjectionApply {d : ℕ} (p : GKEK.Pos d) :
    ncoPMomentumInjection p = GKEK.Phase.mk 0 p := by
  simp [ncoPMomentumInjection, GKEK.Phase.mk]

private theorem ncoPMomentumInjectionAdd {d : ℕ} (q p : GKEK.Pos d) :
    ncoPMomentumInjection p + GKEK.Phase.mk q 0 = GKEK.Phase.mk q p := by
  rw [ncoPMomentumInjectionApply, ← ncoPhaseMkAdd]
  simp

private def ncoPDirection {d : ℕ} (i : Fin d) : ℝ × GKEK.Phase d :=
  (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))

private theorem ncoAffineFDeriv {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : F → G) (L : E →L[ℝ] F) (a : F) (x v : E)
    (hf : DifferentiableAt ℝ f (L x + a)) :
    fderiv ℝ (fun y => f (L y + a)) x v = fderiv ℝ f (L x + a) (L v) := by
  have hA : HasFDerivAt (fun y : E => L y + a) L x :=
    (L.hasFDerivAt (x := x)).add_const a
  rw [show (fun y : E => f (L y + a)) = f ∘ (fun y => L y + a) by rfl,
    fderiv_comp x hf hA.differentiableAt, hA.fderiv]
  simp only [ContinuousLinearMap.comp_apply]

private theorem ncoPartialEqFDeriv {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (i : Fin d) (z : ℝ × GKEK.Phase d) :
    GKEK.spacetimeMomentumPartial ψ i z = fderiv ℝ ψ z (ncoPDirection i) := by
  let pL : GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) :=
    (0 : GKEK.Pos d →L[ℝ] ℝ).prod ncoPMomentumInjection
  let a : ℝ × GKEK.Phase d := (z.1, GKEK.Phase.mk z.2.q 0)
  have hmap (p : GKEK.Pos d) : pL p + a = (z.1, GKEK.Phase.mk z.2.q p) := by
    ext
    · simp [pL, a]
    · change ncoPMomentumInjection p + GKEK.Phase.mk z.2.q 0 = _
      exact ncoPMomentumInjectionAdd z.2.q p
  have hphase : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
    change WithLp.toLp 2 (WithLp.ofLp z.2) = z.2
    exact WithLp.toLp_ofLp 2 z.2
  have hpoint : pL z.2.p + a = z := by rw [hmap, hphase]
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  let slice : GKEK.Pos d → ℝ := fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)
  have hslice : (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) =
      fun p => ψ (pL p + a) := by
    funext p
    rw [hmap]
  have hcomp := ncoAffineFDeriv ψ pL a z.2.p (EuclideanSpace.single i 1)
    (by rw [hpoint]; exact hψd z)
  have hpartial : GKEK.spacetimeMomentumPartial ψ i z =
      fderiv ℝ slice z.2.p (EuclideanSpace.single i 1) := rfl
  calc
    GKEK.spacetimeMomentumPartial ψ i z =
        fderiv ℝ slice z.2.p (EuclideanSpace.single i 1) := hpartial
    _ = fderiv ℝ (fun p : GKEK.Pos d => ψ (pL p + a)) z.2.p
          (EuclideanSpace.single i 1) := by
      change fderiv ℝ (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p))
        z.2.p (EuclideanSpace.single i 1) = _
      rw [hslice]
    _ = fderiv ℝ ψ z (ncoPDirection i) := by
      rw [hcomp, hpoint]
      simp [pL, ncoPDirection, ncoPMomentumInjection, GKEK.Phase.mk]

private theorem ncoMomentumPartialContinuousCompact {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (i : Fin d) : Continuous (fun z => GKEK.spacetimeMomentumPartial φ i z) ∧
      HasCompactSupport (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
  have hcont : Continuous (fun z : ℝ × GKEK.Phase d =>
      fderiv ℝ φ z (ncoPDirection i)) :=
    (hφ.1.continuous_fderiv_apply (by norm_num)).comp
      (continuous_id.prodMk continuous_const)
  have hpartialCont : Continuous (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
    convert hcont using 1
    funext z
    exact ncoPartialEqFDeriv φ hφ.1 i z
  have hpartialCs : HasCompactSupport (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
    apply HasCompactSupport.of_support_subset_isCompact hφ.2
    intro z hz
    by_contra hzK
    have hzero : GKEK.spacetimeMomentumPartial φ i z = 0 := by
      rw [ncoPartialEqFDeriv φ hφ.1 i z]
      rw [fderiv_of_notMem_tsupport ℝ hzK]
      simp
    have hne : GKEK.spacetimeMomentumPartial φ i z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne hzero
  exact ⟨hpartialCont, hpartialCs⟩

private theorem ncoMomentumPartialTSupportSubset {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (i : Fin d) :
    tsupport (fun z => GKEK.spacetimeMomentumPartial φ i z) ⊆ tsupport φ := by
  have hfun : (fun z => GKEK.spacetimeMomentumPartial φ i z) =
      fun z => fderiv ℝ φ z (ncoPDirection i) := by
    funext z
    exact ncoPartialEqFDeriv φ hφ.1 i z
  rw [hfun]
  exact tsupport_fderiv_apply_subset ℝ (ncoPDirection i)

set_option linter.style.haveILetI false in
private theorem ncoLocallyMemLpMulCompactContinuous {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (u g : ℝ × GKEK.Phase d → ℝ)
    (hu : GKEK.LocallyMemLpOn volume U u) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hgU : tsupport g ⊆ U) :
    IntegrableOn (fun z => u z * g z) U volume := by
  let K := tsupport g
  have huK : MemLp u 2 (volume.restrict K) := hu K hgc hgU
  have hKfinite : volume K < ⊤ := hgc.measure_lt_top
  letI ncoFiniteMeasureSupport : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hKfinite⟩
  have hgLp : MemLp g ⊤ volume := hg.memLp_of_hasCompactSupport hgc
  have hgLpK : MemLp g 2 (volume.restrict K) :=
    (hgLp.restrict K).mono_exponent (by norm_num)
  have hproductK : IntegrableOn (fun z => u z * g z) K volume := by
    change Integrable (fun z => u z * g z) (volume.restrict K)
    exact huK.integrable_mul hgLpK
  have hsupport : Function.support (fun z => u z * g z) ⊆ K := by
    intro z hz
    by_contra hzK
    have hgzero : g z = 0 := image_eq_zero_of_notMem_tsupport hzK
    have hne : u z * g z ≠ 0 := by simpa [Function.mem_support] using hz
    exact hne (by simp [hgzero])
  have hproduct : Integrable (fun z => u z * g z) volume :=
    (integrableOn_iff_integrable_of_support_subset hsupport).mp hproductK
  exact hproduct.integrableOn

set_option linter.style.haveILetI false in
private theorem ncoTimeConstantLocallyMemLp {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (c : ℝ) :
    GKEK.LocallyMemLpOn volume U (fun _ => c) := by
  intro K hK hKU
  have hKfinite : volume K < ⊤ := hK.measure_lt_top
  letI ncoFiniteMeasureCompact : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hKfinite⟩
  exact memLp_const c

private theorem ncoMomentumShiftPartialZero {d : ℕ}
    (c : ℝ)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (i : Fin d) :
    ∫ z, c * GKEK.spacetimeMomentumPartial φ i z ∂volume = 0 := by
  have hparts := TauCeti.integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport
    (E := ℝ × GKEK.Phase d) (μ := (volume : Measure (ℝ × GKEK.Phase d)))
    (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := fun _ : ℝ × GKEK.Phase d => c) (g := φ)
    (fun _ _ => contDiff_const.contDiffAt)
    (hφ.1.of_le (by norm_num)) hφ.2 (ncoPDirection i)
  have hzero (z : ℝ × GKEK.Phase d) :
      fderiv ℝ (fun _ : ℝ × GKEK.Phase d => c) z (ncoPDirection i) = 0 := by
    simp
  calc
    (∫ z, c * GKEK.spacetimeMomentumPartial φ i z ∂volume) =
        ∫ z, c * fderiv ℝ φ z (ncoPDirection i) ∂volume := by
      apply integral_congr_ae
      filter_upwards with z
      rw [ncoPartialEqFDeriv φ hφ.1 i z]
    _ = -∫ z, fderiv ℝ (fun _ : ℝ × GKEK.Phase d => c) z
          (ncoPDirection i) * φ z ∂volume := by
        simpa using hparts
    _ = 0 := by simp

private theorem ncoMomentumShiftPartialZeroOn {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (c : ℝ)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (hφU : tsupport φ ⊆ U) (i : Fin d) :
    ∫ z in U, c * GKEK.spacetimeMomentumPartial φ i z ∂volume = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact ncoMomentumShiftPartialZero c φ hφ i
  · intro z hz
    have hzφ : z ∉ tsupport φ := fun h => hz (hφU h)
    have hpartial : GKEK.spacetimeMomentumPartial φ i z = 0 := by
      rw [ncoPartialEqFDeriv φ hφ.1 i z]
      rw [fderiv_of_notMem_tsupport ℝ hzφ]
      simp
    simp [hpartial]

private theorem ncoShiftWeakMomentumGradient {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (f : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn U f G)
    (c : ℝ) :
    GKEK.HasWeakMomentumGradientSpacetimeOn U
      (fun z => f z + c) G := by
  rcases hG with ⟨hU, hGmeas, hfLp, hGLp, htest⟩
  have hcLp : GKEK.LocallyMemLpOn volume U (fun _ => c) :=
    ncoTimeConstantLocallyMemLp U c
  have hfShiftLp : GKEK.LocallyMemLpOn volume U (fun z => f z + c) := by
    intro K hK hKU
    exact (hfLp K hK hKU).add (hcLp K hK hKU)
  refine ⟨hU, hGmeas, hfShiftLp, hGLp, ?_⟩
  intro φ hφ hφU i
  have hpartial := ncoMomentumPartialContinuousCompact φ hφ i
  have hpartialU :
      tsupport (fun z => GKEK.spacetimeMomentumPartial φ i z) ⊆ U :=
    (ncoMomentumPartialTSupportSubset φ hφ i).trans hφU
  have hfpartial : IntegrableOn
      (fun z => f z * GKEK.spacetimeMomentumPartial φ i z) U volume :=
    ncoLocallyMemLpMulCompactContinuous U f _ hfLp hpartial.1 hpartial.2 hpartialU
  have hcpartial : IntegrableOn
      (fun z => c * GKEK.spacetimeMomentumPartial φ i z) U volume :=
    ncoLocallyMemLpMulCompactContinuous U (fun _ => c) _ hcLp
      hpartial.1 hpartial.2 hpartialU
  have hzero := ncoMomentumShiftPartialZeroOn U c φ hφ hφU i
  have hfun : (fun z => (f z + c) * GKEK.spacetimeMomentumPartial φ i z) =
      fun z => f z * GKEK.spacetimeMomentumPartial φ i z +
        c * GKEK.spacetimeMomentumPartial φ i z := by
    funext z
    ring
  calc
    ∫ z in U, (f z + c) * GKEK.spacetimeMomentumPartial φ i z ∂volume =
        (∫ z in U, f z * GKEK.spacetimeMomentumPartial φ i z ∂volume) +
          ∫ z in U, c * GKEK.spacetimeMomentumPartial φ i z ∂volume := by
      rw [hfun]
      exact integral_add hfpartial hcpartial
    _ = -∫ z in U, G z i * φ z ∂volume := by
      rw [htest φ hφ hφU i, hzero]
      simp

private theorem ncoScaleWeakMomentumGradient {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (f : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn U f G) (a : ℝ) :
    GKEK.HasWeakMomentumGradientSpacetimeOn U
      (fun z => a * f z) (fun z => a • G z) := by
  rcases hG with ⟨hU, hGmeas, hfLp, hGLp, htest⟩
  have hfScaleLp : GKEK.LocallyMemLpOn volume U (fun z => a * f z) := by
    intro K hK hKU
    simpa [smul_eq_mul] using (hfLp K hK hKU).const_mul a
  have hGScaleLp : GKEK.LocallyMemLpOn volume U (fun z => a • G z) := by
    intro K hK hKU
    exact (hGLp K hK hKU).const_smul a
  refine ⟨hU, hGmeas.const_smul a, hfScaleLp, hGScaleLp, ?_⟩
  intro φ hφ hφU i
  have hleftFun : (fun z => (a * f z) * GKEK.spacetimeMomentumPartial φ i z) =
      fun z => a • (f z * GKEK.spacetimeMomentumPartial φ i z) := by
    funext z
    simp [smul_eq_mul, mul_assoc]
  have hrightFun : (fun z => (a • G z) i * φ z) = fun z => a • (G z i * φ z) := by
    funext z
    simp [smul_eq_mul, mul_assoc]
  calc
    ∫ z in U, (a * f z) * GKEK.spacetimeMomentumPartial φ i z ∂volume =
        a • ∫ z in U, f z * GKEK.spacetimeMomentumPartial φ i z ∂volume := by
      rw [hleftFun, integral_smul]
    _ = -∫ z in U, (a • G z) i * φ z ∂volume := by
      rw [htest φ hφ hφU i, hrightFun, integral_smul]
      simp

set_option linter.style.haveILetI false in
private theorem ncoNormalizeWeakSubsolution {d : ℕ} (lam Λ β den : ℝ)
    (hden : 0 < den)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B₁ B₂ : ℝ × GKEK.Phase d → GKEK.Pos d)
    (f : ℝ × GKEK.Phase d → ℝ)
    (hB : ∀ z ∈ GKEK.kineticOpenCylinder 2 (by norm_num) (0, (0 : GKEK.Phase d)),
      B₁ z = B₂ z)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B₂ (fun _ => 0))
    {G : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hweak : GKEK.WeakSubsolutionWithGradient
      (GKEK.kineticOpenCylinder 2 (by norm_num) (0, (0 : GKEK.Phase d)))
      A B₁ (fun _ => 0) f G)
    (hfBound : GKEK.EssentiallyBoundedOn volume
      (GKEK.kineticCylinder 2 (by norm_num) (0, (0 : GKEK.Phase d))) f)
    (hGfull : MemLp G
      (2 : ℝ≥0∞) (volume.restrict
        (GKEK.kineticCylinder 2 (by norm_num) (0, (0 : GKEK.Phase d))))) :
    GKEK.IsWeakSubsolution (GKEK.kineticOpenCylinder 1 (by norm_num) (0, (0 : GKEK.Phase d)))
        A B₂ (fun _ => 0) (fun z => (den⁻¹) * (f z - β)) ∧
      GKEK.IsKineticCylinderH 1 (by norm_num) (0, (0 : GKEK.Phase d))
        (fun z => (den⁻¹) * (f z - β)) := by
  classical
  let Q2 : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder 2 (by norm_num) (0, (0 : GKEK.Phase d))
  let Q1 : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder 1 (by norm_num) (0, (0 : GKEK.Phase d))
  let U2 : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder 2 (by norm_num) (0, (0 : GKEK.Phase d))
  let U1 : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder 1 (by norm_num) (0, (0 : GKEK.Phase d))
  let Gnorm : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => (den⁻¹) • G z
  let fShift : ℝ × GKEK.Phase d → ℝ := fun z => f z - β
  have hU2meas : MeasurableSet U2 := (ncoOpenCylinderIsOpen 2 (by norm_num)).measurableSet
  have hweak0 : GKEK.IsWeakSubsolution U2 A B₂ (fun _ => 0) f :=
    ncoWeakSubsolutionDriftCongr hU2meas hB ⟨G, hweak⟩
  have hpair : ∀ G, GKEK.WeakSubsolutionWithGradient U2 A B₂ (fun _ => 0) f G →
      ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ U2 →
        IntegrableOn (fun z => f z * GKEK.kineticTransport φ z) U2 volume ∧
          IntegrableOn (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) U2 volume ∧
            IntegrableOn (fun z => (inner ℝ (B₂ z) (G z) + 0) * φ z) U2 volume := by
    intro G hG φ hφ hφU
    exact ncoSubsolutionPairingsIntegrable lam Λ A B₂ (fun _ => 0) f hcoef hG φ hφ hφU
  have hzeroLoc : LocallyIntegrableOn (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) U2 volume :=
    locallyIntegrableOn_zero
  have hop1 := GKEK.Internal.Regularity.fluxOperations U2 A B₂ (fun _ => 0) f hweak0
    hpair (fun _ => -β) (by fun_prop) 1 (by norm_num) (fun _ => 0) hzeroLoc
    (Filter.Eventually.of_forall fun _ => le_rfl)
  have hshift : GKEK.IsWeakSubsolution U2 A B₂ (fun _ => 0) fShift := by
    simpa [fShift, sub_eq_add_neg, deriv_const] using hop1.1
  have hpairShift : ∀ G, GKEK.WeakSubsolutionWithGradient U2 A B₂ (fun _ => 0) fShift G →
      ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ U2 →
        IntegrableOn (fun z => fShift z * GKEK.kineticTransport φ z) U2 volume ∧
          IntegrableOn (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) U2 volume ∧
            IntegrableOn (fun z => (inner ℝ (B₂ z) (G z) + 0) * φ z) U2 volume := by
    intro G hG φ hφ hφU
    exact ncoSubsolutionPairingsIntegrable lam Λ A B₂ (fun _ => 0) fShift hcoef hG φ hφ hφU
  have hop2 := GKEK.Internal.Regularity.fluxOperations U2 A B₂ (fun _ => 0) fShift hshift
    hpairShift (fun _ => 0) (by fun_prop) (den⁻¹) (by positivity)
    (fun _ => 0) hzeroLoc (Filter.Eventually.of_forall fun _ => le_rfl)
  have hnormU2 : GKEK.IsWeakSubsolution U2 A B₂ (fun _ => 0)
      (fun z => (den⁻¹) * (f z - β)) := by
    simpa [fShift, smul_eq_mul] using hop2.2.1
  have hnormU1 : GKEK.IsWeakSubsolution U1 A B₂ (fun _ => 0)
      (fun z => (den⁻¹) * (f z - β)) :=
    ncoWeakSubsolutionRestrict (ncoOpenOneSubsetOpenTwo (d := d))
      (ncoOpenCylinderIsOpen 1 (by norm_num)) hnormU2
  have hgradShift : GKEK.HasWeakMomentumGradientSpacetimeOn U2 fShift G := by
    simpa [fShift, sub_eq_add_neg] using ncoShiftWeakMomentumGradient U2 f G hweak.1 (-β)
  have hgradNormU2 : GKEK.HasWeakMomentumGradientSpacetimeOn U2
      (fun z => (den⁻¹) * (f z - β)) Gnorm := by
    simpa [Gnorm, fShift, smul_eq_mul] using
      ncoScaleWeakMomentumGradient U2 fShift G hgradShift (den⁻¹)
  have hgradNormU1 := ncoWeakGradientRestrict (ncoOpenOneSubsetOpenTwo (d := d))
    (ncoOpenCylinderIsOpen 1 (by norm_num)) hgradNormU2
  have hQ1Q2 : Q1 ⊆ Q2 := ncoCylinderRadiusMono (by norm_num) (by norm_num)
  have hQ1finite : volume Q1 < ⊤ := lt_of_le_of_lt (measure_mono hQ1Q2)
    (by simpa [Q2] using ncoCylinderTwoFiniteMeasure (d := d))
  letI ncoFiniteQ2 : IsFiniteMeasure (volume.restrict Q2) := ⟨by
    simpa [Q2] using ncoCylinderTwoFiniteMeasure (d := d)⟩
  letI ncoFiniteQ1 : IsFiniteMeasure (volume.restrict Q1) := ⟨by simpa using hQ1finite⟩
  have hf2 : MemLp f (2 : ℝ≥0∞) (volume.restrict Q2) :=
    hfBound.mono_exponent (by norm_num)
  have hf2Q1 : MemLp f (2 : ℝ≥0∞) (volume.restrict Q1) :=
    hf2.mono_measure (Measure.restrict_mono_set volume hQ1Q2)
  have hGQ1 : MemLp G (2 : ℝ≥0∞) (volume.restrict Q1) :=
    hGfull.mono_measure (Measure.restrict_mono_set volume hQ1Q2)
  have hG2Q1 : MemLp Gnorm (2 : ℝ≥0∞) (volume.restrict Q1) := by
    exact hGQ1.const_smul (den⁻¹)
  have hconst : MemLp (fun _ : ℝ × GKEK.Phase d => (β : ℝ))
      (2 : ℝ≥0∞) (volume.restrict Q1) := memLp_const β
  have hnormMem : MemLp (fun z => (den⁻¹) * (f z - β))
      (2 : ℝ≥0∞) (volume.restrict Q1) := by
    have hsub' := hf2Q1.sub hconst
    convert hsub'.const_smul (den⁻¹) using 1
  exact ⟨hnormU1, ⟨Gnorm, hnormMem, hG2Q1, hgradNormU1⟩⟩

private theorem ncoFixedMeasureToPointwise {d : ℕ} (hd : 0 < d)
    (lam Λ δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
        (B : ℝ × GKEK.Phase d → GKEK.Pos d)
        (h : ℝ × GKEK.Phase d → ℝ),
        GKEK.Internal.Regularity.CoefficientClass lam Λ A B (fun _ => 0) →
        GKEK.IsWeakSubsolution
          (GKEK.kineticOpenCylinder 1 (by norm_num) (0, (0 : GKEK.Phase d)))
          A B (fun _ => 0) h →
        GKEK.IsKineticCylinderH 1 (by norm_num) (0, (0 : GKEK.Phase d)) h →
        (∀ᵐ w ∂volume.restrict
          (GKEK.kineticCylinder (1 / 2) (by norm_num) (0, (0 : GKEK.Phase d))),
          h w ≤ 1) →
        ENNReal.ofReal δ * volume
          (GKEK.kineticCylinder (1 / 20) (by norm_num)
            (-2 * (1 / 20 : ℝ) ^ 2, (0 : GKEK.Phase d))) ≤
          volume ({w | h w ≤ 0} ∩
            GKEK.kineticCylinder (1 / 20) (by norm_num)
              (-2 * (1 / 20 : ℝ) ^ 2, (0 : GKEK.Phase d))) →
        ∀ᵐ w ∂volume.restrict
          (GKEK.kineticCylinder (1 / 40) (by norm_num) (0, (0 : GKEK.Phase d))),
          h w ≤ 1 - θ := by
  classical
  obtain ⟨C, hC, hδfamily⟩ :=
    GKEK.Internal.Regularity.measureToPointwiseTheorem (d := d) hd lam Λ
  obtain ⟨θ, hθ, hθ1, _, ⟨_, hzero⟩⟩ := hδfamily δ hδ hδ1
  exact ⟨θ, hθ, hθ1, hzero⟩

private theorem ncoKineticPullbackQuasiMeasurePreserving {d : ℕ} (ρ : ℝ)
    (hρ : 0 < ρ) (z₀ : ℝ × GKEK.Phase d) :
    QuasiMeasurePreserving
      (fun z => GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z)) volume volume := by
  have hΦ : Measurable (fun z : ℝ × GKEK.Phase d =>
      GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z)) := by
    fun_prop [GKEK.kolmogorovMul, GKEK.kineticDilation,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  refine ⟨hΦ.aemeasurable, ?_⟩
  rw [GKEK.Internal.Regularity.pullbackMapVolume ρ hρ z₀]
  exact Measure.smul_absolutelyContinuous

private def ncoPhysicalForward {d : ℕ} (ell : ℝ) (hell : 0 < ell)
    (z : GKEK.Phase d) (w : ℝ × GKEK.Phase d) : ℝ × GKEK.Phase d :=
  GKEK.kolmogorovMul (0, GKEK.Phase.mk (-z.q) z.p)
    (GKEK.kineticDilation ell hell w)

private noncomputable def ncoPhysicalInverse {d : ℕ} (ell : ℝ) (hell : 0 < ell)
    (z : GKEK.Phase d) (x : ℝ × GKEK.Phase d) : ℝ × GKEK.Phase d :=
  GKEK.kolmogorovMul
    (GKEK.kineticDilation ell⁻¹ (inv_pos.mpr hell)
      (GKEK.kolmogorovInv (0, GKEK.Phase.mk (-z.q) z.p)))
    (GKEK.kineticDilation ell⁻¹ (inv_pos.mpr hell) x)

private theorem ncoPhysicalForwardQMP {d : ℕ} (ell : ℝ) (hell : 0 < ell)
    (z : GKEK.Phase d) :
    QuasiMeasurePreserving (ncoPhysicalForward ell hell z) volume volume := by
  exact ncoKineticPullbackQuasiMeasurePreserving ell hell
    (0, GKEK.Phase.mk (-z.q) z.p)

private theorem ncoPhysicalInverseQMP {d : ℕ} (ell : ℝ) (hell : 0 < ell)
    (z : GKEK.Phase d) :
    QuasiMeasurePreserving (ncoPhysicalInverse ell hell z) volume volume := by
  exact ncoKineticPullbackQuasiMeasurePreserving ell⁻¹ (inv_pos.mpr hell)
    (GKEK.kineticDilation ell⁻¹ (inv_pos.mpr hell)
      (GKEK.kolmogorovInv (0, GKEK.Phase.mk (-z.q) z.p)))

set_option linter.flexible false in
private theorem ncoPhysicalForwardInverse {d : ℕ} (ell : ℝ) (hell : 0 < ell)
    (z : GKEK.Phase d) (x : ℝ × GKEK.Phase d) :
    ncoPhysicalForward ell hell z (ncoPhysicalInverse ell hell z x) = x := by
  apply Prod.ext
  · simp [ncoPhysicalForward, ncoPhysicalInverse, GKEK.kolmogorovMul,
      GKEK.kolmogorovInv, GKEK.kineticDilation]
    field_simp [ne_of_gt hell]
  · calc
      (ncoPhysicalForward ell hell z (ncoPhysicalInverse ell hell z x)).2 =
          GKEK.Phase.mk x.2.q x.2.p := by
        apply WithLp.ofLp_injective
        simp [ncoPhysicalForward, ncoPhysicalInverse, GKEK.kolmogorovMul,
          GKEK.kolmogorovInv, GKEK.kineticDilation,
          GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
        have htime : ell ^ 2 * ((ell ^ 2)⁻¹ * x.1) = x.1 := by
          field_simp [ne_of_gt hell]
        have hcross : ell ^ 3 * ((ell ^ 2)⁻¹ * x.1 * ell⁻¹) = x.1 := by
          field_simp [ne_of_gt hell]
        have h1 : ell * ell⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hell)
        have h3 : ell ^ 3 * (ell ^ 3)⁻¹ = 1 :=
          mul_inv_cancel₀ (pow_ne_zero 3 (ne_of_gt hell))
        simp [smul_smul, htime, hcross, h1, h3]
        abel
      _ = x.2 := by
        change WithLp.toLp 2 (WithLp.fst x.2, WithLp.snd x.2) = x.2
        exact WithLp.toLp_ofLp (p := 2) x.2

private theorem ncoPhysicalForwardReflect {d : ℕ} (ell : ℝ) (hell : 0 < ell)
    (z : GKEK.Phase d) (w : ℝ × GKEK.Phase d) :
    GKEK.Phase.mk (-(ncoPhysicalForward ell hell z w).2.q)
        (ncoPhysicalForward ell hell z w).2.p =
      GKEK.Phase.mk (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q)
        (z.p + ell • w.2.p) := by
  apply WithLp.ofLp_injective
  simp [ncoPhysicalForward, GKEK.kolmogorovMul, GKEK.kineticDilation,
    GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  module

private theorem ncoPhysicalInverseCoordinates {d : ℕ} (ell : ℝ) (hell : 0 < ell)
    (z : GKEK.Phase d) (x : ℝ × GKEK.Phase d) :
    ncoPhysicalInverse ell hell z x =
      ((ell ^ 2)⁻¹ * x.1,
        GKEK.Phase.mk ((ell ^ 3)⁻¹ • (x.2.q + z.q - x.1 • z.p))
          (ell⁻¹ • (x.2.p - z.p))) := by
  apply Prod.ext
  · simp [ncoPhysicalInverse, GKEK.kolmogorovMul, GKEK.kolmogorovInv,
      GKEK.kineticDilation]
  · apply WithLp.ofLp_injective
    simp [ncoPhysicalInverse, GKEK.kolmogorovMul, GKEK.kolmogorovInv,
      GKEK.kineticDilation, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
      smul_smul]
    constructor <;> module

private theorem ncoPhysicalInverseCylinder {d : ℕ} (ell : ℝ) (hell : 0 < ell)
    (z : GKEK.Phase d) (x : ℝ × GKEK.Phase d)
    (hx : x ∈ GKEK.kineticCylinder (ell / 40) (by positivity)
      (0, GKEK.Phase.mk (-z.q) z.p)) :
    ncoPhysicalInverse ell hell z x ∈
      GKEK.kineticCylinder (1 / 40) (by norm_num) (0, (0 : GKEK.Phase d)) := by
  have hcoords := ncoPhysicalInverseCoordinates ell hell z x
  have hx' : -(ell / 40) ^ 2 < x.1 ∧ x.1 ≤ 0 ∧
      ‖x.2.q + z.q - x.1 • z.p‖ < (ell / 40) ^ 3 ∧
      ‖x.2.p - z.p‖ < ell / 40 := by
    simpa [GKEK.kineticCylinder, GKEK.Phase.mk, GKEK.Phase.q,
      GKEK.Phase.p] using hx
  have hell2 : 0 < ell ^ 2 := sq_pos_of_pos hell
  have hell3 : 0 < ell ^ 3 := pow_pos hell 3
  have htimeDiv : (ell ^ 2)⁻¹ * x.1 = x.1 / ell ^ 2 := by
    rw [div_eq_mul_inv, mul_comm]
  have htimeLower : -(1 / 40 : ℝ) ^ 2 < (ell ^ 2)⁻¹ * x.1 := by
    rw [htimeDiv]
    apply (lt_div_iff₀ hell2).2
    have hscale : (ell / 40) ^ 2 = ell ^ 2 * (1 / 40 : ℝ) ^ 2 := by ring
    nlinarith [hx'.1, hscale]
  have htimeTop : (ell ^ 2)⁻¹ * x.1 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (sq_nonneg ell)) hx'.2.1
  have hqNorm : ‖(ell ^ 3)⁻¹ • (x.2.q + z.q - x.1 • z.p)‖ < (1 / 40 : ℝ) ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hell3)]
    have hscale : (ell / 40) ^ 3 = ell ^ 3 * (1 / 40 : ℝ) ^ 3 := by ring
    rw [hscale] at hx'
    calc
      (ell ^ 3)⁻¹ * ‖x.2.q + z.q - x.1 • z.p‖ <
          (ell ^ 3)⁻¹ * (ell ^ 3 * (1 / 40 : ℝ) ^ 3) :=
        mul_lt_mul_of_pos_left hx'.2.2.1 (inv_pos.mpr hell3)
      _ = (1 / 40 : ℝ) ^ 3 := by field_simp [ne_of_gt hell3]
  have hpNorm : ‖ell⁻¹ • (x.2.p - z.p)‖ < 1 / 40 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hell)]
    have hscale : ell / 40 = ell * (1 / 40 : ℝ) := by ring
    rw [hscale] at hx'
    calc
      ell⁻¹ * ‖x.2.p - z.p‖ < ell⁻¹ * (ell * (1 / 40 : ℝ)) :=
        mul_lt_mul_of_pos_left hx'.2.2.2 (inv_pos.mpr hell)
      _ = 1 / 40 := by field_simp [ne_of_gt hell]
  have hmem : -(1 / 40 : ℝ) ^ 2 < (ell ^ 2)⁻¹ * x.1 ∧
      (ell ^ 2)⁻¹ * x.1 ≤ 0 ∧
      ‖(ell ^ 3)⁻¹ • (x.2.q + z.q - x.1 • z.p)‖ < (1 / 40 : ℝ) ^ 3 ∧
      ‖ell⁻¹ • (x.2.p - z.p)‖ < 1 / 40 :=
    ⟨htimeLower, htimeTop, hqNorm, hpNorm⟩
  rw [hcoords]
  simpa [GKEK.kineticCylinder, GKEK.Phase.mk, GKEK.Phase.q,
    GKEK.Phase.p] using hmem


/-- Zero-maximum part of the finite-penalty contraction estimate (the note contraction step in the
proof of Lemma (ca:lem:kinetic-regularity) ): an upper bound on a larger cylinder restricts to the
smaller one. -/
theorem kineticRegularityNoteContractionZeroMaximumTransfer {d : ℕ}
    {E F : Set (ℝ × GKEK.Phase d)} (hFE : F ⊆ E)
    (f : {r : ℝ // 0 < r} → ℝ × GKEK.Phase d → ℝ)
    (e : {r : ℝ // 0 < r} → ℝ) (M : ℝ)
    (hupper : ∀ᶠ j : {r : ℝ // 0 < r} in atTop,
      ∀ᵐ w ∂volume.restrict E, f j w ≤ M + e j)
    (hMzero : M = 0) :
    ∀ᶠ j : {r : ℝ // 0 < r} in atTop,
      ∀ᵐ w ∂volume.restrict F, f j w ≤ e j := by
  filter_upwards [hupper] with j hj
  exact ae_restrict_of_ae_restrict_of_subset hFE (by
    filter_upwards [hj] with w hw
    simpa [hMzero] using hw)


set_option linter.unusedVariables false in
set_option linter.style.longLine false in
/-- The finite-penalty contraction and scale iteration from the note contraction step in the proof
of Lemma (ca:lem:kinetic-regularity). -/
theorem kineticRegularityNoteContraction {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q) (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (A B : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D}) (hAB : Disjoint A.1 B.1) (D : Set (GKEK.Phase d)) (hD : D = A.1 ∨ D = B.1) (z : GKEK.Phase d) (hz : z ∈ frontier D) (Bz Cε : ℝ) (hBz : 0 ≤ Bz) (hCε : 0 ≤ Cε) (ell₀ : ℝ) (hell₀ : 0 < ell₀) (hell₀le : ell₀ ≤ 1) (k : {r : ℝ // 0 < r} → {r : ℝ // 0 < r}) (hkinf : Tendsto (fun j => (k j).1) atTop atTop) (g : ℝ → {r : ℝ // 0 < r} → C(GKEK.Phase d, ℝ)) (hgrange : ∀ ell j x, 0 < ell → ell < ell₀ → 0 ≤ (g ell j).1 x ∧ (g ell j).1 x ≤ 1) (henergy : ∀ ell j, 0 < ell → ell < ell₀ → ∫ x in D, ((g ell j).1 x) ^ 2 ∂GKEK.gibbs U ε ≤ Cε / (k j).1) (fScaled : ℝ → {r : ℝ // 0 < r} → ℝ × GKEK.Phase d → ℝ) (hscale : ∀ ell j w, 0 < ell → ell < ell₀ → fScaled ell j w = (g ell j).1 (GKEK.Phase.mk (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q) (z.p + ell • w.2.p))) (Bscaled : ℝ → ℝ × GKEK.Phase d → GKEK.Pos d) (hBscaled : ∀ ell w, 0 < ell → ell < ell₀ → Bscaled ell w = -ell • (gradient U (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q) + γ • (z.p + ell • w.2.p))) (hBbound : ∀ ell, 0 < ell → ell < ell₀ → ∀ᵐ w ∂volume.restrict (GKEK.kineticCylinder 4 (by norm_num) (0, (0 : GKEK.Phase d))), ‖Bscaled ell w‖ ≤ ell * Bz) (hsub : ∀ ell j, 0 < ell → ell < ell₀ → GKEK.IsKineticCylinderUpperBoundSubsolution 2 (by norm_num) (0, (0 : GKEK.Phase d)) γ ε (Bscaled ell) (fScaled ell j)) (δ₀ : ℝ) (hδ₀ : 0 < δ₀ ∧ δ₀ < 1) (hgeometry : ∀ ell, 0 < ell → ell < ell₀ → let rstar : ℝ := 1/20; let E : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder rstar (by norm_num) (-2 * rstar ^ 2, (0 : GKEK.Phase d)); ENNReal.ofReal δ₀ * volume E ≤ volume {w ∈ E | GKEK.Phase.mk (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q) (z.p + ell • w.2.p) ∈ D}) (fLimit : ℝ → ℝ × GKEK.Phase d → ℝ) (uLimit : GKEK.Phase d → ℝ) (hLimitRep : ∀ ell w, 0 < ell → ell < ell₀ → fLimit ell w = uLimit (GKEK.Phase.mk (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q) (z.p + ell • w.2.p))) (hLimitMem : ∀ ell, 0 < ell → ell < ell₀ → MemLp (fLimit ell) (2 : ℝ≥0∞) (volume.restrict (GKEK.kineticCylinder 2 (by norm_num) (0, (0 : GKEK.Phase d))))) (hstrong : ∀ ell, 0 < ell → ell < ell₀ → Tendsto (fun j : {r : ℝ // 0 < r} => GKEK.Internal.Cauchy.localLpNorm (fScaled ell j - fLimit ell) 2 (GKEK.kineticCylinder 2 (by norm_num) (0, (0 : GKEK.Phase d)))) atTop (𝓝 0)) (M : ℝ → ℝ) (hMrange : ∀ ell, 0 < ell → ell < ell₀ → ∀ᵐ w ∂volume.restrict (GKEK.kineticCylinder 2 (by norm_num) (0, (0 : GKEK.Phase d))), 0 ≤ fLimit ell w ∧ fLimit ell w ≤ 1) (hMupper : ∀ ell, 0 < ell → ell < ell₀ → ∀ᵐ w ∂volume.restrict (GKEK.kineticCylinder 2 (by norm_num) (0, (0 : GKEK.Phase d))), fLimit ell w ≤ M ell) (hMleast : ∀ ell, 0 < ell → ell < ell₀ → ∀ C : ℝ, (∀ᵐ w ∂volume.restrict (GKEK.kineticCylinder 2 (by norm_num) (0, (0 : GKEK.Phase d))), fLimit ell w ≤ C) → M ell ≤ C) (e : ℝ → {r : ℝ // 0 < r} → ℝ) (heNonneg : ∀ ell j, 0 < ell → ell < ell₀ → 0 ≤ e ell j) (he : ∀ ell, 0 < ell → ell < ell₀ → Tendsto (e ell) atTop (𝓝 0)) (hupper : ∀ ell j, 0 < ell → ell < ell₀ → ∀ᵐ w ∂volume.restrict (GKEK.kineticCylinder (1/2) (by norm_num) (0, (0 : GKEK.Phase d))), fScaled ell j w ≤ M ell + e ell j)  : ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ < 1 ∧ ∀ (ell : ℝ) (hell : 0 < ell), ell < ell₀ → (∀ β : ℝ, 0 < β → β < M ell → ∀ᶠ j in atTop, ∀ᵐ w ∂volume.restrict (GKEK.kineticCylinder (1/40) (by norm_num) (0, (0 : GKEK.Phase d))), fScaled ell j w ≤ (1 - θ₀) * (M ell + e ell j) + θ₀ * β) ∧ (M ell = 0 → ∀ᶠ j in atTop, ∀ᵐ w ∂volume.restrict (GKEK.kineticCylinder (1/40) (by norm_num) (0, (0 : GKEK.Phase d))), fScaled ell j w ≤ e ell j) ∧ (let rstar : ℝ := 1/20; ∀ᵐ w ∂volume.restrict (GKEK.kineticCylinder (ell/40) (by exact div_pos hell (by norm_num)) (0, GKEK.Phase.mk (-z.q) z.p)), uLimit (GKEK.Phase.mk (-w.2.q) w.2.p) ≤ (1 - θ₀) * M ell) ∧ (let rstar : ℝ := 1/20; let E : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder rstar (by norm_num) (-2 * rstar ^ 2, (0 : GKEK.Phase d)); ∀ β : ℝ, 0 < β → β < M ell → ∀ᶠ j in atTop, ENNReal.ofReal (δ₀ / 2) * volume E ≤ volume {w ∈ E | (M ell + e ell j - fScaled ell j w) / (M ell + e ell j - β) ≥ 1}) ∧ M ((1/20 / 8) * ell) ≤ (1 - θ₀) * M ell := by
  classical
  have hdpos : 0 < d := by omega
  obtain ⟨θ₀, hθ₀, hθ₀1, hdrop⟩ :=
    ncoFixedMeasureToPointwise (d := d) hdpos (γ * ε) (max (γ * ε) Bz)
      (δ₀ / 2) (by exact div_pos hδ₀.1 (by norm_num)) (by linarith [hδ₀.2])
  refine ⟨θ₀, hθ₀, hθ₀1, ?_⟩
  intro ell hell hEll
  have hell1 : ell ≤ 1 := le_trans hEll.le hell₀le
  have hAcompact : IsCompact A.1 := by
    obtain ⟨Ω, hΩ, hAeq⟩ := A.2
    rw [hAeq]
    exact hΩ.1.isCompact_closure
  have hBcompact : IsCompact B.1 := by
    obtain ⟨Ω, hΩ, hBeq⟩ := B.2
    rw [hBeq]
    exact hΩ.1.isCompact_closure
  have hDcompact : IsCompact D := by
    rcases hD with hDA | hDB
    · simpa [hDA] using hAcompact
    · simpa [hDB] using hBcompact
  have hDmeas : MeasurableSet D := hDcompact.measurableSet
  have hDvol : volume D < ⊤ := hDcompact.measure_lt_top
  have hfiniteClause : ∀ beta : ℝ, 0 < beta → beta < M ell →
      ∀ᶠ j in atTop, ∀ᵐ w ∂volume.restrict
        (GKEK.kineticCylinder (1 / 40) (by norm_num) (0, (0 : GKEK.Phase d))),
        fScaled ell j w ≤ (1 - θ₀) * (M ell + e ell j) + θ₀ * beta := by
    intro beta hbeta hbetaM
    let Q4 : Set (ℝ × GKEK.Phase d) :=
      GKEK.kineticCylinder 4 (by norm_num) (0, (0 : GKEK.Phase d))
    let U2 : Set (ℝ × GKEK.Phase d) :=
      GKEK.kineticOpenCylinder 2 (by norm_num) (0, (0 : GKEK.Phase d))
    let Acoef : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d :=
      fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d)
    let Bext : ℝ × GKEK.Phase d → GKEK.Pos d :=
      ncoDriftExtension Q4 (Bscaled ell)
    let hnorm : {r : ℝ // 0 < r} → ℝ × GKEK.Phase d → ℝ := fun j w =>
      (M ell + e ell j - beta)⁻¹ * (fScaled ell j w - beta)
    have hden : ∀ j : {r : ℝ // 0 < r}, 0 < M ell + e ell j - beta := by
      intro j
      have he := heNonneg ell j hell hEll
      linarith [hbetaM]
    have hU2Q4 : U2 ⊆ Q4 := by
      intro w hw
      have hw' : -(2 : ℝ) ^ 2 < w.1 ∧ w.1 < 0 ∧
          ‖w.2.q‖ < (2 : ℝ) ^ 3 ∧ ‖w.2.p‖ < 2 := by
        simpa [U2, GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p] using hw
      rcases hw' with ⟨ht, htop, hq, hp⟩
      have htime : -(4 : ℝ) ^ 2 < w.1 := by norm_num at ht ⊢; linarith
      have hq' : ‖w.2.q‖ < (4 : ℝ) ^ 3 := lt_of_lt_of_le hq (by norm_num)
      have hp' : ‖w.2.p‖ < 4 := lt_of_lt_of_le hp (by norm_num)
      simpa [Q4, GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p] using
        (show -(4 : ℝ) ^ 2 < w.1 ∧ w.1 ≤ 0 ∧
          ‖w.2.q‖ < (4 : ℝ) ^ 3 ∧ ‖w.2.p‖ < 4 from ⟨htime, htop.le, hq', hp'⟩)
    have hU2meas : MeasurableSet U2 := by
      dsimp [U2]
      exact (ncoOpenCylinderIsOpen 2 (by norm_num)).measurableSet
    have hgrad : Measurable (gradient U) := by
      change Measurable (fun q => (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm
        (fderiv ℝ U q))
      exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.continuous.measurable.comp
        (measurable_fderiv ℝ U)
    have hOf : Measurable (fun w : ℝ × GKEK.Phase d => WithLp.ofLp w.2) :=
      (WithLp.measurable_ofLp 2 (GKEK.Pos d × GKEK.Pos d)).comp measurable_snd
    have hwq : Measurable (fun w : ℝ × GKEK.Phase d => w.2.q) := by
      change Measurable (fun w : ℝ × GKEK.Phase d => WithLp.fst w.2)
      exact measurable_fst.comp hOf
    have hwp : Measurable (fun w : ℝ × GKEK.Phase d => w.2.p) := by
      change Measurable (fun w : ℝ × GKEK.Phase d => WithLp.snd w.2)
      exact measurable_snd.comp hOf
    have hqcoef : Measurable (fun w : ℝ × GKEK.Phase d => ell ^ 2 * w.1) :=
      measurable_const.mul measurable_fst
    have hqterm : Measurable (fun w : ℝ × GKEK.Phase d =>
        (ell ^ 2 * w.1) • z.p) := hqcoef.smul measurable_const
    have hqterm₂ : Measurable (fun w : ℝ × GKEK.Phase d => ell ^ 3 • w.2.q) :=
      (measurable_const : Measurable (fun _ : ℝ × GKEK.Phase d => ell ^ 3)).smul hwq
    have hq : Measurable (fun w : ℝ × GKEK.Phase d =>
        z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q) :=
      (measurable_const.sub hqterm).sub hqterm₂
    have hp : Measurable (fun w : ℝ × GKEK.Phase d => z.p + ell • w.2.p) :=
      measurable_const.add
        ((measurable_const : Measurable (fun _ : ℝ × GKEK.Phase d => ell)).smul hwp)
    have hBformula : Measurable (fun w : ℝ × GKEK.Phase d =>
        -ell • (gradient U (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q) +
          γ • (z.p + ell • w.2.p))) := by
      exact (measurable_const : Measurable (fun _ : ℝ × GKEK.Phase d => -ell)).smul
        ((hgrad.comp hq).add
          ((measurable_const : Measurable (fun _ : ℝ × GKEK.Phase d => γ)).smul hp))
    have hBmeas : Measurable (Bscaled ell) := by
      have heq : Bscaled ell = fun w =>
          -ell • (gradient U (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q) +
            γ • (z.p + ell • w.2.p)) := by
        funext w
        exact hBscaled ell w hell hEll
      rw [heq]
      exact hBformula
    have hcoef := ncoCoefficientClass (γ * ε) Bz ell (mul_pos hγ hε) hBz hell1
      (Bscaled ell) hBmeas (hBbound ell hell hEll)
    have hBmatch : ∀ w ∈ U2, Bscaled ell w = Bext w := by
      intro w hw
      have hwQ4 : w ∈ Q4 := hU2Q4 hw
      simp [Bext, ncoDriftExtension, Q4, hwQ4]
    let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := ncoPastAffine ell hell z
    have hgeom : ENNReal.ofReal δ₀ * volume (ncoPastCylinder (d := d)) ≤
        volume {w ∈ ncoPastCylinder | (Φ w).2 ∈ D} := by
      have hset : {w ∈ ncoPastCylinder | (Φ w).2 ∈ D} =
          {w ∈ ncoPastCylinder |
            GKEK.Phase.mk (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q)
              (z.p + ell • w.2.p) ∈ D} := by
        ext w
        simp only [Set.mem_ofPred_eq]
        rw [ncoPastAffinePhase]
      simpa [Φ, ncoPastCylinder] using (hgeometry ell hell hEll).trans_eq
        (congrArg (fun S : Set (ℝ × GKEK.Phase d) => volume S) hset.symm)
    have hgood := ncoPastGoodVolumeEventually U hUlip hU0 ε hε D hDmeas
      hDcompact hDvol z ell hell hell1 beta δ₀ Cε hbeta hδ₀.1 hCε k hkinf
      (fun j => g ell j) (fun j x => hgrange ell j x hell hEll)
      (fun j => henergy ell j hell hEll) hgeom
    filter_upwards [hgood] with j hj
    have hdenj : 0 < M ell + e ell j - beta := hden j
    obtain ⟨_hnonneg, G, hweak, hfBound, hGmem, _hBbdd, _htrunc⟩ := hsub ell j hell hEll
    have hnormWeak : GKEK.IsWeakSubsolution
        (GKEK.kineticOpenCylinder 1 (by norm_num) (0, (0 : GKEK.Phase d)))
        Acoef Bext (fun _ => 0) (hnorm j) := by
      have hnormSub := ncoNormalizeWeakSubsolution (γ * ε) (max (γ * ε) Bz)
        beta (M ell + e ell j - beta) hdenj Acoef (Bscaled ell) Bext
        (fScaled ell j) hBmatch hcoef hweak hfBound hGmem
      simpa [hnorm] using hnormSub.1
    have hnormH : GKEK.IsKineticCylinderH 1 (by norm_num) (0, (0 : GKEK.Phase d))
        (hnorm j) := by
      have hnormSub := ncoNormalizeWeakSubsolution (γ * ε) (max (γ * ε) Bz)
        beta (M ell + e ell j - beta) hdenj Acoef (Bscaled ell) Bext
        (fScaled ell j) hBmatch hcoef hweak hfBound hGmem
      simpa [hnorm] using hnormSub.2
    have hnormUpper : ∀ᵐ w ∂volume.restrict
        (GKEK.kineticCylinder (1 / 2) (by norm_num) (0, (0 : GKEK.Phase d))),
        hnorm j w ≤ 1 := by
      filter_upwards [hupper ell j hell hEll] with w hw
      dsimp [hnorm]
      have hnum : fScaled ell j w - beta ≤ M ell + e ell j - beta := by linarith
      calc
        (M ell + e ell j - beta)⁻¹ * (fScaled ell j w - beta) ≤
            (M ell + e ell j - beta)⁻¹ * (M ell + e ell j - beta) :=
          mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hdenj.le)
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hdenj)
    have hsmall : ENNReal.ofReal (δ₀ / 2) * volume (ncoPastCylinder (d := d)) ≤
        volume ({w | hnorm j w ≤ 0} ∩ ncoPastCylinder) := by
      apply le_trans hj
      apply measure_mono
      intro w hw
      rcases hw with ⟨hwE, hwD, hwβ⟩
      refine ⟨?_, hwE⟩
      have hsc : fScaled ell j w = (g ell j).1 ((ncoPastAffine ell hell z w).2) := by
        rw [hscale ell j w hell hEll, ← ncoPastAffinePhase]
      change (M ell + e ell j - beta)⁻¹ * (fScaled ell j w - beta) ≤ 0
      rw [hsc]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hdenj.le)
        (sub_nonpos.mpr hwβ)
    have hpoint := hdrop Acoef Bext (hnorm j) hcoef hnormWeak hnormH hnormUpper hsmall
    filter_upwards [hpoint] with w hw
    have hmul := mul_le_mul_of_nonneg_left hw hdenj.le
    dsimp [hnorm] at hmul
    have hcancel : (M ell + e ell j - beta) * (M ell + e ell j - beta)⁻¹ = 1 :=
      mul_inv_cancel₀ (ne_of_gt hdenj)
    have hscaled : fScaled ell j w - beta ≤
        (1 - θ₀) * (M ell + e ell j - beta) := by
      calc
        fScaled ell j w - beta =
            (M ell + e ell j - beta) *
              ((M ell + e ell j - beta)⁻¹ * (fScaled ell j w - beta)) := by
                rw [← mul_assoc, hcancel, one_mul]
        _ ≤ (M ell + e ell j - beta) * (1 - θ₀) := hmul
        _ = (1 - θ₀) * (M ell + e ell j - beta) := by ring
    have hfinal : fScaled ell j w ≤
        (1 - θ₀) * (M ell + e ell j) + θ₀ * beta := by nlinarith
    exact hfinal
  let Q2 : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder 2 (by norm_num) (0, (0 : GKEK.Phase d))
  let Qsmall : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (1 / 40) (by norm_num) (0, (0 : GKEK.Phase d))
  have hQsmallQ2 : Qsmall ⊆ Q2 := by
    exact ncoCylinderRadiusMono (by norm_num) (by norm_num)
  set_option linter.style.haveILetI false in
    letI ncoContractionQ2Finite : IsFiniteMeasure (volume.restrict Q2) := ⟨by
    simpa [Q2] using ncoCylinderTwoFiniteMeasure (d := d)⟩
  have hsequenceMem (j : {r : ℝ // 0 < r}) :
      MemLp (fScaled ell j) (2 : ℝ≥0∞) (volume.restrict Q2) := by
    obtain ⟨_, _, _, hbounded, _, _, _⟩ := hsub ell j hell hEll
    exact hbounded.mono_exponent (by norm_num)
  have hdiffMem (j : {r : ℝ // 0 < r}) :
      MemLp (fScaled ell j - fLimit ell) (2 : ℝ≥0∞) (volume.restrict Q2) :=
    (hsequenceMem j).sub (hLimitMem ell hell hEll)
  have hstrongReal : Tendsto
      (fun j : {r : ℝ // 0 < r} =>
        (eLpNorm (fScaled ell j - fLimit ell) (2 : ℝ≥0∞)
          (volume.restrict Q2)).toReal) atTop (𝓝 0) := by
    simpa [Q2, GKEK.Internal.Cauchy.localLpNorm] using hstrong ell hell hEll
  have hstrongENN : Tendsto
      (fun j : {r : ℝ // 0 < r} =>
        eLpNorm (fScaled ell j - fLimit ell) (2 : ℝ≥0∞)
          (volume.restrict Q2)) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff
      (fun j => (hdiffMem j).eLpNorm_lt_top.ne)).1 hstrongReal
  have hconvergesInMeasure : TendstoInMeasure (volume.restrict Q2)
      (fun j => fScaled ell j) atTop (fLimit ell) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := (2 : ℝ≥0∞)) (by norm_num)
      hstrongENN
  let positiveNat : ℕ → {r : ℝ // 0 < r} := fun n => ⟨(n : ℝ) + 1, by positivity⟩
  have hpositiveNatAtTop : Tendsto positiveNat atTop atTop := by
    apply tendsto_atTop.2
    intro j
    have hnatReal : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    filter_upwards [hnatReal.eventually_ge_atTop j.1] with n hn
    exact hn
  obtain ⟨subseq, hsubseq, hsubseqAE⟩ :=
    (hconvergesInMeasure.comp hpositiveNatAtTop).exists_seq_tendsto_ae
  have hsubseqAtTop : Tendsto (fun n => positiveNat (subseq n)) atTop atTop :=
    hpositiveNatAtTop.comp hsubseq.tendsto_atTop
  have hsubseqSmall : ∀ᵐ w ∂volume.restrict Qsmall,
      Tendsto (fun n => fScaled ell (positiveNat (subseq n)) w) atTop
        (𝓝 (fLimit ell w)) := by
    exact ae_restrict_of_ae_restrict_of_subset hQsmallQ2 hsubseqAE
  have hlimitBeta (beta : ℝ) (hbeta : 0 < beta) (hbetaM : beta < M ell) :
      ∀ᵐ w ∂volume.restrict Qsmall,
        fLimit ell w ≤ (1 - θ₀) * M ell + θ₀ * beta := by
    have hevent := hfiniteClause beta hbeta hbetaM
    obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.1 hevent
    obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1
      (hsubseqAtTop.eventually_ge_atTop j₀)
    have hshiftStrict : StrictMono (fun n : ℕ => subseq (n₀ + n)) :=
      hsubseq.comp (strictMono_nat_of_lt_succ fun n => by omega)
    have hshiftIndexAtTop :
        Tendsto (fun n : ℕ => positiveNat (subseq (n₀ + n))) atTop atTop :=
      hpositiveNatAtTop.comp hshiftStrict.tendsto_atTop
    have hindex (n : ℕ) : j₀ ≤ positiveNat (subseq (n₀ + n)) := by
      apply hn₀
      omega
    have hfiniteAE (n : ℕ) : ∀ᵐ w ∂volume.restrict Qsmall,
        fScaled ell (positiveNat (subseq (n₀ + n))) w ≤
          (1 - θ₀) * (M ell + e ell (positiveNat (subseq (n₀ + n)))) + θ₀ * beta := by
      exact hj₀ (positiveNat (subseq (n₀ + n))) (hindex n)
    have hfiniteAll : ∀ᵐ w ∂volume.restrict Qsmall, ∀ n : ℕ,
        fScaled ell (positiveNat (subseq (n₀ + n))) w ≤
          (1 - θ₀) * (M ell + e ell (positiveNat (subseq (n₀ + n)))) + θ₀ * beta :=
      ae_all_iff.2 hfiniteAE
    have hconv : ∀ᵐ w ∂volume.restrict Qsmall,
        Tendsto (fun n => fScaled ell (positiveNat (subseq (n₀ + n))) w) atTop
          (𝓝 (fLimit ell w)) := by
      filter_upwards [hsubseqSmall] with w hw
      have hshiftAdd : Tendsto (fun n : ℕ => n₀ + n) atTop atTop :=
        (strictMono_nat_of_lt_succ fun n => by omega).tendsto_atTop
      exact hw.comp hshiftAdd
    have heShift : Tendsto (fun n : ℕ =>
        e ell (positiveNat (subseq (n₀ + n)))) atTop (𝓝 0) :=
      (he ell hell hEll).comp hshiftIndexAtTop
    have hright : Tendsto
        (fun n : ℕ =>
          (1 - θ₀) * (M ell + e ell (positiveNat (subseq (n₀ + n)))) + θ₀ * beta)
        atTop (𝓝 ((1 - θ₀) * M ell + θ₀ * beta)) := by
      simpa [add_comm, add_left_comm, add_assoc] using
        ((tendsto_const_nhds.add heShift).const_mul (1 - θ₀)).add_const
          (θ₀ * beta)
    filter_upwards [hfiniteAll, hconv] with w hwfinite hwconv
    have hdiff : Tendsto
        (fun n : ℕ => fScaled ell (positiveNat (subseq (n₀ + n))) w -
          ((1 - θ₀) * (M ell + e ell (positiveNat (subseq (n₀ + n)))) + θ₀ * beta))
        atTop (𝓝 (fLimit ell w - ((1 - θ₀) * M ell + θ₀ * beta))) :=
      hwconv.sub hright
    have hdiffNonpos : ∀ n : ℕ,
        fScaled ell (positiveNat (subseq (n₀ + n))) w -
          ((1 - θ₀) * (M ell + e ell (positiveNat (subseq (n₀ + n)))) + θ₀ * beta) ≤ 0 := by
      intro n
      linarith [hwfinite n]
    have hlim := isClosed_Iic.mem_of_tendsto hdiff
      (Filter.Eventually.of_forall hdiffNonpos)
    have hle : fLimit ell w - ((1 - θ₀) * M ell + θ₀ * beta) ≤ 0 := by
      simpa using hlim
    linarith
  have hLimitSmall : ∀ᵐ w ∂volume.restrict Qsmall,
      fLimit ell w ≤ (1 - θ₀) * M ell := by
    by_cases hM : M ell ≤ 0
    · have hMupperSmall : ∀ᵐ w ∂volume.restrict Qsmall, fLimit ell w ≤ M ell :=
        ae_restrict_of_ae_restrict_of_subset hQsmallQ2 (hMupper ell hell hEll)
      filter_upwards [hMupperSmall] with w hw
      have hmul : M ell ≤ (1 - θ₀) * M ell := by nlinarith [hθ₀.le, hM]
      exact hw.trans hmul
    · have hMpos : 0 < M ell := lt_of_not_ge hM
      let betaSeq : ℕ → ℝ := fun n => M ell / ((n : ℝ) + 2)
      have hdenTop : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
        tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
      have hbetaSeq : Tendsto betaSeq atTop (𝓝 0) := by
        dsimp [betaSeq]
        exact tendsto_const_nhds.div_atTop hdenTop
      have hbetaPos (n : ℕ) : 0 < betaSeq n := by
        dsimp [betaSeq]
        positivity
      have hbetaLt (n : ℕ) : betaSeq n < M ell := by
        dsimp [betaSeq]
        have hn : 1 < (n : ℝ) + 2 := by exact_mod_cast (show 1 < n + 2 by omega)
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [hMpos]
      have hbetaAll : ∀ᵐ w ∂volume.restrict Qsmall, ∀ n : ℕ,
          fLimit ell w ≤ (1 - θ₀) * M ell + θ₀ * betaSeq n := by
        apply ae_all_iff.2
        intro n
        exact hlimitBeta (betaSeq n) (hbetaPos n) (hbetaLt n)
      have hbase : Tendsto (fun n : ℕ =>
          (1 - θ₀) * M ell + θ₀ * betaSeq n) atTop
          (𝓝 ((1 - θ₀) * M ell)) := by
        simpa [add_comm] using (hbetaSeq.const_mul θ₀).add_const ((1 - θ₀) * M ell)
      filter_upwards [hbetaAll] with w hw
      have hdiff : Tendsto (fun n : ℕ =>
          fLimit ell w - ((1 - θ₀) * M ell + θ₀ * betaSeq n)) atTop
          (𝓝 (fLimit ell w - (1 - θ₀) * M ell)) :=
        tendsto_const_nhds.sub hbase
      have hdiffNonpos : ∀ n : ℕ,
          fLimit ell w - ((1 - θ₀) * M ell + θ₀ * betaSeq n) ≤ 0 := by
        intro n
        linarith [hw n]
      have hlim := isClosed_Iic.mem_of_tendsto hdiff
        (Filter.Eventually.of_forall hdiffNonpos)
      have hle : fLimit ell w - (1 - θ₀) * M ell ≤ 0 := by
        simpa using hlim
      linarith
  let W : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (ell / 40) (by positivity)
      (0, GKEK.Phase.mk (-z.q) z.p)
  have hWmeas : MeasurableSet W := by
    exact ncoKineticCylinderMeasurable (ell / 40) (by positivity)
      (0, GKEK.Phase.mk (-z.q) z.p)
  have hLimitSmallGlobal : ∀ᵐ w ∂volume, w ∈ Qsmall →
      fLimit ell w ≤ (1 - θ₀) * M ell := ae_imp_of_ae_restrict hLimitSmall
  have hInverseGlobal : ∀ᵐ x ∂volume,
      ncoPhysicalInverse ell hell z x ∈ Qsmall →
        fLimit ell (ncoPhysicalInverse ell hell z x) ≤ (1 - θ₀) * M ell :=
    (ncoPhysicalInverseQMP ell hell z).ae hLimitSmallGlobal
  have hphysicalBound : ∀ᵐ x ∂volume.restrict W,
      uLimit (GKEK.Phase.mk (-x.2.q) x.2.p) ≤ (1 - θ₀) * M ell := by
    filter_upwards [hInverseGlobal.filter_mono ae_restrict_le,
      ae_restrict_mem hWmeas] with x hx hxW
    have hInvW := ncoPhysicalInverseCylinder ell hell z x hxW
    have hbound := hx hInvW
    have hrep := hLimitRep ell (ncoPhysicalInverse ell hell z x) hell hEll
    rw [← ncoPhysicalForwardReflect ell hell z (ncoPhysicalInverse ell hell z x)] at hrep
    rw [ncoPhysicalForwardInverse ell hell z x] at hrep
    exact hrep ▸ hbound
  refine ⟨hfiniteClause, ?_, ?_, ?_, ?_⟩
  · intro hMzero
    have hFE : GKEK.kineticCylinder (1 / 40) (by norm_num)
        (0, (0 : GKEK.Phase d)) ⊆
        GKEK.kineticCylinder (1 / 2) (by norm_num) (0, (0 : GKEK.Phase d)) :=
      ncoCylinderRadiusMono (by norm_num) (by norm_num)
    have hupperEventually : ∀ᶠ j : {r : ℝ // 0 < r} in atTop,
        ∀ᵐ w ∂volume.restrict
          (GKEK.kineticCylinder (1 / 2) (by norm_num) (0, (0 : GKEK.Phase d))),
          fScaled ell j w ≤ M ell + e ell j :=
      Filter.Eventually.of_forall fun j => hupper ell j hell hEll
    exact kineticRegularityNoteContractionZeroMaximumTransfer hFE
      (fun j w => fScaled ell j w) (fun j => e ell j) (M ell)
      hupperEventually hMzero
  · -- Transfer the finite-scale decay to the strong L² limit and return to physical coordinates.
    simpa [W] using hphysicalBound
  · intro _rstar _E beta hbeta hbetaM
    let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := ncoPastAffine ell hell z
    have hgeom : ENNReal.ofReal δ₀ * volume (ncoPastCylinder (d := d)) ≤
        volume {w ∈ ncoPastCylinder | (Φ w).2 ∈ D} := by
      have hset : {w ∈ ncoPastCylinder | (Φ w).2 ∈ D} =
          {w ∈ ncoPastCylinder |
            GKEK.Phase.mk (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q)
              (z.p + ell • w.2.p) ∈ D} := by
        ext w
        simp only [Set.mem_ofPred_eq]
        rw [ncoPastAffinePhase]
      simpa [Φ, ncoPastCylinder] using (hgeometry ell hell hEll).trans_eq
        (congrArg (fun S : Set (ℝ × GKEK.Phase d) => volume S) hset.symm)
    have hgood := ncoPastGoodVolumeEventually U hUlip hU0 ε hε D hDmeas
      hDcompact hDvol z ell hell hell1 beta δ₀ Cε hbeta hδ₀.1 hCε k hkinf
      (fun j => g ell j) (fun j x => hgrange ell j x hell hEll)
      (fun j => henergy ell j hell hEll) hgeom
    have hden : ∀ j, 0 < M ell + e ell j - beta := by
      intro j
      have he := heNonneg ell j hell hEll
      linarith [hbetaM]
    have hset : ∀ j, {w ∈ ncoPastCylinder |
        (M ell + e ell j - fScaled ell j w) /
          (M ell + e ell j - beta) ≥ 1} =
        {w ∈ ncoPastCylinder | fScaled ell j w ≤ beta} := by
      intro j
      ext w
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hw
        rcases hw with ⟨hwE, hwratio⟩
        have hsc := hscale ell j w hell hEll
        rw [hsc] at hwratio ⊢
        have hw' : 1 ≤
            (M ell + e ell j - (g ell j).1
              (GKEK.Phase.mk (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q)
                (z.p + ell • w.2.p))) / (M ell + e ell j - beta) :=
          hwratio
        have hmul := (le_div_iff₀ (hden j)).1 hw'
        refine ⟨hwE, ?_⟩
        have hmul' : M ell + e ell j - beta ≤
            M ell + e ell j - (g ell j).1
              (GKEK.Phase.mk (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q)
                (z.p + ell • w.2.p)) := by simpa using hmul
        linarith
      · intro hw
        rcases hw with ⟨hwE, hfg⟩
        have hsc := hscale ell j w hell hEll
        rw [hsc]
        refine ⟨hwE, ?_⟩
        apply ge_iff_le.mpr
        apply (le_div_iff₀ (hden j)).2
        have hmul : M ell + e ell j - beta ≤ M ell + e ell j -
            (g ell j).1 (GKEK.Phase.mk (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q)
              (z.p + ell • w.2.p)) := by linarith
        simpa using hmul
    filter_upwards [hgood] with j hj
    change ENNReal.ofReal (δ₀ / 2) * volume ncoPastCylinder ≤
      volume {w ∈ ncoPastCylinder |
        (M ell + e ell j - fScaled ell j w) /
          (M ell + e ell j - beta) ≥ 1}
    rw [hset j]
    apply le_trans hj
    apply measure_mono
    intro w hw
    refine ⟨hw.1, ?_⟩
    have hsc : fScaled ell j w = (g ell j).1 ((ncoPastAffine ell hell z w).2) := by
      rw [hscale ell j w hell hEll, ← ncoPastAffinePhase]
    rw [hsc]
    exact hw.2.2
  · -- The limit essential supremum bounds the next-scale essential supremum.
    let ellNext : ℝ := (1 / 20 / 8) * ell
    have hnext : 0 < ellNext := by
      dsimp [ellNext]
      positivity
    have hnextlt : ellNext < ell₀ := by
      have hnextell : ellNext < ell := by
        dsimp [ellNext]
        nlinarith [hell]
      exact lt_trans hnextell hEll
    have hscale : 2 * ellNext ≤ ell / 40 := by
      dsimp [ellNext]
      norm_num
      nlinarith [hell]
    have hforwardSubset : ∀ y ∈ Q2,
        ncoPhysicalForward ellNext hnext z y ∈ W := by
      intro y hy
      have hy' : -(2 : ℝ) ^ 2 < y.1 ∧ y.1 ≤ 0 ∧
          ‖y.2.q‖ < (2 : ℝ) ^ 3 ∧ ‖y.2.p‖ < 2 := by
        simpa [Q2, GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p] using hy
      have hy'' := hy'
      norm_num at hy''
      simp only [W, GKEK.kineticCylinder, Set.mem_ofPred_eq]
      have hcenterQ : (GKEK.Phase.mk (-z.q) z.p).q = -z.q := by
        simp [GKEK.Phase.mk, GKEK.Phase.q]
      have hcenterP : (GKEK.Phase.mk (-z.q) z.p).p = z.p := by
        simp [GKEK.Phase.mk, GKEK.Phase.p]
      rw [hcenterQ, hcenterP, sub_zero, zero_sub]
      have htimeCoord :
          (ncoPhysicalForward ellNext hnext z y).1 = ellNext ^ 2 * y.1 := by
        simp [ncoPhysicalForward, GKEK.kolmogorovMul, GKEK.kineticDilation]
      have htimeLower : -(ell / 40) ^ 2 < ellNext ^ 2 * y.1 := by
        have hstrict : -(4 * ellNext ^ 2) < ellNext ^ 2 * y.1 := by
          nlinarith [mul_lt_mul_of_pos_left hy'.1 (sq_pos_of_pos hnext)]
        have hscale2 : 4 * ellNext ^ 2 ≤ (ell / 40) ^ 2 := by
          nlinarith [sq_nonneg (ell / 40 - 2 * ellNext), hscale]
        linarith
      have htimeTop : ellNext ^ 2 * y.1 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ellNext) hy'.2.1
      have hreflect := ncoPhysicalForwardReflect ellNext hnext z y
      have hqReflect : -(ncoPhysicalForward ellNext hnext z y).2.q =
          z.q - (ellNext ^ 2 * y.1) • z.p - ellNext ^ 3 • y.2.q := by
        simpa [GKEK.Phase.mk, GKEK.Phase.q] using congrArg GKEK.Phase.q hreflect
      have hpReflect : (ncoPhysicalForward ellNext hnext z y).2.p =
          z.p + ellNext • y.2.p := by
        simpa [GKEK.Phase.mk, GKEK.Phase.p] using congrArg GKEK.Phase.p hreflect
      have hqCoord :
          (ncoPhysicalForward ellNext hnext z y).2.q - (-z.q) -
            (ellNext ^ 2 * y.1) • z.p = ellNext ^ 3 • y.2.q := by
        have hF : (ncoPhysicalForward ellNext hnext z y).2.q =
            -(z.q - (ellNext ^ 2 * y.1) • z.p - ellNext ^ 3 • y.2.q) := by
          calc
            _ = -(-(ncoPhysicalForward ellNext hnext z y).2.q) := by abel
            _ = _ := by rw [hqReflect]
        rw [hF]
        module
      have hpCoord :
          (ncoPhysicalForward ellNext hnext z y).2.p - z.p = ellNext • y.2.p := by
        rw [hpReflect]
        module
      have hqNorm : ‖ellNext ^ 3 • y.2.q‖ < (ell / 40) ^ 3 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hnext.le 3)]
        calc
          ellNext ^ 3 * ‖y.2.q‖ < ellNext ^ 3 * 8 :=
            mul_lt_mul_of_pos_left hy''.2.2.1 (pow_pos hnext 3)
          _ = (2 * ellNext) ^ 3 := by ring
          _ ≤ (ell / 40) ^ 3 := by gcongr
      have hpNorm : ‖ellNext • y.2.p‖ < ell / 40 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnext.le]
        calc
          ellNext * ‖y.2.p‖ < ellNext * 2 :=
            mul_lt_mul_of_pos_left hy'.2.2.2 (hnext)
          _ = 2 * ellNext := by ring
          _ ≤ ell / 40 := hscale
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [htimeCoord]
        exact htimeLower
      · rw [htimeCoord]
        exact htimeTop
      · rw [htimeCoord, hqCoord]
        exact hqNorm
      · rw [hpCoord]
        exact hpNorm
    have hphysicalGlobal : ∀ᵐ x ∂volume, x ∈ W →
        uLimit (GKEK.Phase.mk (-x.2.q) x.2.p) ≤ (1 - θ₀) * M ell :=
      ae_imp_of_ae_restrict (by simpa [W] using hphysicalBound)
    have hforwardGlobal := (ncoPhysicalForwardQMP ellNext hnext z).ae hphysicalGlobal
    have hQ2meas : MeasurableSet Q2 := by
      simpa [Q2] using ncoCylinderTwoMeasurable (d := d)
    have hforwardQ2 : ∀ᵐ y ∂volume.restrict Q2,
        uLimit (GKEK.Phase.mk (-(ncoPhysicalForward ellNext hnext z y).2.q)
          (ncoPhysicalForward ellNext hnext z y).2.p) ≤ (1 - θ₀) * M ell := by
      filter_upwards [hforwardGlobal.filter_mono ae_restrict_le,
        ae_restrict_mem hQ2meas] with y hy hyQ2
      exact hy (hforwardSubset y hyQ2)
    have hnextRep (y : ℝ × GKEK.Phase d) :
        fLimit ellNext y =
          uLimit (GKEK.Phase.mk (-(ncoPhysicalForward ellNext hnext z y).2.q)
            (ncoPhysicalForward ellNext hnext z y).2.p) := by
      rw [hLimitRep ellNext y hnext hnextlt,
        ← ncoPhysicalForwardReflect ellNext hnext z y]
    have hlimitNext : ∀ᵐ y ∂volume.restrict Q2,
        fLimit ellNext y ≤ (1 - θ₀) * M ell := by
      filter_upwards [hforwardQ2] with y hy
      rw [hnextRep]
      exact hy
    exact hMleast ellNext hnext hnextlt ((1 - θ₀) * M ell) hlimitNext

end GKEK.Internal.Capacity

end
