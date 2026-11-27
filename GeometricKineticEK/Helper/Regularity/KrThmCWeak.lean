/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrEqClaim
public import GeometricKineticEK.Helper.Regularity.KrThmCReduction

/-! # Weak Harnack estimate -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Regularity

private theorem cWeakLIntegralRpowLow {p M : ℝ} (hp : 0 < p) (hM : 0 < M) :
    ∫⁻ t in Ioc (0 : ℝ) M, ENNReal.ofReal (t ^ (p - 1)) =
      ENNReal.ofReal (M ^ p / p) := by
  have hInt' : IntervalIntegrable (fun t : ℝ => t ^ (p - 1)) volume 0 M :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hInt : IntegrableOn (fun t : ℝ => t ^ (p - 1)) (Ioc 0 M) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hM.le).mp hInt'
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) M)] (fun t : ℝ => t ^ (p - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg (le_of_lt ht.1) _
  have hfinite : (∫⁻ t in Ioc (0 : ℝ) M, ENNReal.ofReal (t ^ (p - 1))) < ⊤ :=
    hInt.lintegral_lt_top
  calc
    _ = ENNReal.ofReal
        (ENNReal.toReal (∫⁻ t in Ioc (0 : ℝ) M, ENNReal.ofReal (t ^ (p - 1)))) :=
          (ENNReal.ofReal_toReal hfinite.ne).symm
    _ = ENNReal.ofReal (∫ t in Ioc (0 : ℝ) M, t ^ (p - 1)) := by
          rw [integral_eq_lintegral_of_nonneg_ae hnonneg hInt.aestronglyMeasurable]
    _ = ENNReal.ofReal (∫ t in (0 : ℝ)..M, t ^ (p - 1)) := by
          congr 1
          exact (intervalIntegral.integral_of_le hM.le).symm
    _ = ENNReal.ofReal (M ^ p / p) := by
          congr 1
          rw [integral_rpow (Or.inl (by linarith : -1 < p - 1))]
          simp [Real.zero_rpow hp.ne']

private theorem cWeakLIntegralRpowHigh {p M : ℝ} (hp : 0 < p) (hM : 0 < M) :
    ∫⁻ t in Ioi M, ENNReal.ofReal (t ^ (-p - 1)) =
      ENNReal.ofReal (M ^ (-p) / p) := by
  have hexp : -p - 1 < -1 := by linarith
  have hInt : IntegrableOn (fun t : ℝ => t ^ (-p - 1)) (Ioi M) volume :=
    integrableOn_Ioi_rpow_of_lt hexp hM
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi M)] (fun t : ℝ => t ^ (-p - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (le_of_lt (lt_trans hM ht)) _
  have hfinite : (∫⁻ t in Ioi M, ENNReal.ofReal (t ^ (-p - 1))) < ⊤ :=
    hInt.lintegral_lt_top
  calc
    _ = ENNReal.ofReal
        (ENNReal.toReal (∫⁻ t in Ioi M, ENNReal.ofReal (t ^ (-p - 1)))) :=
          (ENNReal.ofReal_toReal hfinite.ne).symm
    _ = ENNReal.ofReal (∫ t in Ioi M, t ^ (-p - 1)) := by
          rw [integral_eq_lintegral_of_nonneg_ae hnonneg hInt.aestronglyMeasurable]
    _ = ENNReal.ofReal (M ^ (-p) / p) := by
          congr 1
          rw [integral_Ioi_rpow_of_lt hexp hM]
          rw [show -p - 1 + 1 = -p by ring]
          field_simp [hp.ne']

private theorem cWeakLayercakeEstimate {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (p M D : ℝ) (V : ℝ≥0∞)
    (hp : 0 < p) (hM : 0 < M) (hD : 0 ≤ D)
    (hμtop : μ Set.univ < ⊤) (hVtop : V < ⊤)
    (hnonneg : 0 ≤ᵐ[μ] f) (hmeas : AEMeasurable f μ)
    (hTail : ∀ t, M ≤ t → μ {x | t ≤ f x} ≤
      ENNReal.ofReal D * ENNReal.ofReal (t ^ (-2 * p)) * V) :
    (∫⁻ x, ENNReal.ofReal (Real.rpow (f x) p) ∂μ) ≤
      ENNReal.ofReal p * (μ Set.univ * ENNReal.ofReal (M ^ p / p) +
        (ENNReal.ofReal D * V) * ENNReal.ofReal (M ^ (-p) / p)) := by
  let low : ℝ≥0∞ := μ Set.univ * ENNReal.ofReal (M ^ p / p)
  let high : ℝ≥0∞ := (ENNReal.ofReal D * V) * ENNReal.ofReal (M ^ (-p) / p)
  let K : ℝ≥0∞ := ENNReal.ofReal p * (low + high)
  have htailLow : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) M),
      μ {x | t ≤ f x} * ENNReal.ofReal (t ^ (p - 1)) ≤
        μ Set.univ * ENNReal.ofReal (t ^ (p - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_le_mul_of_nonneg_right (measure_mono (Set.subset_univ _)) (by positivity)
  have hlow : (∫⁻ t in Ioc (0 : ℝ) M,
      μ {x | t ≤ f x} * ENNReal.ofReal (t ^ (p - 1))) ≤ low := by
    calc
      _ ≤ ∫⁻ t in Ioc (0 : ℝ) M,
          μ Set.univ * ENNReal.ofReal (t ^ (p - 1)) := lintegral_mono_ae htailLow
      _ = μ Set.univ * ∫⁻ t in Ioc (0 : ℝ) M,
          ENNReal.ofReal (t ^ (p - 1)) :=
            lintegral_const_mul' (μ Set.univ) _ (ne_of_lt hμtop)
      _ = low := by rw [cWeakLIntegralRpowLow hp hM]
  have hpowMul (t : ℝ) (ht : M < t) :
      t ^ (-2 * p) * t ^ (p - 1) = t ^ (-p - 1) := by
    have htpos : 0 < t := lt_trans hM ht
    rw [Real.rpow_def_of_pos htpos, Real.rpow_def_of_pos htpos,
      Real.rpow_def_of_pos htpos, ← Real.exp_add]
    congr 1
    ring
  have htailHigh : ∀ᵐ t ∂volume.restrict (Ioi M),
      μ {x | t ≤ f x} * ENNReal.ofReal (t ^ (p - 1)) ≤
        (ENNReal.ofReal D * V) * ENNReal.ofReal (t ^ (-p - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htpos : 0 < t := lt_trans hM ht
    have htail := hTail t ht.le
    have hpow : 0 ≤ t ^ (-2 * p) := Real.rpow_nonneg htpos.le _
    have hprod : ENNReal.ofReal (D * t ^ (-2 * p)) *
        ENNReal.ofReal (t ^ (p - 1)) * V =
        (ENNReal.ofReal D * V) * ENNReal.ofReal (t ^ (-p - 1)) := by
      calc
        _ = ENNReal.ofReal ((D * t ^ (-2 * p)) * t ^ (p - 1)) * V := by
              rw [← ENNReal.ofReal_mul (mul_nonneg hD hpow)]
        _ = ENNReal.ofReal (D * (t ^ (-2 * p) * t ^ (p - 1))) * V := by
              congr 2
              ring
        _ = (ENNReal.ofReal D * ENNReal.ofReal (t ^ (-2 * p)) *
              ENNReal.ofReal (t ^ (p - 1))) * V := by
              rw [ENNReal.ofReal_mul hD, ENNReal.ofReal_mul hpow]
              ac_rfl
        _ = ENNReal.ofReal D *
              (ENNReal.ofReal (t ^ (-2 * p)) * ENNReal.ofReal (t ^ (p - 1))) * V := by
              ac_rfl
        _ = (ENNReal.ofReal D * ENNReal.ofReal (t ^ (-2 * p) * t ^ (p - 1))) * V := by
              rw [← ENNReal.ofReal_mul hpow]
        _ = (ENNReal.ofReal D * ENNReal.ofReal (t ^ (-p - 1))) * V := by
              rw [hpowMul t ht]
        _ = _ := by ac_rfl
    calc
      _ ≤ (ENNReal.ofReal D * ENNReal.ofReal (t ^ (-2 * p)) * V) *
          ENNReal.ofReal (t ^ (p - 1)) :=
            by gcongr
      _ = (ENNReal.ofReal D * V) * ENNReal.ofReal (t ^ (-p - 1)) := by
            calc
              _ = (ENNReal.ofReal D * ENNReal.ofReal (t ^ (-2 * p)) *
                  ENNReal.ofReal (t ^ (p - 1))) * V := by ac_rfl
              _ = (ENNReal.ofReal (D * t ^ (-2 * p)) *
                  ENNReal.ofReal (t ^ (p - 1))) * V := by
                    rw [← ENNReal.ofReal_mul hD]
              _ = _ := hprod
  have hhigh : (∫⁻ t in Ioi M,
      μ {x | t ≤ f x} * ENNReal.ofReal (t ^ (p - 1))) ≤ high := by
    calc
      _ ≤ ∫⁻ t in Ioi M,
          (ENNReal.ofReal D * V) * ENNReal.ofReal (t ^ (-p - 1)) :=
            lintegral_mono_ae htailHigh
      _ = (ENNReal.ofReal D * V) * ∫⁻ t in Ioi M,
          ENNReal.ofReal (t ^ (-p - 1)) := by
            exact lintegral_const_mul' (ENNReal.ofReal D * V) _
              (ENNReal.mul_ne_top (ne_of_lt ENNReal.ofReal_lt_top) (ne_of_lt hVtop))
      _ = high := by rw [cWeakLIntegralRpowHigh hp hM]
  have hsplit : Ioi (0 : ℝ) = Ioc 0 M ∪ Ioi M :=
    (Ioc_union_Ioi_eq_Ioi hM.le).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) M) (Ioi M) := Ioc_disjoint_Ioi le_rfl
  have htailIntegral := calc
      (∫⁻ t in Ioi (0 : ℝ),
          μ {x | t ≤ f x} * ENNReal.ofReal (t ^ (p - 1)))
          = (∫⁻ t in Ioc (0 : ℝ) M,
              μ {x | t ≤ f x} * ENNReal.ofReal (t ^ (p - 1))) +
            ∫⁻ t in Ioi M,
              μ {x | t ≤ f x} * ENNReal.ofReal (t ^ (p - 1)) := by
                rw [hsplit, lintegral_union measurableSet_Ioi hdisj]
      _ ≤ low + high := add_le_add hlow hhigh
  have hmoment : (∫⁻ x, ENNReal.ofReal (Real.rpow (f x) p) ∂μ) ≤ K := by
    calc
      _ = ENNReal.ofReal p *
          ∫⁻ t in Ioi (0 : ℝ), μ {x | t ≤ f x} * ENNReal.ofReal (t ^ (p - 1)) :=
            lintegral_rpow_eq_lintegral_meas_le_mul μ hnonneg hmeas hp
      _ ≤ K := by
            dsimp [K]
            gcongr
  simpa [K, low, high] using hmoment

private theorem cWeakDiscreteTailBound {n k : ℕ}
    {M p t : ℝ} (hM : 1 < M) (hp : 0 < p)
    (hBase : M ^ (2 * p) ≤ (210 : ℝ) ^ n)
    (hlo : M ^ k ≤ t) (hhi : t < M ^ (k + 1)) :
    Real.rpow 210 (-((n * k : ℕ) : ℝ)) ≤ M ^ (2 * p) * t ^ (-2 * p) := by
  have hpowBase : (M ^ (2 * p)) ^ k ≤ ((210 : ℝ) ^ n) ^ k :=
    pow_le_pow_left₀ (by positivity) hBase k
  have hinv : (((210 : ℝ) ^ n) ^ k)⁻¹ ≤ ((M ^ (2 * p)) ^ k)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).2 hpowBase
  have hleft : Real.rpow 210 (-((n * k : ℕ) : ℝ)) = (((210 : ℝ) ^ n) ^ k)⁻¹ := by
    calc
      Real.rpow 210 (-((n * k : ℕ) : ℝ)) =
          Real.rpow (210⁻¹) ((n * k : ℕ) : ℝ) :=
            Real.rpow_neg_eq_inv_rpow 210 ((n * k : ℕ) : ℝ)
      _ = (210⁻¹) ^ (n * k) := Real.rpow_natCast _ _
      _ = (210 ^ (n * k))⁻¹ := by rw [inv_pow]
      _ = (((210 : ℝ) ^ n) ^ k)⁻¹ := by rw [← pow_mul]
  have hright : ((M ^ (2 * p)) ^ k)⁻¹ = M ^ (-2 * p * (k : ℝ)) := by
    have hpowEq : (M ^ (2 * p)) ^ k = M ^ (2 * p * (k : ℝ)) := by
      calc
        (M ^ (2 * p)) ^ k = Real.rpow (M ^ (2 * p)) (k : ℝ) :=
          (Real.rpow_natCast (M ^ (2 * p)) k).symm
        _ = (Real.rpow M (2 * p)) ^ (k : ℝ) := rfl
        _ = Real.rpow M (2 * p * (k : ℝ)) :=
          (Real.rpow_mul (by positivity : 0 ≤ M) (2 * p) (k : ℝ)).symm
    calc
      _ = (M ^ (2 * p * (k : ℝ)))⁻¹ := congrArg Inv.inv hpowEq
      _ = M ^ (-(2 * p * (k : ℝ))) :=
        (Real.rpow_neg (by positivity : 0 ≤ M) (2 * p * (k : ℝ))).symm
      _ = M ^ (-2 * p * (k : ℝ)) := by congr 1; ring
  have htpos : 0 < t := by
    exact lt_of_lt_of_le (pow_pos (by linarith : 0 < M) _) hlo
  have hlogt : Real.log t ≤ ((k + 1 : ℕ) : ℝ) * Real.log M := by
    calc
      Real.log t ≤ Real.log (M ^ (k + 1)) := Real.log_le_log htpos hhi.le
      _ = ((k + 1 : ℕ) : ℝ) * Real.log M := by rw [Real.log_pow]
  have hratio : M ^ (-2 * p * (k : ℝ)) ≤ M ^ (2 * p) * t ^ (-2 * p) := by
    rw [Real.rpow_def_of_pos (by positivity : 0 < M),
      Real.rpow_def_of_pos (by positivity : 0 < M),
      Real.rpow_def_of_pos htpos, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hcoef : -2 * p ≤ 0 := by linarith
    have hlogMul := mul_le_mul_of_nonpos_left hlogt hcoef
    have hkcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by norm_num
    rw [hkcast] at hlogMul
    nlinarith [hlogMul]
  calc
    Real.rpow 210 (-((n * k : ℕ) : ℝ)) = (((210 : ℝ) ^ n) ^ k)⁻¹ := hleft
    _ ≤ ((M ^ (2 * p)) ^ k)⁻¹ := hinv
    _ = M ^ (-2 * p * (k : ℝ)) := hright
    _ ≤ M ^ (2 * p) * t ^ (-2 * p) := hratio

private theorem cWeakCoefficientClassZero {d : ℕ} {lam Λ : ℝ}
    {A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d}
    {B : ℝ × GKEK.Phase d → GKEK.Pos d}
    {S : ℝ × GKEK.Phase d → ℝ}
    (hcoef : CoefficientClass lam Λ A B S) :
    CoefficientClass lam Λ A B (fun _ => 0) := by
  rcases hcoef with ⟨hlam, hlamΛ, hA, hB, hS, hEll, hSbounded⟩
  refine ⟨hlam, hlamΛ, hA, hB, measurable_const, hEll, ?_⟩
  change GKEK.EssentiallyBoundedOn volume Set.univ (fun _ : ℝ × GKEK.Phase d => 0)
  change MemLp (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) ⊤ (volume.restrict Set.univ)
  simp

private theorem cWeakCylinderMeasurable {d : ℕ}
    (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    MeasurableSet (GKEK.kineticCylinder r hr z₀) := by
  simp only [GKEK.kineticCylinder, Set.ofPred_and]
  have hqCoord : Continuous fun z : ℝ × GKEK.Phase d => z.2.q := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.fst z.2)
    exact (WithLp.continuous_fst 2 _ _).comp continuous_snd
  have hpCoord : Continuous fun z : ℝ × GKEK.Phase d => z.2.p := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.snd z.2)
    exact (WithLp.continuous_snd 2 _ _).comp continuous_snd
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
        (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))

private theorem cWeakQoneBounded {d : ℕ} :
    Bornology.IsBounded (GKEK.kineticCylinder (d := d) (1 / 20) (by norm_num)
      (-2 * (1 / 20 : ℝ) ^ 2, GKEK.Phase.mk 0 0)) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × GKEK.Phase d)]
  refine ⟨3, ?_⟩
  intro z hz
  simp only [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk, sub_zero, smul_zero] at hz
  rcases hz with ⟨ht, ht0, hq, hp⟩
  have hqnorm : ‖z.2.q‖ < 1 := by
    have hq' : ‖z.2.q‖ < (1 / 20 : ℝ) ^ 3 := by
      simpa [GKEK.Phase.q] using hq
    norm_num at hq'
    exact lt_trans hq' (by norm_num)
  have hpnorm : ‖z.2.p‖ < 1 := by
    have hp' : ‖z.2.p‖ < (1 / 20 : ℝ) := by
      simpa [GKEK.Phase.p] using hp
    norm_num at hp'
    exact lt_trans hp' (by norm_num)
  have htNorm : ‖z.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    have hlow : -1 < z.1 := by norm_num at ht ⊢; linarith
    have hhigh : z.1 ≤ 0 := by norm_num at ht0 ⊢; linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hphaseSq : ‖z.2‖ ^ 2 = ‖z.2.q‖ ^ 2 + ‖z.2.p‖ ^ 2 := by
    simpa [GKEK.Phase.q, GKEK.Phase.p] using WithLp.prod_norm_sq_eq_of_L2 z.2
  have hphaseNorm : ‖z.2‖ ≤ ‖z.2.q‖ + ‖z.2.p‖ := by
    nlinarith [mul_nonneg (norm_nonneg z.2.q) (norm_nonneg z.2.p),
      norm_nonneg z.2, norm_nonneg z.2.q, norm_nonneg z.2.p]
  have hzNorm : ‖z‖ ≤ ‖z.1‖ + ‖z.2‖ := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))
  have : ‖z‖ ≤ 3 := by nlinarith
  simpa [Metric.mem_closedBall, dist_zero_right] using this

private theorem cWeakTimeZeroNull {d : ℕ} :
    volume {z : ℝ × GKEK.Phase d | z.1 = 0} = 0 := by
  rw [Measure.volume_eq_prod]
  have hs : {z : ℝ × GKEK.Phase d | z.1 = 0} =
      ({0} : Set ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)) := by
    ext z
    simp
  rw [hs, Measure.prod_prod]
  simp

private theorem cWeakUnitOpenCylinderIsOpen {d : ℕ} :
    IsOpen (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)) := by
  have ht₁ : IsOpen {z : ℝ × GKEK.Phase d | (-1 : ℝ) < z.1} :=
    isOpen_lt continuous_const continuous_fst
  have ht₂ : IsOpen {z : ℝ × GKEK.Phase d | z.1 < (0 : ℝ)} :=
    isOpen_lt continuous_fst continuous_const
  have hqOpen : IsOpen {z : ℝ × GKEK.Phase d | ‖z.2.q‖ < (1 : ℝ)} :=
    isOpen_lt (by fun_prop [GKEK.Phase.q]) continuous_const
  have hpOpen : IsOpen {z : ℝ × GKEK.Phase d | ‖z.2.p‖ < (1 : ℝ)} :=
    isOpen_lt (by fun_prop [GKEK.Phase.p]) continuous_const
  simpa [GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p,
      GKEK.Phase.mk, sub_zero, smul_zero, Set.ofPred_and] using
    ht₁.inter (ht₂.inter (hqOpen.inter hpOpen))

private theorem cWeakOpenCylinderSubsetClosed {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    GKEK.kineticOpenCylinder r hr z₀ ⊆ GKEK.kineticCylinder r hr z₀ := by
  intro z hz
  simp only [GKEK.kineticOpenCylinder, GKEK.kineticCylinder,
    Set.mem_ofPred_eq] at hz ⊢
  rcases hz with ⟨ht, ht0, hq, hp⟩
  exact ⟨ht, ht0.le, hq, hp⟩

private theorem cWeakPastCylinderSubsetUnitOpen {d : ℕ} :
    GKEK.kineticCylinder (d := d) (1 / 40) (by norm_num)
        (-19 / 8 * (1 / 20 : ℝ) ^ 2, GKEK.Phase.mk 0 0) ⊆
      GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  simp only [GKEK.kineticCylinder, GKEK.kineticOpenCylinder,
    GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk, zero_sub, sub_zero,
    smul_zero, Set.ofPred_and] at hz ⊢
  rcases hz with ⟨ht, ht0, hq, hp⟩
  change -19 / 8 * (1 / 20 : ℝ) ^ 2 - (1 / 40 : ℝ) ^ 2 < z.1 at ht
  change z.1 ≤ -19 / 8 * (1 / 20 : ℝ) ^ 2 at ht0
  change ‖z.2.q‖ < (1 / 40 : ℝ) ^ 3 at hq
  change ‖z.2.p‖ < (1 / 40 : ℝ) at hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num at ht ⊢
    linarith
  · exact lt_of_le_of_lt ht0 (by norm_num)
  · exact lt_trans hq (by norm_num)
  · exact lt_trans hp (by norm_num)

set_option maxHeartbeats 400000 in
-- The nested density claim and layer-cake estimate exceed the default heartbeat budget.
/-- The weak step in the proof of the weak and strong kinetic Harnack inequalities. The discrete
level-set decay yields a fixed weak moment bound, which is combined with the source-normalization
reduction to obtain the weak Harnack estimate. -/
theorem weakHarnackWeakEstimate {d : ℕ} (hd : 0 < d) (lam Λ : ℝ) :
    ∃ ζ C : ℝ, 0 < ζ ∧ ζ ≤ 1 ∧ 0 < C ∧
      ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
        (B : ℝ × GKEK.Phase d → GKEK.Pos d)
        (S f : ℝ × GKEK.Phase d → ℝ),
      CoefficientClass lam Λ A B S →
      IsWeakSupersolution
        (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)) A B S f →
      GKEK.IsKineticCylinderH (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0) f →
      (∀ᵐ z ∂volume.restrict
        (GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)), 0 ≤ f z) →
      let r₀ : ℝ := 1 / 20
      let Qlater : Set (ℝ × GKEK.Phase d) :=
        GKEK.kineticCylinder (d := d) (r₀ / 2) (by positivity)
          (0, GKEK.Phase.mk 0 0)
      let Qpast : Set (ℝ × GKEK.Phase d) :=
        GKEK.kineticCylinder (d := d) (r₀ / 2) (by positivity)
          (-19 / 8 * r₀ ^ 2, GKEK.Phase.mk 0 0)
      Real.rpow (∫ z in Qpast, Real.rpow (f z) ζ ∂volume) (1 / ζ) ≤
        C * (sSup {a : ℝ | ∀ᵐ z ∂volume.restrict Qlater, a ≤ f z} +
          (eLpNorm S ⊤ (volume.restrict
            (GKEK.kineticCylinder (d := d) 1 (by norm_num)
              (0, GKEK.Phase.mk 0 0)))).toReal) := by
  classical
  let hParams := weakHarnackParameters (d := d) hd lam Λ
  let M : ℝ := Classical.choose hParams
  have hMspec := Classical.choose_spec hParams
  rcases hMspec with ⟨_, _, _, _, hMlower, hMupper, _, hQdata⟩
  dsimp only at hQdata
  rcases hQdata with ⟨hQoneData, hQbounds⟩
  let n : ℕ := 4 * d + 2
  let δ₀ : ℝ := 1 / ((60 * 210 : ℝ) ^ n)
  let r₀ : ℝ := 1 / 20
  let α : ℕ → ℝ := fun k => r₀ / (2 * (7 : ℝ) ^ (k - 1))
  let Q : ℕ → Set (ℝ × GKEK.Phase d) := fun k =>
    GKEK.kineticCylinder (r₀ / 2 + α k) (by positivity)
      (-5 / 2 * r₀ ^ 2 + (r₀ / 2 + α k) ^ 2 / 2,
        GKEK.Phase.mk 0 0)
  let Aₖ : (ℝ × GKEK.Phase d → ℝ) → ℕ → Set (ℝ × GKEK.Phase d) :=
    fun h k => {z | z ∈ Q k ∧ M ^ k ≤ h z}
  have hQone : Q 1 = GKEK.kineticCylinder r₀ (by norm_num)
      (-2 * r₀ ^ 2, GKEK.Phase.mk 0 0) := by
    simpa [Q, α, r₀, Nat.sub_zero] using hQoneData
  have hQbounds' : ∀ k : ℕ, 1 ≤ k →
      GKEK.kineticCylinder (r₀ / 2) (by positivity)
          (-19 / 8 * r₀ ^ 2, GKEK.Phase.mk 0 0) ⊆ Q (k + 1) ∧
        Q (k + 1) ⊆ Q k ∧ volume (Q k) ≤ (2 : ℝ≥0∞) ^ n * volume (Q (k + 1)) := by
    simpa [Q, α, r₀, n] using hQbounds
  let ζ : ℝ := min 1 (Real.log 210 / (2 * Real.log M))
  have hMgt1 : 1 < M := lt_of_lt_of_le (by norm_num) hMlower
  have hMpos : 0 < M := by linarith
  have hlogM : 0 < Real.log M := Real.log_pos hMgt1
  have hlog210 : 0 < Real.log (210 : ℝ) := Real.log_pos (by norm_num)
  have hζ : 0 < ζ := by
    dsimp [ζ]
    exact lt_min (by norm_num) (div_pos hlog210 (by positivity))
  have hζle : ζ ≤ 1 := by dsimp [ζ]; exact min_le_left _ _
  have hζratio : ζ ≤ Real.log 210 / (2 * Real.log M) := by
    dsimp [ζ]
    exact min_le_right _ _
  have hnpos : 0 < n := by dsimp [n]; omega
  have hζlog : 2 * ζ * Real.log M ≤ Real.log 210 := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 2 * Real.log M)).mp hζratio
    nlinarith
  have hMζ : M ^ (2 * ζ) ≤ 210 := by
    calc
      M ^ (2 * ζ) = Real.exp (Real.log M * (2 * ζ)) :=
        Real.rpow_def_of_pos hMpos (2 * ζ)
      _ ≤ Real.exp (Real.log (210 : ℝ)) := Real.exp_le_exp.mpr (by nlinarith [hζlog])
      _ = 210 := Real.exp_log (by norm_num)
  have hnOne : 1 ≤ n := by dsimp [n]; omega
  have h210pow : (210 : ℝ) ≤ 210 ^ n := by
    calc
      (210 : ℝ) = 210 ^ 1 := by norm_num
      _ ≤ 210 ^ n := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 210) hnOne)
  have hMζBase : M ^ (2 * ζ) ≤ (210 : ℝ) ^ n := hMζ.trans h210pow
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
  let D : ℝ := δ₀ * M ^ (2 * ζ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hDpos : 0 < D := by dsimp [D]; positivity
  let Qone : Set (ℝ × GKEK.Phase d) := Q 1
  let W : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) (1 / 40) (by norm_num)
      (-19 / 8 * (1 / 20 : ℝ) ^ 2, GKEK.Phase.mk 0 0)
  have hQoneExplicit : Qone =
      GKEK.kineticCylinder (d := d) (1 / 20) (by norm_num)
        (-2 * (1 / 20 : ℝ) ^ 2, GKEK.Phase.mk 0 0) := by
    simpa [Qone, r₀] using hQone
  have hWmeas : MeasurableSet W := by
    exact cWeakCylinderMeasurable (d := d) (1 / 40)
      (by norm_num) (-19 / 8 * (1 / 20 : ℝ) ^ 2, GKEK.Phase.mk 0 0)
  have hWopen : W ⊆
      GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0) := by
    simpa [W] using cWeakPastCylinderSubsetUnitOpen (d := d)
  have hWQtwo : W ⊆ Q 2 := by
    have h := (hQbounds' 1 (by norm_num)).1
    convert h using 1
    norm_num [W, r₀]
  have hQtwoOne : Q 2 ⊆ Qone := by
    simpa [Qone] using (hQbounds' 1 (by norm_num)).2.1
  have hWQone : W ⊆ Qone := hWQtwo.trans hQtwoOne
  have hWQ : ∀ k : ℕ, 1 ≤ k → W ⊆ Q k := by
    intro k hk
    by_cases hkone : k = 1
    · simpa [hkone, Qone] using hWQone
    · have hkm1 : 1 ≤ k - 1 := by omega
      have h := (hQbounds' (k - 1) hkm1).1
      have hidx : k - 1 + 1 = k := by omega
      convert h using 1 <;> norm_num [W, r₀, hidx]
  have hQtoQone : ∀ k : ℕ, 1 ≤ k → Q k ⊆ Qone := by
    intro k hk
    induction k with
    | zero => omega
    | succ j ih =>
        by_cases hj : j = 0
        · subst j
          exact Set.Subset.rfl
        · have hjpos : 1 ≤ j := by omega
          have hstep := (hQbounds' j hjpos).2.1
          have hprev := ih hjpos
          simpa only [Nat.succ_eq_add_one, Qone] using hstep.trans hprev
  have hQoneBounded : Bornology.IsBounded Qone := by
    rw [hQoneExplicit]
    exact cWeakQoneBounded (d := d)
  have hQoneTop : volume Qone < ⊤ := hQoneBounded.measure_lt_top
  have hWtop : volume W < ⊤ := (measure_mono hWQone).trans_lt hQoneTop
  let μ : Measure (ℝ × GKEK.Phase d) := volume.restrict W
  let V : ℝ≥0∞ := volume Qone
  have hμtop : μ Set.univ < ⊤ := by
    simpa [μ] using hWtop
  have hVtop : V < ⊤ := by simpa [V] using hQoneTop
  let K : ℝ≥0∞ := ENNReal.ofReal ζ *
    (μ Set.univ * ENNReal.ofReal (M ^ ζ / ζ) +
      (ENNReal.ofReal D * V) * ENNReal.ofReal (M ^ (-ζ) / ζ))
  have hKtop : K < ⊤ := by
    have hlow : μ Set.univ * ENNReal.ofReal (M ^ ζ / ζ) < ⊤ :=
      ENNReal.mul_lt_top hμtop ENNReal.ofReal_lt_top
    have hDV : ENNReal.ofReal D * V < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hVtop
    have hhigh : (ENNReal.ofReal D * V) * ENNReal.ofReal (M ^ (-ζ) / ζ) < ⊤ :=
      ENNReal.mul_lt_top hDV ENNReal.ofReal_lt_top
    have hsum := ENNReal.add_lt_top.mpr ⟨hlow, hhigh⟩
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsum
  let Cnorm : ℝ := Real.rpow (1 + K.toReal) (1 / ζ)
  have hCnorm : 0 < Cnorm := by
    apply Real.rpow_pos_of_pos
    have hKnonneg : 0 ≤ K.toReal := ENNReal.toReal_nonneg
    linarith
  have hQbaseMeas : MeasurableSet
      (GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)) := by
    simpa using cWeakCylinderMeasurable (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)
  have hUopen : IsOpen
      (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)) := by
    exact cWeakUnitOpenCylinderIsOpen (d := d)
  have hUQ : GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) ⊆
      GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0) := by
    exact cWeakOpenCylinderSubsetClosed 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)
  have hWQbase : W ⊆
      GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0) := hWopen.trans hUQ
  have hBaseNonneg : ∀ (h : ℝ × GKEK.Phase d → ℝ),
      (∀ᵐ z ∂volume.restrict
        (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)), 0 ≤ h z) →
      ∀ᵐ z ∂volume.restrict
        (GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)), 0 ≤ h z := by
    intro h hnonneg
    have hbase := ae_imp_of_ae_restrict hnonneg
    have hnotTop : ∀ᵐ z : ℝ × GKEK.Phase d ∂volume, z.1 ≠ 0 := by
      rw [ae_iff]
      simpa using cWeakTimeZeroNull (d := d)
    rw [ae_restrict_iff' hQbaseMeas]
    filter_upwards [hbase, hnotTop] with z hz hztop hzQ
    have hzQ' : z ∈ GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0) := hzQ
    have hz' : z ∈ GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0) := by
      simp only [GKEK.kineticCylinder, GKEK.kineticOpenCylinder,
        GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
        zero_sub, sub_zero, smul_zero] at hzQ' ⊢
      rcases hzQ' with ⟨ht, ht0, hq, hp⟩
      exact ⟨ht, lt_of_le_of_ne ht0 hztop, hq, hp⟩
    exact hz hz'
  have hCore : ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
      (B : ℝ × GKEK.Phase d → GKEK.Pos d)
      (S : ℝ × GKEK.Phase d → ℝ) (h : ℝ × GKEK.Phase d → ℝ),
      CoefficientClass lam Λ A B S →
      IsWeakSupersolution
        (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)) A B (fun _ => 0) h →
      GKEK.IsKineticCylinderH (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0) h →
      (∀ᵐ z ∂volume.restrict
        (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)), 0 ≤ h z) →
      sSup {a : ℝ | ∀ᵐ z ∂volume.restrict
        (GKEK.kineticCylinder (d := d) (1 / 40) (by norm_num)
          (0, GKEK.Phase.mk 0 0)), a ≤ h z} < 1 →
      Real.rpow (∫ z in W, Real.rpow (h z) ζ ∂volume) (1 / ζ) ≤ Cnorm := by
    intro A B S h hcoef hweak hH hnonneg hessinf
    let Qbase : Set (ℝ × GKEK.Phase d) :=
      GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0)
    let U : Set (ℝ × GKEK.Phase d) :=
      GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)
    have hnonnegClosed := hBaseNonneg h hnonneg
    have hcoefZero := cWeakCoefficientClassZero (A := A) (B := B)
      (S := S) (lam := lam) (Λ := Λ) hcoef
    have hclaim := weakHarnackDensityClaim (d := d) hd lam Λ
      A B h hcoefZero hH hweak hnonnegClosed hessinf
    have hTail : ∀ t : ℝ, M ≤ t →
        μ {z | t ≤ h z} ≤
          ENNReal.ofReal D * ENNReal.ofReal (t ^ (-2 * ζ)) * V := by
      intro t ht
      have htOne : 1 ≤ t := le_trans hMgt1.le ht
      obtain ⟨k, hlo, hhi⟩ := exists_nat_pow_near htOne hMgt1
      have hk : 1 ≤ k := by
        by_contra hnot
        have hkzero : k = 0 := by omega
        subst k
        have : t < M := by simpa using hhi
        linarith
      have hdisc := cWeakDiscreteTailBound hMgt1 hζ hMζBase hlo hhi
      have hAkBound : volume (Aₖ h k) ≤
          ENNReal.ofReal (δ₀ * Real.rpow 210 (-(((n * k : ℕ) : ℝ)))) *
            volume (Q k) := by
        have hMchoose : M = Classical.choose
            (weakHarnackParameters (d := d) hd lam Λ) := rfl
        change volume {z | z ∈ Q k ∧ M ^ k ≤ h z} ≤ _
        rw [hMchoose]
        exact hclaim k hk
      have htailSet : {z | t ≤ h z} ≤ᵐ[μ] Aₖ h k := by
        change ∀ᵐ z ∂volume.restrict W, z ∈ {z | t ≤ h z} → z ∈ Aₖ h k
        filter_upwards [ae_restrict_mem hWmeas] with z hzW
        intro htz
        refine ⟨hWQ k hk hzW, ?_⟩
        exact le_trans hlo htz
      have hmeasureAk : μ {z | t ≤ h z} ≤ volume (Aₖ h k) := by
        calc
          μ {z | t ≤ h z} ≤ μ (Aₖ h k) := measure_mono_ae htailSet
          _ ≤ volume (Aₖ h k) := Measure.restrict_apply_le (μ := volume) W (Aₖ h k)
      have hQkVol : volume (Q k) ≤ V := by
        simpa [V, Qone] using measure_mono (hQtoQone k hk)
      have hrealTail : δ₀ * Real.rpow 210 (-(((n * k : ℕ) : ℝ))) ≤
          D * t ^ (-2 * ζ) := by
        calc
          δ₀ * Real.rpow 210 (-(((n * k : ℕ) : ℝ))) ≤
              δ₀ * (M ^ (2 * ζ) * t ^ (-2 * ζ)) :=
                mul_le_mul_of_nonneg_left hdisc (le_of_lt hδ₀)
          _ = D * t ^ (-2 * ζ) := by dsimp [D]; ring
      have hfactor : ENNReal.ofReal
          (δ₀ * Real.rpow 210 (-(((n * k : ℕ) : ℝ)))) ≤
          ENNReal.ofReal D * ENNReal.ofReal (t ^ (-2 * ζ)) := by
        calc
          _ ≤ ENNReal.ofReal (D * t ^ (-2 * ζ)) := ENNReal.ofReal_le_ofReal hrealTail
          _ = _ := ENNReal.ofReal_mul (le_of_lt hDpos)
      calc
        μ {z | t ≤ h z} ≤ volume (Aₖ h k) := hmeasureAk
        _ ≤ ENNReal.ofReal
            (δ₀ * Real.rpow 210 (-(((n * k : ℕ) : ℝ)))) * volume (Q k) := hAkBound
        _ ≤ (ENNReal.ofReal D * ENNReal.ofReal (t ^ (-2 * ζ))) * V := by
          exact mul_le_mul hfactor hQkVol (by positivity) (by positivity)
    rcases hH with ⟨G, hMem, _, _⟩
    have hMemW : MemLp h 2 μ := by
      have h := hMem.restrict W
      rw [Measure.restrict_restrict_of_subset hWQbase] at h
      simpa [μ] using h
    have hmeas : AEMeasurable h μ := hMemW.aestronglyMeasurable.aemeasurable
    have hclosedNonneg : 0 ≤ᵐ[μ] h := by
      have hbase := ae_imp_of_ae_restrict hnonnegClosed
      change ∀ᵐ z ∂volume.restrict W, 0 ≤ h z
      rw [ae_restrict_iff' hWmeas]
      filter_upwards [hbase] with z hz hzW
      exact hz (hWQbase hzW)
    have hLayer := cWeakLayercakeEstimate μ h ζ M D V hζ hMpos hD
      hμtop hVtop hclosedNonneg hmeas hTail
    have hpowerNonneg : 0 ≤ᵐ[μ] fun z => Real.rpow (h z) ζ :=
      hclosedNonneg.mono fun _ hz => Real.rpow_nonneg hz ζ
    have hpowerMeas : AEStronglyMeasurable (fun z => Real.rpow (h z) ζ) μ :=
      (Real.continuous_rpow_const hζ.le).comp_aestronglyMeasurable
        hMemW.aestronglyMeasurable
    have hIntegralNonneg : 0 ≤ ∫ z in W, Real.rpow (h z) ζ ∂volume :=
      integral_nonneg_of_ae hpowerNonneg
    have hIntegralEqReal : (∫ z in W, Real.rpow (h z) ζ ∂volume) =
        (∫⁻ z, ENNReal.ofReal (Real.rpow (h z) ζ) ∂μ).toReal := by
      simpa [μ] using integral_eq_lintegral_of_nonneg_ae hpowerNonneg hpowerMeas
    have hIntegralLe : (∫ z in W, Real.rpow (h z) ζ ∂volume) ≤ 1 + K.toReal := by
      rw [hIntegralEqReal]
      have htoReal := ENNReal.toReal_mono hKtop.ne hLayer
      have hKnonneg : 0 ≤ K.toReal := ENNReal.toReal_nonneg
      linarith
    have hMoment : Real.rpow (∫ z in W, Real.rpow (h z) ζ ∂volume) (1 / ζ) ≤
        Real.rpow (1 + K.toReal) (1 / ζ) :=
      Real.rpow_le_rpow hIntegralNonneg hIntegralLe (by positivity : 0 ≤ 1 / ζ)
    simpa [Cnorm] using hMoment
  refine ⟨ζ, Cnorm, hζ, hζle, hCnorm, ?_⟩
  intro A B S f hcoef hf hH hfnonneg
  have hUpos : ∀ᵐ z ∂volume.restrict
        (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)), 0 ≤ f z := by
      have hbase := ae_imp_of_ae_restrict hfnonneg
      rw [ae_restrict_iff' hUopen.measurableSet]
      filter_upwards [hbase] with z hz hzu
      exact hz (hUQ hzu)
  have hcore : ∀ h : ℝ × GKEK.Phase d → ℝ,
        IsWeakSupersolution
          (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
            (0, GKEK.Phase.mk 0 0)) A B (fun _ => 0) h →
        GKEK.IsKineticCylinderH (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0) h →
        (∀ᵐ z ∂volume.restrict
          (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
            (0, GKEK.Phase.mk 0 0)), 0 ≤ h z) →
        sSup {a : ℝ | ∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder (d := d) (1 / 40) (by norm_num)
            (0, GKEK.Phase.mk 0 0)), a ≤ h z} < 1 →
        Real.rpow (∫ z in GKEK.kineticCylinder (d := d) (1 / 40) (by norm_num)
          (-19 / 8 * (1 / 20 : ℝ) ^ 2, GKEK.Phase.mk 0 0),
          Real.rpow (h z) ζ ∂volume) (1 / ζ) ≤ Cnorm := by
    intro h hweak hHh hnonneg hessinf
    have h := hCore A B S h hcoef hweak hHh hnonneg hessinf
    simpa [W, r₀] using h
  have hred := normalizedWeakHarnackReduction (d := d) lam Λ ζ hζ hζle
    Cnorm hCnorm A B S hcoef hcore f hf hH hUpos
  have hfinal := (hred 1 (by norm_num)).2.2.2
  dsimp only
  simpa only [show (1 / 20 : ℝ) / 2 = 1 / 40 by norm_num] using hfinal

end GKEK.Internal.Regularity

end
