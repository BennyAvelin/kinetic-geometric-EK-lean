/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrThmA

/-! # The manuscript local upper-bound interface -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace GKEK.Internal.Regularity

private theorem localUpperCylinderMeasurableSet {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    MeasurableSet (GKEK.kineticCylinder r hr z₀) := by
  simp only [GKEK.kineticCylinder, Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
        (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))

private theorem localUpperOpenCylinderIsOpen {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    IsOpen (GKEK.kineticOpenCylinder r hr z₀) := by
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
  have hqv : Continuous fun z : ℝ × GKEK.Phase d =>
      z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p := by
    exact hq.sub continuous_const |>.sub
      ((continuous_fst.sub continuous_const).smul continuous_const)
  have hqnorm : Continuous fun z : ℝ × GKEK.Phase d =>
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ := continuous_norm.comp hqv
  have hpv : Continuous fun z : ℝ × GKEK.Phase d => z.2.p - z₀.2.p :=
    hp.sub continuous_const
  exact htime₁.inter (htime₂.inter
    ((isOpen_lt hqnorm continuous_const).inter
      (isOpen_lt (continuous_norm.comp hpv) continuous_const)))

private theorem localUpperCylinderRadiusMono {d : ℕ} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R)
    (z₀ : ℝ × GKEK.Phase d) :
    GKEK.kineticCylinder r hr z₀ ⊆ GKEK.kineticCylinder R hR z₀ := by
  have hsq : r ^ 2 ≤ R ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hrR) (add_nonneg hr.le hR.le)]
  have hcube : r ^ 3 ≤ R ^ 3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hrR)
      (add_nonneg (sq_nonneg R) (add_nonneg (mul_nonneg hR.le hr.le) (sq_nonneg r)))]
  intro z hz
  simp only [GKEK.kineticCylinder, Set.mem_ofPred_eq] at hz ⊢
  rcases hz with ⟨ht, htTop, hq, hp⟩
  exact ⟨by nlinarith, htTop, hq.trans_le hcube, hp.trans_le hrR⟩

open Classical in
/-- **The local upper bound on strict backward cylinder pairs**. For each strict concentric pair,
one structural constant controls the local upper bound at every center. The drift is replaced by a
measurable representative on the outer cylinder, extended by zero, and Theorem A is applied after
the kinetic pullback to unit radius. -/
theorem localUpperInterface {d : ℕ} (hd : 0 < d) (lam Λ : ℝ) (r R : ℝ)
    (hr : 0 < r) (hR : r < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ z₀ : ℝ × GKEK.Phase d,
      ∀ (γ ε : ℝ) (B : ℝ × GKEK.Phase d → GKEK.Pos d)
        (f : ℝ × GKEK.Phase d → ℝ),
        (hlam : 0 < lam) → (hscale : lam ≤ γ * ε ∧ γ * ε ≤ Λ) →
        GKEK.IsKineticCylinderH R (lt_trans hr hR) z₀ f →
        GKEK.IsKineticCylinderUpperBoundSubsolution R (lt_trans hr hR) z₀ γ ε B f →
        (∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder R (lt_trans hr hR) z₀), ‖B z‖ ≤ Λ) →
        (∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder R (lt_trans hr hR) z₀), 0 ≤ f z) →
        let QR : Set (ℝ × GKEK.Phase d) :=
          GKEK.kineticCylinder R (lt_trans hr hR) z₀
        ∃ Bversion : ℝ × GKEK.Phase d → GKEK.Pos d,
          Measurable Bversion ∧ (∀ᵐ z ∂volume.restrict QR, Bversion z = B z) ∧
          let Bglobal : ℝ × GKEK.Phase d → GKEK.Pos d :=
            fun z => if z ∈ QR then Bversion z else 0
          Measurable Bglobal ∧
            GKEK.Internal.Regularity.CoefficientClass lam Λ
              (fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d))
              Bglobal (fun _ => 0) ∧
            GKEK.IsWeakSubsolution
              (GKEK.kineticOpenCylinder R (lt_trans hr hR) z₀)
              (fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d))
              Bglobal (fun _ => 0) f ∧
            ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr z₀),
              f z ≤ C * (eLpNorm f 2 (volume.restrict QR)).toReal := by
  have hRpos : 0 < R := lt_trans hr hR
  have hratio : 0 < r / R := div_pos hr hRpos
  have hratioR : r / R < 1 := (div_lt_one hRpos).2 hR
  let Λ' : ℝ := max Λ (R * Λ)
  obtain ⟨C₀, hC₀, hA⟩ :=
    localUpperBound (d := d) hd lam Λ' (r / R) 1 2 hratio hratioR le_rfl (by norm_num)
  refine ⟨C₀ * R ^ (-(2 * (d : ℝ) + 1)), by positivity, ?_⟩
  intro z₀ γ ε B f hlam hscale hH hupper hBbound hnonneg
  have hΛpos : 0 < Λ := lt_of_lt_of_le hlam (le_trans hscale.1 hscale.2)
  dsimp only
  let QR : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder R (lt_trans hr hR) z₀
  let U : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder R (lt_trans hr hR) z₀
  let A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d :=
    fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d)
  let S : ℝ × GKEK.Phase d → ℝ := fun _ => 0
  have hQRmeas : MeasurableSet QR := by
    exact localUpperCylinderMeasurableSet R (lt_trans hr hR) z₀
  have hUopen : IsOpen U := localUpperOpenCylinderIsOpen R (lt_trans hr hR) z₀
  have hUmeas : MeasurableSet U := hUopen.measurableSet
  have hUQR : U ⊆ QR := by
    intro z hz
    simp only [U, QR, GKEK.kineticOpenCylinder, GKEK.kineticCylinder,
      Set.mem_ofPred_eq] at hz ⊢
    exact ⟨hz.1, le_of_lt hz.2.1, hz.2.2.1, hz.2.2.2⟩
  rcases hupper with ⟨_, G, hweakG, _, _, hBmem, _⟩
  have hBaemeas : AEMeasurable B (volume.restrict QR) := hBmem.aemeasurable
  obtain ⟨Bversion, hBmeas, -, hBversion⟩ :=
    hBaemeas.exists_ae_eq_range_subset (t := Set.univ)
      (Filter.Eventually.of_forall fun _ => Set.mem_univ _) ⟨0, Set.mem_univ _⟩
  have hBversionEq : Bversion =ᵐ[volume.restrict QR] B := hBversion.symm
  have hBversion' : ∀ᵐ z ∂volume, z ∈ QR → Bversion z = B z := by
    change (∀ᵐ z ∂volume.restrict QR, Bversion z = B z) at hBversionEq
    rw [ae_restrict_iff' hQRmeas] at hBversionEq
    exact hBversionEq
  let Bglobal : ℝ × GKEK.Phase d → GKEK.Pos d :=
    fun z => if z ∈ QR then Bversion z else 0
  have hBglobalMeas : Measurable Bglobal := by
    change Measurable (fun z => if z ∈ QR then Bversion z else 0)
    exact Measurable.ite hQRmeas hBmeas measurable_const
  have hBglobalBound : ∀ᵐ z ∂volume, ‖Bglobal z‖ ≤ Λ := by
    have hBbound' : ∀ᵐ z ∂volume, z ∈ QR → ‖B z‖ ≤ Λ := by
      rw [ae_restrict_iff' hQRmeas] at hBbound
      exact hBbound
    filter_upwards [hBversion', hBbound'] with z hversion hbound
    by_cases hz : z ∈ QR
    · have hBz : Bglobal z = Bversion z := by simp [Bglobal, hz]
      rw [hBz, hversion hz]
      exact hbound hz
    · have hBz : Bglobal z = 0 := by simp [Bglobal, hz]
      rw [hBz]
      simpa using le_of_lt hΛpos
  have hcoef : CoefficientClass lam Λ A Bglobal S := by
    refine ⟨hlam, hscale.1.trans hscale.2,
      measurable_const, hBglobalMeas, measurable_const, ?_, ?_⟩
    · filter_upwards [hBglobalBound] with z hBz
      refine ⟨?_, ?_⟩
      · intro ξ η
        simp [A, real_inner_smul_left, real_inner_smul_right]
      · refine ⟨?_, hBz⟩
        intro ξ
        simp only [A, smul_apply, ContinuousLinearMap.id_apply,
          real_inner_smul_left, real_inner_self_eq_norm_sq]
        constructor
        · exact mul_le_mul_of_nonneg_right hscale.1 (sq_nonneg ‖ξ‖)
        · exact mul_le_mul_of_nonneg_right hscale.2 (sq_nonneg ‖ξ‖)
    · simp [GKEK.EssentiallyBoundedOn, S] 
  have hpair : ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ U →
      (∀ z, 0 ≤ φ z) →
      (∫ z in U, (inner ℝ (Bglobal z) (G z) + S z) * φ z ∂volume) =
        (∫ z in U, (inner ℝ (B z) (G z) + S z) * φ z ∂volume) := by
    intro φ hφ hφsupp hφnonneg
    apply setIntegral_congr_ae hUmeas
    filter_upwards [hBversion'] with z hz
    intro hzU
    have hzQR := hUQR hzU
    have hBz : Bglobal z = B z := by
      simp [Bglobal, hzQR, hz hzQR]
    simp only [hBz, S, add_zero]
  have hweak : GKEK.IsWeakSubsolution U A Bglobal S f := by
    refine ⟨G, ⟨hweakG.1, ?_⟩⟩
    intro φ hφ hφsupp hφnonnegφ
    have hOld := hweakG.2 φ hφ hφsupp hφnonnegφ
    rw [hpair φ hφ hφsupp hφnonnegφ]
    exact hOld
  let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    GKEK.kolmogorovMul z₀ (GKEK.kineticDilation R hRpos z)
  let Bρ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => R • Bglobal (Φ z)
  let fρ : ℝ × GKEK.Phase d → ℝ := fun z => f (Φ z)
  have hpull := kineticPullback lam Λ R hRpos z₀ A Bglobal S f hcoef hH
  have hcoefρ := hpull.2.2.1
  have hweakEq := hpull.2.2.2.1
  have hHρ := hpull.2.2.2.2.2.2.1
  have hnormEq := hpull.2.2.2.2.2.2.2.2.2.1
  have hscaleFacts := hpull.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hcoefρ' : CoefficientClass lam Λ' A Bρ S := by
    simpa [Λ', A, Bρ, Φ, S] using hcoefρ
  have hweakρ : GKEK.IsWeakSubsolution
      (GKEK.kineticOpenCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0))
      A Bρ S fρ := by
    simpa [A, Bρ, fρ, Φ, S] using hweakEq.mp hweak
  have hHρ' : GKEK.IsKineticCylinderH 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) fρ := by
    simpa [fρ, Φ] using hHρ
  have hfρMem : MemLp fρ 2
      (volume.restrict (GKEK.kineticCylinder 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0))) := (Exists.choose_spec hHρ').1
  have hnormTop : eLpNorm fρ 2
      (volume.restrict (GKEK.kineticCylinder 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0))) ≠ ∞ := hfρMem.eLpNorm_lt_top.ne
  have houterLevels := hscaleFacts R hRpos le_rfl
  rcases houterLevels with ⟨_, _, _, _, _, _, _, houterBounds⟩
  have hnonnegρ : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0)), 0 ≤ fρ z := by
    have hnonnegR := ((houterBounds 0).2 0).mp (by simpa [QR] using hnonneg)
    simpa [fρ, Φ, div_self (ne_of_gt hRpos)] using hnonnegR
  have hweakρ' : GKEK.IsWeakSubsolution
      (GKEK.kineticOpenCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0))
      (fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d)) Bρ
      (fun _ => 0) fρ := by
    simpa [A, S] using hweakρ
  have hAρ := hA (0, GKEK.Phase.mk 0 0)
      (fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d)) Bρ
      (fun _ => 0) fρ hcoefρ' hHρ' hweakρ' hnonnegρ
  have hAreal : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder (r / R) hratio (0, GKEK.Phase.mk 0 0)),
      fρ z ≤ C₀ * (eLpNorm fρ 2
        (volume.restrict (GKEK.kineticCylinder 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)))).toReal := by
    have hinnerNonneg : ∀ᵐ z ∂volume.restrict
        (GKEK.kineticCylinder (r / R) hratio (0, GKEK.Phase.mk 0 0)), 0 ≤ fρ z := by
      have hQouterMeas : MeasurableSet
          (GKEK.kineticCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0)) :=
        localUpperCylinderMeasurableSet (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)
      have hQinnerMeas : MeasurableSet
          (GKEK.kineticCylinder (r / R) hratio (0, GKEK.Phase.mk 0 0)) :=
        localUpperCylinderMeasurableSet (d := d) (r / R) hratio
          (0, GKEK.Phase.mk 0 0)
      have hQsubset : GKEK.kineticCylinder (r / R) hratio
          (0, GKEK.Phase.mk 0 0) ⊆
          GKEK.kineticCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0) :=
        localUpperCylinderRadiusMono (d := d) hratio (by norm_num) hratioR.le
          (0, GKEK.Phase.mk 0 0)
      have hnonnegAmbient := (ae_restrict_iff' hQouterMeas).mp hnonnegρ
      apply (ae_restrict_iff' hQinnerMeas).mpr
      filter_upwards [hnonnegAmbient] with z hz
      intro hzinner
      exact hz (hQsubset hzinner)
    filter_upwards [hAρ, hinnerNonneg] with z hz hnonnegz
    have hENN : ENNReal.ofReal (fρ z) ≤
        ENNReal.ofReal C₀ * eLpNorm fρ 2
          (volume.restrict (GKEK.kineticCylinder 1 (by norm_num)
            (0, GKEK.Phase.mk 0 0))) := by
      simpa [S, hnonnegz] using hz
    have hreal := (ENNReal.ofReal_le_iff_le_toReal
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hnormTop)).mp hENN
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₀.le] using hreal
  have hinnerBounds := hscaleFacts r hr hR.le
  rcases hinnerBounds with ⟨_, _, _, _, _, _, _, hinnerLevels⟩
  have hArealOrig : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr z₀),
      f z ≤ C₀ * (eLpNorm fρ 2
        (volume.restrict (GKEK.kineticCylinder 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)))).toReal := by
    exact (hinnerLevels _).1.mpr (by simpa [fρ, Φ] using hAreal)
  have hnormEq' : (eLpNorm fρ 2
      (volume.restrict (GKEK.kineticCylinder 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)))).toReal =
        R ^ (-(2 * (d : ℝ) + 1)) *
          (eLpNorm f 2 (volume.restrict QR)).toReal := by
    simpa [QR, fρ, Φ] using hnormEq
  have hconst : C₀ * (eLpNorm fρ 2
      (volume.restrict (GKEK.kineticCylinder 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)))).toReal =
      (C₀ * R ^ (-(2 * (d : ℝ) + 1))) *
        (eLpNorm f 2 (volume.restrict QR)).toReal := by
    rw [hnormEq']
    ring
  refine ⟨Bversion, hBmeas, ?_, ?_⟩
  · change (∀ᵐ z ∂volume.restrict QR, Bversion z = B z)
    exact hBversionEq
  · refine ⟨?_, ?_⟩
    · simpa [Bglobal, QR] using hBglobalMeas
    · refine ⟨?_, ?_⟩
      · simpa [A, S, Bglobal, QR] using hcoef
      · refine ⟨?_, ?_⟩
        · simpa [U, A, S, Bglobal, QR] using hweak
        · simpa [hconst] using hArealOrig

end GKEK.Internal.Regularity
