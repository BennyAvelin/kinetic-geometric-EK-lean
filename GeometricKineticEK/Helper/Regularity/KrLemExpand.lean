/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrSecSettingPullback
public import GeometricKineticEK.Helper.Regularity.KrSecSettingFluxOperations
public import GeometricKineticEK.Helper.Regularity.KrThmD

/-! # Expansion of positivity -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace GKEK.Internal.Regularity

private instance instKrLemExpandTimePhaseBoundedSMul {d : ℕ} :
    IsBoundedSMul ℝ (ℝ × GKEK.Phase d) :=
  IsBoundedSMul.of_norm_smul_le (fun r z => norm_smul_le r z)

private instance instKrLemExpandTimePhaseContinuousSMul {d : ℕ} :
    ContinuousSMul ℝ (ℝ × GKEK.Phase d) := IsBoundedSMul.continuousSMul

private instance instKrLemExpandTimePhaseHaar {d : ℕ} :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × GKEK.Phase d)) := by
  rw [Measure.volume_eq_prod]
  exact Measure.prod.instIsAddHaarMeasure _ _

private theorem krLemExpandCylinderMeasurableSet {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    MeasurableSet (GKEK.kineticCylinder r hr z₀) := by
  simp only [GKEK.kineticCylinder, Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
        (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))

private theorem krLemExpandCylinderMono {d : ℕ} {r R : ℝ} (hr : 0 < r)
    (hR : 0 < R) (hrR : r ≤ R) (w : ℝ × GKEK.Phase d) :
    GKEK.kineticCylinder r hr w ⊆ GKEK.kineticCylinder R hR w := by
  have hr2 : r ^ 2 ≤ R ^ 2 := by gcongr
  have hr3 : r ^ 3 ≤ R ^ 3 := by gcongr
  intro z hz
  simp only [GKEK.kineticCylinder, Set.mem_ofPred_eq] at hz ⊢
  rcases hz with ⟨ht, htop, hq, hp⟩
  exact ⟨by linarith, htop, lt_of_lt_of_le hq hr3, lt_of_lt_of_le hp hrR⟩

private theorem krLemExpandPastSubsetOuter {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (w : ℝ × GKEK.Phase d) :
    GKEK.kineticCylinder ρ hρ
      (GKEK.kolmogorovMul w (-2 * ρ ^ 2, GKEK.Phase.mk 0 0)) ⊆
    GKEK.kineticCylinder (20 * ρ) (by positivity) w := by
  have htime : (GKEK.kolmogorovMul w
      (-2 * ρ ^ 2, GKEK.Phase.mk 0 0)).1 = w.1 - 2 * ρ ^ 2 := by
    simp [GKEK.kolmogorovMul]
    ring
  have hq : (GKEK.kolmogorovMul w
      (-2 * ρ ^ 2, GKEK.Phase.mk 0 0)).2.q = w.2.q - (2 * ρ ^ 2) • w.2.p := by
    simp [GKEK.kolmogorovMul, GKEK.Phase.mk, GKEK.Phase.q]
    module
  have hp : (GKEK.kolmogorovMul w
      (-2 * ρ ^ 2, GKEK.Phase.mk 0 0)).2.p = w.2.p := by
    simp [GKEK.kolmogorovMul, GKEK.Phase.mk, GKEK.Phase.p]
  have hR2 : ρ ^ 2 ≤ (20 * ρ) ^ 2 := by nlinarith [sq_nonneg ρ]
  have hR3 : ρ ^ 3 ≤ (20 * ρ) ^ 3 := by nlinarith [sq_nonneg ρ, hρ]
  have hR : ρ ≤ 20 * ρ := by linarith
  intro z hz
  simp only [GKEK.kineticCylinder, Set.mem_ofPred_eq] at hz ⊢
  rw [htime, hq, hp] at hz
  rcases hz with ⟨ht, htop, hqz, hpz⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · linarith
  · have hcancel : z.2.q - (w.2.q - (2 * ρ ^ 2) • w.2.p) -
        (z.1 - (w.1 - 2 * ρ ^ 2)) • w.2.p =
        z.2.q - w.2.q - (z.1 - w.1) • w.2.p := by module
    rw [← hcancel]
    exact lt_of_lt_of_le hqz hR3
  · exact lt_of_lt_of_le hpz hR

private theorem krLemExpandPastCylinderPreimage {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (w : ℝ × GKEK.Phase d) :
    (fun z => GKEK.kolmogorovMul w
      (GKEK.kineticDilation (20 * ρ) (by positivity) z)) ⁻¹'
      GKEK.kineticCylinder ρ hρ
        (GKEK.kolmogorovMul w (-2 * ρ ^ 2, GKEK.Phase.mk 0 0)) =
      GKEK.kineticCylinder (d := d) (1 / 20) (by norm_num)
        (-2 * (1 / 20 : ℝ) ^ 2, GKEK.Phase.mk 0 0) := by
  let R : ℝ := 20 * ρ
  have hR : 0 < R := by dsimp [R]; positivity
  have hR2 : R ^ 2 = 400 * ρ ^ 2 := by dsimp [R]; ring
  have hR3 : R ^ 3 = 8000 * ρ ^ 3 := by dsimp [R]; ring
  have hqscale : ρ ^ 3 / R ^ 3 = (1 / 20 : ℝ) ^ 3 := by
    rw [hR3]
    field_simp [ne_of_gt hρ]
    ring
  have hpscale : ρ / R = (1 / 20 : ℝ) := by
    dsimp [R]
    field_simp [ne_of_gt hρ]
  have htlo : (-3 * ρ ^ 2) / R ^ 2 = -(3 / 400 : ℝ) := by
    rw [hR2]
    field_simp [ne_of_gt hρ]
  have hthi : (-2 * ρ ^ 2) / R ^ 2 = -(1 / 200 : ℝ) := by
    rw [hR2]
    field_simp [ne_of_gt hρ]
    norm_num
  ext z
  simp only [Set.mem_preimage, GKEK.kineticCylinder, Set.mem_ofPred_eq,
    GKEK.kolmogorovMul, GKEK.kineticDilation, GKEK.Phase.mk,
    GKEK.Phase.q, GKEK.Phase.p]
  have hqcoord :
      WithLp.fst w.2 + (20 * ρ) ^ 3 • WithLp.fst z.2 +
          ((20 * ρ) ^ 2 * z.1) • WithLp.snd w.2 -
          (WithLp.fst w.2 + (-2 * ρ ^ 2) • WithLp.snd w.2) -
          ((20 * ρ) ^ 2 * z.1 + 2 * ρ ^ 2) • WithLp.snd w.2 =
        (20 * ρ) ^ 3 • WithLp.fst z.2 := by
    module
  have hpcoord :
      WithLp.snd w.2 + (20 * ρ) • WithLp.snd z.2 - WithLp.snd w.2 =
        (20 * ρ) • WithLp.snd z.2 := by module
  simp only [WithLp.fst, WithLp.snd] at hqcoord hpcoord
  apply Iff.intro
  · intro h
    rcases h with ⟨ht, htop, hq, hp⟩
    have hq0 : ‖R ^ 3 • WithLp.fst z.2‖ < ρ ^ 3 := by
      have hq' := hq
      rw [show w.1 + (20 * ρ) ^ 2 * z.1 - (w.1 + -2 * ρ ^ 2) =
          (20 * ρ) ^ 2 * z.1 + 2 * ρ ^ 2 by ring] at hq'
      simp only [add_zero] at hq'
      rw [hqcoord] at hq'
      simpa [R] using hq'
    have hp0 : ‖R • WithLp.snd z.2‖ < ρ := by
      have hp' := hp
      simp only [add_zero] at hp'
      rw [hpcoord] at hp'
      simpa [R] using hp'
    have hqNorm : ‖R ^ 3 • WithLp.fst z.2‖ = R ^ 3 * ‖WithLp.fst z.2‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hR 3)]
    have hpNorm : ‖R • WithLp.snd z.2‖ = R * ‖WithLp.snd z.2‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have htime : -3 * ρ ^ 2 < R ^ 2 * z.1 := by
        change w.1 + -2 * ρ ^ 2 - ρ ^ 2 < w.1 + (20 * ρ) ^ 2 * z.1 at ht
        linarith
      have h := (div_lt_iff₀ (pow_pos hR 2)).2 (by simpa [mul_comm] using htime)
      rw [hR2] at h
      field_simp [ne_of_gt hρ] at h
      norm_num [pow_two] at h ⊢
      nlinarith
    · have htime : R ^ 2 * z.1 ≤ -2 * ρ ^ 2 := by
        change w.1 + (20 * ρ) ^ 2 * z.1 ≤ w.1 + -2 * ρ ^ 2 at htop
        linarith
      have h := (le_div_iff₀ (pow_pos hR 2)).2 (by simpa [mul_comm] using htime)
      rw [hR2] at h
      field_simp [ne_of_gt hρ] at h
      norm_num [pow_two] at h ⊢
      nlinarith
    · rw [hqNorm] at hq0
      have hqdiv : ‖WithLp.fst z.2‖ < ρ ^ 3 / R ^ 3 :=
        (lt_div_iff₀ (pow_pos hR 3)).2 (by simpa [mul_comm] using hq0)
      simpa [hqscale] using hqdiv
    · rw [hpNorm] at hp0
      have hpdiv : ‖WithLp.snd z.2‖ < ρ / R :=
        (lt_div_iff₀ hR).2 (by simpa [mul_comm] using hp0)
      simpa [hpscale] using hpdiv
  · intro h
    rcases h with ⟨ht, htop, hq, hp⟩
    have hq' : ‖WithLp.fst z.2‖ < (1 / 20 : ℝ) ^ 3 := by
      simpa only [WithLp.fst, smul_zero, sub_zero] using hq
    have hp' : ‖WithLp.snd z.2‖ < (1 / 20 : ℝ) := by
      simpa only [WithLp.snd, sub_zero] using hp
    have hq0 : ‖R ^ 3 • WithLp.fst z.2‖ < ρ ^ 3 := by
      have hqdiv : ‖WithLp.fst z.2‖ < ρ ^ 3 / R ^ 3 := by
        simpa [hqscale] using hq'
      have hqmul := (lt_div_iff₀ (pow_pos hR 3)).mp hqdiv
      have hqNorm : ‖R ^ 3 • WithLp.fst z.2‖ = R ^ 3 * ‖WithLp.fst z.2‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hR 3)]
      rw [hqNorm]
      simpa [mul_comm] using hqmul
    have hp0 : ‖R • WithLp.snd z.2‖ < ρ := by
      have hpdiv : ‖WithLp.snd z.2‖ < ρ / R := by simpa [hpscale] using hp'
      have hpmul := (lt_div_iff₀ hR).mp hpdiv
      have hpNorm : ‖R • WithLp.snd z.2‖ = R * ‖WithLp.snd z.2‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      rw [hpNorm]
      simpa [mul_comm] using hpmul
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hdiv : (-3 * ρ ^ 2) / R ^ 2 < z.1 := by
        rw [htlo]
        norm_num [pow_two] at ht ⊢
        linarith
      have h := (div_lt_iff₀ (pow_pos hR 2)).mp hdiv
      change w.1 + -2 * ρ ^ 2 - ρ ^ 2 < w.1 + (20 * ρ) ^ 2 * z.1
      linarith [by simpa [mul_comm] using h]
    · have hdiv : (-2 * ρ ^ 2) / R ^ 2 ≥ z.1 := by
        rw [hthi]
        norm_num [pow_two] at htop ⊢
        linarith
      have h := (le_div_iff₀ (pow_pos hR 2)).mp hdiv
      change w.1 + (20 * ρ) ^ 2 * z.1 ≤ w.1 + -2 * ρ ^ 2
      linarith [by simpa [mul_comm] using h]
    · rw [show w.1 + (20 * ρ) ^ 2 * z.1 - (w.1 + -2 * ρ ^ 2) =
          (20 * ρ) ^ 2 * z.1 + 2 * ρ ^ 2 by ring]
      simp only [add_zero]
      rw [hqcoord]
      simpa only [WithLp.fst, R] using hq0
    · simp only [add_zero]
      rw [hpcoord]
      simpa only [WithLp.snd, R] using hp0

private def krLemExpandPInjection {d : ℕ} :
    GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm :
      GKEK.Pos d × GKEK.Pos d →L[ℝ] GKEK.Phase d).comp
    (ContinuousLinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))

private theorem krLemExpandPhaseMkAdd {d : ℕ} (q₁ q₂ p₁ p₂ : GKEK.Pos d) :
    GKEK.Phase.mk (q₁ + q₂) (p₁ + p₂) =
      GKEK.Phase.mk q₁ p₁ + GKEK.Phase.mk q₂ p₂ := by
  apply WithLp.ofLp_injective
  simp [GKEK.Phase.mk, WithLp.ofLp_add]

private theorem krLemExpandPInjectionApply {d : ℕ} (p : GKEK.Pos d) :
    krLemExpandPInjection p = GKEK.Phase.mk 0 p := by
  simp [krLemExpandPInjection, GKEK.Phase.mk]

private theorem krLemExpandPInjectionAdd {d : ℕ} (q p : GKEK.Pos d) :
    krLemExpandPInjection p + GKEK.Phase.mk q 0 = GKEK.Phase.mk q p := by
  rw [krLemExpandPInjectionApply, ← krLemExpandPhaseMkAdd]
  simp

private def krLemExpandPDirection {d : ℕ} (i : Fin d) : ℝ × GKEK.Phase d :=
  (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))

private theorem krLemExpandAffineFDeriv {E F G : Type*}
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

private theorem krLemExpandMomentumPartialFDeriv {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (i : Fin d) (z : ℝ × GKEK.Phase d) :
    GKEK.spacetimeMomentumPartial φ i z =
      fderiv ℝ φ z (krLemExpandPDirection i) := by
  let pL : GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) :=
    (0 : GKEK.Pos d →L[ℝ] ℝ).prod krLemExpandPInjection
  let a : ℝ × GKEK.Phase d := (z.1, GKEK.Phase.mk z.2.q 0)
  have hmap (p : GKEK.Pos d) : pL p + a = (z.1, GKEK.Phase.mk z.2.q p) := by
    ext
    · simp [pL, a]
    · change krLemExpandPInjection p + GKEK.Phase.mk z.2.q 0 = _
      exact krLemExpandPInjectionAdd z.2.q p
  have hphase : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
    change WithLp.toLp 2 (WithLp.ofLp z.2) = z.2
    exact WithLp.toLp_ofLp 2 z.2
  have hpoint : pL z.2.p + a = z := by rw [hmap, hphase]
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  let slice : GKEK.Pos d → ℝ := fun p => φ (z.1, GKEK.Phase.mk z.2.q p)
  have hslice : (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) =
      fun p => φ (pL p + a) := by
    funext p
    rw [hmap]
  have hcomp := krLemExpandAffineFDeriv φ pL a z.2.p
    (EuclideanSpace.single i 1) (by rw [hpoint]; exact hφd z)
  have hpartial : GKEK.spacetimeMomentumPartial φ i z =
      fderiv ℝ slice z.2.p (EuclideanSpace.single i 1) := rfl
  calc
    GKEK.spacetimeMomentumPartial φ i z =
        fderiv ℝ slice z.2.p (EuclideanSpace.single i 1) := hpartial
    _ = fderiv ℝ (fun p : GKEK.Pos d => φ (pL p + a)) z.2.p
          (EuclideanSpace.single i 1) := by
      change fderiv ℝ (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p))
        z.2.p (EuclideanSpace.single i 1) = _
      rw [hslice]
    _ = fderiv ℝ φ z (krLemExpandPDirection i) := by
      rw [hcomp, hpoint]
      simp [pL, krLemExpandPDirection, krLemExpandPInjection,
        GKEK.Phase.mk]

private theorem krLemExpandMomentumPartialContinuousCompact {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (i : Fin d) :
    Continuous (fun z => GKEK.spacetimeMomentumPartial φ i z) ∧
      HasCompactSupport (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
  have hcont : Continuous (fun z : ℝ × GKEK.Phase d =>
      fderiv ℝ φ z (krLemExpandPDirection i)) :=
    (hφ.1.continuous_fderiv_apply (by norm_num)).comp
      (continuous_id.prodMk continuous_const)
  have hpartialCont : Continuous (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
    convert hcont using 1
    funext z
    exact krLemExpandMomentumPartialFDeriv φ hφ.1 i z
  have hpartialCs : HasCompactSupport (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
    apply HasCompactSupport.of_support_subset_isCompact hφ.2
    intro z hz
    by_contra hzK
    have hzero : GKEK.spacetimeMomentumPartial φ i z = 0 := by
      rw [krLemExpandMomentumPartialFDeriv φ hφ.1 i z]
      rw [fderiv_of_notMem_tsupport ℝ hzK]
      simp
    have hne : GKEK.spacetimeMomentumPartial φ i z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne hzero
  exact ⟨hpartialCont, hpartialCs⟩

private theorem krLemExpandMomentumPartialSupport {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (i : Fin d) :
    tsupport (fun z => GKEK.spacetimeMomentumPartial φ i z) ⊆ tsupport φ := by
  have hfun : (fun z => GKEK.spacetimeMomentumPartial φ i z) =
      fun z => fderiv ℝ φ z (krLemExpandPDirection i) := by
    funext z
    exact krLemExpandMomentumPartialFDeriv φ hφ.1 i z
  rw [hfun]
  exact tsupport_fderiv_apply_subset ℝ (krLemExpandPDirection i)

private theorem krLemExpandConstantMomentumPartialIntegral {d : ℕ}
    (c : ℝ) (φ : ℝ × GKEK.Phase d → ℝ)
    (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) (i : Fin d) :
    ∫ z, c * GKEK.spacetimeMomentumPartial φ i z ∂volume = 0 := by
  have hparts := TauCeti.integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport
    (E := ℝ × GKEK.Phase d) (μ := (volume : Measure (ℝ × GKEK.Phase d)))
    (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := fun _ : ℝ × GKEK.Phase d => c) (g := φ)
    (fun _ _ => contDiff_const.contDiffAt)
    (hφ.1.of_le (by norm_num)) hφ.2 (krLemExpandPDirection i)
  have hzero (z : ℝ × GKEK.Phase d) :
      fderiv ℝ (fun _ : ℝ × GKEK.Phase d => c) z (krLemExpandPDirection i) = 0 := by
    simp
  calc
    (∫ z, c * GKEK.spacetimeMomentumPartial φ i z ∂volume) =
        ∫ z, c * fderiv ℝ φ z (krLemExpandPDirection i) ∂volume := by
          apply integral_congr_ae
          filter_upwards with z
          rw [krLemExpandMomentumPartialFDeriv φ hφ.1 i z]
    _ = -∫ z, fderiv ℝ (fun _ : ℝ × GKEK.Phase d => c) z
          (krLemExpandPDirection i) * φ z ∂volume := hparts
    _ = 0 := by simp

set_option linter.style.haveILetI false in
private theorem krLemExpandLocallyMemLpMulCompact {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (u g : ℝ × GKEK.Phase d → ℝ)
    (hu : GKEK.LocallyMemLpOn volume U u) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hgU : tsupport g ⊆ U) :
    IntegrableOn (fun z => u z * g z) U volume := by
  let K := tsupport g
  have huK : MemLp u 2 (volume.restrict K) := hu K hgc hgU
  have hKfinite : volume K < ⊤ := hgc.measure_lt_top
  letI instKrLemExpandProductFinite : IsFiniteMeasure (volume.restrict K) :=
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
private theorem krLemExpandWeakGradientAffine {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (f : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn U f G)
    (a c : ℝ) :
    GKEK.HasWeakMomentumGradientSpacetimeOn U
      (fun z => c + a * f z) (fun z => a • G z) := by
  rcases hG with ⟨hU, hGmeas, hfLp, hGLp, htest⟩
  have hcLp : GKEK.LocallyMemLpOn volume U (fun _ : ℝ × GKEK.Phase d => c) := by
    intro K hK hKU
    have hKfinite : volume K < ⊤ := hK.measure_lt_top
    letI instKrLemExpandConstantFinite : IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa using hKfinite⟩
    exact memLp_const c
  have hfAffineLp : GKEK.LocallyMemLpOn volume U (fun z => c + a * f z) := by
    intro K hK hKU
    change MemLp ((fun _ : ℝ × GKEK.Phase d => c) +
      (fun z => a * f z)) 2 (volume.restrict K)
    exact (hcLp K hK hKU).add ((hfLp K hK hKU).const_mul a)
  have hpartial (φ : ℝ × GKEK.Phase d → ℝ)
      (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) (i : Fin d) :=
    krLemExpandMomentumPartialContinuousCompact φ hφ i
  have hpartialU (φ : ℝ × GKEK.Phase d → ℝ)
      (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
      (hφU : tsupport φ ⊆ U) (i : Fin d) :
      tsupport (fun z => GKEK.spacetimeMomentumPartial φ i z) ⊆ U :=
    (krLemExpandMomentumPartialSupport φ hφ i).trans hφU
  refine ⟨hU, hGmeas.const_smul a, hfAffineLp, ?_, ?_⟩
  · intro K hK hKU
    exact (hGLp K hK hKU).const_smul a
  · intro φ hφ hφU i
    have hp := hpartial φ hφ i
    have hpU := hpartialU φ hφ hφU i
    have hfpart := krLemExpandLocallyMemLpMulCompact U f
      (fun z => GKEK.spacetimeMomentumPartial φ i z) hfLp hp.1 hp.2 hpU
    have hcpart : IntegrableOn
        (fun z => c * GKEK.spacetimeMomentumPartial φ i z) U volume := by
      exact krLemExpandLocallyMemLpMulCompact U
        (fun _ : ℝ × GKEK.Phase d => c)
        (fun z => GKEK.spacetimeMomentumPartial φ i z) hcLp hp.1 hp.2 hpU
    have hzeroGlobal := krLemExpandConstantMomentumPartialIntegral c φ hφ i
    have hzero : ∫ z in U, c * GKEK.spacetimeMomentumPartial φ i z ∂volume = 0 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · exact hzeroGlobal
      · intro z hz
        have hpartialZero : GKEK.spacetimeMomentumPartial φ i z = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hz'
          exact hz (hpartialU φ hφ hφU i hz')
        simp [hpartialZero]
    have hscaledPart : IntegrableOn
        (fun z => a * (f z * GKEK.spacetimeMomentumPartial φ i z)) U volume :=
      hfpart.const_mul a
    have hfun : (fun z => (c + a * f z) * GKEK.spacetimeMomentumPartial φ i z) =
        fun z => c * GKEK.spacetimeMomentumPartial φ i z +
          a * (f z * GKEK.spacetimeMomentumPartial φ i z) := by
      funext z
      ring
    calc
      ∫ z in U, (c + a * f z) * GKEK.spacetimeMomentumPartial φ i z ∂volume =
          (∫ z in U, c * GKEK.spacetimeMomentumPartial φ i z ∂volume) +
            ∫ z in U, a * (f z * GKEK.spacetimeMomentumPartial φ i z) ∂volume := by
        rw [hfun]
        exact integral_add hcpart hscaledPart
      _ = -∫ z in U, (a • G z) i * φ z ∂volume := by
        rw [hzero, integral_const_mul, htest φ hφ hφU i]
        simp only [zero_add]
        have hGmul : (∫ z in U, (a • G z) i * φ z ∂volume) =
            a * (∫ z in U, G z i * φ z ∂volume) := by
          calc
            (∫ z in U, (a • G z) i * φ z ∂volume) =
                ∫ z in U, a • (G z i * φ z) ∂volume := by
                  apply integral_congr_ae
                  filter_upwards with z
                  simp [smul_eq_mul, mul_assoc]
            _ = a • (∫ z in U, G z i * φ z ∂volume) := by rw [integral_smul]
            _ = a * (∫ z in U, G z i * φ z ∂volume) := rfl
        rw [hGmul]
        ring

-- The fixed-threshold argument composes the full pullback package with two flux operations and
-- the measure-to-pointwise branch; allow 400000 heartbeats for this large composition.
set_option linter.style.haveILetI false in
set_option maxHeartbeats 400000 in -- The fixed-radius pullback and flux transforms exceed defaults.
private theorem krLemExpandFixedThreshold {d : ℕ} (lam Λ δ μ : ℝ)
    (hμ : 0 < μ)
    (hD : ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
      (B : ℝ × GKEK.Phase d → GKEK.Pos d) (f : ℝ × GKEK.Phase d → ℝ),
      GKEK.Internal.Regularity.CoefficientClass lam Λ A B (fun _ => 0) →
      GKEK.IsWeakSubsolution
        (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)) A B (fun _ => 0) f →
      GKEK.IsKineticCylinderH (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0) f →
      (∀ᵐ z ∂volume.restrict
        (GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num)
          (0, GKEK.Phase.mk 0 0)), f z ≤ 1) →
      ENNReal.ofReal δ * volume
        (GKEK.kineticCylinder (d := d) (1 / 20) (by norm_num)
          (-2 * (1 / 20 : ℝ) ^ 2, GKEK.Phase.mk 0 0)) ≤
      volume ({z | f z ≤ 0} ∩ GKEK.kineticCylinder (d := d) (1 / 20)
        (by norm_num) (-2 * (1 / 20 : ℝ) ^ 2, GKEK.Phase.mk 0 0)) →
      ∀ᵐ z ∂volume.restrict
        (GKEK.kineticCylinder (d := d) (1 / 40) (by norm_num)
          (0, GKEK.Phase.mk 0 0)), f z ≤ 1 - μ)
    (M ρ : ℝ) (hM : 1 / μ < M) (hρ : 0 < ρ) (hρ20 : ρ ≤ 1 / 20)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (f : ℝ × GKEK.Phase d → ℝ)
    (w : ℝ × GKEK.Phase d)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B (fun _ => 0))
    (hH : GKEK.IsKineticCylinderH (20 * ρ) (by positivity) w f)
    (hsuper : GKEK.IsWeakSupersolution
      (GKEK.kineticOpenCylinder (20 * ρ) (by positivity) w)
      A B (fun _ => 0) f)
    (hnonneg : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder (20 * ρ) (by positivity) w), 0 ≤ f z)
    (hdensity : volume ({z | M ≤ f z} ∩ GKEK.kineticCylinder ρ hρ
      (GKEK.kolmogorovMul w (-2 * ρ ^ 2, GKEK.Phase.mk 0 0))) ≥
      ENNReal.ofReal δ * volume (GKEK.kineticCylinder ρ hρ
        (GKEK.kolmogorovMul w (-2 * ρ ^ 2, GKEK.Phase.mk 0 0)))) :
    ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder (ρ / 2) (by positivity) w), 1 < f z := by
  have hMpos : 0 < M := lt_trans (div_pos (by norm_num) hμ) hM
  have hMμ : 1 < M * μ := by
    calc
      1 = (1 / μ) * μ := by field_simp [ne_of_gt hμ]
      _ < M * μ := mul_lt_mul_of_pos_right hM hμ
  let R : ℝ := 20 * ρ
  have hR : 0 < R := by dsimp [R]; positivity
  have hRle : R ≤ 1 := by dsimp [R]; nlinarith
  let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    GKEK.kolmogorovMul w (GKEK.kineticDilation R hR z)
  let Aρ : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d := fun z => A (Φ z)
  let Bρ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => R • B (Φ z)
  let Sρ : ℝ × GKEK.Phase d → ℝ := fun z => R ^ 2 * (fun _ => 0) (Φ z)
  let fρ : ℝ × GKEK.Phase d → ℝ := fun z => f (Φ z)
  have hPull := GKEK.Internal.Regularity.kineticPullback
    lam Λ R hR w A B (fun _ => 0) f hcoef hH
  rcases hPull with
    ⟨hmapRaw, _, hcoefRaw, _, hsuperIff, _, hHRaw, _, _, _, _, _, _, _, hsmall⟩
  have hmap : Measure.map Φ volume =
      ENNReal.ofReal (R⁻¹ ^ (4 * d + 2)) • volume := by
    simpa [Φ] using hmapRaw
  have hΛpos : 0 < Λ := lt_of_lt_of_le hcoef.1 hcoef.2.1
  have hRΛ : R * Λ ≤ Λ := by
    have := mul_le_mul_of_nonneg_right hRle hΛpos.le
    nlinarith
  have hcoefρ : GKEK.Internal.Regularity.CoefficientClass lam Λ Aρ Bρ
      (fun _ => 0) := by
    simpa [Φ, Aρ, Bρ, Sρ, max_eq_left hRΛ] using hcoefRaw
  have hHρ : GKEK.IsKineticCylinderH (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) fρ := by
    simpa [Φ, fρ] using hHRaw
  have hsuperρ : GKEK.IsWeakSupersolution
      (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)) Aρ Bρ (fun _ => 0) fρ := by
    simpa [Φ, Aρ, Bρ, Sρ, fρ] using hsuperIff.mp hsuper
  let Qone : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0)
  let Qhalf : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num) (0, GKEK.Phase.mk 0 0)
  let QpastUnit : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) (1 / 20) (by norm_num)
      (-2 * (1 / 20 : ℝ) ^ 2, GKEK.Phase.mk 0 0)
  have hratioR : R / R = 1 := div_self (ne_of_gt hR)
  rcases hsmall R hR le_rfl with ⟨_, _, _, _, _, hQpullFinite, _, hlevelsR⟩
  have hQoneFinite : volume Qone < ⊤ := by
    simpa [Qone, hratioR] using hQpullFinite
  letI instKrLemExpandUnitFinite : IsFiniteMeasure (volume.restrict Qone) :=
    ⟨by simpa using hQoneFinite⟩
  have hnonnegρ : ∀ᵐ z ∂volume.restrict Qone, 0 ≤ fρ z := by
    have hnonnegρ' := (hlevelsR 0).2 0 |>.mp hnonneg
    simpa [Qone, Φ, fρ, hratioR] using hnonnegρ'
  have hnonnegHalf : ∀ᵐ z ∂volume.restrict Qhalf, 0 ≤ fρ z := by
    have hQsub : Qhalf ⊆ Qone :=
      krLemExpandCylinderMono (r := 1 / 2) (R := 1)
        (by norm_num) (by norm_num) (by norm_num) (0, GKEK.Phase.mk 0 0)
    exact MeasureTheory.ae_mono
      (Measure.restrict_mono_set (μ := volume) hQsub) hnonnegρ
  have hUone : IsOpen
      (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)) := by
    have hq : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.q‖) := by
      change Continuous (fun z : ℝ × GKEK.Phase d => ‖WithLp.fst z.2‖)
      exact continuous_norm.comp
        ((continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)).comp continuous_snd)
    have hp : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.p‖) := by
      change Continuous (fun z : ℝ × GKEK.Phase d => ‖WithLp.snd z.2‖)
      exact continuous_norm.comp
        ((continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)).comp continuous_snd)
    have hOpen : IsOpen {z : ℝ × GKEK.Phase d |
        -1 ^ 2 < z.1 ∧ z.1 < 0 ∧ ‖z.2.q‖ < 1 ^ 3 ∧ ‖z.2.p‖ < 1} :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_const).inter
          ((isOpen_lt hq continuous_const).inter (isOpen_lt hp continuous_const)))
    simpa [GKEK.kineticOpenCylinder, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p] using hOpen
  rcases hHρ with ⟨Gρ, hfρMem, hGρMem, hGρ⟩
  have hHspace : fρ ∈ GKEK.HSpace
      (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)) := ⟨Gρ, hGρ⟩
  have hweakClasses := GKEK.Internal.Regularity.weakClasses
    (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)) hUone lam Λ Aρ Bρ (fun _ => 0) hcoefρ
  have hsubNeg' :=
    (hweakClasses.2.1 fρ hHspace).mp hsuperρ
  have hsubNeg : GKEK.IsWeakSubsolution
      (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)) Aρ Bρ (fun _ => 0) (fun z => -fρ z) :=
    by simpa [neg_zero] using hsubNeg'
  have hpairNeg : ∀ G,
      GKEK.WeakSubsolutionWithGradient
        (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)) Aρ Bρ (fun _ => 0) (fun z => -fρ z) G →
      ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆
        GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0) →
        IntegrableOn (fun z => (-fρ z) * GKEK.kineticTransport φ z)
          (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
            (0, GKEK.Phase.mk 0 0)) volume ∧
        IntegrableOn (fun z => inner ℝ (Aρ z (G z)) (GKEK.gradP φ z))
          (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
            (0, GKEK.Phase.mk 0 0)) volume ∧
        IntegrableOn (fun z => (inner ℝ (Bρ z) (G z) + 0) * φ z)
          (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
            (0, GKEK.Phase.mk 0 0)) volume := by
    intro G hweakG φ hφ hφU
    rcases hweakG.1 with ⟨_, _, hfLocal, hGLocal, _⟩
    have hKcompact : IsCompact (tsupport φ) := by
      simpa [HasCompactSupport] using hφ.2
    have hfK := hfLocal (tsupport φ) hKcompact hφU
    have hGK := hGLocal (tsupport φ) hKcompact hφU
    have htransport := GKEK.Internal.Regularity.subsolutionTransportPairingIntegrable
      (fun z => -fρ z) φ hφ hfK
    have hpairings := GKEK.Internal.Regularity.subsolutionPairingsIntegrableOn
      lam Λ Aρ Bρ (fun _ => 0) hcoefρ G φ hφ hGK
    exact ⟨htransport.integrableOn, hpairings.1.integrableOn,
      by simpa using hpairings.2.integrableOn⟩
  have hzeroLoc : LocallyIntegrableOn (fun _ : ℝ × GKEK.Phase d => (0 : ℝ))
      (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)) volume := locallyIntegrableOn_zero
  have hzeroOrder : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)),
      (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) z ≤ (0 : ℝ) := by
    filter_upwards with z
    norm_num
  have hscaleOp := GKEK.Internal.Regularity.fluxOperations
    (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)) Aρ Bρ (fun _ => 0) (fun z => -fρ z)
    hsubNeg hpairNeg (fun _ : ℝ => 0) contDiff_const (1 / M) (by positivity)
    (fun _ => 0) hzeroLoc hzeroOrder
  let fscaled : ℝ × GKEK.Phase d → ℝ := fun z => (1 / M) * (-fρ z)
  have hscaledSub : GKEK.IsWeakSubsolution
      (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)) Aρ Bρ (fun _ => 0) fscaled := by
    simpa [fscaled] using hscaleOp.2.1
  have hpairScaled : ∀ G,
      GKEK.WeakSubsolutionWithGradient
        (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)) Aρ Bρ (fun _ => 0) fscaled G →
      ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆
        GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0) →
        IntegrableOn (fun z => fscaled z * GKEK.kineticTransport φ z)
          (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
            (0, GKEK.Phase.mk 0 0)) volume ∧
        IntegrableOn (fun z => inner ℝ (Aρ z (G z)) (GKEK.gradP φ z))
          (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
            (0, GKEK.Phase.mk 0 0)) volume ∧
        IntegrableOn (fun z => (inner ℝ (Bρ z) (G z) + 0) * φ z)
          (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
            (0, GKEK.Phase.mk 0 0)) volume := by
    intro G hweakG φ hφ hφU
    rcases hweakG.1 with ⟨_, _, hfLocal, hGLocal, _⟩
    have hKcompact : IsCompact (tsupport φ) := by
      simpa [HasCompactSupport] using hφ.2
    have hfK := hfLocal (tsupport φ) hKcompact hφU
    have hGK := hGLocal (tsupport φ) hKcompact hφU
    have htransport := GKEK.Internal.Regularity.subsolutionTransportPairingIntegrable
      fscaled φ hφ hfK
    have hpairings := GKEK.Internal.Regularity.subsolutionPairingsIntegrableOn
      lam Λ Aρ Bρ (fun _ => 0) hcoefρ G φ hφ hGK
    exact ⟨htransport.integrableOn, hpairings.1.integrableOn,
      by simpa using hpairings.2.integrableOn⟩
  let g : ℝ × GKEK.Phase d → ℝ := fun z => 1 + fscaled z
  let Gg : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => -(1 / M) • Gρ z
  have hgAffine (z : ℝ × GKEK.Phase d) :
      g z = 1 + (-(1 / M)) * fρ z := by
    dsimp [g, fscaled]
    ring
  have hconstMem : MemLp (fun _ : ℝ × GKEK.Phase d => (1 : ℝ)) 2
      (volume.restrict Qone) := memLp_const 1
  have hscaledMem : MemLp fscaled 2 (volume.restrict Qone) := by
    simpa [fscaled] using hfρMem.neg.const_mul (1 / M)
  have hgMem : MemLp g 2 (volume.restrict Qone) := by
    change MemLp ((fun _ : ℝ × GKEK.Phase d => (1 : ℝ)) + fscaled) 2
      (volume.restrict Qone)
    exact hconstMem.add hscaledMem
  have hGgMem : MemLp Gg 2 (volume.restrict Qone) := by
    change MemLp ((-(1 / M)) • Gρ) 2 (volume.restrict Qone)
    exact hGρMem.const_smul (-(1 / M))
  have hweakGg : GKEK.HasWeakMomentumGradientSpacetimeOn
      (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)) g Gg := by
    have hAffine := krLemExpandWeakGradientAffine
      (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)) fρ Gρ hGρ (-(1 / M)) 1
    convert hAffine using 1
    · funext z
      exact hgAffine z
  have hHunit : GKEK.IsKineticCylinderH (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) g := ⟨Gg, hgMem, hGgMem, hweakGg⟩
  have hshiftOp := GKEK.Internal.Regularity.fluxOperations
    (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)) Aρ Bρ (fun _ => 0) fscaled
    hscaledSub hpairScaled (fun _ : ℝ => 1) contDiff_const 1 (by norm_num)
    (fun _ => 0) hzeroLoc hzeroOrder
  have hsubG : GKEK.IsWeakSubsolution
      (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)) Aρ Bρ (fun _ => 0) g := by
    have hfun : (fun z => fscaled z + 1) = g := by
      funext z
      simp [g, add_comm]
    simpa [hfun] using hshiftOp.1
  have hgFormula (z : ℝ × GKEK.Phase d) : g z = 1 - fρ z / M := by
    dsimp [g, fscaled]
    field_simp [ne_of_gt hMpos]
    ring
  have hgLevel (z : ℝ × GKEK.Phase d) : g z ≤ 0 ↔ M ≤ fρ z := by
    rw [hgFormula]
    constructor
    · intro hz
      have hratio : 1 ≤ fρ z / M := by linarith
      have hmul := mul_le_mul_of_nonneg_right hratio hMpos.le
      simpa [ne_of_gt hMpos] using hmul
    · intro hz
      have hratio : 1 ≤ fρ z / M :=
        (le_div_iff₀ hMpos).2 (by simpa using hz)
      linarith
  have hupper : ∀ᵐ z ∂volume.restrict Qhalf, g z ≤ 1 := by
    filter_upwards [hnonnegHalf] with z hz
    have hratio : 0 ≤ fρ z / M := div_nonneg hz hMpos.le
    rw [hgFormula]
    linarith
  let Qpast : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder ρ hρ
      (GKEK.kolmogorovMul w (-2 * ρ ^ 2, GKEK.Phase.mk 0 0))
  let E : Set (ℝ × GKEK.Phase d) := {z | M ≤ f z} ∩ Qpast
  have hQpastMeas : MeasurableSet Qpast :=
    krLemExpandCylinderMeasurableSet ρ hρ _
  have hQouterMeas : MeasurableSet (GKEK.kineticCylinder R hR w) :=
    krLemExpandCylinderMeasurableSet R hR w
  have hPastSubset : Qpast ⊆ GKEK.kineticCylinder R hR w := by
    simpa [Qpast, R] using krLemExpandPastSubsetOuter ρ hρ w
  rcases hH with ⟨_, hMemSource, _, _⟩
  have hLevelRestr : NullMeasurableSet {z | M ≤ f z}
      (volume.restrict (GKEK.kineticCylinder R hR w)) :=
    nullMeasurableSet_le aemeasurable_const
      hMemSource.aestronglyMeasurable.aemeasurable
  have hQouterNM : NullMeasurableSet (GKEK.kineticCylinder R hR w) volume :=
    hQouterMeas.nullMeasurableSet
  have hLevelOuter : NullMeasurableSet
      ({z | M ≤ f z} ∩ GKEK.kineticCylinder R hR w) volume :=
    (nullMeasurableSet_restrict hQouterNM).mp hLevelRestr
  have hQpastNM : NullMeasurableSet Qpast volume := hQpastMeas.nullMeasurableSet
  have hEeq : E =
      ({z | M ≤ f z} ∩ GKEK.kineticCylinder R hR w) ∩ Qpast := by
    ext z
    simp only [E, Qpast, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hMlevel, hz⟩
      exact ⟨⟨hMlevel, hPastSubset hz⟩, hz⟩
    · rintro ⟨⟨hMlevel, _⟩, hz⟩
      exact ⟨hMlevel, hz⟩
  have hE : NullMeasurableSet E volume := by
    rw [hEeq]
    exact hLevelOuter.inter hQpastNM
  have hΦ : Measurable Φ := by
    change Measurable (fun z => GKEK.kolmogorovMul w
      (GKEK.kineticDilation R hR z))
    fun_prop [GKEK.kolmogorovMul, GKEK.kineticDilation,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hQpastPre : Φ ⁻¹' Qpast = QpastUnit := by
    simpa [Φ, Qpast, QpastUnit, R] using
      krLemExpandPastCylinderPreimage ρ hρ w
  have hEpre : Φ ⁻¹' E = {z | g z ≤ 0} ∩ QpastUnit := by
    ext z
    simp only [Set.mem_preimage, E, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hzlevel, hzpast⟩
      refine ⟨(hgLevel z).2 ?_, ?_⟩
      · exact hzlevel
      · have hzpre : z ∈ Φ ⁻¹' Qpast := by
          simpa [Set.mem_preimage] using hzpast
        simpa [hQpastPre] using hzpre
    · rintro ⟨hzlevel, hzpast⟩
      refine ⟨?_, ?_⟩
      · change M ≤ fρ z
        exact (hgLevel z).1 hzlevel
      · have hzpre : z ∈ Φ ⁻¹' Qpast := by
          rw [hQpastPre]
          exact hzpast
        simpa [Set.mem_preimage] using hzpre
  let cJac : ℝ≥0∞ := ENNReal.ofReal (R⁻¹ ^ (4 * d + 2))
  have hEMapNM : NullMeasurableSet E (Measure.map Φ volume) := by
    rw [hmap]
    exact hE.smul_measure cJac
  have hEvol : volume (Φ ⁻¹' E) = cJac * volume E := by
    calc
      volume (Φ ⁻¹' E) = Measure.map Φ volume E :=
        (Measure.map_apply₀ hΦ.aemeasurable hEMapNM).symm
      _ = (cJac • volume) E := by rw [hmap]
      _ = cJac * volume E := by simp
  have hQpastVol : volume QpastUnit = cJac * volume Qpast := by
    calc
      volume QpastUnit = volume (Φ ⁻¹' Qpast) := by rw [hQpastPre]
      _ = cJac * volume Qpast := by
        simpa [cJac] using
          GKEK.Internal.Regularity.pullbackPreimageVolume R hR w Qpast hQpastMeas
  have hEunitVol : volume ({z | g z ≤ 0} ∩ QpastUnit) = cJac * volume E := by
    rw [← hEpre]
    exact hEvol
  have hdensityPull : ENNReal.ofReal δ * volume QpastUnit ≤
      volume ({z | g z ≤ 0} ∩ QpastUnit) := by
    rw [hQpastVol, hEunitVol]
    calc
      ENNReal.ofReal δ * (cJac * volume Qpast) =
          cJac * (ENNReal.ofReal δ * volume Qpast) := by ac_rfl
      _ ≤ cJac * volume E := by gcongr
  have hDout := hD Aρ Bρ g hcoefρ hsubG hHunit hupper hdensityPull
  have hρhalf : 0 < ρ / 2 := by positivity
  have hρhalfR : ρ / 2 ≤ R := by dsimp [R]; nlinarith [hρ]
  rcases hsmall (ρ / 2) hρhalf hρhalfR with
    ⟨_, _, _, _, _, _, _, hlevelsHalf⟩
  have hratioHalf : (ρ / 2) / R = (1 / 40 : ℝ) := by
    dsimp [R]
    field_simp [ne_of_gt hρ]
    norm_num
  have hAEpull : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder (d := d) (1 / 40) (by norm_num)
        (0, GKEK.Phase.mk 0 0)), M * μ ≤ fρ z := by
    filter_upwards [hDout] with z hz
    have hratio : μ ≤ fρ z / M := by
      rw [hgFormula z] at hz
      linarith
    have hmul := (le_div_iff₀ hMpos).1 hratio
    simpa [mul_comm] using hmul
  have hAEsource : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder (ρ / 2) (by positivity) w), M * μ ≤ f z := by
    have hAEpull' : ∀ᵐ z ∂volume.restrict
        (GKEK.kineticCylinder ((ρ / 2) / R) (by positivity)
          (0, GKEK.Phase.mk 0 0)), M * μ ≤ fρ z := by
      simpa [hratioHalf] using hAEpull
    have hEquiv := (hlevelsHalf 0).2 (M * μ)
    have hAE := hEquiv.mpr hAEpull'
    simpa [fρ, Φ] using hAE
  filter_upwards [hAEsource] with z hz
  exact lt_of_lt_of_le hMμ hz

set_option linter.unusedVariables false
/-- The expansion of positivity with the shared threshold selected by the zero-source branch of
Theorem D. -/
theorem expansionOfPositivity {d : ℕ} (hd : 0 < d) (lam Λ δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    let hD := GKEK.Internal.Regularity.measureToPointwiseTheorem (d := d) hd lam Λ
    let hDspec := Classical.choose_spec hD
    let hDδ := hDspec.2 δ hδ hδ1
    let μ : ℝ := Classical.choose hDδ
    let hμ := Classical.choose_spec hDδ
    0 < μ ∧ μ < 1 ∧ ∀ M ρ : ℝ, 1 / μ < M → (hρ : 0 < ρ) → ρ ≤ 1 / 20 →
      ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
        (B : ℝ × GKEK.Phase d → GKEK.Pos d)
        (h : ℝ × GKEK.Phase d → ℝ) (w : ℝ × GKEK.Phase d),
        GKEK.Internal.Regularity.CoefficientClass lam Λ A B (fun _ => 0) →
        GKEK.IsKineticCylinderH (20 * ρ) (by positivity) w h →
        GKEK.IsWeakSupersolution
          (GKEK.kineticOpenCylinder (20 * ρ) (by positivity) w)
          A B (fun _ => 0) h →
        (∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder (20 * ρ) (by positivity) w), 0 ≤ h z) →
        volume ({z | M ≤ h z} ∩ GKEK.kineticCylinder ρ hρ
          (GKEK.kolmogorovMul w (-2 * ρ ^ 2, GKEK.Phase.mk 0 0))) ≥
          ENNReal.ofReal δ * volume (GKEK.kineticCylinder ρ hρ
            (GKEK.kolmogorovMul w (-2 * ρ ^ 2, GKEK.Phase.mk 0 0))) →
        ∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder (ρ / 2) (by positivity) w), 1 < h z := by
  dsimp only
  let hD := GKEK.Internal.Regularity.measureToPointwiseTheorem (d := d) hd lam Λ
  let hDspec := Classical.choose_spec hD
  let hDδ := hDspec.2 δ hδ hδ1
  let μ : ℝ := Classical.choose hDδ
  have hμ := Classical.choose_spec hDδ
  rcases hμ with ⟨hμpos, hμlt, _, _, hDzero⟩
  refine ⟨hμpos, hμlt, ?_⟩
  intro M ρ hM hρ hρ20 A B h w hcoef hH hsuper hnonneg hdensity
  exact krLemExpandFixedThreshold lam Λ δ μ hμpos hDzero
    M ρ hM hρ hρ20 A B h w hcoef hH hsuper hnonneg hdensity

end GKEK.Internal.Regularity

end
