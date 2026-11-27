/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrPropHPICutoff
public import GeometricKineticEK.Helper.Regularity.KrPropHPIPosition
public import GeometricKineticEK.Helper.Regularity.KrPropHPIVelocityDrift
public import GeometricKineticEK.Helper.Regularity.KrPropHPIDivergence
public import GeometricKineticEK.Helper.Regularity.KrLemSmooth
public import GeometricKineticEK.Helper.Regularity.KrPropHPI.RoughAverage
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Kinetic Poincaré inequality with error

The kinetic Poincaré inequality with error. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace GKEK.Internal.Regularity

/-- Helper for the kinetic Poincaré inequality with error, constructing the smooth nonnegative
normalized kernel used in the smoothing step. -/
theorem hpiNormalizedKernelData {d : ℕ} :
    ∃ ρ : ℝ × GKEK.Phase d → ℝ,
      ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
        (∀ z, 0 ≤ ρ z) ∧ ∫ z, ρ z ∂volume = 1 := by
  let b : ContDiffBump (0 : ℝ × GKEK.Phase d) := default
  let c : ℝ := ∫ z, b z ∂volume
  have hbSmooth : ContDiff ℝ ∞ (b : ℝ × GKEK.Phase d → ℝ) := b.contDiff
  have hbCompact : HasCompactSupport (b : ℝ × GKEK.Phase d → ℝ) :=
    b.hasCompactSupport
  have hbNonneg (z : ℝ × GKEK.Phase d) : 0 ≤ b z := b.nonneg
  have hc : 0 < c := by
    dsimp [c]
    have hb0 : (b : ℝ × GKEK.Phase d → ℝ) 0 ≠ 0 := by
      have hball : (0 : ℝ × GKEK.Phase d) ∈ Metric.closedBall 0 b.rIn :=
        Metric.mem_closedBall_self (le_of_lt b.rIn_pos)
      rw [b.one_of_mem_closedBall hball]
      exact one_ne_zero
    exact Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      hbSmooth.continuous hbCompact hbNonneg hb0
  let ρ : ℝ × GKEK.Phase d → ℝ := fun z => c⁻¹ • b z
  refine ⟨ρ, ?_, ?_, ?_, ?_⟩
  · change ContDiff ℝ ∞ (fun z => c⁻¹ • b z)
    simpa only [smul_eq_mul] using contDiff_const.mul hbSmooth
  · change HasCompactSupport (fun z => c⁻¹ • b z)
    exact hbCompact.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_smul_subset_right (fun _ : ℝ × GKEK.Phase d => c⁻¹) b)
  · intro z
    change 0 ≤ c⁻¹ * b z
    exact mul_nonneg (inv_nonneg.mpr hc.le) (hbNonneg z)
  · dsimp [ρ]
    rw [integral_const_mul]
    change c⁻¹ * c = 1
    exact inv_mul_cancel₀ hc.ne'

private def hpiSmoothingRegion {d : ℕ} (η : ℝ) : Set (ℝ × GKEK.Phase d) :=
  {z | -4 < z.1 ∧ z.1 < -η / 2 ∧ ‖z.2.q‖ < 12 ∧ ‖z.2.p‖ < 4}

private theorem hpiContinuousPhaseQ {d : ℕ} :
    Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
  change Continuous (fun z : ℝ × GKEK.Phase d =>
    (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)) z.2)
  exact (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous.comp continuous_snd

private theorem hpiContinuousPhaseP {d : ℕ} :
    Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
  change Continuous (fun z : ℝ × GKEK.Phase d =>
    (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)) z.2)
  exact (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous.comp continuous_snd

private theorem hpiSmoothingRegion_open {d : ℕ} (η : ℝ) :
    IsOpen (hpiSmoothingRegion η : Set (ℝ × GKEK.Phase d)) := by
  have ht₁ : IsOpen {z : ℝ × GKEK.Phase d | (-4 : ℝ) < z.1} :=
    isOpen_lt continuous_const continuous_fst
  have ht₂ : IsOpen {z : ℝ × GKEK.Phase d | z.1 < -η / 2} :=
    isOpen_lt continuous_fst continuous_const
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.q‖) := by
    exact hpiContinuousPhaseQ.norm
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.p‖) := by
    exact hpiContinuousPhaseP.norm
  have hq₁ : IsOpen {z : ℝ × GKEK.Phase d | ‖z.2.q‖ < 12} :=
    isOpen_lt hq continuous_const
  have hp₁ : IsOpen {z : ℝ × GKEK.Phase d | ‖z.2.p‖ < 4} :=
    isOpen_lt hp continuous_const
  simpa only [hpiSmoothingRegion, ofPred_and] using ht₁.inter (ht₂.inter (hq₁.inter hp₁))

private theorem hpiMainCylinder_open {d : ℕ} :
    IsOpen (GKEK.kineticOpenCylinder (d := d) 5 (by norm_num)
      (0, GKEK.Phase.mk 0 0)) := by
  rw [GKEK.kineticOpenCylinder]
  have ht₁ : IsOpen {z : ℝ × GKEK.Phase d | -(5 : ℝ) ^ 2 < z.1} :=
    isOpen_lt continuous_const continuous_fst
  have ht₂ : IsOpen {z : ℝ × GKEK.Phase d | z.1 < 0} :=
    isOpen_lt continuous_fst continuous_const
  have hq₀ : (GKEK.Phase.mk 0 0 : GKEK.Phase d).q = 0 := by
    simp [GKEK.Phase.q, GKEK.Phase.mk]
  have hp₀ : (GKEK.Phase.mk 0 0 : GKEK.Phase d).p = 0 := by
    simp [GKEK.Phase.p, GKEK.Phase.mk]
  have hq : Continuous (fun z : ℝ × GKEK.Phase d =>
      ‖z.2.q - (GKEK.Phase.mk 0 0).q - z.1 • (GKEK.Phase.mk 0 0).p‖) := by
    simpa [hq₀, hp₀] using hpiContinuousPhaseQ.norm
  have hp : Continuous (fun z : ℝ × GKEK.Phase d =>
      ‖z.2.p - (GKEK.Phase.mk 0 0).p‖) := by
    simpa [hp₀] using hpiContinuousPhaseP.norm
  have hq₁ : IsOpen {z : ℝ × GKEK.Phase d |
      ‖z.2.q - (GKEK.Phase.mk 0 0).q - z.1 • (GKEK.Phase.mk 0 0).p‖ < 5 ^ 3} :=
    isOpen_lt hq continuous_const
  have hp₁ : IsOpen {z : ℝ × GKEK.Phase d |
      ‖z.2.p - (GKEK.Phase.mk 0 0).p‖ < 5} := isOpen_lt hp continuous_const
  simpa [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, smul_zero, ofPred_and] using
    ht₁.inter (ht₂.inter (hq₁.inter hp₁))

private theorem hpiSmoothingRegion_compact_in_mainCylinder {d : ℕ} (η : ℝ)
    (hη : 0 < η) (_hη1 : η < 1) :
    IsCompact (closure (hpiSmoothingRegion (d := d) η)) ∧
      closure (hpiSmoothingRegion (d := d) η) ⊆
        GKEK.kineticOpenCylinder (d := d) 5 (by norm_num)
          (0, GKEK.Phase.mk 0 0) := by
  let I : Set ((ℝ × GKEK.Pos d) × GKEK.Pos d) :=
    (Set.Icc (-4 : ℝ) (-η / 2) ×ˢ Metric.closedBall (0 : GKEK.Pos d) 12) ×ˢ
      Metric.closedBall (0 : GKEK.Pos d) 4
  let F : (ℝ × GKEK.Pos d) × GKEK.Pos d → ℝ × GKEK.Phase d :=
    fun a => (a.1.1, GKEK.Phase.mk a.1.2 a.2)
  let K : Set (ℝ × GKEK.Phase d) := F '' I
  have hphase : Continuous (fun a : GKEK.Pos d × GKEK.Pos d =>
      GKEK.Phase.mk a.1 a.2) := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
    change Continuous (fun a : GKEK.Pos d × GKEK.Pos d => e.symm a)
    exact e.symm.continuous
  have hF : Continuous F := by
    change Continuous (fun a : (ℝ × GKEK.Pos d) × GKEK.Pos d =>
      (a.1.1, GKEK.Phase.mk a.1.2 a.2))
    exact (continuous_fst.comp continuous_fst).prodMk
      (hphase.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hI : IsCompact I := by
    exact (isCompact_Icc.prod
      (isCompact_closedBall (0 : GKEK.Pos d) (12 : ℝ))).prod
        (isCompact_closedBall (0 : GKEK.Pos d) (4 : ℝ))
  have hK : IsCompact K := by
    exact hI.image hF
  have hUK : hpiSmoothingRegion (d := d) η ⊆ K := by
    intro z hz
    refine ⟨((z.1, z.2.q), z.2.p), ?_, ?_⟩
    · constructor
      · constructor
        · exact ⟨le_of_lt hz.1, le_of_lt hz.2.1⟩
        · simpa [Metric.mem_closedBall] using (le_of_lt hz.2.2.1)
      · simpa [Metric.mem_closedBall] using (le_of_lt hz.2.2.2)
    · change (z.1, GKEK.Phase.mk z.2.q z.2.p) = z
      congr 1
  have hKclosed : IsClosed K := hK.isClosed
  have hclosureK : closure (hpiSmoothingRegion (d := d) η) ⊆ K :=
    closure_minimal hUK hKclosed
  have hKU : K ⊆ GKEK.kineticOpenCylinder (d := d) 5 (by norm_num)
      (0, GKEK.Phase.mk 0 0) := by
    rintro z ⟨a, ha, rfl⟩
    rcases ha with ⟨htq, hp⟩
    rcases htq with ⟨ht, hq⟩
    simp only [GKEK.kineticOpenCylinder, F, GKEK.Phase.q, WithLp.ofLp_fst,
      GKEK.Phase.mk, sub_zero, zero_sub, GKEK.Phase.p,
      WithLp.ofLp_snd, smul_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases ht with ⟨ht₀, ht₁⟩
      norm_num at ht₀ ⊢
      linarith
    · rcases ht with ⟨_, ht₁⟩
      have hupper : -η / 2 < 0 := by linarith
      linarith
    · simpa using lt_of_le_of_lt (by simpa using hq) (by norm_num)
    · simpa using lt_of_le_of_lt (by simpa using hp) (by norm_num)
  refine ⟨hK.of_isClosed_subset isClosed_closure hclosureK,
    hclosureK.trans hKU⟩

private theorem hpiMainCylinder_subset_closed {d : ℕ} :
    GKEK.kineticOpenCylinder (d := d) 5 (by norm_num)
      (0, GKEK.Phase.mk 0 0) ⊆
      GKEK.kineticCylinder (d := d) 5 (by norm_num)
        (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  simp only [GKEK.kineticOpenCylinder, GKEK.kineticCylinder, ofPred_and] at hz ⊢
  rcases hz with ⟨ht₀, ht₁, hq, hp⟩
  refine ⟨ht₀, ?_, hq, hp⟩
  change z.1 ≤ 0
  exact le_of_lt ht₁

private theorem hpiWeakSolutionData {d : ℕ}
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (f : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hweak : GKEK.WeakSubsolutionWithGradient
      (GKEK.kineticOpenCylinder (d := d) 5 (by norm_num)
        (0, GKEK.Phase.mk 0 0)) A B (fun _ => 0) f G)
    (hf : MemLp f 2 (volume.restrict
      (GKEK.kineticCylinder (d := d) 5 (by norm_num)
        (0, GKEK.Phase.mk 0 0))))
    (hG : MemLp G 2 (volume.restrict
      (GKEK.kineticCylinder (d := d) 5 (by norm_num)
        (0, GKEK.Phase.mk 0 0)))) :
    GKEK.IsKineticCylinderH 5 (by norm_num) (0, GKEK.Phase.mk 0 0) f ∧
      GKEK.IsWeakSubsolution
        (GKEK.kineticOpenCylinder (d := d) 5 (by norm_num)
          (0, GKEK.Phase.mk 0 0)) A B (fun _ => 0) f ∧
      f ∈ GKEK.HSpace
        (GKEK.kineticOpenCylinder (d := d) 5 (by norm_num)
          (0, GKEK.Phase.mk 0 0)) := by
  exact ⟨⟨G, hf, hG, hweak.1⟩, ⟨G, hweak⟩, ⟨G, hweak.1⟩⟩

private theorem hpiNonnegativeOnMainOpen {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ)
    (hnonneg : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder (d := d) 5 (by norm_num)
        (0, GKEK.Phase.mk 0 0)), 0 ≤ f z) :
    ∀ᵐ z ∂volume.restrict
      (GKEK.kineticOpenCylinder (d := d) 5 (by norm_num)
        (0, GKEK.Phase.mk 0 0)), 0 ≤ f z := by
  have hle : volume.restrict
        (GKEK.kineticOpenCylinder (d := d) 5 (by norm_num)
          (0, GKEK.Phase.mk 0 0)) ≤
      volume.restrict
        (GKEK.kineticCylinder (d := d) 5 (by norm_num)
          (0, GKEK.Phase.mk 0 0)) :=
    Measure.restrict_mono_ae (μ := volume)
      (Filter.Eventually.of_forall (hpiMainCylinder_subset_closed (d := d)))
  exact hnonneg.filter_mono (ae_mono hle)

private noncomputable def hpiPhaseSwapEquiv {d : ℕ} :
    GKEK.Phase d ≃ₗᵢ[ℝ] GKEK.Phase d :=
  LinearIsometryEquiv.withLpProdComm 2 ℝ (GKEK.Pos d) (GKEK.Pos d)

private def hpiPhaseSwap {d : ℕ} (z : GKEK.Phase d) : GKEK.Phase d :=
  GKEK.Phase.mk z.p z.q

private theorem hpiPhaseSwap_q {d : ℕ} (z : GKEK.Phase d) :
    (hpiPhaseSwap z).q = z.p := by
  rfl

private theorem hpiPhaseSwap_p {d : ℕ} (z : GKEK.Phase d) :
    (hpiPhaseSwap z).p = z.q := by
  rfl

private theorem hpiPhaseSwapEquiv_apply {d : ℕ} (z : GKEK.Phase d) :
    hpiPhaseSwapEquiv z = hpiPhaseSwap z := by
  simp [hpiPhaseSwapEquiv, hpiPhaseSwap, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]

private theorem hpiSymmetricCutoffSupport {d : ℕ}
    (ϕ : GKEK.Phase d → ℝ)
    (hϕsupport : Function.support ϕ ⊆
      {y : GKEK.Phase d | ‖y.q‖ < 1 ∧ ‖y.p‖ < 1}) :
    Function.support (fun y => (ϕ y + ϕ (hpiPhaseSwap y)) / 2) ⊆
      {y : GKEK.Phase d | ‖y.q‖ < 1 ∧ ‖y.p‖ < 1} := by
  intro y hy
  have hne : ϕ y + ϕ (hpiPhaseSwap y) ≠ 0 := by
    intro hz
    apply hy
    simpa [Function.mem_support] using hz
  have h₁ : ϕ y ≠ 0 ∨ ϕ (hpiPhaseSwap y) ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (by simp [h.1, h.2])
  rcases h₁ with h₁ | h₁
  · exact hϕsupport (by simpa [Function.mem_support] using h₁)
  · have hs := hϕsupport (by simpa [Function.mem_support] using h₁)
    exact ⟨by simpa only [hpiPhaseSwap_q, hpiPhaseSwap_p] using hs.2,
      by simpa only [hpiPhaseSwap_q, hpiPhaseSwap_p] using hs.1⟩

private theorem hpiSymmetricCutoffCompactSupport {d : ℕ}
    (ϕ : GKEK.Phase d → ℝ)
    (hϕsupport : Function.support ϕ ⊆
      {y : GKEK.Phase d | ‖y.q‖ < 1 ∧ ‖y.p‖ < 1}) :
    HasCompactSupport (fun y => (ϕ y + ϕ (hpiPhaseSwap y)) / 2) := by
  have hs := hpiSymmetricCutoffSupport ϕ hϕsupport
  have hball : Function.support (fun y => (ϕ y + ϕ (hpiPhaseSwap y)) / 2) ⊆
      Metric.closedBall (0 : GKEK.Phase d) 2 := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    have hy' := hs hy
    have hnorm : ‖y‖ ^ 2 = ‖y.q‖ ^ 2 + ‖y.p‖ ^ 2 := by
      simpa [GKEK.Phase.q, GKEK.Phase.p] using WithLp.prod_norm_sq_eq_of_L2 y
    have hq : ‖y.q‖ < 1 := hy'.1
    have hp : ‖y.p‖ < 1 := hy'.2
    have hq2 : ‖y.q‖ ^ 2 < 1 := by
      nlinarith [mul_pos (sub_pos.mpr hq) (show 0 < 1 + ‖y.q‖ by positivity)]
    have hp2 : ‖y.p‖ ^ 2 < 1 := by
      nlinarith [mul_pos (sub_pos.mpr hp) (show 0 < 1 + ‖y.p‖ by positivity)]
    have hnormlt : ‖y‖ < 2 := by nlinarith [hnorm, sq_nonneg (‖y‖ - 2)]
    exact hnormlt.le
  have hclosure : tsupport (fun y => (ϕ y + ϕ (hpiPhaseSwap y)) / 2) ⊆
      Metric.closedBall (0 : GKEK.Phase d) 2 := by
    change closure (Function.support (fun y => (ϕ y + ϕ (hpiPhaseSwap y)) / 2)) ⊆ _
    exact closure_minimal hball Metric.isClosed_closedBall
  exact (isCompact_closedBall (0 : GKEK.Phase d) 2).of_isClosed_subset
    isClosed_closure hclosure

private theorem hpiSymmetricCutoffDerivativeBound {d : ℕ} {Cϕ ε : ℝ}
    (hCϕ : 0 < Cϕ) (hε : 0 < ε)
    (ϕ : GKEK.Phase d → ℝ) (hϕsmooth : ContDiff ℝ ∞ ϕ)
    (hϕgrad : ∀ y, ‖fderiv ℝ ϕ y‖ ≤ Cϕ / ε) :
    ∀ y, ‖fderiv ℝ (fun y => (ϕ y + ϕ (hpiPhaseSwap y)) / 2) y‖ ≤ Cϕ / ε := by
  have hC : 0 ≤ Cϕ / ε := le_of_lt (div_pos hCϕ hε)
  have hLipϕ : LipschitzWith (Real.toNNReal (Cϕ / ε)) ϕ := by
    apply lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
    · exact hϕsmooth.differentiable (by norm_num)
    · intro y
      apply NNReal.coe_le_coe.mp
      rw [Real.coe_toNNReal (Cϕ / ε) hC]
      exact hϕgrad y
  have hSwapLip : LipschitzWith 1 (hpiPhaseSwap (d := d)) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro y z
    have heq : dist (hpiPhaseSwap y) (hpiPhaseSwap z) = dist y z := by
      simpa only [hpiPhaseSwapEquiv_apply] using
        (hpiPhaseSwapEquiv (d := d)).isometry.dist_eq y z
    simpa only [NNReal.coe_one, one_mul] using le_of_eq heq
  have hLipSwap := hLipϕ.comp hSwapLip
  have hLipSum := hLipϕ.add hLipSwap
  have hLip : LipschitzWith (Real.toNNReal (Cϕ / ε))
      (fun y => (ϕ y + ϕ (hpiPhaseSwap y)) / 2) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro y z
    have hsum := hLipSum.dist_le_mul y z
    simp only [Function.comp_apply] at hsum
    rw [Real.dist_eq] at hsum ⊢
    have habs : |(ϕ y + ϕ (hpiPhaseSwap y)) -
        (ϕ z + ϕ (hpiPhaseSwap z))| =
        2 * |((ϕ y + ϕ (hpiPhaseSwap y)) / 2) -
          ((ϕ z + ϕ (hpiPhaseSwap z)) / 2)| := by
      rw [show ((ϕ y + ϕ (hpiPhaseSwap y)) / 2) -
          ((ϕ z + ϕ (hpiPhaseSwap z)) / 2) =
          ((ϕ y + ϕ (hpiPhaseSwap y)) - (ϕ z + ϕ (hpiPhaseSwap z))) / 2 by ring]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      field_simp
    have hc : (Real.toNNReal (Cϕ / ε) : ℝ) = Cϕ / ε := Real.coe_toNNReal (Cϕ / ε) hC
    have hsum' : |(ϕ y + ϕ (hpiPhaseSwap y)) -
        (ϕ z + ϕ (hpiPhaseSwap z))| ≤ 2 * (Cϕ / ε) * dist y z := by
      have hsum'' : |(ϕ y + ϕ (hpiPhaseSwap y)) -
          (ϕ z + ϕ (hpiPhaseSwap z))| ≤
          ((Cϕ / ε) + (Cϕ / ε)) * dist y z := by
        simpa [NNReal.coe_add, NNReal.coe_mul, hc] using hsum
      nlinarith [hsum'']
    rw [habs] at hsum'
    rw [hc]
    nlinarith [hsum']
  intro y
  have hbound := norm_fderiv_le_of_lipschitz ℝ (x₀ := y) hLip
  simpa only [Real.coe_toNNReal (Cϕ / ε) hC] using hbound

private theorem hpiSymmetricCutoffData {d : ℕ} {ε Cϕ : ℝ}
    (hε : 0 < ε) (_hε1 : ε < 1) (hCϕ : 0 < Cϕ)
    (ϕ : GKEK.Phase d → ℝ) (hϕsmooth : ContDiff ℝ ∞ ϕ)
    (_hϕcompact : HasCompactSupport ϕ)
    (hϕsupport : Function.support ϕ ⊆
      {y : GKEK.Phase d | ‖y.q‖ < 1 ∧ ‖y.p‖ < 1})
    (hϕrange : ∀ y, 0 ≤ ϕ y ∧ ϕ y ≤ 1)
    (hϕinner : ∀ y, ‖y.q‖ ≤ 1 - ε → ‖y.p‖ ≤ 1 - ε → ϕ y = 1)
    (hϕgrad : ∀ y, ‖fderiv ℝ ϕ y‖ ≤ Cϕ / ε) :
    ∃ ψ : GKEK.Phase d → ℝ,
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      Function.support ψ ⊆ {y | ‖y.q‖ < 1 ∧ ‖y.p‖ < 1} ∧
      (∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1) ∧
      (∀ y, ‖y.q‖ ≤ 1 - ε → ‖y.p‖ ≤ 1 - ε → ψ y = 1) ∧
      (∀ y, ‖fderiv ℝ ψ y‖ ≤ Cϕ / ε) ∧
      (∀ y, ψ (hpiPhaseSwap y) = ψ y) := by
  let ψ : GKEK.Phase d → ℝ := fun y => (ϕ y + ϕ (hpiPhaseSwap y)) / 2
  have hswapCont : ContDiff ℝ ∞ (fun y => ϕ (hpiPhaseSwap y)) := by
    have hcomp : ContDiff ℝ ∞ (fun y => ϕ (hpiPhaseSwapEquiv y)) :=
      hϕsmooth.comp hpiPhaseSwapEquiv.contDiff
    simpa only [hpiPhaseSwapEquiv_apply] using hcomp
  have hψsmooth : ContDiff ℝ ∞ ψ := by
    dsimp [ψ]
    exact (hϕsmooth.add hswapCont).div_const 2
  have hψsupport := hpiSymmetricCutoffSupport ϕ hϕsupport
  have hψcompact := hpiSymmetricCutoffCompactSupport ϕ hϕsupport
  have hψrange : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1 := by
    intro y
    dsimp [ψ]
    rcases hϕrange y with ⟨h₁, h₂⟩
    rcases hϕrange (hpiPhaseSwap y) with ⟨h₃, h₄⟩
    constructor <;> nlinarith
  have hψinner : ∀ y, ‖y.q‖ ≤ 1 - ε → ‖y.p‖ ≤ 1 - ε → ψ y = 1 := by
    intro y hq hp
    have hφ₁ := hϕinner y hq hp
    have hφ₂ := hϕinner (hpiPhaseSwap y) (by simpa only [hpiPhaseSwap_q] using hp)
      (by simpa only [hpiPhaseSwap_p] using hq)
    change (ϕ y + ϕ (hpiPhaseSwap y)) / 2 = 1
    rw [hφ₁, hφ₂]
    norm_num
  have hψgrad := hpiSymmetricCutoffDerivativeBound hCϕ hε ϕ hϕsmooth hϕgrad
  refine ⟨ψ, hψsmooth, hψcompact, hψsupport, hψrange, hψinner, hψgrad, ?_⟩
  intro y
  have hswap2 : hpiPhaseSwap (hpiPhaseSwap y) = y := by
    apply WithLp.ofLp_injective 2
    rfl
  simp [ψ, hswap2, add_comm]

private def hpiPastCylinder {d : ℕ} : Set (ℝ × GKEK.Phase d) :=
  GKEK.kineticCylinder (d := d) 1 (by norm_num) (-2, GKEK.Phase.mk 0 0)

private def hpiUnitCylinder {d : ℕ} : Set (ℝ × GKEK.Phase d) :=
  GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0)

private theorem hpiKineticCylinderMeasurable {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) : MeasurableSet (GKEK.kineticCylinder r hr z₀) := by
  simp only [GKEK.kineticCylinder, Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
        (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))

private theorem hpiPastCylinderFinite {d : ℕ} :
    volume (hpiPastCylinder (d := d)) < (⊤ : ENNReal) := by
  have hsub : hpiPastCylinder (d := d) ⊆
      Metric.closedBall (0 : ℝ × GKEK.Phase d) 4 := by
    intro z hz
    simp only [hpiPastCylinder, GKEK.kineticCylinder] at hz
    rcases hz with ⟨ht₀, ht₁, hx, hv⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    apply max_le_iff.mpr
    constructor
    · rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith
    · have hphase : ‖z.2‖ ^ 2 = ‖z.2.q‖ ^ 2 + ‖z.2.p‖ ^ 2 := by
        simpa [GKEK.Phase.q, GKEK.Phase.p] using WithLp.prod_norm_sq_eq_of_L2 z.2
      have hq : ‖z.2.q‖ < 1 := by
        simpa [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hx
      have hp : ‖z.2.p‖ < 1 := by
        simpa [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hv
      have hq2 : ‖z.2.q‖ ^ 2 < 1 := by
        nlinarith [mul_pos (sub_pos.mpr hq) (show 0 < 1 + ‖z.2.q‖ by positivity)]
      have hp2 : ‖z.2.p‖ ^ 2 < 1 := by
        nlinarith [mul_pos (sub_pos.mpr hp) (show 0 < 1 + ‖z.2.p‖ by positivity)]
      have hphase' : ‖z.2‖ < 2 := by
        nlinarith [hphase, hq2, hp2, sq_nonneg (‖z.2‖ - 2)]
      exact hphase'.le.trans (by norm_num)
  exact (measure_mono hsub).trans_lt
    (isCompact_closedBall (0 : ℝ × GKEK.Phase d) 4).measure_lt_top

private theorem hpiUnitCylinderFinite {d : ℕ} :
    volume (hpiUnitCylinder (d := d)) < (⊤ : ENNReal) := by
  have hvolOne := (GKEK.Internal.Regularity.cylinders (d := d) 1 (by norm_num)
    (0, GKEK.Phase.mk 0 0)).2.2.2
  have hvolPast := (GKEK.Internal.Regularity.cylinders (d := d) 1 (by norm_num)
    (-2, GKEK.Phase.mk 0 0)).2.2.2
  have hEq : volume (hpiUnitCylinder (d := d)) = volume (hpiPastCylinder (d := d)) := by
    calc
      volume (hpiUnitCylinder (d := d)) =
          ENNReal.ofReal (1 ^ (4 * d + 2)) *
            volume (GKEK.kineticCylinder (d := d) 1 (by norm_num)
              (0, GKEK.Phase.mk 0 0)) := by
        change volume (GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)) = _
        exact hvolOne
      _ = volume (hpiPastCylinder (d := d)) := by
        simpa [hpiPastCylinder] using hvolPast.symm
  rw [hEq]
  exact hpiPastCylinderFinite

private theorem hpiPastCylinderPositive {d : ℕ} : 0 < volume (hpiPastCylinder (d := d)) := by
  let c : ℝ × GKEK.Phase d := (-5 / 2, GKEK.Phase.mk 0 0)
  have hball : Metric.ball c (1 / 4 : ℝ) ⊆ hpiPastCylinder (d := d) := by
    intro z hz
    have hz' : max ‖(z - c).1‖ ‖(z - c).2‖ < 1 / 4 := by
      simpa [Metric.mem_ball, dist_eq_norm, Prod.norm_def] using hz
    have ht₀ : |z.1 - c.1| < 1 / 4 := by
      simpa [Real.norm_eq_abs] using (le_max_left _ _).trans_lt hz'
    have ht : |z.1 + 5 / 2| < 1 / 4 := by
      calc
        |z.1 + 5 / 2| = |z.1 - c.1| := by congr 1; dsimp [c]; ring
        _ < 1 / 4 := ht₀
    have hv₀ : ‖z.2 - c.2‖ < 1 / 4 := (le_max_right _ _).trans_lt hz'
    have hc₂ : c.2 = 0 := by
      apply WithLp.ofLp_injective 2
      simp [c, GKEK.Phase.mk]
    have hv : ‖z.2‖ < 1 / 4 := by simpa [hc₂] using hv₀
    simp only [hpiPastCylinder, GKEK.kineticCylinder, GKEK.Phase.q,
      WithLp.ofLp_fst, GKEK.Phase.mk, sub_zero, sub_neg_eq_add,
      GKEK.Phase.p, smul_zero, WithLp.ofLp_snd, Set.mem_ofPred_eq,
      one_pow]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have htl := (abs_lt.mp ht).1
      nlinarith
    · have htu := (abs_lt.mp ht).2
      nlinarith
    · have hq := WithLp.norm_fst_le (p := 2) (α := GKEK.Pos d)
        (β := GKEK.Pos d) z.2
      exact (lt_of_le_of_lt hq hv).trans (by norm_num)
    · have hp := WithLp.norm_snd_le (p := 2) (α := GKEK.Pos d)
        (β := GKEK.Pos d) z.2
      exact (lt_of_le_of_lt hp hv).trans (by norm_num)
  exact Metric.measure_ball_pos volume c (by norm_num) |>.trans_le (measure_mono hball)

private theorem hpiSmallerPastCylinderSubset {d : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) :
    GKEK.kineticCylinder (d := d) (1 - ε) (by linarith) (-2, GKEK.Phase.mk 0 0) ⊆
      hpiPastCylinder := by
  intro z hz
  simp only [GKEK.kineticCylinder, GKEK.Phase.q, WithLp.ofLp_fst, GKEK.Phase.mk,
    sub_zero, sub_neg_eq_add, GKEK.Phase.p, smul_zero, WithLp.ofLp_snd,
    Set.mem_ofPred_eq, hpiPastCylinder, one_pow] at hz ⊢
  rcases hz with ⟨ht₀, ht₁, hx, hv⟩
  have hr₀ : 0 ≤ 1 - ε := by linarith
  have hr₃ : (1 - ε) ^ 3 ≤ 1 := by
    calc
      (1 - ε) ^ 3 ≤ 1 ^ 3 := by nlinarith
      _ = 1 := by norm_num
  have hr₁ : 1 - ε ≤ 1 := by linarith
  refine ⟨?_, ht₁, ?_, ?_⟩
  · nlinarith
  · exact lt_of_lt_of_le hx hr₃
  · exact lt_of_lt_of_le hv hr₁

private theorem hpiBernoulliBound {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (n : ℕ) :
    1 - (1 - x) ^ n ≤ (n : ℝ) * x := by
  induction n with
  | zero => simp
  | succ n ih =>
      have ha₀ : 0 ≤ 1 - x := by linarith
      have ha₁ : 1 - x ≤ 1 := by linarith
      have hp₁ : (1 - x) ^ n ≤ 1 := pow_le_one₀ ha₀ ha₁
      rw [pow_succ]
      calc
        1 - (1 - x) ^ n * (1 - x) = 1 - (1 - x) ^ n + (1 - x) ^ n * x := by ring
        _ ≤ (n : ℝ) * x + x := add_le_add ih (by
          simpa using mul_le_mul_of_nonneg_right hp₁ hx₀)
        _ = ((n + 1 : ℕ) : ℝ) * x := by push_cast; ring

private theorem hpiCutoffDeficitBound {d : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (ψ : GKEK.Phase d → ℝ)
    (hψcont : Continuous ψ) (hψnonneg : ∀ y, 0 ≤ ψ y) (hψle : ∀ y, ψ y ≤ 1)
    (hψinner : ∀ z ∈ GKEK.kineticCylinder (d := d) (1 - ε) (by linarith)
      (-2, GKEK.Phase.mk 0 0), ψ z.2 = 1) :
    (∫ z in hpiPastCylinder (d := d), 1 - ψ z.2 ∂volume) /
      (volume (hpiPastCylinder (d := d))).toReal ≤ (4 * (d : ℝ) + 2) * ε := by
  let Qm := hpiPastCylinder (d := d)
  let Qs := GKEK.kineticCylinder (d := d) (1 - ε) (by linarith)
    (-2, GKEK.Phase.mk 0 0)
  let N : ℕ := 4 * d + 2
  have hQmfin : volume Qm < (⊤ : ENNReal) := hpiPastCylinderFinite
  have hQmpos : 0 < volume Qm := hpiPastCylinderPositive
  have hQmreal : 0 < (volume Qm).toReal := ENNReal.toReal_pos hQmpos.ne' hQmfin.ne
  have hQmMeas : MeasurableSet Qm := by
    dsimp [Qm, hpiPastCylinder]
    exact hpiKineticCylinderMeasurable 1 (by norm_num) _
  have hQsMeas : MeasurableSet Qs := by
    dsimp [Qs]
    exact hpiKineticCylinderMeasurable (1 - ε) (by linarith) _
  have hψInt : IntegrableOn (fun z : ℝ × GKEK.Phase d => ψ z.2) Qm volume := by
    refine IntegrableOn.of_bound hQmfin
      ((hψcont.comp continuous_snd).aestronglyMeasurable.restrict) 1 ?_
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (hψnonneg z.2)]
    exact hψle z.2
  have hψIntSmall : IntegrableOn (fun z : ℝ × GKEK.Phase d => ψ z.2) Qs volume :=
    hψInt.mono_set (hpiSmallerPastCylinderSubset hε hε1)
  have hψEqSmall : ∫ z in Qs, ψ z.2 ∂volume = (volume Qs).toReal := by
    calc
      ∫ z in Qs, ψ z.2 ∂volume = ∫ z in Qs, (1 : ℝ) ∂volume := by
        apply setIntegral_congr_fun hQsMeas
        intro z hz
        exact hψinner z hz
      _ = (volume Qs).toReal := by
        rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_one]
  have hψmono : ∫ z in Qs, ψ z.2 ∂volume ≤ ∫ z in Qm, ψ z.2 ∂volume :=
    setIntegral_mono_set hψInt
      (Filter.Eventually.of_forall fun z => hψnonneg z.2)
      (Filter.Eventually.of_forall fun z hz => hpiSmallerPastCylinderSubset hε hε1 hz)
  have hconstInt : IntegrableOn (fun _ : ℝ × GKEK.Phase d => (1 : ℝ)) Qm volume :=
    integrableOn_const hQmfin.ne
  have hdefEq : ∫ z in Qm, 1 - ψ z.2 ∂volume =
      (volume Qm).toReal - ∫ z in Qm, ψ z.2 ∂volume := by
    rw [integral_sub hconstInt.integrable hψInt.integrable]
    simp [Measure.real_def, smul_eq_mul]
  have hdefle : ∫ z in Qm, 1 - ψ z.2 ∂volume ≤
      (volume Qm).toReal - (volume Qs).toReal := by
    rw [hdefEq]
    linarith [hψmono, hψEqSmall]
  have hvolM := (GKEK.Internal.Regularity.cylinders (d := d) 1 (by norm_num)
    (-2, GKEK.Phase.mk 0 0)).2.2.2
  have hvolS := (GKEK.Internal.Regularity.cylinders (d := d) (1 - ε) (by linarith)
    (-2, GKEK.Phase.mk 0 0)).2.2.2
  have hvolRatio : (volume Qs).toReal = (1 - ε) ^ N * (volume Qm).toReal := by
    dsimp [Qs, Qm, hpiPastCylinder, N] at hvolM hvolS ⊢
    rw [hvolS, hvolM]
    simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal,
      pow_nonneg (by linarith : 0 ≤ 1 - ε)]
  have hratio : (∫ z in Qm, 1 - ψ z.2 ∂volume) / (volume Qm).toReal ≤
      1 - (1 - ε) ^ N := by
    have hdiv := div_le_div_of_nonneg_right hdefle (le_of_lt hQmreal)
    rw [hvolRatio] at hdiv
    have hEq : ((volume Qm).toReal - (1 - ε) ^ N * (volume Qm).toReal) /
        (volume Qm).toReal = 1 - (1 - ε) ^ N := by field_simp [hQmreal.ne']
    simpa [hEq] using hdiv
  have hbern := hpiBernoulliBound hε.le (le_of_lt hε1) N
  have hN : (N : ℝ) = 4 * (d : ℝ) + 2 := by norm_num [N]
  calc
    (∫ z in Qm, 1 - ψ z.2 ∂volume) / (volume Qm).toReal ≤
        1 - (1 - ε) ^ N := hratio
    _ ≤ (N : ℝ) * ε := hbern
    _ = (4 * (d : ℝ) + 2) * ε := by rw [hN]

private theorem hpiOperatorNormBound {d : ℕ} {Λ : ℝ}
    (T : GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (hsym : ∀ x y, inner ℝ (T x) y = inner ℝ x (T y))
    (hpos : ∀ x, 0 ≤ inner ℝ (T x) x)
    (hupper : ∀ x, inner ℝ (T x) x ≤ Λ * ‖x‖ ^ 2)
    (hΛ : 0 ≤ Λ) :
    ∀ x, ‖T x‖ ≤ (d : ℝ) * Λ * ‖x‖ := by
  intro x
  by_cases hx : x = 0
  · simp [hx]
  · have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hd : 1 ≤ d := by
      by_contra h
      have hd0 : d = 0 := by omega
      subst d
      exact hx (Subsingleton.elim _ _)
    let u : GKEK.Pos d := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxnorm)]
      exact inv_mul_cancel₀ hxnorm.ne'
    have hpolar (a b : GKEK.Pos d) :
        4 * inner ℝ (T a) b =
          inner ℝ (T (a + b)) (a + b) - inner ℝ (T (a - b)) (a - b) := by
      have hcross : inner ℝ (T a) b = inner ℝ (T b) a := by
        calc
          inner ℝ (T a) b = inner ℝ a (T b) := hsym a b
          _ = inner ℝ (T b) a := real_inner_comm _ _
      rw [map_add, map_sub]
      simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
      nlinarith [hcross]
    have hcoordx : ∀ i : Fin d, |(T x) i| ≤ Λ * ‖x‖ := by
      intro i
      let e : GKEK.Pos d := EuclideanSpace.single i 1
      have he : ‖e‖ = 1 := by simp [e]
      have hpola := hpolar u e
      have hsum :
          inner ℝ (T (u + e)) (u + e) + inner ℝ (T (u - e)) (u - e) ≤
            Λ * (‖u + e‖ ^ 2 + ‖u - e‖ ^ 2) := by
        nlinarith [hupper (u + e), hupper (u - e)]
      have hnormsum : ‖u + e‖ ^ 2 + ‖u - e‖ ^ 2 = 4 := by
        have hpar := parallelogram_law_with_norm ℝ u e
        rw [hu, he] at hpar
        nlinarith [hpar]
      have habs : |inner ℝ (T u) e| ≤ Λ := by
        have h1 := hpos (u + e)
        have h2 := hpos (u - e)
        rw [abs_le]
        constructor <;> nlinarith [hpola, hsum, hnormsum, h1, h2, hΛ]
      have hcoord : |(T u) i| ≤ Λ := by
        have hc : inner ℝ (T u) e = (T u) i := by
          simp [e, EuclideanSpace.inner_single_right]
        simpa [hc] using habs
      have hcoordxi : |(T x) i| ≤ Λ * ‖x‖ := by
        have htx : T x = ‖x‖ • T u := by
          simp [u, smul_smul, hxnorm.ne']
        rw [htx]
        simp only [PiLp.smul_apply, smul_eq_mul]
        rw [abs_mul, abs_of_pos hxnorm]
        nlinarith [mul_le_mul_of_nonneg_left hcoord (le_of_lt hxnorm)]
      exact hcoordxi
    have hnormsq := EuclideanSpace.real_norm_sq_eq (T x)
    have hsq : ‖T x‖ ^ 2 ≤ ((d : ℝ) * Λ * ‖x‖) ^ 2 := by
      rw [hnormsq]
      calc
        ∑ j, ((T x) j) ^ 2 ≤ ∑ j : Fin d, (Λ * ‖x‖) ^ 2 := by
          apply Finset.sum_le_sum
          intro j hj
          have hh := hcoordx j
          rw [abs_le] at hh
          nlinarith
        _ = (d : ℝ) * (Λ * ‖x‖) ^ 2 := by simp
        _ ≤ ((d : ℝ) * Λ * ‖x‖) ^ 2 := by
          have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
          nlinarith [sq_nonneg ((d : ℝ) - 1), sq_nonneg (Λ * ‖x‖)]
    have hR : 0 ≤ (d : ℝ) * Λ * ‖x‖ := by positivity
    nlinarith [norm_nonneg (T x)]

private theorem hpiFluxAndDriftBounds {d : ℕ}
    (lam Λ : ℝ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B (fun _ => 0)) :
    (∀ᵐ z ∂volume, ‖A z (G z)‖ ≤ (d : ℝ) * Λ * ‖G z‖) ∧
      (∀ᵐ z ∂volume, ‖B z‖ ≤ Λ) := by
  have hΛ : 0 ≤ Λ := le_of_lt (lt_of_lt_of_le hcoef.1 hcoef.2.1)
  have hquad := hcoef.2.2.2.2.2
  constructor
  · filter_upwards [hquad.1] with z hz
    rcases hz with ⟨hsym, ⟨hbound, _hB⟩⟩
    have hpos (x : GKEK.Pos d) : 0 ≤ inner ℝ (A z x) x := by
      have h := hbound x
      exact le_trans (mul_nonneg (le_of_lt hcoef.1) (sq_nonneg ‖x‖)) h.1
    have hupper' (x : GKEK.Pos d) : inner ℝ (A z x) x ≤ Λ * ‖x‖ ^ 2 :=
      (hbound x).2
    exact hpiOperatorNormBound (A z) hsym hpos hupper' hΛ (G z)
  · filter_upwards [hquad.1] with z hz
    exact hz.2.2

private theorem hpiFluxIntegralBound {d : ℕ}
    (lam Λ : ℝ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B (fun _ => 0))
    (U : Set (ℝ × GKEK.Phase d))
    (hAInt : IntegrableOn (fun z => ‖A z (G z)‖) U volume)
    (hBInt : IntegrableOn (fun z => |inner ℝ (B z) (G z)|) U volume)
    (hGInt : IntegrableOn (fun z => ‖G z‖) U volume) :
    (∫ z in U, ‖A z (G z)‖ ∂volume) +
        (∫ z in U, |inner ℝ (B z) (G z)| ∂volume) ≤
      ((d : ℝ) + 1) * Λ * (∫ z in U, ‖G z‖ ∂volume) := by
  obtain ⟨hA, hB⟩ := hpiFluxAndDriftBounds lam Λ A B G hcoef
  have hΛ : 0 ≤ Λ := le_of_lt (lt_of_lt_of_le hcoef.1 hcoef.2.1)
  have hArestr : ∀ᵐ z ∂volume.restrict U, ‖A z (G z)‖ ≤ (d : ℝ) * Λ * ‖G z‖ :=
    hA.filter_mono (ae_mono Measure.restrict_le_self)
  have hBrestr : ∀ᵐ z ∂volume.restrict U,
      |inner ℝ (B z) (G z)| ≤ Λ * ‖G z‖ := by
    filter_upwards [hB.filter_mono (ae_mono Measure.restrict_le_self)] with z hz
    exact (abs_real_inner_le_norm (B z) (G z)).trans
      (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  have hAmajor : IntegrableOn (fun z => (d : ℝ) * Λ * ‖G z‖) U volume :=
    hGInt.const_mul ((d : ℝ) * Λ)
  have hBmajor : IntegrableOn (fun z => Λ * ‖G z‖) U volume := hGInt.const_mul Λ
  have hAmono := setIntegral_mono_ae_restrict hAInt hAmajor hArestr
  have hBmono := setIntegral_mono_ae_restrict hBInt hBmajor hBrestr
  have hAeq : (∫ z in U, (d : ℝ) * Λ * ‖G z‖ ∂volume) =
      ((d : ℝ) * Λ) * (∫ z in U, ‖G z‖ ∂volume) := by
    rw [integral_const_mul]
  have hBeq : (∫ z in U, Λ * ‖G z‖ ∂volume) =
      Λ * (∫ z in U, ‖G z‖ ∂volume) := by
    rw [integral_const_mul]
  calc
    _ ≤ ((d : ℝ) * Λ) * (∫ z in U, ‖G z‖ ∂volume) +
        Λ * (∫ z in U, ‖G z‖ ∂volume) := by rw [← hAeq, ← hBeq]; exact add_le_add hAmono hBmono
    _ = ((d : ℝ) + 1) * Λ * (∫ z in U, ‖G z‖ ∂volume) := by ring

private theorem hpiAbsAverageLipschitz {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (f ψ : α → ℝ) (hψ : Integrable ψ μ)
    (hψrange : ∀ᵐ x ∂μ, 0 ≤ ψ x ∧ ψ x ≤ 1) (hf : Integrable f μ) :
    LipschitzWith (Real.toNNReal (∫ x, ψ x ∂μ))
      (fun a : ℝ => ∫ x, |(a - f x) * ψ x| ∂μ) := by
  let H : ℝ → ℝ := fun a => ∫ x, |(a - f x) * ψ x| ∂μ
  have hψbound : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ 1 := by
    filter_upwards [hψrange] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  have hInt (a : ℝ) : Integrable (fun x => |(a - f x) * ψ x|) μ := by
    have hdiff : Integrable (fun x => a - f x) μ := (integrable_const a).sub hf
    have hmeas : AEStronglyMeasurable (fun x => |(a - f x) * ψ x|) μ := by
      exact (hdiff.aestronglyMeasurable.mul hψ.aestronglyMeasurable).norm
    have hbound : ∀ᵐ x ∂μ, ‖|(a - f x) * ψ x|‖ ≤ ‖a - f x‖ := by
      filter_upwards [hψbound] with x hx
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      have hp : |ψ x| ≤ 1 := by simpa only [Real.norm_eq_abs] using hx
      have hnonneg : 0 ≤ |a - f x| * |ψ x| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      rw [abs_of_nonneg hnonneg]
      exact mul_le_of_le_one_right (abs_nonneg _) hp
    exact (hdiff.norm).mono' hmeas hbound
  have hmass : 0 ≤ ∫ x, ψ x ∂μ := integral_nonneg_of_ae (hψrange.mono fun _ hx => hx.1)
  have hmono (a b : ℝ) : H a ≤ H b + |a - b| * (∫ x, ψ x ∂μ) := by
    have hpoint : ∀ᵐ x ∂μ,
        |(a - f x) * ψ x| ≤ |(b - f x) * ψ x| + |a - b| * ψ x := by
      filter_upwards [hψrange] with x hx
      have hdiff := abs_sub_abs_le_abs_sub ((a - f x) * ψ x) ((b - f x) * ψ x)
      have heq : (a - f x) * ψ x - (b - f x) * ψ x = (a - b) * ψ x := by ring
      rw [heq] at hdiff
      have habs : |(a - b) * ψ x| = |a - b| * ψ x := by
        rw [abs_mul, abs_of_nonneg hx.1]
      rw [habs] at hdiff
      have hle := le_abs_self (|(a - f x) * ψ x| - |(b - f x) * ψ x|)
      nlinarith
    have hmajor : Integrable
        (fun x => |(b - f x) * ψ x| + |a - b| * ψ x) μ :=
      (hInt b).add (hψ.const_mul |a - b|)
    have hint := integral_mono_ae (hInt a) hmajor hpoint
    have heq : (∫ x, |(b - f x) * ψ x| + |a - b| * ψ x ∂μ) =
        H b + |a - b| * (∫ x, ψ x ∂μ) := by
      rw [integral_add (hInt b) (hψ.const_mul |a - b|), integral_const_mul]
    exact hint.trans_eq heq
  have hLip : LipschitzWith (Real.toNNReal (∫ x, ψ x ∂μ)) H := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    have hab := hmono a b
    have hba := hmono b a
    have habs : |H a - H b| ≤ |a - b| * (∫ x, ψ x ∂μ) := by
      have hdist : |b - a| = |a - b| := abs_sub_comm _ _
      rw [abs_le]
      constructor <;> nlinarith [hdist, hmass]
    have hcoe : (Real.toNNReal (∫ x, ψ x ∂μ) : ℝ) = ∫ x, ψ x ∂μ :=
      Real.coe_toNNReal _ hmass
    simpa [H, Real.dist_eq, hcoe, abs_sub_comm, mul_comm] using habs
  exact hLip

private theorem hpiPastCylinderSubsetMain {d : ℕ} :
    hpiPastCylinder (d := d) ⊆ GKEK.kineticCylinder (d := d) 5 (by norm_num)
      (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  simp only [hpiPastCylinder, GKEK.kineticCylinder, GKEK.Phase.q,
    WithLp.ofLp_fst, GKEK.Phase.mk, sub_zero, sub_neg_eq_add,
    GKEK.Phase.p, smul_zero, WithLp.ofLp_snd, Set.mem_ofPred_eq,
    one_pow, zero_sub] at hz ⊢
  rcases hz with ⟨ht₀, ht₁, hq, hp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · linarith
  · exact lt_trans hq (by norm_num)
  · exact lt_trans hp (by norm_num)

private theorem hpiUnitCylinderSubsetMain {d : ℕ} :
    GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) ⊆
      GKEK.kineticCylinder (d := d) 5 (by norm_num)
        (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  simp only [GKEK.kineticCylinder, GKEK.Phase.q, WithLp.ofLp_fst,
    GKEK.Phase.mk, sub_zero, GKEK.Phase.p, smul_zero, WithLp.ofLp_snd,
    Set.mem_ofPred_eq] at hz ⊢
  rcases hz with ⟨ht₀, ht₁, hq, hp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · linarith
  · exact lt_trans hq (by norm_num)
  · exact lt_trans hp (by norm_num)

private theorem hpiAveragePointwise {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (ψ : GKEK.Phase d → ℝ) (hψrange : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1)
    (hψInt : IntegrableOn (fun z : ℝ × GKEK.Phase d => ψ z.2)
      (hpiPastCylinder (d := d)) volume)
    (f : ℝ × GKEK.Phase d → ℝ)
    (hfInt5 : IntegrableOn f
      (GKEK.kineticCylinder (d := d) 5 (by norm_num)
        (0, GKEK.Phase.mk 0 0)) volume)
    (hfpos5 : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder (d := d) 5 (by norm_num)
        (0, GKEK.Phase.mk 0 0)), 0 ≤ f z)
    (hdeficit :
      (∫ z' in hpiPastCylinder (d := d), 1 - ψ z'.2 ∂volume) /
        (volume (hpiPastCylinder (d := d))).toReal ≤ (4 * (d : ℝ) + 2) * ε)
    {z : ℝ × GKEK.Phase d} (hfz : 0 ≤ f z) :
    max (f z - (∫ z' in hpiPastCylinder (d := d), f z' ∂volume) /
        (volume (hpiPastCylinder (d := d))).toReal) 0 ≤
      max ((∫ z' in hpiPastCylinder (d := d),
        (f z - f z') * ψ z'.2 ∂volume) /
        (volume (hpiPastCylinder (d := d))).toReal) 0 +
        (4 * (d : ℝ) + 2) * ε * f z := by
  let Qm := hpiPastCylinder (d := d)
  let V := (volume Qm).toReal
  have hQmfin : volume Qm < (⊤ : ENNReal) := hpiPastCylinderFinite
  have hVpos : 0 < V := by
    exact ENNReal.toReal_pos hpiPastCylinderPositive.ne' hQmfin.ne
  have hfInt : IntegrableOn f Qm volume := hfInt5.mono_set hpiPastCylinderSubsetMain
  have hfpos : ∀ᵐ z' ∂volume.restrict Qm, 0 ≤ f z' := by
    apply Filter.Eventually.filter_mono
      (MeasureTheory.ae_mono (Measure.restrict_mono_set volume hpiPastCylinderSubsetMain))
    exact hfpos5
  have hconstInt : IntegrableOn (fun _ : ℝ × GKEK.Phase d => f z) Qm volume :=
    integrableOn_const hQmfin.ne
  have hdiffInt : IntegrableOn (fun z' => f z - f z') Qm volume :=
    hconstInt.sub hfInt
  have hψAEM : AEStronglyMeasurable (fun z' => ψ z'.2)
      (volume.restrict Qm) := hψInt.integrable.aestronglyMeasurable
  have hψBound : ∀ᵐ z' ∂volume.restrict Qm, ‖ψ z'.2‖ ≤ 1 := by
    filter_upwards [] with z'
    rw [Real.norm_eq_abs, abs_of_nonneg (hψrange z'.2).1]
    exact (hψrange z'.2).2
  have hweightedInt : IntegrableOn (fun z' => (f z - f z') * ψ z'.2) Qm volume := by
    change Integrable (fun z' => (f z - f z') * ψ z'.2) (volume.restrict Qm)
    have h := hdiffInt.integrable.bdd_mul hψAEM hψBound
    simpa [mul_comm] using h
  have hremInt : IntegrableOn (fun z' => 1 - ψ z'.2) Qm volume :=
    (integrableOn_const (μ := volume) (s := Qm) hQmfin.ne).sub hψInt
  have herrInt : IntegrableOn (fun z' => f z * (1 - ψ z'.2)) Qm volume := by
    change Integrable (fun z' => f z * (1 - ψ z'.2)) (volume.restrict Qm)
    exact hremInt.integrable.const_mul (f z)
  have hpoint : (fun z' => f z - f z') ≤ᵐ[volume.restrict Qm]
      (fun z' => (f z - f z') * ψ z'.2 + f z * (1 - ψ z'.2)) := by
    filter_upwards [hfpos] with z' hfz'
    have hψ₀ := (hψrange z'.2).1
    have hψ₁ := (hψrange z'.2).2
    have hproduct : 0 ≤ f z' * (1 - ψ z'.2) :=
      mul_nonneg hfz' (sub_nonneg.mpr hψ₁)
    nlinarith [hproduct]
  have hraw : V * f z - (∫ z' in Qm, f z' ∂volume) ≤
      (∫ z' in Qm, (f z - f z') * ψ z'.2 ∂volume) +
        f z * (∫ z' in Qm, 1 - ψ z'.2 ∂volume) := by
    have hmono := setIntegral_mono_ae_restrict hdiffInt
      (hweightedInt.add herrInt) hpoint
    simp only [Pi.add_apply] at hmono
    rw [integral_sub hconstInt.integrable hfInt.integrable,
      integral_add hweightedInt.integrable herrInt.integrable] at hmono
    simpa [V, Measure.real_def, smul_eq_mul, integral_const_mul] using hmono
  have hmean : f z - (∫ z' in Qm, f z' ∂volume) / V ≤
      (∫ z' in Qm, (f z - f z') * ψ z'.2 ∂volume) / V +
        f z * ((∫ z' in Qm, 1 - ψ z'.2 ∂volume) / V) := by
    have hdiv := div_le_div_of_nonneg_right hraw (le_of_lt hVpos)
    calc
      f z - (∫ z' in Qm, f z' ∂volume) / V =
          (V * f z - ∫ z' in Qm, f z' ∂volume) / V := by field_simp [hVpos.ne']
      _ ≤ ((∫ z' in Qm, (f z - f z') * ψ z'.2 ∂volume) +
          f z * (∫ z' in Qm, 1 - ψ z'.2 ∂volume)) / V := hdiv
      _ = (∫ z' in Qm, (f z - f z') * ψ z'.2 ∂volume) / V +
          f z * ((∫ z' in Qm, 1 - ψ z'.2 ∂volume) / V) := by field_simp [hVpos.ne']
  have herr : f z * ((∫ z' in Qm, 1 - ψ z'.2 ∂volume) / V) ≤
      (4 * (d : ℝ) + 2) * ε * f z := by
    calc
      f z * ((∫ z' in Qm, 1 - ψ z'.2 ∂volume) / V) ≤
          f z * ((4 * (d : ℝ) + 2) * ε) :=
            mul_le_mul_of_nonneg_left hdeficit hfz
      _ = (4 * (d : ℝ) + 2) * ε * f z := by ring
  have hsum : f z - (∫ z' in Qm, f z' ∂volume) / V ≤
      (∫ z' in Qm, (f z - f z') * ψ z'.2 ∂volume) / V +
        (4 * (d : ℝ) + 2) * ε * f z := hmean.trans (add_le_add le_rfl herr)
  have herrnonneg : 0 ≤ (4 * (d : ℝ) + 2) * ε * f z := by positivity
  by_cases hb : (∫ z' in Qm, (f z - f z') * ψ z'.2 ∂volume) / V ≤ 0
  · rw [max_eq_right hb]
    apply max_le
    · linarith [hsum]
    · simpa using herrnonneg
  · have hbpos : 0 ≤
        (∫ z' in Qm, (f z - f z') * ψ z'.2 ∂volume) / V := le_of_not_ge hb
    rw [max_eq_left hbpos]
    apply max_le
    · exact hsum
    · positivity

private theorem hpiCutoffPointwiseBound {d : ℕ} :
    ∃ C Cϕ : ℝ, 0 < C ∧ 0 < Cϕ ∧ C = 4 * (d : ℝ) + 2 ∧
      ∀ (ε : ℝ), 0 < ε → ε < 1 →
      ∃ ψ : GKEK.Phase d → ℝ,
        ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
        Function.support ψ ⊆ {y | ‖y.q‖ < 1 ∧ ‖y.p‖ < 1} ∧
        (∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1) ∧
        (∀ y, ψ (hpiPhaseSwap y) = ψ y) ∧
        (∀ y, ‖fderiv ℝ ψ y‖ ≤ Cϕ / ε) ∧
        ∀ (f : ℝ × GKEK.Phase d → ℝ),
          IntegrableOn f
            (GKEK.kineticCylinder (d := d) 5 (by norm_num)
              (0, GKEK.Phase.mk 0 0)) volume →
          (∀ᵐ z ∂volume.restrict
            (GKEK.kineticCylinder (d := d) 5 (by norm_num)
              (0, GKEK.Phase.mk 0 0)), 0 ≤ f z) →
          let Qminus : Set (ℝ × GKEK.Phase d) := hpiPastCylinder
          let Qone : Set (ℝ × GKEK.Phase d) :=
            GKEK.kineticCylinder (d := d) 1 (by norm_num)
              (0, GKEK.Phase.mk 0 0)
          ∀ᵐ z ∂volume.restrict Qone,
            max (f z - (∫ z' in Qminus, f z' ∂volume) /
                (volume Qminus).toReal) 0 ≤
              max ((∫ z' in Qminus, (f z - f z') * ψ z'.2 ∂volume) /
                (volume Qminus).toReal) 0 + C * ε * f z := by
  obtain ⟨_, Cϕ, _, hCϕ, hcutoff⟩ := hpiCutoffEstimate (d := d)
  refine ⟨4 * (d : ℝ) + 2, Cϕ, by positivity, hCϕ, rfl, ?_⟩
  intro ε hε hε1
  obtain ⟨ϕ, hϕsmooth, hϕcompact, hϕsupport, hϕrange, hϕinner, hϕgrad, _⟩ :=
    hcutoff ε hε hε1
  obtain ⟨ψ, hψsmooth, hψcompact, hψsupport, hψrange, hψinner,
      hψgrad, hψsymm⟩ :=
    hpiSymmetricCutoffData hε hε1 hCϕ ϕ hϕsmooth hϕcompact hϕsupport
      hϕrange hϕinner hϕgrad
  have hψcont : Continuous ψ := hψsmooth.continuous
  have hψinnerCylinder : ∀ z ∈
      GKEK.kineticCylinder (d := d) (1 - ε) (by linarith)
        (-2, GKEK.Phase.mk 0 0), ψ z.2 = 1 := by
    intro z hz
    simp only [GKEK.kineticCylinder, GKEK.Phase.q, WithLp.ofLp_fst,
      GKEK.Phase.mk, sub_zero, sub_neg_eq_add, GKEK.Phase.p, smul_zero,
      WithLp.ofLp_snd, Set.mem_ofPred_eq] at hz
    rcases hz with ⟨_, _, hq, hp⟩
    have hr : 0 ≤ 1 - ε := by linarith
    have hr2 : (1 - ε) ^ 2 ≤ 1 := by
      calc
        (1 - ε) ^ 2 ≤ 1 ^ 2 := by nlinarith
        _ = 1 := by norm_num
    have hcube : (1 - ε) ^ 3 ≤ 1 - ε := by
      calc
        (1 - ε) ^ 3 = (1 - ε) ^ 2 * (1 - ε) := by ring
        _ ≤ 1 * (1 - ε) := mul_le_mul_of_nonneg_right hr2 hr
        _ = 1 - ε := by ring
    exact hψinner z.2 (le_of_lt hq |>.trans hcube) (le_of_lt hp)
  have hdeficit := hpiCutoffDeficitBound hε hε1 ψ hψcont
    (fun y => (hψrange y).1) (fun y => (hψrange y).2) hψinnerCylinder
  refine ⟨ψ, hψsmooth, hψcompact, hψsupport, hψrange, hψsymm,
    hψgrad, ?_⟩
  intro f hfInt hfpos
  let Qone : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)
  let Qfive : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 5 (by norm_num)
      (0, GKEK.Phase.mk 0 0)
  have hψInt : IntegrableOn (fun z : ℝ × GKEK.Phase d => ψ z.2)
      hpiPastCylinder volume := by
    refine IntegrableOn.of_bound hpiPastCylinderFinite
      ((hψcont.comp continuous_snd).aestronglyMeasurable.restrict) 1 ?_
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (hψrange z.2).1]
    exact (hψrange z.2).2
  have hfposOne : ∀ᵐ z ∂volume.restrict Qone, 0 ≤ f z := by
    apply Filter.Eventually.filter_mono
      (MeasureTheory.ae_mono
        (Measure.restrict_mono_set volume hpiUnitCylinderSubsetMain))
    exact hfpos
  filter_upwards [hfposOne] with z hfz
  have hpoint := hpiAveragePointwise hε ψ hψrange hψInt f hfInt hfpos hdeficit hfz
  simpa [hpiPastCylinder, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hpoint

private noncomputable def hpiCutoffStructuralCϕ {d : ℕ} : ℝ :=
  Classical.choose (Classical.choose_spec (hpiCutoffPointwiseBound (d := d)))

private theorem hpiCutoffStructuralSpec {d : ℕ} :
    0 < 4 * (d : ℝ) + 2 ∧ 0 < hpiCutoffStructuralCϕ (d := d) ∧
      (∀ (ε : ℝ), 0 < ε → ε < 1 →
        ∃ ψ : GKEK.Phase d → ℝ,
          ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
          Function.support ψ ⊆ {y | ‖y.q‖ < 1 ∧ ‖y.p‖ < 1} ∧
          (∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1) ∧
          (∀ y, ψ (hpiPhaseSwap y) = ψ y) ∧
          (∀ y, ‖fderiv ℝ ψ y‖ ≤ hpiCutoffStructuralCϕ (d := d) / ε) ∧
          ∀ (f : ℝ × GKEK.Phase d → ℝ),
            IntegrableOn f
              (GKEK.kineticCylinder (d := d) 5 (by norm_num)
                (0, GKEK.Phase.mk 0 0)) volume →
            (∀ᵐ z ∂volume.restrict
              (GKEK.kineticCylinder (d := d) 5 (by norm_num)
                (0, GKEK.Phase.mk 0 0)), 0 ≤ f z) →
            let Qminus : Set (ℝ × GKEK.Phase d) := hpiPastCylinder
            let Qone : Set (ℝ × GKEK.Phase d) := hpiUnitCylinder
            ∀ᵐ z ∂volume.restrict Qone,
              max (f z - (∫ z' in Qminus, f z' ∂volume) /
                (volume Qminus).toReal) 0 ≤
              max ((∫ z' in Qminus, (f z - f z') * ψ z'.2 ∂volume) /
                (volume Qminus).toReal) 0 + (4 * (d : ℝ) + 2) * ε * f z) := by
  let h₁ := Classical.choose_spec (hpiCutoffPointwiseBound (d := d))
  let h₂ := Classical.choose_spec h₁
  constructor
  · rw [← h₂.2.2.1]
    exact h₂.1
  constructor
  · exact h₂.2.1
  · intro ε hε hε1
    obtain ⟨ψ, hψsmooth, hψcompact, hψsupport, hψrange, hψsymm, hψgrad, hcut⟩ :=
      h₂.2.2.2 ε hε hε1
    refine ⟨ψ, hψsmooth, hψcompact, hψsupport, hψrange, hψsymm, hψgrad, ?_⟩
    intro f hfInt hfpos
    have hcut := hcut f hfInt hfpos
    rw [h₂.2.2.1] at hcut
    exact hcut

set_option linter.style.haveILetI false in
set_option maxHeartbeats 400000 in
-- The two finite-cylinder measure instances and the nested set-integral comparison
-- make this integrated cutoff estimate exceed Lean's default heartbeat budget.
set_option linter.style.haveILetI false in
private theorem hpiCutoffIntegralReduction {d : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1)
    (f : ℝ × GKEK.Phase d → ℝ)
    (hfInt : IntegrableOn f
      (GKEK.kineticCylinder (d := d) 5 (by norm_num)
        (0, GKEK.Phase.mk 0 0)) volume)
    (hfpos : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder (d := d) 5 (by norm_num)
        (0, GKEK.Phase.mk 0 0)), 0 ≤ f z) :
    ∃ ψ : GKEK.Phase d → ℝ,
        ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
        Function.support ψ ⊆ {y | ‖y.q‖ < 1 ∧ ‖y.p‖ < 1} ∧
        (∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1) ∧
        (∀ y, ψ (hpiPhaseSwap y) = ψ y) ∧
        (∀ y, ‖fderiv ℝ ψ y‖ ≤ hpiCutoffStructuralCϕ (d := d) / ε) ∧
        ∀ η : ℝ, 0 < η → η < 1 →
          let Qone : Set (ℝ × GKEK.Phase d) := hpiUnitCylinder
          let Qminus : Set (ℝ × GKEK.Phase d) := hpiPastCylinder
          let E : Set (ℝ × GKEK.Phase d) := Qone ∩ {z | z.1 ≤ -η}
          let V : ℝ := (volume Qminus).toReal
          let fAvg : ℝ := V⁻¹ * ∫ z in Qminus, f z ∂volume
          IntegrableOn (fun z =>
            max ((∫ z' in Qminus, (f z - f z') * ψ z'.2 ∂volume) / V) 0) E volume ∧
          (∫ z in E, max (f z - fAvg) 0 ∂volume) ≤
            (∫ z in E,
              max ((∫ z' in Qminus, (f z - f z') * ψ z'.2 ∂volume) / V) 0 +
                (4 * (d : ℝ) + 2) * ε * f z ∂volume) := by
  let Cϕ := hpiCutoffStructuralCϕ (d := d)
  have hcutoff := (hpiCutoffStructuralSpec (d := d)).2.2
  have hCϕ : 0 < Cϕ := (hpiCutoffStructuralSpec (d := d)).2.1
  obtain ⟨ψ, hψsmooth, hψcompact, hψsupport, hψrange, hψsymm, hψgrad, hcutoffF⟩ :=
    hcutoff ε hε hε1
  refine ⟨ψ, hψsmooth, hψcompact, hψsupport, hψrange, hψsymm, hψgrad, ?_⟩
  intro η hη hη1
  let Qone : Set (ℝ × GKEK.Phase d) := hpiUnitCylinder
  let Qminus : Set (ℝ × GKEK.Phase d) := hpiPastCylinder
  let Qfive : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 5 (by norm_num)
      (0, GKEK.Phase.mk 0 0)
  let E : Set (ℝ × GKEK.Phase d) := Qone ∩ {z | z.1 ≤ -η}
  let V : ℝ := (volume Qminus).toReal
  let fAvg : ℝ := V⁻¹ * ∫ z in Qminus, f z ∂volume
  let μm : Measure (ℝ × GKEK.Phase d) := volume.restrict Qminus
  let μE : Measure (ℝ × GKEK.Phase d) := volume.restrict E
  let H : ℝ → ℝ := fun a =>
    ∫ z' in Qminus, |(a - f z') * ψ z'.2| ∂volume
  have hQoneMeas : MeasurableSet Qone := by
    dsimp [Qone, hpiUnitCylinder]
    exact hpiKineticCylinderMeasurable 1 (by norm_num) _
  have hQminusMeas : MeasurableSet Qminus := by
    dsimp [Qminus, hpiPastCylinder]
    exact hpiKineticCylinderMeasurable 1 (by norm_num) _
  have hEmeas : MeasurableSet E :=
    hQoneMeas.inter (measurableSet_le measurable_fst measurable_const)
  have hEsub : E ⊆ Qone := Set.inter_subset_left
  have hEfinite : volume E < (⊤ : ENNReal) := by
    apply (measure_mono hEsub).trans_lt
    exact hpiUnitCylinderFinite
  have hQmfinite : volume Qminus < (⊤ : ENNReal) := hpiPastCylinderFinite
  have hQmpos : 0 < volume Qminus := hpiPastCylinderPositive
  have hVpos : 0 < V := by
    dsimp [V]
    exact ENNReal.toReal_pos hQmpos.ne' hQmfinite.ne
  have hFintQm : IntegrableOn f Qminus volume :=
    hfInt.mono_set (hpiPastCylinderSubsetMain (d := d))
  have hFintE : IntegrableOn f E volume := by
    apply hfInt.mono_set
    exact hEsub.trans (hpiUnitCylinderSubsetMain (d := d))
  have hfposQm : ∀ᵐ z ∂μm, 0 ≤ f z := by
    exact hfpos.filter_mono
      (ae_mono (Measure.restrict_mono_set volume
        (hpiPastCylinderSubsetMain (d := d))))
  have hfposE : ∀ᵐ z ∂μE, 0 ≤ f z := by
    exact hfpos.filter_mono
      (ae_mono (Measure.restrict_mono_set volume
        (hEsub.trans (hpiUnitCylinderSubsetMain (d := d)))))
  have hmeanNonneg : 0 ≤ ∫ z in Qminus, f z ∂volume := by
    exact integral_nonneg_of_ae hfposQm
  have hAvgNonneg : 0 ≤ fAvg := by
    dsimp [fAvg, V]
    positivity
  have hψcont : Continuous ψ := hψsmooth.continuous
  have hψInt : IntegrableOn (fun z : ℝ × GKEK.Phase d => ψ z.2)
      Qminus volume := by
    refine IntegrableOn.of_bound hQmfinite
      ((hψcont.comp continuous_snd).aestronglyMeasurable.restrict) 1 ?_
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (hψrange z.2).1]
    exact (hψrange z.2).2
  letI instHpiCutoffPastFinite : IsFiniteMeasure μm := by
    refine ⟨?_⟩
    simpa [μm, Measure.restrict_apply_univ] using hQmfinite
  have hHlip : LipschitzWith (Real.toNNReal
      (∫ z' in Qminus, ψ z'.2 ∂volume)) H := by
    have hψμ : Integrable (fun z' : ℝ × GKEK.Phase d => ψ z'.2) μm := hψInt
    have hfμ : Integrable f μm := hFintQm
    have hrangeμ : ∀ᵐ z' ∂μm, 0 ≤ ψ z'.2 ∧ ψ z'.2 ≤ 1 :=
      Filter.Eventually.of_forall (fun z' => hψrange z'.2)
    have hlip := hpiAbsAverageLipschitz f (fun z' => ψ z'.2)
      hψμ hrangeμ hfμ
    simpa [H, μm] using hlip
  have hHcont : Continuous H := hHlip.continuous
  have hHzero : 0 ≤ H 0 := by
    apply integral_nonneg_of_ae
    exact ae_of_all _ fun z' => abs_nonneg _
  have hψMass : 0 ≤ ∫ z' in Qminus, ψ z'.2 ∂volume := by
    exact integral_nonneg_of_ae
      (Filter.Eventually.of_forall fun z' => (hψrange z'.2).1)
  have hHbound (a : ℝ) : H a ≤ H 0 + |a| *
      (∫ z' in Qminus, ψ z'.2 ∂volume) := by
    have hdist := hHlip.dist_le_mul a 0
    have hcoe : (Real.toNNReal (∫ z' in Qminus, ψ z'.2 ∂volume) : ℝ) =
        ∫ z' in Qminus, ψ z'.2 ∂volume := Real.coe_toNNReal _ hψMass
    have habs : |H a - H 0| ≤ |a| *
        (∫ z' in Qminus, ψ z'.2 ∂volume) := by
      simpa [Real.dist_eq, hcoe, abs_zero, abs_sub_comm, mul_comm] using hdist
    have := le_abs_self (H a - H 0)
    linarith
  have hmaxFun : Continuous (fun x : ℝ => max (x - fAvg) 0) :=
    (continuous_id.sub continuous_const).max continuous_const
  have hmaxMeas : AEStronglyMeasurable
      (fun z => max (f z - fAvg) 0) μE :=
    hmaxFun.comp_aestronglyMeasurable hFintE.aestronglyMeasurable
  have hmaxbound : ∀ᵐ z ∂μE,
      ‖max (f z - fAvg) 0‖ ≤ ‖f z‖ := by
    filter_upwards [hfposE] with z hfz
    have hmaxpos : 0 ≤ max (f z - fAvg) 0 := le_max_right _ _
    have hmaxle : max (f z - fAvg) 0 ≤ f z := max_le (by linarith) hfz
    rw [Real.norm_eq_abs, abs_of_nonneg hmaxpos,
      Real.norm_eq_abs, abs_of_nonneg hfz]
    exact hmaxle
  have hmaxInt : Integrable
      (fun z => max (f z - fAvg) 0) μE := (hFintE.norm).mono' hmaxMeas hmaxbound
  have hHmeas : AEStronglyMeasurable (fun z => H (f z)) μE :=
    hHcont.comp_aestronglyMeasurable hFintE.aestronglyMeasurable
  have hHmajor : Integrable
      (fun z => H 0 + (∫ z' in Qminus, ψ z'.2 ∂volume) * ‖f z‖) μE := by
    letI instHpiCutoffInteriorFinite : IsFiniteMeasure μE := by
      refine ⟨?_⟩
      simpa [μE, Measure.restrict_apply_univ] using hEfinite
    exact (integrable_const (H 0)).add
      ((hFintE.norm).const_mul (∫ z' in Qminus, ψ z'.2 ∂volume))
  have hHboundAE : ∀ᵐ z ∂μE, ‖H (f z)‖ ≤
      H 0 + (∫ z' in Qminus, ψ z'.2 ∂volume) * ‖f z‖ := by
    filter_upwards [] with z
    have hHa := hHbound (f z)
    have hHfz : 0 ≤ H (f z) := by
      apply integral_nonneg_of_ae
      exact ae_of_all _ fun z' => abs_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hHfz]
    simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg hψMass, mul_comm] using hHa
  have hHint : Integrable (fun z => H (f z)) μE := hHmajor.mono' hHmeas hHboundAE
  have hcutAE := hcutoffF f hfInt hfpos
  have hcutAE_E : ∀ᵐ z ∂μE,
      max (f z - (∫ z' in Qminus, f z' ∂volume) / (volume Qminus).toReal) 0 ≤
        max ((∫ z' in Qminus, (f z - f z') * ψ z'.2 ∂volume) /
        (volume Qminus).toReal) 0 + (4 * (d : ℝ) + 2) * ε * f z := by
    exact hcutAE.filter_mono
      (ae_mono (Measure.restrict_mono_set volume hEsub))
  have hinner (z : ℝ × GKEK.Phase d) :
      max ((∫ z' in Qminus, (f z - f z') * ψ z'.2 ∂volume) / V) 0 ≤ H (f z) / V := by
    have hdiffInt : Integrable (fun z' => f z - f z') μm :=
      (integrable_const (f z)).sub hFintQm
    have hpsiBound : ∀ᵐ z' ∂μm, ‖ψ z'.2‖ ≤ 1 := by
      filter_upwards [] with z'
      rw [Real.norm_eq_abs, abs_of_nonneg (hψrange z'.2).1]
      exact (hψrange z'.2).2
    have hweightedInt : Integrable
        (fun z' => (f z - f z') * ψ z'.2) μm :=
      hdiffInt.mul_bdd ((hψcont.comp continuous_snd).aestronglyMeasurable) hpsiBound
    have habs :
        |∫ z' in Qminus, (f z - f z') * ψ z'.2 ∂volume| ≤
          ∫ z' in Qminus, |(f z - f z') * ψ z'.2| ∂volume :=
      abs_integral_le_integral_abs
    have hnum : ∫ z' in Qminus, (f z - f z') * ψ z'.2 ∂volume ≤ H (f z) := by
      exact (le_abs_self _).trans (by simpa [H] using habs)
    have hHnonneg : 0 ≤ H (f z) := by
      apply integral_nonneg_of_ae
      exact ae_of_all _ fun z' => abs_nonneg _
    refine max_le ?_ (div_nonneg hHnonneg hVpos.le)
    exact div_le_div_of_nonneg_right hnum hVpos.le
  let a : ℝ := ∫ z' in Qminus, ψ z'.2 ∂volume
  let b : ℝ := ∫ z' in Qminus, f z' * ψ z'.2 ∂volume
  let S : ℝ → ℝ := fun x => max ((x * a - b) / V) 0
  have hprodInt : Integrable (fun z' => f z' * ψ z'.2) μm :=
    hFintQm.mul_bdd ((hψcont.comp continuous_snd).aestronglyMeasurable) (by
      filter_upwards [] with z'
      rw [Real.norm_eq_abs, abs_of_nonneg (hψrange z'.2).1]
      exact (hψrange z'.2).2)
  have hsigned (z : ℝ × GKEK.Phase d) :
      (∫ z' in Qminus, (f z - f z') * ψ z'.2 ∂volume) =
        f z * a - b := by
    have hfirst : Integrable (fun z' => f z * ψ z'.2) μm :=
      hψInt.const_mul (f z)
    have hsplit : (fun z' => (f z - f z') * ψ z'.2) =
        (fun z' => f z * ψ z'.2) - (fun z' => f z' * ψ z'.2) := by
      funext z'
      change (f z - f z') * ψ z'.2 =
        f z * ψ z'.2 - f z' * ψ z'.2
      ring
    calc
      (∫ z' in Qminus, (f z - f z') * ψ z'.2 ∂volume) =
          (∫ z' in Qminus, f z * ψ z'.2 ∂volume) -
            (∫ z' in Qminus, f z' * ψ z'.2 ∂volume) := by
        change (∫ z', (f z - f z') * ψ z'.2 ∂μm) =
          (∫ z', f z * ψ z'.2 ∂μm) -
            (∫ z', f z' * ψ z'.2 ∂μm)
        rw [hsplit]
        change (∫ z', f z * ψ z'.2 - f z' * ψ z'.2 ∂μm) = _
        rw [integral_sub hfirst hprodInt]
      _ = f z * a - b := by
        change (∫ z', f z * ψ z'.2 ∂μm) -
            (∫ z', f z' * ψ z'.2 ∂μm) = _
        rw [integral_const_mul]
  have hScont : Continuous S := by
    dsimp [S]
    fun_prop
  have hSmeas : AEStronglyMeasurable (fun z => S (f z)) μE :=
    hScont.comp_aestronglyMeasurable hFintE.aestronglyMeasurable
  have hSbound : ∀ᵐ z ∂μE,
      ‖S (f z)‖ ≤ H (f z) / V := by
    filter_upwards [] with z
    have hs := hinner z
    rw [hsigned z] at hs
    have hnonneg : 0 ≤ max ((f z * a - b) / V) 0 := le_max_right _ _
    simpa [S, Real.norm_eq_abs, abs_of_nonneg hnonneg] using hs
  have hSInt : Integrable (fun z => S (f z)) μE := by
    exact (hHint.div_const V).mono' hSmeas hSbound
  have hSignedRInt : Integrable
      (fun z => S (f z) + (4 * (d : ℝ) + 2) * ε * f z) μE :=
    hSInt.add (hFintE.const_mul ((4 * (d : ℝ) + 2) * ε))
  have hpoint : ∀ᵐ z ∂μE,
      max (f z - fAvg) 0 ≤
        S (f z) + (4 * (d : ℝ) + 2) * ε * f z := by
    filter_upwards [hcutAE_E] with z hz
    have hAvgEq : fAvg =
        (∫ z' in Qminus, f z' ∂volume) / (volume Qminus).toReal := by
      dsimp [fAvg, V]
      field_simp [hVpos.ne']
    rw [hAvgEq]
    rw [hsigned z] at hz
    simpa [S, V] using hz
  have hfinal := setIntegral_mono_ae_restrict hmaxInt hSignedRInt hpoint
  have hSvalue (z : ℝ × GKEK.Phase d) :
      S (f z) =
        max ((∫ z' in Qminus, (f z - f z') * ψ z'.2 ∂volume) / V) 0 := by
    rw [hsigned z]
  have hScongr : (∫ z in E,
      S (f z) + (4 * (d : ℝ) + 2) * ε * f z ∂volume) =
      ∫ z in E,
        max ((∫ z' in Qminus, (f z - f z') * ψ z'.2 ∂volume) / V) 0 +
          (4 * (d : ℝ) + 2) * ε * f z ∂volume := by
    change (∫ z, S (f z) + (4 * (d : ℝ) + 2) * ε * f z ∂μE) =
      ∫ z, max ((∫ z' in Qminus, (f z - f z') * ψ z'.2 ∂volume) / V) 0 +
          (4 * (d : ℝ) + 2) * ε * f z ∂μE
    apply integral_congr_ae
    filter_upwards [] with z
    rw [hSvalue z]
  rw [hScongr] at hfinal
  have hfavgDef : fAvg = (volume Qminus).toReal⁻¹ *
      ∫ z in Qminus, f z ∂volume := rfl
  have hVdef : V = (volume Qminus).toReal := rfl
  have hAverageInt : IntegrableOn
      (fun z => max ((∫ z' in Qminus, (f z - f z') * ψ z'.2 ∂volume) / V) 0)
      E volume := by
    change Integrable (fun z => max
      ((∫ z' in Qminus, (f z - f z') * ψ z'.2 ∂volume) / V) 0) μE
    exact hSInt.congr (Filter.Eventually.of_forall fun z => hSvalue z)
  refine ⟨hAverageInt, ?_⟩
  simpa [E, Qone, Qminus, V, fAvg, H, μE, μm,
    hpiUnitCylinder, hpiPastCylinder, div_eq_mul_inv] using hfinal

set_option linter.style.haveILetI false in
private theorem hpiCutoffErrorL2Bound {d : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1)
    (f : ℝ × GKEK.Phase d → ℝ)
    (hf : MemLp f 2 (volume.restrict
      (GKEK.kineticCylinder (d := d) 5 (by norm_num)
        (0, GKEK.Phase.mk 0 0))))
    (hfpos : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder (d := d) 5 (by norm_num)
        (0, GKEK.Phase.mk 0 0)), 0 ≤ f z) :
      ∫ z in hpiUnitCylinder (d := d),
        (4 * (d : ℝ) + 2) * ε * f z ∂volume ≤
      (4 * (d : ℝ) + 2) * ε ^ (1 / 3 : ℝ) *
        (volume (hpiUnitCylinder (d := d))).toReal ^ (1 / 2 : ℝ) *
          (eLpNorm f 2 (volume.restrict
            (GKEK.kineticCylinder (d := d) 5 (by norm_num)
              (0, GKEK.Phase.mk 0 0)))).toReal := by
  let E : Set (ℝ × GKEK.Phase d) := hpiUnitCylinder (d := d)
  let μE : Measure (ℝ × GKEK.Phase d) := volume.restrict E
  let μ5 : Measure (ℝ × GKEK.Phase d) := volume.restrict
    (GKEK.kineticCylinder (d := d) 5 (by norm_num)
      (0, GKEK.Phase.mk 0 0))
  have hEsub : E ⊆ hpiUnitCylinder := by
    intro z hz
    exact hz
  have hμE5 : μE ≤ μ5 := by
    exact Measure.restrict_mono_set volume
      (hEsub.trans (hpiUnitCylinderSubsetMain (d := d)))
  have hfE : MemLp f 2 μE := hf.mono_measure hμE5
  have hfEpos : ∀ᵐ z ∂μE, 0 ≤ f z :=
    hfpos.filter_mono (ae_mono hμE5)
  letI instHpiCutoffErrorFinite : IsFiniteMeasure μE := by
    refine ⟨?_⟩
    have hEfinite : volume E < (⊤ : ENNReal) := by
      exact (measure_mono hEsub).trans_lt hpiUnitCylinderFinite
    simpa [μE, Measure.restrict_apply_univ] using hEfinite
  have hConstMem : MemLp (fun _ : ℝ × GKEK.Phase d => (1 : ℝ)) 2 μE :=
    memLp_const 1
  have hfEreal : MemLp f (ENNReal.ofReal 2) μE := by simpa using hfE
  have hConstMemReal :
      MemLp (fun _ : ℝ × GKEK.Phase d => (1 : ℝ)) (ENNReal.ofReal 2) μE := by
    simpa using hConstMem
  have hHolder := integral_mul_norm_le_Lp_mul_Lq
    Real.HolderConjugate.two_two hfEreal hConstMemReal
  have hNormEq :
      (eLpNorm f 2 μE).toReal =
        (∫ z, ‖f z‖ ^ (2 : ℝ) ∂μE) ^ (1 / 2 : ℝ) := by
    have hformula := hfE.eLpNorm_eq_integral_rpow_norm
      (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞))
    rw [hformula, ENNReal.toReal_ofReal]
    · congr 1
      norm_num
    · exact Real.rpow_nonneg
        (integral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => by positivity)) _
  have hConstIntegral :
      ∫ z, ‖(1 : ℝ)‖ ^ (2 : ℝ) ∂μE = (volume E).toReal := by
    simp [μE, Measure.real_def]
  rw [hConstIntegral, ← hNormEq] at hHolder
  have hEvolume : (volume E).toReal ≤
      (volume (hpiUnitCylinder (d := d))).toReal := by
    apply ENNReal.toReal_mono hpiUnitCylinderFinite.ne
    exact measure_mono hEsub
  have hEmeasureFactor : (volume E).toReal ^ (1 / 2 : ℝ) ≤
      (volume (hpiUnitCylinder (d := d))).toReal ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hEvolume (by norm_num)
  have hNormMono : (eLpNorm f 2 μE).toReal ≤
      (eLpNorm f 2 μ5).toReal := by
    apply ENNReal.toReal_mono hf.eLpNorm_ne_top
    exact eLpNorm_mono_measure f hμE5
  have hIntegralBound : ∫ z, f z ∂μE ≤
      (eLpNorm f 2 μ5).toReal *
        (volume (hpiUnitCylinder (d := d))).toReal ^ (1 / 2 : ℝ) := by
    have hnormIntegral : ∫ z, ‖f z‖ ∂μE = ∫ z, f z ∂μE :=
      integral_congr_ae (hfEpos.mono fun _ hz => by
        simp [Real.norm_eq_abs, abs_of_nonneg hz])
    calc
      ∫ z, f z ∂μE ≤
          (eLpNorm f 2 μE).toReal * (volume E).toReal ^ (1 / 2 : ℝ) := by
            rw [← hnormIntegral]
            simpa [Real.norm_eq_abs] using hHolder
      _ ≤ (eLpNorm f 2 μ5).toReal *
          (volume (hpiUnitCylinder (d := d))).toReal ^ (1 / 2 : ℝ) := by
            exact mul_le_mul hNormMono hEmeasureFactor
              (by positivity) (by positivity)
  have hεpow : ε ≤ ε ^ (1 / 3 : ℝ) := by
    have hpow : (ε : ℝ) ^ (1 : ℝ) ≤ ε ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hε hε1.le
        (show (1 / 3 : ℝ) ≤ 1 by norm_num)
    simpa only [Real.rpow_one] using hpow
  have hcoeff : 0 ≤ (4 * (d : ℝ) + 2) * ε := by positivity
  have hscaled :
      ∫ z, (4 * (d : ℝ) + 2) * ε * f z ∂μE =
        ((4 * (d : ℝ) + 2) * ε) * (∫ z, f z ∂μE) := by
    rw [integral_const_mul]
  change ∫ z, (4 * (d : ℝ) + 2) * ε * f z ∂μE ≤ _
  rw [hscaled]
  calc
    ((4 * (d : ℝ) + 2) * ε) * (∫ z, f z ∂μE) ≤
        ((4 * (d : ℝ) + 2) * ε) *
          ((eLpNorm f 2 μ5).toReal *
            (volume hpiUnitCylinder).toReal ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hIntegralBound hcoeff
    _ ≤ (4 * (d : ℝ) + 2) * ε ^ (1 / 3 : ℝ) *
        (volume (hpiUnitCylinder (d := d))).toReal ^ (1 / 2 : ℝ) *
          (eLpNorm f 2 μ5).toReal := by
      have hNormNonneg : 0 ≤ (eLpNorm f 2 μ5).toReal := ENNReal.toReal_nonneg
      have hVolNonneg : 0 ≤
          (volume (hpiUnitCylinder (d := d))).toReal ^ (1 / 2 : ℝ) := by positivity
      have hcoefε : (4 * (d : ℝ) + 2) * ε ≤
          (4 * (d : ℝ) + 2) * ε ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left hεpow (by positivity)
      nlinarith [mul_nonneg hNormNonneg hVolNonneg]

private theorem hpiTopTimeMonotoneLimit {d : ℕ}
    (g : ℝ × GKEK.Phase d → ℝ)
    (hgInt : IntegrableOn g (hpiUnitCylinder (d := d)) volume)
    (M : ℝ)
    (hbound : ∀ n : ℕ,
      ∫ z in hpiUnitCylinder (d := d) ∩
        {z | z.1 ≤ -(1 / ((n : ℝ) + 1))}, g z ∂volume ≤ M) :
    ∫ z in hpiUnitCylinder (d := d), g z ∂volume ≤ M := by
  let Q : Set (ℝ × GKEK.Phase d) := hpiUnitCylinder
  let U : Set (ℝ × GKEK.Phase d) := Q ∩ {z | z.1 < 0}
  let E : ℕ → Set (ℝ × GKEK.Phase d) := fun n =>
    Q ∩ {z | z.1 ≤ -(1 / ((n : ℝ) + 1))}
  have hQmeas : MeasurableSet Q := by
    dsimp [Q, hpiUnitCylinder]
    exact hpiKineticCylinderMeasurable 1 (by norm_num) _
  have hUmeas : MeasurableSet U :=
    hQmeas.inter (measurableSet_lt measurable_fst measurable_const)
  have hEmeas (n : ℕ) : MeasurableSet (E n) := by
    apply hQmeas.inter
    exact measurableSet_le measurable_fst measurable_const
  have hE_mono : Monotone E := by
    intro n m hnm z hz
    rcases hz with ⟨hzQ, hzt⟩
    change z.1 ≤ -(1 / ((n : ℝ) + 1)) at hzt
    refine ⟨hzQ, ?_⟩
    have hnm' : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right hnm 1
    have hrecip : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hnm'
    exact hzt.trans (by nlinarith)
  have hUnion : (⋃ n, E n) = U := by
    ext z
    constructor
    · intro hz
      rcases Set.mem_iUnion.mp hz with ⟨n, hn⟩
      rcases hn with ⟨hzQ, hzt⟩
      change z.1 ≤ -(1 / ((n : ℝ) + 1)) at hzt
      refine ⟨hzQ, ?_⟩
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      change z.1 < 0
      exact lt_of_le_of_lt hzt (by linarith)
    · intro hz
      rcases hz with ⟨hzQ, hzt⟩
      have ha : 0 < -z.1 := neg_pos.mpr hzt
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (-z.1))
      have hn' : 1 / (-z.1) < (n : ℝ) := by exact_mod_cast hn
      have hna : 1 < (n : ℝ) * (-z.1) := by
        have hh := (div_lt_iff₀ ha).mp hn'
        nlinarith
      have hna' : 1 < ((n : ℝ) + 1) * (-z.1) := by
        have hmore : 0 < -z.1 := ha
        nlinarith
      have hrecip : 1 / ((n : ℝ) + 1) ≤ -z.1 := by
        apply (div_le_iff₀ (by positivity)).2
        nlinarith
      apply Set.mem_iUnion.mpr
      refine ⟨n, hzQ, ?_⟩
      change z.1 ≤ -(1 / ((n : ℝ) + 1))
      linarith
  have hfi : IntegrableOn g (⋃ n, E n) volume := by
    rw [hUnion]
    exact hgInt.mono_set Set.inter_subset_left
  have hTendsto := tendsto_setIntegral_of_monotone hEmeas hE_mono hfi
  have hUnionBound : ∫ z in U, g z ∂volume ≤ M := by
    have hEventually : ∀ᶠ n : ℕ in Filter.atTop,
        (∫ z in E n, g z ∂volume) ∈ Set.Iic M :=
      Filter.Eventually.of_forall fun n => by
        simpa [E, Q] using hbound n
    have hlim := isClosed_Iic.mem_of_tendsto hTendsto hEventually
    simpa [hUnion] using hlim
  have hQtime : ∀ z ∈ Q, z.1 ≤ 0 := by
    intro z hz
    simp only [Q, hpiUnitCylinder, GKEK.kineticCylinder, GKEK.Phase.q,
      WithLp.ofLp_fst, GKEK.Phase.mk, sub_zero, GKEK.Phase.p, smul_zero,
      WithLp.ofLp_snd, Set.mem_ofPred_eq, one_pow] at hz
    exact hz.2.1
  have hFace : volume {z : ℝ × GKEK.Phase d | z.1 = 0} = 0 := by
    rw [show {z : ℝ × GKEK.Phase d | z.1 = 0} =
      ({0} : Set ℝ) ×ˢ Set.univ by
        ext z
        simp,
      Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hQdiffNull : volume (Q \ U) = 0 := by
    apply measure_mono_null ?_ hFace
    intro z hz
    have hzQ : z ∈ Q := hz.1
    have hzt : z.1 ≤ 0 := hQtime z hzQ
    have hnot : ¬ z.1 < 0 := by
      intro hlt
      exact hz.2 ⟨hzQ, hlt⟩
    exact le_antisymm hzt (le_of_not_gt hnot)
  have hQindicator :
      Q.indicator g =ᵐ[volume] U.indicator g := by
    have hAE : ∀ᵐ z ∂volume, z ∉ Q \ U := by
      rw [ae_iff]
      simp only [not_not]
      change volume (Q \ U) = 0
      exact hQdiffNull
    filter_upwards [hAE] with z hz
    by_cases hQz : z ∈ Q
    · have hUz : z ∈ U := by
        by_contra hnot
        exact hz ⟨hQz, hnot⟩
      simp [Set.indicator_of_mem, hQz, hUz]
    · have hnotU : z ∉ U := fun hu => hQz hu.1
      simp [Set.indicator_of_notMem, hQz, hnotU]
  have hQeq : ∫ z in Q, g z ∂volume = ∫ z in U, g z ∂volume := by
    calc
      ∫ z in Q, g z ∂volume = ∫ z, Q.indicator g z ∂volume := by
        rw [integral_indicator hQmeas]
      _ = ∫ z, U.indicator g z ∂volume := integral_congr_ae hQindicator
      _ = ∫ z in U, g z ∂volume := by rw [integral_indicator hUmeas]
  simpa [Q] using hQeq ▸ hUnionBound

private theorem hpiENNRealL1Conversion {d : ℕ} {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure β} {ξ : Measure γ}
    (u : α → ℝ) (g : β → GKEK.Pos d) (f : γ → ℝ)
    (hu : Integrable u μ) (huPos : ∀ᵐ x ∂μ, 0 ≤ u x)
    (hg : MemLp g 1 ν) (hf : MemLp f 2 ξ)
    (C a b : ℝ) (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hreal : ∫ x, u x ∂μ ≤ C *
      (a * (eLpNorm g 1 ν).toReal + b * (eLpNorm f 2 ξ).toReal)) :
    eLpNorm u 1 μ ≤ ENNReal.ofReal C *
      (ENNReal.ofReal a * eLpNorm g 1 ν + ENNReal.ofReal b * eLpNorm f 2 ξ) := by
  have hnorm : ∫ x, ‖u x‖ ∂μ = ∫ x, u x ∂μ := by
    apply integral_congr_ae
    filter_upwards [huPos] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx]
  have huNorm : eLpNorm u 1 μ = ENNReal.ofReal (∫ x, u x ∂μ) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hu.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hu, hnorm]
  calc
    eLpNorm u 1 μ = ENNReal.ofReal (∫ x, u x ∂μ) := huNorm
    _ ≤ ENNReal.ofReal
        (C * (a * (eLpNorm g 1 ν).toReal +
          b * (eLpNorm f 2 ξ).toReal)) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal C *
        (ENNReal.ofReal a * eLpNorm g 1 ν +
          ENNReal.ofReal b * eLpNorm f 2 ξ) := by
      rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_toReal hg.eLpNorm_ne_top,
        ← ENNReal.ofReal_toReal hf.eLpNorm_ne_top,
        ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb]
      simp only [ENNReal.toReal_ofReal (by positivity :
          0 ≤ (eLpNorm g 1 ν).toReal),
        ENNReal.toReal_ofReal (by positivity : 0 ≤ (eLpNorm f 2 ξ).toReal)]

private theorem hpiFiveCylinderFinite {d : ℕ} :
    volume (GKEK.kineticCylinder (d := d) 5 (by norm_num)
      (0, GKEK.Phase.mk 0 0)) < (⊤ : ENNReal) := by
  rw [(GKEK.Internal.Regularity.cylinders (d := d) 5 (by norm_num)
    (0, GKEK.Phase.mk 0 0)).2.2.2]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hpiUnitCylinderFinite

private theorem hpiThreeCylinderSubsetFive {d : ℕ} :
    GKEK.kineticCylinder (d := d) 3 (by norm_num)
      (0, GKEK.Phase.mk 0 0) ⊆
    GKEK.kineticCylinder (d := d) 5 (by norm_num)
      (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  simp only [GKEK.kineticCylinder, GKEK.Phase.q, WithLp.ofLp_fst,
    GKEK.Phase.mk, sub_zero, GKEK.Phase.p, smul_zero, WithLp.ofLp_snd,
    Set.mem_ofPred_eq] at hz ⊢
  rcases hz with ⟨ht₀, ht₁, hq, hp⟩
  refine ⟨?_, ht₁, ?_, ?_⟩
  · nlinarith
  · exact lt_trans hq (by norm_num)
  · exact lt_trans hp (by norm_num)

-- This assembly combines the rough-average estimate with the position,
-- flux, cutoff, and top-time lemmas through several restricted measures.
set_option linter.style.haveILetI false in
set_option maxHeartbeats 800000 in
-- The exact frozen target exhausts 400000 heartbeats during whnf before proof elaboration.
/-- The kinetic Poincaré inequality with error terms. -/
theorem poincareInequality {d : ℕ} (lam Λ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
        (B : ℝ × GKEK.Phase d → GKEK.Pos d)
        (f : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d),
        GKEK.Internal.Regularity.CoefficientClass lam Λ A B (fun _ => 0) →
        GKEK.WeakSubsolutionWithGradient
          (GKEK.kineticOpenCylinder (d := d) 5 (by norm_num)
            (0, GKEK.Phase.mk 0 0)) A B (fun _ => 0) f G →
        MemLp f 2 (volume.restrict
          (GKEK.kineticCylinder (d := d) 5 (by norm_num)
            (0, GKEK.Phase.mk 0 0))) →
        MemLp G 2 (volume.restrict
          (GKEK.kineticCylinder (d := d) 5 (by norm_num)
            (0, GKEK.Phase.mk 0 0))) →
        (∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder (d := d) 5 (by norm_num)
            (0, GKEK.Phase.mk 0 0)), 0 ≤ f z) →
        let Qminus : Set (ℝ × GKEK.Phase d) :=
          GKEK.kineticCylinder (d := d) 1 (by norm_num)
            (-2, GKEK.Phase.mk 0 0)
        let Qone : Set (ℝ × GKEK.Phase d) :=
          GKEK.kineticCylinder (d := d) 1 (by norm_num)
            (0, GKEK.Phase.mk 0 0)
        let Qfive : Set (ℝ × GKEK.Phase d) :=
          GKEK.kineticCylinder (d := d) 5 (by norm_num)
            (0, GKEK.Phase.mk 0 0)
        let fAvg : ℝ := (volume Qminus).toReal⁻¹ * ∫ z in Qminus, f z ∂volume
        eLpNorm (fun z => max (f z - fAvg) 0) 1 (volume.restrict Qone) ≤
          ENNReal.ofReal C *
            (ENNReal.ofReal (Real.rpow ε (-((d : ℝ) + 2))) *
                eLpNorm G 1 (volume.restrict Qfive) +
              ENNReal.ofReal (Real.rpow ε (1 / 3 : ℝ)) *
                eLpNorm f 2 (volume.restrict Qfive)) := by
  obtain ⟨Cpos, hCpos, hposition⟩ := hpiPositionShiftBound (d := d) lam Λ
  obtain ⟨Crough, hCrough, hrough⟩ := hpi_rough_weighted_average (d := d)
  obtain ⟨ρ, hρsmooth, hρcompact, hρnonneg, hρmass⟩ := hpiNormalizedKernelData (d := d)
  let Cϕ : ℝ := hpiCutoffStructuralCϕ (d := d)
  let k : ℝ := ((d : ℝ) + 1) * |Λ|
  let C : ℝ := Crough * (Cpos + (1 + k * (1 + Cϕ))) +
    (4 * (d : ℝ) + 2) * (volume (hpiUnitCylinder (d := d))).toReal ^ (1 / 2 : ℝ)
  have hCϕ : 0 < Cϕ := (hpiCutoffStructuralSpec (d := d)).2.1
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro ε hε hε1 A B f G hcoef hweak hf hG hnonneg
  dsimp only
  let Qminus : Set (ℝ × GKEK.Phase d) := hpiPastCylinder (d := d)
  let Qone : Set (ℝ × GKEK.Phase d) := hpiUnitCylinder (d := d)
  let Qfive : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 5 (by norm_num)
      (0, GKEK.Phase.mk 0 0)
  let Qthree : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 3 (by norm_num)
      (0, GKEK.Phase.mk 0 0)
  let μ5 : Measure (ℝ × GKEK.Phase d) := volume.restrict Qfive
  let μ1 : Measure (ℝ × GKEK.Phase d) := volume.restrict Qone
  let fAvg : ℝ := (volume Qminus).toReal⁻¹ * ∫ z in Qminus, f z ∂volume
  let u : ℝ × GKEK.Phase d → ℝ := fun z => max (f z - fAvg) 0
  letI instKrPropHPIFiveCylinderFinite : IsFiniteMeasure μ5 := by
    refine ⟨?_⟩
    simpa [μ5, Qfive, Measure.restrict_apply_univ] using hpiFiveCylinderFinite (d := d)
  have hf1 : MemLp f 1 μ5 := hf.mono_exponent (by norm_num)
  have hG1 : MemLp G 1 μ5 := hG.mono_exponent (by norm_num)
  have hfInt5 : IntegrableOn f Qfive volume := by
    change Integrable f μ5
    exact hf1.integrable (by norm_num)
  have hGNormInt5 : IntegrableOn (fun z => ‖G z‖) Qfive volume := by
    change Integrable (fun z => ‖G z‖) μ5
    exact (hG1.integrable (by norm_num)).norm
  have hGIntegralEq :
      (∫ z in Qfive, ‖G z‖ ∂volume) = (eLpNorm G 1 μ5).toReal := by
    change (∫ z, ‖G z‖ ∂μ5) = _
    rw [← lpNorm_one_eq_integral_norm hG1.aestronglyMeasurable]
    rfl
  have hQ3Q5 : Qthree ⊆ Qfive := hpiThreeCylinderSubsetFive (d := d)
  have hμ35 : volume.restrict Qthree ≤ μ5 := Measure.restrict_mono_set volume hQ3Q5
  have hPositionNorm :
      (eLpNorm f 2 (volume.restrict Qthree)).toReal ≤ (eLpNorm f 2 μ5).toReal := by
    apply ENNReal.toReal_mono hf.eLpNorm_ne_top
    exact eLpNorm_mono_measure f hμ35
  have hsolution := hpiWeakSolutionData A B f G hweak hf hG
  rcases hsolution with ⟨hH, hsub, _⟩
  have hΛ : 0 < Λ := lt_of_lt_of_le hcoef.1 hcoef.2.1
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hkEq : k = ((d : ℝ) + 1) * Λ := by
    dsimp [k]
    rw [abs_of_pos hΛ]
  have hnonnegMinus : ∀ᵐ z ∂volume.restrict Qminus, 0 ≤ f z :=
    hnonneg.filter_mono (ae_mono
      (Measure.restrict_mono_set volume (hpiPastCylinderSubsetMain (d := d))))
  have hmeanNonneg : 0 ≤ ∫ z in Qminus, f z ∂volume :=
    integral_nonneg_of_ae hnonnegMinus
  have hmeanVol : 0 < (volume Qminus).toReal :=
    ENNReal.toReal_pos hpiPastCylinderPositive.ne' hpiPastCylinderFinite.ne
  have hfAvgNonneg : 0 ≤ fAvg := by
    dsimp [fAvg]
    positivity
  have hfIntOne : IntegrableOn f Qone volume :=
    hfInt5.mono_set (hpiUnitCylinderSubsetMain (d := d))
  have huInt : IntegrableOn u Qone volume := by
    have huMeas : AEStronglyMeasurable u (volume.restrict Qone) := by
      exact ((continuous_id.sub continuous_const).max continuous_const)
        |>.comp_aestronglyMeasurable hfIntOne.aestronglyMeasurable
    have huBound : ∀ᵐ z ∂volume.restrict Qone, ‖u z‖ ≤ ‖f z‖ := by
      have hnonnegOne := hnonneg.filter_mono (ae_mono
        (Measure.restrict_mono_set volume (hpiUnitCylinderSubsetMain (d := d))))
      filter_upwards [hnonnegOne] with z hfz
      dsimp [u]
      have huPos : 0 ≤ max (f z - fAvg) 0 := le_max_right _ _
      have huLe : max (f z - fAvg) 0 ≤ f z := max_le (by linarith) hfz
      rw [abs_of_nonneg huPos, abs_of_nonneg hfz]
      exact huLe
    change Integrable u (volume.restrict Qone)
    exact (hfIntOne.norm).mono' huMeas huBound
  have huPos : ∀ᵐ z ∂μ1, 0 ≤ u z := Filter.Eventually.of_forall fun _ => le_max_right _ _
  have hcutoff := hpiCutoffIntegralReduction hε hε1 f hfInt5 hnonneg
  obtain ⟨ψ, hψsmooth, hψcompact, hψsupport, hψrange, hψsymm, hψgrad, hcut⟩ := hcutoff
  have hTopBound : ∀ n : ℕ,
      ∫ z in hpiUnitCylinder (d := d) ∩
        {z | z.1 ≤ -(1 / ((n : ℝ) + 1))}, u z ∂volume ≤
        C * (Real.rpow ε (-((d : ℝ) + 2)) * (eLpNorm G 1 μ5).toReal +
          Real.rpow ε (1 / 3 : ℝ) * (eLpNorm f 2 μ5).toReal) := by
    intro n
    let η : ℝ := 1 / ((n : ℝ) + 2)
    have hη : 0 < η := by dsimp [η]; positivity
    have hη1 : η < 1 := by
      dsimp [η]
      apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 2)).2
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hcutη := hcut η hη hη1
    rcases hcutη with ⟨haverageInt, hcutBound⟩
    let V : Set (ℝ × GKEK.Phase d) :=
      {z | -4 < z.1 ∧ z.1 < -η / 2 ∧ ‖z.2.q‖ < 12 ∧ ‖z.2.p‖ < 4}
    have hregion := hpiSmoothingRegion_compact_in_mainCylinder (d := d) η hη hη1
    have hweighted := hrough ε η Cϕ hε hε1 hη hη1 hCϕ
      (GKEK.kineticOpenCylinder (d := d) 5 (by norm_num)
        (0, GKEK.Phase.mk 0 0)) hpiMainCylinder_open lam Λ A B f G
      hcoef hweak ρ hρsmooth hρcompact hρnonneg hρmass
      ψ hψsmooth hψcompact hψsupport hψrange
      (by
        intro y w
        simpa [hpiPhaseSwap, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using
          (hψsymm (GKEK.Phase.mk y w)).symm)
      hψgrad
    rcases hweighted hregion.1 hregion.2 with ⟨hFInt, hbInt, hroughBound⟩
    have hVsubset : V ⊆ Qfive := by
      change hpiSmoothingRegion (d := d) η ⊆ Qfive
      exact subset_closure.trans
        (hregion.2.trans (hpiMainCylinder_subset_closed (d := d)))
    have hGIntV : IntegrableOn (fun z => ‖G z‖) V volume := hGNormInt5.mono_set hVsubset
    have hGIntVnonneg : 0 ≤ ∫ z in V, ‖G z‖ ∂volume := integral_nonneg_of_ae
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    have hFnonneg : 0 ≤ ∫ z in V, ‖A z (G z)‖ ∂volume := integral_nonneg_of_ae
      (Filter.Eventually.of_forall fun z => norm_nonneg (A z (G z)))
    have hbnonneg : 0 ≤ ∫ z in V, |inner ℝ (B z) (G z)| ∂volume := integral_nonneg_of_ae
      (Filter.Eventually.of_forall fun z => abs_nonneg _)
    have hflux := hpiFluxIntegralBound lam Λ A B G hcoef V hFInt hbInt hGIntV
    have hFle : (∫ z in V, ‖A z (G z)‖ ∂volume) ≤
        k * (∫ z in V, ‖G z‖ ∂volume) := by
      rw [hkEq]
      exact (le_add_of_nonneg_right hbnonneg).trans hflux
    have hble : (∫ z in V, |inner ℝ (B z) (G z)| ∂volume) ≤
        k * (∫ z in V, ‖G z‖ ∂volume) := by
      rw [hkEq]
      exact (le_add_of_nonneg_left hFnonneg).trans hflux
    have hAone : 1 ≤ Real.rpow ε (-((d : ℝ) + 2)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1.le (by nlinarith)
    let gnorm : ℝ := (eLpNorm G 1 μ5).toReal
    let fnorm : ℝ := (eLpNorm f 2 μ5).toReal
    have hgnorm : 0 ≤ gnorm := by dsimp [gnorm]; exact ENNReal.toReal_nonneg
    have hfnorm : 0 ≤ fnorm := by dsimp [fnorm]; exact ENNReal.toReal_nonneg
    have hGvolume : (∫ z in V, ‖G z‖ ∂volume) ≤ gnorm := by
      dsimp [gnorm]
      calc
        (∫ z in V, ‖G z‖ ∂volume) ≤ ∫ z in Qfive, ‖G z‖ ∂volume :=
          setIntegral_mono_set hGNormInt5
            (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (Filter.Eventually.of_forall fun z hz => hVsubset hz)
        _ = (eLpNorm G 1 μ5).toReal := hGIntegralEq
    have hGscaled : (∫ z in V, ‖G z‖ ∂volume) ≤
        Real.rpow ε (-((d : ℝ) + 2)) * gnorm := by
      calc
        _ ≤ gnorm := hGvolume
        _ ≤ Real.rpow ε (-((d : ℝ) + 2)) * gnorm := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hAone) hgnorm]
    have hbracket :
        (∫ z in V, ‖G z‖ ∂volume) +
          (∫ z in V, |inner ℝ (B z) (G z)| ∂volume) +
          Cϕ * Real.rpow ε (-((d : ℝ) + 2)) *
            (∫ z in V, ‖A z (G z)‖ ∂volume) ≤
        (1 + k * (1 + Cϕ)) * Real.rpow ε (-((d : ℝ) + 2)) * gnorm := by
      have hmult : 0 ≤ Cϕ * Real.rpow ε (-((d : ℝ) + 2)) := by positivity
      have hfirst : (1 + k) * (∫ z in V, ‖G z‖ ∂volume) ≤
          (1 + k) * (Real.rpow ε (-((d : ℝ) + 2)) * gnorm) :=
        mul_le_mul_of_nonneg_left hGscaled (by positivity)
      have hsecond : Cϕ * Real.rpow ε (-((d : ℝ) + 2)) *
          (∫ z in V, ‖A z (G z)‖ ∂volume) ≤
          Cϕ * Real.rpow ε (-((d : ℝ) + 2)) *
            (k * (∫ z in V, ‖G z‖ ∂volume)) :=
        mul_le_mul_of_nonneg_left hFle hmult
      have hthird : Cϕ * Real.rpow ε (-((d : ℝ) + 2)) *
          (k * (∫ z in V, ‖G z‖ ∂volume)) ≤
          Cϕ * Real.rpow ε (-((d : ℝ) + 2)) * (k * gnorm) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGvolume hk) hmult
      calc
        _ ≤ (1 + k) * (∫ z in V, ‖G z‖ ∂volume) +
            Cϕ * Real.rpow ε (-((d : ℝ) + 2)) *
              (k * (∫ z in V, ‖G z‖ ∂volume)) := by
          calc
            _ = (∫ z in V, ‖G z‖ ∂volume) +
                (∫ z in V, |inner ℝ (B z) (G z)| ∂volume) +
                Cϕ * Real.rpow ε (-((d : ℝ) + 2)) *
                  (∫ z in V, ‖A z (G z)‖ ∂volume) := rfl
            _ ≤ (∫ z in V, ‖G z‖ ∂volume) +
                k * (∫ z in V, ‖G z‖ ∂volume) +
                Cϕ * Real.rpow ε (-((d : ℝ) + 2)) *
                  (k * (∫ z in V, ‖G z‖ ∂volume)) := by
              have hInner := add_le_add hble hsecond
              nlinarith [hInner]
            _ = (1 + k) * (∫ z in V, ‖G z‖ ∂volume) +
                Cϕ * Real.rpow ε (-((d : ℝ) + 2)) *
                  (k * (∫ z in V, ‖G z‖ ∂volume)) := by ring
        _ ≤ (1 + k) * (Real.rpow ε (-((d : ℝ) + 2)) * gnorm) +
            Cϕ * Real.rpow ε (-((d : ℝ) + 2)) * (k * gnorm) :=
          add_le_add hfirst hthird
        _ = (1 + k * (1 + Cϕ)) *
            Real.rpow ε (-((d : ℝ) + 2)) * gnorm := by ring
    have hPosition := hposition ε hε hε1 A B f hcoef hH hsub hnonneg η hη hη1
    have hPositionBound :
        (∫ z in hpiUnitCylinder (d := d) ∩ {z | z.1 ≤ -η},
          ∫ w in Metric.ball (0 : GKEK.Pos d) 1,
            |f (z.1, GKEK.Phase.mk (z.2.q + ε • w) z.2.p) - f z|
              ∂volume ∂volume) ≤ Cpos * Real.rpow ε (1 / 3 : ℝ) * fnorm := by
      calc
        _ ≤ Cpos * Real.rpow ε (1 / 3 : ℝ) *
            (eLpNorm f 2 (volume.restrict Qthree)).toReal := by
          simpa [Qthree, hpiUnitCylinder] using hPosition
        _ ≤ Cpos * Real.rpow ε (1 / 3 : ℝ) * fnorm := by
          dsimp [fnorm]
          exact mul_le_mul_of_nonneg_left hPositionNorm (by positivity)
    have hroughBound' :
        (∫ z in hpiUnitCylinder (d := d) ∩ {z | z.1 ≤ -η},
          max ((∫ z' in (hpiPastCylinder (d := d)),
            (f z - f z') * ψ z'.2 ∂volume) /
            (volume (hpiPastCylinder (d := d))).toReal) 0 ∂volume) ≤
        Crough * (Cpos * Real.rpow ε (1 / 3 : ℝ) * fnorm +
          (1 + k * (1 + Cϕ)) * Real.rpow ε (-((d : ℝ) + 2)) * gnorm) := by
      calc
        _ ≤ Crough * ((∫ z in hpiUnitCylinder (d := d) ∩ {z | z.1 ≤ -η},
              ∫ w in Metric.ball (0 : GKEK.Pos d) 1,
                |f (z.1, GKEK.Phase.mk (z.2.q + ε • w) z.2.p) - f z| ∂volume ∂volume) +
            (∫ z in V, ‖G z‖ ∂volume) +
            (∫ z in V, |inner ℝ (B z) (G z)| ∂volume) +
            Cϕ * Real.rpow ε (-((d : ℝ) + 2)) *
              (∫ z in V, ‖A z (G z)‖ ∂volume)) := by
          simpa [hpiUnitCylinder, hpiPastCylinder] using hroughBound
        _ ≤ Crough * (Cpos * Real.rpow ε (1 / 3 : ℝ) * fnorm +
            (1 + k * (1 + Cϕ)) * Real.rpow ε (-((d : ℝ) + 2)) * gnorm) := by
          apply mul_le_mul_of_nonneg_left _ hCrough.le
          linarith [hPositionBound, hbracket]
    have hcutIntQ : IntegrableOn
        (fun z => (4 * (d : ℝ) + 2) * ε * f z) (hpiUnitCylinder (d := d)) volume :=
      (hfIntOne).const_mul ((4 * (d : ℝ) + 2) * ε)
    have hcutPosQ : ∀ᵐ z ∂volume.restrict (hpiUnitCylinder (d := d)),
        0 ≤ (4 * (d : ℝ) + 2) * ε * f z := by
      have hnonnegOne := hnonneg.filter_mono (ae_mono
        (Measure.restrict_mono_set volume (hpiUnitCylinderSubsetMain (d := d))))
      filter_upwards [hnonnegOne] with z hz
      positivity
    have hcutPosE :
        (∫ z in hpiUnitCylinder (d := d) ∩ {z | z.1 ≤ -η},
          (4 * (d : ℝ) + 2) * ε * f z ∂volume) ≤
        (∫ z in hpiUnitCylinder (d := d),
          (4 * (d : ℝ) + 2) * ε * f z ∂volume) :=
      setIntegral_mono_set hcutIntQ hcutPosQ
        (Filter.Eventually.of_forall fun z hz => hz.1)
    have hcutError := hpiCutoffErrorL2Bound hε hε1 f hf hnonneg
    have hcutReal :
        (∫ z in hpiUnitCylinder (d := d) ∩ {z | z.1 ≤ -η}, u z ∂volume) ≤
          Crough * (Cpos * Real.rpow ε (1 / 3 : ℝ) * fnorm +
            (1 + k * (1 + Cϕ)) * Real.rpow ε (-((d : ℝ) + 2)) * gnorm) +
          (4 * (d : ℝ) + 2) * Real.rpow ε (1 / 3 : ℝ) *
            (volume (hpiUnitCylinder (d := d))).toReal ^ (1 / 2 : ℝ) * fnorm := by
      have hcutBound' := hcutBound
      have havgInt' : IntegrableOn
          (fun z => max ((∫ z' in (hpiPastCylinder (d := d)),
            (f z - f z') * ψ z'.2 ∂volume) /
            (volume (hpiPastCylinder (d := d))).toReal) 0)
          (hpiUnitCylinder (d := d) ∩ {z | z.1 ≤ -η}) volume := haverageInt
      have hcutIntE : IntegrableOn
          (fun z => (4 * (d : ℝ) + 2) * ε * f z)
          (hpiUnitCylinder (d := d) ∩ {z | z.1 ≤ -η}) volume := by
        apply hcutIntQ.mono_set
        intro z hz
        exact hz.1
      have hcutBound'' :
          (∫ z in hpiUnitCylinder (d := d) ∩ {z | z.1 ≤ -η}, u z ∂volume) ≤
            (∫ z in hpiUnitCylinder (d := d) ∩ {z | z.1 ≤ -η},
              (max ((∫ z' in (hpiPastCylinder (d := d)),
                (f z - f z') * ψ z'.2 ∂volume) /
                (volume (hpiPastCylinder (d := d))).toReal) 0 +
                (4 * (d : ℝ) + 2) * ε * f z) ∂volume) := by
        change (∫ z in hpiUnitCylinder ∩ {z | z.1 ≤ -η}, max
          (f z - (volume hpiPastCylinder).toReal⁻¹ *
            ∫ z' in hpiPastCylinder, f z') 0 ∂volume) ≤ _
        exact hcutBound'
      have hcutBound''' := hcutBound''
      rw [integral_add havgInt' hcutIntE] at hcutBound'''
      calc
        _ ≤ (∫ z in hpiUnitCylinder (d := d) ∩ {z | z.1 ≤ -η},
              max ((∫ z' in (hpiPastCylinder (d := d)),
                (f z - f z') * ψ z'.2 ∂volume) /
                (volume (hpiPastCylinder (d := d))).toReal) 0 ∂volume) +
              (∫ z in hpiUnitCylinder (d := d) ∩ {z | z.1 ≤ -η},
                (4 * (d : ℝ) + 2) * ε * f z ∂volume) := hcutBound'''
        _ ≤ Crough * (Cpos * Real.rpow ε (1 / 3 : ℝ) * fnorm +
              (1 + k * (1 + Cϕ)) * Real.rpow ε (-((d : ℝ) + 2)) * gnorm) +
              (∫ z in hpiUnitCylinder (d := d),
                (4 * (d : ℝ) + 2) * ε * f z ∂volume) :=
          add_le_add hroughBound' hcutPosE
        _ ≤ Crough * (Cpos * Real.rpow ε (1 / 3 : ℝ) * fnorm +
              (1 + k * (1 + Cϕ)) * Real.rpow ε (-((d : ℝ) + 2)) * gnorm) +
              (4 * (d : ℝ) + 2) * Real.rpow ε (1 / 3 : ℝ) *
                (volume (hpiUnitCylinder (d := d))).toReal ^ (1 / 2 : ℝ) * fnorm := by
          exact add_le_add_right (by simpa [fnorm] using hcutError) _
    let fTerm : ℝ := Real.rpow ε (1 / 3 : ℝ) * fnorm
    let gTerm : ℝ := Real.rpow ε (-((d : ℝ) + 2)) * gnorm
    let Cerror : ℝ := (4 * (d : ℝ) + 2) *
      (volume (hpiUnitCylinder (d := d))).toReal ^ (1 / 2 : ℝ)
    have hfTerm : 0 ≤ fTerm := by dsimp [fTerm]; positivity
    have hgTerm : 0 ≤ gTerm := by dsimp [gTerm]; positivity
    have hCerror : 0 ≤ Cerror := by dsimp [Cerror]; positivity
    have hcoeffG : Crough * (1 + k * (1 + Cϕ)) ≤ C := by
      have hposTerm : 0 ≤ Crough * Cpos := mul_nonneg hCrough.le hCpos.le
      calc
        Crough * (1 + k * (1 + Cϕ)) ≤
            Crough * (1 + k * (1 + Cϕ)) + Crough * Cpos :=
          le_add_of_nonneg_right hposTerm
        _ = Crough * (Cpos + (1 + k * (1 + Cϕ))) := by ring
        _ ≤ Crough * (Cpos + (1 + k * (1 + Cϕ))) + Cerror :=
          le_add_of_nonneg_right hCerror
        _ = C := by exact rfl
    have hcoeffF : Crough * Cpos + Cerror ≤ C := by
      have hCg : 0 ≤ 1 + k * (1 + Cϕ) := by positivity
      have hroughTerm : 0 ≤ Crough * (1 + k * (1 + Cϕ)) :=
        mul_nonneg hCrough.le hCg
      calc
        Crough * Cpos + Cerror ≤
            (Crough * Cpos + Crough * (1 + k * (1 + Cϕ))) + Cerror := by
          nlinarith [hroughTerm]
        _ = C := by dsimp [C, Cerror]; ring
    have hcutRealTerms :
        (∫ z in hpiUnitCylinder (d := d) ∩ {z | z.1 ≤ -η}, u z ∂volume) ≤
          Crough * (Cpos * fTerm + (1 + k * (1 + Cϕ)) * gTerm) + Cerror * fTerm := by
      calc
        _ ≤ Crough * (Cpos * Real.rpow ε (1 / 3 : ℝ) * fnorm +
              (1 + k * (1 + Cϕ)) * Real.rpow ε (-((d : ℝ) + 2)) * gnorm) +
              (4 * (d : ℝ) + 2) * Real.rpow ε (1 / 3 : ℝ) *
                (volume (hpiUnitCylinder (d := d))).toReal ^ (1 / 2 : ℝ) * fnorm := hcutReal
        _ = Crough * (Cpos * fTerm +
              (1 + k * (1 + Cϕ)) * gTerm) + Cerror * fTerm := by
          dsimp [fTerm, gTerm, Cerror]
          ring
    have hCoefficientTerms :
        (Crough * Cpos + Cerror) * fTerm +
            Crough * (1 + k * (1 + Cϕ)) * gTerm ≤ C * (gTerm + fTerm) := by
      calc
        _ ≤ C * fTerm + C * gTerm :=
          add_le_add (mul_le_mul_of_nonneg_right hcoeffF hfTerm)
            (mul_le_mul_of_nonneg_right hcoeffG hgTerm)
        _ = C * (gTerm + fTerm) := by ring
    have hBoundEta :
        (∫ z in hpiUnitCylinder (d := d) ∩ {z | z.1 ≤ -η}, u z ∂volume) ≤
          C * (gTerm + fTerm) := by
      calc
        _ ≤ (Crough * Cpos + Cerror) * fTerm +
            Crough * (1 + k * (1 + Cϕ)) * gTerm := by
          calc
            _ ≤ Crough * (Cpos * fTerm +
                  (1 + k * (1 + Cϕ)) * gTerm) + Cerror * fTerm := hcutRealTerms
            _ = (Crough * Cpos + Cerror) * fTerm +
                  Crough * (1 + k * (1 + Cϕ)) * gTerm := by ring
        _ ≤ C * (gTerm + fTerm) := hCoefficientTerms
    have hsubset : hpiUnitCylinder (d := d) ∩
        {z | z.1 ≤ -(1 / ((n : ℝ) + 1))} ⊆
        hpiUnitCylinder (d := d) ∩ {z | z.1 ≤ -η} := by
      intro z hz
      refine ⟨hz.1, ?_⟩
      dsimp [η]
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hrecip : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        linarith
      have ht := hz.2
      change z.1 ≤ -(1 / ((n : ℝ) + 1)) at ht
      linarith
    have hmono :
        (∫ z in hpiUnitCylinder (d := d) ∩
          {z | z.1 ≤ -(1 / ((n : ℝ) + 1))}, u z ∂volume) ≤
        (∫ z in hpiUnitCylinder (d := d) ∩ {z | z.1 ≤ -η}, u z ∂volume) :=
      setIntegral_mono_set (huInt.mono_set Set.inter_subset_left)
        (Filter.Eventually.of_forall fun _ => le_max_right _ _)
        (Filter.Eventually.of_forall fun z hz => hsubset hz)
    have hBoundEta' := hBoundEta
    simpa [fTerm, gTerm] using hmono.trans hBoundEta'
  have hreal := hpiTopTimeMonotoneLimit (d := d) u huInt
    (C * (Real.rpow ε (-((d : ℝ) + 2)) * (eLpNorm G 1 μ5).toReal +
      Real.rpow ε (1 / 3 : ℝ) * (eLpNorm f 2 μ5).toReal)) hTopBound
  have hCnonneg : 0 ≤ C := hC.le
  have ha : 0 ≤ Real.rpow ε (-((d : ℝ) + 2)) := Real.rpow_nonneg hε.le _
  have hb : 0 ≤ Real.rpow ε (1 / 3 : ℝ) := Real.rpow_nonneg hε.le _
  exact hpiENNRealL1Conversion u G f huInt huPos hG1 hf C
    (Real.rpow ε (-((d : ℝ) + 2))) (Real.rpow ε (1 / 3 : ℝ))
    hCnonneg ha hb (by simpa [u] using hreal)

end GKEK.Internal.Regularity
