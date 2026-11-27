/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqPoissonLogOscillation
public import GeometricKineticEK.Helper.Wells.EqThermalNorm
public import GeometricKineticEK.Helper.Wells.ItemThermalProjection
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Later-cylinder infimum for local Poisson solutions -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

set_option linter.style.haveILetI false

namespace GKEK.Internal.Wells

private def laterCylinderPositionCoordinateLinear {d : ℕ} (i : Fin d) :
    GKEK.Phase d →ₗ[ℝ] ℝ :=
  (EuclideanSpace.projₗ i).comp <|
    (LinearMap.fst ℝ (GKEK.Pos d) (GKEK.Pos d)).comp
      (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).toLinearMap

private def laterCylinderMomentumCoordinateLinear {d : ℕ} (i : Fin d) :
    GKEK.Phase d →ₗ[ℝ] ℝ :=
  (EuclideanSpace.projₗ i).comp <|
    (LinearMap.snd ℝ (GKEK.Pos d) (GKEK.Pos d)).comp
      (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).toLinearMap

@[simp] private theorem laterCylinderPositionCoordinateLinear_apply {d : ℕ}
    (i : Fin d) (x : GKEK.Phase d) :
    laterCylinderPositionCoordinateLinear i x = x.q i := rfl

@[simp] private theorem laterCylinderMomentumCoordinateLinear_apply {d : ℕ}
    (i : Fin d) (x : GKEK.Phase d) :
    laterCylinderMomentumCoordinateLinear i x = x.p i := rfl

private theorem laterCylinder_phaseProductCube_convex {d : ℕ}
    (xQ : GKEK.Phase d) (r_q r_p : ℝ) :
    Convex ℝ (phaseProductCube xQ r_q r_p) := by
  intro x hx y hy a b ha hb hab
  rw [mem_phaseProductCube] at hx hy ⊢
  constructor
  · intro i
    have hxI : laterCylinderPositionCoordinateLinear i x -
        laterCylinderPositionCoordinateLinear i xQ ∈ Set.Ioo (-r_q) r_q := by
      simpa [Set.mem_Ioo, abs_lt] using hx.1 i
    have hyI : laterCylinderPositionCoordinateLinear i y -
        laterCylinderPositionCoordinateLinear i xQ ∈ Set.Ioo (-r_q) r_q := by
      simpa [Set.mem_Ioo, abs_lt] using hy.1 i
    have hcomb := (convex_Ioo (-r_q) r_q) hxI hyI ha hb hab
    have hmap : laterCylinderPositionCoordinateLinear i (a • x + b • y) -
        laterCylinderPositionCoordinateLinear i xQ =
        a * (laterCylinderPositionCoordinateLinear i x -
          laterCylinderPositionCoordinateLinear i xQ) +
        b * (laterCylinderPositionCoordinateLinear i y -
          laterCylinderPositionCoordinateLinear i xQ) := by
      calc
        _ = a * laterCylinderPositionCoordinateLinear i x +
            b * laterCylinderPositionCoordinateLinear i y -
            (a + b) * laterCylinderPositionCoordinateLinear i xQ := by
              simp only [map_add, map_smul, smul_eq_mul]
              rw [hab]
              ring
        _ = _ := by ring
    have hval : laterCylinderPositionCoordinateLinear i (a • x + b • y) -
        laterCylinderPositionCoordinateLinear i xQ ∈ Set.Ioo (-r_q) r_q := by
      rw [hmap]
      simpa only [smul_eq_mul] using hcomb
    have habs : |laterCylinderPositionCoordinateLinear i (a • x + b • y) -
        laterCylinderPositionCoordinateLinear i xQ| < r_q :=
      abs_lt.mpr (by simpa only [Set.mem_Ioo] using hval)
    simpa only [laterCylinderPositionCoordinateLinear_apply] using habs
  · intro i
    have hxI : laterCylinderMomentumCoordinateLinear i x -
        laterCylinderMomentumCoordinateLinear i xQ ∈ Set.Ioo (-r_p) r_p := by
      simpa [Set.mem_Ioo, abs_lt] using hx.2 i
    have hyI : laterCylinderMomentumCoordinateLinear i y -
        laterCylinderMomentumCoordinateLinear i xQ ∈ Set.Ioo (-r_p) r_p := by
      simpa [Set.mem_Ioo, abs_lt] using hy.2 i
    have hcomb := (convex_Ioo (-r_p) r_p) hxI hyI ha hb hab
    have hmap : laterCylinderMomentumCoordinateLinear i (a • x + b • y) -
        laterCylinderMomentumCoordinateLinear i xQ =
        a * (laterCylinderMomentumCoordinateLinear i x -
          laterCylinderMomentumCoordinateLinear i xQ) +
        b * (laterCylinderMomentumCoordinateLinear i y -
          laterCylinderMomentumCoordinateLinear i xQ) := by
      calc
        _ = a * laterCylinderMomentumCoordinateLinear i x +
            b * laterCylinderMomentumCoordinateLinear i y -
            (a + b) * laterCylinderMomentumCoordinateLinear i xQ := by
              simp only [map_add, map_smul, smul_eq_mul]
              rw [hab]
              ring
        _ = _ := by ring
    have hval : laterCylinderMomentumCoordinateLinear i (a • x + b • y) -
        laterCylinderMomentumCoordinateLinear i xQ ∈ Set.Ioo (-r_p) r_p := by
      rw [hmap]
      simpa only [smul_eq_mul] using hcomb
    have habs : |laterCylinderMomentumCoordinateLinear i (a • x + b • y) -
        laterCylinderMomentumCoordinateLinear i xQ| < r_p :=
      abs_lt.mpr (by simpa only [Set.mem_Ioo] using hval)
    simpa only [laterCylinderMomentumCoordinateLinear_apply] using habs

private theorem laterCylinder_phase_zero_unique :
    ∀ x y : GKEK.Phase 0, x = y := by
  intro x y
  apply WithLp.ofLp_injective
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _

private theorem laterCylinder_no_local_solution_zero (U : GKEK.Pos 0 → ℝ) (γ ε : ℝ)
    (D : Set (GKEK.Phase 0)) (q : GKEK.Pos 0)
    (hxD : GKEK.Phase.mk q 0 ∈ D) (T : GKEK.Phase 0 → ℝ)
    (hT : GKEK.IsLocalPoissonSolution D U γ ε T) : False := by
  let x₀ : GKEK.Phase 0 := GKEK.Phase.mk q 0
  have hDuniv : D = Set.univ := by
    ext x
    constructor
    · intro _
      simp
    · intro _
      simpa [laterCylinder_phase_zero_unique x x₀] using hxD
  let φ : GKEK.Phase 0 → ℝ := fun _ => 1
  have hφsmooth : ContDiff ℝ ∞ φ := by
    simpa [φ] using (contDiff_const : ContDiff ℝ ∞ (fun _ : GKEK.Phase 0 => (1 : ℝ)))
  have hφcompact : HasCompactSupport φ := by
    change IsCompact (tsupport φ)
    have huniv : (Set.univ : Set (GKEK.Phase 0)) = {x₀} := by
      ext x
      simp [laterCylinder_phase_zero_unique x x₀]
    rw [show tsupport φ = Set.univ by simp [tsupport, Function.support, φ], huniv]
    exact isCompact_singleton
  have hφ : GKEK.IsPhaseTest φ := ⟨hφsmooth, hφcompact⟩
  have hmass0 : volume (Set.univ : Set (GKEK.Phase 0)) ≠ 0 :=
    Measure.IsOpenPosMeasure.open_pos (μ := volume) Set.univ isOpen_univ univ_nonempty
  have hmassTop : volume (Set.univ : Set (GKEK.Phase 0)) ≠ ⊤ := by
    have hcompact : IsCompact (Set.univ : Set (GKEK.Phase 0)) := by
      rw [show (Set.univ : Set (GKEK.Phase 0)) = {x₀} by
        ext x
        simp [laterCylinder_phase_zero_unique x x₀]]
      exact isCompact_singleton
    exact hcompact.measure_ne_top
  have hmassPos : 0 < (volume (Set.univ : Set (GKEK.Phase 0))).toReal :=
    ENNReal.toReal_pos hmass0 hmassTop
  have heq := hT.2.2.2.2 φ hφ (by simp [hDuniv])
  have hAdj : ∀ x : GKEK.Phase 0,
      GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x = 0 := by
    intro x
    simp [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
      GKEK.spatialLebesgueAdjoint, GKEK.gradQ, GKEK.gradP, GKEK.lapP, φ]
  rw [hDuniv] at heq
  have hleftEq : (fun x => T x * -GKEK.phaseLebesgueAdjointFor
      .forward U γ ε φ x) = fun _ => (0 : ℝ) := by
    funext x
    simp [hAdj]
  have hrightEq : (fun x => (fun _ : GKEK.Phase 0 => (1 : ℝ)) x * φ x) =
      fun _ => (1 : ℝ) := by
    funext x
    simp [φ]
  change (∫ x in Set.univ, (fun x => T x *
      -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) x ∂volume) =
      ∫ x in Set.univ, ((fun _ : GKEK.Phase 0 => (1 : ℝ)) x * φ x) ∂volume at heq
  rw [hleftEq, hrightEq] at heq
  have hrhs : (∫ x : GKEK.Phase 0 in (Set.univ : Set (GKEK.Phase 0)),
      (1 : ℝ) ∂(volume : Measure (GKEK.Phase 0))) =
      (volume (Set.univ : Set (GKEK.Phase 0))).toReal := by
    simp [integral_const, Measure.real]
  rw [hrhs] at heq
  have hzero : (volume (Set.univ : Set (GKEK.Phase 0))).toReal = 0 := by
    simpa using heq.symm
  exact (ne_of_gt hmassPos) hzero

private theorem laterCylinder_cube_closure_subset_closedBall {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ϱ : ℝ) (hϱ : 0 < ϱ)
    (b₁ b₂ b₃ r_q r_p : ℝ) (xQ x₀ : GKEK.Phase d)
    (Q : Set (GKEK.Phase d))
    (hQ : Q = phaseProductCube xQ r_q r_p)
    (hx₀Q : x₀ ∈ Q)
    (hQsub : closure Q ⊆ {x | GKEK.ham U x < b₁})
    (hSphere : ∀ x, dist x x₀ = ϱ → b₃ < GKEK.ham U x)
    (hb₁b₂ : b₁ < b₂) (hb₂b₃ : b₂ < b₃) :
    closure Q ⊆ Metric.closedBall x₀ ϱ := by
  have hconvex : Convex ℝ Q := by
    rw [hQ]
    exact laterCylinder_phaseProductCube_convex xQ r_q r_p
  have hconnected : IsConnected Q := hconvex.isConnected ⟨x₀, hx₀Q⟩
  have hdistcont : Continuous (fun x : GKEK.Phase d => dist x x₀) :=
    continuous_id.dist continuous_const
  intro x hx
  by_contra hxball
  have hxout : ϱ < dist x x₀ := by
    simpa [Metric.mem_closedBall] using hxball
  have hxclosure : x ∈ closure Q := hx
  have hx₀closure : x₀ ∈ closure Q := subset_closure hx₀Q
  have hdistcenter : dist x₀ x₀ ≤ ϱ := by simp [hϱ.le]
  have hIcc : ϱ ∈ Set.Icc (dist x₀ x₀) (dist x x₀) :=
    ⟨hdistcenter, hxout.le⟩
  have hdistImage :
      Set.Icc (dist x₀ x₀) (dist x x₀) ⊆
        (fun y : GKEK.Phase d => dist y x₀) '' closure Q :=
    hconnected.closure.isPreconnected.intermediate_value hx₀closure hxclosure
      hdistcont.continuousOn
  have hyImage := hdistImage hIcc
  obtain ⟨y, hyclosure, hyDist⟩ := hyImage
  have hybelow := hQsub hyclosure
  have hysphere := hSphere y hyDist
  have hb₁b₃ := hb₁b₂.trans hb₂b₃
  exact (lt_asymm hb₁b₃ (lt_trans hysphere hybelow))

private theorem laterCylinder_decay_cutoff (d : ℕ) (C Δ m : ℝ)
    (hΔ : 0 < Δ) (hm : 0 < m) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε, 0 < ε → ε < r →
      C * ε ^ (-(3 * (d : ℝ))) * Real.exp (-(Δ / (2 * ε))) < m / 2 := by
  let N : ℝ := 3 * (d : ℝ)
  let b : ℝ := Δ / 2
  have hb : 0 < b := by dsimp [b]; linarith
  have hinv : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero
  have hbase : Tendsto (fun ε : ℝ => ε⁻¹ ^ N * Real.exp (-(b * ε⁻¹)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    convert (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero N b hb).comp hinv using 1
    ext ε
    simp only [Function.comp_apply, neg_mul]
  have hbase' : Tendsto
      (fun ε : ℝ => ε ^ (-N) * Real.exp (-(Δ / (2 * ε))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply hbase.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [Real.rpow_neg_eq_inv_rpow]
    congr 2
    dsimp [b]
    field_simp
  have hlim : Tendsto
      (fun ε : ℝ => C * ε ^ (-N) * Real.exp (-(Δ / (2 * ε))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hC : Tendsto (fun _ : ℝ => C) (𝓝[>] (0 : ℝ)) (𝓝 C) := tendsto_const_nhds
    have hmul := hC.mul hbase'
    simpa [mul_assoc] using hmul
  have hEv : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      C * ε ^ (-N) * Real.exp (-(Δ / (2 * ε))) < m / 2 :=
    hlim.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨r, hr, hnear⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp hEv)
  refine ⟨r, hr, ?_⟩
  intro ε hε hεr
  have hεball : ε ∈ Metric.ball (0 : ℝ) r := by
    simpa [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs, abs_of_pos hε] using hεr
  exact hnear hεball hε

set_option linter.unusedVariables false in
/-- **The later cylinder infimum step in the proof of Theorem (thm:poisson-flatness).** A fixed
positive-volume later cylinder has small logarithmic oscillation after thermal rescaling, hence a
positive-measure sublevel and the normalized essential-infimum bound. -/
theorem poisson_flatness_later_cylinder_infimum {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (γ : ℝ) (hγ : 0 < γ) (q₀ : GKEK.Pos d)
    (hU_strict : ∃ r : ℝ, 0 < r ∧
      ∀ q, ‖q - q₀‖ < r → q ≠ q₀ → U q₀ < U q)
    (D : Set (GKEK.Phase d)) (hD_open : IsOpen D)
    (hx₀D : GKEK.Phase.mk q₀ 0 ∈ D)
    (ϱ : ℝ) (hϱ : 0 < ϱ)
    (hballD : Metric.closedBall (GKEK.Phase.mk q₀ 0) ϱ ⊆ D)
    (hbarrier : ∀ x ∈ Metric.closedBall (GKEK.Phase.mk q₀ 0) ϱ,
      x ≠ GKEK.Phase.mk q₀ 0 →
        GKEK.ham U (GKEK.Phase.mk q₀ 0) < GKEK.ham U x)
    (b₁ b₂ b₃ r_q r_p : ℝ) (xQ : GKEK.Phase d)
    (hlevels : GKEK.ham U (GKEK.Phase.mk q₀ 0) < b₁ ∧
      b₁ < b₂ ∧ b₂ < b₃ ∧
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
    (hVclosure' : closure V ⊆ V') (hV'Q : closure V' ⊆ Q)
    (Qplus : Set (ℝ × GKEK.Phase d)) (hQplus_open : IsOpen Qplus)
    (hQplus_bounded : Bornology.IsBounded Qplus)
    (hQplus_time_bounded : Bornology.IsBounded (Prod.fst '' Qplus))
    (hQplus_volume : 0 < volume Qplus) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ hε₀le : ε₀ ≤ 1,
      ∀ ε, ∀ hε : 0 < ε, ∀ hεsmall : ε < ε₀, ∀ T : GKEK.Phase d → ℝ,
      GKEK.IsLocalPoissonSolution D U γ ε T →
      (∀ᵐ x ∂(volume.restrict D), 0 ≤ T x) →
      ∃ T' : GKEK.Phase d → ℝ,
        ContinuousOn T' D ∧
        (∀ᵐ x ∂(volume.restrict D), T' x = T x) ∧
        (∀ x ∈ D, 0 ≤ T' x) ∧
        ∀ δ, 0 < δ → ∀ xbar ∈ closure V',
          (let Mδ : ℝ := Real.exp ((volume Q).toReal⁻¹ *
            ∫ x in Q, Real.log (T' x + δ) ∂volume);
          let Φ := GKEK.Internal.Wells.thermalRescaling xbar (-1) ε
            (Or.inr rfl) hε (le_trans (le_of_lt hεsmall) hε₀le);
          (∀ z ∈ Qplus, (Φ z).2 ∈ Q) ∧
          volume Qplus > 0 ∧
          (∫ z in Qplus,
            |Real.log ((T' (Φ z).2 + δ) / Mδ)| ∂volume ≤
              C * ε ^ (-(3 * (d : ℝ))) *
                Real.exp (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (2 * ε)))) ∧
          0 < volume {z ∈ Qplus |
            |Real.log ((T' (Φ z).2 + δ) / Mδ)| ≤ 1} ∧
          essInf (fun z => (T' (Φ z).2 + δ) / Mδ)
            (volume.restrict Qplus) ≤ Real.exp 1) := by
  classical
  by_cases hd : 0 < d
  · let x₀ : GKEK.Phase d := GKEK.Phase.mk q₀ 0
    rcases hlevels with ⟨h₀b₁, hb₁b₂, hb₂b₃, hSphere⟩
    have hQball : closure Q ⊆ Metric.closedBall x₀ ϱ :=
      laterCylinder_cube_closure_subset_closedBall U ϱ hϱ b₁ b₂ b₃ r_q r_p
        xQ x₀ Q hQ hx₀Q hQsub
        (by intro x hx; exact hSphere x (by simpa [x₀] using hx)) hb₁b₂ hb₂b₃
    have hQcompact : IsCompact (closure Q) := by
      apply (ProperSpace.isCompact_closedBall x₀ ϱ).of_isClosed_subset isClosed_closure
      exact hQball
    have hQD : closure Q ⊆ D := hQball.trans hballD
    obtain ⟨Cosc, hCosc, hOsc⟩ := poisson_log_oscillation hd U hU_lip γ hγ q₀
      hU_strict D hD_open hx₀D ϱ hϱ hballD hbarrier b₁ b₂ b₃ r_q r_p xQ
      ⟨h₀b₁, hb₁b₂, hb₂b₃, hSphere⟩ h_rq h_rp Q hQ hQ_open hx₀Q
      hQcompact hQD hQsub hΔ
    have hKcompact : IsCompact (closure V') :=
      Metric.isCompact_of_isClosed_isBounded isClosed_closure hV'_bounded.closure
    let mtime : ℝ≥0∞ := volume (Prod.fst '' Qplus)
    have hmtimeTop : mtime < ⊤ := by
      dsimp [mtime]
      exact hQplus_time_bounded.measure_lt_top
    let ℓ : ℝ := mtime.toReal + 1
    have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
    have htime : mtime ≤ ENNReal.ofReal ℓ := by
      calc
        mtime = ENNReal.ofReal mtime.toReal :=
          (ENNReal.ofReal_toReal hmtimeTop.ne).symm
        _ ≤ ENNReal.ofReal (mtime.toReal + 1) :=
          ENNReal.ofReal_le_ofReal (by linarith)
    obtain ⟨K', hK'compact, hK'Q, εproj, hεproj, hεprojle, hproj⟩ :=
      thermal_projection (closure V') Q hKcompact hV'Q hQ_open Qplus
        hQplus_open hQplus_bounded ℓ hℓ htime
    have hVolTop : volume Qplus < ⊤ := hQplus_bounded.measure_lt_top
    have hVolReal : 0 < (volume Qplus).toReal :=
      ENNReal.toReal_pos hQplus_volume.ne' hVolTop.ne
    let C : ℝ := ℓ * Cosc
    have hC : 0 ≤ C := mul_nonneg hℓ.le hCosc
    obtain ⟨rdecay, hrdecay, hdecay⟩ :=
      laterCylinder_decay_cutoff d C (b₁ - sSup (Set.image (GKEK.ham U) Q))
        (volume Qplus).toReal hΔ hVolReal
    let ε₀ : ℝ := min εproj rdecay
    have hε₀ : 0 < ε₀ := lt_min hεproj hrdecay
    have hε₀le : ε₀ ≤ 1 := le_trans (min_le_left _ _) hεprojle
    refine ⟨C, hC, ε₀, hε₀, hε₀le, ?_⟩
    intro ε hε hεsmall T hT hTnonneg
    have hεle1 : ε ≤ 1 := le_trans (le_of_lt hεsmall) hε₀le
    have hεprojSmall : ε ≤ εproj := (le_min_iff.mp hεsmall.le).1
    obtain ⟨T', hTcont, hT'T, hTnonneg', hOscδ⟩ :=
      hOsc ε hε hεle1 T hT hTnonneg
    refine ⟨T', hTcont, hT'T, hTnonneg', ?_⟩
    intro δ hδ xbar hxbar
    let Mδ : ℝ := Real.exp ((volume Q).toReal⁻¹ *
      ∫ x in Q, Real.log (T' x + δ) ∂volume)
    let εle : ε ≤ 1 := le_trans (le_of_lt hεsmall) hε₀le
    let Φ := GKEK.Internal.Wells.thermalRescaling xbar (-1) ε
      (Or.inr rfl) hε εle
    let P : ℝ × GKEK.Phase d → GKEK.Phase d := fun z => (Φ z).2
    let g : GKEK.Phase d → ℝ := fun x =>
      |Real.log (T' x + δ) - Real.log Mδ|
    let F : ℝ × GKEK.Phase d → ℝ := fun z => g (P z)
    let R : ℝ := C * ε ^ (-(3 * (d : ℝ))) *
      Real.exp (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (2 * ε)))
    let S : Set (ℝ × GKEK.Phase d) :=
      {z ∈ Qplus | |Real.log ((T' (P z) + δ) / Mδ)| ≤ 1}
    letI laterCylinderInfimumQplusFiniteMeasure :
        IsFiniteMeasure (volume.restrict Qplus) :=
      isFiniteMeasure_restrict.mpr hVolTop.ne
    have hRsmall : R < (volume Qplus).toReal / 2 := by
      dsimp [R, C]
      exact hdecay ε hε (lt_of_lt_of_le hεsmall (min_le_right _ _))
    have hMpos : 0 < Mδ := Real.exp_pos _
    have hPcont : Continuous P := by
      dsimp [P]
      change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.toLp 2
        (xbar.q + (-1 * ε * z.1) • xbar.p + (-1 * ε ^ 2) • z.2.q,
          xbar.p + ε • z.2.p))
      have hPhaseQ : Continuous (GKEK.Phase.q (d := d)) := by
        change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.fst x)
        exact WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
      have hPhaseP : Continuous (GKEK.Phase.p (d := d)) := by
        change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.snd x)
        exact WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
      have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) :=
        hPhaseQ.comp continuous_snd
      have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) :=
        hPhaseP.comp continuous_snd
      have hcoeff : Continuous (fun z : ℝ × GKEK.Phase d => -1 * ε * z.1) := by
        fun_prop
      have hcoeff' : Continuous (fun _ : ℝ × GKEK.Phase d => -1 * ε ^ 2) :=
        continuous_const
      have hεconst : Continuous (fun _ : ℝ × GKEK.Phase d => ε) := continuous_const
      have hqout : Continuous (fun z : ℝ × GKEK.Phase d =>
          xbar.q + (-1 * ε * z.1) • xbar.p + (-1 * ε ^ 2) • z.2.q) :=
        (continuous_const.add (hcoeff.smul continuous_const)).add (hcoeff'.smul hq)
      have hpout : Continuous (fun z : ℝ × GKEK.Phase d =>
          xbar.p + ε • z.2.p) :=
        continuous_const.add (hεconst.smul hp)
      exact (WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp
        (hqout.prodMk hpout)
    have hPprojK : ∀ z ∈ Qplus, P z ∈ K' := by
      intro z hz
      simpa [P, Φ, εle] using
        hproj xbar hxbar (-1) (Or.inr rfl) ε hε hεprojSmall z hz
    have hPprojQ : ∀ z ∈ Qplus, P z ∈ Q := fun z hz => hK'Q (hPprojK z hz)
    have hPpreclosed : IsClosed (P ⁻¹' K') := hK'compact.isClosed.preimage hPcont
    have hPclosure : ∀ z ∈ closure Qplus, P z ∈ closure Q := by
      have hclosure : closure Qplus ⊆ P ⁻¹' K' :=
        closure_minimal (by intro z hz; exact hPprojK z hz) hPpreclosed
      intro z hz
      exact subset_closure (hK'Q (hclosure hz))
    have hTcontQ : ContinuousOn T' (closure Q) := hTcont.mono hQD
    have hnumcont : ContinuousOn (fun x => T' x + δ) (closure Q) :=
      hTcontQ.add continuousOn_const
    have hnumpos : ∀ x ∈ closure Q, 0 < T' x + δ := by
      intro x hx
      exact add_pos_of_nonneg_of_pos (hTnonneg' x (hQD hx)) hδ
    have hlogcont : ContinuousOn (fun x => Real.log (T' x + δ)) (closure Q) :=
      Real.continuousOn_log.comp hnumcont (by
        intro x hx
        exact ne_of_gt (hnumpos x hx))
    have hgcont : ContinuousOn g (closure Q) := by
      dsimp [g]
      exact continuous_abs.comp_continuousOn
        (hlogcont.sub continuousOn_const)
    have hgint : Integrable g (volume.restrict Q) :=
      hgcont.integrableOn_of_subset_isCompact hQcompact hQ_open.measurableSet
        subset_closure (measure_mono subset_closure |>.trans_lt hQcompact.measure_lt_top).ne
    have hgsm : AEStronglyMeasurable g (volume.restrict Q) :=
      hgcont.aestronglyMeasurable_of_subset_isCompact hQcompact
        hQ_open.measurableSet subset_closure
    have hφAEM : AEMeasurable (fun x => ENNReal.ofReal (g x))
        (volume.restrict Q) :=
      ENNReal.measurable_ofReal.comp_aemeasurable hgsm.aemeasurable
    have hosc : ∫ x in Q, g x ∂volume ≤
        Cosc * Real.exp (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (2 * ε))) := by
      simpa [g, Mδ] using hOscδ δ hδ
    have hφIntegral :
        ENNReal.ofReal (∫ x in Q, g x ∂volume) =
          ∫⁻ x in Q, ENNReal.ofReal (g x) ∂volume :=
      ofReal_integral_eq_lintegral_ofReal hgint
        (ae_of_all _ fun x => abs_nonneg _)
    have hPprojection : ∀ z ∈ Qplus,
        (GKEK.Internal.Wells.thermalRescaling xbar (-1) ε
          (Or.inr rfl) hε hεle1 z).2 ∈ Q := by
      intro z hz
      simpa [P, Φ, εle] using hPprojQ z hz
    have hthermal := thermal_norm xbar (-1) ε ℓ (Or.inr rfl) hε hεle1
      hℓ Qplus hQplus_open hQplus_bounded htime Q hPprojection
      (fun x => ENNReal.ofReal (g x)) hφAEM
    let α : ℝ := ℓ / ε ^ (3 * d)
    have hα : 0 ≤ α := by dsimp [α]; positivity
    have hpow : ε ^ (3 * (d : ℝ)) = ε ^ (3 * d : ℕ) := by
      rw [show 3 * (d : ℝ) = ((3 * d : ℕ) : ℝ) by norm_num]
      exact Real.rpow_natCast ε (3 * d)
    have hfactor : α = ℓ * ε ^ (-(3 * (d : ℝ))) := by
      dsimp [α]
      rw [← hpow, Real.rpow_neg (le_of_lt hε)]
      simp [div_eq_mul_inv]
    have hlinBound :
        ∫⁻ z in Qplus, ENNReal.ofReal (F z) ∂volume ≤ ENNReal.ofReal R := by
      calc
        _ ≤ ENNReal.ofReal α *
            ∫⁻ x in Q, ENNReal.ofReal (g x) ∂volume := hthermal
        _ = ENNReal.ofReal (α * ∫ x in Q, g x ∂volume) := by
          rw [← hφIntegral, ← ENNReal.ofReal_mul hα]
        _ ≤ ENNReal.ofReal
            (α * (Cosc * Real.exp
              (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (2 * ε))))) :=
          ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left hosc hα)
        _ = ENNReal.ofReal R := by
          congr 1
          dsimp [R, C]
          rw [hfactor]
          ring
    have hFcont : ContinuousOn F (closure Qplus) := by
      dsimp [F]
      exact hgcont.comp hPcont.continuousOn hPclosure
    have hQplusClosureCompact : IsCompact (closure Qplus) :=
      Metric.isCompact_of_isClosed_isBounded isClosed_closure hQplus_bounded.closure
    have hFint : Integrable F (volume.restrict Qplus) :=
      hFcont.integrableOn_of_subset_isCompact hQplusClosureCompact
        hQplus_open.measurableSet subset_closure
        (measure_mono subset_closure |>.trans_lt hQplusClosureCompact.measure_lt_top).ne
    have hFlin : ENNReal.ofReal (∫ z in Qplus, F z ∂volume) =
        ∫⁻ z in Qplus, ENNReal.ofReal (F z) ∂volume :=
      ofReal_integral_eq_lintegral_ofReal hFint
        (ae_of_all _ fun z => abs_nonneg _)
    have hRnonneg : 0 ≤ R := by
      dsimp [R]
      positivity
    have hFbound : ∫ z in Qplus, F z ∂volume ≤ R := by
      apply (ENNReal.ofReal_le_ofReal_iff hRnonneg).mp
      rw [hFlin]
      exact hlinBound
    have hratioPos : ∀ z ∈ Qplus, 0 < (T' (P z) + δ) / Mδ := by
      intro z hz
      have hnum : 0 < T' (P z) + δ :=
        add_pos_of_nonneg_of_pos
          (hTnonneg' (P z) (hQD (subset_closure (hPprojQ z hz)))) hδ
      exact div_pos hnum hMpos
    have hFtarget : ∀ z ∈ Qplus,
        F z = |Real.log ((T' (P z) + δ) / Mδ)| := by
      intro z hz
      have hnum : 0 < T' (P z) + δ :=
        add_pos_of_nonneg_of_pos
          (hTnonneg' (P z) (hQD (subset_closure (hPprojQ z hz)))) hδ
      change |Real.log (T' (P z) + δ) - Real.log Mδ| = _
      rw [Real.log_div (ne_of_gt hnum) (ne_of_gt hMpos)]
    have htargetInt :
        ∫ z in Qplus, |Real.log ((T' (P z) + δ) / Mδ)| ∂volume ≤ R := by
      have hEq : (fun z => |Real.log ((T' (P z) + δ) / Mδ)|) =ᵐ[
          volume.restrict Qplus] F := by
        filter_upwards [ae_restrict_mem hQplus_open.measurableSet] with z hz
        exact (hFtarget z hz).symm
      rw [integral_congr_ae hEq]
      exact hFbound
    have hS_eq_pre : S = F ⁻¹' Set.Iic (1 : ℝ) ∩ Qplus := by
      ext z
      change (z ∈ Qplus ∧ |Real.log ((T' (P z) + δ) / Mδ)| ≤ 1) ↔
        (F z ≤ 1 ∧ z ∈ Qplus)
      constructor
      · rintro ⟨hz, hle⟩
        refine ⟨?_, hz⟩
        rw [hFtarget z hz]
        exact hle
      · rintro ⟨hle, hz⟩
        refine ⟨hz, ?_⟩
        rw [hFtarget z hz] at hle
        exact hle
    obtain ⟨A, hAclosed, hAeq⟩ :=
      (continuousOn_iff_isClosed.mp (hFcont.mono subset_closure))
        (Set.Iic (1 : ℝ)) isClosed_Iic
    have hS_eq_A : S = A ∩ Qplus := hS_eq_pre.trans hAeq
    have hSmeas : MeasurableSet S := by
      rw [hS_eq_A]
      exact hAclosed.measurableSet.inter hQplus_open.measurableSet
    have hSsubset : S ⊆ Qplus := by
      intro z hz
      exact hz.1
    have hμS : (volume.restrict Qplus) S = volume S := by
      rw [Measure.restrict_apply hSmeas]
      congr 1
      ext z
      simp [hSsubset]
    have hS_eq_F : S = Qplus ∩ {z | F z ≤ 1} := by
      ext z
      change (z ∈ Qplus ∧ |Real.log ((T' (P z) + δ) / Mδ)| ≤ 1) ↔
        (z ∈ Qplus ∧ F z ≤ 1)
      constructor
      · rintro ⟨hz, hle⟩
        refine ⟨hz, ?_⟩
        rw [hFtarget z hz]
        exact hle
      · rintro ⟨hz, hle⟩
        refine ⟨hz, ?_⟩
        rw [hFtarget z hz] at hle
        exact hle
    have hSpos : 0 < volume S := by
      by_contra hSnot
      have hSzero : volume S = 0 := le_antisymm (not_lt.mp hSnot) bot_le
      have hnotS : ∀ᵐ z ∂volume, z ∉ S := by
        apply ae_iff.mpr
        simpa using hSzero
      have hnotSμ : ∀ᵐ z ∂(volume.restrict Qplus), z ∉ S :=
        ae_mono Measure.restrict_le_self hnotS
      have hFgt : ∀ᵐ z ∂(volume.restrict Qplus), (1 : ℝ) < F z := by
        filter_upwards [ae_restrict_mem hQplus_open.measurableSet, hnotSμ]
          with z hzQ hznotS
        have hnotle : ¬ F z ≤ 1 := by
          intro hle
          have hzS : z ∈ S := by
            refine ⟨hzQ, ?_⟩
            rw [← hFtarget z hzQ]
            exact hle
          exact hznotS hzS
        exact lt_of_not_ge hnotle
      have hconst : ∫ z in Qplus, (1 : ℝ) ∂volume =
          (volume Qplus).toReal := by
        simp [integral_const, Measure.real]
      have hIntLower : ∫ z in Qplus, (1 : ℝ) ∂volume ≤
          ∫ z in Qplus, F z ∂volume :=
        integral_mono_ae (integrable_const _) hFint
          (hFgt.mono fun z hz => hz.le)
      have : (volume Qplus).toReal ≤ R := by
        rw [← hconst]
        exact hIntLower.trans hFbound
      linarith
    have hSpositive : 0 < (volume.restrict Qplus) S := by
      rw [hμS]
      exact hSpos
    have hratioNonneg : ∀ᵐ z ∂(volume.restrict Qplus),
        0 ≤ (T' (P z) + δ) / Mδ := by
      filter_upwards [ae_restrict_mem hQplus_open.measurableSet] with z hz
      exact (hratioPos z hz).le
    let ratio : ℝ × GKEK.Phase d → ℝ := fun z => (T' (P z) + δ) / Mδ
    have hratioBounded : IsBoundedUnder (· ≥ ·)
        (ae (volume.restrict Qplus)) ratio := by
      refine ⟨0, ?_⟩
      simpa [ratio] using hratioNonneg
    have hSratio : ∀ z ∈ S, ratio z ≤ Real.exp 1 := by
      intro z hz
      have hzQ : z ∈ Qplus := hSsubset hz
      have hlog : Real.log (ratio z) ≤ 1 := by
        have := le_abs_self (Real.log (ratio z))
        have habs : |Real.log (ratio z)| ≤ 1 := by
          simpa [S, ratio] using hz.2
        exact (le_abs_self _).trans habs
      have hexp := Real.exp_le_exp.mpr hlog
      simpa [ratio, Real.exp_log (hratioPos z hzQ)] using hexp
    have hess : essInf ratio (volume.restrict Qplus) ≤ Real.exp 1 := by
      by_contra hnot
      have hlt : Real.exp 1 < essInf ratio (volume.restrict Qplus) := lt_of_not_ge hnot
      have hae := ae_lt_of_lt_essInf hlt hratioBounded
      rw [ae_iff] at hae
      have hSnull : (volume.restrict Qplus) S = 0 :=
        measure_mono_null (fun z hz => by
          have hzratio := hSratio z hz
          exact not_lt_of_ge hzratio) hae
      exact (ne_of_gt hSpositive) hSnull
    refine ⟨?_, hQplus_volume, ?_, hSpos, ?_⟩
    · intro z hz
      exact hPprojQ z hz
    · have htargetInt' :
          ∫ z in Qplus, |Real.log (ratio z)| ∂volume ≤ R := by
        have hEq : (fun z => |Real.log (ratio z)|) =ᵐ[
            volume.restrict Qplus]
            fun z => |Real.log ((T' (P z) + δ) / Mδ)| := by
          filter_upwards [ae_restrict_mem hQplus_open.measurableSet] with z hz
          rfl
        rw [integral_congr_ae hEq]
        exact htargetInt
      simpa [R, C, ratio, P, Φ, Mδ, εle] using htargetInt'
    · simpa [ratio, P, Φ, Mδ, εle] using hess
  · refine ⟨0, le_rfl, 1, by norm_num, le_rfl, ?_⟩
    intro ε hε hεsmall T hT _
    have hd0 : d = 0 := by omega
    subst d
    exact (laterCylinder_no_local_solution_zero U γ ε D q₀ hx₀D T hT).elim

end GKEK.Internal.Wells

end
