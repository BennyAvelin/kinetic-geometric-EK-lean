/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.ham
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.tiltedEllipsoid
public import GeometricKineticEK.Frozen.Defs.Chart
public import GeometricKineticEK.Helper.Assembly.Defs

/-!
# Terminal placement in the diffusive geometry
-/

@[expose] public noncomputable section

open Set Topology Metric

namespace GKEK.Internal.Standing

private def terminalShearCLM {d : ℕ} (θ : ℝ) :
    GKEK.Phase d →L[ℝ] GKEK.Phase d := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  exact e.symm.toContinuousLinearMap.comp
    ((WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).prod
      (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d) +
        θ • WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)))

private theorem terminalShearCLM_apply {d : ℕ} (θ : ℝ) (x : GKEK.Phase d) :
    terminalShearCLM θ x = GKEK.Phase.mk x.q (x.p + θ • x.q) := by
  simp [terminalShearCLM, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]

private noncomputable def terminalShearCLE {d : ℕ} (θ : ℝ) :
    GKEK.Phase d ≃L[ℝ] GKEK.Phase d where
  toLinearEquiv :=
    { toFun := terminalShearCLM θ
      invFun := terminalShearCLM (-θ)
      left_inv := by
        intro x
        apply (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).injective
        ext <;> simp [terminalShearCLM_apply, GKEK.Phase.q, GKEK.Phase.p,
          GKEK.Phase.mk, add_assoc]
      right_inv := by
        intro x
        apply (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).injective
        ext <;> simp [terminalShearCLM_apply, GKEK.Phase.q, GKEK.Phase.p,
          GKEK.Phase.mk, add_assoc]
      map_add' := by
        intro x y
        exact (terminalShearCLM θ).map_add x y
      map_smul' := by
        intro c x
        exact (terminalShearCLM θ).map_smulₛₗ c x }
  continuous_toFun := (terminalShearCLM θ).continuous
  continuous_invFun := (terminalShearCLM (-θ)).continuous

private noncomputable def terminalTiltHomeomorph {d : ℕ}
    (q : GKEK.Pos d) (θ : ℝ) : GKEK.Phase d ≃ₜ GKEK.Phase d where
  toFun := fun x => terminalShearCLE θ (x - GKEK.Phase.mk q 0)
  invFun := fun x => GKEK.Phase.mk q 0 + (terminalShearCLE θ).symm x
  left_inv := by intro x; simp
  right_inv := by intro x; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem terminalTiltHomeomorph_apply {d : ℕ} (q : GKEK.Pos d)
    (θ : ℝ) (x : GKEK.Phase d) :
    terminalTiltHomeomorph q θ x =
      GKEK.Phase.mk (x.q - q) (x.p + θ • (x.q - q)) := by
  simp [terminalTiltHomeomorph, terminalShearCLE, terminalShearCLM_apply,
    GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]

private theorem terminalTiltHomeomorph_norm_sq {d : ℕ} (q : GKEK.Pos d)
    (θ : ℝ) (x : GKEK.Phase d) :
    ‖terminalTiltHomeomorph q θ x‖ ^ 2 =
      ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 := by
  rw [terminalTiltHomeomorph_apply, WithLp.prod_norm_sq_eq_of_L2]
  rfl

private theorem terminalEllipsoid_eq_preimage_closedBall {d : ℕ}
    (q : GKEK.Pos d) (θ r : ℝ) (hr : 0 < r) :
    GKEK.tiltedEllipsoid q θ r =
      (terminalTiltHomeomorph q θ) ⁻¹' Metric.closedBall 0 r := by
  ext x
  simp only [GKEK.tiltedEllipsoid, Set.mem_ofPred_eq, mem_preimage,
    Metric.mem_closedBall, dist_eq_norm, sub_zero]
  rw [← terminalTiltHomeomorph_norm_sq]
  exact sq_le_sq₀ (norm_nonneg _) hr.le

private theorem terminalEllipsoid_isConnected {d : ℕ} (q : GKEK.Pos d)
    (θ r : ℝ) (hr : 0 < r) : IsConnected (GKEK.tiltedEllipsoid q θ r) := by
  rw [terminalEllipsoid_eq_preimage_closedBall q θ r hr,
    ← (terminalTiltHomeomorph q θ).image_symm]
  exact (isConnected_closedBall hr.le).image _
    ((terminalTiltHomeomorph q θ).symm.continuous.continuousOn)

private theorem terminalCenter_mem {d : ℕ} (q : GKEK.Pos d) (θ r : ℝ) :
    GKEK.Phase.mk q 0 ∈ GKEK.tiltedEllipsoid q θ r := by
  change ‖(GKEK.Phase.mk q 0).q - q‖ ^ 2 +
    ‖(GKEK.Phase.mk q 0).p + θ • ((GKEK.Phase.mk q 0).q - q)‖ ^ 2 ≤ r ^ 2
  have hq : (GKEK.Phase.mk q 0).q = q := by
    simp only [GKEK.Phase.q, GKEK.Phase.mk, WithLp.ofLp_toLp]
  have hp : (GKEK.Phase.mk q 0).p = 0 := by
    simp only [GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_toLp]
  rw [hq, hp]
  simp only [sub_self, norm_zero, smul_zero, add_zero]
  calc
    0 ^ 2 + 0 ^ 2 = 0 := by norm_num
    _ ≤ r ^ 2 := sq_nonneg r

private theorem terminalCenter_interior {d : ℕ} (q : GKEK.Pos d)
    (θ r : ℝ) (hr : 0 < r) :
    GKEK.Phase.mk q 0 ∈ interior (GKEK.tiltedEllipsoid q θ r) := by
  have hIopen : IsOpen
      ((terminalTiltHomeomorph q θ) ⁻¹' Metric.ball (0 : GKEK.Phase d) r) :=
    Metric.isOpen_ball.preimage (terminalTiltHomeomorph q θ).continuous
  have hIsub :
      (terminalTiltHomeomorph q θ) ⁻¹' Metric.ball (0 : GKEK.Phase d) r ⊆
        GKEK.tiltedEllipsoid q θ r := by
    rw [terminalEllipsoid_eq_preimage_closedBall q θ r hr]
    exact preimage_mono Metric.ball_subset_closedBall
  have hcenter :
      GKEK.Phase.mk q 0 ∈
        (terminalTiltHomeomorph q θ) ⁻¹' Metric.ball (0 : GKEK.Phase d) r := by
    rw [mem_preimage, terminalTiltHomeomorph_apply]
    simp only [Metric.mem_ball, dist_zero_right, GKEK.Phase.q, GKEK.Phase.p,
      GKEK.Phase.mk, WithLp.ofLp_toLp, sub_self, smul_zero, add_zero]
    have hzero : (WithLp.toLp 2 (0, 0) : GKEK.Phase d) = 0 := by
      apply (WithLp.ext_iff 2).mpr
      exact Prod.ext rfl rfl
    rw [hzero]
    simpa using hr
  exact interior_maximal hIsub hIopen hcenter

private theorem terminalEllipsoid_dist_le {d : ℕ} (q : GKEK.Pos d)
    (θ r : ℝ) (hr : 0 < r) {x : GKEK.Phase d}
    (hx : x ∈ GKEK.tiltedEllipsoid q θ r) :
    dist x (GKEK.Phase.mk q 0) ≤ (2 + |θ|) * r := by
  have hqSq : ‖x.q - q‖ ^ 2 ≤ r ^ 2 := by
    have h := hx
    change ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 ≤ r ^ 2 at h
    nlinarith [sq_nonneg ‖x.p + θ • (x.q - q)‖]
  have hq : ‖x.q - q‖ ≤ r :=
    (sq_le_sq₀ (norm_nonneg _) hr.le).mp hqSq
  have hpAdjSq : ‖x.p + θ • (x.q - q)‖ ^ 2 ≤ r ^ 2 := by
    have h := hx
    change ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 ≤ r ^ 2 at h
    nlinarith [sq_nonneg ‖x.q - q‖]
  have hpAdj : ‖x.p + θ • (x.q - q)‖ ≤ r :=
    (sq_le_sq₀ (norm_nonneg _) hr.le).mp hpAdjSq
  have hp : ‖x.p‖ ≤ (1 + |θ|) * r := by
    calc
      ‖x.p‖ = ‖(x.p + θ • (x.q - q)) - θ • (x.q - q)‖ := by congr 1; abel
      _ ≤ ‖x.p + θ • (x.q - q)‖ + ‖θ • (x.q - q)‖ := norm_sub_le _ _
      _ = ‖x.p + θ • (x.q - q)‖ + |θ| * ‖x.q - q‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ r + |θ| * r := add_le_add hpAdj (mul_le_mul_of_nonneg_left hq (abs_nonneg θ))
      _ = (1 + |θ|) * r := by ring
  have hdiff : x - GKEK.Phase.mk q 0 = GKEK.Phase.mk (x.q - q) x.p := by
    apply (WithLp.ext_iff 2).mpr
    exact Prod.ext (by simp [GKEK.Phase.q, GKEK.Phase.mk])
      (by simp [GKEK.Phase.p, GKEK.Phase.mk])
  have hnormSq : ‖x - GKEK.Phase.mk q 0‖ ^ 2 =
      ‖x.q - q‖ ^ 2 + ‖x.p‖ ^ 2 := by
    rw [hdiff, WithLp.prod_norm_sq_eq_of_L2]
    rfl
  have hnorm : ‖x - GKEK.Phase.mk q 0‖ ≤ ‖x.q - q‖ + ‖x.p‖ := by
    have hqpos := norm_nonneg (x.q - q)
    have hppos := norm_nonneg x.p
    have hxpos := norm_nonneg (x - GKEK.Phase.mk q 0)
    nlinarith [hnormSq]
  calc
    dist x (GKEK.Phase.mk q 0) = ‖x - GKEK.Phase.mk q 0‖ := dist_eq_norm x _
    _ ≤ ‖x.q - q‖ + ‖x.p‖ := hnorm
    _ ≤ r + (1 + |θ|) * r := add_le_add hq hp
    _ = (2 + |θ|) * r := by ring

private theorem exists_small_terminal_radius {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hUcont : Continuous U) (q : GKEK.Pos d) (θ lam Hbound ρ : ℝ)
    (hlevel : U q < lam) (hbound : U q < Hbound) (hρ : 0 < ρ) :
    ∃ r, 0 < r ∧
      (∀ x ∈ GKEK.tiltedEllipsoid q θ r, dist x (GKEK.Phase.mk q 0) < ρ) ∧
      (∀ x ∈ GKEK.tiltedEllipsoid q θ r, GKEK.ham U x < lam) ∧
      (∀ x ∈ GKEK.tiltedEllipsoid q θ r, GKEK.ham U x < Hbound) := by
  let η := min (lam - U q) (Hbound - U q)
  have hη : 0 < η := lt_min (sub_pos.mpr hlevel) (sub_pos.mpr hbound)
  have hopen : IsOpen {q' : GKEK.Pos d | U q' < U q + η / 2} :=
    isOpen_lt hUcont continuous_const
  have hqopen : q ∈ {q' : GKEK.Pos d | U q' < U q + η / 2} := by
    simp
    linarith
  obtain ⟨δ, hδ, hδball⟩ := Metric.isOpen_iff.mp hopen q hqopen
  let cdist := 2 + |θ|
  let ckin := 1 + |θ|
  have hcdist : 0 < cdist := by positivity
  have hckin : 0 < ckin := by positivity
  let r := min (δ / 2) (min (ρ / (2 * cdist)) (Real.sqrt η / (2 * ckin)))
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hrδ : r < δ := by
    have hrle : r ≤ δ / 2 := min_le_left _ _
    linarith
  have hrρ : cdist * r ≤ ρ / 2 := by
    have hrle : r ≤ ρ / (2 * cdist) :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    calc
      cdist * r ≤ cdist * (ρ / (2 * cdist)) := mul_le_mul_of_nonneg_left hrle hcdist.le
      _ = ρ / 2 := by field_simp
  have hrη : ckin * r ≤ Real.sqrt η / 2 := by
    have hrle : r ≤ Real.sqrt η / (2 * ckin) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    calc
      ckin * r ≤ ckin * (Real.sqrt η / (2 * ckin)) := mul_le_mul_of_nonneg_left hrle hckin.le
      _ = Real.sqrt η / 2 := by field_simp
  refine ⟨r, hr, ?_, ?_, ?_⟩
  · intro x hx
    have hdist := terminalEllipsoid_dist_le q θ r hr hx
    exact lt_of_le_of_lt hdist (by linarith [hrρ, hρ])
  · intro x hx
    have hqSq : ‖x.q - q‖ ^ 2 ≤ r ^ 2 := by
      have h := hx
      change ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 ≤ r ^ 2 at h
      nlinarith [sq_nonneg ‖x.p + θ • (x.q - q)‖]
    have hq : ‖x.q - q‖ ≤ r :=
      (sq_le_sq₀ (norm_nonneg _) hr.le).mp hqSq
    have hqxball : x.q ∈ Metric.ball q δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt hq hrδ
    have hUbound : U x.q < U q + η / 2 := hδball hqxball
    have hpAdjSq : ‖x.p + θ • (x.q - q)‖ ^ 2 ≤ r ^ 2 := by
      have h := hx
      change ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 ≤ r ^ 2 at h
      nlinarith [sq_nonneg ‖x.q - q‖]
    have hpAdj : ‖x.p + θ • (x.q - q)‖ ≤ r :=
      (sq_le_sq₀ (norm_nonneg _) hr.le).mp hpAdjSq
    have hp : ‖x.p‖ ≤ ckin * r := by
      calc
        ‖x.p‖ = ‖(x.p + θ • (x.q - q)) - θ • (x.q - q)‖ := by congr 1; abel
        _ ≤ ‖x.p + θ • (x.q - q)‖ + ‖θ • (x.q - q)‖ := norm_sub_le _ _
        _ = ‖x.p + θ • (x.q - q)‖ + |θ| * ‖x.q - q‖ := by
          rw [norm_smul, Real.norm_eq_abs]
        _ ≤ r + |θ| * r := add_le_add hpAdj (mul_le_mul_of_nonneg_left hq (abs_nonneg θ))
        _ = ckin * r := by dsimp [ckin]; ring
    have hpη : ‖x.p‖ ≤ Real.sqrt η / 2 := le_trans hp hrη
    have hkin : ‖x.p‖ ^ 2 / 2 ≤ η / 8 := by
      have hsqrt : (Real.sqrt η) ^ 2 = η := Real.sq_sqrt hη.le
      have hsq := (sq_le_sq₀ (norm_nonneg x.p) (by positivity)).mpr hpη
      nlinarith
    change U x.q + ‖x.p‖ ^ 2 / 2 < lam
    have hηlam : η ≤ lam - U q := min_le_left _ _
    linarith
  · intro x hx
    have hqSq : ‖x.q - q‖ ^ 2 ≤ r ^ 2 := by
      have h := hx
      change ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 ≤ r ^ 2 at h
      nlinarith [sq_nonneg ‖x.p + θ • (x.q - q)‖]
    have hq : ‖x.q - q‖ ≤ r :=
      (sq_le_sq₀ (norm_nonneg _) hr.le).mp hqSq
    have hqxball : x.q ∈ Metric.ball q δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt hq hrδ
    have hUbound : U x.q < U q + η / 2 := hδball hqxball
    have hpAdjSq : ‖x.p + θ • (x.q - q)‖ ^ 2 ≤ r ^ 2 := by
      have h := hx
      change ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 ≤ r ^ 2 at h
      nlinarith [sq_nonneg ‖x.q - q‖]
    have hpAdj : ‖x.p + θ • (x.q - q)‖ ≤ r :=
      (sq_le_sq₀ (norm_nonneg _) hr.le).mp hpAdjSq
    have hp : ‖x.p‖ ≤ ckin * r := by
      calc
        ‖x.p‖ = ‖(x.p + θ • (x.q - q)) - θ • (x.q - q)‖ := by congr 1; abel
        _ ≤ ‖x.p + θ • (x.q - q)‖ + ‖θ • (x.q - q)‖ := norm_sub_le _ _
        _ = ‖x.p + θ • (x.q - q)‖ + |θ| * ‖x.q - q‖ := by
          rw [norm_smul, Real.norm_eq_abs]
        _ ≤ r + |θ| * r := add_le_add hpAdj (mul_le_mul_of_nonneg_left hq (abs_nonneg θ))
        _ = ckin * r := by dsimp [ckin]; ring
    have hpη : ‖x.p‖ ≤ Real.sqrt η / 2 := le_trans hp hrη
    have hkin : ‖x.p‖ ^ 2 / 2 ≤ η / 8 := by
      have hsqrt : (Real.sqrt η) ^ 2 = η := Real.sq_sqrt hη.le
      have hsq := (sq_le_sq₀ (norm_nonneg x.p) (by positivity)).mpr hpη
      nlinarith
    change U x.q + ‖x.p‖ ^ 2 / 2 < Hbound
    have hηbound : η ≤ Hbound - U q := min_le_right _ _
    linarith

/-! The main result of this file is below. -/
/-- The diffusive placement step in the proof of the standing assumptions on the level and the
terminals: sufficiently small tilted terminals satisfy the clearance and energy bounds, and the
fixed-terminal component separation conclusion follows. -/
theorem terminalsDiffusivePlacement {d : ℕ} (hd : 0 < d) (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos
  d) (hU : GKEK.Standing U qa qb) (z n : GKEK.Phase d) (Hstar rstar : ℝ) (N : Set (GKEK.Phase
  d)) (φ₀ : ℝ → ℝ) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (sminus splus : ℝ) (Y : Set
  (EuclideanSpace ℝ (Fin (2 * d - 1)))) (Ominus Oplus : Set (GKEK.Phase d)) (δ₀ : ℝ) (hrstar :
  0 < rstar) (hδ₀ : 0 < δ₀) (hN : N = (fun c => z + P c) '' (WithLp.toLp 2 '' (Set.Ioo sminus
  splus ×ˢ Y))) (hOminus : Ominus = connectedComponentIn {x : GKEK.Phase d | GKEK.ham U x <
  Hstar - δ₀} (GKEK.Phase.mk qa 0)) (hOplus : Oplus = connectedComponentIn {x : GKEK.Phase d |
  GKEK.ham U x < Hstar - δ₀} (GKEK.Phase.mk qb 0)) (hxaIsland : GKEK.Phase.mk qa 0 ∈ Ominus)
  (hxbIsland : GKEK.Phase.mk qb 0 ∈ Oplus) (hxaOutside : GKEK.Phase.mk qa 0 ∉ closure N)
  (hxbOutside : GKEK.Phase.mk qb 0 ∉ closure N) (hheight : max (U qa) (U qb) < Hstar - rstar)
  (hEndMinus : (fun c => z + P c) '' (WithLp.toLp 2 '' ({sminus} ×ˢ closure Y)) ⊆ Ominus)
  (hEndPlus : (fun c => z + P c) '' (WithLp.toLp 2 '' ({splus} ×ˢ closure Y)) ⊆ Oplus) (hsep :
  ∀ x ∈ {x : GKEK.Phase d | GKEK.ham U x < Hstar + rstar / 8} \ closure N, ¬ ((closure
  (connectedComponentIn ({x : GKEK.Phase d | GKEK.ham U x < Hstar + rstar / 8} \ closure N) x)
  ∩ (GKEK.Internal.Assembly.ekSideSets U z n (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0) Hstar
  rstar N φ₀).1).Nonempty ∧ (closure (connectedComponentIn ({x : GKEK.Phase d | GKEK.ham U x <
  Hstar + rstar / 8} \ closure N) x) ∩ (GKEK.Internal.Assembly.ekSideSets U z n (GKEK.Phase.mk
  qa 0) (GKEK.Phase.mk qb 0) Hstar rstar N φ₀).2).Nonempty)) : (∀ lam : ℝ, GKEK.IsLevel U qa qb
  lam → ∀ θA θB : ℝ, 0 < θA → 0 < θB → ∃ rA rB : ℝ, 0 < rA ∧ 0 < rB ∧ GKEK.IsTerminal U lam qa
  (GKEK.tiltedEllipsoid qa θA rA) ∧ GKEK.IsTerminal U lam qb (GKEK.tiltedEllipsoid qb θB rB) ∧
  Disjoint (GKEK.tiltedEllipsoid qa θA rA) (GKEK.tiltedEllipsoid qb θB rB) ∧ Disjoint
  (GKEK.tiltedEllipsoid qa θA rA ∪ GKEK.tiltedEllipsoid qb θB rB) (closure N) ∧ (∀ x ∈
  GKEK.tiltedEllipsoid qa θA rA ∪ GKEK.tiltedEllipsoid qb θB rB, GKEK.ham U x ≤ Hstar - rstar))
  ∧ (∀ (lamA lamB : ℝ) (A B : Set (GKEK.Phase d)), GKEK.IsTerminal U lamA qa A →
  GKEK.IsTerminal U lamB qb B → Disjoint (A ∪ B) (closure N) → (∀ x ∈ A ∪ B, GKEK.ham U x ≤
  Hstar - rstar) → A ⊆ connectedComponentIn ({x : GKEK.Phase d | GKEK.ham U x < Hstar + rstar /
  8} \ closure N) (GKEK.Phase.mk qa 0) ∧ B ⊆ connectedComponentIn ({x : GKEK.Phase d | GKEK.ham
  U x < Hstar + rstar / 8} \ closure N) (GKEK.Phase.mk qb 0) ∧ Disjoint A B ∧ (∀ x ∈ {x :
  GKEK.Phase d | GKEK.ham U x < Hstar + rstar / 8} \ closure N, ¬ ((closure
  (connectedComponentIn ({x : GKEK.Phase d | GKEK.ham U x < Hstar + rstar / 8} \ closure N) x)
  ∩ ((GKEK.Internal.Assembly.ekSideSets U z n (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0) Hstar
  rstar N φ₀).1 ∪ A)).Nonempty ∧ (closure (connectedComponentIn ({x : GKEK.Phase d | GKEK.ham U
  x < Hstar + rstar / 8} \ closure N) x) ∩ ((GKEK.Internal.Assembly.ekSideSets U z n
  (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0) Hstar rstar N φ₀).2 ∪ B)).Nonempty)) ∧ (Ominus ∩
  interior A).Nonempty ∧ (Oplus ∩ interior B).Nonempty)
  := by
  -- These source data are retained in the target statement but are not needed in this consequence.
  have _ : 0 < d := hd
  have _ := hN
  have _ := hEndMinus
  have _ := hEndPlus
  classical
  have hUcont : Continuous U := hU.lip.continuous
  have hhamcont : Continuous (GKEK.ham U) := by
    change Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.fst x)
      exact WithLp.continuous_fst 2 _ _
    have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.snd x)
      exact WithLp.continuous_snd 2 _ _
    have hkin : Continuous (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) :=
      ((continuous_norm.comp hp).pow 2).div_const 2
    exact (hUcont.comp hq).add hkin
  constructor
  · intro lam hlevel θA θB hθA hθB
    let xa := GKEK.Phase.mk qa 0
    let xb := GKEK.Phase.mk qb 0
    have hUaLam : U qa < lam := lt_of_le_of_lt (le_max_left _ _) hlevel.1
    have hUbLam : U qb < lam := lt_of_le_of_lt (le_max_right _ _) hlevel.1
    have hUaHeight : U qa < Hstar - rstar := lt_of_le_of_lt (le_max_left _ _) hheight
    have hUbHeight : U qb < Hstar - rstar := lt_of_le_of_lt (le_max_right _ _) hheight
    have hxaNe : xa ≠ xb := by
      intro h
      apply hU.ne
      have hq := congrArg GKEK.Phase.q h
      simpa [xa, xb, GKEK.Phase.q, GKEK.Phase.mk] using hq
    have hdist : 0 < dist xa xb := dist_pos.mpr hxaNe
    have hNcomplOpen : IsOpen (closure N)ᶜ := isClosed_closure.isOpen_compl
    obtain ⟨δa, hδa, hballa⟩ := Metric.isOpen_iff.mp hNcomplOpen _ hxaOutside
    obtain ⟨δb, hδb, hballb⟩ := Metric.isOpen_iff.mp hNcomplOpen _ hxbOutside
    let ρa := min δa (dist xa xb / 3)
    let ρb := min δb (dist xa xb / 3)
    have hρa : 0 < ρa := lt_min hδa (by positivity)
    have hρb : 0 < ρb := lt_min hδb (by positivity)
    have hballa' : Metric.ball xa ρa ⊆ (closure N)ᶜ := by
      exact (Metric.ball_subset_ball (min_le_left _ _)).trans hballa
    have hballb' : Metric.ball xb ρb ⊆ (closure N)ᶜ := by
      exact (Metric.ball_subset_ball (min_le_left _ _)).trans hballb
    obtain ⟨rA, hrA, hnearA, hAlam, hAheight⟩ :=
      exists_small_terminal_radius U hUcont qa θA lam (Hstar - rstar) ρa
        hUaLam hUaHeight hρa
    obtain ⟨rB, hrB, hnearB, hBlam, hBheight⟩ :=
      exists_small_terminal_radius U hUcont qb θB lam (Hstar - rstar) ρb
        hUbLam hUbHeight hρb
    have hAcenter : xa ∈ GKEK.tiltedEllipsoid qa θA rA :=
      terminalCenter_mem qa θA rA
    have hBcenter : xb ∈ GKEK.tiltedEllipsoid qb θB rB :=
      terminalCenter_mem qb θB rB
    have hAwell : GKEK.tiltedEllipsoid qa θA rA ⊆ GKEK.well U lam xa := by
      change GKEK.tiltedEllipsoid qa θA rA ⊆
        connectedComponentIn {x | GKEK.ham U x ≤ lam} xa
      exact (terminalEllipsoid_isConnected qa θA rA hrA).isPreconnected.subset_connectedComponentIn
        hAcenter (fun x hx => le_of_lt (hAlam x hx))
    have hBwell : GKEK.tiltedEllipsoid qb θB rB ⊆ GKEK.well U lam xb := by
      change GKEK.tiltedEllipsoid qb θB rB ⊆
        connectedComponentIn {x | GKEK.ham U x ≤ lam} xb
      exact (terminalEllipsoid_isConnected qb θB rB hrB).isPreconnected.subset_connectedComponentIn
        hBcenter (fun x hx => le_of_lt (hBlam x hx))
    have hAterminal : GKEK.IsTerminal U lam qa (GKEK.tiltedEllipsoid qa θA rA) :=
      ⟨⟨θA, rA, hθA, hrA, rfl⟩, hAwell⟩
    have hBterminal : GKEK.IsTerminal U lam qb (GKEK.tiltedEllipsoid qb θB rB) :=
      ⟨⟨θB, rB, hθB, hrB, rfl⟩, hBwell⟩
    have hAB : Disjoint (GKEK.tiltedEllipsoid qa θA rA)
        (GKEK.tiltedEllipsoid qb θB rB) := by
      apply Set.disjoint_left.mpr
      intro x hxA hxB
      have htri : dist xa xb ≤ dist xa x + dist x xb := dist_triangle xa x xb
      have hxa : dist xa x < ρa := by simpa [dist_comm] using hnearA x hxA
      have hxb : dist x xb < ρb := hnearB x hxB
      have hρa' : ρa ≤ dist xa xb / 3 := min_le_right _ _
      have hρb' : ρb ≤ dist xa xb / 3 := min_le_right _ _
      linarith
    have hclearA : Disjoint (GKEK.tiltedEllipsoid qa θA rA) (closure N) := by
      apply Set.disjoint_left.mpr
      intro x hx hxN
      have hxball : x ∈ Metric.ball xa ρa := Metric.mem_ball.mpr (hnearA x hx)
      exact (hballa' hxball) hxN
    have hclearB : Disjoint (GKEK.tiltedEllipsoid qb θB rB) (closure N) := by
      apply Set.disjoint_left.mpr
      intro x hx hxN
      have hxball : x ∈ Metric.ball xb ρb := Metric.mem_ball.mpr (hnearB x hx)
      exact (hballb' hxball) hxN
    have hclearUnion :
        Disjoint (GKEK.tiltedEllipsoid qa θA rA ∪ GKEK.tiltedEllipsoid qb θB rB)
          (closure N) := by
      apply Set.disjoint_left.mpr
      intro x hx hxN
      rcases hx with hxA | hxB
      · exact (Set.disjoint_left.mp hclearA) hxA hxN
      · exact (Set.disjoint_left.mp hclearB) hxB hxN
    refine ⟨rA, rB, hrA, hrB, hAterminal, hBterminal, hAB, hclearUnion, ?_⟩
    intro x hx
    rcases hx with hxA | hxB
    · exact le_of_lt (hAheight x hxA)
    · exact le_of_lt (hBheight x hxB)
  · intro lamA lamB A B hA hB hclear henergy
    let xa := GKEK.Phase.mk qa 0
    let xb := GKEK.Phase.mk qb 0
    let W := {x : GKEK.Phase d | GKEK.ham U x < Hstar + rstar / 8} \ closure N
    let sides := GKEK.Internal.Assembly.ekSideSets U z n xa xb Hstar rstar N φ₀
    have hxaLow : GKEK.ham U xa < Hstar - δ₀ := by
      have hx : xa ∈ connectedComponentIn
          {x : GKEK.Phase d | GKEK.ham U x < Hstar - δ₀} xa := by
        simpa [xa, hOminus] using hxaIsland
      exact connectedComponentIn_subset _ _ hx
    have hxbLow : GKEK.ham U xb < Hstar - δ₀ := by
      have hx : xb ∈ connectedComponentIn
          {x : GKEK.Phase d | GKEK.ham U x < Hstar - δ₀} xb := by
        simpa [xb, hOplus] using hxbIsland
      exact connectedComponentIn_subset _ _ hx
    have hxaW : xa ∈ W := by
      constructor
      · change GKEK.ham U xa < Hstar + rstar / 8
        linarith
      · simpa [xa] using hxaOutside
    have hxbW : xb ∈ W := by
      constructor
      · change GKEK.ham U xb < Hstar + rstar / 8
        linarith
      · simpa [xb] using hxbOutside
    have hWbase : IsOpen {x : GKEK.Phase d | GKEK.ham U x < Hstar + rstar / 8} :=
      isOpen_lt hhamcont continuous_const
    have hWopen : IsOpen W := by
      change IsOpen ({x : GKEK.Phase d | GKEK.ham U x < Hstar + rstar / 8} \ closure N)
      exact hWbase.sdiff isClosed_closure
    rcases hA.1 with ⟨θA, rA, hθA, hrA, hAe⟩
    rcases hB.1 with ⟨θB, rB, hθB, hrB, hBe⟩
    have hAcenter : xa ∈ A := by
      rw [hAe]
      exact terminalCenter_mem qa θA rA
    have hBcenter : xb ∈ B := by
      rw [hBe]
      exact terminalCenter_mem qb θB rB
    have hAconnected : IsConnected A := by
      rw [hAe]
      exact terminalEllipsoid_isConnected qa θA rA hrA
    have hBconnected : IsConnected B := by
      rw [hBe]
      exact terminalEllipsoid_isConnected qb θB rB hrB
    have hAinW : A ⊆ W := by
      intro x hx
      constructor
      · change GKEK.ham U x < Hstar + rstar / 8
        exact lt_of_le_of_lt (henergy x (Or.inl hx)) (by linarith)
      · intro hxN
        exact (Set.disjoint_left.mp hclear) (Or.inl hx) hxN
    have hBinW : B ⊆ W := by
      intro x hx
      constructor
      · change GKEK.ham U x < Hstar + rstar / 8
        exact lt_of_le_of_lt (henergy x (Or.inr hx)) (by linarith)
      · intro hxN
        exact (Set.disjoint_left.mp hclear) (Or.inr hx) hxN
    have hAcomp : A ⊆ connectedComponentIn W xa :=
      hAconnected.isPreconnected.subset_connectedComponentIn hAcenter hAinW
    have hBcomp : B ⊆ connectedComponentIn W xb :=
      hBconnected.isPreconnected.subset_connectedComponentIn hBcenter hBinW
    have hxaSide : xa ∈ sides.1 := by
      simp [sides, GKEK.Internal.Assembly.ekSideSets, xa]
    have hxbSide : xb ∈ sides.2 := by
      simp [sides, GKEK.Internal.Assembly.ekSideSets, xb]
    have hAB : Disjoint A B := by
      apply Set.disjoint_left.mpr
      intro y hyA hyB
      have hCa : connectedComponentIn W xa = connectedComponentIn W y :=
        connectedComponentIn_eq (hAcomp hyA)
      have hCb : connectedComponentIn W xb = connectedComponentIn W y :=
        connectedComponentIn_eq (hBcomp hyB)
      have hCab : connectedComponentIn W xa = connectedComponentIn W xb := hCa.trans hCb.symm
      have hsepXa := hsep xa hxaW
      apply hsepXa
      constructor
      · exact ⟨xa, subset_closure (mem_connectedComponentIn hxaW), hxaSide⟩
      · have hxbCa : xb ∈ connectedComponentIn W xa := by
          rw [hCab]
          exact mem_connectedComponentIn hxbW
        exact ⟨xb, subset_closure hxbCa, hxbSide⟩
    have hsepAug : ∀ x ∈ W,
        ¬ ((closure (connectedComponentIn W x) ∩ (sides.1 ∪ A)).Nonempty ∧
            (closure (connectedComponentIn W x) ∩ (sides.2 ∪ B)).Nonempty) := by
      intro x hxW hboth
      apply hsep x hxW
      constructor
      · rcases hboth.1 with ⟨y, hyclose, hyUnion⟩
        rcases hyUnion with hySide | hyA
        · exact ⟨y, hyclose, hySide⟩
        · have hCaOpen : IsOpen (connectedComponentIn W xa) :=
            hWopen.connectedComponentIn
          obtain ⟨w, hwCa, hwCx⟩ :=
            (mem_closure_iff_nhds.mp hyclose) (connectedComponentIn W xa)
              (hCaOpen.mem_nhds (hAcomp hyA))
          have hCxCa : connectedComponentIn W x = connectedComponentIn W xa :=
            (connectedComponentIn_eq hwCx).trans (connectedComponentIn_eq hwCa).symm
          have hxaCx : xa ∈ connectedComponentIn W x := by
            rw [hCxCa]
            exact mem_connectedComponentIn hxaW
          exact ⟨xa, subset_closure hxaCx, hxaSide⟩
      · rcases hboth.2 with ⟨y, hyclose, hyUnion⟩
        rcases hyUnion with hySide | hyB
        · exact ⟨y, hyclose, hySide⟩
        · have hCbOpen : IsOpen (connectedComponentIn W xb) :=
            hWopen.connectedComponentIn
          obtain ⟨w, hwCb, hwCx⟩ :=
            (mem_closure_iff_nhds.mp hyclose) (connectedComponentIn W xb)
              (hCbOpen.mem_nhds (hBcomp hyB))
          have hCxCb : connectedComponentIn W x = connectedComponentIn W xb :=
            (connectedComponentIn_eq hwCx).trans (connectedComponentIn_eq hwCb).symm
          have hxbCx : xb ∈ connectedComponentIn W x := by
            rw [hCxCb]
            exact mem_connectedComponentIn hxbW
          exact ⟨xb, subset_closure hxbCx, hxbSide⟩
    have hAinterior : xa ∈ interior A := by
      rw [hAe]
      exact terminalCenter_interior qa θA rA hrA
    have hBinterior : xb ∈ interior B := by
      rw [hBe]
      exact terminalCenter_interior qb θB rB hrB
    refine ⟨hAcomp, hBcomp, hAB, hsepAug, ?_, ?_⟩
    · exact ⟨xa, hxaIsland, hAinterior⟩
    · exact ⟨xb, hxbIsland, hBinterior⟩

end GKEK.Internal.Standing

end
