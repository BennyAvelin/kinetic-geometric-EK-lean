/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Topology.Order.IntermediateValue
public import GeometricKineticEK.Frozen.Defs.cornerU
public import GeometricKineticEK.Frozen.Defs.ham
public import GeometricKineticEK.Frozen.Defs.Phase_mk

/-!
# Corner example component analysis

The two sign regions of the quartic Hamiltonian sublevel are path connected and separated by
position zero.
-/

@[expose] public noncomputable section

open Set Topology

namespace GKEK.Internal.Examples.Corner

private abbrev CornerPos := GKEK.Pos 1
private abbrev CornerPhase := GKEK.Phase 1

private def cornerCoord (q : CornerPos) : ℝ := WithLp.ofLp q 0
private def cornerPhaseCoord (x : CornerPhase) : ℝ := cornerCoord x.q

private def cornerQa : CornerPos := EuclideanSpace.single 0 (-1)
private def cornerQb : CornerPos := EuclideanSpace.single 0 1
private def cornerXa : CornerPhase := GKEK.Phase.mk cornerQa 0
private def cornerXb : CornerPhase := GKEK.Phase.mk cornerQb 0

private def cornerHlt (lam : ℝ) : Set CornerPhase :=
  {x | GKEK.ham GKEK.cornerU x < lam}

private def cornerHneg (lam : ℝ) : Set CornerPhase :=
  {x | GKEK.ham GKEK.cornerU x < lam ∧ cornerPhaseCoord x < 0}

private def cornerHpos (lam : ℝ) : Set CornerPhase :=
  {x | GKEK.ham GKEK.cornerU x < lam ∧ 0 < cornerPhaseCoord x}

private lemma cornerPhase_mk_qp (x : CornerPhase) :
    GKEK.Phase.mk x.q x.p = x := by
  change WithLp.toLp 2 (WithLp.ofLp x) = x
  exact WithLp.toLp_ofLp 2 x

private lemma cornerPhaseCoord_mk (q p : CornerPos) :
    cornerPhaseCoord (GKEK.Phase.mk q p) = cornerCoord q := by
  simp [cornerPhaseCoord, cornerCoord, GKEK.Phase.q, GKEK.Phase.mk]

private lemma cornerHam_mk_zero (q : CornerPos) :
    GKEK.ham GKEK.cornerU (GKEK.Phase.mk q 0) = GKEK.cornerU q := by
  simp [GKEK.ham, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]

private lemma continuous_cornerPhaseCoord : Continuous cornerPhaseCoord := by
  change Continuous (fun x : CornerPhase => WithLp.ofLp x.q 0)
  exact continuous_apply 0 |>.comp <|
    (PiLp.lipschitzWith_ofLp 2 _).continuous |>.comp <|
      continuous_fst.comp (WithLp.prod_lipschitzWith_ofLp 2 _ _).continuous

private lemma continuous_cornerPhaseMk :
    Continuous (fun z : CornerPos × CornerPos => GKEK.Phase.mk z.1 z.2) := by
  change Continuous (WithLp.toLp 2)
  exact (WithLp.prod_lipschitzWith_toLp 2 _ _).continuous

private lemma corner_neg_segment (a t : ℝ) (ha : a < 0)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    |1 - ((1 - t) * a + t * (-1)) ^ 4| ≤ |1 - a ^ 4| ∧
      ((1 - t) * a + t * (-1)) < 0 := by
  let u : ℝ := -a
  let w : ℝ := (1 - t) * u + t
  have hu : 0 < u := by dsimp [u]; linarith only [ha]
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
  have hw : 0 ≤ w := add_nonneg (mul_nonneg h1t hu.le) ht₀
  have hwpos : 0 < w := by
    by_cases ht : t = 0
    · subst t
      simp [w, hu]
    · have htpos : 0 < t := lt_of_le_of_ne ht₀ (Ne.symm ht)
      exact add_pos_of_nonneg_of_pos (mul_nonneg h1t hu.le) htpos
  have hz : (1 - t) * a + t * (-1) = -w := by
    dsimp [u, w]
    ring
  have hzp : ((1 - t) * a + t * (-1)) ^ 4 = w ^ 4 := by
    rw [hz]
    ring
  have hap : a ^ 4 = u ^ 4 := by
    dsimp [u]
    ring
  constructor
  · rw [hzp, hap]
    by_cases hu₁ : u ≤ 1
    · have huw : u ≤ w := by
        calc
          u = (1 - t) * u + t * u := by ring
          _ ≤ (1 - t) * u + t * 1 :=
            add_le_add (le_rfl) (mul_le_mul_of_nonneg_left hu₁ ht₀)
          _ = w := by simp [w]
      have hw₁ : w ≤ 1 := by
        calc
          w = (1 - t) * u + t := rfl
          _ ≤ (1 - t) * 1 + t :=
            add_le_add (mul_le_mul_of_nonneg_left hu₁ h1t) (le_rfl)
          _ = 1 := by ring
      have hu₂ : u ^ 2 ≤ 1 := by
        simpa [pow_two] using mul_self_le_mul_self hu.le hu₁
      have hu₄ : u ^ 4 ≤ 1 := by
        calc
          u ^ 4 = u ^ 2 * u ^ 2 := by ring
          _ ≤ 1 * 1 := mul_self_le_mul_self (sq_nonneg u) hu₂
          _ = 1 := by norm_num
      have hu4w4 : u ^ 4 ≤ w ^ 4 := by
        have hu2w2 : u ^ 2 ≤ w ^ 2 := by
          simpa [pow_two] using mul_self_le_mul_self hu.le huw
        calc
          u ^ 4 = u ^ 2 * u ^ 2 := by ring
          _ ≤ w ^ 2 * w ^ 2 := mul_self_le_mul_self (sq_nonneg u) hu2w2
          _ = w ^ 4 := by ring
      have hw₄ : w ^ 4 ≤ 1 := by
        have hw2 : w ^ 2 ≤ 1 := by
          simpa [pow_two] using mul_self_le_mul_self hw hw₁
        calc
          w ^ 4 = w ^ 2 * w ^ 2 := by ring
          _ ≤ 1 * 1 := mul_self_le_mul_self (sq_nonneg w) hw2
          _ = 1 := by norm_num
      rw [abs_of_nonneg (sub_nonneg.mpr hw₄), abs_of_nonneg (sub_nonneg.mpr hu₄)]
      exact sub_le_sub_left hu4w4 1
    · have h1u : 1 ≤ u := le_of_not_ge hu₁
      have h1w : 1 ≤ w := by
        calc
          1 = (1 - t) * 1 + t * 1 := by ring
          _ ≤ (1 - t) * u + t * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left h1u h1t) (le_rfl)
          _ = w := by simp [w]
      have hwu : w ≤ u := by
        calc
          w = (1 - t) * u + t * 1 := by simp [w]
          _ ≤ (1 - t) * u + t * u :=
            add_le_add (le_rfl) (mul_le_mul_of_nonneg_left h1u ht₀)
          _ = u := by ring
      have hu4w4 : w ^ 4 ≤ u ^ 4 := by
        have hw2u2 : w ^ 2 ≤ u ^ 2 := by
          simpa [pow_two] using mul_self_le_mul_self hw hwu
        calc
          w ^ 4 = w ^ 2 * w ^ 2 := by ring
          _ ≤ u ^ 2 * u ^ 2 := mul_self_le_mul_self (sq_nonneg w) hw2u2
          _ = u ^ 4 := by ring
      have hu₄ : 1 ≤ u ^ 4 := by
        have h1u2 : (1 : ℝ) ^ 2 ≤ u ^ 2 :=
          (sq_le_sq₀ (by norm_num) hu.le).2 h1u
        calc
          1 = 1 ^ 2 * 1 ^ 2 := by norm_num
          _ ≤ u ^ 2 * u ^ 2 := mul_self_le_mul_self (sq_nonneg (1 : ℝ)) h1u2
          _ = u ^ 4 := by ring
      have hw₄ : 1 ≤ w ^ 4 := by
        have h1w2 : (1 : ℝ) ^ 2 ≤ w ^ 2 :=
          (sq_le_sq₀ (by norm_num) hw).2 h1w
        calc
          1 = 1 ^ 2 * 1 ^ 2 := by norm_num
          _ ≤ w ^ 2 * w ^ 2 := mul_self_le_mul_self (sq_nonneg (1 : ℝ)) h1w2
          _ = w ^ 4 := by ring
      rw [abs_of_nonpos (sub_nonpos.mpr hw₄), abs_of_nonpos (sub_nonpos.mpr hu₄)]
      linarith only [hu4w4]
  · rw [hz]
    linarith only [hwpos]

private lemma corner_pos_segment (a t : ℝ) (ha : 0 < a)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    |1 - ((1 - t) * a + t) ^ 4| ≤ |1 - a ^ 4| ∧
      0 < ((1 - t) * a + t) := by
  have hn := corner_neg_segment (-a) t (by linarith only [ha]) ht₀ ht₁
  have hneg : (1 - t) * (-a) + t * (-1) = -((1 - t) * a + t) := by ring
  have hpow : ((1 - t) * (-a) + t * (-1)) ^ 4 = ((1 - t) * a + t) ^ 4 := by
    rw [hneg]
    ring
  have ha4 : (-a) ^ 4 = a ^ 4 := by ring
  constructor
  · rw [← hpow, ← ha4]
    exact hn.1
  · rw [hneg] at hn
    linarith only [hn.2]

private def cornerNegPositionPath (q : CornerPos) (t : ℝ) : CornerPos :=
  (1 - t) • q + t • cornerQa

private def cornerPosPositionPath (q : CornerPos) (t : ℝ) : CornerPos :=
  (1 - t) • q + t • cornerQb

private lemma cornerNegPositionPath_coord (q : CornerPos) (t : ℝ) :
    cornerCoord (cornerNegPositionPath q t) = (1 - t) * cornerCoord q + t * (-1) := by
  simp [cornerCoord, cornerNegPositionPath, cornerQa, PiLp.smul_apply, PiLp.add_apply]

private lemma cornerPosPositionPath_coord (q : CornerPos) (t : ℝ) :
    cornerCoord (cornerPosPositionPath q t) = (1 - t) * cornerCoord q + t := by
  simp [cornerCoord, cornerPosPositionPath, cornerQb, PiLp.smul_apply, PiLp.add_apply]

private def cornerMomentumPath (x : CornerPhase) (t : ℝ) : CornerPhase :=
  GKEK.Phase.mk x.q ((1 - t) • x.p)

private def cornerNegPath (q : CornerPos) (t : ℝ) : CornerPhase :=
  GKEK.Phase.mk (cornerNegPositionPath q t) 0

private def cornerPosPath (q : CornerPos) (t : ℝ) : CornerPhase :=
  GKEK.Phase.mk (cornerPosPositionPath q t) 0

private lemma corner_momentum_path_ham_le (x : CornerPhase) (t : ℝ) (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) :
    GKEK.ham GKEK.cornerU (cornerMomentumPath x t) ≤
      GKEK.ham GKEK.cornerU x := by
  change GKEK.cornerU x.q + ‖(1 - t) • x.p‖ ^ 2 / 2 ≤
    GKEK.cornerU x.q + ‖x.p‖ ^ 2 / 2
  have hcoeff : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
  have hnorm : ‖(1 - t) • x.p‖ ≤ ‖x.p‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff]
    calc
      (1 - t) * ‖x.p‖ ≤ 1 * ‖x.p‖ :=
        mul_le_mul_of_nonneg_right (by linarith only [ht₀]) (norm_nonneg _)
      _ = ‖x.p‖ := one_mul _
  have hsq : ‖(1 - t) • x.p‖ ^ 2 ≤ ‖x.p‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hnorm
  have hdiv : ‖(1 - t) • x.p‖ ^ 2 / 2 ≤ ‖x.p‖ ^ 2 / 2 :=
    div_le_div_of_nonneg_right hsq (show 0 ≤ (2 : ℝ) by norm_num)
  exact add_le_add (le_rfl) hdiv

private lemma corner_neg_position_path_mem (lam : ℝ) (q : CornerPos)
    (henergy : GKEK.cornerU q < lam) (hq : cornerCoord q < 0)
    (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    cornerNegPath q t ∈ cornerHneg lam := by
  have hseg := corner_neg_segment (cornerCoord q) t hq ht₀ ht₁
  have hpot : GKEK.cornerU (cornerNegPositionPath q t) ≤ GKEK.cornerU q := by
    change |1 - cornerCoord (cornerNegPositionPath q t) ^ 4| ≤ |1 - cornerCoord q ^ 4|
    rw [cornerNegPositionPath_coord]
    exact hseg.1
  change GKEK.ham GKEK.cornerU (GKEK.Phase.mk (cornerNegPositionPath q t) 0) < lam ∧
    cornerCoord (cornerNegPositionPath q t) < 0
  rw [cornerHam_mk_zero]
  exact ⟨lt_of_le_of_lt hpot henergy, by
    simpa [cornerNegPositionPath_coord] using hseg.2⟩

private lemma corner_pos_position_path_mem (lam : ℝ) (q : CornerPos)
    (henergy : GKEK.cornerU q < lam) (hq : 0 < cornerCoord q)
    (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    cornerPosPath q t ∈ cornerHpos lam := by
  have hseg := corner_pos_segment (cornerCoord q) t hq ht₀ ht₁
  have hpot : GKEK.cornerU (cornerPosPositionPath q t) ≤ GKEK.cornerU q := by
    change |1 - cornerCoord (cornerPosPositionPath q t) ^ 4| ≤ |1 - cornerCoord q ^ 4|
    rw [cornerPosPositionPath_coord]
    exact hseg.1
  change GKEK.ham GKEK.cornerU (GKEK.Phase.mk (cornerPosPositionPath q t) 0) < lam ∧
    0 < cornerCoord (cornerPosPositionPath q t)
  rw [cornerHam_mk_zero]
  exact ⟨lt_of_le_of_lt hpot henergy, by
    simpa [cornerPosPositionPath_coord] using hseg.2⟩

private lemma corner_momentum_path_mem_neg (lam : ℝ) (x : CornerPhase)
    (hx : x ∈ cornerHneg lam) (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    cornerMomentumPath x t ∈ cornerHneg lam := by
  change GKEK.ham GKEK.cornerU x < lam ∧ cornerPhaseCoord x < 0 at hx
  rw [cornerHneg]
  constructor
  · exact lt_of_le_of_lt (corner_momentum_path_ham_le x t ht₀ ht₁) hx.1
  · simpa [cornerMomentumPath, cornerPhaseCoord, GKEK.Phase.q, GKEK.Phase.mk] using hx.2

private lemma corner_momentum_path_mem_pos (lam : ℝ) (x : CornerPhase)
    (hx : x ∈ cornerHpos lam) (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    cornerMomentumPath x t ∈ cornerHpos lam := by
  change GKEK.ham GKEK.cornerU x < lam ∧ 0 < cornerPhaseCoord x at hx
  rw [cornerHpos]
  constructor
  · exact lt_of_le_of_lt (corner_momentum_path_ham_le x t ht₀ ht₁) hx.1
  · simpa [cornerMomentumPath, cornerPhaseCoord, GKEK.Phase.q, GKEK.Phase.mk] using hx.2

private lemma corner_neg_to_center (lam : ℝ) (x : CornerPhase)
    (hx : x ∈ cornerHneg lam) : JoinedIn (cornerHneg lam) x cornerXa := by
  have hMom : JoinedIn (cornerHneg lam) x (GKEK.Phase.mk x.q 0) := by
    apply JoinedIn.ofLine (f := cornerMomentumPath x)
    · change ContinuousOn (fun t : ℝ => GKEK.Phase.mk x.q ((1 - t) • x.p)) unitInterval
      have hpair : ContinuousOn (fun t : ℝ => (x.q, (1 - t) • x.p)) unitInterval := by
        fun_prop
      exact continuous_cornerPhaseMk.comp_continuousOn hpair
    · simpa [cornerMomentumPath] using cornerPhase_mk_qp x
    · simp [cornerMomentumPath]
    · rintro y ⟨t, ht, rfl⟩
      exact corner_momentum_path_mem_neg lam x hx t ht.1 ht.2
  have henergy : GKEK.cornerU x.q < lam := by
    have hxE : GKEK.cornerU x.q + ‖x.p‖ ^ 2 / 2 < lam := by
      simpa [GKEK.ham] using hx.1
    exact lt_of_le_of_lt (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by norm_num))) hxE
  have hPos : JoinedIn (cornerHneg lam) (GKEK.Phase.mk x.q 0) cornerXa := by
    apply JoinedIn.ofLine (f := fun t => cornerNegPath x.q t)
    · change ContinuousOn
        ((fun z : CornerPos × CornerPos => GKEK.Phase.mk z.1 z.2) ∘
          (fun t : ℝ => ((1 - t) • x.q + t • cornerQa, (0 : CornerPos)))) unitInterval
      have hpair : ContinuousOn (fun t : ℝ =>
          ((1 - t) • x.q + t • cornerQa, (0 : CornerPos))) unitInterval := by fun_prop
      exact continuous_cornerPhaseMk.comp_continuousOn hpair
    · simp [cornerNegPath, cornerNegPositionPath]
    · simp [cornerNegPath, cornerNegPositionPath, cornerXa]
    · rintro y ⟨t, ht, rfl⟩
      exact corner_neg_position_path_mem lam x.q henergy hx.2 t ht.1 ht.2
  exact hMom.trans hPos

private lemma corner_pos_to_center (lam : ℝ) (x : CornerPhase)
    (hx : x ∈ cornerHpos lam) : JoinedIn (cornerHpos lam) x cornerXb := by
  have hMom : JoinedIn (cornerHpos lam) x (GKEK.Phase.mk x.q 0) := by
    apply JoinedIn.ofLine (f := cornerMomentumPath x)
    · change ContinuousOn (fun t : ℝ => GKEK.Phase.mk x.q ((1 - t) • x.p)) unitInterval
      have hpair : ContinuousOn (fun t : ℝ => (x.q, (1 - t) • x.p)) unitInterval := by
        fun_prop
      exact continuous_cornerPhaseMk.comp_continuousOn hpair
    · simpa [cornerMomentumPath] using cornerPhase_mk_qp x
    · simp [cornerMomentumPath]
    · rintro y ⟨t, ht, rfl⟩
      exact corner_momentum_path_mem_pos lam x hx t ht.1 ht.2
  have henergy : GKEK.cornerU x.q < lam := by
    have hxE : GKEK.cornerU x.q + ‖x.p‖ ^ 2 / 2 < lam := by
      simpa [GKEK.ham] using hx.1
    exact lt_of_le_of_lt (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by norm_num))) hxE
  have hPos : JoinedIn (cornerHpos lam) (GKEK.Phase.mk x.q 0) cornerXb := by
    apply JoinedIn.ofLine (f := fun t => cornerPosPath x.q t)
    · change ContinuousOn
        ((fun z : CornerPos × CornerPos => GKEK.Phase.mk z.1 z.2) ∘
          (fun t : ℝ => ((1 - t) • x.q + t • cornerQb, (0 : CornerPos)))) unitInterval
      have hpair : ContinuousOn (fun t : ℝ =>
          ((1 - t) • x.q + t • cornerQb, (0 : CornerPos))) unitInterval := by fun_prop
      exact continuous_cornerPhaseMk.comp_continuousOn hpair
    · simp [cornerPosPath, cornerPosPositionPath]
    · simp [cornerPosPath, cornerPosPositionPath, cornerXb]
    · rintro y ⟨t, ht, rfl⟩
      exact corner_pos_position_path_mem lam x.q henergy hx.2 t ht.1 ht.2
  exact hMom.trans hPos

private lemma corner_center_mem (lam : ℝ) (hlam : 0 < lam) :
    cornerXa ∈ cornerHneg lam ∧ cornerXb ∈ cornerHpos lam := by
  constructor
  · constructor
    · norm_num [cornerHneg, cornerHlt, cornerXa, cornerQa, GKEK.ham,
        GKEK.cornerU, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
      exact hlam
    · norm_num [cornerPhaseCoord, cornerCoord, cornerXa, cornerQa,
        GKEK.Phase.mk, GKEK.Phase.q]
  · constructor
    · norm_num [cornerHpos, cornerHlt, cornerXb, cornerQb, GKEK.ham,
        GKEK.cornerU, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
      exact hlam
    · norm_num [cornerPhaseCoord, cornerCoord, cornerXb, cornerQb,
        GKEK.Phase.mk, GKEK.Phase.q]

private lemma corner_neg_pathConnected (lam : ℝ) (hlam : 0 < lam) :
    IsPathConnected (cornerHneg lam) := by
  apply isPathConnected_iff.mpr
  refine ⟨⟨cornerXa, (corner_center_mem lam hlam).1⟩, ?_⟩
  intro x hx y hy
  exact (corner_neg_to_center lam x hx).trans (corner_neg_to_center lam y hy).symm

private lemma corner_pos_pathConnected (lam : ℝ) (hlam : 0 < lam) :
    IsPathConnected (cornerHpos lam) := by
  apply isPathConnected_iff.mpr
  refine ⟨⟨cornerXb, (corner_center_mem lam hlam).2⟩, ?_⟩
  intro x hx y hy
  exact (corner_pos_to_center lam x hx).trans (corner_pos_to_center lam y hy).symm

private lemma corner_coord_ne_zero (lam : ℝ) (hlam₁ : lam < 1)
    (x : CornerPhase) (hx : x ∈ cornerHlt lam) : cornerPhaseCoord x ≠ 0 := by
  change GKEK.ham GKEK.cornerU x < lam at hx
  intro hzero
  have hpot : GKEK.cornerU x.q = 1 := by
    rw [GKEK.cornerU]
    have hcoord : cornerCoord x.q = 0 := by simpa [cornerPhaseCoord] using hzero
    change |1 - cornerCoord x.q ^ 4| = 1
    rw [hcoord]
    norm_num
  have henergy : 1 + ‖x.p‖ ^ 2 / 2 < lam := by
    simpa [GKEK.ham, hpot] using hx
  have hnonneg : 0 ≤ ‖x.p‖ ^ 2 / 2 :=
    div_nonneg (sq_nonneg _) (by norm_num)
  linarith only [henergy, hnonneg, hlam₁]

private lemma corner_sign_of_mem (lam : ℝ) (hlam₁ : lam < 1)
    (x : CornerPhase) (hx : x ∈ cornerHlt lam) :
    x ∈ cornerHneg lam ∨ x ∈ cornerHpos lam := by
  have hne := corner_coord_ne_zero lam hlam₁ x hx
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · exact Or.inl ⟨hx, hneg⟩
  · exact Or.inr ⟨hx, hpos⟩

private lemma corner_neg_component_eq (lam : ℝ) (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (x : CornerPhase) (hx : x ∈ cornerHneg lam) :
    connectedComponentIn (cornerHlt lam) x = cornerHneg lam := by
  have hxlt : x ∈ cornerHlt lam := hx.1
  have hnegSub : cornerHneg lam ⊆ cornerHlt lam := fun _ hy => hy.1
  have hcompPre : IsPreconnected (connectedComponentIn (cornerHlt lam) x) :=
    isPreconnected_connectedComponentIn
  have hcompSign : connectedComponentIn (cornerHlt lam) x ⊆ cornerHneg lam := by
    intro y hy
    have hylt : y ∈ cornerHlt lam := connectedComponentIn_subset _ _ hy
    by_contra hyneg
    have hypos : y ∈ cornerHpos lam := by
      rcases corner_sign_of_mem lam hlam₁ y hylt with h | h
      · exact False.elim (hyneg h)
      · exact h
    have hzeroIcc : (0 : ℝ) ∈ Icc (cornerPhaseCoord x) (cornerPhaseCoord y) :=
      ⟨le_of_lt hx.2, le_of_lt hypos.2⟩
    have hzeroImage : (0 : ℝ) ∈ cornerPhaseCoord '' connectedComponentIn (cornerHlt lam) x :=
      hcompPre.intermediate_value (mem_connectedComponentIn hxlt) hy
        (continuous_cornerPhaseCoord.continuousOn) hzeroIcc
    rcases hzeroImage with ⟨z, hz, hcoord⟩
    exact (corner_coord_ne_zero lam hlam₁ z (connectedComponentIn_subset _ _ hz)) hcoord
  have hnegInComp : cornerHneg lam ⊆ connectedComponentIn (cornerHlt lam) x :=
    IsPreconnected.subset_connectedComponentIn
      (corner_neg_pathConnected lam hlam₀).isConnected.2 hx hnegSub
  exact subset_antisymm hcompSign hnegInComp

private lemma corner_pos_component_eq (lam : ℝ) (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (x : CornerPhase) (hx : x ∈ cornerHpos lam) :
    connectedComponentIn (cornerHlt lam) x = cornerHpos lam := by
  have hxlt : x ∈ cornerHlt lam := hx.1
  have hposSub : cornerHpos lam ⊆ cornerHlt lam := fun _ hy => hy.1
  have hcompPre : IsPreconnected (connectedComponentIn (cornerHlt lam) x) :=
    isPreconnected_connectedComponentIn
  have hcompSign : connectedComponentIn (cornerHlt lam) x ⊆ cornerHpos lam := by
    intro y hy
    have hylt : y ∈ cornerHlt lam := connectedComponentIn_subset _ _ hy
    by_contra hypos
    have hyneg : y ∈ cornerHneg lam := by
      rcases corner_sign_of_mem lam hlam₁ y hylt with h | h
      · exact h
      · exact False.elim (hypos h)
    have hzeroIcc : (0 : ℝ) ∈ Icc (cornerPhaseCoord y) (cornerPhaseCoord x) :=
      ⟨le_of_lt hyneg.2, le_of_lt hx.2⟩
    have hzeroImage : (0 : ℝ) ∈ cornerPhaseCoord '' connectedComponentIn (cornerHlt lam) x :=
      hcompPre.intermediate_value hy (mem_connectedComponentIn hxlt)
        (continuous_cornerPhaseCoord.continuousOn) hzeroIcc
    rcases hzeroImage with ⟨z, hz, hcoord⟩
    exact (corner_coord_ne_zero lam hlam₁ z (connectedComponentIn_subset _ _ hz)) hcoord
  have hposInComp : cornerHpos lam ⊆ connectedComponentIn (cornerHlt lam) x :=
    IsPreconnected.subset_connectedComponentIn
      (corner_pos_pathConnected lam hlam₀).isConnected.2 hx hposSub
  exact subset_antisymm hcompSign hposInComp

private lemma corner_projection (lam : ℝ) :
    (fun x : CornerPhase => x.q) '' cornerHlt lam =
      {q : CornerPos | 1 - lam < cornerCoord q ^ 4 ∧ cornerCoord q ^ 4 < 1 + lam} := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    change GKEK.ham GKEK.cornerU x < lam at hx
    have hxE : GKEK.cornerU x.q + ‖x.p‖ ^ 2 / 2 < lam := by
      simpa [GKEK.ham] using hx
    have hnonneg : 0 ≤ ‖x.p‖ ^ 2 / 2 := div_nonneg (sq_nonneg _) (by norm_num)
    have hU : GKEK.cornerU x.q < lam :=
      lt_of_le_of_lt (le_add_of_nonneg_right hnonneg) hxE
    have habs : |1 - cornerCoord x.q ^ 4| < lam := by
      simpa [GKEK.cornerU, cornerCoord] using hU
    have habs' := abs_lt.mp habs
    change 1 - lam < cornerCoord x.q ^ 4 ∧ cornerCoord x.q ^ 4 < 1 + lam
    constructor <;> linarith only [habs'.1, habs'.2]
  · intro hq
    have hbounds : 1 - lam < cornerCoord q ^ 4 ∧ cornerCoord q ^ 4 < 1 + lam := by
      simpa [cornerCoord] using hq
    have habs : |1 - cornerCoord q ^ 4| < lam := by
      apply abs_lt.mpr
      constructor <;> linarith only [hbounds.1, hbounds.2]
    refine ⟨GKEK.Phase.mk q 0, ?_, ?_⟩
    · change GKEK.ham GKEK.cornerU (GKEK.Phase.mk q 0) < lam
      rw [cornerHam_mk_zero]
      simpa [GKEK.cornerU, cornerCoord] using habs
    · simp [GKEK.Phase.q, GKEK.Phase.mk]

/-- The two sign regions of the corner sublevel are its path connected components, and their
configuration projection is the stated quartic annulus. The components step in the proof of
Proposition (prop:ek-global-corner-example). -/
theorem components (lam : ℝ) (hlam₀ : 0 < lam) (hlam₁ : lam < 1) :
    let qa : GKEK.Pos 1 := EuclideanSpace.single 0 (-1)
    let qb : GKEK.Pos 1 := EuclideanSpace.single 0 1
    let xa : GKEK.Phase 1 := GKEK.Phase.mk qa 0
    let xb : GKEK.Phase 1 := GKEK.Phase.mk qb 0
    let Hlt : Set (GKEK.Phase 1) := {x | GKEK.ham GKEK.cornerU x < lam}
    let Hneg : Set (GKEK.Phase 1) :=
      {x | GKEK.ham GKEK.cornerU x < lam ∧ WithLp.ofLp x.q 0 < 0}
    let Hpos : Set (GKEK.Phase 1) :=
      {x | GKEK.ham GKEK.cornerU x < lam ∧ 0 < WithLp.ofLp x.q 0}
    IsPathConnected Hneg ∧ IsPathConnected Hpos ∧ xa ∈ Hneg ∧ xb ∈ Hpos ∧
      (∀ x ∈ Hlt, x ∈ Hneg ∨ x ∈ Hpos) ∧
      (∀ x ∈ Hneg, connectedComponentIn Hlt x = Hneg) ∧
      (∀ x ∈ Hpos, connectedComponentIn Hlt x = Hpos) ∧
      (fun x : GKEK.Phase 1 => x.q) '' Hlt =
        {q : GKEK.Pos 1 |
          1 - lam < (WithLp.ofLp q 0) ^ 4 ∧ (WithLp.ofLp q 0) ^ 4 < 1 + lam} := by
  change IsPathConnected (cornerHneg lam) ∧ IsPathConnected (cornerHpos lam) ∧
    cornerXa ∈ cornerHneg lam ∧ cornerXb ∈ cornerHpos lam ∧
    (∀ x ∈ cornerHlt lam, x ∈ cornerHneg lam ∨ x ∈ cornerHpos lam) ∧
    (∀ x ∈ cornerHneg lam,
      connectedComponentIn (cornerHlt lam) x = cornerHneg lam) ∧
    (∀ x ∈ cornerHpos lam,
      connectedComponentIn (cornerHlt lam) x = cornerHpos lam) ∧
    (fun x : CornerPhase => x.q) '' cornerHlt lam =
      {q : CornerPos | 1 - lam < cornerCoord q ^ 4 ∧ cornerCoord q ^ 4 < 1 + lam}
  have hcent := corner_center_mem lam hlam₀
  refine ⟨corner_neg_pathConnected lam hlam₀, corner_pos_pathConnected lam hlam₀,
    hcent.1, hcent.2, ?_, ?_, ?_, corner_projection lam⟩
  · exact fun x hx => corner_sign_of_mem lam hlam₁ x hx
  · intro x hx
    exact corner_neg_component_eq lam hlam₀ hlam₁ x hx
  · intro x hx
    exact corner_pos_component_eq lam hlam₀ hlam₁ x hx

end GKEK.Internal.Examples.Corner

end
