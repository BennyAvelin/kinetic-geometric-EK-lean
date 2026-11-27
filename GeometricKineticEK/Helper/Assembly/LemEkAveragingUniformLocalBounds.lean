/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Helper.Assembly.EqEkInhomogeneousHarnack
public import GeometricKineticEK.Helper.Assembly.LemEkAveragingFiniteBoundarySeed
public import GeometricKineticEK.Helper.Assembly.LemEkAveragingIterateKineticHarnack
public import GeometricKineticEK.Helper.Assembly.LemEkAveragingStationaryHarnackClass
public import GeometricKineticEK.Helper.Assembly.LemEkAveragingAdmissibleExteriorCurves

/-! # Uniform exterior bounds for the killed occupation -/

@[expose] public section

open MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace GKEK.Internal.Assembly

private theorem uniformLocalBounds_phaseReflect {d : ℕ} (x : GKEK.Phase d) :
    GKEK.Phase.mk (-(GKEK.Phase.mk (-x.q) x.p).q)
      (GKEK.Phase.mk (-x.q) x.p).p = x := by
  apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
  simp only [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.equiv_apply, neg_neg]

private theorem uniformLocalBounds_timeZero {d : ℕ}
    (f : ℝ → GKEK.Phase d → ℝ) (x : GKEK.Phase d) :
    GKEK.Internal.Assembly.killedTimeIntegral f 0 x = 0 := by
  change (∫ t in (0 : ℝ)..(0 : ℝ), f t x) = 0
  exact intervalIntegral.integral_same

set_option maxHeartbeats 400000 in
-- The Harnack-chain export has a large dependent conclusion; keep the reduction budget at the
-- project maximum while applying it.
private theorem uniformLocalBounds_point {d : ℕ} (U : GKEK.Pos d → ℝ)
    (qa qb : GKEK.Pos d) (hU : GKEK.Standing U qa qb) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (lam : ℝ)
    (hlevel : GKEK.IsLevel U qa qb lam) (B : Set (GKEK.Phase d))
    (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k))
    (x z : GKEK.Phase d) (hx : x ∉ B) (hz : z ∉ B) :
    ∃ V : Set (GKEK.Phase d), x ∈ V ∧ IsOpen V ∧ ∃ C : ℝ, 0 < C ∧
      ∀ T ≥ 0, ∀ y ∈ V,
        GKEK.Internal.Assembly.killedTimeIntegral
            (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T y ≤
          C * (GKEK.Internal.Assembly.killedTimeIntegral
            (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T z + 1) := by
  classical
  have hd : 0 < d := by
    by_contra h
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h
    subst d
    exact hU.ne (Subsingleton.elim _ _)
  obtain ⟨θ, R, hθ, hR, hB_eq⟩ := hB.1
  have hxell : x ∉ GKEK.tiltedEllipsoid qb θ R := by
    simpa [hB_eq] using hx
  have hzell : z ∉ GKEK.tiltedEllipsoid qb θ R := by
    simpa [hB_eq] using hz
  have hxineq : R ^ 2 < ‖x.q - qb‖ ^ 2 + ‖x.p + θ • (x.q - qb)‖ ^ 2 := by
    exact lt_of_not_ge (by simpa [GKEK.tiltedEllipsoid] using hxell)
  have hzineq : R ^ 2 < ‖z.q - qb‖ ^ 2 + ‖z.p + θ • (z.q - qb)‖ ^ 2 := by
    exact lt_of_not_ge (by simpa [GKEK.tiltedEllipsoid] using hzell)
  have hxout : R ^ 2 < ‖(-x.q) + qb‖ ^ 2 +
      ‖x.p - θ • ((-x.q) + qb)‖ ^ 2 := by
    have hq : (-x.q) + qb = -(x.q - qb) := by abel
    have hqnorm : ‖(-x.q) + qb‖ ^ 2 = ‖x.q - qb‖ ^ 2 := by
      rw [hq, norm_neg]
    have hp : x.p - θ • ((-x.q) + qb) = x.p + θ • (x.q - qb) := by
      rw [hq]
      module
    rw [hqnorm, hp]
    exact hxineq
  have hzout : R ^ 2 < ‖(-z.q) + qb‖ ^ 2 +
      ‖z.p - θ • ((-z.q) + qb)‖ ^ 2 := by
    have hq : (-z.q) + qb = -(z.q - qb) := by abel
    have hqnorm : ‖(-z.q) + qb‖ ^ 2 = ‖z.q - qb‖ ^ 2 := by
      rw [hq, norm_neg]
    have hp : z.p - θ • ((-z.q) + qb) = z.p + θ • (z.q - qb) := by
      rw [hq]
      module
    rw [hqnorm, hp]
    exact hzineq
  let x₀ : GKEK.Phase d := GKEK.Phase.mk (-x.q) x.p
  let x₁ : GKEK.Phase d := GKEK.Phase.mk (-z.q) z.p
  have hout₀ : R ^ 2 < ‖x₀.q + qb‖ ^ 2 + ‖x₀.p - θ • (x₀.q + qb)‖ ^ 2 := by
    simpa [x₀, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hxout
  have hout₁ : R ^ 2 < ‖x₁.q + qb‖ ^ 2 + ‖x₁.p - θ • (x₁.q + qb)‖ ^ 2 := by
    simpa [x₁, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hzout
  obtain ⟨L, hL, cpath, hccont, hcpos₀, hcmom₀, hcpos₁, hcmom₁, hcenergy⟩ :=
    GKEK.Internal.Assembly.admissibleExteriorCurves hd qb θ R hR x₀ x₁ hout₀ hout₁
  have hExterior : ∀ t ∈ Set.Icc (0 : ℝ) L,
      GKEK.Phase.mk (qb - cpath.position t) (cpath.momentum t) ∉ B := by
    intro t ht hmem
    have hmem' :
        ‖(GKEK.Phase.mk (qb - cpath.position t) (cpath.momentum t)).q - qb‖ ^ 2 +
          ‖(GKEK.Phase.mk (qb - cpath.position t) (cpath.momentum t)).p +
            θ • ((GKEK.Phase.mk (qb - cpath.position t) (cpath.momentum t)).q - qb)‖ ^ 2 ≤
          R ^ 2 := by
      simpa [hB_eq, GKEK.tiltedEllipsoid, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_toLp,
        WithLp.toLp_fst, WithLp.toLp_snd] using hmem
    have hq : qb - cpath.position t - qb = -cpath.position t := by abel
    have hp : cpath.momentum t + θ • (qb - cpath.position t - qb) =
        cpath.momentum t - θ • cpath.position t := by rw [hq]; module
    have hmem'' :
        ‖cpath.position t‖ ^ 2 +
          ‖cpath.momentum t - θ • cpath.position t‖ ^ 2 ≤ R ^ 2 := by
      simpa [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
        WithLp.toLp_fst, WithLp.toLp_snd, hq, hp, norm_neg, add_comm,
        sub_eq_add_neg] using hmem'
    exact (not_le_of_gt (hcenergy t ht)) hmem''
  obtain ⟨ellD, CH, cH, ell₀, N₀, hellD, hCH, hcH, hell₀, hell₀D, hiterate⟩ :=
    GKEK.Internal.Assembly.iterateKineticHarnack U qa qb hU γ ε hγ hε lam hlevel B hB
      w hw L hL cpath hExterior
  let τ₀ : ℝ := (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2
  have hτ₀ : 0 < τ₀ := by norm_num [τ₀]
  have hden : 0 < τ₀ * ell₀ ^ 2 := mul_pos hτ₀ (sq_pos_of_pos hell₀)
  obtain ⟨N, hNbig⟩ := exists_nat_gt (max (N₀ : ℝ) (L / (τ₀ * ell₀ ^ 2)))
  have hN₀ : N₀ ≤ N := by
    exact_mod_cast (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hNbig))
  have hNpos : 0 < N := by
    have hthreshold : 0 < L / (τ₀ * ell₀ ^ 2) := div_pos hL hden
    have hNreal : (0 : ℝ) < N := lt_trans hthreshold
      (lt_of_le_of_lt (le_max_right _ _) hNbig)
    exact_mod_cast hNreal
  have hNreal : L / (τ₀ * ell₀ ^ 2) < (N : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hNbig
  have hratio : (L / (N : ℝ)) / τ₀ < ell₀ ^ 2 := by
    rw [div_div]
    apply (div_lt_iff₀ (mul_pos (Nat.cast_pos.mpr hNpos) hτ₀)).2
    have hmul := (div_lt_iff₀ hden).1 hNreal
    nlinarith [hmul]
  have hell : Real.sqrt ((L / (N : ℝ)) / τ₀) < ell₀ :=
    (Real.sqrt_lt' hell₀).2 hratio
  have hiterateN := hiterate N hN₀ hNpos hell
  let ell : ℝ := Real.sqrt ((L / (N : ℝ)) / ((19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2))
  let ρ : ℝ := (1 / 20 : ℝ) * ell / 4
  have hρ : 0 < ρ := by
    dsimp [ρ]
    positivity
  let V : Set (GKEK.Phase d) :=
    (fun y : GKEK.Phase d => y.q) ⁻¹' Metric.ball x.q (ρ ^ 3) ∩
      (fun y : GKEK.Phase d => y.p) ⁻¹' Metric.ball x.p ρ
  have hqCont : Continuous (fun y : GKEK.Phase d => y.q) :=
    WithLp.continuous_fst 2 _ _
  have hpCont : Continuous (fun y : GKEK.Phase d => y.p) :=
    WithLp.continuous_snd 2 _ _
  have hVopen : IsOpen V :=
    (Metric.isOpen_ball.preimage hqCont).inter (Metric.isOpen_ball.preimage hpCont)
  have hxV : x ∈ V := by
    change x.q ∈ Metric.ball x.q (ρ ^ 3) ∧ x.p ∈ Metric.ball x.p ρ
    exact ⟨Metric.mem_ball_self (pow_pos hρ _), Metric.mem_ball_self hρ⟩
  have hstartPos : cpath.position 0 = -x.q + qb := by
    simpa [x₀, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hcpos₀
  have hstartMom : cpath.momentum 0 = x.p := by
    simpa [x₀, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hcmom₀
  have hendPos : cpath.position L = -z.q + qb := by
    simpa [x₁, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hcpos₁
  have hendMom : cpath.momentum L = z.p := by
    simpa [x₁, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hcmom₁
  have hstartPhase :
      GKEK.Phase.mk (cpath.position 0 - qb) (cpath.momentum 0) =
        GKEK.Phase.mk (-x.q) x.p := by
    apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
    simp only [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.equiv_apply]
    rw [hstartPos, hstartMom]
    congr 1; abel
  have hendPhase :
      GKEK.Phase.mk (cpath.position L - qb) (cpath.momentum L) =
        GKEK.Phase.mk (-z.q) z.p := by
    apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
    simp only [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.equiv_apply]
    rw [hendPos, hendMom]
    congr 1; abel
  have hsmall : ∀ y ∈ V,
      ‖(-y.q) - (-x.q)‖ < ρ ^ 3 ∧ ‖y.p - x.p‖ < ρ := by
    intro y hy
    have hq := hy.1
    have hp := hy.2
    have hq' : dist y.q x.q < ρ ^ 3 := Metric.mem_ball.mp hq
    have hp' : dist y.p x.p < ρ := Metric.mem_ball.mp hp
    have hqEq : (-y.q) - (-x.q) = -(y.q - x.q) := by abel
    rw [hqEq, norm_neg]
    exact ⟨by simpa [dist_eq_norm] using hq', by simpa [dist_eq_norm] using hp'⟩
  have hwindow : ∀ T : ℝ, 0 < T → ∀ y ∈ V,
      GKEK.Internal.Assembly.killedTimeIntegral
          (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T y ≤
        (CH ^ (N + 1) + ell ^ 2 * ∑ j ∈ Finset.Icc 1 (N + 1), CH ^ j) *
          (GKEK.Internal.Assembly.killedTimeIntegral
            (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T z + 1) := by
    intro T hT y hy
    obtain ⟨hchain, hfirst⟩ := hiterateN T hT
    have hsmallY := hsmall y hy
    have hmemCylinder :
        (0, GKEK.Phase.mk (-y.q) y.p) ∈
          GKEK.kineticCylinder ρ hρ (0, GKEK.Phase.mk (-x.q) x.p) := by
      refine ⟨by nlinarith [sq_pos_of_pos hρ], le_rfl, ?_, ?_⟩
      · simpa [GKEK.Phase.q, GKEK.Phase.mk] using hsmallY.1
      · simpa [GKEK.Phase.p, GKEK.Phase.mk] using hsmallY.2
    have hmemCylinder' := hmemCylinder
    rw [← hstartPhase] at hmemCylinder'
    have hpoint := hfirst (0, GKEK.Phase.mk (-y.q) y.p)
      (by simpa [ρ, ell] using hmemCylinder')
    have hClass := GKEK.Internal.Assembly.stationaryHarnackClass U qa qb hU γ ε hγ hε
      lam hlevel B hB w hw
    rcases hClass with ⟨_, hClass⟩
    rcases hClass T hT with ⟨_, _, hnonneg, _, _⟩
    have hnonnegSeed :
        0 ≤ GKEK.Internal.Assembly.killedTimeIntegral
          (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T z := by
      have h := hnonneg (L, GKEK.Phase.mk (cpath.position L - qb) (cpath.momentum L))
      change 0 ≤ GKEK.Internal.Assembly.killedTimeIntegral
        (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T
        (GKEK.Phase.mk (-(GKEK.Phase.mk
          (cpath.position L - qb) (cpath.momentum L)).q)
          (GKEK.Phase.mk (cpath.position L - qb) (cpath.momentum L)).p) at h
      rw [hendPhase, uniformLocalBounds_phaseReflect] at h
      exact h
    have hpoint' :
        GKEK.Internal.Assembly.killedTimeIntegral
            (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T y ≤
          CH ^ (N + 1) * GKEK.Internal.Assembly.killedTimeIntegral
              (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T z +
            ell ^ 2 * ∑ j ∈ Finset.Icc 1 (N + 1), CH ^ j := by
      change GKEK.Internal.Assembly.killedTimeIntegral
          (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T
            (GKEK.Phase.mk (-(GKEK.Phase.mk (-y.q) y.p).q)
              (GKEK.Phase.mk (-y.q) y.p).p) ≤
        CH ^ (N + 1) * GKEK.Internal.Assembly.killedTimeIntegral
            (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T
              (GKEK.Phase.mk (-(GKEK.Phase.mk
                (cpath.position L - qb) (cpath.momentum L)).q)
                (GKEK.Phase.mk (cpath.position L - qb) (cpath.momentum L)).p) +
          (Real.sqrt ((L / (N : ℝ)) / ((19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2))) ^ 2 *
            ∑ j ∈ Finset.Icc 1 (N + 1), CH ^ j at hpoint
      rw [uniformLocalBounds_phaseReflect y, hendPhase,
        uniformLocalBounds_phaseReflect z] at hpoint
      simpa [ell] using hpoint
    have hleft :
        (GKEK.Internal.Assembly.killedTimeIntegral
            (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T y) ≤
        CH ^ (N + 1) *
              GKEK.Internal.Assembly.killedTimeIntegral
                (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T z +
            ell ^ 2 * ∑ j ∈ Finset.Icc 1 (N + 1), CH ^ j := by
      exact hpoint'
    have ha : 0 ≤ CH ^ (N + 1) := by positivity
    have hsum : 0 ≤ ∑ j ∈ Finset.Icc 1 (N + 1), CH ^ j :=
      Finset.sum_nonneg fun j hj => pow_nonneg hCH.le _
    have hb : 0 ≤ ell ^ 2 * ∑ j ∈ Finset.Icc 1 (N + 1), CH ^ j :=
      mul_nonneg (sq_nonneg _) hsum
    have hcoef : 0 ≤ CH ^ (N + 1) + ell ^ 2 * ∑ j ∈ Finset.Icc 1 (N + 1), CH ^ j :=
      add_nonneg ha hb
    calc
      _ ≤ CH ^ (N + 1) *
            GKEK.Internal.Assembly.killedTimeIntegral
              (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T z +
          ell ^ 2 * ∑ j ∈ Finset.Icc 1 (N + 1), CH ^ j := hleft
      _ ≤ (CH ^ (N + 1) + ell ^ 2 * ∑ j ∈ Finset.Icc 1 (N + 1), CH ^ j) *
            (GKEK.Internal.Assembly.killedTimeIntegral
              (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T z + 1) := by
        nlinarith [mul_nonneg ha hnonnegSeed]
  have hlocal : ∃ C : ℝ, 0 < C ∧ ∀ T ≥ 0, ∀ y ∈ V,
      GKEK.Internal.Assembly.killedTimeIntegral
          (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T y ≤
        C * (GKEK.Internal.Assembly.killedTimeIntegral
          (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T z + 1) := by
    refine ⟨CH ^ (N + 1) + ell ^ 2 * ∑ j ∈ Finset.Icc 1 (N + 1), CH ^ j, ?_⟩
    constructor
    · have hsum : 0 ≤ ∑ j ∈ Finset.Icc 1 (N + 1), CH ^ j :=
        Finset.sum_nonneg fun j hj => (pow_nonneg hCH.le _)
      have herror : 0 ≤ ell ^ 2 * ∑ j ∈ Finset.Icc 1 (N + 1), CH ^ j :=
        mul_nonneg (sq_nonneg _) hsum
      exact (add_pos_of_pos_of_nonneg (pow_pos hCH _) herror)
    · intro T hT y hy
      by_cases hT0 : T = 0
      · subst T
        rw [uniformLocalBounds_timeZero, uniformLocalBounds_timeZero]
        have hsum : 0 ≤ ∑ j ∈ Finset.Icc 1 (N + 1), CH ^ j :=
          Finset.sum_nonneg fun j hj => pow_nonneg hCH.le _
        have herror : 0 ≤ ell ^ 2 * ∑ j ∈ Finset.Icc 1 (N + 1), CH ^ j :=
          mul_nonneg (sq_nonneg _) hsum
        have hCpos : 0 < CH ^ (N + 1) + ell ^ 2 *
            ∑ j ∈ Finset.Icc 1 (N + 1), CH ^ j :=
          add_pos_of_pos_of_nonneg (pow_pos hCH _) herror
        simpa only [zero_add, mul_one] using hCpos.le
      · apply hwindow T (lt_of_le_of_ne hT (Ne.symm hT0)) y hy
  rcases hlocal with ⟨C, hC, hb⟩
  exact ⟨V, hxV, hVopen, C, hC, hb⟩

set_option maxHeartbeats 400000 in
-- The finite-cover argument applies the stationary Harnack class at each horizon.
/-- The uniform local bounds step in the proof of Proposition (lem:ek-averaging). -/
theorem uniformLocalBounds {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (A B : Set (GKEK.Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) :
    let wε := GKEK.Internal.Assembly.selectedKilledEvolution w ε
    let uT := fun T => GKEK.Internal.Assembly.killedTimeIntegral wε T
    ∃ ηA ηB : Measure (GKEK.Phase d),
      GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
        (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) ηA ηB ∧
      0 < GKEK.Internal.Assembly.sourceCapacityMass A ηA ∧
      (∫⁻ x in frontier A,
        GKEK.Internal.Assembly.infiniteTimeOccupation wε x ∂ηA ≤ GKEK.gibbsTotalMass U ε) ∧
      ∃ z₀, z₀ ∈ frontier A ∧ z₀ ∉ B ∧
        GKEK.Internal.Assembly.infiniteTimeOccupation wε z₀ < ⊤ ∧
        (∀ x ∉ B, ∃ V, x ∈ V ∧ IsOpen V ∧ ∃ C, 0 < C ∧
          ∀ T ≥ 0, ∀ y ∈ V, uT T y ≤ C * (uT T z₀ + 1)) ∧
        ∀ K, IsCompact K → K ⊆ Bᶜ → ∃ C, 0 < C ∧
          ∀ T ≥ 0, ∀ x ∈ K, uT T x ≤ C := by
  classical
  dsimp only
  obtain ⟨ηA, ηB, hsource, hmass, hboundary, hseed⟩ :=
    GKEK.Internal.Assembly.finiteBoundarySeed U qa qb hU γ ε hγ hε lam hlevel
      A B hA hB w hw
  obtain ⟨z₀, hzfront, hznotB, hzfinite⟩ := hseed
  refine ⟨ηA, ηB, hsource, hmass, hboundary,
    z₀, hzfront, hznotB, hzfinite, ?_, ?_⟩
  · intro x hx
    exact uniformLocalBounds_point U qa qb hU γ ε hγ hε lam hlevel B hB w hw
      x z₀ hx hznotB
  · intro K hK hKB
    let occ : GKEK.Phase d → ℝ≥0∞ :=
      GKEK.Internal.Assembly.infiniteTimeOccupation
        (GKEK.Internal.Assembly.selectedKilledEvolution w ε)
    have hlocal : ∀ x : K, ∃ V : Set (GKEK.Phase d), ∃ C : ℝ,
        IsOpen V ∧ x.1 ∈ V ∧ 0 < C ∧
        ∀ T ≥ 0, ∀ y ∈ V,
          GKEK.Internal.Assembly.killedTimeIntegral
              (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T y ≤
            C * (GKEK.Internal.Assembly.killedTimeIntegral
              (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T z₀ + 1) := by
      intro x
      have hxB : x.1 ∉ B := hKB x.2
      rcases uniformLocalBounds_point U qa qb hU γ ε hγ hε lam hlevel B hB w hw
          x.1 z₀ hxB hznotB with ⟨V, hxV, hV, C, hC, hb⟩
      exact ⟨V, C, hV, hxV, hC, hb⟩
    choose V C hVopen hxV hC hbound using hlocal
    obtain ⟨S, hS⟩ := hK.elim_finite_subcover V hVopen (by
      intro x hx
      exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
    let Csum : ℝ := 1 + ∑ i ∈ S, C i
    have hCsum : 0 < Csum := by
      dsimp [Csum]
      have hterms : 0 ≤ ∑ i ∈ S, C i := Finset.sum_nonneg fun i hi => (hC i).le
      linarith
    have hoccReal : 0 ≤ (occ z₀).toReal := ENNReal.toReal_nonneg
    have hseedFacts : ∀ T ≥ 0,
        0 ≤ GKEK.Internal.Assembly.killedTimeIntegral
            (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T z₀ ∧
        GKEK.Internal.Assembly.killedTimeIntegral
            (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T z₀ ≤
          (occ z₀).toReal := by
      intro T hT
      by_cases hT0 : T = 0
      · subst T
        have hzero := uniformLocalBounds_timeZero
          (GKEK.Internal.Assembly.selectedKilledEvolution w ε) z₀
        constructor
        · rw [hzero]
        · rw [hzero]
          exact hoccReal
      · have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
        have hClass := GKEK.Internal.Assembly.stationaryHarnackClass U qa qb hU γ ε
          hγ hε lam hlevel B hB w hw
        rcases hClass with ⟨_, hClass⟩
        rcases hClass T hTpos with ⟨_, _, hnonneg, _, _⟩
        have huNonneg : 0 ≤ GKEK.Internal.Assembly.killedTimeIntegral
            (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T z₀ := by
          have h := hnonneg (0, GKEK.Phase.mk (-z₀.q) z₀.p)
          change 0 ≤ GKEK.Internal.Assembly.killedTimeIntegral
            (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T
            (GKEK.Phase.mk (-(GKEK.Phase.mk (-z₀.q) z₀.p).q)
              (GKEK.Phase.mk (-z₀.q) z₀.p).p) at h
          rw [uniformLocalBounds_phaseReflect] at h
          exact h
        have hle : ENNReal.ofReal
            (GKEK.Internal.Assembly.killedTimeIntegral
              (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T z₀) ≤ occ z₀ := by
          change ENNReal.ofReal
              (GKEK.Internal.Assembly.killedTimeIntegral
                (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T z₀) ≤
            ⨆ s : ℝ≥0, ENNReal.ofReal
              (GKEK.Internal.Assembly.killedTimeIntegral
                (GKEK.Internal.Assembly.selectedKilledEvolution w ε) (s : ℝ) z₀)
          exact le_iSup_of_le (⟨T, hT⟩ : ℝ≥0) (by rfl)
        have hle' := ENNReal.toReal_mono (ne_of_lt hzfinite) hle
        exact ⟨huNonneg, by simpa [ENNReal.toReal_ofReal huNonneg] using hle'⟩
    refine ⟨Csum * ((occ z₀).toReal + 1), mul_pos hCsum (by linarith), ?_⟩
    intro T hT x hx
    rcases Set.mem_iUnion₂.mp (hS hx) with ⟨i, hiS, hxi⟩
    have hlocalBound := hbound i T hT x hxi
    have hCiSum : C i ≤ ∑ j ∈ S, C j :=
      Finset.single_le_sum (f := fun j => C j) (fun j hj => (hC j).le) hiS
    have hCi : C i ≤ Csum := by
      dsimp [Csum]
      linarith
    have hseed := hseedFacts T hT
    have hfactor :
        C i * (GKEK.Internal.Assembly.killedTimeIntegral
          (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T z₀ + 1) ≤
          Csum * ((occ z₀).toReal + 1) := by
      apply mul_le_mul hCi
      · linarith [hseed.2]
      · linarith [hseed.1]
      · exact hCsum.le
    exact hlocalBound.trans hfactor

end GKEK.Internal.Assembly

end
