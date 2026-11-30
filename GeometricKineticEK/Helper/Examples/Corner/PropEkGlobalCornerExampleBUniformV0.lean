/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.cornerU
public import GeometricKineticEK.Frozen.Defs.ham
public import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleMinimumExpansion
public import GeometricKineticEK.Helper.Wells.Defs

/-!
# Uniform fixed neighborhood for the global corner example
-/

@[expose] public noncomputable section

open Set Topology

namespace GKEK.Internal.Examples.Corner

private abbrev cornerV0Qa : GKEK.Pos 1 := EuclideanSpace.single 0 (-1)
private abbrev cornerV0Qb : GKEK.Pos 1 := EuclideanSpace.single 0 1
private abbrev cornerV0Xa : GKEK.Phase 1 := GKEK.Phase.mk cornerV0Qa 0
private abbrev cornerV0Xb : GKEK.Phase 1 := GKEK.Phase.mk cornerV0Qb 0

private lemma cornerV0_q_continuous :
    Continuous (fun x : GKEK.Phase 1 => x.q 0) := by
  change Continuous (fun x : WithLp 2 (GKEK.Pos 1 × GKEK.Pos 1) => (WithLp.fst x) 0)
  exact (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp
    (WithLp.continuous_fst 2 (GKEK.Pos 1) (GKEK.Pos 1))

private lemma cornerV0_p_continuous :
    Continuous (fun x : GKEK.Phase 1 => x.p 0) := by
  change Continuous (fun x : WithLp 2 (GKEK.Pos 1 × GKEK.Pos 1) => (WithLp.snd x) 0)
  exact (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp
    (WithLp.continuous_snd 2 (GKEK.Pos 1) (GKEK.Pos 1))

private lemma cornerV0_ham_continuous :
    Continuous (GKEK.ham GKEK.cornerU : GKEK.Phase 1 → ℝ) := by
  change Continuous (fun x : GKEK.Phase 1 =>
    GKEK.cornerU x.q + ‖x.p‖ ^ 2 / 2)
  have hU : Continuous (GKEK.cornerU : GKEK.Pos 1 → ℝ) := by
    change Continuous (fun q : GKEK.Pos 1 => |1 - WithLp.ofLp q 0 ^ 4|)
    fun_prop
  fun_prop [GKEK.Phase.q, GKEK.Phase.p]

private lemma cornerV0_phase_dist_sq (x y : GKEK.Phase 1) :
    dist x y ^ 2 = (x.q 0 - y.q 0) ^ 2 + (x.p 0 - y.p 0) ^ 2 := by
  rw [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp [GKEK.Phase.q, GKEK.Phase.p]

private lemma cornerV0_q_abs_le_dist (x y : GKEK.Phase 1) :
    |x.q 0 - y.q 0| ≤ dist x y := by
  have hsq := cornerV0_phase_dist_sq x y
  have hq : (x.q 0 - y.q 0) ^ 2 ≤ dist x y ^ 2 := by
    rw [hsq]
    nlinarith only [sq_nonneg (x.p 0 - y.p 0)]
  exact (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp (by simpa only [sq_abs] using hq)

private lemma cornerV0_p_abs_le_dist (x y : GKEK.Phase 1) :
    |x.p 0 - y.p 0| ≤ dist x y := by
  have hsq := cornerV0_phase_dist_sq x y
  have hp : (x.p 0 - y.p 0) ^ 2 ≤ dist x y ^ 2 := by
    rw [hsq]
    nlinarith only [sq_nonneg (x.q 0 - y.q 0)]
  exact (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp (by simpa only [sq_abs] using hp)

private lemma cornerV0_dist_le_coords (x : GKEK.Phase 1) {rq rp : ℝ}
    (hrq : 0 ≤ rq) (hrp : 0 ≤ rp)
    (hq : |x.q 0 - cornerV0Xa.q 0| ≤ rq)
    (hp : |x.p 0 - cornerV0Xa.p 0| ≤ rp) :
    dist x cornerV0Xa ≤ rq + rp := by
  have hqSq : (x.q 0 - cornerV0Xa.q 0) ^ 2 ≤ rq ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hrq).2 hq
  have hpSq : (x.p 0 - cornerV0Xa.p 0) ^ 2 ≤ rp ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hrp).2 hp
  have hsum : dist x cornerV0Xa ^ 2 ≤ (rq + rp) ^ 2 := by
    rw [cornerV0_phase_dist_sq]
    nlinarith only [hqSq, hpSq, hrq, hrp]
  exact (sq_le_sq₀ dist_nonneg (add_nonneg hrq hrp)).mp hsum

private lemma cornerV0_q_dist_le_phase_dist (x : GKEK.Phase 1) :
    dist x.q cornerV0Qa ≤ dist x cornerV0Xa := by
  have hqdist : dist x.q cornerV0Qa = |x.q 0 + 1| := by
    rw [dist_eq_norm]
    rw [show x.q - cornerV0Qa = EuclideanSpace.single 0 (x.q 0 + 1) by
      ext i
      fin_cases i
      simp [cornerV0Qa]]
    simp
  rw [hqdist]
  have hcoord : |x.q 0 + 1| = |x.q 0 - cornerV0Xa.q 0| := by
    congr 1
    simp [cornerV0Xa, GKEK.Phase.q, GKEK.Phase.mk, cornerV0Qa]
  rw [hcoord]
  exact cornerV0_q_abs_le_dist x cornerV0Xa

private lemma cornerV0_qa_energy :
    GKEK.ham GKEK.cornerU cornerV0Xa = 0 := by
  norm_num [GKEK.ham, GKEK.cornerU, cornerV0Xa, cornerV0Qa,
    GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]

private lemma cornerV0_eq_of_components (x : GKEK.Phase 1)
    (hq : x.q = cornerV0Qa) (hp : x.p = 0) : x = cornerV0Xa := by
  apply WithLp.ofLp_injective
  change (x.q, x.p) = (cornerV0Qa, (0 : GKEK.Pos 1))
  exact Prod.ext hq hp

private lemma cornerV0_sphere_nonempty (ρ : ℝ) (hρ : 0 < ρ) :
    (Metric.sphere cornerV0Xa ρ).Nonempty := by
  refine ⟨GKEK.Phase.mk (cornerV0Qa + EuclideanSpace.single 0 ρ) 0, ?_⟩
  rw [Metric.mem_sphere]
  apply (sq_eq_sq₀ dist_nonneg hρ.le).mp
  rw [cornerV0_phase_dist_sq]
  simp [cornerV0Xa, cornerV0Qa, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]

private lemma cornerV0_phaseProductCube_isOpen (rq rp : ℝ) :
    IsOpen (GKEK.Internal.Wells.phaseProductCube cornerV0Xa rq rp) := by
  have hset : GKEK.Internal.Wells.phaseProductCube cornerV0Xa rq rp =
      {x | |x.q 0 - cornerV0Xa.q 0| < rq ∧ |x.p 0 - cornerV0Xa.p 0| < rp} := by
    ext x
    rw [GKEK.Internal.Wells.mem_phaseProductCube]
    constructor
    · rintro ⟨hq, hp⟩
      exact ⟨hq 0, hp 0⟩
    · rintro ⟨hq, hp⟩
      constructor <;> intro i <;> fin_cases i <;> assumption
  rw [hset]
  have hq : Continuous (fun x : GKEK.Phase 1 => x.q 0 - cornerV0Xa.q 0) :=
    cornerV0_q_continuous.sub continuous_const
  have hp : Continuous (fun x : GKEK.Phase 1 => x.p 0 - cornerV0Xa.p 0) :=
    cornerV0_p_continuous.sub continuous_const
  exact (isOpen_lt (continuous_abs.comp hq) continuous_const).inter
    (isOpen_lt (continuous_abs.comp hp) continuous_const)

/-- Proves the b uniform V₀ step in the proof of Proposition (prop:ek-global-corner-example). -/
theorem bUniformV0 :
    let qa : GKEK.Pos 1 := EuclideanSpace.single 0 (-1)
    let qb : GKEK.Pos 1 := EuclideanSpace.single 0 1
    let xa : GKEK.Phase 1 := GKEK.Phase.mk qa 0
    let xb : GKEK.Phase 1 := GKEK.Phase.mk qb 0
    ∃ W : Set (GKEK.Phase 1), IsClosed W ∧ xb ∈ interior W ∧ xa ∉ W ∧
      ∃ ρ b₁ b₂ b₃ r_q r_p : ℝ,
      ∃ Q₀ V₀ : Set (GKEK.Phase 1),
      ∃ Δ₀ : ℝ,
        0 < ρ ∧ Disjoint (Metric.closedBall xa ρ) W ∧
        (∀ x ∈ Metric.closedBall xa ρ,
          GKEK.ham GKEK.cornerU xa ≤ GKEK.ham GKEK.cornerU x ∧
            (GKEK.ham GKEK.cornerU x = GKEK.ham GKEK.cornerU xa → x = xa)) ∧
        GKEK.ham GKEK.cornerU xa = 0 ∧ GKEK.ham GKEK.cornerU xa < b₁ ∧
        b₁ < b₂ ∧ b₂ < b₃ ∧
        b₃ < sInf (GKEK.ham GKEK.cornerU '' Metric.sphere xa ρ) ∧
        0 < r_q ∧ 0 < r_p ∧ Q₀ = GKEK.Internal.Wells.phaseProductCube xa r_q r_p ∧
        IsOpen Q₀ ∧ IsOpen V₀ ∧ xa ∈ V₀ ∧ closure V₀ ⊆ Q₀ ∧
        closure Q₀ ⊆ Metric.ball xa ρ ∧
        closure Q₀ ⊆ {x | GKEK.ham GKEK.cornerU x < b₁} ∧
        Δ₀ = b₁ - sSup (GKEK.ham GKEK.cornerU '' Q₀) ∧
        0 < Δ₀ ∧ Disjoint (closure V₀) W := by
  dsimp only
  let W : Set (GKEK.Phase 1) := Metric.closedBall cornerV0Xb (1 / 4)
  obtain ⟨ρmin, hρmin, hstrict⟩ := (show
      (∃ ρ : ℝ, 0 < ρ ∧ ∀ q : GKEK.Pos 1, dist q cornerV0Qa < ρ →
        q ≠ cornerV0Qa → GKEK.cornerU cornerV0Qa < GKEK.cornerU q) from by
      rcases minimumExpansion with ⟨_, _, hmin, _⟩
      simpa [cornerV0Qa] using hmin)
  let ρ : ℝ := min (ρmin / 2) (1 / 4)
  have hρpos : 0 < ρ := by
    dsimp [ρ]
    positivity
  have hρltmin : ρ < ρmin := by
    dsimp [ρ]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hρlequarter : ρ ≤ 1 / 4 := by
    dsimp [ρ]
    exact min_le_right _ _
  have hH0 : GKEK.ham GKEK.cornerU cornerV0Xa = 0 := cornerV0_qa_energy
  have hcenterMin : ∀ x ∈ Metric.closedBall cornerV0Xa ρ,
      GKEK.ham GKEK.cornerU cornerV0Xa ≤ GKEK.ham GKEK.cornerU x ∧
        (GKEK.ham GKEK.cornerU x = GKEK.ham GKEK.cornerU cornerV0Xa →
          x = cornerV0Xa) := by
    intro x hx
    have hdist : dist x cornerV0Xa ≤ ρ := Metric.mem_closedBall.mp hx
    have hqdist : dist x.q cornerV0Qa < ρmin :=
      lt_of_le_of_lt (cornerV0_q_dist_le_phase_dist x |>.trans hdist) hρltmin
    have hUle : GKEK.cornerU cornerV0Qa ≤ GKEK.cornerU x.q := by
      by_cases hq : x.q = cornerV0Qa
      · simp [hq]
      · exact le_of_lt (hstrict x.q hqdist hq)
    have hkin : 0 ≤ ‖x.p‖ ^ 2 / 2 := by positivity
    constructor
    · change GKEK.cornerU cornerV0Qa + ‖(0 : GKEK.Pos 1)‖ ^ 2 / 2 ≤
        GKEK.cornerU x.q + ‖x.p‖ ^ 2 / 2
      have hkin' : ‖(0 : GKEK.Pos 1)‖ ^ 2 / 2 ≤ ‖x.p‖ ^ 2 / 2 := by
        simpa using hkin
      exact add_le_add hUle hkin'
    · intro heq
      by_cases hq : x.q = cornerV0Qa
      · have hpzero : x.p = 0 := by
          have heq' : GKEK.cornerU x.q + ‖x.p‖ ^ 2 / 2 =
              GKEK.cornerU cornerV0Qa + ‖(0 : GKEK.Pos 1)‖ ^ 2 / 2 := by
            simpa [GKEK.ham, GKEK.Phase.q, GKEK.Phase.p, cornerV0Xa,
              GKEK.Phase.mk] using heq
          rw [hq] at heq'
          have heq'' : ‖x.p‖ ^ 2 / 2 = 0 := by simpa using heq'
          have hnorm : ‖x.p‖ ^ 2 = 0 := by nlinarith only [heq'']
          exact norm_eq_zero.mp (by nlinarith only [hnorm, norm_nonneg x.p])
        exact cornerV0_eq_of_components x hq hpzero
      · have hpot := hstrict x.q hqdist hq
        have heq' : GKEK.cornerU x.q + ‖x.p‖ ^ 2 / 2 =
            GKEK.cornerU cornerV0Qa + ‖(0 : GKEK.Pos 1)‖ ^ 2 / 2 := by
          simpa [GKEK.ham, GKEK.Phase.q, GKEK.Phase.p, cornerV0Xa,
            GKEK.Phase.mk] using heq
        have heq'' : GKEK.cornerU x.q + ‖x.p‖ ^ 2 / 2 =
            GKEK.cornerU cornerV0Qa := by simpa using heq'
        have hlt : GKEK.cornerU cornerV0Qa <
            GKEK.cornerU x.q + ‖x.p‖ ^ 2 / 2 :=
          lt_of_lt_of_le hpot (le_add_of_nonneg_right (by positivity))
        exact False.elim ((ne_of_lt hlt) heq''.symm)
  have hdisjoint : Disjoint (Metric.closedBall cornerV0Xa ρ) W := by
    rw [Set.disjoint_left]
    intro x hx hxW
    have h1 : dist x cornerV0Xa ≤ ρ := Metric.mem_closedBall.mp hx
    have h2 : dist x cornerV0Xb ≤ 1 / 4 := Metric.mem_closedBall.mp hxW
    have hcenters : dist cornerV0Xa cornerV0Xb = 2 := by
      have hsq : dist cornerV0Xa cornerV0Xb ^ 2 = 4 := by
        rw [cornerV0_phase_dist_sq]
        norm_num [cornerV0Xa, cornerV0Xb, cornerV0Qa, cornerV0Qb,
          GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
      have hd : 0 ≤ dist cornerV0Xa cornerV0Xb := dist_nonneg
      nlinarith only [hsq, hd]
    have htri := dist_triangle cornerV0Xa x cornerV0Xb
    rw [hcenters] at htri
    have h1' : dist cornerV0Xa x ≤ ρ := by simpa only [dist_comm] using h1
    linarith
  have hxa_notW : cornerV0Xa ∉ W := by
    intro hx
    have hdist : dist cornerV0Xa cornerV0Xb ≤ 1 / 4 := Metric.mem_closedBall.mp hx
    have hcenters : dist cornerV0Xa cornerV0Xb = 2 := by
      have hsq : dist cornerV0Xa cornerV0Xb ^ 2 = 4 := by
        rw [cornerV0_phase_dist_sq]
        norm_num [cornerV0Xa, cornerV0Xb, cornerV0Qa, cornerV0Qb,
          GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
      have hd : 0 ≤ dist cornerV0Xa cornerV0Xb := dist_nonneg
      nlinarith only [hsq, hd]
    linarith
  have hWclosed : IsClosed W := Metric.isClosed_closedBall
  have hxb_interior : cornerV0Xb ∈ interior W := by
    have hxbBall : cornerV0Xb ∈ Metric.ball cornerV0Xb (1 / 4) := by
      simp [Metric.mem_ball]
    change cornerV0Xb ∈ interior (Metric.closedBall cornerV0Xb (1 / 4))
    exact Metric.ball_subset_interior_closedBall hxbBall
  have hhamcont := cornerV0_ham_continuous
  have hSpherePositive : ∀ x ∈ Metric.sphere cornerV0Xa ρ,
      0 < GKEK.ham GKEK.cornerU x := by
    intro x hx
    have hxball : x ∈ Metric.closedBall cornerV0Xa ρ := Metric.sphere_subset_closedBall hx
    have hle := (hcenterMin x hxball).1
    have hneq : x ≠ cornerV0Xa := by
      intro heq
      have hdist : dist x cornerV0Xa = ρ := Metric.mem_sphere.mp hx
      subst x
      simp at hdist
      linarith
    have hlt : GKEK.ham GKEK.cornerU cornerV0Xa < GKEK.ham GKEK.cornerU x := by
      by_contra hnot
      have hback : GKEK.ham GKEK.cornerU x ≤ GKEK.ham GKEK.cornerU cornerV0Xa :=
        le_of_not_gt hnot
      have heq : GKEK.ham GKEK.cornerU x = GKEK.ham GKEK.cornerU cornerV0Xa :=
        le_antisymm hback hle
      exact hneq ((hcenterMin x hxball).2 heq)
    rw [hH0] at hlt
    exact hlt
  obtain ⟨m, hmpos, hmLower⟩ :=
    (isCompact_sphere cornerV0Xa ρ).exists_forall_le' hhamcont.continuousOn hSpherePositive
  have hSphereNonempty := cornerV0_sphere_nonempty ρ hρpos
  have hm_sInf : m ≤ sInf
      (GKEK.ham GKEK.cornerU '' Metric.sphere cornerV0Xa ρ) := by
    apply le_csInf (hSphereNonempty.image (GKEK.ham GKEK.cornerU))
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact hmLower x hx
  let b₁ : ℝ := m / 4
  let b₂ : ℝ := m / 2
  let b₃ : ℝ := 3 * m / 4
  have hb₁pos : 0 < b₁ := by dsimp [b₁]; positivity
  have hblevels : b₁ < b₂ ∧ b₂ < b₃ ∧ b₃ <
      sInf (GKEK.ham GKEK.cornerU '' Metric.sphere cornerV0Xa ρ) := by
    constructor
    · dsimp [b₁, b₂]
      linarith
    constructor
    · dsimp [b₂, b₃]
      linarith
    · dsimp [b₃]
      linarith
  have hsmallEnergyNeighborhood :
      {x : GKEK.Phase 1 | GKEK.ham GKEK.cornerU x < b₁ / 2} ∈ 𝓝 cornerV0Xa := by
    have hxaSmall : GKEK.ham GKEK.cornerU cornerV0Xa < b₁ / 2 := by
      rw [hH0]
      linarith
    exact (isOpen_lt hhamcont continuous_const).mem_nhds hxaSmall
  obtain ⟨η, hηpos, hηball⟩ := Metric.mem_nhds_iff.mp hsmallEnergyNeighborhood
  let t : ℝ := min (ρ / 4) (η / 4)
  have htpos : 0 < t := by dsimp [t]; positivity
  have htleρ : t ≤ ρ / 4 := min_le_left _ _
  have htleη : t ≤ η / 4 := min_le_right _ _
  have h2tρ : 2 * t < ρ := by linarith
  have h2tη : 2 * t < η := by linarith
  let Q₀ : Set (GKEK.Phase 1) := GKEK.Internal.Wells.phaseProductCube cornerV0Xa t t
  let V₀ : Set (GKEK.Phase 1) := Metric.ball cornerV0Xa (t / 2)
  let Δ₀ : ℝ := b₁ - sSup (GKEK.ham GKEK.cornerU '' Q₀)
  have hQ0open : IsOpen Q₀ := by
    dsimp [Q₀]
    exact cornerV0_phaseProductCube_isOpen t t
  have hV0open : IsOpen V₀ := Metric.isOpen_ball
  have hxaV0 : cornerV0Xa ∈ V₀ := by
    change dist cornerV0Xa cornerV0Xa < t / 2
    simpa [dist_self] using half_pos htpos
  have hQ0coord (x : GKEK.Phase 1) (hx : x ∈ Q₀) :
      |x.q 0 - cornerV0Xa.q 0| < t ∧ |x.p 0 - cornerV0Xa.p 0| < t := by
    change x ∈ GKEK.Internal.Wells.phaseProductCube cornerV0Xa t t at hx
    rw [GKEK.Internal.Wells.mem_phaseProductCube] at hx
    exact ⟨hx.1 0, hx.2 0⟩
  let Cbox : Set (GKEK.Phase 1) :=
    {x | |x.q 0 - cornerV0Xa.q 0| ≤ t ∧ |x.p 0 - cornerV0Xa.p 0| ≤ t}
  have hCboxClosed : IsClosed Cbox := by
    dsimp [Cbox]
    exact (isClosed_le (continuous_abs.comp
      (cornerV0_q_continuous.sub continuous_const)) continuous_const).inter
      (isClosed_le (continuous_abs.comp
        (cornerV0_p_continuous.sub continuous_const)) continuous_const)
  have hQ0subsetCbox : Q₀ ⊆ Cbox := by
    intro x hx
    rcases hQ0coord x hx with ⟨hq, hp⟩
    exact ⟨le_of_lt hq, le_of_lt hp⟩
  have hclosureQ0box : closure Q₀ ⊆ Cbox := closure_minimal hQ0subsetCbox hCboxClosed
  have hclosureQ0dist (x : GKEK.Phase 1) (hx : x ∈ closure Q₀) :
      dist x cornerV0Xa ≤ 2 * t := by
    have hxbox := hclosureQ0box hx
    have ht0 : 0 ≤ t := le_of_lt htpos
    have hdist := cornerV0_dist_le_coords x ht0 ht0 hxbox.1 hxbox.2
    linarith
  have hclosureQ0ballρ : closure Q₀ ⊆ Metric.ball cornerV0Xa ρ := by
    intro x hx
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (hclosureQ0dist x hx) h2tρ)
  have hclosureQ0ballη : closure Q₀ ⊆ Metric.ball cornerV0Xa η := by
    intro x hx
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (hclosureQ0dist x hx) h2tη)
  have hclosureQ0energy : closure Q₀ ⊆
      {x | GKEK.ham GKEK.cornerU x < b₁ / 2} := by
    intro x hx
    exact hηball (hclosureQ0ballη hx)
  have hclosureQ0low : closure Q₀ ⊆
      {x | GKEK.ham GKEK.cornerU x < b₁} := by
    intro x hx
    have h : GKEK.ham GKEK.cornerU x < b₁ / 2 := hclosureQ0energy hx
    change GKEK.ham GKEK.cornerU x < b₁
    linarith [hb₁pos]
  have hQ0low : Q₀ ⊆ {x | GKEK.ham GKEK.cornerU x < b₁} :=
    subset_trans subset_closure hclosureQ0low
  have hQ0nonempty : Q₀.Nonempty := by
    refine ⟨cornerV0Xa, ?_⟩
    change cornerV0Xa ∈ GKEK.Internal.Wells.phaseProductCube cornerV0Xa t t
    rw [GKEK.Internal.Wells.mem_phaseProductCube]
    constructor <;> intro i <;> simpa [cornerV0Xa] using htpos
  have hsSupQ0 : sSup (GKEK.ham GKEK.cornerU '' Q₀) ≤ b₁ / 2 := by
    apply csSup_le (hQ0nonempty.image _)
    rintro y ⟨x, hx, rfl⟩
    have hx' : x ∈ closure Q₀ := subset_closure hx
    exact le_of_lt (hclosureQ0energy hx')
  have hΔpos : 0 < Δ₀ := by
    dsimp [Δ₀]
    linarith [hb₁pos, hsSupQ0]
  have hV0closureQ0 : closure V₀ ⊆ Q₀ := by
    have hclosureVball : closure V₀ ⊆ Metric.closedBall cornerV0Xa (t / 2) :=
      closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
    intro x hx
    have hxball := Metric.mem_closedBall.mp (hclosureVball hx)
    have hq : |x.q 0 - cornerV0Xa.q 0| ≤ t / 2 :=
      (cornerV0_q_abs_le_dist x cornerV0Xa).trans hxball
    have hp : |x.p 0 - cornerV0Xa.p 0| ≤ t / 2 :=
      (cornerV0_p_abs_le_dist x cornerV0Xa).trans hxball
    change x ∈ GKEK.Internal.Wells.phaseProductCube cornerV0Xa t t
    rw [GKEK.Internal.Wells.mem_phaseProductCube]
    constructor
    · intro i
      fin_cases i
      change |x.q 0 - cornerV0Xa.q 0| < t
      exact lt_of_le_of_lt hq (by linarith)
    · intro i
      fin_cases i
      change |x.p 0 - cornerV0Xa.p 0| < t
      exact lt_of_le_of_lt hp (by linarith)
  have hclosureV0ballρ : closure V₀ ⊆ Metric.ball cornerV0Xa ρ := by
    intro x hx
    have hdist := Metric.mem_closedBall.mp
      (show x ∈ Metric.closedBall cornerV0Xa (t / 2) from
        closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall hx)
    have hbound : t / 2 < ρ := by linarith
    exact Metric.mem_ball.mpr (lt_of_le_of_lt hdist hbound)
  have hclosureV0disjoint : Disjoint (closure V₀) W := by
    apply hdisjoint.mono_left
    exact hclosureV0ballρ.trans Metric.ball_subset_closedBall
  refine ⟨W, hWclosed, hxb_interior, hxa_notW,
    ρ, b₁, b₂, b₃, t, t, Q₀, V₀, Δ₀,
    hρpos, hdisjoint, hcenterMin, hH0, ?_, hblevels.1, hblevels.2.1, hblevels.2.2,
    htpos, htpos, rfl, hQ0open, hV0open, hxaV0, hV0closureQ0,
    hclosureQ0ballρ, hclosureQ0low, rfl, hΔpos, hclosureV0disjoint⟩
  rw [hH0]
  exact hb₁pos

end GKEK.Internal.Examples.Corner
