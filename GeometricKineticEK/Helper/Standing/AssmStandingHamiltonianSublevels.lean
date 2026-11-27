/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.ham
public import GeometricKineticEK.Frozen.Defs.Phase_mk
public import GeometricKineticEK.Helper.Standing.AssmStandingStrictMinima

/-!
# Compact Hamiltonian sublevels and strict phase-space minima
-/

@[expose] public noncomputable section

open Filter Topology Set

namespace GKEK.Internal.Standing

private theorem continuousPhasePosition {d : ℕ} :
    Continuous (GKEK.Phase.q (d := d)) := by
  change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.fst x)
  exact WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)

private theorem continuousPhaseMomentum {d : ℕ} :
    Continuous (GKEK.Phase.p (d := d)) := by
  change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.snd x)
  exact WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)

private theorem phaseHamLocalMinIff {d : ℕ} (U : GKEK.Pos d → ℝ)
    (x : GKEK.Phase d) :
    IsLocalMin (GKEK.ham U) x ↔ IsLocalMin U x.q ∧ x.p = 0 := by
  constructor
  · intro hx
    have hmkq : Continuous (fun q : GKEK.Pos d => GKEK.Phase.mk q x.p) :=
      (WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp (by fun_prop)
    have hqcomp : IsLocalMin
        (GKEK.ham U ∘ (fun q : GKEK.Pos d => GKEK.Phase.mk q x.p)) x.q :=
      hx.comp_continuous hmkq.continuousAt
    change IsLocalMin (fun q : GKEK.Pos d => GKEK.ham U (GKEK.Phase.mk q x.p)) x.q at hqcomp
    have hq : IsLocalMin U x.q := by
      change ∀ᶠ q in 𝓝 x.q,
        GKEK.ham U (GKEK.Phase.mk x.q x.p) ≤ GKEK.ham U (GKEK.Phase.mk q x.p) at hqcomp
      change ∀ᶠ q in 𝓝 x.q, U x.q ≤ U q
      filter_upwards [hqcomp] with q hqcomp
      simp only [GKEK.ham, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
        WithLp.ofLp_toLp] at hqcomp ⊢
      exact (add_le_add_iff_right _).mp hqcomp
    have hmkp : Continuous (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) :=
      (WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp (by fun_prop)
    have hpcomp : IsLocalMin
        (GKEK.ham U ∘ (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p)) x.p :=
      hx.comp_continuous hmkp.continuousAt
    change IsLocalMin (fun p : GKEK.Pos d => GKEK.ham U (GKEK.Phase.mk x.q p)) x.p at hpcomp
    have hpNorm : IsLocalMin (fun p : GKEK.Pos d => ‖p‖ ^ 2) x.p := by
      change ∀ᶠ p in 𝓝 x.p, ‖x.p‖ ^ 2 ≤ ‖p‖ ^ 2
      change ∀ᶠ p in 𝓝 x.p,
        GKEK.ham U (GKEK.Phase.mk x.q x.p) ≤ GKEK.ham U (GKEK.Phase.mk x.q p) at hpcomp
      filter_upwards [hpcomp] with p hpcomp
      simp only [GKEK.ham, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
        WithLp.ofLp_toLp] at hpcomp ⊢
      have hcancel : ‖x.p‖ ^ 2 / 2 ≤ ‖p‖ ^ 2 / 2 :=
        (add_le_add_iff_left (U x.q)).mp hpcomp
      nlinarith [hcancel]
    have hderiv := hpNorm.fderiv_eq_zero
    have hinner : (2 : ℝ) * inner ℝ x.p x.p = 0 := by
      have h := congrArg (fun L : GKEK.Pos d →L[ℝ] ℝ => L x.p) hderiv
      simpa [fderiv_norm_sq_apply, innerSL_apply_apply] using h
    have hnorm : ‖x.p‖ = 0 := by
      have hsq : ‖x.p‖ ^ 2 = 0 := by
        nlinarith [real_inner_self_eq_norm_sq x.p]
      nlinarith [sq_nonneg ‖x.p‖]
    exact ⟨hq, norm_eq_zero.mp hnorm⟩
  · rintro ⟨hq, hp⟩
    have hx : x = GKEK.Phase.mk x.q 0 := by
      apply (WithLp.ext_iff 2).mpr
      exact Prod.ext rfl hp
    rw [hx]
    have hqcomp : IsLocalMin (U ∘ GKEK.Phase.q) (GKEK.Phase.mk x.q 0) := by
      apply IsLocalMin.comp_continuous (b := GKEK.Phase.mk x.q 0) hq
      exact Continuous.continuousAt continuousPhasePosition
    change IsLocalMin (fun y : GKEK.Phase d => U y.q) (GKEK.Phase.mk x.q 0) at hqcomp
    have hpcomp : IsLocalMin (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2)
        (GKEK.Phase.mk x.q 0) := by
      change ∀ᶠ y in 𝓝 (GKEK.Phase.mk x.q 0),
        ‖(GKEK.Phase.mk x.q 0).p‖ ^ 2 / 2 ≤ ‖y.p‖ ^ 2 / 2
      have hzero : ‖(GKEK.Phase.mk x.q 0).p‖ ^ 2 / 2 = 0 := by
        simp [GKEK.Phase.p, GKEK.Phase.mk]
      rw [hzero]
      filter_upwards [] with y
      positivity
    change IsLocalMin (fun y : GKEK.Phase d => U y.q + ‖y.p‖ ^ 2 / 2)
      (GKEK.Phase.mk x.q 0)
    exact hqcomp.add hpcomp

private theorem strictPhaseMinimum {d : ℕ} (U : GKEK.Pos d → ℝ)
    (q : GKEK.Pos d) (hq : ∃ s ∈ nhds q, ∀ y ∈ s, y ≠ q → U q < U y) :
    ∃ s ∈ nhds (GKEK.Phase.mk q 0),
      ∀ y ∈ s, y ≠ GKEK.Phase.mk q 0 →
        GKEK.ham U (GKEK.Phase.mk q 0) < GKEK.ham U y := by
  obtain ⟨s, hs, hstrict⟩ := hq
  have hleft : GKEK.ham U (GKEK.Phase.mk q 0) = U q := by
    simp [GKEK.ham, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
  refine ⟨GKEK.Phase.q ⁻¹' s, ?_, ?_⟩
  · have hcont : ContinuousAt GKEK.Phase.q (GKEK.Phase.mk q 0) := by
      exact Continuous.continuousAt continuousPhasePosition
    exact hcont.preimage_mem_nhds hs
  · intro y hy hne
    have hyq : y.q ∈ s := hy
    by_cases hqy : y.q = q
    · have hyp : y.p ≠ 0 := by
        intro hp
        apply hne
        apply (WithLp.ext_iff 2).mpr
        exact Prod.ext hqy hp
      have hpos : 0 < ‖y.p‖ ^ 2 / 2 := by positivity
      rw [hleft]
      change U q < U y.q + ‖y.p‖ ^ 2 / 2
      rw [hqy]
      exact lt_add_of_pos_right _ hpos
    · have hU : U q < U y.q := hstrict y.q hyq hqy
      rw [hleft]
      change U q < U y.q + ‖y.p‖ ^ 2 / 2
      exact lt_of_lt_of_le hU (le_add_of_nonneg_right (by positivity))

private theorem compactHamiltonianSublevel {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hnonneg : ∀ q, 0 ≤ U q)
    (hcoercive : ∃ c > 0, ∃ C : ℝ, ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (hcont : Continuous (GKEK.ham U)) (t : ℝ) :
    IsCompact {x : GKEK.Phase d | GKEK.ham U x ≤ t} := by
  obtain ⟨c, hc, C, hconf⟩ := hcoercive
  let Rq : ℝ := Real.sqrt (max 0 ((t + C) / c))
  let Rp : ℝ := Real.sqrt (max 0 (2 * t))
  have hRq : 0 ≤ Rq := Real.sqrt_nonneg _
  have hRp : 0 ≤ Rp := Real.sqrt_nonneg _
  have hclosed : IsClosed {x : GKEK.Phase d | GKEK.ham U x ≤ t} :=
    isClosed_le hcont continuous_const
  have hbounded : Bornology.IsBounded {x : GKEK.Phase d | GKEK.ham U x ≤ t} := by
    apply (Metric.isBounded_iff_subset_closedBall (0 : GKEK.Phase d)).2
    refine ⟨Rq + Rp, ?_⟩
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hqconf := hconf x.q
    have hqSq : ‖x.q‖ ^ 2 ≤ max 0 ((t + C) / c) := by
      have hle : c * ‖x.q‖ ^ 2 ≤ t + C := by
        dsimp [GKEK.ham] at hx
        have hkin : 0 ≤ ‖x.p‖ ^ 2 / 2 := by positivity
        nlinarith [hnonneg x.q, hqconf]
      have hdiv : ‖x.q‖ ^ 2 ≤ (t + C) / c :=
        (le_div_iff₀ hc).2 (by simpa [mul_comm] using hle)
      exact le_trans hdiv (le_max_right _ _)
    have hpSq : ‖x.p‖ ^ 2 ≤ max 0 (2 * t) := by
      have hle : ‖x.p‖ ^ 2 ≤ 2 * t := by
        dsimp [GKEK.ham] at hx
        nlinarith [hnonneg x.q]
      exact le_trans hle (le_max_right _ _)
    have hRqSq : Rq ^ 2 = max 0 ((t + C) / c) := by
      dsimp [Rq]
      exact Real.sq_sqrt (le_max_left 0 _)
    have hRpSq : Rp ^ 2 = max 0 (2 * t) := by
      dsimp [Rp]
      exact Real.sq_sqrt (le_max_left 0 _)
    have hq : ‖x.q‖ ≤ Rq :=
      (sq_le_sq₀ (norm_nonneg _) hRq).mp (by rw [hRqSq]; exact hqSq)
    have hp : ‖x.p‖ ≤ Rp :=
      (sq_le_sq₀ (norm_nonneg _) hRp).mp (by rw [hRpSq]; exact hpSq)
    have hnormsq : ‖x‖ ^ 2 = ‖x.q‖ ^ 2 + ‖x.p‖ ^ 2 := by
      simpa [GKEK.Phase.q, GKEK.Phase.p] using WithLp.prod_norm_sq_eq_of_L2 x
    have hnorm : ‖x‖ ≤ Rq + Rp := by
      apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg hRq hRp)).mp
      rw [hnormsq]
      have hcross : ‖x.q‖ * ‖x.p‖ ≤ Rq * Rp := calc
        ‖x.q‖ * ‖x.p‖ ≤ Rq * ‖x.p‖ := mul_le_mul_of_nonneg_right hq (norm_nonneg _)
        _ ≤ Rq * Rp := mul_le_mul_of_nonneg_left hp hRq
      nlinarith
    exact hnorm
  exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hbounded⟩

/-- Transfers standing confinement and the two strict minima to the Hamiltonian (the hamiltonian
sublevels step in the proof of the standing assumptions). -/
theorem hamiltonianSublevels {d : ℕ} (hd : 0 < d) (U : GKEK.Pos d → ℝ)
    (qa qb : GKEK.Pos d) (hU : GKEK.Standing U qa qb) :
    Continuous (GKEK.ham U) ∧
      (∀ t : ℝ, IsCompact {x : GKEK.Phase d | GKEK.ham U x ≤ t}) ∧
      {x : GKEK.Phase d | IsLocalMin (GKEK.ham U) x} =
        {GKEK.Phase.mk qa 0, GKEK.Phase.mk qb 0} ∧
      (∀ x ∈ ({GKEK.Phase.mk qa 0, GKEK.Phase.mk qb 0} : Set (GKEK.Phase d)),
        ∃ s ∈ nhds x, ∀ y ∈ s, y ≠ x → GKEK.ham U x < GKEK.ham U y) := by
  have _hdim : 0 < d := hd
  have hcontU : Continuous U := hU.lip.continuous
  have hkin : Continuous (fun x : GKEK.Phase d => ‖GKEK.Phase.p x‖ ^ 2 / 2) := by
    have hnorm : Continuous (fun x : GKEK.Phase d => ‖GKEK.Phase.p x‖) :=
      continuous_norm.comp continuousPhaseMomentum
    fun_prop
  have hcont : Continuous (GKEK.ham U) := by
    change Continuous (fun x : GKEK.Phase d => U (GKEK.Phase.q x) +
      ‖GKEK.Phase.p x‖ ^ 2 / 2)
    exact (hcontU.comp continuousPhasePosition).add hkin
  have hmins := GKEK.Internal.Standing.strictMinima U qa qb hU.ne hU.minima
  refine ⟨hcont, ?_, ?_, ?_⟩
  · intro t
    exact compactHamiltonianSublevel U hU.nonneg hU.coercive hcont t
  · ext x
    constructor
    · intro hx
      have ⟨hq, hp⟩ := (phaseHamLocalMinIff U x).mp hx
      have hqmem : x.q ∈ {q : GKEK.Pos d | IsLocalMin U q} := hq
      rw [hU.minima] at hqmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hqmem
      rcases hqmem with hqa | hqb
      · left
        apply (WithLp.ext_iff 2).mpr
        exact Prod.ext hqa hp
      · right
        apply (WithLp.ext_iff 2).mpr
        exact Prod.ext hqb hp
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hx | hx
      · subst x
        apply (phaseHamLocalMinIff U (GKEK.Phase.mk qa 0)).2
        exact ⟨by
          have hmem : qa ∈ {q : GKEK.Pos d | IsLocalMin U q} := by
            rw [hU.minima]
            simp
          exact hmem, rfl⟩
      · subst x
        apply (phaseHamLocalMinIff U (GKEK.Phase.mk qb 0)).2
        exact ⟨by
          have hmem : qb ∈ {q : GKEK.Pos d | IsLocalMin U q} := by
            rw [hU.minima]
            simp
          exact hmem, rfl⟩
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hx | hx
    · subst x
      exact strictPhaseMinimum U qa (hmins qa (by simp))
    · subst x
      exact strictPhaseMinimum U qb (hmins qb (by simp))

end GKEK.Internal.Standing

end
