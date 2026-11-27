/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs

/-!
# Longitudinal tube closure coordinates

The longitudinal barrier step in the proof of Proposition (sh:prop:branches), using the tube
definition. -/

@[expose] public section

open Set

namespace GKEK.Internal.Cusp

/-- The longitudinal barrier step in the proof of Proposition (sh:prop:branches): every point in the
tube closure lies in the closed longitudinal slab and transverse well, with positive momentum and
the centerline speed bounds. -/
theorem cuspLongitudinalTubeClosureCoordinates {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin (d - 1)))}
    {Q : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin (d - 1)) → ℝ}
    {f k Ebar : ℝ → ℝ} {ε θ K δ c₀ C₀ : ℝ}
    (hfcont : Continuous f)
    (hfnonneg : ∀ t ∈ Icc 0 δ, 0 ≤ f t)
    (hε : 0 < ε) (hc₀ : 0 < c₀) (hθ : θ ≤ c₀ / 4)
    (hspeed : ∀ t ∈ Icc 0 δ,
      c₀ * (ε + f t) ≤ 2 * (Ebar t + f t) ∧
        2 * (Ebar t + f t) ≤ C₀ * (ε + f t)) :
    ∀ z ∈ closure (cuspTube (d := d) Y Q f k Ebar ε θ K δ),
      let q := WithLp.ofLp z.1
      let p := WithLp.ofLp z.2
      q.1 ∈ Icc 0 δ ∧ q.2 ∈ closure Y ∧ 0 < p.1 ∧
        c₀ / 2 * (ε + f q.1) ≤ p.1 ^ 2 ∧
        p.1 ^ 2 ≤ 2 * C₀ * (ε + f q.1) := by
  let q₁ : Chart (d - 1) × Chart (d - 1) → ℝ := fun z => (WithLp.ofLp z.1).1
  let q₂ : Chart (d - 1) × Chart (d - 1) → EuclideanSpace ℝ (Fin (d - 1)) :=
    fun z => (WithLp.ofLp z.1).2
  let p₁ : Chart (d - 1) × Chart (d - 1) → ℝ := fun z => (WithLp.ofLp z.2).1
  have hq₁cont : Continuous q₁ := by fun_prop
  have hq₂cont : Continuous q₂ := by fun_prop
  have hp₁cont : Continuous p₁ := by fun_prop
  have hΩcont : Continuous (fun z => ε + f (q₁ z)) :=
    continuous_const.add (hfcont.comp hq₁cont)
  have hpSqCont : Continuous (fun z => (p₁ z) ^ 2) := by fun_prop
  have hlowCont : Continuous (fun z => c₀ / 2 * (ε + f (q₁ z))) := by fun_prop
  have huppCont : Continuous (fun z => 2 * C₀ * (ε + f (q₁ z))) := by fun_prop
  have hclosed : IsClosed {z | q₁ z ∈ Icc 0 δ ∧ q₂ z ∈ closure Y ∧
      0 ≤ p₁ z ∧ c₀ / 2 * (ε + f (q₁ z)) ≤ (p₁ z) ^ 2 ∧
        (p₁ z) ^ 2 ≤ 2 * C₀ * (ε + f (q₁ z))} := by
    have hq : IsClosed {z | q₁ z ∈ Icc 0 δ} := isClosed_Icc.preimage hq₁cont
    have hY : IsClosed {z | q₂ z ∈ closure Y} := isClosed_closure.preimage hq₂cont
    have hp : IsClosed {z | 0 ≤ p₁ z} := isClosed_Ici.preimage hp₁cont
    have hlow : IsClosed {z | c₀ / 2 * (ε + f (q₁ z)) ≤ (p₁ z) ^ 2} :=
      isClosed_le hlowCont hpSqCont
    have hupp : IsClosed {z | (p₁ z) ^ 2 ≤ 2 * C₀ * (ε + f (q₁ z))} :=
      isClosed_le hpSqCont huppCont
    exact hq.inter (hY.inter (hp.inter (hlow.inter hupp)))
  have hTube :
      cuspTube (d := d) Y Q f k Ebar ε θ K δ ⊆
        {z | q₁ z ∈ Icc 0 δ ∧ q₂ z ∈ closure Y ∧ 0 ≤ p₁ z ∧
          c₀ / 2 * (ε + f (q₁ z)) ≤ (p₁ z) ^ 2 ∧
            (p₁ z) ^ 2 ≤ 2 * C₀ * (ε + f (q₁ z))} := by
    intro z hz
    simp only [cuspTube, Set.mem_ofPred_eq] at hz
    rcases hz with ⟨hqpos, hqδ, hp, hwidth, hY, hQ⟩
    have hq : q₁ z ∈ Icc 0 δ := ⟨hqpos.le, hqδ.le⟩
    have hcurve := hspeed (q₁ z) hq
    have hΩ : 0 < ε + f (q₁ z) :=
      add_pos_of_pos_of_nonneg hε (hfnonneg (q₁ z) hq)
    have hc₀C₀ : c₀ ≤ C₀ := by
      by_contra hnot
      have hlt : C₀ < c₀ := lt_of_not_ge hnot
      have hmul : C₀ * (ε + f (q₁ z)) < c₀ * (ε + f (q₁ z)) :=
        mul_lt_mul_of_pos_right hlt hΩ
      linarith [hcurve.1, hcurve.2, hmul]
    have htwoThetaSmall : 2 * θ ≤ c₀ / 2 := by nlinarith [hθ]
    have htwoTheta : 2 * θ ≤ C₀ := by nlinarith [hθ, hc₀C₀]
    have hthetaΩsmall : 2 * θ * (ε + f (q₁ z)) ≤
        c₀ / 2 * (ε + f (q₁ z)) :=
      mul_le_mul_of_nonneg_right htwoThetaSmall hΩ.le
    have hthetaΩ : 2 * θ * (ε + f (q₁ z)) ≤
        C₀ * (ε + f (q₁ z)) :=
      mul_le_mul_of_nonneg_right htwoTheta hΩ.le
    have hwidth' := abs_lt.mp hwidth
    have hlow : c₀ / 2 * (ε + f (q₁ z)) ≤ (p₁ z) ^ 2 := by
      dsimp [p₁, q₁] at *
      nlinarith [hcurve.1, hwidth'.1, hthetaΩsmall]
    have hupp : (p₁ z) ^ 2 ≤ 2 * C₀ * (ε + f (q₁ z)) := by
      dsimp [p₁, q₁] at *
      nlinarith [hcurve.2, hwidth'.2, hthetaΩ]
    simp only [Set.mem_ofPred_eq, q₁, q₂, p₁]
    exact ⟨hq, subset_closure hY, le_of_lt hp, hlow, hupp⟩
  have hclosure := closure_minimal hTube hclosed
  intro z hz
  let q := WithLp.ofLp z.1
  let p := WithLp.ofLp z.2
  have h := hclosure hz
  rcases h with ⟨hq, hY, hp, hlow, hupp⟩
  have hΩ : 0 < ε + f q.1 := add_pos_of_pos_of_nonneg hε (hfnonneg q.1 hq)
  have hlowpos : 0 < c₀ / 2 * (ε + f q.1) := by positivity
  have hpSq : 0 < p.1 ^ 2 := lt_of_lt_of_le hlowpos hlow
  have hpne : p.1 ≠ 0 := by
    intro hpzero
    rw [hpzero] at hpSq
    norm_num at hpSq
  have hpPos : 0 < p.1 := lt_of_le_of_ne hp (Ne.symm hpne)
  change q.1 ∈ Icc 0 δ ∧ q.2 ∈ closure Y ∧ 0 < p.1 ∧
    c₀ / 2 * (ε + f q.1) ≤ p.1 ^ 2 ∧
      p.1 ^ 2 ≤ 2 * C₀ * (ε + f q.1)
  exact ⟨hq, hY, hpPos, hlow, hupp⟩

end GKEK.Internal.Cusp
