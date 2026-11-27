/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs

/-! # Lattice cover for the kinetic Cauchy--Schwarz access paths -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open Set Topology Metric MeasureTheory

private theorem kineticCsExteriorLatticeFloorApprox {R ρ x : ℝ} (hρ : 0 < ρ)
    (hx : |x| ≤ R) :
    ∃ k : ℤ, |x - ρ * k| < ρ ∧
      |(k : ℝ)| ≤ (Nat.ceil (R / ρ) + 1 : ℕ) := by
  let k : ℤ := Int.floor (x / ρ)
  have hklo : (k : ℝ) ≤ x / ρ := by
    exact_mod_cast (Int.floor_le (x / ρ))
  have hkhi : x / ρ < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hklo' : (k : ℝ) * ρ ≤ x := (le_div_iff₀ hρ).mp hklo
  have hkhi' : x < ((k : ℝ) + 1) * ρ := (div_lt_iff₀ hρ).mp hkhi
  have hxlo : -R ≤ x := (abs_le.mp hx).1
  have hxhi : x ≤ R := (abs_le.mp hx).2
  have hceil : R / ρ ≤ (Nat.ceil (R / ρ) : ℝ) := Nat.le_ceil _
  have hklo'' : -(Nat.ceil (R / ρ) : ℝ) - 1 < (k : ℝ) := by
    have hdivlo := div_le_div_of_nonneg_right hxlo (le_of_lt hρ)
    rw [neg_div] at hdivlo
    nlinarith [hdivlo, hkhi, hceil]
  have hkhi'' : (k : ℝ) ≤ (Nat.ceil (R / ρ) : ℝ) := by
    calc
      (k : ℝ) ≤ x / ρ := hklo
      _ ≤ R / ρ := (div_le_div_of_nonneg_right hxhi (le_of_lt hρ))
      _ ≤ (Nat.ceil (R / ρ) : ℝ) := hceil
  have hkn : |(k : ℝ)| ≤ (Nat.ceil (R / ρ) + 1 : ℕ) := by
    rw [abs_le]
    constructor
    · rw [Nat.cast_add, Nat.cast_one]
      linarith [hklo'']
    · exact hkhi''.trans (by norm_num)
  refine ⟨k, ?_, hkn⟩
  have hleft : 0 ≤ x - ρ * (k : ℝ) := by nlinarith [hklo']
  have hright : x - ρ * (k : ℝ) < ρ := by nlinarith [hkhi']
  rw [abs_lt]
  constructor <;> linarith

private theorem kineticCsExteriorLatticePositionGridApprox {d : ℕ} {R ρ : ℝ}
    (hρ : 0 < ρ) (x : GKEK.Pos d) (hbound : ∀ i, |x i| ≤ R) :
    ∃ k : Fin d → ℤ, (∀ i, |x i - ρ * (k i : ℝ)| < ρ) ∧
      ∀ i, |(k i : ℝ)| ≤ (Nat.ceil (R / ρ) + 1 : ℕ) := by
  classical
  choose k hk using fun i : Fin d =>
    kineticCsExteriorLatticeFloorApprox hρ (hbound i)
  exact ⟨k, fun i => (hk i).1, fun i => (hk i).2⟩

private theorem kineticCsExteriorLatticePositionFiniteGridCover {d : ℕ} {R ρ : ℝ}
    (hρ : 0 < ρ) (x : GKEK.Pos d) (hbound : ∀ i, |x i| ≤ R) :
    ∃ k : ∀ i ∈ Finset.univ, ℤ,
      k ∈ (Finset.pi Finset.univ fun _ : Fin d =>
        Finset.Icc (-(Nat.ceil (R / ρ) + 1 : ℕ) : ℤ)
          (Nat.ceil (R / ρ) + 1 : ℕ)) ∧
      ∀ i : Fin d, |x i - ρ * (k i (by simp) : ℝ)| < ρ := by
  classical
  obtain ⟨k, hkApprox, hkBound⟩ := kineticCsExteriorLatticePositionGridApprox hρ x hbound
  refine ⟨fun i _ => k i, Finset.mem_pi.mpr (fun i _ => ?_), ?_⟩
  · have hk := abs_le.mp (hkBound i)
    rw [Finset.mem_Icc]
    constructor
    · exact_mod_cast hk.1
    · exact_mod_cast hk.2
  · simpa using hkApprox

private def kineticCsExteriorLatticeGridPosition {d : ℕ} (ρ : ℝ)
    (k : ∀ i : Fin d, i ∈ (Finset.univ : Finset (Fin d)) → ℤ) : GKEK.Pos d :=
  WithLp.toLp 2 (fun i => ρ * (k i (by simp) : ℝ))

private theorem kineticCsExteriorLatticeGridIndexCard {d N : ℕ} :
    (Finset.pi Finset.univ fun _ : Fin d => Finset.Icc (-(N : ℤ)) (N : ℤ)).card =
      (2 * N + 1) ^ d := by
  simp only [Finset.card_pi, Int.card_Icc, sub_neg_eq_add, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  congr 1
  have hc : (N : ℤ) + 1 + N = ((2 * N + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hc, Int.toNat_natCast]

private theorem kineticCsExteriorLatticePhaseFiniteGridCover {d : ℕ} {R ρ : ℝ}
    (hρ : 0 < ρ) (x : GKEK.Phase d)
    (hqbound : ∀ i, |x.q i| ≤ R) (hpbound : ∀ i, |x.p i| ≤ R) :
    ∃ kq ∈ (Finset.pi Finset.univ fun _ : Fin d =>
        Finset.Icc (-(Nat.ceil (R / ρ) + 1 : ℕ) : ℤ)
          (Nat.ceil (R / ρ) + 1 : ℕ)),
      ∃ kp ∈ (Finset.pi Finset.univ fun _ : Fin d =>
        Finset.Icc (-(Nat.ceil (R / ρ) + 1 : ℕ) : ℤ)
          (Nat.ceil (R / ρ) + 1 : ℕ)),
      x ∈ GKEK.Internal.Wells.phaseProductCube
        (GKEK.Phase.mk (kineticCsExteriorLatticeGridPosition ρ kq)
          (kineticCsExteriorLatticeGridPosition ρ kp)) ρ ρ := by
  obtain ⟨kq, hkq, hq⟩ := kineticCsExteriorLatticePositionFiniteGridCover hρ x.q hqbound
  obtain ⟨kp, hkp, hp⟩ := kineticCsExteriorLatticePositionFiniteGridCover hρ x.p hpbound
  refine ⟨kq, hkq, kp, hkp, ?_⟩
  rw [GKEK.Internal.Wells.mem_phaseProductCube]
  constructor
  · intro i
    simpa [GKEK.Phase.q, GKEK.Phase.mk, kineticCsExteriorLatticeGridPosition] using hq i
  · intro i
    simpa [GKEK.Phase.p, GKEK.Phase.mk, kineticCsExteriorLatticeGridPosition] using hp i

-- The named local finite instance follows the module-wide instance naming rule.
set_option linter.style.haveILetI false in
private theorem kineticCsExteriorLatticeFiniteGridSetCover {d : ℕ} {R ρ : ℝ}
    (hρ : 0 < ρ) (S : Set (GKEK.Phase d))
    (hqbound : ∀ x ∈ S, ∀ i, |x.q i| ≤ R)
    (hpbound : ∀ x ∈ S, ∀ i, |x.p i| ≤ R) :
    ∃ F : Finset (GKEK.Phase d × ℝ × ℝ),
      (∀ c ∈ F, c.2.1 = 2 * ρ ∧ c.2.2 = 2 * ρ ∧
        (S ∩ GKEK.Internal.Wells.phaseProductCube c.1 ρ ρ).Nonempty ∧
        (S ∩ GKEK.Internal.Wells.phaseProductCube c.1 (2 * ρ) (2 * ρ)).Nonempty) ∧
      (∀ x ∈ S, ∃ c ∈ F,
        x ∈ GKEK.Internal.Wells.phaseProductCube c.1 ρ ρ ∧
        x ∈ GKEK.Internal.Wells.phaseProductCube c.1 (2 * ρ) (2 * ρ)) ∧
      (∀ c ∈ F, (∀ i, |c.1.q i| ≤ R + ρ) ∧ (∀ i, |c.1.p i| ≤ R + ρ)) ∧
      (F.card : ℕ) ≤ (2 * (Nat.ceil (R / ρ) + 1) + 1) ^ (2 * d) := by
  classical
  let N : ℕ := Nat.ceil (R / ρ) + 1
  let Jq : Finset (∀ i ∈ (Finset.univ : Finset (Fin d)), ℤ) :=
    Finset.pi Finset.univ fun _ : Fin d => Finset.Icc (-(N : ℤ)) (N : ℤ)
  let α : Type := {k // k ∈ Jq}
  letI fintypeAlpha : Fintype α := Fintype.ofFinset Jq (fun _ => Iff.rfl)
  let center : α × α → GKEK.Phase d := fun k =>
    GKEK.Phase.mk (kineticCsExteriorLatticeGridPosition ρ k.1.1)
      (kineticCsExteriorLatticeGridPosition ρ k.2.1)
  let cube : α × α → Set (GKEK.Phase d) := fun k =>
    GKEK.Internal.Wells.phaseProductCube (center k) ρ ρ
  let selected : Finset (α × α) :=
    Finset.univ.filter fun k => (S ∩ cube k).Nonempty
  let F : Finset (GKEK.Phase d × ℝ × ℝ) :=
    selected.image fun k => (center k, (2 * ρ, 2 * ρ))
  have hsmallToLarge (k : α × α) : cube k ⊆
      GKEK.Internal.Wells.phaseProductCube (center k) (2 * ρ) (2 * ρ) := by
    intro x hx
    rw [GKEK.Internal.Wells.mem_phaseProductCube] at hx ⊢
    exact ⟨fun i => (hx.1 i).trans_le (by linarith [hρ]),
      fun i => (hx.2 i).trans_le (by linarith [hρ])⟩
  have hαcard : Fintype.card α = (2 * N + 1) ^ d := by
    rw [Fintype.card_coe]
    exact kineticCsExteriorLatticeGridIndexCard
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hc
    have hk' : (S ∩ cube k).Nonempty := by
      simpa [selected] using (Finset.mem_filter.mp hk).2
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simpa [cube] using hk'
    rcases hk' with ⟨x, hxS, hx⟩
    exact ⟨x, hxS, hsmallToLarge k hx⟩
  · intro x hxS
    obtain ⟨kq, hkq, kp, hkp, hx⟩ :=
      kineticCsExteriorLatticePhaseFiniteGridCover hρ x
        (fun i => hqbound x hxS i) (fun i => hpbound x hxS i)
    let k : α × α := (⟨kq, hkq⟩, ⟨kp, hkp⟩)
    have hk : k ∈ selected := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      exact ⟨x, hxS, by simpa [k, cube, center] using hx⟩
    refine ⟨(center k, (2 * ρ, 2 * ρ)), ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨k, hk, rfl⟩
    · exact ⟨by simpa [cube, center] using hx,
        hsmallToLarge k (by simpa [cube, center] using hx)⟩
  · intro c hc
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hc
    have hk' : (S ∩ cube k).Nonempty := by
      simpa [selected] using (Finset.mem_filter.mp hk).2
    rcases hk' with ⟨x, hxS, hx⟩
    rw [GKEK.Internal.Wells.mem_phaseProductCube] at hx
    refine ⟨?_, ?_⟩
    · intro i
      have hdist : |x.q i - (center k).q i| < ρ := hx.1 i
      have htri : |(center k).q i| ≤ |(center k).q i - x.q i| + |x.q i| := by
        calc
          |(center k).q i| = |((center k).q i - x.q i) + x.q i| := by congr 1; ring
          _ ≤ |(center k).q i - x.q i| + |x.q i| := abs_add_le _ _
      have hdist' : |(center k).q i - x.q i| < ρ := by
        simpa [abs_sub_comm] using hdist
      exact le_of_lt (by linarith [hqbound x hxS i, htri, hdist'])
    · intro i
      have hdist : |x.p i - (center k).p i| < ρ := hx.2 i
      have htri : |(center k).p i| ≤ |(center k).p i - x.p i| + |x.p i| := by
        calc
          |(center k).p i| = |((center k).p i - x.p i) + x.p i| := by congr 1; ring
          _ ≤ |(center k).p i - x.p i| + |x.p i| := abs_add_le _ _
      have hdist' : |(center k).p i - x.p i| < ρ := by
        simpa [abs_sub_comm] using hdist
      exact le_of_lt (by linarith [hpbound x hxS i, htri, hdist'])
  · calc
      F.card ≤ selected.card := Finset.card_image_le
      _ ≤ Fintype.card (α × α) := Finset.card_filter_le _ _
      _ = (2 * N + 1) ^ (2 * d) := by
        rw [Fintype.card_prod, hαcard]
        rw [← pow_add]
        congr 1
        omega

private theorem kineticCsExteriorLatticeGridPolynomialBound {d : ℕ} {R c δ : ℝ}
    (hR : 0 ≤ R) (hc : 0 < c) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ((2 * (Nat.ceil (R / (c * δ)) + 1) + 1 : ℕ) : ℝ) ^ (2 * d) ≤
      (2 * R / c + 5) ^ (2 * d) * δ ^ (-(2 * (d : ℝ))) := by
  let n : ℕ := 2 * d
  have hceil : (Nat.ceil (R / (c * δ)) : ℝ) < R / (c * δ) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hR (le_of_lt (mul_pos hc hδ)))
  have hceilMul : (Nat.ceil (R / (c * δ)) : ℝ) * δ ≤ R / c + δ := by
    calc
      (Nat.ceil (R / (c * δ)) : ℝ) * δ ≤ (R / (c * δ) + 1) * δ :=
        mul_le_mul_of_nonneg_right hceil.le hδ.le
      _ = R / c + δ := by field_simp
  have hbase :
      ((2 * (Nat.ceil (R / (c * δ)) + 1) + 1 : ℕ) : ℝ) ≤
        (2 * R / c + 5) / δ := by
    rw [le_div_iff₀ hδ]
    norm_num [Nat.cast_add, Nat.cast_one]
    have hceilMul₂ := mul_le_mul_of_nonneg_left hceilMul (by norm_num : 0 ≤ (2 : ℝ))
    calc
      _ = 2 * ((Nat.ceil (R / (c * δ)) : ℝ) * δ) + 3 * δ := by ring
      _ ≤ 2 * (R / c + δ) + 3 * δ := by linarith [hceilMul₂]
      _ = 2 * R / c + 5 * δ := by ring
      _ ≤ 2 * R / c + 5 := by nlinarith [hδ₁]
  have hpow :
      ((2 * (Nat.ceil (R / (c * δ)) + 1) + 1 : ℕ) : ℝ) ^ n ≤
        ((2 * R / c + 5) / δ) ^ n := by
    exact pow_le_pow_left₀ (by positivity) hbase n
  have hpow' :
      ((2 * (Nat.ceil (R / (c * δ)) + 1) + 1 : ℕ) : ℝ) ^ (2 * d) ≤
        ((2 * R / c + 5) / δ) ^ (2 * d) := by simpa [n] using hpow
  calc
    ((2 * (Nat.ceil (R / (c * δ)) + 1) + 1 : ℕ) : ℝ) ^ (2 * d) ≤
        ((2 * R / c + 5) / δ) ^ (2 * d) := hpow'
    _ = (2 * R / c + 5) ^ (2 * d) * δ ^ (-(2 * (d : ℝ))) := by
      have hrpow : δ ^ (-(2 * (d : ℝ))) = (δ ^ (2 * d))⁻¹ := by
        rw [show -(2 * (d : ℝ)) = -((2 * d : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_neg (le_of_lt hδ), Real.rpow_natCast]
      rw [div_pow]
      simp [div_eq_mul_inv, hrpow]

private theorem kineticCsExteriorLatticeFiniteGridSetCoverPolynomial {d : ℕ}
    {R c δ : ℝ} (hR : 0 ≤ R) (hc : 0 < c) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (S : Set (GKEK.Phase d))
    (hqbound : ∀ x ∈ S, ∀ i, |x.q i| ≤ R)
    (hpbound : ∀ x ∈ S, ∀ i, |x.p i| ≤ R) :
    ∃ F : Finset (GKEK.Phase d × ℝ × ℝ),
      (∀ c' ∈ F, c'.2.1 = 2 * (c * δ) ∧ c'.2.2 = 2 * (c * δ) ∧
        (S ∩ GKEK.Internal.Wells.phaseProductCube c'.1 (c * δ) (c * δ)).Nonempty ∧
        (S ∩ GKEK.Internal.Wells.phaseProductCube c'.1 (2 * (c * δ)) (2 * (c * δ))).Nonempty) ∧
      (∀ x ∈ S, ∃ c' ∈ F,
        x ∈ GKEK.Internal.Wells.phaseProductCube c'.1 (c * δ) (c * δ) ∧
        x ∈ GKEK.Internal.Wells.phaseProductCube c'.1 (2 * (c * δ)) (2 * (c * δ))) ∧
      (∀ c' ∈ F, (∀ i, |c'.1.q i| ≤ R + c * δ) ∧
        (∀ i, |c'.1.p i| ≤ R + c * δ)) ∧
      (F.card : ℝ) ≤ (2 * R / c + 5) ^ (2 * d) * δ ^ (-(2 * (d : ℝ))) := by
  obtain ⟨F, hF, hcover, hcenters, hcard⟩ :=
    kineticCsExteriorLatticeFiniteGridSetCover (mul_pos hc hδ) S hqbound hpbound
  have hpoly := kineticCsExteriorLatticeGridPolynomialBound (d := d) hR hc hδ hδ₁
  have hcard' : (F.card : ℝ) ≤
      (2 * (Nat.ceil (R / (c * δ)) + 1) + 1 : ℝ) ^ (2 * d) := by
    exact_mod_cast hcard
  have hpoly' :
      (2 * (Nat.ceil (R / (c * δ)) + 1) + 1 : ℝ) ^ (2 * d) ≤
        (2 * R / c + 5) ^ (2 * d) * δ ^ (-(2 * (d : ℝ))) := by
    simpa [Nat.cast_add, Nat.cast_one] using hpoly
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · exact hF
  · exact hcover
  · exact hcenters
  · exact hcard'.trans hpoly'

/-- Helper for the exterior cube chains step in the proof of Lemma (cp:lem:kinetic-cs-access): cover
a bounded phase-space set by scale-`c * δ` lattice cubes. -/
theorem kineticCsExteriorLatticeCover {d : ℕ} (R c δ : ℝ)
    (hR : 0 ≤ R) (hc : 0 < c) (hδ : 0 < δ) (hδone : δ ≤ 1)
    (S : Set (GKEK.Phase d))
    (hBound : ∀ x ∈ S,
      (∀ i : Fin d, |x.q i| ≤ R) ∧ (∀ i : Fin d, |x.p i| ≤ R)) :
    let ρ := c * δ
    ∃ F : Finset (GKEK.Phase d × ℝ × ℝ),
      (∀ a ∈ F,
        a.2.1 = 2 * ρ ∧ a.2.2 = 2 * ρ ∧
          (S ∩ GKEK.Internal.Wells.phaseProductCube a.1 ρ ρ).Nonempty) ∧
      (∀ x ∈ S, ∃ a ∈ F, x ∈ GKEK.Internal.Wells.phaseProductCube a.1 ρ ρ) ∧
      ((F.card + 1 : ℕ) : ℝ) ≤
        ((2 * R / c + 5) ^ (2 * d) + 1) * δ ^ (-(2 * (d : ℝ))) := by
  dsimp only
  obtain ⟨F, hF, hcover, _hcenters, hcard⟩ :=
    kineticCsExteriorLatticeFiniteGridSetCoverPolynomial hR hc hδ hδone S
      (fun x hx i => (hBound x hx).1 i)
      (fun x hx i => (hBound x hx).2 i)
  have hpower : 1 ≤ δ ^ (-(2 * (d : ℝ))) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδone (by
      have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
      nlinarith)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro a ha
    rcases hF a ha with ⟨hrq, hrp, hhit, _⟩
    exact ⟨hrq, hrp, hhit⟩
  · intro x hx
    obtain ⟨a, ha, hsmall, _⟩ := hcover x hx
    exact ⟨a, ha, hsmall⟩
  · calc
      ((F.card + 1 : ℕ) : ℝ) = (F.card : ℝ) + 1 := by simp
      _ ≤ (2 * R / c + 5) ^ (2 * d) * δ ^ (-(2 * (d : ℝ))) +
          δ ^ (-(2 * (d : ℝ))) := add_le_add hcard hpower
      _ = ((2 * R / c + 5) ^ (2 * d) + 1) *
          δ ^ (-(2 * (d : ℝ))) := by ring

end GKEK.Internal.Diffusive
