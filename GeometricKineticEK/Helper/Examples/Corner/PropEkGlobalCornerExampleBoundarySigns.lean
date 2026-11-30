/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.cornerU
public import GeometricKineticEK.Frozen.Defs.bridge
public import GeometricKineticEK.Frozen.Defs.DiffChart
public import GeometricKineticEK.Frozen.Defs.ham
public import GeometricKineticEK.Frozen.Defs.psNormal

/-!
# Boundary signs of the longitudinal cutoff for the global corner example
-/

@[expose] public section

open Set Topology

namespace GKEK.Internal.Examples.Corner

private theorem cornerBridgeClosureBounds (γ rstar α : ℝ)
    (P : GKEK.Chart 1 ≃L[ℝ] GKEK.Phase 1)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin 1)))
    (hIY : IY = ({s : ℝ | α ^ 4 * s ^ 4 < 4 * rstar},
      {y : EuclideanSpace ℝ (Fin 1) |
        γ ^ 2 * (WithLp.ofLp y 0) ^ 2 / (2 * (1 + γ ^ 2)) < rstar})) :
    ∀ x ∈ closure (@GKEK.bridge 1 0 P IY),
      α ^ 4 * (WithLp.ofLp (P.symm x)).1 ^ 4 ≤ 4 * rstar ∧
        γ ^ 2 * (((WithLp.ofLp (P.symm x)).2).ofLp 0) ^ 2 /
          (2 * (1 + γ ^ 2)) ≤ rstar := by
  let sOf : GKEK.Phase 1 → ℝ := fun x => (WithLp.ofLp (P.symm x)).1
  let yOf : GKEK.Phase 1 → EuclideanSpace ℝ (Fin 1) := fun x =>
    (WithLp.ofLp (P.symm x)).2
  have hsCont : Continuous sOf := by
    dsimp [sOf]
    fun_prop
  have hyCont : Continuous (fun x : GKEK.Phase 1 => (yOf x) 0) := by
    dsimp [yOf]
    fun_prop
  let C : Set (GKEK.Phase 1) :=
    {x | α ^ 4 * sOf x ^ 4 ≤ 4 * rstar ∧
      γ ^ 2 * ((yOf x).ofLp 0) ^ 2 / (2 * (1 + γ ^ 2)) ≤ rstar}
  have hCclosed : IsClosed C := by
    have hfirst : IsClosed {x : GKEK.Phase 1 | α ^ 4 * sOf x ^ 4 ≤ 4 * rstar} := by
      apply isClosed_le
      · fun_prop
      · exact continuous_const
    have hsecond : IsClosed {x : GKEK.Phase 1 |
        γ ^ 2 * ((yOf x).ofLp 0) ^ 2 / (2 * (1 + γ ^ 2)) ≤ rstar} := by
      apply isClosed_le
      · fun_prop
      · exact continuous_const
    change IsClosed ({x | α ^ 4 * sOf x ^ 4 ≤ 4 * rstar} ∩
      {x | γ ^ 2 * ((yOf x).ofLp 0) ^ 2 / (2 * (1 + γ ^ 2)) ≤ rstar})
    exact hfirst.inter hsecond
  have hNsub : @GKEK.bridge 1 0 P IY ⊆ C := by
    intro x hx
    change x ∈ (fun c : GKEK.Chart 1 => (0 : GKEK.Phase 1) + P c) ''
      (WithLp.toLp 2 '' (IY.1 ×ˢ IY.2)) at hx
    rcases hx with ⟨c, hc, hxc⟩
    rcases hc with ⟨v, hv, hcv⟩
    rcases v with ⟨s, y⟩
    have hv' : s ∈ IY.1 ∧ y ∈ IY.2 := by simpa using hv
    have hs : α ^ 4 * s ^ 4 < 4 * rstar := by
      rw [hIY] at hv'
      exact hv'.1
    have hy : γ ^ 2 * (WithLp.ofLp y 0) ^ 2 /
        (2 * (1 + γ ^ 2)) < rstar := by
      rw [hIY] at hv'
      exact hv'.2
    subst c
    have hxc' : x = P (WithLp.toLp 2 (s, y)) := by
      simpa only [zero_add] using hxc.symm
    rw [hxc']
    change α ^ 4 * sOf (P (WithLp.toLp 2 (s, y))) ^ 4 ≤ 4 * rstar ∧
      γ ^ 2 * ((yOf (P (WithLp.toLp 2 (s, y)))).ofLp 0) ^ 2 /
        (2 * (1 + γ ^ 2)) ≤ rstar
    simpa only [sOf, yOf, ContinuousLinearEquiv.symm_apply_apply,
      WithLp.ofLp_toLp] using
      ⟨le_of_lt hs, le_of_lt hy⟩
  intro x hx
  have hxC : x ∈ C := (closure_minimal hNsub hCclosed) hx
  change α ^ 4 * sOf x ^ 4 ≤ 4 * rstar ∧
    γ ^ 2 * ((yOf x).ofLp 0) ^ 2 / (2 * (1 + γ ^ 2)) ≤ rstar
  exact hxC

private theorem boundarySignsTransverseBound (γ rstar : ℝ) (hγ : 0 < γ)
    (hrstar : 0 < rstar) (y : EuclideanSpace ℝ (Fin 1))
    (hquad : γ ^ 2 / (2 * (1 + γ ^ 2)) * (WithLp.ofLp y 0) ^ 2 ≤ rstar) :
    |WithLp.ofLp y 0 / Real.sqrt (1 + γ ^ 2)| ≤ Real.sqrt (2 * rstar) / γ := by
  have hγsq : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ.ne'
  have hmul := mul_le_mul_of_nonneg_left hquad (by positivity : 0 ≤ 2 / γ ^ 2)
  have hleft :
      (2 / γ ^ 2) * (γ ^ 2 / (2 * (1 + γ ^ 2)) * (WithLp.ofLp y 0) ^ 2) =
        (WithLp.ofLp y 0) ^ 2 / (1 + γ ^ 2) := by
    field_simp [hγsq]
  have hright : (2 / γ ^ 2) * rstar = 2 * rstar / γ ^ 2 := by ring
  rw [hleft, hright] at hmul
  have hdivsq : (WithLp.ofLp y 0 / Real.sqrt (1 + γ ^ 2)) ^ 2 =
      (WithLp.ofLp y 0) ^ 2 / (1 + γ ^ 2) := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
  have hbsq : (Real.sqrt (2 * rstar) / γ) ^ 2 = 2 * rstar / γ ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * rstar)]
  have hsq : (WithLp.ofLp y 0 / Real.sqrt (1 + γ ^ 2)) ^ 2 ≤
      (Real.sqrt (2 * rstar) / γ) ^ 2 := by
    rw [hdivsq, hbsq]
    exact hmul
  have hb : 0 ≤ Real.sqrt (2 * rstar) / γ := by positivity
  exact abs_le_of_sq_le_sq hsq hb

private theorem cornerChartLongitudinalCoordinate (γ : ℝ) (hγ : 0 < γ)
    (n : GKEK.Phase 1) (E : EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] GKEK.Phase 1)
    (P : GKEK.Chart 1 ≃L[ℝ] GKEK.Phase 1)
    (hChart : @GKEK.DiffChart 1 γ n E P (γ / (1 + γ ^ 2))) :
    ∀ x : GKEK.Phase 1, (WithLp.ofLp (P.symm x)).1 = inner ℝ n x := by
  rcases hChart with ⟨hn, hnp, hE, ha, hP⟩
  have hM : inner ℝ n (GKEK.Mγ γ n) = γ * ‖n.p‖ ^ 2 := by
    simp [GKEK.Mγ, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
      inner_add_right, inner_neg_right, inner_smul_right, real_inner_comm]
  have hcoef : γ / (1 + γ ^ 2) ≠ 0 := by positivity
  let w : GKEK.Phase 1 := (γ / (1 + γ ^ 2))⁻¹ • GKEK.Mγ γ n
  have hnw : inner ℝ n w = 1 := by
    change inner ℝ n ((γ / (1 + γ ^ 2))⁻¹ • GKEK.Mγ γ n) = 1
    rw [inner_smul_right, hM, ← ha]
    field_simp [hcoef]
  have hP' : ∀ s y, P (WithLp.toLp 2 (s, y)) = s • w + E y := by
    intro s y
    simpa only [w] using hP s y
  have hcoord : ∀ c : GKEK.Chart 1,
      (WithLp.ofLp c).1 = inner ℝ n (P c) := by
    intro c
    have hc : c = WithLp.toLp 2 ((WithLp.ofLp c).1, (WithLp.ofLp c).2) :=
      (WithLp.toLp_ofLp (p := 2) c).symm
    rw [hc, hP']
    simp [inner_add_right, inner_smul_right, hnw, hE]
  intro x
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using hcoord (P.symm x)

private theorem cornerBridgeClosureFormula (γ rstar α : ℝ) (hγ : 0 < γ)
    (hrstar : 0 < rstar) (hα : α = Real.sqrt (1 + γ ^ 2) / γ)
    (P : GKEK.Chart 1 ≃L[ℝ] GKEK.Phase 1)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin 1))) (n : GKEK.Phase 1)
    (E : EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] GKEK.Phase 1)
    (hChart : @GKEK.DiffChart 1 γ n E P (γ / (1 + γ ^ 2)))
    (hCoordinates : ∀ (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)),
      WithLp.ofLp (P (WithLp.toLp 2 (s, y))).q 0 =
        (Real.sqrt (1 + γ ^ 2) / γ) * s -
          (1 / Real.sqrt (1 + γ ^ 2)) * WithLp.ofLp y 0 ∧
      WithLp.ofLp (P (WithLp.toLp 2 (s, y))).p 0 =
        γ * WithLp.ofLp y 0 / Real.sqrt (1 + γ ^ 2))
    (hIY : IY = ({s : ℝ | α ^ 4 * s ^ 4 < 4 * rstar},
      {y : EuclideanSpace ℝ (Fin 1) |
        γ ^ 2 * (WithLp.ofLp y 0) ^ 2 / (2 * (1 + γ ^ 2)) < rstar}))
    (x : GKEK.Phase 1) (hx : x ∈ closure (@GKEK.bridge 1 0 P IY)) :
    |(((WithLp.ofLp (P.symm x)).2).ofLp 0) / Real.sqrt (1 + γ ^ 2)| ≤
        Real.sqrt (2 * rstar) / γ ∧
      WithLp.ofLp x.q 0 = α * inner ℝ n x -
        (1 / Real.sqrt (1 + γ ^ 2)) * (((WithLp.ofLp (P.symm x)).2).ofLp 0) := by
  let c : GKEK.Chart 1 := P.symm x
  let s : ℝ := (WithLp.ofLp c).1
  let y : EuclideanSpace ℝ (Fin 1) := (WithLp.ofLp c).2
  have hbounds := cornerBridgeClosureBounds γ rstar α P IY hIY x hx
  have hquad : γ ^ 2 / (2 * (1 + γ ^ 2)) * (y.ofLp 0) ^ 2 ≤ rstar := by
    calc
      γ ^ 2 / (2 * (1 + γ ^ 2)) * (y.ofLp 0) ^ 2 =
          γ ^ 2 * (y.ofLp 0) ^ 2 / (2 * (1 + γ ^ 2)) := by ring
      _ ≤ rstar := by simpa only [y, c] using hbounds.2
  have htrans := boundarySignsTransverseBound γ rstar hγ hrstar y hquad
  have hlong := cornerChartLongitudinalCoordinate γ hγ n E P hChart
  have hs : s = inner ℝ n x := by
    simpa only [s, c] using hlong x
  have hc : c = WithLp.toLp 2 (s, y) := by
    dsimp only [c, s, y]
  have hxChart : x = P (WithLp.toLp 2 (s, y)) := by
    calc
      x = P (P.symm x) := by simp
      _ = P (WithLp.toLp 2 (s, y)) := congrArg P hc
  have hqCoords := (hCoordinates s y).1
  have hq : WithLp.ofLp x.q 0 = α * inner ℝ n x -
      (1 / Real.sqrt (1 + γ ^ 2)) * y.ofLp 0 := by
    calc
      WithLp.ofLp x.q 0 = WithLp.ofLp (P (WithLp.toLp 2 (s, y))).q 0 := by
        rw [hxChart]
      _ = (Real.sqrt (1 + γ ^ 2) / γ) * s -
          (1 / Real.sqrt (1 + γ ^ 2)) * y.ofLp 0 := hqCoords
      _ = α * inner ℝ n x -
          (1 / Real.sqrt (1 + γ ^ 2)) * y.ofLp 0 := by rw [hα, hs]
  constructor
  · simpa only [y, c] using htrans
  · simpa only [y, c] using hq

private theorem cornerLeftPlateauBound (rstar α : ℝ) (φ₀ : ℝ → ℝ)
    (hα : 0 < α)
    (hIc : {s : ℝ | α ^ 4 * s ^ 4 < rstar / 8} =
      Ioo (-(rstar / 8) ^ (1 / 4 : ℝ) / α) ((rstar / 8) ^ (1 / 4 : ℝ) / α))
    (hCutoff : (∀ s, φ₀ s ∈ Icc (0 : ℝ) 1) ∧
      (∀ s, s ≤ -(rstar / 8) ^ (1 / 4 : ℝ) / α → φ₀ s = 1) ∧
      (∀ s, (rstar / 8) ^ (1 / 4 : ℝ) / α ≤ s → φ₀ s = 0) ∧
      StrictAntiOn φ₀ (Ioo (-(rstar / 8) ^ (1 / 4 : ℝ) / α)
        ((rstar / 8) ^ (1 / 4 : ℝ) / α))) :
    ∀ s, φ₀ s = 1 → α * s ≤ -(rstar / 8) ^ (1 / 4 : ℝ) := by
  let R : ℝ := (rstar / 8) ^ (1 / 4 : ℝ)
  intro s hsφ
  by_contra hnot
  have hmul : -R < α * s := lt_of_not_ge hnot
  have hsleft : -R / α < s := by
    rw [div_lt_iff₀ hα]
    nlinarith only [hmul]
  by_cases hsright : R / α ≤ s
  · have hzero := hCutoff.2.2.1 s hsright
    norm_num [hsφ] at hzero
  · have hsupper : s < R / α := lt_of_not_ge hsright
    obtain ⟨u, huLower, huUpper⟩ := exists_between hsleft
    have hsI : s ∈ Ioo (-R / α) (R / α) := ⟨hsleft, hsupper⟩
    have huI : u ∈ Ioo (-R / α) (R / α) := ⟨huLower, huUpper.trans hsupper⟩
    have hsCenter : s ∈ {t : ℝ | α ^ 4 * t ^ 4 < rstar / 8} := by
      rw [hIc]
      simpa only [R] using hsI
    have huCenter : u ∈ {t : ℝ | α ^ 4 * t ^ 4 < rstar / 8} := by
      rw [hIc]
      simpa only [R] using huI
    have hStrictCentral : StrictAntiOn φ₀ {t : ℝ | α ^ 4 * t ^ 4 < rstar / 8} := by
      rw [hIc]
      exact hCutoff.2.2.2
    have hstrict : φ₀ s < φ₀ u := hStrictCentral huCenter hsCenter huUpper
    have hupper := (hCutoff.1 u).2
    rw [hsφ] at hstrict
    linarith only [hstrict, hupper]

private theorem cornerRightPlateauBound (rstar α : ℝ) (φ₀ : ℝ → ℝ)
    (hα : 0 < α)
    (hIc : {s : ℝ | α ^ 4 * s ^ 4 < rstar / 8} =
      Ioo (-(rstar / 8) ^ (1 / 4 : ℝ) / α) ((rstar / 8) ^ (1 / 4 : ℝ) / α))
    (hCutoff : (∀ s, φ₀ s ∈ Icc (0 : ℝ) 1) ∧
      (∀ s, s ≤ -(rstar / 8) ^ (1 / 4 : ℝ) / α → φ₀ s = 1) ∧
      (∀ s, (rstar / 8) ^ (1 / 4 : ℝ) / α ≤ s → φ₀ s = 0) ∧
      StrictAntiOn φ₀ (Ioo (-(rstar / 8) ^ (1 / 4 : ℝ) / α)
        ((rstar / 8) ^ (1 / 4 : ℝ) / α))) :
    ∀ s, φ₀ s = 0 → (rstar / 8) ^ (1 / 4 : ℝ) ≤ α * s := by
  let R : ℝ := (rstar / 8) ^ (1 / 4 : ℝ)
  intro s hsφ
  by_contra hnot
  have hmul : α * s < R := lt_of_not_ge hnot
  have hsup : s < R / α := by
    rw [lt_div_iff₀ hα]
    nlinarith only [hmul]
  by_cases hsleft : s ≤ -R / α
  · have hone := hCutoff.2.1 s hsleft
    norm_num [hsφ] at hone
  · have hslower : -R / α < s := lt_of_not_ge hsleft
    obtain ⟨u, huLower, huUpper⟩ := exists_between hsup
    have hsI : s ∈ Ioo (-R / α) (R / α) := ⟨hslower, hsup⟩
    have huI : u ∈ Ioo (-R / α) (R / α) := ⟨hslower.trans huLower, huUpper⟩
    have hsCenter : s ∈ {t : ℝ | α ^ 4 * t ^ 4 < rstar / 8} := by
      rw [hIc]
      simpa only [R] using hsI
    have huCenter : u ∈ {t : ℝ | α ^ 4 * t ^ 4 < rstar / 8} := by
      rw [hIc]
      simpa only [R] using huI
    have hStrictCentral : StrictAntiOn φ₀ {t : ℝ | α ^ 4 * t ^ 4 < rstar / 8} := by
      rw [hIc]
      exact hCutoff.2.2.2
    have hstrict : φ₀ u < φ₀ s := hStrictCentral hsCenter huCenter huLower
    have hlower := (hCutoff.1 u).1
    rw [hsφ] at hstrict
    linarith only [hstrict, hlower]


set_option linter.style.longLine false

/-- The boundary signs step in the proof of Proposition (prop:ek-global-corner-example). -/
theorem boundarySigns (γ rstar α : ℝ) (hγ : 0 < γ) (hrstar : 0 < rstar) (hα : α = Real.sqrt (1 + γ ^ 2) / γ) (hsmall : Real.sqrt (2 * rstar) / γ < (rstar / 8) ^ (1 / 4 : ℝ)) (E : EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] GKEK.Phase 1) (P : GKEK.Chart 1 ≃L[ℝ] GKEK.Phase 1) (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin 1))) (n : GKEK.Phase 1) (φ₀ : ℝ → ℝ) (hChart : @GKEK.DiffChart 1 γ n E P (γ / (1 + γ ^ 2))) (hn : n = GKEK.psNormal γ (EuclideanSpace.single 0 1)) (hCoordinates : ∀ (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)), WithLp.ofLp (P (WithLp.toLp 2 (s, y))).q 0 = (Real.sqrt (1 + γ ^ 2) / γ) * s - (1 / Real.sqrt (1 + γ ^ 2)) * WithLp.ofLp y 0 ∧ WithLp.ofLp (P (WithLp.toLp 2 (s, y))).p 0 = γ * WithLp.ofLp y 0 / Real.sqrt (1 + γ ^ 2)) (hIY : IY = ({s : ℝ | α ^ 4 * s ^ 4 < 4 * rstar}, {y : EuclideanSpace ℝ (Fin 1) | γ ^ 2 * (WithLp.ofLp y 0) ^ 2 / (2 * (1 + γ ^ 2)) < rstar})) (hIc : {s : ℝ | α ^ 4 * s ^ 4 < rstar / 8} = Ioo (-(rstar / 8) ^ (1 / 4 : ℝ) / α) ((rstar / 8) ^ (1 / 4 : ℝ) / α)) (hCutoff : (∀ s, φ₀ s ∈ Icc (0 : ℝ) 1) ∧ (∀ s, s ≤ -(rstar / 8) ^ (1 / 4 : ℝ) / α → φ₀ s = 1) ∧ (∀ s, (rstar / 8) ^ (1 / 4 : ℝ) / α ≤ s → φ₀ s = 0) ∧ StrictAntiOn φ₀ (Ioo (-(rstar / 8) ^ (1 / 4 : ℝ) / α) ((rstar / 8) ^ (1 / 4 : ℝ) / α))) : let N := @GKEK.bridge 1 0 P IY; let Ws := {x : GKEK.Phase 1 | GKEK.ham GKEK.cornerU x < 1 + rstar / 8}; let sOf := fun x : GKEK.Phase 1 => inner ℝ n x; (∀ x ∈ frontier N ∩ Ws, φ₀ (sOf x) = 1 → α * sOf x ≤ -(rstar / 8) ^ (1 / 4 : ℝ)) ∧ (∀ x ∈ frontier N ∩ Ws, φ₀ (sOf x) = 0 → (rstar / 8) ^ (1 / 4 : ℝ) ≤ α * sOf x) ∧ (∀ x ∈ frontier N ∩ Ws, φ₀ (sOf x) = 1 → WithLp.ofLp x.q 0 < 0) ∧ (∀ x ∈ frontier N ∩ Ws, φ₀ (sOf x) = 0 → 0 < WithLp.ofLp x.q 0) := by
  classical
  dsimp only
  have _hnCanonical := hn
  let R : ℝ := (rstar / 8) ^ (1 / 4 : ℝ)
  have hαpos : 0 < α := by
    rw [hα]
    positivity
  have hR : 0 < R := by
    dsimp only [R]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hsmallR : Real.sqrt (2 * rstar) / γ < R := by
    simpa only [R] using hsmall
  have hleft := cornerLeftPlateauBound rstar α φ₀ hαpos hIc hCutoff
  have hright := cornerRightPlateauBound rstar α φ₀ hαpos hIc hCutoff
  have hpoint := cornerBridgeClosureFormula γ rstar α hγ hrstar hα P IY n E
    hChart hCoordinates hIY
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx hφ
    exact hleft (inner ℝ n x) hφ
  · intro x hx hφ
    exact hright (inner ℝ n x) hφ
  · intro x hx hφ
    have hpt := hpoint x (frontier_subset_closure hx.1)
    have hplateau := hleft (inner ℝ n x) hφ
    let b : ℝ := (1 / Real.sqrt (1 + γ ^ 2)) *
      (((WithLp.ofLp (P.symm x)).2).ofLp 0)
    have hb : -b ≤ Real.sqrt (2 * rstar) / γ := by
      dsimp only [b]
      have hfactor : (1 / Real.sqrt (1 + γ ^ 2)) *
          (((WithLp.ofLp (P.symm x)).2).ofLp 0) =
          (((WithLp.ofLp (P.symm x)).2).ofLp 0) / Real.sqrt (1 + γ ^ 2) := by ring
      rw [hfactor]
      exact (neg_le_abs _).trans hpt.1
    have hqle : WithLp.ofLp x.q 0 ≤ -R + Real.sqrt (2 * rstar) / γ := by
      rw [hpt.2]
      dsimp only [R]
      linarith only [hplateau, hb]
    have hright : -R + Real.sqrt (2 * rstar) / γ < 0 := by
      linarith only [hsmallR]
    exact lt_of_le_of_lt hqle hright
  · intro x hx hφ
    have hpt := hpoint x (frontier_subset_closure hx.1)
    have hplateau := hright (inner ℝ n x) hφ
    let b : ℝ := (1 / Real.sqrt (1 + γ ^ 2)) *
      (((WithLp.ofLp (P.symm x)).2).ofLp 0)
    have hb : b ≤ Real.sqrt (2 * rstar) / γ := by
      dsimp only [b]
      have hfactor : (1 / Real.sqrt (1 + γ ^ 2)) *
          (((WithLp.ofLp (P.symm x)).2).ofLp 0) =
          (((WithLp.ofLp (P.symm x)).2).ofLp 0) / Real.sqrt (1 + γ ^ 2) := by ring
      rw [hfactor]
      exact (le_abs_self _).trans hpt.1
    have hqge : R - Real.sqrt (2 * rstar) / γ ≤ WithLp.ofLp x.q 0 := by
      rw [hpt.2]
      dsimp only [R]
      linarith only [hplateau, hb]
    have hleft : 0 < R - Real.sqrt (2 * rstar) / γ := by
      linarith only [hsmallR]
    exact lt_of_lt_of_le hleft hqge

end GKEK.Internal.Examples.Corner
