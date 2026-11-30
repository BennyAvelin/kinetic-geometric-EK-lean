/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleChartProfiles
public import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleComponents
public import GeometricKineticEK.Helper.Assembly.EqEkNeck
public import GeometricKineticEK.Frozen.Defs.DiffProfiles

/-!
# End-face connections for the global corner example
-/

@[expose] public section

open Set Topology

namespace GKEK.Internal.Examples.Corner

private theorem cornerFourthPowerOrder {x R : ℝ} (hx : 0 ≤ x) (hR : 0 < R) :
    x ^ 4 < R ^ 4 ↔ x < R := by
  constructor
  · intro h
    by_contra hnot
    have hRx : R ≤ x := le_of_not_gt hnot
    have hfactor : x ^ 4 - R ^ 4 = (x - R) * (x + R) * (x ^ 2 + R ^ 2) := by ring
    have hnonneg : 0 ≤ (x - R) * (x + R) * (x ^ 2 + R ^ 2) := by
      apply mul_nonneg
      · exact mul_nonneg (sub_nonneg.mpr hRx) (by positivity)
      · positivity
    have hdiff : 0 ≤ x ^ 4 - R ^ 4 := by rw [hfactor]; exact hnonneg
    linarith only [h, hdiff]
  · intro h
    have hfactor : R ^ 4 - x ^ 4 = (R - x) * (R + x) * (R ^ 2 + x ^ 2) := by ring
    have hsum : 0 < R + x := by linarith only [hR, hx]
    have hsquares : 0 < R ^ 2 + x ^ 2 := by positivity
    rw [← sub_pos, hfactor]
    exact mul_pos (mul_pos (sub_pos.mpr h) hsum) hsquares

private theorem cornerQuarticSublevel (α rs : ℝ) (hα : 0 < α) (hrs : 0 < rs) :
    {s : ℝ | α ^ 4 * s ^ 4 < 4 * rs} =
      Set.Ioo (-((4 * rs) ^ (1 / 4 : ℝ)) / α) ((4 * rs) ^ (1 / 4 : ℝ) / α) := by
  let R : ℝ := (4 * rs) ^ (1 / 4 : ℝ)
  have hR : 0 < R := by
    dsimp [R]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hR4 : R ^ 4 = 4 * rs := by
    dsimp [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 4 * rs)]
    norm_num
  have hprod (s : ℝ) : (α * |s|) ^ 4 = α ^ 4 * s ^ 4 := by
    calc
      (α * |s|) ^ 4 = α ^ 4 * |s| ^ 4 := by rw [mul_pow]
      _ = α ^ 4 * |s ^ 4| := by rw [abs_pow]
      _ = α ^ 4 * s ^ 4 := by rw [abs_of_nonneg (by positivity)]
  have hscale (s : ℝ) : α * |s| < R ↔ |s| < R / α := by
    rw [lt_div_iff₀ hα]
    constructor <;> intro h <;> nlinarith only [h]
  ext s
  change α ^ 4 * s ^ 4 < 4 * rs ↔ -R / α < s ∧ s < R / α
  constructor
  · intro hs
    have hpower : (α * |s|) ^ 4 < R ^ 4 := by rw [hprod, hR4]; exact hs
    have habs : |s| < R / α := (hscale s).mp ((cornerFourthPowerOrder (by positivity) hR).mp hpower)
    have habs' : -(R / α) < s ∧ s < R / α := abs_lt.mp habs
    have hneg : -(R / α) = -R / α := by ring
    rw [hneg] at habs'
    exact habs'
  · intro hs
    have hneg : -(R / α) = -R / α := by ring
    rw [← hneg] at hs
    have habs : |s| < R / α := abs_lt.mpr hs
    have hpower : (α * |s|) ^ 4 < R ^ 4 :=
      (cornerFourthPowerOrder (by positivity) hR).mpr ((hscale s).mpr habs)
    rw [hprod, hR4] at hpower
    exact hpower

private theorem cornerClosureProfileBound (γ rs : ℝ) (G : EuclideanSpace ℝ (Fin 1) → ℝ)
    (hG : ∀ y, G y = γ ^ 2 / (2 * (1 + γ ^ 2)) * (WithLp.ofLp y 0) ^ 2)
    (y : EuclideanSpace ℝ (Fin 1))
    (hy : y ∈ closure {y | G y < rs}) : G y ≤ rs := by
  have hcoord : Continuous (fun y : EuclideanSpace ℝ (Fin 1) => WithLp.ofLp y 0) := by
    exact continuous_apply 0 |>.comp (PiLp.lipschitzWith_ofLp 2 _).continuous
  have hclosed : IsClosed
      {y : EuclideanSpace ℝ (Fin 1) |
        γ ^ 2 / (2 * (1 + γ ^ 2)) * (WithLp.ofLp y 0) ^ 2 ≤ rs} := by
    exact isClosed_le (continuous_const.mul (hcoord.pow 2)) continuous_const
  have hsub : {y : EuclideanSpace ℝ (Fin 1) | G y < rs} ⊆
      {y | γ ^ 2 / (2 * (1 + γ ^ 2)) * (WithLp.ofLp y 0) ^ 2 ≤ rs} := by
    intro y hy
    change G y < rs at hy
    change γ ^ 2 / (2 * (1 + γ ^ 2)) * (WithLp.ofLp y 0) ^ 2 ≤ rs
    rw [hG y] at hy
    exact le_of_lt hy
  have hy' := closure_minimal hsub hclosed hy
  rw [hG y]
  exact hy'

private theorem cornerTransverseBound (γ rs : ℝ) (hγ : 0 < γ) (hrs : 0 < rs)
    (y : EuclideanSpace ℝ (Fin 1))
    (hquad : γ ^ 2 / (2 * (1 + γ ^ 2)) * (WithLp.ofLp y 0) ^ 2 ≤ rs) :
    |WithLp.ofLp y 0 / Real.sqrt (1 + γ ^ 2)| ≤ Real.sqrt (2 * rs) / γ := by
  have hγsq : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ.ne'
  have hmul := mul_le_mul_of_nonneg_left hquad (by positivity : 0 ≤ 2 / γ ^ 2)
  have hleft :
      (2 / γ ^ 2) * (γ ^ 2 / (2 * (1 + γ ^ 2)) * (WithLp.ofLp y 0) ^ 2) =
        (WithLp.ofLp y 0) ^ 2 / (1 + γ ^ 2) := by
    field_simp [hγsq]
  have hright : (2 / γ ^ 2) * rs = 2 * rs / γ ^ 2 := by ring
  rw [hleft, hright] at hmul
  have hdivsq : (WithLp.ofLp y 0 / Real.sqrt (1 + γ ^ 2)) ^ 2 =
      (WithLp.ofLp y 0) ^ 2 / (1 + γ ^ 2) := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
  have hbsq : (Real.sqrt (2 * rs) / γ) ^ 2 = 2 * rs / γ ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * rs)]
  have hsq : (WithLp.ofLp y 0 / Real.sqrt (1 + γ ^ 2)) ^ 2 ≤
      (Real.sqrt (2 * rs) / γ) ^ 2 := by
    rw [hdivsq, hbsq]
    exact hmul
  have hb : 0 ≤ Real.sqrt (2 * rs) / γ := by positivity
  exact abs_le_of_sq_le_sq hsq hb

private theorem cornerRootPerturbationSmall (γ rs : ℝ) (hγ : 0 < γ) (hrs : 0 < rs)
    (hrsγ : rs < γ ^ 4) : Real.sqrt (2 * rs) / γ < (4 * rs) ^ (1 / 4 : ℝ) := by
  let R : ℝ := (4 * rs) ^ (1 / 4 : ℝ)
  let B : ℝ := Real.sqrt (2 * rs) / γ
  have hR : 0 < R := by
    dsimp [R]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hR4 : R ^ 4 = 4 * rs := by
    dsimp [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 4 * rs)]
    norm_num
  have hrsSq : rs ^ 2 < rs * γ ^ 4 := by
    calc
      rs ^ 2 = rs * rs := by ring
      _ < rs * γ ^ 4 := mul_lt_mul_of_pos_left hrsγ hrs
  have hquot : 4 * rs ^ 2 / γ ^ 4 < 4 * rs := by
    apply (div_lt_iff₀ (by positivity : 0 < γ ^ 4)).2
    nlinarith only [hrsSq]
  have hsqrt4 : Real.sqrt (2 * rs) ^ 4 = (2 * rs) ^ 2 := by
    calc
      Real.sqrt (2 * rs) ^ 4 = (Real.sqrt (2 * rs) ^ 2) ^ 2 := by ring
      _ = (2 * rs) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
  have hB4 : B ^ 4 = 4 * rs ^ 2 / γ ^ 4 := by
    dsimp [B]
    rw [div_pow, hsqrt4]
    ring
  have hBlt : B ^ 4 < R ^ 4 := by rw [hB4, hR4]; exact hquot
  have hBR : B < R := (cornerFourthPowerOrder (by positivity) hR).mp hBlt
  exact hBR

private theorem cornerEndLevels (α rs : ℝ) (hα : 0 < α) (hrs : 0 < rs) :
    α ^ 4 * (-((4 * rs) ^ (1 / 4 : ℝ)) / α) ^ 4 = 4 * rs ∧
      α ^ 4 * ((4 * rs) ^ (1 / 4 : ℝ) / α) ^ 4 = 4 * rs := by
  let R : ℝ := (4 * rs) ^ (1 / 4 : ℝ)
  have hR4 : R ^ 4 = 4 * rs := by
    dsimp [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 4 * rs)]
    norm_num
  constructor
  · calc
      α ^ 4 * (-((4 * rs) ^ (1 / 4 : ℝ)) / α) ^ 4 = R ^ 4 := by
        field_simp [hα.ne']
        rfl
      _ = 4 * rs := hR4
  · calc
      α ^ 4 * ((4 * rs) ^ (1 / 4 : ℝ) / α) ^ 4 = R ^ 4 := by
        field_simp [hα.ne']
        rfl
      _ = 4 * rs := hR4

private theorem cornerEndFaceSigns (γ rs α : ℝ) (hγ : 0 < γ) (hrs : 0 < rs)
    (hα : 0 < α) (hrsγ : rs < γ ^ 4) (P : GKEK.Chart 1 ≃L[ℝ] GKEK.Phase 1)
    (hPq : ∀ (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)),
      WithLp.ofLp (P (WithLp.toLp 2 (s, y))).q 0 =
        α * s - (1 / Real.sqrt (1 + γ ^ 2)) * WithLp.ofLp y 0)
    (G : EuclideanSpace ℝ (Fin 1) → ℝ)
    (hG : ∀ y, G y = γ ^ 2 / (2 * (1 + γ ^ 2)) * (WithLp.ofLp y 0) ^ 2)
    (y : EuclideanSpace ℝ (Fin 1)) (hy : y ∈ closure {y | G y < rs}) :
    WithLp.ofLp (P (WithLp.toLp 2 (-((4 * rs) ^ (1 / 4 : ℝ)) / α, y))).q 0 < 0 ∧
      0 < WithLp.ofLp (P (WithLp.toLp 2 ((4 * rs) ^ (1 / 4 : ℝ) / α, y))).q 0 := by
  let R : ℝ := (4 * rs) ^ (1 / 4 : ℝ)
  let sm : ℝ := -R / α
  let sp : ℝ := R / α
  let p : ℝ := (1 / Real.sqrt (1 + γ ^ 2)) * WithLp.ofLp y 0
  have hR : 0 < R := by
    dsimp [R]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hBlt : Real.sqrt (2 * rs) / γ < R := by
    simpa [R] using cornerRootPerturbationSmall γ rs hγ hrs hrsγ
  have hGy := cornerClosureProfileBound γ rs G hG y hy
  have hquad : γ ^ 2 / (2 * (1 + γ ^ 2)) * (WithLp.ofLp y 0) ^ 2 ≤ rs := by
    rw [← hG y]
    exact hGy
  have hpbound : |p| ≤ Real.sqrt (2 * rs) / γ := by
    have h := cornerTransverseBound γ rs hγ hrs y hquad
    have hpEq : p = WithLp.ofLp y 0 / Real.sqrt (1 + γ ^ 2) := by
      dsimp [p]
      ring
    rw [hpEq]
    exact h
  have hαsm : α * sm = -R := by
    dsimp [sm]
    field_simp [hα.ne']
  have hαsp : α * sp = R := by
    dsimp [sp]
    field_simp [hα.ne']
  have hsmq : α * sm - p < 0 := by
    rw [hαsm]
    have hp' : |p| < R := lt_of_le_of_lt hpbound hBlt
    linarith only [neg_abs_le p, hp']
  have hspq : 0 < α * sp - p := by
    rw [hαsp]
    have hp' : p < R := (le_abs_self p).trans_lt (lt_of_le_of_lt hpbound hBlt)
    linarith only [hp']
  constructor
  · simpa only [sm] using (show
      WithLp.ofLp (P (WithLp.toLp 2 (sm, y))).q 0 < 0 by rw [hPq sm y]; exact hsmq)
  · simpa only [sp] using (show
      0 < WithLp.ofLp (P (WithLp.toLp 2 (sp, y))).q 0 by rw [hPq sp y]; exact hspq)

private theorem cornerDiffProfilesFaceData (rs r₀ : ℝ) (P : GKEK.Chart 1 ≃L[ℝ] GKEK.Phase 1)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin 1) → ℝ) (ω : ℝ → ℝ)
    (hprof : @GKEK.DiffProfiles 1 GKEK.cornerU 0 P 1 rs
      ({s | g s < 4 * rs}, {y | G y < rs}) r₀ g G ω) :
    4 * rs < r₀ ∧
      (∀ s y, g s < r₀ → G y < r₀ →
        |GKEK.ham GKEK.cornerU (P (WithLp.toLp 2 (s, y))) - (1 - g s + G y)| ≤
          ω (g s) + ω (G y)) ∧
      (∀ t ∈ Icc (0 : ℝ) (4 * rs), ω t ≤ t / 8) := by
  rcases hprof with ⟨_, _, _, _, _, _, _, _, _, hprof⟩
  rcases hprof with ⟨_, _, _, _, _, hrem, hprof⟩
  rcases hprof with ⟨_, hprof⟩
  rcases hprof with ⟨h4r, hprof⟩
  rcases hprof with ⟨hmod, _⟩
  have hrem' : ∀ s y, g s < r₀ → G y < r₀ →
      |GKEK.ham GKEK.cornerU (P (WithLp.toLp 2 (s, y))) - (1 - g s + G y)| ≤
        ω (g s) + ω (G y) := by
    simpa only [zero_add] using hrem
  exact ⟨h4r, hrem', hmod⟩

private theorem cornerEndFaceEnergy (γ rs r₀ rs₀ : ℝ) (P : GKEK.Chart 1 ≃L[ℝ] GKEK.Phase 1)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin 1) → ℝ) (ω : ℝ → ℝ)
    (hG : ∀ y, G y = γ ^ 2 / (2 * (1 + γ ^ 2)) * (WithLp.ofLp y 0) ^ 2)
    (hProfiles : ∀ r, 0 < r → r ≤ rs₀ →
      @GKEK.DiffProfiles 1 GKEK.cornerU 0 P 1 r
        ({s | g s < 4 * r}, {y | G y < r}) r₀ g G ω)
    (hrs : 0 < rs) (hrsle : rs ≤ rs₀)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)) (hs : g s = 4 * rs)
    (hy : y ∈ closure {y | G y < rs}) :
    GKEK.ham GKEK.cornerU (P (WithLp.toLp 2 (s, y))) ≤ 1 - 19 * rs / 8 := by
  have hprof := hProfiles rs hrs hrsle
  obtain ⟨h4r, hrem, hmod⟩ := cornerDiffProfilesFaceData rs r₀ P g G ω hprof
  have hGy := cornerClosureProfileBound γ rs G hG y hy
  have hGy0 : 0 ≤ G y := by
    rw [hG y]
    positivity
  have hgs : g s < r₀ := by rw [hs]; exact h4r
  have hrsr₀ : rs < r₀ := by
    have hrs4 : rs ≤ 4 * rs := by linarith only [show 0 < rs by positivity]
    exact lt_of_le_of_lt hrs4 h4r
  have hGylt : G y < r₀ := lt_of_le_of_lt hGy hrsr₀
  have herr := hrem s y hgs hGylt
  have hgsIcc : g s ∈ Icc (0 : ℝ) (4 * rs) := by
    rw [hs]
    exact ⟨by positivity, le_rfl⟩
  have hGyIcc : G y ∈ Icc (0 : ℝ) (4 * rs) := by
    have hrs4 : rs ≤ 4 * rs := by linarith only [show 0 < rs by positivity]
    exact ⟨hGy0, hGy.trans hrs4⟩
  have hωsum : ω (g s) + ω (G y) ≤ rs / 2 + rs / 8 := by
    calc
      ω (g s) + ω (G y) ≤ g s / 8 + G y / 8 := add_le_add (hmod _ hgsIcc) (hmod _ hGyIcc)
      _ ≤ rs / 2 + rs / 8 := by rw [hs]; linarith only [hGy]
  have hupper :
      GKEK.ham GKEK.cornerU (P (WithLp.toLp 2 (s, y))) ≤
        1 - g s + G y + ω (g s) + ω (G y) := by
    have h := (abs_le.mp herr).2
    linarith only [h]
  have hupper' :
      GKEK.ham GKEK.cornerU (P (WithLp.toLp 2 (s, y))) ≤
        1 - g s + G y + rs / 2 + rs / 8 := by
    linarith only [hupper, hωsum]
  rw [hs] at hupper'
  linarith only [hupper', hGy]

private theorem cornerNegativeEndFaceComponent (γ rs r₀ rs₀ α : ℝ)
    (hγ : 0 < γ) (hrs : 0 < rs) (hrsHalf : rs < 1 / 2) (hα : 0 < α)
    (hrsγ : rs < γ ^ 4) (hrsle : rs ≤ rs₀)
    (P : GKEK.Chart 1 ≃L[ℝ] GKEK.Phase 1) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin 1) → ℝ) (ω : ℝ → ℝ)
    (hPq : ∀ (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)),
      WithLp.ofLp (P (WithLp.toLp 2 (s, y))).q 0 =
        α * s - (1 / Real.sqrt (1 + γ ^ 2)) * WithLp.ofLp y 0)
    (hg : ∀ s, g s = α ^ 4 * s ^ 4)
    (hG : ∀ y, G y = γ ^ 2 / (2 * (1 + γ ^ 2)) * (WithLp.ofLp y 0) ^ 2)
    (hProfiles : ∀ r, 0 < r → r ≤ rs₀ →
      @GKEK.DiffProfiles 1 GKEK.cornerU 0 P 1 r
        ({s | g s < 4 * r}, {y | G y < r}) r₀ g G ω)
    (y : EuclideanSpace ℝ (Fin 1)) (hy : y ∈ closure {y | G y < rs}) :
    P (WithLp.toLp 2 (-((4 * rs) ^ (1 / 4 : ℝ)) / α, y)) ∈
      connectedComponentIn {x | GKEK.ham GKEK.cornerU x < 1 - 2 * rs}
        (GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0) := by
  let sm : ℝ := -((4 * rs) ^ (1 / 4 : ℝ)) / α
  have hs : g sm = 4 * rs := by
    rw [hg sm]
    exact (cornerEndLevels α rs hα hrs).1
  have hsign := (cornerEndFaceSigns γ rs α hγ hrs hα hrsγ P hPq G hG y hy).1
  have henergy := cornerEndFaceEnergy γ rs r₀ rs₀ P g G ω hG hProfiles hrs hrsle
    sm y hs hy
  have henergyLt :
      GKEK.ham GKEK.cornerU (P (WithLp.toLp 2 (sm, y))) < 1 - 2 * rs :=
    lt_of_le_of_lt henergy (by linarith only [hrs])
  have hLamPos : 0 < 1 - 2 * rs := by linarith only [hrsHalf]
  have hLamLtOne : 1 - 2 * rs < 1 := by linarith only [hrs]
  rcases components (1 - 2 * rs) hLamPos hLamLtOne with
    ⟨_, _, hcenterNeg, _, _, hcomponentNeg, _, _⟩
  have hcenterNeg' :
      GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0 ∈
        {x | GKEK.ham GKEK.cornerU x < 1 - 2 * rs ∧ WithLp.ofLp x.q 0 < 0} := by
    change GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0 ∈
      {x | GKEK.ham GKEK.cornerU x < 1 - 2 * rs ∧ WithLp.ofLp x.q 0 < 0} at hcenterNeg
    exact hcenterNeg
  have hcomponentCenter := hcomponentNeg
    (GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0) hcenterNeg'
  rw [hcomponentCenter]
  exact ⟨henergyLt, hsign⟩

private theorem cornerPositiveEndFaceComponent (γ rs r₀ rs₀ α : ℝ)
    (hγ : 0 < γ) (hrs : 0 < rs) (hrsHalf : rs < 1 / 2) (hα : 0 < α)
    (hrsγ : rs < γ ^ 4) (hrsle : rs ≤ rs₀)
    (P : GKEK.Chart 1 ≃L[ℝ] GKEK.Phase 1) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin 1) → ℝ) (ω : ℝ → ℝ)
    (hPq : ∀ (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)),
      WithLp.ofLp (P (WithLp.toLp 2 (s, y))).q 0 =
        α * s - (1 / Real.sqrt (1 + γ ^ 2)) * WithLp.ofLp y 0)
    (hg : ∀ s, g s = α ^ 4 * s ^ 4)
    (hG : ∀ y, G y = γ ^ 2 / (2 * (1 + γ ^ 2)) * (WithLp.ofLp y 0) ^ 2)
    (hProfiles : ∀ r, 0 < r → r ≤ rs₀ →
      @GKEK.DiffProfiles 1 GKEK.cornerU 0 P 1 r
        ({s | g s < 4 * r}, {y | G y < r}) r₀ g G ω)
    (y : EuclideanSpace ℝ (Fin 1)) (hy : y ∈ closure {y | G y < rs}) :
    P (WithLp.toLp 2 ((4 * rs) ^ (1 / 4 : ℝ) / α, y)) ∈
      connectedComponentIn {x | GKEK.ham GKEK.cornerU x < 1 - 2 * rs}
        (GKEK.Phase.mk (EuclideanSpace.single 0 1) 0) := by
  let sp : ℝ := (4 * rs) ^ (1 / 4 : ℝ) / α
  have hs : g sp = 4 * rs := by
    rw [hg sp]
    exact (cornerEndLevels α rs hα hrs).2
  have hsign := (cornerEndFaceSigns γ rs α hγ hrs hα hrsγ P hPq G hG y hy).2
  have henergy := cornerEndFaceEnergy γ rs r₀ rs₀ P g G ω hG hProfiles hrs hrsle
    sp y hs hy
  have henergyLt :
      GKEK.ham GKEK.cornerU (P (WithLp.toLp 2 (sp, y))) < 1 - 2 * rs :=
    lt_of_le_of_lt henergy (by linarith only [hrs])
  have hLamPos : 0 < 1 - 2 * rs := by linarith only [hrsHalf]
  have hLamLtOne : 1 - 2 * rs < 1 := by linarith only [hrs]
  rcases components (1 - 2 * rs) hLamPos hLamLtOne with
    ⟨_, _, _, hcenterPos, _, _, hcomponentPos, _⟩
  have hcenterPos' :
      GKEK.Phase.mk (EuclideanSpace.single 0 1) 0 ∈
        {x | GKEK.ham GKEK.cornerU x < 1 - 2 * rs ∧ 0 < WithLp.ofLp x.q 0} := by
    change GKEK.Phase.mk (EuclideanSpace.single 0 1) 0 ∈
      {x | GKEK.ham GKEK.cornerU x < 1 - 2 * rs ∧ 0 < WithLp.ofLp x.q 0} at hcenterPos
    exact hcenterPos
  have hcomponentCenter := hcomponentPos
    (GKEK.Phase.mk (EuclideanSpace.single 0 1) 0) hcenterPos'
  rw [hcomponentCenter]
  exact ⟨henergyLt, hsign⟩

/-- The connection step in the proof of Proposition (prop:ek-global-corner-example): the two closed
end faces lie in the corresponding sublevel components at every sufficiently small bridge scale. -/
theorem connection (γ : ℝ) (hγ : 0 < γ) (rs₀ r₀ α : ℝ) (hrs₀ : 0 < rs₀) (hα : 0 < α)
    (P : GKEK.Chart 1 ≃L[ℝ] GKEK.Phase 1) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin 1) → ℝ) (ω : ℝ → ℝ)
    (hPq : ∀ (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)),
      WithLp.ofLp (P (WithLp.toLp 2 (s, y))).q 0 =
        α * s - (1 / Real.sqrt (1 + γ ^ 2)) * WithLp.ofLp y 0)
    (_hPp : ∀ (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)),
      WithLp.ofLp (P (WithLp.toLp 2 (s, y))).p 0 =
        γ * WithLp.ofLp y 0 / Real.sqrt (1 + γ ^ 2))
    (hg : ∀ s, g s = α ^ 4 * s ^ 4)
    (hG : ∀ y, G y = γ ^ 2 / (2 * (1 + γ ^ 2)) * (WithLp.ofLp y 0) ^ 2)
    (hProfiles : ∀ rs, 0 < rs → rs ≤ rs₀ →
      @GKEK.DiffProfiles 1 GKEK.cornerU 0 P 1 rs
        ({s | g s < 4 * rs}, {y | G y < rs}) r₀ g G ω) :
    ∃ rs₁, 0 < rs₁ ∧ rs₁ ≤ rs₀ ∧ ∀ rs, 0 < rs → rs ≤ rs₁ →
      let sm := -((4 * rs) ^ (1 / 4 : ℝ)) / α
      let sp := ((4 * rs) ^ (1 / 4 : ℝ)) / α
      let I := ({s : ℝ | g s < 4 * rs}, {y : EuclideanSpace ℝ (Fin 1) | G y < rs})
      let Y := {y : EuclideanSpace ℝ (Fin 1) | G y < rs}
      let Fm := (fun c : GKEK.Chart 1 => P c) ''
        (WithLp.toLp 2 '' ({sm} ×ˢ closure Y))
      let Fp := (fun c : GKEK.Chart 1 => P c) ''
        (WithLp.toLp 2 '' ({sp} ×ˢ closure Y))
      0 < 1 - 2 * rs ∧ I.1 = Ioo sm sp ∧ sm < 0 ∧ 0 < sp ∧
        (∀ x ∈ Fm, WithLp.ofLp x.q 0 < 0) ∧
        (∀ x ∈ Fp, 0 < WithLp.ofLp x.q 0) ∧
        (∀ x ∈ Fm, GKEK.ham GKEK.cornerU x ≤ 1 - 19 * rs / 8) ∧
        (∀ x ∈ Fp, GKEK.ham GKEK.cornerU x ≤ 1 - 19 * rs / 8) ∧
        Fm ⊆ connectedComponentIn {x | GKEK.ham GKEK.cornerU x < 1 - 2 * rs}
          (GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0) ∧
        Fp ⊆ connectedComponentIn {x | GKEK.ham GKEK.cornerU x < 1 - 2 * rs}
          (GKEK.Phase.mk (EuclideanSpace.single 0 1) 0) := by
  let rs₁ := min rs₀ (min (γ ^ 4 / 2) (1 / 4))
  have hrs₁ : 0 < rs₁ := by
    dsimp [rs₁]
    exact lt_min hrs₀ (lt_min (by positivity) (by norm_num))
  have hrs₁le : rs₁ ≤ rs₀ := by dsimp [rs₁]; exact min_le_left _ _
  have hrs₁γ : rs₁ ≤ γ ^ 4 / 2 := by
    dsimp [rs₁]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hrs₁half : rs₁ ≤ 1 / 4 := by
    dsimp [rs₁]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨rs₁, hrs₁, hrs₁le, ?_⟩
  intro rs hrs hrsle
  dsimp only
  let R : ℝ := (4 * rs) ^ (1 / 4 : ℝ)
  let sm : ℝ := -((4 * rs) ^ (1 / 4 : ℝ)) / α
  let sp : ℝ := ((4 * rs) ^ (1 / 4 : ℝ)) / α
  let Y : Set (EuclideanSpace ℝ (Fin 1)) := {y | G y < rs}
  let Fm : Set (GKEK.Phase 1) :=
    (fun c : GKEK.Chart 1 => P c) '' (WithLp.toLp 2 '' ({sm} ×ˢ closure Y))
  let Fp : Set (GKEK.Phase 1) :=
    (fun c : GKEK.Chart 1 => P c) '' (WithLp.toLp 2 '' ({sp} ×ˢ closure Y))
  have hsmallγ : rs < γ ^ 4 := by
    have hγ4 : 0 < γ ^ 4 := by positivity
    exact lt_of_le_of_lt (le_trans hrsle hrs₁γ) (by linarith only [hγ4])
  have hsmallhalf : rs < 1 / 2 := by
    have : rs ≤ 1 / 4 := le_trans hrsle hrs₁half
    linarith only [this]
  have hLamPos : 0 < 1 - 2 * rs := by linarith only [hsmallhalf]
  have hR : 0 < R := by
    dsimp [R]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hsm : sm < 0 := by
    have hratio : 0 < R / α := div_pos hR hα
    have hsmEq : sm = -(R / α) := by dsimp [sm, R]; ring
    rw [hsmEq]
    linarith only [hratio]
  have hsp : 0 < sp := by
    have hratio : 0 < R / α := div_pos hR hα
    have hspEq : sp = R / α := by dsimp [sp, R]
    exact hspEq ▸ hratio
  have hInterval : {s : ℝ | g s < 4 * rs} = Ioo sm sp := by
    calc
      {s : ℝ | g s < 4 * rs} = {s | α ^ 4 * s ^ 4 < 4 * rs} := by
        ext s
        simp only [Set.mem_ofPred_eq, hg]
      _ = Ioo sm sp := by
        simpa only [sm, sp] using cornerQuarticSublevel α rs hα hrs
  have hlevels := cornerEndLevels α rs hα hrs
  have hrsle₀ : rs ≤ rs₀ := le_trans hrsle hrs₁le
  refine ⟨hLamPos, ?_, hsm, hsp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hInterval
  · intro x hx
    change x ∈ Fm at hx
    rcases hx with ⟨c, hc, rfl⟩
    rcases hc with ⟨⟨s, y⟩, hsy, rfl⟩
    rcases Set.mem_prod.mp hsy with ⟨hs, hy⟩
    have hs' : s = sm := Set.mem_singleton_iff.mp hs
    subst s
    exact (cornerEndFaceSigns γ rs α hγ hrs hα hsmallγ P hPq G hG y hy).1
  · intro x hx
    change x ∈ Fp at hx
    rcases hx with ⟨c, hc, rfl⟩
    rcases hc with ⟨⟨s, y⟩, hsy, rfl⟩
    rcases Set.mem_prod.mp hsy with ⟨hs, hy⟩
    have hs' : s = sp := Set.mem_singleton_iff.mp hs
    subst s
    exact (cornerEndFaceSigns γ rs α hγ hrs hα hsmallγ P hPq G hG y hy).2
  · intro x hx
    change x ∈ Fm at hx
    rcases hx with ⟨c, hc, rfl⟩
    rcases hc with ⟨⟨s, y⟩, hsy, rfl⟩
    rcases Set.mem_prod.mp hsy with ⟨hs, hy⟩
    have hs' : s = sm := Set.mem_singleton_iff.mp hs
    subst s
    have hgs : g sm = 4 * rs := by rw [hg sm]; exact hlevels.1
    exact cornerEndFaceEnergy γ rs r₀ rs₀ P g G ω hG hProfiles hrs hrsle₀ sm y hgs hy
  · intro x hx
    change x ∈ Fp at hx
    rcases hx with ⟨c, hc, rfl⟩
    rcases hc with ⟨⟨s, y⟩, hsy, rfl⟩
    rcases Set.mem_prod.mp hsy with ⟨hs, hy⟩
    have hs' : s = sp := Set.mem_singleton_iff.mp hs
    subst s
    have hgs : g sp = 4 * rs := by rw [hg sp]; exact hlevels.2
    exact cornerEndFaceEnergy γ rs r₀ rs₀ P g G ω hG hProfiles hrs hrsle₀ sp y hgs hy
  · intro x hx
    change x ∈ Fm at hx
    rcases hx with ⟨c, hc, rfl⟩
    rcases hc with ⟨⟨s, y⟩, hsy, rfl⟩
    rcases Set.mem_prod.mp hsy with ⟨hs, hy⟩
    have hs' : s = sm := Set.mem_singleton_iff.mp hs
    subst s
    exact cornerNegativeEndFaceComponent γ rs r₀ rs₀ α hγ hrs hsmallhalf hα hsmallγ
      hrsle₀ P g G ω hPq hg hG hProfiles y hy
  · intro x hx
    change x ∈ Fp at hx
    rcases hx with ⟨c, hc, rfl⟩
    rcases hc with ⟨⟨s, y⟩, hsy, rfl⟩
    rcases Set.mem_prod.mp hsy with ⟨hs, hy⟩
    have hs' : s = sp := Set.mem_singleton_iff.mp hs
    subst s
    exact cornerPositiveEndFaceComponent γ rs r₀ rs₀ α hγ hrs hsmallhalf hα hsmallγ
      hrsle₀ P g G ω hPq hg hG hProfiles y hy

end GKEK.Internal.Examples.Corner

end
