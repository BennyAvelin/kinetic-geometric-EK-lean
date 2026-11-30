/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.cornerU
public import GeometricKineticEK.Frozen.Defs.Phase_q
public import GeometricKineticEK.Frozen.Defs.Phase_p
public import GeometricKineticEK.Helper.Examples.Power.ShSubsecFlatPowerChart

/-!
# Chart profiles for the global corner example
-/

@[expose] public section

open Filter Set Topology

namespace GKEK.Internal.Examples.Corner

private abbrev CornerTail := EuclideanSpace ℝ (Fin 0)

private def cornerChartLinearMap : GKEK.Pos 1 →ₗ[ℝ] GKEK.Chart 0 where
  toFun q := WithLp.toLp 2 (q.ofLp 0, (0 : CornerTail))
  map_add' q r := by
    apply (WithLp.ext_iff 2).2
    apply Prod.ext
    · simp
    · exact Subsingleton.elim _ _
  map_smul' c q := by
    apply (WithLp.ext_iff 2).2
    apply Prod.ext
    · simp
    · exact Subsingleton.elim _ _

private theorem cornerPosNorm (q : GKEK.Pos 1) : ‖q‖ = |q.ofLp 0| := by
  have hsq := EuclideanSpace.norm_sq_eq q
  rw [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at hsq
  have habs : |q.ofLp 0| ^ 2 = (q.ofLp 0) ^ 2 := sq_abs _
  nlinarith only [hsq, habs, norm_nonneg q, abs_nonneg (q.ofLp 0)]

private def cornerChartLinearIsometry : GKEK.Pos 1 →ₗᵢ[ℝ] GKEK.Chart 0 where
  toLinearMap := cornerChartLinearMap
  norm_map' q := by
    simp [cornerChartLinearMap, cornerPosNorm]

private theorem cornerChartLinearIsometry_surjective :
    Function.Surjective cornerChartLinearIsometry := by
  intro x
  refine ⟨EuclideanSpace.single 0 x.ofLp.1, ?_⟩
  apply (WithLp.ext_iff 2).2
  apply Prod.ext
  · simp [cornerChartLinearIsometry, cornerChartLinearMap]
  · exact Subsingleton.elim _ _

private noncomputable def cornerChartLinearEquiv :
    GKEK.Pos 1 ≃ₗᵢ[ℝ] GKEK.Chart 0 :=
  LinearIsometryEquiv.ofSurjective cornerChartLinearIsometry
    cornerChartLinearIsometry_surjective

private noncomputable def cornerChart : GKEK.Pos 1 ≃ᵃⁱ[ℝ] GKEK.Chart 0 :=
  cornerChartLinearEquiv.toAffineIsometryEquiv

private theorem cornerChart_apply (q : GKEK.Pos 1) :
    WithLp.ofLp (cornerChart q) = (q.ofLp 0, (0 : CornerTail)) := by
  apply Prod.ext
  · simp [cornerChart, cornerChartLinearEquiv, cornerChartLinearIsometry,
      cornerChartLinearMap]
  · exact Subsingleton.elim _ _

private theorem cornerChart_symm_zero : cornerChart.symm 0 = 0 := by
  have hzero : cornerChart 0 = 0 := by
    apply (WithLp.ext_iff 2).2
    apply Prod.ext
    · simp [cornerChart, cornerChartLinearEquiv, cornerChartLinearIsometry,
        cornerChartLinearMap]
    · exact Subsingleton.elim _ _
  apply cornerChart.injective
  simp only [AffineIsometryEquiv.apply_symm_apply]
  rw [hzero]

private theorem cornerChart_dir :
    GKEK.psDir cornerChart = EuclideanSpace.single 0 (1 : ℝ) := by
  apply cornerChart.linearIsometryEquiv.injective
  simp [GKEK.psDir, cornerChart, cornerChartLinearEquiv,
    cornerChartLinearIsometry, cornerChartLinearMap]

private theorem cornerChart_coord (q : GKEK.Pos 1) :
    (WithLp.ofLp (cornerChart.linearIsometryEquiv q)).1 = q.ofLp 0 := by
  simp [cornerChart, cornerChartLinearEquiv, cornerChartLinearIsometry,
    cornerChartLinearMap]

private theorem cornerChart_tail (q : GKEK.Pos 1) :
    (WithLp.ofLp (cornerChart.linearIsometryEquiv q)).2 = 0 := by
  exact Subsingleton.elim _ _

private theorem cornerOpen_isOpen :
    IsOpen {q : GKEK.Pos 1 | -1 < q.ofLp 0 ∧ q.ofLp 0 < 1} := by
  change IsOpen ((fun q : GKEK.Pos 1 => q.ofLp 0) ⁻¹' Set.Ioo (-1 : ℝ) 1)
  have hcoord : Continuous (fun q : GKEK.Pos 1 => q.ofLp 0) := by
    exact continuous_apply 0 |>.comp <|
      (PiLp.lipschitzWith_ofLp 2 _).continuous
  exact isOpen_Ioo.preimage hcoord

private theorem cornerOpen_center :
    cornerChart.symm 0 ∈ {q : GKEK.Pos 1 | -1 < q.ofLp 0 ∧ q.ofLp 0 < 1} := by
  rw [cornerChart_symm_zero]
  simp

private theorem cornerPotential_local :
    EqOn GKEK.cornerU
      (fun q => 1 - |(WithLp.ofLp (cornerChart q)).1| ^ (4 : ℝ))
      {q : GKEK.Pos 1 | -1 < q.ofLp 0 ∧ q.ofLp 0 < 1} := by
  intro q hq
  change |1 - q.ofLp 0 ^ 4| =
    1 - |(WithLp.ofLp (cornerChart q)).1| ^ (4 : ℝ)
  rw [cornerChart_apply]
  change |1 - q.ofLp 0 ^ 4| = 1 - |q.ofLp 0| ^ (4 : ℝ)
  have hqabs : |q.ofLp 0| < 1 := abs_lt.mpr hq
  have hq4Nat : (q.ofLp 0) ^ 4 = |q.ofLp 0| ^ 4 := by
    calc
      (q.ofLp 0) ^ 4 = |(q.ofLp 0) ^ 4| :=
        (abs_of_nonneg (by positivity : 0 ≤ (q.ofLp 0) ^ 4)).symm
      _ = |q.ofLp 0| ^ 4 := abs_pow _ _
  have hq4 : (q.ofLp 0) ^ (4 : ℝ) = |q.ofLp 0| ^ (4 : ℝ) := by
    change (q.ofLp 0) ^ ((4 : ℕ) : ℝ) =
      |q.ofLp 0| ^ ((4 : ℕ) : ℝ)
    rw [Real.rpow_natCast, Real.rpow_natCast]
    exact hq4Nat
  have hbase : 0 ≤ 1 - (q.ofLp 0) ^ 4 := by
    have hlt : (|q.ofLp 0|) ^ 4 ≤ 1 := by
      exact pow_le_one₀ (abs_nonneg _) (le_of_lt hqabs)
    rw [← abs_pow] at hlt
    have hqpow : |(q.ofLp 0) ^ 4| = (q.ofLp 0) ^ 4 :=
      abs_of_nonneg (by positivity)
    rw [hqpow] at hlt
    linarith
  rw [abs_of_nonneg hbase]
  change 1 - (q.ofLp 0) ^ 4 = 1 - |q.ofLp 0| ^ ((4 : ℕ) : ℝ)
  rw [Real.rpow_natCast]
  exact congrArg (fun x : ℝ => 1 - x) hq4Nat

private theorem cornerRpowFour (x : ℝ) : x ^ (4 : ℝ) = x ^ 4 := by
  change x ^ ((4 : ℕ) : ℝ) = x ^ 4
  exact Real.rpow_natCast x 4

private theorem cornerAbsPowFour (x : ℝ) : |x| ^ 4 = x ^ 4 := by
  calc
    |x| ^ 4 = |x ^ 4| := (abs_pow x 4).symm
    _ = x ^ 4 := abs_of_nonneg (by positivity)

private theorem absFourthDiff_le (a b : ℝ) :
    |a ^ 4 - |a - b| ^ 4| ≤ 4 * |b| * (|a| + |b|) ^ 3 := by
  let x := |a|
  let y := |a - b|
  let m := |a| + |b|
  have hx0 : 0 ≤ x := abs_nonneg _
  have hy0 : 0 ≤ y := abs_nonneg _
  have hm0 : 0 ≤ m := by dsimp [m]; positivity
  have hxle : x ≤ m := by dsimp [x, m]; linarith [abs_nonneg b]
  have hyle : y ≤ m := by
    dsimp [y, m]
    simpa using abs_sub_le a 0 b
  have hdiff : |x - y| ≤ |b| := by
    dsimp [x, y]
    simpa [sub_sub] using abs_abs_sub_abs_le_abs_sub a (a - b)
  have hx3 : x ^ 3 ≤ m ^ 3 := pow_le_pow_left₀ hx0 hxle 3
  have hx2y : x ^ 2 * y ≤ m ^ 3 := by
    calc
      x ^ 2 * y ≤ m ^ 2 * y :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hxle 2) hy0
      _ ≤ m ^ 2 * m := mul_le_mul_of_nonneg_left hyle (sq_nonneg m)
      _ = m ^ 3 := by ring
  have hxy2 : x * y ^ 2 ≤ m ^ 3 := by
    calc
      x * y ^ 2 ≤ m * y ^ 2 :=
        mul_le_mul_of_nonneg_right hxle (sq_nonneg y)
      _ ≤ m * m ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hy0 hyle 2) hm0
      _ = m ^ 3 := by ring
  have hy3 : y ^ 3 ≤ m ^ 3 := pow_le_pow_left₀ hy0 hyle 3
  have hpoly : x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3 ≤ 4 * m ^ 3 := by
    linarith only [hx3, hx2y, hxy2, hy3]
  have hpoly0 : 0 ≤ x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3 := by positivity
  have hfactor : x ^ 4 - y ^ 4 =
      (x - y) * (x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3) := by ring
  have habsFactor : |x ^ 4 - y ^ 4| =
      |x - y| * (x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3) := by
    rw [hfactor, abs_mul, abs_of_nonneg hpoly0]
  calc
    |a ^ 4 - |a - b| ^ 4| = |x ^ 4 - y ^ 4| := by
      simp [x, y, cornerAbsPowFour]
    _ = |x - y| * (x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3) := habsFactor
    _ ≤ |b| * (x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3) :=
      mul_le_mul_of_nonneg_right hdiff hpoly0
    _ ≤ |b| * (4 * m ^ 3) := mul_le_mul_of_nonneg_left hpoly (abs_nonneg b)
    _ = 4 * |b| * (|a| + |b|) ^ 3 := by ring

end GKEK.Internal.Examples.Corner

namespace GKEK.Internal.Examples.Corner

/-- The chart profiles step in the proof of Proposition (prop:ek-global-corner-example): the
canonical one dimensional flat-power chart and its quartic corner profiles. -/
theorem chartProfiles (γ : ℝ) (hγ : 0 < γ) :
    let _qa : GKEK.Pos 1 := EuclideanSpace.single 0 (-1)
    let _qb : GKEK.Pos 1 := EuclideanSpace.single 0 1
    let n : GKEK.Phase 1 := GKEK.psNormal γ (EuclideanSpace.single 0 1)
    let L : ℝ := Real.sqrt (1 + γ ^ 2)
    let α : ℝ := L / γ
    let β₀ : ℝ := 1 / L
    let cStar : ℝ := γ ^ 2 / (2 * L ^ 2)
    let O : Set (GKEK.Pos 1) :=
      {q | -1 < WithLp.ofLp q 0 ∧ WithLp.ofLp q 0 < 1}
    ∃ (Ψ : GKEK.Pos 1 ≃ᵃⁱ[ℝ] GKEK.Chart 0)
      (E : EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] GKEK.Phase 1)
      (P : GKEK.Chart 1 ≃L[ℝ] GKEK.Phase 1)
      (r₀ : ℝ) (g : ℝ → ℝ)
      (G : EuclideanSpace ℝ (Fin 1) → ℝ) (ω : ℝ → ℝ),
      GKEK.psDir Ψ = EuclideanSpace.single 0 1 ∧
      Ψ.symm 0 = 0 ∧ IsOpen O ∧ Ψ.symm 0 ∈ O ∧
      EqOn GKEK.cornerU
        (fun q => 1 - |(WithLp.ofLp (Ψ q)).1| ^ (4 : ℝ)) O ∧
      @GKEK.DiffChart 1 γ n E P (γ / (1 + γ ^ 2)) ∧
      (∀ y, E y = (WithLp.ofLp y 0) •
        GKEK.psTransverse γ (EuclideanSpace.single 0 1)) ∧
      (∀ (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)),
        WithLp.ofLp (P (WithLp.toLp 2 (s, y))).q 0 =
          α * s - β₀ * WithLp.ofLp y 0 ∧
        WithLp.ofLp (P (WithLp.toLp 2 (s, y))).p 0 =
          γ * WithLp.ofLp y 0 / L) ∧
      (∀ s, g s = α ^ 4 * s ^ 4) ∧
      (∀ y, G y = cStar * (WithLp.ofLp y 0) ^ 2) ∧
      0 < r₀ ∧ ConvexOn ℝ univ g ∧ ConvexOn ℝ univ G ∧
      (∀ s, 0 ≤ g s) ∧ (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0 ∧
      Bornology.IsBounded {s | g s < r₀} ∧
      Bornology.IsBounded {y | G y < r₀} ∧
      MonotoneOn ω (Icc 0 r₀) ∧
      (∀ t ∈ Icc 0 r₀, 0 ≤ ω t) ∧ ω 0 = 0 ∧
      Tendsto (fun t => ω t / t) (𝓝[>] 0) (𝓝 0) ∧
      (∀ s y, g s < r₀ → G y < r₀ →
        -1 < α * s - β₀ * WithLp.ofLp y 0 ∧
        α * s - β₀ * WithLp.ofLp y 0 < 1 ∧
        (GKEK.Phase.mk (Ψ.symm 0) 0 + P (WithLp.toLp 2 (s, y))).q ∈ O ∧
        GKEK.ham GKEK.cornerU (P (WithLp.toLp 2 (s, y))) =
          1 - g s + G y +
            (g s - |α * s - β₀ * WithLp.ofLp y 0| ^ 4)) ∧
      (∀ s y, g s < r₀ → G y < r₀ →
        |g s - |α * s - β₀ * WithLp.ofLp y 0| ^ 4| ≤
          ω (g s) + ω (G y)) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 r₀, ω t ≤ M * t ^ (5 / 4 : ℝ) := by
  classical
  let Ψ := cornerChart
  have hPower := GKEK.Internal.Examples.Power.powerChart
    (d := 1) (by omega) γ hγ 1 4 (by norm_num) (by norm_num) Ψ
    (fun _ => 0) rfl (Or.inl rfl)
  rcases hPower with ⟨E, P, hDiff, hFrame, hDet, Φ, hΦ, hCoords, hZ, hReg, hHam⟩
  let L : ℝ := Real.sqrt (1 + γ ^ 2)
  let α : ℝ := L / γ
  let β₀ : ℝ := 1 / L
  let cStar : ℝ := γ ^ 2 / (2 * L ^ 2)
  let δ : ℝ := γ / (4 * (1 + γ))
  let r₀ : ℝ := δ ^ 4
  let g : ℝ → ℝ := fun s => α ^ 4 * s ^ 4
  let G : EuclideanSpace ℝ (Fin 1) → ℝ := fun y => cStar * y.ofLp 0 ^ 2
  let C : ℝ := 4 * (Real.sqrt 2 / γ) * (1 + Real.sqrt 2 / γ) ^ 3 *
    (2 : ℝ) ^ (5 / 4 : ℝ)
  let ω : ℝ → ℝ := fun t => C * t ^ (5 / 4 : ℝ)
  have hL : 0 < L := by positivity
  have hα : 0 < α := div_pos hL hγ
  have hβ : 0 < β₀ := by positivity
  have hcStar : 0 < cStar := by positivity
  have hδ : 0 < δ := by positivity
  have hδsmall : δ < 1 / 4 := by
    dsimp [δ]
    have hden : 0 < 1 + γ := by positivity
    have hnum : γ < 1 + γ := by linarith
    have hfrac : γ / (1 + γ) < 1 := (div_lt_one hden).2 hnum
    calc
      γ / (4 * (1 + γ)) = (γ / (1 + γ)) / 4 := by field_simp
      _ < 1 / 4 := (div_lt_div_iff_of_pos_right (by norm_num : 0 < (4 : ℝ))).2 hfrac
  have hr₀ : 0 < r₀ := by positivity
  have hDir : GKEK.psDir Ψ = EuclideanSpace.single 0 (1 : ℝ) := by
    simpa [Ψ] using cornerChart_dir
  have hSymm : Ψ.symm 0 = 0 := by simpa [Ψ] using cornerChart_symm_zero
  have hOpen : IsOpen {q : GKEK.Pos 1 | -1 < q.ofLp 0 ∧ q.ofLp 0 < 1} :=
    cornerOpen_isOpen
  have hCenter : Ψ.symm 0 ∈
      {q : GKEK.Pos 1 | -1 < q.ofLp 0 ∧ q.ofLp 0 < 1} := by
    simpa [Ψ] using cornerOpen_center
  have hLocal : EqOn GKEK.cornerU
      (fun q => 1 - |(WithLp.ofLp (Ψ q)).1| ^ (4 : ℝ))
      {q : GKEK.Pos 1 | -1 < q.ofLp 0 ∧ q.ofLp 0 < 1} := by
    simpa [Ψ] using cornerPotential_local
  have hDiff' : @GKEK.DiffChart 1 γ
      (GKEK.psNormal γ (EuclideanSpace.single 0 (1 : ℝ))) E P
      (γ / (1 + γ ^ 2)) := by
    simpa only [hDir] using hDiff
  have hE : ∀ y : EuclideanSpace ℝ (Fin 1),
      E y = (WithLp.ofLp y 0) •
        GKEK.psTransverse γ (EuclideanSpace.single 0 (1 : ℝ)) := by
    intro y
    have hlast := (hCoords 0 y).2.2.2.2
    simpa [Ψ, hDir] using hlast rfl
  have htransNorm :
      ‖GKEK.psTransverse γ
          (EuclideanSpace.single 0 (1 : ℝ) : GKEK.Pos 1)‖ = 1 := by
    have h := E.norm_map (EuclideanSpace.single 0 (1 : ℝ) : GKEK.Pos 1)
    rw [hE] at h
    simpa using h
  have hinner : ∀ y : EuclideanSpace ℝ (Fin 1),
      inner ℝ (E y) (GKEK.psTransverse γ (EuclideanSpace.single 0 (1 : ℝ))) =
        WithLp.ofLp y 0 := by
    intro y
    rw [hE y, real_inner_smul_left, real_inner_self_eq_norm_sq, htransNorm]
    simp
  have hgProfile : ∀ s : ℝ,
      (GKEK.psProfiles γ 1 4 Ψ (fun _ : EuclideanSpace ℝ (Fin 0) => 0) E).1 s = g s := by
    intro s
    change 1 * (GKEK.psL γ / γ) ^ (4 : ℝ) * |s| ^ (4 : ℝ) = α ^ 4 * s ^ 4
    rw [cornerRpowFour, cornerRpowFour, cornerAbsPowFour]
    simp [GKEK.psL, L, α]
  have hGProfile : ∀ y : EuclideanSpace ℝ (Fin 1),
      (GKEK.psProfiles γ 1 4 Ψ (fun _ : EuclideanSpace ℝ (Fin 0) => 0) E).2 y = G y := by
    intro y
    have hqtail :
        (WithLp.ofLp (Ψ.linearIsometryEquiv (E y).q)).2 = 0 := Subsingleton.elim _ _
    have hptail :
        (WithLp.ofLp (Ψ.linearIsometryEquiv (E y).p)).2 = 0 := Subsingleton.elim _ _
    unfold GKEK.psProfiles
    change γ ^ 2 / (2 * GKEK.psL γ ^ 2) *
        (inner ℝ (E y) (GKEK.psTransverse γ (GKEK.psDir Ψ))) ^ 2 +
        (fun _ : EuclideanSpace ℝ (Fin 0) => 0)
          (WithLp.ofLp (Ψ.linearIsometryEquiv (E y).q)).2 +
        ‖(WithLp.ofLp (Ψ.linearIsometryEquiv (E y).p)).2‖ ^ 2 / 2 = G y
    rw [hDir, hinner y, hqtail, hptail]
    simp [G, cStar, L, GKEK.psL]
  have hPcoords : ∀ (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)),
      (P (WithLp.toLp 2 (s, y))).q.ofLp 0 = α * s - β₀ * y.ofLp 0 ∧
      (P (WithLp.toLp 2 (s, y))).p.ofLp 0 = γ * y.ofLp 0 / L := by
    intro s y
    constructor
    · have hq := (hCoords s y).1
      rw [cornerChart_coord] at hq
      simpa [Ψ, cornerChart_symm_zero, hSymm, hDir, GKEK.Phase.q,
        GKEK.Phase.mk, GKEK.psL, L, α, β₀, hinner,
        div_eq_mul_inv, mul_comm] using hq
    · have hp := (hCoords s y).2.2.1
      rw [cornerChart_coord] at hp
      simpa [Ψ, cornerChart_symm_zero, hSymm, hDir, GKEK.Phase.p,
        GKEK.Phase.mk, GKEK.psL, L, hinner] using hp
  have hC : 0 ≤ C := by positivity
  have hδγ : δ < γ / 4 := by
    dsimp [δ]
    apply (div_lt_div_iff₀ (by positivity : 0 < 4 * (1 + γ))
      (by norm_num : 0 < (4 : ℝ))).2
    nlinarith only [hγ]
  have hδsq : δ ^ 2 < γ ^ 2 / 16 := by
    have h := (sq_lt_sq₀ (le_of_lt hδ) (by positivity : 0 ≤ γ / 4)).2 hδγ
    nlinarith only [h]
  have hcoeff : 2 * δ ^ 2 / γ ^ 2 < 1 / 8 := by
    apply (div_lt_iff₀ (by positivity : 0 < γ ^ 2)).2
    nlinarith only [hδsq]
  have hbetaSq (y : EuclideanSpace ℝ (Fin 1)) :
      (β₀ * y.ofLp 0) ^ 2 = (2 / γ ^ 2) * G y := by
    dsimp [β₀, G, cStar]
    field_simp [ne_of_gt hL, ne_of_gt hγ]
  have hprofileBounds : ∀ (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)),
      g s < r₀ → G y < r₀ →
      |α * s| < δ ∧ |β₀ * y.ofLp 0| < δ / 2 := by
    intro s y hgs hGy
    have hA4 : |α * s| ^ 4 = g s := by
      calc
        |α * s| ^ 4 = |(α * s) ^ 4| := by rw [abs_pow]
        _ = (α * s) ^ 4 := abs_of_nonneg (by positivity)
        _ = α ^ 4 * s ^ 4 := by ring
        _ = g s := rfl
    have hA4lt : |α * s| ^ 4 < δ ^ 4 := by
      change g s < δ ^ 4 at hgs
      rw [← hA4] at hgs
      exact hgs
    have hA2lt : |α * s| ^ 2 < δ ^ 2 := by
      have hpow : (|α * s| ^ 2) ^ 2 < (δ ^ 2) ^ 2 := by
        nlinarith only [hA4lt]
      exact (sq_lt_sq₀ (sq_nonneg _) (sq_nonneg _)).mp hpow
    have hAlT : |α * s| < δ :=
      (sq_lt_sq₀ (abs_nonneg _) (le_of_lt hδ)).mp hA2lt
    have hB2lt : (β₀ * y.ofLp 0) ^ 2 < (δ / 2) ^ 2 := by
      have hG : G y < δ ^ 4 := by change G y < δ ^ 4 at hGy; exact hGy
      have hmul : (2 / γ ^ 2) * G y < (2 / γ ^ 2) * δ ^ 4 :=
        mul_lt_mul_of_pos_left hG (by positivity)
      calc
        (β₀ * y.ofLp 0) ^ 2 = (2 / γ ^ 2) * G y := hbetaSq y
        _ < (2 / γ ^ 2) * δ ^ 4 := hmul
        _ = δ ^ 2 * (2 * δ ^ 2 / γ ^ 2) := by ring
        _ < δ ^ 2 * (1 / 8) := mul_lt_mul_of_pos_left hcoeff (sq_pos_of_pos hδ)
        _ < (δ / 2) ^ 2 := by nlinarith only [sq_pos_of_pos hδ]
    have hBabs : |β₀ * y.ofLp 0| < δ / 2 := by
      have h : |β₀ * y.ofLp 0| ^ 2 < (δ / 2) ^ 2 := by
        simpa only [sq_abs] using hB2lt
      exact (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp h
    exact ⟨hAlT, hBabs⟩
  have hconvG : ConvexOn ℝ Set.univ G := by
    let ev : GKEK.Pos 1 →ₗ[ℝ] ℝ := (EuclideanSpace.proj 0).toLinearMap
    have hsq : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) :=
      Even.convexOn_pow (by norm_num : Even 2)
    have hcomp : ConvexOn ℝ Set.univ (fun y : GKEK.Pos 1 => (ev y) ^ 2) := by
      exact hsq.comp_linearMap ev
    have hscaled := hcomp.smul (le_of_lt hcStar)
    simpa [G, ev] using hscaled
  have hconvGfun : ConvexOn ℝ Set.univ g := by
    have hpow : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 4) :=
      Even.convexOn_pow (by norm_num : Even 4)
    have hscaled := hpow.smul (by positivity : 0 ≤ α ^ 4)
    simpa [g] using hscaled
  have hg0lt : g 0 < r₀ := by simpa [g] using hr₀
  have hG0lt : G (0 : EuclideanSpace ℝ (Fin 1)) < r₀ := by
    simpa [G] using hr₀
  have hboundedG : Bornology.IsBounded {s : ℝ | g s < r₀} := by
    have hball : Bornology.IsBounded (Metric.closedBall (0 : ℝ) (δ / α)) :=
      Metric.isBounded_closedBall
    apply hball.subset
    intro s hs
    rw [Metric.mem_closedBall]
    have hAs := (hprofileBounds s 0 hs hG0lt).1
    rw [abs_mul, abs_of_pos hα] at hAs
    have hradius : |s| < δ / α := by
      apply (lt_div_iff₀ hα).2
      nlinarith only [hAs]
    simpa [Real.dist_eq] using le_of_lt hradius
  have hboundedGtrans : Bornology.IsBounded
      {y : EuclideanSpace ℝ (Fin 1) | G y < r₀} := by
    have hball : Bornology.IsBounded
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (δ / (2 * β₀))) :=
      Metric.isBounded_closedBall
    apply hball.subset
    intro y hy
    rw [Metric.mem_closedBall]
    have hBy := (hprofileBounds 0 y hg0lt hy).2
    rw [abs_mul, abs_of_pos hβ] at hBy
    have hradius : |y.ofLp 0| < δ / (2 * β₀) := by
      apply (lt_div_iff₀ (mul_pos (by norm_num) hβ)).2
      nlinarith only [hBy]
    simpa [dist_eq_norm, cornerPosNorm] using le_of_lt hradius
  have hωmono : MonotoneOn ω (Icc 0 r₀) := by
    intro x hx y hy hxy
    dsimp [ω]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx.1 hxy (by norm_num : 0 ≤ (5 / 4 : ℝ))) hC
  have hωnonneg : ∀ t ∈ Icc 0 r₀, 0 ≤ ω t := by
    intro t ht
    dsimp [ω]
    exact mul_nonneg hC (Real.rpow_nonneg ht.1 _)
  have hωzero : ω 0 = 0 := by simp [ω]
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hωquot : Tendsto (fun t => ω t / t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hpow := hid.rpow_const_nhds_zero (by norm_num : 0 < (1 / 4 : ℝ))
    have hscaled : Tendsto (fun t => C * t ^ (1 / 4 : ℝ))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hpow.const_mul C
    apply Filter.Tendsto.congr' _ hscaled
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htpos : 0 < t := ht
    have hratio : t ^ (5 / 4 : ℝ) / t = t ^ (1 / 4 : ℝ) := by
      calc
        t ^ (5 / 4 : ℝ) / t = t ^ (5 / 4 : ℝ) / t ^ (1 : ℝ) :=
          congrArg (fun x : ℝ => t ^ (5 / 4 : ℝ) / x) (Real.rpow_one t).symm
        _ = t ^ ((5 / 4 : ℝ) - 1) := (Real.rpow_sub htpos _ _).symm
        _ = t ^ (1 / 4 : ℝ) := by congr 1; norm_num
    dsimp [ω]
    rw [mul_div_assoc, hratio]
  dsimp only
  refine ⟨Ψ, E, P, r₀, g, G, ω, ?_⟩
  refine ⟨hDir, ?_⟩
  refine ⟨hSymm, ?_⟩
  refine ⟨hOpen, ?_⟩
  refine ⟨hCenter, ?_⟩
  refine ⟨hLocal, ?_⟩
  refine ⟨hDiff', ?_⟩
  refine ⟨hE, ?_⟩
  refine ⟨hPcoords, ?_⟩
  refine ⟨?_, ?_⟩
  · intro s
    rfl
  refine ⟨?_, ?_⟩
  · intro y
    rfl
  refine ⟨hr₀, ?_⟩
  refine ⟨hconvGfun, ?_⟩
  refine ⟨hconvG, ?_⟩
  refine ⟨?_, ?_⟩
  · intro s
    positivity
  refine ⟨?_, ?_⟩
  · intro y
    positivity
  refine ⟨?_, ?_⟩
  · simp [g]
  refine ⟨?_, ?_⟩
  · simp [G]
  refine ⟨hboundedG, ?_⟩
  refine ⟨hboundedGtrans, ?_⟩
  refine ⟨hωmono, ?_⟩
  refine ⟨hωnonneg, ?_⟩
  refine ⟨hωzero, ?_⟩
  refine ⟨hωquot, ?_⟩
  refine ⟨?_, ?_⟩
  · intro s y hgs hGy
    let a : ℝ := α * s
    let b : ℝ := β₀ * y.ofLp 0
    have hsmall := hprofileBounds s y hgs hGy
    have habs : |a - b| < 1 := by
      have htriangle : |a - b| ≤ |a| + |b| := by
        dsimp [a, b]
        simpa using abs_sub_le (α * s) 0 (β₀ * y.ofLp 0)
      have hsum : |a| + |b| < δ + δ / 2 := add_lt_add hsmall.1 hsmall.2
      have hδone : δ + δ / 2 < 1 := by nlinarith only [hδsmall]
      exact lt_of_le_of_lt htriangle (lt_trans hsum hδone)
    have hinterval := abs_lt.mp habs
    have hqcoord := (hPcoords s y).1
    have hmem : (GKEK.Phase.mk (Ψ.symm 0) 0 + P (WithLp.toLp 2 (s, y))).q ∈
        {q : GKEK.Pos 1 | -1 < q.ofLp 0 ∧ q.ofLp 0 < 1} := by
      have hadd : GKEK.Phase.mk (Ψ.symm 0) 0 + P (WithLp.toLp 2 (s, y)) =
          P (WithLp.toLp 2 (s, y)) := by simp [hSymm, GKEK.Phase.mk]
      rw [hadd]
      change -1 < (P (WithLp.toLp 2 (s, y))).q.ofLp 0 ∧
        (P (WithLp.toLp 2 (s, y))).q.ofLp 0 < 1
      rw [hqcoord]
      exact hinterval
    have hU : EqOn GKEK.cornerU
        (fun q => 1 - 1 * |(Ψ q).ofLp.1| ^ (4 : ℝ) + 0)
        {q : GKEK.Pos 1 | -1 < q.ofLp 0 ∧ q.ofLp 0 < 1} := by
      intro q hq
      simpa using hLocal (x := q) hq
    have hham := hHam GKEK.cornerU 1
      {q : GKEK.Pos 1 | -1 < q.ofLp 0 ∧ q.ofLp 0 < 1}
      hOpen hCenter hU s y hmem
    have hadd : GKEK.Phase.mk (Ψ.symm 0) 0 + P (WithLp.toLp 2 (s, y)) =
        P (WithLp.toLp 2 (s, y)) := by simp [hSymm, GKEK.Phase.mk]
    rw [hadd] at hham
    rw [hgProfile s, hGProfile y] at hham
    have hinner' : inner ℝ (E y)
        (GKEK.psTransverse γ (GKEK.psDir Ψ)) = y.ofLp 0 := by
      simpa [hDir] using hinner y
    dsimp only [] at hham
    rw [hinner'] at hham
    refine ⟨?_, ?_⟩
    · simpa [a, b, L, α, β₀] using hinterval.1
    refine ⟨?_, ?_⟩
    · simpa [a, b, L, α, β₀] using hinterval.2
    refine ⟨hmem, ?_⟩
    simpa [GKEK.psL, L, α, β₀, g, cornerAbsPowFour] using hham
  refine ⟨?_, ?_⟩
  · intro s y hgs hGy
    let a : ℝ := α * s
    let b : ℝ := β₀ * y.ofLp 0
    let ρ : ℝ := g s + G y
    let u : ℝ := ρ ^ (1 / 4 : ℝ)
    let c : ℝ := Real.sqrt 2 / γ
    have hg0 : 0 ≤ g s := by positivity
    have hG0 : 0 ≤ G y := by positivity
    have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
    have hr₀small : r₀ < 1 / 2 := by
      calc
        r₀ = δ ^ 4 := rfl
        _ < (1 / 4 : ℝ) ^ 4 :=
          pow_lt_pow_left₀ hδsmall (le_of_lt hδ) (by norm_num : 4 ≠ 0)
        _ < 1 / 2 := by norm_num
    have hρlt : ρ < 1 := by
      dsimp [ρ]
      linarith only [hgs, hGy, hr₀small]
    have hρle : ρ ≤ 1 := le_of_lt hρlt
    have hA4 : |a| ^ 4 = g s := by
      calc
        |a| ^ 4 = a ^ 4 := cornerAbsPowFour a
        _ = α ^ 4 * s ^ 4 := by dsimp [a]; ring
        _ = g s := rfl
    have hB2 : |b| ^ 2 = c ^ 2 * G y := by
      rw [sq_abs, hbetaSq y]
      dsimp [c]
      rw [div_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    have hcsq : c ^ 2 = 2 / γ ^ 2 := by
      dsimp [c]
      rw [div_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    have hc0 : 0 ≤ c := by positivity
    have hu0 : 0 ≤ u := by dsimp [u]; exact Real.rpow_nonneg hρ0 _
    have hu4 : u ^ 4 = ρ := by
      dsimp [u]
      calc
        (ρ ^ (1 / 4 : ℝ)) ^ 4 = (ρ ^ (1 / 4 : ℝ)) ^ (4 : ℝ) :=
          (Real.rpow_natCast _ 4).symm
        _ = ρ ^ ((1 / 4 : ℝ) * 4) := (Real.rpow_mul hρ0 _ _).symm
        _ = ρ := by rw [show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one]
    have huHalf : ρ ^ (1 / 2 : ℝ) = u ^ 2 := by
      dsimp [u]
      rw [show (1 / 2 : ℝ) = (1 / 4 : ℝ) * 2 by norm_num,
        Real.rpow_mul hρ0 (1 / 4 : ℝ) 2]
      exact Real.rpow_natCast _ 2
    have hu5 : u ^ 5 = ρ ^ (5 / 4 : ℝ) := by
      dsimp [u]
      calc
        (ρ ^ (1 / 4 : ℝ)) ^ 5 = (ρ ^ (1 / 4 : ℝ)) ^ (5 : ℝ) :=
          (Real.rpow_natCast _ 5).symm
        _ = ρ ^ ((1 / 4 : ℝ) * 5) := (Real.rpow_mul hρ0 _ _).symm
        _ = ρ ^ (5 / 4 : ℝ) := by congr 1; norm_num
    have huLe1 : u ≤ 1 := by
      dsimp [u]
      have h := Real.rpow_le_rpow hρ0 hρle (by norm_num : 0 ≤ (1 / 4 : ℝ))
      simpa using h
    have hu2Le : u ^ 2 ≤ u := by nlinarith only [hu0, huLe1]
    have hAle : |a| ≤ u := by
      have hA4le : |a| ^ 4 ≤ u ^ 4 := by rw [hu4]; rw [hA4]; dsimp [ρ]; linarith
      have hA2le : (|a| ^ 2) ^ 2 ≤ (u ^ 2) ^ 2 := by nlinarith only [hA4le]
      have hA2 : |a| ^ 2 ≤ u ^ 2 :=
        (sq_le_sq₀ (sq_nonneg _) (sq_nonneg _)).mp hA2le
      exact (sq_le_sq₀ (abs_nonneg a) hu0).mp hA2
    have hGle : G y ≤ ρ := by dsimp [ρ]; linarith
    have hB2le : |b| ^ 2 ≤ (c * u ^ 2) ^ 2 := by
      calc
        |b| ^ 2 = c ^ 2 * G y := hB2
        _ ≤ c ^ 2 * ρ := mul_le_mul_of_nonneg_left hGle (sq_nonneg c)
        _ = (c * u ^ 2) ^ 2 := by rw [← hu4]; ring
    have hBle : |b| ≤ c * u ^ 2 :=
      (sq_le_sq₀ (abs_nonneg b) (by positivity)).mp hB2le
    have hm0 : 0 ≤ |a| + |b| := by positivity
    have hMle : |a| + |b| ≤ (1 + c) * u := by
      calc
        |a| + |b| ≤ u + c * u ^ 2 := add_le_add hAle hBle
        _ ≤ u + c * u := add_le_add le_rfl (mul_le_mul_of_nonneg_left hu2Le hc0)
        _ = (1 + c) * u := by ring
    have hm3 : (|a| + |b|) ^ 3 ≤ ((1 + c) * u) ^ 3 :=
      pow_le_pow_left₀ hm0 hMle 3
    have hcoef : 4 * |b| ≤ 4 * (c * u ^ 2) :=
      mul_le_mul_of_nonneg_left hBle (by norm_num)
    have hquartic := absFourthDiff_le a b
    have herror : |a ^ 4 - |a - b| ^ 4| ≤
        (4 * c * (1 + c) ^ 3) * ρ ^ (5 / 4 : ℝ) := by
      calc
        |a ^ 4 - |a - b| ^ 4| ≤ 4 * |b| * (|a| + |b|) ^ 3 := hquartic
        _ ≤ 4 * |b| * ((1 + c) * u) ^ 3 :=
          mul_le_mul_of_nonneg_left hm3 (by positivity)
        _ ≤ 4 * (c * u ^ 2) * ((1 + c) * u) ^ 3 :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = (4 * c * (1 + c) ^ 3) * u ^ 5 := by ring
        _ = (4 * c * (1 + c) ^ 3) * ρ ^ (5 / 4 : ℝ) := by rw [hu5]
    let m := max (g s) (G y)
    have hmmax0 : 0 ≤ m := by dsimp [m]; exact le_trans hg0 (le_max_left _ _)
    have hρmax : ρ ≤ 2 * m := by
      have hgmax : g s ≤ m := le_max_left _ _
      have hGmax : G y ≤ m := le_max_right _ _
      dsimp [ρ]
      linarith
    have hmaxpow : m ^ (5 / 4 : ℝ) ≤ g s ^ (5 / 4 : ℝ) + G y ^ (5 / 4 : ℝ) := by
      dsimp [m]
      by_cases h : g s ≤ G y
      · rw [max_eq_right h]
        nlinarith only [Real.rpow_nonneg hg0 (5 / 4 : ℝ)]
      · rw [max_eq_left (le_of_lt (lt_of_not_ge h))]
        have hnonneg := Real.rpow_nonneg hG0 (5 / 4 : ℝ)
        nlinarith only [hnonneg]
    have hsumPow : ρ ^ (5 / 4 : ℝ) ≤
        2 ^ (5 / 4 : ℝ) *
          (g s ^ (5 / 4 : ℝ) + G y ^ (5 / 4 : ℝ)) := by
      calc
        ρ ^ (5 / 4 : ℝ) ≤ (2 * m) ^ (5 / 4 : ℝ) :=
          Real.rpow_le_rpow hρ0 hρmax (by norm_num : 0 ≤ (5 / 4 : ℝ))
        _ = 2 ^ (5 / 4 : ℝ) * m ^ (5 / 4 : ℝ) :=
          Real.mul_rpow (by norm_num) hmmax0
        _ ≤ 2 ^ (5 / 4 : ℝ) *
            (g s ^ (5 / 4 : ℝ) + G y ^ (5 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hmaxpow
            (Real.rpow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) _)
    have hK0 : 0 ≤ 4 * c * (1 + c) ^ 3 := by positivity
    calc
      |g s - |α * s - β₀ * y.ofLp 0| ^ 4| = |a ^ 4 - |a - b| ^ 4| := by
        have haEq : g s = a ^ 4 := by
          calc
            g s = |a| ^ 4 := hA4.symm
            _ = a ^ 4 := cornerAbsPowFour a
        rw [haEq]
      _ ≤ (4 * c * (1 + c) ^ 3) * ρ ^ (5 / 4 : ℝ) := herror
      _ ≤ (4 * c * (1 + c) ^ 3) *
          (2 ^ (5 / 4 : ℝ) *
            (g s ^ (5 / 4 : ℝ) + G y ^ (5 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hsumPow hK0
      _ = ω (g s) + ω (G y) := by
        dsimp [ω, C, c]
        ring
  refine ⟨C, hC, ?_⟩
  intro t ht
  simp [ω]

end GKEK.Internal.Examples.Corner

end
