/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.ShLemCurveFrictionBaseline
public import GeometricKineticEK.Helper.Cusp.ShLemCurveThermalCorrection

/-!
# Thermal centerline of a positive cusp profile

Equation (sh:eq:curve), with. -/

@[expose] public noncomputable section

open Filter Set Topology ODE
open scoped NNReal

namespace GKEK.Internal.Cusp

private def cuspThermalClip (x : ℝ) : ℝ := min (max x 0) 1

private def cuspThermalField (p : ℝ → ℝ) (ε γ : ℝ) (t x : ℝ) : ℝ :=
  let d := cuspThermalClip x
  let r := Real.sqrt (p t ^ 2 + 2 * d)
  γ * (ε / r - (r - p t))

private theorem cuspThermalClip_lipschitz : LipschitzWith 1 cuspThermalClip := by
  change LipschitzWith 1 (fun x : ℝ => min (max x 0) 1)
  exact (LipschitzWith.id.max_const (0 : ℝ)).min_const (1 : ℝ)

private theorem cuspThermalField_lipschitz (p ε γ r : ℝ)
    (hp : r ≤ p) (hr : 0 < r) (hε : 0 < ε) (hγ : 0 < γ) :
    LipschitzWith (γ * (ε / r ^ 3 + 1 / r)).toNNReal
      (fun x => cuspThermalField (fun _ => p) ε γ 0 x) := by
  have hp0 : 0 ≤ p := le_trans (le_of_lt hr) hp
  have hclipLip := cuspThermalClip_lipschitz
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let a := Real.sqrt (p ^ 2 + 2 * cuspThermalClip x)
  let b := Real.sqrt (p ^ 2 + 2 * cuspThermalClip y)
  have hclipx0 : 0 ≤ cuspThermalClip x := by
    dsimp [cuspThermalClip]
    positivity
  have hclipy0 : 0 ≤ cuspThermalClip y := by
    dsimp [cuspThermalClip]
    positivity
  have hclipx1 : cuspThermalClip x ≤ 1 := by
    dsimp [cuspThermalClip]
    exact min_le_right _ _
  have hclipy1 : cuspThermalClip y ≤ 1 := by
    dsimp [cuspThermalClip]
    exact min_le_right _ _
  have haSq : a ^ 2 = p ^ 2 + 2 * cuspThermalClip x :=
    Real.sq_sqrt (by positivity)
  have hbSq : b ^ 2 = p ^ 2 + 2 * cuspThermalClip y :=
    Real.sq_sqrt (by positivity)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hap : p ≤ a := by
    calc
      p = Real.sqrt (p ^ 2) := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hp0]
      _ ≤ a := Real.sqrt_le_sqrt (by nlinarith [hclipx0])
  have hbp : p ≤ b := by
    calc
      p = Real.sqrt (p ^ 2) := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hp0]
      _ ≤ b := Real.sqrt_le_sqrt (by nlinarith [hclipy0])
  have hrootSq : a ^ 2 - b ^ 2 =
      2 * (cuspThermalClip x - cuspThermalClip y) := by rw [haSq, hbSq]; ring
  have hrootAbsProd : |a - b| * (a + b) =
      |2 * (cuspThermalClip x - cuspThermalClip y)| := by
    calc
      |a - b| * (a + b) = |(a - b) * (a + b)| := by
        rw [abs_mul, abs_of_nonneg (by linarith [hap, hbp] : 0 ≤ a + b)]
      _ = |2 * (cuspThermalClip x - cuspThermalClip y)| := by
        congr 1
        nlinarith [hrootSq]
  have hclipDist : |cuspThermalClip x - cuspThermalClip y| ≤ |x - y| := by
    have h := hclipLip.dist_le_mul x y
    simpa [Real.dist_eq] using h
  have hrootDist : |a - b| ≤ |x - y| / r := by
    apply (le_div_iff₀ hr).2
    have hsum : 2 * r ≤ a + b := by nlinarith [hap, hbp, hr]
    have hmul := mul_le_mul_of_nonneg_left hsum (abs_nonneg (a - b))
    rw [hrootAbsProd] at hmul
    have hclip' : |2 * (cuspThermalClip x - cuspThermalClip y)| ≤ 2 * |x - y| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left hclipDist (by norm_num)
    nlinarith
  have hrap : r ≤ a := le_trans hp hap
  have hrbp : r ≤ b := le_trans hp hbp
  have hapos : 0 < a := lt_of_lt_of_le hr hrap
  have hbpos : 0 < b := lt_of_lt_of_le hr hrbp
  have hab : r ^ 2 ≤ a * b := by
    rw [pow_two]
    calc
      r * r ≤ a * r := mul_le_mul_of_nonneg_right hrap hr.le
      _ ≤ a * b := mul_le_mul_of_nonneg_left hrbp (le_trans (le_of_lt hr) hrap)
  have habpos : 0 < a * b := mul_pos hapos hbpos
  have hinvEq : |ε / a - ε / b| = ε * |a - b| / (a * b) := by
    have hval : ε / a - ε / b = ε * (b - a) / (a * b) := by
      field_simp [ne_of_gt hapos, ne_of_gt hbpos]
    rw [hval, abs_div, abs_mul, abs_of_pos hε, abs_of_pos habpos, abs_sub_comm]
  have hinvDist : |ε / a - ε / b| ≤ ε / r ^ 3 * |x - y| := by
    rw [hinvEq]
    calc
      ε * |a - b| / (a * b) ≤ ε * |a - b| / r ^ 2 := by
        apply div_le_div_of_nonneg_left
        · positivity
        · positivity
        · exact hab
      _ = ε / r ^ 2 * |a - b| := by ring
      _ ≤ ε / r ^ 2 * (|x - y| / r) :=
        mul_le_mul_of_nonneg_left hrootDist (by positivity)
      _ = ε / r ^ 3 * |x - y| := by field_simp [ne_of_gt hr]
  have hdiff : |(ε / a - ε / b) - (a - b)| ≤
      (ε / r ^ 3 + 1 / r) * |x - y| := by
    calc
      |(ε / a - ε / b) - (a - b)| ≤ |ε / a - ε / b| + |a - b| := abs_sub _ _
      _ ≤ ε / r ^ 3 * |x - y| + |x - y| / r := add_le_add hinvDist hrootDist
      _ = (ε / r ^ 3 + 1 / r) * |x - y| := by ring
  have hcoeff : 0 < γ * (ε / r ^ 3 + 1 / r) := by positivity
  have hfield : |cuspThermalField (fun _ => p) ε γ 0 x -
      cuspThermalField (fun _ => p) ε γ 0 y| ≤
        γ * (ε / r ^ 3 + 1 / r) * |x - y| := by
    change |γ * (ε / a - (a - p)) - γ * (ε / b - (b - p))| ≤ _
    rw [show γ * (ε / a - (a - p)) - γ * (ε / b - (b - p)) =
      γ * ((ε / a - ε / b) - (a - b)) by ring]
    rw [abs_mul, abs_of_pos hγ]
    calc
      γ * |(ε / a - ε / b) - (a - b)| ≤
          γ * ((ε / r ^ 3 + 1 / r) * |x - y|) :=
        mul_le_mul_of_nonneg_left hdiff hγ.le
      _ = γ * (ε / r ^ 3 + 1 / r) * |x - y| := by ring
  rw [Real.dist_eq, Real.dist_eq]
  change |cuspThermalField (fun _ => p) ε γ 0 x -
      cuspThermalField (fun _ => p) ε γ 0 y| ≤
        ((γ * (ε / r ^ 3 + 1 / r)).toNNReal : ℝ) * |x - y|
  rw [Real.coe_toNNReal _ hcoeff.le]
  exact hfield

private theorem cuspThermalPL (p : ℝ → ℝ) (hpcont : Continuous p)
    (ε γ δ r : ℝ) (hε : 0 < ε) (hγ : 0 < γ)
    (hδ : 0 < δ) (hr : 0 < r) (hpr : ∀ t, r ≤ p t) :
    ∃ D : ℝ → ℝ, D 0 = 0 ∧
      ∀ t ∈ Icc (-1 : ℝ) (δ + 1),
        HasDerivWithinAt D (cuspThermalField p ε γ t (D t))
          (Icc (-1 : ℝ) (δ + 1)) t := by
  let T : Set ℝ := Icc (-1 : ℝ) (δ + 1)
  let speed : ℝ := γ * (ε / r + Real.sqrt 2)
  let radius : ℝ := speed * (δ + 1) + 1
  have htime : -1 < δ + 1 := by linarith
  have hzeroT : (0 : ℝ) ∈ T := by
    simp only [T, mem_Icc]
    constructor <;> linarith
  have hspeed : 0 < speed := by dsimp [speed]; positivity
  have hradius : 0 < radius := by dsimp [radius]; positivity
  let t₀ : Icc (-1 : ℝ) (δ + 1) := ⟨0, hzeroT⟩
  let a : ℝ≥0 := ⟨radius, le_of_lt hradius⟩
  let L : ℝ≥0 := ⟨speed, le_of_lt hspeed⟩
  let K : ℝ≥0 := (γ * (ε / r ^ 3 + 1 / r)).toNNReal
  have hfieldLip : ∀ t, LipschitzWith K (cuspThermalField p ε γ t) := by
    intro t
    change LipschitzWith K (fun x => cuspThermalField (fun _ => p t) ε γ 0 x)
    simpa [K] using
      cuspThermalField_lipschitz (p t) ε γ r (hpr t) hr hε hγ
  have hPL : IsPicardLindelof (fun t x => cuspThermalField p ε γ t x)
      t₀ 0 a 0 L K := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      exact LipschitzOnWith.of_dist_le_mul
        (fun y _ z _ => (hfieldLip t).dist_le_mul y z)
    · intro x hx
      let d : ℝ := cuspThermalClip x
      have hrad : Continuous (fun t : ℝ => p t ^ 2 + 2 * d) := by fun_prop
      have hroot : Continuous (fun t : ℝ => Real.sqrt (p t ^ 2 + 2 * d)) :=
        Real.continuous_sqrt.comp hrad
      have hrootpos (t : ℝ) : 0 < Real.sqrt (p t ^ 2 + 2 * d) := by
        apply Real.sqrt_pos.2
        have hp := hpr t
        have hd : 0 ≤ d := by dsimp [d, cuspThermalClip]; positivity
        nlinarith
      have hinv : Continuous (fun t : ℝ => ε / Real.sqrt (p t ^ 2 + 2 * d)) :=
        continuous_const.div₀ hroot (fun t => (hrootpos t).ne')
      have hgap : Continuous (fun t : ℝ => Real.sqrt (p t ^ 2 + 2 * d) - p t) := by
        fun_prop
      have hfield : Continuous (fun t : ℝ =>
          γ * (ε / Real.sqrt (p t ^ 2 + 2 * d) -
            (Real.sqrt (p t ^ 2 + 2 * d) - p t))) :=
        continuous_const.mul (hinv.sub hgap)
      change ContinuousOn (fun t : ℝ =>
        γ * (ε / Real.sqrt (p t ^ 2 + 2 * cuspThermalClip x) -
          (Real.sqrt (p t ^ 2 + 2 * cuspThermalClip x) - p t))) T
      simpa [d, cuspThermalField] using hfield.continuousOn.mono (Set.subset_univ T)
    · intro t ht x hx
      have hrootpos : 0 < Real.sqrt (p t ^ 2 + 2 * cuspThermalClip x) := by
        apply Real.sqrt_pos.2
        have hp0 : 0 < p t := lt_of_lt_of_le hr (hpr t)
        have hclip0 : 0 ≤ cuspThermalClip x := by
          dsimp [cuspThermalClip]
          positivity
        nlinarith [sq_pos_of_pos hp0]
      have hpbase : p t ≤ Real.sqrt (p t ^ 2 + 2 * cuspThermalClip x) := by
        calc
          p t = Real.sqrt ((p t) ^ 2) := by
            rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (le_trans (le_of_lt hr) (hpr t))]
          _ ≤ Real.sqrt (p t ^ 2 + 2 * cuspThermalClip x) :=
            Real.sqrt_le_sqrt (by
              have hclip0 : 0 ≤ cuspThermalClip x := by
                dsimp [cuspThermalClip]
                positivity
              nlinarith)
      have hclip1 : cuspThermalClip x ≤ 1 := by
        dsimp [cuspThermalClip]
        exact min_le_right _ _
      have hclip0 : 0 ≤ cuspThermalClip x := by
        dsimp [cuspThermalClip]
        positivity
      have hrootUpper : Real.sqrt (p t ^ 2 + 2 * cuspThermalClip x) - p t ≤ Real.sqrt 2 := by
        have hp0 : 0 ≤ p t := le_trans (le_of_lt hr) (hpr t)
        have hsqrt2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
        have hrad : (Real.sqrt (p t ^ 2 + 2 * cuspThermalClip x)) ^ 2 =
            p t ^ 2 + 2 * cuspThermalClip x := Real.sq_sqrt (by nlinarith [sq_nonneg (p t)])
        have hcross : 0 ≤ p t * Real.sqrt 2 := mul_nonneg hp0 hsqrt2
        have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hupperSq : (Real.sqrt (p t ^ 2 + 2 * cuspThermalClip x)) ^ 2 ≤
            (p t + Real.sqrt 2) ^ 2 := by
          calc
            (Real.sqrt (p t ^ 2 + 2 * cuspThermalClip x)) ^ 2 ≤ p t ^ 2 + 2 := by
              nlinarith [hrad, hclip1]
            _ ≤ (p t + Real.sqrt 2) ^ 2 := by nlinarith [hsq2, hcross]
        have hupper := (sq_le_sq₀ hrootpos.le (by positivity)).mp hupperSq
        linarith
      have hinv : 0 < ε / Real.sqrt (p t ^ 2 + 2 * cuspThermalClip x) :=
        div_pos hε hrootpos
      have hinvBound : ε / Real.sqrt (p t ^ 2 + 2 * cuspThermalClip x) ≤ ε / r :=
        div_le_div_of_nonneg_left (by positivity) hr (le_trans (hpr t) hpbase)
      have hfieldAbs : |cuspThermalField p ε γ t x| ≤ speed := by
        rw [cuspThermalField, abs_mul, abs_of_pos hγ]
        have hrootGap : 0 ≤ Real.sqrt (p t ^ 2 + 2 * cuspThermalClip x) - p t := by linarith
        calc
          γ * |ε / Real.sqrt (p t ^ 2 + 2 * cuspThermalClip x) -
              (Real.sqrt (p t ^ 2 + 2 * cuspThermalClip x) - p t)|
              ≤ γ * (|ε / Real.sqrt (p t ^ 2 + 2 * cuspThermalClip x)| +
                |Real.sqrt (p t ^ 2 + 2 * cuspThermalClip x) - p t|) := by
                  gcongr
                  exact abs_sub _ _
          _ ≤ γ * (ε / r + Real.sqrt 2) := by
            gcongr
            · rw [abs_of_nonneg (le_of_lt hinv)]
              exact hinvBound
            · rw [abs_of_nonneg hrootGap]
              exact hrootUpper
          _ = speed := rfl
      change ‖cuspThermalField p ε γ t x‖ ≤ speed
      rw [Real.norm_eq_abs]
      exact hfieldAbs
    · change (L : ℝ) * max ((δ + 1) - (t₀ : ℝ)) ((t₀ : ℝ) - (-1)) ≤ (a : ℝ) - 0
      rw [show (t₀ : ℝ) = 0 by rfl]
      simp only [sub_zero, zero_sub]
      norm_num only [neg_neg] at *
      have hmax : max (δ + 1) 1 = δ + 1 := max_eq_left (by linarith)
      change speed * max (δ + 1) 1 ≤ radius
      dsimp [radius]
      rw [hmax]
      exact le_add_of_nonneg_right (by norm_num)
  obtain ⟨D, hD0, hDderiv⟩ :=
    IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀ hPL
  refine ⟨D, ?_, ?_⟩
  · simpa [t₀] using hD0
  · exact hDderiv


private theorem cuspThermalInvBound {ε c : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hc : 0 < c) : ε / Real.sqrt (c * ε) ≤ 1 / Real.sqrt c := by
  have hsε : Real.sqrt ε ≤ 1 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by simpa using hε1⟩
  have hεroot : ε ≤ Real.sqrt ε := by
    have hs := Real.sq_sqrt hε.le
    have hs0 : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg _
    nlinarith [hs, hs0, hsε]
  have hrootmul : Real.sqrt (c * ε) = Real.sqrt c * Real.sqrt ε :=
    Real.sqrt_mul hc.le ε
  rw [hrootmul]
  apply (div_le_div_iff₀ (mul_pos (Real.sqrt_pos.2 hc) (Real.sqrt_pos.2 hε))
    (Real.sqrt_pos.2 hc)).2
  simpa [mul_comm] using mul_le_mul_of_nonneg_left hεroot (Real.sqrt_nonneg c)

private theorem cuspThermalRootGap {p d : ℝ} (hp : 0 ≤ p)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    0 ≤ Real.sqrt (p ^ 2 + 2 * d) - p ∧
      Real.sqrt (p ^ 2 + 2 * d) - p ≤ Real.sqrt 2 := by
  have hrootpos : 0 ≤ Real.sqrt (p ^ 2 + 2 * d) := Real.sqrt_nonneg _
  have hrootSq : (Real.sqrt (p ^ 2 + 2 * d)) ^ 2 = p ^ 2 + 2 * d :=
    Real.sq_sqrt (by positivity)
  have hrootLower : p ≤ Real.sqrt (p ^ 2 + 2 * d) := by
    calc
      p = Real.sqrt (p ^ 2) := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hp]
      _ ≤ Real.sqrt (p ^ 2 + 2 * d) := Real.sqrt_le_sqrt (by nlinarith [hd])
  have hrootUpperSq : (Real.sqrt (p ^ 2 + 2 * d)) ^ 2 ≤ (p + Real.sqrt 2) ^ 2 := by
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [hrootSq, Real.sqrt_nonneg 2, h2]
  have hrootUpper := (sq_le_sq₀ hrootpos (by positivity)).mp hrootUpperSq
  exact ⟨by linarith, by linarith⟩

private theorem cuspThermalDifference (f E0 : ℝ → ℝ) (ε γ δ c : ℝ)
    (hf : Continuous f) (hE0cont : ContinuousOn E0 (Icc 0 δ))
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hγ : 0 < γ) (hδ : 0 < δ) (hc : 0 < c)
    (hfNonneg : ∀ t ∈ Icc 0 δ, 0 ≤ f t)
    (hbase : ∀ t ∈ Icc 0 δ, c * (ε + f t) ≤ 2 * (E0 t + f t))
    (hsmall : γ * (1 / Real.sqrt c + Real.sqrt 2) * δ ≤ 1 / 2) :
    ∃ D : ℝ → ℝ,
      D 0 = 0 ∧
      (∀ t ∈ Icc 0 δ, 0 ≤ D t ∧
        D t ≤ γ * (1 / Real.sqrt c + Real.sqrt 2) * t) ∧
      ∀ t ∈ Icc 0 δ,
        HasDerivAt D (γ * (ε / Real.sqrt (2 * (E0 t + f t + D t)) -
          (Real.sqrt (2 * (E0 t + f t + D t)) - Real.sqrt (2 * (E0 t + f t))))) t := by
  let r : ℝ := Real.sqrt (c * ε)
  let tc : ℝ → ℝ := fun t => min (max t 0) δ
  let p : ℝ → ℝ := fun t => max (Real.sqrt (2 * (E0 (tc t) + f (tc t)))) r
  have hr : 0 < r := by dsimp [r]; positivity
  have htc : ∀ t, tc t ∈ Icc 0 δ := by
    intro t
    dsimp [tc]
    exact ⟨le_min (le_max_right _ _) hδ.le, min_le_right _ _⟩
  have htcId : ∀ t ∈ Icc 0 δ, tc t = t := by
    intro t ht
    dsimp [tc]
    rw [max_eq_left ht.1, min_eq_left ht.2]
  have hE0cont' : Continuous (fun t : Icc 0 δ => E0 t) :=
    continuousOn_iff_continuous_domRestrict.mp hE0cont
  have htcCont : Continuous tc := by
    dsimp [tc]
    fun_prop
  have hsubCont : Continuous (fun t : ℝ => (⟨tc t, htc t⟩ : Icc 0 δ)) :=
    htcCont.subtype_mk htc
  have hEclipCont : Continuous (fun t : ℝ => E0 (tc t)) := hE0cont'.comp hsubCont
  have hfclipCont : Continuous (fun t : ℝ => f (tc t)) := hf.comp htcCont
  have hpcont : Continuous p := by
    change Continuous (fun t : ℝ => max (Real.sqrt (2 * (E0 (tc t) + f (tc t)))) r)
    have hsum : Continuous (fun t : ℝ => 2 * (E0 (tc t) + f (tc t))) :=
      continuous_const.mul (hEclipCont.add hfclipCont)
    exact (Real.continuous_sqrt.comp hsum).max continuous_const
  have hpr : ∀ t, r ≤ p t := by
    intro t
    dsimp [p]
    exact le_max_right _ _
  obtain ⟨D, hDzero, hDwithin⟩ :=
    cuspThermalPL p hpcont ε γ δ r hε hγ hδ hr hpr
  have hDhas : ∀ t ∈ Icc 0 δ,
      HasDerivAt D (cuspThermalField p ε γ t (D t)) t := by
    intro t ht
    have htw : t ∈ Icc (-1 : ℝ) (δ + 1) := by constructor <;> linarith [ht.1, ht.2]
    have hleft : -1 < t := by linarith [ht.1]
    have hright : t < δ + 1 := by linarith [ht.2]
    exact (hDwithin t htw).hasDerivAt (Icc_mem_nhds hleft hright)
  have hpEq : ∀ t ∈ Icc 0 δ, p t = Real.sqrt (2 * (E0 t + f t)) := by
    intro t ht
    have hsq : c * ε ≤ 2 * (E0 t + f t) := by
      have hb := hbase t ht
      have hf' := hfNonneg t ht
      nlinarith
    have hrLe : r ≤ Real.sqrt (2 * (E0 t + f t)) :=
      Real.sqrt_le_sqrt hsq
    change max (Real.sqrt (2 * (E0 (tc t) + f (tc t)))) r = _
    rw [htcId t ht]
    exact max_eq_left hrLe
  have hpPos : ∀ t ∈ Icc 0 δ, 0 < p t := by
    intro t ht
    rw [hpEq t ht]
    apply Real.sqrt_pos.2
    have hb := hbase t ht
    have hf' := hfNonneg t ht
    nlinarith [hε, hc]
  have hDcont : ContinuousOn D (Icc 0 δ) := by
    apply continuousOn_of_forall_continuousAt
    intro t ht
    exact (hDhas t ht).continuousAt
  have hfieldZero : ∀ t ∈ Icc 0 δ,
      cuspThermalField p ε γ t 0 = γ * (ε / p t) := by
    intro t ht
    simp [cuspThermalField, cuspThermalClip, Real.sqrt_sq_eq_abs,
      abs_of_pos (hpPos t ht)]
  have hDnonneg : ∀ t ∈ Icc 0 δ, 0 ≤ D t := by
    intro t ht
    have hcmp : ∀ ⦃x⦄, x ∈ Icc 0 t → 0 ≤ D x :=
      image_le_of_deriv_right_lt_deriv_boundary'
      (f := fun _ : ℝ => 0) (f' := fun _ => 0) (a := 0) (b := t)
      continuousOn_const
      (by intro s hs; simpa using (hasDerivWithinAt_const s (Ici s) (0 : ℝ)))
      (B := D) (B' := fun s => cuspThermalField p ε γ s (D s))
      (by simp [hDzero])
      (hDcont.mono (Icc_subset_Icc le_rfl ht.2))
      (by
        intro s hs
        have hsδ : s ∈ Icc 0 δ := ⟨hs.1, hs.2.le.trans ht.2⟩
        exact (hDhas s hsδ).hasDerivWithinAt)
      (by
        intro s hs heq
        have hsδ : s ∈ Icc 0 δ := ⟨hs.1, hs.2.le.trans ht.2⟩
        have hsD : D s = 0 := by simpa using heq.symm
        rw [hsD, hfieldZero s hsδ]
        exact mul_pos hγ (div_pos hε (hpPos s hsδ)))
    exact hcmp ⟨ht.1, le_rfl⟩
  have hfieldBound : ∀ t ∈ Icc 0 δ,
      ‖cuspThermalField p ε γ t (D t)‖ ≤ γ * (1 / Real.sqrt c + Real.sqrt 2) := by
    intro t ht
    let x := cuspThermalClip (D t)
    let z := Real.sqrt (p t ^ 2 + 2 * x)
    have hx0 : 0 ≤ x := by dsimp [x, cuspThermalClip]; positivity
    have hx1 : x ≤ 1 := by dsimp [x, cuspThermalClip]; exact min_le_right _ _
    have hp0 : 0 ≤ p t := le_of_lt (hpPos t ht)
    have hzLower : p t ≤ z := by
      dsimp [z]
      calc
        p t = Real.sqrt (p t ^ 2) := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hp0]
        _ ≤ Real.sqrt (p t ^ 2 + 2 * x) := Real.sqrt_le_sqrt (by nlinarith [hx0])
    have hgap := cuspThermalRootGap hp0 hx0 hx1
    have hzpos : 0 < z := lt_of_lt_of_le (hpPos t ht) hzLower
    have hrz : Real.sqrt (c * ε) ≤ z := by
      calc
        Real.sqrt (c * ε) = r := rfl
        _ ≤ p t := hpr t
        _ ≤ z := hzLower
    have hinv : 0 ≤ ε / z := by positivity
    have hinvBound : ε / z ≤ 1 / Real.sqrt c := by
      calc
        ε / z ≤ ε / Real.sqrt (c * ε) :=
          div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 (mul_pos hc hε)) hrz
        _ ≤ 1 / Real.sqrt c := cuspThermalInvBound hε hε1 hc
    rw [Real.norm_eq_abs, cuspThermalField]
    rw [abs_mul, abs_of_pos hγ]
    calc
      γ * |ε / Real.sqrt (p t ^ 2 + 2 * cuspThermalClip (D t)) -
          (Real.sqrt (p t ^ 2 + 2 * cuspThermalClip (D t)) - p t)|
          ≤ γ * (|ε / Real.sqrt (p t ^ 2 + 2 * cuspThermalClip (D t))| +
            |Real.sqrt (p t ^ 2 + 2 * cuspThermalClip (D t)) - p t|) := by
              gcongr
              exact abs_sub _ _
      _ ≤ γ * (1 / Real.sqrt c + Real.sqrt 2) := by
        gcongr
        · rw [abs_of_nonneg hinv]
          exact hinvBound
        · rw [abs_of_nonneg hgap.1]
          exact hgap.2
  have hDbound : ∀ t ∈ Icc 0 δ,
      |D t| ≤ γ * (1 / Real.sqrt c + Real.sqrt 2) * t := by
    intro t ht
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := D) (f' := fun s => cuspThermalField p ε γ s (D s))
      (s := Icc 0 t)
      (fun s hs => (hDhas s ⟨hs.1, hs.2.trans ht.2⟩).hasDerivWithinAt.mono
        (Icc_subset_Icc le_rfl ht.2))
      (fun s hs => hfieldBound s ⟨hs.1, hs.2.trans ht.2⟩)
      (convex_Icc 0 t) ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
    have hmv' : |D 0 - D t| ≤ γ * (1 / Real.sqrt c + Real.sqrt 2) * t := by
      simpa [Real.norm_eq_abs, abs_of_nonneg ht.1, abs_sub_comm] using hmv
    simpa [hDzero] using hmv'
  have hDupper : ∀ t ∈ Icc 0 δ,
      D t ≤ γ * (1 / Real.sqrt c + Real.sqrt 2) * t := by
    intro t ht
    have h := hDbound t ht
    rw [abs_le] at h
    exact h.2
  have hDlehalf : ∀ t ∈ Icc 0 δ, D t ≤ 1 / 2 := by
    intro t ht
    calc
      D t ≤ γ * (1 / Real.sqrt c + Real.sqrt 2) * t := hDupper t ht
      _ ≤ γ * (1 / Real.sqrt c + Real.sqrt 2) * δ :=
        mul_le_mul_of_nonneg_left ht.2 (by positivity)
      _ ≤ 1 / 2 := hsmall
  have hclipEq : ∀ t ∈ Icc 0 δ, cuspThermalClip (D t) = D t := by
    intro t ht
    dsimp [cuspThermalClip]
    have hDle1 : D t ≤ 1 := le_trans (hDlehalf t ht) (by norm_num)
    rw [max_eq_left (hDnonneg t ht), min_eq_left hDle1]
  have hfieldEq : ∀ t ∈ Icc 0 δ,
      cuspThermalField p ε γ t (D t) =
        γ * (ε / Real.sqrt (2 * (E0 t + f t + D t)) -
          (Real.sqrt (2 * (E0 t + f t + D t)) - Real.sqrt (2 * (E0 t + f t)))) := by
    intro t ht
    have harg : p t ^ 2 + 2 * D t = 2 * (E0 t + f t + D t) := by
      rw [hpEq t ht]
      have hsarg : 0 ≤ 2 * (E0 t + f t) := by
        have hb := hbase t ht
        have hf' := hfNonneg t ht
        nlinarith [hε, hc]
      have hs := Real.sq_sqrt hsarg
      nlinarith [hs]
    rw [cuspThermalField, hclipEq t ht, harg, hpEq t ht]
  refine ⟨D, hDzero, ?_, ?_⟩
  · intro t ht
    exact ⟨hDnonneg t ht, hDupper t ht⟩
  · intro t ht
    have h := hDhas t ht
    rw [hfieldEq t ht] at h
    exact h

private theorem cuspThermalSmallCorrectionBound {ε γ c K f t : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hγ : 0 < γ) (ht : 0 < t) (hf : 0 ≤ f)
    (hK : γ ^ 2 / c ≤ K) (hratio : K < f / t ^ 2) :
    2 * (γ * Real.sqrt ε * t / Real.sqrt c) ≤ ε + f := by
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  have hratio' : K * t ^ 2 < f := (lt_div_iff₀ ht2).mp hratio
  have hcoef : γ ^ 2 / c * t ^ 2 ≤ f := by
    calc
      γ ^ 2 / c * t ^ 2 ≤ K * t ^ 2 := mul_le_mul_of_nonneg_right hK (sq_nonneg t)
      _ ≤ f := le_of_lt hratio'
  have hsquare : (γ * Real.sqrt ε * t / Real.sqrt c) ^ 2 ≤ ε * f := by
    have hsε := Real.sq_sqrt hε.le
    have hsc := Real.sq_sqrt hc.le
    have hcoef' : γ ^ 2 * t ^ 2 / c ≤ f := by
      calc
        γ ^ 2 * t ^ 2 / c = γ ^ 2 / c * t ^ 2 := by ring
        _ ≤ f := hcoef
    calc
      (γ * Real.sqrt ε * t / Real.sqrt c) ^ 2 = ε * (γ ^ 2 * t ^ 2 / c) := by
        rw [div_pow, mul_pow, mul_pow, hsε, hsc]
        ring
      _ ≤ ε * f := mul_le_mul_of_nonneg_left hcoef' hε.le
  have hnonneg : 0 ≤ γ * Real.sqrt ε * t / Real.sqrt c := by positivity
  have hAM : ε * f ≤ ((ε + f) / 2) ^ 2 := by nlinarith [sq_nonneg (ε - f)]
  have havg : 0 ≤ (ε + f) / 2 := by positivity
  have hle := (sq_le_sq₀ hnonneg havg).mp (hsquare.trans hAM)
  linarith

private theorem cuspThermalAtTemperature (f E0 : ℝ → ℝ) (P ε γ δ c C K : ℝ)
    (hf : Continuous f) (hε : 0 < ε) (hε1 : ε ≤ 1) (hγ : 0 < γ)
    (hδ : 0 < δ) (hc : 0 < c) (hC : 0 < C)
    (hfNonneg : ∀ t ∈ Icc 0 δ, 0 ≤ f t)
    (hinit : E0 0 = ε * P ^ 2 / 2)
    (hode0 : ∀ t ∈ Icc 0 δ,
      HasDerivAt E0 (-γ * Real.sqrt (2 * (E0 t + f t))) t)
    (hbase : ∀ t ∈ Icc 0 δ,
      c * (ε + f t) ≤ 2 * (E0 t + f t) ∧
      2 * (E0 t + f t) ≤ C * (ε + f t))
    (hsharp : ∀ t ∈ Ioc 0 δ, K < f t / t ^ 2)
    (hK : γ ^ 2 / c ≤ K)
    (hsmall : γ * (1 / Real.sqrt c + Real.sqrt 2) * δ ≤ 1 / 2) :
    ∃ E : ℝ → ℝ,
      E 0 = ε * P ^ 2 / 2 ∧
      (∀ t ∈ Icc 0 δ,
        HasDerivAt E
          (γ * (ε / Real.sqrt (2 * (E t + f t)) -
            Real.sqrt (2 * (E t + f t)))) t) ∧
      ∀ t ∈ Icc 0 δ,
        c * (ε + f t) ≤ 2 * (E t + f t) ∧
        2 * (E t + f t) ≤ (C + 1) * (ε + f t) ∧
        0 < Real.sqrt (2 * (E t + f t)) := by
  have hE0cont : ContinuousOn E0 (Icc 0 δ) := by
    apply continuousOn_of_forall_continuousAt
    intro t ht
    exact (hode0 t ht).continuousAt
  obtain ⟨D, hDzero, hDprops, hDode⟩ :=
    cuspThermalDifference f E0 ε γ δ c hf hE0cont hε hε1 hγ hδ hc
      hfNonneg (fun t ht => (hbase t ht).1) hsmall
  let E : ℝ → ℝ := E0 + D
  let pu : ℝ → ℝ := fun t => Real.sqrt (2 * (E0 t + f t))
  let pb : ℝ → ℝ := fun t => Real.sqrt (2 * (E t + f t))
  have hpuSq : ∀ t ∈ Icc 0 δ, pu t ^ 2 = 2 * (E0 t + f t) := by
    intro t ht
    dsimp [pu]
    apply Real.sq_sqrt
    have hb := (hbase t ht).1
    have hf' := hfNonneg t ht
    nlinarith [hε, hc]
  have hpbSq : ∀ t ∈ Icc 0 δ, pb t ^ 2 = 2 * (E t + f t) := by
    intro t ht
    dsimp [pb]
    apply Real.sq_sqrt
    have hbaseLower := (hbase t ht).1
    have hDpos := (hDprops t ht).1
    have hf' := hfNonneg t ht
    dsimp [E]
    nlinarith [hε, hc]
  have hpuPos : ∀ t ∈ Icc 0 δ, 0 < pu t := by
    intro t ht
    dsimp [pu]
    apply Real.sqrt_pos.2
    have hb := (hbase t ht).1
    have hf' := hfNonneg t ht
    nlinarith [hε, hc]
  have hpbPos : ∀ t ∈ Icc 0 δ, 0 < pb t := by
    intro t ht
    dsimp [pb]
    apply Real.sqrt_pos.2
    have hb := (hbase t ht).1
    have hDpos := (hDprops t ht).1
    have hf' := hfNonneg t ht
    dsimp [E]
    nlinarith [hε, hc]
  have hEode : ∀ t ∈ Icc 0 δ, HasDerivAt E (γ * (ε / pb t - pb t)) t := by
    intro t ht
    have hD := hDode t ht
    have hDroot : Real.sqrt (2 * (E0 t + f t + D t)) = pb t := by
      have hEq : 2 * (E0 t + f t + D t) =
          2 * ((E0 + D) t + f t) := by simp only [Pi.add_apply]; ring
      rw [hEq]
    rw [hDroot] at hD
    have hbaseODE := hode0 t ht
    have hbaseRoot : Real.sqrt (2 * (E0 t + f t)) = pu t := rfl
    rw [hbaseRoot] at hbaseODE hD
    have hsum := hbaseODE.add hD
    have hderiv :
        -γ * pu t + γ * (ε / pb t - (pb t - pu t)) =
          γ * (ε / pb t - pb t) := by ring
    have hfinal := hsum.congr_deriv hderiv
    simpa only [E] using hfinal
  have hcor := cuspThermalCorrection f E0 E pu pb ε γ δ c C
    hε hγ hδ hc hC hfNonneg
    (fun t ht => hpuSq t ht)
    (fun t ht => hpbSq t ht)
    (by dsimp [E]; rw [hDzero]; ring)
    (fun t ht => by simpa [pu] using hode0 t ht)
    (fun t ht => by simpa [pb] using hEode t ht)
    (fun t ht => by rw [hpuSq t ht]; exact hbase t ht)
    (fun t ht => ⟨hpuPos t ht, hpbPos t ht⟩)
  have hsmallAt : ∀ t ∈ Icc 0 δ, 2 * (E t - E0 t) ≤ ε + f t := by
    intro t ht
    have hDcorr : D t ≤ γ * Real.sqrt ε * t / Real.sqrt c := by
      have h := (hcor.2.1 t ht).2.2
      have hEq : E t - E0 t = D t := by dsimp [E]; ring
      rw [← hEq]
      exact h
    by_cases ht0 : t = 0
    · subst t
      have hf0' := hfNonneg 0 ⟨le_rfl, hδ.le⟩
      dsimp [E]
      rw [hDzero]
      nlinarith
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hratio := hsharp t ⟨htpos, ht.2⟩
      have h := cuspThermalSmallCorrectionBound hε hc hγ htpos
        (hfNonneg t ht) hK hratio
      have hEq : E t - E0 t = D t := by dsimp [E]; ring
      rw [hEq]
      exact le_trans (mul_le_mul_of_nonneg_left hDcorr (by norm_num : (0 : ℝ) ≤ 2)) h
  have hlower : ∀ t ∈ Icc 0 δ, c * (ε + f t) ≤ 2 * (E t + f t) := by
    intro t ht
    rcases hcor.1 t ht with ⟨_, _, _, h⟩
    calc
      c * (ε + f t) ≤ pb t ^ 2 := h
      _ = 2 * (E t + f t) := hpbSq t ht
  have hupper : ∀ t ∈ Icc 0 δ,
      2 * (E t + f t) ≤ (C + 1) * (ε + f t) := by
    intro t ht
    have hbaseUpper := (hbase t ht).2
    have hsmall' := hsmallAt t ht
    dsimp [E] at hsmall' ⊢
    nlinarith [hbaseUpper]
  refine ⟨E, ?_, ?_, ?_⟩
  · dsimp [E]
    rw [hDzero, hinit]
    ring
  · intro t ht
    simpa [pb] using hEode t ht
  · intro t ht
    exact ⟨hlower t ht, hupper t ht, hpbPos t ht⟩

/-- Proves equation (sh:eq:curve), constructing the thermal centerline as a bounded correction of
the friction-only solution. -/
theorem cuspThermalCenterline (f : ℝ → ℝ)
    (hfConvex : ConvexOn ℝ Set.univ f) (hf0 : f 0 = 0)
    (hfNonneg : ∀ t, 0 ≤ f t)
    (hsharp : Filter.Tendsto (fun t : ℝ => f t / t ^ 2)
      (nhdsWithin 0 (Ioi 0)) atTop)
    (P γ : ℝ) (hP : 0 < P) (hγ : 0 < γ) :
    ∃ δ₀ c C ε₀, ∃ Ebar : ℝ → ℝ → ℝ,
      0 < δ₀ ∧ 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧
      (∀ ε ∈ Ioo 0 ε₀,
        Ebar ε 0 = ε * P ^ 2 / 2 ∧
        ∀ t ∈ Icc 0 δ₀,
          HasDerivAt (Ebar ε)
            (γ * (ε / Real.sqrt (2 * (Ebar ε t + f t)) -
              Real.sqrt (2 * (Ebar ε t + f t)))) t) ∧
      ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 δ₀,
        c * (ε + f t) ≤ 2 * (Ebar ε t + f t) ∧
        2 * (Ebar ε t + f t) ≤ C * (ε + f t) ∧
        0 < Real.sqrt (2 * (Ebar ε t + f t)) := by
  have hfcontOn : ContinuousOn f Set.univ := hfConvex.continuousOn isOpen_univ
  have hfcont : Continuous f := continuousOn_univ.mp hfcontOn
  obtain ⟨δB, c, C, εB, E0, hδB, hc, hC, hεB, hbaseFamily⟩ :=
    cuspFrictionBaseline f hfConvex hf0 hfNonneg hsharp P γ hP hγ
  let K : ℝ := max (γ ^ 2 / c) 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hKbound : γ ^ 2 / c ≤ K := le_max_left _ _
  have hKnear : {t : ℝ | K < f t / t ^ 2} ∈ nhdsWithin 0 (Ioi 0) :=
    hsharp.eventually_gt_atTop K
  obtain ⟨δS, hδSmem, hδSsubset⟩ :=
    (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset (a := (0 : ℝ)) (u' := 1)
      (s := {t : ℝ | K < f t / t ^ 2}) (by norm_num : (0 : ℝ) < 1)).mp hKnear
  let M : ℝ := γ * (1 / Real.sqrt c + Real.sqrt 2)
  let δ₀ : ℝ := min (min (δB / 2) (δS / 2)) (1 / (2 * M))
  let ε₀ : ℝ := min εB 1
  have hδSpos : 0 < δS := hδSmem.1
  have hM : 0 < M := by
    dsimp [M]
    exact mul_pos hγ (add_pos (div_pos one_pos (Real.sqrt_pos.2 hc))
      (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)))
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
  have hδ₀B : δ₀ ≤ δB := by
    have h := min_le_left (min (δB / 2) (δS / 2)) (1 / (2 * M))
    have h' := min_le_left (δB / 2) (δS / 2)
    dsimp [δ₀] at *
    nlinarith
  have hδ₀S : δ₀ < δS := by
    have h := min_le_left (min (δB / 2) (δS / 2)) (1 / (2 * M))
    have h' := min_le_right (δB / 2) (δS / 2)
    dsimp [δ₀] at *
    have hS := hδSmem.1
    nlinarith
  have hδsmall : M * δ₀ ≤ 1 / 2 := by
    have hcap : δ₀ ≤ 1 / (2 * M) := by
      dsimp [δ₀]
      exact min_le_right _ _
    calc
      M * δ₀ ≤ M * (1 / (2 * M)) := mul_le_mul_of_nonneg_left hcap hM.le
      _ = 1 / 2 := by field_simp
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hε₀B : ε₀ ≤ εB := min_le_left _ _
  have hratio : ∀ t ∈ Ioc 0 δ₀, K < f t / t ^ 2 := by
    intro t ht
    apply hδSsubset
    exact ⟨ht.1, lt_of_le_of_lt ht.2 hδ₀S⟩
  have hbaseAt : ∀ ε ∈ Ioo 0 ε₀,
      ∃ E : ℝ → ℝ,
        E 0 = ε * P ^ 2 / 2 ∧
        (∀ t ∈ Icc 0 δ₀,
          HasDerivAt E (-γ * Real.sqrt (2 * (E t + f t))) t) ∧
        ∀ t ∈ Icc 0 δ₀,
          c * (ε + f t) ≤ 2 * (E t + f t) ∧
          2 * (E t + f t) ≤ C * (ε + f t) := by
    intro ε hε
    have hεB' : ε ∈ Ioo 0 εB := ⟨hε.1, lt_of_lt_of_le hε.2 hε₀B⟩
    obtain ⟨hinit, hode, hspeed⟩ := hbaseFamily ε hεB'
    refine ⟨E0 ε, hinit, ?_, ?_⟩
    · intro t ht
      exact hode t (Icc_subset_Icc le_rfl (by nlinarith [hδ₀B]) ht)
    · intro t ht
      exact hspeed t (Icc_subset_Icc le_rfl (by nlinarith [hδ₀B]) ht)
  have hsolutions : ∀ ε, ε ∈ Ioo 0 ε₀ →
      ∃ E : ℝ → ℝ,
        E 0 = ε * P ^ 2 / 2 ∧
        (∀ t ∈ Icc 0 δ₀,
          HasDerivAt E
            (γ * (ε / Real.sqrt (2 * (E t + f t)) -
              Real.sqrt (2 * (E t + f t)))) t) ∧
        ∀ t ∈ Icc 0 δ₀,
          c * (ε + f t) ≤ 2 * (E t + f t) ∧
          2 * (E t + f t) ≤ (C + 1) * (ε + f t) ∧
          0 < Real.sqrt (2 * (E t + f t)) := by
    intro ε hε
    obtain ⟨E0ε, hinit, hode0, hspeed0⟩ := hbaseAt ε hε
    have hεle1 : ε ≤ 1 := le_trans (le_of_lt hε.2) (min_le_right _ _)
    exact cuspThermalAtTemperature f E0ε P ε γ δ₀ c C K hfcont hε.1 hεle1 hγ
      hδ₀ hc hC (fun t ht => hfNonneg t) hinit hode0 hspeed0
      (fun t ht => hratio t ht) hKbound hδsmall
  let Ebar : ℝ → ℝ → ℝ := fun ε t =>
    if hε : ε ∈ Ioo 0 ε₀ then Classical.choose (hsolutions ε hε) t else 0
  refine ⟨δ₀, c, C + 1, ε₀, Ebar, hδ₀, hc, by linarith, hε₀, ?_, ?_⟩
  · intro ε hε
    have hsolution := Classical.choose_spec (hsolutions ε hε)
    have hzero : Ebar ε 0 = ε * P ^ 2 / 2 := by
      simp only [Ebar, dite_eq_left hε]
      exact hsolution.1
    have hcurve : ∀ t ∈ Icc 0 δ₀,
        HasDerivAt (Ebar ε)
          (γ * (ε / Real.sqrt (2 * (Ebar ε t + f t)) -
            Real.sqrt (2 * (Ebar ε t + f t)))) t := by
      intro t ht
      simpa only [Ebar, dite_eq_left hε] using hsolution.2.1 t ht
    exact ⟨hzero, hcurve⟩
  · intro ε hε t ht
    have hsolution := Classical.choose_spec (hsolutions ε hε)
    simpa only [Ebar, dite_eq_left hε] using hsolution.2.2 t ht

end GKEK.Internal.Cusp

end
