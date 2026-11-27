/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Helper.Regularity.Defs

/-!
# Positivity and smoothness of the retarded kernel

Partial proof support for the Gaussian positivity, decay and mass of the Kolmogorov kernel. -/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace GKEK.Internal.Regularity

/-- The retarded kernel is strictly positive at positive times (the Gaussian positivity, decay and
mass of the Kolmogorov kernel). -/
theorem kernelPositive {d : ℕ} {t : ℝ} (ht : 0 < t) :
    ∀ x : GKEK.Phase d, 0 < retardedKernel t x := by
  intro x
  have hpos : 0 <
      Real.rpow (3 / (4 * Real.pi ^ 2 * t ^ 4)) ((d : ℝ) / 2) *
        Real.exp (-(3 * ‖x.q - (t / 2) • x.p‖ ^ 2 / t ^ 3 + ‖x.p‖ ^ 2 / (4 * t))) := by
    apply mul_pos
    · exact Real.rpow_pos_of_pos (by positivity) _
    · exact Real.exp_pos _
  simpa [retardedKernel, ht] using hpos

/-- At every positive time, the retarded kernel is smooth in phase space (the Gaussian positivity,
decay and mass of the Kolmogorov kernel). -/
theorem kernelSmooth {d : ℕ} {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (fun x : GKEK.Phase d => retardedKernel t x) := by
  have hqProj : ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.q) := by
    change ContDiff ℝ ∞ (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d))
    exact (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).contDiff
  have hpProj : ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.p) := by
    change ContDiff ℝ ∞ (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d))
    exact (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).contDiff
  have hq : ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.q - (t / 2) • x.p) := by
    fun_prop
  have hq2 : ContDiff ℝ ∞ (fun x : GKEK.Phase d => ‖x.q - (t / 2) • x.p‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp hq
  have hp2 : ContDiff ℝ ∞ (fun x : GKEK.Phase d => ‖x.p‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp hpProj
  have h : ContDiff ℝ ∞ (fun x : GKEK.Phase d =>
      Real.rpow (3 / (4 * Real.pi ^ 2 * t ^ 4)) ((d : ℝ) / 2) *
        Real.exp (-(3 * ‖x.q - (t / 2) • x.p‖ ^ 2 / t ^ 3 + ‖x.p‖ ^ 2 / (4 * t)))) := by
    fun_prop
  simpa [retardedKernel, ht] using h

private theorem polyExpBound (a : ℝ) (ha : 0 < a) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r →
      (1 + r) ^ m * Real.exp (-a * r ^ 2) ≤ C * Real.exp (-(a / 2) * r ^ 2) := by
  by_cases hm : m = 0
  · subst m
    refine ⟨1, by norm_num, fun r hr => ?_⟩
    simpa using Real.exp_le_exp.mpr (show -a * r ^ 2 ≤ -(a / 2) * r ^ 2 by
      nlinarith [sq_nonneg r])
  · have hmpos : 0 < (m : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hm)
    let e : ℝ := a / (2 * m)
    have he : 0 < e := by dsimp [e]; positivity
    have hgauss : ∀ r : ℝ, 0 ≤ r →
        r ^ m * Real.exp (-(a / 2) * r ^ 2) ≤ (Real.sqrt e)⁻¹ ^ m := by
      intro r hr
      have hbase := Real.abs_mulExpNegMulSq_le he (x := r)
      rw [Real.mulExpNegSq_apply] at hbase
      have hpow : r * Real.exp (-(e * r * r)) ≤ (Real.sqrt e)⁻¹ := (abs_le.mp hbase).2
      have hpow' := pow_le_pow_left₀ (by positivity : 0 ≤ r * Real.exp (-(e * r * r))) hpow m
      have hfactor : e * (m : ℝ) = a / 2 := by dsimp [e]; field_simp
      have heq : (r * Real.exp (-(e * r ^ 2))) ^ m =
          r ^ m * Real.exp (-(a / 2) * r ^ 2) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 1
        calc
          Real.exp ((m : ℝ) * (-(e * r ^ 2))) = Real.exp (-(e * (m : ℝ)) * r ^ 2) := by
            apply congrArg Real.exp
            ring
          _ = Real.exp (-(a / 2) * r ^ 2) := by rw [hfactor]
      rw [show r * Real.exp (-(e * r * r)) = r * Real.exp (-(e * r ^ 2)) by ring] at hpow'
      rw [heq] at hpow'
      exact hpow'
    let M : ℝ := (Real.sqrt e)⁻¹ ^ m
    have hpoly : ∀ r : ℝ, 0 ≤ r → (1 + r) ^ m ≤ 2 ^ m * (1 + r ^ m) := by
      intro r hr
      by_cases hle : r ≤ 1
      · have hbase : 1 + r ≤ 2 := by linarith
        have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + r) hbase m
        calc
          (1 + r) ^ m ≤ 2 ^ m := hp
          _ = 2 ^ m * 1 := by ring
          _ ≤ 2 ^ m * (1 + r ^ m) :=
            mul_le_mul_of_nonneg_left (by nlinarith [pow_nonneg hr m]) (by positivity)
      · have hbase : 1 + r ≤ 2 * r := by linarith
        have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + r) hbase m
        calc
          (1 + r) ^ m ≤ (2 * r) ^ m := hp
          _ = 2 ^ m * r ^ m := by rw [mul_pow]
          _ ≤ 2 ^ m * (1 + r ^ m) :=
            mul_le_mul_of_nonneg_left (by nlinarith [pow_nonneg hr m]) (by positivity)
    refine ⟨2 ^ m * (1 + M), by positivity, fun r hr => ?_⟩
    have hsplit : Real.exp (-a * r ^ 2) =
        Real.exp (-(a / 2) * r ^ 2) * Real.exp (-(a / 2) * r ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hsplit]
    calc
      (1 + r) ^ m *
          (Real.exp (-(a / 2) * r ^ 2) * Real.exp (-(a / 2) * r ^ 2))
          ≤ (2 ^ m * (1 + r ^ m)) *
              (Real.exp (-(a / 2) * r ^ 2) * Real.exp (-(a / 2) * r ^ 2)) := by
            gcongr
            exact hpoly r hr
      _ = 2 ^ m * (Real.exp (-(a / 2) * r ^ 2) *
            ((1 + r ^ m) * Real.exp (-(a / 2) * r ^ 2))) := by ring
      _ ≤ 2 ^ m * (Real.exp (-(a / 2) * r ^ 2) * (1 + M)) := by
            gcongr
            calc
              (1 + r ^ m) * Real.exp (-(a / 2) * r ^ 2) =
                  Real.exp (-(a / 2) * r ^ 2) + r ^ m * Real.exp (-(a / 2) * r ^ 2) := by ring
              _ ≤ 1 + M := by
                have hexp : Real.exp (-(a / 2) * r ^ 2) ≤ 1 :=
                  Real.exp_le_one_iff.mpr (by
                    nlinarith [mul_nonneg (by positivity : 0 ≤ a / 2) (sq_nonneg r)])
                nlinarith [hgauss r hr]
      _ = (2 ^ m * (1 + M)) * Real.exp (-(a / 2) * r ^ 2) := by ring

set_option maxHeartbeats 400000 in
private theorem quadraticCoercive {d : ℕ} {t : ℝ} (ht : 0 < t) :
    ∃ a : ℝ, 0 < a ∧ ∀ x : GKEK.Phase d,
      a * ‖x‖ ^ 2 ≤
        3 * ‖x.q - (t / 2) • x.p‖ ^ 2 / t ^ 3 + ‖x.p‖ ^ 2 / (4 * t) := by
  let s : ℝ := t / 2
  let A : ℝ := 3 / t ^ 3
  let B : ℝ := 1 / (4 * t)
  let M : ℝ := max 1 (|s| + 1)
  let m : ℝ := min A B
  let a : ℝ := m / (2 * M ^ 2)
  have hs : 0 < s := by dsimp [s]; linarith
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hm : 0 < m := by dsimp [m]; exact lt_min hA hB
  have hM : 1 ≤ M := le_max_left _ _
  have hM' : |s| + 1 ≤ M := le_max_right _ _
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  refine ⟨a, ?_, fun x => ?_⟩
  · dsimp [a]
    positivity
  · let u : ℝ := ‖x.q - s • x.p‖
    let v : ℝ := ‖x.p‖
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have hv : 0 ≤ v := by dsimp [v]; positivity
    have hnorm : ‖x‖ ^ 2 = ‖x.q‖ ^ 2 + ‖x.p‖ ^ 2 := by
      simpa [GKEK.Phase.q, GKEK.Phase.p] using (WithLp.prod_norm_sq_eq_of_L2 x)
    have hqdecomp : x.q = (x.q - s • x.p) + s • x.p := by module
    have hq : ‖x.q‖ ≤ u + |s| * v := by
      rw [hqdecomp]
      calc
        ‖(x.q - s • x.p) + s • x.p‖ ≤ ‖x.q - s • x.p‖ + ‖s • x.p‖ := norm_add_le _ _
        _ = u + |s| * v := by simp [u, v, norm_smul]
    have hphase : ‖x‖ ≤ ‖x.q‖ + ‖x.p‖ := by
      have h := hnorm
      have hx0 : 0 ≤ ‖x‖ := norm_nonneg _
      have hq0 : 0 ≤ ‖x.q‖ := norm_nonneg _
      have hp0 : 0 ≤ ‖x.p‖ := norm_nonneg _
      nlinarith [sq_nonneg (‖x.q‖ - ‖x.p‖)]
    have hbound : ‖x‖ ≤ M * (u + v) := by
      have : ‖x‖ ≤ u + (|s| + 1) * v := by
        calc
          ‖x‖ ≤ ‖x.q‖ + ‖x.p‖ := hphase
          _ ≤ (u + |s| * v) + v := add_le_add_left hq (‖x.p‖)
          _ = u + (|s| + 1) * v := by dsimp [v]; ring
      calc
        ‖x‖ ≤ u + (|s| + 1) * v := this
        _ ≤ M * (u + v) := by
          dsimp [M] at hM hM'
          nlinarith [mul_nonneg (sub_nonneg.mpr hM) hu,
            mul_nonneg (sub_nonneg.mpr hM') hv]
    have hsumSq : (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by
      nlinarith [sq_nonneg (u - v)]
    have hnormSq : ‖x‖ ^ 2 ≤ 2 * M ^ 2 * (u ^ 2 + v ^ 2) := by
      have hb := hbound
      have hnonneg : 0 ≤ M * (u + v) := by positivity
      calc
        ‖x‖ ^ 2 ≤ (M * (u + v)) ^ 2 := (sq_le_sq₀ (norm_nonneg _) hnonneg).2 hbound
        _ = M ^ 2 * (u + v) ^ 2 := by ring
        _ ≤ M ^ 2 * (2 * (u ^ 2 + v ^ 2)) := by exact mul_le_mul_of_nonneg_left hsumSq (sq_nonneg M)
        _ = 2 * M ^ 2 * (u ^ 2 + v ^ 2) := by ring
    have hQ : m * (u ^ 2 + v ^ 2) ≤ A * u ^ 2 + B * v ^ 2 := by
      have hleA : m ≤ A := min_le_left _ _
      have hleB : m ≤ B := min_le_right _ _
      calc
        m * (u ^ 2 + v ^ 2) = m * u ^ 2 + m * v ^ 2 := by ring
        _ ≤ A * u ^ 2 + B * v ^ 2 := add_le_add
          (mul_le_mul_of_nonneg_right hleA (sq_nonneg u))
          (mul_le_mul_of_nonneg_right hleB (sq_nonneg v))
    calc
      a * ‖x‖ ^ 2 ≤ a * (2 * M ^ 2 * (u ^ 2 + v ^ 2)) :=
        mul_le_mul_of_nonneg_left hnormSq (le_of_lt (by dsimp [a]; positivity))
      _ = m * (u ^ 2 + v ^ 2) := by dsimp [a]; field_simp
      _ ≤ A * u ^ 2 + B * v ^ 2 := hQ
      _ = 3 * ‖x.q - (t / 2) • x.p‖ ^ 2 / t ^ 3 + ‖x.p‖ ^ 2 / (4 * t) := by
        dsimp [A, B, u, v, s]
        ring

private theorem qHasTG {d : ℕ} {t : ℝ} (ht : 0 < t) :
    (fun x : GKEK.Phase d =>
      3 * ‖x.q - (t / 2) • x.p‖ ^ 2 / t ^ 3 + ‖x.p‖ ^ 2 / (4 * t)).HasTemperateGrowth := by
  have hq : Function.HasTemperateGrowth (fun x : GKEK.Phase d => x.q) := by
    change Function.HasTemperateGrowth (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d))
    fun_prop
  have hp : Function.HasTemperateGrowth (fun x : GKEK.Phase d => x.p) := by
    change Function.HasTemperateGrowth (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d))
    fun_prop
  have hy : Function.HasTemperateGrowth (fun x : GKEK.Phase d => x.q - (t / 2) • x.p) := by fun_prop
  have hy2 : Function.HasTemperateGrowth (fun x : GKEK.Phase d => ‖x.q - (t / 2) • x.p‖ ^ 2) := by
    change Function.HasTemperateGrowth
      ((fun y : GKEK.Pos d => ‖y‖ ^ 2) ∘ fun x : GKEK.Phase d => x.q - (t / 2) • x.p)
    exact (Function.hasTemperateGrowth_norm_sq (GKEK.Pos d)).comp hy
  have hp2 : Function.HasTemperateGrowth (fun x : GKEK.Phase d => ‖x.p‖ ^ 2) := by
    change Function.HasTemperateGrowth ((fun y : GKEK.Pos d => ‖y‖ ^ 2) ∘ fun x : GKEK.Phase d => x.p)
    exact (Function.hasTemperateGrowth_norm_sq (GKEK.Pos d)).comp hp
  have hcoeff : (fun x : GKEK.Phase d =>
      3 / t ^ 3 * ‖x.q - (t / 2) • x.p‖ ^ 2 + 1 / (4 * t) * ‖x.p‖ ^ 2).HasTemperateGrowth := by
    fun_prop
  have heq : (fun x : GKEK.Phase d =>
      3 * ‖x.q - (t / 2) • x.p‖ ^ 2 / t ^ 3 + ‖x.p‖ ^ 2 / (4 * t)) =
      (fun x => 3 / t ^ 3 * ‖x.q - (t / 2) • x.p‖ ^ 2 + 1 / (4 * t) * ‖x.p‖ ^ 2) := by
    funext x
    field_simp [ne_of_gt ht]
  rw [heq]
  exact hcoeff

private theorem expSubQuadraticDerivativePoly {d : ℕ} (Q : GKEK.Phase d → ℝ)
    (hQ : Function.HasTemperateGrowth Q) (a : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ x : GKEK.Phase d,
      ‖iteratedFDeriv ℝ n (fun y => Real.exp (a - Q y)) x‖ ≤
        C * (1 + ‖x‖) ^ k * Real.exp (a - Q x) := by
  let f : GKEK.Phase d → ℝ := fun x => a - Q x
  have hf : Function.HasTemperateGrowth f := by
    dsimp [f]
    exact (Function.HasTemperateGrowth.const a).sub hQ
  obtain ⟨k, C, hC0, hC⟩ := hf.norm_iteratedFDeriv_le_uniform n
  let D : GKEK.Phase d → ℝ := fun x => (C + 1) * (1 + ‖x‖) ^ k
  have hD : ∀ x i, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i f x‖ ≤ D x ^ i := by
    intro x i hi₁ hi₂
    have hbound := hC i hi₂ x
    have hb : 0 ≤ C := hC0
    have hp : 1 ≤ (1 + ‖x‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg x])
    have h1 : C * (1 + ‖x‖) ^ k ≤ D x := by
      dsimp [D]
      nlinarith [mul_nonneg hb (by positivity : 0 ≤ (1 + ‖x‖) ^ k)]
    have h2 : 1 ≤ D x := by
      dsimp [D]
      nlinarith [mul_nonneg hb (by positivity : 0 ≤ (1 + ‖x‖) ^ k)]
    have hpow : D x ≤ D x ^ i := by
      cases i with
      | zero => omega
      | succ i =>
        rw [pow_succ]
        calc
          D x = 1 * D x := by ring
          _ ≤ D x ^ i * D x :=
            mul_le_mul_of_nonneg_right (one_le_pow₀ h2) (le_trans (by norm_num : (0 : ℝ) ≤ 1) h2)
    calc
      ‖iteratedFDeriv ℝ i f x‖ ≤ C * (1 + ‖x‖) ^ k := hbound
      _ ≤ D x := h1
      _ ≤ D x ^ i := hpow
  have hExp : ∀ x i, i ≤ n →
      ‖iteratedFDeriv ℝ i Real.exp (f x)‖ ≤ Real.exp (f x) := by
    intro x i hi
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
    simp [Real.norm_eq_abs]
  have hcomp (x : GKEK.Phase d) :
      ‖iteratedFDeriv ℝ n (Real.exp ∘ f) x‖ ≤
        (Nat.factorial n : ℝ) * Real.exp (f x) * D x ^ n := by
    exact norm_iteratedFDeriv_comp_le Real.contDiff_exp hf.1 (by simp) x
      (C := Real.exp (f x)) (D := D x) (hExp x) (hD x)
  refine ⟨(Nat.factorial n : ℝ) * (C + 1) ^ n, by positivity, n * k, fun x => ?_⟩
  have hfun : Real.exp ∘ f = fun y => Real.exp (a - Q y) := rfl
  have hc :
      ‖iteratedFDeriv ℝ n (fun y => Real.exp (a - Q y)) x‖ ≤
        (Nat.factorial n : ℝ) * (C + 1) ^ n *
          (Real.exp (a - Q x) * ((1 + ‖x‖) ^ k) ^ n) := by
    have hcomp' := hcomp x
    rw [hfun] at hcomp'
    simpa [f, D, mul_pow, mul_assoc, mul_left_comm, mul_comm] using hcomp' 
  have hpow : ((1 + ‖x‖) ^ k) ^ n = ((1 + ‖x‖) ^ n) ^ k := by
    calc
      ((1 + ‖x‖) ^ k) ^ n = (1 + ‖x‖) ^ (k * n) := by rw [pow_mul]
      _ = (1 + ‖x‖) ^ (n * k) := by rw [Nat.mul_comm]
      _ = ((1 + ‖x‖) ^ n) ^ k := by rw [pow_mul]
  calc
    ‖iteratedFDeriv ℝ n (fun y => Real.exp (a - Q y)) x‖ ≤
        (Nat.factorial n : ℝ) * (C + 1) ^ n *
          (Real.exp (a - Q x) * ((1 + ‖x‖) ^ k) ^ n) := hc
    _ = (Nat.factorial n : ℝ) * (C + 1) ^ n *
          (1 + ‖x‖) ^ (n * k) * Real.exp (a - Q x) := by
      rw [hpow, ← pow_mul]
      ring
/-- Every iterated phase derivative of the retarded kernel has Gaussian decay (the Gaussian
positivity, decay and mass of the Kolmogorov kernel). -/
theorem kernelDerivativeGaussianBound {d : ℕ} {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x : GKEK.Phase d,
      ‖iteratedFDeriv ℝ n (fun y : GKEK.Phase d => retardedKernel t y) x‖ ≤
        C * Real.exp (-c * ‖x‖ ^ 2) := by
  let K : ℝ := Real.rpow (3 / (4 * Real.pi ^ 2 * t ^ 4)) ((d : ℝ) / 2)
  let Q : GKEK.Phase d → ℝ := fun x =>
    3 * ‖x.q - (t / 2) • x.p‖ ^ 2 / t ^ 3 + ‖x.p‖ ^ 2 / (4 * t)
  have hK : 0 < K := by dsimp [K]; exact Real.rpow_pos_of_pos (by positivity) _
  have hQ : Function.HasTemperateGrowth Q := by
    dsimp [Q]
    exact qHasTG ht
  obtain ⟨a, ha, hcoer⟩ := quadraticCoercive ht
  obtain ⟨C₁, hC₁, m, hpoly⟩ := expSubQuadraticDerivativePoly Q hQ (Real.log K) n
  have hkerne (x : GKEK.Phase d) :
      retardedKernel t x = Real.exp (Real.log K - Q x) := by
    have hkernel : retardedKernel t x = K * Real.exp (-Q x) := by
      simp only [retardedKernel]
      split_ifs
      · rfl
    calc
      retardedKernel t x = K * Real.exp (-Q x) := hkernel
      _ = Real.exp (Real.log K - Q x) := by
        calc
          K * Real.exp (-Q x) = Real.exp (Real.log K) * Real.exp (-Q x) := by rw [Real.exp_log hK]
          _ = Real.exp (Real.log K + -Q x) := by rw [← Real.exp_add]
          _ = Real.exp (Real.log K - Q x) := by
            apply congrArg Real.exp
            ring
  have hfun : (fun y : GKEK.Phase d => retardedKernel t y) =
      fun y => Real.exp (Real.log K - Q y) := funext hkerne
  have htail := polyExpBound a ha m
  refine ⟨C₁ * K * htail.choose, a / 2, ?_, ?_, fun x => ?_⟩
  · exact mul_pos (mul_pos hC₁ hK) htail.choose_spec.1
  · exact half_pos ha
  · have hderiv := hpoly x
    rw [← hfun] at hderiv
    have hkernelExp : Real.exp (Real.log K - Q x) = K * Real.exp (-Q x) := by
      calc
        Real.exp (Real.log K - Q x) = Real.exp (Real.log K) * Real.exp (-Q x) := by
          rw [sub_eq_add_neg, ← Real.exp_add]
        _ = K * Real.exp (-Q x) := by rw [Real.exp_log hK]
    have hexpbound : Real.exp (-Q x) ≤ Real.exp (-(a * ‖x‖ ^ 2)) :=
      Real.exp_le_exp.mpr (by nlinarith [hcoer x])
    have htailx := htail.choose_spec.2 ‖x‖ (norm_nonneg x)
    calc
      ‖iteratedFDeriv ℝ n (fun y : GKEK.Phase d => retardedKernel t y) x‖ ≤
          C₁ * (1 + ‖x‖) ^ m * Real.exp (Real.log K - Q x) := hderiv
      _ = C₁ * K * ((1 + ‖x‖) ^ m * Real.exp (-Q x)) := by rw [hkernelExp]; ring
      _ ≤ C₁ * K * ((1 + ‖x‖) ^ m * Real.exp (-(a * ‖x‖ ^ 2))) := by
        have hpoly_nonneg : 0 ≤ (1 + ‖x‖) ^ m := by positivity
        have hcoeff : 0 ≤ C₁ * K := by positivity
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexpbound hpoly_nonneg) hcoeff
      _ ≤ C₁ * K * htail.choose * Real.exp (-(a / 2) * ‖x‖ ^ 2) := by
        have hcoeff : 0 ≤ C₁ * K := by positivity
        have htailx' : (1 + ‖x‖) ^ m * Real.exp (-(a * ‖x‖ ^ 2)) ≤
            htail.choose * Real.exp (-(a / 2) * ‖x‖ ^ 2) := by
          simpa only [neg_mul] using htailx
        calc
          C₁ * K * ((1 + ‖x‖) ^ m * Real.exp (-(a * ‖x‖ ^ 2))) ≤
              C₁ * K * (htail.choose * Real.exp (-(a / 2) * ‖x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left htailx' hcoeff
          _ = C₁ * K * htail.choose * Real.exp (-(a / 2) * ‖x‖ ^ 2) := by ring

private theorem gaussianIntegral {d : ℕ} {b : ℝ} (hb : 0 < b) :
    ∫ x : GKEK.Pos d, Real.exp (-b * ‖x‖ ^ 2) ∂volume =
      (Real.pi / b) ^ ((d : ℝ) / 2) := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  simp [GKEK.Pos]
private theorem gaussianIntegrable {d : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : GKEK.Pos d => Real.exp (-b * ‖x‖ ^ 2)) := by
  apply Integrable.of_integral_ne_zero
  rw [gaussianIntegral hb]
  exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _).ne'
private theorem shiftedGaussianIntegral {d : ℕ} {b : ℝ} (hb : 0 < b)
    (v : GKEK.Pos d) :
    ∫ x : GKEK.Pos d, Real.exp (-b * ‖x - v‖ ^ 2) ∂volume =
      (Real.pi / b) ^ ((d : ℝ) / 2) := by
  have hmp : MeasurePreserving (fun x : GKEK.Pos d => x + -v) volume volume :=
    MeasureTheory.measurePreserving_add_right volume (-v)
  have h := hmp.integral_comp (MeasurableEquiv.addRight (-v)).measurableEmbedding
    (fun x : GKEK.Pos d => Real.exp (-b * ‖x‖ ^ 2))
  have h' : (∫ x : GKEK.Pos d, Real.exp (-b * ‖x - v‖ ^ 2) ∂volume) =
      ∫ x : GKEK.Pos d, Real.exp (-b * ‖x‖ ^ 2) ∂volume := by
    simpa [sub_eq_add_neg] using h
  rw [h', gaussianIntegral hb]
private noncomputable def factoredKernel {d : ℕ} (t : ℝ) (p q : GKEK.Pos d) : ℝ :=
  Real.rpow (3 / (4 * Real.pi ^ 2 * t ^ 4)) ((d : ℝ) / 2) *
    Real.exp (-(1 / (4 * t)) * ‖p‖ ^ 2) *
    Real.exp (-(3 / t ^ 3) * ‖q - (t / 2) • p‖ ^ 2)
private theorem kernel_factor {d : ℕ} {t : ℝ} (ht : 0 < t) (p q : GKEK.Pos d) :
    retardedKernel t (GKEK.Phase.mk q p) = factoredKernel t p q := by
  have hexp : Real.exp (-(3 * ‖q - (t / 2) • p‖ ^ 2 / t ^ 3 + ‖p‖ ^ 2 / (4 * t))) =
      Real.exp (-(1 / (4 * t)) * ‖p‖ ^ 2) *
        Real.exp (-(3 / t ^ 3) * ‖q - (t / 2) • p‖ ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [ne_of_gt ht]
    ring
  simp only [retardedKernel, ht, ite_true, factoredKernel, GKEK.Phase.q,
    GKEK.Phase.p, GKEK.Phase.mk]
  rw [hexp]
  ring
set_option maxHeartbeats 400000 in
private theorem productKernelIntegrable {d : ℕ} {t : ℝ} (ht : 0 < t) :
    Integrable (fun z : GKEK.Pos d × GKEK.Pos d => factoredKernel t z.1 z.2)
      (volume.prod volume) := by
  have hA : 0 < 3 / t ^ 3 := by positivity
  have hB : 0 < 1 / (4 * t) := by positivity
  have hGq := gaussianIntegrable (d := d) hA
  have hGp := gaussianIntegrable (d := d) hB
  have hqInt := gaussianIntegral (d := d) hA
  have hK : 0 < Real.rpow (3 / (4 * Real.pi ^ 2 * t ^ 4)) ((d : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hmeas : AEStronglyMeasurable
      (fun z : GKEK.Pos d × GKEK.Pos d => factoredKernel t z.1 z.2) (volume.prod volume) := by
    have hc : Continuous (fun z : GKEK.Pos d × GKEK.Pos d => factoredKernel t z.1 z.2) := by
      unfold factoredKernel
      fun_prop
    exact hc.aestronglyMeasurable
  rw [integrable_prod_iff hmeas]
  constructor
  · filter_upwards [] with p
    let c : ℝ := Real.rpow (3 / (4 * Real.pi ^ 2 * t ^ 4)) ((d : ℝ) / 2) *
      Real.exp (-(1 / (4 * t)) * ‖p‖ ^ 2)
    have hshift : Integrable (fun q : GKEK.Pos d =>
        Real.exp (-(3 / t ^ 3) * ‖q - (t / 2) • p‖ ^ 2)) := by
      have hm : MeasurePreserving (fun q : GKEK.Pos d => q + -((t / 2) • p)) volume volume :=
        MeasureTheory.measurePreserving_add_right volume (-((t / 2) • p))
      have hh := (hm.integrable_comp hGq.aestronglyMeasurable).mpr hGq
      convert hh using 1
      · congr 1
    have hfun : (fun q : GKEK.Pos d => factoredKernel t p q) =
        fun q => c * Real.exp (-(3 / t ^ 3) * ‖q - (t / 2) • p‖ ^ 2) := by
      funext q
      dsimp [factoredKernel, c]
    rw [hfun]
    exact hshift.const_mul c
  · have hnorm (p : GKEK.Pos d) :
        ∫ q : GKEK.Pos d, ‖factoredKernel t p q‖ ∂volume =
          (Real.rpow (3 / (4 * Real.pi ^ 2 * t ^ 4)) ((d : ℝ) / 2) *
            ((Real.pi / (3 / t ^ 3)) ^ ((d : ℝ) / 2)) *
            Real.exp (-(1 / (4 * t)) * ‖p‖ ^ 2)) := by
      calc
        ∫ q : GKEK.Pos d, ‖factoredKernel t p q‖ ∂volume =
            ∫ q : GKEK.Pos d, factoredKernel t p q ∂volume := by
              apply integral_congr_ae
              exact ae_of_all _ fun q => by
                change ‖factoredKernel t p q‖ = factoredKernel t p q
                have hF : 0 ≤ factoredKernel t p q := by
                  unfold factoredKernel
                  positivity
                rw [Real.norm_eq_abs, abs_of_nonneg hF]
        _ = (Real.rpow (3 / (4 * Real.pi ^ 2 * t ^ 4)) ((d : ℝ) / 2) *
              Real.exp (-(1 / (4 * t)) * ‖p‖ ^ 2)) *
              ∫ q : GKEK.Pos d,
                Real.exp (-(3 / t ^ 3) * ‖q - (t / 2) • p‖ ^ 2) ∂volume := by
              simp only [factoredKernel]
              rw [integral_const_mul]
        _ = Real.rpow (3 / (4 * Real.pi ^ 2 * t ^ 4)) ((d : ℝ) / 2) *
              ((Real.pi / (3 / t ^ 3)) ^ ((d : ℝ) / 2)) *
              Real.exp (-(1 / (4 * t)) * ‖p‖ ^ 2) := by
              rw [shiftedGaussianIntegral (d := d) hA ((t / 2) • p)]
              ring
    have hboundInt : Integrable (fun p : GKEK.Pos d =>
        (Real.rpow (3 / (4 * Real.pi ^ 2 * t ^ 4)) ((d : ℝ) / 2) *
          ((Real.pi / (3 / t ^ 3)) ^ ((d : ℝ) / 2)) *
          Real.exp (-(1 / (4 * t)) * ‖p‖ ^ 2))) volume := by
      exact hGp.const_mul (Real.rpow (3 / (4 * Real.pi ^ 2 * t ^ 4)) ((d : ℝ) / 2) *
        ((Real.pi / (3 / t ^ 3)) ^ ((d : ℝ) / 2)))
    exact hboundInt.congr (ae_of_all _ fun p => (hnorm p).symm)
set_option maxHeartbeats 400000 in
private theorem kernelProductMass {d : ℕ} {t : ℝ} (ht : 0 < t) :
    ∫ z : GKEK.Pos d × GKEK.Pos d, factoredKernel t z.1 z.2 ∂(volume.prod volume) =
      Real.rpow (3 / (4 * Real.pi ^ 2 * t ^ 4)) ((d : ℝ) / 2) *
        (Real.pi / (3 / t ^ 3)) ^ ((d : ℝ) / 2) *
        (Real.pi / (1 / (4 * t))) ^ ((d : ℝ) / 2) := by
  let A : ℝ := 3 / t ^ 3
  let B : ℝ := 1 / (4 * t)
  let u : ℝ := (d : ℝ) / 2
  let K : ℝ := Real.rpow (3 / (4 * Real.pi ^ 2 * t ^ 4)) u
  let Iq : ℝ := (Real.pi / A) ^ u
  let Ip : ℝ := (Real.pi / B) ^ u
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hprodInt := productKernelIntegrable (d := d) ht
  have hinner (p : GKEK.Pos d) :
      ∫ q : GKEK.Pos d, factoredKernel t p q ∂volume =
        K * Real.exp (-B * ‖p‖ ^ 2) * Iq := by
    change ∫ q : GKEK.Pos d,
        (K * Real.exp (-B * ‖p‖ ^ 2)) *
          Real.exp (-A * ‖q - (t / 2) • p‖ ^ 2) ∂volume = _
    rw [integral_const_mul]
    rw [shiftedGaussianIntegral (d := d) hA ((t / 2) • p)]
  have hprodEq :
      ∫ z : GKEK.Pos d × GKEK.Pos d, factoredKernel t z.1 z.2 ∂(volume.prod volume) =
        K * Iq * Ip := by
    calc
      ∫ z : GKEK.Pos d × GKEK.Pos d, factoredKernel t z.1 z.2 ∂(volume.prod volume) =
          ∫ p : GKEK.Pos d, ∫ q : GKEK.Pos d, factoredKernel t p q ∂volume ∂volume :=
        integral_prod _ hprodInt
      _ = ∫ p : GKEK.Pos d, (K * Iq) * Real.exp (-B * ‖p‖ ^ 2) ∂volume := by
        congr 1
        funext p
        rw [hinner p]
        ring
      _ = K * Iq * Ip := by
        rw [integral_const_mul, gaussianIntegral hB]
  simpa [K, Iq, Ip, A, B, u] using hprodEq

private theorem phaseKernelUnswapped {d : ℕ} {t : ℝ} (ht : 0 < t) :
    ∫ x : GKEK.Phase d, retardedKernel t x ∂volume =
      ∫ z : GKEK.Pos d × GKEK.Pos d, factoredKernel t z.2 z.1 ∂(volume.prod volume) := by
  have hMP := WithLp.volume_preserving_ofLp (GKEK.Pos d) (GKEK.Pos d)
  have hEmb : MeasurableEmbedding (WithLp.ofLp : GKEK.Phase d → GKEK.Pos d × GKEK.Pos d) := by
    let e : GKEK.Phase d ≃ᵐ GKEK.Pos d × GKEK.Pos d :=
      (MeasurableEquiv.toLp 2 (GKEK.Pos d × GKEK.Pos d)).symm
    change MeasurableEmbedding e
    exact e.measurableEmbedding
  have hkernelEq (x : GKEK.Phase d) :
      retardedKernel t x = factoredKernel t x.p x.q := by
    have hx : GKEK.Phase.mk x.q x.p = x := by
      change WithLp.toLp 2 (WithLp.ofLp x) = x
      exact WithLp.toLp_ofLp 2 x
    rw [← hx]
    exact kernel_factor ht x.p x.q
  calc
    ∫ x : GKEK.Phase d, retardedKernel t x ∂volume =
        ∫ x : GKEK.Phase d, factoredKernel t x.p x.q ∂volume := by
          apply integral_congr_ae
          exact ae_of_all _ hkernelEq
    _ = ∫ z : GKEK.Pos d × GKEK.Pos d, factoredKernel t z.2 z.1 ∂(volume.prod volume) := by
      simpa [GKEK.Phase.p, GKEK.Phase.q, Measure.volume_eq_prod] using
        (hMP.integral_comp hEmb (fun z : GKEK.Pos d × GKEK.Pos d => factoredKernel t z.2 z.1))

private theorem productSwapIntegral {d : ℕ} {t : ℝ} (ht : 0 < t) :
    ∫ z : GKEK.Pos d × GKEK.Pos d, factoredKernel t z.2 z.1 ∂(volume.prod volume) =
      ∫ z : GKEK.Pos d × GKEK.Pos d, factoredKernel t z.1 z.2 ∂(volume.prod volume) := by
  have hInt := productKernelIntegrable (d := d) ht
  have hSwap := hInt.swap
  calc
    ∫ z : GKEK.Pos d × GKEK.Pos d, factoredKernel t z.2 z.1 ∂(volume.prod volume) =
        ∫ p : GKEK.Pos d, ∫ q : GKEK.Pos d, factoredKernel t p q ∂volume ∂volume :=
      integral_prod_symm _ hSwap
    _ = ∫ z : GKEK.Pos d × GKEK.Pos d, factoredKernel t z.1 z.2 ∂(volume.prod volume) :=
      (integral_prod _ hInt).symm

private theorem kernelIntegralFactors {d : ℕ} {t : ℝ} (ht : 0 < t) :
    ∫ x : GKEK.Phase d, retardedKernel t x ∂volume =
      Real.rpow (3 / (4 * Real.pi ^ 2 * t ^ 4)) ((d : ℝ) / 2) *
        (Real.pi / (3 / t ^ 3)) ^ ((d : ℝ) / 2) *
        (Real.pi / (1 / (4 * t))) ^ ((d : ℝ) / 2) := by
  calc
    ∫ x : GKEK.Phase d, retardedKernel t x ∂volume =
        ∫ z : GKEK.Pos d × GKEK.Pos d, factoredKernel t z.2 z.1 ∂(volume.prod volume) :=
      phaseKernelUnswapped ht
    _ = ∫ z : GKEK.Pos d × GKEK.Pos d, factoredKernel t z.1 z.2 ∂(volume.prod volume) :=
      productSwapIntegral ht
    _ = _ := kernelProductMass ht

private theorem kernelGaussianConstants {d : ℕ} {t : ℝ} (ht : 0 < t) :
    Real.rpow (3 / (4 * Real.pi ^ 2 * t ^ 4)) ((d : ℝ) / 2) *
        (Real.pi / (3 / t ^ 3)) ^ ((d : ℝ) / 2) *
        (Real.pi / (1 / (4 * t))) ^ ((d : ℝ) / 2) = 1 := by
  let u : ℝ := (d : ℝ) / 2
  let X : ℝ := 3 / (4 * Real.pi ^ 2 * t ^ 4)
  let Y : ℝ := 4 * Real.pi ^ 2 * t ^ 4 / 3
  have hX : 0 < X := by dsimp [X]; positivity
  have hA : 0 < 3 / t ^ 3 := by positivity
  have hB : 0 < 1 / (4 * t) := by positivity
  have hbase : (Real.pi / (3 / t ^ 3)) * (Real.pi / (1 / (4 * t))) = Y := by
    dsimp [Y]
    field_simp [ne_of_gt ht]
  have hcombined :
      (Real.pi / (3 / t ^ 3)) ^ u * (Real.pi / (1 / (4 * t))) ^ u = Y ^ u := by
    calc
      (Real.pi / (3 / t ^ 3)) ^ u * (Real.pi / (1 / (4 * t))) ^ u =
          ((Real.pi / (3 / t ^ 3)) * (Real.pi / (1 / (4 * t))) ) ^ u := by
            symm
            exact Real.mul_rpow (by positivity) (by positivity)
      _ = Y ^ u := by rw [hbase]
  have hxy : X * Y = 1 := by
    dsimp [X, Y]
    field_simp [ne_of_gt ht]
  calc
    Real.rpow X u * (Real.pi / (3 / t ^ 3)) ^ u *
        (Real.pi / (1 / (4 * t))) ^ u = Real.rpow X u * Y ^ u := by
          rw [mul_assoc, hcombined]
    _ = Real.rpow (X * Y) u := by
      symm
      exact Real.mul_rpow (le_of_lt hX) (by positivity)
    _ = 1 := by rw [hxy]; simp

/-- The positive-time retarded kernel has total mass one (the Gaussian positivity, decay and mass of
the Kolmogorov kernel). -/
theorem kernelMassOne {d : ℕ} {t : ℝ} (ht : 0 < t) :
    ∫ x : GKEK.Phase d, retardedKernel t x ∂volume = 1 := by
  rw [kernelIntegralFactors ht, kernelGaussianConstants ht]


/-- The retarded kernel is positive, smooth, has Gaussian-decaying derivatives of every order, and
has total mass one for every positive time (the Gaussian positivity, decay and mass of the
Kolmogorov kernel). -/
theorem kernelPos {d : ℕ} {t : ℝ} (ht : 0 < t) :
    (∀ x : GKEK.Phase d, 0 < retardedKernel t x) ∧
    ContDiff ℝ ∞ (fun x : GKEK.Phase d => retardedKernel t x) ∧
    (∀ n : ℕ, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ x : GKEK.Phase d,
        ‖iteratedFDeriv ℝ n (fun y : GKEK.Phase d => retardedKernel t y) x‖ ≤
          C * Real.exp (-c * ‖x‖ ^ 2)) ∧
    ∫ x : GKEK.Phase d, retardedKernel t x ∂volume = 1 := by
  refine ⟨kernelPositive ht, kernelSmooth ht, ?_, kernelMassOne ht⟩
  intro n
  exact kernelDerivativeGaussianBound ht n

end GKEK.Internal.Regularity

end
