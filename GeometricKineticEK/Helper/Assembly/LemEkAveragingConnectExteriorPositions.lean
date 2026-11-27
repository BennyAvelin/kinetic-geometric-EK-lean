/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.Defs

/-!
# Exterior connectors for the kinetic averaging argument
-/

@[expose] public section

open Set
open scoped NNReal

namespace GKEK.Internal.Assembly

private def exteriorStep (s : ℝ) : ℝ := 3 * s ^ 2 - 2 * s ^ 3
private def exteriorStart (s : ℝ) : ℝ := s * (1 - s) ^ 2
private def exteriorEnd (s : ℝ) : ℝ := s ^ 2 * (s - 1)
private def exteriorBump (s : ℝ) : ℝ := s ^ 2 * (1 - s) ^ 2

private def exteriorStepD (s : ℝ) : ℝ := 6 * s - 6 * s ^ 2
private def exteriorStartD (s : ℝ) : ℝ := 1 - 4 * s + 3 * s ^ 2
private def exteriorEndD (s : ℝ) : ℝ := 3 * s ^ 2 - 2 * s
private def exteriorBumpD (s : ℝ) : ℝ := 2 * s - 6 * s ^ 2 + 4 * s ^ 3

private def exteriorStepDD (s : ℝ) : ℝ := 6 - 12 * s
private def exteriorStartDD (s : ℝ) : ℝ := -4 + 6 * s
private def exteriorEndDD (s : ℝ) : ℝ := 6 * s - 2
private def exteriorBumpDD (s : ℝ) : ℝ := 2 - 12 * s + 12 * s ^ 2

private noncomputable def exteriorParameter (T t : ℝ) : ℝ := T⁻¹ * t

private theorem exteriorCoefficientBounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ exteriorStep s ∧ exteriorStep s ≤ 1 ∧
    0 ≤ exteriorStart s ∧ exteriorStart s ≤ 1 ∧
    exteriorEnd s ≤ 0 ∧ -exteriorEnd s ≤ 1 ∧
    |exteriorStepDD s| ≤ 18 ∧ |exteriorStartDD s| ≤ 10 ∧
    |exteriorEndDD s| ≤ 8 ∧ |exteriorBumpDD s| ≤ 26 := by
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have hsqS : s ^ 2 ≤ 1 := by
    have hmul := mul_nonneg hs0 (by linarith : 0 ≤ 1 - s)
    nlinarith
  have hsqOne : (1 - s) ^ 2 ≤ 1 := by
    have hmul := mul_nonneg (by linarith : 0 ≤ 1 - s) hs0
    nlinarith
  have hu0 : 0 ≤ exteriorStep s := by
    rw [show exteriorStep s = s ^ 2 * (3 - 2 * s) by dsimp [exteriorStep]; ring]
    exact mul_nonneg (sq_nonneg _) (by linarith)
  have hu1 : exteriorStep s ≤ 1 := by
    have hidentity : 1 - exteriorStep s = (1 - s) ^ 2 * (1 + 2 * s) := by
      dsimp [exteriorStep]
      ring
    have hnonneg : 0 ≤ (1 - s) ^ 2 * (1 + 2 * s) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  have ha0 : 0 ≤ exteriorStart s := by
    dsimp [exteriorStart]
    positivity
  have ha1 : exteriorStart s ≤ 1 := by
    have hidentity : exteriorStart s = s * (1 - s) ^ 2 := rfl
    rw [hidentity]
    calc
      s * (1 - s) ^ 2 ≤ s * 1 := mul_le_mul_of_nonneg_left hsqOne hs0
      _ ≤ 1 := by simpa using hs1
  have hb0 : exteriorEnd s ≤ 0 := by
    rw [show exteriorEnd s = -(s ^ 2 * (1 - s)) by dsimp [exteriorEnd]; ring]
    exact neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (by linarith))
  have hb1 : -exteriorEnd s ≤ 1 := by
    rw [show -exteriorEnd s = s ^ 2 * (1 - s) by dsimp [exteriorEnd]; ring]
    calc
      s ^ 2 * (1 - s) ≤ 1 * (1 - s) :=
        mul_le_mul_of_nonneg_right hsqS (by linarith)
      _ ≤ 1 := by simpa using hs0
  have hstepDD : |exteriorStepDD s| ≤ 18 := by
    rw [show exteriorStepDD s = 6 - 12 * s by rfl, abs_le]
    constructor
    · nlinarith
    · nlinarith
  have hstartDD : |exteriorStartDD s| ≤ 10 := by
    rw [show exteriorStartDD s = -4 + 6 * s by rfl, abs_le]
    constructor <;> nlinarith
  have hendDD : |exteriorEndDD s| ≤ 8 := by
    rw [show exteriorEndDD s = 6 * s - 2 by rfl, abs_le]
    constructor <;> nlinarith
  have hbumpDD : |exteriorBumpDD s| ≤ 26 := by
    rw [show exteriorBumpDD s = 2 - 12 * s + 12 * s ^ 2 by rfl, abs_le]
    constructor <;> nlinarith
  exact ⟨hu0, hu1, ha0, ha1, hb0, hb1, hstepDD, hstartDD, hendDD, hbumpDD⟩

private theorem exteriorLeftCoefficientBounds {s δ : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hsδ : s ≤ δ) (hδ : δ ≤ 1) :
    0 ≤ exteriorStep s ∧ exteriorStep s ≤ 3 * δ ^ 2 ∧
    0 ≤ exteriorStart s ∧ exteriorStart s ≤ δ ∧
    exteriorEnd s ≤ 0 ∧ -exteriorEnd s ≤ δ ^ 2 := by
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have hsqS : s ^ 2 ≤ δ ^ 2 := by
    have hmul := mul_nonneg (show 0 ≤ δ - s by linarith) (show 0 ≤ δ + s by linarith)
    nlinarith
  have hsqOne : (1 - s) ^ 2 ≤ 1 := by
    have hmul := mul_nonneg (by linarith : 0 ≤ 1 - s) hs0
    nlinarith
  have hu0 : 0 ≤ exteriorStep s := by
    rw [show exteriorStep s = s ^ 2 * (3 - 2 * s) by dsimp [exteriorStep]; ring]
    exact mul_nonneg (sq_nonneg _) (by linarith)
  have hu1 : exteriorStep s ≤ 3 * δ ^ 2 := by
    rw [show exteriorStep s = s ^ 2 * (3 - 2 * s) by dsimp [exteriorStep]; ring]
    calc
      s ^ 2 * (3 - 2 * s) ≤ s ^ 2 * 3 := by gcongr; linarith
      _ ≤ δ ^ 2 * 3 := by gcongr
      _ = 3 * δ ^ 2 := by ring
  have ha0 : 0 ≤ exteriorStart s := (exteriorCoefficientBounds hs).2.2.1
  have ha1 : exteriorStart s ≤ δ := by
    calc
      exteriorStart s = s * (1 - s) ^ 2 := rfl
      _ ≤ s * 1 := mul_le_mul_of_nonneg_left hsqOne hs0
      _ ≤ δ := by simpa using hsδ
  have hb0 : exteriorEnd s ≤ 0 := by
    rw [show exteriorEnd s = -(s ^ 2 * (1 - s)) by dsimp [exteriorEnd]; ring]
    exact neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (by linarith))
  have hb1 : -exteriorEnd s ≤ δ ^ 2 := by
    rw [show -exteriorEnd s = s ^ 2 * (1 - s) by dsimp [exteriorEnd]; ring]
    calc
      s ^ 2 * (1 - s) ≤ s ^ 2 * 1 := by gcongr; linarith
      _ ≤ δ ^ 2 := by simpa using hsqS
  exact ⟨hu0, hu1, ha0, ha1, hb0, hb1⟩

private theorem exteriorRightCoefficientBounds {s δ : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hsδ : 1 - δ ≤ s) (hδ : δ ≤ 1) :
    0 ≤ 1 - exteriorStep s ∧ 1 - exteriorStep s ≤ 3 * δ ^ 2 ∧
    0 ≤ exteriorStart s ∧ exteriorStart s ≤ δ ^ 2 ∧
    exteriorEnd s ≤ 0 ∧ -exteriorEnd s ≤ δ := by
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have hdist : 0 ≤ 1 - s := by linarith
  have hsqDist : (1 - s) ^ 2 ≤ δ ^ 2 := by
    have hmul := mul_nonneg (show 0 ≤ s - (1 - δ) by linarith)
      (show 0 ≤ s + (1 - δ) by linarith)
    nlinarith
  have hsqS : s ^ 2 ≤ 1 := by
    have hmul := mul_nonneg hs0 (by linarith : 0 ≤ 1 - s)
    nlinarith
  have hu0 : 0 ≤ 1 - exteriorStep s := by
    have hidentity : 1 - exteriorStep s = (1 - s) ^ 2 * (1 + 2 * s) := by
      dsimp [exteriorStep]
      ring
    rw [hidentity]
    exact mul_nonneg (sq_nonneg _) (by linarith)
  have hu1 : 1 - exteriorStep s ≤ 3 * δ ^ 2 := by
    rw [show 1 - exteriorStep s = (1 - s) ^ 2 * (1 + 2 * s) by
      dsimp [exteriorStep]; ring]
    calc
      (1 - s) ^ 2 * (1 + 2 * s) ≤ (1 - s) ^ 2 * 3 := by gcongr; linarith
      _ ≤ δ ^ 2 * 3 := by gcongr
      _ = 3 * δ ^ 2 := by ring
  have ha0 : 0 ≤ exteriorStart s := by
    dsimp [exteriorStart]
    positivity
  have ha1 : exteriorStart s ≤ δ ^ 2 := by
    calc
      exteriorStart s = s * (1 - s) ^ 2 := rfl
      _ ≤ 1 * (1 - s) ^ 2 := by gcongr
      _ ≤ 1 * δ ^ 2 := by gcongr
      _ = δ ^ 2 := by ring
  have hb0 : exteriorEnd s ≤ 0 := by
    rw [show exteriorEnd s = -(s ^ 2 * (1 - s)) by dsimp [exteriorEnd]; ring]
    exact neg_nonpos.mpr (mul_nonneg (sq_nonneg _) hdist)
  have hb1 : -exteriorEnd s ≤ δ := by
    rw [show -exteriorEnd s = s ^ 2 * (1 - s) by dsimp [exteriorEnd]; ring]
    calc
      s ^ 2 * (1 - s) ≤ 1 * (1 - s) := mul_le_mul_of_nonneg_right hsqS hdist
      _ ≤ δ := by linarith
  exact ⟨hu0, hu1, ha0, ha1, hb0, hb1⟩

private theorem exteriorFirstDerivativeBounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ exteriorStepD s ∧ |exteriorStartD s| ≤ 8 ∧
      |exteriorEndD s| ≤ 5 := by
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have hsq : s ^ 2 ≤ 1 := by
    have hmul := mul_nonneg hs0 (by linarith : 0 ≤ 1 - s)
    nlinarith
  have hu : 0 ≤ exteriorStepD s := by
    rw [show exteriorStepD s = 6 * s * (1 - s) by dsimp [exteriorStepD]; ring]
    positivity
  have ha : |exteriorStartD s| ≤ 8 := by
    rw [show exteriorStartD s = 1 - 4 * s + 3 * s ^ 2 by rfl, abs_le]
    constructor <;> nlinarith
  have hb : |exteriorEndD s| ≤ 5 := by
    rw [show exteriorEndD s = 3 * s ^ 2 - 2 * s by rfl, abs_le]
    constructor <;> nlinarith
  exact ⟨hu, ha, hb⟩

private theorem exteriorStepDerivativeLower {s δ : ℝ}
    (hleft : δ ≤ s) (hright : s ≤ 1 - δ) :
    6 * δ * (1 - δ) ≤ exteriorStepD s := by
  have hprod : 0 ≤ (s - δ) * (1 - δ - s) :=
    mul_nonneg (sub_nonneg.mpr (by linarith)) (sub_nonneg.mpr hright)
  have hdiff : 0 ≤ exteriorStepD s - 6 * δ * (1 - δ) := by
    rw [show exteriorStepD s = 6 * s * (1 - s) by
      dsimp [exteriorStepD]; ring]
    rw [show 6 * s * (1 - s) - 6 * δ * (1 - δ) =
      6 * ((s - δ) * (1 - δ - s)) by ring]
    nlinarith [hprod]
  linarith

private theorem norm_two_smul_le {d : ℕ} (a b : ℝ) (x y : GKEK.Pos d) :
    ‖a • x + b • y‖ ≤ |a| * ‖x‖ + |b| * ‖y‖ := by
  calc
    ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
    _ = |a| * ‖x‖ + |b| * ‖y‖ := by simp [norm_smul]

private theorem norm_three_smul_le {d : ℕ} (a b c : ℝ)
    (x y z : GKEK.Pos d) :
    ‖a • x + b • y + c • z‖ ≤
      |a| * ‖x‖ + |b| * ‖y‖ + |c| * ‖z‖ := by
  calc
    ‖a • x + b • y + c • z‖ ≤ ‖a • x + b • y‖ + ‖c • z‖ := norm_add_le _ _
    _ ≤ (|a| * ‖x‖ + |b| * ‖y‖) + |c| * ‖z‖ :=
      add_le_add (norm_two_smul_le a b x y) (by simp [norm_smul])

private theorem norm_four_smul_le {d : ℕ} (a b c e : ℝ)
    (x y z w : GKEK.Pos d) :
    ‖a • x + b • y + c • z + e • w‖ ≤
      |a| * ‖x‖ + |b| * ‖y‖ + |c| * ‖z‖ + |e| * ‖w‖ := by
  calc
    ‖a • x + b • y + c • z + e • w‖ ≤
        ‖a • x + b • y + c • z‖ + ‖e • w‖ := norm_add_le _ _
    _ ≤ (|a| * ‖x‖ + |b| * ‖y‖ + |c| * ‖z‖) + |e| * ‖w‖ :=
      add_le_add (norm_three_smul_le a b c x y z) (by simp [norm_smul])

private theorem norm_add_lower {d : ℕ} (x y : GKEK.Pos d) :
    ‖x‖ ≤ ‖x + y‖ + ‖y‖ := by
  calc
    ‖x‖ = ‖(x + y) - y‖ := by congr 1; abel
    _ ≤ ‖x + y‖ + ‖y‖ := norm_sub_le _ _

private theorem exteriorEnergy_gt {d : ℕ} (R θ : ℝ) (r p : GKEK.Pos d)
    (hR : 0 < R) (h : R < ‖r‖ ∨ R < ‖p - θ • r‖) :
    R ^ 2 < ‖r‖ ^ 2 + ‖p - θ • r‖ ^ 2 := by
  rcases h with hr | hp
  · nlinarith [sq_nonneg (‖r‖ - R), sq_nonneg ‖p - θ • r‖]
  · nlinarith [sq_nonneg (‖p - θ • r‖ - R), sq_nonneg ‖r‖]


private noncomputable def exteriorConnectorPosition {d : ℕ} (T : ℝ)
    (r₀ r₁ p₀ p₁ : GKEK.Pos d) (t : ℝ) : GKEK.Pos d :=
  r₀ + exteriorStep (exteriorParameter T t) • (r₁ - r₀) +
    (exteriorStart (exteriorParameter T t) * T) • p₀ +
    (exteriorEnd (exteriorParameter T t) * T) • p₁

private noncomputable def exteriorConnectorMomentum {d : ℕ} (T : ℝ)
    (r₀ r₁ p₀ p₁ : GKEK.Pos d) (t : ℝ) : GKEK.Pos d :=
  (exteriorStepD (exteriorParameter T t) * T⁻¹) • (r₁ - r₀) +
    exteriorStartD (exteriorParameter T t) • p₀ +
    exteriorEndD (exteriorParameter T t) • p₁

private noncomputable def exteriorLoopPosition {d : ℕ} (T : ℝ)
    (r p₀ p₁ : GKEK.Pos d) (t : ℝ) : GKEK.Pos d :=
  r + (exteriorStart (exteriorParameter T t) * T) • p₀ +
    (exteriorEnd (exteriorParameter T t) * T) • p₁ +
    exteriorBump (exteriorParameter T t) • r

private noncomputable def exteriorLoopMomentum {d : ℕ} (T : ℝ)
    (r p₀ p₁ : GKEK.Pos d) (t : ℝ) : GKEK.Pos d :=
  exteriorStartD (exteriorParameter T t) • p₀ +
    exteriorEndD (exteriorParameter T t) • p₁ +
    (exteriorBumpD (exteriorParameter T t) * T⁻¹) • r

private theorem exteriorParameter_mem_Icc {T t : ℝ} (hT : 0 < T)
    (ht : t ∈ Icc 0 T) : exteriorParameter T t ∈ Icc (0 : ℝ) 1 := by
  have heq : exteriorParameter T t = t / T := by
    dsimp [exteriorParameter]
    field_simp [ne_of_gt hT]
  rw [heq]
  exact ⟨div_nonneg ht.1 hT.le, (div_le_one hT).2 ht.2⟩

private theorem exteriorConnector_position_zero {d : ℕ} (T : ℝ)
    (r₀ r₁ p₀ p₁ : GKEK.Pos d) :
    exteriorConnectorPosition T r₀ r₁ p₀ p₁ 0 = r₀ := by
  simp [exteriorConnectorPosition, exteriorParameter, exteriorStep,
    exteriorStart, exteriorEnd]

private theorem exteriorConnector_position_end {d : ℕ} (T : ℝ) (hT : 0 < T)
    (r₀ r₁ p₀ p₁ : GKEK.Pos d) :
    exteriorConnectorPosition T r₀ r₁ p₀ p₁ T = r₁ := by
  have hTne : T ≠ 0 := ne_of_gt hT
  simp [exteriorConnectorPosition, exteriorParameter, exteriorStep,
    exteriorStart, exteriorEnd, hTne]
  norm_num

private theorem exteriorConnector_momentum_zero {d : ℕ} (T : ℝ)
    (r₀ r₁ p₀ p₁ : GKEK.Pos d) :
    exteriorConnectorMomentum T r₀ r₁ p₀ p₁ 0 = p₀ := by
  simp [exteriorConnectorMomentum, exteriorParameter, exteriorStepD,
    exteriorStartD, exteriorEndD]

private theorem exteriorConnector_momentum_end {d : ℕ} (T : ℝ) (hT : 0 < T)
    (r₀ r₁ p₀ p₁ : GKEK.Pos d) :
    exteriorConnectorMomentum T r₀ r₁ p₀ p₁ T = p₁ := by
  have hTne : T ≠ 0 := ne_of_gt hT
  simp [exteriorConnectorMomentum, exteriorParameter, exteriorStepD,
    exteriorStartD, exteriorEndD, hTne]
  norm_num

private theorem exteriorLoop_position_zero {d : ℕ} (T : ℝ)
    (r p₀ p₁ : GKEK.Pos d) : exteriorLoopPosition T r p₀ p₁ 0 = r := by
  simp [exteriorLoopPosition, exteriorParameter, exteriorStart,
    exteriorEnd, exteriorBump]

private theorem exteriorLoop_position_end {d : ℕ} (T : ℝ) (hT : 0 < T)
    (r p₀ p₁ : GKEK.Pos d) : exteriorLoopPosition T r p₀ p₁ T = r := by
  have hTne : T ≠ 0 := ne_of_gt hT
  simp [exteriorLoopPosition, exteriorParameter, exteriorStart,
    exteriorEnd, exteriorBump, hTne]

private theorem exteriorLoop_momentum_zero {d : ℕ} (T : ℝ)
    (r p₀ p₁ : GKEK.Pos d) : exteriorLoopMomentum T r p₀ p₁ 0 = p₀ := by
  simp [exteriorLoopMomentum, exteriorParameter, exteriorStartD,
    exteriorEndD, exteriorBumpD]

private theorem exteriorLoop_momentum_end {d : ℕ} (T : ℝ) (hT : 0 < T)
    (r p₀ p₁ : GKEK.Pos d) : exteriorLoopMomentum T r p₀ p₁ T = p₁ := by
  have hTne : T ≠ 0 := ne_of_gt hT
  simp [exteriorLoopMomentum, exteriorParameter, exteriorStartD,
    exteriorEndD, exteriorBumpD, hTne]
  norm_num

private theorem exteriorNormalized_deriv (t T : ℝ) :
    HasDerivAt (fun x : ℝ => exteriorParameter T x) (T⁻¹) t := by
  simpa only [exteriorParameter, id_eq, mul_one] using (hasDerivAt_id t).const_mul T⁻¹

private theorem exteriorStep_deriv (t T : ℝ) :
    HasDerivAt (fun x : ℝ => exteriorStep (exteriorParameter T x))
      (exteriorStepD (exteriorParameter T t) * T⁻¹) t := by
  have hs := exteriorNormalized_deriv t T
  dsimp [exteriorStep, exteriorStepD]
  convert ((hs.pow 2).mul_const 3).sub ((hs.pow 3).mul_const 2) using 1
  · funext x
    dsimp [exteriorParameter]
    ring
  · simp
    ring

private theorem exteriorStart_deriv (t T : ℝ) :
    HasDerivAt (fun x : ℝ => exteriorStart (exteriorParameter T x))
      (exteriorStartD (exteriorParameter T t) * T⁻¹) t := by
  have hs := exteriorNormalized_deriv t T
  have hc : HasDerivAt (fun x : ℝ => 1 - exteriorParameter T x) (-T⁻¹) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub hs using 1; simp
  dsimp [exteriorStart, exteriorStartD]
  convert hs.mul (hc.pow 2) using 1
  · simp
    ring

private theorem exteriorEnd_deriv (t T : ℝ) :
    HasDerivAt (fun x : ℝ => exteriorEnd (exteriorParameter T x))
      (exteriorEndD (exteriorParameter T t) * T⁻¹) t := by
  have hs := exteriorNormalized_deriv t T
  have hc : HasDerivAt (fun x : ℝ => exteriorParameter T x - 1) (T⁻¹) t := by
    convert hs.sub (hasDerivAt_const t (1 : ℝ)) using 1; simp
  dsimp [exteriorEnd, exteriorEndD]
  convert (hs.pow 2).mul hc using 1
  · simp
    ring

private theorem exteriorBump_deriv (t T : ℝ) :
    HasDerivAt (fun x : ℝ => exteriorBump (exteriorParameter T x))
      (exteriorBumpD (exteriorParameter T t) * T⁻¹) t := by
  have hs := exteriorNormalized_deriv t T
  have hc : HasDerivAt (fun x : ℝ => 1 - exteriorParameter T x) (-T⁻¹) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub hs using 1; simp
  dsimp [exteriorBump, exteriorBumpD]
  convert (hs.pow 2).mul (hc.pow 2) using 1
  · simp
    ring

private theorem exteriorStepD_deriv (t T : ℝ) :
    HasDerivAt (fun x : ℝ => exteriorStepD (exteriorParameter T x))
      (exteriorStepDD (exteriorParameter T t) * T⁻¹) t := by
  have hs := exteriorNormalized_deriv t T
  dsimp [exteriorStepD, exteriorStepDD]
  convert (hs.mul_const 6).sub ((hs.pow 2).mul_const 6) using 1
  · funext x
    dsimp
    ring
  · simp
    ring

private theorem exteriorStartD_deriv (t T : ℝ) :
    HasDerivAt (fun x : ℝ => exteriorStartD (exteriorParameter T x))
      (exteriorStartDD (exteriorParameter T t) * T⁻¹) t := by
  have hs := exteriorNormalized_deriv t T
  dsimp [exteriorStartD, exteriorStartDD]
  convert (hasDerivAt_const t (1 : ℝ)).sub
      ((hs.mul_const 4).sub ((hs.pow 2).mul_const 3)) using 1
  · funext x
    dsimp
    ring
  · simp
    ring

private theorem exteriorEndD_deriv (t T : ℝ) :
    HasDerivAt (fun x : ℝ => exteriorEndD (exteriorParameter T x))
      (exteriorEndDD (exteriorParameter T t) * T⁻¹) t := by
  have hs := exteriorNormalized_deriv t T
  dsimp [exteriorEndD, exteriorEndDD]
  convert ((hs.pow 2).mul_const 3).sub (hs.mul_const 2) using 1
  · funext x
    dsimp
    ring
  · simp
    ring

private theorem exteriorBumpD_deriv (t T : ℝ) :
    HasDerivAt (fun x : ℝ => exteriorBumpD (exteriorParameter T x))
      (exteriorBumpDD (exteriorParameter T t) * T⁻¹) t := by
  have hs := exteriorNormalized_deriv t T
  dsimp [exteriorBumpD, exteriorBumpDD]
  convert ((hs.mul_const 2).sub ((hs.pow 2).mul_const 6)).add
      ((hs.pow 3).mul_const 4) using 1
  · funext x
    dsimp
    ring
  · simp
    ring


private theorem exteriorConnector_position_deriv {d : ℕ} (T : ℝ)
    (hT : T ≠ 0) (r₀ r₁ p₀ p₁ : GKEK.Pos d) (t : ℝ) :
    HasDerivAt (fun x => exteriorConnectorPosition T r₀ r₁ p₀ p₁ x)
      (exteriorConnectorMomentum T r₀ r₁ p₀ p₁ t) t := by
  have hu := exteriorStep_deriv t T
  have ha := exteriorStart_deriv t T
  have hb := exteriorEnd_deriv t T
  have h0 : HasDerivAt (fun _ : ℝ => r₀) 0 t := hasDerivAt_const t r₀
  have hu' := hu.smul_const (r₁ - r₀)
  have ha' := (ha.mul_const T).smul_const p₀
  have hb' := (hb.mul_const T).smul_const p₁
  convert ((h0.add hu').add ha').add hb' using 1
  · rfl
  · simp only [exteriorConnectorMomentum]
    field_simp [hT]
    module

private theorem exteriorLoop_position_deriv {d : ℕ} (T : ℝ)
    (hT : T ≠ 0) (r p₀ p₁ : GKEK.Pos d) (t : ℝ) :
    HasDerivAt (fun x => exteriorLoopPosition T r p₀ p₁ x)
      (exteriorLoopMomentum T r p₀ p₁ t) t := by
  have ha := exteriorStart_deriv t T
  have hb := exteriorEnd_deriv t T
  have hc := exteriorBump_deriv t T
  have h0 : HasDerivAt (fun _ : ℝ => r) 0 t := hasDerivAt_const t r
  have ha' := (ha.mul_const T).smul_const p₀
  have hb' := (hb.mul_const T).smul_const p₁
  have hc' := hc.smul_const r
  convert ((h0.add ha').add hb').add hc' using 1
  · rfl
  · simp only [exteriorLoopMomentum]
    field_simp [hT]
    module

private theorem exteriorConnector_momentum_deriv {d : ℕ} (T : ℝ)
    (r₀ r₁ p₀ p₁ : GKEK.Pos d) (t : ℝ) :
    HasDerivAt (fun x => exteriorConnectorMomentum T r₀ r₁ p₀ p₁ x)
      ((exteriorStepDD (exteriorParameter T t) * T⁻¹ ^ 2) • (r₁ - r₀) +
        (exteriorStartDD (exteriorParameter T t) * T⁻¹) • p₀ +
        (exteriorEndDD (exteriorParameter T t) * T⁻¹) • p₁) t := by
  have hu := exteriorStepD_deriv t T
  have ha := exteriorStartD_deriv t T
  have hb := exteriorEndD_deriv t T
  have hhu : HasDerivAt (fun x => exteriorStepD (exteriorParameter T x) * T⁻¹)
      (exteriorStepDD (exteriorParameter T t) * T⁻¹ ^ 2) t := by
    convert hu.mul_const T⁻¹ using 1
    ring
  have hu' := hhu.smul_const (r₁ - r₀)
  have ha' := ha.smul_const p₀
  have hb' := hb.smul_const p₁
  have h0 : HasDerivAt (fun _ : ℝ => (0 : GKEK.Pos d)) 0 t := hasDerivAt_const t 0
  convert ((h0.add hu').add ha').add hb' using 1
  · funext x
    change (exteriorStepD (exteriorParameter T x) * T⁻¹) • (r₁ - r₀) +
        exteriorStartD (exteriorParameter T x) • p₀ + exteriorEndD (exteriorParameter T x) • p₁ =
      (0 + (exteriorStepD (exteriorParameter T x) * T⁻¹) • (r₁ - r₀)) +
        exteriorStartD (exteriorParameter T x) • p₀ + exteriorEndD (exteriorParameter T x) • p₁
    simp only [zero_add]
  · change (exteriorStepDD (exteriorParameter T t) * T⁻¹ ^ 2) • (r₁ - r₀) +
        (exteriorStartDD (exteriorParameter T t) * T⁻¹) • p₀ +
        (exteriorEndDD (exteriorParameter T t) * T⁻¹) • p₁ =
      0 + (exteriorStepDD (exteriorParameter T t) * T⁻¹ ^ 2) • (r₁ - r₀) +
        (exteriorStartDD (exteriorParameter T t) * T⁻¹) • p₀ +
        (exteriorEndDD (exteriorParameter T t) * T⁻¹) • p₁
    simp only [zero_add]

private theorem exteriorLoop_momentum_deriv {d : ℕ} (T : ℝ)
    (r p₀ p₁ : GKEK.Pos d) (t : ℝ) :
    HasDerivAt (fun x => exteriorLoopMomentum T r p₀ p₁ x)
      ((exteriorStartDD (exteriorParameter T t) * T⁻¹) • p₀ +
        (exteriorEndDD (exteriorParameter T t) * T⁻¹) • p₁ +
        (exteriorBumpDD (exteriorParameter T t) * T⁻¹ ^ 2) • r) t := by
  have ha := exteriorStartD_deriv t T
  have hb := exteriorEndD_deriv t T
  have hc := exteriorBumpD_deriv t T
  have hhc : HasDerivAt (fun x => exteriorBumpD (exteriorParameter T x) * T⁻¹)
      (exteriorBumpDD (exteriorParameter T t) * T⁻¹ ^ 2) t := by
    convert hc.mul_const T⁻¹ using 1
    ring
  have ha' := ha.smul_const p₀
  have hb' := hb.smul_const p₁
  have hc' := hhc.smul_const r
  have h0 : HasDerivAt (fun _ : ℝ => (0 : GKEK.Pos d)) 0 t := hasDerivAt_const t 0
  convert ((h0.add ha').add hb').add hc' using 1
  · funext x
    change exteriorStartD (exteriorParameter T x) • p₀ +
        exteriorEndD (exteriorParameter T x) • p₁ +
        (exteriorBumpD (exteriorParameter T x) * T⁻¹) • r =
      (0 + exteriorStartD (exteriorParameter T x) • p₀) +
        exteriorEndD (exteriorParameter T x) • p₁ +
        (exteriorBumpD (exteriorParameter T x) * T⁻¹) • r
    simp only [zero_add]
  · change (exteriorStartDD (exteriorParameter T t) * T⁻¹) • p₀ +
        (exteriorEndDD (exteriorParameter T t) * T⁻¹) • p₁ +
        (exteriorBumpDD (exteriorParameter T t) * T⁻¹ ^ 2) • r =
      0 + (exteriorStartDD (exteriorParameter T t) * T⁻¹) • p₀ +
        (exteriorEndDD (exteriorParameter T t) * T⁻¹) • p₁ +
        (exteriorBumpDD (exteriorParameter T t) * T⁻¹ ^ 2) • r
    simp only [zero_add]

private noncomputable def exteriorConnectorLipConstant {d : ℕ} (T : ℝ)
    (r₀ r₁ p₀ p₁ : GKEK.Pos d) : ℝ≥0 :=
  ⟨18 * ‖T⁻¹‖ ^ 2 * ‖r₁ - r₀‖ +
    10 * ‖T⁻¹‖ * ‖p₀‖ + 8 * ‖T⁻¹‖ * ‖p₁‖, by positivity⟩

private noncomputable def exteriorLoopLipConstant {d : ℕ} (T : ℝ)
    (r p₀ p₁ : GKEK.Pos d) : ℝ≥0 :=
  ⟨10 * ‖T⁻¹‖ * ‖p₀‖ + 8 * ‖T⁻¹‖ * ‖p₁‖ +
    26 * ‖T⁻¹‖ ^ 2 * ‖r‖, by positivity⟩

private theorem exteriorConnector_momentum_lipschitz {d : ℕ} (T : ℝ)
    (hT : 0 < T) (r₀ r₁ p₀ p₁ : GKEK.Pos d) :
    LipschitzOnWith (exteriorConnectorLipConstant T r₀ r₁ p₀ p₁)
      (exteriorConnectorMomentum T r₀ r₁ p₀ p₁) (Icc 0 T) := by
  let C := exteriorConnectorLipConstant T r₀ r₁ p₀ p₁
  apply Convex.lipschitzOnWith_of_nnNorm_deriv_le
  · intro t ht
    exact (exteriorConnector_momentum_deriv T r₀ r₁ p₀ p₁ t).differentiableAt
  · intro t ht
    have hs := exteriorParameter_mem_Icc hT ht
    rcases exteriorCoefficientBounds hs with
      ⟨_, _, _, _, _, _, hstep, hstart, hend, _⟩
    have hderiv := exteriorConnector_momentum_deriv T r₀ r₁ p₀ p₁ t
    let A := exteriorStepDD (exteriorParameter T t) * T⁻¹ ^ 2
    let B := exteriorStartDD (exteriorParameter T t) * T⁻¹
    let D := exteriorEndDD (exteriorParameter T t) * T⁻¹
    have hinv : 0 ≤ T⁻¹ := inv_nonneg.mpr hT.le
    have hA : |A| ≤ 18 * (T⁻¹) ^ 2 := by
      dsimp [A]
      have hInvAbs : |(T⁻¹) ^ 2| = (T⁻¹) ^ 2 := abs_of_nonneg (sq_nonneg _)
      rw [abs_mul, hInvAbs]
      exact mul_le_mul_of_nonneg_right hstep (sq_nonneg _)
    have hB : |B| ≤ 10 * T⁻¹ := by
      dsimp [B]
      rw [abs_mul, abs_of_nonneg hinv]
      exact mul_le_mul_of_nonneg_right hstart hinv
    have hD : |D| ≤ 8 * T⁻¹ := by
      dsimp [D]
      rw [abs_mul, abs_of_nonneg hinv]
      exact mul_le_mul_of_nonneg_right hend hinv
    have hnorm :
        ‖A • (r₁ - r₀) + B • p₀ + D • p₁‖ ≤
          |A| * ‖r₁ - r₀‖ + |B| * ‖p₀‖ + |D| * ‖p₁‖ := by
      calc
        ‖A • (r₁ - r₀) + B • p₀ + D • p₁‖ ≤
            ‖A • (r₁ - r₀)‖ + ‖B • p₀‖ + ‖D • p₁‖ := by
          calc
            _ ≤ ‖A • (r₁ - r₀) + B • p₀‖ + ‖D • p₁‖ := norm_add_le _ _
            _ ≤ _ := by gcongr; exact norm_add_le _ _
        _ = |A| * ‖r₁ - r₀‖ + |B| * ‖p₀‖ + |D| * ‖p₁‖ := by
          simp [norm_smul]
    have hreal :
        ‖deriv (exteriorConnectorMomentum T r₀ r₁ p₀ p₁) t‖ ≤
          18 * (T⁻¹) ^ 2 * ‖r₁ - r₀‖ + 10 * T⁻¹ * ‖p₀‖ +
            8 * T⁻¹ * ‖p₁‖ := by
      rw [hderiv.deriv]
      calc
        _ = ‖A • (r₁ - r₀) + B • p₀ + D • p₁‖ := by
          congr 1
        _ ≤ _ := hnorm
        _ ≤ _ := by
          have hn0 : 0 ≤ ‖r₁ - r₀‖ := norm_nonneg _
          have hn1 : 0 ≤ ‖p₀‖ := norm_nonneg _
          have hn2 : 0 ≤ ‖p₁‖ := norm_nonneg _
          have hApos : 0 ≤ 18 * (T⁻¹) ^ 2 - |A| := by linarith
          have hBpos : 0 ≤ 10 * T⁻¹ - |B| := by linarith
          have hDpos : 0 ≤ 8 * T⁻¹ - |D| := by linarith
          nlinarith [mul_nonneg hApos hn0, mul_nonneg hBpos hn1,
            mul_nonneg hDpos hn2]
    apply NNReal.coe_le_coe.mp
    change ‖deriv (exteriorConnectorMomentum T r₀ r₁ p₀ p₁) t‖ ≤
      18 * ‖T⁻¹‖ ^ 2 * ‖r₁ - r₀‖ + 10 * ‖T⁻¹‖ * ‖p₀‖ +
        8 * ‖T⁻¹‖ * ‖p₁‖
    simpa [Real.norm_eq_abs, abs_of_nonneg hinv,
      abs_of_pos hT, inv_pow] using hreal
  · exact convex_Icc 0 T

private theorem exteriorLoop_momentum_lipschitz {d : ℕ} (T : ℝ)
    (hT : 0 < T) (r p₀ p₁ : GKEK.Pos d) :
    LipschitzOnWith (exteriorLoopLipConstant T r p₀ p₁)
      (exteriorLoopMomentum T r p₀ p₁) (Icc 0 T) := by
  let C := exteriorLoopLipConstant T r p₀ p₁
  apply Convex.lipschitzOnWith_of_nnNorm_deriv_le
  · intro t ht
    exact (exteriorLoop_momentum_deriv T r p₀ p₁ t).differentiableAt
  · intro t ht
    have hs := exteriorParameter_mem_Icc hT ht
    rcases exteriorCoefficientBounds hs with
      ⟨_, _, _, _, _, _, _, hstart, hend, hbump⟩
    have hderiv := exteriorLoop_momentum_deriv T r p₀ p₁ t
    let A := exteriorStartDD (exteriorParameter T t) * T⁻¹
    let B := exteriorEndDD (exteriorParameter T t) * T⁻¹
    let D := exteriorBumpDD (exteriorParameter T t) * T⁻¹ ^ 2
    have hinv : 0 ≤ T⁻¹ := inv_nonneg.mpr hT.le
    have hA : |A| ≤ 10 * T⁻¹ := by
      dsimp [A]
      rw [abs_mul, abs_of_nonneg hinv]
      exact mul_le_mul_of_nonneg_right hstart hinv
    have hB : |B| ≤ 8 * T⁻¹ := by
      dsimp [B]
      rw [abs_mul, abs_of_nonneg hinv]
      exact mul_le_mul_of_nonneg_right hend hinv
    have hD : |D| ≤ 26 * (T⁻¹) ^ 2 := by
      dsimp [D]
      have hInvAbs : |(T⁻¹) ^ 2| = (T⁻¹) ^ 2 := abs_of_nonneg (sq_nonneg _)
      rw [abs_mul, hInvAbs]
      exact mul_le_mul_of_nonneg_right hbump (sq_nonneg _)
    have hnorm :
        ‖A • p₀ + B • p₁ + D • r‖ ≤
          |A| * ‖p₀‖ + |B| * ‖p₁‖ + |D| * ‖r‖ := by
      calc
        ‖A • p₀ + B • p₁ + D • r‖ ≤
            ‖A • p₀‖ + ‖B • p₁‖ + ‖D • r‖ := by
          calc
            _ ≤ ‖A • p₀ + B • p₁‖ + ‖D • r‖ := norm_add_le _ _
            _ ≤ _ := by gcongr; exact norm_add_le _ _
        _ = |A| * ‖p₀‖ + |B| * ‖p₁‖ + |D| * ‖r‖ := by
          simp [norm_smul]
    have hreal :
        ‖deriv (exteriorLoopMomentum T r p₀ p₁) t‖ ≤
          10 * T⁻¹ * ‖p₀‖ + 8 * T⁻¹ * ‖p₁‖ +
            26 * (T⁻¹) ^ 2 * ‖r‖ := by
      rw [hderiv.deriv]
      calc
        _ = ‖A • p₀ + B • p₁ + D • r‖ := by
          congr 1
        _ ≤ _ := hnorm
        _ ≤ _ := by
          have hn0 : 0 ≤ ‖p₀‖ := norm_nonneg _
          have hn1 : 0 ≤ ‖p₁‖ := norm_nonneg _
          have hn2 : 0 ≤ ‖r‖ := norm_nonneg _
          have hApos : 0 ≤ 10 * T⁻¹ - |A| := by linarith
          have hBpos : 0 ≤ 8 * T⁻¹ - |B| := by linarith
          have hDpos : 0 ≤ 26 * (T⁻¹) ^ 2 - |D| := by linarith
          nlinarith [mul_nonneg hApos hn0, mul_nonneg hBpos hn1,
            mul_nonneg hDpos hn2]
    apply NNReal.coe_le_coe.mp
    change ‖deriv (exteriorLoopMomentum T r p₀ p₁) t‖ ≤
      10 * ‖T⁻¹‖ * ‖p₀‖ + 8 * ‖T⁻¹‖ * ‖p₁‖ +
        26 * ‖T⁻¹‖ ^ 2 * ‖r‖
    simpa [Real.norm_eq_abs, abs_of_nonneg hinv,
      abs_of_pos hT, inv_pow] using hreal
  · exact convex_Icc 0 T

private noncomputable def exteriorConnectorPath {d : ℕ} (T : ℝ)
    (hT : 0 < T) (r₀ r₁ p₀ p₁ : GKEK.Pos d) :
    GKEK.Internal.Assembly.KineticPath (d := d) T where
  position := exteriorConnectorPosition T r₀ r₁ p₀ p₁
  momentum := exteriorConnectorMomentum T r₀ r₁ p₀ p₁
  momentumLipschitz := exteriorConnectorLipConstant T r₀ r₁ p₀ p₁
  momentum_lipschitz := exteriorConnector_momentum_lipschitz T hT r₀ r₁ p₀ p₁
  position_continuous := by
    have hTne : T ≠ 0 := ne_of_gt hT
    have hcontAt : ∀ t, ContinuousAt (exteriorConnectorPosition T r₀ r₁ p₀ p₁) t := by
      intro t
      exact (exteriorConnector_position_deriv T hTne r₀ r₁ p₀ p₁ t).continuousAt
    have hcont : Continuous (exteriorConnectorPosition T r₀ r₁ p₀ p₁) :=
      continuous_iff_continuousAt.mpr hcontAt
    exact hcont.continuousOn
  position_deriv := by
    intro t ht
    exact exteriorConnector_position_deriv T (ne_of_gt hT) r₀ r₁ p₀ p₁ t

private noncomputable def exteriorLoopPath {d : ℕ} (T : ℝ)
    (hT : 0 < T) (r p₀ p₁ : GKEK.Pos d) :
    GKEK.Internal.Assembly.KineticPath (d := d) T where
  position := exteriorLoopPosition T r p₀ p₁
  momentum := exteriorLoopMomentum T r p₀ p₁
  momentumLipschitz := exteriorLoopLipConstant T r p₀ p₁
  momentum_lipschitz := exteriorLoop_momentum_lipschitz T hT r p₀ p₁
  position_continuous := by
    have hTne : T ≠ 0 := ne_of_gt hT
    have hcontAt : ∀ t, ContinuousAt (exteriorLoopPosition T r p₀ p₁) t := by
      intro t
      exact (exteriorLoop_position_deriv T hTne r p₀ p₁ t).continuousAt
    have hcont : Continuous (exteriorLoopPosition T r p₀ p₁) :=
      continuous_iff_continuousAt.mpr hcontAt
    exact hcont.continuousOn
  position_deriv := by
    intro t ht
    exact exteriorLoop_position_deriv T (ne_of_gt hT) r p₀ p₁ t

private theorem exteriorConnector_staysOutside {d : ℕ} (θ R T δ : ℝ)
    (hR : 0 < R) (hT : 0 < T) (hTle : T ≤ 1) (hδ : 0 < δ)
    (hδle : δ ≤ 1 / 2) (r₀ r₁ p₀ p₁ : GKEK.Pos d)
    (herr : 3 * δ ^ 2 * ‖r₁ - r₀‖ + T * (‖p₀‖ + ‖p₁‖) <
      min (‖r₀‖ - R) (‖r₁‖ - R))
    (hslope : R + 8 * ‖p₀‖ + 5 * ‖p₁‖ +
      |θ| * (‖r₀‖ + ‖r₁‖ + ‖p₀‖ + ‖p₁‖) + 1 <
      (6 * δ * (1 - δ) * ‖r₁ - r₀‖) / T) :
    ∀ t ∈ Icc (0 : ℝ) T,
      R ^ 2 < ‖exteriorConnectorPosition T r₀ r₁ p₀ p₁ t‖ ^ 2 +
        ‖exteriorConnectorMomentum T r₀ r₁ p₀ p₁ t -
          θ • exteriorConnectorPosition T r₀ r₁ p₀ p₁ t‖ ^ 2 := by
  intro t ht
  let s := exteriorParameter T t
  let u := exteriorStep s
  let a := exteriorStart s
  let b := exteriorEnd s
  let Δ := r₁ - r₀
  have hs : s ∈ Icc (0 : ℝ) 1 := exteriorParameter_mem_Icc hT ht
  have hcoeff := exteriorCoefficientBounds hs
  rcases hcoeff with ⟨hu0, hu1, ha0, ha1, hb0, hb1, _, _, _, _⟩
  have hposition :
      exteriorConnectorPosition T r₀ r₁ p₀ p₁ t =
        r₀ + u • Δ + (T * a) • p₀ + (T * b) • p₁ := by
    dsimp only [exteriorConnectorPosition]
    dsimp [s, u, a, b, Δ]
    rw [mul_comm (exteriorStart (exteriorParameter T t)) T,
      mul_comm (exteriorEnd (exteriorParameter T t)) T]
  have htriangleBase (x : GKEK.Pos d) :
      ‖x‖ ≤ ‖x + (u • Δ + (T * a) • p₀ + (T * b) • p₁)‖ +
        ‖u • Δ + (T * a) • p₀ + (T * b) • p₁‖ := by
    exact norm_add_lower x (u • Δ + (T * a) • p₀ + (T * b) • p₁)
  by_cases hleft : s ≤ δ
  · have hδone : δ ≤ 1 := by linarith
    rcases exteriorLeftCoefficientBounds hs hleft hδone with
      ⟨hu0', hu', ha0', ha', hb0', hb'⟩
    have herr' :
        ‖u • Δ + (T * a) • p₀ + (T * b) • p₁‖ ≤
          3 * δ ^ 2 * ‖Δ‖ + T * (‖p₀‖ + ‖p₁‖) := by
      calc
        _ ≤ |u| * ‖Δ‖ + |T * a| * ‖p₀‖ + |T * b| * ‖p₁‖ :=
          norm_three_smul_le u (T * a) (T * b) Δ p₀ p₁
        _ ≤ 3 * δ ^ 2 * ‖Δ‖ + T * (‖p₀‖ + ‖p₁‖) := by
          have hTa : |T * a| ≤ T := by
            rw [abs_mul, abs_of_pos hT, abs_of_nonneg ha0']
            nlinarith
          have hTb : |T * b| ≤ T := by
            rw [abs_mul, abs_of_pos hT]
            rw [abs_of_nonpos hb0']
            nlinarith
          rw [abs_of_nonneg hu0']
          have huprod := mul_le_mul_of_nonneg_right hu' (norm_nonneg Δ)
          have hP0prod := mul_le_mul_of_nonneg_right hTa (norm_nonneg p₀)
          have hP1prod := mul_le_mul_of_nonneg_right hTb (norm_nonneg p₁)
          nlinarith [huprod, hP0prod, hP1prod]
    have hmargin : ‖u • Δ + (T * a) • p₀ + (T * b) • p₁‖ < ‖r₀‖ - R := by
      exact lt_of_le_of_lt herr' (lt_of_lt_of_le herr (min_le_left _ _))
    have hvec : exteriorConnectorPosition T r₀ r₁ p₀ p₁ t =
        r₀ + (u • Δ + (T * a) • p₀ + (T * b) • p₁) := by
      rw [hposition]
      abel
    have hnorm : ‖r₀‖ ≤ ‖exteriorConnectorPosition T r₀ r₁ p₀ p₁ t‖ +
        ‖u • Δ + (T * a) • p₀ + (T * b) • p₁‖ := by
      rw [hvec]
      exact htriangleBase r₀
    have hrpos : R < ‖exteriorConnectorPosition T r₀ r₁ p₀ p₁ t‖ := by
      nlinarith
    exact exteriorEnergy_gt R θ _ _ hR (Or.inl hrpos)
  · by_cases hright : 1 - δ ≤ s
    · have hδone : δ ≤ 1 := by linarith
      rcases exteriorRightCoefficientBounds hs hright hδone with
        ⟨hu0', hu', ha0', ha', hb0', hb'⟩
      have hposition' :
          exteriorConnectorPosition T r₀ r₁ p₀ p₁ t =
            r₁ + (u - 1) • Δ + (T * a) • p₀ + (T * b) • p₁ := by
        rw [hposition]
        module
      have herr' :
          ‖(u - 1) • Δ + (T * a) • p₀ + (T * b) • p₁‖ ≤
            3 * δ ^ 2 * ‖Δ‖ + T * (‖p₀‖ + ‖p₁‖) := by
        calc
          _ ≤ |u - 1| * ‖Δ‖ + |T * a| * ‖p₀‖ + |T * b| * ‖p₁‖ :=
            norm_three_smul_le (u - 1) (T * a) (T * b) Δ p₀ p₁
          _ ≤ 3 * δ ^ 2 * ‖Δ‖ + T * (‖p₀‖ + ‖p₁‖) := by
            have hTa : |T * a| ≤ T := by
              rw [abs_mul, abs_of_pos hT, abs_of_nonneg ha0']
              nlinarith
            have hTb : |T * b| ≤ T := by
              rw [abs_mul, abs_of_pos hT]
              rw [abs_of_nonpos hb0']
              nlinarith
            have huBound : u ≤ 1 := by simpa [u] using hu1
            have huabs : |u - 1| = 1 - u := by
              calc
                |u - 1| = -(u - 1) := abs_of_nonpos (sub_nonpos.mpr huBound)
                _ = 1 - u := by ring
            rw [huabs]
            have huprod := mul_le_mul_of_nonneg_right hu' (norm_nonneg Δ)
            have hP0prod := mul_le_mul_of_nonneg_right hTa (norm_nonneg p₀)
            have hP1prod := mul_le_mul_of_nonneg_right hTb (norm_nonneg p₁)
            nlinarith [huprod, hP0prod, hP1prod]
      have hmargin :
          ‖(u - 1) • Δ + (T * a) • p₀ + (T * b) • p₁‖ < ‖r₁‖ - R := by
        exact lt_of_le_of_lt herr' (lt_of_lt_of_le herr (min_le_right _ _))
      have hvec : exteriorConnectorPosition T r₀ r₁ p₀ p₁ t =
          r₁ + ((u - 1) • Δ + (T * a) • p₀ + (T * b) • p₁) := by
        rw [hposition']
        abel
      have htriangle : ‖r₁‖ ≤
          ‖exteriorConnectorPosition T r₀ r₁ p₀ p₁ t‖ +
            ‖(u - 1) • Δ + (T * a) • p₀ + (T * b) • p₁‖ := by
        rw [hvec]
        exact norm_add_lower r₁ _
      have hrpos : R < ‖exteriorConnectorPosition T r₀ r₁ p₀ p₁ t‖ := by
        nlinarith
      exact exteriorEnergy_gt R θ _ _ hR (Or.inl hrpos)
    · have hmid : δ ≤ s ∧ s ≤ 1 - δ := by constructor <;> linarith
      rcases hmid with ⟨hmid₀, hmid₁⟩
      let B := ‖r₀‖ + ‖r₁‖ + ‖p₀‖ + ‖p₁‖
      let Q := R + 8 * ‖p₀‖ + 5 * ‖p₁‖ + |θ| * B
      have hposition' :
          exteriorConnectorPosition T r₀ r₁ p₀ p₁ t =
            (1 - u) • r₀ + u • r₁ + (T * a) • p₀ + (T * b) • p₁ := by
        rw [hposition]
        module
      have hposnorm :
          ‖exteriorConnectorPosition T r₀ r₁ p₀ p₁ t‖ ≤ B := by
        rw [hposition']
        have hTa : |T * a| ≤ 1 := by
          have ha0' : 0 ≤ a := by simpa [a] using ha0
          have ha1' : a ≤ 1 := by simpa [a] using ha1
          rw [abs_mul, abs_of_pos hT, abs_of_nonneg ha0']
          calc
            T * a ≤ 1 * a := mul_le_mul_of_nonneg_right hTle ha0'
            _ ≤ 1 := by simpa using ha1'
        have hTb : |T * b| ≤ 1 := by
          have hb0' : b ≤ 0 := by simpa [b] using hb0
          have hb1' : -b ≤ 1 := by simpa [b] using hb1
          rw [abs_mul, abs_of_pos hT, abs_of_nonpos hb0']
          calc
            T * (-b) ≤ 1 * (-b) :=
              mul_le_mul_of_nonneg_right hTle (by linarith [hb0'])
            _ ≤ 1 := by simpa using hb1'
        have huBound : u ≤ 1 := by simpa [u] using hu1
        have huNonneg : 0 ≤ u := by simpa [u] using hu0
        have huabs : |1 - u| = 1 - u :=
          abs_of_nonneg (sub_nonneg.mpr huBound)
        have huabs' : |u| = u := abs_of_nonneg hu0
        have hnorm := norm_four_smul_le (1 - u) u (T * a) (T * b) r₀ r₁ p₀ p₁
        rw [huabs, huabs'] at hnorm
        have h0 := mul_le_mul_of_nonneg_right (sub_le_self 1 huNonneg)
          (norm_nonneg r₀)
        have h1 := mul_le_mul_of_nonneg_right huBound (norm_nonneg r₁)
        have h2 := mul_le_mul_of_nonneg_right hTa (norm_nonneg p₀)
        have h3 := mul_le_mul_of_nonneg_right hTb (norm_nonneg p₁)
        have hposnorm' :
            ‖(1 - u) • r₀ + u • r₁ + (T * a) • p₀ + (T * b) • p₁‖ ≤ B := by
          dsimp [B]
          linarith only [hnorm, h0, h1, h2, h3]
        exact hposnorm'
      have hfirst := exteriorFirstDerivativeBounds hs
      rcases hfirst with ⟨hstepD, hstartD, hendD⟩
      have hstepLower : 6 * δ * (1 - δ) ≤ exteriorStepD s := by
        exact exteriorStepDerivativeLower hmid₀ hmid₁
      have hinv : 0 < T⁻¹ := inv_pos.mpr hT
      have hspeedLower :
          (6 * δ * (1 - δ) * ‖Δ‖) / T ≤
            (exteriorStepD s * T⁻¹) * ‖Δ‖ := by
        have hmul : 6 * δ * (1 - δ) * T⁻¹ ≤ exteriorStepD s * T⁻¹ :=
          mul_le_mul_of_nonneg_right hstepLower hinv.le
        have hmul' := mul_le_mul_of_nonneg_right hmul (norm_nonneg Δ)
        rw [div_eq_mul_inv]
        calc
          (6 * δ * (1 - δ) * ‖Δ‖) * T⁻¹ =
              (6 * δ * (1 - δ) * T⁻¹) * ‖Δ‖ := by ring
          _ ≤ (exteriorStepD s * T⁻¹) * ‖Δ‖ := hmul'
      have hmomentum :
          exteriorConnectorMomentum T r₀ r₁ p₀ p₁ t =
            (exteriorStepD s * T⁻¹) • Δ +
              exteriorStartD s • p₀ + exteriorEndD s • p₁ := by
        rfl
      have htail :
          ‖exteriorStartD s • p₀ + exteriorEndD s • p₁‖ ≤
            8 * ‖p₀‖ + 5 * ‖p₁‖ := by
        have h0 := mul_le_mul_of_nonneg_right hstartD (norm_nonneg p₀)
        have h1 := mul_le_mul_of_nonneg_right hendD (norm_nonneg p₁)
        calc
          _ ≤ |exteriorStartD s| * ‖p₀‖ + |exteriorEndD s| * ‖p₁‖ :=
            norm_two_smul_le _ _ _ _
          _ ≤ _ := by linarith only [h0, h1]
      have hspeedNorm :
          (exteriorStepD s * T⁻¹) * ‖Δ‖ ≤
            ‖exteriorConnectorMomentum T r₀ r₁ p₀ p₁ t‖ +
              8 * ‖p₀‖ + 5 * ‖p₁‖ := by
        have hnorm := norm_sub_le
          (exteriorConnectorMomentum T r₀ r₁ p₀ p₁ t)
          (exteriorStartD s • p₀ + exteriorEndD s • p₁)
        have heq :
            (exteriorStepD s * T⁻¹) • Δ =
              exteriorConnectorMomentum T r₀ r₁ p₀ p₁ t -
                (exteriorStartD s • p₀ + exteriorEndD s • p₁) := by
          rw [hmomentum]
          module
        rw [← heq] at hnorm
        have hnormSpeed :
            ‖(exteriorStepD s * T⁻¹) • Δ‖ =
              (exteriorStepD s * T⁻¹) * ‖Δ‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg]
          positivity
        rw [hnormSpeed] at hnorm
        calc
          (exteriorStepD s * T⁻¹) * ‖Δ‖ ≤
              ‖exteriorConnectorMomentum T r₀ r₁ p₀ p₁ t‖ +
                ‖exteriorStartD s • p₀ + exteriorEndD s • p₁‖ := hnorm
          _ ≤ ‖exteriorConnectorMomentum T r₀ r₁ p₀ p₁ t‖ +
              8 * ‖p₀‖ + 5 * ‖p₁‖ := by linarith
      have hspeed : Q + 1 <
          (exteriorStepD s * T⁻¹) * ‖Δ‖ := by
        dsimp [Q, B] at hslope ⊢
        exact lt_of_lt_of_le hslope hspeedLower
      have hmomUpper :
          ‖exteriorConnectorMomentum T r₀ r₁ p₀ p₁ t‖ ≤
            ‖exteriorConnectorMomentum T r₀ r₁ p₀ p₁ t -
              θ • exteriorConnectorPosition T r₀ r₁ p₀ p₁ t‖ + |θ| * B := by
        have heq :
            exteriorConnectorMomentum T r₀ r₁ p₀ p₁ t =
              (exteriorConnectorMomentum T r₀ r₁ p₀ p₁ t -
                θ • exteriorConnectorPosition T r₀ r₁ p₀ p₁ t) +
                θ • exteriorConnectorPosition T r₀ r₁ p₀ p₁ t := by
          module
        rw [heq]
        calc
          _ ≤ ‖exteriorConnectorMomentum T r₀ r₁ p₀ p₁ t -
              θ • exteriorConnectorPosition T r₀ r₁ p₀ p₁ t‖ +
                ‖θ • exteriorConnectorPosition T r₀ r₁ p₀ p₁ t‖ := norm_add_le _ _
          _ ≤ _ := by
            rw [norm_smul, Real.norm_eq_abs]
            rw [show exteriorConnectorMomentum T r₀ r₁ p₀ p₁ t -
                θ • exteriorConnectorPosition T r₀ r₁ p₀ p₁ t +
                θ • exteriorConnectorPosition T r₀ r₁ p₀ p₁ t -
                θ • exteriorConnectorPosition T r₀ r₁ p₀ p₁ t =
                exteriorConnectorMomentum T r₀ r₁ p₀ p₁ t -
                  θ • exteriorConnectorPosition T r₀ r₁ p₀ p₁ t by module]
            have hθ := mul_le_mul_of_nonneg_left hposnorm (abs_nonneg θ)
            exact add_le_add le_rfl hθ
      have hdiff :
          R < ‖exteriorConnectorMomentum T r₀ r₁ p₀ p₁ t -
              θ • exteriorConnectorPosition T r₀ r₁ p₀ p₁ t‖ := by
        dsimp [Q] at hspeed
        linarith [hspeed, hspeedNorm, hmomUpper]
      exact exteriorEnergy_gt R θ _ _ hR (Or.inr hdiff)

private theorem exteriorConnector_same_staysOutside {d : ℕ} (θ R T : ℝ)
    (hR : 0 < R) (hT : 0 < T) (r p₀ p₁ : GKEK.Pos d)
    (herr : T * (‖p₀‖ + ‖p₁‖) < ‖r‖ - R) :
    ∀ t ∈ Icc (0 : ℝ) T,
      R ^ 2 < ‖exteriorConnectorPosition T r r p₀ p₁ t‖ ^ 2 +
        ‖exteriorConnectorMomentum T r r p₀ p₁ t -
          θ • exteriorConnectorPosition T r r p₀ p₁ t‖ ^ 2 := by
  intro t ht
  let s := exteriorParameter T t
  let a := exteriorStart s
  let b := exteriorEnd s
  have hs : s ∈ Icc (0 : ℝ) 1 := exteriorParameter_mem_Icc hT ht
  rcases exteriorCoefficientBounds hs with
    ⟨_, _, ha0, ha1, hb0, hb1, _, _, _, _⟩
  have hposition : exteriorConnectorPosition T r r p₀ p₁ t =
      r + ((T * a) • p₀ + (T * b) • p₁) := by
    change r + exteriorStep (exteriorParameter T t) • (r - r) +
        (exteriorStart (exteriorParameter T t) * T) • p₀ +
        (exteriorEnd (exteriorParameter T t) * T) • p₁ =
      r + ((T * exteriorStart (exteriorParameter T t)) • p₀ +
        (T * exteriorEnd (exteriorParameter T t)) • p₁)
    simp only [sub_self, smul_zero, add_zero]
    rw [mul_comm (exteriorStart (exteriorParameter T t)) T,
      mul_comm (exteriorEnd (exteriorParameter T t)) T]
    abel
  have hTa : |T * a| ≤ T := by
    have ha0' : 0 ≤ a := by simpa [a] using ha0
    have ha1' : a ≤ 1 := by simpa [a] using ha1
    rw [abs_mul, abs_of_pos hT, abs_of_nonneg ha0']
    simpa using mul_le_mul_of_nonneg_left ha1' hT.le
  have hTb : |T * b| ≤ T := by
    have hb0' : b ≤ 0 := by simpa [b] using hb0
    have hb1' : -b ≤ 1 := by simpa [b] using hb1
    rw [abs_mul, abs_of_pos hT, abs_of_nonpos hb0']
    simpa using mul_le_mul_of_nonneg_left hb1' hT.le
  have herr' : ‖(T * a) • p₀ + (T * b) • p₁‖ ≤
      T * (‖p₀‖ + ‖p₁‖) := by
    calc
      _ ≤ |T * a| * ‖p₀‖ + |T * b| * ‖p₁‖ := norm_two_smul_le _ _ _ _
      _ ≤ T * (‖p₀‖ + ‖p₁‖) := by
        have h0 := mul_le_mul_of_nonneg_right hTa (norm_nonneg p₀)
        have h1 := mul_le_mul_of_nonneg_right hTb (norm_nonneg p₁)
        nlinarith [h0, h1]
  have hnorm : ‖r‖ ≤ ‖exteriorConnectorPosition T r r p₀ p₁ t‖ +
      ‖(T * a) • p₀ + (T * b) • p₁‖ := by
    calc
      ‖r‖ ≤ ‖r + ((T * a) • p₀ + (T * b) • p₁)‖ +
          ‖(T * a) • p₀ + (T * b) • p₁‖ := norm_add_lower r _
      _ = _ := by rw [← hposition]
  have hrpos : R < ‖exteriorConnectorPosition T r r p₀ p₁ t‖ := by
    linarith [hnorm, herr, herr']
  exact exteriorEnergy_gt R θ _ _ hR (Or.inl hrpos)

private theorem exteriorSmallTime {g P : ℝ} (hg : 0 < g) (hP : 0 ≤ P) :
    ∃ T : ℝ, 0 < T ∧ T ≤ 1 ∧ T * P ≤ g / 2 := by
  let T := min (1 / 2) (g / (2 * (P + 1)))
  have hden : 0 < 2 * (P + 1) := by positivity
  have hT : 0 < T := lt_min (by norm_num) (div_pos hg hden)
  have hTle : T ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hTdiv : T ≤ g / (2 * (P + 1)) := min_le_right _ _
  have hTmul : T * (2 * (P + 1)) ≤ g := (le_div_iff₀ hden).1 hTdiv
  have hfac : 2 * P ≤ 2 * (P + 1) := by linarith
  have hprod : T * (2 * P) ≤ g :=
    le_trans (mul_le_mul_of_nonneg_left hfac hT.le) hTmul
  have hbound : T * P ≤ g / 2 := (le_div_iff₀ (by norm_num : 0 < (2 : ℝ))).2 (by
    calc
      (T * P) * 2 = T * (2 * P) := by ring
      _ ≤ g := hprod)
  exact ⟨T, hT, hTle, hbound⟩

private theorem exteriorConnector_parameters {d : ℕ} (θ R : ℝ) (hR : 0 < R)
    (r₀ r₁ p₀ p₁ : GKEK.Pos d) (hout₀ : R < ‖r₀‖) (hout₁ : R < ‖r₁‖)
    (hne : r₀ ≠ r₁) :
    ∃ T δ : ℝ, 0 < T ∧ T ≤ 1 ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧
      3 * δ ^ 2 * ‖r₁ - r₀‖ + T * (‖p₀‖ + ‖p₁‖) <
        min (‖r₀‖ - R) (‖r₁‖ - R) ∧
      R + 8 * ‖p₀‖ + 5 * ‖p₁‖ +
        |θ| * (‖r₀‖ + ‖r₁‖ + ‖p₀‖ + ‖p₁‖) + 1 <
          (6 * δ * (1 - δ) * ‖r₁ - r₀‖) / T := by
  have hgap₀ : 0 < ‖r₀‖ - R := by linarith
  have hgap₁ : 0 < ‖r₁‖ - R := by linarith
  let g := min (‖r₀‖ - R) (‖r₁‖ - R)
  have hg : 0 < g := lt_min hgap₀ hgap₁
  have hD : 0 < ‖r₁ - r₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  let D := ‖r₁ - r₀‖
  let δ := min (g / (8 * (D + 1))) (1 / 4)
  have hDnonneg : 0 ≤ D := norm_nonneg _
  have hδden : 0 < 8 * (D + 1) := by positivity
  have hδ : 0 < δ := lt_min (div_pos hg hδden) (by norm_num)
  have hδle : δ ≤ 1 / 2 := le_trans (min_le_right _ _) (by norm_num)
  have hδbound : δ ≤ g / (8 * (D + 1)) := min_le_left _ _
  have hδmul : δ * (8 * (D + 1)) ≤ g := (le_div_iff₀ hδden).1 hδbound
  have hDfactor : 8 * D ≤ 8 * (D + 1) := by nlinarith
  have hδD8 : δ * D * 8 ≤ g := by
    calc
      δ * D * 8 = δ * (8 * D) := by ring
      _ ≤ δ * (8 * (D + 1)) := mul_le_mul_of_nonneg_left hDfactor hδ.le
      _ ≤ g := hδmul
  have hδD : δ * D ≤ g / 8 := (le_div_iff₀ (by norm_num : 0 < (8 : ℝ))).2 (by
    calc
      (δ * D) * 8 = δ * D * 8 := by ring
      _ ≤ g := hδD8)
  have hδsq : δ ^ 2 ≤ δ := by
    calc
      δ ^ 2 = δ * δ := by ring
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left (le_trans hδle (by norm_num)) hδ.le
      _ = δ := by ring
  have hδsqD : δ ^ 2 * D ≤ g / 8 := le_trans
    (mul_le_mul_of_nonneg_right hδsq hDnonneg) hδD
  have hδterm : 3 * δ ^ 2 * D ≤ 3 * (g / 8) := by
    have h := mul_le_mul_of_nonneg_left hδsqD (by norm_num : 0 ≤ (3 : ℝ))
    nlinarith [h]
  have hδsmall : 3 * δ ^ 2 * D < g / 2 := by nlinarith [hg, hδterm]
  let P := ‖p₀‖ + ‖p₁‖
  let B := ‖r₀‖ + ‖r₁‖ + ‖p₀‖ + ‖p₁‖
  let Q := R + 8 * ‖p₀‖ + 5 * ‖p₁‖ + |θ| * B
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hQpos : 0 < Q + 1 := by linarith
  have hδlt : δ < 1 := lt_of_le_of_lt hδle (by norm_num)
  have h1δ : 0 < 1 - δ := by linarith
  let C := 6 * δ * (1 - δ) * D
  have hC : 0 < C := by dsimp [C]; positivity
  let T := min (1 / 2) (min (g / (4 * (P + 1))) (C / (2 * (Q + 1))))
  have hdenP : 0 < 4 * (P + 1) := by positivity
  have hdenQ : 0 < 2 * (Q + 1) := by positivity
  have hT : 0 < T := lt_min (by norm_num)
    (lt_min (div_pos hg hdenP) (div_pos hC hdenQ))
  have hTle : T ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hTgap : T ≤ g / (4 * (P + 1)) :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hTgapProd : T * (4 * (P + 1)) ≤ g := (le_div_iff₀ hdenP).1 hTgap
  have hPfactor : 4 * P ≤ 4 * (P + 1) := by nlinarith
  have hTP4 : T * P * 4 ≤ g := by
    calc
      T * P * 4 = T * (4 * P) := by ring
      _ ≤ T * (4 * (P + 1)) := mul_le_mul_of_nonneg_left hPfactor hT.le
      _ ≤ g := hTgapProd
  have hTP : T * P ≤ g / 4 := (le_div_iff₀ (by norm_num : 0 < (4 : ℝ))).2 (by
    calc
      (T * P) * 4 = T * P * 4 := by ring
      _ ≤ g := hTP4)
  have herr : 3 * δ ^ 2 * D + T * P < g := by nlinarith [hδsmall, hTP, hg]
  have hTC : T ≤ C / (2 * (Q + 1)) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hTCprod : T * (2 * (Q + 1)) ≤ C := (le_div_iff₀ hdenQ).1 hTC
  have htwice : 2 * (Q + 1) ≤ C / T := (le_div_iff₀ hT).2 (by
    calc
      (2 * (Q + 1)) * T = T * (2 * (Q + 1)) := by ring
      _ ≤ C := hTCprod)
  have hslope : Q + 1 < C / T :=
    lt_of_lt_of_le (by nlinarith [hQpos]) htwice
  refine ⟨T, δ, hT, hTle, hδ, hδle, ?_, ?_⟩
  · simpa [D, P, g] using herr
  · simpa [C, Q, B, D] using hslope

/-- Connect exterior configuration positions by a finite kinetic path while keeping the tilted
energy strictly outside the radius (the connect exterior positions step in the proof of Proposition
(lem:ek-averaging)). The cubic connector uses a fast monotone middle segment when the positions
differ; when they coincide, a short connector stays near the common exterior position. -/
theorem connectExteriorPositions {d : ℕ} (hd : 0 < d) (θ R : ℝ) (hR : 0 < R)
    (r₀ r₁ p₀ p₁ : GKEK.Pos d) (h₀ : R < ‖r₀‖) (h₁ : R < ‖r₁‖) :
    ∃ T : ℝ, 0 < T ∧ ∃ c : GKEK.Internal.Assembly.KineticPath T,
      ContinuousOn c.position (Set.Icc 0 T) ∧ c.position 0 = r₀ ∧ c.momentum 0 = p₀ ∧
      c.position T = r₁ ∧ c.momentum T = p₁ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        R ^ 2 < ‖c.position t‖ ^ 2 + ‖c.momentum t - θ • c.position t‖ ^ 2 := by
  have _hd : 0 < d := hd
  by_cases hsame : r₀ = r₁
  · have hmargin : 0 < ‖r₀‖ - R := by linarith
    let P := ‖p₀‖ + ‖p₁‖
    have hP : 0 ≤ P := by dsimp [P]; positivity
    obtain ⟨T, hT, hTle, hTP⟩ := exteriorSmallTime hmargin hP
    have herr : T * (‖p₀‖ + ‖p₁‖) < ‖r₀‖ - R := by
      dsimp [P] at hTP
      linarith
    refine ⟨T, hT, ?_⟩
    refine ⟨exteriorConnectorPath T hT r₀ r₀ p₀ p₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (exteriorConnectorPath T hT r₀ r₀ p₀ p₁).position_continuous
    · simpa [exteriorConnectorPath] using exteriorConnector_position_zero T r₀ r₀ p₀ p₁
    · simpa [exteriorConnectorPath] using exteriorConnector_momentum_zero T r₀ r₀ p₀ p₁
    · simpa [hsame, exteriorConnectorPath] using
        exteriorConnector_position_end T hT r₀ r₀ p₀ p₁
    · simpa [exteriorConnectorPath] using
        exteriorConnector_momentum_end T hT r₀ r₀ p₀ p₁
    · exact exteriorConnector_same_staysOutside θ R T hR hT r₀ p₀ p₁ herr
  · obtain ⟨T, δ, hT, hTle, hδ, hδle, herr, hslope⟩ :=
      exteriorConnector_parameters θ R hR r₀ r₁ p₀ p₁ h₀ h₁ hsame
    refine ⟨T, hT, ?_⟩
    refine ⟨exteriorConnectorPath T hT r₀ r₁ p₀ p₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (exteriorConnectorPath T hT r₀ r₁ p₀ p₁).position_continuous
    · simpa [exteriorConnectorPath] using exteriorConnector_position_zero T r₀ r₁ p₀ p₁
    · simpa [exteriorConnectorPath] using exteriorConnector_momentum_zero T r₀ r₁ p₀ p₁
    · simpa [exteriorConnectorPath] using
        exteriorConnector_position_end T hT r₀ r₁ p₀ p₁
    · simpa [exteriorConnectorPath] using
        exteriorConnector_momentum_end T hT r₀ r₁ p₀ p₁
    · exact exteriorConnector_staysOutside θ R T δ hR hT hTle hδ hδle
        r₀ r₁ p₀ p₁ herr hslope



end GKEK.Internal.Assembly

end
