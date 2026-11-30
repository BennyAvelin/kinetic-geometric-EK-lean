/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.ham
public import GeometricKineticEK.Frozen.Defs.QuadSaddleExpansion
public import GeometricKineticEK.Helper.Examples.Quadratic.PropEkQuadraticRemainderJet
public import GeometricKineticEK.Helper.Examples.Std.StdC3TaylorRemainder

/-!
# Taylor split in the quadratic saddle chart
-/

@[expose] public section

open Topology Asymptotics
open scoped Matrix

namespace GKEK.Internal.Examples.Quadratic

private theorem dotProduct_eq_inner_toEuclideanLin_local {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (x : GKEK.Pos d) :
    WithLp.ofLp x ⬝ᵥ A *ᵥ WithLp.ofLp x =
      inner ℝ x ((Matrix.toEuclideanLin A) x) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_comm]

private theorem hamHessForm_continuous_local {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (GKEK.hamHessForm A) := by
  let Aop : GKEK.Pos d →L[ℝ] GKEK.Pos d :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  let qProj : GKEK.Phase d →L[ℝ] GKEK.Pos d :=
    WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  let pProj : GKEK.Phase d →L[ℝ] GKEK.Pos d :=
    WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
    change Continuous (fun x => qProj x)
    exact qProj.continuous
  have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (fun x => pProj x)
    exact pProj.continuous
  have hAq : Continuous (fun x : GKEK.Phase d => Aop (x.q)) := Aop.continuous.comp hq
  have hinner : Continuous (fun x : GKEK.Phase d => inner ℝ x.q (Aop (x.q))) :=
    continuous_inner.comp (hq.prodMk hAq)
  have hnorm : Continuous (fun x : GKEK.Phase d => ‖x.p‖ ^ 2) :=
    (continuous_norm.comp hp).pow 2
  have hrepr : GKEK.hamHessForm A =
      fun x => inner ℝ x.q (Aop (x.q)) + ‖x.p‖ ^ 2 := by
    funext x
    change WithLp.ofLp x.q ⬝ᵥ A *ᵥ WithLp.ofLp x.q + ‖x.p‖ ^ 2 = _
    dsimp [Aop]
    rw [dotProduct_eq_inner_toEuclideanLin_local]
  rw [hrepr]
  exact hinner.add hnorm

/-- The taylor split step in the proof of Proposition (prop:ek-quadratic): the Hamiltonian chart
remainder has cubic value and quadratic longitudinal derivative bounds on one fixed neighborhood. -/
theorem propEkQuadraticTaylorSplit
    {d : ℕ} (hd : 0 < d) (U : GKEK.Pos d → ℝ) (γ : ℝ) (hγ : 0 < γ)
    (qs : GKEK.Pos d) (Hs : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (lam1 : ℝ)
    (e : GKEK.Pos d) (hA : GKEK.MorseIndexOne A lam1 e)
    (hExp : GKEK.QuadSaddleExpansion U qs Hs A)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (hChart : GKEK.DiffChart γ (GKEK.qsNormal γ lam1 e) E P
      (GKEK.qsDiff γ lam1)) :
    let μ := GKEK.qsRate γ lam1
    let a := GKEK.qsDiff γ lam1
    let z : GKEK.Phase d := GKEK.Phase.mk qs 0
    let g : ℝ → ℝ := fun s => μ / (2 * a) * s ^ 2
    let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
      fun y => (1 / 2) * GKEK.hamHessForm A (E y)
    let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
      GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧ ∀ s y, |s| + ‖y‖ < ρ →
      |R s y| ≤ C * (|s| + ‖y‖) ^ 3 ∧
        |deriv (fun s' => R s' y) s| ≤ C * (|s| + ‖y‖) ^ 2 := by
  classical
  let μ : ℝ := GKEK.qsRate γ lam1
  let a : ℝ := GKEK.qsDiff γ lam1
  let z : GKEK.Phase d := GKEK.Phase.mk qs 0
  let g : ℝ → ℝ := fun s => μ / (2 * a) * s ^ 2
  let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
    fun y => (1 / 2) * GKEK.hamHessForm A (E y)
  let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
    GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
  let Rchart : GKEK.Chart (2 * d - 1) → ℝ :=
    fun c => R (WithLp.ofLp c).1 (WithLp.ofLp c).2
  change ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧ ∀ s y, |s| + ‖y‖ < ρ →
    |R s y| ≤ C * (|s| + ‖y‖) ^ 3 ∧
      |deriv (fun s' => R s' y) s| ≤ C * (|s| + ‖y‖) ^ 2
  obtain ⟨r₀, hr₀, hRcont, hRzero, hRderiv0, hRsecond0⟩ :=
    propEkQuadraticRemainderJet hd U γ hγ qs Hs A lam1 e hA hExp E P hChart
  have hgcont : Continuous (fun c : GKEK.Chart (2 * d - 1) => g (WithLp.ofLp c).1) := by
    dsimp [g]
    fun_prop
  have hGcont : Continuous (fun c : GKEK.Chart (2 * d - 1) => G (WithLp.ofLp c).2) := by
    exact (continuous_const.mul (hamHessForm_continuous_local A)).comp
      (E.continuous.comp (WithLp.sndL 2 ℝ ℝ
        (EuclideanSpace ℝ (Fin (2 * d - 1)))).continuous)
  let profileSet : Set (GKEK.Chart (2 * d - 1)) :=
    {c | g (WithLp.ofLp c).1 < r₀ ∧ G (WithLp.ofLp c).2 < r₀}
  have hprofileOpen : IsOpen profileSet := by
    dsimp [profileSet]
    exact (isOpen_lt hgcont continuous_const).inter (isOpen_lt hGcont continuous_const)
  have hGzero : G (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) = 0 := by
    simp [G, GKEK.hamHessForm, GKEK.Phase.q, GKEK.Phase.p]
  have hprofileZero : (0 : GKEK.Chart (2 * d - 1)) ∈ profileSet := by
    change g 0 < r₀ ∧ G 0 < r₀
    constructor
    · simpa [g] using hr₀
    · rw [hGzero]
      exact hr₀
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (hprofileOpen.mem_nhds hprofileZero)
  let W : Set (GKEK.Chart (2 * d - 1)) := Metric.ball 0 δ
  have hWopen : IsOpen W := by
    dsimp [W]
    exact Metric.isOpen_ball
  have hWconvex : Convex ℝ W := by
    dsimp [W]
    exact convex_ball _ _
  have hWzero : (0 : GKEK.Chart (2 * d - 1)) ∈ W := by
    dsimp [W]
    exact Metric.mem_ball_self hδ
  have hWcont : ContDiffOn ℝ 3 Rchart W := hRcont.mono hδsub
  obtain ⟨ρ, C, hρ, hC, hball, hbounds⟩ :=
    GKEK.Internal.Examples.Std.c3TaylorRemainder hWopen hWconvex hWzero Rchart hWcont
      hRzero hRderiv0 hRsecond0
  have hsumNonneg (s : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
      0 ≤ |s| + ‖y‖ := by positivity
  have hchartNorm (s : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
      ‖(WithLp.toLp 2 (s, y) : GKEK.Chart (2 * d - 1))‖ =
        Real.sqrt (|s| ^ 2 + ‖y‖ ^ 2) := by
    rw [WithLp.prod_norm_eq_of_L2]
    simp [Real.norm_eq_abs]
  have hchartNormLe (s : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
      ‖(WithLp.toLp 2 (s, y) : GKEK.Chart (2 * d - 1))‖ ≤ |s| + ‖y‖ := by
    rw [hchartNorm]
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith only [mul_nonneg (abs_nonneg s) (norm_nonneg y)]
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro s y hsmall
  let c : GKEK.Chart (2 * d - 1) := WithLp.toLp 2 (s, y)
  have hcNorm : ‖c‖ ≤ |s| + ‖y‖ := by
    simpa only [c] using hchartNormLe s y
  have hcNormLt : ‖c‖ < ρ := lt_of_le_of_lt hcNorm hsmall
  have hcball : c ∈ W := by
    apply hball
    simpa [Metric.mem_ball, dist_zero_right] using hcNormLt
  have hcProfile : c ∈ profileSet := hδsub hcball
  have hvalue := (hbounds c hcNormLt).1
  have hvalue' : |R s y| ≤ C * (|s| + ‖y‖) ^ 3 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg c) hcNorm 3
    calc
      |R s y| = |Rchart c| := by simp [Rchart, c]
      _ ≤ C * ‖c‖ ^ 3 := hvalue
      _ ≤ C * (|s| + ‖y‖) ^ 3 :=
        mul_le_mul_of_nonneg_left hpow hC
  let v : GKEK.Chart (2 * d - 1) := WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))
  have hvnorm : ‖v‖ = 1 := by
    rw [WithLp.prod_norm_eq_of_L2]
    simp [v]
  have hline : HasDerivAt (fun t : ℝ => WithLp.toLp 2 (t, y)) v s := by
    rw [hasDerivAt_iff_isLittleO]
    have hzero :
        (fun t : ℝ => WithLp.toLp 2 (t, y) - WithLp.toLp 2 (s, y) - (t - s) • v) =
          fun _ => (0 : GKEK.Chart (2 * d - 1)) := by
      funext t
      apply (WithLp.ext_iff (p := 2)).2
      apply Prod.ext
      · simp [v]
      · simp [v]
    rw [hzero]
    exact isLittleO_zero _ _
  have hRdiff : DifferentiableAt ℝ Rchart c :=
    hWcont.differentiableOn (by norm_num : (3 : WithTop ℕ∞) ≠ 0) c hcball
      |>.differentiableAt (hWopen.mem_nhds hcball)
  have hcomp := hRdiff.hasFDerivAt.comp_hasDerivAt s hline
  change HasDerivAt (fun s' => R s' y) (fderiv ℝ Rchart c v) s at hcomp
  have hderivOp := (hbounds c hcNormLt).2
  have hdir : |fderiv ℝ Rchart c v| ≤ C * ‖c‖ ^ 2 := by
    calc
      |fderiv ℝ Rchart c v| = ‖fderiv ℝ Rchart c v‖ := by rw [Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ Rchart c‖ * ‖v‖ := (fderiv ℝ Rchart c).le_opNorm v
      _ = ‖fderiv ℝ Rchart c‖ := by rw [hvnorm, mul_one]
      _ ≤ C * ‖c‖ ^ 2 := hderivOp
  have hnormSq := (sq_le_sq₀ (norm_nonneg c) (hsumNonneg s y)).2 hcNorm
  have hderiv' : |deriv (fun s' => R s' y) s| ≤ C * (|s| + ‖y‖) ^ 2 := by
    rw [hcomp.deriv]
    calc
      |fderiv ℝ Rchart c v| ≤ C * ‖c‖ ^ 2 := hdir
      _ ≤ C * (|s| + ‖y‖) ^ 2 := mul_le_mul_of_nonneg_left hnormSq hC
  exact ⟨hvalue', hderiv'⟩

end GKEK.Internal.Examples.Quadratic

end
