/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.MorseDoubleWell
public import GeometricKineticEK.Frozen.Defs.DiffChart
public import GeometricKineticEK.Frozen.Defs.hamHessForm
public import GeometricKineticEK.Frozen.Defs.qsTransverseMatrix
public import GeometricKineticEK.Frozen.Defs.qsRate
public import GeometricKineticEK.Frozen.Defs.qsDiff
public import GeometricKineticEK.Frozen.Defs.qsNormal

import GeometricKineticEK.Frozen.Thm.Provider.quadratic_saddle_det
import GeometricKineticEK.Helper.Examples.Quadratic.LemEkMorseGlobalSaddleExpansion
import GeometricKineticEK.Helper.Examples.Quadratic.PropEkQuadraticRemainderJet
import GeometricKineticEK.Helper.Examples.Std.StdC3TaylorRemainder
import GeometricKineticEK.Helper.Wells.LemSeparatorStrictHeightGap
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Two-sided local energy bounds at a Morse saddle
-/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped Matrix

namespace GKEK.Internal.Examples.Quadratic

private theorem only_two_local_minima_strict {d : ℕ} (U : GKEK.Pos d → ℝ)
    (qa qb : GKEK.Pos d) (hneq : qa ≠ qb)
    (hminima : {q | IsLocalMin U q} = {qa, qb}) (hqa : IsLocalMin U qa) :
    ∃ r : ℝ, 0 < r ∧ ∀ q, dist q qa < r → q ≠ qa → U qa < U q := by
  change ∀ᶠ q in 𝓝 qa, U qa ≤ U q at hqa
  obtain ⟨R, hR, hU⟩ := Metric.eventually_nhds_iff.mp hqa
  have hdist : 0 < dist qb qa := dist_pos.mpr hneq.symm
  let r : ℝ := min (R / 2) (dist qb qa / 2)
  have hr : 0 < r := by
    dsimp [r]
    exact lt_min (by linarith) (by linarith)
  refine ⟨r, hr, ?_⟩
  intro q hq hqne
  have hqR : dist q qa < R := by
    dsimp [r] at hq
    exact lt_of_lt_of_le hq (le_trans (min_le_left _ _) (by linarith))
  have hle : U qa ≤ U q := hU hqR
  have hval : U qa ≠ U q := by
    intro heq
    have hqLocal : IsLocalMin U q := by
      change ∀ᶠ z in 𝓝 q, U q ≤ U z
      rw [Metric.eventually_nhds_iff]
      refine ⟨R / 2, by linarith, ?_⟩
      intro z hz
      have hzR : dist z qa < R := by
        have hqhalf : dist q qa < R / 2 := by
          dsimp [r] at hq
          exact lt_of_lt_of_le hq (min_le_left _ _)
        have hzR' : dist z q + dist q qa < R / 2 + R / 2 :=
          add_lt_add hz hqhalf
        calc
          dist z qa ≤ dist z q + dist q qa := dist_triangle z q qa
          _ < R := by linarith
      rw [← heq]
      exact hU hzR
    have hmem : q = qa ∨ q = qb := by
      have : q ∈ ({qa, qb} : Set (GKEK.Pos d)) := by rw [← hminima]; exact hqLocal
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
    rcases hmem with hqa' | hqb'
    · exact hqne hqa'
    · have hqsmall : dist qb qa < dist qb qa / 2 := by
        dsimp [r] at hq
        rw [hqb'] at hq
        exact lt_of_lt_of_le hq (min_le_right _ _)
      linarith
  exact lt_of_le_of_ne hle hval

private theorem phase_q_norm_le {d : ℕ} (x : GKEK.Phase d) (q : GKEK.Pos d) :
    ‖x.q - q‖ ≤ ‖x - GKEK.Phase.mk q 0‖ := by
  have hprod := WithLp.prod_norm_eq_of_L2 (x - GKEK.Phase.mk q 0)
  have hprod' : ‖x - GKEK.Phase.mk q 0‖ =
      Real.sqrt (‖x.q - q‖ ^ 2 + ‖x.p‖ ^ 2) := by
    simpa [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_sub] using hprod
  rw [hprod']
  calc
    ‖x.q - q‖ = Real.sqrt (‖x.q - q‖ ^ 2) := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    _ ≤ Real.sqrt (‖x.q - q‖ ^ 2 + ‖x.p‖ ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg (‖x.p‖)])

private theorem phase_strict_min_of_position {d : ℕ} (U : GKEK.Pos d → ℝ)
    (q : GKEK.Pos d) (hr : ℝ) (hhr : 0 < hr)
    (hstrict : ∀ q', dist q' q < hr → q' ≠ q → U q < U q') :
    ∃ r : ℝ, 0 < r ∧ ∀ x, dist x (GKEK.Phase.mk q 0) < r →
      x ≠ GKEK.Phase.mk q 0 →
        GKEK.ham U (GKEK.Phase.mk q 0) < GKEK.ham U x := by
  refine ⟨hr, hhr, ?_⟩
  intro x hx hxne
  have hqdist : dist x.q q < hr := by
    rw [dist_eq_norm] at hx ⊢
    exact (phase_q_norm_le x q).trans_lt hx
  by_cases hqx : x.q = q
  · have hpx : x.p ≠ 0 := by
      intro hzero
      apply hxne
      apply (WithLp.ext_iff (p := 2)).2
      exact Prod.ext (by simpa [GKEK.Phase.q, GKEK.Phase.mk] using hqx)
        (by simpa [GKEK.Phase.p, GKEK.Phase.mk] using hzero)
    have hpos : 0 < ‖x.p‖ ^ 2 / 2 := by
      exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hpx)) (by norm_num)
    unfold GKEK.ham
    simp only [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
    change x.ofLp.1 = q at hqx
    rw [hqx]
    by_contra hnot
    simp only [norm_zero] at hnot
    push Not at hnot
    change 0 < ‖x.ofLp.2‖ ^ 2 / 2 at hpos
    nlinarith only [hpos, hnot]
  · have hU : U q < U x.q := hstrict x.q hqdist hqx
    have hp : 0 ≤ ‖x.p‖ ^ 2 / 2 := by positivity
    unfold GKEK.ham
    simp only [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
    change U q < U x.ofLp.1 at hU
    change 0 ≤ ‖x.ofLp.2‖ ^ 2 / 2 at hp
    exact add_lt_add_of_lt_of_le hU (by simpa using hp)

private def localBoundsBlockOperator {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    GKEK.Phase d →ₗ[ℝ] GKEK.Phase d := by
  let e := WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)
  let D : GKEK.Pos d × GKEK.Pos d →ₗ[ℝ] GKEK.Pos d × GKEK.Pos d :=
    (Matrix.toEuclideanLin A).prodMap (LinearMap.id : GKEK.Pos d →ₗ[ℝ] GKEK.Pos d)
  exact e.symm.toLinearMap.comp (D.comp e.toLinearMap)

private theorem localBoundsBlockOperator_apply {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (x : GKEK.Phase d) :
    localBoundsBlockOperator A x =
      GKEK.Phase.mk (WithLp.toLp 2 (A *ᵥ WithLp.ofLp x.q)) x.p := by
  apply (WithLp.ext_iff (p := 2)).2
  apply Prod.ext
  · apply (WithLp.ext_iff (p := 2)).2
    simp [localBoundsBlockOperator, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  · apply (WithLp.ext_iff (p := 2)).2
    simp [localBoundsBlockOperator, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private theorem localBoundsInnerBlockOperator {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (x y : GKEK.Phase d) :
    inner ℝ x (localBoundsBlockOperator A y) =
      WithLp.ofLp x.q ⬝ᵥ A *ᵥ WithLp.ofLp y.q + inner ℝ x.p y.p := by
  rw [WithLp.prod_inner_apply]
  change inner ℝ x.q (localBoundsBlockOperator A y).q +
      inner ℝ x.p (localBoundsBlockOperator A y).p = _
  rw [localBoundsBlockOperator_apply]
  simp only [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_toLp]
  congr 1
  · rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    rw [dotProduct_comm]

private noncomputable def localBoundsBilinForm {d : ℕ} :
    LinearMap.BilinForm ℝ (GKEK.Phase d) where
  toFun x := (innerSL ℝ x).toLinearMap
  map_add' x y := by ext z; simp
  map_smul' c x := by ext z; simp

private noncomputable def localBoundsHessianForm {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) : LinearMap.BilinForm ℝ (GKEK.Phase d) :=
  localBoundsBilinForm.comp LinearMap.id (localBoundsBlockOperator A)

private theorem localBoundsHessianForm_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x y : GKEK.Phase d) :
    localBoundsHessianForm A x y =
      WithLp.ofLp x.q ⬝ᵥ A *ᵥ WithLp.ofLp y.q + inner ℝ x.p y.p :=
  localBoundsInnerBlockOperator A x y

private theorem localBoundsHessianForm_eq_ham {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (x : GKEK.Phase d) :
    localBoundsHessianForm A x x = GKEK.hamHessForm A x := by
  rw [localBoundsHessianForm_apply]
  simp [GKEK.hamHessForm]

private theorem localBoundsHessianMatrix_eq {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d) :
    GKEK.qsTransverseMatrix A E =
      LinearMap.BilinForm.toMatrix
        (EuclideanSpace.basisFun (Fin (2 * d - 1)) ℝ).toBasis
        ((localBoundsHessianForm A).comp E.toLinearMap E.toLinearMap) := by
  ext i j
  simp [GKEK.qsTransverseMatrix, localBoundsHessianForm_apply,
    EuclideanSpace.basisFun_apply]

private theorem localBoundsBasisCoordinates {d : ℕ}
    (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
    ((EuclideanSpace.basisFun (Fin (2 * d - 1)) ℝ).toBasis).equivFun.symm
      (WithLp.ofLp y) = y := by
  apply ((EuclideanSpace.basisFun (Fin (2 * d - 1)) ℝ).toBasis).equivFun.injective
  ext i
  simp [EuclideanSpace.basisFun_repr]

private theorem localBoundsTransverseQuadratic {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
    WithLp.ofLp y ⬝ᵥ GKEK.qsTransverseMatrix A E *ᵥ WithLp.ofLp y =
      GKEK.hamHessForm A (E y) := by
  rw [localBoundsHessianMatrix_eq]
  rw [LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
  rw [localBoundsBasisCoordinates]
  exact localBoundsHessianForm_eq_ham A (E y)

private theorem localBoundsHamHessFormContinuous {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) :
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
  have hAq : Continuous (fun x : GKEK.Phase d => Aop x.q) := Aop.continuous.comp hq
  have hinner : Continuous (fun x : GKEK.Phase d => inner ℝ x.q (Aop x.q)) :=
    continuous_inner.comp (hq.prodMk hAq)
  have hnorm : Continuous (fun x : GKEK.Phase d => ‖x.p‖ ^ 2) :=
    (continuous_norm.comp hp).pow 2
  have hrepr : GKEK.hamHessForm A =
      fun x => inner ℝ x.q (Aop x.q) + ‖x.p‖ ^ 2 := by
    funext x
    change WithLp.ofLp x.q ⬝ᵥ A *ᵥ WithLp.ofLp x.q + ‖x.p‖ ^ 2 = _
    dsimp [Aop]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_comm]
  rw [hrepr]
  exact hinner.add hnorm

private theorem localBoundsHamHessFormSmul {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) (v : GKEK.Phase d) :
    GKEK.hamHessForm A (t • v) = t ^ 2 * GKEK.hamHessForm A v := by
  simp only [GKEK.hamHessForm, GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_smul,
    Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, norm_smul, Real.norm_eq_abs, smul_eq_mul]
  rw [mul_pow, sq_abs]
  ring

private theorem localBoundsQuadraticConstants {n : ℕ}
    (hn : 0 < n) (Q : EuclideanSpace ℝ (Fin n) → ℝ)
    (hQcont : Continuous Q) (hQsmul : ∀ t x, Q (t • x) = t ^ 2 * Q x)
    (hQpos : ∀ x, x ≠ 0 → 0 < Q x) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x,
      c * ‖x‖ ^ 2 ≤ Q x ∧ Q x ≤ C * ‖x‖ ^ 2 := by
  classical
  let S : Set (EuclideanSpace ℝ (Fin n)) := {x | ‖x‖ = 1}
  have hcompact : IsCompact S := by
    simpa [S, Metric.sphere, dist_eq_norm] using
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
  let j : Fin n := ⟨0, hn⟩
  let u : EuclideanSpace ℝ (Fin n) := EuclideanSpace.basisFun (Fin n) ℝ j
  have hu : ‖u‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one j
  have hSnonempty : S.Nonempty := ⟨u, by simpa [S] using hu⟩
  obtain ⟨umin, humin, hmin⟩ := hcompact.exists_isMinOn hSnonempty hQcont.continuousOn
  obtain ⟨umax, humax, hmax⟩ := hcompact.exists_isMaxOn hSnonempty hQcont.continuousOn
  have hminpos : 0 < Q umin := hQpos umin (by
    intro hu0
    rw [hu0] at humin
    simp [S] at humin)
  have hmaxpos : 0 < Q umax := hQpos umax (by
    intro hu0
    rw [hu0] at humax
    simp [S] at humax)
  let c : ℝ := Q umin
  let C : ℝ := Q umax
  have hc : 0 < c := by exact hminpos
  have hC : 0 < C := by exact hmaxpos
  refine ⟨c, C, hc, hC, ?_⟩
  intro x
  by_cases hx : x = 0
  · subst x
    have hzero : Q 0 = 0 := by simpa using hQsmul 0 (0 : EuclideanSpace ℝ (Fin n))
    simp [hzero]
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let x' : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
  have hx'norm : ‖x'‖ = 1 := by
    dsimp [x']
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxnorm)]
    field_simp
  have hx'S : x' ∈ S := by simpa [S] using hx'norm
  have hlow : c ≤ Q x' := hmin hx'S
  have hupp : Q x' ≤ C := hmax hx'S
  have hscale : Q x' = (‖x‖⁻¹) ^ 2 * Q x := by
    dsimp [x']
    exact hQsmul _ x
  have hinv : ‖x‖ ^ 2 * (‖x‖⁻¹) ^ 2 = 1 := by field_simp [ne_of_gt hxnorm]
  have hlow' : c * ‖x‖ ^ 2 ≤ Q x := by
    calc
      c * ‖x‖ ^ 2 ≤ Q x' * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hlow (sq_nonneg _)
      _ = Q x := by rw [hscale]; field_simp [ne_of_gt hxnorm]
  have hupp' : Q x ≤ C * ‖x‖ ^ 2 := by
    calc
      Q x = Q x' * ‖x‖ ^ 2 := by rw [hscale]; field_simp [ne_of_gt hxnorm]
      _ ≤ C * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hupp (sq_nonneg _)
  exact ⟨hlow', hupp'⟩

private def localBoundsInsertY {n : ℕ} :
    EuclideanSpace ℝ (Fin n) →L[ℝ] GKEK.Chart n :=
  (WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearEquiv
    |>.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))

/-- The local bounds step in the proof of Lemma (lem:ek-morse-global): the fixed admissible Morse
chart has one small profile box with transverse norm bounds, remainder bounds, well exclusion, and
the two local energy inequalities. -/
theorem lemEkMorseGlobalLocalBounds {d : ℕ} (U : GKEK.Pos d → ℝ)
    (qa qb qs : GKEK.Pos d) (lam1 : ℝ) (e₀ e : GKEK.Pos d)
    (hM : GKEK.MorseDoubleWell U qa qb qs lam1 e₀)
    (he : e = e₀ ∨ e = -e₀) (γ : ℝ) (hγ : 0 < γ)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (hChart : GKEK.DiffChart γ (GKEK.qsNormal γ lam1 e) E P
      (GKEK.qsDiff γ lam1)) :
    let A := GKEK.hessMat U qs
    let Hs := GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)
    let μ := GKEK.qsRate γ lam1
    let a := GKEK.qsDiff γ lam1
    let z : GKEK.Phase d := GKEK.Phase.mk qs 0
    let g : ℝ → ℝ := fun s => μ / (2 * a) * s ^ 2
    let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
      fun y => (1 / 2) * GKEK.hamHessForm A (E y)
    let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
      fun s y => GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
    let Φ : GKEK.Chart (2 * d - 1) → GKEK.Phase d := fun c => z + P c
    let Uρ : ℝ → Set (GKEK.Phase d) := fun ρ =>
      Φ '' (WithLp.toLp 2 '' ({s | g s < ρ} ×ˢ {y | G y < ρ}))
    ∃ c₁ C₁ C₂ ρ₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < ρ₁ ∧
      (∀ y, c₁ * ‖y‖ ^ 2 ≤ G y ∧ G y ≤ C₁ * ‖y‖ ^ 2) ∧
      (∀ s y, g s < ρ₁ → G y < ρ₁ →
        ‖fderiv ℝ (fun y' => R s y') y‖ ≤ C₂ * (|s| + ‖y‖) ^ 2) ∧
      (∀ s y, g s < ρ₁ → G y < ρ₁ → |R s y| ≤ (g s + G y) / 8) ∧
      GKEK.Phase.mk qa 0 ∉ closure (Uρ ρ₁) ∧
      GKEK.Phase.mk qb 0 ∉ closure (Uρ ρ₁) ∧
      ∀ s y, g s < ρ₁ → G y < ρ₁ →
        Hs - (9 / 8 : ℝ) * g s + (7 / 8 : ℝ) * G y ≤
            GKEK.ham U (Φ (WithLp.toLp 2 (s, y))) ∧
          GKEK.ham U (Φ (WithLp.toLp 2 (s, y))) ≤
            Hs - (7 / 8 : ℝ) * g s + (9 / 8 : ℝ) * G y := by
  classical
  let A := GKEK.hessMat U qs
  let Hs := GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)
  let μ := GKEK.qsRate γ lam1
  let a := GKEK.qsDiff γ lam1
  let z : GKEK.Phase d := GKEK.Phase.mk qs 0
  let g : ℝ → ℝ := fun s => μ / (2 * a) * s ^ 2
  let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
    fun y => (1 / 2) * GKEK.hamHessForm A (E y)
  let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
    fun s y => GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
  let Rchart : GKEK.Chart (2 * d - 1) → ℝ :=
    fun c => R (WithLp.ofLp c).1 (WithLp.ofLp c).2
  let Φ : GKEK.Chart (2 * d - 1) → GKEK.Phase d := fun c => z + P c
  let Uρ : ℝ → Set (GKEK.Phase d) := fun ρ =>
    Φ '' (WithLp.toLp 2 '' ({s | g s < ρ} ×ˢ {y | G y < ρ}))
  change ∃ c₁ C₁ C₂ ρ₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < ρ₁ ∧
    (∀ y, c₁ * ‖y‖ ^ 2 ≤ G y ∧ G y ≤ C₁ * ‖y‖ ^ 2) ∧
    (∀ s y, g s < ρ₁ → G y < ρ₁ →
      ‖fderiv ℝ (fun y' => R s y') y‖ ≤ C₂ * (|s| + ‖y‖) ^ 2) ∧
    (∀ s y, g s < ρ₁ → G y < ρ₁ → |R s y| ≤ (g s + G y) / 8) ∧
    GKEK.Phase.mk qa 0 ∉ closure (Uρ ρ₁) ∧ GKEK.Phase.mk qb 0 ∉ closure (Uρ ρ₁) ∧
    ∀ s y, g s < ρ₁ → G y < ρ₁ →
      Hs - (9 / 8 : ℝ) * g s + (7 / 8 : ℝ) * G y ≤
          GKEK.ham U (Φ (WithLp.toLp 2 (s, y))) ∧
        GKEK.ham U (Φ (WithLp.toLp 2 (s, y))) ≤
          Hs - (7 / 8 : ℝ) * g s + (9 / 8 : ℝ) * G y
  have hd : 0 < d := by
    by_contra h
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h
    subst d
    have hnorm : ‖e₀‖ = 1 := hM.index.2.2.1
    have he0 : e₀ = 0 := Subsingleton.elim _ _
    rw [he0, norm_zero] at hnorm
    norm_num at hnorm
  have hn : 0 < 2 * d - 1 := by omega
  have hA : GKEK.MorseIndexOne A lam1 e := by
    rcases he with he0 | hem
    · subst e
      exact hM.index
    · subst e
      rcases hM.index with ⟨hSym, hlam, hnorm, heig, hpos⟩
      refine ⟨hSym, hlam, ?_, ?_, ?_⟩
      · simpa using hnorm
      · change A *ᵥ (-(WithLp.ofLp e₀)) =
          (-lam1) • (-(WithLp.ofLp e₀))
        change A *ᵥ WithLp.ofLp e₀ = (-lam1) • WithLp.ofLp e₀ at heig
        rw [Matrix.mulVec_neg, heig]
        module
      · intro v hv hv0
        apply hpos v ?_ hv0
        simpa using hv
  have hExp : GKEK.QuadSaddleExpansion U qs Hs A := by
    exact lemEkMorseGlobalSaddleExpansion U qs Hs lam1 e₀ hM.c2 hM.crit
      (by simpa [Hs] using hM.height) (by simpa [Hs] using hM.unique) hM.index hM.c3
  have hqaMin : IsLocalMin U qa := by
    have hmem : qa ∈ {q | IsLocalMin U q} := by
      rw [hM.standing.minima]
      simp
    exact hmem
  have hqbMin : IsLocalMin U qb := by
    have hmem : qb ∈ {q | IsLocalMin U q} := by
      rw [hM.standing.minima]
      simp
    exact hmem
  have hqaPositionStrict := only_two_local_minima_strict U qa qb
    hM.standing.ne hM.standing.minima hqaMin
  have hminimaSwap : {q | IsLocalMin U q} = ({qb, qa} : Set (GKEK.Pos d)) := by
    calc
      {q | IsLocalMin U q} = ({qa, qb} : Set (GKEK.Pos d)) := hM.standing.minima
      _ = ({qb, qa} : Set (GKEK.Pos d)) := by
        ext q
        simp [or_comm]
  have hqbPositionStrict := only_two_local_minima_strict U qb qa
    hM.standing.ne.symm hminimaSwap hqbMin
  obtain ⟨ra, hra, hqaStrict⟩ := hqaPositionStrict
  obtain ⟨rb, hrb, hqbStrict⟩ := hqbPositionStrict
  have hxaStrict := phase_strict_min_of_position U qa ra hra hqaStrict
  have hxbStrict := phase_strict_min_of_position U qb rb hrb hqbStrict
  have hHamCont : Continuous (GKEK.ham U) := by
    have hUcont : Continuous U := hM.c2.continuous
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
    change Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    exact (hUcont.comp hq).add ((continuous_norm.comp hp).pow 2 |>.mul continuous_const)
  let H : ContinuousMap (GKEK.Phase d) ℝ := ⟨GKEK.ham U, hHamCont⟩
  let xa : GKEK.Phase d := GKEK.Phase.mk qa 0
  let xb : GKEK.Phase d := GKEK.Phase.mk qb 0
  have hxab : xa ≠ xb := by
    intro heq
    have hqeq := congrArg GKEK.Phase.q heq
    have : qa = qb := by simpa [xa, xb, GKEK.Phase.mk, GKEK.Phase.q] using hqeq
    exact hM.standing.ne this
  have hgapGeneric :=
    GKEK.Internal.Wells.separator_strict_height_gap H xa xb hxab hxaStrict hxbStrict
  have hgap' : max (H xa) (H xb) < Hs := by
    rw [GKEK.Internal.Wells.phaseCommunicationHeight_ham U hHamCont xa xb] at hgapGeneric
    change Hs > max (H xa) (H xb) at hgapGeneric
    exact hgapGeneric
  have hgap : max (U qa) (U qb) < Hs := by
    have hxa : H xa = U qa := by
      simp [H, xa, GKEK.ham, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
    have hxb : H xb = U qb := by
      simp [H, xb, GKEK.ham, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
    rw [hxa, hxb] at hgap'
    exact hgap'
  have hEperp : ∀ y, inner ℝ (GKEK.qsNormal γ lam1 e) (E y) = 0 := hChart.2.2.1
  have hBpos :=
    (GKEK.Internal.quadratic_saddle_det hd γ hγ A lam1 e hA E hEperp).1
  have hGcont : Continuous G := by
    change Continuous (fun y => (1 / 2 : ℝ) * GKEK.hamHessForm A (E y))
    exact continuous_const.mul ((localBoundsHamHessFormContinuous A).comp E.continuous)
  have hGsmul : ∀ t y, G (t • y) = t ^ 2 * G y := by
    intro t y
    dsimp [G]
    rw [E.map_smul]
    calc
      (1 / 2 : ℝ) * GKEK.hamHessForm A (t • E y) =
          (1 / 2 : ℝ) * (t ^ 2 * GKEK.hamHessForm A (E y)) :=
        congrArg (fun x : ℝ => (1 / 2 : ℝ) * x) (localBoundsHamHessFormSmul A t (E y))
      _ = t ^ 2 * ((1 / 2 : ℝ) * GKEK.hamHessForm A (E y)) := by ring
  have hGpos : ∀ y, y ≠ 0 → 0 < G y := by
    intro y hy
    have hvec : WithLp.ofLp y ≠ 0 := by
      intro hy0
      apply hy
      exact WithLp.ofLp_injective 2 hy0
    have hquad : 0 < WithLp.ofLp y ⬝ᵥ
        GKEK.qsTransverseMatrix A E *ᵥ WithLp.ofLp y :=
      hBpos.dotProduct_mulVec_pos hvec
    dsimp [G]
    rw [← localBoundsTransverseQuadratic A E y]
    exact mul_pos (by norm_num) hquad
  obtain ⟨c₁, C₁, hc₁, hC₁, hGbounds⟩ :=
    localBoundsQuadraticConstants hn G hGcont hGsmul hGpos
  have hjets :=
    propEkQuadraticRemainderJet hd U γ hγ qs Hs A lam1 e hA hExp E P hChart
  obtain ⟨r₀, hr₀, hRcont, hRzero, hRfirst, hRsecond⟩ := hjets
  let W : Set (GKEK.Chart (2 * d - 1)) :=
    {c : GKEK.Chart (2 * d - 1) | g (WithLp.ofLp c).1 < r₀ ∧
      G (WithLp.ofLp c).2 < r₀}
  have hfst : Continuous (fun c : GKEK.Chart (2 * d - 1) => (WithLp.ofLp c).1) := by
    let fstL : GKEK.Chart (2 * d - 1) →L[ℝ] ℝ :=
      WithLp.fstL 2 ℝ ℝ (EuclideanSpace ℝ (Fin (2 * d - 1)))
    change Continuous (fun c => fstL c)
    exact fstL.continuous
  have hsnd : Continuous
      (fun c : GKEK.Chart (2 * d - 1) => (WithLp.ofLp c).2) := by
    let sndL : GKEK.Chart (2 * d - 1) →L[ℝ] EuclideanSpace ℝ (Fin (2 * d - 1)) :=
      WithLp.sndL 2 ℝ ℝ (EuclideanSpace ℝ (Fin (2 * d - 1)))
    change Continuous (fun c => sndL c)
    exact sndL.continuous
  have hgcont : Continuous g := by
    dsimp [g]
    fun_prop
  have hWopen : IsOpen W := by
    change IsOpen {c : GKEK.Chart (2 * d - 1) |
      g (WithLp.ofLp c).1 < r₀ ∧ G (WithLp.ofLp c).2 < r₀}
    change IsOpen
      ({c : GKEK.Chart (2 * d - 1) | g (WithLp.ofLp c).1 < r₀} ∩
        {c : GKEK.Chart (2 * d - 1) | G (WithLp.ofLp c).2 < r₀})
    exact (isOpen_lt (hgcont.comp hfst) continuous_const).inter
      (isOpen_lt (hGcont.comp hsnd) continuous_const)
  have hGzero : G (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) = 0 := by
    dsimp [G]
    rw [E.map_zero]
    simp [GKEK.hamHessForm, GKEK.Phase.q, GKEK.Phase.p]
  have hWzero : (0 : GKEK.Chart (2 * d - 1)) ∈ W := by
    change g 0 < r₀ ∧ G 0 < r₀
    rw [hGzero]
    simpa [g] using hr₀
  obtain ⟨rW, hrW, hballW⟩ :=
    Metric.mem_nhds_iff.mp (hWopen.mem_nhds hWzero)
  have hF : ContDiffOn ℝ 3 Rchart (Metric.ball (0 : GKEK.Chart (2 * d - 1)) rW) := by
    apply hRcont.mono
    exact hballW
  have hgzero : g 0 = 0 := by simp [g]
  have hHessZero : GKEK.hamHessForm A (0 : GKEK.Phase d) = 0 := by
    simp [GKEK.hamHessForm, GKEK.Phase.q, GKEK.Phase.p]
  have hFzero : Rchart 0 = 0 := by
    simpa [Rchart, R, z, hgzero, hGzero, hHessZero] using hRzero
  have hFfirst : fderiv ℝ Rchart 0 = 0 := hRfirst
  have hFsecond : fderiv ℝ (fderiv ℝ Rchart) 0 = 0 := hRsecond
  obtain ⟨rT, Cτ, hrT, hCτ, hballT, hTaylor⟩ :=
    GKEK.Internal.Examples.Std.c3TaylorRemainder Metric.isOpen_ball (convex_ball _ _)
      (Metric.mem_ball_self hrW) Rchart hF hFzero hFfirst hFsecond
  have hμ : 0 < μ := by
    have hlam : 0 < lam1 := hA.2.1
    unfold μ GKEK.qsRate
    have hroot : γ < Real.sqrt (γ ^ 2 + 4 * lam1) := by
      apply Real.lt_sqrt_of_sq_lt
      have hfour : 0 < 4 * lam1 := mul_pos (by norm_num) hlam
      nlinarith only [hfour, hγ]
    linarith
  have hnperp : (GKEK.qsNormal γ lam1 e).p ≠ 0 := hChart.2.1
  have haEq : a = γ * ‖(GKEK.qsNormal γ lam1 e).p‖ ^ 2 := hChart.2.2.2.1
  have ha : 0 < a := by
    rw [haEq]
    exact mul_pos hγ (sq_pos_of_pos (norm_pos_iff.mpr hnperp))
  let κ : ℝ := μ / (2 * a)
  have hκ : 0 < κ := by
    dsimp [κ]
    exact div_pos hμ (mul_pos (by norm_num) ha)
  let m : ℝ := min κ c₁
  have hm : 0 < m := by dsimp [m]; exact lt_min hκ hc₁
  let δ : ℝ := min (rT / 2) (m / (16 * (Cτ + 1)))
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min (by linarith [hrT]) (div_pos hm (by positivity))
  let ρcoord : ℝ := min (κ * (δ / 2) ^ 2) (c₁ * (δ / 2) ^ 2)
  have hρcoord : 0 < ρcoord := by
    dsimp [ρcoord]
    exact lt_min (mul_pos hκ (sq_pos_of_pos (by linarith [hδ])))
      (mul_pos hc₁ (sq_pos_of_pos (by linarith [hδ])))
  let ρgap : ℝ := (4 / 9 : ℝ) * (Hs - max (U qa) (U qb))
  have hρgap : 0 < ρgap := by
    dsimp [ρgap]
    exact mul_pos (by norm_num) (sub_pos.mpr hgap)
  let ρ₁ : ℝ := min ρcoord ρgap
  have hρ₁ : 0 < ρ₁ := by dsimp [ρ₁]; exact lt_min hρcoord hρgap
  have hρcoord_le : ρ₁ ≤ κ * (δ / 2) ^ 2 :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have hρgap_le : ρ₁ ≤ (4 / 9 : ℝ) * (Hs - max (U qa) (U qb)) := by
    dsimp [ρ₁, ρgap]
    exact min_le_right _ _
  have hwellGap : max (U qa) (U qb) < Hs - (9 / 8 : ℝ) * ρ₁ := by
    nlinarith only [hgap, hρgap_le]
  have hκ_eq : g = fun s => κ * s ^ 2 := by
    funext s
    simp [g, κ]
  have hcoordinates : ∀ s y, g s < ρ₁ → G y < ρ₁ →
      |s| < δ / 2 ∧ ‖y‖ < δ / 2 := by
    intro s y hgs hGy
    have hgs' : κ * s ^ 2 < ρ₁ := by simpa only [hκ_eq] using hgs
    have hsSq : s ^ 2 < (δ / 2) ^ 2 :=
      (mul_lt_mul_iff_of_pos_left hκ).mp (lt_of_lt_of_le hgs' hρcoord_le)
    have hsabs : |s| < δ / 2 :=
      (sq_lt_sq₀ (abs_nonneg s) (by positivity)).mp (by simpa [sq_abs] using hsSq)
    have hGlt : c₁ * ‖y‖ ^ 2 < c₁ * (δ / 2) ^ 2 :=
      lt_of_le_of_lt (hGbounds y).1 (lt_of_lt_of_le hGy
        (le_trans (min_le_left _ _) (min_le_right _ _)))
    have hySq : ‖y‖ ^ 2 < (δ / 2) ^ 2 :=
      (mul_lt_mul_iff_of_pos_left hc₁).mp hGlt
    have hyNorm : ‖y‖ < δ / 2 :=
      (sq_lt_sq₀ (norm_nonneg y) (by positivity)).mp hySq
    exact ⟨hsabs, hyNorm⟩
  have hsumBound : ∀ s y, g s < ρ₁ → G y < ρ₁ →
      |s| + ‖y‖ < δ := by
    intro s y hgs hGy
    obtain ⟨hs, hy⟩ := hcoordinates s y hgs hGy
    linarith
  have hprofileNonneg : ∀ s y, g s < ρ₁ → G y < ρ₁ → 0 ≤ g s + G y := by
    intro s y hgs hGy
    have hg : 0 ≤ g s := by rw [hκ_eq]; positivity
    have hG : 0 ≤ G y := le_trans (by positivity) (hGbounds y).1
    exact add_nonneg hg hG
  have hprofileCompare : ∀ s y, g s < ρ₁ → G y < ρ₁ →
      m * (s ^ 2 + ‖y‖ ^ 2) ≤ g s + G y := by
    intro s y hgs hGy
    have hmκ : m ≤ κ := min_le_left _ _
    have hmc : m ≤ c₁ := min_le_right _ _
    calc
      m * (s ^ 2 + ‖y‖ ^ 2) = m * s ^ 2 + m * ‖y‖ ^ 2 := by ring
      _ ≤ κ * s ^ 2 + c₁ * ‖y‖ ^ 2 := add_le_add
        (mul_le_mul_of_nonneg_right hmκ (sq_nonneg s))
        (mul_le_mul_of_nonneg_right hmc (sq_nonneg ‖y‖))
      _ ≤ g s + G y := by
        rw [congrFun hκ_eq s]
        exact add_le_add le_rfl (hGbounds y).1
  have hsumSq : ∀ (s : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1))),
      (|s| + ‖y‖) ^ 2 ≤ 2 * (s ^ 2 + ‖y‖ ^ 2) := by
    intro s y
    nlinarith only [sq_nonneg (|s| - ‖y‖), sq_abs s, sq_nonneg ‖y‖]
  have hsumProfile : ∀ s y, g s < ρ₁ → G y < ρ₁ →
      (|s| + ‖y‖) ^ 2 ≤ (2 / m) * (g s + G y) := by
    intro s y hgs hGy
    have hmul := mul_le_mul_of_nonneg_left (hsumSq s y) (le_of_lt hm)
    have hmulBound : (|s| + ‖y‖) ^ 2 * m ≤ 2 * (g s + G y) := by
      calc
        (|s| + ‖y‖) ^ 2 * m = m * (|s| + ‖y‖) ^ 2 := by ring
        _ ≤ m * (2 * (s ^ 2 + ‖y‖ ^ 2)) := by nlinarith only [hmul]
        _ ≤ 2 * (g s + G y) := by nlinarith only [hprofileCompare s y hgs hGy]
    have hdiv : (|s| + ‖y‖) ^ 2 ≤ (2 * (g s + G y)) / m :=
      (le_div_iff₀ hm).2 hmulBound
    calc
      (|s| + ‖y‖) ^ 2 ≤ (2 * (g s + G y)) / m := hdiv
      _ = (2 / m) * (g s + G y) := by ring
  have hδsmall : δ ≤ m / (16 * (Cτ + 1)) := le_trans (min_le_right _ _) le_rfl
  have hcoef : Cτ * δ * (2 / m) ≤ (1 / 8 : ℝ) := by
    calc
      Cτ * δ * (2 / m) ≤ Cτ * (m / (16 * (Cτ + 1))) * (2 / m) := by
        gcongr
      _ = Cτ / (8 * (Cτ + 1)) := by field_simp [ne_of_gt hm]; ring
      _ ≤ (1 / 8 : ℝ) := by
        have hden : 0 < 8 * (Cτ + 1) := by positivity
        have hCt : Cτ ≤ Cτ + 1 := by linarith
        calc
          Cτ / (8 * (Cτ + 1)) ≤ (Cτ + 1) / (8 * (Cτ + 1)) :=
            div_le_div_of_nonneg_right hCt (le_of_lt hden)
          _ = (1 / 8 : ℝ) := by field_simp [ne_of_gt hden]
  have hRbound : ∀ s y, g s < ρ₁ → G y < ρ₁ →
      |R s y| ≤ (g s + G y) / 8 := by
    intro s y hgs hGy
    let c : GKEK.Chart (2 * d - 1) := WithLp.toLp 2 (s, y)
    have hsumNonneg : 0 ≤ |s| + ‖y‖ := by positivity
    have hcNorm : ‖c‖ ≤ |s| + ‖y‖ := by
      rw [show c = WithLp.toLp 2 (s, y) from rfl, WithLp.prod_norm_eq_of_L2]
      simp only [WithLp.toLp_fst, Real.norm_eq_abs, sq_abs, WithLp.toLp_snd]
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · nlinarith only [mul_nonneg (abs_nonneg s) (norm_nonneg y), sq_abs s]
    have hsmall := hsumBound s y hgs hGy
    have hcNormLt : ‖c‖ < rT := by
      exact lt_of_le_of_lt hcNorm (lt_of_lt_of_le hsmall (by
        dsimp [δ] at hδ
        exact le_trans (min_le_left _ _) (by linarith)))
    have hcball : c ∈ Metric.ball (0 : GKEK.Chart (2 * d - 1)) rT := by
      simpa [Metric.mem_ball, dist_zero_right] using hcNormLt
    have hTaylorAt := hTaylor c hcNormLt
    have hvalue : |R s y| ≤ Cτ * (|s| + ‖y‖) ^ 3 := by
      have hpow := pow_le_pow_left₀ (norm_nonneg c) hcNorm 3
      calc
        |R s y| = |Rchart c| := by simp [Rchart, c]
        _ ≤ Cτ * ‖c‖ ^ 3 := hTaylorAt.1
        _ ≤ Cτ * (|s| + ‖y‖) ^ 3 :=
          mul_le_mul_of_nonneg_left hpow hCτ
    have hprod : (|s| + ‖y‖) ^ 3 ≤
        δ * ((2 / m) * (g s + G y)) := by
      have hsumSq' := hsumProfile s y hgs hGy
      have hprod₁ : (|s| + ‖y‖) * (|s| + ‖y‖) ^ 2 ≤
          δ * ((2 / m) * (g s + G y)) := by
        calc
          (|s| + ‖y‖) * (|s| + ‖y‖) ^ 2 ≤
              (|s| + ‖y‖) * ((2 / m) * (g s + G y)) :=
            mul_le_mul_of_nonneg_left hsumSq' hsumNonneg
          _ ≤ δ * ((2 / m) * (g s + G y)) := by
            apply mul_le_mul_of_nonneg_right (le_of_lt hsmall)
            exact mul_nonneg (by positivity) (hprofileNonneg s y hgs hGy)
      calc
        (|s| + ‖y‖) ^ 3 = (|s| + ‖y‖) * (|s| + ‖y‖) ^ 2 := by ring
        _ ≤ δ * ((2 / m) * (g s + G y)) := hprod₁
    calc
      |R s y| ≤ Cτ * (|s| + ‖y‖) ^ 3 := hvalue
      _ ≤ Cτ * (δ * ((2 / m) * (g s + G y))) :=
        mul_le_mul_of_nonneg_left hprod hCτ
      _ = (Cτ * δ * (2 / m)) * (g s + G y) := by ring
      _ ≤ (1 / 8 : ℝ) * (g s + G y) :=
        mul_le_mul_of_nonneg_right hcoef (hprofileNonneg s y hgs hGy)
      _ = (g s + G y) / 8 := by ring
  have hC₂ : 0 < Cτ + 1 := by linarith [hCτ]
  have hderivBound : ∀ s y, g s < ρ₁ → G y < ρ₁ →
      ‖fderiv ℝ (fun y' => R s y') y‖ ≤ (Cτ + 1) * (|s| + ‖y‖) ^ 2 := by
    intro s y hgs hGy
    let c : GKEK.Chart (2 * d - 1) := WithLp.toLp 2 (s, y)
    let T : EuclideanSpace ℝ (Fin (2 * d - 1)) →L[ℝ] GKEK.Chart (2 * d - 1) :=
      localBoundsInsertY
    let L : EuclideanSpace ℝ (Fin (2 * d - 1)) → GKEK.Chart (2 * d - 1) :=
      fun y' => c + T (y' - y)
    have hsumNonneg : 0 ≤ |s| + ‖y‖ := by positivity
    have hcNorm : ‖c‖ ≤ |s| + ‖y‖ := by
      rw [show c = WithLp.toLp 2 (s, y) from rfl, WithLp.prod_norm_eq_of_L2]
      simp only [WithLp.toLp_fst, Real.norm_eq_abs, sq_abs, WithLp.toLp_snd]
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · nlinarith only [mul_nonneg (abs_nonneg s) (norm_nonneg y), sq_abs s]
    have hsmall := hsumBound s y hgs hGy
    have hcNormLt : ‖c‖ < rT := by
      exact lt_of_le_of_lt hcNorm (lt_of_lt_of_le hsmall (by
        dsimp [δ] at hδ
        exact le_trans (min_le_left _ _) (by linarith)))
    have hcball : c ∈ Metric.ball (0 : GKEK.Chart (2 * d - 1)) rT := by
      simpa [Metric.mem_ball, dist_zero_right] using hcNormLt
    have hcW : c ∈ W := hballW (hballT hcball)
    have hRdiff : DifferentiableAt ℝ Rchart c :=
      hRcont.differentiableOn (by norm_num : (3 : WithTop ℕ∞) ≠ 0) c hcW
        |>.differentiableAt (hWopen.mem_nhds hcW)
    have hTnorm : ∀ v, ‖T v‖ = ‖v‖ := by
      intro v
      simp [T, localBoundsInsertY, WithLp.norm_toLp_snd]
    have hTop : ‖T‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
      intro v
      rw [hTnorm v]
      simp
    have hLderiv : HasFDerivAt L T y := by
      simpa [L, add_comm] using
        ((T.hasFDerivAt).comp y ((hasFDerivAt_id y).sub_const y)).const_add c
    have hLvalue : ∀ y', L y' = WithLp.toLp 2 (s, y') := by
      intro y'
      apply (WithLp.ext_iff (p := 2)).2
      apply Prod.ext
      · simp [L, c, T, localBoundsInsertY]
      · simp [L, c, T, localBoundsInsertY]
    have hcomp : HasFDerivAt (fun y' => Rchart (L y'))
        ((fderiv ℝ Rchart c).comp T) y := by
      have hLy : L y = c := by simp [L]
      have hRdiff' : DifferentiableAt ℝ Rchart (L y) := by
        simpa [hLy] using hRdiff
      convert hRdiff'.hasFDerivAt.comp y hLderiv using 1
      all_goals first | rfl | rw [hLy]
    have hcomp' : HasFDerivAt (fun y' => R s y')
        ((fderiv ℝ Rchart c).comp T) y := by
      convert hcomp using 1
      funext y'
      simp [hLvalue y', Rchart]
    have hfd : fderiv ℝ (fun y' => R s y') y =
        (fderiv ℝ Rchart c).comp T := hcomp'.fderiv
    have hTaylorDeriv := hTaylor c hcNormLt |>.2
    have hcompNorm : ‖(fderiv ℝ Rchart c).comp T‖ ≤
        ‖fderiv ℝ Rchart c‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
    have hTaylorDerivNonneg : 0 ≤ Cτ * ‖c‖ ^ 2 := mul_nonneg hCτ (sq_nonneg _)
    have hderivCubic : ‖fderiv ℝ (fun y' => R s y') y‖ ≤ Cτ * ‖c‖ ^ 2 := by
      rw [hfd]
      calc
        ‖(fderiv ℝ Rchart c).comp T‖ ≤ ‖fderiv ℝ Rchart c‖ * ‖T‖ := hcompNorm
        _ ≤ (Cτ * ‖c‖ ^ 2) * 1 :=
          mul_le_mul hTaylorDeriv hTop (norm_nonneg T) hTaylorDerivNonneg
        _ = Cτ * ‖c‖ ^ 2 := by ring
    have hcSq : ‖c‖ ^ 2 ≤ (|s| + ‖y‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg c) hsumNonneg).2 hcNorm
    calc
      ‖fderiv ℝ (fun y' => R s y') y‖ ≤ Cτ * ‖c‖ ^ 2 := hderivCubic
      _ ≤ Cτ * (|s| + ‖y‖) ^ 2 := mul_le_mul_of_nonneg_left hcSq hCτ
      _ ≤ (Cτ + 1) * (|s| + ‖y‖) ^ 2 := by
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have henergy : ∀ s y, g s < ρ₁ → G y < ρ₁ →
      Hs - (9 / 8 : ℝ) * g s + (7 / 8 : ℝ) * G y ≤
          GKEK.ham U (Φ (WithLp.toLp 2 (s, y))) ∧
        GKEK.ham U (Φ (WithLp.toLp 2 (s, y))) ≤
          Hs - (7 / 8 : ℝ) * g s + (9 / 8 : ℝ) * G y := by
    intro s y hgs hGy
    have hrem := hRbound s y hgs hGy
    have hrem' : -(g s + G y) / 8 ≤ R s y ∧ R s y ≤ (g s + G y) / 8 := by
      have habs := abs_le.mp hrem
      constructor
      · convert habs.1 using 1; ring
      · exact habs.2
    have hbase : GKEK.ham U (Φ (WithLp.toLp 2 (s, y))) =
        Hs - g s + G y + R s y := by
      dsimp [R, Φ]
      ring
    rw [hbase]
    constructor
    · calc
        Hs - (9 / 8 : ℝ) * g s + (7 / 8 : ℝ) * G y =
            (Hs - g s + G y) - (g s + G y) / 8 := by ring
        _ ≤ Hs - g s + G y + R s y := by
          convert add_le_add_left hrem'.1 (Hs - g s + G y) using 1 <;> ring
    · calc
        Hs - g s + G y + R s y ≤
            Hs - g s + G y + (g s + G y) / 8 :=
          add_le_add_right hrem'.2 (Hs - g s + G y)
        _ = Hs - (7 / 8 : ℝ) * g s + (9 / 8 : ℝ) * G y := by ring
  have hboxLower : ∀ x ∈ Uρ ρ₁, Hs - (9 / 8 : ℝ) * ρ₁ ≤ GKEK.ham U x := by
    intro x hx
    rcases hx with ⟨c, hc, hxc⟩
    rcases hc with ⟨v, hv, hvc⟩
    rcases v with ⟨s, y⟩
    have hxval : x = Φ (WithLp.toLp 2 (s, y)) := by
      calc
        x = Φ c := hxc.symm
        _ = Φ (WithLp.toLp 2 (s, y)) := by rw [hvc]
    rcases Set.mem_prod.mp hv with ⟨hs, hy⟩
    change g s < ρ₁ at hs
    change G y < ρ₁ at hy
    have hE := (henergy s y hs hy).1
    have hg : 0 ≤ g s := by rw [hκ_eq]; positivity
    have hG : 0 ≤ G y := le_trans (by positivity) (hGbounds y).1
    have hprofile : g s + G y ≤ 2 * ρ₁ := by
      nlinarith only [add_le_add (le_of_lt hs) (le_of_lt hy)]
    calc
      Hs - (9 / 8 : ℝ) * ρ₁ ≤ Hs - (9 / 8 : ℝ) * g s + (7 / 8 : ℝ) * G y := by
        nlinarith only [hs, hG]
      _ ≤ GKEK.ham U (Φ (WithLp.toLp 2 (s, y))) := hE
      _ = GKEK.ham U x := by rw [hxval]
  have hClosed : IsClosed {x : GKEK.Phase d |
      Hs - (9 / 8 : ℝ) * ρ₁ ≤ GKEK.ham U x} :=
    isClosed_le continuous_const hHamCont
  have hclosure : closure (Uρ ρ₁) ⊆
      {x : GKEK.Phase d | Hs - (9 / 8 : ℝ) * ρ₁ ≤ GKEK.ham U x} :=
    closure_minimal hboxLower hClosed
  have hqaNot : GKEK.Phase.mk qa 0 ∉ closure (Uρ ρ₁) := by
    intro hqa
    have hlow := hclosure hqa
    have hlt : GKEK.ham U (GKEK.Phase.mk qa 0) < Hs - (9 / 8 : ℝ) * ρ₁ := by
      have hle : U qa ≤ max (U qa) (U qb) := le_max_left _ _
      have hstrict := lt_of_le_of_lt hle hwellGap
      simpa [GKEK.ham, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hstrict
    have hlow' : Hs - (9 / 8 : ℝ) * ρ₁ ≤ GKEK.ham U (GKEK.Phase.mk qa 0) := hlow
    exact (not_le_of_gt hlt) hlow'
  have hqbNot : GKEK.Phase.mk qb 0 ∉ closure (Uρ ρ₁) := by
    intro hqb
    have hlow := hclosure hqb
    have hlt : GKEK.ham U (GKEK.Phase.mk qb 0) < Hs - (9 / 8 : ℝ) * ρ₁ := by
      have hle : U qb ≤ max (U qa) (U qb) := le_max_right _ _
      have hstrict := lt_of_le_of_lt hle hwellGap
      simpa [GKEK.ham, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hstrict
    have hlow' : Hs - (9 / 8 : ℝ) * ρ₁ ≤ GKEK.ham U (GKEK.Phase.mk qb 0) := hlow
    exact (not_le_of_gt hlt) hlow'
  refine ⟨c₁, C₁, Cτ + 1, ρ₁, hc₁, hC₁, hC₂, hρ₁, hGbounds, ?_, ?_,
    hqaNot, hqbNot, ?_⟩
  · exact hderivBound
  · exact hRbound
  · exact henergy

end GKEK.Internal.Examples.Quadratic

end
