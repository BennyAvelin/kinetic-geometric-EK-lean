/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.DiffChart
public import GeometricKineticEK.Frozen.Defs.MorseIndexOne
public import GeometricKineticEK.Frozen.Defs.qsDiff
public import GeometricKineticEK.Frozen.Defs.qsNormal
public import GeometricKineticEK.Frozen.Defs.Mgamma
public import GeometricKineticEK.Frozen.Defs.hamHessForm
import GeometricKineticEK.Helper.Assembly.Defs
import GeometricKineticEK.Helper.Examples.Quadratic.PropEkQuadraticChartIdentities
import GeometricKineticEK.Helper.Examples.Std.StdOrthonormalFrameCompletion

/-! # The quadratic chart at the Morse saddle -/

@[expose] public section

namespace GKEK.Internal.Examples.Quadratic

open scoped Matrix

private noncomputable def chartConstructionPhaseBasis (d : ℕ) :
    OrthonormalBasis (Fin (2 * d)) ℝ (GKEK.Phase d) :=
  ((EuclideanSpace.basisFun (Fin d) ℝ).prod (EuclideanSpace.basisFun (Fin d) ℝ)).reindex
    (GKEK.Internal.Assembly.ekPhaseCoordinateIndexEquiv d)

private def chartConstructionHessianAction {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (x : GKEK.Phase d) : GKEK.Phase d :=
  GKEK.Phase.mk (WithLp.toLp 2 (A *ᵥ WithLp.ofLp x.q)) x.p

private theorem chartConstructionHessianAction_add {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (x y : GKEK.Phase d) :
    chartConstructionHessianAction A (x + y) =
      chartConstructionHessianAction A x + chartConstructionHessianAction A y := by
  apply (WithLp.ext_iff (p := 2)).2
  apply Prod.ext
  · apply (WithLp.ext_iff (p := 2)).2
    simp [chartConstructionHessianAction, GKEK.Phase.q, GKEK.Phase.p,
      GKEK.Phase.mk, Matrix.mulVec_add]
  · simp [chartConstructionHessianAction, GKEK.Phase.q, GKEK.Phase.p,
      GKEK.Phase.mk]

private theorem chartConstructionHessianAction_smul {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (x : GKEK.Phase d) :
    chartConstructionHessianAction A (c • x) = c • chartConstructionHessianAction A x := by
  apply (WithLp.ext_iff (p := 2)).2
  apply Prod.ext
  · simp [chartConstructionHessianAction, GKEK.Phase.q, GKEK.Phase.p,
      GKEK.Phase.mk, Matrix.mulVec_smul]
  · simp [chartConstructionHessianAction, GKEK.Phase.q, GKEK.Phase.p,
      GKEK.Phase.mk]

private theorem chartConstructionHessianForm_eq_inner {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (x : GKEK.Phase d) :
    GKEK.hamHessForm A x = inner ℝ x (chartConstructionHessianAction A x) := by
  simp only [GKEK.hamHessForm, chartConstructionHessianAction,
    GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk, WithLp.prod_inner_apply]
  rw [real_inner_comm]
  simp [EuclideanSpace.inner_eq_star_dotProduct]

private theorem chartConstructionHessianAction_inner_comm {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsSymm) (x y : GKEK.Phase d) :
    inner ℝ x (chartConstructionHessianAction A y) =
      inner ℝ (chartConstructionHessianAction A x) y := by
  have hq : inner ℝ x.q (WithLp.toLp 2 (A *ᵥ WithLp.ofLp y.q)) =
      inner ℝ (WithLp.toLp 2 (A *ᵥ WithLp.ofLp x.q)) y.q := by
    calc
      inner ℝ x.q (WithLp.toLp 2 (A *ᵥ WithLp.ofLp y.q)) =
          WithLp.ofLp x.q ⬝ᵥ A *ᵥ WithLp.ofLp y.q := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial]
        exact dotProduct_comm _ _
      _ = WithLp.ofLp y.q ⬝ᵥ A *ᵥ WithLp.ofLp x.q :=
        hA.dotProduct_mulVec_comm
      _ = inner ℝ (WithLp.toLp 2 (A *ᵥ WithLp.ofLp x.q)) y.q := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial]
  change inner ℝ x.q (WithLp.toLp 2 (A *ᵥ WithLp.ofLp y.q)) +
      inner ℝ x.p y.p =
    inner ℝ (WithLp.toLp 2 (A *ᵥ WithLp.ofLp x.q)) y.q + inner ℝ x.p y.p
  rw [hq]

private theorem chartConstructionHessianForm_add {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsSymm) (x y : GKEK.Phase d) :
    GKEK.hamHessForm A (x + y) =
      GKEK.hamHessForm A x + GKEK.hamHessForm A y +
        2 * inner ℝ (chartConstructionHessianAction A x) y := by
  rw [chartConstructionHessianForm_eq_inner, chartConstructionHessianAction_add]
  simp only [inner_add_left, inner_add_right, chartConstructionHessianForm_eq_inner]
  rw [chartConstructionHessianAction_inner_comm A hA x y]
  rw [real_inner_comm (y) (chartConstructionHessianAction A x)]
  ring

private theorem chartConstructionHessianForm_smul {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (x : GKEK.Phase d) :
    GKEK.hamHessForm A (c • x) = c ^ 2 * GKEK.hamHessForm A x := by
  rw [chartConstructionHessianForm_eq_inner, chartConstructionHessianAction_smul,
    inner_smul_left, inner_smul_right, chartConstructionHessianForm_eq_inner]
  simp only [starRingEnd_apply, star_trivial]
  ring

private theorem chartConstructionDiffusion_eq {d : ℕ} (γ lam1 : ℝ)
    (e : GKEK.Pos d) (he : ‖e‖ = 1) :
    GKEK.qsDiff γ lam1 =
      γ * ‖(GKEK.qsNormal γ lam1 e).p‖ ^ 2 := by
  have hroot : 0 < Real.sqrt (1 + GKEK.qsTilt γ lam1 ^ 2) := by
    apply Real.sqrt_pos.2
    positivity
  have hnorm : ‖(GKEK.qsNormal γ lam1 e).p‖ =
      (Real.sqrt (1 + GKEK.qsTilt γ lam1 ^ 2))⁻¹ := by
    change ‖(Real.sqrt (1 + GKEK.qsTilt γ lam1 ^ 2))⁻¹ • e‖ = _
    rw [norm_smul, he, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hroot)]
    simp
  rw [hnorm, GKEK.qsDiff]
  have hsqrt : (Real.sqrt (1 + GKEK.qsTilt γ lam1 ^ 2)) ^ 2 =
      1 + GKEK.qsTilt γ lam1 ^ 2 := by
    rw [Real.sq_sqrt]
    positivity
  field_simp
  rw [hsqrt]

private theorem chartConstructionMorseIndexOne_neg {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {lam1 : ℝ} {e : GKEK.Pos d}
    (hA : GKEK.MorseIndexOne A lam1 e) :
    GKEK.MorseIndexOne A lam1 (-e) := by
  refine ⟨hA.1, hA.2.1, ?_, ?_, ?_⟩
  · simpa using hA.2.2.1
  · rw [WithLp.ofLp_neg, Matrix.mulVec_neg, hA.2.2.2.1]
    simp only [neg_smul, smul_neg]
  · intro v hv hv0
    apply hA.2.2.2.2 v ?_ hv0
    simpa only [inner_neg_right, neg_eq_zero] using hv

set_option linter.style.haveILetI false

/-- The chart construction step in the proof of Lemma (lem:ek-morse-global): for every positive
friction and either sign of the unstable eigenvector, construct the transverse isometry and the
current-adapted chart with the prescribed quadratic splitting. -/
theorem lemEkMorseGlobalChartConstruction {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (A : Matrix (Fin d) (Fin d) ℝ) (lam1 : ℝ) (e : GKEK.Pos d)
    (hA : GKEK.MorseIndexOne A lam1 e) :
    ∀ γ > 0, ∀ e' : GKEK.Pos d, (e' = e ∨ e' = -e) →
      ∃ E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d,
      ∃ P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d,
        GKEK.DiffChart γ (GKEK.qsNormal γ lam1 e') E P
          (GKEK.qsDiff γ lam1) ∧
        (let μ := GKEK.qsRate γ lam1
         let a := GKEK.qsDiff γ lam1
         let g : ℝ → ℝ := fun s => μ / (2 * a) * s ^ 2
         let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
           fun y => (1 / 2) * GKEK.hamHessForm A (E y)
         ∀ s y, (1 / 2) * GKEK.hamHessForm A
            (P (WithLp.toLp 2 (s, y))) = -g s + G y) := by
  have hphase : Module.finrank ℝ (GKEK.Phase d) = d + d := by
    calc
      _ = Module.finrank ℝ (GKEK.Pos d × GKEK.Pos d) :=
        (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).finrank_eq
      _ = d + d := by simp [GKEK.Pos, Module.finrank_prod]
  have hdimPositive : 0 < Module.finrank ℝ (GKEK.Phase d) := by
    rw [hd]
    omega
  have hdpos : 0 < d := by
    rw [hphase] at hdimPositive
    omega
  intro γ hγ e' he'
  have hA' : GKEK.MorseIndexOne A lam1 e' := by
    rcases he' with he' | he'
    · simpa [he'] using hA
    · rw [he']
      exact chartConstructionMorseIndexOne_neg hA
  have hids := propEkQuadraticChartIdentities hdpos γ hγ A lam1 e' hA'
  rcases hids with ⟨hμ, haPos, hn, hnp, hμr, hM, hDw, hnw, hformw, horth⟩
  let n : GKEK.Phase d := GKEK.qsNormal γ lam1 e'
  let a : ℝ := GKEK.qsDiff γ lam1
  let w : GKEK.Phase d := a⁻¹ • GKEK.Mγ γ n
  have hdiff : a = γ * ‖n.p‖ ^ 2 := by
    dsimp [a, n]
    exact chartConstructionDiffusion_eq γ lam1 e' hA'.2.2.1
  have hn' : ‖n‖ = 1 := by simpa [n] using hn
  have hnp' : n.p ≠ 0 := by simpa [n] using hnp
  have hnw' : inner ℝ n w = 1 := by
    dsimp [w, a]
    exact hnw
  have horth' (v : GKEK.Phase d) (hv : inner ℝ n v = 0) :
      inner ℝ (chartConstructionHessianAction A w) v = 0 := by
    simpa [chartConstructionHessianAction, w, a, n] using horth v hv
  have hN : 1 ≤ 2 * d - 1 := by omega
  let b₀ := chartConstructionPhaseBasis d
  let b : OrthonormalBasis (Fin ((2 * d - 1) + 1)) ℝ (GKEK.Phase d) :=
    b₀.reindex (Equiv.cast
      (show Fin (2 * d) = Fin ((2 * d - 1) + 1) by congr 1; omega))
  obtain ⟨bE, _hbdet⟩ :=
    GKEK.Internal.Examples.Std.orthonormalFrameCompletion (N := 2 * d - 1) hN b n hn'
  let E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d :=
    ((ℝ ∙ n)ᗮ).subtypeₗᵢ.comp bE.repr.symm.toLinearIsometry
  have hE : ∀ y, inner ℝ n (E y) = 0 := by
    intro y
    have hy : ((bE.repr.symm y : (ℝ ∙ n)ᗮ) : GKEK.Phase d) ∈ (ℝ ∙ n)ᗮ :=
      (bE.repr.symm y).property
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hy
    change inner ℝ n ((bE.repr.symm y : (ℝ ∙ n)ᗮ)) = 0
    exact hy
  let f : GKEK.Chart (2 * d - 1) →ₗ[ℝ] GKEK.Phase d :=
    GKEK.Internal.Assembly.ekFrameMap w E
  have hframe (s : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
      f (WithLp.toLp 2 (s, y)) = s • w + E y := by
    change GKEK.Internal.Assembly.ekFrameMap w E (WithLp.toLp 2 (s, y)) = _
    simp [GKEK.Internal.Assembly.ekFrameMap]
  have hinj : Function.Injective f := by
    intro c c' hc
    change (WithLp.ofLp c).1 • w + E (WithLp.ofLp c).2 =
      (WithLp.ofLp c').1 • w + E (WithLp.ofLp c').2 at hc
    have hs : (WithLp.ofLp c).1 = (WithLp.ofLp c').1 := by
      have hh := congrArg (fun v : GKEK.Phase d => inner ℝ n v) hc
      simpa [inner_add_right, inner_smul_right, hnw', hE] using hh
    have hEeq : E (WithLp.ofLp c).2 = E (WithLp.ofLp c').2 := by
      rw [hs] at hc
      exact add_left_cancel hc
    have hy : (WithLp.ofLp c).2 = (WithLp.ofLp c').2 := E.injective hEeq
    exact (WithLp.ext_iff (p := 2)).2 (Prod.ext hs hy)
  have hchart : Module.finrank ℝ (GKEK.Chart (2 * d - 1)) = (2 * d - 1) + 1 := by
    calc
      _ = Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) :=
        (WithLp.linearEquiv 2 ℝ
          (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)))).finrank_eq
      _ = 1 + (2 * d - 1) := by simp [Module.finrank_prod]
      _ = (2 * d - 1) + 1 := by omega
  have hdim : Module.finrank ℝ (GKEK.Chart (2 * d - 1)) =
      Module.finrank ℝ (GKEK.Phase d) := by rw [hchart, hd]
  haveI instChartConstructionContinuousSMulPhase :
      ContinuousSMul ℝ (GKEK.Phase d) := IsBoundedSMul.continuousSMul
  haveI instChartConstructionContinuousSMulChart :
      ContinuousSMul ℝ (GKEK.Chart (2 * d - 1)) := IsBoundedSMul.continuousSMul
  let eChart : GKEK.Chart (2 * d - 1) ≃ₗ[ℝ] GKEK.Phase d :=
    LinearEquiv.ofBijective f ⟨hinj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
  let P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d := eChart.toContinuousLinearEquiv
  have hP : ∀ s y, P (WithLp.toLp 2 (s, y)) = s • w + E y := by
    intro s y
    change f (WithLp.toLp 2 (s, y)) = _
    exact hframe s y
  have hChart : GKEK.DiffChart γ n E P a :=
    ⟨hn', hnp', hE, hdiff, by
      intro s y
      simpa [w] using hP s y⟩
  refine ⟨E, P, ?_, ?_⟩
  · simpa [n, a] using hChart
  · dsimp
    intro s y
    rw [hP]
    rw [chartConstructionHessianForm_add A hA'.1]
    rw [chartConstructionHessianForm_smul]
    have hcross :
        inner ℝ (chartConstructionHessianAction A (s • w)) (E y) = 0 := by
      rw [chartConstructionHessianAction_smul, inner_smul_left]
      rw [horth' (E y) (hE y)]
      simp
    rw [hcross]
    rw [hformw]
    ring

set_option linter.style.haveILetI true

end GKEK.Internal.Examples.Quadratic

end
