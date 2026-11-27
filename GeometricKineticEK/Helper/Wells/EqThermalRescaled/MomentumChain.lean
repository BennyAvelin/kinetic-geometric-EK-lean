/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
public import GeometricKineticEK.Frozen.Defs.adjOp
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Momentum derivatives under thermal rescaling
-/

@[expose] public section

open scoped ContDiff Laplacian

namespace GKEK.Internal.Wells

private theorem thermalRescaled_gradient_affineMomentum {d : ℕ}
    (f : GKEK.Pos d → ℝ) (hf : ContDiff ℝ ∞ f) (c : ℝ)
    (a x : GKEK.Pos d) :
    gradient (fun y => f (c • (y - a))) x =
      c • gradient f (c • (x - a)) := by
  have hinner : DifferentiableAt ℝ (fun y : GKEK.Pos d => c • (y - a)) x := by
    fun_prop
  have houter : DifferentiableAt ℝ f (c • (x - a)) :=
    (hf.differentiable (by norm_num)).differentiableAt
  have hinner_deriv :
      fderiv ℝ (fun y : GKEK.Pos d => c • (y - a)) x =
        c • ContinuousLinearMap.id ℝ (GKEK.Pos d) := by
    have hfun : (fun y : GKEK.Pos d => c • (y - a)) =
        c • (fun y => y - a) := by
      rfl
    rw [hfun, fderiv_const_smul (by fun_prop) c]
    simp [fderiv_sub_const]
  have hcomp :
      fderiv ℝ (fun y : GKEK.Pos d => f (c • (y - a))) x =
        c • fderiv ℝ f (c • (x - a)) := by
    have hfun : (fun y : GKEK.Pos d => f (c • (y - a))) =
        f ∘ (fun y => c • (y - a)) := by
      rfl
    rw [hfun, fderiv_comp (f := fun y => c • (y - a)) (g := f)
      x houter hinner, hinner_deriv]
    ext v
    simp [smul_eq_mul]
  change (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm
      (fderiv ℝ (fun y : GKEK.Pos d => f (c • (y - a))) x) =
    c • (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm
      (fderiv ℝ f (c • (x - a)))
  rw [hcomp]
  simp

private theorem thermalRescaled_laplacian_affineMomentum {d : ℕ}
    (f : GKEK.Pos d → ℝ) (c : ℝ) (a x : GKEK.Pos d) :
    Δ (fun y => f (c • (y - a))) x =
      c ^ 2 * Δ f (c • (x - a)) := by
  have hshift := congrFun
    (TauCeti.laplacian_comp_add_right (fun y : GKEK.Pos d => f (c • y)) (-a)) x
  have hscale := congrFun (TauCeti.laplacian_comp_smul_right c f) (x - a)
  have hscale' : Δ (fun y : GKEK.Pos d => f (c • y)) (x + -a) =
      c ^ 2 • Δ f (c • (x + -a)) := by
    simpa [sub_eq_add_neg] using hscale
  change Δ (fun y => f (c • (y - a))) x = _
  rw [show (fun y : GKEK.Pos d => f (c • (y - a))) =
      fun y => f (c • (y + -a)) by
        funext y
        rw [sub_eq_add_neg], hshift, hscale']
  simp [sub_eq_add_neg, smul_eq_mul]

private theorem thermalRescaled_symm_momentum_slice {d : ℕ}
    (x₀ x : GKEK.Phase d) (σ ε : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) (hε_le : ε ≤ 1)
    (τ : ℝ) (p : GKEK.Pos d) :
    (GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le).symm
      (((GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le) (τ, x)).1,
       GKEK.Phase.mk
         ((GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le (τ, x)).2.q) p) =
      (τ, GKEK.Phase.mk x.q (ε⁻¹ • (p - x₀.p))) := by
  apply Prod.ext
  · simp [GKEK.Internal.Wells.thermalRescaling, hε.ne']
  · apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
    apply Prod.ext
    · ext i
      simp only [GKEK.Internal.Wells.thermalRescaling, GKEK.Phase.mk,
        GKEK.Phase.q, inv_pow, WithLp.equiv_apply, WithLp.ofLp_fst]
      rcases hσ with hσ | hσ <;> subst σ <;>
        simp [hε.ne'] <;> field_simp <;> ring
    · ext i
      simp [GKEK.Internal.Wells.thermalRescaling, GKEK.Phase.mk,
        GKEK.Phase.p, hε.ne']

/-- A step in the proof of equation (eq:thermal-rescaled); the inverse thermal pullback scales the
momentum gradient by `ε⁻¹` and the momentum Laplacian by `ε⁻²`. -/
theorem thermal_rescaled_test_momentum {d : ℕ}
    (x₀ : GKEK.Phase d) (σ ε : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hε : 0 < ε) (hε_le : ε ≤ 1)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (z : ℝ × GKEK.Phase d) :
    let Φ := GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le
    let ψ : ℝ × GKEK.Phase d → ℝ := fun y => φ (Φ.symm y)
    GKEK.gradP ψ (Φ z) = ε⁻¹ • GKEK.gradP φ z ∧
      GKEK.lapP ψ (Φ z) = (ε⁻¹) ^ 2 * GKEK.lapP φ z := by
  dsimp
  let Φ := GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le
  let ψ : ℝ × GKEK.Phase d → ℝ := fun y => φ (Φ.symm y)
  let f : GKEK.Pos d → ℝ := fun p => φ (z.1, GKEK.Phase.mk z.2.q p)
  have hslice : ∀ p : GKEK.Pos d,
      ψ ((Φ z).1, GKEK.Phase.mk (Φ z).2.q p) =
        f (ε⁻¹ • (p - x₀.p)) := by
    intro p
    dsimp [ψ, f]
    rw [thermalRescaled_symm_momentum_slice x₀ z.2 σ ε hσ hε hε_le z.1 p]
  have hpoint : ε⁻¹ • ((Φ z).2.p - x₀.p) = z.2.p := by
    simp [Φ, GKEK.Internal.Wells.thermalRescaling, GKEK.Phase.p,
      GKEK.Phase.mk, hε.ne']
  have hf : ContDiff ℝ ∞ f := by
    have hpair : ContDiff ℝ ∞ (fun p : GKEK.Pos d => (z.2.q, p)) := by
      fun_prop
    have hphase : ContDiff ℝ ∞ (fun p : GKEK.Pos d =>
        GKEK.Phase.mk z.2.q p) := by
      change ContDiff ℝ ∞ (fun p : GKEK.Pos d => WithLp.toLp 2 (z.2.q, p))
      exact WithLp.contDiff_toLp.comp hpair
    exact hφ.comp (contDiff_const.prodMk hphase)
  constructor
  · change gradient (fun p => ψ ((Φ z).1, GKEK.Phase.mk (Φ z).2.q p))
      (Φ z).2.p = ε⁻¹ • gradient f z.2.p
    rw [show (fun p => ψ ((Φ z).1, GKEK.Phase.mk (Φ z).2.q p)) =
        fun p => f (ε⁻¹ • (p - x₀.p)) by
          funext p
          exact hslice p]
    rw [thermalRescaled_gradient_affineMomentum f hf ε⁻¹ x₀.p (Φ z).2.p, hpoint]
  · change Δ (fun p => ψ ((Φ z).1, GKEK.Phase.mk (Φ z).2.q p))
      (Φ z).2.p = (ε⁻¹) ^ 2 * Δ f z.2.p
    rw [show (fun p => ψ ((Φ z).1, GKEK.Phase.mk (Φ z).2.q p)) =
        fun p => f (ε⁻¹ • (p - x₀.p)) by
          funext p
          exact hslice p]
    rw [thermalRescaled_laplacian_affineMomentum f ε⁻¹ x₀.p (Φ z).2.p, hpoint]

end GKEK.Internal.Wells

end
