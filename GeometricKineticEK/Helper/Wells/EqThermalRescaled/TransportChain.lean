/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
public import GeometricKineticEK.Foundations.KineticOperator
import TauCeti.Analysis.Calculus.Gradient

/-!
# Transport derivative under thermal rescaling
-/

@[expose] public section

open scoped ContDiff

namespace GKEK.Internal.Wells

private theorem transportDirection {d : ℕ} (f : ℝ × GKEK.Phase d → ℝ)
    (hf : ContDiff ℝ ∞ f) (t : ℝ) (x : GKEK.Phase d) (v : GKEK.Pos d) :
    deriv (fun s : ℝ => f (t + s, GKEK.Phase.mk (x.q + s • v) x.p)) 0 =
      GKEK.dT f (t, x) + inner ℝ v (GKEK.gradQ f (t, x)) := by
  let F : ℝ × GKEK.Pos d → ℝ := fun a => f (a.1, GKEK.Phase.mk a.2 x.p)
  let H : GKEK.Pos d → ℝ := fun q => F (t, q)
  have hF : ContDiff ℝ ∞ F := by
    have hphase : ContDiff ℝ ∞ (fun a : ℝ × GKEK.Pos d =>
        GKEK.Phase.mk a.2 x.p) := by
      change ContDiff ℝ ∞ (fun a : ℝ × GKEK.Pos d => WithLp.toLp 2 (a.2, x.p))
      exact WithLp.contDiff_toLp.comp (by fun_prop)
    change ContDiff ℝ ∞ (f ∘ fun a : ℝ × GKEK.Pos d => (a.1, GKEK.Phase.mk a.2 x.p))
    exact hf.comp (contDiff_fst.prodMk hphase)
  have hFA : DifferentiableAt ℝ F (t, x.q) := (hF.differentiable (by norm_num)) (t, x.q)
  have hline : HasDerivAt (fun s : ℝ => (t + s, x.q + s • v)) (1, v) 0 := by
    have ht : HasDerivAt (fun s : ℝ => t + s) 1 0 := by
      convert (hasDerivAt_const (0 : ℝ) t).add (hasDerivAt_id (0 : ℝ)) using 1
      · funext s
        simp
      · simp
    have hq : HasDerivAt (fun s : ℝ => x.q + s • v) v 0 := by
      convert (hasDerivAt_const (0 : ℝ) x.q).add
        ((hasDerivAt_id (0 : ℝ)).smul_const v) using 1
      · funext s
        simp
      · simp
    exact ht.prodMk hq
  have hfull := hFA.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hFderiv :
      deriv (fun s : ℝ => F (t + s, x.q + s • v)) 0 =
        fderiv ℝ F (t, x.q) (1, v) := by
    change deriv (F ∘ fun s : ℝ => (t + s, x.q + s • v)) 0 = _
    exact hfull.deriv
  have htimeLine : HasDerivAt (fun s : ℝ => (s, x.q)) (1, 0) t := by
    exact (hasDerivAt_id t).prodMk (hasDerivAt_const t x.q)
  have htimeFull := hFA.hasFDerivAt.comp_hasDerivAt t htimeLine
  have hphase : GKEK.Phase.mk x.q x.p = x := by
    apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
    apply Prod.ext <;> simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have htimeFun : (F ∘ fun s : ℝ => (s, x.q)) = fun s => f (s, x) := by
    funext s
    simp [F, hphase]
  have htime : GKEK.dT f (t, x) = fderiv ℝ F (t, x.q) (1, 0) := by
    rw [htimeFun] at htimeFull
    simpa [GKEK.dT] using htimeFull.deriv
  have hH : DifferentiableAt ℝ H x.q := by
    have h := hFA.hasFDerivAt.comp x.q
      (hasFDerivAt_prodMk_right (E := ℝ) (F := GKEK.Pos d) t x.q)
    exact h.differentiableAt
  have hHfderiv :
      fderiv ℝ H x.q = (fderiv ℝ F (t, x.q)).comp (ContinuousLinearMap.inr ℝ ℝ (GKEK.Pos d)) := by
    have h := hFA.hasFDerivAt.comp x.q
      (hasFDerivAt_prodMk_right (E := ℝ) (F := GKEK.Pos d) t x.q)
    change fderiv ℝ (F ∘ Prod.mk t) x.q = _
    exact h.fderiv
  have hqderiv :
      fderiv ℝ F (t, x.q) (0, v) = inner ℝ v (GKEK.gradQ f (t, x)) := by
    have hv := congrArg (fun L : GKEK.Pos d →L[ℝ] ℝ => L v) hHfderiv
    have hgrad : GKEK.gradQ f (t, x) = gradient H x.q := by
      rfl
    calc
      fderiv ℝ F (t, x.q) (0, v) = fderiv ℝ H x.q v := by
        simpa [ContinuousLinearMap.comp_apply] using hv.symm
      _ = inner ℝ (gradient H x.q) v := by
        exact hH.hasGradientAt.fderiv_apply
      _ = inner ℝ v (GKEK.gradQ f (t, x)) := by
        rw [hgrad, real_inner_comm]
  have hsplit :
      fderiv ℝ F (t, x.q) (1, v) =
        fderiv ℝ F (t, x.q) (1, 0) + fderiv ℝ F (t, x.q) (0, v) := by
    rw [show ((1 : ℝ), v) = ((1, 0) + (0, v)) by ext <;> simp]
    exact map_add _ _ _
  calc
    deriv (fun s : ℝ => f (t + s, GKEK.Phase.mk (x.q + s • v) x.p)) 0 =
        fderiv ℝ F (t, x.q) (1, v) := by
      simpa [F] using hFderiv
    _ = GKEK.dT f (t, x) + inner ℝ v (GKEK.gradQ f (t, x)) := by
      rw [hsplit, htime, hqderiv]

private theorem transportDirectionScaled {d : ℕ} (f : ℝ × GKEK.Phase d → ℝ)
    (hf : ContDiff ℝ ∞ f) (t : ℝ) (x : GKEK.Phase d) (v : GKEK.Pos d)
    (a : ℝ) :
    deriv (fun s : ℝ => f (t + a * s,
      GKEK.Phase.mk (x.q + (a * s) • v) x.p)) 0 =
        a * (GKEK.dT f (t, x) + inner ℝ v (GKEK.gradQ f (t, x))) := by
  let g : ℝ → ℝ := fun s => f (t + s, GKEK.Phase.mk (x.q + s • v) x.p)
  have hdir := transportDirection f hf t x v
  have hcurve : ContDiff ℝ ∞ (fun s : ℝ =>
      (t + s, GKEK.Phase.mk (x.q + s • v) x.p)) := by
    have hphase : ContDiff ℝ ∞ (fun s : ℝ =>
        GKEK.Phase.mk (x.q + s • v) x.p) := by
      change ContDiff ℝ ∞ (fun s : ℝ => WithLp.toLp 2 (x.q + s • v, x.p))
      exact WithLp.contDiff_toLp.comp (by fun_prop)
    have htime : ContDiff ℝ ∞ (fun s : ℝ => t + s) := by fun_prop
    exact htime.prodMk hphase
  have hg : DifferentiableAt ℝ g 0 := by
    exact ((hf.comp hcurve).differentiable (by norm_num)) 0
  have hbase : HasDerivAt g
      (GKEK.dT f (t, x) + inner ℝ v (GKEK.gradQ f (t, x))) 0 := by
    rw [← hdir]
    exact hg.hasDerivAt
  have hscale : HasDerivAt (fun s : ℝ => a * s) a 0 := by
    convert (hasDerivAt_id (0 : ℝ)).const_mul a using 1
    · funext s
      simp [id_eq]
    · simp
  have hcomp := hbase.comp_of_eq 0 hscale (by ring)
  calc
    deriv (fun s : ℝ => f (t + a * s,
        GKEK.Phase.mk (x.q + (a * s) • v) x.p)) 0 =
        deriv (g ∘ fun s : ℝ => a * s) 0 := by
      congr 1
    _ = (GKEK.dT f (t, x) + inner ℝ v (GKEK.gradQ f (t, x))) * a := hcomp.deriv
    _ = a * (GKEK.dT f (t, x) + inner ℝ v (GKEK.gradQ f (t, x))) := by ring

private theorem thermalRescaled_inverseTransportCurve {d : ℕ}
    (x₀ : GKEK.Phase d) (σ ε : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hε : 0 < ε) (hε_le : ε ≤ 1) (z : ℝ × GKEK.Phase d) (s : ℝ) :
    let Φ := GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le
    Φ.symm (ε * (z.1 + s), GKEK.Phase.mk
      ((Φ z).2.q + (ε * s) • (σ • (Φ z).2.p)) (Φ z).2.p) =
        (z.1 + s, GKEK.Phase.mk (z.2.q + s • z.2.p) z.2.p) := by
  dsimp
  let Φ := GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le
  apply Prod.ext
  · simp [GKEK.Internal.Wells.thermalRescaling, hε.ne']
  · apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
    apply Prod.ext
    · ext i
      simp only [GKEK.Internal.Wells.thermalRescaling, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p, inv_pow, WithLp.equiv_apply,
        WithLp.ofLp_fst, WithLp.ofLp_snd]
      rcases hσ with hσ | hσ <;> subst σ <;>
        simp [hε.ne'] <;> field_simp <;> ring
    · ext i
      simp [GKEK.Internal.Wells.thermalRescaling, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p, inv_pow, WithLp.equiv_apply,
        WithLp.ofLp_fst, WithLp.ofLp_snd, hε.ne']

/-- A step in the proof of equation (eq:thermal-rescaled); the time and position transport
derivative transforms under the affine thermal map as in the transport term of the rescaled
equation. -/
theorem thermal_rescaled_test_transport {d : ℕ}
    (x₀ : GKEK.Phase d) (σ ε : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hε : 0 < ε) (hε_le : ε ≤ 1)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (z : ℝ × GKEK.Phase d) :
    let Φ := GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le
    let ψ : ℝ × GKEK.Phase d → ℝ := fun y => φ (Φ.symm y)
    ε * (GKEK.dT ψ (Φ z) + σ * inner ℝ (Φ z).2.p (GKEK.gradQ ψ (Φ z))) =
      GKEK.kineticTransport φ z := by
  dsimp
  let Φ := GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le
  let ψ : ℝ × GKEK.Phase d → ℝ := fun y => φ (Φ.symm y)
  have hΦsymm : ContDiff ℝ ∞ Φ.symm := by
    dsimp [Φ, GKEK.Internal.Wells.thermalRescaling]
    let qfun : ℝ × GKEK.Phase d → GKEK.Pos d := fun y =>
      (ε⁻¹) ^ 2 • (σ⁻¹ • (y.2.q - x₀.q) - (ε * (y.1 / ε)) • x₀.p)
    let pfun : ℝ × GKEK.Phase d → GKEK.Pos d := fun y => ε⁻¹ • (y.2.p - x₀.p)
    have htime : ContDiff ℝ ∞ (fun y : ℝ × GKEK.Phase d => y.1 / ε) := by fun_prop
    let R : ℝ × (GKEK.Pos d × GKEK.Pos d) → GKEK.Pos d × GKEK.Pos d := fun w =>
      ((ε⁻¹) ^ 2 • (σ⁻¹ • (w.2.1 - x₀.q) - (ε * (w.1 / ε)) • x₀.p),
       ε⁻¹ • (w.2.2 - x₀.p))
    have hR : ContDiff ℝ ∞ R := by fun_prop
    have hcoords : ContDiff ℝ ∞ (fun y : ℝ × GKEK.Phase d =>
        (y.1, WithLp.ofLp y.2)) := by
      have hp : ContDiff ℝ ∞ (fun y : ℝ × GKEK.Phase d => WithLp.ofLp y.2) :=
        WithLp.contDiff_ofLp.comp contDiff_snd
      exact contDiff_fst.prodMk hp
    have hqp : ContDiff ℝ ∞ (fun y : ℝ × GKEK.Phase d => (qfun y, pfun y)) := by
      change ContDiff ℝ ∞ (R ∘ fun y : ℝ × GKEK.Phase d => (y.1, WithLp.ofLp y.2))
      exact hR.comp hcoords
    have hphase : ContDiff ℝ ∞ (fun y : ℝ × GKEK.Phase d =>
        GKEK.Phase.mk (qfun y) (pfun y)) := by
      change ContDiff ℝ ∞ (fun y : ℝ × GKEK.Phase d => WithLp.toLp 2 (qfun y, pfun y))
      exact WithLp.contDiff_toLp.comp hqp
    change ContDiff ℝ ∞ (fun y : ℝ × GKEK.Phase d =>
      (y.1 / ε, GKEK.Phase.mk (qfun y) (pfun y)))
    exact htime.prodMk hphase
  have hψ : ContDiff ℝ ∞ ψ := by
    exact hφ.comp hΦsymm
  let P : ℝ → ℝ := fun s => ψ ((Φ z).1 + ε * s,
    GKEK.Phase.mk ((Φ z).2.q + (ε * s) • (σ • (Φ z).2.p)) (Φ z).2.p)
  let T : ℝ → ℝ := fun s => φ (z.1 + s,
    GKEK.Phase.mk (z.2.q + s • z.2.p) z.2.p)
  have hphysical := transportDirectionScaled ψ hψ (Φ z).1 (Φ z).2
    (σ • (Φ z).2.p) ε
  have hphysical' : deriv P 0 =
      ε * (GKEK.dT ψ (Φ z) + σ * inner ℝ (Φ z).2.p (GKEK.gradQ ψ (Φ z))) := by
    simpa [P, inner_smul_left, smul_eq_mul] using hphysical
  have hthermal := transportDirectionScaled φ hφ z.1 z.2 z.2.p 1
  have hthermal' : deriv T 0 = GKEK.kineticTransport φ z := by
    simpa [T, GKEK.kineticTransport] using hthermal
  have htime : (Φ z).1 = ε * z.1 := rfl
  have hcurves : P = T := by
    funext s
    change φ (Φ.symm ((Φ z).1 + ε * s,
      GKEK.Phase.mk ((Φ z).2.q + (ε * s) • (σ • (Φ z).2.p)) (Φ z).2.p)) = _
    rw [htime, show ε * z.1 + ε * s = ε * (z.1 + s) by ring]
    exact congrArg φ (thermalRescaled_inverseTransportCurve
      x₀ σ ε hσ hε hε_le z s)
  calc
    ε * (GKEK.dT ψ (Φ z) + σ * inner ℝ (Φ z).2.p (GKEK.gradQ ψ (Φ z))) =
        deriv P 0 := hphysical'.symm
    _ = deriv T 0 := by rw [hcurves]
    _ = GKEK.kineticTransport φ z := hthermal'

end GKEK.Internal.Wells

end
