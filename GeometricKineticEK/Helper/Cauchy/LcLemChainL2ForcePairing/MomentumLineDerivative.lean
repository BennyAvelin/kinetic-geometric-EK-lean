/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseFDeriv

/-!
# Momentum line derivative for the weighted chain rule
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace GKEK.Internal.Cauchy

private theorem lionsForcePairingPhasePLineCoord {d : ℕ}
    (i : Fin d) (x : Phase d) (s : ℝ) :
    Phase.mk x.q (x.p + s • EuclideanSpace.single i 1) =
      x + s • Phase.mk 0 (EuclideanSpace.single i 1) := by
  apply WithLp.ofLp_injective
  apply Prod.ext <;>
    simp [Phase.mk, Phase.q, Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul]

private theorem lionsForcePairingSmoothGradPComponent {d : ℕ}
    (f : ℝ × Phase d → ℝ) (t : ℝ) (g : Phase d → ℝ)
    (hfg : ∀ x, f (t, x) = g x) (hg : ContDiff ℝ 1 g)
    (x : Phase d) (i : Fin d) :
    GKEK.gradP f (t,x) i =
      fderiv ℝ g x (Phase.mk 0 (EuclideanSpace.single i 1)) := by
  have hsplit := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
    g hg x 0 (EuclideanSpace.single i 1)
  have hsplit' : fderiv ℝ g x (Phase.mk 0 (EuclideanSpace.single i 1)) =
      inner ℝ (EuclideanSpace.single i 1) (GKEK.gradP f (t,x)) := by
    have hgradEq : GKEK.gradP (fun z : ℝ × Phase d => g z.2) (0,x) =
        GKEK.gradP f (t,x) := by
      unfold GKEK.gradP
      congr 1
      funext p
      simpa using (hfg (Phase.mk x.q p)).symm
    rw [← hgradEq]
    simpa using hsplit
  calc
    GKEK.gradP f (t,x) i =
        inner ℝ (EuclideanSpace.single i 1) (GKEK.gradP f (t,x)) := by
          rw [EuclideanSpace.inner_single_left]
          simp
    _ = fderiv ℝ g x (Phase.mk 0 (EuclideanSpace.single i 1)) := hsplit'.symm

private theorem lionsForcePairingGibbsDensityPLine {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (i : Fin d) (x : Phase d) :
    HasDerivAt (fun s : ℝ => GKEK.gibbsDensity U ε
      (x + s • Phase.mk 0 (EuclideanSpace.single i 1)))
      (GKEK.gibbsDensity U ε x * (-1 / ε) * x.p i) 0 := by
  let e : Pos d := EuclideanSpace.single i 1
  have hpPath : HasDerivAt (fun s : ℝ => x.p + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.p
  have hkin : HasDerivAt (fun s : ℝ => ‖x.p + s • e‖ ^ 2 / 2)
      (inner ℝ x.p e) 0 := by
    have h := hpPath.norm_sq.div_const (2 : ℝ)
    simpa [e, EuclideanSpace.inner_single_right] using h
  have hcoord := lionsForcePairingPhasePLineCoord i x
  have hhamPath : (fun s : ℝ => GKEK.ham U (x + s • Phase.mk 0 e)) =
      fun s => U x.q + ‖x.p + s • e‖ ^ 2 / 2 := by
    funext s
    rw [← hcoord s]
    simp [GKEK.ham, Phase.mk, Phase.q, Phase.p, e]
  have hham : HasDerivAt (fun s : ℝ => GKEK.ham U
      (x + s • Phase.mk 0 e)) (inner ℝ x.p e) 0 := by
    exact (hkin.const_add (U x.q)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => congrFun hhamPath s)
  have hneg : HasDerivAt (fun r : ℝ => -r / ε) (-1 / ε)
      (GKEK.ham U x) := by
    simpa using (hasDerivAt_id (GKEK.ham U x)).neg.div_const ε
  have hexp : HasDerivAt (fun r : ℝ => Real.exp (-r / ε))
      (GKEK.gibbsDensity U ε x * (-1 / ε)) (GKEK.ham U x) := by
    have h := (Real.hasDerivAt_exp (-GKEK.ham U x / ε)).comp
      (GKEK.ham U x) hneg
    simpa [GKEK.gibbsDensity, Function.comp_def, mul_comm] using h
  have hexp0 : HasDerivAt (fun r : ℝ => Real.exp (-r / ε))
      (GKEK.gibbsDensity U ε x * (-1 / ε))
      (GKEK.ham U (x + (0 : ℝ) • Phase.mk 0 e)) := by
    simpa using hexp
  have h := hexp0.comp 0 hham
  have h' : HasDerivAt (fun s : ℝ => GKEK.gibbsDensity U ε
      (x + s • Phase.mk 0 e))
      (GKEK.gibbsDensity U ε x * (-1 / ε) * inner ℝ x.p e) 0 := by
    simpa [GKEK.gibbsDensity, Function.comp_def] using h
  have hinner : inner ℝ x.p e = x.p i := by
    simp [e, EuclideanSpace.inner_single_right]
  rw [hinner] at h'
  exact h'

set_option linter.style.haveILetI false in
private theorem lionsForcePairingSmoothProductDerivative {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ)
    (χ : Phase d → ℝ) (hχ : ContDiff ℝ 1 χ)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (v : Phase d → ℝ) (hv : ContDiff ℝ 1 v)
    (x : Phase d) (i : Fin d) :
    HasDerivAt
      (fun s : ℝ => χ (x + s • Phase.mk 0 (EuclideanSpace.single i 1)) *
        deriv β (v (x + s • Phase.mk 0 (EuclideanSpace.single i 1))) *
        GKEK.gibbsDensity U ε (x + s • Phase.mk 0 (EuclideanSpace.single i 1)))
      ((χ x * GKEK.gibbsDensity U ε x * deriv (deriv β) (v x)) *
          GKEK.gradP (fun z : ℝ × Phase d => v z.2) (0,x) i +
        (deriv β (v x) * GKEK.gibbsDensity U ε x) *
          GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0,x) i -
        (ε⁻¹ * χ x * deriv β (v x) * GKEK.gibbsDensity U ε x) * x.p i) 0 := by
  let dir : Phase d := Phase.mk 0 (EuclideanSpace.single i 1)
  letI instCauchyLionsForcePairingBoundedPhaseSmul :
      IsBoundedSMul ℝ (Phase d) :=
    IsBoundedSMul.of_norm_smul_le NormedSpace.norm_smul_le
  letI instCauchyLionsForcePairingContinuousPhaseSmul :
      ContinuousSMul ℝ (Phase d) := IsBoundedSMul.continuousSMul
  have hpath : HasDerivAt (fun s : ℝ => x + s • dir) dir 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dir).const_add x
  have hχpath : HasDerivAt (fun s : ℝ => χ (x + s • dir))
      (GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0,x) i) 0 := by
    have h := (hχ.differentiable (by norm_num)).differentiableAt.hasFDerivAt
      |>.comp_hasDerivAt 0 hpath
    have hc := lionsForcePairingSmoothGradPComponent
      (fun z : ℝ × Phase d => χ z.2) 0 χ (by intro y; rfl) hχ x i
    have h' : HasDerivAt (fun s : ℝ => χ (x + s • dir))
        (fderiv ℝ χ x dir) 0 := by
      simpa [Function.comp_def] using h
    simpa [dir] using h'.congr_deriv hc.symm
  have hvpath : HasDerivAt (fun s : ℝ => v (x + s • dir))
      (GKEK.gradP (fun z : ℝ × Phase d => v z.2) (0,x) i) 0 := by
    have h := (hv.differentiable (by norm_num)).differentiableAt.hasFDerivAt
      |>.comp_hasDerivAt 0 hpath
    have hc := lionsForcePairingSmoothGradPComponent
      (fun z : ℝ × Phase d => v z.2) 0 v (by intro y; rfl) hv x i
    have h' : HasDerivAt (fun s : ℝ => v (x + s • dir))
        (fderiv ℝ v x dir) 0 := by
      simpa [Function.comp_def] using h
    simpa [dir] using h'.congr_deriv hc.symm
  have hβpath : HasDerivAt (fun s : ℝ => deriv β (v (x + s • dir)))
      (deriv (deriv β) (v x) *
        GKEK.gradP (fun z : ℝ × Phase d => v z.2) (0,x) i) 0 := by
    have houter : HasDerivAt (deriv β) (deriv (deriv β) (v x)) (v x) :=
      (hβ.differentiable_deriv_two (v x)).hasDerivAt
    have houter0 : HasDerivAt (deriv β) (deriv (deriv β) (v x))
        (v (x + (0 : ℝ) • dir)) := by simpa using houter
    exact houter0.comp 0 hvpath
  have hρpath := lionsForcePairingGibbsDensityPLine U ε i x
  let D : ℝ := (GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0,x) i *
      deriv β (v x) + χ x * (deriv (deriv β) (v x) *
        GKEK.gradP (fun z : ℝ × Phase d => v z.2) (0,x) i)) *
      GKEK.gibbsDensity U ε x +
      (χ x * deriv β (v x)) *
        (GKEK.gibbsDensity U ε x * (-1 / ε) * x.p i)
  have hprod := (hχpath.mul hβpath).mul hρpath
  have hprodD : HasDerivAt
      (((fun s : ℝ => χ (x + s • dir)) *
        (fun s => deriv β (v (x + s • dir)))) *
        (fun s => GKEK.gibbsDensity U ε (x + s • dir))) D 0 := by
    simpa [D, dir] using hprod
  have hderiv : D =
      (χ x * GKEK.gibbsDensity U ε x * deriv (deriv β) (v x)) *
          GKEK.gradP (fun z : ℝ × Phase d => v z.2) (0,x) i +
        (deriv β (v x) * GKEK.gibbsDensity U ε x) *
          GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0,x) i -
        (ε⁻¹ * χ x * deriv β (v x) * GKEK.gibbsDensity U ε x) * x.p i := by
    dsimp [D]
    ring
  exact hprodD.congr_deriv hderiv

/-- The L² force pairing step in the proof of the initial-value chain rule for the L² weak class.
This is the momentum-line product rule used in the proof of the L² force-pairing lemma. -/
theorem lionsForcePairingMomentumLineDerivative {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (_hε : 0 < ε)
    (χ : Phase d → ℝ) (hχ : ContDiff ℝ 1 χ)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (v : Phase d → ℝ) (hv : ContDiff ℝ 1 v)
    (x : Phase d) (i : Fin d) :
    HasDerivAt (fun s : ℝ => χ (x + s • Phase.mk 0 (EuclideanSpace.single i 1)) *
        deriv β (v (x + s • Phase.mk 0 (EuclideanSpace.single i 1))) *
        GKEK.gibbsDensity U ε (x + s • Phase.mk 0 (EuclideanSpace.single i 1)))
      ((χ x * GKEK.gibbsDensity U ε x * deriv (deriv β) (v x)) *
          GKEK.gradP (fun z : ℝ × Phase d => v z.2) (0, x) i +
        (deriv β (v x) * GKEK.gibbsDensity U ε x) *
          GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0, x) i -
        (ε⁻¹ * χ x * deriv β (v x) * GKEK.gibbsDensity U ε x) * x.p i) 0 := by
  exact lionsForcePairingSmoothProductDerivative U ε χ hχ β hβ v hv x i

end GKEK.Internal.Cauchy

end
