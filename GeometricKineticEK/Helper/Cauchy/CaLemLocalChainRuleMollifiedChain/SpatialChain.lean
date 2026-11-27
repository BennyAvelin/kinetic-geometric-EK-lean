/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseFDeriv
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseHessian

import TauCeti.Analysis.Calculus.Gradient

/-! # Spatial chain rules for mollified Cauchy functions -/

@[expose] public section

open scoped ContDiff Laplacian

namespace GKEK.Internal.Cauchy

private theorem localChainMollifiedGradQComp {d : ℕ} (g : Phase d → ℝ)
    (hg : ContDiff ℝ 2 g) (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (x : Phase d) :
    GKEK.gradQ (fun y => β (g y.2)) (0, x) =
      deriv β (g x) • GKEK.gradQ (fun y => g y.2) (0, x) := by
  let qf : Pos d → ℝ := fun q => g (Phase.mk q x.p)
  have hqf : ContDiff ℝ 2 qf := by
    dsimp [qf]
    exact hg.comp (by
      change ContDiff ℝ 2 (WithLp.toLp 2 ∘ fun q : Pos d => (q, x.p))
      exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const))
  have hqDiff : DifferentiableAt ℝ qf x.q :=
    (hqf.contDiffAt (x := x.q)).differentiableAt (by simp)
  have hβDiff : DifferentiableAt ℝ β (qf x.q) :=
    hβ.differentiable (by norm_num) (qf x.q)
  have hcomp := hβDiff.hasDerivAt.comp_hasGradientAt hqDiff.hasGradientAt
  have hphase : Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp 2 x
  have hvalue : qf x.q = g x := by
    simpa [qf] using congrArg g hphase
  change gradient (β ∘ qf) x.q = deriv β (g x) • gradient qf x.q
  rw [hvalue] at hcomp
  exact hcomp.gradient

private theorem localChainMollifiedGradPComp {d : ℕ} (g : Phase d → ℝ)
    (hg : ContDiff ℝ 2 g) (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (x : Phase d) :
    GKEK.gradP (fun y => β (g y.2)) (0, x) =
      deriv β (g x) • GKEK.gradP (fun y => g y.2) (0, x) := by
  let pf : Pos d → ℝ := fun p => g (Phase.mk x.q p)
  have hpf : ContDiff ℝ 2 pf := by
    dsimp [pf]
    exact hg.comp (by
      change ContDiff ℝ 2 (WithLp.toLp 2 ∘ fun p : Pos d => (x.q, p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id))
  have hpDiff : DifferentiableAt ℝ pf x.p :=
    (hpf.contDiffAt (x := x.p)).differentiableAt (by simp)
  have hβDiff : DifferentiableAt ℝ β (pf x.p) :=
    hβ.differentiable (by norm_num) (pf x.p)
  have hcomp := hβDiff.hasDerivAt.comp_hasGradientAt hpDiff.hasGradientAt
  have hphase : Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp 2 x
  have hvalue : pf x.p = g x := by
    simpa [pf] using congrArg g hphase
  change gradient (β ∘ pf) x.p = deriv β (g x) • gradient pf x.p
  rw [hvalue] at hcomp
  exact hcomp.gradient

private def localChainAffineLine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x e : E) : ℝ → E := fun t => t • e + x

private theorem localChainAffineLineHasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x e : E) (t : ℝ) :
    HasDerivAt (localChainAffineLine x e) e t := by
  change HasDerivAt (fun s : ℝ => s • e + x) e t
  simpa only [localChainAffineLine, id_def, one_smul] using
    ((hasDerivAt_id t).smul_const e).add_const x

private theorem localChainAffineLineIteratedDerivTwo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (x e : E) (t : ℝ) :
    iteratedDeriv 2 (localChainAffineLine x e) t = 0 := by
  have hderiv : deriv (localChainAffineLine x e) = fun _ => e := by
    funext s
    exact (localChainAffineLineHasDerivAt x e s).deriv
  simp [iteratedDeriv_succ, hderiv]

private theorem localChainAffineLineIteratedDerivEqHessian
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (x e : E) :
    iteratedDeriv 2 (fun t => f (localChainAffineLine x e t)) 0 =
      iteratedFDeriv ℝ 2 f x ![e, e] := by
  let c := localChainAffineLine x e
  have hc0 : c 0 = x := by simp [c, localChainAffineLine]
  have hcDer : HasDerivAt c e 0 := by
    simpa [c] using localChainAffineLineHasDerivAt x e 0
  have hc2 : ContDiff ℝ 2 c := by
    change ContDiff ℝ 2 (fun t : ℝ => t • e + x)
    fun_prop
  have hfAt : ContDiffAt ℝ 2 f (c 0) := by
    simpa [hc0] using hf.contDiffAt (x := x)
  have h := iteratedDeriv_vcomp_two (hg := hfAt)
    (hf := hc2.contDiffAt (x := 0))
  rw [hc0, hcDer.deriv, localChainAffineLineIteratedDerivTwo x e 0] at h
  have hvec : (fun _ : Fin 2 => e) = ![e, e] := by
    funext i
    fin_cases i <;> rfl
  rw [hvec] at h
  simpa [c, Function.comp_def] using h

private theorem localChainAffineLineCompSecond
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (x e : E) :
    iteratedFDeriv ℝ 2 (β ∘ f) x ![e, e] =
      deriv (deriv β) (f x) * (fderiv ℝ f x e) ^ 2 +
        deriv β (f x) * iteratedFDeriv ℝ 2 f x ![e, e] := by
  let c := localChainAffineLine x e
  let u : ℝ → ℝ := f ∘ c
  have hc : ContDiff ℝ 2 c := by
    change ContDiff ℝ 2 (fun t : ℝ => t • e + x)
    fun_prop
  have hu : ContDiff ℝ 2 u := hf.comp hc
  have hc0 : c 0 = x := by simp [c, localChainAffineLine]
  have hcDer := localChainAffineLineHasDerivAt x e 0
  have huDer : HasDerivAt u (fderiv ℝ f x e) 0 := by
    have hfAt : DifferentiableAt ℝ f x :=
      (hf.contDiffAt (x := x)).differentiableAt (by simp)
    have hcDer' : HasDerivAt c e 0 := by simpa [c] using hcDer
    have h := HasFDerivAt.comp_hasDerivAt_of_eq
      (f := c) (x := 0) (y := x) hfAt.hasFDerivAt hcDer' hc0.symm
    simpa [u, Function.comp_def, hc0] using h
  have huSecond : iteratedDeriv 2 u 0 = iteratedFDeriv ℝ 2 f x ![e, e] := by
    simpa [u, c, Function.comp_def] using
      localChainAffineLineIteratedDerivEqHessian f hf x e
  have hβu := iteratedDeriv_scomp_two
    (hg := hβ.contDiffAt (x := u 0)) (hf := hu.contDiffAt (x := 0))
  rw [huDer.deriv, huSecond] at hβu
  have hscalar : iteratedDeriv 2 (fun t => β (f (localChainAffineLine x e t))) 0 =
      deriv (deriv β) (f x) * (fderiv ℝ f x e) ^ 2 +
        deriv β (f x) * iteratedFDeriv ℝ 2 f x ![e, e] := by
    simpa [u, c, Function.comp_def, iteratedDeriv_succ, hc0, pow_two,
      mul_comm, mul_left_comm, mul_assoc] using hβu
  have hcomp : ContDiff ℝ 2 (β ∘ f) := (hβ.comp hf).of_le (by norm_num)
  have hcompLine := localChainAffineLineIteratedDerivEqHessian (β ∘ f) hcomp x e
  have hcompLine' : iteratedDeriv 2 (fun t => β (f (localChainAffineLine x e t))) 0 =
      iteratedFDeriv ℝ 2 (β ∘ f) x ![e, e] := by
    simpa [Function.comp_def] using hcompLine
  rw [hcompLine'] at hscalar
  exact hscalar

private theorem localChainMollifiedLaplacianComp {d : ℕ} (g : Phase d → ℝ)
    (hg : ContDiff ℝ 2 g) (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (x : Phase d) :
    GKEK.lapP (fun y => β (g y.2)) (0, x) =
      deriv β (g x) * GKEK.lapP (fun y => g y.2) (0, x) +
        deriv (deriv β) (g x) * ‖GKEK.gradP (fun y => g y.2) (0, x)‖ ^ 2 := by
  have htraceG := GKEK.Internal.Cauchy.lapP_eq_sum_iteratedFDeriv g hg x
  have htraceB := GKEK.Internal.Cauchy.lapP_eq_sum_iteratedFDeriv (β ∘ g)
    (hβ.comp hg) x
  have htraceG' : GKEK.lapP (fun y => g y.2) (0, x) =
      ∑ i : Fin d, iteratedFDeriv ℝ 2 g x
        ![Phase.mk 0 (EuclideanSpace.single i 1), Phase.mk 0 (EuclideanSpace.single i 1)] := by
    simpa [GKEK.lapP] using htraceG
  have htraceB' : GKEK.lapP (fun y => β (g y.2)) (0, x) =
      ∑ i : Fin d, iteratedFDeriv ℝ 2 (β ∘ g) x
        ![Phase.mk 0 (EuclideanSpace.single i 1), Phase.mk 0 (EuclideanSpace.single i 1)] := by
    simpa [GKEK.lapP, Function.comp_def] using htraceB
  have hdiag (i : Fin d) :
      iteratedFDeriv ℝ 2 (β ∘ g) x
          ![Phase.mk 0 (EuclideanSpace.single i 1), Phase.mk 0 (EuclideanSpace.single i 1)] =
        deriv (deriv β) (g x) *
            (fderiv ℝ g x (Phase.mk 0 (EuclideanSpace.single i 1))) ^ 2 +
          deriv β (g x) * iteratedFDeriv ℝ 2 g x
            ![Phase.mk 0 (EuclideanSpace.single i 1), Phase.mk 0 (EuclideanSpace.single i 1)] := by
    exact localChainAffineLineCompSecond g hg β hβ x
      (Phase.mk 0 (EuclideanSpace.single i 1))
  have hcoordSum :
      ∑ i : Fin d, (fderiv ℝ g x (Phase.mk 0 (EuclideanSpace.single i 1))) ^ 2 =
        ‖GKEK.gradP (fun y => g y.2) (0, x)‖ ^ 2 := by
    calc
      _ = ∑ i : Fin d,
          (inner ℝ (EuclideanSpace.single i 1)
            (GKEK.gradP (fun y => g y.2) (0, x))) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        have h := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
          g (hg.of_le (by norm_num)) x 0 (EuclideanSpace.single i 1)
        have h' : fderiv ℝ g x (Phase.mk 0 (EuclideanSpace.single i 1)) =
            inner ℝ (EuclideanSpace.single i 1)
              (GKEK.gradP (fun y => g y.2) (0, x)) := by
          simpa using h
        rw [h']
      _ = ‖GKEK.gradP (fun y => g y.2) (0, x)‖ ^ 2 := by
        let w := GKEK.gradP (fun y => g y.2) (0, x)
        have hsum : ∑ i : Fin d, (inner ℝ (EuclideanSpace.single i 1) w) ^ 2 =
            ∑ i : Fin d, (WithLp.ofLp w) i ^ 2 := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [real_inner_comm, EuclideanSpace.inner_single_right]
          simp
        rw [hsum]
        exact (EuclideanSpace.real_norm_sq_eq w).symm
  calc
    GKEK.lapP (fun y => β (g y.2)) (0, x) =
        ∑ i : Fin d, iteratedFDeriv ℝ 2 (β ∘ g) x
          ![Phase.mk 0 (EuclideanSpace.single i 1), Phase.mk 0 (EuclideanSpace.single i 1)] :=
      htraceB'
    _ = ∑ i : Fin d,
        (deriv (deriv β) (g x) *
            (fderiv ℝ g x (Phase.mk 0 (EuclideanSpace.single i 1))) ^ 2 +
          deriv β (g x) * iteratedFDeriv ℝ 2 g x
            ![Phase.mk 0 (EuclideanSpace.single i 1), Phase.mk 0 (EuclideanSpace.single i 1)]) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hdiag i
    _ = deriv (deriv β) (g x) *
          (∑ i : Fin d, (fderiv ℝ g x
            (Phase.mk 0 (EuclideanSpace.single i 1))) ^ 2) +
        deriv β (g x) *
          (∑ i : Fin d, iteratedFDeriv ℝ 2 g x
            ![Phase.mk 0 (EuclideanSpace.single i 1), Phase.mk 0 (EuclideanSpace.single i 1)]) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = deriv β (g x) * GKEK.lapP (fun y => g y.2) (0, x) +
        deriv (deriv β) (g x) *
          ‖GKEK.gradP (fun y => g y.2) (0, x)‖ ^ 2 := by
          rw [hcoordSum, ← htraceG']
          ring

/-- The spatial chain identities for mollified functions (the mollified chain step in the proof of
Lemma (ca:lem:local-chain-rule)). -/
theorem localChainMollifiedSpatialChain {d : ℕ} (v : ℝ × Phase d → ℝ)
    (z : ℝ × Phase d)
    (hv : ContDiff ℝ 2 (fun x : Phase d => v (z.1, x)))
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) :
    gradQ (fun y => β (v y)) z = deriv β (v z) • gradQ v z ∧
    gradP (fun y => β (v y)) z = deriv β (v z) • gradP v z ∧
    lapP (fun y => β (v y)) z =
      deriv β (v z) * lapP v z + deriv (deriv β) (v z) * ‖gradP v z‖ ^ 2 := by
  let g : Phase d → ℝ := fun x => v (z.1, x)
  have hq := localChainMollifiedGradQComp g hv β hβ z.2
  have hp := localChainMollifiedGradPComp g hv β hβ z.2
  have hlap := localChainMollifiedLaplacianComp g hv β hβ z.2
  refine ⟨?_, ?_, ?_⟩
  · simpa [GKEK.gradQ, g] using hq
  · simpa [GKEK.gradP, g] using hp
  · simpa [GKEK.lapP, GKEK.gradP, g] using hlap

end GKEK.Internal.Cauchy

end
