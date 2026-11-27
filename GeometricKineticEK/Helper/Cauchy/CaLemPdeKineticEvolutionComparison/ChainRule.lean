/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseHessian
import TauCeti.Analysis.Calculus.Gradient

/-!
# Pointwise chain rule for the kinetic generator
-/

@[expose] public noncomputable section

open scoped ContDiff Laplacian

namespace GKEK.Internal.Cauchy

private def affineLine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x e : E) : ℝ → E := fun t => t • e + x

private theorem affineLine_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x e : E) (t : ℝ) : HasDerivAt (affineLine x e) e t := by
  change HasDerivAt (fun s : ℝ => s • e + x) e t
  simpa only [affineLine, id_def, one_smul] using ((hasDerivAt_id t).smul_const e).add_const x

private theorem affineLine_iteratedDeriv_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x e : E) (t : ℝ) : iteratedDeriv 2 (affineLine x e) t = 0 := by
  have hderiv : deriv (affineLine x e) = fun _ => e := by
    funext s
    exact (affineLine_hasDerivAt x e s).deriv
  simp [iteratedDeriv_succ, hderiv]

private theorem affineLine_iteratedDeriv_eq_hessian {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → ℝ) (hf : ContDiff ℝ 2 f) (x e : E) :
    iteratedDeriv 2 (fun t => f (affineLine x e t)) 0 =
      iteratedFDeriv ℝ 2 f x ![e, e] := by
  let c := affineLine x e
  have hc0 : c 0 = x := by simp [c, affineLine]
  have hcDer : HasDerivAt c e 0 := by simpa [c] using affineLine_hasDerivAt x e 0
  have hc2 : ContDiff ℝ 2 c := by
    change ContDiff ℝ 2 (fun t : ℝ => t • e + x)
    fun_prop
  have hfAt : ContDiffAt ℝ 2 f (c 0) := by
    simpa [hc0] using hf.contDiffAt (x := x)
  have h := iteratedDeriv_vcomp_two (hg := hfAt) (hf := hc2.contDiffAt (x := 0))
  rw [hc0, hcDer.deriv, affineLine_iteratedDeriv_two x e 0] at h
  have hvec : (fun _ : Fin 2 => e) = ![e, e] := by
    funext i
    fin_cases i <;> rfl
  rw [hvec] at h
  simpa [c, Function.comp_def] using h

private theorem affineLine_comp_second {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (hf : ContDiff ℝ ∞ f)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β) (x e : E) :
    iteratedFDeriv ℝ 2 (β ∘ f) x ![e, e] =
      deriv (deriv β) (f x) * (fderiv ℝ f x e) ^ 2 +
        deriv β (f x) * iteratedFDeriv ℝ 2 f x ![e, e] := by
  let c := affineLine x e
  let u : ℝ → ℝ := f ∘ c
  have hc : ContDiff ℝ ∞ c := by
    change ContDiff ℝ ∞ (fun t : ℝ => t • e + x)
    fun_prop
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hβ2 : ContDiff ℝ 2 β := hβ.of_le (by norm_num)
  have hc2 : ContDiff ℝ 2 c := hc.of_le (by norm_num)
  have hu : ContDiff ℝ ∞ u := hf.comp hc
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hc0 : c 0 = x := by simp [c, affineLine]
  have hcDer := affineLine_hasDerivAt x e 0
  have huDer : HasDerivAt u (fderiv ℝ f x e) 0 := by
    have hfDer : HasFDerivAt f (fderiv ℝ f x) x :=
      (hf2.contDiffAt (x := x)).differentiableAt (by norm_num) |>.hasFDerivAt
    have hcDer' : HasDerivAt c e 0 := by simpa [c] using hcDer
    have h := HasFDerivAt.comp_hasDerivAt_of_eq (f := c) (x := 0) (y := x)
      hfDer hcDer' hc0.symm
    simpa [u, Function.comp_def, hc0] using h
  have hfAt : ContDiffAt ℝ 2 f (c 0) := by
    simpa [hc0] using hf2.contDiffAt (x := x)
  have huSecond : iteratedDeriv 2 u 0 = iteratedFDeriv ℝ 2 f x ![e, e] := by
    have h := iteratedDeriv_vcomp_two (hg := hfAt)
      (hf := hc2.contDiffAt (x := 0))
    rw [hc0, hcDer.deriv, affineLine_iteratedDeriv_two x e 0] at h
    have hvec : (fun _ : Fin 2 => e) = ![e, e] := by
      funext i
      fin_cases i <;> rfl
    rw [hvec] at h
    simpa [u, Function.comp_def] using h
  have hβu := iteratedDeriv_scomp_two
    (hg := hβ2.contDiffAt (x := u 0))
    (hf := hu2.contDiffAt (x := 0))
  rw [huDer.deriv, huSecond] at hβu
  have hscalar : iteratedDeriv 2 (fun t => β (f (affineLine x e t))) 0 =
      deriv (deriv β) (f x) * (fderiv ℝ f x e) ^ 2 +
        deriv β (f x) * iteratedFDeriv ℝ 2 f x ![e, e] := by
    simpa [u, Function.comp_def, iteratedDeriv_succ, hc0, pow_two, mul_comm, mul_left_comm,
      mul_assoc] using hβu
  have hcomp : ContDiff ℝ 2 (β ∘ f) := (hβ.comp hf).of_le (by norm_num)
  have hcompLine := affineLine_iteratedDeriv_eq_hessian (β ∘ f) hcomp x e
  have hcompLine' : iteratedDeriv 2 (fun t => β (f (affineLine x e t))) 0 =
      iteratedFDeriv ℝ 2 (β ∘ f) x ![e, e] := by
    simpa [Function.comp_def] using hcompLine
  rw [hcompLine'] at hscalar
  exact hscalar

private theorem phase_mk_qp_eq {d : ℕ} (x : GKEK.Phase d) :
    GKEK.Phase.mk x.q x.p = x := by
  change WithLp.toLp 2 (WithLp.ofLp x) = x
  exact WithLp.toLp_ofLp 2 x

private theorem gradQ_comp {d : ℕ} (v : ℝ × GKEK.Phase d → ℝ)
    (hv : ContDiff ℝ ∞ v) (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β)
    (z : ℝ × GKEK.Phase d) :
    GKEK.gradQ (fun y => β (v y)) z =
      deriv β (v z) • GKEK.gradQ v z := by
  let uq : GKEK.Pos d → ℝ := fun q => v (z.1, GKEK.Phase.mk q z.2.p)
  have hphaseQ : ContDiff ℝ ∞ (fun q : GKEK.Pos d => GKEK.Phase.mk q z.2.p) := by
    change ContDiff ℝ ∞
      (WithLp.toLp 2 ∘ fun q : GKEK.Pos d => (q, z.2.p))
    exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
  have hqMap : ContDiff ℝ ∞ (fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p)) :=
    contDiff_const.prodMk hphaseQ
  have huq : ContDiff ℝ ∞ uq := hv.comp hqMap
  have hzmap : (z.1, GKEK.Phase.mk z.2.q z.2.p) = z :=
    Prod.ext rfl (phase_mk_qp_eq z.2)
  have huqDiff : DifferentiableAt ℝ uq z.2.q :=
    (huq.contDiffAt (x := z.2.q)).differentiableAt (by simp)
  have hβDiff : DifferentiableAt ℝ β (uq z.2.q) :=
    hβ.differentiable (by norm_num) (uq z.2.q)
  have hcomp := hβDiff.hasDerivAt.comp_hasGradientAt huqDiff.hasGradientAt
  have hvalue : uq z.2.q = v z := by simp [uq, hzmap]
  change gradient (β ∘ uq) z.2.q =
    deriv β (v z) • gradient uq z.2.q
  rw [hvalue] at hcomp
  exact hcomp.gradient

private theorem gradP_comp {d : ℕ} (v : ℝ × GKEK.Phase d → ℝ)
    (hv : ContDiff ℝ ∞ v) (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β)
    (z : ℝ × GKEK.Phase d) :
    GKEK.gradP (fun y => β (v y)) z =
      deriv β (v z) • GKEK.gradP v z := by
  let up : GKEK.Pos d → ℝ := fun p => v (z.1, GKEK.Phase.mk z.2.q p)
  have hphaseP : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
    change ContDiff ℝ ∞
      (WithLp.toLp 2 ∘ fun p : GKEK.Pos d => (z.2.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hpMap : ContDiff ℝ ∞ (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) :=
    contDiff_const.prodMk hphaseP
  have hup : ContDiff ℝ ∞ up := hv.comp hpMap
  have hzmap : (z.1, GKEK.Phase.mk z.2.q z.2.p) = z :=
    Prod.ext rfl (phase_mk_qp_eq z.2)
  have hupDiff : DifferentiableAt ℝ up z.2.p :=
    (hup.contDiffAt (x := z.2.p)).differentiableAt (by simp)
  have hβDiff : DifferentiableAt ℝ β (up z.2.p) :=
    hβ.differentiable (by norm_num) (up z.2.p)
  have hcomp := hβDiff.hasDerivAt.comp_hasGradientAt hupDiff.hasGradientAt
  have hvalue : up z.2.p = v z := by simp [up, hzmap]
  change gradient (β ∘ up) z.2.p =
    deriv β (v z) • gradient up z.2.p
  rw [hvalue] at hcomp
  exact hcomp.gradient

private theorem phase_momentum_line_eq {d : ℕ} (x : GKEK.Phase d)
    (e : GKEK.Pos d) :
    (fun t : ℝ => affineLine x (GKEK.Phase.mk 0 e) t) =
      fun t => GKEK.Phase.mk x.q (affineLine x.p e t) := by
  funext t
  apply WithLp.ofLp_injective
  simp only [affineLine, GKEK.Phase.mk, WithLp.ofLp_add, WithLp.ofLp_smul]
  apply Prod.ext
  · change (t • (0, e) + x.ofLp).1 = x.ofLp.1
    simp [Prod.smul_mk]
  · change (t • (0, e) + x.ofLp).2 = t • e + x.ofLp.2
    simp [Prod.smul_mk]

private theorem phaseLaplacian_comp {d : ℕ} (g : GKEK.Phase d → ℝ)
    (hg : ContDiff ℝ ∞ g) (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β)
    (x : GKEK.Phase d) :
    GKEK.lapP (fun y => β (g y.2)) (0, x) =
      deriv β (g x) * GKEK.lapP (fun y => g y.2) (0, x) +
        deriv (deriv β) (g x) * ‖GKEK.gradP (fun y => g y.2) (0, x)‖ ^ 2 := by
  let f : GKEK.Pos d → ℝ := fun p => g (GKEK.Phase.mk x.q p)
  have hf : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ (g ∘ fun p : GKEK.Pos d => GKEK.Phase.mk x.q p)
    have hmap : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) := by
      change ContDiff ℝ ∞
        (WithLp.toLp 2 ∘ fun p : GKEK.Pos d => (x.q, p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
    exact hg.comp hmap
  have htraceG := GKEK.Internal.Cauchy.lapP_eq_sum_iteratedFDeriv g
    (hg.of_le (by norm_num)) x
  have htraceB := GKEK.Internal.Cauchy.lapP_eq_sum_iteratedFDeriv (β ∘ g)
    ((hβ.comp hg).of_le (by norm_num)) x
  have htraceG' : GKEK.lapP (fun y => g y.2) (0, x) =
      ∑ i : Fin d, iteratedFDeriv ℝ 2 g x
        ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
          GKEK.Phase.mk 0 (EuclideanSpace.single i 1)] := by
    simpa [GKEK.lapP] using htraceG
  have htraceB' : GKEK.lapP (fun y => β (g y.2)) (0, x) =
      ∑ i : Fin d, iteratedFDeriv ℝ 2 (β ∘ g) x
        ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
          GKEK.Phase.mk 0 (EuclideanSpace.single i 1)] := by
    simpa [GKEK.lapP, Function.comp_def] using htraceB
  have hdiag (i : Fin d) :
      iteratedFDeriv ℝ 2 (β ∘ g) x
          ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
            GKEK.Phase.mk 0 (EuclideanSpace.single i 1)] =
        deriv (deriv β) (g x) *
            (fderiv ℝ g x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) ^ 2 +
          deriv β (g x) * iteratedFDeriv ℝ 2 g x
            ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
              GKEK.Phase.mk 0 (EuclideanSpace.single i 1)] := by
    exact affineLine_comp_second g hg β hβ x
      (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))
  have hcoord (i : Fin d) :
      fderiv ℝ g x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) = gradient f x.p i := by
    let e : GKEK.Pos d := EuclideanSpace.single i 1
    have hline : (fun t : ℝ => g (affineLine x (GKEK.Phase.mk 0 e) t)) =
        fun t => f (affineLine x.p e t) := by
      funext t
      simpa [f, e] using congrArg g
        (congrFun (phase_momentum_line_eq x (EuclideanSpace.single i 1)) t)
    have hgAt : DifferentiableAt ℝ g x :=
      (hg.contDiffAt (x := x)).differentiableAt (by simp)
    have hfAt : DifferentiableAt ℝ f x.p :=
      (hf.contDiffAt (x := x.p)).differentiableAt (by simp)
    have hgLine : HasDerivAt (fun t : ℝ => g (affineLine x (GKEK.Phase.mk 0 e) t))
        (fderiv ℝ g x (GKEK.Phase.mk 0 e)) 0 := by
      have hx0 : affineLine x (GKEK.Phase.mk 0 e) 0 = x := by
        simp [affineLine]
      have h := HasFDerivAt.comp_hasDerivAt_of_eq
        (f := affineLine x (GKEK.Phase.mk 0 e)) (x := 0) (y := x)
        hgAt.hasFDerivAt (affineLine_hasDerivAt x (GKEK.Phase.mk 0 e) 0) hx0.symm
      simpa [Function.comp_def] using h
    have hfLine : HasDerivAt (fun t : ℝ => f (affineLine x.p e t))
        (fderiv ℝ f x.p e) 0 := by
      have hp0 : affineLine x.p e 0 = x.p := by simp [affineLine]
      have h := HasFDerivAt.comp_hasDerivAt_of_eq
        (f := affineLine x.p e) (x := 0) (y := x.p)
        hfAt.hasFDerivAt (affineLine_hasDerivAt x.p e 0) hp0.symm
      simpa [Function.comp_def] using h
    have hlineDeriv := congrArg (fun u : ℝ → ℝ => deriv u 0) hline
    rw [hgLine.deriv, hfLine.deriv] at hlineDeriv
    calc
          fderiv ℝ g x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) =
          fderiv ℝ g x (GKEK.Phase.mk 0 e) := by rfl
      _ = fderiv ℝ f x.p e := hlineDeriv
      _ = gradient f x.p i := by
        calc
          fderiv ℝ f x.p e = inner ℝ (gradient f x.p) e :=
            (inner_gradient_left (f := f) (x := x.p) (y := e)).symm
          _ = gradient f x.p i := by
            rw [EuclideanSpace.inner_single_right]
            simp
  have hcoordSum :
      ∑ i : Fin d, (fderiv ℝ g x
          (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) ^ 2 =
        ‖GKEK.gradP (fun y => g y.2) (0, x)‖ ^ 2 := by
    calc
      _ = ∑ i : Fin d, (gradient f x.p i) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hcoord i]
      _ = ‖gradient f x.p‖ ^ 2 := by
        simpa using (EuclideanSpace.real_norm_sq_eq (gradient f x.p)).symm
      _ = ‖GKEK.gradP (fun y => g y.2) (0, x)‖ ^ 2 := by
        rfl
  calc
    GKEK.lapP (fun y => β (g y.2)) (0, x) =
        ∑ i : Fin d, iteratedFDeriv ℝ 2 (β ∘ g) x
          ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
            GKEK.Phase.mk 0 (EuclideanSpace.single i 1)] := htraceB'
    _ = ∑ i : Fin d,
        (deriv (deriv β) (g x) *
            (fderiv ℝ g x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) ^ 2 +
          deriv β (g x) * iteratedFDeriv ℝ 2 g x
            ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
              GKEK.Phase.mk 0 (EuclideanSpace.single i 1)]) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hdiag i
    _ = deriv (deriv β) (g x) *
          (∑ i : Fin d, (fderiv ℝ g x
            (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) ^ 2) +
        deriv β (g x) *
          (∑ i : Fin d, iteratedFDeriv ℝ 2 g x
            ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
              GKEK.Phase.mk 0 (EuclideanSpace.single i 1)]) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = deriv β (g x) * GKEK.lapP (fun y => g y.2) (0, x) +
        deriv (deriv β) (g x) *
          ‖GKEK.gradP (fun y => g y.2) (0, x)‖ ^ 2 := by
          rw [hcoordSum, ← htraceG']
          ring

set_option linter.unusedVariables false in
/-- The pointwise chain rule for the kinetic generator (the comparison step in the proof of Lemma
(ca:lem:pde-kinetic-evolution) and operator definition). -/
theorem comparisonChainRule {d : ℕ} (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (v : ℝ × GKEK.Phase d → ℝ) (hv : ContDiff ℝ ∞ v)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β) (z : ℝ × GKEK.Phase d) :
    let b := fun y => β (v y)
    GKEK.dT b z - GKEK.generator U γ ε b z =
      deriv β (v z) * (GKEK.dT v z - GKEK.generator U γ ε v z) -
        γ * ε * deriv (deriv β) (v z) * ‖GKEK.gradP v z‖ ^ 2 := by
  let b : ℝ × GKEK.Phase d → ℝ := fun y => β (v y)
  change GKEK.dT b z - GKEK.generator U γ ε b z =
    deriv β (v z) * (GKEK.dT v z - GKEK.generator U γ ε v z) -
      γ * ε * deriv (deriv β) (v z) * ‖GKEK.gradP v z‖ ^ 2
  have htime : GKEK.dT b z = deriv β (v z) * GKEK.dT v z := by
    let ut : ℝ → ℝ := fun t => v (t, z.2)
    have hut : ContDiff ℝ ∞ ut := by
      have hmap : ContDiff ℝ ∞ (fun t : ℝ => (t, z.2)) := by fun_prop
      exact hv.comp hmap
    have hβDiff : DifferentiableAt ℝ β (ut z.1) :=
      hβ.differentiable (by norm_num) (ut z.1)
    have hutDiff : DifferentiableAt ℝ ut z.1 :=
      (hut.contDiffAt (x := z.1)).differentiableAt (by simp)
    rw [GKEK.dT, GKEK.dT]
    change deriv (β ∘ ut) z.1 = deriv β (v z) * deriv ut z.1
    rw [deriv_comp z.1 hβDiff hutDiff]
  have hq := gradQ_comp v hv β hβ z
  have hp := gradP_comp v hv β hβ z
  have hlap : GKEK.lapP b z =
      deriv β (v z) * GKEK.lapP v z +
        deriv (deriv β) (v z) * ‖GKEK.gradP v z‖ ^ 2 := by
    have hcalc := phaseLaplacian_comp (fun x => v (z.1, x))
      (hv.comp (contDiff_const.prodMk contDiff_id)) β hβ z.2
    simpa [GKEK.lapP, GKEK.gradP, Function.comp_def, phase_mk_qp_eq] using hcalc
  have hgenerator : GKEK.generator U γ ε b z =
      deriv β (v z) * GKEK.generator U γ ε v z +
        γ * ε * deriv (deriv β) (v z) * ‖GKEK.gradP v z‖ ^ 2 := by
    dsimp [GKEK.generator]
    rw [hq, hp, hlap]
    simp only [real_inner_smul_right]
    ring
  rw [htime, hgenerator]
  ring

end GKEK.Internal.Cauchy

end
