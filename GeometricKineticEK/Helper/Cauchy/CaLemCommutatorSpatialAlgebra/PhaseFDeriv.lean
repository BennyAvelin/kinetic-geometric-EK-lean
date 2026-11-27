/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

/-!
# Coordinate formula for the phase derivative
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace GKEK.Internal.Cauchy

private theorem fderiv_phaseQ_slice {d : ℕ} (g : Phase d → ℝ)
    (hg : ContDiff ℝ 1 g) (x : Phase d) (q : Pos d) :
    fderiv ℝ g x (Phase.mk q 0) =
      fderiv ℝ (fun y : Pos d => g (Phase.mk y x.p)) x.q q := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
  let iQ : Pos d →L[ℝ] Phase d :=
    e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))
  have hiQ (y : Pos d) : iQ y = Phase.mk y 0 := by
    simp [iQ, e, Phase.mk]
  let Q : Pos d → Phase d := fun y => Phase.mk y x.p
  have hQeq : Q = fun y => iQ y + Phase.mk 0 x.p := by
    funext y
    rw [hiQ]
    apply WithLp.ofLp_injective
    change (y, x.p) = (y, 0) + (0, x.p)
    simp
  have hQ : HasFDerivAt Q iQ x.q := by
    rw [hQeq]
    exact iQ.hasFDerivAt.add_const (Phase.mk 0 x.p)
  have hx : Phase.mk x.q x.p = x := by
    apply WithLp.ofLp_injective
    rfl
  have hg' : DifferentiableAt ℝ g x :=
    (hg.differentiable (by norm_num)).differentiableAt
  have hcomp := hg'.hasFDerivAt.comp x.q hQ
  have hderiv := congrArg (fun L : Pos d →L[ℝ] ℝ => L q) hcomp.fderiv
  simpa [Q, Function.comp_def, hx, hiQ, ContinuousLinearMap.comp_apply] using hderiv.symm

private theorem fderiv_phaseP_slice {d : ℕ} (g : Phase d → ℝ)
    (hg : ContDiff ℝ 1 g) (x : Phase d) (p : Pos d) :
    fderiv ℝ g x (Phase.mk 0 p) =
      fderiv ℝ (fun y : Pos d => g (Phase.mk x.q y)) x.p p := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
  let iP : Pos d →L[ℝ] Phase d :=
    e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))
  have hiP (y : Pos d) : iP y = Phase.mk 0 y := by
    simp [iP, e, Phase.mk]
  let P : Pos d → Phase d := fun y => Phase.mk x.q y
  have hPeq : P = fun y => iP y + Phase.mk x.q 0 := by
    funext y
    rw [hiP]
    apply WithLp.ofLp_injective
    change (x.q, y) = (0, y) + (x.q, 0)
    simp
  have hP : HasFDerivAt P iP x.p := by
    rw [hPeq]
    exact iP.hasFDerivAt.add_const (Phase.mk x.q 0)
  have hx : Phase.mk x.q x.p = x := by
    apply WithLp.ofLp_injective
    rfl
  have hg' : DifferentiableAt ℝ g x :=
    (hg.differentiable (by norm_num)).differentiableAt
  have hcomp := hg'.hasFDerivAt.comp x.p hP
  have hderiv := congrArg (fun L : Pos d →L[ℝ] ℝ => L p) hcomp.fderiv
  simpa [P, Function.comp_def, hx, hiP, ContinuousLinearMap.comp_apply] using hderiv.symm

/-- The phase derivative splits into its configuration and momentum components (the spatial algebra
step in the proof of Lemma (ca:lem:commutator)). -/
theorem phase_fderiv_eq_inner_gradQ_add_inner_gradP {d : ℕ}
    (g : Phase d → ℝ) (hg : ContDiff ℝ 1 g) (x : Phase d) (q p : Pos d) :
    fderiv ℝ g x (Phase.mk q p) =
      inner ℝ q (GKEK.gradQ (fun z => g z.2) (0, x)) +
        inner ℝ p (GKEK.gradP (fun z => g z.2) (0, x)) := by
  have hq : Phase.mk q 0 + Phase.mk 0 p = Phase.mk q p := by
    apply WithLp.ofLp_injective
    change (q, 0) + (0, p) = (q, p)
    simp
  have hqInner :
      inner ℝ q (GKEK.gradQ (fun z => g z.2) (0, x)) =
        fderiv ℝ (fun y : Pos d => g (Phase.mk y x.p)) x.q q := by
    change inner ℝ q (gradient (fun y : Pos d => g (Phase.mk y x.p)) x.q) = _
    rw [real_inner_comm]
    exact inner_gradient_left
  have hpInner :
      inner ℝ p (GKEK.gradP (fun z => g z.2) (0, x)) =
        fderiv ℝ (fun y : Pos d => g (Phase.mk x.q y)) x.p p := by
    change inner ℝ p (gradient (fun y : Pos d => g (Phase.mk x.q y)) x.p) = _
    rw [real_inner_comm]
    exact inner_gradient_left
  calc
    fderiv ℝ g x (Phase.mk q p) =
        fderiv ℝ g x (Phase.mk q 0) + fderiv ℝ g x (Phase.mk 0 p) := by
          rw [← hq, map_add]
    _ = fderiv ℝ (fun y : Pos d => g (Phase.mk y x.p)) x.q q +
        fderiv ℝ (fun y : Pos d => g (Phase.mk x.q y)) x.p p := by
          rw [fderiv_phaseQ_slice g hg x q, fderiv_phaseP_slice g hg x p]
    _ = inner ℝ q (GKEK.gradQ (fun z => g z.2) (0, x)) +
        inner ℝ p (GKEK.gradP (fun z => g z.2) (0, x)) := by
          rw [← hqInner, ← hpInner]

end GKEK.Internal.Cauchy

end
