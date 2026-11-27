/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.Defs
public import GeometricKineticEK.Helper.Regularity.KrSecSettingGroupLaw

/-! # Left invariance and central position translations

The left invariance step in the proof of the invariance of Lebesgue measure and of the kinetic
operators under the group law. -/

@[expose] public section

open InnerProductSpace
open scoped Laplacian RealInnerProductSpace

namespace GKEK.Internal.Regularity

private instance instKrLemGroupLeftInvariancePhaseBoundedSMul {d : ℕ} :
    IsBoundedSMul ℝ (GKEK.Phase d) :=
  IsBoundedSMul.of_norm_smul_le (fun r x => norm_smul_le r x)

private instance instKrLemGroupLeftInvariancePhaseContinuousSMul {d : ℕ} :
    ContinuousSMul ℝ (GKEK.Phase d) := IsBoundedSMul.continuousSMul

private instance instKrLemGroupLeftInvarianceTimePhaseBoundedSMul {d : ℕ} :
    IsBoundedSMul ℝ (ℝ × GKEK.Phase d) :=
  IsBoundedSMul.of_norm_smul_le (fun r x => norm_smul_le r x)

private instance instKrLemGroupLeftInvarianceTimePhaseContinuousSMul {d : ℕ} :
    ContinuousSMul ℝ (ℝ × GKEK.Phase d) := IsBoundedSMul.continuousSMul

private lemma gradient_add_left {d : ℕ} (f : GKEK.Pos d → ℝ)
    (hf : Differentiable ℝ f) (c x : GKEK.Pos d) :
    gradient (fun y => f (c + y)) x = gradient f (c + x) := by
  unfold gradient
  have htrans : DifferentiableAt ℝ (fun y : GKEK.Pos d => c + y) x :=
    DifferentiableAt.const_add c differentiableAt_id
  rw [show (fun y : GKEK.Pos d => f (c + y)) =
      f ∘ (fun y : GKEK.Pos d => c + y) by rfl]
  rw [fderiv_comp x (hf (c + x)) htrans]
  rw [fderiv_const_add, fderiv_fun_id, ContinuousLinearMap.comp_id]

private lemma laplacian_add_left {d : ℕ} (f : GKEK.Pos d → ℝ)
    (c x : GKEK.Pos d) :
    Δ (fun y => f (c + y)) x = Δ f (c + x) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_comp_add_left]

private lemma phaseMk_left_differentiable {d : ℕ} (p : GKEK.Pos d) :
    Differentiable ℝ (fun q : GKEK.Pos d => GKEK.Phase.mk q p) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  have hpair : Differentiable ℝ (fun q : GKEK.Pos d => (q, p)) :=
    Differentiable.prodMk differentiable_id (differentiable_const p)
  change Differentiable ℝ (fun q : GKEK.Pos d => e.symm (q, p))
  exact (e.symm.toContinuousLinearMap.differentiable).comp hpair

private lemma phaseMk_right_differentiable {d : ℕ} (q : GKEK.Pos d) :
    Differentiable ℝ (fun p : GKEK.Pos d => GKEK.Phase.mk q p) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  have hpair : Differentiable ℝ (fun p : GKEK.Pos d => (q, p)) :=
    Differentiable.prodMk (differentiable_const q) differentiable_id
  change Differentiable ℝ (fun p : GKEK.Pos d => e.symm (q, p))
  exact (e.symm.toContinuousLinearMap.differentiable).comp hpair

private lemma deriv_shear {d : ℕ} (f : ℝ × GKEK.Pos d → ℝ)
    (t : ℝ) (q c : GKEK.Pos d) (hf : DifferentiableAt ℝ f (t, q)) :
    deriv (fun s => f (s, q + (s - t) • c)) t =
      deriv (fun s => f (s, q)) t +
        inner ℝ c (gradient (fun y => f (t, y)) q) := by
  have hcurve : HasDerivAt (fun s : ℝ => (s, q + (s - t) • c)) (1, c) t := by
    have ht : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    have hshift : HasDerivAt (fun s : ℝ => s - t) 1 t := by
      simpa using ht.sub_const t
    have hq : HasDerivAt (fun s : ℝ => q + (s - t) • c) c t := by
      convert (hshift.smul_const c).const_add q using 1
      simp
    exact ht.prodMk hq
  have htotal : HasDerivAt (fun s => f (s, q + (s - t) • c))
      (fderiv ℝ f (t, q) (1, c)) t := by
    have hpoint : (t, q + (t - t) • c) = (t, q) := by simp
    have hfCurve : DifferentiableAt ℝ f (t, q + (t - t) • c) := by
      rw [hpoint]
      exact hf
    have hcomp := hfCurve.hasFDerivAt.comp_hasDerivAt t hcurve
    convert hcomp using 1 <;> simp [Function.comp_def]
  have htimeCurve : HasDerivAt (fun s : ℝ => (s, q)) (1, 0) t := by
    exact (hasDerivAt_id t).prodMk (hasDerivAt_const t q)
  have htime := hf.hasFDerivAt.comp_hasDerivAt t htimeCurve
  have htime' : deriv (fun s => f (s, q)) t = fderiv ℝ f (t, q) (1, 0) := by
    simpa [Function.comp_def] using htime.deriv
  have hqCurve : HasFDerivAt (fun y : GKEK.Pos d => (t, y))
      (ContinuousLinearMap.prod (0 : GKEK.Pos d →L[ℝ] ℝ)
        (ContinuousLinearMap.id ℝ (GKEK.Pos d))) q := by
    exact (hasFDerivAt_const t q).prodMk (hasFDerivAt_id q)
  have hq := HasFDerivAt.comp q hf.hasFDerivAt hqCurve
  have hqFD : fderiv ℝ (fun y : GKEK.Pos d => f (t, y)) q =
      fderiv ℝ f (t, q) ∘SL
        ContinuousLinearMap.prod (0 : GKEK.Pos d →L[ℝ] ℝ)
          (ContinuousLinearMap.id ℝ (GKEK.Pos d)) := by
    simpa [Function.comp_def] using hq.fderiv
  have hgrad : inner ℝ c (gradient (fun y => f (t, y)) q) =
      fderiv ℝ f (t, q) (0, c) := by
    rw [real_inner_comm, inner_gradient_left, hqFD]
    simp [ContinuousLinearMap.comp_apply]
  calc
    deriv (fun s => f (s, q + (s - t) • c)) t =
        fderiv ℝ f (t, q) (1, c) := by
          simpa using htotal.deriv
    _ = fderiv ℝ f (t, q) (1, 0) + fderiv ℝ f (t, q) (0, c) := by
          rw [show ((1 : ℝ), c) = (1, 0) + (0, c) by ext <;> simp, map_add]
    _ = deriv (fun s => f (s, q)) t +
        inner ℝ c (gradient (fun y => f (t, y)) q) := by
          rw [← htime', ← hgrad]

private lemma gradQ_left {d : ℕ} (a : ℝ × GKEK.Phase d)
    (u : ℝ × GKEK.Phase d → ℝ) (hu : Differentiable ℝ u)
    (z : ℝ × GKEK.Phase d) :
    GKEK.gradQ (fun w => u (GKEK.kolmogorovMul a w)) z =
      GKEK.gradQ u (GKEK.kolmogorovMul a z) := by
  let q₀ := a.2.q + z.1 • a.2.p
  let p₀ := a.2.p + z.2.p
  let f : GKEK.Pos d → ℝ := fun q => u (a.1 + z.1, GKEK.Phase.mk q p₀)
  let m : GKEK.Pos d → ℝ × GKEK.Phase d :=
    fun q => (a.1 + z.1, GKEK.Phase.mk q p₀)
  have hm : Differentiable ℝ m := by
    change Differentiable ℝ (fun q => (a.1 + z.1, GKEK.Phase.mk q p₀))
    exact Differentiable.prodMk (differentiable_const (a.1 + z.1))
      (phaseMk_left_differentiable p₀)
  have hf : Differentiable ℝ f := by
    change Differentiable ℝ (u ∘ m)
    exact hu.comp hm
  unfold GKEK.gradQ
  simp only [GKEK.kolmogorovMul, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
    WithLp.ofLp_toLp]
  have hfun : (fun q : GKEK.Pos d =>
      u (a.1 + z.1, WithLp.toLp 2
        (a.2.ofLp.1 + q + z.1 • a.2.ofLp.2, a.2.ofLp.2 + z.2.ofLp.2))) =
      fun q => f (q₀ + q) := by
    funext q
    change u (a.1 + z.1, WithLp.toLp 2
        (a.2.ofLp.1 + q + z.1 • a.2.ofLp.2, a.2.ofLp.2 + z.2.ofLp.2)) =
      u (a.1 + z.1, WithLp.toLp 2 (q₀ + q, p₀))
    congr 1
    apply Prod.ext
    · rfl
    · apply congrArg (WithLp.toLp 2)
      apply Prod.ext
      · dsimp [q₀, GKEK.Phase.q, GKEK.Phase.p]
        abel_nf
      · rfl
  have hpoint : a.2.ofLp.1 + z.2.ofLp.1 + z.1 • a.2.ofLp.2 =
      q₀ + z.2.ofLp.1 := by
    dsimp [q₀, GKEK.Phase.q, GKEK.Phase.p]
    abel_nf
  rw [hfun, hpoint]
  exact gradient_add_left f hf q₀ z.2.q

private lemma gradP_left {d : ℕ} (a : ℝ × GKEK.Phase d)
    (u : ℝ × GKEK.Phase d → ℝ) (hu : Differentiable ℝ u)
    (z : ℝ × GKEK.Phase d) :
    GKEK.gradP (fun w => u (GKEK.kolmogorovMul a w)) z =
      GKEK.gradP u (GKEK.kolmogorovMul a z) := by
  let q₀ := a.2.q + z.2.q + z.1 • a.2.p
  let p₀ := a.2.p + z.2.p
  let f : GKEK.Pos d → ℝ := fun p => u (a.1 + z.1, GKEK.Phase.mk q₀ p)
  let m : GKEK.Pos d → ℝ × GKEK.Phase d :=
    fun p => (a.1 + z.1, GKEK.Phase.mk q₀ p)
  have hm : Differentiable ℝ m := by
    change Differentiable ℝ (fun p => (a.1 + z.1, GKEK.Phase.mk q₀ p))
    exact Differentiable.prodMk (differentiable_const (a.1 + z.1))
      (phaseMk_right_differentiable q₀)
  have hf : Differentiable ℝ f := by
    change Differentiable ℝ (u ∘ m)
    exact hu.comp hm
  unfold GKEK.gradP
  change gradient (fun p => f (a.2.p + p)) z.2.p = gradient f (a.2.p + z.2.p)
  exact gradient_add_left f hf a.2.p z.2.p

private lemma lapP_left {d : ℕ} (a : ℝ × GKEK.Phase d)
    (u : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) :
    GKEK.lapP (fun w => u (GKEK.kolmogorovMul a w)) z =
      GKEK.lapP u (GKEK.kolmogorovMul a z) := by
  let q₀ := a.2.q + z.2.q + z.1 • a.2.p
  let p₀ := a.2.p + z.2.p
  let f : GKEK.Pos d → ℝ := fun p => u (a.1 + z.1, GKEK.Phase.mk q₀ p)
  unfold GKEK.lapP
  change Δ (fun p => f (a.2.p + p)) z.2.p = Δ f (a.2.p + z.2.p)
  exact laplacian_add_left f a.2.p z.2.p

private lemma dT_left {d : ℕ} (a : ℝ × GKEK.Phase d)
    (u : ℝ × GKEK.Phase d → ℝ) (hu : ContDiff ℝ 2 u)
    (z : ℝ × GKEK.Phase d) :
    GKEK.dT (fun w => u (GKEK.kolmogorovMul a w)) z =
      GKEK.dT u (GKEK.kolmogorovMul a z) +
        inner ℝ a.2.p (GKEK.gradQ u (GKEK.kolmogorovMul a z)) := by
  let q₀ := a.2.q + z.2.q + z.1 • a.2.p
  let p₀ := a.2.p + z.2.p
  let f : ℝ × GKEK.Pos d → ℝ := fun tp =>
    u (a.1 + tp.1, GKEK.Phase.mk tp.2 p₀)
  let m : ℝ × GKEK.Pos d → ℝ × GKEK.Phase d :=
    fun tp => (a.1 + tp.1, GKEK.Phase.mk tp.2 p₀)
  have huDiff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hm : Differentiable ℝ m := by
    change Differentiable ℝ (fun tp : ℝ × GKEK.Pos d =>
      (a.1 + tp.1, GKEK.Phase.mk tp.2 p₀))
    exact Differentiable.prodMk
      (Differentiable.add (differentiable_const a.1) differentiable_fst)
      ((phaseMk_left_differentiable p₀).comp differentiable_snd)
  have hf : Differentiable ℝ f := by
    change Differentiable ℝ (u ∘ m)
    exact huDiff.comp hm
  have hcurve : (fun s => (fun w => u (GKEK.kolmogorovMul a w)) (s, z.2)) =
      fun s => f (s, q₀ + (s - z.1) • a.2.p) := by
    funext s
    apply congrArg u
    apply Prod.ext
    · rfl
    · change GKEK.Phase.mk
        (a.2.q + z.2.q + s • a.2.p) (a.2.p + z.2.p) =
        GKEK.Phase.mk (q₀ + (s - z.1) • a.2.p) p₀
      have hq : a.2.q + z.2.q + s • a.2.p = q₀ + (s - z.1) • a.2.p := by
        dsimp [q₀]
        module
      rw [hq]
  have hd := deriv_shear f z.1 q₀ a.2.p (hf (z.1, q₀))
  have htime : deriv (fun s => f (s, q₀)) z.1 =
      GKEK.dT u (GKEK.kolmogorovMul a z) := by
    dsimp [f, GKEK.dT, GKEK.kolmogorovMul, q₀, p₀]
    rw [show (fun s => u (a.1 + s,
        GKEK.Phase.mk (a.2.q + z.2.q + z.1 • a.2.p) (a.2.p + z.2.p))) =
        (fun t => u (t, GKEK.Phase.mk
          (a.2.q + z.2.q + z.1 • a.2.p) (a.2.p + z.2.p))) ∘ (fun s => a.1 + s) by rfl]
    rw [deriv_comp]
    · simp
    · have hU : DifferentiableAt ℝ u
          (a.1 + z.1, GKEK.Phase.mk
            (a.2.q + z.2.q + z.1 • a.2.p) (a.2.p + z.2.p)) := by
        exact huDiff _
      have hmap : DifferentiableAt ℝ
          (fun t : ℝ => (t, GKEK.Phase.mk
            (a.2.q + z.2.q + z.1 • a.2.p) (a.2.p + z.2.p))) (a.1 + z.1) := by
        exact (differentiableAt_id).prodMk (differentiableAt_const _)
      exact hU.comp (a.1 + z.1) hmap
    · exact DifferentiableAt.const_add a.1 differentiableAt_id
  rw [show GKEK.dT (fun w => u (GKEK.kolmogorovMul a w)) z =
      deriv (fun s => (fun w => u (GKEK.kolmogorovMul a w)) (s, z.2)) z.1 by rfl,
    hcurve, hd, htime]
  unfold GKEK.gradQ
  change _ + inner ℝ a.2.p
      (gradient (fun q => u ((GKEK.kolmogorovMul a z).1,
        GKEK.Phase.mk q (GKEK.kolmogorovMul a z).2.p))
        (GKEK.kolmogorovMul a z).2.q) = _
  rfl

/-- Left translation commutes with the kinetic transport, momentum gradient and Laplacian, and pure
position translations are central (the left invariance step in the proof of the invariance of
Lebesgue measure and of the kinetic operators under the group law). -/
theorem groupLeftInvariance {d : ℕ} (a : ℝ × GKEK.Phase d)
    (u : ℝ × GKEK.Phase d → ℝ) (hu : ContDiff ℝ 2 u) :
    (∀ z : ℝ × GKEK.Phase d,
      GKEK.kineticTransport (fun w => u (GKEK.kolmogorovMul a w)) z =
          GKEK.kineticTransport u (GKEK.kolmogorovMul a z) ∧
        GKEK.gradP (fun w => u (GKEK.kolmogorovMul a w)) z =
          GKEK.gradP u (GKEK.kolmogorovMul a z) ∧
        GKEK.lapP (fun w => u (GKEK.kolmogorovMul a w)) z =
          GKEK.lapP u (GKEK.kolmogorovMul a z) ∧
        (GKEK.kineticTransport (fun w => u (GKEK.kolmogorovMul a w)) z -
            GKEK.lapP (fun w => u (GKEK.kolmogorovMul a w)) z) =
          (GKEK.kineticTransport u (GKEK.kolmogorovMul a z) -
            GKEK.lapP u (GKEK.kolmogorovMul a z))) ∧
      (∀ b : GKEK.Pos d, ∀ z : ℝ × GKEK.Phase d,
        GKEK.kolmogorovMul (0, GKEK.Phase.mk b 0) z =
          GKEK.kolmogorovMul z (0, GKEK.Phase.mk b 0)) := by
  constructor
  · intro z
    have huDiff : Differentiable ℝ u := hu.differentiable (by norm_num)
    have hT := dT_left a u hu z
    have hq := gradQ_left a u huDiff z
    have hp := gradP_left a u huDiff z
    have hL := lapP_left a u z
    constructor
    · unfold GKEK.kineticTransport
      rw [hT, hq]
      simp [GKEK.kolmogorovMul, GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_toLp,
        ← inner_add_left, add_assoc]
    constructor
    · exact hp
    constructor
    · exact hL
    · rw [show GKEK.kineticTransport (fun w => u (GKEK.kolmogorovMul a w)) z =
          GKEK.kineticTransport u (GKEK.kolmogorovMul a z) by
          unfold GKEK.kineticTransport
          rw [hT, hq]
          simp [GKEK.kolmogorovMul, GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_toLp,
            ← inner_add_left, add_assoc], hL]
  · intro b z
    simp only [GKEK.kolmogorovMul, GKEK.Phase.q, GKEK.Phase.p,
      GKEK.Phase.mk, WithLp.ofLp_toLp]
    simp only [smul_zero, zero_smul, add_zero]
    congr 1 <;> abel_nf

end GKEK.Internal.Regularity

end
