/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.Defs

/-! # Kernel differential identities

Formalization of the differential identities step in the proof of the Kolmogorov kernel identities
and norms. -/

@[expose] public section

namespace GKEK.Internal.Regularity
open InnerProductSpace
open scoped Laplacian RealInnerProductSpace


private noncomputable def logSpatial {d : ℕ} (t : ℝ) (q p : GKEK.Pos d) : ℝ :=
  (-3 / t ^ 3) * inner ℝ q q + (3 / t ^ 2) * inner ℝ q p + (-1 / t) * inner ℝ p p

private noncomputable def expSpatial {d : ℕ} (t : ℝ) (q p : GKEK.Pos d) : ℝ :=
  Real.exp (logSpatial t q p)

private lemma logSpatial_p_deriv {d : ℕ} (t : ℝ) (q p e : GKEK.Pos d) :
    fderiv ℝ (logSpatial t q) p e =
      3 / t ^ 2 * inner ℝ q e + (-2 / t) * inner ℝ p e := by
  change fderiv ℝ (fun y : GKEK.Pos d =>
    (-3 / t ^ 3) * inner ℝ q q + (3 / t ^ 2) * inner ℝ q y +
      (-1 / t) * inner ℝ y y) p e = _
  have hid : DifferentiableAt ℝ (fun y : GKEK.Pos d => y) p := differentiableAt_id
  have hq : DifferentiableAt ℝ (fun _ : GKEK.Pos d => q) p := differentiableAt_const q
  have hcross : DifferentiableAt ℝ (fun y : GKEK.Pos d => inner ℝ q y) p := hq.inner ℝ hid
  have hnorm : DifferentiableAt ℝ (fun y : GKEK.Pos d => inner ℝ y y) p := hid.inner ℝ hid
  have hA : DifferentiableAt ℝ (fun y : GKEK.Pos d =>
      (-3 / t ^ 3) * inner ℝ q q + (3 / t ^ 2) * inner ℝ q y) p := by fun_prop
  have hB : DifferentiableAt ℝ (fun y : GKEK.Pos d => (-1 / t) * inner ℝ y y) p := by fun_prop
  rw [fderiv_fun_add hA hB]
  rw [fderiv_fun_add (differentiableAt_const _) (hcross.const_mul (3 / t ^ 2))]
  rw [fderiv_const_mul hcross, fderiv_const_mul hnorm]
  simp only [add_apply, smul_apply]
  rw [fderiv_inner_apply (𝕜 := ℝ) hq hid e, fderiv_inner_apply (𝕜 := ℝ) hid hid e]
  simp [real_inner_comm]
  ring

private lemma logSpatial_p_second {d : ℕ} (t : ℝ) (q p e : GKEK.Pos d) :
    fderiv ℝ (fun y => fderiv ℝ (logSpatial t q) y e) p e =
      -2 / t * inner ℝ e e := by
  have hfirst : (fun y : GKEK.Pos d => fderiv ℝ (logSpatial t q) y e) =
      (fun y => 3 / t ^ 2 * inner ℝ q e + (-2 / t) * inner ℝ y e) := by
    funext y
    exact logSpatial_p_deriv t q y e
  rw [hfirst]
  have hid : DifferentiableAt ℝ (fun y : GKEK.Pos d => y) p := differentiableAt_id
  have hc : DifferentiableAt ℝ (fun _ : GKEK.Pos d => (3 / t ^ 2 * inner ℝ q e)) p :=
    differentiableAt_const _
  have hi : DifferentiableAt ℝ (fun y : GKEK.Pos d => inner ℝ y e) p :=
    hid.inner ℝ (differentiableAt_const e)
  rw [fderiv_fun_add hc (hi.const_mul (-2 / t)), fderiv_const_mul hi]
  simp only [add_apply, smul_apply]
  rw [fderiv_inner_apply (𝕜 := ℝ) hid (differentiableAt_const e) e]
  simp [fderiv_const_apply]

private lemma expSpatial_p_first {d : ℕ} (t : ℝ) (q p e : GKEK.Pos d) :
    fderiv ℝ (expSpatial t q) p e =
      expSpatial t q p * (3 / t ^ 2 * inner ℝ q e + (-2 / t) * inner ℝ p e) := by
  change fderiv ℝ (fun y : GKEK.Pos d => Real.exp (logSpatial t q y)) p e = _
  have hid : DifferentiableAt ℝ (fun y : GKEK.Pos d => y) p := differentiableAt_id
  have hq : DifferentiableAt ℝ (fun _ : GKEK.Pos d => q) p := differentiableAt_const q
  have hcross := hq.inner ℝ hid
  have hnorm := hid.inner ℝ hid
  have hlog : DifferentiableAt ℝ (logSpatial t q) p := by
    change DifferentiableAt ℝ (fun y : GKEK.Pos d =>
      (-3 / t ^ 3) * inner ℝ q q + (3 / t ^ 2) * inner ℝ q y +
        (-1 / t) * inner ℝ y y) p
    exact ((differentiableAt_const _).add (hcross.const_mul (3 / t ^ 2))).add
      (hnorm.const_mul (-1 / t))
  rw [fderiv_exp hlog]
  simp only [smul_apply]
  rw [logSpatial_p_deriv]
  rfl

private lemma expSpatial_p_second {d : ℕ} (t : ℝ) (q p e : GKEK.Pos d) :
    fderiv ℝ (fun y => fderiv ℝ (expSpatial t q) y e) p e =
      expSpatial t q p * ((3 / t ^ 2 * inner ℝ q e + (-2 / t) * inner ℝ p e) ^ 2 -
        2 / t * inner ℝ e e) := by
  have hfirst : (fun y : GKEK.Pos d => fderiv ℝ (expSpatial t q) y e) =
      fun y => expSpatial t q y * (3 / t ^ 2 * inner ℝ q e + (-2 / t) * inner ℝ y e) := by
    funext y
    exact expSpatial_p_first t q y e
  rw [hfirst]
  have hL : DifferentiableAt ℝ (expSpatial t q) p := by
    have hlog : DifferentiableAt ℝ (logSpatial t q) p := by
      have hid : DifferentiableAt ℝ (fun y : GKEK.Pos d => y) p := differentiableAt_id
      have hq : DifferentiableAt ℝ (fun _ : GKEK.Pos d => q) p := differentiableAt_const q
      have hcross := hq.inner ℝ hid
      have hnorm := hid.inner ℝ hid
      change DifferentiableAt ℝ (fun y : GKEK.Pos d =>
        (-3 / t ^ 3) * inner ℝ q q + (3 / t ^ 2) * inner ℝ q y +
          (-1 / t) * inner ℝ y y) p
      exact ((differentiableAt_const _).add (hcross.const_mul (3 / t ^ 2))).add
        (hnorm.const_mul (-1 / t))
    change DifferentiableAt ℝ (fun y : GKEK.Pos d => Real.exp (logSpatial t q y)) p
    exact hlog.exp
  have hM : DifferentiableAt ℝ (fun y : GKEK.Pos d =>
      3 / t ^ 2 * inner ℝ q e + (-2 / t) * inner ℝ y e) p := by
    have hid : DifferentiableAt ℝ (fun y : GKEK.Pos d => y) p := differentiableAt_id
    have hi := hid.inner ℝ (differentiableAt_const e)
    exact (differentiableAt_const _).add (hi.const_mul (-2 / t))
  rw [fderiv_fun_mul hL hM]
  simp only [add_apply, smul_apply]
  rw [expSpatial_p_first t q p e]
  have hid : DifferentiableAt ℝ (fun y : GKEK.Pos d => y) p := differentiableAt_id
  have hi := hid.inner ℝ (differentiableAt_const e)
  rw [fderiv_fun_add (differentiableAt_const _) (hi.const_mul (-2 / t))]
  rw [fderiv_const_mul hi]
  simp only [add_apply, smul_apply]
  rw [fderiv_inner_apply (𝕜 := ℝ) hid (differentiableAt_const e) e]
  simp [fderiv_const_apply]
  ring

private lemma logSpatial_x_deriv {d : ℕ} (t : ℝ) (q p e : GKEK.Pos d) :
    fderiv ℝ (fun y => logSpatial t y p) q e =
      -6 / t ^ 3 * inner ℝ q e + 3 / t ^ 2 * inner ℝ p e := by
  change fderiv ℝ (fun y : GKEK.Pos d =>
      (-3 / t ^ 3) * inner ℝ y y + (3 / t ^ 2) * inner ℝ y p +
        (-1 / t) * inner ℝ p p) q e = _
  have hid : DifferentiableAt ℝ (fun y : GKEK.Pos d => y) q := differentiableAt_id
  have hp : DifferentiableAt ℝ (fun _ : GKEK.Pos d => p) q := differentiableAt_const p
  have hnorm : DifferentiableAt ℝ (fun y : GKEK.Pos d => inner ℝ y y) q := hid.inner ℝ hid
  have hcross : DifferentiableAt ℝ (fun y : GKEK.Pos d => inner ℝ y p) q := hid.inner ℝ hp
  have hA : DifferentiableAt ℝ (fun y : GKEK.Pos d =>
      (-3 / t ^ 3) * inner ℝ y y + (3 / t ^ 2) * inner ℝ y p) q := by fun_prop
  have hB : DifferentiableAt ℝ (fun _ : GKEK.Pos d => (-1 / t) * inner ℝ p p) q :=
    differentiableAt_const _
  rw [fderiv_fun_add hA hB]
  rw [fderiv_fun_add (hnorm.const_mul (-3 / t ^ 3)) (hcross.const_mul (3 / t ^ 2))]
  rw [fderiv_const_mul hnorm, fderiv_const_mul hcross, fderiv_const_apply]
  simp only [add_apply, smul_apply]
  rw [fderiv_inner_apply (𝕜 := ℝ) hid hid e, fderiv_inner_apply (𝕜 := ℝ) hid hp e]
  simp [real_inner_comm]
  ring

private lemma expSpatial_x_first {d : ℕ} (t : ℝ) (q p e : GKEK.Pos d) :
    fderiv ℝ (fun y => Real.exp (logSpatial t y p)) q e =
      Real.exp (logSpatial t q p) *
        (-6 / t ^ 3 * inner ℝ q e + 3 / t ^ 2 * inner ℝ p e) := by
  have hlog : DifferentiableAt ℝ (fun y : GKEK.Pos d => logSpatial t y p) q := by
    change DifferentiableAt ℝ (fun y : GKEK.Pos d =>
      (-3 / t ^ 3) * inner ℝ y y + (3 / t ^ 2) * inner ℝ y p +
        (-1 / t) * inner ℝ p p) q
    have hid : DifferentiableAt ℝ (fun y : GKEK.Pos d => y) q := differentiableAt_id
    have hp : DifferentiableAt ℝ (fun _ : GKEK.Pos d => p) q := differentiableAt_const p
    exact (((hid.inner ℝ hid).const_mul (-3 / t ^ 3)).add
      ((hid.inner ℝ hp).const_mul (3 / t ^ 2))).add (differentiableAt_const _)
  change fderiv ℝ (fun y : GKEK.Pos d => Real.exp (logSpatial t y p)) q e = _
  rw [fderiv_exp hlog]
  simp only [smul_apply]
  rw [logSpatial_x_deriv]
  rfl

private lemma expSpatial_contDiffAt {d : ℕ} (t : ℝ) (q p : GKEK.Pos d) :
    ContDiffAt ℝ 2 (expSpatial t q) p := by
  have hid : ContDiffAt ℝ 2 (fun y : GKEK.Pos d => y) p := contDiffAt_id
  have hq : ContDiffAt ℝ 2 (fun _ : GKEK.Pos d => q) p := contDiffAt_const
  have hcross : ContDiffAt ℝ 2 (fun y : GKEK.Pos d => inner ℝ q y) p :=
    ContDiffAt.inner ℝ hq hid
  have hnorm : ContDiffAt ℝ 2 (fun y : GKEK.Pos d => inner ℝ y y) p :=
    ContDiffAt.inner ℝ hid hid
  have hlog : ContDiffAt ℝ 2 (logSpatial t q) p := by
    change ContDiffAt ℝ 2 (fun y : GKEK.Pos d =>
      (-3 / t ^ 3) * inner ℝ q q + (3 / t ^ 2) * inner ℝ q y +
        (-1 / t) * inner ℝ y y) p
    exact ((contDiffAt_const).add (hcross.const_smul (3 / t ^ 2))).add
      (hnorm.const_smul (-1 / t))
  change ContDiffAt ℝ 2 (fun y : GKEK.Pos d => Real.exp (logSpatial t q y)) p
  exact hlog.exp

private lemma directional_second_as_iterated {d : ℕ} (f : GKEK.Pos d → ℝ)
    (hf : ContDiff ℝ 2 f) (p e : GKEK.Pos d) :
    fderiv ℝ (fun y => fderiv ℝ f y e) p e =
      fderiv ℝ (fderiv ℝ f) p e e := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) p := by
    have hcont : ContDiff ℝ 1 (fderiv ℝ f) :=
      (contDiff_succ_iff_fderiv (𝕜 := ℝ) (n := 1) (f := f)).mp
        (by
          convert hf using 1
          norm_num) |>.2.2
    exact (hcont.differentiable (by norm_num)) p
  have he : DifferentiableAt ℝ (fun _ : GKEK.Pos d => e) p := differentiableAt_const e
  rw [fderiv_clm_apply hdf he]
  simp

private lemma directional_second_as_iterated_at {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (p u : E)
    (hf : ContDiffAt ℝ 2 f p) :
    fderiv ℝ (fun y => fderiv ℝ f y u) p u =
      fderiv ℝ (fderiv ℝ f) p u u := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) p :=
    ((hf.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).differentiableAt (by norm_num))
  have hu : DifferentiableAt ℝ (fun _ : E => u) p := differentiableAt_const u
  rw [fderiv_clm_apply hdf hu]
  simp

private lemma deriv_affine_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → ℝ) (z u : E) (s : ℝ)
    (hf : DifferentiableAt ℝ f (z + s • u)) :
    deriv (fun r : ℝ => f (z + r • u)) s = fderiv ℝ f (z + s • u) u := by
  let L : ℝ →L[ℝ] E := (1 : ℝ →L[ℝ] ℝ).smulRight u
  have hsmul : HasFDerivAt (fun r : ℝ => r • u) L s := by
    exact (hasFDerivAt_id s).smul_const u
  have hline : HasFDerivAt (fun r : ℝ => z + r • u) L s := by
    have h := (hasFDerivAt_const z s).add hsmul
    convert h using 1
    simp only [zero_add]
  have hcomp := hf.hasFDerivAt.comp s hline
  have hderiv := hcomp.hasDerivAt.deriv
  change deriv (fun r : ℝ => f (z + r • u)) s = _ at hderiv
  simpa [Function.comp_def, L] using hderiv

private lemma directionalSecond_eq_line {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → ℝ) (z u : E)
    (hf : ContDiffAt ℝ 2 f z)
    (hline : ∀ᶠ s : ℝ in nhds 0, ContDiffAt ℝ 2 f (z + s • u)) :
    fderiv ℝ (fun y => fderiv ℝ f y u) z u =
      deriv (fun s => deriv (fun r : ℝ => f (z + r • u)) s) 0 := by
  let H : E → ℝ := fun y => fderiv ℝ f y u
  have hfirst : (fun s : ℝ => deriv (fun r => f (z + r • u)) s) =ᶠ[nhds 0]
      (fun s => H (z + s • u)) := by
    filter_upwards [hline] with s hs
    exact deriv_affine_comp f z u s (hs.differentiableAt (by norm_num))
  have hdf : ContDiffAt ℝ 1 (fderiv ℝ f) z :=
    hf.fderiv_right (m := (1 : ℕ∞)) (by norm_num)
  have hH : DifferentiableAt ℝ H z :=
    (hdf.differentiableAt (by norm_num)).clm_apply (differentiableAt_const u)
  have hH0 : DifferentiableAt ℝ H (z + (0 : ℝ) • u) := by simpa using hH
  calc
    fderiv ℝ H z u = deriv (fun s : ℝ => H (z + s • u)) 0 := by
      symm
      simpa only [zero_smul, add_zero] using deriv_affine_comp H z u 0 hH0
    _ = deriv (fun s : ℝ => deriv (fun r => f (z + r • u)) s) 0 := hfirst.deriv_eq.symm

private lemma logSpatial_backward_line {d : ℕ} (t : ℝ) (x v e : GKEK.Pos d)
    (s : ℝ) :
    logSpatial t (x + s • (t • e)) (v + s • e) =
      logSpatial t x v + s * (-3 / t ^ 2 * inner ℝ x e + 1 / t * inner ℝ v e) +
        s ^ 2 * (-1 / t * inner ℝ e e) := by
  simp only [logSpatial, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, real_inner_comm, starRingEnd_apply, star_trivial]
  field_simp
  ring

private lemma deriv_exp_quadratic_second (K A B C : ℝ) :
    deriv (fun s => deriv (fun r : ℝ => K * Real.exp (A + r * B + r ^ 2 * C)) s) 0 =
      K * Real.exp A * (B ^ 2 + 2 * C) := by
  have hpoly (s : ℝ) : HasDerivAt (fun r : ℝ => A + r * B + r ^ 2 * C)
      (B + 2 * s * C) s := by
    convert ((hasDerivAt_const s A).add
      ((hasDerivAt_id s).const_smul B)).add
      (((hasDerivAt_id s).pow 2).const_smul C) using 1
    · funext r
      simp [mul_comm]
    · simp [mul_comm]
  have hfirst (s : ℝ) : deriv (fun r : ℝ => K * Real.exp (A + r * B + r ^ 2 * C)) s =
      K * Real.exp (A + s * B + s ^ 2 * C) * (B + 2 * s * C) := by
    have hpd := (hpoly s).differentiableAt
    rw [deriv_const_mul K ((hpd.exp))]
    rw [deriv_exp hpd]
    rw [(hpoly s).deriv]
    ring
  have hEq : (fun s : ℝ => deriv (fun r => K * Real.exp
      (A + r * B + r ^ 2 * C)) s) =
      (fun s => K * Real.exp (A + s * B + s ^ 2 * C) * (B + 2 * s * C)) :=
    funext hfirst
  rw [hEq]
  have hpd0 := (hpoly 0).differentiableAt
  have hexp0 := hpd0.exp
  have hlin : DifferentiableAt ℝ (fun s : ℝ => B + 2 * s * C) 0 := by fun_prop
  change deriv ((fun s : ℝ => K * Real.exp (A + s * B + s ^ 2 * C)) *
      (fun s : ℝ => B + 2 * s * C)) 0 = _
  have hprod : DifferentiableAt ℝ
      (fun s : ℝ => K * Real.exp (A + s * B + s ^ 2 * C)) 0 := by fun_prop
  rw [deriv_mul hprod hlin]
  rw [deriv_const_mul K hexp0, deriv_exp hpd0, (hpoly 0).deriv]
  simp
  ring

private lemma logKernel_backward_square {d : ℕ} (t : ℝ) (x v : GKEK.Pos d) :
    ‖(-3 / t ^ 2) • x + (1 / t) • v‖ ^ 2 =
      9 / t ^ 4 * inner ℝ x x - 6 / t ^ 3 * inner ℝ x v +
        1 / t ^ 2 * inner ℝ v v := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    real_inner_comm, starRingEnd_apply, star_trivial]
  ring


private lemma laplacian_expSpatial {d : ℕ} (t : ℝ) (q p : GKEK.Pos d) :
    Δ (expSpatial t q) p =
      expSpatial t q p * (‖(3 / t ^ 2) • q + (-2 / t) • p‖ ^ 2 - 2 * (d : ℝ) / t) := by
  let b := stdOrthonormalBasis ℝ (GKEK.Pos d)
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  change (∑ i, iteratedFDeriv ℝ 2 (expSpatial t q) p ![b i, b i]) = _
  have hiter : (∑ i, iteratedFDeriv ℝ 2 (expSpatial t q) p ![b i, b i]) =
      ∑ i, fderiv ℝ (fun y => fderiv ℝ (expSpatial t q) y (b i)) p (b i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hf : ContDiff ℝ 2 (expSpatial t q) := by
      have hid : ContDiff ℝ 2 (fun y : GKEK.Pos d => y) := contDiff_id
      have hq : ContDiff ℝ 2 (fun _ : GKEK.Pos d => q) := contDiff_const
      have hcross : ContDiff ℝ 2 (fun y : GKEK.Pos d => inner ℝ q y) :=
        ContDiff.inner ℝ hq hid
      have hnorm : ContDiff ℝ 2 (fun y : GKEK.Pos d => inner ℝ y y) :=
        ContDiff.inner ℝ hid hid
      change ContDiff ℝ 2 (fun y : GKEK.Pos d =>
        Real.exp ((-3 / t ^ 3) * inner ℝ q q + (3 / t ^ 2) * inner ℝ q y +
          (-1 / t) * inner ℝ y y))
      apply ContDiff.exp
      change ContDiff ℝ 2 (fun y : GKEK.Pos d =>
        (-3 / t ^ 3) * inner ℝ q q + (3 / t ^ 2) * inner ℝ q y +
          (-1 / t) * inner ℝ y y)
      have hc : ContDiff ℝ 2 (fun _ : GKEK.Pos d => (-3 / t ^ 3) * inner ℝ q q) :=
        contDiff_const
      have hs : ContDiff ℝ 2 (fun _ : GKEK.Pos d => (3 / t ^ 2 : ℝ)) := contDiff_const
      have ht : ContDiff ℝ 2 (fun _ : GKEK.Pos d => (-1 / t : ℝ)) := contDiff_const
      have hcrossMul : ContDiff ℝ 2 (fun y : GKEK.Pos d => (3 / t ^ 2) * inner ℝ q y) :=
        hs.mul hcross
      have hnormMul : ContDiff ℝ 2 (fun y : GKEK.Pos d => (-1 / t) * inner ℝ y y) :=
        ht.mul hnorm
      exact (hc.add hcrossMul).add hnormMul
    rw [iteratedFDeriv_two_apply]
    exact (directional_second_as_iterated _ hf p (b i)).symm
  rw [hiter]
  simp_rw [expSpatial_p_second]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  have hsq : (∑ i, (3 / t ^ 2 * inner ℝ q (b i) + (-2 / t) * inner ℝ p (b i)) ^ 2) =
      ‖(3 / t ^ 2) • q + (-2 / t) • p‖ ^ 2 := by
    have hterm (i : Fin (Module.finrank ℝ (GKEK.Pos d))) :
        3 / t ^ 2 * inner ℝ q (b i) + (-2 / t) * inner ℝ p (b i) =
          inner ℝ (b i) ((3 / t ^ 2) • q + (-2 / t) • p) := by
      simp [real_inner_comm, inner_add_right, inner_smul_right]
    rw [Finset.sum_congr rfl (fun i hi => by rw [hterm i])]
    exact b.sum_sq_inner_right _
  rw [hsq]
  have hnorm (i : Fin (Module.finrank ℝ (GKEK.Pos d))) : inner ℝ (b i) (b i) = 1 :=
    b.inner_eq_one i
  have htrace : (∑ i : Fin (Module.finrank ℝ (GKEK.Pos d)), (2 / t) * inner ℝ (b i) (b i)) =
      2 * (d : ℝ) / t := by
    simp_rw [hnorm]
    simp [GKEK.Pos, finrank_euclideanSpace, Finset.sum_const]
    ring
  rw [htrace]

private noncomputable def kernelAmplitude (d : ℕ) (t : ℝ) : ℝ :=
  Real.rpow (3 / (4 * Real.pi ^ 2 * t ^ 4)) ((d : ℝ) / 2)

private lemma kernelAmplitude_deriv {d : ℕ} {t : ℝ} (ht : 0 < t) :
    deriv (kernelAmplitude d) t = kernelAmplitude d t * (-2 * (d : ℝ) / t) := by
  let a : ℝ → ℝ := fun s => 3 * (4 * Real.pi ^ 2 * s ^ 4)⁻¹
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hden : (fun s : ℝ => 4 * Real.pi ^ 2 * s ^ 4) t ≠ 0 := by positivity
  have hdenDeriv : HasDerivAt (fun s : ℝ => 4 * Real.pi ^ 2 * s ^ 4)
      (4 * Real.pi ^ 2 * (4 * t ^ 3)) t := by
    convert (hasDerivAt_const t (4 * Real.pi ^ 2 : ℝ)).mul ((hasDerivAt_id t).pow 4)
      using 1
    · funext s
      simp [Function.id_def]
    · norm_num
  have hbaseDeriv : HasDerivAt a
      (3 * (-( (4 * Real.pi ^ 2 * t ^ 4) ^ 2)⁻¹ * (4 * Real.pi ^ 2 * (4 * t ^ 3)))) t := by
    have h := (hasDerivAt_const t (3 : ℝ)).mul (hdenDeriv.inv hden)
    convert h using 1
    · field_simp
      ring
  have ha : HasDerivAt a ((-4 / t) * a t) t := by
    convert hbaseDeriv using 1
    dsimp [a]
    field_simp
  have hpow := (Real.hasDerivAt_rpow_const (x := a t) (p := (d : ℝ) / 2)
      (Or.inl (show a t ≠ 0 by dsimp [a]; positivity))).comp t ha
  change deriv ((fun s : ℝ => s ^ ((d : ℝ) / 2)) ∘ a) t = _
  rw [hpow.deriv]
  dsimp [kernelAmplitude]
  have haeq : a t = 3 / (4 * Real.pi ^ 2 * t ^ 4) := by
    dsimp [a]
    field_simp
  rw [← haeq]
  rw [Real.rpow_sub_one (show a t ≠ 0 by dsimp [a]; positivity)]
  field_simp [show a t ≠ 0 by dsimp [a]; positivity]
  norm_num
  ring

private lemma logSpatial_t_deriv {d : ℕ} {t : ℝ} (ht : t ≠ 0) (q p : GKEK.Pos d) :
    deriv (fun s => logSpatial s q p) t =
      9 / t ^ 4 * inner ℝ q q - 6 / t ^ 3 * inner ℝ q p +
        1 / t ^ 2 * inner ℝ p p := by
  have heq : (fun s : ℝ => logSpatial s q p) =
      fun s => -3 * inner ℝ q q * (s⁻¹) ^ 3 +
        3 * inner ℝ q p * (s⁻¹) ^ 2 - inner ℝ p p * s⁻¹ := by
    funext s
    simp [logSpatial, div_eq_mul_inv]
    ring
  rw [heq]
  change deriv (((fun s : ℝ => -3 * inner ℝ q q * (s⁻¹) ^ 3) +
      (fun s => 3 * inner ℝ q p * (s⁻¹) ^ 2)) -
      (fun s => inner ℝ p p * s⁻¹)) t = _
  have hA : DifferentiableAt ℝ (fun s : ℝ => -3 * inner ℝ q q * (s⁻¹) ^ 3) t := by fun_prop
  have hB : DifferentiableAt ℝ (fun s : ℝ => 3 * inner ℝ q p * (s⁻¹) ^ 2) t := by fun_prop
  have hC : DifferentiableAt ℝ (fun s : ℝ => inner ℝ p p * s⁻¹) t := by fun_prop
  rw [deriv_sub (hA.add hB) hC, deriv_add hA hB]
  rw [deriv_const_mul_field, deriv_const_mul_field, deriv_const_mul_field]
  have hpow3 : deriv (fun s : ℝ => s⁻¹ ^ 3) t =
      3 * (t⁻¹) ^ (3 - 1) * deriv Inv.inv t := by
    exact deriv_pow (differentiableAt_inv ht) 3
  have hpow2 : deriv (fun s : ℝ => s⁻¹ ^ 2) t =
      2 * (t⁻¹) ^ (2 - 1) * deriv Inv.inv t := by
    exact deriv_pow (differentiableAt_inv ht) 2
  rw [hpow3, hpow2, deriv_inv]
  simp_rw [inv_pow]
  field_simp [ht]
  ring

private lemma sourceExponent_eq_logSpatial {d : ℕ} {t : ℝ} (ht : 0 < t) (x v : GKEK.Pos d) :
    -(3 * ‖x - (t / 2) • v‖ ^ 2 / t ^ 3 + ‖v‖ ^ 2 / (4 * t)) =
      logSpatial t x v := by
  rw [← real_inner_self_eq_norm_sq (x - (t / 2) • v),
    ← real_inner_self_eq_norm_sq v]
  simp only [logSpatial, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, real_inner_comm]
  simp only [starRingEnd_apply]
  simp only [star_trivial]
  field_simp [ne_of_gt ht]
  ring

private lemma retardedKernel_eq_formula {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x v : GKEK.Pos d) :
    GKEK.Internal.Regularity.retardedKernel t (GKEK.Phase.mk x v) =
      kernelAmplitude d t * Real.exp (logSpatial t x v) := by
  simp [GKEK.Internal.Regularity.retardedKernel, ht, sourceExponent_eq_logSpatial ht,
    GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk, kernelAmplitude]

private noncomputable def kernelFormula {d : ℕ} (w : ℝ × GKEK.Phase d) : ℝ :=
  kernelAmplitude d w.1 * Real.exp (logSpatial w.1 w.2.q w.2.p)

private lemma kernelFormula_contDiffAt {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x v : GKEK.Pos d) :
    ContDiffAt ℝ 2 (kernelFormula (d := d)) (t, GKEK.Phase.mk x v) := by
  let z : ℝ × GKEK.Phase d := (t, GKEK.Phase.mk x v)
  have htcoord : ContDiffAt ℝ 2 (fun w : ℝ × GKEK.Phase d => w.1) z := contDiffAt_fst
  have hphase : ContDiffAt ℝ 2 (fun w : ℝ × GKEK.Phase d => w.2) z := contDiffAt_snd
  have hphaseProd : ContDiffAt ℝ 2 (fun w : ℝ × GKEK.Phase d => WithLp.ofLp w.2) z := by
    exact WithLp.contDiff_ofLp.contDiffAt.comp z hphase
  have hxcoord : ContDiffAt ℝ 2 (fun w : ℝ × GKEK.Phase d => w.2.q) z := by
    exact hphaseProd.fst
  have hvcoord : ContDiffAt ℝ 2 (fun w : ℝ × GKEK.Phase d => w.2.p) z := by
    exact hphaseProd.snd
  have htne : z.1 ≠ 0 := ne_of_gt ht
  have htimeInv : ContDiffAt ℝ 2 (fun w : ℝ × GKEK.Phase d => w.1⁻¹) z :=
    htcoord.inv htne
  have htimeInv2 : ContDiffAt ℝ 2 (fun w : ℝ × GKEK.Phase d => (w.1 ^ 2)⁻¹) z := by
    apply (htcoord.pow 2).inv
    exact pow_ne_zero 2 htne
  have htimeInv3 : ContDiffAt ℝ 2 (fun w : ℝ × GKEK.Phase d => (w.1 ^ 3)⁻¹) z := by
    apply (htcoord.pow 3).inv
    exact pow_ne_zero 3 htne
  have hxx : ContDiffAt ℝ 2 (fun w : ℝ × GKEK.Phase d => inner ℝ (w.2.q) (w.2.q)) z :=
    ContDiffAt.inner ℝ hxcoord hxcoord
  have hxv : ContDiffAt ℝ 2 (fun w : ℝ × GKEK.Phase d => inner ℝ (w.2.q) (w.2.p)) z :=
    ContDiffAt.inner ℝ hxcoord hvcoord
  have hvv : ContDiffAt ℝ 2 (fun w : ℝ × GKEK.Phase d => inner ℝ (w.2.p) (w.2.p)) z :=
    ContDiffAt.inner ℝ hvcoord hvcoord
  have hc3 : ContDiffAt ℝ 2 (fun w : ℝ × GKEK.Phase d => -3 * (w.1 ^ 3)⁻¹) z := by
    have h : ContDiffAt ℝ 2 (fun w : ℝ × GKEK.Phase d => (-3) • (w.1 ^ 3)⁻¹) z :=
      ContDiffAt.const_smul (-3) htimeInv3
    simpa [smul_eq_mul] using h
  have hc2 : ContDiffAt ℝ 2 (fun w : ℝ × GKEK.Phase d => 3 * (w.1 ^ 2)⁻¹) z := by
    have h : ContDiffAt ℝ 2 (fun w : ℝ × GKEK.Phase d => 3 • (w.1 ^ 2)⁻¹) z :=
      ContDiffAt.const_smul 3 htimeInv2
    simpa [smul_eq_mul] using h
  have hc1 : ContDiffAt ℝ 2 (fun w : ℝ × GKEK.Phase d => -1 * w.1⁻¹) z := by
    have h : ContDiffAt ℝ 2 (fun w : ℝ × GKEK.Phase d => (-1) • w.1⁻¹) z :=
      ContDiffAt.const_smul (-1) htimeInv
    simpa [smul_eq_mul] using h
  have hlog : ContDiffAt ℝ 2 (fun w : ℝ × GKEK.Phase d =>
      (-3 / w.1 ^ 3) * inner ℝ (w.2.q) (w.2.q) +
        (3 / w.1 ^ 2) * inner ℝ (w.2.q) (w.2.p) +
          (-1 / w.1) * inner ℝ (w.2.p) (w.2.p)) z := by
    change ContDiffAt ℝ 2
      (fun w : ℝ × GKEK.Phase d =>
        (-3 * (w.1 ^ 3)⁻¹) * inner ℝ (w.2.q) (w.2.q) +
          (3 * (w.1 ^ 2)⁻¹) * inner ℝ (w.2.q) (w.2.p) +
            (-1 * w.1⁻¹) * inner ℝ (w.2.p) (w.2.p)) z
    exact ((hc3.mul hxx).add (hc2.mul hxv)).add (hc1.mul hvv)
  have hampBase : ContDiffAt ℝ 2 (fun w : ℝ × GKEK.Phase d =>
      3 / (4 * Real.pi ^ 2 * w.1 ^ 4)) z := by
    have hden : ContDiffAt ℝ 2
        (fun w : ℝ × GKEK.Phase d => 4 * Real.pi ^ 2 * w.1 ^ 4) z := by
      have h : ContDiffAt ℝ 2 (fun w => (4 * Real.pi ^ 2) • w.1 ^ 4) z :=
        ContDiffAt.const_smul (4 * Real.pi ^ 2) (htcoord.pow 4)
      simpa [smul_eq_mul, mul_assoc] using h
    have hdenne : (fun w : ℝ × GKEK.Phase d => 4 * Real.pi ^ 2 * w.1 ^ 4) z ≠ 0 := by
      dsimp [z]
      positivity
    exact contDiffAt_const.div hden hdenne
  have hamp : ContDiffAt ℝ 2 (fun w : ℝ × GKEK.Phase d =>
      kernelAmplitude d w.1) z := by
    change ContDiffAt ℝ 2 (fun w : ℝ × GKEK.Phase d =>
      (fun s : ℝ => s ^ ((d : ℝ) / 2)) (3 / (4 * Real.pi ^ 2 * w.1 ^ 4))) z
    exact hampBase.rpow_const_of_ne (by
      dsimp [z]
      positivity)
  have hexp : ContDiffAt ℝ 2 (fun w : ℝ × GKEK.Phase d =>
      Real.exp (logSpatial w.1 w.2.q w.2.p)) z := by
    change ContDiffAt ℝ 2 (fun w : ℝ × GKEK.Phase d =>
      Real.exp ((-3 / w.1 ^ 3) * inner ℝ (w.2.q) (w.2.q) +
        (3 / w.1 ^ 2) * inner ℝ (w.2.q) (w.2.p) +
          (-1 / w.1) * inner ℝ (w.2.p) (w.2.p))) z
    exact hlog.exp
  change ContDiffAt ℝ 2 (fun w : ℝ × GKEK.Phase d =>
    (kernelAmplitude d w.1) * Real.exp (logSpatial w.1 w.2.q w.2.p)) z
  exact hamp.mul hexp

private lemma kernel_eq_formula_eventually {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x v : GKEK.Pos d) :
    (fun w : ℝ × GKEK.Phase d =>
      GKEK.Internal.Regularity.retardedKernel w.1 w.2) =ᶠ[nhds (t, GKEK.Phase.mk x v)]
        kernelFormula := by
  let z : ℝ × GKEK.Phase d := (t, GKEK.Phase.mk x v)
  have hpos : {w : ℝ × GKEK.Phase d | 0 < w.1} ∈ nhds z :=
    continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds ht)
  filter_upwards [hpos] with w hw
  have hphase : GKEK.Phase.mk w.2.q w.2.p = w.2 := by
    apply (WithLp.ext_iff 2).mpr
    simp only [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_toLp]
  rw [← hphase]
  simpa [kernelFormula] using retardedKernel_eq_formula hw w.2.q w.2.p

private lemma kernelFormula_backwardDirection {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x v e : GKEK.Pos d) :
    fderiv ℝ (fun y => fderiv ℝ (kernelFormula (d := d)) y
        (0, GKEK.Phase.mk (t • e) e)) (t, GKEK.Phase.mk x v)
        (0, GKEK.Phase.mk (t • e) e) =
      kernelAmplitude d t * Real.exp (logSpatial t x v) *
        ((-3 / t ^ 2 * inner ℝ x e + 1 / t * inner ℝ v e) ^ 2 -
          2 / t * inner ℝ e e) := by
  let z : ℝ × GKEK.Phase d := (t, GKEK.Phase.mk x v)
  let u : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk (t • e) e)
  have hz : ContDiffAt ℝ 2 (kernelFormula (d := d)) z := by
    exact kernelFormula_contDiffAt ht x v
  have hline : ∀ᶠ s : ℝ in nhds 0,
      ContDiffAt ℝ 2 (kernelFormula (d := d)) (z + s • u) := by
    filter_upwards with s
    have htime : (z + s • u).1 = t := by simp [z, u]
    have hphase : GKEK.Phase.mk (z + s • u).2.q (z + s • u).2.p = (z + s • u).2 := by
      apply (WithLp.ext_iff 2).mpr
      simp [z, u, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
    have hpoint : (t, GKEK.Phase.mk (z + s • u).2.q (z + s • u).2.p) = z + s • u := by
      exact Prod.ext htime.symm hphase
    exact hpoint ▸ kernelFormula_contDiffAt (d := d) ht (z + s • u).2.q (z + s • u).2.p
  have hpath : (fun s : ℝ => kernelFormula (z + s • u)) =
      (fun s => kernelAmplitude d t * Real.exp
        (logSpatial t (x + s • (t • e)) (v + s • e))) := by
    funext s
    simp [kernelFormula, z, u, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  rw [directionalSecond_eq_line (kernelFormula (d := d)) z u hz hline]
  rw [hpath]
  have hlogline (s : ℝ) : logSpatial t (x + s • t • e) (v + s • e) =
      logSpatial t x v + s * (-3 / t ^ 2 * inner ℝ x e + 1 / t * inner ℝ v e) +
        s ^ 2 * (-1 / t * inner ℝ e e) := by
    simpa [smul_smul] using logSpatial_backward_line t x v e s
  simp_rw [hlogline]
  convert deriv_exp_quadratic_second (kernelAmplitude d t)
    (logSpatial t x v) (-3 / t ^ 2 * inner ℝ x e + 1 / t * inner ℝ v e)
    (-1 / t * inner ℝ e e) using 1
  ring

private lemma kernelLine_deriv {d : ℕ} {t : ℝ} (ht : 0 < t) (x v : GKEK.Pos d) :
    deriv (fun s => kernelAmplitude d s * Real.exp (logSpatial s x v)) t =
      kernelAmplitude d t * Real.exp (logSpatial t x v) *
        (-2 * (d : ℝ) / t + 9 / t ^ 4 * inner ℝ x x -
          6 / t ^ 3 * inner ℝ x v + 1 / t ^ 2 * inner ℝ v v) := by
  have hden : ContDiffAt ℝ 1 (fun s : ℝ => 4 * Real.pi ^ 2 * s ^ 4) t := by
    exact contDiffAt_const.mul (contDiffAt_id.pow 4)
  have hbase : ContDiffAt ℝ 1 (fun s : ℝ => 3 / (4 * Real.pi ^ 2 * s ^ 4)) t :=
    contDiffAt_const.div hden (by positivity)
  have hamp : ContDiffAt ℝ 1 (kernelAmplitude d) t := by
    change ContDiffAt ℝ 1 (fun s : ℝ =>
      (fun y : ℝ => y ^ ((d : ℝ) / 2)) (3 / (4 * Real.pi ^ 2 * s ^ 4))) t
    exact hbase.rpow_const_of_ne (by positivity)
  have hampDiff : DifferentiableAt ℝ (kernelAmplitude d) t := hamp.differentiableAt (by norm_num)
  have htne : t ≠ 0 := ne_of_gt ht
  have htne2 : t ^ 2 ≠ 0 := pow_ne_zero 2 htne
  have htne3 : t ^ 3 ≠ 0 := pow_ne_zero 3 htne
  have hlog : DifferentiableAt ℝ (fun s : ℝ => logSpatial s x v) t := by
    unfold logSpatial
    fun_prop
  have hexp : DifferentiableAt ℝ (fun s : ℝ => Real.exp (logSpatial s x v)) t := hlog.exp
  change deriv (kernelAmplitude d * (fun s : ℝ => Real.exp (logSpatial s x v))) t = _
  rw [deriv_mul hampDiff hexp]
  rw [kernelAmplitude_deriv ht, deriv_exp hlog, logSpatial_t_deriv htne]
  ring

private lemma logKernel_square {d : ℕ} (t : ℝ) (x v : GKEK.Pos d) :
    ‖(3 / t ^ 2) • x + (-2 / t) • v‖ ^ 2 =
      9 / t ^ 4 * inner ℝ x x - 12 / t ^ 3 * inner ℝ x v +
        4 / t ^ 2 * inner ℝ v v := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    real_inner_comm, starRingEnd_apply, star_trivial]
  ring

private lemma kernelTransportIdentity {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x v : GKEK.Pos d) :
    GKEK.kineticTransport (fun w : ℝ × GKEK.Phase d =>
      GKEK.Internal.Regularity.retardedKernel w.1 w.2) (t, GKEK.Phase.mk x v) -
      GKEK.lapP (fun w : ℝ × GKEK.Phase d =>
        GKEK.Internal.Regularity.retardedKernel w.1 w.2) (t, GKEK.Phase.mk x v) = 0 := by
  let G : ℝ × GKEK.Phase d → ℝ := fun w =>
    GKEK.Internal.Regularity.retardedKernel w.1 w.2
  have htime : (fun s : ℝ => G (s, GKEK.Phase.mk x v)) =ᶠ[nhds t]
      (fun s => kernelAmplitude d s * Real.exp (logSpatial s x v)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact retardedKernel_eq_formula hs x v
  have hdt : GKEK.dT G (t, GKEK.Phase.mk x v) =
      kernelAmplitude d t * Real.exp (logSpatial t x v) *
        (-2 * (d : ℝ) / t + 9 / t ^ 4 * inner ℝ x x -
          6 / t ^ 3 * inner ℝ x v + 1 / t ^ 2 * inner ℝ v v) := by
    change deriv (fun s : ℝ => G (s, GKEK.Phase.mk x v)) t = _
    rw [htime.deriv_eq, kernelLine_deriv ht x v]
  have hgrad : inner ℝ v (GKEK.gradQ G (t, GKEK.Phase.mk x v)) =
      kernelAmplitude d t * Real.exp (logSpatial t x v) *
        (-6 / t ^ 3 * inner ℝ x v + 3 / t ^ 2 * inner ℝ v v) := by
    unfold GKEK.gradQ
    simp only [GKEK.Phase.p, GKEK.Phase.q, GKEK.Phase.mk, WithLp.ofLp_toLp]
    rw [inner_gradient_right]
    simp only [starRingEnd_apply, star_trivial]
    have hslice : (fun y : GKEK.Pos d => G (t, GKEK.Phase.mk y v)) =
        (fun y => kernelAmplitude d t * Real.exp (logSpatial t y v)) := by
      funext y
      exact retardedKernel_eq_formula ht y v
    simp only [GKEK.Phase.mk] at hslice
    rw [hslice]
    have hid : DifferentiableAt ℝ (fun y : GKEK.Pos d => y) x := differentiableAt_id
    have hvconst : DifferentiableAt ℝ (fun _ : GKEK.Pos d => v) x := differentiableAt_const v
    have hnorm : DifferentiableAt ℝ (fun y : GKEK.Pos d => inner ℝ y y) x := hid.inner ℝ hid
    have hcross : DifferentiableAt ℝ (fun y : GKEK.Pos d => inner ℝ y v) x :=
      hid.inner ℝ hvconst
    have hlog : DifferentiableAt ℝ (fun y : GKEK.Pos d => logSpatial t y v) x := by
      change DifferentiableAt ℝ (fun y : GKEK.Pos d =>
        (-3 / t ^ 3) * inner ℝ y y + (3 / t ^ 2) * inner ℝ y v +
          (-1 / t) * inner ℝ v v) x
      exact ((hnorm.const_mul (-3 / t ^ 3)).add (hcross.const_mul (3 / t ^ 2))).add
        (differentiableAt_const _)
    have hexp : DifferentiableAt ℝ (fun y : GKEK.Pos d => Real.exp (logSpatial t y v)) x := hlog.exp
    rw [fderiv_const_mul hexp (kernelAmplitude d t)]
    simp only [smul_apply]
    rw [expSpatial_x_first]
    simp [smul_eq_mul]
    ring
  have hlap : GKEK.lapP G (t, GKEK.Phase.mk x v) =
      kernelAmplitude d t * Real.exp (logSpatial t x v) *
        (‖(3 / t ^ 2) • x + (-2 / t) • v‖ ^ 2 - 2 * (d : ℝ) / t) := by
    unfold GKEK.lapP
    simp only [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_toLp]
    change Δ (fun p : GKEK.Pos d => G (t, GKEK.Phase.mk x p)) v = _
    have hslice : (fun p : GKEK.Pos d => G (t, GKEK.Phase.mk x p)) =
        (fun p => kernelAmplitude d t * expSpatial t x p) := by
      funext p
      exact retardedKernel_eq_formula ht x p
    rw [hslice]
    change Δ (kernelAmplitude d t • expSpatial t x) v = _
    rw [laplacian_smul (kernelAmplitude d t) (expSpatial_contDiffAt t x v),
      laplacian_expSpatial]
    simp [smul_eq_mul, expSpatial]
    ring
  change GKEK.kineticTransport G (t, GKEK.Phase.mk x v) -
      GKEK.lapP G (t, GKEK.Phase.mk x v) = 0
  unfold GKEK.kineticTransport
  change GKEK.dT G (t, GKEK.Phase.mk x v) +
      inner ℝ v (GKEK.gradQ G (t, GKEK.Phase.mk x v)) -
        GKEK.lapP G (t, GKEK.Phase.mk x v) = 0
  rw [hdt, hgrad, hlap, logKernel_square]
  ring

/-- Supporting output for the differential identities step in the proof of the Kolmogorov kernel
identities and norms: the positive-time kernel is `C^2` and satisfies the kinetic transport
equation. -/
theorem kernelRegularityAndTransport {d : ℕ} (t : ℝ) (ht : 0 < t) (x v : GKEK.Pos d) :
    let z : ℝ × GKEK.Phase d := (t, GKEK.Phase.mk x v)
    let G : ℝ × GKEK.Phase d → ℝ := fun w => GKEK.Internal.Regularity.retardedKernel w.1 w.2
    ContDiffAt ℝ 2 G z ∧ GKEK.kineticTransport G z - GKEK.lapP G z = 0 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · let z : ℝ × GKEK.Phase d := (t, GKEK.Phase.mk x v)
    have hlocal : (fun w : ℝ × GKEK.Phase d =>
        GKEK.Internal.Regularity.retardedKernel w.1 w.2) =ᶠ[nhds z] kernelFormula :=
      kernel_eq_formula_eventually ht x v
    exact (kernelFormula_contDiffAt ht x v).congr_of_eventuallyEq hlocal
  · exact kernelTransportIdentity ht x v

private lemma kernelBackwardIdentity {d : ℕ} (t : ℝ) (ht : 0 < t)
    (x v : GKEK.Pos d) :
    let z : ℝ × GKEK.Phase d := (t, GKEK.Phase.mk x v)
    let G : ℝ × GKEK.Phase d → ℝ := fun w =>
      GKEK.Internal.Regularity.retardedKernel w.1 w.2
    GKEK.dT G z -
      ∑ i : Fin d,
        fderiv ℝ
          (fun y : ℝ × GKEK.Phase d =>
            fderiv ℝ G y
              (0, GKEK.Phase.mk
                (z.1 • EuclideanSpace.single i 1) (EuclideanSpace.single i 1)))
          z
          (0, GKEK.Phase.mk
            (z.1 • EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) = 0 := by
  dsimp only
  let z : ℝ × GKEK.Phase d := (t, GKEK.Phase.mk x v)
  let G : ℝ × GKEK.Phase d → ℝ := fun w =>
    GKEK.Internal.Regularity.retardedKernel w.1 w.2
  let c : ℝ := kernelAmplitude d t * Real.exp (logSpatial t x v)
  have hregular : ContDiffAt ℝ 2 G z := by
    simpa [G, z] using (kernelRegularityAndTransport t ht x v).1
  have hlocal : G =ᶠ[nhds z] kernelFormula := by
    exact kernel_eq_formula_eventually ht x v
  have hsecond : fderiv ℝ (fderiv ℝ G) z =
      fderiv ℝ (fderiv ℝ (kernelFormula (d := d))) z := by
    exact hlocal.fderiv.fderiv_eq
  have htime : (fun s : ℝ => G (s, GKEK.Phase.mk x v)) =ᶠ[nhds t]
      (fun s => kernelAmplitude d s * Real.exp (logSpatial s x v)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact retardedKernel_eq_formula hs x v
  have hdt : GKEK.dT G z =
      c * (-2 * (d : ℝ) / t + 9 / t ^ 4 * inner ℝ x x -
        6 / t ^ 3 * inner ℝ x v + 1 / t ^ 2 * inner ℝ v v) := by
    change deriv (fun s : ℝ => G (s, GKEK.Phase.mk x v)) t = _
    rw [htime.deriv_eq, kernelLine_deriv ht x v]
  have hdirection (i : Fin d) :
      fderiv ℝ
          (fun y : ℝ × GKEK.Phase d =>
            fderiv ℝ G y
              (0, GKEK.Phase.mk (t • EuclideanSpace.single i (1 : ℝ))
                (EuclideanSpace.single i (1 : ℝ))))
          z
          (0, GKEK.Phase.mk (t • EuclideanSpace.single i (1 : ℝ))
            (EuclideanSpace.single i (1 : ℝ))) =
        c * ((-3 / t ^ 2 * inner ℝ x (EuclideanSpace.single i (1 : ℝ)) +
          1 / t * inner ℝ v (EuclideanSpace.single i (1 : ℝ))) ^ 2 -
          2 / t * inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))) := by
    let e : GKEK.Pos d := EuclideanSpace.single i (1 : ℝ)
    let u : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk (t • e) e)
    calc
      _ = fderiv ℝ (fun y => fderiv ℝ G y u) z u := by rfl
      _ = fderiv ℝ (fderiv ℝ G) z u u :=
        directional_second_as_iterated_at G z u hregular
      _ = fderiv ℝ (fderiv ℝ (kernelFormula (d := d))) z u u := by
        exact congrArg (fun H : (ℝ × GKEK.Phase d) →L[ℝ]
            ((ℝ × GKEK.Phase d) →L[ℝ] ℝ) => H u u) hsecond
      _ = fderiv ℝ
            (fun y => fderiv ℝ (kernelFormula (d := d)) y u) z u :=
        (directional_second_as_iterated_at (kernelFormula (d := d)) z u
          (kernelFormula_contDiffAt ht x v)).symm
      _ = c * ((-3 / t ^ 2 * inner ℝ x e + 1 / t * inner ℝ v e) ^ 2 -
          2 / t * inner ℝ e e) := by
        simpa [c, z, u, e] using kernelFormula_backwardDirection ht x v e
    
  let b : OrthonormalBasis (Fin d) ℝ (GKEK.Pos d) :=
    EuclideanSpace.basisFun (Fin d) ℝ
  have hb (i : Fin d) : EuclideanSpace.single i (1 : ℝ) = b i := by
    simp [b, EuclideanSpace.basisFun_apply]
  have hnormSum :
      (∑ i : Fin d,
        (-3 / t ^ 2 * inner ℝ x (EuclideanSpace.single i (1 : ℝ)) +
          1 / t * inner ℝ v (EuclideanSpace.single i (1 : ℝ))) ^ 2) =
        ‖(-3 / t ^ 2) • x + (1 / t) • v‖ ^ 2 := by
    calc
      _ = ∑ i : Fin d,
          inner ℝ (b i) ((-3 / t ^ 2) • x + (1 / t) • v) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hb i]
        have hcoeff :
            -3 / t ^ 2 * inner ℝ x (b i) + 1 / t * inner ℝ v (b i) =
              inner ℝ (b i) ((-3 / t ^ 2) • x + (1 / t) • v) := by
          simp [real_inner_comm, inner_add_right, inner_smul_right]
        rw [hcoeff]
      _ = ‖(-3 / t ^ 2) • x + (1 / t) • v‖ ^ 2 := b.sum_sq_inner_right _
  have htrace :
      (∑ i : Fin d, inner ℝ (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ))) = (d : ℝ) := by
    calc
      _ = ∑ i : Fin d, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hb i]
        exact b.inner_eq_one i
      _ = (d : ℝ) := by simp
  have hfactor :
      (∑ i : Fin d, c * (2 / t * inner ℝ (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)))) =
        c * ((2 / t) * ∑ i : Fin d, inner ℝ (EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ))) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hsum :
      (∑ i : Fin d,
        fderiv ℝ
          (fun y : ℝ × GKEK.Phase d =>
            fderiv ℝ G y
              (0, GKEK.Phase.mk (t • EuclideanSpace.single i (1 : ℝ))
                (EuclideanSpace.single i (1 : ℝ))))
          z
          (0, GKEK.Phase.mk (t • EuclideanSpace.single i (1 : ℝ))
            (EuclideanSpace.single i (1 : ℝ)))) =
        c * (‖(-3 / t ^ 2) • x + (1 / t) • v‖ ^ 2 - 2 * (d : ℝ) / t) := by
    calc
      _ = ∑ i : Fin d, c *
          ((-3 / t ^ 2 * inner ℝ x (EuclideanSpace.single i (1 : ℝ)) +
            1 / t * inner ℝ v (EuclideanSpace.single i (1 : ℝ))) ^ 2 -
            2 / t * inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hdirection i
      _ = (∑ i : Fin d, c *
          (-3 / t ^ 2 * inner ℝ x (EuclideanSpace.single i (1 : ℝ)) +
            1 / t * inner ℝ v (EuclideanSpace.single i (1 : ℝ))) ^ 2) -
          (∑ i : Fin d, c * (2 / t * inner ℝ (EuclideanSpace.single i (1 : ℝ))
            (EuclideanSpace.single i (1 : ℝ)))) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = c * (∑ i : Fin d,
          (-3 / t ^ 2 * inner ℝ x (EuclideanSpace.single i (1 : ℝ)) +
            1 / t * inner ℝ v (EuclideanSpace.single i (1 : ℝ))) ^ 2) -
          c * ((2 / t) * ∑ i : Fin d, inner ℝ (EuclideanSpace.single i (1 : ℝ))
            (EuclideanSpace.single i (1 : ℝ))) := by
        rw [← Finset.mul_sum]
        rw [hfactor]
      _ = c * (‖(-3 / t ^ 2) • x + (1 / t) • v‖ ^ 2 -
          2 * (d : ℝ) / t) := by
        rw [hnormSum, htrace]
        ring
  rw [hdt, hsum, logKernel_backward_square]
  ring

/-- The exact three-part differential-identity target for the differential identities step in the
proof of the Kolmogorov kernel identities and norms. -/
theorem kernelDifferentialIdentities {d : ℕ} (t : ℝ) (ht : 0 < t) (x v : GKEK.Pos d) :
    let z : ℝ × GKEK.Phase d := (t, GKEK.Phase.mk x v)
    let G : ℝ × GKEK.Phase d → ℝ := fun w => GKEK.Internal.Regularity.retardedKernel w.1 w.2
    ContDiffAt ℝ 2 G z ∧
    GKEK.kineticTransport G z - GKEK.lapP G z = 0 ∧
    GKEK.dT G z -
      ∑ i : Fin d,
        fderiv ℝ
          (fun y : ℝ × GKEK.Phase d =>
            fderiv ℝ G y
              (0, GKEK.Phase.mk
                (z.1 • EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))))
          z
          (0, GKEK.Phase.mk
            (z.1 • EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))) = 0 := by
  dsimp only
  exact ⟨(kernelRegularityAndTransport t ht x v).1,
    (kernelRegularityAndTransport t ht x v).2, kernelBackwardIdentity t ht x v⟩

end GKEK.Internal.Regularity

end
