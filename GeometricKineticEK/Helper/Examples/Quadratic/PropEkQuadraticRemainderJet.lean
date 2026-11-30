/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.ham
public import GeometricKineticEK.Frozen.Defs.QuadSaddleExpansion
public import GeometricKineticEK.Helper.Examples.Quadratic.PropEkQuadraticBlockForm
public import GeometricKineticEK.Helper.Examples.Std.StdC2TaylorExpansion

/-!
# Remainder 2-jet at a quadratic saddle
-/

@[expose] public section

open Filter Topology Asymptotics
open scoped Matrix

namespace GKEK.Internal.Examples.Quadratic

private theorem cubicJet_euclidean {m : ℕ} (F : EuclideanSpace ℝ (Fin m) → ℝ)
    (hF : ContDiffAt ℝ 3 F 0)
    (hO : F =O[𝓝 (0 : EuclideanSpace ℝ (Fin m))] (fun x => ‖x‖ ^ 3)) :
    F 0 = 0 ∧ fderiv ℝ F 0 = 0 ∧ fderiv ℝ (fderiv ℝ F) 0 = 0 := by
  have hpow0 : Tendsto (fun x : EuclideanSpace ℝ (Fin m) => ‖x‖ ^ 3)
      (𝓝 0) (𝓝 0) := by
    have hnorm : Tendsto (fun x : EuclideanSpace ℝ (Fin m) => (‖x‖ : ℝ))
        (𝓝 0) (𝓝 0) := tendsto_norm_zero
    simpa using hnorm.pow 3
  have hF0 : F 0 = 0 := by
    have hlim := hO.trans_tendsto hpow0
    exact tendsto_nhds_unique hF.continuousAt hlim
  have hpow1 : (fun x : EuclideanSpace ℝ (Fin m) => ‖x‖ ^ 3) =o[𝓝 0]
      (fun x => x) := isLittleO_norm_pow_id (by norm_num)
  have hF1 : F =o[𝓝 0] (fun x : EuclideanSpace ℝ (Fin m) => x) :=
    hO.trans_isLittleO hpow1
  have hD : HasFDerivAt F (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) 0 := by
    rw [hasFDerivAt_iff_isLittleO]
    simpa only [hF0, sub_zero, zero_apply, zero_sub] using hF1
  have hDF0 : fderiv ℝ F 0 = 0 := hD.fderiv
  have hpow2 : (fun x : EuclideanSpace ℝ (Fin m) => ‖x‖ ^ 3) =o[𝓝 0]
      (fun x => ‖x‖ ^ 2) := isLittleO_norm_pow_norm_pow (by norm_num)
  have hF2 : F =o[𝓝 0] (fun x : EuclideanSpace ℝ (Fin m) => ‖x‖ ^ 2) :=
    hO.trans_isLittleO hpow2
  have hF2Taylor := GKEK.Internal.Examples.Std.c2TaylorExpansion (d := m) F 0
    (hF.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ (3 : WithTop ℕ∞)))
  let H : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    fderiv ℝ (fderiv ℝ F) 0
  have hHalf : (fun x : EuclideanSpace ℝ (Fin m) => (1 / 2 : ℝ) * H x x) =o[𝓝 0]
      (fun x => ‖x‖ ^ 2) := by
    have hsub := hF2.sub hF2Taylor
    have hsub' : (fun x : EuclideanSpace ℝ (Fin m) =>
        F x - (F x - (1 / 2 : ℝ) * H x x)) =o[𝓝 0] (fun x => ‖x‖ ^ 2) := by
      simpa only [zero_add, hF0, hDF0, H, zero_apply, sub_zero, zero_sub] using hsub
    have heq : (fun x : EuclideanSpace ℝ (Fin m) =>
        F x - (F x - (1 / 2 : ℝ) * H x x)) = fun x => (1 / 2 : ℝ) * H x x := by
      funext x
      simp [H]
    rw [heq] at hsub'
    exact hsub'
  have hDiag : (fun x : EuclideanSpace ℝ (Fin m) => H x x) =o[𝓝 0]
      (fun x => ‖x‖ ^ 2) := by
    rw [isLittleO_iff] at hHalf ⊢
    intro ε hε
    have hh := hHalf (by positivity : (0 : ℝ) < ε / 2)
    filter_upwards [hh] with x hx
    have hx' : |(1 / 2 : ℝ) * H x x| ≤ (ε / 2) * ‖x‖ ^ 2 := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖x‖ : ℝ))] using hx
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hx'
    have hnorm : 0 ≤ ‖x‖ ^ 2 := by positivity
    have : |H x x| ≤ ε * ‖x‖ ^ 2 := by nlinarith only [hx']
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖x‖ : ℝ))] using this
  have hsymm := hF.isSymmSndFDerivAt (by norm_num)
  have hdiagZero (x : EuclideanSpace ℝ (Fin m)) : H x x = 0 := by
    by_contra hx
    have hx0 : x ≠ 0 := by
      intro h
      subst x
      simp [H] at hx
    have hxnorm : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
    let ε : ℝ := |H x x| / (2 * ‖x‖ ^ 2)
    have hε : 0 < ε := by
      dsimp [ε]
      exact div_pos (abs_pos.mpr hx) (mul_pos (by norm_num) hxnorm)
    rw [isLittleO_iff] at hDiag
    have hnear := hDiag hε
    rcases Metric.mem_nhds_iff.mp (Filter.eventually_iff.mp hnear) with
      ⟨r, hr, hball⟩
    let t : ℝ := min 1 (r / (2 * ‖x‖))
    have ht : 0 < t := by
      dsimp [t]
      exact lt_min one_pos (div_pos hr (mul_pos (by norm_num) (norm_pos_iff.mpr hx0)))
    have htx : ‖t • x‖ < r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      have ht' : t ≤ r / (2 * ‖x‖) := min_le_right _ _
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      calc
        t * ‖x‖ ≤ (r / (2 * ‖x‖)) * ‖x‖ := mul_le_mul_of_nonneg_right ht' (norm_nonneg x)
        _ = r / 2 := by field_simp [ne_of_gt hxpos]
        _ < r := by linarith
    have hsmall := hball (Metric.mem_ball.mpr (by simpa only [dist_zero_right] using htx))
    have hscale0 : t * (t * |H x x|) ≤ ε * (t ^ 2 * ‖x‖ ^ 2) := by
      simpa [H, norm_smul, Real.norm_eq_abs, abs_of_pos ht, map_smul, smul_apply,
        mul_pow, abs_mul, abs_of_pos (sq_pos_of_pos ht), abs_of_nonneg (sq_nonneg (‖t • x‖)),
        abs_of_nonneg (sq_nonneg (‖x‖ : ℝ))] using hsmall
    have hscale : t ^ 2 * |H x x| ≤ ε * (t ^ 2 * ‖x‖ ^ 2) := by
      nlinarith only [hscale0]
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
    have hscale' : t ^ 2 * |H x x| ≤ t ^ 2 * (ε * ‖x‖ ^ 2) := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hscale
    have hcancel : |H x x| ≤ ε * ‖x‖ ^ 2 :=
      (mul_le_mul_iff_of_pos_left ht2).mp hscale'
    have hεeq : ε * ‖x‖ ^ 2 = |H x x| / 2 := by
      dsimp [ε]
      field_simp
    dsimp [ε] at hε
    have habs : 0 < |H x x| := abs_pos.mpr hx
    nlinarith only [hcancel, hεeq, habs]
  have hH : H = 0 := by
    ext x y
    have hxy := hdiagZero (x + y)
    have hxx := hdiagZero x
    have hyy := hdiagZero y
    simp only [map_add, add_apply] at hxy
    rw [hxx, hyy, ← hsymm.eq x y] at hxy
    simp only [H, zero_apply] at hxy ⊢
    linarith only [hxy]
  exact ⟨hF0, hDF0, hH⟩

private theorem fderiv_clm_apply_const
    {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (c : E → G →L[ℝ] H) (x v : E) (y : G)
    (hc : DifferentiableAt ℝ c x) :
    fderiv ℝ (fun z => (c z) y) x v = (fderiv ℝ c x v) y := by
  have h := fderiv_clm_apply hc (differentiableAt_const y)
  have hv := congrArg (fun L : E →L[ℝ] H => L v) h
  simpa [ContinuousLinearMap.fderiv] using hv

private theorem cubicJet_comp_linear {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (F : EuclideanSpace ℝ (Fin m) → ℝ)
    (L : E →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hF : ContDiffAt ℝ 3 F 0)
    (hO : F =O[𝓝 (0 : EuclideanSpace ℝ (Fin m))] (fun x => ‖x‖ ^ 3)) :
    (F ∘ L) 0 = 0 ∧ fderiv ℝ (F ∘ L) 0 = 0 ∧
      fderiv ℝ (fderiv ℝ (F ∘ L)) 0 = 0 := by
  let R : E → ℝ := F ∘ L
  have hLcont : ContDiffAt ℝ 3 (fun x : E => L x) 0 := by
    exact L.contDiff.contDiffAt
  have hR : ContDiffAt ℝ 3 R 0 := by
    change ContDiffAt ℝ 3 (F ∘ fun x : E => L x) 0
    exact ContDiffAt.comp (f := fun x : E => L x) (g := F) 0
      (by simpa using hF) hLcont
  obtain ⟨hF0, hDF0, hD2F0⟩ := cubicJet_euclidean F hF hO
  have hR0 : R 0 = 0 := by simpa [R] using hF0
  have hDR0 : fderiv ℝ R 0 = 0 := by
    have hFd : DifferentiableAt ℝ F 0 := hF.differentiableAt (by norm_num)
    have hFdL : DifferentiableAt ℝ F (L 0) := by simpa [map_zero] using hFd
    have hLd : DifferentiableAt ℝ L 0 := L.differentiableAt
    have hcomp := fderiv_comp (f := L) 0 hFdL hLd
    simpa [R, hDF0, ContinuousLinearMap.fderiv] using hcomp
  rcases hF.contDiffOn (m := 3) le_rfl (by intro h; norm_num at h) with
    ⟨s, hs, hFs⟩
  rcases Metric.mem_nhds_iff.mp hs with ⟨r, hr, hball⟩
  have hFball : ContDiffOn ℝ 3 F (Metric.ball 0 r) := hFs.mono hball
  have hLzero : L 0 = 0 := map_zero L
  have hLnear : ∀ᶠ x : E in 𝓝 0, L x ∈ Metric.ball 0 r := by
    have hT : Tendsto L (𝓝 (0 : E)) (𝓝 (0 : EuclideanSpace ℝ (Fin m))) := by
      have hcontAt : ContinuousAt L (0 : E) := L.continuous.continuousAt
      simpa only [hLzero] using hcontAt.tendsto
    exact hT.eventually (Metric.ball_mem_nhds 0 hr)
  have hEq : (fun x : E => fderiv ℝ R x) =ᶠ[𝓝 0]
      (fun x => (fderiv ℝ F (L x)).comp L) := by
    filter_upwards [hLnear] with x hx
    have hFat : ContDiffAt ℝ 3 F (L x) :=
      hFball.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
    have hFd : DifferentiableAt ℝ F (L x) := hFat.differentiableAt (by norm_num)
    have hLd : DifferentiableAt ℝ L x := L.differentiableAt
    have hcomp := fderiv_comp (f := L) x hFd hLd
    simpa [R, ContinuousLinearMap.fderiv] using hcomp
  have hRfd : DifferentiableAt ℝ (fderiv ℝ R) 0 := by
    have hcont : ContDiffAt ℝ 1 (fderiv ℝ R) 0 :=
      hR.fderiv_right (m := 1) (by norm_num)
    exact hcont.differentiableAt (by norm_num)
  have hH (x y : E) : (fderiv ℝ (fderiv ℝ R) 0 x) y = 0 := by
    have hEval : (fun z : E => (fderiv ℝ R z) y) =ᶠ[𝓝 0]
        (fun z => fderiv ℝ F (L z) (L y)) := by
      filter_upwards [hEq] with z hz
      simpa only [ContinuousLinearMap.comp_apply] using
        congrArg (fun D : E →L[ℝ] ℝ => D y) hz
    have hEvalDeriv :
        fderiv ℝ (fun z : E => (fderiv ℝ R z) y) 0 =
          fderiv ℝ (fun z : E => fderiv ℝ F (L z) (L y)) 0 :=
      Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hEval
    have hEvalLeft := fderiv_clm_apply_const (fun z => fderiv ℝ R z) 0 x y hRfd
    have hFfd : DifferentiableAt ℝ (fderiv ℝ F) 0 := by
      have hcont : ContDiffAt ℝ 1 (fderiv ℝ F) 0 :=
        hF.fderiv_right (m := 1) (by norm_num)
      exact hcont.differentiableAt (by norm_num)
    have hFfdL : DifferentiableAt ℝ (fderiv ℝ F) (L 0) := by
      simpa [hLzero] using hFfd
    have hCompDiff : DifferentiableAt ℝ (fun z : E => fderiv ℝ F (L z)) 0 :=
      DifferentiableAt.comp (f := fun z : E => L z) (g := fderiv ℝ F) 0 hFfdL
        L.differentiableAt
    have hCompDeriv : fderiv ℝ (fun z : E => fderiv ℝ F (L z)) 0 =
        (fderiv ℝ (fderiv ℝ F) 0).comp L := by
      change fderiv ℝ ((fderiv ℝ F) ∘ L) 0 = _
      have hcomp := fderiv_comp (f := L) 0 hFfdL L.differentiableAt
      simpa [hLzero, ContinuousLinearMap.fderiv] using hcomp
    have hEvalRight := fderiv_clm_apply_const
      (fun z => fderiv ℝ F (L z)) 0 x (L y) hCompDiff
    have h := congrArg (fun D : E →L[ℝ] ℝ => D x) hEvalDeriv
    rw [hEvalLeft, hEvalRight, hCompDeriv] at h
    simpa [hD2F0, ContinuousLinearMap.comp_apply] using h
  have hD2R : fderiv ℝ (fderiv ℝ R) 0 = 0 := by
    ext x y
    simp only [zero_apply]
    exact hH x y
  exact ⟨hR0, hDR0, hD2R⟩

private theorem hamHessForm_pos_of_nperp {d : ℕ} (γ lam1 : ℝ) (hγ : 0 < γ)
    (e : GKEK.Pos d) (A : Matrix (Fin d) (Fin d) ℝ)
    (hA' : GKEK.MorseIndexOne A lam1 e)
    (v : GKEK.Phase d)
    (hv : inner ℝ (GKEK.qsNormal γ lam1 e) v = 0) (hv0 : v ≠ 0) :
    0 < GKEK.hamHessForm A v := by
  have hlam : 0 < lam1 := hA'.2.1
  have hstar (x : ℝ) : starRingEnd ℝ x = x := by
    change star x = x
    exact star_trivial x
  have hμ : 0 < GKEK.qsRate γ lam1 := by
    unfold GKEK.qsRate
    have hroot : γ < Real.sqrt (γ ^ 2 + 4 * lam1) := by
      apply Real.lt_sqrt_of_sq_lt
      have hfour : 0 < 4 * lam1 := mul_pos (by norm_num) hlam
      nlinarith only [hfour, hγ]
    linarith
  have hμr : GKEK.qsRate γ lam1 * GKEK.qsTilt γ lam1 = lam1 := by
    let t : ℝ := Real.sqrt (γ ^ 2 + 4 * lam1)
    have ht : t ^ 2 = γ ^ 2 + 4 * lam1 := by
      dsimp [t]
      exact Real.sq_sqrt (by positivity)
    have hμ' : GKEK.qsRate γ lam1 = (t - γ) / 2 := by
      simp [GKEK.qsRate, t]
    have hr' : GKEK.qsTilt γ lam1 = (t + γ) / 2 := by
      simp [GKEK.qsTilt, hμ']
      ring
    rw [hμ', hr']
    calc
      (t - γ) / 2 * ((t + γ) / 2) = (t ^ 2 - γ ^ 2) / 4 := by ring
      _ = lam1 := by rw [ht]; ring
  let r : ℝ := GKEK.qsTilt γ lam1
  let c : ℝ := (Real.sqrt (1 + r ^ 2))⁻¹
  have hn : GKEK.qsNormal γ lam1 e = c • GKEK.Phase.mk (r • e) e := by
    simp [GKEK.qsNormal, r, c]
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hinnerN : inner ℝ (GKEK.Phase.mk (r • e) e) v = 0 := by
    have h := hv
    rw [hn] at h
    have h' : c * inner ℝ (GKEK.Phase.mk (r • e) e) v = 0 := by
      simpa only [inner_smul_left, hstar] using h
    exact (mul_eq_zero.mp h').resolve_left (ne_of_gt hc)
  have hinnerExpand : inner ℝ (GKEK.Phase.mk (r • e) e) v =
      r * inner ℝ e v.q + inner ℝ e v.p := by
    simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.prod_inner_apply,
      inner_smul_left]
  let α : ℝ := inner ℝ v.q e
  let β : ℝ := inner ℝ v.p e
  let qperp : GKEK.Pos d := v.q - α • e
  let pperp : GKEK.Pos d := v.p - β • e
  have hrel : β = -r * α := by
    have hrel' : r * α + β = 0 := by
      simpa [α, β, real_inner_comm] using (hinnerExpand ▸ hinnerN)
    linarith
  have hqperp : inner ℝ qperp e = 0 := by
    simp only [qperp, inner_sub_left, inner_smul_left, hstar, α,
      real_inner_self_eq_norm_sq, hA'.2.2.1]
    norm_num
  have hpperp : inner ℝ pperp e = 0 := by
    simp only [pperp, inner_sub_left, inner_smul_left, hstar, β,
      real_inner_self_eq_norm_sq, hA'.2.2.1]
    norm_num
  have hqDot : WithLp.ofLp e ⬝ᵥ WithLp.ofLp qperp = 0 := by
    have h := hqperp
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using h
  have hpNorm : ‖v.p‖ ^ 2 = β ^ 2 + ‖pperp‖ ^ 2 := by
    have hpdecomp : v.p = β • e + pperp := by dsimp [pperp]; abel
    have heNorm : ‖e‖ = 1 := by rw [hA'.2.2.1]
    calc
      ‖v.p‖ ^ 2 = ‖β • e + pperp‖ ^ 2 := by rw [hpdecomp]
      _ = ‖β • e‖ ^ 2 + 2 * inner ℝ (β • e) pperp + ‖pperp‖ ^ 2 :=
        norm_add_sq_real _ _
      _ = β ^ 2 + ‖pperp‖ ^ 2 := by
        rw [norm_smul, heNorm, Real.norm_eq_abs, inner_smul_left, hstar]
        rw [real_inner_comm e pperp] at hpperp
        rw [hpperp]
        simp only [mul_zero, add_zero, mul_one]
        nlinarith [sq_abs β]
  have hEig : A *ᵥ WithLp.ofLp e = (-lam1) • WithLp.ofLp e := hA'.2.2.2.1
  have heDot : WithLp.ofLp e ⬝ᵥ WithLp.ofLp e = 1 := by
    calc
      WithLp.ofLp e ⬝ᵥ WithLp.ofLp e = inner ℝ e e := by
        symm
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        have hstarVec : star (WithLp.ofLp e) = WithLp.ofLp e := by
          ext i
          exact hstar _
        rw [hstarVec]
      _ = ‖e‖ ^ 2 := real_inner_self_eq_norm_sq e
      _ = 1 := by rw [hA'.2.2.1]; norm_num
  have hEq : WithLp.ofLp v.q = α • WithLp.ofLp e + WithLp.ofLp qperp := by
    simp [qperp]
  have hcross2 : WithLp.ofLp qperp ⬝ᵥ A *ᵥ WithLp.ofLp e = 0 := by
    have hrev : WithLp.ofLp qperp ⬝ᵥ WithLp.ofLp e = 0 := by
      simpa only [dotProduct_comm] using hqDot
    rw [hEig]
    simp only [dotProduct_smul, hrev, smul_eq_mul, mul_zero]
  have hcross1 : WithLp.ofLp e ⬝ᵥ A *ᵥ WithLp.ofLp qperp = 0 := by
    rw [hA'.1.dotProduct_mulVec_comm]
    exact hcross2
  have hequad : WithLp.ofLp e ⬝ᵥ A *ᵥ WithLp.ofLp e = -lam1 := by
    rw [hEig, dotProduct_smul, heDot]
    ring
  have hqquad : WithLp.ofLp v.q ⬝ᵥ A *ᵥ WithLp.ofLp v.q =
      -lam1 * α ^ 2 + WithLp.ofLp qperp ⬝ᵥ A *ᵥ WithLp.ofLp qperp := by
    simp only [hEq, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, hequad, hcross1, hcross2, smul_eq_mul,
      mul_zero, add_zero, zero_add]
    ring
  have hqperpNonneg : 0 ≤ WithLp.ofLp qperp ⬝ᵥ A *ᵥ WithLp.ofLp qperp := by
    by_cases hq : qperp = 0
    · simp [hq]
    · exact le_of_lt (hA'.2.2.2.2 qperp hqperp hq)
  have hrpos : 0 < r := by
    dsimp [r, GKEK.qsTilt]
    linarith
  have hcoef : 0 < r ^ 2 - lam1 := by
    have hrEq : r = γ + GKEK.qsRate γ lam1 := by
      dsimp [r, GKEK.qsTilt]
    have hμr' : GKEK.qsRate γ lam1 * r = lam1 := by simpa only [r] using hμr
    have hcoefEq : r ^ 2 - lam1 = γ * r := by
      rw [← hμr', hrEq]
      ring
    rw [hcoefEq]
    exact mul_pos hγ hrpos
  have hsum : GKEK.hamHessForm A v =
      (r ^ 2 - lam1) * α ^ 2 +
        (WithLp.ofLp qperp ⬝ᵥ A *ᵥ WithLp.ofLp qperp) + ‖pperp‖ ^ 2 := by
    rw [GKEK.hamHessForm, hqquad, hpNorm, hrel]
    ring
  have hnonneg : 0 ≤ GKEK.hamHessForm A v := by
    rw [hsum]
    positivity
  by_contra hnot
  have hzero : GKEK.hamHessForm A v = 0 := le_antisymm (le_of_not_gt hnot) hnonneg
  rw [hsum] at hzero
  have hαsq : α ^ 2 = 0 := by
    have hprod : (r ^ 2 - lam1) * α ^ 2 = 0 := by
      apply le_antisymm
      · nlinarith only [hzero, hqperpNonneg, sq_nonneg (‖pperp‖ : ℝ)]
      · positivity
    exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hcoef)
  have hα : α = 0 := by nlinarith only [hαsq]
  have hqterm0 : WithLp.ofLp qperp ⬝ᵥ A *ᵥ WithLp.ofLp qperp = 0 := by
    have hzero' := hzero
    rw [hα] at hzero'
    simp at hzero'
    nlinarith only [hzero', hqperpNonneg, sq_nonneg (‖pperp‖ : ℝ)]
  have hqperpZero : qperp = 0 := by
    by_contra hq
    have hpos := hA'.2.2.2.2 qperp hqperp hq
    linarith only [hpos, hqterm0]
  have hpperpZero : pperp = 0 := by
    have hpSq : ‖pperp‖ ^ 2 = 0 := by
      rw [hα, hqterm0] at hzero
      nlinarith only [hzero]
    have hpNormZero : ‖pperp‖ = 0 := by nlinarith only [hpSq]
    exact norm_eq_zero.mp hpNormZero
  have hqzero : v.q = 0 := by
    dsimp [qperp] at hqperpZero
    rw [hα, zero_smul, sub_zero] at hqperpZero
    exact hqperpZero
  have hpzero : v.p = 0 := by
    dsimp [pperp] at hpperpZero
    rw [hrel, hα] at hpperpZero
    simpa using hpperpZero
  apply hv0
  apply (WithLp.ext_iff (p := 2)).2
  exact Prod.ext hqzero hpzero

private theorem positive_quadratic_lower_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (Q : E → ℝ) (hQcont : Continuous Q)
    (hQsmul : ∀ t x, Q (t • x) = t ^ 2 * Q x)
    (hQpos : ∀ x, x ≠ 0 → 0 < Q x)
    (hsphere : (Metric.sphere (0 : E) 1).Nonempty) :
    ∃ b > 0, ∀ x, b * ‖x‖ ^ 2 ≤ Q x := by
  have hQzero : Q 0 = 0 := by simpa using hQsmul 0 (0 : E)
  let S : Set E := Metric.sphere (0 : E) 1
  have hcompact : IsCompact S := isCompact_sphere 0 1
  obtain ⟨u, huS, hmin⟩ := hcompact.exists_isMinOn hsphere hQcont.continuousOn
  have huNorm : ‖u‖ = 1 := by
    have hdist := Metric.mem_sphere.mp huS
    simpa [dist_eq_norm] using hdist
  have hu0 : u ≠ 0 := by
    intro hu
    rw [hu, norm_zero] at huNorm
    norm_num at huNorm
  let b : ℝ := Q u
  have hb : 0 < b := hQpos u hu0
  refine ⟨b, hb, ?_⟩
  intro x
  by_cases hx : x = 0
  · simp [hx, hQzero]
  · have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u' : E := ‖x‖⁻¹ • x
    have hu'Norm : ‖u'‖ = 1 := by
      dsimp [u']
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxnorm)]
      field_simp
    have hu'S : u' ∈ S := by
      simpa [S, Metric.mem_sphere, dist_eq_norm] using hu'Norm
    have hmin' : b ≤ Q u' := hmin hu'S
    have hscale : Q u' = (‖x‖⁻¹) ^ 2 * Q x := by
      dsimp [u']
      rw [hQsmul]
    have hinv : ‖x‖ ^ 2 * (‖x‖⁻¹) ^ 2 = 1 := by
      field_simp [ne_of_gt hxnorm]
    calc
      b * ‖x‖ ^ 2 ≤ Q u' * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hmin' (sq_nonneg ‖x‖)
      _ = ‖x‖ ^ 2 * Q u' := by ring
      _ = Q x := by
        rw [hscale]
        calc
          ‖x‖ ^ 2 * ((‖x‖⁻¹) ^ 2 * Q x) =
              (‖x‖ ^ 2 * (‖x‖⁻¹) ^ 2) * Q x := by ring
          _ = Q x := by rw [hinv]; ring

private theorem hamHessForm_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (v : GKEK.Phase d) :
    GKEK.hamHessForm A (t • v) = t ^ 2 * GKEK.hamHessForm A v := by
  simp only [GKEK.hamHessForm, GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_smul,
    Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, norm_smul,
    Real.norm_eq_abs, smul_eq_mul]
  rw [mul_pow, sq_abs]
  ring

private theorem qsRate_pos {γ lam1 : ℝ} (hlam : 0 < lam1) :
    0 < GKEK.qsRate γ lam1 := by
  unfold GKEK.qsRate
  have hroot : γ < Real.sqrt (γ ^ 2 + 4 * lam1) := by
    apply Real.lt_sqrt_of_sq_lt
    have hfour : 0 < 4 * lam1 := mul_pos (by norm_num) hlam
    nlinarith only [hfour]
  linarith

private theorem dotProduct_eq_inner_toEuclideanLin {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (x : GKEK.Pos d) :
    WithLp.ofLp x ⬝ᵥ A *ᵥ WithLp.ofLp x =
      inner ℝ x ((Matrix.toEuclideanLin A) x) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_comm]

private theorem hamHessForm_continuous {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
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
  have hAq : Continuous (fun x : GKEK.Phase d => Aop (x.q)) := Aop.continuous.comp hq
  have hinner : Continuous (fun x : GKEK.Phase d => inner ℝ x.q (Aop (x.q))) :=
    continuous_inner.comp (hq.prodMk hAq)
  have hnorm : Continuous (fun x : GKEK.Phase d => ‖x.p‖ ^ 2) :=
    (continuous_norm.comp hp).pow 2
  have hrepr : GKEK.hamHessForm A =
      fun x => inner ℝ x.q (Aop (x.q)) + ‖x.p‖ ^ 2 := by
    funext x
    change WithLp.ofLp x.q ⬝ᵥ A *ᵥ WithLp.ofLp x.q + ‖x.p‖ ^ 2 = _
    dsimp [Aop]
    rw [dotProduct_eq_inner_toEuclideanLin]
  rw [hrepr]
  exact hinner.add hnorm

private theorem positionQuadratic_contDiff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ContDiff ℝ 3 (fun ξ : GKEK.Pos d =>
      (1 / 2) * (WithLp.ofLp ξ ⬝ᵥ A *ᵥ WithLp.ofLp ξ)) := by
  let Aop : GKEK.Pos d →L[ℝ] GKEK.Pos d :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hinner : ContDiff ℝ 3 (fun ξ : GKEK.Pos d => inner ℝ ξ (Aop ξ)) :=
    contDiff_id.inner ℝ Aop.contDiff
  have hrepr (ξ : GKEK.Pos d) :
      WithLp.ofLp ξ ⬝ᵥ A *ᵥ WithLp.ofLp ξ = inner ℝ ξ (Aop ξ) := by
    dsimp [Aop]
    exact dotProduct_eq_inner_toEuclideanLin A ξ
  simpa only [hrepr] using contDiff_const.mul hinner

/-- The remainder jet step in the proof of Proposition (prop:ek-quadratic): the Hamiltonian
remainder has a vanishing 2-jet in the quadratic saddle chart. -/
theorem propEkQuadraticRemainderJet
    {d : ℕ} (hd : 0 < d) (U : GKEK.Pos d → ℝ) (γ : ℝ) (hγ : 0 < γ)
    (qs : GKEK.Pos d) (Hs : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (lam1 : ℝ)
    (e : GKEK.Pos d) (hA : GKEK.MorseIndexOne A lam1 e)
    (hExp : GKEK.QuadSaddleExpansion U qs Hs A)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (hChart : GKEK.DiffChart γ (GKEK.qsNormal γ lam1 e) E P
      (GKEK.qsDiff γ lam1)) :
    let μ := GKEK.qsRate γ lam1
    let a := GKEK.qsDiff γ lam1
    let z : GKEK.Phase d := GKEK.Phase.mk qs 0
    let g : ℝ → ℝ := fun s => μ / (2 * a) * s ^ 2
    let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
      fun y => (1 / 2) * GKEK.hamHessForm A (E y)
    let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
      GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
    let Rchart : GKEK.Chart (2 * d - 1) → ℝ :=
      fun c => R (WithLp.ofLp c).1 (WithLp.ofLp c).2
    ∃ r₀ > 0,
      ContDiffOn ℝ 3 Rchart {c | g (WithLp.ofLp c).1 < r₀ ∧ G (WithLp.ofLp c).2 < r₀} ∧
        R 0 0 = 0 ∧ fderiv ℝ Rchart 0 = 0 ∧
          fderiv ℝ (fderiv ℝ Rchart) 0 = 0 := by
  classical
  let μ : ℝ := GKEK.qsRate γ lam1
  let a : ℝ := GKEK.qsDiff γ lam1
  let z : GKEK.Phase d := GKEK.Phase.mk qs 0
  let g : ℝ → ℝ := fun s => μ / (2 * a) * s ^ 2
  let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
    fun y => (1 / 2) * GKEK.hamHessForm A (E y)
  let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
    GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
  let Rchart : GKEK.Chart (2 * d - 1) → ℝ :=
    fun c => R (WithLp.ofLp c).1 (WithLp.ofLp c).2
  change ∃ r₀ > 0,
    ContDiffOn ℝ 3 Rchart {c | g (WithLp.ofLp c).1 < r₀ ∧ G (WithLp.ofLp c).2 < r₀} ∧
      R 0 0 = 0 ∧ fderiv ℝ Rchart 0 = 0 ∧ fderiv ℝ (fderiv ℝ Rchart) 0 = 0
  have hμpos : 0 < μ := qsRate_pos hA.2.1
  have hnp : (GKEK.qsNormal γ lam1 e).p ≠ 0 := hChart.2.1
  have hE : ∀ y, inner ℝ (GKEK.qsNormal γ lam1 e) (E y) = 0 := hChart.2.2.1
  have haEq : a = γ * ‖(GKEK.qsNormal γ lam1 e).p‖ ^ 2 := hChart.2.2.2.1
  have hPform : ∀ s y,
      P (WithLp.toLp 2 (s, y)) =
        s • (a⁻¹ • GKEK.Mγ γ (GKEK.qsNormal γ lam1 e)) + E y :=
    hChart.2.2.2.2
  have haPos : 0 < a := by
    rw [haEq]
    exact mul_pos hγ (sq_pos_of_pos (norm_pos_iff.mpr hnp))
  have hκPos : 0 < μ / (2 * a) := div_pos hμpos (mul_pos (by norm_num) haPos)
  rcases hExp with ⟨⟨ρ, hρ, hU3⟩, hO⟩
  obtain ⟨_hRange, _hBsymm, _hBform, hPexists⟩ :=
    GKEK.Internal.Examples.Quadratic.propEkQuadraticBlockForm hd γ hγ A lam1 e hA E hE
  rcases hPexists with ⟨P', hPdiff, _hdet, _hdetSq, hBlockP', _hdetRelation⟩
  have hPform' : ∀ s y,
      P' (WithLp.toLp 2 (s, y)) =
        s • (a⁻¹ • GKEK.Mγ γ (GKEK.qsNormal γ lam1 e)) + E y := by
    simpa only [a] using hPdiff.2.2.2.2
  have hP'eq : P' = P := by
    apply ContinuousLinearEquiv.ext
    funext c
    let s : ℝ := (WithLp.ofLp c).1
    let y : EuclideanSpace ℝ (Fin (2 * d - 1)) := (WithLp.ofLp c).2
    have hc : c = WithLp.toLp 2 (s, y) := by
      apply (WithLp.ext_iff (p := 2)).2
      exact Prod.ext rfl rfl
    rw [hc, hPform', hPform]
  have hBlockP (s : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
      (1 / 2) * GKEK.hamHessForm A (P (WithLp.toLp 2 (s, y))) =
        -(μ / (2 * a)) * s ^ 2 + (1 / 2) * GKEK.hamHessForm A (E y) := by
    simpa only [hP'eq, μ, a] using hBlockP' s y
  have hGcont : Continuous G := by
    dsimp [G]
    exact (continuous_const.mul (hamHessForm_continuous A)).comp E.continuous
  have hGsmul : ∀ t y, G (t • y) = t ^ 2 * G y := by
    intro t y
    dsimp [G]
    rw [E.map_smul, hamHessForm_smul]
    ring
  have hGpos : ∀ y, y ≠ 0 → 0 < G y := by
    intro y hy
    have hEy0 : E y ≠ 0 := by
      intro hEy
      apply hy
      apply E.injective
      simpa using hEy
    have hpos := hamHessForm_pos_of_nperp γ lam1 hγ e A hA (E y) (hE y) hEy0
    dsimp [G]
    positivity
  let j : Fin (2 * d - 1) := ⟨0, by omega⟩
  let u : EuclideanSpace ℝ (Fin (2 * d - 1)) :=
    EuclideanSpace.basisFun (Fin (2 * d - 1)) ℝ j
  have huNorm : ‖u‖ = 1 := (EuclideanSpace.basisFun _ ℝ).norm_eq_one j
  have hSphere : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) 1).Nonempty := by
    refine ⟨u, ?_⟩
    simpa [Metric.mem_sphere, dist_eq_norm] using huNorm
  obtain ⟨b, hb, hGlow⟩ := positive_quadratic_lower_bound G hGcont hGsmul hGpos hSphere
  have hShiftMap : Set.MapsTo (fun ξ : GKEK.Pos d => qs + ξ)
      (Metric.ball 0 ρ) (Metric.ball qs ρ) := by
    intro ξ hξ
    rw [Metric.mem_ball] at hξ ⊢
    simpa [dist_eq_norm] using hξ
  have hShiftSmooth : ContDiffOn ℝ 3 (fun ξ : GKEK.Pos d => qs + ξ) (Metric.ball 0 ρ) := by
    fun_prop
  have hUshift : ContDiffOn ℝ 3 (fun ξ : GKEK.Pos d => U (qs + ξ)) (Metric.ball 0 ρ) := by
    have h := hU3.comp hShiftSmooth hShiftMap
    simpa only [Function.comp_def] using h
  let Q : GKEK.Pos d → ℝ := fun ξ =>
    (1 / 2) * (WithLp.ofLp ξ ⬝ᵥ A *ᵥ WithLp.ofLp ξ)
  let F : GKEK.Pos d → ℝ := fun ξ => U (qs + ξ) - Hs - Q ξ
  have hQsmooth : ContDiffOn ℝ 3 Q (Metric.ball 0 ρ) := by
    have hQall : ContDiff ℝ 3 Q := by
      change ContDiff ℝ 3 (fun ξ : GKEK.Pos d =>
        (1 / 2) * (WithLp.ofLp ξ ⬝ᵥ A *ᵥ WithLp.ofLp ξ))
      exact positionQuadratic_contDiff A
    exact hQall.contDiffOn
  have hFcontOn : ContDiffOn ℝ 3 F (Metric.ball 0 ρ) := by
    dsimp [F]
    exact (hUshift.sub contDiffOn_const).sub hQsmooth
  have hFbigO : F =O[𝓝 (0 : GKEK.Pos d)] (fun ξ => ‖ξ‖ ^ 3) := by
    simpa [F, Q] using hO
  have hFAt : ContDiffAt ℝ 3 F 0 := by
    have h0ball : (0 : GKEK.Pos d) ∈ Metric.ball 0 ρ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hρ
    exact hFcontOn.contDiffAt (Metric.isOpen_ball.mem_nhds h0ball)
  let qProj : GKEK.Phase d →L[ℝ] GKEK.Pos d := WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  let L : GKEK.Chart (2 * d - 1) →L[ℝ] GKEK.Pos d := qProj.comp P.toContinuousLinearMap
  have hLapply (c : GKEK.Chart (2 * d - 1)) : L c = (P c).q := by
    simp [L, qProj, GKEK.Phase.q, WithLp.fstL_apply]
  have hPoint (c : GKEK.Chart (2 * d - 1)) : Rchart c = F (L c) := by
    let s : ℝ := (WithLp.ofLp c).1
    let y : EuclideanSpace ℝ (Fin (2 * d - 1)) := (WithLp.ofLp c).2
    let δ : GKEK.Phase d := P (WithLp.toLp 2 (s, y))
    have hc : c = WithLp.toLp 2 (s, y) := by
      apply (WithLp.ext_iff (p := 2)).2
      exact Prod.ext rfl rfl
    have hδq : δ.q = L c := by
      dsimp [δ]
      rw [← hc]
      exact (hLapply c).symm
    have hsumq : (z + δ).q = qs + δ.q := by
      simp [z, δ, GKEK.Phase.q, GKEK.Phase.mk]
    have hsump : (z + δ).p = δ.p := by
      simp [z, δ, GKEK.Phase.p, GKEK.Phase.mk]
    have hBlock : (1 / 2) * GKEK.hamHessForm A δ = -g s + G y := by
      simpa [δ, g, G, μ, a] using hBlockP s y
    have hKinetic : ‖δ.p‖ ^ 2 / 2 = -g s + G y -
        (1 / 2) * (WithLp.ofLp δ.q ⬝ᵥ A *ᵥ WithLp.ofLp δ.q) := by
      rw [GKEK.hamHessForm] at hBlock
      nlinarith only [hBlock]
    change GKEK.ham U (z + δ) - (Hs - g s + G y) = F (L c)
    rw [GKEK.ham, hsumq, hsump, hKinetic, hδq]
    dsimp [F, Q]
    ring
  have hRchart : Rchart = F ∘ L := by
    funext c
    exact hPoint c
  let κ : ℝ := μ / (2 * a)
  have hκ : 0 < κ := hκPos
  let t : ℝ := ρ / (4 * (‖L‖ + 1))
  have ht : 0 < t := by
    dsimp [t]
    positivity
  let r0 : ℝ := min (κ * t ^ 2) (b * t ^ 2)
  have hr0 : 0 < r0 := by
    dsimp [r0]
    exact lt_min (mul_pos hκ (sq_pos_of_pos ht)) (mul_pos hb (sq_pos_of_pos ht))
  have hRectBall (c : GKEK.Chart (2 * d - 1))
      (hc₁ : g (WithLp.ofLp c).1 < r0) (hc₂ : G (WithLp.ofLp c).2 < r0) :
      L c ∈ Metric.ball 0 ρ := by
    let s : ℝ := (WithLp.ofLp c).1
    let y : EuclideanSpace ℝ (Fin (2 * d - 1)) := (WithLp.ofLp c).2
    have hgs : κ * s ^ 2 < r0 := by
      simpa [g, κ, s] using hc₁
    have hGs : G y < r0 := by simpa [y] using hc₂
    have hsSq : s ^ 2 < t ^ 2 := by
      apply (mul_lt_mul_iff_of_pos_left hκ).mp
      exact lt_of_lt_of_le hgs (min_le_left _ _)
    have hySq : ‖y‖ ^ 2 < t ^ 2 := by
      apply (mul_lt_mul_iff_of_pos_left hb).mp
      exact lt_of_le_of_lt (hGlow y) (lt_of_lt_of_le hGs (min_le_right _ _))
    have hsAbs : |s| < t := by
      rw [abs_lt]
      constructor <;> nlinarith only [hsSq, ht]
    have hyNorm : ‖y‖ < t := by nlinarith only [hySq, norm_nonneg y, ht]
    have hcNorm : ‖c‖ ≤ |s| + ‖y‖ := by
      calc
        ‖c‖ = Real.sqrt (|s| ^ 2 + ‖y‖ ^ 2) := by
          rw [show c = WithLp.toLp 2 (s, y) by
            apply (WithLp.ext_iff (p := 2)).2
            exact Prod.ext rfl rfl]
          rw [WithLp.prod_norm_eq_of_L2]
          simp [Real.norm_eq_abs]
        _ ≤ |s| + ‖y‖ := by
          rw [Real.sqrt_le_iff]
          constructor
          · positivity
          · nlinarith [mul_nonneg (abs_nonneg s) (norm_nonneg y)]
    have hsum : |s| + ‖y‖ < 2 * t := by linarith
    have hLc : ‖L c‖ < ρ := by
      calc
        ‖L c‖ ≤ ‖L‖ * ‖c‖ := L.le_opNorm c
        _ ≤ ‖L‖ * (|s| + ‖y‖) := mul_le_mul_of_nonneg_left hcNorm (norm_nonneg L)
        _ ≤ (‖L‖ + 1) * (|s| + ‖y‖) := by
          have hsumNonneg : 0 ≤ |s| + ‖y‖ := by positivity
          nlinarith only [hsumNonneg, norm_nonneg L]
        _ < (‖L‖ + 1) * (2 * t) :=
          mul_lt_mul_of_pos_left hsum (by positivity)
        _ = ρ / 2 := by
          dsimp [t]
          field_simp
          ring
        _ < ρ := by linarith
    simpa [Metric.mem_ball, dist_eq_norm] using hLc
  have hSmooth : ContDiffOn ℝ 3 Rchart
      {c | g (WithLp.ofLp c).1 < r0 ∧ G (WithLp.ofLp c).2 < r0} := by
    rw [hRchart]
    apply hFcontOn.comp L.contDiff.contDiffOn
    intro c hc
    exact hRectBall c hc.1 hc.2
  have hJets := cubicJet_comp_linear F L hFAt hFbigO
  have hRJets : Rchart 0 = 0 ∧ fderiv ℝ Rchart 0 = 0 ∧
      fderiv ℝ (fderiv ℝ Rchart) 0 = 0 := by
    rw [hRchart]
    exact hJets
  have hRzero : R 0 0 = 0 := by simpa [Rchart] using hRJets.1
  refine ⟨r0, hr0, hSmooth, hRzero, hRJets.2.1, hRJets.2.2⟩


end GKEK.Internal.Examples.Quadratic

end
