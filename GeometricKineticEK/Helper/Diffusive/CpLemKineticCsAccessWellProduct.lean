/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Chart
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.ham
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Fixed exterior products for the kinetic Cauchy--Schwarz access paths -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open Set Topology Metric MeasureTheory
open scoped ContDiff

private def kineticCsWellProductShearCLM {d : ℕ} (θ : ℝ) :
    GKEK.Phase d →L[ℝ] GKEK.Phase d := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  exact e.symm.toContinuousLinearMap.comp
    ((WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).prod
      (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d) +
        θ • WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)))

private theorem kineticCsWellProductShearCLM_apply {d : ℕ} (θ : ℝ)
    (x : GKEK.Phase d) :
    kineticCsWellProductShearCLM θ x =
      GKEK.Phase.mk x.q (x.p + θ • x.q) := by
  simp [kineticCsWellProductShearCLM, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk]

private noncomputable def kineticCsWellProductShearCLE {d : ℕ} (θ : ℝ) :
    GKEK.Phase d ≃L[ℝ] GKEK.Phase d where
  toLinearEquiv :=
    { toFun := kineticCsWellProductShearCLM θ
      invFun := kineticCsWellProductShearCLM (-θ)
      left_inv := by
        intro x
        apply (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).injective
        ext <;> simp [kineticCsWellProductShearCLM_apply, GKEK.Phase.q,
          GKEK.Phase.p, GKEK.Phase.mk, add_assoc]
      right_inv := by
        intro x
        apply (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).injective
        ext <;> simp [kineticCsWellProductShearCLM_apply, GKEK.Phase.q,
          GKEK.Phase.p, GKEK.Phase.mk, add_assoc]
      map_add' := by
        intro x y
        exact (kineticCsWellProductShearCLM θ).map_add x y
      map_smul' := by
        intro c x
        exact (kineticCsWellProductShearCLM θ).map_smulₛₗ c x }
  continuous_toFun := (kineticCsWellProductShearCLM θ).continuous
  continuous_invFun := (kineticCsWellProductShearCLM (-θ)).continuous

private noncomputable def kineticCsWellProductTerminalCoord {d : ℕ}
    (qa : GKEK.Pos d) (θ : ℝ) (x : GKEK.Phase d) : GKEK.Phase d :=
  kineticCsWellProductShearCLE θ (x - GKEK.Phase.mk qa 0)

private noncomputable def kineticCsWellProductTerminalCoordInv {d : ℕ}
    (qa : GKEK.Pos d) (θ : ℝ) (y : GKEK.Phase d) : GKEK.Phase d :=
  GKEK.Phase.mk qa 0 + (kineticCsWellProductShearCLE θ).symm y

private theorem kineticCsWellProductTerminalCoord_apply {d : ℕ}
    (qa : GKEK.Pos d) (θ : ℝ) (x : GKEK.Phase d) :
    kineticCsWellProductTerminalCoord qa θ x =
      GKEK.Phase.mk (x.q - qa) (x.p + θ • (x.q - qa)) := by
  simp [kineticCsWellProductTerminalCoord, kineticCsWellProductShearCLE,
    kineticCsWellProductShearCLM_apply, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk]

private theorem kineticCsWellProductTerminalCoordInv_apply {d : ℕ}
    (qa : GKEK.Pos d) (θ : ℝ) (y : GKEK.Phase d) :
    kineticCsWellProductTerminalCoordInv qa θ y =
      GKEK.Phase.mk (qa + y.q) (y.p - θ • y.q) := by
  change GKEK.Phase.mk qa 0 + kineticCsWellProductShearCLM (-θ) y = _
  rw [kineticCsWellProductShearCLM_apply]
  apply (WithLp.ext_iff 2).mpr
  simp [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
  abel

private theorem kineticCsWellProductTerminalCoordInv_lipschitz {d : ℕ}
    (qa : GKEK.Pos d) (θ : ℝ) :
    ∃ K : NNReal, LipschitzWith K (kineticCsWellProductTerminalCoordInv qa θ) := by
  let F : GKEK.Phase d →L[ℝ] GKEK.Phase d :=
    (kineticCsWellProductShearCLE (d := d) θ).symm.toContinuousLinearMap
  have hF : LipschitzWith ‖F‖₊ F := F.lipschitzWith
  have hInv : LipschitzWith ‖F‖₊
      (fun y : GKEK.Phase d => GKEK.Phase.mk qa 0 + F y) := by
    simpa using (LipschitzWith.const (GKEK.Phase.mk qa 0)).add hF
  refine ⟨‖F‖₊, ?_⟩
  change LipschitzWith ‖F‖₊
    (fun y : GKEK.Phase d => GKEK.Phase.mk qa 0 + F y)
  exact hInv

private theorem kineticCsWellProductTerminalCoord_norm_sq {d : ℕ}
    (qa : GKEK.Pos d) (θ : ℝ) (x : GKEK.Phase d) :
    ‖kineticCsWellProductTerminalCoord qa θ x‖ ^ 2 =
      ‖x.q - qa‖ ^ 2 + ‖x.p + θ • (x.q - qa)‖ ^ 2 := by
  rw [kineticCsWellProductTerminalCoord_apply, WithLp.prod_norm_sq_eq_of_L2]
  rfl

private noncomputable def kineticCsWellProductTerminalHomeomorph {d : ℕ}
    (qa : GKEK.Pos d) (θ : ℝ) : GKEK.Phase d ≃ₜ GKEK.Phase d where
  toFun := kineticCsWellProductTerminalCoord qa θ
  invFun := kineticCsWellProductTerminalCoordInv qa θ
  left_inv := by
    intro x
    change GKEK.Phase.mk qa 0 + (kineticCsWellProductShearCLE θ).symm
      (kineticCsWellProductShearCLE θ (x - GKEK.Phase.mk qa 0)) = x
    simp
  right_inv := by
    intro y
    change kineticCsWellProductShearCLE θ
      (GKEK.Phase.mk qa 0 + (kineticCsWellProductShearCLE θ).symm y -
        GKEK.Phase.mk qa 0) = y
    simp
  continuous_toFun := by
    exact (kineticCsWellProductShearCLE θ).continuous.comp
      (continuous_id.sub continuous_const)
  continuous_invFun := by
    exact (continuous_const.add (kineticCsWellProductShearCLE θ).symm.continuous)

private theorem kineticCsWellProductTerminalMemIff {d : ℕ}
    (qa : GKEK.Pos d) (θ r : ℝ) (_hθ : 0 < θ) (hr : 0 < r)
    (x : GKEK.Phase d) :
    x ∈ GKEK.tiltedEllipsoid qa θ r ↔
      kineticCsWellProductTerminalCoord qa θ x ∈ Metric.closedBall 0 r := by
  change ‖x.q - qa‖ ^ 2 + ‖x.p + θ • (x.q - qa)‖ ^ 2 ≤ r ^ 2 ↔ _
  rw [Metric.mem_closedBall, dist_eq_norm, sub_zero,
    ← kineticCsWellProductTerminalCoord_norm_sq]
  exact sq_le_sq₀ (norm_nonneg _) hr.le

private theorem kineticCsWellProductContactFrontier {X : Type*}
    [TopologicalSpace X] {f : ℝ → X} {A : Set X} {u s : ℝ}
    (hus : u < s) (hcontact : f u ∈ A)
    (hout : ∀ t, u < t → t < s → f t ∉ A)
    (hcont : ContinuousAt f u) : f u ∈ frontier A := by
  apply (mem_frontier_iff_notMem_interior hcontact).2
  intro hInt
  have hA : A ∈ 𝓝 (f u) := mem_interior_iff_mem_nhds.mp hInt
  have hEventually : ∀ᶠ t in 𝓝[>] u, f t ∈ A :=
    (hcont.eventually hA).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, htA, htIoo⟩ := (hEventually.and (Ioo_mem_nhdsGT hus)).exists
  exact hout t htIoo.1 htIoo.2 htA

private theorem kineticCsWellProductNearbyNoncharacteristicBoundary {d : ℕ}
    (hd : 0 < d) (qa : GKEK.Pos d) (θ r : ℝ) (hr : 0 < r)
    (x : GKEK.Phase d)
    (hx : ‖x.q - qa‖ ^ 2 + ‖x.p + θ • (x.q - qa)‖ ^ 2 = r ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ : GKEK.Phase d,
      dist x₀ x < ε ∧
      ‖x₀.q - qa‖ ^ 2 + ‖x₀.p + θ • (x₀.q - qa)‖ ^ 2 = r ^ 2 ∧
      ‖x₀.q - qa‖ < r ∧ x₀.p + θ • (x₀.q - qa) ≠ 0 := by
  let w : GKEK.Pos d := x.p + θ • (x.q - qa)
  by_cases hw : w ≠ 0
  · have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hqSq : ‖x.q - qa‖ ^ 2 < r ^ 2 := by
      rw [← hx]
      nlinarith [sq_pos_of_pos hwpos]
    have hq : ‖x.q - qa‖ < r := by
      nlinarith [norm_nonneg (x.q - qa), hr]
    exact ⟨x, by simpa using hε, hx, hq, hw⟩
  · have hw0 : w = 0 := by simpa using hw
    have hqSq : ‖x.q - qa‖ ^ 2 = r ^ 2 := by
      have hx' : ‖x.q - qa‖ ^ 2 + ‖w‖ ^ 2 = r ^ 2 := by simpa [w] using hx
      rw [hw0, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hx'
      exact hx'
    have hq : ‖x.q - qa‖ = r := by
      nlinarith [norm_nonneg (x.q - qa), hr]
    let i : Fin d := ⟨0, hd⟩
    let e : GKEK.Pos d := EuclideanSpace.single i 1
    have he : ‖e‖ = 1 := by simp [e]
    let y : ℝ → GKEK.Phase d := fun t =>
      GKEK.Phase.mk ((Real.sqrt (r ^ 2 - t ^ 2) / r) • (x.q - qa)) (t • e)
    let f : ℝ → GKEK.Phase d :=
      fun t => kineticCsWellProductTerminalCoordInv qa θ (y t)
    have hycont : Continuous y := by
      have hmk : Continuous (fun z : GKEK.Pos d × GKEK.Pos d =>
          GKEK.Phase.mk z.1 z.2) :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm.continuous
      have hleft : Continuous fun t : ℝ =>
          (Real.sqrt (r ^ 2 - t ^ 2) / r) • (x.q - qa) := by fun_prop
      have hright : Continuous fun t : ℝ => t • e := by fun_prop
      exact hmk.comp (hleft.prodMk hright)
    have hfcont : ContinuousAt f 0 := by
      exact (kineticCsWellProductTerminalHomeomorph qa θ).symm.continuous.continuousAt.comp
        hycont.continuousAt
    have hsqrt0 : Real.sqrt (r ^ 2 - (0 : ℝ) ^ 2) / r = 1 := by
      rw [zero_pow (by norm_num : 2 ≠ 0), sub_zero,
        Real.sqrt_sq_eq_abs, abs_of_pos hr]
      exact div_self (ne_of_gt hr)
    have hy0 : y 0 = kineticCsWellProductTerminalCoord qa θ x := by
      rw [kineticCsWellProductTerminalCoord_apply]
      apply (WithLp.ext_iff 2).mpr
      apply Prod.ext
      · change (Real.sqrt (r ^ 2 - (0 : ℝ) ^ 2) / r) • (x.q - qa) = x.q - qa
        rw [hsqrt0, one_smul]
      · have hwm : x.p + θ • (x.q - qa) = 0 := by
          change w = 0 at hw0
          exact hw0
        simp only [y, GKEK.Phase.mk, WithLp.ofLp_toLp]
        simpa using hwm.symm
    have hf0 : f 0 = x := by
      calc
        f 0 = (kineticCsWellProductTerminalHomeomorph qa θ).symm
            (kineticCsWellProductTerminalCoord qa θ x) := by
              dsimp [f]
              exact congrArg (kineticCsWellProductTerminalCoordInv qa θ) hy0
        _ = x := (kineticCsWellProductTerminalHomeomorph qa θ).symm_apply_apply x
    have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), f t ∈ Metric.ball x ε := by
      have hball : Metric.ball x ε ∈ 𝓝 (f 0) := by
        rw [hf0]
        exact Metric.ball_mem_nhds x hε
      exact hfcont.eventually hball
    obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff.mp hnear
    let t : ℝ := min (r / 2) (δ / 2)
    have ht : 0 < t := by
      dsimp [t]
      positivity
    have htr : t < r := by
      dsimp [t]
      exact (min_le_left _ _).trans_lt (by linarith)
    have htδ : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht]
      dsimp [t]
      exact (min_le_right _ _).trans_lt (by linarith)
    have hclose : dist (f t) x < ε := by
      have := hδball (y := t) htδ
      simpa [Metric.mem_ball] using this
    have hrad : 0 ≤ r ^ 2 - t ^ 2 := by nlinarith [hr, ht, htr]
    have hradPos : 0 < r ^ 2 - t ^ 2 := by nlinarith [hr, ht, htr]
    have hsqrtSq : (Real.sqrt (r ^ 2 - t ^ 2)) ^ 2 = r ^ 2 - t ^ 2 :=
      Real.sq_sqrt hrad
    have hsqrtNonneg : 0 ≤ Real.sqrt (r ^ 2 - t ^ 2) := Real.sqrt_nonneg _
    have hsqrtLt : Real.sqrt (r ^ 2 - t ^ 2) < r := by
      nlinarith [hsqrtSq, hsqrtNonneg]
    have hc : 0 < Real.sqrt (r ^ 2 - t ^ 2) / r := div_pos (Real.sqrt_pos.2 hradPos) hr
    have hcoordNorm : ‖y t‖ ^ 2 = r ^ 2 := by
      change ‖WithLp.toLp 2
        ((Real.sqrt (r ^ 2 - t ^ 2) / r) • (x.q - qa), t • e)‖ ^ 2 = r ^ 2
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd]
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_pos hc, norm_smul, Real.norm_eq_abs, abs_of_pos ht, he]
      have hqTerm :
          (Real.sqrt (r ^ 2 - t ^ 2) / r) ^ 2 * ‖x.q - qa‖ ^ 2 =
            r ^ 2 - t ^ 2 := by
        rw [hqSq]
        field_simp [ne_of_gt hr]
        nlinarith [hsqrtSq]
      nlinarith [hqTerm]
    have hcoord : kineticCsWellProductTerminalCoord qa θ (f t) = y t := by
      exact (kineticCsWellProductTerminalHomeomorph qa θ).apply_symm_apply (y t)
    have hboundary :
        ‖(f t).q - qa‖ ^ 2 + ‖(f t).p + θ • ((f t).q - qa)‖ ^ 2 = r ^ 2 := by
      calc
        _ = ‖kineticCsWellProductTerminalCoord qa θ (f t)‖ ^ 2 := by
          rw [kineticCsWellProductTerminalCoord_norm_sq]
        _ = ‖y t‖ ^ 2 := by rw [hcoord]
        _ = r ^ 2 := hcoordNorm
    have hqVector : (f t).q - qa =
        (Real.sqrt (r ^ 2 - t ^ 2) / r) • (x.q - qa) := by
      dsimp [f]
      rw [kineticCsWellProductTerminalCoordInv_apply]
      simp [y, GKEK.Phase.q, GKEK.Phase.mk]
    have hqNew : ‖(f t).q - qa‖ = Real.sqrt (r ^ 2 - t ^ 2) := by
      rw [hqVector, norm_smul, Real.norm_eq_abs, abs_of_pos hc, hq]
      field_simp [ne_of_gt hr]
    have hwNew : (f t).p + θ • ((f t).q - qa) ≠ 0 := by
      have hwVector : (f t).p + θ • ((f t).q - qa) = t • e := by
        dsimp [f]
        rw [kineticCsWellProductTerminalCoordInv_apply]
        simp [y, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
      rw [hwVector]
      intro hzero
      have hnorm := congrArg norm hzero
      rw [norm_zero, norm_smul, Real.norm_eq_abs, abs_of_pos ht, he] at hnorm
      linarith
    refine ⟨f t, hclose, hboundary, ?_, hwNew⟩
    rw [hqNew]
    exact hsqrtLt

private theorem kineticCsWellProductTerminalClosed {d : ℕ}
    (U : GKEK.Pos d → ℝ) (lam : ℝ) (q : GKEK.Pos d)
    (A : Set (GKEK.Phase d)) (hA : GKEK.IsTerminal U lam q A) : IsClosed A := by
  rcases hA.1 with ⟨θ, r, hθ, hr, hEq⟩
  rw [hEq, GKEK.tiltedEllipsoid]
  apply isClosed_le
  · have hq : Continuous (fun x : GKEK.Phase d => x.q - q) :=
      (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).sub continuous_const
    have hp : Continuous (fun x : GKEK.Phase d => x.p + θ • (x.q - q)) :=
      (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).add
        ((continuous_const : Continuous fun _ : GKEK.Phase d => θ).smul hq)
    exact (continuous_norm.comp hq).pow 2 |>.add ((continuous_norm.comp hp).pow 2)
  · exact continuous_const

private theorem kineticCsWellProductFirstContactBoundary {d : ℕ}
    (qa : GKEK.Pos d) (A : Set (GKEK.Phase d))
    (hA : ∃ θ r, 0 < θ ∧ 0 < r ∧ A = GKEK.tiltedEllipsoid qa θ r)
    (f : ℝ → GKEK.Phase d) (u s : ℝ) (hus : u < s)
    (hContact : f u ∈ A)
    (hAvoid : ∀ t, u < t → t < s → f t ∉ A)
    (hcont : ContinuousAt f u) :
    ∃ θ r, 0 < θ ∧ 0 < r ∧ A = GKEK.tiltedEllipsoid qa θ r ∧
      ‖(f u).q - qa‖ ^ 2 + ‖(f u).p + θ • ((f u).q - qa)‖ ^ 2 = r ^ 2 := by
  rcases hA with ⟨θ, r, hθ, hr, hEq⟩
  have hfrontier : f u ∈ frontier A := by
    exact kineticCsWellProductContactFrontier hus hContact hAvoid hcont
  have hContact' : f u ∈ GKEK.tiltedEllipsoid qa θ r := by
    simpa [hEq] using hContact
  have hle : ‖(f u).q - qa‖ ^ 2 + ‖(f u).p + θ • ((f u).q - qa)‖ ^ 2 ≤ r ^ 2 := by
    change ‖(f u).q - qa‖ ^ 2 + ‖(f u).p + θ • ((f u).q - qa)‖ ^ 2 ≤ r ^ 2 at hContact'
    exact hContact'
  have hFcont : Continuous fun x : GKEK.Phase d =>
      ‖x.q - qa‖ ^ 2 + ‖x.p + θ • (x.q - qa)‖ ^ 2 := by
    have hq : Continuous fun x : GKEK.Phase d => x.q - qa :=
      (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).sub continuous_const
    have hp : Continuous fun x : GKEK.Phase d => x.p + θ • (x.q - qa) :=
      (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).add
        ((continuous_const : Continuous fun _ : GKEK.Phase d => θ).smul hq)
    exact (continuous_norm.comp hq).pow 2 |>.add ((continuous_norm.comp hp).pow 2)
  have hOpenSub : IsOpen {x : GKEK.Phase d |
      ‖x.q - qa‖ ^ 2 + ‖x.p + θ • (x.q - qa)‖ ^ 2 < r ^ 2} :=
    isOpen_lt hFcont continuous_const
  have hSub : {x : GKEK.Phase d |
      ‖x.q - qa‖ ^ 2 + ‖x.p + θ • (x.q - qa)‖ ^ 2 < r ^ 2} ⊆ A := by
    intro x hx
    change ‖x.q - qa‖ ^ 2 + ‖x.p + θ • (x.q - qa)‖ ^ 2 < r ^ 2 at hx
    rw [hEq, GKEK.tiltedEllipsoid]
    exact le_of_lt hx
  have hnotInterior : f u ∉ interior A :=
    (mem_frontier_iff_notMem_interior hContact).1 hfrontier
  have hnotlt : ¬ (‖(f u).q - qa‖ ^ 2 +
      ‖(f u).p + θ • ((f u).q - qa)‖ ^ 2 < r ^ 2) := by
    intro hlt
    exact hnotInterior (interior_maximal hSub hOpenSub hlt)
  have hge : r ^ 2 ≤ ‖(f u).q - qa‖ ^ 2 +
      ‖(f u).p + θ • ((f u).q - qa)‖ ^ 2 := le_of_not_gt hnotlt
  refine ⟨θ, r, hθ, hr, hEq, ?_⟩
  exact le_antisymm hle hge

private theorem kineticCsWellProductDimensionPositive {d : ℕ}
    (A B : Set (GKEK.Phase d)) (hAB : Disjoint A B)
    (xA xB : GKEK.Phase d) (hxA : xA ∈ A) (hxB : xB ∈ B) : 0 < d := by
  by_contra hd
  have hd0 : d = 0 := by omega
  subst d
  have hPos : Subsingleton (GKEK.Pos 0) := by infer_instance
  have hPhase : Subsingleton (GKEK.Phase 0) := by
    constructor
    intro x y
    apply (WithLp.equiv 2 (GKEK.Pos 0 × GKEK.Pos 0)).injective
    apply Prod.ext <;> exact hPos.elim _ _
  have hx : xA = xB := hPhase.elim _ _
  exact (Set.disjoint_left.mp hAB) hxA (hx ▸ hxB)

private def kineticCsWellProductAnchorData {d : ℕ}
    (U : GKEK.Pos d → ℝ) (A B : Set (GKEK.Phase d))
    (Hstar rstar : ℝ) (xContact : GKEK.Phase d) (ε : ℝ) : Prop :=
  ∃ Oq Op Oint Oext : Set (GKEK.Pos d),
    IsOpen Oq ∧ IsOpen Op ∧ IsOpen Oint ∧ IsOpen Oext ∧
    Bornology.IsBounded Oq ∧ Bornology.IsBounded Op ∧ Convex ℝ Op ∧
    Oint ⊆ Op ∧ Oext ⊆ Op ∧
    0 < volume Oq ∧ 0 < volume Oint ∧ 0 < volume Oext ∧
    (∀ q ∈ Oq, ∀ p ∈ Oint, GKEK.Phase.mk q p ∈ interior A) ∧
    (∀ q ∈ Oq, ∀ p ∈ Oext,
      GKEK.Phase.mk q p ∉ A ∪ B ∧
        GKEK.ham U (GKEK.Phase.mk q p) < Hstar - rstar / 2) ∧
    (∀ q ∈ Oq, ∀ p ∈ Op,
      GKEK.ham U (GKEK.Phase.mk q p) < Hstar - rstar / 2) ∧
    Disjoint {x : GKEK.Phase d | x.q ∈ Oq ∧ x.p ∈ Op} B ∧
    ∃ xE : GKEK.Phase d, xE.q ∈ Oq ∧ xE.p ∈ Oext ∧ dist xE xContact ≤ ε

private theorem kineticCsWellProductPhaseMkDist {d : ℕ}
    (q p₁ p₂ : GKEK.Pos d) :
    dist (GKEK.Phase.mk q p₁) (GKEK.Phase.mk q p₂) = dist p₁ p₂ := by
  have hdiff : GKEK.Phase.mk q p₁ - GKEK.Phase.mk q p₂ =
      GKEK.Phase.mk 0 (p₁ - p₂) := by
    apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
    apply Prod.ext <;> simp [GKEK.Phase.mk, WithLp.equiv_apply]
  rw [dist_eq_norm, hdiff, dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [GKEK.Phase.mk, WithLp.prod_norm_sq_eq_of_L2]
  simp

private def kineticCsWellProductClamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

private theorem kineticCsWellProductClamp01_mem (t : ℝ) :
    kineticCsWellProductClamp01 t ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact le_max_left _ _
  · exact max_le_iff.mpr ⟨by norm_num, min_le_left _ _⟩

private theorem kineticCsWellProductClamp01_of_mem {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : kineticCsWellProductClamp01 t = t := by
  simp [kineticCsWellProductClamp01, ht.1, ht.2]

private theorem kineticCsWellProductClamp01_le_zero {t : ℝ} (ht : t ≤ 0) :
    kineticCsWellProductClamp01 t = 0 := by
  simp [kineticCsWellProductClamp01, ht]

private theorem kineticCsWellProductClamp01_ge_one {t : ℝ} (ht : 1 ≤ t) :
    kineticCsWellProductClamp01 t = 1 := by
  simp [kineticCsWellProductClamp01, ht]

private theorem kineticCsWellProductClamp01_lipschitz :
    LipschitzWith 1 kineticCsWellProductClamp01 := by
  change LipschitzWith 1 (fun t : ℝ => max 0 (min 1 t))
  simpa using LipschitzWith.max (LipschitzWith.const 0)
    (LipschitzWith.min (LipschitzWith.const 1) LipschitzWith.id)

private theorem kineticCsWellProduct_affineSmulLipschitz {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (a v : E) :
    LipschitzWith ‖v‖₊ (fun t : ℝ => a + t • v) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [dist_eq_norm]
  have hdiff : (a + x • v) - (a + y • v) = (x - y) • v := by module
  rw [hdiff, norm_smul, Real.norm_eq_abs, Real.dist_eq]
  simp [mul_comm]

private theorem kineticCsWellProduct_scaledClampLipschitz (a b : ℝ) :
    LipschitzWith ‖a‖₊
      (fun t : ℝ => kineticCsWellProductClamp01 (a * t + b)) := by
  change LipschitzWith ‖a‖₊
    (kineticCsWellProductClamp01 ∘ fun t : ℝ => a * t + b)
  have hAffine : LipschitzWith ‖a‖₊ (fun t : ℝ => a * t + b) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.dist_eq]
    have h : (a * x + b) - (a * y + b) = a * (x - y) := by ring
    rw [h, abs_mul, show (‖a‖₊ : ℝ) = |a| by simp [Real.norm_eq_abs], Real.dist_eq]
  simpa using kineticCsWellProductClamp01_lipschitz.comp hAffine

private theorem kineticCsWellProductConvexBall {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ x y : E) (ρ t : ℝ)
    (hx : dist x x₀ < ρ) (hy : dist y x₀ < ρ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist ((1 - t) • x + t • y) x₀ < ρ := by
  have hx' : ‖x - x₀‖ < ρ := by simpa [dist_eq_norm] using hx
  have hy' : ‖y - x₀‖ < ρ := by simpa [dist_eq_norm] using hy
  have hrepr : (1 - t) • x + t • y - x₀ =
      (1 - t) • (x - x₀) + t • (y - x₀) := by module
  have hweights : 0 ≤ 1 - t ∧ 0 ≤ t := ⟨by linarith [ht.2], ht.1⟩
  rw [dist_eq_norm, hrepr]
  let M := max ‖x - x₀‖ ‖y - x₀‖
  have hM : M < ρ := max_lt_iff.mpr ⟨hx', hy'⟩
  calc
    ‖(1 - t) • (x - x₀) + t • (y - x₀)‖ ≤
        ‖(1 - t) • (x - x₀)‖ + ‖t • (y - x₀)‖ := norm_add_le _ _
    _ = (1 - t) * ‖x - x₀‖ + t * ‖y - x₀‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hweights.1, abs_of_nonneg hweights.2]
    _ ≤ (1 - t) * M + t * M := add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hweights.1)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hweights.2)
    _ = M := by ring
    _ < ρ := hM

set_option maxHeartbeats 400000 in
-- The three-stage exterior detour has a large composed Lipschitz expression.
private theorem kineticCsWellProductExteriorDetour {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r δ : ℝ) (x₀ y z : E)
    (hr : 0 < r) (hδ : 0 < δ) (hδr : 2 * δ < r)
    (hx₀ : ‖x₀‖ = r)
    (hyclose : dist y x₀ < δ) (hzclose : dist z x₀ < δ)
    (hyout : r < ‖y‖) (hzout : r < ‖z‖) :
    ∃ γ : ℝ → E, ∃ K : NNReal, LipschitzWith K γ ∧ γ 0 = y ∧ γ 1 = z ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        dist (γ t) x₀ < 5 * δ ∧ r < ‖γ t‖ := by
  let R : ℝ := r + 4 * δ
  let sy : ℝ := R / ‖y‖
  let sz : ℝ := R / ‖z‖
  let yR : E := sy • y
  let zR : E := sz • z
  let w₁ : E := yR - y
  let w₂ : E := zR - yR
  let w₃ : E := z - zR
  let c₁ : ℝ → ℝ := fun t => kineticCsWellProductClamp01 (3 * t)
  let c₂ : ℝ → ℝ := fun t => kineticCsWellProductClamp01 (3 * t - 1)
  let c₃ : ℝ → ℝ := fun t => kineticCsWellProductClamp01 (3 * t - 2)
  let γ : ℝ → E := fun t => y + c₁ t • w₁ + c₂ t • w₂ + c₃ t • w₃
  have hyclose' : ‖y - x₀‖ < δ := by simpa [dist_eq_norm] using hyclose
  have hzclose' : ‖z - x₀‖ < δ := by simpa [dist_eq_norm] using hzclose
  have hyNormUpper : ‖y‖ < r + δ := by
    calc
      ‖y‖ = ‖(y - x₀) + x₀‖ := by congr 1; abel
      _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ < δ + r := add_lt_add_of_lt_of_le hyclose' (le_of_eq hx₀)
      _ = r + δ := by ring
  have hzNormUpper : ‖z‖ < r + δ := by
    calc
      ‖z‖ = ‖(z - x₀) + x₀‖ := by congr 1; abel
      _ ≤ ‖z - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ < δ + r := add_lt_add_of_lt_of_le hzclose' (le_of_eq hx₀)
      _ = r + δ := by ring
  have hR : 0 < R := by dsimp [R]; positivity
  have hRbig : r + δ < R := by dsimp [R]; linarith
  have hyNormPos : 0 < ‖y‖ := lt_trans hr hyout
  have hzNormPos : 0 < ‖z‖ := lt_trans hr hzout
  have hsy : 1 < sy := by
    dsimp [sy]
    rw [lt_div_iff₀ hyNormPos]
    nlinarith [hyNormUpper, hRbig]
  have hsz : 1 < sz := by
    dsimp [sz]
    rw [lt_div_iff₀ hzNormPos]
    nlinarith [hzNormUpper, hRbig]
  have hsyPos : 0 < sy := by linarith
  have hszPos : 0 < sz := by linarith
  have hnormyR : ‖yR‖ = R := by
    dsimp [yR, sy]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hyNormPos)]
    exact div_mul_cancel₀ R (ne_of_gt hyNormPos)
  have hnormzR : ‖zR‖ = R := by
    dsimp [zR, sz]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hzNormPos)]
    exact div_mul_cancel₀ R (ne_of_gt hzNormPos)
  let n : E := (r⁻¹) • x₀
  have hn : ‖n‖ = 1 := by
    dsimp [n]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), hx₀]
    field_simp
  have hx₀n : inner ℝ x₀ n = r := by
    dsimp [n]
    rw [real_inner_smul_right, real_inner_self_eq_norm_mul_norm, hx₀]
    field_simp
  have hyproj : r - δ < inner ℝ y n := by
    have habs := abs_real_inner_le_norm (y - x₀) n
    rw [hn] at habs
    have hdiff : inner ℝ (y - x₀) n = inner ℝ y n - r := by rw [inner_sub_left, hx₀n]
    rw [hdiff] at habs
    have habs' : |inner ℝ y n - r| < δ := by
      exact lt_of_le_of_lt habs (by simpa using hyclose')
    rw [abs_lt] at habs'
    linarith
  have hzproj : r - δ < inner ℝ z n := by
    have habs := abs_real_inner_le_norm (z - x₀) n
    rw [hn] at habs
    have hdiff : inner ℝ (z - x₀) n = inner ℝ z n - r := by rw [inner_sub_left, hx₀n]
    rw [hdiff] at habs
    have hnormclose : ‖z - x₀‖ < δ := by simpa [dist_eq_norm] using hzclose
    have habs' : |inner ℝ z n - r| < δ := by
      exact lt_of_le_of_lt habs (by simpa using hnormclose)
    rw [abs_lt] at habs'
    linarith
  have hyprojR : r < inner ℝ yR n := by
    change r < inner ℝ (sy • y) n
    rw [real_inner_smul_left]
    change r < (R / ‖y‖) * inner ℝ y n
    rw [div_mul_eq_mul_div]
    rw [lt_div_iff₀ hyNormPos]
    have hmargin : r * (r + δ) < (r + 4 * δ) * (r - δ) := by
      nlinarith [mul_pos hδ (by linarith : 0 < r - 2 * δ)]
    have hleft : r * ‖y‖ < r * (r + δ) := mul_lt_mul_of_pos_left hyNormUpper hr
    have hright : (r + 4 * δ) * (r - δ) < (r + 4 * δ) * inner ℝ y n :=
      mul_lt_mul_of_pos_left hyproj (by linarith)
    dsimp [R]
    linarith
  have hzprojR : r < inner ℝ zR n := by
    change r < inner ℝ (sz • z) n
    rw [real_inner_smul_left]
    change r < (R / ‖z‖) * inner ℝ z n
    rw [div_mul_eq_mul_div]
    rw [lt_div_iff₀ hzNormPos]
    have hmargin : r * (r + δ) < (r + 4 * δ) * (r - δ) := by
      nlinarith [mul_pos hδ (by linarith : 0 < r - 2 * δ)]
    have hleft : r * ‖z‖ < r * (r + δ) := mul_lt_mul_of_pos_left hzNormUpper hr
    have hright : (r + 4 * δ) * (r - δ) < (r + 4 * δ) * inner ℝ z n :=
      mul_lt_mul_of_pos_left hzproj (by linarith)
    dsimp [R]
    linarith
  have hc₁ : LipschitzWith 3 c₁ := by
    have h := kineticCsWellProduct_scaledClampLipschitz (3 : ℝ) 0
    norm_num at h
    simpa [c₁] using h
  have hc₂ : LipschitzWith 3 c₂ := by
    have h := kineticCsWellProduct_scaledClampLipschitz (3 : ℝ) (-1)
    norm_num at h
    simpa [c₂, sub_eq_add_neg] using h
  have hc₃ : LipschitzWith 3 c₃ := by
    have h := kineticCsWellProduct_scaledClampLipschitz (3 : ℝ) (-2)
    norm_num at h
    simpa [c₃, sub_eq_add_neg] using h
  have hterm₁ : LipschitzWith (3 * ‖w₁‖₊) (fun t : ℝ => c₁ t • w₁) := by
    simpa [Function.comp_def, mul_comm] using
      (kineticCsWellProduct_affineSmulLipschitz (0 : E) w₁).comp hc₁
  have hterm₂ : LipschitzWith (3 * ‖w₂‖₊) (fun t : ℝ => c₂ t • w₂) := by
    simpa [Function.comp_def, mul_comm] using
      (kineticCsWellProduct_affineSmulLipschitz (0 : E) w₂).comp hc₂
  have hterm₃ : LipschitzWith (3 * ‖w₃‖₊) (fun t : ℝ => c₃ t • w₃) := by
    simpa [Function.comp_def, mul_comm] using
      (kineticCsWellProduct_affineSmulLipschitz (0 : E) w₃).comp hc₃
  have hγLip : LipschitzWith (3 * ‖w₁‖₊ + 3 * ‖w₂‖₊ + 3 * ‖w₃‖₊) γ := by
    have hbase : LipschitzWith (3 * ‖w₁‖₊ + 3 * ‖w₂‖₊)
        (fun t : ℝ => y + c₁ t • w₁ + c₂ t • w₂) := by
      simpa [add_assoc] using
        ((LipschitzWith.const y).add hterm₁).add hterm₂
    simpa [γ, add_assoc] using hbase.add hterm₃
  have hc₁first (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (1 / 3)) : c₁ t = 3 * t := by
    change kineticCsWellProductClamp01 (3 * t) = 3 * t
    apply kineticCsWellProductClamp01_of_mem
    constructor <;> nlinarith [ht.1, ht.2]
  have hc₂first (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (1 / 3)) : c₂ t = 0 := by
    apply kineticCsWellProductClamp01_le_zero
    nlinarith [ht.2]
  have hc₃first (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (1 / 3)) : c₃ t = 0 := by
    apply kineticCsWellProductClamp01_le_zero
    nlinarith [ht.2]
  have hc₁middle (t : ℝ) (ht : t ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)) : c₁ t = 1 := by
    apply kineticCsWellProductClamp01_ge_one
    nlinarith [ht.1]
  have hc₂middle (t : ℝ) (ht : t ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)) : c₂ t = 3 * t - 1 := by
    change kineticCsWellProductClamp01 (3 * t - 1) = 3 * t - 1
    apply kineticCsWellProductClamp01_of_mem
    constructor <;> nlinarith [ht.1, ht.2]
  have hc₃middle (t : ℝ) (ht : t ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)) : c₃ t = 0 := by
    apply kineticCsWellProductClamp01_le_zero
    nlinarith [ht.2]
  have hc₁last (t : ℝ) (ht : t ∈ Set.Icc (2 / 3 : ℝ) 1) : c₁ t = 1 := by
    apply kineticCsWellProductClamp01_ge_one
    nlinarith [ht.1]
  have hc₂last (t : ℝ) (ht : t ∈ Set.Icc (2 / 3 : ℝ) 1) : c₂ t = 1 := by
    apply kineticCsWellProductClamp01_ge_one
    nlinarith [ht.1]
  have hc₃last (t : ℝ) (ht : t ∈ Set.Icc (2 / 3 : ℝ) 1) : c₃ t = 3 * t - 2 := by
    change kineticCsWellProductClamp01 (3 * t - 2) = 3 * t - 2
    apply kineticCsWellProductClamp01_of_mem
    constructor <;> nlinarith [ht.1, ht.2]
  have hγ0 : γ 0 = y := by simp [γ, c₁, c₂, c₃, kineticCsWellProductClamp01]
  have hγ1 : γ 1 = z := by
    have h1 : c₁ 1 = 1 := by apply kineticCsWellProductClamp01_ge_one; norm_num [c₁]
    have h2 : c₂ 1 = 1 := by apply kineticCsWellProductClamp01_ge_one; norm_num [c₂]
    have h3 : c₃ 1 = 1 := by apply kineticCsWellProductClamp01_ge_one; norm_num [c₃]
    change y + c₁ 1 • w₁ + c₂ 1 • w₂ + c₃ 1 • w₃ = z
    rw [h1, h2, h3]
    simp [w₁, w₂, w₃]
  have hyRclose : dist yR x₀ < 5 * δ := by
    have hstep : dist yR y = R - ‖y‖ := by
      rw [dist_eq_norm, show yR - y = (sy - 1) • y by simp [yR]; module]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hsy])]
      dsimp [sy]
      field_simp [ne_of_gt hyNormPos]
    calc
      dist yR x₀ ≤ dist yR y + dist y x₀ := dist_triangle _ _ _
      _ = R - ‖y‖ + dist y x₀ := by rw [hstep]
      _ < 5 * δ := by dsimp [R]; nlinarith [hyout, hyclose]
  have hzRclose : dist zR x₀ < 5 * δ := by
    have hstep : dist zR z = R - ‖z‖ := by
      rw [dist_eq_norm, show zR - z = (sz - 1) • z by simp [zR]; module]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hsz])]
      dsimp [sz]
      field_simp [ne_of_gt hzNormPos]
    calc
      dist zR x₀ ≤ dist zR z + dist z x₀ := dist_triangle _ _ _
      _ = R - ‖z‖ + dist z x₀ := by rw [hstep]
      _ < 5 * δ := by dsimp [R]; nlinarith [hzout, hzclose]
  refine ⟨γ, _, hγLip, hγ0, hγ1, ?_⟩
  intro t ht
  have htcase : t ∈ Set.Icc (0 : ℝ) (1 / 3) ∨
      t ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) ∨ t ∈ Set.Icc (2 / 3 : ℝ) 1 := by
    rcases ht with ⟨ht0, ht1⟩
    by_cases h₁ : t ≤ 1 / 3
    · exact Or.inl ⟨ht0, h₁⟩
    · by_cases h₂ : t ≤ 2 / 3
      · exact Or.inr (Or.inl ⟨le_of_not_ge h₁, h₂⟩)
      · exact Or.inr (Or.inr ⟨le_of_not_ge h₂, ht1⟩)
  rcases htcase with htfirst | htmiddle | htlast
  · have hγfirst : γ t = y + (3 * t) • (yR - y) := by
      simp [γ, hc₁first t htfirst, hc₂first t htfirst,
        hc₃first t htfirst, w₁]
    rw [hγfirst]
    have htweight : 0 ≤ 3 * t ∧ 3 * t ≤ 1 := by constructor <;> nlinarith [htfirst.1, htfirst.2]
    have hconv : y + (3 * t) • (yR - y) =
        (1 - 3 * t) • y + (3 * t) • yR := by module
    rw [hconv]
    constructor
    · exact kineticCsWellProductConvexBall x₀ y yR (5 * δ) (3 * t)
        (lt_trans hyclose (by linarith [hδ])) hyRclose htweight
    · let a : ℝ := 1 - 3 * t + (3 * t) * sy
      have ha1 : 1 ≤ a := by dsimp [a]; nlinarith [htweight.1, hsy]
      have haPos : 0 < a := lt_of_lt_of_le (by norm_num) ha1
      have hrepr : (1 - 3 * t) • y + (3 * t) • yR = a • y := by
        dsimp [a, yR]
        module
      rw [hrepr, norm_smul, Real.norm_eq_abs, abs_of_pos haPos]
      have hmul : ‖y‖ ≤ a * ‖y‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right ha1 (norm_nonneg y)
      linarith [hyout, hmul]
  · have hb : 0 ≤ 3 * t - 1 ∧ 3 * t - 1 ≤ 1 := by constructor <;> nlinarith [htmiddle.1, htmiddle.2]
    have hγform : γ t = yR + (3 * t - 1) • (zR - yR) := by
      simp [γ, hc₁middle t htmiddle, hc₂middle t htmiddle, hc₃middle t htmiddle, w₁, w₂]
    have hconvGeom : yR + (3 * t - 1) • (zR - yR) =
        (1 - (3 * t - 1)) • yR + (3 * t - 1) • zR := by module
    rw [hγform]
    have hmidproj : r < inner ℝ (yR + (3 * t - 1) • (zR - yR)) n := by
      have hconv : inner ℝ (yR + (3 * t - 1) • (zR - yR)) n =
          (1 - (3 * t - 1)) * inner ℝ yR n + (3 * t - 1) * inner ℝ zR n := by
        simp only [inner_add_left, real_inner_smul_left, inner_sub_left]
        ring
      rw [hconv]
      let m := min (inner ℝ yR n) (inner ℝ zR n)
      have hm : r < m := lt_min hyprojR hzprojR
      have hm₁ : m ≤ inner ℝ yR n := min_le_left _ _
      have hm₂ : m ≤ inner ℝ zR n := min_le_right _ _
      have hweight : 0 ≤ 1 - (3 * t - 1) := by linarith [hb.2]
      have hcomb : m ≤ (1 - (3 * t - 1)) * inner ℝ yR n +
          (3 * t - 1) * inner ℝ zR n := by
        calc
          m = (1 - (3 * t - 1)) * m + (3 * t - 1) * m := by ring
          _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hm₁ hweight)
            (mul_le_mul_of_nonneg_left hm₂ hb.1)
      exact lt_of_lt_of_le hm hcomb
    have hmidclose := kineticCsWellProductConvexBall x₀ yR zR (5 * δ)
      (3 * t - 1) hyRclose hzRclose hb
    constructor
    · simpa [hconvGeom] using hmidclose
    · have hnorm : inner ℝ (yR + (3 * t - 1) • (zR - yR)) n ≤
          ‖yR + (3 * t - 1) • (zR - yR)‖ := by
        calc
          inner ℝ (yR + (3 * t - 1) • (zR - yR)) n ≤
              ‖yR + (3 * t - 1) • (zR - yR)‖ * ‖n‖ := real_inner_le_norm _ _
          _ = _ := by rw [hn]; ring
      exact lt_of_lt_of_le hmidproj hnorm
  · have hweight : 0 ≤ 3 * t - 2 ∧ 3 * t - 2 ≤ 1 := by
      constructor <;> linarith [htlast.1, htlast.2]
    have hγform : γ t = zR + (3 * t - 2) • (z - zR) := by
      simp [γ, hc₁last t htlast, hc₂last t htlast, hc₃last t htlast, w₁, w₂, w₃]
    rw [hγform]
    have hconv : zR + (3 * t - 2) • (z - zR) =
        (1 - (3 * t - 2)) • zR + (3 * t - 2) • z := by module
    rw [hconv]
    constructor
    · exact kineticCsWellProductConvexBall x₀ zR z (5 * δ) (3 * t - 2)
        hzRclose (lt_trans hzclose (by linarith [hδ])) hweight
    · let a : ℝ := (1 - (3 * t - 2)) * sz + (3 * t - 2)
      have hweight' : 0 ≤ 1 - (3 * t - 2) := by linarith [hweight.2]
      have ha1 : 1 ≤ a := by
        rw [show a = 1 + (1 - (3 * t - 2)) * (sz - 1) by dsimp [a]; ring]
        have hp : 0 ≤ (1 - (3 * t - 2)) * (sz - 1) :=
          mul_nonneg hweight' (le_of_lt (sub_pos.mpr hsz))
        linarith
      have haPos : 0 < a := lt_of_lt_of_le (by norm_num) ha1
      have hrepr : (1 - (3 * t - 2)) • zR + (3 * t - 2) • z = a • z := by
        rw [show zR = sz • z by rfl, smul_smul, ← add_smul]
      rw [hrepr, norm_smul, Real.norm_eq_abs, abs_of_pos haPos]
      have hmul : ‖z‖ ≤ a * ‖z‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right ha1 (norm_nonneg z)
      linarith [hzout, hmul]

private theorem kineticCsWellProductLocalExteriorRoute {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa : GKEK.Pos d)
    (A B : Set (GKEK.Phase d))
    (θ r : ℝ) (hAeq : A = GKEK.tiltedEllipsoid qa θ r)
    (hθ : 0 < θ) (hr : 0 < r)
    (Hstar rtilde : ℝ)
    (f : ℝ → GKEK.Phase d) (u v : ℝ) (xE : GKEK.Phase d)
    (hBoundary : ‖(f u).q - qa‖ ^ 2 +
      ‖(f u).p + θ • ((f u).q - qa)‖ ^ 2 = r ^ 2)
    (hfOutside : f v ∉ A) (hEOutside : xE ∉ A)
    (δ : ℝ) (hδ : 0 < δ) (hδr : 2 * δ < r)
    (hStartClose : dist (kineticCsWellProductTerminalCoord qa θ (f v))
      (kineticCsWellProductTerminalCoord qa θ (f u)) < δ)
    (hEndClose : dist (kineticCsWellProductTerminalCoord qa θ xE)
      (kineticCsWellProductTerminalCoord qa θ (f u)) < δ)
    (hLocal : ∀ y, dist y (kineticCsWellProductTerminalCoord qa θ (f u)) < 5 * δ →
      GKEK.ham U (kineticCsWellProductTerminalCoordInv qa θ y) < Hstar - rtilde / 2 ∧
      kineticCsWellProductTerminalCoordInv qa θ y ∉ B) :
    ∃ sigma : ℝ → GKEK.Phase d, ∃ K : NNReal,
      LipschitzWith K sigma ∧ sigma 0 = f v ∧ sigma 1 = xE ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        sigma t ∉ A ∪ B ∧
          GKEK.ham U (sigma t) < Hstar - rtilde / 2 := by
  let H := kineticCsWellProductTerminalHomeomorph qa θ
  let y₀ := kineticCsWellProductTerminalCoord qa θ (f u)
  let y := kineticCsWellProductTerminalCoord qa θ (f v)
  let z := kineticCsWellProductTerminalCoord qa θ xE
  have hy₀ : ‖y₀‖ = r := by
    have hsq := kineticCsWellProductTerminalCoord_norm_sq qa θ (f u)
    rw [hBoundary] at hsq
    nlinarith [norm_nonneg y₀]
  have hmemStart : y ∉ Metric.closedBall (0 : GKEK.Phase d) r := by
    intro hyball
    apply hfOutside
    rw [hAeq]
    exact (kineticCsWellProductTerminalMemIff qa θ r hθ hr (f v)).mpr hyball
  have hmemEnd : z ∉ Metric.closedBall (0 : GKEK.Phase d) r := by
    intro hzball
    apply hEOutside
    rw [hAeq]
    exact (kineticCsWellProductTerminalMemIff qa θ r hθ hr xE).mpr hzball
  have hyout : r < ‖y‖ := by
    have hy' : ¬ ‖y‖ ≤ r := by
      intro hle
      exact hmemStart (by simpa [Metric.mem_closedBall, dist_eq_norm] using hle)
    exact lt_of_not_ge hy'
  have hzout : r < ‖z‖ := by
    have hz' : ¬ ‖z‖ ≤ r := by
      intro hle
      exact hmemEnd (by simpa [Metric.mem_closedBall, dist_eq_norm] using hle)
    exact lt_of_not_ge hz'
  obtain ⟨γ, Kγ, hγLip, hγ0, hγ1, hγ⟩ :=
    kineticCsWellProductExteriorDetour r δ y₀ y z hr hδ hδr hy₀
      (by simpa [y, y₀] using hStartClose) (by simpa [z, y₀] using hEndClose)
      hyout hzout
  obtain ⟨KInv, hInvLip⟩ := kineticCsWellProductTerminalCoordInv_lipschitz qa θ
  let sigma : ℝ → GKEK.Phase d := fun t => H.symm (γ t)
  have hSigmaEq (t : ℝ) : sigma t =
      kineticCsWellProductTerminalCoordInv qa θ (γ t) := rfl
  have hSigmaLip : LipschitzWith (KInv * Kγ) sigma := by
    change LipschitzWith (KInv * Kγ)
      (kineticCsWellProductTerminalCoordInv qa θ ∘ γ)
    exact hInvLip.comp hγLip
  have hsigma0 : sigma 0 = f v := by
    dsimp [sigma, H]
    rw [hγ0]
    exact (kineticCsWellProductTerminalHomeomorph qa θ).symm_apply_apply (f v)
  have hsigma1 : sigma 1 = xE := by
    dsimp [sigma, H]
    rw [hγ1]
    exact (kineticCsWellProductTerminalHomeomorph qa θ).symm_apply_apply xE
  refine ⟨sigma, KInv * Kγ, hSigmaLip, hsigma0, hsigma1, ?_⟩
  intro t ht
  have hγt := hγ t ht
  have hcoord : kineticCsWellProductTerminalCoord qa θ (sigma t) = γ t := by
    dsimp [sigma, H]
    exact (kineticCsWellProductTerminalHomeomorph qa θ).apply_symm_apply (γ t)
  have hnotA : sigma t ∉ A := by
    intro hmem
    have hball : kineticCsWellProductTerminalCoord qa θ (sigma t) ∈
        Metric.closedBall (0 : GKEK.Phase d) r := by
      rw [hAeq] at hmem
      exact (kineticCsWellProductTerminalMemIff qa θ r hθ hr (sigma t)).mp hmem
    rw [hcoord] at hball
    have hle : ‖γ t‖ ≤ r := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hball
    exact (not_le_of_gt hγt.2) hle
  have hloc := hLocal (γ t) (by simpa [y₀] using hγt.1)
  refine ⟨not_or.mpr ⟨hnotA, ?_⟩, ?_⟩
  · rw [hSigmaEq]
    exact hloc.2
  · rw [hSigmaEq]
    exact hloc.1

private theorem kineticCsWellProductHamiltonianContinuous {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hStanding : GKEK.Standing U qa qb) :
    Continuous (GKEK.ham U) := by
  have hq : Continuous fun x : GKEK.Phase d => x.q :=
    WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
  have hp : Continuous fun x : GKEK.Phase d => x.p :=
    WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
  change Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
  exact (hStanding.lip.continuous.comp hq).add
    ((continuous_norm.comp hp).pow 2 |>.div_const 2)

private theorem kineticCsWellProductProductBallNeighborhood
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {S : Set (X × Y)} (hS : IsOpen S) {x : X} {y : Y}
    (hxy : (x, y) ∈ S) :
    ∃ rx ry : ℝ, 0 < rx ∧ 0 < ry ∧
      Metric.ball x rx ×ˢ Metric.ball y ry ⊆ S := by
  have hnhds : S ∈ 𝓝 (x, y) := hS.mem_nhds hxy
  obtain ⟨Vx, hVx, Vy, hVy, hVsub⟩ := mem_nhds_prod_iff.mp hnhds
  obtain ⟨rx, hrx, hballx⟩ := Metric.mem_nhds_iff.mp hVx
  obtain ⟨ry, hry, hbally⟩ := Metric.mem_nhds_iff.mp hVy
  exact ⟨rx, ry, hrx, hry, fun z hz => hVsub ⟨hballx hz.1, hbally hz.2⟩⟩

private noncomputable def kineticCsWellProductEllipsoidValue {d : ℕ}
    (qa : GKEK.Pos d) (θ : ℝ) (z : GKEK.Pos d × GKEK.Pos d) : ℝ :=
  ‖z.1 - qa‖ ^ 2 + ‖z.2 + θ • (z.1 - qa)‖ ^ 2

private theorem kineticCsWellProductEllipsoidValueContinuous {d : ℕ}
    (qa : GKEK.Pos d) (θ : ℝ) :
    Continuous (kineticCsWellProductEllipsoidValue qa θ) := by
  have hq : Continuous fun z : GKEK.Pos d × GKEK.Pos d => z.1 - qa :=
    continuous_fst.sub continuous_const
  have hp : Continuous fun z : GKEK.Pos d × GKEK.Pos d => z.2 + θ • (z.1 - qa) :=
    continuous_snd.add ((continuous_const : Continuous fun _ => θ).smul hq)
  exact ((continuous_norm.comp hq).pow 2).add ((continuous_norm.comp hp).pow 2)

set_option maxHeartbeats 400000 in
-- The Euclidean `WithLp` product-set coercions require additional reduction
-- while Lean checks the nested neighborhood data.
/-- The well product step in the proof of Lemma (cp:lem:kinetic-cs-access): from a noncharacteristic
point on a terminal ellipsoid boundary, construct fixed interior and exterior momentum subballs in a
low-energy product neighborhood. This conditional helper does not include the exterior route
required by the full statement of the lemma. -/
theorem kineticCsWellProductAnchorProduct {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hStanding : GKEK.Standing U qa qb)
    (A B : Set (GKEK.Phase d))
    (θ r : ℝ) (hAeq : A = GKEK.tiltedEllipsoid qa θ r)
    (_hθ : 0 < θ) (_hr : 0 < r)
    (hOtherClosed : IsClosed B)
    (hAB : Disjoint A B) (Hstar rstar rtilde : ℝ)
    (hScale : 0 < rtilde ∧ 100 * rtilde < rstar)
    (hTerminalLow : ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hstar - rstar)
    (x₀ : GKEK.Phase d) (hx₀A : x₀ ∈ A)
    (hx₀Boundary :
      ‖x₀.q - qa‖ ^ 2 + ‖x₀.p + θ • (x₀.q - qa)‖ ^ 2 = r ^ 2)
    (η : ℝ) (hη : 0 < η)
    (hnormal : x₀.p + θ • (x₀.q - qa) ≠ 0) :
    ∃ Oq Op Oint Oext : Set (GKEK.Pos d),
      IsOpen Oq ∧ IsOpen Op ∧ IsOpen Oint ∧ IsOpen Oext ∧
      Bornology.IsBounded Oq ∧ Bornology.IsBounded Op ∧ Convex ℝ Op ∧
      Oint ⊆ Op ∧ Oext ⊆ Op ∧
      0 < volume Oq ∧ 0 < volume Oint ∧ 0 < volume Oext ∧
      (∀ q ∈ Oq, ∀ p ∈ Oint, GKEK.Phase.mk q p ∈ interior A) ∧
      (∀ q ∈ Oq, ∀ p ∈ Oext,
        GKEK.Phase.mk q p ∉ A ∪ B ∧
          GKEK.ham U (GKEK.Phase.mk q p) < Hstar - rstar / 2) ∧
      (∀ q ∈ Oq, ∀ p ∈ Op, GKEK.ham U (GKEK.Phase.mk q p) < Hstar - rstar / 2) ∧
      Disjoint {x : GKEK.Phase d | x.q ∈ Oq ∧ x.p ∈ Op} B ∧
      ∃ xE : GKEK.Phase d, xE.q ∈ Oq ∧ xE.p ∈ Oext ∧ dist xE x₀ ≤ η := by
  have hrstar : 0 < rstar :=
    lt_trans (mul_pos (by norm_num : 0 < (100 : ℝ)) hScale.1) hScale.2
  have hOtherNot : x₀ ∉ B := by
    intro hxB
    exact (Set.disjoint_left.mp hAB) hx₀A hxB
  have hHamiltonianCont : Continuous (GKEK.ham U) :=
    kineticCsWellProductHamiltonianContinuous U qa qb hStanding
  let Ω : Set (GKEK.Phase d) :=
    {x | GKEK.ham U x < Hstar - rstar / 2} ∩ Bᶜ
  have hΩopen : IsOpen Ω := by
    apply (isOpen_lt hHamiltonianCont continuous_const).inter
    exact hOtherClosed.isOpen_compl
  have hx₀Ω : x₀ ∈ Ω := by
    constructor
    · exact lt_of_le_of_lt (hTerminalLow x₀ (Or.inl hx₀A)) (by linarith)
    · exact hOtherNot
  have hPhaseMk : Continuous (fun z : GKEK.Pos d × GKEK.Pos d =>
      GKEK.Phase.mk z.1 z.2) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm.continuous
  let q₀ : GKEK.Pos d := x₀.q
  let p₀ : GKEK.Pos d := x₀.p
  have hLowPairOpen : IsOpen
      {z : GKEK.Pos d × GKEK.Pos d | GKEK.Phase.mk z.1 z.2 ∈ Ω} :=
    hΩopen.preimage hPhaseMk
  have hLowPairMem : (q₀, p₀) ∈
      {z : GKEK.Pos d × GKEK.Pos d | GKEK.Phase.mk z.1 z.2 ∈ Ω} := by
    exact hx₀Ω
  obtain ⟨ρq₀, ρp₀, hρq₀, hρp₀, hLowBalls⟩ :=
    kineticCsWellProductProductBallNeighborhood hLowPairOpen hLowPairMem
  have hq₀Eq : q₀ = x₀.q := rfl
  have hp₀Eq : p₀ = x₀.p := rfl
  have hwpos : 0 < ‖p₀ + θ • (q₀ - qa)‖ := by
    rw [hq₀Eq, hp₀Eq]
    exact norm_pos_iff.mpr hnormal
  let w₀ : GKEK.Pos d := p₀ + θ • (q₀ - qa)
  let e : GKEK.Pos d := (‖w₀‖⁻¹) • w₀
  have he : ‖e‖ = 1 := by
    change ‖(‖w₀‖⁻¹) • w₀‖ = 1
    calc
      ‖(‖w₀‖⁻¹) • w₀‖ = |‖w₀‖⁻¹| * ‖w₀‖ := norm_smul _ _
      _ = ‖w₀‖⁻¹ * ‖w₀‖ := by rw [abs_of_pos (inv_pos.mpr hwpos)]
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hwpos)
  let a : ℝ := min (min (‖w₀‖ / 2) (ρp₀ / 8)) η
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have haw : a < ‖w₀‖ := by
    dsimp [a]
    calc
      min (min (‖w₀‖ / 2) (ρp₀ / 8)) η ≤ min (‖w₀‖ / 2) (ρp₀ / 8) := min_le_left _ _
      _ ≤ ‖w₀‖ / 2 := min_le_left _ _
      _ < ‖w₀‖ := by linarith [hwpos]
  have haP : a ≤ ρp₀ / 8 := by
    dsimp [a]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have haη : a ≤ η := by
    dsimp [a]
    exact min_le_right _ _
  let pIn : GKEK.Pos d := p₀ - a • e
  let pExt : GKEK.Pos d := p₀ + a • e
  have hwrepr : w₀ = ‖w₀‖ • e := by
    dsimp [e]
    rw [smul_smul]
    rw [mul_inv_cancel₀ (ne_of_gt hwpos), one_smul]
  have hwshift : p₀ + θ • (q₀ - qa) = w₀ := rfl
  have hwIn : pIn + θ • (q₀ - qa) = (‖w₀‖ - a) • e := by
    calc
      pIn + θ • (q₀ - qa) = (p₀ + θ • (q₀ - qa)) - a • e := by
        dsimp [pIn]
        module
      _ = w₀ - a • e := by rw [hwshift]
      _ = (‖w₀‖ - a) • e := by
        calc
          w₀ - a • e = ‖w₀‖ • e - a • e :=
            congrArg (fun v : GKEK.Pos d => v - a • e) hwrepr
          _ = (‖w₀‖ - a) • e := by module
  have hwExt : pExt + θ • (q₀ - qa) = (‖w₀‖ + a) • e := by
    calc
      pExt + θ • (q₀ - qa) = (p₀ + θ • (q₀ - qa)) + a • e := by
        dsimp [pExt]
        module
      _ = w₀ + a • e := by rw [hwshift]
      _ = (‖w₀‖ + a) • e := by
        calc
          w₀ + a • e = ‖w₀‖ • e + a • e :=
            congrArg (fun v : GKEK.Pos d => v + a • e) hwrepr
          _ = (‖w₀‖ + a) • e := by module
  have hnormIn : ‖pIn + θ • (q₀ - qa)‖ = ‖w₀‖ - a := by
    rw [hwIn, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr haw)]
    simp [he]
  have hnormExt : ‖pExt + θ • (q₀ - qa)‖ = ‖w₀‖ + a := by
    rw [hwExt, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    simp [he]
  have hboundary' : ‖q₀ - qa‖ ^ 2 + ‖w₀‖ ^ 2 = r ^ 2 := by
    simpa [q₀, p₀, w₀] using hx₀Boundary
  have hinsideCenter :
      kineticCsWellProductEllipsoidValue qa θ (q₀, pIn) < r ^ 2 := by
    dsimp [kineticCsWellProductEllipsoidValue]
    rw [hnormIn]
    have hdelta : 0 < a * (2 * ‖w₀‖ - a) := mul_pos ha (by linarith [haw])
    nlinarith [hboundary', hdelta]
  have hexteriorCenter :
      r ^ 2 < kineticCsWellProductEllipsoidValue qa θ (q₀, pExt) := by
    dsimp [kineticCsWellProductEllipsoidValue]
    rw [hnormExt]
    have hdelta : 0 < a * (2 * ‖w₀‖ + a) := by positivity
    nlinarith [hboundary', hdelta]
  let SIn : Set (GKEK.Pos d × GKEK.Pos d) :=
    {z | kineticCsWellProductEllipsoidValue qa θ z < r ^ 2}
  let SOut : Set (GKEK.Pos d × GKEK.Pos d) :=
    {z | r ^ 2 < kineticCsWellProductEllipsoidValue qa θ z}
  have hSInOpen : IsOpen SIn := isOpen_lt
    (kineticCsWellProductEllipsoidValueContinuous qa θ) continuous_const
  have hSOutOpen : IsOpen SOut := isOpen_lt continuous_const
    (kineticCsWellProductEllipsoidValueContinuous qa θ)
  obtain ⟨ρqIn, ρpIn, hρqIn, hρpIn, hInBalls⟩ :=
    kineticCsWellProductProductBallNeighborhood hSInOpen hinsideCenter
  obtain ⟨ρqOut, ρpOut, hρqOut, hρpOut, hOutBalls⟩ :=
    kineticCsWellProductProductBallNeighborhood hSOutOpen hexteriorCenter
  let ρq : ℝ := min ρq₀ (min ρqIn ρqOut)
  let ρint : ℝ := min ρpIn (ρp₀ / 4)
  let ρext : ℝ := min ρpOut (ρp₀ / 4)
  have hρqpos : 0 < ρq := by
    dsimp [ρq]
    exact lt_min hρq₀ (lt_min hρqIn hρqOut)
  have hρintpos : 0 < ρint := by
    dsimp [ρint]
    positivity
  have hρextpos : 0 < ρext := by
    dsimp [ρext]
    positivity
  let Oq : Set (GKEK.Pos d) := Metric.ball q₀ ρq
  let Op : Set (GKEK.Pos d) := Metric.ball p₀ ρp₀
  let Oint : Set (GKEK.Pos d) := Metric.ball pIn ρint
  let Oext : Set (GKEK.Pos d) := Metric.ball pExt ρext
  have hOqOpen : IsOpen Oq := Metric.isOpen_ball
  have hOpOpen : IsOpen Op := Metric.isOpen_ball
  have hOintOpen : IsOpen Oint := Metric.isOpen_ball
  have hOextOpen : IsOpen Oext := Metric.isOpen_ball
  have hOqBounded : Bornology.IsBounded Oq := isBounded_ball
  have hOpBounded : Bornology.IsBounded Op := isBounded_ball
  have hOpConvex : Convex ℝ Op := convex_ball _ _
  have hρqLow : ρq ≤ ρq₀ := by dsimp [ρq]; exact min_le_left _ _
  have hρqInside : ρq ≤ ρqIn := by
    dsimp [ρq]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hρqOutside : ρq ≤ ρqOut := by
    dsimp [ρq]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hOqLow : Oq ⊆ Metric.ball q₀ ρq₀ :=
    Metric.ball_subset_ball hρqLow
  have hOqInside : Oq ⊆ Metric.ball q₀ ρqIn :=
    Metric.ball_subset_ball hρqInside
  have hOqOutside : Oq ⊆ Metric.ball q₀ ρqOut :=
    Metric.ball_subset_ball hρqOutside
  have hρintLocal : ρint ≤ ρpIn := by dsimp [ρint]; exact min_le_left _ _
  have hρextLocal : ρext ≤ ρpOut := by dsimp [ρext]; exact min_le_left _ _
  have hρintLow : ρint ≤ ρp₀ / 4 := by dsimp [ρint]; exact min_le_right _ _
  have hρextLow : ρext ≤ ρp₀ / 4 := by dsimp [ρext]; exact min_le_right _ _
  have hdistIn : dist pIn p₀ = a := by
    have hshift : pIn - p₀ = -(a • e) := by dsimp [pIn]; module
    rw [dist_eq_norm, hshift, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos ha]
    simp [he]
  have hdistExt : dist pExt p₀ = a := by
    have hshift : pExt - p₀ = a • e := by dsimp [pExt]; module
    rw [dist_eq_norm, hshift, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    simp [he]
  have hOintSub : Oint ⊆ Op := by
    intro p hp
    have hp' : dist p pIn < ρint := by simpa [Oint, Metric.mem_ball] using hp
    have htri := dist_triangle p pIn p₀
    rw [hdistIn] at htri
    have hsmall : dist p pIn + a < ρp₀ := by
      have : dist p pIn < ρp₀ / 4 := lt_of_lt_of_le hp' hρintLow
      linarith [haP]
    exact (Metric.mem_ball.mpr (lt_of_le_of_lt htri hsmall))
  have hOextSub : Oext ⊆ Op := by
    intro p hp
    have hp' : dist p pExt < ρext := by simpa [Oext, Metric.mem_ball] using hp
    have htri := dist_triangle p pExt p₀
    rw [hdistExt] at htri
    have hsmall : dist p pExt + a < ρp₀ := by
      have : dist p pExt < ρp₀ / 4 := lt_of_lt_of_le hp' hρextLow
      linarith [haP]
    exact (Metric.mem_ball.mpr (lt_of_le_of_lt htri hsmall))
  have hOqVol : 0 < volume Oq := Metric.measure_ball_pos volume q₀ hρqpos
  have hOintVol : 0 < volume Oint := Metric.measure_ball_pos volume pIn hρintpos
  have hOextVol : 0 < volume Oext := Metric.measure_ball_pos volume pExt hρextpos
  have hOqOpLow : Oq ×ˢ Op ⊆
      {z : GKEK.Pos d × GKEK.Pos d | GKEK.Phase.mk z.1 z.2 ∈ Ω} := by
    intro z hz
    exact hLowBalls ⟨hOqLow hz.1, hz.2⟩
  have hOqOpInside : Oq ×ˢ Oint ⊆ SIn := by
    intro z hz
    exact hInBalls ⟨hOqInside hz.1,
      Metric.ball_subset_ball hρintLocal hz.2⟩
  have hOqOpOutside : Oq ×ˢ Oext ⊆ SOut := by
    intro z hz
    exact hOutBalls ⟨hOqOutside hz.1,
      Metric.ball_subset_ball hρextLocal hz.2⟩
  have hProductLow : ∀ q ∈ Oq, ∀ p ∈ Op,
      GKEK.ham U (GKEK.Phase.mk q p) < Hstar - rstar / 2 := by
    intro q hq p hp
    have hpair : (q, p) ∈ Metric.ball q₀ ρq₀ ×ˢ Metric.ball p₀ ρp₀ :=
      ⟨hOqLow hq, hp⟩
    have hmem := hLowBalls hpair
    change GKEK.Phase.mk q p ∈ Ω at hmem
    have hΩ := hmem
    exact hΩ.1
  have hProductOther : Disjoint {x : GKEK.Phase d | x.q ∈ Oq ∧ x.p ∈ Op} B := by
    apply Set.disjoint_left.mpr
    intro x hx hxB
    have hpair : (x.q, x.p) ∈ Metric.ball q₀ ρq₀ ×ˢ Metric.ball p₀ ρp₀ :=
      ⟨hOqLow hx.1, hx.2⟩
    have hmem := hLowBalls hpair
    change GKEK.Phase.mk x.q x.p ∈ Ω at hmem
    have hΩmk := hmem
    have hmkx : GKEK.Phase.mk x.q x.p = x := by
      apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
      apply Prod.ext
      · simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
          WithLp.equiv_apply, WithLp.ofLp_fst]
      · simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
          WithLp.equiv_apply, WithLp.ofLp_snd]
    rw [hmkx] at hΩmk
    exact hΩmk.2 hxB
  have hInterior : ∀ q ∈ Oq, ∀ p ∈ Oint,
      GKEK.Phase.mk q p ∈ interior A := by
    intro q hq p hp
    let W : Set (GKEK.Phase d) := {x | x.q ∈ Oq ∧ x.p ∈ Oint}
    have hWopen : IsOpen W := by
      change IsOpen ((fun x : GKEK.Phase d => x.q) ⁻¹' Oq ∩
        (fun x : GKEK.Phase d => x.p) ⁻¹' Oint)
      exact (hOqOpen.preimage
        (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d))).inter
        (hOintOpen.preimage
          (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)))
    have hWsub : W ⊆ A := by
      rintro x ⟨hxq, hxp⟩
      rw [hAeq]
      have hxF : (x.q, x.p) ∈ SIn := hOqOpInside ⟨hxq, hxp⟩
      change ‖x.q - qa‖ ^ 2 + ‖x.p + θ • (x.q - qa)‖ ^ 2 ≤ r ^ 2
      exact le_of_lt hxF
    apply interior_maximal hWsub hWopen
    simpa [W, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using And.intro hq hp
  have hExterior : ∀ q ∈ Oq, ∀ p ∈ Oext,
      GKEK.Phase.mk q p ∉ A ∪ B ∧
        GKEK.ham U (GKEK.Phase.mk q p) < Hstar - rstar / 2 := by
    intro q hq p hp
    have hpair : (q, p) ∈ Metric.ball q₀ ρq₀ ×ˢ Metric.ball p₀ ρp₀ :=
      ⟨hOqLow hq, hOextSub hp⟩
    have hmem := hLowBalls hpair
    change GKEK.Phase.mk q p ∈ Ω at hmem
    have hΩ := hmem
    have hpairOut : (q, p) ∈ Oq ×ˢ Oext := ⟨hq, hp⟩
    have hOut := hOqOpOutside hpairOut
    constructor
    · intro hx
      rcases hx with hxA | hxB
      · rw [hAeq] at hxA
        change ‖q - qa‖ ^ 2 + ‖p + θ • (q - qa)‖ ^ 2 ≤ r ^ 2 at hxA
        have hOutValue : r ^ 2 < ‖q - qa‖ ^ 2 + ‖p + θ • (q - qa)‖ ^ 2 := by
          simpa [SOut, kineticCsWellProductEllipsoidValue] using hOut
        exact (not_le_of_gt hOutValue) hxA
      · exact hΩ.2 hxB
    · exact hΩ.1
  have hxE : (GKEK.Phase.mk q₀ pExt).q ∈ Oq ∧
      (GKEK.Phase.mk q₀ pExt).p ∈ Oext := by
    constructor
    · exact Metric.mem_ball_self hρqpos
    · exact Metric.mem_ball_self hρextpos
  have hmk0 : GKEK.Phase.mk q₀ p₀ = x₀ := by
    apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
    apply Prod.ext
    · simp [GKEK.Phase.mk, GKEK.Phase.q, WithLp.equiv_apply, WithLp.ofLp_fst, q₀]
    · simp [GKEK.Phase.mk, GKEK.Phase.p, WithLp.equiv_apply, WithLp.ofLp_snd, p₀]
  have hdistE : dist (GKEK.Phase.mk q₀ pExt) x₀ = a := by
    rw [← hmk0, kineticCsWellProductPhaseMkDist, hdistExt]
  refine ⟨Oq, Op, Oint, Oext, hOqOpen, hOpOpen, hOintOpen, hOextOpen,
    hOqBounded, hOpBounded, hOpConvex, hOintSub, hOextSub, hOqVol, hOintVol,
    hOextVol, hInterior, hExterior, hProductLow, hProductOther, ?_⟩
  exact ⟨GKEK.Phase.mk q₀ pExt, hxE.1, hxE.2, by
    calc
      dist (GKEK.Phase.mk q₀ pExt) x₀ = a := hdistE
      _ ≤ η := haη⟩

private theorem kineticCsWellProductAtBoundary {d : ℕ}
    (hd : 0 < d) (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hStanding : GKEK.Standing U qa qb)
    (A B : Set (GKEK.Phase d))
    (θ r : ℝ) (hAeq : A = GKEK.tiltedEllipsoid qa θ r)
    (hθ : 0 < θ) (hr : 0 < r)
    (hOtherClosed : IsClosed B) (hAB : Disjoint A B)
    (Hstar rstar rtilde : ℝ)
    (hScale : 0 < rtilde ∧ 100 * rtilde < rstar)
    (hTerminalLow : ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hstar - rstar)
    (x : GKEK.Phase d) (η : ℝ) (hη : 0 < η)
    (hxBoundary : ‖x.q - qa‖ ^ 2 + ‖x.p + θ • (x.q - qa)‖ ^ 2 = r ^ 2) :
    kineticCsWellProductAnchorData U A B Hstar rstar x (2 * η) := by
  obtain ⟨x₀, hclose, hx₀Boundary, -, hnormal⟩ :=
    kineticCsWellProductNearbyNoncharacteristicBoundary hd qa θ r hr x hxBoundary
      hη
  have hx₀A : x₀ ∈ A := by
    rw [hAeq, GKEK.tiltedEllipsoid]
    change ‖x₀.q - qa‖ ^ 2 + ‖x₀.p + θ • (x₀.q - qa)‖ ^ 2 ≤ r ^ 2
    rw [hx₀Boundary]
  have hProduct := kineticCsWellProductAnchorProduct U qa qb hStanding A B θ r hAeq hθ hr
    hOtherClosed hAB Hstar rstar rtilde hScale hTerminalLow x₀ hx₀A hx₀Boundary η hη hnormal
  rcases hProduct with ⟨Oq, Op, Oint, Oext, hOq, hOp, hOint, hOext,
    hBoundq, hBoundp, hConvex, hSubint, hSubext, hVolq, hVolint, hVolext,
    hInterior, hExterior, hLow, hDisjoint, ⟨xE, hxEq, hxEp, hEclose⟩⟩
  have hEcloseContact : dist xE x ≤ 2 * η := by
    have htri := dist_triangle xE x₀ x
    linarith
  exact ⟨Oq, Op, Oint, Oext, hOq, hOp, hOint, hOext,
    hBoundq, hBoundp, hConvex, hSubint, hSubext, hVolq, hVolint, hVolext,
    hInterior, hExterior, hLow, hDisjoint, ⟨xE, hxEq, hxEp, hEcloseContact⟩⟩

private theorem kineticCsWellProductLocalNeighborhood {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa : GKEK.Pos d) (θ : ℝ)
    (hHamCont : Continuous (GKEK.ham U))
    (B : Set (GKEK.Phase d)) (hBclosed : IsClosed B)
    (x₀ : GKEK.Phase d) (hx₀B : x₀ ∉ B)
    (Hstar rstar rtilde : ℝ)
    (hScale : 0 < rtilde ∧ 100 * rtilde < rstar)
    (hEnergy : GKEK.ham U x₀ ≤ Hstar - rstar) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y,
      dist y (kineticCsWellProductTerminalCoord qa θ x₀) < ε →
        GKEK.ham U (kineticCsWellProductTerminalCoordInv qa θ y) <
          Hstar - rtilde / 2 ∧
        kineticCsWellProductTerminalCoordInv qa θ y ∉ B := by
  have hrMargin : rtilde < rstar := by nlinarith [hScale.2]
  have hEnergyStrict : GKEK.ham U x₀ < Hstar - rtilde / 2 := by linarith
  have hInvCont : Continuous (kineticCsWellProductTerminalCoordInv qa θ) :=
    (kineticCsWellProductTerminalHomeomorph qa θ).symm.continuous
  have hInvEq : kineticCsWellProductTerminalCoordInv qa θ
      (kineticCsWellProductTerminalCoord qa θ x₀) = x₀ :=
    (kineticCsWellProductTerminalHomeomorph qa θ).symm_apply_apply x₀
  have hHamAt : ContinuousAt
      (fun y => GKEK.ham U (kineticCsWellProductTerminalCoordInv qa θ y))
      (kineticCsWellProductTerminalCoord qa θ x₀) := by
    exact (hHamCont.comp hInvCont).continuousAt
  have hEnergyAt : GKEK.ham U (kineticCsWellProductTerminalCoordInv qa θ
      (kineticCsWellProductTerminalCoord qa θ x₀)) < Hstar - rtilde / 2 := by
    simpa [hInvEq] using hEnergyStrict
  have hAvoidNhds : Bᶜ ∈ 𝓝 x₀ := hBclosed.isOpen_compl.mem_nhds hx₀B
  have hBoth : ∀ᶠ y in 𝓝 (kineticCsWellProductTerminalCoord qa θ x₀),
      GKEK.ham U (kineticCsWellProductTerminalCoordInv qa θ y) <
        Hstar - rtilde / 2 ∧
      kineticCsWellProductTerminalCoordInv qa θ y ∉ B := by
    have hE : ∀ᶠ y in 𝓝 (kineticCsWellProductTerminalCoord qa θ x₀),
        GKEK.ham U (kineticCsWellProductTerminalCoordInv qa θ y) <
          Hstar - rtilde / 2 := hHamAt.eventually (isOpen_Iio.mem_nhds hEnergyAt)
    have hB : ∀ᶠ y in 𝓝 (kineticCsWellProductTerminalCoord qa θ x₀),
        kineticCsWellProductTerminalCoordInv qa θ y ∉ B := by
      have hInvContAt : ContinuousAt (kineticCsWellProductTerminalCoordInv qa θ)
          (kineticCsWellProductTerminalCoord qa θ x₀) := hInvCont.continuousAt
      have hAvoidAt : Bᶜ ∈ 𝓝
          (kineticCsWellProductTerminalCoordInv qa θ
            (kineticCsWellProductTerminalCoord qa θ x₀)) := by
        rw [hInvEq]
        exact hAvoidNhds
      have h := hInvContAt.eventually hAvoidAt
      simpa only [Set.mem_compl_iff] using h
    exact hE.and hB
  obtain ⟨ε, hε, hBall⟩ := Metric.eventually_nhds_iff.mp hBoth
  exact ⟨ε, hε, fun y hy => hBall hy⟩

private theorem kineticCsWellProductTerminalCoord_lipschitz {d : ℕ}
    (qa : GKEK.Pos d) (θ : ℝ) :
    ∃ K : NNReal, LipschitzWith K (kineticCsWellProductTerminalCoord qa θ) := by
  let c : GKEK.Phase d := GKEK.Phase.mk qa 0
  let F : GKEK.Phase d →L[ℝ] GKEK.Phase d :=
    (kineticCsWellProductShearCLE θ).toContinuousLinearMap
  have hF : LipschitzWith ‖F‖₊ F := F.lipschitzWith
  have hSub : LipschitzWith 1 (fun x : GKEK.Phase d => x - c) := by
    simpa using LipschitzWith.id.sub (LipschitzWith.const c)
  have hcomp := hF.comp hSub
  refine ⟨‖F‖₊, ?_⟩
  change LipschitzWith ‖F‖₊ (fun x => F (x - c))
  simpa [Function.comp_def] using hcomp

private theorem kineticCsWellProductAffineReal_lipschitz (a b : ℝ) :
    LipschitzWith ‖a‖₊ (fun t : ℝ => a * t + b) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq]
  have h : (a * x + b) - (a * y + b) = a * (x - y) := by ring
  rw [h, abs_mul, show (‖a‖₊ : ℝ) = |a| by simp [Real.norm_eq_abs], Real.dist_eq]

private theorem kineticCsWellProductGlueLipschitz
    {E : Type*} [PseudoMetricSpace E]
    (f g : ℝ → E) (τ : ℝ) (Kf Kg : NNReal)
    (hτ : 0 ≤ τ ∧ τ ≤ 1)
    (hf : LipschitzOnWith Kf f (Set.Icc (0 : ℝ) τ))
    (hg : LipschitzOnWith Kg g (Set.Icc τ 1))
    (hjoin : f τ = g τ) :
    LipschitzOnWith (max Kf Kg)
      (fun t => if t ≤ τ then f t else g t) (Set.Icc (0 : ℝ) 1) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  wlog hxy : x ≤ y generalizing x y with hswap
  · simpa [dist_comm, max_comm] using hswap y hy x hx (le_of_not_ge hxy)
  by_cases hyτ : y ≤ τ
  · have hxτ : x ≤ τ := hxy.trans hyτ
    have hxI : x ∈ Set.Icc (0 : ℝ) τ := ⟨hx.1, hxτ⟩
    have hyI : y ∈ Set.Icc (0 : ℝ) τ := ⟨hy.1, hyτ⟩
    have hxrewrite : (if x ≤ τ then f x else g x) = f x := by
      by_cases hxt : x ≤ τ
      · simp [hxt]
      · exact (hxt hxτ).elim
    have hyrewrite : (if y ≤ τ then f y else g y) = f y := by
      by_cases hyt : y ≤ τ
      · simp [hyt]
      · exact (hyt hyτ).elim
    rw [hxrewrite, hyrewrite]
    exact (hf.dist_le_mul x hxI y hyI).trans (mul_le_mul_of_nonneg_right
      (le_max_left Kf Kg) (by positivity))
  · by_cases hxτ : τ ≤ x
    · have hxI : x ∈ Set.Icc τ 1 := ⟨hxτ, hx.2⟩
      have hyI : y ∈ Set.Icc τ 1 := ⟨le_trans hxτ hxy, hy.2⟩
      have hxrewrite : (if x ≤ τ then f x else g x) = g x := by
        by_cases hxt : x ≤ τ
        · have hxeq : x = τ := le_antisymm hxt hxτ
          subst x
          simp [hjoin]
        · simp [hxt]
      have hyrewrite : (if y ≤ τ then f y else g y) = g y := by simp [hyτ]
      rw [hxrewrite, hyrewrite]
      exact (hg.dist_le_mul x hxI y hyI).trans (mul_le_mul_of_nonneg_right
        (le_max_right Kf Kg) (by positivity))
    · have hxτ' : x ≤ τ := le_of_not_ge hxτ
      have hxI : x ∈ Set.Icc (0 : ℝ) τ := ⟨hx.1, hxτ'⟩
      have hτI : τ ∈ Set.Icc τ 1 := ⟨le_rfl, hτ.2⟩
      have hyI : y ∈ Set.Icc τ 1 := ⟨le_of_not_ge hyτ, hy.2⟩
      have hleft := hf.dist_le_mul x hxI τ ⟨by linarith [hτ.1], le_rfl⟩
      have hright := hg.dist_le_mul τ hτI y hyI
      have htriangle : dist (f x) (g y) ≤ dist (f x) (f τ) + dist (f τ) (g y) :=
        dist_triangle _ _ _
      rw [hjoin] at htriangle
      have h1 := hleft.trans (mul_le_mul_of_nonneg_right
          (le_max_left Kf Kg) (by positivity))
      have h2 := hright.trans (mul_le_mul_of_nonneg_right
          (le_max_right Kf Kg) (by positivity))
      have h1' : dist (f x) (f τ) ≤ (max Kf Kg : ℝ) * (τ - x) := by
        simpa [Real.dist_eq, abs_of_nonpos (show x - τ ≤ 0 by linarith)] using h1
      have h2' : dist (g τ) (g y) ≤ (max Kf Kg : ℝ) * (y - τ) := by
        simpa [Real.dist_eq, abs_of_nonpos (show τ - y ≤ 0 by linarith)] using h2
      have hbound : dist (f x) (g τ) + dist (g τ) (g y) ≤
          (max Kf Kg : ℝ) * (y - x) := by
        calc
          dist (f x) (g τ) + dist (g τ) (g y) =
              dist (f x) (f τ) + dist (g τ) (g y) := by rw [hjoin]
          _ ≤ (max Kf Kg : ℝ) * (τ - x) +
                (max Kf Kg : ℝ) * (y - τ) := add_le_add h1' h2'
          _ = _ := by ring
      have hxrewrite : (if x ≤ τ then f x else g x) = f x := by
        by_cases hxt : x ≤ τ
        · simp [hxt]
        · exact (hxt hxτ').elim
      have hyrewrite : (if y ≤ τ then f y else g y) = g y := by
        by_cases hyt : y ≤ τ
        · exact False.elim (hyτ hyt)
        · simp [hyt]
      have hdist : dist x y = y - x := by
        rw [Real.dist_eq, abs_of_nonpos (show x - y ≤ 0 by linarith)]
        ring
      rw [hxrewrite, hyrewrite, hdist]
      exact htriangle.trans hbound

private theorem kineticCsWellProductCompactClearance
    {E : Type*} [PseudoMetricSpace E]
    (K : Set E) (hK : IsCompact K) (hKne : K.Nonempty)
    (C : Set E) (hC : IsClosed C)
    (hdisj : Disjoint K C) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ K, Metric.ball x ρ ∩ C = ∅ := by
  by_cases hCne : C.Nonempty
  · have hdistPos : ∀ x ∈ K, 0 < infDist x C := by
      intro x hx
      have hxC : x ∉ C := by
        intro hxc
        exact (Set.disjoint_left.mp hdisj) hx hxc
      have hnotClosure : x ∉ closure C := by
        simpa [hC.closure_eq] using hxC
      exact (Metric.infDist_pos_iff_notMem_closure hCne).mp hnotClosure
    have hcont : Continuous fun x : E => infDist x C :=
      Metric.continuous_infDist_pt C
    obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKne hcont.continuousOn
    refine ⟨infDist x₀ C / 2, half_pos (hdistPos x₀ hx₀), ?_⟩
    intro x hx
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    rcases hz with ⟨hzball, hzc⟩
    have hle : infDist x C ≤ dist x z := Metric.infDist_le_dist_of_mem hzc
    rw [Metric.mem_ball, dist_comm] at hzball
    have hminx : infDist x₀ C ≤ infDist x C := hmin hx
    linarith [hdistPos x₀ hx₀]
  · refine ⟨1, by norm_num, ?_⟩
    intro x hx
    rw [Set.eq_empty_iff_forall_notMem]
    intro z hz
    exact hCne ⟨z, hz.2⟩

set_option maxHeartbeats 400000 in
-- The path-gluing and compact-clearance proof exceeds Lean's default heartbeat budget.
private theorem kineticCsWellProductSideConstruction {d : ℕ}
    (hd : 0 < d) (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hStanding : GKEK.Standing U qa qb)
    (A B : Set (GKEK.Phase d))
    (θ r Hstar rstar rtilde : ℝ)
    (hAeq : A = GKEK.tiltedEllipsoid qa θ r)
    (hBclosed : IsClosed B) (hAclosed : IsClosed A)
    (hAB : Disjoint A B)
    (hθ : 0 < θ)
    (hr : 0 < r)
    (hScale : 0 < rtilde ∧ 100 * rtilde < rstar)
    (hTerminalLow : ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hstar - rstar)
    (f : ℝ → GKEK.Phase d) (u s : ℝ) (hus : u < s)
    (hContact : f u ∈ A)
    (hBoundary : ‖(f u).q - qa‖ ^ 2 +
      ‖(f u).p + θ • ((f u).q - qa)‖ ^ 2 = r ^ 2)
    (hOutside : ∀ t ∈ Set.Ioc u s, f t ∉ A ∪ B)
    (hfCont : ContinuousAt f u)
    (hfC1 : ContDiffOn ℝ 1 f (Set.Icc u s))
    (hLow : ∀ t ∈ Set.Icc u s, GKEK.ham U (f t) ≤ Hstar - rtilde) :
    ∃ Oq Op Oint Oext : Set (GKEK.Pos d),
      IsOpen Oq ∧ IsOpen Op ∧ IsOpen Oint ∧ IsOpen Oext ∧
      Bornology.IsBounded Oq ∧ Bornology.IsBounded Op ∧ Convex ℝ Op ∧
      Oint ⊆ Op ∧ Oext ⊆ Op ∧ 0 < volume Oq ∧ 0 < volume Oint ∧
      0 < volume Oext ∧
      (∀ q ∈ Oq, ∀ p ∈ Oint, GKEK.Phase.mk q p ∈ interior A) ∧
      (∀ q ∈ Oq, ∀ p ∈ Oext,
        GKEK.Phase.mk q p ∉ A ∪ B ∧
          GKEK.ham U (GKEK.Phase.mk q p) < Hstar - rstar / 2) ∧
      (∀ q ∈ Oq, ∀ p ∈ Op,
        GKEK.ham U (GKEK.Phase.mk q p) < Hstar - rstar / 2) ∧
      Disjoint {x : GKEK.Phase d | x.q ∈ Oq ∧ x.p ∈ Op} B ∧
      ∃ xE : GKEK.Phase d,
        xE.q ∈ Oq ∧ xE.p ∈ Oext ∧
        ∃ v τ : ℝ, ∃ sigma : ℝ → GKEK.Phase d,
          u < v ∧ v < s ∧ 0 < τ ∧ τ < 1 ∧
          AbsolutelyContinuousOnInterval sigma 0 1 ∧
          sigma 0 = f s ∧ sigma 1 = xE ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1,
            sigma t ∉ A ∪ B ∧ GKEK.ham U (sigma t) ≤ Hstar - rtilde / 2) ∧
          IsCompact (Set.range sigma) ∧
          (∃ ρ > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1,
            Metric.ball (sigma t) ρ ∩ (A ∪ B) = ∅) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) τ,
            sigma t = f (s + (v - s) * t / τ)) := by
  let x₀ := f u
  have hHamCont := kineticCsWellProductHamiltonianContinuous U qa qb hStanding
  have hx₀B : x₀ ∉ B := by
    intro hxB
    exact (Set.disjoint_left.mp hAB) hContact hxB
  have hEnergy₀ : GKEK.ham U x₀ ≤ Hstar - rstar :=
    hTerminalLow x₀ (Or.inl hContact)
  obtain ⟨ε, hε, hLocalNeighborhood⟩ :=
    kineticCsWellProductLocalNeighborhood U qa θ hHamCont B hBclosed x₀ hx₀B
      Hstar rstar rtilde hScale hEnergy₀
  let δ : ℝ := min (r / 4) (ε / 10)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδr : 2 * δ < r := by
    have hδr' : δ ≤ r / 4 := min_le_left _ _
    dsimp [δ] at hδr' ⊢
    linarith
  have h5δ : 5 * δ < ε := by
    have hδε : δ ≤ ε / 10 := min_le_right _ _
    dsimp [δ] at hδε ⊢
    linarith
  obtain ⟨Kcoord, hCoordLip⟩ := kineticCsWellProductTerminalCoord_lipschitz qa θ
  let η : ℝ := δ / (4 * ((Kcoord : ℝ) + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hKnonneg : 0 ≤ (Kcoord : ℝ) := NNReal.coe_nonneg _
  have hKratio : (Kcoord : ℝ) / ((Kcoord : ℝ) + 1) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hEtaCoord : (Kcoord : ℝ) * (2 * η) < δ := by
    calc
      (Kcoord : ℝ) * (2 * η) = δ / 2 *
          ((Kcoord : ℝ) / ((Kcoord : ℝ) + 1)) := by
            dsimp [η]
            have hden : (Kcoord : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hden]
            ring
      _ ≤ δ / 2 * 1 := mul_le_mul_of_nonneg_left hKratio
        (by positivity : 0 ≤ δ / 2)
      _ = δ / 2 := by ring
      _ < δ := by linarith
  have hCoordCont : ContinuousAt
      (fun t => kineticCsWellProductTerminalCoord qa θ (f t)) u := by
    change ContinuousAt ((kineticCsWellProductTerminalHomeomorph qa θ) ∘ f) u
    exact (kineticCsWellProductTerminalHomeomorph qa θ).continuous.continuousAt.comp hfCont
  have hNear : ∀ᶠ t in 𝓝 u,
      dist (kineticCsWellProductTerminalCoord qa θ (f t))
        (kineticCsWellProductTerminalCoord qa θ x₀) < δ := by
    have h := hCoordCont.eventually (Metric.ball_mem_nhds
      (kineticCsWellProductTerminalCoord qa θ x₀) hδ)
    simpa [x₀, dist_comm] using h
  have hNearGT : ∀ᶠ t in 𝓝[>] u,
      dist (kineticCsWellProductTerminalCoord qa θ (f t))
        (kineticCsWellProductTerminalCoord qa θ x₀) < δ :=
    hNear.filter_mono nhdsWithin_le_nhds
  obtain ⟨v, hvNear, hvIoo⟩ := (hNearGT.and (Ioo_mem_nhdsGT hus)).exists
  have hAnchor := kineticCsWellProductAtBoundary hd U qa qb hStanding A B
    θ r hAeq hθ hr hBclosed hAB Hstar rstar rtilde hScale hTerminalLow x₀ η hη
    hBoundary
  rcases hAnchor with ⟨Oq, Op, Oint, Oext, hOqOpen, hOpOpen, hOintOpen,
    hOextOpen, hOqBounded, hOpBounded, hOpConvex, hOintSub, hOextSub,
    hOqVol, hOintVol, hOextVol, hInterior, hExterior, hProductLow,
    hDisjoint, ⟨xE, hxEq, hxEp, hEclose⟩⟩
  have hEndCoordClose :
      dist (kineticCsWellProductTerminalCoord qa θ xE)
        (kineticCsWellProductTerminalCoord qa θ x₀) < δ := by
    calc
      dist (kineticCsWellProductTerminalCoord qa θ xE)
          (kineticCsWellProductTerminalCoord qa θ x₀) ≤
          (Kcoord : ℝ) * dist xE x₀ := hCoordLip.dist_le_mul xE x₀
      _ ≤ (Kcoord : ℝ) * (2 * η) :=
        mul_le_mul_of_nonneg_left hEclose hKnonneg
      _ < δ := hEtaCoord
  have hStartOutside : f v ∉ A := by
    have hvIoc : v ∈ Set.Ioc u s := ⟨hvIoo.1, hvIoo.2.le⟩
    intro hvA
    exact hOutside v hvIoc (Or.inl hvA)
  have hEndProdOutside := (hExterior xE.q hxEq xE.p hxEp).1
  have hmk : GKEK.Phase.mk xE.q xE.p = xE := by
    change WithLp.toLp 2 (WithLp.ofLp xE) = xE
    exact WithLp.toLp_ofLp 2 xE
  have hEndOutside : xE ∉ A := by
    intro hxA
    exact hEndProdOutside (Or.inl (hmk.symm ▸ hxA))
  have hLocal : ∀ y,
      dist y (kineticCsWellProductTerminalCoord qa θ (f u)) < 5 * δ →
      GKEK.ham U (kineticCsWellProductTerminalCoordInv qa θ y) <
        Hstar - rtilde / 2 ∧
      kineticCsWellProductTerminalCoordInv qa θ y ∉ B := by
    intro y hy
    have hclose : dist y (kineticCsWellProductTerminalCoord qa θ x₀) < ε := by
      have hy' : dist y (kineticCsWellProductTerminalCoord qa θ x₀) < 5 * δ := by
        simpa [x₀] using hy
      exact lt_trans hy' h5δ
    exact hLocalNeighborhood y hclose
  obtain ⟨gamma, Kgamma, hGammaLip, hGamma0, hGamma1, hGammaSafe⟩ :=
    kineticCsWellProductLocalExteriorRoute U qa A B θ r hAeq hθ hr Hstar rtilde
      f u v xE hBoundary hStartOutside hEndOutside δ hδ hδr
      (by simpa [x₀] using hvNear) hEndCoordClose hLocal
  let τ : ℝ := 1 / 2
  have hτ0 : 0 ≤ τ := by norm_num [τ]
  have hτ1 : τ ≤ 1 := by norm_num [τ]
  have hτpos : 0 < τ := by norm_num [τ]
  have hτlt : τ < 1 := by norm_num [τ]
  let a : ℝ → ℝ := fun t => s + (v - s) * (2 * t)
  let p : ℝ → GKEK.Phase d := fun t => f (a t)
  have haC1 : ContDiffOn ℝ 1 a (Set.Icc (0 : ℝ) τ) := by
    have ha : ContDiff ℝ 1 a := by fun_prop
    exact ha.contDiffOn
  have haMap : MapsTo a (Set.Icc (0 : ℝ) τ) (Set.Icc u s) := by
    intro t ht
    have hw0 : 0 ≤ 2 * t := by nlinarith [ht.1]
    have htτ : t ≤ (1 / 2 : ℝ) := by simpa [τ] using ht.2
    have hw1 : 2 * t ≤ 1 := by nlinarith [htτ]
    have hconv : a t = (1 - 2 * t) * s + (2 * t) * v := by
      dsimp [a]
      ring
    have hgap : 0 < s - v := sub_pos.mpr hvIoo.2
    have hLo : v ≤ a t := by
      rw [hconv]
      have hmul : 0 ≤ (1 - 2 * t) * (s - v) :=
        mul_nonneg (by linarith) (le_of_lt hgap)
      nlinarith
    have hHi : a t ≤ s := by
      rw [hconv]
      have hmul : 0 ≤ (2 * t) * (s - v) := mul_nonneg hw0 (le_of_lt hgap)
      nlinarith
    exact ⟨le_trans (le_of_lt hvIoo.1) hLo, hHi⟩
  have hpC1 : ContDiffOn ℝ 1 p (Set.Icc (0 : ℝ) τ) := by
    change ContDiffOn ℝ 1 (f ∘ a) (Set.Icc (0 : ℝ) τ)
    exact hfC1.comp haC1 haMap
  obtain ⟨Kp, hpLip⟩ := hpC1.exists_lipschitzOnWith
    (by norm_num) (convex_Icc _ _) isCompact_Icc
  let b : ℝ → ℝ := fun t => 2 * t - 1
  let q : ℝ → GKEK.Phase d := fun t => gamma (b t)
  have hbLip : LipschitzWith 2 b := by
    simpa [b, sub_eq_add_neg] using kineticCsWellProductAffineReal_lipschitz 2 (-1)
  have hqLip : LipschitzWith (Kgamma * 2) q := by
    change LipschitzWith (Kgamma * 2) (gamma ∘ b)
    simpa [q] using hGammaLip.comp hbLip
  have hqLipOn : LipschitzOnWith (Kgamma * 2) q (Set.Icc τ 1) :=
    hqLip.lipschitzOnWith.mono (Set.subset_univ _)
  have haτ : a τ = v := by dsimp [a, τ]; ring
  have hpτ : p τ = f v := by simp [p, haτ]
  have hqτ : q τ = f v := by simp [q, b, τ, hGamma0]
  have hjoin : p τ = q τ := hpτ.trans hqτ.symm
  let raw : ℝ → GKEK.Phase d := fun t => if t ≤ τ then p t else q t
  let Kraw : NNReal := max Kp (Kgamma * 2)
  have hRawLip : LipschitzOnWith Kraw raw (Set.Icc (0 : ℝ) 1) := by
    simpa [Kraw, raw] using kineticCsWellProductGlueLipschitz
      p q τ Kp (Kgamma * 2) ⟨hτ0, hτ1⟩ hpLip hqLipOn hjoin
  have hRawSafe : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      raw t ∉ A ∪ B ∧ GKEK.ham U (raw t) ≤ Hstar - rtilde / 2 := by
    intro t ht
    by_cases hleft : t ≤ τ
    · have hparam : a t ∈ Set.Icc u s := haMap ⟨by linarith [ht.1], hleft⟩
      have hparamLo : v ≤ a t := by
        have hw0 : 0 ≤ 2 * t := by nlinarith [ht.1]
        have hw1 : 2 * t ≤ 1 := by nlinarith [hleft, τ, hτ1]
        have hconv : a t = (1 - 2 * t) * s + (2 * t) * v := by
          dsimp [a]
          ring
        have hgap : 0 < s - v := sub_pos.mpr hvIoo.2
        rw [hconv]
        have hmul : 0 ≤ (1 - 2 * t) * (s - v) :=
          mul_nonneg (by linarith) (le_of_lt hgap)
        nlinarith
      have houtside := hOutside (a t) ⟨lt_of_lt_of_le hvIoo.1 hparamLo, hparam.2⟩
      have henergy := hLow (a t) hparam
      have hmargin : Hstar - rtilde ≤ Hstar - rtilde / 2 := by linarith [hScale.1]
      simpa [raw, hleft] using And.intro houtside (le_trans henergy hmargin)
    · have htτ : τ < t := lt_of_not_ge hleft
      have hlam : b t ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · dsimp [b]
          have htτ' : (1 / 2 : ℝ) < t := by simpa [τ] using htτ
          linarith
        · dsimp [b]
          linarith [ht.2]
      have hsafe := hGammaSafe (b t) hlam
      have hRawEq : raw t = gamma (b t) := by simp [raw, hleft, q]
      simpa [hRawEq, q, b] using
        And.intro hsafe.1 (le_of_lt hsafe.2)
  have hClampMaps : MapsTo kineticCsWellProductClamp01 Set.univ
      (Set.Icc (0 : ℝ) 1) := fun _ _ => kineticCsWellProductClamp01_mem _
  have hSigmaLip : LipschitzWith Kraw
      (fun t => raw (kineticCsWellProductClamp01 t)) := by
    have hComp := hRawLip.comp
      kineticCsWellProductClamp01_lipschitz.lipschitzOnWith hClampMaps
    simpa [LipschitzWith, Function.comp_def] using hComp
  let sigma : ℝ → GKEK.Phase d := fun t => raw (kineticCsWellProductClamp01 t)
  have hSigma0 : sigma 0 = f s := by
    have hclamp : kineticCsWellProductClamp01 0 = 0 :=
      kineticCsWellProductClamp01_of_mem ⟨le_rfl, by norm_num⟩
    dsimp [sigma]
    rw [hclamp]
    have hraw : raw 0 = p 0 := by simp [raw, τ]
    rw [hraw]
    simp [p, a]
  have hSigma1 : sigma 1 = xE := by
    have hclamp : kineticCsWellProductClamp01 1 = 1 :=
      kineticCsWellProductClamp01_of_mem ⟨by norm_num, le_rfl⟩
    have hraw : raw 1 = q 1 := by
      change (if (1 : ℝ) ≤ τ then p 1 else q 1) = q 1
      have hnot : ¬ (1 : ℝ) ≤ τ := by norm_num [τ]
      simp [hnot]
    have hq1 : q 1 = xE := by
      change gamma (2 * (1 : ℝ) - 1) = xE
      norm_num
      exact hGamma1
    dsimp [sigma]
    rw [hclamp, hraw]
    exact hq1
  have hSigmaAll : ∀ t,
      sigma t ∉ A ∪ B ∧ GKEK.ham U (sigma t) ≤ Hstar - rtilde / 2 := by
    intro t
    have h := hRawSafe (kineticCsWellProductClamp01 t)
      (kineticCsWellProductClamp01_mem t)
    simpa [sigma] using h
  have hSigmaSafe : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      sigma t ∉ A ∪ B ∧ GKEK.ham U (sigma t) ≤ Hstar - rtilde / 2 := by
    intro t ht
    exact hSigmaAll t
  have hRangeEq : Set.range sigma =
      raw '' Set.Icc (0 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨kineticCsWellProductClamp01 t,
        kineticCsWellProductClamp01_mem t, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t, ?_⟩
      change raw (kineticCsWellProductClamp01 t) = raw t
      rw [kineticCsWellProductClamp01_of_mem ht]
  have hRangeCompact : IsCompact (Set.range sigma) := by
    rw [hRangeEq]
    exact isCompact_Icc.image_of_continuousOn hRawLip.continuousOn
  have hRangeNonempty : (Set.range sigma).Nonempty := ⟨sigma 0, ⟨0, rfl⟩⟩
  have hRangeDisjoint : Disjoint (Set.range sigma) (A ∪ B) := by
    apply Set.disjoint_left.mpr
    intro x hx hxAB
    rcases hx with ⟨t, rfl⟩
    exact (hSigmaAll t).1 hxAB
  have hABclosed : IsClosed (A ∪ B) := hAclosed.union hBclosed
  obtain ⟨ρ, hρ, hClearance⟩ := kineticCsWellProductCompactClearance
    (Set.range sigma) hRangeCompact hRangeNonempty (A ∪ B) hABclosed hRangeDisjoint
  have hAC : AbsolutelyContinuousOnInterval sigma 0 1 := by
    have hLipOn : LipschitzOnWith Kraw sigma (Set.uIcc (0 : ℝ) 1) :=
      hSigmaLip.lipschitzOnWith.mono (Set.subset_univ _)
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
      hLipOn.absolutelyContinuousOnInterval
  have hPrefix : ∀ t ∈ Set.Icc (0 : ℝ) τ,
      sigma t = f (s + (v - s) * t / τ) := by
    intro t ht
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, le_trans ht.2 hτ1⟩
    have hclamp := kineticCsWellProductClamp01_of_mem ht01
    have hraw : raw t = p t := by simp [raw, ht.2]
    calc
      sigma t = raw t := by simp [sigma, hclamp]
      _ = p t := hraw
      _ = f (s + (v - s) * t / τ) := by
        dsimp [p, a]
        congr 1
        field_simp [τ]
        ring
  refine ⟨Oq, Op, Oint, Oext, hOqOpen, hOpOpen, hOintOpen, hOextOpen,
    hOqBounded, hOpBounded, hOpConvex, hOintSub, hOextSub, hOqVol, hOintVol,
    hOextVol, hInterior, hExterior, hProductLow, hDisjoint,
    ⟨xE, hxEq, hxEp, ?_⟩⟩
  refine ⟨v, τ, sigma, hvIoo.1, hvIoo.2, hτpos, hτlt, hAC, hSigma0,
    hSigma1, hSigmaSafe, hRangeCompact, ⟨ρ, hρ, ?_⟩, hPrefix⟩
  intro t ht
  exact hClearance (sigma t) (Set.mem_range_self t)

/-- Proves the well product step in the proof of Lemma (cp:lem:kinetic-cs-access). -/
theorem kineticCsWellProduct {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d) (hStanding :
    GKEK.Standing U qa qb) (lam : ℝ) (A B : Set (GKEK.Phase d)) (hA : GKEK.IsTerminal U lam qa
    A) (hB : GKEK.IsTerminal U lam qb B) (hAB : Disjoint A B) (Hstar rstar rtilde : ℝ) (hScale
    : 0 < rtilde ∧ 100 * rtilde < rstar) (hTerminalLow : ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hstar -
    rstar) (Ψ : GKEK.Chart (2 * d - 1) → GKEK.Phase d) (O : Set (GKEK.Chart (2 * d - 1)))
    (hOpen : IsOpen O) (hTube : ContDiffOn ℝ 1 Ψ O) (sMinus sPlus uMinus uPlus : ℝ) (hOrder :
    uMinus < sMinus ∧ sPlus < uPlus) (hCenterline : (∀ u ∈ Set.Icc uMinus sMinus, WithLp.toLp
    2 (u, 0) ∈ O) ∧ (∀ u ∈ Set.Icc sPlus uPlus, WithLp.toLp 2 (u, 0) ∈ O)) (hLow : (∀ u ∈
    Set.Icc uMinus sMinus, GKEK.ham U (Ψ (WithLp.toLp 2 (u, 0))) ≤ Hstar - rtilde) ∧ (∀ u ∈
    Set.Icc sPlus uPlus, GKEK.ham U (Ψ (WithLp.toLp 2 (u, 0))) ≤ Hstar - rtilde)) (hContacts :
    Ψ (WithLp.toLp 2 (uMinus, 0)) ∈ A ∧ Ψ (WithLp.toLp 2 (uPlus, 0)) ∈ B ∧ (∀ u ∈ Set.Ioc uMinus
    sMinus, Ψ (WithLp.toLp 2 (u, 0)) ∉ A ∪ B) ∧ (∀ u ∈ Set.Ico sPlus uPlus, Ψ (WithLp.toLp 2
    (u, 0)) ∉ A ∪ B)) : ∃ OqMinus OqPlus OpMinus OpPlus OintMinus OintPlus OextMinus OextPlus :
    Set (GKEK.Pos d), IsOpen OqMinus ∧ IsOpen OqPlus ∧ IsOpen OpMinus ∧ IsOpen OpPlus ∧ IsOpen
    OintMinus ∧ IsOpen OintPlus ∧ IsOpen OextMinus ∧ IsOpen OextPlus ∧ Bornology.IsBounded
    OqMinus ∧ Bornology.IsBounded OqPlus ∧ Bornology.IsBounded OpMinus ∧ Bornology.IsBounded
    OpPlus ∧ Convex ℝ OpMinus ∧ Convex ℝ OpPlus ∧ OintMinus ⊆ OpMinus ∧ OextMinus ⊆ OpMinus ∧
    OintPlus ⊆ OpPlus ∧ OextPlus ⊆ OpPlus ∧ 0 < volume OqMinus ∧ 0 < volume OqPlus ∧ 0 <
    volume OintMinus ∧ 0 < volume OintPlus ∧ 0 < volume OextMinus ∧ 0 < volume OextPlus ∧ (∀ q
    ∈ OqMinus, ∀ p ∈ OintMinus, GKEK.Phase.mk q p ∈ interior A) ∧ (∀ q ∈ OqPlus, ∀ p ∈
    OintPlus, GKEK.Phase.mk q p ∈ interior B) ∧ (∀ q ∈ OqMinus, ∀ p ∈ OextMinus, GKEK.Phase.mk
    q p ∉ A ∪ B ∧ GKEK.ham U (GKEK.Phase.mk q p) < Hstar - rstar / 2) ∧ (∀ q ∈ OqPlus, ∀ p ∈
    OextPlus, GKEK.Phase.mk q p ∉ A ∪ B ∧ GKEK.ham U (GKEK.Phase.mk q p) < Hstar - rstar / 2)
    ∧ (∀ q ∈ OqMinus, ∀ p ∈ OpMinus, GKEK.ham U (GKEK.Phase.mk q p) < Hstar - rstar / 2) ∧ (∀
    q ∈ OqPlus, ∀ p ∈ OpPlus, GKEK.ham U (GKEK.Phase.mk q p) < Hstar - rstar / 2) ∧ Disjoint
    {x : GKEK.Phase d | x.q ∈ OqMinus ∧ x.p ∈ OpMinus} B ∧ Disjoint {x : GKEK.Phase d | x.q ∈
    OqPlus ∧ x.p ∈ OpPlus} A ∧ ∃ xMinus xPlus : GKEK.Phase d, xMinus.q ∈ OqMinus ∧ xMinus.p ∈
    OextMinus ∧ xPlus.q ∈ OqPlus ∧ xPlus.p ∈ OextPlus ∧ ∃ sigmaMinus sigmaPlus : ℝ →
    GKEK.Phase d, AbsolutelyContinuousOnInterval sigmaMinus 0 1 ∧
    AbsolutelyContinuousOnInterval sigmaPlus 0 1 ∧ sigmaMinus 0 = Ψ (WithLp.toLp 2 (sMinus, 0))
    ∧ sigmaPlus 0 = Ψ (WithLp.toLp 2 (sPlus, 0)) ∧ sigmaMinus 1 = xMinus ∧ sigmaPlus 1 = xPlus
    ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, sigmaMinus t ∉ A ∪ B ∧ sigmaPlus t ∉ A ∪ B ∧ GKEK.ham U
    (sigmaMinus t) ≤ Hstar - rtilde / 2 ∧ GKEK.ham U (sigmaPlus t) ≤ Hstar - rtilde / 2) ∧
    IsCompact (Set.range sigmaMinus) ∧ IsCompact (Set.range sigmaPlus) ∧ (∃ ρMinus > 0, ∀ t ∈
    Set.Icc (0 : ℝ) 1, Metric.ball (sigmaMinus t) ρMinus ∩ (A ∪ B) = ∅) ∧ (∃ ρPlus > 0, ∀ t ∈
    Set.Icc (0 : ℝ) 1, Metric.ball (sigmaPlus t) ρPlus ∩ (A ∪ B) = ∅) ∧ ∃ vMinus vPlus τMinus
    τPlus : ℝ, uMinus < vMinus ∧ vMinus < sMinus ∧ sPlus < vPlus ∧ vPlus < uPlus ∧ 0 < τMinus
    ∧ τMinus < 1 ∧ 0 < τPlus ∧ τPlus < 1 ∧ (∀ t ∈ Set.Icc (0 : ℝ) τMinus, sigmaMinus t = Ψ
    (WithLp.toLp 2 (sMinus + (vMinus - sMinus) * t / τMinus, 0))) ∧ (∀ t ∈ Set.Icc (0 : ℝ) τPlus,
    sigmaPlus t = Ψ (WithLp.toLp 2 (sPlus + (vPlus - sPlus) * t / τPlus, 0))) := by
  classical
  rcases hA.1 with ⟨θMinus, rMinus, hθMinus, hrMinus, hAeq⟩
  rcases hB.1 with ⟨θPlus, rPlus, hθPlus, hrPlus, hBeq⟩
  have hAclosed : IsClosed A := kineticCsWellProductTerminalClosed U lam qa A hA
  have hBclosed : IsClosed B := kineticCsWellProductTerminalClosed U lam qb B hB
  let e : GKEK.Chart (2 * d - 1) :=
    WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))
  let lineMinus : ℝ → GKEK.Chart (2 * d - 1) :=
    fun t => WithLp.toLp 2 (t, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))
  let linePlus : ℝ → GKEK.Chart (2 * d - 1) :=
    fun t => WithLp.toLp 2 (uPlus - t, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))
  let fMinus : ℝ → GKEK.Phase d := fun t => Ψ (lineMinus t)
  let fPlus : ℝ → GKEK.Phase d := fun t => Ψ (linePlus t)
  have hLineMinusEq : lineMinus = fun t => t • e := by
    funext t
    dsimp [lineMinus, e]
    rw [← WithLp.toLp_smul]
    congr 1
    ext <;> simp
  have hLinePlusEq : linePlus = fun t => (uPlus - t) • e := by
    funext t
    dsimp [linePlus, e]
    rw [← WithLp.toLp_smul]
    congr 1
    ext <;> simp
  have hLineMinusC1 : ContDiff ℝ 1 lineMinus := by
    rw [hLineMinusEq]
    exact contDiff_smul_const e
  have hLinePlusC1 : ContDiff ℝ 1 linePlus := by
    rw [hLinePlusEq]
    fun_prop
  have hLineMinusMap : MapsTo lineMinus (Set.Icc uMinus sMinus) O := by
    intro t ht
    exact hCenterline.1 t ht
  have hLinePlusMap : MapsTo linePlus (Set.Icc 0 (uPlus - sPlus)) O := by
    intro t ht
    rcases ht with ⟨ht0, htD⟩
    have hparam : uPlus - t ∈ Set.Icc sPlus uPlus := by
      constructor
      · linarith
      · linarith
    change WithLp.toLp 2 (uPlus - t,
      (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))) ∈ O
    exact hCenterline.2 (uPlus - t) hparam
  have hfMinusC1 : ContDiffOn ℝ 1 fMinus (Set.Icc uMinus sMinus) := by
    change ContDiffOn ℝ 1 (Ψ ∘ lineMinus) (Set.Icc uMinus sMinus)
    exact hTube.comp hLineMinusC1.contDiffOn hLineMinusMap
  have hfPlusC1 : ContDiffOn ℝ 1 fPlus (Set.Icc 0 (uPlus - sPlus)) := by
    change ContDiffOn ℝ 1 (Ψ ∘ linePlus) (Set.Icc 0 (uPlus - sPlus))
    exact hTube.comp hLinePlusC1.contDiffOn hLinePlusMap
  have hLineMinusAt : lineMinus uMinus ∈ O :=
    hLineMinusMap (Set.left_mem_Icc.mpr hOrder.1.le)
  have hLinePlusAt : linePlus 0 ∈ O := hLinePlusMap ⟨le_rfl, by linarith [hOrder.2]⟩
  have hfMinusAt : ContinuousAt fMinus uMinus := by
    have hΨAt : ContinuousAt Ψ (lineMinus uMinus) :=
      hTube.continuousOn.continuousAt (hOpen.mem_nhds hLineMinusAt)
    exact hΨAt.comp (hLineMinusC1.continuous.continuousAt)
  have hfPlusAt : ContinuousAt fPlus 0 := by
    have hΨAt : ContinuousAt Ψ (linePlus 0) :=
      hTube.continuousOn.continuousAt (hOpen.mem_nhds hLinePlusAt)
    exact hΨAt.comp (hLinePlusC1.continuous.continuousAt)
  have hxMinus : fMinus uMinus ∈ A := by
    simpa [fMinus, lineMinus] using hContacts.1
  have hxPlus : fPlus 0 ∈ B := by
    simpa [fPlus, linePlus] using hContacts.2.1
  have hNoAMinus : ∀ t, uMinus < t → t < sMinus → fMinus t ∉ A := by
    intro t ht1 ht2 hmem
    have hnot := hContacts.2.2.1 t ⟨ht1, le_of_lt ht2⟩
    exact hnot (Or.inl hmem)
  have hNoBPlus : ∀ t, 0 < t → t < uPlus - sPlus → fPlus t ∉ B := by
    intro t ht1 ht2 hmem
    have hparam : uPlus - t ∈ Set.Ico sPlus uPlus := by
      constructor <;> linarith
    have hnot := hContacts.2.2.2 (uPlus - t) hparam
    exact hnot (Or.inr hmem)
  have hd : 0 < d :=
    kineticCsWellProductDimensionPositive A B hAB (fMinus uMinus) (fPlus 0)
      hxMinus hxPlus
  let D : ℝ := uPlus - sPlus
  have hD : 0 < D := by dsimp [D]; linarith [hOrder.2]
  have hOutsideMinus : ∀ t ∈ Set.Ioc uMinus sMinus, fMinus t ∉ A ∪ B := by
    intro t ht
    exact hContacts.2.2.1 t ht
  have hOutsidePlus : ∀ t ∈ Set.Ioc 0 D, fPlus t ∉ B ∪ A := by
    intro t ht
    rcases ht with ⟨ht0, htD⟩
    have hparam : uPlus - t ∈ Set.Ico sPlus uPlus := by
      constructor <;> dsimp [D] at * <;> linarith
    have hnot := hContacts.2.2.2 (uPlus - t) hparam
    simpa [Set.union_comm] using hnot
  have hLowMinus : ∀ t ∈ Set.Icc uMinus sMinus,
      GKEK.ham U (fMinus t) ≤ Hstar - rtilde := by
    intro t ht
    exact hLow.1 t ht
  have hLowPlus : ∀ t ∈ Set.Icc 0 D,
      GKEK.ham U (fPlus t) ≤ Hstar - rtilde := by
    intro t ht
    rcases ht with ⟨ht0, htD⟩
    have hparam : uPlus - t ∈ Set.Icc sPlus uPlus := by
      constructor <;> dsimp [D] at * <;> linarith
    exact hLow.2 (uPlus - t) hparam
  obtain ⟨θMinus', rMinus', hθMinus', hrMinus', hAeq', hBoundaryMinus⟩ :=
    kineticCsWellProductFirstContactBoundary qa A
      ⟨θMinus, rMinus, hθMinus, hrMinus, hAeq⟩
      fMinus uMinus sMinus hOrder.1 hxMinus hNoAMinus hfMinusAt
  have hStandingSwap : GKEK.Standing U qb qa := by
    exact { hStanding with
      ne := hStanding.ne.symm
      minima := by simpa [Set.pair_comm] using hStanding.minima }
  have hTerminalLowSwap : ∀ x ∈ B ∪ A, GKEK.ham U x ≤ Hstar - rstar := by
    intro x hx
    apply hTerminalLow x
    simpa [Set.union_comm] using hx
  obtain ⟨θPlus', rPlus', hθPlus', hrPlus', hBeq', hBoundaryPlus⟩ :=
    kineticCsWellProductFirstContactBoundary qb B
      ⟨θPlus, rPlus, hθPlus, hrPlus, hBeq⟩
      fPlus 0 D hD hxPlus hNoBPlus hfPlusAt
  have hBoundaryPlus' :
      ‖(fPlus 0).q - qb‖ ^ 2 + ‖(fPlus 0).p + θPlus' • ((fPlus 0).q - qb)‖ ^ 2 = rPlus' ^ 2 :=
    hBoundaryPlus
  have hSideMinus := kineticCsWellProductSideConstruction hd U qa qb hStanding
    A B θMinus' rMinus' Hstar rstar rtilde hAeq' hBclosed hAclosed hAB
    hθMinus' hrMinus' hScale hTerminalLow fMinus uMinus sMinus hOrder.1 hxMinus
    hBoundaryMinus hOutsideMinus hfMinusAt hfMinusC1 hLowMinus
  rcases hSideMinus with ⟨OqMinus, OpMinus, OintMinus, OextMinus,
    hOqMinusOpen, hOpMinusOpen, hOintMinusOpen, hOextMinusOpen,
    hOqMinusBound, hOpMinusBound, hOpMinusConvex,
    hOintMinusSub, hOextMinusSub, hOqMinusVol, hOintMinusVol, hOextMinusVol,
    hInteriorMinus, hExteriorMinus, hProductMinusLow, hDisjointMinus,
    ⟨xMinus, hxMinusQ, hxMinusP, vMinusParam, τMinus, sigmaMinus,
      huMinusV, hVMinusS, hτMinusPos, hτMinusLt, hACMinus, hSigmaMinus0,
      hSigmaMinus1, hSigmaMinusSafe, hSigmaMinusCompact, hSigmaMinusClear,
      hSigmaMinusPrefix⟩⟩
  have hSidePlus := kineticCsWellProductSideConstruction hd U qb qa hStandingSwap
    B A θPlus' rPlus' Hstar rstar rtilde hBeq' hAclosed hBclosed hAB.symm
    hθPlus' hrPlus' hScale hTerminalLowSwap fPlus 0 D hD hxPlus hBoundaryPlus'
    hOutsidePlus hfPlusAt hfPlusC1 hLowPlus
  rcases hSidePlus with ⟨OqPlus, OpPlus, OintPlus, OextPlus,
    hOqPlusOpen, hOpPlusOpen, hOintPlusOpen, hOextPlusOpen,
    hOqPlusBound, hOpPlusBound, hOpPlusConvex,
    hOintPlusSub, hOextPlusSub, hOqPlusVol, hOintPlusVol, hOextPlusVol,
    hInteriorPlus, hExteriorPlus, hProductPlusLow, hDisjointPlus,
    ⟨xPlus, hxPlusQ, hxPlusP, vPlusParam, τPlus, sigmaPlus,
      huPlusV, hVPlusD, hτPlusPos, hτPlusLt, hACPlus, hSigmaPlus0,
      hSigmaPlus1, hSigmaPlusSafe, hSigmaPlusCompact, hSigmaPlusClear,
      hSigmaPlusPrefix⟩⟩
  let vPlus : ℝ := uPlus - vPlusParam
  have hVPlusLower : sPlus < vPlus := by dsimp [vPlus, D] at *; linarith
  have hVPlusUpper : vPlus < uPlus := by dsimp [vPlus]; linarith [huPlusV]
  have hSigmaMinusStart : sigmaMinus 0 = Ψ (WithLp.toLp 2 (sMinus, 0)) := by
    simpa [fMinus, lineMinus] using hSigmaMinus0
  have hSigmaPlusStart : sigmaPlus 0 = Ψ (WithLp.toLp 2 (sPlus, 0)) := by
    simpa [fPlus, linePlus, D] using hSigmaPlus0
  have hSigmaPlusPrefixTarget : ∀ t ∈ Set.Icc (0 : ℝ) τPlus,
      sigmaPlus t = Ψ (WithLp.toLp 2
        (sPlus + (vPlus - sPlus) * t / τPlus,
          (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) := by
    intro t ht
    have harg : uPlus - (D + (vPlusParam - D) * t / τPlus) =
        sPlus + (vPlus - sPlus) * t / τPlus := by
      dsimp [D, vPlus]
      ring
    calc
      sigmaPlus t = fPlus (D + (vPlusParam - D) * t / τPlus) :=
        hSigmaPlusPrefix t ht
      _ = Ψ (WithLp.toLp 2
          (uPlus - (D + (vPlusParam - D) * t / τPlus),
            (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) := rfl
      _ = Ψ (WithLp.toLp 2
          (sPlus + (vPlus - sPlus) * t / τPlus,
            (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) := by rw [harg]
  have hExteriorPlusCanonical : ∀ q ∈ OqPlus, ∀ p ∈ OextPlus,
      GKEK.Phase.mk q p ∉ A ∪ B ∧
        GKEK.ham U (GKEK.Phase.mk q p) < Hstar - rstar / 2 := by
    intro q hq p hp
    simpa [Set.union_comm] using hExteriorPlus q hq p hp
  have hSigmaPlusSafeCanonical : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      sigmaPlus t ∉ A ∪ B ∧ GKEK.ham U (sigmaPlus t) ≤ Hstar - rtilde / 2 := by
    intro t ht
    simpa [Set.union_comm] using hSigmaPlusSafe t ht
  have hSigmaPlusClearCanonical : ∃ ρPlus > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Metric.ball (sigmaPlus t) ρPlus ∩ (A ∪ B) = ∅ := by
    simpa [Set.union_comm] using hSigmaPlusClear
  refine ⟨OqMinus, OqPlus, OpMinus, OpPlus, OintMinus, OintPlus,
    OextMinus, OextPlus,
    hOqMinusOpen, hOqPlusOpen, hOpMinusOpen, hOpPlusOpen,
    hOintMinusOpen, hOintPlusOpen, hOextMinusOpen, hOextPlusOpen,
    hOqMinusBound, hOqPlusBound, hOpMinusBound, hOpPlusBound,
    hOpMinusConvex, hOpPlusConvex,
    hOintMinusSub, hOextMinusSub, hOintPlusSub, hOextPlusSub,
    hOqMinusVol, hOqPlusVol, hOintMinusVol, hOintPlusVol,
    hOextMinusVol, hOextPlusVol,
    hInteriorMinus, hInteriorPlus, hExteriorMinus, hExteriorPlusCanonical,
    hProductMinusLow, hProductPlusLow, hDisjointMinus, hDisjointPlus,
    ⟨xMinus, xPlus, hxMinusQ, hxMinusP, hxPlusQ, hxPlusP,
      sigmaMinus, sigmaPlus, hACMinus, hACPlus, hSigmaMinusStart,
      hSigmaPlusStart, hSigmaMinus1, hSigmaPlus1, ?_, hSigmaMinusCompact,
      hSigmaPlusCompact, hSigmaMinusClear, hSigmaPlusClearCanonical, ?_⟩⟩
  · intro t ht
    exact ⟨(hSigmaMinusSafe t ht).1, (hSigmaPlusSafeCanonical t ht).1,
      (hSigmaMinusSafe t ht).2, (hSigmaPlusSafeCanonical t ht).2⟩
  · refine ⟨vMinusParam, vPlus, τMinus, τPlus,
      huMinusV, hVMinusS, hVPlusLower, hVPlusUpper,
      hτMinusPos, hτMinusLt, hτPlusPos, hτPlusLt,
      ?_, hSigmaPlusPrefixTarget⟩
    intro t ht
    simpa [fMinus, lineMinus] using hSigmaMinusPrefix t ht


end GKEK.Internal.Diffusive

end
