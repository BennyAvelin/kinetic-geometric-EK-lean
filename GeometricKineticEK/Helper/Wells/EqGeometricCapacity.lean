/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Mgamma
public import GeometricKineticEK.Frozen.Defs.capDiff
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Helper.Wells.EqGeometricCapacity.AffineSphere
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Source-facing geometric capacity for a diffusive chart
-/

@[expose] public section

namespace GKEK.Internal.Wells

open GKEK
open Set MeasureTheory
open scoped ENNReal NNReal
open Filter Metric Topology
open scoped ContDiff

/-- Equation (eq:geometric-capacity): the chart coefficient `a = γ ‖n.p‖²` is positive under the
current and friction guards. -/
theorem geometric_capacity_diffusion_positive {d : ℕ} (γ : ℝ)
    (n : GKEK.Phase d) (hγ : 0 < γ) (hnp : n.p ≠ 0) :
    0 < γ * ‖n.p‖ ^ 2 := by
  exact mul_pos hγ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hnp))

private def terminalShearCLM {d : ℕ} (θ : ℝ) :
    GKEK.Phase d →L[ℝ] GKEK.Phase d := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  exact e.symm.toContinuousLinearMap.comp
    ((WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).prod
      (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d) +
        θ • WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)))

private theorem terminalShearCLM_apply {d : ℕ} (θ : ℝ) (x : GKEK.Phase d) :
    terminalShearCLM θ x = GKEK.Phase.mk x.q (x.p + θ • x.q) := by
  simp [terminalShearCLM, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]

private noncomputable def terminalShearCLE {d : ℕ} (θ : ℝ) :
    GKEK.Phase d ≃L[ℝ] GKEK.Phase d where
  toLinearEquiv :=
    { toFun := terminalShearCLM θ
      invFun := terminalShearCLM (-θ)
      left_inv := by
        intro x
        apply (WithLp.linearEquiv 2 ℝ
          (GKEK.Pos d × GKEK.Pos d)).injective
        ext <;> simp [terminalShearCLM_apply, GKEK.Phase.q, GKEK.Phase.p,
          GKEK.Phase.mk, add_assoc]
      right_inv := by
        intro x
        apply (WithLp.linearEquiv 2 ℝ
          (GKEK.Pos d × GKEK.Pos d)).injective
        ext <;> simp [terminalShearCLM_apply, GKEK.Phase.q, GKEK.Phase.p,
          GKEK.Phase.mk, add_assoc]
      map_add' := by
        intro x y
        exact (terminalShearCLM θ).map_add x y
      map_smul' := by
        intro c x
        exact (terminalShearCLM θ).map_smulₛₗ c x }
  continuous_toFun := (terminalShearCLM θ).continuous
  continuous_invFun := (terminalShearCLM (-θ)).continuous

private noncomputable def terminalTiltHomeomorph {d : ℕ}
    (q : GKEK.Pos d) (θ : ℝ) : GKEK.Phase d ≃ₜ GKEK.Phase d where
  toFun := fun x => terminalShearCLE θ (x - GKEK.Phase.mk q 0)
  invFun := fun x => GKEK.Phase.mk q 0 + (terminalShearCLE θ).symm x
  left_inv := by intro x; simp
  right_inv := by intro x; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem terminalTiltHomeomorph_apply {d : ℕ} (q : GKEK.Pos d)
    (θ : ℝ) (x : GKEK.Phase d) :
    terminalTiltHomeomorph q θ x =
      GKEK.Phase.mk (x.q - q) (x.p + θ • (x.q - q)) := by
  simp [terminalTiltHomeomorph, terminalShearCLE, terminalShearCLM_apply,
    GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]

private theorem terminalTiltHomeomorph_norm_sq {d : ℕ} (q : GKEK.Pos d)
    (θ : ℝ) (x : GKEK.Phase d) :
    ‖terminalTiltHomeomorph q θ x‖ ^ 2 =
      ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 := by
  rw [terminalTiltHomeomorph_apply]
  rw [WithLp.prod_norm_sq_eq_of_L2]
  rfl

private theorem terminalEllipsoid_eq_preimage_closedBall {d : ℕ}
    (q : GKEK.Pos d) (θ r : ℝ) (hr : 0 < r) :
    GKEK.tiltedEllipsoid q θ r =
      (terminalTiltHomeomorph q θ) ⁻¹' Metric.closedBall 0 r := by
  ext x
  simp only [GKEK.tiltedEllipsoid, Set.mem_ofPred_eq, Set.mem_preimage,
    Metric.mem_closedBall, dist_eq_norm, sub_zero]
  rw [← terminalTiltHomeomorph_norm_sq]
  exact sq_le_sq₀ (norm_nonneg _) hr.le

private theorem terminalEllipsoid_isCompact {d : ℕ} (q : GKEK.Pos d)
    (θ r : ℝ) (hr : 0 < r) : IsCompact (GKEK.tiltedEllipsoid q θ r) := by
  rw [terminalEllipsoid_eq_preimage_closedBall q θ r hr,
    ← (terminalTiltHomeomorph q θ).image_symm]
  exact (isCompact_closedBall (0 : GKEK.Phase d) r).image
    (terminalTiltHomeomorph q θ).symm.continuous

private theorem terminalCenter_mem {d : ℕ} (U : GKEK.Pos d → ℝ) (lam : ℝ)
    (q : GKEK.Pos d) (A : Set (GKEK.Phase d)) (hA : GKEK.IsTerminal U lam q A) :
    GKEK.Phase.mk q 0 ∈ A := by
  rcases hA.1 with ⟨θ, r, hθ, hr, hEq⟩
  rw [hEq]
  change ‖(GKEK.Phase.mk q 0).q - q‖ ^ 2 +
    ‖(GKEK.Phase.mk q 0).p + θ • ((GKEK.Phase.mk q 0).q - q)‖ ^ 2 ≤ r ^ 2
  have hq : (GKEK.Phase.mk q 0).q = q := by
    simp only [GKEK.Phase.q, GKEK.Phase.mk, WithLp.ofLp_toLp]
  have hp : (GKEK.Phase.mk q 0).p = 0 := by
    simp only [GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_toLp]
  rw [hq, hp]
  simp only [sub_self, norm_zero, smul_zero, add_zero]
  calc
    0 ^ 2 + 0 ^ 2 = 0 := by norm_num
    _ ≤ r ^ 2 := sq_nonneg r

private theorem terminal_isCompact {d : ℕ} (U : GKEK.Pos d → ℝ) (lam : ℝ)
    (q : GKEK.Pos d) (A : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam q A) : IsCompact A := by
  rcases hA.1 with ⟨θ, r, hθ, hr, hEq⟩
  rw [hEq]
  exact terminalEllipsoid_isCompact q θ r hr

private theorem terminal_distance_separation {d : ℕ} (U : GKEK.Pos d → ℝ)
    (lam : ℝ) (qa qb : GKEK.Pos d) (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (hAB : Disjoint A B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ A, δ ≤ Metric.infDist x B := by
  have hAcompact : IsCompact A := terminal_isCompact U lam qa A hA
  have hBcompact : IsCompact B := terminal_isCompact U lam qb B hB
  have hBne : B.Nonempty := ⟨GKEK.Phase.mk qb 0, terminalCenter_mem U lam qb B hB⟩
  have hdistcont : Continuous (fun x : GKEK.Phase d => Metric.infDist x B) :=
    Metric.continuous_infDist_pt B
  have hpos : ∀ x ∈ A, 0 < Metric.infDist x B := by
    intro x hx
    have hxnot : x ∉ B := fun hxB => (Set.disjoint_left.mp hAB hx) hxB
    have hxnotclosure : x ∉ closure B := by
      rw [hBcompact.isClosed.closure_eq]
      exact hxnot
    exact (Metric.infDist_pos_iff_notMem_closure hBne).mp hxnotclosure
  rcases hAcompact.exists_forall_le' hdistcont.continuousOn (a := 0) hpos with
    ⟨δ, hδ, hδA⟩
  exact ⟨δ, hδ, hδA⟩

private theorem raw_distP_pos_of_terminals {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_nonneg : ∀ q, 0 ≤ U q) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (ε : ℝ) (hε : 0 < ε) (A B : Set (GKEK.Phase d))
    (qa qb : GKEK.Pos d) (lam : ℝ)
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (hAB : Disjoint A B) :
    0 < GKEK.Raw.distP U
      (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε := by
  obtain ⟨δ, hδ, hδA⟩ := terminal_distance_separation U lam qa qb A B hA hB hAB
  let L : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1) := P.symm
  let C : ℝ := δ / (‖(P : GKEK.Chart (2 * d - 1) →L[ℝ] GKEK.Phase d)‖ + 1)
  have hden : 0 < ‖(P : GKEK.Chart (2 * d - 1) →L[ℝ] GKEK.Phase d)‖ + 1 := by
    positivity
  have hC : 0 < C := by
    dsimp [C]
    exact div_pos hδ hden
  have hCost : ∀ σ : {f : ℝ → GKEK.Phase d //
      AbsolutelyContinuousOnInterval f 0 1 ∧ f 0 ∈ A ∧ f 1 ∈ B},
      ENNReal.ofReal C ≤
        ∫⁻ t in Set.Icc (0 : ℝ) 1,
          ENNReal.ofReal (Real.exp (GKEK.ham U (σ.1 t) / ε)) *
            ‖L (deriv σ.1 t)‖ₑ := by
    intro σ
    let f : ℝ → GKEK.Phase d := σ.1
    have hsep : δ ≤ ‖f 1 - f 0‖ := by
      calc
        δ ≤ Metric.infDist (f 0) B := hδA (f 0) σ.2.2.1
        _ ≤ dist (f 0) (f 1) := Metric.infDist_le_dist_of_mem σ.2.2.2
        _ = ‖f 1 - f 0‖ := by simp [dist_eq_norm, norm_sub_rev]
    have hchart : C ≤ ‖L (f 1 - f 0)‖ := by
      have hmapnorm : ‖f 1 - f 0‖ =
          ‖(P : GKEK.Chart (2 * d - 1) →L[ℝ] GKEK.Phase d) (L (f 1 - f 0))‖ := by
        simp [L]
      have hbound : δ ≤
          (‖(P : GKEK.Chart (2 * d - 1) →L[ℝ] GKEK.Phase d)‖ + 1) *
            ‖L (f 1 - f 0)‖ := by
        calc
          δ ≤ ‖f 1 - f 0‖ := hsep
          _ = ‖(P : GKEK.Chart (2 * d - 1) →L[ℝ] GKEK.Phase d)
              (L (f 1 - f 0))‖ := hmapnorm
          _ ≤ ‖(P : GKEK.Chart (2 * d - 1) →L[ℝ] GKEK.Phase d)‖ *
              ‖L (f 1 - f 0)‖ :=
                ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖(P : GKEK.Chart (2 * d - 1) →L[ℝ] GKEK.Phase d)‖ + 1) *
              ‖L (f 1 - f 0)‖ := by
                nlinarith [norm_nonneg (L (f 1 - f 0))]
      change δ / (‖(P : GKEK.Chart (2 * d - 1) →L[ℝ] GKEK.Phase d)‖ + 1) ≤
        ‖L (f 1 - f 0)‖
      apply (div_le_iff₀ hden).2
      rw [mul_comm]
      exact hbound
    have hInt : IntervalIntegrable (deriv f) volume 0 1 :=
      σ.2.1.intervalIntegrable_deriv_of_finiteDimensional
    have hFTC : ∫ t in (0 : ℝ)..1, deriv f t = f 1 - f 0 :=
      σ.2.1.integral_deriv_eq_sub_of_finiteDimensional
    have hMapFTC : ∫ t in (0 : ℝ)..1, L (deriv f t) = L (f 1 - f 0) := by
      rw [ContinuousLinearMap.intervalIntegral_comp_comm L hInt, hFTC]
    have hSetFTC : ∫ t in Set.Icc (0 : ℝ) 1, L (deriv f t) = L (f 1 - f 0) := by
      calc
        ∫ t in Set.Icc (0 : ℝ) 1, L (deriv f t) =
            ∫ t in Set.Ioc (0 : ℝ) 1, L (deriv f t) :=
              MeasureTheory.integral_Icc_eq_integral_Ioc
        _ = ∫ t in (0 : ℝ)..1, L (deriv f t) :=
              (intervalIntegral.integral_of_le (by norm_num)).symm
        _ = L (f 1 - f 0) := hMapFTC
    have hLen : ‖L (f 1 - f 0)‖ₑ ≤
        ∫⁻ t in Set.Icc (0 : ℝ) 1, ‖L (deriv f t)‖ₑ := by
      rw [← hSetFTC]
      exact MeasureTheory.eNorm_integral_le_lintegral_eNorm _
    have hUnweighted : ENNReal.ofReal C ≤
        ∫⁻ t in Set.Icc (0 : ℝ) 1, ‖L (deriv f t)‖ₑ := by
      calc
        ENNReal.ofReal C ≤ ENNReal.ofReal ‖L (f 1 - f 0)‖ :=
          ENNReal.ofReal_le_ofReal hchart
        _ = ‖L (f 1 - f 0)‖ₑ := by simp
        _ ≤ _ := hLen
    have hWeight (t : ℝ) :
        1 ≤ ENNReal.ofReal (Real.exp (GKEK.ham U (f t) / ε)) := by
      apply ENNReal.one_le_ofReal.mpr
      apply Real.one_le_exp_iff.mpr
      apply div_nonneg
      · rw [GKEK.ham]
        exact add_nonneg (hU_nonneg (f t).q) (by positivity)
      · exact hε.le
    have hWeighted :
        (∫⁻ t in Set.Icc (0 : ℝ) 1, ‖L (deriv f t)‖ₑ) ≤
          ∫⁻ t in Set.Icc (0 : ℝ) 1,
            ENNReal.ofReal (Real.exp (GKEK.ham U (f t) / ε)) *
              ‖L (deriv f t)‖ₑ := by
      apply MeasureTheory.lintegral_mono
      intro t
      calc
        ‖L (deriv f t)‖ₑ = 1 * ‖L (deriv f t)‖ₑ := by simp
        _ ≤ ENNReal.ofReal (Real.exp (GKEK.ham U (f t) / ε)) *
            ‖L (deriv f t)‖ₑ :=
          mul_le_mul_of_nonneg_right (hWeight t) (by positivity)
    exact hUnweighted.trans hWeighted
  have hdist : ENNReal.ofReal C ≤
      GKEK.Raw.distP U (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε := by
    rw [GKEK.Raw.distP]
    exact le_iInf hCost
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hC) hdist

/-- Equation (eq:geometric-capacity): disjoint compact terminal ellipsoids have a positive weighted
path distance. -/
theorem geometric_capacity_distance_nonzero {d : ℕ} (U : GKEK.Pos d → ℝ)
    (qa qb : GKEK.Pos d) (hStanding : GKEK.Standing U qa qb)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (lam ε : ℝ) (hε : 0 < ε) (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (hAB : Disjoint A B) :
    GKEK.Raw.distP U (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε ≠ 0 := by
  exact ne_of_gt (raw_distP_pos_of_terminals U hStanding.nonneg P ε hε A B
    qa qb lam hA hB hAB)

set_option linter.style.haveILetI false in
private theorem raw_distP_finite_of_terminals {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hUcont : Continuous U)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (ε : ℝ) (_hε : 0 < ε)
    (A B : Set (GKEK.Phase d)) (qa qb : GKEK.Pos d)
    (lam : ℝ) (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B) :
    GKEK.Raw.distP U (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε < ⊤ := by
  rcases hA with ⟨⟨θa, ra, hθa, hra, hAeq⟩, _⟩
  rcases hB with ⟨⟨θb, rb, hθb, hrb, hBeq⟩, _⟩
  let xa : GKEK.Phase d := GKEK.Phase.mk qa 0
  let xb : GKEK.Phase d := GKEK.Phase.mk qb 0
  have hxa : xa ∈ A := by
    rw [hAeq]
    change ‖xa.q - qa‖ ^ 2 + ‖xa.p + θa • (xa.q - qa)‖ ^ 2 ≤ ra ^ 2
    have hq : xa.q = qa := by
      simp only [xa, GKEK.Phase.q, GKEK.Phase.mk, WithLp.ofLp_toLp]
    have hp : xa.p = 0 := by
      simp only [xa, GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_toLp]
    rw [hq, hp]
    simp only [sub_self, norm_zero, smul_zero, add_zero]
    calc
      0 ^ 2 + 0 ^ 2 = 0 := by norm_num
      _ ≤ ra ^ 2 := sq_nonneg ra
  have hxb : xb ∈ B := by
    rw [hBeq]
    change ‖xb.q - qb‖ ^ 2 + ‖xb.p + θb • (xb.q - qb)‖ ^ 2 ≤ rb ^ 2
    have hq : xb.q = qb := by
      simp only [xb, GKEK.Phase.q, GKEK.Phase.mk, WithLp.ofLp_toLp]
    have hp : xb.p = 0 := by
      simp only [xb, GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_toLp]
    rw [hq, hp]
    simp only [sub_self, norm_zero, smul_zero, add_zero]
    calc
      0 ^ 2 + 0 ^ 2 = 0 := by norm_num
      _ ≤ rb ^ 2 := sq_nonneg rb
  letI instEqGeometricCapacityPhaseContinuousSMul :
      ContinuousSMul ℝ (GKEK.Phase d) := IsBoundedSMul.continuousSMul
  let σ : ℝ → GKEK.Phase d := fun t => xa + t • (xb - xa)
  have hσcont : ContDiffOn ℝ 1 σ (Set.uIcc 0 1) := by
    dsimp [σ]
    fun_prop
  have hσac : AbsolutelyContinuousOnInterval σ 0 1 :=
    hσcont.absolutelyContinuousOnInterval
  have hσ0 : σ 0 = xa := by simp [σ]
  have hσ1 : σ 1 = xb := by simp [σ]
  let path : {f : ℝ → GKEK.Phase d // AbsolutelyContinuousOnInterval f 0 1 ∧
      f 0 ∈ A ∧ f 1 ∈ B} := ⟨σ, hσac, hσ0 ▸ hxa, hσ1 ▸ hxb⟩
  have hham : Continuous (GKEK.ham U) := by
    change Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    have hqCont : Continuous (fun x : GKEK.Phase d => x.q) :=
      WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
    have hpCont : Continuous (fun x : GKEK.Phase d => x.p) :=
      WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
    have hUcomp : Continuous (fun x : GKEK.Phase d => U x.q) := hUcont.comp hqCont
    have hnorm : Continuous (fun x : GKEK.Phase d => ‖x.p‖) :=
      continuous_norm.comp hpCont
    have hpow : Continuous (fun x : GKEK.Phase d => ‖x.p‖ ^ 2) := hnorm.pow 2
    have hterm : Continuous (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) := by
      convert hpow.div_const 2 using 1
    exact hUcomp.add hterm
  have hderiv : ∀ t, deriv σ t = xb - xa := by
    intro t
    dsimp [σ]
    rw [deriv_const_add, deriv_smul_const differentiableAt_id]
    simp
  let F : ℝ → ℝ := fun t => Real.exp (GKEK.ham U (σ t) / ε) *
    ‖P.symm (xb - xa)‖
  have hFcont : Continuous F := by
    dsimp [F]
    fun_prop
  obtain ⟨M, hM0, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
    hFcont.continuousOn |>.exists_ge 0
  have hFbound (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : F t ≤ M :=
    hM (F t) ⟨t, ht, rfl⟩
  have hFnonneg (t : ℝ) : 0 ≤ F t := by
    positivity
  have hlintegral : ∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (F t) < ⊤ := by
    calc
      ∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (F t) ≤
          ∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal M :=
        MeasureTheory.setLIntegral_mono measurable_const fun t ht =>
          ENNReal.ofReal_le_ofReal (hFbound t ht)
      _ = ENNReal.ofReal M := by simp [Real.volume_Icc]
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hpath_integral :
      ∫⁻ t in Set.Icc (0 : ℝ) 1,
        ENNReal.ofReal (Real.exp (GKEK.ham U (σ t) / ε)) *
          ‖P.symm (deriv σ t)‖ₑ = ∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (F t) := by
    apply MeasureTheory.setLIntegral_congr_fun measurableSet_Icc
    intro t ht
    change ENNReal.ofReal (Real.exp (GKEK.ham U (σ t) / ε)) *
        ‖P.symm (deriv σ t)‖ₑ = ENNReal.ofReal (F t)
    rw [hderiv t]
    simp only [F]
    rw [ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
    simp
  have hdist_le : GKEK.Raw.distP U
      (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε ≤
      ∫⁻ t in Set.Icc (0 : ℝ) 1,
        ENNReal.ofReal (Real.exp (GKEK.ham U (σ t) / ε)) *
          ‖P.symm (deriv σ t)‖ₑ := by
    rw [GKEK.Raw.distP]
    exact iInf_le (fun f : {f : ℝ → GKEK.Phase d //
      AbsolutelyContinuousOnInterval f 0 1 ∧ f 0 ∈ A ∧ f 1 ∈ B} =>
        ∫⁻ t in Set.Icc (0 : ℝ) 1,
          ENNReal.ofReal (Real.exp (GKEK.ham U (f.1 t) / ε)) *
            ‖P.symm (deriv f.1 t)‖ₑ) path
  exact lt_of_le_of_lt (by simpa [hpath_integral] using hdist_le) hlintegral

/-- Equation (eq:geometric-capacity): the source admissible path class contains a finite-cost
segment between terminal centers, so its weighted distance is finite. -/
theorem geometric_capacity_distance_finite {d : ℕ} (U : GKEK.Pos d → ℝ)
    (qa qb : GKEK.Pos d) (hStanding : GKEK.Standing U qa qb)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (lam ε : ℝ) (hε : 0 < ε) (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B) :
    GKEK.Raw.distP U (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε < ⊤ := by
  exact raw_distP_finite_of_terminals U
    (LocallyLipschitz.continuous hStanding.lip) P ε hε A B qa qb lam hA hB

private theorem terminalTiltHomeomorph_symm_apply {d : ℕ} (q : GKEK.Pos d)
    (θ : ℝ) (x : GKEK.Phase d) :
    (terminalTiltHomeomorph q θ).symm x =
      GKEK.Phase.mk q 0 + (terminalShearCLE θ).symm x := rfl

private theorem terminalLevelSet_isC1 {d : ℕ} (hd :
    Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (q : GKEK.Pos d) (θ r : ℝ) (hr : 0 < r) :
    GKEK.IsC1Hypersurface
      {x : GKEK.Phase d | ‖terminalTiltHomeomorph q θ x‖ = r} hd := by
  change GKEK.IsC1Hypersurface
    {x : GKEK.Phase d | ‖terminalShearCLE θ (x - GKEK.Phase.mk q 0)‖ = r} hd
  exact GKEK.Internal.Wells.isC1Hypersurface_affineSphere hd
    (terminalShearCLE θ) (GKEK.Phase.mk q 0) r hr

private theorem terminal_separator_radius {d : ℕ} (U : GKEK.Pos d → ℝ)
    (qa qb : GKEK.Pos d)
    (A B : Set (GKEK.Phase d)) (lam : ℝ)
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (hAB : Disjoint A B) :
    ∃ θ ra R, 0 < ra ∧ ra < R ∧ A = GKEK.tiltedEllipsoid qa θ ra ∧
      ∀ x ∈ B, R < ‖terminalTiltHomeomorph qa θ x‖ := by
  rcases hA.1 with ⟨θa, ra, hθa, hra, hAeq⟩
  let T : GKEK.Phase d → GKEK.Phase d := terminalTiltHomeomorph qa θa
  have hBcompact : IsCompact B := terminal_isCompact U lam qb B hB
  have hBne : B.Nonempty :=
    ⟨GKEK.Phase.mk qb 0, terminalCenter_mem U lam qb B hB⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hBcompact.exists_isMinOn hBne
    (continuous_norm.comp (terminalTiltHomeomorph qa θa).continuous).continuousOn
  have hx₀notA : x₀ ∉ A := by
    intro hx₀A
    exact (Set.disjoint_left.mp hAB hx₀A) hx₀
  have hx₀out : T x₀ ∉ Metric.closedBall 0 ra := by
    intro hxball
    apply hx₀notA
    rw [hAeq, terminalEllipsoid_eq_preimage_closedBall qa θa ra hra]
    exact hxball
  have hra₀ : ra < ‖T x₀‖ := by
    apply lt_of_not_ge
    intro h
    apply hx₀out
    simpa [Metric.mem_closedBall, dist_eq_norm] using h
  refine ⟨θa, ra, (ra + ‖T x₀‖) / 2, hra, ?_, hAeq, ?_⟩
  · linarith
  · intro x hx
    have hminx := (isMinOn_iff.mp hmin) x hx
    change ‖T x₀‖ ≤ ‖T x‖ at hminx
    linarith [hra₀]

private theorem terminal_cut_finite {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hStanding : GKEK.Standing U qa qb) (lam ε : ℝ) (hε : 0 < ε)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (A B : Set (GKEK.Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B) (hAB : Disjoint A B) :
    GKEK.cutP hd U P A B ε < ⊤ := by
  obtain ⟨θ, ra, R, hra, hgap, hAeq, hRout⟩ :=
    terminal_separator_radius U qa qb A B lam hA hB hAB
  let T : GKEK.Phase d ≃ₜ GKEK.Phase d := terminalTiltHomeomorph qa θ
  let Sg : Set (GKEK.Phase d) := {x | ‖T x‖ = R}
  have hSg : Sg ∈ GKEK.phaseCuts hd A B := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [Sg, T] using terminalLevelSet_isC1 hd qa θ R (by linarith)
    · apply Set.disjoint_left.mpr
      intro x hxS hxAB
      rcases hxAB with hxA | hxB
      · have hxEll : x ∈ GKEK.tiltedEllipsoid qa θ ra := by
          rw [← hAeq]
          exact hxA
        have hxball : T x ∈ Metric.closedBall 0 ra := by
          rw [terminalEllipsoid_eq_preimage_closedBall qa θ ra hra] at hxEll
          exact hxEll
        have hxnorm : ‖T x‖ ≤ ra := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hxball
        dsimp [Sg] at hxS
        linarith
      · have hxR := hRout x hxB
        dsimp [Sg] at hxS
        linarith
    · intro σ hσ hσ0 hσ1
      have hσcont : ContinuousOn σ (Set.Icc (0 : ℝ) 1) := by
        simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hσ.continuousOn
      let g : ℝ → ℝ := fun t => ‖T (σ t)‖
      have hgcont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
        dsimp [g]
        exact (continuous_norm.comp (terminalTiltHomeomorph qa θ).continuous)
          |>.comp_continuousOn hσcont
      have hstartBall : T (σ 0) ∈ Metric.closedBall 0 ra := by
        have hstartEll : σ 0 ∈ GKEK.tiltedEllipsoid qa θ ra := by
          rw [← hAeq]
          exact hσ0
        rw [terminalEllipsoid_eq_preimage_closedBall qa θ ra hra] at hstartEll
        exact hstartEll
      have hstart : g 0 ≤ ra := by
        dsimp [g]
        simpa [Metric.mem_closedBall, dist_eq_norm] using hstartBall
      have hend : R < g 1 := hRout (σ 1) hσ1
      have hRmem : R ∈ Set.Icc (g 0) (g 1) := ⟨by linarith, by linarith⟩
      obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc (by norm_num) hgcont hRmem
      refine ⟨t, ht, ?_⟩
      exact hgt
  let L : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1) := P.symm
  let Q : GKEK.Phase d →L[ℝ] GKEK.Phase d :=
    (terminalShearCLE θ).symm.toContinuousLinearMap
  let c : GKEK.Phase d := GKEK.Phase.mk qa 0
  let F : GKEK.Phase d → GKEK.Chart (2 * d - 1) := fun y => L (c + Q y)
  let K : ℝ≥0 := ‖L‖₊ * ‖Q‖₊
  have hLip : LipschitzWith K F := LipschitzWith.of_dist_le_mul fun x y => by
    change ‖L (c + Q x) - L (c + Q y)‖ ≤ (K : ℝ) * ‖x - y‖
    have hsub : (c + Q x) - (c + Q y) = Q (x - y) := by
      simp only [map_sub]
      abel
    calc
      ‖L (c + Q x) - L (c + Q y)‖ = ‖L ((c + Q x) - (c + Q y))‖ := by
        rw [map_sub]
      _ = ‖L (Q (x - y))‖ := by rw [hsub]
      _ ≤ ‖L‖ * ‖Q (x - y)‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (‖Q‖ * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (Q.le_opNorm _) (norm_nonneg _)
      _ = (K : ℝ) * ‖x - y‖ := by simp [K, NNReal.coe_mul, mul_assoc]
  have hSphere : MeasureTheory.Measure.euclideanHausdorffMeasure (2 * d - 1)
      (Metric.sphere (0 : GKEK.Phase d) R) < ⊤ := by
    have hdim : Module.finrank ℝ (GKEK.Phase d) - 1 = 2 * d - 1 := by
      rw [hd]
      omega
    have hballClosed : volume (Metric.closedBall (0 : GKEK.Phase d) 1) < ⊤ :=
      (isCompact_closedBall (0 : GKEK.Phase d) 1).measure_lt_top
    have hball : volume (Metric.ball (0 : GKEK.Phase d) 1) < ⊤ :=
      (measure_mono Metric.ball_subset_closedBall).trans_lt hballClosed
    rw [← hdim, TauCeti.euclideanHausdorffMeasure_sphere (0 : GKEK.Phase d) (by linarith : 0 < R)]
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hball)
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  have himage : L '' Sg = F '' Metric.sphere (0 : GKEK.Phase d) R := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨T x, ?_, ?_⟩
      · simpa [Sg, Metric.mem_sphere, dist_eq_norm] using hx
      · change L (c + Q (T x)) = L x
        have hcoord : c + Q (T x) = x := by
          calc
            c + Q (T x) = T.symm (T x) := by
              rw [terminalTiltHomeomorph_symm_apply]
              rfl
            _ = x := T.symm_apply_apply x
        rw [hcoord]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨T.symm x, ?_, ?_⟩
      · dsimp [Sg]
        rw [T.apply_symm_apply]
        simpa [Metric.mem_sphere, dist_eq_norm] using hx
      · change L (T.symm x) = L (c + Q x)
        rw [terminalTiltHomeomorph_symm_apply]
        change L (c + Q x) = L (c + Q x)
        rfl
  have hsurface : MeasureTheory.Measure.euclideanHausdorffMeasure (2 * d - 1)
      (L '' Sg) < ⊤ := by
    rw [himage]
    calc
      MeasureTheory.Measure.euclideanHausdorffMeasure (2 * d - 1)
          (F '' Metric.sphere (0 : GKEK.Phase d) R) ≤
        (K : ℝ≥0∞) ^ (2 * d - 1) *
          MeasureTheory.Measure.euclideanHausdorffMeasure (2 * d - 1)
            (Metric.sphere (0 : GKEK.Phase d) R) :=
        hLip.lipschitzOnWith.euclideanHausdorffMeasure_image_le (2 * d - 1)
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hSphere
  have hcost :
      (∫⁻ y in L '' Sg,
        ENNReal.ofReal (Real.exp (-GKEK.ham U (P y) / ε)) ∂
          MeasureTheory.Measure.euclideanHausdorffMeasure (2 * d - 1)) < ⊤ := by
    have hweight (y : GKEK.Chart (2 * d - 1)) :
        ENNReal.ofReal (Real.exp (-GKEK.ham U (P y) / ε)) ≤ 1 := by
      apply ENNReal.ofReal_le_one.mpr
      rw [Real.exp_le_one_iff]
      have hham : 0 ≤ GKEK.ham U (P y) / ε := div_nonneg (by
        rw [GKEK.ham]
        exact add_nonneg (hStanding.nonneg (P y).q) (by positivity)) hε.le
      rw [neg_div]
      exact neg_nonpos.mpr hham
    calc
      (∫⁻ y in L '' Sg,
        ENNReal.ofReal (Real.exp (-GKEK.ham U (P y) / ε)) ∂
          MeasureTheory.Measure.euclideanHausdorffMeasure (2 * d - 1)) ≤
        ∫⁻ _y in L '' Sg, (1 : ℝ≥0∞) ∂
          MeasureTheory.Measure.euclideanHausdorffMeasure (2 * d - 1) :=
        MeasureTheory.setLIntegral_mono measurable_const fun y _ => hweight y
      _ = MeasureTheory.Measure.euclideanHausdorffMeasure (2 * d - 1) (L '' Sg) := by
        simp
      _ < ⊤ := hsurface
  have hcutle : GKEK.cutP hd U P A B ε ≤
      ∫⁻ y in L '' Sg,
        ENNReal.ofReal (Real.exp (-GKEK.ham U (P y) / ε)) ∂
          MeasureTheory.Measure.euclideanHausdorffMeasure (2 * d - 1) := by
    rw [GKEK.cutP]
    exact iInf_le_of_le Sg (iInf_le_of_le hSg le_rfl)
  exact lt_of_le_of_lt hcutle hcost

/-- Equation (eq:geometric-capacity): the source chart gives its positive longitudinal coefficient,
finite nonzero path distance, a finite cut, and the frozen capacity ratio. -/
theorem geometric_capacity_source {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hStanding : GKEK.Standing U qa qb) (γ : ℝ) (hγ : 0 < γ)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (Hs : ℝ)
    (hn_unit : ‖n‖ = 1) (hnp : n.p ≠ 0)
    (hE_normal : ∀ y, inner ℝ n (E y) = 0)
    (hHs : Hs = GKEK.ham U z)
    (hP : ∀ s y, P (WithLp.toLp 2 (s, y)) =
      s • ((γ * ‖n.p‖ ^ 2)⁻¹ • GKEK.Mγ γ n) + E y)
    (lam ε : ℝ) (hε : 0 < ε) (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (hAB : Disjoint A B) :
    let dAB := GKEK.Raw.distP U
      (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε
    let vAB := GKEK.cutP hd U P A B ε
    dAB ≠ 0 ∧ dAB < ⊤ ∧ vAB < ⊤ ∧ 0 < γ * ‖n.p‖ ^ 2 ∧
      GKEK.capDiff hd U P Hs (γ * ‖n.p‖ ^ 2) A B ε =
        ENNReal.ofReal (ε * (γ * ‖n.p‖ ^ 2) * Real.exp (Hs / ε)) * vAB / dAB := by
  have _hunit := hn_unit
  have _hnormal := hE_normal
  have _hchart := hP
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact geometric_capacity_distance_nonzero U qa qb hStanding P lam ε hε A B hA hB hAB
  · exact geometric_capacity_distance_finite U qa qb hStanding P lam ε hε A B hA hB
  · exact terminal_cut_finite hd U qa qb hStanding lam ε hε P A B hA hB hAB
  · exact geometric_capacity_diffusion_positive γ n hγ hnp
  · subst Hs
    rfl


end GKEK.Internal.Wells

end
