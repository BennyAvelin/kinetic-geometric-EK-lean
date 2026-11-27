/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
public import GeometricKineticEK.Frozen.Defs.tiltedEllipsoid
public import TauCeti.Analysis.Sobolev.LipschitzDomain.ContDiff

/-!
# Lipschitz geometry of tilted ellipsoid terminals
-/

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped NNReal

namespace GKEK.Internal.Capacity

private noncomputable def phaseChartIso (d : ℕ) (hd : 1 ≤ d) :
    GKEK.Phase d ≃ₗᵢ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) := by
  have hdim : Module.finrank ℝ (GKEK.Phase d) =
      Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)))) := by
    change Module.finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) = _
    rw [(WithLp.linearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).finrank_eq,
      (WithLp.linearEquiv 2 ℝ
        (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)))).finrank_eq]
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) = _
    rw [Module.finrank_prod, Module.finrank_prod]
    simp only [finrank_euclideanSpace_fin, Module.finrank_self]
    omega
  let b₁ := stdOrthonormalBasis ℝ (GKEK.Phase d)
  let b₂ := stdOrthonormalBasis ℝ
    (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))))
  exact b₁.repr.trans ((b₂.reindex (finCongr hdim.symm)).repr.symm)

private def tiltedShearCLM {d : ℕ} (θ : ℝ) :
    GKEK.Phase d →L[ℝ] GKEK.Phase d :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  e.symm.toContinuousLinearMap.comp
    ((WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).prod
      (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d) +
        θ • WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)))

private theorem tiltedShearCLM_apply {d : ℕ} (θ : ℝ) (x : GKEK.Phase d) :
    tiltedShearCLM θ x = GKEK.Phase.mk x.q (x.p + θ • x.q) := by
  simp [tiltedShearCLM, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]

private noncomputable def tiltedShearLE {d : ℕ} (θ : ℝ) :
    GKEK.Phase d ≃ₗ[ℝ] GKEK.Phase d where
  toFun := tiltedShearCLM θ
  invFun := tiltedShearCLM (-θ)
  left_inv := by
    intro x
    apply (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).injective
    ext <;> simp [tiltedShearCLM_apply, GKEK.Phase.q, GKEK.Phase.p,
      GKEK.Phase.mk, add_assoc]
  right_inv := by
    intro x
    apply (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).injective
    ext <;> simp [tiltedShearCLM_apply, GKEK.Phase.q, GKEK.Phase.p,
      GKEK.Phase.mk, add_assoc]
  map_add' := by intro x y; exact (tiltedShearCLM θ).map_add x y
  map_smul' := by intro a x; exact (tiltedShearCLM θ).map_smulₛₗ a x

private noncomputable def tiltedShearCLE {d : ℕ} (θ : ℝ) :
    GKEK.Phase d ≃L[ℝ] GKEK.Phase d where
  toLinearEquiv := tiltedShearLE θ
  continuous_toFun := (tiltedShearCLM θ).continuous
  continuous_invFun := (tiltedShearCLM (-θ)).continuous

private def tiltedEllipsoidMap {d : ℕ} (q : GKEK.Pos d) (θ : ℝ) :
    GKEK.Phase d ≃ₜ GKEK.Phase d where
  toFun := fun x => tiltedShearCLE θ (x - GKEK.Phase.mk q 0)
  invFun := fun x => GKEK.Phase.mk q 0 + (tiltedShearCLE θ).symm x
  left_inv := by intro x; simp
  right_inv := by intro x; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def tiltedEllipsoidInterior {d : ℕ} (q : GKEK.Pos d) (θ r : ℝ) : Set (GKEK.Phase d) :=
  (tiltedEllipsoidMap q θ) ⁻¹' Metric.ball 0 r

private theorem tiltedEllipsoidMap_apply {d : ℕ} (q : GKEK.Pos d) (θ : ℝ)
    (x : GKEK.Phase d) :
    tiltedEllipsoidMap q θ x =
      GKEK.Phase.mk (x.q - q) (x.p + θ • (x.q - q)) := by
  simp [tiltedEllipsoidMap, tiltedShearCLE, tiltedShearLE, tiltedShearCLM_apply,
    GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]

private theorem tiltedEllipsoidMap_norm_sq {d : ℕ} (q : GKEK.Pos d) (θ : ℝ)
    (x : GKEK.Phase d) :
    ‖tiltedEllipsoidMap q θ x‖ ^ 2 =
      ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 := by
  rw [tiltedEllipsoidMap_apply]
  rw [WithLp.prod_norm_sq_eq_of_L2]
  rfl

private theorem tiltedEllipsoid_eq_preimage_closedBall {d : ℕ} (q : GKEK.Pos d)
    (θ r : ℝ) (hr : 0 < r) :
    GKEK.tiltedEllipsoid q θ r =
      (tiltedEllipsoidMap q θ) ⁻¹' Metric.closedBall 0 r := by
  ext x
  simp only [GKEK.tiltedEllipsoid, Set.mem_ofPred_eq, mem_preimage, Metric.mem_closedBall,
    dist_eq_norm, sub_zero]
  rw [← tiltedEllipsoidMap_norm_sq]
  exact sq_le_sq₀ (norm_nonneg _) hr.le

private theorem tiltedEllipsoidInterior_image {d : ℕ} (q : GKEK.Pos d) (θ r : ℝ) :
    (tiltedEllipsoidMap q θ).symm '' Metric.ball 0 r = tiltedEllipsoidInterior q θ r := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [tiltedEllipsoidInterior] using hy
  · intro hx
    exact ⟨tiltedEllipsoidMap q θ x, hx, (tiltedEllipsoidMap q θ).symm_apply_apply x⟩

private theorem tiltedEllipsoidClosure {d : ℕ} (q : GKEK.Pos d) (θ r : ℝ)
    (hr : 0 < r) :
    GKEK.tiltedEllipsoid q θ r = closure (tiltedEllipsoidInterior q θ r) := by
  rw [tiltedEllipsoid_eq_preimage_closedBall q θ r hr, tiltedEllipsoidInterior]
  rw [← (tiltedEllipsoidMap q θ).isOpenMap.preimage_closure_eq_closure_preimage
    (tiltedEllipsoidMap q θ).continuous (Metric.ball 0 r)]
  rw [closure_ball (0 : GKEK.Phase d) (ne_of_gt hr)]

private theorem tiltedEllipsoidInterior_bounded {d : ℕ} (q : GKEK.Pos d) (θ r : ℝ) :
    Bornology.IsBounded (tiltedEllipsoidInterior q θ r) := by
  have hc : IsCompact (Metric.closedBall (0 : GKEK.Phase d) r) := isCompact_closedBall _ _
  have hi : IsCompact ((tiltedEllipsoidMap q θ).symm '' Metric.closedBall 0 r) :=
    hc.image (tiltedEllipsoidMap q θ).symm.continuous
  apply Bornology.IsBounded.subset hi.isBounded
  intro x hx
  exact ⟨tiltedEllipsoidMap q θ x, Metric.ball_subset_closedBall hx,
    (tiltedEllipsoidMap q θ).symm_apply_apply x⟩

private theorem tiltedEllipsoidInterior_connected {d : ℕ} (q : GKEK.Pos d)
    (θ r : ℝ) (hr : 0 < r) : IsConnected (tiltedEllipsoidInterior q θ r) := by
  rw [← tiltedEllipsoidInterior_image q θ r]
  exact ((convex_ball (0 : GKEK.Phase d) r).isConnected
      ⟨0, Metric.mem_ball_self hr⟩).image (tiltedEllipsoidMap q θ).symm
    ((tiltedEllipsoidMap q θ).symm.continuous.continuousOn)

private def tiltedChartTangent {d : ℕ}
    (K : GKEK.Phase d ≃ₗᵢ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)))) :
    EuclideanSpace ℝ (Fin (2 * d - 1)) → GKEK.Phase d :=
  fun y => K.symm (WithLp.toLp 2 (0, y))

private theorem tiltedChartTangent_contDiff {d : ℕ}
    (K : GKEK.Phase d ≃ₗᵢ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)))) :
    ContDiff ℝ 1 (tiltedChartTangent K) := by
  change ContDiff ℝ 1 (fun y => K.symm (WithLp.toLp 2 ((0 : ℝ), y)))
  have hp : ContDiff ℝ 1
      (fun y : EuclideanSpace ℝ (Fin (2 * d - 1)) => ((0 : ℝ), y)) := by
    fun_prop
  exact K.symm.contDiff.comp <|
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
      (EuclideanSpace ℝ (Fin (2 * d - 1)))).symm.contDiff.comp hp

private def tiltedChartB {d : ℕ} (θ : ℝ) (a n : GKEK.Phase d)
    (K : GKEK.Phase d ≃ₗᵢ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))))
    (y : EuclideanSpace ℝ (Fin (2 * d - 1))) : ℝ :=
  inner ℝ (tiltedShearCLM θ a) (tiltedShearCLM θ n) +
    innerSL ℝ (tiltedShearCLM θ n) (tiltedShearCLM θ (tiltedChartTangent K y))

private def tiltedChartC {d : ℕ} (θ : ℝ) (a : GKEK.Phase d)
    (K : GKEK.Phase d ≃ₗᵢ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))))
    (y : EuclideanSpace ℝ (Fin (2 * d - 1))) : ℝ :=
  2 * innerSL ℝ (tiltedShearCLM θ a)
      (tiltedShearCLM θ (tiltedChartTangent K y)) +
    ‖tiltedShearCLM θ (tiltedChartTangent K y)‖ ^ 2

private def tiltedChartDisc {d : ℕ} (θ : ℝ) (a n : GKEK.Phase d)
    (K : GKEK.Phase d ≃ₗᵢ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))))
    (y : EuclideanSpace ℝ (Fin (2 * d - 1))) : ℝ :=
  tiltedChartB θ a n K y ^ 2 - ‖tiltedShearCLM θ n‖ ^ 2 * tiltedChartC θ a K y

private def tiltedChartRootPlus {d : ℕ} (θ : ℝ) (a n : GKEK.Phase d)
    (K : GKEK.Phase d ≃ₗᵢ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))))
    (y : EuclideanSpace ℝ (Fin (2 * d - 1))) : ℝ :=
  (-tiltedChartB θ a n K y + Real.sqrt (tiltedChartDisc θ a n K y)) /
    ‖tiltedShearCLM θ n‖ ^ 2

private def tiltedChartRootMinus {d : ℕ} (θ : ℝ) (a n : GKEK.Phase d)
    (K : GKEK.Phase d ≃ₗᵢ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))))
    (y : EuclideanSpace ℝ (Fin (2 * d - 1))) : ℝ :=
  (-tiltedChartB θ a n K y - Real.sqrt (tiltedChartDisc θ a n K y)) /
    ‖tiltedShearCLM θ n‖ ^ 2

private theorem tiltedChartB_contDiff {d : ℕ} (θ : ℝ) (a n : GKEK.Phase d)
    (K : GKEK.Phase d ≃ₗᵢ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)))) :
    ContDiff ℝ 1 (tiltedChartB θ a n K) := by
  have ht : ContDiff ℝ 1
      (fun y => tiltedShearCLM θ (tiltedChartTangent K y)) :=
    (tiltedShearCLM θ).contDiff.comp (tiltedChartTangent_contDiff K)
  have hlin : ContDiff ℝ 1
      (fun y => innerSL ℝ (tiltedShearCLM θ n)
        (tiltedShearCLM θ (tiltedChartTangent K y))) :=
    (innerSL ℝ (tiltedShearCLM θ n)).contDiff.comp ht
  change ContDiff ℝ 1 (fun y =>
    inner ℝ (tiltedShearCLM θ a) (tiltedShearCLM θ n) +
      innerSL ℝ (tiltedShearCLM θ n) (tiltedShearCLM θ (tiltedChartTangent K y)))
  simpa only [innerSL_apply_apply] using contDiff_const.add hlin

private theorem tiltedChartC_contDiff {d : ℕ} (θ : ℝ) (a : GKEK.Phase d)
    (K : GKEK.Phase d ≃ₗᵢ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)))) :
    ContDiff ℝ 1 (tiltedChartC θ a K) := by
  have ht : ContDiff ℝ 1
      (fun y => tiltedShearCLM θ (tiltedChartTangent K y)) :=
    (tiltedShearCLM θ).contDiff.comp (tiltedChartTangent_contDiff K)
  have hlin : ContDiff ℝ 1
      (fun y => innerSL ℝ (tiltedShearCLM θ a)
        (tiltedShearCLM θ (tiltedChartTangent K y))) :=
    (innerSL ℝ (tiltedShearCLM θ a)).contDiff.comp ht
  have hnorm : ContDiff ℝ 1
      (fun y => ‖tiltedShearCLM θ (tiltedChartTangent K y)‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp ht
  change ContDiff ℝ 1 (fun y =>
    2 * innerSL ℝ (tiltedShearCLM θ a) (tiltedShearCLM θ (tiltedChartTangent K y)) +
      ‖tiltedShearCLM θ (tiltedChartTangent K y)‖ ^ 2)
  simpa only [innerSL_apply_apply] using (contDiff_const.mul hlin).add hnorm

private theorem tiltedChartDisc_contDiff {d : ℕ} (θ : ℝ) (a n : GKEK.Phase d)
    (K : GKEK.Phase d ≃ₗᵢ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)))) :
    ContDiff ℝ 1 (tiltedChartDisc θ a n K) := by
  have hb := tiltedChartB_contDiff θ a n K
  have hc := tiltedChartC_contDiff θ a K
  change ContDiff ℝ 1 (fun y =>
    tiltedChartB θ a n K y ^ 2 - ‖tiltedShearCLM θ n‖ ^ 2 * tiltedChartC θ a K y)
  exact (hb.pow 2).sub (contDiff_const.mul hc)

private theorem tiltedChartRootPlus_contDiffAt {d : ℕ} (θ : ℝ) (a n : GKEK.Phase d)
    (K : GKEK.Phase d ≃ₗᵢ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hD : 0 < tiltedChartDisc θ a n K 0) :
    ContDiffAt ℝ 1 (tiltedChartRootPlus θ a n K) 0 := by
  have hB := (tiltedChartB_contDiff θ a n K).contDiffAt (x := 0)
  have hD' := (tiltedChartDisc_contDiff θ a n K).contDiffAt (x := 0)
  have hs : ContDiffAt ℝ 1 (fun y => Real.sqrt (tiltedChartDisc θ a n K y)) 0 :=
    hD'.sqrt (ne_of_gt hD)
  change ContDiffAt ℝ 1 (fun y =>
    (-tiltedChartB θ a n K y + Real.sqrt (tiltedChartDisc θ a n K y)) /
      ‖tiltedShearCLM θ n‖ ^ 2) 0
  fun_prop

private theorem tiltedChartRootMinus_contDiffAt {d : ℕ} (θ : ℝ) (a n : GKEK.Phase d)
    (K : GKEK.Phase d ≃ₗᵢ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hD : 0 < tiltedChartDisc θ a n K 0) :
    ContDiffAt ℝ 1 (tiltedChartRootMinus θ a n K) 0 := by
  have hB := (tiltedChartB_contDiff θ a n K).contDiffAt (x := 0)
  have hD' := (tiltedChartDisc_contDiff θ a n K).contDiffAt (x := 0)
  have hs : ContDiffAt ℝ 1 (fun y => Real.sqrt (tiltedChartDisc θ a n K y)) 0 :=
    hD'.sqrt (ne_of_gt hD)
  change ContDiffAt ℝ 1 (fun y =>
    (-tiltedChartB θ a n K y - Real.sqrt (tiltedChartDisc θ a n K y)) /
      ‖tiltedShearCLM θ n‖ ^ 2) 0
  fun_prop

private theorem tiltedChartRootMinus_continuousAt {d : ℕ} (θ : ℝ) (a n : GKEK.Phase d)
    (K : GKEK.Phase d ≃ₗᵢ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)))) :
    ContinuousAt (tiltedChartRootMinus θ a n K) 0 := by
  have hB := (tiltedChartB_contDiff θ a n K).continuous.continuousAt (x := 0)
  have hD := (tiltedChartDisc_contDiff θ a n K).continuous.continuousAt (x := 0)
  have hs : ContinuousAt (fun y => Real.sqrt (tiltedChartDisc θ a n K y)) 0 := hD.sqrt
  change ContinuousAt (fun y =>
    (-tiltedChartB θ a n K y - Real.sqrt (tiltedChartDisc θ a n K y)) /
      ‖tiltedShearCLM θ n‖ ^ 2) 0
  fun_prop

private theorem norm_sq_add_smul_add {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (x y z : F) (t : ℝ) :
    ‖x + t • y + z‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * inner ℝ x y +
      t ^ 2 * ‖y‖ ^ 2 + 2 * inner ℝ x z + 2 * t * inner ℝ y z + ‖z‖ ^ 2 := by
  rw [norm_add_sq_real, norm_add_sq_real]
  simp [norm_smul, Real.norm_eq_abs, inner_add_left,
    inner_smul_left, inner_smul_right]
  rw [mul_pow, sq_abs]
  ring

/-- The tilted terminal is the closure of a bounded connected Lipschitz domain (the Lipschitz-domain
property of terminal ellipsoids, manuscript equation (2.1)). -/
theorem tiltedEllipsoidDomainClosure {d : ℕ} (hd : 1 ≤ d) (q : GKEK.Pos d) (θ r : ℝ)
    (_hθ : 0 < θ) (hr : 0 < r) :
    IsBoundedLipschitzDomainClosure (GKEK.tiltedEllipsoid q θ r) := by
  let Ω := tiltedEllipsoidInterior q θ r
  let E := EuclideanSpace ℝ (Fin (2 * d - 1))
  let S : GKEK.Phase d →L[ℝ] GKEK.Phase d := tiltedShearCLM θ
  have hSapp (x : GKEK.Phase d) : S x = tiltedShearCLM θ x := rfl
  have hΩopen : IsOpen Ω := by
    exact Metric.isOpen_ball.preimage (tiltedEllipsoidMap q θ).continuous
  have hΩlip : Set.IsLipschitzDomain Ω E := by
    refine Set.isLipschitzDomain_iff_exists_mem_normalCylinder.2 ?_
    intro p hp
    rw [hΩopen.frontier_eq] at hp
    have hpcl : p ∈ closure Ω := hp.1
    have hpnot : p ∉ Ω := hp.2
    have hpterm : p ∈ GKEK.tiltedEllipsoid q θ r := by
      rw [tiltedEllipsoidClosure q θ r hr]
      exact hpcl
    have hnorm_le : ‖tiltedEllipsoidMap q θ p‖ ≤ r := by
      rw [tiltedEllipsoid_eq_preimage_closedBall q θ r hr] at hpterm
      have hball := hpterm
      simpa [Metric.mem_closedBall, dist_eq_norm] using hball
    have hnorm_not : ¬ ‖tiltedEllipsoidMap q θ p‖ < r := by
      simpa [Ω, tiltedEllipsoidInterior, Metric.mem_ball, dist_eq_norm] using hpnot
    have hnorm : ‖tiltedEllipsoidMap q θ p‖ = r := le_antisymm hnorm_le (le_of_not_gt hnorm_not)
    let c : GKEK.Phase d := GKEK.Phase.mk q 0
    let a : GKEK.Phase d := p - c
    have hmap : tiltedEllipsoidMap q θ p = S a := by
      simp [S, a, c, tiltedEllipsoidMap, tiltedShearCLE, tiltedShearLE]
    have hinterior_iff (x : GKEK.Phase d) :
        x ∈ Ω ↔ ‖S (x - c)‖ < r := by
      change x ∈ tiltedEllipsoidInterior q θ r ↔ _
      rw [tiltedEllipsoidInterior, mem_preimage, Metric.mem_ball, dist_eq_norm, sub_zero]
      rw [show tiltedEllipsoidMap q θ x = S (x - c) by
        simp [tiltedEllipsoidMap, S, c, tiltedShearCLE, tiltedShearLE]]
    have hSa : ‖S a‖ = r := by rw [← hmap, hnorm]
    have ha : a ≠ 0 := by
      intro ha
      rw [ha, map_zero, norm_zero] at hSa
      exact hr.ne' hSa.symm
    have hSa0 : S a ≠ 0 := by
      intro hs
      rw [hs, norm_zero] at hSa
      exact hr.ne' hSa.symm
    let n : GKEK.Phase d := -(‖a‖⁻¹ • a)
    have hn : ‖n‖ = 1 := by
      have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      simp [n, norm_smul, norm_inv, hapos.ne']
    have hn0 : n ≠ 0 := by
      intro hnz
      rw [hnz, norm_zero] at hn
      norm_num at hn
    have hαeq : -inner ℝ (S a) (S n) = ‖a‖⁻¹ * ‖S a‖ ^ 2 := by
      simp [n, map_smul, inner_smul_right]
    let α : ℝ := -inner ℝ (S a) (S n)
    have hα : 0 < α := by
      dsimp only [α]
      rw [hαeq]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr ha)) (sq_pos_of_pos (norm_pos_iff.mpr hSa0))
    have hSn0 : S n ≠ 0 := by
      intro hz
      have hzero : α = 0 := by simp [α, hz]
      linarith
    have hA : 0 < ‖S n‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hSn0)
    let J := phaseChartIso d hd
    let u : WithLp 2 (ℝ × E) := WithLp.toLp 2 (1, (0 : E))
    let v : WithLp 2 (ℝ × E) := J n
    have hu : ‖u‖ = 1 := by simp [u]
    have hv : ‖v‖ = 1 := by
      change ‖J n‖ = 1
      rw [J.norm_map, hn]
    let R := (ℝ ∙ (u - v))ᗮ.reflection
    have hRu : R u = v := by
      change (ℝ ∙ (u - v))ᗮ.reflection u = v
      exact Submodule.reflection_sub (by rw [hu, hv])
    have hRv : R v = u := by
      have h := congrArg R hRu
      simpa [R, Submodule.reflection_reflection] using h.symm
    let K := J.trans R
    have hKn : K n = u := by simp [K, J, v, hRv]
    have hKsymm : K.symm u = n := by rw [← hKn]; simp [K]
    let W := tiltedChartTangent K
    have hW0 : W 0 = 0 := by
      change K.symm (WithLp.toLp 2 (0, (0 : E))) = 0
      have hpair : ((0 : ℝ), (0 : E)) = (0 : ℝ × E) := rfl
      rw [hpair, WithLp.toLp_zero, map_zero]
    let e : GKEK.Phase d ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E) :=
      (AffineIsometryEquiv.vaddConst ℝ p).symm.trans K.toAffineIsometryEquiv
    have he0 : e p = 0 := by simp [e]
    have hesymm (z : WithLp 2 (ℝ × E)) : e.symm z = p + K.symm z := by
      rw [AffineIsometryEquiv.symm_apply_eq]
      simp [e, AffineIsometryEquiv.coe_trans, K]
    have hsplit (t : ℝ) (y : E) :
        WithLp.toLp 2 (t, y) = t • u + WithLp.toLp 2 (0, y) := by
      apply (WithLp.linearEquiv 2 ℝ (ℝ × E)).injective
      ext <;> simp [u]
    have hcoords (t : ℝ) (y : E) :
        e.symm (WithLp.toLp 2 (t, y)) = p + (t • n + W y) := by
      rw [hesymm, hsplit, map_add, map_smul, hKsymm]
      rfl
    have hquad (t : ℝ) (y : E) :
        ‖S (a + t • n + W y)‖ ^ 2 - r ^ 2 =
          ‖S n‖ ^ 2 * t ^ 2 + 2 * tiltedChartB θ a n K y * t +
            tiltedChartC θ a K y := by
      have hSnorm : ‖S n‖ = ‖a‖⁻¹ * ‖S a‖ := by
        simp [n, map_smul, norm_smul, norm_inv]
      have hBform : tiltedChartB θ a n K y =
          inner ℝ (S a) (S n) + inner ℝ (S n) (S (W y)) := by
        change inner ℝ (S a) (S n) +
          innerSL ℝ (S n) (S (W y)) = _
        rw [innerSL_apply_apply]
      have hCform : tiltedChartC θ a K y =
          2 * inner ℝ (S a) (S (W y)) + ‖S (W y)‖ ^ 2 := by
        change 2 * innerSL ℝ (S a) (S (W y)) + ‖S (W y)‖ ^ 2 = _
        rw [innerSL_apply_apply]
      calc
        ‖S (a + t • n + W y)‖ ^ 2 - r ^ 2 =
            ‖S a + t • S n + S (W y)‖ ^ 2 - r ^ 2 := by
              rw [map_add, map_add, map_smul]
        _ = _ := by
          rw [norm_sq_add_smul_add]
          rw [hSa, hSnorm, hBform, hCform]
          rw [← hSapp a, ← hSapp n]
          ring
    have hB0 : tiltedChartB θ a n K 0 = -α := by
      simp [tiltedChartB, α, W, S, hW0, innerSL_apply_apply]
    have hC0 : tiltedChartC θ a K 0 = 0 := by
      simp [tiltedChartC, W, hW0, innerSL_apply_apply]
    have hD0 : tiltedChartDisc θ a n K 0 = α ^ 2 := by
      simp [tiltedChartDisc, hB0, hC0]
    have hDpos : 0 < tiltedChartDisc θ a n K 0 := by rw [hD0]; positivity
    have hsqrt0 : Real.sqrt (tiltedChartDisc θ a n K 0) = α := by
      rw [hD0, Real.sqrt_sq_eq_abs, abs_of_pos hα]
    have hφ0 : tiltedChartRootMinus θ a n K 0 = 0 := by
      simp [tiltedChartRootMinus, hB0, hsqrt0]
    let A : ℝ := ‖S n‖ ^ 2
    have hAdef : A = ‖S n‖ ^ 2 := rfl
    let height := α / (2 * A)
    have hheight : 0 < height := by positivity
    have hψ0 : tiltedChartRootPlus θ a n K 0 = 4 * height := by
      rw [tiltedChartRootPlus, hB0, hsqrt0, show ‖S n‖ ^ 2 = A by rfl]
      dsimp only [height]
      field_simp [ne_of_gt hA]
      ring
    have hDcont : ContinuousAt (tiltedChartDisc θ a n K) 0 :=
      (tiltedChartDisc_contDiff θ a n K).continuous.continuousAt (x := 0)
    have hψcont : ContinuousAt (tiltedChartRootPlus θ a n K) 0 := by
      have hB := (tiltedChartB_contDiff θ a n K).continuous.continuousAt (x := 0)
      have hD := (tiltedChartDisc_contDiff θ a n K).continuous.continuousAt (x := 0)
      have hs : ContinuousAt (fun y => Real.sqrt (tiltedChartDisc θ a n K y)) 0 := hD.sqrt
      change ContinuousAt (fun y =>
        (-tiltedChartB θ a n K y + Real.sqrt (tiltedChartDisc θ a n K y)) /
          ‖tiltedShearCLM θ n‖ ^ 2) 0
      fun_prop
    have hDneigh : {y : E | 0 < tiltedChartDisc θ a n K y} ∈ 𝓝 (0 : E) :=
      hDcont.preimage_mem_nhds (Ioi_mem_nhds hDpos)
    have hψneigh : {y : E | height < tiltedChartRootPlus θ a n K y} ∈ 𝓝 (0 : E) :=
      hψcont.preimage_mem_nhds (Ioi_mem_nhds (by rw [hψ0]; linarith))
    have hneigh : {y : E | 0 < tiltedChartDisc θ a n K y ∧
        height < tiltedChartRootPlus θ a n K y} ∈ 𝓝 (0 : E) :=
      by simpa only [Set.ofPred_and] using Filter.inter_mem hDneigh hψneigh
    obtain ⟨b, hb, hball⟩ := Metric.mem_nhds_iff.mp hneigh
    let φ := tiltedChartRootMinus θ a n K
    have hφsmooth : ContDiffAt ℝ 1 φ 0 :=
      tiltedChartRootMinus_contDiffAt θ a n K hDpos
    have hgraph : ∀ z ∈ TauCeti.normalCylinder height b,
        (e.symm z ∈ Ω ↔ φ z.snd < z.fst) := by
      intro z hz
      rw [TauCeti.mem_normalCylinder] at hz
      have hysnd : z.snd ∈ Metric.ball (0 : E) b := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz.2.2
      have hD_y : 0 < tiltedChartDisc θ a n K z.snd :=
        (hball hysnd).1
      have hψ_y : height < tiltedChartRootPlus θ a n K z.snd :=
        (hball hysnd).2
      have hfactor :
          ‖S n‖ ^ 2 * z.fst ^ 2 +
              2 * tiltedChartB θ a n K z.snd * z.fst +
              tiltedChartC θ a K z.snd =
            ‖S n‖ ^ 2 * (z.fst - tiltedChartRootPlus θ a n K z.snd) *
              (z.fst - φ z.snd) := by
        dsimp [φ, tiltedChartRootPlus, tiltedChartRootMinus]
        have hsqrt :
            Real.sqrt (tiltedChartDisc θ a n K z.snd) ^ 2 =
              tiltedChartDisc θ a n K z.snd :=
          Real.sq_sqrt (le_of_lt hD_y)
        simp only [tiltedChartDisc] at hsqrt ⊢
        simp only [← hSapp n] at hsqrt ⊢
        field_simp [ne_of_gt hA]
        linear_combination hsqrt
      have hsign :
          (‖S n‖ ^ 2 * z.fst ^ 2 +
            2 * tiltedChartB θ a n K z.snd * z.fst +
            tiltedChartC θ a K z.snd < 0) ↔ φ z.snd < z.fst := by
        rw [hfactor]
        have hright : z.fst - tiltedChartRootPlus θ a n K z.snd < 0 := by
          linarith [hz.2.1, hψ_y]
        constructor
        · intro hh
          by_contra hnot
          have hleft : z.fst - φ z.snd ≤ 0 := by linarith
          have hfirst : ‖S n‖ ^ 2 *
              (z.fst - tiltedChartRootPlus θ a n K z.snd) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (le_of_lt hA) (le_of_lt hright)
          have hnonneg : 0 ≤ ‖S n‖ ^ 2 *
              (z.fst - tiltedChartRootPlus θ a n K z.snd) *
              (z.fst - φ z.snd) := mul_nonneg_of_nonpos_of_nonpos hfirst hleft
          exact (not_lt_of_ge hnonneg) hh
        · intro hh
          have hleft : 0 < z.fst - φ z.snd := by linarith
          have hfirst : ‖S n‖ ^ 2 *
              (z.fst - tiltedChartRootPlus θ a n K z.snd) < 0 :=
            mul_neg_of_pos_of_neg hA hright
          exact mul_neg_of_neg_of_pos hfirst hleft
      have hecoord := hcoords z.fst z.snd
      have hshift : (e.symm z) - c = a + z.fst • n + W z.snd := by
        have hzrep : (WithLp.toLp 2 (z.fst, z.snd) : WithLp 2 (ℝ × E)) = z := by
          apply (WithLp.linearEquiv 2 ℝ (ℝ × E)).injective
          rfl
        rw [← hzrep, hcoords]
        dsimp [a, c]
        module
      rw [hinterior_iff, hshift]
      rw [← sq_lt_sq₀ (norm_nonneg _) hr.le]
      have hsub : ‖S (a + z.fst • n + W z.snd)‖ ^ 2 < r ^ 2 ↔
          ‖S (a + z.fst • n + W z.snd)‖ ^ 2 - r ^ 2 < 0 := by
        constructor <;> intro hh <;> linarith
      rw [hsub, hquad]
      exact hsign
    let L : ℝ≥0 := ‖fderiv ℝ φ 0‖₊ + 1
    have hL : ‖fderiv ℝ φ 0‖₊ < L := by
      dsimp [L]
      exact lt_add_one _
    obtain ⟨ψ, b', hb', hb'le, hEq, hchart⟩ :=
      TauCeti.exists_isLipschitzChartWith_of_contDiffAt hheight hb hφ0 hφsmooth
        hL hgraph
    exact ⟨e, ψ, L, height, b', hchart.toIsLipschitzChart, by
      rw [he0]
      exact TauCeti.zero_mem_normalCylinder hheight hb'⟩
  refine ⟨Ω, ⟨tiltedEllipsoidInterior_bounded q θ r,
    tiltedEllipsoidInterior_connected q θ r hr, hΩlip⟩,
    tiltedEllipsoidClosure q θ r hr⟩

end GKEK.Internal.Capacity

end
