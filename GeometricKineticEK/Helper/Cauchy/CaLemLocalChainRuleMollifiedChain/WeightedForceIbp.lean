/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleMollifiedChain.ForceMomentum
import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleMollifiedChain.MomentumFiberIbp
import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.ProductDensity
import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra

/-! # Weighted force integration by parts for the mollified chain rule -/

@[expose] public section

open MeasureTheory Set Topology
open scoped ContDiff ENNReal Pointwise

namespace GKEK.Internal.Cauchy

private theorem localChainWeightedForceIBPDensityPartial {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (q p : Pos d) (i : Fin d) :
    fderiv ℝ (fun p' : Pos d => GKEK.gibbsDensity U ε (Phase.mk q p')) p
      (EuclideanSpace.single i 1) =
      GKEK.gibbsDensity U ε (Phase.mk q p) * (-(ε⁻¹) * p i) := by
  let g : Pos d → ℝ := fun p => (-(ε⁻¹)) * (U q + ‖p‖ ^ 2 / 2)
  have hnormContDiff : ContDiff ℝ ∞ (fun p : Pos d => ‖p‖ ^ 2) := by
    have heq : (fun p : Pos d => ‖p‖ ^ 2) = fun p => inner ℝ p p := by
      funext p
      exact (real_inner_self_eq_norm_sq p).symm
    rw [heq]
    exact contDiff_inner.comp (contDiff_id.prodMk contDiff_id)
  have hnormDiff (p : Pos d) : DifferentiableAt ℝ (fun p : Pos d => ‖p‖ ^ 2) p :=
    (hnormContDiff.differentiable (by norm_num)) p
  have hhalf (p e : Pos d) :
      fderiv ℝ (fun x : Pos d => ‖x‖ ^ 2 / 2) p e = inner ℝ p e := by
    have hnormDer : fderiv ℝ (fun x : Pos d => ‖x‖ ^ 2) p e =
        2 * inner ℝ p e := by
      rw [fderiv_norm_sq (F := Pos d)]
      simp [innerSL]
    have heq : (fun x : Pos d => ‖x‖ ^ 2 / 2) =
        fun x => ‖x‖ ^ 2 * (2⁻¹ : ℝ) := by funext x; ring
    rw [heq, fderiv_mul_const (hnormDiff p), smul_apply, hnormDer]
    ring
  have hinsideDiff (p : Pos d) :
      DifferentiableAt ℝ (fun p : Pos d => U q + ‖p‖ ^ 2 / 2) p := by
    have hnorm : DifferentiableAt ℝ (fun p : Pos d => ‖p‖ ^ 2) p := hnormDiff p
    fun_prop
  have hinsideDer (p e : Pos d) :
      fderiv ℝ (fun x : Pos d => U q + ‖x‖ ^ 2 / 2) p e = inner ℝ p e := by
    rw [fderiv_const_add]
    exact hhalf p e
  have hgdiff (p : Pos d) : DifferentiableAt ℝ g p := by
    dsimp [g]
    exact (hinsideDiff p).const_mul _
  have hgd (p : Pos d) (e : Pos d) :
      fderiv ℝ g p e = -(ε⁻¹) * inner ℝ p e := by
    dsimp [g]
    rw [fderiv_const_mul (hinsideDiff p), smul_apply, hinsideDer]
    ring
  have hgexp : DifferentiableAt ℝ Real.exp (g p) := Real.differentiable_exp.differentiableAt
  have hcomp := fderiv_comp p hgexp (hgdiff p)
  have hExp (e : Pos d) :
      fderiv ℝ (Real.exp ∘ g) p e = Real.exp (g p) * (-(ε⁻¹) * inner ℝ p e) := by
    rw [hcomp]
    simp only [ContinuousLinearMap.comp_apply, hgd p e, fderiv_eq_smul_deriv]
    simp [Real.deriv_exp, smul_eq_mul]
    ring
  have hfun : (fun p' : Pos d => GKEK.gibbsDensity U ε (Phase.mk q p')) = Real.exp ∘ g := by
    funext p'
    change Real.exp (-GKEK.ham U (Phase.mk q p') / ε) = Real.exp (g p')
    apply congrArg Real.exp
    dsimp [g]
    simp only [GKEK.ham, Phase.mk, Phase.q, Phase.p, WithLp.ofLp_toLp]
    ring
  rw [hfun, hExp]
  have he : inner ℝ p (EuclideanSpace.single i 1) = p i := by
    rw [EuclideanSpace.inner_single_right]
    simp
  have hrho : GKEK.gibbsDensity U ε (Phase.mk q p) = Real.exp (g p) := congrFun hfun p
  rw [he, hrho]

private theorem localChainWeightedForceIBPSpacetimePartialContDiff {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d) :
    ContDiff ℝ ∞ (fun z => GKEK.spacetimeMomentumPartial ψ i z) := by
  let f : (ℝ × Phase d) → Pos d → ℝ := fun z p =>
    ψ (z.1, Phase.mk z.2.q p)
  have hq : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.q) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
      (WithLp.ofLp z.2).1)
    exact WithLp.contDiff_ofLp.fst.comp (by fun_prop)
  have hq' : ContDiff ℝ ∞ (fun z : (ℝ × Phase d) × Pos d => z.1.2.q) :=
    hq.comp (by fun_prop)
  have hpair : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => (z.1.2.q, z.2)) :=
    hq'.prodMk (by fun_prop)
  have hphase : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => Phase.mk z.1.2.q z.2) := by
    change ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => WithLp.toLp 2 (z.1.2.q, z.2))
    exact WithLp.contDiff_toLp.comp hpair
  have ht : ContDiff ℝ ∞ (fun z : (ℝ × Phase d) × Pos d => z.1.1) := by
    fun_prop
  have hmap : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => (z.1.1, Phase.mk z.1.2.q z.2)) :=
    ht.prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := hψ.comp hmap
  have hp : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.p) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
      (WithLp.ofLp z.2).2)
    exact WithLp.contDiff_ofLp.snd.comp (by fun_prop)
  have hk : ContDiff ℝ ∞
      (fun _ : ℝ × Phase d => EuclideanSpace.single i (1 : ℝ)) := contDiff_const
  have hpartial := hjoint.fderiv_apply hp hk (by simp)
  simpa [GKEK.spacetimeMomentumPartial, f] using hpartial

private theorem localChainWeightedForceIBPGradCoord {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (i : Fin d) (z : ℝ × Phase d) :
    GKEK.spacetimeMomentumPartial ψ i z = GKEK.gradP ψ z i := by
  unfold GKEK.spacetimeMomentumPartial GKEK.gradP
  calc
    fderiv ℝ (fun p : Pos d => ψ (z.1, Phase.mk z.2.q p)) z.2.p
        (EuclideanSpace.single i 1) =
        inner ℝ (gradient (fun p : Pos d => ψ (z.1, Phase.mk z.2.q p)) z.2.p)
          (EuclideanSpace.single i 1) := inner_gradient_left.symm
    _ = (gradient (fun p : Pos d => ψ (z.1, Phase.mk z.2.q p)) z.2.p) i := by
      rw [EuclideanSpace.inner_single_right]
      simp

private theorem localChainWeightedForceIBPTestPartial {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (v : ℝ × Phase d → ℝ) (hv : ∀ t, ContDiff ℝ 1 (fun x : Phase d => v (t,x)))
    (z : ℝ × Phase d) (i : Fin d) :
    GKEK.spacetimeMomentumPartial
        (fun y => ψ y * deriv β (v y) * GKEK.gibbsDensity U ε y.2) i z =
      (deriv β (v z) * GKEK.gibbsDensity U ε z.2) *
          GKEK.spacetimeMomentumPartial ψ i z +
        (ψ z * GKEK.gibbsDensity U ε z.2 * deriv (deriv β) (v z)) *
          GKEK.spacetimeMomentumPartial v i z +
        (ψ z * deriv β (v z)) *
          GKEK.spacetimeMomentumPartial (fun y => GKEK.gibbsDensity U ε y.2) i z := by
  let ι : Pos d → ℝ × Phase d := fun p => (z.1, Phase.mk z.2.q p)
  let a : Pos d → ℝ := fun p => ψ (ι p)
  let b : Pos d → ℝ := fun p => deriv β (v (ι p))
  let c : Pos d → ℝ := fun p => GKEK.gibbsDensity U ε (Phase.mk z.2.q p)
  have hphase : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk z.2.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hι : ContDiff ℝ ∞ ι := by
    exact contDiff_const.prodMk hphase
  have ha : ContDiff ℝ 1 a := by
    dsimp [a, ι]
    exact (hψ.of_le (by norm_num)).comp (hι.of_le (by norm_num))
  have hvphase : ContDiff ℝ 1 (fun p : Pos d => v (z.1, Phase.mk z.2.q p)) := by
    have hphase1 : ContDiff ℝ 1 (fun p : Pos d => Phase.mk z.2.q p) :=
      hphase.of_le (by norm_num)
    exact (hv z.1).comp hphase1
  have hβderiv : ContDiff ℝ 1 (deriv β) := hβ.deriv'
  have hb : ContDiff ℝ 1 b := by
    dsimp [b, ι]
    exact hβderiv.comp hvphase
  have hnorm : ContDiff ℝ ∞ (fun p : Pos d => ‖p‖ ^ 2) := by
    have heq : (fun p : Pos d => ‖p‖ ^ 2) = fun p => inner ℝ p p := by
      funext p
      exact (real_inner_self_eq_norm_sq p).symm
    rw [heq]
    exact contDiff_inner.comp (contDiff_id.prodMk contDiff_id)
  have hc : ContDiff ℝ 1 c := by
    change ContDiff ℝ 1 (fun p : Pos d =>
      Real.exp (-(U z.2.q + ‖p‖ ^ 2 / 2) / ε))
    have hkin : ContDiff ℝ ∞ (fun p : Pos d => ‖p‖ ^ 2 / 2) := hnorm.div_const 2
    have hham : ContDiff ℝ ∞ (fun p : Pos d => U z.2.q + ‖p‖ ^ 2 / 2) :=
      contDiff_const.add hkin
    exact (Real.contDiff_exp.comp (hham.neg.div_const ε)).of_le (by norm_num)
  have haDiff : DifferentiableAt ℝ a z.2.p :=
    (ha.contDiffAt (x := z.2.p)).differentiableAt (by norm_num)
  have hbDiff : DifferentiableAt ℝ b z.2.p :=
    (hb.contDiffAt (x := z.2.p)).differentiableAt (by norm_num)
  have hcDiff : DifferentiableAt ℝ c z.2.p :=
    (hc.contDiffAt (x := z.2.p)).differentiableAt (by norm_num)
  let e : Pos d := EuclideanSpace.single i 1
  have hβcomp : fderiv ℝ b z.2.p e =
      deriv (deriv β) (v z) *
        fderiv ℝ (fun p => v (z.1, Phase.mk z.2.q p)) z.2.p e := by
    have hvDiff : DifferentiableAt ℝ
        (fun p => v (z.1, Phase.mk z.2.q p)) z.2.p :=
      (hvphase.differentiable (by norm_num)) z.2.p
    have houter : DifferentiableAt ℝ (deriv β)
        (v (z.1, Phase.mk z.2.q z.2.p)) :=
      (hβderiv.differentiable (by norm_num)) _
    have hcomp := fderiv_comp z.2.p houter hvDiff
    have hz : Phase.mk z.2.q z.2.p = z.2 := by
      change WithLp.toLp 2 (WithLp.ofLp z.2) = z.2
      exact WithLp.toLp_ofLp 2 z.2
    change fderiv ℝ (deriv β ∘ fun p => v (z.1, Phase.mk z.2.q p)) z.2.p e = _
    rw [hcomp]
    simp only [ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv]
    rw [hz]
    simp only [smul_eq_mul]
    ring
  have hρcomp : fderiv ℝ c z.2.p e =
      fderiv ℝ (fun p => GKEK.gibbsDensity U ε (Phase.mk z.2.q p)) z.2.p e := rfl
  have habcd := fderiv_mul (haDiff.mul hbDiff) hcDiff
  have hab := fderiv_mul haDiff hbDiff
  change fderiv ℝ ((a * b) * c) z.2.p e = _
  rw [fderiv_mul (haDiff.mul hbDiff) hcDiff, fderiv_mul haDiff hbDiff]
  have hψpartial : fderiv ℝ a z.2.p e = GKEK.spacetimeMomentumPartial ψ i z := by
    change fderiv ℝ (fun p => ψ (z.1, Phase.mk z.2.q p)) z.2.p e = _
    rfl
  have hvpartial : fderiv ℝ (fun p => v (z.1, Phase.mk z.2.q p)) z.2.p e =
      GKEK.spacetimeMomentumPartial v i z := rfl
  have hρpartial : fderiv ℝ c z.2.p e =
      GKEK.spacetimeMomentumPartial (fun y => GKEK.gibbsDensity U ε y.2) i z := rfl
  change ((a * b) z.2.p * fderiv ℝ c z.2.p e +
      c z.2.p * (a z.2.p * fderiv ℝ b z.2.p e +
        b z.2.p * fderiv ℝ a z.2.p e)) = _
  rw [hβcomp, hρcomp, hψpartial, hvpartial, hρpartial]
  have hz : Phase.mk z.2.q z.2.p = z.2 := by
    change WithLp.toLp 2 (WithLp.ofLp z.2) = z.2
    exact WithLp.toLp_ofLp 2 z.2
  simp [a, b, c, ι, hz]
  ring

private theorem localChainWeightedForceIBPValueContinuous {d : ℕ}
    (v : ℝ × Phase d → ℝ)
    (hJets : ∀ k : ℕ, k ≤ 1 → Continuous (fun z : ℝ × Phase d =>
      iteratedFDeriv ℝ k (fun y : Phase d => v (z.1,y)) z.2)) :
    Continuous v := by
  have h0 := hJets 0 (by norm_num)
  have h0' : Continuous (fun z : ℝ × Phase d =>
      (continuousMultilinearCurryFin0 ℝ (Phase d) ℝ).symm (v z)) := by
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def] using h0
  have hcomp := (continuousMultilinearCurryFin0 ℝ (Phase d) ℝ).continuous.comp h0'
  have heq : (fun z : ℝ × Phase d =>
      (continuousMultilinearCurryFin0 ℝ (Phase d) ℝ)
        ((continuousMultilinearCurryFin0 ℝ (Phase d) ℝ).symm (v z))) = v := by
    funext z
    exact (continuousMultilinearCurryFin0 ℝ (Phase d) ℝ).apply_symm_apply (v z)
  exact heq ▸ hcomp

private theorem localChainWeightedForceIBPPhaseFDerivP {d : ℕ}
    (g : Phase d → ℝ) (hg : ContDiff ℝ 1 g) (x : Phase d) (p : Pos d) :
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

private theorem localChainWeightedForceIBPDensityContDiff {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (q : Pos d) :
    ContDiff ℝ ∞ (fun p : Pos d => GKEK.gibbsDensity U ε (Phase.mk q p)) := by
  have hnorm : ContDiff ℝ ∞ (fun p : Pos d => ‖p‖ ^ 2) := by
    have heq : (fun p : Pos d => ‖p‖ ^ 2) = fun p => inner ℝ p p := by
      funext p
      exact (real_inner_self_eq_norm_sq p).symm
    rw [heq]
    exact contDiff_inner.comp (contDiff_id.prodMk contDiff_id)
  have hkin : ContDiff ℝ ∞ (fun p : Pos d => ‖p‖ ^ 2 / 2) := hnorm.div_const 2
  have hham : ContDiff ℝ ∞ (fun p : Pos d => U q + ‖p‖ ^ 2 / 2) :=
    contDiff_const.add hkin
  change ContDiff ℝ ∞ (fun p : Pos d => Real.exp (-(U q + ‖p‖ ^ 2 / 2) / ε))
  exact Real.contDiff_exp.comp (hham.neg.div_const ε)

private theorem localChainWeightedForceIBPIntegralOfSupport {E : Type*}
    [MeasurableSpace E] [TopologicalSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f : E → ℝ} {μ : Measure E}
    (hs : MeasurableSet s) (hfi : Integrable f μ) (hfs : tsupport f ⊆ s) :
    ∫ x in s, f x ∂μ = ∫ x, f x ∂μ := by
  have hzero : ∫ x in sᶜ, f x ∂μ = 0 := by
    rw [← integral_indicator hs.compl]
    apply integral_eq_zero_of_ae
    filter_upwards with x
    by_cases hx : x ∈ sᶜ
    · have hfx : f x = 0 := by
        by_contra hne
        exact hx (hfs (subset_tsupport f (Function.mem_support.mpr hne)))
      simp [hx, hfx]
    · simp [hx]
  calc
    ∫ x in s, f x ∂μ = (∫ x in s, f x ∂μ) + 0 := by simp
    _ = ∫ x, f x ∂μ := by rw [← hzero]; exact integral_add_compl hs hfi

private theorem localChainWeightedForceIBPInteriorOpen {d : ℕ}
    (D : Set (Phase d)) (hD : IsOpen D) (δ : {δ : ℝ // 0 < δ}) :
    IsOpen (phaseδInterior D δ.1) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hBallCompact : IsCompact (Metric.closedBall x δ.1) := isCompact_closedBall x δ.1
  obtain ⟨η, hη, hηD⟩ := hBallCompact.exists_cthickening_subset_open hD hx
  apply Filter.mem_of_superset (Metric.ball_mem_nhds x hη)
  intro y hy
  change Metric.closedBall y δ.1 ⊆ D
  intro z hz
  have hxy : dist x y < η := by simpa [dist_comm] using Metric.mem_ball.mp hy
  have hyz : dist y z ≤ δ.1 := by simpa [dist_comm] using Metric.mem_closedBall.mp hz
  have hxz : dist x z ≤ δ.1 + dist x y := by
    calc
      dist x z ≤ dist x y + dist y z := dist_triangle x y z
      _ ≤ dist x y + δ.1 := by linarith [hyz]
      _ = δ.1 + dist x y := by ring
  have hsum : Metric.closedBall x δ.1 + Metric.closedBall (0 : Phase d) (dist x y) =
      Metric.closedBall x (δ.1 + dist x y) := by
    simpa only [add_zero] using
      closedBall_add_closedBall δ.2.le (dist_nonneg) x (0 : Phase d)
  have hzsum : z ∈ Metric.closedBall x δ.1 +
      Metric.closedBall (0 : Phase d) (dist x y) := by
    rw [hsum]
    exact Metric.mem_closedBall.mpr (by simpa [dist_comm, add_comm] using hxz)
  rcases Set.mem_add.mp hzsum with ⟨a, ha, b, hb, hab⟩
  apply hηD
  apply Metric.mem_cthickening_of_dist_le z a η (Metric.closedBall x δ.1) ha
  calc
    dist z a = dist b 0 := by rw [← hab]; simp [dist_eq_norm]
    _ ≤ dist x y := Metric.mem_closedBall.mp hb
    _ ≤ η := hxy.le

private theorem localChainWeightedForceIBPPartialContinuous {d : ℕ}
    (v : ℝ × Phase d → ℝ)
    (hv : ∀ t, ContDiff ℝ 1 (fun x : Phase d => v (t,x)))
    (hJets : ∀ k : ℕ, k ≤ 1 → Continuous (fun z : ℝ × Phase d =>
      iteratedFDeriv ℝ k (fun y : Phase d => v (z.1,y)) z.2))
    (i : Fin d) :
    Continuous (fun z => GKEK.spacetimeMomentumPartial v i z) := by
  let h1 := hJets 1 (by norm_num)
  let ξ : Phase d := Phase.mk 0 (EuclideanSpace.single i 1)
  let e : Fin 1 → Phase d := fun _ => ξ
  have hEval : Continuous
      (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Phase d) ℝ => A e) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Phase d) ℝ e).continuous
  have h := hEval.comp h1
  have heval (z : ℝ × Phase d) :
      iteratedFDeriv ℝ 1 (fun y : Phase d => v (z.1,y)) z.2 e =
        GKEK.spacetimeMomentumPartial v i z := by
    have hphase : ContDiff ℝ 1 (fun y : Phase d => v (z.1,y)) :=
      (hv z.1).of_le (by norm_num)
    have hslice := localChainWeightedForceIBPPhaseFDerivP
      (fun y : Phase d => v (z.1,y)) hphase z.2
      (EuclideanSpace.single i 1)
    simpa [e, ξ, GKEK.spacetimeMomentumPartial, iteratedFDeriv_one_apply] using hslice
  exact h.congr fun z => heval z

set_option linter.style.haveILetI false in
/-- The mollified chain step in the proof of Lemma (ca:lem:local-chain-rule): the force commutator's
momentum divergence can be moved onto the compactly supported Gibbs-weighted chain test. -/
theorem localChainMollifiedWeightedForceIBP {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (I : Set ℝ) (D : Set (Phase d)) (hI : IsOpen I) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (GKEK.projQ D) U)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (u : ℝ × Phase d → ℝ)
    (hu : LocallyIntegrableOn u (I ×ˢ D) (volume.prod volume))
    (K : Set (ℝ × Phase d)) (hK : IsCompact K)
    (hKI : K ⊆ I ×ˢ phaseδInterior D δ.1)
    (v : ℝ × Phase d → ℝ)
    (hv : ∀ t, ContDiff ℝ 1 (fun x : Phase d => v (t,x)))
    (hJets : ∀ k : ℕ, k ≤ 1 → Continuous (fun z : ℝ × Phase d =>
      iteratedFDeriv ℝ k (fun y : Phase d => v (z.1,y)) z.2))
    (hF : MemLp (fun z => forceCommutator U φ δ u z.1 z.2) 2 (volume.restrict K))
    (hDiv : MemLp (momentumDivergence
      (fun z => forceCommutator U φ δ u z.1 z.2)) 2 (volume.restrict K))
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (ψ : ℝ × Phase d → ℝ) (hψ : IsSmoothCompactTimePhaseTest ψ)
    (hψK : tsupport ψ ⊆ K) :
    (∫ z in K, (fun z => ψ z * deriv β (v z)) z *
        momentumDivergence (fun z => forceCommutator U φ δ u z.1 z.2) z
        ∂(volume.prod (gibbs U ε))) =
      -(∫ z in K, inner ℝ (forceCommutator U φ δ u z.1 z.2)
        (GKEK.gradP
          (fun y => ψ y * deriv β (v y) * GKEK.gibbsDensity U ε y.2) z)
        ∂(volume.prod volume)) := by
  classical
  let μG : Measure (ℝ × Phase d) := volume.prod (gibbs U ε)
  let μL : Measure (ℝ × Phase d) := volume
  let P : Set (Phase d) := Prod.snd '' K
  let S : Set (ℝ × Phase d) := Set.univ ×ˢ P
  let ρ : ℝ × Phase d → ℝ≥0∞ := fun z => ENNReal.ofReal (GKEK.gibbsDensity U ε z.2)
  let F : ℝ × Phase d → Pos d := fun z => forceCommutator U φ δ u z.1 z.2
  let a : ℝ × Phase d → ℝ := fun z => ψ z * deriv β (v z)
  let b : ℝ × Phase d → ℝ := fun z => GKEK.gibbsDensity U ε z.2
  let L : ℝ × Phase d → ℝ :=
    (fun z => a z * b z) * (fun z => momentumDivergence F z)
  let R : ℝ × Phase d → ℝ := fun z => inner ℝ (F z)
    (GKEK.gradP (fun y => ψ y * deriv β (v y) * GKEK.gibbsDensity U ε y.2) z)
  have hPcompact : IsCompact P := hK.image continuous_snd
  have hPD : P ⊆ D := by
    intro x hx
    rcases hx with ⟨z, hz, rfl⟩
    have hinterior : phaseδInterior D δ.1 ⊆ D := by
      intro y hy
      apply hy
      simp [Metric.mem_closedBall, dist_self, δ.2.le]
    exact hinterior ((hKI hz).2)
  have hUcont : ContinuousOn U (GKEK.projQ D) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hUloc.restrict.continuous
  have hUonP : ContinuousOn U (Phase.q '' P) := by
    apply hUcont.mono
    intro q hq
    rcases hq with ⟨x, hx, rfl⟩
    exact ⟨x, hPD hx, rfl⟩
  have hProduct := weightedTestsEquivalenceProductDensityOnCompactBase
    U ε hε P hUonP P hPcompact subset_rfl volume
  have hSmeas : MeasurableSet S := MeasurableSet.univ.prod hPcompact.measurableSet
  have hKS : K ⊆ S := by
    intro z hz
    exact ⟨Set.mem_univ _, ⟨z, hz, rfl⟩⟩
  have hMeasureS : μG.restrict S = (μL.restrict S).withDensity ρ := by
    simpa [μG, μL, ρ, S, Measure.volume_eq_prod] using hProduct.2
  have hMeasureK : μG.restrict K = (μL.restrict K).withDensity ρ := by
    calc
      μG.restrict K = (μG.restrict S).restrict K := by
        symm
        exact Measure.restrict_restrict_of_subset hKS
      _ = ((μL.restrict S).withDensity ρ).restrict K := by rw [hMeasureS]
      _ = ((μL.restrict S).restrict K).withDensity ρ :=
        MeasureTheory.restrict_withDensity' K ρ
      _ = (μL.restrict K).withDensity ρ := by rw [Measure.restrict_restrict_of_subset hKS]
  have hρmeas : AEMeasurable ρ (μL.restrict K) := by
    have hρKprod : AEMeasurable ρ ((volume.prod volume).restrict K) := by
      apply hProduct.1.mono_measure
      exact Measure.restrict_mono_set (volume.prod volume) hKS
    simpa [μL, Measure.volume_eq_prod] using hρKprod
  have hρtop : ∀ᵐ z ∂(μL.restrict K), ρ z < ⊤ := by
    filter_upwards [] with z
    exact ENNReal.ofReal_lt_top
  have hUphase : ContinuousOn (fun x : Phase d => U x.q) P := by
    apply hUonP.comp (WithLp.continuous_fst 2 (Pos d) (Pos d)).continuousOn
    intro x hx
    exact ⟨x, hx, rfl⟩
  have hnormp : Continuous (fun x : Phase d => ‖x.p‖) :=
    continuous_norm.comp (WithLp.continuous_snd 2 (Pos d) (Pos d))
  have hkinetic : ContinuousOn (fun x : Phase d => ‖x.p‖ ^ 2 / 2) P :=
    ((hnormp.pow 2).div_const 2).continuousOn
  have hham : ContinuousOn (GKEK.ham U) P := by
    convert hUphase.add hkinetic using 1
    ext x
    rfl
  have hρP : ContinuousOn (fun x : Phase d => GKEK.gibbsDensity U ε x) P := by
    change ContinuousOn (fun x : Phase d => Real.exp (-GKEK.ham U x / ε)) P
    exact Real.continuous_exp.comp_continuousOn (hham.neg.div_const ε)
  have hρK : ContinuousOn b K := by
    apply hρP.comp continuous_snd.continuousOn
    intro z hz
    exact ⟨z, hz, rfl⟩
  have hvcont : Continuous v := localChainWeightedForceIBPValueContinuous v hJets
  have hβderiv : ContDiff ℝ 1 (deriv β) := hβ.deriv'
  have hβsecond : Continuous (deriv (deriv β)) :=
    hβderiv.continuous_deriv (by norm_num)
  have haCont : ContinuousOn a K := by
    dsimp [a]
    exact (hψ.1.continuous.mul ((hβderiv.continuous.comp hvcont))).continuousOn
  have haρCont : ContinuousOn (fun z => a z * b z) K := haCont.mul hρK
  have hρpartial_eq (i : Fin d) (z : ℝ × Phase d) :
      GKEK.spacetimeMomentumPartial (fun y => GKEK.gibbsDensity U ε y.2) i z =
        b z * (-(ε⁻¹) * z.2.p i) := by
    have hz : Phase.mk z.2.q z.2.p = z.2 := by
      change WithLp.toLp 2 (WithLp.ofLp z.2) = z.2
      exact WithLp.toLp_ofLp 2 z.2
    simpa [GKEK.spacetimeMomentumPartial, b, hz] using
      localChainWeightedForceIBPDensityPartial U ε z.2.q z.2.p i
  have hρpartial (i : Fin d) : ContinuousOn
      (fun z => GKEK.spacetimeMomentumPartial
        (fun y => GKEK.gibbsDensity U ε y.2) i z) K := by
    have hpcont : Continuous (fun p : Pos d => p i) := by
      exact (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ))
    have hp : ContinuousOn (fun z : ℝ × Phase d => z.2.p i) K := by
      exact ((hpcont.comp (WithLp.continuous_snd 2 (Pos d) (Pos d))).comp
        continuous_snd).continuousOn
    have heq : (fun z : ℝ × Phase d =>
        GKEK.spacetimeMomentumPartial
          (fun y => GKEK.gibbsDensity U ε y.2) i z) =
        fun z => b z * (-(ε⁻¹) * z.2.p i) := by
      funext z
      exact hρpartial_eq i z
    rw [heq]
    exact hρK.mul (continuousOn_const.mul hp)
  have hψpartial (i : Fin d) : Continuous
      (fun z => GKEK.spacetimeMomentumPartial ψ i z) :=
    (localChainWeightedForceIBPSpacetimePartialContDiff ψ hψ.1 i).continuous
  have hvpartial (i : Fin d) : Continuous
      (fun z => GKEK.spacetimeMomentumPartial v i z) :=
    localChainWeightedForceIBPPartialContinuous v hv hJets i
  let W : ℝ × Phase d → ℝ := fun y => ψ y * deriv β (v y) *
    GKEK.gibbsDensity U ε y.2
  have hWpartial_eq (i : Fin d) (z : ℝ × Phase d) :
      GKEK.spacetimeMomentumPartial W i z =
        (deriv β (v z) * GKEK.gibbsDensity U ε z.2) *
            GKEK.spacetimeMomentumPartial ψ i z +
          (ψ z * GKEK.gibbsDensity U ε z.2 * deriv (deriv β) (v z)) *
            GKEK.spacetimeMomentumPartial v i z +
          (ψ z * deriv β (v z)) *
            GKEK.spacetimeMomentumPartial
              (fun y => GKEK.gibbsDensity U ε y.2) i z := by
    exact localChainWeightedForceIBPTestPartial U ε β hβ ψ hψ.1 v hv z i
  have hWpartial (i : Fin d) : ContinuousOn
      (fun z => GKEK.spacetimeMomentumPartial W i z) K := by
    have hterm₁ : ContinuousOn (fun z : ℝ × Phase d =>
        (deriv β (v z) * GKEK.gibbsDensity U ε z.2) *
          GKEK.spacetimeMomentumPartial ψ i z) K := by
      exact ((hβderiv.continuous.comp hvcont).continuousOn.mul hρK).mul
        (hψpartial i).continuousOn
    have hterm₂ : ContinuousOn (fun z : ℝ × Phase d =>
        (ψ z * GKEK.gibbsDensity U ε z.2 * deriv (deriv β) (v z)) *
          GKEK.spacetimeMomentumPartial v i z) K := by
      exact ((hψ.1.continuous.continuousOn.mul hρK).mul
        (hβsecond.comp hvcont).continuousOn).mul (hvpartial i).continuousOn
    have hterm₃ : ContinuousOn (fun z : ℝ × Phase d =>
        (ψ z * deriv β (v z)) *
          GKEK.spacetimeMomentumPartial
            (fun y => GKEK.gibbsDensity U ε y.2) i z) K := by
      exact ((hψ.1.continuous.mul (hβderiv.continuous.comp hvcont)).continuousOn).mul
        (hρpartial i)
    have hrhs := hterm₁.add hterm₂ |>.add hterm₃
    apply hrhs.congr
    intro z hz
    exact hWpartial_eq i z
  have hWgrad : ContinuousOn (fun z => GKEK.gradP W z) K := by
    have hcoord (i : Fin d) : ContinuousOn (fun z => GKEK.gradP W z i) K := by
      have heq (z : ℝ × Phase d) :
          GKEK.gradP W z i = GKEK.spacetimeMomentumPartial W i z :=
        (localChainWeightedForceIBPGradCoord W i z).symm
      apply (hWpartial i).congr
      intro z hz
      exact heq z
    have hcoords : ContinuousOn
        (fun z : ℝ × Phase d => fun i : Fin d => GKEK.gradP W z i) K :=
      continuousOn_pi.mpr hcoord
    have htoLp : ContinuousOn
        (fun z => WithLp.toLp 2 (fun i : Fin d => GKEK.gradP W z i)) K :=
      (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp_continuousOn hcoords
    have hEq : (fun z => GKEK.gradP W z) =
        fun z => WithLp.toLp 2 (fun i : Fin d => GKEK.gradP W z i) := by
      funext z
      apply WithLp.ofLp_injective
      rfl
    rw [hEq]
    exact htoLp
  have hCoeff : ContinuousOn (fun z => a z * b z) K := haρCont
  letI localChainMollifiedWeightedForceIbpFiniteLebesgue :
      IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  have hFmem : MemLp F 2 (volume.restrict K) := by
    simpa [F] using hF
  have hDivmem : MemLp (fun z => momentumDivergence F z) 2
      (volume.restrict K) := by
    simpa [F] using hDiv
  have hCoeffMem : MemLp (fun z => a z * b z) ⊤ (volume.restrict K) := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hCoeff
    apply MemLp.of_bound (hCoeff.aestronglyMeasurable hK.measurableSet) C
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact hC z hz
  letI localChainMollifiedWeightedForceIbpHolderTriple :
      ENNReal.HolderTriple ⊤ 2 2 := by
    exact (ENNReal.HolderTriple.instInfty 2).symm
  have hGradMem : MemLp (fun z => GKEK.gradP W z) ⊤ (volume.restrict K) := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hWgrad
    apply MemLp.of_bound (hWgrad.aestronglyMeasurable hK.measurableSet) C
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact hC z hz
  have hLmem : MemLp L 2 (volume.restrict K) := by
    exact MemLp.mul (hpqr := localChainMollifiedWeightedForceIbpHolderTriple)
      hCoeffMem hDivmem
  have hRmem : MemLp R 2 (volume.restrict K) := by
    dsimp [R]
    apply MemLp.of_bilin (inner ℝ) 1 hFmem hGradMem continuous_inner
    filter_upwards with z
    simpa using nnNorm_inner_le_nnNorm (F z) (GKEK.gradP W z)
  have hLOn : Integrable L (volume.restrict K) := hLmem.integrable (by norm_num)
  have hROn : Integrable R (volume.restrict K) := hRmem.integrable (by norm_num)
  have hLsupport : Function.support L ⊆ K := by
    intro z hz
    have hzψ : ψ z ≠ 0 := by
      intro hzero
      apply hz
      simp [L, a, hzero]
    exact hψK (subset_tsupport ψ (Function.mem_support.mpr hzψ))
  have hRsupport : Function.support R ⊆ K := by
    intro z hz
    by_contra hnotK
    have hnotψ : z ∉ tsupport ψ := fun hzψ => hnotK (hψK hzψ)
    have hψzero : ψ z = 0 := by
      by_contra hne
      exact hnotψ (subset_tsupport ψ (Function.mem_support.mpr hne))
    have hzPhase : Phase.mk z.2.q z.2.p = z.2 := by
      change WithLp.toLp 2 (WithLp.ofLp z.2) = z.2
      exact WithLp.toLp_ofLp 2 z.2
    have hpartialψ (i : Fin d) : GKEK.spacetimeMomentumPartial ψ i z = 0 := by
      let g : Pos d → ℝ := fun p => ψ (z.1, Phase.mk z.2.q p)
      let e : Pos d := EuclideanSpace.single i 1
      have hphase : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk z.2.q p) := by
        change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
        exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
      have hmap : Continuous (fun p : Pos d => (z.1, Phase.mk z.2.q p)) :=
        continuous_const.prodMk hphase.continuous
      have hpre : tsupport g ⊆
          (fun p : Pos d => (z.1, Phase.mk z.2.q p)) ⁻¹' tsupport ψ := by
        change tsupport (ψ ∘ fun p : Pos d => (z.1, Phase.mk z.2.q p)) ⊆ _
        exact tsupport_comp_subset_preimage ψ hmap
      have hnotg : z.2.p ∉ tsupport g := by
        intro hp
        have hmem := hpre hp
        apply hnotψ
        simpa [hzPhase] using hmem
      have hderivNot : z.2.p ∉ tsupport (fun p => fderiv ℝ g p e) := by
        intro hp
        exact hnotg ((tsupport_fderiv_apply_subset ℝ e) hp)
      have hzero : fderiv ℝ g z.2.p e = 0 := by
        by_contra hne
        exact hderivNot (subset_tsupport _ (Function.mem_support.mpr hne))
      simpa [GKEK.spacetimeMomentumPartial, g, e] using hzero
    have hpartialW (i : Fin d) : GKEK.spacetimeMomentumPartial W i z = 0 := by
      rw [hWpartial_eq i z]
      simp [hψzero, hpartialψ i]
    have hgradzero : GKEK.gradP W z = 0 := by
      ext i
      rw [← localChainWeightedForceIBPGradCoord W i z]
      exact hpartialW i
    apply hz
    change inner ℝ (F z) (GKEK.gradP W z) = 0
    simp [W, hgradzero]
  have hLglobal : Integrable L volume :=
    (integrableOn_iff_integrable_of_support_subset hLsupport).mp hLOn
  have hRglobal : Integrable R volume :=
    (integrableOn_iff_integrable_of_support_subset hRsupport).mp hROn
  have hLeftDensity :
      (∫ z in K, a z * momentumDivergence F z ∂μG) = ∫ z in K, L z ∂μL := by
    rw [hMeasureK, integral_withDensity_eq_integral_toReal_smul₀ hρmeas hρtop]
    apply integral_congr_ae
    filter_upwards [] with z
    have hρto : (ρ z).toReal = b z := by
      change (ENNReal.ofReal (GKEK.gibbsDensity U ε z.2)).toReal = _
      exact ENNReal.toReal_ofReal <| by
        simpa [GKEK.gibbsDensity] using
          (Real.exp_pos (-GKEK.ham U z.2 / ε)).le
    rw [hρto]
    simp only [smul_eq_mul, L, Pi.mul_apply]
    ring_nf
  have hLeftFull :
      (∫ z in K, a z * momentumDivergence F z ∂μG) = ∫ z, L z ∂volume := by
    rw [hLeftDensity]
    have hLtsupport : tsupport L ⊆ K := by
      calc
        tsupport L = closure (Function.support L) := rfl
        _ ⊆ closure K := closure_mono hLsupport
        _ = K := hK.isClosed.closure_eq
    exact localChainWeightedForceIBPIntegralOfSupport hK.measurableSet hLglobal hLtsupport
  have hRightFull : (∫ z in K, R z ∂volume) = ∫ z, R z ∂volume :=
    localChainWeightedForceIBPIntegralOfSupport hK.measurableSet hRglobal (by
      calc
        tsupport R = closure (Function.support R) := rfl
        _ ⊆ closure K := closure_mono hRsupport
        _ = K := hK.isClosed.closure_eq)
  let flat : ℝ × (Pos d × Pos d) → ℝ × Phase d := fun z =>
    (z.1, Phase.mk z.2.1 z.2.2)
  let sourceμ : Measure (ℝ × (Pos d × Pos d)) := volume.prod (volume.prod volume)
  let e : (ℝ × Phase d) ≃L[ℝ] ℝ × (Pos d × Pos d) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d))
  have hPres : MeasurePreserving flat sourceμ volume := by
    rw [Measure.volume_eq_prod]
    change MeasurePreserving (Prod.map id (WithLp.toLp 2))
      (volume.prod (volume.prod volume)) (volume.prod volume)
    have hId : MeasurePreserving (id : ℝ → ℝ) volume volume := by
      constructor
      · exact measurable_id
      · simp
    exact hId.prod (WithLp.volume_preserving_toLp (Pos d) (Pos d))
  have hEmb : MeasurableEmbedding flat := by
    convert e.symm.toHomeomorph.measurableEmbedding using 1
    funext z
    simp [flat, e, Phase.mk, WithLp.prodContinuousLinearEquiv_symm_apply]
  let Lflat : ℝ × (Pos d × Pos d) → ℝ := fun z => L (flat z)
  let Rflat : ℝ × (Pos d × Pos d) → ℝ := fun z => R (flat z)
  have hLflat : Integrable Lflat sourceμ :=
    (hPres.integrable_comp_emb hEmb).mpr hLglobal
  have hRflat : Integrable Rflat sourceμ :=
    (hPres.integrable_comp_emb hEmb).mpr hRglobal
  have hLmap : (∫ z, Lflat z ∂sourceμ) = ∫ z, L z ∂volume :=
    hPres.integral_comp hEmb L
  have hRmap : (∫ z, Rflat z ∂sourceμ) = ∫ z, R z ∂volume :=
    hPres.integral_comp hEmb R
  have hLsections : ∀ᵐ t ∂volume,
      Integrable (fun w : Pos d × Pos d => Lflat (t,w)) (volume.prod volume) :=
    hLflat.prod_right_ae
  have hRsections : ∀ᵐ t ∂volume,
      Integrable (fun w : Pos d × Pos d => Rflat (t,w)) (volume.prod volume) :=
    hRflat.prod_right_ae
  have hTimeLI : ∀ᵐ t ∂volume, t ∈ I →
      LocallyIntegrableOn (fun x : Phase d => u (t,x)) D volume := by
    exact (ae_restrict_iff' hI.measurableSet).mp
      (aeLocallyIntegrableOnTimeSlice I D hI hD u hu)
  have hFiberIBP (t : ℝ) (htI : t ∈ I)
      (hu_t : LocallyIntegrableOn (fun x : Phase d => u (t,x)) D volume)
      (q : Pos d) :
      ∫ p : Pos d, Lflat (t,(q,p)) ∂volume =
        -(∫ p : Pos d, Rflat (t,(q,p)) ∂volume) := by
    let wt : Phase d → ℝ := fun x => u (t,x)
    let Fslice : ℝ × Phase d → Pos d := fun z =>
      forceCommutator U φ δ (fun y => wt y.2) 0 z.2
    let Vq : Set (Pos d) := {p | Phase.mk q p ∈ phaseδInterior D δ.1}
    let ψslice : Pos d → ℝ := fun p => ψ (t,Phase.mk q p)
    let af : Pos d → ℝ := fun p =>
      ψslice p * deriv β (v (t,Phase.mk q p)) *
        GKEK.gibbsDensity U ε (Phase.mk q p)
    have hphaseCD : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk q p) := by
      change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (q,p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
    have hmapCD : ContDiff ℝ ∞ (fun p : Pos d => (t,Phase.mk q p)) :=
      contDiff_const.prodMk hphaseCD
    have hVopen : IsOpen Vq :=
      (localChainWeightedForceIBPInteriorOpen D hD δ).preimage hphaseCD.continuous
    have hRegular := localChainForceMomentumOnInterior U D hD hUloc φ hφ δ wt hu_t
    have hforceEq (x : Phase d) : F (t,x) = Fslice (0,x) := by
      simp [F, Fslice, wt, forceCommutator, spacetimePhaseMollify]
    have hFfiber : ContDiffOn ℝ 1 (fun p : Pos d => F (t,Phase.mk q p)) Vq := by
      have h := (hRegular.1 q).of_le
        (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by norm_num)
      have heq : (fun p : Pos d => F (t,Phase.mk q p)) =
          fun p => Fslice (0,Phase.mk q p) := by
        funext p
        exact hforceEq (Phase.mk q p)
      rw [heq]
      exact h
    have hψpre : tsupport ψslice ⊆
        (fun p : Pos d => (t,Phase.mk q p)) ⁻¹' tsupport ψ := by
      change tsupport (ψ ∘ fun p : Pos d => (t,Phase.mk q p)) ⊆ _
      exact tsupport_comp_subset_preimage ψ hmapCD.continuous
    have hψsliceSupport : tsupport ψslice ⊆ Phase.p '' P := by
      intro p hp
      have hpK : (t,Phase.mk q p) ∈ K := hψK (hψpre hp)
      exact ⟨Phase.mk q p, ⟨(t,Phase.mk q p), hpK, rfl⟩, by
        simp [Phase.p, Phase.mk]⟩
    have hpcont : Continuous (Phase.p : Phase d → Pos d) := by
      exact continuous_snd.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d))
    have hPpcompact : IsCompact (Phase.p '' P) := hPcompact.image hpcont
    have hAfsupp : Function.support af ⊆ Function.support ψslice := by
      dsimp [af]
      exact (Function.support_mul_subset_left _ _).trans
        (Function.support_mul_subset_left _ _)
    have hAftsupp : tsupport af ⊆ tsupport ψslice := by
      calc
        tsupport af = closure (Function.support af) := rfl
        _ ⊆ closure (Function.support ψslice) := closure_mono hAfsupp
        _ = tsupport ψslice := rfl
    have hAfsuppCompact : tsupport af ⊆ Phase.p '' P := hAftsupp.trans hψsliceSupport
    have hAfc : HasCompactSupport af :=
      hPpcompact.of_isClosed_subset (isClosed_tsupport af) hAfsuppCompact
    have hAfV : tsupport af ⊆ Vq := by
      intro p hp
      have hpK : (t,Phase.mk q p) ∈ K := hψK (hψpre (hAftsupp hp))
      exact (hKI hpK).2
    have hψsliceCD : ContDiff ℝ ∞ ψslice := hψ.1.comp hmapCD
    have hphaseC1 : ContDiff ℝ 1 (fun p : Pos d => Phase.mk q p) :=
      hphaseCD.of_le (by norm_num)
    have hvphase : ContDiff ℝ 1 (fun p : Pos d => v (t,Phase.mk q p)) :=
      (hv t).comp hphaseC1
    have hβphase : ContDiff ℝ 1 (fun p : Pos d => deriv β (v (t,Phase.mk q p))) :=
      hβderiv.comp hvphase
    have hρphase : ContDiff ℝ 1
        (fun p : Pos d => GKEK.gibbsDensity U ε (Phase.mk q p)) :=
      (localChainWeightedForceIBPDensityContDiff U ε q).of_le (by norm_num)
    have hAf : ContDiff ℝ 1 af := by
      dsimp [af]
      exact ((hψsliceCD.of_le (by norm_num)).mul hβphase).mul hρphase
    have hIBP := localChainMomentumFiberIBP Vq hVopen
      (fun p : Pos d => F (t,Phase.mk q p)) hFfiber af hAf hAfc hAfV
    have hdiv (p : Pos d) : momentumDivergence F (t,Phase.mk q p) =
        ∑ i : Fin d, fderiv ℝ (fun p' : Pos d => F (t,Phase.mk q p') i) p
          (EuclideanSpace.single i 1) := by
      rfl
    have hleftPoint (p : Pos d) : Lflat (t,(q,p)) = af p *
        (∑ i : Fin d, fderiv ℝ (fun p' : Pos d => F (t,Phase.mk q p') i) p
          (EuclideanSpace.single i 1)) := by
      simp only [Lflat, flat, L, Pi.mul_apply, a, b, af, ψslice]
      rw [hdiv]
    have hrightPoint (p : Pos d) : Rflat (t,(q,p)) =
        inner ℝ (F (t,Phase.mk q p)) (gradient af p) := by
      rfl
    calc
      ∫ p : Pos d, Lflat (t,(q,p)) ∂volume =
          ∫ p : Pos d, af p *
            (∑ i : Fin d, fderiv ℝ (fun p' : Pos d => F (t,Phase.mk q p') i) p
              (EuclideanSpace.single i 1)) ∂volume := by
            apply integral_congr_ae
            filter_upwards [] with p
            exact hleftPoint p
      _ = -(∫ p : Pos d, inner ℝ (F (t,Phase.mk q p)) (gradient af p) ∂volume) := hIBP
      _ = -(∫ p : Pos d, Rflat (t,(q,p)) ∂volume) := by
            congr 1
  have hIter : (∫ z, Lflat z ∂sourceμ) = -(∫ z, Rflat z ∂sourceμ) := by
    rw [integral_prod Lflat hLflat, integral_prod Rflat hRflat, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [hLsections, hRsections, hTimeLI] with t hLt hRt hTime
    by_cases htI : t ∈ I
    · have hu_t := hTime htI
      have hqEq : (∫ q : Pos d, ∫ p : Pos d, Lflat (t,(q,p)) ∂volume ∂volume) =
          -(∫ q : Pos d, ∫ p : Pos d, Rflat (t,(q,p)) ∂volume ∂volume) := by
        calc
          (∫ q : Pos d, ∫ p : Pos d, Lflat (t,(q,p)) ∂volume ∂volume) =
              ∫ q : Pos d, -(∫ p : Pos d, Rflat (t,(q,p)) ∂volume) ∂volume := by
                apply integral_congr_ae
                filter_upwards [] with q
                exact hFiberIBP t htI hu_t q
          _ = -(∫ q : Pos d, ∫ p : Pos d, Rflat (t,(q,p)) ∂volume ∂volume) := by
                rw [integral_neg]
      calc
        ∫ w : Pos d × Pos d, Lflat (t,w) ∂(volume.prod volume) =
            ∫ q : Pos d, ∫ p : Pos d, Lflat (t,(q,p)) ∂volume ∂volume :=
              integral_prod (fun w : Pos d × Pos d => Lflat (t,w)) hLt
        _ = -(∫ q : Pos d, ∫ p : Pos d, Rflat (t,(q,p)) ∂volume ∂volume) := hqEq
        _ = -(∫ w : Pos d × Pos d, Rflat (t,w) ∂(volume.prod volume)) := by
              congr 1
              exact (integral_prod (fun w : Pos d × Pos d => Rflat (t,w)) hRt).symm
    · have hLzero (w : Pos d × Pos d) : Lflat (t,w) = 0 := by
        by_contra hne
        have hnotK : flat (t,w) ∉ K := by
          intro hKz
          exact htI ((hKI hKz).1)
        exact hnotK (hLsupport (Function.mem_support.mpr hne))
      have hRzero (w : Pos d × Pos d) : Rflat (t,w) = 0 := by
        by_contra hne
        have hnotK : flat (t,w) ∉ K := by
          intro hKz
          exact htI ((hKI hKz).1)
        exact hnotK (hRsupport (Function.mem_support.mpr hne))
      simp [hLzero, hRzero]
  change (∫ z in K, a z * momentumDivergence F z ∂μG) =
    -(∫ z in K, R z ∂volume)
  rw [hLeftFull, hRightFull, ← hLmap, ← hRmap]
  exact hIter

end GKEK.Internal.Cauchy

end
