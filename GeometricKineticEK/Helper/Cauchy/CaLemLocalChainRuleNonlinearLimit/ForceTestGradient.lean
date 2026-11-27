/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyLocalSliceConvolution
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport

/-! # Momentum gradient of the nonlinear Gibbs test -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cauchy

private theorem localChainNonlinearLimit_gradPComponent {d : ℕ}
    (f : ℝ × Phase d → ℝ) (z : ℝ × Phase d) (i : Fin d) :
    GKEK.gradP f z i =
      fderiv ℝ (fun p : Pos d => f (z.1, Phase.mk z.2.q p)) z.2.p
        (EuclideanSpace.single i 1) := by
  unfold GKEK.gradP
  change (gradient (fun p : Pos d => f (z.1, Phase.mk z.2.q p)) z.2.p) i = _
  calc
    _ = inner ℝ (gradient (fun p : Pos d => f (z.1, Phase.mk z.2.q p)) z.2.p)
        (EuclideanSpace.single i 1) := by
          rw [EuclideanSpace.inner_single_right]
          simp
    _ = _ := inner_gradient_left

private theorem localChainNonlinearLimit_gibbsDensityPartial {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (_hε : 0 < ε) (q p : Pos d) (i : Fin d) :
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
    have hnormDer : fderiv ℝ (fun x : Pos d => ‖x‖ ^ 2) p e = 2 * inner ℝ p e := by
      rw [fderiv_norm_sq (F := Pos d)]
      simp [innerSL]
    have heq : (fun x : Pos d => ‖x‖ ^ 2 / 2) =
        fun x => ‖x‖ ^ 2 * (2⁻¹ : ℝ) := by
      funext x
      ring
    rw [heq, fderiv_mul_const (hnormDiff p), smul_apply, hnormDer]
    ring
  have hinsideDiff (p : Pos d) :
      DifferentiableAt ℝ (fun p : Pos d => U q + ‖p‖ ^ 2 / 2) p := by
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
  have hfun :
      (fun p' : Pos d => GKEK.gibbsDensity U ε (Phase.mk q p')) = Real.exp ∘ g := by
    funext p'
    change Real.exp (-GKEK.ham U (Phase.mk q p') / ε) = Real.exp (g p')
    apply congrArg Real.exp
    dsimp [g]
    simp only [GKEK.ham, Phase.mk, Phase.q, Phase.p, WithLp.ofLp_toLp]
    ring
  have hcomp := fderiv_comp p Real.differentiable_exp.differentiableAt
    (hgdiff p)
  have hExp (e : Pos d) :
      fderiv ℝ (Real.exp ∘ g) p e = Real.exp (g p) * (-(ε⁻¹) * inner ℝ p e) := by
    rw [hcomp]
    simp only [ContinuousLinearMap.comp_apply, hgd p e, fderiv_eq_smul_deriv]
    simp [Real.deriv_exp, smul_eq_mul]
    ring
  rw [hfun, hExp]
  have he : inner ℝ p (EuclideanSpace.single i 1) = p i := by
    rw [EuclideanSpace.inner_single_right]
    simp
  have hrho : GKEK.gibbsDensity U ε (Phase.mk q p) = Real.exp (g p) := by
    simpa only [Function.comp_apply] using congrFun hfun p
  rw [he, hrho]

private theorem localChainNonlinearLimit_forceTestGradientAt {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (v : ℝ × Phase d → ℝ) (z : ℝ × Phase d)
    (hv : ContDiffAt ℝ ∞ (fun x : Phase d => v (z.1, x)) z.2) :
    GKEK.gradP (fun y => ψ y * deriv β (v y) * GKEK.gibbsDensity U ε y.2) z =
      (ψ z * GKEK.gibbsDensity U ε z.2) •
          (deriv (deriv β) (v z) • GKEK.gradP v z) +
        (deriv β (v z) * GKEK.gibbsDensity U ε z.2) • GKEK.gradP ψ z -
          (ε⁻¹ * ψ z * deriv β (v z) * GKEK.gibbsDensity U ε z.2) • z.2.p := by
  let a : Pos d → ℝ := fun p => ψ (z.1, Phase.mk z.2.q p)
  let b : Pos d → ℝ := fun p => deriv β (v (z.1, Phase.mk z.2.q p))
  let c : Pos d → ℝ := fun p => GKEK.gibbsDensity U ε (Phase.mk z.2.q p)
  have hphase : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk z.2.q p) := by
    change ContDiff ℝ ∞ (fun p : Pos d => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hmap : ContDiff ℝ ∞ (fun p : Pos d => (z.1, Phase.mk z.2.q p)) :=
    contDiff_const.prodMk hphase
  have hψslice : ContDiff ℝ 1 a := by
    exact hψ.comp (hmap.of_le (by norm_num))
  have hzphase : Phase.mk z.2.q z.2.p = z.2 := by
    change WithLp.toLp 2 (WithLp.ofLp z.2) = z.2
    exact WithLp.toLp_ofLp 2 z.2
  have hvAt : ContDiffAt ℝ ∞ (fun x : Phase d => v (z.1, x))
      (Phase.mk z.2.q z.2.p) := by
    simpa [hzphase] using hv
  have hvSliceSmooth : ContDiffAt ℝ ∞
      (fun p : Pos d => v (z.1, Phase.mk z.2.q p)) z.2.p :=
    ContDiffAt.fun_comp (f := fun p : Pos d => Phase.mk z.2.q p)
      (g := fun x : Phase d => v (z.1, x)) z.2.p hvAt
      (hphase.contDiffAt (x := z.2.p))
  have hvSlice : ContDiffAt ℝ 1 (fun p : Pos d => v (z.1, Phase.mk z.2.q p)) z.2.p :=
    hvSliceSmooth.of_le (by norm_num)
  have hβ' : ContDiff ℝ 1 (deriv β) := hβ.deriv'
  have hbAt : ContDiffAt ℝ 1 b z.2.p := by
    have hβAt : ContDiffAt ℝ 1 (deriv β) (v z) := hβ'.contDiffAt (x := v z)
    have hcomp := ContDiffAt.fun_comp
      (f := fun p : Pos d => v (z.1, Phase.mk z.2.q p))
      (g := deriv β) z.2.p hβAt hvSlice
    simpa [b, hzphase] using hcomp
  have hρsmooth : ContDiff ℝ ∞ c := by
    have hnorm : ContDiff ℝ ∞ (fun p : Pos d => ‖p‖ ^ 2) := by
      have heq : (fun p : Pos d => ‖p‖ ^ 2) = fun p => inner ℝ p p := by
        funext p
        exact (real_inner_self_eq_norm_sq p).symm
      rw [heq]
      exact contDiff_inner.comp (contDiff_id.prodMk contDiff_id)
    change ContDiff ℝ ∞
      (fun p : Pos d => Real.exp (-(U z.2.q + ‖p‖ ^ 2 / 2) / ε))
    exact Real.contDiff_exp.comp ((contDiff_const.add (hnorm.div_const 2)).neg.div_const ε)
  have ha : DifferentiableAt ℝ a z.2.p :=
    (hψslice.differentiable (by norm_num)) z.2.p
  have hb : DifferentiableAt ℝ b z.2.p := hbAt.differentiableAt (by norm_num)
  have hc : DifferentiableAt ℝ c z.2.p := hρsmooth.differentiable (by norm_num) z.2.p
  have hvs : DifferentiableAt ℝ
      (fun p : Pos d => v (z.1, Phase.mk z.2.q p)) z.2.p :=
    hvSlice.differentiableAt (by norm_num)
  have hab : DifferentiableAt ℝ (a * b) z.2.p := ha.mul hb
  have hderivAB := fderiv_mul ha hb
  have hderivABC := fderiv_mul hab hc
  have hda (i : Fin d) :
      fderiv ℝ a z.2.p (EuclideanSpace.single i 1) = GKEK.gradP ψ z i := by
    symm
    exact localChainNonlinearLimit_gradPComponent ψ z i
  have hdb (i : Fin d) :
      fderiv ℝ b z.2.p (EuclideanSpace.single i 1) =
        deriv (deriv β) (v z) * GKEK.gradP v z i := by
    change fderiv ℝ (deriv β ∘ (fun p : Pos d => v (z.1, Phase.mk z.2.q p)))
      z.2.p (EuclideanSpace.single i 1) = _
    have hcomp := fderiv_comp z.2.p
      (hβ'.differentiable (by norm_num)).differentiableAt hvs
    rw [hcomp]
    simp only [ContinuousLinearMap.comp_apply]
    rw [fderiv_eq_smul_deriv]
    simp only [smul_eq_mul]
    rw [hzphase, localChainNonlinearLimit_gradPComponent]
    ring
  have hdc (i : Fin d) :
      fderiv ℝ c z.2.p (EuclideanSpace.single i 1) =
        GKEK.gibbsDensity U ε z.2 * (-(ε⁻¹) * z.2.p i) := by
    exact localChainNonlinearLimit_gibbsDensityPartial U ε hε z.2.q z.2.p i
  have hdir (i : Fin d) :
      fderiv ℝ (fun p : Pos d => a p * b p * c p) z.2.p
        (EuclideanSpace.single i 1) =
        (a z.2.p * b z.2.p) * fderiv ℝ c z.2.p (EuclideanSpace.single i 1) +
          c z.2.p * (a z.2.p * fderiv ℝ b z.2.p (EuclideanSpace.single i 1) +
            b z.2.p * fderiv ℝ a z.2.p (EuclideanSpace.single i 1)) := by
    change (fderiv ℝ ((a * b) * c) z.2.p) (EuclideanSpace.single i 1) = _
    rw [hderivABC, hderivAB]
    simp only [add_apply, smul_apply, smul_eq_mul, Pi.mul_apply]
  have hρval : c z.2.p = GKEK.gibbsDensity U ε z.2 := by
    simp [c, hzphase]
  have haval : a z.2.p = ψ z := by simp [a, hzphase]
  have hbval : b z.2.p = deriv β (v z) := by simp [b, hzphase]
  ext i
  rw [localChainNonlinearLimit_gradPComponent]
  change fderiv ℝ (fun p : Pos d => a p * b p * c p) z.2.p
      (EuclideanSpace.single i 1) = _
  rw [hdir i, hdc i, hdb i, hda i, hρval, haval, hbval]
  simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The nonlinear limit step in the proof of Lemma (ca:lem:local-chain-rule): the Gibbs-weighted
mollified chain test has the displayed momentum gradient almost everywhere on the compact test
neighborhood. -/
theorem localChainNonlinearLimit_forceTestGradient {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K)
    (u : ℝ × Phase d → ℝ)
    (hu : LocallyMemLpOn (volume.prod volume) D u)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ})
    (hguard : ∀ z ∈ K,
      Metric.closedBall z.2 δ.1 ⊆ {x : Phase d | (z.1, x) ∈ D}) :
    let v : ℝ × Phase d → ℝ := fun z => spacetimePhaseMollify φ δ u z.1 z.2
    let ρ : ℝ × Phase d → ℝ := fun z => GKEK.gibbsDensity U ε z.2
    ∀ᵐ z ∂(volume.restrict K),
      GKEK.gradP (fun y => ψ y * deriv β (v y) * ρ y) z =
        (ψ z * ρ z) • (deriv (deriv β) (v z) • GKEK.gradP v z) +
          (deriv β (v z) * ρ z) • GKEK.gradP ψ z -
            (ε⁻¹ * ψ z * deriv β (v z) * ρ z) • z.2.p := by
  dsimp only
  let v : ℝ × Phase d → ℝ := fun z => spacetimePhaseMollify φ δ u z.1 z.2
  let ρ : ℝ × Phase d → ℝ := fun z => GKEK.gibbsDensity U ε z.2
  let c : ℝ × Phase d → ℝ :=
    fun z => ∫ y, phaseMollifier φ δ (z.2 - y) • u (z.1, y) ∂volume
  have hmollifier := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hconv := forceEnergyLocalSliceConvolution D hD K hK δ.1 hguard u hu
    (phaseMollifier φ δ) hmollifier.1.1 hmollifier.2.1
  have hcEq (z : ℝ × Phase d) : c z = v z := by
    dsimp [c, v, spacetimePhaseMollify, phaseMollify]
    rw [integral_congr_ae]
    filter_upwards with y
    simp [mul_comm]
  have hsmoothV : ∀ᵐ t ∂volume, ∀ x : Phase d, (t, x) ∈ K →
      ContDiffAt ℝ ∞ (fun y : Phase d => v (t, y)) x := by
    filter_upwards [hconv.2.2] with t ht
    intro x hx
    have heq : (fun y : Phase d => v (t, y)) =ᶠ[𝓝 x]
        (fun y => c (t, y)) :=
      Filter.Eventually.of_forall fun y => (hcEq (t, y)).symm
    exact (ht x hx).congr_of_eventuallyEq heq
  have hsmoothProd : ∀ᵐ z ∂((volume : Measure ℝ).prod (volume : Measure (Phase d))),
      ∀ x : Phase d, (z.1, x) ∈ K →
        ContDiffAt ℝ ∞ (fun y : Phase d => v (z.1, y)) x := by
    have hfst : MeasureTheory.QuasiMeasurePreserving Prod.fst
        ((volume : Measure ℝ).prod (volume : Measure (Phase d)))
        (volume : Measure ℝ) := MeasureTheory.Measure.quasiMeasurePreserving_fst
    exact hfst.ae hsmoothV
  have hsmoothK : ∀ᵐ z ∂((volume.prod volume).restrict K),
      ∀ x : Phase d, (z.1, x) ∈ K →
        ContDiffAt ℝ ∞ (fun y : Phase d => v (z.1, y)) x := by
    exact hsmoothProd.filter_mono (ae_mono Measure.restrict_le_self)
  filter_upwards [hsmoothK, ae_restrict_mem hK.measurableSet] with z hz hKz
  exact localChainNonlinearLimit_forceTestGradientAt U ε hε β hβ ψ hψ v z
    (hz z.2 hKz)

end GKEK.Internal.Cauchy
