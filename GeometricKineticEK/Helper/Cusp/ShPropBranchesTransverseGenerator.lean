/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.ShEqBarrierOp

/-!
# Transverse energy drift cancellation

The transverse generator step in the proof of Proposition (sh:prop:branches). -/

@[expose] public noncomputable section

open MeasureTheory Set Topology
open GKEK
open InnerProductSpace
open scoped ContDiff Laplacian

namespace GKEK.Internal.Cusp

private theorem cuspMixedRemainder_locallyLipschitz {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) (U : Pos d → ℝ)
    (Hstar : ℝ) (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (hgconv : ConvexOn ℝ Set.univ g) (hU : LocallyLipschitz U) :
    LocallyLipschitz (fun z : ℝ × EuclideanSpace ℝ (Fin (d - 1)) =>
      cuspMixedRemainder Ψ U Hstar g G z.1 z.2) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let coord : ℝ × E → Pos d := fun z => Ψ.symm (WithLp.toLp 2 z)
  have hcoord : LocallyLipschitz coord := by
    dsimp [coord]
    exact (AffineIsometryEquiv.lipschitzWith Ψ.symm).comp
      (WithLp.prod_lipschitzWith_toLp 2 ℝ E) |>.locallyLipschitz
  have hzeroMap : LipschitzWith 1 (fun z : ℝ × E => ((0 : ℝ), z.2)) := by
    have hfst : LipschitzWith 0 (fun _ : ℝ × E => (0 : ℝ)) := LipschitzWith.const _
    simpa using hfst.prodMk LipschitzWith.prod_snd
  have hu₁ : LocallyLipschitz (fun z : ℝ × E => U (coord z)) := hU.comp hcoord
  have hu₀ : LocallyLipschitz (fun z : ℝ × E => U (coord (0, z.2))) :=
    hU.comp (hcoord.comp hzeroMap.locallyLipschitz)
  have hg : LocallyLipschitz (fun z : ℝ × E => g z.1) :=
    hgconv.locallyLipschitz.comp LipschitzWith.prod_fst.locallyLipschitz
  have hconst : LocallyLipschitz (fun _ : ℝ × E => g 0) := LocallyLipschitz.const _
  have hrepr :
      (fun z : ℝ × E => cuspMixedRemainder Ψ U Hstar g G z.1 z.2) =
        (fun z => U (coord z) - U (coord (0, z.2)) + (g z.1 - g 0)) := by
    funext z
    simp [coord, cuspMixedRemainder, cuspRemainder]
    ring
  rw [hrepr]
  exact (hu₁.sub hu₀).add (hg.sub hconst)

private theorem cuspPlanePotential_locallyLipschitz {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) (U : Pos d → ℝ)
    (Hstar : ℝ) (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (hgconv : ConvexOn ℝ Set.univ g) (hGconv : ConvexOn ℝ Set.univ G)
    (hU : LocallyLipschitz U) :
    LocallyLipschitz (fun y : EuclideanSpace ℝ (Fin (d - 1)) =>
      (cuspPlaneData Ψ U Hstar g G).potential y) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  have hcoord : LocallyLipschitz (fun y : E => ((0 : ℝ), y)) := by
    have hfst : LipschitzWith 0 (fun _ : E => (0 : ℝ)) := LipschitzWith.const _
    have hlip : LipschitzWith 1 (fun y : E => ((0 : ℝ), y)) := by
      simpa using hfst.prodMk LipschitzWith.id
    exact hlip.locallyLipschitz
  have hrem : LocallyLipschitz (fun z : ℝ × E =>
      cuspRemainder Ψ U Hstar g G z.1 z.2) := by
    let coord : ℝ × E → Pos d := fun z => Ψ.symm (WithLp.toLp 2 z)
    have hcoord' : LocallyLipschitz coord := by
      dsimp [coord]
      exact (AffineIsometryEquiv.lipschitzWith Ψ.symm).comp
        (WithLp.prod_lipschitzWith_toLp 2 ℝ E) |>.locallyLipschitz
    have hu₁ : LocallyLipschitz (fun z : ℝ × E => U (coord z)) := hU.comp hcoord'
    have hg : LocallyLipschitz (fun z : ℝ × E => g z.1) :=
      hgconv.locallyLipschitz.comp
        LipschitzWith.prod_fst.locallyLipschitz
    have hG : LocallyLipschitz (fun z : ℝ × E => G z.2) :=
      hGconv.locallyLipschitz.comp
        LipschitzWith.prod_snd.locallyLipschitz
    have hconst : LocallyLipschitz (fun _ : ℝ × E => Hstar) := LocallyLipschitz.const _
    change LocallyLipschitz (fun z : ℝ × E =>
      U (coord z) - (Hstar - g z.1 + G z.2))
    exact hu₁.sub ((hconst.sub hg).add hG)
  have hG : LocallyLipschitz G := hGconv.locallyLipschitz
  have hrem0 : LocallyLipschitz (fun y : E => cuspRemainder Ψ U Hstar g G 0 y) :=
    hrem.comp hcoord
  change LocallyLipschitz (fun y : E => G y + cuspRemainder Ψ U Hstar g G 0 y)
  exact hG.add hrem0

private theorem cuspChartPhase_measurePreserving {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) :
    MeasurePreserving
      (fun z : (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ×
        (ℝ × EuclideanSpace ℝ (Fin (d - 1))) =>
          cuspChartPhase Ψ z.1.1 z.1.2 z.2.1 z.2.2)
      (volume : Measure ((ℝ × EuclideanSpace ℝ (Fin (d - 1))) ×
        (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) (volume : Measure (Phase d)) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let A := ℝ × E
  let toChart : A → Chart (d - 1) := WithLp.toLp 2
  have hto : MeasurePreserving toChart (volume : Measure A) (volume : Measure (Chart (d - 1))) :=
    WithLp.volume_preserving_toLp ℝ E
  have hchart : MeasurePreserving
      (fun z : A × A => (toChart z.1, toChart z.2))
      (volume : Measure (A × A)) (volume : Measure (Chart (d - 1) × Chart (d - 1))) := by
    have h := hto.prod hto
    rw [MeasureTheory.Measure.volume_eq_prod A A,
      MeasureTheory.Measure.volume_eq_prod (Chart (d - 1)) (Chart (d - 1))]
    exact h
  have hq : MeasurePreserving (Ψ.symm : Chart (d - 1) → Pos d)
      (volume : Measure (Chart (d - 1))) (volume : Measure (Pos d)) := by
    have hlin : MeasurePreserving (Ψ.symm.linearIsometryEquiv : Chart (d - 1) → Pos d)
        volume volume := LinearIsometryEquiv.measurePreserving _
    have hshift : MeasurePreserving (fun q : Pos d => q + Ψ.symm 0) volume volume :=
      measurePreserving_add_right volume (Ψ.symm 0)
    have h := hshift.comp hlin
    convert h using 1
    funext c
    have hc := Ψ.symm.map_vadd (0 : Chart (d - 1)) c
    simpa using hc
  have hp : MeasurePreserving
      (Ψ.linearIsometryEquiv.symm : Chart (d - 1) → Pos d) volume volume :=
    LinearIsometryEquiv.measurePreserving _
  have hcoords : MeasurePreserving
      (fun z : Chart (d - 1) × Chart (d - 1) => (Ψ.symm z.1,
        Ψ.linearIsometryEquiv.symm z.2))
      (volume : Measure (Chart (d - 1) × Chart (d - 1)))
      (volume : Measure (Pos d × Pos d)) := by
    rw [MeasureTheory.Measure.volume_eq_prod (Chart (d - 1)) (Chart (d - 1)),
      MeasureTheory.Measure.volume_eq_prod (Pos d) (Pos d)]
    exact hq.prod hp
  have hphase : MeasurePreserving (WithLp.toLp 2 : Pos d × Pos d → Phase d)
      (volume : Measure (Pos d × Pos d)) (volume : Measure (Phase d)) :=
    WithLp.volume_preserving_toLp (Pos d) (Pos d)
  have h := hphase.comp (hcoords.comp hchart)
  convert h using 1
  funext z
  rfl

private theorem cuspNormSqDifferentiableAt {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin N) => ‖w‖ ^ 2) x :=
  DifferentiableAt.norm_sq ℝ differentiableAt_id

private theorem cuspGradientHalfNormSq {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    gradient (fun w : EuclideanSpace ℝ (Fin N) => ‖w‖ ^ 2 / 2) v = v := by
  apply (toDual ℝ (EuclideanSpace ℝ (Fin N))).injective
  rw [toDual_gradient]
  have hfun : (fun w : EuclideanSpace ℝ (Fin N) => ‖w‖ ^ 2 / 2) =
      fun w => ‖w‖ ^ 2 * (2 : ℝ)⁻¹ := by funext w; ring
  rw [hfun, fderiv_mul_const (cuspNormSqDifferentiableAt v) (2 : ℝ)⁻¹]
  rw [fderiv_norm_sq_apply]
  change (2⁻¹ : ℝ) • ((2 : ℕ) • innerSL ℝ v) =
    toDual ℝ (EuclideanSpace ℝ (Fin N)) v
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num
  rfl

private theorem cuspHalfNormSqScalarHessian {N : ℕ} (v e : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin N) =>
      fderiv ℝ (fun w' => ‖w'‖ ^ 2 / 2) w e) v e = inner ℝ e e := by
  have hfun : (fun w : EuclideanSpace ℝ (Fin N) => ‖w‖ ^ 2 / 2) =
      fun w => ‖w‖ ^ 2 * (2 : ℝ)⁻¹ := by funext w; ring
  have hfd : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin N) => ‖w‖ ^ 2 / 2) = innerSL ℝ := by
    funext x
    rw [hfun, fderiv_mul_const (cuspNormSqDifferentiableAt x) (2 : ℝ)⁻¹]
    rw [fderiv_norm_sq_apply]
    change (2⁻¹ : ℝ) • ((2 : ℕ) • innerSL ℝ x) = innerSL ℝ x
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  have hscalar : (fun y : EuclideanSpace ℝ (Fin N) => innerSL ℝ y e) = innerSL ℝ e := by
    funext y
    simp [innerSL_apply_apply, real_inner_comm]
  calc
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin N) =>
        fderiv ℝ (fun w' => ‖w'‖ ^ 2 / 2) w e) v e =
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin N) => innerSL ℝ y e) v e := by rw [hfd]
    _ = inner ℝ e e := by rw [hscalar, ContinuousLinearMap.fderiv]; rfl

private theorem cuspTransverseGeneratorEnergy {N : ℕ} (γ ε : ℝ)
    (W : EuclideanSpace ℝ (Fin N) → ℝ)
    (R : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (s E : ℝ) (y v : EuclideanSpace ℝ (Fin N)) :
    cuspTransverseGenerator γ ε W R
      (fun _ _ y' v' => W y' + ‖v'‖ ^ 2 / 2) s E y v =
      -inner ℝ v (gradient (fun y' => R s y') y) - γ * ‖v‖ ^ 2 +
        γ * ε * (N : ℝ) := by
  have hW : gradient (fun y' : EuclideanSpace ℝ (Fin N) => W y' + ‖v‖ ^ 2 / 2) y =
      gradient W y := by simp [gradient]
  have hv : gradient (fun v' : EuclideanSpace ℝ (Fin N) => W y + ‖v'‖ ^ 2 / 2) v = v := by
    simpa [gradient] using cuspGradientHalfNormSq v
  have hterm (i : Fin N) :
      fderiv ℝ (fun v' => fderiv ℝ
        (fun v'' : EuclideanSpace ℝ (Fin N) => W y + ‖v''‖ ^ 2 / 2) v'
        (EuclideanSpace.single i (1 : ℝ))) v (EuclideanSpace.single i (1 : ℝ)) =
          inner ℝ (EuclideanSpace.single i (1 : ℝ))
            (EuclideanSpace.single i (1 : ℝ)) := by
    simp only [fderiv_const_add]
    exact cuspHalfNormSqScalarHessian v (EuclideanSpace.single i (1 : ℝ))
  have htrace : (∑ i : Fin N,
      fderiv ℝ (fun v' => fderiv ℝ
        (fun v'' : EuclideanSpace ℝ (Fin N) => W y + ‖v''‖ ^ 2 / 2) v'
        (EuclideanSpace.single i (1 : ℝ))) v (EuclideanSpace.single i (1 : ℝ))) = (N : ℝ) := by
    calc
      _ = ∑ i : Fin N, inner ℝ (EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ)) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hterm i
      _ = (N : ℝ) := by simp
  unfold cuspTransverseGenerator
  rw [hW, hv, htrace]
  simp only [inner_add_left, inner_smul_left, real_inner_comm]
  simp
  ring

private theorem cuspGradient_continuous_of_contDiff {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [FiniteDimensional ℝ F] (f : F → ℝ) (hf : ContDiff ℝ 2 f) :
    Continuous (fun x => gradient f x) := by
  have hfd : Continuous (fun x => fderiv ℝ f x) := hf.continuous_fderiv (by norm_num)
  change Continuous (fun x => (toDual ℝ F).symm (fderiv ℝ f x))
  exact (toDual ℝ F).symm.continuous.comp hfd

private theorem cuspLaplacian_continuous_of_contDiff {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (hf : ContDiff ℝ 2 f) :
    Continuous (fun x => Δ f x) := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hiter : Continuous (fun x => iteratedFDeriv ℝ 2 f x) :=
    hf.continuous_iteratedFDeriv (by norm_num)
  have hsum : Continuous (fun x : EuclideanSpace ℝ (Fin N) =>
      ∑ i : Fin N, iteratedFDeriv ℝ 2 f x ![b i, b i]) := by
    fun_prop
  have heq : (fun x : EuclideanSpace ℝ (Fin N) => Δ f x) =
      fun x => ∑ i : Fin N, iteratedFDeriv ℝ 2 f x ![b i, b i] := by
    funext x
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  rw [heq]
  exact hsum

private theorem cuspEnergyGenerator_continuous {d : ℕ}
    (U : Pos d → ℝ) (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (W : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (γ ε s : ℝ)
    (y : EuclideanSpace ℝ (Fin (d - 1))) :
    Continuous (fun u : ℝ × EuclideanSpace ℝ (Fin (d - 1)) =>
      GKEK.generator U γ ε
        (fun x : ℝ × Phase d =>
          W (WithLp.ofLp (Ψ x.2.q)).2 +
            ‖(WithLp.ofLp (Ψ.linearIsometryEquiv x.2.p)).2‖ ^ 2 / 2)
        (0, cuspChartPhase Ψ s y u.1 u.2)) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let L := Ψ.linearIsometryEquiv
  let q₀ : Pos d := Ψ.symm (WithLp.toLp 2 (s, y))
  let p₀ : ℝ × E → Pos d := fun u => L.symm (WithLp.toLp 2 u)
  let ψ : ℝ × Phase d → ℝ := fun x =>
    W (WithLp.ofLp (Ψ x.2.q)).2 + ‖(WithLp.ofLp (L x.2.p)).2‖ ^ 2 / 2
  let Q : Pos d → ℝ := fun q => W (WithLp.ofLp (Ψ q)).2
  let P : Pos d → ℝ := fun p => W y + ‖(WithLp.ofLp (L p)).2‖ ^ 2 / 2
  let K : Pos d → ℝ := fun p => ‖(WithLp.ofLp (L p)).2‖ ^ 2 / 2
  have hqcoord : Ψ q₀ = WithLp.toLp 2 (s, y) := by
    simp [q₀]
  have hP : ContDiff ℝ 2 P := by
    have hL : ContDiff ℝ ∞ (L : Pos d → Chart (d - 1)) := L.contDiff
    have hdecode : ContDiff ℝ ∞
        (WithLp.ofLp : Chart (d - 1) → ℝ × E) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).contDiff
    have hproj : ContDiff ℝ 2 (fun p : Pos d => (WithLp.ofLp (L p)).2) := by
      have hsnd : ContDiff ℝ ∞ (fun z : ℝ × E => z.2) := contDiff_snd
      exact (hsnd.comp (hdecode.comp hL)).of_le (by norm_num)
    have hsq : ContDiff ℝ 2 (fun p : Pos d => ‖(WithLp.ofLp (L p)).2‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp hproj
    dsimp [P]
    exact contDiff_const.add (hsq.div_const 2)
  have hPgrad : Continuous (fun p : Pos d => gradient P p) :=
    cuspGradient_continuous_of_contDiff P hP
  have hPlap : Continuous (fun p : Pos d => Δ P p) := by
    let b := stdOrthonormalBasis ℝ (Pos d)
    have hiter : Continuous (fun p : Pos d => iteratedFDeriv ℝ 2 P p) :=
      hP.continuous_iteratedFDeriv (by norm_num)
    have hsum : Continuous (fun p : Pos d =>
        ∑ i : Fin (Module.finrank ℝ (Pos d)), iteratedFDeriv ℝ 2 P p ![b i, b i]) := by
      fun_prop
    have heq : (fun p : Pos d => Δ P p) =
        fun p => ∑ i : Fin (Module.finrank ℝ (Pos d)), iteratedFDeriv ℝ 2 P p ![b i, b i] := by
      funext p
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis P]
    rw [heq]
    exact hsum
  have hpcont : Continuous p₀ := by fun_prop
  have hqgrad : ∀ u : ℝ × E,
      GKEK.gradQ ψ (0, cuspChartPhase Ψ s y u.1 u.2) = gradient Q q₀ := by
    intro u
    have hslice : (fun q : Pos d => ψ (0,
        Phase.mk q (p₀ u))) = fun q => Q q + K (p₀ u) := by
      funext q
      simp only [ψ, Q, K, Phase.mk, Phase.q, Phase.p]
    change gradient (fun q : Pos d => ψ (0, Phase.mk q (p₀ u))) q₀ = _
    rw [hslice]
    simp [gradient, fderiv_add_const]
  have hPgradPoint : ∀ u : ℝ × E,
      GKEK.gradP ψ (0, cuspChartPhase Ψ s y u.1 u.2) = gradient P (p₀ u) := by
    intro u
    change gradient (fun p : Pos d => ψ (0, Phase.mk q₀ p)) (p₀ u) = _
    have hslice : (fun p : Pos d => ψ (0, Phase.mk q₀ p)) = P := by
      funext p
      simp only [ψ, P, Phase.mk, Phase.q, Phase.p]
      rw [hqcoord]
    rw [hslice]
  have hPlapPoint : ∀ u : ℝ × E,
      GKEK.lapP ψ (0, cuspChartPhase Ψ s y u.1 u.2) = Δ P (p₀ u) := by
    intro u
    change Δ (fun p : Pos d => ψ (0, Phase.mk q₀ p)) (p₀ u) = _
    have hslice : (fun p : Pos d => ψ (0, Phase.mk q₀ p)) = P := by
      funext p
      simp only [ψ, P, Phase.mk, Phase.q, Phase.p]
      rw [hqcoord]
    rw [hslice]
  have heq : (fun u : ℝ × E => GKEK.generator U γ ε ψ
      (0, cuspChartPhase Ψ s y u.1 u.2)) =
      fun u => inner ℝ (p₀ u) (gradient Q q₀) -
        inner ℝ (gradient U q₀ + γ • p₀ u) (gradient P (p₀ u)) +
        γ * ε * Δ P (p₀ u) := by
    funext u
    rw [GKEK.generator, hqgrad u, hPgradPoint u, hPlapPoint u]
    simp [cuspChartPhase, p₀, q₀, Phase.mk, Phase.q, Phase.p, L]
  rw [heq]
  fun_prop

/-- Proves the drift and estimate in the transverse generator step in the proof of Proposition
(sh:prop:branches), sourced. -/
theorem cuspTransverseEnergyDrift {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (hstand : GKEK.Standing U qa qb)
    (force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y))
    (γ : ℝ) (hγ : 0 < γ) :
    ∃ Cγ, 0 < Cγ ∧ ∀ ε, 0 < ε →
      ∀ᵐ z ∂(volume.restrict
        (Ioo 0 force.positive.controls.a₁ ×ˢ geo.transverseDomain)),
        ∀ p₁, 0 < p₁ → ∀ v : EuclideanSpace ℝ (Fin (d - 1)),
          GKEK.generator U γ ε
            (fun x : ℝ × Phase d =>
              (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
                (WithLp.ofLp (geo.chart x.2.q)).2
                (WithLp.ofLp (geo.chart.linearIsometryEquiv x.2.p)).2)
            (0, cuspChartPhase geo.chart z.1 z.2 p₁ v) =
              -inner ℝ v (gradient (fun y => cuspMixedRemainder geo.chart U geo.height
                geo.unstable geo.transverse z.1 y) z.2) - γ * ‖v‖ ^ 2 +
                γ * ε * ((d : ℝ) - 1) ∧
          GKEK.generator U γ ε
            (fun x : ℝ × Phase d =>
              (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
                (WithLp.ofLp (geo.chart x.2.q)).2
                (WithLp.ofLp (geo.chart.linearIsometryEquiv x.2.p)).2)
            (0, cuspChartPhase geo.chart z.1 z.2 p₁ v) ≤
              Cγ * (force.positive.controls.J z.1 ^ 2 + ε) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let W := (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential
  let R := fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y
  let φ : ℝ → ℝ → E → E → ℝ := fun _ _ y v => W y + ‖v‖ ^ 2 / 2
  let Ω : Set (ℝ × E) := Ioo (-geo.radius) geo.radius ×ˢ geo.transverseDomain
  have hWloc : LocallyLipschitz W :=
    cuspPlanePotential_locallyLipschitz geo.chart U geo.height geo.unstable geo.transverse
      geo.unstable_convex geo.transverse_convex hstand.lip
  have hRloc : LocallyLipschitz (fun z : ℝ × E => R z.1 z.2) := by
    simpa [R] using cuspMixedRemainder_locallyLipschitz geo.chart U geo.height
      geo.unstable geo.transverse geo.unstable_convex hstand.lip
  have hfloc : LocallyLipschitz geo.unstable := geo.unstable_convex.locallyLipschitz
  have hΩ : IsOpen Ω := isOpen_Ioo.prod geo.transverseDomain_open
  have hsplit : ∀ z ∈ Ω,
      U (geo.chart.symm (WithLp.toLp 2 z)) =
        geo.height - geo.unstable z.1 + W z.2 + R z.1 z.2 := by
    intro z hz
    simp [W, R, cuspPlaneData, cuspMixedRemainder, cuspRemainder]
    ring
  have hφloc : LocallyLipschitz (fun z : (ℝ × E) × (ℝ × E) =>
      φ z.1.1 z.2.1 z.1.2 z.2.2) := by
    have hy : LipschitzWith 1 (fun z : (ℝ × E) × (ℝ × E) => z.1.2) := by
      change LipschitzWith 1 (Prod.snd ∘ Prod.fst)
      simpa using LipschitzWith.prod_snd.comp LipschitzWith.prod_fst
    have hv : LipschitzWith 1 (fun z : (ℝ × E) × (ℝ × E) => z.2.2) := by
      change LipschitzWith 1 (Prod.snd ∘ Prod.snd)
      simpa using LipschitzWith.prod_snd.comp LipschitzWith.prod_snd
    have hWp : LocallyLipschitz (fun z : (ℝ × E) × (ℝ × E) => W z.1.2) :=
      hWloc.comp hy.locallyLipschitz
    have hNp : LocallyLipschitz (fun z : (ℝ × E) × (ℝ × E) => ‖z.2.2‖ ^ 2 / 2) := by
      have hc : ContDiff ℝ 1
          (fun z : (ℝ × E) × (ℝ × E) => ‖z.2.2‖ ^ 2 / 2) := by
        have hproj : ContDiff ℝ 1
            (fun z : (ℝ × E) × (ℝ × E) => z.2.2) := by fun_prop
        have hsq : ContDiff ℝ 1
            (fun z : (ℝ × E) × (ℝ × E) => ‖z.2.2‖ ^ 2) :=
          (contDiff_norm_sq ℝ).comp hproj
        exact hsq.div_const 2
      exact hc.locallyLipschitz
    exact hWp.add hNp
  have hφC2 : ∀ s y, ContDiff ℝ 2
      (fun ev : ℝ × E => φ s ev.1 y ev.2) := by
    intro s y
    dsimp [φ]
    have hproj : ContDiff ℝ 2 (fun ev : ℝ × E => ev.2) := by fun_prop
    have hsq : ContDiff ℝ 2 (fun ev : ℝ × E => ‖ev.2‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp hproj
    exact contDiff_const.add (hsq.div_const 2)
  let A := ℝ × E
  let B : Set A := Ioo 0 force.positive.controls.a₁ ×ˢ geo.transverseDomain
  let F : Set A := Ioi 0 ×ˢ Set.univ
  let ψ : ℝ × Phase d → ℝ := fun x =>
    (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
      (WithLp.ofLp (geo.chart x.2.q)).2
      (WithLp.ofLp (geo.chart.linearIsometryEquiv x.2.p)).2
  have hBmeas : MeasurableSet B :=
    isOpen_Ioo.measurableSet.prod geo.transverseDomain_open.measurableSet
  have hFopen : IsOpen F := isOpen_Ioi.prod isOpen_univ
  have hFmeas : MeasurableSet F := hFopen.measurableSet
  have hd_nat : d = (d - 1) + 1 := by simpa using hd
  have hd_pos : 1 ≤ d := by omega
  have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd_pos]
    simp
  let Cγ : ℝ := 1 / (4 * γ) + γ * (d : ℝ) + 1
  have hCγ : 0 < Cγ := by dsimp [Cγ]; positivity
  refine ⟨Cγ, hCγ, ?_⟩
  intro ε hε
  let left : A → A → ℝ := fun z u =>
    GKEK.generator U γ ε ψ (0, cuspChartPhase geo.chart z.1 z.2 u.1 u.2)
  let right : A → A → ℝ := fun z u =>
    -inner ℝ u.2 (gradient (fun y => R z.1 y) z.2) - γ * ‖u.2‖ ^ 2 +
      γ * ε * ((d : ℝ) - 1)
  have hbarrier := cuspBarrierOperatorIdentity U hstand.lip geo.chart geo.height
    geo.unstable W R Ω hΩ hfloc hWloc hRloc hsplit γ ε hγ hε φ hφloc hφC2
  have hbarrierGlobal : ∀ᵐ x ∂(volume : Measure (Phase d)),
      let q := WithLp.ofLp (geo.chart x.q)
      let p := WithLp.ofLp (geo.chart.linearIsometryEquiv x.p)
      ((q.1, q.2) ∈ Ω ∧ 0 < p.1) →
        GKEK.generator U γ ε ψ (0, x) / p.1 =
          deriv (fun s => φ s (p.1 ^ 2 / 2 - geo.unstable q.1) q.2 p.2) q.1 +
          (γ * (ε / p.1 - p.1) - deriv (fun s => R s q.2) q.1) *
            deriv (fun e => φ q.1 e q.2 p.2) (p.1 ^ 2 / 2 - geo.unstable q.1) +
          γ * ε * p.1 * deriv (deriv (fun e => φ q.1 e q.2 p.2))
            (p.1 ^ 2 / 2 - geo.unstable q.1) +
          (1 / p.1) * cuspTransverseGenerator γ ε W R φ q.1
            (p.1 ^ 2 / 2 - geo.unstable q.1) q.2 p.2 := by
    simpa [ψ, φ, cuspPlaneData, W] using ae_imp_of_ae_restrict hbarrier
  have hbarrierCoord : ∀ᵐ w : A × A ∂(volume : Measure (A × A)),
      ((w.1.1, w.1.2) ∈ Ω ∧ 0 < w.2.1) →
        left w.1 w.2 / w.2.1 =
          deriv (fun s => φ s (w.2.1 ^ 2 / 2 - geo.unstable w.1.1) w.1.2 w.2.2) w.1.1 +
          (γ * (ε / w.2.1 - w.2.1) - deriv (fun s => R s w.1.2) w.1.1) *
            deriv (fun e => φ w.1.1 e w.1.2 w.2.2)
              (w.2.1 ^ 2 / 2 - geo.unstable w.1.1) +
          γ * ε * w.2.1 * deriv (deriv (fun e => φ w.1.1 e w.1.2 w.2.2))
            (w.2.1 ^ 2 / 2 - geo.unstable w.1.1) +
          (1 / w.2.1) * cuspTransverseGenerator γ ε W R φ w.1.1
            (w.2.1 ^ 2 / 2 - geo.unstable w.1.1) w.1.2 w.2.2 := by
    have hmp := (cuspChartPhase_measurePreserving geo.chart).quasiMeasurePreserving
    have h := hmp.ae hbarrierGlobal
    filter_upwards [h] with w hw
    intro hwmem
    have hmem :
        (let q := WithLp.ofLp (geo.chart (cuspChartPhase geo.chart
          w.1.1 w.1.2 w.2.1 w.2.2).q)
         let p := WithLp.ofLp (geo.chart.linearIsometryEquiv
          (cuspChartPhase geo.chart w.1.1 w.1.2 w.2.1 w.2.2).p)
         (q.1, q.2) ∈ Ω ∧ 0 < p.1) := by
      simpa [cuspChartPhase, Phase.mk, Phase.q, Phase.p, WithLp.ofLp_toLp] using hwmem
    have hw' := hw hmem
    simpa [left, cuspChartPhase, Phase.mk, Phase.q, Phase.p, WithLp.ofLp_toLp] using hw'
  have hbarrierProd : ∀ᵐ z ∂(volume : Measure A),
      ∀ᵐ u ∂(volume : Measure A),
        ((z.1, z.2) ∈ Ω ∧ 0 < u.1) →
          left z u / u.1 =
            deriv (fun s => φ s (u.1 ^ 2 / 2 - geo.unstable z.1) z.2 u.2) z.1 +
            (γ * (ε / u.1 - u.1) - deriv (fun s => R s z.2) z.1) *
              deriv (fun e => φ z.1 e z.2 u.2) (u.1 ^ 2 / 2 - geo.unstable z.1) +
            γ * ε * u.1 * deriv (deriv (fun e => φ z.1 e z.2 u.2))
              (u.1 ^ 2 / 2 - geo.unstable z.1) +
            (1 / u.1) * cuspTransverseGenerator γ ε W R φ z.1
              (u.1 ^ 2 / 2 - geo.unstable z.1) z.2 u.2 := by
    rw [MeasureTheory.Measure.volume_eq_prod A A] at hbarrierCoord
    exact MeasureTheory.Measure.ae_ae_of_ae_prod hbarrierCoord
  have hDrift : ∀ᵐ z ∂(volume.restrict B),
      ∀ᵐ u ∂(volume.restrict F), left z u = right z u := by
    filter_upwards [ae_restrict_mem hBmeas,
      hbarrierProd.filter_mono (ae_restrict_le (s := B))] with z hzB hzFiber
    rcases hzB with ⟨hs, hy⟩
    have hzΩ : (z.1, z.2) ∈ Ω := by
      change z.1 ∈ Ioo (-geo.radius) geo.radius ∧ z.2 ∈ geo.transverseDomain
      exact ⟨⟨lt_trans (neg_lt_zero.mpr geo.radius_pos) hs.1,
        lt_trans hs.2 force.positive.controls.a₁_lt⟩, hy⟩
    have hzFiber' := hzFiber.filter_mono (ae_restrict_le (s := F))
    filter_upwards [hzFiber', ae_restrict_mem hFmeas] with u hu huF
    rcases huF with ⟨huPos, _⟩
    have hbar := hu ⟨hzΩ, huPos⟩
    have hs0 : deriv (fun s => φ s (u.1 ^ 2 / 2 - geo.unstable z.1) z.2 u.2) z.1 = 0 := by
      simp [φ]
    have he0 : deriv (fun e => φ z.1 e z.2 u.2)
        (u.1 ^ 2 / 2 - geo.unstable z.1) = 0 := by
      simp [φ]
    have hee0 : deriv (deriv (fun e => φ z.1 e z.2 u.2))
        (u.1 ^ 2 / 2 - geo.unstable z.1) = 0 := by
      simp [φ]
    rw [hs0, he0, hee0] at hbar
    simp only [zero_add, mul_zero] at hbar
    have hmul : left z u = cuspTransverseGenerator γ ε W R φ z.1
        (u.1 ^ 2 / 2 - geo.unstable z.1) z.2 u.2 := by
      field_simp [ne_of_gt huPos] at hbar
      exact hbar
    calc
      left z u = cuspTransverseGenerator γ ε W R φ z.1
          (u.1 ^ 2 / 2 - geo.unstable z.1) z.2 u.2 := hmul
      _ = right z u := by
        rw [cuspTransverseGeneratorEnergy γ ε W R z.1
          (u.1 ^ 2 / 2 - geo.unstable z.1) z.2 u.2]
        simp [right, R, hd_cast]
        rfl
  have hDriftAll : ∀ᵐ z ∂(volume.restrict B), ∀ u ∈ F, left z u = right z u := by
    filter_upwards [hDrift] with z hz
    have hLcont : Continuous (fun u : A => left z u) := by
      simpa [left, ψ, cuspPlaneData, W] using
        (cuspEnergyGenerator_continuous U geo.chart W γ ε z.1 z.2)
    have hRcont : Continuous (fun u : A => right z u) := by fun_prop
    have hEq : (fun u : A => left z u) =ᵐ[volume.restrict F]
        (fun u => right z u) := by
      filter_upwards [hz] with u hu
      exact hu
    have hEqOn := MeasureTheory.Measure.eqOn_open_of_ae_eq hEq hFopen
      hLcont.continuousOn hRcont.continuousOn
    intro u hu
    exact hEqOn hu
  have hBmem : ∀ᵐ z ∂(volume.restrict B), z ∈ B := ae_restrict_mem hBmeas
  have hForce := force.positive.force_bound
  filter_upwards [hDriftAll, hForce, hBmem] with z hzDrift hzForce hzB
  rcases hzB with ⟨hz₁, hz₂⟩
  have hJnonneg : 0 ≤ force.positive.controls.J z.1 :=
    force.positive.controls.J_nonneg z.1 ⟨hz₁.1.le, hz₁.2⟩
  intro p₁ hp₁ v
  have huF : (p₁, v) ∈ F := ⟨hp₁, Set.mem_univ _⟩
  have hID := hzDrift (p₁, v) huF
  have hgradient := hzForce.2
  have hgradient' :
      ‖gradient (fun y => R z.1 y) z.2‖ ≤ force.positive.controls.J z.1 := by
    simpa [R] using hgradient
  have hinner : -inner ℝ v (gradient (fun y => R z.1 y) z.2) ≤
      ‖v‖ * ‖gradient (fun y => R z.1 y) z.2‖ := by
    calc
      -inner ℝ v (gradient (fun y => R z.1 y) z.2) ≤
          |inner ℝ v (gradient (fun y => R z.1 y) z.2)| := neg_le_abs _
      _ ≤ ‖v‖ * ‖gradient (fun y => R z.1 y) z.2‖ :=
        abs_real_inner_le_norm _ _
  have hyoung : ‖v‖ * ‖gradient (fun y => R z.1 y) z.2‖ - γ * ‖v‖ ^ 2 ≤
      ‖gradient (fun y => R z.1 y) z.2‖ ^ 2 / (4 * γ) := by
    rw [le_div_iff₀ (by positivity : 0 < 4 * γ)]
    nlinarith [sq_nonneg (‖gradient (fun y => R z.1 y) z.2‖ - 2 * γ * ‖v‖)]
  have hgradient_nonneg : 0 ≤ ‖gradient (fun y => R z.1 y) z.2‖ := norm_nonneg _
  have hgradient_sq : ‖gradient (fun y => R z.1 y) z.2‖ ^ 2 ≤
      force.positive.controls.J z.1 ^ 2 :=
    (sq_le_sq₀ hgradient_nonneg hJnonneg).2 hgradient'
  have hquotient :
      ‖gradient (fun y => R z.1 y) z.2‖ ^ 2 / (4 * γ) ≤
        force.positive.controls.J z.1 ^ 2 / (4 * γ) :=
    div_le_div_of_nonneg_right hgradient_sq (by positivity)
  have hboundRight : force.positive.controls.J z.1 ^ 2 / (4 * γ) +
      γ * ε * ((d : ℝ) - 1) ≤
        Cγ * (force.positive.controls.J z.1 ^ 2 + ε) := by
    have hcoefJ : 0 ≤ (γ * (d : ℝ) + 1) * force.positive.controls.J z.1 ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have hcoefE : 0 ≤ (1 / (4 * γ) + γ + 1) * ε :=
      mul_nonneg (by positivity) hε.le
    have hdiff :
        Cγ * (force.positive.controls.J z.1 ^ 2 + ε) -
          (force.positive.controls.J z.1 ^ 2 / (4 * γ) +
            γ * ε * ((d : ℝ) - 1)) =
          (γ * (d : ℝ) + 1) * force.positive.controls.J z.1 ^ 2 +
            (1 / (4 * γ) + γ + 1) * ε := by
      dsimp [Cγ]
      ring
    rw [← sub_nonneg, hdiff]
    exact add_nonneg hcoefJ hcoefE
  have hbound : left z (p₁, v) ≤ Cγ * (force.positive.controls.J z.1 ^ 2 + ε) := by
    calc
      left z (p₁, v) = right z (p₁, v) := hID
      _ ≤ ‖v‖ * ‖gradient (fun y => R z.1 y) z.2‖ - γ * ‖v‖ ^ 2 +
          γ * ε * ((d : ℝ) - 1) := by
        have := hinner
        linarith
      _ ≤ ‖gradient (fun y => R z.1 y) z.2‖ ^ 2 / (4 * γ) +
          γ * ε * ((d : ℝ) - 1) := by
        have := hyoung
        linarith
      _ ≤ force.positive.controls.J z.1 ^ 2 / (4 * γ) +
          γ * ε * ((d : ℝ) - 1) := by linarith
      _ ≤ Cγ * (force.positive.controls.J z.1 ^ 2 + ε) := hboundRight
  have hgradientInner :
      inner ℝ v (gradient (fun y => R z.1 y) z.2) =
        fderiv ℝ (fun y => R z.1 y) z.2 v := by
    rw [inner_gradient_right]
    simp
  have hID' : left z (p₁, v) =
      -fderiv ℝ (fun y => R z.1 y) z.2 v - γ * ‖v‖ ^ 2 +
        γ * ε * ((d : ℝ) - 1) := by
    calc
      left z (p₁, v) = right z (p₁, v) := hID
      _ = -fderiv ℝ (fun y => R z.1 y) z.2 v - γ * ‖v‖ ^ 2 +
          γ * ε * ((d : ℝ) - 1) := by
        change -inner ℝ v (gradient (fun y => R z.1 y) z.2) -
          γ * ‖v‖ ^ 2 + γ * ε * ((d : ℝ) - 1) = _
        rw [hgradientInner]
  simpa [left, ψ, R] using ⟨hID', hbound⟩

end GKEK.Internal.Cusp

end
