/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.Defs

/-!
# Fixed coefficient decomposition for the kinetic Cauchy--Schwarz remainder
-/

@[expose] public section

open Set
open scoped ContDiff

namespace GKEK.Internal.Diffusive

private theorem kineticCsRemainderFixedCoordinates {d : ℕ}
    (z n : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (hCoord : ∀ x, (WithLp.ofLp (P.symm (x - z))).1 = inner ℝ n (x - z))
    (x : GKEK.Phase d) :
    P.symm (x - z) = WithLp.toLp 2
      (innerSL ℝ n (x - z), (WithLp.ofLp (P.symm (x - z))).2) := by
  have hfirst :
      (WithLp.ofLp (P.symm (x - z))).1 = innerSL ℝ n (x - z) := by
    calc
      (WithLp.ofLp (P.symm (x - z))).1 = inner ℝ n (x - z) := hCoord x
      _ = innerSL ℝ n (x - z) := by simp [innerSL_apply_apply]
  calc
    P.symm (x - z) = WithLp.toLp 2 (WithLp.ofLp (P.symm (x - z))) :=
      (WithLp.toLp_ofLp 2 _).symm
    _ = WithLp.toLp 2
        (innerSL ℝ n (x - z), (WithLp.ofLp (P.symm (x - z))).2) := by
      congr 1
      exact Prod.ext hfirst rfl

private theorem kineticCsRemainderFixedBridgeIff {d : ℕ}
    (z n : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hCoord : ∀ x, (WithLp.ofLp (P.symm (x - z))).1 = inner ℝ n (x - z))
    (x : GKEK.Phase d) :
    x ∈ (fun c => z + P c) '' ((WithLp.toLp 2) '' (I ×ˢ Y)) ↔
      innerSL ℝ n (x - z) ∈ I ∧ (WithLp.ofLp (P.symm (x - z))).2 ∈ Y := by
  constructor
  · rintro ⟨c, ⟨v, hv, hvc⟩, hxc⟩
    rcases v with ⟨s, y⟩
    rcases hv with ⟨hs, hy⟩
    have hcoord : P.symm (x - z) = WithLp.toLp 2 (s, y) := by
      rw [← hxc, hvc]
      simp
    have hfirst : innerSL ℝ n (x - z) = s := by
      calc
        innerSL ℝ n (x - z) = inner ℝ n (x - z) := by
          simp [innerSL_apply_apply]
        _ = (WithLp.ofLp (P.symm (x - z))).1 := (hCoord x).symm
        _ = s := by simp [hcoord]
    have hsecond : (WithLp.ofLp (P.symm (x - z))).2 = y := by
      simp [hcoord]
    exact ⟨hfirst ▸ hs, hsecond ▸ hy⟩
  · rintro ⟨hs, hy⟩
    let c := P.symm (x - z)
    refine ⟨c, ?_, ?_⟩
    · refine ⟨(innerSL ℝ n (x - z), (WithLp.ofLp c).2), ?_, ?_⟩
      · exact ⟨hs, hy⟩
      · exact (kineticCsRemainderFixedCoordinates z n P hCoord x).symm
    · dsimp [c]
      simp

set_option linter.style.haveILetI false in
private theorem kineticCsRemainderGradientAddFixed {d : ℕ}
    (f g : GKEK.Phase d → ℝ) {x : GKEK.Phase d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y + g y) x = gradient f x + gradient g x := by
  letI kineticCsRemainderGradientAddFixedPhaseContinuousSMul :
      ContinuousSMul ℝ (GKEK.Phase d) := IsBoundedSMul.continuousSMul
  apply (InnerProductSpace.toDual ℝ (GKEK.Phase d)).injective
  rw [toDual_gradient]
  change fderiv ℝ (f + g) x = _
  rw [fderiv_add hf hg, map_add, ← toDual_gradient, ← toDual_gradient]

set_option linter.style.haveILetI false in
private theorem kineticCsRemainderGradientMulFixed {d : ℕ}
    (f g : GKEK.Phase d → ℝ) {x : GKEK.Phase d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y * g y) x =
      f x • gradient g x + g x • gradient f x := by
  letI kineticCsRemainderGradientMulFixedPhaseContinuousSMul :
      ContinuousSMul ℝ (GKEK.Phase d) := IsBoundedSMul.continuousSMul
  apply (InnerProductSpace.toDual ℝ (GKEK.Phase d)).injective
  rw [toDual_gradient]
  change fderiv ℝ (f * g) x = _
  rw [fderiv_mul hf hg, map_add, map_smul, map_smul,
    ← toDual_gradient, ← toDual_gradient]

set_option linter.style.haveILetI false in
private theorem kineticCsRemainderGradientProfileFixed {d : ℕ}
    (n z : GKEK.Phase d) (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (x : GKEK.Phase d) :
    gradient (fun y => f (innerSL ℝ n (y - z))) x =
      deriv f (innerSL ℝ n (x - z)) • n := by
  letI kineticCsRemainderGradientProfileFixedPhaseContinuousSMul :
      ContinuousSMul ℝ (GKEK.Phase d) := IsBoundedSMul.continuousSMul
  let L : GKEK.Phase d →L[ℝ] ℝ := innerSL ℝ n
  let s : GKEK.Phase d → ℝ := fun y => L (y - z)
  have hs (y : GKEK.Phase d) : HasFDerivAt s L y := by
    dsimp [s]
    exact (hasFDerivAt_comp_sub (f := fun v : GKEK.Phase d => L v) (f' := L) z).2
      (ContinuousLinearMap.hasFDerivAt (f := L) (x := y - z))
  have hf' : HasDerivAt f (deriv f (s x)) (s x) :=
    (hf.contDiffAt.differentiableAt (by norm_num)).hasDerivAt
  have hcomp : HasFDerivAt (fun y : GKEK.Phase d => f (s y))
      ((deriv f (s x)) • L) x := by
    convert hf'.hasFDerivAt.comp x (hs x) using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro y
      simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul]
      ring
  rw [gradient, hcomp.fderiv]
  apply (InnerProductSpace.toDual ℝ (GKEK.Phase d)).injective
  have hdual : (InnerProductSpace.toDual ℝ (GKEK.Phase d)) n = innerSL ℝ n := by
    ext y
    simp [innerSL_apply_apply]
  simp only [LinearIsometryEquiv.apply_symm_apply, map_smul, L, s, hdual]

private theorem kineticCsRemainderGradientC1Fixed {d : ℕ}
    (f : GKEK.Phase d → ℝ) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (gradient f) := by
  have hfd : ContDiff ℝ 1 (fderiv ℝ f) :=
    (contDiff_succ_iff_fderiv (n := 1)).mp hf |>.2.2
  have hgrad : gradient f = fun x =>
      (InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm (fderiv ℝ f x) := by
    funext x
    apply (InnerProductSpace.toDual ℝ (GKEK.Phase d)).injective
    rw [toDual_gradient]
    simp
  rw [hgrad]
  exact (InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm.contDiff.comp hfd

/-- A step in the proof of equation (cp:eq:kinetic-cs-remainder-support): the gradient correction
has one decomposition with coefficients independent of the longitudinal profile. -/
theorem kinetic_cs_remainder_fixed_coefficients {d : ℕ}
    (z n : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (chi : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (phi : ℝ → ℝ)
    (zeta : GKEK.Phase d → ℝ)
    (hCoord : ∀ x, (WithLp.ofLp (P.symm (x - z))).1 = inner ℝ n (x - z))
    (hchi : ContDiff ℝ 2 chi) (hchiSupport : Function.support chi ⊆ Y)
    (hphi : ContDiff ℝ 2 phi) (hZeta : ContDiff ℝ 2 zeta)
    (hZbridge : ∀ s ∈ I, ∀ y ∈ Y,
      zeta (z + P (WithLp.toLp 2 (s, y))) = phi s) :
    ∃ Afix Bfix : GKEK.Phase d → GKEK.Phase d,
      ContDiff ℝ 1 Afix ∧ ContDiff ℝ 1 Bfix ∧
      ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → Set.EqOn f phi Iᶜ →
        Function.support (deriv f) ⊆ I →
        (fun x => gradient (GKEK.Internal.Diffusive.kineticCsLifting
            z P I Y chi f phi zeta) x -
          GKEK.Internal.Diffusive.kineticCsField z P I Y chi f n x) =
          fun x => Afix x + f (innerSL ℝ n (x - z)) • Bfix x := by
  let s : GKEK.Phase d → ℝ := fun x => innerSL ℝ n (x - z)
  let y : GKEK.Phase d → EuclideanSpace ℝ (Fin (2 * d - 1)) :=
    fun x => (WithLp.ofLp (P.symm (x - z))).2
  let chiHat : GKEK.Phase d → ℝ := chi ∘ y
  let phiHat : GKEK.Phase d → ℝ := phi ∘ s
  let fHat : (ℝ → ℝ) → GKEK.Phase d → ℝ := fun f x => f (s x)
  let base : GKEK.Phase d → ℝ := fun x => zeta x - chiHat x * phiHat x
  have hsmooth : ContDiff ℝ ∞ s := by
    dsimp [s]
    exact (innerSL ℝ n).contDiff.comp (contDiff_id.sub contDiff_const)
  have hySmooth : ContDiff ℝ ∞ y := by
    let T : GKEK.Phase d →L[ℝ] EuclideanSpace ℝ (Fin (2 * d - 1)) :=
      (WithLp.sndL 2 ℝ ℝ (EuclideanSpace ℝ (Fin (2 * d - 1)))).comp
        P.symm.toContinuousLinearMap
    have hT : ContDiff ℝ ∞ (fun x : GKEK.Phase d => T (x - z)) := by
      exact T.contDiff.comp (contDiff_id.sub contDiff_const)
    change ContDiff ℝ ∞ (fun x : GKEK.Phase d => T (x - z))
    exact hT
  have hchiHat : ContDiff ℝ 2 chiHat := by
    exact hchi.comp (hySmooth.of_le (by norm_num))
  have hphiHat : ContDiff ℝ 2 phiHat := by
    exact hphi.comp (hsmooth.of_le (by norm_num))
  have hbase : ContDiff ℝ 2 base := by
    exact hZeta.sub (hchiHat.mul hphiHat)
  have hchiHatC1 : ContDiff ℝ 1 chiHat := hchiHat.of_le (by norm_num)
  have hAfixC1 : ContDiff ℝ 1 (gradient base) :=
    kineticCsRemainderGradientC1Fixed base hbase
  have hBfixC1 : ContDiff ℝ 1 (gradient chiHat) :=
    kineticCsRemainderGradientC1Fixed chiHat hchiHat
  refine ⟨gradient base, gradient chiHat, hAfixC1, hBfixC1, ?_⟩
  intro f hf hfOutside hfDerSupport
  let fhat : GKEK.Phase d → ℝ := fHat f
  let profile : GKEK.Phase d → ℝ := fun x => chiHat x * fhat x
  have hcoord (x : GKEK.Phase d) : P.symm (x - z) =
      WithLp.toLp 2 (s x, y x) := by
    simpa [s, y] using kineticCsRemainderFixedCoordinates z n P hCoord x
  have hfirst (x : GKEK.Phase d) :
      (WithLp.ofLp (P.symm (x - z))).1 = s x := by
    calc
      (WithLp.ofLp (P.symm (x - z))).1 = inner ℝ n (x - z) := hCoord x
      _ = innerSL ℝ n (x - z) := by simp [innerSL_apply_apply]
  have hsecond (x : GKEK.Phase d) :
      (WithLp.ofLp (P.symm (x - z))).2 = y x := rfl
  have hfirstFst (x : GKEK.Phase d) : WithLp.fst (P.symm (x - z)) = s x := hfirst x
  have hsecondSnd (x : GKEK.Phase d) : WithLp.snd (P.symm (x - z)) = y x := hsecond x
  have hchiHatValue (x : GKEK.Phase d) : chiHat x = chi (y x) := rfl
  have hpoint (x : GKEK.Phase d) : z + P (WithLp.toLp 2 (s x, y x)) = x := by
    rw [← hcoord x]
    simp
  have hbridge := kineticCsRemainderFixedBridgeIff z n P I Y hCoord
  have hlift (x : GKEK.Phase d) :
      GKEK.Internal.Diffusive.kineticCsLifting z P I Y chi f phi zeta x =
        base x + profile x := by
    by_cases hx : x ∈ (fun c => z + P c) '' ((WithLp.toLp 2) '' (I ×ˢ Y))
    · have hxy := (hbridge x).mp hx
      have hzeta : zeta x = phi (s x) := by
        have h := hZbridge (s x) hxy.1 (y x) hxy.2
        rw [hpoint x] at h
        exact h
      have hinside :
          GKEK.Internal.Diffusive.kineticCsLifting z P I Y chi f phi zeta x =
            phi (s x) + chi (y x) * (f (s x) - phi (s x)) := by
        simp only [GKEK.Internal.Diffusive.kineticCsLifting, hx]
        dsimp
        rw [hfirstFst x, hsecondSnd x]
      rw [hinside]
      dsimp [base, profile, fhat, fHat, chiHat, phiHat]
      rw [hzeta]
      ring
    · have hxy := (hbridge x).not.mp hx
      by_cases hs : s x ∈ I
      · have hy : y x ∉ Y := by
          intro hy
          exact hx ((hbridge x).mpr ⟨hs, hy⟩)
        have hchiZero : chi (y x) = 0 := by
          by_contra hne
          exact hy (hchiSupport (Function.mem_support.mpr hne))
        calc
          GKEK.Internal.Diffusive.kineticCsLifting z P I Y chi f phi zeta x = zeta x := by
            simp [GKEK.Internal.Diffusive.kineticCsLifting, hx]
          _ = base x + profile x := by
            dsimp [base, profile, fhat, fHat, chiHat, phiHat]
            rw [hchiZero]
            ring
      · have hsCompl : s x ∈ Iᶜ := by
          change s x ∉ I
          exact hs
        have hfEq : f (s x) = phi (s x) := hfOutside hsCompl
        calc
          GKEK.Internal.Diffusive.kineticCsLifting z P I Y chi f phi zeta x = zeta x := by
            simp [GKEK.Internal.Diffusive.kineticCsLifting, hx]
          _ = base x + profile x := by
            dsimp [base, profile, fhat, fHat, chiHat, phiHat]
            rw [hfEq]
            ring
  have hfield (x : GKEK.Phase d) :
      GKEK.Internal.Diffusive.kineticCsField z P I Y chi f n x =
        (chiHat x * deriv f (s x)) • n := by
    by_cases hx : x ∈ (fun c => z + P c) '' ((WithLp.toLp 2) '' (I ×ˢ Y))
    · have hxy := (hbridge x).mp hx
      have hfieldInside :
          GKEK.Internal.Diffusive.kineticCsField z P I Y chi f n x =
            (chi (y x) * deriv f (s x)) • n := by
        simp only [GKEK.Internal.Diffusive.kineticCsField, hx]
        dsimp
        rw [hfirstFst x, hsecondSnd x]
      rw [hfieldInside, hchiHatValue]
    · have hxy := (hbridge x).not.mp hx
      by_cases hs : s x ∈ I
      · have hy : y x ∉ Y := by
          intro hy
          exact hx ((hbridge x).mpr ⟨hs, hy⟩)
        have hchiZero : chi (y x) = 0 := by
          by_contra hne
          exact hy (hchiSupport (Function.mem_support.mpr hne))
        have hfieldZero :
            GKEK.Internal.Diffusive.kineticCsField z P I Y chi f n x = 0 := by
          simp [GKEK.Internal.Diffusive.kineticCsField, hx]
        rw [hfieldZero, hchiHatValue, hchiZero]
        simp
      · have hderivZero : deriv f (s x) = 0 := by
          by_contra hne
          exact hs (hfDerSupport (Function.mem_support.mpr hne))
        have hfieldZero :
            GKEK.Internal.Diffusive.kineticCsField z P I Y chi f n x = 0 := by
          simp [GKEK.Internal.Diffusive.kineticCsField, hx]
        rw [hfieldZero, hchiHatValue, hderivZero]
        simp
  have hprofileDiff (x : GKEK.Phase d) : DifferentiableAt ℝ profile x := by
    exact ((hchiHatC1.differentiable (by norm_num) x).mul
      ((hf.comp (hsmooth.of_le (by norm_num))).differentiable (by norm_num) x))
  have hbaseDiff (x : GKEK.Phase d) : DifferentiableAt ℝ base x :=
    hbase.differentiable (by norm_num) x
  have hsumDiff (x : GKEK.Phase d) : DifferentiableAt ℝ (fun y => base y + profile y) x :=
    (hbaseDiff x).add (hprofileDiff x)
  have hLiftEq :
      GKEK.Internal.Diffusive.kineticCsLifting z P I Y chi f phi zeta =
        fun x => base x + profile x := funext hlift
  funext x
  rw [hLiftEq, hfield x]
  rw [kineticCsRemainderGradientAddFixed base profile (hbaseDiff x) (hprofileDiff x)]
  rw [kineticCsRemainderGradientMulFixed chiHat fhat
    (hchiHatC1.differentiable (by norm_num) x)
    ((hf.comp (hsmooth.of_le (by norm_num))).differentiable (by norm_num) x)]
  rw [kineticCsRemainderGradientProfileFixed n z f hf x]
  dsimp [fhat, fHat]
  simp only [smul_smul]
  simp [s, innerSL_apply_apply]
  module

end GKEK.Internal.Diffusive
