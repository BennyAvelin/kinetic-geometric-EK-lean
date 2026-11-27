/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsConvergence
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.Calculus.Rademacher

/-!
# Phase conjugation for weighted tests
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Convolution

namespace GKEK.Internal.Cauchy
private theorem weightedTestsEquivalenceLapPAsMomentumSumAtSlice {d : ℕ}
    (ψ : GKEK.Phase d → ℝ) (x : GKEK.Phase d)
    (hψ : ContDiff ℝ 2 (fun p => ψ (GKEK.Phase.mk x.q p))) :
    GKEK.lapP (fun z => ψ z.2) (0, x) =
      ∑ i : Fin d,
        GKEK.phaseMomentumPartial
          (GKEK.phaseMomentumPartial ψ i) i x := by
  classical
  let f : GKEK.Pos d → ℝ := fun p => ψ (GKEK.Phase.mk x.q p)
  have hf : ContDiff ℝ 2 f := by simpa [f] using hψ
  change Laplacian.laplacian f x.p = _
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply]
  apply Finset.sum_congr rfl
  intro i hi
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x.p := by
    have hf' : ContDiffAt ℝ 1 (fderiv ℝ f) x.p :=
      hf.contDiffAt.fderiv_right (by norm_num)
    exact hf'.differentiableAt (by norm_num)
  have hcoord : fderiv ℝ (fun p => fderiv ℝ f p e) x.p e =
      fderiv ℝ (fderiv ℝ f) x.p e e := by
    have h := fderiv_clm_apply hdf (differentiableAt_const e)
    simpa using congrArg (fun F : GKEK.Pos d →L[ℝ] ℝ => F e) h
  simpa [GKEK.phaseMomentumPartial, f, e, GKEK.Phase.q,
    GKEK.Phase.p, GKEK.Phase.mk] using hcoord.symm

private def weightedTestsEquivalenceMomentumDirection {d : ℕ} (i : Fin d) :
    GKEK.Phase d :=
  GKEK.Phase.mk 0 (EuclideanSpace.single i 1)

private theorem weightedTestsEquivalencePhaseMomentumPartialEqFDeriv {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ 1 φ) (i : Fin d)
    (x : GKEK.Phase d) :
    GKEK.phaseMomentumPartial φ i x =
      fderiv ℝ φ x (weightedTestsEquivalenceMomentumDirection i) := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  let f : GKEK.Pos d → GKEK.Phase d := fun p => GKEK.Phase.mk x.q p
  let L : GKEK.Pos d →ₗ[ℝ] GKEK.Phase d :=
    (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).symm.toLinearMap.comp
      (LinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))
  have hmap (p : GKEK.Pos d) : f p = L p + f 0 := by
    change WithLp.toLp 2 (x.q, p) =
      WithLp.toLp 2 (0, p) + WithLp.toLp 2 (x.q, 0)
    rw [← WithLp.toLp_add]
    congr 1
    ext <;> simp
  let A : GKEK.Pos d →ᵃ[ℝ] GKEK.Phase d := AffineMap.mk' f L 0 (by
    intro p
    simpa [f] using hmap p)
  have hAc : ContDiff ℝ 1 (A : GKEK.Pos d → GKEK.Phase d) :=
    (⟨A, A.continuous_of_finiteDimensional⟩ :
      GKEK.Pos d →ᴬ[ℝ] GKEK.Phase d).contDiff
  let pslice : GKEK.Pos d → ℝ := fun p => φ (GKEK.Phase.mk x.q p)
  have hslice : ContDiff ℝ 1 pslice := by
    simpa [Function.comp_def, A, f, pslice] using hφ.comp hAc
  have hpd : DifferentiableAt ℝ pslice x.p :=
    (hslice.differentiable (by norm_num)).differentiableAt
  have hphase : DifferentiableAt ℝ φ x :=
    (hφ.differentiable (by norm_num)).differentiableAt
  have hcoord : HasDerivAt (fun t : ℝ => pslice (x.p + t • e))
      (fderiv ℝ pslice x.p e) 0 := by
    have hline : HasDerivAt (fun t : ℝ => x.p + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.p
    have hpd0 : HasFDerivAt pslice (fderiv ℝ pslice x.p)
        (x.p + (0 : ℝ) • e) := by simpa using hpd.hasFDerivAt
    simpa [Function.comp_def] using hpd0.comp_hasDerivAt 0 hline
  have hphaseLine : HasDerivAt
      (fun t : ℝ => φ (x + t • weightedTestsEquivalenceMomentumDirection i))
      (fderiv ℝ φ x (weightedTestsEquivalenceMomentumDirection i)) 0 :=
    hphase.hasFDerivAt.hasLineDerivAt (weightedTestsEquivalenceMomentumDirection i)
  have hphaseCoord (t : ℝ) :
      GKEK.Phase.mk x.q (x.p + t • e) =
        x + t • weightedTestsEquivalenceMomentumDirection i := by
    apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
    apply Prod.ext <;>
      simp [weightedTestsEquivalenceMomentumDirection, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hfun : (fun t : ℝ => pslice (x.p + t • e)) =
      (fun t => φ (x + t • weightedTestsEquivalenceMomentumDirection i)) := by
    funext t
    exact congrArg φ (hphaseCoord t)
  have hline : GKEK.phaseMomentumPartial φ i x =
      lineDeriv ℝ φ x (weightedTestsEquivalenceMomentumDirection i) := by
    rw [GKEK.phaseMomentumPartial]
    change fderiv ℝ pslice x.p e =
      lineDeriv ℝ φ x (weightedTestsEquivalenceMomentumDirection i)
    rw [lineDeriv, ← hfun]
    exact hcoord.deriv.symm
  rw [hline]
  exact hphase.lineDeriv_eq_fderiv

private theorem weightedTestsEquivalencePhaseMomentumPartialContDiff {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    ContDiff ℝ ∞ (GKEK.phaseMomentumPartial φ i) := by
  have hF : ContDiff ℝ ∞
      (fun y : GKEK.Phase d × GKEK.Phase d => fderiv ℝ φ y.1 y.2) :=
    hφ.contDiff_fderiv_apply (m := ∞) (by norm_num)
  have hmap : ContDiff ℝ ∞ (fun x : GKEK.Phase d =>
      (x, weightedTestsEquivalenceMomentumDirection i)) := by fun_prop
  have hright : ContDiff ℝ ∞ (fun x : GKEK.Phase d =>
      fderiv ℝ φ x (weightedTestsEquivalenceMomentumDirection i)) := by
    simpa [Function.comp_def] using hF.comp hmap
  have heq : GKEK.phaseMomentumPartial φ i = fun x =>
      fderiv ℝ φ x (weightedTestsEquivalenceMomentumDirection i) := by
    funext x
    exact weightedTestsEquivalencePhaseMomentumPartialEqFDeriv φ
      (hφ.of_le (by norm_num)) i x
  rw [heq]
  exact hright

private theorem weightedTestsEquivalenceLapPWeightedTestFormula {d : ℕ}
    (W : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (sign : GKEK.GibbsTestSign) (φ : GKEK.Phase d → ℝ)
    (hφ : GKEK.IsPhaseTest φ) (x : GKEK.Phase d) :
    GKEK.lapP
      (fun z => GKEK.GibbsWeightedPhaseTest W ε sign φ z.2) (0, x) =
      ∑ i : Fin d,
        Real.exp (sign.exponent * GKEK.ham W x / ε) *
          (GKEK.phaseMomentumPartial
              (GKEK.phaseMomentumPartial φ i) i x +
            2 * (sign.exponent / ε) *
                GKEK.phaseMomentumPartial φ i x * x.p i +
            (sign.exponent / ε) * φ x +
            (sign.exponent / ε) ^ 2 * φ x * (x.p i) ^ 2) := by
  classical
  let c : ℝ := sign.exponent / ε
  have hφC2 : GKEK.IsPhaseC2Test φ :=
    ⟨hφ.1.of_le (by norm_num), hφ.2⟩
  have hphaseSmooth : ∀ i : Fin d,
      ContDiff ℝ ∞ (GKEK.phaseMomentumPartial φ i) :=
    fun i => weightedTestsEquivalencePhaseMomentumPartialContDiff φ hφ.1 i
  have hαData (i : Fin d) :
      ∃ αi : GKEK.Phase d → ℝ,
        GKEK.IsPhaseC2Test αi ∧
        (∀ y, αi y = GKEK.phaseMomentumPartial φ i y +
          φ y * (c * y.p i)) := by
    let αi : GKEK.Phase d → ℝ := fun y =>
      GKEK.phaseMomentumPartial φ i y + φ y * (c * y.p i)
    have hpcoord : ContDiff ℝ ∞ (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.contDiff_ofLp.snd
    have hp : ContDiff ℝ ∞ (fun y : GKEK.Phase d => y.p i) := by
      change ContDiff ℝ ∞ (fun y : GKEK.Phase d => (EuclideanSpace.proj i) y.p)
      exact (EuclideanSpace.proj i).contDiff.comp hpcoord
    have hαi : ContDiff ℝ ∞ αi := by
      dsimp [αi]
      exact (hphaseSmooth i).add (hφ.1.mul (hp.const_smul c))
    have hαiSupport : Function.support αi ⊆ tsupport φ := by
      intro y hy
      by_contra hyS
      have hφzero : φ y = 0 := by
        by_contra hne
        exact hyS (subset_tsupport φ (Function.mem_support.mpr hne))
      have hpartialzero : GKEK.phaseMomentumPartial φ i y = 0 := by
        rw [weightedTestsEquivalencePhaseMomentumPartialEqFDeriv φ
          (hφ.1.of_le (by norm_num)) i y]
        simp [fderiv_of_notMem_tsupport ℝ hyS]
      exact (Function.mem_support.mp hy) (by simp [αi, hφzero, hpartialzero])
    have hcompact : HasCompactSupport αi :=
      HasCompactSupport.of_support_subset_isCompact hφ.2 hαiSupport
    refine ⟨αi, ⟨hαi.of_le (by norm_num), hcompact⟩, ?_⟩
    intro y
    rfl
  have hslice : ContDiff ℝ 2
      (fun p : GKEK.Pos d =>
        GKEK.GibbsWeightedPhaseTest W ε sign φ (GKEK.Phase.mk x.q p)) := by
    have hmk : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) := by
      change ContDiff ℝ ∞
        ((WithLp.prodContinuousLinearEquiv 2 ℝ
          (GKEK.Pos d) (GKEK.Pos d)).symm ∘ fun p => (x.q, p))
      exact ((WithLp.prodContinuousLinearEquiv 2 ℝ
        (GKEK.Pos d) (GKEK.Pos d)).symm.contDiff).comp
          (contDiff_const.prodMk contDiff_id)
    have hφslice : ContDiff ℝ ∞ (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) :=
      hφ.1.comp hmk
    have hinner : ContDiff ℝ ∞ (fun p : GKEK.Pos d => inner ℝ p p) := by
      exact contDiff_inner.comp (contDiff_id.prodMk contDiff_id)
    have hkin : ContDiff ℝ ∞ (fun p : GKEK.Pos d => ‖p‖ ^ 2 / 2) := by
      simpa [real_inner_self_eq_norm_sq] using hinner.div_const (2 : ℝ)
    have hham : ContDiff ℝ ∞
        (fun p : GKEK.Pos d => GKEK.ham W (GKEK.Phase.mk x.q p)) := by
      change ContDiff ℝ ∞ (fun p => W x.q + ‖p‖ ^ 2 / 2)
      exact contDiff_const.add hkin
    have hweight : ContDiff ℝ ∞ (fun p : GKEK.Pos d =>
        Real.exp (sign.exponent *
          GKEK.ham W (GKEK.Phase.mk x.q p) / ε)) := by
      exact Real.contDiff_exp.comp
        ((hham.const_smul sign.exponent).div_const ε)
    have hprod := hφslice.mul hweight
    simpa only [GKEK.GibbsWeightedPhaseTest] using hprod.of_le (by norm_num)
  have hlap := weightedTestsEquivalenceLapPAsMomentumSumAtSlice
    (fun y => GKEK.GibbsWeightedPhaseTest W ε sign φ y) x hslice
  rw [hlap]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨αi, hαi, hαieq⟩ := hαData i
  have hfirstfun : GKEK.phaseMomentumPartial
      (GKEK.GibbsWeightedPhaseTest W ε sign φ) i =
        GKEK.GibbsWeightedPhaseTest W ε sign αi := by
    funext y
    rw [weightedTestsMomentumFormula W ε hε sign φ hφC2 i y]
    simp only [GKEK.GibbsWeightedPhaseTest]
    rw [hαieq y]
  rw [hfirstfun]
  rw [weightedTestsMomentumFormula W ε hε sign αi hαi i x]
  -- The product rule for the momentum coordinate gives the second derivative term.
  have hderiv :
      GKEK.phaseMomentumPartial αi i x =
        GKEK.phaseMomentumPartial
            (GKEK.phaseMomentumPartial φ i) i x +
          c * (GKEK.phaseMomentumPartial φ i x * x.p i + φ x) := by
    let a : GKEK.Phase d → ℝ := GKEK.phaseMomentumPartial φ i
    let b : GKEK.Phase d → ℝ := fun y => c * φ y
    let P : GKEK.Phase d → ℝ := fun y => y.p i
    have ha : DifferentiableAt ℝ a x :=
      (hphaseSmooth i).differentiable (by norm_num) x
    have hφdiff : DifferentiableAt ℝ φ x :=
      (hφ.1.differentiable (by norm_num)).differentiableAt
    have hb : DifferentiableAt ℝ b x := hφdiff.const_mul c
    have hPcont : ContDiff ℝ ∞ P := by
      dsimp [P]
      have hpcoord : ContDiff ℝ ∞ (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
        WithLp.contDiff_ofLp.snd
      change ContDiff ℝ ∞ (fun y : GKEK.Phase d => (EuclideanSpace.proj i) y.p)
      exact (EuclideanSpace.proj i).contDiff.comp hpcoord
    have hP : DifferentiableAt ℝ P x :=
      (hPcont.differentiable (by norm_num)).differentiableAt
    have hsum : αi = fun y => a y + b y * P y := by
      funext y
      rw [hαieq y]
      dsimp [a, b, P]
      ring
    have hderiv' : fderiv ℝ αi x =
        fderiv ℝ a x + fderiv ℝ (b * P) x := by
      rw [hsum]
      exact fderiv_fun_add ha (hb.mul hP)
    have hprod : fderiv ℝ (fun y => b y * P y) x =
        b x • fderiv ℝ P x + P x • fderiv ℝ b x :=
      fderiv_fun_mul hb hP
    have hbpEq : (b * P) = (fun y => b y * P y) := rfl
    have hcoord : fderiv ℝ P x
        (weightedTestsEquivalenceMomentumDirection i) = 1 := by
      let v := weightedTestsEquivalenceMomentumDirection i
      have hline : HasDerivAt (fun t : ℝ => P (x + t • v))
          (fderiv ℝ P x v) 0 := hP.hasFDerivAt.hasLineDerivAt v
      have hlineEq : (fun t : ℝ => P (x + t • v)) =
          (fun t : ℝ => x.p i + t) := by
        funext t
        simp [P, v, weightedTestsEquivalenceMomentumDirection,
          GKEK.Phase.p, GKEK.Phase.mk]
      have hlineOne : HasDerivAt (fun t : ℝ => x.p i + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (x.p i)
      have hUnique := hline.unique (hlineEq ▸ hlineOne)
      simpa [hlineEq] using hUnique
    have hαi1 : ContDiff ℝ 1 αi := hαi.1.of_le (by norm_num)
    have ha1 : ContDiff ℝ 1 a := (hphaseSmooth i).of_le (by norm_num)
    have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by norm_num)
    have hbf : fderiv ℝ b x = c • fderiv ℝ φ x := by
      simpa [b] using fderiv_const_mul hφdiff c
    rw [weightedTestsEquivalencePhaseMomentumPartialEqFDeriv αi hαi1 i x,
        weightedTestsEquivalencePhaseMomentumPartialEqFDeriv a ha1 i x]
    rw [hderiv', hbpEq, hprod]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [weightedTestsEquivalencePhaseMomentumPartialEqFDeriv φ hφ1 i x]
    rw [hcoord, hbf]
    dsimp [b, P]
    simp only [smul_apply]
    ring_nf
  rw [hderiv, hαieq x]
  dsimp [c]
  ring

private theorem weightedTestsEquivalenceLapPWeightedTestInnerFormula {d : ℕ}
    (W : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (sign : GKEK.GibbsTestSign) (φ : GKEK.Phase d → ℝ)
    (hφ : GKEK.IsPhaseTest φ) (x : GKEK.Phase d) :
    GKEK.lapP
        (fun z => GKEK.GibbsWeightedPhaseTest W ε sign φ z.2) (0, x) =
      Real.exp (sign.exponent * GKEK.ham W x / ε) *
        (GKEK.lapP (fun z => φ z.2) (0, x) +
          2 * (sign.exponent / ε) *
            inner ℝ x.p (GKEK.gradP (fun z => φ z.2) (0, x)) +
          (sign.exponent / ε) * (d : ℝ) * φ x +
          (sign.exponent / ε) ^ 2 * φ x * ‖x.p‖ ^ 2) := by
  classical
  let c : ℝ := sign.exponent / ε
  have hraw := weightedTestsEquivalenceLapPWeightedTestFormula W ε hε sign φ hφ x
  have hmk : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) := by
    change ContDiff ℝ ∞
      ((WithLp.prodContinuousLinearEquiv 2 ℝ
        (GKEK.Pos d) (GKEK.Pos d)).symm ∘ fun p => (x.q, p))
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ
      (GKEK.Pos d) (GKEK.Pos d)).symm.contDiff).comp
        (contDiff_const.prodMk contDiff_id)
  have hφslice : ContDiff ℝ ∞ (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) :=
    hφ.1.comp hmk
  have hlap := weightedTestsEquivalenceLapPAsMomentumSumAtSlice
    φ x (hφslice.of_le (by norm_num))
  have hinner : inner ℝ x.p (GKEK.gradP (fun z => φ z.2) (0, x)) =
      ∑ i : Fin d, x.p i * GKEK.phaseMomentumPartial φ i x := by
    simp only [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i hi
    have hcomponent : GKEK.gradP (fun z => φ z.2) (0, x) i =
        GKEK.phaseMomentumPartial φ i x := by
      change (gradient (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p) i = _
      rw [GKEK.phaseMomentumPartial]
      calc
        (gradient (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p) i =
            inner ℝ (gradient (fun p : GKEK.Pos d =>
              φ (GKEK.Phase.mk x.q p)) x.p) (EuclideanSpace.single i 1) := by
                rw [EuclideanSpace.inner_single_right]
                simp
        _ = fderiv ℝ (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p
              (EuclideanSpace.single i 1) := inner_gradient_left
    rw [hcomponent, Real.inner_apply]
  have hnorm : ‖x.p‖ ^ 2 = ∑ i : Fin d, (x.p i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Real.inner_apply]
    ring
  have hB : 2 * c * (∑ i : Fin d,
      x.p i * GKEK.phaseMomentumPartial φ i x) =
      ∑ i : Fin d, GKEK.phaseMomentumPartial φ i x *
        (2 * (c * x.p i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [c]
    ring
  have hD : c ^ 2 * φ x * (∑ i : Fin d, (x.p i) ^ 2) =
      ∑ i : Fin d, φ x * (c ^ 2 * (x.p i) ^ 2) := by
    calc
      c ^ 2 * φ x * (∑ i : Fin d, (x.p i) ^ 2) =
          (c ^ 2 * φ x) * (∑ i : Fin d, (x.p i) ^ 2) := by ring
      _ = ∑ i : Fin d, (c ^ 2 * φ x) * (x.p i) ^ 2 := by rw [Finset.mul_sum]
      _ = ∑ i : Fin d, φ x * (c ^ 2 * (x.p i) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
  have hconst : c * (d : ℝ) * φ x = ∑ i : Fin d, φ x * c := by
    simp [Finset.sum_const]
    ring
  have hBsum : (∑ i : Fin d,
      2 * c * GKEK.phaseMomentumPartial φ i x * x.p i) =
      ∑ i : Fin d, GKEK.phaseMomentumPartial φ i x * (2 * (c * x.p i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hCsum : (∑ i : Fin d, c * φ x) = ∑ i : Fin d, φ x * c := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hDsum : (∑ i : Fin d, c ^ 2 * φ x * (x.p i) ^ 2) =
      ∑ i : Fin d, φ x * (c ^ 2 * (x.p i) ^ 2) := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hraw, hlap]
  rw [hinner, hnorm]
  rw [hB, hD, hconst]
  rw [← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_add_distrib]
  rw [hBsum, hCsum, hDsum]

private theorem weightedTestsEquivalenceGradPWeightedTestFormula {d : ℕ}
    (W : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hW : ContDiff ℝ ∞ W)
    (sign : GKEK.GibbsTestSign) (φ : GKEK.Phase d → ℝ)
    (hφ : GKEK.IsPhaseTest φ) (x : GKEK.Phase d) :
    GKEK.gradP (fun z => GKEK.GibbsWeightedPhaseTest W ε sign φ z.2) (0, x) =
      Real.exp (sign.exponent * GKEK.ham W x / ε) •
        (GKEK.gradP (fun z => φ z.2) (0, x) +
          (sign.exponent / ε * φ x) • x.p) := by
  ext i
  have hpartial (ψ : GKEK.Phase d → ℝ) (hψ : ContDiff ℝ 1 ψ) :
      GKEK.gradP (fun z => ψ z.2) (0, x) i =
        GKEK.phaseMomentumPartial ψ i x := by
    change (gradient (fun p : GKEK.Pos d => ψ (GKEK.Phase.mk x.q p)) x.p) i = _
    rw [GKEK.phaseMomentumPartial]
    calc
      (gradient (fun p : GKEK.Pos d => ψ (GKEK.Phase.mk x.q p)) x.p) i =
          inner ℝ (gradient (fun p : GKEK.Pos d => ψ (GKEK.Phase.mk x.q p)) x.p)
            (EuclideanSpace.single i 1) := by
              rw [EuclideanSpace.inner_single_right]
              simp
      _ = fderiv ℝ (fun p : GKEK.Pos d => ψ (GKEK.Phase.mk x.q p)) x.p
            (EuclideanSpace.single i 1) := inner_gradient_left
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by norm_num)
  have hweighted1 : ContDiff ℝ 1
      (GKEK.GibbsWeightedPhaseTest W ε sign φ) := by
    have hWq : ContDiff ℝ ∞ (fun y : GKEK.Phase d => W y.q) :=
      hW.comp WithLp.contDiff_ofLp.fst
    have hpcoord : ContDiff ℝ ∞ (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.contDiff_ofLp.snd
    have hinner : ContDiff ℝ ∞ (fun y : GKEK.Phase d => inner ℝ y.p y.p) :=
      contDiff_inner.comp (hpcoord.prodMk hpcoord)
    have hp : ContDiff ℝ ∞ (fun y : GKEK.Phase d => ‖y.p‖ ^ 2 / 2) := by
      simpa [real_inner_self_eq_norm_sq] using hinner.div_const (2 : ℝ)
    have hham : ContDiff ℝ ∞ (fun y : GKEK.Phase d => GKEK.ham W y) := by
      change ContDiff ℝ ∞ (fun y : GKEK.Phase d => W y.q + ‖y.p‖ ^ 2 / 2)
      exact hWq.add hp
    have harg : ContDiff ℝ ∞
        (fun y : GKEK.Phase d => sign.exponent * GKEK.ham W y / ε) :=
      (hham.const_smul sign.exponent).div_const ε
    exact (hφ.1.mul (Real.contDiff_exp.comp harg)).of_le (by norm_num)
  have hweighted := weightedTestsMomentumFormula W ε hε sign φ
    ⟨hφ.1.of_le (by norm_num), hφ.2⟩ i x
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  rw [hpartial _ hweighted1, hpartial _ hφ1, hweighted]
  ring

private theorem weightedTestsEquivalenceGibbsOperatorPositiveFormula {d : ℕ}
    (U W : GKEK.Pos d → ℝ) (γ ε : ℝ) (hε : 0 < ε)
    (hW : ContDiff ℝ ∞ W) (direction : GKEK.KineticOperatorDirection)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (x : GKEK.Phase d) :
    GKEK.gibbsDensity U ε x *
        GKEK.gibbsAdjointTestOperator direction U γ ε
          (fun z => GKEK.GibbsWeightedPhaseTest W ε .positiveExponent φ z.2) (0, x) =
      GKEK.gibbsDensity U ε x * Real.exp (GKEK.ham W x / ε) *
        (GKEK.phaseLebesgueAdjointFor direction U γ ε φ x +
          (match direction with
          | .forward => -1
          | .adjoint => 1) * (φ x / ε) *
            inner ℝ x.p (gradient W x.q - gradient U x.q)) := by
  have hWdiff : DifferentiableAt ℝ W x.q :=
    (hW.differentiable (by norm_num)).differentiableAt
  have hq := GKEK.Internal.Cauchy.gradQ_gibbsWeightedPhaseTest W ε hε
    .positiveExponent φ (hφ.1.of_le (by norm_num)) x hWdiff
  have hp := weightedTestsEquivalenceGradPWeightedTestFormula W ε hε hW
    .positiveExponent φ hφ x
  have hlap := weightedTestsEquivalenceLapPWeightedTestInnerFormula W ε hε
    .positiveExponent φ hφ x
  simp only [GKEK.GibbsWeightedPhaseTest] at hq hp hlap
  cases direction with
  | forward =>
      dsimp [GKEK.gibbsAdjointTestOperator, GKEK.adjOp,
        GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
        GKEK.spatialLebesgueAdjoint, GKEK.GibbsWeightedPhaseTest]
      rw [hq, hp, hlap]
      simp only [GKEK.gibbsDensity, GKEK.ham, GibbsTestSign.exponent,
        inner_add_right, inner_sub_right, inner_add_left, inner_sub_left,
        real_inner_smul_right, real_inner_smul_left]
      field_simp [ne_of_gt hε]
      simp only [real_inner_comm, real_inner_self_eq_norm_sq]
      ring
  | adjoint =>
      dsimp [GKEK.gibbsAdjointTestOperator, GKEK.generator,
        GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
        GKEK.spatialLebesgueAdjointOfAdjOp, GKEK.GibbsWeightedPhaseTest]
      rw [hq, hp, hlap]
      simp only [GKEK.gibbsDensity, GKEK.ham, GibbsTestSign.exponent,
        inner_add_right, inner_sub_right, inner_add_left, inner_sub_left,
        real_inner_smul_right, real_inner_smul_left]
      field_simp [ne_of_gt hε]
      simp only [real_inner_comm, real_inner_self_eq_norm_sq]
      ring

private theorem weightedTestsEquivalenceOrdinaryOperatorNegativeFormula {d : ℕ}
    (U W : GKEK.Pos d → ℝ) (γ ε : ℝ) (hε : 0 < ε)
    (hW : ContDiff ℝ ∞ W) (direction : GKEK.KineticOperatorDirection)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (x : GKEK.Phase d) :
    GKEK.phaseLebesgueAdjointFor direction U γ ε
        (GKEK.GibbsWeightedPhaseTest W ε .negativeExponent φ) x =
      Real.exp (-GKEK.ham W x / ε) *
        (GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => φ z.2) (0, x) +
          (match direction with
          | .forward => 1
          | .adjoint => -1) * (φ x / ε) *
            inner ℝ x.p (gradient W x.q - gradient U x.q)) := by
  have hWdiff : DifferentiableAt ℝ W x.q :=
    (hW.differentiable (by norm_num)).differentiableAt
  have hq := GKEK.Internal.Cauchy.gradQ_gibbsWeightedPhaseTest W ε hε
    .negativeExponent φ (hφ.1.of_le (by norm_num)) x hWdiff
  have hp := weightedTestsEquivalenceGradPWeightedTestFormula W ε hε hW
    .negativeExponent φ hφ x
  have hlap := weightedTestsEquivalenceLapPWeightedTestInnerFormula W ε hε
    .negativeExponent φ hφ x
  simp only [GKEK.GibbsWeightedPhaseTest] at hq hp hlap
  cases direction with
  | forward =>
      dsimp [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
        GKEK.spatialLebesgueAdjoint, GKEK.GibbsWeightedPhaseTest,
        GKEK.gibbsAdjointTestOperator, GKEK.adjOp]
      rw [hq, hp, hlap]
      simp only [GKEK.ham, GibbsTestSign.exponent,
        inner_add_right, inner_sub_right, inner_add_left, inner_sub_left,
        real_inner_smul_right, real_inner_smul_left]
      field_simp [ne_of_gt hε]
      simp only [real_inner_comm, real_inner_self_eq_norm_sq]
      ring
  | adjoint =>
      dsimp [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
        GKEK.spatialLebesgueAdjointOfAdjOp, GKEK.GibbsWeightedPhaseTest,
        GKEK.gibbsAdjointTestOperator, GKEK.generator]
      rw [hq, hp, hlap]
      simp only [GKEK.ham, GibbsTestSign.exponent,
        inner_add_right, inner_sub_right, inner_add_left, inner_sub_left,
        real_inner_smul_right, real_inner_smul_left]
      field_simp [ne_of_gt hε]
      simp only [real_inner_comm, real_inner_self_eq_norm_sq]
      ring


/-- The phase Gibbs conjugation identities for a step in the proof of item
(item:weighted-tests-equivalence). The first identity conjugates the weighted adjoint operator by
the positive Gibbs exponential; the second conjugates the ordinary adjoint by the negative one. -/
theorem weightedTestsEquivalencePhaseConjugation {d : ℕ}
    (U W : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hW : ContDiff ℝ ∞ W) (direction : GKEK.KineticOperatorDirection)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (x : GKEK.Phase d)
    (hU : DifferentiableAt ℝ U x.q) :
    let G : (GKEK.Phase d → ℝ) → GKEK.Phase d → ℝ := fun φ x =>
      GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => φ z.2) (0, x)
    let O : (GKEK.Phase d → ℝ) → GKEK.Phase d → ℝ := fun φ x =>
      GKEK.phaseLebesgueAdjointFor direction U γ ε φ x
    let E := (match direction with
      | .forward => (-1 : ℝ)
      | .adjoint => 1) * (φ x / ε) *
        inner ℝ x.p (gradient W x.q - gradient U x.q)
    GKEK.gibbsDensity U ε x *
        G (GKEK.GibbsWeightedPhaseTest W ε .positiveExponent φ) x =
      GKEK.gibbsDensity U ε x * Real.exp (GKEK.ham W x / ε) * (O φ x + E) ∧
    O (GKEK.GibbsWeightedPhaseTest W ε .negativeExponent φ) x =
      Real.exp (-GKEK.ham W x / ε) * (G φ x - E) := by
  have _hγ : 0 < γ := hγ
  have _hU : DifferentiableAt ℝ U x.q := hU
  dsimp only
  constructor
  · exact weightedTestsEquivalenceGibbsOperatorPositiveFormula U W γ ε hε hW
      direction φ hφ x
  · have hnegative := weightedTestsEquivalenceOrdinaryOperatorNegativeFormula
      U W γ ε hε hW direction φ hφ x
    rw [hnegative]
    cases direction <;>
      dsimp [GKEK.phaseLebesgueAdjointFor, GKEK.gibbsAdjointTestOperator] <;> ring

end GKEK.Internal.Cauchy
