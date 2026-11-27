/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqCompensatedSource
public import GeometricKineticEK.Helper.Wells.LemSeparator
public import GeometricKineticEK.Helper.Wells.EqGibbsTail
public import GeometricKineticEK.Helper.Wells.EqLocalizationAlphaLower
public import GeometricKineticEK.Helper.Standing.AssmStandingHamiltonianSublevels

/-! # Source mass and logarithmic factor -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal ContDiff Laplacian

namespace GKEK.Internal.Wells

private theorem sourceSize_fderiv_phaseQ_slice {d : ℕ} (g : GKEK.Phase d → ℝ)
    (hg : ContDiff ℝ 1 g) (x : GKEK.Phase d) (q : GKEK.Pos d) :
    fderiv ℝ g x (GKEK.Phase.mk q 0) =
      fderiv ℝ (fun y : GKEK.Pos d => g (GKEK.Phase.mk y x.p)) x.q q := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  let iQ : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
    e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)
  have hiQ (y : GKEK.Pos d) : iQ y = GKEK.Phase.mk y 0 := by
    simp [iQ, e, GKEK.Phase.mk]
  let Q : GKEK.Pos d → GKEK.Phase d := fun y => GKEK.Phase.mk y x.p
  have hQeq : Q = fun y => iQ y + GKEK.Phase.mk 0 x.p := by
    funext y
    rw [hiQ]
    apply WithLp.ofLp_injective
    change (y, x.p) = (y, 0) + (0, x.p)
    simp
  have hQ : HasFDerivAt Q iQ x.q := by
    rw [hQeq]
    exact iQ.hasFDerivAt.add_const (GKEK.Phase.mk 0 x.p)
  have hx : GKEK.Phase.mk x.q x.p = x := by
    apply WithLp.ofLp_injective
    rfl
  have hg' : DifferentiableAt ℝ g x :=
    (hg.differentiable (by norm_num)).differentiableAt
  have hcomp := hg'.hasFDerivAt.comp x.q hQ
  have hderiv := congrArg (fun L : GKEK.Pos d →L[ℝ] ℝ => L q) hcomp.fderiv
  simpa [Q, Function.comp_def, hx, hiQ, ContinuousLinearMap.comp_apply] using hderiv.symm

private theorem sourceSize_fderiv_phaseP_slice {d : ℕ} (g : GKEK.Phase d → ℝ)
    (hg : ContDiff ℝ 1 g) (x : GKEK.Phase d) (p : GKEK.Pos d) :
    fderiv ℝ g x (GKEK.Phase.mk 0 p) =
      fderiv ℝ (fun y : GKEK.Pos d => g (GKEK.Phase.mk x.q y)) x.p p := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  let iP : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
    e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ _)
  have hiP (y : GKEK.Pos d) : iP y = GKEK.Phase.mk 0 y := by
    simp [iP, e, GKEK.Phase.mk]
  let P : GKEK.Pos d → GKEK.Phase d := fun y => GKEK.Phase.mk x.q y
  have hPeq : P = fun y => iP y + GKEK.Phase.mk x.q 0 := by
    funext y
    rw [hiP]
    apply WithLp.ofLp_injective
    change (x.q, y) = (0, y) + (x.q, 0)
    simp
  have hP : HasFDerivAt P iP x.p := by
    rw [hPeq]
    exact iP.hasFDerivAt.add_const (GKEK.Phase.mk x.q 0)
  have hx : GKEK.Phase.mk x.q x.p = x := by
    apply WithLp.ofLp_injective
    rfl
  have hg' : DifferentiableAt ℝ g x :=
    (hg.differentiable (by norm_num)).differentiableAt
  have hcomp := hg'.hasFDerivAt.comp x.p hP
  have hderiv := congrArg (fun L : GKEK.Pos d →L[ℝ] ℝ => L p) hcomp.fderiv
  simpa [P, Function.comp_def, hx, hiP, ContinuousLinearMap.comp_apply] using hderiv.symm

private theorem sourceSize_phase_fderiv_split {d : ℕ}
    (g : GKEK.Phase d → ℝ) (hg : ContDiff ℝ 1 g) (x : GKEK.Phase d)
    (q p : GKEK.Pos d) :
    fderiv ℝ g x (GKEK.Phase.mk q p) =
      inner ℝ q (GKEK.gradQ (fun z => g z.2) (0, x)) +
        inner ℝ p (GKEK.gradP (fun z => g z.2) (0, x)) := by
  have hq : GKEK.Phase.mk q 0 + GKEK.Phase.mk 0 p = GKEK.Phase.mk q p := by
    apply WithLp.ofLp_injective
    change (q, 0) + (0, p) = (q, p)
    simp
  have hqInner :
      inner ℝ q (GKEK.gradQ (fun z => g z.2) (0, x)) =
        fderiv ℝ (fun y : GKEK.Pos d => g (GKEK.Phase.mk y x.p)) x.q q := by
    change inner ℝ q (gradient (fun y : GKEK.Pos d => g (GKEK.Phase.mk y x.p)) x.q) = _
    rw [real_inner_comm]
    exact inner_gradient_left
  have hpInner :
      inner ℝ p (GKEK.gradP (fun z => g z.2) (0, x)) =
        fderiv ℝ (fun y : GKEK.Pos d => g (GKEK.Phase.mk x.q y)) x.p p := by
    change inner ℝ p (gradient (fun y : GKEK.Pos d => g (GKEK.Phase.mk x.q y)) x.p) = _
    rw [real_inner_comm]
    exact inner_gradient_left
  calc
    fderiv ℝ g x (GKEK.Phase.mk q p) =
        fderiv ℝ g x (GKEK.Phase.mk q 0) + fderiv ℝ g x (GKEK.Phase.mk 0 p) := by
          rw [← hq, map_add]
    _ = fderiv ℝ (fun y : GKEK.Pos d => g (GKEK.Phase.mk y x.p)) x.q q +
        fderiv ℝ (fun y : GKEK.Pos d => g (GKEK.Phase.mk x.q y)) x.p p := by
          rw [sourceSize_fderiv_phaseQ_slice g hg x q, sourceSize_fderiv_phaseP_slice g hg x p]
    _ = inner ℝ q (GKEK.gradQ (fun z => g z.2) (0, x)) +
        inner ℝ p (GKEK.gradP (fun z => g z.2) (0, x)) := by
          rw [← hqInner, ← hpInner]

private theorem sourceSize_gradQ_eq_phaseQ_gradient {d : ℕ} (g : GKEK.Phase d → ℝ)
    (hg : ContDiff ℝ 1 g) (x : GKEK.Phase d) :
    GKEK.gradQ (fun z => g z.2) (0, x) = GKEK.Phase.q (gradient g x) := by
  have hinner (q : GKEK.Pos d) :
      inner ℝ q (GKEK.gradQ (fun z => g z.2) (0, x)) =
        inner ℝ (GKEK.Phase.q (gradient g x)) q := by
    have hsplit := sourceSize_phase_fderiv_split g hg x q 0
    have hgrad : inner ℝ (gradient g x) (GKEK.Phase.mk q 0) =
        fderiv ℝ g x (GKEK.Phase.mk q 0) := inner_gradient_left
    calc
      inner ℝ q (GKEK.gradQ (fun z => g z.2) (0, x)) =
          fderiv ℝ g x (GKEK.Phase.mk q 0) := by simpa using hsplit.symm
      _ = inner ℝ (gradient g x) (GKEK.Phase.mk q 0) := hgrad.symm
      _ = inner ℝ (GKEK.Phase.q (gradient g x)) q := by
        rw [WithLp.prod_inner_apply]
        simp [GKEK.Phase.mk, GKEK.Phase.q]
  let v := GKEK.gradQ (fun z => g z.2) (0, x)
  let w := GKEK.Phase.q (gradient g x)
  have hinner' (q : GKEK.Pos d) : inner ℝ q v = inner ℝ w q := by
    simpa [v, w] using hinner q
  have hself : inner ℝ (v - w) (v - w) = 0 := by
    simp only [inner_sub_left, inner_sub_right]
    have hv := hinner' v
    have hw := hinner' w
    have hsym := real_inner_comm v w
    nlinarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

private theorem sourceSize_gradP_eq_phaseP_gradient {d : ℕ} (g : GKEK.Phase d → ℝ)
    (hg : ContDiff ℝ 1 g) (x : GKEK.Phase d) :
    GKEK.gradP (fun z => g z.2) (0, x) = GKEK.Phase.p (gradient g x) := by
  have hinner (p : GKEK.Pos d) :
      inner ℝ p (GKEK.gradP (fun z => g z.2) (0, x)) =
        inner ℝ (GKEK.Phase.p (gradient g x)) p := by
    have hsplit := sourceSize_phase_fderiv_split g hg x 0 p
    have hgrad : inner ℝ (gradient g x) (GKEK.Phase.mk 0 p) =
        fderiv ℝ g x (GKEK.Phase.mk 0 p) := inner_gradient_left
    calc
      inner ℝ p (GKEK.gradP (fun z => g z.2) (0, x)) =
          fderiv ℝ g x (GKEK.Phase.mk 0 p) := by simpa using hsplit.symm
      _ = inner ℝ (gradient g x) (GKEK.Phase.mk 0 p) := hgrad.symm
      _ = inner ℝ (GKEK.Phase.p (gradient g x)) p := by
        rw [WithLp.prod_inner_apply]
        simp [GKEK.Phase.mk, GKEK.Phase.p]
  let v := GKEK.gradP (fun z => g z.2) (0, x)
  let w := GKEK.Phase.p (gradient g x)
  have hinner' (p : GKEK.Pos d) : inner ℝ p v = inner ℝ w p := by
    simpa [v, w] using hinner p
  have hself : inner ℝ (v - w) (v - w) = 0 := by
    simp only [inner_sub_left, inner_sub_right]
    have hv := hinner' v
    have hw := hinner' w
    have hsym := real_inner_comm v w
    nlinarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

private theorem sourceSize_lapP_eq_sum_iteratedFDeriv {d : ℕ}
    (g : GKEK.Phase d → ℝ) (hg : ContDiff ℝ 2 g) (x : GKEK.Phase d) :
    GKEK.lapP (fun z => g z.2) (0, x) =
      ∑ i : Fin d, iteratedFDeriv ℝ 2 g x
        ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
          GKEK.Phase.mk 0 (EuclideanSpace.single i 1)] := by
  classical
  let s : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))
  have hs (p : GKEK.Pos d) : s p = GKEK.Phase.mk 0 p := by
    simp [s, GKEK.Phase.mk]
  let c : GKEK.Phase d := GKEK.Phase.mk x.q 0
  let gc : GKEK.Phase d → ℝ := fun z => g (c + z)
  let slice : GKEK.Pos d → ℝ := fun p => gc (s p)
  have hgc : ContDiff ℝ 2 gc := hg.comp (by fun_prop)
  have hslice : (fun p : GKEK.Pos d => g (GKEK.Phase.mk x.q p)) = slice := by
    funext p
    change g (GKEK.Phase.mk x.q p) = g (c + s p)
    congr 1
    simp [c, hs, GKEK.Phase.mk, ← WithLp.toLp_add]
  rw [GKEK.lapP, hslice]
  change Δ slice x.p = _
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis slice
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [EuclideanSpace.basisFun_apply]
  change (∑ i : Fin d, iteratedFDeriv ℝ 2 slice x.p
      ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]) = _
  apply Finset.sum_congr rfl
  intro i hi
  have hcomp : iteratedFDeriv ℝ 2 slice x.p
      ![(EuclideanSpace.basisFun (Fin d) ℝ) i, (EuclideanSpace.basisFun (Fin d) ℝ) i] =
      iteratedFDeriv ℝ 2 gc (s x.p)
        ![s ((EuclideanSpace.basisFun (Fin d) ℝ) i),
          s ((EuclideanSpace.basisFun (Fin d) ℝ) i)] := by
    rw [show slice = gc ∘ s from rfl]
    rw [s.iteratedFDeriv_comp_right hgc x.p (i := 2) (by norm_num)]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      EuclideanSpace.basisFun_apply]
    congr 1
    funext j
    fin_cases j <;> rfl
  simp only [EuclideanSpace.basisFun_apply] at hcomp
  rw [hcomp, iteratedFDeriv_comp_add_left]
  congr 2
  simp only [GKEK.Phase.mk, hs, c, s]
  rw [← WithLp.toLp_add]
  simp only [Prod.mk_add_mk, zero_add, add_zero]
  change WithLp.toLp 2 (WithLp.ofLp x) = x
  exact WithLp.toLp_ofLp 2 x

private theorem sourceSize_operator_measurable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (f : GKEK.Phase d → ℝ)
    (hf : ContDiff ℝ ∞ f) :
    Measurable (fun x : GKEK.Phase d =>
      GKEK.adjOp U γ ε (fun z => f z.2) (0, x)) := by
  have hdataQ : Continuous (fun x : GKEK.Phase d =>
      GKEK.gradQ (fun z => f z.2) (0, x)) := by
    have hgrad : Continuous (gradient f) := by
      change Continuous ((InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm ∘ fderiv ℝ f)
      exact (InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm.continuous.comp
        (hf.continuous_fderiv (by norm_num))
    have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
      change Continuous ((Prod.fst : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d) ∘ WithLp.ofLp)
      exact continuous_fst.comp
        (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous
    have heq : (fun x : GKEK.Phase d =>
        GKEK.gradQ (fun z => f z.2) (0, x)) = fun x => GKEK.Phase.q (gradient f x) := by
      funext x
      exact sourceSize_gradQ_eq_phaseQ_gradient f (hf.of_le (by norm_num)) x
    rw [heq]
    exact hq.comp hgrad
  have hdataP : Continuous (fun x : GKEK.Phase d =>
      GKEK.gradP (fun z => f z.2) (0, x)) := by
    have hgrad : Continuous (gradient f) := by
      change Continuous ((InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm ∘ fderiv ℝ f)
      exact (InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm.continuous.comp
        (hf.continuous_fderiv (by norm_num))
    have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
      change Continuous ((Prod.snd : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d) ∘ WithLp.ofLp)
      exact continuous_snd.comp
        (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous
    have heq : (fun x : GKEK.Phase d =>
        GKEK.gradP (fun z => f z.2) (0, x)) = fun x => GKEK.Phase.p (gradient f x) := by
      funext x
      exact sourceSize_gradP_eq_phaseP_gradient f (hf.of_le (by norm_num)) x
    rw [heq]
    exact hp.comp hgrad
  have hdataD : Continuous (fun x : GKEK.Phase d =>
      GKEK.lapP (fun z => f z.2) (0, x)) := by
    have hiter : Continuous (iteratedFDeriv ℝ 2 f) :=
      hf.continuous_iteratedFDeriv (by norm_num)
    have heq : (fun x : GKEK.Phase d =>
        GKEK.lapP (fun z => f z.2) (0, x)) = fun x =>
          ∑ i : Fin d, iteratedFDeriv ℝ 2 f x
            ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
              GKEK.Phase.mk 0 (EuclideanSpace.single i 1)] := by
      funext x
      exact sourceSize_lapP_eq_sum_iteratedFDeriv f (hf.of_le (by norm_num)) x
    rw [heq]
    have hterm (i : Fin d) : Continuous (fun x : GKEK.Phase d =>
        iteratedFDeriv ℝ 2 f x
          ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
            GKEK.Phase.mk 0 (EuclideanSpace.single i 1)]) := by
      let v : Fin 2 → GKEK.Phase d :=
        ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
          GKEK.Phase.mk 0 (EuclideanSpace.single i 1)]
      exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => GKEK.Phase d) ℝ v).continuous).comp
        hiter
    have hsum : ∀ s : Finset (Fin d), Continuous (fun x : GKEK.Phase d =>
        ∑ i ∈ s, iteratedFDeriv ℝ 2 f x
          ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
            GKEK.Phase.mk 0 (EuclideanSpace.single i 1)]) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          simpa using (continuous_const : Continuous (fun _ : GKEK.Phase d => (0 : ℝ)))
      | @insert i s hi ih =>
          apply Continuous.congr ((hterm i).add ih)
          intro x
          rw [Finset.sum_insert hi]
          simp only [Pi.add_apply]
    simpa using hsum Finset.univ
  have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous ((Prod.fst : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d) ∘ WithLp.ofLp)
    exact continuous_fst.comp
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous ((Prod.snd : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d) ∘ WithLp.ofLp)
    exact continuous_snd.comp
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hgradU : Measurable (fun x : GKEK.Phase d => gradient U x.q) := by
    change Measurable (fun x : GKEK.Phase d => (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm
      (fderiv ℝ U x.q))
    exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.continuous.measurable.comp
      ((measurable_fderiv ℝ U).comp hq.measurable)
  change Measurable (fun x => -inner ℝ x.p
      (GKEK.gradQ (fun z => f z.2) (0, x)) +
    inner ℝ (gradient U x.q - γ • x.p)
      (GKEK.gradP (fun z => f z.2) (0, x)) +
    γ * ε * GKEK.lapP (fun z => f z.2) (0, x))
  exact ((hp.measurable.inner hdataQ.measurable).neg.add
    ((hgradU.sub (hp.measurable.const_smul γ)).inner hdataP.measurable)).add
      (hdataD.measurable.const_mul (γ * ε))

private theorem sourceSize_gibbs_le_volume {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hU0 : ∀ q, 0 ≤ U q) : GKEK.gibbs U ε ≤ volume := by
  rw [GKEK.gibbs]
  calc
    volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤
        volume.withDensity 1 := by
      apply withDensity_mono
      filter_upwards with x
      have hham : 0 ≤ GKEK.ham U x := by
        rw [GKEK.ham]
        exact add_nonneg (hU0 x.q) (by positivity)
      have hexp : Real.exp (-GKEK.ham U x / ε) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hham) hε.le
      calc
        ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)) ≤ ENNReal.ofReal 1 :=
          ENNReal.ofReal_le_ofReal hexp
        _ = 1 := by norm_num
    _ = volume := withDensity_one

private theorem sourceSize_gibbs_real_lower {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε S : ℝ) (K : Set (GKEK.Phase d))
    (hK : MeasurableSet K) (hS : ∀ x ∈ K, GKEK.ham U x ≤ S)
    (hfin : GKEK.gibbs U ε K ≠ ⊤) (hε : 0 < ε) :
    (volume K).toReal * Real.exp (-S / ε) ≤ (GKEK.gibbs U ε K).toReal := by
  have hle : ENNReal.ofReal (Real.exp (-S / ε)) * volume K ≤ GKEK.gibbs U ε K := by
    unfold GKEK.gibbs
    rw [withDensity_apply _ hK, ← setLIntegral_const]
    refine setLIntegral_mono' hK fun x hx => ENNReal.ofReal_le_ofReal ?_
    refine Real.exp_le_exp.mpr ?_
    have hquot := div_le_div_of_nonneg_right (hS x hx) hε.le
    rw [neg_div, neg_div]
    linarith
  have h := ENNReal.toReal_mono hfin hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm] at h

private theorem sourceSize_gibbs_measure_lower {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε S : ℝ) (K : Set (GKEK.Phase d))
    (hK : MeasurableSet K) (hS : ∀ x ∈ K, GKEK.ham U x ≤ S)
    (hε : 0 < ε) :
    ENNReal.ofReal (Real.exp (-S / ε)) * volume K ≤ GKEK.gibbs U ε K := by
  unfold GKEK.gibbs
  rw [withDensity_apply _ hK, ← setLIntegral_const]
  refine setLIntegral_mono' hK fun x hx => ENNReal.ofReal_le_ofReal ?_
  refine Real.exp_le_exp.mpr ?_
  have hquot := div_le_div_of_nonneg_right (hS x hx) hε.le
  rw [neg_div, neg_div]
  linarith

private theorem sourceSize_norm_integral_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {g : α → ℝ}
    (hg : MemLp g (2 : ℝ≥0∞) μ) :
    ‖∫ x, g x ∂μ‖ ≤ (eLpNorm g 2 μ).toReal * Real.sqrt (μ Set.univ).toReal := by
  have h1 : ‖∫ x, g x ∂μ‖ ≤ ∫ x, ‖g x‖ ∂μ := norm_integral_le_integral_norm g
  rw [integral_norm_eq_lintegral_eNorm hg.aestronglyMeasurable] at h1
  have h2 : eLpNorm g 1 μ ≤
      eLpNorm g 2 μ * μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hg.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable] at h2
  have hne : eLpNorm g 2 μ * μ Set.univ ^
        (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top hg.eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _))
  refine h1.trans ((ENNReal.toReal_mono hne h2).trans_eq ?_)
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
  norm_num

/-! The quantified nested integral target uses the allowed 400000 heartbeat ceiling. -/
set_option maxHeartbeats 400000 in
-- The quantified nested integral has dependent measures and needs this elaboration budget.
set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
/-- **Source mass and logarithmic factor**, the source size step in the proof of Proposition
(prop:mass-localization). -/
theorem mass_localization_source_size
    {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U)
    (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ lam R ε₀ : ℝ) (hγ : 0 < γ) (hlambda : 0 < lam)
    (hε₀ : 0 < ε₀) (hε₀le : ε₀ ≤ 1) (hRlam : lam < R)
    (f : GKEK.Phase d → ℝ) (hf_smooth : ContDiff ℝ ∞ f)
    (hf_compact : HasCompactSupport f)
    (hf_bounds : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (Kf : Set (GKEK.Phase d)) (hKf_compact : IsCompact Kf)
    (hKf_high : Kf ⊆ {x | lam < GKEK.ham U x})
    (Cφ : ℝ) (hCφ : 0 ≤ Cφ)
    (hoperator : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ᵐ x ∂volume,
      |GKEK.adjOp U γ ε (fun z => f z.2) (0, x)| ≤
        Cφ * Kf.indicator (fun _ => (1 : ℝ)) x)
    (Khi : Set (GKEK.Phase d)) (hKhi_meas : MeasurableSet Khi)
    (hKhi_vol : 0 < volume Khi) (Hhi : ℝ)
    (hKhi_energy : ∀ x ∈ Khi,
      R ≤ GKEK.ham U x ∧ GKEK.ham U x ≤ Hhi) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let φ : GKEK.Phase d → ℝ := fun x =>
        |GKEK.adjOp U γ ε (fun z => f z.2) (0, x)| +
          Set.indicator {x | R ≤ GKEK.ham U x} (fun _ => (1 : ℝ)) x
      let α : ℝ := ∫ x, φ x ∂GKEK.gibbs U ε
      Integrable φ (GKEK.gibbs U ε) ∧ 0 < α ∧
        α ≤ C * Real.exp (-lam / ε) ∧
        2 * (eLpNorm φ 2 (GKEK.gibbs U ε)).toReal *
          Real.sqrt (GKEK.gibbsTotalMass U ε).toReal ≤ C ∧
        1 + Real.log (2 * (eLpNorm φ 2 (GKEK.gibbs U ε)).toReal *
          Real.sqrt (GKEK.gibbsTotalMass U ε).toReal / α) ≤ C * (1 + ε⁻¹) := by
  classical
  rcases hU_confined with ⟨c, C₀, hc, hC₀, hcoercive⟩
  have hconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q : GKEK.Pos d, c * ‖q‖ ^ 2 - C ≤ U q :=
    ⟨c, hc, C₀, hC₀, hcoercive⟩
  have htail₀ := GKEK.Internal.Wells.gibbs_tail U hU_lip hU_nonneg hconf
    lam ε₀ hε₀ hε₀le
  have hZ₀finite : GKEK.gibbsTotalMass U ε₀ < ⊤ := htail₀.1
  have hham : Continuous (GKEK.ham U) := by
    have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
      change Continuous ((Prod.fst : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d) ∘ WithLp.ofLp)
      exact continuous_fst.comp
        (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous
    have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
      change Continuous ((Prod.snd : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d) ∘ WithLp.ofLp)
      exact continuous_snd.comp
        (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous
    unfold GKEK.ham
    exact (hU_lip.continuous.comp hq).add ((continuous_norm.comp hp).pow 2 |>.div_const 2)
  let μ₀ := GKEK.gibbs U ε₀
  have hKhiμ₀finite : μ₀ Khi < ⊤ := by
    have hle : μ₀ Khi ≤ μ₀ Set.univ := measure_mono (subset_univ Khi)
    have htotal : μ₀ Set.univ < ⊤ := by
      simpa [μ₀, GKEK.gibbsTotalMass] using hZ₀finite
    exact hle.trans_lt htotal
  have hKhiμ₀lower := sourceSize_gibbs_measure_lower U ε₀ Hhi Khi
    hKhi_meas (fun x hx => (hKhi_energy x hx).2) hε₀
  have hKhiμ₀lowerTop :
      ENNReal.ofReal (Real.exp (-Hhi / ε₀)) * volume Khi < ⊤ :=
    lt_of_le_of_lt hKhiμ₀lower hKhiμ₀finite
  have hVolFinite : volume Khi < ⊤ := by
    by_contra hnot
    have htop : volume Khi = ⊤ := top_unique (le_of_not_gt hnot)
    have hcoef : ENNReal.ofReal (Real.exp (-Hhi / ε₀)) ≠ 0 := by
      exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    rw [htop] at hKhiμ₀lowerTop
    simp [hcoef] at hKhiμ₀lowerTop
  have hVolPos : 0 < (volume Khi).toReal := ENNReal.toReal_pos hKhi_vol.ne' hVolFinite.ne
  have hKhiμ₀lowerReal := sourceSize_gibbs_real_lower U ε₀ Hhi Khi
    hKhi_meas (fun x hx => (hKhi_energy x hx).2) hKhiμ₀finite.ne hε₀
  have hZ₀realPos : 0 < (GKEK.gibbsTotalMass U ε₀).toReal := by
    have hKhiμ₀pos : 0 < (μ₀ Khi).toReal :=
      lt_of_lt_of_le (mul_pos hVolPos (Real.exp_pos _)) hKhiμ₀lowerReal
    have hle := measureReal_mono (subset_univ Khi) hZ₀finite.ne
    simpa [μ₀, GKEK.gibbsTotalMass, Measure.real_def] using
      lt_of_lt_of_le hKhiμ₀pos hle
  have hKbar : 0 ≤ Cφ + 1 := by linarith
  have hA₀pos : 0 < (2 * (Cφ + 1) * (GKEK.gibbsTotalMass U ε₀).toReal) /
      (volume Khi).toReal := by positivity
  let Cα : ℝ := (Cφ + 1) * Real.exp (lam / ε₀) * (GKEK.gibbsTotalMass U ε₀).toReal
  let Cnorm : ℝ := 2 * (Cφ + 1) * (GKEK.gibbsTotalMass U ε₀).toReal
  let Clog : ℝ := 1 + |Real.log ((2 * (Cφ + 1) *
      (GKEK.gibbsTotalMass U ε₀).toReal) / (volume Khi).toReal)| + |Hhi|
  let C : ℝ := max Cα (max Cnorm Clog)
  have hCα : 0 ≤ Cα := by positivity
  have hCnorm : 0 ≤ Cnorm := by positivity
  have hClog : 1 ≤ Clog := by
    dsimp [Clog]
    nlinarith [abs_nonneg Hhi, abs_nonneg (Real.log ((2 * (Cφ + 1) *
      (GKEK.gibbsTotalMass U ε₀).toReal) / (volume Khi).toReal))]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro ε hε hε₀ε
  let φ : GKEK.Phase d → ℝ := fun x =>
    |GKEK.adjOp U γ ε (fun z => f z.2) (0, x)| +
      {x | R ≤ GKEK.ham U x}.indicator (fun _ => (1 : ℝ)) x
  let α : ℝ := ∫ x, φ x ∂GKEK.gibbs U ε
  let Hset : Set (GKEK.Phase d) := {x | lam ≤ GKEK.ham U x}
  let μ := GKEK.gibbs U ε
  have hεle1 : ε ≤ 1 := hε₀ε.trans hε₀le
  have htail := htail₀.2 ε hε hε₀ε
  have hZεle : GKEK.gibbsTotalMass U ε ≤ GKEK.gibbsTotalMass U ε₀ := htail.2
  have hZεfinite : GKEK.gibbsTotalMass U ε < ⊤ := hZεle.trans_lt hZ₀finite
  have hμfinite : μ Set.univ < ⊤ := by
    simpa [μ, GKEK.gibbsTotalMass] using hZεfinite
  letI instWellsMassLocalizationSourceSizeFiniteMeasure : IsFiniteMeasure μ := ⟨hμfinite⟩
  have hμleVol : μ ≤ volume := sourceSize_gibbs_le_volume U ε hε hU_nonneg
  have hHsetMeas : MeasurableSet Hset := by
    dsimp [Hset]
    exact (isClosed_le continuous_const hham).measurableSet
  have hRsetMeas : MeasurableSet {x : GKEK.Phase d | R ≤ GKEK.ham U x} := by
    exact (isClosed_le continuous_const hham).measurableSet
  have hopMeas := sourceSize_operator_measurable U γ ε f hf_smooth
  have hφMeas : Measurable φ := by
    dsimp [φ]
    exact hopMeas.abs.add (Measurable.indicator measurable_const hRsetMeas)
  have hφAEM : AEStronglyMeasurable φ μ := hφMeas.aestronglyMeasurable
  have hopBound : ∀ᵐ x ∂μ,
      |GKEK.adjOp U γ ε (fun z => f z.2) (0, x)| ≤
        Cφ * Kf.indicator (fun _ => (1 : ℝ)) x :=
    (hoperator ε hε hεle1).filter_mono (ae_mono hμleVol)
  have hφNonneg : ∀ᵐ x ∂μ, 0 ≤ φ x := by
    filter_upwards with x
    dsimp [φ]
    exact add_nonneg (abs_nonneg _) (by
      by_cases hxR : x ∈ {y : GKEK.Phase d | R ≤ GKEK.ham U y} <;>
        simp [Set.indicator, hxR])
  have hφTop : MemLp φ (⊤ : ℝ≥0∞) μ := by
    apply memLp_top_of_bound hφAEM (Cφ + 1)
    filter_upwards [hopBound] with x hx
    have hindK : Kf.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x ≤ 1 := by
      by_cases hxK : x ∈ Kf <;> simp [Set.indicator, hxK]
    have hindR : {x : GKEK.Phase d | R ≤ GKEK.ham U x}.indicator
        (fun _ => (1 : ℝ)) x ≤ 1 := by
      by_cases hxR : R ≤ GKEK.ham U x <;>
        simp [Set.indicator, hxR]
    have hop : |GKEK.adjOp U γ ε (fun z => f z.2) (0, x)| ≤ Cφ :=
      hx.trans (by nlinarith [hCφ, hindK])
    have hpoint0 : 0 ≤ φ x := by
      dsimp [φ]
      exact add_nonneg (abs_nonneg _) (by
        by_cases hxR : x ∈ {y : GKEK.Phase d | R ≤ GKEK.ham U y} <;>
          simp [Set.indicator, hxR])
    have hpoint : φ x ≤ Cφ + 1 := by dsimp [φ]; linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hpoint0]
    exact hpoint
  have hφL2 : MemLp φ (2 : ℝ≥0∞) μ := hφTop.mono_exponent (by norm_num)
  have hφInt : Integrable φ μ :=
    memLp_one_iff_integrable.mp (hφL2.mono_exponent (by norm_num))
  have hHsubset : Khi ⊆ Hset := by
    intro x hx
    have hR := (hKhi_energy x hx).1
    dsimp [Hset]
    linarith
  have hHsetFin : μ Hset < ⊤ := by
    exact (measure_mono (subset_univ Hset)).trans_lt hμfinite
  have hKhiμFin : μ Khi < ⊤ := (measure_mono hHsubset).trans_lt hHsetFin
  have hKhiLowerReal := sourceSize_gibbs_real_lower U ε Hhi Khi
    hKhi_meas (fun x hx => (hKhi_energy x hx).2) hKhiμFin.ne hε
  have hKhiΦ : Khi ⊆ {x | 1 ≤ φ x} := by
    intro x hx
    have hR := (hKhi_energy x hx).1
    dsimp [φ]
    have hxR : x ∈ {y : GKEK.Phase d | R ≤ GKEK.ham U y} := hR
    rw [Set.indicator_of_mem hxR]
    linarith [abs_nonneg (GKEK.adjOp U γ ε (fun z => f z.2) (0, x))]
  have hLevelFinite : μ {x | 1 ≤ ‖φ x‖} < ⊤ :=
    hφInt.measure_norm_ge_lt_top (ε := 1) one_pos
  have hKhiLevelFinite : μ {x | 1 ≤ φ x} < ⊤ :=
    (measure_mono (fun x hx => le_trans hx (le_abs_self (φ x)))).trans_lt hLevelFinite
  have hKhiLevelReal : (μ Khi).toReal ≤ (μ {x | 1 ≤ φ x}).toReal :=
    measureReal_mono hKhiΦ hKhiLevelFinite.ne
  have hLevelIntegral : (μ {x | 1 ≤ φ x}).toReal ≤ ∫ x, φ x ∂μ := by
    have h := mul_meas_ge_le_integral_of_nonneg hφNonneg hφInt (1 : ℝ)
    rw [one_mul] at h
    exact h
  have hαLower :
      (volume Khi).toReal * Real.exp (-Hhi / ε) ≤ α := by
    dsimp [α, φ, μ]
    calc
      (volume Khi).toReal * Real.exp (-Hhi / ε) ≤ (GKEK.gibbs U ε Khi).toReal :=
        hKhiLowerReal
      _ ≤ (GKEK.gibbs U ε {x | 1 ≤ φ x}).toReal := hKhiLevelReal
      _ ≤ ∫ x, φ x ∂GKEK.gibbs U ε := hLevelIntegral
  have hαpos : 0 < α := by
    have hv := mul_pos hVolPos (Real.exp_pos (-Hhi / ε))
    exact lt_of_lt_of_le hv hαLower
  have hKhiμpos : 0 < (μ Khi).toReal := by
    have hv := mul_pos hVolPos (Real.exp_pos (-Hhi / ε))
    exact lt_of_lt_of_le hv hKhiLowerReal
  have hμnonzero : μ ≠ 0 := by
    intro hz
    have hzero : μ Khi = 0 := by simp [hz]
    have hpos := hKhiμpos
    simp [hzero] at hpos
  have hZεrealNonneg : 0 ≤ (GKEK.gibbsTotalMass U ε).toReal := ENNReal.toReal_nonneg
  have hZεrealLe : (GKEK.gibbsTotalMass U ε).toReal ≤
      (GKEK.gibbsTotalMass U ε₀).toReal := ENNReal.toReal_mono hZ₀finite.ne hZεle
  have hnormENN : eLpNorm φ 2 μ ≤ eLpNorm (fun _ : GKEK.Phase d => Cφ + 1) 2 μ := by
    apply eLpNorm_mono_ae (p := (2 : ℝ≥0∞)) hφAEM
    filter_upwards [hopBound] with x hx
    have hindK : Kf.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x ≤ 1 := by
      by_cases hxK : x ∈ Kf <;> simp [Set.indicator, hxK]
    have hindR : {x : GKEK.Phase d | R ≤ GKEK.ham U x}.indicator
        (fun _ => (1 : ℝ)) x ≤ 1 := by
      by_cases hxR : R ≤ GKEK.ham U x <;>
        simp [Set.indicator, hxR]
    have hop : |GKEK.adjOp U γ ε (fun z => f z.2) (0, x)| ≤ Cφ :=
      hx.trans (by nlinarith [hCφ, hindK])
    have hpoint : 0 ≤ φ x ∧ φ x ≤ Cφ + 1 := by
      constructor
      · dsimp [φ]
        exact add_nonneg (abs_nonneg _) (by
          by_cases hxR : x ∈ {y : GKEK.Phase d | R ≤ GKEK.ham U y} <;>
            simp [Set.indicator, hxR])
      · dsimp [φ]
        nlinarith
    simpa [Real.norm_eq_abs, abs_of_nonneg hpoint.1, abs_of_nonneg hKbar] using
      hpoint.2
  have hnormReal : (eLpNorm φ 2 μ).toReal ≤
      (Cφ + 1) * Real.sqrt (GKEK.gibbsTotalMass U ε).toReal := by
    have hconst := eLpNorm_const (p := (2 : ℝ≥0∞)) (Cφ + 1) (by norm_num) hμnonzero
    have hnorm' := hnormENN
    rw [hconst] at hnorm'
    have hconstLp : MemLp (fun _ : GKEK.Phase d => Cφ + 1) 2 μ :=
      memLp_const _
    have hconstNe :
        eLpNorm (fun _ : GKEK.Phase d => Cφ + 1) 2 μ ≠ ⊤ :=
      hconstLp.eLpNorm_ne_top
    calc
      (eLpNorm φ 2 μ).toReal ≤
          (eLpNorm (fun _ : GKEK.Phase d => Cφ + 1) 2 μ).toReal :=
        ENNReal.toReal_mono hconstNe hnormENN
      _ = (Cφ + 1) * Real.sqrt (GKEK.gibbsTotalMass U ε).toReal := by
        rw [hconst]
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hKbar]
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hKbar,
          ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
        simp [μ, GKEK.gibbsTotalMass]
  have hnormProduct :
      2 * (eLpNorm φ 2 μ).toReal * Real.sqrt (GKEK.gibbsTotalMass U ε).toReal ≤ Cnorm := by
    have hmass := hZεrealLe
    have hsqrt : Real.sqrt (GKEK.gibbsTotalMass U ε).toReal ^ 2 =
        (GKEK.gibbsTotalMass U ε).toReal := Real.sq_sqrt hZεrealNonneg
    calc
      2 * (eLpNorm φ 2 μ).toReal * Real.sqrt (GKEK.gibbsTotalMass U ε).toReal ≤
          2 * ((Cφ + 1) * Real.sqrt (GKEK.gibbsTotalMass U ε).toReal) *
            Real.sqrt (GKEK.gibbsTotalMass U ε).toReal := by
              nlinarith [hnormReal, Real.sqrt_nonneg (GKEK.gibbsTotalMass U ε).toReal]
      _ = 2 * (Cφ + 1) * (GKEK.gibbsTotalMass U ε).toReal := by
        calc
          2 * ((Cφ + 1) * Real.sqrt (GKEK.gibbsTotalMass U ε).toReal) *
              Real.sqrt (GKEK.gibbsTotalMass U ε).toReal =
              2 * (Cφ + 1) * Real.sqrt (GKEK.gibbsTotalMass U ε).toReal ^ 2 := by ring
          _ = 2 * (Cφ + 1) * (GKEK.gibbsTotalMass U ε).toReal := by rw [hsqrt]
      _ ≤ Cnorm := by dsimp [Cnorm]; nlinarith [hZεrealLe, hKbar]
  have htailReal : (μ Hset).toReal ≤
      Real.exp (-lam / ε + lam / ε₀) * (GKEK.gibbsTotalMass U ε₀).toReal := by
    have hprodNe : ENNReal.ofReal (Real.exp (-lam / ε + lam / ε₀)) *
        GKEK.gibbsTotalMass U ε₀ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ₀finite.ne
    have hreal := ENNReal.toReal_mono hprodNe htail.1
    simpa [μ, Hset, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le] using hreal
  have hRindicatorLe : ∀ x, {x : GKEK.Phase d | R ≤ GKEK.ham U x}.indicator
      (fun _ => (1 : ℝ)) x ≤ Hset.indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hxR : R ≤ GKEK.ham U x
    · have hxHigh : lam ≤ GKEK.ham U x := le_trans (le_of_lt hRlam) hxR
      simp [Set.indicator, hxR, hxHigh, Hset]
    · by_cases hxHigh : lam ≤ GKEK.ham U x <;>
        simp [Set.indicator, hxR, hxHigh, Hset]
  have hKfIndicatorLe : ∀ x, Kf.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x ≤
      Hset.indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hxK : x ∈ Kf
    · have hxHigh : lam ≤ GKEK.ham U x := le_of_lt (hKf_high hxK)
      simp [Set.indicator, hxK, hxHigh, Hset]
    · by_cases hxHigh : lam ≤ GKEK.ham U x <;>
        simp [Set.indicator, hxK, hxHigh, Hset]
  have hφDom : ∀ᵐ x ∂μ, φ x ≤ Hset.indicator (fun _ => (Cφ + 1)) x := by
    filter_upwards [hopBound] with x hx
    by_cases hxHigh : lam ≤ GKEK.ham U x
    · have hK := hKfIndicatorLe x
      have hR := hRindicatorLe x
      have hop : |GKEK.adjOp U γ ε (fun z => f z.2) (0, x)| ≤ Cφ :=
        hx.trans (by
          have hindK : Kf.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x ≤ 1 := by
            by_cases hxK : x ∈ Kf <;>
              simp [Set.indicator, hxK]
          nlinarith [hCφ, hindK])
      dsimp [φ, Hset]
      have hHval : Hset.indicator (fun _ : GKEK.Phase d => (Cφ + 1)) x = Cφ + 1 := by
        simp [Set.indicator, Hset, hxHigh]
      have hRval : {x : GKEK.Phase d | R ≤ GKEK.ham U x}.indicator
          (fun _ => (1 : ℝ)) x ≤ 1 := by
        by_cases hxR : R ≤ GKEK.ham U x <;>
          simp [Set.indicator, hxR]
      rw [hHval]
      linarith
    · have hxK : x ∉ Kf := by
        intro hxK
        exact hxHigh (le_of_lt (hKf_high hxK))
      have hxR : ¬ R ≤ GKEK.ham U x := by
        intro hxR
        exact hxHigh (le_trans (le_of_lt hRlam) hxR)
      have hopzero : |GKEK.adjOp U γ ε (fun z => f z.2) (0, x)| = 0 := by
        have hindK0 : Kf.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x = 0 := by
          simp [Set.indicator, hxK]
        have habs0 : |GKEK.adjOp U γ ε (fun z => f z.2) (0, x)| ≤ 0 := by
          calc
            _ ≤ Cφ * Kf.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x := hx
            _ = 0 := by rw [hindK0]; simp
        exact le_antisymm habs0 (abs_nonneg _)
      simp [φ, Hset, Set.indicator, hxHigh, hxR, hopzero]
  have hRightInt : Integrable (Hset.indicator (fun _ => (Cφ + 1))) μ := by
    rw [integrable_indicator_iff hHsetMeas]
    exact integrableOn_const hHsetFin.ne
  have hαUpperRaw : α ≤ (Cφ + 1) * (μ Hset).toReal := by
    have hmono := integral_mono_ae hφInt hRightInt hφDom
    have hformula : (∫ x, Hset.indicator (fun _ => (Cφ + 1)) x ∂μ) =
        (Cφ + 1) * (μ Hset).toReal := by
      rw [integral_indicator_const (Cφ + 1) hHsetMeas, Measure.real_def]
      simp [smul_eq_mul, mul_comm]
    dsimp [α]
    linarith [hmono, hformula]
  have hαUpper : α ≤ Cα * Real.exp (-lam / ε) := by
    calc
      α ≤ (Cφ + 1) * (μ Hset).toReal := hαUpperRaw
      _ ≤ (Cφ + 1) *
          (Real.exp (-lam / ε + lam / ε₀) * (GKEK.gibbsTotalMass U ε₀).toReal) :=
        mul_le_mul_of_nonneg_left htailReal (by linarith)
      _ = Cα * Real.exp (-lam / ε) := by
        dsimp [Cα]
        rw [Real.exp_add]
        ring
  have hRatioUpper :
      (2 * (eLpNorm φ 2 μ).toReal * Real.sqrt (GKEK.gibbsTotalMass U ε).toReal) / α ≤
        ((2 * (Cφ + 1) * (GKEK.gibbsTotalMass U ε₀).toReal) /
          (volume Khi).toReal) * Real.exp (Hhi / ε) := by
    have hdenPos : 0 < (volume Khi).toReal * Real.exp (-Hhi / ε) :=
      mul_pos hVolPos (Real.exp_pos _)
    have hnumPos : 0 ≤ 2 * (eLpNorm φ 2 μ).toReal *
        Real.sqrt (GKEK.gibbsTotalMass U ε).toReal := by positivity
    calc
      _ ≤ Cnorm / α := div_le_div_of_nonneg_right hnormProduct (le_of_lt hαpos)
      _ ≤ Cnorm / ((volume Khi).toReal * Real.exp (-Hhi / ε)) :=
        div_le_div_of_nonneg_left hCnorm hdenPos hαLower
      _ = ((2 * (Cφ + 1) * (GKEK.gibbsTotalMass U ε₀).toReal) /
            (volume Khi).toReal) * Real.exp (Hhi / ε) := by
        dsimp [Cnorm]
        have hExpMul : Real.exp (-Hhi / ε) * Real.exp (Hhi / ε) = 1 := by
          rw [← Real.exp_add]
          have hcancel : -Hhi / ε + Hhi / ε = 0 := by ring
          rw [hcancel]
          simp
        rw [div_eq_mul_inv, div_eq_mul_inv]
        field_simp [ne_of_gt hVolPos, ne_of_gt (Real.exp_pos (Hhi / ε))]
        rw [← Real.exp_add]
        rw [← Real.exp_zero]
        congr 1
        ring
  have hRatioNonneg : 0 ≤ (2 * (eLpNorm φ 2 μ).toReal *
      Real.sqrt (GKEK.gibbsTotalMass U ε).toReal) / α := by positivity
  have hLog : 1 + Real.log ((2 * (eLpNorm φ 2 μ).toReal *
      Real.sqrt (GKEK.gibbsTotalMass U ε).toReal) / α) ≤ Clog * (1 + ε⁻¹) := by
    by_cases hratio0 : (2 * (eLpNorm φ 2 μ).toReal *
        Real.sqrt (GKEK.gibbsTotalMass U ε).toReal) / α = 0
    · simp only [hratio0, Real.log_zero, add_zero]
      have hεinv : 0 ≤ ε⁻¹ := (inv_nonneg.mpr hε.le)
      have hfactor : 1 ≤ 1 + ε⁻¹ := by linarith
      calc
        1 ≤ 1 * (1 + ε⁻¹) := by nlinarith
        _ ≤ Clog * (1 + ε⁻¹) :=
          mul_le_mul_of_nonneg_right hClog (by linarith)
    · have hratioPos : 0 < (2 * (eLpNorm φ 2 μ).toReal *
          Real.sqrt (GKEK.gibbsTotalMass U ε).toReal) / α :=
        lt_of_le_of_ne hRatioNonneg (Ne.symm hratio0)
      have hA : 0 < (2 * (Cφ + 1) * (GKEK.gibbsTotalMass U ε₀).toReal) /
          (volume Khi).toReal := hA₀pos
      have hlogmono := Real.log_le_log hratioPos hRatioUpper
      have hlogEq : Real.log (((2 * (Cφ + 1) *
          (GKEK.gibbsTotalMass U ε₀).toReal) / (volume Khi).toReal) *
            Real.exp (Hhi / ε)) =
          Real.log ((2 * (Cφ + 1) * (GKEK.gibbsTotalMass U ε₀).toReal) /
            (volume Khi).toReal) + Hhi / ε := by
        rw [Real.log_mul (ne_of_gt hA) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
      have hεinv : 0 < ε⁻¹ := inv_pos.mpr hε
      have hlogA : Real.log ((2 * (Cφ + 1) *
          (GKEK.gibbsTotalMass U ε₀).toReal) / (volume Khi).toReal) ≤
          |Real.log ((2 * (Cφ + 1) *
            (GKEK.gibbsTotalMass U ε₀).toReal) / (volume Khi).toReal)| := le_abs_self _
      have hH : Hhi ≤ |Hhi| := le_abs_self _
      have hscale : |Hhi| / ε ≤ |Hhi| * (1 + ε⁻¹) := by
        have hεleInv : 1 ≤ ε⁻¹ :=
          (one_le_inv₀ hε).2 (hε₀ε.trans hε₀le)
        rw [div_eq_mul_inv]
        nlinarith [abs_nonneg Hhi, hεinv.le]
      have hHdiv : Hhi / ε ≤ |Hhi| / ε :=
        div_le_div_of_nonneg_right hH hε.le
      calc
        1 + Real.log ((2 * (eLpNorm φ 2 μ).toReal *
            Real.sqrt (GKEK.gibbsTotalMass U ε).toReal) / α) ≤
            1 + Real.log (((2 * (Cφ + 1) *
              (GKEK.gibbsTotalMass U ε₀).toReal) / (volume Khi).toReal) *
                Real.exp (Hhi / ε)) := by linarith
        _ = 1 + Real.log ((2 * (Cφ + 1) *
              (GKEK.gibbsTotalMass U ε₀).toReal) / (volume Khi).toReal) + Hhi / ε := by
                rw [hlogEq]
                ring
        _ ≤ Clog * (1 + ε⁻¹) := by
          dsimp [Clog]
          rw [div_eq_mul_inv]
          rw [div_eq_mul_inv] at hHdiv
          have hHbound : Hhi / ε ≤ |Hhi| * (1 + ε⁻¹) := hHdiv.trans hscale
          calc
            1 + Real.log ((2 * (Cφ + 1) * (GKEK.gibbsTotalMass U ε₀).toReal) /
                (volume Khi).toReal) + Hhi / ε ≤
                1 + |Real.log ((2 * (Cφ + 1) *
                  (GKEK.gibbsTotalMass U ε₀).toReal) / (volume Khi).toReal)| +
                    |Hhi| * (1 + ε⁻¹) := by linarith
            _ ≤ (1 + |Real.log ((2 * (Cφ + 1) *
                  (GKEK.gibbsTotalMass U ε₀).toReal) / (volume Khi).toReal)| + |Hhi|) *
                    (1 + ε⁻¹) := by
              nlinarith [mul_nonneg
                (abs_nonneg (Real.log ((2 * (Cφ + 1) *
                  (GKEK.gibbsTotalMass U ε₀).toReal) / (volume Khi).toReal))) hεinv.le]
  refine ⟨hφInt, hαpos, ?_, ?_, ?_⟩
  · exact hαUpper.trans (mul_le_mul_of_nonneg_right
      (show Cα ≤ C by dsimp [C]; exact le_max_left _ _) (Real.exp_nonneg _))
  · have hnormC : Cnorm ≤ C := by dsimp [C]; exact le_trans (le_max_left _ _) (le_max_right _ _)
    exact hnormProduct.trans hnormC
  · have hlogC : Clog ≤ C := by dsimp [C]; exact le_trans (le_max_right _ _) (le_max_right _ _)
    exact hLog.trans (mul_le_mul_of_nonneg_right hlogC (by positivity))

end GKEK.Internal.Wells

end
