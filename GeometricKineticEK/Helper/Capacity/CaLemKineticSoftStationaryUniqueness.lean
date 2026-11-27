/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionStationaryEnergy
public import GeometricKineticEK.Helper.Cauchy.CaLemPositionConstant
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticAdjointTransfer

/-! # Uniqueness for the stationary soft penalty equation -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Laplacian

set_option linter.style.haveILetI false

namespace GKEK.Internal.Capacity

private theorem kineticSoftStationary_fderivQSlice {d : ℕ} (g : GKEK.Phase d → ℝ)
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

private theorem kineticSoftStationary_fderivPSlice {d : ℕ} (g : GKEK.Phase d → ℝ)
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

private theorem kineticSoftStationary_phaseFDerivSplit {d : ℕ}
    (g : GKEK.Phase d → ℝ) (hg : ContDiff ℝ 1 g) (x : GKEK.Phase d)
    (q p : GKEK.Pos d) :
    fderiv ℝ g x (GKEK.Phase.mk q p) =
      inner ℝ q (GKEK.gradQ (fun z => g z.2) (0, x)) +
        inner ℝ p (GKEK.gradP (fun z => g z.2) (0, x)) := by
  have hsplit : GKEK.Phase.mk q 0 + GKEK.Phase.mk 0 p = GKEK.Phase.mk q p := by
    apply WithLp.ofLp_injective
    change (q, 0) + (0, p) = (q, p)
    simp
  have hqInner : inner ℝ q (GKEK.gradQ (fun z => g z.2) (0, x)) =
      fderiv ℝ (fun y : GKEK.Pos d => g (GKEK.Phase.mk y x.p)) x.q q := by
    change inner ℝ q (gradient (fun y : GKEK.Pos d => g (GKEK.Phase.mk y x.p)) x.q) = _
    rw [real_inner_comm]
    exact inner_gradient_left
  have hpInner : inner ℝ p (GKEK.gradP (fun z => g z.2) (0, x)) =
      fderiv ℝ (fun y : GKEK.Pos d => g (GKEK.Phase.mk x.q y)) x.p p := by
    change inner ℝ p (gradient (fun y : GKEK.Pos d => g (GKEK.Phase.mk x.q y)) x.p) = _
    rw [real_inner_comm]
    exact inner_gradient_left
  calc
    fderiv ℝ g x (GKEK.Phase.mk q p) =
        fderiv ℝ g x (GKEK.Phase.mk q 0) + fderiv ℝ g x (GKEK.Phase.mk 0 p) := by
          rw [← hsplit, map_add]
    _ = fderiv ℝ (fun y : GKEK.Pos d => g (GKEK.Phase.mk y x.p)) x.q q +
        fderiv ℝ (fun y : GKEK.Pos d => g (GKEK.Phase.mk x.q y)) x.p p := by
          rw [kineticSoftStationary_fderivQSlice g hg x q,
            kineticSoftStationary_fderivPSlice g hg x p]
    _ = inner ℝ q (GKEK.gradQ (fun z => g z.2) (0, x)) +
        inner ℝ p (GKEK.gradP (fun z => g z.2) (0, x)) := by
          rw [← hqInner, ← hpInner]

private theorem kineticSoftStationary_gradQ_eq {d : ℕ} (g : GKEK.Phase d → ℝ)
    (hg : ContDiff ℝ ∞ g) (x : GKEK.Phase d) :
    GKEK.gradQ (fun z => g z.2) (0, x) = GKEK.Phase.q (gradient g x) := by
  have hinner (q : GKEK.Pos d) :
      inner ℝ q (GKEK.gradQ (fun z => g z.2) (0, x)) =
        inner ℝ (GKEK.Phase.q (gradient g x)) q := by
    have hsplit := kineticSoftStationary_phaseFDerivSplit g
      (hg.of_le (by norm_num)) x q 0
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

private theorem kineticSoftStationary_gradP_eq {d : ℕ} (g : GKEK.Phase d → ℝ)
    (hg : ContDiff ℝ ∞ g) (x : GKEK.Phase d) :
    GKEK.gradP (fun z => g z.2) (0, x) = GKEK.Phase.p (gradient g x) := by
  have hinner (p : GKEK.Pos d) :
      inner ℝ p (GKEK.gradP (fun z => g z.2) (0, x)) =
        inner ℝ (GKEK.Phase.p (gradient g x)) p := by
    have hsplit := kineticSoftStationary_phaseFDerivSplit g
      (hg.of_le (by norm_num)) x 0 p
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

private theorem kineticSoftStationary_lapPSum {d : ℕ} (g : GKEK.Phase d → ℝ)
    (hg : ContDiff ℝ 2 g) (x : GKEK.Phase d) :
    GKEK.lapP (fun z => g z.2) (0, x) =
      ∑ i : Fin d, iteratedFDeriv ℝ 2 g x
        ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
          GKEK.Phase.mk 0 (EuclideanSpace.single i 1)] := by
  classical
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  let s : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
    e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))
  let c : GKEK.Phase d := GKEK.Phase.mk x.q 0
  let gc : GKEK.Phase d → ℝ := fun z => g (c + z)
  let slice : GKEK.Pos d → ℝ := fun p => gc (s p)
  have hs (p : GKEK.Pos d) : s p = GKEK.Phase.mk 0 p := by
    simp [s, e, GKEK.Phase.mk]
  have hgc : ContDiff ℝ 2 gc := hg.comp (by fun_prop)
  have hslice : (fun p : GKEK.Pos d => g (GKEK.Phase.mk x.q p)) = slice := by
    funext p
    change g (GKEK.Phase.mk x.q p) = g (c + s p)
    congr 1
    rw [hs]
    apply WithLp.ofLp_injective
    simp [c, GKEK.Phase.mk, ← WithLp.toLp_add]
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
    fin_cases j <;> simp [hs]
  simp only [EuclideanSpace.basisFun_apply] at hcomp
  rw [hcomp, iteratedFDeriv_comp_add_left]
  congr 2
  simp only [GKEK.Phase.mk, hs, c, s]
  rw [← WithLp.toLp_add]
  simp only [Prod.mk_add_mk, zero_add, add_zero]
  change WithLp.toLp 2 (WithLp.ofLp x) = x
  exact WithLp.toLp_ofLp 2 x

private theorem kineticSoftStationary_phaseDifferentialData {d : ℕ}
    (g : GKEK.Phase d → ℝ) (hg : GKEK.IsPhaseTest g) :
    let Q : GKEK.Phase d → GKEK.Pos d := fun x => GKEK.gradQ (fun z => g z.2) (0, x)
    let P : GKEK.Phase d → GKEK.Pos d := fun x => GKEK.gradP (fun z => g z.2) (0, x)
    let D : GKEK.Phase d → ℝ := fun x => GKEK.lapP (fun z => g z.2) (0, x)
    (Continuous Q ∧ Function.support Q ⊆ tsupport g) ∧
      (Continuous P ∧ Function.support P ⊆ tsupport g) ∧
      (Continuous D ∧ Function.support D ⊆ tsupport g) := by
  dsimp only
  let Q : GKEK.Phase d → GKEK.Pos d := fun x => GKEK.gradQ (fun z => g z.2) (0, x)
  let P : GKEK.Phase d → GKEK.Pos d := fun x => GKEK.gradP (fun z => g z.2) (0, x)
  let D : GKEK.Phase d → ℝ := fun x => GKEK.lapP (fun z => g z.2) (0, x)
  have hgrad : Continuous (gradient g) := by
    change Continuous ((InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm ∘ fderiv ℝ g)
    exact (InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm.continuous.comp
      (hg.1.continuous_fderiv (by norm_num))
  have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (fun x : GKEK.Phase d =>
      (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d) x).1)
    exact continuous_fst.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (fun x : GKEK.Phase d =>
      (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d) x).2)
    exact continuous_snd.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hQeq : ∀ x, Q x = GKEK.Phase.q (gradient g x) := by
    intro x
    exact kineticSoftStationary_gradQ_eq g hg.1 x
  have hPeq : ∀ x, P x = GKEK.Phase.p (gradient g x) := by
    intro x
    exact kineticSoftStationary_gradP_eq g hg.1 x
  have hQcont : Continuous Q := by
    have heq : Q = fun x => GKEK.Phase.q (gradient g x) := funext hQeq
    rw [heq]
    exact hq.comp hgrad
  have hPcont : Continuous P := by
    have heq : P = fun x => GKEK.Phase.p (gradient g x) := funext hPeq
    rw [heq]
    exact hp.comp hgrad
  have hDformula : D = fun x => ∑ i : Fin d, iteratedFDeriv ℝ 2 g x
      ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
        GKEK.Phase.mk 0 (EuclideanSpace.single i 1)] := by
    funext x
    exact kineticSoftStationary_lapPSum g (hg.1.of_le (by norm_num)) x
  have hiter : Continuous (iteratedFDeriv ℝ 2 g) :=
    hg.1.continuous_iteratedFDeriv (by norm_num)
  have hterm (i : Fin d) : Continuous (fun x : GKEK.Phase d =>
      iteratedFDeriv ℝ 2 g x
        ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
          GKEK.Phase.mk 0 (EuclideanSpace.single i 1)]) := by
    let v : Fin 2 → GKEK.Phase d :=
      ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
        GKEK.Phase.mk 0 (EuclideanSpace.single i 1)]
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => GKEK.Phase d) ℝ v).continuous).comp
      hiter
  have hDcont : Continuous D := by
    rw [hDformula]
    have hsum : ∀ s : Finset (Fin d), Continuous (fun x : GKEK.Phase d =>
        ∑ i ∈ s, iteratedFDeriv ℝ 2 g x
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
  have hQsupport : Function.support Q ⊆ tsupport g := by
    intro x hx
    by_contra hxg
    have hloc : g =ᶠ[𝓝 x] (fun _ : GKEK.Phase d => 0) :=
      notMem_tsupport_iff_eventuallyEq.mp hxg
    have hderiv : fderiv ℝ g x = 0 := by
      rw [hloc.fderiv_eq]
      simp
    have hgrad0 : gradient g x = 0 := by
      change (InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm (fderiv ℝ g x) = 0
      rw [hderiv]
      simp
    have hQzero : Q x = 0 := by simp [hQeq x, hgrad0, GKEK.Phase.q]
    exact (Function.mem_support.mp hx) hQzero
  have hPsupport : Function.support P ⊆ tsupport g := by
    intro x hx
    by_contra hxg
    have hloc : g =ᶠ[𝓝 x] (fun _ : GKEK.Phase d => 0) :=
      notMem_tsupport_iff_eventuallyEq.mp hxg
    have hderiv : fderiv ℝ g x = 0 := by
      rw [hloc.fderiv_eq]
      simp
    have hgrad0 : gradient g x = 0 := by
      change (InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm (fderiv ℝ g x) = 0
      rw [hderiv]
      simp
    have hPzero : P x = 0 := by simp [hPeq x, hgrad0, GKEK.Phase.p]
    exact (Function.mem_support.mp hx) hPzero
  have hDsupport : Function.support D ⊆ tsupport g := by
    intro x hx
    by_contra hxg
    have hloc : g =ᶠ[𝓝 x] (fun _ : GKEK.Phase d => 0) :=
      notMem_tsupport_iff_eventuallyEq.mp hxg
    let slice : GKEK.Pos d → ℝ := fun p => g (GKEK.Phase.mk x.q p)
    have hsliceCont : ContinuousAt (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) x.p := by
      let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
      change ContinuousAt (fun p => e.symm (x.q, p)) x.p
      have hecont : ContinuousAt e.symm (x.q, x.p) := e.symm.continuous.continuousAt
      exact hecont.comp (continuousAt_const.prodMk continuousAt_id)
    have hslice : slice =ᶠ[𝓝 x.p] (fun _ : GKEK.Pos d => 0) := by
      filter_upwards [hloc.comp_tendsto hsliceCont.tendsto] with p hp
      simpa [slice] using hp
    have hDzero : D x = 0 := by
      have h := InnerProductSpace.laplacian_congr_nhds hslice
      have hval := h.self_of_nhds
      simpa [D, GKEK.lapP, slice] using hval
    exact (Function.mem_support.mp hx) hDzero
  exact ⟨⟨hQcont, hQsupport⟩, ⟨hPcont, hPsupport⟩, ⟨hDcont, hDsupport⟩⟩

private theorem kineticSoftStationary_operatorData {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (direction : GKEK.KineticOperatorDirection)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    let O := GKEK.phaseLebesgueAdjointFor direction U γ ε φ
    StronglyMeasurable O ∧ Function.support O ⊆ tsupport φ ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖O x‖ ≤ B := by
  classical
  let K : Set (GKEK.Phase d) := tsupport φ
  let Q : GKEK.Phase d → GKEK.Pos d :=
    fun x => GKEK.gradQ (fun z => φ z.2) (0, x)
  let P : GKEK.Phase d → GKEK.Pos d :=
    fun x => GKEK.gradP (fun z => φ z.2) (0, x)
  let L : GKEK.Phase d → ℝ := fun x => GKEK.lapP (fun z => φ z.2) (0, x)
  have hK : IsCompact K := by
    simpa [K, HasCompactSupport] using hφ.2
  have hdata := kineticSoftStationary_phaseDifferentialData φ hφ
  have hQc : Continuous Q := hdata.1.1
  have hPc : Continuous P := hdata.2.1.1
  have hLc : Continuous L := hdata.2.2.1
  have hφc : Continuous φ := hφ.1.continuous
  have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (fun x : GKEK.Phase d =>
      (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d) x).1)
    exact continuous_fst.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (fun x : GKEK.Phase d =>
      (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d) x).2)
    exact continuous_snd.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hKq : IsCompact (GKEK.Phase.q '' K) := hK.image hq
  have hgradMeas : Measurable (gradient U) := by
    change Measurable (fun q : GKEK.Pos d =>
      (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm (fderiv ℝ U q))
    exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.continuous.measurable.comp
      (measurable_fderiv ℝ U)
  obtain ⟨δ, hδ, hδuniv⟩ := hKq.exists_cthickening_subset_open isOpen_univ
    (Set.subset_univ _)
  let K₀ : Set (GKEK.Pos d) := Metric.cthickening δ (GKEK.Phase.q '' K)
  have hK₀ : IsCompact K₀ := hKq.cthickening
  obtain ⟨Lip, hLip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK₀
    ((hUlip.locallyLipschitzOn).mono hδuniv)
  have hgrad : ∀ q ∈ GKEK.Phase.q '' K, ‖gradient U q‖ ≤ (Lip : ℝ) := by
    intro q hqK
    have hqInterior : q ∈ interior K₀ := by
      apply Metric.thickening_subset_interior_cthickening
      apply Metric.mem_thickening_iff.mpr
      exact ⟨q, hqK, by simpa using hδ⟩
    have hLInterior : LipschitzOnWith Lip U (interior K₀) := hLip.mono interior_subset
    have hderiv := norm_fderiv_le_of_lipschitzOn ℝ
      (isOpen_interior.mem_nhds hqInterior) hLInterior
    calc
      ‖gradient U q‖ = ‖fderiv ℝ U q‖ := by
        rw [gradient]
        exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.norm_map _
      _ ≤ (Lip : ℝ) := hderiv
  have hM : 0 ≤ (Lip : ℝ) := Lip.2
  let M : ℝ := Lip
  obtain ⟨bP, hbP⟩ := hK.exists_bound_of_continuousOn hp.continuousOn
  obtain ⟨bQ, hbQ⟩ := hK.exists_bound_of_continuousOn hQc.continuousOn
  obtain ⟨bPc, hbPc⟩ := hK.exists_bound_of_continuousOn hPc.continuousOn
  obtain ⟨bL, hbL⟩ := hK.exists_bound_of_continuousOn hLc.continuousOn
  obtain ⟨bφ, hbφ⟩ := hK.exists_bound_of_continuousOn hφc.continuousOn
  let BP : ℝ := max bP 0
  let BQ : ℝ := max bQ 0
  let BPC : ℝ := max bPc 0
  let BL : ℝ := max bL 0
  let Bφ : ℝ := max bφ 0
  let B : ℝ := BP * BQ + (M + |γ| * BP) * BPC + |γ * (d : ℝ)| * Bφ +
    |γ * ε| * BL
  have hBP : 0 ≤ BP := le_max_right _ _
  have hBQ : 0 ≤ BQ := le_max_right _ _
  have hBPC : 0 ≤ BPC := le_max_right _ _
  have hBL : 0 ≤ BL := le_max_right _ _
  have hBφ : 0 ≤ Bφ := le_max_right _ _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hpBound : ∀ x ∈ K, ‖x.p‖ ≤ BP := by
    intro x hx
    exact (hbP x hx).trans (le_max_left _ _)
  have hQBound : ∀ x ∈ K, ‖Q x‖ ≤ BQ := by
    intro x hx
    exact (hbQ x hx).trans (le_max_left _ _)
  have hPCBound : ∀ x ∈ K, ‖P x‖ ≤ BPC := by
    intro x hx
    exact (hbPc x hx).trans (le_max_left _ _)
  have hLBound : ∀ x ∈ K, ‖L x‖ ≤ BL := by
    intro x hx
    exact (hbL x hx).trans (le_max_left _ _)
  have hφBound : ∀ x ∈ K, ‖φ x‖ ≤ Bφ := by
    intro x hx
    exact (hbφ x hx).trans (le_max_left _ _)
  have hOmeas : Measurable (GKEK.phaseLebesgueAdjointFor direction U γ ε φ) := by
    have hgrad : Measurable (fun x : GKEK.Phase d => gradient U x.q) :=
      hgradMeas.comp hq.measurable
    have hqmeas : Measurable (fun x : GKEK.Phase d => x.q) := hq.measurable
    have hpmeas : Measurable (fun x : GKEK.Phase d => x.p) := hp.measurable
    have hQmeas : Measurable Q := hQc.measurable
    have hPmeas : Measurable P := hPc.measurable
    have hLmeas : Measurable L := hLc.measurable
    have hφmeas : Measurable φ := hφc.measurable
    cases direction with
    | forward =>
        change Measurable (fun x => -inner ℝ x.p (Q x) +
          inner ℝ (gradient U x.q + γ • x.p) (P x) +
          γ * (d : ℝ) * φ x + γ * ε * L x)
        fun_prop
    | adjoint =>
        change Measurable (fun x => inner ℝ x.p (Q x) -
          inner ℝ (gradient U x.q - γ • x.p) (P x) +
          γ * (d : ℝ) * φ x + γ * ε * L x)
        fun_prop
  have hOcompactBound : ∀ x ∈ K,
      ‖GKEK.phaseLebesgueAdjointFor direction U γ ε φ x‖ ≤ B := by
    intro x hx
    have hgradx : ‖gradient U x.q‖ ≤ M := by
      exact hgrad x.q ⟨x, hx, rfl⟩
    have htrans : ‖gradient U x.q + γ • x.p‖ ≤ M + |γ| * BP := by
      calc
        ‖gradient U x.q + γ • x.p‖ ≤ ‖gradient U x.q‖ + ‖γ • x.p‖ := norm_add_le _ _
        _ = ‖gradient U x.q‖ + |γ| * ‖x.p‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ M + |γ| * BP := add_le_add hgradx (mul_le_mul_of_nonneg_left
          (hpBound x hx) (abs_nonneg γ))
    have htrans' : ‖gradient U x.q - γ • x.p‖ ≤ M + |γ| * BP := by
      calc
        ‖gradient U x.q - γ • x.p‖ ≤ ‖gradient U x.q‖ + ‖γ • x.p‖ := norm_sub_le _ _
        _ = ‖gradient U x.q‖ + |γ| * ‖x.p‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ M + |γ| * BP := add_le_add hgradx (mul_le_mul_of_nonneg_left
          (hpBound x hx) (abs_nonneg γ))
    have hfirst : ‖inner ℝ x.p (Q x)‖ ≤ BP * BQ := by
      calc
        ‖inner ℝ x.p (Q x)‖ ≤ ‖x.p‖ * ‖Q x‖ := norm_inner_le_norm _ _
        _ ≤ BP * BQ := mul_le_mul (hpBound x hx) (hQBound x hx)
          (norm_nonneg _) hBP
    have hsecond : ‖inner ℝ (gradient U x.q + γ • x.p) (P x)‖ ≤
        (M + |γ| * BP) * BPC := by
      calc
        ‖inner ℝ (gradient U x.q + γ • x.p) (P x)‖ ≤
            ‖gradient U x.q + γ • x.p‖ * ‖P x‖ := norm_inner_le_norm _ _
        _ ≤ (M + |γ| * BP) * BPC := mul_le_mul htrans (hPCBound x hx)
          (norm_nonneg _) (by positivity)
    have hsecond' : ‖inner ℝ (gradient U x.q - γ • x.p) (P x)‖ ≤
        (M + |γ| * BP) * BPC := by
      calc
        ‖inner ℝ (gradient U x.q - γ • x.p) (P x)‖ ≤
            ‖gradient U x.q - γ • x.p‖ * ‖P x‖ := norm_inner_le_norm _ _
        _ ≤ (M + |γ| * BP) * BPC := mul_le_mul htrans' (hPCBound x hx)
          (norm_nonneg _) (by positivity)
    have hthird : ‖γ * (d : ℝ) * φ x‖ ≤ |γ * (d : ℝ)| * Bφ := by
      calc
        ‖γ * (d : ℝ) * φ x‖ = |γ * (d : ℝ)| * ‖φ x‖ := by
          rw [norm_mul, Real.norm_eq_abs]
        _ ≤ |γ * (d : ℝ)| * Bφ := mul_le_mul_of_nonneg_left (hφBound x hx) (abs_nonneg _)
    have hfourth : ‖γ * ε * L x‖ ≤ |γ * ε| * BL := by
      calc
        ‖γ * ε * L x‖ = |γ * ε| * ‖L x‖ := by rw [norm_mul, Real.norm_eq_abs]
        _ ≤ |γ * ε| * BL := mul_le_mul_of_nonneg_left (hLBound x hx) (abs_nonneg _)
    cases direction with
    | forward =>
        change ‖-inner ℝ x.p (Q x) + inner ℝ (gradient U x.q + γ • x.p) (P x) +
          γ * (d : ℝ) * φ x + γ * ε * L x‖ ≤ B
        calc
          _ ≤ ‖-inner ℝ x.p (Q x) + inner ℝ (gradient U x.q + γ • x.p) (P x) +
              γ * (d : ℝ) * φ x‖ + ‖γ * ε * L x‖ := norm_add_le _ _
          _ ≤ (BP * BQ + (M + |γ| * BP) * BPC + |γ * (d : ℝ)| * Bφ) +
              |γ * ε| * BL := by
                apply add_le_add
                · calc
                    ‖-inner ℝ x.p (Q x) + inner ℝ (gradient U x.q + γ • x.p) (P x) +
                        γ * (d : ℝ) * φ x‖ ≤
                        ‖-inner ℝ x.p (Q x) + inner ℝ (gradient U x.q + γ • x.p) (P x)‖ +
                          ‖γ * (d : ℝ) * φ x‖ := norm_add_le _ _
                    _ ≤ (BP * BQ + (M + |γ| * BP) * BPC) +
                        |γ * (d : ℝ)| * Bφ := by
                          apply add_le_add
                          · calc
                              ‖-inner ℝ x.p (Q x) + inner ℝ (gradient U x.q + γ • x.p) (P x)‖ ≤
                                  ‖-inner ℝ x.p (Q x)‖ +
                                    ‖inner ℝ (gradient U x.q + γ • x.p) (P x)‖ := norm_add_le _ _
                              _ ≤ BP * BQ + (M + |γ| * BP) * BPC :=
                                add_le_add (by simpa using hfirst) hsecond
                          · exact hthird
                · exact hfourth
          _ = B := by dsimp [B]
    | adjoint =>
        change ‖inner ℝ x.p (Q x) - inner ℝ (gradient U x.q - γ • x.p) (P x) +
          γ * (d : ℝ) * φ x + γ * ε * L x‖ ≤ B
        calc
          _ ≤ ‖inner ℝ x.p (Q x) - inner ℝ (gradient U x.q - γ • x.p) (P x) +
              γ * (d : ℝ) * φ x‖ + ‖γ * ε * L x‖ := norm_add_le _ _
          _ ≤ (BP * BQ + (M + |γ| * BP) * BPC + |γ * (d : ℝ)| * Bφ) +
              |γ * ε| * BL := by
                apply add_le_add
                · calc
                    ‖inner ℝ x.p (Q x) - inner ℝ (gradient U x.q - γ • x.p) (P x) +
                        γ * (d : ℝ) * φ x‖ ≤
                        ‖inner ℝ x.p (Q x) - inner ℝ (gradient U x.q - γ • x.p) (P x)‖ +
                          ‖γ * (d : ℝ) * φ x‖ := norm_add_le _ _
                    _ ≤ (BP * BQ + (M + |γ| * BP) * BPC) +
                        |γ * (d : ℝ)| * Bφ := by
                          apply add_le_add
                          · calc
                              ‖inner ℝ x.p (Q x) - inner ℝ (gradient U x.q - γ • x.p) (P x)‖ ≤
                                  ‖inner ℝ x.p (Q x)‖ +
                                    ‖inner ℝ (gradient U x.q - γ • x.p) (P x)‖ := norm_sub_le _ _
                              _ ≤ BP * BQ + (M + |γ| * BP) * BPC :=
                                add_le_add hfirst hsecond'
                          · exact hthird
                · exact hfourth
          _ = B := by dsimp [B]
  have hOzero : ∀ x, x ∉ K → GKEK.phaseLebesgueAdjointFor direction U γ ε φ x = 0 := by
    intro x hx
    by_contra hne
    have hQzero : Q x = 0 := by
      by_contra hz
      exact hx (hdata.1.2 (by simpa [Function.mem_support] using hz))
    have hPzero : P x = 0 := by
      by_contra hz
      exact hx (hdata.2.1.2 (by simpa [Function.mem_support] using hz))
    have hLzero : L x = 0 := by
      by_contra hz
      exact hx (hdata.2.2.2 (by simpa [Function.mem_support] using hz))
    have hφzero : φ x = 0 := by
      by_contra hz
      exact hx (subset_tsupport φ (by simpa [Function.mem_support] using hz))
    have hzero : GKEK.phaseLebesgueAdjointFor direction U γ ε φ x = 0 := by
      cases direction <;>
        simp [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
          GKEK.spatialLebesgueAdjoint, GKEK.spatialLebesgueAdjointOfAdjOp,
          Q, P, L, hQzero, hPzero, hLzero, hφzero]
    exact hne hzero
  have hOall : ∀ x, ‖GKEK.phaseLebesgueAdjointFor direction U γ ε φ x‖ ≤ B := by
    intro x
    by_cases hx : x ∈ K
    · exact hOcompactBound x hx
    · simp [hOzero x hx, hB]
  dsimp
  refine ⟨hOmeas.stronglyMeasurable, ?_, B, hB, hOall⟩
  intro x hx
  by_contra hxK
  have hzero := hOzero x hxK
  exact (Function.mem_support.mp hx) hzero

private theorem kineticSoftStationary_integrableMul {d : ℕ}
    (f g : GKEK.Phase d → ℝ)
    (hf : LocallyIntegrableOn f (Set.univ : Set (GKEK.Phase d)) volume)
    (hg : StronglyMeasurable g) (K : Set (GKEK.Phase d)) (hK : IsCompact K)
    (hsupp : Function.support g ⊆ K) (B : ℝ) (hB : ∀ x, ‖g x‖ ≤ B) :
    Integrable (fun x => f x * g x) volume := by
  classical
  have hfK : Integrable f (volume.restrict K) :=
    hf.integrableOn_compact_subset (Set.subset_univ K) hK
  have hgK : AEStronglyMeasurable g (volume.restrict K) := hg.aestronglyMeasurable
  have hfgKsm : AEStronglyMeasurable (fun x => f x * g x) (volume.restrict K) :=
    hfK.aestronglyMeasurable.mul hgK
  have hmajor : Integrable (fun x => max B 0 * ‖f x‖) (volume.restrict K) :=
    hfK.norm.const_mul (max B 0)
  have hfgK : Integrable (fun x => f x * g x) (volume.restrict K) := by
    refine Integrable.mono' hmajor hfgKsm ?_
    filter_upwards with x
    calc
      ‖f x * g x‖ = ‖f x‖ * ‖g x‖ := norm_mul _ _
      _ ≤ ‖f x‖ * max B 0 :=
        mul_le_mul_of_nonneg_left (le_trans (hB x) (le_max_left B 0)) (norm_nonneg _)
      _ = max B 0 * ‖f x‖ := by ring
  have hfgOn : IntegrableOn (fun x => f x * g x) K volume := hfgK
  have hfg : Integrable (K.indicator (fun x => f x * g x)) volume :=
    hfgOn.integrable_indicator hK.measurableSet
  have hind : K.indicator (fun x => f x * g x) = fun x => f x * g x := by
    funext x
    by_cases hx : x ∈ K
    · simp [hx]
    · have hgx : g x = 0 := by
        by_contra hne
        exact hx (hsupp (by simpa [Function.mem_support] using hne))
      simp [hx, hgx]
  rw [← hind]
  exact hfg

private theorem kineticSoftStationary_subtractEquation {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (direction : GKEK.KineticOperatorDirection)
    (h₁ h₂ r₁ r₂ : GKEK.Phase d → ℝ)
    (heq₁ : GKEK.WeakNegativeGeneratorEquationOn direction Set.univ U γ ε h₁ r₁)
    (heq₂ : GKEK.WeakNegativeGeneratorEquationOn direction Set.univ U γ ε h₂ r₂) :
    GKEK.WeakNegativeGeneratorEquationOn direction Set.univ U γ ε
      (fun x => h₁ x - h₂ x) (fun x => r₁ x - r₂ x) := by
  rcases heq₁ with ⟨hopen, h₁loc, r₁loc, heq₁⟩
  rcases heq₂ with ⟨_hopen₂, h₂loc, r₂loc, heq₂⟩
  refine ⟨hopen, h₁loc.sub h₂loc, r₁loc.sub r₂loc, ?_⟩
  intro φ hφ hφsupp
  let O : GKEK.Phase d → ℝ := GKEK.phaseLebesgueAdjointFor direction U γ ε φ
  let K : Set (GKEK.Phase d) := tsupport φ
  have hK : IsCompact K := by simpa [K, HasCompactSupport] using hφ.2
  obtain ⟨hOsm, hOsupp, B, hB, hObound⟩ :=
    kineticSoftStationary_operatorData U hUlip γ ε hγ hε direction φ hφ
  have hminus : StronglyMeasurable (fun x => -O x) := hOsm.neg
  have hminussupp : Function.support (fun x => -O x) ⊆ K := by
    intro x hx
    apply hOsupp
    simpa [Function.mem_support] using hx
  have hminusbound : ∀ x, ‖-O x‖ ≤ B := by
    intro x
    simpa using hObound x
  have hφsm : StronglyMeasurable φ := hφ.1.continuous.stronglyMeasurable
  have hφsuppK : Function.support φ ⊆ K := subset_tsupport φ
  obtain ⟨bφ, hbφ⟩ := hK.exists_bound_of_continuousOn hφ.1.continuous.continuousOn
  let Bφ : ℝ := max bφ 0
  have hBφ : 0 ≤ Bφ := le_max_right _ _
  have hφbound : ∀ x, ‖φ x‖ ≤ Bφ := by
    intro x
    by_cases hx : x ∈ K
    · exact (hbφ x hx).trans (le_max_left _ _)
    · have hzero : φ x = 0 := by
        by_contra hne
        exact hx (subset_tsupport φ (by simpa [Function.mem_support] using hne))
      simp [hzero, Bφ, hBφ]
  have h₁op : Integrable (fun x => h₁ x * (-O x)) volume :=
    kineticSoftStationary_integrableMul h₁ (fun x => -O x) h₁loc hminus K hK
      hminussupp B hminusbound
  have h₂op : Integrable (fun x => h₂ x * (-O x)) volume :=
    kineticSoftStationary_integrableMul h₂ (fun x => -O x) h₂loc hminus K hK
      hminussupp B hminusbound
  have h₁src : Integrable (fun x => r₁ x * φ x) volume :=
    kineticSoftStationary_integrableMul r₁ φ r₁loc hφsm K hK hφsuppK Bφ hφbound
  have h₂src : Integrable (fun x => r₂ x * φ x) volume :=
    kineticSoftStationary_integrableMul r₂ φ r₂loc hφsm K hK hφsuppK Bφ hφbound
  have heq₁' : (∫ x, h₁ x * (-O x) ∂volume) = ∫ x, r₁ x * φ x ∂volume := by
    simpa [O, GKEK.phaseLebesgueAdjointFor] using heq₁ φ hφ hφsupp
  have heq₂' : (∫ x, h₂ x * (-O x) ∂volume) = ∫ x, r₂ x * φ x ∂volume := by
    simpa [O, GKEK.phaseLebesgueAdjointFor] using heq₂ φ hφ hφsupp
  have hglobal :
      (∫ x, (h₁ x - h₂ x) * (-O x) ∂volume) =
        ∫ x, (r₁ x - r₂ x) * φ x ∂volume := by
   calc
    ∫ x, (h₁ x - h₂ x) * (-O x) ∂volume =
      ∫ x, (h₁ x * (-O x) - h₂ x * (-O x)) ∂volume := by
        apply integral_congr_ae
        filter_upwards with x
        ring
    _ = (∫ x, h₁ x * (-O x) ∂volume) - ∫ x, h₂ x * (-O x) ∂volume :=
      integral_sub h₁op h₂op
    _ = (∫ x, r₁ x * φ x ∂volume) - ∫ x, r₂ x * φ x ∂volume := by rw [heq₁', heq₂']
    _ = ∫ x, (r₁ x - r₂ x) * φ x ∂volume := by
        symm
        calc
          ∫ x, (r₁ x - r₂ x) * φ x ∂volume =
              ∫ x, (r₁ x * φ x - r₂ x * φ x) ∂volume := by
                apply integral_congr_ae
                filter_upwards with x
                ring
          _ = (∫ x, r₁ x * φ x ∂volume) - ∫ x, r₂ x * φ x ∂volume :=
            integral_sub h₁src h₂src
  simpa using hglobal

private theorem kineticSoftStationary_boundedMemLp {d : ℕ}
    (f : GKEK.Phase d → ℝ)
    (hf : LocallyIntegrableOn f (Set.univ : Set (GKEK.Phase d)) volume)
    (C : ℝ) (hC : ∀ x, |f x| ≤ C) : MemLp f (⊤ : ℝ≥0∞) volume := by
  have hmeas : AEStronglyMeasurable f volume :=
    (locallyIntegrableOn_univ.mp hf).aestronglyMeasurable
  apply memLp_top_of_bound hmeas |C|
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact (hC x).trans (le_abs_self C)

private theorem kineticSoftStationary_phaseGaussianIntegrable {d : ℕ} {b : ℝ}
    (hb : 0 < b) :
    Integrable (fun x : GKEK.Phase d => Real.exp (-b * ‖x‖ ^ 2)) := by
  apply Integrable.of_integral_ne_zero
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _).ne'

private theorem kineticSoftStationary_hamContinuous {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hLip : LocallyLipschitz U) : Continuous (GKEK.ham U) := by
  have hU : Continuous U := hLip.continuous
  have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).1)
    fun_prop
  have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).2)
    fun_prop
  unfold GKEK.ham
  fun_prop

private theorem kineticSoftStationary_gibbsDensityIntegrable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U) :
    Integrable (fun x : GKEK.Phase d => GKEK.gibbsDensity U ε x) := by
  rcases hConf with ⟨c, C, hc, hC, hboundU⟩
  let a : ℝ := min c (1 / 2)
  have ha : 0 < a := by
    dsimp [a]
    exact lt_min hc (by norm_num)
  have hhamLower (x : GKEK.Phase d) :
      a * ‖x‖ ^ 2 - C ≤ GKEK.ham U x := by
    have hnorm : ‖x‖ ^ 2 = ‖x.q‖ ^ 2 + ‖x.p‖ ^ 2 := by
      simpa [GKEK.Phase.q, GKEK.Phase.p] using (WithLp.prod_norm_sq_eq_of_L2 x)
    rw [hnorm]
    dsimp [GKEK.ham, a]
    nlinarith [hboundU x.q,
      mul_nonneg (sub_nonneg.mpr (min_le_left c (1 / 2))) (sq_nonneg ‖x.q‖),
      mul_nonneg (sub_nonneg.mpr (min_le_right c (1 / 2))) (sq_nonneg ‖x.p‖)]
  have hgaussian :
      Integrable (fun x : GKEK.Phase d => Real.exp (-(a / ε) * ‖x‖ ^ 2)) :=
    kineticSoftStationary_phaseGaussianIntegrable (div_pos ha hε)
  have hmajor : Integrable (fun x : GKEK.Phase d =>
      Real.exp (C / ε) * Real.exp (-(a / ε) * ‖x‖ ^ 2)) :=
    hgaussian.const_mul (Real.exp (C / ε))
  have hdensity : AEStronglyMeasurable
      (fun x : GKEK.Phase d => GKEK.gibbsDensity U ε x) := by
    have hcont : Continuous (fun x : GKEK.Phase d => GKEK.gibbsDensity U ε x) := by
      unfold GKEK.gibbsDensity
      exact Real.continuous_exp.comp
        ((kineticSoftStationary_hamContinuous U hLip).neg.div_const ε)
    exact hcont.aestronglyMeasurable
  refine hmajor.mono' hdensity (ae_of_all _ fun x => ?_)
  change |Real.exp (-GKEK.ham U x / ε)| ≤ _
  rw [abs_of_nonneg (Real.exp_nonneg _)]
  have hquot := div_le_div_of_nonneg_right (hhamLower x) (le_of_lt hε)
  have hexp : -GKEK.ham U x / ε ≤ C / ε + (-(a / ε)) * ‖x‖ ^ 2 := by
    calc
      -GKEK.ham U x / ε = -(GKEK.ham U x / ε) := by ring
      _ ≤ -((a * ‖x‖ ^ 2 - C) / ε) := neg_le_neg hquot
      _ = C / ε + (-(a / ε)) * ‖x‖ ^ 2 := by ring
  calc
    Real.exp (-GKEK.ham U x / ε) ≤
        Real.exp (C / ε + (-(a / ε)) * ‖x‖ ^ 2) := Real.exp_le_exp.mpr hexp
    _ = Real.exp (C / ε) * Real.exp (-(a / ε) * ‖x‖ ^ 2) := by rw [Real.exp_add]

private theorem kineticSoftStationary_gibbsFinite {d : ℕ} (U : GKEK.Pos d → ℝ)
    (ε : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U) :
    GKEK.gibbsTotalMass U ε < ⊤ := by
  have hmass : GKEK.gibbsTotalMass U ε =
      ∫⁻ x : GKEK.Phase d, ENNReal.ofReal (GKEK.gibbsDensity U ε x) := by
    simp [GKEK.gibbsTotalMass, GKEK.gibbs, GKEK.gibbsDensity]
  rw [hmass]
  exact (kineticSoftStationary_gibbsDensityIntegrable U ε hε hLip hConf).lintegral_lt_top

private theorem kineticSoftStationary_forwardZero {d : ℕ}
    (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε k : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hk : 0 < k)
    (S Ω : Set (GKEK.Phase d)) (hSopen : IsOpen S)
    (hΩopen : IsOpen Ω) (hΩne : Ω.Nonempty) (hΩS : Ω ⊆ S)
    (w r : GKEK.Phase d → ℝ)
    (heq : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε w r)
    (hr : ∀ x, r x = -k * S.indicator (fun _ => (1 : ℝ)) x * w x)
    (hbounded : ∃ C : ℝ, ∀ x, |w x| ≤ C) :
    w =ᵐ[volume] (fun _ => (0 : ℝ)) := by
  rcases hUconf with ⟨c, hc, Cconf, hCconf, hconf⟩
  let hconf' : GKEK.Internal.Cauchy.QuadraticallyConfined U :=
    ⟨c, Cconf, hc, hCconf, hconf⟩
  rcases hbounded with ⟨Cbound, hbound⟩
  have hboundw : ∀ x, |w x| ≤ |Cbound| := by
    intro x
    exact (hbound x).trans (le_abs_self Cbound)
  have hwLp : MemLp w (⊤ : ℝ≥0∞) volume :=
    kineticSoftStationary_boundedMemLp w heq.2.1 |Cbound| hboundw
  have hrBound : ∀ x, |r x| ≤ k * |Cbound| := by
    intro x
    have hind : |S.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x| ≤ 1 := by
      by_cases hx : x ∈ S <;> simp [Set.indicator, hx]
    rw [hr x, abs_mul, abs_mul, abs_neg]
    calc
      |k| * |S.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x| * |w x| ≤
        |k| * 1 * |w x| := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hind (abs_nonneg k)) (abs_nonneg (w x))
      _ ≤ |k| * 1 * |Cbound| := by
          exact mul_le_mul_of_nonneg_left (hboundw x) (by positivity)
      _ = k * |Cbound| := by rw [abs_of_pos hk]; ring
  have hrLp : MemLp r (⊤ : ℝ≥0∞) volume :=
    kineticSoftStationary_boundedMemLp r heq.2.2.1 (k * |Cbound|) hrBound
  have hbounded' :
      EssentiallyBoundedOn volume Set.univ w ∧
        EssentiallyBoundedOn volume Set.univ r := by
    constructor
    · simpa [EssentiallyBoundedOn] using hwLp
    · simpa [EssentiallyBoundedOn] using hrLp
  obtain ⟨G, hG, hGmem, henergy⟩ :=
    GKEK.Internal.Cauchy.pdeKineticEvolutionStationaryEnergy
      hd U γ ε hγ hε hUlip hU0 hconf' w r heq hbounded'
  let μ : Measure (GKEK.Phase d) := GKEK.gibbs U ε
  have hμfinite : μ Set.univ < ⊤ := by
    simpa [μ, GKEK.gibbsTotalMass] using
      kineticSoftStationary_gibbsFinite U ε hε hUlip hconf'
  letI instCapacityKineticSoftStationaryGibbsFinite : IsFiniteMeasure μ := ⟨hμfinite⟩
  have hμle : μ ≤ volume := by
    change GKEK.gibbs U ε ≤ volume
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
            simpa using ENNReal.ofReal_le_ofReal hexp
      _ = volume := by simp
  have hwμ : MemLp w (⊤ : ℝ≥0∞) μ := hwLp.mono_measure hμle
  have hrμ : MemLp r (⊤ : ℝ≥0∞) μ := hrLp.mono_measure hμle
  have hwrLp : MemLp (fun x => w x * r x) (⊤ : ℝ≥0∞) μ :=
    MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) hwμ hrμ
  have hwrInt : Integrable (fun x => w x * r x) μ :=
    memLp_one_iff_integrable.mp (hwrLp.mono_exponent (by norm_num))
  have hw2 : MemLp w (2 : ℝ≥0∞) μ := hwμ.mono_exponent (by norm_num)
  have hw2sq : Integrable (fun x => w x ^ 2) μ := hw2.integrable_sq
  have hI : Measurable (S.indicator (fun _ : GKEK.Phase d => (1 : ℝ))) :=
    measurable_const.indicator hSopen.measurableSet
  have hpenSM : AEStronglyMeasurable
      (fun x => S.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x * w x ^ 2) μ :=
    hI.aestronglyMeasurable.mul hw2sq.aestronglyMeasurable
  have hpenMajor : Integrable (fun x => ‖w x ^ 2‖) μ := hw2sq.norm
  have hpenInt : Integrable
      (fun x => S.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x * w x ^ 2) μ := by
    refine Integrable.mono' hpenMajor hpenSM ?_
    filter_upwards with x
    have hind : ‖S.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x‖ ≤ 1 := by
      by_cases hx : x ∈ S <;> simp [Set.indicator, hx]
    calc
      ‖S.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x * w x ^ 2‖ =
          ‖S.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x‖ * ‖w x ^ 2‖ := norm_mul _ _
      _ ≤ 1 * ‖w x ^ 2‖ := mul_le_mul_of_nonneg_right hind (norm_nonneg _)
      _ = ‖w x ^ 2‖ := one_mul _
  have hpenNonneg : 0 ≤ᵐ[μ]
      fun x => S.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x * w x ^ 2 := by
    filter_upwards with x
    by_cases hx : x ∈ S <;> simp [Set.indicator, hx, sq_nonneg]
  have henergyNonneg : 0 ≤ᵐ[μ] fun x => ‖G x‖ ^ 2 :=
    ae_of_all _ fun x => sq_nonneg _
  have hpoint : ∀ x, r x * w x =
      -k * (S.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x * w x ^ 2) := by
    intro x
    rw [hr x]
    ring
  have hrel : (∫ x, r x * w x ∂μ) =
      -k * ∫ x, S.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x * w x ^ 2 ∂μ := by
    calc
      _ = ∫ x, -k *
          (S.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x * w x ^ 2) ∂μ := by
            apply integral_congr_ae
            filter_upwards with x
            rw [hpoint x]
      _ = _ := by rw [integral_const_mul]
  have hE : 0 ≤ ∫ x, ‖G x‖ ^ 2 ∂μ := integral_nonneg_of_ae henergyNonneg
  have hP : 0 ≤ ∫ x,
      S.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x * w x ^ 2 ∂μ :=
    integral_nonneg_of_ae hpenNonneg
  have henergy' : γ * ε * ∫ x, ‖G x‖ ^ 2 ∂μ =
      -k * ∫ x, S.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x * w x ^ 2 ∂μ := by
    rw [henergy, hrel]
  have hE0 : (∫ x, ‖G x‖ ^ 2 ∂μ) = 0 := by
    have hγε : 0 < γ * ε := mul_pos hγ hε
    nlinarith
  have hP0 : (∫ x, S.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x * w x ^ 2 ∂μ) = 0 := by
    have hkp : -k * (∫ x, S.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x * w x ^ 2 ∂μ) = 0 := by
      simpa [hE0] using henergy'
    nlinarith
  have hpenZero : (fun x => S.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x * w x ^ 2) =ᵐ[μ]
      (fun _ => 0) :=
    (integral_eq_zero_iff_of_nonneg_ae hpenNonneg hpenInt).mp hP0
  have hGZero : (fun x => ‖G x‖ ^ 2) =ᵐ[μ] (fun _ => 0) := by
    have hGsqInt : Integrable (fun x => ‖G x‖ ^ 2) μ := by
      simpa [μ] using hGmem.integrable_norm_pow (p := 2) (by norm_num)
    exact (integral_eq_zero_iff_of_nonneg_ae henergyNonneg hGsqInt).mp hE0
  have hGzeroμ : ∀ᵐ x ∂μ, G x = 0 := by
    filter_upwards [hGZero] with x hx
    have hn : ‖G x‖ = 0 := by nlinarith [norm_nonneg (G x)]
    exact norm_eq_zero.mp hn
  have hpenzeroμ : ∀ᵐ x ∂μ, x ∈ S → w x = 0 := by
    filter_upwards [hpenZero] with x hx
    intro hxS
    have hsq : w x ^ 2 = 0 := by
      simpa [Set.indicator, hxS] using hx
    nlinarith [sq_nonneg (w x)]
  let ρ : GKEK.Phase d → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)
  have hρ : Measurable ρ := by
    have hUcont : Continuous U := hUlip.continuous
    have hqcont : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
      change Continuous (fun x : GKEK.Phase d =>
        (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d) x).1)
      exact continuous_fst.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous
    have hpcont : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
      change Continuous (fun x : GKEK.Phase d =>
        (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d) x).2)
      exact continuous_snd.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous
    have hham : Continuous (GKEK.ham U) := by
      unfold GKEK.ham
      fun_prop
    change Measurable (fun x => ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)))
    exact ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (hham.measurable.neg.div_const ε))
  have hρne : ∀ x, ρ x ≠ 0 := by
    intro x
    apply ne_of_gt
    change 0 < ENNReal.ofReal (GKEK.gibbsDensity U ε x)
    exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hpenzeroVol : ∀ᵐ x ∂volume, x ∈ S → w x = 0 := by
    change ∀ᵐ x ∂volume.withDensity ρ, x ∈ S → w x = 0 at hpenzeroμ
    rw [ae_withDensity_iff hρ] at hpenzeroμ
    filter_upwards [hpenzeroμ] with x hx
    exact hx (hρne x)
  have hGzeroVol : G =ᵐ[volume] (fun _ => (0 : GKEK.Pos d)) := by
    change ∀ᵐ x ∂volume, G x = 0
    change ∀ᵐ x ∂volume.withDensity ρ, G x = 0 at hGzeroμ
    rw [ae_withDensity_iff hρ] at hGzeroμ
    filter_upwards [hGzeroμ] with x hx
    exact hx (hρne x)
  have hrzeroVol : ∀ᵐ x ∂volume, r x = 0 := by
    filter_upwards [hpenzeroVol] with x hx
    by_cases hxS : x ∈ S
    · rw [hr x]
      simp [Set.indicator, hxS, hx hxS]
    · rw [hr x]
      simp [Set.indicator, hxS]
  have hzeroEq : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε w
      (fun _ => 0) := by
    refine ⟨isOpen_univ, heq.2.1, locallyIntegrableOn_const 0, ?_⟩
    intro φ hφ hφsupp
    calc
      ∫ x in Set.univ, w x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume =
          ∫ x in Set.univ, r x * φ x ∂volume := heq.2.2.2 φ hφ hφsupp
      _ = ∫ x in Set.univ, (0 : ℝ) * φ x ∂volume := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_of_ae hrzeroVol] with x hx
          simp [hx]
  rcases hG with ⟨hGopen, hGsm, hwLocalLp, hGLocalLp, hGibp⟩
  have hgrad0 : GKEK.Internal.Cauchy.HasWeakMomentumDerivativeL1On Set.univ w
      (fun _ => 0) := by
    refine ⟨heq.2.1, locallyIntegrableOn_const 0, ?_⟩
    intro φ hφ hφsupp i
    have hIBP := hGibp φ hφ hφsupp i
    calc
      ∫ x, w x * GKEK.phaseMomentumPartial φ i x ∂volume =
          -∫ x, G x i * φ x ∂volume := by simpa using hIBP
      _ = -∫ x, (0 : GKEK.Pos d) i * φ x ∂volume := by
          congr 1
          apply integral_congr_ae
          filter_upwards [hGzeroVol] with x hx
          simp [hx]
  have hstat : GKEK.WeakNegativeGeneratorEquationOn .forward
      {x : GKEK.Phase d | x.p ∈ (Set.univ : Set (GKEK.Pos d))} U γ ε w (fun _ => 0) := by
    simpa using hzeroEq
  obtain ⟨a, hconst⟩ := GKEK.Internal.Cauchy.positionConstant U γ ε hγ hε hUlip
    Set.univ isOpen_univ Set.univ_nonempty w heq.2.1 hgrad0 .forward hstat
  have hczero : a = 0 := by
    by_contra hne
    have hnot : ∀ᵐ x ∂volume, x ∉ Ω := by
      filter_upwards [hconst, hpenzeroVol] with x hc hp
      intro hxΩ
      have hxS : x ∈ S := hΩS hxΩ
      have hxzero : w x = 0 := hp hxS
      exact hne (hc.symm.trans hxzero)
    rw [ae_iff] at hnot
    have hΩzero : volume Ω = 0 := by simpa using hnot
    exact (ne_of_gt (hΩopen.measure_pos volume hΩne)) hΩzero
  filter_upwards [hconst] with x hx
  simpa [hczero] using hx

private def kineticSoftStationaryReflectionLinIso (d : ℕ) :
    GKEK.Phase d ≃ₗᵢ[ℝ] GKEK.Phase d :=
  LinearIsometryEquiv.withLpProdCongr 2
    (LinearIsometryEquiv.refl ℝ (GKEK.Pos d)) (LinearIsometryEquiv.neg ℝ)

private theorem kineticSoftStationaryReflectionLinIso_apply {d : ℕ}
    (x : GKEK.Phase d) :
    kineticSoftStationaryReflectionLinIso d x = GKEK.momentumReflection x := by
  unfold kineticSoftStationaryReflectionLinIso
  rw [LinearIsometryEquiv.withLpProdCongr_apply]
  rfl

/-- The stationary uniqueness step in the proof of Lemma (ca:lem:kinetic-soft): the difference of
two bounded stationary solutions with the prescribed soft penalty has zero momentum gradient,
vanishes on the penalty region, and is zero Gibbs almost everywhere. -/
theorem kineticSoftStationaryUniqueness {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε k : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hk : 0 < k)
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (_hAB : Disjoint A.1 B.1) (direction : GKEK.KineticOperatorDirection)
    (h₁ h₂ : GKEK.Phase d → ℝ) (r₁ r₂ : GKEK.Phase d → ℝ)
    (heq₁ : GKEK.WeakNegativeGeneratorEquationOn direction Set.univ U γ ε h₁ r₁)
    (heq₂ : GKEK.WeakNegativeGeneratorEquationOn direction Set.univ U γ ε h₂ r₂)
    (hr : ∀ x, r₁ x - r₂ x =
      -k * (interior (A.1 ∪ B.1)).indicator (fun _ => (1 : ℝ)) x * (h₁ x - h₂ x))
    (hbounded : ∃ C : ℝ, ∀ x, |h₁ x| ≤ C ∧ |h₂ x| ≤ C) :
    ∃ Gdiff : GKEK.Phase d → GKEK.Pos d,
      GKEK.HasWeakMomentumGradientOn Set.univ (fun x => h₁ x - h₂ x) Gdiff ∧
      MemLp Gdiff (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧
      Gdiff =ᵐ[volume] (fun _ => (0 : GKEK.Pos d)) ∧
      (∀ᵐ x ∂GKEK.gibbs U ε,
        x ∈ interior (A.1 ∪ B.1) → h₁ x = h₂ x) ∧
      h₁ =ᵐ[GKEK.gibbs U ε] h₂ := by
  classical
  let w : GKEK.Phase d → ℝ := fun x => h₁ x - h₂ x
  let r : GKEK.Phase d → ℝ := fun x => r₁ x - r₂ x
  let S : Set (GKEK.Phase d) := interior (A.1 ∪ B.1)
  have hweq := kineticSoftStationary_subtractEquation U hUlip γ ε hγ hε
    direction h₁ h₂ r₁ r₂ heq₁ heq₂
  have hwr : ∀ x, r x = -k * S.indicator (fun _ => (1 : ℝ)) x * w x := by
    intro x
    exact hr x
  rcases A.2 with ⟨Ω, hΩ, hAeq⟩
  have hΩopen : IsOpen Ω := hΩ.2.2.isOpen
  have hΩne : Ω.Nonempty := hΩ.2.1.nonempty
  have hΩA : Ω ⊆ A.1 := by
    rw [hAeq]
    exact subset_closure
  have hΩintA : Ω ⊆ interior A.1 := hΩopen.subset_interior_iff.mpr hΩA
  have hΩS : Ω ⊆ S := by
    exact hΩintA.trans (interior_mono (Set.subset_union_left))
  have hSopen : IsOpen S := isOpen_interior
  rcases hbounded with ⟨Cbound, hbound⟩
  have hboundw : ∀ x, |w x| ≤ 2 * |Cbound| := by
    intro x
    calc
      |w x| ≤ |h₁ x| + |h₂ x| := abs_sub _ _
      _ ≤ |Cbound| + |Cbound| := add_le_add
        ((hbound x).1.trans (le_abs_self Cbound))
        ((hbound x).2.trans (le_abs_self Cbound))
      _ = 2 * |Cbound| := by ring
  have hvolzero : w =ᵐ[volume] (fun _ => (0 : ℝ)) := by
    cases direction with
    | forward =>
        exact kineticSoftStationary_forwardZero hd U hUlip hU0 hUconf γ ε k
          hγ hε hk S Ω hSopen hΩopen hΩne hΩS w r hweq hwr
          ⟨2 * |Cbound|, hboundw⟩
    | adjoint =>
        let R : GKEK.Phase d → GKEK.Phase d := GKEK.momentumReflection
        let SR : Set (GKEK.Phase d) := R ⁻¹' S
        let ΩR : Set (GKEK.Phase d) := R ⁻¹' Ω
        let wR : GKEK.Phase d → ℝ := fun x => w (R x)
        let rR : GKEK.Phase d → ℝ := fun x => r (R x)
        have hRcont : Continuous R :=
          (kineticSoftStationaryReflectionLinIso d).continuous.congr
            (kineticSoftStationaryReflectionLinIso_apply)
        have hRinvol : ∀ x, R (R x) = x := by
          intro x
          apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
          apply Prod.ext
          · simp [R, GKEK.momentumReflection, GKEK.Phase.mk,
              GKEK.Phase.q, GKEK.Phase.p]
          · simp [R, GKEK.momentumReflection, GKEK.Phase.mk,
              GKEK.Phase.q, GKEK.Phase.p]
        have hRimage : R '' (Set.univ : Set (GKEK.Phase d)) = Set.univ := by
          ext x
          constructor
          · intro _
            simp
          · intro _
            exact ⟨R x, Set.mem_univ _, hRinvol x⟩
        have hUloc : LocallyLipschitzOn (GKEK.projQ (Set.univ : Set (GKEK.Phase d))) U := by
          simpa [GKEK.projQ] using hUlip.locallyLipschitzOn
        let σ0 : GKEK.SignedRadonMeasureOn (Set.univ : Set (GKEK.Phase d)) :=
          ⟨0, 0, Measure.Regular.zero, Measure.Regular.zero, Measure.MutuallySingular.zero_left⟩
        obtain ⟨σR, _pairing, _signedEq, _ineq, hweakTransfer⟩ :=
          (GKEK.Internal.Cauchy.kineticAdjointTransfer hd U γ ε hγ hε).2.1
            Set.univ isOpen_univ hUloc σ0
        have hweqR : GKEK.WeakNegativeGeneratorEquationOn .adjoint (R '' Set.univ)
            U γ ε (fun x => wR (R x)) (fun x => rR (R x)) := by
          rw [hRimage]
          simpa [w, r, wR, rR, hRinvol] using hweq
        have hforwardR : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε wR rR :=
          (hweakTransfer wR rR).mpr hweqR
        have hSRopen : IsOpen SR := hSopen.preimage hRcont
        have hΩRopen : IsOpen ΩR := hΩopen.preimage hRcont
        have hΩRne : ΩR.Nonempty := by
          rcases hΩne with ⟨x, hx⟩
          exact ⟨R x, by simpa [ΩR, R, hRinvol x] using hx⟩
        have hΩRS : ΩR ⊆ SR := by
          intro x hx
          change R x ∈ Ω at hx
          change R x ∈ S
          exact hΩS hx
        have hwrR : ∀ x, rR x = -k * SR.indicator (fun _ => (1 : ℝ)) x * wR x := by
          intro x
          have hI : S.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) (R x) =
              SR.indicator (fun _ => (1 : ℝ)) x := by
            by_cases hx : x ∈ SR
            · have hxS : R x ∈ S := by simpa [SR] using hx
              simp [Set.indicator, hx, hxS]
            · have hxS : R x ∉ S := by simpa [SR] using hx
              simp [Set.indicator, hx, hxS]
          change r (R x) = -k * SR.indicator (fun _ => (1 : ℝ)) x * w (R x)
          rw [hwr (R x), hI]
        have hboundwR : ∀ x, |wR x| ≤ 2 * |Cbound| := by
          intro x
          exact hboundw (R x)
        have hzeroR := kineticSoftStationary_forwardZero hd U hUlip hU0 hUconf γ ε k
          hγ hε hk
          SR ΩR hSRopen hΩRopen hΩRne hΩRS wR rR hforwardR hwrR
          ⟨2 * |Cbound|, hboundwR⟩
        have hRvolPres : MeasurePreserving R volume volume := by
          have h := LinearIsometryEquiv.measurePreserving
            (kineticSoftStationaryReflectionLinIso d)
          convert h using 1
          exact funext kineticSoftStationaryReflectionLinIso_apply
        have hzeroRcomp := hRvolPres.quasiMeasurePreserving.ae_eq_comp hzeroR
        have hzeroRcomp' : ∀ᵐ x ∂volume, wR (R x) = 0 := by
          filter_upwards [hzeroRcomp] with x hx
          simpa using hx
        filter_upwards [hzeroRcomp'] with x hx
        change w (R (R x)) = 0 at hx
        rw [hRinvol x] at hx
        exact hx
  have hGibbsAC : GKEK.gibbs U ε ≪ volume := by
    rw [GKEK.gibbs]
    exact withDensity_absolutelyContinuous volume _
  have hGibbsEq : h₁ =ᵐ[GKEK.gibbs U ε] h₂ := by
    have hwμ : ∀ᵐ x ∂GKEK.gibbs U ε, w x = 0 := hGibbsAC hvolzero
    filter_upwards [hwμ] with x hx
    exact sub_eq_zero.mp (by simpa [w] using hx)
  let Gdiff : GKEK.Phase d → GKEK.Pos d := fun _ => 0
  have hGdiff : GKEK.HasWeakMomentumGradientOn Set.univ w Gdiff := by
    refine ⟨isOpen_univ, aestronglyMeasurable_const, ?_, ?_, ?_⟩
    · intro K hK hKU
      have hzero : MemLp (fun _ : GKEK.Phase d => (0 : ℝ))
          (2 : ℝ≥0∞) (volume.restrict K) := MemLp.zero
      have heqK : (fun _ : GKEK.Phase d => (0 : ℝ)) =ᵐ[volume.restrict K] w := by
        filter_upwards [ae_restrict_of_ae hvolzero] with x hx
        simp [hx]
      exact (memLp_congr_ae heqK).1 hzero
    · intro K hK hKU
      exact MemLp.zero
    · intro φ hφ hφsupp i
      calc
        ∫ x in Set.univ, w x * GKEK.phaseMomentumPartial φ i x ∂volume =
            ∫ x in Set.univ, (0 : ℝ) := by
              apply integral_congr_ae
              filter_upwards [ae_restrict_of_ae hvolzero] with x hx
              simp [hx]
        _ = -∫ x in Set.univ, Gdiff x i * φ x ∂volume := by simp [Gdiff]
  refine ⟨Gdiff, hGdiff, MemLp.zero, ?_, ?_, hGibbsEq⟩
  · exact Filter.Eventually.of_forall fun _ => by simp [Gdiff]
  · filter_upwards [hGibbsEq] with x hx
    intro _
    exact hx

end GKEK.Internal.Capacity

end
