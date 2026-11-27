/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
public import GeometricKineticEK.Helper.Assembly.Defs

import GeometricKineticEK.Helper.Capacity.CaEqKineticEquilibrium
import GeometricKineticEK.Helper.Capacity.CaEqKineticWeakCapacity
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.Calculus.Gradient

/-! # C² extension of the weak-capacity identities

The c2 tests step in the proof of Lemma (ca:lem:kinetic-weak-capacity). A compactly supported C²
phase test is mollified in one common compact set; convergence of derivatives through order two
controls the kinetic operators and the finite measure pairings. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff Laplacian

namespace GKEK.Internal.Capacity

private theorem kineticWeakCapacityC2Approximation {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseC2Test φ) :
    ∃ ψ : ℕ → GKEK.Phase d → ℝ, ∃ K : Set (GKEK.Phase d),
      IsCompact K ∧ tsupport φ ⊆ K ∧
      (∀ n, GKEK.IsPhaseTest (ψ n) ∧ tsupport (ψ n) ⊆ K) ∧
      ∀ m : ℕ, m ≤ 2 → ∀ δ : ℝ, 0 < δ →
        ∀ᶠ n in atTop, ∀ x,
          ‖iteratedFDeriv ℝ m (ψ n) x - iteratedFDeriv ℝ m φ x‖ < δ := by
  obtain ⟨ψ, K₀, hK₀, -, hψ, hconv⟩ :=
    hφ.1.exists_contDiff_hasCompactSupport_tendstoUniformly_iteratedFDeriv
      hφ.2 isOpen_univ (subset_univ _)
  let K := K₀ ∪ tsupport φ
  refine ⟨ψ, K, hK₀.union hφ.2.isCompact, subset_union_right, ?_, ?_⟩
  · intro n
    exact ⟨⟨(hψ n).1,
        (hK₀.of_isClosed_subset (isClosed_tsupport _) (hψ n).2)⟩,
      (hψ n).2.trans subset_union_left⟩
  · intro m hm δ hδ
    have hm' : (m : ℕ∞) ≤ (2 : ℕ∞) := by exact_mod_cast hm
    have h := (Metric.tendstoUniformly_iff.mp (hconv m hm')) δ hδ
    filter_upwards [h] with n hn x
    simpa only [dist_eq_norm, dist_comm, norm_sub_rev] using hn x

private def kineticWeakCapacityC2QInclusion {d : ℕ} :
    GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (GKEK.Pos d) (GKEK.Pos d))

private def kineticWeakCapacityC2PInclusion {d : ℕ} :
    GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))

private theorem kineticWeakCapacityC2QInclusion_apply {d : ℕ} (q : GKEK.Pos d) :
    kineticWeakCapacityC2QInclusion q = GKEK.Phase.mk q 0 := by
  simp [kineticWeakCapacityC2QInclusion, GKEK.Phase.mk]

private theorem kineticWeakCapacityC2PInclusion_apply {d : ℕ} (p : GKEK.Pos d) :
    kineticWeakCapacityC2PInclusion p = GKEK.Phase.mk 0 p := by
  simp [kineticWeakCapacityC2PInclusion, GKEK.Phase.mk]

private theorem kineticWeakCapacityC2_fderiv_qSlice {d : ℕ}
    (f : GKEK.Phase d → ℝ) (hf : ContDiff ℝ 1 f) (x : GKEK.Phase d)
    (q : GKEK.Pos d) :
    fderiv ℝ f x (GKEK.Phase.mk q 0) =
      fderiv ℝ (fun y : GKEK.Pos d => f (GKEK.Phase.mk y x.p)) x.q q := by
  let iQ := kineticWeakCapacityC2QInclusion (d := d)
  let F : GKEK.Pos d → GKEK.Phase d := fun y => GKEK.Phase.mk y x.p
  have hiQ (y : GKEK.Pos d) : iQ y = GKEK.Phase.mk y 0 :=
    kineticWeakCapacityC2QInclusion_apply y
  have hFeq : F = fun y => iQ y + GKEK.Phase.mk 0 x.p := by
    funext y
    rw [hiQ]
    apply WithLp.ofLp_injective
    change (y, x.p) = (y, 0) + (0, x.p)
    simp
  have hF : HasFDerivAt F iQ x.q := by
    rw [hFeq]
    exact iQ.hasFDerivAt.add_const (GKEK.Phase.mk 0 x.p)
  have hx : GKEK.Phase.mk x.q x.p = x := by
    apply WithLp.ofLp_injective
    rfl
  have hcomp := hf.differentiable (by norm_num) |>.differentiableAt.hasFDerivAt.comp x.q hF
  have hderiv := congrArg (fun L : GKEK.Pos d →L[ℝ] ℝ => L q) hcomp.fderiv
  simpa [F, Function.comp_def, hx, hiQ, ContinuousLinearMap.comp_apply] using hderiv.symm

private theorem kineticWeakCapacityC2_fderiv_pSlice {d : ℕ}
    (f : GKEK.Phase d → ℝ) (hf : ContDiff ℝ 1 f) (x : GKEK.Phase d)
    (p : GKEK.Pos d) :
    fderiv ℝ f x (GKEK.Phase.mk 0 p) =
      fderiv ℝ (fun y : GKEK.Pos d => f (GKEK.Phase.mk x.q y)) x.p p := by
  let iP := kineticWeakCapacityC2PInclusion (d := d)
  let F : GKEK.Pos d → GKEK.Phase d := fun y => GKEK.Phase.mk x.q y
  have hiP (y : GKEK.Pos d) : iP y = GKEK.Phase.mk 0 y :=
    kineticWeakCapacityC2PInclusion_apply y
  have hFeq : F = fun y => iP y + GKEK.Phase.mk x.q 0 := by
    funext y
    rw [hiP]
    apply WithLp.ofLp_injective
    change (x.q, y) = (0, y) + (x.q, 0)
    simp
  have hF : HasFDerivAt F iP x.p := by
    rw [hFeq]
    exact iP.hasFDerivAt.add_const (GKEK.Phase.mk x.q 0)
  have hx : GKEK.Phase.mk x.q x.p = x := by
    apply WithLp.ofLp_injective
    rfl
  have hcomp := hf.differentiable (by norm_num) |>.differentiableAt.hasFDerivAt.comp x.p hF
  have hderiv := congrArg (fun L : GKEK.Pos d →L[ℝ] ℝ => L p) hcomp.fderiv
  simpa [F, Function.comp_def, hx, hiP, ContinuousLinearMap.comp_apply] using hderiv.symm

private theorem kineticWeakCapacityC2_phaseFDerivSplit {d : ℕ}
    (f : GKEK.Phase d → ℝ) (hf : ContDiff ℝ 1 f) (x : GKEK.Phase d)
    (q p : GKEK.Pos d) :
    fderiv ℝ f x (GKEK.Phase.mk q p) =
      inner ℝ q (GKEK.gradQ (fun z => f z.2) (0, x)) +
        inner ℝ p (GKEK.gradP (fun z => f z.2) (0, x)) := by
  have hq : GKEK.Phase.mk q 0 + GKEK.Phase.mk 0 p = GKEK.Phase.mk q p := by
    apply WithLp.ofLp_injective
    change (q, 0) + (0, p) = (q, p)
    simp
  have hqInner : inner ℝ q (GKEK.gradQ (fun z => f z.2) (0, x)) =
      fderiv ℝ (fun y : GKEK.Pos d => f (GKEK.Phase.mk y x.p)) x.q q := by
    change inner ℝ q (gradient (fun y => f (GKEK.Phase.mk y x.p)) x.q) = _
    rw [real_inner_comm]
    exact inner_gradient_left
  have hpInner : inner ℝ p (GKEK.gradP (fun z => f z.2) (0, x)) =
      fderiv ℝ (fun y : GKEK.Pos d => f (GKEK.Phase.mk x.q y)) x.p p := by
    change inner ℝ p (gradient (fun y => f (GKEK.Phase.mk x.q y)) x.p) = _
    rw [real_inner_comm]
    exact inner_gradient_left
  calc
    fderiv ℝ f x (GKEK.Phase.mk q p) =
        fderiv ℝ f x (GKEK.Phase.mk q 0) + fderiv ℝ f x (GKEK.Phase.mk 0 p) := by
          rw [← hq, map_add]
    _ = fderiv ℝ (fun y : GKEK.Pos d => f (GKEK.Phase.mk y x.p)) x.q q +
        fderiv ℝ (fun y : GKEK.Pos d => f (GKEK.Phase.mk x.q y)) x.p p := by
          rw [kineticWeakCapacityC2_fderiv_qSlice f hf x q,
            kineticWeakCapacityC2_fderiv_pSlice f hf x p]
    _ = inner ℝ q (GKEK.gradQ (fun z => f z.2) (0, x)) +
        inner ℝ p (GKEK.gradP (fun z => f z.2) (0, x)) := by
          rw [← hqInner, ← hpInner]

private theorem kineticWeakCapacityC2_lapP_trace {d : ℕ}
    (f : GKEK.Phase d → ℝ) (hf : ContDiff ℝ 2 f) (x : GKEK.Phase d) :
    GKEK.lapP (fun z => f z.2) (0, x) =
      ∑ i : Fin d, iteratedFDeriv ℝ 2 f x
        ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
          GKEK.Phase.mk 0 (EuclideanSpace.single i 1)] := by
  classical
  let s := kineticWeakCapacityC2PInclusion (d := d)
  let c : GKEK.Phase d := GKEK.Phase.mk x.q 0
  let gc : GKEK.Phase d → ℝ := fun z => f (c + z)
  let slice : GKEK.Pos d → ℝ := fun p => gc (s p)
  have hgc : ContDiff ℝ 2 gc := hf.comp (by fun_prop)
  have hslice : (fun p : GKEK.Pos d => f (GKEK.Phase.mk x.q p)) = slice := by
    funext p
    change f (GKEK.Phase.mk x.q p) = f (c + s p)
    congr 1
    simp [c, s, kineticWeakCapacityC2PInclusion_apply, GKEK.Phase.mk, ← WithLp.toLp_add]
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
  simp only [GKEK.Phase.mk, kineticWeakCapacityC2PInclusion_apply, c, s]
  rw [← WithLp.toLp_add]
  have hdecomp : (WithLp.ofLp x : GKEK.Pos d × GKEK.Pos d) =
      (x.q, 0) + (0, x.p) := by
    ext <;> simp [GKEK.Phase.q, GKEK.Phase.p]
  rw [← hdecomp]

private theorem kineticWeakCapacityC2_gradientBoundOnCompact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    {K : Set (GKEK.Phase d)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖gradient U x.q‖ ≤ C := by
  let Q : Set (GKEK.Pos d) := GKEK.Phase.q '' K
  have hQcompact : IsCompact Q :=
    hK.image (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d))
  obtain ⟨δ, hδ, -⟩ := hQcompact.exists_cthickening_subset_open isOpen_univ
    (by intro q hq; trivial)
  let Qext : Set (GKEK.Pos d) := Metric.cthickening δ Q
  have hQextCompact : IsCompact Qext := hQcompact.cthickening
  obtain ⟨C, hULip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    hQextCompact (hUlip.locallyLipschitzOn (s := Qext))
  refine ⟨C, C.2, ?_⟩
  intro x hx
  have hqx : x.q ∈ Q := ⟨x, hx, rfl⟩
  have hqInterior : x.q ∈ interior Qext := by
    apply Metric.thickening_subset_interior_cthickening
    apply Metric.mem_thickening_iff.mpr
    refine ⟨x.q, hqx, ?_⟩
    simpa using hδ
  have hULipInterior : LipschitzOnWith C U (interior Qext) :=
    hULip.mono interior_subset
  have hderiv := norm_fderiv_le_of_lipschitzOn ℝ
    (isOpen_interior.mem_nhds hqInterior) hULipInterior
  calc
    ‖gradient U x.q‖ = ‖fderiv ℝ U x.q‖ := by
      rw [gradient]
      exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.norm_map _
    _ ≤ C := hderiv

private theorem kineticWeakCapacityC2_lapP_bound {d : ℕ}
    (f : GKEK.Phase d → ℝ) (hf : ContDiff ℝ 2 f) (x : GKEK.Phase d) :
    ‖GKEK.lapP (fun z => f z.2) (0, x)‖ ≤
      (d : ℝ) * ‖iteratedFDeriv ℝ 2 f x‖ := by
  classical
  rw [kineticWeakCapacityC2_lapP_trace f hf x]
  calc
    ‖∑ i : Fin d, iteratedFDeriv ℝ 2 f x
        ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
          GKEK.Phase.mk 0 (EuclideanSpace.single i 1)]‖ ≤
        ∑ i : Fin d, ‖iteratedFDeriv ℝ 2 f x
          ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
            GKEK.Phase.mk 0 (EuclideanSpace.single i 1)]‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, ‖iteratedFDeriv ℝ 2 f x‖ := by
      apply Finset.sum_le_sum
      intro i hi
      let v : GKEK.Phase d := GKEK.Phase.mk 0 (EuclideanSpace.single i 1)
      have hv : ‖v‖ = 1 := by simp [v, GKEK.Phase.mk]
      calc
        ‖iteratedFDeriv ℝ 2 f x ![v, v]‖ ≤
            ‖iteratedFDeriv ℝ 2 f x‖ * (‖v‖ * ‖v‖) := by
              simpa using ContinuousMultilinearMap.le_opNorm
                (iteratedFDeriv ℝ 2 f x) ![v, v]
        _ = ‖iteratedFDeriv ℝ 2 f x‖ := by rw [hv]; ring
    _ = (d : ℝ) * ‖iteratedFDeriv ℝ 2 f x‖ := by simp

private theorem kineticWeakCapacityC2_phaseMk_norm_le {d : ℕ}
    (q p : GKEK.Pos d) : ‖GKEK.Phase.mk q p‖ ≤ ‖q‖ + ‖p‖ := by
  have hdecomp : GKEK.Phase.mk q p = GKEK.Phase.mk q 0 + GKEK.Phase.mk 0 p := by
    apply WithLp.ofLp_injective
    change (q, p) = (q, 0) + (0, p)
    simp
  calc
    ‖GKEK.Phase.mk q p‖ = ‖GKEK.Phase.mk q 0 + GKEK.Phase.mk 0 p‖ := by rw [hdecomp]
    _ ≤ ‖GKEK.Phase.mk q 0‖ + ‖GKEK.Phase.mk 0 p‖ := norm_add_le _ _
    _ = ‖q‖ + ‖p‖ := by simp [GKEK.Phase.mk]

private theorem kineticWeakCapacityC2_operatorBound {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hUlip : LocallyLipschitz U)
    {K : Set (GKEK.Phase d)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (direction : GKEK.KineticOperatorDirection)
      (f : GKEK.Phase d → ℝ) (_hf : ContDiff ℝ 2 f) (x : GKEK.Phase d), x ∈ K →
      ‖GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => f z.2) (0, x)‖ ≤
        C * (‖iteratedFDeriv ℝ 1 f x‖ + ‖iteratedFDeriv ℝ 2 f x‖) := by
  have hpcont : Continuous (fun x : GKEK.Phase d => x.p) :=
    WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
  obtain ⟨P₀, hP₀⟩ :=
    hK.exists_bound_of_continuousOn (continuous_norm.comp hpcont).continuousOn
  let P : ℝ := max P₀ 0
  have hPnonneg : 0 ≤ P := le_max_right _ _
  have hPbound (x : GKEK.Phase d) (hx : x ∈ K) : ‖x.p‖ ≤ P := by
    simpa [P, Function.comp_apply] using (hP₀ x hx).trans (le_max_left P₀ 0)
  obtain ⟨G, hGnonneg, hG⟩ := kineticWeakCapacityC2_gradientBoundOnCompact U hUlip hK
  let A : ℝ := P + G + |γ| * P
  let B : ℝ := |γ * ε| * (d : ℝ)
  let C : ℝ := A + B
  have hAnonneg : 0 ≤ A := by dsimp [A]; positivity
  have hBnonneg : 0 ≤ B := by dsimp [B]; positivity
  have hCnonneg : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hCnonneg, ?_⟩
  intro direction f _hf x hx
  have hlap := kineticWeakCapacityC2_lapP_bound f _hf x
  have hforce : ‖gradient U x.q‖ ≤ G := hG x hx
  have hdriftMinus : ‖gradient U x.q - γ • x.p‖ ≤ G + |γ| * P := by
    calc
      ‖gradient U x.q - γ • x.p‖ ≤ ‖gradient U x.q‖ + ‖γ • x.p‖ := norm_sub_le _ _
      _ = ‖gradient U x.q‖ + |γ| * ‖x.p‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ G + |γ| * P := add_le_add hforce
        (mul_le_mul_of_nonneg_left (hPbound x hx) (abs_nonneg γ))
  have hdriftPlus : ‖gradient U x.q + γ • x.p‖ ≤ G + |γ| * P := by
    calc
      ‖gradient U x.q + γ • x.p‖ ≤ ‖gradient U x.q‖ + ‖γ • x.p‖ := norm_add_le _ _
      _ = ‖gradient U x.q‖ + |γ| * ‖x.p‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ G + |γ| * P := add_le_add hforce
        (mul_le_mul_of_nonneg_left (hPbound x hx) (abs_nonneg γ))
  have hfderiv : ‖fderiv ℝ f x‖ = ‖iteratedFDeriv ℝ 1 f x‖ := by
    rw [← norm_iteratedFDeriv_one]
  have hfirst : ∀ (v : GKEK.Phase d), ‖fderiv ℝ f x v‖ ≤
      ‖iteratedFDeriv ℝ 1 f x‖ * ‖v‖ := by
    intro v
    rw [← hfderiv]
    simpa using (fderiv ℝ f x).le_opNorm v
  have hoperator :
      ‖GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => f z.2) (0, x)‖ ≤
        A * ‖iteratedFDeriv ℝ 1 f x‖ + B * ‖iteratedFDeriv ℝ 2 f x‖ := by
    cases direction with
    | forward =>
        simp only [GKEK.gibbsAdjointTestOperator, GKEK.adjOp]
        have hsplit := kineticWeakCapacityC2_phaseFDerivSplit f
          (_hf.of_le (by norm_num)) x (-x.p) (gradient U x.q - γ • x.p)
        have hEq :
            -inner ℝ x.p (GKEK.gradQ (fun z => f z.2) (0, x)) +
              inner ℝ (gradient U x.q - γ • x.p)
                (GKEK.gradP (fun z => f z.2) (0, x)) =
              fderiv ℝ f x (GKEK.Phase.mk (-x.p) (gradient U x.q - γ • x.p)) := by
          simpa only [inner_neg_left] using hsplit.symm
        calc
          ‖-inner ℝ x.p (GKEK.gradQ (fun z => f z.2) (0, x)) +
              inner ℝ (gradient U x.q - γ • x.p)
                (GKEK.gradP (fun z => f z.2) (0, x)) +
              γ * ε * GKEK.lapP (fun z => f z.2) (0, x)‖ =
              ‖fderiv ℝ f x (GKEK.Phase.mk (-x.p) (gradient U x.q - γ • x.p)) +
                γ * ε * GKEK.lapP (fun z => f z.2) (0, x)‖ := by rw [hEq]
          _ ≤
              ‖fderiv ℝ f x (GKEK.Phase.mk (-x.p) (gradient U x.q - γ • x.p))‖ +
                ‖γ * ε * GKEK.lapP (fun z => f z.2) (0, x)‖ := norm_add_le _ _
          _ ≤ A * ‖iteratedFDeriv ℝ 1 f x‖ + B * ‖iteratedFDeriv ℝ 2 f x‖ := by
            rw [norm_mul, Real.norm_eq_abs]
            have hcoeff : ‖GKEK.Phase.mk (-x.p) (gradient U x.q - γ • x.p)‖ ≤ A := by
              calc
                ‖GKEK.Phase.mk (-x.p) (gradient U x.q - γ • x.p)‖ ≤
                    ‖-x.p‖ + ‖gradient U x.q - γ • x.p‖ :=
                      kineticWeakCapacityC2_phaseMk_norm_le _ _
                _ ≤ P + (G + |γ| * P) := add_le_add (by simpa using hPbound x hx) hdriftMinus
                _ = A := by dsimp [A]; ring
            have h1 : ‖fderiv ℝ f x (GKEK.Phase.mk (-x.p)
                (gradient U x.q - γ • x.p))‖ ≤
                A * ‖iteratedFDeriv ℝ 1 f x‖ := by
              calc
                _ ≤ ‖iteratedFDeriv ℝ 1 f x‖ *
                    ‖GKEK.Phase.mk (-x.p) (gradient U x.q - γ • x.p)‖ :=
                      hfirst _
                _ ≤ ‖iteratedFDeriv ℝ 1 f x‖ * A :=
                      mul_le_mul_of_nonneg_left hcoeff (norm_nonneg _)
                _ = A * ‖iteratedFDeriv ℝ 1 f x‖ := by ring
            have h2 := mul_le_mul_of_nonneg_left hlap (abs_nonneg (γ * ε))
            dsimp [B]
            simpa [Real.norm_eq_abs, mul_assoc] using add_le_add h1 h2
    | adjoint =>
        simp only [GKEK.gibbsAdjointTestOperator, GKEK.generator]
        have hsplit := kineticWeakCapacityC2_phaseFDerivSplit f
          (_hf.of_le (by norm_num)) x x.p (-(gradient U x.q + γ • x.p))
        have hEq :
            inner ℝ x.p (GKEK.gradQ (fun z => f z.2) (0, x)) -
              inner ℝ (gradient U x.q + γ • x.p)
                (GKEK.gradP (fun z => f z.2) (0, x)) =
              fderiv ℝ f x (GKEK.Phase.mk x.p (-(gradient U x.q + γ • x.p))) := by
          simpa only [inner_neg_left, sub_eq_add_neg] using hsplit.symm
        calc
          ‖inner ℝ x.p (GKEK.gradQ (fun z => f z.2) (0, x)) -
              inner ℝ (gradient U x.q + γ • x.p)
                (GKEK.gradP (fun z => f z.2) (0, x)) +
              γ * ε * GKEK.lapP (fun z => f z.2) (0, x)‖ =
              ‖fderiv ℝ f x (GKEK.Phase.mk x.p (-(gradient U x.q + γ • x.p))) +
                γ * ε * GKEK.lapP (fun z => f z.2) (0, x)‖ := by rw [hEq]
          _ ≤
              ‖fderiv ℝ f x (GKEK.Phase.mk x.p (-(gradient U x.q + γ • x.p)))‖ +
                ‖γ * ε * GKEK.lapP (fun z => f z.2) (0, x)‖ := norm_add_le _ _
          _ ≤ A * ‖iteratedFDeriv ℝ 1 f x‖ + B * ‖iteratedFDeriv ℝ 2 f x‖ := by
            rw [norm_mul, Real.norm_eq_abs]
            have hcoeff : ‖GKEK.Phase.mk x.p (-(gradient U x.q + γ • x.p))‖ ≤ A := by
              calc
                ‖GKEK.Phase.mk x.p (-(gradient U x.q + γ • x.p))‖ ≤
                    ‖x.p‖ + ‖-(gradient U x.q + γ • x.p)‖ :=
                      kineticWeakCapacityC2_phaseMk_norm_le _ _
                _ ≤ P + (G + |γ| * P) := by
                  exact add_le_add (hPbound x hx)
                    (by simpa only [norm_neg] using hdriftPlus)
                _ = A := by dsimp [A]; ring
            have h1 : ‖fderiv ℝ f x (GKEK.Phase.mk x.p
                (-(gradient U x.q + γ • x.p)))‖ ≤
                A * ‖iteratedFDeriv ℝ 1 f x‖ := by
              calc
                _ ≤ ‖iteratedFDeriv ℝ 1 f x‖ *
                    ‖GKEK.Phase.mk x.p (-(gradient U x.q + γ • x.p))‖ := hfirst _
                _ ≤ ‖iteratedFDeriv ℝ 1 f x‖ * A :=
                      mul_le_mul_of_nonneg_left hcoeff (norm_nonneg _)
                _ = A * ‖iteratedFDeriv ℝ 1 f x‖ := by ring
            have h2 := mul_le_mul_of_nonneg_left hlap (abs_nonneg (γ * ε))
            dsimp [B]
            simpa [Real.norm_eq_abs, mul_assoc] using add_le_add h1 h2
  calc
    ‖GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => f z.2) (0, x)‖ ≤
      A * ‖iteratedFDeriv ℝ 1 f x‖ + B * ‖iteratedFDeriv ℝ 2 f x‖ := hoperator
    _ ≤ C * (‖iteratedFDeriv ℝ 1 f x‖ + ‖iteratedFDeriv ℝ 2 f x‖) := by
      have hD1 := norm_nonneg (iteratedFDeriv ℝ 1 f x)
      have hD2 := norm_nonneg (iteratedFDeriv ℝ 2 f x)
      dsimp [C]
      calc
        A * ‖iteratedFDeriv ℝ 1 f x‖ + B * ‖iteratedFDeriv ℝ 2 f x‖ ≤
            (A + B) * ‖iteratedFDeriv ℝ 1 f x‖ +
              (A + B) * ‖iteratedFDeriv ℝ 2 f x‖ := by
                exact add_le_add
                  (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hBnonneg) hD1)
                  (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hAnonneg) hD2)
        _ = (A + B) * (‖iteratedFDeriv ℝ 1 f x‖ +
              ‖iteratedFDeriv ℝ 2 f x‖) := by ring

private def kineticWeakCapacityC2_driftVector {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (γ : ℝ) (x : GKEK.Phase d) : GKEK.Phase d :=
  match direction with
  | .forward => GKEK.Phase.mk (-x.p) (gradient U x.q - γ • x.p)
  | .adjoint => GKEK.Phase.mk x.p (-(gradient U x.q + γ • x.p))

private theorem kineticWeakCapacityC2_operatorFormula {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (γ ε : ℝ) (f : GKEK.Phase d → ℝ) (hf : ContDiff ℝ 2 f)
    (x : GKEK.Phase d) :
    GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => f z.2) (0, x) =
      fderiv ℝ f x (kineticWeakCapacityC2_driftVector direction U γ x) +
        γ * ε * GKEK.lapP (fun z => f z.2) (0, x) := by
  cases direction with
  | forward =>
      simp only [GKEK.gibbsAdjointTestOperator, GKEK.adjOp,
        kineticWeakCapacityC2_driftVector]
      have hsplit := kineticWeakCapacityC2_phaseFDerivSplit f
        (hf.of_le (by norm_num)) x (-x.p) (gradient U x.q - γ • x.p)
      have hEq :
          -inner ℝ x.p (GKEK.gradQ (fun z => f z.2) (0, x)) +
            inner ℝ (gradient U x.q - γ • x.p)
              (GKEK.gradP (fun z => f z.2) (0, x)) =
            fderiv ℝ f x (GKEK.Phase.mk (-x.p) (gradient U x.q - γ • x.p)) := by
        simpa only [inner_neg_left] using hsplit.symm
      rw [hEq]
  | adjoint =>
      simp only [GKEK.gibbsAdjointTestOperator, GKEK.generator,
        kineticWeakCapacityC2_driftVector]
      have hsplit := kineticWeakCapacityC2_phaseFDerivSplit f
        (hf.of_le (by norm_num)) x x.p (-(gradient U x.q + γ • x.p))
      have hEq :
          inner ℝ x.p (GKEK.gradQ (fun z => f z.2) (0, x)) -
            inner ℝ (gradient U x.q + γ • x.p)
              (GKEK.gradP (fun z => f z.2) (0, x)) =
            fderiv ℝ f x (GKEK.Phase.mk x.p (-(gradient U x.q + γ • x.p))) := by
        simpa only [inner_neg_left, sub_eq_add_neg] using hsplit.symm
      rw [hEq]

private theorem kineticWeakCapacityC2_fderiv_sub {d : ℕ}
    (f g : GKEK.Phase d → ℝ) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (x : GKEK.Phase d) :
    fderiv ℝ (fun y => f y - g y) x = fderiv ℝ f x - fderiv ℝ g x := by
  exact fderiv_sub (hf.differentiable (by norm_num)).differentiableAt
    (hg.differentiable (by norm_num)).differentiableAt

private theorem kineticWeakCapacityC2_lapP_sub {d : ℕ}
    (f g : GKEK.Phase d → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : GKEK.Phase d) :
    GKEK.lapP (fun z => (f z.2 - g z.2)) (0, x) =
      GKEK.lapP (fun z => f z.2) (0, x) - GKEK.lapP (fun z => g z.2) (0, x) := by
  rw [kineticWeakCapacityC2_lapP_trace (fun y => f y - g y) (hf.sub hg) x,
    kineticWeakCapacityC2_lapP_trace f hf x, kineticWeakCapacityC2_lapP_trace g hg x]
  have hiter := iteratedFDeriv_sub hf hg
  calc
    ∑ i, (iteratedFDeriv ℝ 2 (fun y => f y - g y) x)
        ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
          GKEK.Phase.mk 0 (EuclideanSpace.single i 1)] =
      ∑ i, ((iteratedFDeriv ℝ 2 f x)
          ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
            GKEK.Phase.mk 0 (EuclideanSpace.single i 1)] -
        (iteratedFDeriv ℝ 2 g x)
          ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
            GKEK.Phase.mk 0 (EuclideanSpace.single i 1)]) := by
            change ∑ i, (iteratedFDeriv ℝ 2 (f - g) x)
                ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
                  GKEK.Phase.mk 0 (EuclideanSpace.single i 1)] = _
            refine Finset.sum_congr rfl ?_
            intro i hi
            have h := congrArg (fun F => F x ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
              GKEK.Phase.mk 0 (EuclideanSpace.single i 1)]) hiter
            simpa only [Pi.sub_apply, sub_apply] using h
    _ = _ := Finset.sum_sub_distrib _ _

private theorem kineticWeakCapacityC2_operator_sub {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (γ ε : ℝ) (f g : GKEK.Phase d → ℝ) (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (x : GKEK.Phase d) :
    GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => (f z.2 - g z.2)) (0, x) =
      GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => f z.2) (0, x) -
        GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => g z.2) (0, x) := by
  rw [kineticWeakCapacityC2_operatorFormula direction U γ ε (fun y => f y - g y)
      (hf.sub hg) x,
    kineticWeakCapacityC2_operatorFormula direction U γ ε f hf x,
    kineticWeakCapacityC2_operatorFormula direction U γ ε g hg x,
    kineticWeakCapacityC2_fderiv_sub f g (hf.of_le (by norm_num))
      (hg.of_le (by norm_num)) x,
    kineticWeakCapacityC2_lapP_sub f g hf hg x]
  simp only [sub_apply]
  ring

private theorem kineticWeakCapacityC2_operatorTendsto {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hUlip : LocallyLipschitz U)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseC2Test φ)
    (ψ : ℕ → GKEK.Phase d → ℝ) (hψ : ∀ n, GKEK.IsPhaseTest (ψ n))
    (hderiv : ∀ m : ℕ, m ≤ 2 → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n in atTop, ∀ x,
        ‖iteratedFDeriv ℝ m (ψ n) x - iteratedFDeriv ℝ m φ x‖ < δ) :
    ∀ (direction : GKEK.KineticOperatorDirection) (K : Set (GKEK.Phase d)),
      IsCompact K → ∀ δ : ℝ, 0 < δ →
        ∀ᶠ n in atTop, ∀ x ∈ K,
          |GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => (ψ n) z.2) (0, x) -
            GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => φ z.2) (0, x)| < δ := by
  intro direction K hK δ hδ
  obtain ⟨C, hC, hBound⟩ := kineticWeakCapacityC2_operatorBound U γ ε hUlip hK
  let η : ℝ := δ / (2 * (C + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hsmall : C * (η + η) < δ := by
    dsimp [η]
    field_simp
    nlinarith [hC, hδ]
  have happrox₁ := hderiv 1 (by omega) η hη
  have happrox₂ := hderiv 2 (by omega) η hη
  filter_upwards [happrox₁, happrox₂] with n hn₁ hn₂ x hx
  have hψ₂ : ContDiff ℝ 2 (ψ n) := (hψ n).1.of_le (by norm_num)
  have hsub₁ :
      ‖iteratedFDeriv ℝ 1 (fun y => ψ n y - φ y) x‖ < η := by
    change ‖iteratedFDeriv ℝ 1 (ψ n - φ) x‖ < η
    rw [iteratedFDeriv_sub (hψ₂.of_le (by norm_num)) (hφ.1.of_le (by norm_num))]
    exact hn₁ x
  have hsub₂ :
      ‖iteratedFDeriv ℝ 2 (fun y => ψ n y - φ y) x‖ < η := by
    change ‖iteratedFDeriv ℝ 2 (ψ n - φ) x‖ < η
    rw [iteratedFDeriv_sub hψ₂ hφ.1]
    exact hn₂ x
  have hopsub := kineticWeakCapacityC2_operator_sub direction U γ ε (ψ n) φ hψ₂ hφ.1 x
  have hdiff := hBound direction (fun y => ψ n y - φ y) (hψ₂.sub hφ.1) x hx
  have hsum :
      ‖iteratedFDeriv ℝ 1 (fun y => ψ n y - φ y) x‖ +
        ‖iteratedFDeriv ℝ 2 (fun y => ψ n y - φ y) x‖ < η + η :=
    add_lt_add hsub₁ hsub₂
  rw [← Real.norm_eq_abs]
  calc
    ‖GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => (ψ n) z.2) (0, x) -
        GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => φ z.2) (0, x)‖ ≤
      C * (‖iteratedFDeriv ℝ 1 (fun y => ψ n y - φ y) x‖ +
        ‖iteratedFDeriv ℝ 2 (fun y => ψ n y - φ y) x‖) := by
          rw [← hopsub]
          exact hdiff
    _ < δ := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (le_of_lt hsum) hC) hsmall

private theorem kineticWeakCapacityC2_gibbsFinite {d : ℕ}
    (_hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (_hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (ε : ℝ) (hε : 0 < ε) : IsFiniteMeasure (GKEK.gibbs U ε) := by
  obtain ⟨c, hc, C, hC, hconf⟩ := hUconf
  let a : ℝ := min c (1 / 2)
  have ha : 0 < a := by dsimp [a]; exact lt_min hc (by norm_num)
  have hhamLower (x : GKEK.Phase d) :
      a * ‖x‖ ^ 2 - C ≤ GKEK.ham U x := by
    have hnorm : ‖x‖ ^ 2 = ‖x.q‖ ^ 2 + ‖x.p‖ ^ 2 := by
      simpa [GKEK.Phase.q, GKEK.Phase.p] using (WithLp.prod_norm_sq_eq_of_L2 x)
    rw [hnorm]
    dsimp [GKEK.ham, a]
    nlinarith [hconf x.q,
      mul_nonneg (sub_nonneg.mpr (min_le_left c (1 / 2))) (sq_nonneg ‖x.q‖),
      mul_nonneg (sub_nonneg.mpr (min_le_right c (1 / 2))) (sq_nonneg ‖x.p‖)]
  have hgaussian : Integrable (fun x : GKEK.Phase d =>
      Real.exp (-(a / ε) * ‖x‖ ^ 2)) := by
    apply Integrable.of_integral_ne_zero
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (div_pos ha hε)]
    exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos (div_pos ha hε)) _).ne'
  have hmajor : Integrable (fun x : GKEK.Phase d =>
      Real.exp (C / ε) * Real.exp (-(a / ε) * ‖x‖ ^ 2)) :=
    hgaussian.const_mul (Real.exp (C / ε))
  have hham : Continuous (GKEK.ham U) := by
    have hU : Continuous U := hUlip.continuous
    have hq : Continuous (fun x : GKEK.Phase d => x.q) :=
      (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d))
    have hp : Continuous (fun x : GKEK.Phase d => x.p) :=
      (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d))
    unfold GKEK.ham
    fun_prop
  have hdensity : AEStronglyMeasurable (GKEK.gibbsDensity U ε) := by
    have hcont : Continuous (GKEK.gibbsDensity U ε) := by
      unfold GKEK.gibbsDensity
      exact Real.continuous_exp.comp (hham.neg.div_const ε)
    exact hcont.aestronglyMeasurable
  have hintegrable : Integrable (GKEK.gibbsDensity U ε) := by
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
  refine ⟨?_⟩
  simpa [GKEK.gibbsTotalMass, GKEK.gibbs, GKEK.gibbsDensity] using
    hintegrable.lintegral_lt_top

private theorem kineticWeakCapacityC2_operatorZeroOutside {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (γ ε : ℝ) (f : GKEK.Phase d → ℝ) (hf : ContDiff ℝ 2 f)
    (x : GKEK.Phase d) (hx : x ∉ tsupport f) :
    GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => f z.2) (0, x) = 0 := by
  have hfd0 : fderiv ℝ f x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hx' => hx (tsupport_fderiv_subset ℝ hx'))
  have hiter0 : iteratedFDeriv ℝ 2 f x = 0 :=
    image_eq_zero_of_notMem_tsupport
      (fun hx' => hx (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) 2 hx'))
  have hqdot (q : GKEK.Pos d) : inner ℝ q
      (GKEK.gradQ (fun z => f z.2) (0, x)) = 0 := by
    have hsplit := kineticWeakCapacityC2_phaseFDerivSplit f
      (hf.of_le (by norm_num)) x q 0
    rw [hfd0] at hsplit
    simpa using hsplit.symm
  have hpDot (p : GKEK.Pos d) : inner ℝ p
      (GKEK.gradP (fun z => f z.2) (0, x)) = 0 := by
    have hsplit := kineticWeakCapacityC2_phaseFDerivSplit f
      (hf.of_le (by norm_num)) x 0 p
    rw [hfd0] at hsplit
    simpa using hsplit.symm
  have hq0 : GKEK.gradQ (fun z => f z.2) (0, x) = 0 := by
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp (hqdot _)
  have hp0 : GKEK.gradP (fun z => f z.2) (0, x) = 0 := by
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp (hpDot _)
  have hl0 : GKEK.lapP (fun z => f z.2) (0, x) = 0 := by
    have hbound := kineticWeakCapacityC2_lapP_bound f hf x
    rw [hiter0, norm_zero, mul_zero] at hbound
    exact norm_eq_zero.mp (le_antisymm hbound (norm_nonneg _))
  cases direction <;> simp [GKEK.gibbsAdjointTestOperator, GKEK.generator,
    GKEK.adjOp, hq0, hp0, hl0]

private theorem kineticWeakCapacityC2_operatorMemLp {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε : ℝ) (_hγ : 0 < γ) (_hε : 0 < ε)
    [IsFiniteMeasure (GKEK.gibbs U ε)]
    (direction : GKEK.KineticOperatorDirection) (f : GKEK.Phase d → ℝ)
    (hf : GKEK.IsPhaseC2Test f) :
    MemLp (fun x => -GKEK.gibbsAdjointTestOperator direction U γ ε
      (fun z => f z.2) (0, x)) (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
  have hD1cont : Continuous fun x : GKEK.Phase d => iteratedFDeriv ℝ 1 f x :=
    hf.1.continuous_iteratedFDeriv (by norm_num)
  have hD2cont : Continuous fun x : GKEK.Phase d => iteratedFDeriv ℝ 2 f x :=
    hf.1.continuous_iteratedFDeriv (by norm_num)
  have hK : IsCompact (tsupport f) := hf.2.isCompact
  obtain ⟨C₀, hC₀, hBound⟩ := kineticWeakCapacityC2_operatorBound U γ ε hUlip hK
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn (continuous_norm.comp hD1cont).continuousOn
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn (continuous_norm.comp hD2cont).continuousOn
  let M : ℝ := max (C₀ * (max M₁ 0 + max M₂ 0)) 0
  have hM : 0 ≤ M := le_max_right _ _
  have hOpBound (x : GKEK.Phase d) :
      ‖GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => f z.2) (0, x)‖ ≤ M := by
    by_cases hx : x ∈ tsupport f
    · have h := hBound direction f hf.1 x hx
      have hD1 := hM₁ x hx
      have hD2 := hM₂ x hx
      have hD1' : ‖iteratedFDeriv ℝ 1 f x‖ ≤ max M₁ 0 := by
        simpa only [Function.comp_apply, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _)] using
          hD1.trans (le_max_left M₁ 0)
      have hD2' : ‖iteratedFDeriv ℝ 2 f x‖ ≤ max M₂ 0 := by
        simpa only [Function.comp_apply, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _)] using
          hD2.trans (le_max_left M₂ 0)
      dsimp [M]
      exact (h.trans (mul_le_mul_of_nonneg_left
        (add_le_add hD1' hD2') hC₀)).trans (le_max_left _ _)
    · rw [kineticWeakCapacityC2_operatorZeroOutside direction U γ ε f
        hf.1 x hx, norm_zero]
      exact hM
  have hGrad : Measurable fun x : GKEK.Pos d => gradient U x := TauCeti.measurable_gradient U
  have hQ : Measurable fun x : GKEK.Phase d => gradient U x.q := by
    exact hGrad.comp (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).measurable
  have hP : Measurable fun x : GKEK.Phase d => x.p :=
    (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).measurable
  have hMk : Measurable fun y : GKEK.Pos d × GKEK.Pos d =>
      GKEK.Phase.mk y.1 y.2 := by
    change Measurable (fun y : GKEK.Pos d × GKEK.Pos d => WithLp.toLp 2 y)
    exact (WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)).measurable
  have hDrift : Measurable (kineticWeakCapacityC2_driftVector direction U γ) := by
    cases direction with
    | forward =>
        change Measurable (fun x : GKEK.Phase d =>
          GKEK.Phase.mk (-x.p) (gradient U x.q - γ • x.p))
        exact hMk.comp ((hP.neg).prodMk (hQ.sub (hP.const_smul γ)))
    | adjoint =>
        change Measurable (fun x : GKEK.Phase d =>
          GKEK.Phase.mk x.p (-(gradient U x.q + γ • x.p)))
        exact hMk.comp (hP.prodMk ((hQ.add (hP.const_smul γ)).neg))
  have hLap : Measurable (fun x : GKEK.Phase d => GKEK.lapP (fun z => f z.2) (0, x)) := by
    have hterm (i : Fin d) : Continuous (fun x : GKEK.Phase d =>
        iteratedFDeriv ℝ 2 f x
          ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
            GKEK.Phase.mk 0 (EuclideanSpace.single i 1)]) := by
      let v : Fin 2 → GKEK.Phase d :=
        ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
          GKEK.Phase.mk 0 (EuclideanSpace.single i 1)]
      have hEval : Continuous fun L :
          ContinuousMultilinearMap ℝ (fun _ : Fin 2 => GKEK.Phase d) ℝ => L v := by
        exact ContinuousEval.continuous_eval.comp (continuous_id.prodMk continuous_const)
      have hcomp := hEval.comp hD2cont
      convert hcomp using 1
      ext x
      simp [v]
    have hc : Continuous (fun x : GKEK.Phase d =>
        ∑ i : Fin d, iteratedFDeriv ℝ 2 f x
          ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
            GKEK.Phase.mk 0 (EuclideanSpace.single i 1)]) :=
      by
        classical
        have hsum (s : Finset (Fin d)) : Continuous (fun x : GKEK.Phase d =>
            ∑ i ∈ s, iteratedFDeriv ℝ 2 f x
              ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
                GKEK.Phase.mk 0 (EuclideanSpace.single i 1)]) := by
          induction s using Finset.induction_on with
          | empty => exact continuous_const
          | @insert i s hi hs =>
              have h : Continuous (fun x : GKEK.Phase d =>
                  (iteratedFDeriv ℝ 2 f x)
                    ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
                      GKEK.Phase.mk 0 (EuclideanSpace.single i 1)] +
                  ∑ j ∈ s, iteratedFDeriv ℝ 2 f x
                    ![GKEK.Phase.mk 0 (EuclideanSpace.single j 1),
                      GKEK.Phase.mk 0 (EuclideanSpace.single j 1)]) :=
                (hterm i).add hs
              simpa [Finset.sum_insert, hi] using h
        simpa using hsum Finset.univ
    have hEq : (fun x : GKEK.Phase d => GKEK.lapP (fun z => f z.2) (0, x)) =
        (fun x => ∑ i : Fin d, iteratedFDeriv ℝ 2 f x
          ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
            GKEK.Phase.mk 0 (EuclideanSpace.single i 1)]) :=
      funext fun x => kineticWeakCapacityC2_lapP_trace f hf.1 x
    rw [hEq]
    exact hc.measurable
  have hEval : Measurable fun x : GKEK.Phase d =>
      fderiv ℝ f x (kineticWeakCapacityC2_driftVector direction U γ x) := by
    have hEvalCont : Continuous fun z : GKEK.Phase d × GKEK.Phase d =>
        fderiv ℝ f z.1 z.2 := hf.1.continuous_fderiv_apply (by norm_num)
    have hPair : Measurable fun x : GKEK.Phase d =>
        (x, kineticWeakCapacityC2_driftVector direction U γ x) :=
      measurable_id.prodMk hDrift
    exact hEvalCont.measurable.comp hPair
  have hOpMeas : Measurable fun x : GKEK.Phase d =>
      GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => f z.2) (0, x) := by
    have hFormula := kineticWeakCapacityC2_operatorFormula direction U γ ε f hf.1
    have h' : Measurable fun x : GKEK.Phase d =>
        fderiv ℝ f x (kineticWeakCapacityC2_driftVector direction U γ x) +
          γ * ε * GKEK.lapP (fun z => f z.2) (0, x) :=
      hEval.add (measurable_const.mul hLap)
    have hEq : (fun x : GKEK.Phase d =>
        GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => f z.2) (0, x)) =
        (fun x => fderiv ℝ f x (kineticWeakCapacityC2_driftVector direction U γ x) +
          γ * ε * GKEK.lapP (fun z => f z.2) (0, x)) :=
      funext hFormula
    rw [hEq]
    exact h'
  have hGibbs : GKEK.gibbs U ε ≪ volume := by
    rw [GKEK.gibbs]
    exact withDensity_absolutelyContinuous volume _
  refine MemLp.of_bound hOpMeas.neg.aestronglyMeasurable M (hGibbs.ae_le ?_)
  filter_upwards [] with x
  simpa only [norm_neg] using hOpBound x

private theorem kineticWeakCapacityC2_pairingTendsto {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    [IsFiniteMeasure (GKEK.gibbs U ε)]
    (direction : GKEK.KineticOperatorDirection) (h : GKEK.Phase d → ℝ)
    (hmem : MemLp h (2 : ℝ≥0∞) (GKEK.gibbs U ε)) (hrange : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (ψ : ℕ → GKEK.Phase d → ℝ) (hψ : ∀ n, GKEK.IsPhaseTest (ψ n))
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseC2Test φ)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K)
    (hψK : ∀ n, tsupport (ψ n) ⊆ K) (hφK : tsupport φ ⊆ K)
    (hderiv : ∀ m : ℕ, m ≤ 2 → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n in atTop, ∀ x,
        ‖iteratedFDeriv ℝ m (ψ n) x - iteratedFDeriv ℝ m φ x‖ < δ) :
    Tendsto (fun n => GKEK.GibbsWeightedPhaseTestPairing direction Set.univ
      U γ ε h (ψ n)) atTop
      (𝓝 (GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε h φ)) := by
  let μ := GKEK.gibbs U ε
  let G : ℕ → GKEK.Phase d → ℝ := fun n x =>
    -GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => (ψ n) z.2) (0, x)
  let G₀ : GKEK.Phase d → ℝ := fun x =>
    -GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => φ z.2) (0, x)
  have hψC2 (n : ℕ) : GKEK.IsPhaseC2Test (ψ n) :=
    ⟨(hψ n).1.of_le (by norm_num), (hψ n).2⟩
  have hG : ∀ n, MemLp (G n) (2 : ℝ≥0∞) μ := by
    intro n
    exact kineticWeakCapacityC2_operatorMemLp U hUlip γ ε hγ hε
      direction (ψ n) (hψC2 n)
  have hG₀ : MemLp G₀ (2 : ℝ≥0∞) μ :=
    kineticWeakCapacityC2_operatorMemLp U hUlip γ ε hγ hε direction φ hφ
  have hPair (f : GKEK.Phase d → ℝ) :
      GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε h f =
        ∫ x, h x * (-GKEK.gibbsAdjointTestOperator direction U γ ε
          (fun z => f z.2) (0, x)) ∂μ := by
    simp [GKEK.GibbsWeightedPhaseTestPairing, μ]
  have hPairSeq (n : ℕ) :
      GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε h (ψ n) =
        ∫ x, h x * G n x ∂μ := by
    simpa only [G] using hPair (ψ n)
  have hPairLimit :
      GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε h φ =
        ∫ x, h x * G₀ x ∂μ := by
    simpa only [G₀] using hPair φ
  have hDiffInt (n : ℕ) :
      Integrable (fun x => h x * (G n x - G₀ x)) μ :=
    hmem.integrable_mul ((hG n).sub hG₀)
  have hPairDiff (n : ℕ) :
      GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε h (ψ n) -
          GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε h φ =
        ∫ x, h x * (G n x - G₀ x) ∂μ := by
    rw [hPairSeq n, hPairLimit]
    symm
    calc
      ∫ x, h x * (G n x - G₀ x) ∂μ =
          ∫ x, h x * G n x - h x * G₀ x ∂μ := by
            congr 1
            funext x
            ring
      _ = (∫ x, h x * G n x ∂μ) - (∫ x, h x * G₀ x ∂μ) :=
        integral_sub (hmem.integrable_mul (hG n)) (hmem.integrable_mul hG₀)
  have hGzero (n : ℕ) (x : GKEK.Phase d) (hx : x ∉ K) : G n x = 0 := by
    dsimp [G]
    rw [kineticWeakCapacityC2_operatorZeroOutside direction U γ ε (ψ n)
      (hψC2 n).1 x (fun hs => hx (hψK n hs))]
    simp
  have hG₀zero (x : GKEK.Phase d) (hx : x ∉ K) : G₀ x = 0 := by
    dsimp [G₀]
    rw [kineticWeakCapacityC2_operatorZeroOutside direction U γ ε φ hφ.1
      x (fun hs => hx (hφK hs))]
    simp
  have hDzero (n : ℕ) (x : GKEK.Phase d) (hx : x ∉ K) :
      h x * (G n x - G₀ x) = 0 := by simp [hGzero n x hx, hG₀zero x hx]
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let η : ℝ := δ / (μ.real K + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  have hμK : 0 ≤ μ.real K := ENNReal.toReal_nonneg
  have hsmall : η * μ.real K < δ := by
    dsimp [η]
    have hden : 0 < μ.real K + 1 := by linarith
    rw [show δ / (μ.real K + 1) * μ.real K =
      (δ * μ.real K) / (μ.real K + 1) by ring]
    apply (div_lt_iff₀ hden).2
    nlinarith [hδ]
  have hOpConv := kineticWeakCapacityC2_operatorTendsto U γ ε hUlip φ hφ ψ hψ
    hderiv direction K hK η hη
  filter_upwards [hOpConv] with n hn
  rw [Real.dist_eq]
  have hbound (x : GKEK.Phase d) (hx : x ∈ K) :
      ‖h x * (G n x - G₀ x)‖ ≤ η := by
    rw [Real.norm_eq_abs, abs_mul]
    have hh : |h x| ≤ 1 := by rw [abs_of_nonneg (hrange x).1]; exact (hrange x).2
    have hGdiff : |G n x - G₀ x| ≤ η := by
      have h := le_of_lt (hn x hx)
      have heq : G n x - G₀ x =
          -(GKEK.gibbsAdjointTestOperator direction U γ ε
            (fun z => (ψ n) z.2) (0, x) -
          GKEK.gibbsAdjointTestOperator direction U γ ε
            (fun z => φ z.2) (0, x)) := by
        dsimp [G, G₀]
        ring
      rw [heq, abs_neg]
      exact h
    calc
      |h x| * |G n x - G₀ x| ≤ 1 * η :=
        mul_le_mul hh hGdiff (abs_nonneg _) (by norm_num)
      _ = η := by ring
  have hcompzero : ∫ x in Kᶜ, h x * (G n x - G₀ x) ∂μ = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (hK.measurableSet.compl)] with x hx
    exact hDzero n x (by simpa using hx)
  have hsplit := integral_add_compl hK.measurableSet (hDiffInt n)
  rw [hcompzero, add_zero] at hsplit
  have hsetBound :
      ‖∫ x, h x * (G n x - G₀ x) ∂μ‖ ≤ η * μ.real K := by
    rw [← hsplit]
    exact norm_setIntegral_le_of_norm_le_const hK.measure_lt_top
      (fun x hx => hbound x hx)
  calc
    |GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε h (ψ n) -
        GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε h φ| =
      ‖∫ x, h x * (G n x - G₀ x) ∂μ‖ := by
        rw [hPairDiff n, ← Real.norm_eq_abs]
    _ ≤ η * μ.real K := hsetBound
    _ < δ := hsmall

private theorem kineticWeakCapacityC2_measureIntegralTendsto {d : ℕ}
    (ν : Measure (GKEK.Phase d)) [IsFiniteMeasure ν]
    (ψ : ℕ → GKEK.Phase d → ℝ) (hψ : ∀ n, GKEK.IsPhaseTest (ψ n))
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseC2Test φ)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K)
    (hψK : ∀ n, tsupport (ψ n) ⊆ K) (hφK : tsupport φ ⊆ K)
    (hconv : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ x ∈ K, |ψ n x - φ x| < δ) :
    Tendsto (fun n => ∫ x, ψ n x ∂ν) atTop (𝓝 (∫ x, φ x ∂ν)) := by
  have hψint (n : ℕ) : Integrable (ψ n) ν :=
    (hψ n).1.continuous.integrable_of_hasCompactSupport (hψ n).2
  have hφint : Integrable φ ν := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let η : ℝ := δ / (ν.real K + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  have hμK : 0 ≤ ν.real K := ENNReal.toReal_nonneg
  have hsmall : η * ν.real K < δ := by
    dsimp [η]
    have hden : 0 < ν.real K + 1 := by linarith
    rw [show δ / (ν.real K + 1) * ν.real K =
      (δ * ν.real K) / (ν.real K + 1) by ring]
    apply (div_lt_iff₀ hden).2
    nlinarith [hδ]
  have hconvη := hconv η hη
  filter_upwards [hconvη] with n hn
  rw [Real.dist_eq]
  have hdiffInt : Integrable (fun x => ψ n x - φ x) ν := (hψint n).sub hφint
  have hdiffEq :
      (∫ x, ψ n x ∂ν) - (∫ x, φ x ∂ν) = ∫ x, ψ n x - φ x ∂ν :=
    (integral_sub (hψint n) hφint).symm
  have houtside (x : GKEK.Phase d) (hx : x ∉ K) : ψ n x - φ x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun hs => hx (hψK n hs)),
      image_eq_zero_of_notMem_tsupport (fun hs => hx (hφK hs))]
    ring
  have hcompl : ∫ x in Kᶜ, ψ n x - φ x ∂ν = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (hK.measurableSet.compl)] with x hx
    exact houtside x (by simpa using hx)
  have hsplit := integral_add_compl hK.measurableSet hdiffInt
  rw [hcompl, add_zero] at hsplit
  have hbound (x : GKEK.Phase d) (hx : x ∈ K) : ‖ψ n x - φ x‖ ≤ η := by
    rw [Real.norm_eq_abs]
    exact (hn x hx).le
  have hsetBound : ‖∫ x, ψ n x - φ x ∂ν‖ ≤ η * ν.real K := by
    rw [← hsplit]
    exact norm_setIntegral_le_of_norm_le_const hK.measure_lt_top hbound
  calc
    |(∫ x, ψ n x ∂ν) - (∫ x, φ x ∂ν)| =
        ‖∫ x, ψ n x - φ x ∂ν‖ := by
          rw [hdiffEq, ← Real.norm_eq_abs]
    _ ≤ η * ν.real K := hsetBound
    _ < δ := hsmall

private theorem kineticWeakCapacityC2_isClosed {d : ℕ}
    (D : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D}) :
    IsClosed D.1 := by
  obtain ⟨Ω, -, hD⟩ := D.2
  rw [hD]
  exact isClosed_closure

private theorem kineticWeakCapacityC2_integralOneOnFullSet {d : ℕ}
    (ν : Measure (GKEK.Phase d)) [IsFiniteMeasure ν]
    (S : Set (GKEK.Phase d)) (hS : ν Sᶜ = 0)
    (f : GKEK.Phase d → ℝ) (hf : ∀ x ∈ S, f x = 1) :
    ∫ x, f x ∂ν = (ν S).toReal := by
  have hae : f =ᵐ[ν] fun _ => (1 : ℝ) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hS] with x hx
    exact hf x (by simpa using hx)
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one, measureReal_def,
    measure_congr (ae_eq_univ.mpr hS)]

private theorem kineticWeakCapacityC2_integralZeroOnFullSet {d : ℕ}
    (ν : Measure (GKEK.Phase d)) (S : Set (GKEK.Phase d)) (hS : ν Sᶜ = 0)
    (f : GKEK.Phase d → ℝ) (hf : ∀ x ∈ S, f x = 0) :
    ∫ x, f x ∂ν = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hS] with x hx
  exact hf x (by simpa using hx)

private theorem kineticWeakCapacityC2_extendEquation {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    [IsFiniteMeasure (GKEK.gibbs U ε)]
    (direction : GKEK.KineticOperatorDirection) (u : GKEK.Phase d → ℝ)
    (hmem : MemLp u (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (hrange : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (ν₁ ν₂ : Measure (GKEK.Phase d)) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (heq : ∀ ψ, GKEK.IsPhaseTest ψ →
      GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε u ψ =
        ∫ x, ψ x ∂ν₁ - ∫ x, ψ x ∂ν₂)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseC2Test φ) :
    GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε u φ =
      ∫ x, φ x ∂ν₁ - ∫ x, φ x ∂ν₂ := by
  obtain ⟨ψ, K, hK, hφK, hψData, hderiv⟩ :=
    kineticWeakCapacityC2Approximation φ hφ
  have hψ (n : ℕ) : GKEK.IsPhaseTest (ψ n) := (hψData n).1
  have hψK (n : ℕ) : tsupport (ψ n) ⊆ K := (hψData n).2
  have hvalueConv : ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n in atTop, ∀ x, |ψ n x - φ x| < δ := by
    intro δ hδ
    filter_upwards [hderiv 0 (by norm_num) δ hδ] with n hn x
    have hiter := iteratedFDeriv_sub (i := 0)
      ((hψ n).1.of_le (by norm_num)) (hφ.1.of_le (by norm_num))
    have hnorm :
        ‖iteratedFDeriv ℝ 0 (ψ n) x - iteratedFDeriv ℝ 0 φ x‖ =
          |ψ n x - φ x| := by
      change ‖(iteratedFDeriv ℝ 0 (ψ n) - iteratedFDeriv ℝ 0 φ) x‖ = _
      rw [← hiter, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      simp only [Pi.sub_apply]
    simpa only [hnorm] using hn x
  have hν₁conv := @kineticWeakCapacityC2_measureIntegralTendsto d ν₁
    (inferInstance : IsFiniteMeasure ν₁) ψ hψ φ hφ K hK hψK hφK
    (fun δ hδ => (hvalueConv δ hδ).mono fun n hn x hx => hn x)
  have hν₂conv := @kineticWeakCapacityC2_measureIntegralTendsto d ν₂
    (inferInstance : IsFiniteMeasure ν₂) ψ hψ φ hφ K hK hψK hφK
    (fun δ hδ => (hvalueConv δ hδ).mono fun n hn x hx => hn x)
  have hmeasure : Tendsto
      (fun n => (∫ x, ψ n x ∂ν₁) - ∫ x, ψ n x ∂ν₂) atTop
      (𝓝 ((∫ x, φ x ∂ν₁) - ∫ x, φ x ∂ν₂)) := hν₁conv.sub hν₂conv
  have hpair := kineticWeakCapacityC2_pairingTendsto U hUlip γ ε hγ hε
    direction u hmem hrange ψ hψ φ hφ K hK hψK hφK hderiv
  exact tendsto_nhds_unique
    (Tendsto.congr' (Filter.Eventually.of_forall fun n => heq (ψ n) (hψ n)) hpair)
    hmeasure

/-- C² extension of the kinetic weak-capacity pairings. The c2 tests step in the proof of Lemma
(ca:lem:kinetic-weak-capacity). -/
theorem kineticWeakCapacityC2Tests {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (A B : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1)
    (h hStar : GKEK.Phase d → ℝ)
    (hrange : ∀ x, 0 ≤ h x ∧ h x ≤ 1 ∧ 0 ≤ hStar x ∧ hStar x ≤ 1)
    (hmem : MemLp h (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧
      MemLp hStar (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (μA μB ηA ηB : Measure (GKEK.Phase d))
    (hfinite : IsFiniteMeasure μA ∧ IsFiniteMeasure μB ∧
      IsFiniteMeasure ηA ∧ IsFiniteMeasure ηB)
    (hsupport : μA (frontier A.1)ᶜ = 0 ∧ μB (frontier B.1)ᶜ = 0 ∧
      ηA (frontier A.1)ᶜ = 0 ∧ ηB (frontier B.1)ᶜ = 0)
    (heq : ∀ ψ, GKEK.IsPhaseTest ψ →
      GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε h ψ =
        ∫ x, ψ x ∂μA - ∫ x, ψ x ∂μB)
    (heqStar : ∀ ψ, GKEK.IsPhaseTest ψ →
      GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε hStar ψ =
        ∫ x, ψ x ∂ηA - ∫ x, ψ x ∂ηB)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseC2Test φ) :
    ∃ φn : ℕ → GKEK.Phase d → ℝ,
      (∀ n, GKEK.IsPhaseTest (φn n)) ∧
      (∃ K, IsCompact K ∧ tsupport φ ⊆ K ∧
        (∀ n, tsupport (φn n) ⊆ K) ∧
        ∀ m : ℕ, m ≤ 2 → ∀ δ : ℝ, 0 < δ →
          ∀ᶠ n in atTop, ∀ x ∈ K,
            ‖iteratedFDeriv ℝ m (φn n) x - iteratedFDeriv ℝ m φ x‖ < δ) ∧
      (∀ K, IsCompact K → ∀ δ : ℝ, 0 < δ →
        ∀ᶠ n in atTop, ∀ x ∈ K,
          |GKEK.generator U γ ε (fun z => (φn n) z.2) (0, x) -
            GKEK.generator U γ ε (fun z => φ z.2) (0, x)| < δ) ∧
      (∀ K, IsCompact K → ∀ δ : ℝ, 0 < δ →
        ∀ᶠ n in atTop, ∀ x ∈ K,
          |GKEK.adjOp U γ ε (fun z => (φn n) z.2) (0, x) -
            GKEK.adjOp U γ ε (fun z => φ z.2) (0, x)| < δ) ∧
      (GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε h φ =
        ∫ x, φ x ∂μA - ∫ x, φ x ∂μB) ∧
      (GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε hStar φ =
        ∫ x, φ x ∂ηA - ∫ x, φ x ∂ηB) ∧
      ∀ f, GKEK.Internal.Capacity.IsKineticBoundaryC2Lifting A.1 B.1 f →
        ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A.1 μA) =
          GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε h f ∧
        ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A.1 ηA) =
          GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε hStar f := by
  have _hAB := hAB
  have hfiniteGibbs : IsFiniteMeasure (GKEK.gibbs U ε) :=
    kineticWeakCapacityC2_gibbsFinite hd U hUlip hU0 hUconf ε hε
  obtain ⟨ψ, K, hK, hφK, hψData, hderiv⟩ :=
    kineticWeakCapacityC2Approximation φ hφ
  have hψ (n : ℕ) : GKEK.IsPhaseTest (ψ n) := (hψData n).1
  have hψK (n : ℕ) : tsupport (ψ n) ⊆ K := (hψData n).2
  have hFwdC2 := @kineticWeakCapacityC2_extendEquation d U hUlip γ ε hγ hε
    hfiniteGibbs .forward h hmem.1
    (fun x => ⟨(hrange x).1, (hrange x).2.1⟩) μA μB hfinite.1 hfinite.2.1
    heq φ hφ
  have hAdjC2 := @kineticWeakCapacityC2_extendEquation d U hUlip γ ε hγ hε
    hfiniteGibbs .adjoint hStar hmem.2
    (fun x => ⟨(hrange x).2.2.1, (hrange x).2.2.2⟩) ηA ηB hfinite.2.2.1 hfinite.2.2.2
    heqStar φ hφ
  refine ⟨ψ, hψ, ?_, ?_, ?_, hFwdC2, hAdjC2, ?_⟩
  · refine ⟨K, hK, hφK, hψK, ?_⟩
    intro m hm δ hδ
    filter_upwards [hderiv m hm δ hδ] with n hn x hx
    exact hn x
  · intro K' hK' δ hδ
    simpa only [GKEK.gibbsAdjointTestOperator, GKEK.KineticOperatorDirection.adjoint]
      using kineticWeakCapacityC2_operatorTendsto U γ ε hUlip φ hφ ψ hψ hderiv
        .adjoint K' hK' δ hδ
  · intro K' hK' δ hδ
    simpa only [GKEK.gibbsAdjointTestOperator, GKEK.KineticOperatorDirection.forward]
      using kineticWeakCapacityC2_operatorTendsto U γ ε hUlip φ hφ ψ hψ hderiv
        .forward K' hK' δ hδ
  · intro f hf
    rcases hf with ⟨hfC2, OA, OB, hOA, hOB, hAsub, hBsub, _, hfone, hfzero⟩
    have hAcl : IsClosed A.1 := kineticWeakCapacityC2_isClosed A
    have hBcl : IsClosed B.1 := kineticWeakCapacityC2_isClosed B
    have hfrontA : frontier A.1 ⊆ A.1 := frontier_subset_iff_isClosed.mpr hAcl
    have hfrontB : frontier B.1 ⊆ B.1 := frontier_subset_iff_isClosed.mpr hBcl
    have hfoneA : ∀ x ∈ frontier A.1, f x = 1 :=
      fun x hx => hfone x (hAsub (hfrontA hx))
    have hfzeroB : ∀ x ∈ frontier B.1, f x = 0 :=
      fun x hx => hfzero x (hBsub (hfrontB hx))
    have hfoneEta : ∀ x ∈ frontier A.1, f x = 1 := hfoneA
    have hfzeroEta : ∀ x ∈ frontier B.1, f x = 0 := hfzeroB
    have hIntMuA :
        ∫ x, f x ∂μA = (μA (frontier A.1)).toReal :=
      @kineticWeakCapacityC2_integralOneOnFullSet d μA hfinite.1
        (frontier A.1) hsupport.1 f hfoneA
    have hIntMuB : ∫ x, f x ∂μB = 0 :=
      kineticWeakCapacityC2_integralZeroOnFullSet μB (frontier B.1)
        hsupport.2.1 f hfzeroB
    have hIntEtaA :
        ∫ x, f x ∂ηA = (ηA (frontier A.1)).toReal :=
      @kineticWeakCapacityC2_integralOneOnFullSet d ηA hfinite.2.2.1
        (frontier A.1) hsupport.2.2.1 f hfoneEta
    have hIntEtaB : ∫ x, f x ∂ηB = 0 :=
      kineticWeakCapacityC2_integralZeroOnFullSet ηB (frontier B.1)
        hsupport.2.2.2 f hfzeroEta
    have hFwdLift := @kineticWeakCapacityC2_extendEquation d U hUlip γ ε hγ hε
      hfiniteGibbs .forward h hmem.1
      (fun x => ⟨(hrange x).1, (hrange x).2.1⟩) μA μB hfinite.1 hfinite.2.1
      heq f hfC2
    have hAdjLift := @kineticWeakCapacityC2_extendEquation d U hUlip γ ε hγ hε
      hfiniteGibbs .adjoint hStar hmem.2
      (fun x => ⟨(hrange x).2.2.1, (hrange x).2.2.2⟩) ηA ηB hfinite.2.2.1 hfinite.2.2.2
      heqStar f hfC2
    constructor
    · change ENNReal.toReal (μA (frontier A.1)) = _
      rw [← hIntMuA]
      simpa [hIntMuB] using hFwdLift.symm
    · change ENNReal.toReal (ηA (frontier A.1)) = _
      rw [← hIntEtaA]
      simpa [hIntEtaB] using hAdjLift.symm

end GKEK.Internal.Capacity

end
