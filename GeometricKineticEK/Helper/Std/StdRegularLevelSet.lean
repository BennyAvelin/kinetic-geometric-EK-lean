/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import GeometricKineticEK.Frozen.Defs.IsC1Hypersurface

/-!
# Regular level sets
-/

@[expose] public noncomputable section

open Set Filter Metric Topology
open scoped ContDiff

namespace GKEK.Internal.Std
private def rlsChartToTangentNormal (m : ℕ) :
    GKEK.Chart m ≃L[ℝ] EuclideanSpace ℝ (Fin m) × ℝ :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin m))).trans
    (ContinuousLinearEquiv.prodComm ℝ ℝ (EuclideanSpace ℝ (Fin m)))

private def rlsFinOneSumEquiv (m : ℕ) : Fin (m + 1) ≃ Fin 1 ⊕ Fin m :=
  (finCongr (by omega : m + 1 = 1 + m)).trans finSumFinEquiv.symm

private def rlsFinOneToReal : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
  { (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toLinearEquiv with
    norm_map' := by
      intro x
      rw [EuclideanSpace.norm_eq]
      simp [PiLp.equivOfUnique, Real.sqrt_sq_eq_abs] }

private noncomputable def rlsOrthonormalBasisToChart
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ E) : E ≃ₗᵢ[ℝ] GKEK.Chart m := by
  exact b.repr.trans
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (rlsFinOneSumEquiv m)).trans
      ((PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin 1 ⊕ Fin m => ℝ)).trans
        (LinearIsometryEquiv.withLpProdCongr 2 rlsFinOneToReal
          (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin m))))))

private theorem rlsOrthonormalBasisToChart_normal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ E) :
    (WithLp.ofLp (rlsOrthonormalBasisToChart b (b 0))).1 = 1 ∧
      (WithLp.ofLp (rlsOrthonormalBasisToChart b (b 0))).2 = 0 := by
  have hzero : finSumFinEquiv.symm (0 : Fin (1 + m)) = Sum.inl (0 : Fin 1) := by
    rw [show (0 : Fin (1 + m)) = Fin.castAdd m (0 : Fin 1) by
      apply Fin.ext
      rfl]
    exact finSumFinEquiv_symm_apply_castAdd 0
  have hzeroFun : (fun i : Fin m => (0 : ℝ)) = (0 : EuclideanSpace ℝ (Fin m)) := by
    funext i
    simp
  constructor
  · simp [rlsOrthonormalBasisToChart, rlsFinOneSumEquiv, rlsFinOneToReal,
      PiLp.sumPiLpEquivProdLpPiLp, LinearEquiv.sumPiEquivProdPi, hzero]
  · simp [rlsOrthonormalBasisToChart, rlsFinOneSumEquiv, rlsFinOneToReal,
      PiLp.sumPiLpEquivProdLpPiLp, LinearEquiv.sumPiEquivProdPi, hzero, hzeroFun]

private theorem rlsExistsOrthonormalBasisWithUnitVector
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ}
    (hm : Module.finrank ℝ E = m + 1) (v : E) (hv : ‖v‖ = 1) :
    ∃ b : OrthonormalBasis (Fin (m + 1)) ℝ E, b 0 = v := by
  have hOrtho : Orthonormal ℝ (({0} : Set (Fin (m + 1))).domRestrict (fun _ => v)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subsingleton.elim _ _
    subst j
    simp [hv]
  obtain ⟨b, hb⟩ :=
    Orthonormal.exists_orthonormalBasis_extension_of_card_eq
      (by rw [hm]; simp) (v := fun _ => v) (s := {0}) hOrtho
  exact ⟨b, hb 0 (by simp)⟩

private theorem rlsExtendContDiffAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (g : H → ℝ) (x : H)
    (hg : ContDiffAt ℝ 1 g x) :
    ∃ f : H → ℝ, ContDiff ℝ 1 f ∧
      ∃ r > 0, ∀ y ∈ Metric.ball x r, f y = g y := by
  obtain ⟨U, hU, hUC⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let W : Set H := Metric.ball x ε
  have hWC : ContDiffOn ℝ 1 g W := hUC.mono hball
  have hWopen : IsOpen W := Metric.isOpen_ball
  let β : ContDiffBump x := ⟨ε / 4, ε / 2, by linarith, by linarith⟩
  let f : H → ℝ := fun y => β y * g y
  have hβ : ContDiff ℝ 1 (β : H → ℝ) := β.contDiff
  have hf : ContDiff ℝ 1 f := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : dist y x ≤ ε / 2
    · have hyU : y ∈ W := Metric.mem_ball.mpr (by linarith)
      exact (hβ.contDiffAt.mul
        ((hWC y hyU).contDiffAt (hWopen.mem_nhds hyU)))
    · have hdist : ε / 2 < dist y x := lt_of_not_ge hy
      have hev : (fun w : H => f w) =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
        (Metric.eventually_nhds_iff).2
          ⟨(dist y x - ε / 2) / 2, half_pos (sub_pos.mpr hdist), by
            intro w hwy
            have hwy' : dist w y < (dist y x - ε / 2) / 2 := by
              simpa [Metric.mem_ball, dist_comm] using hwy
            have hstrict : ε / 2 < dist w x := by
              calc
                ε / 2 < dist y x - (dist y x - ε / 2) / 2 := by linarith
                _ ≤ dist w x := by
                  have htriangle := dist_triangle y w x
                  rw [dist_comm y w] at htriangle
                  linarith [hwy']
            have hzero : β w = 0 := β.zero_of_le_dist (le_of_lt hstrict)
            simp [f, hzero]⟩
      exact (contDiffAt_const).congr_of_eventuallyEq hev
  refine ⟨f, hf, ε / 4, by linarith, ?_⟩
  intro y hy
  have hyβ : y ∈ Metric.closedBall x β.rIn := by
    rw [Metric.mem_closedBall]
    exact le_of_lt (by simpa [dist_comm] using (Metric.mem_ball.mp hy))
  simp [f, β.one_of_mem_closedBall hyβ]

private theorem rlsLocalRegularLevelGraph
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (hm : Module.finrank ℝ E = m + 1)
    (S : Set E) (z : E) (g : E → ℝ)
    (hg : ContDiffAt ℝ 1 g z) (hD : fderiv ℝ g z ≠ 0) (hgz : g z = 0)
    (hS : ∀ᶠ y in 𝓝 z, (y ∈ S ↔ g y = 0)) :
    ∃ Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m,
      ∃ f : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ 1 f ∧
        ∃ V ∈ 𝓝 z, ∀ y ∈ V,
          (y ∈ S ↔ (WithLp.ofLp (Ψ y)).1 = f (WithLp.ofLp (Ψ y)).2) := by
  classical
  let D : E →L[ℝ] ℝ := fderiv ℝ g z
  have hD' : D ≠ 0 := hD
  obtain ⟨v, hvD⟩ : ∃ v : E, D v ≠ 0 := by
    by_contra h
    apply hD'
    ext w
    exact not_ne_iff.mp (not_exists.mp h w)
  have hv : v ≠ 0 := by
    intro hv0
    subst v
    simp at hvD
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvnorm)]
    exact inv_mul_cancel₀ hvnorm.ne'
  have huD : D u ≠ 0 := by
    dsimp [u]
    rw [map_smul]
    exact mul_ne_zero (inv_ne_zero hvnorm.ne') hvD
  obtain ⟨b, hb⟩ := rlsExistsOrthonormalBasisWithUnitVector hm u hu
  let ψ₀ : E ≃ᵃⁱ[ℝ] GKEK.Chart m :=
    (rlsOrthonormalBasisToChart b).toAffineIsometryEquiv
  let Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m :=
    ψ₀.trans (AffineIsometryEquiv.constVAdd ℝ (V := GKEK.Chart m)
      (GKEK.Chart m) (-(ψ₀ z)))
  have hΨz : Ψ z = 0 := by
    simp [Ψ, ψ₀]
  let q : EuclideanSpace ℝ (Fin m) × ℝ → E := fun p =>
    Ψ.symm ((rlsChartToTangentNormal m).symm p)
  let coord : E → EuclideanSpace ℝ (Fin m) × ℝ := fun y =>
    rlsChartToTangentNormal m (Ψ y)
  let qLin : (EuclideanSpace ℝ (Fin m) × ℝ) ≃L[ℝ] E :=
    (rlsChartToTangentNormal m).symm.trans
      (Ψ.linearIsometryEquiv.symm.toContinuousLinearEquiv)
  have hΨsymm0 : Ψ.symm 0 = z := by
    rw [← hΨz, Ψ.symm_apply_apply]
  have hq0 : q (0, 0) = z := by
    have hzero : (0 : EuclideanSpace ℝ (Fin m) × ℝ) =
        rlsChartToTangentNormal m (Ψ z) := by simp [hΨz, rlsChartToTangentNormal]
    have hpairzero : (0 : EuclideanSpace ℝ (Fin m) × ℝ) = (0, 0) := by
      ext <;> simp
    change Ψ.symm ((rlsChartToTangentNormal m).symm (0, 0)) = z
    rw [← hpairzero, hzero]
    simp
  have hψsymm (w : GKEK.Chart m) : Ψ.symm w =
      Ψ.symm.linearIsometryEquiv w + z := by
    have h := Ψ.symm.map_vadd (0 : GKEK.Chart m) w
    simpa [hΨsymm0] using h
  have hqEq : q = fun p => qLin p + z := by
    funext p
    simp [q, qLin, hψsymm, show Ψ.symm.linearIsometryEquiv =
      Ψ.linearIsometryEquiv.symm by rfl]
  have hqder : HasFDerivAt q (qLin : (EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ] E)
      (0, 0) := by
    simpa [hqEq] using (qLin : (EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ] E).hasFDerivAt.add_const z
  have hverticalCoord :
      rlsChartToTangentNormal m (rlsOrthonormalBasisToChart b (b 0)) = (0, 1) := by
    rcases rlsOrthonormalBasisToChart_normal b with ⟨hfirst, hsecond⟩
    change ((WithLp.ofLp (rlsOrthonormalBasisToChart b (b 0))).2,
      (WithLp.ofLp (rlsOrthonormalBasisToChart b (b 0))).1) = (0, 1)
    exact Prod.ext hsecond hfirst
  have hqv : qLin (0, 1) = b 0 := by
    have hpre : (rlsChartToTangentNormal m).symm (0, 1) =
        rlsOrthonormalBasisToChart b (b 0) := by
      apply (rlsChartToTangentNormal m).injective
      simpa using hverticalCoord.symm
    calc
      qLin (0, 1) = Ψ.linearIsometryEquiv.symm
          ((rlsChartToTangentNormal m).symm (0, 1)) := by simp [qLin]
      _ = Ψ.linearIsometryEquiv.symm (rlsOrthonormalBasisToChart b (b 0)) := by rw [hpre]
      _ = b 0 := by
        have hlin : Ψ.linearIsometryEquiv = rlsOrthonormalBasisToChart b := by
          rfl
        rw [hlin]
        exact (rlsOrthonormalBasisToChart b).symm_apply_apply (b 0)
  have hqv' (r : ℝ) : qLin (0, r) = r • b 0 := by
    have h := qLin.map_smul r (0, 1)
    simpa [hqv] using h
  have hDz : D (b 0) ≠ 0 := by simpa [hb] using huD
  let G : EuclideanSpace ℝ (Fin m) × ℝ → ℝ := fun p => g (q p)
  have hG : ContDiffAt ℝ 1 G (0, 0) := by
    have hqcd : ContDiff ℝ 1 q := by
      rw [hqEq]
      exact qLin.contDiff.add contDiff_const
    have hg' : ContDiffAt ℝ 1 g (q (0, 0)) := by simpa [hq0] using hg
    exact hg'.comp (0, 0) hqcd.contDiffAt
  have hG0 : G (0, 0) = 0 := by simp [G, hq0, hgz]
  have hGder : HasFDerivAt G (D.comp qLin.toContinuousLinearMap) (0, 0) := by
    have hgder : HasFDerivAt g D z := by
      exact (hg.differentiableAt (by norm_num)).hasFDerivAt
    have hgder' : HasFDerivAt g D (q (0, 0)) := by simpa [hq0] using hgder
    have h := hgder'.comp (0, 0) hqder
    change HasFDerivAt (g ∘ q) (D.comp qLin.toContinuousLinearMap) (0, 0) at h
    simpa [Function.comp_def] using h
  have hGder' : fderiv ℝ G (0, 0) = D.comp qLin.toContinuousLinearMap := hGder.fderiv
  let A : ℝ →L[ℝ] ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight (D (b 0))
  have hvertical :
      (fderiv ℝ G (0, 0)).comp (ContinuousLinearMap.inr ℝ
        (EuclideanSpace ℝ (Fin m)) ℝ) = A := by
    rw [hGder']
    apply ContinuousLinearMap.ext
    intro r
    change D (qLin (0, r)) = r * D (b 0)
    rw [hqv' r]
    simp [map_smul, smul_eq_mul]
  have hA : A.IsInvertible := by
    let Ainv : ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (D (b 0))⁻¹
    refine ContinuousLinearMap.IsInvertible.of_inverse (f := A) (g := Ainv) ?_ ?_
    · ext; simp [A, Ainv, hDz]
    · ext; simp [A, Ainv, hDz]
  have hvertInv :
      ((fderiv ℝ G (0, 0)).comp (ContinuousLinearMap.inr ℝ
        (EuclideanSpace ℝ (Fin m)) ℝ)).IsInvertible := by
    rw [hvertical]
    exact hA
  have hIfunc : (1 : ℕ∞ω) ≠ 0 := by norm_num
  let F : EuclideanSpace ℝ (Fin m) → ℝ := hG.implicitFunction hIfunc hvertInv
  have hF : ContDiffAt ℝ 1 F 0 := hG.contDiffAt_implicitFunction hIfunc hvertInv
  obtain ⟨f, hf, r, hr, hfr⟩ := rlsExtendContDiffAt F 0 hF
  have hIFT : ∀ᶠ p in 𝓝 ((0 : EuclideanSpace ℝ (Fin m)), (0 : ℝ)),
      (G p = 0 ↔ F p.1 = p.2) := by
    filter_upwards [hG.eventually_apply_eq_iff_implicitFunction hIfunc hvertInv] with p hp
    simpa [hG0, F] using hp
  have hTang : {p : EuclideanSpace ℝ (Fin m) × ℝ | p.1 ∈ Metric.ball 0 r} ∈
      𝓝 ((0 : EuclideanSpace ℝ (Fin m)), (0 : ℝ)) := by
    exact (continuous_fst.continuousAt).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
  let U : Set (EuclideanSpace ℝ (Fin m) × ℝ) :=
    {p | (G p = 0 ↔ F p.1 = p.2)} ∩ {p | p.1 ∈ Metric.ball 0 r}
  have hU : U ∈ 𝓝 ((0 : EuclideanSpace ℝ (Fin m)), (0 : ℝ)) := by
    exact Filter.inter_mem hIFT hTang
  have hcoordCont : Continuous coord := by
    exact (rlsChartToTangentNormal m).continuous.comp Ψ.continuous
  have hcoord0 : coord z = (0, 0) := by
    change rlsChartToTangentNormal m (Ψ z) = (0, 0)
    rw [hΨz]
    simp [rlsChartToTangentNormal]
    rfl
  let V : Set E := coord ⁻¹' U ∩ {y | y ∈ S ↔ g y = 0}
  have hV : V ∈ 𝓝 z := by
    have hp : coord ⁻¹' U ∈ 𝓝 z := by
      have hU' : U ∈ 𝓝 (coord z) := by simpa [hcoord0] using hU
      exact hcoordCont.continuousAt.preimage_mem_nhds hU'
    exact Filter.inter_mem hp hS
  refine ⟨Ψ, f, hf, V, hV, ?_⟩
  intro y hy
  have hyU : coord y ∈ U := hy.1
  have hyS : y ∈ S ↔ g y = 0 := hy.2
  have hGp : G (coord y) = g y := by
    simp [G, q, coord]
  have hIFTy := hyU.1
  have hball : (coord y).1 ∈ Metric.ball 0 r := hyU.2
  have hgraph : G (coord y) = 0 ↔ F (coord y).1 = (coord y).2 := hIFTy
  have hextend : f (coord y).1 = F (coord y).1 := hfr (coord y).1 hball
  have hpair : coord y = ((WithLp.ofLp (Ψ y)).2, (WithLp.ofLp (Ψ y)).1) := by
    rfl
  constructor
  · intro hyS'
    have hGzero : G (coord y) = 0 := by rw [hGp, hyS.mp hyS']
    have hFnormal : F (coord y).1 = (coord y).2 := hgraph.mp hGzero
    have hfnormal : f (coord y).1 = (coord y).2 := by rw [hextend]; exact hFnormal
    simpa [hpair] using hfnormal.symm
  · intro hyGraph
    have hFnormal : F (coord y).1 = (coord y).2 := by
      rw [← hextend]
      simpa [hpair] using hyGraph.symm
    have hGzero : G (coord y) = 0 := hgraph.mpr hFnormal
    apply hyS.mpr
    rw [← hGp]
    exact hGzero

set_option linter.style.haveILetI false in

/-- The level set of a `C¹` function at a regular value is a closed embedded boundaryless
hypersurface. The regular level set theorem and Definition (def:ek-geometry). -/
theorem regularLevelSet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} (hm : Module.finrank ℝ E = m + 1) (f : E → ℝ) (c : ℝ)
    (hf : ContDiff ℝ 1 f) (hreg : ∀ x, f x = c → fderiv ℝ f x ≠ 0) :
    GKEK.IsC1Hypersurface {x | f x = c} hm := by
  refine ⟨isClosed_eq hf.continuous continuous_const, ?_⟩
  intro z hz
  have hzero : f z - c = 0 := sub_eq_zero.mpr hz
  have hcont : ContDiffAt ℝ 1 (fun x : E => f x - c) z :=
    (ContDiff.contDiffAt hf).sub contDiffAt_const
  have hderiv : fderiv ℝ (fun x : E => f x - c) z ≠ 0 := by
    simpa only [fderiv_sub_const] using hreg z hz
  have hlevel : ∀ᶠ y in 𝓝 z,
      (y ∈ {x | f x = c} ↔ (fun x : E => f x - c) y = 0) := by
    filter_upwards [] with y
    simp only [sub_eq_zero]
  exact rlsLocalRegularLevelGraph hm {x | f x = c} z (fun x => f x - c)
    hcont hderiv hzero hlevel

end GKEK.Internal.Std

end
