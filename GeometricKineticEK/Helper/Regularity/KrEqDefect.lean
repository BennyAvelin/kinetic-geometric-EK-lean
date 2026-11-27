/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrEqSub
public import GeometricKineticEK.Helper.Std.StdPositiveDistributionRadon

/-! # Positive defect measure for weak subsolutions -/

@[expose] public noncomputable section

open MeasureTheory TopologicalSpace
open scoped Distributions CompactlySupported ContDiff ENNReal CompactConvergenceCLM

namespace GKEK.Internal.Regularity

private theorem krEqDefectFDerivAffineCompApply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : F → ℝ) (L : E →L[ℝ] F) (a : F) (x v : E)
    (hg : DifferentiableAt ℝ g (L x + a)) :
    fderiv ℝ (fun y => g (L y + a)) x v = fderiv ℝ g (L x + a) (L v) := by
  have hA : HasFDerivAt (fun y : E => L y + a) L x :=
    (L.hasFDerivAt (x := x)).add_const a
  rw [show (fun y : E => g (L y + a)) = g ∘ (fun y => L y + a) by rfl,
    fderiv_comp x hg hA.differentiableAt, hA.fderiv]
  rfl

private theorem krEqDefectPhaseMkAdd {d : ℕ} (q₁ q₂ p₁ p₂ : GKEK.Pos d) :
    GKEK.Phase.mk (q₁ + q₂) (p₁ + p₂) =
      GKEK.Phase.mk q₁ p₁ + GKEK.Phase.mk q₂ p₂ := by
  apply WithLp.ofLp_injective
  simp [GKEK.Phase.mk, WithLp.ofLp_add]

private theorem krEqDefectPhaseMkQP {d : ℕ} (x : GKEK.Phase d) :
    GKEK.Phase.mk x.q x.p = x := by
  apply WithLp.ofLp_injective
  rfl

private theorem krEqDefectPhaseMkZero {d : ℕ} :
    (GKEK.Phase.mk (0 : GKEK.Pos d) 0 : GKEK.Phase d) = 0 := by
  apply WithLp.ofLp_injective
  rfl

private def krEqDefectPhasePairLinear {d : ℕ}
    (A B : GKEK.Pos d →L[ℝ] GKEK.Pos d) : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm :
    GKEK.Pos d × GKEK.Pos d →L[ℝ] GKEK.Phase d).comp (A.prod B)

private theorem krEqDefectPhasePairLinearApply {d : ℕ}
    (A B : GKEK.Pos d →L[ℝ] GKEK.Pos d) (v : GKEK.Pos d) :
    krEqDefectPhasePairLinear A B v = GKEK.Phase.mk (A v) (B v) := rfl

private def krEqDefectPhaseIntoSpaceTime {d : ℕ}
    (A : GKEK.Pos d →L[ℝ] GKEK.Phase d) :
    GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) :=
  (0 : GKEK.Pos d →L[ℝ] ℝ).prod A

private theorem krEqDefectGradientCoordinate {d : ℕ} (g : GKEK.Pos d → ℝ)
    (x : GKEK.Pos d) (i : Fin d) :
    gradient g x i = fderiv ℝ g x (EuclideanSpace.single i 1) := by
  calc
    gradient g x i = inner ℝ (gradient g x) (EuclideanSpace.single i 1) := by
      rw [EuclideanSpace.inner_single_right]
      simp
    _ = fderiv ℝ g x (EuclideanSpace.single i 1) := inner_gradient_left

private theorem krEqDefectQSliceFDeriv {d : ℕ}
    (g : ℝ × GKEK.Phase d → ℝ) (t : ℝ) (q p e : GKEK.Pos d)
    (hg : DifferentiableAt ℝ g (t, GKEK.Phase.mk q p)) :
    fderiv ℝ (fun x : GKEK.Pos d => g (t, GKEK.Phase.mk x p)) q e =
      fderiv ℝ g (t, GKEK.Phase.mk q p) (0, GKEK.Phase.mk e 0) := by
  let A : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
    krEqDefectPhasePairLinear (ContinuousLinearMap.id ℝ (GKEK.Pos d)) 0
  let L : GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) := krEqDefectPhaseIntoSpaceTime A
  let a : ℝ × GKEK.Phase d := (t, GKEK.Phase.mk 0 p)
  have hmap (x : GKEK.Pos d) : L x + a = (t, GKEK.Phase.mk x p) := by
    apply Prod.ext
    · simp [L, krEqDefectPhaseIntoSpaceTime, a]
    · change A x + GKEK.Phase.mk 0 p = GKEK.Phase.mk x p
      rw [krEqDefectPhasePairLinearApply, ← krEqDefectPhaseMkAdd]
      simp
  have hpoint : L q + a = (t, GKEK.Phase.mk q p) := hmap q
  have hcomp := krEqDefectFDerivAffineCompApply g L a q e
    (by simpa [hpoint] using hg)
  have hfun : (fun x : GKEK.Pos d => g (t, GKEK.Phase.mk x p)) =
      fun x => g (L x + a) := by
    funext x
    rw [hmap]
  rw [hfun, hcomp, hpoint]
  calc
    _ = fderiv ℝ g (t, GKEK.Phase.mk q p) (0, A e) := by rfl
    _ = fderiv ℝ g (t, GKEK.Phase.mk q p) (0, GKEK.Phase.mk e 0) := by
      congr 2

private theorem krEqDefectPSliceFDeriv {d : ℕ}
    (g : ℝ × GKEK.Phase d → ℝ) (t : ℝ) (q p e : GKEK.Pos d)
    (hg : DifferentiableAt ℝ g (t, GKEK.Phase.mk q p)) :
    fderiv ℝ (fun x : GKEK.Pos d => g (t, GKEK.Phase.mk q x)) p e =
      fderiv ℝ g (t, GKEK.Phase.mk q p) (0, GKEK.Phase.mk 0 e) := by
  let A : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
    krEqDefectPhasePairLinear 0 (ContinuousLinearMap.id ℝ (GKEK.Pos d))
  let L : GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) := krEqDefectPhaseIntoSpaceTime A
  let a : ℝ × GKEK.Phase d := (t, GKEK.Phase.mk q 0)
  have hmap (x : GKEK.Pos d) : L x + a = (t, GKEK.Phase.mk q x) := by
    apply Prod.ext
    · simp [L, krEqDefectPhaseIntoSpaceTime, a]
    · change A x + GKEK.Phase.mk q 0 = GKEK.Phase.mk q x
      rw [krEqDefectPhasePairLinearApply, ← krEqDefectPhaseMkAdd]
      simp
  have hpoint : L p + a = (t, GKEK.Phase.mk q p) := hmap p
  have hcomp := krEqDefectFDerivAffineCompApply g L a p e
    (by simpa [hpoint] using hg)
  have hfun : (fun x : GKEK.Pos d => g (t, GKEK.Phase.mk q x)) =
      fun x => g (L x + a) := by
    funext x
    rw [hmap]
  rw [hfun, hcomp, hpoint]
  calc
    _ = fderiv ℝ g (t, GKEK.Phase.mk q p) (0, A e) := by rfl
    _ = fderiv ℝ g (t, GKEK.Phase.mk q p) (0, GKEK.Phase.mk 0 e) := by
      congr 2

private theorem krEqDefectTimeDerivative {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (z : ℝ × GKEK.Phase d) :
    GKEK.dT φ z = fderiv ℝ φ z (1, GKEK.Phase.mk 0 0) := by
  let L : ℝ →L[ℝ] (ℝ × GKEK.Phase d) :=
    (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] GKEK.Phase d)
  let a : ℝ × GKEK.Phase d := (0, z.2)
  have hpoint : L z.1 + a = z := by simp [L, a]
  have hcomp := krEqDefectFDerivAffineCompApply φ L a z.1 1
    (by simpa [hpoint] using hφ.contDiffAt.differentiableAt (by norm_num))
  have hline : (fun t : ℝ => φ (t, z.2)) = fun t => φ (L t + a) := by
    funext t
    simp [L, a]
  have hlineSmooth : ContDiff ℝ ∞ (fun t : ℝ => φ (t, z.2)) := by
    apply hφ.comp
    fun_prop
  rw [GKEK.dT, hline]
  change deriv (fun t : ℝ => φ (L t + a)) z.1 = _
  calc
    deriv (fun t : ℝ => φ (L t + a)) z.1 =
        fderiv ℝ (fun t : ℝ => φ (L t + a)) z.1 1 :=
      (fderiv_apply_one_eq_deriv
        (f := fun t : ℝ => φ (L t + a)) (x := z.1)).symm
    _ = fderiv ℝ φ z (1, GKEK.Phase.mk 0 0) := by
      simpa [L, a, krEqDefectPhaseMkZero] using hcomp

private theorem krEqDefectGradQCoordinate {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (z : ℝ × GKEK.Phase d) (i : Fin d) :
    GKEK.gradQ φ z i =
      fderiv ℝ φ z (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0) := by
  unfold GKEK.gradQ
  rw [krEqDefectGradientCoordinate]
  exact krEqDefectQSliceFDeriv φ z.1 z.2.q z.2.p
    (EuclideanSpace.single i 1)
    (by simpa [krEqDefectPhaseMkQP] using hφ.contDiffAt.differentiableAt (by norm_num))

private theorem krEqDefectGradPCoordinate {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (z : ℝ × GKEK.Phase d) (i : Fin d) :
    GKEK.gradP φ z i =
      fderiv ℝ φ z (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
  unfold GKEK.gradP
  rw [krEqDefectGradientCoordinate]
  exact krEqDefectPSliceFDeriv φ z.1 z.2.q z.2.p
    (EuclideanSpace.single i 1)
    (by simpa [krEqDefectPhaseMkQP] using hφ.contDiffAt.differentiableAt (by norm_num))

private theorem krEqDefectInnerCoordinateSum {d : ℕ} (x y : GKEK.Pos d) :
    inner ℝ x y = ∑ i : Fin d, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

private theorem krEqDefectMomentumCoordinateContDiff {d : ℕ} (i : Fin d) :
    ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p i) := by
  have hp : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => (WithLp.ofLp z.2).2)
    exact WithLp.contDiff_ofLp.snd.comp contDiff_snd
  have hproj : ContDiff ℝ ∞
      (fun z : ℝ × GKEK.Phase d => (EuclideanSpace.proj (𝕜 := ℝ) i) (z.2.p)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hp
  convert hproj using 1
  funext z
  rfl

private def krEqDefectMomentumCoordinate {d : ℕ} (i : Fin d) :
    ℝ × GKEK.Phase d → ℝ := fun z => z.2.p i

private def krEqDefectMomentumMultiplicationCLM {d : ℕ}
    (Ω : Opens (ℝ × GKEK.Phase d)) (i : Fin d) :
    TestFunction Ω ℝ ⊤ →L[ℝ] TestFunction Ω ℝ ⊤ := by
  have hcoord : ContDiff ℝ ∞ (krEqDefectMomentumCoordinate i) := by
    change ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p i)
    exact krEqDefectMomentumCoordinateContDiff i
  exact TestFunction.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ)
    (g := krEqDefectMomentumCoordinate i) hcoord

private def krEqDefectQDerivativeCLM {d : ℕ}
    (Ω : Opens (ℝ × GKEK.Phase d)) (i : Fin d) :
    TestFunction Ω ℝ ⊤ →L[ℝ] TestFunction Ω ℝ ⊤ :=
  TestFunction.lineDerivCLM ℝ (n := ⊤) (k := ⊤)
    (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0)

private theorem krEqDefectMomentumMultiplicationCLM_apply {d : ℕ}
    (Ω : Opens (ℝ × GKEK.Phase d)) (i : Fin d)
    (ψ : TestFunction Ω ℝ ⊤) (z : ℝ × GKEK.Phase d) :
    (krEqDefectMomentumMultiplicationCLM Ω i ψ) z =
      ψ z * krEqDefectMomentumCoordinate i z := by
  unfold krEqDefectMomentumMultiplicationCLM
  simp [TestFunction.bilinLeftCLM_apply, ContinuousLinearMap.lsmul_apply,
    krEqDefectMomentumCoordinate]

private def krEqDefectTransportTestCLM {d : ℕ}
    (Ω : Opens (ℝ × GKEK.Phase d)) :
    TestFunction Ω ℝ ⊤ →L[ℝ] TestFunction Ω ℝ ⊤ :=
  TestFunction.lineDerivCLM ℝ (n := ⊤) (k := ⊤) (1, (0 : GKEK.Phase d)) +
    ∑ i : Fin d,
      krEqDefectMomentumMultiplicationCLM Ω i ∘L krEqDefectQDerivativeCLM Ω i

private def krEqDefectMomentumProjection {d : ℕ} :
    (ℝ × GKEK.Phase d →L[ℝ] ℝ) →L[ℝ] GKEK.Pos d := by
  let M : (ℝ × GKEK.Phase d →L[ℝ] ℝ) →L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearMap.pi fun i =>
      ContinuousLinearMap.apply ℝ ℝ
        (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap ∘L M

private def krEqDefectGradPTestCLM {d : ℕ}
    (Ω : Opens (ℝ × GKEK.Phase d)) :
    TestFunction Ω ℝ ⊤ →L[ℝ] TestFunction Ω (GKEK.Pos d) ⊤ :=
  TestFunction.postcompCLM krEqDefectMomentumProjection ∘L
    TestFunction.fderivCLM ℝ ⊤ ⊤

private theorem krEqDefectTransportTestCLM_apply {d : ℕ}
    (Ω : Opens (ℝ × GKEK.Phase d)) (ψ : TestFunction Ω ℝ ⊤) :
    (krEqDefectTransportTestCLM Ω ψ : ℝ × GKEK.Phase d → ℝ) =
      GKEK.kineticTransport ψ := by
  funext z
  unfold krEqDefectTransportTestCLM
  simp only [add_apply, sum_apply, ContinuousLinearMap.comp_apply]
  have htime :
      (TestFunction.lineDerivCLM ℝ (n := ⊤) (k := ⊤)
        (1, (0 : GKEK.Phase d)) ψ) z =
        lineDeriv ℝ ψ z (1, GKEK.Phase.mk 0 0) := by
    exact TestFunction.lineDerivCLM_apply_of_le (by simp)
  have hq (i : Fin d) :
      (krEqDefectQDerivativeCLM Ω i ψ) z =
        lineDeriv ℝ ψ z (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0) := by
    exact TestFunction.lineDerivCLM_apply_of_le (by simp)
  have hmul (i : Fin d) :=
    krEqDefectMomentumMultiplicationCLM_apply Ω i
      (krEqDefectQDerivativeCLM Ω i ψ) z
  have hdiff : DifferentiableAt ℝ ψ z := (ψ.contDiff).contDiffAt.differentiableAt (by norm_num)
  have hline (v : ℝ × GKEK.Phase d) :
      lineDeriv ℝ ψ z v = fderiv ℝ ψ z v := hdiff.lineDeriv_eq_fderiv
  rw [htime, GKEK.kineticTransport, krEqDefectInnerCoordinateSum]
  simp_rw [hmul, hq, hline, krEqDefectTimeDerivative ψ ψ.contDiff z,
    krEqDefectGradQCoordinate ψ ψ.contDiff z]
  simp [krEqDefectMomentumCoordinate, mul_comm]

private theorem krEqDefectGradPTestCLM_apply {d : ℕ}
    (Ω : Opens (ℝ × GKEK.Phase d)) (ψ : TestFunction Ω ℝ ⊤) :
    (krEqDefectGradPTestCLM Ω ψ : ℝ × GKEK.Phase d → GKEK.Pos d) =
      GKEK.gradP ψ := by
  funext z
  ext i
  simp only [krEqDefectGradPTestCLM, ContinuousLinearMap.comp_apply,
    TestFunction.postcompCLM_apply,
    TestFunction.fderivCLM_apply_of_le ψ (by simp), Function.comp_apply,
    krEqDefectMomentumProjection, ContinuousLinearMap.comp_apply]
  exact (krEqDefectGradPCoordinate ψ ψ.contDiff z i).symm

private theorem krEqDefectCoefficientOpNormBound {d : ℕ} {lam Λ : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ)
    (T : GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (hsym : ∀ x y, inner ℝ (T x) y = inner ℝ x (T y))
    (hquad : ∀ x, lam * ‖x‖ ^ 2 ≤ inner ℝ (T x) x ∧
      inner ℝ (T x) x ≤ Λ * ‖x‖ ^ 2) : ‖T‖ ≤ Λ := by
  have hSym : (T : GKEK.Pos d →ₗ[ℝ] GKEK.Pos d).IsSymmetric := hsym
  rw [T.norm_eq_iSup_rayleighQuotient hSym]
  change (⨆ x : GKEK.Pos d, |T.rayleighQuotient x|) ≤ Λ
  refine ciSup_le fun x => ?_
  by_cases hx : x = 0
  · simpa [hx] using hΛ
  have hxnorm : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hq : T.rayleighQuotient x = inner ℝ (T x) x / ‖x‖ ^ 2 := by
    simp [ContinuousLinearMap.rayleighQuotient,
      ContinuousLinearMap.reApplyInnerSelf_apply]
  rw [hq]
  apply abs_le.mpr
  constructor
  · have hnonneg : 0 ≤ inner ℝ (T x) x / ‖x‖ ^ 2 := by
      exact div_nonneg (by nlinarith [(hquad x).1]) (le_of_lt hxnorm)
    nlinarith [hnonneg]
  · exact (div_le_iff₀ hxnorm).2 (hquad x).2

private theorem krEqDefectAGLocallyMemLp {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (lam Λ : ℝ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.LocallyMemLpOn volume U G) :
    GKEK.LocallyMemLpOn volume U (fun z => A z (G z)) := by
  rcases hcoef with ⟨hlam, hlamΛ, hAmeas, _hBmeas, _hSmeas, hcoeffAE, _hSbound⟩
  have hΛ0 : 0 ≤ Λ := (le_of_lt hlam).trans hlamΛ
  have hcoeffA : ∀ᵐ z ∂volume, ‖A z‖ ≤ Λ := by
    filter_upwards [hcoeffAE] with z hz
    exact krEqDefectCoefficientOpNormBound hlam hΛ0 (A z) hz.1
      (fun x => hz.2.1 x)
  intro K hK hKU
  have hGmem : MemLp G (2 : ℝ≥0∞) (volume.restrict K) := hG K hK hKU
  have hcoeffAK : ∀ᵐ z ∂(volume.restrict K), ‖A z‖ ≤ Λ :=
    (ae_restrict_iff' hK.measurableSet).2 (hcoeffA.mono fun z hz _ => hz)
  have hAMem : MemLp A ⊤ (volume.restrict K) :=
    memLp_top_of_bound hAmeas.aestronglyMeasurable Λ hcoeffAK
  have hAGmeas : AEStronglyMeasurable (fun z => A z (G z)) (volume.restrict K) := by
    exact (ContinuousLinearMap.apply ℝ (GKEK.Pos d)).flip.aestronglyMeasurable_comp₂
      hAMem.aestronglyMeasurable hGmem.aestronglyMeasurable
  have hAGnorm : MemLp (fun z => ‖A z‖ * ‖G z‖) (2 : ℝ≥0∞)
      (volume.restrict K) := hAMem.norm.mul hGmem.norm
  have hAGmem : MemLp (fun z => A z (G z)) (2 : ℝ≥0∞)
      (volume.restrict K) := by
    apply hAGnorm.of_le hAGmeas
    filter_upwards with z
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using
      ContinuousLinearMap.le_opNorm (A z) (G z)
  exact hAGmem

private theorem krEqDefectBGLocallyMemLp {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (lam Λ : ℝ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.LocallyMemLpOn volume U G) :
    GKEK.LocallyMemLpOn volume U (fun z => inner ℝ (B z) (G z)) := by
  rcases hcoef with ⟨hlam, hlamΛ, _hAmeas, hBmeas, _hSmeas, hcoeffAE, _hSbound⟩
  have hΛ0 : 0 ≤ Λ := (le_of_lt hlam).trans hlamΛ
  have hcoeffB : ∀ᵐ z ∂volume, ‖B z‖ ≤ Λ := by
    filter_upwards [hcoeffAE] with z hz
    exact hz.2.2
  intro K hK hKU
  let μK : Measure (ℝ × GKEK.Phase d) := volume.restrict K
  have hGmem : MemLp G (2 : ℝ≥0∞) μK := hG K hK hKU
  have hcoeffBK : ∀ᵐ z ∂μK, ‖B z‖ ≤ Λ :=
    (ae_restrict_iff' hK.measurableSet).2 (hcoeffB.mono fun z hz _ => hz)
  have hBMem : MemLp B ⊤ μK :=
    memLp_top_of_bound hBmeas.aestronglyMeasurable Λ hcoeffBK
  have hBGmem : MemLp (fun z => inner ℝ (B z) (G z)) (2 : ℝ≥0∞) μK := by
    apply MemLp.of_bilin (inner ℝ) 1 hBMem hGmem continuous_inner
    filter_upwards with z
    simpa using nnNorm_inner_le_nnNorm (B z) (G z)
  exact hBGmem

set_option linter.style.haveILetI false in
private theorem krEqDefectSLocallyMemLp {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (S : ℝ × GKEK.Phase d → ℝ)
    (hS : GKEK.EssentiallyBoundedOn volume Set.univ S) :
    GKEK.LocallyMemLpOn volume U S := by
  have hSvol : MemLp S ⊤ volume := by
    change MemLp S ⊤ (volume.restrict Set.univ) at hS
    simpa using hS
  intro K hK hKU
  have hSKtop : MemLp S ⊤ (volume.restrict K) :=
    hSvol.mono_measure Measure.restrict_le_self
  have hKfinite : volume K < (∞ : ℝ≥0∞) := hK.measure_lt_top
  letI instKrEqDefectSFiniteMeasureOnCompact : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hKfinite⟩
  exact hSKtop.mono_exponent (by norm_num)

private theorem krEqDefectSumLocallyMemLp {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (f g : ℝ × GKEK.Phase d → ℝ)
    (hf : GKEK.LocallyMemLpOn volume U f)
    (hg : GKEK.LocallyMemLpOn volume U g) :
    GKEK.LocallyMemLpOn volume U (fun z => f z + g z) := by
  intro K hK hKU
  exact (hf K hK hKU).add (hg K hK hKU)

set_option linter.style.haveILetI false in
private theorem krEqDefectLocallyMemLpOnToLocallyIntegrableOn {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set (ℝ × GKEK.Phase d)) (hU : IsOpen U) (f : ℝ × GKEK.Phase d → F)
    (hf : GKEK.LocallyMemLpOn volume U f) : LocallyIntegrableOn f U volume := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed]
  intro K hKU hK
  have hmem := hf K hK hKU
  have hKfinite : volume K < (∞ : ℝ≥0∞) := hK.measure_lt_top
  letI instKrEqDefectFiniteMeasureOnCompact : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hKfinite⟩
  exact hmem.integrable (by norm_num)

private theorem krEqDefectScalarTestIntegral {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d))
    (ψ g : ℝ × GKEK.Phase d → ℝ)
    (hψ : tsupport ψ ⊆ U) :
    ∫ z, ψ z * g z ∂volume = ∫ z in U, ψ z * g z ∂volume := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  have hψz : ψ z = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hz (hψ hs))
  simp [hψz]

private theorem krEqDefectVectorTestIntegral {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d))
    (ψ F : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hψ : tsupport ψ ⊆ U) :
    ∫ z, inner ℝ (ψ z) (F z) ∂volume =
      ∫ z in U, inner ℝ (ψ z) (F z) ∂volume := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  have hψz : ψ z = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hz (hψ hs))
  simp [hψz]

set_option linter.style.haveILetI false in
/-- The positive defect measure decomposition (the positive defect measure decomposition. The flux
divergence, lower order term, and kinetic transport define a positive distribution, so the
positive-distribution representation theorem supplies a single regular defect measure for all
compactly supported tests. -/
theorem weakSubsolutionDefectMeasure {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (hU : IsOpen U) (lam Λ : ℝ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S f : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (hfH : f ∈ GKEK.HSpace U)
    (hf : GKEK.IsWeakSubsolution U A B S f) :
    ∃ G : ℝ × GKEK.Phase d → GKEK.Pos d,
    ∃ m : Measure {z : ℝ × GKEK.Phase d // z ∈ U},
      GKEK.HasWeakMomentumGradientSpacetimeOn U f G ∧
      Measure.Regular m ∧ IsFiniteMeasureOnCompacts m ∧
      ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ U →
        IntegrableOn (fun z => f z * GKEK.kineticTransport φ z) U volume ∧
        IntegrableOn (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) U volume ∧
        IntegrableOn (fun z => (inner ℝ (B z) (G z) + S z) * φ z) U volume ∧
        Integrable (fun z : {z : ℝ × GKEK.Phase d // z ∈ U} => φ z.1) m ∧
        -∫ z in U, f z * GKEK.kineticTransport φ z ∂volume =
          -∫ z in U, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume
            + ∫ z in U, (inner ℝ (B z) (G z) + S z) * φ z ∂volume
            - ∫ z : {z : ℝ × GKEK.Phase d // z ∈ U}, φ z.1 ∂m := by
  have _hHspace := hfH
  obtain ⟨G, hweak⟩ := hf
  have hgradient : GKEK.HasWeakMomentumGradientSpacetimeOn U f G := hweak.1
  have hGlocal : GKEK.LocallyMemLpOn volume U G := hgradient.2.2.2.1
  let F : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => A z (G z)
  let H : ℝ × GKEK.Phase d → ℝ := fun z => inner ℝ (B z) (G z) + S z
  have hFlp : GKEK.LocallyMemLpOn volume U F := by
    simpa [F] using krEqDefectAGLocallyMemLp U lam Λ A B S hcoef G hGlocal
  have hFli : LocallyIntegrableOn F U volume :=
    krEqDefectLocallyMemLpOnToLocallyIntegrableOn U hU F hFlp
  have hBGlp : GKEK.LocallyMemLpOn volume U (fun z => inner ℝ (B z) (G z)) :=
    krEqDefectBGLocallyMemLp U lam Λ A B S hcoef G hGlocal
  have hSlp : GKEK.LocallyMemLpOn volume U S :=
    krEqDefectSLocallyMemLp U S hcoef.2.2.2.2.2.2
  have hHlp : GKEK.LocallyMemLpOn volume U H := by
    simpa [H] using krEqDefectSumLocallyMemLp U
      (fun z => inner ℝ (B z) (G z)) S hBGlp hSlp
  have hHli : LocallyIntegrableOn H U volume :=
    krEqDefectLocallyMemLpOnToLocallyIntegrableOn U hU H hHlp
  have hfli : LocallyIntegrableOn f U volume :=
    krEqDefectLocallyMemLpOnToLocallyIntegrableOn U hU f hgradient.2.2.1
  let Ω : Opens (ℝ × GKEK.Phase d) := ⟨U, hU⟩
  let fDist : Distribution Ω ℝ ⊤ := Distribution.ofFun Ω f volume ⊤
  let HDist : Distribution Ω ℝ ⊤ := Distribution.ofFun Ω H volume ⊤
  let gradPMap : TestFunction Ω ℝ ⊤ →L[ℝ] TestFunction Ω (GKEK.Pos d) ⊤ :=
    krEqDefectGradPTestCLM Ω
  let fluxMap : TestFunction Ω ℝ ⊤ →L[ℝ] ℝ :=
    TestFunction.integralAgainstBilinCLM
      (innerSL ℝ : GKEK.Pos d →L[ℝ] GKEK.Pos d →L[ℝ] ℝ) volume F ∘L gradPMap
  let fluxDist : Distribution Ω ℝ ⊤ :=
    ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _ fluxMap
  let transportMap : TestFunction Ω ℝ ⊤ →L[ℝ] TestFunction Ω ℝ ⊤ :=
    krEqDefectTransportTestCLM Ω
  let residual : Distribution Ω ℝ ⊤ :=
    -fluxDist + HDist + transportMap.precompCompactConvergenceCLM _ fDist
  have hresApply (ψ : TestFunction Ω ℝ ⊤) :
      residual ψ =
        -∫ z in U, inner ℝ (A z (G z)) (GKEK.gradP ψ z) ∂volume
          + ∫ z in U, H z * ψ z ∂volume
          + ∫ z in U, f z * GKEK.kineticTransport ψ z ∂volume := by
    have hgradSupport : tsupport (gradPMap ψ) ⊆ U := (gradPMap ψ).tsupport_subset
    have htransportSupport : tsupport (transportMap ψ) ⊆ U :=
      (transportMap ψ).tsupport_subset
    have hFliΩ : LocallyIntegrableOn F (Ω : Set (ℝ × GKEK.Phase d)) volume := by
      simpa [Ω] using hFli
    have hHliΩ : LocallyIntegrableOn H (Ω : Set (ℝ × GKEK.Phase d)) volume := by
      simpa [Ω] using hHli
    have hfliΩ : LocallyIntegrableOn f (Ω : Set (ℝ × GKEK.Phase d)) volume := by
      simpa [Ω] using hfli
    have hgradEq : (gradPMap ψ : ℝ × GKEK.Phase d → GKEK.Pos d) =
        GKEK.gradP ψ := by
      simpa [gradPMap] using krEqDefectGradPTestCLM_apply Ω ψ
    have hgradSupport' : tsupport (GKEK.gradP ψ) ⊆ U := by
      simpa [hgradEq] using hgradSupport
    have htransportEq : (transportMap ψ : ℝ × GKEK.Phase d → ℝ) =
        GKEK.kineticTransport ψ := by
      simpa [transportMap] using krEqDefectTransportTestCLM_apply Ω ψ
    have hflux : fluxDist ψ =
        ∫ z in U, inner ℝ (A z (G z)) (GKEK.gradP ψ z) ∂volume := by
      change TestFunction.integralAgainstBilinCLM
        (innerSL ℝ : GKEK.Pos d →L[ℝ] GKEK.Pos d →L[ℝ] ℝ) volume F
        (gradPMap ψ) = _
      rw [TestFunction.integralAgainstBilinCLM_eq_integral hFliΩ]
      rw [hgradEq]
      change (∫ z, inner ℝ (GKEK.gradP ψ z) (F z) ∂volume) = _
      rw [krEqDefectVectorTestIntegral U (GKEK.gradP ψ) F hgradSupport']
      apply setIntegral_congr_fun hU.measurableSet
      intro z hz
      simp [F, real_inner_comm]
    have hHpair : HDist ψ = ∫ z in U, H z * ψ z ∂volume := by
      change (Distribution.ofFun Ω H volume ⊤) ψ = _
      rw [Distribution.ofFun_apply hHliΩ]
      rw [show (fun z => ψ z • H z) = (fun z => ψ z * H z) by
        funext z; simp [smul_eq_mul]]
      rw [krEqDefectScalarTestIntegral U ψ H ψ.tsupport_subset]
      exact setIntegral_congr_fun hU.measurableSet fun z _ => by ring
    have htransport :
        (transportMap.precompCompactConvergenceCLM _ fDist) ψ =
          ∫ z in U, f z * GKEK.kineticTransport ψ z ∂volume := by
      change fDist (transportMap ψ) = _
      change (Distribution.ofFun Ω f volume ⊤) (transportMap ψ) = _
      rw [Distribution.ofFun_apply hfliΩ]
      change (∫ z, (transportMap ψ z) • f z ∂volume) = _
      rw [show (fun z => (transportMap ψ z) • f z) =
        (fun z => (transportMap ψ z) * f z) by
          funext z; simp [smul_eq_mul]]
      rw [krEqDefectScalarTestIntegral U (transportMap ψ) f htransportSupport]
      exact setIntegral_congr_fun hU.measurableSet fun z _ => by
        rw [htransportEq]
        ring
    simp only [residual, neg_apply, add_apply, hflux, hHpair, htransport]
  have hpositive : ∀ ψ : TestFunction Ω ℝ ⊤, (∀ z, 0 ≤ ψ z) → 0 ≤ residual ψ := by
    intro ψ hψ
    have hφ : GKEK.IsSmoothCompactTimePhaseTest (ψ : ℝ × GKEK.Phase d → ℝ) :=
      ⟨ψ.contDiff, ψ.hasCompactSupport⟩
    have hineq := hweak.2 (ψ : ℝ × GKEK.Phase d → ℝ) hφ ψ.tsupport_subset hψ
    rw [hresApply ψ]
    linarith
  obtain ⟨m, hmregular, hmfinite, hmrep⟩ :=
    GKEK.Internal.Std.positiveDistributionRadon Ω residual hpositive
  have hmain (φ : ℝ × GKEK.Phase d → ℝ)
      (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) (hφU : tsupport φ ⊆ U) :
      IntegrableOn (fun z => f z * GKEK.kineticTransport φ z) U volume ∧
      IntegrableOn (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) U volume ∧
      IntegrableOn (fun z => (inner ℝ (B z) (G z) + S z) * φ z) U volume ∧
      Integrable (fun z : {z : ℝ × GKEK.Phase d // z ∈ U} => φ z.1) m ∧
      -∫ z in U, f z * GKEK.kineticTransport φ z ∂volume =
        -∫ z in U, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume
          + ∫ z in U, (inner ℝ (B z) (G z) + S z) * φ z ∂volume
          - ∫ z : {z : ℝ × GKEK.Phase d // z ∈ U}, φ z.1 ∂m := by
    have hK : IsCompact (tsupport φ) := by simpa [HasCompactSupport] using hφ.2
    have hfmem : MemLp f (2 : ℝ≥0∞) (volume.restrict (tsupport φ)) :=
      hgradient.2.2.1 (tsupport φ) hK hφU
    have hGmem : MemLp G (2 : ℝ≥0∞) (volume.restrict (tsupport φ)) :=
      hgradient.2.2.2.1 (tsupport φ) hK hφU
    have htransportInt :=
      GKEK.Internal.Regularity.subsolutionTransportPairingIntegrable f φ hφ hfmem
    have hpairings := GKEK.Internal.Regularity.subsolutionPairingsIntegrableOn
      lam Λ A B S hcoef G φ hφ hGmem
    let hψ : TestFunction Ω ℝ ⊤ := ⟨φ, hφ.1, hφ.2, hφU⟩
    haveI instKrEqDefectMeasureFiniteOnCompacts : IsFiniteMeasureOnCompacts m := hmfinite
    have hψintegrable : Integrable (fun z : {z : ℝ × GKEK.Phase d // z ∈ U} => φ z.1) m := by
      have hmap : ⇑hψ.toCompactlySupportedContinuousMap =
          fun z : {z : ℝ × GKEK.Phase d // z ∈ U} => φ z.1 := by
        funext z
        rw [TestFunction.toCompactlySupportedContinuousMap_apply]
        dsimp [hψ]
      rw [← hmap]
      exact hψ.toCompactlySupportedContinuousMap.integrable
    have hrepresentation := hmrep hψ
    have hres := hresApply hψ
    have hflux : IntegrableOn
        (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) U volume :=
      hpairings.1.integrableOn
    have hsource : IntegrableOn
        (fun z => (inner ℝ (B z) (G z) + S z) * φ z) U volume :=
      hpairings.2.integrableOn
    refine ⟨htransportInt.integrableOn, hflux, hsource, hψintegrable, ?_⟩
    have hrepresentationU : residual hψ =
        ∫ z : {z : ℝ × GKEK.Phase d // z ∈ U}, hψ z.1 ∂m := by
      exact hrepresentation
    have heq := hrepresentationU.symm.trans hres
    dsimp [H] at heq
    have hψ_eq : (hψ : ℝ × GKEK.Phase d → ℝ) = φ := rfl
    rw [hψ_eq] at heq
    linarith
  refine ⟨G, m, hgradient, hmregular, hmfinite, ?_⟩
  intro φ hφ hφU
  exact hmain φ hφ hφU

end GKEK.Internal.Regularity

end
