/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCommutator

/-!
# Localization of spatial commutator pairings
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Convolution Laplacian Pointwise

namespace GKEK.Internal.Cauchy

private theorem phaseMollify_eq_on_ball_of_agreeing_neighborhood {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f₀ f a : Phase d → ℝ) (K₀ K₁ : Set (Phase d)) (r : ℝ)
    (hK₀ : ∀ x, x ∈ tsupport a → ∀ z ∈ Metric.closedBall (0 : Phase d) δ.1,
      x + z ∈ K₀)
    (hK : Metric.thickening r K₀ ⊆ K₁)
    (hf : ∀ y ∈ K₁, f₀ y = f y) {x : Phase d} (hx : x ∈ tsupport a) :
    ∀ x' ∈ Metric.ball x r, phaseMollify φ δ f₀ x' = phaseMollify φ δ f x' := by
  intro x' hx'
  have hpoint (y : Phase d) :
      f₀ y * phaseMollifier φ δ (x' - y) = f y * phaseMollifier φ δ (x' - y) := by
    by_cases hρ : phaseMollifier φ δ (x' - y) = 0
    · simp [hρ]
    · have hz : x' - y ∈ tsupport (phaseMollifier φ δ) := subset_tsupport _ hρ
      have hbound := (phaseMollifier_isPhaseTest_and_support φ hφ δ).2.1 hz
      have hyarg : y - x' ∈ Metric.closedBall (0 : Phase d) δ.1 := by
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hbound
      let z : Phase d := x + (y - x')
      have hzK : z ∈ K₀ := hK₀ x hx (y - x') hyarg
      have hdist : dist y z = dist x' x := by
        dsimp [z]
        rw [dist_eq_norm, dist_eq_norm]
        congr 1
        abel_nf
      have hyK : y ∈ Metric.thickening r K₀ :=
        Metric.mem_thickening_iff.mpr ⟨z, hzK, by rw [hdist]; exact hx'⟩
      rw [hf y (hK hyK)]
  unfold phaseMollify
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint)]

private theorem phaseMollify_contDiff_of_integrable {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f : Phase d → ℝ) (hf : Integrable f volume) :
    ContDiff ℝ ∞ (phaseMollify φ δ f) := by
  have hφdata := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hcompact : HasCompactSupport (phaseMollifier φ δ) := hφdata.1.2
  have hconv : phaseMollify φ δ f =
      f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] phaseMollifier φ δ := by
    funext x
    rfl
  rw [hconv]
  exact hcompact.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    hf.locallyIntegrable hφdata.1.1

private theorem phaseMkQ_continuous {d : ℕ} (q : Pos d) :
    Continuous (fun p : Pos d => Phase.mk p q) := by
  change Continuous (fun p : Pos d => WithLp.toLp 2 (p, q))
  exact (WithLp.prod_continuous_toLp 2 (Pos d) (Pos d)).comp
    (continuous_id.prodMk continuous_const)

private theorem phaseMkP_continuous {d : ℕ} (q : Pos d) :
    Continuous (fun p : Pos d => Phase.mk q p) := by
  change Continuous (fun p : Pos d => WithLp.toLp 2 (q, p))
  exact (WithLp.prod_continuous_toLp 2 (Pos d) (Pos d)).comp
    (continuous_const.prodMk continuous_id)

private theorem phaseMkQ_contDiff {d : ℕ} (p : Pos d) :
    ContDiff ℝ ∞ (fun q : Pos d => Phase.mk q p) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
  have hlin : ContDiff ℝ ∞ (e.symm : Pos d × Pos d → Phase d) := e.symm.contDiff
  have hpair : ContDiff ℝ ∞ (fun q : Pos d => (q, p)) :=
    contDiff_id.prodMk contDiff_const
  change ContDiff ℝ ∞ (fun q : Pos d => e.symm (q, p))
  exact hlin.comp hpair

private theorem phaseMkP_contDiff {d : ℕ} (q : Pos d) :
    ContDiff ℝ ∞ (fun p : Pos d => Phase.mk q p) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
  have hlin : ContDiff ℝ ∞ (e.symm : Pos d × Pos d → Phase d) := e.symm.contDiff
  have hpair : ContDiff ℝ ∞ (fun p : Pos d => (q, p)) :=
    contDiff_const.prodMk contDiff_id
  change ContDiff ℝ ∞ (fun p : Pos d => e.symm (q, p))
  exact hlin.comp hpair

private theorem phaseGradP_eq_zero_of_notMem_tsupport {d : ℕ}
    (a : Phase d → ℝ) (x : Phase d) (hx : x ∉ tsupport a) :
    GKEK.gradP (fun z => a z.2) (0, x) = 0 := by
  have ha : a =ᶠ[𝓝 x] fun _ : Phase d => 0 :=
    notMem_tsupport_iff_eventuallyEq.mp hx
  have hmapcont := phaseMkP_continuous x.q
  have hcenter : Phase.mk x.q x.p = x := by
    apply WithLp.ofLp_injective
    rfl
  have hmap : Tendsto (fun p : Pos d => Phase.mk x.q p) (𝓝 x.p) (𝓝 x) := by
    rw [← hcenter]
    exact hmapcont.continuousAt.tendsto
  have hslice : (fun p : Pos d => a (Phase.mk x.q p)) =ᶠ[𝓝 x.p] fun _ => 0 :=
    ha.comp_tendsto hmap
  change gradient (fun p : Pos d => a (Phase.mk x.q p)) x.p = 0
  rw [hslice.gradient_eq]
  simp

private theorem phaseLebesgueAdjointFor_eq_zero_of_notMem_tsupport {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : Pos d → ℝ) (γ ε : ℝ)
    (a : Phase d → ℝ) (x : Phase d) (hx : x ∉ tsupport a) :
    GKEK.phaseLebesgueAdjointFor direction U γ ε a x = 0 := by
  have ha : a =ᶠ[𝓝 x] fun _ : Phase d => 0 :=
    notMem_tsupport_iff_eventuallyEq.mp hx
  have hqcont := phaseMkQ_continuous x.p
  have hpcont := phaseMkP_continuous x.q
  have hcenterQ : Phase.mk x.q x.p = x := by
    apply WithLp.ofLp_injective
    rfl
  have hmapQ : Tendsto (fun q : Pos d => Phase.mk q x.p) (𝓝 x.q) (𝓝 x) := by
    rw [← hcenterQ]
    exact hqcont.continuousAt.tendsto
  have hmapP : Tendsto (fun p : Pos d => Phase.mk x.q p) (𝓝 x.p) (𝓝 x) := by
    rw [← hcenterQ]
    exact hpcont.continuousAt.tendsto
  have hq : (fun q : Pos d => a (Phase.mk q x.p)) =ᶠ[𝓝 x.q] fun _ => 0 :=
    ha.comp_tendsto hmapQ
  have hp : (fun p : Pos d => a (Phase.mk x.q p)) =ᶠ[𝓝 x.p] fun _ => 0 :=
    ha.comp_tendsto hmapP
  have hgradQ : gradient (fun q : Pos d => a (Phase.mk q x.p)) x.q = 0 := by
    rw [hq.gradient_eq]
    simp
  have hgradP : gradient (fun p : Pos d => a (Phase.mk x.q p)) x.p = 0 := by
    rw [hp.gradient_eq]
    simp
  have hlap : Δ (fun p : Pos d => a (Phase.mk x.q p)) x.p = 0 := by
    have h := (InnerProductSpace.laplacian_congr_nhds hp).eq_of_nhds
    simpa using h
  have hvalue : a x = 0 := by
    have := ha.eq_of_nhds
    simpa using this
  cases direction <;>
    simp [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
      GKEK.spatialLebesgueAdjoint, GKEK.spatialLebesgueAdjointOfAdjOp,
      GKEK.gradQ, GKEK.gradP, GKEK.lapP, hgradQ, hgradP, hlap, hvalue]

private theorem phaseMollify_operator_eq_at {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (direction : GKEK.KineticOperatorDirection)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f f₀ : Phase d → ℝ) (hf₀ : Integrable f₀ volume) (x : Phase d)
    (hconv : phaseMollify φ δ f =ᶠ[𝓝 x] phaseMollify φ δ f₀) :
    (if direction = .forward then
      GKEK.generator U γ ε (fun z => phaseMollify φ δ f z.2) (0, x)
     else GKEK.adjOp U γ ε (fun z => phaseMollify φ δ f z.2) (0, x)) =
    (if direction = .forward then
      GKEK.generator U γ ε (fun z => phaseMollify φ δ f₀ z.2) (0, x)
     else GKEK.adjOp U γ ε (fun z => phaseMollify φ δ f₀ z.2) (0, x)) := by
  have hsm0 : ContDiff ℝ ∞ (phaseMollify φ δ f₀) :=
    phaseMollify_contDiff_of_integrable φ hφ δ f₀ hf₀
  have hsm : ContDiffAt ℝ ∞ (phaseMollify φ δ f) x :=
    hsm0.contDiffAt.congr_of_eventuallyEq hconv
  have hqcont := phaseMkQ_continuous x.p
  have hpcont := phaseMkP_continuous x.q
  have hcenter : Phase.mk x.q x.p = x := by
    apply WithLp.ofLp_injective
    rfl
  have hmapQ : Tendsto (fun q : Pos d => Phase.mk q x.p) (𝓝 x.q) (𝓝 x) := by
    rw [← hcenter]
    exact hqcont.continuousAt.tendsto
  have hmapP : Tendsto (fun p : Pos d => Phase.mk x.q p) (𝓝 x.p) (𝓝 x) := by
    rw [← hcenter]
    exact hpcont.continuousAt.tendsto
  have hq : (fun q : Pos d => phaseMollify φ δ f (Phase.mk q x.p)) =ᶠ[𝓝 x.q]
      fun q => phaseMollify φ δ f₀ (Phase.mk q x.p) := hconv.comp_tendsto hmapQ
  have hp : (fun p : Pos d => phaseMollify φ δ f (Phase.mk x.q p)) =ᶠ[𝓝 x.p]
      fun p => phaseMollify φ δ f₀ (Phase.mk x.q p) := hconv.comp_tendsto hmapP
  have hqSmooth₀ : ContDiff ℝ ∞
      (fun q : Pos d => phaseMollify φ δ f₀ (Phase.mk q x.p)) :=
    hsm0.comp (phaseMkQ_contDiff x.p)
  have hpSmooth₀ : ContDiff ℝ ∞
      (fun p : Pos d => phaseMollify φ δ f₀ (Phase.mk x.q p)) :=
    hsm0.comp (phaseMkP_contDiff x.q)
  have hqSmooth : ContDiffAt ℝ ∞
      (fun q : Pos d => phaseMollify φ δ f (Phase.mk q x.p)) x.q := by
    have hsm' : ContDiffAt ℝ ∞ (phaseMollify φ δ f) (Phase.mk x.q x.p) := by
      simpa [hcenter] using hsm
    exact ContDiffAt.comp (f := fun q : Pos d => Phase.mk q x.p)
      (g := phaseMollify φ δ f) x.q hsm' (phaseMkQ_contDiff x.p).contDiffAt
  have hpSmooth : ContDiffAt ℝ ∞
      (fun p : Pos d => phaseMollify φ δ f (Phase.mk x.q p)) x.p := by
    have hsm' : ContDiffAt ℝ ∞ (phaseMollify φ δ f) (Phase.mk x.q x.p) := by
      simpa [hcenter] using hsm
    exact ContDiffAt.comp (f := fun p : Pos d => Phase.mk x.q p)
      (g := phaseMollify φ δ f) x.p hsm' (phaseMkP_contDiff x.q).contDiffAt
  have hqDiff : DifferentiableAt ℝ
      (fun q : Pos d => phaseMollify φ δ f (Phase.mk q x.p)) x.q :=
    hqSmooth.differentiableAt (by norm_num)
  have hpDiff : DifferentiableAt ℝ
      (fun p : Pos d => phaseMollify φ δ f (Phase.mk x.q p)) x.p :=
    hpSmooth.differentiableAt (by norm_num)
  have hqDiff₀ : DifferentiableAt ℝ
      (fun q : Pos d => phaseMollify φ δ f₀ (Phase.mk q x.p)) x.q :=
    (hqSmooth₀.differentiable (by norm_num)).differentiableAt
  have hpDiff₀ : DifferentiableAt ℝ
      (fun p : Pos d => phaseMollify φ δ f₀ (Phase.mk x.q p)) x.p :=
    (hpSmooth₀.differentiable (by norm_num)).differentiableAt
  have hgradQ : GKEK.gradQ (fun z => phaseMollify φ δ f z.2) (0, x) =
      GKEK.gradQ (fun z => phaseMollify φ δ f₀ z.2) (0, x) := by
    change gradient (fun q : Pos d => phaseMollify φ δ f (Phase.mk q x.p)) x.q =
      gradient (fun q : Pos d => phaseMollify φ δ f₀ (Phase.mk q x.p)) x.q
    have hgrad := hqDiff.hasGradientAt
    have hgrad₀ := hqDiff₀.hasGradientAt
    exact hgrad.unique (hgrad₀.congr_of_eventuallyEq hq)
  have hgradP : GKEK.gradP (fun z => phaseMollify φ δ f z.2) (0, x) =
      GKEK.gradP (fun z => phaseMollify φ δ f₀ z.2) (0, x) := by
    change gradient (fun p : Pos d => phaseMollify φ δ f (Phase.mk x.q p)) x.p =
      gradient (fun p : Pos d => phaseMollify φ δ f₀ (Phase.mk x.q p)) x.p
    have hgrad := hpDiff.hasGradientAt
    have hgrad₀ := hpDiff₀.hasGradientAt
    exact hgrad.unique (hgrad₀.congr_of_eventuallyEq hp)
  have hlap : GKEK.lapP (fun z => phaseMollify φ δ f z.2) (0, x) =
      GKEK.lapP (fun z => phaseMollify φ δ f₀ z.2) (0, x) := by
    change Δ (fun p : Pos d => phaseMollify φ δ f (Phase.mk x.q p)) x.p =
      Δ (fun p : Pos d => phaseMollify φ δ f₀ (Phase.mk x.q p)) x.p
    exact (InnerProductSpace.laplacian_congr_nhds hp).eq_of_nhds
  have hgen : GKEK.generator U γ ε
        (fun z => phaseMollify φ δ f z.2) (0, x) =
      GKEK.generator U γ ε (fun z => phaseMollify φ δ f₀ z.2) (0, x) := by
    simp only [GKEK.generator]
    rw [hgradQ, hgradP, hlap]
  have hadj : GKEK.adjOp U γ ε
        (fun z => phaseMollify φ δ f z.2) (0, x) =
      GKEK.adjOp U γ ε (fun z => phaseMollify φ δ f₀ z.2) (0, x) := by
    simp only [GKEK.adjOp]
    rw [hgradQ, hgradP, hlap]
  cases direction <;> simp [hgen, hadj]

private theorem phaseMollify_eq_of_test_support {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (r : ℝ) (hr : 0 < r) (a f f₀ : Phase d → ℝ) (K : Set (Phase d))
    (hbuffer : Metric.thickening r (tsupport a + Metric.closedBall (0 : Phase d) δ.1) ⊆ K)
    (heq : EqOn f₀ f K) {x : Phase d} (hx : x ∈ tsupport a) :
    phaseMollify φ δ f x = phaseMollify φ δ f₀ x := by
  have hlocal := phaseMollify_eq_on_ball_of_agreeing_neighborhood φ hφ δ f₀ f a
    (tsupport a + Metric.closedBall (0 : Phase d) δ.1) K r
    (by
      intro y hy z hz
      exact ⟨y, hy, z, hz, rfl⟩) hbuffer heq hx
  exact (hlocal x (Metric.mem_ball_self hr)).symm

private theorem nearby_of_test_support_mem_K {d : ℕ}
    (a : Phase d → ℝ) (K : Set (Phase d)) (δ r : ℝ) (hr : 0 < r)
    (hbuffer : Metric.thickening r (tsupport a + Metric.closedBall (0 : Phase d) δ) ⊆ K)
    {x y : Phase d} (hx : x ∈ tsupport a) (hxy : dist x y ≤ δ) : y ∈ K := by
  have hyball : y - x ∈ Metric.closedBall (0 : Phase d) δ := by
    simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hxy
  have hyfoot : y ∈ tsupport a + Metric.closedBall (0 : Phase d) δ := by
    refine ⟨x, hx, y - x, hyball, ?_⟩
    calc
      x + (y - x) = (y - x) + x := add_comm _ _
      _ = y := sub_add_cancel y x
  exact hbuffer (Metric.mem_thickening_iff.mpr ⟨y, hyfoot, by simpa using hr⟩)

private theorem commutator_eq_on_test_support {d : ℕ}
    (K : Set (Phase d)) (direction : GKEK.KineticOperatorDirection)
    (γ : ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (r : ℝ) (hr : 0 < r)
    (a f f₀ : Phase d → ℝ)
    (hbuffer : Metric.thickening r (tsupport a + Metric.closedBall (0 : Phase d) δ.1) ⊆ K)
    (heq : EqOn f₀ f K) {x : Phase d} (hx : x ∈ tsupport a) :
    commutator (fun z : ℝ × Phase d => f z.2) direction γ φ δ 0 x =
      commutator (fun z : ℝ × Phase d => f₀ z.2) direction γ φ δ 0 x := by
  have hxK : x ∈ K := nearby_of_test_support_mem_K a K δ.1 r hr hbuffer hx
    (by simp [dist_self, δ.2.le])
  have hpoint (y : Phase d) :
      (f y - f x) * commutatorKernel direction γ φ δ (x-y) =
      (f₀ y - f₀ x) * commutatorKernel direction γ φ δ (x-y) := by
    by_cases hker : commutatorKernel direction γ φ δ (x-y) = 0
    · simp [hker]
    · have hsupp : x-y ∈ tsupport (commutatorKernel direction γ φ δ) :=
        subset_tsupport _ hker
      have hball := commutatorKernel_support direction γ φ hφ δ hsupp
      have hxy : dist x y ≤ δ.1 := by
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hball
      have hyK := nearby_of_test_support_mem_K a K δ.1 r hr hbuffer hx hxy
      simp [heq hxK, heq hyK]
  unfold commutator
  exact integral_congr_ae (Filter.Eventually.of_forall hpoint)

private theorem forceCommutator_eq_on_test_support {d : ℕ}
    (U : Pos d → ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (r : ℝ) (hr : 0 < r)
    (a f f₀ : Phase d → ℝ) (K : Set (Phase d))
    (hbuffer : Metric.thickening r (tsupport a + Metric.closedBall (0 : Phase d) δ.1) ⊆ K)
    (heq : EqOn f₀ f K) {x : Phase d} (hx : x ∈ tsupport a) :
    forceCommutator U φ δ (fun z : ℝ × Phase d => f z.2) 0 x =
      forceCommutator U φ δ (fun z : ℝ × Phase d => f₀ z.2) 0 x := by
  have hconv := phaseMollify_eq_of_test_support φ hφ δ r hr a f f₀ K hbuffer heq hx
  have hpoint (y : Phase d) :
      (f y * phaseMollifier φ δ (x-y)) • gradient U y.q =
      (f₀ y * phaseMollifier φ δ (x-y)) • gradient U y.q := by
    by_cases hρ : phaseMollifier φ δ (x-y) = 0
    · simp [hρ]
    · have hsupp : x-y ∈ tsupport (phaseMollifier φ δ) := subset_tsupport _ hρ
      have hball := (phaseMollifier_isPhaseTest_and_support φ hφ δ).2.1 hsupp
      have hxy : dist x y ≤ δ.1 := by
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hball
      have hyK := nearby_of_test_support_mem_K a K δ.1 r hr hbuffer hx hxy
      rw [heq hyK]
  change phaseMollify φ δ f x • gradient U x.q -
      ∫ y, (f y * phaseMollifier φ δ (x-y)) • gradient U y.q ∂volume =
    phaseMollify φ δ f₀ x • gradient U x.q -
      ∫ y, (f₀ y * phaseMollifier φ δ (x-y)) • gradient U y.q ∂volume
  rw [hconv, integral_congr_ae (Filter.Eventually.of_forall hpoint)]

/-- The four localized spatial pairings depend only on the values of the input on the buffered test
support (the spatial algebra step in the proof of Lemma (ca:lem:commutator)). -/
theorem kineticSpatialPairings_localize {d : ℕ} (D K : Set (Phase d))
    (hD : IsOpen D) (_hK : IsCompact K) (hKD : K ⊆ D)
    (U : Pos d → ℝ) (_hU : LocallyLipschitzOn (GKEK.projQ D) U)
    (γ ε : ℝ) (_hγ : 0 < γ) (_hε : 0 < ε)
    (direction : GKEK.KineticOperatorDirection)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (r : ℝ) (hr : 0 < r) (a : Phase d → ℝ) (_ha : GKEK.IsPhaseTest a)
    (haδK : tsupport (phaseMollify φ δ a) ⊆ K)
    (hbuffer : Metric.thickening r
      (tsupport a + Metric.closedBall (0 : Phase d) δ.1) ⊆ K)
    (f f₀ : Phase d → ℝ) (_hf : LocallyIntegrableOn f D volume)
    (hf₀ : Integrable f₀ volume) (heq : EqOn f₀ f K) :
    ((∫ x, a x * (if direction = .forward then
        GKEK.generator U γ ε (fun z => phaseMollify φ δ f z.2) (0,x)
      else GKEK.adjOp U γ ε (fun z => phaseMollify φ δ f z.2) (0,x)) ∂volume) =
      ∫ x, a x * (if direction = .forward then
        GKEK.generator U γ ε (fun z => phaseMollify φ δ f₀ z.2) (0,x)
      else GKEK.adjOp U γ ε (fun z => phaseMollify φ δ f₀ z.2) (0,x)) ∂volume) ∧
    ((∫ y in D, f y * GKEK.phaseLebesgueAdjointFor direction U γ ε
        (phaseMollify φ δ a) y ∂volume) =
      ∫ y, f₀ y * GKEK.phaseLebesgueAdjointFor direction U γ ε
        (phaseMollify φ δ a) y ∂volume) ∧
    ((∫ x, a x * commutator (fun z : ℝ × Phase d => f z.2)
        direction γ φ δ 0 x ∂volume) =
      ∫ x, a x * commutator (fun z : ℝ × Phase d => f₀ z.2)
        direction γ φ δ 0 x ∂volume) ∧
    ((∫ x, inner ℝ (forceCommutator U φ δ (fun z : ℝ × Phase d => f z.2) 0 x)
        (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume) =
      ∫ x, inner ℝ (forceCommutator U φ δ (fun z : ℝ × Phase d => f₀ z.2) 0 x)
        (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume) := by
  have hop (x : Phase d) (hx : x ∈ tsupport a) :=
    phaseMollify_operator_eq_at U γ ε direction φ hφ δ f f₀ hf₀ x
      (by
        have hlocal := phaseMollify_eq_on_ball_of_agreeing_neighborhood φ hφ δ f₀ f a
          (tsupport a + Metric.closedBall (0 : Phase d) δ.1) K r
          (by
            intro y hy z hz
            exact ⟨y, hy, z, hz, rfl⟩) hbuffer heq hx
        filter_upwards [Metric.ball_mem_nhds x hr] with x' hx'
        exact (hlocal x' hx').symm)
  have hfirstPoint (x : Phase d) :
      a x * (if direction = .forward then
        GKEK.generator U γ ε (fun z => phaseMollify φ δ f z.2) (0,x)
      else GKEK.adjOp U γ ε (fun z => phaseMollify φ δ f z.2) (0,x)) =
      a x * (if direction = .forward then
        GKEK.generator U γ ε (fun z => phaseMollify φ δ f₀ z.2) (0,x)
      else GKEK.adjOp U γ ε (fun z => phaseMollify φ δ f₀ z.2) (0,x)) := by
    by_cases hx : x ∈ tsupport a
    · rw [hop x hx]
    · have hax : a x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [hax]
  have hfirst :
      ∫ x, a x * (if direction = .forward then
        GKEK.generator U γ ε (fun z => phaseMollify φ δ f z.2) (0,x)
      else GKEK.adjOp U γ ε (fun z => phaseMollify φ δ f z.2) (0,x)) ∂volume =
      ∫ x, a x * (if direction = .forward then
        GKEK.generator U γ ε (fun z => phaseMollify φ δ f₀ z.2) (0,x)
      else GKEK.adjOp U γ ε (fun z => phaseMollify φ δ f₀ z.2) (0,x)) ∂volume := by
    exact integral_congr_ae (Filter.Eventually.of_forall hfirstPoint)
  have htestZero (x : Phase d) (hx : x ∉ K) :
      GKEK.phaseLebesgueAdjointFor direction U γ ε (phaseMollify φ δ a) x = 0 :=
    phaseLebesgueAdjointFor_eq_zero_of_notMem_tsupport direction U γ ε
      (phaseMollify φ δ a) x (fun h => hx (haδK h))
  have hsecondPoint (x : Phase d) :
      D.indicator (fun y => f y * GKEK.phaseLebesgueAdjointFor direction U γ ε
        (phaseMollify φ δ a) y) x =
      f₀ x * GKEK.phaseLebesgueAdjointFor direction U γ ε (phaseMollify φ δ a) x := by
    by_cases hxD : x ∈ D
    · by_cases hxK : x ∈ K
      · simp [Set.indicator, hxD, heq hxK]
      · have hz := htestZero x hxK
        simp [Set.indicator, hxD, hz]
    · have hxK : x ∉ K := fun hx => hxD (hKD hx)
      have hz := htestZero x hxK
      simp [Set.indicator, hxD, hz]
  have hsecond :
      ∫ y in D, f y * GKEK.phaseLebesgueAdjointFor direction U γ ε
        (phaseMollify φ δ a) y ∂volume =
      ∫ y, f₀ y * GKEK.phaseLebesgueAdjointFor direction U γ ε
        (phaseMollify φ δ a) y ∂volume := by
    rw [← integral_indicator hD.measurableSet]
    exact integral_congr_ae (Filter.Eventually.of_forall hsecondPoint)
  have hcommPoint (x : Phase d) :
      a x * commutator (fun z : ℝ × Phase d => f z.2) direction γ φ δ 0 x =
      a x * commutator (fun z : ℝ × Phase d => f₀ z.2) direction γ φ δ 0 x := by
    by_cases hx : x ∈ tsupport a
    · rw [commutator_eq_on_test_support K direction γ φ hφ δ r hr a f f₀
        hbuffer heq hx]
    · have hax : a x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [hax]
  have hcomm :
      ∫ x, a x * commutator (fun z : ℝ × Phase d => f z.2)
        direction γ φ δ 0 x ∂volume =
      ∫ x, a x * commutator (fun z : ℝ × Phase d => f₀ z.2)
        direction γ φ δ 0 x ∂volume := by
    exact integral_congr_ae (Filter.Eventually.of_forall hcommPoint)
  have hforcePoint (x : Phase d) :
      inner ℝ (forceCommutator U φ δ (fun z : ℝ × Phase d => f z.2) 0 x)
          (GKEK.gradP (fun z => a z.2) (0,x)) =
      inner ℝ (forceCommutator U φ δ (fun z : ℝ × Phase d => f₀ z.2) 0 x)
          (GKEK.gradP (fun z => a z.2) (0,x)) := by
    by_cases hx : x ∈ tsupport a
    · rw [forceCommutator_eq_on_test_support U φ hφ δ r hr a f f₀ K hbuffer heq hx]
    · simp [phaseGradP_eq_zero_of_notMem_tsupport a x hx]
  have hforce :
      ∫ x, inner ℝ (forceCommutator U φ δ (fun z : ℝ × Phase d => f z.2) 0 x)
        (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume =
      ∫ x, inner ℝ (forceCommutator U φ δ (fun z : ℝ × Phase d => f₀ z.2) 0 x)
        (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume := by
    exact integral_congr_ae (Filter.Eventually.of_forall hforcePoint)
  exact ⟨hfirst, hsecond, hcomm, hforce⟩

end GKEK.Internal.Cauchy

end
