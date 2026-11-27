/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrPropHPITrajectory
public import GeometricKineticEK.Helper.Regularity.KrEqGainTransl

/-! # Position-shift term in the kinetic Poincaré estimate -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace GKEK.Internal.Regularity

private theorem hpiPositionPhaseMkQP {d : ℕ} (x : GKEK.Phase d) :
    GKEK.Phase.mk x.q x.p = x := by
  apply WithLp.ofLp_injective
  rfl

private theorem hpiPositionPhaseMkAdd {d : ℕ} (q₁ q₂ p₁ p₂ : GKEK.Pos d) :
    GKEK.Phase.mk (q₁ + q₂) (p₁ + p₂) =
      GKEK.Phase.mk q₁ p₁ + GKEK.Phase.mk q₂ p₂ := by
  apply WithLp.ofLp_injective
  simp [GKEK.Phase.mk, WithLp.ofLp_add]

private def hpiPositionPhasePairLinear {d : ℕ}
    (A B : GKEK.Pos d →L[ℝ] GKEK.Pos d) :
    GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm :
    GKEK.Pos d × GKEK.Pos d →L[ℝ] GKEK.Phase d).comp (A.prod B)

private theorem hpiPositionPhasePairLinear_apply {d : ℕ}
    (A B : GKEK.Pos d →L[ℝ] GKEK.Pos d) (v : GKEK.Pos d) :
    hpiPositionPhasePairLinear A B v = GKEK.Phase.mk (A v) (B v) := rfl

private def hpiPositionPhaseIntoSpaceTime {d : ℕ}
    (A : GKEK.Pos d →L[ℝ] GKEK.Phase d) :
    GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) :=
  (0 : GKEK.Pos d →L[ℝ] ℝ).prod A

private theorem hpiPositionFDerivAffineCompApply {E F : Type*}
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

private theorem hpiPositionPSliceFDeriv {d : ℕ}
    (g : ℝ × GKEK.Phase d → ℝ) (t : ℝ) (q p e : GKEK.Pos d)
    (hg : DifferentiableAt ℝ g (t, GKEK.Phase.mk q p)) :
    fderiv ℝ (fun x : GKEK.Pos d => g (t, GKEK.Phase.mk q x)) p e =
      fderiv ℝ g (t, GKEK.Phase.mk q p) (0, GKEK.Phase.mk 0 e) := by
  let A : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
    hpiPositionPhasePairLinear 0 (ContinuousLinearMap.id ℝ (GKEK.Pos d))
  let L : GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) := hpiPositionPhaseIntoSpaceTime A
  let a : ℝ × GKEK.Phase d := (t, GKEK.Phase.mk q 0)
  have hmap (x : GKEK.Pos d) : L x + a = (t, GKEK.Phase.mk q x) := by
    apply Prod.ext
    · simp [L, hpiPositionPhaseIntoSpaceTime, a]
    · change A x + GKEK.Phase.mk q 0 = GKEK.Phase.mk q x
      rw [hpiPositionPhasePairLinear_apply, ← hpiPositionPhaseMkAdd]
      simp
  have hpoint : L p + a = (t, GKEK.Phase.mk q p) := hmap p
  have hcomp := hpiPositionFDerivAffineCompApply g L a p e
    (by simpa [hpoint] using hg)
  have hfun : (fun x : GKEK.Pos d => g (t, GKEK.Phase.mk q x)) =
      fun x => g (L x + a) := by
    funext x
    rw [hmap]
  rw [hfun, hcomp, hpoint]
  calc
    _ = fderiv ℝ g (t, GKEK.Phase.mk q p) (0, A e) := rfl
    _ = _ := by congr 2

private theorem hpiPositionQSliceFDeriv {d : ℕ}
    (g : ℝ × GKEK.Phase d → ℝ) (t : ℝ) (q p e : GKEK.Pos d)
    (hg : DifferentiableAt ℝ g (t, GKEK.Phase.mk q p)) :
    fderiv ℝ (fun x : GKEK.Pos d => g (t, GKEK.Phase.mk x p)) q e =
      fderiv ℝ g (t, GKEK.Phase.mk q p) (0, GKEK.Phase.mk e 0) := by
  let A : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
    hpiPositionPhasePairLinear (ContinuousLinearMap.id ℝ (GKEK.Pos d)) 0
  let L : GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) := hpiPositionPhaseIntoSpaceTime A
  let a : ℝ × GKEK.Phase d := (t, GKEK.Phase.mk 0 p)
  have hmap (x : GKEK.Pos d) : L x + a = (t, GKEK.Phase.mk x p) := by
    apply Prod.ext
    · simp [L, hpiPositionPhaseIntoSpaceTime, a]
    · change A x + GKEK.Phase.mk 0 p = GKEK.Phase.mk x p
      rw [hpiPositionPhasePairLinear_apply, ← hpiPositionPhaseMkAdd]
      simp
  have hpoint : L q + a = (t, GKEK.Phase.mk q p) := hmap q
  have hcomp := hpiPositionFDerivAffineCompApply g L a q e
    (by simpa [hpoint] using hg)
  have hfun : (fun x : GKEK.Pos d => g (t, GKEK.Phase.mk x p)) =
      fun x => g (L x + a) := by
    funext x
    rw [hmap]
  rw [hfun, hcomp, hpoint]
  calc
    _ = fderiv ℝ g (t, GKEK.Phase.mk q p) (0, A e) := rfl
    _ = _ := by congr 2

private theorem hpiPositionTimeFDeriv {d : ℕ}
    (g : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hg : DifferentiableAt ℝ g z) :
    deriv (fun t => g (t, z.2)) z.1 =
      fderiv ℝ g z (1, GKEK.Phase.mk 0 0) := by
  let L : ℝ →L[ℝ] (ℝ × GKEK.Phase d) :=
    (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] GKEK.Phase d)
  let a : ℝ × GKEK.Phase d := (0, z.2)
  have hpoint : L z.1 + a = z := by simp [L, a]
  have hcomp := hpiPositionFDerivAffineCompApply g L a z.1 1
    (by simpa [hpoint] using hg)
  have hfun : (fun t : ℝ => g (t, z.2)) = fun t => g (L t + a) := by
    funext t
    simp [L, a]
  rw [hfun]
  change fderiv ℝ (fun t : ℝ => g (L t + a)) z.1 1 = _
  rw [hcomp, hpoint]
  change fderiv ℝ g z (L 1) = fderiv ℝ g z (1, GKEK.Phase.mk 0 0)
  congr 2

private theorem hpiPositionZeroDerivativesOutsideSupport {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (z : ℝ × GKEK.Phase d) (hz : z ∉ tsupport φ) :
    GKEK.gradP φ z = 0 ∧ GKEK.gradQ φ z = 0 ∧ GKEK.dT φ z = 0 := by
  have hfd : fderiv ℝ φ z = 0 := fderiv_of_notMem_tsupport ℝ hz
  have hdiff : DifferentiableAt ℝ φ z := hφ.differentiable (by norm_num) z
  have hpoint : (z.1, GKEK.Phase.mk z.2.q z.2.p) = z :=
    Prod.ext rfl (hpiPositionPhaseMkQP z.2)
  have hp : GKEK.gradP φ z = 0 := by
    ext i
    change gradient (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p))
      z.2.p i = 0
    rw [show gradient (fun p : GKEK.Pos d => φ
        (z.1, GKEK.Phase.mk z.2.q p)) z.2.p i =
          fderiv ℝ (fun p : GKEK.Pos d => φ
            (z.1, GKEK.Phase.mk z.2.q p)) z.2.p (EuclideanSpace.single i 1) by
        calc
          _ = inner ℝ (gradient (fun p : GKEK.Pos d => φ
              (z.1, GKEK.Phase.mk z.2.q p)) z.2.p)
              (EuclideanSpace.single i 1) := by rw [EuclideanSpace.inner_single_right]; simp
          _ = _ := inner_gradient_left]
    rw [hpiPositionPSliceFDeriv φ z.1 z.2.q z.2.p
      (EuclideanSpace.single i 1) (by simpa [hpoint] using hdiff), hpoint, hfd]
    simp
  have hq : GKEK.gradQ φ z = 0 := by
    ext i
    change gradient (fun q : GKEK.Pos d => φ (z.1, GKEK.Phase.mk q z.2.p))
      z.2.q i = 0
    rw [show gradient (fun q : GKEK.Pos d => φ
        (z.1, GKEK.Phase.mk q z.2.p)) z.2.q i =
          fderiv ℝ (fun q : GKEK.Pos d => φ
            (z.1, GKEK.Phase.mk q z.2.p)) z.2.q (EuclideanSpace.single i 1) by
        calc
          _ = inner ℝ (gradient (fun q : GKEK.Pos d => φ
              (z.1, GKEK.Phase.mk q z.2.p)) z.2.q)
              (EuclideanSpace.single i 1) := by rw [EuclideanSpace.inner_single_right]; simp
          _ = _ := inner_gradient_left]
    rw [hpiPositionQSliceFDeriv φ z.1 z.2.q z.2.p
      (EuclideanSpace.single i 1) (by simpa [hpoint] using hdiff), hpoint, hfd]
    simp
  have ht : GKEK.dT φ z = 0 := by
    rw [GKEK.dT, hpiPositionTimeFDeriv φ z (by simpa [hpoint] using hdiff), hfd]
    simp
  exact ⟨hp, hq, ht⟩

private theorem hpiPositionPartialZeroOutsideSupport {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (z : ℝ × GKEK.Phase d) (hz : z ∉ tsupport φ) (i : Fin d) :
    GKEK.spacetimeMomentumPartial φ i z = 0 := by
  have hfd : fderiv ℝ φ z = 0 := fderiv_of_notMem_tsupport ℝ hz
  have hdiff : DifferentiableAt ℝ φ z := hφ.differentiable (by norm_num) z
  have hpoint : (z.1, GKEK.Phase.mk z.2.q z.2.p) = z :=
    Prod.ext rfl (hpiPositionPhaseMkQP z.2)
  rw [GKEK.spacetimeMomentumPartial, hpiPositionPSliceFDeriv φ z.1 z.2.q z.2.p
    (EuclideanSpace.single i 1) (by simpa [hpoint] using hdiff), hpoint, hfd]
  simp

private theorem hpiPositionTransportZeroOutsideSupport {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (z : ℝ × GKEK.Phase d) (hz : z ∉ tsupport φ) :
    GKEK.kineticTransport φ z = 0 := by
  rcases hpiPositionZeroDerivativesOutsideSupport φ hφ z hz with ⟨_, hq, ht⟩
  simp [GKEK.kineticTransport, hq, ht]

private theorem hpiPositionOpenCylinderOpen {d : ℕ} (r : ℝ) (hr : 0 < r) :
    IsOpen (GKEK.kineticOpenCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0)) := by
  have hset : GKEK.kineticOpenCylinder (d := d) r hr
      (0, GKEK.Phase.mk 0 0) =
      {z | -r ^ 2 < z.1} ∩ {z | z.1 < 0} ∩
        {z | ‖z.2.q‖ < r ^ 3} ∩ {z | ‖z.2.p‖ < r} := by
    ext z
    simp [GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p,
      GKEK.Phase.mk, and_assoc]
  rw [hset]
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.fst z.2)
    exact (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.snd z.2)
    exact (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hqnorm : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.q‖) :=
    continuous_norm.comp hq
  have hpnorm : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.p‖) :=
    continuous_norm.comp hp
  simpa only [Set.inter_assoc] using (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt hqnorm continuous_const).inter (isOpen_lt hpnorm continuous_const)))

private theorem hpiPositionCylinderSubset {d : ℕ} :
    GKEK.kineticCylinder (d := d) 3 (by norm_num) (0, GKEK.Phase.mk 0 0) ⊆
      GKEK.kineticCylinder (d := d) 5 (by norm_num) (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  rcases (show -3 ^ 2 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < 3 ^ 3 ∧ ‖z.2.p‖ < 3 by
    simpa [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hz)
    with ⟨ht, ht0, hq, hp⟩
  have hq' : ‖z.2.q‖ < (5 : ℝ) ^ 3 := lt_trans hq (by norm_num)
  have hp' : ‖z.2.p‖ < 5 := lt_trans hp (by norm_num)
  simpa [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using
    (show -5 ^ 2 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < 5 ^ 3 ∧ ‖z.2.p‖ < 5 by
      exact ⟨by nlinarith, ht0, hq', hp'⟩)

private theorem hpiPositionOpenCylinderSubset {d : ℕ} :
    GKEK.kineticOpenCylinder (d := d) 3 (by norm_num) (0, GKEK.Phase.mk 0 0) ⊆
      GKEK.kineticOpenCylinder (d := d) 5 (by norm_num) (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  rcases (show -3 ^ 2 < z.1 ∧ z.1 < 0 ∧ ‖z.2.q‖ < 3 ^ 3 ∧ ‖z.2.p‖ < 3 by
    simpa [GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hz)
    with ⟨ht, ht0, hq, hp⟩
  have hq' : ‖z.2.q‖ < (5 : ℝ) ^ 3 := lt_trans hq (by norm_num)
  have hp' : ‖z.2.p‖ < 5 := lt_trans hp (by norm_num)
  simpa [GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using
    (show -5 ^ 2 < z.1 ∧ z.1 < 0 ∧ ‖z.2.q‖ < 5 ^ 3 ∧ ‖z.2.p‖ < 5 by
      exact ⟨by nlinarith, ht0, hq', hp'⟩)

private theorem hpiPositionWeakGradientRestrict {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn
      (GKEK.kineticOpenCylinder 5 (by norm_num) (0, GKEK.Phase.mk 0 0)) f g) :
    GKEK.HasWeakMomentumGradientSpacetimeOn
      (GKEK.kineticOpenCylinder 3 (by norm_num) (0, GKEK.Phase.mk 0 0)) f g := by
  have hU5open := hpiPositionOpenCylinderOpen (d := d) 5 (by norm_num)
  have hU3open := hpiPositionOpenCylinderOpen (d := d) 3 (by norm_num)
  have hU35 := hpiPositionOpenCylinderSubset (d := d)
  refine ⟨hU3open, ?_, ?_, ?_, ?_⟩
  · exact hweak.2.1.mono_measure
      (Measure.restrict_mono_ae (μ := volume)
        (Filter.Eventually.of_forall hU35))
  · intro K hK hK3
    exact hweak.2.2.1 K hK (hK3.trans hU35)
  · intro K hK hK3
    exact hweak.2.2.2.1 K hK (hK3.trans hU35)
  · intro φ hφ hsupp i
    have hsupp5 : tsupport φ ⊆
        GKEK.kineticOpenCylinder 5 (by norm_num) (0, GKEK.Phase.mk 0 0) :=
      hsupp.trans hU35
    have hleft := hweak.2.2.2.2 φ hφ hsupp5 i
    have hleftEq :
        ∫ z in GKEK.kineticOpenCylinder 3 (by norm_num)
            (0, GKEK.Phase.mk 0 0),
          f z * GKEK.spacetimeMomentumPartial φ i z ∂volume =
        ∫ z in GKEK.kineticOpenCylinder 5 (by norm_num)
            (0, GKEK.Phase.mk 0 0),
          f z * GKEK.spacetimeMomentumPartial φ i z ∂volume := by
      symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU5open.measurableSet hU35
      intro z hz
      have hzφ : z ∉ tsupport φ := fun hh => hz.2 (hsupp hh)
      rw [hpiPositionPartialZeroOutsideSupport φ hφ.1 z hzφ i]
      simp
    have hrightEq :
        ∫ z in GKEK.kineticOpenCylinder 3 (by norm_num)
            (0, GKEK.Phase.mk 0 0),
          g z i * φ z ∂volume =
        ∫ z in GKEK.kineticOpenCylinder 5 (by norm_num)
            (0, GKEK.Phase.mk 0 0),
          g z i * φ z ∂volume := by
      symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU5open.measurableSet hU35
      intro z hz
      have hzφ : z ∉ tsupport φ := fun hh => hz.2 (hsupp hh)
      rw [image_eq_zero_of_notMem_tsupport hzφ]
      simp
    rw [hleftEq, hrightEq]
    exact hleft

private theorem hpiPositionWeakSubsolutionRestrict {d : ℕ}
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (f : ℝ × GKEK.Phase d → ℝ)
    (hsub : GKEK.IsWeakSubsolution
      (GKEK.kineticOpenCylinder 5 (by norm_num) (0, GKEK.Phase.mk 0 0))
      A B (fun _ => 0) f) :
    GKEK.IsWeakSubsolution
      (GKEK.kineticOpenCylinder 3 (by norm_num) (0, GKEK.Phase.mk 0 0))
      A B (fun _ => 0) f := by
  rcases hsub with ⟨g, hweak, hineq⟩
  let hgrad := hweak
  have hU5open := hpiPositionOpenCylinderOpen (d := d) 5 (by norm_num)
  have hU35 := hpiPositionOpenCylinderSubset (d := d)
  have hgrad3 := hpiPositionWeakGradientRestrict f g hgrad
  refine ⟨g, hgrad3, ?_⟩
  intro φ hφ hsupp hnonneg
  have hsupp5 : tsupport φ ⊆
      GKEK.kineticOpenCylinder 5 (by norm_num) (0, GKEK.Phase.mk 0 0) :=
    hsupp.trans hU35
  have hleft := hineq φ hφ hsupp5 hnonneg
  have htransportEq :
      ∫ z in GKEK.kineticOpenCylinder 3 (by norm_num)
          (0, GKEK.Phase.mk 0 0),
        f z * GKEK.kineticTransport φ z ∂volume =
      ∫ z in GKEK.kineticOpenCylinder 5 (by norm_num)
          (0, GKEK.Phase.mk 0 0),
        f z * GKEK.kineticTransport φ z ∂volume := by
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU5open.measurableSet hU35
    intro z hz
    have hzφ : z ∉ tsupport φ := fun hh => hz.2 (hsupp hh)
    simp [hpiPositionTransportZeroOutsideSupport φ hφ.1 z hzφ]
  have hdiffusionEq :
      ∫ z in GKEK.kineticOpenCylinder 3 (by norm_num)
          (0, GKEK.Phase.mk 0 0),
        inner ℝ (A z (g z)) (GKEK.gradP φ z) ∂volume =
      ∫ z in GKEK.kineticOpenCylinder 5 (by norm_num)
          (0, GKEK.Phase.mk 0 0),
        inner ℝ (A z (g z)) (GKEK.gradP φ z) ∂volume := by
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU5open.measurableSet hU35
    intro z hz
    have hzφ : z ∉ tsupport φ := fun hh => hz.2 (hsupp hh)
    simp [hpiPositionZeroDerivativesOutsideSupport φ hφ.1 z hzφ]
  have hsourceEq :
      ∫ z in GKEK.kineticOpenCylinder 3 (by norm_num)
          (0, GKEK.Phase.mk 0 0),
        (inner ℝ (B z) (g z) + (fun _ : ℝ × GKEK.Phase d => 0) z) * φ z ∂volume =
      ∫ z in GKEK.kineticOpenCylinder 5 (by norm_num)
          (0, GKEK.Phase.mk 0 0),
        (inner ℝ (B z) (g z) + (fun _ : ℝ × GKEK.Phase d => 0) z) * φ z ∂volume := by
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU5open.measurableSet hU35
    intro z hz
    have hzφ : z ∉ tsupport φ := fun hh => hz.2 (hsupp hh)
    simp [image_eq_zero_of_notMem_tsupport hzφ]
  simpa only [htransportEq, hdiffusionEq, hsourceEq] using hleft

private def hpiPositionShiftPoint {d : ℕ} (ε : ℝ) (w : GKEK.Pos d)
    (z : ℝ × GKEK.Phase d) : ℝ × GKEK.Phase d :=
  (z.1, GKEK.Phase.mk (z.2.q + ε • w) z.2.p)

private def hpiPositionShiftVector {d : ℕ} (ε : ℝ) (w : GKEK.Pos d) :
    ℝ × GKEK.Phase d := (0, GKEK.Phase.mk (ε • w) 0)

private instance instHpiPositionSpaceTimeIsAddHaarMeasure {d : ℕ} :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × GKEK.Phase d)) := by
  rw [Measure.volume_eq_prod]
  exact Measure.prod.instIsAddHaarMeasure _ _

private theorem hpiPositionShiftPoint_eq_add {d : ℕ} (ε : ℝ)
    (w : GKEK.Pos d) (z : ℝ × GKEK.Phase d) :
    hpiPositionShiftPoint ε w z = hpiPositionShiftVector ε w + z := by
  change (z.1, GKEK.Phase.mk (z.2.q + ε • w) z.2.p) =
    (0 + z.1, GKEK.Phase.mk (ε • w) 0 + z.2)
  apply Prod.ext
  · simp
  apply WithLp.ofLp_injective
  have hz : z.2.ofLp = (z.2.q, z.2.p) := by
    apply Prod.ext <;> rfl
  rw [WithLp.ofLp_add, hz]
  change (z.2.q + ε • w, z.2.p) = (ε • w + z.2.q, 0 + z.2.p)
  exact Prod.ext (add_comm _ _) (by simp)

private theorem hpiPositionShiftMeasurePreserving {d : ℕ} (ε : ℝ)
    (w : GKEK.Pos d) :
    MeasurePreserving (hpiPositionShiftPoint ε w) volume volume := by
  convert measurePreserving_add_left volume (hpiPositionShiftVector ε w) using 1
  funext z
  exact hpiPositionShiftPoint_eq_add ε w z

private theorem hpiPositionShiftJointContinuous {d : ℕ} (ε : ℝ) :
    Continuous (fun a : GKEK.Pos d × (ℝ × GKEK.Phase d) =>
      hpiPositionShiftPoint ε a.1 a.2) := by
  have hlinear : Continuous (fun w : GKEK.Pos d => ε • w) :=
    (ε • (ContinuousLinearMap.id ℝ (GKEK.Pos d))).continuous
  have hphase : Continuous (fun w : GKEK.Pos d => GKEK.Phase.mk (ε • w) 0) := by
    change Continuous (fun w => WithLp.toLp 2 (ε • w, (0 : GKEK.Pos d)))
    exact (WithLp.prod_continuous_toLp 2 _ _).comp
      (hlinear.prodMk continuous_const)
  have hvec : Continuous (fun w : GKEK.Pos d => hpiPositionShiftVector ε w) :=
    continuous_const.prodMk hphase
  have hadd : Continuous (fun a : GKEK.Pos d × (ℝ × GKEK.Phase d) =>
      hpiPositionShiftVector ε a.1 + a.2) :=
    (hvec.comp continuous_fst).add continuous_snd
  have heq : (fun a : GKEK.Pos d × (ℝ × GKEK.Phase d) =>
      hpiPositionShiftPoint ε a.1 a.2) =
      fun a => hpiPositionShiftVector ε a.1 + a.2 := by
    funext a
    exact hpiPositionShiftPoint_eq_add ε a.1 a.2
  rw [heq]
  exact hadd

private theorem hpiPositionShiftShearMeasurePreserving {d : ℕ} (ε : ℝ)
    (B : Set (GKEK.Pos d)) :
    MeasurePreserving
      (fun a : GKEK.Pos d × (ℝ × GKEK.Phase d) =>
        (a.1, hpiPositionShiftPoint ε a.1 a.2))
      ((volume.restrict B).prod volume) ((volume.restrict B).prod volume) := by
  apply MeasurePreserving.skew_product (MeasurePreserving.id (volume.restrict B))
  · exact (hpiPositionShiftJointContinuous ε).measurable
  · filter_upwards with w
    exact (hpiPositionShiftMeasurePreserving ε w).map_eq

private theorem hpiPositionCylinderOneSubsetClosedBall {d : ℕ} :
    GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0) ⊆
      Metric.closedBall (0 : ℝ × GKEK.Phase d) 3 := by
  intro z hz
  have hcoords : -1 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < 1 ∧ ‖z.2.p‖ < 1 := by
    simpa [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hz
  rcases hcoords with ⟨ht, ht0, hq, hp⟩
  have hq' : ‖z.2.q‖ ≤ 1 := hq.le
  have hp' : ‖z.2.p‖ ≤ 1 := hp.le
  have hphase : ‖z.2‖ ≤ 2 := by
    rw [← hpiPositionPhaseMkQP z.2]
    have hsplit : GKEK.Phase.mk z.2.q z.2.p =
        GKEK.Phase.mk z.2.q 0 + GKEK.Phase.mk 0 z.2.p := by
      apply WithLp.ofLp_injective
      simp [GKEK.Phase.mk, WithLp.ofLp_add]
    rw [hsplit]
    calc
      _ ≤ ‖GKEK.Phase.mk z.2.q 0‖ + ‖GKEK.Phase.mk 0 z.2.p‖ := norm_add_le _ _
      _ = ‖z.2.q‖ + ‖z.2.p‖ := by simp [GKEK.Phase.mk]
      _ ≤ 2 := by linarith
  have htNorm : ‖z.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  rw [Metric.mem_closedBall, dist_zero_right]
  change max ‖z.1‖ ‖z.2‖ ≤ 3
  exact max_le (le_trans htNorm (by norm_num))
    (le_trans hphase (by norm_num))

private theorem hpiPositionCylinderMeasurableSet {d : ℕ} (r : ℝ) (hr : 0 < r) :
    MeasurableSet
      (GKEK.kineticCylinder (d := d) r hr
        (0, GKEK.Phase.mk 0 0)) := by
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      WithLp.fst z.2)
    exact (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      WithLp.snd z.2)
    exact (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hset : GKEK.kineticCylinder (d := d) r hr
      (0, GKEK.Phase.mk 0 0) =
      {z | -r ^ 2 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < r ^ 3 ∧ ‖z.2.p‖ < r} := by
    ext z
    simp [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
      GKEK.Phase.mk]
  rw [hset]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (continuous_norm.measurable.comp hq.measurable)
        measurable_const).inter
        (measurableSet_lt (continuous_norm.measurable.comp hp.measurable)
          measurable_const)))

private theorem hpiPositionCylinderTwoSubsetThree {d : ℕ} :
    GKEK.kineticCylinder (d := d) 2 (by norm_num)
        (0, GKEK.Phase.mk 0 0) ⊆
      GKEK.kineticCylinder (d := d) 3 (by norm_num)
        (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  rcases (show -2 ^ 2 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < 2 ^ 3 ∧ ‖z.2.p‖ < 2 by
    simpa [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
      GKEK.Phase.mk] using hz) with ⟨ht, ht0, hq, hp⟩
  simpa [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk] using
    (show -3 ^ 2 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < 3 ^ 3 ∧ ‖z.2.p‖ < 3 by
      exact ⟨by nlinarith, ht0, lt_trans hq (by norm_num),
        lt_trans hp (by norm_num)⟩)

private theorem hpiPositionCylinderOneSubsetTwo {d : ℕ} :
    GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0) ⊆
      GKEK.kineticCylinder (d := d) 2 (by norm_num)
        (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  rcases (show -1 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < 1 ∧ ‖z.2.p‖ < 1 by
    simpa [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
      GKEK.Phase.mk] using hz) with ⟨ht, ht0, hq, hp⟩
  simpa [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk] using
    (show -2 ^ 2 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < 2 ^ 3 ∧ ‖z.2.p‖ < 2 by
      exact ⟨by nlinarith, ht0, lt_trans hq (by norm_num),
        lt_trans hp (by norm_num)⟩)

private theorem hpiPositionCylinderThreeSubsetClosedBall {d : ℕ} :
    GKEK.kineticCylinder (d := d) 3 (by norm_num)
        (0, GKEK.Phase.mk 0 0) ⊆
      Metric.closedBall (0 : ℝ × GKEK.Phase d) 32 := by
  intro z hz
  have hcoords : -3 ^ 2 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < 3 ^ 3 ∧ ‖z.2.p‖ < 3 := by
    simpa [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
      GKEK.Phase.mk] using hz
  rcases hcoords with ⟨ht, ht0, hq, hp⟩
  have hphase : ‖z.2‖ ≤ 30 := by
    rw [← hpiPositionPhaseMkQP z.2]
    have hsplit : GKEK.Phase.mk z.2.q z.2.p =
        GKEK.Phase.mk z.2.q 0 + GKEK.Phase.mk 0 z.2.p := by
      apply WithLp.ofLp_injective
      simp [GKEK.Phase.mk, WithLp.ofLp_add]
    rw [hsplit]
    calc
      _ ≤ ‖GKEK.Phase.mk z.2.q 0‖ + ‖GKEK.Phase.mk 0 z.2.p‖ := norm_add_le _ _
      _ = ‖z.2.q‖ + ‖z.2.p‖ := by simp [GKEK.Phase.mk]
      _ ≤ 30 := by norm_num at hq hp ⊢; linarith
  have htNorm : ‖z.1‖ ≤ 9 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  rw [Metric.mem_closedBall, dist_zero_right]
  change max ‖z.1‖ ‖z.2‖ ≤ 32
  exact max_le (le_trans htNorm (by norm_num))
    (le_trans hphase (by norm_num))

private theorem hpiPositionExtensionMemLp {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ)
    (hf : MemLp f 2 (volume.restrict
      (GKEK.kineticCylinder (d := d) 3 (by norm_num)
        (0, GKEK.Phase.mk 0 0)))) :
    MemLp ((GKEK.kineticCylinder (d := d) 3 (by norm_num)
      (0, GKEK.Phase.mk 0 0)).indicator f) 2 volume := by
  rw [memLp_indicator_iff_restrict
    (show NullMeasurableSet
      (GKEK.kineticCylinder (d := d) 3 (by norm_num)
        (0, GKEK.Phase.mk 0 0)) volume from
      (hpiPositionCylinderMeasurableSet (d := d) 3 (by norm_num)).nullMeasurableSet)]
  exact hf

set_option linter.style.haveILetI false in
private theorem hpiPositionDifferenceIntegrableOn {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ)
    (hf : MemLp f 2 (volume.restrict
      (GKEK.kineticCylinder (d := d) 3 (by norm_num)
        (0, GKEK.Phase.mk 0 0))))
    (a : GKEK.Pos d) :
    IntegrableOn
      (fun z => |f (z.1, GKEK.Phase.mk (z.2.q + a) z.2.p) - f z|)
      {z | z ∈ GKEK.kineticCylinder (d := d) 2 (by norm_num)
            (0, GKEK.Phase.mk 0 0) ∧
        (z.1, GKEK.Phase.mk (z.2.q + a) z.2.p) ∈
          GKEK.kineticCylinder (d := d) 2 (by norm_num)
            (0, GKEK.Phase.mk 0 0)} volume := by
  let Q2 : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 2 (by norm_num) (0, GKEK.Phase.mk 0 0)
  let Q3 : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 3 (by norm_num) (0, GKEK.Phase.mk 0 0)
  let S : Set (ℝ × GKEK.Phase d) :=
    {z | z ∈ Q2 ∧ (z.1, GKEK.Phase.mk (z.2.q + a) z.2.p) ∈ Q2}
  let F : ℝ × GKEK.Phase d → ℝ := Q3.indicator f
  let T : ℝ × GKEK.Phase d → ℝ :=
    fun z => F (z.1, GKEK.Phase.mk (z.2.q + a) z.2.p)
  have hQ2meas := hpiPositionCylinderMeasurableSet (d := d) 2 (by norm_num)
  have hshiftCont : Continuous (fun z : ℝ × GKEK.Phase d =>
      (z.1, GKEK.Phase.mk (z.2.q + a) z.2.p)) := by
    fun_prop [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hSmeas : MeasurableSet S := by
    change MeasurableSet (Q2 ∩
      (fun z : ℝ × GKEK.Phase d =>
        (z.1, GKEK.Phase.mk (z.2.q + a) z.2.p)) ⁻¹' Q2)
    exact hQ2meas.inter (hQ2meas.preimage hshiftCont.measurable)
  have hF : MemLp F 2 volume := hpiPositionExtensionMemLp f hf
  have hshift : MeasurePreserving
      (fun z : ℝ × GKEK.Phase d =>
        (z.1, GKEK.Phase.mk (z.2.q + (1 : ℝ) • a) z.2.p)) volume volume := by
    have hshift0 := hpiPositionShiftMeasurePreserving (d := d) 1 a
    have heq : hpiPositionShiftPoint 1 a = fun z =>
        (z.1, GKEK.Phase.mk (z.2.q + (1 : ℝ) • a) z.2.p) := by
      funext z
      simp [hpiPositionShiftPoint, one_smul]
    rw [heq] at hshift0
    exact hshift0
  have hT : MemLp T 2 volume := by
    have hcomp := hF.comp_measurePreserving hshift
    have heq : T = (F ∘ fun z : ℝ × GKEK.Phase d =>
        (z.1, GKEK.Phase.mk (z.2.q + (1 : ℝ) • a) z.2.p)) := by
      funext z
      simp [T, F, Function.comp_apply, one_smul]
    rw [heq]
    exact hcomp
  have hdiff : MemLp (fun z => T z - F z) 2 volume := hT.sub hF
  have hnorm : MemLp (fun z => |T z - F z|) 2 volume := by
    simpa [Real.norm_eq_abs] using hdiff.norm
  have hSfinite : volume S < (∞ : ℝ≥0∞) := by
    apply lt_of_le_of_lt (measure_mono ?_)
      (measure_closedBall_lt_top : volume (Metric.closedBall
        (0 : ℝ × GKEK.Phase d) 32) < (∞ : ℝ≥0∞))
    intro z hz
    exact hpiPositionCylinderThreeSubsetClosedBall (hpiPositionCylinderTwoSubsetThree hz.1)
  have hnormS : MemLp (fun z => |T z - F z|) 2 (volume.restrict S) := hnorm.restrict S
  letI instHpiPositionRestrictedShiftFinite :
      IsFiniteMeasure (volume.restrict S) := ⟨by
        simpa [Measure.restrict_apply_univ] using hSfinite⟩
  have hnormS1 : MemLp (fun z => |T z - F z|) 1 (volume.restrict S) :=
    hnormS.mono_exponent (by norm_num)
  have hInt : Integrable (fun z => |T z - F z|) (volume.restrict S) :=
    hnormS1.integrable le_rfl
  have hQ2Q3 : Q2 ⊆ Q3 := hpiPositionCylinderTwoSubsetThree
  have hEq : ∀ z ∈ S,
      |T z - F z| = |f (z.1, GKEK.Phase.mk (z.2.q + a) z.2.p) - f z| := by
    intro z hz
    have hz3 : z ∈ Q3 := hQ2Q3 hz.1
    have hz'3 : (z.1, GKEK.Phase.mk (z.2.q + a) z.2.p) ∈ Q3 := hQ2Q3 hz.2
    simp [T, F, Set.indicator_of_mem, hz3, hz'3]
  have hInt' : Integrable
      (fun z => |f (z.1, GKEK.Phase.mk (z.2.q + a) z.2.p) - f z|)
      (volume.restrict S) := by
    apply hInt.congr
    filter_upwards [ae_restrict_mem hSmeas] with z hz
    exact hEq z hz
  exact hInt'

set_option linter.style.haveILetI false in
private theorem hpiPositionAverageIntegrable {d : ℕ}
    (ε : ℝ) (B : Set (GKEK.Pos d)) (hBfinite : volume B < (∞ : ℝ≥0∞))
    (E : Set (ℝ × GKEK.Phase d)) (hEmeas : MeasurableSet E)
    (hEfinite : volume E < (∞ : ℝ≥0∞)) (f : ℝ × GKEK.Phase d → ℝ)
    (hf : MemLp f 2 (volume.restrict
      (GKEK.kineticCylinder (d := d) 3 (by norm_num)
        (0, GKEK.Phase.mk 0 0)))) :
    Integrable
      ((Set.univ ×ˢ E).indicator
        (fun a : GKEK.Pos d × (ℝ × GKEK.Phase d) =>
          |(GKEK.kineticCylinder (d := d) 3 (by norm_num)
              (0, GKEK.Phase.mk 0 0)).indicator f
              (hpiPositionShiftPoint ε a.1 a.2) -
            (GKEK.kineticCylinder (d := d) 3 (by norm_num)
              (0, GKEK.Phase.mk 0 0)).indicator f a.2|))
      ((volume.restrict B).prod volume) := by
  let Q3 : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 3 (by norm_num) (0, GKEK.Phase.mk 0 0)
  let F : ℝ × GKEK.Phase d → ℝ := Q3.indicator f
  let μ : Measure (GKEK.Pos d × (ℝ × GKEK.Phase d)) :=
    (volume.restrict B).prod volume
  let S : Set (GKEK.Pos d × (ℝ × GKEK.Phase d)) := Set.univ ×ˢ E
  let D : GKEK.Pos d × (ℝ × GKEK.Phase d) → ℝ := fun a =>
    |F (hpiPositionShiftPoint ε a.1 a.2) - F a.2|
  let H : GKEK.Pos d × (ℝ × GKEK.Phase d) → ℝ := S.indicator D
  letI instHpiPositionAverageBallFinite : IsFiniteMeasure (volume.restrict B) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hBfinite⟩
  have hF : MemLp F 2 volume := hpiPositionExtensionMemLp f hf
  have hbase : MemLp (fun a : GKEK.Pos d × (ℝ × GKEK.Phase d) => F a.2) 2 μ :=
    hF.comp_snd (volume.restrict B)
  have hshift : MemLp
      (fun a : GKEK.Pos d × (ℝ × GKEK.Phase d) =>
        F (hpiPositionShiftPoint ε a.1 a.2)) 2 μ := by
    have hcomp := hbase.comp_measurePreserving
      (hpiPositionShiftShearMeasurePreserving ε B)
    change MemLp
      (fun a : GKEK.Pos d × (ℝ × GKEK.Phase d) =>
        F (hpiPositionShiftPoint ε a.1 a.2)) 2
      ((volume.restrict B).prod volume)
    exact hcomp
  have hdiff : MemLp
      (fun a : GKEK.Pos d × (ℝ × GKEK.Phase d) =>
        |F (hpiPositionShiftPoint ε a.1 a.2) - F a.2|) 2 μ := by
    have := hshift.sub hbase
    simpa [Real.norm_eq_abs] using this.norm
  have hSmeas : MeasurableSet S := MeasurableSet.univ.prod hEmeas
  have hH : MemLp H 2 μ := hdiff.indicator hSmeas.nullMeasurableSet
  have hSfinite : μ S < (∞ : ℝ≥0∞) := by
    rw [Measure.prod_prod]
    have hBuniv : (volume.restrict B) Set.univ = volume B := by simp
    rw [hBuniv]
    exact ENNReal.mul_lt_top hBfinite hEfinite
  have hH1 : MemLp H 1 μ := hH.mono_exponent_of_measure_support_ne_top
    (fun a ha => by simp [H, Set.indicator_of_notMem ha]) hSfinite.ne
    (by norm_num)
  have hresult : Integrable H μ := memLp_one_iff_integrable.mp hH1
  change Integrable H μ
  exact hresult

private theorem hpiPositionShiftIntoTwo {d : ℕ} (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε < 1) (z : ℝ × GKEK.Phase d)
    (hz : z ∈ GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)) (w : GKEK.Pos d)
    (hw : w ∈ Metric.ball (0 : GKEK.Pos d) 1) :
    (z.1, GKEK.Phase.mk (z.2.q + ε • w) z.2.p) ∈
      GKEK.kineticCylinder (d := d) 2 (by norm_num)
        (0, GKEK.Phase.mk 0 0) := by
  have hzcoords : -1 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < 1 ∧ ‖z.2.p‖ < 1 := by
    simpa [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
      GKEK.Phase.mk] using hz
  have hwnorm : ‖w‖ < 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hw
  have hsmul : ‖ε • w‖ < ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    nlinarith
  have hq : ‖z.2.q + ε • w‖ < 2 := by
    calc
      ‖z.2.q + ε • w‖ ≤ ‖z.2.q‖ + ‖ε • w‖ := norm_add_le _ _
      _ < 1 + ε := add_lt_add_of_lt_of_lt hzcoords.2.2.1 hsmul
      _ < 2 := by linarith
  have hcoords : -2 ^ 2 < z.1 ∧ z.1 ≤ 0 ∧
      ‖z.2.q + ε • w‖ < 2 ^ 3 ∧ ‖z.2.p‖ < 2 := by
    exact ⟨by nlinarith [hzcoords.1], hzcoords.2.1,
      lt_trans hq (by norm_num), lt_trans hzcoords.2.2.2 (by norm_num)⟩
  simpa [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk] using hcoords

private theorem hpiPositionShiftLocalizedBound {d : ℕ} (lam Λ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
        (B : ℝ × GKEK.Phase d → GKEK.Pos d)
        (f : ℝ × GKEK.Phase d → ℝ),
        GKEK.Internal.Regularity.CoefficientClass lam Λ A B (fun _ => 0) →
        GKEK.IsKineticCylinderH 5 (by norm_num) (0, GKEK.Phase.mk 0 0) f →
        GKEK.IsWeakSubsolution
          (GKEK.kineticOpenCylinder 5 (by norm_num) (0, GKEK.Phase.mk 0 0))
          A B (fun _ => 0) f →
        (∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder 5 (by norm_num) (0, GKEK.Phase.mk 0 0)), 0 ≤ f z) →
        ∀ a : GKEK.Pos d, ‖a‖ ≤ 1 →
          ∫ z in {z | z ∈ GKEK.kineticCylinder (d := d) 2 (by norm_num)
                (0, GKEK.Phase.mk 0 0) ∧
              (z.1, GKEK.Phase.mk (z.2.q + a) z.2.p) ∈
                GKEK.kineticCylinder 2 (by norm_num) (0, GKEK.Phase.mk 0 0)},
            |f (z.1, GKEK.Phase.mk (z.2.q + a) z.2.p) - f z| ∂volume ≤
            C * ‖a‖ ^ (1 / 3 : ℝ) *
              (eLpNorm f 2 (volume.restrict
                (GKEK.kineticCylinder (d := d) 3 (by norm_num)
                  (0, GKEK.Phase.mk 0 0)))).toReal := by
  obtain ⟨C₀, hC₀, hR⟩ :=
    GKEK.Internal.Regularity.localizedTranslationEstimate (d := d) lam Λ
  obtain ⟨C₃, hC₃, _, hR₃⟩ := hR 3 (by norm_num)
  let Cprime : ℝ := (1 + (3 - 2)⁻¹) *
    (1 + (3 - 2)⁻¹ ^ 2 + 3 / ((3 - 2) * 2 ^ 2) + 1 / ((3 - 2) * 2))
  let C : ℝ := C₃ * 3 ^ (2 * d + 1) * Cprime
  refine ⟨C, by positivity, ?_⟩
  intro A B f hcoef hH hsub hnonneg a ha
  rcases hH with ⟨g, hf, hg, hgrad⟩
  have hQ35 := hpiPositionCylinderSubset (d := d)
  have hU35 := hpiPositionOpenCylinderSubset (d := d)
  have hH3 : GKEK.IsKineticCylinderH 3 (by norm_num)
      (0, GKEK.Phase.mk 0 0) f := by
    refine ⟨g, ?_, ?_, hpiPositionWeakGradientRestrict f g hgrad⟩
    · exact hf.mono_measure (Measure.restrict_mono_ae (μ := volume)
        (Filter.Eventually.of_forall hQ35))
    · exact hg.mono_measure (Measure.restrict_mono_ae (μ := volume)
        (Filter.Eventually.of_forall hQ35))
  have hsub3 := hpiPositionWeakSubsolutionRestrict A B f hsub
  have hnonneg3 : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder (d := d) 3 (by norm_num) (0, GKEK.Phase.mk 0 0)),
      0 ≤ f z :=
    ae_mono (Measure.restrict_mono_ae (μ := volume)
      (Filter.Eventually.of_forall hQ35)) hnonneg
  have hgain := hR₃ 2 (by norm_num) (by norm_num)
    (0, GKEK.Phase.mk 0 0) A B (fun _ => 0) f hcoef hH3 hsub3 hnonneg3 a ha
  have hzero : eLpNorm (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) 2
      (volume.restrict (GKEK.kineticCylinder (d := d) 3 (by norm_num)
        (0, GKEK.Phase.mk 0 0))) = 0 := by simp
  let Q3 : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 3 (by norm_num) (0, GKEK.Phase.mk 0 0)
  let N : ℝ := (eLpNorm f 2 (volume.restrict Q3)).toReal
  calc
    _ ≤ C₃ * ‖a‖ ^ (1 / 3 : ℝ) * 3 ^ (2 * d + 1) * Cprime * N := by
      simpa [Cprime, Q3, N, hzero] using hgain
    _ = C * ‖a‖ ^ (1 / 3 : ℝ) * N := by
      dsimp [C]
      ring

set_option linter.style.haveILetI false in
/-- The position step in the proof of the kinetic Poincaré inequality with error. -/
theorem hpiPositionShiftBound {d : ℕ} (lam Λ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ε : ℝ), 0 < ε → ε < 1 →
      ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
        (B : ℝ × GKEK.Phase d → GKEK.Pos d)
        (f : ℝ × GKEK.Phase d → ℝ),
        GKEK.Internal.Regularity.CoefficientClass lam Λ A B (fun _ => 0) →
        GKEK.IsKineticCylinderH 5 (by norm_num) (0, GKEK.Phase.mk 0 0) f →
        GKEK.IsWeakSubsolution
          (GKEK.kineticOpenCylinder 5 (by norm_num) (0, GKEK.Phase.mk 0 0))
          A B (fun _ => 0) f →
        (∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder 5 (by norm_num) (0, GKEK.Phase.mk 0 0)), 0 ≤ f z) →
        ∀ η : ℝ, 0 < η → η < 1 →
        ∫ z in GKEK.kineticCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0) ∩
            {z | z.1 ≤ -η},
          ∫ w in Metric.ball (0 : GKEK.Pos d) 1,
            |f (z.1, GKEK.Phase.mk (z.2.q + ε • w) z.2.p) - f z|
              ∂volume ∂volume ≤
          C * ε ^ (1 / 3 : ℝ) *
            (eLpNorm f 2 (volume.restrict
              (GKEK.kineticCylinder 3 (by norm_num)
                (0, GKEK.Phase.mk 0 0)))).toReal := by
  obtain ⟨C₀, hC₀, hgain⟩ := hpiPositionShiftLocalizedBound (d := d) lam Λ
  let Wball : Set (GKEK.Pos d) := Metric.ball (0 : GKEK.Pos d) 1
  let Q1 : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0)
  let Q3 : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 3 (by norm_num) (0, GKEK.Phase.mk 0 0)
  let C : ℝ := C₀ * (1 + (volume Wball).toReal)
  refine ⟨C, by positivity, ?_⟩
  intro ε hε hε1 A B f hcoef hH hsub hnonneg η hη hη1
  let E : Set (ℝ × GKEK.Phase d) := Q1 ∩ {z | z.1 ≤ -η}
  let μW : Measure (GKEK.Pos d) := volume.restrict Wball
  let F : ℝ × GKEK.Phase d → ℝ := Q3.indicator f
  let P : GKEK.Pos d × (ℝ × GKEK.Phase d) → ℝ := fun a =>
    |f (a.2.1, GKEK.Phase.mk (a.2.2.q + ε • a.1) a.2.2.p) - f a.2|
  let D : GKEK.Pos d × (ℝ × GKEK.Phase d) → ℝ := fun a =>
    |F (hpiPositionShiftPoint ε a.1 a.2) - F a.2|
  let H : GKEK.Pos d × (ℝ × GKEK.Phase d) → ℝ :=
    (Set.univ ×ˢ E).indicator D
  have hQ35 := hpiPositionCylinderSubset (d := d)
  have hHorig := hH
  rcases hH with ⟨_, hf5, _, _⟩
  have hf3 : MemLp f 2 (volume.restrict Q3) := by
    exact hf5.mono_measure (Measure.restrict_mono_ae (μ := volume)
      (Filter.Eventually.of_forall hQ35))
  have hQ1meas := hpiPositionCylinderMeasurableSet (d := d) 1 (by norm_num)
  have hEmeas : MeasurableSet E :=
    hQ1meas.inter (measurableSet_le measurable_fst measurable_const)
  have hWmeas : MeasurableSet Wball := Metric.isOpen_ball.measurableSet
  have hWfinite : volume Wball < (∞ : ℝ≥0∞) := measure_ball_lt_top
  letI instHpiPositionMainBallFinite : IsFiniteMeasure μW := ⟨by
    simpa [μW, Measure.restrict_apply_univ] using hWfinite⟩
  have hEfinite : volume E < (∞ : ℝ≥0∞) := by
    apply lt_of_le_of_lt (measure_mono ?_)
      (measure_closedBall_lt_top : volume
        (Metric.closedBall (0 : ℝ × GKEK.Phase d) 3) < (∞ : ℝ≥0∞))
    intro z hz
    exact hpiPositionCylinderOneSubsetClosedBall hz.1
  have hprodInt : Integrable H (μW.prod volume) := by
    simpa [H, D, F, Q3, μW] using
      hpiPositionAverageIntegrable (d := d) ε Wball hWfinite E hEmeas hEfinite f hf3
  have hpoint (w : GKEK.Pos d) (z : ℝ × GKEK.Phase d)
      (hw : w ∈ Wball) (hz : z ∈ E) : H (w, z) = P (w, z) := by
    have hzQ2 := hpiPositionCylinderOneSubsetTwo hz.1
    have hzQ3 := hpiPositionCylinderTwoSubsetThree hzQ2
    have hz'Q2 := hpiPositionShiftIntoTwo ε hε hε1 z hz.1 w hw
    have hz'Q3 := hpiPositionCylinderTwoSubsetThree hz'Q2
    have hpair : (w, z) ∈ Set.univ ×ˢ E := by simp [hz]
    dsimp [H, D, P, F, hpiPositionShiftPoint]
    rw [Set.indicator_of_mem hpair, Set.indicator_of_mem hz'Q3,
      Set.indicator_of_mem hzQ3]
  have hHrepr (w : GKEK.Pos d) (z : ℝ × GKEK.Phase d) :
      H (w, z) = E.indicator (fun z => D (w, z)) z := by
    by_cases hz : z ∈ E <;> simp [H, hz]
  have hinner (w : GKEK.Pos d) (hw : w ∈ Wball) :
      ∫ z, H (w, z) ∂volume = ∫ z in E, P (w, z) ∂volume := by
    have heq : (fun z => H (w, z)) = E.indicator (fun z => P (w, z)) := by
      funext z
      by_cases hz : z ∈ E
      · have hp : D (w, z) = P (w, z) := by
          simpa [H, hz] using hpoint w z hw hz
        simpa [H, hz] using hp
      · simp [H, hz]
    rw [heq, integral_indicator hEmeas]
  have htargetStart :
      (∫ z in E, ∫ w in Wball, P (w, z) ∂volume ∂volume) =
        ∫ z in E, ∫ w, H (w, z) ∂μW ∂volume := by
    apply setIntegral_congr_fun hEmeas
    intro z hz
    apply setIntegral_congr_fun hWmeas
    intro w hw
    exact (hpoint w z hw hz).symm
  have htargetFull :
      (∫ z in E, ∫ w, H (w, z) ∂μW ∂volume) =
        ∫ z, ∫ w, H (w, z) ∂μW ∂volume := by
    calc
      _ = ∫ z in E, ∫ w, D (w, z) ∂μW ∂volume := by
        apply setIntegral_congr_fun hEmeas
        intro z hz
        apply integral_congr_ae
        filter_upwards with w
        simp [H, hz]
      _ = ∫ z, ∫ w, H (w, z) ∂μW ∂volume := by
        symm
        calc
          ∫ z, ∫ w, H (w, z) ∂μW ∂volume =
              ∫ z in E, ∫ w, D (w, z) ∂μW ∂volume := by
            calc
              _ = ∫ z, ∫ w, E.indicator (fun z => D (w, z)) z ∂μW ∂volume := by
                apply integral_congr_ae
                filter_upwards with z
                apply integral_congr_ae
                filter_upwards with w
                exact hHrepr w z
              _ = ∫ z in E, ∫ w, D (w, z) ∂μW ∂volume := by
                simpa [Function.uncurry] using
                  (integral_integral_indicator (μ := volume) (ν := μW)
                    (f := fun z w => D (w, z)) hEmeas)
          _ = ∫ z in E, ∫ w, D (w, z) ∂μW ∂volume := rfl
  have hswap :
      (∫ w, ∫ z, H (w, z) ∂volume ∂μW) =
        ∫ z, ∫ w, H (w, z) ∂μW ∂volume := by
    simpa [Function.uncurry] using
      (integral_integral_swap (μ := μW) (ν := volume)
        (f := fun w z => H (w, z)) hprodInt)
  have htarget :
      (∫ z in E, ∫ w in Wball, P (w, z) ∂volume ∂volume) =
        ∫ w, ∫ z, H (w, z) ∂volume ∂μW := by
    calc
      _ = ∫ z in E, ∫ w, H (w, z) ∂μW ∂volume := htargetStart
      _ = ∫ z, ∫ w, H (w, z) ∂μW ∂volume := htargetFull
      _ = ∫ w, ∫ z, H (w, z) ∂volume ∂μW := hswap.symm
  have hsliceInt : Integrable (fun w => ∫ z, H (w, z) ∂volume) μW :=
    hprodInt.integral_prod_left
  have hsliceEq :
      (fun w => ∫ z, H (w, z) ∂volume) =ᵐ[μW]
        (fun w => ∫ z in E, P (w, z) ∂volume) := by
    filter_upwards [ae_restrict_mem hWmeas] with w hw
    exact hinner w hw
  have hsliceInt' : Integrable
      (fun w => ∫ z in E, P (w, z) ∂volume) μW := hsliceInt.congr hsliceEq
  let N : ℝ := (eLpNorm f 2 (volume.restrict Q3)).toReal
  have hN : 0 ≤ N := by positivity
  have hboundW (w : GKEK.Pos d) (hw : w ∈ Wball) :
      ∫ z in E, P (w, z) ∂volume ≤ C₀ * ε ^ (1 / 3 : ℝ) * N := by
    have hwnorm : ‖w‖ < 1 := by
      simpa [Wball, Metric.mem_ball, dist_zero_right] using hw
    have hsmul : ‖ε • w‖ < ε := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      nlinarith
    have ha : ‖ε • w‖ ≤ 1 := (hsmul.trans hε1).le
    let S : Set (ℝ × GKEK.Phase d) :=
      {z | z ∈ GKEK.kineticCylinder (d := d) 2 (by norm_num)
          (0, GKEK.Phase.mk 0 0) ∧
        (z.1, GKEK.Phase.mk (z.2.q + ε • w) z.2.p) ∈
          GKEK.kineticCylinder 2 (by norm_num) (0, GKEK.Phase.mk 0 0)}
    have hES : E ⊆ S := by
      intro z hz
      exact ⟨hpiPositionCylinderOneSubsetTwo hz.1,
        hpiPositionShiftIntoTwo ε hε hε1 z hz.1 w hw⟩
    have hIntS := hpiPositionDifferenceIntegrableOn f hf3 (ε • w)
    have hmono := setIntegral_mono_set hIntS
      (ae_of_all _ fun z => abs_nonneg _)
      (Filter.Eventually.of_forall hES)
    have hfixed := hgain A B f hcoef hHorig hsub hnonneg (ε • w) ha
    have hfixed' : ∫ z in S, P (w, z) ∂volume ≤
        C₀ * ‖ε • w‖ ^ (1 / 3 : ℝ) * N := by
      simpa [S, P, N] using hfixed
    have hrpow : ‖ε • w‖ ^ (1 / 3 : ℝ) ≤ ε ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg _) hsmul.le (by norm_num)
    calc
      _ ≤ ∫ z in S, P (w, z) ∂volume := hmono
      _ ≤ C₀ * ‖ε • w‖ ^ (1 / 3 : ℝ) * N := hfixed'
      _ ≤ C₀ * ε ^ (1 / 3 : ℝ) * N := by gcongr
  have hconst : Integrable (fun _ : GKEK.Pos d => C₀ * ε ^ (1 / 3 : ℝ) * N) μW :=
    integrable_const _
  have houter := integral_mono_ae hsliceInt' hconst (by
    filter_upwards [ae_restrict_mem hWmeas] with w hw
    exact hboundW w hw)
  change (∫ z in E, ∫ w in Wball, P (w, z) ∂volume ∂volume) ≤
    C * ε ^ (1 / 3 : ℝ) * N
  calc
    _ = ∫ w, ∫ z, H (w, z) ∂volume ∂μW := htarget
    _ = ∫ w, ∫ z in E, P (w, z) ∂volume ∂μW := integral_congr_ae hsliceEq
    _ ≤ ∫ w, C₀ * ε ^ (1 / 3 : ℝ) * N ∂μW := houter
    _ ≤ C * ε ^ (1 / 3 : ℝ) * N := by
      rw [integral_const]
      have hv : 0 ≤ (volume Wball).toReal := ENNReal.toReal_nonneg
      have hWreal : μW.real Set.univ = (volume Wball).toReal := by
        simp [μW, Measure.real_def]
      rw [hWreal]
      have hbase : 0 ≤ C₀ * ε ^ (1 / 3 : ℝ) * N :=
        mul_nonneg (mul_nonneg hC₀.le (Real.rpow_nonneg hε.le _)) hN
      calc
        _ ≤ (1 + (volume Wball).toReal) *
              (C₀ * ε ^ (1 / 3 : ℝ) * N) :=
          mul_le_mul_of_nonneg_right (by linarith) hbase
        _ = C * ε ^ (1 / 3 : ℝ) * N := by dsimp [C]; ring

end GKEK.Internal.Regularity
