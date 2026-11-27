/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrThmB
public import GeometricKineticEK.Helper.Regularity.KrSecSettingPullback
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessStationaryWeakClass

/-! # Continuity of the stationary Poisson solution -/

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Regularity

private theorem poissonContinuityPhaseMkZero {d : ℕ} :
    (GKEK.Phase.mk (0 : GKEK.Pos d) 0 : GKEK.Phase d) = 0 := by
  apply WithLp.ofLp_injective
  rfl

private theorem poissonContinuityPhaseMkQP {d : ℕ} (x : GKEK.Phase d) :
    GKEK.Phase.mk x.q x.p = x := by
  apply WithLp.ofLp_injective
  rfl

private theorem poissonContinuityPhaseMkAdd {d : ℕ} (q₁ q₂ p₁ p₂ : GKEK.Pos d) :
    GKEK.Phase.mk (q₁ + q₂) (p₁ + p₂) =
      GKEK.Phase.mk q₁ p₁ + GKEK.Phase.mk q₂ p₂ := by
  apply WithLp.ofLp_injective
  simp [GKEK.Phase.mk, WithLp.ofLp_add]

private def poissonContinuityPhasePairLinear {d : ℕ}
    (A B : GKEK.Pos d →L[ℝ] GKEK.Pos d) : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm :
    GKEK.Pos d × GKEK.Pos d →L[ℝ] GKEK.Phase d).comp (A.prod B)

private theorem poissonContinuityPhasePairLinear_apply {d : ℕ}
    (A B : GKEK.Pos d →L[ℝ] GKEK.Pos d) (v : GKEK.Pos d) :
    poissonContinuityPhasePairLinear A B v = GKEK.Phase.mk (A v) (B v) := rfl

private def poissonContinuityPhaseIntoSpaceTime {d : ℕ}
    (A : GKEK.Pos d →L[ℝ] GKEK.Phase d) :
    GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) :=
  (0 : GKEK.Pos d →L[ℝ] ℝ).prod A

private theorem poissonContinuityFDerivAffineCompApply {E F : Type*}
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

private theorem poissonContinuityPSliceFDeriv {d : ℕ}
    (g : ℝ × GKEK.Phase d → ℝ) (t : ℝ) (q p e : GKEK.Pos d)
    (hg : DifferentiableAt ℝ g (t, GKEK.Phase.mk q p)) :
    fderiv ℝ (fun x : GKEK.Pos d => g (t, GKEK.Phase.mk q x)) p e =
      fderiv ℝ g (t, GKEK.Phase.mk q p) (0, GKEK.Phase.mk 0 e) := by
  let A := poissonContinuityPhasePairLinear (0 : GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (ContinuousLinearMap.id ℝ (GKEK.Pos d))
  let L := poissonContinuityPhaseIntoSpaceTime A
  let a : ℝ × GKEK.Phase d := (t, GKEK.Phase.mk q 0)
  have hmap (x : GKEK.Pos d) : L x + a = (t, GKEK.Phase.mk q x) := by
    apply Prod.ext
    · simp [L, poissonContinuityPhaseIntoSpaceTime, a]
    · change A x + GKEK.Phase.mk q 0 = GKEK.Phase.mk q x
      rw [poissonContinuityPhasePairLinear_apply, ← poissonContinuityPhaseMkAdd]
      simp
  have hpoint : L p + a = (t, GKEK.Phase.mk q p) := hmap p
  have hcomp := poissonContinuityFDerivAffineCompApply g L a p e
    (by simpa [hpoint] using hg)
  have hfun : (fun x : GKEK.Pos d => g (t, GKEK.Phase.mk q x)) =
      fun x => g (L x + a) := by
    funext x
    rw [hmap]
  rw [hfun, hcomp, hpoint]
  calc
    _ = fderiv ℝ g (t, GKEK.Phase.mk q p) (0, A e) := rfl
    _ = fderiv ℝ g (t, GKEK.Phase.mk q p) (0, GKEK.Phase.mk 0 e) := by
      congr 2

private theorem poissonContinuityQSliceFDeriv {d : ℕ}
    (g : ℝ × GKEK.Phase d → ℝ) (t : ℝ) (q p e : GKEK.Pos d)
    (hg : DifferentiableAt ℝ g (t, GKEK.Phase.mk q p)) :
    fderiv ℝ (fun x : GKEK.Pos d => g (t, GKEK.Phase.mk x p)) q e =
      fderiv ℝ g (t, GKEK.Phase.mk q p) (0, GKEK.Phase.mk e 0) := by
  let A := poissonContinuityPhasePairLinear (ContinuousLinearMap.id ℝ (GKEK.Pos d))
    (0 : GKEK.Pos d →L[ℝ] GKEK.Pos d)
  let L := poissonContinuityPhaseIntoSpaceTime A
  let a : ℝ × GKEK.Phase d := (t, GKEK.Phase.mk 0 p)
  have hmap (x : GKEK.Pos d) : L x + a = (t, GKEK.Phase.mk x p) := by
    apply Prod.ext
    · simp [L, poissonContinuityPhaseIntoSpaceTime, a]
    · change A x + GKEK.Phase.mk 0 p = GKEK.Phase.mk x p
      rw [poissonContinuityPhasePairLinear_apply, ← poissonContinuityPhaseMkAdd]
      simp
  have hpoint : L q + a = (t, GKEK.Phase.mk q p) := hmap q
  have hcomp := poissonContinuityFDerivAffineCompApply g L a q e
    (by simpa [hpoint] using hg)
  have hfun : (fun x : GKEK.Pos d => g (t, GKEK.Phase.mk x p)) =
      fun x => g (L x + a) := by
    funext x
    rw [hmap]
  rw [hfun, hcomp, hpoint]
  calc
    _ = fderiv ℝ g (t, GKEK.Phase.mk q p) (0, A e) := rfl
    _ = fderiv ℝ g (t, GKEK.Phase.mk q p) (0, GKEK.Phase.mk e 0) := by
      congr 2

private theorem poissonContinuityTimeFDeriv {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (z : ℝ × GKEK.Phase d) :
    GKEK.dT φ z = fderiv ℝ φ z (1, GKEK.Phase.mk 0 0) := by
  let L : ℝ →L[ℝ] (ℝ × GKEK.Phase d) :=
    (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] GKEK.Phase d)
  let a : ℝ × GKEK.Phase d := (0, z.2)
  have hpoint : L z.1 + a = z := by simp [L, a]
  have hcomp := poissonContinuityFDerivAffineCompApply φ L a z.1 1
    (by simpa [hpoint] using hφ.differentiable (by norm_num) z)
  have hline : (fun t : ℝ => φ (t, z.2)) = fun t => φ (L t + a) := by
    funext t
    simp [L, a]
  rw [GKEK.dT, hline]
  change deriv (fun t : ℝ => φ (L t + a)) z.1 = _
  calc
    deriv (fun t : ℝ => φ (L t + a)) z.1 =
        fderiv ℝ (fun t : ℝ => φ (L t + a)) z.1 1 :=
      (fderiv_apply_one_eq_deriv
        (f := fun t : ℝ => φ (L t + a)) (x := z.1)).symm
    _ = fderiv ℝ φ z (1, GKEK.Phase.mk 0 0) := by
      simpa [L, a, poissonContinuityPhaseMkZero] using hcomp

private theorem poissonContinuityGradCoordinate {d : ℕ} (g : GKEK.Pos d → ℝ)
    (x : GKEK.Pos d) (i : Fin d) :
    gradient g x i = fderiv ℝ g x (EuclideanSpace.single i 1) := by
  calc
    gradient g x i = inner ℝ (gradient g x) (EuclideanSpace.single i 1) := by
      rw [EuclideanSpace.inner_single_right]
      simp
    _ = fderiv ℝ g x (EuclideanSpace.single i 1) := inner_gradient_left

private theorem poissonContinuityGradPSupportSubset {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    tsupport (GKEK.gradP φ) ⊆ tsupport φ := by
  change closure (Function.support (GKEK.gradP φ)) ⊆ tsupport φ
  apply closure_minimal ?_ (isClosed_tsupport φ)
  intro z hz
  by_contra hnot
  have hfd : fderiv ℝ φ z = 0 := fderiv_of_notMem_tsupport ℝ hnot
  have hdiff : DifferentiableAt ℝ φ z := hφ.differentiable (by norm_num) z
  have hp : GKEK.gradP φ z = 0 := by
    ext i
    change gradient (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p))
      z.2.p i = 0
    rw [poissonContinuityGradCoordinate, poissonContinuityPSliceFDeriv φ z.1 z.2.q
      z.2.p (EuclideanSpace.single i 1) hdiff]
    have hzpoint : (z.1, GKEK.Phase.mk z.2.q z.2.p) = z :=
      Prod.ext rfl (poissonContinuityPhaseMkQP z.2)
    rw [hzpoint, hfd]
    simp
  exact hz hp

private theorem poissonContinuityGradQSupportSubset {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    tsupport (GKEK.gradQ φ) ⊆ tsupport φ := by
  change closure (Function.support (GKEK.gradQ φ)) ⊆ tsupport φ
  apply closure_minimal ?_ (isClosed_tsupport φ)
  intro z hz
  by_contra hnot
  have hfd : fderiv ℝ φ z = 0 := fderiv_of_notMem_tsupport ℝ hnot
  have hdiff : DifferentiableAt ℝ φ z := hφ.differentiable (by norm_num) z
  have hq : GKEK.gradQ φ z = 0 := by
    ext i
    change gradient (fun q : GKEK.Pos d => φ (z.1, GKEK.Phase.mk q z.2.p))
      z.2.q i = 0
    rw [poissonContinuityGradCoordinate, poissonContinuityQSliceFDeriv φ z.1 z.2.q
      z.2.p (EuclideanSpace.single i 1) hdiff]
    have hzpoint : (z.1, GKEK.Phase.mk z.2.q z.2.p) = z :=
      Prod.ext rfl (poissonContinuityPhaseMkQP z.2)
    rw [hzpoint, hfd]
    simp
  exact hz hq

private theorem poissonContinuityTimeSupportSubset {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    tsupport (GKEK.dT φ) ⊆ tsupport φ := by
  change closure (Function.support (GKEK.dT φ)) ⊆ tsupport φ
  apply closure_minimal ?_ (isClosed_tsupport φ)
  intro z hz
  by_contra hnot
  have hfd : fderiv ℝ φ z = 0 := fderiv_of_notMem_tsupport ℝ hnot
  have hdT : GKEK.dT φ z = 0 := by
    rw [poissonContinuityTimeFDeriv φ hφ z, hfd]
    simp
  exact hz hdT

private theorem poissonContinuityTransportSupportSubset {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    tsupport (GKEK.kineticTransport φ) ⊆ tsupport φ := by
  change closure (Function.support (GKEK.kineticTransport φ)) ⊆ tsupport φ
  apply closure_minimal ?_ (isClosed_tsupport φ)
  intro z hz
  by_contra hnot
  have hgradQ : GKEK.gradQ φ z = 0 := by
    by_contra hne
    exact hnot (poissonContinuityGradQSupportSubset φ hφ (subset_closure hne))
  have hdT : GKEK.dT φ z = 0 := by
    by_contra hne
    exact hnot (poissonContinuityTimeSupportSubset φ hφ (subset_closure hne))
  apply hz
  simp [GKEK.kineticTransport, hgradQ, hdT]

private theorem poissonContinuityMomentumPartialSupportSubset {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    tsupport (fun z => GKEK.spacetimeMomentumPartial φ i z) ⊆ tsupport φ := by
  have hEq : (fun z => GKEK.spacetimeMomentumPartial φ i z) =
      fun z => fderiv ℝ φ z (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
    funext z
    unfold GKEK.spacetimeMomentumPartial
    rw [poissonContinuityPSliceFDeriv φ z.1 z.2.q z.2.p
      (EuclideanSpace.single i 1) (hφ.differentiable (by norm_num) z)]
    have hzpoint : (z.1, GKEK.Phase.mk z.2.q z.2.p) = z :=
      Prod.ext rfl (poissonContinuityPhaseMkQP z.2)
    rw [hzpoint]
  rw [hEq]
  exact tsupport_fderiv_apply_subset ℝ _

private theorem poissonContinuityRestrictWeakGradient {d : ℕ}
    {D U : Set (ℝ × GKEK.Phase d)} {u : ℝ × GKEK.Phase d → ℝ}
    {G : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hD : IsOpen D) (hU : IsOpen U) (hUD : U ⊆ D)
    (h : GKEK.HasWeakMomentumGradientSpacetimeOn D u G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn U u G := by
  refine ⟨hU, ?_, ?_, ?_, ?_⟩
  · exact h.2.1.mono_measure
      (Measure.restrict_mono_ae (μ := volume) (Filter.Eventually.of_forall hUD))
  · intro K hK hKU
    exact h.2.2.1 K hK (hKU.trans hUD)
  · intro K hK hKU
    exact h.2.2.2.1 K hK (hKU.trans hUD)
  · intro φ hφ hsupp i
    have hsuppD : tsupport φ ⊆ D := hsupp.trans hUD
    have hEq := h.2.2.2.2 φ hφ hsuppD i
    have hleft :
        ∫ z in U, u z * GKEK.spacetimeMomentumPartial φ i z ∂volume =
          ∫ z in D, u z * GKEK.spacetimeMomentumPartial φ i z ∂volume := by
      symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet hUD
      intro z hz
      have hzφ : z ∉ tsupport φ := fun hz' => hz.2 (hsupp hz')
      have hpartial : GKEK.spacetimeMomentumPartial φ i z = 0 := by
        by_contra hne
        have hmem0 : z ∈ Function.support
            (fun z => GKEK.spacetimeMomentumPartial φ i z) := hne
        have hmem : z ∈ tsupport (fun z => GKEK.spacetimeMomentumPartial φ i z) :=
          subset_closure hmem0
        exact hzφ (poissonContinuityMomentumPartialSupportSubset φ hφ.1 i hmem)
      simp [hpartial]
    have hright :
        ∫ z in U, G z i * φ z ∂volume = ∫ z in D, G z i * φ z ∂volume := by
      symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet hUD
      intro z hz
      have hzφ : z ∉ tsupport φ := fun hz' => hz.2 (hsupp hz')
      rw [image_eq_zero_of_notMem_tsupport hzφ]
      simp
    rw [hleft, hright]
    exact hEq

private theorem poissonContinuityRestrictLocalEquation {d : ℕ}
    {D U : Set (ℝ × GKEK.Phase d)} {γ ε : ℝ}
    {B : ℝ × GKEK.Phase d → GKEK.Pos d}
    {s u : ℝ × GKEK.Phase d → ℝ} {G : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hD : IsOpen D) (hU : IsOpen U) (hUD : U ⊆ D)
    (h : GKEK.KineticLocalWeakEquation D γ ε B s u G) :
    GKEK.KineticLocalWeakEquation U γ ε B s u G := by
  rcases h with ⟨hgrad, hBG, hs, heq⟩
  refine ⟨poissonContinuityRestrictWeakGradient hD hU hUD hgrad, ?_, ?_, ?_⟩
  · exact hBG.mono_set hUD
  · exact hs.mono_set hUD
  · intro φ hφ hsupp
    have hsuppD : tsupport φ ⊆ D := hsupp.trans hUD
    have hEq := heq φ hφ hsuppD
    have htransport :
        ∫ z in U, u z * GKEK.kineticTransport φ z ∂volume =
          ∫ z in D, u z * GKEK.kineticTransport φ z ∂volume := by
      symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet hUD
      intro z hz
      have hzφ : z ∉ tsupport φ := fun hz' => hz.2 (hsupp hz')
      have htr : GKEK.kineticTransport φ z = 0 := by
        by_contra hne
        have hmem0 : z ∈ Function.support (GKEK.kineticTransport φ) := hne
        have hmem : z ∈ tsupport (GKEK.kineticTransport φ) := subset_closure hmem0
        exact hzφ (poissonContinuityTransportSupportSubset φ hφ.1 hmem)
      simp [htr]
    have hdiff :
        ∫ z in U, inner ℝ (G z) (GKEK.gradP φ z) ∂volume =
          ∫ z in D, inner ℝ (G z) (GKEK.gradP φ z) ∂volume := by
      symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet hUD
      intro z hz
      have hzφ : z ∉ tsupport φ := fun hz' => hz.2 (hsupp hz')
      have hgradP : GKEK.gradP φ z = 0 := by
        by_contra hne
        have hmem0 : z ∈ Function.support (GKEK.gradP φ) := hne
        have hmem : z ∈ tsupport (GKEK.gradP φ) := subset_closure hmem0
        exact hzφ (poissonContinuityGradPSupportSubset φ hφ.1 hmem)
      simp [hgradP]
    have hsource :
        ∫ z in U, (inner ℝ (B z) (G z) + s z) * φ z ∂volume =
          ∫ z in D, (inner ℝ (B z) (G z) + s z) * φ z ∂volume := by
      symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet hUD
      intro z hz
      have hzφ : z ∉ tsupport φ := fun hz' => hz.2 (hsupp hz')
      rw [image_eq_zero_of_notMem_tsupport hzφ]
      simp
    rw [htransport, hdiff, hsource]
    exact hEq

private theorem poissonContinuityStationarySlice {d : ℕ}
    {I : Set ℝ} {D : Set (GKEK.Phase d)}
    (hIopen : IsOpen I) (hInonempty : I.Nonempty)
    (W : ℝ × GKEK.Phase d → ℝ) (T : GKEK.Phase d → ℝ)
    (hcont : ContinuousOn W (I ×ˢ D))
    (hae : ∀ᵐ z ∂volume.restrict (I ×ˢ D), W z = T z.2) :
    ∃ V : GKEK.Phase d → ℝ, ContinuousOn V D ∧
      ∀ᵐ x ∂volume.restrict D, V x = T x := by
  have hμ : volume.restrict (I ×ˢ D : Set (ℝ × GKEK.Phase d)) =
      (volume.restrict I).prod (volume.restrict D) := by
    calc
      volume.restrict (I ×ˢ D) =
          (volume.prod volume).restrict (I ×ˢ D) := by
            rw [← Measure.volume_eq_prod ℝ (GKEK.Phase d)]
      _ = (volume.restrict I).prod (volume.restrict D) :=
            (Measure.prod_restrict I D).symm
  have hprod : ∀ᵐ z ∂((volume.restrict I).prod (volume.restrict D)),
      W z = T z.2 := by
    simpa only [hμ] using hae
  have hsections := Measure.ae_ae_of_ae_prod hprod
  have hIpos : 0 < (volume.restrict I) Set.univ := by
    rw [Measure.restrict_apply_univ]
    exact hIopen.measure_pos volume hInonempty
  have hIne : (volume.restrict I) ≠ 0 := by
    intro hzero
    have hzero' := congrArg (fun μ : Measure ℝ => μ Set.univ) hzero
    have hzero'' : (volume.restrict I) Set.univ = 0 := by
      calc
        (volume.restrict I) Set.univ = (0 : Measure ℝ) Set.univ := hzero'
        _ = 0 := rfl
    exact hIpos.ne' hzero''
  have poissonContinuityTimeAENeBot : (ae (volume.restrict I)).NeBot :=
    (MeasureTheory.ae_neBot).2 hIne
  have hIae : ∀ᵐ t ∂volume.restrict I, t ∈ I :=
    ae_restrict_mem hIopen.measurableSet
  obtain ⟨t, ht⟩ := @Filter.Eventually.exists ℝ _
    (ae (volume.restrict I)) poissonContinuityTimeAENeBot (hIae.and hsections)
  rcases ht with ⟨htmem, ht⟩
  let V : GKEK.Phase d → ℝ := fun x => W (t, x)
  have hVcont : ContinuousOn V D := by
    dsimp [V]
    apply hcont.comp (continuousOn_const.prodMk continuousOn_id)
    intro x hx
    exact ⟨htmem, hx⟩
  have haeV : ∀ᵐ x ∂volume.restrict D, V x = T x := by
    simpa [V] using ht
  exact ⟨V, hVcont, haeV⟩

private theorem poissonContinuityGradientBoundNear {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (q : GKEK.Pos d) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧
      ∀ y, ‖y - q‖ < δ → ‖gradient U y‖ ≤ L := by
  obtain ⟨C, t, ht, hLip⟩ := hUlip q
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨δ, C, hδ, C.coe_nonneg, ?_⟩
  intro y hy
  have hyball : dist y q < δ := by simpa [dist_eq_norm] using hy
  have hballmem : Metric.ball q δ ∈ 𝓝 y := Metric.isOpen_ball.mem_nhds hyball
  have hLipBall : LipschitzOnWith C U (Metric.ball q δ) := hLip.mono hball
  rw [TauCeti.norm_gradient_eq_norm_fderiv]
  simpa using norm_fderiv_le_of_lipschitzOn ℝ hballmem hLipBall

set_option maxHeartbeats 400000 in
-- The Rademacher measurability proof unfolds a substantial differentiability API.
private theorem poissonContinuityReflectedDriftMeasurable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ : ℝ) :
    Measurable (fun z : ℝ × GKEK.Phase d =>
      -(gradient U (-z.2.q) + γ • z.2.p)) := by
  have hq : Measurable (fun z : ℝ × GKEK.Phase d => -z.2.q) := by
    have hq' : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
      change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.fst z.2)
      exact (WithLp.continuous_fst 2 _ _).comp continuous_snd
    exact (continuous_neg.comp hq').measurable
  have hp : Measurable (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    have hp' : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
      change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.snd z.2)
      exact (WithLp.continuous_snd 2 _ _).comp continuous_snd
    exact hp'.measurable
  have hfriction : Measurable (fun z : ℝ × GKEK.Phase d => γ • z.2.p) := by
    fun_prop
  exact (((TauCeti.measurable_gradient U).comp hq).add hfriction).neg

private theorem poissonContinuityCylinderPhaseDistance {d : ℕ}
    (r : ℝ) (hr : 0 < r) (x : GKEK.Phase d)
    (z : ℝ × GKEK.Phase d)
    (hz : z ∈ GKEK.kineticCylinder (2 * r) (by positivity) (0, x)) :
    ‖z.2 - x‖ ≤ 8 * r ^ 3 + 4 * r ^ 2 * ‖x.p‖ + 2 * r := by
  simp only [GKEK.kineticCylinder, Set.mem_ofPred_eq] at hz
  rcases hz with ⟨htlo, hthi, hq, hp⟩
  have htabs : |z.1| ≤ (2 * r) ^ 2 := by
    rw [abs_of_nonpos hthi]
    nlinarith
  have hq0 : ‖z.2.q - x.q - z.1 • x.p‖ < (2 * r) ^ 3 := by
    simpa using hq
  have hqdiff : ‖z.2.q - x.q‖ ≤ 8 * r ^ 3 + 4 * r ^ 2 * ‖x.p‖ := by
    have hsplit : z.2.q - x.q =
        (z.2.q - x.q - z.1 • x.p) + z.1 • x.p := by abel
    rw [hsplit]
    calc
      ‖(z.2.q - x.q - z.1 • x.p) + z.1 • x.p‖ ≤
          ‖z.2.q - x.q - z.1 • x.p‖ + ‖z.1 • x.p‖ := norm_add_le _ _
      _ ≤ (2 * r) ^ 3 + |z.1| * ‖x.p‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add hq0.le le_rfl
      _ ≤ 8 * r ^ 3 + 4 * r ^ 2 * ‖x.p‖ := by
        have hp0 : 0 ≤ ‖x.p‖ := norm_nonneg _
        have hsq : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
        rw [hsq] at htabs
        nlinarith [htabs]
  have hpDiff : ‖z.2.p - x.p‖ ≤ 2 * r := hp.le
  have hphase : z.2 - x = GKEK.Phase.mk (z.2.q - x.q) (z.2.p - x.p) := by
    apply WithLp.ofLp_injective
    rw [WithLp.ofLp_sub]
    change (z.2.q - x.q, z.2.p - x.p) = _
    rfl
  have hadd : GKEK.Phase.mk (z.2.q - x.q) (z.2.p - x.p) =
      GKEK.Phase.mk (z.2.q - x.q) 0 + GKEK.Phase.mk 0 (z.2.p - x.p) := by
    simpa using poissonContinuityPhaseMkAdd (z.2.q - x.q) 0 0 (z.2.p - x.p)
  rw [hphase, hadd]
  calc
    ‖GKEK.Phase.mk (z.2.q - x.q) 0 +
        GKEK.Phase.mk 0 (z.2.p - x.p)‖ ≤
        ‖GKEK.Phase.mk (z.2.q - x.q) 0‖ +
          ‖GKEK.Phase.mk 0 (z.2.p - x.p)‖ := norm_add_le _ _
    _ = ‖z.2.q - x.q‖ + ‖z.2.p - x.p‖ := by simp [GKEK.Phase.mk]
    _ ≤ 8 * r ^ 3 + 4 * r ^ 2 * ‖x.p‖ + 2 * r := add_le_add hqdiff hpDiff

private theorem poissonContinuityLocalCylinderData {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (γ : ℝ) (hγ : 0 < γ)
    (Dref : Set (GKEK.Phase d)) (hDrefopen : IsOpen Dref)
    (x : GKEK.Phase d) (hx : x ∈ Dref) :
    ∃ δ r : ℝ, ∃ hr : 0 < r, ∃ L M : ℝ,
      0 < δ ∧ r ≤ 1 ∧ r ≤ δ / (2 * (10 + 4 * ‖x.p‖)) ∧ 0 ≤ L ∧
      M = L + γ * (‖x.p‖ + 2 * r) ∧ 0 ≤ M ∧
      Metric.closedBall x (δ / 2) ⊆ Dref ∧
      (∀ z ∈ GKEK.kineticCylinder (2 * r) (mul_pos (by norm_num) hr) (0, x),
        ‖z.2 - x‖ ≤ δ / 2 ∧ ‖gradient U (-z.2.q)‖ ≤ L) ∧
      ∀ z ∈ GKEK.kineticCylinder (2 * r) (mul_pos (by norm_num) hr) (0, x),
        ‖-(gradient U (-z.2.q) + γ • z.2.p)‖ ≤ M := by
  obtain ⟨δD, hδD, hballD⟩ :=
    Metric.mem_nhds_iff.mp (hDrefopen.mem_nhds hx)
  obtain ⟨δG, L, hδG, hL, hgrad⟩ := poissonContinuityGradientBoundNear U hUlip (-x.q)
  let δ := min δD δG
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδD' : δ ≤ δD := min_le_left _ _
  have hδG' : δ ≤ δG := min_le_right _ _
  let r := min 1 (δ / (2 * (10 + 4 * ‖x.p‖)))
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hrle : r ≤ 1 := min_le_left _ _
  have hrδ : r ≤ δ / (2 * (10 + 4 * ‖x.p‖)) := min_le_right _ _
  have hsmall : 8 * r ^ 3 + 4 * r ^ 2 * ‖x.p‖ + 2 * r ≤ δ / 2 := by
    have hc : 0 ≤ ‖x.p‖ := norm_nonneg _
    have hr2 : r ^ 2 ≤ r := by nlinarith [sq_nonneg (r - 1)]
    have hr3 : r ^ 3 ≤ r := by nlinarith [sq_nonneg (r - 1)]
    have hlinear : (10 + 4 * ‖x.p‖) * r ≤ δ / 2 := by
      have hden : 0 < 2 * (10 + 4 * ‖x.p‖) := by positivity
      have hmul := (le_div_iff₀ hden).mp hrδ
      nlinarith [hmul]
    nlinarith [mul_le_mul_of_nonneg_right hr2 hc,
      mul_le_mul_of_nonneg_right hr3 (by norm_num : (0 : ℝ) ≤ 8)]
  let M := L + γ * (‖x.p‖ + 2 * r)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hclosed : Metric.closedBall x (δ / 2) ⊆ Dref := by
    intro y hy
    have hydist : dist y x ≤ δ / 2 := by
      simpa [Metric.mem_closedBall] using hy
    have hyball : y ∈ Metric.ball x δD := by
      apply Metric.mem_ball.mpr
      have hhalf : δ / 2 < δD := by linarith
      exact lt_of_le_of_lt hydist (by simpa [δ] using hhalf)
    exact hballD hyball
  refine ⟨δ, r, hr, L, M, hδ, hrle, hrδ, hL, rfl, hM, hclosed, ?_, ?_⟩
  · intro z hz
    have hdist := poissonContinuityCylinderPhaseDistance r hr x z hz
    have hdist' : ‖z.2 - x‖ ≤ δ / 2 := le_trans hdist hsmall
    have hxball : z.2 ∈ Metric.closedBall x (δ / 2) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hdist'
    have hcoord : ‖z.2.q - x.q‖ ≤ ‖z.2 - x‖ := by
      simpa [GKEK.Phase.q] using (WithLp.norm_fst_le
        (p := (2 : ℝ≥0∞)) (α := GKEK.Pos d) (β := GKEK.Pos d) (z.2 - x))
    have hgradarg : ‖(-z.2.q) - (-x.q)‖ < δG := by
      rw [show (-z.2.q) - (-x.q) = -(z.2.q - x.q) by abel, norm_neg]
      have : ‖z.2.q - x.q‖ ≤ δ / 2 := le_trans hcoord hdist'
      have hhalf : δ / 2 < δG := by linarith
      linarith
    exact ⟨hdist', hgrad (-z.2.q) hgradarg⟩
  · intro z hz
    have hdist := poissonContinuityCylinderPhaseDistance r hr x z hz
    have hdist' : ‖z.2 - x‖ ≤ δ / 2 := le_trans hdist hsmall
    have hcoord : ‖z.2.q - x.q‖ ≤ ‖z.2 - x‖ := by
      simpa [GKEK.Phase.q] using (WithLp.norm_fst_le
        (p := (2 : ℝ≥0∞)) (α := GKEK.Pos d) (β := GKEK.Pos d) (z.2 - x))
    have hgradarg : ‖(-z.2.q) - (-x.q)‖ < δG := by
      rw [show (-z.2.q) - (-x.q) = -(z.2.q - x.q) by abel, norm_neg]
      have : ‖z.2.q - x.q‖ ≤ δ / 2 := le_trans hcoord hdist'
      have hhalf : δ / 2 < δG := by linarith
      linarith
    have hzgrad := hgrad (-z.2.q) hgradarg
    have hp : ‖z.2.p‖ ≤ ‖x.p‖ + 2 * r := by
      calc
        ‖z.2.p‖ = ‖(z.2.p - x.p) + x.p‖ := by congr 1; abel
        _ ≤ ‖z.2.p - x.p‖ + ‖x.p‖ := norm_add_le _ _
        _ ≤ 2 * r + ‖x.p‖ := by
          have hp' : ‖z.2.p - x.p‖ < 2 * r := by
            simpa [GKEK.kineticCylinder, Set.mem_ofPred_eq] using hz |>.2.2.2
          exact add_le_add (le_of_lt hp') le_rfl
        _ = ‖x.p‖ + 2 * r := by ring
    calc
      ‖-(gradient U (-z.2.q) + γ • z.2.p)‖ =
          ‖gradient U (-z.2.q) + γ • z.2.p‖ := norm_neg _
      _ ≤ ‖gradient U (-z.2.q)‖ + ‖γ • z.2.p‖ := norm_add_le _ _
      _ = ‖gradient U (-z.2.q)‖ + γ * ‖z.2.p‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hγ]
      _ ≤ L + γ * (‖x.p‖ + 2 * r) :=
        add_le_add hzgrad (mul_le_mul_of_nonneg_left hp (le_of_lt hγ))

private theorem poissonContinuityLocalEquationToWeakSolution {d : ℕ}
    (V : Set (ℝ × GKEK.Phase d)) (γ ε : ℝ)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (s f : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hEq : GKEK.KineticLocalWeakEquation V γ ε B s f G) :
    GKEK.IsWeakSolution V
      (fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d)) B s f := by
  rcases hEq with ⟨hGrad, _hBG, _hs, htest⟩
  refine ⟨⟨G, hGrad, ?_⟩, ⟨G, hGrad, ?_⟩⟩
  all_goals
    intro φ hφ hφsupp hφnonneg
    have hformula := htest φ hφ hφsupp
    have hdiffusion :
        (∫ z in V, inner ℝ (((γ * ε) • ContinuousLinearMap.id ℝ
          (GKEK.Pos d)) (G z)) (GKEK.gradP φ z) ∂volume) =
        (γ * ε) * ∫ z in V, inner ℝ (G z) (GKEK.gradP φ z) ∂volume := by
      calc
        _ = ∫ z in V, (γ * ε) * inner ℝ (G z) (GKEK.gradP φ z) ∂volume := by
          congr 1
          funext z
          simp [inner_smul_left]
        _ = _ := integral_const_mul _ _
    have hEq' :
        -∫ z in V, f z * GKEK.kineticTransport φ z ∂volume =
          -∫ z in V, inner ℝ (((γ * ε) • ContinuousLinearMap.id ℝ
            (GKEK.Pos d)) (G z)) (GKEK.gradP φ z) ∂volume +
            ∫ z in V, (inner ℝ (B z) (G z) + s z) * φ z ∂volume := by
      calc
        _ = -γ * ε * (∫ z in V, inner ℝ (G z) (GKEK.gradP φ z) ∂volume) +
              ∫ z in V, (inner ℝ (B z) (G z) + s z) * φ z ∂volume := hformula
        _ = -((γ * ε) * (∫ z in V, inner ℝ (G z)
              (GKEK.gradP φ z) ∂volume)) +
              ∫ z in V, (inner ℝ (B z) (G z) + s z) * φ z ∂volume := by ring
        _ = _ := by rw [hdiffusion]
    first | exact le_of_eq hEq' | exact le_of_eq hEq'.symm

private theorem poissonContinuityClippedCoefficientClass {d : ℕ}
    (lam M : ℝ) (hlam : 0 < lam)
    (Q : Set (ℝ × GKEK.Phase d))
    [DecidablePred (fun z : ℝ × GKEK.Phase d => z ∈ Q)]
    (hQ : MeasurableSet Q)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (hB : Measurable B)
    (hBbound : ∀ z ∈ Q, ‖B z‖ ≤ M) :
    GKEK.Internal.Regularity.CoefficientClass lam (max lam M)
      (fun _ => lam • ContinuousLinearMap.id ℝ (GKEK.Pos d))
      (fun z => if z ∈ Q then B z else 0) (fun _ => 1) := by
  classical
  refine ⟨hlam, le_max_left _ _, measurable_const,
    Measurable.ite hQ hB measurable_const, measurable_const, ?_, ?_⟩
  · filter_upwards [] with z
    refine ⟨?_, ?_, ?_⟩
    · intro ξ η
      simp [inner_smul_left, inner_smul_right]
    · intro ξ
      constructor
      · simp [inner_smul_left]
      · simpa [inner_smul_left] using
          mul_le_mul_of_nonneg_right (le_max_left lam M) (sq_nonneg ‖ξ‖)
    · by_cases hz : z ∈ Q
      · simpa [hz] using le_trans (hBbound z hz) (le_max_right lam M)
      · simpa [hz] using le_of_lt (lt_of_lt_of_le hlam (le_max_left lam M))
  · change MemLp (fun _ : ℝ × GKEK.Phase d => (1 : ℝ)) ⊤
      (volume.restrict (Set.univ : Set (ℝ × GKEK.Phase d)))
    simpa using (memLp_top_const (1 : ℝ) :
      MemLp (fun _ : ℝ × GKEK.Phase d => (1 : ℝ)) ⊤ volume)

private theorem poissonContinuityNormalizedCylinderRepresentative {d : ℕ}
    (hd : 0 < d) (lam Λ : ℝ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (hweak : GKEK.IsWeakSolution
      (GKEK.kineticOpenCylinder (d := d) 2 (by norm_num)
        (0, GKEK.Phase.mk 0 0)) A B S f)
    (hH : GKEK.IsKineticCylinderH (d := d) 2 (by norm_num)
      (0, GKEK.Phase.mk 0 0) f) :
    ∃ W : ℝ × GKEK.Phase d → ℝ,
      ContinuousOn W (GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)) ∧
      ∀ᵐ z ∂volume.restrict
        (GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)), W z = f z := by
  obtain ⟨α, C, hα, hαone, hC, hholder⟩ :=
    GKEK.Internal.Regularity.holderTheorem (d := d) hd lam Λ
  obtain ⟨W, hWcont, hWae, _hEstimates⟩ :=
    hholder A B S f hcoef hweak hH
  exact ⟨W, hWcont, hWae⟩

private theorem poissonContinuityOpenCylinder {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    IsOpen (GKEK.kineticOpenCylinder r hr z₀) := by
  have hq : Continuous fun z : ℝ × GKEK.Phase d => z.2.q := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.fst z.2)
    exact (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hp : Continuous fun z : ℝ × GKEK.Phase d => z.2.p := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.snd z.2)
    exact (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hposVec : Continuous fun z : ℝ × GKEK.Phase d =>
      z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p := by
    exact (hq.sub continuous_const).sub
      ((continuous_fst.sub continuous_const).smul continuous_const)
  have hpos : Continuous fun z : ℝ × GKEK.Phase d =>
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ :=
    continuous_norm.comp hposVec
  have hmom : Continuous fun z : ℝ × GKEK.Phase d => ‖z.2.p - z₀.2.p‖ :=
    continuous_norm.comp (hp.sub continuous_const)
  change IsOpen {z : ℝ × GKEK.Phase d | z₀.1 - r ^ 2 < z.1 ∧
    z.1 < z₀.1 ∧ ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3 ∧
    ‖z.2.p - z₀.2.p‖ < r}
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt hpos continuous_const).inter (isOpen_lt hmom continuous_const)))

private theorem poissonContinuityOpenCylinderSubset {d : ℕ}
    (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    GKEK.kineticOpenCylinder r hr z₀ ⊆ GKEK.kineticCylinder r hr z₀ := by
  intro z hz
  exact ⟨hz.1, hz.2.1.le, hz.2.2.1, hz.2.2.2⟩

private theorem poissonContinuityCylinderMeasurableSet {d : ℕ}
    (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    MeasurableSet (GKEK.kineticCylinder r hr z₀) := by
  simp only [GKEK.kineticCylinder, Set.ofPred_and]
  have hq : Continuous fun z : ℝ × GKEK.Phase d => z.2.q := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.fst z.2)
    exact (WithLp.continuous_fst 2 _ _).comp continuous_snd
  have hp : Continuous fun z : ℝ × GKEK.Phase d => z.2.p := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.snd z.2)
    exact (WithLp.continuous_snd 2 _ _).comp continuous_snd
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (continuous_norm.comp
        ((hq.sub continuous_const).sub
          ((continuous_fst.sub continuous_const).smul continuous_const))).measurable
        measurable_const).inter
        (measurableSet_lt
          (continuous_norm.comp (hp.sub continuous_const)).measurable
          measurable_const)))

private theorem poissonContinuityCylinderClosureCompact {d : ℕ}
    (r : ℝ) (hr : 0 < r) (x : GKEK.Phase d) (δ : ℝ)
    (D : Set (GKEK.Phase d))
    (hphase : ∀ z ∈ GKEK.kineticCylinder r hr (0, x), ‖z.2 - x‖ ≤ δ / 2)
    (hball : Metric.closedBall x (δ / 2) ⊆ D) :
    IsCompact (closure (GKEK.kineticCylinder r hr (0, x))) ∧
      closure (GKEK.kineticCylinder r hr (0, x)) ⊆
        (Set.univ : Set ℝ) ×ˢ D := by
  let J : Set ℝ := Set.Icc (-r ^ 2) 0
  let C : Set (GKEK.Phase d) := Metric.closedBall x (δ / 2)
  have hprod : IsCompact (J ×ˢ C) := by
    exact isCompact_Icc.prod (isCompact_closedBall x _)
  have hQ : GKEK.kineticCylinder r hr (0, x) ⊆ J ×ˢ C := by
    intro z hz
    simp only [GKEK.kineticCylinder, Set.mem_ofPred_eq] at hz
    rcases hz with ⟨ht, ht0, hq, hp⟩
    refine ⟨?_, ?_⟩
    · simpa [J] using (show 0 - r ^ 2 ≤ z.1 ∧ z.1 ≤ 0 from ⟨le_of_lt ht, ht0⟩)
    · apply Metric.mem_closedBall.mpr
      simpa [C, dist_eq_norm] using hphase z ⟨ht, ht0, hq, hp⟩
  have hprodClosed : IsClosed (J ×ˢ C) := hprod.isClosed
  have hclosure : closure (GKEK.kineticCylinder r hr (0, x)) ⊆ J ×ˢ C :=
    closure_minimal hQ hprodClosed
  refine ⟨hprod.of_isClosed_subset isClosed_closure hclosure, ?_⟩
  intro z hz
  have hz' := hclosure hz
  exact ⟨Set.mem_univ _, hball (by simpa [C] using hz'.2)⟩

private def poissonContinuityPullbackMap {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ : ℝ × GKEK.Phase d) :
    ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
  GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ρ hρ z)

private def poissonContinuityPullbackMapInv {d : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (z₀ : ℝ × GKEK.Phase d) :
    ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
  GKEK.kineticDilation ρ⁻¹ (by positivity)
    (GKEK.kolmogorovMul (GKEK.kolmogorovInv z₀) z)

private theorem poissonContinuityMulInvLeft {d : ℕ} (z₀ z : ℝ × GKEK.Phase d) :
    GKEK.kolmogorovMul (GKEK.kolmogorovInv z₀)
      (GKEK.kolmogorovMul z₀ z) = z := by
  ext
  · simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
  · apply WithLp.ofLp_injective 2
    simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv, GKEK.Phase.mk,
      GKEK.Phase.q, WithLp.ofLp_fst, GKEK.Phase.p, WithLp.ofLp_snd,
      neg_add_cancel_left, smul_neg]
    apply Prod.ext
    · change -WithLp.fst z₀.2 + z₀.1 • WithLp.snd z₀.2 +
        (WithLp.fst z₀.2 + WithLp.fst z.2 + z.1 • WithLp.snd z₀.2) +
        -((z₀.1 + z.1) • WithLp.snd z₀.2) = WithLp.fst z.2
      module
    · rfl

private theorem poissonContinuityMulInvRight {d : ℕ} (z₀ z : ℝ × GKEK.Phase d) :
    GKEK.kolmogorovMul z₀
      (GKEK.kolmogorovMul (GKEK.kolmogorovInv z₀) z) = z := by
  ext
  · simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
  · apply (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).injective
    simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv, GKEK.Phase.mk,
      GKEK.Phase.q, WithLp.ofLp_fst, GKEK.Phase.p, WithLp.ofLp_snd, smul_neg,
      add_neg_cancel_left, WithLp.linearEquiv_apply, AddEquiv.toEquiv_eq_coe,
      Equiv.toFun_as_coe, EquivLike.coe_coe, WithLp.addEquiv_apply]
    apply Prod.ext
    · change (WithLp.fst z₀.2 +
          (-WithLp.fst z₀.2 + z₀.1 • WithLp.snd z₀.2 + WithLp.fst z.2 +
            -(z.1 • WithLp.snd z₀.2)) +
          (-z₀.1 + z.1) • WithLp.snd z₀.2) = WithLp.fst z.2
      module
    · rfl

private theorem poissonContinuityKineticDilationInv {d : ℕ}
    (ρ : ℝ) (hρ : 0 < ρ) (z : ℝ × GKEK.Phase d) :
    GKEK.kineticDilation ρ hρ
        (GKEK.kineticDilation ρ⁻¹ (by positivity) z) = z ∧
      GKEK.kineticDilation ρ⁻¹ (by positivity)
        (GKEK.kineticDilation ρ hρ z) = z := by
  have h1 : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hρ)
  have h1' : ρ⁻¹ * ρ = 1 := inv_mul_cancel₀ (ne_of_gt hρ)
  have h2 : ρ ^ 2 * (ρ⁻¹) ^ 2 = 1 := by field_simp [ne_of_gt hρ]
  have h2' : (ρ⁻¹) ^ 2 * ρ ^ 2 = 1 := by simpa [mul_comm] using h2
  have h3 : ρ ^ 3 * (ρ⁻¹) ^ 3 = 1 := by field_simp [ne_of_gt hρ]
  have h3' : (ρ⁻¹) ^ 3 * ρ ^ 3 = 1 := by simpa [mul_comm] using h3
  constructor
  · apply Prod.ext
    · change ρ ^ 2 * ((ρ⁻¹) ^ 2 * z.1) = z.1
      calc
        ρ ^ 2 * ((ρ⁻¹) ^ 2 * z.1) = (ρ ^ 2 * (ρ⁻¹) ^ 2) * z.1 := by ring
        _ = z.1 := by rw [h2, one_mul]
    · apply WithLp.ofLp_injective 2
      change (ρ ^ 3 • ((ρ⁻¹) ^ 3 • WithLp.fst z.2),
        ρ • (ρ⁻¹ • WithLp.snd z.2)) = z.2.ofLp
      apply Prod.ext
      · change ρ ^ 3 • ((ρ⁻¹) ^ 3 • WithLp.fst z.2) = WithLp.fst z.2
        rw [smul_smul, h3, one_smul]
      · change ρ • (ρ⁻¹ • WithLp.snd z.2) = WithLp.snd z.2
        rw [smul_smul, h1, one_smul]
  · apply Prod.ext
    · change (ρ⁻¹) ^ 2 * (ρ ^ 2 * z.1) = z.1
      calc
        (ρ⁻¹) ^ 2 * (ρ ^ 2 * z.1) = ((ρ⁻¹) ^ 2 * ρ ^ 2) * z.1 := by ring
        _ = z.1 := by rw [h2', one_mul]
    · apply WithLp.ofLp_injective 2
      change ((ρ⁻¹) ^ 3 • (ρ ^ 3 • WithLp.fst z.2),
        ρ⁻¹ • (ρ • WithLp.snd z.2)) = z.2.ofLp
      apply Prod.ext
      · change (ρ⁻¹) ^ 3 • (ρ ^ 3 • WithLp.fst z.2) = WithLp.fst z.2
        rw [smul_smul, h3', one_smul]
      · change ρ⁻¹ • (ρ • WithLp.snd z.2) = WithLp.snd z.2
        rw [smul_smul, h1', one_smul]

private theorem poissonContinuityPullbackMapInvLeft {d : ℕ}
    (ρ : ℝ) (hρ : 0 < ρ) (z₀ z : ℝ × GKEK.Phase d) :
    poissonContinuityPullbackMapInv ρ hρ z₀
      (poissonContinuityPullbackMap ρ hρ z₀ z) = z := by
  dsimp [poissonContinuityPullbackMapInv, poissonContinuityPullbackMap]
  rw [poissonContinuityMulInvLeft]
  exact (poissonContinuityKineticDilationInv ρ hρ z).2

private theorem poissonContinuityPullbackMapInvRight {d : ℕ}
    (ρ : ℝ) (hρ : 0 < ρ) (z₀ z : ℝ × GKEK.Phase d) :
    poissonContinuityPullbackMap ρ hρ z₀
      (poissonContinuityPullbackMapInv ρ hρ z₀ z) = z := by
  dsimp [poissonContinuityPullbackMapInv, poissonContinuityPullbackMap]
  rw [(poissonContinuityKineticDilationInv ρ hρ
    (GKEK.kolmogorovMul (GKEK.kolmogorovInv z₀) z)).1]
  exact poissonContinuityMulInvRight z₀ z

private def poissonContinuityPullbackHomeomorph {d : ℕ}
    (ρ : ℝ) (hρ : 0 < ρ) (z₀ : ℝ × GKEK.Phase d) :
    Homeomorph (ℝ × GKEK.Phase d) (ℝ × GKEK.Phase d) where
  toFun := poissonContinuityPullbackMap ρ hρ z₀
  invFun := poissonContinuityPullbackMapInv ρ hρ z₀
  left_inv := poissonContinuityPullbackMapInvLeft ρ hρ z₀
  right_inv := poissonContinuityPullbackMapInvRight ρ hρ z₀
  continuous_toFun := by
    fun_prop [poissonContinuityPullbackMap, GKEK.kolmogorovMul,
      GKEK.kineticDilation, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  continuous_invFun := by
    fun_prop [poissonContinuityPullbackMapInv, GKEK.kolmogorovMul,
      GKEK.kolmogorovInv, GKEK.kineticDilation, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p]

private theorem poissonContinuityPullbackCylinderPreimageScale {d : ℕ}
    (σ R : ℝ) (hσ : 0 < σ) (hR : 0 < R)
    (z₀ : ℝ × GKEK.Phase d) :
    (fun z => GKEK.kolmogorovMul z₀ (GKEK.kineticDilation σ hσ z)) ⁻¹'
        GKEK.kineticCylinder (σ * R) (mul_pos hσ hR) z₀ =
      GKEK.kineticCylinder R hR (0, GKEK.Phase.mk 0 0) := by
  let Q₁ := GKEK.kineticCylinder (d := d) 1 (by norm_num)
    (0, GKEK.Phase.mk 0 0)
  have hDilation (z : ℝ × GKEK.Phase d) :
      GKEK.kineticDilation σ hσ (GKEK.kineticDilation R hR z) =
        GKEK.kineticDilation (σ * R) (mul_pos hσ hR) z := by
    ext
    · simp only [GKEK.kineticDilation]
      ring
    · apply WithLp.ofLp_injective 2
      simp only [GKEK.kineticDilation, GKEK.Phase.mk, GKEK.Phase.q,
        GKEK.Phase.p, WithLp.ofLp_toLp]
      apply Prod.ext
      · change σ ^ 3 • (R ^ 3 • WithLp.fst z.2) = (σ * R) ^ 3 • WithLp.fst z.2
        rw [smul_smul]
        congr 1
        ring
      · change σ • (R • WithLp.snd z.2) = (σ * R) • WithLp.snd z.2
        rw [smul_smul]
  have hQ₁ : GKEK.kineticCylinder R hR (0, GKEK.Phase.mk 0 0) =
      GKEK.kineticDilation R hR '' Q₁ := by
    have h := (GKEK.Internal.Regularity.cylinders (d := d) R hR
      (0, GKEK.Phase.mk 0 0)).2.2.1
    have hzero : GKEK.kolmogorovLeftTranslate (d := d)
        (0, GKEK.Phase.mk 0 0) = id := by
      funext z
      ext
      · simp [GKEK.kolmogorovLeftTranslate, GKEK.kolmogorovMul,
          GKEK.Phase.mk]
      · apply WithLp.ofLp_injective
        simp [GKEK.kolmogorovLeftTranslate, GKEK.kolmogorovMul,
          GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
        rfl
    have hzeroImage :
        GKEK.kolmogorovLeftTranslate (d := d) (0, GKEK.Phase.mk 0 0) ''
          (GKEK.kineticDilation R hR '' Q₁) =
        GKEK.kineticDilation R hR '' Q₁ := by
      rw [hzero]
      simp
    rw [hzeroImage] at h
    simpa [Q₁] using h
  have hDilationFun :
      (fun z : ℝ × GKEK.Phase d =>
        GKEK.kineticDilation (σ * R) (mul_pos hσ hR) z) =
        fun z : ℝ × GKEK.Phase d =>
          GKEK.kineticDilation σ hσ (GKEK.kineticDilation R hR z) := by
    funext z
    exact (hDilation z).symm
  have hDilationImage :
      GKEK.kineticDilation (σ * R) (mul_pos hσ hR) '' Q₁ =
        GKEK.kineticDilation σ hσ ''
          (GKEK.kineticDilation R hR '' Q₁) := by
    change (fun z : ℝ × GKEK.Phase d =>
      GKEK.kineticDilation (σ * R) (mul_pos hσ hR) z) '' Q₁ = _
    rw [hDilationFun, Set.image_image]
  have himage : GKEK.kineticCylinder (σ * R) (mul_pos hσ hR) z₀ =
      (fun z => GKEK.kolmogorovMul z₀ (GKEK.kineticDilation σ hσ z)) ''
        GKEK.kineticCylinder R hR (0, GKEK.Phase.mk 0 0) := by
    calc
      GKEK.kineticCylinder (σ * R) (mul_pos hσ hR) z₀ =
          GKEK.kolmogorovLeftTranslate z₀ ''
            (GKEK.kineticDilation (σ * R) (mul_pos hσ hR) '' Q₁) :=
        (GKEK.Internal.Regularity.cylinders (d := d) (σ * R) (mul_pos hσ hR) z₀).2.2.1
      _ = GKEK.kolmogorovLeftTranslate z₀ ''
          (GKEK.kineticDilation σ hσ ''
            (GKEK.kineticDilation R hR '' Q₁)) := by rw [hDilationImage]
      _ = (fun z => GKEK.kolmogorovMul z₀ (GKEK.kineticDilation σ hσ z)) ''
          (GKEK.kineticDilation R hR '' Q₁) := by
          simp [GKEK.kolmogorovLeftTranslate, GKEK.kolmogorovMul,
            Set.image_image]
      _ = _ := by rw [← hQ₁]
  rw [himage]
  exact Set.preimage_image_eq _
    (poissonContinuityPullbackHomeomorph σ hσ z₀).injective

private theorem poissonContinuityPullbackOpenCylinderPreimageScale {d : ℕ}
    (σ R : ℝ) (hσ : 0 < σ) (hR : 0 < R)
    (z₀ : ℝ × GKEK.Phase d) :
    (fun z => GKEK.kolmogorovMul z₀ (GKEK.kineticDilation σ hσ z)) ⁻¹'
        GKEK.kineticOpenCylinder (σ * R) (mul_pos hσ hR) z₀ =
      GKEK.kineticOpenCylinder R hR (0, GKEK.Phase.mk 0 0) := by
  have hclosed := poissonContinuityPullbackCylinderPreimageScale σ R hσ hR z₀
  have hopen (r : ℝ) (hr : 0 < r) (w : ℝ × GKEK.Phase d) :
      GKEK.kineticOpenCylinder r hr w =
        GKEK.kineticCylinder r hr w ∩ {y | y.1 < w.1} := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq,
      GKEK.kineticOpenCylinder, GKEK.kineticCylinder]
    constructor
    · rintro ⟨ht, htop, hq, hp⟩
      exact ⟨⟨ht, htop.le, hq, hp⟩, htop⟩
    · rintro ⟨⟨ht, htop, hq, hp⟩, htop'⟩
      exact ⟨ht, htop', hq, hp⟩
  have htime (z : ℝ × GKEK.Phase d) :
      (GKEK.kolmogorovMul z₀ (GKEK.kineticDilation σ hσ z)).1 < z₀.1 ↔
        z.1 < 0 := by
    simp only [GKEK.kolmogorovMul, GKEK.kineticDilation]
    have hsquare : 0 < σ ^ 2 := sq_pos_of_pos hσ
    constructor <;> intro hz <;> nlinarith
  rw [hopen (σ * R) (mul_pos hσ hR) z₀, Set.preimage_inter, hclosed,
    hopen R hR (0, GKEK.Phase.mk 0 0)]
  ext z
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
    GKEK.kineticCylinder]
  rw [htime z]

private theorem poissonContinuityPullbackRestrictMap {d : ℕ}
    (ρ : ℝ) (hρ : 0 < ρ) (z₀ : ℝ × GKEK.Phase d)
    (E : Set (ℝ × GKEK.Phase d)) (hE : MeasurableSet E) :
    Measure.map (poissonContinuityPullbackMap ρ hρ z₀)
        (volume.restrict ((poissonContinuityPullbackMap ρ hρ z₀) ⁻¹' E)) =
      ENNReal.ofReal (ρ⁻¹ ^ (4 * d + 2)) • volume.restrict E := by
  let Φ := poissonContinuityPullbackMap ρ hρ z₀
  have hΦ : Measurable Φ := by
    fun_prop [poissonContinuityPullbackMap, GKEK.kolmogorovMul,
      GKEK.kineticDilation, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  apply Measure.ext
  intro F hF
  have hsets : Φ ⁻¹' F ∩ Φ ⁻¹' E = Φ ⁻¹' (E ∩ F) := by
    ext z
    simp [and_comm]
  calc
    Measure.map Φ (volume.restrict (Φ ⁻¹' E)) F = volume (Φ ⁻¹' F ∩ Φ ⁻¹' E) := by
      rw [Measure.map_apply hΦ hF, Measure.restrict_apply (hΦ hF)]
    _ = ENNReal.ofReal (ρ⁻¹ ^ (4 * d + 2)) * volume (E ∩ F) := by
      rw [hsets]
      change volume ((fun z => GKEK.kolmogorovMul z₀
        (GKEK.kineticDilation ρ hρ z)) ⁻¹' (E ∩ F)) = _
      exact GKEK.Internal.Regularity.pullbackPreimageVolume ρ hρ z₀
        (E ∩ F) (hE.inter hF)
    _ = (ENNReal.ofReal (ρ⁻¹ ^ (4 * d + 2)) • volume.restrict E) F := by
      rw [smul_apply, Measure.restrict_apply hF, smul_eq_mul]
      rw [Set.inter_comm E F]

private theorem poissonContinuityPullbackMemLpTwo {d : ℕ} {β : Type*}
    [NormedAddCommGroup β] [NormedSpace ℝ β] [MeasurableSpace β] [BorelSpace β]
    (ρ : ℝ) (hρ : 0 < ρ) (z₀ : ℝ × GKEK.Phase d)
    (E : Set (ℝ × GKEK.Phase d)) (hE : MeasurableSet E)
    (F : ℝ × GKEK.Phase d → β)
    (hF : MemLp F 2 (volume.restrict E)) :
    MemLp (fun z => F (poissonContinuityPullbackMap ρ hρ z₀ z)) 2
      (volume.restrict ((poissonContinuityPullbackMap ρ hρ z₀) ⁻¹' E)) := by
  let Φ := poissonContinuityPullbackMap ρ hρ z₀
  have hΦ : Measurable Φ := by
    fun_prop [poissonContinuityPullbackMap, GKEK.kolmogorovMul,
      GKEK.kineticDilation, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hmap := poissonContinuityPullbackRestrictMap ρ hρ z₀ E hE
  have hFmap : AEStronglyMeasurable F
      (Measure.map Φ (volume.restrict (Φ ⁻¹' E))) := by
    rw [hmap]
    exact hF.aestronglyMeasurable.mono_ac Measure.smul_absolutelyContinuous
  have hnorm := eLpNorm_map_measure (p := (2 : ℝ≥0∞)) hFmap hΦ.aemeasurable
  have hnorm' : eLpNorm (F ∘ Φ) 2 (volume.restrict (Φ ⁻¹' E)) =
      (ENNReal.ofReal (ρ⁻¹ ^ (4 * d + 2))) ^
        (1 / (2 : ℝ≥0∞)).toReal * eLpNorm F 2 (volume.restrict E) := by
    calc
      eLpNorm (F ∘ Φ) 2 (volume.restrict (Φ ⁻¹' E)) =
          eLpNorm F 2 (Measure.map Φ (volume.restrict (Φ ⁻¹' E))) := hnorm.symm
      _ = _ := by
        rw [hmap, eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num)]
        simp only [smul_eq_mul]
  have hfac : (ENNReal.ofReal (ρ⁻¹ ^ (4 * d + 2))) ^
      (1 / (2 : ℝ≥0∞)).toReal < ⊤ := by
    apply ENNReal.rpow_lt_top_of_nonneg
    · positivity
    · exact ENNReal.ofReal_ne_top
  have hmem : MemLp (F ∘ Φ) 2 (volume.restrict (Φ ⁻¹' E)) := by
    rw [memLp_iff, hnorm']
    exact ENNReal.mul_lt_top hfac hF.eLpNorm_lt_top
  simpa [Function.comp_def, Φ] using hmem

private theorem poissonContinuityPullbackScaledMemLpPos {d : ℕ}
    (ρ : ℝ) (hρ : 0 < ρ) (z₀ : ℝ × GKEK.Phase d)
    (E : Set (ℝ × GKEK.Phase d)) (hE : MeasurableSet E)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : MemLp G 2 (volume.restrict E)) :
    MemLp (fun z => ρ • G (poissonContinuityPullbackMap ρ hρ z₀ z)) 2
      (volume.restrict ((poissonContinuityPullbackMap ρ hρ z₀) ⁻¹' E)) := by
  apply MemLp.of_eval_piLp
  intro i
  let L : GKEK.Pos d →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hcoord : MemLp (fun y => G y i) 2 (volume.restrict E) := by
    have h := hG.continuousLinearMap_comp L
    simpa [L, EuclideanSpace.proj, PiLp.proj_apply] using h
  have hpull := poissonContinuityPullbackMemLpTwo ρ hρ z₀ E hE
    (fun y => G y i) hcoord
  have hscaled := hpull.const_mul ρ
  simpa only [WithLp.ofLp_smul, PiLp.proj_apply, Pi.smul_apply,
    smul_eq_mul] using hscaled

private theorem poissonContinuityWeakGradientNeg {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (f : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn U f G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn U (fun z => -f z)
      (fun z => -G z) := by
  rcases hG with ⟨hU, hGmeas, hfLoc, hGLoc, hIBP⟩
  refine ⟨hU, hGmeas.neg, ?_, ?_, ?_⟩
  · intro K hK hKU
    exact (hfLoc K hK hKU).neg
  · intro K hK hKU
    exact (hGLoc K hK hKU).neg
  intro φ hφ hφU i
  calc
    ∫ z in U, (-f z) * GKEK.spacetimeMomentumPartial φ i z ∂volume =
        -(∫ z in U, f z * GKEK.spacetimeMomentumPartial φ i z ∂volume) := by
          simp only [neg_mul, integral_neg]
    _ = -(-∫ z in U, G z i * φ z ∂volume) := by rw [hIBP φ hφ hφU i]
    _ = -∫ z in U, (-G z) i * φ z ∂volume := by
      have hfun : (fun z => (-G z) i * φ z) = fun z => -((G z) i * φ z) := by
        funext z
        simp
      rw [hfun, integral_neg]

private theorem poissonContinuitySupersolutionIffNegSubsolution {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d))
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S f : ℝ × GKEK.Phase d → ℝ) :
    GKEK.IsWeakSupersolution U A B S f ↔
      GKEK.IsWeakSubsolution U A B (fun z => -S z) (fun z => -f z) := by
  constructor
  · rintro ⟨G, hG, hineq⟩
    refine ⟨-G, poissonContinuityWeakGradientNeg U f G hG, ?_⟩
    intro φ hφ hφU hφnonneg
    have h := hineq φ hφ hφU hφnonneg
    have hneg := neg_le_neg h
    have hnorm :
        (∫ z in U, (inner ℝ (B z) (G z) + S z) * φ z ∂volume) +
          ∫ z in U, f z * GKEK.kineticTransport φ z ∂volume ≤
        ∫ z in U, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume := by
      simpa [integral_neg, neg_mul, inner_neg_left, inner_neg_right] using hneg
    change -∫ z in U, (-f z) * GKEK.kineticTransport φ z ∂volume ≤
      -∫ z in U, inner ℝ (A z ((-G) z)) (GKEK.gradP φ z) ∂volume +
        ∫ z in U, (inner ℝ (B z) ((-G) z) + -S z) * φ z ∂volume
    have htransport : -∫ z in U, (-f z) * GKEK.kineticTransport φ z ∂volume =
        ∫ z in U, f z * GKEK.kineticTransport φ z ∂volume := by
      simp [neg_mul, integral_neg]
    have hdiffusion :
        ∫ z in U, inner ℝ (A z ((-G) z)) (GKEK.gradP φ z) ∂volume =
          -(∫ z in U, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume) := by
      have hfun : (fun z => inner ℝ (A z ((-G) z)) (GKEK.gradP φ z)) =
          fun z => -inner ℝ (A z (G z)) (GKEK.gradP φ z) := by
        funext z
        simp
      rw [hfun, integral_neg]
    rw [htransport, hdiffusion]
    have hsource :
        (fun z => (inner ℝ (B z) ((-G) z) + -S z) * φ z) =
          fun z => -((inner ℝ (B z) (G z) + S z) * φ z) := by
      funext z
      change (inner ℝ (B z) (-G z) + -S z) * φ z = _
      rw [inner_neg_right]
      ring
    rw [hsource, integral_neg]
    simp only [neg_neg]
    linarith
  · rintro ⟨G, hG, hineq⟩
    have hG' : GKEK.HasWeakMomentumGradientSpacetimeOn U f (fun z => -G z) := by
      simpa using poissonContinuityWeakGradientNeg U (fun z => -f z) G hG
    refine ⟨fun z => -G z, hG', ?_⟩
    intro φ hφ hφU hφnonneg
    have h := hineq φ hφ hφU hφnonneg
    have hneg := neg_le_neg h
    have hnorm :
        ∫ z in U, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume +
          ∫ z in U, f z * GKEK.kineticTransport φ z ∂volume ≤
        ∫ z in U, (inner ℝ (B z) (G z) + -S z) * φ z ∂volume := by
      simpa [integral_neg, neg_mul, inner_neg_left, inner_neg_right] using hneg
    change -∫ z in U, f z * GKEK.kineticTransport φ z ∂volume ≥
      -∫ z in U, inner ℝ (A z ((-G) z)) (GKEK.gradP φ z) ∂volume +
        ∫ z in U, (inner ℝ (B z) ((-G) z) + S z) * φ z ∂volume
    have hdiffusion :
        ∫ z in U, inner ℝ (A z ((-G) z)) (GKEK.gradP φ z) ∂volume =
          -(∫ z in U, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume) := by
      have hfun : (fun z => inner ℝ (A z ((-G) z)) (GKEK.gradP φ z)) =
          fun z => -inner ℝ (A z (G z)) (GKEK.gradP φ z) := by
        funext z
        simp
      rw [hfun, integral_neg]
    have hsource :
        (fun z => (inner ℝ (B z) ((-G) z) + S z) * φ z) =
          fun z => -((inner ℝ (B z) (G z) + -S z) * φ z) := by
      funext z
      change (inner ℝ (B z) (-G z) + S z) * φ z = _
      rw [inner_neg_right]
      ring
    rw [hdiffusion, hsource, integral_neg]
    simp only [neg_neg]
    linarith

private theorem poissonContinuityCoefficientNegSource {d : ℕ}
    (lam Λ : ℝ) (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S) :
    GKEK.Internal.Regularity.CoefficientClass lam Λ A B (fun z => -S z) := by
  rcases hcoef with ⟨hlam, hlamΛ, hA, hB, hS, hbounds, hSBound⟩
  refine ⟨hlam, hlamΛ, hA, hB, hS.neg, hbounds, ?_⟩
  change MemLp (fun z => -S z) ⊤ (volume.restrict Set.univ)
  convert hSBound.neg using 1

private theorem poissonContinuityLocalEquationCongrDrift {d : ℕ}
    (V : Set (ℝ × GKEK.Phase d)) (γ ε : ℝ)
    (B B' : ℝ × GKEK.Phase d → GKEK.Pos d)
    (s f : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hVopen : IsOpen V) (hB : ∀ z ∈ V, B' z = B z)
    (hEq : GKEK.KineticLocalWeakEquation V γ ε B s f G) :
    GKEK.KineticLocalWeakEquation V γ ε B' s f G := by
  rcases hEq with ⟨hGrad, hBG, hs, htest⟩
  refine ⟨hGrad, ?_, hs, ?_⟩
  · apply LocallyIntegrableOn.congr ?_ hBG
    filter_upwards [ae_restrict_mem hVopen.measurableSet] with z hz
    rw [hB z hz]
  · intro φ hφ hφV
    have hpair :
        (fun z => (inner ℝ (B' z) (G z) + s z) * φ z) =ᵐ[volume.restrict V]
          fun z => (inner ℝ (B z) (G z) + s z) * φ z := by
      filter_upwards [ae_restrict_mem hVopen.measurableSet] with z hz
      rw [hB z hz]
    rw [integral_congr_ae hpair]
    exact htest φ hφ hφV

private theorem poissonContinuityCylinderH {d : ℕ}
    (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d)
    (D : Set (ℝ × GKEK.Phase d)) (hDopen : IsOpen D)
    (hVopen : IsOpen (GKEK.kineticOpenCylinder r hr z₀))
    (hVsubset : GKEK.kineticOpenCylinder r hr z₀ ⊆ D)
    (hQclosureCompact : IsCompact (closure (GKEK.kineticCylinder r hr z₀)))
    (hQclosureSubset : closure (GKEK.kineticCylinder r hr z₀) ⊆ D)
    (f : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn D f G) :
    GKEK.IsKineticCylinderH r hr z₀ f := by
  have hQsubclosure : GKEK.kineticCylinder r hr z₀ ⊆
      closure (GKEK.kineticCylinder r hr z₀) := subset_closure
  have hfbar : MemLp f 2 (volume.restrict (closure (GKEK.kineticCylinder r hr z₀))) :=
    hweak.2.2.1 _ hQclosureCompact hQclosureSubset
  have hGbar : MemLp G 2 (volume.restrict (closure (GKEK.kineticCylinder r hr z₀))) :=
    hweak.2.2.2.1 _ hQclosureCompact hQclosureSubset
  refine ⟨G, ?_, ?_, ?_⟩
  · exact hfbar.mono_measure (Measure.restrict_mono hQsubclosure le_rfl)
  · exact hGbar.mono_measure (Measure.restrict_mono hQsubclosure le_rfl)
  · exact poissonContinuityRestrictWeakGradient
      hDopen hVopen hVsubset hweak

private theorem poissonContinuityReflectedWeakClass {d : ℕ}
    (hd : 0 < d) (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (D : Set (GKEK.Phase d)) (hDopen : IsOpen D)
    (T : GKEK.Phase d → ℝ)
    (hT : GKEK.IsLocalPoissonSolution D U γ ε T) :
    ∃ G₀ : GKEK.Phase d → GKEK.Pos d,
      GKEK.HasWeakMomentumGradientOn D T G₀ ∧
      (let R : GKEK.Phase d → GKEK.Phase d :=
          GKEK.Internal.Wells.poisson_flatness_position_reflection
       let Dref : Set (GKEK.Phase d) := R ⁻¹' D
       let Tref : GKEK.Phase d → ℝ := fun x => T (R x)
       let G : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => G₀ (R z.2)
       let B : ℝ × GKEK.Phase d → GKEK.Pos d :=
         fun z => -(gradient U (R z.2).q + γ • z.2.p)
       IsOpen Dref ∧
         GKEK.KineticLocalWeakEquation
           ((Set.univ : Set ℝ) ×ˢ Dref) γ ε B (fun _ => 1)
             (fun z => Tref z.2) G) := by
  obtain ⟨G₀, hG₀, _hSpatial, hReflected⟩ :=
    GKEK.Internal.Wells.poisson_flatness_stationary_weak_class
      hd U hUlip γ ε hγ hε D hDopen T hT
  exact ⟨G₀, hG₀, hReflected⟩

private structure PoissonContinuityLocalRep {d : ℕ}
    (D : Set (GKEK.Phase d)) (T : GKEK.Phase d → ℝ)
    (x : GKEK.Phase d) where
  carrier : Set (GKEK.Phase d)
  isOpen_carrier : IsOpen carrier
  mem_carrier : x ∈ carrier
  subset_domain : carrier ⊆ D
  rep : GKEK.Phase d → ℝ
  continuous_rep : ContinuousOn rep carrier
  ae_rep : ∀ᵐ y ∂volume.restrict carrier, rep y = T y

private theorem poissonContinuityLocalRepOfReflectedEquation {d : ℕ}
    (hd : 0 < d) (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (Dref : Set (GKEK.Phase d)) (hDrefopen : IsOpen Dref)
    (Tref : GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hEq : GKEK.KineticLocalWeakEquation
      ((Set.univ : Set ℝ) ×ˢ Dref) γ ε
      (fun z => -(gradient U (-z.2.q) + γ • z.2.p)) (fun _ => 1)
      (fun z => Tref z.2) G)
    (x : GKEK.Phase d) (hx : x ∈ Dref) :
    Nonempty (PoissonContinuityLocalRep Dref Tref x) := by
  classical
  obtain ⟨δ, r, hr, L, M, hδ, hrle, hradius, hL, _hMformula, hM, hball,
      hphase, hforce⟩ :=
    poissonContinuityLocalCylinderData U hUlip γ hγ Dref hDrefopen x hx
  let ρ : ℝ := 2 * r
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρle : ρ ≤ 2 := by dsimp [ρ]; nlinarith
  have hρδ : ρ ≤ δ / 10 := by
    have hden : 0 < 2 * (10 + 4 * ‖x.p‖) := by positivity
    have hmul := (le_div_iff₀ hden).mp hradius
    have hdenLower : 20 ≤ 2 * (10 + 4 * ‖x.p‖) := by nlinarith [norm_nonneg x.p]
    have h20 : 20 * r ≤ δ := by
      have hscaled := mul_le_mul_of_nonneg_left hdenLower (le_of_lt hr)
      nlinarith
    dsimp [ρ]
    nlinarith
  have hlam : 0 < γ * ε := mul_pos hγ hε
  let z₀ : ℝ × GKEK.Phase d := (0, x)
  let Q : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder ρ hρ z₀
  let V : Set (ℝ × GKEK.Phase d) := GKEK.kineticOpenCylinder ρ hρ z₀
  let Dt : Set (ℝ × GKEK.Phase d) := (Set.univ : Set ℝ) ×ˢ Dref
  let f : ℝ × GKEK.Phase d → ℝ := fun z => Tref z.2
  let B : ℝ × GKEK.Phase d → GKEK.Pos d :=
    fun z => -(gradient U (-z.2.q) + γ • z.2.p)
  have hphaseQ : ∀ z ∈ Q, ‖z.2 - x‖ ≤ δ / 2 := by
    intro z hz
    simpa [Q, ρ, z₀] using (hphase z hz).1
  have hclosureData := poissonContinuityCylinderClosureCompact
    ρ hρ x δ Dref hphaseQ hball
  have hVopen : IsOpen V := poissonContinuityOpenCylinder ρ hρ z₀
  have hVQ : V ⊆ Q := poissonContinuityOpenCylinderSubset ρ hρ z₀
  have hDtopen : IsOpen Dt := isOpen_univ.prod hDrefopen
  have hVsubset : V ⊆ Dt := by
    intro z hz
    exact hclosureData.2 (subset_closure (hVQ hz))
  have hEqV := poissonContinuityRestrictLocalEquation hDtopen hVopen hVsubset hEq
  have hBmeas : Measurable B := by
    simpa [B] using poissonContinuityReflectedDriftMeasurable U γ
  have hBbound : ∀ z ∈ Q, ‖B z‖ ≤ M := by
    intro z hz
    simpa [B, Q, ρ, z₀] using hforce z hz
  let Bclip : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => if z ∈ Q then B z else 0
  have hBclipMeas : Measurable Bclip :=
    Measurable.ite (poissonContinuityCylinderMeasurableSet ρ hρ z₀)
      hBmeas measurable_const
  have hcoef0 := poissonContinuityClippedCoefficientClass
    (γ * ε) M hlam Q (poissonContinuityCylinderMeasurableSet ρ hρ z₀)
      B hBmeas hBbound
  let lam : ℝ := γ * ε
  let Λ : ℝ := max lam M
  let A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d :=
    fun _ => lam • ContinuousLinearMap.id ℝ (GKEK.Pos d)
  let S : ℝ × GKEK.Phase d → ℝ := fun _ => 1
  have hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A Bclip S := by
    simpa [lam, Λ, A, S, Bclip] using hcoef0
  have hBclipEq : ∀ z ∈ V, Bclip z = B z := by
    intro z hz
    have hzQ : z ∈ Q := hVQ hz
    simp [Bclip, hzQ]
  have hEqVclip := poissonContinuityLocalEquationCongrDrift
    V γ ε B Bclip (fun _ => 1) f G hVopen hBclipEq hEqV
  have hweak0 := poissonContinuityLocalEquationToWeakSolution
    V γ ε Bclip (fun _ => 1) f G hEqVclip
  have hweak : GKEK.IsWeakSolution V A Bclip S f := by
    simpa [lam, A, S] using hweak0
  have hH := poissonContinuityCylinderH ρ hρ z₀ Dt hDtopen hVopen hVsubset
    hclosureData.1 hclosureData.2 f G hEq.1
  let σ : ℝ := r
  have hσ : 0 < σ := by dsimp [σ]; exact hr
  let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    GKEK.kolmogorovMul z₀ (GKEK.kineticDilation σ hσ z)
  let U₂ : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder 2 (by norm_num) (0, GKEK.Phase.mk 0 0)
  let Q₂ : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 2 (by norm_num) (0, GKEK.Phase.mk 0 0)
  have hscale : σ * 2 = ρ := by dsimp [σ, ρ]; ring
  have hpreQ : Φ ⁻¹' Q = Q₂ := by
    simpa [Q, Q₂, Φ, poissonContinuityPullbackMap, hscale] using
      poissonContinuityPullbackCylinderPreimageScale σ 2 hσ (by norm_num) z₀
  have hpreV : Φ ⁻¹' V = U₂ := by
    simpa [V, U₂, Φ, poissonContinuityPullbackMap, hscale] using
      poissonContinuityPullbackOpenCylinderPreimageScale σ 2 hσ (by norm_num) z₀
  let Aσ : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d :=
    fun z => A (Φ z)
  let Bσ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => σ • Bclip (Φ z)
  let Sσ : ℝ × GKEK.Phase d → ℝ := fun z => σ ^ 2 * S (Φ z)
  let fσ : ℝ × GKEK.Phase d → ℝ := fun z => f (Φ z)
  have hcoefσ : GKEK.Internal.Regularity.CoefficientClass
      lam (max Λ (σ * Λ)) Aσ Bσ Sσ := by
    simpa [Φ, Aσ, Bσ, Sσ, poissonContinuityPullbackMap] using
      GKEK.Internal.Regularity.pullbackCoefficientClass lam Λ σ hσ z₀
        A Bclip S hcoef
  rcases hweak.1 with ⟨Gsub, hsub⟩
  have hsubPull := GKEK.Internal.Regularity.pullbackWeakSubsolutionOn
    σ hσ z₀ V lam Λ A Bclip S f hcoef Gsub hsub
  have hsubσpre : GKEK.IsWeakSubsolution (Φ ⁻¹' V) Aσ Bσ Sσ fσ := by
    refine ⟨fun z => σ • Gsub (Φ z), ?_⟩
    simpa [Φ, Aσ, Bσ, Sσ, fσ, poissonContinuityPullbackMap] using hsubPull
  have hsubσ : GKEK.IsWeakSubsolution U₂ Aσ Bσ Sσ fσ := by
    simpa only [hpreV] using hsubσpre
  have hsuperNeg :=
    (poissonContinuitySupersolutionIffNegSubsolution V A Bclip S f).mp hweak.2
  rcases hsuperNeg with ⟨Gneg, hsubNeg⟩
  have hcoefNeg := poissonContinuityCoefficientNegSource lam Λ A Bclip S hcoef
  have hsubNegPull := GKEK.Internal.Regularity.pullbackWeakSubsolutionOn
    σ hσ z₀ V lam Λ A Bclip (fun z => -S z) (fun z => -f z)
      hcoefNeg Gneg hsubNeg
  have hsubNegσpre : GKEK.IsWeakSubsolution (Φ ⁻¹' V) Aσ Bσ
      (fun z => -Sσ z) (fun z => -fσ z) := by
    refine ⟨fun z => σ • Gneg (Φ z), ?_⟩
    simpa [Φ, Aσ, Bσ, Sσ, fσ, poissonContinuityPullbackMap,
      mul_neg, neg_mul] using hsubNegPull
  have hsubNegσ : GKEK.IsWeakSubsolution U₂ Aσ Bσ
      (fun z => -Sσ z) (fun z => -fσ z) := by
    simpa only [hpreV] using hsubNegσpre
  have hsuperσ : GKEK.IsWeakSupersolution U₂ Aσ Bσ Sσ fσ :=
    (poissonContinuitySupersolutionIffNegSubsolution U₂ Aσ Bσ Sσ fσ).mpr hsubNegσ
  have hweakσ : GKEK.IsWeakSolution U₂ Aσ Bσ Sσ fσ := ⟨hsubσ, hsuperσ⟩
  rcases hH with ⟨GH, hfH, hGH, hgradH⟩
  have hQmeas : MeasurableSet Q := poissonContinuityCylinderMeasurableSet ρ hρ z₀
  have hfσ := poissonContinuityPullbackMemLpTwo σ hσ z₀ Q hQmeas f hfH
  have hGHσ := poissonContinuityPullbackScaledMemLpPos σ hσ z₀ Q hQmeas GH hGH
  have hgradσ := GKEK.Internal.Regularity.pullbackWeakMomentumGradientOn
    σ hσ z₀ V f GH hgradH
  have hHσ : GKEK.IsKineticCylinderH (d := d) 2 (by norm_num)
      (0, GKEK.Phase.mk 0 0) fσ := by
    refine ⟨fun z => σ • GH (Φ z), ?_, ?_, ?_⟩
    · have hfσpre : MemLp fσ 2 (volume.restrict (Φ ⁻¹' Q)) := by
        change MemLp
          (fun z => f (poissonContinuityPullbackMap σ hσ z₀ z)) 2
          (volume.restrict ((poissonContinuityPullbackMap σ hσ z₀) ⁻¹' Q))
        exact hfσ
      simpa only [hpreQ] using hfσpre
    · have hGHσpre : MemLp (fun z => σ • GH (Φ z)) 2
          (volume.restrict (Φ ⁻¹' Q)) := by
        change MemLp
          (fun z => σ • GH (poissonContinuityPullbackMap σ hσ z₀ z)) 2
          (volume.restrict ((poissonContinuityPullbackMap σ hσ z₀) ⁻¹' Q))
        exact hGHσ
      simpa only [hpreQ] using hGHσpre
    · have hgradσpre : GKEK.HasWeakMomentumGradientSpacetimeOn
          (Φ ⁻¹' V) fσ (fun z => σ • GH (Φ z)) := by
        simpa [fσ, Φ, poissonContinuityPullbackMap] using hgradσ
      simpa only [hpreV] using hgradσpre
  obtain ⟨W, hWcont, hWae⟩ := poissonContinuityNormalizedCylinderRepresentative
    hd lam (max Λ (σ * Λ)) Aσ Bσ Sσ fσ hcoefσ hweakσ hHσ
  let Q₁ : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0)
  let Qsmall : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder σ hσ z₀
  have hpreSmall : Φ ⁻¹' Qsmall = Q₁ := by
    simpa [Qsmall, Q₁, Φ, poissonContinuityPullbackMap] using
      GKEK.Internal.Regularity.pullbackCylinderPreimage σ hσ z₀
  let hmph := poissonContinuityPullbackHomeomorph σ hσ z₀
  let Wphys : ℝ × GKEK.Phase d → ℝ := fun y => W (hmph.symm y)
  have hWphysCont : ContinuousOn Wphys Qsmall := by
    apply hWcont.comp (hmph.symm.continuous.continuousOn)
    intro y hy
    change hmph.symm y ∈ Q₁
    rw [← hpreSmall]
    change hmph (hmph.symm y) ∈ Qsmall
    have hpoint : hmph (hmph.symm y) = y := hmph.apply_symm_apply y
    simpa [hpoint] using hy
  let μ₁ : Measure (ℝ × GKEK.Phase d) := volume.restrict Q₁
  have hWpush : ∀ᵐ y ∂μ₁.map Φ, W (hmph.symm y) = f y := by
    apply hmph.measurableEmbedding.ae_map_iff.mpr
    filter_upwards [hWae] with z hz
    have hleft : hmph.symm (Φ z) = z := hmph.symm_apply_apply z
    have hright : hmph z = Φ z := by rfl
    simpa [fσ, Φ, poissonContinuityPullbackMap, hleft, hright] using hz
  have hmap : Measure.map Φ volume =
      ENNReal.ofReal (σ⁻¹ ^ (4 * d + 2)) • volume := by
    change Measure.map (fun z => GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation σ hσ z)) volume = _
    exact GKEK.Internal.Regularity.pullbackMapVolume σ hσ z₀
  have hmapRestrict : μ₁.map Φ = (volume.map Φ).restrict Qsmall := by
    change (volume.restrict Q₁).map Φ = _
    rw [show Q₁ = Φ ⁻¹' Qsmall from hpreSmall.symm]
    exact hmph.measurableEmbedding.restrict_map volume Qsmall |>.symm
  have hmapEq : μ₁.map Φ =
      ENNReal.ofReal (σ⁻¹ ^ (4 * d + 2)) • volume.restrict Qsmall := by
    calc
      μ₁.map Φ = (volume.map Φ).restrict Qsmall := hmapRestrict
      _ = (ENNReal.ofReal (σ⁻¹ ^ (4 * d + 2)) • volume).restrict Qsmall := by rw [hmap]
      _ = _ := by simp
  have hc : ENNReal.ofReal (σ⁻¹ ^ (4 * d + 2)) ≠ 0 := by positivity
  have hWphysAE : ∀ᵐ y ∂volume.restrict Qsmall, Wphys y = f y := by
    rw [hmapEq] at hWpush
    exact (MeasureTheory.Measure.ae_ennreal_smul_measure_iff hc).1 hWpush
  have hσle1 : σ ≤ 1 := by dsimp [σ]; exact hrle
  have hσδ : σ ≤ δ / 10 := by dsimp [σ, ρ] at *; linarith
  let a : ℝ := min (σ ^ 2 / 2) (σ ^ 3 / (4 * (1 + ‖x.p‖)))
  let s : ℝ := min (σ / 2) (σ ^ 3 / 4)
  have ha : 0 < a := by dsimp [a]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  let I : Set ℝ := Set.Ioo (-a) 0
  let Ux : Set (GKEK.Phase d) := Metric.ball x s
  have hIopen : IsOpen I := isOpen_Ioo
  have hInonempty : I.Nonempty := by
    refine ⟨-a / 2, ?_⟩
    simp only [I, Set.mem_Ioo]
    constructor <;> linarith
  have hrect : I ×ˢ Ux ⊆ Qsmall := by
    rintro z ⟨ht, hy⟩
    have htneg : z.1 < 0 := ht.2
    have htlo : -a < z.1 := ht.1
    have hdist : ‖z.2 - x‖ < s := by
      simpa [Ux, Metric.mem_ball, dist_eq_norm] using hy
    have hpcoord : ‖z.2.p - x.p‖ ≤ ‖z.2 - x‖ := by
      simpa [GKEK.Phase.p] using (WithLp.norm_snd_le
        (p := (2 : ℝ≥0∞)) (α := GKEK.Pos d) (β := GKEK.Pos d) (z.2 - x))
    have hqcoord : ‖z.2.q - x.q‖ ≤ ‖z.2 - x‖ := by
      simpa [GKEK.Phase.q] using (WithLp.norm_fst_le
        (p := (2 : ℝ≥0∞)) (α := GKEK.Pos d) (β := GKEK.Pos d) (z.2 - x))
    have hpbound : ‖z.2.p - x.p‖ < σ := by
      have hsρ : s ≤ σ / 2 := min_le_left _ _
      exact lt_of_le_of_lt (le_trans hpcoord (le_of_lt hdist)) (by linarith)
    have htime : -σ ^ 2 < z.1 := by
      have haρ : a ≤ σ ^ 2 / 2 := min_le_left _ _
      linarith
    have hqsplit : z.2.q - x.q - z.1 • x.p =
        (z.2.q - x.q) - z.1 • x.p := rfl
    have hzabs : |z.1| < a := by
      rw [abs_of_nonpos (le_of_lt htneg)]
      linarith
    have hden : 0 < 4 * (1 + ‖x.p‖) := by positivity
    have hratio : ‖x.p‖ / (1 + ‖x.p‖) ≤ 1 := by
      rw [div_le_one₀ (by positivity)]
      nlinarith [norm_nonneg x.p]
    have hap : a * ‖x.p‖ ≤ σ ^ 3 / 4 := by
      have ha' : a ≤ σ ^ 3 / (4 * (1 + ‖x.p‖)) := min_le_right _ _
      calc
        a * ‖x.p‖ ≤ (σ ^ 3 / (4 * (1 + ‖x.p‖))) * ‖x.p‖ :=
          mul_le_mul_of_nonneg_right ha' (norm_nonneg _)
        _ = (σ ^ 3 / 4) * (‖x.p‖ / (1 + ‖x.p‖)) := by
          field_simp [hden.ne']
        _ ≤ σ ^ 3 / 4 := by
          exact mul_le_of_le_one_right (by positivity) hratio
    have hqbound : ‖z.2.q - x.q - z.1 • x.p‖ < σ ^ 3 := by
      rw [hqsplit]
      calc
        ‖(z.2.q - x.q) - z.1 • x.p‖ ≤
            ‖z.2.q - x.q‖ + ‖z.1 • x.p‖ := norm_sub_le _ _
        _ = ‖z.2.q - x.q‖ + |z.1| * ‖x.p‖ := by
          rw [norm_smul, Real.norm_eq_abs]
        _ < s + |z.1| * ‖x.p‖ := by
          simpa [add_comm] using add_lt_add_left
            (lt_of_le_of_lt hqcoord hdist) (|z.1| * ‖x.p‖)
        _ ≤ s + a * ‖x.p‖ :=
          by
            simpa [add_comm] using add_le_add_left
              (mul_le_mul_of_nonneg_right hzabs.le (norm_nonneg x.p)) s
        _ ≤ σ ^ 3 / 2 := by
          have hsρ3 : s ≤ σ ^ 3 / 4 := min_le_right _ _
          nlinarith [hsρ3, hap]
        _ < σ ^ 3 := by nlinarith [pow_pos hσ 3]
    have htimeTop : z.1 ≤ 0 := le_of_lt htneg
    simpa [Qsmall, z₀, GKEK.kineticCylinder, Set.mem_ofPred_eq] using
      (show -σ ^ 2 < z.1 ∧ z.1 ≤ 0 ∧
        ‖z.2.q - x.q - z.1 • x.p‖ < σ ^ 3 ∧
        ‖z.2.p - x.p‖ < σ from ⟨htime, htimeTop, hqbound, hpbound⟩)
  have hWcontRect : ContinuousOn Wphys (I ×ˢ Ux) := hWphysCont.mono hrect
  have hWaeRect : ∀ᵐ z ∂volume.restrict (I ×ˢ Ux), Wphys z = Tref z.2 := by
    have hrestrict := ae_restrict_of_ae_restrict_of_subset hrect hWphysAE
    filter_upwards [hrestrict] with z hz
    exact hz
  obtain ⟨Vx, hVxcont, hVxae⟩ := poissonContinuityStationarySlice
    hIopen hInonempty Wphys Tref hWcontRect hWaeRect
  have hxUx : x ∈ Ux := Metric.mem_ball_self hs
  have hUxsub : Ux ⊆ Dref := by
    intro y hy
    have hydist : ‖y - x‖ < s := by simpa [Ux, Metric.mem_ball, dist_eq_norm] using hy
    have hsδ : s ≤ δ / 2 := by
      calc
        s ≤ σ / 2 := min_le_left _ _
        _ ≤ σ := by linarith
        _ ≤ δ / 10 := hσδ
        _ ≤ δ / 2 := by linarith [hδ]
    have hydist' : ‖y - x‖ ≤ δ / 2 := le_trans hydist.le hsδ
    exact hball (Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hydist'))
  exact ⟨⟨Ux, Metric.isOpen_ball, hxUx, hUxsub, Vx, hVxcont, hVxae⟩⟩

private theorem poissonContinuityLocalRep_unique {d : ℕ}
    {T f g : GKEK.Phase d → ℝ}
    {U V : Set (GKEK.Phase d)} (hU : IsOpen U) (hV : IsOpen V)
    (hf : ContinuousOn f U) (hg : ContinuousOn g V)
    (hfae : ∀ᵐ x ∂volume.restrict U, f x = T x)
    (hgae : ∀ᵐ x ∂volume.restrict V, g x = T x)
    {x : GKEK.Phase d} (hxU : x ∈ U) (hxV : x ∈ V) : f x = g x := by
  let W := U ∩ V
  have hfaeW : ∀ᵐ y ∂volume.restrict W, f y = T y :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left hfae
  have hgaeW : ∀ᵐ y ∂volume.restrict W, g y = T y :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_right hgae
  have hfg : f =ᵐ[volume.restrict W] g := by
    filter_upwards [hfaeW, hgaeW] with y hyf hyg
    exact hyf.trans hyg.symm
  have hEq := Measure.eqOn_open_of_ae_eq hfg (hU.inter hV)
    (hf.mono inter_subset_left) (hg.mono inter_subset_right)
  exact hEq ⟨hxU, hxV⟩

private theorem poissonContinuityGlueLocalReps {d : ℕ}
    {D : Set (GKEK.Phase d)} {T : GKEK.Phase d → ℝ}
    (hDopen : IsOpen D)
    (hlocal : ∀ x ∈ D, Nonempty (PoissonContinuityLocalRep D T x)) :
    ∃ Tcont : GKEK.Phase d → ℝ, ContinuousOn Tcont D ∧
      ∀ᵐ x ∂volume.restrict D, Tcont x = T x := by
  classical
  by_cases hDempty : D = ∅
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · intro x hx
      simp [hDempty] at hx
    · simp [hDempty]
  · have hDnonempty : D.Nonempty := Set.nonempty_iff_ne_empty.mpr hDempty
    have poissonContinuityDomainNonempty : Nonempty D :=
      ⟨⟨Classical.choose hDnonempty, Classical.choose_spec hDnonempty⟩⟩
    let L : (x : D) → PoissonContinuityLocalRep D T x := fun x =>
      Classical.choice (hlocal x.1 x.2)
    let U : D → Set (GKEK.Phase d) := fun x => (L x).carrier
    have hUopen : ∀ x, IsOpen (U x) := fun x => (L x).isOpen_carrier
    have hcover : D ⊆ ⋃ x : D, U x := by
      intro x hx
      refine mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
      exact (L ⟨x, hx⟩).mem_carrier
    have hDlin : IsLindelof (D : Set (GKEK.Phase d)) :=
      HereditarilyLindelofSpace.isLindelof D
    obtain ⟨j, hj⟩ := @IsLindelof.indexed_countable_subcover
      (GKEK.Phase d) inferInstance (D : Set (GKEK.Phase d)) D
      poissonContinuityDomainNonempty hDlin U hUopen hcover
    let Tcont : GKEK.Phase d → ℝ := fun y =>
      if hy : y ∈ D then (L ⟨y, hy⟩).rep y else 0
    have hTcont : ContinuousOn Tcont D := by
      intro x hx
      let lx := L ⟨x, hx⟩
      have hlocEq : Tcont =ᶠ[𝓝 x] lx.rep := by
        filter_upwards [lx.isOpen_carrier.mem_nhds lx.mem_carrier] with y hy
        have hyD : y ∈ D := lx.subset_domain hy
        let ly := L ⟨y, hyD⟩
        have hEq := poissonContinuityLocalRep_unique lx.isOpen_carrier ly.isOpen_carrier
          lx.continuous_rep ly.continuous_rep lx.ae_rep ly.ae_rep hy ly.mem_carrier
        simpa [Tcont, hyD, ly] using hEq.symm
      have hAt : ContinuousAt lx.rep x :=
        lx.continuous_rep.continuousAt (lx.isOpen_carrier.mem_nhds lx.mem_carrier)
      have hlocEqWithin : Tcont =ᶠ[𝓝[ D] x] lx.rep :=
        hlocEq.filter_mono nhdsWithin_le_nhds
      have hAtEq : Tcont x = lx.rep x := by simp [Tcont, lx, hx]
      exact hAt.continuousWithinAt.congr_of_eventuallyEq hlocEqWithin hAtEq
    have hTae : ∀ᵐ y ∂volume.restrict D, Tcont y = T y := by
      have hAll : ∀ᵐ y ∂volume, ∀ n : ℕ,
          y ∈ U (j n) → Tcont y = T y := by
        apply ae_all_iff.mpr
        intro n
        have hn : ∀ᵐ y ∂volume.restrict (U (j n)), Tcont y = T y := by
          let li := L (j n)
          filter_upwards [ae_restrict_mem li.isOpen_carrier.measurableSet, li.ae_rep]
            with y hymem hyrep
          have hyD : y ∈ D := li.subset_domain hymem
          let ly := L ⟨y, hyD⟩
          have hEq := poissonContinuityLocalRep_unique
            li.isOpen_carrier ly.isOpen_carrier li.continuous_rep ly.continuous_rep
            li.ae_rep ly.ae_rep hymem ly.mem_carrier
          have hR : Tcont y = ly.rep y := by simp [Tcont, hyD, ly]
          calc
            Tcont y = ly.rep y := hR
            _ = li.rep y := hEq.symm
            _ = T y := hyrep
        have hn' : ∀ᵐ y ∂volume, y ∈ U (j n) → Tcont y = T y := by
          rw [ae_restrict_iff' ((L (j n)).isOpen_carrier.measurableSet)] at hn
          exact hn
        exact hn'
      filter_upwards [ae_restrict_of_ae hAll,
        ae_restrict_mem hDopen.measurableSet] with y hy hyD
      obtain ⟨n, hyn⟩ := mem_iUnion.mp (hj hyD)
      exact hy n hyn
    exact ⟨Tcont, hTcont, hTae⟩

/-- **The Hölder representative of the reflected Poisson solution at fixed temperature.** The
reflected stationary source-one equation has one locally continuous representative on the whole open
phase domain, up to almost-everywhere equality. -/
theorem poissonContinuityInterface {d : ℕ}
    (hd : 0 < d) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (D K : Set (GKEK.Phase d)) (hDopen : IsOpen D)
    (hKcompact : IsCompact K) (hKD : K ⊆ D)
    (T : GKEK.Phase d → ℝ) (hSob : GKEK.MomentumSobolevOn D T)
    (hsource : GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε T (fun _ => 1)) :
    ∃ Tcont : GKEK.Phase d → ℝ, ContinuousOn Tcont D ∧
      ∀ᵐ x ∂volume.restrict D, Tcont x = T x := by
  have _hCompactInput : IsCompact K := hKcompact
  have _hSubsetInput : K ⊆ D := hKD
  let R : GKEK.Phase d → GKEK.Phase d :=
    GKEK.Internal.Wells.poisson_flatness_position_reflection
  let Dref : Set (GKEK.Phase d) := R ⁻¹' D
  let Tref : GKEK.Phase d → ℝ := fun x => T (R x)
  have hlocal : GKEK.IsLocalPoissonSolution D U γ ε T := ⟨hSob, hsource⟩
  obtain ⟨G₀, _hG₀, hreflected⟩ := poissonContinuityReflectedWeakClass
    hd U hUlip γ ε hγ hε D hDopen T hlocal
  have hDrefopen : IsOpen Dref := by
    simpa [Dref, R] using hreflected.1
  let G : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => G₀ (R z.2)
  have hEq : GKEK.KineticLocalWeakEquation
      ((Set.univ : Set ℝ) ×ˢ Dref) γ ε
      (fun z => -(gradient U (-z.2.q) + γ • z.2.p)) (fun _ => 1)
      (fun z => Tref z.2) G := by
    simpa [Dref, Tref, G, R,
      GKEK.Internal.Wells.poisson_flatness_position_reflection,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hreflected.2
  have hlocalRep : ∀ x ∈ Dref,
      Nonempty (PoissonContinuityLocalRep Dref Tref x) := by
    intro x hx
    exact poissonContinuityLocalRepOfReflectedEquation hd U hUlip γ ε hγ hε
      Dref hDrefopen Tref G hEq x hx
  obtain ⟨TrefCont, hTrefCont, hTrefAE⟩ :=
    poissonContinuityGlueLocalReps hDrefopen hlocalRep
  let Tcont : GKEK.Phase d → ℝ := fun x => TrefCont (R x)
  have hRinv : Function.Involutive R := by
    intro x
    change GKEK.Internal.Wells.poisson_flatness_position_reflection
      (GKEK.Internal.Wells.poisson_flatness_position_reflection x) = x
    simp [GKEK.Internal.Wells.poisson_flatness_position_reflection,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
    rfl
  have hRcont : Continuous R := by
    change Continuous GKEK.Internal.Wells.poisson_flatness_position_reflection
    fun_prop [GKEK.Internal.Wells.poisson_flatness_position_reflection,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hRmaps : ∀ x ∈ D, R x ∈ Dref := by
    intro x hx
    change R (R x) ∈ D
    rw [hRinv x]
    exact hx
  have hTcont : ContinuousOn Tcont D := by
    apply hTrefCont.comp hRcont.continuousOn
    exact hRmaps
  have hpresBack : MeasurePreserving R (volume.restrict D)
      (volume.restrict Dref) := by
    have hpre : R ⁻¹' Dref = D := by
      ext x
      change R (R x) ∈ D ↔ x ∈ D
      rw [hRinv x]
    have h :=
      GKEK.Internal.Wells.poisson_flatness_position_reflection_measure_preserving
        (d := d) |>.restrict_preimage hDrefopen.measurableSet
    change MeasurePreserving R (volume.restrict (R ⁻¹' Dref))
      (volume.restrict Dref) at h
    rw [hpre] at h
    exact h
  have hTcontAE : ∀ᵐ x ∂volume.restrict D, Tcont x = T x := by
    have h := hpresBack.quasiMeasurePreserving.ae hTrefAE
    filter_upwards [h] with x hx
    simpa [Tcont, Tref, hRinv x] using hx
  exact ⟨Tcont, hTcont, hTcontAE⟩

end GKEK.Internal.Regularity

end
