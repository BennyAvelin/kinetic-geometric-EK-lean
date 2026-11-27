/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.LocalL1
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.PhasePairing
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.ParabolicTestTransfer
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.TimeEquation

/-!
# Mollified kinetic equation
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Convolution Pointwise

namespace GKEK.Internal.Cauchy

set_option linter.style.haveILetI false in
private theorem kineticMollifiedEquation_constantSpacetimeLocallyIntegrable {d : ℕ}
    (D : Set (GKEK.Phase d)) (hD : IsOpen D) (w₀ : GKEK.Phase d → ℝ)
    (hw₀ : LocallyMemLpOn volume D w₀) :
    LocallyIntegrableOn (fun z : ℝ × GKEK.Phase d => w₀ z.2)
      (Set.univ ×ˢ D) (volume.prod volume) := by
  rw [locallyIntegrableOn_iff (isOpen_univ.prod hD).isLocallyClosed]
  intro K hKD hK
  let Kt : Set ℝ := Prod.fst '' K
  let Kx : Set (GKEK.Phase d) := Prod.snd '' K
  have hKt : IsCompact Kt := hK.image continuous_fst
  have hKx : IsCompact Kx := hK.image continuous_snd
  have hKxD : Kx ⊆ D := by
    rintro x ⟨z, hz, rfl⟩
    exact (hKD hz).2
  have hLp : MemLp w₀ (2 : ℝ≥0∞) (volume.restrict Kx) := hw₀ Kx hKx hKxD
  have hW₀ : Integrable w₀ (volume.restrict Kx) := by
    letI instKineticMollifiedEquationKxFinite : IsFiniteMeasure (volume.restrict Kx) :=
      ⟨by simpa using hKx.measure_lt_top⟩
    exact hLp.integrable (by norm_num)
  have hProduct : Integrable (fun z : ℝ × GKEK.Phase d => w₀ z.2)
      ((volume.restrict Kt).prod (volume.restrict Kx)) := by
    letI instKineticMollifiedEquationKtFinite : IsFiniteMeasure (volume.restrict Kt) :=
      ⟨by simpa using hKt.measure_lt_top⟩
    exact hW₀.comp_snd (volume.restrict Kt)
  have hRect : IntegrableOn (fun z : ℝ × GKEK.Phase d => w₀ z.2)
      (Kt ×ˢ Kx) (volume.prod volume) := by
    change Integrable (fun z : ℝ × GKEK.Phase d => w₀ z.2)
      ((volume.prod volume).restrict (Kt ×ˢ Kx))
    rw [← Measure.prod_restrict]
    exact hProduct
  apply hRect.mono_set
  intro z hz
  exact ⟨⟨z, hz, rfl⟩, ⟨z, hz, rfl⟩⟩

set_option linter.style.haveILetI false in
private theorem kineticMollifiedEquation_phaseVolumeNegInvariant {d : ℕ} :
    (volume : Measure (GKEK.Phase d)).IsNegInvariant := by
  letI instKineticMollifiedEquationPhasePseudoMetrizable :
      TopologicalSpace.PseudoMetrizableSpace (GKEK.Phase d) := inferInstance
  letI instKineticMollifiedEquationPhaseInnerRegular :
      (volume : Measure (GKEK.Phase d)).InnerRegular :=
    Measure.instInnerRegularOfPseudoMetrizableSpaceOfSigmaCompactSpaceOfBorelSpaceOfSigmaFinite
      volume
  exact Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular volume

private theorem kineticMollifiedEquation_phaseMollifyIsPhaseTest {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (a : GKEK.Phase d → ℝ)
    (ha : GKEK.IsPhaseTest a) :
    GKEK.IsPhaseTest (phaseMollify φ δ a) := by
  have hkernel := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hconv : phaseMollify φ δ a =
      a ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] phaseMollifier φ δ := by
    funext x
    rfl
  have hcont : ContDiff ℝ ∞ (phaseMollify φ δ a) := by
    rw [hconv]
    exact hkernel.1.2.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
      ha.1.continuous.locallyIntegrable hkernel.1.1
  have hsupport : Function.support (phaseMollify φ δ a) ⊆
      tsupport a + tsupport (phaseMollifier φ δ) := by
    rw [hconv]
    exact (support_convolution_subset (ContinuousLinearMap.mul ℝ ℝ)).trans
      (add_subset_add (subset_tsupport a) (subset_tsupport (phaseMollifier φ δ)))
  have hcompact : HasCompactSupport (phaseMollify φ δ a) := by
    change IsCompact (tsupport (phaseMollify φ δ a))
    exact (ha.2.isCompact.add hkernel.1.2.isCompact).of_isClosed_subset
      (isClosed_tsupport _) (closure_minimal hsupport
        (ha.2.isCompact.add hkernel.1.2.isCompact).isClosed)
  exact ⟨hcont, hcompact⟩

set_option linter.style.haveILetI false in
/-- Phase mollification preserves smooth compact spacetime tests and keeps their support in the open
time cylinder and phase domain (equation (ca:eq:kinetic-mollified-equation)). -/
theorem kineticMollifiedEquation_phaseMollifiedTest {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (I : Set ℝ) (D : Set (GKEK.Phase d))
    (ψ : ℝ × GKEK.Phase d → ℝ)
    (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψsupport : tsupport ψ ⊆ I ×ˢ phaseδInterior D δ.1) :
    GKEK.IsSmoothCompactTimePhaseTest
      (fun z => spacetimePhaseMollify φ δ ψ z.1 z.2) ∧
      tsupport (fun z => spacetimePhaseMollify φ δ ψ z.1 z.2) ⊆ I ×ˢ D := by
  classical
  let Kt : Set ℝ := Prod.fst '' tsupport ψ
  let Kx : Set (GKEK.Phase d) := Prod.snd '' tsupport ψ
  let Kδ : Set (GKEK.Phase d) := Kx + Metric.closedBall (0 : GKEK.Phase d) δ.1
  let F : ℝ × GKEK.Phase d → ℝ := fun z => spacetimePhaseMollify φ δ ψ z.1 z.2
  have hKt : IsCompact Kt := hψ.2.image continuous_fst
  have hKx : IsCompact Kx := hψ.2.image continuous_snd
  have hKδ : IsCompact Kδ := by
    exact hKx.add (isCompact_closedBall (0 : GKEK.Phase d) δ.1)
  have hKernel := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hKernelLocal : LocallyIntegrable (phaseMollifier φ δ) volume :=
    hKernel.1.1.continuous.locallyIntegrable
  have hKernelSupport : tsupport (phaseMollifier φ δ) ⊆ Metric.closedBall 0 δ.1 :=
    hKernel.2.1
  have hParamSupport : ∀ t x, t ∈ (Set.univ : Set ℝ) → x ∉ Kx → ψ (t,x) = 0 := by
    intro t x _ hx
    by_contra hne
    apply hx
    exact ⟨(t,x), subset_tsupport ψ (by simpa [Function.mem_support] using hne), rfl⟩
  have hParamSmooth : ContDiffOn ℝ ∞ ψ
      ((Set.univ : Set ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    simpa using hψ.1.contDiffOn
  letI instKineticMollifiedEquationPhaseNegInvariant :
      (volume : Measure (GKEK.Phase d)).IsNegInvariant :=
    kineticMollifiedEquation_phaseVolumeNegInvariant
  have hConvSmooth :=
    contDiffOn_convolution_left_with_param
      (L := ContinuousLinearMap.mul ℝ ℝ) (f := phaseMollifier φ δ)
      (g := fun t x => ψ (t,x)) (s := (Set.univ : Set ℝ)) (k := Kx)
      isOpen_univ hKx hParamSupport hKernelLocal hParamSmooth
  have hFConv : F = fun z =>
      ((fun y => ψ (z.1,y)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        phaseMollifier φ δ) z.2 := by
    funext z
    rfl
  have hFContDiff : ContDiff ℝ ∞ F := by
    rw [← contDiffOn_univ]
    simpa only [Set.univ_prod_univ, hFConv] using hConvSmooth
  have hTimeSupport : Kt ⊆ I := by
    rintro t ⟨z, hz, rfl⟩
    exact (hψsupport hz).1
  have hKδD : Kδ ⊆ D := by
    rintro x ⟨y, hy, z, hz, rfl⟩
    obtain ⟨z₀, hz₀, rfl⟩ := hy
    have hball : Metric.closedBall z₀.2 δ.1 ⊆ D := hψsupport hz₀ |>.2
    apply hball
    rw [Metric.mem_closedBall] at hz ⊢
    simpa [dist_eq_norm, add_sub_cancel_left] using hz
  have hSupportFunction : Function.support F ⊆ Kt ×ˢ Kδ := by
    intro z hz
    have hFz : F z ≠ 0 := by simpa [Function.mem_support] using hz
    refine ⟨?_, ?_⟩
    · by_contra ht
      have hSlice : ∀ y, ψ (z.1,y) = 0 := by
        intro y
        by_contra hne
        exact ht ⟨(z.1,y), subset_tsupport ψ
          (by simpa [Function.mem_support] using hne), rfl⟩
      have hzero : ∀ y, ψ (z.1,y) * phaseMollifier φ δ (z.2-y) = 0 := by
        intro y
        simp [hSlice y]
      apply hFz
      simp [F, spacetimePhaseMollify, phaseMollify, hzero]
    · by_contra hx
      have hIntegrand (y : GKEK.Phase d) :
          ψ (z.1,y) * phaseMollifier φ δ (z.2-y) = 0 := by
        by_cases hψy : ψ (z.1,y) = 0
        · simp [hψy]
        by_cases hk : phaseMollifier φ δ (z.2-y) = 0
        · simp [hk]
        have hyK : y ∈ Kx := ⟨(z.1,y), subset_tsupport ψ
          (by simpa [Function.mem_support] using hψy), rfl⟩
        have hyδ : z.2-y ∈ Metric.closedBall 0 δ.1 :=
          hKernelSupport (subset_tsupport _ (by simpa [Function.mem_support] using hk))
        exfalso
        apply hx
        exact ⟨y, hyK, z.2-y, hyδ, by abel_nf⟩
      apply hFz
      simp [F, spacetimePhaseMollify, phaseMollify, hIntegrand]
  have hSupport : tsupport F ⊆ Kt ×ˢ Kδ := by
    change closure (Function.support F) ⊆ Kt ×ˢ Kδ
    exact closure_minimal hSupportFunction (hKt.isClosed.prod hKδ.isClosed)
  have hCompactSupport : HasCompactSupport F :=
    (hKt.prod hKδ).of_isClosed_subset (isClosed_tsupport F) hSupport
  refine ⟨⟨hFContDiff, hCompactSupport⟩, ?_⟩
  intro z hz
  have hz' : z ∈ Kt ×ˢ Kδ := hSupport hz
  exact ⟨hTimeSupport hz'.1, hKδD hz'.2⟩

/-- A weighted stationary equation can be passed to the ordinary mollification argument using the
weighted-test equivalence (equation (ca:eq:kinetic-mollified-equation); equivalence from item
(item:weighted-tests-equivalence)). -/
theorem kineticMollifiedEquation_weightedToOrdinary {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (direction : GKEK.KineticOperatorDirection) (D : Set (GKEK.Phase d))
    (hD : IsOpen D) (hUloc : LocallyLipschitzOn (GKEK.projQ D) U)
    (u : GKEK.Phase d → ℝ) (σ : GKEK.SignedRadonMeasureOn D)
    (hEq : GKEK.GibbsWeightedDistributionEquationOn direction D U γ ε u σ) :
    GKEK.OrdinaryDistributionEquationOn direction D U γ ε u σ := by
  have hEquiv :=
    (weightedTestsEquivalence U γ ε hγ hε).1 direction D hD hUloc u hEq.2.1 σ
  exact hEquiv.1.mp hEq

/-- The symmetric phase convolution pairs a test against the reflected kernel as used by the
stationary source terms (equation (ca:eq:kinetic-mollified-equation)). -/
theorem kineticMollifiedEquation_phaseConvolution_even {d : ℕ}
    (φ a : GKEK.Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (y : GKEK.Phase d) :
    phaseMollify φ δ a y =
      ∫ x, a x * phaseMollifier φ δ (x - y) ∂volume := by
  unfold phaseMollify
  have heven (x : GKEK.Phase d) :
      phaseMollifier φ δ (-x) = phaseMollifier φ δ x := by
    simp [phaseMollifier, hφ.2.2.1]
  calc
    (∫ x, a x * phaseMollifier φ δ (y - x) ∂volume) =
        ∫ x, a x * phaseMollifier φ δ (-(x - y)) ∂volume := by
      apply integral_congr_ae
      filter_upwards with x
      congr 2
      abel
    _ = ∫ x, a x * phaseMollifier φ δ (x - y) ∂volume := by
      apply integral_congr_ae
      filter_upwards with x
      rw [heven]

/-- An ordinary signed source is evaluated on the reflected phase convolution when the original
equation is tested on the mollified test (equation (ca:eq:kinetic-mollified-equation)). -/
theorem kineticMollifiedEquation_ordinaryRadonSourceTest {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (direction : GKEK.KineticOperatorDirection) (D : Set (GKEK.Phase d))
    (φ : GKEK.Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (a : GKEK.Phase d → ℝ)
    (ha : GKEK.IsPhaseTest a) (haD : tsupport a ⊆ phaseδInterior D δ.1)
    (w₀ : GKEK.Phase d → ℝ) (ν : GKEK.SignedRadonMeasureOn D)
    (hEq : ∀ ψ, GKEK.IsPhaseTest ψ → tsupport ψ ⊆ D →
      GKEK.OrdinaryPhaseTestPairing direction D U γ ε w₀ ψ =
        GKEK.signedRadonPairing ν ψ) :
    GKEK.OrdinaryPhaseTestPairing direction D U γ ε w₀
        (phaseMollify φ δ a) =
      GKEK.signedRadonPairing ν
        (fun y => ∫ x, a x * phaseMollifier φ δ (x-y) ∂volume) := by
  have htest := kineticMollifiedEquation_phaseMollifyIsPhaseTest φ hφ δ a ha
  have hsupport : tsupport (phaseMollify φ δ a) ⊆ D :=
    phaseMollifyTest_tsupport_subset D φ hφ δ a ha haD
  have hsource := hEq (phaseMollify φ δ a) htest hsupport
  have hconv : phaseMollify φ δ a =
      fun y => ∫ x, a x * phaseMollifier φ δ (x-y) ∂volume := by
    funext y
    exact kineticMollifiedEquation_phaseConvolution_even φ a hφ δ y
  calc
    GKEK.OrdinaryPhaseTestPairing direction D U γ ε w₀ (phaseMollify φ δ a) =
        GKEK.signedRadonPairing ν (phaseMollify φ δ a) := hsource
    _ = GKEK.signedRadonPairing ν
        (fun y => ∫ x, a x * phaseMollifier φ δ (x-y) ∂volume) := by rw [hconv]

/-- A locally integrable density is evaluated against the reflected phase convolution after testing
its equation on the mollified test (equation (ca:eq:kinetic-mollified-equation)). -/
theorem kineticMollifiedEquation_densitySourceTest {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (direction : GKEK.KineticOperatorDirection) (D : Set (GKEK.Phase d))
    (hD : IsOpen D)
    (φ : GKEK.Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (a w₀ r : GKEK.Phase d → ℝ)
    (ha : GKEK.IsPhaseTest a) (haD : tsupport a ⊆ phaseδInterior D δ.1)
    (hEq : ∀ ψ, GKEK.IsPhaseTest ψ → tsupport ψ ⊆ D →
      GKEK.OrdinaryPhaseTestPairing direction D U γ ε w₀ ψ =
        ∫ y in D, r y * ψ y ∂volume) :
    GKEK.OrdinaryPhaseTestPairing direction D U γ ε w₀
        (phaseMollify φ δ a) =
      ∫ y in D, r y * (∫ x, a x * phaseMollifier φ δ (x-y) ∂volume) ∂volume := by
  have htest := kineticMollifiedEquation_phaseMollifyIsPhaseTest φ hφ δ a ha
  have hsupport : tsupport (phaseMollify φ δ a) ⊆ D :=
    phaseMollifyTest_tsupport_subset D φ hφ δ a ha haD
  have hsource := hEq (phaseMollify φ δ a) htest hsupport
  have hconv : phaseMollify φ δ a =
      fun y => ∫ x, a x * phaseMollifier φ δ (x-y) ∂volume := by
    funext y
    exact kineticMollifiedEquation_phaseConvolution_even φ a hφ δ y
  calc
    GKEK.OrdinaryPhaseTestPairing direction D U γ ε w₀ (phaseMollify φ δ a) =
        ∫ y in D, r y * phaseMollify φ δ a y ∂volume := hsource
    _ = ∫ y in D, r y *
        (∫ x, a x * phaseMollifier φ δ (x-y) ∂volume) ∂volume := by
      apply setIntegral_congr_ae hD.measurableSet
      filter_upwards with y hy
      exact congrArg (fun v : ℝ => r y * v) (congrFun hconv y)

/-- A Gibbs-weighted stationary source transfers to its density-weighted reflected phase convolution
on a mollified test (equation (ca:eq:kinetic-mollified-equation); weighted-test conversion from item
(item:weighted-tests-equivalence)). -/
theorem kineticMollifiedEquation_weightedSourceTest {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (direction : GKEK.KineticOperatorDirection) (D : Set (GKEK.Phase d))
    (hD : IsOpen D) (hUloc : LocallyLipschitzOn (GKEK.projQ D) U)
    (φ : GKEK.Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (a : GKEK.Phase d → ℝ)
    (ha : GKEK.IsPhaseTest a) (haD : tsupport a ⊆ phaseδInterior D δ.1)
    (u : GKEK.Phase d → ℝ) (σ : GKEK.SignedRadonMeasureOn D)
    (hEq : GKEK.GibbsWeightedDistributionEquationOn direction D U γ ε u σ) :
    GKEK.OrdinaryPhaseTestPairing direction D U γ ε u (phaseMollify φ δ a) =
      GKEK.signedRadonPairing σ (fun y => (GKEK.gibbsDensity U ε y)⁻¹ *
        (∫ x, a x * phaseMollifier φ δ (x-y) ∂volume)) := by
  have hordinary := kineticMollifiedEquation_weightedToOrdinary
    U γ ε hγ hε direction D hD hUloc u σ hEq
  have htest := kineticMollifiedEquation_phaseMollifyIsPhaseTest φ hφ δ a ha
  have hsupport : tsupport (phaseMollify φ δ a) ⊆ D :=
    phaseMollifyTest_tsupport_subset D φ hφ δ a ha haD
  have hsource := hordinary.2.2 (phaseMollify φ δ a) htest hsupport
  change GKEK.OrdinaryPhaseTestPairing direction D U γ ε u (phaseMollify φ δ a) =
    GKEK.signedRadonPairing σ
      (fun y => phaseMollify φ δ a y / GKEK.gibbsDensity U ε y)
    at hsource
  have hconv : phaseMollify φ δ a =
      fun y => ∫ x, a x * phaseMollifier φ δ (x-y) ∂volume := by
    funext y
    exact kineticMollifiedEquation_phaseConvolution_even φ a hφ δ y
  have hweight (y : GKEK.Phase d) :
      (∫ x, a x * phaseMollifier φ δ (x-y) ∂volume) /
          GKEK.gibbsDensity U ε y =
        (GKEK.gibbsDensity U ε y)⁻¹ *
          (∫ x, a x * phaseMollifier φ δ (x-y) ∂volume) := by
    rw [div_eq_mul_inv]
    ring
  calc
    GKEK.OrdinaryPhaseTestPairing direction D U γ ε u (phaseMollify φ δ a) =
        GKEK.signedRadonPairing σ
          (fun y => phaseMollify φ δ a y / GKEK.gibbsDensity U ε y) := hsource
    _ = GKEK.signedRadonPairing σ
        (fun y => (GKEK.gibbsDensity U ε y)⁻¹ *
          (∫ x, a x * phaseMollifier φ δ (x-y) ∂volume)) := by
      unfold GKEK.signedRadonPairing
      congr 1 <;> apply integral_congr_ae <;>
        filter_upwards with y <;> rw [congrFun hconv y, div_eq_mul_inv] <;>
          exact hweight y

private theorem kineticMollifiedEquation_parabolicPhaseTransfer {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (direction : GKEK.KineticOperatorDirection)
    (φ : GKEK.Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (I : Set ℝ) (hI : IsOpen I)
    (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (hLip : LocallyLipschitzOn (GKEK.projQ D) U)
    (w s : ℝ × GKEK.Phase d → ℝ)
    (hwMem : LocallyMemLpOn (volume.prod volume) (I ×ˢ D) w)
    (hs : LocallyIntegrableOn s (I ×ˢ D) (volume.prod volume))
    (hEq : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ I ×ˢ D →
      GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε w ψ =
        ∫ z in I ×ˢ D, s z * ψ z ∂(volume.prod volume)) :
    ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ →
      tsupport ψ ⊆ I ×ˢ phaseδInterior D δ.1 →
      GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε
        (fun z => spacetimePhaseMollify φ δ w z.1 z.2) ψ =
        ∫ z in I ×ˢ D,
          (spacetimePhaseMollify φ δ s z.1 z.2 -
            commutator w direction γ φ δ z.1 z.2) * ψ z ∂(volume.prod volume) -
          (if direction = .forward then 1 else -1) *
            ∫ z in I ×ˢ D,
              inner ℝ (forceCommutator U φ δ w z.1 z.2)
                (GKEK.gradP ψ z) ∂(volume.prod volume) := by
  intro ψ hψ hψD
  have hw : LocallyIntegrableOn w (I ×ˢ D) (volume.prod volume) :=
    locallyIntegrableOn_of_locallyMemLpOn (volume.prod volume) (I ×ˢ D)
      (hI.prod hD) w hwMem
  have hInterior := phaseδInterior_geometry D hD δ
  have hTestMollified :=
    kineticMollifiedEquation_phaseMollifiedTest φ hφ δ I D ψ hψ hψD
  have hTransfer := spacetimePhaseMollify_parabolicPairing U γ ε hγ hε
    direction φ hφ δ I hI D hD hLip w hw ψ hψ hψD
    hTestMollified.1 hTestMollified.2
  let ψδ : ℝ × GKEK.Phase d → ℝ := fun z => spacetimePhaseMollify φ δ ψ z.1 z.2
  have hSource := hEq ψδ hTestMollified.1 hTestMollified.2
  have hTranspose := spacetimePhaseMollify_mul_test φ hφ δ I D s hs ψ
    hψ.1.continuous hψ.2 hψD
  have hCommLocal := locallyIntegrableOn_spacetimeCommutator γ hγ
    direction φ hφ δ I hI D hD w hw
  obtain ⟨Bψ, hBψ⟩ := hψ.1.continuous.bounded_above_of_compact_support hψ.2
  have hCommTest : Integrable (fun z =>
      commutator w direction γ φ δ z.1 z.2 * ψ z) (volume.prod volume) :=
    integrable_bilinear_of_compact_test (volume.prod volume)
      (I ×ˢ phaseδInterior D δ.1)
      (fun z => commutator w direction γ φ δ z.1 z.2) hCommLocal
      (ContinuousLinearMap.mul ℝ ℝ) ψ hψ.1.continuous.stronglyMeasurable
      (tsupport ψ) hψ.2 hψD (subset_tsupport ψ) Bψ (fun z _ => hBψ z)
  have hCombinedIntegral :
      (∫ z in I ×ˢ D,
        (spacetimePhaseMollify φ δ s z.1 z.2 -
          commutator w direction γ φ δ z.1 z.2) * ψ z
          ∂(volume.prod volume)) =
        (∫ z in I ×ˢ D,
          spacetimePhaseMollify φ δ s z.1 z.2 * ψ z
          ∂(volume.prod volume)) -
        (∫ z in I ×ˢ D,
          commutator w direction γ φ δ z.1 z.2 * ψ z
          ∂(volume.prod volume)) := by
    calc
      _ = ∫ z in I ×ˢ D,
          (spacetimePhaseMollify φ δ s z.1 z.2 * ψ z -
            commutator w direction γ φ δ z.1 z.2 * ψ z)
          ∂(volume.prod volume) := by
            apply setIntegral_congr_fun (hI.prod hD).measurableSet
            intro z hz
            ring
      _ = _ := integral_sub hTranspose.1 hCommTest.integrableOn
  calc
    GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε
        (fun z => spacetimePhaseMollify φ δ w z.1 z.2) ψ =
        GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε w ψδ -
          (∫ z in I ×ˢ D, commutator w direction γ φ δ z.1 z.2 * ψ z
            ∂(volume.prod volume)) -
          (if direction = .forward then 1 else -1) *
            ∫ z in I ×ˢ D,
              inner ℝ (forceCommutator U φ δ w z.1 z.2)
                (GKEK.gradP ψ z) ∂(volume.prod volume) := by
      simpa [ψδ] using hTransfer
    _ = (∫ z in I ×ˢ D,
          spacetimePhaseMollify φ δ s z.1 z.2 * ψ z
          ∂(volume.prod volume)) -
          (∫ z in I ×ˢ D, commutator w direction γ φ δ z.1 z.2 * ψ z
            ∂(volume.prod volume)) -
          (if direction = .forward then 1 else -1) *
            ∫ z in I ×ˢ D,
              inner ℝ (forceCommutator U φ δ w z.1 z.2)
                (GKEK.gradP ψ z) ∂(volume.prod volume) := by
      rw [hSource, ← hTranspose.2.2]
    _ = _ := by rw [hCombinedIntegral]

set_option linter.unusedVariables false in
/-- The space and time phase convolutions preserve the source equation, and phase mollification
transfers all three stationary source forms (equation (ca:eq:kinetic-mollified-equation)). -/
theorem kineticMollifiedEquation {d : ℕ} (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0
  < ε) (direction : GKEK.KineticOperatorDirection) (φ : Phase d → ℝ) (hφ :
  IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) : (∀ I : Set ℝ, IsOpen I → ∀ D : Set (Phase
  d), IsOpen D → LocallyLipschitzOn (GKEK.projQ D) U → ∀ w s : ℝ × Phase d → ℝ,
  LocallyMemLpOn (volume.prod volume) (I ×ˢ D) w → LocallyIntegrableOn s (I ×ˢ D)
  (volume.prod volume) → ∀ hEq : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆
  I ×ˢ D → GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε w ψ = ∫ z in I ×ˢ
  D, s z * ψ z ∂(volume.prod volume), ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ →
  tsupport ψ ⊆ I ×ˢ phaseδInterior D δ.1 → GKEK.OrdinaryParabolicTestPairing direction
  (I ×ˢ D) U γ ε (fun z => spacetimePhaseMollify φ δ w z.1 z.2) ψ = ∫ z in I ×ˢ D,
  (spacetimePhaseMollify φ δ s z.1 z.2 - commutator w direction γ φ δ z.1 z.2) * ψ z
  ∂(volume.prod volume) - (if direction = .forward then 1 else -1) * ∫ z in I ×ˢ D,
  inner ℝ (forceCommutator U φ δ w z.1 z.2) (gradP ψ z) ∂(volume.prod volume)) ∧ (∀ I :
  Set ℝ, IsOpen I → ∀ D : Set (Phase d), IsOpen D → LocallyLipschitzOn (GKEK.projQ D) U
  → ∀ w s : ℝ × Phase d → ℝ, LocallyMemLpOn (volume.prod volume) (I ×ˢ D) w →
  LocallyIntegrableOn s (I ×ˢ D) (volume.prod volume) → ∀ hEq : ∀ ψ,
  GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ I ×ˢ D →
  GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε w ψ = ∫ z in I ×ˢ D, s z *
  ψ z ∂(volume.prod volume), ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → ∀ J :
  Set ℝ, IsCompact J → J ⊆ I → (∀ t ∈ J, ∀ a ∈ tsupport θ, t - a ∈ I) → ∀ ψ,
  GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ J ×ˢ phaseδInterior D δ.1 →
  GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε (fun z =>
  spacetimeTimeMollify θ (fun y => spacetimePhaseMollify φ δ w y.1 y.2) z.1 z.2) ψ = ∫ z
  in I ×ˢ D, (spacetimeTimeMollify θ (fun y => spacetimePhaseMollify φ δ s y.1 y.2 -
  commutator w direction γ φ δ y.1 y.2) z.1 z.2) * ψ z ∂(volume.prod volume) - (if
  direction = .forward then 1 else -1) * ∫ z in I ×ˢ D, inner ℝ (∫ a, θ (z.1-a) •
  forceCommutator U φ δ w a z.2 ∂volume) (gradP ψ z) ∂(volume.prod volume)) ∧ ((∀ D :
  Set (Phase d), IsOpen D → LocallyLipschitzOn (GKEK.projQ D) U → ∀ w₀ : Phase d → ℝ,
  LocallyMemLpOn volume D w₀ → ∀ ν : GKEK.SignedRadonMeasureOn D, (∀ ψ, GKEK.IsPhaseTest
  ψ → tsupport ψ ⊆ D → GKEK.OrdinaryPhaseTestPairing direction D U γ ε w₀ ψ =
  GKEK.signedRadonPairing ν ψ) → ∀ δ : {δ : ℝ // 0 < δ}, ∀ a : Phase d → ℝ,
  GKEK.IsPhaseTest a → tsupport a ⊆ phaseδInterior D δ.1 → GKEK.OrdinaryPhaseTestPairing
  direction (phaseδInterior D δ.1) U γ ε (phaseMollify φ δ w₀) a =
  GKEK.signedRadonPairing ν (fun y => ∫ x, a x * phaseMollifier φ δ (x-y) ∂volume) - ∫
  x, a x * commutator (fun z : ℝ × Phase d => w₀ z.2) direction γ φ δ 0 x ∂volume - (if
  direction = .forward then 1 else -1) * ∫ x, inner ℝ (forceCommutator U φ δ (fun z : ℝ
  × Phase d => w₀ z.2) 0 x) (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume) ∧ (∀ D : Set
  (Phase d), IsOpen D → LocallyLipschitzOn (GKEK.projQ D) U → ∀ w₀ r : Phase d → ℝ,
  LocallyMemLpOn volume D w₀ → LocallyIntegrableOn r D volume →
  GKEK.WeakNegativeGeneratorEquationOn direction D U γ ε w₀ r → ∀ δ : {δ : ℝ // 0 < δ},
  ∀ a : Phase d → ℝ, GKEK.IsPhaseTest a → tsupport a ⊆ phaseδInterior D δ.1 →
  GKEK.OrdinaryPhaseTestPairing direction (phaseδInterior D δ.1) U γ ε (phaseMollify φ δ
  w₀) a = ∫ y in D, r y * (∫ x, a x * phaseMollifier φ δ (x-y) ∂volume) ∂volume - ∫ x, a
  x * commutator (fun z : ℝ × Phase d => w₀ z.2) direction γ φ δ 0 x ∂volume - (if
  direction = .forward then 1 else -1) * ∫ x, inner ℝ (forceCommutator U φ δ (fun z : ℝ
  × Phase d => w₀ z.2) 0 x) (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume) ∧ ∀ D : Set
  (Phase d), IsOpen D → LocallyLipschitzOn (GKEK.projQ D) U → ∀ w₀ : Phase d → ℝ, ∀ σ :
  GKEK.SignedRadonMeasureOn D, GKEK.GibbsWeightedDistributionEquationOn direction D U γ
  ε w₀ σ → LocallyMemLpOn volume D w₀ → ∀ δ : {δ : ℝ // 0 < δ}, ∀ a : Phase d → ℝ,
  GKEK.IsPhaseTest a → tsupport a ⊆ phaseδInterior D δ.1 → GKEK.OrdinaryPhaseTestPairing
  direction (phaseδInterior D δ.1) U γ ε (phaseMollify φ δ w₀) a =
  GKEK.signedRadonPairing σ (fun y => (GKEK.gibbsDensity U ε y)⁻¹ * ∫ x, a x *
  phaseMollifier φ δ (x-y) ∂volume) - ∫ x, a x * commutator (fun z : ℝ × Phase d => w₀
  z.2) direction γ φ δ 0 x ∂volume - (if direction = .forward then 1 else -1) * ∫ x,
  inner ℝ (forceCommutator U φ δ (fun z : ℝ × Phase d => w₀ z.2) 0 x) (GKEK.gradP (fun z
  => a z.2) (0,x)) ∂volume) := by
  constructor
  · intro I hI D hD hLip w s hwMem hs hEq ψ hψ hψD
    exact kineticMollifiedEquation_parabolicPhaseTransfer U γ ε hγ hε
      direction φ hφ δ I hI D hD hLip w s hwMem hs hEq ψ hψ hψD
  constructor
  · intro I hI D hD hLip w s hwMem hs hEq θ hθ hθcompact J hJ hJI hshift
      ψ hψ hψD
    have hInterior := phaseδInterior_geometry D hD δ
    have hw : LocallyIntegrableOn w (I ×ˢ D) (volume.prod volume) :=
      locallyIntegrableOn_of_locallyMemLpOn (volume.prod volume) (I ×ˢ D)
        (hI.prod hD) w hwMem
    have hMollifiedLocal0 := locallyIntegrableOn_spacetimePhaseKernel
      I hI D hD δ (phaseMollifier φ δ)
      (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.1.continuous
      (phaseMollifier_isPhaseTest_and_support φ hφ δ).2.1 w hw
    have hwMollified : LocallyIntegrableOn
        (fun z => spacetimePhaseMollify φ δ w z.1 z.2)
        (I ×ˢ phaseδInterior D δ.1) (volume.prod volume) := by
      apply hMollifiedLocal0.congr
      filter_upwards with z
      change (∫ y, phaseMollifier φ δ (z.2-y) • w (z.1,y) ∂volume) =
        ∫ y, w (z.1,y) * phaseMollifier φ δ (z.2-y) ∂volume
      apply integral_congr_ae
      filter_upwards with y
      simp [smul_eq_mul, mul_comm]
    have hsMollifiedLocal0 := locallyIntegrableOn_spacetimePhaseKernel
      I hI D hD δ (phaseMollifier φ δ)
      (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.1.continuous
      (phaseMollifier_isPhaseTest_and_support φ hφ δ).2.1 s hs
    have hsMollified : LocallyIntegrableOn
        (fun z => spacetimePhaseMollify φ δ s z.1 z.2)
        (I ×ˢ phaseδInterior D δ.1) (volume.prod volume) := by
      apply hsMollifiedLocal0.congr
      filter_upwards with z
      change (∫ y, phaseMollifier φ δ (z.2-y) • s (z.1,y) ∂volume) =
        ∫ y, s (z.1,y) * phaseMollifier φ δ (z.2-y) ∂volume
      apply integral_congr_ae
      filter_upwards with y
      simp [smul_eq_mul, mul_comm]
    have hCommLocal := locallyIntegrableOn_spacetimeCommutator γ hγ
      direction φ hφ δ I hI D hD w hw
    have hForceLocal := locallyIntegrableOn_spacetimeForceCommutator
      U φ hφ δ I hI D hD hLip w hw
    let source : ℝ × GKEK.Phase d → ℝ := fun z =>
      spacetimePhaseMollify φ δ s z.1 z.2 -
        commutator w direction γ φ δ z.1 z.2
    let force : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
      forceCommutator U φ δ w z.1 z.2
    have hSourceLocal : LocallyIntegrableOn source
        (I ×ˢ phaseδInterior D δ.1) (volume.prod volume) := by
      exact hsMollified.sub hCommLocal
    have hPhaseEquation := kineticMollifiedEquation_parabolicPhaseTransfer
      U γ ε hγ hε direction φ hφ δ I hI D hD hLip w s hwMem hs hEq
    have hTime := ordinaryParabolicPairing_timeMollify U γ ε hγ hε direction
      I D (phaseδInterior D δ.1) hInterior.1 hInterior.2.1
      (hLip.mono (Set.image_mono hInterior.2.1))
      (fun z => spacetimePhaseMollify φ δ w z.1 z.2) source force
      (if direction = .forward then 1 else -1) hwMollified hSourceLocal
      hForceLocal (by
        intro a ha haD
        have haI : tsupport a ⊆ I ×ˢ phaseδInterior D δ.1 := haD
        simpa [source, force] using hPhaseEquation a ha haI)
      θ hθ.continuous hθcompact J hJI hshift ψ hψ hψD
    simpa [source, force] using hTime
  constructor
  · intro D hD hLip w₀ hw₀ ν hEq δ' a ha haD
    have hw₀Local : LocallyIntegrableOn w₀ D volume :=
      locallyIntegrableOn_of_locallyMemLpOn volume D hD w₀ hw₀
    have hPair := phaseMollify_ordinaryPhasePairing U γ ε hγ hε direction
      D hD hLip φ hφ δ' w₀ hw₀Local a ha haD
    have hSource := kineticMollifiedEquation_ordinaryRadonSourceTest
      U γ ε direction D φ hφ δ' a ha haD w₀ ν hEq
    calc
      GKEK.OrdinaryPhaseTestPairing direction (phaseδInterior D δ'.1) U γ ε
          (phaseMollify φ δ' w₀) a =
          GKEK.OrdinaryPhaseTestPairing direction D U γ ε w₀
            (phaseMollify φ δ' a) -
            (∫ x, a x * commutator (fun z : ℝ × GKEK.Phase d => w₀ z.2)
              direction γ φ δ' 0 x ∂volume) -
            (if direction = .forward then 1 else -1) *
              ∫ x, inner ℝ (forceCommutator U φ δ'
                (fun z : ℝ × GKEK.Phase d => w₀ z.2) 0 x)
                (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume := hPair
      _ = GKEK.signedRadonPairing ν
            (fun y => ∫ x, a x * phaseMollifier φ δ' (x-y) ∂volume) -
            (∫ x, a x * commutator (fun z : ℝ × GKEK.Phase d => w₀ z.2)
              direction γ φ δ' 0 x ∂volume) -
            (if direction = .forward then 1 else -1) *
              ∫ x, inner ℝ (forceCommutator U φ δ'
                (fun z : ℝ × GKEK.Phase d => w₀ z.2) 0 x)
                (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume := by
          rw [hSource]
  constructor
  · intro D hD hLip w₀ r hw₀ hr hWeak δ' a ha haD
    have hw₀Local : LocallyIntegrableOn w₀ D volume :=
      locallyIntegrableOn_of_locallyMemLpOn volume D hD w₀ hw₀
    have hEq : ∀ ψ, GKEK.IsPhaseTest ψ → tsupport ψ ⊆ D →
        GKEK.OrdinaryPhaseTestPairing direction D U γ ε w₀ ψ =
          ∫ y in D, r y * ψ y ∂volume := by
      intro ψ hψ hψD
      exact hWeak.2.2.2 ψ hψ hψD
    have hPair := phaseMollify_ordinaryPhasePairing U γ ε hγ hε direction
      D hD hLip φ hφ δ' w₀ hw₀Local a ha haD
    have hSource := kineticMollifiedEquation_densitySourceTest
      U γ ε direction D hD φ hφ δ' a w₀ r ha haD hEq
    calc
      GKEK.OrdinaryPhaseTestPairing direction (phaseδInterior D δ'.1) U γ ε
          (phaseMollify φ δ' w₀) a =
          GKEK.OrdinaryPhaseTestPairing direction D U γ ε w₀
            (phaseMollify φ δ' a) -
            (∫ x, a x * commutator (fun z : ℝ × GKEK.Phase d => w₀ z.2)
              direction γ φ δ' 0 x ∂volume) -
            (if direction = .forward then 1 else -1) *
              ∫ x, inner ℝ (forceCommutator U φ δ'
                (fun z : ℝ × GKEK.Phase d => w₀ z.2) 0 x)
                (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume := hPair
      _ = (∫ y in D, r y *
            (∫ x, a x * phaseMollifier φ δ' (x-y) ∂volume) ∂volume) -
            (∫ x, a x * commutator (fun z : ℝ × GKEK.Phase d => w₀ z.2)
              direction γ φ δ' 0 x ∂volume) -
            (if direction = .forward then 1 else -1) *
              ∫ x, inner ℝ (forceCommutator U φ δ'
                (fun z : ℝ × GKEK.Phase d => w₀ z.2) 0 x)
                (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume := by
          rw [hSource]
  · intro D hD hLip w₀ σ hEq hw₀ δ' a ha haD
    have hw₀Local : LocallyIntegrableOn w₀ D volume :=
      locallyIntegrableOn_of_locallyMemLpOn volume D hD w₀ hw₀
    have hPair := phaseMollify_ordinaryPhasePairing U γ ε hγ hε direction
      D hD hLip φ hφ δ' w₀ hw₀Local a ha haD
    have hSource := kineticMollifiedEquation_weightedSourceTest
      U γ ε hγ hε direction D hD hLip φ hφ δ' a ha haD w₀ σ hEq
    calc
      GKEK.OrdinaryPhaseTestPairing direction (phaseδInterior D δ'.1) U γ ε
          (phaseMollify φ δ' w₀) a =
          GKEK.OrdinaryPhaseTestPairing direction D U γ ε w₀
            (phaseMollify φ δ' a) -
            (∫ x, a x * commutator (fun z : ℝ × GKEK.Phase d => w₀ z.2)
              direction γ φ δ' 0 x ∂volume) -
            (if direction = .forward then 1 else -1) *
              ∫ x, inner ℝ (forceCommutator U φ δ'
                (fun z : ℝ × GKEK.Phase d => w₀ z.2) 0 x)
                (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume := hPair
      _ = GKEK.signedRadonPairing σ
            (fun y => (GKEK.gibbsDensity U ε y)⁻¹ *
              ∫ x, a x * phaseMollifier φ δ' (x-y) ∂volume) -
            (∫ x, a x * commutator (fun z : ℝ × GKEK.Phase d => w₀ z.2)
              direction γ φ δ' 0 x ∂volume) -
            (if direction = .forward then 1 else -1) *
              ∫ x, inner ℝ (forceCommutator U φ δ'
                (fun z : ℝ × GKEK.Phase d => w₀ z.2) 0 x)
                (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume := by
          rw [hSource]

end GKEK.Internal.Cauchy

end
