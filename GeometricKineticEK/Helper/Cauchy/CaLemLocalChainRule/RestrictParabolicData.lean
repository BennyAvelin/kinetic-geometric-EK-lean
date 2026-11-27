/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.ParabolicOperatorBounds

/-!
# Restriction of local parabolic data
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

namespace GKEK.Internal.Cauchy

private theorem cauchyLocalChainSetIntegralEqOfZeroOff
    {α : Type*} [MeasurableSpace α] (μ : Measure α) {s t K : Set α}
    {f : α → ℝ} (hKs : K ⊆ s) (hKt : K ⊆ t)
    (hzero : ∀ x, x ∉ K → f x = 0) :
    (∫ x in s, f x ∂μ) = ∫ x in t, f x ∂μ := by
  have hs : (∫ x in s, f x ∂μ) = ∫ x in K, f x ∂μ := by
    calc
      (∫ x in s, f x ∂μ) = ∫ x, f x ∂(μ.restrict s) := rfl
      _ = ∫ x in K, f x ∂(μ.restrict s) :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero
          (μ := μ.restrict s) hzero).symm
      _ = ∫ x in K, f x ∂μ := by
        rw [Measure.restrict_restrict_of_subset hKs]
  have ht : (∫ x in t, f x ∂μ) = ∫ x in K, f x ∂μ := by
    calc
      (∫ x in t, f x ∂μ) = ∫ x, f x ∂(μ.restrict t) := rfl
      _ = ∫ x in K, f x ∂(μ.restrict t) :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero
          (μ := μ.restrict t) hzero).symm
      _ = ∫ x in K, f x ∂μ := by
        rw [Measure.restrict_restrict_of_subset hKt]
  exact hs.trans ht.symm

private theorem cauchySpacetimeMomentumPartialZeroOutside
    {d : ℕ} (ψ : ℝ × Phase d → ℝ) (i : Fin d) (z : ℝ × Phase d)
    (hz : z ∉ tsupport ψ) : spacetimeMomentumPartial ψ i z = 0 := by
  let f : Pos d → ℝ := fun p => ψ (z.1, Phase.mk z.2.q p)
  have hphaseCD : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk z.2.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hphaseCont : Continuous (fun p : Pos d => Phase.mk z.2.q p) :=
    hphaseCD.continuous
  have hcont : Continuous (fun p : Pos d => (z.1, Phase.mk z.2.q p)) :=
    continuous_const.prodMk hphaseCont
  have hsupport : tsupport f ⊆
      (fun p : Pos d => (z.1, Phase.mk z.2.q p)) ⁻¹' tsupport ψ :=
    tsupport_comp_subset_preimage ψ hcont
  have hphase : Phase.mk z.2.q z.2.p = z.2 := by
    apply WithLp.ofLp_injective
    rfl
  have hp : z.2.p ∉ tsupport f := by
    intro hp
    have hz' := hsupport hp
    change (z.1, Phase.mk z.2.q z.2.p) ∈ tsupport ψ at hz'
    apply hz
    simpa only [hphase] using hz'
  change fderiv ℝ f z.2.p (EuclideanSpace.single i 1) = 0
  rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hp]
  simp

/-- A step in the proof of Lemma (ca:lem:local-chain-rule); local ordinary parabolic data and its
specified weak momentum gradient restrict to an open subdomain. -/
theorem local_chain_restrict_parabolic_data {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (direction : KineticOperatorDirection) (D V : Set (ℝ × Phase d))
    (hV : IsOpen V) (hVD : V ⊆ D)
    (hUloc : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U)
    (u s : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hEq : ∀ ψ, IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D →
      OrdinaryParabolicTestPairing direction D U γ ε u ψ =
        ∫ z in D, s z * ψ z ∂(volume.prod volume))
    (hG : HasWeakMomentumGradientSpacetimeOn D u G) :
    (∀ ψ, IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ V →
      OrdinaryParabolicTestPairing direction V U γ ε u ψ =
        ∫ z in V, s z * ψ z ∂(volume.prod volume)) ∧
      HasWeakMomentumGradientSpacetimeOn V u G := by
  have hData := weightedTestsEquivalenceParabolicOperatorData
    U γ ε hγ hε D hG.1 hUloc direction
  refine ⟨?_, ?_⟩
  · intro ψ hψ hψV
    have hψD : tsupport ψ ⊆ D := hψV.trans hVD
    have hEqD := hEq ψ hψ hψD
    have hTestData := hData ψ hψ hψD
    have hOpSupport : tsupport
        (fun z => -dT ψ z - spacetimeLebesgueAdjointFor direction U γ ε ψ z) ⊆
          tsupport ψ := by
      simpa only [] using hTestData.2.2.2.1
    have hOzero : ∀ z, z ∉ tsupport ψ →
        (-dT ψ z - spacetimeLebesgueAdjointFor direction U γ ε ψ z) = 0 := by
      intro z hz
      have hzOp : z ∉ tsupport
          (fun y => -dT ψ y - spacetimeLebesgueAdjointFor direction U γ ε ψ y) := by
        intro hzOp
        exact hz (hOpSupport hzOp)
      exact image_eq_zero_of_notMem_tsupport
        (f := fun y => -dT ψ y - spacetimeLebesgueAdjointFor direction U γ ε ψ y) hzOp
    have hOperatorRestrict := cauchyLocalChainSetIntegralEqOfZeroOff
      (μ := volume.prod volume)
      (f := fun z => u z *
        (-dT ψ z - spacetimeLebesgueAdjointFor direction U γ ε ψ z))
      hψV hψD (fun z hz => by
        have hzO := hOzero z hz
        rw [hzO, mul_zero])
    have hSourceRestrict := cauchyLocalChainSetIntegralEqOfZeroOff
      (μ := volume.prod volume) (f := fun z => s z * ψ z)
      hψV hψD (fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport (f := ψ) hz, mul_zero])
    calc
      OrdinaryParabolicTestPairing direction V U γ ε u ψ =
          ∫ z in V, u z *
            (-dT ψ z - spacetimeLebesgueAdjointFor direction U γ ε ψ z)
              ∂(volume.prod volume) := rfl
      _ = ∫ z in D, u z *
          (-dT ψ z - spacetimeLebesgueAdjointFor direction U γ ε ψ z)
            ∂(volume.prod volume) := hOperatorRestrict
      _ = OrdinaryParabolicTestPairing direction D U γ ε u ψ := rfl
      _ = ∫ z in D, s z * ψ z ∂(volume.prod volume) := hEqD
      _ = ∫ z in V, s z * ψ z ∂(volume.prod volume) := hSourceRestrict.symm
  · rcases hG with ⟨_, hGmeas, huLoc, hGLoc, hWeak⟩
    refine ⟨hV, ?_, ?_, ?_, ?_⟩
    · exact hGmeas.mono_measure (Measure.restrict_mono_set volume hVD)
    · intro K hK hKV
      exact huLoc K hK (hKV.trans hVD)
    · intro K hK hKV
      exact hGLoc K hK (hKV.trans hVD)
    · intro ψ hψ hψV i
      have hψzero : ∀ z, z ∉ tsupport ψ → ψ z = 0 := fun z hz =>
        image_eq_zero_of_notMem_tsupport (f := ψ) hz
      have hPartialRestrict := cauchyLocalChainSetIntegralEqOfZeroOff
        (μ := volume) (f := fun z => u z * spacetimeMomentumPartial ψ i z)
        hψV (hψV.trans hVD) (fun z hz => by
          rw [cauchySpacetimeMomentumPartialZeroOutside ψ i z hz, mul_zero])
      have hGradientRestrict := cauchyLocalChainSetIntegralEqOfZeroOff
        (μ := volume) (f := fun z => G z i * ψ z)
        hψV (hψV.trans hVD) (fun z hz => by
          rw [hψzero z hz, mul_zero])
      have hWeakD := hWeak ψ hψ (hψV.trans hVD) i
      calc
        (∫ z in V, u z * spacetimeMomentumPartial ψ i z ∂volume) =
            ∫ z in D, u z * spacetimeMomentumPartial ψ i z ∂volume :=
          hPartialRestrict
        _ = -∫ z in D, G z i * ψ z ∂volume := hWeakD
        _ = -∫ z in V, G z i * ψ z ∂volume := by rw [hGradientRestrict.symm]

end GKEK.Internal.Cauchy
