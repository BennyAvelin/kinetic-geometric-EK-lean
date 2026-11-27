/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRule

/-! # Stationary renormalization in the cusp comparison slab -/

@[expose] public section

open MeasureTheory Set Topology
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cusp

private theorem cuspRenormalizationSetIntegralEqOfZeroOff
    {α : Type*} [MeasurableSpace α] (μ : Measure α) {s t K : Set α}
    {g : α → ℝ} (hKs : K ⊆ s) (hKt : K ⊆ t)
    (hzero : ∀ x, x ∉ K → g x = 0) :
    (∫ x in s, g x ∂μ) = ∫ x in t, g x ∂μ := by
  have hs : (∫ x in s, g x ∂μ) = ∫ x in K, g x ∂μ := by
    calc
      (∫ x in s, g x ∂μ) = ∫ x, g x ∂(μ.restrict s) := rfl
      _ = ∫ x in K, g x ∂(μ.restrict s) :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero
          (μ := μ.restrict s) hzero).symm
      _ = ∫ x in K, g x ∂μ := by rw [Measure.restrict_restrict_of_subset hKs]
  have ht : (∫ x in t, g x ∂μ) = ∫ x in K, g x ∂μ := by
    calc
      (∫ x in t, g x ∂μ) = ∫ x, g x ∂(μ.restrict t) := rfl
      _ = ∫ x in K, g x ∂(μ.restrict t) :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero
          (μ := μ.restrict t) hzero).symm
      _ = ∫ x in K, g x ∂μ := by rw [Measure.restrict_restrict_of_subset hKt]
  exact hs.trans ht.symm

private theorem cuspRenormalizationPhasePartialZeroOutside {d : ℕ}
    (φ : Phase d → ℝ) (i : Fin d) (x : Phase d)
    (hx : x ∉ tsupport φ) : GKEK.phaseMomentumPartial φ i x = 0 := by
  let m : Pos d → Phase d := fun p => Phase.mk x.q p
  let f : Pos d → ℝ := fun p => φ (m p)
  have hmCD : ContDiff ℝ ∞ m := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (x.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hm : Continuous m := hmCD.continuous
  have hsupport : tsupport f ⊆ m ⁻¹' tsupport φ :=
    tsupport_comp_subset_preimage φ hm
  have hxphase : Phase.mk x.q x.p = x := by
    apply WithLp.ofLp_injective
    rfl
  have hpx : x.p ∉ tsupport f := by
    intro hpx
    have hpre : m x.p ∈ tsupport φ := hsupport hpx
    exact hx (by simpa only [m, hxphase] using hpre)
  change fderiv ℝ f x.p (EuclideanSpace.single i 1) = 0
  rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hpx]
  simp

/-- Equation (sh:eq:renormalization); stationary kinetic renormalization on the positive-momentum
comparison slab. -/
theorem cuspStationaryRenormalization {d : ℕ} (U : Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (D V : Set (Phase d)) (hD : IsOpen D) (_hV : IsOpen V)
    (hclosure : closure D ⊆ V) (_hcompact : IsCompact (closure D))
    (z f : Phase d → ℝ) (G : Phase d → Pos d)
    (hgrad : GKEK.HasWeakMomentumGradientOn V z G) (hcont : ContinuousOn z V)
    (hbounded : ∃ M, ∀ x ∈ closure D, |z x| ≤ M)
    (hsource : GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε z (-f))
    (hf : GKEK.LocallyMemLpOn volume D f)
    (_hfnn : ∀ᵐ x ∂(volume.restrict D), 0 ≤ f x)
    (B : ℝ → ℝ) (hB : ContDiff ℝ 2 B)
    (_hB' : ∃ C, ∀ x ∈ closure D, ‖deriv B (z x)‖ ≤ C)
    (_hB'' : ∃ C, ∀ x ∈ closure D, ‖deriv (deriv B) (z x)‖ ≤ C) :
    ContinuousOn (fun x => B (z x)) V ∧
      GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε (fun x => B (z x))
        (fun x => -(deriv B (z x) * f x +
          γ * ε * deriv (deriv B) (z x) * ‖G x‖ ^ 2)) := by
  have hDV : D ⊆ V := subset_trans subset_closure hclosure
  have hBcont : ContinuousOn (fun x => B (z x)) V :=
    hB.continuous.comp_continuousOn hcont
  obtain ⟨M, hM⟩ := hbounded
  have hgradD : GKEK.HasWeakMomentumGradientOn D z G := by
    refine ⟨hD, ?_, ?_, ?_, ?_⟩
    · exact hgrad.2.1.mono_measure (Measure.restrict_mono_set volume hDV)
    · intro K hK hKD
      exact hgrad.2.2.1 K hK (hKD.trans hDV)
    · intro K hK hKD
      exact hgrad.2.2.2.1 K hK (hKD.trans hDV)
    · intro φ hφ hφD i
      have hφV : tsupport φ ⊆ V := hφD.trans hDV
      have hweak := hgrad.2.2.2.2 φ hφ hφV i
      have hK : IsCompact (tsupport φ) := hφ.2
      have hleft := cuspRenormalizationSetIntegralEqOfZeroOff volume hφD hφV
        (g := fun x => z x * GKEK.phaseMomentumPartial φ i x)
        (fun x hx => by rw [cuspRenormalizationPhasePartialZeroOutside φ i x hx, mul_zero])
      have hright := cuspRenormalizationSetIntegralEqOfZeroOff volume hφD hφV
        (g := fun x => G x i * φ x)
        (fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport (f := φ) hx, mul_zero])
      calc
        (∫ x in D, z x * GKEK.phaseMomentumPartial φ i x ∂volume) =
            ∫ x in V, z x * GKEK.phaseMomentumPartial φ i x ∂volume := hleft
        _ = -∫ x in V, G x i * φ x ∂volume := hweak
        _ = -∫ x in D, G x i * φ x ∂volume := by rw [hright]
  have hzBound : GKEK.LocallyEssentiallyBoundedOn volume D z := by
    intro K hK hKD
    have hzK : MemLp z 2 (volume.restrict K) :=
      hgrad.2.2.1 K hK (hKD.trans hDV)
    have hboundK : ∀ᵐ x ∂(volume.restrict K), ‖z x‖ ≤ M := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      simpa only [Real.norm_eq_abs] using hM x (subset_closure (hKD hx))
    simpa [GKEK.EssentiallyBoundedOn] using
      memLp_top_of_bound hzK.aestronglyMeasurable M hboundK
  have hfneg : GKEK.LocallyMemLpOn volume D (fun x => -f x) := by
    intro K hK hKD
    change MemLp (-f) 2 (volume.restrict K)
    exact (hf K hK hKD).neg
  have hUloc : LocallyLipschitzOn (GKEK.projQ D) U := by
    apply hUlip.locallyLipschitzOn.mono
    exact Set.subset_univ _
  have hsourcePairing : ∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ D →
      GKEK.OrdinaryPhaseTestPairing .forward D U γ ε z φ =
        ∫ x in D, (-f x) * φ x ∂volume := by
    intro φ hφ hφD
    simpa [GKEK.OrdinaryPhaseTestPairing] using hsource.2.2.2 φ hφ hφD
  have hchain :=
    (GKEK.Internal.Cauchy.localChainRule U γ ε hγ hε .forward B hB).2
      D hD hUloc z (-f) G hzBound hfneg hgradD hsourcePairing
  have hrenorm := GKEK.Internal.Cauchy.local_chain_renormalized_locallyIntegrable
    volume D hD z (-f) G hzBound hfneg hgradD.2.2.2.1 B hB
  let Q : Phase d → ℝ := fun x =>
    -(deriv B (z x) * f x + γ * ε * deriv (deriv B) (z x) * ‖G x‖ ^ 2)
  have hQloc : LocallyIntegrableOn Q D volume := by
    have hsum := hrenorm.2.1.add (hrenorm.2.2.smul (-(γ * ε)))
    convert hsum using 1
    ext x
    dsimp [Q]
    ring
  refine ⟨hBcont, hD, hrenorm.1, hQloc, ?_⟩
  intro φ hφ hφD
  have hpair := hchain.1 φ hφ hφD
  change GKEK.OrdinaryPhaseTestPairing .forward D U γ ε (fun x => B (z x)) φ =
    ∫ x in D, Q x * φ x ∂volume
  calc
    GKEK.OrdinaryPhaseTestPairing .forward D U γ ε (fun x => B (z x)) φ =
        ∫ x in D,
          (deriv B (z x) * (-f x) -
            γ * ε * deriv (deriv B) (z x) * ‖G x‖ ^ 2) * φ x ∂volume := hpair
    _ = ∫ x in D, Q x * φ x ∂volume := by
      apply setIntegral_congr_fun hD.measurableSet
      intro x hx
      dsimp [Q]
      ring

end GKEK.Internal.Cusp

end
