/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRule.CompactGibbsDensity
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRule.RenormalizedIntegrability
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRule.RestrictParabolicData
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRule.SplitTest
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRule.WeightedPairingSum
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRule.WeightedProduct
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.ParabolicOperatorBounds

/-! # The weighted local chain rule on an open spacetime set -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cauchy

private theorem localChainWeightedOnOpen_setIntegral_eq_of_zero_off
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
      _ = ∫ x in K, f x ∂μ := by rw [Measure.restrict_restrict_of_subset hKs]
  have ht : (∫ x in t, f x ∂μ) = ∫ x in K, f x ∂μ := by
    calc
      (∫ x in t, f x ∂μ) = ∫ x, f x ∂(μ.restrict t) := rfl
      _ = ∫ x in K, f x ∂(μ.restrict t) :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero
          (μ := μ.restrict t) hzero).symm
      _ = ∫ x in K, f x ∂μ := by rw [Measure.restrict_restrict_of_subset hKt]
  exact hs.trans ht.symm

private theorem localChainWeightedOnOpen_integrableOn_test_mul {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (D : Set (ℝ × Phase d))
    (hUloc : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U)
    (f : ℝ × Phase d → ℝ)
    (hf : LocallyIntegrableOn f D (volume.prod volume))
    (ψ : ℝ × Phase d → ℝ) (hψ : IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ D) :
    IntegrableOn (fun z => f z * ψ z) D (volume.prod (gibbs U ε)) := by
  classical
  let K : Set (ℝ × Phase d) := tsupport ψ
  let μ : Measure (ℝ × Phase d) := volume.prod volume
  let μG : Measure (ℝ × Phase d) := volume.prod (gibbs U ε)
  let μK : Measure (ℝ × Phase d) := μ.restrict K
  let ρ : ℝ × Phase d → ℝ≥0∞ := fun z => ENNReal.ofReal (gibbsDensity U ε z.2)
  have hK : IsCompact K := hψ.2
  have hKD : K ⊆ D := hψD
  have hU : ContinuousOn U (Phase.q '' (Prod.snd '' K)) := by
    apply hUloc.continuousOn.mono
    exact Set.image_mono (Set.image_mono hKD)
  have hDensity := local_chain_compact_gibbs_density U ε hε K hK hU
  have hρmeas : AEMeasurable ρ μK := by
    simpa only [μK, μ, ρ] using hDensity.1
  have hρmeasure : μG.restrict K = μK.withDensity ρ := by
    simpa only [μG, μK, μ, ρ] using hDensity.2
  have hρfinite : ∀ᵐ z ∂μK, ρ z < ⊤ := by
    filter_upwards with z
    exact ENNReal.ofReal_lt_top
  have hq : Continuous (Phase.q : Phase d → Pos d) :=
    WithLp.continuous_fst 2 (Pos d) (Pos d)
  have hp : Continuous (Phase.p : Phase d → Pos d) :=
    WithLp.continuous_snd 2 (Pos d) (Pos d)
  have hUcomp : ContinuousOn (fun x : Phase d => U x.q) (Prod.snd '' K) := by
    apply hU.comp hq.continuousOn
    intro x hx
    exact ⟨x, hx, rfl⟩
  have hkin : ContinuousOn (fun x : Phase d => ‖x.p‖ ^ 2 / 2) (Prod.snd '' K) :=
    ((((continuous_norm.comp hp).pow 2).div_const 2).continuousOn)
  have hham : ContinuousOn (ham U) (Prod.snd '' K) := by
    convert hUcomp.add hkin using 1
    ext x
    rfl
  have hρphase : ContinuousOn (gibbsDensity U ε) (Prod.snd '' K) := by
    change ContinuousOn
      (fun x : Phase d => Real.exp (-(U x.q + ‖x.p‖ ^ 2 / 2) / ε)) (Prod.snd '' K)
    exact Real.continuous_exp.comp_continuousOn (hham.neg.div_const ε)
  have hρreal : ContinuousOn (fun z : ℝ × Phase d => gibbsDensity U ε z.2) K :=
    hρphase.comp continuous_snd.continuousOn (fun z hz => ⟨z, hz, rfl⟩)
  obtain ⟨Cρ₀, hCρ₀⟩ := hK.exists_bound_of_continuousOn hρreal
  let Cρ : ℝ := max Cρ₀ 0
  have hCρ : 0 ≤ Cρ := le_max_right _ _
  have hρbound : ∀ᵐ z ∂μK, ‖(ρ z).toReal‖ ≤ Cρ := by
    apply ae_restrict_of_forall_mem hK.measurableSet
    intro z hz
    have hpos : 0 < gibbsDensity U ε z.2 := by
      simp [gibbsDensity, Real.exp_pos]
    calc
      ‖(ρ z).toReal‖ = gibbsDensity U ε z.2 := by
        simp [ρ, Real.norm_eq_abs, abs_of_pos hpos, ENNReal.toReal_ofReal hpos.le]
      _ ≤ Cρ₀ := by simpa [Real.norm_eq_abs, abs_of_pos hpos] using hCρ₀ z hz
      _ ≤ Cρ := le_max_left _ _
  have hψboundAux := hK.exists_bound_of_continuousOn hψ.1.continuous.continuousOn
  obtain ⟨Bψ, hBψ⟩ := hψboundAux
  have hψAEM : AEStronglyMeasurable ψ μK :=
    hψ.1.continuous.measurable.aestronglyMeasurable.mono_measure
      (Measure.restrict_le_self : μK ≤ μ)
  have hψbound : ∀ᵐ z ∂μK, ‖ψ z‖ ≤ Bψ := by
    apply (ae_restrict_iff' hK.measurableSet).2
    exact Filter.Eventually.of_forall (fun z hz => hBψ z hz)
  have hfK : Integrable f μK := by
    change Integrable f (μ.restrict K)
    exact (hf.integrableOn_compact_subset hKD hK).integrable
  have hfg : Integrable (fun z => f z * ψ z) μK := hfK.mul_bdd hψAEM hψbound
  have hρstrong : AEStronglyMeasurable (fun z => (ρ z).toReal) μK :=
    hρmeas.ennreal_toReal.aestronglyMeasurable
  have hρmul : Integrable (fun z => (ρ z).toReal * (f z * ψ z)) μK := by
    simpa only [mul_comm] using hfg.mul_bdd hρstrong hρbound
  have hwithDensity : Integrable (fun z => f z * ψ z) (μK.withDensity ρ) := by
    rw [integrable_withDensity_iff_integrable_smul₀' hρmeas hρfinite]
    simpa only [smul_eq_mul] using hρmul
  have hKint : IntegrableOn (fun z => f z * ψ z) K μG := by
    change Integrable (fun z => f z * ψ z) (μG.restrict K)
    rw [hρmeasure]
    exact hwithDensity
  have hsupport : Function.support (fun z => f z * ψ z) ⊆ K := by
    intro z hz
    have hψz : ψ z ≠ 0 := by
      intro hzψ
      apply hz
      simp [hzψ]
    exact subset_tsupport ψ hψz
  have hglobal : Integrable (fun z => f z * ψ z) μG :=
    (integrableOn_iff_integrable_of_support_subset hsupport).mp hKint
  exact hglobal.integrableOn

/-- A step in the proof of Lemma (ca:lem:local-chain-rule): the weighted parabolic chain rule holds
on every open spacetime set. -/
theorem local_chain_weighted_on_open {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (direction : KineticOperatorDirection) (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U)
    (u s : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hEq : ∀ ψ, IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D →
      OrdinaryParabolicTestPairing direction D U γ ε u ψ =
        ∫ z in D, s z * ψ z ∂(volume.prod volume))
    (hbounded : LocallyEssentiallyBoundedOn (volume.prod volume) D u)
    (hs : LocallyMemLpOn (volume.prod volume) D s)
    (hG : HasWeakMomentumGradientSpacetimeOn D u G)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (ψ : ℝ × Phase d → ℝ) (hψ : IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ D) :
    GibbsWeightedParabolicTestPairing direction D U γ ε (fun z => β (u z)) ψ =
      ∫ z in D,
        (deriv β (u z) * s z - γ * ε * deriv (deriv β) (u z) * ‖G z‖ ^ 2) * ψ z
          ∂(volume.prod (gibbs U ε)) := by
  classical
  let F : ℝ × Phase d → ℝ := fun z =>
    deriv β (u z) * s z - γ * ε * deriv (deriv β) (u z) * ‖G z‖ ^ 2
  obtain ⟨N, I, V, ψi, hpieces, hsum⟩ := local_chain_split_test D hD ψ hψ hψD
  have hGmem : LocallyMemLpOn (volume.prod volume) D G := by
    simpa only [Measure.volume_eq_prod] using hG.2.2.2.1
  have hrenorm := local_chain_renormalized_locallyIntegrable
    (μ := volume.prod volume) (D := D) hD u s G hbounded hs hGmem β hβ
  have hFloc : LocallyIntegrableOn F D (volume.prod volume) := by
    have henergy := hrenorm.2.2.smul (γ * ε)
    have henergy' : LocallyIntegrableOn
        (fun z => (γ * ε) * (deriv (deriv β) (u z) * ‖G z‖ ^ 2))
        D (volume.prod volume) := by
      convert henergy using 1
    have hsourceEnergy : LocallyIntegrableOn
        (fun z => deriv β (u z) * s z - (γ * ε) *
          (deriv (deriv β) (u z) * ‖G z‖ ^ 2)) D (volume.prod volume) :=
      hrenorm.2.1.sub henergy'
    convert hsourceEnergy using 1
    ext z
    dsimp [F]
    ring
  have hpairSum := local_chain_weighted_pairing_sum U γ ε hγ hε direction D hD hUloc
    (fun z => β (u z)) hrenorm.1 ψi (by
      intro i
      rcases hpieces i with ⟨_, _, hIVD, hψi, hψiIV⟩
      exact ⟨hψi, hψiIV.trans hIVD⟩)
  have htermInt : ∀ i, IntegrableOn (fun z => F z * ψi i z) D
      (volume.prod (gibbs U ε)) := by
    intro i
    rcases hpieces i with ⟨_, _, hIVD, hψi, hψiIV⟩
    exact localChainWeightedOnOpen_integrableOn_test_mul U ε hε D hUloc F hFloc
      (ψi i) hψi (hψiIV.trans hIVD)
  have hbox : ∀ i,
      GibbsWeightedParabolicTestPairing direction D U γ ε (fun z => β (u z)) (ψi i) =
        ∫ z in D, F z * ψi i z ∂(volume.prod (gibbs U ε)) := by
    intro i
    rcases hpieces i with ⟨hIopen, hVopen, hIVD, hψi, hψiIV⟩
    by_cases hIempty : I i = ∅
    · have hψzero : ∀ z, ψi i z = 0 := by
        intro z
        apply image_eq_zero_of_notMem_tsupport
        intro hz
        have hzbox := hψiIV hz
        simp [hIempty] at hzbox
      have hleft :
          GibbsWeightedParabolicTestPairing direction D U γ ε (fun z => β (u z))
              (ψi i) = 0 := by
        cases direction <;>
          simp [GibbsWeightedParabolicTestPairing, hψzero, dT,
            gibbsAdjointTestOperator, generator, adjOp, gradQ, gradP, lapP]
      rw [hleft]
      simp [hψzero]
    · have hIne : (I i).Nonempty := Set.nonempty_iff_ne_empty.mpr hIempty
      obtain ⟨t, ht⟩ := hIne
      have hVproj : V i ⊆ Prod.snd '' D := by
        intro x hx
        exact ⟨(t, x), hIVD ⟨ht, hx⟩, rfl⟩
      have hQproj : projQ (V i) ⊆ Phase.q '' (Prod.snd '' D) := by
        rintro q ⟨x, hx, rfl⟩
        exact ⟨x, hVproj hx, rfl⟩
      have hUlocV : LocallyLipschitzOn (projQ (V i)) U := by
        change LocallyLipschitzOn (Phase.q '' V i) U
        exact hUloc.mono hQproj
      let W : Set (ℝ × Phase d) := I i ×ˢ V i
      have hWopen : IsOpen W := hIopen.prod hVopen
      have hWD : W ⊆ D := hIVD
      have hrestricted := local_chain_restrict_parabolic_data U γ ε hγ hε direction
        D W hWopen hWD hUloc u s G hEq hG
      have hboundedW : LocallyEssentiallyBoundedOn (volume.prod volume) W u := by
        intro K hK hKW
        exact hbounded K hK (hKW.trans hWD)
      have hsW : LocallyMemLpOn (volume.prod volume) W s := by
        intro K hK hKW
        exact hs K hK (hKW.trans hWD)
      have hproduct := local_chain_weighted_product U γ ε hγ hε direction
        (I i) (V i) hIopen hVopen hUlocV u s G hrestricted.1 hboundedW hsW
        hrestricted.2 φ hφ β hβ (ψi i) hψi hψiIV
      have hK : IsCompact (tsupport (ψi i)) := hψi.2
      have hKW : tsupport (ψi i) ⊆ W := hψiIV
      have hKD : tsupport (ψi i) ⊆ D := hKW.trans hWD
      have htestData := weightedTestsEquivalenceParabolicOperatorData U γ ε hγ hε
        D hD hUloc direction (ψi i) hψi hKD
      have hoperatorSupport : tsupport
          (fun z => -dT (ψi i) z -
            gibbsAdjointTestOperator direction U γ ε (ψi i) z) ⊆ tsupport (ψi i) :=
        htestData.2.2.1
      have hpairRestrict :
          GibbsWeightedParabolicTestPairing direction D U γ ε
              (fun z => β (u z)) (ψi i) =
            GibbsWeightedParabolicTestPairing direction W U γ ε
              (fun z => β (u z)) (ψi i) := by
        unfold GibbsWeightedParabolicTestPairing
        apply localChainWeightedOnOpen_setIntegral_eq_of_zero_off
          (μ := volume.prod (gibbs U ε)) hKD hKW
        intro z hz
        have hzOp : z ∉ tsupport
            (fun y => -dT (ψi i) y -
              gibbsAdjointTestOperator direction U γ ε (ψi i) y) := by
          intro hzOp
          exact hz (hoperatorSupport hzOp)
        rw [image_eq_zero_of_notMem_tsupport hzOp, mul_zero]
      have hsourceRestrict :
          (∫ z in W, F z * ψi i z ∂(volume.prod (gibbs U ε))) =
          ∫ z in D, F z * ψi i z ∂(volume.prod (gibbs U ε)) := by
        apply localChainWeightedOnOpen_setIntegral_eq_of_zero_off
          (μ := volume.prod (gibbs U ε)) hKW hKD
        intro z hz
        rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
      calc
        GibbsWeightedParabolicTestPairing direction D U γ ε
            (fun z => β (u z)) (ψi i) =
            GibbsWeightedParabolicTestPairing direction W U γ ε
              (fun z => β (u z)) (ψi i) := hpairRestrict
        _ = ∫ z in W, F z * ψi i z ∂(volume.prod (gibbs U ε)) := by
          simpa only [F] using hproduct
        _ = ∫ z in D, F z * ψi i z ∂(volume.prod (gibbs U ε)) := hsourceRestrict
  calc
    GibbsWeightedParabolicTestPairing direction D U γ ε (fun z => β (u z)) ψ =
        ∑ i, GibbsWeightedParabolicTestPairing direction D U γ ε
          (fun z => β (u z)) (ψi i) := by
      rw [hsum]
      exact hpairSum
    _ = ∑ i, ∫ z in D, F z * ψi i z ∂(volume.prod (gibbs U ε)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hbox i
    _ = ∫ z in D, ∑ i, F z * ψi i z ∂(volume.prod (gibbs U ε)) := by
      symm
      rw [integral_finsetSum Finset.univ (fun i hi => htermInt i)]
    _ = ∫ z in D, F z * (∑ i, ψi i z) ∂(volume.prod (gibbs U ε)) := by
      congr 1
      funext z
      rw [Finset.mul_sum]
    _ = ∫ z in D, F z * ψ z ∂(volume.prod (gibbs U ε)) := by
      congr 1
      funext z
      rw [hsum]

end GKEK.Internal.Cauchy

end
