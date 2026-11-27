/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRule.CompactGibbsDensity
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.ParabolicOperatorBounds

/-!
# Finite sums in the Gibbs weighted parabolic pairing
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal Laplacian

namespace GKEK.Internal.Cauchy

private theorem localChainWeightedPairingSum_laplacian_finset
    {ι : Type*} {d : ℕ} (s : Finset ι)
    (F : ι → Pos d → ℝ) (hF : ∀ i, ContDiff ℝ ∞ (F i)) (x : Pos d) :
    Δ (fun p => ∑ i ∈ s, F i p) x = ∑ i ∈ s, Δ (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have hsum : ContDiff ℝ ∞ (fun p : Pos d => ∑ j ∈ s, F j p) :=
        ContDiff.sum fun j hj => hF j
      have hi2 : ContDiffAt ℝ 2 (F i) x :=
        ((hF i).of_le (by norm_num)).contDiffAt
      have hs2 : ContDiffAt ℝ 2 (fun p : Pos d => ∑ j ∈ s, F j p) x :=
        (hsum.of_le (by norm_num)).contDiffAt
      calc
        Δ (fun p => ∑ j ∈ insert i s, F j p) x =
            Δ (F i + fun p => ∑ j ∈ s, F j p) x := by
              have hfun : (fun p => ∑ j ∈ insert i s, F j p) =
                  F i + fun p => ∑ j ∈ s, F j p := by
                funext p
                simp [Finset.sum_insert, hi]
              rw [hfun]
        _ = Δ (F i) x + Δ (fun p : Pos d => ∑ j ∈ s, F j p) x :=
          hi2.laplacian_add hs2
        _ = ∑ j ∈ insert i s, Δ (F j) x := by
          rw [ih]
          simp [Finset.sum_insert, hi]

private theorem localChainWeightedPairingSum_dT_sum {d N : ℕ}
    (ψ : Fin N → ℝ × Phase d → ℝ) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (z : ℝ × Phase d) :
    dT (fun z => ∑ i, ψ i z) z = ∑ i, dT (ψ i) z := by
  change deriv (fun t : ℝ => ∑ i, ψ i (t, z.2)) z.1 = _
  rw [deriv_fun_sum]
  · rfl
  · intro i hi
    exact ((hψ i).comp (by fun_prop)).differentiable (by norm_num) z.1

private theorem localChainWeightedPairingSum_gradQ_sum {d N : ℕ}
    (ψ : Fin N → ℝ × Phase d → ℝ) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (z : ℝ × Phase d) :
    gradQ (fun z => ∑ i, ψ i z) z = ∑ i, gradQ (ψ i) z := by
  change gradient (fun q : Pos d => ∑ i, ψ i (z.1, Phase.mk q z.2.p)) z.2.q = _
  have hphase : ContDiff ℝ ∞ (fun q : Pos d => Phase.mk q z.2.p) := by
    change ContDiff ℝ ∞ (fun q => WithLp.toLp 2 (q, z.2.p))
    exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
  have hmap : ContDiff ℝ ∞ (fun q : Pos d => (z.1, Phase.mk q z.2.p)) :=
    contDiff_const.prodMk hphase
  apply (InnerProductSpace.toDual ℝ (Pos d)).injective
  simp only [gradQ, toDual_gradient, map_sum]
  rw [fderiv_fun_sum]
  intro i hi
  exact (((hψ i).comp hmap).differentiable (by norm_num)) z.2.q

private theorem localChainWeightedPairingSum_gradP_sum {d N : ℕ}
    (ψ : Fin N → ℝ × Phase d → ℝ) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (z : ℝ × Phase d) :
    gradP (fun z => ∑ i, ψ i z) z = ∑ i, gradP (ψ i) z := by
  change gradient (fun p : Pos d => ∑ i, ψ i (z.1, Phase.mk z.2.q p)) z.2.p = _
  have hphase : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk z.2.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hmap : ContDiff ℝ ∞ (fun p : Pos d => (z.1, Phase.mk z.2.q p)) :=
    contDiff_const.prodMk hphase
  apply (InnerProductSpace.toDual ℝ (Pos d)).injective
  simp only [gradP, toDual_gradient, map_sum]
  rw [fderiv_fun_sum]
  intro i hi
  exact (((hψ i).comp hmap).differentiable (by norm_num)) z.2.p

private theorem localChainWeightedPairingSum_lapP_sum {d N : ℕ}
    (ψ : Fin N → ℝ × Phase d → ℝ) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (z : ℝ × Phase d) :
    lapP (fun z => ∑ i, ψ i z) z = ∑ i, lapP (ψ i) z := by
  change Δ (fun p : Pos d => ∑ i, ψ i (z.1, Phase.mk z.2.q p)) z.2.p = _
  have hphase : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk z.2.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hmap : ContDiff ℝ ∞ (fun p : Pos d => (z.1, Phase.mk z.2.q p)) :=
    contDiff_const.prodMk hphase
  exact localChainWeightedPairingSum_laplacian_finset Finset.univ
    (fun i p => ψ i (z.1, Phase.mk z.2.q p))
    (fun i => (hψ i).comp hmap) z.2.p

private theorem localChainWeightedPairingSum_operator_sum {d N : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (direction : KineticOperatorDirection)
    (ψ : Fin N → ℝ × Phase d → ℝ) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (z : ℝ × Phase d) :
    -dT (fun z => ∑ i, ψ i z) z -
        gibbsAdjointTestOperator direction U γ ε (fun z => ∑ i, ψ i z) z =
      ∑ i, (-dT (ψ i) z - gibbsAdjointTestOperator direction U γ ε (ψ i) z) := by
  have htime := localChainWeightedPairingSum_dT_sum ψ hψ z
  have hq := localChainWeightedPairingSum_gradQ_sum ψ hψ z
  have hp := localChainWeightedPairingSum_gradP_sum ψ hψ z
  have hlap := localChainWeightedPairingSum_lapP_sum ψ hψ z
  cases direction <;>
    simp [gibbsAdjointTestOperator, generator, adjOp, htime, hq, hp, hlap,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      Finset.mul_sum, inner_sum]

private theorem localChainWeightedPairingSum_integrableOn_compact {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (K : Set (ℝ × Phase d))
    (hK : IsCompact K) (hU : ContinuousOn U (Phase.q '' (Prod.snd '' K)))
    (f g : ℝ × Phase d → ℝ)
    (hf : Integrable f ((volume.prod volume).restrict K))
    (hg : AEStronglyMeasurable g ((volume.prod volume).restrict K))
    (hgbound : ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ z ∂((volume.prod volume).restrict K), ‖g z‖ ≤ C) :
    Integrable (fun z => f z * g z) ((volume.prod (gibbs U ε)).restrict K) := by
  classical
  let μ : Measure (ℝ × Phase d) := volume.prod volume
  let μG : Measure (ℝ × Phase d) := volume.prod (gibbs U ε)
  let ρ : ℝ × Phase d → ℝ≥0∞ := fun z => ENNReal.ofReal (gibbsDensity U ε z.2)
  have hDensity := local_chain_compact_gibbs_density U ε hε K hK hU
  have hρmeas : AEMeasurable ρ (μ.restrict K) := by
    simpa [μ, ρ] using hDensity.1
  have hρmeasure : μG.restrict K = (μ.restrict K).withDensity ρ := by
    simpa [μ, μG, ρ] using hDensity.2
  have hρfinite : ∀ᵐ z ∂(μ.restrict K), ρ z < ⊤ := by
    filter_upwards with z
    exact ENNReal.ofReal_lt_top
  have hKphase := hK.image continuous_snd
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
  have hham : ContinuousOn (fun x : Phase d => ham U x) (Prod.snd '' K) := by
    convert hUcomp.add hkin using 1
    ext x
    rfl
  have hρphase : ContinuousOn (gibbsDensity U ε) (Prod.snd '' K) := by
    change ContinuousOn
      (fun x : Phase d => Real.exp (-(U x.q + ‖x.p‖ ^ 2 / 2) / ε)) (Prod.snd '' K)
    exact Real.continuous_exp.comp_continuousOn (hham.neg.div_const ε)
  have hρreal : ContinuousOn (fun z : ℝ × Phase d => gibbsDensity U ε z.2) K := by
    exact hρphase.comp continuous_snd.continuousOn
      (fun z hz => ⟨z, hz, rfl⟩)
  obtain ⟨Cρ₀, hCρ₀⟩ := hK.exists_bound_of_continuousOn hρreal
  let Cρ : ℝ := max Cρ₀ 0
  have hCρ : 0 ≤ Cρ := le_max_right _ _
  have hρbound : ∀ᵐ z ∂(μ.restrict K), ‖(ρ z).toReal‖ ≤ Cρ := by
    apply ae_restrict_of_forall_mem hK.measurableSet
    intro z hz
    have hpos : 0 < gibbsDensity U ε z.2 := by
      simp [gibbsDensity, Real.exp_pos]
    calc
      ‖(ρ z).toReal‖ = gibbsDensity U ε z.2 := by
        simp [ρ, Real.norm_eq_abs, abs_of_pos hpos, ENNReal.toReal_ofReal hpos.le]
      _ ≤ Cρ₀ := by simpa [Real.norm_eq_abs, abs_of_pos hpos] using hCρ₀ z hz
      _ ≤ Cρ := le_max_left _ _
  have hfg : Integrable (fun z => f z * g z) (μ.restrict K) := by
    obtain ⟨C, hC, hbound⟩ := hgbound
    exact hf.mul_bdd hg hbound
  have hρstrong : AEStronglyMeasurable (fun z => (ρ z).toReal) (μ.restrict K) :=
    hρmeas.ennreal_toReal.aestronglyMeasurable
  have hρmul : Integrable (fun z => (ρ z).toReal * (f z * g z)) (μ.restrict K) := by
    simpa only [mul_comm] using hfg.mul_bdd hρstrong hρbound
  have hwithDensity : Integrable (fun z => f z * g z) ((μ.restrict K).withDensity ρ) := by
    rw [integrable_withDensity_iff_integrable_smul₀' hρmeas hρfinite]
    simpa only [smul_eq_mul] using hρmul
  rw [hρmeasure]
  exact hwithDensity

private theorem localChainWeightedPairingSum_termIntegrableOn {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (direction : KineticOperatorDirection) (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U)
    (f ψ : ℝ × Phase d → ℝ) (hf : LocallyIntegrableOn f D (volume.prod volume))
    (hψ : IsSmoothCompactTimePhaseTest ψ) (hψD : tsupport ψ ⊆ D) :
    IntegrableOn (fun z => f z *
      (-dT ψ z - gibbsAdjointTestOperator direction U γ ε ψ z)) D
      (volume.prod (gibbs U ε)) := by
  let K : Set (ℝ × Phase d) := tsupport ψ
  have hK : IsCompact K := hψ.2
  have hKD : K ⊆ D := hψD
  have hU : ContinuousOn U (Phase.q '' (Prod.snd '' K)) := by
    apply hUloc.continuousOn.mono
    exact Set.image_mono (Set.image_mono hKD)
  obtain ⟨hGmeas, hOmeas, hGsupport, hOsupport, C, hC, hbound⟩ :=
    weightedTestsEquivalenceParabolicOperatorData U γ ε hγ hε D hD hUloc
      direction ψ hψ hψD
  let G : ℝ × Phase d → ℝ := fun z =>
    -dT ψ z - gibbsAdjointTestOperator direction U γ ε ψ z
  have hGbound : ∀ᵐ z ∂((volume.prod volume).restrict K), ‖G z‖ ≤ C := by
    filter_upwards [hbound] with z hz
    simpa [G] using hz.1
  have hfK : Integrable f ((volume.prod volume).restrict K) :=
    hf.integrableOn_compact_subset hKD hK
  have hGK : Integrable (fun z => f z * G z)
      ((volume.prod (gibbs U ε)).restrict K) :=
    localChainWeightedPairingSum_integrableOn_compact U ε hε K hK hU f G hfK
      hGmeas.aestronglyMeasurable ⟨C, hC, hGbound⟩
  have hsupport : Function.support (fun z => f z * G z) ⊆ K := by
    intro z hz
    have hGnz : G z ≠ 0 := by
      intro hzero
      apply hz
      simp [hzero]
    exact hGsupport (subset_tsupport G hGnz)
  have hGint : Integrable (fun z => f z * G z) (volume.prod (gibbs U ε)) :=
    (integrableOn_iff_integrable_of_support_subset hsupport).mp hGK
  exact hGint.integrableOn

/-- A step in the proof of Lemma (ca:lem:local-chain-rule): the Gibbs weighted parabolic pairing is
additive in a finite sum of smooth compactly supported tests. -/
theorem local_chain_weighted_pairing_sum {d N : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (direction : KineticOperatorDirection) (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U)
    (f : ℝ × Phase d → ℝ) (hf : LocallyIntegrableOn f D (volume.prod volume))
    (ψ : Fin N → ℝ × Phase d → ℝ)
    (hψ : ∀ i, IsSmoothCompactTimePhaseTest (ψ i) ∧ tsupport (ψ i) ⊆ D) :
    GibbsWeightedParabolicTestPairing direction D U γ ε f
        (fun z => ∑ i, ψ i z) =
      ∑ i, GibbsWeightedParabolicTestPairing direction D U γ ε f (ψ i) := by
  classical
  have htestsmooth : ∀ i, ContDiff ℝ ∞ (ψ i) := fun i => (hψ i).1.1
  have hoperator := localChainWeightedPairingSum_operator_sum U γ ε direction ψ
    htestsmooth
  have hterm : ∀ i, IntegrableOn
      (fun z => f z * (-dT (ψ i) z - gibbsAdjointTestOperator direction U γ ε (ψ i) z))
      D (volume.prod (gibbs U ε)) := by
    intro i
    exact localChainWeightedPairingSum_termIntegrableOn U γ ε hγ hε direction D hD
      hUloc f (ψ i) hf (hψ i).1 (hψ i).2
  unfold GibbsWeightedParabolicTestPairing
  have hsumPointwise : (fun z => f z *
      (-dT (fun z => ∑ i, ψ i z) z -
        gibbsAdjointTestOperator direction U γ ε (fun z => ∑ i, ψ i z) z)) =
      (fun z => ∑ i, f z *
        (-dT (ψ i) z - gibbsAdjointTestOperator direction U γ ε (ψ i) z)) := by
    funext z
    rw [hoperator z, Finset.mul_sum]
  rw [hsumPointwise]
  rw [integral_finsetSum Finset.univ (fun i hi => hterm i)]

end GKEK.Internal.Cauchy

end
