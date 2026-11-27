/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionStationaryAsCauchy
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyEnergy
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionAdjointAndRepresentatives
public import GeometricKineticEK.Helper.Capacity.CaEqKineticSoftEquation
public import GeometricKineticEK.Helper.Capacity.CaEqKineticSoftAdjointEquation
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Cauchy route to the kinetic soft energy identity -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Capacity

set_option linter.style.haveILetI false in
private theorem pdeSoftCauchyLocallyIntegrableOfLocallyMemLp {d : ℕ}
    {D : Set (GKEK.Phase d)} (hD : IsOpen D) (f : GKEK.Phase d → GKEK.Pos d)
    (hf : GKEK.LocallyMemLpOn volume D f) :
    LocallyIntegrableOn f D volume := by
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  letI instCapacityPdeSoftCauchyFiniteOnCompact : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKD).integrable (by norm_num)

private theorem pdeSoftCauchyLocallyIntegrableCoordinate {d : ℕ}
    {D : Set (GKEK.Phase d)} (hD : IsOpen D) (G : GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.LocallyMemLpOn volume D G) (i : Fin d) :
    LocallyIntegrableOn (fun x => G x i) D volume := by
  have hGlocal := pdeSoftCauchyLocallyIntegrableOfLocallyMemLp hD G hG
  let coord : GKEK.Pos d →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hcoord := coord.locallyIntegrableOn_comp hGlocal
  change LocallyIntegrableOn (fun x => coord (G x)) D volume at hcoord
  exact hcoord

private theorem pdeSoftCauchyWeakGradientsAE {d : ℕ}
    {u : GKEK.Phase d → ℝ} {G H : GKEK.Phase d → GKEK.Pos d}
    (hG : GKEK.HasWeakMomentumGradientOn Set.univ u G)
    (hH : GKEK.HasWeakMomentumGradientOn Set.univ u H) :
    G =ᵐ[volume] H := by
  have hcoord (i : Fin d) : ∀ᵐ x ∂volume, G x i = H x i := by
    have hGcoord := pdeSoftCauchyLocallyIntegrableCoordinate isOpen_univ
      G hG.2.2.2.1 i
    have hHcoord := pdeSoftCauchyLocallyIntegrableCoordinate isOpen_univ
      H hH.2.2.2.1 i
    have hdiff : LocallyIntegrableOn (fun x => G x i - H x i) Set.univ volume :=
      hGcoord.sub hHcoord
    have hzero := isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff (by
      intro φ hφ hφcompact hφD
      let hφtest : GKEK.IsPhaseTest φ := ⟨hφ, hφcompact⟩
      have hGtest := hG.2.2.2.2 φ hφtest hφD i
      have hHtest := hH.2.2.2.2 φ hφtest hφD i
      have hGmul : Integrable (fun x => G x i * φ x) volume := by
        have hGint := pdeSoftCauchyLocallyIntegrableCoordinate isOpen_univ
          G hG.2.2.2.1 i
        have hGmulLoc : LocallyIntegrableOn (fun x => G x i * φ x)
            Set.univ volume :=
          hGint.mul_continuousOn hφ.continuous.continuousOn isOpen_univ.isLocallyClosed
        have hGon : IntegrableOn (fun x => G x i * φ x) (tsupport φ) volume :=
          hGmulLoc.integrableOn_compact_subset (subset_univ _) hφcompact
        have hsupp : Function.support (fun x => G x i * φ x) ⊆ tsupport φ := by
          intro x hx
          apply subset_tsupport φ
          apply Function.mem_support.mpr
          intro hφx
          apply hx
          simp [hφx]
        exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hGon
      have hHmul : Integrable (fun x => H x i * φ x) volume := by
        have hHint := pdeSoftCauchyLocallyIntegrableCoordinate isOpen_univ
          H hH.2.2.2.1 i
        have hHmulLoc : LocallyIntegrableOn (fun x => H x i * φ x)
            Set.univ volume :=
          hHint.mul_continuousOn hφ.continuous.continuousOn isOpen_univ.isLocallyClosed
        have hHon : IntegrableOn (fun x => H x i * φ x) (tsupport φ) volume :=
          hHmulLoc.integrableOn_compact_subset (subset_univ _) hφcompact
        have hsupp : Function.support (fun x => H x i * φ x) ⊆ tsupport φ := by
          intro x hx
          apply subset_tsupport φ
          apply Function.mem_support.mpr
          intro hφx
          apply hx
          simp [hφx]
        exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hHon
      have hpair : (∫ x, G x i * φ x ∂volume) = ∫ x, H x i * φ x ∂volume := by
        have hG' : (∫ x, u x * GKEK.phaseMomentumPartial φ i x ∂volume) =
            -∫ x, G x i * φ x ∂volume := by simpa using hGtest
        have hH' : (∫ x, u x * GKEK.phaseMomentumPartial φ i x ∂volume) =
            -∫ x, H x i * φ x ∂volume := by simpa using hHtest
        linarith
      have hmul : Integrable (fun x => φ x * (G x i - H x i)) volume := by
        have heq : (fun x => φ x * (G x i - H x i)) =
            fun x => G x i * φ x - H x i * φ x := by
          funext x
          ring
        rw [heq]
        exact hGmul.sub hHmul
      calc
        ∫ x, φ x • (G x i - H x i) ∂volume =
            ∫ x, G x i * φ x - H x i * φ x ∂volume := by
              apply integral_congr_ae
              filter_upwards [] with x
              simp only [smul_eq_mul]
              ring
        _ = (∫ x, G x i * φ x ∂volume) -
            ∫ x, H x i * φ x ∂volume := integral_sub hGmul hHmul
        _ = 0 := by rw [hpair]; ring
    )
    filter_upwards [hzero] with x hx
    exact sub_eq_zero.mp (hx (Set.mem_univ x))
  have hAll : ∀ᵐ x ∂volume, ∀ i, G x i = H x i := ae_all_iff.2 hcoord
  filter_upwards [hAll] with x hx
  ext i
  exact hx i

private theorem pdeSoftCauchyEssentiallyBounded {d : ℕ} (f : GKEK.Phase d → ℝ)
    (hf : LocallyIntegrableOn f Set.univ volume) (C : ℝ)
    (hbound : ∀ x, ‖f x‖ ≤ C) : EssentiallyBoundedOn volume Set.univ f := by
  have hfmeas : AEStronglyMeasurable f volume := by
    simpa using hf.aestronglyMeasurable
  change MemLp f (⊤ : ℝ≥0∞) (volume.restrict Set.univ)
  rw [Measure.restrict_univ]
  exact memLp_top_of_bound hfmeas C (ae_of_all volume hbound)

private theorem pdeSoftCauchyPenaltySourceBound {d : ℕ}
    (k : ℝ) (hk : 0 < k) (A S : Set (GKEK.Phase d))
    (v : GKEK.Phase d → ℝ) (hv : ∀ x, 0 ≤ v x ∧ v x ≤ 1) :
    ∀ x, |k * A.indicator (fun _ => (1 : ℝ)) x -
      k * S.indicator (fun _ => (1 : ℝ)) x * v x| ≤ k := by
  intro x
  by_cases hxA : x ∈ A
  · by_cases hxS : x ∈ S
    · simp only [Set.indicator_of_mem hxA, Set.indicator_of_mem hxS, mul_one]
      rw [abs_le]
      constructor
      · nlinarith [mul_nonneg hk.le (sub_nonneg.mpr (hv x).2)]
      · nlinarith [mul_nonneg hk.le (hv x).1]
    · simp only [Set.indicator_of_mem hxA, Set.indicator_of_notMem hxS,
        mul_one, mul_zero, zero_mul, sub_zero]
      rw [abs_of_pos hk]
  · by_cases hxS : x ∈ S
    · simp only [Set.indicator_of_notMem hxA, Set.indicator_of_mem hxS,
        mul_zero, mul_one, zero_sub]
      rw [abs_neg, abs_mul, abs_of_pos hk, abs_of_nonneg (hv x).1]
      nlinarith [mul_nonneg hk.le (sub_nonneg.mpr (hv x).2)]
    · simp only [Set.indicator_of_notMem hxA, Set.indicator_of_notMem hxS,
        mul_zero, zero_mul, sub_self, abs_zero]
      exact hk.le

private theorem pdeSoftCauchyGibbsAbsolutelyContinuous {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) :
    GKEK.gibbs U ε ≪ volume := by
  rw [GKEK.gibbs]
  exact withDensity_absolutelyContinuous volume _

private theorem pdeSoftCauchyEnergyForGradient {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (hU0 : ∀ q, 0 ≤ U q) (hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U)
    (hStationaryEnergy : ∀ (direction : GKEK.KineticOperatorDirection),
      (∀ q, 0 ≤ U q) → GKEK.Internal.Cauchy.QuadraticallyConfined U →
      ∀ u r : GKEK.Phase d → ℝ,
        GKEK.WeakNegativeGeneratorEquationOn direction Set.univ U γ ε u r →
        EssentiallyBoundedOn volume Set.univ u →
        EssentiallyBoundedOn volume Set.univ r →
        ∃ G₀ : GKEK.Phase d → GKEK.Pos d,
          GKEK.HasWeakMomentumGradientOn Set.univ u G₀ ∧
          MemLp G₀ 2 (GKEK.gibbs U ε) ∧
          γ * ε * ∫ x, ‖G₀ x‖ ^ 2 ∂GKEK.gibbs U ε = ∫ x, r x * u x ∂GKEK.gibbs U ε)
    (direction : GKEK.KineticOperatorDirection) (u r : GKEK.Phase d → ℝ)
    (hEq : GKEK.WeakNegativeGeneratorEquationOn direction Set.univ U γ ε u r)
    (hUb : EssentiallyBoundedOn volume Set.univ u)
    (hRb : EssentiallyBoundedOn volume Set.univ r)
    (G : GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn Set.univ u G)
    (_hGmem : MemLp G (2 : ℝ≥0∞) (GKEK.gibbs U ε)) :
    GKEK.kineticEnergy U γ ε G = ∫ x, u x * r x ∂GKEK.gibbs U ε := by
  obtain ⟨G₀, hG₀, _hG₀mem, henergy⟩ :=
    hStationaryEnergy direction hU0 hConf u r hEq hUb hRb
  have hG₀eq : G₀ =ᵐ[volume] G := pdeSoftCauchyWeakGradientsAE hG₀ hG
  have hG₀eqGibbs : G₀ =ᵐ[GKEK.gibbs U ε] G :=
    (pdeSoftCauchyGibbsAbsolutelyContinuous U ε).ae_eq hG₀eq
  have hnorm : ∫ x, ‖G₀ x‖ ^ 2 ∂GKEK.gibbs U ε =
      ∫ x, ‖G x‖ ^ 2 ∂GKEK.gibbs U ε := by
    apply integral_congr_ae
    filter_upwards [hG₀eqGibbs] with x hx
    rw [hx]
  calc
    GKEK.kineticEnergy U γ ε G = γ * ε * ∫ x, ‖G₀ x‖ ^ 2 ∂GKEK.gibbs U ε := by
      rw [GKEK.kineticEnergy, hnorm]
    _ = ∫ x, r x * u x ∂GKEK.gibbs U ε := henergy
    _ = ∫ x, u x * r x ∂GKEK.gibbs U ε := by
      apply integral_congr_ae
      filter_upwards [] with x
      ring

/-- The cauchy route step in the proof of equation (ca:eq:pde-soft-energy). The bounded stationary
forward and adjoint equations give the two penalized energy identities for the supplied
weak-gradient representatives. -/
theorem pdeSoftCauchyEnergyRoute {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε k : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hk : 0 < k)
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1)
    (h hStar : GKEK.Phase d → ℝ)
    (G GStar : GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn Set.univ h G)
    (hGStar : GKEK.HasWeakMomentumGradientOn Set.univ hStar GStar)
    (hGmem : MemLp G (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (hGStarMem : MemLp GStar (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (hbounded : ∀ x, 0 ≤ h x ∧ h x ≤ 1 ∧ 0 ≤ hStar x ∧ hStar x ≤ 1)
    (heq : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε h
      (fun x => k * A.1.indicator (fun _ => (1 : ℝ)) x -
        k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * h x))
    (heqStar : GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε hStar
      (fun x => k * A.1.indicator (fun _ => (1 : ℝ)) x -
        k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * hStar x)) :
    GKEK.kineticEnergy U γ ε G =
        ∫ x, h x * (k * A.1.indicator (fun _ => (1 : ℝ)) x -
          k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * h x)
          ∂GKEK.gibbs U ε ∧
      GKEK.kineticEnergy U γ ε GStar =
        ∫ x, hStar x * (k * A.1.indicator (fun _ => (1 : ℝ)) x -
          k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * hStar x)
          ∂GKEK.gibbs U ε := by
  have _hAB := hAB
  let r : GKEK.Phase d → ℝ := fun x =>
    k * A.1.indicator (fun _ => (1 : ℝ)) x -
      k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * h x
  let rStar : GKEK.Phase d → ℝ := fun x =>
    k * A.1.indicator (fun _ => (1 : ℝ)) x -
      k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * hStar x
  rcases hUconf with ⟨c, hc, C, hC, hconf⟩
  let hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U := ⟨c, C, hc, hC, hconf⟩
  have hForwardBound : ∀ x, ‖h x‖ ≤ 1 := by
    intro x
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(hbounded x).1], (hbounded x).2.1⟩
  have hStarBound : ∀ x, ‖hStar x‖ ≤ 1 := by
    intro x
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(hbounded x).2.2.1], (hbounded x).2.2.2⟩
  have hrBound : ∀ x, ‖r x‖ ≤ k := by
    intro x
    rw [Real.norm_eq_abs]
    exact pdeSoftCauchyPenaltySourceBound k hk A.1
      (interior A.1 ∪ interior B.1) h (fun x => ⟨(hbounded x).1, (hbounded x).2.1⟩) x
  have hrStarBound : ∀ x, ‖rStar x‖ ≤ k := by
    intro x
    rw [Real.norm_eq_abs]
    exact pdeSoftCauchyPenaltySourceBound k hk A.1
      (interior A.1 ∪ interior B.1) hStar
      (fun x => ⟨(hbounded x).2.2.1, (hbounded x).2.2.2⟩) x
  have hBounded : EssentiallyBoundedOn volume Set.univ h :=
    pdeSoftCauchyEssentiallyBounded h heq.2.1 1 hForwardBound
  have hStarBounded : EssentiallyBoundedOn volume Set.univ hStar :=
    pdeSoftCauchyEssentiallyBounded hStar heqStar.2.1 1 hStarBound
  have hrBounded : EssentiallyBoundedOn volume Set.univ r := by
    apply pdeSoftCauchyEssentiallyBounded r heq.2.2.1 k
    exact hrBound
  have hrStarBounded : EssentiallyBoundedOn volume Set.univ rStar := by
    apply pdeSoftCauchyEssentiallyBounded rStar heqStar.2.2.1 k
    exact hrStarBound
  have hAdjoint := GKEK.Internal.Cauchy.pdeKineticEvolutionAdjointAndRepresentatives
    hd U γ ε hγ hε hUlip
  have hForwardEnergy := pdeSoftCauchyEnergyForGradient U γ ε
    hU0 hConf hAdjoint.2.2.1 .forward h r heq hBounded
    hrBounded G hG hGmem
  have hStarEnergy := pdeSoftCauchyEnergyForGradient U γ ε
    hU0 hConf hAdjoint.2.2.1 .adjoint hStar rStar heqStar
    hStarBounded hrStarBounded GStar hGStar hGStarMem
  exact ⟨by simpa [r] using hForwardEnergy, by simpa [rStar] using hStarEnergy⟩

end GKEK.Internal.Capacity

end
