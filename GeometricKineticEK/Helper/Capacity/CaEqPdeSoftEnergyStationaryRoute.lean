/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionStationaryEnergy
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionAdjointAndRepresentatives
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionStationaryLocalGradient.WeakGradientCompatibility
import GeometricKineticEK.Helper.Capacity.CaEqKineticSoftEquation
import GeometricKineticEK.Helper.Capacity.CaEqKineticSoftAdjointEquation

/-! # Stationary energy identities for the soft penalty -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Capacity

private theorem pdeSoftEnergyStationary_boundedOfLocalIntegrable {d : ℕ}
    {f : GKEK.Phase d → ℝ}
    (hf : LocallyIntegrableOn f (Set.univ : Set (GKEK.Phase d)) volume)
    (C : ℝ) (hbound : ∀ x, |f x| ≤ C) :
    GKEK.EssentiallyBoundedOn volume Set.univ f := by
  have hmeas : AEStronglyMeasurable f volume :=
    (locallyIntegrableOn_univ.mp hf).aestronglyMeasurable
  have hmem : MemLp f (⊤ : ℝ≥0∞) volume := by
    apply memLp_top_of_bound hmeas C
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact hbound x
  simpa [GKEK.EssentiallyBoundedOn] using hmem

private theorem pdeSoftEnergyStationary_sourceBound {d : ℕ}
    (k : ℝ) (hk : 0 < k) (A I : Set (GKEK.Phase d))
    (hA : MeasurableSet A) (hI : MeasurableSet I)
    (w : GKEK.Phase d → ℝ) (hwMeas : AEStronglyMeasurable w volume)
    (hwBound : ∀ x, |w x| ≤ 1) :
    GKEK.EssentiallyBoundedOn volume Set.univ
      (fun x => k * A.indicator (fun _ => (1 : ℝ)) x -
        k * I.indicator (fun _ => (1 : ℝ)) x * w x) := by
  have hAmeas : AEStronglyMeasurable
      (A.indicator (fun _ : GKEK.Phase d => (1 : ℝ))) volume :=
    (measurable_const.indicator hA).aestronglyMeasurable
  have hImeas : AEStronglyMeasurable
      (I.indicator (fun _ : GKEK.Phase d => (1 : ℝ))) volume :=
    (measurable_const.indicator hI).aestronglyMeasurable
  have hsourceMeas : AEStronglyMeasurable
      (fun x => k * A.indicator (fun _ => (1 : ℝ)) x -
        k * I.indicator (fun _ => (1 : ℝ)) x * w x) volume := by
    exact (measurable_const.aestronglyMeasurable.mul hAmeas).sub
      ((measurable_const.aestronglyMeasurable.mul hImeas).mul hwMeas)
  change MemLp _ (⊤ : ℝ≥0∞) (volume.restrict Set.univ)
  have hmem : MemLp
      (fun x => k * A.indicator (fun _ => (1 : ℝ)) x -
        k * I.indicator (fun _ => (1 : ℝ)) x * w x)
      (⊤ : ℝ≥0∞) volume := by
    apply memLp_top_of_bound hsourceMeas (2 * k)
    filter_upwards with x
    rw [Real.norm_eq_abs]
    have hAvalue : |A.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x| ≤ 1 := by
      by_cases hx : x ∈ A
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    have hIvalue : |I.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x| ≤ 1 := by
      by_cases hx : x ∈ I
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    have hfirst :
        |k * A.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x| ≤ k := by
      calc
        _ = k * |A.indicator (fun _ => (1 : ℝ)) x| := by
          rw [abs_mul, abs_of_pos hk]
        _ ≤ k * 1 := mul_le_mul_of_nonneg_left hAvalue hk.le
        _ = k := by ring
    have hcoeff :
        |I.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x| * |w x| ≤ 1 := by
      calc
        _ ≤ 1 * |w x| :=
          mul_le_mul_of_nonneg_right hIvalue (abs_nonneg (w x))
        _ ≤ 1 := by nlinarith [abs_nonneg (w x), hwBound x]
    have hsecond :
        |k * I.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x * w x| ≤ k := by
      calc
        _ = k * (|I.indicator (fun _ => (1 : ℝ)) x| * |w x|) := by
          rw [abs_mul, abs_mul, abs_of_pos hk]
          ring
        _ ≤ k * 1 := mul_le_mul_of_nonneg_left hcoeff hk.le
        _ = k := by ring
    calc
      _ ≤ |k * A.indicator (fun _ => (1 : ℝ)) x| +
          |k * I.indicator (fun _ => (1 : ℝ)) x * w x| := abs_sub _ _
      _ ≤ k + k := add_le_add hfirst hsecond
      _ = 2 * k := by ring
  simpa [GKEK.EssentiallyBoundedOn] using hmem

private theorem pdeSoftEnergyStationary_transferGradient {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (w r : GKEK.Phase d → ℝ) (G H : GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn Set.univ w G)
    (hH : GKEK.HasWeakMomentumGradientOn Set.univ w H)
    (henergy : γ * ε * ∫ x, ‖H x‖ ^ 2 ∂GKEK.gibbs U ε =
      ∫ x, r x * w x ∂GKEK.gibbs U ε) :
    GKEK.kineticEnergy U γ ε G =
      ∫ x, w x * r x ∂GKEK.gibbs U ε := by
  have hGHvol : G =ᵐ[volume] H := by
    have h := GKEK.Internal.Cauchy.stationary_weak_gradients_ae_eq_on
      (D := Set.univ) (E := Set.univ) (Set.Subset.rfl) hG hH
    simpa using h
  have hGibbs : GKEK.gibbs U ε ≪ volume := by
    change volume.withDensity _ ≪ volume
    exact withDensity_absolutelyContinuous volume _
  have hGH : G =ᵐ[GKEK.gibbs U ε] H := hGHvol.filter_mono hGibbs.ae_le
  have hnorm :
      (∫ x, ‖G x‖ ^ 2 ∂GKEK.gibbs U ε) =
        ∫ x, ‖H x‖ ^ 2 ∂GKEK.gibbs U ε := by
    apply integral_congr_ae
    filter_upwards [hGH] with x hx
    rw [hx]
  have hswap :
      (∫ x, r x * w x ∂GKEK.gibbs U ε) =
        ∫ x, w x * r x ∂GKEK.gibbs U ε := by
    apply integral_congr_ae
    filter_upwards with x
    ring
  unfold GKEK.kineticEnergy
  rw [hnorm]
  linarith [henergy, hswap]

/-- The stationary route step in the proof of equation (ca:eq:pde-soft-energy): the forward and
adjoint stationary penalty equations have the corresponding energy identities. -/
theorem pdeSoftStationaryEnergyRoute {d : ℕ}
    (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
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
  have _hABUsed : Disjoint A.1 B.1 := hAB
  have _hGmemUsed : MemLp G (2 : ℝ≥0∞) (GKEK.gibbs U ε) := hGmem
  have _hGStarMemUsed : MemLp GStar (2 : ℝ≥0∞) (GKEK.gibbs U ε) := hGStarMem
  obtain ⟨c, hc, C, hC, hconf⟩ := hUconf
  let hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U :=
    ⟨c, C, hc, hC, hconf⟩
  let I : Set (GKEK.Phase d) := interior A.1 ∪ interior B.1
  have hAclosed : IsClosed A.1 := by
    obtain ⟨Ω, _hΩ, hAcl⟩ := A.2
    rw [hAcl]
    exact isClosed_closure
  have hAmeas : MeasurableSet A.1 := hAclosed.measurableSet
  have hImeas : MeasurableSet I := by
    dsimp [I]
    exact isOpen_interior.measurableSet.union isOpen_interior.measurableSet
  have hhMeas : AEStronglyMeasurable h volume :=
    (locallyIntegrableOn_univ.mp heq.2.1).aestronglyMeasurable
  have hhStarMeas : AEStronglyMeasurable hStar volume :=
    (locallyIntegrableOn_univ.mp heqStar.2.1).aestronglyMeasurable
  have hhBound : ∀ x, |h x| ≤ 1 := by
    intro x
    rcases hbounded x with ⟨h0, h1, _hStar0, _hStar1⟩
    exact abs_le.mpr ⟨by linarith, h1⟩
  have hhStarBound : ∀ x, |hStar x| ≤ 1 := by
    intro x
    rcases hbounded x with ⟨_h0, _h1, hStar0, hStar1⟩
    exact abs_le.mpr ⟨by linarith, hStar1⟩
  have hhEssBounded : GKEK.EssentiallyBoundedOn volume Set.univ h :=
    pdeSoftEnergyStationary_boundedOfLocalIntegrable heq.2.1 1 hhBound
  have hhStarEssBounded : GKEK.EssentiallyBoundedOn volume Set.univ hStar :=
    pdeSoftEnergyStationary_boundedOfLocalIntegrable heqStar.2.1 1 hhStarBound
  have hrEssBounded := pdeSoftEnergyStationary_sourceBound k hk A.1 I
    hAmeas hImeas h hhMeas hhBound
  have hrStarEssBounded := pdeSoftEnergyStationary_sourceBound k hk A.1 I
    hAmeas hImeas hStar hhStarMeas hhStarBound
  have hForwardEnergy :=
    GKEK.Internal.Cauchy.pdeKineticEvolutionStationaryEnergy hd U γ ε hγ hε
      hUlip hU0 hConf h
      (fun x => k * A.1.indicator (fun _ => (1 : ℝ)) x -
        k * I.indicator (fun _ => (1 : ℝ)) x * h x)
      heq ⟨hhEssBounded, hrEssBounded⟩
  obtain ⟨GForward, hGForward, _hGForwardMem, hForwardIdentity⟩ := hForwardEnergy
  have hForwardResult := pdeSoftEnergyStationary_transferGradient U γ ε h
    (fun x => k * A.1.indicator (fun _ => (1 : ℝ)) x -
      k * I.indicator (fun _ => (1 : ℝ)) x * h x)
    G GForward hG hGForward hForwardIdentity
  have hEvolution :=
    GKEK.Internal.Cauchy.pdeKineticEvolutionAdjointAndRepresentatives hd U γ ε
      hγ hε hUlip
  have hAdjointStationaryEnergy := hEvolution.2.2.1
  have hAdjointEnergy := hAdjointStationaryEnergy .adjoint hU0 hConf hStar
    (fun x => k * A.1.indicator (fun _ => (1 : ℝ)) x -
      k * I.indicator (fun _ => (1 : ℝ)) x * hStar x)
    heqStar hhStarEssBounded hrStarEssBounded
  obtain ⟨GAdjoint, hGAdjoint, _hGAdjointMem, hAdjointIdentity⟩ := hAdjointEnergy
  have hAdjointResult := pdeSoftEnergyStationary_transferGradient U γ ε hStar
    (fun x => k * A.1.indicator (fun _ => (1 : ℝ)) x -
      k * I.indicator (fun _ => (1 : ℝ)) x * hStar x)
    GStar GAdjoint hGStar hGAdjoint hAdjointIdentity
  constructor
  · simpa [I] using hForwardResult
  · simpa [I] using hAdjointResult

end GKEK.Internal.Capacity

end
