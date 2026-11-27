/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.ParabolicOperatorBounds

/-! # Subtracting ordinary kinetic parabolic equations -/

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped ContDiff ENNReal Laplacian

namespace GKEK.Internal.Capacity

private theorem kineticSoftOrdinaryAbsorptionSub_localMul
    {d : ℕ} {D : Set (ℝ × GKEK.Phase d)}
    (hD : IsOpen D) {f c : ℝ × GKEK.Phase d → ℝ}
    (hf : LocallyIntegrableOn f D (volume.prod volume))
    (hc : Measurable c)
    (hcBound : ∃ M : ℝ, ∀ z ∈ D, ‖c z‖ ≤ M) :
    LocallyIntegrableOn (fun z => c z * f z) D (volume.prod volume) := by
  rcases hcBound with ⟨M, hM⟩
  apply (locallyIntegrableOn_iff hD.isLocallyClosed).2
  intro K hKD hK
  have hfK : IntegrableOn f K (volume.prod volume) :=
    (locallyIntegrableOn_iff hD.isLocallyClosed).1 hf K hKD hK
  have hcBoundK : ∀ᵐ z ∂((volume.prod volume).restrict K), ‖c z‖ ≤ |M| := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact (hM z (hKD hz)).trans (le_abs_self M)
  exact hfK.bdd_mul hc.aestronglyMeasurable.restrict hcBoundK

private theorem kineticSoftOrdinaryAbsorptionSub_integrableOnMul
    {d : ℕ} {D K : Set (ℝ × GKEK.Phase d)}
    (hD : IsOpen D) {f O : ℝ × GKEK.Phase d → ℝ}
    (hf : LocallyIntegrableOn f D (volume.prod volume))
    (hO : Measurable O) (hOsupp : tsupport O ⊆ K)
    (hKD : K ⊆ D) (hK : IsCompact K)
    (C : ℝ) (hObound : ∀ᵐ z ∂((volume.prod volume).restrict K), ‖O z‖ ≤ C) :
    IntegrableOn (fun z => f z * O z) D (volume.prod volume) := by
  have hfK : IntegrableOn f K (volume.prod volume) :=
    (locallyIntegrableOn_iff hD.isLocallyClosed).1 hf K hKD hK
  have hOsm : AEStronglyMeasurable O ((volume.prod volume).restrict K) :=
    hO.aestronglyMeasurable.restrict
  have hprodK : IntegrableOn (fun z => f z * O z) K (volume.prod volume) :=
    hfK.mul_bdd hOsm hObound
  have hprod : Integrable (fun z => f z * O z) (volume.prod volume) :=
    hprodK.integrable_of_forall_notMem_eq_zero fun z hzK => by
      have hzO : O z = 0 := image_eq_zero_of_notMem_tsupport
        (fun hz => hzK (hOsupp hz))
      simp [hzO]
  exact hprod.integrableOn

private theorem kineticSoftOrdinaryAbsorptionSub_integrableOnTest
    {d : ℕ} {D K : Set (ℝ × GKEK.Phase d)}
    (hD : IsOpen D) {f ψ : ℝ × GKEK.Phase d → ℝ}
    (hf : LocallyIntegrableOn f D (volume.prod volume))
    (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hKD : K ⊆ D) (hK : IsCompact K)
    (hψK : tsupport ψ ⊆ K) :
    IntegrableOn (fun z => f z * ψ z) D (volume.prod volume) := by
  have hfK : IntegrableOn f K (volume.prod volume) :=
    (locallyIntegrableOn_iff hD.isLocallyClosed).1 hf K hKD hK
  have hψLp : MemLp ψ ⊤ (volume.prod volume) :=
    hψ.1.continuous.memLp_top_of_hasCompactSupport hψ.2 (volume.prod volume)
  have hprodK : IntegrableOn (fun z => f z * ψ z) K (volume.prod volume) := by
    change Integrable (fun z => f z * ψ z) ((volume.prod volume).restrict K)
    have hmul : (fun z => f z * ψ z) = (fun z => ψ z * f z) := by
      funext z
      ring
    rw [hmul]
    exact hfK.mul_of_top_right (hψLp.restrict K)
  have hprod : Integrable (fun z => f z * ψ z) (volume.prod volume) :=
    hprodK.integrable_of_forall_notMem_eq_zero fun z hzK => by
      have hzψ : ψ z = 0 := image_eq_zero_of_notMem_tsupport
        (fun hz => hzK (hψK hz))
      simp [hzψ]
  exact hprod.integrableOn

/-- Subtract two ordinary forward parabolic equations with the same source and a bounded zero-order
coefficient. This is the ordinary absorption subsolution input for the time limit pointwise step in
the proof of Lemma (ca:lem:kinetic-soft) (proof). -/
theorem kinetic_soft_ordinary_absorption_sub
    {d : ℕ} {D : Set (ℝ × GKEK.Phase d)} (hD : IsOpen D)
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hUlip : LocallyLipschitz U)
    (g c v u : ℝ × GKEK.Phase d → ℝ)
    (hg : LocallyIntegrableOn g D (volume.prod volume))
    (hc : Measurable c) (hcBound : ∃ M : ℝ, ∀ z ∈ D, ‖c z‖ ≤ M)
    (hv : LocallyIntegrableOn v D (volume.prod volume))
    (hu : LocallyIntegrableOn u D (volume.prod volume))
    (hvEq : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D →
      GKEK.OrdinaryParabolicTestPairing .forward D U γ ε v ψ =
        ∫ z in D, (g z - c z * v z) * ψ z ∂(volume.prod volume))
    (huEq : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D →
      GKEK.OrdinaryParabolicTestPairing .forward D U γ ε u ψ =
        ∫ z in D, (g z - c z * u z) * ψ z ∂(volume.prod volume)) :
    LocallyIntegrableOn (fun z => -c z * (v z - u z)) D (volume.prod volume) ∧
      ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D →
        GKEK.OrdinaryParabolicTestPairing .forward D U γ ε
            (fun z => v z - u z) ψ =
          ∫ z in D, (-c z * (v z - u z)) * ψ z ∂(volume.prod volume) := by
  have hcv : LocallyIntegrableOn (fun z => c z * v z) D (volume.prod volume) :=
    kineticSoftOrdinaryAbsorptionSub_localMul hD hv hc hcBound
  have hcu : LocallyIntegrableOn (fun z => c z * u z) D (volume.prod volume) :=
    kineticSoftOrdinaryAbsorptionSub_localMul hD hu hc hcBound
  have hsourceV : LocallyIntegrableOn (fun z => g z - c z * v z)
      D (volume.prod volume) := hg.sub hcv
  have hsourceU : LocallyIntegrableOn (fun z => g z - c z * u z)
      D (volume.prod volume) := hg.sub hcu
  have hvmu : LocallyIntegrableOn (fun z => v z - u z) D (volume.prod volume) :=
    hv.sub hu
  have hcvu : LocallyIntegrableOn (fun z => c z * (v z - u z))
      D (volume.prod volume) :=
    kineticSoftOrdinaryAbsorptionSub_localMul hD hvmu hc hcBound
  have hneg : (fun z => -c z * (v z - u z)) =ᵐ[(volume.prod volume).restrict D]
      -(fun z => c z * (v z - u z)) := by
    filter_upwards [] with z
    simp only [Pi.neg_apply]
    ring
  refine ⟨?_, ?_⟩
  · exact (locallyIntegrableOn_congr hneg).2 hcvu.neg
  · intro ψ hψ hψD
    let O : ℝ × GKEK.Phase d → ℝ := fun z =>
      -GKEK.dT ψ z - GKEK.spacetimeLebesgueAdjointFor .forward U γ ε ψ z
    have hOdata := GKEK.Internal.Cauchy.weightedTestsEquivalenceParabolicOperatorData
      U γ ε hγ hε D hD
      (hUlip.locallyLipschitzOn.mono (Set.subset_univ _)) .forward ψ hψ hψD
    rcases hOdata with ⟨_, hOmeas, _, hOsupp, ⟨C, _, hOessential⟩⟩
    have hOessential' : ∀ᵐ z ∂((volume.prod volume).restrict (tsupport ψ)),
        ‖O z‖ ≤ C := by
      filter_upwards [hOessential] with z hz
      simpa only [O] using hz.2
    have hvO : IntegrableOn (fun z => v z * O z) D (volume.prod volume) :=
      kineticSoftOrdinaryAbsorptionSub_integrableOnMul hD hv hOmeas hOsupp
        hψD hψ.2 C hOessential'
    have huO : IntegrableOn (fun z => u z * O z) D (volume.prod volume) :=
      kineticSoftOrdinaryAbsorptionSub_integrableOnMul hD hu hOmeas hOsupp
        hψD hψ.2 C hOessential'
    have hpairSub :
        (∫ z in D, (v z - u z) * O z ∂(volume.prod volume)) =
          (∫ z in D, v z * O z ∂(volume.prod volume)) -
            ∫ z in D, u z * O z ∂(volume.prod volume) := by
      calc
        _ = ∫ z in D, (v z * O z - u z * O z) ∂(volume.prod volume) := by
          apply setIntegral_congr_fun hD.measurableSet
          intro z hz
          ring
        _ = _ := integral_sub hvO huO
    have hsourceVψ : IntegrableOn
        (fun z => (g z - c z * v z) * ψ z) D (volume.prod volume) :=
      kineticSoftOrdinaryAbsorptionSub_integrableOnTest hD hsourceV hψ hψD
        hψ.2 (Set.Subset.rfl)
    have hsourceUψ : IntegrableOn
        (fun z => (g z - c z * u z) * ψ z) D (volume.prod volume) :=
      kineticSoftOrdinaryAbsorptionSub_integrableOnTest hD hsourceU hψ hψD
        hψ.2 (Set.Subset.rfl)
    calc
      _ = GKEK.OrdinaryParabolicTestPairing .forward D U γ ε v ψ -
          GKEK.OrdinaryParabolicTestPairing .forward D U γ ε u ψ := by
            simpa only [GKEK.OrdinaryParabolicTestPairing, O] using hpairSub
      _ = (∫ z in D, (g z - c z * v z) * ψ z ∂(volume.prod volume)) -
          ∫ z in D, (g z - c z * u z) * ψ z ∂(volume.prod volume) := by
            rw [hvEq ψ hψ hψD, huEq ψ hψ hψD]
      _ = ∫ z in D,
          ((g z - c z * v z) * ψ z - (g z - c z * u z) * ψ z)
            ∂(volume.prod volume) := by
              symm
              exact integral_sub hsourceVψ hsourceUψ
      _ = ∫ z in D, (-c z * (v z - u z)) * ψ z ∂(volume.prod volume) := by
            apply setIntegral_congr_fun hD.measurableSet
            intro z hz
            ring

end GKEK.Internal.Capacity

end
