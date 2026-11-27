/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution.StationaryOrdinaryPairings
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution.StationaryWeakMomentumGradient
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyTimeProductLocallyMemLp
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.LocalL1

/-!
# Stationary lift for the local chain rule
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Cauchy

/-- A step in the proof of Lemma (ca:lem:local-chain-rule); the stationary phase equation and weak
momentum gradient lift to the constant-in-time solution on `ℝ × D`. -/
theorem local_chain_stationary_lift {d : ℕ} (U : Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (direction : KineticOperatorDirection)
    (D : Set (Phase d)) (hUloc : LocallyLipschitzOn (projQ D) U)
    (w r : Phase d → ℝ) (G : Phase d → Pos d)
    (hw : LocallyEssentiallyBoundedOn volume D w)
    (hr : LocallyMemLpOn volume D r)
    (hG : HasWeakMomentumGradientOn D w G)
    (heq : ∀ χ, IsPhaseTest χ → tsupport χ ⊆ D →
      OrdinaryPhaseTestPairing direction D U γ ε w χ =
        ∫ x in D, r x * χ x ∂volume) :
    let V := (univ : Set ℝ) ×ˢ D
    (∀ ψ, IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ V →
      OrdinaryParabolicTestPairing direction V U γ ε (fun z => w z.2) ψ =
        ∫ z in V, r z.2 * ψ z ∂(volume.prod volume)) ∧
    LocallyEssentiallyBoundedOn (volume.prod volume) V (fun z => w z.2) ∧
    LocallyMemLpOn (volume.prod volume) V (fun z => r z.2) ∧
    HasWeakMomentumGradientSpacetimeOn V (fun z => w z.2) (fun z => G z.2) := by
  classical
  let V : Set (ℝ × Phase d) := (Set.univ : Set ℝ) ×ˢ D
  have hD : IsOpen D := hG.1
  have hwL2 : LocallyMemLpOn volume D w := by
    intro K hK hKD
    have hW : MemLp w (⊤ : ℝ≥0∞) (volume.restrict K) := by
      exact hw K hK hKD
    let instCauchyLocalChainStationaryLiftFinitePhase :
        IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa using hK.measure_lt_top⟩
    exact hW.mono_exponent (by norm_num)
  have hwInt : LocallyIntegrableOn w D volume :=
    locallyIntegrableOn_of_locallyMemLpOn volume D hD w hwL2
  have hrInt : LocallyIntegrableOn r D volume :=
    locallyIntegrableOn_of_locallyMemLpOn volume D hD r hr
  have hpar := ordinaryParabolicPairing_stationary_eq_integral_slices
    (I := Set.univ) (D := D) hD direction U hUloc γ ε hγ hε w r hwInt hrInt
  have hgradLift := hasWeakMomentumGradientSpacetimeOn_stationary
    (I := Set.univ) isOpen_univ w G hG
  have hrLift : LocallyMemLpOn (volume.prod volume) V (fun z => r z.2) := by
    have h := (forceEnergyTimeProductLocallyMemLp D r (fun _ : ℝ => (1 : ℝ))
      continuous_const ⟨0, by norm_num⟩).mp hr
    rw [Measure.volume_eq_prod] at h
    simpa [V] using h
  have hwLift : LocallyEssentiallyBoundedOn (volume.prod volume) V
      (fun z : ℝ × Phase d => w z.2) := by
    intro K hK hKV
    let Kt : Set ℝ := Prod.fst '' K
    let Kx : Set (Phase d) := Prod.snd '' K
    have hKt : IsCompact Kt := hK.image continuous_fst
    have hKx : IsCompact Kx := hK.image continuous_snd
    have hKxD : Kx ⊆ D := by
      rintro x ⟨z, hz, rfl⟩
      exact (hKV hz).2
    have hW : MemLp w (⊤ : ℝ≥0∞) (volume.restrict Kx) := hw Kx hKx hKxD
    let instCauchyLocalChainStationaryLiftFiniteTime :
        IsFiniteMeasure (volume.restrict Kt) :=
      ⟨by simpa using hKt.measure_lt_top⟩
    have hProduct : MemLp (fun z : ℝ × Phase d => w z.2) (⊤ : ℝ≥0∞)
        ((volume.restrict Kt).prod (volume.restrict Kx)) :=
      hW.comp_snd (volume.restrict Kt)
    have hKrect : K ⊆ Kt ×ˢ Kx := by
      rintro z hz
      exact ⟨⟨z, hz, rfl⟩, ⟨z, hz, rfl⟩⟩
    have hrect : (volume.restrict Kt).prod (volume.restrict Kx) =
        (volume.prod volume).restrict (Kt ×ˢ Kx) := by
      rw [← Measure.prod_restrict]
    have hmeasure : (volume.prod volume).restrict K ≤
        (volume.restrict Kt).prod (volume.restrict Kx) := by
      calc
        (volume.prod volume).restrict K ≤
            (volume.prod volume).restrict (Kt ×ˢ Kx) :=
          Measure.restrict_mono_set (μ := volume.prod volume) hKrect
        _ = (volume.restrict Kt).prod (volume.restrict Kx) := hrect.symm
    exact hProduct.mono_measure hmeasure
  refine ⟨?_, hwLift, hrLift, hgradLift⟩
  intro ψ hψ hψV
  have hsliceData := ordinaryParabolicPairing_stationary_eq_integral_slices
    (I := Set.univ) (D := D) hD direction U hUloc γ ε hγ hε w r hwInt hrInt
    ψ hψ (by simpa [V] using hψV)
  rcases hsliceData with ⟨hslices, _hpairIntegrable, _hsourceIntegrable,
    hpairing, hsource⟩
  have hphaseToSource :
      (∫ t in Set.univ,
        OrdinaryPhaseTestPairing direction D U γ ε w (fun x => ψ (t, x)) ∂volume) =
      ∫ t in Set.univ, (∫ x in D, r x * ψ (t, x) ∂volume) ∂volume := by
    apply setIntegral_congr_fun isOpen_univ.measurableSet
    intro t _
    exact heq (fun x => ψ (t, x)) (hslices t).1 (hslices t).2
  calc
    OrdinaryParabolicTestPairing direction V U γ ε (fun z => w z.2) ψ =
        ∫ t in Set.univ,
          OrdinaryPhaseTestPairing direction D U γ ε w (fun x => ψ (t, x)) ∂volume := by
      simpa [V] using hpairing
    _ = ∫ t in Set.univ, (∫ x in D, r x * ψ (t, x) ∂volume) ∂volume :=
      hphaseToSource
    _ = ∫ z in V, r z.2 * ψ z ∂(volume.prod volume) := by
      simpa [V] using hsource.symm

end GKEK.Internal.Cauchy

end
