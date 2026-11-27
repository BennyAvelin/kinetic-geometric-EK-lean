/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.CaEqKineticLocalizedEnergy
public import GeometricKineticEK.Helper.Capacity.CaEqKineticPotentialEnergy

/-!
# Kinetic energy for a compactly supported signed measure source
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace GKEK.Internal.Capacity

set_option linter.style.haveILetI false in
private theorem kineticEnergyCoordinateLocallyIntegrable {d : ℕ}
    {u : GKEK.Phase d → ℝ} {G : GKEK.Phase d → GKEK.Pos d}
    (hG : GKEK.HasWeakMomentumGradientOn Set.univ u G) (i : Fin d) :
    LocallyIntegrableOn (fun x => G x i) Set.univ volume := by
  rw [locallyIntegrableOn_iff hG.1.isLocallyClosed]
  intro K hKuniv hK
  have hKmem : MemLp G 2 (volume.restrict K) := hG.2.2.2.1 K hK hKuniv
  have hKfinite : volume K < (∞ : ℝ≥0∞) := hK.measure_lt_top
  letI instCaLemKineticEnergyFiniteRestrict :
      IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKfinite⟩
  have hKcoord : MemLp (fun x => G x i) 2 (volume.restrict K) := by
    change MemLp (fun x => EuclideanSpace.proj (𝕜 := ℝ) i (G x))
      2 (volume.restrict K)
    exact hKmem.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  exact hKcoord.integrable (by norm_num)

private theorem kineticEnergyWeakGradientsAgree {d : ℕ}
    {u : GKEK.Phase d → ℝ} {G H : GKEK.Phase d → GKEK.Pos d}
    (hG : GKEK.HasWeakMomentumGradientOn Set.univ u G)
    (hH : GKEK.HasWeakMomentumGradientOn Set.univ u H) :
    G =ᵐ[volume] H := by
  have hGcoord (i : Fin d) := kineticEnergyCoordinateLocallyIntegrable hG i
  have hHcoord (i : Fin d) := kineticEnergyCoordinateLocallyIntegrable hH i
  have hcoord (i : Fin d) :
      ∀ᵐ x ∂volume, G x i = H x i := by
    have hzero := hG.1.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        ((hGcoord i).sub (hHcoord i)) (by
      intro φ hφ hφcompact hφsupport
      have hpair := hPairing hG hH φ hφ hφcompact i
      have hGprodLoc := (hGcoord i).mul_continuousOn
        hφ.continuous.continuousOn hG.1.isLocallyClosed
      have hHprodLoc := (hHcoord i).mul_continuousOn
        hφ.continuous.continuousOn hG.1.isLocallyClosed
      have hGprodOn : IntegrableOn (fun x => G x i * φ x) (tsupport φ) volume :=
        hGprodLoc.integrableOn_compact_subset (subset_univ _) hφcompact
      have hHprodOn : IntegrableOn (fun x => H x i * φ x) (tsupport φ) volume :=
        hHprodLoc.integrableOn_compact_subset (subset_univ _) hφcompact
      have hGprodSupport : Function.support (fun x => G x i * φ x) ⊆ tsupport φ :=
        (subset_tsupport _).trans tsupport_mul_subset_right
      have hHprodSupport : Function.support (fun x => H x i * φ x) ⊆ tsupport φ :=
        (subset_tsupport _).trans tsupport_mul_subset_right
      have hGprod : Integrable (fun x => G x i * φ x) volume :=
        (integrableOn_iff_integrable_of_support_subset hGprodSupport).mp hGprodOn
      have hHprod : Integrable (fun x => H x i * φ x) volume :=
        (integrableOn_iff_integrable_of_support_subset hHprodSupport).mp hHprodOn
      have hpair' : ∫ x, G x i * φ x ∂volume =
          ∫ x, H x i * φ x ∂volume := by
        calc
          _ = ∫ x, φ x * G x i ∂volume := by
            apply integral_congr_ae
            filter_upwards with x
            ring
          _ = ∫ x, φ x * H x i ∂volume := hpair
          _ = ∫ x, H x i * φ x ∂volume := by
            apply integral_congr_ae
            filter_upwards with x
            ring
      have hwhole :
          ∫ x, φ x • ((fun y => G y i) - fun y => H y i) x ∂volume = 0 := by
        have hfun : (fun x => φ x • ((fun y => G y i) - fun y => H y i) x) =
            fun x => G x i * φ x - H x i * φ x := by
          funext x
          change φ x * (G x i - H x i) = G x i * φ x - H x i * φ x
          ring
        rw [hfun, integral_sub hGprod hHprod]
        linarith [hpair']
      exact hwhole)
    filter_upwards [hzero] with x hx
    exact sub_eq_zero.mp (hx (Set.mem_univ x))
  have hAll : ∀ᵐ x ∂volume, ∀ i, G x i = H x i := ae_all_iff.2 hcoord
  filter_upwards [hAll] with x hx
  ext i
  exact hx i
where
  hPairing {d : ℕ} {u : GKEK.Phase d → ℝ}
      {G H : GKEK.Phase d → GKEK.Pos d}
      (hG : GKEK.HasWeakMomentumGradientOn Set.univ u G)
      (hH : GKEK.HasWeakMomentumGradientOn Set.univ u H)
      (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hφcompact : HasCompactSupport φ) (i : Fin d) :
      ∫ x, φ x * G x i ∂volume = ∫ x, φ x * H x i ∂volume := by
    let htest : GKEK.IsPhaseTest φ := ⟨hφ, hφcompact⟩
    have hGtest := hG.2.2.2.2 φ htest (subset_univ _) i
    have hHtest := hH.2.2.2.2 φ htest (subset_univ _) i
    have hGtest' : ∫ x, u x * GKEK.phaseMomentumPartial φ i x ∂volume =
        -∫ x, G x i * φ x ∂volume := by simpa using hGtest
    have hHtest' : ∫ x, u x * GKEK.phaseMomentumPartial φ i x ∂volume =
        -∫ x, H x i * φ x ∂volume := by simpa using hHtest
    have hProd : ∫ x, G x i * φ x ∂volume = ∫ x, H x i * φ x ∂volume := by
      linarith [hGtest', hHtest']
    calc
      ∫ x, φ x * G x i ∂volume = ∫ x, G x i * φ x ∂volume := by
        apply integral_congr_ae
        filter_upwards with x
        ring
      _ = ∫ x, H x i * φ x ∂volume := hProd
      _ = ∫ x, φ x * H x i ∂volume := by
        apply integral_congr_ae
        filter_upwards with x
        ring

/-- Dirichlet energy and localized energy identity for a finite compactly supported signed measure
source (Lemma (ca:lem:kinetic-energy). -/
theorem kineticEnergy {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (u : GKEK.Phase d → ℝ)
    (σ : GKEK.SignedRadonMeasureOn Set.univ)
    (hσ : GKEK.IsFiniteCompactlySupportedSignedRadonMeasureOn σ)
    (hbounded : ∃ C : ℝ, ∀ x, |u x| ≤ C)
    (hcontinuous : Continuous u)
    (heq : GKEK.GibbsWeightedDistributionEquationOn .forward Set.univ U γ ε u σ) :
    ∃ G : GKEK.Phase d → GKEK.Pos d,
      GKEK.HasWeakMomentumGradientOn Set.univ u G ∧
      MemLp G (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧
      GKEK.kineticEnergy U γ ε G = GKEK.signedRadonPairing σ u ∧
      ∀ χ, GKEK.IsPhaseTest χ → (∀ x, 0 ≤ χ x) →
        γ * ε * ∫ x, χ x * ‖G x‖ ^ 2 ∂GKEK.gibbs U ε =
          GKEK.signedRadonPairing σ (fun x => χ x * u x) +
            (1 / 2) * ∫ x, u x ^ 2 *
              GKEK.adjOp U γ ε (fun z => χ z.2) (0, x) ∂GKEK.gibbs U ε := by
  obtain ⟨c, hc, C, hC, hconfLower⟩ := hUconf
  let hconf : GKEK.Internal.Cauchy.QuadraticallyConfined U :=
    ⟨c, C, hc, hC, hconfLower⟩
  obtain ⟨G, hGweak, _hGlocal, hLocalized⟩ :=
    kineticLocalizedEnergy hd U hUlip hU0 ⟨c, hc, C, hC, hconfLower⟩
      γ ε hγ hε u σ hσ hbounded hcontinuous heq
  obtain ⟨H, hHweak, hHmem, hHenergy⟩ :=
    kineticPotentialEnergy hd U hUlip hU0 ⟨c, hc, C, hC, hconfLower⟩
      γ ε hγ hε u σ hσ hbounded hcontinuous heq
  have hGH : G =ᵐ[volume] H := kineticEnergyWeakGradientsAgree hGweak hHweak
  have hGHgibbs : G =ᵐ[GKEK.gibbs U ε] H := by
    have habs : GKEK.gibbs U ε ≪ volume := by
      change volume.withDensity _ ≪ volume
      exact withDensity_absolutelyContinuous volume _
    exact habs hGH
  have hGmem : MemLp G (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
    apply hHmem.congr_norm
      (hHmem.aestronglyMeasurable.congr hGHgibbs.symm)
    filter_upwards [hGHgibbs] with x hx
    simp [hx]
  have henergyEq : GKEK.kineticEnergy U γ ε G = GKEK.kineticEnergy U γ ε H := by
    unfold GKEK.kineticEnergy
    congr 1
    apply integral_congr_ae
    filter_upwards [hGHgibbs] with x hx
    simp [hx]
  refine ⟨G, hGweak, hGmem, ?_, hLocalized⟩
  exact henergyEq.trans hHenergy

end GKEK.Internal.Capacity

end
