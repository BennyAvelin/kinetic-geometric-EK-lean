/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.ShEqConfigurationFlux

/-!
# The common source mass is bounded by every configuration cut
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Cusp

/-- The all cuts infimum step in the proof of Theorem (sh:thm:capacity). The finite-area flux
estimate is applied to the same selected source family at each positive noise, and then passed to
the full cut infimum. -/
theorem cuspAllCutsInfimumBound {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (_hsharp : CuspSharpProfile geo.unstable) (hstand : GKEK.Standing U qa qb)
    (lam γ : ℝ) (_hlam : lam < geo.height) (hlevel : GKEK.IsLevel U qa qb lam)
    (hγ : 0 < γ) (A B : Set (Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B) (hAB : Disjoint A B)
    (_force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y)) :
    ∃ μA μB ηA ηB : ℝ → Measure (Phase d),
      (∀ ε, 0 < ε →
        IsFiniteMeasure (μA ε) ∧ IsFiniteMeasure (μB ε) ∧
        IsFiniteMeasure (ηA ε) ∧ IsFiniteMeasure (ηB ε) ∧
        μA ε ((frontier A)ᶜ) = 0 ∧ μB ε ((frontier B)ᶜ) = 0 ∧
        ηA ε ((frontier A)ᶜ) = 0 ∧ ηB ε ((frontier B)ᶜ) = 0 ∧
        (∀ φ, GKEK.IsPhaseTest φ →
          GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε
            (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) φ =
              (∫ x, φ x ∂(μA ε)) - ∫ x, φ x ∂(μB ε)) ∧
        GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
          (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) (ηA ε) (ηB ε) ∧
        GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) = μA ε (frontier A)) ∧
      ∀ ε, 0 < ε →
        GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) ≤ GKEK.capCusp hd U A B ε ∧
        ∀ S, S ∈ GKEK.configCuts hd U A B →
          GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) ≤
            ENNReal.ofReal (ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2)) *
              ∫⁻ q in S, ENNReal.ofReal (Real.exp (-U q / ε)) ∂μHE[d - 1] := by
  classical
  let hSources : ∀ e : {ε : ℝ // 0 < ε},
      ∃ μA μB ηA ηB : Measure (Phase d),
        IsFiniteMeasure μA ∧ IsFiniteMeasure μB ∧ IsFiniteMeasure ηA ∧ IsFiniteMeasure ηB ∧
        μA ((frontier A)ᶜ) = 0 ∧ μB ((frontier B)ᶜ) = 0 ∧
        ηA ((frontier A)ᶜ) = 0 ∧ ηB ((frontier B)ᶜ) = 0 ∧
        (∀ φ, GKEK.IsPhaseTest φ →
          GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ e.1
            (GKEK.Internal.Wells.selectedForwardPotential U γ e.1 A B) φ =
              (∫ x, φ x ∂μA) - ∫ x, φ x ∂μB) ∧
        GKEK.Internal.Assembly.IsAdjointBoundarySource U γ e.1 A B
          (GKEK.Internal.Wells.selectedAdjointPotential U γ e.1 A B) ηA ηB ∧
        GKEK.Internal.Assembly.sourceCapacityMass A ηA = μA (frontier A) ∧
        GKEK.Internal.Assembly.sourceCapacityMass A ηA < ⊤ ∧
        Continuous (GKEK.Internal.Wells.selectedForwardPotential U γ e.1 A B) ∧
        (∀ x, 0 ≤ GKEK.Internal.Wells.selectedForwardPotential U γ e.1 A B x ∧
          GKEK.Internal.Wells.selectedForwardPotential U γ e.1 A B x ≤ 1) ∧
        ∀ O, IsOpen O → GKEK.IsC1Domain O hd → GKEK.projQ A ⊆ O →
          GKEK.projQ B ⊆ (closure O)ᶜ →
          (∫⁻ q in frontier O, ENNReal.ofReal (Real.exp (-U q / e.1)) ∂μHE[d - 1] < ⊤) →
          ∃ ν, CuspOutwardUnitNormal O hd ν ∧
            ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A ηA) =
              ∫ q in frontier O, inner ℝ
                ((cuspCurrentData U e.1
                  (GKEK.Internal.Wells.selectedForwardPotential U γ e.1 A B)).current q)
                (ν q) ∂μHE[d - 1] ∧
            ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A ηA) ≤
              (cuspCurrentData U e.1
                (GKEK.Internal.Wells.selectedForwardPotential U γ e.1 A B)).prefactor *
                ∫ q in frontier O, Real.exp (-U q / e.1) ∂μHE[d - 1] := by
    intro e
    exact cuspConfigurationFluxIdentity hd U qa qb hstand lam γ e.1 hlevel hγ e.2 A B hA hB hAB
  choose μA₀ μB₀ ηA₀ ηB₀ hData using hSources
  let μA : ℝ → Measure (Phase d) := fun ε =>
    if hε : 0 < ε then μA₀ ⟨ε, hε⟩ else 0
  let μB : ℝ → Measure (Phase d) := fun ε =>
    if hε : 0 < ε then μB₀ ⟨ε, hε⟩ else 0
  let ηA : ℝ → Measure (Phase d) := fun ε =>
    if hε : 0 < ε then ηA₀ ⟨ε, hε⟩ else 0
  let ηB : ℝ → Measure (Phase d) := fun ε =>
    if hε : 0 < ε then ηB₀ ⟨ε, hε⟩ else 0
  refine ⟨μA, μB, ηA, ηB, ?_, ?_⟩
  · intro ε hε
    rcases hData ⟨ε, hε⟩ with
      ⟨hμAfinite, hμBfinite, hηAfinite, hηBfinite, hμAsupp, hμBsupp, hηAsupp, hηBsupp,
        hforward, hadjoint, hmass, hmassFinite, hcontinuous, hrange, hflux⟩
    simp only [μA, μB, ηA, ηB, dite_eq_left hε]
    exact ⟨hμAfinite, hμBfinite, hηAfinite, hηBfinite, hμAsupp, hμBsupp, hηAsupp, hηBsupp,
      hforward, hadjoint, hmass⟩
  · intro ε hε
    rcases hData ⟨ε, hε⟩ with
      ⟨hμAfinite, hμBfinite, hηAfinite, hηBfinite, hμAsupp, hμBsupp, hηAsupp, hηBsupp,
        hforward, hadjoint, hmass, hmassFinite, hcontinuous, hrange, hflux⟩
    simp only [ηA, dite_eq_left hε]
    let κ : ℝ := ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2)
    let K : ℝ≥0∞ := ENNReal.ofReal κ
    have hκ : 0 < κ := by
      dsimp [κ]
      positivity
    have hKpos : 0 < K := ENNReal.ofReal_pos.mpr hκ
    have hKne : K ≠ 0 := ne_of_gt hKpos
    have hKtop : K ≠ ⊤ := by simp [K]
    have hcut : ∀ S, S ∈ GKEK.configCuts hd U A B →
        GKEK.Internal.Assembly.sourceCapacityMass A (ηA₀ ⟨ε, hε⟩) ≤
          K * ∫⁻ q in S, ENNReal.ofReal (Real.exp (-U q / ε)) ∂μHE[d - 1] := by
      intro S hS
      rcases hS with ⟨O, hSO, hC1, hAO, hBO, hEventually⟩
      subst S
      let area : ℝ≥0∞ :=
        ∫⁻ q in frontier O, ENNReal.ofReal (Real.exp (-U q / ε)) ∂μHE[d - 1]
      change GKEK.Internal.Assembly.sourceCapacityMass A (ηA₀ ⟨ε, hε⟩) ≤ K * area
      by_cases hArea : area < ⊤
      · obtain ⟨ν, hν, hfluxEq, hfluxBound⟩ :=
          hflux O hC1.1 hC1 hAO hBO (by simpa [area] using hArea)
        have hweightContinuous : Continuous (fun q : Pos d => Real.exp (-U q / ε)) := by
          have hUcont : Continuous U := hstand.lip.continuous
          fun_prop
        have hrealArea :
            (∫ q in frontier O, Real.exp (-U q / ε) ∂μHE[d - 1]) = area.toReal := by
          simpa only [area] using
            (MeasureTheory.integral_eq_lintegral_of_nonneg_ae
              (μ := μHE[d - 1].restrict (frontier O))
              (f := fun q : Pos d => Real.exp (-U q / ε))
              (ae_of_all _ fun q => (Real.exp_pos _).le)
              hweightContinuous.aestronglyMeasurable)
        have hmassENN :
            GKEK.Internal.Assembly.sourceCapacityMass A (ηA₀ ⟨ε, hε⟩) ≤ K * area := by
          calc
            GKEK.Internal.Assembly.sourceCapacityMass A (ηA₀ ⟨ε, hε⟩) =
                ENNReal.ofReal
                  (ENNReal.toReal
                    (GKEK.Internal.Assembly.sourceCapacityMass A (ηA₀ ⟨ε, hε⟩))) :=
              (ENNReal.ofReal_toReal (ne_of_lt hmassFinite)).symm
            _ ≤ ENNReal.ofReal
                (κ * ∫ q in frontier O, Real.exp (-U q / ε) ∂μHE[d - 1]) :=
              ENNReal.ofReal_le_ofReal (by simpa [κ, cuspCurrentData] using hfluxBound)
            _ = K * area := by
              rw [ENNReal.ofReal_mul (le_of_lt hκ), hrealArea,
                ENNReal.ofReal_toReal (ne_of_lt (by simpa [area] using hArea))]
        simpa [K] using hmassENN
      · have hAreaTop : area = ⊤ := by
          apply le_antisymm le_top
          exact le_of_not_gt hArea
        rw [hAreaTop]
        simp [K, hKne]
    have hdivInf :
        GKEK.Internal.Assembly.sourceCapacityMass A (ηA₀ ⟨ε, hε⟩) / K ≤
          ⨅ S ∈ GKEK.configCuts hd U A B,
            ∫⁻ q in S, ENNReal.ofReal (Real.exp (-U q / ε)) ∂μHE[d - 1] := by
      apply le_iInf
      intro S
      apply le_iInf
      intro hS
      apply (ENNReal.div_le_iff hKne hKtop).2
      simpa [mul_comm] using hcut S hS
    have hmassInf :
        GKEK.Internal.Assembly.sourceCapacityMass A (ηA₀ ⟨ε, hε⟩) ≤
          (⨅ S ∈ GKEK.configCuts hd U A B,
            ∫⁻ q in S, ENNReal.ofReal (Real.exp (-U q / ε)) ∂μHE[d - 1]) * K :=
      (ENNReal.div_le_iff hKne hKtop).1 hdivInf
    constructor
    · have hmassInf' :
          GKEK.Internal.Assembly.sourceCapacityMass A (ηA₀ ⟨ε, hε⟩) ≤
            K * (⨅ S ∈ GKEK.configCuts hd U A B,
              ∫⁻ q in S, ENNReal.ofReal (Real.exp (-U q / ε)) ∂μHE[d - 1]) := by
        calc
          GKEK.Internal.Assembly.sourceCapacityMass A (ηA₀ ⟨ε, hε⟩) ≤
              (⨅ S ∈ GKEK.configCuts hd U A B,
                ∫⁻ q in S, ENNReal.ofReal (Real.exp (-U q / ε)) ∂μHE[d - 1]) * K := hmassInf
          _ = _ := mul_comm _ _
      change GKEK.Internal.Assembly.sourceCapacityMass A (ηA₀ ⟨ε, hε⟩) ≤
        ENNReal.ofReal (ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2)) *
          (⨅ S ∈ GKEK.configCuts hd U A B,
            ∫⁻ q in S, ENNReal.ofReal (Real.exp (-U q / ε)) ∂μHE[d - 1])
      simpa only [K, κ] using hmassInf'
    · intro S hS
      exact hcut S hS

end GKEK.Internal.Cusp

end
