/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.CaThmEnergy
public import GeometricKineticEK.Helper.Capacity.CaLemKineticWeakCapacity
public import GeometricKineticEK.Helper.Capacity.CaTerminalEllipsoidLipschitz
public import GeometricKineticEK.Helper.Assembly.EqEkSourceMass
public import GeometricKineticEK.Helper.Wells.EqPotentialSelection
public import GeometricKineticEK.Helper.Wells.EqPotentialSelectionCapacityIdentification

/-! # Smooth kinetic Cauchy--Schwarz identities

The smooth identities step in the proof of equation (cp:eq:kinetic-cs-identities). -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace GKEK.Internal.Diffusive

set_option maxHeartbeats 400000 in
-- The existing ellipsoid-domain closure proof exceeds the default heartbeat budget.
private theorem kineticCsTerminalData {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (lam : ℝ) (q : GKEK.Pos d)
    (A : Set (GKEK.Phase d)) (hA : GKEK.IsTerminal U lam q A) :
    GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure A ∧
      A ⊆ GKEK.well U lam (GKEK.Phase.mk q 0) ∧
      ∃ r : ℝ, 0 < r ∧ Metric.ball (GKEK.Phase.mk q 0) r ⊆ A := by
  rcases hA with ⟨⟨θ, r, hθ, hr, hEllipsoid⟩, hWell⟩
  subst A
  refine ⟨GKEK.Internal.Capacity.tiltedEllipsoidDomainClosure hd q θ r hθ hr,
    hWell, ?_⟩
  have hqcont : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (fun x : GKEK.Phase d =>
      (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d) x).1)
    exact continuous_fst.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hpcont : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (fun x : GKEK.Phase d =>
      (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d) x).2)
    exact continuous_snd.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hqminus : Continuous (fun x : GKEK.Phase d => x.q - q) :=
    hqcont.sub continuous_const
  have htheta : Continuous (fun _ : GKEK.Phase d => θ) := continuous_const
  have hpshear : Continuous (fun x : GKEK.Phase d => x.p + θ • (x.q - q)) :=
    hpcont.add (htheta.smul hqminus)
  have hf : Continuous (fun x : GKEK.Phase d =>
      ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2) :=
    (hqminus.norm.pow 2).add (hpshear.norm.pow 2)
  have hcentre :
      ‖(GKEK.Phase.mk q 0).q - q‖ ^ 2 +
        ‖(GKEK.Phase.mk q 0).p + θ • ((GKEK.Phase.mk q 0).q - q)‖ ^ 2 < r ^ 2 := by
    simpa [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk, sub_self] using
      (sq_pos_of_pos hr)
  have hopen : IsOpen {x : GKEK.Phase d |
      ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 < r ^ 2} :=
    isOpen_lt hf continuous_const
  have hmem : GKEK.Phase.mk q 0 ∈ {x : GKEK.Phase d |
      ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 < r ^ 2} := hcentre
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.mem_nhds_iff.mp (hopen.mem_nhds hmem)
  refine ⟨δ, hδ, ?_⟩
  intro x hx
  have hx' := hball hx
  change ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 < r ^ 2 at hx'
  change ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 ≤ r ^ 2
  exact le_of_lt hx'

/-- **The smooth identities step in the proof of equation (cp:eq:kinetic-cs-identities)**. The
Wells-selected forward potential has one Gibbs momentum gradient witnessing its finite energy,
continuity and almost-everywhere range, and its energy and every compactly supported C²
boundary-lifting pairing equal the common adjoint source mass. -/
theorem kineticCsSmoothIdentities {d : ℕ} (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (qa qb : GKEK.Pos d)
    (hStanding : GKEK.Standing U qa qb) (lam : ℝ)
    (hLevel : GKEK.IsLevel U qa qb lam) (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (hAB : Disjoint A B) (etaA etaB : Measure (GKEK.Phase d))
    (hSource : GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
      (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) etaA etaB) :
    ∃ G : GKEK.Phase d → GKEK.Pos d,
      GKEK.HasWeakMomentumGradientOn Set.univ
          (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) G ∧
        MemLp G (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧
        GKEK.kineticEnergy U γ ε G =
          ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A etaA) ∧
        ContinuousOn (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B)
          ((A ∪ B)ᶜ) ∧
        (∀ᵐ x ∂volume,
          GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ u, GKEK.Internal.Capacity.IsKineticBoundaryC2Lifting A B u →
          ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A etaA) =
            GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε
              (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) u := by
  classical
  have hdPos : 0 < d := by
    by_contra h
    have hd0 : d = 0 := by omega
    subst d
    exact hStanding.ne (Subsingleton.elim _ _)
  have hd : 1 ≤ d := by omega
  rcases hStanding.coercive with ⟨c, hc, C, hconf⟩
  have hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    refine ⟨c, hc, max C 0, le_max_right _ _, ?_⟩
    intro q
    have hC : C ≤ max C 0 := le_max_left _ _
    linarith [hconf q]
  have hUconfined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    obtain ⟨c, hc, C, hC, hconf⟩ := hUconf
    exact ⟨c, C, hc, hC, hconf⟩
  have hqaMin : IsLocalMin U qa := by
    change qa ∈ {q : GKEK.Pos d | IsLocalMin U q}
    rw [hStanding.minima]
    simp
  have hqbMin : IsLocalMin U qb := by
    change qb ∈ {q : GKEK.Pos d | IsLocalMin U q}
    rw [hStanding.minima]
    simp
  have hminima : ∀ q, IsLocalMin U q → q = qa ∨ q = qb := by
    intro q hq
    have hq' : q ∈ ({qa, qb} : Set (GKEK.Pos d)) := by
      change q ∈ {q : GKEK.Pos d | IsLocalMin U q} at hq
      rw [hStanding.minima] at hq
      exact hq
    simpa using hq'
  obtain ⟨hAclosure, hAwell, ⟨rA, hrA, hAball⟩⟩ :=
    kineticCsTerminalData hd U lam qa A hA
  obtain ⟨hBclosure, hBwell, ⟨rB, hrB, hBball⟩⟩ :=
    kineticCsTerminalData hd U lam qb B hB
  let A' : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D} := ⟨A, hAclosure⟩
  let B' : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D} := ⟨B, hBclosure⟩
  obtain ⟨Aenergy, Benergy, hAenergy, hBenergy, hABenergy,
      hkEnergy, hkStarEnergy, hEnergy, hStarEnergy, μAEnergy, μBEnergy,
      ηAEnergy, ηBEnergy, G, hpointEnergy, hRangeEnergy, hStationaryEnergy,
      hContinuousEnergy, hHolderEnergy, hFiniteMuAEnergy, hFiniteMuBEnergy,
      hFiniteEtaAEnergy, hFiniteEtaBEnergy, hSupportMuAEnergy, hSupportMuBEnergy,
      hSupportEtaAEnergy, hSupportEtaBEnergy, hForwardEnergy, hAdjointEnergy,
      hlimMuAEnergy, hlimMuBEnergy, hlimEtaAEnergy, hlimEtaBEnergy,
      hsourceMassEqEnergy, hGradEnergy, hMemGradEnergy, hMassEnergy,
      hExteriorEnergy, htermAEnergy, htermBEnergy, hpositive⟩ :=
    GKEK.Internal.Capacity.energyTheorem hd U hStanding.lip hStanding.nonneg hUconf
      γ ε hγ hε qa qb lam A B hA hB hStanding.ne hAB
  have hselEnergy : ∀ x,
      GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x = hEnergy x := by
    simpa only [hAenergy, hBenergy] using
      (GKEK.Internal.Wells.potentialSelectionCapacityIdentification hdPos U
        hStanding.lip hStanding.nonneg hUconfined qa qb hqaMin hqbMin hStanding.ne hminima
        γ ε lam rA rB hγ hε hrA hrB Aenergy Benergy hABenergy
        (by simpa only [hAenergy] using hAball)
        (by simpa only [hBenergy] using hBball)
        (by simpa only [hAenergy] using hAwell)
        (by simpa only [hBenergy] using hBwell)
        .forward hkEnergy hEnergy (fun k => (hStationaryEnergy k).1)
        (fun x => (hpointEnergy x).1))
  have hEnergyEqSel : hEnergy =
      GKEK.Internal.Wells.selectedForwardPotential U γ ε A B := funext hselEnergy |>.symm
  rcases hSource with
    ⟨hFiniteEtaA, hFiniteEtaB, hSupportEtaA, hSupportEtaB, hBzero,
      hAdjointSource, hSourceUnique⟩
  have hpairForwardEnergySelected : ∀ φ, GKEK.IsPhaseTest φ →
      GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε
        (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) φ =
          (∫ x, φ x ∂μAEnergy) - ∫ x, φ x ∂μBEnergy := by
    intro φ hφ
    rw [← hEnergyEqSel]
    exact hForwardEnergy φ hφ
  have hmassCommonEnergy := GKEK.Internal.Assembly.sourceMassCommon U qa qb
    hStanding γ ε hγ hε lam hLevel A B hAclosure hBclosure hAB hAwell hBwell
    ⟨rA, hrA, hAball⟩ ⟨rB, hrB, hBball⟩ μAEnergy μBEnergy etaA etaB
    ⟨hFiniteMuAEnergy, hFiniteMuBEnergy, hFiniteEtaA, hFiniteEtaB⟩
    ⟨hSupportMuAEnergy, hSupportEtaA, hSupportMuBEnergy, hSupportEtaB⟩
    hpairForwardEnergySelected hAdjointSource
  have hmassEnergySource :
      GKEK.Internal.Assembly.sourceCapacityMass A etaA =
        GKEK.Internal.Assembly.sourceCapacityMass A μAEnergy := by
    simpa only [GKEK.Internal.Assembly.sourceCapacityMass] using hmassCommonEnergy
  have henergySource : GKEK.kineticEnergy U γ ε G =
      ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A etaA) := by
    calc
      GKEK.kineticEnergy U γ ε G =
          ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A μAEnergy) :=
        hMassEnergy.symm
      _ = ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A etaA) :=
        congrArg ENNReal.toReal hmassEnergySource.symm
  have hAB' : Disjoint A'.1 B'.1 := hAB
  obtain ⟨hk, hkStar, Gk, GStarK, hstationary, hgrad, hsoftMass, hpairF,
      hpairStar, ⟨Cε, hCε, henergyBound⟩, _, uFamily, uStarFamily, _, _, _,
      h, hStar, ARef, BRef, -, -, hkRef, hRef, uRef, -, -, -, -, -, -, -, hpoint,
      hL2, hL2Star, hrange, ⟨GWeak, GStarWeak, hGWeak, -, -, -⟩,
      htermA, htermB, htermAStar, htermBStar, hholderWeak,
      μA, μB, ηA, ηB, hfiniteA, hfiniteB, hfiniteηA, hfiniteηB,
      -, -, -, -, hcontA, hcontB, hcontηA, hcontηB,
      hfrontA, hfrontB, hfrontηA, hfrontηB, hC2F, hC2Star,
      hsourceMassEq, hC2Lifting, -, -⟩ :=
    GKEK.Internal.Capacity.kineticWeakCapacity hd U hStanding.lip hStanding.nonneg
      hUconf γ ε hγ hε A' B' hAB'
  have hselWeak : ∀ x,
      GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x = h x := by
    simpa only [A', B'] using
      (GKEK.Internal.Wells.potentialSelectionCapacityIdentification hdPos U
        hStanding.lip hStanding.nonneg hUconfined qa qb hqaMin hqbMin hStanding.ne hminima
        γ ε lam rA rB hγ hε hrA hrB A' B' hAB'
        (by simpa [A'] using hAball) (by simpa [B'] using hBball)
        (by simpa [A'] using hAwell) (by simpa [B'] using hBwell)
        .forward hk h (fun k => (hstationary k).1) (fun x => (hpoint x).1))
  have hWeakEqSel : h =
      GKEK.Internal.Wells.selectedForwardPotential U γ ε A B := funext hselWeak |>.symm
  have hpairForwardWeakSelected : ∀ φ, GKEK.IsPhaseTest φ →
      GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε
        (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) φ =
          (∫ x, φ x ∂μA) - ∫ x, φ x ∂μB := by
    intro φ hφ
    have hφC2 : GKEK.IsPhaseC2Test φ :=
      ⟨hφ.1.of_le (WithTop.coe_le_coe.mpr le_top), hφ.2⟩
    rw [← hWeakEqSel]
    exact hC2F φ hφC2
  have hmassCommonWeak := GKEK.Internal.Assembly.sourceMassCommon U qa qb
    hStanding γ ε hγ hε lam hLevel A B hAclosure hBclosure hAB hAwell hBwell
    ⟨rA, hrA, hAball⟩ ⟨rB, hrB, hBball⟩ μA μB etaA etaB
    ⟨hfiniteA, hfiniteB, hFiniteEtaA, hFiniteEtaB⟩
    ⟨hfrontA, hSupportEtaA, hfrontB, hSupportEtaB⟩
    hpairForwardWeakSelected hAdjointSource
  have hmassCommonWeak' :
      GKEK.Internal.Assembly.sourceCapacityMass A etaA =
        GKEK.Internal.Assembly.sourceCapacityMass A μA := by
    simpa only [GKEK.Internal.Assembly.sourceCapacityMass] using hmassCommonWeak
  have henergyGradSelected :
      GKEK.HasWeakMomentumGradientOn Set.univ
        (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) G := by
    rw [← hEnergyEqSel]
    exact hGradEnergy
  have hcontinuousSelected :
      ContinuousOn (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B)
        ((A ∪ B)ᶜ) := by
    rw [← hEnergyEqSel]
    exact hContinuousEnergy.continuousOn
  have haeRangeSelected : ∀ᵐ x ∂volume,
      GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [] with x
    rw [← hEnergyEqSel]
    exact ⟨(hRangeEnergy x).1, (hRangeEnergy x).2.1⟩
  refine ⟨G, henergyGradSelected, hMemGradEnergy, henergySource,
    hcontinuousSelected, haeRangeSelected, ?_⟩
  intro u hu
  calc
    ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A etaA) =
        ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A μA) :=
      congrArg ENNReal.toReal hmassCommonWeak'
    _ = GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε h u :=
      (hC2Lifting u hu).1
    _ = GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε
        (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) u := by
      rw [hWeakEqSel]

end GKEK.Internal.Diffusive

end
