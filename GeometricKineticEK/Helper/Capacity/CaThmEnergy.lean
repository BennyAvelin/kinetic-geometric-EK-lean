/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.CaLemKineticContinuity
public import GeometricKineticEK.Helper.Capacity.CaEqKineticMainEnergy
public import GeometricKineticEK.Helper.Capacity.CaThmEnergyStrictPositivity
public import GeometricKineticEK.Helper.Capacity.CaTerminalEllipsoidLipschitz
public import GeometricKineticEK.Helper.Capacity.CaLemKineticRegularity
public import
  GeometricKineticEK.Helper.Capacity.CaLemKineticWeakCapacityPointwiseTerminalInteriors
public import GeometricKineticEK.Helper.Capacity.CaLemKineticWeakCapacity
public import GeometricKineticEK.Helper.Capacity.CaLemKineticSelectedFamily
public import GeometricKineticEK.Helper.Capacity.CaLemKineticSelectedFamilyIdentification

/-! # Forward equilibrium energy and positive capacity

Theorem (ca:thm:energy). -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Capacity

private theorem energyTheoremIntegralOne {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsFiniteMeasure ν] (S : Set α) (hν : ν Sᶜ = 0)
    (f : α → ℝ) (hf : ∀ x ∈ S, f x = 1) :
    ∫ x, f x ∂ν = (ν S).toReal := by
  have hae : f =ᵐ[ν] fun _ => (1 : ℝ) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hν] with x hx
    exact hf x (by simpa using hx)
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one,
    measureReal_def, measure_congr (ae_eq_univ.mpr hν)]

private theorem energyTheoremIntegralZero {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (S : Set α) (hν : ν Sᶜ = 0)
    (f : α → ℝ) (hf : ∀ x ∈ S, f x = 0) :
    ∫ x, f x ∂ν = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hν] with x hx
  exact hf x (by simpa using hx)

set_option linter.style.haveILetI false in
/-- **Theorem (ca:thm:energy)**. The forward equilibrium family has a continuous hard limit, finite
boundary source measures, and a global Gibbs momentum energy equal to its exterior Dirichlet energy
and strictly positive capacity. -/
theorem energyTheorem {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip :
  LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q) (hUconf : ∃ c : ℝ, 0 < c ∧ ∃
  C : ℝ, 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q) (γ ε : ℝ) (hγ : 0 < γ) (hε
  : 0 < ε) (qa qb : GKEK.Pos d) (lam : ℝ) (A B : Set (GKEK.Phase d)) (hA
  : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B) (hqab
  : qa ≠ qb) (hdisj : Disjoint A B) : ∃ (A' B' : {D : Set (GKEK.Phase d)
  // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D}), A'.1 =
  A ∧ B'.1 = B ∧ ∃ hAB' : Disjoint A'.1 B'.1, ∃ (hk hkStar : {r : ℝ // 0
  < r} → {f : C(GKEK.Phase d, ℝ) // ∀ x, 0 ≤ f x ∧ f x ≤ 1}) (h hStar :
  GKEK.Phase d → ℝ) (μA μB ηA ηB : Measure (GKEK.Phase d)) (G :
  GKEK.Phase d → GKEK.Pos d), (∀ x, Tendsto (fun k => (hk k).1 x) atTop
  (𝓝 (h x)) ∧ Tendsto (fun k => (hkStar k).1 x) atTop (𝓝 (hStar x))) ∧
  (∀ x, 0 ≤ h x ∧ h x ≤ 1 ∧ 0 ≤ hStar x ∧ hStar x ≤ 1) ∧ (∀ k,
  GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε (hk k).1
  (fun x => k.1 * A'.1.indicator (fun _ => (1:ℝ)) x - k.1 * (interior
  A'.1 ∪ interior B'.1).indicator (fun _ => (1:ℝ)) x * (hk k).1 x) ∧
  GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε (hkStar
  k).1 (fun x => k.1 * A'.1.indicator (fun _ => (1:ℝ)) x - k.1 *
  (interior A'.1 ∪ interior B'.1).indicator (fun _ => (1:ℝ)) x * (hkStar
  k).1 x)) ∧ Continuous h ∧ (∀ K, IsCompact K → K ⊆ (A ∪ B)ᶜ → ∃ C α :
  ℝ, 0 < α ∧ ∀ x y, x ∈ K → y ∈ K → |h x - h y| ≤ C * dist x y ^ α) ∧
  IsFiniteMeasure μA ∧ IsFiniteMeasure μB ∧ IsFiniteMeasure ηA ∧
  IsFiniteMeasure ηB ∧ μA (frontier A)ᶜ = 0 ∧ μB (frontier B)ᶜ = 0 ∧ ηA
  (frontier A)ᶜ = 0 ∧ ηB (frontier B)ᶜ = 0 ∧ (∀ φ, GKEK.IsPhaseTest φ →
  GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε h φ = ∫ x,
  φ x ∂μA - ∫ x, φ x ∂μB) ∧ (∀ φ, GKEK.IsPhaseTest φ →
  GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε hStar φ = ∫
  x, φ x ∂ηA - ∫ x, φ x ∂ηB) ∧ (∀ f : GKEK.Phase d → ℝ, Continuous f →
  Tendsto (fun k => ∫ x, f x
  ∂(GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ
  hγ ε hε A' B' hAB' k (hk k) (hkStar k)).1) atTop (𝓝 (∫ x, f x ∂μA))) ∧
  (∀ f : GKEK.Phase d → ℝ, Continuous f → Tendsto (fun k => ∫ x, f x
  ∂(GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ
  hγ ε hε A' B' hAB' k (hk k) (hkStar k)).2.1) atTop (𝓝 (∫ x, f x ∂μB)))
  ∧ (∀ f : GKEK.Phase d → ℝ, Continuous f → Tendsto (fun k => ∫ x, f x
  ∂(GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ
  hγ ε hε A' B' hAB' k (hk k) (hkStar k)).2.2.1) atTop (𝓝 (∫ x, f x
  ∂ηA))) ∧ (∀ f : GKEK.Phase d → ℝ, Continuous f → Tendsto (fun k => ∫
  x, f x ∂(GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0
  hUconf γ hγ ε hε A' B' hAB' k (hk k) (hkStar k)).2.2.2) atTop (𝓝 (∫ x,
  f x ∂ηB))) ∧ GKEK.Internal.Assembly.sourceCapacityMass A μA =
  GKEK.Internal.Assembly.sourceCapacityMass A ηA ∧
  GKEK.HasWeakMomentumGradientOn Set.univ h G ∧ MemLp G (2 : ℝ≥0∞)
  (GKEK.gibbs U ε) ∧ ENNReal.toReal
  (GKEK.Internal.Assembly.sourceCapacityMass A μA) = GKEK.kineticEnergy
  U γ ε G ∧ GKEK.kineticEnergy U γ ε G = γ * ε * ∫ x in (A ∪ B)ᶜ, ‖G
  x‖^2 * GKEK.gibbsDensity U ε x ∂volume ∧ (∀ z ∈ frontier A, h z = 1 ∧
  Tendsto h (𝓝 z) (𝓝 1)) ∧ (∀ z ∈ frontier B, h z = 0 ∧ Tendsto h (𝓝 z)
  (𝓝 0)) ∧ 0 < ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass
  A μA)
  := by
  classical
  have hAcl : IsBoundedLipschitzDomainClosure A := by
    obtain ⟨⟨θ, r, hθ, hr, hAeq⟩, -⟩ := hA
    rw [hAeq]
    exact tiltedEllipsoidDomainClosure hd qa θ r hθ hr
  have hBcl : IsBoundedLipschitzDomainClosure B := by
    obtain ⟨⟨θ, r, hθ, hr, hBeq⟩, -⟩ := hB
    rw [hBeq]
    exact tiltedEllipsoidDomainClosure hd qb θ r hθ hr
  let A' : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D} := ⟨A, hAcl⟩
  let B' : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D} := ⟨B, hBcl⟩
  have hAB' : Disjoint A'.1 B'.1 := hdisj
  obtain ⟨hk, hkStar, Gk, GStarK, hstationary, hgrad, hsoftMass, hpairF, hpairStar,
      ⟨Cε, hCε, henergyBound⟩, _, u, uStar, _, _, _,
      h, hStar, ARef, BRef, -, -, hkRef, hRef, uRef, -, -, -, -, -, -, -,
      hpoint, hL2, hL2Star, hrange, ⟨GWeak, GStarWeak, hGWeak, -, -, -⟩,
      htermA, htermB, htermAStar, htermBStar, hholderWeak,
      μA, μB, ηA, ηB, hfiniteA, hfiniteB, hfiniteηA, hfiniteηB,
      -, -, -, -, hcontA, hcontB, hcontηA, hcontηB,
      hfrontA, hfrontB, hfrontηA, hfrontηB, hC2F, hC2Star, hsourceMassEq, -, -, -⟩ :=
    kineticWeakCapacity hd U hUlip hU0 hUconf γ ε hγ hε A' B' hAB'
  obtain ⟨hkMain, hMain, μAMain, μBMain, GMain,
      hpointMain, hstationaryMain, hrangeMain, hfiniteAMain, hfiniteBMain,
      hfrontAMain, hfrontBMain, hpairMain, hgradMain, hGMainMem,
      hmassMain, hExteriorMain⟩ :=
    kineticMainEnergy hd U hUlip hU0 hUconf γ ε hγ hε qa qb lam A B hA hB hqab hdisj
  obtain ⟨hkCont, hCont, hpointCont, hstationaryCont, hrangeCont,
      hcontinuousCont, hholderCont, hhomogeneousCont⟩ :=
    kineticContinuity hd U hUlip hU0 hUconf γ ε hγ hε qa qb lam A B hA hB hqab hdisj
  have hIdentWeakCont := kineticSelectedFamilyPointwiseIdentification hd U hUlip hU0 hUconf
    γ ε hγ hε A' B' hAB' .forward hk hkCont h hCont
    (fun k => hstationary k |>.1) hstationaryCont
    (fun x => hpoint x |>.1) hpointCont
  have hIdentMainCont := kineticSelectedFamilyPointwiseIdentification hd U hUlip hU0 hUconf
    γ ε hγ hε A' B' hAB' .forward hkMain hkCont hMain hCont
    hstationaryMain hstationaryCont hpointMain hpointCont
  have hWeakEqCont : h = hCont := funext hIdentWeakCont.2
  have hMainEqCont : hMain = hCont := funext hIdentMainCont.2
  have hWeakEqMain : h = hMain := by
    funext x
    exact (hIdentWeakCont.2 x).trans (hIdentMainCont.2 x).symm
  have hcontinuous : Continuous h := by
    rw [hWeakEqCont]
    exact hcontinuousCont
  have hholder : ∀ K, IsCompact K → K ⊆ (A ∪ B)ᶜ →
      ∃ C α : ℝ, 0 < α ∧ ∀ x y, x ∈ K → y ∈ K → |h x - h y| ≤ C * dist x y
        ^ α := by
    intro K hK hKext
    obtain ⟨C, α, hα, hbound⟩ := hholderCont K hK hKext
    refine ⟨C, α, hα, ?_⟩
    intro x y hx hy
    simpa only [hWeakEqCont] using hbound x y hx hy
  have hpenaltyBound : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ k : {r : ℝ // 0 < r}, 0 < k.1 →
      k.1 * (∫ x in A, (1 - (hk k).1 x) ^ 2 ∂GKEK.gibbs U ε) +
        k.1 * (∫ x in B, ((hk k).1 x) ^ 2 ∂GKEK.gibbs U ε) ≤ C₀ := by
    refine ⟨Cε, hCε, fun k _ => ?_⟩
    have henergyNonneg : 0 ≤ GKEK.kineticEnergy U γ ε (Gk k) := by
      unfold GKEK.kineticEnergy
      exact mul_nonneg (mul_nonneg hγ.le hε.le)
        (integral_nonneg fun _ => sq_nonneg _)
    have hbound := (henergyBound k).1
    change GKEK.kineticEnergy U γ ε (Gk k) +
      k.1 * (∫ x in A, (1 - (hk k).1 x) ^ 2 ∂GKEK.gibbs U ε) +
        k.1 * (∫ x in B, ((hk k).1 x) ^ 2 ∂GKEK.gibbs U ε) ≤ Cε at hbound
    linarith
  obtain ⟨-, hfrontAreg, hfrontBreg⟩ :=
    kineticRegularity hd U hUlip hU0 hUconf γ ε hγ hε qa qb lam A' B' hA hB hAB'
      (fun k => (hk k).1) (fun k => (hstationary k).1)
      (fun k x => ⟨((hk k).2 x).1, ((hk k).2 x).2⟩)
      hpenaltyBound h (fun x => (hpoint x).1) hL2
  have hAclosed : IsClosed A := by
    obtain ⟨Ω, -, hAeq⟩ := A'.2
    change IsClosed A'.1
    rw [hAeq]
    exact isClosed_closure
  have hBclosed : IsClosed B := by
    obtain ⟨Ω, -, hBeq⟩ := B'.2
    change IsClosed B'.1
    rw [hBeq]
    exact isClosed_closure
  have hboundaryA : ∀ x ∈ A, h x = 1 := by
    intro x hx
    by_cases hxi : x ∈ interior A
    · exact htermA x hxi
    · exact (hfrontAreg x ⟨subset_closure hx, hxi⟩).1
  have hboundaryB : ∀ x ∈ B, h x = 0 := by
    intro x hx
    by_cases hxi : x ∈ interior B
    · exact htermB x hxi
    · exact (hfrontBreg x ⟨subset_closure hx, hxi⟩).1
  have hWeakGradMain : GKEK.HasWeakMomentumGradientOn Set.univ h GMain := by
    simpa only [hWeakEqMain] using hgradMain
  letI instEnergyTheoremMuAFinite : IsFiniteMeasure μA := hfiniteA
  letI instEnergyTheoremMuBFinite : IsFiniteMeasure μB := hfiniteB
  letI instEnergyTheoremEtaAFinite : IsFiniteMeasure ηA := hfiniteηA
  letI instEnergyTheoremEtaBFinite : IsFiniteMeasure ηB := hfiniteηB
  letI instEnergyTheoremMuAMainFinite : IsFiniteMeasure μAMain := hfiniteAMain
  letI instEnergyTheoremMuBMainFinite : IsFiniteMeasure μBMain := hfiniteBMain
  obtain ⟨f, hf, _⟩ :=
    kineticSelectedFamily hd U hUlip hU0 hUconf γ ε hγ hε A' B' hAB'
  have hfC2 : GKEK.IsPhaseC2Test f :=
    ⟨hf.1.1.of_le (WithTop.coe_le_coe.mpr le_top), hf.1.2⟩
  rcases hf.2 with ⟨OA, OB, hOA, hOB, hAOA, hBOB, hOAB, hfA, hfB⟩
  have hfFrontA : ∀ x ∈ frontier A, f x = 1 := fun x hx =>
    hfA x (hAOA (hAclosed.frontier_subset hx))
  have hfFrontB : ∀ x ∈ frontier B, f x = 0 := fun x hx =>
    hfB x (hBOB (hBclosed.frontier_subset hx))
  have hIntMuA : ∫ x, f x ∂μA = (μA (frontier A)).toReal :=
    energyTheoremIntegralOne μA (frontier A) hfrontA f hfFrontA
  have hIntMuB : ∫ x, f x ∂μB = 0 :=
    energyTheoremIntegralZero μB (frontier B) hfrontB f hfFrontB
  have hIntMuAMain : ∫ x, f x ∂μAMain = (μAMain (frontier A)).toReal :=
    energyTheoremIntegralOne μAMain (frontier A) hfrontAMain f hfFrontA
  have hIntMuBMain : ∫ x, f x ∂μBMain = 0 :=
    energyTheoremIntegralZero μBMain (frontier B) hfrontBMain f hfFrontB
  have hpairCompare :
      (∫ x, f x ∂μA) - ∫ x, f x ∂μB =
        (∫ x, f x ∂μAMain) - ∫ x, f x ∂μBMain := by
    calc
      _ = GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε h f :=
        (hC2F f hfC2).symm
      _ = GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε hMain f := by
        rw [hWeakEqMain]
      _ = _ := hpairMain f hf.1
  rw [hIntMuA, hIntMuB, hIntMuAMain, hIntMuBMain] at hpairCompare
  have hmassReal :
      ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A μA) =
        ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A μAMain) := by
    simpa only [sub_zero, GKEK.Internal.Assembly.sourceCapacityMass] using hpairCompare
  have hmassEnergy :
      ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A μA) =
        GKEK.kineticEnergy U γ ε GMain := by
    rw [hmassReal, hmassMain]
  have hhomogeneous :
      GKEK.WeakNegativeGeneratorEquationOn .forward (A ∪ B)ᶜ U γ ε h (fun _ => 0) := by
    rw [hWeakEqCont]
    exact hhomogeneousCont
  have hpositive := energyStrictPositivity hd U hUlip hU0 hUconf γ ε hγ hε
    qa qb lam A B hA hB hqab hdisj h GMain μA hfiniteA hfrontA
    hWeakGradMain hGMainMem hmassEnergy ⟨hboundaryA, hboundaryB⟩ hcontinuous
    hhomogeneous hExteriorMain
  refine ⟨A', B', rfl, rfl, hAB', hk, hkStar, h, hStar, μA, μB, ηA, ηB, GMain,
    ?_⟩
  have hpairForward : ∀ φ, GKEK.IsPhaseTest φ →
      GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε h φ =
        ∫ x, φ x ∂μA - ∫ x, φ x ∂μB := by
    intro φ hφ
    exact hC2F φ ⟨hφ.1.of_le (WithTop.coe_le_coe.mpr le_top), hφ.2⟩
  have hpairAdjoint : ∀ φ, GKEK.IsPhaseTest φ →
      GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε hStar φ =
        ∫ x, φ x ∂ηA - ∫ x, φ x ∂ηB := by
    intro φ hφ
    exact hC2Star φ ⟨hφ.1.of_le (WithTop.coe_le_coe.mpr le_top), hφ.2⟩
  exact ⟨hpoint, hrange, hstationary, hcontinuous, hholder,
    hfiniteA, hfiniteB, hfiniteηA, hfiniteηB,
    hfrontA, hfrontB, hfrontηA, hfrontηB,
    hpairForward, hpairAdjoint,
    hcontA, hcontB, hcontηA, hcontηB,
    (by
      simpa only [GKEK.Internal.Assembly.sourceCapacityMass] using hsourceMassEq),
    hWeakGradMain, hGMainMem, hmassEnergy, hExteriorMain,
    (fun z hz => hfrontAreg z hz), (fun z hz => hfrontBreg z hz), hpositive⟩

end GKEK.Internal.Capacity

end
