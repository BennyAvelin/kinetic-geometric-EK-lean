/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Helper.Assembly.EncTerminalDisjointness
public import GeometricKineticEK.Helper.Assembly.EqEkSourceMass
public import GeometricKineticEK.Helper.Assembly.PropEkPenaltyLimit
public import GeometricKineticEK.Helper.Assembly.PropEkPenaltyLimitTimeIntegralConvergence
public import GeometricKineticEK.Helper.Assembly.PropEkPenaltyLimitIdentifyInnerLimit
public import GeometricKineticEK.Helper.Capacity.CaThmEnergy
public import GeometricKineticEK.Helper.Capacity.CaTerminalEllipsoidLipschitz
public import GeometricKineticEK.Helper.Wells.EqPotentialSelectionCapacityIdentification

/-! # Finite boundary seed (proof of Proposition (lem:ek-averaging)) -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GKEK.Internal.Assembly

private theorem finiteBoundarySeedTerminalBall {d : ℕ} {U : GKEK.Pos d → ℝ}
    {lam : ℝ} {q : GKEK.Pos d} {A : Set (GKEK.Phase d)}
    (hA : GKEK.IsTerminal U lam q A) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (GKEK.Phase.mk q 0) r ⊆ A := by
  obtain ⟨θ, r, hθ, hr, rfl⟩ := hA.1
  let F : GKEK.Phase d → ℝ := fun x =>
    ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2
  have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => (WithLp.ofLp x).1)
    exact continuous_fst.comp
      (WithLp.prod_continuous_ofLp (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d))
  have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => (WithLp.ofLp x).2)
    exact continuous_snd.comp
      (WithLp.prod_continuous_ofLp (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d))
  have hq' : Continuous (fun x : GKEK.Phase d => x.q - q) := hq.sub continuous_const
  have hp' : Continuous (fun x : GKEK.Phase d => x.p + θ • (x.q - q)) :=
    hp.add (hq'.const_smul θ)
  have hF : Continuous F := by
    dsimp [F]
    exact ((continuous_norm.comp hq').pow 2).add ((continuous_norm.comp hp').pow 2)
  have hopen : IsOpen {x | F x < r ^ 2} := isOpen_lt hF continuous_const
  have hcenter : GKEK.Phase.mk q 0 ∈ {x | F x < r ^ 2} := by
    change F (GKEK.Phase.mk q 0) < r ^ 2
    simpa [F, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using sq_pos_of_pos hr
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hopen _ hcenter
  refine ⟨ρ, hρ, ?_⟩
  intro x hx
  change F x ≤ r ^ 2
  exact le_of_lt (hball hx)

private instance instAssemblyFiniteBoundarySeedAtTopCountablyGenerated :
    (atTop : Filter {k : ℝ // 0 < k}).IsCountablyGenerated := by
  have h : (atTop : Filter (Set.Ioi (0 : ℝ))) =
      comap ((↑) : Set.Ioi (0 : ℝ) → ℝ) atTop := atTop_Ioi_eq 0
  have h' : (comap ((↑) : Set.Ioi (0 : ℝ) → ℝ) (atTop : Filter ℝ)).IsCountablyGenerated :=
    inferInstance
  rw [← h] at h'
  exact h'

set_option linter.style.haveILetI false in
private theorem finiteBoundarySeed_integrableOn
    {d : ℕ} {A B : Set (GKEK.Phase d)} {η : Measure (GKEK.Phase d)}
    (hη : IsFiniteMeasure η) (hFrontCompact : IsCompact (frontier A))
    (hFrontExterior : frontier A ⊆ Bᶜ) {u : GKEK.Phase d → ℝ}
    (hu : ContinuousOn u Bᶜ) : IntegrableOn u (frontier A) η := by
  letI instAssemblyFiniteBoundarySeedSource : IsFiniteMeasure η := hη
  apply (hu.mono hFrontExterior).integrableOn_of_subset_isCompact hFrontCompact
    measurableSet_frontier Subset.rfl
  exact (measure_lt_top η (frontier A)).ne

private theorem finiteBoundarySeed_lintegralOfReal_le
    {d : ℕ} {A B : Set (GKEK.Phase d)} {η : Measure (GKEK.Phase d)}
    (hη : IsFiniteMeasure η) (hFrontCompact : IsCompact (frontier A))
    (hFrontExterior : frontier A ⊆ Bᶜ) {u : GKEK.Phase d → ℝ}
    {R : ℝ} {M : ℝ≥0∞}
    (huRange : ∀ x, 0 ≤ u x) (huCont : ContinuousOn u Bᶜ)
    (hBoundary : (∫ x in frontier A, u x ∂η) = R)
    (hRBound : ENNReal.ofReal R ≤ M) :
    ∫⁻ x in frontier A, ENNReal.ofReal (u x) ∂η ≤ M := by
  have huInt : Integrable u (η.restrict (frontier A)) :=
    finiteBoundarySeed_integrableOn hη hFrontCompact hFrontExterior huCont
  have huNonneg : 0 ≤ᵐ[η.restrict (frontier A)] u :=
    ae_of_all _ fun x => huRange x
  have hIntegral : ENNReal.ofReal (∫ x in frontier A, u x ∂η) =
      ∫⁻ x in frontier A, ENNReal.ofReal (u x) ∂η := by
    rw [← ofReal_integral_eq_lintegral_ofReal huInt huNonneg]
  calc
    ∫⁻ x in frontier A, ENNReal.ofReal (u x) ∂η = ENNReal.ofReal R := by
      rw [← hIntegral, hBoundary]
    _ ≤ M := hRBound

private theorem finiteBoundarySeed_timeIntegral_mono
    {d : ℕ} {B : Set (GKEK.Phase d)}
    (g : ℝ → GKEK.Phase d → ℝ)
    (hgMeas : Measurable (Function.uncurry g))
    (hgOrder : ∀ t s, 0 < t → 0 < s → ∀ x ∉ B,
      0 ≤ g (t + s) x ∧ g (t + s) x ≤ g t x ∧ g t x ≤ 1)
    {x : GKEK.Phase d} (hx : x ∉ B) {S T : ℝ}
    (hS : 0 ≤ S) (hST : S ≤ T) :
    GKEK.Internal.Assembly.killedTimeIntegral g S x ≤
      GKEK.Internal.Assembly.killedTimeIntegral g T x := by
  by_cases hT0 : T = 0
  · have hS0 : S = 0 := by linarith
    subst T
    subst S
    simp [GKEK.Internal.Assembly.killedTimeIntegral]
  have hTpos : 0 < T := lt_of_le_of_ne (show 0 ≤ T from le_trans hS hST) (Ne.symm hT0)
  let f : ℝ → ℝ := fun t => g t x
  have hfMeas : Measurable f := by
    have hmap : Measurable (fun t : ℝ => (t, x)) := measurable_id.prodMk measurable_const
    exact hgMeas.comp hmap
  have hfIntegrableOn : IntegrableOn f (Ioc (0 : ℝ) T) volume := by
    apply Integrable.of_bound hfMeas.aestronglyMeasurable 1
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have horder := hgOrder (t / 2) (t / 2) (by linarith [ht.1])
      (by linarith [ht.1]) x hx
    have hsum : t / 2 + t / 2 = t := by ring
    rw [hsum] at horder
    rw [Real.norm_eq_abs, abs_of_nonneg horder.1]
    exact horder.2.1.trans horder.2.2
  have hfInterval : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hTpos.le).2 hfIntegrableOn
  have hfNonneg : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) T)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have horder := hgOrder (t / 2) (t / 2) (by linarith [ht.1])
      (by linarith [ht.1]) x hx
    have hsum : t / 2 + t / 2 = t := by ring
    rw [hsum] at horder
    exact horder.1
  change (∫ t in (0 : ℝ)..S, f t) ≤ ∫ t in (0 : ℝ)..T, f t
  exact intervalIntegral.integral_mono_interval le_rfl hS hST hfNonneg hfInterval

set_option maxHeartbeats 800000 in
-- The exact dependent target composes the energy/source identities with the infinite-time
-- monotone convergence step and exceeds the ordinary 400000-heartbeat cap during elaboration.
set_option linter.style.haveILetI false in
/-- The finite boundary seed step in the proof of Proposition (lem:ek-averaging). The selected
adjoint source has positive boundary mass, and its finite-time boundary identity passes to the
increasing infinite-time occupation. -/
theorem finiteBoundarySeed {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (A B : Set (GKEK.Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) :
    let wε := GKEK.Internal.Assembly.selectedKilledEvolution w ε
    let uInf := fun x => GKEK.Internal.Assembly.infiniteTimeOccupation wε x
    ∃ ηA ηB : Measure (GKEK.Phase d),
      GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
        (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) ηA ηB ∧
      0 < GKEK.Internal.Assembly.sourceCapacityMass A ηA ∧
      (∫⁻ x in frontier A, uInf x ∂ηA ≤ GKEK.gibbsTotalMass U ε) ∧
      ∃ z, z ∈ frontier A ∧ z ∉ B ∧ uInf z < ⊤ := by
  classical
  dsimp only
  have hdpos : 0 < d := by
    by_contra h
    have hd0 : d = 0 := by omega
    subst d
    exact hU.ne (Subsingleton.elim _ _)
  have hdim : 1 ≤ d := by omega
  have hterm := GKEK.Internal.Assembly.terminalDisjointness U qa qb hU lam hlevel B hB
  have hAB : Disjoint A B := (hterm.2.2.2 A hA).2.1
  have hFrontExterior : frontier A ⊆ Bᶜ := by
    intro x hx hxB
    have hxA : x ∈ A := by
      have hAcl : IsClosed A := (hterm.2.2.2 A hA).1
      simpa [hAcl.closure_eq] using frontier_subset_closure hx
    exact (Set.disjoint_left.mp hAB) hxA hxB
  have hAclosure : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure A := by
    obtain ⟨θ, r, hθ, hr, hEq⟩ := hA.1
    rw [hEq]
    exact GKEK.Internal.Capacity.tiltedEllipsoidDomainClosure hdim qa θ r hθ hr
  have hBclosure : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure B := by
    obtain ⟨θ, r, hθ, hr, hEq⟩ := hB.1
    rw [hEq]
    exact GKEK.Internal.Capacity.tiltedEllipsoidDomainClosure hdim qb θ r hθ hr
  obtain ⟨rA, hrA, hAball⟩ := finiteBoundarySeedTerminalBall hA
  obtain ⟨rB, hrB, hBball⟩ := finiteBoundarySeedTerminalBall hB
  obtain ⟨c, hc, C, hconf⟩ := hU.coercive
  have hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    refine ⟨c, hc, max C 0, le_max_right _ _, ?_⟩
    intro q
    exact (sub_le_sub_left (le_max_left C 0) _).trans (hconf q)
  have hUconfined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    rcases hUconf with ⟨c, hc, C, hC, hconf⟩
    exact ⟨c, C, hc, hC, hconf⟩
  have hqaMin : IsLocalMin U qa := by
    change qa ∈ {q : GKEK.Pos d | IsLocalMin U q}
    rw [hU.minima]
    simp
  have hqbMin : IsLocalMin U qb := by
    change qb ∈ {q : GKEK.Pos d | IsLocalMin U q}
    rw [hU.minima]
    simp
  have hminima : ∀ q, IsLocalMin U q → q = qa ∨ q = qb := by
    intro q hq
    have hq' : q ∈ ({qa, qb} : Set (GKEK.Pos d)) := by
      change q ∈ {q : GKEK.Pos d | IsLocalMin U q} at hq
      rw [hU.minima] at hq
      exact hq
    simpa using hq'
  obtain ⟨Adata, Bdata, hAeq, hBeq, hABdata, hk, hkStar, h, hStar,
      μA, μB, ηAEnergy, ηBEnergy, G, hpoint, hrange, hstationary, hcontinuous,
      hholder, hfiniteμA, hfiniteμB, hfiniteηAEnergy, hfiniteηBEnergy,
      hsupportμA, hsupportμB, hsupportηAEnergy, hsupportηBEnergy,
      hpairForwardEnergy, hpairAdjointEnergy, _, _, _, _, hmassEqEnergy,
      hgradEnergy, hGmemEnergy, hmassEnergy, henergyIdentity,
      hboundaryA, hboundaryB, hpositiveEnergy⟩ :=
    GKEK.Internal.Capacity.energyTheorem hdim U hU.lip hU.nonneg hUconf γ ε hγ hε
      qa qb lam A B hA hB hU.ne hAB
  have hAballData : Metric.ball (GKEK.Phase.mk qa 0) rA ⊆ Adata.1 := by
    simpa [hAeq] using hAball
  have hBballData : Metric.ball (GKEK.Phase.mk qb 0) rB ⊆ Bdata.1 := by
    simpa [hBeq] using hBball
  have hAwellData : Adata.1 ⊆ GKEK.well U lam (GKEK.Phase.mk qa 0) := by
    simpa [hAeq] using hA.2
  have hBwellData : Bdata.1 ⊆ GKEK.well U lam (GKEK.Phase.mk qb 0) := by
    simpa [hBeq] using hB.2
  have hselForward := GKEK.Internal.Wells.potentialSelectionCapacityIdentification
    hdpos U hU.lip hU.nonneg hUconfined qa qb hqaMin hqbMin hU.ne hminima γ ε lam rA rB
    hγ hε hrA hrB Adata Bdata hABdata hAballData hBballData hAwellData hBwellData
    .forward hk h (fun k => (hstationary k).1) (fun x => (hpoint x).1)
  have hselAdjoint := GKEK.Internal.Wells.potentialSelectionCapacityIdentification
    hdpos U hU.lip hU.nonneg hUconfined qa qb hqaMin hqbMin hU.ne hminima γ ε lam rA rB
    hγ hε hrA hrB Adata Bdata hABdata hAballData hBballData hAwellData hBwellData
    .adjoint hkStar hStar (fun k => (hstationary k).2) (fun x => (hpoint x).2)
  have hselForwardAB : GKEK.Internal.Wells.selectedForwardPotential U γ ε A B = h := by
    funext x
    simpa [hAeq, hBeq] using hselForward x
  have hselAdjointAB : GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B = hStar := by
    funext x
    simpa [hAeq, hBeq] using hselAdjoint.1 x
  have hforward : ∀ φ, GKEK.IsPhaseTest φ →
      GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε
        (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) φ =
          (∫ x, φ x ∂μA) - ∫ x, φ x ∂μB := by
    intro φ hφ
    rw [hselForwardAB]
    exact hpairForwardEnergy φ hφ
  obtain ⟨wLimit, hMeasLimit, _, _, _, _, _, htimeOrder, hsourceFamily⟩ :=
    GKEK.Internal.Assembly.penaltyLimitProposition U qa qb hU γ ε hγ hε lam hlevel
      A B hA hB w hw
  obtain ⟨ηA, ηB, hsource, htimeData⟩ := hsourceFamily
  change IsFiniteMeasure ηA ∧ IsFiniteMeasure ηB ∧ ηA (frontier A)ᶜ = 0 ∧
    ηB (frontier B)ᶜ = 0 ∧
    (∀ᵐ x ∂GKEK.gibbs U ε, x ∈ B →
      GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B x = 0) ∧
    (∀ φ, GKEK.IsPhaseTest φ →
      GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε
        (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) φ =
        (∫ x, φ x ∂ηA) - ∫ x, φ x ∂ηB) ∧
    (∀ ηA' ηB', IsFiniteMeasure ηA' → IsFiniteMeasure ηB' →
      ηA' (frontier A)ᶜ = 0 → ηB' (frontier B)ᶜ = 0 →
      (∀ φ, GKEK.IsPhaseTest φ →
        GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε
          (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) φ =
          (∫ x, φ x ∂ηA') - ∫ x, φ x ∂ηB') → ηA' = ηA ∧ ηB' = ηB) at hsource
  rcases hsource with ⟨hfiniteηA, hfiniteηB, hsupportηA, hsupportηB,
    hzeroAdjoint, hadjoint, hsourceUnique⟩
  have hAdjointForward : ∀ φ, GKEK.IsPhaseTest φ →
      GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε
        (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) φ =
          (∫ x, φ x ∂ηA) - ∫ x, φ x ∂ηB := hadjoint
  have hcommonMass := GKEK.Internal.Assembly.sourceMassCommon U qa qb hU γ ε hγ hε
    lam hlevel A B hAclosure hBclosure hAB hA.2 hB.2 ⟨rA, hrA, hAball⟩
    ⟨rB, hrB, hBball⟩ μA μB ηA ηB
    ⟨hfiniteμA, hfiniteμB, hfiniteηA, hfiniteηB⟩
    ⟨hsupportμA, hsupportηA, hsupportμB, hsupportηB⟩ hforward hAdjointForward
  have hmassEq : GKEK.Internal.Assembly.sourceCapacityMass A ηA =
      GKEK.Internal.Assembly.sourceCapacityMass A μA := by
    simpa [GKEK.Internal.Assembly.sourceCapacityMass] using hcommonMass
  have hmassRealPositive : 0 < ENNReal.toReal
      (GKEK.Internal.Assembly.sourceCapacityMass A ηA) := by
    rw [hmassEq]
    exact hpositiveEnergy
  have hmassPositive : 0 < GKEK.Internal.Assembly.sourceCapacityMass A ηA :=
    (ENNReal.toReal_pos_iff.mp hmassRealPositive).1
  have hFrontCompact : IsCompact (frontier A) := by
    obtain ⟨Ω, hΩ, hAeq⟩ := hAclosure
    have hAcompact : IsCompact A := by
      rw [hAeq]
      exact hΩ.1.isCompact_closure
    have hAclosed : IsClosed A := hAcompact.isClosed
    apply hAcompact.of_isClosed_subset isClosed_frontier
    simpa [hAclosed.closure_eq] using (frontier_subset_closure : frontier A ⊆ closure A)
  have hGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) := by
    exact GKEK.Internal.Cauchy.pdeKineticEvolutionComparisonGibbsFinite U ε hε hU.lip
      ⟨c, max C 0, hc, le_max_right _ _, fun q =>
        (sub_le_sub_left (le_max_left C 0) _).trans (hconf q)⟩
  letI instAssemblyFiniteBoundarySeedGibbs : IsFiniteMeasure (GKEK.gibbs U ε) := hGibbsFinite
  have hstarMeas : Measurable hStar :=
    measurable_of_tendsto_metrizable' atTop (fun k => (hkStar k).1.measurable)
      (tendsto_pi_nhds.mpr fun x => (hpoint x).2)
  have hstarRange : ∀ x, 0 ≤ hStar x ∧ hStar x ≤ 1 := fun x => (hrange x).2.2
  have hstarZero : ∀ᵐ x ∂GKEK.gibbs U ε, x ∈ B → hStar x = 0 := by
    filter_upwards [hzeroAdjoint] with x hx
    intro hxB
    calc
      hStar x = GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B x :=
        (congrFun hselAdjointAB x).symm
      _ = 0 := hx hxB
  have hboundProduct (T : ℝ) (hT : 0 < T) :
      ∀ᵐ x ∂GKEK.gibbs U ε,
        0 ≤ hStar x * (1 - wLimit T x) ∧ hStar x * (1 - wLimit T x) ≤ 1 := by
    filter_upwards [hstarZero] with x hx
    by_cases hxB : x ∈ B
    · rw [hx hxB]
      simp
    · have hwT : 0 ≤ wLimit T x ∧ wLimit T x ≤ 1 := by
        have h := htimeOrder (T / 2) (T / 2) (by linarith) (by linarith) x hxB
        have hsum : T / 2 + T / 2 = T := by ring
        rw [hsum] at h
        exact ⟨h.1, h.2.1.trans h.2.2⟩
      constructor <;> nlinarith [hstarRange x, hwT.1, hwT.2]
  have hproductMeas (T : ℝ) :
      Measurable (fun x => hStar x * (1 - wLimit T x)) := by
    have hw : Measurable (fun x => wLimit T x) :=
      hMeasLimit.comp (measurable_const.prodMk measurable_id)
    exact hstarMeas.mul (measurable_const.sub hw)
  have hproductIntegrable (T : ℝ) (hT : 0 < T) :
      Integrable (fun x => hStar x * (1 - wLimit T x)) (GKEK.gibbs U ε) := by
    apply Integrable.of_bound (hproductMeas T).aestronglyMeasurable 1
    filter_upwards [hboundProduct T hT] with x hx
    simp only [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  have hRhsIntegralBound (T : ℝ) (hT : 0 < T) :
      (∫ x, hStar x * (1 - wLimit T x) ∂GKEK.gibbs U ε) ≤
        (GKEK.gibbs U ε).real Set.univ := by
    calc
      _ ≤ ∫ _x, (1 : ℝ) ∂GKEK.gibbs U ε :=
        integral_mono_ae (hproductIntegrable T hT) (integrable_const 1)
          (by filter_upwards [hboundProduct T hT] with x hx; exact hx.2)
      _ = (GKEK.gibbs U ε).real Set.univ := by simp [measureReal_def]
  have hRhsENNBound (T : ℝ) (hT : 0 < T) :
      ENNReal.ofReal (∫ x, hStar x * (1 - wLimit T x) ∂GKEK.gibbs U ε) ≤
        GKEK.gibbsTotalMass U ε := by
    have hnonnegAE : 0 ≤ᵐ[GKEK.gibbs U ε] fun x => hStar x * (1 - wLimit T x) := by
      filter_upwards [hboundProduct T hT] with x hx
      exact hx.1
    have hnonneg := integral_nonneg_of_ae hnonnegAE
    calc
      _ ≤ ENNReal.ofReal ((GKEK.gibbs U ε).real Set.univ) :=
        ENNReal.ofReal_le_ofReal (hRhsIntegralBound T hT)
      _ = GKEK.gibbsTotalMass U ε := by
        simp [GKEK.gibbsTotalMass, measureReal_def]
  have hSelectorRhsBound (T : ℝ) (hT : 0 < T) :
      ENNReal.ofReal (∫ x,
        GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B x * (1 - wLimit T x)
          ∂GKEK.gibbs U ε) ≤ GKEK.gibbsTotalMass U ε := by
    have hIntegrand :
        (fun x => GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B x *
          (1 - wLimit T x)) = fun x => hStar x * (1 - wLimit T x) := by
      funext x
      rw [hselAdjointAB]
    rw [hIntegrand]
    exact hRhsENNBound T hT
  have hFiniteTimeBound (T : ℝ) (hT : 0 < T) :
      ∫⁻ x in frontier A,
        ENNReal.ofReal (GKEK.Internal.Assembly.killedTimeIntegral
          (fun t x => wLimit t x) T x) ∂ηA ≤ GKEK.gibbsTotalMass U ε := by
    rcases htimeData T hT with
      ⟨hTimeRange, hTimeContinuous, _, _, _, _, _, _, _, hTimeBoundary⟩
    exact finiteBoundarySeed_lintegralOfReal_le hfiniteηA hFrontCompact hFrontExterior
      (fun x => (hTimeRange x).1) hTimeContinuous hTimeBoundary (hSelectorRhsBound T hT)
  have hSelectedTimeEq (T : ℝ) (hT : 0 < T) (x : GKEK.Phase d) (hx : x ∉ B) :
      GKEK.Internal.Assembly.killedTimeIntegral
          (fun t y => GKEK.Internal.Assembly.selectedKilledEvolution w ε t y) T x =
        GKEK.Internal.Assembly.killedTimeIntegral (fun t y => wLimit t y) T x := by
    have hIdentify := GKEK.Internal.Assembly.penaltyLimitIdentifyInnerLimit
      U qa qb hU γ ε hγ hε lam hlevel B hB w hw T hT x hx
    rcases htimeData T hT with ⟨_, _, _, hTimeInner, _, _, _, _, _, _⟩
    simpa [GKEK.Internal.Assembly.selectedKilledEvolution] using
      hIdentify.trans (hTimeInner x hx).symm
  let uLimit : ℝ → GKEK.Phase d → ℝ := fun T x =>
    GKEK.Internal.Assembly.killedTimeIntegral (fun t y => wLimit t y) T x
  let fSeq : ℕ → GKEK.Phase d → ℝ≥0∞ := fun n x =>
    ENNReal.ofReal (uLimit ((n : ℝ) + 1) x)
  have hFMeas : ∀ n, AEMeasurable (fSeq n) (ηA.restrict (frontier A)) := by
    intro n
    let T : ℝ := (n : ℝ) + 1
    have hT : 0 < T := by dsimp [T]; positivity
    rcases htimeData T hT with ⟨_, hTimeContinuous, _, _, _, _, _, _, _, _⟩
    have hTimeIntegrable : Integrable (uLimit T) (ηA.restrict (frontier A)) :=
      finiteBoundarySeed_integrableOn hfiniteηA hFrontCompact hFrontExterior
        (by simpa [uLimit] using hTimeContinuous)
    have hmeas := ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      hTimeIntegrable.aemeasurable
    change AEMeasurable (ENNReal.ofReal ∘ uLimit ((n : ℝ) + 1))
      (ηA.restrict (frontier A))
    exact hmeas
  have hFMono : ∀ᵐ x ∂(ηA.restrict (frontier A)), Monotone (fun n => fSeq n x) := by
    filter_upwards [ae_restrict_mem measurableSet_frontier] with x hx
    intro n m hnm
    apply ENNReal.ofReal_le_ofReal
    have hnm' : ((n : ℝ) + 1) ≤ ((m : ℝ) + 1) := by
      exact_mod_cast (Nat.add_le_add_right hnm 1)
    exact finiteBoundarySeed_timeIntegral_mono wLimit hMeasLimit htimeOrder
      (hFrontExterior hx) (by positivity) hnm'
  have hSupAt (x : GKEK.Phase d) (hx : x ∈ frontier A) :
      GKEK.Internal.Assembly.infiniteTimeOccupation
          (GKEK.Internal.Assembly.selectedKilledEvolution w ε) x =
        ⨆ n, fSeq n x := by
    change (⨆ T : ℝ≥0, ENNReal.ofReal
        (GKEK.Internal.Assembly.killedTimeIntegral
          (fun t y => GKEK.Internal.Assembly.selectedKilledEvolution w ε t y)
          (T : ℝ) x)) = ⨆ n, fSeq n x
    apply le_antisymm
    · refine iSup_le fun T => ?_
      by_cases hT0 : (T : ℝ) = 0
      · simp [hT0, GKEK.Internal.Assembly.killedTimeIntegral]
      have hTpos : 0 < (T : ℝ) := lt_of_le_of_ne T.property (Ne.symm hT0)
      obtain ⟨n, hn⟩ := exists_nat_gt (T : ℝ)
      have hTle : (T : ℝ) ≤ (n : ℝ) + 1 := by linarith
      have hxB : x ∉ B := hFrontExterior hx
      have heqT := hSelectedTimeEq (T : ℝ) hTpos x hxB
      have htimeMono := finiteBoundarySeed_timeIntegral_mono wLimit hMeasLimit htimeOrder
        hxB T.property hTle
      calc
        ENNReal.ofReal (GKEK.Internal.Assembly.killedTimeIntegral
            (fun t y => GKEK.Internal.Assembly.selectedKilledEvolution w ε t y)
            (T : ℝ) x) = ENNReal.ofReal (uLimit (T : ℝ) x) := by
              exact congrArg ENNReal.ofReal (by simpa [uLimit] using heqT)
        _ ≤ ENNReal.ofReal (uLimit ((n : ℝ) + 1) x) :=
          ENNReal.ofReal_le_ofReal htimeMono
        _ = fSeq n x := rfl
        _ ≤ ⨆ m, fSeq m x := le_iSup_of_le n le_rfl
    · refine iSup_le fun n => ?_
      calc
        fSeq n x = ENNReal.ofReal (GKEK.Internal.Assembly.killedTimeIntegral
            (fun t y => GKEK.Internal.Assembly.selectedKilledEvolution w ε t y)
            ((n : ℝ) + 1) x) := by
              dsimp [fSeq, uLimit]
              exact congrArg ENNReal.ofReal (hSelectedTimeEq ((n : ℝ) + 1)
                (by positivity) x (hFrontExterior hx)).symm
        _ ≤ ⨆ T : ℝ≥0, ENNReal.ofReal (GKEK.Internal.Assembly.killedTimeIntegral
            (fun t y => GKEK.Internal.Assembly.selectedKilledEvolution w ε t y)
            (T : ℝ) x) :=
              le_iSup_of_le ⟨(n : ℝ) + 1, by positivity⟩ le_rfl
  have hInfiniteBound :
      ∫⁻ x in frontier A,
        GKEK.Internal.Assembly.infiniteTimeOccupation
          (GKEK.Internal.Assembly.selectedKilledEvolution w ε) x ∂ηA ≤
        GKEK.gibbsTotalMass U ε := by
    calc
      _ = ∫⁻ x in frontier A, (⨆ n, fSeq n x) ∂ηA := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_frontier] with x hx
        exact hSupAt x hx
      _ = ⨆ n, ∫⁻ x in frontier A, fSeq n x ∂ηA :=
        lintegral_iSup' hFMeas hFMono
      _ ≤ GKEK.gibbsTotalMass U ε := by
        apply iSup_le
        intro n
        simpa [fSeq, uLimit] using hFiniteTimeBound ((n : ℝ) + 1) (by positivity)
  have hsourceFinal :
      GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
        (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) ηA ηB :=
    ⟨hfiniteηA, hfiniteηB, hsupportηA, hsupportηB, hzeroAdjoint, hadjoint, hsourceUnique⟩
  refine ⟨ηA, ηB, hsourceFinal, hmassPositive, hInfiniteBound, ?_⟩
  by_contra hNoFinitePoint
  have hInfiniteOnFrontier : ∀ x, x ∈ frontier A →
      GKEK.Internal.Assembly.infiniteTimeOccupation
        (GKEK.Internal.Assembly.selectedKilledEvolution w ε) x = ∞ := by
    intro x hx
    have hnot : ¬ GKEK.Internal.Assembly.infiniteTimeOccupation
        (GKEK.Internal.Assembly.selectedKilledEvolution w ε) x < ∞ := by
      intro hfinite
      exact hNoFinitePoint ⟨x, hx, hFrontExterior hx, hfinite⟩
    exact top_unique (le_of_not_gt hnot)
  have hConst : ∫⁻ x in frontier A, (∞ : ℝ≥0∞) ∂ηA = ∞ := by
    have hmeasurePos : ηA (frontier A) ≠ 0 := by
      simpa [GKEK.Internal.Assembly.sourceCapacityMass] using hmassPositive.ne'
    simp [hmeasurePos]
  have hConstLe :
      ∫⁻ x in frontier A, (∞ : ℝ≥0∞) ∂ηA ≤
        ∫⁻ x in frontier A,
          GKEK.Internal.Assembly.infiniteTimeOccupation
            (GKEK.Internal.Assembly.selectedKilledEvolution w ε) x ∂ηA := by
    apply setLIntegral_mono' measurableSet_frontier
    intro x hx
    rw [hInfiniteOnFrontier x hx]
  have hTopLe : (∞ : ℝ≥0∞) ≤ GKEK.gibbsTotalMass U ε := by
    calc
      ∞ = ∫⁻ x in frontier A, (∞ : ℝ≥0∞) ∂ηA := hConst.symm
      _ ≤ ∫⁻ x in frontier A,
          GKEK.Internal.Assembly.infiniteTimeOccupation
            (GKEK.Internal.Assembly.selectedKilledEvolution w ε) x ∂ηA := hConstLe
      _ ≤ GKEK.gibbsTotalMass U ε := hInfiniteBound
  have hTotalNeTop : GKEK.gibbsTotalMass U ε ≠ ∞ := by
    rw [GKEK.gibbsTotalMass]
    exact (measure_lt_top (GKEK.gibbs U ε) Set.univ).ne
  exact hTotalNeTop (top_unique hTopLe)

end GKEK.Internal.Assembly

end
