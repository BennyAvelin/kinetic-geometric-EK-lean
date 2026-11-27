/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.CorEkUniform
public import GeometricKineticEK.Helper.Assembly.EqEkAverageToCenterBoundaryLeveling
public import GeometricKineticEK.Helper.Assembly.EqEkSources
public import GeometricKineticEK.Helper.Assembly.EqEkSourceMass
public import GeometricKineticEK.Helper.Assembly.LemEkAveraging
public import GeometricKineticEK.Helper.Assembly.LemEkAveragingFiniteBoundarySeed
public import GeometricKineticEK.Helper.Assembly.EncTerminalDisjointness
public import GeometricKineticEK.Helper.Capacity.CaTerminalEllipsoidLipschitz

/-! # Replace the boundary average by the time at the well center

Equation (eq:ek-average-to-center). -/

@[expose] public section

open MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace GKEK.Internal.Assembly

private theorem averageToCenterTerminalBall {d : ℕ} (q : GKEK.Pos d)
    (A : Set (GKEK.Phase d)) {U : GKEK.Pos d → ℝ} {lam : ℝ}
    (hA : GKEK.IsTerminal U lam q A) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (GKEK.Phase.mk q 0) r ⊆ A := by
  obtain ⟨θ, r, hθ, hr, rfl⟩ := hA.1
  let F : GKEK.Phase d → ℝ := fun x =>
    ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2
  have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous
      (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => (WithLp.ofLp x).1)
    exact continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)
  have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous
      (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => (WithLp.ofLp x).2)
    exact continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)
  have hq' : Continuous (fun x : GKEK.Phase d => x.q - q) :=
    hq.sub continuous_const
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

private theorem averageToCenterFrontierCompact {d : ℕ} {A : Set (GKEK.Phase d)}
    (hA : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure A) :
    IsCompact (frontier A) := by
  obtain ⟨Ω, hΩ, hAeq⟩ := hA
  have hAcompact : IsCompact A := by
    rw [hAeq]
    exact hΩ.1.isCompact_closure
  have hAclosed : IsClosed A := hAcompact.isClosed
  apply hAcompact.of_isClosed_subset isClosed_frontier
  simpa [hAclosed.closure_eq] using
    (frontier_subset_closure : frontier A ⊆ closure A)

set_option linter.style.haveILetI false in
private theorem averageToCenterIntegrableOn {d : ℕ} {A : Set (GKEK.Phase d)}
    {η : Measure (GKEK.Phase d)} (hη : IsFiniteMeasure η)
    {V : Set (GKEK.Phase d)} (hFrontV : frontier A ⊆ V)
    (hFrontCompact : IsCompact (frontier A)) {u : GKEK.Phase d → ℝ}
    (hu : ContinuousOn u V) : IntegrableOn u (frontier A) η := by
  letI instAverageToCenterSourceFinite : IsFiniteMeasure η := hη
  exact (hu.mono hFrontV).integrableOn_of_subset_isCompact hFrontCompact
    measurableSet_frontier Subset.rfl (measure_lt_top η (frontier A)).ne

set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
/-- Equation (eq:ek-average-to-center). The same fixed neighborhood, terminal source pair, and
boundary representative give the center-time capacity estimate. -/
theorem averageToCenter {d : ℕ} (hd : 0 < d) (U : GKEK.Pos d → ℝ)
    (qa qb : GKEK.Pos d) (hU : GKEK.Standing U qa qb) (B : Set (GKEK.Phase d))
    (hBcommonExists : ∃ lam, GKEK.IsLevel U qa qb lam ∧
      GKEK.IsTerminal U lam qb B) :
    ∃ V₀ : Set (GKEK.Phase d), ∃ ρ b₁ b₂ b₃ rq rp Δ₀ : ℝ,
      ∃ Q₀ : Set (GKEK.Phase d),
        IsOpen V₀ ∧ GKEK.Phase.mk qa 0 ∈ V₀ ∧ 0 < ρ ∧
        Disjoint (Metric.closedBall (GKEK.Phase.mk qa 0) ρ) B ∧
        (∀ x ∈ Metric.closedBall (GKEK.Phase.mk qa 0) ρ,
          GKEK.ham U (GKEK.Phase.mk qa 0) ≤ GKEK.ham U x ∧
            (GKEK.ham U x = GKEK.ham U (GKEK.Phase.mk qa 0) →
              x = GKEK.Phase.mk qa 0)) ∧
        GKEK.ham U (GKEK.Phase.mk qa 0) < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧
        b₃ < sInf (GKEK.ham U '' Metric.sphere (GKEK.Phase.mk qa 0) ρ) ∧
        0 < rq ∧ 0 < rp ∧
        Q₀ = GKEK.Internal.Wells.phaseProductCube (GKEK.Phase.mk qa 0) rq rp ∧
        IsOpen Q₀ ∧ closure V₀ ⊆ Q₀ ∧
        closure Q₀ ⊆ {x | GKEK.ham U x < b₁} ∧
        Δ₀ = b₁ - sSup (GKEK.ham U '' Q₀) ∧ 0 < Δ₀ ∧
        ∀ γ, 0 < γ → ∀ lam, GKEK.IsLevel U qa qb lam →
          GKEK.IsTerminal U lam qb B →
          ∀ hcase :
            (∃ hdP : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1,
              GKEK.CuspSaddle hdP U qa qb) ∨
            (∃ hdP : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1,
              GKEK.Internal.Assembly.SeparableCuspSaddle hdP U qa qb) ∨
            ∃ hdΦ : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1,
              ∃ z n : GKEK.Phase d,
              ∃ E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d,
              ∃ P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d,
              ∃ Hs a rs : ℝ,
              ∃ I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))),
                GKEK.DiffusiveSaddle hdΦ U γ qa qb z n E P Hs a rs I,
          ∀ c₀, 0 < c₀ → c₀ < Δ₀ / 4 →
            ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
              ∀ A : Set (GKEK.Phase d), GKEK.IsTerminal U lam qa A → A ⊆ V₀ →
                ∀ w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ,
                  (∀ ε > 0, ∀ k > 0,
                    GKEK.IsPenalizedSolution U γ ε B k (w ε k)) →
                  ∃ ηA ηB : ℝ → Measure (GKEK.Phase d),
                    (∀ ε > 0,
                      GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
                        (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B)
                        (ηA ε) (ηB ε) ∧
                        0 < GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)) ∧
                    ∀ ε, 0 < ε → ε < ε₀ →
                      ∃ Tε : GKEK.Phase d → ℝ,
                        ContinuousOn Tε Bᶜ ∧
                        (∀ x ∉ B,
                          GKEK.Raw.hitTime (w ε) x < ⊤ ∧
                            Tε x = (GKEK.Raw.hitTime (w ε) x).toReal) ∧
                        0 < Tε (GKEK.Phase.mk qa 0) ∧
                        (∀ x ∈ frontier A,
                          |Tε x / Tε (GKEK.Phase.mk qa 0) - 1| ≤
                            C * Real.exp (-c₀ / ε)) ∧
                        ∫ x in frontier A, Tε x ∂(ηA ε) =
                          ∫ x, GKEK.Internal.Wells.selectedAdjointPotential
                            U γ ε A B x ∂GKEK.gibbs U ε ∧
                        |(∫ x, GKEK.Internal.Wells.selectedAdjointPotential
                              U γ ε A B x ∂GKEK.gibbs U ε) -
                            Tε (GKEK.Phase.mk qa 0) *
                              (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal| ≤
                          C * Real.exp (-c₀ / ε) *
                            Tε (GKEK.Phase.mk qa 0) *
                              (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal := by
  classical
  obtain ⟨ρ, b₁, b₂, b₃, rq, rp, Q₀, V₀, Δ₀, hρ, hBallDisjoint,
    hBallMin, hCenterBelow, hb₁₂, hb₂₃, hb₃sphere, hrq, hrp, hQeq, hQopen,
    hVopen, hCenterV, hVQ, hVavoid, hQbelow, hΔeq, hΔpos, hUniform⟩ :=
    GKEK.Internal.Assembly.corEKUniform hd U qa qb hU B hBcommonExists
  refine ⟨V₀, ρ, b₁, b₂, b₃, rq, rp, Δ₀, Q₀, ?_⟩
  refine ⟨hVopen, hCenterV, hρ, hBallDisjoint, hBallMin, hCenterBelow, hb₁₂,
    hb₂₃, hb₃sphere, hrq, hrp, hQeq, hQopen, hVQ, hQbelow, hΔeq, hΔpos, ?_⟩
  intro γ hγ lam hlevel hB hcase c₀ hc₀ hcΔ
  obtain ⟨C, ε₀, hC, hε₀, hFamily⟩ :=
    hUniform γ hγ lam hlevel hB hcase c₀ hc₀ hcΔ
  refine ⟨C, ε₀, hC, hε₀, ?_⟩
  intro A hA hAV w hw
  have hterm := GKEK.Internal.Assembly.terminalDisjointness U qa qb hU lam hlevel B hB
  obtain ⟨hAclosed, hAB, _⟩ := hterm.2.2.2 A hA
  have hFrontA : frontier A ⊆ A :=
    frontier_subset_closure.trans hAclosed.closure_eq.le
  have hFrontV : frontier A ⊆ V₀ := hFrontA.trans hAV
  have hFrontNotB : frontier A ⊆ Bᶜ := by
    intro x hx
    exact (Set.disjoint_left.mp hAB) (hFrontA hx)
  have hAclosure : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure A := by
    obtain ⟨θ, r, hθ, hr, hEq⟩ := hA.1
    rw [hEq]
    exact GKEK.Internal.Capacity.tiltedEllipsoidDomainClosure (by omega) qa θ r hθ hr
  have hBclosure : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure B := by
    obtain ⟨θ, r, hθ, hr, hEq⟩ := hB.1
    rw [hEq]
    exact GKEK.Internal.Capacity.tiltedEllipsoidDomainClosure (by omega) qb θ r hθ hr
  have hAball := averageToCenterTerminalBall qa A hA
  have hBball := averageToCenterTerminalBall qb B hB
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
  obtain ⟨c, hc, Cconf, hconf⟩ := hU.coercive
  have hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ,
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    refine ⟨c, hc, max Cconf 0, ?_⟩
    intro q
    have hC : Cconf ≤ max Cconf 0 := le_max_left _ _
    linarith [hconf q]
  have hSeeds : ∀ ε, 0 < ε →
      ∃ ηA ηB : Measure (GKEK.Phase d),
        GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
          (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) ηA ηB ∧
        0 < GKEK.Internal.Assembly.sourceCapacityMass A ηA := by
    intro ε hε
    have hwε : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k) := by
      intro k hk
      exact hw ε hε k hk
    obtain ⟨ηA, ηB, hSource, hMass, _⟩ :=
      GKEK.Internal.Assembly.finiteBoundarySeed U qa qb hU γ ε hγ hε lam hlevel
        A B hA hB w hwε
    exact ⟨ηA, ηB, hSource, hMass⟩
  choose ηSeedApos ηSeedBpos hSeedPos using hSeeds
  let ηSeedA : ℝ → Measure (GKEK.Phase d) := fun ε =>
    if hε : 0 < ε then ηSeedApos ε hε else 0
  let ηSeedB : ℝ → Measure (GKEK.Phase d) := fun ε =>
    if hε : 0 < ε then ηSeedBpos ε hε else 0
  have hSeedSource : ∀ ε, 0 < ε →
      GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
        (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B)
        (ηSeedA ε) (ηSeedB ε) := by
    intro ε hε
    simpa [ηSeedA, ηSeedB, hε] using (hSeedPos ε hε).1
  have hSeedMass : ∀ ε, 0 < ε →
      0 < GKEK.Internal.Assembly.sourceCapacityMass A (ηSeedA ε) :=
    by
      intro ε hε
      simpa [ηSeedA, hε] using (hSeedPos ε hε).2
  have hqaData : ∀ ε, 0 < ε →
      ∃ μA μB ηA ηB : Measure (GKEK.Phase d),
        IsFiniteMeasure μA ∧ IsFiniteMeasure μB ∧ IsFiniteMeasure ηA ∧
        IsFiniteMeasure ηB ∧ μA (frontier A)ᶜ = 0 ∧ μB (frontier B)ᶜ = 0 ∧
        ηA (frontier A)ᶜ = 0 ∧ ηB (frontier B)ᶜ = 0 ∧
        (∀ φ, GKEK.IsPhaseTest φ →
          GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε
            (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) φ =
              (∫ x, φ x ∂μA) - ∫ x, φ x ∂μB) ∧
        GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
          (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) ηA ηB ∧
        (∀ ηA' ηB', IsFiniteMeasure ηA' → IsFiniteMeasure ηB' →
          ηA' (frontier A)ᶜ = 0 → ηB' (frontier B)ᶜ = 0 →
          (∀ φ, GKEK.IsPhaseTest φ →
            GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε
              (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) φ =
                (∫ x, φ x ∂ηA') - ∫ x, φ x ∂ηB') →
          ηA' = ηA ∧ ηB' = ηB) := by
    intro ε hε
    exact GKEK.Internal.Assembly.ekSources hd U qa qb hqaMin hqbMin hU.ne hminima
      hU.lip hU.nonneg hUconf γ ε hγ hε lam hlevel A B hAclosure hBclosure hAB
      hA.2 hB.2 hAball hBball
  choose μApos μBpos ηSourceApos ηSourceBpos hSourceDataPos using hqaData
  let μA : ℝ → Measure (GKEK.Phase d) := fun ε =>
    if hε : 0 < ε then μApos ε hε else 0
  let μB : ℝ → Measure (GKEK.Phase d) := fun ε =>
    if hε : 0 < ε then μBpos ε hε else 0
  let ηSourceA : ℝ → Measure (GKEK.Phase d) := fun ε =>
    if hε : 0 < ε then ηSourceApos ε hε else 0
  let ηSourceB : ℝ → Measure (GKEK.Phase d) := fun ε =>
    if hε : 0 < ε then ηSourceBpos ε hε else 0
  have hSourceData : ∀ ε, 0 < ε →
      IsFiniteMeasure (μA ε) ∧ IsFiniteMeasure (μB ε) ∧
        IsFiniteMeasure (ηSourceA ε) ∧ IsFiniteMeasure (ηSourceB ε) ∧
        (μA ε) (frontier A)ᶜ = 0 ∧ (μB ε) (frontier B)ᶜ = 0 ∧
        (ηSourceA ε) (frontier A)ᶜ = 0 ∧ (ηSourceB ε) (frontier B)ᶜ = 0 ∧
        (∀ φ, GKEK.IsPhaseTest φ →
          GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε
            (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) φ =
              (∫ x, φ x ∂μA ε) - ∫ x, φ x ∂μB ε) ∧
        GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
          (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B)
          (ηSourceA ε) (ηSourceB ε) ∧
        (∀ ηA' ηB', IsFiniteMeasure ηA' → IsFiniteMeasure ηB' →
          ηA' (frontier A)ᶜ = 0 → ηB' (frontier B)ᶜ = 0 →
          (∀ φ, GKEK.IsPhaseTest φ →
            GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε
              (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) φ =
                (∫ x, φ x ∂ηA') - ∫ x, φ x ∂ηB') →
          ηA' = ηSourceA ε ∧ ηB' = ηSourceB ε) := by
    intro ε hε
    simpa [μA, μB, ηSourceA, ηSourceB, hε] using hSourceDataPos ε hε
  have hSourceUnique : ∀ ε, 0 < ε → ∀ ηA' ηB',
      IsFiniteMeasure ηA' → IsFiniteMeasure ηB' →
      ηA' (frontier A)ᶜ = 0 → ηB' (frontier B)ᶜ = 0 →
      (∀ φ, GKEK.IsPhaseTest φ →
        GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε
          (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) φ =
            (∫ x, φ x ∂ηA') - ∫ x, φ x ∂ηB') →
      ηA' = ηSourceA ε ∧ ηB' = ηSourceB ε := by
    intro ε hε ηA' ηB' hfiniteA hfiniteB hsupportA hsupportB hpair
    rcases hSourceData ε hε with
      ⟨_, _, _, _, _, _, _, _, _, _, hunique⟩
    exact hunique ηA' ηB' hfiniteA hfiniteB hsupportA hsupportB hpair
  have hSeedEqSource : ∀ ε, 0 < ε →
      ηSeedA ε = ηSourceA ε ∧ ηSeedB ε = ηSourceB ε := by
    intro ε hε
    rcases hSeedSource ε hε with
      ⟨hfiniteA, hfiniteB, hsupportA, hsupportB, _, hpair, _⟩
    exact hSourceUnique ε hε (ηSeedA ε) (ηSeedB ε)
      hfiniteA hfiniteB hsupportA hsupportB hpair
  have hSeedMassSource : ∀ ε, 0 < ε →
      0 < GKEK.Internal.Assembly.sourceCapacityMass A (ηSourceA ε) := by
    intro ε hε
    rw [← (hSeedEqSource ε hε).1]
    exact hSeedMass ε hε
  have hSourceMass : ∀ ε, 0 < ε →
      GKEK.Internal.Assembly.sourceCapacityMass A (ηSourceA ε) =
        μA ε (frontier A) := by
    intro ε hε
    rcases hSourceData ε hε with
      ⟨hfiniteμA, hfiniteμB, hfiniteηA, hfiniteηB, hμAsupport, hμBsupport,
        hηAsupport, hηBsupport, hforward, hsource, _⟩
    rcases hsource with ⟨_, _, _, _, _, hadjoint, _⟩
    have hmass := GKEK.Internal.Assembly.sourceMassCommon U qa qb hU γ ε hγ hε
      lam hlevel A B hAclosure hBclosure hAB hA.2 hB.2 hAball hBball
      (μA ε) (μB ε) (ηSourceA ε) (ηSourceB ε)
      ⟨hfiniteμA, hfiniteμB, hfiniteηA, hfiniteηB⟩
      ⟨hμAsupport, hηAsupport, hμBsupport, hηBsupport⟩ hforward hadjoint
    simpa [GKEK.Internal.Assembly.sourceCapacityMass] using hmass
  have hFinalSource : ∀ ε, 0 < ε →
      GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
        (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B)
        (ηSourceA ε) (ηSourceB ε) := by
    intro ε hε
    rcases hSourceData ε hε with ⟨_, _, _, _, _, _, _, _, _, hsource, _⟩
    exact hsource
  refine ⟨ηSourceA, ηSourceB, ?_, ?_⟩
  · intro ε hε
    exact ⟨hFinalSource ε hε, hSeedMassSource ε hε⟩
  · intro ε hε hεsmall
    let rawHit : ℝ → GKEK.Phase d → ℝ≥0∞ :=
      fun e x => GKEK.Raw.hitTime (w e) x
    let timeRep : ℝ → GKEK.Phase d → ℝ := fun e x => (rawHit e x).toReal
    have hFlatData : ∀ e, 0 < e → e < ε₀ →
        rawHit e (GKEK.Phase.mk qa 0) < ⊤ ∧
          0 < timeRep e (GKEK.Phase.mk qa 0) ∧
          ContinuousOn (timeRep e) V₀ ∧
          ∀ x ∈ V₀, rawHit e x < ⊤ ∧
            |timeRep e x / timeRep e (GKEK.Phase.mk qa 0) - 1| ≤
              C * Real.exp (-c₀ / e) := by
      intro e he helt
      simpa [rawHit, timeRep] using hFamily w hw e he helt
    have hεData := hFlatData ε hε hεsmall
    rcases hεData with ⟨_, hCenterPos, _, _⟩
    have hBoundary := GKEK.Internal.Assembly.averageToCenterBoundaryLeveling
      U qa lam A V₀ Δ₀ c₀ C ε₀ hA hAV hc₀ hcΔ hC hε₀ w timeRep
      (by
        intro e he helt
        exact (hFlatData e he helt).2.2.1)
      (by
        intro e he helt x hx
        exact ⟨((hFlatData e he helt).2.2.2 x hx).1, rfl⟩)
      (by
        intro e he helt
        exact (hFlatData e he helt).2.1)
      (by
        intro e he helt x hx
        exact ((hFlatData e he helt).2.2.2 x hx).2)
    have hwε : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k) := by
      intro k hk
      exact hw ε hε k hk
    have havg := GKEK.Internal.Assembly.ekAveragingLemma U qa qb hU γ ε hγ hε
      lam hlevel A B hA hB w hwε
    rcases havg with ⟨hPoint, hContOcc, _, _, havgSources⟩
    obtain ⟨ηAavg, ηBavg, hSourceAvg, hAverage⟩ := havgSources
    rcases hSourceAvg with
      ⟨hfiniteAavg, hfiniteBavg, hsupportAavg, hsupportBavg, _, hpairAvg, _⟩
    have hAvgEq : ηAavg = ηSourceA ε ∧ ηBavg = ηSourceB ε :=
      hSourceUnique ε hε ηAavg ηBavg hfiniteAavg hfiniteBavg
        hsupportAavg hsupportBavg hpairAvg
    let occ : GKEK.Phase d → ℝ≥0∞ := fun x =>
      GKEK.Internal.Assembly.infiniteTimeOccupation
        (GKEK.Internal.Assembly.selectedKilledEvolution w ε) x
    let Tε : GKEK.Phase d → ℝ := fun x => (occ x).toReal
    have hTεcont : ContinuousOn Tε Bᶜ := by
      simpa [Tε, occ] using hContOcc
    have hTεident : ∀ x ∉ B,
        GKEK.Raw.hitTime (w ε) x < ⊤ ∧
          Tε x = (GKEK.Raw.hitTime (w ε) x).toReal := by
      intro x hx
      rcases hPoint x hx with ⟨_, hRawFinite, _, _, hRealEq⟩
      exact ⟨hRawFinite, hRealEq⟩
    have hCenterNotB : GKEK.Phase.mk qa 0 ∉ B := hVavoid hCenterV
    have hCenterPositive : 0 < Tε (GKEK.Phase.mk qa 0) := by
      have hCenterEq : Tε (GKEK.Phase.mk qa 0) = timeRep ε (GKEK.Phase.mk qa 0) := by
        simpa [Tε, occ, timeRep, rawHit] using
          (hPoint (GKEK.Phase.mk qa 0) hCenterNotB).2.2.2.2
      rw [hCenterEq]
      exact hCenterPos
    have hTεlevel : ∀ x ∈ frontier A,
        |Tε x / Tε (GKEK.Phase.mk qa 0) - 1| ≤ C * Real.exp (-c₀ / ε) := by
      intro x hx
      have hxNotB := hFrontNotB hx
      have hBoundaryX := hBoundary ε hε hεsmall x hx
      have hOccX := hPoint x hxNotB
      have hOccCenter := hPoint (GKEK.Phase.mk qa 0) hCenterNotB
      have hxEq : Tε x = timeRep ε x := by
        simpa [Tε, occ, timeRep, rawHit] using hOccX.2.2.2.2
      have hCenterEq : Tε (GKEK.Phase.mk qa 0) = timeRep ε (GKEK.Phase.mk qa 0) := by
        simpa [Tε, occ, timeRep, rawHit] using hOccCenter.2.2.2.2
      rw [hxEq, hCenterEq]
      exact hBoundaryX.2.2
    have hAverage' :
        ∫ x in frontier A, (occ x).toReal ∂ηSourceA ε =
          ∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B x
            ∂GKEK.gibbs U ε := by
      calc
        ∫ x in frontier A, (occ x).toReal ∂ηSourceA ε =
            ∫ x in frontier A, (occ x).toReal ∂ηAavg := by rw [← hAvgEq.1]
        _ = ∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B x
              ∂GKEK.gibbs U ε := by simpa [occ] using hAverage
    have hIntegral :
        ∫ x in frontier A, Tε x ∂ηSourceA ε =
          ∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B x
            ∂GKEK.gibbs U ε := by
      simpa [Tε] using hAverage'
    rcases hSourceData ε hε with
      ⟨hfiniteμA, _, hfiniteηA, _, _, _, _, _, _, _⟩
    have hFrontCompact := averageToCenterFrontierCompact hAclosure
    have hDiffCont : ContinuousOn
        (fun x => Tε x - Tε (GKEK.Phase.mk qa 0)) Bᶜ := by
      exact hTεcont.sub continuousOn_const
    have hDiffInt : IntegrableOn
        (fun x => Tε x - Tε (GKEK.Phase.mk qa 0)) (frontier A) (ηSourceA ε) :=
      averageToCenterIntegrableOn hfiniteηA hFrontNotB hFrontCompact hDiffCont
    letI instAverageToCenterBoundaryFinite : IsFiniteMeasure (ηSourceA ε) := hfiniteηA
    let δ : ℝ := C * Real.exp (-c₀ / ε)
    have hDiffBound : ∀ x ∈ frontier A,
        |Tε x - Tε (GKEK.Phase.mk qa 0)| ≤
          δ * Tε (GKEK.Phase.mk qa 0) := by
      intro x hx
      have ht := hCenterPositive
      have hlevelx := hTεlevel x hx
      calc
        |Tε x - Tε (GKEK.Phase.mk qa 0)| =
            |Tε (GKEK.Phase.mk qa 0) *
              (Tε x / Tε (GKEK.Phase.mk qa 0) - 1)| := by
                congr 1
                field_simp [ne_of_gt ht]
        _ = Tε (GKEK.Phase.mk qa 0) *
              |Tε x / Tε (GKEK.Phase.mk qa 0) - 1| := by
                rw [abs_mul, abs_of_pos ht]
        _ ≤ Tε (GKEK.Phase.mk qa 0) * δ :=
              mul_le_mul_of_nonneg_left hlevelx ht.le
        _ = δ * Tε (GKEK.Phase.mk qa 0) := by ring
    have hConstInt : IntegrableOn
        (fun _ : GKEK.Phase d => δ * Tε (GKEK.Phase.mk qa 0))
        (frontier A) (ηSourceA ε) :=
      integrableOn_const (measure_lt_top (ηSourceA ε) (frontier A)).ne
    have hAbsInt : IntegrableOn
        (fun x => |Tε x - Tε (GKEK.Phase.mk qa 0)|) (frontier A) (ηSourceA ε) :=
      hDiffInt.abs
    have hAbsIntegral :
        ∫ x in frontier A, |Tε x - Tε (GKEK.Phase.mk qa 0)| ∂ηSourceA ε ≤
          ∫ x in frontier A, (δ * Tε (GKEK.Phase.mk qa 0)) ∂ηSourceA ε :=
      setIntegral_mono_on hAbsInt hConstInt measurableSet_frontier hDiffBound
    have hConstIntegral :
        ∫ x in frontier A, (δ * Tε (GKEK.Phase.mk qa 0)) ∂ηSourceA ε =
          δ * Tε (GKEK.Phase.mk qa 0) *
            (ηSourceA ε (frontier A)).toReal := by
      simp [smul_eq_mul, measureReal_def]
      ring
    have hTInt : IntegrableOn Tε (frontier A) (ηSourceA ε) :=
      averageToCenterIntegrableOn hfiniteηA hFrontNotB hFrontCompact hTεcont
    have hTconstInt : IntegrableOn
        (fun _ : GKEK.Phase d => Tε (GKEK.Phase.mk qa 0))
        (frontier A) (ηSourceA ε) :=
      integrableOn_const (measure_lt_top (ηSourceA ε) (frontier A)).ne
    have hSubIntegral :
        (∫ x in frontier A, Tε x ∂ηSourceA ε) -
            (∫ x in frontier A, (fun _ : GKEK.Phase d =>
              Tε (GKEK.Phase.mk qa 0)) x ∂ηSourceA ε) =
          ∫ x in frontier A,
            (Tε x - Tε (GKEK.Phase.mk qa 0)) ∂ηSourceA ε := by
      change (∫ x, Tε x ∂((ηSourceA ε).restrict (frontier A))) -
          (∫ x, (fun _ : GKEK.Phase d => Tε (GKEK.Phase.mk qa 0)) x ∂
            ((ηSourceA ε).restrict (frontier A))) = _
      rw [← integral_sub hTInt.integrable hTconstInt.integrable]
    have hConstId :
        ∫ x in frontier A, (fun _ : GKEK.Phase d =>
          Tε (GKEK.Phase.mk qa 0)) x ∂ηSourceA ε =
            Tε (GKEK.Phase.mk qa 0) * (ηSourceA ε (frontier A)).toReal := by
      simp [smul_eq_mul, measureReal_def, mul_comm]
    have hDiffIntegral :
        (∫ x in frontier A, Tε x ∂ηSourceA ε) -
            Tε (GKEK.Phase.mk qa 0) * (ηSourceA ε (frontier A)).toReal =
          ∫ x in frontier A,
            (Tε x - Tε (GKEK.Phase.mk qa 0)) ∂ηSourceA ε := by
      calc
        _ = (∫ x in frontier A, Tε x ∂ηSourceA ε) -
              (∫ x in frontier A, (fun _ : GKEK.Phase d =>
                Tε (GKEK.Phase.mk qa 0)) x ∂ηSourceA ε) := by rw [hConstId]
        _ = _ := hSubIntegral
    have hErrorEta :
        |(∫ x in frontier A, Tε x ∂ηSourceA ε) -
            Tε (GKEK.Phase.mk qa 0) * (ηSourceA ε (frontier A)).toReal| ≤
          δ * Tε (GKEK.Phase.mk qa 0) * (ηSourceA ε (frontier A)).toReal := by
      calc
        _ = |∫ x in frontier A,
              (Tε x - Tε (GKEK.Phase.mk qa 0)) ∂ηSourceA ε| :=
                congrArg abs hDiffIntegral
        _ ≤ ∫ x in frontier A,
              |Tε x - Tε (GKEK.Phase.mk qa 0)| ∂ηSourceA ε :=
                abs_integral_le_integral_abs
        _ ≤ ∫ x in frontier A,
              (δ * Tε (GKEK.Phase.mk qa 0)) ∂ηSourceA ε := hAbsIntegral
        _ = δ * Tε (GKEK.Phase.mk qa 0) *
              (ηSourceA ε (frontier A)).toReal := hConstIntegral
    have hημ : ηSourceA ε (frontier A) = μA ε (frontier A) := by
      simpa [GKEK.Internal.Assembly.sourceCapacityMass] using hSourceMass ε hε
    have hErrorForwardMass :
        |(∫ x in frontier A, Tε x ∂ηSourceA ε) -
            Tε (GKEK.Phase.mk qa 0) * (μA ε (frontier A)).toReal| ≤
          δ * Tε (GKEK.Phase.mk qa 0) * (μA ε (frontier A)).toReal := by
      calc
        _ = |(∫ x in frontier A, Tε x ∂ηSourceA ε) -
              Tε (GKEK.Phase.mk qa 0) * (ηSourceA ε (frontier A)).toReal| := by rw [hημ]
        _ ≤ δ * Tε (GKEK.Phase.mk qa 0) *
              (ηSourceA ε (frontier A)).toReal := hErrorEta
        _ = δ * Tε (GKEK.Phase.mk qa 0) *
              (μA ε (frontier A)).toReal := by rw [hημ]
    have hErrorBound :
        |(∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B x
              ∂GKEK.gibbs U ε) -
            Tε (GKEK.Phase.mk qa 0) *
              (GKEK.Internal.Assembly.sourceCapacityMass A (ηSourceA ε)).toReal| ≤
          δ * Tε (GKEK.Phase.mk qa 0) *
            (GKEK.Internal.Assembly.sourceCapacityMass A (ηSourceA ε)).toReal := by
      rw [← hIntegral, hSourceMass ε hε]
      exact hErrorForwardMass
    refine ⟨Tε, hTεcont, hTεident, hCenterPositive, hTεlevel, hIntegral, ?_⟩
    simpa [δ] using hErrorBound

end GKEK.Internal.Assembly

end
