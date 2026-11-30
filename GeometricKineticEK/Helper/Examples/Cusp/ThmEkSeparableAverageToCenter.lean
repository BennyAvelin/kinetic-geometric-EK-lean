/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.EqEkAverageToCenterBoundaryLeveling
public import GeometricKineticEK.Helper.Assembly.LemEkAveraging
public import GeometricKineticEK.Helper.Assembly.LemEkAveragingFiniteBoundarySeed
public import GeometricKineticEK.Frozen.Defs.CuspSaddleSep


/-! # Separable cusp average-to-center identity

The average to center step in the proof of Theorem (thm:ek-separable). -/

@[expose] public section

open MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace GKEK.Internal.Examples.Cusp

private theorem ekSeparableAverageFrontierCompact {d : ℕ} {A : Set (GKEK.Phase d)}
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
private theorem ekSeparableAverageIntegrableOn {d : ℕ} {A : Set (GKEK.Phase d)}
    {η : Measure (GKEK.Phase d)} (hη : IsFiniteMeasure η)
    {V : Set (GKEK.Phase d)} (hFrontV : frontier A ⊆ V)
    (hFrontCompact : IsCompact (frontier A)) {u : GKEK.Phase d → ℝ}
    (hu : ContinuousOn u V) : IntegrableOn u (frontier A) η := by
  letI instP4CuspEkSeparableAverageEtaFinite : IsFiniteMeasure η := hη
  exact (hu.mono hFrontV).integrableOn_of_subset_isCompact hFrontCompact
    measurableSet_frontier Subset.rfl (measure_lt_top η (frontier A)).ne

set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
/-- The average to center step in the proof of Theorem (thm:ek-separable). Combines relative
leveling with the adjoint boundary average on the same selected. -/
theorem ekSeparableAverageToCenter {d : ℕ} (hd : 0 < d) (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
  (hU : GKEK.Standing U qa qb) (lam γ : ℝ) (hlevel : GKEK.IsLevel U qa qb lam) (hγ : 0 < γ) (A B
  Vlev Q₀ : Set (GKEK.Phase d)) (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
  (hAVlev : A ⊆ Vlev) (hdFin : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1) (ρ b₁ b₂ b₃ rq rp Δ₀ :
  ℝ) (hGeometry : 0 < ρ ∧ Disjoint (Metric.closedBall (GKEK.Phase.mk qa 0) ρ) B ∧ (∀ x ∈
  Metric.closedBall (GKEK.Phase.mk qa 0) ρ, GKEK.ham U (GKEK.Phase.mk qa 0) ≤ GKEK.ham U x ∧
  (GKEK.ham U x = GKEK.ham U (GKEK.Phase.mk qa 0) → x = GKEK.Phase.mk qa 0)) ∧ GKEK.ham U
  (GKEK.Phase.mk qa 0) < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧ b₃ < sInf (GKEK.ham U '' Metric.sphere
  (GKEK.Phase.mk qa 0) ρ) ∧ 0 < rq ∧ 0 < rp ∧ Q₀ = GKEK.Internal.Wells.phaseProductCube
  (GKEK.Phase.mk qa 0) rq rp ∧ IsOpen Q₀ ∧ IsOpen Vlev ∧ GKEK.Phase.mk qa 0 ∈ Vlev ∧ closure Vlev ⊆
  Q₀ ∧ Vlev ⊆ Bᶜ ∧ closure Q₀ ⊆ {x | GKEK.ham U x < b₁} ∧ Δ₀ = b₁ - sSup (GKEK.ham U '' Q₀) ∧ 0 <
  Δ₀) (hSep : GKEK.CuspSaddleSep hdFin U qa qb) (c₀ : ℝ) (hc₀ : 0 < c₀) (hcΔ : c₀ < Δ₀ / 4)
  (hLevCallback : ∀ γ, 0 < γ → ∀ lam, GKEK.IsLevel U qa qb lam → GKEK.IsTerminal U lam qb B → ∀ hSep
  : GKEK.CuspSaddleSep hdFin U qa qb, ∀ c₀, 0 < c₀ → c₀ < Δ₀ / 4 → ∀ w : ℝ → ℝ → ℝ → GKEK.Phase d
  → ℝ, (∀ ε > 0, ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) → ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
  ∀ ε, 0 < ε → ε < ε₀ → (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0) < ⊤ ∧ 0 < (GKEK.Raw.hitTime (w
  ε) (GKEK.Phase.mk qa 0)).toReal ∧ ContinuousOn (fun x => (GKEK.Raw.hitTime (w ε) x).toReal) Vlev ∧
  ∀ x ∈ Vlev, GKEK.Raw.hitTime (w ε) x < ⊤ ∧ |(GKEK.Raw.hitTime (w ε) x).toReal / (GKEK.Raw.hitTime
  (w ε) (GKEK.Phase.mk qa 0)).toReal - 1| ≤ C * Real.exp (-c₀ / ε))) (w : ℝ → ℝ → ℝ → GKEK.Phase d →
  ℝ) (hw : ∀ ε > 0, ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) : ∃ C ε₀ : ℝ, 0 < C ∧ 0 <
  ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ → GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0) < ⊤ ∧ 0 < (GKEK.Raw.hitTime
  (w ε) (GKEK.Phase.mk qa 0)).toReal ∧ ∃ ηA ηB : Measure (GKEK.Phase d),
  GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
  (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) ηA ηB ∧
  GKEK.Internal.Assembly.sourceCapacityMass A ηA < ⊤ ∧ 0 <
  (GKEK.Internal.Assembly.sourceCapacityMass A ηA).toReal ∧ |(∫ x,
  GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B x ∂GKEK.gibbs U ε) / ((GKEK.Raw.hitTime (w
  ε) (GKEK.Phase.mk qa 0)).toReal * (GKEK.Internal.Assembly.sourceCapacityMass A ηA).toReal) - 1| ≤
  C * Real.exp (-c₀ / ε) := by
  classical
  obtain ⟨C, ε₀, hC, hε₀, hCallback⟩ :=
    hLevCallback γ hγ lam hlevel hB hSep c₀ hc₀ hcΔ w hw
  let T : ℝ → GKEK.Phase d → ℝ := fun ε x => (GKEK.Raw.hitTime (w ε) x).toReal
  have hFlat : ∀ ε, 0 < ε → ε < ε₀ →
      GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0) < ⊤ ∧
        0 < T ε (GKEK.Phase.mk qa 0) ∧ ContinuousOn (T ε) Vlev ∧
          ∀ x ∈ Vlev, GKEK.Raw.hitTime (w ε) x < ⊤ ∧
            |T ε x / T ε (GKEK.Phase.mk qa 0) - 1| ≤ C * Real.exp (-c₀ / ε) := by
    intro ε hε hεsmall
    simpa [T] using hCallback ε hε hεsmall
  have hTcont : ∀ ε, 0 < ε → ε < ε₀ → ContinuousOn (T ε) Vlev := by
    intro ε hε hεsmall
    exact (hFlat ε hε hεsmall).2.2.1
  have hTident : ∀ ε, 0 < ε → ε < ε₀ → ∀ x ∈ Vlev,
      GKEK.Raw.hitTime (w ε) x < ⊤ ∧ T ε x = (GKEK.Raw.hitTime (w ε) x).toReal := by
    intro ε hε hεsmall x hx
    exact ⟨((hFlat ε hε hεsmall).2.2.2 x hx).1, rfl⟩
  have hTcenter : ∀ ε, 0 < ε → ε < ε₀ → 0 < T ε (GKEK.Phase.mk qa 0) := by
    intro ε hε hεsmall
    exact (hFlat ε hε hεsmall).2.1
  have hLevel : ∀ ε, 0 < ε → ε < ε₀ → ∀ x ∈ Vlev,
      |T ε x / T ε (GKEK.Phase.mk qa 0) - 1| ≤ C * Real.exp (-c₀ / ε) := by
    intro ε hε hεsmall x hx
    exact ((hFlat ε hε hεsmall).2.2.2 x hx).2
  have hBoundary := GKEK.Internal.Assembly.averageToCenterBoundaryLeveling
    U qa lam A Vlev Δ₀ c₀ C ε₀ hA hAVlev hc₀ hcΔ hC hε₀ w T
    hTcont hTident hTcenter hLevel
  have hTerm := GKEK.Internal.Assembly.terminalDisjointness U qa qb hU lam hlevel B hB
  obtain ⟨hAclosed, hABdisjoint, _⟩ := hTerm.2.2.2 A hA
  have hFrontA : frontier A ⊆ A :=
    frontier_subset_closure.trans hAclosed.closure_eq.le
  have hFrontV : frontier A ⊆ Vlev := hFrontA.trans hAVlev
  have hFrontNotB : frontier A ⊆ Bᶜ := by
    intro x hx hxB
    exact (Set.disjoint_left.mp hABdisjoint) (hFrontA hx) hxB
  have hAclosure : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure A := by
    obtain ⟨θ, r, hθ, hr, hEq⟩ := hA.1
    rw [hEq]
    exact GKEK.Internal.Capacity.tiltedEllipsoidDomainClosure (by omega) qa θ r hθ hr
  have hFrontCompact := ekSeparableAverageFrontierCompact hAclosure
  refine ⟨C, ε₀, hC, hε₀, ?_⟩
  intro ε hε hεsmall
  have hFlatε := hFlat ε hε hεsmall
  refine ⟨hFlatε.1, hFlatε.2.1, ?_⟩
  have hwε : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k) := by
    intro k hk
    exact hw ε hε k hk
  have hAverage := GKEK.Internal.Assembly.ekAveragingLemma U qa qb hU γ ε hγ hε
    lam hlevel A B hA hB w hwε
  rcases hAverage with ⟨hPoint, _, _, _, hAverageSources⟩
  obtain ⟨ηAvgA, ηAvgB, hSourceAvg, hAverageIntegral⟩ := hAverageSources
  have hSourceAvgOriginal := hSourceAvg
  have hFrontBoundary := hBoundary ε hε hεsmall
  letI instP4CuspEkSeparableAverageEtaFinite :
      IsFiniteMeasure ηAvgA := hSourceAvg.1
  have hTInt : IntegrableOn (T ε) (frontier A) ηAvgA :=
    ekSeparableAverageIntegrableOn hSourceAvg.1 hFrontV hFrontCompact
      (hFlatε.2.2.1)
  have hTconstInt : IntegrableOn
      (fun _ : GKEK.Phase d => T ε (GKEK.Phase.mk qa 0)) (frontier A) ηAvgA :=
    integrableOn_const (measure_lt_top ηAvgA (frontier A)).ne
  have hDiffInt : IntegrableOn
      (fun x => T ε x - T ε (GKEK.Phase.mk qa 0)) (frontier A) ηAvgA :=
    hTInt.sub hTconstInt
  have hDiffBound : ∀ x ∈ frontier A,
      |T ε x - T ε (GKEK.Phase.mk qa 0)| ≤
        (C * Real.exp (-c₀ / ε)) * T ε (GKEK.Phase.mk qa 0) := by
    intro x hx
    have hCenter := hFlatε.2.1
    have hlevelx := hFrontBoundary x hx
    calc
      |T ε x - T ε (GKEK.Phase.mk qa 0)| =
          |T ε (GKEK.Phase.mk qa 0) *
            (T ε x / T ε (GKEK.Phase.mk qa 0) - 1)| := by
              congr 1
              field_simp [ne_of_gt hCenter]
      _ = T ε (GKEK.Phase.mk qa 0) *
            |T ε x / T ε (GKEK.Phase.mk qa 0) - 1| := by
              rw [abs_mul, abs_of_pos hCenter]
      _ ≤ T ε (GKEK.Phase.mk qa 0) * (C * Real.exp (-c₀ / ε)) :=
            mul_le_mul_of_nonneg_left hlevelx.2.2 hCenter.le
      _ = (C * Real.exp (-c₀ / ε)) * T ε (GKEK.Phase.mk qa 0) := by ring
  have hAbsInt : IntegrableOn
      (fun x => |T ε x - T ε (GKEK.Phase.mk qa 0)|) (frontier A) ηAvgA :=
    hDiffInt.abs
  have hConstInt : IntegrableOn
      (fun _ : GKEK.Phase d =>
        (C * Real.exp (-c₀ / ε)) * T ε (GKEK.Phase.mk qa 0))
      (frontier A) ηAvgA :=
    integrableOn_const (measure_lt_top ηAvgA (frontier A)).ne
  have hAbsIntegral :
      ∫ x in frontier A, |T ε x - T ε (GKEK.Phase.mk qa 0)| ∂ηAvgA ≤
        ∫ x in frontier A,
          (C * Real.exp (-c₀ / ε)) * T ε (GKEK.Phase.mk qa 0) ∂ηAvgA :=
    setIntegral_mono_on hAbsInt hConstInt measurableSet_frontier hDiffBound
  have hConstIntegral :
      ∫ x in frontier A,
          (C * Real.exp (-c₀ / ε)) * T ε (GKEK.Phase.mk qa 0) ∂ηAvgA =
        (C * Real.exp (-c₀ / ε)) * T ε (GKEK.Phase.mk qa 0) *
          (ηAvgA (frontier A)).toReal := by
    simp [smul_eq_mul, measureReal_def]
    ring
  have hSubIntegral :
      (∫ x in frontier A, T ε x ∂ηAvgA) -
          (∫ x in frontier A,
            (fun _ : GKEK.Phase d => T ε (GKEK.Phase.mk qa 0)) x ∂ηAvgA) =
        ∫ x in frontier A,
          (T ε x - T ε (GKEK.Phase.mk qa 0)) ∂ηAvgA := by
    change (∫ x, T ε x ∂ηAvgA.restrict (frontier A)) -
        (∫ x, (fun _ : GKEK.Phase d => T ε (GKEK.Phase.mk qa 0)) x ∂
          ηAvgA.restrict (frontier A)) = _
    rw [← integral_sub hTInt.integrable hTconstInt.integrable]
  have hConstId :
      ∫ x in frontier A,
          (fun _ : GKEK.Phase d => T ε (GKEK.Phase.mk qa 0)) x ∂ηAvgA =
        T ε (GKEK.Phase.mk qa 0) * (ηAvgA (frontier A)).toReal := by
    simp [smul_eq_mul, measureReal_def, mul_comm]
  have hDiffIntegral :
      (∫ x in frontier A, T ε x ∂ηAvgA) -
          T ε (GKEK.Phase.mk qa 0) * (ηAvgA (frontier A)).toReal =
        ∫ x in frontier A,
          (T ε x - T ε (GKEK.Phase.mk qa 0)) ∂ηAvgA := by
    calc
      _ = (∫ x in frontier A, T ε x ∂ηAvgA) -
            (∫ x in frontier A,
              (fun _ : GKEK.Phase d => T ε (GKEK.Phase.mk qa 0)) x ∂ηAvgA) := by
                rw [hConstId]
      _ = _ := hSubIntegral
  have hErrorAverage :
      |(∫ x in frontier A, T ε x ∂ηAvgA) -
          T ε (GKEK.Phase.mk qa 0) * (ηAvgA (frontier A)).toReal| ≤
        (C * Real.exp (-c₀ / ε)) * T ε (GKEK.Phase.mk qa 0) *
          (ηAvgA (frontier A)).toReal := by
    calc
      _ = |∫ x in frontier A,
            (T ε x - T ε (GKEK.Phase.mk qa 0)) ∂ηAvgA| :=
              congrArg abs hDiffIntegral
      _ ≤ ∫ x in frontier A,
            |T ε x - T ε (GKEK.Phase.mk qa 0)| ∂ηAvgA :=
              abs_integral_le_integral_abs
      _ ≤ ∫ x in frontier A,
            (C * Real.exp (-c₀ / ε)) * T ε (GKEK.Phase.mk qa 0) ∂ηAvgA :=
              hAbsIntegral
      _ = (C * Real.exp (-c₀ / ε)) * T ε (GKEK.Phase.mk qa 0) *
            (ηAvgA (frontier A)).toReal := hConstIntegral
  have hOccEq : ∀ x ∉ B,
      (GKEK.Internal.Assembly.infiniteTimeOccupation
        (GKEK.Internal.Assembly.selectedKilledEvolution w ε) x).toReal = T ε x := by
    intro x hx
    simpa [T] using (hPoint x hx).2.2.2.2
  have hAverageRaw :
      ∫ x in frontier A, T ε x ∂ηAvgA =
        ∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B x
          ∂GKEK.gibbs U ε := by
    calc
      ∫ x in frontier A, T ε x ∂ηAvgA =
          ∫ x in frontier A,
            (GKEK.Internal.Assembly.infiniteTimeOccupation
              (GKEK.Internal.Assembly.selectedKilledEvolution w ε) x).toReal ∂ηAvgA := by
                apply setIntegral_congr_fun isClosed_frontier.measurableSet
                intro x hx
                exact (hOccEq x (hFrontNotB hx)).symm
      _ = _ := by simpa using hAverageIntegral
  obtain ⟨ηSeedA, ηSeedB, hSourceSeed, hSeedMassPos, _, _⟩ :=
    GKEK.Internal.Assembly.finiteBoundarySeed U qa qb hU γ ε hγ hε lam hlevel
      A B hA hB w hwε
  rcases hSourceSeed with
    ⟨hSeedFiniteA, hSeedFiniteB, hSeedSupportA, hSeedSupportB, _, hSeedPair, hSeedUnique⟩
  rcases hSourceAvg with
    ⟨hAvgFiniteA, hAvgFiniteB, hAvgSupportA, hAvgSupportB, _, hAvgPair, _⟩
  have hEtaEq := hSeedUnique ηAvgA ηAvgB hAvgFiniteA hAvgFiniteB
    hAvgSupportA hAvgSupportB hAvgPair
  have hMassPos : 0 < GKEK.Internal.Assembly.sourceCapacityMass A ηAvgA := by
    rw [hEtaEq.1]
    exact hSeedMassPos
  have hMassTop : GKEK.Internal.Assembly.sourceCapacityMass A ηAvgA < ⊤ := by
    change ηAvgA (frontier A) < ⊤
    exact measure_lt_top ηAvgA (frontier A)
  have hMassRealPos :
      0 < (GKEK.Internal.Assembly.sourceCapacityMass A ηAvgA).toReal :=
    ENNReal.toReal_pos (ne_of_gt hMassPos) (ne_of_lt hMassTop)
  have hAverageError :
      |(∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B x
            ∂GKEK.gibbs U ε) -
          T ε (GKEK.Phase.mk qa 0) *
            (GKEK.Internal.Assembly.sourceCapacityMass A ηAvgA).toReal| ≤
        (C * Real.exp (-c₀ / ε)) * T ε (GKEK.Phase.mk qa 0) *
          (GKEK.Internal.Assembly.sourceCapacityMass A ηAvgA).toReal := by
    rw [← hAverageRaw]
    simpa [GKEK.Internal.Assembly.sourceCapacityMass, mul_assoc] using hErrorAverage
  have hDenPos : 0 < T ε (GKEK.Phase.mk qa 0) *
      (GKEK.Internal.Assembly.sourceCapacityMass A ηAvgA).toReal :=
    mul_pos hFlatε.2.1 hMassRealPos
  have hRatioRewrite :
      (∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B x
        ∂GKEK.gibbs U ε) /
          (T ε (GKEK.Phase.mk qa 0) *
            (GKEK.Internal.Assembly.sourceCapacityMass A ηAvgA).toReal) - 1 =
        ((∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B x
          ∂GKEK.gibbs U ε) -
            T ε (GKEK.Phase.mk qa 0) *
              (GKEK.Internal.Assembly.sourceCapacityMass A ηAvgA).toReal) /
          (T ε (GKEK.Phase.mk qa 0) *
            (GKEK.Internal.Assembly.sourceCapacityMass A ηAvgA).toReal) := by
    rw [div_sub' (ne_of_gt hDenPos), mul_one]
  have hRelative :
      |(∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B x
            ∂GKEK.gibbs U ε) /
          (T ε (GKEK.Phase.mk qa 0) *
            (GKEK.Internal.Assembly.sourceCapacityMass A ηAvgA).toReal) - 1| ≤
        C * Real.exp (-c₀ / ε) := by
    rw [hRatioRewrite, abs_div, abs_of_pos hDenPos]
    calc
      |(∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B x
          ∂GKEK.gibbs U ε) -
          T ε (GKEK.Phase.mk qa 0) *
            (GKEK.Internal.Assembly.sourceCapacityMass A ηAvgA).toReal| /
          (T ε (GKEK.Phase.mk qa 0) *
            (GKEK.Internal.Assembly.sourceCapacityMass A ηAvgA).toReal) ≤
        ((C * Real.exp (-c₀ / ε)) * T ε (GKEK.Phase.mk qa 0) *
          (GKEK.Internal.Assembly.sourceCapacityMass A ηAvgA).toReal) /
          (T ε (GKEK.Phase.mk qa 0) *
            (GKEK.Internal.Assembly.sourceCapacityMass A ηAvgA).toReal) :=
              div_le_div_of_nonneg_right hAverageError hDenPos.le
      _ = C * Real.exp (-c₀ / ε) := by
        rw [div_eq_iff (ne_of_gt hDenPos)]
        ring
  exact ⟨ηAvgA, ηAvgB, hSourceAvgOriginal, hMassTop, hMassRealPos, hRelative⟩
end GKEK.Internal.Examples.Cusp

end
