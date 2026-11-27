/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.EqEkPoissonGlobal
public import GeometricKineticEK.Helper.Assembly.EqEkAveraging
public import GeometricKineticEK.Helper.Assembly.EncTerminalDisjointness

/-! # Capacity averaging and the exterior Poisson equation

Proposition (lem:ek-averaging). -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace GKEK.Internal.Assembly

private theorem ekAveragingHasWeakGradientCongr {d : ℕ}
    {D : Set (GKEK.Phase d)} {u v : GKEK.Phase d → ℝ}
    {G : GKEK.Phase d → GKEK.Pos d}
    (h : GKEK.HasWeakMomentumGradientOn D u G)
    (huv : ∀ x ∈ D, u x = v x) :
    GKEK.HasWeakMomentumGradientOn D v G := by
  obtain ⟨hD, hG, hu, hGl, hweak⟩ := h
  refine ⟨hD, hG, ?_, hGl, ?_⟩
  · intro K hK hKD
    refine (hu K hK hKD).ae_eq ?_
    exact (ae_restrict_iff' hK.measurableSet).2
      (Filter.Eventually.of_forall fun x hx => huv x (hKD hx))
  · intro φ hφ hφD i
    rw [← hweak φ hφ hφD i]
    refine setIntegral_congr_fun hD.measurableSet fun x hx => ?_
    simp only [huv x hx]

private theorem ekAveragingWeakEquationCongr {d : ℕ}
    {D : Set (GKEK.Phase d)} {U : GKEK.Pos d → ℝ} {γ ε : ℝ}
    {u v : GKEK.Phase d → ℝ}
    (h : GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε u (fun _ => 1))
    (huv : ∀ x ∈ D, u x = v x) :
    GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε v (fun _ => 1) := by
  have huAE : u =ᵐ[volume.restrict D] v :=
    (ae_restrict_iff' h.1.measurableSet).2
      (Filter.Eventually.of_forall fun x hx => huv x hx)
  refine ⟨h.1, LocallyIntegrableOn.congr huAE h.2.1, h.2.2.1, ?_⟩
  intro φ hφ hφD
  calc
    (∫ x in D, v x *
        (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume) =
        ∫ x in D, u x *
          (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume := by
      apply integral_congr_ae
      filter_upwards [huAE] with x hx
      simp [hx]
    _ = ∫ x in D, (1 : ℝ) * φ x ∂volume := h.2.2.2 φ hφ hφD
    _ = ∫ x in D, (fun _ : GKEK.Phase d => (1 : ℝ)) x * φ x ∂volume := rfl

/-- Proposition (lem:ek-averaging): the canonical infinite-time occupation has the exterior Poisson
regularity and equation, and its boundary integral equals the selected adjoint Gibbs average. -/
theorem ekAveragingLemma {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (lam : ℝ)
    (hlevel : GKEK.IsLevel U qa qb lam) (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) :
    let wε := GKEK.Internal.Assembly.selectedKilledEvolution w ε
    let Tε : GKEK.Phase d → ℝ := fun x =>
      (GKEK.Internal.Assembly.infiniteTimeOccupation wε x).toReal
    (∀ x ∉ B,
      GKEK.Internal.Assembly.infiniteTimeOccupation wε x < ⊤ ∧
      GKEK.Raw.hitTime (fun k t y => w ε k t y) x < ⊤ ∧
      GKEK.Internal.Assembly.infiniteTimeOccupation wε x =
        GKEK.Raw.hitTime (fun k t y => w ε k t y) x ∧
      0 ≤ Tε x ∧
      Tε x = (GKEK.Raw.hitTime (fun k t y => w ε k t y) x).toReal) ∧
    ContinuousOn Tε Bᶜ ∧
    GKEK.MomentumSobolevOn Bᶜ Tε ∧
    GKEK.WeakNegativeGeneratorEquationOn .forward Bᶜ U γ ε Tε (fun _ => 1) ∧
    ∃ ηA ηB : Measure (GKEK.Phase d),
      GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
        (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) ηA ηB ∧
      ∫ x in frontier A, Tε x ∂ηA =
        ∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B x
          ∂GKEK.gibbs U ε := by
  classical
  intro wε Tε
  let occ : GKEK.Phase d → ℝ≥0∞ :=
    GKEK.Internal.Assembly.infiniteTimeOccupation wε
  let rawT : GKEK.Phase d → ℝ≥0∞ :=
    fun x => GKEK.Raw.hitTime (fun k t y => w ε k t y) x
  have hGlobal := GKEK.Internal.Assembly.poissonGlobal U qa qb hU γ ε hγ hε lam
    hlevel B hB w hw
  change
    (∀ x ∉ B, rawT x < ⊤ ∧ occ x = rawT x) ∧
      ((∀ x ∉ B, 0 ≤ (rawT x).toReal) ∧
        ContinuousOn (fun x => (rawT x).toReal) Bᶜ ∧
        GKEK.MomentumSobolevOn Bᶜ (fun x => (rawT x).toReal) ∧
        GKEK.WeakNegativeGeneratorEquationOn .forward Bᶜ U γ ε
          (fun x => (rawT x).toReal) (fun _ => 1)) at hGlobal
  rcases hGlobal with ⟨hExt, hGlobal⟩
  rcases hGlobal with ⟨hNonneg, hContRaw, hSobRaw, hEqRaw⟩
  have hRawEqOcc : ∀ x ∈ Bᶜ, (rawT x).toReal = (occ x).toReal := by
    intro x hx
    exact congrArg ENNReal.toReal (hExt x (by simpa using hx)).2.symm
  have hContOcc : ContinuousOn (fun x => (occ x).toReal) Bᶜ :=
    hContRaw.congr fun x hx => (hRawEqOcc x hx).symm
  rcases hSobRaw with ⟨G, hGradRaw⟩
  have hSobOcc : GKEK.MomentumSobolevOn Bᶜ (fun x => (occ x).toReal) :=
    ⟨G, ekAveragingHasWeakGradientCongr hGradRaw hRawEqOcc⟩
  have hEqOcc : GKEK.WeakNegativeGeneratorEquationOn .forward Bᶜ U γ ε
      (fun x => (occ x).toReal) (fun _ => 1) :=
    ekAveragingWeakEquationCongr hEqRaw hRawEqOcc
  have hPoint : ∀ x ∉ B,
      occ x < ⊤ ∧ rawT x < ⊤ ∧ occ x = rawT x ∧
        0 ≤ (occ x).toReal ∧ (occ x).toReal = (rawT x).toReal := by
    intro x hx
    have hext := hExt x hx
    refine ⟨?_, hext.1, hext.2, ENNReal.toReal_nonneg, ?_⟩
    · rw [hext.2]
      exact hext.1
    · exact congrArg ENNReal.toReal hext.2
  obtain ⟨_, _, _, hForA⟩ :=
    GKEK.Internal.Assembly.terminalDisjointness U qa qb hU lam hlevel B hB
  obtain ⟨hAclosed, hABdisjoint, _⟩ := hForA A hA
  have hFrontExterior : ∀ x ∈ frontier A, x ∉ B := by
    intro x hx
    have hxA : x ∈ A := by
      have hxClosure : x ∈ closure A := frontier_subset_closure hx
      rwa [hAclosed.closure_eq] at hxClosure
    exact Set.disjoint_left.mp hABdisjoint hxA
  let wSlice : ℝ → ℝ → GKEK.Phase d → ℝ := fun k t x => w ε k t x
  have hwSlice : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (wSlice k) := by
    intro k hk
    simpa [wSlice] using hw k hk
  obtain ⟨ηA, ηB, hSource, _, Tavg, _, hTavgRaw, hAverage⟩ :=
    GKEK.Internal.Assembly.ekAveraging U qa qb hU γ ε hγ hε lam hlevel A B hA hB
      wSlice hwSlice
  have hTavgOcc : ∀ x ∈ Bᶜ, Tavg x = (occ x).toReal := by
    intro x hx
    have hxB : x ∉ B := by simpa using hx
    calc
      Tavg x = (rawT x).toReal := by simpa [rawT, wSlice] using hTavgRaw x hxB
      _ = (occ x).toReal := hRawEqOcc x hx
  have hTavgOccFront : ∀ x ∈ frontier A, Tavg x = (occ x).toReal := by
    intro x hx
    exact hTavgOcc x (hFrontExterior x hx)
  refine ⟨hPoint, ?_, hSobOcc, hEqOcc, ⟨ηA, ηB, hSource, ?_⟩⟩
  · simpa [Tε, occ] using hContOcc
  · calc
      ∫ x in frontier A, (occ x).toReal ∂ηA =
          ∫ x in frontier A, Tavg x ∂ηA := by
            apply setIntegral_congr_fun isClosed_frontier.measurableSet
            intro x hx
            exact (hTavgOccFront x hx).symm
      _ = ∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B x
            ∂GKEK.gibbs U ε := hAverage

end GKEK.Internal.Assembly

end
