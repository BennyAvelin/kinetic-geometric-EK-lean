/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsLocalPoincare
public import GeometricKineticEK.Helper.Diffusive.CpLemKineticCsLocalPolynomialCubeScaling

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import TauCeti.Analysis.Calculus.Gradient

/-!
# Local kinetic Poincaré inequality with polynomial constants
-/

@[expose] public section

open MeasureTheory Set Topology
open scoped ENNReal

namespace GKEK.Internal.Diffusive

private theorem kineticCsLocalPositionCubeClosureCompact {d : ℕ}
    (c : GKEK.Pos d) (r : ℝ) :
    IsCompact (closure {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r}) := by
  let ePos : GKEK.Pos d ≃ₜ (Fin d → ℝ) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  let K : Set (Fin d → ℝ) :=
    {q | ∀ i : Fin d, q i ∈ Set.Icc (c i - r) (c i + r)}
  have hK : IsCompact K := by
    simpa [K, Set.mem_Icc] using
      (isCompact_pi_infinite fun i : Fin d =>
        (isCompact_Icc : IsCompact (Set.Icc (c i - r) (c i + r))))
  have hKpos : IsCompact (ePos ⁻¹' K) := ePos.isCompact_preimage.mpr hK
  have hcube : {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r} ⊆ ePos ⁻¹' K := by
    intro q hq
    change ∀ i : Fin d, (ePos q) i ∈ Set.Icc (c i - r) (c i + r)
    intro i
    have hi := abs_lt.mp (hq i)
    simpa [ePos] using (show c i - r ≤ q i ∧ q i ≤ c i + r by constructor <;> linarith)
  have hclosure :
      closure {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r} ⊆ ePos ⁻¹' K :=
    closure_minimal hcube hKpos.isClosed
  exact hKpos.of_isClosed_subset isClosed_closure hclosure

private theorem kineticCsLocalPositionCubeOpen {d : ℕ}
    (c : GKEK.Pos d) (r : ℝ) :
    IsOpen {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r} := by
  have hcoord (i : Fin d) : Continuous (fun q : GKEK.Pos d => q i) := by
    change Continuous (fun q : PiLp 2 (fun _ : Fin d => ℝ) => q.ofLp i)
    exact PiLp.continuous_apply 2 _ i
  have hi (i : Fin d) : IsOpen {q : GKEK.Pos d | |q i - c i| < r} :=
    isOpen_lt (continuous_abs.comp ((hcoord i).sub continuous_const)) continuous_const
  have hset : {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r} =
      ⋂ i : Fin d, {q : GKEK.Pos d | |q i - c i| < r} := by
    ext q
    simp
  rw [hset]
  exact isOpen_iInter_of_finite hi

private theorem kineticCsLocalGradientEssentiallyBounded {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (center : GKEK.Pos d) (r : ℝ) :
    GKEK.EssentiallyBoundedVectorOn volume
      {q : GKEK.Pos d | ∀ i : Fin d, |q i - center i| < r} (gradient U) := by
  classical
  let Q : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - center i| < r}
  have hQopen : IsOpen Q := kineticCsLocalPositionCubeOpen center r
  have hQcompact : IsCompact (closure Q) := kineticCsLocalPositionCubeClosureCompact center r
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hQcompact
    (hUlip.locallyLipschitzOn (s := closure Q))
  have hbound : ∀ q ∈ Q, ‖gradient U q‖ ≤ L := by
    intro q hq
    have hnhds : closure Q ∈ 𝓝 q := Filter.mem_of_superset (hQopen.mem_nhds hq)
      subset_closure
    have hderiv := norm_fderiv_le_of_lipschitzOn ℝ hnhds hL
    calc
      ‖gradient U q‖ = ‖fderiv ℝ U q‖ := by
        rw [gradient]
        exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.norm_map _
      _ ≤ L := hderiv
  change MemLp (gradient U) ⊤ (volume.restrict Q)
  apply memLp_top_of_bound ((TauCeti.measurable_gradient U).aestronglyMeasurable.restrict) L
  filter_upwards [ae_restrict_mem hQopen.measurableSet] with q hq
  exact hbound q hq

/-- Lemma (cp:lem:kinetic-cs-local). For each fixed product cube, this gives one Poincaré constant
uniform in `ε` and the eligible functions, together with common polynomial control for comparable
cubes whose centers lie in a compact set. -/
theorem kineticCsLocalUniform {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (hγ : 0 < γ)
    (hUlip : LocallyLipschitz U) (Kcenters : Set (GKEK.Phase d))
    (hKcompact : IsCompact Kcenters) (cside Cside : ℝ)
    (hside : 0 < cside ∧ cside ≤ Cside) :
    (∀ center : GKEK.Phase d, ∀ r_q r_p : ℝ, 0 < r_q → 0 < r_p →
      ∃ C_Q : ℝ, 0 < C_Q ∧
        GKEK.EssentiallyBoundedVectorOn volume
          {q : GKEK.Pos d | ∀ i : Fin d, |q i - center.q i| < r_q} (gradient U) ∧
        ∀ ε, 0 < ε → ε ≤ 1 → ∀ f : GKEK.Phase d → ℝ, ∀ G : GKEK.Phase d → GKEK.Pos d,
          GKEK.WeakNegativeGeneratorEquationOn .forward
            (GKEK.Internal.Wells.phaseProductCube center r_q r_p) U γ ε f (fun _ => 0) →
          GKEK.HasWeakMomentumGradientOn
            (GKEK.Internal.Wells.phaseProductCube center r_q r_p) f G →
          MemLp f (2 : ℝ≥0∞)
            (volume.restrict (GKEK.Internal.Wells.phaseProductCube center r_q r_p)) →
          MemLp G (2 : ℝ≥0∞)
            (volume.restrict (GKEK.Internal.Wells.phaseProductCube center r_q r_p)) →
          Real.sqrt (∫ x in GKEK.Internal.Wells.phaseProductCube center r_q r_p,
            |f x - ⨍ y in GKEK.Internal.Wells.phaseProductCube center r_q r_p, f y ∂volume| ^ 2) ≤
            C_Q * Real.sqrt (∫ x in GKEK.Internal.Wells.phaseProductCube center r_q r_p,
              ‖G x‖ ^ 2)) ∧
    ∃ Q : Set (GKEK.Pos d), IsCompact Q ∧
      ∃ M C N : ℝ, 0 ≤ M ∧ 0 < C ∧ 0 ≤ N ∧
        ∀ center ∈ Kcenters, ∀ ℓ r_q r_p : ℝ,
          0 < ℓ → ℓ ≤ 1 → cside * ℓ ≤ r_q → r_q ≤ Cside * ℓ →
            cside * ℓ ≤ r_p → r_p ≤ Cside * ℓ →
          {q : GKEK.Pos d | ∀ i : Fin d, |q i - center.q i| < r_q} ⊆ Q ∧
          GKEK.EssentiallyBoundedVectorOn volume
            {q : GKEK.Pos d | ∀ i : Fin d, |q i - center.q i| < r_q} (gradient U) ∧
          (∀ᵐ q ∂volume.restrict
            {q : GKEK.Pos d | ∀ i : Fin d, |q i - center.q i| < r_q},
            ‖gradient U q‖ ≤ M) ∧
          ∀ ε, 0 < ε → ε ≤ 1 → ∀ f : GKEK.Phase d → ℝ, ∀ G : GKEK.Phase d → GKEK.Pos d,
            GKEK.WeakNegativeGeneratorEquationOn .forward
              (GKEK.Internal.Wells.phaseProductCube center r_q r_p) U γ ε f (fun _ => 0) →
            GKEK.HasWeakMomentumGradientOn
              (GKEK.Internal.Wells.phaseProductCube center r_q r_p) f G →
            MemLp f (2 : ℝ≥0∞)
              (volume.restrict (GKEK.Internal.Wells.phaseProductCube center r_q r_p)) →
            MemLp G (2 : ℝ≥0∞)
              (volume.restrict (GKEK.Internal.Wells.phaseProductCube center r_q r_p)) →
            Real.sqrt (∫ x in GKEK.Internal.Wells.phaseProductCube center r_q r_p,
              |f x - ⨍ y in GKEK.Internal.Wells.phaseProductCube center r_q r_p, f y ∂volume| ^ 2) ≤
              C * ℓ ^ (-N) * Real.sqrt (∫ x in GKEK.Internal.Wells.phaseProductCube center r_q r_p,
                ‖G x‖ ^ 2) := by
  classical
  refine ⟨?_, ?_⟩
  · intro center r_q r_p hr_q hr_p
    have hGrad : GKEK.EssentiallyBoundedVectorOn volume
        {q : GKEK.Pos d | ∀ i : Fin d, |q i - center.q i| < r_q} (gradient U) :=
      kineticCsLocalGradientEssentiallyBounded U hUlip center.q r_q
    obtain ⟨C_Q, hC_Q, hEstimate⟩ :=
      GKEK.Internal.Diffusive.kineticCsLocalPoincare U γ hγ center r_q r_p
        hr_q hr_p hUlip hGrad
    refine ⟨C_Q, hC_Q, hGrad, ?_⟩
    intro ε hε hε1 f G hEquation hWeakGradient hf hG
    exact hEstimate ε hε hε1 f G hEquation hWeakGradient hf hG
  · obtain ⟨Q, hQcompact, M, C, N, hM, hC, hN, hFamily⟩ :=
      GKEK.Internal.Diffusive.kineticCsLocalPolynomialCubeScaling U γ hγ hUlip
        Kcenters hKcompact cside Cside hside
    refine ⟨Q, hQcompact, M, C, N, hM, hC, hN, ?_⟩
    intro center hcenter ℓ r_q r_p hℓ hℓ1 hqlo hqhi hplo hphi
    obtain ⟨hsubset, hGrad, hGradBound, C_Q, hC_Q, hC_Qpoly, hEstimate⟩ :=
      hFamily center hcenter ℓ r_q r_p hℓ hℓ1 hqlo hqhi hplo hphi
    refine ⟨hsubset, hGrad, hGradBound, ?_⟩
    intro ε hε hε1 f G hEquation hWeakGradient hf hG
    have hMoment := hEstimate ε hε hε1 f G hEquation hWeakGradient hf hG
    let cube : Set (GKEK.Pos d) :=
      {q | ∀ i : Fin d, |q i - center.q i| < r_q}
    let phaseCube := GKEK.Internal.Wells.phaseProductCube center r_q r_p
    have hEnergyNonneg :
        0 ≤ Real.sqrt (∫ x in phaseCube, ‖G x‖ ^ 2) := Real.sqrt_nonneg _
    calc
      Real.sqrt (∫ x in phaseCube,
          |f x - ⨍ y in phaseCube, f y ∂volume| ^ 2) ≤
          C_Q * Real.sqrt (∫ x in phaseCube, ‖G x‖ ^ 2) := by
            simpa [cube, phaseCube] using hMoment
      _ ≤ C * ℓ ^ (-N) * Real.sqrt (∫ x in phaseCube, ‖G x‖ ^ 2) := by
            exact mul_le_mul_of_nonneg_right hC_Qpoly hEnergyNonneg

end GKEK.Internal.Diffusive
