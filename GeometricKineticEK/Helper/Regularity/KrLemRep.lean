/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrEqRep

/-! # Whole-space retarded representation -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace GKEK.Internal.Regularity

private theorem repDataLowerBound {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (F₁ : ℝ × GKEK.Phase d → GKEK.Pos d)
    (F₂ : ℝ × GKEK.Phase d → ℝ) (m : Measure (ℝ × GKEK.Phase d))
    (hcf : HasCompactSupport f) (hcF₁ : HasCompactSupport F₁)
    (hcF₂ : HasCompactSupport F₂) (hcm : IsCompact m.support) :
    ∃ b : ℝ,
      (∀ z ∈ Function.support f, b ≤ z.1) ∧
      (∀ z ∈ Function.support F₁, b ≤ z.1) ∧
      (∀ z ∈ Function.support F₂, b ≤ z.1) ∧
      (∀ z ∈ m.support, b ≤ z.1) := by
  let S : Set (ℝ × GKEK.Phase d) :=
    ((tsupport f ∪ tsupport F₁) ∪ tsupport F₂) ∪ m.support
  have hS : IsCompact S := by
    exact ((hcf.union hcF₁).union hcF₂).union hcm
  obtain ⟨b, hb⟩ := hS.bddBelow_image continuous_fst.continuousOn
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact hb ⟨z, by dsimp [S]; exact Or.inl (Or.inl (Or.inl (subset_tsupport _ hz))), rfl⟩
  · intro z hz
    exact hb ⟨z, by dsimp [S]; exact Or.inl (Or.inl (Or.inr (subset_tsupport _ hz))), rfl⟩
  · intro z hz
    exact hb ⟨z, by dsimp [S]; exact Or.inl (Or.inr (subset_tsupport _ hz)), rfl⟩
  · intro z hz
    exact hb ⟨z, by dsimp [S]; exact Or.inr hz, rfl⟩

private theorem repK₁_eq_zero_of_time_nonpos {d : ℕ}
    (z : ℝ × GKEK.Phase d) (ht : z.1 ≤ 0) :
    z.1 • GKEK.gradQ (fun w => retardedKernel w.1 w.2) z +
      GKEK.gradP (fun w => retardedKernel w.1 w.2) z = 0 := by
  simp [GKEK.gradQ, GKEK.gradP, retardedKernel, not_lt.mpr ht, gradient]

private theorem repLagTime {d : ℕ} (z z' : ℝ × GKEK.Phase d) :
    (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1 = z.1 - z'.1 := by
  simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
  ring

private theorem repScalarHorizonPointwise {d : ℕ}
    (τ₀ : ℝ) (h : ℝ × GKEK.Phase d → ℝ)
    (hh : ∀ z ∈ Function.support h, -τ₀ ≤ z.1)
    (z z' : ℝ × GKEK.Phase d) (hz : z.1 ≤ 0) :
    retardedKernel (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1
        (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).2 * h z' =
      (if 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀ then
        retardedKernel (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).2 * h z' else 0) := by
  by_cases hzero : h z' = 0
  · simp [hzero]
  · have hsupport : z' ∈ Function.support h := by
      simpa [Function.mem_support] using hzero
    have hupper : z.1 - z'.1 ≤ τ₀ := by
      linarith [hh z' hsupport]
    by_cases hlag : 0 < z.1 - z'.1
    · simp [hlag, hupper]
    · have hkernel : retardedKernel
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).2 = 0 := by
        rw [repLagTime]
        simp [retardedKernel, hlag]
      simp [hlag, hkernel]

private theorem repVectorHorizonPointwise {d : ℕ}
    (τ₀ : ℝ) (F₁ : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hF₁ : ∀ z ∈ Function.support F₁, -τ₀ ≤ z.1)
    (z z' : ℝ × GKEK.Phase d) (hz : z.1 ≤ 0) :
    inner ℝ
        ((GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1 •
          GKEK.gradQ (fun w => retardedKernel w.1 w.2)
            (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) +
          GKEK.gradP (fun w => retardedKernel w.1 w.2)
            (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F₁ z') =
      (if 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀ then
        inner ℝ
          ((GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1 •
            GKEK.gradQ (fun w => retardedKernel w.1 w.2)
              (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) +
            GKEK.gradP (fun w => retardedKernel w.1 w.2)
              (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F₁ z') else 0) := by
  by_cases hzero : F₁ z' = 0
  · simp [hzero]
  · have hsupport : z' ∈ Function.support F₁ := by
      simpa [Function.mem_support] using hzero
    have hupper : z.1 - z'.1 ≤ τ₀ := by
      linarith [hF₁ z' hsupport]
    by_cases hlag : 0 < z.1 - z'.1
    · simp [hlag, hupper]
    · have htime : (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1 ≤ 0 := by
        rw [repLagTime]
        exact le_of_not_gt hlag
      have hkernel := repK₁_eq_zero_of_time_nonpos
        (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) htime
      simp [hlag, hkernel]

private theorem repMeasureHorizonIntegral {d : ℕ}
    (τ₀ : ℝ) (m : Measure (ℝ × GKEK.Phase d))
    (hm : ∀ z ∈ m.support, -τ₀ ≤ z.1)
    (z : ℝ × GKEK.Phase d) (hz : z.1 ≤ 0) :
    (∫ z', retardedKernel
        (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1
        (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).2 ∂m) =
      ∫ z', (if 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀ then
        retardedKernel (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).2 else 0) ∂m := by
  apply integral_congr_ae
  filter_upwards [Measure.support_mem_ae] with z' hz'
  have hupper : z.1 - z'.1 ≤ τ₀ := by linarith [hz, hm z' hz']
  by_cases hlag : 0 < z.1 - z'.1
  · simp [hlag, hupper]
  · have htime : (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1 ≤ 0 := by
      rw [repLagTime]
      exact le_of_not_gt hlag
    have hkernel : retardedKernel
        (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1
        (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).2 = 0 := by
      rw [repLagTime]
      simp [retardedKernel, hlag]
    simp [hlag, hkernel]

/-- The whole-space retarded representation, statement; proof follows. The retarded formula, local
integrability, and finite-horizon restriction are all stated with the source's compact support and
tested equation hypotheses. -/
theorem representationLemmaWithHorizon {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ)
    (F₁ : ℝ × GKEK.Phase d → GKEK.Pos d)
    (F₂ : ℝ × GKEK.Phase d → ℝ)
    (m : Measure (ℝ × GKEK.Phase d))
    (hf : Integrable f) (hF₁ : Integrable F₁) (hF₂ : Integrable F₂)
    (hcf : HasCompactSupport f) (hcF₁ : HasCompactSupport F₁)
    (hcF₂ : HasCompactSupport F₂) [IsFiniteMeasure m]
    (hcm : IsCompact m.support)
    (heq : ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ →
      ∫ z, f z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z) ∂volume =
        -∫ z, inner ℝ (F₁ z) (GKEK.gradP φ z) ∂volume +
          ∫ z, F₂ z * φ z ∂volume - ∫ z, φ z ∂m) :
    let G : ℝ × GKEK.Phase d → ℝ := fun z =>
      GKEK.Internal.Regularity.retardedKernel z.1 z.2
    let k₁ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
      z.1 • GKEK.gradQ G z + GKEK.gradP G z
    let u₁ : ℝ × GKEK.Phase d → ℝ := fun z =>
      ∫ z', inner ℝ (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z))
        (F₁ z') ∂volume
    let u₂ : ℝ × GKEK.Phase d → ℝ := fun z =>
      ∫ z', G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * F₂ z' ∂volume
    let uₘ : ℝ × GKEK.Phase d → ℝ := fun z =>
      ∫ z', G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂m
    (∀ K : Set (ℝ × GKEK.Phase d), IsCompact K →
      IntegrableOn u₁ K ∧ IntegrableOn u₂ K ∧ IntegrableOn uₘ K) ∧
    (∀ᵐ z ∂volume,
      ∃ _hI₁ : Integrable
        (fun z' => inner ℝ (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z))
          (F₁ z')) volume,
      ∃ _hI₂ : Integrable
        (fun z' => G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * F₂ z') volume,
      ∃ _hIₘ : Integrable
        (fun z' => G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) m,
      f z = u₁ z + u₂ z - uₘ z) ∧
    (∀ τ₀ : ℝ, 0 ≤ τ₀ →
      (∀ z ∈ Function.support F₁, -τ₀ ≤ z.1) →
      (∀ z ∈ Function.support F₂, -τ₀ ≤ z.1) →
      (∀ z ∈ m.support, -τ₀ ≤ z.1) →
      ∀ᵐ z ∂volume.restrict {z : ℝ × GKEK.Phase d | z.1 ≤ 0},
        z.1 ≤ 0 ∧
        ∃ _hI₁ : Integrable
          (fun z' => inner ℝ (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z))
            (F₁ z')) volume,
        ∃ _hI₂ : Integrable
          (fun z' => G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * F₂ z') volume,
        ∃ _hIₘ : Integrable
          (fun z' => G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) m,
        u₁ z = ∫ z',
          (if 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀ then
            inner ℝ (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z))
              (F₁ z') else 0) ∂volume ∧
        u₂ z = ∫ z',
          (if 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀ then
            G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * F₂ z' else 0) ∂volume ∧
        uₘ z = ∫ z',
          (if 0 < z.1 - z'.1 ∧ z.1 - z'.1 ≤ τ₀ then
            G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) else 0) ∂m) := by
  classical
  dsimp only
  obtain ⟨b, _hbf, hbF₁, hbF₂, hbm⟩ :=
    repDataLowerBound f F₁ F₂ m hcf hcF₁ hcF₂ hcm
  let G : ℝ × GKEK.Phase d → ℝ := fun z => retardedKernel z.1 z.2
  let k₁ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    z.1 • GKEK.gradQ G z + GKEK.gradP G z
  let u₁ : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ z', inner ℝ (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z))
      (F₁ z') ∂volume
  let u₂ : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ z', G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * F₂ z' ∂volume
  let uₘ : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ z', G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂m
  have hformula := retardedRepresentation f F₁ F₂ m hf hF₁ hF₂ hcf hcF₁
    hcF₂ hcm heq
  have hlocal : ∀ K : Set (ℝ × GKEK.Phase d), IsCompact K →
      IntegrableOn u₁ K ∧ IntegrableOn u₂ K ∧ IntegrableOn uₘ K := by
    intro K hK
    obtain ⟨T, hT⟩ := hK.bddAbove_image continuous_fst.continuousOn
    have hA : MeasurableSet K := hK.measurableSet
    have hAT : K ⊆ {z : ℝ × GKEK.Phase d | z.1 ≤ T} := by
      intro z hz
      exact hT ⟨z, hz, rfl⟩
    have hbound := retardedConvolutionIntegrability b T F₂ F₁ m hF₂ hF₁
      hbF₂ hbF₁ hbm K hA hAT
    rcases hbound with ⟨_, _, _, hI₂, hI₁, hIₘ, _, _, _, _, _⟩
    exact ⟨by simpa [u₁, k₁, G] using hI₁,
      by simpa [u₂, G] using hI₂,
      by simpa [uₘ, G] using hIₘ⟩
  have hformula' : ∀ᵐ z ∂volume,
      ∃ hI₁ : Integrable
        (fun z' => inner ℝ (k₁ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z))
          (F₁ z')) volume,
      ∃ hI₂ : Integrable
        (fun z' => G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * F₂ z') volume,
      ∃ hIₘ : Integrable
        (fun z' => G (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) m,
      f z = u₁ z + u₂ z - uₘ z := by
    simpa [G, k₁, u₁, u₂, uₘ] using hformula
  refine ⟨hlocal, hformula', ?_⟩
  intro τ₀ hτ₀ hτF₁ hτF₂ hτm
  have hset : MeasurableSet {z : ℝ × GKEK.Phase d | z.1 ≤ 0} :=
    measurableSet_le continuous_fst.measurable measurable_const
  filter_upwards [ae_restrict_mem hset, ae_restrict_of_ae hformula] with z hzset hzrep
  rcases hzrep with ⟨hI₁, hI₂, hIₘ, _hEq⟩
  refine ⟨?_, hI₁, hI₂, hIₘ, ?_, ?_, ?_⟩
  · exact hzset
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z' =>
      repVectorHorizonPointwise τ₀ F₁ hτF₁ z z' hzset
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z' =>
      repScalarHorizonPointwise τ₀ F₂ hτF₂ z z' hzset
  · exact repMeasureHorizonIntegral τ₀ m hτm z hzset

end GKEK.Internal.Regularity

end
