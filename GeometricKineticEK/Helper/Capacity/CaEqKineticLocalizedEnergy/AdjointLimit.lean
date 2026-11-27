/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.PhaseOperatorBounds
public import GeometricKineticEK.Helper.Cauchy.LcEqIbp.StationaryGibbsOperatorCompactBounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Limit of the localized adjoint energy term
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal ContDiff

namespace GKEK.Internal.Capacity

/-- A step in the proof of equation (ca:eq:kinetic-localized-energy), supporting the localized
 identity and its cutoff-term limit. -/
theorem kineticLocalizedEnergy_adjointLimit {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (χ : GKEK.Phase d → ℝ)
    (hχ : GKEK.IsPhaseTest χ) (w : ℝ → GKEK.Phase d → ℝ)
    (u : GKEK.Phase d → ℝ) (hu : ContinuousOn u (tsupport χ))
    (hw : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0),
      AEStronglyMeasurable (w δ) ((GKEK.gibbs U ε).restrict (tsupport χ)))
    (hlim : TendstoUniformlyOn w u (nhdsWithin (0 : ℝ) (Ioi 0)) (tsupport χ)) :
    Tendsto
      (fun δ => ∫ x, w δ x ^ 2 * GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
        ∂GKEK.gibbs U ε)
      (nhdsWithin (0 : ℝ) (Ioi 0))
      (𝓝 (∫ x, u x ^ 2 * GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
        ∂GKEK.gibbs U ε)) := by
  let K : Set (GKEK.Phase d) := tsupport χ
  let μ : Measure (GKEK.Phase d) := GKEK.gibbs U ε
  let F : ℝ → GKEK.Phase d → ℝ := fun δ x =>
    (w δ x * w δ x) * GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
  let f : GKEK.Phase d → ℝ := fun x =>
    (u x * u x) * GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
  let A : GKEK.Phase d → ℝ := fun x =>
    GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
  let G : GKEK.Phase d → ℝ := fun x =>
    -GKEK.gibbsAdjointTestOperator .forward U γ ε (fun z => χ z.2) (0, x)
  let l : Filter ℝ := nhdsWithin (0 : ℝ) (Ioi 0)
  have hK : IsCompact K := by
    exact hχ.2
  have hqrange : GKEK.Phase.q '' (Set.univ : Set (GKEK.Phase d)) =
      (Set.univ : Set (GKEK.Pos d)) := by
    ext q
    constructor
    · intro _
      trivial
    · intro _
      exact ⟨GKEK.Phase.mk q 0, by simp, rfl⟩
  have hUlocal : LocallyLipschitzOn
      (GKEK.Phase.q '' (Set.univ : Set (GKEK.Phase d))) U := by
    rw [hqrange]
    exact (locallyLipschitzOn_univ).2 hUlip
  have hPhaseOpData :=
    GKEK.Internal.Cauchy.weightedTestsEquivalencePhaseOperatorData
      U γ ε hγ hε Set.univ isOpen_univ hUlocal .forward χ hχ (Set.subset_univ _)
  have hGsupport : tsupport G ⊆ K := by
    simpa [G, K, GKEK.gibbsAdjointTestOperator] using hPhaseOpData.2.2.1
  have hAzero {x : GKEK.Phase d} (hx : x ∉ K) : A x = 0 := by
    have hxG : x ∉ tsupport G := fun hGx => hx (hGsupport hGx)
    have hx' : x ∉ closure (Function.support G) := by
      simpa [tsupport] using hxG
    have hxNotSupport : x ∉ Function.support G := fun hxs => hx' (subset_closure hxs)
    have hGx : G x = 0 := by
      simpa only [Function.mem_support, not_not] using hxNotSupport
    have hneg : -A x = 0 := by
      simpa [G, A, GKEK.gibbsAdjointTestOperator] using hGx
    exact neg_eq_zero.mp hneg
  have hχ2 : ContDiff ℝ 2 χ := hχ.1.of_le (by norm_num)
  obtain ⟨hμK, COp, hCOp, hOperatorBounds⟩ :=
    GKEK.Internal.Cauchy.lionsStationaryGibbsOperator_compactBounds
      U γ ε hγ hε hUlip K hK
  have hOperatorData := hOperatorBounds .forward χ hχ2
  have hAmeas : Measurable A := by
    simpa [A, GKEK.gibbsAdjointTestOperator] using hOperatorData.1
  have hApoint (x : GKEK.Phase d) (hx : x ∈ K) :
      ‖A x‖ ≤ COp * (‖fderiv ℝ χ x‖ + ‖iteratedFDeriv ℝ 2 χ x‖) := by
    simpa [A, GKEK.gibbsAdjointTestOperator] using hOperatorData.2.1 x hx
  have hFderivCont : Continuous (fun x : GKEK.Phase d => fderiv ℝ χ x) :=
    hχ.1.continuous_fderiv (by norm_num)
  have hHessCont : Continuous
      (fun x : GKEK.Phase d => iteratedFDeriv ℝ 2 χ x) :=
    hχ.1.continuous_iteratedFDeriv (by norm_num)
  obtain ⟨D1raw, hD1raw⟩ := hK.exists_bound_of_continuousOn
    (continuous_norm.comp hFderivCont).continuousOn
  obtain ⟨D2raw, hD2raw⟩ := hK.exists_bound_of_continuousOn
    (continuous_norm.comp hHessCont).continuousOn
  let D1 : ℝ := max D1raw 0
  let D2 : ℝ := max D2raw 0
  have hD1nonneg : 0 ≤ D1 := by
    change 0 ≤ max D1raw 0
    exact le_max_right _ _
  have hD2nonneg : 0 ≤ D2 := by
    change 0 ≤ max D2raw 0
    exact le_max_right _ _
  have hD1bound (x : GKEK.Phase d) (hx : x ∈ K) :
      ‖fderiv ℝ χ x‖ ≤ D1 := by
    calc
      ‖fderiv ℝ χ x‖ = ‖‖fderiv ℝ χ x‖‖ := by simp
      _ ≤ D1raw := hD1raw x hx
      _ ≤ D1 := by change D1raw ≤ max D1raw 0; exact le_max_left _ _
  have hD2bound (x : GKEK.Phase d) (hx : x ∈ K) :
      ‖iteratedFDeriv ℝ 2 χ x‖ ≤ D2 := by
    calc
      ‖iteratedFDeriv ℝ 2 χ x‖ = ‖‖iteratedFDeriv ℝ 2 χ x‖‖ := by simp
      _ ≤ D2raw := hD2raw x hx
      _ ≤ D2 := by change D2raw ≤ max D2raw 0; exact le_max_left _ _
  obtain ⟨Mraw, hMraw⟩ := hK.exists_bound_of_continuousOn
    (continuous_norm.comp_continuousOn hu)
  let M : ℝ := max Mraw 0
  have hMnonneg : 0 ≤ M := by
    change 0 ≤ max Mraw 0
    exact le_max_right _ _
  have huBound (x : GKEK.Phase d) (hx : x ∈ K) : ‖u x‖ ≤ M := by
    calc
      ‖u x‖ = ‖‖u x‖‖ := by simp
      _ ≤ Mraw := hMraw x hx
      _ ≤ M := by change Mraw ≤ max Mraw 0; exact le_max_left _ _
  let Bop : ℝ := COp * (D1 + D2)
  have hBop : 0 ≤ Bop := by
    dsimp [Bop]
    exact mul_nonneg hCOp (add_nonneg hD1nonneg hD2nonneg)
  have hAbound (x : GKEK.Phase d) (hx : x ∈ K) : ‖A x‖ ≤ Bop := by
    calc
      ‖A x‖ ≤ COp * (‖fderiv ℝ χ x‖ + ‖iteratedFDeriv ℝ 2 χ x‖) :=
        hApoint x hx
      _ ≤ COp * (D1 + D2) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (hD1bound x hx) (hD2bound x hx)) hCOp
      _ = Bop := rfl
  let B : ℝ := (M + 1) ^ 2 * Bop
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  let bound : GKEK.Phase d → ℝ := K.indicator (fun _ => B)
  have hboundIntegrable : Integrable bound μ := by
    rw [show bound = K.indicator (fun _ => B) from rfl,
      integrable_indicator_iff hK.measurableSet]
    exact integrableOn_const (ne_of_lt hμK)
  have hlim' := hlim
  rw [Metric.tendstoUniformlyOn_iff] at hlim'
  have hwBound : ∀ᶠ δ in l, ∀ x ∈ K, ‖w δ x‖ ≤ M + 1 := by
    filter_upwards [hlim' 1 (by norm_num)] with δ hδ x hx
    have hdist : ‖w δ x - u x‖ < 1 := by
      simpa [dist_comm, dist_eq_norm] using hδ x hx
    calc
      ‖w δ x‖ = ‖(w δ x - u x) + u x‖ := by congr 1; ring
      _ ≤ ‖w δ x - u x‖ + ‖u x‖ := norm_add_le _ _
      _ ≤ 1 + M := add_le_add (le_of_lt hdist) (huBound x hx)
      _ = M + 1 := by ring
  have hFmeas : ∀ᶠ δ in l, AEStronglyMeasurable (F δ) μ := by
    filter_upwards [hw] with δ hwd
    have hwd2 : AEStronglyMeasurable (w δ * w δ) (μ.restrict K) := by
      simpa [μ, K] using hwd.mul hwd
    have hprod : AEStronglyMeasurable
        (fun x => (w δ x * w δ x) * A x) (μ.restrict K) := by
      change AEStronglyMeasurable ((w δ * w δ) * A) (μ.restrict K)
      exact hwd2.mul hAmeas.aestronglyMeasurable
    have hindicator : AEStronglyMeasurable
        (K.indicator (fun x => (w δ x * w δ x) * A x)) μ :=
      (aestronglyMeasurable_indicator_iff hK.measurableSet).2 hprod
    have hEq : K.indicator (fun x => (w δ x * w δ x) * A x) = F δ := by
      funext x
      by_cases hx : x ∈ K
      · simp [F, A, hx]
      · simp [F, A, hx, hAzero hx]
    rw [← hEq]
    exact hindicator
  have hFbound : ∀ᶠ δ in l, ∀ᵐ x ∂μ, ‖F δ x‖ ≤ bound x := by
    filter_upwards [hwBound] with δ hδ
    filter_upwards with x
    by_cases hx : x ∈ K
    · have hsq : ‖w δ x‖ ^ 2 ≤ (M + 1) ^ 2 := by
        calc
          ‖w δ x‖ ^ 2 = ‖w δ x‖ * ‖w δ x‖ := by rw [pow_two]
          _ ≤ (M + 1) * ‖w δ x‖ :=
            mul_le_mul_of_nonneg_right (hδ x hx) (norm_nonneg _)
          _ ≤ (M + 1) * (M + 1) :=
            mul_le_mul_of_nonneg_left (hδ x hx) (by linarith [hMnonneg])
          _ = (M + 1) ^ 2 := by rw [pow_two]
      have hmul : ‖(w δ x * w δ x) * A x‖ ≤ (M + 1) ^ 2 * Bop := by
        calc
          ‖(w δ x * w δ x) * A x‖ = ‖w δ x‖ ^ 2 * ‖A x‖ := by
            rw [norm_mul, norm_mul, ← pow_two]
          _ ≤ (M + 1) ^ 2 * Bop :=
            mul_le_mul hsq (hAbound x hx) (norm_nonneg _) (by positivity)
      simpa [F, bound, B, hx] using hmul
    · have hA := hAzero hx
      have hFzero : F δ x = 0 := by simp [F, A, hA]
      simp [bound, hx, hFzero]
  have hPointwise : ∀ᵐ x ∂μ, Tendsto (fun δ => F δ x) l (𝓝 (f x)) := by
    apply Filter.Eventually.of_forall
    intro x
    by_cases hx : x ∈ K
    · have hpoint := hlim.tendsto_at hx
      have hsq : Tendsto (fun δ => w δ x * w δ x) l (𝓝 (u x * u x)) :=
        hpoint.mul hpoint
      have hconst : Tendsto (fun _ : ℝ => A x) l (𝓝 (A x)) := tendsto_const_nhds
      simpa [F, f, A] using hsq.mul hconst
    · have hA := hAzero hx
      simp [F, f, A, hA]
  have hDCT := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (bound := bound) hFmeas hFbound hboundIntegrable hPointwise
  simpa [F, f, μ, l, pow_two] using hDCT

end GKEK.Internal.Capacity

end
