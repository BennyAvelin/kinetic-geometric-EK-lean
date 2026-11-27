/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.WeakSolutions
public import GeometricKineticEK.Helper.Cauchy.Defs
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Convergence of signed-source pairings
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set

namespace GKEK.Internal.Cauchy

set_option linter.style.haveILetI false in
private theorem weightedTestsEquivalenceCompactImageOfCompactSet
    {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {K : Set α} (hK : IsCompact K) (f : K → β) (hf : Continuous f) :
    IsCompact (Set.range f) := by
  letI instCauchyWeightedTestsEquivalenceSignedSourceLimitsCompact : CompactSpace K :=
    isCompact_iff_compactSpace.mp hK
  simpa using (isCompact_univ.image hf)

set_option linter.style.haveILetI false in
private theorem weightedTestsEquivalenceSignedSourceIntegralLimit
    {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [T2Space α]
      [OpensMeasurableSpace α]
    (μ : Measure α) (K : Set α) (hK : IsCompact K)
    (hμK : μ K < ⊤)
    (f : ℕ → α → ℝ) (g : α → ℝ)
    (hf : ∀ n, Continuous (f n)) (hg : Continuous g)
    (hfsupport : ∀ n, tsupport (f n) ⊆ K) (hgsupport : tsupport g ⊆ K)
    (hconv : UniformlyConverges f g) :
    Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  classical
  let μK := μ.restrict K
  have hKmeas : MeasurableSet K := hK.measurableSet
  letI instCauchyWeightedTestsEquivalenceSignedSourceFiniteMeasure : IsFiniteMeasure μK :=
    ⟨by simpa [μK] using hμK⟩
  have hrestricted : Tendsto
      (fun n => ∫ x, f n x ∂μK) atTop (𝓝 (∫ x, g x ∂μK)) := by
    have hmeas : ∀ n, AEStronglyMeasurable (f n) μK :=
      fun n => (hf n).aestronglyMeasurable
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
    let C : ℝ := |B| + 1
    have hbound : ∀ᶠ n in atTop, ∀ᵐ x ∂μK, ‖f n x‖ ≤ C := by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hconv 1 (by norm_num))
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      filter_upwards [ae_restrict_mem hKmeas] with x hxK
      have hdiff := hN n hn x
      have hgx : |g x| ≤ B := hB x hxK
      rw [Real.norm_eq_abs]
      calc
        |f n x| = |(f n x - g x) + g x| := by congr 1; ring
        _ ≤ |f n x - g x| + |g x| := abs_add_le _ _
        _ ≤ 1 + |B| := by
          apply add_le_add hdiff.le
          exact hgx.trans (le_abs_self B)
        _ = C := by simp [C, add_comm]
    have hlimit : ∀ᵐ x ∂μK, Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
      filter_upwards [] with x
      apply Metric.tendsto_nhds.mpr
      intro η hη
      filter_upwards [hconv η hη] with n hn
      simpa [Real.dist_eq] using hn x
    exact tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ => C) (Filter.Eventually.of_forall hmeas) hbound
      (integrable_const C) hlimit
  have hfull (F : α → ℝ) (hF : tsupport F ⊆ K) :
      ∫ x, F x ∂μ = ∫ x, F x ∂μK := by
    have hFindicator : K.indicator F = F := by
      funext x
      by_cases hx : x ∈ K
      · simp [hx]
      · have hFx : F x = 0 := by
          by_contra hn
          exact hx (hF (subset_tsupport F (Function.mem_support.mpr hn)))
        simp [hx, hFx]
    calc
      ∫ x, F x ∂μ = ∫ x, K.indicator F x ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun x => (congrFun hFindicator x).symm)
      _ = ∫ x in K, F x ∂μ := integral_indicator hKmeas
      _ = ∫ x, F x ∂μK := rfl
  have hfullf : (fun n => ∫ x, f n x ∂μK) =ᶠ[atTop]
      fun n => ∫ x, f n x ∂μ := by
    filter_upwards [] with n
    exact (hfull (f n) (hfsupport n)).symm
  have hfullg : ∫ x, g x ∂μ = ∫ x, g x ∂μK := hfull g hgsupport
  rw [hfullg]
  exact hrestricted.congr' hfullf

set_option linter.style.haveILetI false in
private theorem weightedTestsEquivalenceSignedSourceLimitsCore
    {α : Type*} [MetricSpace α] [MeasurableSpace α] [BorelSpace α] {D : Set α}
    (σ : GKEK.SignedRadonMeasureOn D) (ρ φ : α → ℝ)
    (hρ : ContinuousOn ρ D) (hρpos : ∀ x ∈ D, 0 < ρ x)
    (hφ : Continuous φ) (hK : HasCompactSupport φ) (hKD : tsupport φ ⊆ D)
    (vPlus vMinus : ℕ → α → ℝ)
    (hc : ∀ j, Continuous (vPlus j) ∧ Continuous (vMinus j))
    (hs : ∀ j, tsupport (vPlus j) ⊆ tsupport φ ∧
      tsupport (vMinus j) ⊆ tsupport φ)
    (hp : TendstoUniformly vPlus (fun x => φ x / ρ x) atTop)
    (hm : TendstoUniformly vMinus (fun x => φ x * ρ x) atTop) :
    Tendsto (fun j => GKEK.signedRadonPairing σ (vPlus j)) atTop
      (𝓝 (GKEK.signedRadonPairing σ (fun x => φ x / ρ x))) ∧
    Tendsto (fun j => GKEK.signedRadonPairing σ
      (fun x => vMinus j x / ρ x)) atTop
      (𝓝 (GKEK.signedRadonPairing σ φ)) := by
  classical
  let emb : tsupport φ → {x // x ∈ D} := fun x => ⟨x.1, hKD x.2⟩
  have hemb : Continuous emb :=
    (continuous_subtype_val : Continuous (fun x : tsupport φ => (x : α))).subtype_mk
      (fun x => hKD x.2)
  let Kσ : Set {x // x ∈ D} := Set.range emb
  have hKσ : IsCompact Kσ := by
    exact weightedTestsEquivalenceCompactImageOfCompactSet hK emb hemb
  have hKσval (x : {x // x ∈ D}) : x ∈ Kσ ↔ (x : α) ∈ tsupport φ := by
    constructor
    · rintro ⟨y, rfl⟩
      exact y.2
    · intro hx
      refine ⟨⟨x.1, hx⟩, ?_⟩
      apply Subtype.ext
      rfl
  have hρX : Continuous (fun x : {x // x ∈ D} => ρ x.1) := by
    apply continuousOn_univ.mp
    apply hρ.comp continuous_subtype_val.continuousOn
    intro x hx
    exact x.2
  have hφX : Continuous (fun x : {x // x ∈ D} => φ x.1) := hφ.comp continuous_subtype_val
  have hρne (x : {x // x ∈ D}) : ρ x.1 ≠ 0 := ne_of_gt (hρpos x.1 x.2)
  have hquotPlus : Continuous (fun x : {x // x ∈ D} => φ x.1 / ρ x.1) :=
    hφX.div hρX hρne
  have hrecip : Continuous (fun x : {x // x ∈ D} => (ρ x.1)⁻¹) := hρX.inv₀ hρne
  obtain ⟨B, hB⟩ := hKσ.exists_bound_of_continuousOn hrecip.continuousOn
  let C : ℝ := |B| + 1
  have hC : 0 < C := by positivity
  have hrecipBound (x : {x // x ∈ D}) (hx : x ∈ Kσ) : |(ρ x.1)⁻¹| ≤ C := by
    calc
      |(ρ x.1)⁻¹| ≤ B := hB x hx
      _ ≤ |B| := le_abs_self B
      _ ≤ C := by simp [C]
  let fPlus : ℕ → {x // x ∈ D} → ℝ := fun j x => vPlus j x.1
  let gPlus : {x // x ∈ D} → ℝ := fun x => φ x.1 / ρ x.1
  have hfPlus (j : ℕ) : Continuous (fPlus j) := (hc j).1.comp continuous_subtype_val
  have hgPlus : Continuous gPlus := hquotPlus
  have hsPlus (j : ℕ) : tsupport (fPlus j) ⊆ Kσ := by
    apply closure_minimal
    · intro x hx
      have hx0 : vPlus j x.1 ≠ 0 := by
        simpa [fPlus] using Function.mem_support.mp hx
      exact (hKσval x).2 ((hs j).1
        (subset_tsupport (vPlus j) (Function.mem_support.mpr hx0)))
    · exact hKσ.isClosed
  have hsGPlus : tsupport gPlus ⊆ Kσ := by
    apply closure_minimal
    · intro x hx
      have hx0 : φ x.1 / ρ x.1 ≠ 0 := by
        simpa [gPlus] using Function.mem_support.mp hx
      have hφ0 : φ x.1 ≠ 0 := by
        intro hzero
        exact hx0 (by simp [hzero])
      exact (hKσval x).2
        (subset_tsupport φ (Function.mem_support.mpr hφ0))
    · exact hKσ.isClosed
  have hpConv : UniformlyConverges fPlus gPlus := by
    have hp' := Metric.tendstoUniformly_iff.mp hp
    intro η hη
    filter_upwards [hp' η hη] with j hj x
    simpa [fPlus, gPlus, Real.dist_eq, abs_sub_comm] using hj x.1
  let fMinus : ℕ → {x // x ∈ D} → ℝ := fun j x => vMinus j x.1 / ρ x.1
  let gMinus : {x // x ∈ D} → ℝ := fun x => φ x.1
  have hfMinus (j : ℕ) : Continuous (fMinus j) :=
    ((hc j).2.comp continuous_subtype_val).div hρX hρne
  have hgMinus : Continuous gMinus := hφX
  have hsMinus (j : ℕ) : tsupport (fMinus j) ⊆ Kσ := by
    apply closure_minimal
    · intro x hx
      have hx0 : vMinus j x.1 / ρ x.1 ≠ 0 := by
        simpa [fMinus] using Function.mem_support.mp hx
      have hv0 : vMinus j x.1 ≠ 0 := by
        intro hzero
        exact hx0 (by simp [hzero])
      exact (hKσval x).2 ((hs j).2
        (subset_tsupport (vMinus j) (Function.mem_support.mpr hv0)))
    · exact hKσ.isClosed
  have hsGMinus : tsupport gMinus ⊆ Kσ := by
    apply closure_minimal
    · intro x hx
      have hx0 : φ x.1 ≠ 0 := by
        simpa [gMinus] using Function.mem_support.mp hx
      exact (hKσval x).2 (subset_tsupport φ (Function.mem_support.mpr hx0))
    · exact hKσ.isClosed
  have hmConv : UniformlyConverges fMinus gMinus := by
    intro η hη
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      ((Metric.tendstoUniformly_iff.mp hm) (η / C) (div_pos hη hC))
    filter_upwards [Filter.eventually_ge_atTop N] with j hj x
    by_cases hxK : x ∈ Kσ
    · have hdiff := hN j hj x.1
      have hdiff' : |vMinus j x.1 - φ x.1 * ρ x.1| < η / C := by
        simpa [Real.dist_eq, abs_sub_comm] using hdiff
      have hdiv : vMinus j x.1 / ρ x.1 - φ x.1 =
          (vMinus j x.1 - φ x.1 * ρ x.1) / ρ x.1 := by
        field_simp [hρne x]
      rw [hdiv, div_eq_mul_inv, abs_mul]
      calc
        |vMinus j x.1 - φ x.1 * ρ x.1| * |(ρ x.1)⁻¹|
            ≤ |vMinus j x.1 - φ x.1 * ρ x.1| * C :=
          mul_le_mul_of_nonneg_left (hrecipBound x hxK) (abs_nonneg _)
        _ < (η / C) * C := mul_lt_mul_of_pos_right hdiff' hC
        _ = η := by rw [div_mul_cancel₀ η hC.ne']
    · have hvzero : vMinus j x.1 = 0 := by
        by_contra hv
        exact hxK ((hKσval x).2
          ((hs j).2 (subset_tsupport (vMinus j) (Function.mem_support.mpr hv))))
      have hφzero : φ x.1 = 0 := by
        by_contra hφ
        exact hxK ((hKσval x).2
          (subset_tsupport φ (Function.mem_support.mpr hφ)))
      simpa [fMinus, gMinus, hvzero, hφzero] using hη
  have hpositiveFinite : σ.positive Kσ < ⊤ :=
    σ.positive_regular.toIsFiniteMeasureOnCompacts.lt_top_of_isCompact hKσ
  have hnegativeFinite : σ.negative Kσ < ⊤ :=
    σ.negative_regular.toIsFiniteMeasureOnCompacts.lt_top_of_isCompact hKσ
  have hplusPos := weightedTestsEquivalenceSignedSourceIntegralLimit
    σ.positive Kσ hKσ hpositiveFinite fPlus gPlus hfPlus hgPlus hsPlus hsGPlus hpConv
  have hplusNeg := weightedTestsEquivalenceSignedSourceIntegralLimit
    σ.negative Kσ hKσ hnegativeFinite fPlus gPlus hfPlus hgPlus hsPlus hsGPlus hpConv
  have hminusPos := weightedTestsEquivalenceSignedSourceIntegralLimit
    σ.positive Kσ hKσ hpositiveFinite fMinus gMinus hfMinus hgMinus hsMinus hsGMinus hmConv
  have hminusNeg := weightedTestsEquivalenceSignedSourceIntegralLimit
    σ.negative Kσ hKσ hnegativeFinite fMinus gMinus hfMinus hgMinus hsMinus hsGMinus hmConv
  constructor
  · simpa [GKEK.signedRadonPairing, fPlus, gPlus] using hplusPos.sub hplusNeg
  · simpa [GKEK.signedRadonPairing, fMinus, gMinus] using hminusPos.sub hminusNeg

/-- A step in the proof of item (item:weighted-tests-equivalence): uniformly convergent compactly
supported tests converge under the signed Radon pairing, both before and after division by a
positive continuous density. -/
theorem weightedTestsEquivalenceSignedSourceLimits
    {α : Type*} [MetricSpace α] [MeasurableSpace α] [BorelSpace α] {D : Set α}
    (σ : GKEK.SignedRadonMeasureOn D) (ρ φ : α → ℝ)
    (hρ : ContinuousOn ρ D) (hρpos : ∀ x ∈ D, 0 < ρ x)
    (hφ : Continuous φ) (hK : HasCompactSupport φ) (hKD : tsupport φ ⊆ D)
    (vPlus vMinus : ℕ → α → ℝ)
    (hc : ∀ j, Continuous (vPlus j) ∧ Continuous (vMinus j))
    (hs : ∀ j, tsupport (vPlus j) ⊆ tsupport φ ∧
      tsupport (vMinus j) ⊆ tsupport φ)
    (hp : TendstoUniformly vPlus (fun x => φ x / ρ x) atTop)
    (hm : TendstoUniformly vMinus (fun x => φ x * ρ x) atTop) :
    Tendsto (fun j => GKEK.signedRadonPairing σ (vPlus j)) atTop
      (𝓝 (GKEK.signedRadonPairing σ (fun x => φ x / ρ x))) ∧
    Tendsto (fun j => GKEK.signedRadonPairing σ
      (fun x => vMinus j x / ρ x)) atTop
      (𝓝 (GKEK.signedRadonPairing σ φ)) :=
  weightedTestsEquivalenceSignedSourceLimitsCore σ ρ φ hρ hρpos hφ hK hKD
    vPlus vMinus hc hs hp hm

end GKEK.Internal.Cauchy
