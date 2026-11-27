/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqLocalPairing.BilinearLimit
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyCutoff.PhaseDifferentialData
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyGradientOnCompact
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Bulk limits for reversed-time cutoff pairings -/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace GKEK.Internal.Cauchy

private theorem dualityCutoffBulk_existsNormBoundOnCompact {α β : Type*}
    [TopologicalSpace α] [T2Space α] [NormedAddCommGroup β] [NormedSpace ℝ β]
    {K : Set α} (hK : IsCompact K) (f : α → β) (hf : Continuous f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨B, hB⟩ := hK.bddAbove_image (f := fun x => ‖f x‖) hf.continuousOn.norm
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro x hx
  have hxf : ‖f x‖ ∈ (fun x => ‖f x‖) '' K := ⟨x, hx, rfl⟩
  exact (hB hxf).trans (le_max_left _ _)

private theorem dualityCutoffBulk_hamiltonianData {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U) (K : Set (Phase d))
    (hK : IsCompact K) (χ : Phase d → ℝ) (hχ : IsPhaseTest χ) :
    Measurable (fun x => hamiltonianTransport U (fun z => χ z.2) (0, x)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K,
        ‖hamiltonianTransport U (fun z => χ z.2) (0, x)‖ ≤ C := by
  let Q : Phase d → Pos d := fun x => gradQ (fun z => χ z.2) (0, x)
  let P : Phase d → Pos d := fun x => gradP (fun z => χ z.2) (0, x)
  obtain ⟨⟨hQ, _⟩, ⟨hP, _⟩, _⟩ := kineticCauchyPhaseDifferentialData χ hχ
  have hp : Continuous (fun x : Phase d => x.p) :=
    WithLp.continuous_snd 2 (Pos d) (Pos d)
  have hq : Continuous (fun x : Phase d => x.q) :=
    WithLp.continuous_fst 2 (Pos d) (Pos d)
  have hgrad := forceEnergyGradientOnCompact U Set.univ isOpen_univ
    (hLip.locallyLipschitzOn (s := Set.univ)) (Phase.q '' K)
    (hK.image hq) (by intro x hx; exact Set.mem_univ _)
  obtain ⟨Bm, hBm, hpbound⟩ :=
    dualityCutoffBulk_existsNormBoundOnCompact hK (fun x : Phase d => x.p) hp
  obtain ⟨Bq, hBq, hQbound⟩ := dualityCutoffBulk_existsNormBoundOnCompact hK Q hQ
  obtain ⟨Bp, hBp, hPbound⟩ := dualityCutoffBulk_existsNormBoundOnCompact hK P hP
  obtain ⟨BU, hBU, hUbound⟩ := hgrad.2
  have hUbound' (x : Phase d) (hx : x ∈ K) : ‖gradient U x.q‖ ≤ BU :=
    hUbound x.q ⟨x, hx, rfl⟩
  have hUmeas : Measurable (fun x : Phase d => gradient U x.q) :=
    hgrad.1.comp hq.measurable
  have hTmeas : Measurable
      (fun x : Phase d => hamiltonianTransport U (fun z => χ z.2) (0, x)) := by
    change Measurable (fun x => inner ℝ x.p (Q x) - inner ℝ (gradient U x.q) (P x))
    exact (hp.measurable.inner hQ.measurable).sub (hUmeas.inner hP.measurable)
  refine ⟨hTmeas, ⟨Bm * Bq + BU * Bp, by positivity, ?_⟩⟩
  intro x hx
  change ‖inner ℝ x.p (Q x) - inner ℝ (gradient U x.q) (P x)‖ ≤ _
  calc
    _ ≤ ‖inner ℝ x.p (Q x)‖ +
        ‖inner ℝ (gradient U x.q) (P x)‖ := norm_sub_le _ _
    _ ≤ ‖x.p‖ * ‖Q x‖ + ‖gradient U x.q‖ * ‖P x‖ :=
      add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ Bm * Bq + BU * Bp := by
      apply add_le_add
      · exact mul_le_mul (hpbound x hx) (hQbound x hx) (norm_nonneg _) hBm
      · exact mul_le_mul (hUbound' x hx) (hPbound x hx) (norm_nonneg _) hBU

private def dualityCutoffBulkScalarCoefficient :
    ℝ →L[ℝ] ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.mul ℝ ℝ)

private def dualityCutoffBulkMomentumCoefficient {d : ℕ} :
    Pos d →L[ℝ] ℝ →L[ℝ] Pos d →L[ℝ] ℝ :=
  ((ContinuousLinearMap.smulRightL ℝ ℝ (Pos d →L[ℝ] ℝ))
    (ContinuousLinearMap.id ℝ ℝ)).comp (innerSL ℝ)

private theorem dualityCutoffBulk_scalarCoefficientBound (C : ℝ) :
    ∃ B : ℝ, ∀ c : ℝ, |c| ≤ C →
      ‖dualityCutoffBulkScalarCoefficient c‖ ≤ B := by
  obtain ⟨B, _, hB⟩ := dualityCutoffBulk_existsNormBoundOnCompact
    (K := Set.Icc (-C) C) isCompact_Icc dualityCutoffBulkScalarCoefficient
      dualityCutoffBulkScalarCoefficient.continuous
  refine ⟨B, ?_⟩
  intro c hc
  exact hB c (abs_le.mp hc)

private theorem dualityCutoffBulk_integrableOfRestrict {X E : Type*}
    [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) (S : Set X) (f : X → E)
    (hzero : ∀ x, x ∉ S → f x = 0)
    (hf : Integrable f (μ.restrict S)) : Integrable f μ := by
  have hsupport : Function.support f ⊆ S := by
    intro x hx
    by_contra hxS
    exact (Function.mem_support.mp hx) (hzero x hxS)
  exact (integrableOn_iff_integrable_of_support_subset hsupport).mp hf

private theorem dualityCutoffBulk_integralOfRestrict {X : Type*}
    [MeasurableSpace X] (μ : Measure X) (S : Set X) (hS : MeasurableSet S)
    (f : X → ℝ) (hzero : ∀ x, x ∉ S → f x = 0) :
    (∫ x, f x ∂μ) = ∫ x, f x ∂(μ.restrict S) := by
  have hindicator : S.indicator f = f := by
    funext x
    by_cases hx : x ∈ S
    · simp [Set.indicator, hx]
    · simp [Set.indicator, hx, hzero x hx]
  calc
    (∫ x, f x ∂μ) = ∫ x, S.indicator f x ∂μ := by rw [hindicator]
    _ = ∫ x in S, f x ∂μ := integral_indicator hS
    _ = ∫ x, f x ∂(μ.restrict S) := rfl

set_option linter.style.haveILetI false
/-- The reversed time cutoff step in the proof of Lemma (ca:lem:duality); the supported source,
transport, and momentum-flux pairings converge by the compactly supported product argument used in
the evolution identity. -/
theorem dualityCutoffBulkLimit {d : ℕ} (U : Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (χ : Phase d → ℝ) (hχ : IsPhaseTest χ) (ν : Measure ℝ) [SFinite ν]
    (a b e eStar : ℕ → ℝ × Phase d → ℝ)
    (A B : ℕ → ℝ × Phase d → Pos d)
    (a₀ b₀ e₀ eStar₀ : ℝ × Phase d → ℝ)
    (A₀ B₀ : ℝ × Phase d → Pos d) :
    let μ := ν.prod ((gibbs U ε).restrict (tsupport χ))
    let μfull := ν.prod (gibbs U ε)
    let P := fun x => gradP (fun z => χ z.2) (0, x)
    let H := fun x => hamiltonianTransport U (fun z => χ z.2) (0, x)
    let source := fun a b e eStar (z : ℝ × Phase d) =>
      χ z.2 * (e z * b z - a z * eStar z)
    let trans := fun a b (z : ℝ × Phase d) => a z * b z * H z.2
    let flux := fun a b A B (z : ℝ × Phase d) =>
      inner ℝ (b z • A z - a z • B z) (P z.2)
    ((∀ n, MemLp (a n) 2 μ) ∧ MemLp a₀ 2 μ ∧
      Tendsto (fun n => eLpNorm (fun z => a n z - a₀ z) 2 μ) atTop (𝓝 0)) →
    ((∀ n, MemLp (b n) 2 μ) ∧ MemLp b₀ 2 μ ∧
      Tendsto (fun n => eLpNorm (fun z => b n z - b₀ z) 2 μ) atTop (𝓝 0)) →
    ((∀ n, MemLp (e n) 2 μ) ∧ MemLp e₀ 2 μ ∧
      Tendsto (fun n => eLpNorm (fun z => e n z - e₀ z) 2 μ) atTop (𝓝 0)) →
    ((∀ n, MemLp (eStar n) 2 μ) ∧ MemLp eStar₀ 2 μ ∧
      Tendsto (fun n => eLpNorm (fun z => eStar n z - eStar₀ z) 2 μ) atTop (𝓝 0)) →
    ((∀ n, MemLp (A n) 2 μ) ∧ MemLp A₀ 2 μ ∧
      Tendsto (fun n => eLpNorm (fun z => A n z - A₀ z) 2 μ) atTop (𝓝 0)) →
    ((∀ n, MemLp (B n) 2 μ) ∧ MemLp B₀ 2 μ ∧
      Tendsto (fun n => eLpNorm (fun z => B n z - B₀ z) 2 μ) atTop (𝓝 0)) →
    (∀ n, Integrable (source (a n) (b n) (e n) (eStar n)) μfull ∧
      Integrable (trans (a n) (b n)) μfull ∧
      Integrable (flux (a n) (b n) (A n) (B n)) μfull) ∧
    Tendsto
      (fun n =>
        (∫ τ, ∫ x, source (a n) (b n) (e n) (eStar n) (τ, x) ∂gibbs U ε ∂ν) -
          (∫ τ, ∫ x, trans (a n) (b n) (τ, x) ∂gibbs U ε ∂ν) -
          γ * ε * (∫ τ, ∫ x, flux (a n) (b n) (A n) (B n) (τ, x)
            ∂gibbs U ε ∂ν)) atTop
      (𝓝
        ((∫ τ, ∫ x, source a₀ b₀ e₀ eStar₀ (τ, x) ∂gibbs U ε ∂ν) -
          (∫ τ, ∫ x, trans a₀ b₀ (τ, x) ∂gibbs U ε ∂ν) -
          γ * ε * (∫ τ, ∫ x, flux a₀ b₀ A₀ B₀ (τ, x) ∂gibbs U ε ∂ν))) := by
  dsimp only
  intro ha hb he heStar hA hB
  have _hGuards : 0 < γ ∧ 0 < ε := ⟨hγ, hε⟩
  letI instCauchyDualityCutoffBulkGibbsSFinite : SFinite (gibbs U ε) := by
    rw [gibbs]
    infer_instance
  let K : Set (Phase d) := tsupport χ
  let μ : Measure (ℝ × Phase d) := ν.prod ((gibbs U ε).restrict K)
  let μfull : Measure (ℝ × Phase d) := ν.prod (gibbs U ε)
  let S : Set (ℝ × Phase d) := Set.univ ×ˢ K
  let Q : Phase d → Pos d := fun x => gradQ (fun z => χ z.2) (0, x)
  let P : Phase d → Pos d := fun x => gradP (fun z => χ z.2) (0, x)
  let H : Phase d → ℝ := fun x => hamiltonianTransport U (fun z => χ z.2) (0, x)
  let source (a b e eStar : ℝ × Phase d → ℝ) (z : ℝ × Phase d) :=
    χ z.2 * (e z * b z - a z * eStar z)
  let trans (a b : ℝ × Phase d → ℝ) (z : ℝ × Phase d) := a z * b z * H z.2
  let flux (a b : ℝ × Phase d → ℝ) (A B : ℝ × Phase d → Pos d)
      (z : ℝ × Phase d) :=
    inner ℝ (b z • A z - a z • B z) (P z.2)
  let Bχ : ℝ × Phase d → ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
    fun z => dualityCutoffBulkScalarCoefficient (χ z.2)
  let BH : ℝ × Phase d → ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
    fun z => dualityCutoffBulkScalarCoefficient (H z.2)
  let BP : ℝ × Phase d → ℝ →L[ℝ] Pos d →L[ℝ] ℝ :=
    fun z => dualityCutoffBulkMomentumCoefficient (P z.2)
  have hK : IsCompact K := by simpa [K] using hχ.2.isCompact
  have hKmeas : MeasurableSet K := hK.measurableSet
  have hSmeas : MeasurableSet S := MeasurableSet.univ.prod hKmeas
  have hχcont : Continuous χ := hχ.1.continuous
  have hχzero (x : Phase d) (hx : x ∉ K) : χ x = 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds
  have hdiff := kineticCauchyPhaseDifferentialData χ hχ
  obtain ⟨⟨hQcont, hQsupport⟩, ⟨hPcont, hPsupport⟩, _⟩ := hdiff
  have hQzero (x : Phase d) (hx : x ∉ K) : Q x = 0 := by
    by_contra hne
    exact hx (hQsupport (Function.mem_support.mpr hne))
  have hPzero (x : Phase d) (hx : x ∉ K) : P x = 0 := by
    by_contra hne
    exact hx (hPsupport (Function.mem_support.mpr hne))
  have hHdata := dualityCutoffBulk_hamiltonianData U hLip K hK χ hχ
  have hHmeas : Measurable H := by simpa [H] using hHdata.1
  obtain ⟨CH, hCH, hHboundK⟩ := hHdata.2
  have hHzero (x : Phase d) (hx : x ∉ K) : H x = 0 := by
    change inner ℝ x.p (Q x) - inner ℝ (gradient U x.q) (P x) = 0
    simp [hQzero x hx, hPzero x hx]
  obtain ⟨Cχ, hCχ, hχboundK⟩ :=
    dualityCutoffBulk_existsNormBoundOnCompact hK χ hχcont
  have hχbound (x : Phase d) : ‖χ x‖ ≤ Cχ := by
    by_cases hx : x ∈ K
    · exact hχboundK x hx
    · rw [hχzero x hx]
      simpa using hCχ
  have hHbound (x : Phase d) : ‖H x‖ ≤ CH := by
    by_cases hx : x ∈ K
    · exact hHboundK x hx
    · rw [hHzero x hx]
      simpa using hCH
  let KP : Set (Pos d) := P '' K ∪ {0}
  have hKP : IsCompact KP := by
    exact (hK.image hPcont).union isCompact_singleton
  have hPImage (x : Phase d) : P x ∈ KP := by
    by_cases hx : x ∈ K
    · exact Or.inl ⟨x, hx, rfl⟩
    · right
      rw [hPzero x hx]
      simp
  obtain ⟨CBP, _, hBPboundKP⟩ :=
    dualityCutoffBulk_existsNormBoundOnCompact hKP
      dualityCutoffBulkMomentumCoefficient
      dualityCutoffBulkMomentumCoefficient.continuous
  obtain ⟨CBχ, hCBχ⟩ := dualityCutoffBulk_scalarCoefficientBound Cχ
  obtain ⟨CBH, hCBH⟩ := dualityCutoffBulk_scalarCoefficientBound CH
  have hBχbound (z : ℝ × Phase d) : ‖Bχ z‖ ≤ CBχ := by
    change ‖dualityCutoffBulkScalarCoefficient (χ z.2)‖ ≤ CBχ
    apply hCBχ
    simpa [Real.norm_eq_abs] using hχbound z.2
  have hBHbound (z : ℝ × Phase d) : ‖BH z‖ ≤ CBH := by
    change ‖dualityCutoffBulkScalarCoefficient (H z.2)‖ ≤ CBH
    apply hCBH
    simpa [Real.norm_eq_abs] using hHbound z.2
  have hBPbound (z : ℝ × Phase d) : ‖BP z‖ ≤ CBP :=
    hBPboundKP (P z.2) (hPImage z.2)
  have hBχmeas : Measurable Bχ :=
    dualityCutoffBulkScalarCoefficient.continuous.measurable.comp
      (hχcont.measurable.comp measurable_snd)
  have hBHmeas : Measurable BH :=
    dualityCutoffBulkScalarCoefficient.continuous.measurable.comp
      (hHmeas.comp measurable_snd)
  have hBPmeas : Measurable BP :=
    dualityCutoffBulkMomentumCoefficient.continuous.measurable.comp
      (hPcont.measurable.comp measurable_snd)
  have hBχmem : MemLp Bχ ∞ μ := by
    apply memLp_top_of_bound (μ := μ) (f := Bχ)
      hBχmeas.aestronglyMeasurable CBχ
    filter_upwards with z
    exact hBχbound z
  have hBHmem : MemLp BH ∞ μ := by
    apply memLp_top_of_bound (μ := μ) (f := BH)
      hBHmeas.aestronglyMeasurable CBH
    filter_upwards with z
    exact hBHbound z
  have hBPmem : MemLp BP ∞ μ := by
    apply memLp_top_of_bound (μ := μ) (f := BP)
      hBPmeas.aestronglyMeasurable CBP
    filter_upwards with z
    exact hBPbound z
  have hμrestrict : μ = μfull.restrict S := by
    dsimp [μ, μfull, S]
    calc
      ν.prod ((gibbs U ε).restrict K) =
          (ν.restrict Set.univ).prod ((gibbs U ε).restrict K) := by simp
      _ = (ν.prod (gibbs U ε)).restrict (Set.univ ×ˢ K) :=
        Measure.prod_restrict Set.univ K
  have hBχapply (z : ℝ × Phase d) (v w : ℝ) :
      Bχ z v w = χ z.2 * (v * w) := by
    simp [Bχ, dualityCutoffBulkScalarCoefficient]
  have hBHapply (z : ℝ × Phase d) (v w : ℝ) :
      BH z v w = H z.2 * (v * w) := by
    simp [BH, dualityCutoffBulkScalarCoefficient]
  have hBPapply (z : ℝ × Phase d) (v : ℝ) (W : Pos d) :
      BP z v W = v * inner ℝ W (P z.2) := by
    simp [BP, dualityCutoffBulkMomentumCoefficient,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, real_inner_comm]
  have hSourceEq (n : ℕ) (z : ℝ × Phase d) :
      source (a n) (b n) (e n) (eStar n) z =
        Bχ z (e n z) (b n z) - Bχ z (a n z) (eStar n z) := by
    rw [hBχapply, hBχapply]
    simp only [source]
    ring
  have hSource₀Eq (z : ℝ × Phase d) :
      source a₀ b₀ e₀ eStar₀ z =
        Bχ z (e₀ z) (b₀ z) - Bχ z (a₀ z) (eStar₀ z) := by
    rw [hBχapply, hBχapply]
    simp only [source]
    ring
  have hTransEq (n : ℕ) (z : ℝ × Phase d) :
      trans (a n) (b n) z = BH z (a n z) (b n z) := by
    rw [hBHapply]
    simp only [trans]
    ring
  have hTrans₀Eq (z : ℝ × Phase d) :
      trans a₀ b₀ z = BH z (a₀ z) (b₀ z) := by
    rw [hBHapply]
    simp only [trans]
    ring
  have hFluxEq (n : ℕ) (z : ℝ × Phase d) :
      flux (a n) (b n) (A n) (B n) z =
        BP z (b n z) (A n z) - BP z (a n z) (B n z) := by
    simp [flux, hBPapply, inner_sub_left, inner_smul_left]
  have hFlux₀Eq (z : ℝ × Phase d) :
      flux a₀ b₀ A₀ B₀ z = BP z (b₀ z) (A₀ z) - BP z (a₀ z) (B₀ z) := by
    simp [flux, hBPapply, inner_sub_left, inner_smul_left]
  have hEB := localPairing_tendsto_integral_bilinear μ Bχ hBχmem e e₀ he b b₀ hb
  have hAEstar :=
    localPairing_tendsto_integral_bilinear μ Bχ hBχmem a a₀ ha eStar eStar₀ heStar
  have hAB := localPairing_tendsto_integral_bilinear μ BH hBHmem a a₀ ha b b₀ hb
  have hBAvec := localPairing_tendsto_integral_bilinear μ BP hBPmem b b₀ hb A A₀ hA
  have hABvec := localPairing_tendsto_integral_bilinear μ BP hBPmem a a₀ ha B B₀ hB
  have hSourceEqFun (n : ℕ) :
      (fun z => source (a n) (b n) (e n) (eStar n) z) =
        (fun z => Bχ z (e n z) (b n z) - Bχ z (a n z) (eStar n z)) := by
    funext z
    exact hSourceEq n z
  have hSource₀EqFun :
      (fun z => source a₀ b₀ e₀ eStar₀ z) =
        (fun z => Bχ z (e₀ z) (b₀ z) - Bχ z (a₀ z) (eStar₀ z)) := by
    funext z
    exact hSource₀Eq z
  have hTransEqFun (n : ℕ) :
      (fun z => trans (a n) (b n) z) =
        (fun z => BH z (a n z) (b n z)) := by
    funext z
    exact hTransEq n z
  have hTrans₀EqFun :
      (fun z => trans a₀ b₀ z) = (fun z => BH z (a₀ z) (b₀ z)) := by
    funext z
    exact hTrans₀Eq z
  have hFluxEqFun (n : ℕ) :
      (fun z => flux (a n) (b n) (A n) (B n) z) =
        (fun z => BP z (b n z) (A n z) - BP z (a n z) (B n z)) := by
    funext z
    exact hFluxEq n z
  have hFlux₀EqFun :
      (fun z => flux a₀ b₀ A₀ B₀ z) =
        (fun z => BP z (b₀ z) (A₀ z) - BP z (a₀ z) (B₀ z)) := by
    funext z
    exact hFlux₀Eq z
  have hSourceμ (n : ℕ) : Integrable (source (a n) (b n) (e n) (eStar n)) μ := by
    change Integrable (fun z => source (a n) (b n) (e n) (eStar n) z) μ
    rw [hSourceEqFun n]
    exact (hEB.1 n).sub (hAEstar.1 n)
  have hSource₀μ : Integrable (source a₀ b₀ e₀ eStar₀) μ := by
    change Integrable (fun z => source a₀ b₀ e₀ eStar₀ z) μ
    rw [hSource₀EqFun]
    exact hEB.2.1.sub hAEstar.2.1
  have hTransμ (n : ℕ) : Integrable (trans (a n) (b n)) μ := by
    change Integrable (fun z => trans (a n) (b n) z) μ
    rw [hTransEqFun n]
    exact hAB.1 n
  have hTrans₀μ : Integrable (trans a₀ b₀) μ := by
    change Integrable (fun z => trans a₀ b₀ z) μ
    rw [hTrans₀EqFun]
    exact hAB.2.1
  have hFluxμ (n : ℕ) : Integrable (flux (a n) (b n) (A n) (B n)) μ := by
    change Integrable (fun z => flux (a n) (b n) (A n) (B n) z) μ
    rw [hFluxEqFun n]
    exact (hBAvec.1 n).sub (hABvec.1 n)
  have hFlux₀μ : Integrable (flux a₀ b₀ A₀ B₀) μ := by
    change Integrable (fun z => flux a₀ b₀ A₀ B₀ z) μ
    rw [hFlux₀EqFun]
    exact hBAvec.2.1.sub hABvec.2.1
  have hSourceZero (n : ℕ) :
      ∀ z, z ∉ S → source (a n) (b n) (e n) (eStar n) z = 0 := by
    intro z hz
    have hx : z.2 ∉ K := by simpa [S] using hz
    simp [source, hχzero z.2 hx]
  have hSource₀Zero : ∀ z, z ∉ S → source a₀ b₀ e₀ eStar₀ z = 0 := by
    intro z hz
    have hx : z.2 ∉ K := by simpa [S] using hz
    simp [source, hχzero z.2 hx]
  have hTransZero (n : ℕ) :
      ∀ z, z ∉ S → trans (a n) (b n) z = 0 := by
    intro z hz
    have hx : z.2 ∉ K := by simpa [S] using hz
    simp [trans, hHzero z.2 hx]
  have hTrans₀Zero : ∀ z, z ∉ S → trans a₀ b₀ z = 0 := by
    intro z hz
    have hx : z.2 ∉ K := by simpa [S] using hz
    simp [trans, hHzero z.2 hx]
  have hFluxZero (n : ℕ) :
      ∀ z, z ∉ S → flux (a n) (b n) (A n) (B n) z = 0 := by
    intro z hz
    have hx : z.2 ∉ K := by simpa [S] using hz
    simp [flux, hPzero z.2 hx]
  have hFlux₀Zero : ∀ z, z ∉ S → flux a₀ b₀ A₀ B₀ z = 0 := by
    intro z hz
    have hx : z.2 ∉ K := by simpa [S] using hz
    simp [flux, hPzero z.2 hx]
  have hSourceFull (n : ℕ) :
      Integrable (source (a n) (b n) (e n) (eStar n)) μfull :=
    dualityCutoffBulk_integrableOfRestrict μfull S _ (hSourceZero n) (by
      rw [← hμrestrict]
      exact hSourceμ n)
  have hSource₀Full : Integrable (source a₀ b₀ e₀ eStar₀) μfull :=
    dualityCutoffBulk_integrableOfRestrict μfull S _ hSource₀Zero (by
      rw [← hμrestrict]
      exact hSource₀μ)
  have hTransFull (n : ℕ) : Integrable (trans (a n) (b n)) μfull :=
    dualityCutoffBulk_integrableOfRestrict μfull S _ (hTransZero n) (by
      rw [← hμrestrict]
      exact hTransμ n)
  have hTrans₀Full : Integrable (trans a₀ b₀) μfull :=
    dualityCutoffBulk_integrableOfRestrict μfull S _ hTrans₀Zero (by
      rw [← hμrestrict]
      exact hTrans₀μ)
  have hFluxFull (n : ℕ) :
      Integrable (flux (a n) (b n) (A n) (B n)) μfull :=
    dualityCutoffBulk_integrableOfRestrict μfull S _ (hFluxZero n) (by
      rw [← hμrestrict]
      exact hFluxμ n)
  have hFlux₀Full : Integrable (flux a₀ b₀ A₀ B₀) μfull :=
    dualityCutoffBulk_integrableOfRestrict μfull S _ hFlux₀Zero (by
      rw [← hμrestrict]
      exact hFlux₀μ)
  have hSourceFullIntegral (n : ℕ) :
      (∫ z, source (a n) (b n) (e n) (eStar n) z ∂μfull) =
        ∫ z, source (a n) (b n) (e n) (eStar n) z ∂μ := by
    calc
      _ = ∫ z, source (a n) (b n) (e n) (eStar n) z ∂(μfull.restrict S) :=
        dualityCutoffBulk_integralOfRestrict μfull S hSmeas _ (hSourceZero n)
      _ = _ := by rw [hμrestrict]
  have hSource₀FullIntegral :
      (∫ z, source a₀ b₀ e₀ eStar₀ z ∂μfull) =
        ∫ z, source a₀ b₀ e₀ eStar₀ z ∂μ := by
    calc
      _ = ∫ z, source a₀ b₀ e₀ eStar₀ z ∂(μfull.restrict S) :=
        dualityCutoffBulk_integralOfRestrict μfull S hSmeas _ hSource₀Zero
      _ = _ := by rw [hμrestrict]
  have hTransFullIntegral (n : ℕ) :
      (∫ z, trans (a n) (b n) z ∂μfull) =
        ∫ z, trans (a n) (b n) z ∂μ := by
    calc
      _ = ∫ z, trans (a n) (b n) z ∂(μfull.restrict S) :=
        dualityCutoffBulk_integralOfRestrict μfull S hSmeas _ (hTransZero n)
      _ = _ := by rw [hμrestrict]
  have hTrans₀FullIntegral :
      (∫ z, trans a₀ b₀ z ∂μfull) = ∫ z, trans a₀ b₀ z ∂μ := by
    calc
      _ = ∫ z, trans a₀ b₀ z ∂(μfull.restrict S) :=
        dualityCutoffBulk_integralOfRestrict μfull S hSmeas _ hTrans₀Zero
      _ = _ := by rw [hμrestrict]
  have hFluxFullIntegral (n : ℕ) :
      (∫ z, flux (a n) (b n) (A n) (B n) z ∂μfull) =
        ∫ z, flux (a n) (b n) (A n) (B n) z ∂μ := by
    calc
      _ = ∫ z, flux (a n) (b n) (A n) (B n) z ∂(μfull.restrict S) :=
        dualityCutoffBulk_integralOfRestrict μfull S hSmeas _ (hFluxZero n)
      _ = _ := by rw [hμrestrict]
  have hFlux₀FullIntegral :
      (∫ z, flux a₀ b₀ A₀ B₀ z ∂μfull) = ∫ z, flux a₀ b₀ A₀ B₀ z ∂μ := by
    calc
      _ = ∫ z, flux a₀ b₀ A₀ B₀ z ∂(μfull.restrict S) :=
        dualityCutoffBulk_integralOfRestrict μfull S hSmeas _ hFlux₀Zero
      _ = _ := by rw [hμrestrict]
  have hSourceμEq (n : ℕ) :
      (∫ z, source (a n) (b n) (e n) (eStar n) z ∂μ) =
        (∫ z, Bχ z (e n z) (b n z) ∂μ) -
          ∫ z, Bχ z (a n z) (eStar n z) ∂μ := by
    rw [hSourceEqFun n]
    exact integral_sub (hEB.1 n) (hAEstar.1 n)
  have hSource₀μEq :
      (∫ z, source a₀ b₀ e₀ eStar₀ z ∂μ) =
        (∫ z, Bχ z (e₀ z) (b₀ z) ∂μ) -
          ∫ z, Bχ z (a₀ z) (eStar₀ z) ∂μ := by
    rw [hSource₀EqFun]
    exact integral_sub hEB.2.1 hAEstar.2.1
  have hTransμEq (n : ℕ) :
      (∫ z, trans (a n) (b n) z ∂μ) = ∫ z, BH z (a n z) (b n z) ∂μ := by
    rw [hTransEqFun n]
  have hTrans₀μEq :
      (∫ z, trans a₀ b₀ z ∂μ) = ∫ z, BH z (a₀ z) (b₀ z) ∂μ := by
    rw [hTrans₀EqFun]
  have hFluxμEq (n : ℕ) :
      (∫ z, flux (a n) (b n) (A n) (B n) z ∂μ) =
        (∫ z, BP z (b n z) (A n z) ∂μ) -
          ∫ z, BP z (a n z) (B n z) ∂μ := by
    rw [hFluxEqFun n]
    exact integral_sub (hBAvec.1 n) (hABvec.1 n)
  have hFlux₀μEq :
      (∫ z, flux a₀ b₀ A₀ B₀ z ∂μ) =
        (∫ z, BP z (b₀ z) (A₀ z) ∂μ) -
          ∫ z, BP z (a₀ z) (B₀ z) ∂μ := by
    rw [hFlux₀EqFun]
    exact integral_sub hBAvec.2.1 hABvec.2.1
  have hSourceμTendsto :
      Tendsto (fun n => ∫ z, source (a n) (b n) (e n) (eStar n) z ∂μ) atTop
        (𝓝 (∫ z, source a₀ b₀ e₀ eStar₀ z ∂μ)) := by
    rw [show (fun n => ∫ z, source (a n) (b n) (e n) (eStar n) z ∂μ) =
        fun n =>
          (∫ z, Bχ z (e n z) (b n z) ∂μ) -
            ∫ z, Bχ z (a n z) (eStar n z) ∂μ from funext hSourceμEq]
    rw [hSource₀μEq]
    exact hEB.2.2.sub hAEstar.2.2
  have hTransμTendsto :
      Tendsto (fun n => ∫ z, trans (a n) (b n) z ∂μ) atTop
        (𝓝 (∫ z, trans a₀ b₀ z ∂μ)) := by
    rw [show (fun n => ∫ z, trans (a n) (b n) z ∂μ) =
        fun n => ∫ z, BH z (a n z) (b n z) ∂μ from funext hTransμEq]
    rw [hTrans₀μEq]
    exact hAB.2.2
  have hFluxμTendsto :
      Tendsto (fun n => ∫ z, flux (a n) (b n) (A n) (B n) z ∂μ) atTop
        (𝓝 (∫ z, flux a₀ b₀ A₀ B₀ z ∂μ)) := by
    rw [show (fun n => ∫ z, flux (a n) (b n) (A n) (B n) z ∂μ) =
        fun n =>
          (∫ z, BP z (b n z) (A n z) ∂μ) -
            ∫ z, BP z (a n z) (B n z) ∂μ from funext hFluxμEq]
    rw [hFlux₀μEq]
    exact hBAvec.2.2.sub hABvec.2.2
  have hCombined :
      Tendsto
        (fun n =>
          (∫ z, source (a n) (b n) (e n) (eStar n) z ∂μ) -
            (∫ z, trans (a n) (b n) z ∂μ) -
            γ * ε * (∫ z, flux (a n) (b n) (A n) (B n) z ∂μ)) atTop
        (𝓝
          ((∫ z, source a₀ b₀ e₀ eStar₀ z ∂μ) -
            (∫ z, trans a₀ b₀ z ∂μ) -
            γ * ε * (∫ z, flux a₀ b₀ A₀ B₀ z ∂μ))) := by
    exact (hSourceμTendsto.sub hTransμTendsto).sub
      (tendsto_const_nhds.mul hFluxμTendsto)
  have hSourceIter (n : ℕ) :
      (∫ τ, ∫ x, source (a n) (b n) (e n) (eStar n) (τ, x)
          ∂gibbs U ε ∂ν) = ∫ z, source (a n) (b n) (e n) (eStar n) z ∂μ := by
    exact (integral_prod _ (hSourceFull n)).symm.trans (hSourceFullIntegral n)
  have hSource₀Iter :
      (∫ τ, ∫ x, source a₀ b₀ e₀ eStar₀ (τ, x) ∂gibbs U ε ∂ν) =
        ∫ z, source a₀ b₀ e₀ eStar₀ z ∂μ := by
    exact (integral_prod _ hSource₀Full).symm.trans hSource₀FullIntegral
  have hTransIter (n : ℕ) :
      (∫ τ, ∫ x, trans (a n) (b n) (τ, x) ∂gibbs U ε ∂ν) =
        ∫ z, trans (a n) (b n) z ∂μ := by
    exact (integral_prod _ (hTransFull n)).symm.trans (hTransFullIntegral n)
  have hTrans₀Iter :
      (∫ τ, ∫ x, trans a₀ b₀ (τ, x) ∂gibbs U ε ∂ν) =
        ∫ z, trans a₀ b₀ z ∂μ := by
    exact (integral_prod _ hTrans₀Full).symm.trans hTrans₀FullIntegral
  have hFluxIter (n : ℕ) :
      (∫ τ, ∫ x, flux (a n) (b n) (A n) (B n) (τ, x)
          ∂gibbs U ε ∂ν) = ∫ z, flux (a n) (b n) (A n) (B n) z ∂μ := by
    exact (integral_prod _ (hFluxFull n)).symm.trans (hFluxFullIntegral n)
  have hFlux₀Iter :
      (∫ τ, ∫ x, flux a₀ b₀ A₀ B₀ (τ, x) ∂gibbs U ε ∂ν) =
        ∫ z, flux a₀ b₀ A₀ B₀ z ∂μ := by
    exact (integral_prod _ hFlux₀Full).symm.trans hFlux₀FullIntegral
  refine ⟨?_, ?_⟩
  · intro n
    exact ⟨hSourceFull n, hTransFull n, hFluxFull n⟩
  · have hseq :
        (fun n =>
          (∫ τ, ∫ x, source (a n) (b n) (e n) (eStar n) (τ, x)
              ∂gibbs U ε ∂ν) -
            (∫ τ, ∫ x, trans (a n) (b n) (τ, x) ∂gibbs U ε ∂ν) -
            γ * ε * (∫ τ, ∫ x, flux (a n) (b n) (A n) (B n) (τ, x)
              ∂gibbs U ε ∂ν)) =
          fun n =>
            (∫ z, source (a n) (b n) (e n) (eStar n) z ∂μ) -
              (∫ z, trans (a n) (b n) z ∂μ) -
              γ * ε * (∫ z, flux (a n) (b n) (A n) (B n) z ∂μ) := by
      funext n
      rw [hSourceIter n, hTransIter n, hFluxIter n]
    have hvalue :
        ((∫ τ, ∫ x, source a₀ b₀ e₀ eStar₀ (τ, x) ∂gibbs U ε ∂ν) -
          (∫ τ, ∫ x, trans a₀ b₀ (τ, x) ∂gibbs U ε ∂ν) -
          γ * ε * (∫ τ, ∫ x, flux a₀ b₀ A₀ B₀ (τ, x) ∂gibbs U ε ∂ν)) =
          ((∫ z, source a₀ b₀ e₀ eStar₀ z ∂μ) -
            (∫ z, trans a₀ b₀ z ∂μ) -
            γ * ε * (∫ z, flux a₀ b₀ A₀ B₀ z ∂μ)) := by
      rw [hSource₀Iter, hTrans₀Iter, hFlux₀Iter]
    rw [hseq, hvalue]
    exact hCombined

end GKEK.Internal.Cauchy

end
