/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyCutoff.PhaseDifferentialData
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticDivergenceFiniteWeight

/-! # Vanishing force pairing for the reversed-time cutoff -/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Cauchy

private theorem dualityCutoffCompactNormBound {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] {K : Set X} (hK : IsCompact K) (f : X → E)
    (hf : Continuous f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖f x‖ ≤ C := by
  rcases K.eq_empty_or_nonempty with hEmpty | hNonempty
  · rw [hEmpty]
    refine ⟨0, le_rfl, ?_⟩
    intro x hx
    simp at hx
  · obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hNonempty hf.norm.continuousOn
    exact ⟨‖f x₀‖, norm_nonneg _, fun x hx => hmax hx⟩

private theorem dualityCutoffBoundedCoefficientPair
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) (c : X → ℝ) (hc : AEStronglyMeasurable c μ)
    (W : X → E) (hW : AEStronglyMeasurable W μ)
    (Cc Cw : ℝ)
    (hcBound : ∀ᵐ x ∂μ, ‖c x‖ ≤ Cc) (hWBound : ∀ᵐ x ∂μ, ‖W x‖ ≤ Cw)
    (A : X → E) (a : X → ℝ) (hA : MemLp A 2 μ) (ha : MemLp a 2 μ) :
    MemLp (fun x => c x • A x + a x • W x) 2 μ ∧
      eLpNorm (fun x => c x • A x + a x • W x) 2 μ ≤
        ENNReal.ofReal Cc * eLpNorm A 2 μ + ENNReal.ofReal Cw * eLpNorm a 2 μ := by
  have hca : AEStronglyMeasurable (fun x => c x • A x) μ := hc.smul hA.aestronglyMeasurable
  have haw : AEStronglyMeasurable (fun x => a x • W x) μ := ha.aestronglyMeasurable.smul hW
  have hcaBound : ∀ᵐ x ∂μ, ‖c x • A x‖ ≤ Cc * ‖A x‖ := by
    filter_upwards [hcBound] with x hx
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hawBound : ∀ᵐ x ∂μ, ‖a x • W x‖ ≤ Cw * ‖a x‖ := by
    filter_upwards [hWBound] with x hx
    rw [norm_smul]
    calc
      ‖a x‖ * ‖W x‖ ≤ ‖a x‖ * Cw :=
        mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      _ = Cw * ‖a x‖ := by ring
  have hcaLp : MemLp (fun x => c x • A x) 2 μ :=
    hA.of_le_mul hca hcaBound
  have hawLp : MemLp (fun x => a x • W x) 2 μ :=
    ha.of_le_mul haw hawBound
  have hcaNorm := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hca hcaBound (2 : ℝ≥0∞)
  have hawNorm := eLpNorm_le_mul_eLpNorm_of_ae_le_mul haw hawBound (2 : ℝ≥0∞)
  refine ⟨hcaLp.add hawLp, ?_⟩
  calc
    eLpNorm (fun x => c x • A x + a x • W x) 2 μ ≤
        eLpNorm (fun x => c x • A x) 2 μ + eLpNorm (fun x => a x • W x) 2 μ :=
      eLpNorm_add_le (by norm_num)
    _ ≤ ENNReal.ofReal Cc * eLpNorm A 2 μ + ENNReal.ofReal Cw * eLpNorm a 2 μ :=
      add_le_add hcaNorm hawNorm

private theorem dualityCutoffInnerIntegralBound
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {μ : Measure X}
    (F Q : X → E) (hF : MemLp F 2 μ) (hQ : MemLp Q 2 μ) :
    Integrable (fun x => inner ℝ (F x) (Q x)) μ ∧
      ‖∫ x, inner ℝ (F x) (Q x) ∂μ‖ ≤
        (eLpNorm F 2 μ).toReal * (eLpNorm Q 2 μ).toReal := by
  let F₂ : X →₂[μ] E := hF.toLp F
  let Q₂ : X →₂[μ] E := hQ.toLp Q
  have hInt : Integrable (fun x => inner ℝ (F₂ x) (Q₂ x)) μ :=
    MeasureTheory.L2.integrable_inner (𝕜 := ℝ) F₂ Q₂
  have hrep : (∫ x, inner ℝ (F x) (Q x) ∂μ) = inner ℝ F₂ Q₂ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp, hQ.coeFn_toLp] with x hFx hQx
    simp only [F₂, Q₂, hFx, hQx]
  refine ⟨?_, ?_⟩
  · apply hInt.congr
    filter_upwards [hF.coeFn_toLp, hQ.coeFn_toLp] with x hFx hQx
    simp only [F₂, Q₂, hFx, hQx]
  · rw [hrep]
    calc
      ‖inner ℝ F₂ Q₂‖ ≤ ‖F₂‖ * ‖Q₂‖ := norm_inner_le_norm _ _
      _ = (eLpNorm F 2 μ).toReal * (eLpNorm Q 2 μ).toReal := by
        simp [F₂, Q₂, Lp.norm_toLp]

private theorem dualityCutoffGibbsDensityContinuous {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U) :
    Continuous (GKEK.gibbsDensity U ε) := by
  have hU : Continuous U := hLip.continuous
  have hUq : Continuous (fun x : Phase d => U x.q) :=
    hU.comp (WithLp.continuous_fst 2 (Pos d) (Pos d))
  have hp : Continuous (fun x : Phase d => ‖x.p‖) :=
    continuous_norm.comp (WithLp.continuous_snd 2 (Pos d) (Pos d))
  have hkin : Continuous (fun x : Phase d => ‖x.p‖ ^ 2 / 2) :=
    ((continuous_pow 2).comp hp).div_const 2
  have hham : Continuous (fun x : Phase d => U x.q + ‖x.p‖ ^ 2 / 2) :=
    hUq.add hkin
  change Continuous (fun x : Phase d => Real.exp (-(U x.q + ‖x.p‖ ^ 2 / 2) / ε))
  exact Real.continuous_exp.comp (hham.neg.div_const ε)

/-- The reversed time cutoff step in the proof of Lemma (ca:lem:duality); the compactly supported
force pairing tends to zero by two applications of Hölder. -/
theorem dualityCutoffForceLimit {d : ℕ} (U : Pos d → ℝ) (ε : ℝ) (_hε : 0 < ε)
    (hLip : LocallyLipschitz U) (χ : Phase d → ℝ) (hχ : IsPhaseTest χ)
    (ν : Measure ℝ) [SFinite ν] (F A : ℕ → ℝ × Phase d → Pos d)
    (a : ℕ → ℝ × Phase d → ℝ) :
    let K := tsupport χ
    let μ := ν.prod (volume.restrict K)
    let ρ := gibbsDensity U ε
    let W := fun x => ρ x • gradP (fun z => χ z.2) (0,x) -
      (ε⁻¹ * χ x * ρ x) • x.p
    let Q := fun n (z : ℝ × Phase d) =>
      (χ z.2 * ρ z.2) • A n z + a n z • W z.2
    (∀ n, MemLp (F n) 2 μ) → Tendsto (fun n => eLpNorm (F n) 2 μ) atTop (𝓝 0) →
    ((∀ n, MemLp (A n) 2 μ) ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ᶠ n in atTop, eLpNorm (A n) 2 μ ≤ C) →
    ((∀ n, MemLp (a n) 2 μ) ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ᶠ n in atTop, eLpNorm (a n) 2 μ ≤ C) →
    (∀ n, Integrable (fun z => inner ℝ (F n z) (Q n z)) μ) ∧
      Tendsto (fun n => ∫ τ, ∫ x in K, inner ℝ (F n (τ,x)) (Q n (τ,x)) ∂volume ∂ν)
        atTop (𝓝 0) := by
  dsimp only
  intro hF hFzero hAdata hadaData
  rcases hAdata with ⟨hA, CA, hCAtop, hAeventually⟩
  rcases hadaData with ⟨ha, Ca, hCatop, haeventually⟩
  let ρ : Phase d → ℝ := gibbsDensity U ε
  let K : Set (Phase d) := tsupport χ
  let μ : Measure (ℝ × Phase d) := ν.prod (volume.restrict K)
  let c : Phase d → ℝ := fun x => χ x * ρ x
  let P : Phase d → Pos d := fun x => gradP (fun z => χ z.2) (0,x)
  let W : Phase d → Pos d := fun x =>
    ρ x • P x - (ε⁻¹ * χ x * ρ x) • x.p
  let Q : ℕ → ℝ × Phase d → Pos d := fun n z =>
    c z.2 • A n z + a n z • W z.2
  have hK : IsCompact K := hχ.2
  have hρ : Continuous ρ := dualityCutoffGibbsDensityContinuous U ε hLip
  have hχcont : Continuous χ := hχ.1.continuous
  have hc : Continuous c := by
    dsimp [c]
    exact hχcont.mul hρ
  have hphaseData := kineticCauchyPhaseDifferentialData χ hχ
  have hP : Continuous P := by
    simpa [P] using hphaseData.2.1.1
  have hp : Continuous (fun x : Phase d => x.p) := by
    exact WithLp.continuous_snd 2 (Pos d) (Pos d)
  have hcoefW : Continuous (fun x : Phase d => ε⁻¹ * χ x * ρ x) := by
    have hεconst : Continuous (fun _ : Phase d => ε⁻¹) := continuous_const
    exact (hεconst.mul hχcont).mul hρ
  have hW : Continuous W := by
    dsimp [W]
    exact (hρ.smul hP).sub (hcoefW.smul hp)
  obtain ⟨Cc, _hCc, hcOnK⟩ := dualityCutoffCompactNormBound hK c hc
  obtain ⟨Cw, _hCw, hWOnK⟩ := dualityCutoffCompactNormBound hK W hW
  have hphaseK : ∀ᵐ x ∂(volume.restrict K), x ∈ K :=
    ae_restrict_mem hK.measurableSet
  have hμK : ∀ᵐ z ∂μ, z.2 ∈ K := by
    change ∀ᵐ z ∂(ν.prod (volume.restrict K)), z.2 ∈ K
    have hmemMeas : MeasurableSet {z : ℝ × Phase d | z.2 ∈ K} :=
      hK.measurableSet.preimage measurable_snd
    rw [Measure.ae_prod_iff_ae_ae hmemMeas]
    filter_upwards [] with τ
    exact hphaseK
  have hcBound : ∀ᵐ z ∂μ, ‖c z.2‖ ≤ Cc := by
    filter_upwards [hμK] with z hz
    exact hcOnK z.2 hz
  have hWBound : ∀ᵐ z ∂μ, ‖W z.2‖ ≤ Cw := by
    filter_upwards [hμK] with z hz
    exact hWOnK z.2 hz
  have hcProd : AEStronglyMeasurable (fun z : ℝ × Phase d => c z.2) μ :=
    hc.comp_aestronglyMeasurable (measurable_snd.aestronglyMeasurable)
  have hWProd : AEStronglyMeasurable (fun z : ℝ × Phase d => W z.2) μ :=
    hW.comp_aestronglyMeasurable (measurable_snd.aestronglyMeasurable)
  have hQdata (n : ℕ) : MemLp (Q n) 2 μ ∧
      eLpNorm (Q n) 2 μ ≤
        ENNReal.ofReal Cc * eLpNorm (A n) 2 μ + ENNReal.ofReal Cw * eLpNorm (a n) 2 μ := by
    simpa [Q] using dualityCutoffBoundedCoefficientPair μ
      (fun z : ℝ × Phase d => c z.2) hcProd
      (fun z : ℝ × Phase d => W z.2) hWProd Cc Cw hcBound hWBound
      (A n) (a n) (hA n) (ha n)
  let Cbound : ℝ≥0∞ := ENNReal.ofReal Cc * CA + ENNReal.ofReal Cw * Ca
  have hCbound : Cbound < ⊤ := by
    dsimp [Cbound]
    rw [ENNReal.add_lt_top]
    exact ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCAtop,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCatop⟩
  have hQbound : ∀ᶠ n in atTop, (eLpNorm (Q n) 2 μ).toReal ≤ Cbound.toReal := by
    filter_upwards [hAeventually, haeventually] with n hnA hna
    have hbound : eLpNorm (Q n) 2 μ ≤ Cbound := by
      calc
        eLpNorm (Q n) 2 μ ≤
            ENNReal.ofReal Cc * eLpNorm (A n) 2 μ +
              ENNReal.ofReal Cw * eLpNorm (a n) 2 μ := (hQdata n).2
        _ ≤ Cbound := by
          dsimp [Cbound]
          exact add_le_add
            (mul_le_mul_of_nonneg_left hnA (by positivity))
            (mul_le_mul_of_nonneg_left hna (by positivity))
    exact ENNReal.toReal_mono (ne_of_lt hCbound) hbound
  have hFreal : Tendsto (fun n => (eLpNorm (F n) 2 μ).toReal) atTop (𝓝 0) := by
    change Tendsto (fun n => ENNReal.toReal
      (eLpNorm (F n) 2 (ν.prod (volume.restrict (tsupport χ))))) atTop (𝓝 0)
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hFzero
  have hupper : Tendsto
      (fun n => (eLpNorm (F n) 2 μ).toReal * Cbound.toReal) atTop (𝓝 0) := by
    simpa using hFreal.mul_const Cbound.toReal
  have hInt : ∀ n, Integrable (fun z => inner ℝ (F n z) (Q n z)) μ := by
    intro n
    exact (dualityCutoffInnerIntegralBound (F n) (Q n) (hF n) (hQdata n).1).1
  let J : ℕ → ℝ := fun n => ∫ z, inner ℝ (F n z) (Q n z) ∂μ
  have hIne : ∀ᶠ n in atTop,
      -((eLpNorm (F n) 2 μ).toReal * Cbound.toReal) ≤ J n ∧
        J n ≤ (eLpNorm (F n) 2 μ).toReal * Cbound.toReal := by
    filter_upwards [hQbound] with n hnQ
    have hpair := dualityCutoffInnerIntegralBound (F n) (Q n) (hF n) (hQdata n).1
    have hqReal := hnQ
    have hAbs : |J n| ≤ (eLpNorm (F n) 2 μ).toReal * Cbound.toReal := by
      change ‖J n‖ ≤ _
      dsimp [J]
      exact hpair.2.trans
        (mul_le_mul_of_nonneg_left hqReal ENNReal.toReal_nonneg)
    exact abs_le.mp hAbs
  have hnegUpper : Tendsto
      (fun n => -((eLpNorm (F n) 2 μ).toReal * Cbound.toReal)) atTop (𝓝 0) :=
    by simpa using hupper.neg
  have hJ : Tendsto J atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      hnegUpper hupper (hIne.mono fun n hn => hn.1) (hIne.mono fun n hn => hn.2)
  have hIterated : Tendsto
      (fun n => ∫ τ, ∫ x in K, inner ℝ (F n (τ,x)) (Q n (τ,x)) ∂volume ∂ν)
      atTop (𝓝 0) := by
    apply Tendsto.congr' (Filter.Eventually.of_forall fun n => ?_) hJ
    simpa [J, μ] using
      (MeasureTheory.integral_prod
        (fun z : ℝ × Phase d => inner ℝ (F n z) (Q n z)) (hInt n))
  exact ⟨hInt, hIterated⟩

end GKEK.Internal.Cauchy

end
