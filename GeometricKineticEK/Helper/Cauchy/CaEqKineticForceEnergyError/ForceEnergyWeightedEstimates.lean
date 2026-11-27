/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Group.Bounded
import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyCutoffRemainder
import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyNonnegativeWeightPairing

/-!
# Weighted pairing and absorption estimates for the kinetic force error
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace GKEK.Internal.Cauchy

private theorem forceEnergyContinuousAEStronglyMeasurableOnCompact
    {α E : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [NormedAddCommGroup E] [TopologicalSpace.PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure α) (K : Set α) (hK : IsCompact K) (f : α → E) (hf : Continuous f) :
    AEStronglyMeasurable f (μ.restrict K) := by
  rw [aestronglyMeasurable_iff_aemeasurable_separable]
  refine ⟨hf.measurable.aemeasurable.mono_measure Measure.restrict_le_self,
    ⟨closure (f '' K), (hK.image hf).isSeparable.closure, ?_⟩⟩
  have hbadOpen : IsOpen {x | f x ∉ closure (f '' K)} :=
    isClosed_closure.isOpen_compl.preimage hf
  have hbadZero : (μ.restrict K) {x | f x ∉ closure (f '' K)} = 0 := by
    rw [Measure.restrict_apply hbadOpen.measurableSet]
    have hdisjoint : {x | f x ∉ closure (f '' K)} ∩ K = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false]
      constructor
      · rintro ⟨hx, hxK⟩
        exact hx (subset_closure ⟨x, hxK, rfl⟩)
      · simp
    rw [hdisjoint]
    simp
  exact ae_iff.mpr (by simpa only [Set.mem_ofPred_eq, not_not] using hbadZero)

private theorem forceEnergyContinuousNormBoundAE
    {α E : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [NormedAddCommGroup E] (μ : Measure α) (K : Set α) (f : α → E)
    (hf : Continuous f) (C : ℝ) (hC : ∀ x ∈ K, ‖f x‖ ≤ C) :
    ∀ᵐ x ∂(μ.restrict K), ‖f x‖ ≤ C := by
  let V : Set α := {x | C < ‖f x‖}
  have hVopen : IsOpen V := by
    exact isOpen_lt continuous_const (continuous_norm.comp hf)
  have hVdisjoint : V ∩ K = ∅ := by
    ext x
    simp only [V, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false]
    constructor
    · rintro ⟨hx, hxK⟩
      exact (not_lt_of_ge (hC x hxK)) hx
    · simp
  have hVzero : (μ.restrict K) V = 0 := by
    rw [Measure.restrict_apply hVopen.measurableSet, hVdisjoint]
    simp
  apply ae_iff.mpr
  have hbad : {x | ¬ ‖f x‖ ≤ C} = V := by
    ext x
    simp [V, not_le]
  rw [hbad]
  exact hVzero

private theorem forceEnergyWeightedIntegralInnerBound {α E : Type*}
    [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure α} (F G : α → E) (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    |∫ x, inner ℝ (F x) (G x) ∂μ| ≤
      (eLpNorm F 2 μ).toReal * (eLpNorm G 2 μ).toReal := by
  let F₂ : α →₂[μ] E := hF.toLp F
  let G₂ : α →₂[μ] E := hG.toLp G
  have hrep : (∫ x, inner ℝ (F x) (G x) ∂μ) = inner ℝ F₂ G₂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with x hFx hGx
    simp only [F₂, G₂, hFx, hGx]
  rw [hrep, ← Real.norm_eq_abs]
  calc
    ‖inner ℝ F₂ G₂‖ ≤ ‖F₂‖ * ‖G₂‖ := norm_inner_le_norm _ _
    _ = (eLpNorm F 2 μ).toReal * (eLpNorm G 2 μ).toReal := by
      simp [F₂, G₂, Lp.norm_toLp]

private theorem forceEnergyWeightedIntegralInnerIntegrable {α E : Type*}
    [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure α} (F G : α → E) (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    Integrable (fun x => inner ℝ (F x) (G x)) μ := by
  let F₂ : α →₂[μ] E := hF.toLp F
  let G₂ : α →₂[μ] E := hG.toLp G
  have hbase : Integrable (fun x => inner ℝ (F₂ x) (G₂ x)) μ :=
    L2.integrable_inner F₂ G₂
  apply hbase.congr
  filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with x hFx hGx
  simp only [F₂, G₂, hFx, hGx]

/-- A step in the proof of equation (ca:eq:kinetic-force-energy-error); the weighted pairing and
absorption estimates. -/
theorem forceEnergyWeightedEstimates {α E : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure α) [IsFiniteMeasureOnCompacts μ] (K : Set α) (hK : IsCompact K)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (χ : α → ℝ) (hχ : Continuous χ)
    (B P : α → E) (hB : Continuous B) (hP : Continuous P) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : α → ℝ) (a : α → ℝ) (G F : α → E),
      AEStronglyMeasurable ρ (μ.restrict K) →
      (∀ᵐ x ∂(μ.restrict K), 0 ≤ ρ x ∧ ρ x ≤ M) →
      MemLp a ⊤ (μ.restrict K) → MemLp G 2 (μ.restrict K) → MemLp F 2 (μ.restrict K) →
      let Q : α → E := fun x =>
        (χ x * ρ x) • G x + (a x * ρ x) • B x - (ε⁻¹ * χ x * a x * ρ x) • P x
      |∫ x in K, inner ℝ (F x) (Q x) ∂μ| ≤
          C * (eLpNorm F 2 (μ.restrict K)).toReal *
            ((eLpNorm a ⊤ (μ.restrict K)).toReal + (eLpNorm G 2 (μ.restrict K)).toReal) ∧
        (∀ _hχnonneg : ∀ x, 0 ≤ χ x,
          |∫ x in K, inner ℝ (F x) (Q x) ∂μ| ≤
            (γ * ε / 2) * ∫ x in K, χ x * ρ x * ‖G x‖ ^ 2 ∂μ +
              C * ((eLpNorm F 2 (μ.restrict K)).toReal ^ 2 +
                (eLpNorm a ⊤ (μ.restrict K)).toReal *
                  (eLpNorm F 2 (μ.restrict K)).toReal)) := by
  obtain ⟨X₀, hX₀⟩ := hK.exists_bound_of_continuousOn hχ.continuousOn
  obtain ⟨Y₀, hY₀⟩ := hK.exists_bound_of_continuousOn hB.continuousOn
  obtain ⟨Z₀, hZ₀⟩ := hK.exists_bound_of_continuousOn hP.continuousOn
  let X : ℝ := max X₀ 0
  let Y : ℝ := max Y₀ 0
  let Z : ℝ := max Z₀ 0
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hχbound : ∀ x ∈ K, ‖χ x‖ ≤ X := by
    intro x hx
    dsimp [X]
    exact (hX₀ x hx).trans (le_max_left _ _)
  have hBbound : ∀ x ∈ K, ‖B x‖ ≤ Y := by
    intro x hx
    dsimp [Y]
    exact (hY₀ x hx).trans (le_max_left _ _)
  have hPbound : ∀ x ∈ K, ‖P x‖ ≤ Z := by
    intro x hx
    dsimp [Z]
    exact (hZ₀ x hx).trans (le_max_left _ _)
  let A : ℝ := M * X
  let L : ℝ := M * (Y + ε⁻¹ * X * Z) * Real.sqrt ((μ K).toReal)
  let C : ℝ := max (max A L) (A / (2 * (γ * ε)))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hAC : A ≤ C := by dsimp [C]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hLC : L ≤ C := by dsimp [C]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hAabsorb : A / (2 * (γ * ε)) ≤ C := by
    dsimp [C]
    exact le_max_right _ _
  have hmeasure : (μ K).toReal ≥ 0 := ENNReal.toReal_nonneg
  refine ⟨C, hC, ?_⟩
  intro ρ a G F hρ hρbound ha hG hF
  let ν : Measure α := μ.restrict K
  let instCauchyForceEnergyWeightedEstimatesFiniteMeasure : IsFiniteMeasure ν :=
    ⟨by simpa [ν] using hK.measure_lt_top⟩
  let instCauchyForceEnergyWeightedEstimatesMeasurableE : MeasurableSpace E := borel E
  let instCauchyForceEnergyWeightedEstimatesBorelE : BorelSpace E := ⟨rfl⟩
  let m : α → ℝ := fun x => χ x * ρ x
  let T : α → E := fun x => m x • G x
  let R : α → E := fun x => (a x * ρ x) • B x -
    (ε⁻¹ * χ x * a x * ρ x) • P x
  let NF : ℝ := (eLpNorm F 2 ν).toReal
  let NG : ℝ := (eLpNorm G 2 ν).toReal
  let Na : ℝ := (eLpNorm a ⊤ ν).toReal
  have hNF : 0 ≤ NF := by dsimp [NF]; positivity
  have hNG : 0 ≤ NG := by dsimp [NG]; positivity
  have hNa : 0 ≤ Na := by dsimp [Na]; positivity
  have hχsm : AEStronglyMeasurable χ ν :=
    forceEnergyContinuousAEStronglyMeasurableOnCompact μ K hK χ hχ
  have hBsm : AEStronglyMeasurable B ν :=
    forceEnergyContinuousAEStronglyMeasurableOnCompact μ K hK B hB
  have hPsm : AEStronglyMeasurable P ν :=
    forceEnergyContinuousAEStronglyMeasurableOnCompact μ K hK P hP
  have hχboundAE : ∀ᵐ x ∂ν, ‖χ x‖ ≤ X :=
    forceEnergyContinuousNormBoundAE μ K χ hχ X hχbound
  have hBboundAE : ∀ᵐ x ∂ν, ‖B x‖ ≤ Y :=
    forceEnergyContinuousNormBoundAE μ K B hB Y hBbound
  have hPboundAE : ∀ᵐ x ∂ν, ‖P x‖ ≤ Z :=
    forceEnergyContinuousNormBoundAE μ K P hP Z hPbound
  have hbounds : ∀ᵐ x ∂ν,
      ‖χ x‖ ≤ X ∧ ‖ρ x‖ ≤ M ∧ ‖B x‖ ≤ Y ∧ ‖P x‖ ≤ Z := by
    filter_upwards [hχboundAE, hρbound, hBboundAE, hPboundAE] with x hχx hρx hBx hPx
    rcases hρx with ⟨hρnonneg, hρupper⟩
    have hρnorm : ‖ρ x‖ ≤ M := by
      simpa [Real.norm_eq_abs, abs_of_nonneg hρnonneg] using hρupper
    exact ⟨hχx, hρnorm, hBx, hPx⟩
  have hrem := forceEnergyCutoffRemainder ν ε hε χ ρ a B P hχsm hρ hBsm hPsm ha
    M X Y Z hM hX hY hZ hbounds
  have hRmem : MemLp R 2 ν := by simpa [R] using hrem.1
  have hRnorm : (eLpNorm R 2 ν).toReal ≤ L * Na := by
    simpa [R, L, ν, Real.sqrt_eq_rpow] using hrem.2
  have hm : AEStronglyMeasurable m ν := hχsm.mul hρ
  have hmabs : ∀ᵐ x ∂ν, |m x| ≤ A := by
    filter_upwards [hχboundAE, hρbound] with x hχx hρx
    rcases hρx with ⟨hρnonneg, hρupper⟩
    have hχabs : |χ x| ≤ X := by simpa [Real.norm_eq_abs] using hχx
    have hρabs : |ρ x| ≤ M := by
      simpa [Real.norm_eq_abs, abs_of_nonneg hρnonneg] using hρupper
    change |χ x * ρ x| ≤ M * X
    rw [abs_mul]
    calc
      |χ x| * |ρ x| ≤ X * |ρ x| := by gcongr
      _ ≤ X * M := by gcongr
      _ = M * X := by ring
    
  have hTsm : AEStronglyMeasurable T ν := hm.smul hG.aestronglyMeasurable
  have hTbound : ∀ᵐ x ∂ν, ‖T x‖ ≤ A * ‖G x‖ := by
    filter_upwards [hmabs] with x hx
    simp only [T, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hTmem : MemLp T 2 ν := hG.of_le_mul hTsm hTbound
  have hTenorm : eLpNorm T 2 ν ≤ ENNReal.ofReal A * eLpNorm G 2 ν :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul hTsm hTbound 2
  have hTnorm : (eLpNorm T 2 ν).toReal ≤ A * NG := by
    have hfinite : ENNReal.ofReal A * eLpNorm G 2 ν < ∞ :=
      lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG.eLpNorm_ne_top)
    calc
      (eLpNorm T 2 ν).toReal ≤ (ENNReal.ofReal A * eLpNorm G 2 ν).toReal :=
        ENNReal.toReal_mono hfinite.ne hTenorm
      _ = A * NG := by
        simp [NG, ENNReal.toReal_mul, ENNReal.toReal_ofReal hA]
  have hIT : Integrable (fun x => inner ℝ (F x) (T x)) ν :=
    forceEnergyWeightedIntegralInnerIntegrable F T hF hTmem
  have hIR : Integrable (fun x => inner ℝ (F x) (R x)) ν :=
    forceEnergyWeightedIntegralInnerIntegrable F R hF hRmem
  have hsplitInner :
      (∫ x in K, inner ℝ (F x)
        ((χ x * ρ x) • G x + ((a x * ρ x) • B x -
          (ε⁻¹ * χ x * a x * ρ x) • P x)) ∂μ) =
      (∫ x, inner ℝ (F x) (T x) ∂ν) +
        ∫ x, inner ℝ (F x) (R x) ∂ν := by
    change (∫ x, inner ℝ (F x) (T x + R x) ∂ν) = _
    rw [← integral_add hIT hIR]
    apply integral_congr_ae
    filter_upwards with x
    simp only [inner_add_right, T, R, m]
  have hsplit :
      (∫ x in K, inner ℝ (F x)
        ((χ x * ρ x) • G x + (a x * ρ x) • B x -
          (ε⁻¹ * χ x * a x * ρ x) • P x) ∂μ) =
      (∫ x, inner ℝ (F x) (T x) ∂ν) +
        ∫ x, inner ℝ (F x) (R x) ∂ν := by
    calc
      _ = ∫ x in K, inner ℝ (F x)
          ((χ x * ρ x) • G x + ((a x * ρ x) • B x -
            (ε⁻¹ * χ x * a x * ρ x) • P x)) ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        congr 1
        abel
      _ = _ := hsplitInner
  have hpairT :
      |∫ x, inner ℝ (F x) (T x) ∂ν| ≤ NF * (A * NG) := by
    calc
      |∫ x, inner ℝ (F x) (T x) ∂ν| ≤ NF * (eLpNorm T 2 ν).toReal :=
        forceEnergyWeightedIntegralInnerBound F T hF hTmem
      _ ≤ NF * (A * NG) := by gcongr
  have hpairR :
      |∫ x, inner ℝ (F x) (R x) ∂ν| ≤ NF * (L * Na) := by
    calc
      |∫ x, inner ℝ (F x) (R x) ∂ν| ≤ NF * (eLpNorm R 2 ν).toReal :=
        forceEnergyWeightedIntegralInnerBound F R hF hRmem
      _ ≤ NF * (L * Na) := by gcongr
  have hfirst :
      |∫ x in K, inner ℝ (F x)
        ((χ x * ρ x) • G x + (a x * ρ x) • B x -
          (ε⁻¹ * χ x * a x * ρ x) • P x) ∂μ| ≤ C * NF * (Na + NG) := by
    rw [hsplit]
    calc
      |(∫ x, inner ℝ (F x) (T x) ∂ν) +
          ∫ x, inner ℝ (F x) (R x) ∂ν| ≤
          |∫ x, inner ℝ (F x) (T x) ∂ν| +
            |∫ x, inner ℝ (F x) (R x) ∂ν| := abs_add_le _ _
      _ ≤ NF * (A * NG) + NF * (L * Na) := add_le_add hpairT hpairR
      _ ≤ C * NF * (Na + NG) := by
        calc
          NF * (A * NG) + NF * (L * Na) ≤ NF * (C * NG) + NF * (C * Na) := by
            gcongr
          _ = C * NF * (Na + NG) := by ring
  dsimp only
  constructor
  · simpa [NF, NG, Na, ν] using hfirst
  · intro hχnonneg
    have hmnonnegBound : ∀ᵐ x ∂ν, 0 ≤ m x ∧ m x ≤ A := by
      filter_upwards [hχboundAE, hρbound] with x hχx hρx
      rcases hρx with ⟨hρnonneg, hρupper⟩
      have hχnonnegx : 0 ≤ χ x := hχnonneg x
      have hχupper : χ x ≤ X := by
        simpa [Real.norm_eq_abs, abs_of_nonneg hχnonnegx] using hχx
      constructor
      · exact mul_nonneg hχnonnegx hρnonneg
      · dsimp [m, A]
        calc
          χ x * ρ x ≤ X * ρ x := by gcongr
          _ ≤ X * M := by gcongr
          _ = M * X := by ring
    have hlead := forceEnergyNonnegativeWeightPairing ν F G hF hG m hm A
      (γ * ε) hA (mul_pos hγ hε) hmnonnegBound
    have hpairRabsorb :
        |∫ x, inner ℝ (F x) (R x) ∂ν| ≤ L * Na * NF := by
      calc
        |∫ x, inner ℝ (F x) (R x) ∂ν| ≤ NF * (L * Na) := hpairR
        _ = L * Na * NF := by ring
    have hsecond :
        |∫ x in K, inner ℝ (F x)
          ((χ x * ρ x) • G x + (a x * ρ x) • B x -
            (ε⁻¹ * χ x * a x * ρ x) • P x) ∂μ| ≤
        (γ * ε / 2) * ∫ x, m x * ‖G x‖ ^ 2 ∂ν +
          C * (NF ^ 2 + Na * NF) := by
      rw [hsplit]
      calc
        |(∫ x, inner ℝ (F x) (T x) ∂ν) +
            ∫ x, inner ℝ (F x) (R x) ∂ν| ≤
            |∫ x, inner ℝ (F x) (T x) ∂ν| +
              |∫ x, inner ℝ (F x) (R x) ∂ν| := abs_add_le _ _
        _ ≤ ((γ * ε) / 2) * ∫ x, m x * ‖G x‖ ^ 2 ∂ν +
            (A / (2 * (γ * ε))) * NF ^ 2 + L * Na * NF :=
          add_le_add hlead hpairRabsorb
        _ ≤ (γ * ε / 2) * ∫ x, m x * ‖G x‖ ^ 2 ∂ν +
            C * (NF ^ 2 + Na * NF) := by
          have hcoeffF : (A / (2 * (γ * ε))) * NF ^ 2 ≤ C * NF ^ 2 :=
            mul_le_mul_of_nonneg_right hAabsorb (sq_nonneg _)
          have hcoeffR : L * Na * NF ≤ C * (Na * NF) := by
            calc
              L * Na * NF = L * (Na * NF) := by ring
              _ ≤ C * (Na * NF) :=
                mul_le_mul_of_nonneg_right hLC (mul_nonneg hNa hNF)
          have hcoeff :
              (A / (2 * (γ * ε))) * NF ^ 2 + L * Na * NF ≤
                C * (NF ^ 2 + Na * NF) := by
            calc
              _ ≤ C * NF ^ 2 + C * (Na * NF) := add_le_add hcoeffF hcoeffR
              _ = _ := by ring
          calc
            _ = (γ * ε / 2) * ∫ x, m x * ‖G x‖ ^ 2 ∂ν +
                ((A / (2 * (γ * ε))) * NF ^ 2 + L * Na * NF) := by ring
            _ ≤ (γ * ε / 2) * ∫ x, m x * ‖G x‖ ^ 2 ∂ν +
                C * (NF ^ 2 + Na * NF) := by nlinarith [hcoeff]
    simpa [NF, Na, ν, m] using hsecond

end GKEK.Internal.Cauchy
