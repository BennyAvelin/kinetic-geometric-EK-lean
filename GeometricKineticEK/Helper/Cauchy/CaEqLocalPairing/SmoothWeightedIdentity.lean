/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqPdeK1CoreEnergyWeightedIbp
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyGradientOnCompact
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyCutoff.PhaseDifferentialData

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# Localized smooth weighted pairing identity
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Laplacian

namespace GKEK.Internal.Cauchy

private theorem localPairing_phaseTestMul {d : ℕ} {a b : Phase d → ℝ}
    (ha : IsPhaseTest a) (hb : IsPhaseTest b) :
    IsPhaseTest (fun x => a x * b x) := by
  exact ⟨ha.1.mul hb.1, ha.2.mul_right⟩

private theorem localPairing_existsNormBoundOnCompact {α β : Type*}
    [TopologicalSpace α] [T2Space α] [NormedAddCommGroup β] [NormedSpace ℝ β]
    {K : Set α} (hK : IsCompact K) (f : α → β) (hf : Continuous f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨R, hR⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : β)).mp (hK.image hf).isBounded
  refine ⟨max R 0, le_max_right _ _, ?_⟩
  intro x hx
  have hxf : f x ∈ Metric.closedBall (0 : β) R := hR ⟨x, hx, rfl⟩
  have hdist : dist (f x) 0 ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hxf
  simpa [dist_zero_right] using le_trans hdist (le_max_left R 0)

private theorem localPairing_integrableOfSupportSubsetCompactBound
    {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [T2Space α]
    [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    {K : Set α} (hK : IsCompact K) {f : α → ℝ}
    (hf : Measurable f) (hsupp : Function.support f ⊆ K)
    (C : ℝ) (hC : ∀ x ∈ K, ‖f x‖ ≤ C) : Integrable f μ := by
  apply (integrableOn_iff_integrable_of_support_subset hsupp).mp
  refine IntegrableOn.of_bound hK.measure_lt_top hf.aestronglyMeasurable C ?_
  exact (ae_restrict_iff' hK.measurableSet).2
    (Filter.Eventually.of_forall fun x hx => hC x hx)

private theorem localPairing_phasePSliceContDiff {d : ℕ}
    (x : Phase d) : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk x.q p) := by
  change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (x.q, p))
  exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)

private theorem localPairing_phasePSliceContinuous {d : ℕ}
    (x : Phase d) : Continuous (fun p : Pos d => Phase.mk x.q p) :=
  (localPairing_phasePSliceContDiff x).continuous

private theorem localPairing_phaseQSliceContDiff {d : ℕ}
    (x : Phase d) : ContDiff ℝ ∞ (fun q : Pos d => Phase.mk q x.p) := by
  change ContDiff ℝ ∞ (fun q => WithLp.toLp 2 (q, x.p))
  exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)

private theorem localPairing_phaseQSliceContinuous {d : ℕ}
    (x : Phase d) : Continuous (fun q : Pos d => Phase.mk q x.p) :=
  (localPairing_phaseQSliceContDiff x).continuous

private theorem localPairing_phaseMk_qp {d : ℕ} (x : Phase d) :
    Phase.mk x.q x.p = x := by
  change WithLp.toLp 2 (WithLp.ofLp x) = x
  exact WithLp.toLp_ofLp 2 x

private theorem localPairing_gradPEq_of_eventuallyEq {d : ℕ}
    (a b : Phase d → ℝ) (x : Phase d)
    (hab : a =ᶠ[𝓝 x] b) :
    gradP (fun z => a z.2) (0, x) = gradP (fun z => b z.2) (0, x) := by
  have hslice := hab.comp_tendsto
    (localPairing_phasePSliceContinuous x).continuousAt.tendsto
  change gradient (fun p : Pos d => a (Phase.mk x.q p)) x.p =
    gradient (fun p : Pos d => b (Phase.mk x.q p)) x.p
  exact hslice.gradient_eq

private theorem localPairing_gradQEq_of_eventuallyEq {d : ℕ}
    (a b : Phase d → ℝ) (x : Phase d)
    (hab : a =ᶠ[𝓝 x] b) :
    gradQ (fun z => a z.2) (0, x) = gradQ (fun z => b z.2) (0, x) := by
  have hslice := hab.comp_tendsto
    (localPairing_phaseQSliceContinuous x).continuousAt.tendsto
  change gradient (fun q : Pos d => a (Phase.mk q x.p)) x.q =
    gradient (fun q : Pos d => b (Phase.mk q x.p)) x.q
  exact hslice.gradient_eq

private theorem localPairing_lapPEq_of_eventuallyEq {d : ℕ}
    (a b : Phase d → ℝ) (x : Phase d)
    (hab : a =ᶠ[𝓝 x] b) :
    lapP (fun z => a z.2) (0, x) = lapP (fun z => b z.2) (0, x) := by
  have hslice := hab.comp_tendsto
    (localPairing_phasePSliceContinuous x).continuousAt.tendsto
  have hlap := InnerProductSpace.laplacian_congr_nhds hslice
  change Δ (fun p : Pos d => a (Phase.mk x.q p)) x.p =
    Δ (fun p : Pos d => b (Phase.mk x.q p)) x.p
  exact hlap.eq_of_nhds

private theorem localPairing_gibbsDensityContinuous {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U) :
    Continuous (gibbsDensity U ε) := by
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
  exact Real.continuous_exp.comp ((continuous_neg.div_const ε).comp hham)

private theorem localPairing_integrableOfSupportBound {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U)
    {f : Phase d → ℝ} {K : Set (Phase d)} (hK : IsCompact K)
    (hf : Measurable f) (hsupp : Function.support f ⊆ K)
    (C : ℝ) (hC : ∀ x ∈ K, ‖f x‖ ≤ C) :
    Integrable f (gibbs U ε) := by
  have hρ : Continuous (gibbsDensity U ε) :=
    localPairing_gibbsDensityContinuous U ε hLip
  have hρf : Measurable (fun x => gibbsDensity U ε x * f x) :=
    hρ.measurable.mul hf
  have hsuppρf : Function.support
      (fun x => gibbsDensity U ε x * f x) ⊆ K := by
    intro x hx
    by_contra hxK
    have hf0 : f x = 0 := by
      by_contra hne
      exact hxK (hsupp (Function.mem_support.mpr hne))
    exact (Function.mem_support.mp hx) (by simp [hf0])
  obtain ⟨Bρ, hBρ, hρB⟩ := localPairing_existsNormBoundOnCompact hK
    (gibbsDensity U ε) hρ
  have hρfBound : ∀ x ∈ K,
      ‖gibbsDensity U ε x * f x‖ ≤ Bρ * C := by
    intro x hx
    rw [norm_mul]
    exact mul_le_mul (hρB x hx) (hC x hx) (norm_nonneg _) hBρ
  have hρfInt : Integrable (fun x => gibbsDensity U ε x * f x) volume :=
    localPairing_integrableOfSupportSubsetCompactBound hK hρf hsuppρf
      (Bρ * C) hρfBound
  have hρmeas : Measurable (fun x : Phase d =>
      ENNReal.ofReal (gibbsDensity U ε x)) := hρ.measurable.ennreal_ofReal
  have hρtop : ∀ᵐ x ∂(volume : Measure (Phase d)),
      ENNReal.ofReal (gibbsDensity U ε x) < (⊤ : ℝ≥0∞) := by
    filter_upwards with x
    exact ENNReal.ofReal_lt_top
  change Integrable f
    (volume.withDensity fun x => ENNReal.ofReal (gibbsDensity U ε x))
  rw [integrable_withDensity_iff hρmeas hρtop]
  have heq : (fun x : Phase d => f x *
      (ENNReal.ofReal (gibbsDensity U ε x)).toReal) =
      fun x => gibbsDensity U ε x * f x := by
    funext x
    change f x * (ENNReal.ofReal (Real.exp (-ham U x / ε))).toReal = _
    rw [ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))]
    simp [gibbsDensity]
    ring
  rw [heq]
  exact hρfInt

private theorem localPairing_integrableContinuousCompact {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U)
    {f : Phase d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    Integrable f (gibbs U ε) := by
  let K := tsupport f
  have hK : IsCompact K := hfc.isCompact
  have hsupp : Function.support f ⊆ K := subset_tsupport f
  obtain ⟨B, hB, hbound⟩ := localPairing_existsNormBoundOnCompact hK f hf
  exact localPairing_integrableOfSupportBound U ε hLip hK hf.measurable hsupp B hbound

private theorem localPairing_hamiltonianTransportData {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U)
    {K : Set (Phase d)} (hK : IsCompact K)
    (f : Phase d → ℝ) (hf : IsPhaseTest f) :
    Measurable (fun x => hamiltonianTransport U (fun z => f z.2) (0, x)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K,
        ‖hamiltonianTransport U (fun z => f z.2) (0, x)‖ ≤ C := by
  let Q : Phase d → Pos d := fun x => gradQ (fun z => f z.2) (0, x)
  let P : Phase d → Pos d := fun x => gradP (fun z => f z.2) (0, x)
  obtain ⟨⟨hQ, _⟩, ⟨hP, _⟩, ⟨_, _⟩⟩ :=
    kineticCauchyPhaseDifferentialData f hf
  have hp : Continuous (fun x : Phase d => x.p) :=
    WithLp.continuous_snd 2 (Pos d) (Pos d)
  have hq : Continuous (fun x : Phase d => x.q) :=
    WithLp.continuous_fst 2 (Pos d) (Pos d)
  have hgrad := forceEnergyGradientOnCompact U Set.univ isOpen_univ
    (hLip.locallyLipschitzOn (s := Set.univ)) (Phase.q '' K)
    (hK.image hq) (by intro x hx; trivial)
  obtain ⟨Bq, hBq, hQbound⟩ := localPairing_existsNormBoundOnCompact hK Q hQ
  obtain ⟨Bp, hBp, hPbound⟩ := localPairing_existsNormBoundOnCompact hK P hP
  obtain ⟨Bm, hBm, hpbound⟩ := localPairing_existsNormBoundOnCompact hK
    (fun x : Phase d => x.p) hp
  obtain ⟨BU, hBU, hUbound⟩ := hgrad.2
  have hUbound' : ∀ x ∈ K, ‖gradient U x.q‖ ≤ BU := by
    intro x hx
    exact hUbound x.q ⟨x, hx, rfl⟩
  have hQmeas : Measurable Q := hQ.measurable
  have hPmeas : Measurable P := hP.measurable
  have hUmeas : Measurable (fun x : Phase d => gradient U x.q) :=
    hgrad.1.comp hq.measurable
  constructor
  · change Measurable (fun x => inner ℝ x.p (Q x) -
      inner ℝ (gradient U x.q) (P x))
    exact (hp.measurable.inner hQmeas).sub (hUmeas.inner hPmeas)
  · refine ⟨Bm * Bq + BU * Bp, ?_, ?_⟩
    · positivity
    · intro x hx
      change ‖inner ℝ x.p (Q x) -
        inner ℝ (gradient U x.q) (P x)‖ ≤ _
      calc
        _ ≤ ‖inner ℝ x.p (Q x)‖ +
            ‖inner ℝ (gradient U x.q) (P x)‖ := norm_sub_le _ _
        _ ≤ ‖x.p‖ * ‖Q x‖ +
            ‖gradient U x.q‖ * ‖P x‖ :=
          add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
        _ ≤ Bm * Bq + BU * Bp := by
          apply add_le_add
          · exact mul_le_mul (hpbound x hx) (hQbound x hx)
              (norm_nonneg _) hBm
          · exact mul_le_mul (hUbound' x hx) (hPbound x hx)
              (norm_nonneg _) hBU

private def localPairing_ouPart {d : ℕ} (γ ε : ℝ) (f : Phase d → ℝ)
    (x : Phase d) : ℝ :=
  γ * ε * lapP (fun z => f z.2) (0, x) -
    γ * inner ℝ x.p (gradP (fun z => f z.2) (0, x))

private theorem localPairing_ouPartContinuous {d : ℕ}
    (γ ε : ℝ) (f : Phase d → ℝ) (hf : IsPhaseTest f) :
    Continuous (localPairing_ouPart γ ε f) := by
  let P : Phase d → Pos d := fun x => gradP (fun z => f z.2) (0, x)
  let D : Phase d → ℝ := fun x => lapP (fun z => f z.2) (0, x)
  obtain ⟨_, ⟨hP, _⟩, ⟨hD, _⟩⟩ := kineticCauchyPhaseDifferentialData f hf
  have hp : Continuous (fun x : Phase d => x.p) :=
    WithLp.continuous_snd 2 (Pos d) (Pos d)
  have hγε : Continuous (fun _ : Phase d => γ * ε) := continuous_const
  have hγ : Continuous (fun _ : Phase d => γ) := continuous_const
  change Continuous (fun x => γ * ε * D x - γ * inner ℝ x.p (P x))
  exact (hγε.mul hD).sub (hγ.mul (hp.inner hP))

private theorem localPairing_ouPartBound {d : ℕ}
    (γ ε : ℝ) {K : Set (Phase d)} (hK : IsCompact K)
    (f : Phase d → ℝ) (hf : IsPhaseTest f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖localPairing_ouPart γ ε f x‖ ≤ C := by
  let P : Phase d → Pos d := fun x => gradP (fun z => f z.2) (0, x)
  let D : Phase d → ℝ := fun x => lapP (fun z => f z.2) (0, x)
  obtain ⟨_, ⟨hP, _⟩, ⟨hD, _⟩⟩ := kineticCauchyPhaseDifferentialData f hf
  have hp : Continuous (fun x : Phase d => x.p) :=
    WithLp.continuous_snd 2 (Pos d) (Pos d)
  obtain ⟨BP, hBP, hPbound⟩ := localPairing_existsNormBoundOnCompact hK P hP
  obtain ⟨BD, hBD, hDbound⟩ := localPairing_existsNormBoundOnCompact hK D hD
  obtain ⟨Bm, hBm, hpbound⟩ := localPairing_existsNormBoundOnCompact hK
    (fun x : Phase d => x.p) hp
  let C := |γ * ε| * BD + |γ| * (Bm * BP)
  refine ⟨C, by positivity, ?_⟩
  intro x hx
  have hfirst : ‖γ * ε * D x‖ ≤ |γ * ε| * BD := by
    calc
      ‖γ * ε * D x‖ = |γ * ε| * ‖D x‖ := by
        rw [norm_mul, Real.norm_eq_abs]
      _ ≤ |γ * ε| * BD :=
        mul_le_mul_of_nonneg_left (hDbound x hx) (abs_nonneg (γ * ε))
  have hsecond : ‖γ * inner ℝ x.p (P x)‖ ≤ |γ| * (Bm * BP) := by
    rw [norm_mul, Real.norm_eq_abs]
    calc
      |γ| * ‖inner ℝ x.p (P x)‖ ≤ |γ| * (‖x.p‖ * ‖P x‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (abs_nonneg γ)
      _ ≤ |γ| * (Bm * BP) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg γ)
        exact mul_le_mul (hpbound x hx) (hPbound x hx)
          (norm_nonneg _) hBm
  change ‖γ * ε * D x - γ * inner ℝ x.p (P x)‖ ≤ C
  calc
    _ ≤ ‖γ * ε * D x‖ + ‖γ * inner ℝ x.p (P x)‖ := norm_sub_le _ _
    _ ≤ C := by exact add_le_add hfirst hsecond

private theorem localPairing_operatorData {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hLip : LocallyLipschitz U)
    {K : Set (Phase d)} (hK : IsCompact K)
    (f : Phase d → ℝ) (hf : IsPhaseTest f) :
    (Measurable (fun x => generator U γ ε (fun z => f z.2) (0, x)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K,
        ‖generator U γ ε (fun z => f z.2) (0, x)‖ ≤ C) ∧
    (Measurable (fun x => adjOp U γ ε (fun z => f z.2) (0, x)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K,
        ‖adjOp U γ ε (fun z => f z.2) (0, x)‖ ≤ C) := by
  have hT := localPairing_hamiltonianTransportData U hLip hK f hf
  have hScont := localPairing_ouPartContinuous γ ε f hf
  have hSbound := localPairing_ouPartBound γ ε hK f hf
  have hGenEq :
      (fun x => generator U γ ε (fun z => f z.2) (0, x)) =
        fun x => hamiltonianTransport U (fun z => f z.2) (0, x) +
          localPairing_ouPart γ ε f x := by
    funext x
    simp [generator, hamiltonianTransport, localPairing_ouPart,
      inner_add_left, inner_smul_left]
    ring
  have hAdjEq :
      (fun x => adjOp U γ ε (fun z => f z.2) (0, x)) =
        fun x => -hamiltonianTransport U (fun z => f z.2) (0, x) +
          localPairing_ouPart γ ε f x := by
    funext x
    simp [adjOp, hamiltonianTransport, localPairing_ouPart,
      inner_sub_left, inner_smul_left]
    ring
  obtain ⟨CT, hCT, hTbound⟩ := hT.2
  obtain ⟨CS, hCS, hSbound⟩ := hSbound
  let C := CT + CS
  have hC : 0 ≤ C := add_nonneg hCT hCS
  have hGenMeas :
      Measurable (fun x => generator U γ ε (fun z => f z.2) (0, x)) := by
    rw [hGenEq]
    exact hT.1.add hScont.measurable
  have hAdjMeas :
      Measurable (fun x => adjOp U γ ε (fun z => f z.2) (0, x)) := by
    rw [hAdjEq]
    exact hT.1.neg.add hScont.measurable
  have hBound : ∀ x ∈ K,
      ‖generator U γ ε (fun z => f z.2) (0, x)‖ ≤ C ∧
        ‖adjOp U γ ε (fun z => f z.2) (0, x)‖ ≤ C := by
    intro x hx
    have hgenx := congrFun hGenEq x
    have hadjx := congrFun hAdjEq x
    rw [hgenx, hadjx]
    constructor
    · calc
        _ ≤ ‖hamiltonianTransport U (fun z => f z.2) (0, x)‖ +
            ‖localPairing_ouPart γ ε f x‖ := norm_add_le _ _
        _ ≤ C := add_le_add (hTbound x hx) (hSbound x hx)
    · calc
        _ ≤ ‖-hamiltonianTransport U (fun z => f z.2) (0, x)‖ +
            ‖localPairing_ouPart γ ε f x‖ := norm_add_le _ _
        _ = ‖hamiltonianTransport U (fun z => f z.2) (0, x)‖ +
            ‖localPairing_ouPart γ ε f x‖ := by simp
        _ ≤ C := add_le_add (hTbound x hx) (hSbound x hx)
  constructor
  · exact ⟨hGenMeas, C, hC, fun x hx => (hBound x hx).1⟩
  · exact ⟨hAdjMeas, C, hC, fun x hx => (hBound x hx).2⟩

private theorem localPairing_integrableTestOperatorPairings {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hLip : LocallyLipschitz U)
    (f g : Phase d → ℝ) (hf : IsPhaseTest f) (hg : IsPhaseTest g) :
    Integrable (fun x => f x * generator U γ ε (fun z => g z.2) (0, x))
        (gibbs U ε) ∧
      Integrable (fun x => f x * adjOp U γ ε (fun z => g z.2) (0, x))
        (gibbs U ε) := by
  let K := tsupport f
  have hK : IsCompact K := hf.2.isCompact
  obtain ⟨Bf, hBf, hfBound⟩ :=
    localPairing_existsNormBoundOnCompact hK f hf.1.continuous
  have hdata := localPairing_operatorData U γ ε hLip hK g hg
  obtain ⟨hgenMeas, Cg, hCg, hgenBound⟩ := hdata.1
  obtain ⟨hadjMeas, Ca, hCa, hadjBound⟩ := hdata.2
  have hsuppGen : Function.support
      (fun x => f x * generator U γ ε (fun z => g z.2) (0, x)) ⊆ K := by
    intro x hx
    by_contra hxK
    have hf0 : f x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hxSupport
      exact hxK (by simpa [K] using hxSupport)
    exact (Function.mem_support.mp hx) (by simp [hf0])
  have hsuppAdj : Function.support
      (fun x => f x * adjOp U γ ε (fun z => g z.2) (0, x)) ⊆ K := by
    intro x hx
    by_contra hxK
    have hf0 : f x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hxSupport
      exact hxK (by simpa [K] using hxSupport)
    exact (Function.mem_support.mp hx) (by simp [hf0])
  have hgenMeas' : Measurable
      (fun x => f x * generator U γ ε (fun z => g z.2) (0, x)) :=
    hf.1.continuous.measurable.mul hgenMeas
  have hadjMeas' : Measurable
      (fun x => f x * adjOp U γ ε (fun z => g z.2) (0, x)) :=
    hf.1.continuous.measurable.mul hadjMeas
  have hgenBound' : ∀ x ∈ K,
      ‖f x * generator U γ ε (fun z => g z.2) (0, x)‖ ≤ Bf * Cg := by
    intro x hx
    rw [norm_mul]
    exact mul_le_mul (hfBound x hx) (hgenBound x hx) (norm_nonneg _) hBf
  have hadjBound' : ∀ x ∈ K,
      ‖f x * adjOp U γ ε (fun z => g z.2) (0, x)‖ ≤ Bf * Ca := by
    intro x hx
    rw [norm_mul]
    exact mul_le_mul (hfBound x hx) (hadjBound x hx) (norm_nonneg _) hBf
  exact ⟨
    localPairing_integrableOfSupportBound U ε hLip hK hgenMeas' hsuppGen
      (Bf * Cg) hgenBound',
    localPairing_integrableOfSupportBound U ε hLip hK hadjMeas' hsuppAdj
      (Bf * Ca) hadjBound'⟩

private theorem localPairing_integrableTestTransportPairing {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U)
    (f g : Phase d → ℝ) (hf : IsPhaseTest f) (hg : IsPhaseTest g) :
    Integrable
      (fun x => f x * hamiltonianTransport U (fun z => g z.2) (0, x))
      (gibbs U ε) := by
  let K := tsupport f
  have hK : IsCompact K := hf.2.isCompact
  obtain ⟨Bf, hBf, hfBound⟩ :=
    localPairing_existsNormBoundOnCompact hK f hf.1.continuous
  obtain ⟨hTmeas, CT, hCT, hTbound⟩ :=
    localPairing_hamiltonianTransportData U hLip hK g hg
  have hsupp : Function.support
      (fun x => f x * hamiltonianTransport U (fun z => g z.2) (0, x)) ⊆ K := by
    intro x hx
    by_contra hxK
    have hf0 : f x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hxSupport
      exact hxK (by simpa [K] using hxSupport)
    exact (Function.mem_support.mp hx) (by simp [hf0])
  have hmeas : Measurable
      (fun x => f x * hamiltonianTransport U (fun z => g z.2) (0, x)) :=
    hf.1.continuous.measurable.mul hTmeas
  have hbound : ∀ x ∈ K,
      ‖f x * hamiltonianTransport U (fun z => g z.2) (0, x)‖ ≤ Bf * CT := by
    intro x hx
    rw [norm_mul]
    exact mul_le_mul (hfBound x hx) (hTbound x hx) (norm_nonneg _) hBf
  exact localPairing_integrableOfSupportBound U ε hLip hK hmeas hsupp
    (Bf * CT) hbound

private theorem localPairing_integrableTestOUPairing {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hLip : LocallyLipschitz U)
    (f g : Phase d → ℝ) (hf : IsPhaseTest f) (hg : IsPhaseTest g) :
    Integrable (fun x => f x * localPairing_ouPart γ ε g x) (gibbs U ε) := by
  have hS := localPairing_ouPartContinuous γ ε g hg
  exact localPairing_integrableContinuousCompact U ε hLip
    (hf.1.continuous.mul hS) hf.2.mul_right

private theorem localPairing_innerGradientMul {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f g : E → ℝ) (hf : ∀ x, DifferentiableAt ℝ f x)
    (hg : ∀ x, DifferentiableAt ℝ g x) (x v : E) :
    inner ℝ v (gradient (fun y => f y * g y) x) =
      f x * inner ℝ v (gradient g x) +
        g x * inner ℝ v (gradient f x) := by
  rw [real_inner_comm, inner_gradient_left, fderiv_fun_mul (hf x) (hg x)]
  simp only [add_apply]
  change f x * fderiv ℝ g x v + g x * fderiv ℝ f x v = _
  simp [inner_gradient_right]

private theorem localPairing_gradPMulInner {d : ℕ}
    (a b : Phase d → ℝ) (ha : IsPhaseTest a) (hb : IsPhaseTest b)
    (x : Phase d) (v : Pos d) :
    inner ℝ v (gradP (fun z => a z.2 * b z.2) (0, x)) =
      a x * inner ℝ v (gradP (fun z => b z.2) (0, x)) +
        b x * inner ℝ v (gradP (fun z => a z.2) (0, x)) := by
  have hpa : ContDiff ℝ ∞ (fun p : Pos d => a (Phase.mk x.q p)) :=
    ha.1.comp (localPairing_phasePSliceContDiff x)
  have hpb : ContDiff ℝ ∞ (fun p : Pos d => b (Phase.mk x.q p)) :=
    hb.1.comp (localPairing_phasePSliceContDiff x)
  let f : Pos d → ℝ := fun p => a (Phase.mk x.q p)
  let g : Pos d → ℝ := fun p => b (Phase.mk x.q p)
  have hf : ∀ y, DifferentiableAt ℝ f y := fun y =>
    (hpa.differentiable (by norm_num)).differentiableAt
  have hg : ∀ y, DifferentiableAt ℝ g y := fun y =>
    (hpb.differentiable (by norm_num)).differentiableAt
  unfold gradP
  change inner ℝ v (gradient (fun p => f p * g p) x.p) = _
  rw [localPairing_innerGradientMul f g hf hg x.p v]
  have hx : Phase.mk x.q x.p = x := localPairing_phaseMk_qp x
  simp [f, g, hx]

private theorem localPairing_hamiltonianTransportMul {d : ℕ}
    (U : Pos d → ℝ) (a b : Phase d → ℝ)
    (ha : IsPhaseTest a) (hb : IsPhaseTest b) (x : Phase d) :
    hamiltonianTransport U (fun z => a z.2 * b z.2) (0, x) =
      a x * hamiltonianTransport U (fun z => b z.2) (0, x) +
        b x * hamiltonianTransport U (fun z => a z.2) (0, x) := by
  have hqa : ContDiff ℝ ∞ (fun q : Pos d => a (Phase.mk q x.p)) :=
    ha.1.comp (localPairing_phaseQSliceContDiff x)
  have hqb : ContDiff ℝ ∞ (fun q : Pos d => b (Phase.mk q x.p)) :=
    hb.1.comp (localPairing_phaseQSliceContDiff x)
  let fa : Pos d → ℝ := fun q => a (Phase.mk q x.p)
  let fb : Pos d → ℝ := fun q => b (Phase.mk q x.p)
  have hfa : ∀ y, DifferentiableAt ℝ fa y := fun y =>
    (hqa.differentiable (by norm_num)).differentiableAt
  have hfb : ∀ y, DifferentiableAt ℝ fb y := fun y =>
    (hqb.differentiable (by norm_num)).differentiableAt
  have hq : inner ℝ x.p (gradQ (fun z => a z.2 * b z.2) (0, x)) =
      a x * inner ℝ x.p (gradQ (fun z => b z.2) (0, x)) +
        b x * inner ℝ x.p (gradQ (fun z => a z.2) (0, x)) := by
    unfold gradQ
    change inner ℝ x.p (gradient (fun q => fa q * fb q) x.q) = _
    rw [localPairing_innerGradientMul fa fb hfa hfb x.q x.p]
    have hx : Phase.mk x.q x.p = x := localPairing_phaseMk_qp x
    simp [fa, fb, hx]
  have hp := localPairing_gradPMulInner a b ha hb x (gradient U x.q)
  simp only [hamiltonianTransport]
  rw [hq, hp]
  ring

private theorem localPairing_generatorSplit {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (f : Phase d → ℝ) (x : Phase d) :
    generator U γ ε (fun z => f z.2) (0, x) =
      hamiltonianTransport U (fun z => f z.2) (0, x) +
        localPairing_ouPart γ ε f x := by
  simp [generator, hamiltonianTransport, localPairing_ouPart,
    inner_add_left, inner_smul_left]
  ring

private theorem localPairing_adjOpSplit {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (f : Phase d → ℝ) (x : Phase d) :
    adjOp U γ ε (fun z => f z.2) (0, x) =
      -hamiltonianTransport U (fun z => f z.2) (0, x) +
        localPairing_ouPart γ ε f x := by
  simp [adjOp, hamiltonianTransport, localPairing_ouPart,
    inner_sub_left, inner_smul_left]
  ring

private theorem localPairing_integrableGradPairing {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U)
    (a b : Phase d → ℝ) (ha : IsPhaseTest a) (hb : IsPhaseTest b) :
    Integrable (fun x => inner ℝ
      (gradP (fun z => a z.2) (0, x))
      (gradP (fun z => b z.2) (0, x))) (gibbs U ε) := by
  let Pa : Phase d → Pos d := fun x => gradP (fun z => a z.2) (0, x)
  let Pb : Phase d → Pos d := fun x => gradP (fun z => b z.2) (0, x)
  obtain ⟨_, ⟨hPa, hPasupp⟩, _⟩ := kineticCauchyPhaseDifferentialData a ha
  obtain ⟨_, ⟨hPb, _⟩, _⟩ := kineticCauchyPhaseDifferentialData b hb
  have hsupp : Function.support (fun x => inner ℝ (Pa x) (Pb x)) ⊆ tsupport a := by
    intro x hx
    by_contra hxK
    have hPa0 : Pa x = 0 := by
      by_contra hne
      exact hxK (by simpa [Pa] using hPasupp (Function.mem_support.mpr hne))
    exact (Function.mem_support.mp hx) (by simp [hPa0])
  have hfc : HasCompactSupport (fun x => inner ℝ (Pa x) (Pb x)) :=
    HasCompactSupport.of_support_subset_isCompact ha.2.isCompact hsupp
  exact localPairing_integrableContinuousCompact U ε hLip (hPa.inner hPb) hfc

private theorem localPairing_integrableGradientPairing {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U)
    (χ a b : Phase d → ℝ)
    (hχ : IsPhaseTest χ) (ha : IsPhaseTest a) (hb : IsPhaseTest b) :
    Integrable (fun x => inner ℝ
      (b x • gradP (fun z => a z.2) (0, x) -
        a x • gradP (fun z => b z.2) (0, x))
      (gradP (fun z => χ z.2) (0, x))) (gibbs U ε) := by
  let Pχ : Phase d → Pos d := fun x => gradP (fun z => χ z.2) (0, x)
  let Pa : Phase d → Pos d := fun x => gradP (fun z => a z.2) (0, x)
  let Pb : Phase d → Pos d := fun x => gradP (fun z => b z.2) (0, x)
  let F : Phase d → ℝ := fun x =>
    inner ℝ (b x • Pa x - a x • Pb x) (Pχ x)
  obtain ⟨_, ⟨hPχ, hPχsupp⟩, _⟩ := kineticCauchyPhaseDifferentialData χ hχ
  obtain ⟨_, ⟨hPa, _⟩, _⟩ := kineticCauchyPhaseDifferentialData a ha
  obtain ⟨_, ⟨hPb, _⟩, _⟩ := kineticCauchyPhaseDifferentialData b hb
  have hcont : Continuous F := by
    dsimp [F, Pχ, Pa, Pb]
    exact ((hb.1.continuous.smul hPa).sub (ha.1.continuous.smul hPb)).inner hPχ
  have hsupp : Function.support F ⊆ tsupport χ := by
    intro x hx
    by_contra hxK
    have hPχ0 : Pχ x = 0 := by
      by_contra hne
      exact hxK (by simpa [Pχ] using hPχsupp (Function.mem_support.mpr hne))
    exact (Function.mem_support.mp hx) (by simp [F, hPχ0])
  have hfc : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact hχ.2.isCompact hsupp
  exact localPairing_integrableContinuousCompact U ε hLip hcont hfc

private theorem localPairing_smoothWeightedIdentity_tests {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (χ a b : Phase d → ℝ)
    (hχ : IsPhaseTest χ) (ha : IsPhaseTest a) (hb : IsPhaseTest b) :
    (∫ x, χ x *
      ((-generator U γ ε (fun z => a z.2) (0, x)) * b x -
        a x * (-adjOp U γ ε (fun z => b z.2) (0, x))) ∂gibbs U ε) =
      (∫ x, a x * b x * hamiltonianTransport U
        (fun z => χ z.2) (0, x) ∂gibbs U ε) +
      γ * ε * ∫ x, inner ℝ
        (b x • gradP (fun z => a z.2) (0, x) -
          a x • gradP (fun z => b z.2) (0, x))
        (gradP (fun z => χ z.2) (0, x)) ∂gibbs U ε := by
  let ab : Phase d → ℝ := fun x => a x * b x
  let ca : Phase d → ℝ := fun x => χ x * a x
  let cb : Phase d → ℝ := fun x => χ x * b x
  have hab : IsPhaseTest ab := localPairing_phaseTestMul ha hb
  have hca : IsPhaseTest ca := localPairing_phaseTestMul hχ ha
  have hcb : IsPhaseTest cb := localPairing_phaseTestMul hχ hb
  have hIBPab := pdeK1CoreEnergyWeightedIbp U γ ε hγ hε hLip χ ab hχ hab
  have hIBPca := pdeK1CoreEnergyWeightedIbp U γ ε hγ hε hLip ca b hca hb
  have hIBPcb := pdeK1CoreEnergyWeightedIbp U γ ε hγ hε hLip cb a hcb ha
  have _hOpIntegrable := localPairing_integrableTestOperatorPairings
    U γ ε hLip cb a hcb ha
  have _hAdjIntegrable := localPairing_integrableTestOperatorPairings
    U γ ε hLip ca b hca hb
  have hTIntegrable := localPairing_integrableTestTransportPairing
    U ε hLip χ ab hχ hab
  have hRhsTIntegrable := localPairing_integrableTestTransportPairing
    U ε hLip ab χ hab hχ
  have hS1Integrable := localPairing_integrableTestOUPairing
    U γ ε hLip ca b hca hb
  have hS2Integrable := localPairing_integrableTestOUPairing
    U γ ε hLip cb a hcb ha
  have _hGradIntegrable := localPairing_integrableGradientPairing
    U ε hLip χ a b hχ ha hb
  let t : Phase d → ℝ := fun x => χ x *
    hamiltonianTransport U (fun z => ab z.2) (0, x)
  let s₁ : Phase d → ℝ := fun x => ca x * localPairing_ouPart γ ε b x
  let s₂ : Phase d → ℝ := fun x => cb x * localPairing_ouPart γ ε a x
  have ht : Integrable t (gibbs U ε) := hTIntegrable
  have hs₁ : Integrable s₁ (gibbs U ε) := hS1Integrable
  have hs₂ : Integrable s₂ (gibbs U ε) := hS2Integrable
  have hS1eq : (∫ x, s₁ x ∂gibbs U ε) =
      -γ * ε * ∫ x, inner ℝ (gradP (fun z => ca z.2) (0, x))
        (gradP (fun z => b z.2) (0, x)) ∂gibbs U ε := by
    simpa [s₁, localPairing_ouPart] using hIBPca.2
  have hS2eq : (∫ x, s₂ x ∂gibbs U ε) =
      -γ * ε * ∫ x, inner ℝ (gradP (fun z => cb z.2) (0, x))
        (gradP (fun z => a z.2) (0, x)) ∂gibbs U ε := by
    simpa [s₂, localPairing_ouPart] using hIBPcb.2
  have htargetPoint (x : Phase d) :
      χ x * ((-generator U γ ε (fun z => a z.2) (0, x)) * b x -
        a x * (-adjOp U γ ε (fun z => b z.2) (0, x))) =
      -t x + s₁ x - s₂ x := by
    rw [localPairing_generatorSplit, localPairing_adjOpSplit]
    have hprod := localPairing_hamiltonianTransportMul U a b ha hb x
    calc
      _ = χ x * (-(a x * hamiltonianTransport U (fun z => b z.2) (0, x) +
            b x * hamiltonianTransport U (fun z => a z.2) (0, x)) +
          (a x * localPairing_ouPart γ ε b x -
            b x * localPairing_ouPart γ ε a x)) := by ring
      _ = χ x * (-hamiltonianTransport U (fun z => ab z.2) (0, x) +
          (a x * localPairing_ouPart γ ε b x -
            b x * localPairing_ouPart γ ε a x)) := by rw [← hprod]
      _ = -t x + s₁ x - s₂ x := by
        simp only [t, s₁, s₂, ca, cb, ab]
        ring
  have hLeftSplit :
      (∫ x, χ x * ((-generator U γ ε (fun z => a z.2) (0, x)) * b x -
        a x * (-adjOp U γ ε (fun z => b z.2) (0, x))) ∂gibbs U ε) =
      -(∫ x, t x ∂gibbs U ε) +
        (∫ x, s₁ x ∂gibbs U ε) - (∫ x, s₂ x ∂gibbs U ε) := by
    calc
      _ = ∫ x, -t x + s₁ x - s₂ x ∂gibbs U ε := by
        apply integral_congr_ae
        filter_upwards with x
        exact htargetPoint x
      _ = _ := by
        calc
          (∫ x, -t x + s₁ x - s₂ x ∂gibbs U ε) =
              (∫ x, -t x + s₁ x ∂gibbs U ε) -
                ∫ x, s₂ x ∂gibbs U ε :=
            integral_sub (ht.neg.add hs₁) hs₂
          _ = _ := by
            have hadd : (∫ x, -t x + s₁ x ∂gibbs U ε) =
                (∫ x, -t x ∂gibbs U ε) +
                  ∫ x, s₁ x ∂gibbs U ε := integral_add ht.neg hs₁
            have hneg : (∫ x, -t x ∂gibbs U ε) =
                -(∫ x, t x ∂gibbs U ε) := by
              simpa using (integral_neg t)
            rw [hadd, hneg]
  have hgradPoint (x : Phase d) :
      inner ℝ (gradP (fun z => cb z.2) (0, x))
          (gradP (fun z => a z.2) (0, x)) -
        inner ℝ (gradP (fun z => ca z.2) (0, x))
          (gradP (fun z => b z.2) (0, x)) =
      inner ℝ (b x • gradP (fun z => a z.2) (0, x) -
        a x • gradP (fun z => b z.2) (0, x))
        (gradP (fun z => χ z.2) (0, x)) := by
    calc
      _ = inner ℝ (gradP (fun z => a z.2) (0, x))
            (gradP (fun z => cb z.2) (0, x)) -
          inner ℝ (gradP (fun z => b z.2) (0, x))
            (gradP (fun z => ca z.2) (0, x)) := by
              rw [real_inner_comm (gradP (fun z => cb z.2) (0, x))
                    (gradP (fun z => a z.2) (0, x)),
                  real_inner_comm (gradP (fun z => ca z.2) (0, x))
                    (gradP (fun z => b z.2) (0, x))]
      _ = χ x * inner ℝ (gradP (fun z => a z.2) (0, x))
            (gradP (fun z => b z.2) (0, x)) +
          b x * inner ℝ (gradP (fun z => a z.2) (0, x))
            (gradP (fun z => χ z.2) (0, x)) -
          (χ x * inner ℝ (gradP (fun z => b z.2) (0, x))
              (gradP (fun z => a z.2) (0, x)) +
            a x * inner ℝ (gradP (fun z => b z.2) (0, x))
              (gradP (fun z => χ z.2) (0, x))) := by
          rw [localPairing_gradPMulInner χ b hχ hb x
              (gradP (fun z => a z.2) (0, x)),
            localPairing_gradPMulInner χ a hχ ha x
              (gradP (fun z => b z.2) (0, x))]
      _ = _ := by
        rw [real_inner_comm (gradP (fun z => b z.2) (0, x))
          (gradP (fun z => a z.2) (0, x))]
        simp [inner_sub_left, inner_smul_left]
  have hgradDifference :
      (∫ x, inner ℝ (gradP (fun z => cb z.2) (0, x))
          (gradP (fun z => a z.2) (0, x)) ∂gibbs U ε) -
      (∫ x, inner ℝ (gradP (fun z => ca z.2) (0, x))
          (gradP (fun z => b z.2) (0, x)) ∂gibbs U ε) =
      ∫ x, inner ℝ (b x • gradP (fun z => a z.2) (0, x) -
        a x • gradP (fun z => b z.2) (0, x))
        (gradP (fun z => χ z.2) (0, x)) ∂gibbs U ε := by
    calc
      _ = ∫ x,
          inner ℝ (gradP (fun z => cb z.2) (0, x))
              (gradP (fun z => a z.2) (0, x)) -
            inner ℝ (gradP (fun z => ca z.2) (0, x))
              (gradP (fun z => b z.2) (0, x)) ∂gibbs U ε :=
            (integral_sub
              (localPairing_integrableGradPairing U ε hLip cb a hcb ha)
              (localPairing_integrableGradPairing U ε hLip ca b hca hb)).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with x
        exact hgradPoint x
  have hOUIdentity :
      (∫ x, s₁ x ∂gibbs U ε) - (∫ x, s₂ x ∂gibbs U ε) =
        γ * ε * ∫ x, inner ℝ
          (b x • gradP (fun z => a z.2) (0, x) -
            a x • gradP (fun z => b z.2) (0, x))
          (gradP (fun z => χ z.2) (0, x)) ∂gibbs U ε := by
    calc
      _ = (-γ * ε * ∫ x, inner ℝ (gradP (fun z => ca z.2) (0, x))
              (gradP (fun z => b z.2) (0, x)) ∂gibbs U ε) -
          (-γ * ε * ∫ x, inner ℝ (gradP (fun z => cb z.2) (0, x))
              (gradP (fun z => a z.2) (0, x)) ∂gibbs U ε) := by
          rw [hS1eq, hS2eq]
      _ = γ * ε *
          ((∫ x, inner ℝ (gradP (fun z => cb z.2) (0, x))
              (gradP (fun z => a z.2) (0, x)) ∂gibbs U ε) -
            ∫ x, inner ℝ (gradP (fun z => ca z.2) (0, x))
              (gradP (fun z => b z.2) (0, x)) ∂gibbs U ε) := by ring
      _ = γ * ε * ∫ x, inner ℝ
          (b x • gradP (fun z => a z.2) (0, x) -
            a x • gradP (fun z => b z.2) (0, x))
          (gradP (fun z => χ z.2) (0, x)) ∂gibbs U ε := by
          rw [← hgradDifference]
  have hTransportIdentity :
      -(∫ x, t x ∂gibbs U ε) =
        ∫ x, ab x * hamiltonianTransport U (fun z => χ z.2) (0, x)
          ∂gibbs U ε := by
    dsimp [t]
    rw [hIBPab.1]
    ring
  calc
    _ = -(∫ x, t x ∂gibbs U ε) +
        (∫ x, s₁ x ∂gibbs U ε) - (∫ x, s₂ x ∂gibbs U ε) := hLeftSplit
    _ = (∫ x, ab x * hamiltonianTransport U
          (fun z => χ z.2) (0, x) ∂gibbs U ε) +
          γ * ε * ∫ x, inner ℝ
          (b x • gradP (fun z => a z.2) (0, x) -
            a x • gradP (fun z => b z.2) (0, x))
          (gradP (fun z => χ z.2) (0, x)) ∂gibbs U ε := by
      rw [hTransportIdentity]
      calc
        _ = (∫ x, ab x * hamiltonianTransport U
              (fun z => χ z.2) (0, x) ∂gibbs U ε) +
            ((∫ x, s₁ x ∂gibbs U ε) -
              (∫ x, s₂ x ∂gibbs U ε)) := by ring
        _ = _ := by rw [hOUIdentity]

private theorem localPairing_generatorEq_of_eventuallyEq {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (f g : Phase d → ℝ) (x : Phase d)
    (hfg : f =ᶠ[𝓝 x] g) :
    generator U γ ε (fun z => f z.2) (0, x) =
      generator U γ ε (fun z => g z.2) (0, x) := by
  simp only [generator]
  rw [localPairing_gradQEq_of_eventuallyEq f g x hfg,
    localPairing_gradPEq_of_eventuallyEq f g x hfg,
    localPairing_lapPEq_of_eventuallyEq f g x hfg]

private theorem localPairing_adjOpEq_of_eventuallyEq {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (f g : Phase d → ℝ) (x : Phase d)
    (hfg : f =ᶠ[𝓝 x] g) :
    adjOp U γ ε (fun z => f z.2) (0, x) =
      adjOp U γ ε (fun z => g z.2) (0, x) := by
  simp only [adjOp]
  rw [localPairing_gradQEq_of_eventuallyEq f g x hfg,
    localPairing_gradPEq_of_eventuallyEq f g x hfg,
    localPairing_lapPEq_of_eventuallyEq f g x hfg]

private theorem localPairing_integrableSmoothWeightedLeft {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hLip : LocallyLipschitz U)
    (χ a b : Phase d → ℝ)
    (hχ : IsPhaseTest χ) (ha : IsPhaseTest a) (hb : IsPhaseTest b) :
    Integrable (fun x => χ x *
      ((-generator U γ ε (fun z => a z.2) (0, x)) * b x -
        a x * (-adjOp U γ ε (fun z => b z.2) (0, x)))) (gibbs U ε) := by
  let ca : Phase d → ℝ := fun x => χ x * a x
  let cb : Phase d → ℝ := fun x => χ x * b x
  have hgen := localPairing_integrableTestOperatorPairings U γ ε hLip cb a
    (localPairing_phaseTestMul hχ hb) ha
  have hadj := localPairing_integrableTestOperatorPairings U γ ε hLip ca b
    (localPairing_phaseTestMul hχ ha) hb
  have heq : (fun x => χ x *
      ((-generator U γ ε (fun z => a z.2) (0, x)) * b x -
        a x * (-adjOp U γ ε (fun z => b z.2) (0, x)))) =
      (fun x => -(cb x * generator U γ ε (fun z => a z.2) (0, x)) +
        ca x * adjOp U γ ε (fun z => b z.2) (0, x)) := by
    funext x
    simp only [ca, cb]
    ring
  rw [heq]
  exact hgen.1.neg.add hadj.2

/-- A step in the proof of equation (ca:eq:local-pairing). The weighted local pairing identity holds
for smooth, not necessarily compactly supported, functions when the weight is a phase test. -/
theorem localPairing_smoothWeightedIdentity {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (χ a b : Phase d → ℝ)
    (hχ : IsPhaseTest χ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    (∫ x, χ x *
      ((-generator U γ ε (fun z => a z.2) (0, x)) * b x -
        a x * (-adjOp U γ ε (fun z => b z.2) (0, x))) ∂gibbs U ε) =
      (∫ x, a x * b x * hamiltonianTransport U
        (fun z => χ z.2) (0, x) ∂gibbs U ε) +
      γ * ε * ∫ x, inner ℝ
        (b x • gradP (fun z => a z.2) (0, x) -
          a x • gradP (fun z => b z.2) (0, x))
        (gradP (fun z => χ z.2) (0, x)) ∂gibbs U ε := by
  let K : Set (Phase d) := tsupport χ
  have hK : IsCompact K := by simpa [K] using hχ.2.isCompact
  obtain ⟨η, hηsmooth, _hηrange, hηone, hηcompact, _hηsupport⟩ :=
    hK.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ (subset_univ K)
  let A : Phase d → ℝ := fun x => η x * a x
  let B : Phase d → ℝ := fun x => η x * b x
  have hA : IsPhaseTest A := ⟨hηsmooth.mul ha, hηcompact.mul_right⟩
  have hB : IsPhaseTest B := ⟨hηsmooth.mul hb, hηcompact.mul_right⟩
  have hAevent (x : Phase d) (hx : x ∈ K) : A =ᶠ[𝓝 x] a := by
    filter_upwards [hηone x hx] with y hy
    simp [A, hy]
  have hBevent (x : Phase d) (hx : x ∈ K) : B =ᶠ[𝓝 x] b := by
    filter_upwards [hηone x hx] with y hy
    simp [B, hy]
  have hχdata := kineticCauchyPhaseDifferentialData χ hχ
  obtain ⟨hχQ, hχQsupport⟩ := hχdata.1
  obtain ⟨hχP, hχPsupport⟩ := hχdata.2.1
  have hχQzero : ∀ x ∉ K, gradQ (fun z => χ z.2) (0, x) = 0 := by
    intro x hx
    by_contra hne
    exact hx (hχQsupport (Function.mem_support.mpr hne))
  have hχPzero : ∀ x ∉ K, gradP (fun z => χ z.2) (0, x) = 0 := by
    intro x hx
    by_contra hne
    exact hx (hχPsupport (Function.mem_support.mpr hne))
  have hχTransportZero : ∀ x ∉ K,
      hamiltonianTransport U (fun z => χ z.2) (0, x) = 0 := by
    intro x hx
    simp [hamiltonianTransport, hχQzero x hx, hχPzero x hx]
  have hLeftPoint (x : Phase d) :
      χ x * ((-generator U γ ε (fun z => a z.2) (0, x)) * b x -
        a x * (-adjOp U γ ε (fun z => b z.2) (0, x))) =
      χ x * ((-generator U γ ε (fun z => A z.2) (0, x)) * B x -
        A x * (-adjOp U γ ε (fun z => B z.2) (0, x))) := by
    by_cases hx : x ∈ K
    · have hAx : A x = a x := by
        have hηx : η x = 1 := mem_of_mem_nhds (hηone x hx)
        simp [A, hηx]
      have hBx : B x = b x := by
        have hηx : η x = 1 := mem_of_mem_nhds (hηone x hx)
        simp [B, hηx]
      rw [hAx, hBx,
        localPairing_generatorEq_of_eventuallyEq U γ ε A a x (hAevent x hx),
        localPairing_adjOpEq_of_eventuallyEq U γ ε B b x (hBevent x hx)]
    · have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport (by
        intro hxK
        exact hx (by simpa [K] using hxK))
      simp [hχx]
  have hLeftIntegrableCut : Integrable (fun x => χ x *
      ((-generator U γ ε (fun z => A z.2) (0, x)) * B x -
        A x * (-adjOp U γ ε (fun z => B z.2) (0, x)))) (gibbs U ε) := by
    exact localPairing_integrableSmoothWeightedLeft U γ ε hLip χ A B hχ hA hB
  have hLeftIntegrable : Integrable (fun x => χ x *
      ((-generator U γ ε (fun z => a z.2) (0, x)) * b x -
        a x * (-adjOp U γ ε (fun z => b z.2) (0, x)))) (gibbs U ε) :=
    hLeftIntegrableCut.congr (Filter.Eventually.of_forall fun x =>
      (hLeftPoint x).symm)
  have hLeftIntegral :
      (∫ x, χ x * ((-generator U γ ε (fun z => a z.2) (0, x)) * b x -
        a x * (-adjOp U γ ε (fun z => b z.2) (0, x))) ∂gibbs U ε) =
      ∫ x, χ x * ((-generator U γ ε (fun z => A z.2) (0, x)) * B x -
        A x * (-adjOp U γ ε (fun z => B z.2) (0, x))) ∂gibbs U ε := by
    apply integral_congr_ae
    filter_upwards with x
    exact hLeftPoint x
  let ab : Phase d → ℝ := fun x => a x * b x
  let AB : Phase d → ℝ := fun x => A x * B x
  have hAB : IsPhaseTest AB := localPairing_phaseTestMul hA hB
  have hgradPoint (x : Phase d) :
      inner ℝ (b x • gradP (fun z => a z.2) (0, x) -
        a x • gradP (fun z => b z.2) (0, x)) (gradP (fun z => χ z.2) (0, x)) =
      inner ℝ (B x • gradP (fun z => A z.2) (0, x) -
        A x • gradP (fun z => B z.2) (0, x)) (gradP (fun z => χ z.2) (0, x)) := by
    by_cases hx : x ∈ K
    · have hAx : A x = a x := by
        have hηx : η x = 1 := mem_of_mem_nhds (hηone x hx)
        simp [A, hηx]
      have hBx : B x = b x := by
        have hηx : η x = 1 := by
          exact mem_of_mem_nhds (hηone x hx)
        simp [B, hηx]
      have hAp := localPairing_gradPEq_of_eventuallyEq A a x (hAevent x hx)
      have hBp := localPairing_gradPEq_of_eventuallyEq B b x (hBevent x hx)
      rw [hAx, hBx, hAp, hBp]
    · have hpzero := hχPzero x hx
      simp [hpzero]
  have htransportPoint (x : Phase d) :
      a x * b x * hamiltonianTransport U (fun z => χ z.2) (0, x) =
      A x * B x * hamiltonianTransport U (fun z => χ z.2) (0, x) := by
    by_cases hx : x ∈ K
    · have hAx : A x = a x := by
        have hηx : η x = 1 := mem_of_mem_nhds (hηone x hx)
        simp [A, hηx]
      have hBx : B x = b x := by
        have hηx : η x = 1 := mem_of_mem_nhds (hηone x hx)
        simp [B, hηx]
      rw [hAx, hBx]
    · rw [hχTransportZero x hx]
      simp
  have hRightPoint (x : Phase d) :
      a x * b x * hamiltonianTransport U (fun z => χ z.2) (0, x) +
        γ * ε * inner ℝ
          (b x • gradP (fun z => a z.2) (0, x) -
            a x • gradP (fun z => b z.2) (0, x))
          (gradP (fun z => χ z.2) (0, x)) =
      A x * B x * hamiltonianTransport U (fun z => χ z.2) (0, x) +
        γ * ε * inner ℝ
          (B x • gradP (fun z => A z.2) (0, x) -
            A x • gradP (fun z => B z.2) (0, x))
          (gradP (fun z => χ z.2) (0, x)) := by
    rw [htransportPoint x, hgradPoint x]
  have htransportIntCut := localPairing_integrableTestTransportPairing
    U ε hLip AB χ hAB hχ
  have hgradIntCut := localPairing_integrableGradientPairing
    U ε hLip χ A B hχ hA hB
  have hrightIntCut : Integrable (fun x =>
      AB x * hamiltonianTransport U (fun z => χ z.2) (0, x) +
        γ * ε * inner ℝ
          (B x • gradP (fun z => A z.2) (0, x) -
            A x • gradP (fun z => B z.2) (0, x))
          (gradP (fun z => χ z.2) (0, x))) (gibbs U ε) := by
    exact htransportIntCut.add (hgradIntCut.const_mul (γ * ε))
  have hrightInt : Integrable (fun x =>
      a x * b x * hamiltonianTransport U (fun z => χ z.2) (0, x) +
        γ * ε * inner ℝ
          (b x • gradP (fun z => a z.2) (0, x) -
            a x • gradP (fun z => b z.2) (0, x))
          (gradP (fun z => χ z.2) (0, x))) (gibbs U ε) :=
    hrightIntCut.congr (Filter.Eventually.of_forall fun x =>
      (hRightPoint x).symm)
  have hRightIntegral :
      (∫ x, a x * b x * hamiltonianTransport U (fun z => χ z.2) (0, x) ∂gibbs U ε) +
        γ * ε * ∫ x, inner ℝ
          (b x • gradP (fun z => a z.2) (0, x) -
            a x • gradP (fun z => b z.2) (0, x))
          (gradP (fun z => χ z.2) (0, x)) ∂gibbs U ε =
      (∫ x, AB x * hamiltonianTransport U (fun z => χ z.2) (0, x) ∂gibbs U ε) +
        γ * ε * ∫ x, inner ℝ
          (B x • gradP (fun z => A z.2) (0, x) -
            A x • gradP (fun z => B z.2) (0, x))
          (gradP (fun z => χ z.2) (0, x)) ∂gibbs U ε := by
    congr 1
    · apply integral_congr_ae
      filter_upwards with x
      exact htransportPoint x
    · congr 1
      apply integral_congr_ae
      filter_upwards with x
      exact hgradPoint x
  calc
    _ = ∫ x, χ x * ((-generator U γ ε (fun z => A z.2) (0, x)) * B x -
          A x * (-adjOp U γ ε (fun z => B z.2) (0, x))) ∂gibbs U ε := hLeftIntegral
    _ = (∫ x, AB x * hamiltonianTransport U
          (fun z => χ z.2) (0, x) ∂gibbs U ε) +
          γ * ε * ∫ x, inner ℝ
            (B x • gradP (fun z => A z.2) (0, x) -
              A x • gradP (fun z => B z.2) (0, x))
            (gradP (fun z => χ z.2) (0, x)) ∂gibbs U ε := by
        exact localPairing_smoothWeightedIdentity_tests U γ ε hγ hε hLip
          χ A B hχ hA hB
    _ = _ := hRightIntegral.symm

end GKEK.Internal.Cauchy

end


