/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemDualityReversedTimeCutoff.ForceSlicePairing
public import GeometricKineticEK.Helper.Cauchy.CaEqLocalPairing.SmoothWeightedIdentity
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyCutoff.PhaseDifferentialData
import Mathlib.Analysis.InnerProductSpace.Laplacian
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-! # Mollified slice pairing for reversed-time duality -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Laplacian

namespace GKEK.Internal.Cauchy

private theorem dualityCutoffPairingExistsNormBoundOnCompact
    {α β : Type*} [TopologicalSpace α] [T2Space α]
    [NormedAddCommGroup β] [NormedSpace ℝ β]
    {K : Set α} (hK : IsCompact K) (f : α → β) (hf : Continuous f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖f x‖ ≤ C := by
  rcases K.eq_empty_or_nonempty with hEmpty | hNonempty
  · refine ⟨0, le_rfl, ?_⟩
    intro x hx
    simp [hEmpty] at hx
  · obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hNonempty hf.norm.continuousOn
    exact ⟨‖f x₀‖, norm_nonneg _, fun x hx => hmax hx⟩

private theorem dualityCutoffIntegrableOfSupportBound {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U)
    {f : Phase d → ℝ} {K : Set (Phase d)} (hK : IsCompact K)
    (hf : Measurable f) (hsupp : Function.support f ⊆ K)
    (C : ℝ) (hC : ∀ x ∈ K, ‖f x‖ ≤ C) :
    Integrable f (gibbs U ε) := by
  have hρ : Continuous (gibbsDensity U ε) := by
    have hU : Continuous U := hLip.continuous
    have hUq : Continuous (fun x : Phase d => U x.q) :=
      hU.comp (WithLp.continuous_fst 2 (Pos d) (Pos d))
    have hp : Continuous (fun x : Phase d => ‖x.p‖) :=
      continuous_norm.comp (WithLp.continuous_snd 2 (Pos d) (Pos d))
    have hkin : Continuous (fun x : Phase d => ‖x.p‖ ^ 2 / 2) :=
      ((continuous_pow 2).comp hp).div_const 2
    have hham : Continuous (fun x : Phase d => U x.q + ‖x.p‖ ^ 2 / 2) := hUq.add hkin
    change Continuous (fun x : Phase d => Real.exp (-(U x.q + ‖x.p‖ ^ 2 / 2) / ε))
    exact Real.continuous_exp.comp ((continuous_neg.div_const ε).comp hham)
  have hρf : Measurable (fun x => gibbsDensity U ε x * f x) := hρ.measurable.mul hf
  have hsuppρf : Function.support (fun x => gibbsDensity U ε x * f x) ⊆ K := by
    intro x hx
    by_contra hxK
    have hf0 : f x = 0 := by
      by_contra hne
      exact hxK (hsupp (Function.mem_support.mpr hne))
    exact (Function.mem_support.mp hx) (by simp [hf0])
  obtain ⟨Bρ, _hBρ, hρB⟩ := dualityCutoffPairingExistsNormBoundOnCompact hK
    (gibbsDensity U ε) hρ
  have hρfBound : ∀ x ∈ K,
      ‖gibbsDensity U ε x * f x‖ ≤ Bρ * C := by
    intro x hx
    rw [norm_mul]
    exact mul_le_mul (hρB x hx) (hC x hx) (norm_nonneg _) _hBρ
  have hρfInt : Integrable (fun x => gibbsDensity U ε x * f x) volume := by
    apply (integrableOn_iff_integrable_of_support_subset hsuppρf).mp
    have hbound : ∀ᵐ x ∂(volume.restrict K),
        ‖gibbsDensity U ε x * f x‖ ≤ Bρ * C := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact hρfBound x hx
    exact IntegrableOn.of_bound hK.measure_lt_top hρf.aestronglyMeasurable
      (Bρ * C) hbound
  have hρmeas : Measurable (fun x : Phase d => ENNReal.ofReal (gibbsDensity U ε x)) :=
    hρ.measurable.ennreal_ofReal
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
    have hρpos : 0 ≤ gibbsDensity U ε x := by
      change 0 ≤ Real.exp _
      exact le_of_lt (Real.exp_pos _)
    rw [ENNReal.toReal_ofReal hρpos]
    ring
  rw [heq]
  exact hρfInt

set_option linter.style.haveILetI false in
private theorem dualityCutoffSourcePairingIntegrable {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (χ b E : Phase d → ℝ) (hχ : IsPhaseTest χ) (hb : ContDiff ℝ ∞ b)
    (hE : MemLp E 2 (volume.restrict (tsupport χ))) :
    Integrable (fun x => χ x * (E x * b x)) (gibbs U ε) := by
  classical
  let K := tsupport χ
  let μK : Measure (Phase d) := volume.restrict K
  let ρ : Phase d → ℝ := gibbsDensity U ε
  let c : Phase d → ℝ := fun x => χ x * b x * ρ x
  let f : Phase d → ℝ := fun x => χ x * (E x * b x)
  have hK : IsCompact K := by simpa [K] using hχ.2.isCompact
  have hρcont : Continuous ρ := by
    have hU : Continuous U := hLip.continuous
    have hUq : Continuous (fun x : Phase d => U x.q) :=
      hU.comp (WithLp.continuous_fst 2 (Pos d) (Pos d))
    have hp : Continuous (fun x : Phase d => ‖x.p‖) :=
      continuous_norm.comp (WithLp.continuous_snd 2 (Pos d) (Pos d))
    have hkin : Continuous (fun x : Phase d => ‖x.p‖ ^ 2 / 2) :=
      ((continuous_pow 2).comp hp).div_const 2
    have hham : Continuous (fun x : Phase d => U x.q + ‖x.p‖ ^ 2 / 2) := hUq.add hkin
    change Continuous (fun x : Phase d => Real.exp (-(U x.q + ‖x.p‖ ^ 2 / 2) / ε))
    exact Real.continuous_exp.comp ((continuous_neg.div_const ε).comp hham)
  have hc : Continuous c := hχ.1.continuous.mul hb.continuous |>.mul hρcont
  obtain ⟨C, _hC, hcBound⟩ := dualityCutoffPairingExistsNormBoundOnCompact hK c hc
  letI instCauchyDualitySliceFiniteRestrict : IsFiniteMeasure μK :=
    ⟨by simpa [μK] using hK.measure_lt_top⟩
  have hcBoundAE : ∀ᵐ x ∂μK, ‖c x‖ ≤ C := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hcBound x hx
  have hcLpTop : MemLp c (⊤ : ℝ≥0∞) μK :=
    memLp_top_of_bound hc.aestronglyMeasurable C hcBoundAE
  have hcLp : MemLp c 2 μK := hcLpTop.mono_exponent (by norm_num)
  have hcLp' : MemLp c 2 (volume.restrict (tsupport χ)) := by
    simpa [μK, K] using hcLp
  have hprod : Integrable (fun x => E x * c x)
      (volume.restrict (tsupport χ)) := hE.integrable_mul hcLp'
  have hUproj : GKEK.projQ (Set.univ : Set (Phase d)) = Set.univ := by
    ext q
    simp only [GKEK.projQ, Set.mem_image, Set.mem_univ, true_and]
    constructor
    · intro _
      trivial
    · intro _
      exact ⟨Phase.mk q 0, rfl⟩
  have hqDensity := weightedTestsEquivalencePhaseDensityOnCompact U ε hε
    Set.univ (by simpa [hUproj] using hLip.continuous.continuousOn) K hK
    (by intro x hx; exact Set.mem_univ x)
  let ρₑ : Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (ρ x)
  have hρmeas : Measurable ρₑ := hρcont.measurable.ennreal_ofReal
  have hρtop : ∀ᵐ x ∂μK, ρₑ x < (⊤ : ℝ≥0∞) := by
    filter_upwards with x
    exact ENNReal.ofReal_lt_top
  have hrestrict : Integrable f ((gibbs U ε).restrict K) := by
    rw [show (gibbs U ε).restrict K = μK.withDensity ρₑ by
      simpa [μK, ρₑ, ρ] using hqDensity.2]
    rw [integrable_withDensity_iff hρmeas hρtop]
    have heq : (fun x => f x * (ρₑ x).toReal) = fun x => E x * c x := by
      funext x
      dsimp [f, c, ρₑ, ρ]
      have hρpos : 0 ≤ gibbsDensity U ε x := by
        change 0 ≤ Real.exp _
        exact le_of_lt (Real.exp_pos _)
      rw [ENNReal.toReal_ofReal hρpos]
      ring
    rw [heq]
    simpa [μK, K] using hprod
  have hfzero : ∀ x ∉ K, f x = 0 := by
    intro x hx
    have hχzero : χ x = 0 :=
      image_eq_zero_of_notMem_tsupport (by simpa [K] using hx)
    simp [f, hχzero]
  have hIndEq : K.indicator f = f := by
    funext x
    by_cases hx : x ∈ K
    · simp [hx]
    · simp [hx, hfzero x hx]
  have hfull : Integrable (K.indicator f) (gibbs U ε) :=
    (integrable_indicator_iff hK.measurableSet).2 hrestrict
  rw [hIndEq] at hfull
  simpa [f] using hfull

private def dualityCutoffOUPart {d : ℕ} (γ ε : ℝ) (f : Phase d → ℝ)
    (x : Phase d) : ℝ :=
  γ * ε * lapP (fun z => f z.2) (0, x) -
    γ * inner ℝ x.p (gradP (fun z => f z.2) (0, x))

private theorem dualityCutoffHamiltonianTransportData {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U)
    {K : Set (Phase d)} (hK : IsCompact K)
    (f : Phase d → ℝ) (hf : IsPhaseTest f) :
    Measurable (fun x => hamiltonianTransport U (fun z => f z.2) (0, x)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K,
        ‖hamiltonianTransport U (fun z => f z.2) (0, x)‖ ≤ C := by
  let Q : Phase d → Pos d := fun x => gradQ (fun z => f z.2) (0, x)
  let P : Phase d → Pos d := fun x => gradP (fun z => f z.2) (0, x)
  obtain ⟨⟨hQ, _⟩, ⟨hP, _⟩, ⟨_, _⟩⟩ := kineticCauchyPhaseDifferentialData f hf
  have hp : Continuous (fun x : Phase d => x.p) :=
    WithLp.continuous_snd 2 (Pos d) (Pos d)
  have hq : Continuous (fun x : Phase d => x.q) :=
    WithLp.continuous_fst 2 (Pos d) (Pos d)
  have hgrad := forceEnergyGradientOnCompact U Set.univ isOpen_univ
    (hLip.locallyLipschitzOn (s := Set.univ)) (Phase.q '' K)
    (hK.image hq) (by intro x hx; trivial)
  obtain ⟨Bq, hBq, hQbound⟩ :=
    dualityCutoffPairingExistsNormBoundOnCompact hK Q hQ
  obtain ⟨Bp, hBp, hPbound⟩ :=
    dualityCutoffPairingExistsNormBoundOnCompact hK P hP
  obtain ⟨Bm, hBm, hpbound⟩ :=
    dualityCutoffPairingExistsNormBoundOnCompact hK (fun x : Phase d => x.p) hp
  obtain ⟨BU, hBU, hUbound⟩ := hgrad.2
  have hUbound' : ∀ x ∈ K, ‖gradient U x.q‖ ≤ BU := by
    intro x hx
    exact hUbound x.q ⟨x, hx, rfl⟩
  have hUmeas : Measurable (fun x : Phase d => gradient U x.q) :=
    hgrad.1.comp hq.measurable
  constructor
  · change Measurable (fun x => inner ℝ x.p (Q x) -
      inner ℝ (gradient U x.q) (P x))
    exact (hp.measurable.inner hQ.measurable).sub (hUmeas.inner hP.measurable)
  · refine ⟨Bm * Bq + BU * Bp, by positivity, ?_⟩
    intro x hx
    change ‖inner ℝ x.p (Q x) - inner ℝ (gradient U x.q) (P x)‖ ≤ _
    calc
      _ ≤ ‖inner ℝ x.p (Q x)‖ + ‖inner ℝ (gradient U x.q) (P x)‖ :=
        norm_sub_le _ _
      _ ≤ ‖x.p‖ * ‖Q x‖ + ‖gradient U x.q‖ * ‖P x‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ ≤ Bm * Bq + BU * Bp := by
        apply add_le_add
        · exact mul_le_mul (hpbound x hx) (hQbound x hx) (norm_nonneg _) hBm
        · exact mul_le_mul (hUbound' x hx) (hPbound x hx) (norm_nonneg _) hBU

private theorem dualityCutoffOUPartContinuous {d : ℕ}
    (γ ε : ℝ) (f : Phase d → ℝ) (hf : IsPhaseTest f) :
    Continuous (dualityCutoffOUPart γ ε f) := by
  let P : Phase d → Pos d := fun x => gradP (fun z => f z.2) (0, x)
  let D : Phase d → ℝ := fun x => lapP (fun z => f z.2) (0, x)
  obtain ⟨_, ⟨hP, _⟩, ⟨hD, _⟩⟩ := kineticCauchyPhaseDifferentialData f hf
  have hp : Continuous (fun x : Phase d => x.p) :=
    WithLp.continuous_snd 2 (Pos d) (Pos d)
  change Continuous (fun x => γ * ε * D x - γ * inner ℝ x.p (P x))
  exact (continuous_const.mul hD).sub (continuous_const.mul (hp.inner hP))

private theorem dualityCutoffOUPartBound {d : ℕ}
    (γ ε : ℝ) {K : Set (Phase d)} (hK : IsCompact K)
    (f : Phase d → ℝ) (hf : IsPhaseTest f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖dualityCutoffOUPart γ ε f x‖ ≤ C := by
  let P : Phase d → Pos d := fun x => gradP (fun z => f z.2) (0, x)
  let D : Phase d → ℝ := fun x => lapP (fun z => f z.2) (0, x)
  obtain ⟨_, ⟨hP, _⟩, ⟨hD, _⟩⟩ := kineticCauchyPhaseDifferentialData f hf
  have hp : Continuous (fun x : Phase d => x.p) :=
    WithLp.continuous_snd 2 (Pos d) (Pos d)
  obtain ⟨BP, hBP, hPbound⟩ := dualityCutoffPairingExistsNormBoundOnCompact hK P hP
  obtain ⟨BD, hBD, hDbound⟩ := dualityCutoffPairingExistsNormBoundOnCompact hK D hD
  obtain ⟨Bm, hBm, hpbound⟩ :=
    dualityCutoffPairingExistsNormBoundOnCompact hK (fun x : Phase d => x.p) hp
  let C := |γ * ε| * BD + |γ| * (Bm * BP)
  refine ⟨C, by positivity, ?_⟩
  intro x hx
  have hfirst : ‖γ * ε * D x‖ ≤ |γ * ε| * BD := by
    calc
      ‖γ * ε * D x‖ = |γ * ε| * ‖D x‖ := by rw [norm_mul, Real.norm_eq_abs]
      _ ≤ |γ * ε| * BD :=
        mul_le_mul_of_nonneg_left (hDbound x hx) (abs_nonneg (γ * ε))
  have hsecond : ‖γ * inner ℝ x.p (P x)‖ ≤ |γ| * (Bm * BP) := by
    rw [norm_mul, Real.norm_eq_abs]
    calc
      |γ| * ‖inner ℝ x.p (P x)‖ ≤ |γ| * (‖x.p‖ * ‖P x‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (abs_nonneg γ)
      _ ≤ |γ| * (Bm * BP) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg γ)
        exact mul_le_mul (hpbound x hx) (hPbound x hx) (norm_nonneg _) hBm
  change ‖γ * ε * D x - γ * inner ℝ x.p (P x)‖ ≤ C
  calc
    _ ≤ ‖γ * ε * D x‖ + ‖γ * inner ℝ x.p (P x)‖ := norm_sub_le _ _
    _ ≤ C := add_le_add hfirst hsecond

private theorem dualityCutoffOperatorData {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hLip : LocallyLipschitz U)
    {K : Set (Phase d)} (hK : IsCompact K)
    (f : Phase d → ℝ) (hf : IsPhaseTest f) :
    (Measurable (fun x => generator U γ ε (fun z => f z.2) (0, x)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K,
        ‖generator U γ ε (fun z => f z.2) (0, x)‖ ≤ C) ∧
    (Measurable (fun x => adjOp U γ ε (fun z => f z.2) (0, x)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K,
        ‖adjOp U γ ε (fun z => f z.2) (0, x)‖ ≤ C) := by
  have hT := dualityCutoffHamiltonianTransportData U hLip hK f hf
  have hScont := dualityCutoffOUPartContinuous γ ε f hf
  have hSbound := dualityCutoffOUPartBound γ ε hK f hf
  have hGenEq :
      (fun x => generator U γ ε (fun z => f z.2) (0, x)) =
        fun x => hamiltonianTransport U (fun z => f z.2) (0, x) +
          dualityCutoffOUPart γ ε f x := by
    funext x
    simp [generator, hamiltonianTransport, dualityCutoffOUPart,
      inner_add_left, inner_smul_left]
    ring
  have hAdjEq :
      (fun x => adjOp U γ ε (fun z => f z.2) (0, x)) =
        fun x => -hamiltonianTransport U (fun z => f z.2) (0, x) +
          dualityCutoffOUPart γ ε f x := by
    funext x
    simp [adjOp, hamiltonianTransport, dualityCutoffOUPart,
      inner_sub_left, inner_smul_left]
    ring
  obtain ⟨CT, hCT, hTbound⟩ := hT.2
  obtain ⟨CS, hCS, hSbound⟩ := hSbound
  let C := CT + CS
  have hC : 0 ≤ C := add_nonneg hCT hCS
  have hGenMeas : Measurable
      (fun x => generator U γ ε (fun z => f z.2) (0, x)) := by
    rw [hGenEq]
    exact hT.1.add hScont.measurable
  have hAdjMeas : Measurable
      (fun x => adjOp U γ ε (fun z => f z.2) (0, x)) := by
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
            ‖dualityCutoffOUPart γ ε f x‖ := norm_add_le _ _
        _ ≤ C := add_le_add (hTbound x hx) (hSbound x hx)
    · calc
        _ ≤ ‖-hamiltonianTransport U (fun z => f z.2) (0, x)‖ +
            ‖dualityCutoffOUPart γ ε f x‖ := norm_add_le _ _
        _ = ‖hamiltonianTransport U (fun z => f z.2) (0, x)‖ +
            ‖dualityCutoffOUPart γ ε f x‖ := by simp
        _ ≤ C := add_le_add (hTbound x hx) (hSbound x hx)
  exact ⟨⟨hGenMeas, C, hC, fun x hx => (hBound x hx).1⟩,
    ⟨hAdjMeas, C, hC, fun x hx => (hBound x hx).2⟩⟩

private theorem dualityCutoffIntegrableTestOperatorPairings {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hLip : LocallyLipschitz U)
    (f g : Phase d → ℝ) (hf : IsPhaseTest f) (hg : IsPhaseTest g) :
    Integrable (fun x => f x * generator U γ ε (fun z => g z.2) (0, x))
        (gibbs U ε) ∧
      Integrable (fun x => f x * adjOp U γ ε (fun z => g z.2) (0, x))
        (gibbs U ε) := by
  let K := tsupport f
  have hK : IsCompact K := hf.2.isCompact
  obtain ⟨Bf, _hBf, hfBound⟩ :=
    dualityCutoffPairingExistsNormBoundOnCompact hK f hf.1.continuous
  have hdata := dualityCutoffOperatorData U γ ε hLip hK g hg
  obtain ⟨hgenMeas, Cg, _hCg, hgenBound⟩ := hdata.1
  obtain ⟨hadjMeas, Ca, _hCa, hadjBound⟩ := hdata.2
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
    exact mul_le_mul (hfBound x hx) (hgenBound x hx) (norm_nonneg _) _hBf
  have hadjBound' : ∀ x ∈ K,
      ‖f x * adjOp U γ ε (fun z => g z.2) (0, x)‖ ≤ Bf * Ca := by
    intro x hx
    rw [norm_mul]
    exact mul_le_mul (hfBound x hx) (hadjBound x hx) (norm_nonneg _) _hBf
  exact ⟨dualityCutoffIntegrableOfSupportBound U ε hLip hK hgenMeas' hsuppGen
      (Bf * Cg) hgenBound',
    dualityCutoffIntegrableOfSupportBound U ε hLip hK hadjMeas' hsuppAdj
      (Bf * Ca) hadjBound'⟩

private theorem dualityCutoffPhasePSliceContinuous {d : ℕ} (x : Phase d) :
    Continuous (fun p : Pos d => Phase.mk x.q p) := by
  change Continuous (fun p : Pos d => WithLp.toLp 2 (x.q, p))
  have hmap : ContDiff ℝ ∞ (fun p : Pos d => WithLp.toLp 2 (x.q, p)) :=
    WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  exact hmap.continuous

private theorem dualityCutoffPhaseQSliceContinuous {d : ℕ} (x : Phase d) :
    Continuous (fun q : Pos d => Phase.mk q x.p) := by
  change Continuous (fun q : Pos d => WithLp.toLp 2 (q, x.p))
  have hmap : ContDiff ℝ ∞ (fun q : Pos d => WithLp.toLp 2 (q, x.p)) :=
    WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
  exact hmap.continuous

private theorem dualityCutoffGradPEqOfEventuallyEq {d : ℕ}
    (f g : Phase d → ℝ) (x : Phase d) (hfg : f =ᶠ[𝓝 x] g) :
    gradP (fun z => f z.2) (0, x) = gradP (fun z => g z.2) (0, x) := by
  have hslice := hfg.comp_tendsto
    (dualityCutoffPhasePSliceContinuous x).continuousAt.tendsto
  change gradient (fun p : Pos d => f (Phase.mk x.q p)) x.p =
    gradient (fun p : Pos d => g (Phase.mk x.q p)) x.p
  exact hslice.gradient_eq

private theorem dualityCutoffGradQEqOfEventuallyEq {d : ℕ}
    (f g : Phase d → ℝ) (x : Phase d) (hfg : f =ᶠ[𝓝 x] g) :
    gradQ (fun z => f z.2) (0, x) = gradQ (fun z => g z.2) (0, x) := by
  have hslice := hfg.comp_tendsto
    (dualityCutoffPhaseQSliceContinuous x).continuousAt.tendsto
  change gradient (fun q : Pos d => f (Phase.mk q x.p)) x.q =
    gradient (fun q : Pos d => g (Phase.mk q x.p)) x.q
  exact hslice.gradient_eq

private theorem dualityCutoffLapPEqOfEventuallyEq {d : ℕ}
    (f g : Phase d → ℝ) (x : Phase d) (hfg : f =ᶠ[𝓝 x] g) :
    lapP (fun z => f z.2) (0, x) = lapP (fun z => g z.2) (0, x) := by
  have hslice := hfg.comp_tendsto
    (dualityCutoffPhasePSliceContinuous x).continuousAt.tendsto
  have hlap := InnerProductSpace.laplacian_congr_nhds hslice
  change Δ (fun p : Pos d => f (Phase.mk x.q p)) x.p =
    Δ (fun p : Pos d => g (Phase.mk x.q p)) x.p
  exact hlap.eq_of_nhds

private theorem dualityCutoffGeneratorEqOfEventuallyEq {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (f g : Phase d → ℝ) (x : Phase d)
    (hfg : f =ᶠ[𝓝 x] g) :
    generator U γ ε (fun z => f z.2) (0, x) =
      generator U γ ε (fun z => g z.2) (0, x) := by
  simp only [generator]
  rw [dualityCutoffGradQEqOfEventuallyEq f g x hfg,
    dualityCutoffGradPEqOfEventuallyEq f g x hfg,
    dualityCutoffLapPEqOfEventuallyEq f g x hfg]

private theorem dualityCutoffAdjOpEqOfEventuallyEq {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (f g : Phase d → ℝ) (x : Phase d)
    (hfg : f =ᶠ[𝓝 x] g) :
    adjOp U γ ε (fun z => f z.2) (0, x) =
      adjOp U γ ε (fun z => g z.2) (0, x) := by
  simp only [adjOp]
  rw [dualityCutoffGradQEqOfEventuallyEq f g x hfg,
    dualityCutoffGradPEqOfEventuallyEq f g x hfg,
    dualityCutoffLapPEqOfEventuallyEq f g x hfg]

private theorem dualityCutoffMollifiedSliceOperatorIntegrable {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hLip : LocallyLipschitz U)
    (χ a b : Phase d → ℝ) (hχ : IsPhaseTest χ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    Integrable (fun x => χ x *
      (generator U γ ε (fun z => a z.2) (0, x) * b x -
        a x * adjOp U γ ε (fun z => b z.2) (0, x))) (gibbs U ε) := by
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
  have hgen := dualityCutoffIntegrableTestOperatorPairings U γ ε hLip
    (fun x => χ x * B x) A ⟨hχ.1.mul hB.1, hχ.2.mul_right⟩ hA
  have hadj := dualityCutoffIntegrableTestOperatorPairings U γ ε hLip
    (fun x => χ x * A x) B ⟨hχ.1.mul hA.1, hχ.2.mul_right⟩ hB
  have heq : (fun x => χ x *
      (generator U γ ε (fun z => a z.2) (0, x) * b x -
        a x * adjOp U γ ε (fun z => b z.2) (0, x))) =
      (fun x => χ x * B x * generator U γ ε (fun z => A z.2) (0, x) -
        χ x * A x * adjOp U γ ε (fun z => B z.2) (0, x)) := by
    funext x
    by_cases hx : x ∈ K
    · have hAx : A x = a x := by
        have hηx : η x = 1 := by simpa using mem_of_mem_nhds (hηone x hx)
        simp [A, hηx]
      have hBx : B x = b x := by
        have hηx : η x = 1 := by simpa using mem_of_mem_nhds (hηone x hx)
        simp [B, hηx]
      rw [dualityCutoffGeneratorEqOfEventuallyEq U γ ε A a x (hAevent x hx),
        dualityCutoffAdjOpEqOfEventuallyEq U γ ε B b x (hBevent x hx), hAx, hBx]
      ring
    · have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport (by
        intro hxK
        exact hx (by simpa [K] using hxK))
      simp [hχx]
  rw [heq]
  exact hgen.1.sub hadj.2

/-- The reversed time cutoff step in the proof of Lemma (ca:lem:duality): substitute the two
mollified slice equations into the weighted pairing and integrate both force divergences by parts.
-/
theorem dualityCutoffMollifiedSlicePairing {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {a : ℝ // 0 < a}) (χ a b w wStar D DStar E EStar : Phase d → ℝ)
    (hχ : IsPhaseTest χ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hw : LocallyMemLpOn volume univ w) (hwStar : LocallyMemLpOn volume univ wStar)
    (hE : MemLp E 2 (volume.restrict (tsupport χ)))
    (hEStar : MemLp EStar 2 (volume.restrict (tsupport χ))) :
    let K := tsupport χ
    let F := fun x => forceCommutator U φ δ (fun z => w z.2) 0 x
    let FStar := fun x => forceCommutator U φ δ (fun z => wStar z.2) 0 x
    let ρ := gibbsDensity U ε
    let P := fun x => gradP (fun z => χ z.2) (0, x)
    let W := fun x => ρ x • P x - (ε⁻¹ * χ x * ρ x) • x.p
    let A := fun x => gradP (fun z => a z.2) (0, x)
    let B := fun x => gradP (fun z => b z.2) (0, x)
    (∀ x, D x = generator U γ ε (fun z => a z.2) (0, x) + E x +
      momentumDivergence (fun z => F z.2) (0, x)) →
    (∀ x, DStar x = adjOp U γ ε (fun z => b z.2) (0, x) + EStar x -
      momentumDivergence (fun z => FStar z.2) (0, x)) →
    (∫ x, χ x * (D x * b x - a x * DStar x) ∂gibbs U ε) =
      (∫ x, χ x * (E x * b x - a x * EStar x) ∂gibbs U ε) -
        (∫ x, a x * b x * hamiltonianTransport U (fun z => χ z.2) (0, x)
          ∂gibbs U ε) -
        γ * ε * (∫ x, inner ℝ (b x • A x - a x • B x) (P x)
          ∂gibbs U ε) -
        (∫ x in K, inner ℝ (F x) ((χ x * ρ x) • B x + b x • W x) ∂volume) -
        (∫ x in K, inner ℝ (FStar x) ((χ x * ρ x) • A x + a x • W x) ∂volume) := by
  classical
  intro K₀ F₀ FStar₀ ρ₀ P₀ W₀ A₀ B₀ hD hDStar
  let K : Set (Phase d) := tsupport χ
  let F : Phase d → Pos d := fun x =>
    forceCommutator U φ δ (fun z => w z.2) 0 x
  let FStar : Phase d → Pos d := fun x =>
    forceCommutator U φ δ (fun z => wStar z.2) 0 x
  let ρ : Phase d → ℝ := gibbsDensity U ε
  let P : Phase d → Pos d := fun x => gradP (fun z => χ z.2) (0, x)
  let W : Phase d → Pos d := fun x => ρ x • P x - (ε⁻¹ * χ x * ρ x) • x.p
  let A : Phase d → Pos d := fun x => gradP (fun z => a z.2) (0, x)
  let B : Phase d → Pos d := fun x => gradP (fun z => b z.2) (0, x)
  let G : Phase d → ℝ := fun x => generator U γ ε (fun z => a z.2) (0, x)
  let GStar : Phase d → ℝ := fun x => adjOp U γ ε (fun z => b z.2) (0, x)
  let divF : Phase d → ℝ := fun x => momentumDivergence (fun z => F z.2) (0, x)
  let divFStar : Phase d → ℝ := fun x => momentumDivergence (fun z => FStar z.2) (0, x)
  let src : Phase d → ℝ := fun x => χ x * (E x * b x - a x * EStar x)
  let op : Phase d → ℝ := fun x => χ x * (G x * b x - a x * GStar x)
  let force : Phase d → ℝ := fun x => χ x * b x * divF x
  let forceStar : Phase d → ℝ := fun x => χ x * a x * divFStar x
  have hK : IsCompact K := by simpa [K] using hχ.2.isCompact
  have hsrc : Integrable src (gibbs U ε) := by
    have h1 := dualityCutoffSourcePairingIntegrable U ε hε hLip χ b E hχ hb hE
    have h2 := dualityCutoffSourcePairingIntegrable U ε hε hLip χ a EStar hχ ha hEStar
    have h2' : Integrable (fun x => χ x * (a x * EStar x)) (gibbs U ε) :=
      h2.congr (Filter.Eventually.of_forall fun x => by ring)
    have heq : src = (fun x => χ x * (E x * b x)) -
        (fun x => χ x * (a x * EStar x)) := by
      funext x
      dsimp [src]
      ring
    rw [heq]
    exact h1.sub h2'
  have hop : Integrable op (gibbs U ε) := by
    have h := dualityCutoffMollifiedSliceOperatorIntegrable U γ ε hLip χ a b hχ ha hb
    have heq : op = (fun x => χ x *
        (GKEK.generator U γ ε (fun z => a z.2) (0, x) * b x -
          a x * GKEK.adjOp U γ ε (fun z => b z.2) (0, x))) := by
      funext x
      rfl
    rw [heq]
    exact h
  have hforcePairing :=
    dualityCutoffForceSlicePairing U ε hε hLip φ hφ δ χ b w hχ hb hw
  have hforceStarPairing :=
    dualityCutoffForceSlicePairing U ε hε hLip φ hφ δ χ a wStar hχ ha hwStar
  have hforce : Integrable force (gibbs U ε) := by
    simpa [force, divF, F] using hforcePairing.1
  have hforceStar : Integrable forceStar (gibbs U ε) := by
    simpa [forceStar, divFStar, FStar] using hforceStarPairing.1
  have hpoint (x : Phase d) :
      χ x * (D x * b x - a x * DStar x) =
        src x + (op x + (force x + forceStar x)) := by
    rw [hD x, hDStar x]
    dsimp [src, op, force, forceStar, G, GStar, divF, divFStar]
    ring
  have hRhs : Integrable (fun x => src x + (op x + (force x + forceStar x)))
      (gibbs U ε) := hsrc.add (hop.add (hforce.add hforceStar))
  have hLhs : Integrable (fun x => χ x * (D x * b x - a x * DStar x))
      (gibbs U ε) :=
    hRhs.congr (Filter.Eventually.of_forall fun x => (hpoint x).symm)
  have hsplit :
      (∫ x, χ x * (D x * b x - a x * DStar x) ∂gibbs U ε) =
        (∫ x, src x ∂gibbs U ε) +
          ((∫ x, op x ∂gibbs U ε) +
            ((∫ x, force x ∂gibbs U ε) + (∫ x, forceStar x ∂gibbs U ε))) := by
    calc
      _ = ∫ x, src x + (op x + (force x + forceStar x)) ∂gibbs U ε := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hpoint
      _ = (∫ x, src x ∂gibbs U ε) +
          (∫ x, op x + (force x + forceStar x) ∂gibbs U ε) :=
        integral_add hsrc (hop.add (hforce.add hforceStar))
      _ = (∫ x, src x ∂gibbs U ε) +
          ((∫ x, op x ∂gibbs U ε) +
            ∫ x, force x + forceStar x ∂gibbs U ε) := by
        congr 1
        exact integral_add hop (hforce.add hforceStar)
      _ = (∫ x, src x ∂gibbs U ε) +
          ((∫ x, op x ∂gibbs U ε) +
            ((∫ x, force x ∂gibbs U ε) + ∫ x, forceStar x ∂gibbs U ε)) := by
        congr 2
        exact integral_add hforce hforceStar
  have hlocal := localPairing_smoothWeightedIdentity U γ ε hγ hε hLip χ a b hχ ha hb
  have hopNeg :
      (∫ x, χ x * ((-G x) * b x - a x * (-GStar x)) ∂gibbs U ε) =
        -(∫ x, op x ∂gibbs U ε) := by
    calc
      _ = ∫ x, -(op x) ∂gibbs U ε := by
        apply integral_congr_ae
        filter_upwards with x
        dsimp [op, G, GStar]
        ring
      _ = _ := by rw [integral_neg]
  have hopFormula :
      (∫ x, op x ∂gibbs U ε) =
        -(∫ x, a x * b x * hamiltonianTransport U (fun z => χ z.2) (0, x)
          ∂gibbs U ε) -
          γ * ε * (∫ x, inner ℝ (b x • A x - a x • B x) (P x)
            ∂gibbs U ε) := by
    rw [hopNeg] at hlocal
    dsimp [G, GStar, A, B, P] at hlocal ⊢
    linarith
  have hforceFormula :
      (∫ x, force x ∂gibbs U ε) =
        -(∫ x in K, inner ℝ (F x)
          ((χ x * ρ x) • B x + b x • W x) ∂volume) := by
    simpa [force, divF, F, K, ρ, B, W, P] using hforcePairing.2
  have hforceStarFormula :
      (∫ x, forceStar x ∂gibbs U ε) =
        -(∫ x in K, inner ℝ (FStar x)
          ((χ x * ρ x) • A x + a x • W x) ∂volume) := by
    simpa [forceStar, divFStar, FStar, K, ρ, A, W, P] using hforceStarPairing.2
  rw [hsplit, hopFormula, hforceFormula, hforceStarFormula]
  ring

end GKEK.Internal.Cauchy

end
