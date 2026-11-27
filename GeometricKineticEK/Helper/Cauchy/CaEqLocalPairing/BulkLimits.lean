/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqLocalPairing.BilinearLimit
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyGradientOnCompact
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyCutoff.PhaseDifferentialData

/-!
# Compactly supported bulk limits for localized stationary duality
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace GKEK.Internal.Cauchy

private theorem localPairingBulk_existsNormBoundOnCompact {α β : Type*}
    [TopologicalSpace α] [T2Space α] [NormedAddCommGroup β] [NormedSpace ℝ β]
    {K : Set α} (hK : IsCompact K) (f : α → β) (hf : Continuous f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨B, hB⟩ := hK.bddAbove_image (f := fun x => ‖f x‖) hf.continuousOn.norm
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro x hx
  have hxf : ‖f x‖ ∈ (fun x => ‖f x‖) '' K := ⟨x, hx, rfl⟩
  exact (hB hxf).trans (le_max_left _ _)

private theorem localPairingBulk_densityContinuous {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U) :
    Continuous (gibbsDensity U ε) := by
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

private theorem localPairingBulk_gibbsIntegral {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U) (f : Phase d → ℝ) :
    (∫ x, f x ∂gibbs U ε) =
      ∫ x, gibbsDensity U ε x * f x ∂volume := by
  let ρ : Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (gibbsDensity U ε x)
  have hρcont : Continuous (gibbsDensity U ε) := localPairingBulk_densityContinuous U ε hLip
  have hρmeas : Measurable ρ := by
    exact hρcont.measurable.ennreal_ofReal
  have hρtop : ∀ᵐ x ∂(volume : Measure (Phase d)), ρ x < (⊤ : ℝ≥0∞) := by
    filter_upwards with x
    exact ENNReal.ofReal_lt_top
  change (∫ x, f x ∂(volume.withDensity ρ)) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀ hρmeas.aemeasurable hρtop]
  apply integral_congr_ae
  filter_upwards with x
  change (ENNReal.ofReal (Real.exp (-ham U x / ε))).toReal * f x =
    Real.exp (-ham U x / ε) * f x
  rw [ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))]

private theorem localPairingBulk_integral_eq_restrict {α : Type*}
    [MeasurableSpace α] (μ : Measure α) (K : Set α) (hK : MeasurableSet K)
    (f : α → ℝ) (hf : ∀ x, x ∉ K → f x = 0) :
    (∫ x, f x ∂μ) = ∫ x, f x ∂(μ.restrict K) := by
  have hindicator : K.indicator f = f := by
    funext x
    by_cases hx : x ∈ K
    · simp [Set.indicator, hx]
    · simp [Set.indicator, hx, hf x hx]
  calc
    (∫ x, f x ∂μ) = ∫ x, K.indicator f x ∂μ := by rw [hindicator]
    _ = ∫ x in K, f x ∂μ := integral_indicator hK
    _ = ∫ x, f x ∂(μ.restrict K) := rfl

private theorem localPairingBulk_memLpTopRestrict {α β : Type*}
    [MeasurableSpace α] [TopologicalSpace α] [T2Space α] [OpensMeasurableSpace α]
    [NormedAddCommGroup β] [NormedSpace ℝ β] [MeasurableSpace β] [BorelSpace β]
    [SecondCountableTopology β]
    (μ : Measure α) (K : Set α) (hK : IsCompact K) (f : α → β)
    (hf : Measurable f) (C : ℝ) (hbound : ∀ x ∈ K, ‖f x‖ ≤ C) :
    MemLp f ∞ (μ.restrict K) := by
  have hfμ : AEStronglyMeasurable f μ := hf.aestronglyMeasurable
  have hfRestrict : AEStronglyMeasurable f (μ.restrict K) :=
    hfμ.mono_measure Measure.restrict_le_self
  apply memLp_top_of_bound (μ := μ.restrict K) (f := f) hfRestrict C
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  exact hbound x hx

private theorem localPairingBulk_gibbsIntegralOnSupport {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U)
    (K : Set (Phase d)) (hK : IsCompact K) (f : Phase d → ℝ)
    (hf : ∀ x, x ∉ K → f x = 0) :
    (∫ x, f x ∂gibbs U ε) =
      ∫ x, gibbsDensity U ε x * f x ∂(volume.restrict K) := by
  rw [localPairingBulk_gibbsIntegral U ε hLip]
  exact localPairingBulk_integral_eq_restrict volume K hK.measurableSet
    (fun x => gibbsDensity U ε x * f x) (by
      intro x hx
      simp [hf x hx])

private theorem localPairingBulk_hamiltonianTransportData {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U) (K : Set (Phase d))
    (hK : IsCompact K) (χ : Phase d → ℝ) (hχ : IsPhaseTest χ) :
    Measurable (fun x => hamiltonianTransport U (fun z => χ z.2) (0, x)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K,
        ‖hamiltonianTransport U (fun z => χ z.2) (0, x)‖ ≤ C := by
  let Q : Phase d → Pos d := fun x => gradQ (fun z => χ z.2) (0, x)
  let P : Phase d → Pos d := fun x => gradP (fun z => χ z.2) (0, x)
  obtain ⟨⟨hQ, hQsupport⟩, ⟨hP, hPsupport⟩, _⟩ :=
    kineticCauchyPhaseDifferentialData χ hχ
  have hp : Continuous (fun x : Phase d => x.p) :=
    WithLp.continuous_snd 2 (Pos d) (Pos d)
  have hq : Continuous (fun x : Phase d => x.q) :=
    WithLp.continuous_fst 2 (Pos d) (Pos d)
  have hgrad := forceEnergyGradientOnCompact U Set.univ isOpen_univ
    (hLip.locallyLipschitzOn (s := Set.univ)) (Phase.q '' K)
    (hK.image hq) (by intro x hx; exact Set.mem_univ _)
  obtain ⟨Bm, hBm, hpbound⟩ :=
    localPairingBulk_existsNormBoundOnCompact hK (fun x : Phase d => x.p) hp
  obtain ⟨Bq, hBq, hQbound⟩ := localPairingBulk_existsNormBoundOnCompact hK Q hQ
  obtain ⟨Bp, hBp, hPbound⟩ := localPairingBulk_existsNormBoundOnCompact hK P hP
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

private def localPairingBulkScalarCoefficient :
    ℝ →L[ℝ] ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.mul ℝ ℝ)

private def localPairingBulkMomentumCoefficient {d : ℕ} :
    Pos d →L[ℝ] ℝ →L[ℝ] Pos d →L[ℝ] ℝ :=
  ((ContinuousLinearMap.smulRightL ℝ ℝ (Pos d →L[ℝ] ℝ))
    (ContinuousLinearMap.id ℝ ℝ)).comp (innerSL ℝ)

/-- A step in the proof of equation (ca:eq:local-pairing); the compactly supported bulk pairings
converge under the strong local `L²` limits. -/
theorem localPairing_bulkLimits {d : ℕ} (U : Pos d → ℝ) (γ ε : ℝ)
    (_hε : 0 < ε) (hLip : LocallyLipschitz U)
    (χ : Phase d → ℝ) (hχ : IsPhaseTest χ)
    (a b f g : ℕ → Phase d → ℝ) (A B : ℕ → Phase d → Pos d)
    (u w r s : Phase d → ℝ) (G H : Phase d → Pos d)
    (ha : (∀ n, MemLp (a n) 2 (volume.restrict (tsupport χ))) ∧
      MemLp u 2 (volume.restrict (tsupport χ)) ∧
      Tendsto (fun n => eLpNorm (fun x => a n x - u x) 2
        (volume.restrict (tsupport χ))) atTop (𝓝 0))
    (hb : (∀ n, MemLp (b n) 2 (volume.restrict (tsupport χ))) ∧
      MemLp w 2 (volume.restrict (tsupport χ)) ∧
      Tendsto (fun n => eLpNorm (fun x => b n x - w x) 2
        (volume.restrict (tsupport χ))) atTop (𝓝 0))
    (hf : (∀ n, MemLp (f n) 2 (volume.restrict (tsupport χ))) ∧
      MemLp r 2 (volume.restrict (tsupport χ)) ∧
      Tendsto (fun n => eLpNorm (fun x => f n x - r x) 2
        (volume.restrict (tsupport χ))) atTop (𝓝 0))
    (hg : (∀ n, MemLp (g n) 2 (volume.restrict (tsupport χ))) ∧
      MemLp s 2 (volume.restrict (tsupport χ)) ∧
      Tendsto (fun n => eLpNorm (fun x => g n x - s x) 2
        (volume.restrict (tsupport χ))) atTop (𝓝 0))
    (hA : (∀ n, MemLp (A n) 2 (volume.restrict (tsupport χ))) ∧
      MemLp G 2 (volume.restrict (tsupport χ)) ∧
      Tendsto (fun n => eLpNorm (fun x => A n x - G x) 2
        (volume.restrict (tsupport χ))) atTop (𝓝 0))
    (hB : (∀ n, MemLp (B n) 2 (volume.restrict (tsupport χ))) ∧
      MemLp H 2 (volume.restrict (tsupport χ)) ∧
      Tendsto (fun n => eLpNorm (fun x => B n x - H x) 2
        (volume.restrict (tsupport χ))) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, χ x * (f n x * b n x - a n x * g n x)
      ∂gibbs U ε) atTop
      (𝓝 (∫ x, χ x * (r x * w x - u x * s x) ∂gibbs U ε)) ∧
    Tendsto (fun n =>
      (∫ x, a n x * b n x * hamiltonianTransport U (fun z => χ z.2) (0, x)
        ∂gibbs U ε) +
      γ * ε * ∫ x, inner ℝ (b n x • A n x - a n x • B n x)
        (gradP (fun z => χ z.2) (0, x)) ∂gibbs U ε) atTop
      (𝓝 ((∫ x, u x * w x * hamiltonianTransport U (fun z => χ z.2) (0, x)
        ∂gibbs U ε) +
      γ * ε * ∫ x, inner ℝ (w x • G x - u x • H x)
        (gradP (fun z => χ z.2) (0, x)) ∂gibbs U ε)) := by
  let K : Set (Phase d) := tsupport χ
  let μK : Measure (Phase d) := volume.restrict K
  let ρ : Phase d → ℝ := gibbsDensity U ε
  let Q : Phase d → Pos d := fun x => gradQ (fun z => χ z.2) (0, x)
  let P : Phase d → Pos d := fun x => gradP (fun z => χ z.2) (0, x)
  let T : Phase d → ℝ := fun x => hamiltonianTransport U (fun z => χ z.2) (0, x)
  let cχ : Phase d → ℝ := fun x => ρ x * χ x
  let cT : Phase d → ℝ := fun x => ρ x * T x
  let cP : Phase d → Pos d := fun x => ρ x • P x
  let Bχ : Phase d → ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
    fun x => localPairingBulkScalarCoefficient (cχ x)
  let BT : Phase d → ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
    fun x => localPairingBulkScalarCoefficient (cT x)
  let BP : Phase d → ℝ →L[ℝ] Pos d →L[ℝ] ℝ :=
    fun x => localPairingBulkMomentumCoefficient (cP x)
  have hK : IsCompact K := by simpa [K] using hχ.2.isCompact
  have hKmeas : MeasurableSet K := hK.measurableSet
  have hχcont : Continuous χ := hχ.1.continuous
  have hρcont : Continuous ρ := by
    simpa [ρ] using localPairingBulk_densityContinuous U ε hLip
  obtain ⟨⟨hQcont, hQsupport⟩, ⟨hPcont, hPsupport⟩, _⟩ :=
    kineticCauchyPhaseDifferentialData χ hχ
  have hTdata := localPairingBulk_hamiltonianTransportData U hLip K hK χ hχ
  have hTmeas : Measurable T := by simpa [T] using hTdata.1
  obtain ⟨BTbound, hBTbound0, hBTbound⟩ := hTdata.2
  obtain ⟨Bρ, hBρ0, hBρ⟩ :=
    localPairingBulk_existsNormBoundOnCompact hK ρ hρcont
  have hQzero (x : Phase d) (hx : x ∉ K) : Q x = 0 := by
    by_contra hne
    exact hx (hQsupport (Function.mem_support.mpr hne))
  have hPzero (x : Phase d) (hx : x ∉ K) : P x = 0 := by
    by_contra hne
    exact hx (hPsupport (Function.mem_support.mpr hne))
  have hTzero (x : Phase d) (hx : x ∉ K) : T x = 0 := by
    change inner ℝ x.p (Q x) - inner ℝ (gradient U x.q) (P x) = 0
    simp [hQzero x hx, hPzero x hx]
  have hcχzero (x : Phase d) (hx : x ∉ K) : cχ x = 0 := by
    simp [cχ, ρ, (notMem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds]
  have hcTzero (x : Phase d) (hx : x ∉ K) : cT x = 0 := by
    simp [cT, hTzero x hx]
  have hcPzero (x : Phase d) (hx : x ∉ K) : cP x = 0 := by
    simp [cP, hPzero x hx]
  have hcχcont : Continuous cχ := hρcont.mul hχcont
  have hcPcont : Continuous cP := hρcont.smul hPcont
  obtain ⟨Bcχ, _hBcχ0, hBcχ⟩ := localPairingBulk_existsNormBoundOnCompact hK cχ hcχcont
  obtain ⟨BcP, _hBcP0, hBcP⟩ := localPairingBulk_existsNormBoundOnCompact hK cP hcPcont
  have hcTmeas : Measurable cT := by
    exact hρcont.measurable.mul hTmeas
  have hρTbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖cT x‖ ≤ C := by
    refine ⟨Bρ * BTbound, mul_nonneg hBρ0 hBTbound0, ?_⟩
    intro x hx
    change ‖ρ x * T x‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hBρ x hx) (hBTbound x hx) (norm_nonneg _) hBρ0
  obtain ⟨BρT, _hBρT0, hBρT⟩ := hρTbound
  have hBχcont : Continuous Bχ :=
    localPairingBulkScalarCoefficient.continuous.comp hcχcont
  have hBTmeas : Measurable BT :=
    localPairingBulkScalarCoefficient.continuous.measurable.comp hcTmeas
  have hBPcont : Continuous BP :=
    localPairingBulkMomentumCoefficient.continuous.comp hcPcont
  obtain ⟨BBχ, _hBBχ0, hBBχ⟩ :=
    localPairingBulk_existsNormBoundOnCompact hK Bχ hBχcont
  obtain ⟨BBP, _hBBP0, hBBP⟩ :=
    localPairingBulk_existsNormBoundOnCompact hK BP hBPcont
  let J : Set (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) :=
    localPairingBulkScalarCoefficient '' Set.Icc (-BρT) BρT
  have hJcompact : IsCompact J := by
    exact isCompact_Icc.image localPairingBulkScalarCoefficient.continuous
  obtain ⟨BBT, _hBBT0, hBBT⟩ :=
    localPairingBulk_existsNormBoundOnCompact hJcompact (fun x => x) continuous_id
  have hBTbound (x : Phase d) (hx : x ∈ K) : ‖BT x‖ ≤ BBT := by
    apply hBBT (BT x)
    change localPairingBulkScalarCoefficient (cT x) ∈ J
    refine ⟨cT x, ?_, rfl⟩
    have habs : |cT x| ≤ BρT := by
      simpa [Real.norm_eq_abs] using hBρT x hx
    exact (abs_le.mp habs)
  have hBχmem : MemLp Bχ ∞ μK := by
    exact localPairingBulk_memLpTopRestrict volume K hK Bχ hBχcont.measurable BBχ hBBχ
  have hBTmem : MemLp BT ∞ μK := by
    exact localPairingBulk_memLpTopRestrict volume K hK BT hBTmeas BBT hBTbound
  have hBPmem : MemLp BP ∞ μK := by
    exact localPairingBulk_memLpTopRestrict volume K hK BP hBPcont.measurable BBP hBBP
  have hBχeval (x : Phase d) (v w : ℝ) : Bχ x v w = cχ x * (v * w) := by
    simp [Bχ, localPairingBulkScalarCoefficient]
  have hBTeval (x : Phase d) (v w : ℝ) : BT x v w = cT x * (v * w) := by
    simp [BT, localPairingBulkScalarCoefficient]
  have hBPeval (x : Phase d) (v : ℝ) (W : Pos d) :
      BP x v W = v * inner ℝ W (cP x) := by
    simp [BP, localPairingBulkMomentumCoefficient,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, real_inner_comm]
  have hχFB := localPairing_tendsto_integral_bilinear μK Bχ hBχmem f r hf b w hb
  have hχAG := localPairing_tendsto_integral_bilinear μK Bχ hBχmem a u ha g s hg
  have hTAB := localPairing_tendsto_integral_bilinear μK BT hBTmem a u ha b w hb
  have hPBA := localPairing_tendsto_integral_bilinear μK BP hBPmem b w hb A G hA
  have hPAB := localPairing_tendsto_integral_bilinear μK BP hBPmem a u ha B H hB
  have hLeftRewrite (n : ℕ) :
      (∫ x, χ x * (f n x * b n x - a n x * g n x) ∂gibbs U ε) =
        (∫ x, Bχ x (f n x) (b n x) ∂μK) -
          (∫ x, Bχ x (a n x) (g n x) ∂μK) := by
    rw [localPairingBulk_gibbsIntegralOnSupport U ε hLip K hK _ (by
      intro x hx
      have hχx : χ x = 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds
      simp [hχx])]
    calc
      _ = ∫ x, Bχ x (f n x) (b n x) - Bχ x (a n x) (g n x) ∂μK := by
        apply integral_congr_ae
        filter_upwards with x
        rw [hBχeval, hBχeval]
        simp [cχ]
        ring
      _ = _ := integral_sub (hχFB.1 n) (hχAG.1 n)
  have hLeftTargetRewrite :
      (∫ x, χ x * (r x * w x - u x * s x) ∂gibbs U ε) =
        (∫ x, Bχ x (r x) (w x) ∂μK) -
          (∫ x, Bχ x (u x) (s x) ∂μK) := by
    rw [localPairingBulk_gibbsIntegralOnSupport U ε hLip K hK _ (by
      intro x hx
      have hχx : χ x = 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds
      simp [hχx])]
    calc
      _ = ∫ x, Bχ x (r x) (w x) - Bχ x (u x) (s x) ∂μK := by
        apply integral_congr_ae
        filter_upwards with x
        rw [hBχeval, hBχeval]
        simp [cχ]
        ring
      _ = _ := integral_sub hχFB.2.1 hχAG.2.1
  have hTransportRewrite (n : ℕ) :
      (∫ x, a n x * b n x * T x ∂gibbs U ε) =
        ∫ x, BT x (a n x) (b n x) ∂μK := by
    rw [localPairingBulk_gibbsIntegralOnSupport U ε hLip K hK _ (by
      intro x hx
      simp [hTzero x hx])]
    apply integral_congr_ae
    filter_upwards with x
    rw [hBTeval]
    simp [cT]
    ring
  have hTransportTargetRewrite :
      (∫ x, u x * w x * T x ∂gibbs U ε) =
        ∫ x, BT x (u x) (w x) ∂μK := by
    rw [localPairingBulk_gibbsIntegralOnSupport U ε hLip K hK _ (by
      intro x hx
      simp [hTzero x hx])]
    apply integral_congr_ae
    filter_upwards with x
    rw [hBTeval]
    simp [cT]
    ring
  have hMomentumRewrite (n : ℕ) :
      (∫ x, inner ℝ (b n x • A n x - a n x • B n x) (P x)
        ∂gibbs U ε) =
        (∫ x, BP x (b n x) (A n x) ∂μK) -
          (∫ x, BP x (a n x) (B n x) ∂μK) := by
    rw [localPairingBulk_gibbsIntegralOnSupport U ε hLip K hK _ (by
      intro x hx
      simp [hPzero x hx])]
    calc
      _ = ∫ x, BP x (b n x) (A n x) - BP x (a n x) (B n x) ∂μK := by
        apply integral_congr_ae
        filter_upwards with x
        rw [hBPeval, hBPeval]
        simp [cP, inner_sub_left, inner_smul_left, inner_smul_right]
        ring
      _ = _ := integral_sub (hPBA.1 n) (hPAB.1 n)
  have hMomentumTargetRewrite :
      (∫ x, inner ℝ (w x • G x - u x • H x) (P x) ∂gibbs U ε) =
        (∫ x, BP x (w x) (G x) ∂μK) -
          (∫ x, BP x (u x) (H x) ∂μK) := by
    rw [localPairingBulk_gibbsIntegralOnSupport U ε hLip K hK _ (by
      intro x hx
      simp [hPzero x hx])]
    calc
      _ = ∫ x, BP x (w x) (G x) - BP x (u x) (H x) ∂μK := by
        apply integral_congr_ae
        filter_upwards with x
        rw [hBPeval, hBPeval]
        simp [cP, inner_sub_left, inner_smul_left, inner_smul_right]
        ring
      _ = _ := integral_sub hPBA.2.1 hPAB.2.1
  have hLeftConv : Tendsto
      (fun n => (∫ x, Bχ x (f n x) (b n x) ∂μK) -
        (∫ x, Bχ x (a n x) (g n x) ∂μK)) atTop
      (𝓝 ((∫ x, Bχ x (r x) (w x) ∂μK) -
        (∫ x, Bχ x (u x) (s x) ∂μK))) :=
    hχFB.2.2.sub hχAG.2.2
  have hRightConv : Tendsto
      (fun n => (∫ x, BT x (a n x) (b n x) ∂μK) +
        γ * ε * ((∫ x, BP x (b n x) (A n x) ∂μK) -
          (∫ x, BP x (a n x) (B n x) ∂μK))) atTop
      (𝓝 ((∫ x, BT x (u x) (w x) ∂μK) +
        γ * ε * ((∫ x, BP x (w x) (G x) ∂μK) -
          (∫ x, BP x (u x) (H x) ∂μK)))) := by
    exact hTAB.2.2.add (tendsto_const_nhds.mul (hPBA.2.2.sub hPAB.2.2))
  constructor
  · have hseq :
        (fun n => ∫ x, χ x * (f n x * b n x - a n x * g n x) ∂gibbs U ε) =
          (fun n => (∫ x, Bχ x (f n x) (b n x) ∂μK) -
            (∫ x, Bχ x (a n x) (g n x) ∂μK)) := funext hLeftRewrite
    rw [hseq, hLeftTargetRewrite]
    exact hLeftConv
  · have hseq :
        (fun n => (∫ x, a n x * b n x * T x ∂gibbs U ε) +
          γ * ε * ∫ x, inner ℝ (b n x • A n x - a n x • B n x) (P x)
            ∂gibbs U ε) =
          (fun n => (∫ x, BT x (a n x) (b n x) ∂μK) +
            γ * ε * ((∫ x, BP x (b n x) (A n x) ∂μK) -
              (∫ x, BP x (a n x) (B n x) ∂μK))) := by
      funext n
      rw [hTransportRewrite, hMomentumRewrite]
    rw [hseq, hTransportTargetRewrite, hMomentumTargetRewrite]
    exact hRightConv

end GKEK.Internal.Cauchy

end
