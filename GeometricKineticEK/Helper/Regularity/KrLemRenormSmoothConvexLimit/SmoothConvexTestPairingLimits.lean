/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrLemRenormSmoothConvexLimit.KineticTestDerivativeSupports
public import GeometricKineticEK.Helper.Regularity.KrLemRenormSmoothConvexLimit.InnerL1Limit
public import GeometricKineticEK.Helper.Regularity.KrLemRenormSmoothConvexLimit.BoundedWeightIntegralLimit
public import GeometricKineticEK.Foundations.MomentumSobolev

/-! # Limits of the smooth convex test pairings -/

@[expose] public section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

namespace GKEK.Internal.Regularity

local instance instRegRenormSmoothConvexTestPairingHolderTwoTwoOne :
    ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 :=
  ⟨by simpa using ENNReal.inv_two_add_inv_two⟩

private theorem renormSmoothConvexCompactContinuousMemLp
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {E : Type*} [NormedAddCommGroup E]
    {f : X → E}
    (hf : Continuous f) (hfc : HasCompactSupport f) : MemLp f 2 μ := by
  exact (hf.memLp_top_of_hasCompactSupport hfc μ).mono_exponent (by norm_num)

private theorem renormSmoothConvexHasCompactSupportOfTSupportSubset
    {X E F : Type*} [TopologicalSpace X] [R1Space X] [Zero E] [Zero F]
    {f : X → E} {g : X → F}
    (hf : HasCompactSupport f) (hfg : tsupport g ⊆ tsupport f) : HasCompactSupport g := by
  apply HasCompactSupport.of_support_subset_isCompact hf
  apply Function.support_subset_iff'.mpr
  intro x hx
  by_contra hzero
  exact hx (hfg (subset_tsupport _ (by simpa [Function.mem_support] using hzero)))

private theorem renormSmoothConvexInnerMemLpOne
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure X} {f g : X → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    MemLp (fun x => inner ℝ (f x) (g x)) 1 μ := by
  apply MemLp.of_bilin (r := 1) (inner ℝ) 1 hf hg continuous_inner
  exact Eventually.of_forall fun x => by
    simpa using nnNorm_inner_le_nnNorm (𝕜 := ℝ) (f x) (g x)

private theorem renormSmoothConvexRealNormLeOfAbsLe {x C : ℝ} (hC : 0 ≤ C)
    (h : |x| ≤ C) : ‖x‖₊ ≤ ⟨C, hC⟩ := by
  apply NNReal.coe_le_coe.mp
  change ‖x‖ ≤ C
  simpa [Real.norm_eq_abs] using h

/-- The smooth convex limit step in the proof of the renormalization lemma, Lemma `renorm`. For a
smooth compact test, all four pairings in the smooth convex approximation converge to their stated
limits. -/
theorem smooth_convex_test_pairing_limits {d : ℕ} {V : Set (ℝ × GKEK.Phase d)}
    [IsFiniteMeasure (volume.restrict V)] {φ : ℝ × GKEK.Phase d → ℝ}
    (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 2 β)
    (hb₁ : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ x, |deriv β x| ≤ C₁)
    (hb₂ : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ x, |deriv (deriv β) x| ≤ C₂)
    {u R : ℕ → ℝ × GKEK.Phase d → ℝ} {F g : ℕ → ℝ × GKEK.Phase d → GKEK.Pos d}
    {f R₀ : ℝ × GKEK.Phase d → ℝ} {F₀ g₀ : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hmem : ∀ n, MemLp (u n) 2 (volume.restrict V) ∧
      MemLp (F n) 2 (volume.restrict V) ∧ MemLp (g n) 2 (volume.restrict V) ∧
      MemLp (R n) 2 (volume.restrict V))
    (hmem₀ : MemLp f 2 (volume.restrict V) ∧ MemLp F₀ 2 (volume.restrict V) ∧
      MemLp g₀ 2 (volume.restrict V) ∧ MemLp R₀ 2 (volume.restrict V))
    (huLim : Tendsto (fun n => eLpNorm (u n - f) 2 (volume.restrict V)) atTop (𝓝 0))
    (hFLim : Tendsto (fun n => eLpNorm (F n - F₀) 2 (volume.restrict V)) atTop (𝓝 0))
    (hgLim : Tendsto (fun n => eLpNorm (g n - g₀) 2 (volume.restrict V)) atTop (𝓝 0))
    (hRLim : Tendsto (fun n => eLpNorm (R n - R₀) 2 (volume.restrict V)) atTop (𝓝 0))
    (huAe : ∀ᵐ z ∂volume.restrict V, Tendsto (fun n => u n z) atTop (𝓝 (f z))) :
    Tendsto (fun n => ∫ z in V, β (u n z) * GKEK.kineticTransport φ z ∂volume)
      atTop (𝓝 (∫ z in V, β (f z) * GKEK.kineticTransport φ z ∂volume)) ∧
    Tendsto (fun n => ∫ z in V,
      inner ℝ (deriv β (u n z) • F n z) (GKEK.gradP φ z) ∂volume)
      atTop (𝓝 (∫ z in V,
        inner ℝ (deriv β (f z) • F₀ z) (GKEK.gradP φ z) ∂volume)) ∧
    Tendsto (fun n => ∫ z in V, (deriv β (u n z) * R n z) * φ z ∂volume)
      atTop (𝓝 (∫ z in V, (deriv β (f z) * R₀ z) * φ z ∂volume)) ∧
    Tendsto (fun n => ∫ z in V,
      (deriv (deriv β) (u n z) * inner ℝ (F n z) (g n z)) * φ z ∂volume)
      atTop (𝓝 (∫ z in V,
        (deriv (deriv β) (f z) * inner ℝ (F₀ z) (g₀ z)) * φ z ∂volume)) := by
  obtain ⟨C₁, hC₁, hC₁bound⟩ := hb₁
  obtain ⟨C₂, hC₂, hC₂bound⟩ := hb₂
  let K₁ : ℝ≥0 := ⟨C₁, hC₁⟩
  let K₂ : ℝ≥0 := ⟨C₂, hC₂⟩
  let μ : Measure (ℝ × GKEK.Phase d) := volume.restrict V
  let Tφ : ℝ × GKEK.Phase d → ℝ := GKEK.kineticTransport φ
  let Pφ : ℝ × GKEK.Phase d → GKEK.Pos d := GKEK.gradP φ
  have hderiv := GKEK.Internal.Regularity.kinetic_test_derivative_supports hφ.1
  have hTcompact : HasCompactSupport Tφ := by
    apply renormSmoothConvexHasCompactSupportOfTSupportSubset hφ.2
    exact hderiv.1.2
  have hPcompact : HasCompactSupport Pφ := by
    apply renormSmoothConvexHasCompactSupportOfTSupportSubset hφ.2
    exact hderiv.2.2
  have hφmem : MemLp φ 2 μ := by
    exact renormSmoothConvexCompactContinuousMemLp hφ.1.continuous hφ.2
  have hTmem : MemLp Tφ 2 μ := by
    exact renormSmoothConvexCompactContinuousMemLp hderiv.1.1 hTcompact
  have hPmem : MemLp Pφ 2 μ := by
    exact renormSmoothConvexCompactContinuousMemLp hderiv.2.1 hPcompact
  have hβLip : LipschitzWith K₁ β := by
    apply lipschitzWith_of_nnNorm_deriv_le (hβ.differentiable (by norm_num))
    intro x
    exact renormSmoothConvexRealNormLeOfAbsLe hC₁ (hC₁bound x)
  let β₀ : ℝ → ℝ := fun x => β x - β 0
  have hβ₀Lip : LipschitzWith K₁ β₀ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [β₀, dist_eq_norm, sub_sub_sub_cancel_right] using hβLip.dist_le_mul x y
  have hβ₀zero : β₀ 0 = 0 := by simp [β₀]
  have hβnmem : ∀ n, MemLp (fun z => β (u n z)) 2 μ := by
    intro n
    have hshift : MemLp (fun z => β₀ (u n z)) 2 μ :=
      hβ₀Lip.comp_memLp hβ₀zero (hmem n).1
    have hconst : MemLp (fun _ : ℝ × GKEK.Phase d => β 0) 2 μ := memLp_const (β 0)
    convert hshift.add hconst using 1
    ext z
    simp [β₀]
  have hβ₀mem : MemLp (fun z => β (f z)) 2 μ := by
    have hshift : MemLp (fun z => β₀ (f z)) 2 μ := hβ₀Lip.comp_memLp hβ₀zero hmem₀.1
    have hconst : MemLp (fun _ : ℝ × GKEK.Phase d => β 0) 2 μ := memLp_const (β 0)
    convert hshift.add hconst using 1
    ext z
    simp [β₀]
  have hβdiff : Tendsto
      (fun n => eLpNorm (fun z => β (u n z) - β (f z)) 2 μ) atTop (𝓝 0) := by
    have hbound (n : ℕ) : eLpNorm (fun z => β (u n z) - β (f z)) 2 μ ≤
        K₁ • eLpNorm (u n - f) 2 μ := by
      apply eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
        ((hβnmem n).sub hβ₀mem).aestronglyMeasurable
      · exact Eventually.of_forall fun z => by
          have hdist := hβLip.dist_le_mul (u n z) (f z)
          have hdist' : ‖β (u n z) - β (f z)‖ ≤
              (K₁ : ℝ) * ‖u n z - f z‖ := by
            simpa [dist_eq_norm] using hdist
          exact_mod_cast hdist'
    have hmajor : Tendsto (fun n => K₁ • eLpNorm (u n - f) 2 μ) atTop (𝓝 0) := by
      simpa [ENNReal.smul_def] using
        (ENNReal.Tendsto.const_mul huLim (Or.inr (show (K₁ : ℝ≥0∞) ≠ ∞ by simp)))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmajor
      (Eventually.of_forall fun n => (zero_le : (0 : ℝ≥0∞) ≤
        eLpNorm (fun z => β (u n z) - β (f z)) 2 μ))
    exact Filter.Eventually.of_forall hbound
  have hβ'cont : Continuous (deriv β) := hβ.continuous_deriv (by norm_num)
  have hβ''smooth : ContDiff ℝ 1 (deriv β) := by
    simpa using hβ.deriv'
  have hβ''cont : Continuous (deriv (deriv β)) :=
    hβ''smooth.continuous_deriv (by norm_num)
  have hβ'meas (n : ℕ) : AEStronglyMeasurable (fun z => deriv β (u n z)) μ :=
    hβ'cont.comp_aestronglyMeasurable (hmem n).1.aestronglyMeasurable
  have hβ''meas (n : ℕ) : AEStronglyMeasurable
      (fun z => deriv (deriv β) (u n z)) μ :=
    hβ''cont.comp_aestronglyMeasurable (hmem n).1.aestronglyMeasurable
  have hβ'bound (n : ℕ) : ∀ᵐ z ∂μ, ‖deriv β (u n z)‖₊ ≤ K₁ := by
    filter_upwards with z
    exact renormSmoothConvexRealNormLeOfAbsLe hC₁ (hC₁bound (u n z))
  have hβ''bound (n : ℕ) : ∀ᵐ z ∂μ,
      ‖deriv (deriv β) (u n z)‖₊ ≤ K₂ := by
    filter_upwards with z
    exact renormSmoothConvexRealNormLeOfAbsLe hC₂ (hC₂bound (u n z))
  have hβ'lim : ∀ᵐ z ∂μ,
      Tendsto (fun n => deriv β (u n z)) atTop (𝓝 (deriv β (f z))) := by
    filter_upwards [huAe] with z hz
    exact hβ'cont.continuousAt.tendsto.comp hz
  have hβ''lim : ∀ᵐ z ∂μ,
      Tendsto (fun n => deriv (deriv β) (u n z)) atTop
        (𝓝 (deriv (deriv β) (f z))) := by
    filter_upwards [huAe] with z hz
    exact hβ''cont.continuousAt.tendsto.comp hz
  have hpair₁ : ∀ n, MemLp
      (fun z => inner ℝ (β (u n z)) (Tφ z)) 1 μ := by
    intro n
    exact renormSmoothConvexInnerMemLpOne (hβnmem n) hTmem
  have hpair₀₁ : MemLp (fun z => inner ℝ (β (f z)) (Tφ z)) 1 μ :=
    renormSmoothConvexInnerMemLpOne hβ₀mem hTmem
  have hpair₁lim := GKEK.Internal.Regularity.tendsto_eLpNorm_one_inner_of_tendsto_eLpNorm_two
    hβnmem (fun _ => hTmem) hβ₀mem hTmem hβdiff
    (by simp)
  have hpair₂ : ∀ n, MemLp (fun z => inner ℝ (F n z) (Pφ z)) 1 μ := by
    intro n
    exact renormSmoothConvexInnerMemLpOne (hmem n).2.1 hPmem
  have hpair₀₂ : MemLp (fun z => inner ℝ (F₀ z) (Pφ z)) 1 μ :=
    renormSmoothConvexInnerMemLpOne hmem₀.2.1 hPmem
  have hpair₂lim := GKEK.Internal.Regularity.tendsto_eLpNorm_one_inner_of_tendsto_eLpNorm_two
    (fun n => (hmem n).2.1) (fun _ => hPmem) hmem₀.2.1 hPmem hFLim
    (by simp)
  have hpair₃ : ∀ n, MemLp (fun z => inner ℝ (R n z) (φ z)) 1 μ := by
    intro n
    exact renormSmoothConvexInnerMemLpOne (hmem n).2.2.2 hφmem
  have hpair₀₃ : MemLp (fun z => inner ℝ (R₀ z) (φ z)) 1 μ :=
    renormSmoothConvexInnerMemLpOne hmem₀.2.2.2 hφmem
  have hpair₃lim := GKEK.Internal.Regularity.tendsto_eLpNorm_one_inner_of_tendsto_eLpNorm_two
    (fun n => (hmem n).2.2.2) (fun _ => hφmem) hmem₀.2.2.2 hφmem hRLim
    (by simp)
  have hpair₄ : ∀ n, MemLp (fun z => inner ℝ (F n z) (g n z)) 1 μ := by
    intro n
    exact renormSmoothConvexInnerMemLpOne (hmem n).2.1 (hmem n).2.2.1
  have hpair₀₄ : MemLp (fun z => inner ℝ (F₀ z) (g₀ z)) 1 μ :=
    renormSmoothConvexInnerMemLpOne hmem₀.2.1 hmem₀.2.2.1
  have hpair₄lim := GKEK.Internal.Regularity.tendsto_eLpNorm_one_inner_of_tendsto_eLpNorm_two
    (fun n => (hmem n).2.1) (fun n => (hmem n).2.2.1) hmem₀.2.1 hmem₀.2.2.1 hFLim hgLim
  obtain ⟨Cφ, hφbound⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2
  have hCφ : 0 ≤ Cφ := (norm_nonneg (φ 0)).trans (hφbound 0)
  let Kφ : ℝ≥0 := ⟨Cφ, hCφ⟩
  have hφbound' (z : ℝ × GKEK.Phase d) : ‖φ z‖₊ ≤ Kφ := by
    exact renormSmoothConvexRealNormLeOfAbsLe hCφ (by
      simpa [Real.norm_eq_abs] using hφbound z)
  let K₄ : ℝ≥0 := K₂ * Kφ
  let c₁ : ℕ → ℝ × GKEK.Phase d → ℝ := fun _ _ => 1
  let c₂ : ℕ → ℝ × GKEK.Phase d → ℝ := fun n z => deriv β (u n z)
  let c₃ : ℕ → ℝ × GKEK.Phase d → ℝ := fun n z => deriv β (u n z)
  let c₄ : ℕ → ℝ × GKEK.Phase d → ℝ := fun n z => deriv (deriv β) (u n z) * φ z
  have hc₁ : ∀ n, AEStronglyMeasurable (c₁ n) μ := by
    intro n
    exact aestronglyMeasurable_const
  have hc₂ : ∀ n, AEStronglyMeasurable (c₂ n) μ := by
    intro n
    exact hβ'meas n
  have hc₃ : ∀ n, AEStronglyMeasurable (c₃ n) μ := hc₂
  have hc₄ : ∀ n, AEStronglyMeasurable (c₄ n) μ := by
    intro n
    exact (hβ''meas n).mul hφ.1.continuous.aestronglyMeasurable
  have hbound₁ : ∀ n, ∀ᵐ z ∂μ, ‖c₁ n z‖₊ ≤ 1 := by
    intro n
    filter_upwards with z
    simp [c₁]
  have hbound₂ : ∀ n, ∀ᵐ z ∂μ, ‖c₂ n z‖₊ ≤ K₁ := by
    intro n
    simpa [c₂] using hβ'bound n
  have hbound₃ : ∀ n, ∀ᵐ z ∂μ, ‖c₃ n z‖₊ ≤ K₁ := hbound₂
  have hbound₄ : ∀ n, ∀ᵐ z ∂μ, ‖c₄ n z‖₊ ≤ K₄ := by
    intro n
    filter_upwards [hβ''bound n] with z hz
    calc
      ‖c₄ n z‖₊ = ‖deriv (deriv β) (u n z)‖₊ * ‖φ z‖₊ := by simp [c₄]
      _ ≤ K₂ * Kφ := mul_le_mul hz (hφbound' z) (by positivity) (by positivity)
      _ = K₄ := rfl
  have hc₁lim : ∀ᵐ z ∂μ, Tendsto (fun n => c₁ n z) atTop (𝓝 (1 : ℝ)) := by
    filter_upwards with z
    simp [c₁]
  have hc₂lim : ∀ᵐ z ∂μ,
      Tendsto (fun n => c₂ n z) atTop (𝓝 (deriv β (f z))) := by
    simpa [c₂] using hβ'lim
  have hc₃lim : ∀ᵐ z ∂μ,
      Tendsto (fun n => c₃ n z) atTop (𝓝 (deriv β (f z))) := hc₂lim
  have hc₄lim : ∀ᵐ z ∂μ,
      Tendsto (fun n => c₄ n z) atTop
        (𝓝 (deriv (deriv β) (f z) * φ z)) := by
    filter_upwards [hβ''lim] with z hz
    simpa [c₄] using hz.mul_const (φ z)
  have hv₁ : ∀ n, Integrable (fun z => inner ℝ (β (u n z)) (Tφ z)) μ :=
    fun n => memLp_one_iff_integrable.mp (hpair₁ n)
  have hv₀₁ : Integrable (fun z => inner ℝ (β (f z)) (Tφ z)) μ :=
    memLp_one_iff_integrable.mp hpair₀₁
  have hv₂ : ∀ n, Integrable (fun z => inner ℝ (F n z) (Pφ z)) μ :=
    fun n => memLp_one_iff_integrable.mp (hpair₂ n)
  have hv₀₂ : Integrable (fun z => inner ℝ (F₀ z) (Pφ z)) μ :=
    memLp_one_iff_integrable.mp hpair₀₂
  have hv₃ : ∀ n, Integrable (fun z => inner ℝ (R n z) (φ z)) μ :=
    fun n => memLp_one_iff_integrable.mp (hpair₃ n)
  have hv₀₃ : Integrable (fun z => inner ℝ (R₀ z) (φ z)) μ :=
    memLp_one_iff_integrable.mp hpair₀₃
  have hv₄ : ∀ n, Integrable (fun z => inner ℝ (F n z) (g n z)) μ :=
    fun n => memLp_one_iff_integrable.mp (hpair₄ n)
  have hv₀₄ : Integrable (fun z => inner ℝ (F₀ z) (g₀ z)) μ :=
    memLp_one_iff_integrable.mp hpair₀₄
  have hlimit₁ := GKEK.Internal.Regularity.tendsto_integral_mul_of_bounded_ae_of_tendsto_eLpNorm_one
    hc₁ hbound₁ hc₁lim hv₁ hv₀₁ hpair₁lim
  have hlimit₂ := GKEK.Internal.Regularity.tendsto_integral_mul_of_bounded_ae_of_tendsto_eLpNorm_one
    hc₂ hbound₂ hc₂lim hv₂ hv₀₂ hpair₂lim
  have hlimit₃ := GKEK.Internal.Regularity.tendsto_integral_mul_of_bounded_ae_of_tendsto_eLpNorm_one
    hc₃ hbound₃ hc₃lim hv₃ hv₀₃ hpair₃lim
  have hlimit₄ := GKEK.Internal.Regularity.tendsto_integral_mul_of_bounded_ae_of_tendsto_eLpNorm_one
    hc₄ hbound₄ hc₄lim hv₄ hv₀₄ hpair₄lim
  have hpairing₁ (n : ℕ) :
      (∫ z in V, β (u n z) * GKEK.kineticTransport φ z ∂volume) =
        ∫ z in V, c₁ n z * inner ℝ (β (u n z)) (Tφ z) ∂volume := by
    apply integral_congr_ae
    filter_upwards with z
    simp [c₁, Tφ]
    ring
  have hpairing₀₁ :
      (∫ z in V, β (f z) * GKEK.kineticTransport φ z ∂volume) =
        ∫ z in V, 1 * inner ℝ (β (f z)) (Tφ z) ∂volume := by
    apply integral_congr_ae
    filter_upwards with z
    simp [Tφ]
    ring
  have hlimit₁' : Tendsto
      (fun n => ∫ z in V, β (u n z) * GKEK.kineticTransport φ z ∂volume) atTop
      (𝓝 (∫ z in V, β (f z) * GKEK.kineticTransport φ z ∂volume)) := by
    convert hlimit₁ using 1
    · funext n
      exact hpairing₁ n
    · exact congrArg (fun x : ℝ => 𝓝 x) hpairing₀₁
  have hpairing₃ (n : ℕ) :
      (∫ z in V, (deriv β (u n z) * R n z) * φ z ∂volume) =
        ∫ z in V, c₃ n z * inner ℝ (R n z) (φ z) ∂volume := by
    apply integral_congr_ae
    filter_upwards with z
    simp [c₃]
    ring
  have hpairing₀₃ :
      (∫ z in V, (deriv β (f z) * R₀ z) * φ z ∂volume) =
        ∫ z in V, deriv β (f z) * inner ℝ (R₀ z) (φ z) ∂volume := by
    apply integral_congr_ae
    filter_upwards with z
    simp
    ring
  have hlimit₃' : Tendsto
      (fun n => ∫ z in V, (deriv β (u n z) * R n z) * φ z ∂volume) atTop
      (𝓝 (∫ z in V, (deriv β (f z) * R₀ z) * φ z ∂volume)) := by
    convert hlimit₃ using 1
    · funext n
      exact hpairing₃ n
    · exact congrArg (fun x : ℝ => 𝓝 x) hpairing₀₃
  constructor
  · exact hlimit₁'
  constructor
  · simpa [μ, c₂, real_inner_smul_left] using hlimit₂
  constructor
  · exact hlimit₃'
  · simpa [μ, c₄, mul_assoc, mul_comm, mul_left_comm] using hlimit₄

end GKEK.Internal.Regularity

end
