/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcEqLocalDelta
public import GeometricKineticEK.Helper.Cauchy.LcLemChainFullSlabConvergence
public import GeometricKineticEK.Helper.Cauchy.LcLemChainL2ForcePairing
public import GeometricKineticEK.Helper.Cauchy.LcEqLocalChain.InitialMollification
public import GeometricKineticEK.Helper.Cauchy.LcEqLocalChain.SlabLimits
public import GeometricKineticEK.Helper.Cauchy.LcEqLocalChain.BetaValuesL1
public import GeometricKineticEK.Helper.Cauchy.LcEqLocalChain.BetaSourceL1
public import GeometricKineticEK.Helper.Cauchy.LcEqLocalChain.DissipationL1
public import GeometricKineticEK.Helper.Cauchy.LcEqLocalChain.IntegralLimit
public import GeometricKineticEK.Helper.Cauchy.LcEqLocalChain.FiberLimit
public import GeometricKineticEK.Helper.Cauchy.LcEqLocalChain.CumulativeLimit
public import GeometricKineticEK.Helper.Cauchy.LcEqLocalChain.ForceL1
public import GeometricKineticEK.Helper.Std.StdApproximateIdentity
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Calculus.BumpFunction.Convolution
public import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-! # Localized initial-value chain rule -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Laplacian NNReal ENNReal Convolution

namespace GKEK.Internal.Cauchy

private theorem lionsLocalChainBetaPrimeLipschitz {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 2 β)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1) :
    LipschitzOnWith 1 (deriv β) Set.univ := by
  have hbound : ∀ x ∈ (Set.univ : Set ℝ),
      ‖deriv (deriv β) x‖₊ ≤ (1 : ℝ≥0) := by
    intro x _
    apply NNReal.coe_le_coe.mp
    change ‖deriv (deriv β) x‖ ≤ 1
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(hβ'' x).1], (hβ'' x).2⟩
  exact Convex.lipschitzOnWith_of_nnNorm_deriv_le
    (fun x _ => hβ.differentiable_deriv_two.differentiableAt)
    hbound convex_univ

private theorem lionsLocalChainBetaPrimeBound {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 2 β) (hβ'0 : deriv β 0 = 0)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1)
    (x : ℝ) : |deriv β x| ≤ |x| := by
  have h := (lionsLocalChainBetaPrimeLipschitz hβ hβ'').dist_le_mul
    x (by simp) 0 (by simp)
  simpa [Real.dist_eq, hβ'0] using h

private theorem lionsLocalChainBetaDifferenceOrdered {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 2 β) (hβ'0 : deriv β 0 = 0)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1)
    {a b : ℝ} (hab : a < b) :
    |β b - β a| ≤ (|a| + |b|) * |b - a| := by
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope β hab
    hβ.continuous.continuousOn
    (hβ.differentiable (by norm_num)).differentiableOn
  have hcabs : |c| ≤ |a| + |b| := by
    apply abs_le.mpr
    constructor <;> nlinarith [hc.1.le, hc.2.le, le_abs_self a, neg_le_abs a,
      le_abs_self b, neg_le_abs b]
  have hdiff : β b - β a = deriv β c * (b - a) := by
    have hs : deriv β c = (β b - β a) / (b - a) := by
      simpa [sub_eq_add_neg] using hslope
    have hne : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
    exact (div_eq_iff hne).mp hs.symm
  calc
    |β b - β a| = |deriv β c| * |b - a| := by rw [hdiff, abs_mul]
    _ ≤ |c| * |b - a| := mul_le_mul_of_nonneg_right
      (lionsLocalChainBetaPrimeBound hβ hβ'0 hβ'' c) (abs_nonneg _)
    _ ≤ (|a| + |b|) * |b - a| :=
      mul_le_mul_of_nonneg_right hcabs (abs_nonneg _)

/-- The localized initial-value chain rule: the normalization `β'(0)=0` and `0≤β''≤1` imply the
local quadratic-difference estimate used to pass the endpoint terms to the limit. -/
theorem lionsLocalChainBetaDifference {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 2 β) (hβ'0 : deriv β 0 = 0)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1)
    (a b : ℝ) :
    |β a - β b| ≤ (|a| + |b|) * |a - b| := by
  rcases lt_trichotomy a b with hab | hab | hba
  · simpa [abs_sub_comm, add_comm] using
      lionsLocalChainBetaDifferenceOrdered hβ hβ'0 hβ'' hab
  · subst b
    simp
  · simpa [abs_sub_comm, add_comm] using
      lionsLocalChainBetaDifferenceOrdered hβ hβ'0 hβ'' hba

private theorem lionsLocalChainPhaseVolumeIsAddHaar {d : ℕ} :
    Measure.IsAddHaarMeasure (volume : Measure (Phase d)) := by
  have hmp : MeasurePreserving (WithLp.toLp 2) (volume.prod volume)
      (volume : Measure (WithLp 2 (Pos d × Pos d))) := by
    change MeasurePreserving (WithLp.toLp 2)
      (volume : Measure (Pos d × Pos d)) volume
    simpa only [← Measure.volume_eq_prod] using
      (WithLp.volume_preserving_toLp (Pos d) (Pos d))
  rw [← hmp.map_eq]
  exact ContinuousLinearEquiv.isAddHaarMeasure_map
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm)
    (volume.prod volume)

set_option linter.style.haveILetI false in
private theorem lionsLocalChainPhaseVolumeIsNegInvariant {d : ℕ} :
    Measure.IsNegInvariant (volume : Measure (Phase d)) := by
  letI instLionsLocalChainHaarForNegInvariant :
      Measure.IsAddHaarMeasure (volume : Measure (Phase d)) :=
    lionsLocalChainPhaseVolumeIsAddHaar
  refine ⟨?_⟩
  change Measure.map Neg.neg (volume : Measure (Phase d)) = volume
  have hmap := Measure.map_addHaar_smul (volume : Measure (Phase d))
    (r := -1) (by norm_num)
  have hfun : (fun x : Phase d => (-1 : ℝ) • x) = Neg.neg := by
    funext x
    simp
  rw [← hfun, hmap]
  simp

private instance instLionsLocalChainPhaseAddHaar {d : ℕ} :
    Measure.IsAddHaarMeasure (volume : Measure (Phase d)) :=
  lionsLocalChainPhaseVolumeIsAddHaar

private instance instLionsLocalChainPhaseNegInvariant {d : ℕ} :
    Measure.IsNegInvariant (volume : Measure (Phase d)) :=
  lionsLocalChainPhaseVolumeIsNegInvariant

private theorem lionsLocalChainPassIdentity
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (L R : ℕ → α → ℝ) (Llim Rlim : α → ℝ)
    (hEq : ∀ n, ∀ᵐ x ∂μ, L n x = R n x)
    (hL : ∀ᵐ x ∂μ, Tendsto (fun n => L n x) atTop (𝓝 (Llim x)))
    (hR : ∀ᵐ x ∂μ, Tendsto (fun n => R n x) atTop (𝓝 (Rlim x))) :
    ∀ᵐ x ∂μ, Llim x = Rlim x := by
  have hEqAll : ∀ᵐ x ∂μ, ∀ n, L n x = R n x := by
    apply ae_all_iff.mpr
    intro n
    exact hEq n
  filter_upwards [hEqAll, hL, hR] with x hx hLx hRx
  have hFun : (fun n => L n x) = fun n => R n x := by
    funext n
    exact hx n
  rw [hFun] at hLx
  exact tendsto_nhds_unique hLx hRx

set_option linter.style.haveILetI false in
private theorem lionsLocalChainCountableAE {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Set ι) (hS : S.Countable) (P : α → ι → Prop)
    (hP : ∀ i ∈ S, ∀ᵐ x ∂μ, P x i) :
    ∀ᵐ x ∂μ, ∀ i ∈ S, P x i := by
  letI instLionsLocalChainCountableSubtype : Countable {i // i ∈ S} := hS.to_subtype
  have hP' : ∀ i : {i // i ∈ S}, ∀ᵐ x ∂μ, P x i.1 := by
    intro i
    exact hP i.1 i.2
  have hAll : ∀ᵐ x ∂μ, ∀ i : {i // i ∈ S}, P x i.1 := ae_all_iff.mpr hP'
  filter_upwards [hAll] with x hx
  intro i hi
  exact hx ⟨i, hi⟩

private theorem lionsLocalChainMollifiedSequence {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (u : ℝ → Phase d → ℝ) (r : ℝ × Phase d → ℝ) (f : Phase d → ℝ)
    (hf : MemLp f 2 (GKEK.gibbs U ε))
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hweak : GKEK.LionsWeakFormR U γ ε T f r u)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : ℕ → {δ : ℝ // 0 < δ})
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (hβ0 : β 0 = 0) (hβ'0 : deriv β 0 = 0)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1)
    (χ : Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ) :
    ∃ v : ℕ → ℝ × Phase d → ℝ,
      (∀ n, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ x,
        v n (t, x) = spacetimePhaseMollify φ (δ n) (Function.uncurry u) t x) ∧
      (∀ n t, ContDiff ℝ ∞ (fun x : Phase d => v n (t, x))) ∧
      (∀ n x, v n (0, x) = phaseMollify φ (δ n) f x) ∧
      ∀ n t, t ∈ Icc 0 T →
        (∫ x, χ x * β (v n (t, x)) ∂GKEK.gibbs U ε) +
            γ * ε * (∫ s in Icc 0 t,
              ∫ x, χ x * deriv (deriv β) (v n (s, x)) *
                ‖GKEK.gradP (v n) (s, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume) =
          (∫ x, χ x * β (phaseMollify φ (δ n) f x) ∂GKEK.gibbs U ε) +
            (∫ s in Icc 0 t,
              ∫ x, β (v n (s, x)) *
                GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
                  ∂GKEK.gibbs U ε ∂volume) +
            (∫ s in Icc 0 t,
              ∫ x, χ x * deriv β (v n (s, x)) *
                (spacetimePhaseMollify φ (δ n) r s x -
                  commutator (Function.uncurry u) .forward γ φ (δ n) s x)
                ∂GKEK.gibbs U ε ∂volume) -
            (∫ s in Icc 0 t,
              ∫ x, inner ℝ
                (forceCommutator U φ (δ n) (Function.uncurry u) s x)
                (GKEK.gradP (fun z => χ z.2 * deriv β (v n z) *
                  GKEK.gibbsDensity U ε z.2) (s, x)) ∂volume ∂volume) := by
  classical
  have hgraph' := hgraph
  obtain ⟨G₀, huMem, _, _⟩ := hgraph
  have huLoc := lionsLocallyIntegrableOn_of_gibbsMemLp U ε T hε hLip
    (Function.uncurry u) huMem
  let hex : ∀ n, ∃ v : ℝ × Phase d → ℝ,
      (∀ᵐ z ∂(volume.restrict (Ioo 0 T ×ˢ Set.univ)),
        v z = spacetimePhaseMollify φ (δ n) (Function.uncurry u) z.1 z.2) ∧
      (∀ t, ContDiff ℝ ∞ (fun x : Phase d => v (t, x))) ∧
      (∀ x, v (0, x) = phaseMollify φ (δ n) f x) ∧
      ∀ t ∈ Icc 0 T,
        (∫ x, χ x * β (v (t, x)) ∂GKEK.gibbs U ε) +
            γ * ε * (∫ s in Icc 0 t,
              ∫ x, χ x * deriv (deriv β) (v (s, x)) *
                ‖GKEK.gradP v (s, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume) =
          (∫ x, χ x * β (phaseMollify φ (δ n) f x) ∂GKEK.gibbs U ε) +
            (∫ s in Icc 0 t,
              ∫ x, β (v (s, x)) *
                GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
                  ∂GKEK.gibbs U ε ∂volume) +
            (∫ s in Icc 0 t,
              ∫ x, χ x * deriv β (v (s, x)) *
                (spacetimePhaseMollify φ (δ n) r s x -
                  commutator (Function.uncurry u) .forward γ φ (δ n) s x)
                ∂GKEK.gibbs U ε ∂volume) -
            (∫ s in Icc 0 t,
              ∫ x, inner ℝ
                (forceCommutator U φ (δ n) (Function.uncurry u) s x)
                (GKEK.gradP (fun z => χ z.2 * deriv β (v z) *
                  GKEK.gibbsDensity U ε z.2) (s, x)) ∂volume ∂volume) := by
    intro n
    exact lionsLocalDelta hd U γ ε T hγ hε hT hLip hU0 hConf u r f hf hr
      hgraph' hweak φ hφ (δ n) β hβ hβ0 hβ'0 hβ'' χ hχ
  let v : ℕ → ℝ × Phase d → ℝ := fun n => Classical.choose (hex n)
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · intro n
    exact lionsAe_eq_phaseMollify_slices (Ioo 0 T) isOpen_Ioo φ hφ (δ n)
      (Function.uncurry u) (v n) huLoc
      (fun t => ((Classical.choose_spec (hex n)).2.1 t).continuous)
      (Classical.choose_spec (hex n)).1
  · intro n t
    exact (Classical.choose_spec (hex n)).2.1 t
  · intro n x
    exact (Classical.choose_spec (hex n)).2.2.1 x
  · intro n t ht
    exact (Classical.choose_spec (hex n)).2.2.2 t ht

private theorem lionsLocalChainIntegralRestrictEq {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {K : Set α} (hK : MeasurableSet K)
    (f : α → ℝ) (hzero : ∀ x, x ∉ K → f x = 0) :
    ∫ x in K, f x ∂μ = ∫ x, f x ∂μ := by
  rw [← integral_indicator hK]
  congr 1
  funext x
  by_cases hx : x ∈ K
  · simp [hx]
  · simp [hx, hzero x hx]

private theorem lionsLocalChainFullIntegralEqRestrict {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {K : Set α} (hK : MeasurableSet K)
    (f : α → ℝ) (hzero : ∀ x, x ∉ K → f x = 0) :
    ∫ x, f x ∂μ = ∫ x, f x ∂(μ.restrict K) := by
  exact (lionsLocalChainIntegralRestrictEq hK f hzero).symm

private theorem lionsLocalChainClosedOpenTimeRestrict {t : ℝ} :
    volume.restrict (Icc 0 t) = volume.restrict (Ioo 0 t) := by
  apply Measure.restrict_congr_set
  have hzero : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by
    apply ae_iff.mpr
    simp
  have htop : ∀ᵐ s : ℝ ∂volume, s ≠ t := by
    apply ae_iff.mpr
    simp
  filter_upwards [hzero, htop] with s hs0 hst
  simp only [Set.mem_Icc, Set.mem_Ioo]
  constructor
  · rintro ⟨hs, ht⟩
    exact ⟨lt_of_le_of_ne hs (Ne.symm hs0), lt_of_le_of_ne ht hst⟩
  · rintro ⟨hs, ht⟩
    exact ⟨hs.le, ht.le⟩

private theorem lionsLocalChainIccIooIntegral {t : ℝ} (g : ℝ → ℝ) :
    ∫ s in Icc 0 t, g s ∂volume = ∫ s in Ioo 0 t, g s ∂volume := by
  rw [lionsLocalChainClosedOpenTimeRestrict]

set_option linter.style.haveILetI false in
set_option maxHeartbeats 400000 in
-- Nine limit passages feed one nested integral identity in this fixed-test proof.
-- The local bound avoids changing the module-wide heartbeat setting.
private theorem lionsLocalChain_oneTest {d : ℕ} (hd : 1 ≤ d)
    (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (u : ℝ → Phase d → ℝ) (r : ℝ × Phase d → ℝ) (f : Phase d → ℝ)
    (hf : MemLp f 2 (GKEK.gibbs U ε))
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (G : ℝ × Phase d → Pos d)
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ Set.univ) (Function.uncurry u) G)
    (hGmem : MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hweak : GKEK.LionsWeakFormR U γ ε T f r u)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (hβ0 : β 0 = 0) (hβ'0 : deriv β 0 = 0)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1)
    (χ : Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (∫ x, χ x * β (u t x) ∂GKEK.gibbs U ε) +
          γ * ε * ∫ s in Ioo 0 t,
            ∫ x, χ x * deriv (deriv β) (u s x) * ‖G (s, x)‖ ^ 2
              ∂GKEK.gibbs U ε ∂volume =
        (∫ x, χ x * β (f x) ∂GKEK.gibbs U ε) +
          ∫ s in Ioo 0 t,
            ∫ x, χ x * deriv β (u s x) * r (s, x)
              ∂GKEK.gibbs U ε ∂volume +
          ∫ s in Ioo 0 t,
            ∫ x, β (u s x) *
              GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
                ∂GKEK.gibbs U ε ∂volume := by
  classical
  let K : Set (Phase d) := tsupport χ
  have hK : IsCompact K := by simpa [K] using hχ.2.isCompact
  let K₁ : Set (Phase d) := Metric.cthickening 1 K
  have hK₁ : IsCompact K₁ := hK.cthickening
  have hKsub : K ⊆ K₁ := by
    intro x hx
    exact Metric.self_subset_cthickening K hx
  have hχK₁ : tsupport χ ⊆ K₁ := by simpa [K] using hKsub
  obtain ⟨φ, hφ, δ, hδ, hInitialL2⟩ :=
    lionsLocalChainInitialMollification U ε hε hLip hU0 f hf K₁ hK₁
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  let μx : Measure (Phase d) := (GKEK.gibbs U ε).restrict K₁
  let μ : Measure (ℝ × Phase d) := μt.prod μx
  letI instLionsLocalChainGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  have hgraphCopy := hgraph
  obtain ⟨G₀, huWeighted, _, _⟩ := hgraph
  obtain ⟨v, hSlice, hSmooth, hInitial, hMollifiedIdentity⟩ :=
    lionsLocalChainMollifiedSequence hd U γ ε T hγ hε hT hLip hU0 hConf
      u r f hf hr hgraphCopy hweak φ hφ δ β hβ hβ0 hβ'0 hβ'' χ hχ
  have hSlab := lionsLocalChainSlabLimits U γ ε T hγ hε hT hLip hU0
    u r G hgraphCopy hG hr φ hφ δ hδ K₁ hK₁ v hSlice
  have hUμ : MemLp (Function.uncurry u) 2 μ := by
    apply huWeighted.mono_measure
    dsimp [μ, μt, μx]
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have hGμ : MemLp G 2 μ := by
    apply hGmem.mono_measure
    dsimp [μ, μt, μx]
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have hrμ : MemLp r 2 μ := by
    apply hr.mono_measure
    dsimp [μ, μt, μx]
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have hUConv : Tendsto
      (fun n => eLpNorm (v n - Function.uncurry u) 2 μ) atTop (𝓝 0) := by
    simpa [μ, μt] using hSlab.1
  have hGradConv : Tendsto
      (fun n => eLpNorm (GKEK.gradP (v n) - G) 2 μ) atTop (𝓝 0) := by
    simpa [μ, μt] using hSlab.2.1
  let b : ℕ → ℝ × Phase d → ℝ := fun n z =>
    spacetimePhaseMollify φ (δ n) r z.1 z.2 -
      commutator (Function.uncurry u) .forward γ φ (δ n) z.1 z.2
  have hSourceArgConv : Tendsto (fun n => eLpNorm (b n - r) 2 μ) atTop (𝓝 0) := by
    simpa [b, μ, μt] using hSlab.2.2
  obtain ⟨Bχ, hBχ⟩ := hK₁.exists_bound_of_continuousOn hχ.1.continuous.continuousOn
  let Cχ : ℝ := max Bχ 0
  have hχzero : ∀ x, x ∉ K₁ → χ x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hxK
    exact hx (hχK₁ hxK)
  have hχBound : ∀ x, ‖χ x‖ ≤ Cχ := by
    intro x
    by_cases hx : x ∈ K₁
    · exact (hBχ x hx).trans (le_max_left _ _)
    · rw [hχzero x hx]
      simp [Cχ]
  have hχMeasX : AEStronglyMeasurable χ μx := by
    exact (hχ.1.continuous.measurable.aestronglyMeasurable).mono_measure
      Measure.restrict_le_self
  have hχBoundX : ∀ᵐ x ∂μx, ‖χ x‖ ≤ Cχ := by
    exact Filter.Eventually.of_forall hχBound
  have hχTopX : MemLp χ ⊤ μx := by
    exact memLp_top_of_bound hχMeasX Cχ hχBoundX
  let aχ : ℝ × Phase d → ℝ := fun z => χ z.2
  have haχMeas : AEStronglyMeasurable aχ μ := by
    exact (hχ.1.continuous.measurable.comp measurable_snd).aestronglyMeasurable
  have haχBound : ∀ᵐ z ∂μ, ‖aχ z‖ ≤ Cχ := by
    exact Filter.Eventually.of_forall fun z => hχBound z.2
  have haχTop : MemLp aχ ⊤ μ := memLp_top_of_bound haχMeas Cχ haχBound
  have hχC2 : GKEK.IsPhaseC2Test χ :=
    ⟨hχ.1.of_le (by norm_num), hχ.2⟩
  let A : Phase d → ℝ := fun x => GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
  have hACut := lionsLocalDeltaAdjointCutoff U γ ε hγ hε hLip χ hχC2
  have hAMeas : Measurable A := by simpa [A] using hACut.1
  have hASupport : Function.support A ⊆ tsupport χ := by
    simpa [A] using hACut.2.1
  obtain ⟨BA, hBA⟩ := hACut.2.2
  let CA : ℝ := max BA 0
  have hABound : ∀ x, ‖A x‖ ≤ CA := by
    intro x
    exact (hBA x).trans (le_max_left _ _)
  have hAMeasX : AEStronglyMeasurable A μx :=
    hAMeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hABoundX : ∀ᵐ x ∂μx, ‖A x‖ ≤ CA :=
    Filter.Eventually.of_forall hABound
  have hATopX : MemLp A ⊤ μx := memLp_top_of_bound hAMeasX CA hABoundX
  have aAMeas : AEStronglyMeasurable (fun z : ℝ × Phase d => A z.2) μ := by
    exact (hAMeas.comp measurable_snd).aestronglyMeasurable
  have aABound : ∀ᵐ z ∂μ, ‖A z.2‖ ≤ CA :=
    Filter.Eventually.of_forall fun z => hABound z.2
  have aATop : MemLp (fun z : ℝ × Phase d => A z.2) ⊤ μ :=
    memLp_top_of_bound aAMeas CA aABound
  let endpoint : ℝ × Phase d → ℝ := fun z => χ z.2 * β (Function.uncurry u z)
  let endpointN : ℕ → ℝ × Phase d → ℝ := fun n z => χ z.2 * β (v n z)
  have hEndBeta := lionsLocalChainBetaValuesL1 μ β hβ hβ0 hβ'0 hβ''
    (Function.uncurry u) v hUμ hUConv aχ haχTop
  have hEndInt : Integrable endpoint μ := by
    simpa [endpoint, aχ] using hEndBeta.1
  have hEndL1 : Tendsto (fun n => eLpNorm (endpointN n - endpoint) 1 μ)
      atTop (𝓝 0) := by
    simpa [endpoint, endpointN, aχ] using hEndBeta.2
  obtain ⟨σ, hσ, hEndAE⟩ :=
    lionsLocalChainFiberLimit μt μx endpoint endpointN hEndInt hEndL1
  have hσTop : Tendsto σ atTop atTop := hσ.tendsto_atTop
  let initial : Phase d → ℝ := fun x => χ x * β (f x)
  let initialN : ℕ → Phase d → ℝ := fun n x =>
    χ x * β (phaseMollify φ (δ n) f x)
  have hfμx : MemLp f 2 μx := hf.mono_measure Measure.restrict_le_self
  have hInitialBeta := lionsLocalChainBetaValuesL1 μx β hβ hβ0 hβ'0 hβ''
    f (fun n x => phaseMollify φ (δ n) f x) hfμx hInitialL2 χ hχTopX
  have hInitialInt : Integrable initial μx := by
    simpa [initial] using hInitialBeta.1
  have hInitialTendsto : Tendsto
      (fun n => ∫ x, initialN n x ∂μx) atTop (𝓝 (∫ x, initial x ∂μx)) := by
    exact lionsLocalChainIntegralLimit μx initial initialN hInitialInt
      (by simpa [initial, initialN] using hInitialBeta.2)
  let dissipation : ℝ × Phase d → ℝ := fun z =>
    χ z.2 * deriv (deriv β) (Function.uncurry u z) * ‖G z‖ ^ 2
  let dissipationN : ℕ → ℝ × Phase d → ℝ := fun n z =>
    χ z.2 * deriv (deriv β) (v n z) * ‖GKEK.gradP (v n) z‖ ^ 2
  have hDissipation := lionsLocalChainDissipationL1 μ β hβ hβ''
    (Function.uncurry u) v hUμ.aestronglyMeasurable hUConv G
    (fun n z => GKEK.gradP (v n) z) hGμ hGradConv aχ haχTop
  have hDissipationInt : Integrable dissipation μ := by
    simpa [dissipation, aχ] using hDissipation.1
  have hDissipationL1 : Tendsto
      (fun n => eLpNorm (dissipationN n - dissipation) 1 μ) atTop (𝓝 0) := by
    simpa [dissipation, dissipationN, aχ] using hDissipation.2
  let source : ℝ × Phase d → ℝ := fun z =>
    χ z.2 * deriv β (Function.uncurry u z) * r z
  let sourceN : ℕ → ℝ × Phase d → ℝ := fun n z =>
    χ z.2 * deriv β (v n z) * b n z
  have hSource := lionsLocalChainBetaSourceL1 μ β hβ hβ'0 hβ''
    (Function.uncurry u) v hUμ hUConv r b hrμ hSourceArgConv aχ haχTop
  have hSourceInt : Integrable source μ := by
    simpa [source, aχ] using hSource.1
  have hSourceL1 : Tendsto (fun n => eLpNorm (sourceN n - source) 1 μ)
      atTop (𝓝 0) := by
    simpa [source, sourceN, aχ] using hSource.2
  let adjoint : ℝ × Phase d → ℝ := fun z => β (Function.uncurry u z) * A z.2
  let adjointN : ℕ → ℝ × Phase d → ℝ := fun n z => β (v n z) * A z.2
  have hAdjointBeta := lionsLocalChainBetaValuesL1 μ β hβ hβ0 hβ'0 hβ''
    (Function.uncurry u) v hUμ hUConv (fun z : ℝ × Phase d => A z.2) aATop
  have hAdjointInt : Integrable adjoint μ := by
    simpa [adjoint, mul_comm] using hAdjointBeta.1
  have hAdjointL1 : Tendsto (fun n => eLpNorm (adjointN n - adjoint) 1 μ)
      atTop (𝓝 0) := by
    simpa [adjoint, adjointN, mul_comm] using hAdjointBeta.2
  let forcePairing : ℕ → ℝ × Phase d → ℝ := fun n z =>
    inner ℝ (forceCommutator U φ (δ n) (Function.uncurry u) z.1 z.2)
      (GKEK.gradP (fun y => χ y.2 * deriv β (v n y) *
        GKEK.gibbsDensity U ε y.2) z)
  have hForce := lionsLocalChainForceL1 hd U ε T hε hT hLip hU0 u G
    huWeighted hG hGmem φ hφ δ hδ β hβ hβ'0 hβ'' χ hχ v hSlice
  have hForceL1 : Tendsto
      (fun n => eLpNorm (forcePairing n) 1 (μt.prod volume)) atTop (𝓝 0) := by
    simpa [forcePairing, μt] using hForce
  have hDissCumulative (t : ℝ) (htT : t ≤ T) :
      Tendsto
        (fun n => ∫ s in Ioo 0 t, ∫ x, dissipationN n (s, x) ∂μx ∂volume)
        atTop (𝓝 (∫ s in Ioo 0 t, ∫ x, dissipation (s, x) ∂μx ∂volume)) := by
    exact lionsLocalChainCumulativeLimit μx T t htT dissipation dissipationN
      hDissipationInt hDissipationL1
  have hSourceCumulative (t : ℝ) (htT : t ≤ T) :
      Tendsto
        (fun n => ∫ s in Ioo 0 t, ∫ x, sourceN n (s, x) ∂μx ∂volume)
        atTop (𝓝 (∫ s in Ioo 0 t, ∫ x, source (s, x) ∂μx ∂volume)) := by
    exact lionsLocalChainCumulativeLimit μx T t htT source sourceN hSourceInt hSourceL1
  have hAdjointCumulative (t : ℝ) (htT : t ≤ T) :
      Tendsto
        (fun n => ∫ s in Ioo 0 t, ∫ x, adjointN n (s, x) ∂μx ∂volume)
        atTop (𝓝 (∫ s in Ioo 0 t, ∫ x, adjoint (s, x) ∂μx ∂volume)) := by
    exact lionsLocalChainCumulativeLimit μx T t htT adjoint adjointN hAdjointInt hAdjointL1
  have hForceCumulative (t : ℝ) (htT : t ≤ T) :
      Tendsto
        (fun n => ∫ s in Ioo 0 t, ∫ x, forcePairing n (s, x) ∂volume ∂volume)
        atTop (𝓝 0) := by
    have hFzero :
        Integrable (fun _ : ℝ × Phase d => (0 : ℝ))
          ((volume.restrict (Ioo 0 T)).prod volume) :=
      by simp
    have hFNorm : Tendsto
        (fun n => eLpNorm
          (forcePairing n - fun _ : ℝ × Phase d => (0 : ℝ))
          1 ((volume.restrict (Ioo 0 T)).prod volume)) atTop (𝓝 0) := by
      have hFun (n : ℕ) :
          forcePairing n - (fun _ : ℝ × Phase d => (0 : ℝ)) = forcePairing n := by
        funext z
        simp
      have hEqF :
          (fun n => eLpNorm
            (forcePairing n - fun _ : ℝ × Phase d => (0 : ℝ))
            1 ((volume.restrict (Ioo 0 T)).prod volume)) =
          fun n => eLpNorm (forcePairing n) 1
            ((volume.restrict (Ioo 0 T)).prod volume) := by
        funext n
        rw [hFun]
      rw [hEqF]
      exact hForceL1
    simpa using lionsLocalChainCumulativeLimit (volume : Measure (Phase d)) T t htT
      (fun _ : ℝ × Phase d => (0 : ℝ)) forcePairing hFzero hFNorm
  have hEndpointFiber (n : ℕ) (t : ℝ) :
      (∫ x, χ x * β (v n (t, x)) ∂GKEK.gibbs U ε) =
        ∫ x, endpointN n (t, x) ∂μx := by
    have hzero : ∀ x, x ∉ K₁ → χ x * β (v n (t, x)) = 0 := by
      intro x hx
      rw [hχzero x hx, zero_mul]
    simpa [endpointN, μx] using
      (lionsLocalChainFullIntegralEqRestrict hK₁.measurableSet
        (fun x => χ x * β (v n (t, x))) hzero)
  have hInitialFiberN (n : ℕ) :
      (∫ x, χ x * β (phaseMollify φ (δ n) f x) ∂GKEK.gibbs U ε) =
        ∫ x, initialN n x ∂μx := by
    have hzero : ∀ x, x ∉ K₁ → χ x * β (phaseMollify φ (δ n) f x) = 0 := by
      intro x hx
      rw [hχzero x hx, zero_mul]
    simpa [initialN, μx] using
      (lionsLocalChainFullIntegralEqRestrict hK₁.measurableSet
        (fun x => χ x * β (phaseMollify φ (δ n) f x)) hzero)
  have hDissipationFiber (n : ℕ) (t : ℝ) :
      (∫ x, χ x * deriv (deriv β) (v n (t, x)) *
        ‖GKEK.gradP (v n) (t, x)‖ ^ 2 ∂GKEK.gibbs U ε) =
        ∫ x, dissipationN n (t, x) ∂μx := by
    have hzero : ∀ x, x ∉ K₁ →
        χ x * deriv (deriv β) (v n (t, x)) *
          ‖GKEK.gradP (v n) (t, x)‖ ^ 2 = 0 := by
      intro x hx
      rw [hχzero x hx, zero_mul, zero_mul]
    simpa [dissipationN, μx] using
      (lionsLocalChainFullIntegralEqRestrict hK₁.measurableSet
        (fun x => χ x * deriv (deriv β) (v n (t, x)) *
          ‖GKEK.gradP (v n) (t, x)‖ ^ 2) hzero)
  have hSourceFiber (n : ℕ) (t : ℝ) :
      (∫ x, χ x * deriv β (v n (t, x)) * b n (t, x)
        ∂GKEK.gibbs U ε) = ∫ x, sourceN n (t, x) ∂μx := by
    have hzero : ∀ x, x ∉ K₁ →
        χ x * deriv β (v n (t, x)) * b n (t, x) = 0 := by
      intro x hx
      rw [hχzero x hx, zero_mul, zero_mul]
    simpa [sourceN, μx] using
      (lionsLocalChainFullIntegralEqRestrict hK₁.measurableSet
        (fun x => χ x * deriv β (v n (t, x)) * b n (t, x)) hzero)
  have hAdjointFiber (n : ℕ) (t : ℝ) :
      (∫ x, β (v n (t, x)) *
        GKEK.adjOp U γ ε (fun z => χ z.2) (0, x) ∂GKEK.gibbs U ε) =
        ∫ x, adjointN n (t, x) ∂μx := by
    have hAzero : ∀ x, x ∉ K₁ → A x = 0 := by
      intro x hx
      by_contra hne
      exact hx (hχK₁ (hASupport (Function.mem_support.mpr hne)))
    have hzero : ∀ x, x ∉ K₁ →
        β (v n (t, x)) * GKEK.adjOp U γ ε (fun z => χ z.2) (0, x) = 0 := by
      intro x hx
      rw [show GKEK.adjOp U γ ε (fun z => χ z.2) (0, x) = A x by rfl,
        hAzero x hx, mul_zero]
    simpa [adjointN, A, μx] using
      (lionsLocalChainFullIntegralEqRestrict hK₁.measurableSet
        (fun x => β (v n (t, x)) *
          GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)) hzero)
  have hDissipationIcc (n : ℕ) (t : ℝ) :
      (∫ s in Icc 0 t, ∫ x, χ x * deriv (deriv β) (v n (s, x)) *
        ‖GKEK.gradP (v n) (s, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume) =
        ∫ s in Icc 0 t, ∫ x, dissipationN n (s, x) ∂μx ∂volume := by
    congr 1
    funext s
    exact hDissipationFiber n s
  have hSourceIcc (n : ℕ) (t : ℝ) :
      (∫ s in Icc 0 t, ∫ x, χ x * deriv β (v n (s, x)) * b n (s, x)
        ∂GKEK.gibbs U ε ∂volume) =
        ∫ s in Icc 0 t, ∫ x, sourceN n (s, x) ∂μx ∂volume := by
    congr 1
    funext s
    exact hSourceFiber n s
  have hAdjointIcc (n : ℕ) (t : ℝ) :
      (∫ s in Icc 0 t, ∫ x, β (v n (s, x)) *
        GKEK.adjOp U γ ε (fun z => χ z.2) (0, x) ∂GKEK.gibbs U ε ∂volume) =
        ∫ s in Icc 0 t, ∫ x, adjointN n (s, x) ∂μx ∂volume := by
    congr 1
    funext s
    exact hAdjointFiber n s
  let L : ℕ → ℝ → ℝ := fun n t =>
    (∫ x, endpointN n (t, x) ∂μx) +
      γ * ε * ∫ s in Ioo 0 t, ∫ x, dissipationN n (s, x) ∂μx ∂volume
  let R : ℕ → ℝ → ℝ := fun n t =>
    (∫ x, initialN n x ∂μx) +
      ((∫ s in Ioo 0 t, ∫ x, adjointN n (s, x) ∂μx ∂volume) +
        (∫ s in Ioo 0 t, ∫ x, sourceN n (s, x) ∂μx ∂volume)) -
      (∫ s in Ioo 0 t, ∫ x, forcePairing n (s, x) ∂volume ∂volume)
  let Llim : ℝ → ℝ := fun t =>
    (∫ x, endpoint (t, x) ∂μx) +
      γ * ε * ∫ s in Ioo 0 t, ∫ x, dissipation (s, x) ∂μx ∂volume
  let Rlim : ℝ → ℝ := fun t =>
      (∫ x, initial x ∂μx) +
      ((∫ s in Ioo 0 t, ∫ x, adjoint (s, x) ∂μx ∂volume) +
        (∫ s in Ioo 0 t, ∫ x, source (s, x) ∂μx ∂volume))
  have hEq : ∀ n, ∀ᵐ t ∂μt, L n t = R n t := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hId := hMollifiedIdentity n t ⟨ht.1.le, ht.2.le⟩
    rw [hEndpointFiber n t, hInitialFiberN n] at hId
    rw [hAdjointIcc n t, hSourceIcc n t, hDissipationIcc n t] at hId
    rw [lionsLocalChainIccIooIntegral (fun s =>
        ∫ x, dissipationN n (s, x) ∂μx),
      lionsLocalChainIccIooIntegral (fun s =>
        ∫ x, adjointN n (s, x) ∂μx),
      lionsLocalChainIccIooIntegral (fun s =>
        ∫ x, sourceN n (s, x) ∂μx),
      lionsLocalChainIccIooIntegral (fun s =>
        ∫ x, forcePairing n (s, x) ∂volume)] at hId
    simpa only [L, R, add_assoc] using hId
  have hLConv : ∀ᵐ t ∂μt, Tendsto (fun n => L (σ n) t) atTop (𝓝 (Llim t)) := by
    filter_upwards [hEndAE, ae_restrict_mem measurableSet_Ioo] with t ht hti
    have hD := (hDissCumulative t hti.2.le).comp hσTop
    have hScale : Tendsto (fun n => (γ * ε) *
        (∫ s in Ioo 0 t, ∫ x, dissipationN (σ n) (s, x) ∂μx ∂volume))
        atTop (𝓝 ((γ * ε) *
          (∫ s in Ioo 0 t, ∫ x, dissipation (s, x) ∂μx ∂volume))) :=
      tendsto_const_nhds.mul hD
    have hE := ht
    simpa [L, Llim] using hE.add hScale
  have hRConv : ∀ᵐ t ∂μt, Tendsto (fun n => R (σ n) t) atTop (𝓝 (Rlim t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hI := hInitialTendsto.comp hσTop
    have hA := (hAdjointCumulative t ht.2.le).comp hσTop
    have hS := (hSourceCumulative t ht.2.le).comp hσTop
    have hF := (hForceCumulative t ht.2.le).comp hσTop
    have hRight := hI.add (hA.add hS)
    have hSub := hRight.sub hF
    simpa [R, Rlim] using hSub
  have hLimit := lionsLocalChainPassIdentity μt
    (fun n t => L (σ n) t) (fun n t => R (σ n) t) Llim Rlim
    (fun n => hEq (σ n)) hLConv hRConv
  have hEndpointLimit : ∀ t,
      (∫ x, endpoint (t, x) ∂μx) =
        ∫ x, χ x * β (u t x) ∂GKEK.gibbs U ε := by
    intro t
    have hzero : ∀ x, x ∉ K₁ → χ x * β (u t x) = 0 := by
      intro x hx
      rw [hχzero x hx, zero_mul]
    simpa [endpoint, μx] using
      (lionsLocalChainFullIntegralEqRestrict hK₁.measurableSet
        (fun x => χ x * β (u t x)) hzero).symm
  have hInitialLimit :
      (∫ x, initial x ∂μx) = ∫ x, χ x * β (f x) ∂GKEK.gibbs U ε := by
    have hzero : ∀ x, x ∉ K₁ → χ x * β (f x) = 0 := by
      intro x hx
      rw [hχzero x hx, zero_mul]
    simpa [initial, μx] using
      (lionsLocalChainFullIntegralEqRestrict hK₁.measurableSet
        (fun x => χ x * β (f x)) hzero).symm
  have hDissipationLimit (t : ℝ) :
      (∫ s in Ioo 0 t, ∫ x, dissipation (s, x) ∂μx ∂volume) =
        ∫ s in Ioo 0 t, ∫ x,
          χ x * deriv (deriv β) (u s x) * ‖G (s, x)‖ ^ 2
            ∂GKEK.gibbs U ε ∂volume := by
    congr 1
    funext s
    have hzero : ∀ x, x ∉ K₁ →
        χ x * deriv (deriv β) (Function.uncurry u (s, x)) * ‖G (s, x)‖ ^ 2 = 0 := by
      intro x hx
      rw [hχzero x hx, zero_mul, zero_mul]
    simpa [dissipation, μx, Function.uncurry] using
      (lionsLocalChainFullIntegralEqRestrict hK₁.measurableSet
        (fun x => χ x * deriv (deriv β) (Function.uncurry u (s, x)) *
          ‖G (s, x)‖ ^ 2) hzero).symm
  have hSourceLimit (t : ℝ) :
      (∫ s in Ioo 0 t, ∫ x, source (s, x) ∂μx ∂volume) =
        ∫ s in Ioo 0 t, ∫ x,
          χ x * deriv β (u s x) * r (s, x) ∂GKEK.gibbs U ε ∂volume := by
    congr 1
    funext s
    have hzero : ∀ x, x ∉ K₁ →
        χ x * deriv β (Function.uncurry u (s, x)) * r (s, x) = 0 := by
      intro x hx
      rw [hχzero x hx, zero_mul, zero_mul]
    simpa [source, μx, Function.uncurry] using
      (lionsLocalChainFullIntegralEqRestrict hK₁.measurableSet
        (fun x => χ x * deriv β (Function.uncurry u (s, x)) * r (s, x)) hzero).symm
  have hAdjointLimit (t : ℝ) :
      (∫ s in Ioo 0 t, ∫ x, adjoint (s, x) ∂μx ∂volume) =
        ∫ s in Ioo 0 t, ∫ x, β (u s x) *
          GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
            ∂GKEK.gibbs U ε ∂volume := by
    congr 1
    funext s
    have hAzero : ∀ x, x ∉ K₁ → A x = 0 := by
      intro x hx
      by_contra hne
      exact hx (hχK₁ (hASupport (Function.mem_support.mpr hne)))
    have hzero : ∀ x, x ∉ K₁ →
        β (Function.uncurry u (s, x)) *
          GKEK.adjOp U γ ε (fun z => χ z.2) (0, x) = 0 := by
      intro x hx
      rw [show GKEK.adjOp U γ ε (fun z => χ z.2) (0, x) = A x by rfl,
        hAzero x hx, mul_zero]
    simpa [adjoint, A, μx, Function.uncurry] using
      (lionsLocalChainFullIntegralEqRestrict hK₁.measurableSet
        (fun x => β (Function.uncurry u (s, x)) *
          GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)) hzero).symm
  filter_upwards [hLimit] with t ht
  change Llim t = Rlim t at ht
  simp only [Llim, Rlim, hEndpointLimit t, hInitialLimit, hDissipationLimit t,
    hAdjointLimit t, hSourceLimit t] at ht
  simpa [add_assoc, add_left_comm, add_comm, mul_assoc] using ht

/-- The localized initial-value chain rule; localized renormalized chain identity, with a common
full-measure set for the supplied countable family of phase tests. -/
theorem lionsLocalChain {d : ℕ} (hd : 1 ≤ d)
    (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (u : ℝ → Phase d → ℝ) (r : ℝ × Phase d → ℝ) (f : Phase d → ℝ)
    (hf : MemLp f 2 (GKEK.gibbs U ε))
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (G : ℝ × Phase d → Pos d)
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ Set.univ) (Function.uncurry u) G)
    (hGmem : MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hweak : GKEK.LionsWeakFormR U γ ε T f r u)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (hβ0 : β 0 = 0) (hβ'0 : deriv β 0 = 0)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1)
    (Χ : Set (Phase d → ℝ)) (hΧcount : Χ.Countable)
    (hΧtest : ∀ χ ∈ Χ, GKEK.IsPhaseTest χ) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ χ ∈ Χ,
      (∫ x, χ x * β (u t x) ∂GKEK.gibbs U ε) +
          γ * ε * ∫ s in Ioo 0 t,
            ∫ x, χ x * deriv (deriv β) (u s x) * ‖G (s, x)‖ ^ 2
              ∂GKEK.gibbs U ε ∂volume =
        (∫ x, χ x * β (f x) ∂GKEK.gibbs U ε) +
          ∫ s in Ioo 0 t,
            ∫ x, χ x * deriv β (u s x) * r (s, x)
              ∂GKEK.gibbs U ε ∂volume +
          ∫ s in Ioo 0 t,
            ∫ x, β (u s x) *
              GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
                ∂GKEK.gibbs U ε ∂volume := by
  exact lionsLocalChainCountableAE (volume.restrict (Ioo 0 T)) Χ hΧcount
    (fun t χ =>
      (∫ x, χ x * β (u t x) ∂GKEK.gibbs U ε) +
          γ * ε * ∫ s in Ioo 0 t,
            ∫ x, χ x * deriv (deriv β) (u s x) * ‖G (s, x)‖ ^ 2
              ∂GKEK.gibbs U ε ∂volume =
        (∫ x, χ x * β (f x) ∂GKEK.gibbs U ε) +
          ∫ s in Ioo 0 t,
            ∫ x, χ x * deriv β (u s x) * r (s, x)
              ∂GKEK.gibbs U ε ∂volume +
          ∫ s in Ioo 0 t,
            ∫ x, β (u s x) *
              GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
                ∂GKEK.gibbs U ε ∂volume)
    (by
      intro χ hχ
      exact lionsLocalChain_oneTest hd U γ ε T hγ hε hT hLip hU0 hConf
        u r f hf hr G hgraph hG hGmem hweak β hβ hβ0 hβ'0 hβ'' χ (hΧtest χ hχ))

end GKEK.Internal.Cauchy

end
