/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticLocalChainRule
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionPositivePartRegularizer
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCutoffBounds
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCutoffBoundsAdmissibleTest
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionPositivePartEnergy.GibbsLeVolume
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionPositivePartEnergy.WeightedBounds
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionPositivePartEnergy.Densities
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionPositivePartEnergy.SmoothCutoffLimit
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionPositivePartEnergy.RemoveCutoffs
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionPositivePartEnergy.SmoothExhaustion
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionPositivePartEnergy.SliceContinuity
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionPositivePartEnergy.InitialLimit
public import GeometricKineticEK.Helper.Std.StdSobolevChainRule
public import TauCeti.Analysis.Distribution.TestFunction.LinearEquiv

/-! # Positive-part energy estimate for kinetic evolution -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology TestFunction
open scoped ENNReal ContDiff Distributions

namespace GKEK.Internal.Cauchy

set_option linter.style.haveILetI false

/-! The local renormalized identity and fixed positive-part gradient reduce the target to the
regularizer, cutoff, dissipation, and initial-time limits. -/

/-- The positive part energy step in the proof of Lemma (ca:lem:pde-kinetic-evolution): the local
renormalized identity for the difference, conditional on the difference data needed by equation
(ca:eq:kinetic-local-chain-rule). This is an intermediate result, not the global estimate of the
lemma. -/
theorem pdeKineticEvolutionPositivePartEnergyRegularizedLocalIdentity {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (f₁ f₂ : Phase d → ℝ) (g₁ g₂ : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ) (u₁ u₂ : ℝ → Phase d → ℝ)
    (hdata₁ : GKEK.IsBoundedKineticCauchyData T f₁ g₁ κ)
    (hdata₂ : GKEK.IsBoundedKineticCauchyData T f₂ g₂ κ)
    (hweak : GKEK.KineticCauchyWeakForm .forward U γ ε T
      (fun x => f₁ x - f₂ x) (fun z => g₁ z - g₂ z) κ
      (fun t x => u₁ t x - u₂ t x))
    (hbounded : EssentiallyBoundedOn volume
      (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))
      (fun z => u₁ z.1 z.2 - u₂ z.1 z.2))
    (hweakCont : GKEK.Internal.Cauchy.WeaklyContinuousL2OnStrip U ε T
      (fun t x => u₁ t x - u₂ t x))
    (G : ℝ × Phase d → Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ Set.univ)
      (fun z => u₁ z.1 z.2 - u₂ z.1 z.2) G)
    (hGmem : MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (χ : Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ)
    (hχnonneg : ∀ x, 0 ≤ χ x)
    (hUloc : LocallyLipschitzOn (GKEK.projQ (tsupport χ)) U) :
    ∀ s t, 0 < s → s < t → t ≤ T →
      (∫ x, χ x * (β (u₁ t x - u₂ t x) - β (u₁ s x - u₂ s x))
        ∂GKEK.gibbs U ε) +
        γ * ε * ∫ τ in Ioo s t, ∫ x,
          χ x * deriv (deriv β) (u₁ τ x - u₂ τ x) * ‖G (τ, x)‖ ^ 2
            ∂GKEK.gibbs U ε ∂volume +
        ∫ τ in Ioo s t, ∫ x,
          χ x * κ x * (u₁ τ x - u₂ τ x) * deriv β (u₁ τ x - u₂ τ x)
            ∂GKEK.gibbs U ε ∂volume =
      ∫ τ in Ioo s t, ∫ x,
        χ x * (g₁ (τ, x) - g₂ (τ, x)) * deriv β (u₁ τ x - u₂ τ x)
          ∂GKEK.gibbs U ε ∂volume +
        ∫ τ in Ioo s t, ∫ x,
          β (u₁ τ x - u₂ τ x) *
            GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
            ∂GKEK.gibbs U ε ∂volume := by
  have hdata : GKEK.IsBoundedKineticCauchyData T
      (fun x => f₁ x - f₂ x) (fun z => g₁ z - g₂ z) κ := by
    rcases hdata₁ with ⟨hf₁, hg₁, hκ, hκnonneg⟩
    rcases hdata₂ with ⟨hf₂, hg₂, _, _⟩
    exact ⟨hf₁.sub hf₂, hg₁.sub hg₂, hκ, hκnonneg⟩
  simpa only [sub_mul] using
    (kineticLocalChainRule hd U γ ε T hγ hε hT hLip hU0 hConf
      (fun x => f₁ x - f₂ x) (fun z => g₁ z - g₂ z) κ
      (fun t x => u₁ t x - u₂ t x) hdata hweak hbounded hweakCont G hG hGmem
      β hβ χ hχ hχnonneg hUloc)

end GKEK.Internal.Cauchy

namespace GKEK.Internal.Cauchy

set_option linter.style.haveILetI false

private theorem pdeKineticEvolutionPositivePartEnergyAEBound
    {α : Type*} [MeasurableSpace α] [TopologicalSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f ⊤ μ) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ (eLpNorm f ⊤ μ).toReal := by
  have htop : eLpNorm f ⊤ μ = eLpNormEssSup f μ :=
    eLpNorm_exponent_top hf.aestronglyMeasurable
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  have hx' := ENNReal.toReal_mono (ne_of_lt (by rw [← htop]; exact hf.eLpNorm_lt_top)) hx
  rw [← htop] at hx'
  simpa using hx'

private theorem pdeKineticEvolutionPositivePartEnergyIntegrableOnCompact
    {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [T2Space α]
    [OpensMeasurableSpace α]
    {ν μ : Measure α} [IsLocallyFiniteMeasure μ] (hμν : μ ≪ ν)
    (D K : Set α) (hK : IsCompact K) (f : α → ℝ)
    (hf : MemLp f ⊤ (ν.restrict D)) : IntegrableOn f K (μ.restrict D) := by
  have hνK : MemLp f ⊤ ((ν.restrict D).restrict K) :=
    hf.mono_measure Measure.restrict_le_self
  have hbound := pdeKineticEvolutionPositivePartEnergyAEBound hνK
  have hμbound : ∀ᵐ x ∂((μ.restrict D).restrict K),
      ‖f x‖ ≤ (eLpNorm f ⊤ ((ν.restrict D).restrict K)).toReal := by
    have hac : (μ.restrict D).restrict K ≪ (ν.restrict D).restrict K := by
      rw [Measure.restrict_restrict hK.isClosed.measurableSet,
        Measure.restrict_restrict hK.isClosed.measurableSet]
      exact hμν.restrict (K ∩ D)
    exact hac.ae_le hbound
  have hstrong : AEStronglyMeasurable f ((μ.restrict D).restrict K) :=
    hνK.aestronglyMeasurable.mono_ac (by
      rw [Measure.restrict_restrict hK.isClosed.measurableSet,
        Measure.restrict_restrict hK.isClosed.measurableSet]
      exact hμν.restrict (K ∩ D))
  exact IntegrableOn.of_bound hK.measure_lt_top hstrong _ hμbound

private theorem pdeKineticEvolutionPositivePartEnergyGibbsDensityContinuous
    {d : ℕ} (U : Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U) :
    Continuous (GKEK.gibbsDensity U ε) := by
  have hq : Continuous (fun x : Phase d => x.q) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
    fun_prop
  have hp : Continuous (fun x : Phase d => x.p) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).2)
    fun_prop
  have hham : Continuous (GKEK.ham U) := by
    unfold GKEK.ham
    exact (hLip.continuous.comp hq).add
      (((continuous_norm.comp hp).pow 2).div_const 2)
  unfold GKEK.gibbsDensity
  exact Real.continuous_exp.comp ((hham.neg).div_const ε)

private theorem pdeKineticEvolutionPositivePartEnergyLpNormSqrt
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ)
    (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal = Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  rw [toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (p := (2 : ℝ≥0∞))
      (by norm_num) (by simp) hf.aestronglyMeasurable,
    Real.sqrt_eq_rpow]
  congr 1
  · apply integral_congr_ae
    filter_upwards [] with x
    simp [Real.norm_eq_abs]
  · norm_num

/-- The solution records supply the weakly continuous representative needed by equation
(ca:eq:kinetic-local-chain-rule) (the positive part energy step in the proof of Lemma
(ca:lem:pde-kinetic-evolution)). -/
theorem pdeKineticEvolutionPositivePartEnergySolutionWeakContinuity
    {d : ℕ} (U : Pos d → ℝ) (γ ε T : ℝ)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (hu : GKEK.IsKineticCauchySolution .forward U γ ε T f g κ u) :
    GKEK.Internal.Cauchy.WeaklyContinuousL2OnStrip U ε T u := by
  let μ : Measure (Phase d) := GKEK.gibbs U ε
  have hmem (t : ℝ) (ht : t ∈ Icc 0 T) : MemLp (u t) 2 μ := by
    simpa [μ] using hu.slice_L2 t ht
  let uStrip : ℝ → Phase d → ℝ := fun t => if t ∈ Icc 0 T then u t else 0
  have hmemStrip (t : ℝ) : MemLp (uStrip t) 2 μ := by
    by_cases ht : t ∈ Icc 0 T
    · simp only [uStrip, ite_eq_left ht]
      exact hmem t ht
    · simp only [uStrip, ite_eq_right ht]
      exact MeasureTheory.MemLp.zero
  let V : ℝ → Lp ℝ 2 μ := fun t => (hmemStrip t).toLp (uStrip t)
  refine ⟨?_, ?_⟩
  · intro t ht
    exact hmem t ht
  · intro v
    letI instPositivePartEnergyL2Inner : InnerProductSpace ℝ (Lp ℝ 2 μ) :=
      L2.innerProductSpace
    have hV : ContinuousOn V (Icc 0 T) := by
      intro t ht
      have hsq := hu.cont_L2 t ht
      have hroot : Tendsto
          (fun s => Real.sqrt (∫ x, (u s x - u t x) ^ 2 ∂μ))
          (𝓝[Icc 0 T] t) (𝓝 0) := by
        have hrootG : Tendsto
            (fun s => Real.sqrt (∫ x, (u s x - u t x) ^ 2 ∂GKEK.gibbs U ε))
            (𝓝[Icc 0 T] t) (𝓝 0) := by
          have hrootComp := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
          have hfun : (fun s => Real.sqrt (∫ x, (u s x - u t x) ^ 2
              ∂GKEK.gibbs U ε)) =
              Real.sqrt ∘ (fun s => ∫ x, (u s x - u t x) ^ 2
                ∂GKEK.gibbs U ε) := by
            funext s
            rfl
          rw [hfun]
          simpa only [Real.sqrt_zero] using hrootComp
        simpa only [μ] using hrootG
      have hmemDiff (s : ℝ) (hs : s ∈ Icc 0 T) :
          MemLp (fun x => u s x - u t x) 2 μ := (hmem s hs).sub (hmem t ht)
      have heq (s : ℝ) (hs : s ∈ Icc 0 T) :
          eLpNorm (fun x => u s x - u t x) 2 μ =
            ENNReal.ofReal (Real.sqrt (∫ x, (u s x - u t x) ^ 2 ∂μ)) := by
        rw [← ENNReal.ofReal_toReal (hmemDiff s hs).eLpNorm_ne_top,
          pdeKineticEvolutionPositivePartEnergyLpNormSqrt μ _ (hmemDiff s hs)]
      have hnorm : Tendsto
          (fun s => eLpNorm (uStrip s - u t) 2 μ)
          (𝓝[Icc 0 T] t) (𝓝 0) := by
        have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hroot
        have hEqEventually :
            (fun s => eLpNorm (uStrip s - u t) 2 μ) =ᶠ[𝓝[Icc 0 T] t]
              (fun s => ENNReal.ofReal
                (Real.sqrt (∫ x, (u s x - u t x) ^ 2 ∂μ))) := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          have hstrip : uStrip s = u s := by
            change (if s ∈ Icc 0 T then u s else 0) = u s
            exact ite_eq_left hs
          rw [hstrip]
          exact heq s hs
        have h' := Tendsto.congr' hEqEventually.symm h
        simpa only [ENNReal.ofReal_zero] using h'
      have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
        (f := uStrip) hmemStrip (u t) (hmem t ht)).2 hnorm
      have htarget : (hmemStrip t).toLp (uStrip t) = (hmem t ht).toLp (u t) := by
        apply MemLp.toLp_congr (hmemStrip t) (hmem t ht)
        filter_upwards [] with x
        have hstrip : uStrip t = u t := by
          change (if t ∈ Icc 0 T then u t else 0) = u t
          exact ite_eq_left ht
        rw [hstrip]
      change Tendsto V (𝓝[Icc 0 T] t) (𝓝 (V t))
      simpa only [V, htarget] using hLp
    have hpair : ContinuousOn (fun s => inner ℝ v (V s)) (Icc 0 T) := by
      change ContinuousOn ((innerSL ℝ v) ∘ V) (Icc 0 T)
      have hcomp := (innerSL ℝ v).continuous.continuousOn.comp hV
        (fun _ _ => Set.mem_univ _)
      exact hcomp
    have hpairEq (s : ℝ) (hs : s ∈ Icc 0 T) :
        (∫ x, v x * u s x ∂μ) = inner ℝ v (V s) := by
      rw [L2.inner_def]
      have hVeq : V s = (hmem s hs).toLp (u s) := by
        apply MemLp.toLp_congr (hmemStrip s) (hmem s hs)
        filter_upwards [] with x
        have hstrip : uStrip s = u s := by
          change (if s ∈ Icc 0 T then u s else 0) = u s
          exact ite_eq_left hs
        rw [hstrip]
      rw [hVeq]
      apply integral_congr_ae
      filter_upwards [(hmem s hs).coeFn_toLp] with x hu
      rw [hu, Real.inner_apply]
    simpa only [Function.comp_apply, innerSL_apply_apply ℝ] using
      hpair.congr fun s hs => hpairEq s hs

/-- The difference of two solution records inherits bounded difference data and the strip `L∞` bound
required by the local chain rule (the positive part energy step in the proof of Lemma
(ca:lem:pde-kinetic-evolution)). -/
theorem pdeKineticEvolutionPositivePartEnergyDifferenceBounds
    {d : ℕ} (U : Pos d → ℝ) (γ ε T : ℝ)
    (f₁ f₂ : Phase d → ℝ) (g₁ g₂ : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ) (u₁ u₂ : ℝ → Phase d → ℝ)
    (hu₁ : GKEK.IsKineticCauchySolution .forward U γ ε T f₁ g₁ κ u₁)
    (hu₂ : GKEK.IsKineticCauchySolution .forward U γ ε T f₂ g₂ κ u₂) :
    GKEK.IsBoundedKineticCauchyData T (fun x => f₁ x - f₂ x)
        (fun z => g₁ z - g₂ z) κ ∧
      EssentiallyBoundedOn volume (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))
        (fun z => u₁ z.1 z.2 - u₂ z.1 z.2) := by
  rcases hu₁.data.2 with ⟨hf₁, hg₁, hκ, hκnonneg⟩
  rcases hu₂.data.2 with ⟨hf₂, hg₂, _, _⟩
  refine ⟨⟨hf₁.sub hf₂, hg₁.sub hg₂, hκ, hκnonneg⟩, ?_⟩
  change MemLp (Function.uncurry u₁ - Function.uncurry u₂) ⊤
    (volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (Phase d))))
  exact hu₁.bounded.sub hu₂.bounded

/-- The difference of two solution records is weakly continuous as a Gibbs `L²`-valued
representative (the positive part energy step in the proof of Lemma (ca:lem:pde-kinetic-evolution)).
-/
theorem pdeKineticEvolutionPositivePartEnergyDifferenceWeakContinuity
    {d : ℕ} (U : Pos d → ℝ) (γ ε T : ℝ)
    (f₁ f₂ : Phase d → ℝ) (g₁ g₂ : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ) (u₁ u₂ : ℝ → Phase d → ℝ)
    (hu₁ : GKEK.IsKineticCauchySolution .forward U γ ε T f₁ g₁ κ u₁)
    (hu₂ : GKEK.IsKineticCauchySolution .forward U γ ε T f₂ g₂ κ u₂) :
    GKEK.Internal.Cauchy.WeaklyContinuousL2OnStrip U ε T
      (fun t x => u₁ t x - u₂ t x) := by
  let μ : Measure (Phase d) := GKEK.gibbs U ε
  let hcont₁ := pdeKineticEvolutionPositivePartEnergySolutionWeakContinuity
    U γ ε T f₁ g₁ κ u₁ hu₁
  let hcont₂ := pdeKineticEvolutionPositivePartEnergySolutionWeakContinuity
    U γ ε T f₂ g₂ κ u₂ hu₂
  refine ⟨?_, ?_⟩
  · intro t ht
    exact (hcont₁.1 t ht).sub (hcont₂.1 t ht)
  · intro v
    let P₁ : ℝ → ℝ := fun t => ∫ x, v x * u₁ t x ∂μ
    let P₂ : ℝ → ℝ := fun t => ∫ x, v x * u₂ t x ∂μ
    let Q : ℝ → ℝ := fun t => ∫ x, v x * (u₁ t x - u₂ t x) ∂μ
    have hP₁ : ContinuousOn P₁ (Icc 0 T) := by
      simpa [P₁, μ] using hcont₁.2 v
    have hP₂ : ContinuousOn P₂ (Icc 0 T) := by
      simpa [P₂, μ] using hcont₂.2 v
    have hQeq (t : ℝ) (ht : t ∈ Icc 0 T) : Q t = P₁ t - P₂ t := by
      have hv : MemLp (fun x : Phase d => v x) 2 μ := Lp.memLp v
      have hi₁ : Integrable (fun x => v x * u₁ t x) μ :=
        hv.integrable_mul (hcont₁.1 t ht)
      have hi₂ : Integrable (fun x => v x * u₂ t x) μ :=
        hv.integrable_mul (hcont₂.1 t ht)
      calc
        Q t = ∫ x, (v x * u₁ t x - v x * u₂ t x) ∂μ := by
          apply integral_congr_ae
          filter_upwards [] with x
          ring
        _ = (∫ x, v x * u₁ t x ∂μ) - ∫ x, v x * u₂ t x ∂μ := integral_sub hi₁ hi₂
        _ = P₁ t - P₂ t := rfl
    have hQ : ContinuousOn Q (Icc 0 T) := (hP₁.sub hP₂).congr hQeq
    simpa only [μ] using hQ

/-- The difference of two bounded solution records satisfies the weighted weak equation (the
positive part energy step in the proof of Lemma (ca:lem:pde-kinetic-evolution)). -/
theorem pdeKineticEvolutionPositivePartEnergyDifferenceWeakForm
    {d : ℕ} (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (f₁ f₂ : Phase d → ℝ) (g₁ g₂ : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ) (u₁ u₂ : ℝ → Phase d → ℝ)
    (hu₁ : GKEK.IsKineticCauchySolution .forward U γ ε T f₁ g₁ κ u₁)
    (hu₂ : GKEK.IsKineticCauchySolution .forward U γ ε T f₂ g₂ κ u₂) :
    GKEK.KineticCauchyWeakForm .forward U γ ε T
      (fun x => f₁ x - f₂ x) (fun z => g₁ z - g₂ z) κ
      (fun t x => u₁ t x - u₂ t x) := by
  classical
  let D : Set (ℝ × Phase d) := Ioo 0 T ×ˢ Set.univ
  let μ : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  let ν : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (volume : Measure (Phase d))
  rcases hu₁.data.2 with ⟨hf₁, hg₁, hκ, hκnonneg⟩
  rcases hu₂.data.2 with ⟨hf₂, hg₂, _, _⟩
  have hf₁vol : MemLp f₁ ⊤ volume := by
    simpa [EssentiallyBoundedOn, Measure.restrict_univ] using hf₁
  have hf₂vol : MemLp f₂ ⊤ volume := by
    simpa [EssentiallyBoundedOn, Measure.restrict_univ] using hf₂
  change MemLp g₁ ⊤ (volume.restrict D) at hg₁
  change MemLp g₂ ⊤ (volume.restrict D) at hg₂
  have hκvol : MemLp κ ⊤ volume := by
    simpa [EssentiallyBoundedOn, Measure.restrict_univ] using hκ
  have hGibbsLe : GKEK.gibbs U ε ≤ volume := by
    rw [GKEK.gibbs]
    calc
      volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤
          volume.withDensity (fun _ => (1 : ℝ≥0∞)) := by
        apply withDensity_mono
        filter_upwards [] with x
        rw [ENNReal.ofReal_le_one]
        apply Real.exp_le_one_iff.mpr
        have hham : 0 ≤ GKEK.ham U x := by
          unfold GKEK.ham
          positivity [hU0 x.q]
        have harg : -GKEK.ham U x / ε = -(GKEK.ham U x / ε) := by ring
        rw [harg]
        exact neg_nonpos.mpr (div_nonneg hham hε.le)
      _ = volume := by simp
  have hμleν : μ ≤ ν := by
    dsimp [μ, ν]
    exact Measure.prod_mono le_rfl hGibbsLe
  have hνeq : ν = volume.restrict D := by
    rw [Measure.volume_eq_prod ℝ (Phase d)]
    simpa [ν, D] using
      (Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume)
        (Ioo 0 T))
  have hμleD : μ ≤ volume.restrict D := by
    rw [← hνeq]
    exact hμleν
  have hμleVol : μ ≤ volume := by
    calc
      μ ≤ ν := hμleν
      _ = volume.restrict D := hνeq
      _ ≤ volume := Measure.restrict_le_self
  have hμleVolProd : μ ≤ volume.prod (volume : Measure (Phase d)) := by
    rw [← Measure.volume_eq_prod ℝ (Phase d)]
    exact hμleVol
  haveI instPositivePartEnergyTimeFinite : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top
  haveI instPositivePartEnergyGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  haveI instPositivePartEnergyGibbsLocallyFinite :
      IsLocallyFiniteMeasure (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    exact IsLocallyFiniteMeasure.withDensity_ofReal
      (pdeKineticEvolutionPositivePartEnergyGibbsDensityContinuous U ε hLip)
  haveI instPositivePartEnergyStripLocallyFinite : IsLocallyFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  have hκGibbs : MemLp κ ⊤ (GKEK.gibbs U ε) := hκvol.mono_measure hGibbsLe
  have hκμ : MemLp (fun z : ℝ × Phase d => κ z.2) ⊤ μ := by
    simpa [μ] using hκGibbs.comp_snd (volume.restrict (Ioo 0 T))
  have hgraph₁ := hu₁.graph
  have hgraph₂ := hu₂.graph
  rcases hgraph₁ with ⟨H₁, hu₁μ, hH₁μ, _⟩
  rcases hgraph₂ with ⟨H₂, hu₂μ, hH₂μ, _⟩
  intro ψ hψ
  let Kψ : Set (ℝ × Phase d) := tsupport ψ
  let B : ℝ × Phase d → ℝ := fun z =>
    -GKEK.dT ψ z - GKEK.gibbsAdjointTestOperator .forward U γ ε ψ z
  let A : ℝ × Phase d → ℝ := fun z => B z + κ z.2 * ψ z
  have hKψ : IsCompact Kψ := hψ.1.2
  have hLipAll : LocallyLipschitzOn (Set.univ : Set (Pos d)) U := by
    simpa [LocallyLipschitzOn, LocallyLipschitz] using hLip
  have hLipImage : LocallyLipschitzOn
      (Phase.q '' Prod.snd '' (Set.univ : Set (ℝ × Phase d))) U :=
    hLipAll.mono (Set.subset_univ _)
  obtain ⟨hBmeas, _, hBsupport, _, C, hC, hBbound⟩ :=
    weightedTestsEquivalenceParabolicOperatorData U γ ε hγ hε
      (Set.univ : Set (ℝ × Phase d)) isOpen_univ
      hLipImage .forward ψ hψ.1 (Set.subset_univ _)
  have hBsupportK : tsupport B ⊆ Kψ := by
    simpa [B, Kψ, GKEK.gibbsAdjointTestOperator] using hBsupport
  have hBK : HasCompactSupport B :=
    hKψ.of_isClosed_subset (isClosed_tsupport (f := B)) hBsupportK
  have hBboundVol : ∀ᵐ z ∂(volume.prod volume).restrict Kψ, ‖B z‖ ≤ C := by
    filter_upwards [hBbound] with z hz
    exact hz.1
  have hBboundμK : ∀ᵐ z ∂(μ.restrict Kψ), ‖B z‖ ≤ C := by
    exact (Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono le_rfl hμleVolProd)).ae_le hBboundVol
  have hBboundμ : ∀ᵐ z ∂μ, ‖B z‖ ≤ C := by
    have hOn : ∀ᵐ z ∂μ, z ∈ Kψ → ‖B z‖ ≤ C :=
      (ae_restrict_iff' hKψ.isClosed.measurableSet).mp hBboundμK
    filter_upwards [hOn] with z hz
    by_cases hzK : z ∈ Kψ
    · exact hz hzK
    · have hzB : z ∉ tsupport B := fun h => hzK (hBsupportK h)
      have hz0 : B z = 0 := by
        by_contra hne
        have hmem : z ∈ Function.support B := by
          simpa [Function.mem_support] using hne
        exact hzB (subset_tsupport B hmem)
      simpa [hz0] using hC
  have hB2 : MemLp B 2 μ := hBK.memLp_of_bound hBmeas.aestronglyMeasurable C hBboundμ
  have hψ2 : MemLp ψ 2 μ := hψ.1.1.continuous.memLp_of_hasCompactSupport hψ.1.2
  have hψ1 : MemLp ψ 1 μ := hψ.1.1.continuous.memLp_of_hasCompactSupport hψ.1.2
  have hκψ2 : MemLp (fun z : ℝ × Phase d => κ z.2 * ψ z) 2 μ := hκμ.mul hψ2
  have hA2 : MemLp A 2 μ := by
    change MemLp (B + fun z : ℝ × Phase d => κ z.2 * ψ z) 2 μ
    exact hB2.add hκψ2
  have hu₁A : Integrable (fun z : ℝ × Phase d => Function.uncurry u₁ z * A z) μ :=
    hu₁μ.integrable_mul hA2
  have hu₂A : Integrable (fun z : ℝ × Phase d => Function.uncurry u₂ z * A z) μ :=
    hu₂μ.integrable_mul hA2
  have hsource₁μ : MemLp g₁ ⊤ μ := by
    exact hg₁.mono_measure hμleD
  have hsource₂μ : MemLp g₂ ⊤ μ := by
    exact hg₂.mono_measure hμleD
  have hg₁ψ : Integrable (fun z => g₁ z * ψ z) μ := hsource₁μ.integrable_mul hψ1
  have hg₂ψ : Integrable (fun z => g₂ z * ψ z) μ := hsource₂μ.integrable_mul hψ1
  let χ : Phase d → ℝ := fun x => ψ (0, x)
  let K₀ : Set (Phase d) := Prod.snd '' Kψ
  have hK₀ : IsCompact K₀ := hKψ.image continuous_snd
  have hχcont : Continuous χ := by
    exact hψ.1.1.continuous.comp (continuous_const.prodMk continuous_id)
  have hχsupport : tsupport χ ⊆ K₀ := by
    apply closure_minimal
    · intro x hx
      have hψne : ψ (0, x) ≠ 0 := by simpa [χ, Function.mem_support] using hx
      have hzK : (0, x) ∈ Kψ := subset_tsupport ψ (by
        simpa [Function.mem_support] using hψne)
      exact ⟨(0, x), hzK, rfl⟩
    · exact hK₀.isClosed
  have hχcompact : HasCompactSupport χ :=
    hK₀.of_isClosed_subset (isClosed_tsupport (f := χ)) hχsupport
  have hf₁Gibbs : MemLp f₁ ⊤ (GKEK.gibbs U ε) := hf₁vol.mono_measure hGibbsLe
  have hf₂Gibbs : MemLp f₂ ⊤ (GKEK.gibbs U ε) := hf₂vol.mono_measure hGibbsLe
  have hχ1 : MemLp χ 1 (GKEK.gibbs U ε) :=
    hχcont.memLp_of_hasCompactSupport hχcompact
  have hf₁χ : Integrable (fun x => f₁ x * χ x) (GKEK.gibbs U ε) :=
    hf₁Gibbs.integrable_mul hχ1
  have hf₂χ : Integrable (fun x => f₂ x * χ x) (GKEK.gibbs U ε) :=
    hf₂Gibbs.integrable_mul hχ1
  have hL₁ : (∫ t in Ioo 0 T, ∫ x, u₁ t x * A (t, x)
      ∂GKEK.gibbs U ε ∂volume) = ∫ z, Function.uncurry u₁ z * A z ∂μ := by
    symm
    simpa [μ, A, B, Function.uncurry, GKEK.gibbsAdjointTestOperator] using
      integral_prod (fun z : ℝ × Phase d => Function.uncurry u₁ z * A z) hu₁A
  have hL₂ : (∫ t in Ioo 0 T, ∫ x, u₂ t x * A (t, x)
      ∂GKEK.gibbs U ε ∂volume) = ∫ z, Function.uncurry u₂ z * A z ∂μ := by
    symm
    simpa [μ, A, B, Function.uncurry, GKEK.gibbsAdjointTestOperator] using
      integral_prod (fun z : ℝ × Phase d => Function.uncurry u₂ z * A z) hu₂A
  have hS₁ : (∫ t in Ioo 0 T, ∫ x, g₁ (t, x) * ψ (t, x)
      ∂GKEK.gibbs U ε ∂volume) = ∫ z, g₁ z * ψ z ∂μ := by
    symm
    simpa [μ] using integral_prod (fun z : ℝ × Phase d => g₁ z * ψ z) hg₁ψ
  have hS₂ : (∫ t in Ioo 0 T, ∫ x, g₂ (t, x) * ψ (t, x)
      ∂GKEK.gibbs U ε ∂volume) = ∫ z, g₂ z * ψ z ∂μ := by
    symm
    simpa [μ] using integral_prod (fun z : ℝ × Phase d => g₂ z * ψ z) hg₂ψ
  have hweak₁ := hu₁.weak ψ hψ
  have hweak₂ := hu₂.weak ψ hψ
  have hweak₁' : ∫ z, Function.uncurry u₁ z * A z ∂μ =
      (∫ z, g₁ z * ψ z ∂μ) + ∫ x, f₁ x * χ x ∂GKEK.gibbs U ε := by
    calc
      _ = ∫ t in Ioo 0 T, ∫ x, u₁ t x * A (t, x)
          ∂GKEK.gibbs U ε ∂volume := hL₁.symm
      _ = _ := by simpa [A, B, χ, GKEK.gibbsAdjointTestOperator] using hweak₁
      _ = _ := by rw [hS₁]
  have hweak₂' : ∫ z, Function.uncurry u₂ z * A z ∂μ =
      (∫ z, g₂ z * ψ z ∂μ) + ∫ x, f₂ x * χ x ∂GKEK.gibbs U ε := by
    calc
      _ = ∫ t in Ioo 0 T, ∫ x, u₂ t x * A (t, x)
          ∂GKEK.gibbs U ε ∂volume := hL₂.symm
      _ = _ := by simpa [A, B, χ, GKEK.gibbsAdjointTestOperator] using hweak₂
      _ = _ := by rw [hS₂]
  have hLsub : (∫ z, Function.uncurry u₁ z * A z ∂μ) -
      ∫ z, Function.uncurry u₂ z * A z ∂μ =
        ∫ z, (Function.uncurry u₁ z - Function.uncurry u₂ z) * A z ∂μ := by
    rw [← integral_sub hu₁A hu₂A]
    apply integral_congr_ae
    filter_upwards [] with z
    ring
  have hSsub : (∫ z, g₁ z * ψ z ∂μ) - ∫ z, g₂ z * ψ z ∂μ =
      ∫ z, (g₁ z - g₂ z) * ψ z ∂μ := by
    rw [← integral_sub hg₁ψ hg₂ψ]
    apply integral_congr_ae
    filter_upwards [] with z
    ring
  have hχsub : (∫ x, f₁ x * χ x ∂GKEK.gibbs U ε) -
      ∫ x, f₂ x * χ x ∂GKEK.gibbs U ε =
        ∫ x, (f₁ x - f₂ x) * χ x ∂GKEK.gibbs U ε := by
    rw [← integral_sub hf₁χ hf₂χ]
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  have huDiffμ : MemLp (Function.uncurry u₁ - Function.uncurry u₂) 2 μ :=
    hu₁μ.sub hu₂μ
  have hLdiff : (∫ t in Ioo 0 T, ∫ x, (u₁ t x - u₂ t x) * A (t, x)
      ∂GKEK.gibbs U ε ∂volume) =
        ∫ z, (Function.uncurry u₁ z - Function.uncurry u₂ z) * A z ∂μ := by
    symm
    simpa [μ, A, B, Function.uncurry, GKEK.gibbsAdjointTestOperator] using
      integral_prod
        (fun z : ℝ × Phase d => (Function.uncurry u₁ z - Function.uncurry u₂ z) * A z)
        (huDiffμ.integrable_mul hA2)
  have hgDiffμ : MemLp (fun z : ℝ × Phase d => g₁ z - g₂ z) ⊤ μ :=
    hsource₁μ.sub hsource₂μ
  have hgDiffψ : Integrable (fun z : ℝ × Phase d => (g₁ z - g₂ z) * ψ z) μ :=
    hgDiffμ.integrable_mul hψ1
  have hSdiff : (∫ t in Ioo 0 T, ∫ x, (g₁ (t, x) - g₂ (t, x)) * ψ (t, x)
      ∂GKEK.gibbs U ε ∂volume) =
        ∫ z, (g₁ z - g₂ z) * ψ z ∂μ := by
    symm
    simpa [μ] using
      integral_prod (fun z : ℝ × Phase d => (g₁ z - g₂ z) * ψ z) hgDiffψ
  calc
    _ = ∫ z, (Function.uncurry u₁ z - Function.uncurry u₂ z) * A z ∂μ := hLdiff
    _ = (∫ z, Function.uncurry u₁ z * A z ∂μ) -
        ∫ z, Function.uncurry u₂ z * A z ∂μ := hLsub.symm
    _ = ((∫ z, g₁ z * ψ z ∂μ) + ∫ x, f₁ x * χ x ∂GKEK.gibbs U ε) -
        ((∫ z, g₂ z * ψ z ∂μ) + ∫ x, f₂ x * χ x ∂GKEK.gibbs U ε) := by
      rw [hweak₁', hweak₂']
    _ = (∫ z, (g₁ z - g₂ z) * ψ z ∂μ) +
        ∫ x, (f₁ x - f₂ x) * χ x ∂GKEK.gibbs U ε := by
      rw [← hSsub, ← hχsub]
      ring
    _ = ∫ t in Ioo 0 T, ∫ x, (g₁ (t, x) - g₂ (t, x)) * ψ (t, x)
        ∂GKEK.gibbs U ε ∂volume +
        ∫ x, (f₁ x - f₂ x) * ψ (0, x) ∂GKEK.gibbs U ε := by
      rw [← hSdiff]

private theorem pdeKineticEvolutionPositivePartEnergyMomentumPartialEqLineDeriv
    {d : ℕ} (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d)
    (z : ℝ × Phase d) :
    GKEK.spacetimeMomentumPartial ψ i z =
      lineDeriv ℝ ψ z (0, Phase.mk 0 (EuclideanSpace.single i 1)) := by
  let e : Pos d := EuclideanSpace.single i 1
  let slice : Pos d → ℝ := fun p => ψ (z.1, Phase.mk z.2.q p)
  let direction : ℝ × Phase d := (0, Phase.mk 0 e)
  have hphase : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk z.2.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hmap : ContDiff ℝ ∞ (fun p : Pos d => (z.1, Phase.mk z.2.q p)) :=
    contDiff_const.prodMk hphase
  have hsliceCD : ContDiff ℝ ∞ slice := hψ.comp hmap
  have hslice : DifferentiableAt ℝ slice z.2.p :=
    (hsliceCD.differentiable (by simp)).differentiableAt
  have hcurve : HasDerivAt (fun t : ℝ => z.2.p + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z.2.p
  have hslice0 : z.2.p + (0 : ℝ) • e = z.2.p := by simp
  have hslice' : DifferentiableAt ℝ slice (z.2.p + (0 : ℝ) • e) := by
    simpa only [hslice0] using hslice
  have hcomp := hslice'.hasFDerivAt.comp_hasDerivAt 0 hcurve
  have hpath (t : ℝ) :
      z + t • direction = (z.1, Phase.mk z.2.q (z.2.p + t • e)) := by
    apply Prod.ext
    · simp [direction]
    · apply (WithLp.equiv 2 (Pos d × Pos d)).injective
      apply Prod.ext <;> simp [direction, Phase.mk, Phase.q, Phase.p, e,
        WithLp.ofLp_add, WithLp.ofLp_smul]
  have hline : HasDerivAt (fun t : ℝ => ψ (z + t • direction))
      (fderiv ℝ slice z.2.p e) 0 := by
    convert hcomp using 1
    · funext t
      exact congrArg ψ (hpath t)
    · simp
  change fderiv ℝ slice z.2.p e = _
  rw [← hline.deriv]
  rfl

private theorem pdeKineticEvolutionPositivePartEnergyMomentumPartialContDiff
    {d : ℕ} (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d) :
    ContDiff ℝ ∞ (fun z => GKEK.spacetimeMomentumPartial ψ i z) := by
  let f : (ℝ × Phase d) → Pos d → ℝ := fun z p => ψ (z.1, Phase.mk z.2.q p)
  have hq : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.q) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
      (WithLp.ofLp z.2).1)
    exact WithLp.contDiff_ofLp.fst.comp (by fun_prop)
  have hq' : ContDiff ℝ ∞ (fun z : (ℝ × Phase d) × Pos d => z.1.2.q) := hq.comp (by fun_prop)
  have hpair : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => (z.1.2.q, z.2)) := hq'.prodMk (by fun_prop)
  have hphase : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => Phase.mk z.1.2.q z.2) := by
    change ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => WithLp.toLp 2 (z.1.2.q, z.2))
    exact WithLp.contDiff_toLp.comp hpair
  have hmap : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => (z.1.1, Phase.mk z.1.2.q z.2)) := by
    exact (contDiff_fst.comp contDiff_fst).prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := hψ.comp hmap
  have hp : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.p) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
      (WithLp.ofLp z.2).2)
    exact WithLp.contDiff_ofLp.snd.comp (by fun_prop)
  have hk : ContDiff ℝ ∞
      (fun _ : ℝ × Phase d => EuclideanSpace.single i (1 : ℝ)) := contDiff_const
  have hpartial := hjoint.fderiv_apply hp hk (by simp)
  simpa [GKEK.spacetimeMomentumPartial, f] using hpartial

private theorem pdeKineticEvolutionPositivePartEnergyMomentumPartialZeroOutside
    {d : ℕ} (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) (i : Fin d)
    (hz : z ∉ tsupport ψ) : GKEK.spacetimeMomentumPartial ψ i z = 0 := by
  let slice : Pos d → ℝ := fun p => ψ (z.1, Phase.mk z.2.q p)
  let map : Pos d → ℝ × Phase d := fun p => (z.1, Phase.mk z.2.q p)
  have hphase : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk z.2.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hmap : Continuous map := continuous_const.prodMk hphase.continuous
  have hslice : z.2.p ∉ tsupport slice := by
    intro hp
    have hpull : z.2.p ∈ map ⁻¹' tsupport ψ := tsupport_comp_subset_preimage ψ hmap hp
    have hmk : Phase.mk z.2.q z.2.p = z.2 := by
      apply (WithLp.equiv 2 (Pos d × Pos d)).injective
      apply Prod.ext
      · simp [Phase.mk, Phase.q, Phase.p, WithLp.equiv_apply, WithLp.ofLp_fst]
      · simp [Phase.mk, Phase.q, Phase.p, WithLp.equiv_apply, WithLp.ofLp_snd]
    exact hz (by simpa [map, hmk] using hpull)
  change fderiv ℝ slice z.2.p (EuclideanSpace.single i 1) = 0
  rw [fderiv_of_notMem_tsupport ℝ hslice]
  simp

private theorem pdeKineticEvolutionPositivePartEnergyPartialTsupport
    {d : ℕ} (ψ : ℝ × Phase d → ℝ) (i : Fin d) :
    tsupport (fun z => GKEK.spacetimeMomentumPartial ψ i z) ⊆ tsupport ψ := by
  change closure (Function.support fun z => GKEK.spacetimeMomentumPartial ψ i z) ⊆ _
  apply closure_minimal
  · intro z hz
    by_contra hzψ
    have hzero := pdeKineticEvolutionPositivePartEnergyMomentumPartialZeroOutside ψ z i hzψ
    have hne : GKEK.spacetimeMomentumPartial ψ i z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne hzero
  · exact isClosed_tsupport (f := ψ)

private theorem pdeKineticEvolutionPositivePartEnergyLocallyIntegrable
    {d : ℕ} {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (D : Set (ℝ × Phase d)) (hD : IsOpen D) (f : ℝ × Phase d → β)
    (hf : LocallyMemLpOn volume D f) : LocallyIntegrableOn f D volume := by
  apply (locallyIntegrableOn_iff
    (hs := ⟨D, Set.univ, hD, isClosed_univ, by simp⟩)).2
  intro K hKD hK
  haveI instPositivePartEnergyFiniteRestrict : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKD).integrable (by norm_num)

private theorem pdeKineticEvolutionPositivePartEnergyComponentLine
    {d : ℕ} {D : Set (ℝ × Phase d)} (hD : IsOpen D)
    {u : ℝ × Phase d → ℝ} {G : ℝ × Phase d → Pos d}
    (hweak : HasWeakMomentumGradientSpacetimeOn D u G) (i : Fin d) :
    TauCeti.HasWeakLineDerivOn volume ⟨D, hD⟩ u (fun z => G z i)
      (0, Phase.mk 0 (EuclideanSpace.single i 1)) := by
  have huLoc := pdeKineticEvolutionPositivePartEnergyLocallyIntegrable D hD u hweak.2.2.1
  have hGCoordMem : LocallyMemLpOn volume D (fun z => G z i) := by
    intro K hK hKD
    let coord : Pos d →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have hproj := (hweak.2.2.2.1 K hK hKD).continuousLinearMap_comp coord
    simpa [coord, EuclideanSpace.proj, PiLp.proj_apply] using hproj
  have hGLoc := pdeKineticEvolutionPositivePartEnergyLocallyIntegrable D hD
    (fun z => G z i) hGCoordMem
  apply (TauCeti.hasWeakLineDerivOn_iff_testFunction (μ := volume)
    (Ω := ⟨D, hD⟩) (u := u) (u' := fun z => G z i)
    (v := (0, Phase.mk 0 (EuclideanSpace.single i 1)))).2
  refine ⟨inferInstance, huLoc, hGLoc, ?_⟩
  intro φ
  have hφ : IsSmoothCompactTimePhaseTest (φ : ℝ × Phase d → ℝ) :=
    ⟨φ.contDiff, φ.hasCompactSupport⟩
  have hid := hweak.2.2.2.2 φ hφ φ.tsupport_subset i
  have hid' :
      ∫ z in D, lineDeriv ℝ (φ : ℝ × Phase d → ℝ) z
          (0, Phase.mk 0 (EuclideanSpace.single i 1)) * u z ∂volume =
        -∫ z in D, φ z * G z i ∂volume := by
    calc
      _ = ∫ z in D, u z * GKEK.spacetimeMomentumPartial
            (φ : ℝ × Phase d → ℝ) i z ∂volume := by
          apply setIntegral_congr_fun hD.measurableSet
          intro z hz
          have hpart := pdeKineticEvolutionPositivePartEnergyMomentumPartialEqLineDeriv
            (φ : ℝ × Phase d → ℝ) φ.contDiff i z
          change lineDeriv ℝ (φ : ℝ × Phase d → ℝ) z
              (0, Phase.mk 0 (EuclideanSpace.single i 1)) * u z =
            u z * GKEK.spacetimeMomentumPartial
              (φ : ℝ × Phase d → ℝ) i z
          rw [hpart]
          ring
      _ = -∫ z in D, G z i * φ z ∂volume := hid
      _ = -∫ z in D, φ z * G z i ∂volume := by
          congr 1
          apply setIntegral_congr_fun hD.measurableSet
          intro z hz
          ring
  calc
    ∫ z, lineDeriv ℝ (φ : ℝ × Phase d → ℝ) z
        (0, Phase.mk 0 (EuclideanSpace.single i 1)) • u z ∂volume =
      ∫ z in D, lineDeriv ℝ (φ : ℝ × Phase d → ℝ) z
        (0, Phase.mk 0 (EuclideanSpace.single i 1)) • u z ∂volume := by
          symm
          exact TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
            φ (0, Phase.mk 0 (EuclideanSpace.single i 1))
    _ = -∫ z in D, φ z • (G z i) ∂volume := by
          simpa only [smul_eq_mul] using hid'
    _ = -∫ z, φ z • (G z i) ∂volume := by
          congr 1
          exact TauCeti.setIntegral_smul_eq_integral_smul
            (μ := volume) (Ω := ⟨D, hD⟩) (w := fun z => G z i) φ

/-- The supplied spacetime momentum gradients subtract to a weak gradient of the solution difference
(the positive part energy step in the proof of Lemma (ca:lem:pde-kinetic-evolution)). -/
theorem pdeKineticEvolutionPositivePartEnergyDifferenceGradient
    {d : ℕ} {D : Set (ℝ × Phase d)}
    (u v : ℝ × Phase d → ℝ) (G H : ℝ × Phase d → Pos d)
    (hu : HasWeakMomentumGradientSpacetimeOn D u G)
    (hv : HasWeakMomentumGradientSpacetimeOn D v H) :
    HasWeakMomentumGradientSpacetimeOn D (fun z => u z - v z)
      (fun z => G z - H z) := by
  rcases hu with ⟨hD, hGsm, huLoc, hGLoc, huWeak⟩
  rcases hv with ⟨_, hHsm, hvLoc, hHLoc, hvWeak⟩
  refine ⟨hD, hGsm.sub hHsm, ?_, ?_, ?_⟩
  · intro K hK hKD
    exact (huLoc K hK hKD).sub (hvLoc K hK hKD)
  · intro K hK hKD
    exact (hGLoc K hK hKD).sub (hHLoc K hK hKD)
  · intro ψ hψ hψD i
    let partialPsi : ℝ × Phase d → ℝ := fun z => GKEK.spacetimeMomentumPartial ψ i z
    let leftU : ℝ × Phase d → ℝ := fun z => u z * partialPsi z
    let leftV : ℝ × Phase d → ℝ := fun z => v z * partialPsi z
    let rightG : ℝ × Phase d → ℝ := fun z => G z i * ψ z
    let rightH : ℝ × Phase d → ℝ := fun z => H z i * ψ z
    have hpartialPsiCD : ContDiff ℝ ∞ partialPsi := by
      dsimp [partialPsi]
      exact pdeKineticEvolutionPositivePartEnergyMomentumPartialContDiff ψ hψ.1 i
    have hDlocU := pdeKineticEvolutionPositivePartEnergyLocallyIntegrable D hD u huLoc
    have hDlocV := pdeKineticEvolutionPositivePartEnergyLocallyIntegrable D hD v hvLoc
    have hDlocG := pdeKineticEvolutionPositivePartEnergyLocallyIntegrable D hD G hGLoc
    have hDlocH := pdeKineticEvolutionPositivePartEnergyLocallyIntegrable D hD H hHLoc
    have hleftULoc : LocallyIntegrableOn leftU D volume :=
      hDlocU.mul_continuousOn hpartialPsiCD.continuous.continuousOn hD.isLocallyClosed
    have hleftVLoc : LocallyIntegrableOn leftV D volume :=
      hDlocV.mul_continuousOn hpartialPsiCD.continuous.continuousOn hD.isLocallyClosed
    let eval : Pos d →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have hcoordG : LocallyIntegrableOn (fun z => G z i) D volume := by
      have h := eval.locallyIntegrableOn_comp hDlocG
      change LocallyIntegrableOn (fun z => eval (G z)) D volume at h
      exact h
    have hcoordH : LocallyIntegrableOn (fun z => H z i) D volume := by
      have h := eval.locallyIntegrableOn_comp hDlocH
      change LocallyIntegrableOn (fun z => eval (H z)) D volume at h
      exact h
    have hrightGLoc : LocallyIntegrableOn rightG D volume :=
      hcoordG.mul_continuousOn hψ.1.continuous.continuousOn hD.isLocallyClosed
    have hrightHLoc : LocallyIntegrableOn rightH D volume :=
      hcoordH.mul_continuousOn hψ.1.continuous.continuousOn hD.isLocallyClosed
    let K : Set (ℝ × Phase d) := tsupport ψ
    have hKcompact : IsCompact K := by simpa [K, HasCompactSupport] using hψ.2
    have hKD : K ⊆ D := by simpa [K] using hψD
    have hleftUOn : IntegrableOn leftU K volume :=
      hleftULoc.integrableOn_compact_subset hKD hKcompact
    have hleftVOn : IntegrableOn leftV K volume :=
      hleftVLoc.integrableOn_compact_subset hKD hKcompact
    have hrightGOn : IntegrableOn rightG K volume :=
      hrightGLoc.integrableOn_compact_subset hKD hKcompact
    have hrightHOn : IntegrableOn rightH K volume :=
      hrightHLoc.integrableOn_compact_subset hKD hKcompact
    have hleftUSupport : Function.support leftU ⊆ K := by
      change Function.support (fun z => u z * partialPsi z) ⊆ tsupport ψ
      exact (subset_tsupport _).trans
        (tsupport_mul_subset_right.trans
          (pdeKineticEvolutionPositivePartEnergyPartialTsupport ψ i))
    have hleftVSupport : Function.support leftV ⊆ K := by
      change Function.support (fun z => v z * partialPsi z) ⊆ tsupport ψ
      exact (subset_tsupport _).trans
        (tsupport_mul_subset_right.trans
          (pdeKineticEvolutionPositivePartEnergyPartialTsupport ψ i))
    have hrightGSupport : Function.support rightG ⊆ K := by
      change Function.support (fun z => G z i * ψ z) ⊆ tsupport ψ
      exact (subset_tsupport _).trans tsupport_mul_subset_right
    have hrightHSupport : Function.support rightH ⊆ K := by
      change Function.support (fun z => H z i * ψ z) ⊆ tsupport ψ
      exact (subset_tsupport _).trans tsupport_mul_subset_right
    have hleftUInt : IntegrableOn leftU D volume := by
      exact ((integrableOn_iff_integrable_of_support_subset hleftUSupport).mp hleftUOn).integrableOn
    have hleftVInt : IntegrableOn leftV D volume := by
      exact ((integrableOn_iff_integrable_of_support_subset hleftVSupport).mp hleftVOn).integrableOn
    have hrightGInt : IntegrableOn rightG D volume := by
      exact
        ((integrableOn_iff_integrable_of_support_subset hrightGSupport).mp
          hrightGOn).integrableOn
    have hrightHInt : IntegrableOn rightH D volume := by
      exact
        ((integrableOn_iff_integrable_of_support_subset hrightHSupport).mp
          hrightHOn).integrableOn
    have hrightSub :
        (fun z => (G z - H z) i * ψ z) = fun z => rightG z - rightH z := by
      funext z
      simp [rightG, rightH, sub_mul]
    calc
      ∫ z in D, (u z - v z) * GKEK.spacetimeMomentumPartial ψ i z ∂volume =
          (∫ z in D, leftU z ∂volume) - ∫ z in D, leftV z ∂volume := by
            rw [← integral_sub hleftUInt hleftVInt]
            apply integral_congr_ae
            filter_upwards with z
            simp [leftU, leftV, partialPsi, sub_mul]
      _ = (-∫ z in D, rightG z ∂volume) - (-∫ z in D, rightH z ∂volume) := by
            rw [huWeak ψ hψ hψD i, hvWeak ψ hψ hψD i]
      _ = -∫ z in D, (G z - H z) i * ψ z ∂volume := by
            rw [hrightSub, integral_sub hrightGInt hrightHInt]
            ring

/-- The supplied difference gradient inherits the weighted global `L²` bound from the two solution
graph records, by uniqueness of the local weak momentum derivatives (the positive part energy step
in the proof of Lemma (ca:lem:pde-kinetic-evolution)). -/
theorem pdeKineticEvolutionPositivePartEnergyDifferenceGradientMemLp
    {d : ℕ} (U : Pos d → ℝ) (γ ε T : ℝ) (hε : 0 < ε)
    (hU0 : ∀ q, 0 ≤ U q)
    (f₁ f₂ : Phase d → ℝ) (g₁ g₂ : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u₁ u₂ : ℝ → Phase d → ℝ) (G₁ G₂ : ℝ × Phase d → Pos d)
    (hu₁ : GKEK.IsKineticCauchySolution .forward U γ ε T f₁ g₁ κ u₁)
    (hu₂ : GKEK.IsKineticCauchySolution .forward U γ ε T f₂ g₂ κ u₂)
    (hG₁ : HasWeakMomentumGradientSpacetimeOn (Ioo 0 T ×ˢ Set.univ)
      (Function.uncurry u₁) G₁)
    (hG₂ : HasWeakMomentumGradientSpacetimeOn (Ioo 0 T ×ˢ Set.univ)
      (Function.uncurry u₂) G₂) :
    MemLp (fun z => G₁ z - G₂ z) 2
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
  let D : Set (ℝ × Phase d) := Ioo 0 T ×ˢ Set.univ
  let μ : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  let ν : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (volume : Measure (Phase d))
  have hGibbsLe : GKEK.gibbs U ε ≤ volume := by
    rw [GKEK.gibbs]
    calc
      volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤
          volume.withDensity (fun _ => (1 : ℝ≥0∞)) := by
        apply withDensity_mono
        filter_upwards [] with x
        rw [ENNReal.ofReal_le_one]
        apply Real.exp_le_one_iff.mpr
        have hham : 0 ≤ GKEK.ham U x := by
          unfold GKEK.ham
          positivity [hU0 x.q]
        have harg : -GKEK.ham U x / ε = -(GKEK.ham U x / ε) := by ring
        rw [harg]
        exact neg_nonpos.mpr (div_nonneg hham hε.le)
      _ = volume := by simp
  haveI instPositivePartEnergyGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  have hμleν : μ ≤ ν := by
    dsimp [μ, ν]
    exact Measure.prod_mono le_rfl hGibbsLe
  have hνeq : ν = volume.restrict D := by
    rw [Measure.volume_eq_prod ℝ (Phase d)]
    simpa [ν, D] using
      (Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume) (Ioo 0 T))
  have hμleD : μ ≤ volume.restrict D := by
    rw [← hνeq]
    exact hμleν
  rcases hu₁.graph with ⟨H₁, hu₁μ, hH₁μ, hH₁⟩
  rcases hu₂.graph with ⟨H₂, hu₂μ, hH₂μ, hH₂⟩
  have hae₁coord : ∀ i : Fin d, (fun z => G₁ z i) =ᵐ[volume.restrict D]
      (fun z => H₁ z i) := by
    intro i
    exact (pdeKineticEvolutionPositivePartEnergyComponentLine
      (D := D) (by dsimp [D]; exact isOpen_Ioo.prod isOpen_univ) hG₁ i).ae_eq
      (pdeKineticEvolutionPositivePartEnergyComponentLine
        (D := D) (by dsimp [D]; exact isOpen_Ioo.prod isOpen_univ) hH₁ i)
  have hae₂coord : ∀ i : Fin d, (fun z => G₂ z i) =ᵐ[volume.restrict D]
      (fun z => H₂ z i) := by
    intro i
    exact (pdeKineticEvolutionPositivePartEnergyComponentLine
      (D := D) (by dsimp [D]; exact isOpen_Ioo.prod isOpen_univ) hG₂ i).ae_eq
      (pdeKineticEvolutionPositivePartEnergyComponentLine
        (D := D) (by dsimp [D]; exact isOpen_Ioo.prod isOpen_univ) hH₂ i)
  have hae₁ : G₁ =ᵐ[volume.restrict D] H₁ := by
    filter_upwards [ae_all_iff.2 hae₁coord] with z hz
    ext i
    exact hz i
  have hae₂ : G₂ =ᵐ[volume.restrict D] H₂ := by
    filter_upwards [ae_all_iff.2 hae₂coord] with z hz
    ext i
    exact hz i
  have haeDiffVol : (fun z => G₁ z - G₂ z) =ᵐ[volume.restrict D]
      (fun z => H₁ z - H₂ z) := hae₁.sub hae₂
  have haeDiffμ : (fun z => G₁ z - G₂ z) =ᵐ[μ]
      (fun z => H₁ z - H₂ z) :=
    (Measure.absolutelyContinuous_of_le hμleD).ae_le haeDiffVol
  have hHdiff : MemLp (fun z => H₁ z - H₂ z) 2 μ := by
    exact hH₁μ.sub hH₂μ
  exact (memLp_congr_ae haeDiffμ).mpr hHdiff

/-- The local regularized energy identity follows directly from two solution records and their
supplied gradients (the positive part energy step in the proof of Lemma
(ca:lem:pde-kinetic-evolution)). -/
theorem pdeKineticEvolutionPositivePartEnergyRegularizedSolutionIdentity
    {d : ℕ} (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (f₁ f₂ : Phase d → ℝ) (g₁ g₂ : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ) (u₁ u₂ : ℝ → Phase d → ℝ)
    (G₁ G₂ : ℝ × Phase d → Pos d)
    (hu₁ : GKEK.IsKineticCauchySolution .forward U γ ε T f₁ g₁ κ u₁)
    (hu₂ : GKEK.IsKineticCauchySolution .forward U γ ε T f₂ g₂ κ u₂)
    (hG₁ : HasWeakMomentumGradientSpacetimeOn (Ioo 0 T ×ˢ Set.univ)
      (Function.uncurry u₁) G₁)
    (hG₂ : HasWeakMomentumGradientSpacetimeOn (Ioo 0 T ×ˢ Set.univ)
      (Function.uncurry u₂) G₂)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (χ : Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ)
    (hχnonneg : ∀ x, 0 ≤ χ x)
    (hUloc : LocallyLipschitzOn (GKEK.projQ (tsupport χ)) U) :
    ∀ s t, 0 < s → s < t → t ≤ T →
      (∫ x, χ x * (β (u₁ t x - u₂ t x) - β (u₁ s x - u₂ s x))
        ∂GKEK.gibbs U ε) +
        γ * ε * ∫ τ in Ioo s t, ∫ x,
          χ x * deriv (deriv β) (u₁ τ x - u₂ τ x) *
            ‖(G₁ - G₂) (τ, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume +
        ∫ τ in Ioo s t, ∫ x,
          χ x * κ x * (u₁ τ x - u₂ τ x) * deriv β (u₁ τ x - u₂ τ x)
            ∂GKEK.gibbs U ε ∂volume =
      ∫ τ in Ioo s t, ∫ x,
        χ x * (g₁ (τ, x) - g₂ (τ, x)) * deriv β (u₁ τ x - u₂ τ x)
          ∂GKEK.gibbs U ε ∂volume +
        ∫ τ in Ioo s t, ∫ x,
          β (u₁ τ x - u₂ τ x) *
            GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
            ∂GKEK.gibbs U ε ∂volume := by
  have hbridge := pdeKineticEvolutionPositivePartEnergyDifferenceBounds
    U γ ε T f₁ f₂ g₁ g₂ κ u₁ u₂ hu₁ hu₂
  have hweak := pdeKineticEvolutionPositivePartEnergyDifferenceWeakForm
    U γ ε T hγ hε hLip hU0 f₁ f₂ g₁ g₂ κ u₁ u₂ hu₁ hu₂
  have hweakCont := pdeKineticEvolutionPositivePartEnergyDifferenceWeakContinuity
    U γ ε T f₁ f₂ g₁ g₂ κ u₁ u₂ hu₁ hu₂
  have hG := pdeKineticEvolutionPositivePartEnergyDifferenceGradient
    (D := Ioo 0 T ×ˢ Set.univ) (Function.uncurry u₁) (Function.uncurry u₂)
    G₁ G₂ hG₁ hG₂
  have hGmem := pdeKineticEvolutionPositivePartEnergyDifferenceGradientMemLp
    U γ ε T hε hU0 f₁ f₂ g₁ g₂ κ u₁ u₂ G₁ G₂ hu₁ hu₂ hG₁ hG₂
  exact pdeKineticEvolutionPositivePartEnergyRegularizedLocalIdentity
    hd U γ ε T hγ hε hT hLip hU0 hConf f₁ f₂ g₁ g₂ κ u₁ u₂
    hu₁.data.2 hu₂.data.2 hweak hbridge.2 hweakCont (G₁ - G₂) hG hGmem
    β hβ χ hχ hχnonneg hUloc

/-! The next coordinate adapter puts spacetime in the product form required by the directly
permitted standard Sobolev chain rule: the first factor contains time and position, and the
second is momentum. -/

private def pdeKineticEvolutionPositivePartEnergyFinOneSumEquiv (d : ℕ) :
    Fin (d + 1) ≃ Fin 1 ⊕ Fin d :=
  (finCongr (by omega : d + 1 = 1 + d)).trans finSumFinEquiv.symm

private def pdeKineticEvolutionPositivePartEnergyFinOneToReal :
    EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
  { (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toLinearEquiv with
    norm_map' := by
      intro x
      rw [EuclideanSpace.norm_eq]
      simp [PiLp.equivOfUnique, Real.sqrt_sq_eq_abs] }

private noncomputable def pdeKineticEvolutionPositivePartEnergyFinSplit (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × Pos d) := by
  letI instPositivePartEnergyFinSplitFact : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let e1 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (pdeKineticEvolutionPositivePartEnergyFinOneSumEquiv d)
  let e2 := PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2
    (fun _ : Fin 1 ⊕ Fin d => ℝ)
  let e3 := LinearIsometryEquiv.withLpProdCongr 2
    pdeKineticEvolutionPositivePartEnergyFinOneToReal (LinearIsometryEquiv.refl ℝ (Pos d))
  exact e1.trans (e2.trans e3)

private noncomputable def pdeKineticEvolutionPositivePartEnergyTimePositionEquiv (d : ℕ) :
    (ℝ × Pos d) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Pos d)).symm.trans
    (pdeKineticEvolutionPositivePartEnergyFinSplit d).symm.toContinuousLinearEquiv

private noncomputable def pdeKineticEvolutionPositivePartEnergyStdCoordEquiv (d : ℕ) :
    (ℝ × Phase d) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (d + 1)) × Pos d :=
  (ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d))).trans
    ((ContinuousLinearEquiv.prodAssoc ℝ ℝ (Pos d) (Pos d)).symm.trans
      (ContinuousLinearEquiv.prodCongr
        (pdeKineticEvolutionPositivePartEnergyTimePositionEquiv d)
        (ContinuousLinearEquiv.refl ℝ (Pos d))))

private theorem pdeKineticEvolutionPositivePartEnergyTimePositionMeasurePreserving (d : ℕ) :
    MeasurePreserving (pdeKineticEvolutionPositivePartEnergyTimePositionEquiv d)
      (volume : Measure (ℝ × Pos d)) volume := by
  let hToLp : MeasurePreserving (WithLp.toLp 2 : ℝ × Pos d → WithLp 2 (ℝ × Pos d)) :=
    WithLp.volume_preserving_toLp ℝ (Pos d)
  let hSplit : MeasurePreserving ((pdeKineticEvolutionPositivePartEnergyFinSplit d).symm :
      WithLp 2 (ℝ × Pos d) → EuclideanSpace ℝ (Fin (d + 1))) :=
    (pdeKineticEvolutionPositivePartEnergyFinSplit d).symm.measurePreserving
  have h := hSplit.comp hToLp
  change MeasurePreserving
    ((pdeKineticEvolutionPositivePartEnergyFinSplit d).symm ∘ WithLp.toLp 2)
    (volume : Measure (ℝ × Pos d)) volume
  simpa [ContinuousLinearEquiv.trans_apply] using h

private theorem pdeKineticEvolutionPositivePartEnergyStdCoordMeasurePreserving (d : ℕ) :
    MeasurePreserving (pdeKineticEvolutionPositivePartEnergyStdCoordEquiv d)
      (volume : Measure (ℝ × Phase d)) volume := by
  let phase : Phase d ≃L[ℝ] Pos d × Pos d :=
    WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
  let e1 : ℝ × Phase d → ℝ × (Pos d × Pos d) := Prod.map id phase
  have h1 : MeasurePreserving e1 volume volume := by
    change MeasurePreserving
      (Prod.map id (WithLp.ofLp : Phase d → Pos d × Pos d)) volume volume
    simpa only [Measure.volume_eq_prod] using
      (MeasurePreserving.prod (MeasurePreserving.id (volume : Measure ℝ))
        (WithLp.volume_preserving_ofLp (Pos d) (Pos d)))
  let e2 : ℝ × (Pos d × Pos d) → (ℝ × Pos d) × Pos d := MeasurableEquiv.prodAssoc.symm
  have h2 : MeasurePreserving e2
      (volume : Measure (ℝ × (Pos d × Pos d)))
      (volume : Measure ((ℝ × Pos d) × Pos d)) := by
    simpa only [Measure.volume_eq_prod, e2] using
      (measurePreserving_prodAssoc (volume : Measure ℝ)
        (volume : Measure (Pos d)) (volume : Measure (Pos d))).symm
  let e3 : (ℝ × Pos d) × Pos d → EuclideanSpace ℝ (Fin (d + 1)) × Pos d :=
    Prod.map (pdeKineticEvolutionPositivePartEnergyTimePositionEquiv d) id
  have h3 : MeasurePreserving e3 volume volume := by
    simpa only [Measure.volume_eq_prod, e3] using
      (MeasurePreserving.prod
        (pdeKineticEvolutionPositivePartEnergyTimePositionMeasurePreserving d)
        (MeasurePreserving.id (volume : Measure (Pos d))))
  have h := h3.comp (h2.comp h1)
  have heq : (pdeKineticEvolutionPositivePartEnergyStdCoordEquiv d :
      ℝ × Phase d → EuclideanSpace ℝ (Fin (d + 1)) × Pos d) = e3 ∘ e2 ∘ e1 := by
    funext z
    change (pdeKineticEvolutionPositivePartEnergyTimePositionEquiv d
      (z.1, WithLp.fst z.2), WithLp.snd z.2) =
      (pdeKineticEvolutionPositivePartEnergyTimePositionEquiv d
        (z.1, WithLp.fst z.2), WithLp.snd z.2)
    rfl
  rw [heq]
  exact h

private def pdeKineticEvolutionPositivePartEnergyMomentumDirection {d : ℕ} (i : Fin d) :
    ℝ × Phase d := (0, Phase.mk 0 (EuclideanSpace.single i 1))

private theorem pdeKineticEvolutionPositivePartEnergyStdDirectionMap {d : ℕ} (i : Fin d) :
    pdeKineticEvolutionPositivePartEnergyStdCoordEquiv d
      (pdeKineticEvolutionPositivePartEnergyMomentumDirection i) =
      (0, WithLp.toLp 2 (Pi.single i (1 : ℝ))) := by
  change (pdeKineticEvolutionPositivePartEnergyTimePositionEquiv d (0, 0),
    EuclideanSpace.single i 1) = _
  apply Prod.ext
  · simp [pdeKineticEvolutionPositivePartEnergyTimePositionEquiv,
      pdeKineticEvolutionPositivePartEnergyFinSplit,
      pdeKineticEvolutionPositivePartEnergyFinOneSumEquiv,
      pdeKineticEvolutionPositivePartEnergyFinOneToReal]
  · rfl

private theorem pdeKineticEvolutionPositivePartEnergyStdLocallyIntegrable
    {k d : ℕ} (V : TopologicalSpace.Opens
      (EuclideanSpace ℝ (Fin (k + 1)) × Pos d))
    {f : EuclideanSpace ℝ (Fin (k + 1)) × Pos d → ℝ}
    (hf : ∀ K, IsCompact K → K ⊆ (V : Set _) → MemLp f 2 (volume.restrict K)) :
    LocallyIntegrableOn f (V : Set _) volume := by
  apply (locallyIntegrableOn_iff
    (hs := ⟨(V : Set _), Set.univ, V.isOpen, isClosed_univ, by simp⟩)).2
  intro K hKV hKcompact
  letI instPositivePartEnergyStdCompactFinite :
      IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hKcompact.measure_lt_top⟩
  exact (hf K hKcompact hKV).integrable (by norm_num)

private theorem pdeKineticEvolutionPositivePartEnergyStdWeakLine
    {d : ℕ} {D : Set (ℝ × Phase d)} (hD : IsOpen D)
    {f : ℝ × Phase d → ℝ} {G : ℝ × Phase d → Pos d}
    (hG : HasWeakMomentumGradientSpacetimeOn D f G) (i : Fin d) :
    TauCeti.HasWeakLineDerivOn volume
      ⟨(pdeKineticEvolutionPositivePartEnergyStdCoordEquiv d).symm ⁻¹' D,
        hD.preimage (pdeKineticEvolutionPositivePartEnergyStdCoordEquiv d).symm.continuous⟩
      (fun y => f ((pdeKineticEvolutionPositivePartEnergyStdCoordEquiv d).symm y))
      (fun y => (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
        (G ((pdeKineticEvolutionPositivePartEnergyStdCoordEquiv d).symm y))) i)
      (0, WithLp.toLp 2 (Pi.single i (1 : ℝ))) := by
  let e := pdeKineticEvolutionPositivePartEnergyStdCoordEquiv d
  let V : Set (EuclideanSpace ℝ (Fin (d + 1)) × Pos d) := e.symm ⁻¹' D
  let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (d + 1)) × Pos d) :=
    ⟨V, hD.preimage e.symm.continuous⟩
  let DOpen : TopologicalSpace.Opens (ℝ × Phase d) := ⟨D, hD⟩
  let u : EuclideanSpace ℝ (Fin (d + 1)) × Pos d → ℝ := fun y => f (e.symm y)
  let g : EuclideanSpace ℝ (Fin (d + 1)) × Pos d → Fin d → ℝ := fun y =>
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ) (G (e.symm y))
  let v : EuclideanSpace ℝ (Fin (d + 1)) × Pos d :=
    (0, WithLp.toLp 2 (Pi.single i (1 : ℝ)))
  have hMPsymm := MeasurePreserving.symm e.toHomeomorph.toMeasurableEquiv
    (pdeKineticEvolutionPositivePartEnergyStdCoordMeasurePreserving d)
  have hUmap : Measure.map e.symm (volume.restrict V) = volume.restrict D := by
    simpa [V] using (hMPsymm.restrict_preimage hD.measurableSet).map_eq
  have hu : ∀ K, IsCompact K → K ⊆ V → MemLp u 2 (volume.restrict K) := by
    intro K hK hKV
    let KX : Set (ℝ × Phase d) := e.symm '' K
    have hKX : IsCompact KX := hK.image e.symm.continuous
    have hKXD : KX ⊆ D := by
      rintro x ⟨y, hy, rfl⟩
      simpa [V] using hKV hy
    have hMapK : Measure.map e.symm (volume.restrict K) = volume.restrict KX := by
      have hpre : e.symm ⁻¹' KX = K := by
        ext y
        simp [KX]
      rw [← hpre]
      exact (hMPsymm.restrict_preimage hKX.measurableSet).map_eq
    have hcomp : MemLp f 2 (Measure.map e.symm (volume.restrict K)) := by
      rw [hMapK]
      exact hG.2.2.1 KX hKX hKXD
    exact hcomp.comp_of_map e.symm.continuous.measurable.aemeasurable
  have hg : ∀ K, IsCompact K → K ⊆ V →
      MemLp (fun y => fun j : Fin d => g y j) 2 (volume.restrict K) := by
    intro K hK hKV
    let KX : Set (ℝ × Phase d) := e.symm '' K
    have hKX : IsCompact KX := hK.image e.symm.continuous
    have hKXD : KX ⊆ D := by
      rintro x ⟨y, hy, rfl⟩
      simpa [V] using hKV hy
    have hMapK : Measure.map e.symm (volume.restrict K) = volume.restrict KX := by
      have hpre : e.symm ⁻¹' KX = K := by
        ext y
        simp [KX]
      rw [← hpre]
      exact (hMPsymm.restrict_preimage hKX.measurableSet).map_eq
    have hcomp : MemLp G 2 (Measure.map e.symm (volume.restrict K)) := by
      rw [hMapK]
      exact hG.2.2.2.1 KX hKX hKXD
    have hcomp' := hcomp.comp_of_map e.symm.continuous.measurable.aemeasurable
    have hcomp'' := hcomp'.continuousLinearMap_comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toContinuousLinearMap
    simpa [g, PiLp.coe_continuousLinearEquiv] using hcomp''
  have hweakLine : TauCeti.HasWeakLineDerivOn volume Ω u (fun y => g y i) v := by
    have huLoc := pdeKineticEvolutionPositivePartEnergyStdLocallyIntegrable
      Ω hu
    have hGCoord : ∀ K, IsCompact K → K ⊆ V →
        MemLp (fun y => g y i) 2 (volume.restrict K) := by
      intro K hK hKV
      let π : (Fin d → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i
      have hπ := (hg K hK hKV).continuousLinearMap_comp π
      have heq : (fun y => π (fun j : Fin d => g y j)) = fun y => g y i := by
        funext y
        rfl
      exact (memLp_congr_ae (Eventually.of_forall fun y => congrFun heq y)).mp hπ
    have hGLoc := pdeKineticEvolutionPositivePartEnergyStdLocallyIntegrable Ω hGCoord
    apply (TauCeti.hasWeakLineDerivOn_iff_testFunction
      (μ := volume) (Ω := Ω) (u := u) (u' := fun y => g y i) (v := v)).2
    refine ⟨inferInstance, huLoc, hGLoc, ?_⟩
    intro ψ
    let φ := e.symm.transportTestFunction
      (show MapsTo e.symm (↑Ω) (↑DOpen) from fun _ hy => hy) ψ
    have hφ : GKEK.IsSmoothCompactTimePhaseTest (φ : ℝ × Phase d → ℝ) :=
      ⟨φ.contDiff, φ.hasCompactSupport⟩
    have hφD : tsupport (φ : ℝ × Phase d → ℝ) ⊆ D := φ.tsupport_subset
    have hidentity := hG.2.2.2.2 φ hφ hφD i
    have hleft :
        ∫ y in V, lineDeriv ℝ (ψ : _ → ℝ) y v * u y ∂volume =
          ∫ x in D, GKEK.spacetimeMomentumPartial
            (φ : ℝ × Phase d → ℝ) i x * f x ∂volume := by
      have hcomp : MeasurePreserving e.symm (volume.restrict V) (volume.restrict D) := by
        simpa [V] using hMPsymm.restrict_preimage hD.measurableSet
      have hint := hcomp.integral_comp e.symm.toHomeomorph.measurableEmbedding
        (fun x => GKEK.spacetimeMomentumPartial
          (φ : ℝ × Phase d → ℝ) i x * f x)
      have hψfun : (φ : ℝ × Phase d → ℝ) = fun x => ψ (e x) := by
        funext x
        simp [φ, ContinuousLinearEquiv.transportTestFunction_apply]
      calc
        ∫ y in V, lineDeriv ℝ (ψ : _ → ℝ) y v * u y ∂volume =
            ∫ y in V, GKEK.spacetimeMomentumPartial
              (φ : ℝ × Phase d → ℝ) i (e.symm y) * f (e.symm y) ∂volume := by
                apply setIntegral_congr_fun Ω.isOpen.measurableSet
                intro y hy
                have hdir := pdeKineticEvolutionPositivePartEnergyStdDirectionMap i
                have hpath : (fun t : ℝ => (ψ : _ → ℝ) (y + t • v)) =
                    fun t => (φ : ℝ × Phase d → ℝ)
                      (e.symm y + t •
                        pdeKineticEvolutionPositivePartEnergyMomentumDirection i) := by
                  funext t
                  rw [hψfun]
                  congr 1
                  rw [map_add, map_smul, e.apply_symm_apply, hdir]
                have hline : lineDeriv ℝ (ψ : _ → ℝ) y v =
                    GKEK.spacetimeMomentumPartial
                      (φ : ℝ × Phase d → ℝ) i (e.symm y) := by
                  change deriv (fun t : ℝ => (ψ : _ → ℝ) (y + t • v)) 0 = _
                  rw [hpath]
                  exact pdeKineticEvolutionPositivePartEnergyMomentumPartialEqLineDeriv
                    φ φ.contDiff i (e.symm y) |>.symm
                change lineDeriv ℝ (ψ : _ → ℝ) y v * u y =
                  GKEK.spacetimeMomentumPartial
                    (φ : ℝ × Phase d → ℝ) i (e.symm y) * f (e.symm y)
                rw [hline]
        _ = ∫ x in D, GKEK.spacetimeMomentumPartial
            (φ : ℝ × Phase d → ℝ) i x * f x ∂volume := hint
    have hright :
        ∫ y in V, ψ y * g y i ∂volume =
          ∫ x in D, (φ : ℝ × Phase d → ℝ) x * G x i ∂volume := by
      have hcomp : MeasurePreserving e.symm (volume.restrict V) (volume.restrict D) := by
        simpa [V] using hMPsymm.restrict_preimage hD.measurableSet
      have hint := hcomp.integral_comp e.symm.toHomeomorph.measurableEmbedding
        (fun x => (φ : ℝ × Phase d → ℝ) x * G x i)
      have hψfun : (φ : ℝ × Phase d → ℝ) = fun x => ψ (e x) := by
        funext x
        simp [φ, ContinuousLinearEquiv.transportTestFunction_apply]
      calc
        ∫ y in V, ψ y * g y i ∂volume =
            ∫ y in V, (φ : ℝ × Phase d → ℝ) (e.symm y) * G (e.symm y) i ∂volume := by
              apply setIntegral_congr_fun Ω.isOpen.measurableSet
              intro y hy
              simp [g, hψfun, e]
        _ = ∫ x in D, (φ : ℝ × Phase d → ℝ) x * G x i ∂volume := hint
    have hidentity' :
        ∫ x in D, GKEK.spacetimeMomentumPartial
          (φ : ℝ × Phase d → ℝ) i x * f x ∂volume =
          -∫ x in D, (φ : ℝ × Phase d → ℝ) x * G x i ∂volume := by
      calc
        _ = ∫ x in D, f x * GKEK.spacetimeMomentumPartial
            (φ : ℝ × Phase d → ℝ) i x ∂volume := by
              apply setIntegral_congr_fun hD.measurableSet
              intro x hx
              ring
        _ = -∫ x in D, G x i * φ x ∂volume := hidentity
        _ = -∫ x in D, φ x * G x i ∂volume := by
              congr 1
              apply setIntegral_congr_fun hD.measurableSet
              intro x hx
              ring
    have hset :
        ∫ y in V, lineDeriv ℝ (ψ : _ → ℝ) y v * u y ∂volume =
          -∫ y in V, ψ y * g y i ∂volume := by
      rw [hleft, hright]
      exact hidentity'
    calc
      ∫ y, lineDeriv ℝ (ψ : _ → ℝ) y v • u y ∂volume =
          ∫ y in V, lineDeriv ℝ (ψ : _ → ℝ) y v • u y ∂volume := by
            symm
            exact TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul ψ v
      _ = -∫ y in V, ψ y • g y i ∂volume := by simpa only [smul_eq_mul] using hset
      _ = -∫ y, ψ y • g y i ∂volume := by
            congr 1
            exact TauCeti.setIntegral_smul_eq_integral_smul
              (μ := volume) (Ω := Ω) (w := fun y => g y i) ψ
  exact hweakLine

private theorem pdeKineticEvolutionPositivePartEnergyPositivePartWeakGradient
    {d : ℕ} {D : Set (ℝ × Phase d)} (hD : IsOpen D)
    {f : ℝ × Phase d → ℝ} {G : ℝ × Phase d → Pos d}
    (hG : HasWeakMomentumGradientSpacetimeOn D f G) :
    HasWeakMomentumGradientSpacetimeOn D (fun z => max (f z) 0)
      (fun z => if 0 < f z then G z else 0) := by
  let e := pdeKineticEvolutionPositivePartEnergyStdCoordEquiv d
  let V : Set (EuclideanSpace ℝ (Fin (d + 1)) × Pos d) := e.symm ⁻¹' D
  let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (d + 1)) × Pos d) :=
    ⟨V, hD.preimage e.symm.continuous⟩
  let DOpen : TopologicalSpace.Opens (ℝ × Phase d) := ⟨D, hD⟩
  let u : EuclideanSpace ℝ (Fin (d + 1)) × Pos d → ℝ := fun y => f (e.symm y)
  let c : Pos d ≃L[ℝ] (Fin d → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  let g : EuclideanSpace ℝ (Fin (d + 1)) × Pos d → Fin d → ℝ := fun y => c (G (e.symm y))
  let Gplus : ℝ × Phase d → Pos d := fun z => if 0 < f z then G z else 0
  let GplusStd : EuclideanSpace ℝ (Fin (d + 1)) × Pos d → Pos d :=
    fun y => if 0 < u y then G (e.symm y) else 0
  let μV : Measure (EuclideanSpace ℝ (Fin (d + 1)) × Pos d) := volume.restrict V
  let μD : Measure (ℝ × Phase d) := volume.restrict D
  have hMP := pdeKineticEvolutionPositivePartEnergyStdCoordMeasurePreserving d
  have hMPsymm := MeasurePreserving.symm e.toHomeomorph.toMeasurableEquiv hMP
  have hMapU : Measure.map e.symm μV = μD := by
    simpa [μV, V, μD] using (hMPsymm.restrict_preimage hD.measurableSet).map_eq
  have hMapK : ∀ K : Set (ℝ × Phase d), IsCompact K → K ⊆ D →
      Measure.map e (volume.restrict K) = volume.restrict (e '' K) := by
    intro K hK hKD
    have hpre : e ⁻¹' (e '' K) = K := by
      ext x
      simp
    calc
      Measure.map e (volume.restrict K) =
          Measure.map e (volume.restrict (e ⁻¹' (e '' K))) := by rw [hpre]
      _ = volume.restrict (e '' K) :=
        (hMP.restrict_preimage (hK.image e.continuous).measurableSet).map_eq
  have hu : ∀ K : Set _, IsCompact K → K ⊆ V →
      MemLp u 2 (volume.restrict K) := by
    intro K hK hKV
    let KX : Set (ℝ × Phase d) := e.symm '' K
    have hKX : IsCompact KX := hK.image e.symm.continuous
    have hKXD : KX ⊆ D := by
      rintro x ⟨y, hy, rfl⟩
      simpa [V] using hKV hy
    have hMap : Measure.map e.symm (volume.restrict K) = volume.restrict KX := by
      have hpre : e.symm ⁻¹' KX = K := by
        ext y
        simp [KX]
      rw [← hpre]
      exact (hMPsymm.restrict_preimage hKX.measurableSet).map_eq
    have hcomp : MemLp f 2 (Measure.map e.symm (volume.restrict K)) := by
      rw [hMap]
      exact hG.2.2.1 KX hKX hKXD
    exact hcomp.comp_of_map e.symm.continuous.measurable.aemeasurable
  have hg : ∀ K : Set _, IsCompact K → K ⊆ V →
      MemLp (fun y => fun i : Fin d => g y i) 2 (volume.restrict K) := by
    intro K hK hKV
    let KX : Set (ℝ × Phase d) := e.symm '' K
    have hKX : IsCompact KX := hK.image e.symm.continuous
    have hKXD : KX ⊆ D := by
      rintro x ⟨y, hy, rfl⟩
      simpa [V] using hKV hy
    have hMap : Measure.map e.symm (volume.restrict K) = volume.restrict KX := by
      have hpre : e.symm ⁻¹' KX = K := by
        ext y
        simp [KX]
      rw [← hpre]
      exact (hMPsymm.restrict_preimage hKX.measurableSet).map_eq
    have hcomp : MemLp G 2 (Measure.map e.symm (volume.restrict K)) := by
      rw [hMap]
      exact hG.2.2.2.1 KX hKX hKXD
    have hcomp' := hcomp.comp_of_map e.symm.continuous.measurable.aemeasurable
    have hcomp'' := hcomp'.continuousLinearMap_comp c.toContinuousLinearMap
    simpa [g, c, PiLp.coe_continuousLinearEquiv] using hcomp''
  have hweakLine (i : Fin d) :=
    pdeKineticEvolutionPositivePartEnergyStdWeakLine hD hG i
  have hStdLoc := GKEK.Internal.Std.sobolevChainRule Ω u g hu hg hweakLine
  have hplusData := hStdLoc.2.1 0
  have hplusLocal : GKEK.LocallyMemLpOn volume D (fun z => max (f z) 0) := by
    intro K hK hKD
    let Kstd : Set (EuclideanSpace ℝ (Fin (d + 1)) × Pos d) := e '' K
    have hKstd : IsCompact Kstd := hK.image e.continuous
    have hKstdV : Kstd ⊆ V := by
      rintro y ⟨x, hx, rfl⟩
      simpa [V] using hKD hx
    have hMap := hMapK K hK hKD
    have hplusStd : MemLp (fun y => max (u y) 0) 2
        (Measure.map e (volume.restrict K)) := by
      rw [hMap]
      simpa [sub_zero] using (hplusData.1 Kstd hKstd hKstdV).1
    have hpull := hplusStd.comp_of_map e.continuous.measurable.aemeasurable
    have heq : (fun x => max (u (e x)) 0) = fun x => max (f x) 0 := by
      funext x
      simp [u]
    exact heq ▸ hpull
  have hplusGradLocal : GKEK.LocallyMemLpOn volume D Gplus := by
    intro K hK hKD
    let Kstd : Set (EuclideanSpace ℝ (Fin (d + 1)) × Pos d) := e '' K
    have hKstd : IsCompact Kstd := hK.image e.continuous
    have hKstdV : Kstd ⊆ V := by
      rintro y ⟨x, hx, rfl⟩
      simpa [V] using hKD hx
    have hMap := hMapK K hK hKD
    let coord : Pos d ≃L[ℝ] (Fin d → ℝ) := c
    have hstdPi : MemLp (fun y => fun i : Fin d => if 0 < u y then g y i else 0)
        2 (volume.restrict Kstd) := (hplusData.1 Kstd hKstd hKstdV).2
    have hstdPos : MemLp GplusStd 2 (volume.restrict Kstd) := by
      have hcomp := hstdPi.continuousLinearMap_comp coord.symm.toContinuousLinearMap
      have heq : (fun y => coord.symm (fun i : Fin d => if 0 < u y then g y i else 0)) =
          GplusStd := by
        funext y
        by_cases hy : 0 < u y
        · simp [coord, GplusStd, g, hy]
        · change coord.symm
              (fun j : Fin d => if 0 < u y then g y j else 0) =
            (if 0 < u y then G (e.symm y) else 0)
          simp only [ite_eq_right hy]
          change coord.symm (0 : Fin d → ℝ) = 0
          ext j
          simp
      exact heq ▸ hcomp
    have hstdPosMap : MemLp GplusStd 2
        (Measure.map e (volume.restrict K)) := by
      rw [hMap]
      exact hstdPos
    have hpull := hstdPosMap.comp_of_map e.continuous.measurable.aemeasurable
    have heq : (fun x => GplusStd (e x)) = Gplus := by
      funext x
      by_cases hx : 0 < f x <;> simp [GplusStd, Gplus, u, hx]
    exact heq ▸ hpull
  have hfLocInt := pdeKineticEvolutionPositivePartEnergyLocallyIntegrable D hD f
    hG.2.2.1
  have hGplusLocInt := pdeKineticEvolutionPositivePartEnergyLocallyIntegrable D hD Gplus
    hplusGradLocal
  have hposSet : NullMeasurableSet {z | 0 < f z} (volume.restrict D) :=
    nullMeasurableSet_lt
      (aestronglyMeasurable_const : AEStronglyMeasurable
        (fun _ : ℝ × Phase d => (0 : ℝ)) (volume.restrict D)).aemeasurable
      hfLocInt.aestronglyMeasurable.aemeasurable
  have hGplusMeas : AEStronglyMeasurable Gplus (volume.restrict D) := by
    have h := hG.2.1.indicator₀ hposSet
    have heq : ({z | 0 < f z}.indicator G) = Gplus := by
      funext z
      by_cases hz : 0 < f z <;> simp [Gplus, hz]
    exact heq ▸ h
  refine ⟨hD, hGplusMeas, hplusLocal, hplusGradLocal, ?_⟩
  intro φ hφ hφD i
  let φD : 𝓓(DOpen, ℝ) := ⟨φ, hφ.1, hφ.2, hφD⟩
  let ψ := e.transportTestFunction
    (show MapsTo e (↑DOpen) (↑Ω) from fun x hx => by
      change x ∈ D at hx
      change e.symm (e x) ∈ D
      simpa using hx) φD
  have hψfun : (ψ : EuclideanSpace ℝ (Fin (d + 1)) × Pos d → ℝ) =
      fun y => φ (e.symm y) := by
    funext y
    simp [ψ, φD, ContinuousLinearEquiv.transportTestFunction_apply]
  have hdir := pdeKineticEvolutionPositivePartEnergyStdDirectionMap i
  have hStdLine := hplusData.2 i
  have hStdLine' : TauCeti.HasWeakLineDerivOn volume Ω
      (fun y => max (u y) 0) (fun y => if 0 < u y then g y i else 0)
      (0, WithLp.toLp 2 (Pi.single i (1 : ℝ))) := by
    simpa using hStdLine
  have hraw := TauCeti.hasWeakLineDerivOn_iff_testFunction
    (μ := volume) (Ω := Ω)
    (u := fun y => max (u y) 0)
    (u' := fun y => if 0 < u y then g y i else 0)
    (v := (0, WithLp.toLp 2 (Pi.single i (1 : ℝ)))).1 hStdLine'
  have hidentity := hraw.2.2.2 ψ
  have hStdSet :
      ∫ y in V, lineDeriv ℝ (ψ : _ → ℝ) y
        (0, WithLp.toLp 2 (Pi.single i (1 : ℝ))) * max (u y) 0 ∂volume =
        -∫ y in V, ψ y * (if 0 < u y then g y i else 0) ∂volume := by
    calc
      _ = ∫ y, lineDeriv ℝ (ψ : _ → ℝ) y
          (0, WithLp.toLp 2 (Pi.single i (1 : ℝ))) • max (u y) 0 ∂volume := by
            have hVΩ : (Ω : Set _) = V := rfl
            have hset := TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
              (μ := volume) (w := fun y => max (u y) 0) ψ
              (0, WithLp.toLp 2 (Pi.single i 1))
            rw [hVΩ] at hset
            simpa only [smul_eq_mul] using hset
      _ = -∫ y, ψ y • (if 0 < u y then g y i else 0) ∂volume := hidentity
      _ = -∫ y in V, ψ y * (if 0 < u y then g y i else 0) ∂volume := by
            congr 1
            exact (TauCeti.setIntegral_smul_eq_integral_smul
              (μ := volume) (Ω := Ω)
              (w := fun y => if 0 < u y then g y i else 0) ψ).symm
  have hcomp : MeasurePreserving e (volume.restrict D) (volume.restrict V) := by
    have htmp := hMP.restrict_preimage (hD.preimage e.symm.continuous).measurableSet
    have hpre : e ⁻¹' V = D := by
      ext x
      simp [V]
    change MeasurePreserving e (volume.restrict (e ⁻¹' V)) (volume.restrict V) at htmp
    rw [hpre] at htmp
    exact htmp
  have hleftChange := hcomp.integral_comp e.toHomeomorph.measurableEmbedding
    (fun y => lineDeriv ℝ (ψ : _ → ℝ) y
      (0, WithLp.toLp 2 (Pi.single i (1 : ℝ))) * max (u y) 0)
  have hleft :
      ∫ y in V, lineDeriv ℝ (ψ : _ → ℝ) y
        (0, WithLp.toLp 2 (Pi.single i (1 : ℝ))) * max (u y) 0 ∂volume =
      ∫ z in D, lineDeriv ℝ φ z
        (pdeKineticEvolutionPositivePartEnergyMomentumDirection i) * max (f z) 0
          ∂volume := by
    rw [← hleftChange]
    apply integral_congr_ae
    filter_upwards with z
    have hdirInv' : e.symm (0, WithLp.toLp 2 (Pi.single i (1 : ℝ))) =
        pdeKineticEvolutionPositivePartEnergyMomentumDirection i := by
      apply e.injective
      rw [e.apply_symm_apply, hdir]
    have hpath (y : EuclideanSpace ℝ (Fin (d + 1)) × Pos d) :
        (fun t : ℝ => (ψ : _ → ℝ)
            (y + t • (0, WithLp.toLp 2 (Pi.single i (1 : ℝ))))) =
          (fun t : ℝ => φ (e.symm y + t •
            pdeKineticEvolutionPositivePartEnergyMomentumDirection i)) := by
      funext t
      rw [hψfun]
      apply congrArg φ
      rw [map_add, map_smul, hdirInv']
    have hline : lineDeriv ℝ (ψ : _ → ℝ) (e z)
        (0, WithLp.toLp 2 (Pi.single i (1 : ℝ))) =
        lineDeriv ℝ φ z (pdeKineticEvolutionPositivePartEnergyMomentumDirection i) := by
      simpa only [lineDeriv, e.symm_apply_apply] using
        (congrArg (fun q : ℝ → ℝ => deriv q 0) (hpath (e z)))
    have hval : max (u (e z)) 0 = max (f z) 0 := by
      simp [u]
    simp only [hline, hval]
  have hrightChange := hcomp.integral_comp e.toHomeomorph.measurableEmbedding
    (fun y => ψ y * (if 0 < u y then g y i else 0))
  have hright :
      ∫ y in V, ψ y * (if 0 < u y then g y i else 0) ∂volume =
        ∫ z in D, φ z * Gplus z i ∂volume := by
    rw [← hrightChange]
    apply integral_congr_ae
    filter_upwards with z
    have hψ : ψ (e z) = φ z := by simp [hψfun]
    have hgrad : (if 0 < u (e z) then g (e z) i else 0) = Gplus z i := by
      by_cases hz : 0 < f z
      · simp [u, g, Gplus, hz, c, PiLp.coe_continuousLinearEquiv]
      · simp [u, g, Gplus, hz]
    rw [hψ, hgrad]
  have hidentityD :
      ∫ z in D, lineDeriv ℝ φ z
        (pdeKineticEvolutionPositivePartEnergyMomentumDirection i) * max (f z) 0 ∂volume =
        -∫ z in D, φ z * Gplus z i ∂volume := by
    calc
      _ = ∫ y in V, lineDeriv ℝ (ψ : _ → ℝ) y
          (0, WithLp.toLp 2 (Pi.single i (1 : ℝ))) * max (u y) 0 ∂volume := hleft.symm
      _ = -∫ y in V, ψ y * (if 0 < u y then g y i else 0) ∂volume := hStdSet
      _ = -∫ z in D, φ z * Gplus z i ∂volume := by rw [hright]
  have hpartial : ∀ z ∈ D,
      GKEK.spacetimeMomentumPartial φ i z =
        lineDeriv ℝ φ z (pdeKineticEvolutionPositivePartEnergyMomentumDirection i) := by
    intro z hz
    exact pdeKineticEvolutionPositivePartEnergyMomentumPartialEqLineDeriv
      φ hφ.1 i z
  calc
    ∫ z in D, max (f z) 0 * GKEK.spacetimeMomentumPartial φ i z ∂volume =
        ∫ z in D, lineDeriv ℝ φ z
          (pdeKineticEvolutionPositivePartEnergyMomentumDirection i) * max (f z) 0
            ∂volume := by
          apply setIntegral_congr_fun hD.measurableSet
          intro z hz
          change max (f z) 0 * GKEK.spacetimeMomentumPartial φ i z = _
          rw [hpartial z hz]
          ring
    _ = -∫ z in D, Gplus z i * φ z ∂volume := by
          simpa only [mul_comm] using hidentityD

/-- The positive part energy step in the proof of Lemma (ca:lem:pde-kinetic-evolution): the positive
part has one fixed weak momentum-gradient representative, equal almost everywhere to the
strict-positive indicator times the difference gradient. -/
theorem pdeKineticEvolutionPositivePartEnergyGradient {d : ℕ}
    {D : Set (ℝ × Phase d)} (hD : IsOpen D)
    {f : ℝ × Phase d → ℝ} {G : ℝ × Phase d → Pos d}
    (hG : HasWeakMomentumGradientSpacetimeOn D f G) :
    ∃ Gplus : ℝ × Phase d → Pos d,
      HasWeakMomentumGradientSpacetimeOn D (fun z => max (f z) 0) Gplus ∧
      ∀ᵐ z ∂(volume.restrict D),
        Gplus z = indicator {z | 0 < f z} (fun _ => 1) z • G z := by
  let Gplus : ℝ × Phase d → Pos d := fun z => if 0 < f z then G z else 0
  refine ⟨Gplus, pdeKineticEvolutionPositivePartEnergyPositivePartWeakGradient hD hG, ?_⟩
  filter_upwards with z
  by_cases hz : 0 < f z <;> simp [Gplus, hz, Set.indicator]

/-- The positive part energy step in the proof of Lemma (ca:lem:pde-kinetic-evolution): the fixed
positive-part gradient and its strict-indicator formula also hold almost everywhere for the weighted
spacetime Gibbs measure. -/
theorem pdeKineticEvolutionPositivePartEnergyGradientGibbs {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ)
    {f : ℝ × Phase d → ℝ} {G : ℝ × Phase d → Pos d}
    (hG : HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) f G) :
    ∃ Gplus : ℝ × Phase d → Pos d,
      HasWeakMomentumGradientSpacetimeOn
        (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) (fun z => max (f z) 0) Gplus ∧
      ∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)),
        Gplus z = indicator {z | 0 < f z} (fun _ => 1) z • G z := by
  let D : Set (ℝ × Phase d) := Ioo 0 T ×ˢ (Set.univ : Set (Phase d))
  have hD : IsOpen D := isOpen_Ioo.prod isOpen_univ
  have hplus := pdeKineticEvolutionPositivePartEnergyGradient hD hG
  have hGibbsAC : GKEK.gibbs U ε ≪ (volume : Measure (Phase d)) := by
    rw [GKEK.gibbs]
    exact MeasureTheory.withDensity_absolutelyContinuous volume _
  have hProdAC :
      (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε) ≪
        (volume.restrict (Ioo 0 T)).prod (volume : Measure (Phase d)) :=
    MeasureTheory.Measure.AbsolutelyContinuous.prod
      MeasureTheory.Measure.AbsolutelyContinuous.rfl hGibbsAC
  have hMeasure :
      (volume.restrict (Ioo 0 T)).prod (volume : Measure (Phase d)) =
        volume.restrict D := by
    rw [Measure.volume_eq_prod ℝ (Phase d)]
    simpa [D] using
      (Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume) (Ioo 0 T))
  have hAc :
      (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε) ≪ volume.restrict D := by
    rw [← hMeasure]
    exact hProdAC
  exact ⟨hplus.choose, hplus.choose_spec.1, hAc.ae_le hplus.choose_spec.2⟩

/-- The positive part energy step in the proof of Lemma (ca:lem:pde-kinetic-evolution): the
positive-part estimate and its single fixed weak-gradient representative. -/
theorem pdeKineticEvolutionPositivePartEnergy
    {d : ℕ} (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (f₁ f₂ : Phase d → ℝ) (g₁ g₂ : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ) (u₁ u₂ : ℝ → Phase d → ℝ)
    (G₁ G₂ : ℝ × Phase d → Pos d)
    (hu₁ : GKEK.IsKineticCauchySolution .forward U γ ε T f₁ g₁ κ u₁)
    (hu₂ : GKEK.IsKineticCauchySolution .forward U γ ε T f₂ g₂ κ u₂)
    (hG₁ : HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ Set.univ) (Function.uncurry u₁) G₁)
    (hG₂ : HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ Set.univ) (Function.uncurry u₂) G₂) :
    ∃ Gplus : ℝ × Phase d → Pos d,
      HasWeakMomentumGradientSpacetimeOn
        (Ioo 0 T ×ˢ Set.univ)
        (fun z => max (u₁ z.1 z.2 - u₂ z.1 z.2) 0) Gplus ∧
      (∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)),
        Gplus z = indicator {z | u₁ z.1 z.2 > u₂ z.1 z.2}
          (fun _ => 1) z • (G₁ z - G₂ z)) ∧
      ∀ t, t ∈ Icc 0 T →
        (1 / 2) * ∫ x, max (u₁ t x - u₂ t x) 0 ^ 2 ∂GKEK.gibbs U ε +
          γ * ε * ∫ s in Ioo 0 t, ∫ x, ‖Gplus (s, x)‖ ^ 2
            ∂GKEK.gibbs U ε ∂volume +
          ∫ s in Ioo 0 t, ∫ x, κ x * max (u₁ s x - u₂ s x) 0 ^ 2
            ∂GKEK.gibbs U ε ∂volume ≤
        (1 / 2) * ∫ x, max (f₁ x - f₂ x) 0 ^ 2 ∂GKEK.gibbs U ε +
          ∫ s in Ioo 0 t, ∫ x,
            (g₁ (s, x) - g₂ (s, x)) * max (u₁ s x - u₂ s x) 0
              ∂GKEK.gibbs U ε ∂volume := by
  classical
  let μ : Measure (Phase d) := GKEK.gibbs U ε
  let ν : Measure (ℝ × Phase d) := (volume.restrict (Ioo 0 T)).prod μ
  let w : ℝ → Phase d → ℝ := fun s x => u₁ s x - u₂ s x
  let g : ℝ × Phase d → ℝ := fun z => g₁ z - g₂ z
  let Gdiff : ℝ × Phase d → Pos d := fun z => G₁ z - G₂ z
  let K : ℝ × Phase d → ℝ := fun z => κ z.2 * max (w z.1 z.2) 0 ^ 2
  let F : ℝ × Phase d → ℝ := fun z => g z * max (w z.1 z.2) 0
  let B : ℝ × Phase d → ℝ := fun z => max (w z.1 z.2) 0 ^ 2 / 2
  let E : ℝ → ℝ := fun s => (1 / 2) * ∫ x, max (w s x) 0 ^ 2 ∂μ
  let Ktime : ℝ → ℝ := fun s => ∫ x, K (s, x) ∂μ
  let Ftime : ℝ → ℝ := fun s => ∫ x, F (s, x) ∂μ
  have hbridge := pdeKineticEvolutionPositivePartEnergyDifferenceBounds
    U γ ε T f₁ f₂ g₁ g₂ κ u₁ u₂ hu₁ hu₂
  have hGdiff := pdeKineticEvolutionPositivePartEnergyDifferenceGradient
    (D := Ioo 0 T ×ˢ Set.univ) (Function.uncurry u₁) (Function.uncurry u₂)
    G₁ G₂ hG₁ hG₂
  have hGmem := pdeKineticEvolutionPositivePartEnergyDifferenceGradientMemLp
    U γ ε T hε hU0 f₁ f₂ g₁ g₂ κ u₁ u₂ G₁ G₂ hu₁ hu₂ hG₁ hG₂
  have hplus := pdeKineticEvolutionPositivePartEnergyGradientGibbs U ε T
    (f := Function.uncurry w) (G := Gdiff) (by
      change HasWeakMomentumGradientSpacetimeOn
        (Ioo 0 T ×ˢ Set.univ)
        (fun z => Function.uncurry u₁ z - Function.uncurry u₂ z) Gdiff
      exact hGdiff)
  obtain ⟨Gplus, hGplus, hGplusAe⟩ := hplus
  let A : ℝ × Phase d → ℝ := fun z => ‖Gplus z‖ ^ 2
  let Dtime : ℝ → ℝ := fun s => ∫ x, A (s, x) ∂μ
  have hweighted := positivePartEnergyWeightedBounds hd U ε T hε hLip hU0 hConf
    (Function.uncurry w) g κ (by
      change EssentiallyBoundedOn volume (Icc 0 T ×ˢ Set.univ)
        (fun z => u₁ z.1 z.2 - u₂ z.1 z.2)
      exact hbridge.2)
    (by
      simpa [g] using hbridge.1.2.1)
    hbridge.1.2.2.1
  letI instPositivePartEnergyGibbsFinite : IsFiniteMeasure μ := hweighted.1
  haveI instPositivePartEnergyTimeFinite :
      IsFiniteMeasure (volume.restrict (Ioo 0 T)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top
  haveI instPositivePartEnergyProductFinite : IsFiniteMeasure ν := by
    dsimp [ν]
    infer_instance
  have hwTop : MemLp (Function.uncurry w) ⊤ ν := by
    simpa [ν] using hweighted.2.1
  have hgTop : MemLp g ⊤ ν := by
    simpa [ν] using hweighted.2.2.1
  have hκTop : MemLp (fun z : ℝ × Phase d => κ z.2) ⊤ ν := by
    simpa [ν] using hweighted.2.2.2
  have hDint : Integrable (fun z : ℝ × Phase d => ‖Gdiff z‖ ^ 2) ν := by
    have hnormsq := hGmem.norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by simp : (2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞))
    simpa [ν, Gdiff, μ] using hnormsq.integrable (by norm_num)
  have hAae : A =ᵐ[ν] fun z =>
      if 0 < w z.1 z.2 then ‖Gdiff z‖ ^ 2 else 0 := by
    filter_upwards [hGplusAe] with z hz
    change ‖Gplus z‖ ^ 2 =
      (if 0 < w z.1 z.2 then ‖Gdiff z‖ ^ 2 else 0)
    by_cases hlt : u₂ z.1 z.2 < u₁ z.1 z.2
    · have hp : 0 < w z.1 z.2 := by
        dsimp [w]
        exact sub_pos.mpr hlt
      have hp' : 0 < Function.uncurry w z := by
        simpa [Function.uncurry, w] using hp
      have hz' : Gplus z = Gdiff z := by
        simpa [hp'] using hz
      simp [hp, hz']
    · have hp : ¬ 0 < w z.1 z.2 := by
        dsimp [w]
        rw [sub_pos]
        exact hlt
      have hz' : Gplus z = 0 := by
        have hnot : ¬ 0 < Function.uncurry w z := by
          simpa [w, Function.uncurry, sub_pos] using hp
        simpa [Set.indicator, hnot] using hz
      simp [hp, hz']
  have hdensities := positivePartEnergyDensities ν (Function.uncurry w) g
    (fun z : ℝ × Phase d => κ z.2) (fun z => ‖Gdiff z‖ ^ 2) A
    hwTop hgTop hκTop hDint (by
      simpa [w, Gdiff, Function.uncurry] using hAae)
  have hAint : Integrable A ν := hdensities.2.1
  have hKint : Integrable K ν := by
    convert hdensities.2.2.1 using 1
    funext z
    simp [K, w, Function.uncurry]
  have hFint : Integrable F ν := by
    convert hdensities.2.2.2 using 1
    funext z
    simp [F, g, w, Function.uncurry]
  have hBmem : MemLp B ⊤ ν := by
    convert hdensities.1 using 1
    funext z
    simp [B, w, Function.uncurry]
  have hws (s : ℝ) (hs : s ∈ Icc 0 T) : MemLp (w s) 2 μ := by
    change MemLp (u₁ s - u₂ s) 2 μ
    simpa [μ] using (hu₁.slice_L2 s hs).sub (hu₂.slice_L2 s hs)
  have hcontE : ContinuousOn E (Icc 0 T) := by
    simpa [E, w, μ] using
      (positivePartEnergySliceContinuity μ T u₁ u₂
        (fun s hs => hu₁.slice_L2 s hs) (fun s hs => hu₂.slice_L2 s hs)
        (fun s hs => hu₁.cont_L2 s hs) (fun s hs => hu₂.cont_L2 s hs))
  have hsourceInitial : (w 0) =ᵐ[μ] (fun x => f₁ x - f₂ x) := by
    change (u₁ 0 - u₂ 0) =ᵐ[μ] (f₁ - f₂)
    simpa [μ] using hu₁.initial.sub hu₂.initial
  have hEzero : E 0 = (1 / 2) * ∫ x, max (f₁ x - f₂ x) 0 ^ 2 ∂μ := by
    apply congrArg (fun I : ℝ => (1 / 2) * I)
    have hplusSq : (fun x => max (w 0 x) 0 ^ 2) =ᵐ[μ]
        (fun x => max (f₁ x - f₂ x) 0 ^ 2) := by
      filter_upwards [hsourceInitial] with x hx
      rw [hx]
    apply integral_congr_ae
    exact hplusSq
  obtain ⟨χ, hχdata, hχlimit, haLimit⟩ :=
    positivePartEnergySmoothExhaustion hd U γ ε hγ hε hLip hU0 hConf
  let a : ℕ → Phase d → ℝ := fun n x =>
    GKEK.adjOp U γ ε (fun z => χ n z.2) (0, x)
  have hweak := pdeKineticEvolutionPositivePartEnergyDifferenceWeakForm
    U γ ε T hγ hε hLip hU0 f₁ f₂ g₁ g₂ κ u₁ u₂ hu₁ hu₂
  have hweakCont := pdeKineticEvolutionPositivePartEnergyDifferenceWeakContinuity
    U γ ε T f₁ f₂ g₁ g₂ κ u₁ u₂ hu₁ hu₂
  have hregularized := pdeKineticEvolutionPositivePartEnergyRegularizedSolutionIdentity
    hd U γ ε T hγ hε hT hLip hU0 hConf f₁ f₂ g₁ g₂ κ u₁ u₂
    G₁ G₂ hu₁ hu₂ hG₁ hG₂
  have hχmeas (n : ℕ) : Measurable (χ n) := by
    exact (hχdata n).1.1.continuous.measurable
  have htimeSubset (s t : ℝ) (hs : 0 < s) (hst : s < t) (htT : t ≤ T) :
      Ioo s t ⊆ Ioo 0 T := by
    rintro τ ⟨hsτ, hτt⟩
    exact ⟨hs.trans hsτ, hτt.trans_le htT⟩
  have hcutoffBalance : ∀ n s t, 0 < s → s < t → t ≤ T →
      (∫ x, χ n x * (max (w t x) 0 ^ 2 / 2 - max (w s x) 0 ^ 2 / 2) ∂μ) +
        γ * ε * (∫ τ in Ioo s t, ∫ x, χ n x * A (τ, x) ∂μ ∂volume) +
        (∫ τ in Ioo s t, ∫ x, χ n x * K (τ, x) ∂μ ∂volume) =
      (∫ τ in Ioo s t, ∫ x, χ n x * F (τ, x) ∂μ ∂volume) +
        (∫ τ in Ioo s t, ∫ x, B (τ, x) * a n x ∂μ ∂volume) := by
    intro n s t hs hst htT
    have hUloc : LocallyLipschitzOn
        (GKEK.projQ (tsupport (χ n))) U := by
      exact hLip.locallyLipschitzOn.mono (Set.subset_univ _)
    have hlimit := positivePartEnergySmoothCutoffLimit μ s t (γ * ε) w g
      (fun z => ‖Gdiff z‖ ^ 2) A κ (χ n) (a n)
      (hws s ⟨hs.le, hst.le.trans htT⟩)
      (hws t ⟨hs.le.trans hst.le, htT⟩)
      (hχmeas n) ((hχdata n).2.1) ((hχdata n).2.2)
      (hwTop.mono_measure (Measure.prod_mono
        (Measure.restrict_mono_set volume (htimeSubset s t hs hst htT)) le_rfl))
      (hgTop.mono_measure (Measure.prod_mono
        (Measure.restrict_mono_set volume (htimeSubset s t hs hst htT)) le_rfl))
      (hκTop.mono_measure (Measure.prod_mono
        (Measure.restrict_mono_set volume (htimeSubset s t hs hst htT)) le_rfl))
      (hDint.mono_measure (Measure.prod_mono
        (Measure.restrict_mono_set volume (htimeSubset s t hs hst htT)) le_rfl))
      (hAae.filter_mono (ae_mono (Measure.prod_mono
        (Measure.restrict_mono_set volume (htimeSubset s t hs hst htT)) le_rfl)))
      (by
        intro β hβ hβval hβder hβsecond
        have hUloc' : LocallyLipschitzOn
            (GKEK.projQ (tsupport (χ n))) U :=
          hLip.locallyLipschitzOn.mono (Set.subset_univ _)
        simpa [w, g, Gdiff, Function.uncurry] using
          (hregularized β hβ (χ n) (hχdata n).1
            (fun x => ((hχdata n).2.1 x).1)
            hUloc' s t hs hst htT))
    simpa [A, K, F, B, a, w, g, Gdiff, Function.uncurry, mul_assoc] using
      hlimit
  have hAintST (s t : ℝ) (hs : 0 < s) (hst : s < t) (htT : t ≤ T) :
      Integrable A ((volume.restrict (Ioo s t)).prod μ) := by
    apply hAint.mono_measure
    exact Measure.prod_mono (Measure.restrict_mono_set volume
      (htimeSubset s t hs hst htT)) le_rfl
  have hKintST (s t : ℝ) (hs : 0 < s) (hst : s < t) (htT : t ≤ T) :
      Integrable K ((volume.restrict (Ioo s t)).prod μ) := by
    apply hKint.mono_measure
    exact Measure.prod_mono (Measure.restrict_mono_set volume
      (htimeSubset s t hs hst htT)) le_rfl
  have hFintST (s t : ℝ) (hs : 0 < s) (hst : s < t) (htT : t ≤ T) :
      Integrable F ((volume.restrict (Ioo s t)).prod μ) := by
    apply hFint.mono_measure
    exact Measure.prod_mono (Measure.restrict_mono_set volume
      (htimeSubset s t hs hst htT)) le_rfl
  have hDtimeInt : IntegrableOn Dtime (Ioo 0 T) volume := by
    change Integrable Dtime (volume.restrict (Ioo 0 T))
    simpa [Dtime, A, μ, ν] using hAint.integral_prod_left
  have hKtimeInt : IntegrableOn Ktime (Ioo 0 T) volume := by
    change Integrable Ktime (volume.restrict (Ioo 0 T))
    simpa [Ktime, K, μ, ν] using hKint.integral_prod_left
  have hFtimeInt : IntegrableOn Ftime (Ioo 0 T) volume := by
    change Integrable Ftime (volume.restrict (Ioo 0 T))
    simpa [Ftime, F, μ, ν] using hFint.integral_prod_left
  have henergyInt (s : ℝ) (hs : s ∈ Icc 0 T) :
      Integrable (fun x => max (w s x) 0 ^ 2 / 2) μ := by
    have hp := (hws s hs).pos_part
    have hsquare := hp.integrable_sq
    convert hsquare.const_mul (2 : ℝ)⁻¹ using 1
    funext x
    simp [div_eq_mul_inv, pow_two, mul_comm]
  have hbalance : ∀ s t, 0 < s → s < t → t ≤ T →
      E t - E s + γ * ε * (∫ τ in Ioo s t, Dtime τ ∂volume) +
        (∫ τ in Ioo s t, Ktime τ ∂volume) = ∫ τ in Ioo s t, Ftime τ ∂volume := by
    intro s t hs hst htT
    have hremove := positivePartEnergyRemoveCutoffs μ s t (γ * ε)
      (fun x => max (w s x) 0 ^ 2 / 2) (fun x => max (w t x) 0 ^ 2 / 2)
      A K F B (henergyInt s ⟨hs.le, hst.le.trans htT⟩)
      (henergyInt t ⟨hs.le.trans hst.le, htT⟩)
      χ a
      (fun n => ⟨hχmeas n, (hχdata n).2.1⟩)
      hχlimit (fun n => (hχdata n).2.2) haLimit
      (hAintST s t hs hst htT)
      (hKintST s t hs hst htT)
      (hFintST s t hs hst htT)
      (hBmem.mono_measure (Measure.prod_mono
        (Measure.restrict_mono_set volume (htimeSubset s t hs hst htT)) le_rfl))
      (by
        intro n
        simpa [a, B, w, A, K, F] using hcutoffBalance n s t hs hst htT)
    have hremove' :
        (∫ x, max (w t x) 0 ^ 2 / 2 ∂μ) -
          (∫ x, max (w s x) 0 ^ 2 / 2 ∂μ) +
          γ * ε * (∫ τ in Ioo s t, ∫ x, A (τ, x) ∂μ ∂volume) +
          (∫ τ in Ioo s t, ∫ x, K (τ, x) ∂μ ∂volume) =
        ∫ τ in Ioo s t, ∫ x, F (τ, x) ∂μ ∂volume := hremove
    have hEs : E s = ∫ x, max (w s x) 0 ^ 2 / 2 ∂μ := by
      change (1 / 2) * ∫ x, max (w s x) 0 ^ 2 ∂μ = _
      rw [← integral_const_mul]
      congr 1
      funext x
      ring
    have hEt : E t = ∫ x, max (w t x) 0 ^ 2 / 2 ∂μ := by
      change (1 / 2) * ∫ x, max (w t x) 0 ^ 2 ∂μ = _
      rw [← integral_const_mul]
      congr 1
      funext x
      ring
    rw [← hEt, ← hEs] at hremove'
    simpa [Dtime, Ktime, Ftime] using hremove'
  have hbalance0 := positivePartEnergyInitialLimit T (γ * ε) E Dtime Ktime Ftime
    hcontE hDtimeInt hKtimeInt hFtimeInt hbalance
  refine ⟨Gplus, ?_, ?_, ?_⟩
  · simpa [w, Function.uncurry] using hGplus
  · filter_upwards [hGplusAe] with z hz
    simpa [w, Gdiff, Function.uncurry, sub_pos] using hz
  · intro t ht
    have h := hbalance0 t ht
    rw [hEzero] at h
    have hTarget :
        (1 / 2) * ∫ x, max (w t x) 0 ^ 2 ∂μ +
          γ * ε * ∫ s in Ioo 0 t, ∫ x, ‖Gplus (s, x)‖ ^ 2 ∂μ ∂volume +
          ∫ s in Ioo 0 t, ∫ x, κ x * max (w s x) 0 ^ 2 ∂μ ∂volume =
        (1 / 2) * ∫ x, max (f₁ x - f₂ x) 0 ^ 2 ∂μ +
          ∫ s in Ioo 0 t, ∫ x, (g₁ (s, x) - g₂ (s, x)) * max (w s x) 0 ∂μ ∂volume := by
      simpa [E, Dtime, Ktime, Ftime, A, K, F, w, g, μ, integral_const_mul] using h
    exact le_of_eq hTarget

end GKEK.Internal.Cauchy

end
