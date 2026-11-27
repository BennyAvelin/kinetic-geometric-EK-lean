/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionAdjointAndRepresentatives
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionPositivePartEnergy
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionStationaryAsCauchy
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionUniqueness

/-! # Whole-space finite-strip kinetic evolution -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Cauchy

private theorem pdeKineticEvolutionLpNormSq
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

/-- The forward positive-part contraction follows from the positive-part energy estimate. This is
the forward contraction clause of Lemma (ca:lem:pde-kinetic-evolution). -/
private theorem pdeKineticEvolutionPositivePartContractionForward
    {d : ℕ} (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (κ : Phase d → ℝ) (f₁ f₂ : Phase d → ℝ)
    (g : ℝ × Phase d → ℝ) (u₁ u₂ : ℝ → Phase d → ℝ)
    (hu₁ : GKEK.IsKineticCauchySolution .forward U γ ε T f₁ g κ u₁)
    (hu₂ : GKEK.IsKineticCauchySolution .forward U γ ε T f₂ g κ u₂) :
    ∀ t, t ∈ Icc 0 T →
      (eLpNorm (fun x => max (u₁ t x - u₂ t x) 0) 2 (GKEK.gibbs U ε)).toReal ≤
        (eLpNorm (fun x => max (f₁ x - f₂ x) 0) 2 (GKEK.gibbs U ε)).toReal := by
  classical
  let μ : Measure (Phase d) := GKEK.gibbs U ε
  obtain ⟨G₁, _, _, hG₁⟩ := hu₁.graph
  obtain ⟨G₂, _, _, hG₂⟩ := hu₂.graph
  obtain ⟨Gplus, _, _, hEnergy⟩ :=
    pdeKineticEvolutionPositivePartEnergy hd U γ ε T hγ hε hT hLip hU0 hConf
      f₁ f₂ g g κ u₁ u₂ G₁ G₂ hu₁ hu₂ hG₁ hG₂
  have hAC : GKEK.gibbs U ε ≪ volume := by
    dsimp [GKEK.gibbs]
    exact withDensity_absolutelyContinuous volume _
  have hκAE : ∀ᵐ x ∂μ, 0 ≤ κ x := by
    have hκvolume : ∀ᵐ x ∂volume, 0 ≤ κ x := hu₁.data.2.2.2.2
    exact hκvolume.filter_mono hAC.ae_le
  intro t ht
  have hGrad : 0 ≤ ∫ s in Ioo 0 t,
      ∫ x, ‖Gplus (s, x)‖ ^ 2 ∂μ ∂volume := by
    apply integral_nonneg
    intro s
    apply integral_nonneg
    intro x
    exact sq_nonneg _
  have hAbsInner (s : ℝ) :
      0 ≤ ∫ x, κ x * max (u₁ s x - u₂ s x) 0 ^ 2 ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hκAE] with x hκx
    exact mul_nonneg hκx (sq_nonneg _)
  have hAbs : 0 ≤ ∫ s in Ioo 0 t,
      ∫ x, κ x * max (u₁ s x - u₂ s x) 0 ^ 2 ∂μ ∂volume := by
    apply integral_nonneg
    exact hAbsInner
  have hSource :
      (∫ s in Ioo 0 t, ∫ x,
        (g (s, x) - g (s, x)) * max (u₁ s x - u₂ s x) 0 ∂μ ∂volume) = 0 := by
    simp
  have hEnergyAt := hEnergy t ht
  have hSq :
      (∫ x, max (u₁ t x - u₂ t x) 0 ^ 2 ∂μ) ≤
        (∫ x, max (f₁ x - f₂ x) 0 ^ 2 ∂μ) := by
    have hDiss : 0 ≤ γ * ε *
        (∫ s in Ioo 0 t, ∫ x, ‖Gplus (s, x)‖ ^ 2 ∂μ ∂volume) +
        (∫ s in Ioo 0 t,
          ∫ x, κ x * max (u₁ s x - u₂ s x) 0 ^ 2 ∂μ ∂volume) :=
      add_nonneg (mul_nonneg (mul_nonneg hγ.le hε.le) hGrad) hAbs
    rw [hSource] at hEnergyAt
    linarith
  have ht0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hf₁ : MemLp f₁ 2 μ := by
    have hu₁₀ : MemLp (u₁ 0) 2 (GKEK.gibbs U ε) := hu₁.slice_L2 0 ht0
    have hf₁' : MemLp f₁ 2 (GKEK.gibbs U ε) :=
      (memLp_congr_ae hu₁.initial).mp hu₁₀
    simpa [μ] using hf₁'
  have hf₂ : MemLp f₂ 2 μ := by
    have hu₂₀ : MemLp (u₂ 0) 2 (GKEK.gibbs U ε) := hu₂.slice_L2 0 ht0
    have hf₂' : MemLp f₂ 2 (GKEK.gibbs U ε) :=
      (memLp_congr_ae hu₂.initial).mp hu₂₀
    simpa [μ] using hf₂'
  have hplusT : MemLp (fun x => max (u₁ t x - u₂ t x) 0) 2 μ :=
    ((hu₁.slice_L2 t ht).sub (hu₂.slice_L2 t ht)).pos_part
  have hplus0 : MemLp (fun x => max (f₁ x - f₂ x) 0) 2 μ :=
    (hf₁.sub hf₂).pos_part
  rw [pdeKineticEvolutionLpNormSq μ _ hplusT,
    pdeKineticEvolutionLpNormSq μ _ hplus0]
  exact Real.sqrt_le_sqrt hSq

/-- Lemma (ca:lem:pde-kinetic-evolution), proof/source discussion. Assemble the forward and adjoint
evolution results, including the stationary energy and representative clauses. -/
theorem pdeKineticEvolution {d : ℕ} (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε :
  0 < ε) (hLip : LocallyLipschitz U) : (∀ direction : GKEK.KineticOperatorDirection, (hU0 : ∀
  q, 0 ≤ U q) → (hConf : QuadraticallyConfined U) → ∀ w r : Phase d → ℝ,
  GKEK.WeakNegativeGeneratorEquationOn direction Set.univ U γ ε w r → EssentiallyBoundedOn
  volume Set.univ w → EssentiallyBoundedOn volume Set.univ r → ∃ G : Phase d → Pos d,
  HasWeakMomentumGradientOn Set.univ w G ∧ MemLp G 2 (GKEK.gibbs U ε) ∧ γ * ε * ∫ x, ‖G x‖^2
  ∂GKEK.gibbs U ε = ∫ x, r x * w x ∂GKEK.gibbs U ε) ∧ (∀ direction :
  GKEK.KineticOperatorDirection, ∀ w κ g₀ : Phase d → ℝ, EssentiallyBoundedOn volume Set.univ
  w → EssentiallyBoundedOn volume Set.univ κ → (∀ᵐ x ∂volume, 0 ≤ κ x) → EssentiallyBoundedOn
  volume Set.univ g₀ → GKEK.WeakNegativeGeneratorEquationOn direction Set.univ U γ ε w (fun x
  => g₀ x - κ x * w x) → ∀ T : ℝ, 0 < T → (hU0 : ∀ q, 0 ≤ U q) → (hConf :
  QuadraticallyConfined U) → GKEK.IsKineticCauchySolution direction U γ ε T w (fun z => g₀
  z.2) κ (fun _ x => w x)) ∧ (∀ T : ℝ, (hT : 0 < T) → (hU0 : ∀ q, 0 ≤ U q) → (hConf :
  QuadraticallyConfined U) → ∀ f : Phase d → ℝ, ∀ g : ℝ × Phase d → ℝ, ∀ κ : Phase d → ℝ,
  GKEK.IsBoundedKineticCauchyData T f g κ → ∀ direction : GKEK.KineticOperatorDirection, ∃ u :
  ℝ → Phase d → ℝ, GKEK.IsKineticCauchySolution direction U γ ε T f g κ u ∧ (∀ v,
  GKEK.IsKineticCauchySolution direction U γ ε T f g κ v → ∀ t, t ∈ Icc 0 T → u t
  =ᵐ[GKEK.gibbs U ε] v t) ∧ (∀ t, t ∈ Icc 0 T → ∀ᵐ x ∂GKEK.gibbs U ε, |u t x| ≤ (eLpNorm f ⊤
  volume).toReal + t * (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal) ∧ (∃ G
  : ℝ × Phase d → Pos d, MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) ∧
  GKEK.HasWeakMomentumGradientSpacetimeOn (Ioo 0 T ×ˢ Set.univ) (Function.uncurry u) G ∧ ∀ t,
  t ∈ Icc 0 T → (1 / 2) * ∫ x, (u t x)^2 ∂GKEK.gibbs U ε + ∫ s in Ioo 0 t, (γ * ε * ∫ x, ‖G
  (s,x)‖^2 ∂GKEK.gibbs U ε + ∫ x, κ x * (u s x)^2 ∂GKEK.gibbs U ε) ∂volume = (1 / 2) * ∫ x, f
  x^2 ∂GKEK.gibbs U ε + ∫ s in Ioo 0 t, ∫ x, g (s,x) * u s x ∂GKEK.gibbs U ε ∂volume) ∧
  GKEK.KineticL2ContinuousOnStrip U ε T u ∧ (∃ uCont : ℝ × Phase d → ℝ, ContinuousOn uCont
  (Ioc 0 T ×ˢ Set.univ) ∧ (∀ t, 0 < t → t ≤ T → (fun x => uCont (t,x)) =ᵐ[volume] u t) ∧ ∀ a b
  : ℝ, 0 < a → a < b → b ≤ T → ∀ K : Set (Phase d), IsCompact K → ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀
  z z', z.1 ∈ Icc a b → z'.1 ∈ Icc a b → z.2 ∈ K → z'.2 ∈ K → |uCont z-uCont z'| ≤ C *
  ‖z-z'‖^α)) ∧ (∀ T : ℝ, 0 < T → (hU0 : ∀ q, 0 ≤ U q) → (hConf : QuadraticallyConfined U) → ∀
  (direction : GKEK.KineticOperatorDirection) (κ : Phase d → ℝ) (f₁ f₂ : Phase d → ℝ) (g₁ g₂ :
  ℝ × Phase d → ℝ) (u₁ u₂ : ℝ → Phase d → ℝ), GKEK.IsKineticCauchySubsolution direction U γ ε
  T f₁ g₁ κ u₁ → GKEK.IsKineticCauchySupersolution direction U γ ε T f₂ g₂ κ u₂ → (∀ᵐ x
  ∂GKEK.gibbs U ε, f₁ x ≤ f₂ x) → (∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)),
  g₁ z ≤ g₂ z) → ∀ t, t ∈ Icc 0 T → u₁ t ≤ᵐ[GKEK.gibbs U ε] u₂ t) ∧ (∀ T : ℝ, 0 < T → (hU0 : ∀
  q, 0 ≤ U q) → (hConf : QuadraticallyConfined U) → ∀ (direction :
  GKEK.KineticOperatorDirection) (κ : Phase d → ℝ) (f₁ f₂ : Phase d → ℝ) (g : ℝ × Phase d → ℝ)
  (u₁ u₂ : ℝ → Phase d → ℝ), GKEK.IsKineticCauchySolution direction U γ ε T f₁ g κ u₁ →
  GKEK.IsKineticCauchySolution direction U γ ε T f₂ g κ u₂ → ∀ t, t ∈ Icc 0 T → (eLpNorm (fun
  x => max (u₁ t x - u₂ t x) 0) 2 (GKEK.gibbs U ε)).toReal ≤ (eLpNorm (fun x => max (f₁ x - f₂
  x) 0) 2 (GKEK.gibbs U ε)).toReal) ∧ (∀ T : ℝ, 0 < T → (hU0 : ∀ q, 0 ≤ U q) → (hConf :
  QuadraticallyConfined U) → ∀ (F : Pos d → Pos d), Measurable F → (∀ K : Set (Pos d),
  IsCompact K → EssentiallyBoundedVectorOn volume K F) → (∀ᵐ q ∂volume, F q = gradient U q) →
  ∀ (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ₀ : Phase d → ℝ),
  GKEK.IsBoundedKineticCauchyData T f g κ₀ → ∀ (direction : GKEK.KineticOperatorDirection) (v
  : ℝ → Phase d → ℝ), IsKineticCauchySolutionWithForce direction U F γ ε T f g κ₀ v ↔
  GKEK.IsKineticCauchySolution direction U γ ε T f g κ₀ v) := by
  classical
  have hAdj := pdeKineticEvolutionAdjointAndRepresentatives hd U γ ε hγ hε hLip
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro direction hU0 hConf w r heq hw hr
    exact hAdj.2.2.1 direction hU0 hConf w r heq hw hr
  · intro direction w κ g₀ hw hκ hκnonneg hg₀ hstat T hT hU0 hConf
    cases direction with
    | forward =>
        exact pdeKineticEvolutionStationaryAsCauchy hd U γ ε T hγ hε hT
          hLip hU0 hConf κ w g₀ hκ hκnonneg hw hg₀ hstat
    | adjoint =>
        exact hAdj.2.2.2.1 w κ g₀ hw hκ hκnonneg hg₀ hstat T hT hU0 hConf
  · intro T hT hU0 hConf f g κ hdata direction
    obtain ⟨u, G, H, uCont, hu, _huAdj, hGmem, hG, _hHmem, _hH,
      _hHAe, hEnergy, hBound, _hAdjEnergy, _hAdjBound, hL2, hCont⟩ :=
        hAdj.2.2.2.2.2.1 T hT hU0 hConf f g κ hdata direction
    refine ⟨u, hu, ?_, hBound, ⟨G, hGmem, hG, hEnergy⟩, hL2,
      ⟨uCont, hCont⟩⟩
    intro v hv
    cases direction with
    | forward =>
        exact pdeKineticEvolutionUniqueness hd U γ ε T hγ hε hT hLip
          hU0 hConf f g κ u v hu hv
    | adjoint =>
        exact hAdj.2.2.2.2.2.2.2.2 T hT hU0 hConf f g κ hdata u v hu hv
  · intro T hT hU0 hConf direction κ f₁ f₂ g₁ g₂ u₁ u₂ hu₁ hu₂ hf hg
    cases direction with
    | forward =>
        exact pdeKineticEvolutionComparison hd U γ ε T hγ hε hT hLip
          hU0 hConf f₁ f₂ g₁ g₂ κ u₁ u₂ hu₁ hu₂ hf hg
    | adjoint =>
        exact hAdj.2.2.2.2.2.2.1 T hT hU0 hConf κ f₁ f₂ g₁ g₂
          u₁ u₂ hu₁ hu₂ hf hg
  · intro T hT hU0 hConf direction κ f₁ f₂ g u₁ u₂ hu₁ hu₂
    cases direction with
    | forward =>
        exact pdeKineticEvolutionPositivePartContractionForward hd U γ ε T
          hγ hε hT hLip hU0 hConf κ f₁ f₂ g u₁ u₂ hu₁ hu₂
    | adjoint =>
        exact hAdj.2.2.2.2.2.2.2.1 T hT hU0 hConf κ f₁ f₂ g u₁ u₂
          hu₁ hu₂
  · exact hAdj.2.2.2.2.1

end GKEK.Internal.Cauchy

end
