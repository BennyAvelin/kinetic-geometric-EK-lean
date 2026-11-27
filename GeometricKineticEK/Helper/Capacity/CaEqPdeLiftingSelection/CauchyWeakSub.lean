/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionPositivePartEnergy.GibbsLeVolume
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.ParabolicOperatorBounds

/-! # Difference of finite-strip weak solutions -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Capacity

set_option linter.style.haveILetI false

/-- A step in the proof of equation (ca:eq:pde-lifting-selection): subtracting two finite-strip weak
identities with the same absorption preserves the weak form for either operator direction. -/
theorem pde_lifting_cauchy_weak_sub {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (f₁ f₂ : GKEK.Phase d → ℝ) (g₁ g₂ : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (u₁ u₂ : ℝ → GKEK.Phase d → ℝ)
    (hu₁ : GKEK.IsKineticCauchySolution direction U γ ε T f₁ g₁ κ u₁)
    (hu₂ : GKEK.IsKineticCauchySolution direction U γ ε T f₂ g₂ κ u₂) :
    GKEK.KineticCauchyWeakForm direction U γ ε T
      (fun x => f₁ x - f₂ x) (fun z => g₁ z - g₂ z) κ
      (fun t x => u₁ t x - u₂ t x) := by
  classical
  let D : Set (ℝ × GKEK.Phase d) := Ioo 0 T ×ˢ Set.univ
  let μ : Measure (ℝ × GKEK.Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  let ν : Measure (ℝ × GKEK.Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (volume : Measure (GKEK.Phase d))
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
  have hGibbsLe : GKEK.gibbs U ε ≤ volume :=
    GKEK.Internal.Cauchy.positivePartEnergyGibbsLeVolume U ε hε hUlip hU0
  have hμleν : μ ≤ ν := by
    dsimp [μ, ν]
    exact Measure.prod_mono le_rfl hGibbsLe
  have hνeq : ν = volume.restrict D := by
    rw [Measure.volume_eq_prod ℝ (GKEK.Phase d)]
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
  have hμleVolProd : μ ≤ volume.prod (volume : Measure (GKEK.Phase d)) := by
    rw [← Measure.volume_eq_prod ℝ (GKEK.Phase d)]
    exact hμleVol
  haveI instCapacityPdeLiftingCauchyWeakSubTimeFinite :
      IsFiniteMeasure (volume.restrict (Ioo 0 T)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top
  haveI instCapacityPdeLiftingCauchyWeakSubGibbsSFinite :
      SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  haveI instCapacityPdeLiftingCauchyWeakSubGibbsLocallyFinite :
      IsLocallyFiniteMeasure (GKEK.gibbs U ε) :=
    Measure.isLocallyFiniteMeasure_of_le hGibbsLe
  haveI instCapacityPdeLiftingCauchyWeakSubStripLocallyFinite :
      IsLocallyFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  have hκGibbs : MemLp κ ⊤ (GKEK.gibbs U ε) := hκvol.mono_measure hGibbsLe
  have hκμ : MemLp (fun z : ℝ × GKEK.Phase d => κ z.2) ⊤ μ := by
    simpa [μ] using hκGibbs.comp_snd (volume.restrict (Ioo 0 T))
  have hgraph₁ := hu₁.graph
  have hgraph₂ := hu₂.graph
  rcases hgraph₁ with ⟨H₁, hu₁μ, hH₁μ, _⟩
  rcases hgraph₂ with ⟨H₂, hu₂μ, hH₂μ, _⟩
  intro ψ hψ
  let Kψ : Set (ℝ × GKEK.Phase d) := tsupport ψ
  let B : ℝ × GKEK.Phase d → ℝ := fun z =>
    -GKEK.dT ψ z - GKEK.gibbsAdjointTestOperator direction U γ ε ψ z
  let A : ℝ × GKEK.Phase d → ℝ := fun z => B z + κ z.2 * ψ z
  have hKψ : IsCompact Kψ := hψ.1.2
  have hLipAll : LocallyLipschitzOn (Set.univ : Set (GKEK.Pos d)) U := by
    simpa [LocallyLipschitzOn, LocallyLipschitz] using hUlip
  have hLipImage : LocallyLipschitzOn
      (GKEK.Phase.q '' Prod.snd '' (Set.univ : Set (ℝ × GKEK.Phase d))) U :=
    hLipAll.mono (Set.subset_univ _)
  obtain ⟨hBmeas, _, hBsupport, _, C, hC, hBbound⟩ :=
    GKEK.Internal.Cauchy.weightedTestsEquivalenceParabolicOperatorData U γ ε hγ hε
      (Set.univ : Set (ℝ × GKEK.Phase d)) isOpen_univ
      hLipImage direction ψ hψ.1 (Set.subset_univ _)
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
  have hκψ2 : MemLp (fun z : ℝ × GKEK.Phase d => κ z.2 * ψ z) 2 μ := hκμ.mul hψ2
  have hA2 : MemLp A 2 μ := by
    change MemLp (B + fun z : ℝ × GKEK.Phase d => κ z.2 * ψ z) 2 μ
    exact hB2.add hκψ2
  have hu₁A : Integrable (fun z : ℝ × GKEK.Phase d => Function.uncurry u₁ z * A z) μ :=
    hu₁μ.integrable_mul hA2
  have hu₂A : Integrable (fun z : ℝ × GKEK.Phase d => Function.uncurry u₂ z * A z) μ :=
    hu₂μ.integrable_mul hA2
  have hsource₁μ : MemLp g₁ ⊤ μ := hg₁.mono_measure hμleD
  have hsource₂μ : MemLp g₂ ⊤ μ := hg₂.mono_measure hμleD
  have hg₁ψ : Integrable (fun z => g₁ z * ψ z) μ := hsource₁μ.integrable_mul hψ1
  have hg₂ψ : Integrable (fun z => g₂ z * ψ z) μ := hsource₂μ.integrable_mul hψ1
  let χ : GKEK.Phase d → ℝ := fun x => ψ (0, x)
  let K₀ : Set (GKEK.Phase d) := Prod.snd '' Kψ
  have hK₀ : IsCompact K₀ := hKψ.image continuous_snd
  have hχcont : Continuous χ :=
    hψ.1.1.continuous.comp (continuous_const.prodMk continuous_id)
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
  have hχ1 : MemLp χ 1 (GKEK.gibbs U ε) := hχcont.memLp_of_hasCompactSupport hχcompact
  have hf₁χ : Integrable (fun x => f₁ x * χ x) (GKEK.gibbs U ε) :=
    hf₁Gibbs.integrable_mul hχ1
  have hf₂χ : Integrable (fun x => f₂ x * χ x) (GKEK.gibbs U ε) :=
    hf₂Gibbs.integrable_mul hχ1
  have hL₁ : (∫ t in Ioo 0 T, ∫ x, u₁ t x * A (t, x)
      ∂GKEK.gibbs U ε ∂volume) = ∫ z, Function.uncurry u₁ z * A z ∂μ := by
    symm
    simpa [μ, A, B, Function.uncurry, GKEK.gibbsAdjointTestOperator] using
      integral_prod (fun z : ℝ × GKEK.Phase d => Function.uncurry u₁ z * A z) hu₁A
  have hL₂ : (∫ t in Ioo 0 T, ∫ x, u₂ t x * A (t, x)
      ∂GKEK.gibbs U ε ∂volume) = ∫ z, Function.uncurry u₂ z * A z ∂μ := by
    symm
    simpa [μ, A, B, Function.uncurry, GKEK.gibbsAdjointTestOperator] using
      integral_prod (fun z : ℝ × GKEK.Phase d => Function.uncurry u₂ z * A z) hu₂A
  have hS₁ : (∫ t in Ioo 0 T, ∫ x, g₁ (t, x) * ψ (t, x)
      ∂GKEK.gibbs U ε ∂volume) = ∫ z, g₁ z * ψ z ∂μ := by
    symm
    simpa [μ] using integral_prod (fun z : ℝ × GKEK.Phase d => g₁ z * ψ z) hg₁ψ
  have hS₂ : (∫ t in Ioo 0 T, ∫ x, g₂ (t, x) * ψ (t, x)
      ∂GKEK.gibbs U ε ∂volume) = ∫ z, g₂ z * ψ z ∂μ := by
    symm
    simpa [μ] using integral_prod (fun z : ℝ × GKEK.Phase d => g₂ z * ψ z) hg₂ψ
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
        (fun z : ℝ × GKEK.Phase d => (Function.uncurry u₁ z - Function.uncurry u₂ z) * A z)
        (huDiffμ.integrable_mul hA2)
  have hgDiffμ : MemLp (fun z : ℝ × GKEK.Phase d => g₁ z - g₂ z) ⊤ μ :=
    hsource₁μ.sub hsource₂μ
  have hgDiffψ : Integrable (fun z : ℝ × GKEK.Phase d => (g₁ z - g₂ z) * ψ z) μ :=
    hgDiffμ.integrable_mul hψ1
  have hSdiff : (∫ t in Ioo 0 T, ∫ x, (g₁ (t, x) - g₂ (t, x)) * ψ (t, x)
      ∂GKEK.gibbs U ε ∂volume) =
        ∫ z, (g₁ z - g₂ z) * ψ z ∂μ := by
    symm
    simpa [μ] using
      integral_prod (fun z : ℝ × GKEK.Phase d => (g₁ z - g₂ z) * ψ z) hgDiffψ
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

end GKEK.Internal.Capacity

end
