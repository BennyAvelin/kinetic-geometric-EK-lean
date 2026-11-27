/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
public import GeometricKineticEK.Frozen.Defs.gibbs
import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.ParabolicOperatorBounds
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolution

/-! # Comparison for ordered absorption coefficients -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Wells

private theorem cauchyOrderedAbsorptionGibbsLeVolume {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hU0 : ∀ q, 0 ≤ U q) : GKEK.gibbs U ε ≤ volume := by
  rw [GKEK.gibbs]
  calc
    volume.withDensity (fun x =>
        ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤
        volume.withDensity (fun _ : GKEK.Phase d => (1 : ℝ≥0∞)) := by
      apply withDensity_mono
      filter_upwards [] with x
      apply ENNReal.ofReal_le_one.mpr
      rw [Real.exp_le_one_iff]
      have hham : 0 ≤ GKEK.ham U x := by
        rw [GKEK.ham]
        exact add_nonneg (hU0 x.q) (by positivity)
      have hquot : 0 ≤ GKEK.ham U x / ε := div_nonneg hham hε.le
      have hneg : -GKEK.ham U x / ε = -(GKEK.ham U x / ε) := by ring
      rw [hneg]
      linarith
    _ = volume := by
      change volume.withDensity (1 : GKEK.Phase d → ℝ≥0∞) = volume
      exact withDensity_one

local instance cauchyOrderedAbsorptionGibbsSFinite {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) : SFinite (GKEK.gibbs U ε) := by
  rw [GKEK.gibbs]
  infer_instance

private theorem cauchyOrderedAbsorptionTestAtInitialZero {d : ℕ}
    {T : ℝ} {ψ : ℝ × GKEK.Phase d → ℝ}
    (hψD : tsupport ψ ⊆ Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))
    (x : GKEK.Phase d) : ψ (0, x) = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hz
  have hz0 : (0 : ℝ) ∈ Ioo 0 T := by
    simpa using (hψD hz).1
  exact (lt_irrefl 0) (Set.mem_Ioo.mp hz0).1

private theorem cauchyOrderedAbsorptionSolutionToSubsolution {d : ℕ}
    (direction : GKEK.KineticOperatorDirection)
    (U : GKEK.Pos d → ℝ) (γ ε T : ℝ)
    (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hu : GKEK.IsKineticCauchySolution direction U γ ε T f g κ u) :
    GKEK.IsKineticCauchySubsolution direction U γ ε T f g κ u := by
  refine ⟨?_, ?_⟩
  · exact ⟨hu.data.1, hu.data.2, hu.bounded, hu.graph,
      ⟨hu.slice_L2, hu.cont_L2⟩, hu.initial⟩
  · intro ψ hψ hψD hψnonneg
    have hterminal : Disjoint (tsupport ψ)
        ({T} ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
      apply Set.disjoint_left.mpr
      intro z hzSupport hzTerminal
      have hzT : z.1 = T := by simpa using hzTerminal.1
      have hztop : z.1 < T := (Set.mem_Ioo.mp (hψD hzSupport).1).2
      rw [hzT] at hztop
      exact (lt_irrefl T) hztop
    have hweak := hu.weak ψ ⟨hψ, hterminal⟩
    have hinitial : (∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards with x
      rw [cauchyOrderedAbsorptionTestAtInitialZero hψD x]
      simp
    rw [hinitial, add_zero] at hweak
    exact le_of_eq hweak

private theorem cauchyOrderedAbsorptionSolutionToSupersolution {d : ℕ}
    (direction : GKEK.KineticOperatorDirection)
    (U : GKEK.Pos d → ℝ) (γ ε T : ℝ)
    (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hu : GKEK.IsKineticCauchySolution direction U γ ε T f g κ u) :
    GKEK.IsKineticCauchySupersolution direction U γ ε T f g κ u := by
  refine ⟨?_, ?_⟩
  · exact ⟨hu.data.1, hu.data.2, hu.bounded, hu.graph,
      ⟨hu.slice_L2, hu.cont_L2⟩, hu.initial⟩
  · intro ψ hψ hψD hψnonneg
    have hterminal : Disjoint (tsupport ψ)
        ({T} ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
      apply Set.disjoint_left.mpr
      intro z hzSupport hzTerminal
      have hzT : z.1 = T := by simpa using hzTerminal.1
      have hztop : z.1 < T := (Set.mem_Ioo.mp (hψD hzSupport).1).2
      rw [hzT] at hztop
      exact (lt_irrefl T) hztop
    have hweak := hu.weak ψ ⟨hψ, hterminal⟩
    have hinitial : (∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards with x
      rw [cauchyOrderedAbsorptionTestAtInitialZero hψD x]
      simp
    rw [hinitial, add_zero] at hweak
    exact ge_of_eq hweak

set_option linter.style.haveILetI false in
private theorem cauchyOrderedAbsorptionShiftSupersolution {d : ℕ}
    (direction : GKEK.KineticOperatorDirection)
    (U : GKEK.Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U)
    (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ₁ κ₂ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hκ₁ : GKEK.EssentiallyBoundedOn volume Set.univ κ₁)
    (hκ₁nonneg : ∀ᵐ x ∂volume, 0 ≤ κ₁ x)
    (hu : GKEK.IsKineticCauchySolution direction U γ ε T f g κ₂ u) :
    GKEK.IsKineticCauchySupersolution direction U γ ε T f
      (fun z => g z + (κ₁ z.2 - κ₂ z.2) * u z.1 z.2) κ₁ u := by
  classical
  let D : Set (ℝ × GKEK.Phase d) := Ioo 0 T ×ˢ Set.univ
  let ν : Measure (ℝ × GKEK.Phase d) := (volume.restrict (Ioo 0 T)).prod volume
  let μ : Measure (ℝ × GKEK.Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  let δ : GKEK.Phase d → ℝ := fun x => κ₁ x - κ₂ x
  let gShift : ℝ × GKEK.Phase d → ℝ := fun z => g z + δ z.2 * u z.1 z.2
  have hdata := hu.data.2
  rcases hdata with ⟨hf, hg, hκ₂, hκ₂nonneg⟩
  have hνeq : ν = (volume.prod volume).restrict D := by
    dsimp [ν, D]
    exact Measure.restrict_prod_eq_prod_univ
      (μ := volume) (ν := (volume : Measure (GKEK.Phase d))) (Ioo 0 T)
  have hνeqVol : ν = volume.restrict D := by
    calc
      ν = (volume.prod volume).restrict D := hνeq
      _ = volume.restrict D := by rw [← Measure.volume_eq_prod]
  have hνle : ν ≤ volume.prod volume :=
    Measure.prod_mono (Measure.restrict_le_self) le_rfl
  have hGibbsLe : GKEK.gibbs U ε ≤ volume :=
    cauchyOrderedAbsorptionGibbsLeVolume U ε hε hU0
  have hμle : μ ≤ ν := Measure.prod_mono le_rfl hGibbsLe
  have hκ₁Vol : MemLp κ₁ ⊤ volume := by
    simpa [GKEK.EssentiallyBoundedOn] using hκ₁
  have hκ₂Vol : MemLp κ₂ ⊤ volume := by
    simpa [GKEK.EssentiallyBoundedOn] using hκ₂
  have hκ₁ν : MemLp (fun z : ℝ × GKEK.Phase d => κ₁ z.2) ⊤ ν :=
    hκ₁Vol.comp_snd (volume.restrict (Ioo 0 T))
  have hκ₂ν : MemLp (fun z : ℝ × GKEK.Phase d => κ₂ z.2) ⊤ ν :=
    hκ₂Vol.comp_snd (volume.restrict (Ioo 0 T))
  have hδν : MemLp (fun z : ℝ × GKEK.Phase d => δ z.2) ⊤ ν := by
    change MemLp ((fun z : ℝ × GKEK.Phase d => κ₁ z.2) -
      (fun z => κ₂ z.2)) ⊤ ν
    exact hκ₁ν.sub hκ₂ν
  have hgν : MemLp g ⊤ ν := by
    rw [hνeq]
    exact hg
  have huν : MemLp (Function.uncurry u) ⊤ ν := by
    have hsubset : D ⊆ Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)) := by
      rintro ⟨t, x⟩ ⟨ht, _⟩
      exact ⟨⟨le_of_lt ht.1, ht.2.le⟩, Set.mem_univ x⟩
    rw [hνeq]
    exact hu.bounded.mono_measure
      (Measure.restrict_mono hsubset le_rfl)
  have hδuν : MemLp (fun z : ℝ × GKEK.Phase d => δ z.2 * u z.1 z.2) ⊤ ν := by
    convert (MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) hδν huν) using 1
    ext z
    rfl
  have hgShift : GKEK.EssentiallyBoundedOn volume D gShift := by
    change MemLp gShift ⊤ (volume.restrict D)
    rw [← hνeqVol]
    change MemLp (fun z => g z + δ z.2 * u z.1 z.2) ⊤ ν
    exact hgν.add hδuν
  have hdataShift : GKEK.IsBoundedKineticCauchyData T f gShift κ₁ :=
    ⟨hf, hgShift, hκ₁, hκ₁nonneg⟩
  have hAdmissible : GKEK.KineticCauchyComparisonAdmissible U ε T f gShift κ₁ u :=
    ⟨hT, hdataShift, hu.bounded, hu.graph, ⟨hu.slice_L2, hu.cont_L2⟩, hu.initial⟩
  refine ⟨hAdmissible, ?_⟩
  intro ψ hψ hψD hψnonneg
  let K : Set (ℝ × GKEK.Phase d) := tsupport ψ
  have hK : IsCompact K := by simpa [K, HasCompactSupport] using hψ.2
  have hKmeas : MeasurableSet K := hK.measurableSet
  have hLipAll : LocallyLipschitzOn (Set.univ : Set (GKEK.Pos d)) U := by
    simpa [LocallyLipschitzOn, LocallyLipschitz] using hLip
  have hLipD : LocallyLipschitzOn (GKEK.Phase.q '' Prod.snd '' D) U :=
    hLipAll.mono (Set.subset_univ _)
  obtain ⟨hAmeas, _, hAsupport, _, C, hC, hAbounds⟩ :=
    GKEK.Internal.Cauchy.weightedTestsEquivalenceParabolicOperatorData
      U γ ε hγ hε D (isOpen_Ioo.prod isOpen_univ) hLipD direction ψ hψ hψD
  let A : ℝ × GKEK.Phase d → ℝ := fun z =>
    -GKEK.dT ψ z - GKEK.gibbsAdjointTestOperator direction U γ ε ψ z
  have hAbound₁ : ∀ᵐ z ∂((volume.prod volume).restrict K), ‖A z‖ ≤ C := by
    filter_upwards [hAbounds] with z hz
    simpa [A] using hz.1
  have hAmemLebK : MemLp A ⊤ ((volume.prod volume).restrict K) := by
    apply memLp_top_of_bound (hAmeas.aestronglyMeasurable) C
    simpa [K] using hAbound₁
  have hνKle : ν.restrict K ≤ (volume.prod volume).restrict K :=
    Measure.restrict_mono_measure hνle K
  have hAmemνK : MemLp A ⊤ (ν.restrict K) := hAmemLebK.mono_measure hνKle
  have hAmemν : MemLp (K.indicator A) ⊤ ν := by
    rw [memLp_indicator_iff_restrict hKmeas.nullMeasurableSet]
    exact hAmemνK
  have hAindicator : K.indicator A = A := by
    funext z
    by_cases hz : z ∈ K
    · simp [hz]
    · have hzero : A z = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hzA
        exact hz (hAsupport hzA)
      simp [hz, hzero]
  have hAmemμ : MemLp A ⊤ μ := by
    have h := hAmemν.mono_measure hμle
    simpa [hAindicator] using h
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hψ.1.continuous.continuousOn
  let Cψ : ℝ := |B| + 1
  have hψbound : ∀ z, ‖ψ z‖ ≤ Cψ := by
    intro z
    by_cases hz : z ∈ K
    · exact le_trans (hB z hz) (by dsimp [Cψ]; linarith [le_abs_self B])
    · have hzero : ψ z = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        exact hz
      have hCψ : 0 ≤ |B| + 1 := add_nonneg (abs_nonneg B) (by norm_num)
      simpa only [hzero, Cψ, norm_zero] using hCψ
  have hψmemμ : MemLp ψ ⊤ μ :=
    memLp_top_of_bound hψ.1.continuous.measurable.aestronglyMeasurable Cψ
      (ae_of_all _ hψbound)
  have hκ₁μ : MemLp (fun z : ℝ × GKEK.Phase d => κ₁ z.2) ⊤ μ :=
    hκ₁ν.mono_measure hμle
  have huμ : MemLp (Function.uncurry u) ⊤ μ := huν.mono_measure hμle
  have hA₁μ : MemLp (fun z => A z + κ₁ z.2 * ψ z) ⊤ μ :=
    hAmemμ.add (hκ₁μ.mul hψmemμ)
  let L₁ : ℝ × GKEK.Phase d → ℝ := fun z => u z.1 z.2 * (A z + κ₁ z.2 * ψ z)
  let L₂ : ℝ × GKEK.Phase d → ℝ := fun z => u z.1 z.2 * (A z + κ₂ z.2 * ψ z)
  let Cfun : ℝ × GKEK.Phase d → ℝ := fun z => δ z.2 * u z.1 z.2 * ψ z
  let Sg : ℝ × GKEK.Phase d → ℝ := fun z => g z * ψ z
  let SgShift : ℝ × GKEK.Phase d → ℝ := fun z => gShift z * ψ z
  have hL₁ : MemLp L₁ ⊤ μ := by
    convert MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) huμ hA₁μ using 1
    ext z
    rfl
  have hκ₂μ : MemLp (fun z : ℝ × GKEK.Phase d => κ₂ z.2) ⊤ μ :=
    hκ₂ν.mono_measure hμle
  have hA₂μ : MemLp (fun z => A z + κ₂ z.2 * ψ z) ⊤ μ :=
    hAmemμ.add (hκ₂μ.mul hψmemμ)
  have hL₂ : MemLp L₂ ⊤ μ := by
    convert MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) huμ hA₂μ using 1
    ext z
    rfl
  have hCfun : MemLp Cfun ⊤ μ := by
    have hδuμ : MemLp (fun z : ℝ × GKEK.Phase d => δ z.2 * u z.1 z.2) ⊤ μ :=
      hδuν.mono_measure hμle
    convert MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) hδuμ hψmemμ using 1
  have hSg : MemLp Sg ⊤ μ := by
    have hgμ : MemLp g ⊤ μ := hgν.mono_measure hμle
    convert MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) hgμ hψmemμ using 1
  have hSgShift : MemLp SgShift ⊤ μ := by
    have hgShiftν : MemLp gShift ⊤ ν := by
      rw [hνeqVol]
      exact hgShift
    have hgShiftμ : MemLp gShift ⊤ μ := hgShiftν.mono_measure hμle
    convert MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) hgShiftμ hψmemμ using 1
  haveI instCauchyOrderedAbsorptionStripFinite : IsFiniteMeasure μ := by
    dsimp [μ]
    exact GKEK.Internal.Cauchy.pdeKineticEvolutionComparisonStripFinite
      U ε T hε hLip hConf
  have hL₁int : Integrable L₁ μ :=
    MemLp.integrable (q := ⊤) (by norm_num) hL₁
  have hL₂int : Integrable L₂ μ :=
    MemLp.integrable (q := ⊤) (by norm_num) hL₂
  have hCint : Integrable Cfun μ :=
    MemLp.integrable (q := ⊤) (by norm_num) hCfun
  have hSgint : Integrable Sg μ :=
    MemLp.integrable (q := ⊤) (by norm_num) hSg
  have hSgShiftint : Integrable SgShift μ :=
    MemLp.integrable (q := ⊤) (by norm_num) hSgShift
  have hinitialZero : ∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with x
    rw [cauchyOrderedAbsorptionTestAtInitialZero hψD x]
    simp
  have hterminal : Disjoint (tsupport ψ)
      ({T} ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    apply Set.disjoint_left.mpr
    intro z hzSupport hzTerminal
    have hzT : z.1 = T := by simpa using hzTerminal.1
    have hztop : z.1 < T := (Set.mem_Ioo.mp (hψD hzSupport).1).2
    rw [hzT] at hztop
    exact (lt_irrefl T) hztop
  have hweak := hu.weak ψ ⟨hψ, hterminal⟩
  rw [hinitialZero, add_zero] at hweak
  have hweakProd : (∫ z, L₂ z ∂μ) = ∫ z, Sg z ∂μ := by
    rw [integral_prod L₂ hL₂int, integral_prod Sg hSgint]
    exact hweak
  have hL₁eq : L₁ = fun z => L₂ z + Cfun z := by
    funext z
    dsimp [L₁, L₂, Cfun, A, δ]
    ring
  have hSgShiftEq : SgShift = fun z => Sg z + Cfun z := by
    funext z
    dsimp [SgShift, Sg, Cfun, gShift, δ]
    ring
  have hshiftProd : (∫ z, L₁ z ∂μ) = ∫ z, SgShift z ∂μ := by
    calc
      (∫ z, L₁ z ∂μ) = ∫ z, (L₂ z + Cfun z) ∂μ := by rw [hL₁eq]
      _ = (∫ z, L₂ z ∂μ) + ∫ z, Cfun z ∂μ := integral_add hL₂int hCint
      _ = (∫ z, Sg z ∂μ) + ∫ z, Cfun z ∂μ := by rw [hweakProd]
      _ = ∫ z, (Sg z + Cfun z) ∂μ := (integral_add hSgint hCint).symm
      _ = ∫ z, SgShift z ∂μ := by rw [hSgShiftEq]
  have hfinal :
    (∫ t in Ioo 0 T, ∫ x,
        u t x * (-GKEK.dT ψ (t, x)
          - GKEK.gibbsAdjointTestOperator direction U γ ε ψ (t, x)
          + κ₁ x * ψ (t, x)) ∂GKEK.gibbs U ε ∂volume) =
      ∫ t in Ioo 0 T, ∫ x, gShift (t, x) * ψ (t, x)
        ∂GKEK.gibbs U ε ∂volume := by
    calc
      (∫ t in Ioo 0 T, ∫ x,
          u t x * (-GKEK.dT ψ (t, x)
            - GKEK.gibbsAdjointTestOperator direction U γ ε ψ (t, x)
            + κ₁ x * ψ (t, x)) ∂GKEK.gibbs U ε ∂volume) =
          ∫ z, L₁ z ∂μ := by
            symm
            simpa [L₁, μ, A, GKEK.gibbsAdjointTestOperator] using
              integral_prod L₁ hL₁int
      _ = ∫ z, SgShift z ∂μ := hshiftProd
      _ = ∫ t in Ioo 0 T, ∫ x, gShift (t, x) * ψ (t, x)
          ∂GKEK.gibbs U ε ∂volume := by
            simpa [SgShift, μ] using integral_prod SgShift hSgShiftint
  exact ge_of_eq (by simpa [gShift, δ] using hfinal)

private theorem cauchyOrderedAbsorptionZeroSubsolution {d : ℕ}
    (direction : GKEK.KineticOperatorDirection)
    (U : GKEK.Pos d → ℝ) (γ ε T : ℝ) (hT : 0 < T)
    (κ : GKEK.Phase d → ℝ)
    (hκ : GKEK.EssentiallyBoundedOn volume Set.univ κ)
    (hκnonneg : ∀ᵐ x ∂volume, 0 ≤ κ x) :
    GKEK.IsKineticCauchySubsolution direction U γ ε T (fun _ => 0)
      (fun _ => 0) κ (fun _ _ => 0) := by
  classical
  refine ⟨?_, ?_⟩
  · refine ⟨hT, ?_, ?_, ?_, ?_, ?_⟩
    · change MemLp (fun _ : GKEK.Phase d => (0 : ℝ)) ⊤ (volume.restrict Set.univ) ∧
        MemLp (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) ⊤
          (volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))) ∧
        MemLp κ ⊤ (volume.restrict Set.univ) ∧ _
      exact ⟨MemLp.zero, MemLp.zero, hκ, hκnonneg⟩
    · change MemLp (Function.uncurry (fun (_ : ℝ) (_ : GKEK.Phase d) => (0 : ℝ))) ⊤
        (volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))))
      exact MemLp.zero
    · refine ⟨fun _ => 0, ?_⟩
      constructor
      · exact MemLp.zero
      constructor
      · exact MemLp.zero
      · refine ⟨isOpen_Ioo.prod isOpen_univ, aestronglyMeasurable_zero, ?_, ?_, ?_⟩
        · intro K hK hKD
          exact MemLp.zero
        · intro K hK hKD
          exact MemLp.zero
        · intro φ hφ hφD i
          simp [Function.uncurry]
    · refine ⟨?_, ?_⟩
      · intro t ht
        exact MemLp.zero
      · intro t ht
        simpa using (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => (0 : ℝ))
          (𝓝[Icc 0 T] t) (𝓝 0))
    · exact Filter.Eventually.of_forall fun _ => by simp
  · intro ψ hψ hψD hψnonneg
    simp

private theorem cauchyOrderedAbsorptionSourceNonnegOnStrip {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ)
    (g : ℝ × GKEK.Phase d → ℝ)
    (hg : ∀ᵐ z ∂((volume.prod (GKEK.gibbs U ε)).restrict
      (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)))), 0 ≤ g z) :
    ∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)), 0 ≤ g z := by
  let D : Set (ℝ × GKEK.Phase d) := Ioo 0 T ×ˢ Set.univ
  have hstripEq : (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε) =
      (volume.prod (GKEK.gibbs U ε)).restrict D := by
    dsimp [D]
    exact Measure.restrict_prod_eq_prod_univ (μ := volume)
      (ν := GKEK.gibbs U ε) (Ioo 0 T)
  have hD : D ⊆ Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)) := by
    rintro ⟨t, x⟩ ⟨ht, _⟩
    exact ⟨ht.1, Set.mem_univ x⟩
  rw [hstripEq]
  exact ae_mono (Measure.restrict_mono hD le_rfl) hg

private theorem cauchyOrderedAbsorptionKappaOrderOnStrip {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hT : 0 < T)
    (κ₁ κ₂ : GKEK.Phase d → ℝ)
    (hκ : ∀ᵐ x ∂GKEK.gibbs U ε, κ₂ x ≤ κ₁ x) :
    ∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)),
      κ₂ z.2 ≤ κ₁ z.2 := by
  let τ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hτpos : τ Set.univ ≠ 0 := by
    dsimp [τ]
    rw [Measure.restrict_apply_univ]
    exact ne_of_gt ((Measure.measure_Ioo_pos volume).2 hT)
  have hmap : ∀ᵐ x ∂(τ.prod (GKEK.gibbs U ε)).map Prod.snd,
      κ₂ x ≤ κ₁ x := by
    rw [Measure.map_snd_prod, Measure.ae_ennreal_smul_measure_eq hτpos]
    exact hκ
  have h := ae_of_ae_map measurable_snd.aemeasurable hmap
  simpa [τ] using h

private theorem cauchyOrderedAbsorptionNonnegOnStrip {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ)
    (hGibbsLe : GKEK.gibbs U ε ≤ volume)
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ)
    (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ)
    (u : ℝ → GKEK.Phase d → ℝ)
    (hu : GKEK.IsKineticCauchySolution direction U γ ε T f g κ u)
    (hpos : ∀ t, t ∈ Icc 0 T → ∀ᵐ x ∂GKEK.gibbs U ε, 0 ≤ u t x) :
    ∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)),
      0 ≤ u z.1 z.2 := by
  classical
  let D : Set (ℝ × GKEK.Phase d) := Ioo 0 T ×ˢ Set.univ
  let ν : Measure (ℝ × GKEK.Phase d) := (volume.restrict (Ioo 0 T)).prod volume
  let μ : Measure (ℝ × GKEK.Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  have hνeq : ν = (volume.prod volume).restrict D := by
    dsimp [ν, D]
    exact Measure.restrict_prod_eq_prod_univ
      (μ := volume) (ν := (volume : Measure (GKEK.Phase d))) (Ioo 0 T)
  have hclosed : D ⊆ Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)) := by
    rintro ⟨t, x⟩ ⟨ht, _⟩
    exact ⟨⟨le_of_lt ht.1, ht.2.le⟩, Set.mem_univ x⟩
  have huν : MemLp (Function.uncurry u) ⊤ ν := by
    rw [hνeq]
    exact hu.bounded.mono_measure (Measure.restrict_mono hclosed le_rfl)
  have hνle : ν ≤ volume.prod volume :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  have hμle : μ ≤ ν := Measure.prod_mono le_rfl hGibbsLe
  have huμ : MemLp (Function.uncurry u) ⊤ μ := huν.mono_measure hμle
  have huAE : Function.uncurry u =ᵐ[μ]
      AEStronglyMeasurable.mk (Function.uncurry u) huμ.aestronglyMeasurable :=
    huμ.aestronglyMeasurable.ae_eq_mk
  let uRep : ℝ × GKEK.Phase d → ℝ :=
    AEStronglyMeasurable.mk (Function.uncurry u) huμ.aestronglyMeasurable
  have huRepMeas : Measurable uRep := by
    exact huμ.aestronglyMeasurable.measurable_mk
  have hslice : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      (fun x => u t x) =ᵐ[GKEK.gibbs U ε] (fun x => uRep (t, x)) := by
    have h := Measure.ae_ae_eq_curry_of_prod huAE
    filter_upwards [h] with t ht
    filter_upwards [ht] with x hx
    simpa [uRep, Function.curry, Function.uncurry] using hx
  have hrepPos : ∀ᵐ z ∂μ, 0 ≤ uRep z := by
    rw [Measure.ae_prod_iff_ae_ae (by measurability)]
    have htime : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), t ∈ Ioo 0 T :=
      ae_restrict_mem measurableSet_Ioo
    filter_upwards [hslice, htime] with t hslice ht
    have ht : t ∈ Icc 0 T := by
      exact ⟨le_of_lt ht.1, ht.2.le⟩
    filter_upwards [hslice, hpos t ht] with x hEq hx
    have hRep : 0 ≤ uRep (t, x) := by
      rw [← hEq]
      exact hx
    exact hRep
  filter_upwards [huAE, hrepPos] with z huEq huNonneg
  change 0 ≤ Function.uncurry u z
  rw [huEq]
  exact huNonneg

/-- The ordered absorption step in the proof of item (item:cauchy-comparison). Nonnegative common
data and ordered absorption coefficients make the second solution nonnegative, turn it into a
supersolution with the adjusted source, and yield comparison. -/
theorem cauchy_ordered_absorption {d : ℕ} (hd : 1 ≤ d)
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ₁ κ₂ : GKEK.Phase d → ℝ)
    (u₁ u₂ : ℝ → GKEK.Phase d → ℝ)
    (hf_nonneg : ∀ᵐ x ∂GKEK.gibbs U ε, 0 ≤ f x)
    (hg_nonneg : ∀ᵐ z ∂((volume.prod (GKEK.gibbs U ε)).restrict
      (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)))), 0 ≤ g z)
    (hκ_order : ∀ᵐ x ∂GKEK.gibbs U ε, κ₂ x ≤ κ₁ x)
    (hu₁ : GKEK.Internal.Wells.kineticCauchySolution direction U hU_lip
      hU_nonneg hU_confined γ hγ ε hε f g κ₁ u₁)
    (hu₂ : GKEK.Internal.Wells.kineticCauchySolution direction U hU_lip
      hU_nonneg hU_confined γ hγ ε hε f g κ₂ u₂) :
    (∀ T : ℝ, 0 < T → GKEK.IsKineticCauchySupersolution direction U γ ε T f
      (fun z => g z + (κ₁ z.2 - κ₂ z.2) * u₂ z.1 z.2) κ₁ u₂) ∧
    (∀ᵐ z ∂((volume.prod (GKEK.gibbs U ε)).restrict
      (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)))),
        0 ≤ g z ∧ g z ≤ g z + (κ₁ z.2 - κ₂ z.2) * u₂ z.1 z.2) ∧
    (∀ t, 0 ≤ t → ∀ᵐ x ∂GKEK.gibbs U ε, 0 ≤ u₂ t x) ∧
    ∀ t, 0 ≤ t → ∀ᵐ x ∂GKEK.gibbs U ε, u₁ t x ≤ u₂ t x := by
  classical
  have hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U := hU_confined
  rcases hu₁ with ⟨_, _, _, _, hκ₁Bound, _, hκ₁Nonneg, hsol₁⟩
  rcases hu₂ with ⟨_, _, _, _, hκ₂Bound, _, hκ₂Nonneg, hsol₂⟩
  have hGibbsLe : GKEK.gibbs U ε ≤ volume :=
    cauchyOrderedAbsorptionGibbsLeVolume U ε hε hU_nonneg
  have hEvolution := GKEK.Internal.Cauchy.pdeKineticEvolution
    hd U γ ε hγ hε hU_lip
  have hcomparison := hEvolution.2.2.2.1
  have hu₂_nonneg : ∀ t, 0 ≤ t → ∀ᵐ x ∂GKEK.gibbs U ε, 0 ≤ u₂ t x := by
    intro t ht
    let T : ℝ := t + 1
    have hT : 0 < T := by dsimp [T]; linarith
    have hu₂T := hsol₂ T hT
    have hzeroSub := cauchyOrderedAbsorptionZeroSubsolution
      direction U γ ε T hT κ₂ hκ₂Bound hκ₂Nonneg
    have hu₂Super := cauchyOrderedAbsorptionSolutionToSupersolution
      direction U γ ε T f g κ₂ u₂ hu₂T
    have hgT := cauchyOrderedAbsorptionSourceNonnegOnStrip U ε T g hg_nonneg
    have hcmp := hcomparison T hT hU_nonneg hConf direction κ₂
      (fun _ => 0) f (fun _ => 0) g (fun _ _ => 0) u₂
      hzeroSub hu₂Super hf_nonneg hgT
    have htime := hcmp t ⟨ht, by dsimp [T]; linarith⟩
    change ∀ᵐ x ∂GKEK.gibbs U ε, (fun _ : GKEK.Phase d => 0) x ≤ u₂ t x at htime
    filter_upwards [htime] with x hx
    simpa using hx
  have hsourceUpperStrip : ∀ T : ℝ, 0 < T →
      ∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)),
        g z ≤ g z + (κ₁ z.2 - κ₂ z.2) * u₂ z.1 z.2 := by
    intro T hT
    have hκT := cauchyOrderedAbsorptionKappaOrderOnStrip
      U ε T hT κ₁ κ₂ hκ_order
    have hu₂T := hsol₂ T hT
    have hposT : ∀ t, t ∈ Icc 0 T →
        ∀ᵐ x ∂GKEK.gibbs U ε, 0 ≤ u₂ t x := by
      intro t ht
      exact hu₂_nonneg t ht.1
    have hu₂Strip := cauchyOrderedAbsorptionNonnegOnStrip
      U ε T hGibbsLe direction γ f g κ₂ u₂ hu₂T hposT
    filter_upwards [hκT, hu₂Strip] with z hκ hu₂
    have hδ : 0 ≤ κ₁ z.2 - κ₂ z.2 := sub_nonneg.mpr hκ
    exact le_add_of_nonneg_right (mul_nonneg hδ hu₂)
  have hpositiveUnion :
      (⋃ n : ℕ, Ioo (0 : ℝ) ((n : ℝ) + 1) ×ˢ (Set.univ : Set (GKEK.Phase d))) =
        Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)) := by
    ext z
    rcases z with ⟨t, x⟩
    constructor
    · intro hz
      rcases Set.mem_iUnion.mp hz with ⟨n, hn⟩
      have ht : t ∈ Ioo (0 : ℝ) ((n : ℝ) + 1) := (Set.mem_prod.mp hn).1
      exact Set.mem_prod.mpr ⟨Set.mem_Ioi.mpr (Set.mem_Ioo.mp ht).1,
        Set.mem_univ x⟩
    · intro ht
      obtain ⟨n, hn⟩ := exists_nat_gt t
      have htpos : 0 < t := Set.mem_Ioi.mp (Set.mem_prod.mp ht).1
      apply Set.mem_iUnion.mpr
      refine ⟨n, Set.mem_prod.mpr ?_⟩
      exact ⟨Set.mem_Ioo.mpr ⟨htpos, by linarith⟩, Set.mem_univ x⟩
  have hsourceUpper : ∀ᵐ z ∂((volume.prod (GKEK.gibbs U ε)).restrict
      (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)))),
      g z ≤ g z + (κ₁ z.2 - κ₂ z.2) * u₂ z.1 z.2 := by
    rw [← hpositiveUnion, MeasureTheory.ae_restrict_iUnion_iff]
    intro n
    let T : ℝ := (n : ℝ) + 1
    have hT : 0 < T := by dsimp [T]; positivity
    have hstripEq : (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε) =
        (volume.prod (GKEK.gibbs U ε)).restrict
          (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
      exact Measure.restrict_prod_eq_prod_univ (μ := volume)
        (ν := GKEK.gibbs U ε) (Ioo 0 T)
    rw [← hstripEq]
    exact hsourceUpperStrip T hT
  refine ⟨?_, ?_, hu₂_nonneg, ?_⟩
  · intro T hT
    have hu₂T := hsol₂ T hT
    exact cauchyOrderedAbsorptionShiftSupersolution direction U γ ε T
      hγ hε hT hU_lip hU_nonneg hConf f g κ₁ κ₂ u₂
      hκ₁Bound hκ₁Nonneg hu₂T
  · filter_upwards [hg_nonneg, hsourceUpper] with z hg hupper
    exact ⟨hg, hupper⟩
  · intro t ht
    let T : ℝ := t + 1
    have hT : 0 < T := by dsimp [T]; linarith
    have hu₁T := hsol₁ T hT
    have hu₂T := hsol₂ T hT
    have hsub₁ := cauchyOrderedAbsorptionSolutionToSubsolution
      direction U γ ε T f g κ₁ u₁ hu₁T
    have hsuper₂ := cauchyOrderedAbsorptionShiftSupersolution
      direction U γ ε T hγ hε hT hU_lip hU_nonneg hConf f g κ₁ κ₂ u₂
      hκ₁Bound hκ₁Nonneg hu₂T
    let D : Set (ℝ × GKEK.Phase d) := Ioo 0 T ×ˢ Set.univ
    have hD : D ⊆ Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)) := by
      rintro ⟨s, x⟩ ⟨hs, _⟩
      exact ⟨hs.1, Set.mem_univ x⟩
    have hstripEq : (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε) =
        (volume.prod (GKEK.gibbs U ε)).restrict D := by
      exact Measure.restrict_prod_eq_prod_univ (μ := volume)
        (ν := GKEK.gibbs U ε) (Ioo 0 T)
    have hsourceT : ∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod
        (GKEK.gibbs U ε)),
        g z ≤ g z + (κ₁ z.2 - κ₂ z.2) * u₂ z.1 z.2 := by
      rw [hstripEq]
      exact ae_mono (Measure.restrict_mono hD le_rfl) hsourceUpper
    have hcmp := hcomparison T hT hU_nonneg hConf direction κ₁ f f g
      (fun z => g z + (κ₁ z.2 - κ₂ z.2) * u₂ z.1 z.2) u₁ u₂
      hsub₁ hsuper₂ (ae_of_all _ fun _ => le_rfl) hsourceT
    exact hcmp t ⟨ht, by dsimp [T]; linarith⟩

end GKEK.Internal.Wells
