/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs
public import GeometricKineticEK.Helper.Diffusive.CgLemFixedComparison

/-! The fixed-well Gibbs integral comparison for a cusp transverse profile. -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace GKEK.Internal.Cusp

/-- Equation (sh:eq:gibbs-equivalence). The Gibbs mass of the reference profile has a polynomial
lower bound, and the perturbed-to-reference partition ratio tends to one on the fixed
source-relative well. -/
theorem cuspGibbsEquivalence {N : ℕ} (S : CuspGibbsSetup N) :
    ∃ c ε₀, 0 < c ∧ 0 < ε₀ ∧
      (∀ ε ∈ Ioo 0 ε₀, c * ε ^ N ≤ cuspGibbsIntegral S S.G ε) ∧
      Filter.Tendsto
        (fun ε => cuspGibbsIntegral S S.W ε / cuspGibbsIntegral S S.G ε)
        (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  let K : Set (EuclideanSpace ℝ (Fin N)) := cuspGibbsWell S
  let R : EuclideanSpace ℝ (Fin N) → ℝ := fun y => S.W y - S.G y
  let Z : ℝ → ℝ := fun ε => ∫ y in K, Real.exp (-S.G y / ε)
  let θ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun ε y => Real.exp (-R y / ε)
  have hGcontinuous : ContinuousOn S.G S.Y₀ :=
    S.G_convex.continuousOn S.Y₀_open
  have hKopen : IsOpen K := by
    change IsOpen (S.Y₀ ∩ S.G ⁻¹' Iio S.rstar)
    exact hGcontinuous.isOpen_inter_preimage S.Y₀_open isOpen_Iio
  have hKbounded : Bornology.IsBounded K :=
    S.compactSublevel.isBounded.subset subset_closure
  have hKconvex : Convex ℝ K := by
    change Convex ℝ {y ∈ S.Y₀ | S.G y < S.rstar}
    exact S.G_convex.convex_lt S.rstar
  have hKzero : (0 : EuclideanSpace ℝ (Fin N)) ∈ K := by
    change (0 : EuclideanSpace ℝ (Fin N)) ∈ S.Y₀ ∧ S.G 0 < S.rstar
    exact ⟨S.zero_mem_Y₀, by rw [S.G_zero]; exact S.rstar_pos⟩
  have hKclosure : closure K ⊆ S.Y₀ := by
    simpa [K, cuspGibbsWell] using S.compactSublevel_subset
  obtain ⟨V, _hVopen, hclosureV, hWcontinuous⟩ := S.W_near_continuous
  have hWclosure : ContinuousOn S.W (closure K) := hWcontinuous.mono hclosureV
  have hGclosure : ContinuousOn S.G (closure K) := hGcontinuous.mono hKclosure
  have hRclosure : ContinuousOn R (closure K) := by
    dsimp [R]
    exact hWclosure.sub hGclosure
  have hRmeas : AEStronglyMeasurable R (volume.restrict K) :=
    (hRclosure.mono subset_closure).aestronglyMeasurable hKopen.measurableSet
  have hRbound : ∀ y ∈ K, |R y| ≤ S.G y / 8 := by
    intro y hy
    have hmod := S.W_modulus y (subset_closure hy)
    have hGy : 0 ≤ S.G y := S.G_nonneg y hy.1
    have hω := S.omega_eighth (S.G y) ⟨hGy, hy.2.le⟩
    dsimp [R]
    exact hmod.trans hω
  have hRsmall : ∀ δ, 0 < δ → ∃ tδ, 0 < tδ ∧
      ∀ y ∈ K, S.G y ≤ tδ → |R y| ≤ δ * S.G y := by
    intro δ hδ
    have hev : {t : ℝ | dist (S.omega t / t) 0 < δ} ∈ 𝓝[>] (0 : ℝ) :=
      Metric.tendsto_nhds.mp S.omega_small δ hδ
    obtain ⟨u, hu, husub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hu
    refine ⟨η / 2, by positivity, ?_⟩
    intro y hy hGySmall
    have hmod := S.W_modulus y (subset_closure hy)
    have hGyNonneg : 0 ≤ S.G y := S.G_nonneg y hy.1
    by_cases hGyZero : S.G y = 0
    · rw [hGyZero, S.omega_zero] at hmod
      simpa [R, hGyZero] using hmod
    · have hGyPos : 0 < S.G y := lt_of_le_of_ne hGyNonneg (Ne.symm hGyZero)
      have hGyLt : S.G y < η := by linarith
      have hGyBall : S.G y ∈ Metric.ball (0 : ℝ) η := by
        change dist (S.G y) 0 < η
        simpa [Real.dist_eq, abs_of_nonneg hGyNonneg] using hGyLt
      have hGyU : S.G y ∈ u := hball hGyBall
      have hratioDist := husub ⟨hGyU, hGyPos⟩
      have hratioAbs : |S.omega (S.G y) / S.G y| < δ := by
        rw [abs_div, abs_of_pos hGyPos]
        simpa [abs_of_pos hGyPos] using hratioDist
      have hratio : S.omega (S.G y) / S.G y < δ := (abs_lt.mp hratioAbs).2
      have hω : S.omega (S.G y) < δ * S.G y :=
        (div_lt_iff₀ hGyPos).mp hratio
      exact (hmod.trans hω.le)
  obtain ⟨c, ε₀, hc, hε₀, hmass, hcomparison_all⟩ :=
    GKEK.Internal.Diffusive.fixedComparison K S.Y₀
      hKopen hKbounded hKconvex hKzero S.Y₀_open hKclosure S.Y₀_convex
      S.G S.G_convex S.G_nonneg S.G_zero
  have hcomparison := hcomparison_all R hRmeas hRbound hRsmall
  have hcomparison' :
      Tendsto
        (fun ε =>
          (∫ y in K, |θ ε y - 1| * Real.exp (-S.G y / ε)) / Z ε +
            (∫ y in K, (θ ε y + (θ ε y)⁻¹ - 2) * Real.exp (-S.G y / ε)) / Z ε)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa [Z, θ, R] using hcomparison.2
  have hZeq (ε : ℝ) : Z ε = cuspGibbsIntegral S S.G ε := rfl
  have hKfinite : volume K ≠ ⊤ := hKbounded.measure_lt_top.ne
  have hratio_limit :
      Filter.Tendsto
        (fun ε => cuspGibbsIntegral S S.W ε / cuspGibbsIntegral S S.G ε)
        (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    have hsmall := Metric.tendsto_nhds.mp hcomparison' δ hδ
    filter_upwards [hsmall, hcomparison.1] with ε hsmallε hZpos
    change 0 < Z ε at hZpos
    have hεZ : 0 < Z ε := hZpos
    let a : ℝ :=
      (∫ y in K, |θ ε y - 1| * Real.exp (-S.G y / ε)) / Z ε
    let b : ℝ :=
      (∫ y in K, (θ ε y + (θ ε y)⁻¹ - 2) * Real.exp (-S.G y / ε)) / Z ε
    let d : ℝ := a + b
    have ha_nonneg : 0 ≤ a := by
      dsimp [a]
      exact div_nonneg (integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
        hεZ.le
    have hb_nonneg : 0 ≤ b := by
      dsimp [b]
      apply div_nonneg _ hεZ.le
      apply integral_nonneg
      intro y
      have hθ : 0 < θ ε y := Real.exp_pos _
      have hidentity : θ ε y + (θ ε y)⁻¹ - 2 = (θ ε y - 1) ^ 2 / θ ε y := by
        field_simp [ne_of_gt hθ]
        ring
      change 0 ≤ (θ ε y + (θ ε y)⁻¹ - 2) * Real.exp (-S.G y / ε)
      rw [hidentity]
      positivity
    have hd_nonneg : 0 ≤ d := by dsimp [d]; linarith
    have hsmallDAbs : |d| < δ := by
      change dist d 0 < δ at hsmallε
      simpa only [Real.dist_eq, sub_zero] using hsmallε
    have hsmallD : d < δ := (abs_lt.mp hsmallDAbs).2
    have hthetaWcont :
        ContinuousOn (fun y => θ ε y * Real.exp (-S.G y / ε)) (closure K) := by
      dsimp [θ, R]
      fun_prop
    have hGweightcont :
        ContinuousOn (fun y => Real.exp (-S.G y / ε)) (closure K) := by
      fun_prop
    have hdiffcont :
        ContinuousOn
          (fun y => (θ ε y - 1) * Real.exp (-S.G y / ε)) (closure K) := by
      fun_prop
    have hthetaWint : IntegrableOn
        (fun y => θ ε y * Real.exp (-S.G y / ε)) K volume :=
      hthetaWcont.integrableOn_of_subset_isCompact S.compactSublevel
        hKopen.measurableSet subset_closure hKfinite
    have hGweightint : IntegrableOn
        (fun y => Real.exp (-S.G y / ε)) K volume :=
      hGweightcont.integrableOn_of_subset_isCompact S.compactSublevel
        hKopen.measurableSet subset_closure hKfinite
    have hdiffint : IntegrableOn
        (fun y => (θ ε y - 1) * Real.exp (-S.G y / ε)) K volume :=
      hdiffcont.integrableOn_of_subset_isCompact S.compactSublevel
        hKopen.measurableSet subset_closure hKfinite
    have hWintegral : cuspGibbsIntegral S S.W ε =
        ∫ y in K, θ ε y * Real.exp (-S.G y / ε) := by
      rw [cuspGibbsIntegral]
      apply setIntegral_congr_fun hKopen.measurableSet
      intro y hy
      have hexp : -S.W y / ε = (-R y / ε) + (-S.G y / ε) := by
        dsimp [R]
        ring
      change Real.exp (-S.W y / ε) = θ ε y * Real.exp (-S.G y / ε)
      rw [hexp, Real.exp_add]
    have hnum : cuspGibbsIntegral S S.W ε - cuspGibbsIntegral S S.G ε =
        ∫ y in K, (θ ε y - 1) * Real.exp (-S.G y / ε) := by
      rw [hWintegral, cuspGibbsIntegral]
      calc
        (∫ y in K, θ ε y * Real.exp (-S.G y / ε)) -
            ∫ y in K, Real.exp (-S.G y / ε) =
            ∫ y in K, (θ ε y * Real.exp (-S.G y / ε) - Real.exp (-S.G y / ε)) := by
              rw [integral_sub hthetaWint hGweightint]
        _ = ∫ y in K, (θ ε y - 1) * Real.exp (-S.G y / ε) := by
              apply setIntegral_congr_fun hKopen.measurableSet
              intro y hy
              ring
    have hratio_diff :
        cuspGibbsIntegral S S.W ε / Z ε - 1 =
          (∫ y in K, (θ ε y - 1) * Real.exp (-S.G y / ε)) / Z ε := by
      have hnum' : cuspGibbsIntegral S S.W ε - Z ε =
          ∫ y in K, (θ ε y - 1) * Real.exp (-S.G y / ε) := by
        simpa [hZeq] using hnum
      calc
        cuspGibbsIntegral S S.W ε / Z ε - 1 =
            (cuspGibbsIntegral S S.W ε - Z ε) / Z ε := by
              field_simp
        _ = _ := by rw [hnum']
    have hdiffBound :
        |∫ y in K, (θ ε y - 1) * Real.exp (-S.G y / ε)| ≤
          ∫ y in K, |θ ε y - 1| * Real.exp (-S.G y / ε) := by
      calc
        |∫ y in K, (θ ε y - 1) * Real.exp (-S.G y / ε)| ≤
            ∫ y in K, |(θ ε y - 1) * Real.exp (-S.G y / ε)| :=
              abs_integral_le_integral_abs
        _ = ∫ y in K, |θ ε y - 1| * Real.exp (-S.G y / ε) := by
              apply setIntegral_congr_fun hKopen.measurableSet
              intro y hy
              change |(θ ε y - 1) * Real.exp (-S.G y / ε)| =
                |θ ε y - 1| * Real.exp (-S.G y / ε)
              rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    have hratioBound :
        |cuspGibbsIntegral S S.W ε / Z ε - 1| ≤ a := by
      rw [hratio_diff, abs_div, abs_of_pos hεZ]
      exact div_le_div_of_nonneg_right hdiffBound hεZ.le
    have hratioBound' :
        |cuspGibbsIntegral S S.W ε / Z ε - 1| ≤ d := by
      dsimp [d, a, b]
      linarith [hratioBound, hb_nonneg]
    have hratioBound'' :
        |cuspGibbsIntegral S S.W ε / cuspGibbsIntegral S S.G ε - 1| ≤ d := by
      simpa [hZeq] using hratioBound'
    have : dist
        (cuspGibbsIntegral S S.W ε / cuspGibbsIntegral S S.G ε) 1 < δ := by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (by simpa using hratioBound'') hsmallD
    simpa using this
  refine ⟨c, ε₀, hc, hε₀, ?_, hratio_limit⟩
  intro ε hε
  rcases hε with ⟨hεpos, hεlt⟩
  simpa [cuspGibbsIntegral, cuspGibbsWell, K] using hmass ε hεpos hεlt
end GKEK.Internal.Cusp

end
