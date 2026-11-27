/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.ShLemGibbsCuspSpecialization

/-! # The off-plane area estimate for the cusp cut -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Cusp

private def cuspOffPlaneGeometryData {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1} {U : Pos d → ℝ}
    {qa qb : Pos d} (geo : CuspGeometrySeparation hd U qa qb) : CuspGeometryData hd U :=
  { chart := geo.chart
    height := geo.height
    radius := geo.radius
    radius_pos := geo.radius_pos
    transverseDomain := geo.transverseDomain
    transverseDomain_open := geo.transverseDomain_open
    transverseDomain_convex := geo.transverseDomain_convex
    zero_mem_transverseDomain := geo.zero_mem_transverseDomain
    unstable := geo.unstable
    transverse := geo.transverse
    modulus := geo.modulus
    unstable_convex := geo.unstable_convex
    transverse_convex := geo.transverse_convex
    unstable_nonneg := geo.unstable_nonneg
    transverse_nonneg := geo.transverse_nonneg
    unstable_zero := geo.unstable_zero
    transverse_zero := geo.transverse_zero
    modulus_monotone := geo.modulus_monotone
    modulus_nonneg := geo.modulus_nonneg
    modulus_zero := geo.modulus_zero
    modulus_small := geo.modulus_small
    split := geo.split
    compactRadius := geo.compactRadius
    compactRadius_pos := geo.compactRadius_pos
    compactSublevel := geo.compactSublevel
    compactSublevel_subset := geo.compactSublevel_subset
    saddleRadius := geo.saddleRadius
    saddleRadius_pos := geo.saddleRadius_pos
    saddleRadius_le := geo.saddleRadius_le
    modulus_eighth := geo.modulus_eighth }

/-- The off plane area step in the proof of Theorem (sh:thm:capacity). The part of the separating
surface outside its saddle-plane patch is exponentially smaller than the transverse Gibbs mass. -/
theorem cuspOffPlaneAreaEstimate {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (hstand : GKEK.Standing U qa qb) :
    ∃ C ε₀, 0 < C ∧ 0 < ε₀ ∧
      (let Sout := Set.diff (frontier geo.separatingDomain)
        (geo.chart.symm '' (WithLp.toLp 2 ''
          ({0} ×ˢ {y | geo.transverse y < geo.saddleRadius})))
       let Iout := fun ε => Real.exp (geo.height / ε) *
         ∫ q in Sout, Real.exp (-U q / ε) ∂μHE[d - 1]
       (∀ ε ∈ Ioo 0 (min ε₀ geo.areaScale),
          Iout ε ≤ C * Real.exp (-geo.separationGap / ε)) ∧
       (∀ ε ∈ Ioo 0 (min ε₀ geo.areaScale),
          0 < ∫ y in {y | geo.transverse y < geo.saddleRadius},
            Real.exp (-(cuspPlaneData geo.chart U geo.height geo.unstable
              geo.transverse).potential y / ε)
              ∂volume ∧
          Integrable (fun y =>
            Real.exp (-(cuspPlaneData geo.chart U geo.height geo.unstable
              geo.transverse).potential y / ε))
              (volume.restrict {y | geo.transverse y < geo.saddleRadius})) ∧
       Filter.Tendsto
         (fun ε => Iout ε /
           (∫ y in {y | geo.transverse y < geo.saddleRadius},
             Real.exp (-(cuspPlaneData geo.chart U geo.height geo.unstable
               geo.transverse).potential y / ε)
               ∂volume))
         (nhdsWithin 0 (Ioi 0)) (nhds 0)) := by
  obtain ⟨S, hSG, hSr, hSY₀, hSW, hGibbs, _hcompact⟩ :=
    cuspPlaneGibbsSpecialization hd U (cuspOffPlaneGeometryData geo) hstand.lip
  obtain ⟨c, Cg, εg, hc, hCg, hεg, hbounds, hratio, _htail⟩ := hGibbs
  have hnear :
      {ε : ℝ | dist (cuspGibbsIntegral S S.W ε / cuspGibbsIntegral S S.G ε) 1 < 1 / 2}
        ∈ nhdsWithin 0 (Ioi 0) := by
    exact Metric.tendsto_nhds.mp hratio (1 / 2 : ℝ) (by norm_num)
  obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnear
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
  let ε₀ : ℝ := min εg r
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    positivity
  let Y : Set (EuclideanSpace ℝ (Fin (d - 1))) := {y | geo.transverse y < geo.saddleRadius}
  let W : EuclideanSpace ℝ (Fin (d - 1)) → ℝ :=
    (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential
  have hwell : cuspGibbsWell S = Y := by
    ext y
    simp only [cuspGibbsWell, Set.mem_ofPred_eq, Y, hSY₀, hSG, hSr]
    constructor
    · exact fun hy => hy.2
    · intro hy
      refine ⟨?_, hy⟩
      apply geo.compactSublevel_subset
      apply subset_closure
      change geo.transverse y < geo.compactRadius
      exact lt_of_lt_of_le hy geo.saddleRadius_le
  have hW : S.W = W := by
    dsimp [W]
    exact hSW
  have hIWeq (ε : ℝ) :
      cuspGibbsIntegral S S.W ε = ∫ y in Y, Real.exp (-W y / ε) ∂volume := by
    simp [cuspGibbsIntegral, hwell, hW]
  let μ : Measure (Pos d) := μHE[d - 1]
  let Sout : Set (Pos d) := Set.diff (frontier geo.separatingDomain)
    (geo.chart.symm '' (WithLp.toLp 2 '' ({0} ×ˢ Y)))
  let Iout := fun ε => Real.exp (geo.height / ε) *
    ∫ q in Sout, Real.exp (-U q / ε) ∂μ
  let fscale : Pos d → ℝ := fun q => Real.exp (-U q / geo.areaScale)
  have hUcont : Continuous U := hstand.lip.continuous
  have hfscaleCont : Continuous fscale := by
    dsimp [fscale]
    have := hUcont
    fun_prop
  have hfscaleMeas : Measurable fscale := hfscaleCont.measurable
  have hfscaleInt : IntegrableOn fscale (frontier geo.separatingDomain) μ := by
    have hfinite :
        (∫⁻ q, ENNReal.ofReal (fscale q) ∂μ.restrict
          (frontier geo.separatingDomain)) ≠ ∞ := by
      simpa [fscale, μ] using (ne_of_lt geo.separating_area)
    apply (lintegral_ofReal_ne_top_iff_integrable
      (hfscaleMeas.aestronglyMeasurable)
      (ae_of_all _ fun q => (Real.exp_pos _).le)).mp hfinite
  have hfscaleNonneg :
      0 ≤ᵐ[μ.restrict (frontier geo.separatingDomain)] fscale :=
    ae_of_all _ fun q => (Real.exp_pos _).le
  have hreferenceNonneg : 0 ≤ ∫ q in frontier geo.separatingDomain, fscale q ∂μ :=
    integral_nonneg_of_ae hfscaleNonneg
  let C : ℝ := Real.exp ((geo.height + geo.separationGap) / geo.areaScale) *
    (1 + ∫ q in frontier geo.separatingDomain, fscale q ∂μ)
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hSoutSub : Sout ⊆ frontier geo.separatingDomain := by
    exact Set.sdiff_subset
  have hfscaleSout : IntegrableOn fscale Sout μ := hfscaleInt.mono_set hSoutSub
  have hReferenceSout :
      (∫ q in Sout, fscale q ∂μ) ≤ ∫ q in frontier geo.separatingDomain, fscale q ∂μ :=
    setIntegral_mono_set hfscaleInt hfscaleNonneg
      (ae_of_all _ fun q hq => hSoutSub hq)
  have hIoutBound (ε : ℝ) (hε : ε ∈ Ioo 0 geo.areaScale) :
      (Real.exp (geo.height / ε) *
        ∫ q in Sout, Real.exp (-U q / ε) ∂μ) ≤ C * Real.exp (-geo.separationGap / ε) := by
    have hεpos : 0 < ε := hε.1
    have hεscale : ε < geo.areaScale := hε.2
    let Kε := Real.exp ((geo.height + geo.separationGap) / geo.areaScale) *
      Real.exp (-geo.separationGap / ε)
    have hKε : 0 ≤ Kε := by positivity
    have hmajorInt : IntegrableOn (fun q => Kε * fscale q) Sout μ :=
      hfscaleSout.const_mul Kε
    have hkernel (q : Pos d) (hq : q ∈ Sout) :
        Real.exp (geo.height / ε) * Real.exp (-U q / ε) ≤ Kε * fscale q := by
      have hU : geo.height + geo.separationGap ≤ U q := by
        dsimp [Sout] at hq
        exact geo.away_from_saddle q hq
      have hinv : 1 / geo.areaScale ≤ 1 / ε :=
        one_div_le_one_div_of_le hεpos hεscale.le
      have hprod :
          (U q - (geo.height + geo.separationGap)) *
            (1 / geo.areaScale - 1 / ε) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have hexp :
          geo.height / ε - U q / ε ≤
            (geo.height + geo.separationGap) / geo.areaScale -
              geo.separationGap / ε - U q / geo.areaScale := by
        have heq :
            (geo.height / ε - U q / ε) -
                ((geo.height + geo.separationGap) / geo.areaScale -
                  geo.separationGap / ε - U q / geo.areaScale) =
              (U q - (geo.height + geo.separationGap)) *
                (1 / geo.areaScale - 1 / ε) := by
          field_simp [ne_of_gt hεpos, ne_of_gt geo.areaScale_pos]
          ring
        linarith
      calc
        Real.exp (geo.height / ε) * Real.exp (-U q / ε) =
            Real.exp (geo.height / ε - U q / ε) := by
              rw [← Real.exp_add]
              congr 1
              ring
        _ ≤ Real.exp ((geo.height + geo.separationGap) / geo.areaScale -
              geo.separationGap / ε - U q / geo.areaScale) := Real.exp_le_exp.mpr hexp
        _ = Kε * fscale q := by
              dsimp [Kε, fscale]
              rw [← Real.exp_add, ← Real.exp_add]
              congr 1
              ring
    have hnonneg :
        ∀ q ∈ Sout, 0 ≤ Real.exp (geo.height / ε) * Real.exp (-U q / ε) := by
      intro q hq
      positivity
    have hintbound :
        (∫ q in Sout, Real.exp (geo.height / ε) * Real.exp (-U q / ε) ∂μ) ≤
          ∫ q in Sout, Kε * fscale q ∂μ :=
      setIntegral_mono_of_nonneg hnonneg hkernel hmajorInt
    have hIoutEq :
        Real.exp (geo.height / ε) * ∫ q in Sout, Real.exp (-U q / ε) ∂μ =
          ∫ q in Sout, Real.exp (geo.height / ε) * Real.exp (-U q / ε) ∂μ := by
      rw [integral_const_mul]
    calc
      Real.exp (geo.height / ε) * ∫ q in Sout, Real.exp (-U q / ε) ∂μ =
          ∫ q in Sout, Real.exp (geo.height / ε) * Real.exp (-U q / ε) ∂μ := hIoutEq
      _ ≤ ∫ q in Sout, Kε * fscale q ∂μ := hintbound
      _ = Kε * ∫ q in Sout, fscale q ∂μ := by rw [integral_const_mul]
      _ ≤ Kε * ∫ q in frontier geo.separatingDomain, fscale q ∂μ :=
        mul_le_mul_of_nonneg_left hReferenceSout hKε
      _ ≤ C * Real.exp (-geo.separationGap / ε) := by
        dsimp [Kε, C]
        have hIref : 0 ≤ ∫ q in frontier geo.separatingDomain, fscale q ∂μ :=
          hreferenceNonneg
        calc
          Real.exp ((geo.height + geo.separationGap) / geo.areaScale) *
              Real.exp (-geo.separationGap / ε) *
              ∫ q in frontier geo.separatingDomain, fscale q ∂μ
              ≤ Real.exp (-geo.separationGap / ε) *
                  (Real.exp ((geo.height + geo.separationGap) / geo.areaScale) *
                    (1 + ∫ q in frontier geo.separatingDomain, fscale q ∂μ)) := by
            have hexpnonneg : 0 ≤ Real.exp ((geo.height + geo.separationGap) / geo.areaScale) :=
              (Real.exp_pos _).le
            have hgapexpnonneg : 0 ≤ Real.exp (-geo.separationGap / ε) :=
              (Real.exp_pos _).le
            nlinarith [hIref, hexpnonneg, hgapexpnonneg]
          _ =
              (Real.exp ((geo.height + geo.separationGap) / geo.areaScale) *
                (1 + ∫ q in frontier geo.separatingDomain, fscale q ∂μ)) *
                Real.exp (-geo.separationGap / ε) := by ring
  have hIoutNonneg (ε : ℝ) :
      0 ≤ Real.exp (geo.height / ε) *
        ∫ q in Sout, Real.exp (-U q / ε) ∂μ := by
    exact mul_nonneg (Real.exp_pos _).le
      (integral_nonneg_of_ae (ae_of_all _ fun q => (Real.exp_pos _).le))
  have hdelta : 0 < min ε₀ geo.areaScale := lt_min hε₀ geo.areaScale_pos
  have hsmall : ∀ᶠ ε in nhdsWithin 0 (Ioi 0), ε ∈ Ioo 0 (min ε₀ geo.areaScale) := by
    have hup : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0), ε < min ε₀ geo.areaScale := by
      have hupper : ∀ᶠ ε : ℝ in nhds 0, ε < min ε₀ geo.areaScale :=
        Iio_mem_nhds hdelta
      exact hupper.filter_mono inf_le_left
    filter_upwards [self_mem_nhdsWithin, hup] with ε hεpos hεlt
    exact ⟨hεpos, hεlt⟩
  have hIWeqSet (ε : ℝ) :
      cuspGibbsIntegral S S.W ε = ∫ y in Y, Real.exp (-W y / ε) ∂volume := hIWeq ε
  have hDenominator (ε : ℝ) (hε : ε ∈ Ioo 0 (min ε₀ geo.areaScale)) :
      (c / 2) * ε ^ (d - 1) ≤ ∫ y in Y, Real.exp (-W y / ε) ∂volume ∧
      0 < ∫ y in Y, Real.exp (-W y / ε) ∂volume ∧
      Integrable (fun y => Real.exp (-W y / ε)) (volume.restrict Y) := by
    have hεpos : 0 < ε := hε.1
    have hεg : ε < εg := lt_of_lt_of_le hε.2
      (le_trans (min_le_left _ _) (min_le_left _ _))
    have hεr : ε < r := lt_of_lt_of_le hε.2
      (le_trans (min_le_left _ _) (min_le_right _ _))
    obtain ⟨hG, _hWupper⟩ := hbounds ε ⟨hεpos, hεg⟩
    have hGpos : 0 < cuspGibbsIntegral S S.G ε :=
      lt_of_lt_of_le (mul_pos hc (pow_pos hεpos _)) hG
    have hεV : ε ∈ V := hball (by
      rw [Metric.mem_ball, dist_eq_norm]
      simpa [Real.norm_eq_abs, abs_of_pos hεpos] using hεr)
    have hratioDist := hVsub ⟨hεV, hεpos⟩
    have hratioAbs :
        |cuspGibbsIntegral S S.W ε / cuspGibbsIntegral S S.G ε - 1| < 1 / 2 := by
      simpa [dist_eq_norm, Real.norm_eq_abs] using hratioDist
    have hratioLower :
        (1 / 2 : ℝ) < cuspGibbsIntegral S S.W ε / cuspGibbsIntegral S S.G ε := by
      have := abs_lt.mp hratioAbs
      linarith
    have hWlower : (c / 2) * ε ^ (d - 1) ≤ cuspGibbsIntegral S S.W ε := by
      have hratioMul := mul_lt_mul_of_pos_right hratioLower hGpos
      have hratioMulEq :
          (cuspGibbsIntegral S S.W ε / cuspGibbsIntegral S S.G ε) *
            cuspGibbsIntegral S S.G ε = cuspGibbsIntegral S S.W ε := by
        field_simp [ne_of_gt hGpos]
      have hhalf :
          (1 / 2 : ℝ) * cuspGibbsIntegral S S.G ε < cuspGibbsIntegral S S.W ε := by
        exact hratioMul.trans_eq hratioMulEq
      have hGhalf :
          (c * ε ^ (d - 1)) * (1 / 2 : ℝ) ≤
            cuspGibbsIntegral S S.G ε * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hG (by norm_num)
      calc
        (c / 2) * ε ^ (d - 1) = (c * ε ^ (d - 1)) * (1 / 2 : ℝ) := by ring
        _ ≤ cuspGibbsIntegral S S.G ε * (1 / 2 : ℝ) := hGhalf
        _ = (1 / 2 : ℝ) * cuspGibbsIntegral S S.G ε := by ring
        _ ≤ cuspGibbsIntegral S S.W ε := hhalf.le
    have hWpos : 0 < cuspGibbsIntegral S S.W ε := by
      have hratioPos : 0 < cuspGibbsIntegral S S.W ε / cuspGibbsIntegral S S.G ε :=
        lt_trans (by norm_num) hratioLower
      exact (div_pos_iff_of_pos_right hGpos).mp hratioPos
    have hIntW : Integrable (fun y => Real.exp (-W y / ε)) (volume.restrict Y) := by
      by_contra hnot
      have hzero : cuspGibbsIntegral S S.W ε = 0 := by
        rw [hIWeqSet]
        exact integral_undef hnot
      exact (ne_of_gt hWpos) hzero
    have hIntegralPositive : 0 < ∫ y in Y, Real.exp (-W y / ε) ∂volume := by
      rw [← hIWeqSet]
      exact hWpos
    exact ⟨by simpa [hIWeqSet] using hWlower, hIntegralPositive, hIntW⟩
  have hRatioDecay :
      Filter.Tendsto
        (fun ε => (C / ((c / 2) * geo.separationGap ^ (d - 1))) *
          ((geo.separationGap / ε) ^ (d - 1) * Real.exp (-geo.separationGap / ε)))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hscale :
        Filter.Tendsto (fun ε : ℝ => geo.separationGap / ε)
          (nhdsWithin 0 (Ioi 0)) atTop := by
      simpa [div_eq_mul_inv, mul_comm] using
        (tendsto_inv_nhdsGT_zero.const_mul_atTop geo.separationGap_pos)
    have hdecay := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (d - 1)).comp hscale
    simpa [neg_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => C / ((c / 2) * geo.separationGap ^ (d - 1)))
        (nhdsWithin 0 (Ioi 0))
        (nhds (C / ((c / 2) * geo.separationGap ^ (d - 1))))).mul hdecay
  have hratioBoundEventually : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      (Real.exp (geo.height / ε) *
        ∫ q in Sout, Real.exp (-U q / ε) ∂μ) /
          (∫ y in Y, Real.exp (-W y / ε) ∂volume) ≤
        (C / ((c / 2) * geo.separationGap ^ (d - 1))) *
          ((geo.separationGap / ε) ^ (d - 1) * Real.exp (-geo.separationGap / ε)) := by
    filter_upwards [hsmall] with ε hε
    have hεg : ε < εg := lt_of_lt_of_le hε.2
      (le_trans (min_le_left _ _) (min_le_left _ _))
    obtain ⟨hG, _hWupper⟩ := hbounds ε ⟨hε.1, hεg⟩
    obtain ⟨hDenLower, hDenPos, _hDenInt⟩ := hDenominator ε hε
    have hArea := hIoutBound ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩
    have hratioCmp := div_le_div₀
      (by positivity : 0 ≤ C * Real.exp (-geo.separationGap / ε))
      hArea
      (by
        have hc2 : 0 < c / 2 := by positivity
        exact mul_pos hc2 (pow_pos hε.1 _))
      hDenLower
    have hrewrite :
        (C * Real.exp (-geo.separationGap / ε)) / ((c / 2) * ε ^ (d - 1)) =
          (C / ((c / 2) * geo.separationGap ^ (d - 1))) *
            ((geo.separationGap / ε) ^ (d - 1) *
              Real.exp (-geo.separationGap / ε)) := by
      rw [div_pow]
      field_simp [ne_of_gt hε.1, ne_of_gt geo.separationGap_pos]
    exact hrewrite ▸ hratioCmp
  have hratioNonnegEventually : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      0 ≤ (Real.exp (geo.height / ε) *
        ∫ q in Sout, Real.exp (-U q / ε) ∂μ) /
          (∫ y in Y, Real.exp (-W y / ε) ∂volume) := by
    filter_upwards [hsmall] with ε hε
    exact div_nonneg (hIoutNonneg ε) (le_of_lt (hDenominator ε hε).2.1)
  have hratioTendsto :
      Filter.Tendsto
        (fun ε => (Real.exp (geo.height / ε) *
          ∫ q in Sout, Real.exp (-U q / ε) ∂μ) /
            (∫ y in Y, Real.exp (-W y / ε) ∂volume))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRatioDecay
      hratioNonnegEventually hratioBoundEventually
  refine ⟨C, ε₀, hC, hε₀, ?_, ?_, ?_⟩
  · intro ε hε
    have hεscale : ε ∈ Ioo 0 geo.areaScale :=
      ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩
    simpa [Iout, Sout, μ, Y] using hIoutBound ε hεscale
  · intro ε hε
    have hε' : ε ∈ Ioo 0 (min ε₀ geo.areaScale) := hε
    have hden := hDenominator ε hε'
    simpa [W, Y] using ⟨hden.2.1, hden.2.2⟩
  · simpa [Iout, Sout, μ, W, Y] using hratioTendsto

end GKEK.Internal.Cusp

end
