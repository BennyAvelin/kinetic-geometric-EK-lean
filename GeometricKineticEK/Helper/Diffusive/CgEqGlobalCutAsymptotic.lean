/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CgEqNeckShrinkIntegrals
public import GeometricKineticEK.Helper.Diffusive.CgPropGlobalGeometryAreaFormulaLower
public import GeometricKineticEK.Helper.Diffusive.CgPropGlobalGeometryHalfLevelUpper
public import GeometricKineticEK.Helper.Diffusive.CgRemNeckReduction

/-! # The global weighted cut asymptotic -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open MeasureTheory Filter Set Topology
open scoped Topology ENNReal

private theorem globalCut_profileMass_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (G : E → ℝ) (r ε : ℝ) (hr : 0 < r) (hε : 0 < ε)
    (hconv : ConvexOn ℝ Set.univ G) (hnonneg : ∀ y, 0 ≤ G y) (hzero : G 0 = 0)
    (hbounded : Bornology.IsBounded {y | G y < r}) :
    0 < ∫ y in {y | G y < r}, Real.exp (-G y / ε) := by
  let Y : Set E := {y | G y < r}
  let f : E → ℝ := fun y => Real.exp (-G y / ε)
  have hGcont : Continuous G := continuousOn_univ.mp (hconv.continuousOn isOpen_univ)
  have hYopen : IsOpen Y := by
    dsimp [Y]
    exact hGcont.isOpen_preimage _ isOpen_Iio
  have hYzero : (0 : E) ∈ Y := by
    dsimp [Y]
    rw [hzero]
    exact hr
  have hYpos : 0 < volume Y := hYopen.measure_pos volume ⟨0, hYzero⟩
  have hmeas : AEStronglyMeasurable f (volume.restrict Y) := by
    exact (by fun_prop : Continuous f).aestronglyMeasurable
  have hbound : ∀ᵐ y ∂(volume.restrict Y), ‖f y‖ ≤ 1 := by
    filter_upwards with y
    have harg : -G y / ε ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hnonneg y)) hε.le
    simpa [f, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using
      (Real.exp_le_one_iff.mpr harg)
  have hint : IntegrableOn f Y volume :=
    IntegrableOn.of_bound hbounded.measure_lt_top hmeas 1 hbound
  have hfnn : 0 ≤ᵐ[volume.restrict Y] f := by
    filter_upwards with y
    exact Real.exp_nonneg _
  have hfsupport : Function.support f = Set.univ := by
    ext y
    simp [f, Function.mem_support]
  apply (setIntegral_pos_iff_support_of_nonneg_ae hfnn hint).2
  simpa [hfsupport] using hYpos

/-- Equation (cg:eq:global-cut-asymptotic): the minimal weighted cut has the selected transverse
profile as its full small-temperature asymptotic. -/
theorem globalCutAsymptotic {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hStanding : GKEK.Standing U qa qb)
    (lamA lamB : ℝ) (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lamA qa A)
    (hB : GKEK.IsTerminal U lamB qb B)
    (hTerminalPlacement : Disjoint (A ∪ B)
      (closure ((fun c : GKEK.Chart (2 * d - 1) => z + P c) ''
        ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2)))) ∧
      ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hstar - rstar)
    (r₀ : ℝ) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (omegaMod : ℝ → ℝ)
    (hγ : 0 < γ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource
      hd U γ qa qb z n E P Hstar a rstar r₀ IY g G omegaMod) :
    (∃ ε₀, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ →
      0 < GKEK.cutP hd U P A B ε ∧ GKEK.cutP hd U P A B ε < ⊤ ∧
      0 < GKEK.Internal.Diffusive.transverseProfileIntegral G IY.2 ε) ∧
    Tendsto
      (fun ε : ℝ => ENNReal.toReal (GKEK.cutP hd U P A B ε) /
        (Real.exp (-Hstar / ε) *
          GKEK.Internal.Diffusive.transverseProfileIntegral G IY.2 ε))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  classical
  rcases hGeometry.profiles1 with ⟨hr₀, hgconv, hGconv, hgNonneg⟩
  rcases hGeometry.profiles2 with ⟨hGNonneg, hgzero, hGzero, hgbounded⟩
  rcases hGeometry.profiles3 with ⟨hGBounded, _, hωmono, hωnonneg⟩
  rcases hGeometry.profiles4 with ⟨_, hωlimit, hsplitAbs, hrstar⟩
  rcases hGeometry.profiles5 with ⟨h4r, hωsmall, hIY, _⟩
  have hYfull : IY.2 = {y | G y < rstar} := congrArg Prod.snd hIY
  have hrstarR₀ : rstar < r₀ := by nlinarith [h4r]
  have hProfilesArea : ∃ R, 0 < R ∧ ConvexOn ℝ Set.univ g ∧
      ConvexOn ℝ Set.univ G ∧ (∀ s, 0 ≤ g s) ∧ (∀ y, 0 ≤ G y) ∧
      g 0 = 0 ∧ G 0 = 0 ∧ Bornology.IsBounded {s | g s < R} ∧
      Bornology.IsBounded {y | G y < R} ∧ 4 * rstar < R ∧
      MonotoneOn omegaMod (Set.Icc (0 : ℝ) R) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (4 * rstar),
        0 ≤ omegaMod t ∧ omegaMod t ≤ t / 8) ∧
      Tendsto (fun t => omegaMod t / t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine ⟨r₀, hr₀, hgconv, hGconv, hgNonneg, hGNonneg, hgzero, hGzero,
      hgbounded, hGBounded, h4r, hωmono, ?_, hωlimit⟩
    intro t ht
    exact ⟨hωnonneg t ⟨ht.1, ht.2.trans h4r.le⟩, hωsmall t ht⟩
  obtain ⟨rtilde, hrtilde, hScale, phi₀, scMinus, scPlus, N,
      hAccess, hNeckLong, hNeckTrans, _hNeckCapacity⟩ :=
    GKEK.Internal.Diffusive.neckReduction hd U γ qa qb z n E P Hstar a rstar IY
      hStanding lamA lamB A B hA hB hTerminalPlacement r₀ g G omegaMod hγ hGeometry
  let Ired : Set ℝ := {s | g s < 4 * rtilde}
  let Yred : Set (EuclideanSpace ℝ (Fin (2 * d - 1))) := {y | G y < rtilde}
  have h4redR₀ : 4 * rtilde < r₀ := by nlinarith [hScale, h4r]
  have hredR₀ : rtilde < r₀ := by nlinarith [hScale, h4r]
  have hSplitRed : ∀ s y, s ∈ Ired → y ∈ Yred →
      |GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) -
        (Hstar - g s + G y)| ≤ omegaMod (g s) + omegaMod (G y) := by
    intro s y hs hy
    change g s < 4 * rtilde at hs
    change G y < rtilde at hy
    exact hsplitAbs s y (lt_trans hs h4redR₀) (lt_trans hy hredR₀)
  have hHalfProfiles : ∃ R, 0 < R ∧ ConvexOn ℝ Set.univ g ∧
      ConvexOn ℝ Set.univ G ∧ (∀ s, 0 ≤ g s) ∧ (∀ y, 0 ≤ G y) ∧
      g 0 = 0 ∧ G 0 = 0 ∧ Bornology.IsBounded {s | g s < R} ∧
      Bornology.IsBounded {y | G y < R} ∧ 4 * rtilde < R ∧
      MonotoneOn omegaMod (Set.Icc (0 : ℝ) R) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) R,
        0 ≤ omegaMod t ∧ omegaMod t ≤ t / 8) ∧
      Tendsto (fun t => omegaMod t / t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine ⟨4 * rstar, by positivity, hgconv, hGconv, hgNonneg, hGNonneg,
      hgzero, hGzero, ?_, ?_, ?_, ?_, ?_, hωlimit⟩
    · apply hgbounded.subset
      intro s hs
      exact lt_trans hs h4r
    · apply hGBounded.subset
      intro y hy
      exact lt_trans hy h4r
    · nlinarith [hScale]
    · intro s hs t ht hst
      exact hωmono ⟨hs.1, hs.2.trans h4r.le⟩ ⟨ht.1, ht.2.trans h4r.le⟩ hst
    · intro t ht
      exact ⟨hωnonneg t ⟨ht.1, ht.2.trans h4r.le⟩, hωsmall t ht⟩
  have hHalf := GKEK.Internal.Diffusive.globalHalfLevelUpper hd U z P g G omegaMod
    Ired Yred N A B phi₀ scMinus scPlus rtilde Hstar hAccess hHalfProfiles hSplitRed
  rcases hHalf with ⟨ζ, hζcompact, hζC2, hζrange, hζA, hζB, hζbridge,
    hζsupport, hζregular, rho, hRho, S, hSdef, hScut, hSurfaceUpper⟩
  have hArea := GKEK.Internal.Diffusive.globalAreaFormulaLower hd U hStanding.lip z P
    g G omegaMod Ired Yred N A B phi₀ scMinus scPlus rstar Hstar rtilde
    ⟨hrtilde, hScale⟩
    hAccess hProfilesArea hSplitRed
  obtain ⟨epsLower, hepsLower, hAreaLower, hAreaLimit⟩ := hArea
  let Zred : ℝ → ℝ := fun ε =>
    GKEK.Internal.Diffusive.transverseProfileIntegral G Yred ε
  let Zfull : ℝ → ℝ := fun ε =>
    GKEK.Internal.Diffusive.transverseProfileIntegral G IY.2 ε
  let Qred : ℝ → ℝ := fun ε =>
    ∫ y in Yred, Real.exp (-(G y + omegaMod (G y)) / ε)
  have hZredPos : ∀ ε, 0 < ε → 0 < Zred ε := by
    intro ε hε
    have hmass := globalCut_profileMass_pos G rtilde ε hrtilde hε hGconv
      hGNonneg hGzero (hGBounded.subset (by
        intro y hy
        change G y < rtilde at hy
        change G y < r₀
        exact lt_trans hy hredR₀))
    simpa [Zred, Yred, GKEK.Internal.Diffusive.transverseProfileIntegral] using hmass
  have hZfullPos : ∀ ε, 0 < ε → 0 < Zfull ε := by
    intro ε hε
    have hmass := globalCut_profileMass_pos G rstar ε hrstar hε hGconv
      hGNonneg hGzero (hGBounded.subset (by
        intro y hy
        change G y < rstar at hy
        change G y < r₀
        exact lt_trans hy hrstarR₀))
    simpa [Zfull, GKEK.Internal.Diffusive.transverseProfileIntegral, hYfull] using hmass
  have hNeckTrans : Tendsto (fun ε => Zred ε / Zfull ε)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa [Zred, Zfull, Yred, GKEK.Internal.Diffusive.transverseProfileIntegral] using
      hNeckTrans
  have hAreaRatio : Tendsto (fun ε => Qred ε / Zred ε)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa [Qred, Zred, Yred, GKEK.Internal.Diffusive.transverseProfileIntegral] using
      hAreaLimit
  have hQZProduct : (fun ε => Qred ε / Zfull ε) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε => (Qred ε / Zred ε) * (Zred ε / Zfull ε)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    field_simp [ne_of_gt (hZredPos ε hε), ne_of_gt (hZfullPos ε hε)]
  have hLowerLimit : Tendsto (fun ε => Qred ε / Zfull ε)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using (hAreaRatio.mul hNeckTrans).congr' hQZProduct.symm
  have hepsLowerEvent : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < epsLower :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hepsLower)
  have hCutLower : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (Real.exp (-Hstar / ε) * Qred ε) ≤ GKEK.cutP hd U P A B ε := by
    filter_upwards [hepsLowerEvent, self_mem_nhdsWithin] with ε heps hε
    have hpoint : ∀ S : Set (GKEK.Phase d), S ∈ GKEK.phaseCuts hd A B →
        ENNReal.ofReal (Real.exp (-Hstar / ε) * Qred ε) ≤
          ∫⁻ y in P.symm '' S,
            ENNReal.ofReal (Real.exp (-GKEK.ham U (P y) / ε)) ∂μHE[2 * d - 1] := by
      intro S hS
      simpa [Qred, Yred, GKEK.Internal.Diffusive.transverseProfileIntegral] using
        hAreaLower ε hε heps S hS
    change ENNReal.ofReal (Real.exp (-Hstar / ε) * Qred ε) ≤
      (⨅ S : Set (GKEK.Phase d), ⨅ hS : S ∈ GKEK.phaseCuts hd A B,
        ∫⁻ y in P.symm '' S,
          ENNReal.ofReal (Real.exp (-GKEK.ham U (P y) / ε)) ∂μHE[2 * d - 1])
    apply le_iInf
    intro S
    apply le_iInf
    intro hS
    exact hpoint S hS
  have hCutUpper : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      GKEK.cutP hd U P A B ε ≤
        ENNReal.ofReal (Zred ε * Real.exp (-Hstar / ε) * (1 + rho ε)) := by
    filter_upwards [hSurfaceUpper] with ε hsurface
    change (⨅ Sg : Set (GKEK.Phase d), ⨅ hS : Sg ∈ GKEK.phaseCuts hd A B,
        ∫⁻ y in P.symm '' Sg,
          ENNReal.ofReal (Real.exp (-GKEK.ham U (P y) / ε)) ∂μHE[2 * d - 1]) ≤ _
    calc
      (⨅ Sg : Set (GKEK.Phase d), ⨅ hS : Sg ∈ GKEK.phaseCuts hd A B,
          ∫⁻ y in P.symm '' Sg,
            ENNReal.ofReal (Real.exp (-GKEK.ham U (P y) / ε)) ∂μHE[2 * d - 1]) ≤
          ∫⁻ y in P.symm '' S,
            ENNReal.ofReal (Real.exp (-GKEK.ham U (P y) / ε)) ∂μHE[2 * d - 1] :=
        (iInf_le _ S).trans (iInf_le _ hScut)
      _ ≤ ENNReal.ofReal (Zred ε * Real.exp (-Hstar / ε) * (1 + rho ε)) := by
        simpa [Zred, Yred, GKEK.Internal.Diffusive.transverseProfileIntegral] using hsurface
  have hQratioPos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Qred ε / Zred ε := by
    filter_upwards [hAreaRatio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with ε hevent
    linarith
  have hQredPos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Qred ε := by
    filter_upwards [hQratioPos, self_mem_nhdsWithin] with ε hratio hε
    exact (div_pos_iff_of_pos_right (hZredPos ε hε)).mp hratio
  have hCutPositive : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < GKEK.cutP hd U P A B ε := by
    filter_upwards [hQredPos, hCutLower] with ε hQ hcut
    exact lt_of_lt_of_le
      (ENNReal.ofReal_pos.mpr (mul_pos (Real.exp_pos _) hQ)) hcut
  have hCutFinite : ∀ᶠ ε in 𝓝[>] (0 : ℝ), GKEK.cutP hd U P A B ε < ⊤ := by
    filter_upwards [hCutUpper] with ε hcut
    exact lt_of_le_of_lt hcut ENNReal.ofReal_lt_top
  let ratio : ℝ → ℝ := fun ε =>
    ENNReal.toReal (GKEK.cutP hd U P A B ε) /
      (Real.exp (-Hstar / ε) * Zfull ε)
  have hLowerRatio : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Qred ε / Zfull ε ≤ ratio ε := by
    filter_upwards [hCutLower, hCutFinite, hQredPos, self_mem_nhdsWithin]
      with ε hlower hfinite hQ hε
    have hden : 0 < Real.exp (-Hstar / ε) * Zfull ε :=
      mul_pos (Real.exp_pos _) (hZfullPos ε hε)
    have hreal := ENNReal.toReal_mono (ne_of_lt hfinite) hlower
    rw [ENNReal.toReal_ofReal (le_of_lt (mul_pos (Real.exp_pos _) hQ))] at hreal
    calc
      Qred ε / Zfull ε =
          (Real.exp (-Hstar / ε) * Qred ε) /
            (Real.exp (-Hstar / ε) * Zfull ε) := by
        field_simp [ne_of_gt (Real.exp_pos (-Hstar / ε)),
          ne_of_gt (hZfullPos ε hε)]
      _ ≤ ENNReal.toReal (GKEK.cutP hd U P A B ε) /
          (Real.exp (-Hstar / ε) * Zfull ε) :=
        (div_le_div_iff_of_pos_right hden).2 hreal
  have hUpperRatio : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ratio ε ≤ (1 + rho ε) * (Zred ε / Zfull ε) := by
    filter_upwards [hCutUpper,
      hRho.eventually (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)),
      self_mem_nhdsWithin] with ε hupper hrho hε
    have hfactor : 0 < 1 + rho ε := by linarith
    have hbound : 0 ≤ Zred ε * Real.exp (-Hstar / ε) * (1 + rho ε) :=
      mul_nonneg (mul_nonneg (le_of_lt (hZredPos ε hε)) (Real.exp_nonneg _))
        (le_of_lt hfactor)
    have hden : 0 < Real.exp (-Hstar / ε) * Zfull ε :=
      mul_pos (Real.exp_pos _) (hZfullPos ε hε)
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hupper
    rw [ENNReal.toReal_ofReal hbound] at hreal
    calc
      ratio ε ≤ (Zred ε * Real.exp (-Hstar / ε) * (1 + rho ε)) /
          (Real.exp (-Hstar / ε) * Zfull ε) :=
        (div_le_div_iff_of_pos_right hden).2 hreal
      _ = (1 + rho ε) * (Zred ε / Zfull ε) := by
        field_simp [ne_of_gt (Real.exp_pos (-Hstar / ε)),
          ne_of_gt (hZfullPos ε hε)]
  have hUpperLimit : Tendsto (fun ε : ℝ => (1 + rho ε) * (Zred ε / Zfull ε))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hOnePlus : Tendsto (fun ε : ℝ => 1 + rho ε)
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using tendsto_const_nhds.add hRho
    simpa using hOnePlus.mul hNeckTrans
  have hRatioLimit : Tendsto ratio (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hLowerLimit hUpperLimit
      hLowerRatio hUpperRatio
  have hGood : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < GKEK.cutP hd U P A B ε ∧
        GKEK.cutP hd U P A B ε < ⊤ ∧ 0 < Zfull ε := by
    filter_upwards [hCutPositive, hCutFinite, self_mem_nhdsWithin] with ε hpos hfinite hε
    exact ⟨hpos, hfinite, hZfullPos ε hε⟩
  obtain ⟨ε₀, hε₀, hSmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hGood
  refine ⟨⟨ε₀, hε₀, ?_⟩, ?_⟩
  · intro ε hε hεlt
    exact hSmall ⟨hε, hεlt⟩
  · simpa [ratio, Zfull] using hRatioLimit

end GKEK.Internal.Diffusive

end
