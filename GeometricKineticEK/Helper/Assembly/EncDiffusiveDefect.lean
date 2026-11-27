/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.EncDiffusiveDefectIntegrability
public import GeometricKineticEK.Helper.Diffusive.Defs

/-!
# Encoding the diffusive defect scale
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open Asymptotics
open scoped ENNReal NNReal Asymptotics

namespace GKEK.Internal.Assembly

private theorem diffusiveDefectLittleO_iff_sourceBound
    (εstar : ℝ) (hεstar : 0 < εstar) (F Fsrc Z Zsrc : ℝ → ℝ)
    (hFnonneg : ∀ ε, 0 ≤ F ε) (hFsrcNonneg : ∀ ε, 0 ≤ Fsrc ε)
    (hZnonneg : ∀ ε, 0 ≤ Z ε) (hZsrcNonneg : ∀ ε, 0 ≤ Zsrc ε)
    (hmatch : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
      F ε = Fsrc ε ∧ Z ε = Zsrc ε) :
    (F =o[nhdsWithin (0 : ℝ) (Ioi 0)] fun ε => ε * Z ε) ↔
      ∀ η : ℝ, 0 < η → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ εstar ∧
        ∀ ε : ℝ, 0 < ε → ε < ε₀ → Fsrc ε ≤ η * ε * Zsrc ε := by
  constructor
  · intro h η hη
    have hsmall : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
        ‖F ε‖ ≤ η * ‖ε * Z ε‖ := (isLittleO_iff.mp h) hη
    have hsource : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
        Fsrc ε ≤ η * ε * Zsrc ε := by
      filter_upwards [hsmall, hmatch, self_mem_nhdsWithin] with ε hbound hEq hε
      have hbound' := hbound
      rw [hEq.1, hEq.2] at hbound'
      have hFnorm : ‖Fsrc ε‖ = Fsrc ε := by
        rw [Real.norm_eq_abs, abs_of_nonneg (hFsrcNonneg ε)]
      have hZnorm : ‖ε * Zsrc ε‖ = ε * Zsrc ε := by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hε.le (hZsrcNonneg ε))]
      rw [hFnorm, hZnorm] at hbound'
      calc
        Fsrc ε ≤ η * (ε * Zsrc ε) := hbound'
        _ = η * ε * Zsrc ε := by ring
    obtain ⟨r, hr, hnear⟩ :=
      Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hsource)
    refine ⟨min r εstar, lt_min hr hεstar, min_le_right _ _, ?_⟩
    intro ε hε hεlt
    have hdist : dist ε 0 < r := by
      have habs : |ε| < r := by
        calc
          |ε| = ε := abs_of_pos hε
          _ < min r εstar := hεlt
          _ ≤ r := min_le_left _ _
      simpa [Real.dist_eq] using habs
    exact hnear hdist hε
  · intro h
    apply Asymptotics.isLittleO_iff.mpr
    intro η hη
    obtain ⟨ε₀, hε₀, hε₀star, hbound⟩ := h η hη
    have hsmall : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ε < ε₀ :=
      Filter.Eventually.filter_mono inf_le_left (Iio_mem_nhds hε₀)
    filter_upwards [hsmall, hmatch, self_mem_nhdsWithin] with ε hεlt hEq hε
    have hbound' := hbound ε hε hεlt
    have hsource : F ε ≤ η * (ε * Z ε) := by
      calc
        F ε = Fsrc ε := hEq.1
        _ ≤ η * ε * Zsrc ε := hbound'
        _ = η * (ε * Z ε) := by rw [hEq.2]; ring
    have hZnorm : ‖ε * Z ε‖ = ε * Z ε := by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hε.le (hZnonneg ε))]
    calc
      ‖F ε‖ = F ε := by rw [Real.norm_eq_abs, abs_of_nonneg (hFnonneg ε)]
      _ ≤ η * (ε * Z ε) := hsource
      _ = η * ‖ε * Z ε‖ := by rw [hZnorm]

/-- The diffusive defect on the source integration window: extend a positive monotone source scale
germ and identify the encoded saddle defect with its source-window formulation. -/
theorem diffusiveDefect
    {d : ℕ}
    (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U)
    (γ : ℝ)
    (hγ : 0 < γ)
    (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hs r₀ rs : ℝ)
    (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (εstar : ℝ)
    (hεstar : 0 < εstar)
    (δsrc : ℝ → ℝ)
    (hδpos : ∀ ε, 0 < ε → ε ≤ εstar → 0 < δsrc ε)
    (hδmono : ∀ ε₁ ε₂, 0 < ε₁ → ε₁ ≤ ε₂ → ε₂ ≤ εstar →
      δsrc ε₁ ≤ δsrc ε₂)
    (hδzero : Filter.Tendsto δsrc (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hprofiles :
      ConvexOn ℝ Set.univ g ∧
      ConvexOn ℝ Set.univ G ∧
      (∀ s, 0 ≤ g s) ∧
      (∀ y, 0 ≤ G y) ∧
      g 0 = 0 ∧
      G 0 = 0 ∧
      Bornology.IsBounded {s | g s < r₀} ∧
      Bornology.IsBounded {y | G y < r₀})
    (hr₀ : 0 < r₀)
    (hrs : 0 < rs ∧ 4 * rs < r₀) :
    let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
      fun s y => GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
    let Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))) := {y | G y < rs}
    let Zsrc : ℝ → ℝ := fun ε => ∫ y in Y, Real.exp (-G y / ε) ∂volume
    let Dsrc : ℝ → ℝ := fun ε =>
      ∫ c in ({s | g s < 2 * δsrc ε} ×ˢ Y),
        Real.exp (-(G c.2 + R c.1 c.2) / ε) * |deriv (fun s => R s c.2) c.1| ∂volume
    ∃ δextended : ℝ → ℝ,
      (∀ ε > 0, 0 < δextended ε) ∧
      MonotoneOn δextended (Set.Ioi 0) ∧
      (∀ ε, 0 < ε → ε ≤ εstar → δextended ε = δsrc ε) ∧
      (∀ ε, εstar < ε → δextended ε = δsrc εstar) ∧
      Filter.Tendsto δextended (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      (∀ ε, 0 < ε → ε ≤ εstar →
        (∫ c in ({s | g s < 2 * δextended ε} ×ˢ Y),
          Real.exp (-(G c.2 + R c.1 c.2) / ε) *
            |deriv (fun s => R s c.2) c.1| ∂volume) = Dsrc ε ∧
        (∫ y in Y, Real.exp (-G y / ε) ∂volume) = Zsrc ε) ∧
      ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
        0 < ε ∧
        2 * δextended ε < r₀ ∧
        IsCompact (closure ({s | g s < 2 * δextended ε} ×ˢ Y)) ∧
        closure ({s | g s < 2 * δextended ε} ×ˢ Y) ⊆
          {s | g s < r₀} ×ˢ {y | G y < r₀} ∧
        ∃ D : (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) →
            (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) →L[ℝ] ℝ,
          TauCeti.HasWeakFDerivOn volume
            (⊤ : TopologicalSpace.Opens (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))))
            (fun c => R c.1 c.2) D ∧
          ∃ C : ℝ≥0,
            (∀ᵐ c ∂(volume.restrict ({s | g s < 2 * δextended ε} ×ˢ Y)),
              ‖D (c.1, c.2)‖ ≤ C) ∧
            (∀ᵐ c ∂(volume.restrict ({s | g s < 2 * δextended ε} ×ˢ Y)),
              deriv (fun t : ℝ => R t c.2) c.1 = D (c.1, c.2) (1, 0)) ∧
            (∃ Cexp : ℝ, ∀ c ∈ ({s | g s < 2 * δextended ε} ×ˢ Y),
              Real.exp (-(G c.2 + R c.1 c.2) / ε) ≤ Cexp) ∧
            Integrable (fun y => Real.exp (-G y / ε)) (volume.restrict Y) ∧
            (∫⁻ y in Y, ENNReal.ofReal (Real.exp (-G y / ε)) ∂volume) < ⊤ ∧
            0 < Zsrc ε ∧
            (GKEK.Internal.Diffusive.saddleDefectSpec (U := U) (z := z) (P := P)
              (Hs := Hs) (I := ({s | g s < 4 * rs}, Y)) δextended g G ↔
              (Filter.Tendsto (fun ε => δsrc ε / (ε * Real.log (1 / ε)))
                (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
                ∀ η > 0, ∃ ε₀, 0 < ε₀ ∧ ε₀ ≤ εstar ∧
                  ∀ ε, 0 < ε → ε < ε₀ → Dsrc ε ≤ η * ε * Zsrc ε)) := by
  classical
  let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
    fun s y => GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
  let Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))) := {y | G y < rs}
  let Zsrc : ℝ → ℝ := fun ε => ∫ y in Y, Real.exp (-G y / ε)
  let Dsrc : ℝ → ℝ := fun ε =>
    ∫ c in ({s | g s < 2 * δsrc ε} ×ˢ Y),
      Real.exp (-(G c.2 + R c.1 c.2) / ε) * |deriv (fun s => R s c.2) c.1|
  let δextended : ℝ → ℝ := fun ε =>
    if ε ≤ εstar then δsrc ε else δsrc εstar
  let Dextended : ℝ → ℝ := fun ε =>
    ∫ c in ({s | g s < 2 * δextended ε} ×ˢ Y),
      Real.exp (-(G c.2 + R c.1 c.2) / ε) * |deriv (fun s => R s c.2) c.1|
  let Zextended : ℝ → ℝ := fun ε => ∫ y in Y, Real.exp (-G y / ε)
  have hδpos : ∀ ε, 0 < ε → 0 < δextended ε := by
    intro ε hε
    by_cases hεle : ε ≤ εstar
    · simpa only [δextended, ite_eq_left hεle] using hδpos ε hε hεle
    · simpa only [δextended, ite_eq_right hεle] using hδpos εstar hεstar le_rfl
  have hδmono : MonotoneOn δextended (Ioi 0) := by
    intro ε₁ hε₁ ε₂ hε₂ hle
    by_cases h₁ : ε₁ ≤ εstar
    · by_cases h₂ : ε₂ ≤ εstar
      · simpa only [δextended, ite_eq_left h₁, ite_eq_left h₂] using
          hδmono ε₁ ε₂ hε₁ hle h₂
      · simpa only [δextended, ite_eq_left h₁, ite_eq_right h₂] using
          hδmono ε₁ εstar hε₁ h₁ le_rfl
    · have h₂ : ¬ ε₂ ≤ εstar := by
        intro h₂
        exact h₁ (le_trans hle h₂)
      simp only [δextended, ite_eq_right h₁, ite_eq_right h₂]
      exact le_rfl
  have hbelowStar : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ε < εstar :=
    Filter.Eventually.filter_mono inf_le_left (Iio_mem_nhds hεstar)
  have hδeq : δextended =ᶠ[nhdsWithin (0 : ℝ) (Ioi 0)] δsrc := by
    filter_upwards [hbelowStar] with ε hε
    simp [δextended, le_of_lt hε]
  have hδzero : Filter.Tendsto δextended
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 0) :=
    (tendsto_congr' hδeq).2 hδzero
  have hmatchPoint : ∀ ε, 0 < ε → ε ≤ εstar →
      Dextended ε = Dsrc ε ∧ Zextended ε = Zsrc ε := by
    intro ε hε hεle
    constructor
    · simp [Dextended, Dsrc, δextended, hεle]
    · rfl
  have hmatch : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
      Dextended ε = Dsrc ε ∧ Zextended ε = Zsrc ε := by
    filter_upwards [self_mem_nhdsWithin, hbelowStar] with ε hε hεlt
    exact hmatchPoint ε hε (le_of_lt hεlt)
  have hDextendedNonneg : ∀ ε, 0 ≤ Dextended ε := by
    intro ε
    apply integral_nonneg
    intro c
    exact mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hDsrcNonneg : ∀ ε, 0 ≤ Dsrc ε := by
    intro ε
    apply integral_nonneg
    intro c
    exact mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hZextendedNonneg : ∀ ε, 0 ≤ Zextended ε := by
    intro ε
    apply integral_nonneg
    intro y
    exact (Real.exp_pos _).le
  have hZsrcNonneg : ∀ ε, 0 ≤ Zsrc ε := by
    intro ε
    apply integral_nonneg
    intro y
    exact (Real.exp_pos _).le
  have hlittleO := diffusiveDefectLittleO_iff_sourceBound εstar hεstar
    Dextended Dsrc Zextended Zsrc hDextendedNonneg hDsrcNonneg
    hZextendedNonneg hZsrcNonneg hmatch
  have hwindow := diffusiveDefectIntegrability U hUlip γ hγ z P Hs r₀ rs g G
    δextended hprofiles hr₀ hrs hδpos hδzero
  have hquot :
      (fun ε => δextended ε / (ε * Real.log (1 / ε))) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun ε => δsrc ε / (ε * Real.log (1 / ε))) := by
    filter_upwards [hδeq] with ε hε
    rw [hε]
  refine ⟨δextended, ?_⟩
  constructor
  · exact hδpos
  constructor
  · exact hδmono
  constructor
  · intro ε hε hεle
    simp [δextended, hεle]
  constructor
  · intro ε hεstar'
    simp [δextended, not_le_of_gt hεstar']
  constructor
  · exact hδzero
  constructor
  · intro ε hε hεle
    exact hmatchPoint ε hε hεle
  · have hspecIff :
        GKEK.Internal.Diffusive.saddleDefectSpec (U := U) (z := z) (P := P)
          (Hs := Hs) (I := ({s | g s < 4 * rs}, Y)) δextended g G ↔
        (Filter.Tendsto (fun ε => δsrc ε / (ε * Real.log (1 / ε)))
            (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
          ∀ η > 0, ∃ ε₀, 0 < ε₀ ∧ ε₀ ≤ εstar ∧
            ∀ ε, 0 < ε → ε < ε₀ → Dsrc ε ≤ η * ε * Zsrc ε) := by
      unfold GKEK.Internal.Diffusive.saddleDefectSpec
      constructor
      · rintro ⟨_, _, _, hgrowth, hlittle⟩
        change Dextended =o[nhdsWithin (0 : ℝ) (Ioi 0)]
          (fun ε => ε * Zextended ε) at hlittle
        have hgrowthSrc := (tendsto_congr' hquot).1 hgrowth
        exact ⟨hgrowthSrc, hlittleO.mp hlittle⟩
      · rintro ⟨hgrowth, hbound⟩
        have hgrowthExtended := (tendsto_congr' hquot).2 hgrowth
        refine ⟨hδpos, hδmono, hδzero, hgrowthExtended, ?_⟩
        change Dextended =o[nhdsWithin (0 : ℝ) (Ioi 0)]
          (fun ε => ε * Zextended ε)
        exact hlittleO.mpr hbound
    dsimp only at hwindow
    filter_upwards [hwindow] with ε hε
    rcases hε with ⟨hεpos, hsmall, hcompact, hclosure, hLip, D, hweak, C,
      hDbound, hDdir, ⟨Cexp, hCexp⟩, hYintegrable, hYlintegral, hYpositive,
      hclassIntegrable, hweakIntegrable, hweakLintegral, hnonneg, hidentity⟩
    exact ⟨hεpos, hsmall, hcompact, hclosure, D, hweak, C, hDbound, hDdir,
      ⟨Cexp, hCexp⟩, hYintegrable, hYlintegral, by simpa [Zsrc] using hYpositive,
      hspecIff⟩

end GKEK.Internal.Assembly
