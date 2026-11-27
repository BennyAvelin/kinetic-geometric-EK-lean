/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccess
public import GeometricKineticEK.Helper.Diffusive.CgEqNeckShrinkIntegrals
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsModelIntegrals

/-! # Reduction to a fixed smaller diffusive bridge -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open MeasureTheory Filter Topology
open scoped Topology

private theorem neckReduction_profileIntegral_pos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : E → ℝ) (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε)
    (hfconv : ConvexOn ℝ Set.univ f) (hfnn : ∀ x, 0 ≤ f x) (hfzero : f 0 = 0)
    (hbounded : Bornology.IsBounded {x | f x < R}) :
    0 < ∫ x in {x | f x < R}, Real.exp (-f x / ε) := by
  let S : Set E := {x | f x < R}
  let F : E → ℝ := fun x => Real.exp (-f x / ε)
  have hfcont : Continuous f := continuousOn_univ.mp (hfconv.continuousOn isOpen_univ)
  have hSopen : IsOpen S := by
    dsimp [S]
    exact hfcont.isOpen_preimage _ isOpen_Iio
  have hSzero : (0 : E) ∈ S := by
    dsimp [S]
    rw [hfzero]
    exact hR
  have hSnonempty : S.Nonempty := ⟨0, hSzero⟩
  have hSpos : 0 < volume S := hSopen.measure_pos volume hSnonempty
  have hmeas : AEStronglyMeasurable F (volume.restrict S) :=
    (by fun_prop : Continuous F).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂(volume.restrict S), ‖F x‖ ≤ 1 := by
    filter_upwards with x
    have harg : -f x / ε ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hfnn x)) hε.le
    simpa only [F, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using
      (Real.exp_le_one_iff.mpr harg)
  have hInt : IntegrableOn F S volume :=
    IntegrableOn.of_bound hbounded.measure_lt_top hmeas 1 hbound
  have hFnonneg : 0 ≤ᵐ[volume.restrict S] F := by
    filter_upwards with x
    exact Real.exp_nonneg _
  have hFsupport : Function.support F = Set.univ := by
    ext x
    simp [F, Function.mem_support]
  apply (setIntegral_pos_iff_support_of_nonneg_ae hFnonneg hInt).2
  simpa [hFsupport] using hSpos

/-- The fixed-scale neck reduction (Remark (cg:rem:neck-reduction)). It combines the access
construction with the two profile-mass limits and the model-capacity formula, using one scale and
the original profile witnesses throughout. -/
theorem neckReduction {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hStanding : GKEK.Standing U qa qb)
    (lamA lamB : ℝ) (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lamA qa A) (hB : GKEK.IsTerminal U lamB qb B)
    (hTerminalPlacement : Disjoint (A ∪ B)
      (closure ((fun c : GKEK.Chart (2 * d - 1) => z + P c) ''
        ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2)))) ∧
      ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hstar - rstar)
    (r₀ : ℝ) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (omegaMod : ℝ → ℝ)
    (hγ : 0 < γ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource
      hd U γ qa qb z n E P Hstar a rstar r₀ IY g G omegaMod) :
    ∃ rtilde : ℝ, 0 < rtilde ∧ 100 * rtilde < rstar ∧
      ∃ phi₀ : ℝ → ℝ, ∃ scMinus scPlus : ℝ, ∃ N : Set (GKEK.Phase d),
        GKEK.Internal.Diffusive.AccessGeometry U z P g G rtilde Hstar
          {s | g s < 4 * rtilde} {y | G y < rtilde} N A B phi₀ scMinus scPlus ∧
        Tendsto (fun ε : ℝ =>
          (∫ s in {s | g s < 4 * rtilde}, Real.exp (-g s / ε)) /
            GKEK.Internal.Diffusive.profileIntegral g IY.1 ε)
          (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
        Tendsto (fun ε : ℝ =>
          (∫ y in {y | G y < rtilde}, Real.exp (-G y / ε)) /
            GKEK.Internal.Diffusive.transverseProfileIntegral G IY.2 ε)
          (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
        Tendsto (fun ε : ℝ =>
          GKEK.Internal.Diffusive.modelCapacity ε a Hstar
              (∫ y in {y | G y < rtilde}, Real.exp (-G y / ε))
              (∫ s in {s | g s < 4 * rtilde}, Real.exp (-g s / ε)) /
            GKEK.Internal.Diffusive.modelCapacity ε a Hstar
              (GKEK.Internal.Diffusive.transverseProfileIntegral G IY.2 ε)
              (GKEK.Internal.Diffusive.profileIntegral g IY.1 ε))
          (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  rcases hGeometry.profiles1 with ⟨hr₀, hgconv, hGconv, hgnonneg⟩
  rcases hGeometry.profiles2 with ⟨hGnonneg, hgzero, hGzero, hgbounded⟩
  rcases hGeometry.profiles3 with ⟨hGBounded, _, _, _⟩
  rcases hGeometry.profiles4 with ⟨_, _, _, hrstar⟩
  rcases hGeometry.profiles5 with ⟨h4r, _, hIY, _⟩
  have hIYLong : IY.1 = {s | g s < 4 * rstar} := congrArg Prod.fst hIY
  have hIYTrans : IY.2 = {y | G y < rstar} := congrArg Prod.snd hIY
  have hrstar₀ : rstar < r₀ := by nlinarith [h4r]
  obtain ⟨rSmall, hrSmall, hAccessScale⟩ :=
    GKEK.Internal.Diffusive.componentAccess hd U γ qa qb z n E P Hstar a rstar IY
      hStanding lamA lamB A B hA hB hTerminalPlacement r₀ g G omegaMod hγ hGeometry
  let rtilde : ℝ := min (rSmall / 2) (rstar / 200)
  have hrtilde : 0 < rtilde := by
    dsimp [rtilde]
    positivity
  have hrtildeSmall : rtilde < rSmall := by
    dsimp [rtilde]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hScale : 100 * rtilde < rstar := by
    dsimp [rtilde]
    calc
      100 * min (rSmall / 2) (rstar / 200) ≤ 100 * (rstar / 200) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      _ < rstar := by nlinarith [hrstar]
  have hrtildeStar : rtilde < rstar := by
    dsimp [rtilde]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨phi₀, scMinus, scPlus, N, hAccess⟩ :=
    hAccessScale rtilde hrtilde hrtildeSmall hScale
  have hShrink := GKEK.Internal.Diffusive.neckShrinkIntegrals g G r₀ rstar rtilde
    hrstar h4r ⟨hrtilde, hrtildeStar⟩ hgconv hGconv hgnonneg hGnonneg
    hgzero hGzero hgbounded hGBounded
  let Ired : ℝ → ℝ := fun ε => ∫ s in {s | g s < 4 * rtilde}, Real.exp (-g s / ε)
  let Zred : ℝ → ℝ := fun ε => ∫ y in {y | G y < rtilde}, Real.exp (-G y / ε)
  let Ifull : ℝ → ℝ := fun ε => GKEK.Internal.Diffusive.profileIntegral g IY.1 ε
  let Zfull : ℝ → ℝ := fun ε =>
    GKEK.Internal.Diffusive.transverseProfileIntegral G IY.2 ε
  have hIratio : Tendsto (fun ε => Ired ε / Ifull ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa [Ired, Ifull, GKEK.Internal.Diffusive.profileIntegral, hIYLong] using hShrink.1
  have hZratio : Tendsto (fun ε => Zred ε / Zfull ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa [Zred, Zfull, GKEK.Internal.Diffusive.transverseProfileIntegral, hIYTrans] using
      hShrink.2
  have hLongRedCut : 4 * rtilde < r₀ := by
    exact lt_trans (mul_lt_mul_of_pos_left hrtildeStar (by norm_num)) h4r
  have hTransRedCut : rtilde < r₀ := lt_trans hrtildeStar hrstar₀
  have hLongRedBounded : Bornology.IsBounded {s | g s < 4 * rtilde} :=
    hgbounded.subset fun s hs => lt_trans hs hLongRedCut
  have hLongFullBounded : Bornology.IsBounded {s | g s < 4 * rstar} :=
    hgbounded.subset fun s hs => lt_trans hs h4r
  have hTransRedBounded : Bornology.IsBounded {y | G y < rtilde} :=
    hGBounded.subset fun y hy => lt_trans hy hTransRedCut
  have hTransFullBounded : Bornology.IsBounded {y | G y < rstar} :=
    hGBounded.subset fun y hy => lt_trans hy hrstar₀
  have hIredPos : ∀ ε, 0 < ε → 0 < Ired ε := by
    intro ε hε
    exact neckReduction_profileIntegral_pos g (4 * rtilde) ε (by positivity) hε
      hgconv hgnonneg hgzero hLongRedBounded
  have hIfullPos : ∀ ε, 0 < ε → 0 < Ifull ε := by
    intro ε hε
    have hpos := neckReduction_profileIntegral_pos g (4 * rstar) ε (by positivity)
      hε hgconv hgnonneg hgzero hLongFullBounded
    simpa [Ifull, GKEK.Internal.Diffusive.profileIntegral, hIYLong] using hpos
  have hZredPos : ∀ ε, 0 < ε → 0 < Zred ε := by
    intro ε hε
    exact neckReduction_profileIntegral_pos G rtilde ε hrtilde hε
      hGconv hGnonneg hGzero hTransRedBounded
  have hZfullPos : ∀ ε, 0 < ε → 0 < Zfull ε := by
    intro ε hε
    have hpos := neckReduction_profileIntegral_pos G rstar ε hrstar hε
      hGconv hGnonneg hGzero hTransFullBounded
    simpa [Zfull, GKEK.Internal.Diffusive.transverseProfileIntegral, hIYTrans] using hpos
  rcases hGeometry.chart with ⟨_, hnp, _, haEq, _⟩
  have hpnorm : 0 < ‖n.p‖ := norm_pos_iff.mpr hnp
  have ha : 0 < a := by
    rw [haEq]
    positivity
  have hCapacityPointwise : ∀ ε, 0 < ε →
      (GKEK.Internal.Diffusive.modelCapacity ε a Hstar (Zred ε) (Ired ε) /
        GKEK.Internal.Diffusive.modelCapacity ε a Hstar (Zfull ε) (Ifull ε)) =
        (Zred ε / Zfull ε) / (Ired ε / Ifull ε) := by
    intro ε hε
    have hred := GKEK.Internal.Diffusive.modelIntegrals
      (γ := γ) (ε := ε) (a := a) (Hstar := Hstar)
      (ZG := Zred ε) (Ig := Ired ε) hγ hε ha (hZredPos ε hε) (hIredPos ε hε)
    have hfull := GKEK.Internal.Diffusive.modelIntegrals
      (γ := γ) (ε := ε) (a := a) (Hstar := Hstar)
      (ZG := Zfull ε) (Ig := Ifull ε) hγ hε ha (hZfullPos ε hε) (hIfullPos ε hε)
    rw [hred, hfull]
    have hcommon : ε * a * Real.exp (-Hstar / ε) ≠ 0 := by
      apply mul_ne_zero
      · exact mul_ne_zero (ne_of_gt hε) (ne_of_gt ha)
      · exact Real.exp_ne_zero _
    field_simp [hcommon, ne_of_gt (hZredPos ε hε), ne_of_gt (hIredPos ε hε),
      ne_of_gt (hZfullPos ε hε), ne_of_gt (hIfullPos ε hε)]
  have hCapacityRatio : Tendsto
      (fun ε => (Zred ε / Zfull ε) / (Ired ε / Ifull ε))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    convert hZratio.div hIratio (by norm_num : (1 : ℝ) ≠ 0) using 1
    norm_num
  refine ⟨rtilde, hrtilde, hScale, phi₀, scMinus, scPlus, N, hAccess, ?_, ?_, ?_⟩
  · simpa [Ired, Ifull, GKEK.Internal.Diffusive.profileIntegral, hIYLong] using hIratio
  · simpa [Zred, Zfull, GKEK.Internal.Diffusive.transverseProfileIntegral, hIYTrans] using
      hZratio
  · have hEq : (fun ε =>
        GKEK.Internal.Diffusive.modelCapacity ε a Hstar (Zred ε) (Ired ε) /
          GKEK.Internal.Diffusive.modelCapacity ε a Hstar (Zfull ε) (Ifull ε)) =ᶠ[
            𝓝[>] (0 : ℝ)] (fun ε => (Zred ε / Zfull ε) / (Ired ε / Ifull ε)) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hCapacityPointwise ε hε
    have hTendsto := hCapacityRatio.congr' hEq.symm
    simpa [Zred, Ired, Zfull, Ifull,
      GKEK.Internal.Diffusive.transverseProfileIntegral,
      GKEK.Internal.Diffusive.profileIntegral, hIYTrans, hIYLong] using hTendsto

end GKEK.Internal.Diffusive
