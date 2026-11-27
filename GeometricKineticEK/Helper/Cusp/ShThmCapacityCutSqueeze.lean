/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.ShThmCapacityAllCutsInfimum
public import GeometricKineticEK.Helper.Cusp.ShThmCapacityCanonicalFlux
public import GeometricKineticEK.Helper.Cusp.ShThmCapacityOffPlaneArea
public import GeometricKineticEK.Helper.Cusp.ShRemSaddleHeightCutAdmissibility

/-! # Squeezing the configuration infimum with the canonical cut (Theorem (sh:thm:capacity))

One finite source family (the one of the canonical flux step in the proof of Theorem
(sh:thm:capacity)) is fixed. At each positive noise its adjoint boundary measure agrees with the one
of the all cuts infimum step in the proof of Theorem (sh:thm:capacity) by the uniqueness field of
`IsAdjointBoundarySource`, so the common mass `c_ε` is bounded by `capCusp`. The canonical cut has
weighted area `e^{-H_*/ε}(I_{W,ε} + I_{out,ε})`, which bounds `capCusp` from above, and the flux
asymptotic with the off-plane estimate gives the ratio limit.

The bridge from the Hausdorff measure on the saddle patch to the Lebesgue integral over the
transverse well is copied from the private helpers of
`GeometricKineticEK.Helper.Cusp.ShThmCapacityPlaneFlux` and
`GeometricKineticEK.Helper.Cusp.ShThmCapacityCanonicalFlux` (same project), since those are
private.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

open scoped ENNReal

namespace GKEK.Internal.Cusp

/-! ### The weighted area of the canonical cut -/

section Area

variable {d : ℕ} {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1} {U : Pos d → ℝ} {qa qb : Pos d}

/-- The isometric embedding of the transverse plane `ℝ^{d-1}` as the saddle plane `q₁ = 0`. -/
private noncomputable def csqEmbed (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (y : EuclideanSpace ℝ (Fin (d - 1))) : Pos d :=
  Ψ.symm (WithLp.toLp 2 ((0 : ℝ), y))

private theorem csqEmbed_isometry (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) :
    Isometry (csqEmbed Ψ) := by
  have h1 : Isometry (fun y : EuclideanSpace ℝ (Fin (d - 1)) =>
      (WithLp.toLp 2 ((0 : ℝ), y) : Chart (d - 1))) := by
    refine Isometry.of_dist_eq fun x y => ?_
    rw [WithLp.prod_dist_eq_of_L2]
    simp
  exact Ψ.symm.isometry.comp h1

private theorem csqPatch_eq (geo : CuspGeometrySeparation hd U qa qb) :
    cuspSaddlePlanePatch geo =
      csqEmbed geo.chart '' {y | geo.transverse y < geo.saddleRadius} := by
  rw [cuspSaddlePlanePatch, Set.singleton_prod, Set.image_image, Set.image_image]
  rfl

private theorem csqY_measurable (geo : CuspGeometrySeparation hd U qa qb) :
    MeasurableSet {y : EuclideanSpace ℝ (Fin (d - 1)) | geo.transverse y < geo.saddleRadius} := by
  have hTcont : Continuous geo.transverse :=
    continuousOn_univ.mp (geo.transverse_convex.continuousOn isOpen_univ)
  exact (isOpen_lt hTcont continuous_const).measurableSet

/-- The `μHE[d-1]` integral over the saddle patch is the Lebesgue integral over the transverse
well `Y`, because the plane embedding is an isometry from `ℝ^{d-1}`. -/
private theorem csqPatch_integral (geo : CuspGeometrySeparation hd U qa qb) (φ : Pos d → ℝ) :
    ∫ q in cuspSaddlePlanePatch geo, φ q ∂μHE[d - 1] =
      ∫ y in {y | geo.transverse y < geo.saddleRadius}, φ (csqEmbed geo.chart y) ∂volume := by
  have hiso := csqEmbed_isometry geo.chart
  have hme : MeasurableEmbedding (csqEmbed geo.chart) :=
    hiso.isClosedEmbedding.measurableEmbedding
  have hmap := hiso.map_euclideanHausdorffMeasure (d := d - 1)
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hmap
  have hY := csqY_measurable geo
  rw [csqPatch_eq]
  have h1 := hme.setIntegral_map (μ := volume) φ
    (csqEmbed geo.chart '' {y | geo.transverse y < geo.saddleRadius})
  rw [hmap, hme.injective.preimage_image] at h1
  rw [← h1, Measure.restrict_restrict (hme.measurableSet_image.mpr hY),
    inter_eq_left.mpr (image_subset_range _ _)]

/-- The potential on the saddle plane: `U(q₁=0, y) = H_* + W(y)`. -/
private theorem csqPlane_potential (geo : CuspGeometrySeparation hd U qa qb)
    (y : EuclideanSpace ℝ (Fin (d - 1))) :
    U (csqEmbed geo.chart y) = geo.height +
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential y := by
  simp only [cuspPlaneData, cuspRemainder, csqEmbed, geo.unstable_zero]
  ring

/-- The weighted area of the saddle patch is `e^{-H_*/ε} I_{W,ε}`. -/
private theorem csqPatch_weight (geo : CuspGeometrySeparation hd U qa qb) (ε : ℝ) :
    ∫ q in cuspSaddlePlanePatch geo, Real.exp (-U q / ε) ∂μHE[d - 1] =
      Real.exp (-geo.height / ε) * ∫ y in {y | geo.transverse y < geo.saddleRadius},
        Real.exp (-(cuspPlaneData geo.chart U geo.height geo.unstable
          geo.transverse).potential y / ε) ∂volume := by
  rw [csqPatch_integral, ← integral_const_mul]
  refine setIntegral_congr_fun (csqY_measurable geo) fun y _ => ?_
  rw [csqPlane_potential geo y, ← Real.exp_add]
  congr 1
  ring

private theorem csqY_subset (geo : CuspGeometrySeparation hd U qa qb) :
    {y | geo.transverse y < geo.saddleRadius} ⊆ geo.transverseDomain := by
  intro y hy
  apply geo.compactSublevel_subset
  apply subset_closure
  exact lt_of_lt_of_le hy geo.saddleRadius_le

private theorem csqPatch_subset_frontier (geo : CuspGeometrySeparation hd U qa qb) :
    cuspSaddlePlanePatch geo ⊆ frontier geo.separatingDomain := by
  intro z hz
  have hz' : z ∈ geo.chart.symm '' (WithLp.toLp 2 '' ({0} ×ˢ geo.transverseDomain)) := by
    obtain ⟨_, ⟨⟨a, y⟩, ⟨ha, hy⟩, rfl⟩, rfl⟩ := hz
    exact ⟨_, ⟨(a, y), ⟨ha, csqY_subset geo hy⟩, rfl⟩, rfl⟩
  rw [← geo.separator_patch] at hz'
  exact hz'.1

private theorem csqPatch_measurable (geo : CuspGeometrySeparation hd U qa qb) :
    MeasurableSet (cuspSaddlePlanePatch geo) := by
  rw [csqPatch_eq]
  have hiso := csqEmbed_isometry geo.chart
  exact hiso.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr
    (csqY_measurable geo)

/-- The exponential weight is integrable on a cut of finite weighted area. -/
private theorem csqWeight_integrable (hUcont : Continuous U) {ε : ℝ}
    (S : Set (Pos d)) (hfin : ∫⁻ q in S, ENNReal.ofReal (Real.exp (-U q / ε)) ∂μHE[d - 1] < ⊤) :
    Integrable (fun q => Real.exp (-U q / ε)) (μHE[d - 1].restrict S) := by
  refine ⟨(Real.continuous_exp.comp (hUcont.neg.div_const ε)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun q => (Real.exp_pos _).le)]
  exact hfin

/-- The weighted area of the canonical cut is `e^{-H_*/ε}(I_{W,ε} + I_{out,ε})`. -/
private theorem csqCut_area (hstand : GKEK.Standing U qa qb)
    (geo : CuspGeometrySeparation hd U qa qb) {ε : ℝ}
    (hfin : ∫⁻ q in frontier geo.separatingDomain,
      ENNReal.ofReal (Real.exp (-U q / ε)) ∂μHE[d - 1] < ⊤) :
    ∫⁻ q in frontier geo.separatingDomain, ENNReal.ofReal (Real.exp (-U q / ε)) ∂μHE[d - 1] =
      ENNReal.ofReal (Real.exp (-geo.height / ε) *
        ((∫ y in {y | geo.transverse y < geo.saddleRadius},
          Real.exp (-(cuspPlaneData geo.chart U geo.height geo.unstable
            geo.transverse).potential y / ε) ∂volume) +
        Real.exp (geo.height / ε) *
          ∫ q in Set.diff (frontier geo.separatingDomain)
            (geo.chart.symm '' (WithLp.toLp 2 ''
              ({0} ×ˢ {y | geo.transverse y < geo.saddleRadius}))),
            Real.exp (-U q / ε) ∂μHE[d - 1])) := by
  set S := frontier geo.separatingDomain with hS
  set P := cuspSaddlePlanePatch geo with hP
  have hweight := csqWeight_integrable hstand.lip.continuous S hfin
  have hsplit := integral_inter_add_sdiff (μ := μHE[d - 1]) (csqPatch_measurable geo) hweight
  rw [inter_eq_right.2 (csqPatch_subset_frontier geo)] at hsplit
  have hexp : Real.exp (-geo.height / ε) * Real.exp (geo.height / ε) = 1 := by
    rw [← Real.exp_add, show -geo.height / ε + geo.height / ε = 0 by ring, Real.exp_zero]
  have hreal : Real.exp (-geo.height / ε) *
      ((∫ y in {y | geo.transverse y < geo.saddleRadius},
          Real.exp (-(cuspPlaneData geo.chart U geo.height geo.unstable
            geo.transverse).potential y / ε) ∂volume) +
        Real.exp (geo.height / ε) *
          ∫ q in Set.diff S (geo.chart.symm '' (WithLp.toLp 2 ''
              ({0} ×ˢ {y | geo.transverse y < geo.saddleRadius}))),
            Real.exp (-U q / ε) ∂μHE[d - 1]) =
      ∫ q in S, Real.exp (-U q / ε) ∂μHE[d - 1] := by
    rw [← hsplit, mul_add, ← mul_assoc, hexp, one_mul, ← csqPatch_weight geo ε]
    rfl
  rw [hreal]
  exact (ofReal_integral_eq_lintegral_ofReal hweight
    (Filter.Eventually.of_forall fun q => (Real.exp_pos _).le)).symm

end Area

/-! ### The squeeze -/

section Main

/-- The cut squeeze step in the proof of Theorem (sh:thm:capacity). One finite source family (that
of the canonical flux step in the proof of Theorem (sh:thm:capacity)) satisfies, for
`0 < ε < ε₀ ≤ geo.areaScale`, `c_ε ≤ capCusp ≤ ε(2πε)^{(d-1)/2} e^{-H_*/ε} (I_{W,ε} + I_{out,ε})`
with `c_ε` its source mass, positive and finite, and the upper bound over `c_ε` tends to `1` as
`ε ↓ 0`. -/
theorem cuspCapacityCutSqueeze {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (hsharp : CuspSharpProfile geo.unstable) (hstand : GKEK.Standing U qa qb)
    (lam γ : ℝ) (hlam : lam < geo.height) (hlevel : GKEK.IsLevel U qa qb lam)
    (hγ : 0 < γ) (A B : Set (Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B) (hAB : Disjoint A B)
    (force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y)) :
    ∃ μA μB ηA ηB : ℝ → Measure (Phase d),
      (∀ ε, 0 < ε →
        IsFiniteMeasure (μA ε) ∧ IsFiniteMeasure (μB ε) ∧
        IsFiniteMeasure (ηA ε) ∧ IsFiniteMeasure (ηB ε) ∧
        μA ε ((frontier A)ᶜ) = 0 ∧ μB ε ((frontier B)ᶜ) = 0 ∧
        ηA ε ((frontier A)ᶜ) = 0 ∧ ηB ε ((frontier B)ᶜ) = 0 ∧
        (∀ φ, GKEK.IsPhaseTest φ →
          GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε
            (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) φ =
              (∫ x, φ x ∂(μA ε)) - ∫ x, φ x ∂(μB ε)) ∧
        GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
          (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) (ηA ε) (ηB ε) ∧
        GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) = μA ε (frontier A)) ∧
      ∃ ε₀, 0 < ε₀ ∧ ε₀ ≤ geo.areaScale ∧
        let Y := {y | geo.transverse y < geo.saddleRadius}
        let Sout := Set.diff (frontier geo.separatingDomain)
          (geo.chart.symm '' (WithLp.toLp 2 '' ({0} ×ˢ Y)))
        let IW : ℝ → ℝ := fun τ => ∫ y in Y,
          Real.exp (-(cuspPlaneData geo.chart U geo.height geo.unstable
            geo.transverse).potential y / τ) ∂volume
        let Iout : ℝ → ℝ := fun τ => Real.exp (geo.height / τ) *
          ∫ q in Sout, Real.exp (-U q / τ) ∂μHE[d - 1]
        (∀ ε, 0 < ε → ε < ε₀ →
          GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) ≤ GKEK.capCusp hd U A B ε ∧
          GKEK.capCusp hd U A B ε ≤ ENNReal.ofReal
            (ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2) * Real.exp (-geo.height / ε) *
              (IW ε + Iout ε)) ∧
          0 < (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal ∧
          GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) < ⊤) ∧
        Filter.Tendsto
          (fun ε => (ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2) * Real.exp (-geo.height / ε) *
              (IW ε + Iout ε)) /
            (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal)
          (nhdsWithin 0 (Ioo 0 ε₀)) (nhds 1) := by
  classical
  obtain ⟨μA, μB, ηA, ηB, hpack, -, hmassTend, -⟩ := cuspCanonicalFluxAsymptotic hd U qa qb geo
    hsharp hstand lam γ hlam hlevel hγ A B hA hB hAB force
  obtain ⟨C, ε₁, hC, hε₁, hoff⟩ := cuspOffPlaneAreaEstimate hd U qa qb geo hstand
  obtain ⟨-, hoffpos, hofflim⟩ := hoff
  obtain ⟨μA', μB', ηA', ηB', hpack', hinf⟩ := cuspAllCutsInfimumBound hd U qa qb geo hsharp
    hstand lam γ hlam hlevel hγ A B hA hB hAB force
  have hcut := cuspCanonicalCutAdmissibility hd U qa qb geo hstand lam hlam A B hA hB hlevel hAB
  have hE : Ioo (0 : ℝ) (min ε₁ geo.areaScale) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (lt_min hε₁ geo.areaScale_pos)
  have hDpos : ∀ ε ∈ Ioo (0 : ℝ) (min ε₁ geo.areaScale),
      0 < ε * Real.exp (-geo.height / ε) * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2) *
        ∫ y in {y | geo.transverse y < geo.saddleRadius},
          Real.exp (-(cuspPlaneData geo.chart U geo.height geo.unstable
            geo.transverse).potential y / ε) ∂volume := by
    intro ε hε
    have hε0 : 0 < ε := hε.1
    have := (hoffpos ε hε).1
    have : 0 < (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2) := by positivity
    positivity
  have hevpos := hmassTend.eventually_const_lt (zero_lt_one' ℝ)
  obtain ⟨u, hu, hubd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hevpos
  have hu0 : 0 < u := hu
  refine ⟨μA, μB, ηA, ηB, hpack, min u (min ε₁ geo.areaScale),
    lt_min hu0 (lt_min hε₁ geo.areaScale_pos), (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro Y Sout IW Iout
  refine ⟨fun ε hε hεlt => ?_, ?_⟩
  · have hεmem : ε ∈ Ioo (0 : ℝ) (min ε₁ geo.areaScale) :=
      ⟨hε, hεlt.trans_le (min_le_right _ _)⟩
    have hεu : ε ∈ Ioo (0 : ℝ) u := ⟨hε, hεlt.trans_le (min_le_left _ _)⟩
    have hεs : ε ≤ geo.areaScale := (hεmem.2.trans_le (min_le_right _ _)).le
    have hmassEq : ηA' ε = ηA ε := by
      obtain ⟨-, -, -, -, -, -, -, -, -, hadj, -⟩ := hpack ε hε
      obtain ⟨-, -, -, -, -, -, huniq⟩ := hadj
      obtain ⟨-, -, -, -, -, -, -, -, -, hadj', -⟩ := hpack' ε hε
      obtain ⟨hfa, hfb, hsa, hsb, -, hpair, -⟩ := hadj'
      exact (huniq _ _ hfa hfb hsa hsb hpair).1
    have hle : GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) ≤ GKEK.capCusp hd U A B ε := by
      have := (hinf ε hε).1
      rwa [GKEK.Internal.Assembly.sourceCapacityMass, hmassEq] at this
    have hK : 0 ≤ ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2) := by positivity
    have hfin := hcut.2.1 ε hε hεs
    have harea := csqCut_area hstand geo hfin
    have hupper : GKEK.capCusp hd U A B ε ≤ ENNReal.ofReal
        (ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2) * Real.exp (-geo.height / ε) *
          (IW ε + Iout ε)) := by
      unfold GKEK.capCusp
      calc ENNReal.ofReal (ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2)) *
            ⨅ Sg ∈ GKEK.configCuts hd U A B,
              ∫⁻ q in Sg, ENNReal.ofReal (Real.exp (-U q / ε)) ∂μHE[d - 1]
          ≤ ENNReal.ofReal (ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2)) *
            ∫⁻ q in frontier geo.separatingDomain,
              ENNReal.ofReal (Real.exp (-U q / ε)) ∂μHE[d - 1] :=
            by gcongr; exact iInf₂_le _ hcut.1
        _ = ENNReal.ofReal (ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2)) *
            ENNReal.ofReal (Real.exp (-geo.height / ε) * (IW ε + Iout ε)) := by
            rw [harea]
        _ = ENNReal.ofReal (ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2) *
            Real.exp (-geo.height / ε) * (IW ε + Iout ε)) := by
            rw [← ENNReal.ofReal_mul hK]
            congr 1
            ring
    have hratio := hubd hεu
    have hmpos : 0 < (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal :=
      (div_pos_iff_of_pos_right (hDpos ε hεmem)).1 hratio
    have hfinite : GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) < ⊤ := by
      have := (hpack ε hε).2.2.1
      exact measure_lt_top (ηA ε) (frontier A)
    exact ⟨hle, hupper, hmpos, hfinite⟩
  · have hr2 : Tendsto (fun ε => Iout ε / IW ε) (𝓝[>] 0) (𝓝 0) := hofflim
    have hlim : Tendsto (fun ε => ((GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal /
        (ε * Real.exp (-geo.height / ε) * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2) * IW ε))⁻¹ *
          (1 + Iout ε / IW ε)) (𝓝[>] 0) (𝓝 1) := by
      have := (hmassTend.inv₀ one_ne_zero).mul ((tendsto_const_nhds (x := (1 : ℝ))).add hr2)
      simpa using this
    refine (Tendsto.congr' ?_ hlim).mono_left (nhdsWithin_mono 0 Ioo_subset_Ioi_self)
    filter_upwards [hE] with ε hε
    have hIW : IW ε ≠ 0 := (hoffpos ε hε).1.ne'
    rw [inv_div, div_mul_eq_mul_div]
    congr 1
    field_simp

end Main

end GKEK.Internal.Cusp

end
