/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.ShLemGibbsCuspSpecialization
public import GeometricKineticEK.Helper.Cusp.ShPropBranches

/-! # Gibbs means of the thermal branches

The gibbs mean step in the proof of Theorem (sh:thm:capacity). The normalized transverse Gibbs means
of the Wells selector `h_ε` at `p₁ = √ε P` and `p₁ = -√ε P` tend to `0` and `1`. -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace GKEK.Internal.Cusp

section Generic

variable {N : ℕ}

/-- The Gaussian factor `exp (-|v|²/(2ε))` on `ℝ^N` is integrable with integral `(2πε)^(N/2)`. -/
private theorem cuspGibbsMeanGauss {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun v : EuclideanSpace ℝ (Fin N) => Real.exp (-(‖v‖ ^ 2 / 2) / ε)) ∧
    ∫ v : EuclideanSpace ℝ (Fin N), Real.exp (-(‖v‖ ^ 2 / 2) / ε) =
      (2 * Real.pi * ε) ^ ((N : ℝ) / 2) := by
  have hb : 0 < 1 / (2 * ε) := by positivity
  have key : ∀ v : EuclideanSpace ℝ (Fin N),
      Real.exp (-(‖v‖ ^ 2 / 2) / ε) = Real.exp (-(1 / (2 * ε)) * ‖v‖ ^ 2) := by
    intro v
    congr 1
    field_simp
  have hint := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin N)) hb
  have hval : ∫ v : EuclideanSpace ℝ (Fin N), Real.exp (-(‖v‖ ^ 2 / 2) / ε) =
      (2 * Real.pi * ε) ^ ((N : ℝ) / 2) := by
    simp_rw [key]
    rw [hint, finrank_euclideanSpace_fin]
    congr 1
    field_simp
  refine ⟨?_, hval⟩
  refine Integrable.of_integral_ne_zero ?_
  rw [hval]
  positivity

/-- The Gibbs weight `exp (-(W y + |v|²/2)/ε)` is integrable on `Y × ℝ^N`, with integral
`(2πε)^(N/2) ∫_Y exp (-W/ε)`. -/
private theorem cuspGibbsMeanProduct {ε : ℝ} (hε : 0 < ε)
    (Y : Set (EuclideanSpace ℝ (Fin N))) (W : EuclideanSpace ℝ (Fin N) → ℝ)
    (hint : IntegrableOn (fun y => Real.exp (-W y / ε)) Y) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) =>
      Real.exp (-(W z.1 + ‖z.2‖ ^ 2 / 2) / ε)) (Y ×ˢ univ) ∧
    ∫ z in Y ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))),
        Real.exp (-(W z.1 + ‖z.2‖ ^ 2 / 2) / ε) =
      (2 * Real.pi * ε) ^ ((N : ℝ) / 2) * ∫ y in Y, Real.exp (-W y / ε) := by
  obtain ⟨hgi, hgv⟩ := cuspGibbsMeanGauss (N := N) hε
  have hfun : (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) =>
      Real.exp (-(W z.1 + ‖z.2‖ ^ 2 / 2) / ε)) =
      fun z => Real.exp (-W z.1 / ε) * Real.exp (-(‖z.2‖ ^ 2 / 2) / ε) := by
    ext z
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hfun]
  refine ⟨?_, ?_⟩
  · rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hgi' : Integrable (fun v : EuclideanSpace ℝ (Fin N) =>
        Real.exp (-(‖v‖ ^ 2 / 2) / ε)) (volume.restrict univ) := by
      rwa [Measure.restrict_univ]
    exact hint.mul_prod hgi'
  · rw [Measure.volume_eq_prod]
    refine (setIntegral_prod_mul (μ := volume) (ν := volume)
      (fun y : EuclideanSpace ℝ (Fin N) => Real.exp (-W y / ε))
      (fun v : EuclideanSpace ℝ (Fin N) => Real.exp (-(‖v‖ ^ 2 / 2) / ε)) Y univ).trans ?_
    rw [setIntegral_univ, hgv]
    ring

/-- A continuous function with values in `[0, 1]` is integrable against the Gibbs weight on
`Y × ℝ^N`. -/
private theorem cuspGibbsMeanIntegrable {ε : ℝ} (hε : 0 < ε)
    (Y : Set (EuclideanSpace ℝ (Fin N))) (W : EuclideanSpace ℝ (Fin N) → ℝ)
    (hW : Continuous W) (hint : IntegrableOn (fun y => Real.exp (-W y / ε)) Y)
    (F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ) (hFc : Continuous F)
    (hF : ∀ z, 0 ≤ F z ∧ F z ≤ 1) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) =>
      F z * Real.exp (-(W z.1 + ‖z.2‖ ^ 2 / 2) / ε)) (Y ×ˢ univ) := by
  obtain ⟨hg, -⟩ := cuspGibbsMeanProduct hε Y W hint
  have hgc : Continuous (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) =>
      Real.exp (-(W z.1 + ‖z.2‖ ^ 2 / 2) / ε)) := by
    fun_prop
  refine Integrable.mono' hg (hFc.mul hgc).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  have hgpos : 0 < Real.exp (-(W z.1 + ‖z.2‖ ^ 2 / 2) / ε) := Real.exp_pos _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hF z).1 hgpos.le)]
  nlinarith [(hF z).2]

/-- Splitting at the energy level `T ε`: a function `0 ≤ F ≤ 1` that is at most `s` on
`{Q ≤ T ε}` has Gibbs integral at most `s` times the mass plus the Gibbs tail integral. -/
private theorem cuspGibbsMeanSplit {ε T s : ℝ} (hε : 0 < ε)
    (Y : Set (EuclideanSpace ℝ (Fin N))) (hY : MeasurableSet Y)
    (W : EuclideanSpace ℝ (Fin N) → ℝ) (hW : Continuous W)
    (hint : IntegrableOn (fun y => Real.exp (-W y / ε)) Y)
    (F : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ) (hFc : Continuous F)
    (hF : ∀ z, 0 ≤ F z ∧ F z ≤ 1) (hs0 : 0 ≤ s)
    (hs : ∀ z ∈ Y ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))),
      W z.1 + ‖z.2‖ ^ 2 / 2 ≤ T * ε → F z ≤ s) :
    ∫ z in Y ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))),
        F z * Real.exp (-(W z.1 + ‖z.2‖ ^ 2 / 2) / ε) ≤
      s * (∫ z in Y ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))),
        Real.exp (-(W z.1 + ‖z.2‖ ^ 2 / 2) / ε)) +
      ∫ z in {z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) |
          z.1 ∈ Y ∧ T * ε ≤ W z.1 + ‖z.2‖ ^ 2 / 2},
        Real.exp (-(W z.1 + ‖z.2‖ ^ 2 / 2) / ε) := by
  obtain ⟨hg, -⟩ := cuspGibbsMeanProduct hε Y W hint
  set g : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ :=
    fun z => Real.exp (-(W z.1 + ‖z.2‖ ^ 2 / 2) / ε) with hgdef
  have hgc : Continuous g := by
    rw [hgdef]
    fun_prop
  have hS2 : MeasurableSet {z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) |
      T * ε ≤ W z.1 + ‖z.2‖ ^ 2 / 2} :=
    measurableSet_le measurable_const (by fun_prop)
  have hFg : IntegrableOn (fun z => F z * g z) (Y ×ˢ univ) :=
    cuspGibbsMeanIntegrable hε Y W hW hint F hFc hF
  have hind : IntegrableOn (Set.indicator {z : EuclideanSpace ℝ (Fin N) ×
      EuclideanSpace ℝ (Fin N) | T * ε ≤ W z.1 + ‖z.2‖ ^ 2 / 2} g) (Y ×ˢ univ) :=
    hg.indicator hS2
  have hmono : ∫ z in Y ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))), F z * g z ≤
      ∫ z in Y ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))), (s * g z +
        Set.indicator {z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) |
          T * ε ≤ W z.1 + ‖z.2‖ ^ 2 / 2} g z) := by
    refine setIntegral_mono_on hFg ((hg.const_mul s).add hind) (hY.prod MeasurableSet.univ) ?_
    intro z hz
    have hgpos : 0 < g z := Real.exp_pos _
    by_cases hzQ : T * ε ≤ W z.1 + ‖z.2‖ ^ 2 / 2
    · rw [Set.indicator_of_mem (by exact hzQ)]
      nlinarith [(hF z).2, mul_nonneg hs0 hgpos.le]
    · rw [Set.indicator_of_notMem (by exact hzQ)]
      have := hs z hz (not_le.mp hzQ).le
      nlinarith
  refine hmono.trans (le_of_eq ?_)
  have hset : Y ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))) ∩
      {z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) |
        T * ε ≤ W z.1 + ‖z.2‖ ^ 2 / 2} =
      {z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) |
        z.1 ∈ Y ∧ T * ε ≤ W z.1 + ‖z.2‖ ^ 2 / 2} := by
    ext z
    simp [Set.mem_prod]
  rw [integral_add (hg.const_mul s) hind, integral_const_mul, setIntegral_indicator hS2, hset]

/-- Generic Gibbs-mean limit: if `0 ≤ F_ε ≤ 1`, the suprema of `F_ε` over the sublevels
`{Q ≤ T ε}` tend to zero for every fixed `T`, and the normalized Gibbs tail is bounded by
`C e^{-T/2}`, then the normalized Gibbs means of `F_ε` tend to zero. -/
private theorem cuspGibbsMeanTendstoZero
    (Y : Set (EuclideanSpace ℝ (Fin N))) (hY : MeasurableSet Y)
    (W : EuclideanSpace ℝ (Fin N) → ℝ) (hW : Continuous W) (Z : ℝ → ℝ)
    (hZ : ∀ ε, 0 < ε → Z ε = (2 * Real.pi * ε) ^ ((N : ℝ) / 2) *
      ∫ y in Y, Real.exp (-W y / ε))
    (hZpos : ∀ ε, 0 < ε → 0 < Z ε)
    (hint : ∀ ε, 0 < ε → IntegrableOn (fun y => Real.exp (-W y / ε)) Y)
    (C ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (htail : ∀ ε ∈ Ioo 0 ε₀, ∀ T, 0 ≤ T →
      (∫ z in {z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) |
          z.1 ∈ Y ∧ T * ε ≤ W z.1 + ‖z.2‖ ^ 2 / 2},
        Real.exp (-(W z.1 + ‖z.2‖ ^ 2 / 2) / ε)) / Z ε ≤ C * Real.exp (-T / 2))
    (F : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (hFc : ∀ ε, 0 < ε → Continuous (F ε))
    (hF : ∀ ε, 0 < ε → ∀ z, 0 ≤ F ε z ∧ F ε z ≤ 1)
    (hsup : ∀ T, 0 ≤ T → Tendsto
      (fun ε => sSup (F ε '' {z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) |
        z.1 ∈ Y ∧ W z.1 + ‖z.2‖ ^ 2 / 2 ≤ T * ε})) (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    Tendsto (fun ε => (∫ z in Y ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))),
        F ε z * Real.exp (-(W z.1 + ‖z.2‖ ^ 2 / 2) / ε)) / Z ε)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine lt_of_lt_of_le ha (div_nonneg ?_ (hZpos ε hε).le)
    refine setIntegral_nonneg (hY.prod MeasurableSet.univ) fun z _ => ?_
    exact mul_nonneg (hF ε hε z).1 (Real.exp_pos _).le
  · have h1 : Tendsto (fun T : ℝ => C * Real.exp (-T / 2)) atTop (nhds 0) := by
      have h2 : Tendsto (fun T : ℝ => -T / 2) atTop atBot := by
        refine (tendsto_neg_atTop_atBot.comp
          (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))).congr fun T => ?_
        simp [neg_div]
      simpa using (Real.tendsto_exp_atBot.comp h2).const_mul C
    obtain ⟨T, hT1, hT0⟩ := ((h1.eventually (gt_mem_nhds (half_pos ha))).and
      (eventually_ge_atTop 0)).exists
    filter_upwards [(hsup T hT0).eventually (gt_mem_nhds (half_pos ha)),
      Ioo_mem_nhdsGT hε₀] with ε hεs hε
    have hε0 : 0 < ε := hε.1
    have hZ0 := hZpos ε hε0
    set s := sSup (F ε '' {z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) |
      z.1 ∈ Y ∧ W z.1 + ‖z.2‖ ^ 2 / 2 ≤ T * ε}) with hsdef
    have hs0 : 0 ≤ s := by
      refine Real.sSup_nonneg ?_
      rintro _ ⟨z, -, rfl⟩
      exact (hF ε hε0 z).1
    have hs : ∀ z ∈ Y ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))),
        W z.1 + ‖z.2‖ ^ 2 / 2 ≤ T * ε → F ε z ≤ s := by
      intro z hz hzQ
      exact le_csSup ⟨1, by rintro _ ⟨w, -, rfl⟩; exact (hF ε hε0 w).2⟩
        ⟨z, ⟨hz.1, hzQ⟩, rfl⟩
    have hsplit := cuspGibbsMeanSplit hε0 Y hY W hW (hint ε hε0) (F ε) (hFc ε hε0)
      (hF ε hε0) hs0 hs
    obtain ⟨-, hmass⟩ := cuspGibbsMeanProduct hε0 Y W (hint ε hε0)
    rw [hmass, ← hZ ε hε0] at hsplit
    have htl := htail ε hε T hT0
    rw [div_le_iff₀ hZ0] at htl
    rw [div_lt_iff₀ hZ0]
    nlinarith [mul_lt_mul_of_pos_right hεs hZ0, mul_lt_mul_of_pos_right hT1 hZ0]

end Generic

section Cusp

/-- The unseparated geometry data underlying a separated cusp geometry (copied, with the same
definition, from the private `cuspOffPlaneGeometryData` of the off plane area step in the proof of
Theorem (sh:thm:capacity)). -/
private def cuspGibbsMeanGeometryData {d : ℕ}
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

/-- The chart-phase map is continuous in the transverse position and momentum. -/
private theorem cuspGibbsMeanChartPhaseContinuous {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) (p₁ : ℝ) :
    Continuous (fun z : EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1)) =>
      cuspChartPhase Ψ 0 z.1 p₁ z.2) := by
  have h1 : Continuous (fun y : EuclideanSpace ℝ (Fin (d - 1)) =>
      (WithLp.toLp 2 ((0 : ℝ), y) : Chart (d - 1))) :=
    (WithLp.prod_continuous_toLp 2 ℝ (EuclideanSpace ℝ (Fin (d - 1)))).comp
      (continuous_const.prodMk continuous_id)
  have h2 : Continuous (fun v : EuclideanSpace ℝ (Fin (d - 1)) =>
      (WithLp.toLp 2 (p₁, v) : Chart (d - 1))) :=
    (WithLp.prod_continuous_toLp 2 ℝ (EuclideanSpace ℝ (Fin (d - 1)))).comp
      (continuous_const.prodMk continuous_id)
  have hq : Continuous (fun z : EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1)) =>
      Ψ.symm (WithLp.toLp 2 ((0 : ℝ), z.1))) :=
    Ψ.symm.continuous.comp (h1.comp continuous_fst)
  have hp : Continuous (fun z : EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1)) =>
      Ψ.linearIsometryEquiv.symm (WithLp.toLp 2 (p₁, z.2))) :=
    Ψ.linearIsometryEquiv.symm.continuous.comp (h2.comp continuous_snd)
  unfold cuspChartPhase Phase.mk
  exact (WithLp.prod_continuous_toLp 2 (Pos d) (Pos d)).comp (hq.prodMk hp)

/-- The gibbs mean step in the proof of Theorem (sh:thm:capacity). For every fixed `P > 0`, the
normalized transverse Gibbs mean over `Y × ℝ^{d-1}` of the Wells selector `h_ε` at `p₁ = √ε P` tends
to `0`, that at `p₁ = -√ε P` tends to `1`, and that of `1 - h_ε` at `p₁ = -√ε P` tends to `0`; the
partition function `Z_ε` is positive for every `ε > 0`.

The proof splits each integral at the energy level `Q ≤ T ε`: the inner part is controlled by the
thermal branch limits of `cuspTwoBranchLimits` and the outer part by the transverse Gibbs tail
bound of `cuspPlaneGibbsSpecialization`, uniformly in `ε` and `T`. -/
theorem cuspGibbsMeanLimits {d : ℕ} (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (hsharp : CuspSharpProfile geo.unstable) (hstand : GKEK.Standing U qa qb) (lam : ℝ)
    (hlam : lam < geo.height) (A B : Set (Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B) (hlevel : GKEK.IsLevel U qa qb lam)
    (hAB : Disjoint A B) (γ : ℝ) (hγ : 0 < γ)
    (force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y))
    (P : ℝ) (hP : 0 < P) :
    (let D := cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse
     let Y := {y | geo.transverse y < geo.saddleRadius}
     let h := fun ε => GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
     let Z := fun ε => (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2) *
       ∫ y in Y, Real.exp (-D.potential y / ε) ∂volume
     (∀ ε, 0 < ε → 0 < Z ε) ∧
     Filter.Tendsto (fun ε =>
       (∫ z in Y ×ˢ Set.univ, h ε (cuspChartPhase geo.chart 0 z.1 (Real.sqrt ε * P) z.2) *
         Real.exp (-D.energy z.1 z.2 / ε) ∂volume) / Z ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
     Filter.Tendsto (fun ε =>
       (∫ z in Y ×ˢ Set.univ, h ε (cuspChartPhase geo.chart 0 z.1 (-Real.sqrt ε * P) z.2) *
         Real.exp (-D.energy z.1 z.2 / ε) ∂volume) / Z ε) (nhdsWithin 0 (Ioi 0)) (nhds 1) ∧
     Filter.Tendsto (fun ε =>
       (∫ z in Y ×ˢ Set.univ,
         (1 - h ε (cuspChartPhase geo.chart 0 z.1 (-Real.sqrt ε * P) z.2)) *
           Real.exp (-D.energy z.1 z.2 / ε) ∂volume) / Z ε) (nhdsWithin 0 (Ioi 0)) (nhds 0)) := by
  intro D Y h Z
  have hd1 : 1 ≤ d := by
    have := hd
    rw [finrank_euclideanSpace_fin] at this
    omega
  obtain ⟨hglob, hbranch⟩ := cuspTwoBranchLimits hd U qa qb geo hsharp hstand lam hlam A B hA hB
    hlevel hAB γ hγ force
  obtain ⟨S, hSG, hSr, hSY₀, hSW, ⟨c, C, ε₀, hc, hC, hε₀, -, -, htail⟩, -⟩ :=
    cuspPlaneGibbsSpecialization hd U (cuspGibbsMeanGeometryData geo) hstand.lip
  have hSG' : S.G = geo.transverse := hSG
  have hSr' : S.rstar = geo.saddleRadius := hSr
  have hSY₀' : S.Y₀ = geo.transverseDomain := hSY₀
  have hSW' : S.W = D.potential := hSW
  have hTcont : Continuous geo.transverse :=
    continuousOn_univ.mp (geo.transverse_convex.continuousOn isOpen_univ)
  have hWcont : Continuous D.potential := by
    have hU : Continuous U := hstand.lip.continuous
    have hplane : Continuous (fun y : EuclideanSpace ℝ (Fin (d - 1)) =>
        geo.chart.symm (WithLp.toLp 2 (0, y))) :=
      geo.chart.symm.continuous.comp (by fun_prop)
    change Continuous (fun y : EuclideanSpace ℝ (Fin (d - 1)) =>
      geo.transverse y + (U (geo.chart.symm (WithLp.toLp 2 (0, y))) -
        (geo.height - geo.unstable 0 + geo.transverse y)))
    exact hTcont.add ((hU.comp hplane).sub (continuous_const.add hTcont))
  have hYopen : IsOpen Y := isOpen_lt hTcont continuous_const
  have hYsubK : Y ⊆ closure {y | geo.transverse y < geo.compactRadius} :=
    fun y hy => subset_closure (lt_of_lt_of_le hy geo.saddleRadius_le)
  have hYsubDom : Y ⊆ geo.transverseDomain := fun y hy => geo.compactSublevel_subset (hYsubK hy)
  have hwell : cuspGibbsWell S = Y := by
    ext y
    simp only [cuspGibbsWell, mem_ofPred_eq, hSG', hSr', hSY₀']
    exact ⟨fun hy => hy.2, fun hy => ⟨hYsubDom hy, hy⟩⟩
  have hint : ∀ ε, 0 < ε → IntegrableOn (fun y => Real.exp (-D.potential y / ε)) Y := by
    intro ε hε
    have hc : Continuous (fun y => Real.exp (-D.potential y / ε)) := by fun_prop
    exact (hc.continuousOn.integrableOn_compact geo.compactSublevel).mono_set hYsubK
  have hIpos : ∀ ε, 0 < ε → 0 < ∫ y in Y, Real.exp (-D.potential y / ε) := by
    intro ε hε
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun y => (Real.exp_pos _).le) (hint ε hε)]
    have hsupp : Function.support (fun y => Real.exp (-D.potential y / ε)) = univ := by
      ext y
      simp [Real.exp_ne_zero]
    rw [hsupp, univ_inter]
    refine hYopen.measure_pos volume ⟨0, ?_⟩
    change geo.transverse 0 < geo.saddleRadius
    rw [geo.transverse_zero]
    exact geo.saddleRadius_pos
  have hcast : (((d - 1 : ℕ) : ℝ)) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd1, Nat.cast_one]
  have hZ : ∀ ε, 0 < ε → Z ε = (2 * Real.pi * ε) ^ (((d - 1 : ℕ) : ℝ) / 2) *
      ∫ y in Y, Real.exp (-D.potential y / ε) := by
    intro ε _
    change (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2) * _ = _
    rw [hcast]
  have hZpos : ∀ ε, 0 < ε → 0 < Z ε := by
    intro ε hε
    rw [hZ ε hε]
    exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (hIpos ε hε)
  have htail' : ∀ ε ∈ Ioo 0 ε₀, ∀ T, 0 ≤ T →
      (∫ z in {z : EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1)) |
          z.1 ∈ Y ∧ T * ε ≤ D.potential z.1 + ‖z.2‖ ^ 2 / 2},
        Real.exp (-(D.potential z.1 + ‖z.2‖ ^ 2 / 2) / ε)) / Z ε ≤ C * Real.exp (-T / 2) := by
    intro ε hε T hT
    have h1 := htail ε hε T hT
    unfold cuspTransverseTail cuspTransversePartition cuspGibbsIntegral
      cuspTransverseEnergy at h1
    rw [hwell, hSW'] at h1
    rw [hZ ε hε.1]
    exact h1
  have hYmeas : MeasurableSet Y := hYopen.measurableSet
  have hFpos : ∀ ε, 0 < ε →
      Continuous (fun z : EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1)) =>
        h ε (cuspChartPhase geo.chart 0 z.1 (Real.sqrt ε * P) z.2)) := fun ε hε =>
    (hglob ε hε).1.comp (cuspGibbsMeanChartPhaseContinuous geo.chart _)
  have hFneg : ∀ ε, 0 < ε →
      Continuous (fun z : EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1)) =>
        1 - h ε (cuspChartPhase geo.chart 0 z.1 (-Real.sqrt ε * P) z.2)) := fun ε hε =>
    continuous_const.sub
      ((hglob ε hε).1.comp (cuspGibbsMeanChartPhaseContinuous geo.chart _))
  have hpos := cuspGibbsMeanTendstoZero (N := d - 1) Y hYmeas D.potential hWcont Z hZ hZpos hint
    C ε₀ hε₀ htail'
    (fun ε z => h ε (cuspChartPhase geo.chart 0 z.1 (Real.sqrt ε * P) z.2)) hFpos
    (fun ε hε z => (hglob ε hε).2 _) (fun T hT => (hbranch P T hP hT).1)
  have hneg := cuspGibbsMeanTendstoZero (N := d - 1) Y hYmeas D.potential hWcont Z hZ hZpos hint
    C ε₀ hε₀ htail'
    (fun ε z => 1 - h ε (cuspChartPhase geo.chart 0 z.1 (-Real.sqrt ε * P) z.2)) hFneg
    (fun ε hε z => by
      have := (hglob ε hε).2 (cuspChartPhase geo.chart 0 z.1 (-Real.sqrt ε * P) z.2)
      constructor <;> linarith [this.1, this.2])
    (fun T hT => (hbranch P T hP hT).2)
  refine ⟨hZpos, hpos, ?_, hneg⟩
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hneg
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : 0 < ε := hε
  have hZ0 := hZpos ε hε0
  obtain ⟨hgint, hmass⟩ := cuspGibbsMeanProduct hε0 Y D.potential (hint ε hε0)
  rw [← hZ ε hε0] at hmass
  have hJint := cuspGibbsMeanIntegrable hε0 Y D.potential hWcont (hint ε hε0) _ (hFneg ε hε0)
    (fun z => by
      have := (hglob ε hε0).2 (cuspChartPhase geo.chart 0 z.1 (-Real.sqrt ε * P) z.2)
      constructor <;> linarith [this.1, this.2])
  have hsub : ∫ z in Y ×ˢ (univ : Set (EuclideanSpace ℝ (Fin (d - 1)))),
      h ε (cuspChartPhase geo.chart 0 z.1 (-Real.sqrt ε * P) z.2) *
        Real.exp (-D.energy z.1 z.2 / ε) =
      Z ε - ∫ z in Y ×ˢ (univ : Set (EuclideanSpace ℝ (Fin (d - 1)))),
        (1 - h ε (cuspChartPhase geo.chart 0 z.1 (-Real.sqrt ε * P) z.2)) *
          Real.exp (-D.energy z.1 z.2 / ε) := by
    change ∫ z in Y ×ˢ (univ : Set (EuclideanSpace ℝ (Fin (d - 1)))),
        h ε (cuspChartPhase geo.chart 0 z.1 (-Real.sqrt ε * P) z.2) *
          Real.exp (-(D.potential z.1 + ‖z.2‖ ^ 2 / 2) / ε) =
      Z ε - ∫ z in Y ×ˢ (univ : Set (EuclideanSpace ℝ (Fin (d - 1)))),
        (1 - h ε (cuspChartPhase geo.chart 0 z.1 (-Real.sqrt ε * P) z.2)) *
          Real.exp (-(D.potential z.1 + ‖z.2‖ ^ 2 / 2) / ε)
    rw [← hmass, ← integral_sub hgint hJint]
    congr 1
    ext z
    ring
  rw [hsub, sub_div, div_self hZ0.ne']
  rfl

end Cusp

end GKEK.Internal.Cusp

end
