/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CgRemNeckReduction
public import GeometricKineticEK.Helper.Diffusive.CgLemFixedComparison
public import GeometricKineticEK.Helper.Std.StdRegularLevelSet
public import TauCeti.MeasureTheory.Function.AreaFormula.Graph
public import Mathlib.Geometry.Euclidean.Volume.Measure

/-! # Upper bound for the compact separating half level -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal

namespace GKEK.Internal.Diffusive

private theorem c1Hypersurface_compact_measure_lt_top
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} (S : Set E) (hm : Module.finrank ℝ E = m + 1)
    (hS : GKEK.IsC1Hypersurface S hm) (hcompact : IsCompact S) : μHE[m] S < ⊤ := by
  classical
  let K : Set E := S
  let I := {x : E // x ∈ K}
  have hlocal (x : I) :
      ∃ Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m, ∃ f : EuclideanSpace ℝ (Fin m) → ℝ,
        ContDiff ℝ 1 f ∧ ∃ V : Set E, V ∈ 𝓝 x.1 ∧
          ∀ y ∈ V, (y ∈ K ↔ (WithLp.ofLp (Ψ y)).1 = f (WithLp.ofLp (Ψ y)).2) := by
    exact hS.2 x.1 x.2
  choose Ψ f hfcont V hV hgraph using hlocal
  have hrad (x : I) : ∃ r : ℝ, 0 < r ∧ Metric.ball x.1 r ⊆ V x := by
    rcases Metric.mem_nhds_iff.mp (hV x) with ⟨r, hr, hball⟩
    exact ⟨r, hr, hball⟩
  choose r hr hball using hrad
  have hpatch (x : I) : μHE[m] (K ∩ Metric.ball x.1 (r x)) < ⊤ := by
    let c : EuclideanSpace ℝ (Fin m) := (WithLp.ofLp ((Ψ x) x.1)).2
    let D : EuclideanSpace ℝ (Fin m) → GKEK.Chart m := TauCeti.normalGraphEmbedding (f x)
    let ball : Set (EuclideanSpace ℝ (Fin m)) := Metric.closedBall c (r x)
    have hballCompact : IsCompact ball := by
      simpa [ball] using isCompact_closedBall c (r x)
    have hcontFderiv : Continuous (fderiv ℝ (f x)) :=
      (hfcont x).continuous_fderiv (by norm_num)
    have hdfCont : Continuous (fun w => ‖fderiv ℝ (f x) w‖) :=
      continuous_norm.comp hcontFderiv
    have hdfBound : BddAbove ((fun w => ‖fderiv ℝ (f x) w‖) '' ball) :=
      hballCompact.bddAbove_image hdfCont.continuousOn
    rcases hdfBound with ⟨C, hC⟩
    let C' : ℝ := max C 0
    have hC'nonneg : 0 ≤ C' := by dsimp [C']; exact le_max_right C 0
    let L : ℝ≥0 := ‖C'‖₊
    have hderivBound : ∀ w ∈ ball, ‖fderiv ℝ (f x) w‖₊ ≤ L := by
      intro w hw
      have hreal : ‖fderiv ℝ (f x) w‖ ≤ C' :=
        le_trans (hC ⟨w, hw, rfl⟩) (le_max_left C 0)
      apply NNReal.coe_le_coe.mp
      simpa [L, Real.norm_eq_abs, abs_of_nonneg hC'nonneg] using hreal
    have hdiff : ∀ w ∈ ball, DifferentiableAt ℝ (f x) w := by
      intro w hw
      exact (hfcont x).differentiable (by norm_num) |>.differentiableAt
    have hLipBall : LipschitzOnWith L (f x) ball :=
      (convex_closedBall c (r x)).lipschitzOnWith_of_nnNorm_fderiv_le
        hdiff hderivBound
    obtain ⟨fExt, hfExt, hfEq⟩ := hLipBall.extend_real
    have hgraphBound :
        μHE[m] (TauCeti.normalGraphEmbedding fExt '' ball) ≤
          (↑(L + 1) : ℝ≥0∞) ^ m * volume ball :=
      by simpa using hfExt.euclideanHausdorffMeasure_normalGraphEmbedding_image_le ball
    have hgraphFinite : μHE[m] (TauCeti.normalGraphEmbedding fExt '' ball) < ⊤ := by
      exact lt_of_le_of_lt hgraphBound
        (ENNReal.mul_lt_top (by simp) measure_closedBall_lt_top)
    have himageEq :
        μHE[m] ((Ψ x).symm '' (TauCeti.normalGraphEmbedding fExt '' ball)) =
          μHE[m] (TauCeti.normalGraphEmbedding fExt '' ball) := by
      exact ((Ψ x).symm.isometry).euclideanHausdorffMeasure_image _
    have hsubset : K ∩ Metric.ball x.1 (r x) ⊆
        (Ψ x).symm '' (TauCeti.normalGraphEmbedding fExt '' ball) := by
      rintro y ⟨hyK, hyball⟩
      have hyV : y ∈ V x := hball x (Metric.mem_ball.mp hyball)
      have hcoord := (hgraph x y hyV).mp hyK
      let w : EuclideanSpace ℝ (Fin m) := (WithLp.ofLp ((Ψ x) y)).2
      have hwball : w ∈ ball := by
        change dist w c ≤ r x
        have hproj := WithLp.dist_snd_le (p := 2) (x := (Ψ x) y) (y := (Ψ x) x.1)
        have hcoordDist : dist w c ≤ dist y x.1 := by
          calc
            dist w c = dist (WithLp.ofLp ((Ψ x) y)).2 (WithLp.ofLp ((Ψ x) x.1)).2 := rfl
            _ ≤ dist ((Ψ x) y) ((Ψ x) x.1) := by simpa using hproj
            _ = dist y x.1 := (Ψ x).isometry.dist_eq y x.1
        exact hcoordDist.trans (le_of_lt (Metric.mem_ball.mp hyball))
      have hpair : WithLp.ofLp (Ψ x y) = (f x w, w) := Prod.ext hcoord rfl
      have hΨy : (Ψ x) y = D w := by
        dsimp [D]
        rw [TauCeti.normalGraphEmbedding_apply]
        simpa using congrArg (WithLp.toLp 2) hpair
      have hfext : f x w = fExt w := hfEq hwball
      have hΨext : (Ψ x) y = TauCeti.normalGraphEmbedding fExt w := by
        rw [TauCeti.normalGraphEmbedding_apply]
        dsimp [D] at hΨy
        rw [TauCeti.normalGraphEmbedding_apply] at hΨy
        simpa [hfext] using hΨy
      refine ⟨TauCeti.normalGraphEmbedding fExt w, ?_, ?_⟩
      · exact ⟨w, hwball, rfl⟩
      · calc
          (Ψ x).symm (TauCeti.normalGraphEmbedding fExt w) = (Ψ x).symm ((Ψ x) y) :=
            congrArg (Ψ x).symm hΨext.symm
          _ = y := by simp
    have hpatchle :
        μHE[m] (K ∩ Metric.ball x.1 (r x)) ≤
          μHE[m] ((Ψ x).symm '' (TauCeti.normalGraphEmbedding fExt '' ball)) :=
      measure_mono hsubset
    exact lt_of_le_of_lt (hpatchle.trans_eq himageEq) hgraphFinite
  obtain ⟨t, hcover⟩ := hcompact.elim_finite_subcover
    (fun x : I => Metric.ball x.1 (r x)) (fun _ => Metric.isOpen_ball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr ⟨x, hx⟩)⟩)
  have hcover' : K ⊆ ⋃ x ∈ t, K ∩ Metric.ball x.1 (r x) := by
    intro y hy
    rcases mem_iUnion.mp (hcover hy) with ⟨x, hx⟩
    rcases mem_iUnion.mp hx with ⟨hxt, hxy⟩
    exact mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hxt, ⟨hy, hxy⟩⟩⟩
  have hsum : ∑ x ∈ t, μHE[m] (K ∩ Metric.ball x.1 (r x)) < ⊤ :=
    ENNReal.sum_lt_top.mpr fun x hx => hpatch x
  calc
    μHE[m] S = μHE[m] K := rfl
    _ ≤ μHE[m] (⋃ x ∈ t, K ∩ Metric.ball x.1 (r x)) := measure_mono hcover'
    _ ≤ ∑ x ∈ t, μHE[m] (K ∩ Metric.ball x.1 (r x)) := measure_biUnion_finset_le t _
    _ < ⊤ := hsum

private def halfLevelSectionMap {m : ℕ} (c : GKEK.Chart m)
    (y : EuclideanSpace ℝ (Fin m)) : GKEK.Chart m :=
  c + WithLp.toLp 2 (0, y)

private theorem halfLevelSectionMap_isometry {m : ℕ} (c : GKEK.Chart m) :
    Isometry (halfLevelSectionMap c) := by
  intro y y'
  simp [halfLevelSectionMap]

private theorem halfLevelSection_lintegral {m : ℕ} (c : GKEK.Chart m)
    (Y : Set (EuclideanSpace ℝ (Fin m))) (hY : MeasurableSet Y)
    (q : GKEK.Chart m → ℝ) (hq : Measurable q)
    (hqRange : ∀ x, x ∉ Set.range (halfLevelSectionMap c) → q x = 0)
    (hqY : ∀ y, y ∉ Y → q (halfLevelSectionMap c y) = 0) :
    ∫⁻ x, ENNReal.ofReal (q x) ∂μHE[m] =
      ∫⁻ y in Y, ENNReal.ofReal (q (halfLevelSectionMap c y)) ∂volume := by
  let F := halfLevelSectionMap c
  have hF : Isometry F := halfLevelSectionMap_isometry c
  have hFclosed : IsClosedEmbedding F := hF.isClosedEmbedding
  have hRangeMeas : MeasurableSet (Set.range F) := hFclosed.isClosed_range.measurableSet
  have hmap : Measure.map F (μHE[m] : Measure (EuclideanSpace ℝ (Fin m))) =
      (μHE[m] : Measure (GKEK.Chart m)).restrict (Set.range F) :=
    hF.map_euclideanHausdorffMeasure
  have hqSupport :
      (fun x => ENNReal.ofReal (q x)) =ᵐ[(μHE[m] : Measure (GKEK.Chart m))]
        (Set.range F).indicator (fun x => ENNReal.ofReal (q x)) := by
    filter_upwards with x
    by_cases hx : x ∈ Set.range F
    · simp [hx]
    · simp [hx, hqRange x hx]
  calc
    ∫⁻ x, ENNReal.ofReal (q x) ∂μHE[m] =
        ∫⁻ x, (Set.range F).indicator (fun x => ENNReal.ofReal (q x)) x ∂μHE[m] :=
      lintegral_congr_ae hqSupport
    _ = ∫⁻ x in Set.range F, ENNReal.ofReal (q x) ∂μHE[m] :=
      lintegral_indicator hRangeMeas _
    _ = ∫⁻ x, ENNReal.ofReal (q x) ∂(Measure.map F (μHE[m] : Measure _)) := by
      rw [hmap]
    _ = ∫⁻ y, ENNReal.ofReal (q (F y)) ∂μHE[m] :=
      lintegral_map (ENNReal.measurable_ofReal.comp hq) hF.continuous.measurable
    _ = ∫⁻ y in Y, ENNReal.ofReal (q (F y)) ∂μHE[m] := by
      have hqSupportY :
          (fun y => ENNReal.ofReal (q (F y))) =ᵐ[μHE[m]]
            Y.indicator (fun y => ENNReal.ofReal (q (F y))) := by
        filter_upwards with y
        by_cases hy : y ∈ Y
        · simp [hy]
        · rw [hqY y hy]
          simp [hy]
      rw [lintegral_congr_ae hqSupportY, lintegral_indicator hY]
    _ = ∫⁻ y in Y, ENNReal.ofReal (q (halfLevelSectionMap c y)) ∂volume := by
      simp only [F]
      rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]

private theorem expGap_div_pow_tendsto {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Tendsto (fun ε : ℝ => Real.exp (-c / ε) / ε ^ n)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hinv : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero
  have hscale : Tendsto (fun ε : ℝ => c * ε⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    hinv.const_mul_atTop hc
  have hbase := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp hscale
  have hEq : (fun ε : ℝ => Real.exp (-c / ε) / ε ^ n) =
      fun ε => (c ^ n)⁻¹ * ((c * ε⁻¹) ^ n * Real.exp (-(c * ε⁻¹))) := by
    funext ε
    field_simp [pow_ne_zero n hc.ne']
    ring
  rw [hEq]
  simpa [Function.comp_apply] using hbase.const_mul (c ^ n)⁻¹

private def halfLevelOmegaExtension (omegaMod : ℝ → ℝ) (r0 : ℝ) : ℝ → ℝ :=
  fun t => omegaMod (max 0 (min t r0))

private theorem halfLevelOmegaExtension_mono (omegaMod : ℝ → ℝ) (r0 : ℝ)
    (hr0 : 0 < r0) (hmono : MonotoneOn omegaMod (Icc 0 r0)) :
    Monotone (halfLevelOmegaExtension omegaMod r0) := by
  have hclip : Monotone (fun t : ℝ => max 0 (min t r0)) :=
    monotone_const.max (monotone_id.min monotone_const)
  intro a b hab
  apply hmono
  · constructor
    · exact le_max_left _ _
    · exact (max_le hr0.le (min_le_right _ _))
  · constructor
    · exact le_max_left _ _
    · exact (max_le hr0.le (min_le_right _ _))
  · exact hclip hab

private theorem halfLevelOmegaExtension_eq (omegaMod : ℝ → ℝ) (r0 t : ℝ)
    (ht : t ∈ Icc 0 r0) : halfLevelOmegaExtension omegaMod r0 t = omegaMod t := by
  simp [halfLevelOmegaExtension, max_eq_right_iff.mpr ht.1,
    min_eq_left_iff.mpr ht.2]

private theorem halfLevelProfileComparison {m : ℕ}
    (G : EuclideanSpace ℝ (Fin m) → ℝ) (omegaMod : ℝ → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin m))) (r0 rstar : ℝ)
    (hr0 : 0 < r0) (hrstar : 0 < rstar) (h4r : 4 * rstar < r0)
    (hGconv : ConvexOn ℝ Set.univ G) (hGnonneg : ∀ y, 0 ≤ G y)
    (hGzero : G 0 = 0) (hGBounded : Bornology.IsBounded {y | G y < r0})
    (hωmono : MonotoneOn omegaMod (Icc 0 r0))
    (hωbounds : ∀ t ∈ Icc 0 r0, 0 ≤ omegaMod t ∧ omegaMod t ≤ t / 8)
    (hωlimit : Tendsto (fun t : ℝ => omegaMod t / t) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hY : Y = {y | G y < rstar}) :
    ∃ c ε0 : ℝ, ∃ eta : ℝ → ℝ, 0 < c ∧ 0 < ε0 ∧
      Tendsto eta (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ∫ y in Y, Real.exp (-G y / ε)) ∧
      (∀ ε, 0 < ε → ε < ε0 → c * ε ^ m ≤
        ∫ y in Y, Real.exp (-G y / ε)) ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (∫ y in Y, Real.exp (-(G y - omegaMod (G y)) / ε)) ≤
          (∫ y in Y, Real.exp (-G y / ε)) * (1 + eta ε)) := by
  classical
  let K : Set (EuclideanSpace ℝ (Fin m)) := {y | G y < rstar}
  let V : Set (EuclideanSpace ℝ (Fin m)) := {y | G y < r0}
  let omegaBar : ℝ → ℝ := halfLevelOmegaExtension omegaMod r0
  let R : EuclideanSpace ℝ (Fin m) → ℝ := fun y => -omegaBar (G y)
  have hGcont : Continuous G := continuousOn_univ.mp (hGconv.continuousOn isOpen_univ)
  have hKopen : IsOpen K := by
    simpa [K] using isOpen_lt hGcont continuous_const
  have hVopen : IsOpen V := by
    simpa [V] using isOpen_lt hGcont continuous_const
  have hKbounded : Bornology.IsBounded K := by
    apply hGBounded.subset
    intro y hy
    change G y < rstar at hy
    exact lt_trans hy (by linarith [h4r])
  have hKconvex : Convex ℝ K := by
    simpa [K] using hGconv.quasiconvexOn.convex_lt rstar
  have hVconvex : Convex ℝ V := by
    simpa [V] using hGconv.quasiconvexOn.convex_lt r0
  have hKzero : (0 : EuclideanSpace ℝ (Fin m)) ∈ K := by
    change G 0 < rstar
    rw [hGzero]
    exact hrstar
  have hKclosure : closure K ⊆ V := by
    have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin m) | G y ≤ rstar} :=
      isClosed_le hGcont continuous_const
    have hsub : K ⊆ {y : EuclideanSpace ℝ (Fin m) | G y ≤ rstar} := by
      intro y hy
      change G y < rstar at hy
      exact le_of_lt hy
    have hcl : closure K ⊆ {y : EuclideanSpace ℝ (Fin m) | G y ≤ rstar} :=
      closure_minimal hsub hclosed
    intro y hy
    have hy' : G y ≤ rstar := hcl hy
    exact lt_of_le_of_lt hy' (by linarith [h4r])
  have hGV : ConvexOn ℝ V G := hGconv.subset (Set.subset_univ V) hVconvex
  have hGnonnegV : ∀ y ∈ V, 0 ≤ G y := fun y _ => hGnonneg y
  have hGzero' : G 0 = 0 := hGzero
  have hωbarMono : Monotone omegaBar :=
    halfLevelOmegaExtension_mono omegaMod r0 hr0 hωmono
  have hωbarMeas : Measurable omegaBar := hωbarMono.measurable
  have hRmeas : AEStronglyMeasurable R (volume.restrict K) := by
    have hmeas : Measurable R := by
      dsimp [R]
      exact hωbarMeas.comp hGcont.measurable |>.neg
    exact hmeas.aestronglyMeasurable
  have hRbound : ∀ y ∈ K, |R y| ≤ G y / 8 := by
    intro y hy
    change G y < rstar at hy
    have hy0 : 0 ≤ G y := hGnonneg y
    have hyr0 : G y ∈ Icc 0 r0 := ⟨hy0, le_of_lt (lt_trans hy (by linarith [h4r]))⟩
    have hω := hωbounds (G y) hyr0
    have heq : omegaBar (G y) = omegaMod (G y) := by
      simpa [omegaBar] using halfLevelOmegaExtension_eq omegaMod r0 (G y) hyr0
    change |-omegaBar (G y)| ≤ G y / 8
    rw [heq, abs_neg, abs_of_nonneg hω.1]
    exact hω.2
  have hωzero : omegaMod 0 = 0 := by
    have hI : (0 : ℝ) ∈ Icc 0 r0 := by
      constructor
      · norm_num
      · linarith [hr0]
    have h := hωbounds 0 hI
    linarith
  have hRsmall : ∀ δ, 0 < δ → ∃ tδ, 0 < tδ ∧
      ∀ y ∈ K, G y ≤ tδ → |R y| ≤ δ * G y := by
    intro δ hδ
    have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), omegaMod t / t < δ :=
      (tendsto_order.1 hωlimit).2 δ hδ
    obtain ⟨u, hu, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
    refine ⟨u / 2, div_pos hu (by norm_num), ?_⟩
    intro y hy hybound
    have hy0 : 0 ≤ G y := hGnonneg y
    have hyr0 : G y ∈ Icc 0 r0 := ⟨hy0, le_of_lt (lt_trans hy (by linarith [h4r]))⟩
    by_cases hyzero : G y = 0
    · change |-omegaBar (G y)| ≤ δ * G y
      have heq : omegaBar (G y) = omegaMod (G y) := by
        simpa [omegaBar] using halfLevelOmegaExtension_eq omegaMod r0 (G y) hyr0
      rw [heq, hyzero, hωzero]
      simp
    · have hypos : 0 < G y := lt_of_le_of_ne hy0 (Ne.symm hyzero)
      have hyu : G y < u := by linarith [hybound, hu]
      have hratio : omegaMod (G y) / G y < δ := hIoo ⟨hypos, hyu⟩
      have hω := hωbounds (G y) hyr0
      have heq : omegaBar (G y) = omegaMod (G y) := by
        simpa [omegaBar] using halfLevelOmegaExtension_eq omegaMod r0 (G y) hyr0
      have habs : |-omegaBar (G y)| = omegaMod (G y) := by
        rw [heq, abs_neg, abs_of_nonneg hω.1]
      rw [habs]
      exact ((div_lt_iff₀ hypos).1 hratio).le
  obtain ⟨c, ε0, hc, hε0, hmass, hfixed⟩ :=
    GKEK.Internal.Diffusive.fixedComparison K V hKopen hKbounded hKconvex hKzero
      hVopen hKclosure hVconvex G hGV hGnonnegV hGzero'
  let Z : ℝ → ℝ := fun ε => ∫ y in K, Real.exp (-G y / ε)
  let θ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ := fun ε y => Real.exp (-R y / ε)
  let err : ℝ → ℝ := fun ε =>
    (∫ y in K, |θ ε y - 1| * Real.exp (-G y / ε)) / Z ε +
      (∫ y in K, (θ ε y + (θ ε y)⁻¹ - 2) * Real.exp (-G y / ε)) / Z ε
  have hfixed' := hfixed R hRmeas hRbound hRsmall
  have hresult : (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Z ε) ∧
      Tendsto err (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Z, θ, err] using hfixed'
  let eta : ℝ → ℝ := fun ε => |err ε|
  have heta : Tendsto eta (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [eta] using hresult.2.abs
  refine ⟨c, ε0, eta, hc, hε0, heta, ?_, ?_, ?_⟩
  · simpa [Z, K, hY] using hresult.1
  · intro ε hε hε0'
    simpa [Z, K, hY] using hmass ε hε hε0'
  · filter_upwards [self_mem_nhdsWithin, hresult.1] with ε hε hZpos
    have hbaseMeas : Measurable (fun y : EuclideanSpace ℝ (Fin m) => Real.exp (-G y / ε)) := by
      exact (Real.continuous_exp.comp (hGcont.neg.div_const ε)).measurable
    have hthetaMeas : Measurable (θ ε) := by
      have hm : Measurable (fun y : EuclideanSpace ℝ (Fin m) => omegaBar (G y) / ε) :=
        (hωbarMeas.comp hGcont.measurable).div_const ε
      have hmeas : Measurable (fun y : EuclideanSpace ℝ (Fin m) =>
          Real.exp (omegaBar (G y) / ε)) := by
        convert Real.continuous_exp.measurable.comp hm using 1; ext y; rfl
      simpa [θ, R] using hmeas
    have habsMeas : Measurable (fun y => |θ ε y - 1| * Real.exp (-G y / ε)) :=
      (continuous_abs.measurable.comp (hthetaMeas.sub measurable_const)).mul hbaseMeas
    have hpertMeas : Measurable (fun y => θ ε y * Real.exp (-G y / ε)) :=
      hthetaMeas.mul hbaseMeas
    have hKfinite : volume K < ⊤ := hKbounded.measure_lt_top
    have hbaseInt :
        IntegrableOn (fun y : EuclideanSpace ℝ (Fin m) => Real.exp (-G y / ε)) K volume := by
      apply IntegrableOn.of_bound hKfinite.lt_top hbaseMeas.aestronglyMeasurable 1
      filter_upwards [ae_restrict_mem hKopen.measurableSet] with y hy
      have harg : -G y / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hGnonneg y]) hε.le
      simpa [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using Real.exp_le_one_iff.mpr harg
    have hpertInt :
        IntegrableOn (fun y : EuclideanSpace ℝ (Fin m) => θ ε y * Real.exp (-G y / ε))
          K volume := by
      apply IntegrableOn.of_bound hKfinite.lt_top hpertMeas.aestronglyMeasurable 1
      filter_upwards [ae_restrict_mem hKopen.measurableSet] with y hy
      have hy0 : 0 ≤ G y := hGnonneg y
      have hyr0 : G y ∈ Icc 0 r0 := ⟨hy0, le_of_lt (lt_trans hy (by linarith [h4r]))⟩
      have hω := hωbounds (G y) hyr0
      have heq : omegaBar (G y) = omegaMod (G y) := by
        simpa [omegaBar] using halfLevelOmegaExtension_eq omegaMod r0 (G y) hyr0
      have harg : (omegaBar (G y) - G y) / ε ≤ 0 := by
        rw [heq]
        apply div_nonpos_of_nonpos_of_nonneg _ hε.le
        nlinarith [hω.2, hy0]
      have hval' : Real.exp (omegaBar (G y) / ε) * Real.exp (-G y / ε) ≤ 1 := by
        rw [← Real.exp_add]
        apply Real.exp_le_one_iff.mpr
        convert harg using 1; ring
      have hval : θ ε y * Real.exp (-G y / ε) ≤ 1 := by
        simpa [θ, R] using hval'
      have hnorm : ‖θ ε y * Real.exp (-G y / ε)‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
        exact hval
      exact hnorm
    have habsInt :
        IntegrableOn (fun y : EuclideanSpace ℝ (Fin m) =>
          |θ ε y - 1| * Real.exp (-G y / ε)) K volume := by
      apply IntegrableOn.of_bound hKfinite.lt_top habsMeas.aestronglyMeasurable 2
      filter_upwards [ae_restrict_mem hKopen.measurableSet] with y hy
      have hbase : Real.exp (-G y / ε) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [hGnonneg y]) hε.le
      have htheta' : Real.exp (omegaBar (G y) / ε) * Real.exp (-G y / ε) ≤ 1 := by
        have hy0 : 0 ≤ G y := hGnonneg y
        have hyr0 : G y ∈ Icc 0 r0 := ⟨hy0, le_of_lt (lt_trans hy (by linarith [h4r]))⟩
        have hω := hωbounds (G y) hyr0
        have heq : omegaBar (G y) = omegaMod (G y) := by
          simpa [omegaBar] using halfLevelOmegaExtension_eq omegaMod r0 (G y) hyr0
        have harg : (omegaBar (G y) - G y) / ε ≤ 0 := by
          rw [heq]
          apply div_nonpos_of_nonpos_of_nonneg _ hε.le
          nlinarith [hω.2, hy0]
        rw [← Real.exp_add]
        apply Real.exp_le_one_iff.mpr
        convert harg using 1; ring
      have htheta : θ ε y * Real.exp (-G y / ε) ≤ 1 := by
        simpa [θ, R] using htheta'
      have hthetaNonneg : 0 ≤ θ ε y := Real.exp_nonneg _
      have habs : |θ ε y - 1| ≤ θ ε y + 1 := by
        rw [abs_le]
        constructor <;> nlinarith
      have hbound : |θ ε y - 1| * Real.exp (-G y / ε) ≤ 2 := by
        calc
          _ ≤ (θ ε y + 1) * Real.exp (-G y / ε) :=
            mul_le_mul_of_nonneg_right habs (Real.exp_nonneg _)
          _ = θ ε y * Real.exp (-G y / ε) + Real.exp (-G y / ε) := by ring
          _ ≤ 2 := by linarith
      have hnorm : ‖|θ ε y - 1| * Real.exp (-G y / ε)‖ ≤ 2 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))]
        exact hbound
      exact hnorm
    have hE1nonneg : 0 ≤ ∫ y in K, |θ ε y - 1| * Real.exp (-G y / ε) :=
      integral_nonneg fun y => mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)
    have hthetaPos : ∀ y, 0 < θ ε y := fun y => Real.exp_pos _
    have hE2point : ∀ y, 0 ≤ (θ ε y + (θ ε y)⁻¹ - 2) * Real.exp (-G y / ε) := by
      intro y
      have htheta' := hthetaPos y
      have hiden : θ ε y + (θ ε y)⁻¹ - 2 = (θ ε y - 1) ^ 2 / θ ε y := by
        field_simp [ne_of_gt htheta']
        ring
      rw [hiden]
      positivity
    have hE2nonneg : 0 ≤ ∫ y in K, (θ ε y + (θ ε y)⁻¹ - 2) * Real.exp (-G y / ε) :=
      integral_nonneg hE2point
    have herrnonneg : 0 ≤ err ε := by
      dsimp [err, Z]
      apply add_nonneg <;> apply div_nonneg
      · exact hE1nonneg
      · exact hZpos.le
      · exact hE2nonneg
      · exact hZpos.le
    have hEtaErr : err ε ≤ eta ε := le_abs_self _
    have hpoint : ∀ y,
        θ ε y * Real.exp (-G y / ε) ≤
          Real.exp (-G y / ε) + |θ ε y - 1| * Real.exp (-G y / ε) := by
      intro y
      have hbase : 0 ≤ Real.exp (-G y / ε) := Real.exp_nonneg _
      have htheta' : θ ε y ≤ 1 + |θ ε y - 1| := by
        have := le_abs_self (θ ε y - 1)
        linarith
      calc
        _ ≤ (1 + |θ ε y - 1|) * Real.exp (-G y / ε) := mul_le_mul_of_nonneg_right htheta' hbase
        _ = _ := by ring
    have hJmono := integral_mono hpertInt (hbaseInt.add habsInt) hpoint
    have hsplitInt := integral_add hbaseInt habsInt
    have hE1 := hE1nonneg
    have hmul :
        (∫ y in K, |θ ε y - 1| * Real.exp (-G y / ε)) =
          ((∫ y in K, |θ ε y - 1| * Real.exp (-G y / ε)) / Z ε) * Z ε := by
      field_simp [ne_of_gt hZpos]
    have hE2ratio : 0 ≤
        (∫ y in K, (θ ε y + (θ ε y)⁻¹ - 2) * Real.exp (-G y / ε)) / Z ε :=
      div_nonneg hE2nonneg hZpos.le
    have hratio :
        (∫ y in K, |θ ε y - 1| * Real.exp (-G y / ε)) / Z ε ≤ eta ε := by
      have hsum := hEtaErr
      dsimp [err] at hsum
      linarith [hE2ratio]
    have hJbound :
        (∫ y in K, θ ε y * Real.exp (-G y / ε)) ≤ Z ε * (1 + eta ε) := by
      calc
        _ ≤ Z ε + ∫ y in K, |θ ε y - 1| * Real.exp (-G y / ε) := by
          exact hJmono.trans_eq (by simpa [Z] using hsplitInt)
        _ = Z ε +
            ((∫ y in K, |θ ε y - 1| * Real.exp (-G y / ε)) / Z ε) * Z ε := by
          exact congrArg (fun x : ℝ => Z ε + x) hmul
        _ ≤ Z ε + eta ε * Z ε := by
          nlinarith [mul_le_mul_of_nonneg_right hratio hZpos.le]
        _ = Z ε * (1 + eta ε) := by ring
    have hJrewrite :
        (∫ y in K, θ ε y * Real.exp (-G y / ε)) =
          ∫ y in K, Real.exp (-(G y - omegaMod (G y)) / ε) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hKopen.measurableSet] with y hy
      have hy0 : 0 ≤ G y := hGnonneg y
      have hyr0 : G y ∈ Icc 0 r0 := ⟨hy0, le_of_lt (lt_trans hy (by linarith [h4r]))⟩
      have heq : omegaBar (G y) = omegaMod (G y) := by
        simpa [omegaBar] using halfLevelOmegaExtension_eq omegaMod r0 (G y) hyr0
      have hEq : Real.exp (omegaBar (G y) / ε) * Real.exp (-G y / ε) =
          Real.exp (-(G y - omegaMod (G y)) / ε) := by
        rw [← Real.exp_add, heq]
        congr 1
        ring
      simpa [θ, R] using hEq
    rw [hJrewrite] at hJbound
    simpa [K, hY] using hJbound

private theorem globalHalfLevelSeparator
    {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ)
    (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (_omegaMod : ℝ → ℝ)
    (I : Set ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (N A B : Set (GKEK.Phase d))
    (phi₀ : ℝ → ℝ)
    (scMinus scPlus rstar Hstar : ℝ)
    (hAccess : GKEK.Internal.Diffusive.AccessGeometry U z P g G rstar Hstar
      I Y N A B phi₀ scMinus scPlus)
    : ∃ ζ : GKEK.Phase d → ℝ,
        HasCompactSupport ζ ∧ ContDiffOn ℝ 2 ζ Set.univ ∧
        (∀ x, ζ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ A, ζ x = 1) ∧ (∀ x ∈ B, ζ x = 0) ∧
        (∀ s ∈ I, ∀ y ∈ Y, ζ (z + P (WithLp.toLp 2 (s, y))) = phi₀ s) ∧
        tsupport (gradient ζ) \ N ⊆ {x | Hstar + rstar / 4 ≤ GKEK.ham U x} ∧
        (∀ x, ζ x = 1 / 2 → fderiv ℝ ζ x ≠ 0) ∧
        ∃ S : Set (GKEK.Phase d), S = {x | ζ x = 1 / 2} ∧
          S ∈ GKEK.phaseCuts hd A B := by
  classical
  rcases hAccess with ⟨tMinus, sMinus, sPlus, tPlus, hr, hHstar,
    htMinus, hsMinus, hsPlus, hI, hIprofile, hYprofile, hIcentral, hN,
    hphiCont, hphiRange, hphiLeft, hphiRight, hphiStrict, hphi0, hphiDeriv,
    htermDisj, htermEnergy, Ψ, Ψinv, O, V, ζ, hOAOB, hOopen, hVopen,
    hboxOpen, hMapsTo, hMapsToInv, hInvLeft, hInvRight, hΨcont, hΨinvCont,
    hΨbridge, hfaceA, hfaceB, haccessMinus, haccessPlus, hζcompact, hζC2,
    hζrange, hζbridge, hζgradient, hζregular⟩
  rcases hOAOB with ⟨OA, OB, hOAopen, hOBopen, hAOA, hBOB, hOAOB,
    hζOA, hζOB⟩
  have hζC1 : ContDiff ℝ 1 ζ := by
    have h := contDiffOn_univ.mp hζC2
    exact h.of_le (by norm_num)
  have hSurf : GKEK.IsC1Hypersurface {x | ζ x = (1 / 2 : ℝ)} hd :=
    GKEK.Internal.Std.regularLevelSet hd ζ (1 / 2) hζC1 hζregular
  refine ⟨ζ, hζcompact, hζC2, hζrange, ?_, ?_, hζbridge, hζgradient, hζregular,
    {x | ζ x = 1 / 2}, rfl, ?_⟩
  · intro x hx
    have hxOA : x ∈ OA := hAOA hx
    rw [hζOA x hxOA]
  · intro x hx
    have hxOB : x ∈ OB := hBOB hx
    rw [hζOB x hxOB]
  · change GKEK.IsC1Hypersurface {x | ζ x = (1 / 2 : ℝ)} hd ∧
      Disjoint {x | ζ x = (1 / 2 : ℝ)} (A ∪ B) ∧
      ∀ σ : ℝ → GKEK.Phase d, AbsolutelyContinuousOnInterval σ 0 1 → σ 0 ∈ A → σ 1 ∈ B →
        ∃ t ∈ Icc (0 : ℝ) 1, σ t ∈ {x | ζ x = (1 / 2 : ℝ)}
    refine ⟨hSurf, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro x hxS hxAB
      change ζ x = 1 / 2 at hxS
      rcases hxAB with hxA | hxB
      · have := hζOA x (hAOA hxA)
        rw [hxS] at this
        norm_num at this
      · have := hζOB x (hBOB hxB)
        rw [hxS] at this
        norm_num at this
    · intro σ hσ hσA hσB
      have hcont : ContinuousOn σ (Icc (0 : ℝ) 1) := by
        simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hσ.continuousOn
      have hζσ : ContinuousOn (fun t => ζ (σ t)) (Icc (0 : ℝ) 1) :=
        (hζC1.continuous.continuousOn).comp hcont (by intro t ht; exact Set.mem_univ _)
      have hleft : ζ (σ 0) = 1 := hζOA (σ 0) (hAOA hσA)
      have hright : ζ (σ 1) = 0 := hζOB (σ 1) (hBOB hσB)
      have hhalf : (1 / 2 : ℝ) ∈ Icc (ζ (σ 1)) (ζ (σ 0)) := by
        rw [hleft, hright]
        norm_num
      obtain ⟨t, ht, hval⟩ := (intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hζσ) hhalf
      refine ⟨t, ht, ?_⟩
      simpa [hleft, hright] using hval

/-- The half level upper step in the proof of Proposition (cg:prop:global-geometry). The compact
regular half level has weighted area bounded by the transverse profile mass, with the exterior
contribution absorbed by its fixed polynomial lower bound. -/
theorem globalHalfLevelUpper {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ) (I : Set ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (N A B : Set (GKEK.Phase d)) (phi₀ : ℝ → ℝ)
    (scMinus scPlus rstar Hstar : ℝ)
    (hAccess : GKEK.Internal.Diffusive.AccessGeometry U z P g G rstar Hstar
      I Y N A B phi₀ scMinus scPlus)
    (hProfiles : ∃ r0, 0 < r0 ∧ ConvexOn ℝ Set.univ g ∧
      ConvexOn ℝ Set.univ G ∧ (∀ s, 0 ≤ g s) ∧ (∀ y, 0 ≤ G y) ∧
      g 0 = 0 ∧ G 0 = 0 ∧ Bornology.IsBounded {s | g s < r0} ∧
      Bornology.IsBounded {y | G y < r0} ∧ 4 * rstar < r0 ∧
      MonotoneOn omegaMod (Set.Icc (0 : ℝ) r0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) r0, 0 ≤ omegaMod t ∧ omegaMod t ≤ t / 8) ∧
      Tendsto (fun t => omegaMod t / t) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hSplit : ∀ s y, s ∈ I → y ∈ Y →
      |GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hstar - g s + G y)| ≤
        omegaMod (g s) + omegaMod (G y)) :
    ∃ ζ : GKEK.Phase d → ℝ,
      HasCompactSupport ζ ∧ ContDiffOn ℝ 2 ζ Set.univ ∧
      (∀ x, ζ x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x ∈ A, ζ x = 1) ∧
      (∀ x ∈ B, ζ x = 0) ∧
      (∀ s ∈ I, ∀ y ∈ Y, ζ (z + P (WithLp.toLp 2 (s, y))) = phi₀ s) ∧
      tsupport (gradient ζ) \ N ⊆ {x | Hstar + rstar / 4 ≤ GKEK.ham U x} ∧
      (∀ x, ζ x = 1 / 2 → fderiv ℝ ζ x ≠ 0) ∧
      ∃ ρ : ℝ → ℝ, Tendsto ρ (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        ∃ S : Set (GKEK.Phase d), S = {x | ζ x = 1 / 2} ∧
          S ∈ GKEK.phaseCuts hd A B ∧
          ∀ᶠ ε in 𝓝[>] (0 : ℝ),
            ∫⁻ y in P.symm '' S,
                ENNReal.ofReal (Real.exp (-GKEK.ham U (P y) / ε)) ∂μHE[2 * d - 1] ≤
              ENNReal.ofReal (GKEK.Internal.Diffusive.transverseProfileIntegral G Y ε *
                Real.exp (-Hstar / ε) * (1 + ρ ε)) := by
  classical
  rcases hProfiles with ⟨r0, hr0, hgconv, hGconv, hgnonneg, hGnonneg, hgzero,
    hGzero, hgbounded, hGBounded, h4r, hωmono, hωbounds, hωlimit⟩
  obtain ⟨ζ, hζcompact, hζC2, hζrange, hζA, hζB, hζbridge, hζgradient,
    hζregular, S, hSeq, hScut⟩ :=
    globalHalfLevelSeparator hd U z P g G omegaMod I Y N A B phi₀ scMinus scPlus
      rstar Hstar hAccess
  rcases hAccess with ⟨tMinus, sMinus, sPlus, tPlus, hrstar, hHstar,
    htMinus, hsMinus, hsPlus, hI, hIprofile, hYprofile, hIcentral, hN,
    hphiCont, hphiRange, hphiLeft, hphiRight, hphiStrict, hphi0, hphiDeriv,
    htermDisj, htermEnergy, Ψ, Ψinv, O, V, ζAccess, hOAOB, hOopen, hVopen,
    hboxOpen, hMapsTo, hMapsToInv, hInvLeft, hInvRight, hΨcont, hΨinvCont,
    hΨbridge, hfaceA, hfaceB, haccessMinus, haccessPlus, hζAccessCompact,
    hζAccessC2, hζAccessRange, hζAccessBridge, hζAccessGradient,
    hζAccessRegular⟩
  let m : ℕ := 2 * d - 1
  let c : GKEK.Chart m := P.symm z
  let F : EuclideanSpace ℝ (Fin m) → GKEK.Chart m := halfLevelSectionMap c
  let levelSet : Set (GKEK.Phase d) := {x | ζ x = 1 / 2}
  let chartLevel : Set (GKEK.Chart m) := P.symm '' S
  have hIzero : (0 : ℝ) ∈ I := by
    rw [hIprofile]
    change g 0 < 4 * rstar
    rw [hgzero]
    linarith [hrstar]
  have hzeroCentral : (0 : ℝ) ∈ Ioo scMinus scPlus := by
    rw [← hIcentral]
    change g 0 < rstar / 8
    rw [hgzero]
    positivity
  have hHalfUnique : ∀ s ∈ I, phi₀ s = 1 / 2 → s = 0 := by
    intro s hs hhalf
    have hleft : scMinus < s := by
      by_contra hnot
      have hval := hphiLeft s (le_of_not_gt hnot)
      linarith [hhalf]
    have hright : s < scPlus := by
      by_contra hnot
      have hval := hphiRight s (le_of_not_gt hnot)
      linarith [hhalf]
    have hsCentral : s ∈ Ioo scMinus scPlus := ⟨hleft, hright⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h0s | hs0
    · have hval := hphiStrict hsCentral hzeroCentral h0s
      linarith [hphi0]
    · have hval := hphiStrict hzeroCentral hsCentral hs0
      linarith [hphi0]
  have hNtoSection : ∀ x, ζ x = 1 / 2 → x ∈ N → P.symm x ∈ F '' Y := by
    intro x hxlevel hxN
    have hxN' : x ∈ (fun c : GKEK.Chart m => z + P c) ''
        ((WithLp.toLp 2) '' (I ×ˢ Y)) := by
      simpa [hN] using hxN
    rcases (Set.mem_image _ _ _).mp hxN' with ⟨c0, hc0, hxEq⟩
    rcases (Set.mem_image _ _ _).mp hc0 with ⟨p, hp, hcEq⟩
    rcases p with ⟨s, y⟩
    have hsI : s ∈ I := hp.1
    have hyY : y ∈ Y := hp.2
    have hphiHalf : phi₀ s = 1 / 2 := by
      have hxlevel' : ζ (z + P (WithLp.toLp 2 (s, y))) = 1 / 2 := by
        simpa [hxEq, hcEq] using hxlevel
      rw [← hζbridge s hsI y hyY]
      exact hxlevel'
    have hs0 : s = 0 := hHalfUnique s hsI hphiHalf
    subst s
    refine ⟨y, hyY, ?_⟩
    rw [hxEq.symm, hcEq.symm]
    simp [F, halfLevelSectionMap, c]
  have hζcont : Continuous ζ := (contDiffOn_univ.mp hζC2).continuous
  have hlevelClosed : IsClosed S := by
    rw [hSeq]
    exact isClosed_eq hζcont continuous_const
  have hlevelSub : S ⊆ tsupport ζ := by
    rw [hSeq]
    intro x hx
    have hx' : ζ x = 1 / 2 := hx
    have hxnonzero : ζ x ≠ 0 := by rw [hx']; norm_num
    exact subset_tsupport ζ (Function.mem_support.mpr hxnonzero)
  have htscompact : IsCompact (tsupport ζ) := hζcompact
  have hScompact : IsCompact S := htscompact.of_isClosed_subset hlevelClosed hlevelSub
  have hSurf : GKEK.IsC1Hypersurface S hd := by
    rw [hSeq]
    exact GKEK.Internal.Std.regularLevelSet hd ζ (1 / 2)
      ((contDiffOn_univ.mp hζC2).of_le (by norm_num)) hζregular
  have hSarea : μHE[m] S < ⊤ := c1Hypersurface_compact_measure_lt_top S hd hSurf hScompact
  have hPLip : LipschitzWith ‖P.symm.toContinuousLinearMap‖₊
      (P.symm : GKEK.Phase d → GKEK.Chart m) :=
    ContinuousLinearMap.lipschitzWith P.symm.toContinuousLinearMap
  have hPLipOn : LipschitzOnWith ‖P.symm.toContinuousLinearMap‖₊
      (P.symm : GKEK.Phase d → GKEK.Chart m) S := hPLip.lipschitzOnWith
  have hchartAreaLe :
      μHE[m] chartLevel ≤ ‖P.symm.toContinuousLinearMap‖₊ ^ m * μHE[m] S :=
    hPLipOn.euclideanHausdorffMeasure_image_le m
  have hchartArea : μHE[m] chartLevel < ⊤ := by
    exact lt_of_le_of_lt hchartAreaLe (ENNReal.mul_lt_top (by simp) hSarea)
  have hchartMeas : MeasurableSet chartLevel := hScompact.image P.symm.continuous |>.measurableSet
  have hYopen : IsOpen Y := by
    have hGcont : Continuous G := continuousOn_univ.mp (hGconv.continuousOn isOpen_univ)
    rw [hYprofile]
    exact hGcont.isOpen_preimage _ isOpen_Iio
  obtain ⟨cf, ε0, eta, hcf, hε0, heta, hZevent, hZlower, hJevent⟩ :=
    halfLevelProfileComparison G omegaMod Y r0 rstar hr0 hrstar h4r hGconv
      hGnonneg hGzero hGBounded hωmono hωbounds hωlimit hYprofile
  let M : ℝ := (μHE[m] chartLevel).toReal
  have hMnonneg : 0 ≤ M := by
    exact ENNReal.toReal_nonneg
  have hμchart : μHE[m] chartLevel = ENNReal.ofReal M := by
    dsimp [M]
    rw [ENNReal.ofReal_toReal hchartArea.ne]
  let kappa : ℝ → ℝ := fun ε => M / cf * Real.exp (-rstar / (4 * ε)) / ε ^ m
  let rho : ℝ → ℝ := fun ε => eta ε + kappa ε
  have hkappa : Tendsto kappa (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have htail := expGap_div_pow_tendsto (by positivity : 0 < rstar / 4) m
    have htail' : Tendsto
        (fun ε : ℝ => Real.exp (-rstar / (4 * ε)) / ε ^ m)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      apply htail.congr'
      filter_upwards with ε
      have heq : rstar / (4 * ε) = (rstar / 4) / ε := by rw [div_div]
      simp only [neg_div, heq]
    have hκeq : kappa = fun ε => (M / cf) *
        (Real.exp (-rstar / (4 * ε)) / ε ^ m) := by
      funext ε
      dsimp [kappa]
      ring
    rw [hκeq]
    simpa using htail'.const_mul (M / cf)
  have hrho : Tendsto rho (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [rho] using heta.add hkappa
  have hωzero : omegaMod 0 = 0 := by
    have hI : (0 : ℝ) ∈ Icc 0 r0 := by
      constructor
      · norm_num
      · linarith [hr0]
    have h := hωbounds 0 hI
    linarith
  have hlevelEqOnTube : ∀ x, x ∈ S → x ∈ N → P.symm x ∈ F '' Y := by
    intro x hx hxN
    have hxlevel : ζ x = 1 / 2 := by
      rw [hSeq] at hx
      exact hx
    exact hNtoSection x hxlevel hxN
  have hSectionMeas : MeasurableEmbedding F :=
    (halfLevelSectionMap_isometry c).isClosedEmbedding.measurableEmbedding
  have hYmeas : MeasurableSet Y := hYopen.measurableSet
  have hSectionImageMeas : MeasurableSet (F '' Y) :=
    hSectionMeas.measurableSet_image.mpr hYmeas
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < ε0 := by
    have hsmall' : ∀ᶠ ε in 𝓝 (0 : ℝ), ε < ε0 := Iio_mem_nhds hε0
    exact hsmall'.filter_mono nhdsWithin_le_nhds
  have hEstimate : ∀ ε, 0 < ε → ε < ε0 →
      (∫ y in Y, Real.exp (-(G y - omegaMod (G y)) / ε)) ≤
        (∫ y in Y, Real.exp (-G y / ε)) * (1 + eta ε) →
      (∫⁻ v in chartLevel,
        ENNReal.ofReal (Real.exp (-GKEK.ham U (P v) / ε)) ∂μHE[m]) ≤
      ENNReal.ofReal (GKEK.Internal.Diffusive.transverseProfileIntegral G Y ε *
        Real.exp (-Hstar / ε) * (1 + rho ε)) := by
    intro ε hε hεsmall hJbound
    let omegaBar : ℝ → ℝ := halfLevelOmegaExtension omegaMod r0
    let C : ℝ := Real.exp (-Hstar / ε)
    let D : ℝ := Real.exp (-(Hstar + rstar / 4) / ε)
    let profile : EuclideanSpace ℝ (Fin m) → ℝ :=
      fun y => Real.exp (-(G y - omegaBar (G y)) / ε)
    let Z : ℝ := ∫ y in Y, Real.exp (-G y / ε)
    let J : ℝ := ∫ y in Y, profile y
    let q : GKEK.Chart m → ℝ := fun v =>
      if v ∈ F '' Y then
        C * Real.exp (-(G (WithLp.ofLp (v - c)).2 -
          omegaBar (G (WithLp.ofLp (v - c)).2)) / ε)
      else 0
    have hCpos : 0 < C := by positivity
    have hDpos : 0 < D := by positivity
    have hωbarMono : Monotone omegaBar :=
      halfLevelOmegaExtension_mono omegaMod r0 hr0 hωmono
    have hωbarMeas : Measurable omegaBar := hωbarMono.measurable
    have hGcont : Continuous G := continuousOn_univ.mp (hGconv.continuousOn isOpen_univ)
    have hcoordCont : Continuous
        (fun v : GKEK.Chart m => (WithLp.ofLp (v - c)).2) := by fun_prop
    have hqValueMeas : Measurable (fun v : GKEK.Chart m =>
        C * Real.exp (-(G (WithLp.ofLp (v - c)).2 -
          omegaBar (G (WithLp.ofLp (v - c)).2)) / ε)) := by
      have harg : Measurable (fun v : GKEK.Chart m =>
          -(G (WithLp.ofLp (v - c)).2 -
            omegaBar (G (WithLp.ofLp (v - c)).2)) / ε) := by fun_prop
      exact measurable_const.mul (Real.continuous_exp.measurable.comp harg)
    have hqMeas : Measurable q := by
      dsimp [q]
      exact Measurable.ite hSectionImageMeas hqValueMeas measurable_const
    have hqRange : ∀ v, v ∉ Set.range F → q v = 0 := by
      intro v hv
      by_cases hvImage : v ∈ F '' Y
      · rcases (Set.mem_image F Y v).mp hvImage with ⟨y, hy, rfl⟩
        exact (hv ⟨y, rfl⟩).elim
      · simp only [q, ite_eq_right hvImage]
    have hqY : ∀ y, y ∉ Y → q (F y) = 0 := by
      intro y hy
      have hnot : F y ∉ F '' Y := by
        rintro ⟨y', hy', hEq⟩
        have hEq' : y' = y := (halfLevelSectionMap_isometry c).injective hEq
        exact hy (hEq' ▸ hy')
      simp only [q, ite_eq_right hnot]
    have hqOn : ∀ y ∈ Y, q (F y) = C * profile y := by
      intro y hy
      have hImage : F y ∈ F '' Y := ⟨y, hy, rfl⟩
      have hy0 : 0 ≤ G y := hGnonneg y
      have hylt : G y < rstar := by rw [hYprofile] at hy; exact hy
      have hyr0 : G y ∈ Icc 0 r0 := ⟨hy0, le_of_lt (lt_trans hylt (by linarith [h4r]))⟩
      have heq : omegaBar (G y) = omegaMod (G y) := by
        simpa [omegaBar] using halfLevelOmegaExtension_eq omegaMod r0 (G y) hyr0
      have hcoord : (WithLp.ofLp (F y - c)).2 = y := by
        simp [F, halfLevelSectionMap, c]
      rw [show q (F y) = C * Real.exp (-(G y - omegaBar (G y)) / ε) by
        simp only [q, ite_eq_left hImage]
        rw [hcoord]]
    have hYbounded : Bornology.IsBounded Y := by
      apply hGBounded.subset
      intro y hy
      rw [hYprofile] at hy
      change G y < rstar at hy
      exact lt_trans hy (by linarith [h4r])
    have hprofileMeas : Measurable profile := by
      have hωG : Measurable (fun y : EuclideanSpace ℝ (Fin m) => omegaBar (G y)) :=
        hωbarMeas.comp hGcont.measurable
      have harg : Measurable (fun y : EuclideanSpace ℝ (Fin m) =>
          -(G y - omegaBar (G y)) / ε) := by fun_prop
      exact Real.continuous_exp.measurable.comp harg
    have hprofileBound : ∀ y ∈ Y, ‖profile y‖ ≤ 1 := by
      intro y hy
      have hy0 : 0 ≤ G y := hGnonneg y
      have hylt : G y < rstar := by rw [hYprofile] at hy; exact hy
      have hyr0 : G y ∈ Icc 0 r0 := ⟨hy0, le_of_lt (lt_trans hylt (by linarith [h4r]))⟩
      have hω := hωbounds (G y) hyr0
      have heq : omegaBar (G y) = omegaMod (G y) := by
        simpa [omegaBar] using halfLevelOmegaExtension_eq omegaMod r0 (G y) hyr0
      have harg : -(G y - omegaMod (G y)) / ε ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg _ hε.le
        nlinarith [hω.2, hy0]
      have harg' : -(G y - omegaBar (G y)) / ε ≤ 0 := by simpa [heq] using harg
      have hval := Real.exp_le_one_iff.mpr harg'
      simpa [profile, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using hval
    have hYfinite : volume Y < ⊤ := hYbounded.measure_lt_top
    have hprofileInt : IntegrableOn profile Y volume := by
      apply IntegrableOn.of_bound hYfinite.lt_top hprofileMeas.aestronglyMeasurable 1
      filter_upwards [ae_restrict_mem hYmeas] with y hy
      exact hprofileBound y hy
    have hqFmeas : Measurable (fun y : EuclideanSpace ℝ (Fin m) => q (F y)) :=
      hqMeas.comp (halfLevelSectionMap_isometry c).continuous.measurable
    have hqFint : IntegrableOn (fun y : EuclideanSpace ℝ (Fin m) => q (F y)) Y volume := by
      apply IntegrableOn.of_bound hYfinite.lt_top hqFmeas.aestronglyMeasurable C
      filter_upwards [ae_restrict_mem hYmeas] with y hy
      rw [hqOn y hy]
      have hbound := hprofileBound y hy
      have hprofileNonneg : 0 ≤ profile y := by positivity
      have hprofileLe : profile y ≤ 1 := by
        have := hprofileBound y hy
        simpa [Real.norm_eq_abs, abs_of_nonneg hprofileNonneg] using this
      have hnorm : ‖C * profile y‖ ≤ C := by
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos hCpos,
          Real.norm_eq_abs, abs_of_nonneg hprofileNonneg]
        nlinarith
      exact hnorm
    have hqFnonneg : 0 ≤ᵐ[volume.restrict Y] fun y => q (F y) := by
      filter_upwards [ae_restrict_mem hYmeas] with y hy
      rw [hqOn y hy]
      positivity
    have hQreal : (∫ y in Y, q (F y)) = C * J := by
      calc
        (∫ y in Y, q (F y)) = ∫ y in Y, C * profile y := by
          apply setIntegral_congr_ae hYmeas
          filter_upwards with y hy
          exact hqOn y hy
        _ = C * J := by simp [J, integral_const_mul]
    have hQenn :
        ∫⁻ y in Y, ENNReal.ofReal (q (F y)) ∂volume = ENNReal.ofReal (C * J) := by
      calc
        ∫⁻ y in Y, ENNReal.ofReal (q (F y)) ∂volume =
            ENNReal.ofReal (∫ y in Y, q (F y)) :=
          (ofReal_integral_eq_lintegral_ofReal hqFint hqFnonneg).symm
        _ = ENNReal.ofReal (C * J) := by rw [hQreal]
    have hQintegral :
        ∫⁻ v, ENNReal.ofReal (q v) ∂μHE[m] = ENNReal.ofReal (C * J) := by
      rw [halfLevelSection_lintegral c Y hYmeas q hqMeas hqRange hqY]
      exact hQenn
    have hZnonneg : 0 ≤ Z := integral_nonneg fun y => Real.exp_nonneg _
    have hJnonneg : 0 ≤ J := integral_nonneg fun y => Real.exp_nonneg _
    have hRealMajorant : ∀ v ∈ chartLevel,
        Real.exp (-GKEK.ham U (P v) / ε) ≤ q v + D := by
      intro v hv
      rcases (Set.mem_image P.symm S v).mp hv with ⟨x, hxS, hxEq⟩
      have hPx : P v = x := by
        calc
          P v = P (P.symm x) := congrArg P hxEq.symm
          _ = x := by simp
      have hxlevel : ζ x = 1 / 2 := by
        rw [hSeq] at hxS
        exact hxS
      by_cases hvSection : v ∈ F '' Y
      · rcases (Set.mem_image F Y v).mp hvSection with ⟨y, hy, hvEq⟩
        have hxTube : x = z + P (WithLp.toLp 2 (0, y)) := by
          calc
            x = P v := hPx.symm
            _ = P (F y) := congrArg P hvEq.symm
            _ = z + P (WithLp.toLp 2 (0, y)) := by simp [F, halfLevelSectionMap, c]
        have hsplit0 := hSplit 0 y hIzero hy
        have hlow := (abs_le.mp hsplit0).1
        rw [hgzero, hωzero] at hlow
        have hham : Hstar + G y - omegaMod (G y) ≤ GKEK.ham U x := by
          rw [hxTube]
          linarith
        have hy0 : 0 ≤ G y := hGnonneg y
        have hylt : G y < rstar := by rw [hYprofile] at hy; exact hy
        have hyr0 : G y ∈ Icc 0 r0 := ⟨hy0, le_of_lt (lt_trans hylt (by linarith [h4r]))⟩
        have heq : omegaBar (G y) = omegaMod (G y) := by
          simpa [omegaBar] using halfLevelOmegaExtension_eq omegaMod r0 (G y) hyr0
        have hqv : q v = C * profile y := by
          rw [← hvEq]
          rw [hqOn y hy]
        have hExp : Real.exp (-GKEK.ham U x / ε) ≤ C * profile y := by
          have harg : -GKEK.ham U x ≤ -(Hstar + G y - omegaMod (G y)) := by linarith
          have harg' := div_le_div_of_nonneg_right harg hε.le
          calc
            Real.exp (-GKEK.ham U x / ε) ≤
                Real.exp (-(Hstar + G y - omegaMod (G y)) / ε) := Real.exp_le_exp.mpr harg'
            _ = C * profile y := by
              dsimp [C, profile]
              rw [heq, ← Real.exp_add]
              congr 1
              field_simp [ne_of_gt hε]
              ring
        have hExpV : Real.exp (-GKEK.ham U (P v) / ε) ≤ C * profile y := by
          simpa only [← hPx] using hExp
        rw [hqv]
        linarith [hExpV, le_of_lt hDpos]
      · have hxnotN : x ∉ N := by
          intro hxN
          have hv' := hlevelEqOnTube x hxS hxN
          rw [hxEq] at hv'
          exact hvSection hv'
        have hgrad : gradient ζ x ≠ 0 := by
          intro hzero
          have hdual := congrArg (InnerProductSpace.toDual ℝ (GKEK.Phase d)) hzero
          have hfd : fderiv ℝ ζ x = 0 := by simpa using hdual
          exact (hζregular x hxlevel) hfd
        have hgradSupport : x ∈ tsupport (gradient ζ) :=
          subset_tsupport (gradient ζ) (Function.mem_support.mpr hgrad)
        have hgap := hζgradient ⟨hgradSupport, hxnotN⟩
        change Hstar + rstar / 4 ≤ GKEK.ham U x at hgap
        have harg : -GKEK.ham U x ≤ -(Hstar + rstar / 4) := by linarith [hgap]
        have harg' := div_le_div_of_nonneg_right harg hε.le
        have hExp : Real.exp (-GKEK.ham U x / ε) ≤ D := by
          exact Real.exp_le_exp.mpr (by simpa [D] using harg')
        have hqzero : q v = 0 := by simp only [q, ite_eq_right hvSection]
        rw [hPx, hqzero]
        linarith [hExp, le_of_lt hDpos]
    have hPointAE :
        (fun v => ENNReal.ofReal (Real.exp (-GKEK.ham U (P v) / ε))) ≤ᵐ[
          (μHE[m] : Measure (GKEK.Chart m)).restrict chartLevel]
        (fun v => ENNReal.ofReal (q v + D)) := by
      filter_upwards [ae_restrict_mem hchartMeas] with v hv
      exact ENNReal.ofReal_le_ofReal (hRealMajorant v hv)
    have hqNonneg : ∀ v, 0 ≤ q v := by
      intro v
      by_cases hv : v ∈ F '' Y
      · simp only [q, ite_eq_left hv]
        positivity
      · simp only [q, ite_eq_right hv]
        norm_num
    have hSumQ :
        ∫⁻ v in chartLevel, ENNReal.ofReal (q v + D) ∂μHE[m] =
          (∫⁻ v in chartLevel, ENNReal.ofReal (q v) ∂μHE[m]) +
            ∫⁻ v in chartLevel, ENNReal.ofReal D ∂μHE[m] := by
      calc
        ∫⁻ v in chartLevel, ENNReal.ofReal (q v + D) ∂μHE[m] =
            ∫⁻ v in chartLevel, ENNReal.ofReal (q v) + ENNReal.ofReal D ∂μHE[m] := by
          apply lintegral_congr
          intro v
          exact ENNReal.ofReal_add (hqNonneg v) hDpos.le
        _ = (∫⁻ v in chartLevel, ENNReal.ofReal (q v) ∂μHE[m]) +
              ∫⁻ v in chartLevel, ENNReal.ofReal D ∂μHE[m] := by
          exact lintegral_add_left (ENNReal.measurable_ofReal.comp hqMeas) _
    have hQsubset :
        ∫⁻ v in chartLevel, ENNReal.ofReal (q v) ∂μHE[m] ≤
          ∫⁻ v, ENNReal.ofReal (q v) ∂μHE[m] := by
      rw [← lintegral_indicator hchartMeas]
      apply lintegral_mono
      intro v
      by_cases hv : v ∈ chartLevel <;> simp [hv]
    have hConst :
        ∫⁻ v in chartLevel, ENNReal.ofReal D ∂μHE[m] =
          ENNReal.ofReal D * μHE[m] chartLevel := by
      simp [lintegral_const]
    have hIntBound :
        (∫⁻ v in chartLevel,
          ENNReal.ofReal (Real.exp (-GKEK.ham U (P v) / ε)) ∂μHE[m]) ≤
          ENNReal.ofReal (C * J + D * M) := by
      calc
        _ ≤ ∫⁻ v in chartLevel, ENNReal.ofReal (q v + D) ∂μHE[m] :=
          lintegral_mono_ae hPointAE
        _ = (∫⁻ v in chartLevel, ENNReal.ofReal (q v) ∂μHE[m]) +
              ∫⁻ v in chartLevel, ENNReal.ofReal D ∂μHE[m] := hSumQ
        _ ≤ (∫⁻ v, ENNReal.ofReal (q v) ∂μHE[m]) +
              ENNReal.ofReal D * μHE[m] chartLevel := add_le_add hQsubset (le_of_eq hConst)
        _ = ENNReal.ofReal (C * J) + ENNReal.ofReal D * ENNReal.ofReal M := by
          rw [hQintegral, hμchart]
        _ = ENNReal.ofReal (C * J + D * M) := by
          rw [ENNReal.ofReal_add (mul_nonneg hCpos.le hJnonneg)
            (mul_nonneg hDpos.le hMnonneg), ENNReal.ofReal_mul hDpos.le]
    have hZ : Z = GKEK.Internal.Diffusive.transverseProfileIntegral G Y ε := rfl
    have hJraw : J = ∫ y in Y, Real.exp (-(G y - omegaMod (G y)) / ε) := by
      dsimp [J]
      apply setIntegral_congr_ae hYmeas
      filter_upwards with y hy
      have hy0 : 0 ≤ G y := hGnonneg y
      have hylt : G y < rstar := by rw [hYprofile] at hy; exact hy
      have hyr0 : G y ∈ Icc 0 r0 := ⟨hy0, le_of_lt (lt_trans hylt (by linarith [h4r]))⟩
      have heq : omegaBar (G y) = omegaMod (G y) := by
        simpa [omegaBar] using halfLevelOmegaExtension_eq omegaMod r0 (G y) hyr0
      simp [profile, heq]
    have hJ : J ≤ Z * (1 + eta ε) := by
      rw [hJraw]
      exact hJbound
    have hmass := hZlower ε hε hεsmall
    have hpow : 0 < ε ^ m := pow_pos hε m
    have hden : 0 < cf * ε ^ m := mul_pos hcf hpow
    have hfrac : 1 ≤ Z / (cf * ε ^ m) := by
      apply (le_div_iff₀ hden).2
      simpa [Z, m] using hmass
    have hMfrac : M ≤ M * (Z / (cf * ε ^ m)) := by
      calc
        M = M * 1 := by ring
        _ ≤ M * (Z / (cf * ε ^ m)) := mul_le_mul_of_nonneg_left hfrac hMnonneg
    have hgapExp : D = C * Real.exp (-rstar / (4 * ε)) := by
      change Real.exp (-(Hstar + rstar / 4) / ε) =
        Real.exp (-Hstar / ε) * Real.exp (-rstar / (4 * ε))
      rw [← Real.exp_add]
      congr 1
      field_simp [ne_of_gt hε]
      ring
    have hOuter : M * D ≤ C * Z * kappa ε := by
      rw [hgapExp]
      have hfac : 0 < C * Real.exp (-rstar / (4 * ε)) :=
        mul_pos hCpos (Real.exp_pos _)
      calc
        M * (C * Real.exp (-rstar / (4 * ε))) ≤
            (M * (Z / (cf * ε ^ m))) * (C * Real.exp (-rstar / (4 * ε))) :=
          mul_le_mul_of_nonneg_right hMfrac hfac.le
        _ = C * Z * kappa ε := by
          dsimp [kappa]
          field_simp [ne_of_gt hcf, ne_of_gt hε]
    have hInner : C * J ≤ C * Z * (1 + eta ε) := by
      calc
        C * J ≤ C * (Z * (1 + eta ε)) := mul_le_mul_of_nonneg_left hJ hCpos.le
        _ = C * Z * (1 + eta ε) := by ring
    have hTotal : C * J + D * M ≤ C * Z * (1 + rho ε) := by
      have hOuter' : D * M ≤ C * Z * kappa ε := by
        calc
          D * M = M * D := mul_comm _ _
          _ ≤ C * Z * kappa ε := hOuter
      calc
        C * J + D * M ≤ C * Z * (1 + eta ε) + C * Z * kappa ε :=
          add_le_add hInner hOuter'
        _ = C * Z * (1 + rho ε) := by dsimp [rho]; ring
    have hIntFinal :
        (∫⁻ v in chartLevel,
          ENNReal.ofReal (Real.exp (-GKEK.ham U (P v) / ε)) ∂μHE[m]) ≤
          ENNReal.ofReal (C * Z * (1 + rho ε)) := by
      exact hIntBound.trans (ENNReal.ofReal_le_ofReal hTotal)
    have hprod : C * Z * (1 + rho ε) =
        GKEK.Internal.Diffusive.transverseProfileIntegral G Y ε *
          Real.exp (-Hstar / ε) * (1 + rho ε) := by
      dsimp [Z, C, GKEK.Internal.Diffusive.transverseProfileIntegral]
      ring
    calc
      _ ≤ ENNReal.ofReal (C * Z * (1 + rho ε)) := hIntFinal
      _ = ENNReal.ofReal (GKEK.Internal.Diffusive.transverseProfileIntegral G Y ε *
            Real.exp (-Hstar / ε) * (1 + rho ε)) := congrArg ENNReal.ofReal hprod
  refine ⟨ζ, hζcompact, hζC2, hζrange, hζA, hζB, hζbridge, hζgradient,
    hζregular, rho, hrho, S, hSeq, hScut, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hsmall, hJevent] with ε hε hεsmall hJ
  exact hEstimate ε hε hεsmall hJ

end GKEK.Internal.Diffusive

end
