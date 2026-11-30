/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Helper.Cusp.Defs
public import GeometricKineticEK.Helper.Assembly.EncC1LocalGraphs
public import GeometricKineticEK.Helper.Assembly.EncSurfaceMeasure
public import GeometricKineticEK.Frozen.Defs.cusp1dU

/-!
# Separating data for the one-dimensional cusp example
-/

@[expose] public section

open MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace GKEK.Internal.Examples.Cusp

private abbrev cusp1dSepDomain : Set (GKEK.Pos 1) :=
  {q : GKEK.Pos 1 | q.ofLp 0 < 0}

private theorem cusp1dSep_coord_single (q : GKEK.Pos 1) :
    EuclideanSpace.single 0 (q.ofLp 0) = q := by
  ext i
  fin_cases i
  simp

private theorem cusp1dSep_coord_zero_iff (q : GKEK.Pos 1) :
    q.ofLp 0 = 0 ↔ q = 0 := by
  constructor
  · intro h
    calc
      q = EuclideanSpace.single 0 (q.ofLp 0) := cusp1dSep_coord_single q |>.symm
      _ = 0 := by simp [h]
  · rintro rfl
    simp

private theorem cusp1dSep_frontier :
    frontier cusp1dSepDomain = ({0} : Set (GKEK.Pos 1)) := by
  let p : GKEK.Pos 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hp : Function.Surjective p := by
    intro x
    exact ⟨EuclideanSpace.single 0 x, by simp [p]⟩
  calc
    frontier cusp1dSepDomain = frontier (p ⁻¹' Iio (0 : ℝ)) := by rfl
    _ = p ⁻¹' frontier (Iio (0 : ℝ)) := p.frontier_preimage hp _
    _ = ({0} : Set (GKEK.Pos 1)) := by
      rw [frontier_Iio]
      ext q
      simp only [mem_preimage, mem_singleton_iff]
      constructor
      · intro h
        exact (cusp1dSep_coord_zero_iff q).mp (by simpa [p] using h)
      · rintro rfl
        simp [p]

private theorem cusp1dSep_closure_le :
    closure cusp1dSepDomain ⊆ {q : GKEK.Pos 1 | q.ofLp 0 ≤ 0} := by
  apply closure_minimal
  · intro q hq
    change q.ofLp 0 < 0 at hq
    exact le_of_lt hq
  · exact isClosed_Iic.preimage (EuclideanSpace.proj 0).continuous

private theorem cusp1dSep_chart_apply
    {hd : Module.finrank ℝ (GKEK.Pos 1) = (1 - 1) + 1}
    (geo : GKEK.Internal.Cusp.CuspGeometryData hd GKEK.cusp1dU)
    (hchart : ∀ s : ℝ,
      geo.chart.symm (WithLp.toLp 2 (s, (0 : EuclideanSpace ℝ (Fin 0)))) =
        EuclideanSpace.single 0 s)
    (q : GKEK.Pos 1) :
    geo.chart q = WithLp.toLp 2 (q.ofLp 0, (0 : EuclideanSpace ℝ (Fin 0))) := by
  rw [← cusp1dSep_coord_single q]
  have h := congrArg geo.chart (hchart (q.ofLp 0))
  simpa using h.symm

private theorem cusp1dSep_c1Domain
    {hd : Module.finrank ℝ (GKEK.Pos 1) = (1 - 1) + 1}
    (geo : GKEK.Internal.Cusp.CuspGeometryData hd GKEK.cusp1dU)
    (hchart : ∀ s : ℝ,
      geo.chart.symm (WithLp.toLp 2 (s, (0 : EuclideanSpace ℝ (Fin 0)))) =
        EuclideanSpace.single 0 s) :
    GKEK.IsC1Domain cusp1dSepDomain hd := by
  have hd0 : Module.finrank ℝ (GKEK.Pos 1) = 0 + 1 := hd
  have hchar :=
    (GKEK.Internal.Assembly.c1LocalGraphs (E := GKEK.Pos 1) (m := 0) hd0).2
      cusp1dSepDomain
  apply hchar.mpr
  refine ⟨isOpen_Iio.preimage (EuclideanSpace.proj 0).continuous, ?_⟩
  intro z hz
  have hz0 : z = 0 := by
    have : z ∈ ({0} : Set (GKEK.Pos 1)) := by simpa [cusp1dSep_frontier] using hz
    simpa using this
  subst z
  refine ⟨geo.chart, (fun _ : EuclideanSpace ℝ (Fin 0) => (0 : ℝ)),
    contDiff_const, Set.univ, by simp, ?_⟩
  left
  intro q _
  constructor
  · rw [cusp1dSep_chart_apply geo hchart q]
    simp [cusp1dSepDomain]
  · rw [cusp1dSep_frontier, cusp1dSep_chart_apply geo hchart q]
    simp [cusp1dSep_coord_zero_iff]

private theorem cusp1dSep_hypersurface
    {hd : Module.finrank ℝ (GKEK.Pos 1) = (1 - 1) + 1}
    (geo : GKEK.Internal.Cusp.CuspGeometryData hd GKEK.cusp1dU)
    (hchart : ∀ s : ℝ,
      geo.chart.symm (WithLp.toLp 2 (s, (0 : EuclideanSpace ℝ (Fin 0)))) =
        EuclideanSpace.single 0 s) :
    GKEK.IsC1Hypersurface ({0} : Set (GKEK.Pos 1)) hd := by
  constructor
  · exact isClosed_singleton
  · intro z hz
    have hz0 : z = 0 := by simpa using hz
    subst z
    refine ⟨geo.chart, (fun _ : EuclideanSpace ℝ (Fin 0) => (0 : ℝ)),
      contDiff_const, Set.univ, by simp, ?_⟩
    intro q _
    rw [cusp1dSep_chart_apply geo hchart q]
    simp [cusp1dSep_coord_zero_iff]

private noncomputable def cusp1dSepWeight (q : GKEK.Pos 1) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-GKEK.cusp1dU q / (1 : ℝ)))

private theorem cusp1dSep_area
    {hd : Module.finrank ℝ (GKEK.Pos 1) = (1 - 1) + 1}
    (geo : GKEK.Internal.Cusp.CuspGeometryData hd GKEK.cusp1dU)
    (hchart : ∀ s : ℝ,
      geo.chart.symm (WithLp.toLp 2 (s, (0 : EuclideanSpace ℝ (Fin 0)))) =
        EuclideanSpace.single 0 s) :
    (∫⁻ q in frontier cusp1dSepDomain, cusp1dSepWeight q ∂μHE[0]) < ∞ := by
  let φ : EuclideanSpace ℝ (Fin 0) → GKEK.Pos 1 := fun _ => 0
  have hS := cusp1dSep_hypersurface geo hchart
  have hU : Continuous GKEK.cusp1dU := by
    unfold GKEK.cusp1dU
    fun_prop
  have hweight : Measurable cusp1dSepWeight := by
    change Measurable
      (fun q : GKEK.Pos 1 => ENNReal.ofReal
        (Real.exp (-GKEK.cusp1dU q / (1 : ℝ))))
    apply ENNReal.measurable_ofReal.comp
    have hexp : Continuous
        (fun q : GKEK.Pos 1 => Real.exp (-GKEK.cusp1dU q / (1 : ℝ))) := by
      fun_prop
    exact hexp.measurable
  have hφ : ContDiffOn ℝ 1 φ Set.univ := by fun_prop
  have hφdiff : ∀ y ∈ Set.univ, DifferentiableAt ℝ φ y := by
    intro y _
    fun_prop
  have hφimm : ∀ y ∈ Set.univ, Function.Injective (fderiv ℝ φ y) := by
    intro y _ x x' _
    exact Subsingleton.elim x x'
  have hφinj : Set.InjOn φ Set.univ := by
    intro y _ y' _ _
    exact Subsingleton.elim y y'
  have hφS : φ '' Set.univ ⊆ ({0} : Set (GKEK.Pos 1)) := by
    rintro q ⟨y, _, rfl⟩
    simp [φ]
  have hformula :=
    (GKEK.Internal.Assembly.surfaceMeasure (d := 1)).1
      (m := 0) (E := GKEK.Pos 1) hd
      ({0} : Set (GKEK.Pos 1)) hS φ Set.univ isOpen_univ hφ hφdiff hφimm hφinj hφS
      Set.univ MeasurableSet.univ (by intro y hy; exact hy) cusp1dSepWeight hweight
  have hformula0 := hformula.2.2 rfl
  have himage : φ '' (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) =
      ({0} : Set (GKEK.Pos 1)) := by
    ext q
    simp [φ]
  have hparam : ∀ y : EuclideanSpace ℝ (Fin 0),
      cusp1dSepWeight (φ y) = ENNReal.ofReal (Real.exp (-1 : ℝ)) := by
    intro y
    have hy : y = 0 := Subsingleton.elim y 0
    subst y
    norm_num [φ, cusp1dSepWeight, GKEK.cusp1dU]
  have hvol : volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
    rw [volume_euclideanSpace_eq_dirac]
    simp
  have hfinite :
      (∫⁻ y in Set.univ, cusp1dSepWeight (φ y) ∂volume) < ∞ := by
    rw [show (fun y : EuclideanSpace ℝ (Fin 0) => cusp1dSepWeight (φ y)) =
      (fun _ => ENNReal.ofReal (Real.exp (-1 : ℝ))) by
        funext y
        exact hparam y]
    simp [hvol]
  calc
    (∫⁻ q in frontier cusp1dSepDomain, cusp1dSepWeight q ∂μHE[0]) =
        ∫⁻ q in φ '' Set.univ, cusp1dSepWeight q ∂μHE[0] := by
          rw [cusp1dSep_frontier, himage]
    _ = ∫⁻ y in Set.univ, cusp1dSepWeight (φ y) ∂volume := hformula0
    _ < ∞ := hfinite

/-! Section (sh:subsec:examples). -/
/-- Section (sh:subsec:examples): the one-dimensional cusp geometry admits the fixed half-line
separator and all of the source separation data. -/
theorem cusp1dSeparation
    {hd : Module.finrank ℝ (GKEK.Pos 1) = (1 - 1) + 1}
    (geo : GKEK.Internal.Cusp.CuspGeometryData hd GKEK.cusp1dU)
    (hgeo : geo.height = 1 ∧ geo.radius = 1 ∧
      geo.transverseDomain = ({0} : Set (EuclideanSpace ℝ (Fin 0))) ∧
      geo.unstable = (fun s : ℝ => 2 * |s|) ∧
      geo.transverse = (fun _ : EuclideanSpace ℝ (Fin 0) => 0) ∧
      geo.modulus = (fun t : ℝ => t ^ 2 / 4) ∧
      geo.compactRadius = 1 ∧ geo.saddleRadius = 1 / 2 ∧
      (∀ s : ℝ,
        geo.chart.symm (WithLp.toLp 2 (s, (0 : EuclideanSpace ℝ (Fin 0)))) =
          EuclideanSpace.single 0 s) ∧
      (∀ s ∈ Ioo (-1 : ℝ) 1, ∀ y ∈ geo.transverseDomain,
        GKEK.Internal.Cusp.cuspRemainder geo.chart GKEK.cusp1dU geo.height
          geo.unstable geo.transverse s y = s ^ 2)) :
    ∃ sep : GKEK.Internal.Cusp.CuspGeometrySeparation hd GKEK.cusp1dU
        (EuclideanSpace.single 0 (-1 : ℝ)) (EuclideanSpace.single 0 1),
      sep.chart = geo.chart ∧ sep.height = geo.height ∧ sep.radius = geo.radius ∧
      sep.transverseDomain = geo.transverseDomain ∧ sep.unstable = geo.unstable ∧
      sep.transverse = geo.transverse ∧ sep.modulus = geo.modulus ∧
      sep.compactRadius = geo.compactRadius ∧ sep.saddleRadius = geo.saddleRadius ∧
      sep.areaScale = 1 ∧ sep.separationGap = 1 ∧
      sep.separatingDomain =
        {q : GKEK.Pos 1 | WithLp.ofLp q 0 < (0 : ℝ)} ∧
      frontier sep.separatingDomain = ({0} : Set (GKEK.Pos 1)) := by
  rcases hgeo with
    ⟨hheight, hradius, hdomain, hunstable, htransverse, hmodulus, hcompactRadius,
      hsaddleRadius, hchart, _hremainder⟩
  let sep : GKEK.Internal.Cusp.CuspGeometrySeparation hd GKEK.cusp1dU
      (EuclideanSpace.single 0 (-1 : ℝ)) (EuclideanSpace.single 0 1) := {
    chart := geo.chart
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
    modulus_eighth := geo.modulus_eighth
    separationGap := 1
    separationGap_pos := by norm_num
    areaScale := 1
    areaScale_pos := by norm_num
    separatingDomain := cusp1dSepDomain
    qa_inside := by simp [cusp1dSepDomain]
    qb_outside := by
      intro h
      have hle := cusp1dSep_closure_le h
      norm_num [cusp1dSepDomain] at hle
    separating_c1 := cusp1dSep_c1Domain geo hchart
    separating_area := cusp1dSep_area geo hchart
    separator_patch := by
      have hleft : frontier cusp1dSepDomain ∩
          geo.chart.symm '' (WithLp.toLp 2 ''
            (Ioo (-geo.radius) geo.radius ×ˢ geo.transverseDomain)) =
            ({0} : Set (GKEK.Pos 1)) := by
        ext q
        constructor
        · intro h
          simpa [cusp1dSep_frontier] using h.1
        · intro hq
          have hq0 : q = 0 := by simpa using hq
          subst q
          constructor
          · simp [cusp1dSep_frontier]
          · refine ⟨WithLp.toLp 2 (0, (0 : EuclideanSpace ℝ (Fin 0))), ?_, ?_⟩
            · refine ⟨(0, (0 : EuclideanSpace ℝ (Fin 0))), ?_, rfl⟩
              simp [hradius, hdomain]
            · rw [hchart 0]
              simp
      have hright : geo.chart.symm '' (WithLp.toLp 2 ''
          ({0} ×ˢ geo.transverseDomain)) =
            ({0} : Set (GKEK.Pos 1)) := by
        ext q
        constructor
        · intro h
          rcases h with ⟨x, hx, rfl⟩
          rcases hx with ⟨w, hw, rfl⟩
          rcases w with ⟨s, y⟩
          simp only [mem_prod] at hw
          rcases hw with ⟨hs, hy⟩
          have hs0 : s = 0 := by simpa using hs
          have hy0 : y = 0 := by
            have hy' : y ∈ ({0} : Set (EuclideanSpace ℝ (Fin 0))) := by
              simpa [hdomain] using hy
            simpa using hy'
          subst s
          subst y
          rw [hchart 0]
          simp
        · intro hq
          have hq0 : q = 0 := by simpa using hq
          subst q
          refine ⟨WithLp.toLp 2 (0, (0 : EuclideanSpace ℝ (Fin 0))), ?_, ?_⟩
          · refine ⟨(0, (0 : EuclideanSpace ℝ (Fin 0))), ?_, rfl⟩
            simp [hdomain]
          · rw [hchart 0]
            simp
      calc
        frontier cusp1dSepDomain ∩ geo.chart.symm '' (WithLp.toLp 2 ''
            (Ioo (-geo.radius) geo.radius ×ˢ geo.transverseDomain)) = {0} := hleft
        _ = geo.chart.symm '' (WithLp.toLp 2 '' ({0} ×ˢ geo.transverseDomain)) := hright.symm
    negative_slab_inside := by
      intro q hq
      simp only [Set.mem_image] at hq
      rcases hq with ⟨x, hx, rfl⟩
      rcases hx with ⟨w, hw, rfl⟩
      rcases w with ⟨s, y⟩
      simp only [mem_prod] at hw
      rcases hw with ⟨hs, hy⟩
      have hy0 : y = 0 := by
        have hy' : y ∈ ({0} : Set (EuclideanSpace ℝ (Fin 0))) := by
          simpa [hdomain] using hy
        simpa using hy'
      have hs0 : s < 0 := hs.2
      subst y
      rw [hchart s]
      simpa [cusp1dSepDomain] using hs0
    away_from_saddle := by
      intro q hq
      have hzero : (0 : GKEK.Pos 1) ∈ geo.chart.symm '' (WithLp.toLp 2 ''
          ({0} ×ˢ {y : EuclideanSpace ℝ (Fin 0) |
            geo.transverse y < geo.saddleRadius})) := by
        refine ⟨WithLp.toLp 2 (0, (0 : EuclideanSpace ℝ (Fin 0))), ?_, ?_⟩
        · refine ⟨(0, (0 : EuclideanSpace ℝ (Fin 0))), ?_, rfl⟩
          simp [htransverse, hsaddleRadius]
        · rw [hchart 0]
          simp
      have hq0 : q = 0 := by simpa [cusp1dSep_frontier] using hq.1
      subst q
      exact False.elim (hq.2 hzero)
  }
  refine ⟨sep, ?_⟩
  simp [sep, cusp1dSep_frontier]

end GKEK.Internal.Examples.Cusp

end
