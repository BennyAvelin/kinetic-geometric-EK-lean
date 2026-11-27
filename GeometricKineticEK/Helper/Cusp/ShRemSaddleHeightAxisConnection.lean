/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs
public import GeometricKineticEK.Helper.Cusp.ShRemSaddleHeightSublevelSides
public import GeometricKineticEK.Helper.Standing.AssmStandingHamiltonianSublevels
public import GeometricKineticEK.Helper.Wells.LemSublevelAccess

/-! # Axis connection at the cusp saddle height -/

@[expose] public noncomputable section

open Set Topology
open scoped unitInterval

namespace GKEK.Internal.Cusp

private def cuspChartPosition {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {qa qb : GKEK.Pos d}
    (geo : CuspGeometrySeparation hd U qa qb)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin (d - 1))) : GKEK.Pos d :=
  geo.chart.symm (WithLp.toLp 2 (s, y))

private theorem cuspChartPosition_injective {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {qa qb : GKEK.Pos d}
    (geo : CuspGeometrySeparation hd U qa qb) :
    Function.Injective (fun s : ℝ => cuspChartPosition geo s 0) := by
  intro s t hst
  have hchart := congrArg geo.chart hst
  have hcoords := congrArg (WithLp.ofLp : Chart (d - 1) → ℝ × EuclideanSpace ℝ (Fin (d - 1))) hchart
  simpa [cuspChartPosition] using congrArg Prod.fst hcoords

private theorem cuspAxisLocalMinimum {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {qa qb : GKEK.Pos d}
    (geo : CuspGeometrySeparation hd U qa qb) {a b : ℝ}
    (hzero : ∀ s ∈ Ioo a b, geo.unstable s = 0)
    (hinterval : ∀ s ∈ Ioo a b, s ∈ Ioo (-geo.radius) geo.radius)
    (s : ℝ) (hs : s ∈ Ioo a b) :
    IsLocalMin U (cuspChartPosition geo s 0) := by
  have hGcontinuousOn : ContinuousOn geo.transverse (interior Set.univ) :=
    geo.transverse_convex.continuousOn_interior
  have hGcontinuous : Continuous geo.transverse := by
    rw [interior_univ] at hGcontinuousOn
    exact continuousOn_univ.mp hGcontinuousOn
  let coord : GKEK.Pos d → ℝ × EuclideanSpace ℝ (Fin (d - 1)) := fun q =>
    WithLp.ofLp (geo.chart q)
  have hcoord : Continuous coord := by
    change Continuous (fun q : GKEK.Pos d => WithLp.ofLp (geo.chart q))
    exact (WithLp.prod_continuous_ofLp 2 ℝ _).comp geo.chart.continuous
  let V : Set (GKEK.Pos d) := coord ⁻¹'
    (Ioo a b ×ˢ (geo.transverseDomain ∩ {y | geo.transverse y < geo.saddleRadius}))
  have hVopen : IsOpen V := by
    exact (isOpen_Ioo.prod (geo.transverseDomain_open.inter
      (isOpen_lt hGcontinuous continuous_const))).preimage hcoord
  have hVmem : cuspChartPosition geo s 0 ∈ V := by
    change WithLp.ofLp (geo.chart (cuspChartPosition geo s 0)) ∈
      Ioo a b ×ˢ (geo.transverseDomain ∩ {y | geo.transverse y < geo.saddleRadius})
    simp [cuspChartPosition, hs, geo.zero_mem_transverseDomain, geo.transverse_zero,
      geo.saddleRadius_pos]
  have hVnhds : V ∈ 𝓝 (cuspChartPosition geo s 0) := hVopen.mem_nhds hVmem
  apply IsMinOn.isLocalMin (s := V) ?_ hVnhds
  intro q hq
  dsimp [V, coord] at hq
  let r : ℝ := (WithLp.ofLp (geo.chart q)).1
  let y : EuclideanSpace ℝ (Fin (d - 1)) := (WithLp.ofLp (geo.chart q)).2
  rcases hq with ⟨hr, hyDomain, hyBound⟩
  have hqcoord : q = cuspChartPosition geo r y := by
    apply geo.chart.injective
    change geo.chart q = geo.chart (geo.chart.symm (WithLp.toLp 2 (r, y)))
    rw [geo.chart.apply_symm_apply]
  have hsplit0 := geo.split s (hinterval s hs) 0 geo.zero_mem_transverseDomain
  have hvalue0 : U (cuspChartPosition geo s 0) = geo.height := by
    have hbound : |U (cuspChartPosition geo s 0) - geo.height| ≤ 0 := by
      simpa [cuspChartPosition, hzero s hs, geo.transverse_zero, geo.modulus_zero] using hsplit0
    have h := abs_le.mp hbound
    linarith
  have hsplit := geo.split r (hinterval r hr) y hyDomain
  have hsplit' :
      |U (cuspChartPosition geo r y) - (geo.height + geo.transverse y)| ≤
        geo.modulus (geo.transverse y) := by
    simpa [cuspChartPosition, hzero r hr, geo.transverse_zero,
      geo.modulus_zero] using hsplit
  have hyNonneg := geo.transverse_nonneg y
  have hyIcc : geo.transverse y ∈ Icc 0 geo.saddleRadius :=
    ⟨hyNonneg, le_of_lt hyBound⟩
  have hmod := geo.modulus_eighth (geo.transverse y) hyIcc
  have hlower : geo.height ≤ U (cuspChartPosition geo r y) := by
    have h := (abs_le.mp hsplit').1
    nlinarith
  rw [hqcoord, hvalue0]
  exact hlower

private theorem cuspConvexZeroOnSegment {f : ℝ → ℝ}
    (hconvex : ConvexOn ℝ Set.univ f) (hnonneg : ∀ s, 0 ≤ f s)
    (hzero : f 0 = 0) {s t : ℝ} (hszero : f s = 0) (hs : s ≠ 0)
    (hratio : 0 ≤ t / s ∧ t / s ≤ 1) : f t = 0 := by
  have hconv : f ((t / s) • s + (1 - t / s) • (0 : ℝ)) ≤
      (t / s) • f s + (1 - t / s) • f 0 := by
    exact hconvex.2 (by simp : s ∈ Set.univ) (by simp : (0 : ℝ) ∈ Set.univ)
      hratio.1 (by linarith) (by ring)
  have harg : (t / s) • s + (1 - t / s) • (0 : ℝ) = t := by
    simp only [smul_eq_mul, mul_zero, add_zero]
    field_simp [hs]
  rw [harg] at hconv
  have hle : f t ≤ 0 := by simpa [hszero, hzero] using hconv
  exact le_antisymm hle (hnonneg t)

private theorem cuspUnstablePositive {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {qa qb : GKEK.Pos d}
    (geo : CuspGeometrySeparation hd U qa qb)
    (hstand : GKEK.Standing U qa qb) :
    ∀ s ∈ Ioo (-geo.radius) geo.radius, s ≠ 0 → 0 < geo.unstable s := by
  intro s hs hsnz
  have hgs : 0 < geo.unstable s := by
    by_contra hnot
    have hgs0 : geo.unstable s = 0 := le_antisymm (le_of_not_gt hnot)
      (geo.unstable_nonneg s)
    let a := min 0 s
    let b := max 0 s
    have hab : a < b := by
      dsimp [a, b]
      rcases lt_or_gt_of_ne hsnz with hneg | hpos
      · have hmin : min 0 s = s := min_eq_right hneg.le
        have hmax : max 0 s = 0 := max_eq_left hneg.le
        simpa [a, b, hmin, hmax] using hneg
      · have hmin : min 0 s = 0 := min_eq_left hpos.le
        have hmax : max 0 s = s := max_eq_right hpos.le
        simpa [a, b, hmin, hmax] using hpos
    have hzero : ∀ t ∈ Ioo a b, geo.unstable t = 0 := by
      intro t ht
      have hratio : 0 ≤ t / s ∧ t / s ≤ 1 := by
        rcases lt_or_gt_of_ne hsnz with hneg | hpos
        · have hmin : min 0 s = s := min_eq_right hneg.le
          have hmax : max 0 s = 0 := max_eq_left hneg.le
          have ht' : s < t ∧ t < 0 := by simpa [a, b, hmin, hmax] using ht
          have hratioNonneg : 0 ≤ t / s := by
            simpa only [neg_div_neg_eq] using
              (div_nonneg (by linarith : 0 ≤ -t) (by linarith : 0 ≤ -s))
          exact ⟨hratioNonneg,
            (div_le_one_of_neg hneg).2 (le_of_lt ht'.1)⟩
        · have hmin : min 0 s = 0 := min_eq_left hpos.le
          have hmax : max 0 s = s := max_eq_right hpos.le
          have ht' : 0 < t ∧ t < s := by simpa [a, b, hmin, hmax] using ht
          exact ⟨div_nonneg (le_of_lt ht'.1) hpos.le,
            (div_le_one hpos).2 (le_of_lt ht'.2)⟩
      exact cuspConvexZeroOnSegment geo.unstable_convex geo.unstable_nonneg
        geo.unstable_zero hgs0 hsnz hratio
    have hinterval : ∀ t ∈ Ioo a b, t ∈ Ioo (-geo.radius) geo.radius := by
      intro t ht
      rcases lt_or_gt_of_ne hsnz with hneg | hpos
      · have hmin : min 0 s = s := min_eq_right hneg.le
        have hmax : max 0 s = 0 := max_eq_left hneg.le
        have ht' : s < t ∧ t < 0 := by simpa [a, b, hmin, hmax] using ht
        constructor <;> linarith [hs.1, hs.2, geo.radius_pos]
      · have hmin : min 0 s = 0 := min_eq_left hpos.le
        have hmax : max 0 s = s := max_eq_right hpos.le
        have ht' : 0 < t ∧ t < s := by simpa [a, b, hmin, hmax] using ht
        constructor <;> linarith [hs.1, hs.2, geo.radius_pos]
    let t₁ := a + (b - a) / 4
    let t₂ := a + (b - a) / 2
    let t₃ := a + 3 * (b - a) / 4
    have ht₁ : t₁ ∈ Ioo a b := by dsimp [t₁]; constructor <;> linarith
    have ht₂ : t₂ ∈ Ioo a b := by dsimp [t₂]; constructor <;> linarith
    have ht₃ : t₃ ∈ Ioo a b := by dsimp [t₃]; constructor <;> linarith
    have hmin₁ := cuspAxisLocalMinimum geo hzero hinterval t₁ ht₁
    have hmin₂ := cuspAxisLocalMinimum geo hzero hinterval t₂ ht₂
    have hmin₃ := cuspAxisLocalMinimum geo hzero hinterval t₃ ht₃
    have hmem₁ : cuspChartPosition geo t₁ 0 ∈ {q | IsLocalMin U q} := hmin₁
    have hmem₂ : cuspChartPosition geo t₂ 0 ∈ {q | IsLocalMin U q} := hmin₂
    have hmem₃ : cuspChartPosition geo t₃ 0 ∈ {q | IsLocalMin U q} := hmin₃
    rw [hstand.minima] at hmem₁ hmem₂ hmem₃
    have h12 : cuspChartPosition geo t₁ 0 ≠ cuspChartPosition geo t₂ 0 := by
      intro heq
      have := cuspChartPosition_injective geo heq
      dsimp [t₁, t₂] at this
      linarith
    have h13 : cuspChartPosition geo t₁ 0 ≠ cuspChartPosition geo t₃ 0 := by
      intro heq
      have := cuspChartPosition_injective geo heq
      dsimp [t₁, t₃] at this
      linarith
    have h23 : cuspChartPosition geo t₂ 0 ≠ cuspChartPosition geo t₃ 0 := by
      intro heq
      have := cuspChartPosition_injective geo heq
      dsimp [t₂, t₃] at this
      linarith
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem₁ hmem₂ hmem₃
    rcases hmem₁ with h₁a | h₁b
    · rcases hmem₂ with h₂a | h₂b
      · exact h12 (h₁a.trans h₂a.symm)
      · rcases hmem₃ with h₃a | h₃b
        · exact h13 (h₁a.trans h₃a.symm)
        · exact h23 (h₂b.trans h₃b.symm)
    · rcases hmem₂ with h₂a | h₂b
      · rcases hmem₃ with h₃a | h₃b
        · exact h23 (h₂a.trans h₃a.symm)
        · exact h13 (h₁b.trans h₃b.symm)
      · exact h12 (h₁b.trans h₂b.symm)
  exact hgs

private theorem cuspPositiveSlabOutside {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {qa qb : GKEK.Pos d}
    (geo : CuspGeometrySeparation hd U qa qb) :
    ∀ s ∈ Ioo 0 geo.radius, ∀ y ∈ geo.transverseDomain,
      cuspChartPosition geo s y ∉ closure geo.separatingDomain := by
  let domain : Set (ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
    Ioo 0 geo.radius ×ˢ geo.transverseDomain
  let position : ℝ × EuclideanSpace ℝ (Fin (d - 1)) → GKEK.Pos d := fun z =>
    cuspChartPosition geo z.1 z.2
  let slab : Set (GKEK.Pos d) := position '' domain
  have hdomainConvex : Convex ℝ domain :=
    Convex.prod (convex_Ioo (0 : ℝ) geo.radius) geo.transverseDomain_convex
  have hdomainNonempty : domain.Nonempty := by
    refine ⟨(geo.radius / 2, 0), ?_⟩
    simp only [domain, Set.mem_prod, Set.mem_Ioo]
    exact ⟨⟨by linarith [geo.radius_pos], by linarith [geo.radius_pos]⟩,
      geo.zero_mem_transverseDomain⟩
  have hpositionContinuous : Continuous position := by
    dsimp [position, cuspChartPosition]
    exact geo.chart.symm.continuous.comp (WithLp.prod_continuous_toLp 2 ℝ _)
  have hslabPath : IsPathConnected slab :=
    (hdomainConvex.isPathConnected hdomainNonempty).image hpositionContinuous
  have hOopen := geo.separating_c1.1
  have hslabPartition : slab ⊆ geo.separatingDomain ∪ (closure geo.separatingDomain)ᶜ := by
    intro q hq
    rcases hq with ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩
    have hsPatch : s ∈ Ioo (-geo.radius) geo.radius := by
      rcases hs with ⟨hspos, hsr⟩
      constructor <;> linarith [geo.radius_pos]
    have hpatch : cuspChartPosition geo s y ∈
        geo.chart.symm '' (WithLp.toLp 2 ''
          (Ioo (-geo.radius) geo.radius ×ˢ geo.transverseDomain)) := by
      refine ⟨WithLp.toLp 2 (s, y), ?_, rfl⟩
      exact ⟨(s, y), ⟨hsPatch, hy⟩, rfl⟩
    have hnotfront : cuspChartPosition geo s y ∉ frontier geo.separatingDomain := by
      intro hfront
      have haxis : cuspChartPosition geo s y ∈
          geo.chart.symm '' (WithLp.toLp 2 '' ({0} ×ˢ geo.transverseDomain)) := by
        have hleft : cuspChartPosition geo s y ∈ frontier geo.separatingDomain ∩
            geo.chart.symm '' (WithLp.toLp 2 ''
              (Ioo (-geo.radius) geo.radius ×ˢ geo.transverseDomain)) :=
          ⟨hfront, hpatch⟩
        rw [geo.separator_patch] at hleft
        exact hleft
      rcases haxis with ⟨z, ⟨w, hw, rfl⟩, hq⟩
      rcases w with ⟨s', y'⟩
      have hs' : s' = 0 := by
        simpa only [Set.mem_prod, Set.mem_singleton_iff] using hw |>.1
      have hpair : (s', y') = (s, y) := by
        have hcoords : cuspChartPosition geo s' y' = cuspChartPosition geo s y := by
          simpa [cuspChartPosition] using hq
        have hc := congrArg (fun z => WithLp.ofLp (geo.chart z)) hcoords
        simpa [cuspChartPosition] using hc
      have hs0 : s = 0 := by
        have hfirst := congrArg Prod.fst hpair
        calc
          s = s' := hfirst.symm
          _ = 0 := hs'
      exact (ne_of_gt hs.1) hs0
    by_cases hqO : cuspChartPosition geo s y ∈ geo.separatingDomain
    · exact Or.inl hqO
    · right
      intro hclosure
      have hfront : cuspChartPosition geo s y ∈ frontier geo.separatingDomain := by
        rw [hOopen.frontier_eq]
        exact ⟨hclosure, hqO⟩
      exact hnotfront hfront
  have hside : slab ⊆ geo.separatingDomain ∨ slab ⊆ (closure geo.separatingDomain)ᶜ :=
    hslabPath.isConnected.2.subset_or_subset hOopen isClosed_closure.isOpen_compl
      (by
        refine Set.disjoint_left.2 ?_
        intro q hqO hqout
        exact hqout (subset_closure hqO)) hslabPartition
  let q₀ := cuspChartPosition geo 0 0
  have haxis₀ : q₀ ∈ geo.chart.symm ''
      (WithLp.toLp 2 '' ({0} ×ˢ geo.transverseDomain)) := by
    refine ⟨WithLp.toLp 2 (0, 0), ?_, rfl⟩
    exact ⟨(0, 0), ⟨rfl, geo.zero_mem_transverseDomain⟩, rfl⟩
  have hleft₀ : q₀ ∈ frontier geo.separatingDomain ∩ geo.chart.symm ''
      (WithLp.toLp 2 '' (Ioo (-geo.radius) geo.radius ×ˢ geo.transverseDomain)) := by
    rw [geo.separator_patch]
    exact haxis₀
  have hq₀front : q₀ ∈ frontier geo.separatingDomain := hleft₀.1
  obtain ⟨Ψ, h, hcont, V, hV, hlocal⟩ := geo.separating_c1.2 q₀ hq₀front
  have hq₀V : q₀ ∈ V := mem_of_mem_nhds hV
  let localCoord : ℝ × EuclideanSpace ℝ (Fin (d - 1)) := WithLp.ofLp (Ψ q₀)
  have hcenterGraph := (hlocal q₀ hq₀V).2
  have hcenterEq : localCoord.1 = h localCoord.2 := by
    simpa [localCoord] using hcenterGraph.mp hq₀front
  have hpatchOpen : IsOpen
      ((fun q : GKEK.Pos d => WithLp.ofLp (geo.chart q)) ⁻¹'
        (Ioo (-geo.radius) geo.radius ×ˢ geo.transverseDomain)) := by
    have hc : Continuous (fun q : GKEK.Pos d => WithLp.ofLp (geo.chart q)) := by
      exact (WithLp.prod_continuous_ofLp 2 ℝ _).comp geo.chart.continuous
    exact (isOpen_Ioo.prod geo.transverseDomain_open).preimage hc
  let patch : Set (GKEK.Pos d) :=
    (fun q : GKEK.Pos d => WithLp.ofLp (geo.chart q)) ⁻¹'
      (Ioo (-geo.radius) geo.radius ×ˢ geo.transverseDomain)
  have hq₀patch : q₀ ∈ patch := by
    change WithLp.ofLp (geo.chart q₀) ∈ Ioo (-geo.radius) geo.radius ×ˢ geo.transverseDomain
    simp [q₀, cuspChartPosition, geo.zero_mem_transverseDomain, geo.radius_pos]
  have hpatchNhds : patch ∈ 𝓝 q₀ := hpatchOpen.mem_nhds hq₀patch
  have hpatchV : patch ∩ V ∈ 𝓝 q₀ := Filter.inter_mem hpatchNhds hV
  let curve : ℝ → GKEK.Pos d := fun δ =>
    Ψ.symm (WithLp.toLp 2 (localCoord.1 + δ, localCoord.2))
  have hcurveContinuous : Continuous curve := by
    change Continuous (fun δ : ℝ =>
      Ψ.symm (WithLp.toLp 2 (localCoord.1 + δ, localCoord.2)))
    exact Ψ.symm.continuous.comp ((WithLp.prod_continuous_toLp 2 ℝ _).comp
      ((continuous_const.add continuous_id).prodMk continuous_const))
  have hcurveZero : curve 0 = q₀ := by
    apply Ψ.injective
    change Ψ (Ψ.symm (WithLp.toLp 2 (localCoord.1 + 0, localCoord.2))) = Ψ q₀
    rw [Ψ.apply_symm_apply]
    simp only [add_zero]
    change WithLp.toLp 2 (WithLp.ofLp (Ψ q₀)) = Ψ q₀
    exact WithLp.toLp_ofLp 2 (Ψ q₀)
  have hcurveEventual : ∀ᶠ δ : ℝ in 𝓝 0, curve δ ∈ patch ∩ V :=
    hcurveContinuous.continuousAt.eventually (by simpa [hcurveZero] using hpatchV)
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.mp hcurveEventual
  let δ : ℝ := ε / 2
  have hδpos : 0 < δ := by dsimp [δ]; linarith
  have hδmem : curve δ ∈ patch ∩ V := hnear (by
    dsimp [δ]
    rw [dist_eq_norm, Real.norm_eq_abs, abs_of_pos (by linarith [hε])]
    linarith)
  rcases hδmem with ⟨hδpatch, hδV⟩
  let q := curve δ
  have hcurveCoord : WithLp.ofLp (Ψ q) = (localCoord.1 + δ, localCoord.2) := by
    simp [q, curve, localCoord, Ψ.apply_symm_apply]
  have hqnotO : q ∉ geo.separatingDomain := by
    intro hqO
    have hlt := (hlocal q hδV).1.mp hqO
    rw [hcurveCoord] at hlt
    linarith [hcenterEq]
  have hqnotfront : q ∉ frontier geo.separatingDomain := by
    intro hqfront
    have heq := (hlocal q hδV).2.mp hqfront
    rw [hcurveCoord] at heq
    linarith [hcenterEq, hδpos]
  have hqnotclosure : q ∉ closure geo.separatingDomain := by
    intro hclosure
    apply hqnotfront
    rw [hOopen.frontier_eq]
    exact ⟨hclosure, hqnotO⟩
  change WithLp.ofLp (geo.chart q) ∈
    Ioo (-geo.radius) geo.radius ×ˢ geo.transverseDomain at hδpatch
  simp only [Set.mem_prod, Set.mem_Ioo] at hδpatch
  rcases hδpatch with ⟨hr, hy⟩
  let r : ℝ := (WithLp.ofLp (geo.chart q)).1
  let y : EuclideanSpace ℝ (Fin (d - 1)) := (WithLp.ofLp (geo.chart q)).2
  have hqcoord : q = cuspChartPosition geo r y := by
    apply geo.chart.injective
    change geo.chart q = geo.chart (geo.chart.symm (WithLp.toLp 2 (r, y)))
    rw [geo.chart.apply_symm_apply]
  have hrne : r ≠ 0 := by
    intro hr0
    have hqzero : q = cuspChartPosition geo 0 y := by simpa [hr0] using hqcoord
    have haxis : q ∈ geo.chart.symm '' (WithLp.toLp 2 '' ({0} ×ˢ geo.transverseDomain)) := by
      refine ⟨WithLp.toLp 2 (0, y), ?_, hqzero.symm⟩
      exact ⟨(0, y), ⟨rfl, hy⟩, rfl⟩
    have hleft : q ∈ frontier geo.separatingDomain ∩ geo.chart.symm ''
        (WithLp.toLp 2 '' (Ioo (-geo.radius) geo.radius ×ˢ geo.transverseDomain)) := by
      rw [geo.separator_patch]
      exact haxis
    exact hqnotfront hleft.1
  have hnotO_slab : ∃ q ∈ slab, q ∉ geo.separatingDomain := by
    rcases lt_or_gt_of_ne hrne with hrneg | hrpos
    · have hnegImage : q ∈ geo.chart.symm '' (WithLp.toLp 2 ''
          (Ioo (-geo.radius) 0 ×ˢ geo.transverseDomain)) := by
        refine ⟨WithLp.toLp 2 (r, y), ?_, hqcoord.symm⟩
        exact ⟨(r, y), ⟨⟨hr.1, hrneg⟩, hy⟩, rfl⟩
      exact False.elim (hqnotO (geo.negative_slab_inside hnegImage))
    · have hqslab : q ∈ slab := by
        refine ⟨(r, y), ⟨⟨hrpos, hr.2⟩, hy⟩, hqcoord.symm⟩
      exact ⟨q, hqslab, hqnotO⟩
  rcases hside with hinside | houtside
  · obtain ⟨q', hq'slab, hq'notO⟩ := hnotO_slab
    exact False.elim (hq'notO (hinside hq'slab))
  · intro s hs y hy
    apply houtside
    exact ⟨(s, y), ⟨hs, hy⟩, rfl⟩

private theorem cuspAxisEnergyLe {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {qa qb : GKEK.Pos d}
    (geo : CuspGeometrySeparation hd U qa qb) {s r : ℝ}
    (hsr : s < geo.radius)
    (hprofile : ∀ r ∈ Icc (-s) s, geo.unstable r ≤ geo.saddleRadius)
    (hr : r ∈ Icc (-s) s) :
    GKEK.ham U (GKEK.Phase.mk (cuspChartPosition geo r 0) 0) ≤
      geo.height - 7 * geo.unstable r / 8 := by
  have hradius : r ∈ Ioo (-geo.radius) geo.radius := by
    constructor <;> linarith [hr.1, hr.2, hsr]
  have hgNonneg := geo.unstable_nonneg r
  have hgIcc : geo.unstable r ∈ Icc 0 geo.saddleRadius :=
    ⟨hgNonneg, hprofile r hr⟩
  have hsplit := geo.split r hradius 0 geo.zero_mem_transverseDomain
  have hsplit' :
      |U (cuspChartPosition geo r 0) - (geo.height - geo.unstable r)| ≤
        geo.modulus (geo.unstable r) := by
    simpa [cuspChartPosition, geo.transverse_zero, geo.modulus_zero] using hsplit
  have hmod := geo.modulus_eighth (geo.unstable r) hgIcc
  have hU' : U (cuspChartPosition geo r 0) ≤ geo.height - 7 * geo.unstable r / 8 := by
    have hupper := (abs_le.mp hsplit').2
    nlinarith
  simpa [GKEK.ham, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hU'

private theorem cuspUnstableSmallProfile {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {qa qb : GKEK.Pos d}
    (geo : CuspGeometrySeparation hd U qa qb) :
    ∃ s, 0 < s ∧ s < geo.radius ∧
      ∀ r ∈ Icc (-s) s, geo.unstable r ≤ geo.saddleRadius := by
  have hcontinuousOn : ContinuousOn geo.unstable (interior Set.univ) :=
    geo.unstable_convex.continuousOn_interior
  have hcontinuous : Continuous geo.unstable := by
    rw [interior_univ] at hcontinuousOn
    exact continuousOn_univ.mp hcontinuousOn
  have hzeroIn : geo.unstable 0 ∈ Iio geo.saddleRadius := by
    simpa [geo.unstable_zero] using geo.saddleRadius_pos
  have hsmall : ∀ᶠ r : ℝ in 𝓝 0, geo.unstable r ∈ Iio geo.saddleRadius :=
    hcontinuous.continuousAt.eventually (isOpen_Iio.mem_nhds hzeroIn)
  obtain ⟨η, hη, hnear⟩ := Metric.eventually_nhds_iff.mp hsmall
  let s := min (geo.radius / 2) (η / 2)
  have hspos : 0 < s := by
    dsimp [s]
    exact lt_min (by linarith [geo.radius_pos]) (by linarith)
  have hsr : s < geo.radius := by
    dsimp [s]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith [geo.radius_pos])
  refine ⟨s, hspos, hsr, ?_⟩
  intro r hr
  have habs : |r| ≤ s := abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hsη : s < η := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hdist : dist r 0 < η := by
    rw [dist_eq_norm, Real.norm_eq_abs]
    simpa only [sub_zero] using lt_of_le_of_lt habs hsη
  exact le_of_lt (hnear hdist)

/-- The axis connection step in the proof of Remark (sh:rem:saddle-height): the unstable profile is
positive off the saddle coordinate, the two half slabs have the asserted separator orientation, and
the wells are joined by one path whose energy never exceeds the saddle height. -/
theorem cuspAxisConnection {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1) (U : GKEK.Pos d → ℝ)
    (qa qb : GKEK.Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (hstand : GKEK.Standing U qa qb) :
    (∀ t ∈ Ioo (-geo.radius) geo.radius, t ≠ 0 → 0 < geo.unstable t) ∧
    (∀ t ∈ Ioo (-geo.radius) 0, ∀ y ∈ geo.transverseDomain,
      geo.chart.symm (WithLp.toLp 2 (t, y)) ∈ geo.separatingDomain) ∧
    (∀ t ∈ Ioo 0 geo.radius, ∀ y ∈ geo.transverseDomain,
      geo.chart.symm (WithLp.toLp 2 (t, y)) ∉ closure geo.separatingDomain) ∧
    (∃ path : C(unitInterval, GKEK.Phase d),
      path 0 = GKEK.Phase.mk qa 0 ∧ path 1 = GKEK.Phase.mk qb 0 ∧
        ∀ t, GKEK.ham U (path t) ≤ geo.height) := by
  refine ⟨cuspUnstablePositive geo hstand, ?_, cuspPositiveSlabOutside geo, ?_⟩
  · intro t ht y hy
    apply geo.negative_slab_inside
    refine ⟨WithLp.toLp 2 (t, y), ?_, rfl⟩
    exact ⟨(t, y), ⟨ht, hy⟩, rfl⟩
  obtain ⟨s, hspos, hsr, hprofile⟩ := cuspUnstableSmallProfile geo
  let qminus := cuspChartPosition geo (-s) 0
  let qplus := cuspChartPosition geo s 0
  let xminus := GKEK.Phase.mk qminus 0
  let xplus := GKEK.Phase.mk qplus 0
  let xa := GKEK.Phase.mk qa 0
  let xb := GKEK.Phase.mk qb 0
  have hminusRadius : -s ∈ Ioo (-geo.radius) geo.radius := by
    constructor <;> linarith
  have hplusRadius : s ∈ Ioo (-geo.radius) geo.radius := by
    constructor <;> linarith
  have hminusPositive : 0 < geo.unstable (-s) :=
    cuspUnstablePositive geo hstand (-s) hminusRadius (by linarith)
  have hplusPositive : 0 < geo.unstable s :=
    cuspUnstablePositive geo hstand s hplusRadius (by linarith)
  have hminusIcc : -s ∈ Icc (-s) s := by constructor <;> linarith
  have hplusIcc : s ∈ Icc (-s) s := by constructor <;> linarith
  have hminusEnergy : GKEK.ham U xminus < geo.height := by
    have hbound := cuspAxisEnergyLe geo hsr hprofile hminusIcc
    change GKEK.ham U (GKEK.Phase.mk (cuspChartPosition geo (-s) 0) 0) < geo.height
    nlinarith [hminusPositive]
  have hplusEnergy : GKEK.ham U xplus < geo.height := by
    have hbound := cuspAxisEnergyLe geo hsr hprofile hplusIcc
    change GKEK.ham U (GKEK.Phase.mk (cuspChartPosition geo s 0) 0) < geo.height
    nlinarith [hplusPositive]
  have hminusSlab : qminus ∈ geo.chart.symm '' (WithLp.toLp 2 ''
      (Ioo (-geo.radius) 0 ×ˢ geo.transverseDomain)) := by
    refine ⟨WithLp.toLp 2 (-s, (0 : EuclideanSpace ℝ (Fin (d - 1)))), ?_, rfl⟩
    refine ⟨(-s, (0 : EuclideanSpace ℝ (Fin (d - 1)))), ?_, rfl⟩
    exact ⟨⟨by linarith, by linarith⟩, geo.zero_mem_transverseDomain⟩
  have hminusInside : qminus ∈ geo.separatingDomain :=
    geo.negative_slab_inside hminusSlab
  have hplusOutside : qplus ∉ closure geo.separatingDomain :=
    cuspPositiveSlabOutside geo s ⟨hspos, hsr⟩ 0 geo.zero_mem_transverseDomain
  have hdpos : 0 < d := by
    by_contra h
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h
    subst d
    norm_num [GKEK.Pos] at hd
  have hcont := (GKEK.Internal.Standing.hamiltonianSublevels hdpos U qa qb hstand).1
  let S : Set (GKEK.Phase d) := {z | GKEK.ham U z < geo.height}
  have hSopen : IsOpen S := isOpen_lt hcont continuous_const
  let Cminus : Set (GKEK.Phase d) := connectedComponentIn S xminus
  let Cplus : Set (GKEK.Phase d) := connectedComponentIn S xplus
  have hxminusC : xminus ∈ Cminus := mem_connectedComponentIn hminusEnergy
  have hxplusC : xplus ∈ Cplus := mem_connectedComponentIn hplusEnergy
  have hCminusSubset : Cminus ⊆ S := connectedComponentIn_subset S xminus
  have hCplusSubset : Cplus ⊆ S := connectedComponentIn_subset S xplus
  have hqaCminus : xa ∈ Cminus := by
    have hside := (GKEK.Internal.Cusp.cuspSublevelSides hd U qa qb geo hstand).2.1
      geo.height le_rfl xminus hminusEnergy
    rcases hside with ⟨_, hqa⟩ | ⟨hside, _⟩
    · exact hqa
    · have hnotclosure : qminus ∉ closure geo.separatingDomain := by
        have h := hside hxminusC
        simpa [xminus, GKEK.Phase.mk, GKEK.Phase.q] using h
      exact False.elim (hnotclosure (subset_closure hminusInside))
  have hqbCplus : xb ∈ Cplus := by
    have hside := (GKEK.Internal.Cusp.cuspSublevelSides hd U qa qb geo hstand).2.1
      geo.height le_rfl xplus hplusEnergy
    rcases hside with ⟨hside, _⟩ | ⟨_, hqb⟩
    · have hinside : qplus ∈ geo.separatingDomain := by
        have h := hside hxplusC
        simpa [xplus, GKEK.Phase.mk, GKEK.Phase.q] using h
      exact False.elim (hplusOutside (subset_closure hinside))
    · exact hqb
  have hCminusOpen : IsOpen Cminus := by
    simpa [Cminus] using hSopen.connectedComponentIn
  have hCplusOpen : IsOpen Cplus := by
    simpa [Cplus] using hSopen.connectedComponentIn
  have hCminusConnected : IsConnected Cminus :=
    (isConnected_connectedComponentIn_iff).2 (hCminusSubset hxminusC)
  have hCplusConnected : IsConnected Cplus :=
    (isConnected_connectedComponentIn_iff).2 (hCplusSubset hxplusC)
  have hCminusPathConnected : IsPathConnected Cminus :=
    hCminusOpen.isConnected_iff_isPathConnected.mp hCminusConnected
  have hCplusPathConnected : IsPathConnected Cplus :=
    hCplusOpen.isConnected_iff_isPathConnected.mp hCplusConnected
  let leftJoined : JoinedIn Cminus xa xminus :=
    hCminusPathConnected.joinedIn xa hqaCminus xminus hxminusC
  let rightJoined : JoinedIn Cplus xplus xb :=
    hCplusPathConnected.joinedIn xplus hxplusC xb hqbCplus
  let leftPath : Path xa xminus := leftJoined.somePath
  let rightPath : Path xplus xb := rightJoined.somePath
  let axisParameter : unitInterval → ℝ := fun t => -s + 2 * s * (t : ℝ)
  have haxisParameterContinuous : Continuous axisParameter := by
    dsimp [axisParameter]
    fun_prop
  have haxisPositionContinuous : Continuous
      (fun t : unitInterval => cuspChartPosition geo (axisParameter t) 0) := by
    change Continuous fun t : unitInterval =>
      geo.chart.symm (WithLp.toLp 2 (axisParameter t, (0 : EuclideanSpace ℝ (Fin (d - 1)))) )
    exact geo.chart.symm.continuous.comp
      ((WithLp.prod_continuous_toLp 2 ℝ (EuclideanSpace ℝ (Fin (d - 1)))).comp
        (haxisParameterContinuous.prodMk continuous_const))
  have haxisCurveContinuous : Continuous (fun t : unitInterval =>
      GKEK.Phase.mk (cuspChartPosition geo (axisParameter t) 0) 0) := by
    change Continuous (fun t : unitInterval => WithLp.toLp 2
      (cuspChartPosition geo (axisParameter t) 0, (0 : GKEK.Pos d)))
    exact (WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp
      (haxisPositionContinuous.prodMk continuous_const)
  have haxisZero : axisParameter 0 = -s := by
    simp [axisParameter]
  have haxisOne : axisParameter 1 = s := by
    simp [axisParameter]
    ring
  let axisPath : Path xminus xplus := {
    toContinuousMap := ⟨fun t => GKEK.Phase.mk
      (cuspChartPosition geo (axisParameter t) 0) 0, haxisCurveContinuous⟩
    source' := by
      change GKEK.Phase.mk (cuspChartPosition geo (axisParameter 0) 0) 0 = xminus
      rw [haxisZero]
    target' := by
      change GKEK.Phase.mk (cuspChartPosition geo (axisParameter 1) 0) 0 = xplus
      rw [haxisOne]
  }
  have haxisRange (t : unitInterval) : axisParameter t ∈ Icc (-s) s := by
    constructor
    · dsimp [axisParameter]
      have ht := t.2.1
      nlinarith [hspos.le]
    · dsimp [axisParameter]
      have ht := t.2.2
      nlinarith [hspos.le]
  have haxisEnergy (t : unitInterval) : GKEK.ham U (axisPath t) ≤ geo.height := by
    have hbound := cuspAxisEnergyLe geo hsr hprofile (haxisRange t)
    have hnonneg := geo.unstable_nonneg (axisParameter t)
    have hphase : axisPath t = GKEK.Phase.mk
        (cuspChartPosition geo (axisParameter t) 0) 0 := rfl
    rw [hphase]
    nlinarith
  let fullPath : Path xa xb := (leftPath.trans axisPath).trans rightPath
  have hleftBound : ∀ z ∈ Set.range leftPath, GKEK.ham U z ≤ geo.height := by
    rintro z ⟨t, rfl⟩
    have hlt := hCminusSubset (leftJoined.somePath_mem t)
    change GKEK.ham U (leftPath t) < geo.height at hlt
    exact le_of_lt hlt
  have hrightBound : ∀ z ∈ Set.range rightPath, GKEK.ham U z ≤ geo.height := by
    rintro z ⟨t, rfl⟩
    have hlt := hCplusSubset (rightJoined.somePath_mem t)
    change GKEK.ham U (rightPath t) < geo.height at hlt
    exact le_of_lt hlt
  have haxisRangeBound : ∀ z ∈ Set.range axisPath, GKEK.ham U z ≤ geo.height := by
    rintro z ⟨t, rfl⟩
    exact haxisEnergy t
  have hfullBound (t : unitInterval) : GKEK.ham U (fullPath t) ≤ geo.height := by
    have htRange : fullPath t ∈ Set.range fullPath := ⟨t, rfl⟩
    rw [Path.trans_range, Path.trans_range] at htRange
    rcases htRange with hleft | hmiddleRight
    · rcases hleft with hleft | haxis
      · exact hleftBound _ hleft
      · exact haxisRangeBound _ haxis
    · exact hrightBound _ hmiddleRight
  refine ⟨fullPath.toContinuousMap, ?_, ?_, ?_⟩
  · simp [fullPath, leftPath, axisPath, rightPath, xa, xminus, qminus]
  · simp [fullPath, leftPath, axisPath, rightPath, xb, xplus, qplus]
  · intro t
    exact hfullBound t

end GKEK.Internal.Cusp

end

