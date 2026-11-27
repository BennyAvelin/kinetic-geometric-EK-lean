/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.ShEqTube
public import GeometricKineticEK.Helper.Cusp.ShEqPlaneProfileComparison
public import GeometricKineticEK.Helper.Cusp.ShPropBranchesRemainderIncrement

/-!
# Exit energy bound and compact set

Equation (sh:eq:exit). -/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace GKEK.Internal.Cusp

private noncomputable def cuspExitChartPosition {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} {qa qb : Pos d}
    (geo : CuspGeometrySeparation hd U qa qb)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin (d - 1))) : Pos d :=
  geo.chart.symm (WithLp.toLp 2 (s, y))

/-- The positive chart slab is outside the separator. This follows from the exact boundary patch,
the negative slab inclusion, and the one-sided C1-domain condition. -/
private theorem cuspExitPositiveSlabOutside {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} {qa qb : Pos d}
    (geo : CuspGeometrySeparation hd U qa qb) :
    ∀ s ∈ Ioo 0 geo.radius, ∀ y ∈ geo.transverseDomain,
      cuspExitChartPosition geo s y ∉ closure geo.separatingDomain := by
  let domain : Set (ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
    Ioo 0 geo.radius ×ˢ geo.transverseDomain
  let position : ℝ × EuclideanSpace ℝ (Fin (d - 1)) → Pos d :=
    fun z => cuspExitChartPosition geo z.1 z.2
  let slab : Set (Pos d) := position '' domain
  have hdomainConvex : Convex ℝ domain :=
    Convex.prod (convex_Ioo (0 : ℝ) geo.radius) geo.transverseDomain_convex
  have hdomainNonempty : domain.Nonempty := by
    refine ⟨(geo.radius / 2, 0), ?_⟩
    simp only [domain, Set.mem_prod, Set.mem_Ioo]
    exact ⟨⟨by linarith [geo.radius_pos], by linarith [geo.radius_pos]⟩,
      geo.zero_mem_transverseDomain⟩
  have hpositionContinuous : Continuous position := by
    dsimp [position, cuspExitChartPosition]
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
    have hpatch : cuspExitChartPosition geo s y ∈
        geo.chart.symm '' (WithLp.toLp 2 ''
          (Ioo (-geo.radius) geo.radius ×ˢ geo.transverseDomain)) := by
      refine ⟨WithLp.toLp 2 (s, y), ?_, rfl⟩
      exact ⟨(s, y), ⟨hsPatch, hy⟩, rfl⟩
    have hnotfront : cuspExitChartPosition geo s y ∉ frontier geo.separatingDomain := by
      intro hfront
      have haxis : cuspExitChartPosition geo s y ∈
          geo.chart.symm '' (WithLp.toLp 2 '' ({0} ×ˢ geo.transverseDomain)) := by
        have hleft : cuspExitChartPosition geo s y ∈ frontier geo.separatingDomain ∩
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
        have hcoords : cuspExitChartPosition geo s' y' = cuspExitChartPosition geo s y := by
          simpa [cuspExitChartPosition] using hq
        have hc := congrArg (fun z => WithLp.ofLp (geo.chart z)) hcoords
        simpa [cuspExitChartPosition] using hc
      have hs0 : s = 0 := by
        have hfirst := congrArg Prod.fst hpair
        calc
          s = s' := hfirst.symm
          _ = 0 := hs'
      exact (ne_of_gt hs.1) hs0
    by_cases hqO : cuspExitChartPosition geo s y ∈ geo.separatingDomain
    · exact Or.inl hqO
    · right
      intro hclosure
      have hfront : cuspExitChartPosition geo s y ∈ frontier geo.separatingDomain := by
        rw [hOopen.frontier_eq]
        exact ⟨hclosure, hqO⟩
      exact hnotfront hfront
  have hside : slab ⊆ geo.separatingDomain ∨ slab ⊆ (closure geo.separatingDomain)ᶜ :=
    hslabPath.isConnected.2.subset_or_subset hOopen isClosed_closure.isOpen_compl
      (by
        refine Set.disjoint_left.2 ?_
        intro q hqO hqout
        exact hqout (subset_closure hqO)) hslabPartition
  let q₀ := cuspExitChartPosition geo 0 0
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
      ((fun q : Pos d => WithLp.ofLp (geo.chart q)) ⁻¹'
        (Ioo (-geo.radius) geo.radius ×ˢ geo.transverseDomain)) := by
    have hc : Continuous (fun q : Pos d => WithLp.ofLp (geo.chart q)) := by
      exact (WithLp.prod_continuous_ofLp 2 ℝ _).comp geo.chart.continuous
    exact (isOpen_Ioo.prod geo.transverseDomain_open).preimage hc
  let patch : Set (Pos d) :=
    (fun q : Pos d => WithLp.ofLp (geo.chart q)) ⁻¹'
      (Ioo (-geo.radius) geo.radius ×ˢ geo.transverseDomain)
  have hq₀patch : q₀ ∈ patch := by
    change WithLp.ofLp (geo.chart q₀) ∈ Ioo (-geo.radius) geo.radius ×ˢ geo.transverseDomain
    simp [q₀, cuspExitChartPosition, geo.zero_mem_transverseDomain, geo.radius_pos]
  have hpatchNhds : patch ∈ 𝓝 q₀ := hpatchOpen.mem_nhds hq₀patch
  have hpatchV : patch ∩ V ∈ 𝓝 q₀ := Filter.inter_mem hpatchNhds hV
  let curve : ℝ → Pos d := fun δ => Ψ.symm (WithLp.toLp 2 (localCoord.1 + δ, localCoord.2))
  have hcurveContinuous : Continuous curve := by
    change Continuous (fun δ : ℝ => Ψ.symm (WithLp.toLp 2 (localCoord.1 + δ, localCoord.2)))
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
  have hqcoord : q = cuspExitChartPosition geo r y := by
    apply geo.chart.injective
    change geo.chart q = geo.chart (geo.chart.symm (WithLp.toLp 2 (r, y)))
    rw [geo.chart.apply_symm_apply]
  have hrne : r ≠ 0 := by
    intro hr0
    have hqzero : q = cuspExitChartPosition geo 0 y := by simpa [hr0] using hqcoord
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

/-- The closure of a tube remains in the closed longitudinal slab and the closed transverse well.
This is the elementary coordinate part of the boundary analysis in equation (sh:eq:tube). -/
private theorem cuspTubeClosureCoordinates {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (k : ℝ → ℝ) (Ebar : ℝ → ℝ) (ε θ K δ : ℝ) :
    closure (cuspTube (cuspTransverseWell geo.transverse geo.saddleRadius)
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
      geo.unstable k Ebar ε θ K δ) ⊆
      {z | (WithLp.ofLp z.1).1 ∈ Icc 0 δ ∧
        (WithLp.ofLp z.1).2 ∈ closure (cuspTransverseWell geo.transverse geo.saddleRadius)} := by
  let q₁ : Chart (d - 1) × Chart (d - 1) → ℝ := fun z => (WithLp.ofLp z.1).1
  let y : Chart (d - 1) × Chart (d - 1) → EuclideanSpace ℝ (Fin (d - 1)) :=
    fun z => (WithLp.ofLp z.1).2
  have hq₁ : Continuous q₁ := by fun_prop
  have hy : Continuous y := by fun_prop
  have hclosed : IsClosed {z | q₁ z ∈ Icc 0 δ ∧ y z ∈
      closure (cuspTransverseWell geo.transverse geo.saddleRadius)} := by
    exact (isClosed_Icc.preimage hq₁).inter (isClosed_closure.preimage hy)
  have hTube :
      cuspTube (cuspTransverseWell geo.transverse geo.saddleRadius)
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
        geo.unstable k Ebar ε θ K δ ⊆
      {z | q₁ z ∈ Icc 0 δ ∧ y z ∈
        closure (cuspTransverseWell geo.transverse geo.saddleRadius)} := by
    intro z hz
    have hz' := hz
    simp only [cuspTube, Set.mem_ofPred_eq] at hz'
    rcases hz' with ⟨hqpos, hqδ, hp, hwidth, hyY, hQ⟩
    simp only [Set.mem_ofPred_eq, q₁, y]
    exact ⟨⟨le_of_lt hqpos, le_of_lt hqδ⟩, subset_closure hyY⟩
  have hclosure := closure_minimal hTube hclosed
  intro z hz
  exact hclosure hz

/-- The strict tube inequalities and the centerline speed bounds imply the advertised speed
comparison on the tube closure. -/
private theorem cuspTubeClosureSpeedBounds {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (k : ℝ → ℝ) (Ebar : ℝ → ℝ) (ε θ K δ c₀ C₀ : ℝ)
    (hε : 0 < ε) (hc₀ : 0 < c₀) (hθsmall : θ ≤ c₀ / 4)
    (hc₀C₀ : c₀ ≤ C₀)
    (hspeed : ∀ t ∈ Icc 0 δ,
      c₀ * (ε + geo.unstable t) ≤ 2 * (Ebar t + geo.unstable t) ∧
        2 * (Ebar t + geo.unstable t) ≤ C₀ * (ε + geo.unstable t)) :
    ∀ z ∈ closure (cuspTube (cuspTransverseWell geo.transverse geo.saddleRadius)
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
      geo.unstable k Ebar ε θ K δ),
      0 ≤ (WithLp.ofLp z.1).1 ∧ (WithLp.ofLp z.1).1 ≤ δ ∧
      0 ≤ (WithLp.ofLp z.2).1 ∧
      c₀ / 2 * (ε + geo.unstable (WithLp.ofLp z.1).1) ≤ (WithLp.ofLp z.2).1 ^ 2 ∧
      (WithLp.ofLp z.2).1 ^ 2 ≤ 2 * C₀ *
        (ε + geo.unstable (WithLp.ofLp z.1).1) := by
  let q₁ : Chart (d - 1) × Chart (d - 1) → ℝ := fun z => (WithLp.ofLp z.1).1
  let p₁ : Chart (d - 1) × Chart (d - 1) → ℝ := fun z => (WithLp.ofLp z.2).1
  have hqcont : Continuous q₁ := by fun_prop
  have hpcont : Continuous p₁ := by fun_prop
  have hfcont : Continuous geo.unstable :=
    continuousOn_univ.mp (geo.unstable_convex.continuousOn isOpen_univ)
  have hΩcont : Continuous (fun z => ε + geo.unstable (q₁ z)) :=
    continuous_const.add (hfcont.comp hqcont)
  have hpSqCont : Continuous (fun z => (p₁ z) ^ 2) := by fun_prop
  have hlowCont : Continuous (fun z => c₀ / 2 * (ε + geo.unstable (q₁ z))) := by
    fun_prop
  have huppCont : Continuous (fun z => 2 * C₀ * (ε + geo.unstable (q₁ z))) := by
    fun_prop
  have hclosed : IsClosed {z | q₁ z ∈ Icc 0 δ ∧ 0 ≤ p₁ z ∧
      c₀ / 2 * (ε + geo.unstable (q₁ z)) ≤ (p₁ z) ^ 2 ∧
      (p₁ z) ^ 2 ≤ 2 * C₀ * (ε + geo.unstable (q₁ z))} := by
    have hq : IsClosed {z | q₁ z ∈ Icc 0 δ} := isClosed_Icc.preimage hqcont
    have hp : IsClosed {z | 0 ≤ p₁ z} := isClosed_Ici.preimage hpcont
    have hlow : IsClosed {z | c₀ / 2 * (ε + geo.unstable (q₁ z)) ≤ (p₁ z) ^ 2} :=
      isClosed_le hlowCont hpSqCont
    have hupp : IsClosed {z | (p₁ z) ^ 2 ≤ 2 * C₀ * (ε + geo.unstable (q₁ z))} :=
      isClosed_le hpSqCont huppCont
    exact hq.inter (hp.inter (hlow.inter hupp))
  have hTube :
      cuspTube (cuspTransverseWell geo.transverse geo.saddleRadius)
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
        geo.unstable k Ebar ε θ K δ ⊆
      {z | q₁ z ∈ Icc 0 δ ∧ 0 ≤ p₁ z ∧
        c₀ / 2 * (ε + geo.unstable (q₁ z)) ≤ (p₁ z) ^ 2 ∧
        (p₁ z) ^ 2 ≤ 2 * C₀ * (ε + geo.unstable (q₁ z))} := by
    intro z hz
    have hz' := hz
    simp only [cuspTube, Set.mem_ofPred_eq] at hz'
    rcases hz' with ⟨hqpos, hqδ, hp, hwidth, hy, hQ⟩
    have hq : q₁ z ∈ Icc 0 δ := ⟨hqpos.le, hqδ.le⟩
    have hcurve := hspeed (q₁ z) hq
    have hΩ : 0 ≤ ε + geo.unstable (q₁ z) :=
      add_nonneg hε.le (geo.unstable_nonneg (q₁ z))
    have htwoTheta : 2 * θ ≤ C₀ := by nlinarith [hθsmall, hc₀C₀, hc₀]
    have hthetaOmega : 2 * θ * (ε + geo.unstable (q₁ z)) ≤
        C₀ * (ε + geo.unstable (q₁ z)) :=
      mul_le_mul_of_nonneg_right htwoTheta hΩ
    have hwidth' := abs_lt.mp hwidth
    have hlow : c₀ / 2 * (ε + geo.unstable (q₁ z)) ≤ (p₁ z) ^ 2 := by
      dsimp [p₁] at *
      dsimp [q₁] at *
      nlinarith [hcurve.1, hwidth'.1, hθsmall, hΩ]
    have hupp : (p₁ z) ^ 2 ≤ 2 * C₀ * (ε + geo.unstable (q₁ z)) := by
      dsimp [p₁] at *
      dsimp [q₁] at *
      nlinarith [hcurve.2, hwidth'.2, hthetaOmega]
    simp only [Set.mem_ofPred_eq, q₁, p₁]
    exact ⟨hq, le_of_lt hp, hlow, hupp⟩
  have hclosure := closure_minimal hTube hclosed
  intro z hz
  have h := hclosure hz
  rcases h with ⟨hq, hp, hlow, hupp⟩
  exact ⟨hq.1, hq.2, hp, hlow, hupp⟩

/-- The transverse energy cutoff remains valid on the closure because the force width is
monotone and the saddle-plane energy is continuous. -/
private theorem cuspTubeClosureTransverseEnergy {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (hstand : GKEK.Standing U qa qb)
    (force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y))
    (Ebar : ℝ → ℝ) (ε θ K δ : ℝ)
    (hK : 1 ≤ K) (hδ : 0 < δ) (hδa₁ : δ < force.positive.controls.a₁) :
    ∀ z ∈ closure (cuspTube (cuspTransverseWell geo.transverse geo.saddleRadius)
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
      geo.unstable force.positive.controls.k Ebar ε θ K δ),
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
          (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).2 ≤
        K * (ε + force.positive.controls.k δ) := by
  let q₁ : Chart (d - 1) × Chart (d - 1) → ℝ := fun z => (WithLp.ofLp z.1).1
  let y : Chart (d - 1) × Chart (d - 1) → EuclideanSpace ℝ (Fin (d - 1)) :=
    fun z => (WithLp.ofLp z.1).2
  let v : Chart (d - 1) × Chart (d - 1) → EuclideanSpace ℝ (Fin (d - 1)) :=
    fun z => (WithLp.ofLp z.2).2
  have hUcont : Continuous U := hstand.lip.continuous
  have hGcont : Continuous geo.transverse :=
    continuousOn_univ.mp (geo.transverse_convex.continuousOn isOpen_univ)
  have hcoordinates : Continuous (fun y : EuclideanSpace ℝ (Fin (d - 1)) =>
      geo.chart.symm (WithLp.toLp 2 (0, y))) := by
    exact geo.chart.symm.continuous.comp (by fun_prop)
  have hWcont : Continuous
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential := by
    change Continuous (fun y : EuclideanSpace ℝ (Fin (d - 1)) =>
      geo.transverse y +
        (U (geo.chart.symm (WithLp.toLp 2 (0, y))) -
          (geo.height - geo.unstable 0 + geo.transverse y)))
    exact hGcont.add
      ((hUcont.comp hcoordinates).sub (continuous_const.add hGcont))
  have hQcont : Continuous
      (fun z : Chart (d - 1) × Chart (d - 1) =>
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
          (y z) (v z)) := by
    have henergy : Continuous (fun z : EuclideanSpace ℝ (Fin (d - 1)) ×
        EuclideanSpace ℝ (Fin (d - 1)) =>
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy z.1 z.2) := by
      change Continuous (fun z : EuclideanSpace ℝ (Fin (d - 1)) ×
          EuclideanSpace ℝ (Fin (d - 1)) =>
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential z.1 +
          ‖z.2‖ ^ 2 / 2)
      exact (hWcont.comp continuous_fst).add (by fun_prop)
    have hproj : Continuous (fun z => (y z, v z)) := by
      change Continuous (fun z : Chart (d - 1) × Chart (d - 1) =>
        ((WithLp.ofLp z.1).2, (WithLp.ofLp z.2).2))
      fun_prop
    exact henergy.comp hproj
  have hclosed : IsClosed {z | (cuspPlaneData geo.chart U geo.height geo.unstable
      geo.transverse).energy (y z) (v z) ≤ K * (ε + force.positive.controls.k δ)} :=
    (isClosed_Iic.preimage hQcont)
  have hTube :
      cuspTube (cuspTransverseWell geo.transverse geo.saddleRadius)
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
        geo.unstable force.positive.controls.k Ebar ε θ K δ ⊆
      {z | (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
          (y z) (v z) ≤ K * (ε + force.positive.controls.k δ)} := by
    intro z hz
    have hz' := hz
    simp only [cuspTube, Set.mem_ofPred_eq] at hz'
    rcases hz' with ⟨hqpos, hqδ, hp, hwidth, hyY, hQ⟩
    have hqIco : q₁ z ∈ Ico 0 force.positive.controls.a₁ := by
      exact ⟨hqpos.le, lt_trans hqδ hδa₁⟩
    have hδIco : δ ∈ Ico 0 force.positive.controls.a₁ :=
      ⟨hδ.le, hδa₁⟩
    have hk : force.positive.controls.k (q₁ z) ≤
        force.positive.controls.k δ :=
      force.positive.controls.k_monotone hqIco hδIco hqδ.le
    have hΩ : ε + force.positive.controls.k (q₁ z) ≤
        ε + force.positive.controls.k δ := by linarith
    have hKnonneg : 0 ≤ K := le_trans (by norm_num) hK
    have hKΩ : K * (ε + force.positive.controls.k (q₁ z)) ≤
        K * (ε + force.positive.controls.k δ) :=
      mul_le_mul_of_nonneg_left hΩ hKnonneg
    exact le_of_lt hQ |>.trans hKΩ
  have hclosure := closure_minimal hTube hclosed
  intro z hz
  exact hclosure hz

/-- The closed tube inherits the longitudinal width inequality by continuity. -/
private theorem cuspTubeClosureWidth {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (k : ℝ → ℝ) (Ebar : ℝ → ℝ) (ε θ K δ : ℝ)
    (hδ : 0 < δ)
    (hEcont : ContinuousOn Ebar (Icc 0 δ)) :
    ∀ z ∈ closure (cuspTube (cuspTransverseWell geo.transverse geo.saddleRadius)
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
      geo.unstable k Ebar ε θ K δ),
      |(WithLp.ofLp z.2).1 ^ 2 / 2 - geo.unstable (WithLp.ofLp z.1).1 -
          Ebar (WithLp.ofLp z.1).1| ≤
        θ * (ε + geo.unstable (WithLp.ofLp z.1).1) := by
  let clamp : ℝ → ℝ := fun t => max 0 (min t δ)
  have hclampCont : Continuous clamp := by
    dsimp [clamp]
    exact continuous_const.max (continuous_id.min continuous_const)
  have hclampRange : ∀ t, clamp t ∈ Icc 0 δ := by
    intro t
    dsimp [clamp]
    constructor
    · exact le_max_left _ _
    · exact max_le_iff.mpr ⟨hδ.le, min_le_right _ _⟩
  have hEext : Continuous (fun t => Ebar (clamp t)) :=
    hEcont.comp_continuous hclampCont hclampRange
  have hfcont : Continuous geo.unstable :=
    continuousOn_univ.mp (geo.unstable_convex.continuousOn isOpen_univ)
  let q₁ : Chart (d - 1) × Chart (d - 1) → ℝ := fun z => (WithLp.ofLp z.1).1
  let p₁ : Chart (d - 1) × Chart (d - 1) → ℝ := fun z => (WithLp.ofLp z.2).1
  have hqcont : Continuous q₁ := by fun_prop
  have hpcont : Continuous p₁ := by fun_prop
  have hEcomp : Continuous (fun z => Ebar (clamp (q₁ z))) := hEext.comp hqcont
  have hfcomp : Continuous (fun z => geo.unstable (q₁ z)) := hfcont.comp hqcont
  have hpSq : Continuous (fun z => (p₁ z) ^ 2 / 2) := (hpcont.pow 2).div_const 2
  have hFcont : Continuous (fun z =>
      |(p₁ z) ^ 2 / 2 - geo.unstable (q₁ z) - Ebar (clamp (q₁ z))|) :=
    (hpSq.sub hfcomp |>.sub hEcomp).abs
  have hRcont : Continuous (fun z => θ * (ε + geo.unstable (q₁ z))) := by
    fun_prop
  have hclosed : IsClosed {z | |(p₁ z) ^ 2 / 2 - geo.unstable (q₁ z) -
      Ebar (clamp (q₁ z))| ≤ θ * (ε + geo.unstable (q₁ z))} :=
    isClosed_le hFcont hRcont
  have hTube :
      cuspTube (cuspTransverseWell geo.transverse geo.saddleRadius)
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
        geo.unstable k Ebar ε θ K δ ⊆
      {z | |(p₁ z) ^ 2 / 2 - geo.unstable (q₁ z) - Ebar (clamp (q₁ z))| ≤
        θ * (ε + geo.unstable (q₁ z))} := by
    intro z hz
    have hz' := hz
    simp only [cuspTube, Set.mem_ofPred_eq] at hz'
    rcases hz' with ⟨hqpos, hqδ, hp, hwidth, hy, hQ⟩
    have hclamp : clamp (q₁ z) = q₁ z := by
      change max 0 (min (WithLp.fst z.1) δ) = WithLp.fst z.1
      calc
        max 0 (min (WithLp.fst z.1) δ) = max 0 (WithLp.fst z.1) :=
          congrArg (max 0) (min_eq_left hqδ.le)
        _ = WithLp.fst z.1 := max_eq_right hqpos.le
    change |(p₁ z) ^ 2 / 2 - geo.unstable (q₁ z) - Ebar (clamp (q₁ z))| ≤
      θ * (ε + geo.unstable (q₁ z))
    rw [hclamp]
    exact le_of_lt hwidth
  have hclosure := closure_minimal hTube hclosed
  intro z hz
  have hcoords := cuspTubeClosureCoordinates hd U qa qb geo k Ebar ε θ K δ hz
  have hclamp : clamp (q₁ z) = q₁ z := by
    change max 0 (min (WithLp.fst z.1) δ) = WithLp.fst z.1
    calc
      max 0 (min (WithLp.fst z.1) δ) = max 0 (WithLp.fst z.1) :=
        congrArg (max 0) (min_eq_left hcoords.1.2)
      _ = WithLp.fst z.1 := max_eq_right hcoords.1.1
  have hzclosed := hclosure hz
  change |(WithLp.ofLp z.2).1 ^ 2 / 2 - geo.unstable (WithLp.ofLp z.1).1 -
      Ebar (clamp ((WithLp.ofLp z.1).1))| ≤
    θ * (ε + geo.unstable (WithLp.ofLp z.1).1) at hzclosed
  rw [hclamp] at hzclosed
  exact hzclosed

private theorem cuspExitPotentialGapInterval {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1} {U : Pos d → ℝ}
    {qa qb : Pos d} (geo : CuspGeometrySeparation hd U qa qb)
    (lam : ℝ) (hlam : lam < geo.height) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < geo.radius ∧
      ∀ t ∈ Icc 0 ρ,
        geo.unstable t ≤ geo.saddleRadius ∧
          geo.unstable t + geo.modulus (geo.unstable t) < geo.height - lam := by
  have hgap : 0 < geo.height - lam := sub_pos.mpr hlam
  let b : ℝ := min geo.saddleRadius ((geo.height - lam) * 8 / 9)
  have hb : 0 < b := by
    dsimp [b]
    apply lt_min geo.saddleRadius_pos
    positivity
  have hfcontinuous : Continuous geo.unstable :=
    continuousOn_univ.mp (geo.unstable_convex.continuousOn isOpen_univ)
  have hevent : ∀ᶠ t : ℝ in nhds 0, geo.unstable t ∈ Iio b :=
    hfcontinuous.continuousAt.eventually
      (Iio_mem_nhds (by rw [geo.unstable_zero]; exact hb))
  obtain ⟨r, hr, hnear⟩ := Metric.eventually_nhds_iff.mp hevent
  let ρ : ℝ := min (geo.radius / 2) (r / 2)
  have hρ : 0 < ρ := by
    dsimp [ρ]
    exact lt_min (by linarith [geo.radius_pos]) (by linarith [hr])
  have hρr : ρ < r := by
    dsimp [ρ]
    linarith [min_le_right (geo.radius / 2) (r / 2), hr]
  have hρradius : ρ < geo.radius := by
    dsimp [ρ]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith [geo.radius_pos])
  refine ⟨ρ, hρ, hρradius, ?_⟩
  intro t ht
  have hdist : dist t 0 < r := by
    simpa [Real.dist_eq, abs_of_nonneg ht.1] using lt_of_le_of_lt ht.2 hρr
  have hft : geo.unstable t < b := hnear hdist
  have hftSaddle : geo.unstable t ≤ geo.saddleRadius :=
    le_of_lt (lt_of_lt_of_le hft (min_le_left _ _))
  have hmodulus := geo.modulus_eighth (geo.unstable t)
    ⟨geo.unstable_nonneg t, hftSaddle⟩
  refine ⟨hftSaddle, ?_⟩
  have hftgap : geo.unstable t < (geo.height - lam) * 8 / 9 :=
    lt_of_lt_of_le hft (min_le_right _ _)
  nlinarith

private lemma cuspExitSmallPowerCost (a c p η : ℝ) (hp : 0 < p) (hη : 0 < η) :
    ∃ ρ, 0 < ρ ∧ ∀ x ∈ Ioo 0 ρ, a * x + c * x ^ p < η := by
  have hpcont : ContinuousAt (fun x : ℝ => x ^ p) 0 :=
    Real.continuousAt_rpow_const 0 p (Or.inr hp.le)
  have hcont : ContinuousAt (fun x : ℝ => a * x + c * x ^ p) 0 := by
    exact (continuousAt_const.mul continuousAt_id).add (continuousAt_const.mul hpcont)
  have hlim : Tendsto (fun x : ℝ => a * x + c * x ^ p) (nhds 0) (nhds 0) := by
    simpa [hp.ne'] using hcont.tendsto
  have hevent : ∀ᶠ x : ℝ in nhds 0, a * x + c * x ^ p ∈ Iio η :=
    hlim.eventually (Iio_mem_nhds hη)
  obtain ⟨r, hr, hnear⟩ := Metric.eventually_nhds_iff.mp hevent
  refine ⟨r / 2, by linarith, ?_⟩
  intro x hx
  apply hnear
  have hxlt : x < r := lt_of_lt_of_le hx.2 (by linarith [hr])
  simpa [Real.dist_eq, abs_of_pos hx.1] using hxlt

private def cuspExitGeometryData {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1} {U : Pos d → ℝ}
    {qa qb : Pos d} (geo : CuspGeometrySeparation hd U qa qb) : CuspGeometryData hd U where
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

private theorem cuspExitClosureYBounds {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1} {U : Pos d → ℝ}
    {qa qb : Pos d} (geo : CuspGeometrySeparation hd U qa qb) :
    closure (cuspTransverseWell geo.transverse geo.saddleRadius) ⊆ geo.transverseDomain ∧
      ∀ y ∈ closure (cuspTransverseWell geo.transverse geo.saddleRadius),
        geo.transverse y ≤ geo.saddleRadius := by
  let Y := cuspTransverseWell geo.transverse geo.saddleRadius
  have hYsub : Y ⊆ {y | geo.transverse y < geo.compactRadius} := by
    intro y hy
    change geo.transverse y < geo.saddleRadius at hy
    exact lt_of_lt_of_le hy geo.saddleRadius_le
  have hdomain := (closure_mono hYsub).trans geo.compactSublevel_subset
  have hGcont : Continuous geo.transverse :=
    continuousOn_univ.mp (geo.transverse_convex.continuousOn isOpen_univ)
  have hclosed : IsClosed {y | geo.transverse y ≤ geo.saddleRadius} :=
    isClosed_le hGcont continuous_const
  have hbound : Y ⊆ {y | geo.transverse y ≤ geo.saddleRadius} := by
    intro y hy
    change geo.transverse y < geo.saddleRadius at hy
    exact hy.le
  exact ⟨hdomain, closure_minimal hbound hclosed⟩

private theorem cuspExitPlaneEnergyLower {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1} {U : Pos d → ℝ}
    {qa qb : Pos d} (geo : CuspGeometrySeparation hd U qa qb) :
    ∀ y ∈ closure (cuspTransverseWell geo.transverse geo.saddleRadius),
      0 ≤ (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential y ∧
        0 ≤ geo.transverse y ∧
        7 * geo.transverse y / 8 ≤
          (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential y := by
  have hplane := cuspPlaneProfileComparison hd U (cuspExitGeometryData geo)
  have hYdomain := (cuspExitClosureYBounds geo).1
  have hYbound := (cuspExitClosureYBounds geo).2
  intro y hy
  have hyD := hYdomain hy
  have hG := hYbound y hy
  have hGnonneg := geo.transverse_nonneg y
  have hsplit := hplane.1 y hyD
  have hmod := geo.modulus_eighth (geo.transverse y) ⟨hGnonneg, hG⟩
  have habs := abs_le.mp hsplit
  have hRlower : -geo.transverse y / 8 ≤
      cuspRemainder geo.chart U geo.height geo.unstable geo.transverse 0 y := by
    have hfirst := habs.1
    dsimp [cuspExitGeometryData, cuspPlaneData] at hfirst hmod
    nlinarith
  have hpot :
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential y =
        geo.transverse y +
          cuspRemainder geo.chart U geo.height geo.unstable geo.transverse 0 y := by
    simp [cuspPlaneData]
  have hlow : 7 * geo.transverse y / 8 ≤
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential y := by
    rw [hpot]
    nlinarith [hRlower]
  exact ⟨le_trans (by positivity) hlow, hGnonneg, hlow⟩

private theorem cuspExitPlaneEnergyContinuous {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1} {U : Pos d → ℝ}
    {qa qb : Pos d} (geo : CuspGeometrySeparation hd U qa qb)
    (hstand : GKEK.Standing U qa qb) :
    Continuous (fun z : EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1)) =>
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy z.1 z.2) := by
  have hUcont : Continuous U := hstand.lip.continuous
  have hGcont : Continuous geo.transverse :=
    continuousOn_univ.mp (geo.transverse_convex.continuousOn isOpen_univ)
  have hcoord : Continuous (fun y : EuclideanSpace ℝ (Fin (d - 1)) =>
      geo.chart.symm (WithLp.toLp 2 (0, y))) := by
    exact geo.chart.symm.continuous.comp (by fun_prop)
  have hW : Continuous
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential := by
    change Continuous (fun y : EuclideanSpace ℝ (Fin (d - 1)) =>
      geo.transverse y +
        (U (geo.chart.symm (WithLp.toLp 2 (0, y))) -
          (geo.height - geo.unstable 0 + geo.transverse y)))
    exact hGcont.add ((hUcont.comp hcoord).sub (continuous_const.add hGcont))
  change Continuous (fun z : EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1)) =>
    (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential z.1 +
      ‖z.2‖ ^ 2 / 2)
  exact (hW.comp continuous_fst).add (by fun_prop)

private theorem cuspExitHamiltonianIdentity {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1} {U : Pos d → ℝ}
    {qa qb : Pos d} (geo : CuspGeometrySeparation hd U qa qb)
    (s : ℝ) (y v : EuclideanSpace ℝ (Fin (d - 1))) (p : ℝ) :
    ham U (cuspChartPhase geo.chart s y p v) =
      geo.height + (p ^ 2 / 2 - geo.unstable s) +
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy y v +
        cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y := by
  have hprod : ‖WithLp.toLp 2 (p, v)‖ = Real.sqrt (‖p‖ ^ 2 + ‖v‖ ^ 2) := by
    rw [WithLp.prod_norm_eq_add (by norm_num)]
    norm_num [Real.sqrt_eq_rpow]
  have hnormprod : ‖WithLp.toLp 2 (p, v)‖ ^ 2 = p ^ 2 + ‖v‖ ^ 2 := by
    rw [hprod, Real.sq_sqrt]
    · simp [Real.norm_eq_abs, sq_abs]
    · positivity
  simp [ham, Phase.q, Phase.p, cuspChartPhase, Phase.mk, cuspPlaneData,
    cuspRemainder, cuspMixedRemainder, hnormprod]
  ring

private theorem cuspExitTubeCompactContainer {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (hstand : GKEK.Standing U qa qb)
    (force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y))
    (Ebar : ℝ → ℝ) (ε θ K δ c₀ C₀ : ℝ)
    (hε : 0 < ε) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hc₀C₀ : c₀ ≤ C₀)
    (hK : 1 ≤ K) (hδ : 0 < δ) (hδa₁ : δ < force.positive.controls.a₁)
    (hθsmall : θ ≤ c₀ / 4) (hkδ : 0 ≤ force.positive.controls.k δ)
    (hspeed : ∀ t ∈ Icc 0 δ,
      c₀ * (ε + geo.unstable t) ≤ 2 * (Ebar t + geo.unstable t) ∧
        2 * (Ebar t + geo.unstable t) ≤ C₀ * (ε + geo.unstable t))
    (hfsmall : ∀ t ∈ Icc 0 δ, geo.unstable t ≤ geo.saddleRadius) :
    IsCompact (closure (cuspTube (cuspTransverseWell geo.transverse geo.saddleRadius)
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
      geo.unstable force.positive.controls.k Ebar ε θ K δ)) := by
  let Y := cuspTransverseWell geo.transverse geo.saddleRadius
  let Q := (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
  let tube := cuspTube Y Q geo.unstable force.positive.controls.k Ebar ε θ K δ
  let tcut : ℝ := K * (ε + force.positive.controls.k δ)
  let M : ℝ := Real.sqrt (2 * C₀ * (ε + geo.saddleRadius))
  let V : ℝ := Real.sqrt (2 * tcut)
  have htcut : 0 ≤ tcut := by
    dsimp [tcut]
    exact mul_nonneg (by linarith) (add_nonneg hε.le hkδ)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hMsq : M ^ 2 = 2 * C₀ * (ε + geo.saddleRadius) := by
    dsimp [M]
    have harg : 0 ≤ 2 * C₀ * (ε + geo.saddleRadius) :=
      mul_nonneg (mul_nonneg (by norm_num) hC₀.le)
        (add_nonneg hε.le geo.saddleRadius_pos.le)
    rw [Real.sq_sqrt harg]
  have hVsq : V ^ 2 = 2 * tcut := by
    dsimp [V]
    rw [Real.sq_sqrt (mul_nonneg (by norm_num) htcut)]
  have hYsub : Y ⊆ {y | geo.transverse y < geo.compactRadius} := by
    intro y hy
    change geo.transverse y < geo.saddleRadius at hy
    exact lt_of_lt_of_le hy geo.saddleRadius_le
  have hYcompact : IsCompact (closure Y) :=
    geo.compactSublevel.of_isClosed_subset isClosed_closure (closure_mono hYsub)
  have hcoords (z : Chart (d - 1) × Chart (d - 1))
      (hz : z ∈ closure tube) :=
    cuspTubeClosureCoordinates hd U qa qb geo force.positive.controls.k Ebar ε θ K δ hz
  have hspeed' (z : Chart (d - 1) × Chart (d - 1)) (hz : z ∈ closure tube) :=
    cuspTubeClosureSpeedBounds hd U qa qb geo force.positive.controls.k Ebar ε θ K δ c₀ C₀
      hε hc₀ hθsmall hc₀C₀ hspeed z hz
  have hQ (z : Chart (d - 1) × Chart (d - 1)) (hz : z ∈ closure tube) :=
    cuspTubeClosureTransverseEnergy hd U qa qb geo hstand force Ebar ε θ K δ
      hK hδ hδa₁ z hz
  let pack : (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → Chart (d - 1) × Chart (d - 1) :=
    fun w => (WithLp.toLp 2 w.1, WithLp.toLp 2 w.2)
  let D : Set ((ℝ × EuclideanSpace ℝ (Fin (d - 1))) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    (Icc 0 δ ×ˢ closure Y) ×ˢ (Icc 0 M ×ˢ Metric.closedBall 0 V)
  have hDcompact : IsCompact D := by
    dsimp [D]
    exact (isCompact_Icc.prod hYcompact).prod
      (isCompact_Icc.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) V))
  have hpack : Continuous pack := by fun_prop
  let Kbox := pack '' D
  have hKbox : IsCompact Kbox := hDcompact.image hpack
  have hTube : tube ⊆ Kbox := by
    intro z hz
    have hzcl : z ∈ closure tube := subset_closure hz
    have hcoord := hcoords z hzcl
    have hs := hspeed' z hzcl
    rcases hs with ⟨hqpos, hqδ, hp, hlow, hupp⟩
    have hq := hcoord.1
    have hy := hcoord.2
    have hsp : (WithLp.ofLp z.2).1 ≤ M := by
      apply (sq_le_sq₀ hp hM).mp
      have hu := hupp
      have hf := hfsmall (WithLp.ofLp z.1).1 hq
      dsimp [M]
      calc
        (WithLp.ofLp z.2).1 ^ 2 ≤ 2 * C₀ * (ε + geo.unstable (WithLp.ofLp z.1).1) := hu
        _ ≤ 2 * C₀ * (ε + geo.saddleRadius) := by gcongr
        _ = (Real.sqrt (2 * C₀ * (ε + geo.saddleRadius))) ^ 2 := hMsq.symm
    have hQbound := hQ z hzcl
    have hplane := (cuspExitPlaneEnergyLower geo) (WithLp.ofLp z.1).2 hy
    have hvSq : ‖(WithLp.ofLp z.2).2‖ ^ 2 ≤ 2 * tcut := by
      have hQ' : (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential
          (WithLp.ofLp z.1).2 + ‖(WithLp.ofLp z.2).2‖ ^ 2 / 2 ≤
            K * (ε + force.positive.controls.k δ) := by
        simpa [Q, cuspPlaneData] using hQbound
      have hvhalf : ‖(WithLp.ofLp z.2).2‖ ^ 2 / 2 ≤
          K * (ε + force.positive.controls.k δ) := by
        linarith [hQ', hplane.1]
      have hvbound : ‖(WithLp.ofLp z.2).2‖ ^ 2 ≤
          2 * (K * (ε + force.positive.controls.k δ)) := by
        calc
          ‖(WithLp.ofLp z.2).2‖ ^ 2 =
              2 * (‖(WithLp.ofLp z.2).2‖ ^ 2 / 2) := by ring
          _ ≤ 2 * (K * (ε + force.positive.controls.k δ)) :=
            mul_le_mul_of_nonneg_left hvhalf (by norm_num)
      simpa [tcut] using hvbound
    have hvNorm : ‖(WithLp.ofLp z.2).2‖ ≤ V := by
      apply (sq_le_sq₀ (norm_nonneg _) hV).mp
      calc
        ‖(WithLp.ofLp z.2).2‖ ^ 2 ≤ 2 * tcut := hvSq
        _ = V ^ 2 := hVsq.symm
    change z ∈ pack '' D
    refine ⟨(((WithLp.ofLp z.1).1, (WithLp.ofLp z.1).2),
      ((WithLp.ofLp z.2).1, (WithLp.ofLp z.2).2)), ?_, ?_⟩
    · dsimp [D]
      exact ⟨⟨hq, hy⟩, ⟨⟨hp, hsp⟩,
        by simpa [Metric.mem_closedBall, dist_zero_right] using hvNorm⟩⟩
    · change (WithLp.toLp 2 (WithLp.ofLp z.1), WithLp.toLp 2 (WithLp.ofLp z.2)) = z
      rw [WithLp.toLp_ofLp, WithLp.toLp_ofLp]
  have hclosure : closure tube ⊆ Kbox := closure_minimal hTube hKbox.isClosed
  exact hKbox.of_isClosed_subset isClosed_closure hclosure

private theorem cuspExitTubeBoundaryNonempty {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y))
    (Ebar : ℝ → ℝ) (ε θ K δ : ℝ)
    (hε : 0 < ε) (hθ : 0 < θ) (hK : 1 ≤ K) (hδ : 0 < δ)
    (hδa₁ : δ < force.positive.controls.a₁)
    (hEcont : ContinuousOn Ebar (Icc 0 δ))
    (hspeed : ∀ t ∈ Icc 0 δ,
      0 < geo.unstable t + Ebar t) :
    {z | z ∈ closure (cuspTube (cuspTransverseWell geo.transverse geo.saddleRadius)
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
      geo.unstable force.positive.controls.k Ebar ε θ K δ) ∧
      (WithLp.ofLp z.1).1 = δ}.Nonempty := by
  let clamp : ℝ → ℝ := fun t => max 0 (min t δ)
  have hclampCont : Continuous clamp := by
    dsimp [clamp]
    exact continuous_const.max (continuous_id.min continuous_const)
  have hclampRange : ∀ t, clamp t ∈ Icc 0 δ := by
    intro t
    dsimp [clamp]
    exact ⟨le_max_left _ _, (max_le_iff.mpr ⟨hδ.le, min_le_right _ _⟩)⟩
  have hEext : Continuous (fun t => Ebar (clamp t)) :=
    hEcont.comp_continuous hclampCont hclampRange
  have hfcont : Continuous geo.unstable :=
    continuousOn_univ.mp (geo.unstable_convex.continuousOn isOpen_univ)
  have hradbase : Continuous (fun t : ℝ => Ebar (clamp t) + geo.unstable t) :=
    hEext.add hfcont
  have hradcont : Continuous (fun t : ℝ => 2 * (Ebar (clamp t) + geo.unstable t)) :=
    continuous_const.mul hradbase
  have hrootcont : Continuous
      (fun t : ℝ => Real.sqrt (2 * (Ebar (clamp t) + geo.unstable t))) :=
    Real.continuous_sqrt.comp hradcont
  let path : ℝ → Chart (d - 1) × Chart (d - 1) := fun t =>
    cuspChartPoint t 0 (Real.sqrt (2 * (Ebar (clamp t) + geo.unstable t))) 0
  have hpath : Continuous path := by
    dsimp [path, cuspChartPoint]
    have hq : Continuous (fun t : ℝ => WithLp.toLp 2 (t, (0 : EuclideanSpace ℝ (Fin (d - 1))))) :=
      (WithLp.prod_continuous_toLp 2 ℝ _).comp (continuous_id.prodMk continuous_const)
    have hp : Continuous (fun t : ℝ =>
        WithLp.toLp 2 (Real.sqrt (2 * (Ebar (clamp t) + geo.unstable t)),
          (0 : EuclideanSpace ℝ (Fin (d - 1))))) :=
      (WithLp.prod_continuous_toLp 2 ℝ _).comp (hrootcont.prodMk continuous_const)
    exact hq.prodMk hp
  have hδcl : δ ∈ closure (Ioo 0 δ) := by
    rw [closure_Ioo (a := (0 : ℝ)) (b := δ) (ne_of_lt hδ)]
    exact ⟨hδ.le, le_rfl⟩
  have hImage : path '' closure (Ioo 0 δ) ⊆ closure (path '' Ioo 0 δ) :=
    image_closure_subset_closure_image (s := Ioo 0 δ) hpath
  have hpathδ : path δ ∈ closure (path '' Ioo 0 δ) := hImage ⟨δ, hδcl, rfl⟩
  have hUorigin : U (geo.chart.symm (WithLp.toLp 2 (0, 0))) = geo.height := by
    have hzero := geo.split 0 (by
      constructor <;> linarith [geo.radius_pos]) 0 geo.zero_mem_transverseDomain
    simp only [geo.unstable_zero, geo.transverse_zero, geo.modulus_zero] at hzero
    rcases abs_le.mp hzero with ⟨hlo, hhi⟩
    linarith
  have hQorigin :
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy 0 0 = 0 := by
    simp [cuspPlaneData, cuspRemainder, geo.unstable_zero, geo.transverse_zero, hUorigin]
  have hpathImage : path '' Ioo 0 δ ⊆ cuspTube
      (cuspTransverseWell geo.transverse geo.saddleRadius)
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
      geo.unstable force.positive.controls.k Ebar ε θ K δ := by
    rintro z ⟨t, ht, rfl⟩
    have hclamp : clamp t = t := by
      dsimp [clamp]
      rw [min_eq_left ht.2.le, max_eq_right ht.1.le]
    have hspos : 0 < geo.unstable t + Ebar t := hspeed t ⟨ht.1.le, ht.2.le⟩
    have hsum : 0 < Ebar t + geo.unstable t := by linarith
    have hrad : 0 < 2 * (Ebar t + geo.unstable t) := by positivity
    have hp : 0 < Real.sqrt (2 * (Ebar t + geo.unstable t)) :=
      Real.sqrt_pos.2 hrad
    have hpsq : (Real.sqrt (2 * (Ebar t + geo.unstable t))) ^ 2 =
        2 * (Ebar t + geo.unstable t) := by
      exact Real.sq_sqrt hrad.le
    have hT : t ∈ Ico 0 force.positive.controls.a₁ :=
      ⟨ht.1.le, lt_trans ht.2 hδa₁⟩
    have h0 : (0 : ℝ) ∈ Ico 0 force.positive.controls.a₁ :=
      ⟨le_rfl, force.positive.controls.a₁_pos⟩
    have hk : 0 ≤ force.positive.controls.k t := by
      rw [← force.positive.controls.k_zero]
      exact force.positive.controls.k_monotone h0 hT ht.1.le
    have hKpos : 0 < K := by linarith
    have hqδ : t < δ := ht.2
    have hQsmall : 0 < K * (ε + force.positive.controls.k t) :=
      mul_pos hKpos (add_pos_of_pos_of_nonneg hε hk)
    have hθrange : 0 < θ * (ε + geo.unstable t) :=
      mul_pos hθ (add_pos_of_pos_of_nonneg hε (geo.unstable_nonneg t))
    have hY : (0 : EuclideanSpace ℝ (Fin (d - 1))) ∈
        cuspTransverseWell geo.transverse geo.saddleRadius := by
      change geo.transverse 0 < geo.saddleRadius
      rw [geo.transverse_zero]
      exact geo.saddleRadius_pos
    have hmem : path t ∈ cuspTube
        (cuspTransverseWell geo.transverse geo.saddleRadius)
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
        geo.unstable force.positive.controls.k Ebar ε θ K δ := by
      simp only [cuspTube, Set.mem_ofPred_eq, path, cuspChartPoint]
      refine ⟨ht.1, hqδ, ?_, ?_, hY, ?_⟩
      · rw [hclamp]
        exact hp
      · rw [hclamp, hpsq]
        have hcancel : 2 * (Ebar t + geo.unstable t) / 2 -
            geo.unstable t - Ebar t = 0 := by ring
        rw [hcancel, abs_zero]
        exact hθrange
      · rw [hQorigin]
        exact hQsmall
    exact hmem
  have hpathδ' : path δ ∈ closure (cuspTube
      (cuspTransverseWell geo.transverse geo.saddleRadius)
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
      geo.unstable force.positive.controls.k Ebar ε θ K δ) :=
    closure_mono hpathImage hpathδ
  refine ⟨path δ, hpathδ', ?_⟩
  simp [path, cuspChartPoint, clamp]

private theorem cuspExitPositiveParameterRadius {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} {qa qb : Pos d}
    (geo : CuspGeometrySeparation hd U qa qb)
    (hsharp : Filter.Tendsto (fun t : ℝ => geo.unstable t / t ^ 2)
      (nhdsWithin 0 (Ioi 0)) atTop) :
    ∃ ρ > 0, ∀ δ ∈ Ioo 0 ρ,
      0 < geo.unstable δ ∧ 0 < cuspProfileAction geo.unstable δ := by
  have hgEventually : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), 0 < geo.unstable t := by
    filter_upwards [hsharp.eventually_gt_atTop 0, self_mem_nhdsWithin] with t hr ht
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
    have hr' : 0 < geo.unstable t / t ^ 2 := by simpa using hr
    exact (div_pos_iff_of_pos_right ht2).mp hr'
  have hDscale := (profileLossScale geo.unstable geo.unstable_convex
    geo.unstable_nonneg geo.unstable_zero hsharp).1
  have hDEventually : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
      0 < cuspProfileAction geo.unstable t := by
    filter_upwards [hDscale.eventually_gt_atTop 0, self_mem_nhdsWithin] with t hr ht
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
    exact (div_pos_iff_of_pos_right ht2).mp hr
  have hboth := hgEventually.and hDEventually
  have hboth' : ∀ᶠ t : ℝ in nhds 0,
      t ∈ Ioi 0 → 0 < geo.unstable t ∧ 0 < cuspProfileAction geo.unstable t :=
    eventually_nhdsWithin_iff.mp hboth
  obtain ⟨r, hr, hnear⟩ := Metric.eventually_nhds_iff.mp hboth'
  refine ⟨r / 2, by linarith, ?_⟩
  intro δ hδ
  have hdist : dist δ 0 < r := by
    simpa [Real.dist_eq, abs_of_pos hδ.1] using (lt_of_lt_of_le hδ.2 (by linarith [hr]))
  exact hnear hdist hδ.1

private lemma cuspExitRpowAddBound (x y p : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) :
    (x + y) ^ p ≤ 2 ^ p * (x ^ p + y ^ p) := by
  have hsum : x + y ≤ 2 * max x y := by
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy]
      linarith
    · rw [max_eq_left hyx]
      linarith
  calc
    (x + y) ^ p ≤ (2 * max x y) ^ p := Real.rpow_le_rpow (add_nonneg hx hy) hsum hp
    _ = 2 ^ p * (max x y) ^ p := Real.mul_rpow (by norm_num) (le_max_of_le_left hx)
    _ = 2 ^ p * max (x ^ p) (y ^ p) := by rw [Real.rpow_max hx hy hp]
    _ ≤ 2 ^ p * (x ^ p + y ^ p) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) p)
      exact max_le_add_of_nonneg (Real.rpow_nonneg hx p) (Real.rpow_nonneg hy p)

set_option maxHeartbeats 400000 in
-- The rpow estimates involve nested nonlinear bounds beyond Lean's default heartbeat budget.
private theorem cuspExitRemainderUpper {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} {qa qb : Pos d}
    (geo : CuspGeometrySeparation hd U qa qb) (hstand : GKEK.Standing U qa qb)
    (force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y))
    (Cexit K ε δ : ℝ) (hK : 1 ≤ K)
    (hCexit : Cexit = 2 ^ force.positive.controls.b * 2 ^ force.positive.controls.b)
    (hε : 0 ≤ ε) (hδ : 0 < δ) (hδa₁ : δ < force.positive.controls.a₁)
    (y v : EuclideanSpace ℝ (Fin (d - 1)))
    (hy : y ∈ closure (cuspTransverseWell geo.transverse geo.saddleRadius))
    (hQ : (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy y v ≤
      K * (ε + force.positive.controls.k δ)) :
    cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse δ y ≤
      (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
        Cexit * force.positive.controls.C_R * K ^ force.positive.controls.b * δ *
          (ε ^ force.positive.controls.b +
            force.positive.controls.k δ ^ force.positive.controls.b) := by
  have hkδ : 0 < force.positive.controls.k δ :=
    force.positive.controls.k_pos δ ⟨hδ, hδa₁⟩
  have hplane := cuspExitPlaneEnergyLower geo y hy
  have hpotLeQ :
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential y ≤
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy y v := by
    simp only [cuspPlaneData]
    nlinarith [sq_nonneg ‖v‖]
  have hQnonneg :
      0 ≤ (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy y v :=
    le_trans hplane.1 hpotLeQ
  have hGle : geo.transverse y ≤ 2 *
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy y v := by
    nlinarith [hplane.2.2, hpotLeQ]
  have hGpow : geo.transverse y ^ force.positive.controls.b ≤
      Cexit * K ^ force.positive.controls.b *
        (ε ^ force.positive.controls.b +
          force.positive.controls.k δ ^ force.positive.controls.b) := by
    have hfirst := Real.rpow_le_rpow (geo.transverse_nonneg y) hGle
      force.positive.controls.b_pos.le
    have hbase : 2 * (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy y v ≤
        2 * (K * (ε + force.positive.controls.k δ)) :=
      mul_le_mul_of_nonneg_left hQ (by norm_num)
    have hsecond := Real.rpow_le_rpow (mul_nonneg (by norm_num) hQnonneg) hbase
      force.positive.controls.b_pos.le
    have hknonneg : 0 ≤ force.positive.controls.k δ := hkδ.le
    have hsum := cuspExitRpowAddBound ε (force.positive.controls.k δ)
      force.positive.controls.b hε hknonneg force.positive.controls.b_pos.le
    have hproduct :
        (2 * (K * (ε + force.positive.controls.k δ))) ^ force.positive.controls.b =
          2 ^ force.positive.controls.b * K ^ force.positive.controls.b *
            (ε + force.positive.controls.k δ) ^ force.positive.controls.b := by
      rw [Real.mul_rpow (by norm_num) (mul_nonneg (by linarith)
        (add_nonneg hε hknonneg))]
      rw [Real.mul_rpow (by linarith) (add_nonneg hε hknonneg)]
      ring
    calc
      geo.transverse y ^ force.positive.controls.b ≤
          (2 * (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy y v) ^
            force.positive.controls.b := hfirst
      _ ≤ (2 * (K * (ε + force.positive.controls.k δ))) ^ force.positive.controls.b := hsecond
      _ = 2 ^ force.positive.controls.b * K ^ force.positive.controls.b *
          (ε + force.positive.controls.k δ) ^ force.positive.controls.b := hproduct
      _ ≤ 2 ^ force.positive.controls.b * K ^ force.positive.controls.b *
          (2 ^ force.positive.controls.b *
            (ε ^ force.positive.controls.b +
              force.positive.controls.k δ ^ force.positive.controls.b)) :=
        mul_le_mul_of_nonneg_left hsum
          (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by linarith) _))
      _ = Cexit * K ^ force.positive.controls.b *
          (ε ^ force.positive.controls.b +
            force.positive.controls.k δ ^ force.positive.controls.b) := by
        rw [hCexit]
        ring
  have hrem := cuspRemainderIncrement hd U qa qb hstand geo force δ
    ⟨hδ, hδa₁⟩ y ((cuspExitClosureYBounds geo).1 hy)
  calc
    _ ≤ |cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse δ y| :=
      le_abs_self _
    _ ≤ (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
        force.positive.controls.C_R * δ * (geo.transverse y) ^ force.positive.controls.b := hrem
    _ ≤ (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
        force.positive.controls.C_R * δ *
          (Cexit * K ^ force.positive.controls.b *
            (ε ^ force.positive.controls.b +
              force.positive.controls.k δ ^ force.positive.controls.b)) := by
      gcongr
      exact mul_nonneg force.positive.controls.C_R_nonneg hδ.le
    _ = _ := by ring

set_option maxHeartbeats 400000 in
-- This estimate combines the tube, energy, and remainder inequalities for the Hamiltonian.
private theorem cuspExitRawHamiltonianBound {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} {qa qb : Pos d}
    (geo : CuspGeometrySeparation hd U qa qb) (hstand : GKEK.Standing U qa qb)
    (force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y))
    (γ c₂ K Cexit ε δ : ℝ) (hγ : 0 < γ) (hc₂ : 0 < c₂) (hK : 1 ≤ K)
    (hCexit : Cexit = 2 ^ force.positive.controls.b * 2 ^ force.positive.controls.b)
    (hε : 0 < ε) (hδ : 0 < δ) (hδa₁ : δ < force.positive.controls.a₁)
    (hD : 0 < cuspProfileAction geo.unstable δ)
    (hcost : K * (ε + force.positive.controls.k δ) +
      (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
      Cexit * force.positive.controls.C_R * K ^ force.positive.controls.b * δ *
        (ε ^ force.positive.controls.b +
          force.positive.controls.k δ ^ force.positive.controls.b) <
      c₂ * γ * cuspProfileAction geo.unstable δ / 4)
    (y v : EuclideanSpace ℝ (Fin (d - 1))) (p : ℝ) :
    y ∈ closure (cuspTransverseWell geo.transverse geo.saddleRadius) →
    p ^ 2 / 2 - geo.unstable δ ≤ -c₂ * γ * cuspProfileAction geo.unstable δ →
    (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy y v ≤
      K * (ε + force.positive.controls.k δ) →
    ham U (cuspChartPhase geo.chart δ y p v) ≤
      geo.height - c₂ * γ * cuspProfileAction geo.unstable δ / 2 := by
  intro hy hE hQ
  have hremUpper := cuspExitRemainderUpper geo hstand force Cexit K ε δ hK hCexit
    hε.le hδ hδa₁ y v hy hQ
  have hidentity := cuspExitHamiltonianIdentity geo δ y v p
  rw [hidentity]
  have henergy : p ^ 2 / 2 - geo.unstable δ +
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy y v +
      cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse δ y ≤
      -c₂ * γ * cuspProfileAction geo.unstable δ +
        K * (ε + force.positive.controls.k δ) +
        (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
        Cexit * force.positive.controls.C_R * K ^ force.positive.controls.b * δ *
          (ε ^ force.positive.controls.b +
            force.positive.controls.k δ ^ force.positive.controls.b) := by
    calc
      _ ≤ -c₂ * γ * cuspProfileAction geo.unstable δ +
          K * (ε + force.positive.controls.k δ) +
          cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse δ y :=
        add_le_add_left (add_le_add hE hQ)
          (cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse δ y)
      _ ≤ -c₂ * γ * cuspProfileAction geo.unstable δ +
          K * (ε + force.positive.controls.k δ) +
          (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
          Cexit * force.positive.controls.C_R * K ^ force.positive.controls.b * δ *
            (ε ^ force.positive.controls.b +
              force.positive.controls.k δ ^ force.positive.controls.b) := by
        calc
          _ = (-c₂ * γ * cuspProfileAction geo.unstable δ +
              K * (ε + force.positive.controls.k δ)) +
              cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse δ y := by ring
          _ ≤ (-c₂ * γ * cuspProfileAction geo.unstable δ +
              K * (ε + force.positive.controls.k δ)) +
              ((∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
                Cexit * force.positive.controls.C_R * K ^ force.positive.controls.b * δ *
                  (ε ^ force.positive.controls.b +
                    force.positive.controls.k δ ^ force.positive.controls.b)) :=
            add_le_add_right hremUpper _
          _ = _ := by ring
  have hsmall : 0 < c₂ * γ * cuspProfileAction geo.unstable δ := by positivity
  calc
    _ ≤ geo.height - c₂ * γ * cuspProfileAction geo.unstable δ +
        K * (ε + force.positive.controls.k δ) +
        (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
        Cexit * force.positive.controls.C_R * K ^ force.positive.controls.b * δ *
          (ε ^ force.positive.controls.b +
            force.positive.controls.k δ ^ force.positive.controls.b) := by
      linarith [henergy]
    _ ≤ geo.height - c₂ * γ * cuspProfileAction geo.unstable δ / 2 := by
      nlinarith [hcost, hsmall]

private theorem cuspExitPotentialAboveLevel {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} {qa qb : Pos d}
    (geo : CuspGeometrySeparation hd U qa qb) (lam δ ρ : ℝ)
    (hδ : 0 < δ) (hδρ : δ < ρ) (hρradius : ρ < geo.radius)
    (hpotential : geo.unstable δ ≤ geo.saddleRadius ∧
      geo.unstable δ + geo.modulus (geo.unstable δ) < geo.height - lam) :
    ∀ y ∈ closure (cuspTransverseWell geo.transverse geo.saddleRadius),
      lam < U (geo.chart.symm (WithLp.toLp 2 (δ, y))) := by
  intro y hy
  have hyG := (cuspExitClosureYBounds geo).2 y hy
  have hGnonneg := geo.transverse_nonneg y
  have hmodG := geo.modulus_eighth (geo.transverse y) ⟨hGnonneg, hyG⟩
  have hmodδ := geo.modulus_eighth (geo.unstable δ)
    ⟨geo.unstable_nonneg δ, hpotential.1⟩
  have hδpatch : δ ∈ Ioo (-geo.radius) geo.radius := by
    constructor
    · exact (neg_lt_zero.mpr geo.radius_pos).trans hδ
    · exact lt_trans hδρ hρradius
  have hsplit := geo.split δ hδpatch y ((cuspExitClosureYBounds geo).1 hy)
  have hsplitLower := (abs_le.mp hsplit).1
  have hUlower : geo.height - geo.unstable δ + geo.transverse y -
      geo.modulus (geo.unstable δ) - geo.modulus (geo.transverse y) ≤
      U (geo.chart.symm (WithLp.toLp 2 (δ, y))) := by
    linarith [hsplitLower]
  have hUlower' : geo.height - geo.unstable δ - geo.modulus (geo.unstable δ) ≤
      U (geo.chart.symm (WithLp.toLp 2 (δ, y))) := by
    calc
      _ ≤ geo.height - geo.unstable δ + geo.transverse y -
          geo.modulus (geo.unstable δ) - geo.modulus (geo.transverse y) := by
        linarith [hmodG, hGnonneg]
      _ ≤ U (geo.chart.symm (WithLp.toLp 2 (δ, y))) := hUlower
  have hgap : lam < geo.height - geo.unstable δ - geo.modulus (geo.unstable δ) := by
    linarith [hpotential.2]
  exact hgap.trans_le hUlower'

private theorem cuspExitUnstableMonotone {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1} {U : Pos d → ℝ}
    {qa qb : Pos d} (geo : CuspGeometrySeparation hd U qa qb)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : geo.unstable s ≤ geo.unstable t := by
  rcases eq_or_lt_of_le hst with hst | hst
  · subst t
    rfl
  by_cases hs0 : s = 0
  · simpa [hs0, geo.unstable_zero] using geo.unstable_nonneg t
  have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
  have hsecant := geo.unstable_convex.secant_mono (a := 0) (x := s) (y := t)
    (Set.mem_univ 0) (Set.mem_univ s) (Set.mem_univ t) (ne_of_gt hspos)
    (ne_of_gt (lt_trans hspos hst)) hst.le
  have hsecant' : geo.unstable s / s ≤ geo.unstable t / t := by
    simpa [geo.unstable_zero] using hsecant
  have hcross : geo.unstable s * t ≤ geo.unstable t * s :=
    (div_le_div_iff₀ hspos (lt_trans hspos hst)).mp hsecant'
  have hfactor : 1 ≤ t / s := (one_le_div hspos).2 hst.le
  calc
    geo.unstable s = geo.unstable s * 1 := by ring
    _ ≤ geo.unstable s * (t / s) :=
      mul_le_mul_of_nonneg_left hfactor (geo.unstable_nonneg s)
    _ ≤ geo.unstable t := by
      rw [← mul_div_assoc]
      exact (div_le_iff₀ hspos).2 hcross

set_option linter.style.longLine false in
set_option maxHeartbeats 400000 in
-- The exact frozen target is a large dependent conjunction and exceeds the default heartbeat budget.
/-- Equation (sh:eq:exit): the exit energy estimate and a fixed compact container for the exit
faces. -/
theorem cuspExitEstimate {d : ℕ} (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ) (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb) (hstand : GKEK.Standing U qa qb) (hsharp : Filter.Tendsto (fun t : ℝ => geo.unstable t / t ^ 2) (nhdsWithin 0 (Ioi 0)) atTop) (force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y)) (lam : ℝ) (hlam : lam < geo.height) (_hlevel : GKEK.IsLevel U qa qb lam) (A B : Set (Phase d)) (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B) (_hAB : Disjoint A B) (γ P : ℝ) (hγ : 0 < γ) (_hP : 0 < P) (δ₀ c₀ C₀ ε₀ c₂ thetaStar : ℝ) (Ebar : ℝ → ℝ → ℝ) (hδ₀ : 0 < δ₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hε₀ : 0 < ε₀) (hc₂ : 0 < c₂) (hthetaStar : 0 < thetaStar) (hcurve : ∀ ε ∈ Ioo 0 ε₀, Ebar ε 0 = ε * P ^ 2 / 2 ∧ ∀ t ∈ Icc 0 δ₀, HasDerivAt (Ebar ε) (γ * (ε / Real.sqrt (2 * (Ebar ε t + geo.unstable t)) - Real.sqrt (2 * (Ebar ε t + geo.unstable t)))) t) (hspeed : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 δ₀, c₀ * (ε + geo.unstable t) ≤ 2 * (Ebar ε t + geo.unstable t) ∧ 2 * (Ebar ε t + geo.unstable t) ≤ C₀ * (ε + geo.unstable t)) (_hwidth : Filter.Tendsto (fun δ => thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) (nhdsWithin 0 (Ioo 0 δ₀)) (nhds 0)) (hcalibration : 2 * thetaStar ≤ c₂ ∧ (∀ δ ∈ Ioc 0 δ₀, ∃ εδ, 0 < εδ ∧ εδ ≤ geo.unstable δ ∧ ∀ ε ∈ Ioo 0 (min ε₀ εδ), Ebar ε δ ≤ -2 * c₂ * γ * cuspProfileAction geo.unstable δ) ∧ ∀ K, 1 ≤ K → ∃ δK, 0 < δK ∧ δK ≤ min δ₀ force.positive.controls.a₁ ∧ ∀ δ ∈ Ioo 0 δK, ∃ εδ, 0 < εδ ∧ εδ ≤ geo.unstable δ ∧ ∀ ε ∈ Ioo 0 (min ε₀ εδ), thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ ≤ c₀ / 4 ∧ let Q := (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy; let Y := cuspTransverseWell geo.transverse geo.saddleRadius; let tube := cuspTube Y Q geo.unstable force.positive.controls.k (Ebar ε) ε (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) K δ; ∀ z ∈ closure tube, (WithLp.ofLp z.1).1 = δ → (WithLp.ofLp z.2).1 ^ 2 / 2 - geo.unstable δ ≤ -c₂ * γ * cuspProfileAction geo.unstable δ) : ∃ Cexit : ℝ, 0 < Cexit ∧ ∀ K, 1 ≤ K → ∃ δK, 0 < δK ∧ δK ≤ min δ₀ force.positive.controls.a₁ ∧ ∀ δ ∈ Ioo 0 δK, ∃ εδ Kδ, 0 < εδ ∧ εδ ≤ geo.unstable δ ∧ IsCompact Kδ ∧ Kδ.Nonempty ∧ Disjoint Kδ (A ∪ B) ∧ (∀ x ∈ Kδ, 0 < (WithLp.ofLp (geo.chart x.q)).1 ∧ (WithLp.ofLp (geo.chart x.q)).1 < geo.radius ∧ (WithLp.ofLp (geo.chart x.q)).2 ∈ geo.transverseDomain ∧ x.q ∉ closure geo.separatingDomain ∧ ham U x ≤ geo.height - c₂ * γ * cuspProfileAction geo.unstable δ / 2 ∧ (WithLp.ofLp (geo.chart.linearIsometryEquiv x.p)).1 ≥ Real.sqrt (c₀ * geo.unstable δ / 2)) ∧ ∀ ε ∈ Ioo 0 (min ε₀ εδ), thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ ≤ c₀ / 4 ∧ let θ := thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ; let Q := (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy; let Y := cuspTransverseWell geo.transverse geo.saddleRadius; let tube := cuspTube Y Q geo.unstable force.positive.controls.k (Ebar ε) ε θ K δ; let exitCoords : Set (Chart (d - 1) × Chart (d - 1)) := {z | z ∈ closure tube ∧ (WithLp.ofLp z.1).1 = δ}; let exitFace : Set (Phase d) := (fun z : Chart (d - 1) × Chart (d - 1) => cuspChartPhase geo.chart (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2) '' exitCoords; Ebar ε δ ≤ -2 * c₂ * γ * cuspProfileAction geo.unstable δ ∧ IsCompact exitFace ∧ exitFace.Nonempty ∧ exitFace ⊆ Kδ ∧ ∀ x ∈ exitFace, let q := WithLp.ofLp (geo.chart x.q); let p := WithLp.ofLp (geo.chart.linearIsometryEquiv x.p); q.1 = δ ∧ q.2 ∈ closure Y ∧ q.2 ∈ geo.transverseDomain ∧ x.q ∉ closure geo.separatingDomain ∧ Real.sqrt (c₀ * geo.unstable δ / 2) ≤ p.1 ∧ |p.1 ^ 2 / 2 - geo.unstable δ - Ebar ε δ| ≤ θ * (ε + geo.unstable δ) ∧ Q q.2 p.2 ≤ K * (ε + force.positive.controls.k δ) ∧ ham U x = geo.height + (p.1 ^ 2 / 2 - geo.unstable δ) + Q q.2 p.2 + cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse δ q.2 ∧ ham U x ≤ geo.height - c₂ * γ * cuspProfileAction geo.unstable δ + K * (ε + force.positive.controls.k δ) + (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) + Cexit * force.positive.controls.C_R * K ^ force.positive.controls.b * δ * (ε ^ force.positive.controls.b + force.positive.controls.k δ ^ force.positive.controls.b) := by
  classical
  let b := force.positive.controls.b
  let Cexit := (2 : ℝ) ^ b * (2 : ℝ) ^ b
  have hCexit : 0 < Cexit := by
    dsimp [Cexit]
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) b)
      (Real.rpow_pos_of_pos (by norm_num) b)
  have hCexitDef : Cexit = 2 ^ force.positive.controls.b *
      2 ^ force.positive.controls.b := by
    dsimp [Cexit, b]
  rcases hcalibration with ⟨hTheta, hFirstCalibration, hKCalibration⟩
  obtain ⟨ρPotential, hρPotential, hρPotentialRadius, hPotentialGap⟩ :=
    cuspExitPotentialGapInterval geo lam hlam
  obtain ⟨ρProfile, hρProfile, hProfilePositive⟩ :=
    cuspExitPositiveParameterRadius geo hsharp
  refine ⟨Cexit, hCexit, ?_⟩
  intro K hK
  obtain ⟨δBase, hδBase, hδBaseMin, hCalibrated⟩ := hKCalibration K hK
  let L := K + Cexit * K ^ b + 1
  have hL : 0 < L := by
    dsimp [L]
    have hKpos : 0 < K := by linarith
    have hpow : 0 ≤ K ^ b := Real.rpow_nonneg hKpos.le b
    positivity
  let η := c₂ * γ / (8 * L)
  have hη : 0 < η := by
    dsimp [η]
    positivity
  obtain ⟨δForce, hδForce, hδForcea₁, hForceSmall⟩ :=
    force.positive.exit_small η hη
  let δK := min δBase (min δForce (min ρPotential ρProfile))
  have hδK : 0 < δK := by
    dsimp [δK]
    exact lt_min hδBase (lt_min hδForce (lt_min hρPotential hρProfile))
  have hδKleBase : δK ≤ δBase := by
    dsimp [δK]
    exact min_le_left _ _
  have hδKleForce : δK ≤ δForce := by
    dsimp [δK]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hδKlePotential : δK ≤ ρPotential := by
    dsimp [δK]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδKleProfile : δK ≤ ρProfile := by
    dsimp [δK]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hδKmin : δK ≤ min δ₀ force.positive.controls.a₁ := by
    dsimp [δK]
    apply le_min
    · exact le_trans (min_le_left _ _)
        (hδBaseMin.trans (min_le_left δ₀ force.positive.controls.a₁))
    · exact le_trans hδKleForce hδForcea₁
  refine ⟨δK, hδK, hδKmin, ?_⟩
  intro δ hδ
  have hδBase' : δ ∈ Ioo 0 δBase := by
    exact ⟨hδ.1, lt_of_lt_of_le hδ.2 hδKleBase⟩
  have hδForce' : δ ∈ Ioo 0 δForce := by
    exact ⟨hδ.1, lt_of_lt_of_le hδ.2 hδKleForce⟩
  have hδPotential : δ < ρPotential := by
    exact lt_of_lt_of_le hδ.2 hδKlePotential
  have hδProfile : δ < ρProfile := by
    exact lt_of_lt_of_le hδ.2 hδKleProfile
  have hδ₀' : δ < δ₀ := by
    have hle : δK ≤ δ₀ := hδKmin.trans (min_le_left δ₀ force.positive.controls.a₁)
    exact lt_of_lt_of_le hδ.2 hle
  have hδa₁ : δ < force.positive.controls.a₁ := by
    have hle : δK ≤ force.positive.controls.a₁ :=
      hδKmin.trans (min_le_right δ₀ force.positive.controls.a₁)
    exact lt_of_lt_of_le hδ.2 hle
  have hδIoc : δ ∈ Ioc 0 δ₀ := ⟨hδ.1, hδ₀'.le⟩
  have hδIcc : δ ∈ Icc 0 δ₀ := ⟨hδ.1.le, hδ₀'.le⟩
  obtain ⟨εFirst, hεFirst, hεFirstG, hEFirst⟩ := hFirstCalibration δ hδIoc
  obtain ⟨εTube, hεTube, hεTubeG, hTubeCalibration⟩ := hCalibrated δ hδBase'
  obtain ⟨hgδ, hDδ⟩ := hProfilePositive δ ⟨hδ.1, hδProfile⟩
  have hforceRatio := hForceSmall δ hδForce'
  have hKpos : 0 < K := by linarith
  have hkδ : 0 < force.positive.controls.k δ :=
    force.positive.controls.k_pos δ ⟨hδ.1, hδa₁⟩
  have hεCoeff : 0 ≤ Cexit * force.positive.controls.C_R * K ^ b * δ := by
    exact mul_nonneg
      (mul_nonneg (mul_nonneg hCexit.le force.positive.controls.C_R_nonneg)
        (Real.rpow_nonneg hKpos.le b)) hδ.1.le
  have hεCostTarget : 0 < c₂ * γ * cuspProfileAction geo.unstable δ / 8 := by
    positivity
  obtain ⟨ρε, hρε, hεCost⟩ := cuspExitSmallPowerCost K
    (Cexit * force.positive.controls.C_R * K ^ b * δ) b
    (c₂ * γ * cuspProfileAction geo.unstable δ / 8) force.positive.controls.b_pos
    hεCostTarget
  let εδ := min εTube (min εFirst (ρε / 2))
  have hεδ : 0 < εδ := by
    dsimp [εδ]
    exact lt_min hεTube (lt_min hεFirst (by positivity))
  have hεδG : εδ ≤ geo.unstable δ :=
    le_trans (min_le_left _ _) hεTubeG
  have hεδFirst : εδ ≤ εFirst :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hεδTube : εδ ≤ εTube := min_le_left _ _
  have hεδhalf : εδ ≤ ρε / 2 := by
    dsimp [εδ]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hεδSmall : εδ ≤ ρε := by linarith [hεδhalf, hρε]
  have hhalfSmall : ρε / 2 < ρε := by
    apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    nlinarith [hρε]
  have hεδltSmall : εδ < ρε := hεδhalf.trans_lt hhalfSmall
  have hForceIntegralNonneg :
      0 ≤ (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) := by
    apply setIntegral_nonneg measurableSet_Ioc
    intro t ht
    exact force.positive.controls.F_nonneg t
      ⟨le_of_lt ht.1, lt_of_le_of_lt ht.2 hδa₁⟩
  have hkpow : 0 ≤ force.positive.controls.k δ ^ b :=
    Real.rpow_nonneg hkδ.le b
  have hforceActionEq :
      cuspProfileAction (fun t => geo.unstable (1 * t)) δ =
        cuspProfileAction geo.unstable δ := by
    congr 1
    funext t
    simp
  have hforceRatio' :
      (force.positive.controls.k δ +
        (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
        force.positive.controls.C_R * δ * force.positive.controls.k δ ^ b) /
        cuspProfileAction geo.unstable δ < η := by
    rw [← hforceActionEq]
    simpa [b] using hforceRatio
  have hforceBase :
      0 ≤ force.positive.controls.k δ +
        (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
        force.positive.controls.C_R * δ * force.positive.controls.k δ ^ b := by
    exact add_nonneg (add_nonneg hkδ.le hForceIntegralNonneg)
      (mul_nonneg (mul_nonneg force.positive.controls.C_R_nonneg hδ.1.le) hkpow)
  have hforceSmallAbsolute :
      force.positive.controls.k δ +
          (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
          force.positive.controls.C_R * δ * force.positive.controls.k δ ^ b <
        η * cuspProfileAction geo.unstable δ :=
    (div_lt_iff₀ hDδ).mp hforceRatio'
  have hLextra : 0 ≤ Cexit * K ^ b :=
    mul_nonneg hCexit.le (Real.rpow_nonneg hKpos.le b)
  have hLone : 1 ≤ L := by dsimp [L]; nlinarith [hK, hLextra]
  have hLK : K ≤ L := by
    dsimp [L]
    linarith [hLextra]
  have hLC : Cexit * K ^ b ≤ L := by
    dsimp [L]
    have hKplus : 0 ≤ K := le_of_lt hKpos
    linarith
  have hforceCost :
      K * force.positive.controls.k δ +
        (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
        Cexit * force.positive.controls.C_R * K ^ b * δ *
          force.positive.controls.k δ ^ b <
        c₂ * γ * cuspProfileAction geo.unstable δ / 8 := by
    let Rk := force.positive.controls.C_R * δ * force.positive.controls.k δ ^ b
    have hRk : 0 ≤ Rk := by
      dsimp [Rk]
      exact mul_nonneg (mul_nonneg force.positive.controls.C_R_nonneg hδ.1.le) hkpow
    have htermK := mul_le_mul_of_nonneg_right hLK hkδ.le
    have htermI :
        (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) ≤
          L * (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) := by
      calc
        _ = 1 * (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) := by ring
        _ ≤ L * (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) :=
          mul_le_mul_of_nonneg_right hLone hForceIntegralNonneg
    have htermR := mul_le_mul_of_nonneg_right hLC hRk
    have hweighted : K * force.positive.controls.k δ +
        (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
        Cexit * force.positive.controls.C_R * K ^ b * δ *
          force.positive.controls.k δ ^ b ≤
        L * (force.positive.controls.k δ +
          (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) + Rk) := by
      dsimp [Rk]
      calc
        _ = K * force.positive.controls.k δ +
            (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
            (Cexit * K ^ b) *
              (force.positive.controls.C_R * δ * force.positive.controls.k δ ^ b) := by ring
        _ ≤ L * force.positive.controls.k δ +
            L * (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
            L * (force.positive.controls.C_R * δ * force.positive.controls.k δ ^ b) := by
          exact add_le_add (add_le_add htermK htermI) htermR
        _ = L * (force.positive.controls.k δ +
            (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
            force.positive.controls.C_R * δ * force.positive.controls.k δ ^ b) := by ring
    calc
      _ ≤ L * (force.positive.controls.k δ +
          (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
          force.positive.controls.C_R * δ * force.positive.controls.k δ ^ b) := hweighted
      _ < L * (η * cuspProfileAction geo.unstable δ) :=
        mul_lt_mul_of_pos_left hforceSmallAbsolute hL
      _ = c₂ * γ * cuspProfileAction geo.unstable δ / 8 := by
        dsimp [η, L]
        field_simp
  have hεPowerCost :
      K * εδ + Cexit * force.positive.controls.C_R * K ^ b * δ * εδ ^ b <
        c₂ * γ * cuspProfileAction geo.unstable δ / 8 :=
    hεCost εδ ⟨hεδ, hεδltSmall⟩
  have hcombinedCost :
      K * (εδ + force.positive.controls.k δ) +
        (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
        Cexit * force.positive.controls.C_R * K ^ b * δ *
          (εδ ^ b + force.positive.controls.k δ ^ b) <
        c₂ * γ * cuspProfileAction geo.unstable δ / 4 := by
    calc
      _ = (K * εδ + Cexit * force.positive.controls.C_R * K ^ b * δ * εδ ^ b) +
          (K * force.positive.controls.k δ +
            (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
            Cexit * force.positive.controls.C_R * K ^ b * δ *
              force.positive.controls.k δ ^ b) := by ring
      _ < c₂ * γ * cuspProfileAction geo.unstable δ / 8 +
          c₂ * γ * cuspProfileAction geo.unstable δ / 8 := add_lt_add hεPowerCost hforceCost
      _ = c₂ * γ * cuspProfileAction geo.unstable δ / 4 := by ring
  let Q := (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
  let Y := cuspTransverseWell geo.transverse geo.saddleRadius
  let rLo := Real.sqrt (c₀ * geo.unstable δ / 2)
  let rHi := Real.sqrt (4 * C₀ * geo.unstable δ)
  let V := Real.sqrt (2 * (K * (εδ + force.positive.controls.k δ)))
  let rawSet : Set (EuclideanSpace ℝ (Fin (d - 1)) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) := {w | w.1 ∈ closure Y ∧ w.2.1 ∈ Icc rLo rHi ∧
    ‖w.2.2‖ ≤ V ∧
    w.2.1 ^ 2 / 2 - geo.unstable δ ≤
      -c₂ * γ * cuspProfileAction geo.unstable δ ∧
    Q w.1 w.2.2 ≤ K * (εδ + force.positive.controls.k δ)}
  let Φ : EuclideanSpace ℝ (Fin (d - 1)) × (ℝ × EuclideanSpace ℝ (Fin (d - 1))) →
      Phase d := fun w => cuspChartPhase geo.chart δ w.1 w.2.1 w.2.2
  let Kδ : Set (Phase d) := Φ '' rawSet
  have hrLoArg : 0 < c₀ * geo.unstable δ / 2 := by positivity
  have hrHiArg : 0 < 4 * C₀ * geo.unstable δ := by positivity
  have hVArg : 0 < 2 * (K * (εδ + force.positive.controls.k δ)) := by positivity
  have hrLo : 0 < rLo := by dsimp [rLo]; exact Real.sqrt_pos.2 hrLoArg
  have hrHi : 0 < rHi := by dsimp [rHi]; exact Real.sqrt_pos.2 hrHiArg
  have hV : 0 < V := by dsimp [V]; exact Real.sqrt_pos.2 hVArg
  have hYbounds := cuspExitClosureYBounds geo
  have hYcompact : IsCompact (closure Y) := by
    have hYsub : Y ⊆ {y | geo.transverse y < geo.compactRadius} := by
      intro y hy
      change geo.transverse y < geo.saddleRadius at hy
      exact lt_of_lt_of_le hy geo.saddleRadius_le
    exact geo.compactSublevel.of_isClosed_subset isClosed_closure (closure_mono hYsub)
  have hPlaneContinuous := cuspExitPlaneEnergyContinuous geo hstand
  have hQrawContinuous : Continuous (fun w : EuclideanSpace ℝ (Fin (d - 1)) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1))) => Q w.1 w.2.2) := by
    have hcoords : Continuous (fun w : EuclideanSpace ℝ (Fin (d - 1)) ×
        (ℝ × EuclideanSpace ℝ (Fin (d - 1))) => (w.1, w.2.2)) := by fun_prop
    exact hPlaneContinuous.comp hcoords
  have hyContinuous : Continuous (fun w : EuclideanSpace ℝ (Fin (d - 1)) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1))) => w.1) := continuous_fst
  have hpContinuous : Continuous (fun w : EuclideanSpace ℝ (Fin (d - 1)) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1))) => w.2.1) := by fun_prop
  have hvContinuous : Continuous (fun w : EuclideanSpace ℝ (Fin (d - 1)) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1))) => ‖w.2.2‖) := by fun_prop
  have henergyContinuous : Continuous (fun w : EuclideanSpace ℝ (Fin (d - 1)) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1))) => w.2.1 ^ 2 / 2 - geo.unstable δ) := by
    fun_prop
  have hYClosed : IsClosed {w : EuclideanSpace ℝ (Fin (d - 1)) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1))) | w.1 ∈ closure Y} :=
    isClosed_closure.preimage hyContinuous
  have hpClosed : IsClosed {w : EuclideanSpace ℝ (Fin (d - 1)) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1))) | w.2.1 ∈ Icc rLo rHi} :=
    isClosed_Icc.preimage hpContinuous
  have hvClosed : IsClosed {w : EuclideanSpace ℝ (Fin (d - 1)) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1))) | ‖w.2.2‖ ≤ V} :=
    isClosed_Iic.preimage hvContinuous
  have henergyClosed : IsClosed {w : EuclideanSpace ℝ (Fin (d - 1)) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1))) |
      w.2.1 ^ 2 / 2 - geo.unstable δ ≤ -c₂ * γ * cuspProfileAction geo.unstable δ} :=
    isClosed_Iic.preimage henergyContinuous
  have hQClosed : IsClosed {w : EuclideanSpace ℝ (Fin (d - 1)) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1))) |
      Q w.1 w.2.2 ≤ K * (εδ + force.positive.controls.k δ)} :=
    isClosed_Iic.preimage hQrawContinuous
  have hrawClosed : IsClosed rawSet := by
    dsimp [rawSet]
    exact hYClosed.inter (hpClosed.inter (hvClosed.inter (henergyClosed.inter hQClosed)))
  let box : Set (EuclideanSpace ℝ (Fin (d - 1)) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) := closure Y ×ˢ
    (Icc rLo rHi ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) V)
  have hboxCompact : IsCompact box := by
    dsimp [box]
    exact hYcompact.prod (isCompact_Icc.prod
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) V))
  have hrawSubsetBox : rawSet ⊆ box := by
    intro w hw
    change w.1 ∈ closure Y ∧
      (w.2.1 ∈ Icc rLo rHi ∧ w.2.2 ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) V)
    rcases hw with ⟨hy, hp, hv, hE, hQ⟩
    exact ⟨hy, hp, by simpa [Metric.mem_closedBall, dist_zero_right] using hv⟩
  have hrawCompact : IsCompact rawSet :=
    hboxCompact.of_isClosed_subset hrawClosed hrawSubsetBox
  have hΦContinuous : Continuous Φ := by
    have hphaseMk : Continuous (fun z : Pos d × Pos d => Phase.mk z.1 z.2) := by
      change Continuous (fun z : Pos d × Pos d => WithLp.toLp 2 z)
      exact WithLp.prod_continuous_toLp 2 (Pos d) (Pos d)
    have hq : Continuous (fun w : EuclideanSpace ℝ (Fin (d - 1)) ×
        (ℝ × EuclideanSpace ℝ (Fin (d - 1))) =>
          geo.chart.symm (WithLp.toLp 2 (δ, w.1))) := by
      have hcoord : Continuous (fun w : EuclideanSpace ℝ (Fin (d - 1)) ×
          (ℝ × EuclideanSpace ℝ (Fin (d - 1))) =>
            WithLp.toLp 2 (δ, w.1)) :=
        (WithLp.prod_continuous_toLp 2 ℝ _).comp
          (continuous_const.prodMk continuous_fst)
      exact geo.chart.symm.continuous.comp hcoord
    have hp : Continuous (fun w : EuclideanSpace ℝ (Fin (d - 1)) ×
        (ℝ × EuclideanSpace ℝ (Fin (d - 1))) =>
          geo.chart.linearIsometryEquiv.symm (WithLp.toLp 2 (w.2.1, w.2.2))) := by
      have hcoord : Continuous (fun w : EuclideanSpace ℝ (Fin (d - 1)) ×
          (ℝ × EuclideanSpace ℝ (Fin (d - 1))) =>
            WithLp.toLp 2 (w.2.1, w.2.2)) :=
        (WithLp.prod_continuous_toLp 2 ℝ _).comp
          ((continuous_fst.comp continuous_snd).prodMk
            (continuous_snd.comp continuous_snd))
      exact geo.chart.linearIsometryEquiv.symm.continuous.comp hcoord
    change Continuous (fun w : EuclideanSpace ℝ (Fin (d - 1)) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1))) =>
        Phase.mk (geo.chart.symm (WithLp.toLp 2 (δ, w.1)))
          (geo.chart.linearIsometryEquiv.symm (WithLp.toLp 2 (w.2.1, w.2.2))))
    exact hphaseMk.comp (hq.prodMk hp)
  have hKδCompact : IsCompact Kδ := by
    dsimp [Kδ]
    exact hrawCompact.image hΦContinuous
  have hCandidateEnergy (w : EuclideanSpace ℝ (Fin (d - 1)) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) (hw : w ∈ rawSet) :
      ham U (Φ w) ≤ geo.height - c₂ * γ * cuspProfileAction geo.unstable δ / 2 := by
    rcases hw with ⟨hy, hp, hv, hE, hQbound⟩
    exact cuspExitRawHamiltonianBound geo hstand force γ c₂ K Cexit εδ δ
      hγ hc₂ hK hCexitDef hεδ hδ.1 hδa₁ hDδ hcombinedCost
      w.1 w.2.2 w.2.1 hy hE (by simpa [Q] using hQbound)
  have hUaboveLevel := cuspExitPotentialAboveLevel geo lam δ ρPotential
    hδ.1 hδPotential hρPotentialRadius
    (hPotentialGap δ ⟨hδ.1.le, hδPotential.le⟩)
  have hKδDisjoint : Disjoint Kδ (A ∪ B) := by
    rw [Set.disjoint_left]
    intro x hxK hxAB
    rcases hxK with ⟨w, hw, rfl⟩
    have hU := hUaboveLevel w.1 hw.1
    have hhamU : U (Φ w).q ≤ ham U (Φ w) := by
      change U (Φ w).q ≤ U (Φ w).q + ‖(Φ w).p‖ ^ 2 / 2
      exact le_add_of_nonneg_right (by positivity)
    have hhamle : ham U (Φ w) ≤ lam := by
      rcases hxAB with hxA | hxB
      · have hcomp : (Φ w) ∈ connectedComponentIn
          {x | ham U x ≤ lam} (Phase.mk qa 0) := by
          simpa [GKEK.well] using hA.2 hxA
        exact connectedComponentIn_subset _ _ hcomp
      · have hcomp : (Φ w) ∈ connectedComponentIn
          {x | ham U x ≤ lam} (Phase.mk qb 0) := by
          simpa [GKEK.well] using hB.2 hxB
        exact connectedComponentIn_subset _ _ hcomp
    have hU' : lam < U (Φ w).q := by
      change lam < U (geo.chart.symm (WithLp.toLp 2 (δ, w.1)))
      exact hU
    linarith
  have hεref : 0 < ε₀ / 2 := by positivity
  have hεrefmem : ε₀ / 2 ∈ Ioo 0 ε₀ := by constructor <;> linarith
  have hspeedRef := hspeed (ε₀ / 2) hεrefmem 0 ⟨le_rfl, hδ₀.le⟩
  have hC₀gec₀ : c₀ ≤ C₀ := by
    have hmul : c₀ * (ε₀ / 2) ≤ C₀ * (ε₀ / 2) := by
      rw [geo.unstable_zero, add_zero] at hspeedRef
      linarith [hspeedRef.1, hspeedRef.2]
    exact (mul_le_mul_iff_of_pos_right hεref).mp hmul
  let εw := min ε₀ εδ / 2
  have hεw : 0 < εw := by dsimp [εw]; positivity
  have hminεδ : 0 < min ε₀ εδ := lt_min hε₀ hεδ
  have hεwle : εw ≤ εδ := by
    dsimp [εw]
    calc
      min ε₀ εδ / 2 = min ε₀ εδ * (1 / 2 : ℝ) := by ring
      _ ≤ min ε₀ εδ * 1 :=
        mul_le_mul_of_nonneg_left (by norm_num : (1 / 2 : ℝ) ≤ 1) hminεδ.le
      _ = min ε₀ εδ := by ring
      _ ≤ εδ := min_le_right _ _
  have hεδTube : εδ ≤ εTube := min_le_left _ _
  have hεwTube : εw ∈ Ioo 0 (min ε₀ εTube) := by
    constructor
    · exact hεw
    · apply lt_of_lt_of_le (show εw < min ε₀ εδ by
        dsimp [εw]
        have hmin : 0 < min ε₀ εδ := lt_min hε₀ hεδ
        linarith)
      exact min_le_min_left ε₀ hεδTube
  have hcurveW := hcurve εw ⟨hεw, lt_of_lt_of_le hεwTube.2 (min_le_left _ _)⟩
  have hspeedW : ∀ t ∈ Icc 0 δ,
      c₀ * (εw + geo.unstable t) ≤ 2 * (Ebar εw t + geo.unstable t) ∧
        2 * (Ebar εw t + geo.unstable t) ≤ C₀ * (εw + geo.unstable t) := by
    intro t ht
    exact hspeed εw ⟨hεw, lt_of_lt_of_le hεwTube.2 (min_le_left _ _)⟩ t
      ⟨ht.1, le_trans ht.2 hδ₀'.le⟩
  have hEcontW : ContinuousOn (Ebar εw) (Icc 0 δ) := by
    intro t ht
    have ht' : t ∈ Icc 0 δ₀ := ⟨ht.1, le_trans ht.2 hδ₀'.le⟩
    exact (hcurveW.2 t ht').continuousAt.continuousWithinAt
  have hspeedWpos : ∀ t ∈ Icc 0 δ, 0 < geo.unstable t + Ebar εw t := by
    intro t ht
    have hΩ : 0 < εw + geo.unstable t :=
      add_pos_of_pos_of_nonneg hεw (geo.unstable_nonneg t)
    have hlow := (hspeedW t ht).1
    have hprod : 0 < c₀ * (εw + geo.unstable t) := mul_pos hc₀ hΩ
    linarith
  have hθpos : 0 < thetaStar * γ * cuspProfileAction geo.unstable δ /
      geo.unstable δ := by positivity
  have hcalibratedW := hTubeCalibration εw hεwTube
  obtain ⟨zW, hzW⟩ := cuspExitTubeBoundaryNonempty hd U qa qb geo force
    (Ebar εw) εw (thetaStar * γ * cuspProfileAction geo.unstable δ /
      geo.unstable δ) K δ hεw hθpos hK hδ.1 hδa₁ hEcontW hspeedWpos
  have hcoordW := cuspTubeClosureCoordinates hd U qa qb geo
    force.positive.controls.k (Ebar εw) εw
    (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) K δ hzW.1
  have hspeedW' := cuspTubeClosureSpeedBounds hd U qa qb geo
    force.positive.controls.k (Ebar εw) εw
    (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) K δ c₀ C₀
    hεw hc₀ hcalibratedW.1 hC₀gec₀ hspeedW zW hzW.1
  have hQW := cuspTubeClosureTransverseEnergy hd U qa qb geo hstand force
    (Ebar εw) εw (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ)
    K δ hK hδ.1 hδa₁ zW hzW.1
  have hExitLossW := hcalibratedW.2 zW hzW.1
  let yW := (WithLp.ofLp zW.1).2
  let pW := (WithLp.ofLp zW.2).1
  let vW := (WithLp.ofLp zW.2).2
  have hyW : yW ∈ closure Y := hcoordW.2
  have hpWnonneg : 0 ≤ pW := hspeedW'.2.2.1
  have hlowW : c₀ * geo.unstable δ / 2 ≤ pW ^ 2 := by
    have hlow := hspeedW'.2.2.2.1
    rw [hzW.2] at hlow
    have hbase : c₀ * geo.unstable δ / 2 ≤
        c₀ / 2 * (εw + geo.unstable δ) := by
      calc
        c₀ * geo.unstable δ / 2 = c₀ / 2 * geo.unstable δ := by ring
        _ ≤ c₀ / 2 * (εw + geo.unstable δ) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact hbase.trans hlow
  have hrLoSq : rLo ^ 2 = c₀ * geo.unstable δ / 2 := by
    dsimp [rLo]
    rw [Real.sq_sqrt hrLoArg.le]
  have hpWlo : rLo ≤ pW := by
    apply (sq_le_sq₀ hrLo.le hpWnonneg).mp
    simpa [hrLoSq] using hlowW
  have hupperW : pW ^ 2 ≤ 4 * C₀ * geo.unstable δ := by
    have hupp := hspeedW'.2.2.2.2
    rw [hzW.2] at hupp
    have hεsmall : εw ≤ geo.unstable δ := hεwle.trans hεδG
    have hsum : εw + geo.unstable δ ≤ 2 * geo.unstable δ := by linarith
    have hbase : 2 * C₀ * (εw + geo.unstable δ) ≤
        2 * C₀ * (2 * geo.unstable δ) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    calc
      pW ^ 2 ≤ 2 * C₀ * (εw + geo.unstable δ) := by simpa [pW] using hupp
      _ ≤ 2 * C₀ * (2 * geo.unstable δ) := hbase
      _ = 4 * C₀ * geo.unstable δ := by ring
  have hrHiSq : rHi ^ 2 = 4 * C₀ * geo.unstable δ := by
    dsimp [rHi]
    rw [Real.sq_sqrt hrHiArg.le]
  have hpWhi : pW ≤ rHi := by
    apply (sq_le_sq₀ hpWnonneg hrHi.le).mp
    simpa [hrHiSq] using hupperW
  have hQWtarget : Q yW vW ≤ K * (εδ + force.positive.controls.k δ) := by
    have hk := hQW
    have hεbound : εw + force.positive.controls.k δ ≤
        εδ + force.positive.controls.k δ := by linarith
    have hKnonneg : 0 ≤ K := by linarith
    exact hk.trans (mul_le_mul_of_nonneg_left hεbound hKnonneg)
  have hplaneW := cuspExitPlaneEnergyLower geo yW hyW
  have hvWsq : ‖vW‖ ^ 2 ≤ 2 * (K * (εδ + force.positive.controls.k δ)) := by
    have hpotential : 0 ≤
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential yW :=
      hplaneW.1
    have hnormhalf : ‖vW‖ ^ 2 / 2 ≤ Q yW vW := by
      change ‖vW‖ ^ 2 / 2 ≤
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential yW +
          ‖vW‖ ^ 2 / 2
      exact le_add_of_nonneg_left hpotential
    calc
      ‖vW‖ ^ 2 = 2 * (‖vW‖ ^ 2 / 2) := by ring
      _ ≤ 2 * Q yW vW := mul_le_mul_of_nonneg_left hnormhalf (by norm_num)
      _ ≤ 2 * (K * (εδ + force.positive.controls.k δ)) :=
        mul_le_mul_of_nonneg_left hQWtarget (by norm_num)
  have hVsq : V ^ 2 = 2 * (K * (εδ + force.positive.controls.k δ)) := by
    dsimp [V]
    rw [Real.sq_sqrt (by positivity)]
  have hvWnorm : ‖vW‖ ≤ V := by
    apply (sq_le_sq₀ (norm_nonneg _) hV.le).mp
    rw [hVsq]
    exact hvWsq
  have hwW : (yW, (pW, vW)) ∈ rawSet := by
    change yW ∈ closure Y ∧ pW ∈ Icc rLo rHi ∧ ‖vW‖ ≤ V ∧
      pW ^ 2 / 2 - geo.unstable δ ≤
        -c₂ * γ * cuspProfileAction geo.unstable δ ∧
      Q yW vW ≤ K * (εδ + force.positive.controls.k δ)
    exact ⟨hyW, ⟨⟨hpWlo, hpWhi⟩, hvWnorm, hExitLossW hzW.2, hQWtarget⟩⟩
  have hKδNonempty : Kδ.Nonempty := by
    refine ⟨Φ (yW, (pW, vW)), ?_⟩
    exact ⟨(yW, (pW, vW)), hwW, rfl⟩
  refine ⟨εδ, Kδ, hεδ, hεδG, hKδCompact, hKδNonempty, hKδDisjoint, ?_, ?_⟩
  · intro x hx
    rcases hx with ⟨w, hw, rfl⟩
    have hqcoord : WithLp.ofLp (geo.chart (Φ w).q) = (δ, w.1) := by
      simp [Φ, cuspChartPhase, Phase.q, Phase.mk]
    have hpcoord : WithLp.ofLp
        (geo.chart.linearIsometryEquiv (Φ w).p) = (w.2.1, w.2.2) := by
      simp [Φ, cuspChartPhase, Phase.p, Phase.mk]
    have houtside := cuspExitPositiveSlabOutside geo δ
      ⟨hδ.1, lt_trans hδPotential hρPotentialRadius⟩ w.1 (hYbounds.1 hw.1)
    simp only [hqcoord, hpcoord]
    refine ⟨hδ.1, lt_trans hδPotential hρPotentialRadius, hYbounds.1 hw.1,
      ?_, hCandidateEnergy w hw, hw.2.1.1⟩
    simpa [Φ, cuspChartPhase, Phase.q, Phase.mk, cuspExitChartPosition] using houtside
  · intro ε hε
    have hεεδ : ε ≤ εδ :=
      (lt_of_lt_of_le hε.2 (min_le_right _ _)).le
    have hεTubeMem : ε ∈ Ioo 0 (min ε₀ εTube) := by
      refine ⟨hε.1, ?_⟩
      exact lt_of_lt_of_le hε.2 (min_le_min_left ε₀ hεδTube)
    have hεFirstMem : ε ∈ Ioo 0 (min ε₀ εFirst) := by
      refine ⟨hε.1, lt_min ?_ ?_⟩
      · exact lt_of_lt_of_le hε.2 (min_le_left _ _)
      · exact lt_of_lt_of_le (lt_of_lt_of_le hε.2 (min_le_right _ _)) hεδFirst
    have hcalibratedε := hTubeCalibration ε hεTubeMem
    have hEendpoint := hEFirst ε hεFirstMem
    have hcurveε := hcurve ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
    have hspeedε : ∀ t ∈ Icc 0 δ,
        c₀ * (ε + geo.unstable t) ≤ 2 * (Ebar ε t + geo.unstable t) ∧
          2 * (Ebar ε t + geo.unstable t) ≤ C₀ * (ε + geo.unstable t) := by
      intro t ht
      exact hspeed ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩ t
        ⟨ht.1, le_trans ht.2 hδ₀'.le⟩
    have hEcontε : ContinuousOn (Ebar ε) (Icc 0 δ) := by
      intro t ht
      have ht' : t ∈ Icc 0 δ₀ := ⟨ht.1, le_trans ht.2 hδ₀'.le⟩
      exact (hcurveε.2 t ht').continuousAt.continuousWithinAt
    have hfsmall : ∀ t ∈ Icc 0 δ, geo.unstable t ≤ geo.saddleRadius := by
      intro t ht
      exact le_trans (cuspExitUnstableMonotone geo ht.1 ht.2)
        (hPotentialGap δ ⟨hδ.1.le, hδPotential.le⟩).1
    have hclosureCompact := cuspExitTubeCompactContainer hd U qa qb geo hstand force
      (Ebar ε) ε (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ)
      K δ c₀ C₀ hε.1 hc₀ hC₀ hC₀gec₀ hK hδ.1 hδa₁ hcalibratedε.1
      (le_of_lt hkδ) hspeedε hfsmall
    have hExitPositive := cuspExitTubeBoundaryNonempty hd U qa qb geo force
      (Ebar ε) ε (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ)
      K δ hε.1 hθpos hK hδ.1 hδa₁ hEcontε
      (by
        intro t ht
        have hΩ := add_pos_of_pos_of_nonneg hε.1 (geo.unstable_nonneg t)
        have hprod := mul_pos hc₀ hΩ
        linarith [(hspeedε t ht).1])
    let hTube := cuspTube Y Q geo.unstable force.positive.controls.k
      (Ebar ε) ε (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) K δ
    let exitCoords : Set (Chart (d - 1) × Chart (d - 1)) :=
      {z | z ∈ closure hTube ∧ (WithLp.ofLp z.1).1 = δ}
    let exitMap : Chart (d - 1) × Chart (d - 1) → Phase d := fun z =>
      cuspChartPhase geo.chart (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2
        (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2
    let exitFace : Set (Phase d) := exitMap '' exitCoords
    have hq1cont : Continuous
        (fun z : Chart (d - 1) × Chart (d - 1) => (WithLp.ofLp z.1).1) := by fun_prop
    have hExitCoordsClosed : IsClosed exitCoords := by
      dsimp [exitCoords, hTube]
      exact isClosed_closure.inter (isClosed_eq hq1cont continuous_const)
    have hExitCoordsCompact : IsCompact exitCoords := by
      apply hclosureCompact.of_isClosed_subset hExitCoordsClosed
      intro z hz
      exact hz.1
    have hExitMapContinuous : Continuous exitMap := by
      have hphaseMk : Continuous (fun z : Pos d × Pos d => Phase.mk z.1 z.2) := by
        change Continuous (fun z : Pos d × Pos d => WithLp.toLp 2 z)
        exact WithLp.prod_continuous_toLp 2 (Pos d) (Pos d)
      have hq : Continuous (fun z : Chart (d - 1) × Chart (d - 1) =>
          geo.chart.symm (WithLp.toLp 2 (WithLp.ofLp z.1))) := by
        exact geo.chart.symm.continuous.comp (by fun_prop)
      have hp : Continuous (fun z : Chart (d - 1) × Chart (d - 1) =>
          geo.chart.linearIsometryEquiv.symm (WithLp.toLp 2 (WithLp.ofLp z.2))) := by
        exact geo.chart.linearIsometryEquiv.symm.continuous.comp (by fun_prop)
      change Continuous (fun z : Chart (d - 1) × Chart (d - 1) =>
        Phase.mk (geo.chart.symm (WithLp.toLp 2 (WithLp.ofLp z.1)))
          (geo.chart.linearIsometryEquiv.symm (WithLp.toLp 2 (WithLp.ofLp z.2))))
      exact hphaseMk.comp (hq.prodMk hp)
    have hExitFaceCompact : IsCompact exitFace := by
      dsimp [exitFace]
      exact hExitCoordsCompact.image hExitMapContinuous
    have hExitFaceNonempty : exitFace.Nonempty := by
      rcases hExitPositive with ⟨z, hz⟩
      have hz' : z ∈ exitCoords := by simpa [exitCoords, hTube] using hz
      exact ⟨exitMap z, z, hz', rfl⟩
    have hcoords (z : Chart (d - 1) × Chart (d - 1)) (hz : z ∈ closure hTube) :=
      cuspTubeClosureCoordinates hd U qa qb geo force.positive.controls.k
        (Ebar ε) ε (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) K δ hz
    have hspeed (z : Chart (d - 1) × Chart (d - 1)) (hz : z ∈ closure hTube) :=
      cuspTubeClosureSpeedBounds hd U qa qb geo force.positive.controls.k
        (Ebar ε) ε (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ)
        K δ c₀ C₀ hε.1 hc₀ hcalibratedε.1 hC₀gec₀ hspeedε z hz
    have hQ (z : Chart (d - 1) × Chart (d - 1)) (hz : z ∈ closure hTube) :=
      cuspTubeClosureTransverseEnergy hd U qa qb geo hstand force (Ebar ε) ε
        (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ)
        K δ hK hδ.1 hδa₁ z hz
    have hwidth (z : Chart (d - 1) × Chart (d - 1)) (hz : z ∈ closure hTube) :=
      cuspTubeClosureWidth hd U qa qb geo force.positive.controls.k (Ebar ε) ε
        (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) K δ
        hδ.1 hEcontε z hz
    have hExitFaceSubset : exitFace ⊆ Kδ := by
      rintro x ⟨z, hz, rfl⟩
      have hcoord := hcoords z hz.1
      have hspeed' := hspeed z hz.1
      have hy : (WithLp.ofLp z.1).2 ∈ closure Y := hcoord.2
      let w := ((WithLp.ofLp z.1).2,
        ((WithLp.ofLp z.2).1, (WithLp.ofLp z.2).2))
      have hlow : rLo ≤ (WithLp.ofLp z.2).1 := by
        have hsquare : c₀ * geo.unstable δ / 2 ≤ (WithLp.ofLp z.2).1 ^ 2 := by
          have := hspeed'.2.2.2.1
          rw [hz.2] at this
          have hbase : c₀ * geo.unstable δ / 2 ≤
              c₀ / 2 * (ε + geo.unstable δ) := by
            calc
              c₀ * geo.unstable δ / 2 = c₀ / 2 * geo.unstable δ := by ring
              _ ≤ c₀ / 2 * (ε + geo.unstable δ) :=
                mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hε.1.le) (by positivity)
          exact hbase.trans this
        apply (sq_le_sq₀ hrLo.le hspeed'.2.2.1).mp
        simpa [hrLoSq] using hsquare
      have hupp : (WithLp.ofLp z.2).1 ≤ rHi := by
        have hsquare : (WithLp.ofLp z.2).1 ^ 2 ≤ 4 * C₀ * geo.unstable δ := by
          have := hspeed'.2.2.2.2
          rw [hz.2] at this
          have hεbound : ε ≤ geo.unstable δ := hεεδ.trans hεδG
          have hsum : ε + geo.unstable δ ≤ 2 * geo.unstable δ := by
            calc
              ε + geo.unstable δ = geo.unstable δ + ε := by ring
              _ ≤ geo.unstable δ + geo.unstable δ :=
                add_le_add_right hεbound (geo.unstable δ)
              _ = 2 * geo.unstable δ := by ring
          calc
            (WithLp.ofLp z.2).1 ^ 2 ≤
                2 * C₀ * (ε + geo.unstable δ) := this
            _ ≤ 2 * C₀ * (2 * geo.unstable δ) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
            _ = 4 * C₀ * geo.unstable δ := by ring
        apply (sq_le_sq₀ hspeed'.2.2.1 hrHi.le).mp
        simpa [hrHiSq] using hsquare
      have hQbound : Q w.1 w.2.2 ≤ K * (εδ + force.positive.controls.k δ) := by
        have hq := hQ z hz.1
        have hεbound : ε + force.positive.controls.k δ ≤
            εδ + force.positive.controls.k δ := by linarith
        exact hq.trans (mul_le_mul_of_nonneg_left hεbound (by linarith))
      have hvbound : ‖w.2.2‖ ≤ V := by
        have hpotential := (cuspExitPlaneEnergyLower geo w.1 hy).1
        have hnormhalf : ‖w.2.2‖ ^ 2 / 2 ≤ Q w.1 w.2.2 := by
          change ‖w.2.2‖ ^ 2 / 2 ≤
            (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential w.1 +
              ‖w.2.2‖ ^ 2 / 2
          exact le_add_of_nonneg_left hpotential
        have hsquare : ‖w.2.2‖ ^ 2 ≤ V ^ 2 := by
          rw [hVsq]
          calc
            ‖w.2.2‖ ^ 2 = 2 * (‖w.2.2‖ ^ 2 / 2) := by ring
            _ ≤ 2 * Q w.1 w.2.2 :=
              mul_le_mul_of_nonneg_left hnormhalf (by norm_num)
            _ ≤ 2 * (K * (εδ + force.positive.controls.k δ)) :=
              mul_le_mul_of_nonneg_left hQbound (by norm_num)
        exact (sq_le_sq₀ (norm_nonneg _) hV.le).mp hsquare
      have hExitLoss := hcalibratedε.2 z hz.1 hz.2
      have hw : w ∈ rawSet := by
        change w.1 ∈ closure Y ∧ w.2.1 ∈ Icc rLo rHi ∧ ‖w.2.2‖ ≤ V ∧
          w.2.1 ^ 2 / 2 - geo.unstable δ ≤
            -c₂ * γ * cuspProfileAction geo.unstable δ ∧
          Q w.1 w.2.2 ≤ K * (εδ + force.positive.controls.k δ)
        exact ⟨hy, ⟨⟨hlow, hupp⟩, hvbound, hExitLoss, hQbound⟩⟩
      refine ⟨w, hw, ?_⟩
      change cuspChartPhase geo.chart δ (WithLp.ofLp z.1).2
          (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2 =
        cuspChartPhase geo.chart (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2
          (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2
      rw [hz.2]
    have hExitAll : ∀ x ∈ exitFace, let q := WithLp.ofLp (geo.chart x.q); let p := WithLp.ofLp (geo.chart.linearIsometryEquiv x.p); q.1 = δ ∧ q.2 ∈ closure Y ∧ q.2 ∈ geo.transverseDomain ∧
        x.q ∉ closure geo.separatingDomain ∧ rLo ≤ p.1 ∧
        |p.1 ^ 2 / 2 - geo.unstable δ - Ebar ε δ| ≤
          thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ *
            (ε + geo.unstable δ) ∧
        Q q.2 p.2 ≤ K * (ε + force.positive.controls.k δ) ∧
        ham U x = geo.height + (p.1 ^ 2 / 2 - geo.unstable δ) + Q q.2 p.2 +
          cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse δ q.2 ∧
        ham U x ≤ geo.height - c₂ * γ * cuspProfileAction geo.unstable δ +
          K * (ε + force.positive.controls.k δ) +
          (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
          Cexit * force.positive.controls.C_R * K ^ force.positive.controls.b * δ *
            (ε ^ force.positive.controls.b +
              force.positive.controls.k δ ^ force.positive.controls.b) := by
      intro x hx
      rcases hx with ⟨z, hz, rfl⟩
      have hcoord := hcoords z hz.1
      have hspeed' := hspeed z hz.1
      have hqcoord : WithLp.ofLp (geo.chart (exitMap z).q) =
          ((WithLp.ofLp z.1).1, (WithLp.ofLp z.1).2) := by
        simp [exitMap, cuspChartPhase, Phase.q, Phase.mk]
      have hpcoord : WithLp.ofLp
          (geo.chart.linearIsometryEquiv (exitMap z).p) =
          ((WithLp.ofLp z.2).1, (WithLp.ofLp z.2).2) := by
        simp [exitMap, cuspChartPhase, Phase.p, Phase.mk]
      have houtside := cuspExitPositiveSlabOutside geo δ
        ⟨hδ.1, lt_trans hδPotential hρPotentialRadius⟩ (WithLp.ofLp z.1).2
        (hYbounds.1 hcoord.2)
      have hrem := cuspExitRemainderUpper geo hstand force Cexit K ε δ hK
        hCexitDef hε.1.le hδ.1 hδa₁ (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).2
        hcoord.2 (hQ z hz.1)
      have hidentity := cuspExitHamiltonianIdentity geo δ (WithLp.ofLp z.1).2
        (WithLp.ofLp z.2).2 (WithLp.ofLp z.2).1
      have hphase : exitMap z = cuspChartPhase geo.chart δ
          (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2 := by
        simpa [exitMap] using congrArg (fun s => cuspChartPhase geo.chart s
          (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2) hz.2
      have hfinal : ham U (exitMap z) ≤ geo.height -
          c₂ * γ * cuspProfileAction geo.unstable δ +
            K * (ε + force.positive.controls.k δ) +
            (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
            Cexit * force.positive.controls.C_R * K ^ force.positive.controls.b * δ *
              (ε ^ force.positive.controls.b +
                force.positive.controls.k δ ^ force.positive.controls.b) := by
        rw [hphase, hidentity]
        have hraw := hcalibratedε.2 z hz.1 hz.2
        have hQz := hQ z hz.1
        have hparts :
            ((WithLp.ofLp z.2).1 ^ 2 / 2 - geo.unstable δ +
              Q (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).2) +
              cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse δ
                (WithLp.ofLp z.1).2 ≤
            (-c₂ * γ * cuspProfileAction geo.unstable δ +
              K * (ε + force.positive.controls.k δ)) +
              ((∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
                Cexit * force.positive.controls.C_R * K ^ force.positive.controls.b * δ *
                  (ε ^ force.positive.controls.b +
                    force.positive.controls.k δ ^ force.positive.controls.b)) := by
          calc
            _ = ((WithLp.ofLp z.2).1 ^ 2 / 2 - geo.unstable δ +
                Q (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).2) +
                cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse δ
                  (WithLp.ofLp z.1).2 := by ring
            _ ≤ (-c₂ * γ * cuspProfileAction geo.unstable δ +
                K * (ε + force.positive.controls.k δ)) +
                cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse δ
                  (WithLp.ofLp z.1).2 :=
              add_le_add_left (add_le_add hraw hQz)
                (cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse δ
                  (WithLp.ofLp z.1).2)
            _ ≤ _ := add_le_add_right hrem
              (-c₂ * γ * cuspProfileAction geo.unstable δ +
                K * (ε + force.positive.controls.k δ))
        calc
          _ = geo.height +
              (((WithLp.ofLp z.2).1 ^ 2 / 2 - geo.unstable δ +
                Q (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).2) +
                cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse δ
                  (WithLp.ofLp z.1).2) := by ring
          _ ≤ _ := add_le_add_right hparts geo.height
          _ = _ := by ring
      dsimp only
      rw [hqcoord, hpcoord]
      refine ⟨hz.2, hcoord.2, hYbounds.1 hcoord.2, ?_, ?_, ?_,
        (hQ z hz.1), ?_, ?_⟩
      · rw [← hz.2] at houtside
        simpa [exitMap, cuspChartPhase, Phase.q, Phase.mk,
          cuspExitChartPosition] using houtside
      · have hlow := hspeed'.2.2.2.1
        rw [hz.2] at hlow
        have hbase : c₀ * geo.unstable δ / 2 ≤
            c₀ / 2 * (ε + geo.unstable δ) := by
          calc
            c₀ * geo.unstable δ / 2 = c₀ / 2 * geo.unstable δ := by ring
            _ ≤ c₀ / 2 * (ε + geo.unstable δ) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hε.1.le) (by positivity)
        have hsquare : c₀ * geo.unstable δ / 2 ≤ (WithLp.ofLp z.2).1 ^ 2 :=
          hbase.trans hlow
        apply (sq_le_sq₀ hrLo.le hspeed'.2.2.1).mp
        simpa [hrLoSq] using hsquare
      · have hwidth' := hwidth z hz.1
        rw [hz.2] at hwidth'
        simpa using hwidth'
      · rw [hphase]
        simpa [Q] using hidentity
      · simpa [exitMap] using hfinal
    constructor
    · exact hcalibratedε.1
    · dsimp only
      refine ⟨hEendpoint, hExitFaceCompact, hExitFaceNonempty, hExitFaceSubset, hExitAll⟩

end GKEK.Internal.Cusp

end
