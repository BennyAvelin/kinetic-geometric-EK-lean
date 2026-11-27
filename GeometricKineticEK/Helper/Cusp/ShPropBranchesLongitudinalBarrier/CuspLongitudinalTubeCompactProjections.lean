/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs

import GeometricKineticEK.Helper.Cusp.ShLemGibbsCuspSpecialization
import GeometricKineticEK.Helper.Cusp.ShPropBranchesLongitudinalBarrier.CuspLongitudinalTubeClosureCoordinates

/-!
# Compact projections of the longitudinal tube

The longitudinal barrier step in the proof of Proposition (sh:prop:branches), supporting the tube
construction. -/

@[expose] public section

open Set

namespace GKEK.Internal.Cusp

/-- Adapt separated cusp geometry to the data record used by the Gibbs specialization. -/
private def cuspLongitudinalTubeGeometryData {d : ℕ}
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

/-- The Gibbs specialization makes the transverse energy sublevels compact below its cutoff. -/
private theorem cuspLongitudinalTubeCompactTransverseSublevels {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1} {U : Pos d → ℝ}
    {qa qb : Pos d} (geo : CuspGeometrySeparation hd U qa qb)
    (hUlip : LocallyLipschitz U) :
    ∀ t, t < 7 * geo.saddleRadius / 8 →
      IsCompact {z : EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1)) |
        z.1 ∈ closure (cuspTransverseWell geo.transverse geo.saddleRadius) ∧
          (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy z.1 z.2 ≤ t} ∧
      {z | z.1 ∈ closure (cuspTransverseWell geo.transverse geo.saddleRadius) ∧
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy z.1 z.2 ≤ t} ⊆
        cuspTransverseWell geo.transverse geo.saddleRadius ×ˢ Set.univ := by
  let gdata := cuspLongitudinalTubeGeometryData geo
  obtain ⟨S, hG, hrstar, hY₀, hW, _, hcompact⟩ :=
    cuspPlaneGibbsSpecialization hd U gdata hUlip
  let Y := cuspTransverseWell geo.transverse geo.saddleRadius
  have hY : cuspGibbsWell S = Y := by
    ext y
    constructor
    · intro hy
      change y ∈ S.Y₀ ∧ S.G y < S.rstar at hy
      rw [hG, hrstar, hY₀] at hy
      exact hy.2
    · intro hy
      change geo.transverse y < geo.saddleRadius at hy
      have hcompactProfile : geo.transverse y < geo.compactRadius :=
        lt_of_lt_of_le hy geo.saddleRadius_le
      have hdomain := geo.compactSublevel_subset (subset_closure hcompactProfile)
      change y ∈ S.Y₀ ∧ S.G y < S.rstar
      rw [hY₀, hG, hrstar]
      exact ⟨hdomain, hy⟩
  have hclosureY : closure (cuspGibbsWell S) = closure Y := congrArg closure hY
  have henergy (y v : EuclideanSpace ℝ (Fin (d - 1))) :
      cuspTransverseEnergy S.W y v =
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy y v := by
    simp [cuspTransverseEnergy, cuspPlaneData, gdata,
      cuspLongitudinalTubeGeometryData, hW]
  intro t ht
  have ht' : t < 7 * S.rstar / 8 := by
    rw [hrstar]
    simpa [gdata, cuspLongitudinalTubeGeometryData] using ht
  have h := hcompact t ht'
  constructor
  · simpa only [hclosureY, henergy] using h.1
  · simpa only [hY, henergy] using h.2

/-- Proves the longitudinal barrier step in the proof of Proposition (sh:prop:branches): the closed
tube and its transverse projections are compact and remain in the transverse well and domain. -/
theorem cuspLongitudinalTubeCompactProjections {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} {qa qb : Pos d}
    (geo : CuspGeometrySeparation hd U qa qb) (hUlip : LocallyLipschitz U)
    {k Ebar : ℝ → ℝ} {ε θ K δ c₀ C₀ : ℝ}
    (hε : 0 < ε) (hc₀ : 0 < c₀) (hθ : θ ≤ c₀ / 4) (hK : 0 ≤ K)
    (hk : MonotoneOn k (Icc 0 δ))
    (hcut : K * (ε + k δ) < 7 * geo.saddleRadius / 8)
    (hspeed : ∀ t ∈ Icc 0 δ,
      c₀ * (ε + geo.unstable t) ≤ 2 * (Ebar t + geo.unstable t) ∧
        2 * (Ebar t + geo.unstable t) ≤ C₀ * (ε + geo.unstable t)) :
    let Y := cuspTransverseWell geo.transverse geo.saddleRadius
    let Q := (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
    let tube := cuspTube Y Q geo.unstable k Ebar ε θ K δ
    let transProj := (fun z : Chart (d - 1) × Chart (d - 1) =>
      ((WithLp.ofLp z.1).2, (WithLp.ofLp z.2).2)) '' closure tube
    IsCompact (closure tube) ∧ IsCompact transProj ∧
      transProj ⊆ Y ×ˢ Set.univ ∧
      closure ((fun z : Chart (d - 1) × Chart (d - 1) => (WithLp.ofLp z.1).2) ''
        closure tube) ⊆ closure Y ∧ closure Y ⊆ geo.transverseDomain := by
  classical
  let Y := cuspTransverseWell geo.transverse geo.saddleRadius
  let Q := (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
  let tube := cuspTube Y Q geo.unstable k Ebar ε θ K δ
  let q₁ : Chart (d - 1) × Chart (d - 1) → ℝ := fun z => (WithLp.ofLp z.1).1
  let q₂ : Chart (d - 1) × Chart (d - 1) → EuclideanSpace ℝ (Fin (d - 1)) :=
    fun z => (WithLp.ofLp z.1).2
  let p₁ : Chart (d - 1) × Chart (d - 1) → ℝ := fun z => (WithLp.ofLp z.2).1
  let p₂ : Chart (d - 1) × Chart (d - 1) → EuclideanSpace ℝ (Fin (d - 1)) :=
    fun z => (WithLp.ofLp z.2).2
  let cutoff : ℝ := K * (ε + k δ)
  let transProj := (fun z : Chart (d - 1) × Chart (d - 1) =>
    ((WithLp.ofLp z.1).2, (WithLp.ofLp z.2).2)) '' closure tube
  let qImage := (fun z : Chart (d - 1) × Chart (d - 1) =>
    (WithLp.ofLp z.1).2) '' closure tube
  have hfcont : Continuous geo.unstable :=
    continuousOn_univ.mp (geo.unstable_convex.continuousOn isOpen_univ)
  have hclosureCoords : ∀ z ∈ closure tube,
      (WithLp.ofLp z.1).1 ∈ Icc 0 δ ∧
        (WithLp.ofLp z.1).2 ∈ closure Y ∧
        0 < (WithLp.ofLp z.2).1 ∧
        c₀ / 2 * (ε + geo.unstable (WithLp.ofLp z.1).1) ≤ (WithLp.ofLp z.2).1 ^ 2 ∧
        (WithLp.ofLp z.2).1 ^ 2 ≤ 2 * C₀ * (ε + geo.unstable (WithLp.ofLp z.1).1) := by
    intro z hz
    exact cuspLongitudinalTubeClosureCoordinates
      (Y := Y) (Q := Q) (f := geo.unstable) (k := k) (Ebar := Ebar)
      (ε := ε) (θ := θ) (K := K) (δ := δ) (c₀ := c₀) (C₀ := C₀)
      hfcont (fun t _ => geo.unstable_nonneg t) hε hc₀ hθ hspeed z hz
  have hYsub : Y ⊆ {y | geo.transverse y < geo.compactRadius} := by
    intro y hy
    change geo.transverse y < geo.saddleRadius at hy
    exact lt_of_lt_of_le hy geo.saddleRadius_le
  have hclosureYDomain : closure Y ⊆ geo.transverseDomain :=
    (closure_mono hYsub).trans geo.compactSublevel_subset
  by_cases hδ : 0 ≤ δ
  · have hs0 := hspeed 0 ⟨le_rfl, hδ⟩
    have hC₀ : 0 < C₀ := by
      rw [geo.unstable_zero] at hs0
      nlinarith [mul_pos hc₀ hε]
    have hQcont : Continuous (fun w : EuclideanSpace ℝ (Fin (d - 1)) ×
        EuclideanSpace ℝ (Fin (d - 1)) => Q w.1 w.2) := by
      have hUcont : Continuous U := LocallyLipschitz.continuous hUlip
      have hplaneCoordinates : Continuous
          (fun y : EuclideanSpace ℝ (Fin (d - 1)) =>
            geo.chart.symm (WithLp.toLp 2 (0, y))) := by
        exact geo.chart.symm.continuous.comp (by fun_prop)
      have hpotential : Continuous
          (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential := by
        change Continuous (fun y => geo.transverse y +
          (U (geo.chart.symm (WithLp.toLp 2 (0, y))) -
            (geo.height - geo.unstable 0 + geo.transverse y)))
        have hGcont : Continuous geo.transverse :=
          continuousOn_univ.mp (geo.transverse_convex.continuousOn isOpen_univ)
        exact hGcont.add ((hUcont.comp hplaneCoordinates).sub
          (continuous_const.add hGcont))
      change Continuous (fun z : EuclideanSpace ℝ (Fin (d - 1)) ×
        EuclideanSpace ℝ (Fin (d - 1)) =>
          (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential z.1 +
            ‖z.2‖ ^ 2 / 2)
      exact (hpotential.comp continuous_fst).add (by fun_prop)
    let energySublevel : Set (Chart (d - 1) × Chart (d - 1)) :=
      {z | Q (q₂ z) (p₂ z) ≤ cutoff}
    have hQcomp : Continuous (fun z => Q (q₂ z) (p₂ z)) := by
      exact hQcont.comp (Continuous.prodMk (by fun_prop) (by fun_prop))
    have henergyClosed : IsClosed energySublevel := by
      dsimp [energySublevel]
      exact isClosed_le hQcomp continuous_const
    have hTubeEnergy : tube ⊆ energySublevel := by
      intro z hz
      have hz' : z ∈ cuspTube Y Q geo.unstable k Ebar ε θ K δ := hz
      simp only [cuspTube, Set.mem_ofPred_eq] at hz'
      rcases hz' with ⟨hqpos, hqδ, _, _, _, hQ⟩
      have hcoords := hclosureCoords z (subset_closure hz)
      have hq : q₁ z ∈ Icc 0 δ := hcoords.1
      have hδmem : δ ∈ Icc 0 δ := ⟨hq.1.trans hq.2, le_rfl⟩
      have hkqδ : k (q₁ z) ≤ k δ := hk hq hδmem hq.2
      change Q (q₂ z) (p₂ z) ≤ cutoff
      calc
        Q (q₂ z) (p₂ z) ≤ K * (ε + k (q₁ z)) := hQ.le
        _ ≤ cutoff := by
          dsimp [cutoff]
          exact mul_le_mul_of_nonneg_left (add_le_add_right hkqδ ε) hK
    have hEnergyClosure : ∀ z ∈ closure tube, Q (q₂ z) (p₂ z) ≤ cutoff := by
      have hclosure := closure_minimal hTubeEnergy henergyClosed
      intro z hz
      exact hclosure hz
    have htransSublevel := cuspLongitudinalTubeCompactTransverseSublevels geo hUlip
      cutoff hcut
    let Z : Set (EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1))) :=
      {w | w.1 ∈ closure Y ∧ Q w.1 w.2 ≤ cutoff}
    have hZcompact : IsCompact Z := by
      simpa only [Z, Y, Q, cutoff] using htransSublevel.1
    have hZsubset : Z ⊆ Y ×ˢ Set.univ := by
      simpa only [Z, Y, Q, cutoff] using htransSublevel.2
    have hZmem (z : Chart (d - 1) × Chart (d - 1)) (hz : z ∈ closure tube) :
        (q₂ z, p₂ z) ∈ Z := ⟨(hclosureCoords z hz).2.1, hEnergyClosure z hz⟩
    let Vset := Prod.snd '' Z
    have hVcompact : IsCompact Vset := hZcompact.image continuous_snd
    obtain ⟨Mraw, hMraw⟩ := isCompact_Icc.exists_bound_of_continuousOn hfcont.continuousOn
    let M : ℝ := max Mraw 0
    have hMnonneg : 0 ≤ M := le_max_right _ _
    have hfunstableBound : ∀ t ∈ Icc 0 δ, geo.unstable t ≤ M := by
      intro t ht
      have hnorm : |geo.unstable t| ≤ Mraw := by
        simpa only [Real.norm_eq_abs] using hMraw t ht
      exact (le_abs_self _).trans (hnorm.trans (le_max_left _ _))
    let pbound : ℝ := Real.sqrt (2 * C₀ * (ε + M))
    have hpbound_nonneg : 0 ≤ pbound := Real.sqrt_nonneg _
    have hpbound_sq : pbound ^ 2 = 2 * C₀ * (ε + M) := by
      dsimp [pbound]
      rw [Real.sq_sqrt]
      positivity
    let pack :
        (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ×
          (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → Chart (d - 1) × Chart (d - 1) :=
      fun w => (WithLp.toLp 2 w.1, WithLp.toLp 2 w.2)
    let D : Set ((ℝ × EuclideanSpace ℝ (Fin (d - 1))) ×
        (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
      (Icc 0 δ ×ˢ closure Y) ×ˢ (Icc 0 pbound ×ˢ Vset)
    have hDcompact : IsCompact D := by
      dsimp [D]
      exact (isCompact_Icc.prod (geo.compactSublevel.of_isClosed_subset
        isClosed_closure (closure_mono hYsub))).prod
        (isCompact_Icc.prod hVcompact)
    have hpack : Continuous pack := by fun_prop
    let Kbox := pack '' D
    have hKbox : IsCompact Kbox := hDcompact.image hpack
    have hTubeClosure : closure tube ⊆ Kbox := by
      intro z hz
      rcases hclosureCoords z hz with ⟨hq, hy, hp, _, hupp⟩
      have hfu := hfunstableBound (q₁ z) hq
      have hpSq : p₁ z ^ 2 ≤ pbound ^ 2 := by
        rw [hpbound_sq]
        calc
          p₁ z ^ 2 ≤ 2 * C₀ * (ε + geo.unstable (q₁ z)) := hupp
          _ ≤ 2 * C₀ * (ε + M) :=
            mul_le_mul_of_nonneg_left (add_le_add_right hfu ε) (by positivity)
      have hpupper : p₁ z ≤ pbound :=
        (sq_le_sq₀ hp.le hpbound_nonneg).mp hpSq
      have hv : p₂ z ∈ Vset := ⟨(q₂ z, p₂ z), hZmem z hz, rfl⟩
      change z ∈ pack '' D
      refine ⟨(((WithLp.ofLp z.1).1, (WithLp.ofLp z.1).2),
        ((WithLp.ofLp z.2).1, (WithLp.ofLp z.2).2)), ?_, ?_⟩
      · dsimp [D]
        exact ⟨⟨hq, hy⟩, ⟨⟨hp.le, hpupper⟩, hv⟩⟩
      · change (WithLp.toLp 2 (WithLp.ofLp z.1),
          WithLp.toLp 2 (WithLp.ofLp z.2)) = z
        rw [WithLp.toLp_ofLp, WithLp.toLp_ofLp]
    have hTubeCompact : IsCompact (closure tube) :=
      hKbox.of_isClosed_subset isClosed_closure hTubeClosure
    have hprojContinuous : Continuous (fun z : Chart (d - 1) × Chart (d - 1) =>
        ((WithLp.ofLp z.1).2, (WithLp.ofLp z.2).2)) := by fun_prop
    have htransProjCompact : IsCompact transProj := by
      dsimp [transProj]
      exact hTubeCompact.image hprojContinuous
    have htransProjSubset : transProj ⊆ Y ×ˢ Set.univ := by
      rintro ⟨y, v⟩ ⟨z, hz, hpair⟩
      rcases hpair with ⟨rfl, rfl⟩
      exact hZsubset (hZmem z hz)
    have hqImageClosure : closure qImage ⊆ closure Y := by
      apply closure_minimal ?_ isClosed_closure
      rintro y ⟨z, hz, rfl⟩
      exact (hclosureCoords z hz).2.1
    change IsCompact (closure tube) ∧ IsCompact transProj ∧
      transProj ⊆ Y ×ˢ Set.univ ∧ closure qImage ⊆ closure Y ∧
        closure Y ⊆ geo.transverseDomain
    exact ⟨hTubeCompact, htransProjCompact, htransProjSubset,
      hqImageClosure, hclosureYDomain⟩
  · have htubeEmpty : tube = ∅ := by
      ext z
      constructor
      · intro hz
        have hz' : z ∈ cuspTube Y Q geo.unstable k Ebar ε θ K δ := by
          simpa [tube] using hz
        simp only [cuspTube, Set.mem_ofPred_eq] at hz'
        linarith [hz'.1, hz'.2.1]
      · simp
    have hclosureEmpty : closure tube = ∅ := by simp [htubeEmpty]
    have hprojEmpty : transProj = ∅ := by simp [transProj, hclosureEmpty]
    have hqImageEmpty : qImage = ∅ := by simp [qImage, hclosureEmpty]
    change IsCompact (closure tube) ∧ IsCompact transProj ∧
      transProj ⊆ Y ×ˢ Set.univ ∧ closure qImage ⊆ closure Y ∧
        closure Y ⊆ geo.transverseDomain
    simp [hclosureEmpty, hprojEmpty, hqImageEmpty, hclosureYDomain]

end GKEK.Internal.Cusp

end
