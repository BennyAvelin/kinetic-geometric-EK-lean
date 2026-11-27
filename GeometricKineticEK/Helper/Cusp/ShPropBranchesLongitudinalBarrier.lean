/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.ShEqLongBound
public import GeometricKineticEK.Helper.Cusp.ShEqTube
public import GeometricKineticEK.Helper.Cusp.ShPropBranchesLongitudinalBarrier.CuspLongitudinalBarrierBoundaryValues
public import GeometricKineticEK.Helper.Cusp.ShPropBranchesLongitudinalBarrier.CuspLongitudinalBarrierGeneratorDifference
public import GeometricKineticEK.Helper.Cusp.ShPropBranchesLongitudinalBarrier.CuspLongitudinalCorrectionIntegrable
public import GeometricKineticEK.Helper.Cusp.ShPropBranchesLongitudinalBarrier.CuspLongitudinalParameterWindow
public import GeometricKineticEK.Helper.Cusp.ShPropBranchesLongitudinalBarrier.CuspLongitudinalTerminalGap
public import GeometricKineticEK.Helper.Cusp.ShPropBranchesLongitudinalBarrier.CuspLongitudinalTubeClosureCoordinates
public import GeometricKineticEK.Helper.Cusp.ShPropBranchesLongitudinalBarrier.CuspLongitudinalTubeCompactProjections
public import GeometricKineticEK.Helper.Cusp.ShPropBranchesLongitudinalBarrier.CuspLongitudinalTubeEntrance

/-!
# Longitudinal barrier on the positive cusp tube

Proves the longitudinal barrier step in the proof of Proposition (sh:prop:branches). The
fixed-centerline geometric and a.e. generator composition uses a large dependent target, so this
declaration allows 400,000 heartbeats. -/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace GKEK.Internal.Cusp

set_option linter.style.longLine false in
set_option maxHeartbeats 400000 in
-- The fixed-centerline geometry and generator estimates are composed across the full nested target.
/-- Proves the longitudinal barrier step in the proof of Proposition (sh:prop:branches). The large
dependent target and generator composition require the allowed 400,000 heartbeat budget. -/
theorem cuspLongitudinalBarrierConstruction {d : ℕ} (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ) (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb) (hstand : GKEK.Standing U qa qb) (hsharp : Filter.Tendsto (fun t : ℝ => geo.unstable t / t ^ 2) (nhdsWithin 0 (Ioi 0)) atTop) (force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y)) (lam γ P : ℝ) (hlam : lam < geo.height) (_hlevel : GKEK.IsLevel U qa qb lam) (A B : Set (Phase d)) (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B) (_hAB : Disjoint A B) (hγ : 0 < γ) (hP : 0 < P) (δ₀ c₀ C₀ ε₀ c₂ thetaStar : ℝ) (Ebar : ℝ → ℝ → ℝ) (hδ₀ : 0 < δ₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (_hε₀ : 0 < ε₀) (_hc₂ : 0 < c₂) (hthetaStar : 0 < thetaStar) (hcurve : ∀ ε ∈ Ioo 0 ε₀, Ebar ε 0 = ε * P ^ 2 / 2 ∧ ∀ t ∈ Icc 0 δ₀, HasDerivAt (Ebar ε) (γ * (ε / Real.sqrt (2 * (Ebar ε t + geo.unstable t)) - Real.sqrt (2 * (Ebar ε t + geo.unstable t)))) t) (hspeed : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 δ₀, c₀ * (ε + geo.unstable t) ≤ 2 * (Ebar ε t + geo.unstable t) ∧ 2 * (Ebar ε t + geo.unstable t) ≤ C₀ * (ε + geo.unstable t)) (_hwidth : Filter.Tendsto (fun δ => thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) (nhdsWithin 0 (Ioo 0 δ₀)) (nhds 0)) (hcalibration : 2 * thetaStar ≤ c₂ ∧ (∀ δ ∈ Ioc 0 δ₀, ∃ εδ, 0 < εδ ∧ εδ ≤ geo.unstable δ ∧ ∀ ε ∈ Ioo 0 (min ε₀ εδ), Ebar ε δ ≤ -2 * c₂ * γ * cuspProfileAction geo.unstable δ) ∧ ∀ K, 1 ≤ K → ∃ δK, 0 < δK ∧ δK ≤ min δ₀ force.positive.controls.a₁ ∧ ∀ δ ∈ Ioo 0 δK, ∃ εδ, 0 < εδ ∧ εδ ≤ geo.unstable δ ∧ ∀ ε ∈ Ioo 0 (min ε₀ εδ), thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ ≤ c₀ / 4 ∧ let Q := (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy; let Y := cuspTransverseWell geo.transverse geo.saddleRadius; let tube := cuspTube Y Q geo.unstable force.positive.controls.k (Ebar ε) ε (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) K δ; ∀ z ∈ closure tube, (WithLp.ofLp z.1).1 = δ → (WithLp.ofLp z.2).1 ^ 2 / 2 - geo.unstable δ ≤ -c₂ * γ * cuspProfileAction geo.unstable δ) : ∃ Cparallel : ℝ, 0 < Cparallel ∧ ∀ K, 1 ≤ K → ∃ δK, 0 < δK ∧ δK ≤ min δ₀ force.positive.controls.a₁ ∧ ∀ δ ∈ Ioo 0 δK, ∃ εδ, 0 < εδ ∧ εδ ≤ geo.unstable δ ∧ ∀ ε ∈ Ioo 0 (min ε₀ εδ), thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ ≤ c₀ / 4 ∧ let θ := thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ; let Q := (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy; let Y := cuspTransverseWell geo.transverse geo.saddleRadius; let tube := cuspTube Y Q geo.unstable force.positive.controls.k (Ebar ε) ε θ K δ; let Bparallel := fun z : Chart (d - 1) × Chart (d - 1) => let q := WithLp.ofLp z.1; let p := WithLp.ofLp z.2; cuspLongitudinalBarrier geo.unstable force.positive.controls.F force.positive.controls.k Cparallel force.positive.controls.C_R force.positive.controls.b ε θ K δ (Ebar ε) q.1 p.1; IsCompact (closure tube) ∧ K * (ε + force.positive.controls.k δ) < 7 * geo.saddleRadius / 16 ∧ let transProj := (fun z : Chart (d - 1) × Chart (d - 1) => ((WithLp.ofLp z.1).2, (WithLp.ofLp z.2).2)) '' closure tube; IsCompact transProj ∧ transProj ⊆ cuspTransverseWell geo.transverse geo.saddleRadius ×ˢ Set.univ ∧ closure ((fun z : Chart (d - 1) × Chart (d - 1) => (WithLp.ofLp z.1).2) '' closure tube) ⊆ closure (cuspTransverseWell geo.transverse geo.saddleRadius) ∧ closure (cuspTransverseWell geo.transverse geo.saddleRadius) ⊆ geo.transverseDomain ∧ (∀ z ∈ closure tube, 0 < (WithLp.ofLp z.2).1 ∧ c₀ / 2 * (ε + geo.unstable (WithLp.ofLp z.1).1) ≤ (WithLp.ofLp z.2).1 ^ 2 ∧ (WithLp.ofLp z.2).1 ^ 2 ≤ 2 * C₀ * (ε + geo.unstable (WithLp.ofLp z.1).1)) ∧ (∀ z ∈ closure tube, cuspChartPhase geo.chart (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2 ∉ A ∪ B) ∧ (∀ z ∈ closure tube, 0 ≤ Bparallel z) ∧ (∀ z ∈ closure tube, (|((WithLp.ofLp z.2).1 ^ 2 / 2 - geo.unstable (WithLp.ofLp z.1).1 - Ebar ε (WithLp.ofLp z.1).1)| = θ * (ε + geo.unstable (WithLp.ofLp z.1).1) → 1 ≤ Bparallel z)) ∧ (∀ T, 0 ≤ T → T < K → ∀ y v, y ∈ Y → Q y v ≤ T * ε → ∃ z ∈ closure tube, (WithLp.ofLp z.1).2 = y ∧ (WithLp.ofLp z.2).2 = v ∧ (WithLp.ofLp z.1).1 = 0 ∧ (WithLp.ofLp z.2).1 = Real.sqrt ε * P) ∧ ∀ᵐ z ∂(volume.restrict tube), GKEK.generator U γ ε (fun w : ℝ × Phase d => Bparallel (cuspPhaseCoordinates geo.chart w.2)) (0, cuspChartPhase geo.chart (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2) ≤ 0
 := by
  classical
  have hfcont : Continuous geo.unstable :=
    continuousOn_univ.mp (geo.unstable_convex.continuousOn isOpen_univ)
  have hfnonneg : ∀ t, 0 ≤ geo.unstable t := geo.unstable_nonneg
  obtain ⟨Cparallel, hCparallel, hbound⟩ :=
    cuspLongitudinalBarrierBound hd U qa qb geo hstand force γ P c₀ C₀
      hγ hP hc₀ hC₀
  have hgap := cuspLongitudinalTerminalGap geo hlam hA hB
  rcases hgap with ⟨r, hr, hterminalGap⟩
  rcases hcalibration with ⟨hcalθ, hcalExit, hcalForK⟩
  refine ⟨Cparallel, hCparallel, ?_⟩
  intro K hK
  let control := force.positive.controls
  obtain ⟨δKparam, hδKparamPos, hδKparamLe, hδKparamR, hparam⟩ :=
    cuspLongitudinalParameterWindow control geo.unstable_convex geo.unstable_nonneg
      geo.unstable_zero hsharp γ thetaStar c₀ geo.saddleRadius δ₀ r K
      hγ hthetaStar hc₀ geo.saddleRadius_pos hδ₀ hr (by linarith)
  obtain ⟨δKcal, hδKcalPos, hδKcalLe, hcalAt⟩ := hcalForK K hK
  let δK := min δKparam δKcal
  have hδKPos : 0 < δK := by
    dsimp [δK]
    exact lt_min hδKparamPos hδKcalPos
  have hδKle : δK ≤ min δ₀ control.a₁ := by
    dsimp [δK]
    exact le_trans (min_le_left _ _) hδKparamLe
  refine ⟨δK, hδKPos, ?_, ?_⟩
  · exact hδKle
  · intro δ hδmem
    have hδpos : 0 < δ := hδmem.1
    have hδlt : δ < δK := hδmem.2
    have hδltParam : δ < δKparam := lt_of_lt_of_le hδlt (min_le_left _ _)
    have hδltCal : δ < δKcal := lt_of_lt_of_le hδlt (min_le_right _ _)
    have hδParam : δ ∈ Ioo 0 δKparam := ⟨hδpos, hδltParam⟩
    have hδCal : δ ∈ Ioo 0 δKcal := ⟨hδpos, hδltCal⟩
    rcases hparam δ hδParam with ⟨hθpos, hθsmallParam, εparam, hεparamPos,
      hεparamLe, hcutParam⟩
    rcases hcalAt δ hδCal with ⟨εcal, hεcalPos, hεcalLe, hcalEps⟩
    let εδ := min εparam εcal
    have hεδPos : 0 < εδ := by
      dsimp [εδ]
      exact lt_min hεparamPos hεcalPos
    have hεδLe : εδ ≤ geo.unstable δ := by
      dsimp [εδ]
      exact le_trans (min_le_left _ _) hεparamLe
    refine ⟨εδ, hεδPos, hεδLe, ?_⟩
    intro ε hε
    have hεδ : ε < εδ := lt_of_lt_of_le hε.2 (min_le_right _ _)
    have hεparam : ε < εparam := lt_of_lt_of_le hεδ (min_le_left _ _)
    have hεcal : ε < εcal := lt_of_lt_of_le hεδ (min_le_right _ _)
    have hε₀ : ε < ε₀ := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hεparamMem : ε ∈ Ioo 0 εparam := ⟨hε.1, hεparam⟩
    have hεcalMem : ε ∈ Ioo 0 (min ε₀ εcal) := by
      exact ⟨hε.1, lt_min hε₀ hεcal⟩
    have hθsmall : thetaStar * γ * cuspProfileAction geo.unstable δ /
        geo.unstable δ ≤ c₀ / 4 := (hcalEps ε hεcalMem).1
    have hcut : K * (ε + control.k δ) < 7 * geo.saddleRadius / 16 :=
      hcutParam ε hεparamMem
    have hδKleParam : δK ≤ δKparam := min_le_left _ _
    have hδKle₀ : δK ≤ δ₀ :=
      le_trans hδKleParam (le_trans hδKparamLe (min_le_left _ _))
    have hδKleA₁ : δK ≤ control.a₁ :=
      le_trans hδKleParam (le_trans hδKparamLe (min_le_right _ _))
    have hδKleR : δK ≤ r := le_trans hδKleParam hδKparamR
    have hδle₀ : δ ≤ δ₀ := le_trans (le_of_lt hδlt) hδKle₀
    have hδa₁ : δ < control.a₁ := lt_of_lt_of_le hδlt hδKleA₁
    have hδleR : δ ≤ r := le_trans (le_of_lt hδlt) hδKleR
    have hεδ0 : ε ∈ Ioo 0 ε₀ := ⟨hε.1, hε₀⟩
    have hcurveε := hcurve ε hεδ0
    have hE0 : Ebar ε 0 = ε * P ^ 2 / 2 := hcurveε.1
    have hode : ∀ t ∈ Icc 0 δ,
        HasDerivAt (Ebar ε)
          (γ * (ε / Real.sqrt (2 * (Ebar ε t + geo.unstable t)) -
            Real.sqrt (2 * (Ebar ε t + geo.unstable t)))) t := by
      intro t ht
      exact hcurveε.2 t ⟨ht.1, le_trans ht.2 hδle₀⟩
    have hspeedδ : ∀ t ∈ Icc 0 δ,
        c₀ * (ε + geo.unstable t) ≤ 2 * (Ebar ε t + geo.unstable t) ∧
          2 * (Ebar ε t + geo.unstable t) ≤ C₀ * (ε + geo.unstable t) := by
      intro t ht
      exact hspeed ε hεδ0 t ⟨ht.1, le_trans ht.2 hδle₀⟩
    refine ⟨hθsmall, ?_⟩
    let θ : ℝ := thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ
    let Q : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin (d - 1)) → ℝ :=
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
    let Y : Set (EuclideanSpace ℝ (Fin (d - 1))) :=
      cuspTransverseWell geo.transverse geo.saddleRadius
    let tube : Set (Chart (d - 1) × Chart (d - 1)) :=
      cuspTube Y Q geo.unstable force.positive.controls.k (Ebar ε) ε θ K δ
    let Bparallel : Chart (d - 1) × Chart (d - 1) → ℝ := fun z =>
      let q := WithLp.ofLp z.1
      let p := WithLp.ofLp z.2
      cuspLongitudinalBarrier geo.unstable force.positive.controls.F
        force.positive.controls.k Cparallel force.positive.controls.C_R
        force.positive.controls.b ε θ K δ (Ebar ε) q.1 p.1
    have hK0 : 0 ≤ K := le_trans (by norm_num) hK
    have hKpos : 0 < K := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hK
    have hspeedNonneg : ∀ t ∈ Icc 0 δ, 0 ≤ geo.unstable t :=
      fun t _ => geo.unstable_nonneg t
    have hcontrolSubset : Icc 0 δ ⊆ Ico 0 control.a₁ := by
      intro t ht
      exact ⟨ht.1, lt_of_le_of_lt ht.2 hδa₁⟩
    have hkmono : MonotoneOn control.k (Icc 0 δ) := by
      intro s hs t ht hst
      exact control.k_monotone
        ⟨hs.1, lt_of_le_of_lt hs.2 hδa₁⟩
        ⟨ht.1, lt_of_le_of_lt ht.2 hδa₁⟩ hst
    have hcut8 : K * (ε + control.k δ) < 7 * geo.saddleRadius / 8 := by
      linarith [geo.saddleRadius_pos]
    have hproj := cuspLongitudinalTubeCompactProjections geo hstand.lip
      (k := control.k) (Ebar := Ebar ε) (ε := ε) (θ := θ) (K := K) (δ := δ)
      (c₀ := c₀) (C₀ := C₀) hε.1 hc₀ hθsmall hK0 hkmono hcut8 hspeedδ
    rcases hproj with ⟨hcompactTube, hcompactProj, hprojY, hclosureProj, hYdomain⟩
    have hcoords := cuspLongitudinalTubeClosureCoordinates
      (Y := Y) (Q := Q) (f := geo.unstable) (k := control.k) (Ebar := Ebar ε)
      (ε := ε) (θ := θ) (K := K) (δ := δ) (c₀ := c₀) (C₀ := C₀)
      hfcont hspeedNonneg hε.1 hc₀ hθsmall hspeedδ
    have hboundaryData := cuspLongitudinalCorrectionIntegrable control
      (C := Cparallel) (ε := ε) (θ := θ) (K := K) (δ := δ)
      hCparallel hε.1 hθpos hKpos hδpos hδa₁ hfcont.continuousOn hspeedNonneg
    have hboundary := cuspLongitudinalBarrierBoundaryValues
      (f := geo.unstable) (F := control.F) (k := control.k) (Ebar := Ebar ε)
      (C := Cparallel) (C_R := control.C_R) (b := control.b)
      (ε := ε) (θ := θ) (K := K) (δ := δ)
      hε.1 hθpos hspeedNonneg hboundaryData.1 hboundaryData.2
    have havoid (z : Chart (d - 1) × Chart (d - 1)) (hz : z ∈ closure tube) :
        cuspChartPhase geo.chart (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2
          (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2 ∉ A ∪ B := by
      have hc := hcoords z hz
      rcases hc with ⟨hq, hy, hp, hpl, hpu⟩
      apply hterminalGap (WithLp.ofLp z.1).1
      · exact ⟨hq.1, le_trans hq.2 hδleR⟩
      · exact hy
    have hEcont0 : ContinuousAt (Ebar ε) 0 := by
      have h0 : (0 : ℝ) ∈ Icc 0 δ₀ := ⟨le_rfl, hδ₀.le⟩
      exact (hcurveε.2 0 h0).continuousAt
    have hfcont0 : ContinuousAt geo.unstable 0 := hfcont.continuousAt
    have hkNonneg : ∀ t ∈ Ioo 0 δ, 0 ≤ control.k t := by
      intro t ht
      exact (control.k_pos t ⟨ht.1, lt_trans ht.2 hδa₁⟩).le
    have hentrance (T : ℝ) (y v : EuclideanSpace ℝ (Fin (d - 1)))
        (hTK : T < K) (hy : y ∈ Y) (hQ : Q y v ≤ T * ε) :
        cuspChartPoint 0 y (Real.sqrt ε * P) v ∈ closure tube := by
      exact cuspLongitudinalTubeEntrance
        (Y := Y) (Q := Q) (f := geo.unstable) (k := control.k) (Ebar := Ebar ε)
        (ε := ε) (θ := θ) (K := K) (δ := δ) (P := P) (T := T) (y := y) (v := v)
        hε.1 hθpos hK0 hδpos hP geo.unstable_zero hE0 hfcont0 hEcont0
        hkNonneg hTK hy hQ
    have hEderiv : ∀ t ∈ Ioo 0 δ, DifferentiableAt ℝ (Ebar ε) t := by
      intro t ht
      exact (hode t ⟨ht.1.le, ht.2.le⟩).differentiableAt
    have hfnonnegOpen : ∀ t ∈ Ioo 0 δ, 0 ≤ geo.unstable t := by
      intro t ht
      exact geo.unstable_nonneg t
    have hS : ∀ z ∈ tube, (WithLp.ofLp z.1).1 ∈ Ioo 0 δ := by
      intro z hz
      change 0 < (WithLp.ofLp z.1).1 ∧ (WithLp.ofLp z.1).1 < δ ∧ _ at hz
      exact ⟨hz.1, hz.2.1⟩
    have hgenDiff := cuspLongitudinalBarrierGeneratorDifference
      geo.chart U hstand.lip (S := tube) (f := geo.unstable) (F := control.F)
      (k := control.k) (Ebar := Ebar ε) (C := Cparallel) (C_R := control.C_R)
      (b := control.b) (γ := γ) (ε := ε) (θ := θ) (K := K) (δ := δ)
      hγ hε.1 hθpos hS geo.unstable_convex hfnonnegOpen hEderiv hboundaryData.1
    have hgenSquare := hbound ε θ K δ hε.1 hθpos hθsmall hK hδpos hδa₁
      (Ebar ε) hE0 hode hspeedδ
    have hEcontIcc : ContinuousOn (Ebar ε) (Icc 0 δ) := by
      intro t ht
      exact (hode t ht).continuousAt.continuousWithinAt
    let clamp : ℝ → ℝ := fun t => max 0 (min t δ)
    have hclampCont : Continuous clamp := by
      dsimp [clamp]
      fun_prop
    have hclampRange : ∀ t, clamp t ∈ Icc 0 δ := by
      intro t
      dsimp [clamp]
      constructor
      · exact le_max_left _ _
      · exact max_le_iff.mpr ⟨hδpos.le, min_le_right _ _⟩
    let EbarExt : ℝ → ℝ := fun t => Ebar ε (clamp t)
    have hEbarExt : Continuous EbarExt :=
      hEcontIcc.comp_continuous hclampCont hclampRange
    have hkcontIcc : ContinuousOn control.k (Icc 0 δ) :=
      control.k_locally_lipschitz.continuousOn.mono hcontrolSubset
    let kExt : ℝ → ℝ := fun t => control.k (clamp t)
    have hkExt : Continuous kExt := hkcontIcc.comp_continuous hclampCont hclampRange
    let q₁ : Chart (d - 1) × Chart (d - 1) → ℝ := fun z => (WithLp.ofLp z.1).1
    let q₂ : Chart (d - 1) × Chart (d - 1) → EuclideanSpace ℝ (Fin (d - 1)) :=
      fun z => (WithLp.ofLp z.1).2
    let p₁ : Chart (d - 1) × Chart (d - 1) → ℝ := fun z => (WithLp.ofLp z.2).1
    let p₂ : Chart (d - 1) × Chart (d - 1) → EuclideanSpace ℝ (Fin (d - 1)) :=
      fun z => (WithLp.ofLp z.2).2
    have hbaseQ : Continuous (fun z : Chart (d - 1) × Chart (d - 1) => WithLp.ofLp z.1) := by
      change Continuous ((WithLp.ofLp : Chart (d - 1) → ℝ ×
        EuclideanSpace ℝ (Fin (d - 1))) ∘ Prod.fst)
      exact (WithLp.prod_continuous_ofLp 2 ℝ (EuclideanSpace ℝ (Fin (d - 1)))).comp
        continuous_fst
    have hbaseP : Continuous (fun z : Chart (d - 1) × Chart (d - 1) => WithLp.ofLp z.2) := by
      change Continuous ((WithLp.ofLp : Chart (d - 1) → ℝ ×
        EuclideanSpace ℝ (Fin (d - 1))) ∘ Prod.snd)
      exact (WithLp.prod_continuous_ofLp 2 ℝ (EuclideanSpace ℝ (Fin (d - 1)))).comp
        continuous_snd
    have hq₁ : Continuous q₁ := continuous_fst.comp hbaseQ
    have hq₂ : Continuous q₂ := continuous_snd.comp hbaseQ
    have hp₁ : Continuous p₁ := continuous_fst.comp hbaseP
    have hp₂ : Continuous p₂ := continuous_snd.comp hbaseP
    have hGcont : Continuous geo.transverse :=
      continuousOn_univ.mp (geo.transverse_convex.continuousOn isOpen_univ)
    have hUcont : Continuous U := hstand.lip.continuous
    have hplaneCoordinates : Continuous
        (fun y : EuclideanSpace ℝ (Fin (d - 1)) =>
          geo.chart.symm (WithLp.toLp 2 (0, y))) := by
      exact geo.chart.symm.continuous.comp (by fun_prop)
    have hRcont : Continuous (fun y : EuclideanSpace ℝ (Fin (d - 1)) =>
        cuspRemainder geo.chart U geo.height geo.unstable geo.transverse 0 y) := by
      simp only [cuspRemainder]
      change Continuous (fun y => U (geo.chart.symm (WithLp.toLp 2 (0, y))) -
        (geo.height - geo.unstable 0 + geo.transverse y))
      have hconst : Continuous (fun _ : EuclideanSpace ℝ (Fin (d - 1)) =>
          geo.height - geo.unstable 0) := continuous_const
      exact (hUcont.comp hplaneCoordinates).sub (hconst.add hGcont)
    have hWcont : Continuous (cuspPlaneData geo.chart U geo.height geo.unstable
        geo.transverse).potential := by
      change Continuous (fun y => geo.transverse y +
        cuspRemainder geo.chart U geo.height geo.unstable geo.transverse 0 y)
      exact hGcont.add hRcont
    have hQcont : Continuous (fun z => Q (q₂ z) (p₂ z)) := by
      change Continuous (fun z =>
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential (q₂ z) +
          ‖p₂ z‖ ^ 2 / 2)
      exact (hWcont.comp hq₂).add (by fun_prop)
    have hwidthLeft : Continuous (fun z =>
        |(p₁ z) ^ 2 / 2 - geo.unstable (q₁ z) - EbarExt (q₁ z)|) := by
      have hpSq : Continuous (fun z => (p₁ z) ^ 2 / 2) := (hp₁.pow 2).div_const 2
      exact continuous_abs.comp
        (((hpSq.sub (hfcont.comp hq₁)).sub (hEbarExt.comp hq₁)))
    have hwidthRight : Continuous (fun z => θ * (ε + geo.unstable (q₁ z))) := by
      fun_prop
    have henergyRight : Continuous (fun z => K * (ε + kExt (q₁ z))) := by
      exact continuous_const.mul (continuous_const.add (hkExt.comp hq₁))
    let tubeOpen : Set (Chart (d - 1) × Chart (d - 1)) :=
      {z | 0 < q₁ z ∧ q₁ z < δ ∧ 0 < p₁ z ∧
        |(p₁ z) ^ 2 / 2 - geo.unstable (q₁ z) - EbarExt (q₁ z)| <
          θ * (ε + geo.unstable (q₁ z)) ∧
        geo.transverse (q₂ z) < geo.saddleRadius ∧ Q (q₂ z) (p₂ z) < K * (ε + kExt (q₁ z))}
    have hTubeOpen : IsOpen tubeOpen := by
      have h1 : IsOpen {z | 0 < q₁ z} := isOpen_lt continuous_const hq₁
      have h2 : IsOpen {z | q₁ z < δ} := isOpen_lt hq₁ continuous_const
      have h3 : IsOpen {z | 0 < p₁ z} := isOpen_lt continuous_const hp₁
      have h4 : IsOpen {z |
          |(p₁ z) ^ 2 / 2 - geo.unstable (q₁ z) - EbarExt (q₁ z)| <
            θ * (ε + geo.unstable (q₁ z))} := isOpen_lt hwidthLeft hwidthRight
      have h5 : IsOpen {z | geo.transverse (q₂ z) < geo.saddleRadius} :=
        isOpen_lt (hGcont.comp hq₂) continuous_const
      have h6 : IsOpen {z | Q (q₂ z) (p₂ z) < K * (ε + kExt (q₁ z))} :=
        isOpen_lt hQcont henergyRight
      change IsOpen ({z | 0 < q₁ z} ∩ ({z | q₁ z < δ} ∩ ({z | 0 < p₁ z} ∩
        ({z | |(p₁ z) ^ 2 / 2 - geo.unstable (q₁ z) - EbarExt (q₁ z)| <
          θ * (ε + geo.unstable (q₁ z))} ∩
        ({z | geo.transverse (q₂ z) < geo.saddleRadius} ∩
        {z | Q (q₂ z) (p₂ z) < K * (ε + kExt (q₁ z))})))))
      exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))
    have hTubeEq : tube = tubeOpen := by
      ext z
      simp only [tube, tubeOpen, cuspTube, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hq0, hqδ, hp0, hwidth, hy, hQ⟩
        have hq : q₁ z ∈ Ioo 0 δ := ⟨hq0, hqδ⟩
        have hclamp : clamp (q₁ z) = q₁ z := by
          simp [clamp, min_eq_left hq.2.le, max_eq_right hq.1.le]
        have hEeq : EbarExt (q₁ z) = Ebar ε (q₁ z) := by
          simp [EbarExt, hclamp]
        have hkEq : kExt (q₁ z) = control.k (q₁ z) := by
          simp [kExt, hclamp]
        refine ⟨hq0, hqδ, hp0, ?_, hy, ?_⟩
        · rw [hEeq]
          exact hwidth
        · rw [hkEq]
          exact hQ
      · rintro ⟨hq0, hqδ, hp0, hwidth, hy, hQ⟩
        have hq : q₁ z ∈ Ioo 0 δ := ⟨hq0, hqδ⟩
        have hclamp : clamp (q₁ z) = q₁ z := by
          simp [clamp, min_eq_left hq.2.le, max_eq_right hq.1.le]
        have hEeq : EbarExt (q₁ z) = Ebar ε (q₁ z) := by
          simp [EbarExt, hclamp]
        have hkEq : kExt (q₁ z) = control.k (q₁ z) := by
          simp [kExt, hclamp]
        refine ⟨hq0, hqδ, hp0, ?_, hy, ?_⟩
        · rw [← hEeq]
          exact hwidth
        · rw [← hkEq]
          exact hQ
    have hTubeMeas : MeasurableSet tube := by
      rw [hTubeEq]
      exact hTubeOpen.measurableSet
    have hTubeMem : ∀ᵐ z ∂(volume.restrict tube), z ∈ tube :=
      ae_restrict_mem hTubeMeas
    have hgen : ∀ᵐ z ∂(volume.restrict tube),
        GKEK.generator U γ ε
          (fun w : ℝ × Phase d => Bparallel (cuspPhaseCoordinates geo.chart w.2))
          (0, cuspChartPhase geo.chart (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2
            (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2) ≤ 0 := by
      filter_upwards [hgenSquare, hgenDiff, hTubeMem] with z hsquare hdiff hztube
      have hp : 0 < (WithLp.ofLp z.2).1 := by
        change 0 < (WithLp.ofLp z.1).1 ∧ (WithLp.ofLp z.1).1 < δ ∧
          0 < (WithLp.ofLp z.2).1 ∧ _ ∧ _ ∧ _ at hztube
        exact hztube.2.2.1
      have hscaled :
          GKEK.generator U γ ε
              (fun w : ℝ × Phase d =>
                let qw := WithLp.ofLp (geo.chart w.2.q)
                let pw := WithLp.ofLp (geo.chart.linearIsometryEquiv w.2.p)
                (pw.1 ^ 2 / 2 - geo.unstable qw.1 - Ebar ε qw.1) ^ 2 /
                  (θ ^ 2 * (ε + geo.unstable qw.1) ^ 2))
              (0, cuspChartPhase geo.chart (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2
                (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2) ≤
            (WithLp.ofLp z.2).1 *
              (Cparallel * ε /
                  (θ ^ 2 * (ε + geo.unstable (WithLp.ofLp z.1).1) ^ (3 / 2 : ℝ)) +
                Cparallel * (control.F (WithLp.ofLp z.1).1 + control.C_R * K ^ control.b *
                  (ε ^ control.b + control.k (WithLp.ofLp z.1).1 ^ control.b)) /
                  (θ * (ε + geo.unstable (WithLp.ofLp z.1).1))) := by
        have hmul := mul_le_mul_of_nonneg_left hsquare hp.le
        calc
          GKEK.generator U γ ε
              (fun w : ℝ × Phase d =>
                let qw := WithLp.ofLp (geo.chart w.2.q)
                let pw := WithLp.ofLp (geo.chart.linearIsometryEquiv w.2.p)
                (pw.1 ^ 2 / 2 - geo.unstable qw.1 - Ebar ε qw.1) ^ 2 /
                  (θ ^ 2 * (ε + geo.unstable qw.1) ^ 2))
              (0, cuspChartPhase geo.chart (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2
                (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2) =
              (WithLp.ofLp z.2).1 * ((1 / (WithLp.ofLp z.2).1) *
                GKEK.generator U γ ε
                  (fun w : ℝ × Phase d =>
                    let qw := WithLp.ofLp (geo.chart w.2.q)
                    let pw := WithLp.ofLp (geo.chart.linearIsometryEquiv w.2.p)
                    (pw.1 ^ 2 / 2 - geo.unstable qw.1 - Ebar ε qw.1) ^ 2 /
                      (θ ^ 2 * (ε + geo.unstable qw.1) ^ 2))
                  (0, cuspChartPhase geo.chart (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2
                    (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2)) := by
            field_simp [ne_of_gt hp]
          _ ≤ (WithLp.ofLp z.2).1 *
              (Cparallel * ε /
                  (θ ^ 2 * (ε + geo.unstable (WithLp.ofLp z.1).1) ^ (3 / 2 : ℝ)) +
                Cparallel * (control.F (WithLp.ofLp z.1).1 + control.C_R * K ^ control.b *
                  (ε ^ control.b + control.k (WithLp.ofLp z.1).1 ^ control.b)) /
                  (θ * (ε + geo.unstable (WithLp.ofLp z.1).1))) := hmul
      have hdiffB := hdiff
      simp only [cuspPhaseCoordinates] at hdiffB
      calc
        GKEK.generator U γ ε
            (fun w : ℝ × Phase d => Bparallel (cuspPhaseCoordinates geo.chart w.2))
            (0, cuspChartPhase geo.chart (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2
              (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2) =
          GKEK.generator U γ ε
            (fun w : ℝ × Phase d =>
              let qw := WithLp.ofLp (geo.chart w.2.q)
              let pw := WithLp.ofLp (geo.chart.linearIsometryEquiv w.2.p)
              (pw.1 ^ 2 / 2 - geo.unstable qw.1 - Ebar ε qw.1) ^ 2 /
                (θ ^ 2 * (ε + geo.unstable qw.1) ^ 2))
            (0, cuspChartPhase geo.chart (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2
              (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2) -
            (WithLp.ofLp z.2).1 *
              (Cparallel * ε /
                  (θ ^ 2 * (ε + geo.unstable (WithLp.ofLp z.1).1) ^ (3 / 2 : ℝ)) +
                Cparallel * (control.F (WithLp.ofLp z.1).1 + control.C_R * K ^ control.b *
                  (ε ^ control.b + control.k (WithLp.ofLp z.1).1 ^ control.b)) /
                  (θ * (ε + geo.unstable (WithLp.ofLp z.1).1))) := hdiffB
        _ ≤ 0 := by linarith [hscaled]
    exact ⟨hcompactTube, hcut, hcompactProj, hprojY, hclosureProj, hYdomain,
      (fun z hz => by
        have hc := hcoords z hz
        exact ⟨hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩),
      havoid,
      (fun z hz => by
        have hq := hcoords z hz
        change 0 ≤ cuspLongitudinalBarrier geo.unstable control.F control.k Cparallel
          control.C_R control.b ε θ K δ (Ebar ε)
          (WithLp.ofLp z.1).1 (WithLp.ofLp z.2).1
        exact (hboundary (WithLp.ofLp z.1).1 hq.1 (WithLp.ofLp z.2).1).1),
      (fun z hz hface => by
        have hq := hcoords z hz
        change 1 ≤ cuspLongitudinalBarrier geo.unstable control.F control.k Cparallel
          control.C_R control.b ε θ K δ (Ebar ε)
          (WithLp.ofLp z.1).1 (WithLp.ofLp z.2).1
        apply (hboundary (WithLp.ofLp z.1).1 hq.1 (WithLp.ofLp z.2).1).2
        exact hface),
      (by
        intro T hT hTK y v hy hQ
        have hTK' : T < K := hTK
        have h0K : 0 ≤ K := hK0
        have hz := hentrance T y v hTK' hy hQ
        refine ⟨cuspChartPoint 0 y (Real.sqrt ε * P) v, hz, ?_, ?_, ?_, ?_⟩ <;>
          simp [cuspChartPoint]),
      hgen⟩

end GKEK.Internal.Cusp

end
