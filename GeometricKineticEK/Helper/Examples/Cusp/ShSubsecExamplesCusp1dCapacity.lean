/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.cusp1dU
public import GeometricKineticEK.Helper.Assembly.EncTerminalDisjointness
public import GeometricKineticEK.Helper.Cusp.ShCorLinear
public import GeometricKineticEK.Helper.Examples.Cusp.EncCapCusp
public import GeometricKineticEK.Helper.Examples.Cusp.ShSubsecExamplesCusp1dCommHeight
public import GeometricKineticEK.Helper.Examples.Cusp.ShSubsecExamplesCusp1dCuspForce
public import GeometricKineticEK.Helper.Examples.Cusp.ShSubsecExamplesCusp1dCuspGeometry
public import GeometricKineticEK.Helper.Examples.Cusp.ShSubsecExamplesCusp1dCuspSeparation
public import GeometricKineticEK.Helper.Examples.Cusp.ShSubsecExamplesCusp1dStanding
public import GeometricKineticEK.Helper.Examples.Std.StdEuclideanFinZeroVolume

/-! # Capacity of the one-dimensional cusp example -/

@[expose] public section

open MeasureTheory Set Filter Topology Asymptotics
open scoped ENNReal

namespace GKEK.Internal.Examples.Cusp

private theorem cusp1dCapacityScale_eq
    {hd : Module.finrank ℝ (GKEK.Pos 1) = (1 - 1) + 1}
    (geo : GKEK.Internal.Cusp.CuspGeometryData hd GKEK.cusp1dU)
    (hheight : geo.height = 1)
    (hsaddle : geo.saddleRadius = 1 / 2)
    (htransverse : geo.transverse = (fun _ : EuclideanSpace ℝ (Fin 0) => 0))
    (ε : ℝ) :
    GKEK.Internal.Cusp.cuspCapacityScale geo.height geo.saddleRadius ε geo.transverse =
      ε * Real.exp (-1 / ε) := by
  have hdomain :
      {y : EuclideanSpace ℝ (Fin 0) | (0 : ℝ) < (1 / 2 : ℝ)} = Set.univ := by
    ext y
    simp
  have hvolume : volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
    rw [GKEK.Internal.Examples.Std.euclideanFinZeroVolume.{0}.1]
    simp
  have hrealVolume : volume.real (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
    rw [Measure.real_def, hvolume]
    simp
  simp [GKEK.Internal.Cusp.cuspCapacityScale, hheight, hsaddle, htransverse, hrealVolume]

private theorem cusp1dCapacity_eventually_pos_finite
    {l : Filter ℝ} (c s : ℝ → ℝ≥0∞)
    (hs : ∀ᶠ ε in l, 0 < s ε ∧ s ε < ⊤)
    (hlim : Tendsto (fun ε => c ε / s ε) l (𝓝 (1 : ℝ≥0∞))) :
    ∀ᶠ ε in l, 0 < c ε ∧ c ε < ⊤ := by
  have hquot : ∀ᶠ ε in l, c ε / s ε ∈ Ioo (0 : ℝ≥0∞) ⊤ :=
    hlim.eventually_mem (Ioo_mem_nhds zero_lt_one ENNReal.one_lt_top)
  filter_upwards [hquot, hs] with ε hquot hsε
  have hs0 : s ε ≠ 0 := ne_of_gt hsε.1
  have hsTop : s ε ≠ ⊤ := hsε.2.ne
  have hcancel : c ε / s ε * s ε = c ε := ENNReal.div_mul_cancel hs0 hsTop
  have hcTop : c ε ≠ ⊤ := by
    rw [← hcancel]
    exact ENNReal.mul_ne_top hquot.2.ne hsTop
  have hc0 : c ε ≠ 0 := by
    rw [← hcancel]
    exact mul_ne_zero hquot.1.ne' hs0
  exact ⟨lt_of_le_of_ne bot_le (Ne.symm hc0), hcTop.lt_top⟩

/-! Section (sh:subsec:examples). -/
/-- Section (sh:subsec:examples): for every common level and pair of admissible terminals in the
one-dimensional cusp, the selected adjoint boundary sources have finite mass asymptotic to
`ε exp(-1/ε)`, and so does the extended geometric cusp capacity after taking its real value. -/
theorem cusp1dCapacity
    {hd : Module.finrank ℝ (GKEK.Pos 1) = (1 - 1) + 1}
    (lam : ℝ)
    (hlevel : GKEK.IsLevel GKEK.cusp1dU
      (EuclideanSpace.single 0 (-1 : ℝ)) (EuclideanSpace.single 0 1) lam)
    (A B : Set (GKEK.Phase 1))
    (hA : GKEK.IsTerminal GKEK.cusp1dU lam (EuclideanSpace.single 0 (-1 : ℝ)) A)
    (hB : GKEK.IsTerminal GKEK.cusp1dU lam (EuclideanSpace.single 0 1) B)
    (γ : ℝ) (hγ : 0 < γ) :
    ∃ ηA ηB : ℝ → Measure (GKEK.Phase 1),
      (∀ ε > 0, GKEK.Internal.Assembly.IsAdjointBoundarySource GKEK.cusp1dU γ ε A B
        (GKEK.Internal.Wells.selectedAdjointPotential GKEK.cusp1dU γ ε A B)
        (ηA ε) (ηB ε)) ∧
      (∀ ε > 0, GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) < ⊤) ∧
      Filter.Tendsto
        (fun ε => GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) /
          ENNReal.ofReal (ε * Real.exp (-1 / ε)))
        (nhdsWithin 0 (Ioi 0)) (𝓝 1) ∧
      (∀ᶠ ε in nhdsWithin 0 (Ioi 0),
        0 < GKEK.capCusp hd GKEK.cusp1dU A B ε ∧
          GKEK.capCusp hd GKEK.cusp1dU A B ε < ⊤) ∧
      (fun ε => (GKEK.capCusp hd GKEK.cusp1dU A B ε).toReal) ~[nhdsWithin 0 (Ioi 0)]
        fun ε => ε * Real.exp (-1 / ε) := by
  let qa : GKEK.Pos 1 := EuclideanSpace.single 0 (-1 : ℝ)
  let qb : GKEK.Pos 1 := EuclideanSpace.single 0 (1 : ℝ)
  have hU : GKEK.Standing GKEK.cusp1dU qa qb := by
    simpa [qa, qb] using GKEK.Internal.Examples.Cusp.cusp1dStanding
  have hcomm := GKEK.Internal.Examples.Cusp.cusp1dCommHeight
  have hlevel' : GKEK.IsLevel GKEK.cusp1dU qa qb lam := by
    simpa [qa, qb, GKEK.IsLevel, hcomm] using hlevel
  obtain ⟨geo, hgeo⟩ := GKEK.Internal.Examples.Cusp.cusp1dGeometry (hd := hd)
  obtain ⟨sep, hsep⟩ := GKEK.Internal.Examples.Cusp.cusp1dSeparation geo hgeo
  rcases hgeo with
    ⟨hheight, _hradius, _hdomain, hunstable, htransverse, _hmodulus, _hcompact,
      hsaddle, _hchart, _hremainder⟩
  rcases hsep with
    ⟨hsepChart, hsepHeight, hsepRadius, hsepDomain, hsepUnstable, hsepTransverse,
      _hsepModulus, _hsepCompactRadius, hsepSaddleRadius, _hsepScale, _hsepGap,
      _hsepDomainSet, _hsepFrontier⟩
  obtain ⟨force, _hforceA, _hforceC, _hforceDerivative⟩ :=
    GKEK.Internal.Examples.Cusp.cusp1dForce geo
      ⟨hheight, _hradius, _hdomain, hunstable, htransverse, _hmodulus, _hcompact,
        hsaddle, _hchart, _hremainder⟩
  have hsharpPack := GKEK.Internal.Cusp.cuspSharpFromOriginalForce geo force hU.lip
  have hsharp : GKEK.Internal.Cusp.CuspSharpProfile sep.unstable := by
    rw [hsepUnstable]
    exact hsharpPack.1
  have hlinear : ∀ σ, σ ∈ ({-1, 1} : Set ℝ) →
      ∀ᵐ z ∂(volume.restrict (Ioo 0 force.a₁ ×ˢ sep.transverseDomain)),
        |deriv (fun t => GKEK.Internal.Cusp.cuspMixedRemainder sep.chart
          GKEK.cusp1dU sep.height sep.unstable sep.transverse (σ * t) z.2) z.1| ≤
            force.C * (z.1 + Real.sqrt (sep.transverse z.2)) ∧
        ‖gradient (fun y => GKEK.Internal.Cusp.cuspMixedRemainder sep.chart
          GKEK.cusp1dU sep.height sep.unstable sep.transverse (σ * z.1) y) z.2‖ ≤
            force.C * z.1 := by
    intro σ hσ
    simpa only [hsepChart, hsepHeight, hsepUnstable, hsepTransverse, hsepDomain] using
      (hsharpPack.2 σ hσ).2.2 σ hσ
  have hprofile : ∀ σ, σ ∈ ({-1, 1} : Set ℝ) →
      (∫⁻ t in Ioc 0 force.a₁,
        (ENNReal.ofReal (Real.sqrt (sep.unstable (σ * t))))⁻¹ ∂volume) < ⊤ ∧
      Filter.Tendsto (fun δ => sep.unstable (σ * δ) /
        GKEK.Internal.Cusp.cuspProfileAction (fun t => sep.unstable (σ * t)) δ *
          ∫ t in Ioc 0 δ, t / sep.unstable (σ * t) ∂volume)
        (nhdsWithin 0 (Ioo 0 force.a₁)) (nhds 0) := by
    intro σ hσ
    rcases hsharpPack.2 σ hσ with ⟨hint, hlimit, _hforce⟩
    exact ⟨by simpa only [hsepUnstable] using hint,
      by simpa only [hsepUnstable] using hlimit⟩
  have hdisj : Disjoint A B := by
    have hterm := GKEK.Internal.Assembly.terminalDisjointness
      GKEK.cusp1dU qa qb hU lam hlevel' B hB
    exact (hterm.2.2.2 A hA).2.1
  have hcor := GKEK.Internal.Cusp.cuspLinearCorollary hd GKEK.cusp1dU qa qb hU
  obtain ⟨_forceGen, μA, μB, ηA, ηB, hsource, hfinite, hmassLimit, hcapLimit, _hbranches⟩ :=
    hcor.1 sep hsharp lam γ hlevel' hγ A B hA hB hdisj force.a₁ force.C
      force.a₁_pos (hsepRadius ▸ force.a₁_lt) force.C_nonneg hlinear hprofile
  have hsource' : ∀ ε > 0,
      GKEK.Internal.Assembly.IsAdjointBoundarySource GKEK.cusp1dU γ ε A B
        (GKEK.Internal.Wells.selectedAdjointPotential GKEK.cusp1dU γ ε A B)
        (ηA ε) (ηB ε) := by
    intro ε hε
    exact (hsource ε hε).2.2.2.2.2.2.2.2.2.1
  have hscale : ∀ ε : ℝ,
      GKEK.Internal.Cusp.cuspCapacityScale sep.height sep.saddleRadius ε sep.transverse =
        ε * Real.exp (-1 / ε) := by
    intro ε
    rw [hsepHeight, hsepSaddleRadius, hsepTransverse]
    exact cusp1dCapacityScale_eq geo hheight hsaddle htransverse ε
  have henc := GKEK.Internal.Examples.Cusp.encCapCuspSourceEncoding hd
    GKEK.cusp1dU qa qb hU lam hlevel' A B hA hB
  have hcapLimitEnc : Tendsto
      (fun ε => GKEK.capCusp hd GKEK.cusp1dU A B ε /
        ENNReal.ofReal
          (GKEK.Internal.Cusp.cuspCapacityScale sep.height sep.saddleRadius ε sep.transverse))
      (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
    refine hcapLimit.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [henc.2 ε hε]
  have hmassLimit' : Tendsto
      (fun ε => GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) /
        ENNReal.ofReal (ε * Real.exp (-1 / ε)))
      (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
    refine hmassLimit.congr' ?_
    filter_upwards [] with ε
    rw [hscale]
  have hcapLimit' : Tendsto
      (fun ε => GKEK.capCusp hd GKEK.cusp1dU A B ε /
        ENNReal.ofReal (ε * Real.exp (-1 / ε)))
      (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
    refine hcapLimitEnc.congr' ?_
    filter_upwards [] with ε
    rw [hscale]
  have hscalePos : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      0 < ENNReal.ofReal (ε * Real.exp (-1 / ε)) ∧
        ENNReal.ofReal (ε * Real.exp (-1 / ε)) < ⊤ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ⟨ENNReal.ofReal_pos.mpr (mul_pos hε (Real.exp_pos _)), ENNReal.ofReal_lt_top⟩
  have hcapGuard := cusp1dCapacity_eventually_pos_finite
    (fun ε => GKEK.capCusp hd GKEK.cusp1dU A B ε)
    (fun ε => ENNReal.ofReal (ε * Real.exp (-1 / ε))) hscalePos hcapLimit'
  have hcapRatioReal : Tendsto
      (fun ε => (GKEK.capCusp hd GKEK.cusp1dU A B ε /
        ENNReal.ofReal (ε * Real.exp (-1 / ε))).toReal)
      (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
    simpa only [Function.comp_def, ENNReal.toReal_one] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hcapLimit'
  have hcapRealRatio : Tendsto
      (fun ε => (GKEK.capCusp hd GKEK.cusp1dU A B ε).toReal /
        (ε * Real.exp (-1 / ε)))
      (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
    refine hcapRatioReal.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (le_of_lt (mul_pos hε (Real.exp_pos _)))]
  have hcapEquivalent := Asymptotics.isEquivalent_of_tendsto_one hcapRealRatio
  refine ⟨ηA, ηB, hsource', ?_, hmassLimit', hcapGuard, ?_⟩
  · intro ε hε
    exact hfinite ε hε
  · exact hcapEquivalent

end GKEK.Internal.Examples.Cusp

end
