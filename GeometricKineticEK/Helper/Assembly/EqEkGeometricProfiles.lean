/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Helper.Diffusive.CgPropGlobalGeometry

/-! # Original-scale geometric profile asymptotics -/

@[expose] public section

namespace GKEK.Internal.Assembly

open Filter Set Topology Asymptotics

set_option maxHeartbeats 400000 in
-- The exact source target includes the full global-separation predicate from the frozen saddle.
/-- Equation (eq:ek-geometric-profiles): the shared selected saddle profiles give the distance and
cut asymptotics. -/
theorem ekGeometricProfilesFromSaddle {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d) (hU : GKEK.Standing U qa qb)
    (γ : ℝ) (hγ : 0 < γ) (lam : ℝ) (_hlevel : GKEK.IsLevel U qa qb lam)
    (A B : Set (GKEK.Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hs a rs : ℝ) (I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I)
    (N : Set (GKEK.Phase d))
    (hN : N = (fun c => z + P c) ''
      GKEK.Internal.Assembly.chartPairSet (I.1 ×ˢ I.2))
    (hPlacement : Disjoint (A ∪ B) (closure N) ∧
      ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hs - rs) :
    let r0 := GKEK.Internal.Diffusive.selectedSaddleProfileRadius hS
    let g := GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hS
    let G := GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS
    let modulus := GKEK.Internal.Diffusive.selectedSaddleProfileModulus hS
    let δ := GKEK.Internal.Diffusive.selectedSaddleDefectScale hS
    0 < r0 ∧ ConvexOn ℝ univ g ∧ ConvexOn ℝ univ G ∧
    (∀ s, 0 ≤ g s) ∧ (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0 ∧
    Bornology.IsBounded {s | g s < r0} ∧ Bornology.IsBounded {y | G y < r0} ∧
    Hs = GKEK.ham U z ∧ MonotoneOn modulus (Set.Icc 0 r0) ∧
    (∀ t ∈ Set.Icc 0 r0, 0 ≤ modulus t) ∧ modulus 0 = 0 ∧
    Filter.Tendsto (fun t : ℝ => modulus t / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    (∀ s y, g s < r0 → G y < r0 →
      |GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)| ≤
        modulus (g s) + modulus (G y)) ∧
    0 < rs ∧ 4 * rs < r0 ∧ I = ({s | g s < 4 * rs}, {y | G y < rs}) ∧
    (∀ ε > 0, 0 < δ ε) ∧ MonotoneOn δ (Set.Ioi 0) ∧
    Filter.Tendsto δ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Filter.Tendsto (fun ε => δ ε / (ε * Real.log (1 / ε)))
      (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
    (∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      0 < (GKEK.Raw.distP U P.symm A B ε).toReal ∧
      GKEK.Raw.distP U P.symm A B ε < ⊤ ∧
      0 < (GKEK.cutP hd U P A B ε).toReal ∧ GKEK.cutP hd U P A B ε < ⊤) ∧
    (fun ε : ℝ => (GKEK.Raw.distP U P.symm A B ε).toReal) ~[nhdsWithin 0 (Set.Ioi 0)]
      (fun ε => Real.exp (Hs / ε) *
        GKEK.Internal.Diffusive.profileIntegral g I.1 ε) ∧
    (fun ε : ℝ => (GKEK.cutP hd U P A B ε).toReal) ~[nhdsWithin 0 (Set.Ioi 0)]
      (fun ε => Real.exp (-Hs / ε) *
        GKEK.Internal.Diffusive.transverseProfileIntegral G I.2 ε) := by
  classical
  let r0 := GKEK.Internal.Diffusive.selectedSaddleProfileRadius hS
  let g := GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hS
  let G := GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS
  let modulus := GKEK.Internal.Diffusive.selectedSaddleProfileModulus hS
  let δ := GKEK.Internal.Diffusive.selectedSaddleDefectScale hS
  rcases GKEK.Internal.Diffusive.selectedSaddleProfileAssumptions hS with
    ⟨hr0, hgconv, hGconv, hgnonneg⟩
  rcases GKEK.Internal.Diffusive.selectedSaddleProfileTail4 hS with
    ⟨hGnonneg, hgzero, hGzero, hgbounded⟩
  have hTail8 : Bornology.IsBounded {y | G y < r0} ∧
      Hs = GKEK.ham U z ∧ MonotoneOn modulus (Set.Icc 0 r0) ∧
      (∀ t ∈ Set.Icc 0 r0, 0 ≤ modulus t) := by
    dsimp only [r0, G, modulus]
    delta GKEK.Internal.Diffusive.selectedSaddleProfileRadius
      GKEK.Internal.Diffusive.selectedSaddleTransverseProfile
      GKEK.Internal.Diffusive.selectedSaddleProfileModulus
    with_reducible
      exact (@GKEK.Internal.Diffusive.selectedSaddleProfileTail8
        d hd U γ qa qb z n E P Hs a rs I hS)
  rcases hTail8 with ⟨hGBounded, hHs, hmodmono, hmodnonneg⟩
  have hTail12 : modulus 0 = 0 ∧
      Filter.Tendsto (fun t : ℝ => modulus t / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      (∀ s y, g s < r0 → G y < r0 →
        |GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)| ≤
          modulus (g s) + modulus (G y)) ∧ 0 < rs := by
    dsimp only [r0, g, G, modulus]
    delta GKEK.Internal.Diffusive.selectedSaddleProfileRadius
      GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile
      GKEK.Internal.Diffusive.selectedSaddleTransverseProfile
      GKEK.Internal.Diffusive.selectedSaddleProfileModulus
    with_reducible
      exact (@GKEK.Internal.Diffusive.selectedSaddleProfileTail12
        d hd U γ qa qb z n E P Hs a rs I hS)
  rcases hTail12 with ⟨hmodzero, hmodlimit, happrox, hrs⟩
  have hTail16 : 4 * rs < r0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (4 * rs), modulus t ≤ t / 8) ∧
      I = ({s | g s < 4 * rs}, {y | G y < rs}) ∧
      (let N : Set (GKEK.Phase d) :=
        (fun c => z + P c) '' (WithLp.toLp 2 '' (I.1 ×ˢ I.2))
       let sOf : GKEK.Phase d → ℝ := fun x => inner ℝ n (x - z)
       let Ws : Set (GKEK.Phase d) := {x | GKEK.ham U x < Hs + rs / 8}
       let Ic : Set ℝ := {s | g s < rs / 8}
       let AN : Set (GKEK.Phase d) := {GKEK.Phase.mk qa 0} ∪
         {x ∈ frontier N ∩ Ws | ∀ s ∈ Ic, sOf x ≤ s}
       let BN : Set (GKEK.Phase d) := {GKEK.Phase.mk qb 0} ∪
         {x ∈ frontier N ∩ Ws | ∀ s ∈ Ic, s ≤ sOf x}
       GKEK.Phase.mk qa 0 ∉ closure N ∧ GKEK.Phase.mk qb 0 ∉ closure N ∧
       max (U qa) (U qb) < Hs - rs ∧
       (∃ δ₀ > 0, ∃ sm sp : ℝ, I.1 = Ioo sm sp ∧
         (fun c => z + P c) '' (WithLp.toLp 2 '' ({sm} ×ˢ closure I.2)) ⊆
           connectedComponentIn {x | GKEK.ham U x < Hs - δ₀} (GKEK.Phase.mk qa 0) ∧
         (fun c => z + P c) '' (WithLp.toLp 2 '' ({sp} ×ˢ closure I.2)) ⊆
           connectedComponentIn {x | GKEK.ham U x < Hs - δ₀} (GKEK.Phase.mk qb 0)) ∧
       ∀ x ∈ Ws \ closure N,
         ¬ ((closure (connectedComponentIn (Ws \ closure N) x) ∩ AN).Nonempty ∧
            (closure (connectedComponentIn (Ws \ closure N) x) ∩ BN).Nonempty)) := by
    dsimp only [r0, g, G, modulus]
    delta GKEK.Internal.Diffusive.selectedSaddleProfileRadius
      GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile
      GKEK.Internal.Diffusive.selectedSaddleTransverseProfile
      GKEK.Internal.Diffusive.selectedSaddleProfileModulus
    with_reducible
      exact (@GKEK.Internal.Diffusive.selectedSaddleProfileTail16
        d hd U γ qa qb z n E P Hs a rs I hS)
  rcases hTail16 with ⟨h4rs, hmodbound, hI, hGlobalSource⟩
  have hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource
      hd U γ qa qb z n E P Hs a rs r0 I g G modulus := by
    refine ⟨hS.chart, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨hr0, hgconv, hGconv, hgnonneg⟩
    · exact ⟨hGnonneg, hgzero, hGzero, hgbounded⟩
    · exact ⟨hGBounded, hHs, hmodmono, hmodnonneg⟩
    · exact ⟨hmodzero, hmodlimit, happrox, hrs⟩
    · exact ⟨h4rs, hmodbound, hI, hGlobalSource⟩
  have hTerminalPlacement :
      Disjoint (A ∪ B)
          (closure ((fun c : GKEK.Chart (2 * d - 1) => z + P c) ''
            ((WithLp.toLp 2) '' (I.1 ×ˢ I.2)))) ∧
        ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hs - rs := by
    refine ⟨?_, hPlacement.2⟩
    simpa [hN, GKEK.Internal.Assembly.chartPairSet] using hPlacement.1
  have hGeometryResult := GKEK.Internal.Diffusive.globalGeometry
    hd U γ qa qb z n E P Hs a rs I hU lam lam A B hA hB hTerminalPlacement
    r0 g G modulus hγ hGeometry
  rcases hGeometryResult with ⟨hEventualGeometry, hDistanceLimit, hCutLimit⟩
  rcases GKEK.Internal.Diffusive.selectedSaddleDefectScale_spec hS with
    ⟨hδpositive, hδmono, hδlimit, hδratio, _hDefectIntegral⟩
  rcases hEventualGeometry with ⟨ε₀, hε₀, hsmall⟩
  have hSmallEventual : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), ε < ε₀ := by
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    exact hε.2
  have hGlobalEventual : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      0 < GKEK.Raw.distP U P.symm A B ε ∧
      GKEK.Raw.distP U P.symm A B ε < ⊤ ∧
      0 < GKEK.cutP hd U P A B ε ∧ GKEK.cutP hd U P A B ε < ⊤ ∧
      0 < GKEK.Internal.Diffusive.profileIntegral g I.1 ε ∧
      0 < GKEK.Internal.Diffusive.transverseProfileIntegral G I.2 ε := by
    filter_upwards [hSmallEventual, self_mem_nhdsWithin] with ε hεsmall hεpos
    exact hsmall ε hεpos hεsmall
  have hEventual : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      0 < (GKEK.Raw.distP U P.symm A B ε).toReal ∧
      GKEK.Raw.distP U P.symm A B ε < ⊤ ∧
      0 < (GKEK.cutP hd U P A B ε).toReal ∧ GKEK.cutP hd U P A B ε < ⊤ := by
    filter_upwards [hGlobalEventual] with ε hε
    rcases hε with ⟨hdist, hdistFin, hcut, hcutFin, _hI, _hG⟩
    exact ⟨ENNReal.toReal_pos (ne_of_gt hdist) (ne_top_of_lt hdistFin),
      hdistFin, ENNReal.toReal_pos (ne_of_gt hcut) (ne_top_of_lt hcutFin), hcutFin⟩
  have hDistanceDenominator : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      Real.exp (Hs / ε) * GKEK.Internal.Diffusive.profileIntegral g I.1 ε ≠ 0 := by
    filter_upwards [hGlobalEventual] with ε hε
    rcases hε with ⟨_, _, _, _, hIntegral, _⟩
    exact mul_ne_zero (ne_of_gt (Real.exp_pos _)) hIntegral.ne'
  have hCutDenominator : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      Real.exp (-Hs / ε) *
        GKEK.Internal.Diffusive.transverseProfileIntegral G I.2 ε ≠ 0 := by
    filter_upwards [hGlobalEventual] with ε hε
    rcases hε with ⟨_, _, _, _, _, hIntegral⟩
    exact mul_ne_zero (ne_of_gt (Real.exp_pos _)) hIntegral.ne'
  have hDistanceEquivalent :
      (fun ε : ℝ => (GKEK.Raw.distP U P.symm A B ε).toReal) ~[
        nhdsWithin 0 (Set.Ioi 0)]
        (fun ε => Real.exp (Hs / ε) *
          GKEK.Internal.Diffusive.profileIntegral g I.1 ε) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one hDistanceDenominator]
    exact hDistanceLimit
  have hCutEquivalent :
      (fun ε : ℝ => (GKEK.cutP hd U P A B ε).toReal) ~[
        nhdsWithin 0 (Set.Ioi 0)]
        (fun ε => Real.exp (-Hs / ε) *
          GKEK.Internal.Diffusive.transverseProfileIntegral G I.2 ε) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one hCutDenominator]
    exact hCutLimit
  refine ⟨hr0, hgconv, hGconv, hgnonneg, hGnonneg, hgzero, hGzero, hgbounded,
    hGBounded, hHs, hmodmono, hmodnonneg, hmodzero, hmodlimit, happrox, hrs, h4rs,
    hI, hδpositive, hδmono, hδlimit, hδratio, hEventual, hDistanceEquivalent,
    hCutEquivalent⟩

end GKEK.Internal.Assembly

end
