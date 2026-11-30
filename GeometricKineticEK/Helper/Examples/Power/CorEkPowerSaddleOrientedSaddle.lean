/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.EncOrientationTransport
public import GeometricKineticEK.Helper.Examples.Power.CorEkPowerSaddleDefect
public import GeometricKineticEK.Helper.Examples.Quadratic.EncDiffusiveSaddleAssembly
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.DiffPlacement

/-! # Oriented power-saddle assembly -/

@[expose] public section

namespace GKEK.Internal.Examples.Power

open Filter MeasureTheory Set Topology
open GKEK.Internal.Assembly

-- The source-locked contract is unusually broad; keep its expanded type legible below.
set_option linter.style.longLine false

/-- The oriented saddle step in the proof of Corollary (cor:ek-power-saddle): assemble the canonical
power profiles, defect, and supplied global clause into the saddle package, then orient it while
preserving the physical bridge and capacity data. -/
theorem powerOrientedSaddle
  {d : ℕ}
  (hd0 : 0 < d)
  (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
  (U : GKEK.Pos d → ℝ)
  (γ Λ m Hs : ℝ)
  (hγ : 0 < γ)
  (hΛ : 0 < Λ)
  (hm : 2 < m)
  (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1))
  (Uperp : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
  (hUconv : ConvexOn ℝ Set.univ Uperp)
  (hUnonneg : ∀ y, 0 ≤ Uperp y)
  (hUzero : Uperp 0 = 0)
  (hUbounded : ∃ ρ > 0, Bornology.IsBounded {y | Uperp y < ρ})
  (O : Set (GKEK.Pos d))
  (hO : IsOpen O)
  (hcenter : Ψ.symm 0 ∈ O)
  (hloc : EqOn U (fun q => Hs - Λ * |(WithLp.ofLp (Ψ q)).1| ^ m + Uperp (WithLp.ofLp (Ψ q)).2)
    O)
  (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
  (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
  (hchart : GKEK.DiffChart γ (GKEK.psNormal γ (GKEK.psDir Ψ)) E P (γ / (1 + γ ^ 2)))
  :
  ( let z : GKEK.Phase d := GKEK.Phase.mk (Ψ.symm 0) 0;
    let n : GKEK.Phase d := GKEK.psNormal γ (GKEK.psDir Ψ); let a : ℝ := γ / (1 + γ ^ 2);
    let g := (GKEK.psProfiles γ Λ m Ψ Uperp E).1;
    let G := (GKEK.psProfiles γ Λ m Ψ Uperp E).2; ∀ r₀ > 0, (∀ s y, g s < r₀ → G y < r₀ → (z
    + P (WithLp.toLp 2 (s, y))).q ∈ O) → ∃ rs₀ > 0, ∃ C : ℝ, 4 * rs₀ < r₀ ∧ 0 ≤ C ∧ (∀ rs ∈
    Set.Ioc 0 rs₀, GKEK.DiffProfiles U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) r₀ g G
    (fun u => C * u ^ (3 / 2 - 1 / m)) ∧ ∀ σ, m / (2 * m - 2) < σ → σ < 1 → GKEK.DiffDefect U
    z P Hs ({s | g s < 4 * rs}, {y | G y < rs}) g G (fun ε => ε ^ σ)) ∧ ∀ rs ∈ Set.Ioc 0 rs₀, ∀
    qa qb : GKEK.Pos d, (hStanding : GKEK.Standing U qa qb) → GKEK.DiffGlobal U qa qb z n P
    Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) g → ∀ lam, (hlevel : GKEK.IsLevel U qa qb lam) →
    ∀ A B : Set (GKEK.Phase d), (hA : GKEK.IsTerminal U lam qa A) → (hB : GKEK.IsTerminal U lam
    qb B) → (hAplace : GKEK.DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) A)
    → (hBplace : GKEK.DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) B) → ∃
    hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs ({s | g s < 4 * rs}, {y | G y < rs}),
    ∃ hplace :
    (let N := (fun c => z + P c) '' chartPairSet ({s | g s < 4 * rs} ×ˢ {y | G y < rs});
    Disjoint (A ∪ B) (closure N) ∧ ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hs - rs),
    let N := (fun c => z + P c) '' chartPairSet ({s | g s < 4 * rs} ×ˢ {y | G y < rs});
    let rsel : ℝ := GKEK.Internal.Diffusive.selectedSaddleProfileRadius hS; ∃ F : EuclideanSpace
    ℝ (Fin (2 * d - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * d - 1)), ∃ E' : EuclideanSpace ℝ (Fin
    (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d, ∃ P' : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d, ∃ I' :
    Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))), ∃ g' : ℝ → ℝ, ∃ G' : EuclideanSpace ℝ (Fin
    (2 * d - 1)) → ℝ, ∃ R' : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ, ∃ modulus' δ' : ℝ → ℝ,
    (∀ y, E' y = E (F y)) ∧ (∀ s y, P' (WithLp.toLp 2 (s, y)) = P (WithLp.toLp 2 (s, F y))) ∧ I'
    = ({s | g s < 4 * rs}, F.symm '' {y | G y < rs}) ∧
    (GKEK.Internal.Assembly.ekFrameDeterminant hd0 n E = 1 ∨
    GKEK.Internal.Assembly.ekFrameDeterminant hd0 n E = -1) ∧
    GKEK.Internal.Assembly.ekChartDeterminant hd0 P = GKEK.Internal.Assembly.ekFrameDeterminant
    hd0 n E ∧ ((∀ y, F y = y) ∨ ∀ y, F y = y - ((2 : ℝ) * inner ℝ y (EuclideanSpace.single (⟨0,
    by omega⟩ : Fin (2 * d - 1)) (1 : ℝ))) • EuclideanSpace.single (⟨0, by omega⟩ : Fin (2 * d -
    1)) (1 : ℝ)) ∧ GKEK.Internal.Assembly.ekFrameDeterminant hd0 n E' = 1 ∧
    GKEK.Internal.Assembly.ekChartDeterminant hd0 P' = 1 ∧ 0 < γ * ‖n.p‖ ^ 2 ∧ g' =
    GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hS ∧ (∀ y, G' y =
    GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS (F y)) ∧ (∀ s y, R' s y =
    GKEK.Internal.Diffusive.selectedSaddleRemainder hS s (F y)) ∧ modulus' =
    GKEK.Internal.Diffusive.selectedSaddleProfileModulus hS ∧ δ' =
    GKEK.Internal.Diffusive.selectedSaddleDefectScale hS ∧
    GKEK.Internal.Diffusive.DiffusiveProfileSource hd U γ qa qb z n E' P' Hs a rs rsel I' g' G'
    modulus' ∧ GKEK.Internal.Diffusive.DiffusiveGeometrySource hd U γ qa qb z n E' P' Hs a rs
    rsel I' g' G' modulus' ∧ (∀ s y, R' s y = GKEK.ham U (z + P' (WithLp.toLp 2 (s, y))) - (Hs -
    g' s + G' y)) ∧ GKEK.Internal.Diffusive.saddleDefectSpec (U := U) (z := z) (P := P') (Hs :=
    Hs) (I := I') δ' g' G' ∧ (fun c => z + P' c) '' chartPairSet (I'.1 ×ˢ I'.2) = N ∧ (∀ s : ℝ,
    (fun c => z + P' c) '' chartPairSet ({s} ×ˢ closure I'.2) = (fun c => z + P c) ''
    chartPairSet ({s} ×ˢ closure {y | G y < rs})) ∧ (∀ xa xb : GKEK.Phase d, ∀ φ₀ : ℝ → ℝ,
    GKEK.Internal.Assembly.ekSideSets U z n xa xb Hs rs N φ₀ = GKEK.Internal.Assembly.ekSideSets
    U z n xa xb Hs rs ((fun c => z + P' c) '' chartPairSet (I'.1 ×ˢ I'.2)) φ₀) ∧ Disjoint (A ∪
    B) (closure ((fun c => z + P' c) '' chartPairSet (I'.1 ×ˢ I'.2))) ∧ (∀ x ∈ A ∪ B, GKEK.ham U
    x ≤ Hs - rs) ∧ GKEK.IsTerminal U lam qa A ∧ GKEK.IsTerminal U lam qb B ∧ (∀ x y : GKEK.Phase
    d, GKEK.Internal.Assembly.ekChartMetric P' x y = GKEK.Internal.Assembly.ekChartMetric P x y)
    ∧ ∀ ε > 0, GKEK.Raw.distP U P'.symm A B ε = GKEK.Raw.distP U P.symm A B ε ∧ GKEK.cutP hd U
    P' A B ε = GKEK.cutP hd U P A B ε ∧ GKEK.capDiff hd U P' Hs a A B ε = GKEK.capDiff hd U P Hs
    a A B ε ∧ (∀ ε > 0, GKEK.Internal.Diffusive.transverseProfileIntegral G' I'.2 ε =
    GKEK.Internal.Diffusive.transverseProfileIntegral
    (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS) {y | G y < rs} ε) ∧ ∀ᶠ ε in
    nhdsWithin 0 (Ioi 0), 0 < ε ∧ 2 * δ' ε < rsel ∧ Integrable (fun c : ℝ × EuclideanSpace ℝ
    (Fin (2 * d - 1)) => Real.exp (-(G' c.2 + R' c.1 c.2) / ε) * |deriv (fun s => R' s c.2)
    c.1|) (volume.restrict ({s | g' s < 2 * δ' ε} ×ˢ I'.2)) ∧ Integrable (fun c : ℝ ×
    EuclideanSpace ℝ (Fin (2 * d - 1)) => Real.exp
    (-(GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS c.2 +
    GKEK.Internal.Diffusive.selectedSaddleRemainder hS c.1 c.2) / ε) * |deriv (fun s =>
    GKEK.Internal.Diffusive.selectedSaddleRemainder hS s c.2) c.1|) (volume.restrict ({s |
    GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hS s < 2 * δ' ε} ×ˢ {y | G y <
    rs})) ∧ (∫ c in ({s | g' s < 2 * δ' ε} ×ˢ I'.2), Real.exp (-(G' c.2 + R' c.1 c.2) / ε) *
    |deriv (fun s => R' s c.2) c.1| ∂volume) = ∫ c in ({s |
    GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hS s < 2 * δ' ε} ×ˢ {y | G y <
    rs}), Real.exp (-(GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS c.2 +
    GKEK.Internal.Diffusive.selectedSaddleRemainder hS c.1 c.2) / ε) * |deriv (fun s =>
    GKEK.Internal.Diffusive.selectedSaddleRemainder hS s c.2) c.1| ∂volume) := by
  dsimp only
  let z : GKEK.Phase d := GKEK.Phase.mk (Ψ.symm 0) 0
  let n : GKEK.Phase d := GKEK.psNormal γ (GKEK.psDir Ψ)
  let a : ℝ := γ / (1 + γ ^ 2)
  let g : ℝ → ℝ := (GKEK.psProfiles γ Λ m Ψ Uperp E).1
  let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
    (GKEK.psProfiles γ Λ m Ψ Uperp E).2
  intro r₀ hr₀ hprojection
  obtain ⟨rprof, hrprof, C, h4prof, hC, hprofiles⟩ :=
    powerProfilesOnR0 hd0 U γ Λ m Hs hγ hΛ hm Ψ Uperp hUconv hUnonneg hUzero
      hUbounded O hO hcenter hloc E P hchart r₀ hr₀ hprojection
  obtain ⟨rdef, hrdef, h4def, hdefect⟩ :=
    powerDefect hd0 U γ Λ m Hs hγ hΛ hm Ψ Uperp hUconv hUnonneg hUzero
      hUbounded O hO hcenter hloc E P hchart r₀ hr₀ hprojection
  let rs₀ : ℝ := min rprof rdef
  have hrs₀ : 0 < rs₀ := lt_min hrprof hrdef
  have h4rs₀ : 4 * rs₀ < r₀ := by
    apply lt_of_le_of_lt _ h4prof
    dsimp [rs₀]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  refine ⟨rs₀, hrs₀, C, h4rs₀, hC, ?_⟩
  constructor
  · intro rs hrs
    have hrsprof : rs ∈ Ioc 0 rprof :=
      ⟨hrs.1, le_trans hrs.2 (min_le_left rprof rdef)⟩
    have hrsdef : rs ∈ Ioc 0 rdef :=
      ⟨hrs.1, le_trans hrs.2 (min_le_right rprof rdef)⟩
    exact ⟨hprofiles rs hrsprof, fun σ hσlower hσupper =>
      hdefect rs hrsdef σ hσlower hσupper⟩
  · intro rs hrs qa qb hStanding hglobal lam hlevel A B hA hB hAplace hBplace
    have hrsprof : rs ∈ Ioc 0 rprof :=
      ⟨hrs.1, le_trans hrs.2 (min_le_left rprof rdef)⟩
    have hrsdef : rs ∈ Ioc 0 rdef :=
      ⟨hrs.1, le_trans hrs.2 (min_le_right rprof rdef)⟩
    let I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))) :=
      ({s | g s < 4 * rs}, {y | G y < rs})
    have hprof : GKEK.DiffProfiles U z P Hs rs I r₀ g G
        (fun u => C * u ^ (3 / 2 - 1 / m)) := by
      exact hprofiles rs hrsprof
    have hden : 0 < 2 * m - 2 := by linarith
    have hfrac : m / (2 * m - 2) < 1 :=
      (div_lt_one hden).2 (by linarith)
    let σ : ℝ := (m / (2 * m - 2) + 1) / 2
    have hσlower : m / (2 * m - 2) < σ := by
      dsimp [σ]
      linarith
    have hσupper : σ < 1 := by
      dsimp [σ]
      linarith
    have hdef : GKEK.DiffDefect U z P Hs I g G (fun ε => ε ^ σ) :=
      hdefect rs hrsdef σ hσlower hσupper
    have hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I := by
      apply (GKEK.Internal.Examples.Quadratic.encDiffusiveSaddleAssembly
        hd U γ qa qb z n E P Hs a rs I).2
      exact ⟨hchart, ⟨r₀, g, G, (fun u => C * u ^ (3 / 2 - 1 / m)),
        hprof, hglobal, ⟨(fun ε => ε ^ σ), hdef⟩⟩⟩
    have hplace :
        (let N := (fun c => z + P c) ''
          GKEK.Internal.Assembly.chartPairSet ({s | g s < 4 * rs} ×ˢ {y | G y < rs});
          Disjoint (A ∪ B) (closure N) ∧
          ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hs - rs) := by
      dsimp only
      constructor
      · apply Set.disjoint_left.mpr
        intro x hx hnot
        rcases hx with hx | hx
        · exact (Set.disjoint_left.mp hAplace.1) hx hnot
        · exact (Set.disjoint_left.mp hBplace.1) hx hnot
      · intro x hx
        rcases hx with hx | hx
        · exact hAplace.2 x hx
        · exact hBplace.2 x hx
    refine ⟨hS, hplace, ?_⟩
    exact GKEK.Internal.Assembly.orientationTransport
      hd0 hd U qa qb γ hγ lam hlevel A B hA hB z n E P Hs a rs I
      hStanding.lip hS hplace

end GKEK.Internal.Examples.Power

end
