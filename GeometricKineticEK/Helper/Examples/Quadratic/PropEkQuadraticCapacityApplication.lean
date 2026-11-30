/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.EqEkCapacityProfile
public import GeometricKineticEK.Helper.Examples.Quadratic.EncDiffusiveProfileIndependence
public import GeometricKineticEK.Helper.Examples.Quadratic.EncDiffusiveSaddleAssembly
public import GeometricKineticEK.Helper.Examples.Quadratic.PropEkQuadraticDefect
public import GeometricKineticEK.Helper.Examples.Quadratic.PropEkQuadraticProfiles
public import GeometricKineticEK.Frozen.Defs.DiffPlacement

/-! # Quadratic saddle capacity application -/

@[expose] public section

open Asymptotics Filter MeasureTheory Topology Set
open scoped Asymptotics ENNReal

namespace GKEK.Internal.Examples.Quadratic

private theorem capacityApplication_toRealRatio {l : Filter ℝ}
    (m c : ℝ → ℝ≥0∞)
    (h : Tendsto (fun ε => m ε / c ε) l (𝓝 (1 : ℝ≥0∞))) :
    Tendsto (fun ε => (m ε).toReal / (c ε).toReal) l (𝓝 (1 : ℝ)) := by
  have h' := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
  simpa only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_one] using h'

private theorem capacityApplication_positiveOfEquivalent {l : Filter ℝ}
    {f g : ℝ → ℝ} (hf : ∀ᶠ ε in l, 0 < f ε) (hfg : f ~[l] g) :
    ∀ᶠ ε in l, 0 < g ε := by
  obtain ⟨φ, hφ, hEq⟩ := hfg.exists_eq_mul
  have hφpos : ∀ᶠ ε in l, 0 < φ ε :=
    hφ.eventually (isOpen_Ioi.mem_nhds one_pos)
  filter_upwards [hf, hφpos, hEq] with ε hfε hφε hEqε
  by_contra hg
  have hg' : g ε ≤ 0 := le_of_not_gt hg
  have hprod := mul_nonpos_of_nonneg_of_nonpos hφε.le hg'
  change f ε = φ ε * g ε at hEqε
  rw [← hEqε] at hprod
  exact (not_le_of_gt hfε) hprod

private theorem capacityApplication_selectedRadius_eq {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    GKEK.Internal.Diffusive.selectedSaddleProfileRadius hS =
      Classical.choose hS.profiles := by
  delta GKEK.Internal.Diffusive.selectedSaddleProfileRadius
  rfl

private theorem capacityApplication_selectedLongitudinal_eq {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hS =
      Classical.choose (Classical.choose_spec hS.profiles) := by
  delta GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile
  rfl

private theorem capacityApplication_selectedTransverse_eq {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS =
      Classical.choose (Classical.choose_spec (Classical.choose_spec hS.profiles)) := by
  delta GKEK.Internal.Diffusive.selectedSaddleTransverseProfile
  rfl

private theorem capacityApplication_selectedModulus_eq {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    GKEK.Internal.Diffusive.selectedSaddleProfileModulus hS =
      Classical.choose
        (Classical.choose_spec
          (Classical.choose_spec (Classical.choose_spec hS.profiles))) := by
  delta GKEK.Internal.Diffusive.selectedSaddleProfileModulus
  rfl

set_option maxHeartbeats 400000 in
-- The inherited frozen profile predicate has a large nested `Classical.choose` spine. The
-- default budget is exceeded while exposing its selected tail in `selectedSaddleProfileTail12`.
/-- The capacity application step in the proof of Proposition (prop:ek-quadratic), manuscript
proposition 2702--2706: the fixed quadratic profile data give the source-mass and frozen-capacity
equivalents. -/
theorem propEkQuadraticCapacityApplication {d : ℕ} (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d
        - 1) + 1) (U : GKEK.Pos d → ℝ) (qa qb qs : GKEK.Pos d) (hStanding : GKEK.Standing U qa qb)
        (γ : ℝ) (hγ : 0 < γ) (lam1 : ℝ) (e : GKEK.Pos d) (Astar : Matrix (Fin d) (Fin d) ℝ)
        (_hAstar : GKEK.MorseIndexOne Astar lam1 e) (Hs : ℝ) (_hExp : GKEK.QuadSaddleExpansion
        U qs Hs Astar) (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d) (P :
        GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (hChart : GKEK.DiffChart γ (GKEK.qsNormal
        γ lam1 e) E P (GKEK.qsDiff γ lam1)) (r₀ C rs₀ : ℝ) (_hr₀ : 0 < r₀) (_hC : 0 ≤ C) (_hrs₀ :
        0 < rs₀) (_h4rs₀ : 4 * rs₀ < r₀) (hProfiles : ∀ rs ∈ Ioc 0 rs₀, GKEK.DiffProfiles U
        (GKEK.Phase.mk qs 0) P Hs rs ({s | GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s
        ^ 2 < 4 * rs}, {y | (1 / 2) * GKEK.hamHessForm Astar (E y) < rs}) r₀ (fun s =>
        GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2) (fun y => (1 / 2) *
        GKEK.hamHessForm Astar (E y)) (fun t => C * t ^ (3 / 2 : ℝ))) (rsDef : ℝ) (_hrsDef : 0 <
        rsDef) (hDefect : ∀ rs ∈ Ioc 0 rsDef, GKEK.DiffDefect U (GKEK.Phase.mk qs 0) P Hs ({s |
        GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2 < 4 * rs}, {y | (1 / 2) *
        GKEK.hamHessForm Astar (E y) < rs}) (fun s => GKEK.qsRate γ lam1 / (2 *
        GKEK.qsDiff γ lam1) * s ^ 2) (fun y => (1 / 2) * GKEK.hamHessForm Astar (E y)) (fun
        ε => ε ^ (3 / 4 : ℝ))) (rs : ℝ) (hrs : rs ∈ Ioc 0 rs₀ ∩ Ioc 0 rsDef) (hGlobal :
        GKEK.DiffGlobal U qa qb (GKEK.Phase.mk qs 0) (GKEK.qsNormal γ lam1 e) P Hs rs ({s |
        GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2 < 4 * rs}, {y | (1 / 2) *
        GKEK.hamHessForm Astar (E y) < rs}) (fun s => GKEK.qsRate γ lam1 / (2 *
        GKEK.qsDiff γ lam1) * s ^ 2)) (lam : ℝ) (hLevel : GKEK.IsLevel U qa qb lam) (A B : Set
        (GKEK.Phase d)) (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
        (hAplace : GKEK.DiffPlacement U (GKEK.Phase.mk qs 0) P Hs rs ({s | GKEK.qsRate γ
        lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2 < 4 * rs}, {y | (1 / 2) * GKEK.hamHessForm
        Astar (E y) < rs}) A) (hBplace : GKEK.DiffPlacement U (GKEK.Phase.mk qs 0) P Hs rs ({s
        | GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2 < 4 * rs}, {y | (1 / 2) *
        GKEK.hamHessForm Astar (E y) < rs}) B) : let _z : GKEK.Phase d := GKEK.Phase.mk qs 0;
    let _n : GKEK.Phase d := GKEK.qsNormal γ lam1 e;
    let a : ℝ := GKEK.qsDiff γ lam1;
    let g : ℝ → ℝ := fun s => GKEK.qsRate γ lam1 / (2 * a) * s ^ 2;
    let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun y => (1 / 2) * GKEK.hamHessForm Astar
        (E y);
    let I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))) := ({s | g s < 4 * rs}, {y | G y <
        rs});
    let M : ℝ → ℝ := fun ε => GKEK.Internal.Diffusive.modelCapacity ε a Hs
        (GKEK.Internal.Diffusive.transverseProfileIntegral G I.2 ε)
        (GKEK.Internal.Diffusive.profileIntegral g I.1 ε);
    ∃ ηA ηB : ℝ → Measure (GKEK.Phase d), (∀ ε, 0 < ε →
        GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
        (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) (ηA ε) (ηB ε)) ∧ (∀ᶠ ε in 𝓝[>] (0
        : ℝ), 0 < GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) ∧
        GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) < ⊤ ∧ 0 < ENNReal.ofReal (M ε) ∧ 0 <
        GKEK.capDiff hd U P Hs a A B ε ∧ GKEK.capDiff hd U P Hs a A B ε < ⊤) ∧ (fun ε =>
        (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal) ~[𝓝[>] (0 : ℝ)] M ∧ (fun ε =>
        (GKEK.capDiff hd U P Hs a A B ε).toReal) ~[𝓝[>] (0 : ℝ)] M := by
  classical
  let z : GKEK.Phase d := GKEK.Phase.mk qs 0
  let n : GKEK.Phase d := GKEK.qsNormal γ lam1 e
  let a : ℝ := GKEK.qsDiff γ lam1
  let g : ℝ → ℝ := fun s =>
    GKEK.qsRate γ lam1 / (2 * a) * s ^ 2
  let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun y =>
    (1 / 2) * GKEK.hamHessForm Astar (E y)
  let I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))) :=
    ({s | g s < 4 * rs}, {y | G y < rs})
  let ω : ℝ → ℝ := fun t => C * t ^ (3 / 2 : ℝ)
  let δ : ℝ → ℝ := fun ε => ε ^ (3 / 4 : ℝ)
  let M : ℝ → ℝ := fun ε =>
    GKEK.Internal.Diffusive.modelCapacity ε a Hs
      (GKEK.Internal.Diffusive.transverseProfileIntegral G I.2 ε)
      (GKEK.Internal.Diffusive.profileIntegral g I.1 ε)
  have hProf : GKEK.DiffProfiles U z P Hs rs I r₀ g G ω := by
    simpa only [z, a, g, G, I, ω] using hProfiles rs hrs.1
  have hDef : GKEK.DiffDefect U z P Hs I g G δ := by
    simpa only [z, a, g, G, I, δ] using hDefect rs hrs.2
  have hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I := by
    apply (GKEK.Internal.Examples.Quadratic.encDiffusiveSaddleAssembly
      hd U γ qa qb z n E P Hs a rs I).2
    exact ⟨hChart, ⟨r₀, g, G, ω, ⟨hProf, hGlobal, ⟨δ, hDef⟩⟩⟩⟩
  let N : Set (GKEK.Phase d) :=
    (fun c => z + P c) '' GKEK.Internal.Assembly.chartPairSet (I.1 ×ˢ I.2)
  have hAplacement : Disjoint A (closure N) ∧
      ∀ x ∈ A, GKEK.ham U x ≤ Hs - rs := by
    simpa only [GKEK.DiffPlacement, GKEK.bridge,
      GKEK.Internal.Assembly.chartPairSet, N] using hAplace
  have hBplacement : Disjoint B (closure N) ∧
      ∀ x ∈ B, GKEK.ham U x ≤ Hs - rs := by
    simpa only [GKEK.DiffPlacement, GKEK.bridge,
      GKEK.Internal.Assembly.chartPairSet, N] using hBplace
  have hPlacement : Disjoint (A ∪ B) (closure N) ∧
      ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hs - rs := by
    constructor
    · apply Set.disjoint_left.mpr
      intro x hx hxN
      rcases hx with hxA | hxB
      · exact (Set.disjoint_left.mp hAplacement.1) hxA hxN
      · exact (Set.disjoint_left.mp hBplacement.1) hxB hxN
    · intro x hx
      rcases hx with hxA | hxB
      · exact hAplacement.2 x hxA
      · exact hBplacement.2 x hxB
  obtain ⟨ηA, ηB, hPayload⟩ :=
    GKEK.Internal.Assembly.ekCapacityProfileFromSaddle hd U qa qb hStanding γ hγ lam
      hLevel A B hA hB z n E P Hs a rs I hS N rfl hPlacement
  rcases hPayload with ⟨_, _, _, _, _, _, _, _, _, hPayload⟩
  rcases hPayload with ⟨_, _, _, _, _, _, _, _, _, hPayload⟩
  rcases hPayload with ⟨hSource, hGuard, hMassRatio, _hMassCapRatio, hModelCapRatio⟩
  let rSelected := GKEK.Internal.Diffusive.selectedSaddleProfileRadius hS
  let gSelected := GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hS
  let GSelected := GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS
  let ωSelected := GKEK.Internal.Diffusive.selectedSaddleProfileModulus hS
  rcases GKEK.Internal.Diffusive.selectedSaddleProfileAssumptions hS with
    ⟨hrSelected, hgSelectedConv, hGSelectedConv, hgSelectedNonneg⟩
  rcases GKEK.Internal.Diffusive.selectedSaddleProfileTail4 hS with
    ⟨hGSelectedNonneg, hgSelectedZero, hGSelectedZero, hgSelectedBounded⟩
  have hTail8 : Bornology.IsBounded {y | GSelected y < rSelected} ∧
      Hs = GKEK.ham U z ∧ MonotoneOn ωSelected (Icc 0 rSelected) ∧
      (∀ t ∈ Icc 0 rSelected, 0 ≤ ωSelected t) := by
    dsimp only [rSelected, GSelected, ωSelected]
    delta GKEK.Internal.Diffusive.selectedSaddleProfileRadius
      GKEK.Internal.Diffusive.selectedSaddleTransverseProfile
      GKEK.Internal.Diffusive.selectedSaddleProfileModulus
    with_reducible
      exact GKEK.Internal.Diffusive.selectedSaddleProfileTail8 hS
  rcases hTail8 with
    ⟨hGSelectedBounded, hHsSelected, hωSelectedMono, hωSelectedNonneg⟩
  have hTail12 : ωSelected 0 = 0 ∧
      Tendsto (fun t => ωSelected t / t) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      (∀ s y, gSelected s < rSelected → GSelected y < rSelected →
        |GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) -
          (Hs - gSelected s + GSelected y)| ≤
            ωSelected (gSelected s) + ωSelected (GSelected y)) ∧ 0 < rs := by
    dsimp only [rSelected, gSelected, GSelected, ωSelected]
    delta GKEK.Internal.Diffusive.selectedSaddleProfileRadius
      GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile
      GKEK.Internal.Diffusive.selectedSaddleTransverseProfile
      GKEK.Internal.Diffusive.selectedSaddleProfileModulus
    with_reducible
      exact GKEK.Internal.Diffusive.selectedSaddleProfileTail12 hS
  rcases hTail12 with
    ⟨hωSelectedZero, hωSelectedLimit, hSelectedApprox, hrsSelected⟩
  have hTail16 := GKEK.Internal.Diffusive.selectedSaddleProfileTail16 hS
  rcases hTail16 with ⟨h4rsRaw, hωSelectedSmallRaw, _, _⟩
  rw [← capacityApplication_selectedRadius_eq hS] at h4rsRaw
  rw [← capacityApplication_selectedModulus_eq hS] at hωSelectedSmallRaw
  have h4rsSelected : 4 * rs < rSelected := h4rsRaw
  have hωSelectedSmall : ∀ t ∈ Icc 0 (4 * rs), ωSelected t ≤ t / 8 :=
    hωSelectedSmallRaw
  have hISelected : I = ({s | gSelected s < 4 * rs}, {y | GSelected y < rs}) := by
    dsimp only [I, gSelected, GSelected]
    delta GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile
      GKEK.Internal.Diffusive.selectedSaddleTransverseProfile
    with_reducible
      exact (GKEK.Internal.Diffusive.selectedSaddleProfileTail16 hS).2.2.1
  have hSelectedProfiles :
      GKEK.DiffProfiles U z P Hs rs I rSelected gSelected GSelected ωSelected := by
    change 0 < rSelected ∧ ConvexOn ℝ univ gSelected ∧ ConvexOn ℝ univ GSelected ∧
      (∀ s, 0 ≤ gSelected s) ∧ (∀ y, 0 ≤ GSelected y) ∧
      gSelected 0 = 0 ∧ GSelected 0 = 0 ∧
      Bornology.IsBounded {s | gSelected s < rSelected} ∧
      Bornology.IsBounded {y | GSelected y < rSelected} ∧ Hs = GKEK.ham U z ∧
      MonotoneOn ωSelected (Icc 0 rSelected) ∧
      (∀ t ∈ Icc 0 rSelected, 0 ≤ ωSelected t) ∧ ωSelected 0 = 0 ∧
      Tendsto (fun t => ωSelected t / t) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      (∀ s y, gSelected s < rSelected → GSelected y < rSelected →
        |GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) -
          (Hs - gSelected s + GSelected y)| ≤
            ωSelected (gSelected s) + ωSelected (GSelected y)) ∧
      0 < rs ∧ 4 * rs < rSelected ∧
      (∀ t ∈ Icc 0 (4 * rs), ωSelected t ≤ t / 8) ∧
      I = ({s | gSelected s < 4 * rs}, {y | GSelected y < rs})
    exact ⟨hrSelected, hgSelectedConv, hGSelectedConv, hgSelectedNonneg,
      hGSelectedNonneg, hgSelectedZero, hGSelectedZero, hgSelectedBounded,
      hGSelectedBounded, hHsSelected, hωSelectedMono, hωSelectedNonneg,
      hωSelectedZero, hωSelectedLimit, hSelectedApprox, hrsSelected,
      h4rsSelected, hωSelectedSmall, hISelected⟩
  have hProfileIndependence :=
    GKEK.Internal.Examples.Quadratic.encDiffusiveProfileIndependence U z P Hs a rs I
      rSelected r₀ gSelected g GSelected G ωSelected ω hSelectedProfiles hProf
  let K : ℝ → ℝ := fun ε =>
    GKEK.Internal.Diffusive.modelCapacity ε a Hs
      (GKEK.Internal.Diffusive.transverseProfileIntegral GSelected I.2 ε)
      (GKEK.Internal.Diffusive.profileIntegral gSelected I.1 ε)
  have hKModel : K ~[𝓝[>] (0 : ℝ)] M := by
    simpa only [K, M, GKEK.Internal.Diffusive.modelCapacity,
      GKEK.Internal.Diffusive.transverseProfileIntegral,
      GKEK.Internal.Diffusive.profileIntegral] using
      hProfileIndependence.2.2
  have hKpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < K ε := by
    filter_upwards [hGuard] with ε hε
    have h := (ENNReal.ofReal_pos).mp hε.2.2.1
    simpa only [K, GKEK.Internal.Diffusive.modelCapacity] using h
  have hMpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < M ε :=
    capacityApplication_positiveOfEquivalent hKpos hKModel
  have hSourceOverK' := capacityApplication_toRealRatio
    (fun ε => GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε))
    (fun ε => ENNReal.ofReal (K ε)) hMassRatio
  have hSourceOverK : Tendsto
      (fun ε => (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal / K ε)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    refine hSourceOverK'.congr' ?_
    filter_upwards [hKpos] with ε hK
    rw [ENNReal.toReal_ofReal hK.le]
  have hSourceK :
      (fun ε => (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal) ~[
        𝓝[>] (0 : ℝ)] K :=
    Asymptotics.isEquivalent_of_tendsto_one hSourceOverK
  have hKOverCap' := capacityApplication_toRealRatio
    (fun ε => ENNReal.ofReal (K ε))
    (fun ε => GKEK.capDiff hd U P Hs a A B ε) hModelCapRatio
  have hCapPos : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < (GKEK.capDiff hd U P Hs a A B ε).toReal := by
    filter_upwards [hGuard] with ε hε
    exact ENNReal.toReal_pos hε.2.2.2.1.ne' hε.2.2.2.2.ne
  have hKOverCap : Tendsto
      (fun ε => K ε / (GKEK.capDiff hd U P Hs a A B ε).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    refine hKOverCap'.congr' ?_
    filter_upwards [hKpos] with ε hK
    rw [ENNReal.toReal_ofReal hK.le]
  have hCapOverK : Tendsto
      (fun ε => (GKEK.capDiff hd U P Hs a A B ε).toReal / K ε)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hInv : Tendsto (fun ε => (K ε /
        (GKEK.capDiff hd U P Hs a A B ε).toReal)⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have h := hKOverCap.inv₀ one_ne_zero
      simpa only [inv_one] using h
    refine hInv.congr' ?_
    filter_upwards [hKpos, hCapPos] with ε hK hCap
    field_simp
  have hCapK :
      (fun ε => (GKEK.capDiff hd U P Hs a A B ε).toReal) ~[𝓝[>] (0 : ℝ)] K :=
    Asymptotics.isEquivalent_of_tendsto_one hCapOverK
  refine ⟨ηA, ηB, hSource, ?_, hSourceK.trans hKModel, hCapK.trans hKModel⟩
  filter_upwards [hGuard, hMpos] with ε hε hM
  exact ⟨hε.1, hε.2.1, ENNReal.ofReal_pos.mpr hM,
    hε.2.2.2.1, hε.2.2.2.2⟩

end GKEK.Internal.Examples.Quadratic

end
