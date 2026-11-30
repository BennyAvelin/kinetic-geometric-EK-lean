/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.EncTerminalDisjointness
public import GeometricKineticEK.Helper.Diffusive.ThmEkGeometricCapacity
public import GeometricKineticEK.Helper.Examples.Power.CorEkPowerSaddleDefect
public import GeometricKineticEK.Helper.Examples.Power.CorEkPowerSaddleOrientedSaddle
public import GeometricKineticEK.Helper.Examples.Quadratic.EncDiffusiveProfileIndependence

/-! # Capacity asymptotics for the flat power saddle -/

@[expose] public section

namespace GKEK.Internal.Examples.Power

open Filter MeasureTheory Set Topology Asymptotics
open GKEK.Internal.Assembly

private theorem capacityProfileSelectedRadiusBridge {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    GKEK.Internal.Diffusive.selectedSaddleProfileRadius hS = Classical.choose hS.profiles := by
  delta GKEK.Internal.Diffusive.selectedSaddleProfileRadius
  dsimp only

private theorem capacityProfileSelectedLongitudinalBridge {d : ℕ}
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
  dsimp only

private theorem capacityProfileSelectedTransverseBridge {d : ℕ}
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
  dsimp only

private theorem capacityProfileSelectedModulusBridge {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    GKEK.Internal.Diffusive.selectedSaddleProfileModulus hS =
      Classical.choose (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec hS.profiles))) := by
  delta GKEK.Internal.Diffusive.selectedSaddleProfileModulus
  dsimp only

/-- The capacity profile step in the proof of Corollary (cor:ek-power-saddle): the canonical power
profiles satisfy the local profile and defect conditions on one bridge range, and the capacity has
the profile quotient asymptotic on every admissible placed bridge. -/
theorem powerCapacityProfile {d : ℕ}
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
    (hloc : EqOn U
      (fun q => Hs - Λ * |(WithLp.ofLp (Ψ q)).1| ^ m + Uperp (WithLp.ofLp (Ψ q)).2) O)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (hchart : GKEK.DiffChart γ (GKEK.psNormal γ (GKEK.psDir Ψ)) E P
      (γ / (1 + γ ^ 2)))
    (r₀ : ℝ)
    (hr₀ : 0 < r₀)
    (hprojection : ∀ s y,
      (GKEK.psProfiles γ Λ m Ψ Uperp E).1 s < r₀ →
      (GKEK.psProfiles γ Λ m Ψ Uperp E).2 y < r₀ →
      (GKEK.Phase.mk (Ψ.symm 0) 0 + P (WithLp.toLp 2 (s, y))).q ∈ O) :
    (let z : GKEK.Phase d := GKEK.Phase.mk (Ψ.symm 0) 0
     let n := GKEK.psNormal γ (GKEK.psDir Ψ)
     let a : ℝ := γ / (1 + γ ^ 2)
     let g := (GKEK.psProfiles γ Λ m Ψ Uperp E).1
     let G := (GKEK.psProfiles γ Λ m Ψ Uperp E).2
     ∃ rs₀ > 0, ∃ C : ℝ, 4 * rs₀ < r₀ ∧ 0 ≤ C ∧
       (∀ rs ∈ Set.Ioc 0 rs₀,
         GKEK.DiffProfiles U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) r₀ g G
           (fun u => C * u ^ (3 / 2 - 1 / m)) ∧
         ∀ σ, m / (2 * m - 2) < σ → σ < 1 →
           GKEK.DiffDefect U z P Hs ({s | g s < 4 * rs}, {y | G y < rs}) g G
             (fun ε => ε ^ σ)) ∧
       ∀ rs ∈ Set.Ioc 0 rs₀, ∀ qa qb : GKEK.Pos d,
         GKEK.Standing U qa qb →
         GKEK.DiffGlobal U qa qb z n P Hs rs
           ({s | g s < 4 * rs}, {y | G y < rs}) g →
         ∀ lam, GKEK.IsLevel U qa qb lam →
         ∀ A B : Set (GKEK.Phase d),
           GKEK.IsTerminal U lam qa A → GKEK.IsTerminal U lam qb B →
           GKEK.DiffPlacement U z P Hs rs
             ({s | g s < 4 * rs}, {y | G y < rs}) A →
           GKEK.DiffPlacement U z P Hs rs
             ({s | g s < 4 * rs}, {y | G y < rs}) B →
           (fun ε => (GKEK.capDiff hd U P Hs a A B ε).toReal) ~[𝓝[>] (0 : ℝ)]
             (fun ε => ε * a * Real.exp (-Hs / ε) *
               (∫ y in {y | G y < rs}, Real.exp (-G y / ε)) /
               (∫ s in {s | g s < 4 * rs}, Real.exp (-g s / ε)))) := by
  classical
  dsimp only
  let z : GKEK.Phase d := GKEK.Phase.mk (Ψ.symm 0) 0
  let n : GKEK.Phase d := GKEK.psNormal γ (GKEK.psDir Ψ)
  let a : ℝ := γ / (1 + γ ^ 2)
  let g : ℝ → ℝ := (GKEK.psProfiles γ Λ m Ψ Uperp E).1
  let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
    (GKEK.psProfiles γ Λ m Ψ Uperp E).2
  obtain ⟨rProf, hrProf, C, h4Prof, hC, hProfilesAt⟩ :=
    GKEK.Internal.Examples.Power.powerProfilesOnR0 hd0 U γ Λ m Hs hγ hΛ hm Ψ Uperp
      hUconv hUnonneg hUzero hUbounded O hO hcenter hloc E P hchart r₀ hr₀ hprojection
  obtain ⟨rDef, hrDef, h4Def, hDefectAt⟩ :=
    GKEK.Internal.Examples.Power.powerDefect hd0 U γ Λ m Hs hγ hΛ hm Ψ Uperp
      hUconv hUnonneg hUzero hUbounded O hO hcenter hloc E P hchart r₀ hr₀ hprojection
  have hOriented :=
    GKEK.Internal.Examples.Power.powerOrientedSaddle hd0 hd U γ Λ m Hs hγ hΛ hm Ψ Uperp
      hUconv hUnonneg hUzero hUbounded O hO hcenter hloc E P hchart r₀ hr₀ hprojection
  dsimp only at hOriented
  obtain ⟨rOrient, hrOrient, COrient, h4Orient, hCOrient, hOrientedAt⟩ := hOriented
  rcases hOrientedAt with ⟨_hOrientedLocal, hOrientedAt⟩
  let rs₀ : ℝ := min rProf (min rDef rOrient)
  have hrs₀ : 0 < rs₀ := lt_min hrProf (lt_min hrDef hrOrient)
  have h4rs₀ : 4 * rs₀ < r₀ := by
    apply lt_of_le_of_lt _ h4Prof
    dsimp only [rs₀]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  refine ⟨rs₀, hrs₀, C, h4rs₀, hC, ?_⟩
  constructor
  · intro rs hrs
    have hrsProf : rs ∈ Set.Ioc 0 rProf := by
      refine ⟨hrs.1, ?_⟩
      exact le_trans hrs.2 (by dsimp only [rs₀]; exact min_le_left _ _)
    have hrsDef : rs ∈ Set.Ioc 0 rDef := by
      refine ⟨hrs.1, ?_⟩
      exact le_trans hrs.2 (by
        dsimp only [rs₀]
        exact le_trans (min_le_right _ _) (min_le_left _ _))
    exact ⟨hProfilesAt rs hrsProf,
      fun σ hσ₁ hσ₂ => hDefectAt rs hrsDef σ hσ₁ hσ₂⟩
  · intro rs hrs qa qb hStanding hglobal lam hlevel A B hA hB hAplace hBplace
    have hrsOrient : rs ∈ Set.Ioc 0 rOrient := by
      refine ⟨hrs.1, ?_⟩
      exact le_trans hrs.2 (by
        dsimp only [rs₀]
        exact le_trans (min_le_right _ _) (min_le_right _ _))
    let I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))) :=
      ({s | g s < 4 * rs}, {y | G y < rs})
    have hProf : GKEK.DiffProfiles U z P Hs rs I r₀ g G
        (fun u => C * u ^ (3 / 2 - 1 / m)) := by
      simpa only [I, z, g, G] using hProfilesAt rs
        (show rs ∈ Set.Ioc 0 rProf from ⟨hrs.1, le_trans hrs.2
          (by dsimp only [rs₀]; exact min_le_left _ _)⟩)
    have hOrientedData := hOrientedAt rs hrsOrient qa qb hStanding hglobal lam hlevel A B hA hB
      hAplace hBplace
    rcases hOrientedData with ⟨hS, hplace, _⟩
    have hS' : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I := by
      simpa only [I] using hS
    have hplace' : Disjoint (A ∪ B)
        (closure ((fun c => z + P c) '' chartPairSet (I.1 ×ˢ I.2))) ∧
        ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hs - rs := by
      simpa only [I] using hplace
    have hTerminalFacts :=
      GKEK.Internal.Assembly.terminalDisjointness U qa qb hStanding lam hlevel B hB
    have hAB : Disjoint A B := (hTerminalFacts.2.2.2 A hA).2.1
    have hCapacity := GKEK.Internal.Diffusive.ekGeometricCapacity
      hd U γ hγ qa qb z n E P Hs a rs I hStanding lam hlevel A B hA hB hAB hplace' hS'
    rcases hCapacity with ⟨ηA, ηB, _hSources, hCapacityRest⟩
    rcases hCapacityRest with ⟨hCapacityEvent, _hDistance, _hCut,
      hMassModel, hMassCap⟩
    obtain ⟨ε₀, hε₀, hCapacityEvent⟩ := hCapacityEvent
    have hεevent : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < ε₀ := by
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hε₀] with ε hε hεrange
      exact ⟨hε, hεrange.2⟩
    let rSel := GKEK.Internal.Diffusive.selectedSaddleProfileRadius hS'
    let gSel := GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hS'
    let GSel := GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS'
    let ωSel := GKEK.Internal.Diffusive.selectedSaddleProfileModulus hS'
    let selectedModel : ℝ → ℝ := fun ε =>
      GKEK.Internal.Diffusive.modelCapacity ε a Hs
        (GKEK.Internal.Diffusive.transverseProfileIntegral GSel I.2 ε)
        (GKEK.Internal.Diffusive.profileIntegral gSel I.1 ε)
    have hValid : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        0 < GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) ∧
        GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) < ⊤ ∧
        0 < selectedModel ε ∧
        0 < GKEK.capDiff hd U P Hs a A B ε ∧
        GKEK.capDiff hd U P Hs a A B ε < ⊤ := by
      filter_upwards [hεevent] with ε hε
      rcases hCapacityEvent ε hε.1 hε.2 with
        ⟨_, _, _, _, _, _, hmassPos, hmassTop, hmodelPos, hcapPos, hcapTop⟩
      have hmodel : 0 < selectedModel ε := by
        exact ENNReal.ofReal_pos.mp (by simpa only [selectedModel] using hmodelPos)
      exact ⟨hmassPos, hmassTop, hmodel, hcapPos, hcapTop⟩
    have hSelectedProfiles : GKEK.DiffProfiles U z P Hs rs I rSel gSel GSel ωSel := by
      have h1 : 0 < rSel ∧ ConvexOn ℝ Set.univ gSel ∧ ConvexOn ℝ Set.univ GSel ∧
          (∀ s, 0 ≤ gSel s) := by
        simpa [rSel, gSel, GSel] using
          GKEK.Internal.Diffusive.selectedSaddleProfileAssumptions hS'
      have h4 : (∀ y, 0 ≤ GSel y) ∧ gSel 0 = 0 ∧ GSel 0 = 0 ∧
          Bornology.IsBounded {s | gSel s < rSel} := by
        simpa [rSel, gSel, GSel] using
          GKEK.Internal.Diffusive.selectedSaddleProfileTail4 hS'
      rcases GKEK.Internal.Diffusive.selectedSaddleProfileTail8 hS' with
        ⟨hGBoundedRaw, hHs, hωmonoRaw, hωnonnegRaw⟩
      rw [← capacityProfileSelectedTransverseBridge hS',
        ← capacityProfileSelectedRadiusBridge hS'] at hGBoundedRaw
      rw [← capacityProfileSelectedModulusBridge hS',
        ← capacityProfileSelectedRadiusBridge hS'] at hωmonoRaw hωnonnegRaw
      rcases GKEK.Internal.Diffusive.selectedSaddleProfileTail12 hS' with
        ⟨hωzeroRaw, hωtendRaw, hremboundRaw, hrsRaw⟩
      rw [← capacityProfileSelectedModulusBridge hS'] at hωzeroRaw hωtendRaw
      rw [← capacityProfileSelectedModulusBridge hS',
        ← capacityProfileSelectedTransverseBridge hS',
        ← capacityProfileSelectedLongitudinalBridge hS',
        ← capacityProfileSelectedRadiusBridge hS'] at hremboundRaw
      rcases GKEK.Internal.Diffusive.selectedSaddleProfileTail16 hS' with
        ⟨h4rsRaw, hωboundRaw, hIraw, _⟩
      rw [← capacityProfileSelectedRadiusBridge hS'] at h4rsRaw
      rw [← capacityProfileSelectedModulusBridge hS'] at hωboundRaw
      rw [← capacityProfileSelectedTransverseBridge hS',
        ← capacityProfileSelectedLongitudinalBridge hS'] at hIraw
      rcases h1 with ⟨hrSel, hgconv, hGconv, hgnonneg⟩
      rcases h4 with ⟨hGnonneg, hgzero, hGzero, hgbounded⟩
      exact ⟨hrSel, hgconv, hGconv, hgnonneg, hGnonneg, hgzero, hGzero, hgbounded,
        hGBoundedRaw, hHs, hωmonoRaw, hωnonnegRaw, hωzeroRaw, hωtendRaw,
        hremboundRaw, hrsRaw, h4rsRaw, hωboundRaw, hIraw⟩
    have hProfileIndependence :=
      GKEK.Internal.Examples.Quadratic.encDiffusiveProfileIndependence U z P Hs a rs I
        r₀ rSel g gSel G GSel (fun u => C * u ^ (3 / 2 - 1 / m)) ωSel hProf
        hSelectedProfiles
    have hMassModelToReal :
        Tendsto (fun ε =>
          (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) /
            ENNReal.ofReal (selectedModel ε)).toReal)
          (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
      have h :=
        (ENNReal.continuousAt_toReal (x := (1 : ENNReal)) (by norm_num)).tendsto.comp
          hMassModel
      have hEq :
          (ENNReal.toReal ∘ fun ε =>
            GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) /
              ENNReal.ofReal
                (GKEK.Internal.Diffusive.modelCapacity ε a Hs
                  (GKEK.Internal.Diffusive.transverseProfileIntegral
                    (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS') I.2 ε)
                  (GKEK.Internal.Diffusive.profileIntegral
                    (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hS') I.1 ε))) =ᶠ[
            𝓝[>] (0 : ℝ)] fun ε =>
              (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) /
                ENNReal.ofReal (selectedModel ε)).toReal :=
        Filter.Eventually.of_forall fun _ => rfl
      exact (Filter.tendsto_congr' hEq).mp h
    have hMassCapToReal :
        Tendsto (fun ε =>
          (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) /
            GKEK.capDiff hd U P Hs a A B ε).toReal)
          (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
      have h :=
        (ENNReal.continuousAt_toReal (x := (1 : ENNReal)) (by norm_num)).tendsto.comp
          hMassCap
      have hEq : (ENNReal.toReal ∘ fun ε =>
          GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) /
            GKEK.capDiff hd U P Hs a A B ε) =ᶠ[𝓝[>] (0 : ℝ)]
          fun ε =>
            (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) /
              GKEK.capDiff hd U P Hs a A B ε).toReal :=
        Filter.Eventually.of_forall fun _ => rfl
      exact (Filter.tendsto_congr' hEq).mp h
    have hMassModelReal :
        Tendsto (fun ε =>
          (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal / selectedModel ε)
          (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have heq :
          (fun ε =>
            (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) /
              ENNReal.ofReal (selectedModel ε)).toReal) =ᶠ[𝓝[>] (0 : ℝ)]
          (fun ε =>
            (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal / selectedModel ε) := by
        filter_upwards [hValid] with ε hε
        simp only [ENNReal.toReal_div, ENNReal.toReal_ofReal (le_of_lt hε.2.2.1)]
      exact (Filter.tendsto_congr' heq).mp hMassModelToReal
    have hMassCapReal :
        Tendsto (fun ε =>
          (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal /
            (GKEK.capDiff hd U P Hs a A B ε).toReal)
          (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa only [Function.comp_apply, ENNReal.toReal_div] using hMassCapToReal
    have hRatio : Tendsto (fun ε =>
        ((GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal / selectedModel ε) /
          ((GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal /
            (GKEK.capDiff hd U P Hs a A B ε).toReal))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      let f := fun ε =>
        (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal / selectedModel ε
      let g := fun ε =>
        (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal /
          (GKEK.capDiff hd U P Hs a A B ε).toReal
      have hEq : (f / g) =ᶠ[𝓝[>] (0 : ℝ)] (fun ε => f ε / g ε) :=
        Filter.Eventually.of_forall fun _ => rfl
      have h := (Filter.tendsto_congr' hEq).mp
        (hMassModelReal.div hMassCapReal one_ne_zero)
      simpa only [f, g, div_one] using h
    have hRatioEq :
        (fun ε =>
          ((GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal / selectedModel ε) /
            ((GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal /
              (GKEK.capDiff hd U P Hs a A B ε).toReal)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun ε => (GKEK.capDiff hd U P Hs a A B ε).toReal / selectedModel ε) := by
      filter_upwards [hValid] with ε hε
      have hmass :
          (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal ≠ 0 := by
        exact (ENNReal.toReal_pos_iff.mpr ⟨hε.1, hε.2.1⟩).ne'
      have hmodel : selectedModel ε ≠ 0 := hε.2.2.1.ne'
      have hcap : (GKEK.capDiff hd U P Hs a A B ε).toReal ≠ 0 := by
        exact (ENNReal.toReal_pos_iff.mpr ⟨hε.2.2.2.1, hε.2.2.2.2⟩).ne'
      field_simp [hmass, hmodel, hcap]
    have hCapModelRatio : Tendsto
        (fun ε => (GKEK.capDiff hd U P Hs a A B ε).toReal / selectedModel ε)
        (𝓝[>] (0 : ℝ)) (𝓝 1) := (Filter.tendsto_congr' hRatioEq).mp hRatio
    have hCapSelectedModel :
        (fun ε => (GKEK.capDiff hd U P Hs a A B ε).toReal) ~[𝓝[>] (0 : ℝ)]
          selectedModel := by
      apply (Asymptotics.isEquivalent_iff_tendsto_one ?_).2 hCapModelRatio
      filter_upwards [hValid] with ε hε
      exact hε.2.2.1.ne'
    have hSelectedExplicit : selectedModel ~[𝓝[>] (0 : ℝ)]
        (fun ε => ε * a * Real.exp (-Hs / ε) *
          (∫ y in {y | G y < rs}, Real.exp (-G y / ε)) /
          (∫ s in {s | g s < 4 * rs}, Real.exp (-g s / ε))) := by
      simpa only [selectedModel, GKEK.Internal.Diffusive.modelCapacity,
        GKEK.Internal.Diffusive.transverseProfileIntegral,
        GKEK.Internal.Diffusive.profileIntegral, I] using hProfileIndependence.2.2.symm
    exact hCapSelectedModel.trans hSelectedExplicit

end GKEK.Internal.Examples.Power

end
