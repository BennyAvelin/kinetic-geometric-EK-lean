/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Thm.Provider.morse_double_well_global
public import GeometricKineticEK.Frozen.Thm.Provider.ek_quadratic_saddle
public import GeometricKineticEK.Helper.Examples.Quadratic.LemEkMorseGlobalChartConstruction
public import GeometricKineticEK.Helper.Examples.Quadratic.LemEkMorseGlobalSaddleExpansion

/-! # Shared chart and terminal thresholds for the Morse corollary -/

@[expose] public section

open Filter Topology Set Asymptotics GKEK
open scoped Matrix

namespace GKEK.Internal.Examples.Quadratic

private theorem terminalSelectionPhaseFinrank {d : ℕ} (hd0 : 0 < d) :
    Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1 := by
  calc
    _ = Module.finrank ℝ (GKEK.Pos d × GKEK.Pos d) :=
      (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).finrank_eq
    _ = d + d := by simp [GKEK.Pos, Module.finrank_prod]
    _ = (2 * d - 1) + 1 := by omega

private theorem terminalSelectionPositiveDimension {d : ℕ} (e : GKEK.Pos d)
    (he : ‖e‖ = 1) : 0 < d := by
  by_contra hd
  have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
  subst d
  have he0 : e = 0 := Subsingleton.elim _ _
  rw [he0] at he
  norm_num at he

private theorem terminalSelectionMorseIndexOneNeg {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {lam1 : ℝ} {e : GKEK.Pos d}
    (hA : GKEK.MorseIndexOne A lam1 e) :
    GKEK.MorseIndexOne A lam1 (-e) := by
  refine ⟨hA.1, hA.2.1, ?_, ?_, ?_⟩
  · simpa using hA.2.2.1
  · rw [WithLp.ofLp_neg, Matrix.mulVec_neg, hA.2.2.2.1]
    simp only [neg_smul, smul_neg]
  · intro v hv hv0
    apply hA.2.2.2.2 v ?_ hv0
    simpa only [inner_neg_right, neg_eq_zero] using hv

/-- The terminal selection step in the proof of Corollary (cor:ek-morse), sourced and the frozen
Morse corollary: preserve one saddle orientation, chart, and bridge while selecting the B and A
terminal thresholds in the frozen quantifier order. -/
theorem corEkMorseTerminalSelection {d : ℕ} (U : GKEK.Pos d → ℝ)
    (qa qb qs : GKEK.Pos d) (lam1 : ℝ) (e₀ : GKEK.Pos d)
    (hM : GKEK.MorseDoubleWell U qa qb qs lam1 e₀) :
    ∃ e : GKEK.Pos d, (e = e₀ ∨ e = -e₀) ∧
      ∀ (γ : ℝ), 0 < γ → ∀ (θB : ℝ), 0 < θB →
        ∃ E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d,
        ∃ P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d,
          GKEK.DiffChart γ (GKEK.qsNormal γ lam1 e) E P
              (GKEK.qsDiff γ lam1) ∧
          GKEK.QuadSaddleExpansion U qs
            (GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0))
            (GKEK.hessMat U qs) ∧
          ∃ rs₀ r₁ : ℝ, 0 < rs₀ ∧ 0 < r₁ ∧
            (∃ r₀ C : ℝ, 0 < r₀ ∧ 4 * r₁ < r₀ ∧ 0 ≤ C ∧
              ∀ rs ∈ Ioc 0 r₁,
                GKEK.DiffProfiles U (GKEK.Phase.mk qs 0) P
                  (GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)) rs
                  ({s | GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2 < 4 * rs},
                    {y | (1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y) < rs})
                  r₀ (fun s => GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2)
                  (fun y => (1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y))
                  (fun t => C * t ^ (3 / 2 : ℝ)) ∧
                GKEK.DiffDefect U (GKEK.Phase.mk qs 0) P
                  (GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0))
                  ({s | GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2 < 4 * rs},
                    {y | (1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y) < rs})
                  (fun s => GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2)
                  (fun y => (1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y))
                  (fun ε => ε ^ (3 / 4 : ℝ))) ∧
            ∃ rs ∈ Ioc 0 rs₀, rs ≤ r₁ ∧
              GKEK.DiffGlobal U qa qb (GKEK.Phase.mk qs 0)
                (GKEK.qsNormal γ lam1 e) P
                (GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)) rs
                ({s | GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2 < 4 * rs},
                  {y | (1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y) < rs})
                (fun s => GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2) ∧
              ∃ (ϱB : ℝ), 0 < ϱB ∧ ∀ (rB : ℝ), rB ∈ Ioo 0 ϱB →
                ∃ V₀ ∈ 𝓝 (GKEK.Phase.mk qa 0), IsOpen V₀ ∧
                  GKEK.DiffPlacement U (GKEK.Phase.mk qs 0) P
                    (GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)) rs
                    ({s | GKEK.qsRate γ lam1 / (2 * GKEK.qsDiff γ lam1) * s ^ 2 < 4 * rs},
                      {y | (1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y) < rs})
                    (GKEK.tiltedEllipsoid qb θB rB) ∧
                  ∀ lam : ℝ, GKEK.IsLevel U qa qb lam →
                    GKEK.IsTerminal U lam qb (GKEK.tiltedEllipsoid qb θB rB) →
                    ∀ (θA : ℝ), 0 < θA → ∃ (ϱA : ℝ), 0 < ϱA ∧
                      ∀ (rA : ℝ), rA ∈ Ioo 0 ϱA →
                        GKEK.DiffPlacement U (GKEK.Phase.mk qs 0) P
                          (GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)) rs
                          ({s | GKEK.qsRate γ lam1 /
                            (2 * GKEK.qsDiff γ lam1) * s ^ 2 < 4 * rs},
                            {y | (1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y) < rs})
                          (GKEK.tiltedEllipsoid qa θA rA) := by
  classical
  have hd0 := terminalSelectionPositiveDimension e₀ hM.index.2.2.1
  have hd := terminalSelectionPhaseFinrank hd0
  let Hs : ℝ := GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)
  let A : Matrix (Fin d) (Fin d) ℝ := GKEK.hessMat U qs
  have hExp := GKEK.Internal.Examples.Quadratic.lemEkMorseGlobalSaddleExpansion
    U qs Hs lam1 e₀ hM.c2 hM.crit hM.height hM.unique hM.index hM.c3
  have hGlobal := GKEK.Internal.morse_double_well_global U qa qb qs lam1 e₀ hM
  rcases hGlobal with ⟨e, he, hForFriction⟩
  have hAe : GKEK.MorseIndexOne A lam1 e := by
    rcases he with he | he
    · simpa [he, A] using hM.index
    · rw [he]
      exact terminalSelectionMorseIndexOneNeg (by simpa [A] using hM.index)
  refine ⟨e, he, ?_⟩
  intro γ hγ θB hθB
  have hChartData := GKEK.Internal.Examples.Quadratic.lemEkMorseGlobalChartConstruction
    hd A lam1 e₀ hM.index γ hγ e he
  rcases hChartData with ⟨E, P, hChart, _hQuadraticForm⟩
  have hLocal := GKEK.Internal.ek_quadratic_saddle
    hd0 hd U γ hγ qs Hs A lam1 e hAe hExp E P hChart
  have hGlobalData := hForFriction γ hγ E P hChart
  dsimp only at hGlobalData
  rcases hLocal with ⟨rs₀, hrs₀, hLocal, _, _⟩
  rcases hLocal with ⟨r₀, C, hr₀, h4rs₀, hC, hRemainder⟩
  rcases hRemainder with ⟨_, _, _, _, _, hProfiles⟩
  rcases hGlobalData with ⟨rGlobal, hrGlobal, hForBridge⟩
  let r₁ : ℝ := min rs₀ rGlobal
  have hr₁ : 0 < r₁ := lt_min hrs₀ hrGlobal
  have hr₁Profile : r₁ ≤ rs₀ := min_le_left _ _
  have hr₁Global : r₁ ≤ rGlobal := min_le_right _ _
  have hAtR₁ := hForBridge r₁ ⟨hr₁, hr₁Global⟩
  rcases hAtR₁ with ⟨hDiffGlobal, hForTilts⟩
  refine ⟨E, P, hChart, hExp, ?_⟩
  refine ⟨rs₀, r₁, hrs₀, hr₁, ?_, ?_⟩
  · refine ⟨r₀, C, hr₀, ?_, hC, ?_⟩
    · linarith only [h4rs₀, hr₁Profile]
    · intro rs hrs
      have hrsProfile : rs ∈ Ioc 0 rs₀ :=
        ⟨hrs.1, le_trans hrs.2 hr₁Profile⟩
      exact hProfiles rs hrsProfile
  · refine ⟨r₁, ⟨hr₁, hr₁Profile⟩, le_rfl, hDiffGlobal, ?_⟩
    obtain ⟨ϱB, hϱB, hForRadiiB⟩ := hForTilts 1 (by norm_num) θB hθB
    refine ⟨ϱB, hϱB, ?_⟩
    intro rB hrB
    have hAuxA : ϱB / 2 ∈ Ioo (0 : ℝ) ϱB := by
      constructor <;> linarith
    refine ⟨Set.univ, Filter.univ_mem, isOpen_univ, ?_, ?_⟩
    · exact (hForRadiiB (ϱB / 2) hAuxA rB hrB).2
    · intro lam _hLevel _hBTerminal θA hθA
      obtain ⟨ϱA, hϱA, hForRadiiA⟩ := hForTilts θA hθA θB hθB
      refine ⟨ϱA, hϱA, ?_⟩
      intro rA hrA
      have hAuxB : ϱA / 2 ∈ Ioo (0 : ℝ) ϱA := by
        constructor <;> linarith
      exact (hForRadiiA rA hrA (ϱA / 2) hAuxB).1

end GKEK.Internal.Examples.Quadratic

end
