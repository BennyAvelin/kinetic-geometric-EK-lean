/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.Phase_mk
public import GeometricKineticEK.Frozen.Defs.IsPenalizedSolution
public import GeometricKineticEK.Frozen.Defs.hitTime
public import GeometricKineticEK.Frozen.Defs.commHeight
public import GeometricKineticEK.Frozen.Defs.tiltedEllipsoid
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.qsRate
public import GeometricKineticEK.Frozen.Defs.hessMat
public import GeometricKineticEK.Frozen.Defs.MorseDoubleWell

import GeometricKineticEK.Helper.Examples.Quadratic.CorEkMorseMinimumExpansion
import GeometricKineticEK.Helper.Examples.Quadratic.CorEkMorseTerminalSelection
import GeometricKineticEK.Helper.Examples.Quadratic.PropEkQuadraticUniformTime

/-!
# Provider for the frozen anchor `GKEK.kramers_formula`

The provider proves `GKEK.Internal.kramers_formula` with the type of the frozen anchor
`GeometricKineticEK/Frozen/Thm/kramers_formula.lean`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics GKEK
open scoped ENNReal NNReal Laplacian
open GKEK.Raw
open scoped Matrix

set_option linter.style.longLine false

namespace GKEK.Internal

variable {d : ℕ}

private theorem kramersFormulaPositiveDimension {d : ℕ} (e : Pos d)
    (he : ‖e‖ = 1) : 0 < d := by
  by_contra hd
  have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
  subst d
  have he0 : e = 0 := Subsingleton.elim _ _
  rw [he0] at he
  norm_num at he

private theorem kramersFormulaPhaseFinrank {d : ℕ} (hd0 : 0 < d) :
    Module.finrank ℝ (Phase d) = (2 * d - 1) + 1 := by
  calc
    _ = Module.finrank ℝ (Pos d × Pos d) :=
      (WithLp.linearEquiv 2 ℝ (Pos d × Pos d)).finrank_eq
    _ = d + d := by simp [Pos, Module.finrank_prod]
    _ = (2 * d - 1) + 1 := by omega

private theorem kramersFormulaMorseIndexOneNeg {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {lam1 : ℝ} {e : Pos d}
    (hA : MorseIndexOne A lam1 e) : MorseIndexOne A lam1 (-e) := by
  refine ⟨hA.1, hA.2.1, ?_, ?_, ?_⟩
  · simpa using hA.2.2.1
  · rw [WithLp.ofLp_neg, Matrix.mulVec_neg, hA.2.2.2.1]
    simp only [neg_smul, smul_neg]
  · intro v hv hv0
    apply hA.2.2.2.2 v ?_ hv0
    simpa only [inner_neg_right, neg_eq_zero] using hv

/-- **Corollary (cor:ek-morse)**. The Morse-double-well hitting-time formula, with the
exact frozen quantifiers and uniform neighborhood conclusion. -/
theorem kramers_formula (U : Pos d → ℝ) (qa qb qs : Pos d) (lam1 : ℝ) (e₀ : Pos d)
    (hM : MorseDoubleWell U qa qb qs lam1 e₀) (hQa : (hessMat U qa).PosDef) :
    let Hs := Raw.commHeight U (Phase.mk qa 0) (Phase.mk qb 0)
    ∀ γ > 0,
      let F : ℝ → ℝ := fun ε => 2 * Real.pi / qsRate γ lam1 *
        Real.sqrt (|(hessMat U qs).det| / (hessMat U qa).det) * Real.exp ((Hs - U qa) / ε)
      ∀ θB > 0, ∃ ϱB > 0, ∀ rB ∈ Ioo 0 ϱB,
        ∃ V₀ ∈ 𝓝 (Phase.mk qa 0), ∀ lam, IsLevel U qa qb lam →
          IsTerminal U lam qb (tiltedEllipsoid qb θB rB) →
          ∀ θA > 0, ∃ ϱA > 0, ∀ rA ∈ Ioo 0 ϱA,
            tiltedEllipsoid qa θA rA ⊆ V₀ → IsTerminal U lam qa (tiltedEllipsoid qa θA rA) →
            ∀ w : ℝ → ℝ → ℝ → Phase d → ℝ,
              (∀ ε > 0, ∀ k > 0,
                IsPenalizedSolution U γ ε (tiltedEllipsoid qb θB rB) k (w ε k)) →
              ((fun ε => (Raw.hitTime (w ε) (Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)] F) ∧
              ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V₀,
                Raw.hitTime (w ε) x < ∞ ∧ |(Raw.hitTime (w ε) x).toReal / F ε - 1| ≤ η := by
  classical
  dsimp only
  have hd0 : 0 < d :=
    kramersFormulaPositiveDimension e₀ hM.index.2.2.1
  have hd := kramersFormulaPhaseFinrank hd0
  have hqaMin : IsLocalMin U qa := by
    have hmem : qa ∈ {q : Pos d | IsLocalMin U q} := by
      rw [hM.standing.minima]
      simp
    exact hmem
  let Qa : Matrix (Fin d) (Fin d) ℝ := hessMat U qa
  let Astar : Matrix (Fin d) (Fin d) ℝ := hessMat U qs
  have hQaQuad := GKEK.Internal.Examples.Quadratic.corEkMorseMinimumExpansion
    U qa hM.c2.contDiffAt hqaMin hQa
  have hSelection := GKEK.Internal.Examples.Quadratic.corEkMorseTerminalSelection
    U qa qb qs lam1 e₀ hM
  rcases hSelection with ⟨e, he, hForParams⟩
  have hAstar : MorseIndexOne Astar lam1 e := by
    rcases he with he | he
    · simpa only [Astar, he] using hM.index
    · have hNeg := kramersFormulaMorseIndexOneNeg (A := hessMat U qs) hM.index
      simpa only [Astar, he] using hNeg
  intro γ hγ θB hθB
  obtain ⟨E, P, hChart, hExp, hScaleData⟩ := hForParams γ hγ θB hθB
  obtain ⟨rsOrig, r₁, hrsOrig, hr₁, hLocalData, hGlobalData⟩ := hScaleData
  obtain ⟨r₀, C, hr₀, h4r₁r₀, hC, hLocal⟩ := hLocalData
  have hProfiles := fun (rs : ℝ) (hrs : rs ∈ Ioc 0 r₁) => (hLocal rs hrs).1
  have hDefect := fun (rs : ℝ) (hrs : rs ∈ Ioc 0 r₁) => (hLocal rs hrs).2
  obtain ⟨rs, hrs, hGlobalRest⟩ := hGlobalData
  rcases hGlobalRest with ⟨hrsle, hGlobalRest⟩
  rcases hGlobalRest with ⟨hGlobal, hBRadius⟩
  obtain ⟨ϱB, hϱB, hForRB⟩ := hBRadius
  refine ⟨ϱB, hϱB, ?_⟩
  intro rB hrB
  obtain ⟨_, _, _, hBPlacement, hForLam⟩ := hForRB rB hrB
  let B : Set (Phase d) := tiltedEllipsoid qb θB rB
  have hUniform := GKEK.Internal.Examples.Quadratic.propEkQuadraticUniformTime
    hd0 hd U qa qb qs hM.standing Qa hQaQuad γ hγ lam1 e Astar hAstar
    (Raw.commHeight U (Phase.mk qa 0) (Phase.mk qb 0)) hExp E P hChart
    r₀ C r₁ r₁ hr₀ hC hr₁ h4r₁r₀ hr₁ hProfiles hDefect B
  obtain ⟨V₀, hV₀, hV₀Open, _hBranch, hCallback⟩ := hUniform
  refine ⟨V₀, hV₀, ?_⟩
  have hrsSmall : rs ∈ Ioc (0 : ℝ) r₁ := ⟨hrs.1, hrsle⟩
  intro lam hLevel hBTerminal θA hθA
  obtain ⟨ϱA, hϱA, hForRA⟩ := hForLam lam hLevel hBTerminal θA hθA
  refine ⟨ϱA, hϱA, ?_⟩
  intro rA hrA hAsub hATerminal w hw
  have hAPlacement := hForRA rA hrA
  have hTime := hCallback rs ⟨hrsSmall, hrsSmall⟩ hGlobal lam hLevel hBTerminal
    hBPlacement (tiltedEllipsoid qa θA rA) hAsub hATerminal hAPlacement w hw
  simpa only [Astar, Qa] using hTime

end GKEK.Internal

end
