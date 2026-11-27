/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.PhaseConjugation

/-!
# Parabolic conjugation for weighted tests
-/

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace GKEK.Internal.Cauchy

private theorem weightedTestsEquivalenceParabolicSliceTest {d : ℕ}
    (φ : ℝ × Phase d → ℝ) (hφ : IsSmoothCompactTimePhaseTest φ)
    (t : ℝ) : IsPhaseTest (fun x => φ (t, x)) := by
  refine ⟨hφ.1.comp (by fun_prop), ?_⟩
  change IsCompact (tsupport (fun x : Phase d => φ (t, x)))
  have hK : IsCompact (Prod.snd '' tsupport φ) := hφ.2.image continuous_snd
  have hsupport : tsupport (fun x : Phase d => φ (t, x)) ⊆
      Prod.snd '' tsupport φ := by
    intro x hx
    have hpull : x ∈ (fun x : Phase d => (t, x)) ⁻¹' tsupport φ :=
      tsupport_comp_subset_preimage φ (by fun_prop) hx
    exact ⟨(t, x), hpull, rfl⟩
  exact hK.of_isClosed_subset
    (isClosed_tsupport (f := fun x : Phase d => φ (t, x))) hsupport

private theorem weightedTestsEquivalenceParabolicTimeDerivative {d : ℕ}
    (W : Pos d → ℝ) (ε : ℝ) (sign : GibbsTestSign)
    (φ : ℝ × Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (z : ℝ × Phase d) :
    dT (GibbsWeightedTest W ε sign φ) z =
      Real.exp (sign.exponent * ham W z.2 / ε) * dT φ z := by
  have hline : DifferentiableAt ℝ (fun t : ℝ => φ (t, z.2)) z.1 := by
    have hcont : ContDiff ℝ ∞ (fun t : ℝ => φ (t, z.2)) :=
      hφ.comp (by fun_prop)
    exact (hcont.differentiable (by norm_num)).differentiableAt
  change deriv (fun t : ℝ =>
    φ (t, z.2) * Real.exp (sign.exponent * ham W z.2 / ε)) z.1 = _
  rw [deriv_mul_const hline]
  change deriv (fun t : ℝ => φ (t, z.2)) z.1 * _ = _
  simp only [dT]
  ring

private theorem weightedTestsEquivalenceParabolicGibbsOperatorSlice {d : ℕ}
    (U W : Pos d → ℝ) (γ ε : ℝ) (direction : KineticOperatorDirection)
    (sign : GibbsTestSign) (φ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) :
    gibbsAdjointTestOperator direction U γ ε (GibbsWeightedTest W ε sign φ) z =
      gibbsAdjointTestOperator direction U γ ε
        (fun y => GibbsWeightedPhaseTest W ε sign (fun x => φ (z.1, x)) y.2)
        (0, z.2) := by
  cases direction <;> rfl

private theorem weightedTestsEquivalenceParabolicGibbsOperatorSliceUnweighted {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (direction : KineticOperatorDirection)
    (φ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) :
    gibbsAdjointTestOperator direction U γ ε φ z =
      gibbsAdjointTestOperator direction U γ ε
        (fun y => φ (z.1, y.2)) (0, z.2) := by
  cases direction <;> rfl

private theorem weightedTestsEquivalenceParabolicOrdinaryOperatorSlice {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (direction : KineticOperatorDirection)
    (φ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) :
    spacetimeLebesgueAdjointFor direction U γ ε φ z =
      phaseLebesgueAdjointFor direction U γ ε (fun x => φ (z.1, x)) z.2 := by
  cases direction <;> rfl

/-- A step in the proof of item (item:weighted-tests-equivalence): the phase conjugation identities
extend to time--phase tests, with the time derivative passing through the time independent Gibbs
factor. -/
theorem weightedTestsEquivalenceParabolicConjugation {d : ℕ}
    (U W : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hW : ContDiff ℝ ∞ W) (direction : KineticOperatorDirection)
    (φ : ℝ × Phase d → ℝ) (hφ : IsSmoothCompactTimePhaseTest φ)
    (z : ℝ × Phase d) (hU : DifferentiableAt ℝ U z.2.q) :
    let G : (ℝ × Phase d → ℝ) → ℝ × Phase d → ℝ := fun ψ z =>
      dT ψ z + gibbsAdjointTestOperator direction U γ ε ψ z
    let O : (ℝ × Phase d → ℝ) → ℝ × Phase d → ℝ := fun ψ z =>
      dT ψ z + spacetimeLebesgueAdjointFor direction U γ ε ψ z
    let E := (match direction with
      | .forward => (-1 : ℝ)
      | .adjoint => 1) * (φ z / ε) *
        inner ℝ z.2.p (gradient W z.2.q - gradient U z.2.q)
    gibbsDensity U ε z.2 * G (GibbsWeightedTest W ε .positiveExponent φ) z =
      gibbsDensity U ε z.2 * Real.exp (ham W z.2 / ε) * (O φ z + E) ∧
    O (GibbsWeightedTest W ε .negativeExponent φ) z =
      Real.exp (-ham W z.2 / ε) * (G φ z - E) := by
  cases direction with
  | forward =>
    dsimp only
    have hφt : IsPhaseTest (fun x => φ (z.1, x)) :=
      weightedTestsEquivalenceParabolicSliceTest φ hφ z.1
    have hphase := weightedTestsEquivalencePhaseConjugation
      U W γ ε hγ hε hW .forward (fun x => φ (z.1, x)) hφt z.2 hU
    dsimp only at hphase
    have htimePositive :
        dT (GibbsWeightedTest W ε .positiveExponent φ) z =
          Real.exp (ham W z.2 / ε) * dT φ z := by
      simpa only [GibbsTestSign.exponent, one_mul] using
        weightedTestsEquivalenceParabolicTimeDerivative W ε .positiveExponent φ hφ.1 z
    have htimeNegative :
        dT (GibbsWeightedTest W ε .negativeExponent φ) z =
          Real.exp (-ham W z.2 / ε) * dT φ z := by
      simpa only [GibbsTestSign.exponent, neg_one_mul] using
        weightedTestsEquivalenceParabolicTimeDerivative W ε .negativeExponent φ hφ.1 z
    constructor
    · rw [htimePositive,
      weightedTestsEquivalenceParabolicGibbsOperatorSlice U W γ ε .forward
        .positiveExponent φ z,
      weightedTestsEquivalenceParabolicOrdinaryOperatorSlice U γ ε .forward φ z]
      calc
        gibbsDensity U ε z.2 *
            (Real.exp (ham W z.2 / ε) * dT φ z +
              gibbsAdjointTestOperator .forward U γ ε
                (fun y => GibbsWeightedPhaseTest W ε .positiveExponent
                  (fun x => φ (z.1, x)) y.2) (0, z.2)) =
            gibbsDensity U ε z.2 *
                (Real.exp (ham W z.2 / ε) * dT φ z) +
              gibbsDensity U ε z.2 * gibbsAdjointTestOperator .forward U γ ε
                (fun y => GibbsWeightedPhaseTest W ε .positiveExponent
                  (fun x => φ (z.1, x)) y.2) (0, z.2) := by ring
        _ = gibbsDensity U ε z.2 * (Real.exp (ham W z.2 / ε) * dT φ z) +
              gibbsDensity U ε z.2 * Real.exp (ham W z.2 / ε) *
                (phaseLebesgueAdjointFor .forward U γ ε (fun x => φ (z.1, x)) z.2 +
                  (-1 : ℝ) * (φ (z.1, z.2) / ε) *
                    inner ℝ z.2.p (gradient W z.2.q - gradient U z.2.q)) := by
          rw [hphase.1]
        _ = gibbsDensity U ε z.2 * Real.exp (ham W z.2 / ε) *
            (dT φ z + phaseLebesgueAdjointFor .forward U γ ε
                (fun x => φ (z.1, x)) z.2 +
              (-1 : ℝ) * (φ z / ε) *
                inner ℝ z.2.p (gradient W z.2.q - gradient U z.2.q)) := by
          ring_nf
    · rw [htimeNegative,
      weightedTestsEquivalenceParabolicOrdinaryOperatorSlice U γ ε .forward
        (GibbsWeightedTest W ε .negativeExponent φ) z,
      weightedTestsEquivalenceParabolicGibbsOperatorSliceUnweighted
        U γ ε .forward φ z]
      calc
        Real.exp (-ham W z.2 / ε) * dT φ z +
            phaseLebesgueAdjointFor .forward U γ ε
              (GibbsWeightedPhaseTest W ε .negativeExponent
                (fun x => φ (z.1, x))) z.2 =
          Real.exp (-ham W z.2 / ε) * dT φ z +
            Real.exp (-ham W z.2 / ε) *
              (gibbsAdjointTestOperator .forward U γ ε
                  (fun y => φ (z.1, y.2)) (0, z.2) -
                (-1 : ℝ) * (φ (z.1, z.2) / ε) *
                  inner ℝ z.2.p (gradient W z.2.q - gradient U z.2.q)) := by
            rw [hphase.2]
        _ = Real.exp (-ham W z.2 / ε) *
            (dT φ z + gibbsAdjointTestOperator .forward U γ ε
                (fun y => φ (z.1, y.2)) (0, z.2) -
              (-1 : ℝ) * (φ z / ε) *
                inner ℝ z.2.p (gradient W z.2.q - gradient U z.2.q)) := by
            ring_nf
  | adjoint =>
    dsimp only
    have hφt : IsPhaseTest (fun x => φ (z.1, x)) :=
      weightedTestsEquivalenceParabolicSliceTest φ hφ z.1
    have hphase := weightedTestsEquivalencePhaseConjugation
      U W γ ε hγ hε hW .adjoint (fun x => φ (z.1, x)) hφt z.2 hU
    dsimp only at hphase
    have hφz : φ z = φ (z.1, z.2) := (congrArg φ (Prod.eta z)).symm
    have htimePositive :
        dT (GibbsWeightedTest W ε .positiveExponent φ) z =
          Real.exp (ham W z.2 / ε) * dT φ z := by
      simpa only [GibbsTestSign.exponent, one_mul] using
        weightedTestsEquivalenceParabolicTimeDerivative W ε .positiveExponent φ hφ.1 z
    have htimeNegative :
        dT (GibbsWeightedTest W ε .negativeExponent φ) z =
          Real.exp (-ham W z.2 / ε) * dT φ z := by
      simpa only [GibbsTestSign.exponent, neg_one_mul] using
        weightedTestsEquivalenceParabolicTimeDerivative W ε .negativeExponent φ hφ.1 z
    constructor
    · rw [htimePositive,
      weightedTestsEquivalenceParabolicGibbsOperatorSlice U W γ ε .adjoint
        .positiveExponent φ z,
      weightedTestsEquivalenceParabolicOrdinaryOperatorSlice U γ ε .adjoint φ z]
      calc
        gibbsDensity U ε z.2 *
            (Real.exp (ham W z.2 / ε) * dT φ z +
              gibbsAdjointTestOperator .adjoint U γ ε
                (fun y => GibbsWeightedPhaseTest W ε .positiveExponent
                  (fun x => φ (z.1, x)) y.2) (0, z.2)) =
            gibbsDensity U ε z.2 *
                (Real.exp (ham W z.2 / ε) * dT φ z) +
              gibbsDensity U ε z.2 * gibbsAdjointTestOperator .adjoint U γ ε
                (fun y => GibbsWeightedPhaseTest W ε .positiveExponent
                  (fun x => φ (z.1, x)) y.2) (0, z.2) := by ring
        _ = gibbsDensity U ε z.2 * (Real.exp (ham W z.2 / ε) * dT φ z) +
              gibbsDensity U ε z.2 * Real.exp (ham W z.2 / ε) *
                (phaseLebesgueAdjointFor .adjoint U γ ε (fun x => φ (z.1, x)) z.2 +
                  (φ (z.1, z.2) / ε) *
                    inner ℝ z.2.p (gradient W z.2.q - gradient U z.2.q)) := by
          rw [hphase.1]
          ring_nf
        _ = gibbsDensity U ε z.2 * Real.exp (ham W z.2 / ε) *
            (dT φ z + phaseLebesgueAdjointFor .adjoint U γ ε
                (fun x => φ (z.1, x)) z.2 +
              1 * (φ z / ε) *
                inner ℝ z.2.p (gradient W z.2.q - gradient U z.2.q)) := by
          ring_nf
    · rw [htimeNegative,
      weightedTestsEquivalenceParabolicOrdinaryOperatorSlice U γ ε .adjoint
        (GibbsWeightedTest W ε .negativeExponent φ) z,
      weightedTestsEquivalenceParabolicGibbsOperatorSliceUnweighted
        U γ ε .adjoint φ z]
      calc
        Real.exp (-ham W z.2 / ε) * dT φ z +
            phaseLebesgueAdjointFor .adjoint U γ ε
              (GibbsWeightedPhaseTest W ε .negativeExponent
                (fun x => φ (z.1, x))) z.2 =
          Real.exp (-ham W z.2 / ε) * dT φ z +
            Real.exp (-ham W z.2 / ε) *
              (gibbsAdjointTestOperator .adjoint U γ ε
                  (fun y => φ (z.1, y.2)) (0, z.2) -
                (φ (z.1, z.2) / ε) *
                  inner ℝ z.2.p (gradient W z.2.q - gradient U z.2.q)) := by
            rw [hphase.2]
            simp only [one_mul]
        _ = Real.exp (-ham W z.2 / ε) *
            (dT φ z + gibbsAdjointTestOperator .adjoint U γ ε
                (fun y => φ (z.1, y.2)) (0, z.2) -
              1 * (φ z / ε) *
                inner ℝ z.2.p (gradient W z.2.q - gradient U z.2.q)) := by
            rw [hφz]
            simp only [one_mul]
            ring

end GKEK.Internal.Cauchy

end
