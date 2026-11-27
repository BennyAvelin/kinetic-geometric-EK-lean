/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import GeometricKineticEK.Foundations.WeakSolutions

/-! # Source uniqueness for the zero extension

The open-domain weak equation determines its locally integrable source almost everywhere
when the solution vanishes on the domain.
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

namespace GKEK.Internal.Cusp

/-- A step in the proof of equation (sh:eq:positive-flux); source uniqueness for the zero extension.
-/
theorem cuspPositiveFluxSourceAeZero {d : ℕ} (U : Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (D : Set (Phase d)) (u Q : Phase d → ℝ)
    (hsource : WeakNegativeGeneratorEquationOn .forward D U γ ε u (-Q))
    (hu : ∀ x, x ∈ D → u x = 0) : ∀ᵐ x ∂(volume.restrict D), Q x = 0 := by
  have _hsourceGuards : LocallyLipschitz U ∧ 0 < γ ∧ 0 < ε := ⟨hUlip, hγ, hε⟩
  have hpair : ∀ (φ : Phase d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ D → ∫ x, φ x • (-Q x) ∂volume = 0 := by
    intro φ hφ hφc hφD
    have hleft : ∫ x in D,
        u x * (-phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume = 0 := by
      have hzero : (fun x => u x * (-phaseLebesgueAdjointFor .forward U γ ε φ x)) =ᵐ[
          volume.restrict D] 0 := by
        filter_upwards [ae_restrict_mem hsource.1.measurableSet] with x hx
        simp [hu x hx]
      calc
        ∫ x in D, u x * (-phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume
            = ∫ x, (0 : ℝ) ∂(volume.restrict D) := integral_congr_ae hzero
        _ = 0 := by simp
    have heq := hsource.2.2.2 φ ⟨hφ, hφc⟩ hφD
    have hset : ∫ x in D, (-Q x) * φ x ∂volume = 0 := by
      calc
        ∫ x in D, (-Q x) * φ x ∂volume =
            ∫ x in D, u x * (-phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume := heq.symm
        _ = 0 := hleft
    have hoff : ∀ x, x ∉ D → φ x • (-Q x) = 0 := by
      intro x hxD
      have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hx => hxD (hφD hx))
      simp [hφx]
    calc
      ∫ x, φ x • (-Q x) ∂volume = ∫ x in D, φ x • (-Q x) ∂volume :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hoff).symm
      _ = ∫ x in D, (-Q x) * φ x ∂volume := by
        congr 1
        funext x
        simp [smul_eq_mul, mul_comm]
      _ = 0 := hset
  have hminus : ∀ᵐ x ∂volume, x ∈ D → -Q x = 0 :=
    hsource.1.ae_eq_zero_of_integral_contDiff_smul_eq_zero hsource.2.2.1 hpair
  rw [ae_restrict_iff' hsource.1.measurableSet]
  filter_upwards [hminus] with x hx
  intro hxD
  exact neg_eq_zero.mp (hx hxD)

end GKEK.Internal.Cusp

end
