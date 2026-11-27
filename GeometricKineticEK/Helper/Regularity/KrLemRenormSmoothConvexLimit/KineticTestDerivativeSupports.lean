/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.KineticOperator
public import GeometricKineticEK.Helper.Wells.EqThermalRescaled.TestDerivatives

/-!
# Support of kinetic test derivatives

The smooth convex limit step in the proof of the renormalization lemma, supporting the test step. It
uses the frozen thermal derivative result. -/

@[expose] public section

open Set
open scoped ContDiff

namespace GKEK.Internal.Regularity

/-- **The smooth convex limit step in the proof of the renormalization lemma** (supporting
derivative statement). The kinetic transport and momentum gradient of a smooth test are continuous
and supported in the test's topological support. -/
theorem kinetic_test_derivative_supports {d : ℕ} {φ : ℝ × GKEK.Phase d → ℝ}
    (hφ : ContDiff ℝ ∞ φ) :
    (Continuous (GKEK.kineticTransport φ) ∧
      tsupport (GKEK.kineticTransport φ) ⊆ tsupport φ) ∧
    (Continuous (GKEK.gradP φ) ∧ tsupport (GKEK.gradP φ) ⊆ tsupport φ) := by
  have hderivs := GKEK.Internal.Wells.thermal_test_derivatives φ hφ
  rcases hderivs with ⟨⟨hdt, hdt_support⟩, ⟨_hgradQ, hgradQ_support⟩,
    ⟨hgradP, hgradP_support⟩, _⟩
  have hkinetic_continuous : Continuous (GKEK.kineticTransport φ) := by
    change Continuous (fun z => GKEK.dT φ z + inner ℝ z.2.p (GKEK.gradQ φ z))
    have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
      change Continuous (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        WithLp.snd z.2)
      exact (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
    exact hdt.continuous.add
      (continuous_inner.comp (hp.prodMk _hgradQ.continuous))
  have hkinetic_zero : ∀ z, z ∉ tsupport φ → GKEK.kineticTransport φ z = 0 := by
    intro z hz
    have hdt_zero : GKEK.dT φ z = 0 := by
      by_contra hne
      exact hz (hdt_support (subset_tsupport _ (Function.mem_support.2 hne)))
    have hgradQ_zero : GKEK.gradQ φ z = 0 := by
      by_contra hne
      exact hz (hgradQ_support (subset_tsupport _ (Function.mem_support.2 hne)))
    simp [GKEK.kineticTransport, hdt_zero, hgradQ_zero]
  have hkinetic_support : tsupport (GKEK.kineticTransport φ) ⊆ tsupport φ := by
    change closure (Function.support (GKEK.kineticTransport φ)) ⊆ tsupport φ
    apply closure_minimal
    · intro z hz
      by_contra hzt
      have hzero := hkinetic_zero z hzt
      have hne : GKEK.kineticTransport φ z ≠ 0 := by
        simpa [Function.mem_support] using hz
      exact hne hzero
    · exact isClosed_tsupport (f := φ)
  exact ⟨⟨hkinetic_continuous, hkinetic_support⟩,
    ⟨hgradP.continuous, hgradP_support⟩⟩

end GKEK.Internal.Regularity

end
