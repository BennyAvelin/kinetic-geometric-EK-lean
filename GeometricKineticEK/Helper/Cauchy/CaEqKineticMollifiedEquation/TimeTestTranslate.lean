/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

/-!
# Time translation of parabolic tests
-/

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace GKEK.Internal.Cauchy

/-- A step in the proof of equation (ca:eq:kinetic-mollified-equation): translating a smooth compact
time--phase test preserves its test class, moves its support into the claimed earlier-time cylinder,
and commutes with the time and phase derivatives. -/
theorem parabolicTest_timeTranslate {d : ℕ}
    (I J : Set ℝ) (D : Set (Phase d)) (a : ℝ)
    (haI : ∀ t ∈ J, t - a ∈ I)
    (ψ : ℝ × Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ J ×ˢ D) :
    let ψa : ℝ × Phase d → ℝ := fun z => ψ (z.1 + a, z.2)
    GKEK.IsSmoothCompactTimePhaseTest ψa ∧ tsupport ψa ⊆ I ×ˢ D ∧
      ∀ t : ℝ, ∀ x : Phase d,
        GKEK.dT ψa (t, x) = GKEK.dT ψ (t + a, x) ∧
        GKEK.gradQ ψa (t, x) = GKEK.gradQ ψ (t + a, x) ∧
        GKEK.gradP ψa (t, x) = GKEK.gradP ψ (t + a, x) ∧
        GKEK.lapP ψa (t, x) = GKEK.lapP ψ (t + a, x) := by
  let ψa : ℝ × Phase d → ℝ := fun z => ψ (z.1 + a, z.2)
  let τ : (ℝ × Phase d) ≃ₜ (ℝ × Phase d) := Homeomorph.addRight (a, (0 : Phase d))
  have hτ_apply (z : ℝ × Phase d) : τ z = (z.1 + a, z.2) := by
    change z + (a, (0 : Phase d)) = _
    apply Prod.ext <;> simp
  have hψaFun : ψa = ψ ∘ τ := by
    funext z
    simp only [ψa, Function.comp_apply, hτ_apply]
  rcases hψ with ⟨hψsmooth, hψcompact⟩
  have hτsmooth : ContDiff ℝ ∞ (τ : (ℝ × Phase d) → (ℝ × Phase d)) := by
    change ContDiff ℝ ∞ (fun z : ℝ × Phase d => z + (a, (0 : Phase d)))
    fun_prop
  have hψaSmooth : ContDiff ℝ ∞ ψa := by
    rw [hψaFun]
    exact hψsmooth.comp hτsmooth
  have hψaCompact : HasCompactSupport ψa := by
    rw [hψaFun]
    exact hψcompact.comp_homeomorph τ
  have hψaSupport : tsupport ψa ⊆ I ×ˢ D := by
    rw [hψaFun, tsupport_comp_eq_preimage]
    intro z hz
    have hz' : τ z ∈ tsupport ψ := by
      simpa using hz
    rcases hψD hz' with ⟨ht, hx⟩
    refine ⟨?_, ?_⟩
    · simpa only [add_sub_cancel_right] using haI (z.1 + a) ht
    · simpa only [hτ_apply] using hx
  change GKEK.IsSmoothCompactTimePhaseTest ψa ∧ tsupport ψa ⊆ I ×ˢ D ∧ _
  refine ⟨⟨hψaSmooth, hψaCompact⟩, hψaSupport, ?_⟩
  intro t x
  constructor
  · change deriv (fun s : ℝ => ψ (s + a, x)) t =
      deriv (fun s : ℝ => ψ (s, x)) (t + a)
    exact deriv_comp_add_const (fun s => ψ (s, x)) a t
  · simp only [GKEK.gradQ, GKEK.gradP, GKEK.lapP]
    trivial

end GKEK.Internal.Cauchy

end
