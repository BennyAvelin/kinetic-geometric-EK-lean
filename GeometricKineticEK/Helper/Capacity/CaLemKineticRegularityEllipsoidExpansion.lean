/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.tiltedEllipsoid

/-! # Exact expansion of the tilted-ellipsoid defining function at a boundary point

The ellipsoid expansion step in the proof of Lemma (ca:lem:kinetic-regularity). -/

@[expose] public noncomputable section

open scoped RealInnerProductSpace

namespace GKEK.Internal.Capacity

section Helpers

variable {d : ℕ}

/-- Pure inner-product identity behind the expansion: for vectors `a`, `b`, `η`, `δ` and a real
`θ`, `‖a + δ‖² + ‖b + ℓη + θδ‖²` expands into the displayed terms, where `b` plays the role of
`p̂ = p + θ q̂` and the base value is `‖a‖² + ‖b‖²`. -/
private theorem eeExpand (a b η δ : GKEK.Pos d) (θ ℓ : ℝ) :
    ‖a + δ‖ ^ 2 + ‖b + ℓ • η + θ • δ‖ ^ 2 - (‖a‖ ^ 2 + ‖b‖ ^ 2) =
      2 * ℓ * inner ℝ b η + 2 * inner ℝ (a + θ • b) δ + ℓ ^ 2 * ‖η‖ ^ 2 +
        2 * θ * ℓ * inner ℝ η δ + (1 + θ ^ 2) * ‖δ‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  rw [real_inner_comm b η, real_inner_comm b δ, real_inner_comm η δ, real_inner_comm a δ]
  ring

end Helpers

set_option linter.unusedVariables false in
/-- Exact expansion of the tilted-ellipsoid defining function at a boundary point (the ellipsoid
expansion step in the proof of Lemma (ca:lem:kinetic-regularity)). With
`Θ(q, p) = |q - qᵢ|² + |p + θ(q - qᵢ)|² - r²`, `q̂ = qz - qᵢ`, `p̂ = pz + θ q̂` and
`δq = ℓ²σ pz - ℓ³ξ`, the identity
`Θ(qz + δq, pz + ℓη) = 2ℓ⟨p̂, η⟩ + 2⟨q̂ + θ p̂, δq⟩ + ℓ²|η|² + 2θℓ⟨η, δq⟩ + (1 + θ²)|δq|²` holds
whenever `Θ(qz, pz) = 0`.

The identity is purely algebraic, so the source hypotheses (`dpos`, `hθ`, `hr`, `hℓ`, `hσ`, `hδq`)
and the unused point `pᵢ` are not needed by the proof; they are kept to match the target
statement exactly. -/
theorem kineticRegularityEllipsoidExpansion {d : ℕ} (dpos : 1 ≤ d) (qᵢ pᵢ qz pz ξ η : GKEK.Pos d)
    (θ r ℓ σ : ℝ) (hθ : 0 < θ) (hr : 0 < r) (hℓ : 0 < ℓ) (hσ : 0 ≤ σ)
    (hboundary : ‖qz - qᵢ‖ ^ 2 + ‖pz + θ • (qz - qᵢ)‖ ^ 2 = r ^ 2) (δq : GKEK.Pos d)
    (hδq : δq = (ℓ ^ 2 * σ) • pz - ℓ ^ 3 • ξ) :
    let qhat := qz - qᵢ
    let phat := pz + θ • qhat
    ‖qz + δq - qᵢ‖ ^ 2 + ‖pz + ℓ • η + θ • (qz + δq - qᵢ)‖ ^ 2 - r ^ 2 =
      2 * ℓ * inner ℝ phat η + 2 * inner ℝ (qhat + θ • phat) δq + ℓ ^ 2 * ‖η‖ ^ 2 +
        2 * θ * ℓ * inner ℝ η δq + (1 + θ ^ 2) * ‖δq‖ ^ 2 := by
  intro qhat phat
  have h := eeExpand qhat phat η δq θ ℓ
  have hq : qz + δq - qᵢ = qhat + δq := by simp only [qhat]; abel
  have hp : pz + ℓ • η + θ • (qz + δq - qᵢ) = phat + ℓ • η + θ • δq := by
    rw [hq]; simp only [phat, smul_add]; abel
  rw [hp, hq, ← hboundary]
  exact h

end GKEK.Internal.Capacity

end
