/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
public import GeometricKineticEK.Foundations.KineticOperator

/-!
# Transport bounded Lipschitz domain closures through momentum reflection
-/

@[expose] public noncomputable section

open Set Topology

namespace GKEK.Internal.Capacity

private def capacityMomentumReflectionLinIso (d : ℕ) :
    GKEK.Phase d ≃ₗᵢ[ℝ] GKEK.Phase d :=
  LinearIsometryEquiv.withLpProdCongr 2
    (LinearIsometryEquiv.refl ℝ (GKEK.Pos d)) (LinearIsometryEquiv.neg ℝ)

private theorem capacityMomentumReflectionLinIso_apply {d : ℕ} (x : GKEK.Phase d) :
    capacityMomentumReflectionLinIso d x = GKEK.momentumReflection x := by
  unfold capacityMomentumReflectionLinIso
  rw [LinearIsometryEquiv.withLpProdCongr_apply]
  rfl

private theorem capacityMomentumReflection_involutive {d : ℕ} (x : GKEK.Phase d) :
    GKEK.momentumReflection (GKEK.momentumReflection x) = x := by
  simp only [GKEK.momentumReflection, GKEK.Phase.mk, GKEK.Phase.q,
    GKEK.Phase.p, neg_neg]

/-- The closure property of reflected domains (the manuscript`, the manuscript`): momentum
reflection transports the closure of a bounded Lipschitz domain to another such closure. -/
theorem momentumReflectionDomainClosure {d : ℕ} (A : Set (GKEK.Phase d))
    (hA : IsBoundedLipschitzDomainClosure A) :
    IsBoundedLipschitzDomainClosure (GKEK.momentumReflection ⁻¹' A) := by
  obtain ⟨Ω, hΩ, hAcl⟩ := hA
  let R : GKEK.Phase d ≃ᵃⁱ[ℝ] GKEK.Phase d :=
    (capacityMomentumReflectionLinIso d).toAffineIsometryEquiv
  have hR (x : GKEK.Phase d) : R x = GKEK.momentumReflection x := by
    exact capacityMomentumReflectionLinIso_apply x
  have hRfun : (R : GKEK.Phase d → GKEK.Phase d) = GKEK.momentumReflection :=
    funext hR
  have hRinvol (x : GKEK.Phase d) : R (R x) = x := by
    rw [hR, hR]
    exact capacityMomentumReflection_involutive x
  have hPre : R ⁻¹' Ω = R '' Ω := by
    ext x
    constructor
    · intro hx
      exact ⟨R x, hx, hRinvol x⟩
    · rintro ⟨y, hy, rfl⟩
      simpa [hRinvol y] using hy
  have hReflectDomain : IsBoundedLipschitzDomain (R '' Ω) := by
    refine ⟨?_, hΩ.2.1.image R R.toHomeomorph.continuous.continuousOn,
      hΩ.2.2.image R⟩
    exact R.isometry.lipschitzWith.isBounded_image hΩ.1
  have hClosure : R ⁻¹' closure Ω = closure (R ⁻¹' Ω) := by
    simpa only [AffineIsometryEquiv.coe_toHomeomorph] using
      R.toHomeomorph.preimage_closure Ω
  refine ⟨R '' Ω, hReflectDomain, ?_⟩
  rw [hAcl, ← hRfun, hClosure, hPre]

end GKEK.Internal.Capacity

end
