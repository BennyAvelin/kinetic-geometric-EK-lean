/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Phase_mk
public import GeometricKineticEK.Frozen.Defs.Phase_p
public import GeometricKineticEK.Frozen.Defs.Phase_q
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution.CompactForceBound

import TauCeti.Analysis.Calculus.Gradient

/-! # Integrability of compactly supported Poisson flux fields -/

@[expose] public section

set_option linter.style.haveILetI false

open MeasureTheory Set

namespace GKEK.Internal.Wells

private theorem poissonCompactFluxFields_phaseMk_norm_le {d : ℕ}
    (q p : GKEK.Pos d) :
    ‖GKEK.Phase.mk q p‖ ≤ ‖q‖ + ‖p‖ := by
  have hsplit : GKEK.Phase.mk q p = GKEK.Phase.mk q 0 + GKEK.Phase.mk 0 p := by
    apply WithLp.ofLp_injective 2
    simp [GKEK.Phase.mk, WithLp.ofLp_add]
  rw [hsplit]
  calc
    ‖GKEK.Phase.mk q 0 + GKEK.Phase.mk 0 p‖ ≤
        ‖GKEK.Phase.mk q 0‖ + ‖GKEK.Phase.mk 0 p‖ := norm_add_le _ _
    _ = ‖q‖ + ‖p‖ := by
      simp [GKEK.Phase.mk, WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]

/-- The weighted log test step in the proof of Theorem (thm:poisson-flatness); the compact flux
fields are integrable. -/
theorem poisson_compact_flux_fields_integrable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K)
    (ψ : GKEK.Phase d → ℝ)
    (hψ_meas : AEStronglyMeasurable ψ (volume.restrict K))
    (hψ_bound : Bornology.IsBounded (ψ '' K))
    (G : GKEK.Phase d → GKEK.Pos d)
    (hG : MemLp G 2 (volume.restrict K)) :
    IntegrableOn (fun x => GKEK.Phase.mk 0 (G x)) K volume ∧
      IntegrableOn (fun x => ψ x • GKEK.Phase.mk x.p (-gradient U x.q)) K volume := by
  letI instWellsPoissonCompactFluxFieldsFiniteMeasure :
      IsFiniteMeasure (volume.restrict K) := by
        refine ⟨?_⟩
        rw [Measure.restrict_apply_univ]
        exact hK.measure_lt_top
  constructor
  · let e : GKEK.Phase d ≃L[ℝ] (GKEK.Pos d × GKEK.Pos d) :=
      WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
    let phaseInr : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
      e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))
    have hphaseInr : (fun x => GKEK.Phase.mk 0 (G x)) = phaseInr ∘ G := by
      funext x
      simp [phaseInr, e, GKEK.Phase.mk]
    change Integrable (fun x => GKEK.Phase.mk 0 (G x)) (volume.restrict K)
    rw [hphaseInr]
    exact phaseInr.integrable_comp (hG.integrable (by norm_num))
  · obtain ⟨Bψ, hBψ⟩ := hψ_bound.exists_norm_le
    let Cψ : ℝ := max Bψ 0
    have hψ_bound_K (x : GKEK.Phase d) (hx : x ∈ K) : ‖ψ x‖ ≤ Cψ := by
      calc
        ‖ψ x‖ ≤ Bψ := hBψ (ψ x) ⟨x, hx, rfl⟩
        _ ≤ Cψ := le_max_left _ _
    have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
    have hp : Continuous (fun x : GKEK.Phase d => x.p) :=
      WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
    obtain ⟨Bp, hBp⟩ := (hK.image hp).isBounded.exists_norm_le
    let Cp : ℝ := max Bp 0
    have hp_bound_K (x : GKEK.Phase d) (hx : x ∈ K) : ‖x.p‖ ≤ Cp := by
      calc
        ‖x.p‖ ≤ Bp := hBp (x.p) ⟨x, hx, rfl⟩
        _ ≤ Cp := le_max_left _ _
    let Kq : Set (GKEK.Pos d) := GKEK.Phase.q '' K
    have hKq : IsCompact Kq := by
      exact hK.image hq
    obtain ⟨Cgrad, hCgrad⟩ :=
      GKEK.Internal.Cauchy.exists_norm_gradient_le_on_compact U Set.univ Kq
        isOpen_univ hKq (Set.subset_univ _) (locallyLipschitzOn_univ.mpr hU_lip)
    have hgrad_bound_K (x : GKEK.Phase d) (hx : x ∈ K) :
        ‖gradient U x.q‖ ≤ Cgrad := by
      exact hCgrad x.q ⟨x, hx, rfl⟩
    have hfield_bound_K (x : GKEK.Phase d) (hx : x ∈ K) :
        ‖GKEK.Phase.mk x.p (-gradient U x.q)‖ ≤ Cp + Cgrad := by
      calc
        ‖GKEK.Phase.mk x.p (-gradient U x.q)‖ ≤
            ‖x.p‖ + ‖gradient U x.q‖ := by
          simpa only [norm_neg] using
            poissonCompactFluxFields_phaseMk_norm_le x.p (-gradient U x.q)
        _ ≤ Cp + Cgrad := add_le_add (hp_bound_K x hx) (hgrad_bound_K x hx)
    have hgradMeas : Measurable (fun x : GKEK.Phase d => gradient U x.q) :=
      TauCeti.measurable_gradient U |>.comp hq.measurable
    let e : GKEK.Phase d ≃L[ℝ] (GKEK.Pos d × GKEK.Pos d) :=
      WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
    have hp_smul_meas : AEStronglyMeasurable (fun x : GKEK.Phase d => ψ x • x.p)
        (volume.restrict K) := hψ_meas.smul (hp.aestronglyMeasurable.restrict)
    have hforce_smul_meas : AEStronglyMeasurable
        (fun x : GKEK.Phase d => ψ x • -gradient U x.q) (volume.restrict K) :=
      hψ_meas.smul (hgradMeas.neg.aestronglyMeasurable.restrict)
    have hpair_meas : AEStronglyMeasurable
        (fun x : GKEK.Phase d => (ψ x • x.p, ψ x • -gradient U x.q))
        (volume.restrict K) := hp_smul_meas.prodMk hforce_smul_meas
    have hprod_eq :
        (fun x : GKEK.Phase d => ψ x • GKEK.Phase.mk x.p (-gradient U x.q)) =
          fun x => e.symm (ψ x • x.p, ψ x • -gradient U x.q) := by
      funext x
      apply e.injective
      simp [e, GKEK.Phase.mk]
    have hprod_meas : AEStronglyMeasurable
        (fun x : GKEK.Phase d => ψ x • GKEK.Phase.mk x.p (-gradient U x.q))
        (volume.restrict K) := by
      rw [hprod_eq]
      exact e.symm.continuous.comp_aestronglyMeasurable hpair_meas
    have hprod_mem : MemLp
        (fun x : GKEK.Phase d => ψ x • GKEK.Phase.mk x.p (-gradient U x.q))
        1 (volume.restrict K) := by
      apply MemLp.of_bound hprod_meas (Cψ * (Cp + Cgrad))
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      rw [norm_smul]
      exact mul_le_mul (hψ_bound_K x hx) (hfield_bound_K x hx)
        (norm_nonneg _) (by positivity)
    exact memLp_one_iff_integrable.mp hprod_mem

end GKEK.Internal.Wells

end
