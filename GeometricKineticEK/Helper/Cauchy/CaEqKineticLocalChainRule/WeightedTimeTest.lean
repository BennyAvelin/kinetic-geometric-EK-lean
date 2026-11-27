/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

/-! # Scalar time testing of the weighted local chain equation -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cauchy

/-- A step in the proof of equation (ca:eq:kinetic-local-chain-rule): testing the weighted
space-time identity by `θ(t)χ(x)` gives the scalar weak time identity. -/
theorem kineticLocalChainRuleWeightedTimeTest {d : ℕ}
    (U : Pos d → ℝ) (γ ε T : ℝ) (_hγ : 0 < γ) (_hε : 0 < ε)
    (_hLip : LocallyLipschitz U) [IsFiniteMeasure (GKEK.gibbs U ε)]
    (w R : ℝ × Phase d → ℝ) (χ : Phase d → ℝ)
    (hχ : GKEK.IsPhaseTest χ)
    (hE : Integrable (fun z => χ z.2 * w z)
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hA : Integrable
      (fun z => w z * GKEK.adjOp U γ ε (fun y => χ y.2) (0, z.2))
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hR : Integrable (fun z => R z * χ z.2)
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hTensor : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → ∀ t x,
      -GKEK.dT (fun z : ℝ × Phase d => θ z.1 * χ z.2) (t, x) -
          GKEK.gibbsAdjointTestOperator .forward U γ ε
            (fun z : ℝ × Phase d => θ z.1 * χ z.2) (t, x) =
        -(deriv θ t * χ x) - θ t *
          GKEK.adjOp U γ ε (fun z => χ z.2) (0, x))
    (hDist : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ →
      tsupport ψ ⊆ Ioo 0 T ×ˢ (Set.univ : Set (Phase d)) →
      GKEK.GibbsWeightedParabolicTestPairing .forward
          (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) U γ ε w ψ =
        ∫ z in Ioo 0 T ×ˢ (Set.univ : Set (Phase d)),
          R z * ψ z ∂(volume.prod (GKEK.gibbs U ε))) :
    ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo 0 T →
      (∫ t in Ioo 0 T,
        -(deriv θ t * ∫ x, χ x * w (t, x) ∂GKEK.gibbs U ε) ∂volume) =
      ∫ t in Ioo 0 T,
        θ t * ((∫ x, R (t, x) * χ x ∂GKEK.gibbs U ε) +
          (∫ x, w (t, x) *
            GKEK.adjOp U γ ε (fun y => χ y.2) (0, x) ∂GKEK.gibbs U ε)) ∂volume := by
  classical
  intro θ hθ hθc hθI
  let ν : Measure (Phase d) := GKEK.gibbs U ε
  let μT : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ : Measure (ℝ × Phase d) := volume.prod ν
  let μA : Measure (ℝ × Phase d) := μT.prod ν
  let A : Set (ℝ × Phase d) := Ioo 0 T ×ˢ (Set.univ : Set (Phase d))
  let ψ : ℝ × Phase d → ℝ := fun z => θ z.1 * χ z.2
  let E : ℝ × Phase d → ℝ := fun z => χ z.2 * w z
  let F : ℝ × Phase d → ℝ := fun z =>
    w z * GKEK.adjOp U γ ε (fun y => χ y.2) (0, z.2)
  let H : ℝ × Phase d → ℝ := fun z => R z * χ z.2
  have hμEq : μA = μ.restrict A := by
    simpa [μA, μ, μT, ν, A] using
      (Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := ν) (s := Ioo 0 T))
  have hψcd : ContDiff ℝ ∞ ψ := by
    dsimp [ψ]
    exact (hθ.comp contDiff_fst).mul (hχ.1.comp contDiff_snd)
  have hψsupport : Function.support ψ ⊆ tsupport θ ×ˢ tsupport χ := by
    intro z hz
    have hzts : z ∈ tsupport ψ := subset_tsupport ψ hz
    constructor
    · have hleft : z ∈ tsupport (fun y : ℝ × Phase d => θ y.1) := by
        simpa [ψ] using tsupport_mul_subset_left hzts
      exact tsupport_comp_subset_preimage θ continuous_fst hleft
    · have hright : z ∈ tsupport (fun y : ℝ × Phase d => χ y.2) := by
        simpa [ψ] using tsupport_mul_subset_right hzts
      exact tsupport_comp_subset_preimage χ continuous_snd hright
  have hψc : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (hθc.prod hχ.2) hψsupport
  have hψ : GKEK.IsSmoothCompactTimePhaseTest ψ := ⟨hψcd, hψc⟩
  have hψA : tsupport ψ ⊆ A := by
    intro z hz
    have hzleft : z ∈ tsupport (fun y : ℝ × Phase d => θ y.1) := by
      exact tsupport_mul_subset_left hz
    have hzpre : z ∈ Prod.fst ⁻¹' tsupport θ :=
      tsupport_comp_subset_preimage θ continuous_fst hzleft
    exact ⟨hθI hzpre, Set.mem_univ _⟩
  obtain ⟨Cθ, hCθ⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  obtain ⟨Cθ', hCθ'⟩ :=
    (hθ.continuous_deriv (by norm_num)).bounded_above_of_compact_support hθc.deriv
  have hθmeas : AEStronglyMeasurable (fun z : ℝ × Phase d => θ z.1) μA :=
    (hθ.continuous.comp continuous_fst).aestronglyMeasurable
  have hθderivMeas : AEStronglyMeasurable
      (fun z : ℝ × Phase d => deriv θ z.1) μA := by
    exact (hθ.continuous_deriv (by norm_num)).comp continuous_fst |>.aestronglyMeasurable
  have hθbound : ∀ᵐ z ∂μA, ‖θ z.1‖ ≤ Cθ :=
    Filter.Eventually.of_forall fun z => hCθ z.1
  have hθ'bound : ∀ᵐ z ∂μA, ‖deriv θ z.1‖ ≤ Cθ' :=
    Filter.Eventually.of_forall fun z => hCθ' z.1
  have hEθ : Integrable (fun z => deriv θ z.1 * E z) μA := by
    simpa [E, mul_comm, mul_left_comm, mul_assoc] using
      hE.bdd_mul hθderivMeas hθ'bound
  have hFθ : Integrable (fun z => θ z.1 * F z) μA := by
    simpa [F, mul_comm, mul_left_comm, mul_assoc] using hA.bdd_mul hθmeas hθbound
  have hHθ : Integrable (fun z => θ z.1 * H z) μA := by
    simpa [H, mul_comm, mul_left_comm, mul_assoc] using hR.bdd_mul hθmeas hθbound
  have hPair :
      (∫ z in A, w z * (-GKEK.dT ψ z -
        GKEK.gibbsAdjointTestOperator .forward U γ ε ψ z) ∂μ) =
      ∫ z, (-(deriv θ z.1 * E z) - θ z.1 * F z) ∂μA := by
    calc
      _ = ∫ z, w z * (-GKEK.dT ψ z -
          GKEK.gibbsAdjointTestOperator .forward U γ ε ψ z) ∂μA := by
        rw [← hμEq]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with z
        have hz := hTensor θ hθ z.1 z.2
        calc
          w z * (-GKEK.dT ψ z -
              GKEK.gibbsAdjointTestOperator .forward U γ ε ψ z) =
              w z * (-(deriv θ z.1 * χ z.2) -
                θ z.1 * GKEK.adjOp U γ ε (fun y => χ y.2) (0, z.2)) := by
                  rw [hz]
          _ = -(deriv θ z.1 * E z) - θ z.1 * F z := by
                simp [E, F]
                ring
  have hSource :
      (∫ z in A, R z * ψ z ∂μ) = ∫ z, θ z.1 * H z ∂μA := by
    calc
      _ = ∫ z, R z * ψ z ∂μA := by
        rw [← hμEq]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with z
        dsimp [ψ, H]
        ring
  have hdist := hDist ψ hψ hψA
  change (∫ z in A, w z * (-GKEK.dT ψ z -
      GKEK.gibbsAdjointTestOperator .forward U γ ε ψ z) ∂μ) =
    ∫ z in A, R z * ψ z ∂μ at hdist
  have hCombined :
      (∫ z, (-(deriv θ z.1 * E z) - θ z.1 * F z) ∂μA) =
        ∫ z, θ z.1 * H z ∂μA := by
    calc
      _ = ∫ z in A, w z * (-GKEK.dT ψ z -
            GKEK.gibbsAdjointTestOperator .forward U γ ε ψ z) ∂μ := hPair.symm
      _ = ∫ z in A, R z * ψ z ∂μ := hdist
      _ = ∫ z, θ z.1 * H z ∂μA := hSource
  have hEprod :
      (∫ z, deriv θ z.1 * E z ∂μA) =
        ∫ t in Ioo 0 T, deriv θ t * (∫ x, χ x * w (t, x) ∂ν) ∂volume := by
    calc
      _ = ∫ t, ∫ x, deriv θ t * E (t, x) ∂ν ∂μT := integral_prod _ hEθ
      _ = _ := by
        simp [μT, E, integral_const_mul]
  have hFprod :
      (∫ z, θ z.1 * F z ∂μA) =
        ∫ t in Ioo 0 T, θ t *
          (∫ x, w (t, x) * GKEK.adjOp U γ ε
            (fun y => χ y.2) (0, x) ∂ν) ∂volume := by
    calc
      _ = ∫ t, ∫ x, θ t * F (t, x) ∂ν ∂μT := integral_prod _ hFθ
      _ = _ := by
        simp [μT, F, integral_const_mul]
  have hHprod :
      (∫ z, θ z.1 * H z ∂μA) =
        ∫ t in Ioo 0 T, θ t * (∫ x, R (t, x) * χ x ∂ν) ∂volume := by
    calc
      _ = ∫ t, ∫ x, θ t * H (t, x) ∂ν ∂μT := integral_prod _ hHθ
      _ = _ := by
        simp [μT, H, integral_const_mul]
  have hScalar :
      (∫ z, -(deriv θ z.1 * E z) ∂μA) =
        (∫ z, θ z.1 * H z ∂μA) + (∫ z, θ z.1 * F z ∂μA) := by
    have hsplit := integral_sub hEθ.neg hFθ
    have hsplit' :
        (∫ z, (-(deriv θ z.1 * E z) - θ z.1 * F z) ∂μA) =
          (∫ z, -(deriv θ z.1 * E z) ∂μA) -
            (∫ z, θ z.1 * F z ∂μA) := by
      simpa using hsplit
    rw [hsplit'] at hCombined
    linarith
  have hHtime : Integrable
      (fun t => θ t * (∫ x, R (t, x) * χ x ∂ν)) μT := by
    simpa [H, μT, integral_const_mul] using hHθ.integral_prod_left
  have hFtime : Integrable
      (fun t => θ t * (∫ x, w (t, x) *
        GKEK.adjOp U γ ε (fun y => χ y.2) (0, x) ∂ν)) μT := by
    simpa [F, μT, integral_const_mul] using hFθ.integral_prod_left
  calc
    (∫ t in Ioo 0 T,
      -(deriv θ t * ∫ x, χ x * w (t, x) ∂ν) ∂volume) =
        ∫ z, -(deriv θ z.1 * E z) ∂μA := by
          calc
            _ = -(∫ t in Ioo 0 T,
                deriv θ t * ∫ x, χ x * w (t, x) ∂ν ∂volume) := by
                  rw [integral_neg]
            _ = -(∫ z, deriv θ z.1 * E z ∂μA) := by
                  exact congrArg (fun x : ℝ => -x) hEprod.symm
            _ = _ := by rw [integral_neg]
    _ = (∫ z, θ z.1 * H z ∂μA) +
        (∫ z, θ z.1 * F z ∂μA) := hScalar
    _ = ∫ t in Ioo 0 T,
          θ t * ((∫ x, R (t, x) * χ x ∂ν) +
            (∫ x, w (t, x) * GKEK.adjOp U γ ε
              (fun y => χ y.2) (0, x) ∂ν)) ∂volume := by
          rw [hHprod, hFprod, ← integral_add hHtime hFtime]
          congr 1
          funext t
          ring
end GKEK.Internal.Cauchy

end
