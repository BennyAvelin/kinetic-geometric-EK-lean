/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleMollifiedChain.LocalTimeTest

/-!
# Time test with the mollified local chain-rule cutoff
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Convolution Pointwise Distributions Laplacian

namespace GKEK.Internal.Cauchy

private theorem localChainCutoffMollifyTimeIntegrable {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (I : Set ℝ) (D : Set (Phase d))
    (u : ℝ × Phase d → ℝ)
    (hu : LocallyIntegrableOn u (I ×ˢ D) (volume.prod volume))
    (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) (hcc : HasCompactSupport c)
    (hcI : tsupport c ⊆ I) (x : Phase d)
    (hx : Metric.closedBall x δ.1 ⊆ D) :
    Integrable (fun t => c t * spacetimePhaseMollify φ δ u t x) volume := by
  let k : Phase d → ℝ := phaseMollifier φ δ
  let κ : Phase d → ℝ := fun y => k (x - y)
  let K : Set (ℝ × Phase d) := tsupport c ×ˢ Metric.closedBall x δ.1
  let b : ℝ × Phase d → ℝ := fun z => c z.1 * κ z.2
  have hKernel := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hk : ContDiff ℝ ∞ k := hKernel.1.1
  have hκ : ContDiff ℝ ∞ κ := hk.comp (by fun_prop)
  have hκSupport : tsupport κ ⊆ Metric.closedBall x δ.1 := by
    change closure (Function.support κ) ⊆ Metric.closedBall x δ.1
    apply closure_minimal
    · intro y hy
      have hyKernel : x - y ∈ Function.support k := by
        simpa [κ] using hy
      have hysupport : x - y ∈ tsupport k := subset_tsupport k hyKernel
      have hyball := hKernel.2.1 hysupport
      have hnorm : ‖x - y‖ ≤ δ.1 := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hyball
      rw [Metric.mem_closedBall, dist_eq_norm]
      simpa [norm_sub_rev] using hnorm
    · exact Metric.isClosed_closedBall
  have hK : IsCompact K := hcc.prod (isCompact_closedBall x δ.1)
  have hKS : K ⊆ I ×ˢ D := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    exact ⟨hcI ht, hx hy⟩
  have hbcont : Continuous b := by
    dsimp [b, κ]
    exact (hc.continuous.comp continuous_fst).mul
      ((hk.continuous.comp (continuous_const.sub continuous_snd)))
  have hbsupp : Function.support b ⊆ K := by
    intro z hz
    have hprod : c z.1 * κ z.2 ≠ 0 := by
      simpa [Function.mem_support, b] using hz
    have hct : c z.1 ≠ 0 := fun hzero => hprod (by simp [hzero])
    have hκy : κ z.2 ≠ 0 := fun hzero => hprod (by simp [hzero])
    exact ⟨subset_tsupport c (Function.mem_support.mpr hct),
      hκSupport (subset_tsupport κ (Function.mem_support.mpr hκy))⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hbcont.continuousOn
  have hbsm : StronglyMeasurable b := hbcont.stronglyMeasurable
  have hprodInt : Integrable (fun z => u z * b z) (volume.prod volume) := by
    simpa [b] using integrable_bilinear_of_compact_test
      (volume.prod volume) (I ×ˢ D) u hu (ContinuousLinearMap.mul ℝ ℝ)
      b hbsm K hK hKS hbsupp C (fun z hz => hC z hz)
  have hslice := hprodInt.integral_prod_left
  have hsliceEq (t : ℝ) :
      (∫ y, u (t, y) * b (t, y) ∂volume) =
        c t * spacetimePhaseMollify φ δ u t x := by
    calc
      _ = ∫ y, c t * (u (t, y) * κ y) ∂volume := by
        congr 1
        ext y
        simp [b, κ]
        ring
      _ = c t * ∫ y, u (t, y) * κ y ∂volume := integral_const_mul _ _
      _ = _ := by simp [spacetimePhaseMollify, phaseMollify, κ, k]
  exact hslice.congr (Filter.Eventually.of_forall hsliceEq)

/-- The mollified chain step in the proof of Lemma (ca:lem:local-chain-rule); the cutoff product
preserves the mollified time identity for every compactly supported smooth time test. -/
theorem localChainCutoffMollifiedTimeTest {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (direction : GKEK.KineticOperatorDirection)
    (I : Set ℝ) (D : Set (Phase d)) (hI : IsOpen I) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (GKEK.projQ D) U)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (u s : ℝ × Phase d → ℝ)
    (hu : LocallyIntegrableOn u (I ×ˢ D) (volume.prod volume))
    (hs : LocallyIntegrableOn s (I ×ˢ D) (volume.prod volume))
    (hEq : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ I ×ˢ D →
      GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε u ψ =
        ∫ z in I ×ˢ D, s z * ψ z ∂(volume.prod volume))
    (α : ℝ → ℝ) (χ : Phase d → ℝ)
    (hα : ContDiff ℝ ∞ α) (hαI : tsupport α ⊆ I)
    (hχD : tsupport χ ⊆ phaseδInterior D δ.1)
    (A B : ℝ × Phase d → ℝ)
    (hRaw : ∀ᵐ t ∂volume, ∀ x,
      A (t, x) = α t * χ x * spacetimePhaseMollify φ δ u t x ∧
      B (t, x) = χ x * (deriv α t * spacetimePhaseMollify φ δ u t x +
        α t * (spacetimePhaseMollify φ δ s t x +
          ∫ y, u (t, y) * GKEK.phaseLebesgueAdjointFor direction U γ ε
            (fun y₀ => phaseMollifier φ δ (x - y₀)) y ∂volume))) :
    ∀ x (θ : ℝ → ℝ), ContDiff ℝ ∞ θ → HasCompactSupport θ →
      (∫ t, -(deriv θ t * A (t, x)) ∂volume) =
        ∫ t, θ t * B (t, x) ∂volume := by
  intro x θ hθ hθc
  by_cases hχ : χ x = 0
  · have hzeroA : (fun t => -(deriv θ t * A (t, x))) =ᵐ[volume] fun _ => 0 := by
      filter_upwards [hRaw] with t ht
      rw [ht x |>.1, hχ]
      simp
    have hzeroB : (fun t => θ t * B (t, x)) =ᵐ[volume] fun _ => 0 := by
      filter_upwards [hRaw] with t ht
      rw [ht x |>.2, hχ]
      simp
    rw [integral_congr_ae hzeroA, integral_congr_ae hzeroB]
  · have hxInterior : x ∈ phaseδInterior D δ.1 := by
      apply hχD
      exact subset_tsupport χ (Function.mem_support.mpr hχ)
    have hx : Metric.closedBall x δ.1 ⊆ D := hxInterior
    let c₁ : ℝ → ℝ := fun t => deriv θ t * α t
    let c₂ : ℝ → ℝ := fun t => θ t * deriv α t
    let F : ℝ → ℝ := fun t => spacetimePhaseMollify φ δ u t x
    let P : ℝ → ℝ := fun t => spacetimePhaseMollify φ δ s t x +
      ∫ y, u (t,y) * GKEK.phaseLebesgueAdjointFor direction U γ ε
        (fun y₀ => phaseMollifier φ δ (x - y₀)) y ∂volume
    have hθderiv : ContDiff ℝ ∞ (deriv θ) := (contDiff_infty_iff_deriv.mp hθ).2
    have hαderiv : ContDiff ℝ ∞ (deriv α) := (contDiff_infty_iff_deriv.mp hα).2
    have hc₁ : ContDiff ℝ ∞ c₁ := by
      dsimp [c₁]
      exact hθderiv.mul hα
    have hc₂ : ContDiff ℝ ∞ c₂ := by
      dsimp [c₂]
      exact hθ.mul hαderiv
    have hc₁support : tsupport c₁ ⊆ tsupport θ := by
      change tsupport (fun t => deriv θ t * α t) ⊆ tsupport θ
      exact tsupport_mul_subset_left.trans tsupport_deriv_subset
    have hc₂support : tsupport c₂ ⊆ tsupport θ := by
      change tsupport (fun t => θ t * deriv α t) ⊆ tsupport θ
      exact tsupport_mul_subset_left
    have hc₁c : HasCompactSupport c₁ :=
      HasCompactSupport.of_support_subset_isCompact hθc
        (subset_tsupport c₁ |>.trans hc₁support)
    have hc₂c : HasCompactSupport c₂ :=
      HasCompactSupport.of_support_subset_isCompact hθc
        (subset_tsupport c₂ |>.trans hc₂support)
    have hc₁I : tsupport c₁ ⊆ I := by
      change tsupport (fun t => deriv θ t * α t) ⊆ I
      exact tsupport_mul_subset_right.trans hαI
    have hc₂I : tsupport c₂ ⊆ I := by
      change tsupport (fun t => θ t * deriv α t) ⊆ I
      exact tsupport_mul_subset_right.trans tsupport_deriv_subset |>.trans hαI
    have hF₁ : Integrable (fun t => c₁ t * F t) volume :=
      localChainCutoffMollifyTimeIntegrable φ hφ δ I D u hu
        c₁ hc₁ hc₁c hc₁I x hx
    have hF₂ : Integrable (fun t => c₂ t * F t) volume :=
      localChainCutoffMollifyTimeIntegrable φ hφ δ I D u hu
        c₂ hc₂ hc₂c hc₂I x hx
    have hταc : HasCompactSupport (fun t => θ t * α t) := hθc.mul_right
    have hταI : tsupport (fun t => θ t * α t) ⊆ I :=
      tsupport_mul_subset_right.trans hαI
    have hτα := localChainMollifiedScalarTimeTest U γ ε hγ hε direction I D hI hD
      hUloc φ hφ δ u s hu hs hEq x hxInterior (fun t => θ t * α t)
      (hθ.mul hα) hταc hταI
    have hταInt : Integrable (fun t => θ t * α t * P t) volume := by
      simpa [P] using hτα.2
    have hderiv (t : ℝ) :
        deriv (fun t => θ t * α t) t =
          deriv θ t * α t + θ t * deriv α t := by
      exact (((hθ.differentiable (by simp) t).hasDerivAt).mul
        ((hα.differentiable (by simp) t).hasDerivAt)).deriv
    have hparts :
        (∫ t, -(c₁ t * F t) ∂volume) + (∫ t, -(c₂ t * F t) ∂volume) =
          ∫ t, θ t * α t * P t ∂volume := by
      have hleft : (∫ t, -(deriv (fun t => θ t * α t) t * F t) ∂volume) =
          (∫ t, -(c₁ t * F t) ∂volume) +
            (∫ t, -(c₂ t * F t) ∂volume) := by
        calc
          _ = ∫ t, (-(c₁ t * F t) + -(c₂ t * F t)) ∂volume := by
            apply integral_congr_ae
            filter_upwards [] with t
            rw [hderiv t]
            simp [c₁, c₂]
            ring
          _ = _ := integral_add hF₁.neg hF₂.neg
      calc
        _ = ∫ t, -(deriv (fun t => θ t * α t) t * F t) ∂volume := hleft.symm
        _ = ∫ t, θ t * α t * P t ∂volume := by simpa [F, P] using hτα.1
    have hparts' :
        (∫ t, -(c₁ t * F t) ∂volume) =
          (∫ t, c₂ t * F t ∂volume) + ∫ t, θ t * α t * P t ∂volume := by
      have hneg₂ : (∫ t, -(c₂ t * F t) ∂volume) =
          -(∫ t, c₂ t * F t ∂volume) := by rw [integral_neg]
      rw [hneg₂] at hparts
      linarith
    have hraw : ∀ᵐ t ∂volume,
        A (t, x) = α t * χ x * F t ∧
          B (t, x) = χ x * (deriv α t * F t + α t * P t) := by
      filter_upwards [hRaw] with t ht
      simpa [F, P] using ht x
    have hLeftCongr :
        (fun t => -(deriv θ t * A (t, x))) =ᵐ[volume]
          fun t => χ x * (-(c₁ t * F t)) := by
      filter_upwards [hraw] with t ht
      rw [ht.1]
      simp only [c₁]
      ring
    have hRightCongr :
        (fun t => θ t * B (t, x)) =ᵐ[volume]
          fun t => χ x * (c₂ t * F t + θ t * α t * P t) := by
      filter_upwards [hraw] with t ht
      rw [ht.2]
      simp only [c₂]
      ring
    calc
      (∫ t, -(deriv θ t * A (t, x)) ∂volume) =
          χ x * ∫ t, -(c₁ t * F t) ∂volume := by
        rw [integral_congr_ae hLeftCongr]
        rw [integral_const_mul]
      _ = χ x * ((∫ t, c₂ t * F t ∂volume) +
            ∫ t, θ t * α t * P t ∂volume) := by rw [hparts']
      _ = ∫ t, θ t * B (t, x) ∂volume := by
        rw [integral_congr_ae hRightCongr, integral_const_mul,
          ← integral_add hF₂ hταInt]

end GKEK.Internal.Cauchy

end
