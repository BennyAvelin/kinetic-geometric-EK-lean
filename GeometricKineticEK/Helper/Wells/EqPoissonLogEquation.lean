/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRule
public import GeometricKineticEK.Helper.Wells.EqPoissonLogEquation.LogExtension
public import GeometricKineticEK.Helper.Wells.EqPoissonLogEquation.MomentumChainRule
public import GeometricKineticEK.Helper.Wells.EqPoissonLogEquation.RepresentativeData
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessContinuity

/-! # Regularized logarithmic equation -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

set_option linter.style.haveILetI false

namespace GKEK.Internal.Wells

private theorem poissonLogContinuousNonneg {d : ℕ} (D : Set (GKEK.Phase d))
    (hD : IsOpen D) (w : GKEK.Phase d → ℝ) (hw : ContinuousOn w D)
    (hwn : ∀ᵐ x ∂(volume.restrict D), 0 ≤ w x) :
    ∀ x ∈ D, 0 ≤ w x := by
  intro x hx
  by_contra hnot
  have hxneg : w x < 0 := lt_of_not_ge hnot
  have hcontAt : ContinuousAt w x := hw.continuousAt (hD.mem_nhds hx)
  have hnegNhd : ∀ᶠ y in 𝓝 x, w y < 0 :=
    hcontAt.eventually (Iio_mem_nhds hxneg)
  obtain ⟨r₁, hr₁, hballNeg⟩ := Metric.mem_nhds_iff.mp hnegNhd
  obtain ⟨r₂, hr₂, hballD⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds hx)
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hballNeg' : Metric.ball x r ⊆ {y | w y < 0} := by
    intro y hy
    exact hballNeg (Metric.mem_ball.mpr (lt_of_lt_of_le
      (Metric.mem_ball.mp hy) (min_le_left _ _)))
  have hballD' : Metric.ball x r ⊆ D := by
    intro y hy
    exact hballD (Metric.mem_ball.mpr (lt_of_lt_of_le
      (Metric.mem_ball.mp hy) (min_le_right _ _)))
  have hnonnegBall : ∀ᵐ y ∂(volume.restrict (Metric.ball x r)), 0 ≤ w y :=
    hwn.filter_mono (ae_mono (Measure.restrict_mono_set volume hballD'))
  have hnegBall : ∀ᵐ y ∂(volume.restrict (Metric.ball x r)), w y < 0 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact hballNeg' hy
  have hfalse : ∀ᵐ y ∂(volume.restrict (Metric.ball x r)), False := by
    filter_upwards [hnonnegBall, hnegBall] with y hnonneg hneg
    exact (not_lt_of_ge hnonneg hneg)
  have hzero : (volume.restrict (Metric.ball x r)) Set.univ = 0 := by
    have hz := ae_iff.mp hfalse
    simpa using hz
  have hpos : 0 < (volume.restrict (Metric.ball x r)) Set.univ := by
    simpa [Measure.restrict_apply_univ] using Metric.measure_ball_pos volume x hr
  exact (ne_of_gt hpos) hzero

private theorem poissonLogWeakGradientCongr {d : ℕ} {D : Set (GKEK.Phase d)}
    {u v : GKEK.Phase d → ℝ} {G : GKEK.Phase d → GKEK.Pos d}
    (huv : u =ᵐ[volume.restrict D] v)
    (hG : GKEK.HasWeakMomentumGradientOn D u G) :
    GKEK.HasWeakMomentumGradientOn D v G := by
  refine ⟨hG.1, hG.2.1, ?_, hG.2.2.2.1, ?_⟩
  · intro K hK hKD
    have huvK : u =ᵐ[volume.restrict K] v :=
      huv.filter_mono (ae_mono (Measure.restrict_mono_set volume hKD))
    exact (memLp_congr_ae huvK).1 (hG.2.2.1 K hK hKD)
  · intro φ hφ hφD i
    have hpair : (fun x => v x * GKEK.phaseMomentumPartial φ i x) =ᵐ[
        volume.restrict D] fun x => u x * GKEK.phaseMomentumPartial φ i x := by
      filter_upwards [huv] with x hx
      rw [hx]
    calc
      ∫ x in D, v x * GKEK.phaseMomentumPartial φ i x ∂volume =
          ∫ x in D, u x * GKEK.phaseMomentumPartial φ i x ∂volume :=
        integral_congr_ae hpair
      _ = -∫ x in D, G x i * φ x ∂volume := hG.2.2.2.2 φ hφ hφD i

/-- **Equation (eq:poisson-log-equation)**. The nonnegative local Poisson solution has one
continuous representative, and each positive logarithmic regularization of that representative has
the local weak gradient and ordinary distributional equation stated in the. -/
theorem poisson_log_equation {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (D : Set (GKEK.Phase d)) (hD_open : IsOpen D)
    (T : GKEK.Phase d → ℝ) (hT : GKEK.IsLocalPoissonSolution D U γ ε T)
    (hT_nonneg : ∀ᵐ x ∂(volume.restrict D), 0 ≤ T x) :
    ∃ T' : GKEK.Phase d → ℝ,
      ContinuousOn T' D ∧
      (∀ᵐ x ∂(volume.restrict D), T' x = T x) ∧
      (∀ x ∈ D, 0 ≤ T' x) ∧
      ∀ δ : ℝ, 0 < δ →
        (∀ K, IsCompact K → K ⊆ D →
          Bornology.IsBounded ((fun x => Real.log (T' x + δ)) '' K)) ∧
        ∃ G : GKEK.Phase d → GKEK.Pos d,
          GKEK.HasWeakMomentumGradientOn D (fun x => Real.log (T' x + δ)) G ∧
          MeasureTheory.LocallyIntegrableOn
            (fun x => 1 / (T' x + δ) + γ * ε * ‖G x‖ ^ 2) D ∧
          GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε
            (fun x => Real.log (T' x + δ))
            (fun x => 1 / (T' x + δ) + γ * ε * ‖G x‖ ^ 2) := by
  obtain ⟨w, hw, hwt, _⟩ :=
    GKEK.Internal.Wells.poisson_flatness_continuity U hU_lip γ ε hγ hε D T hT
  obtain ⟨hW, hWbounded⟩ :=
    GKEK.Internal.Wells.poisson_log_representative_data
      U hU_lip γ ε hγ hε D T w hT hw hwt
  have hwn : ∀ᵐ x ∂(volume.restrict D), 0 ≤ w x := by
    filter_upwards [hwt, hT_nonneg] with x hrep hnonneg
    rw [hrep]
    exact hnonneg
  have hw_nonneg := poissonLogContinuousNonneg D hD_open w hw hwn
  rcases hW with ⟨⟨G₀, hG₀⟩, hWEq⟩
  have hUloc : LocallyLipschitzOn (GKEK.projQ D) U := by
    have hLipAll : LocallyLipschitzOn (Set.univ : Set (GKEK.Pos d)) U := by
      simpa [LocallyLipschitzOn, LocallyLipschitz] using hU_lip
    exact hLipAll.mono (Set.subset_univ _)
  have hsourceL2 : GKEK.LocallyMemLpOn volume D (fun _ : GKEK.Phase d => (1 : ℝ)) := by
    intro K hK hKD
    have hKfinite : volume K < (⊤ : ℝ≥0∞) := hK.measure_lt_top
    letI instPoissonLogFiniteCompactRestrict : IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa using hKfinite⟩
    exact memLp_const 1
  have hEq : ∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ D →
      GKEK.OrdinaryPhaseTestPairing .forward D U γ ε w φ =
        ∫ x in D, (1 : ℝ) * φ x ∂volume := by
    intro φ hφ hφD
    simpa [GKEK.OrdinaryPhaseTestPairing] using hWEq.2.2.2 φ hφ hφD
  have hG₀mem : GKEK.LocallyMemLpOn volume D G₀ := hG₀.2.2.2.1
  refine ⟨w, hw, hwt, hw_nonneg, ?_⟩
  intro δ hδ
  constructor
  · intro K hK hKD
    have hargcont : ContinuousOn (fun x => w x + δ) K :=
      (hw.mono hKD).add continuousOn_const
    have hargne : ∀ x ∈ K, w x + δ ≠ 0 := by
      intro x hx
      exact ne_of_gt (by linarith [hw_nonneg x (hKD hx)])
    have hlogcont : ContinuousOn (fun x => Real.log (w x + δ)) K :=
      Real.continuousOn_log.comp hargcont (by
        intro x hx
        simpa using hargne x hx)
    exact (hK.image_of_continuousOn hlogcont).isBounded
  · obtain ⟨β, hβ, hβb, hβdata⟩ :=
      GKEK.Internal.Wells.exists_regularized_log_extension δ hδ
    have hchain :=
      (GKEK.Internal.Cauchy.localChainRule U γ ε hγ hε .forward β hβ).2
        D hD_open hUloc w (fun _ => (1 : ℝ)) G₀ hWbounded
        hsourceL2 hG₀ hEq
    let ψ : GKEK.Phase d → ℝ := fun x => Real.log (w x + δ)
    let Gδ : GKEK.Phase d → GKEK.Pos d := fun x => deriv β (w x) • G₀ x
    let R₀ : GKEK.Phase d → ℝ := fun x =>
      deriv β (w x) * (1 : ℝ) - γ * ε * deriv (deriv β) (w x) * ‖G₀ x‖ ^ 2
    let S : GKEK.Phase d → ℝ := fun x =>
      1 / (w x + δ) + γ * ε * ‖Gδ x‖ ^ 2
    have hβwEq : (fun x => β (w x)) =ᵐ[volume.restrict D] ψ := by
      filter_upwards [ae_restrict_mem hD_open.measurableSet] with x hx
      exact (hβdata (w x) (hw_nonneg x hx)).1
    have hGβ := GKEK.Internal.Wells.poisson_momentum_gradient_comp
      D w G₀ hG₀ β (hβ.of_le (by norm_num)) hβb
    have hGψ : GKEK.HasWeakMomentumGradientOn D ψ Gδ :=
      poissonLogWeakGradientCongr hβwEq hGβ
    have hrenorm := GKEK.Internal.Cauchy.local_chain_renormalized_locallyIntegrable
      (μ := volume) (D := D) hD_open w (fun _ => (1 : ℝ)) G₀ hWbounded
      hsourceL2 hG₀mem β hβ
    have hR₀LI : LocallyIntegrableOn R₀ D volume := by
      convert hrenorm.2.1.sub (hrenorm.2.2.smul (γ * ε)) using 1
      ext x
      simp [R₀, smul_eq_mul, mul_assoc]
    have hR₀S : ∀ x ∈ D, R₀ x = S x := by
      intro x hx
      obtain ⟨hvalue, hderiv, hsecond⟩ := hβdata (w x) (hw_nonneg x hx)
      have hden : 0 < w x + δ := add_pos_of_nonneg_of_pos
        (hw_nonneg x hx) hδ
      have hinv : 0 < (w x + δ)⁻¹ := inv_pos.mpr hden
      have hnorm : ‖(w x + δ)⁻¹ • G₀ x‖ ^ 2 =
          ((w x + δ)⁻¹) ^ 2 * ‖G₀ x‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hinv]
        ring
      change deriv β (w x) * 1 - γ * ε * deriv (deriv β) (w x) * ‖G₀ x‖ ^ 2 =
        1 / (w x + δ) + γ * ε * ‖deriv β (w x) • G₀ x‖ ^ 2
      rw [hderiv, hsecond, hnorm]
      simp only [one_div]
      ring
    have hR₀Sae : R₀ =ᵐ[volume.restrict D] S := by
      filter_upwards [ae_restrict_mem hD_open.measurableSet] with x hx
      exact hR₀S x hx
    have hψLI : LocallyIntegrableOn ψ D volume :=
      LocallyIntegrableOn.congr hβwEq hrenorm.1
    have hSLI : LocallyIntegrableOn S D volume :=
      LocallyIntegrableOn.congr hR₀Sae hR₀LI
    have hpair : ∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ D →
        GKEK.OrdinaryPhaseTestPairing .forward D U γ ε ψ φ =
          ∫ x in D, S x * φ x ∂volume := by
      intro φ hφ hφD
      have hraw :
          ∫ x in D, β (w x) *
              (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume =
            ∫ x in D, R₀ x * φ x ∂volume := by
        simpa [GKEK.OrdinaryPhaseTestPairing, R₀] using hchain.1 φ hφ hφD
      change ∫ x in D, ψ x *
          (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume =
        ∫ x in D, S x * φ x ∂volume
      calc
        ∫ x in D, ψ x *
            (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume =
          ∫ x in D, β (w x) *
            (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume := by
              apply integral_congr_ae
              filter_upwards [ae_restrict_mem hD_open.measurableSet] with x hx
              have hvalue := (hβdata (w x) (hw_nonneg x hx)).1
              simpa [ψ] using congrArg
                (fun y : ℝ => y *
                  (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x)) hvalue.symm
        _ = ∫ x in D, R₀ x * φ x ∂volume := hraw
        _ = ∫ x in D, S x * φ x ∂volume := by
              apply integral_congr_ae
              filter_upwards [ae_restrict_mem hD_open.measurableSet] with x hx
              rw [hR₀S x hx]
    have hEqFinal : GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε ψ S :=
      ⟨hD_open, hψLI, hSLI, hpair⟩
    exact ⟨Gδ, hGψ, hSLI, hEqFinal⟩

end GKEK.Internal.Wells

end
