/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqThermalRescaled.TestDerivatives
public import GeometricKineticEK.Helper.Wells.EqThermalRescaled.TransportChain
public import GeometricKineticEK.Helper.Wells.EqThermalRescaled.MomentumChain
public import GeometricKineticEK.Helper.Wells.EqThermalRescaled.CompactSubstitution
public import GeometricKineticEK.Foundations.KineticOperator
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Analysis.Calculus.Gradient

/-!
# Distribution pairing under thermal rescaling
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff

namespace GKEK.Internal.Wells

private theorem thermalDistributionPairing_gradientBound {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU : LocallyLipschitz U) (K : Set (GKEK.Pos d))
    (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖gradient U x‖ ≤ C := by
  classical
  have hcover : ∀ i : K, ∃ c : ℝ≥0, ∃ V : Set (GKEK.Pos d), IsOpen V ∧
      i.1 ∈ V ∧ LipschitzOnWith c U V := by
    intro i
    obtain ⟨c, t, ht, hLip⟩ := hU i.1
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ht
    exact ⟨c, Metric.ball i.1 r, Metric.isOpen_ball, Metric.mem_ball_self hr,
      hLip.mono hball⟩
  choose c V hVopen hxV hLip using hcover
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hVopen (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  let C : ℝ := ∑ i ∈ s, (c i).val
  refine ⟨C, ?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ => (c i).2
  · intro x hx
    have hxcover : x ∈ ⋃ y ∈ s, V y := hs hx
    simp only [mem_iUnion, mem_iUnion] at hxcover
    obtain ⟨y, hy, hxy⟩ := hxcover
    have hgrad : ‖gradient U x‖ ≤ (c y : ℝ) := by
      rw [TauCeti.norm_gradient_eq_norm_fderiv]
      exact norm_fderiv_le_of_lipschitzOn ℝ ((hVopen y).mem_nhds hxy) (hLip y)
    have hle : (c y : ℝ) ≤ C := by
      dsimp [C]
      exact Finset.single_le_sum (fun z hz => (c z).2) hy
    exact hgrad.trans hle

private theorem thermalDistributionPairing_innerBound {d : ℕ}
    (x y : GKEK.Pos d) (Cx Cy : ℝ) (hCy : 0 ≤ Cy)
    (hx : ‖x‖ ≤ Cx) (hy : ‖y‖ ≤ Cy) :
    ‖inner ℝ x y‖ ≤ Cx * Cy := by
  rw [Real.norm_eq_abs]
  calc
    |inner ℝ x y| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
    _ ≤ ‖x‖ * Cy := mul_le_mul_of_nonneg_left hy (norm_nonneg x)
    _ ≤ Cx * Cy := mul_le_mul_of_nonneg_right hx hCy

private theorem thermalDistributionPairing_operatorMemLp {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU : LocallyLipschitz U) (γ ε : ℝ)
    (direction : GKEK.KineticOperatorDirection) (ψ : ℝ × GKEK.Phase d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (K : Set (ℝ × GKEK.Phase d)) (hK : IsCompact K) :
    MemLp (fun y => -GKEK.dT ψ y -
      GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ y)
      ⊤ (volume.restrict K) := by
  classical
  let qproj : ℝ × GKEK.Phase d → GKEK.Pos d := fun y => y.2.q
  let pproj : ℝ × GKEK.Phase d → GKEK.Pos d := fun y => y.2.p
  have hqproj : Continuous qproj := by
    change Continuous (fun y : ℝ × GKEK.Phase d =>
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) y.2).1)
    fun_prop
  have hpproj : Continuous pproj := by
    change Continuous (fun y : ℝ × GKEK.Phase d =>
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d) y.2).2)
    fun_prop
  let Kq := qproj '' K
  have hKq : IsCompact Kq := hK.image hqproj
  obtain ⟨Cforce, hCforce, hforce⟩ :=
    thermalDistributionPairing_gradientBound U hU Kq hKq
  have hderivs := thermal_test_derivatives ψ hψ
  obtain ⟨Cp0, hp0⟩ := hK.exists_bound_of_continuousOn hpproj.continuousOn
  let Cp : ℝ := max Cp0 0
  have hCp : 0 ≤ Cp := le_max_right _ _
  have hpBound : ∀ y ∈ K, ‖pproj y‖ ≤ Cp := by
    intro y hy
    exact (hp0 y hy).trans (le_max_left _ _)
  have hforceBound : ∀ y ∈ K, ‖gradient U (qproj y)‖ ≤ Cforce := by
    intro y hy
    exact hforce (qproj y) ⟨y, hy, rfl⟩
  obtain ⟨Cdt0, hdt0⟩ := hK.exists_bound_of_continuousOn
    hderivs.1.1.continuous.continuousOn
  obtain ⟨Cq0, hq0⟩ := hK.exists_bound_of_continuousOn
    hderivs.2.1.1.continuous.continuousOn
  obtain ⟨Cgp0, hgp0⟩ := hK.exists_bound_of_continuousOn
    hderivs.2.2.1.1.continuous.continuousOn
  obtain ⟨Cψ0, hψ0⟩ := hK.exists_bound_of_continuousOn hψ.continuous.continuousOn
  obtain ⟨Clap0, hlap0⟩ := hK.exists_bound_of_continuousOn
    hderivs.2.2.2.1.continuousOn
  let Cdt : ℝ := max Cdt0 0
  let Cq : ℝ := max Cq0 0
  let Cgp : ℝ := max Cgp0 0
  let Cψ : ℝ := max Cψ0 0
  let Clap : ℝ := max Clap0 0
  have hCdt : 0 ≤ Cdt := le_max_right _ _
  have hCq : 0 ≤ Cq := le_max_right _ _
  have hCgp : 0 ≤ Cgp := le_max_right _ _
  have hCψ : 0 ≤ Cψ := le_max_right _ _
  have hClap : 0 ≤ Clap := le_max_right _ _
  have hdtBound : ∀ y ∈ K, ‖GKEK.dT ψ y‖ ≤ Cdt := by
    intro y hy
    exact (hdt0 y hy).trans (le_max_left _ _)
  have hqBound : ∀ y ∈ K, ‖GKEK.gradQ ψ y‖ ≤ Cq := by
    intro y hy
    exact (hq0 y hy).trans (le_max_left _ _)
  have hgpBound : ∀ y ∈ K, ‖GKEK.gradP ψ y‖ ≤ Cgp := by
    intro y hy
    exact (hgp0 y hy).trans (le_max_left _ _)
  have hψBound : ∀ y ∈ K, ‖ψ y‖ ≤ Cψ := by
    intro y hy
    exact (hψ0 y hy).trans (le_max_left _ _)
  have hlapBound : ∀ y ∈ K, ‖GKEK.lapP ψ y‖ ≤ Clap := by
    intro y hy
    exact (hlap0 y hy).trans (le_max_left _ _)
  let C : ℝ := Cdt + Cp * Cq + (Cforce + |γ| * Cp) * Cgp +
    |γ| * (d : ℝ) * Cψ + |γ| * |ε| * Clap
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hbound : ∀ y ∈ K,
      ‖-GKEK.dT ψ y -
        GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ y‖ ≤ C := by
    intro y hy
    have hp := hpBound y hy
    have hq := hqBound y hy
    have hgp := hgpBound y hy
    have hforce' := hforceBound y hy
    have hdt := hdtBound y hy
    have hψ' := hψBound y hy
    have hlap := hlapBound y hy
    have hinnerpq := thermalDistributionPairing_innerBound (pproj y)
      (GKEK.gradQ ψ y) Cp Cq hCq hp hq
    have hinnerforce (s : ℝ) :
        ‖inner ℝ (gradient U (qproj y) + s • pproj y) (GKEK.gradP ψ y)‖ ≤
          (Cforce + |s| * Cp) * Cgp := by
      have hv : ‖gradient U (qproj y) + s • pproj y‖ ≤
            Cforce + |s| * Cp := by
          calc
            ‖gradient U (qproj y) + s • pproj y‖ ≤
                ‖gradient U (qproj y)‖ + ‖s • pproj y‖ := norm_add_le _ _
            _ ≤ Cforce + |s| * Cp := by
              rw [norm_smul, Real.norm_eq_abs]
              exact add_le_add hforce' (mul_le_mul_of_nonneg_left hp (abs_nonneg s))
      exact thermalDistributionPairing_innerBound _ _ _ _ hCgp hv hgp
    have hscalarDim :
        ‖γ * (d : ℝ) * ψ y‖ ≤ |γ| * (d : ℝ) * Cψ := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (show 0 ≤ (d : ℝ) by positivity)]
      gcongr
      simpa [Real.norm_eq_abs] using hψ'
    have hscalarLap :
        ‖γ * ε * GKEK.lapP ψ y‖ ≤ |γ| * |ε| * Clap := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      gcongr
      simpa [Real.norm_eq_abs] using hlap
    have hforward :
        ‖-GKEK.dT ψ y -
          GKEK.spacetimeLebesgueAdjointFor .forward U γ ε ψ y‖ ≤ C := by
      change ‖-GKEK.dT ψ y -
          (-inner ℝ (pproj y) (GKEK.gradQ ψ y) +
            inner ℝ (gradient U (qproj y) + γ • pproj y) (GKEK.gradP ψ y) +
            γ * (d : ℝ) * ψ y + γ * ε * GKEK.lapP ψ y)‖ ≤ C
      have hterms :
          ‖-inner ℝ (pproj y) (GKEK.gradQ ψ y) +
            inner ℝ (gradient U (qproj y) + γ • pproj y) (GKEK.gradP ψ y) +
            γ * (d : ℝ) * ψ y + γ * ε * GKEK.lapP ψ y‖ ≤
          Cp * Cq + (Cforce + |γ| * Cp) * Cgp +
            |γ| * (d : ℝ) * Cψ + |γ| * |ε| * Clap := by
        have htri :
            ‖-inner ℝ (pproj y) (GKEK.gradQ ψ y) +
              inner ℝ (gradient U (qproj y) + γ • pproj y) (GKEK.gradP ψ y) +
              γ * (d : ℝ) * ψ y + γ * ε * GKEK.lapP ψ y‖ ≤
            ‖inner ℝ (pproj y) (GKEK.gradQ ψ y)‖ +
              ‖inner ℝ (gradient U (qproj y) + γ • pproj y) (GKEK.gradP ψ y)‖ +
              ‖γ * (d : ℝ) * ψ y‖ + ‖γ * ε * GKEK.lapP ψ y‖ := by
          calc
            _ ≤ ‖-inner ℝ (pproj y) (GKEK.gradQ ψ y) +
                  inner ℝ (gradient U (qproj y) + γ • pproj y) (GKEK.gradP ψ y) +
                  γ * (d : ℝ) * ψ y‖ + ‖γ * ε * GKEK.lapP ψ y‖ := norm_add_le _ _
            _ ≤ (‖-inner ℝ (pproj y) (GKEK.gradQ ψ y) +
                  inner ℝ (gradient U (qproj y) + γ • pproj y) (GKEK.gradP ψ y)‖ +
                  ‖γ * (d : ℝ) * ψ y‖) + ‖γ * ε * GKEK.lapP ψ y‖ := by
              gcongr
              exact norm_add_le _ _
            _ ≤ (‖inner ℝ (pproj y) (GKEK.gradQ ψ y)‖ +
                  ‖inner ℝ (gradient U (qproj y) + γ • pproj y) (GKEK.gradP ψ y)‖ +
                  ‖γ * (d : ℝ) * ψ y‖) + ‖γ * ε * GKEK.lapP ψ y‖ := by
              gcongr
              simpa [norm_neg] using norm_add_le
                (-(inner ℝ (pproj y) (GKEK.gradQ ψ y)))
                (inner ℝ (gradient U (qproj y) + γ • pproj y) (GKEK.gradP ψ y))
        calc
          _ ≤ ‖inner ℝ (pproj y) (GKEK.gradQ ψ y)‖ +
              ‖inner ℝ (gradient U (qproj y) + γ • pproj y) (GKEK.gradP ψ y)‖ +
              ‖γ * (d : ℝ) * ψ y‖ + ‖γ * ε * GKEK.lapP ψ y‖ := by
            exact htri
          _ ≤ Cp * Cq + (Cforce + |γ| * Cp) * Cgp +
              |γ| * (d : ℝ) * Cψ + |γ| * |ε| * Clap := by
            nlinarith [hinnerpq, hinnerforce γ, hscalarDim, hscalarLap]
      calc
        _ ≤ ‖GKEK.dT ψ y‖ +
          ‖-inner ℝ (pproj y) (GKEK.gradQ ψ y) +
            inner ℝ (gradient U (qproj y) + γ • pproj y) (GKEK.gradP ψ y) +
            γ * (d : ℝ) * ψ y + γ * ε * GKEK.lapP ψ y‖ := by
          simpa [norm_neg] using norm_sub_le (-GKEK.dT ψ y)
            (-inner ℝ (pproj y) (GKEK.gradQ ψ y) +
              inner ℝ (gradient U (qproj y) + γ • pproj y) (GKEK.gradP ψ y) +
              γ * (d : ℝ) * ψ y + γ * ε * GKEK.lapP ψ y)
        _ ≤ C := by
          nlinarith [add_le_add hdt hterms]
    have hadjoint :
        ‖-GKEK.dT ψ y -
          GKEK.spacetimeLebesgueAdjointFor .adjoint U γ ε ψ y‖ ≤ C := by
      change ‖-GKEK.dT ψ y -
          (inner ℝ (pproj y) (GKEK.gradQ ψ y) -
            inner ℝ (gradient U (qproj y) - γ • pproj y) (GKEK.gradP ψ y) +
            γ * (d : ℝ) * ψ y + γ * ε * GKEK.lapP ψ y)‖ ≤ C
      have hterms :
          ‖inner ℝ (pproj y) (GKEK.gradQ ψ y) -
            inner ℝ (gradient U (qproj y) - γ • pproj y) (GKEK.gradP ψ y) +
            γ * (d : ℝ) * ψ y + γ * ε * GKEK.lapP ψ y‖ ≤
          Cp * Cq + (Cforce + |γ| * Cp) * Cgp +
            |γ| * (d : ℝ) * Cψ + |γ| * |ε| * Clap := by
        have htri :
            ‖inner ℝ (pproj y) (GKEK.gradQ ψ y) -
              inner ℝ (gradient U (qproj y) - γ • pproj y) (GKEK.gradP ψ y) +
              γ * (d : ℝ) * ψ y + γ * ε * GKEK.lapP ψ y‖ ≤
            ‖inner ℝ (pproj y) (GKEK.gradQ ψ y)‖ +
              ‖inner ℝ (gradient U (qproj y) - γ • pproj y) (GKEK.gradP ψ y)‖ +
              ‖γ * (d : ℝ) * ψ y‖ + ‖γ * ε * GKEK.lapP ψ y‖ := by
          calc
            _ ≤ ‖inner ℝ (pproj y) (GKEK.gradQ ψ y) -
                  inner ℝ (gradient U (qproj y) - γ • pproj y) (GKEK.gradP ψ y) +
                  γ * (d : ℝ) * ψ y‖ + ‖γ * ε * GKEK.lapP ψ y‖ := norm_add_le _ _
            _ ≤ (‖inner ℝ (pproj y) (GKEK.gradQ ψ y) -
                  inner ℝ (gradient U (qproj y) - γ • pproj y) (GKEK.gradP ψ y)‖ +
                  ‖γ * (d : ℝ) * ψ y‖) + ‖γ * ε * GKEK.lapP ψ y‖ := by
              gcongr
              exact norm_add_le _ _
            _ ≤ (‖inner ℝ (pproj y) (GKEK.gradQ ψ y)‖ +
                  ‖inner ℝ (gradient U (qproj y) - γ • pproj y) (GKEK.gradP ψ y)‖ +
                  ‖γ * (d : ℝ) * ψ y‖) + ‖γ * ε * GKEK.lapP ψ y‖ := by
              gcongr
              exact norm_sub_le (inner ℝ (pproj y) (GKEK.gradQ ψ y))
                (inner ℝ (gradient U (qproj y) - γ • pproj y) (GKEK.gradP ψ y))
        calc
          _ ≤ ‖inner ℝ (pproj y) (GKEK.gradQ ψ y)‖ +
              ‖inner ℝ (gradient U (qproj y) - γ • pproj y) (GKEK.gradP ψ y)‖ +
              ‖γ * (d : ℝ) * ψ y‖ + ‖γ * ε * GKEK.lapP ψ y‖ := by
            exact htri
          _ ≤ Cp * Cq + (Cforce + |γ| * Cp) * Cgp +
              |γ| * (d : ℝ) * Cψ + |γ| * |ε| * Clap := by
            have hinnerforceAdj :
                ‖inner ℝ (gradient U (qproj y) - γ • pproj y) (GKEK.gradP ψ y)‖ ≤
                  (Cforce + |γ| * Cp) * Cgp := by
              simpa [sub_eq_add_neg, smul_neg, abs_neg] using hinnerforce (-γ)
            nlinarith [hinnerpq, hinnerforceAdj, hscalarDim, hscalarLap]
      calc
        _ ≤ ‖GKEK.dT ψ y‖ +
          ‖inner ℝ (pproj y) (GKEK.gradQ ψ y) -
            inner ℝ (gradient U (qproj y) - γ • pproj y) (GKEK.gradP ψ y) +
            γ * (d : ℝ) * ψ y + γ * ε * GKEK.lapP ψ y‖ := by
          simpa [norm_neg] using norm_sub_le (-GKEK.dT ψ y)
            (inner ℝ (pproj y) (GKEK.gradQ ψ y) -
              inner ℝ (gradient U (qproj y) - γ • pproj y) (GKEK.gradP ψ y) +
              γ * (d : ℝ) * ψ y + γ * ε * GKEK.lapP ψ y)
        _ ≤ C := by
          nlinarith [add_le_add hdt hterms]
    cases direction with
    | forward => simpa using hforward
    | adjoint => simpa using hadjoint
  have hmeas : Measurable (fun y => -GKEK.dT ψ y -
      GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ y) := by
    have hq : Measurable qproj := hqproj.measurable
    have hp : Measurable pproj := hpproj.measurable
    have hforceMeas : Measurable (fun y => gradient U (qproj y)) :=
      (TauCeti.measurable_gradient U).comp hq
    have hqDirect : Measurable (fun y : ℝ × GKEK.Phase d => y.2.q) := by
      simpa [qproj] using hq
    have hpDirect : Measurable (fun y : ℝ × GKEK.Phase d => y.2.p) := by
      simpa [pproj] using hp
    have hforceDirect : Measurable (fun y : ℝ × GKEK.Phase d => gradient U y.2.q) := by
      simpa [qproj] using hforceMeas
    have hψMeas : Measurable ψ := hψ.continuous.measurable
    have hderivs := thermal_test_derivatives ψ hψ
    have hdt : Measurable (GKEK.dT ψ) := hderivs.1.1.continuous.measurable
    have hgradQ : Measurable (GKEK.gradQ ψ) := hderivs.2.1.1.continuous.measurable
    have hgradP : Measurable (GKEK.gradP ψ) := hderivs.2.2.1.1.continuous.measurable
    have hlap : Measurable (GKEK.lapP ψ) := hderivs.2.2.2.1.measurable
    cases direction <;> simp only [GKEK.spacetimeLebesgueAdjointFor] <;> fun_prop
  have hstrong : AEStronglyMeasurable
      (fun y => -GKEK.dT ψ y -
        GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ y)
      (volume.restrict K) := hmeas.aestronglyMeasurable
  have hboundAE : ∀ᵐ y ∂(volume.restrict K),
      ‖-GKEK.dT ψ y -
        GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ y‖ ≤ C := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    exact hbound y hy
  exact MeasureTheory.memLp_top_of_bound hstrong C hboundAE

private theorem thermalDistributionPairing_operatorIdentity {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (x₀ : GKEK.Phase d)
    (direction : GKEK.KineticOperatorDirection) (σ ε : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hdir : (direction = .forward ∧ σ = -1) ∨
      (direction = .adjoint ∧ σ = 1))
    (hε : 0 < ε) (hε_le : ε ≤ 1)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (z : ℝ × GKEK.Phase d) :
    let Φ := GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le
    let ψ : ℝ × GKEK.Phase d → ℝ := fun y => φ (Φ.symm y)
    let B : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
      σ • gradient U (Φ z).2.q - γ • (Φ z).2.p
    ε * (-GKEK.dT ψ (Φ z) -
      GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ (Φ z)) =
      -GKEK.kineticTransport φ z +
        (inner ℝ (B z) (GKEK.gradP φ z) - (γ * ε) * (d : ℝ) * φ z) -
        γ * GKEK.lapP φ z := by
  dsimp only
  let Φ := GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le
  let ψ : ℝ × GKEK.Phase d → ℝ := fun y => φ (Φ.symm y)
  let B : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    σ • gradient U (Φ z).2.q - γ • (Φ z).2.p
  have hψΦ : ψ (Φ z) = φ z := by simp [ψ]
  have ht := thermal_rescaled_test_transport x₀ σ ε hσ hε hε_le φ hφ z
  have ht' : ε * (GKEK.dT ψ (Φ z) + σ * inner ℝ (Φ z).2.p
      (GKEK.gradQ ψ (Φ z))) = GKEK.kineticTransport φ z := by
    simpa [Φ, ψ] using ht
  have hm := thermal_rescaled_test_momentum x₀ σ ε hσ hε hε_le φ hφ z
  have hm' : GKEK.gradP ψ (Φ z) = ε⁻¹ • GKEK.gradP φ z ∧
      GKEK.lapP ψ (Φ z) = (ε⁻¹) ^ 2 * GKEK.lapP φ z := by
    simpa [Φ, ψ] using hm
  rcases hdir with ⟨rfl, hsign⟩ | ⟨rfl, hsign⟩
  · subst σ
    change ε * (-GKEK.dT ψ (Φ z) -
        GKEK.spacetimeLebesgueAdjointFor .forward U γ ε ψ (Φ z)) =
      -GKEK.kineticTransport φ z +
        (inner ℝ (B z) (GKEK.gradP φ z) - (γ * ε) * (d : ℝ) * φ z) -
        γ * GKEK.lapP φ z
    have hB : inner ℝ (B z) (GKEK.gradP φ z) =
        -inner ℝ (gradient U (Φ z).2.q) (GKEK.gradP φ z) -
          γ * inner ℝ (Φ z).2.p (GKEK.gradP φ z) := by
      simp [B, real_inner_smul_left, inner_sub_left]
    simp only [GKEK.spacetimeLebesgueAdjointFor]
    rw [hm'.1, hm'.2, hψΦ]
    rw [hB]
    rw [real_inner_smul_right]
    simp only [inner_add_left, real_inner_smul_left]
    field_simp [hε.ne']
    linear_combination -ht'
  · subst σ
    change ε * (-GKEK.dT ψ (Φ z) -
        GKEK.spacetimeLebesgueAdjointFor .adjoint U γ ε ψ (Φ z)) =
      -GKEK.kineticTransport φ z +
        (inner ℝ (B z) (GKEK.gradP φ z) - (γ * ε) * (d : ℝ) * φ z) -
        γ * GKEK.lapP φ z
    have hB : inner ℝ (B z) (GKEK.gradP φ z) =
        inner ℝ (gradient U (Φ z).2.q) (GKEK.gradP φ z) -
          γ * inner ℝ (Φ z).2.p (GKEK.gradP φ z) := by
      simp [B, real_inner_smul_left, inner_sub_left]
    simp only [GKEK.spacetimeLebesgueAdjointFor]
    rw [hm'.1, hm'.2, hψΦ]
    rw [hB]
    rw [real_inner_smul_right]
    simp only [inner_sub_left, real_inner_smul_left]
    field_simp [hε.ne']
    linear_combination -ht'

/-- A step in the proof of equation (eq:thermal-rescaled). The ordinary distribution pairing
transforms under the thermal change of variables, including its source term and Jacobian factor. -/
theorem thermal_rescaled_distribution_pairing {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU : LocallyLipschitz U)
    (γ : ℝ) (_hγ : 0 < γ) (x₀ : GKEK.Phase d)
    (direction : GKEK.KineticOperatorDirection) (σ ε : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hdir : (direction = .forward ∧ σ = -1) ∨
      (direction = .adjoint ∧ σ = 1))
    (hε : 0 < ε) (hε_le : ε ≤ 1)
    (Q O : Set (ℝ × GKEK.Phase d)) (_hQ : MeasurableSet Q) (_hO : MeasurableSet O)
    (w g : ℝ × GKEK.Phase d → ℝ)
    (hw : GKEK.LocallyMemLpOn volume O w)
    (hg : GKEK.LocallyEssentiallyBoundedOn volume O g)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (hφQ : tsupport φ ⊆ Q) (c : ℝ≥0∞) (hc : 0 < c.toReal) :
    let Φ := GKEK.Internal.Wells.thermalRescaling x₀ σ ε hσ hε hε_le
    let ψ : ℝ × GKEK.Phase d → ℝ := fun y => φ (Φ.symm y)
    let B : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
      σ • gradient U (Φ z).2.q - γ • (Φ z).2.p
    Measurable Φ → GKEK.IsSmoothCompactTimePhaseTest ψ →
      tsupport ψ = Φ '' tsupport φ → tsupport ψ ⊆ O →
      Measure.map Φ (volume.restrict (tsupport φ)) =
        c • volume.restrict (Φ '' tsupport φ) →
      IntegrableOn (fun z => (ε * g (Φ z)) * φ z) Q volume ∧
      (ε * c.toReal) *
        ((∫ y in O, w y * (-GKEK.dT ψ y -
            GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ y) ∂volume) -
          (∫ y in O, g y * ψ y ∂volume)) =
        (∫ z in Q, w (Φ z) *
          (-GKEK.kineticTransport φ z +
            (inner ℝ (B z) (GKEK.gradP φ z) - (γ * ε) * (d : ℝ) * φ z) -
            γ * GKEK.lapP φ z) ∂volume) -
        (∫ z in Q, (ε * g (Φ z)) * φ z ∂volume) := by
  intro Φ ψ B hΦ hψ hsupport hψO hmap
  let S := tsupport φ
  let K := Φ '' S
  have hKeq : K = tsupport ψ := by simpa [K, S] using hsupport.symm
  let coeff : ℝ × GKEK.Phase d → ℝ := fun y =>
    -GKEK.dT ψ y - GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ y
  let wf : ℝ × GKEK.Phase d → ℝ := w * coeff
  let gf : ℝ × GKEK.Phase d → ℝ := g * ψ
  have hKcompact : IsCompact K := by
    rw [hKeq]
    exact hψ.2
  have hKO : K ⊆ O := by
    rw [hKeq]
    exact hψO
  have hSQ : S ⊆ Q := hφQ
  have hcTop : c ≠ ⊤ := by
    intro htop
    subst c
    simp at hc
  let μ : Measure (ℝ × GKEK.Phase d) := volume.restrict K
  have hμfinite : MeasureTheory.IsFiniteMeasure μ := by
    change MeasureTheory.IsFiniteMeasure (volume.restrict K)
    rw [MeasureTheory.isFiniteMeasure_restrict]
    exact ne_of_lt hKcompact.measure_lt_top
  let instWellsThermalDistributionPairingFiniteMeasure :
      MeasureTheory.IsFiniteMeasure μ := hμfinite
  have hwK : MemLp w (2 : ℝ≥0∞) μ := by
    simpa [μ] using hw K hKcompact hKO
  have hgK : MemLp g ⊤ μ := by
    simpa [EssentiallyBoundedOn, μ] using hg K hKcompact hKO
  have hmK : MemLp coeff ⊤ μ := by
    simpa [coeff, μ] using
      thermalDistributionPairing_operatorMemLp U hU γ ε direction ψ hψ.1 K hKcompact
  have hwf : Integrable wf μ := by
    have hm : MemLp wf (2 : ℝ≥0∞) μ := by
      change MemLp (w * coeff) (2 : ℝ≥0∞) μ
      exact hwK.mul hmK
    exact hm.integrable (by norm_num)
  obtain ⟨Cψ0, hψ0⟩ := hKcompact.exists_bound_of_continuousOn
    hψ.1.continuous.continuousOn
  let Cψ : ℝ := max Cψ0 0
  have hψBound : ∀ y ∈ K, ‖ψ y‖ ≤ Cψ := by
    intro y hy
    exact (hψ0 y hy).trans (le_max_left _ _)
  have hψBoundAE : ∀ᵐ y ∂μ, ‖ψ y‖ ≤ Cψ := by
    filter_upwards [ae_restrict_mem (show MeasurableSet K from hKcompact.measurableSet)]
      with y hy
    exact hψBound y hy
  have hψK : MemLp ψ ⊤ μ :=
    MeasureTheory.memLp_top_of_bound hψ.1.continuous.measurable.aestronglyMeasurable
      Cψ hψBoundAE
  have hgf : Integrable gf μ := by
    have hm : MemLp gf ⊤ μ := by
      change MemLp (g * ψ) ⊤ μ
      exact hgK.mul hψK
    exact hm.integrable (by norm_num)
  have hderivs := thermal_test_derivatives ψ hψ.1
  have hcoeffZeroOutside (y : ℝ × GKEK.Phase d) (hy : y ∉ K) : coeff y = 0 := by
    have hyψ : y ∉ tsupport ψ := by
      intro hyts
      exact hy (by rw [hKeq]; exact hyts)
    have hψ0 : ψ y = 0 := by
      by_contra hne
      exact hyψ (subset_closure (by simpa [Function.support] using hne))
    have hdt0 : GKEK.dT ψ y = 0 := by
      by_contra hne
      apply hyψ
      exact hderivs.1.2 (subset_closure (by simpa [Function.support] using hne))
    have hq0 : GKEK.gradQ ψ y = 0 := by
      by_contra hne
      apply hyψ
      exact hderivs.2.1.2 (subset_closure (by simpa [Function.support] using hne))
    have hgp0 : GKEK.gradP ψ y = 0 := by
      by_contra hne
      apply hyψ
      exact hderivs.2.2.1.2 (subset_closure (by simpa [Function.support] using hne))
    have hlap0 : GKEK.lapP ψ y = 0 := by
      by_contra hne
      apply hyψ
      exact hderivs.2.2.2.2 (subset_closure (by simpa [Function.support] using hne))
    cases direction <;>
      simp [coeff, GKEK.spacetimeLebesgueAdjointFor, hdt0, hq0, hgp0, hlap0, hψ0]
  have hwfSupport : Function.support wf ⊆ K := by
    intro y hy
    by_contra hyK
    have hne : wf y ≠ 0 := by simpa [Function.support] using hy
    exact hne (by simp [wf, hcoeffZeroOutside y hyK])
  have hgfSupport : Function.support gf ⊆ K := by
    intro y hy
    by_contra hyK
    have hyψ : ψ y = 0 := by
      by_contra hne
      have hyts : y ∈ tsupport ψ :=
        subset_closure (by simpa [Function.support] using hne)
      exact hyK (by rw [hKeq]; exact hyts)
    have hne : gf y ≠ 0 := by simpa [Function.support] using hy
    exact hne (by simp [gf, hyψ])
  have hwfOn : IntegrableOn wf K volume := by
    change Integrable wf (volume.restrict K)
    exact hwf
  have hgfOn : IntegrableOn gf K volume := by
    change Integrable gf (volume.restrict K)
    exact hgf
  have hwPull := thermal_supported_pullback_integral Φ hΦ S Q O hSQ hKO
    c hcTop (by simpa [S, K] using hmap) wf hwfOn (by simpa [S, K] using hwfSupport)
  have hgPull := thermal_supported_pullback_integral Φ hΦ S Q O hSQ hKO
    c hcTop (by simpa [S, K] using hmap) gf hgfOn (by simpa [S, K] using hgfSupport)
  have hψΦ (z : ℝ × GKEK.Phase d) : ψ (Φ z) = φ z := by simp [ψ]
  have hoperator (z : ℝ × GKEK.Phase d) :
      ε * coeff (Φ z) =
        -GKEK.kineticTransport φ z +
          (inner ℝ (B z) (GKEK.gradP φ z) - (γ * ε) * (d : ℝ) * φ z) -
          γ * GKEK.lapP φ z := by
    simpa [coeff, Φ, ψ, B] using
      thermalDistributionPairing_operatorIdentity U γ x₀ direction σ ε hσ hdir
        hε hε_le φ hφ.1 z
  have hsourceScaled : IntegrableOn (fun z => (ε * g (Φ z)) * φ z) Q volume := by
    have hgfPull : Integrable (fun z => gf (Φ z)) (volume.restrict Q) := hgPull.1
    have hscaled := hgfPull.const_mul ε
    have hfun : (fun z => (ε * g (Φ z)) * φ z) =
        fun z => ε * gf (Φ z) := by
      funext z
      change (ε * g (Φ z)) * φ z = ε * (g (Φ z) * ψ (Φ z))
      rw [hψΦ z]
      ring
    rw [hfun]
    change Integrable (fun z => ε * gf (Φ z)) (volume.restrict Q)
    exact hscaled
  have hoperatorScaled : IntegrableOn
      (fun z => w (Φ z) *
        (-GKEK.kineticTransport φ z +
          (inner ℝ (B z) (GKEK.gradP φ z) - (γ * ε) * (d : ℝ) * φ z) -
          γ * GKEK.lapP φ z)) Q volume := by
    have hwfPull : Integrable (fun z => wf (Φ z)) (volume.restrict Q) := hwPull.1
    have hscaled := hwfPull.const_mul ε
    have hfun : (fun z => w (Φ z) *
        (-GKEK.kineticTransport φ z +
          (inner ℝ (B z) (GKEK.gradP φ z) - (γ * ε) * (d : ℝ) * φ z) -
          γ * GKEK.lapP φ z)) =
        fun z => ε * wf (Φ z) := by
      funext z
      calc
        _ = w (Φ z) * (ε * coeff (Φ z)) := by rw [← hoperator z]
        _ = ε * wf (Φ z) := by simp [wf, mul_left_comm]
    rw [hfun]
    change Integrable (fun z => ε * wf (Φ z)) (volume.restrict Q)
    exact hscaled
  refine ⟨hsourceScaled, ?_⟩
  calc
    (ε * c.toReal) *
        ((∫ y in O, wf y ∂volume) - (∫ y in O, gf y ∂volume)) =
        ε * (c.toReal * (∫ y in O, wf y ∂volume) -
          c.toReal * (∫ y in O, gf y ∂volume)) := by ring
    _ = ε * ((∫ z in Q, wf (Φ z) ∂volume) -
          (∫ z in Q, gf (Φ z) ∂volume)) := by rw [hwPull.2, hgPull.2]
    _ = (∫ z in Q, ε * wf (Φ z) ∂volume) -
          (∫ z in Q, ε * gf (Φ z) ∂volume) := by
      rw [mul_sub, ← integral_const_mul, ← integral_const_mul]
    _ = (∫ z in Q, w (Φ z) *
          (-GKEK.kineticTransport φ z +
            (inner ℝ (B z) (GKEK.gradP φ z) - (γ * ε) * (d : ℝ) * φ z) -
            γ * GKEK.lapP φ z) ∂volume) -
          (∫ z in Q, (ε * g (Φ z)) * φ z ∂volume) := by
      congr 1
      · apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z => by
          change ε * (w (Φ z) * coeff (Φ z)) = w (Φ z) *
            (-GKEK.kineticTransport φ z +
              (inner ℝ (B z) (GKEK.gradP φ z) - (γ * ε) * (d : ℝ) * φ z) -
              γ * GKEK.lapP φ z)
          rw [← hoperator z]
          ring
      · apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z => by
          change ε * (g (Φ z) * ψ (Φ z)) = (ε * g (Φ z)) * φ z
          rw [hψΦ z]
          ring

end GKEK.Internal.Wells

end
