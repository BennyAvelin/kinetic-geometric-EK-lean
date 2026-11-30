/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import GeometricKineticEK.Frozen.Defs.QuadMin
public import GeometricKineticEK.Helper.Examples.Std.StdGaussianIntegralPosdef
public import GeometricKineticEK.Helper.Examples.WellMass.EqLaplaceMassMajorantIntegrable
public import GeometricKineticEK.Helper.Examples.WellMass.EqLaplaceMassRescaledIntegrand

/-! # Laplace asymptotic of the local configuration integral -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology Asymptotics
open scoped Matrix

namespace GKEK.Internal.Examples.WellMass

private def eqLaplaceMassRescaledFunction {d : ℕ} (U : GKEK.Pos d → ℝ)
    (qa : GKEK.Pos d) (r ε : ℝ) (y : GKEK.Pos d) : ℝ :=
  if ‖Real.sqrt ε • y‖ < r then
    Real.exp (-(U (qa + Real.sqrt ε • y) - U qa) / ε) else 0

private def eqLaplaceMassRescaledBound {d : ℕ} (c : ℝ) (y : GKEK.Pos d) : ℝ :=
  Real.exp (-c * ‖y‖ ^ 2)

private def eqLaplaceMassGaussian {d : ℕ} (Qa : Matrix (Fin d) (Fin d) ℝ)
    (y : GKEK.Pos d) : ℝ :=
  Real.exp (-(1 / 2) * (WithLp.ofLp y ⬝ᵥ Qa *ᵥ WithLp.ofLp y))

private theorem eqLaplaceMassRescaledFunction_measurable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU : LocallyLipschitz U) (qa : GKEK.Pos d) (r ε : ℝ) :
    Measurable (eqLaplaceMassRescaledFunction U qa r ε) := by
  have hscale : Continuous (fun y : GKEK.Pos d => Real.sqrt ε • y) :=
    (continuous_const : Continuous fun _ : GKEK.Pos d => Real.sqrt ε).smul continuous_id
  have hcondition : MeasurableSet {y : GKEK.Pos d | ‖Real.sqrt ε • y‖ < r} :=
    (isOpen_lt (continuous_norm.comp hscale) continuous_const).measurableSet
  have hmap : Continuous (fun y : GKEK.Pos d => qa + Real.sqrt ε • y) :=
    continuous_const.add hscale
  have harg : Continuous (fun y : GKEK.Pos d =>
      -(U (qa + Real.sqrt ε • y) - U qa) / ε) :=
    ((hU.continuous.comp hmap).sub continuous_const).neg.div_const ε
  change Measurable (fun y : GKEK.Pos d =>
    if ‖Real.sqrt ε • y‖ < r then
      Real.exp (-(U (qa + Real.sqrt ε • y) - U qa) / ε) else 0)
  exact Measurable.ite hcondition
    (Real.continuous_exp.measurable.comp harg.measurable) measurable_const

private theorem eqLaplaceMassRescaledIntegralTendsto {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU : LocallyLipschitz U) (qa : GKEK.Pos d)
    (Qa : Matrix (Fin d) (Fin d) ℝ) (r c : ℝ) (hc : 0 < c)
    (hbound : ∀ ε : ℝ, 0 < ε → ∀ y : GKEK.Pos d,
      0 ≤ eqLaplaceMassRescaledFunction U qa r ε y ∧
        eqLaplaceMassRescaledFunction U qa r ε y ≤ eqLaplaceMassRescaledBound c y)
    (hpoint : ∀ y : GKEK.Pos d,
      Tendsto (fun ε => eqLaplaceMassRescaledFunction U qa r ε y)
        (𝓝[>] (0 : ℝ)) (𝓝 (eqLaplaceMassGaussian Qa y))) :
    Tendsto (fun ε => ∫ y, eqLaplaceMassRescaledFunction U qa r ε y)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ y, eqLaplaceMassGaussian Qa y)) := by
  have hmeas : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (eqLaplaceMassRescaledFunction U qa r ε) volume := by
    filter_upwards [self_mem_nhdsWithin] with ε _
    exact (eqLaplaceMassRescaledFunction_measurable U hU qa r ε).aestronglyMeasurable
  have hboundAE : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ᵐ y ∂volume,
        ‖eqLaplaceMassRescaledFunction U qa r ε y‖ ≤ eqLaplaceMassRescaledBound c y := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [] with y
    rw [Real.norm_eq_abs, abs_of_nonneg (hbound ε hε y).1]
    exact (hbound ε hε y).2
  have hlim : ∀ᵐ y ∂volume,
      Tendsto (fun ε => eqLaplaceMassRescaledFunction U qa r ε y)
        (𝓝[>] (0 : ℝ)) (𝓝 (eqLaplaceMassGaussian Qa y)) :=
    Filter.Eventually.of_forall hpoint
  exact MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (bound := eqLaplaceMassRescaledBound c) hmeas hboundAE
    (eqLaplaceMassMajorantIntegrable c hc) hlim

private theorem eqLaplaceMass_fixedRadius {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU : LocallyLipschitz U) (qa : GKEK.Pos d)
    (Qa : Matrix (Fin d) (Fin d) ℝ) (hQa : GKEK.QuadMin U qa Qa)
    (r c : ℝ) (hc : 0 < c)
    (hidentity : ∀ ε : ℝ, 0 < ε →
      (∫ q in Metric.ball qa r, Real.exp (-U q / ε)) =
        ε ^ ((d : ℝ) / 2) * Real.exp (-U qa / ε) *
          ∫ y, eqLaplaceMassRescaledFunction U qa r ε y)
    (hbound : ∀ ε : ℝ, 0 < ε → ∀ y : GKEK.Pos d,
      0 ≤ eqLaplaceMassRescaledFunction U qa r ε y ∧
        eqLaplaceMassRescaledFunction U qa r ε y ≤ eqLaplaceMassRescaledBound c y)
    (hpoint : ∀ y : GKEK.Pos d,
      Tendsto (fun ε => eqLaplaceMassRescaledFunction U qa r ε y)
        (𝓝[>] (0 : ℝ)) (𝓝 (eqLaplaceMassGaussian Qa y))) :
    (fun ε => ∫ q in Metric.ball qa r, Real.exp (-U q / ε)) ~[𝓝[>] (0 : ℝ)]
      (fun ε => (2 * Real.pi * ε) ^ ((d : ℝ) / 2) *
        Real.exp (-U qa / ε) / Real.sqrt Qa.det) := by
  let gaussMass : ℝ := (2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt Qa.det
  have hmass := eqLaplaceMassRescaledIntegralTendsto U hU qa Qa r c hc hbound hpoint
  have hgauss :=
    GKEK.Internal.Examples.Std.gaussianIntegralPosDef Qa hQa.1 (ε := 1) (by norm_num)
  have hmassEq : (∫ y, eqLaplaceMassGaussian Qa y) = gaussMass := by
    simpa [eqLaplaceMassGaussian, gaussMass, GKEK.quadForm] using hgauss.2.2.1
  have hgaussPos : 0 < gaussMass := by
    dsimp [gaussMass]
    exact div_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.2 hQa.1.det_pos)
  have hmassConst :
      (fun ε => ∫ y, eqLaplaceMassRescaledFunction U qa r ε y) ~[𝓝[>] (0 : ℝ)]
        (fun _ => gaussMass) := by
    apply (isEquivalent_const_iff_tendsto hgaussPos.ne').2
    simpa only [hmassEq] using hmass
  have hprod :
      (fun ε => ε ^ ((d : ℝ) / 2) * Real.exp (-U qa / ε) *
        ∫ y, eqLaplaceMassRescaledFunction U qa r ε y) ~[𝓝[>] (0 : ℝ)]
      (fun ε => ε ^ ((d : ℝ) / 2) * Real.exp (-U qa / ε) * gaussMass) := by
    exact (IsEquivalent.refl).mul hmassConst
  have hleft :
      (fun ε => ∫ q in Metric.ball qa r, Real.exp (-U q / ε)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun ε => ε ^ ((d : ℝ) / 2) * Real.exp (-U qa / ε) *
          ∫ y, eqLaplaceMassRescaledFunction U qa r ε y) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hidentity ε hε
  have hright :
      (fun ε => ε ^ ((d : ℝ) / 2) * Real.exp (-U qa / ε) * gaussMass) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun ε => (2 * Real.pi * ε) ^ ((d : ℝ) / 2) *
          Real.exp (-U qa / ε) / Real.sqrt Qa.det) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hpow : (2 * Real.pi * ε) ^ ((d : ℝ) / 2) =
        (2 * Real.pi) ^ ((d : ℝ) / 2) * ε ^ ((d : ℝ) / 2) := by
      rw [Real.mul_rpow (by positivity) hε.le]
    dsimp [gaussMass]
    rw [hpow]
    have hdet : Real.sqrt Qa.det ≠ 0 :=
      (Real.sqrt_pos.2 hQa.1.det_pos).ne'
    field_simp [hdet]
  exact (hprod.congr_left hleft.symm).congr_right hright

/-- Equation (eq:laplace-mass); manuscript equation. For each sufficiently small fixed radius, the
local configuration integral is equivalent to the quadratic Gaussian prefactor times the Gibbs
weight at the minimum. -/
theorem eqLaplaceMass {d : ℕ} (U : GKEK.Pos d → ℝ) (hU : LocallyLipschitz U)
    (qa : GKEK.Pos d) (Qa : Matrix (Fin d) (Fin d) ℝ)
    (hQa : GKEK.QuadMin U qa Qa) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (fun ε => ∫ q in Metric.ball qa r, Real.exp (-U q / ε)) ~[𝓝[>] (0 : ℝ)]
        (fun ε => (2 * Real.pi * ε) ^ ((d : ℝ) / 2) *
          Real.exp (-U qa / ε) / Real.sqrt Qa.det) := by
  obtain ⟨c, ρ, hc, hρ, _, hdata⟩ :=
    eqLaplaceMassRescaledIntegrand U hU qa Qa hQa
  have hrpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hrsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < ρ :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hρ)
  filter_upwards [hrpos, hrsmall] with r hr hrρ
  have hdata' := hdata r hr hrρ
  have hbound : ∀ ε : ℝ, 0 < ε → ∀ y : GKEK.Pos d,
      0 ≤ eqLaplaceMassRescaledFunction U qa r ε y ∧
        eqLaplaceMassRescaledFunction U qa r ε y ≤ eqLaplaceMassRescaledBound c y := by
    intro ε hε y
    simpa only [eqLaplaceMassRescaledFunction, eqLaplaceMassRescaledBound] using
      (hdata'.1 ε hε).2 y
  have hpoint : ∀ y : GKEK.Pos d,
      Tendsto (fun ε => eqLaplaceMassRescaledFunction U qa r ε y)
        (𝓝[>] (0 : ℝ)) (𝓝 (eqLaplaceMassGaussian Qa y)) := by
    intro y
    simpa only [eqLaplaceMassRescaledFunction, eqLaplaceMassGaussian] using hdata'.2 y
  apply eqLaplaceMass_fixedRadius U hU qa Qa hQa r c hc
  · intro ε hε
    simpa only [eqLaplaceMassRescaledFunction] using (hdata'.1 ε hε).1
  · exact hbound
  · exact hpoint

end GKEK.Internal.Examples.WellMass

end
