/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import GeometricKineticEK.Frozen.Defs.PowerMin
public import GeometricKineticEK.Frozen.Defs.powerNumer
public import GeometricKineticEK.Frozen.Defs.wellMass
public import GeometricKineticEK.Helper.Examples.WellMass.CorEkPowerKappaProduct
public import GeometricKineticEK.Helper.Examples.WellMass.CorEkPowerMajorantIntegrable
public import GeometricKineticEK.Helper.Examples.WellMass.CorEkPowerRescaledIntegrand

/-! # Anisotropic power-well numerator -/

@[expose] public section

open Filter MeasureTheory Topology Asymptotics

noncomputable section

namespace GKEK.Internal.Examples.WellMass

/-- The numerator step in the proof of Corollary (cor:ek-power) (manuscript proof): the normalized
local configuration integral converges to the frozen power profile integral, and the frozen
numerator is asymptotic to `powerNumer` at the same fixed small radius. -/
theorem corEkPowerNumerator {d : ℕ} (U : GKEK.Pos d → ℝ) (hU : LocallyLipschitz U)
    (qa : GKEK.Pos d) (c β : Fin d → ℝ) (hP : GKEK.PowerMin U qa c β) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      Tendsto (fun ε : ℝ => ε ^ (-(∑ j, (β j)⁻¹)) * Real.exp (U qa / ε) *
        (∫ q in Metric.ball qa r, Real.exp (-U q / ε)))
        (𝓝[>] (0 : ℝ)) (𝓝 (GKEK.powerKappa c β)) ∧
      (fun ε => GKEK.wellMass U qa r ε) ~[𝓝[>] (0 : ℝ)]
        (fun ε => GKEK.powerNumer U qa c β ε) := by
  obtain ⟨δ, hδ, _, hdata⟩ :=
    corEkPowerRescaledIntegrand U hU qa c β hP
  have hrpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hrsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < δ :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hδ)
  filter_upwards [hrpos, hrsmall] with r hr hrδ
  let σ : ℝ := ∑ j, (β j)⁻¹
  let D : ℝ → GKEK.Pos d → GKEK.Pos d := fun ε z =>
    WithLp.toLp 2 (fun j => ε ^ ((β j)⁻¹) * WithLp.ofLp z j)
  let f : ℝ → GKEK.Pos d → ℝ := fun ε z =>
    if ‖D ε z‖ < r then
      Real.exp (-(U (qa + D ε z) - U qa) / ε) else 0
  have hdata' := hdata r hr hrδ
  have hbound : Integrable
      (fun z : GKEK.Pos d => Real.exp (-(1 / 2) *
        ∑ j, c j * |WithLp.ofLp z j| ^ β j)) volume :=
    corEkPowerMajorantIntegrable c β hP.1 hP.2.1
  have hdom : ∀ ε : ℝ, 0 < ε → ∀ z : GKEK.Pos d,
      0 ≤ f ε z ∧ f ε z ≤
        Real.exp (-(1 / 2) * ∑ j, c j * |WithLp.ofLp z j| ^ β j) := by
    intro ε hε z
    simpa only [f, D] using (hdata'.1 ε hε).2 z
  have hpoint : ∀ z : GKEK.Pos d,
      Tendsto (fun ε : ℝ => f ε z) (𝓝[>] (0 : ℝ))
        (𝓝 (Real.exp (-(∑ j, c j * |WithLp.ofLp z j| ^ β j)))) := by
    intro z
    simpa only [f, D] using hdata'.2 z
  have hDcont (ε : ℝ) : Continuous (D ε) := by
    change Continuous (WithLp.toLp 2 ∘ fun z : GKEK.Pos d =>
      fun j : Fin d => ε ^ ((β j)⁻¹) * WithLp.ofLp z j)
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
      continuous_const.mul (PiLp.continuous_apply 2 _ j))
  have hmeas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (f ε) volume := by
    filter_upwards [self_mem_nhdsWithin] with ε _
    apply Measurable.aestronglyMeasurable
    apply Measurable.ite
    · exact (isOpen_lt (continuous_norm.comp (hDcont ε)) continuous_const).measurableSet
    · apply Real.continuous_exp.measurable.comp
      have hmap : Continuous (fun z : GKEK.Pos d => qa + D ε z) :=
        continuous_const.add (hDcont ε)
      exact (((hU.continuous.comp hmap).sub continuous_const).neg.div_const ε).measurable
    · exact measurable_const
  have hdomAE : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ᵐ z ∂volume, ‖f ε z‖ ≤
        Real.exp (-(1 / 2) * ∑ j, c j * |WithLp.ofLp z j| ^ β j) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (hdom ε hε z).1]
    exact (hdom ε hε z).2
  have hpointAE : ∀ᵐ z ∂volume,
      Tendsto (fun ε : ℝ => f ε z) (𝓝[>] (0 : ℝ))
        (𝓝 (Real.exp (-(∑ j, c j * |WithLp.ofLp z j| ^ β j)))) :=
    Filter.Eventually.of_forall hpoint
  have hmass : Tendsto (fun ε : ℝ => ∫ z, f ε z) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ z : GKEK.Pos d,
        Real.exp (-(∑ j, c j * |WithLp.ofLp z j| ^ β j)))) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (bound := fun z : GKEK.Pos d => Real.exp (-(1 / 2) *
        ∑ j, c j * |WithLp.ofLp z j| ^ β j)) hmeas hdomAE hbound hpointAE
  have hkappa := corEkPowerKappaProduct c β hP.1 hP.2.1
  have hmassEq : (∫ z : GKEK.Pos d,
      Real.exp (-(∑ j, c j * |WithLp.ofLp z j| ^ β j))) = GKEK.powerKappa c β :=
    hkappa.1.trans hkappa.2
  have hmassLimit : Tendsto (fun ε : ℝ => ∫ z, f ε z) (𝓝[>] (0 : ℝ))
      (𝓝 (GKEK.powerKappa c β)) := by
    simpa only [hmassEq] using hmass
  have hkappaPos : 0 < GKEK.powerKappa c β := by
    unfold GKEK.powerKappa
    apply Finset.prod_pos
    intro j hj
    have hβpos : 0 < β j := lt_of_lt_of_le zero_lt_one (hP.2.1 j)
    have hgamma : 0 < Real.Gamma (1 + (β j)⁻¹) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hcpow : 0 < c j ^ (-(β j)⁻¹) := Real.rpow_pos_of_pos (hP.1 j) _
    positivity
  have hmassConst : (fun ε : ℝ => ∫ z, f ε z) ~[𝓝[>] (0 : ℝ)]
      (fun _ : ℝ => GKEK.powerKappa c β) := by
    apply (isEquivalent_const_iff_tendsto hkappaPos.ne').2
    exact hmassLimit
  have hnormEq :
      (fun ε : ℝ => ε ^ (-σ) * Real.exp (U qa / ε) *
        (∫ q in Metric.ball qa r, Real.exp (-U q / ε))) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε => ∫ z : GKEK.Pos d, f ε z) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hiden := (hdata'.1 ε hε).1
    change ε ^ (-σ) * Real.exp (U qa / ε) *
        (∫ q in Metric.ball qa r, Real.exp (-U q / ε)) = _
    rw [hiden]
    have hpow : ε ^ (-σ) * ε ^ σ = 1 := by
      rw [← Real.rpow_add hε]
      simp only [neg_add_cancel, Real.rpow_zero]
    have hexp : Real.exp (U qa / ε) * Real.exp (-U qa / ε) = 1 := by
      rw [← Real.exp_add]
      have harg : U qa / ε + -U qa / ε = 0 := by ring
      rw [harg, Real.exp_zero]
    calc
      _ = (ε ^ (-σ) * ε ^ σ) *
          (Real.exp (U qa / ε) * Real.exp (-U qa / ε)) * (∫ z, f ε z) := by ring
      _ = ∫ z, f ε z := by rw [hpow, hexp]; ring
  have hnormLimit : Tendsto
      (fun ε : ℝ => ε ^ (-σ) * Real.exp (U qa / ε) *
        (∫ q in Metric.ball qa r, Real.exp (-U q / ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 (GKEK.powerKappa c β)) := by
    exact hmassLimit.congr' hnormEq.symm
  have hbase : (fun ε : ℝ => ε ^ σ * Real.exp (-U qa / ε) *
      (∫ z : GKEK.Pos d, f ε z)) ~[𝓝[>] (0 : ℝ)]
      (fun ε => ε ^ σ * Real.exp (-U qa / ε) * GKEK.powerKappa c β) :=
    (IsEquivalent.refl).mul hmassConst
  have hscaled : (fun ε : ℝ => (2 * Real.pi * ε) ^ ((d : ℝ) / 2) *
      (ε ^ σ * Real.exp (-U qa / ε) * (∫ z : GKEK.Pos d, f ε z))) ~[𝓝[>] (0 : ℝ)]
      (fun ε => (2 * Real.pi * ε) ^ ((d : ℝ) / 2) *
        (ε ^ σ * Real.exp (-U qa / ε) * GKEK.powerKappa c β)) :=
    (IsEquivalent.refl).mul hbase
  have hleft : (fun ε : ℝ => GKEK.wellMass U qa r ε) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε => (2 * Real.pi * ε) ^ ((d : ℝ) / 2) *
        (ε ^ σ * Real.exp (-U qa / ε) * (∫ z : GKEK.Pos d, f ε z))) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [GKEK.wellMass, (hdata'.1 ε hε).1]
  have hright :
      (fun ε : ℝ => (2 * Real.pi * ε) ^ ((d : ℝ) / 2) *
        (ε ^ σ * Real.exp (-U qa / ε) * GKEK.powerKappa c β)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε => GKEK.powerNumer U qa c β ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [GKEK.powerNumer]
    have hmul : (2 * Real.pi * ε) ^ ((d : ℝ) / 2) =
        (2 * Real.pi) ^ ((d : ℝ) / 2) * ε ^ ((d : ℝ) / 2) :=
      Real.mul_rpow (by positivity) hε.le
    rw [hmul]
    calc
      _ = (2 * Real.pi) ^ ((d : ℝ) / 2) *
          (ε ^ ((d : ℝ) / 2) * ε ^ σ) * Real.exp (-U qa / ε) *
            GKEK.powerKappa c β := by ring
      _ = (2 * Real.pi) ^ ((d : ℝ) / 2) * ε ^ ((d : ℝ) / 2 + σ) *
          Real.exp (-U qa / ε) * GKEK.powerKappa c β := by
        rw [(Real.rpow_add hε _ _).symm]
      _ = (2 * Real.pi) ^ ((d : ℝ) / 2) * GKEK.powerKappa c β *
          ε ^ ((d : ℝ) / 2 + ∑ j, (β j)⁻¹) * Real.exp (-U qa / ε) := by
        dsimp [σ]
        ring
  exact ⟨hnormLimit, (hscaled.congr_left hleft.symm).congr_right hright⟩

end GKEK.Internal.Examples.WellMass

end
