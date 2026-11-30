/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Helper.Examples.Std.StdGammaPowerIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Integrability of the power majorant -/

@[expose] public section

open MeasureTheory

namespace GKEK.Internal.Examples.WellMass

private lemma corEkPowerScalarIntegrable {c β : ℝ} (hc : 0 < c) (hβ : 1 ≤ β) :
    Integrable (fun t : ℝ => Real.exp (-((1 / 2) * c * |t| ^ β))) volume := by
  have hc' : 0 < (1 / 2 : ℝ) * c := by positivity
  have hβ' : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have h := GKEK.Internal.Examples.Std.gammaPowerIntegral hc' hβ'
  apply h.2.1.congr
  filter_upwards with t
  congr 1
  rw [show |t| ^ β = Real.rpow |t| β by rfl]
  ring

/-- The majorant integrable step in the proof of Corollary (cor:ek-power) (manuscript proof): the
anisotropic power majorant is Lebesgue integrable. -/
theorem corEkPowerMajorantIntegrable {d : ℕ} (c β : Fin d → ℝ)
    (hc : ∀ j, 0 < c j) (hβ : ∀ j, 1 ≤ β j) :
    Integrable (fun z : GKEK.Pos d =>
      Real.exp (-(1 / 2) * ∑ j, c j * |WithLp.ofLp z j| ^ β j)) volume := by
  let f : Fin d → ℝ → ℝ := fun j t => Real.exp (-((1 / 2) * c j * |t| ^ β j))
  have hf : ∀ j, Integrable (f j) volume := by
    intro j
    exact corEkPowerScalarIntegrable (hc j) (hβ j)
  have hprod : Integrable (fun x : Fin d → ℝ => ∏ j, f j (x j)) volume := by
    simpa only [MeasureTheory.volume_pi] using
      (Integrable.fintype_prod (μ := fun _ : Fin d => (volume : Measure ℝ)) hf)
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin d → ℝ)) :=
    PiLp.volume_preserving_ofLp (ι := Fin d)
  have hcoord : Integrable (fun z : GKEK.Pos d => ∏ j, f j (WithLp.ofLp z j)) volume := by
    exact (hmp.integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding).mpr hprod
  have harg (z : GKEK.Pos d) :
      (∑ j, -((1 / 2 : ℝ) * c j * |WithLp.ofLp z j| ^ β j)) =
        -(1 / 2 : ℝ) * ∑ j, c j * |WithLp.ofLp z j| ^ β j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  apply hcoord.congr
  filter_upwards with z
  calc
    ∏ j, f j (WithLp.ofLp z j) =
        ∏ j, Real.exp (-((1 / 2 : ℝ) * c j * |WithLp.ofLp z j| ^ β j)) := by
      simp only [f]
    _ = Real.exp (∑ j, -((1 / 2 : ℝ) * c j * |WithLp.ofLp z j| ^ β j)) := by
      rw [← Real.exp_sum]
    _ = Real.exp (-(1 / 2 : ℝ) * ∑ j, c j * |WithLp.ofLp z j| ^ β j) := by
      rw [harg]

end GKEK.Internal.Examples.WellMass
