/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Topology.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# A diagonal subsequence for the rescaled approximations

The finite-index diagonal selection used in the bounded approximation step in the proof of the
extension of the moment pairing to bounded H₀¹ tests. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace GKEK.Internal.Wells

/-- A finite-index diagonal selection removes a scalar rescaling from convergent `L²`
approximations. This helper is used for the bounded approximation step in the proof of the extension
of the moment pairing to bounded H₀¹ tests, sourced. -/
theorem bc_exists_diagonal_eLpNorm_smul {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    (F : ℕ → ℕ → ι → α → E) (U : ι → α → E) (a : ℕ → ℝ)
    (hU : ∀ i, MemLp (U i) 2 μ) (ha : Tendsto a atTop (𝓝 1))
    (hinner : ∀ k i,
      Tendsto (fun n => eLpNorm (F k n i - a k • U i) 2 μ) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, ∀ i,
      Tendsto (fun k => eLpNorm (F k (σ k) i - U i) 2 μ) atTop (𝓝 0) := by
  classical
  let δ : ℕ → ℝ≥0∞ := fun k => ((k + 1 : ℕ) : ℝ≥0∞)⁻¹
  have hδpos (k : ℕ) : 0 < δ k := by
    dsimp [δ]
    rw [ENNReal.inv_pos]
    exact ENNReal.coe_ne_top
  have hδ : Tendsto δ atTop (𝓝 0) := by
    change Tendsto (fun k => ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0)
    exact ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hselect (k : ℕ) : ∃ n, ∀ i,
      eLpNorm (F k n i - a k • U i) 2 μ < δ k := by
    have hev : ∀ᶠ n : ℕ in atTop, ∀ i,
        eLpNorm (F k n i - a k • U i) 2 μ < δ k :=
      Filter.eventually_all.2 fun i =>
        (hinner k i).eventually (Iio_mem_nhds (hδpos k))
    exact hev.exists
  let σ : ℕ → ℕ := fun k => Classical.choose (hselect k)
  have hσ (k : ℕ) (i : ι) :
      eLpNorm (F k (σ k) i - a k • U i) 2 μ < δ k :=
    Classical.choose_spec (hselect k) i
  have hcoeff : Tendsto (fun k => ‖a k - 1‖ₑ) atTop (𝓝 0) := by
    have hsub : Tendsto (fun k => a k - 1) atTop (𝓝 0) := by
      simpa using ha.sub_const 1
    have hcomp :=
      ((continuous_eNorm : Continuous fun x : ℝ => ‖x‖ₑ).tendsto 0).comp hsub
    have hcomp' : Tendsto
        ((fun x : ℝ => ‖x‖ₑ) ∘ fun k => a k - 1) atTop (𝓝 0) := by
      simpa only [eNorm_zero] using hcomp
    exact hcomp'.congr' (Eventually.of_forall fun _ => rfl)
  have hscale (i : ι) :
      Tendsto (fun k => eLpNorm ((a k - 1) • U i) 2 μ) atTop (𝓝 0) := by
    simpa only [eLpNorm_const_smul, zero_mul] using
      (ENNReal.Tendsto.mul_const hcoeff (Or.inr (hU i).eLpNorm_ne_top))
  refine ⟨σ, fun i => ?_⟩
  have hsum : Tendsto (fun k => δ k + eLpNorm ((a k - 1) • U i) 2 μ)
      atTop (𝓝 0) := by
    simpa using hδ.add (hscale i)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  filter_upwards [hsum.eventually (Iio_mem_nhds hε)] with k hk
  have hbound :
      eLpNorm (F k (σ k) i - a k • U i) 2 μ +
          eLpNorm ((a k - 1) • U i) 2 μ ≤
        δ k + eLpNorm ((a k - 1) • U i) 2 μ :=
    add_le_add (hσ k i).le le_rfl
  have htriangle :
      eLpNorm (F k (σ k) i - U i) 2 μ ≤
        eLpNorm (F k (σ k) i - a k • U i) 2 μ +
          eLpNorm ((a k - 1) • U i) 2 μ := by
    have hdecomp :
        (F k (σ k) i - U i) =
          (F k (σ k) i - a k • U i) + ((a k - 1) • U i) := by
      ext x
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      module
    rw [hdecomp]
    exact eLpNorm_add_le (by norm_num : 1 ≤ (2 : ℝ≥0∞))
  exact htriangle.trans (hbound.trans hk.le)

end GKEK.Internal.Wells
