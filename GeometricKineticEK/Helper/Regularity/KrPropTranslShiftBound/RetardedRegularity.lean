/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.Defs

/-! # Smoothness of the retarded kernel at positive times -/

@[expose] public section

open scoped ContDiff
open Set Filter
open scoped Topology

namespace GKEK.Internal.Regularity

private theorem phaseQContDiff {d : ℕ} :
    ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.q) := by
  change ContDiff ℝ ∞ (Prod.fst ∘
    (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)))
  exact contDiff_fst.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).contDiff

private theorem phasePContDiff {d : ℕ} :
    ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.p) := by
  change ContDiff ℝ ∞ (Prod.snd ∘
    (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)))
  exact contDiff_snd.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).contDiff

/-- The shift bound step in the proof of the whole-space translation estimate; the retarded
Kolmogorov kernel. -/
theorem retardedKernel_contDiffOn_posTime {d : ℕ} :
    ContDiffOn ℝ 2 (fun z : ℝ × GKEK.Phase d => retardedKernel z.1 z.2)
      {z | 0 < z.1} := by
  intro z hz
  change 0 < z.1 at hz
  have hz' : z ∈ (Prod.fst : ℝ × GKEK.Phase d → ℝ) ⁻¹' Ioi (0 : ℝ) := by
    change 0 < z.1
    exact hz
  have hpos : (Prod.fst : ℝ × GKEK.Phase d → ℝ) ⁻¹' Ioi (0 : ℝ) ∈ 𝓝 z :=
    (isOpen_Ioi.preimage continuous_fst).mem_nhds hz'
  have hlocal : (fun w : ℝ × GKEK.Phase d => retardedKernel w.1 w.2) =ᶠ[𝓝 z]
      fun w => Real.rpow (3 / (4 * Real.pi ^ 2 * w.1 ^ 4)) ((d : ℝ) / 2) *
        Real.exp (-(3 * ‖w.2.q - (w.1 / 2) • w.2.p‖ ^ 2 / w.1 ^ 3 +
          ‖w.2.p‖ ^ 2 / (4 * w.1))) := by
    filter_upwards [hpos] with w hw
    change 0 < w.1 at hw
    simp [retardedKernel, hw]
  have htime : ContDiffAt ℝ ∞ (fun w : ℝ × GKEK.Phase d => w.1) z := contDiffAt_fst
  have hq : ContDiffAt ℝ ∞ (fun w : ℝ × GKEK.Phase d => w.2.q) z :=
    phaseQContDiff.contDiffAt.comp z contDiffAt_snd
  have hp : ContDiffAt ℝ ∞ (fun w : ℝ × GKEK.Phase d => w.2.p) z :=
    phasePContDiff.contDiffAt.comp z contDiffAt_snd
  let a : ℝ × GKEK.Phase d → GKEK.Pos d :=
    fun w => w.2.q - (w.1 / 2) • w.2.p
  have ha : ContDiffAt ℝ ∞ a z := by
    exact hq.sub ((htime.div_const 2).smul hp)
  have hna : ContDiffAt ℝ ∞ (fun w => ‖a w‖ ^ (2 : ℕ)) z :=
    (contDiff_norm_sq ℝ).contDiffAt.comp z ha
  have hnp : ContDiffAt ℝ ∞ (fun w : ℝ × GKEK.Phase d => ‖w.2.p‖ ^ (2 : ℕ)) z :=
    (contDiff_norm_sq ℝ).contDiffAt.comp z hp
  have hd1 : ContDiffAt ℝ ∞ (fun w : ℝ × GKEK.Phase d => w.1 ^ 3) z := by fun_prop
  have hd2 : ContDiffAt ℝ ∞ (fun w : ℝ × GKEK.Phase d => 4 * w.1) z := by fun_prop
  have hterm1 : ContDiffAt ℝ ∞ (fun w : ℝ × GKEK.Phase d =>
      3 * ‖a w‖ ^ (2 : ℕ) / w.1 ^ 3) z := by
    have hneq : z.1 ^ 3 ≠ 0 := by positivity
    exact (contDiffAt_const.mul hna).div hd1 hneq
  have hterm2 : ContDiffAt ℝ ∞ (fun w : ℝ × GKEK.Phase d =>
      ‖w.2.p‖ ^ (2 : ℕ) / (4 * w.1)) z := by
    have hneq : 4 * z.1 ≠ 0 := by positivity
    exact hnp.div hd2 hneq
  have he : ContDiffAt ℝ ∞ (fun w : ℝ × GKEK.Phase d =>
      -(3 * ‖a w‖ ^ (2 : ℕ) / w.1 ^ 3 + ‖w.2.p‖ ^ (2 : ℕ) / (4 * w.1))) z :=
    (hterm1.add hterm2).neg
  have hbase : ContDiffAt ℝ ∞ (fun w : ℝ × GKEK.Phase d =>
      3 / (4 * Real.pi ^ 2 * w.1 ^ 4)) z := by fun_prop (disch := positivity)
  have hcoef : ContDiffAt ℝ ∞ (fun w : ℝ × GKEK.Phase d =>
      Real.rpow (3 / (4 * Real.pi ^ 2 * w.1 ^ 4)) ((d : ℝ) / 2)) z := by
    have hneq : 3 / (4 * Real.pi ^ 2 * z.1 ^ 4) ≠ 0 := by positivity
    exact hbase.rpow contDiffAt_const hneq
  have hformula : ContDiffAt ℝ ∞ (fun w : ℝ × GKEK.Phase d =>
      Real.rpow (3 / (4 * Real.pi ^ 2 * w.1 ^ 4)) ((d : ℝ) / 2) *
        Real.exp (-(3 * ‖w.2.q - (w.1 / 2) • w.2.p‖ ^ 2 / w.1 ^ 3 +
          ‖w.2.p‖ ^ 2 / (4 * w.1)))) z := by
    have he' : ContDiffAt ℝ ∞ (fun w : ℝ × GKEK.Phase d =>
        -(3 * ‖a w‖ ^ (2 : ℕ) / w.1 ^ 3 + ‖w.2.p‖ ^ (2 : ℕ) / (4 * w.1))) z := he
    simpa only [a, pow_two] using hcoef.mul he'.exp
  have hformula2 : ContDiffAt ℝ 2 (fun w : ℝ × GKEK.Phase d =>
      Real.rpow (3 / (4 * Real.pi ^ 2 * w.1 ^ 4)) ((d : ℝ) / 2) *
        Real.exp (-(3 * ‖w.2.q - (w.1 / 2) • w.2.p‖ ^ 2 / w.1 ^ 3 +
          ‖w.2.p‖ ^ 2 / (4 * w.1)))) z := hformula.of_le (by norm_num)
  exact (hformula2.congr_of_eventuallyEq hlocal).contDiffWithinAt

end GKEK.Internal.Regularity
