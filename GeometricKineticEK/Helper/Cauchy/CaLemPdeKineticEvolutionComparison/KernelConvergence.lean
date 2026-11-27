/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

import GeometricKineticEK.Helper.Cauchy.CaEqKineticCommutator
import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.SignedKernelLimit

/-!
# L² convergence for product time and phase kernels
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cauchy

private theorem comparisonKernelConvergence_phaseMass {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    ∫ x, phaseMollifier φ δ x ∂volume = 1 := by
  let a : ℝ := δ.1⁻¹
  have ha : 0 < a := by simp [a, δ.2]
  have hfinrank : Module.finrank ℝ (Phase d) = 2 * d := by
    calc
      Module.finrank ℝ (Phase d) = Module.finrank ℝ (Pos d × Pos d) :=
        (WithLp.linearEquiv 2 ℝ (Pos d × Pos d)).finrank_eq
      _ = Module.finrank ℝ (Pos d) + Module.finrank ℝ (Pos d) := Module.finrank_prod
      _ = 2 * d := by simp [Pos, two_mul]
  calc
    ∫ x, phaseMollifier φ δ x ∂volume =
        ∫ x, a ^ (2 * d) * φ (a • x) ∂volume := by
      apply integral_congr_ae
      filter_upwards with x
      simp [phaseMollifier, a]
    _ = a ^ (2 * d) * ∫ x, φ (a • x) ∂volume := by
      rw [integral_const_mul]
    _ = a ^ (2 * d) *
        (|(a ^ Module.finrank ℝ (Phase d))⁻¹| * ∫ x, φ x ∂volume) := by
      congr 1
      exact Measure.integral_comp_smul volume
        (fun x : Phase d => φ x) a
    _ = 1 := by
      rw [hfinrank, abs_of_pos (inv_pos.mpr (pow_pos ha _)), hφ.2.2.2.2]
      field_simp

private theorem comparisonKernelConvergence_phaseNonneg {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (x : Phase d) : 0 ≤ phaseMollifier φ δ x := by
  unfold phaseMollifier
  exact mul_nonneg (pow_nonneg (inv_nonneg.mpr δ.2.le) _) (hφ.2.1 _)

private theorem comparisonKernelConvergence_prodSupport {d : ℕ}
    {f : ℝ → ℝ} {g : Phase d → ℝ} {r : ℝ}
    (hf : tsupport f ⊆ Metric.closedBall 0 r)
    (hg : tsupport g ⊆ Metric.closedBall 0 r) :
    Function.support (fun z : ℝ × Phase d => f z.1 * g z.2) ⊆
      Metric.closedBall 0 r := by
  intro z hz
  have hfn : f z.1 ≠ 0 := by
    intro hzero
    exact hz (by simp [hzero])
  have hgn : g z.2 ≠ 0 := by
    intro hzero
    exact hz (by simp [hzero])
  have hfz := hf (subset_tsupport f (Function.mem_support.mpr hfn))
  have hgz := hg (subset_tsupport g (Function.mem_support.mpr hgn))
  apply Metric.mem_closedBall.mpr
  rw [dist_eq_norm, Prod.norm_def]
  apply max_le_iff.mpr
  constructor
  · simpa [dist_eq_norm] using Metric.mem_closedBall.mp hfz
  · simpa [dist_eq_norm] using Metric.mem_closedBall.mp hgz

private theorem comparisonKernelConvergence_commutatorContinuous {d : ℕ}
    (γ : ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) :
    Continuous (commutatorKernel .forward γ φ δ) := by
  have hmoll := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hcont : Continuous (phaseMollifier φ δ) := hmoll.1.1.continuous
  have hgrad : Continuous (gradient (phaseMollifier φ δ)) := by
    change Continuous ((InnerProductSpace.toDual ℝ (Phase d)).symm ∘
      fderiv ℝ (phaseMollifier φ δ))
    exact (InnerProductSpace.toDual ℝ (Phase d)).symm.continuous.comp
      (hmoll.1.1.continuous_fderiv (by simp))
  have hdrift : Continuous (linearDriftDerivative (d := d) .forward γ) := by
    change Continuous (fun x : Phase d => Phase.mk x.p (-γ • x.p))
    have hp : Continuous (fun x : Phase d => x.p) := by
      change Continuous (WithLp.snd (p := (2 : ℝ≥0∞)) (α := Pos d) (β := Pos d))
      exact WithLp.continuous_snd 2 (Pos d) (Pos d)
    have hmk : Continuous (fun z : Pos d × Pos d => Phase.mk z.1 z.2) := by
      change Continuous ((WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm)
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm.continuous
    have hsecond : Continuous (fun x : Phase d => -γ • x.p) := by
      exact (continuous_const : Continuous fun _ : Phase d => (-γ : ℝ)).smul hp
    exact hmk.comp (hp.prodMk hsecond)
  change Continuous (fun x =>
    inner ℝ (linearDriftDerivative .forward γ x) (gradient (phaseMollifier φ δ) x) -
      γ * (d : ℝ) * phaseMollifier φ δ x)
  exact (hdrift.inner hgrad).sub (continuous_const.mul hcont)

private theorem comparisonKernelConvergence_commutatorHasCompactSupport {d : ℕ}
    (γ : ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) : HasCompactSupport (commutatorKernel .forward γ φ δ) := by
  change IsCompact (tsupport (commutatorKernel .forward γ φ δ))
  exact (isCompact_closedBall (0 : Phase d) δ.1).of_isClosed_subset
    (isClosed_tsupport _)
    (commutatorKernel_support .forward γ φ hφ δ)

/-- The comparison step in the proof of Lemma (ca:lem:pde-kinetic-evolution); the product-kernel
approximate identity and mean-zero commutator convergence. -/
theorem comparisonKernelConvergence {d : ℕ} (γ : ℝ) (_hγ : 0 < γ)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (θ : ℕ → ℝ → ℝ) (δ : ℕ → {δ : ℝ // 0 < δ})
    (hδ : Tendsto (fun n => (δ n).1) atTop (𝓝 0))
    (hθ : ∀ n, ContDiff ℝ ∞ (θ n) ∧ HasCompactSupport (θ n) ∧
      (∀ t, 0 ≤ θ n t) ∧ tsupport (θ n) ⊆ Metric.closedBall 0 (δ n).1 ∧
      (∫ t, θ n t) = 1) :
    let k := fun n (z : ℝ × Phase d) => θ n z.1 * phaseMollifier φ (δ n) z.2
    let l := fun n (z : ℝ × Phase d) =>
      θ n z.1 * commutatorKernel .forward γ φ (δ n) z.2
    (∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (f : ℝ × Phase d → F), MemLp f 2 volume →
      Tendsto (fun n => eLpNorm
        (fun z => (∫ y, k n (z - y) • f y) - f z) 2 volume) atTop (𝓝 0)) ∧
    (∀ w : ℝ × Phase d → ℝ, MemLp w 2 volume →
      Tendsto (fun n => eLpNorm
        (fun z => ∫ y, w y * l n (z - y)) 2 volume) atTop (𝓝 0)) := by
  let k : ℕ → ℝ × Phase d → ℝ := fun n z =>
    θ n z.1 * phaseMollifier φ (δ n) z.2
  let l : ℕ → ℝ × Phase d → ℝ := fun n z =>
    θ n z.1 * commutatorKernel .forward γ φ (δ n) z.2
  change
    (∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (f : ℝ × Phase d → F), MemLp f 2 volume →
      Tendsto (fun n => eLpNorm
        (fun z => (∫ y, k n (z - y) • f y) - f z) 2 volume) atTop (𝓝 0)) ∧
    (∀ w : ℝ × Phase d → ℝ, MemLp w 2 volume →
      Tendsto (fun n => eLpNorm
        (fun z => ∫ y, w y * l n (z - y)) 2 volume) atTop (𝓝 0))
  obtain ⟨C₀, _, hC₀bound⟩ := commutatorKernel_uniformL1 γ φ hφ
  have hphaseMass (n : ℕ) :
      ∫ x, phaseMollifier φ (δ n) x ∂volume = 1 :=
    comparisonKernelConvergence_phaseMass φ hφ (δ n)
  have hphaseNonneg (n : ℕ) (x : Phase d) :
      0 ≤ phaseMollifier φ (δ n) x :=
    comparisonKernelConvergence_phaseNonneg φ hφ (δ n) x
  have hkInt (n : ℕ) : Integrable (k n) volume := by
    have ht : Integrable (θ n) volume :=
      (hθ n).1.continuous.integrable_of_hasCompactSupport (hθ n).2.1
    have hxTest := phaseMollifier_isPhaseTest_and_support φ hφ (δ n)
    have hx : Integrable (phaseMollifier φ (δ n)) volume :=
      hxTest.1.1.continuous.integrable_of_hasCompactSupport hxTest.1.2
    rw [Measure.volume_eq_prod ℝ (Phase d)]
    simpa [k] using ht.mul_prod hx
  have hlInt (n : ℕ) : Integrable (l n) volume := by
    have ht : Integrable (θ n) volume :=
      (hθ n).1.continuous.integrable_of_hasCompactSupport (hθ n).2.1
    have hxC : Continuous (commutatorKernel .forward γ φ (δ n)) :=
      comparisonKernelConvergence_commutatorContinuous γ φ hφ (δ n)
    have hxS : HasCompactSupport (commutatorKernel .forward γ φ (δ n)) :=
      comparisonKernelConvergence_commutatorHasCompactSupport γ φ hφ (δ n)
    have hx : Integrable (commutatorKernel .forward γ φ (δ n)) volume :=
      hxC.integrable_of_hasCompactSupport hxS
    rw [Measure.volume_eq_prod ℝ (Phase d)]
    simpa [l] using ht.mul_prod hx
  have hkMass (n : ℕ) : ∫ z, k n z ∂volume = 1 := by
    rw [Measure.volume_eq_prod ℝ (Phase d)]
    calc
      ∫ z, θ n z.1 * phaseMollifier φ (δ n) z.2 ∂(volume.prod volume) =
          (∫ t, θ n t ∂volume) * ∫ x, phaseMollifier φ (δ n) x ∂volume :=
        integral_prod_mul _ _
      _ = 1 := by rw [(hθ n).2.2.2.2, hphaseMass n]; norm_num
  have hkNorm (n : ℕ) : ∫ z, ‖k n z‖ ∂volume = 1 := by
    calc
      ∫ z, ‖k n z‖ ∂volume =
          ∫ z : ℝ × Phase d,
            |θ n z.1| * |phaseMollifier φ (δ n) z.2| ∂volume := by
        have hpoint (z : ℝ × Phase d) :
            ‖k n z‖ = |θ n z.1| * |phaseMollifier φ (δ n) z.2| := by
          simp [k]
        exact integral_congr_ae (ae_of_all _ hpoint)
      _ = (∫ t, |θ n t| ∂volume) *
          ∫ x, |phaseMollifier φ (δ n) x| ∂volume := by
        rw [Measure.volume_eq_prod ℝ (Phase d)]
        exact integral_prod_mul (L := ℝ) (μ := (volume : Measure ℝ))
          (ν := (volume : Measure (Phase d)))
          (f := fun t : ℝ => |θ n t|)
          (g := fun x : Phase d => |phaseMollifier φ (δ n) x|)
      _ = 1 := by
        have hθabs : ∫ t, |θ n t| ∂volume = 1 := by
          calc
            ∫ t, |θ n t| ∂volume = ∫ t, θ n t ∂volume := by
              exact integral_congr_ae (ae_of_all _ fun t =>
                abs_of_nonneg ((hθ n).2.2.1 t))
            _ = 1 := (hθ n).2.2.2.2
        have hphaseAbs : ∫ x, |phaseMollifier φ (δ n) x| ∂volume = 1 := by
          calc
            ∫ x, |phaseMollifier φ (δ n) x| ∂volume =
                ∫ x, phaseMollifier φ (δ n) x ∂volume := by
              exact integral_congr_ae (ae_of_all _ fun x =>
                abs_of_nonneg (hphaseNonneg n x))
            _ = 1 := hphaseMass n
        rw [hθabs, hphaseAbs]
        norm_num
  have hlMass (n : ℕ) : ∫ z, l n z ∂volume = 0 := by
    rw [Measure.volume_eq_prod ℝ (Phase d)]
    calc
      ∫ z, θ n z.1 * commutatorKernel .forward γ φ (δ n) z.2 ∂(volume.prod volume) =
          (∫ t, θ n t ∂volume) *
            ∫ x, commutatorKernel .forward γ φ (δ n) x ∂volume :=
        integral_prod_mul _ _
      _ = 0 := by
        rw [(hθ n).2.2.2.2,
          commutatorKernel_meanZero .forward γ φ hφ (δ n)]
        norm_num
  have hlNorm (n : ℕ) : ∫ z, ‖l n z‖ ∂volume ≤ C₀ := by
    calc
      ∫ z, ‖l n z‖ ∂volume =
          ∫ z : ℝ × Phase d, |θ n z.1| *
            |commutatorKernel .forward γ φ (δ n) z.2| ∂volume := by
        have hpoint (z : ℝ × Phase d) :
            ‖l n z‖ = |θ n z.1| *
              |commutatorKernel .forward γ φ (δ n) z.2| := by
          simp [l]
        exact integral_congr_ae (ae_of_all _ hpoint)
      _ = (∫ t, |θ n t| ∂volume) *
          ∫ x, |commutatorKernel .forward γ φ (δ n) x| ∂volume := by
        rw [Measure.volume_eq_prod ℝ (Phase d)]
        exact integral_prod_mul (L := ℝ) (μ := (volume : Measure ℝ))
          (ν := (volume : Measure (Phase d)))
          (f := fun t : ℝ => |θ n t|)
          (g := fun x : Phase d =>
            |commutatorKernel .forward γ φ (δ n) x|)
      _ ≤ C₀ := by
        have hθabs : ∫ t, |θ n t| ∂volume = 1 := by
          calc
            ∫ t, |θ n t| ∂volume = ∫ t, θ n t ∂volume := by
              exact integral_congr_ae (ae_of_all _ fun t =>
                abs_of_nonneg ((hθ n).2.2.1 t))
            _ = 1 := (hθ n).2.2.2.2
        rw [hθabs, one_mul]
        exact hC₀bound .forward (δ n)
  have hkSupport (n : ℕ) :
      Function.support (k n) ⊆ Metric.closedBall 0 (δ n).1 := by
    apply comparisonKernelConvergence_prodSupport
    · exact (hθ n).2.2.2.1
    · exact (phaseMollifier_isPhaseTest_and_support φ hφ (δ n)).2.1
  have hlSupport (n : ℕ) :
      Function.support (l n) ⊆ Metric.closedBall 0 (δ n).1 := by
    apply comparisonKernelConvergence_prodSupport
    · exact (hθ n).2.2.2.1
    · exact commutatorKernel_support .forward γ φ hφ (δ n)
  have hkNormLe (n : ℕ) : ∫ z, ‖k n z‖ ∂volume ≤ 1 := by
    rw [hkNorm n]
  constructor
  · intro F _ _ _ f hf
    have hconv := comparisonSignedKernelLimit (f := f) (hf := hf) (k := k)
      (a := fun n => (δ n).1) (m := 1) (C := 1) hkInt hkMass hkNormLe hkSupport hδ
    simpa only [one_smul] using hconv
  · intro w hw
    have hconv := comparisonSignedKernelLimit (f := w) (hf := hw) (k := l)
      (a := fun n => (δ n).1) (m := 0) (C := C₀) hlInt hlMass hlNorm hlSupport hδ
    simpa only [smul_eq_mul, mul_comm, mul_zero, sub_zero] using hconv

end GKEK.Internal.Cauchy
