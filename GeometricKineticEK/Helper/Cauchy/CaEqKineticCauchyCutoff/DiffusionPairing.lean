/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyCutoff.PhaseDifferentialData

import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Lebesgue pairing for the momentum diffusion term
-/

@[expose] public noncomputable section

open MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff Distributions Laplacian

namespace GKEK.Internal.Cauchy

private theorem cauchySecondDirectionalContinuous {d : ℕ} (f : Phase d → ℝ)
    (hf : ContDiff ℝ ∞ f) (v : Phase d) :
    Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ f y v) x v) := by
  have hf' : ContDiff ℝ 1 (fun x => fderiv ℝ f x v) :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  exact (hf'.continuous_fderiv (by norm_num)).clm_apply continuous_const

private theorem cauchyDirectionalSecond_eq_iterated {d : ℕ} (f : Phase d → ℝ)
    (hf : ContDiff ℝ ∞ f) (x v : Phase d) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x v =
      iteratedFDeriv ℝ 2 f x ![v, v] := by
  have hc : DifferentiableAt ℝ (fun y => fderiv ℝ f y) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  have hu : DifferentiableAt ℝ (fun _ : Phase d => v) x := differentiableAt_const v
  calc
    fderiv ℝ (fun y => fderiv ℝ f y v) x v =
        (fderiv ℝ (fun y => fderiv ℝ f y) x v) v := by
      rw [fderiv_clm_apply hc hu]
      simp [fderiv_const_apply]
    _ = iteratedFDeriv ℝ 2 f x ![v, v] := by
      rw [iteratedFDeriv_two_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- A step in the proof of equation (ca:eq:kinetic-cauchy-cutoff); the momentum Laplacian is
symmetric under the phase Lebesgue pairing. -/
theorem kineticCauchyLebesgueDiffusionPairing {d : ℕ} (g ψ : Phase d → ℝ)
    (hg : IsPhaseTest g) (hψ : IsPhaseTest ψ) :
    let D : (Phase d → ℝ) → Phase d → ℝ := fun f x =>
      GKEK.lapP (fun z => f z.2) (0, x)
    (∫ x, D g x * ψ x ∂volume) = ∫ x, g x * D ψ x ∂volume := by
  change (∫ x, GKEK.lapP (fun z => g z.2) (0, x) * ψ x ∂volume) =
    ∫ x, g x * GKEK.lapP (fun z => ψ z.2) (0, x) ∂volume
  let v : Fin d → Phase d := fun i => Phase.mk 0 (EuclideanSpace.single i 1)
  let Δg : Phase d → ℝ := fun x => GKEK.lapP (fun z => g z.2) (0, x)
  let Δψ : Phase d → ℝ := fun x => GKEK.lapP (fun z => ψ z.2) (0, x)
  have hdataG := kineticCauchyPhaseDifferentialData g hg
  have hdataψ := kineticCauchyPhaseDifferentialData ψ hψ
  dsimp only at hdataG hdataψ
  have hΔgContinuous : Continuous Δg := by
    simpa only [Δg] using hdataG.2.2.1
  have hΔψContinuous : Continuous Δψ := by
    simpa only [Δψ] using hdataψ.2.2.1
  have _hpairedGIntegrable : Integrable (fun x => Δg x * ψ x) volume :=
    (hΔgContinuous.mul hψ.1.continuous).integrable_of_hasCompactSupport (hψ.2.mul_left)
  have _hpairedψIntegrable : Integrable (fun x => g x * Δψ x) volume := by
    have hcomm : Integrable (fun x => Δψ x * g x) volume :=
      (hΔψContinuous.mul hg.1.continuous).integrable_of_hasCompactSupport (hg.2.mul_left)
    simpa only [mul_comm] using hcomm
  have hDg (x : Phase d) : Δg x =
      ∑ i : Fin d, fderiv ℝ (fun y => fderiv ℝ g y (v i)) x (v i) := by
    change GKEK.lapP (fun z => g z.2) (0, x) = _
    rw [lapP_eq_sum_iteratedFDeriv g (hg.1.of_le (by norm_num)) x]
    apply Finset.sum_congr rfl
    intro i hi
    exact (cauchyDirectionalSecond_eq_iterated g hg.1 x (v i)).symm
  have hDψ (x : Phase d) : Δψ x =
      ∑ i : Fin d, fderiv ℝ (fun y => fderiv ℝ ψ y (v i)) x (v i) := by
    change GKEK.lapP (fun z => ψ z.2) (0, x) = _
    rw [lapP_eq_sum_iteratedFDeriv ψ (hψ.1.of_le (by norm_num)) x]
    apply Finset.sum_congr rfl
    intro i hi
    exact (cauchyDirectionalSecond_eq_iterated ψ hψ.1 x (v i)).symm
  have hleftInt (i : Fin d) : Integrable
      (fun x => fderiv ℝ (fun y => fderiv ℝ g y (v i)) x (v i) * ψ x) volume := by
    exact ((cauchySecondDirectionalContinuous g hg.1 (v i)).mul hψ.1.continuous)
      |>.integrable_of_hasCompactSupport (hψ.2.mul_left)
  have hrightInt (i : Fin d) : Integrable
      (fun x => g x * fderiv ℝ (fun y => fderiv ℝ ψ y (v i)) x (v i)) volume := by
    have hcomm : Integrable
        (fun x => fderiv ℝ (fun y => fderiv ℝ ψ y (v i)) x (v i) * g x) volume :=
      ((cauchySecondDirectionalContinuous ψ hψ.1 (v i)).mul hg.1.continuous)
        |>.integrable_of_hasCompactSupport (hg.2.mul_left)
    simpa only [mul_comm] using hcomm
  let φ : 𝓓((⊤ : Opens (Phase d)), ℝ) := ⟨g, hg.1, hg.2, subset_univ _⟩
  have hparts (i : Fin d) :
      (∫ x, fderiv ℝ (fun y => fderiv ℝ g y (v i)) x (v i) * ψ x ∂volume) =
      ∫ x, g x * fderiv ℝ (fun y => fderiv ℝ ψ y (v i)) x (v i) ∂volume := by
    have hψC2 : ContDiff ℝ 2 ψ := hψ.1.of_le (by norm_num)
    have hGreen :=
      ContDiffOn.integral_fderiv_fderiv_smul_eq_integral_smul_fderiv_fderiv
        (μ := volume) hψC2.contDiffOn φ (v i)
    simpa [φ, smul_eq_mul] using hGreen
  calc
    (∫ x, Δg x * ψ x ∂volume) =
        ∫ x, (∑ i : Fin d,
          fderiv ℝ (fun y => fderiv ℝ g y (v i)) x (v i) * ψ x) ∂volume := by
      congr 1
      funext x
      rw [hDg x, Finset.sum_mul]
    _ = ∑ i : Fin d, ∫ x,
        fderiv ℝ (fun y => fderiv ℝ g y (v i)) x (v i) * ψ x ∂volume :=
      integral_finsetSum _ (fun i _ => hleftInt i)
    _ = ∑ i : Fin d, ∫ x,
        g x * fderiv ℝ (fun y => fderiv ℝ ψ y (v i)) x (v i) ∂volume := by
      exact Finset.sum_congr rfl (fun i _ => hparts i)
    _ = ∫ x, (∑ i : Fin d,
        g x * fderiv ℝ (fun y => fderiv ℝ ψ y (v i)) x (v i)) ∂volume := by
      rw [integral_finsetSum _ (fun i _ => hrightInt i)]
    _ = ∫ x, g x * Δψ x ∂volume := by
      congr 1
      funext x
      rw [hDψ x, Finset.mul_sum]

end GKEK.Internal.Cauchy

end
