/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCutoffApproximation
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyCutoff.SmoothLebesguePairing
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyCutoff.LebesguePairingLimit
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Operator identities for Hamiltonian cutoffs
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Laplacian Convolution

namespace GKEK.Internal.Cauchy

private theorem kineticCauchyCutoffProfileMomentumGradient {d : ℕ}
    (χ₀ : ℝ → ℝ) (hχsmooth : ContDiff ℝ ∞ χ₀)
    (U : Pos d → ℝ) (R : ℝ) (hR : 0 < R) (x : Phase d) :
    GKEK.gradP (fun z => GKEK.hamiltonianCutoff χ₀ U R z.2) (0, x) =
      (deriv χ₀ (ham U x / R) / R) • x.p := by
  change gradient
    (fun p : Pos d => χ₀ ((U x.q + ‖p‖ ^ 2 / 2) / R)) x.p = _
  let g : Pos d → ℝ := fun p => (U x.q + ‖p‖ ^ 2 / 2) / R
  have hg : HasGradientAt g ((R⁻¹) • x.p) x.p := by
    have h := TauCeti.hasGradientAt_mul_norm_sq_add (R⁻¹) (U x.q / R) x.p
    convert h using 1
    · ext p
      dsimp [g]
      field_simp [ne_of_gt hR]
      ring
  have hχdiff : Differentiable ℝ χ₀ := hχsmooth.differentiable (by simp)
  have hχ' : HasDerivAt χ₀ (deriv χ₀ (g x.p)) (g x.p) :=
    (hχdiff (g x.p)).hasDerivAt
  have hgrad := hχ'.comp_hasGradientAt hg |>.gradient
  have harg : g x.p = ham U x / R := by
    simp [g, ham, Phase.q, Phase.p]
  rw [harg] at hgrad
  simpa [g, Function.comp_def, div_eq_mul_inv, smul_smul, smul_eq_mul, mul_comm,
    mul_left_comm, mul_assoc, Phase.q, Phase.p, ham] using hgrad

private theorem kineticCauchyCutoffConfigurationGradient {d : ℕ}
    (V : Pos d → ℝ) (hVsmooth : ContDiff ℝ ∞ V)
    (χ₀ : ℝ → ℝ) (hχsmooth : ContDiff ℝ ∞ χ₀)
    (R : ℝ) (x : Phase d) :
    GKEK.gradQ (fun z => GKEK.hamiltonianCutoff χ₀ V R z.2) (0, x) =
      (deriv χ₀ (ham V x / R) / R) • gradient V x.q := by
  let g : Pos d → ℝ := fun q => (V q + ‖x.p‖ ^ 2 / 2) / R
  have hVgrad : HasGradientAt V (gradient V x.q) x.q :=
    (hVsmooth.differentiable (by simp) x.q).hasGradientAt
  have haff : HasDerivAt (fun t : ℝ => (t + ‖x.p‖ ^ 2 / 2) / R)
      (R⁻¹) (V x.q) := by
    have hadd := (hasDerivAt_id (V x.q)).add_const (‖x.p‖ ^ 2 / 2)
    have hmul := hadd.const_mul R⁻¹
    convert hmul using 1
    · funext t
      dsimp
      rw [div_eq_mul_inv]
      ring
    · simp
  have hg : HasGradientAt g ((R⁻¹) • gradient V x.q) x.q := by
    have hcomp := haff.comp_hasGradientAt hVgrad
    have hfun : (fun q => (q + ‖x.p‖ ^ 2 / 2) / R) ∘ V = g := by
      funext q
      rfl
    rw [← hfun]
    simpa [g] using hcomp
  have hχdiff : Differentiable ℝ χ₀ := hχsmooth.differentiable (by simp)
  have hχ' : HasDerivAt χ₀ (deriv χ₀ (g x.q)) (g x.q) :=
    (hχdiff (g x.q)).hasDerivAt
  have hcomp := hχ'.comp_hasGradientAt hg
  have hgrad : gradient (fun q : Pos d => χ₀ (g q)) x.q =
      (deriv χ₀ (g x.q) / R) • gradient V x.q := by
    calc
      gradient (fun q : Pos d => χ₀ (g q)) x.q =
          deriv χ₀ (g x.q) • ((R⁻¹) • gradient V x.q) := hcomp.gradient
      _ = (deriv χ₀ (g x.q) / R) • gradient V x.q := by
        rw [smul_smul, div_eq_mul_inv]
  change gradient (fun q : Pos d =>
    χ₀ ((V q + ‖x.p‖ ^ 2 / 2) / R)) x.q = _
  have harg : g x.q = ham V x / R := by simp [g, ham, Phase.q, Phase.p]
  simpa [g, harg] using hgrad

private theorem kineticCauchyCutoffTransportFormula {d : ℕ}
    (U V : Pos d → ℝ) (hVsmooth : ContDiff ℝ ∞ V)
    (χ₀ : ℝ → ℝ) (hχsmooth : ContDiff ℝ ∞ χ₀)
    (R : ℝ) (hR : 0 < R) (x : Phase d) :
    GKEK.Internal.Cauchy.hamiltonianTransport U
        (fun z => GKEK.hamiltonianCutoff χ₀ V R z.2) (0, x) =
      deriv χ₀ (ham V x / R) / R *
        (inner ℝ x.p (gradient V x.q) - inner ℝ (gradient U x.q) x.p) := by
  have hq := kineticCauchyCutoffConfigurationGradient V hVsmooth χ₀ hχsmooth R x
  have hp := kineticCauchyCutoffProfileMomentumGradient χ₀ hχsmooth V R hR x
  have hp' : GKEK.gradP (fun z => GKEK.hamiltonianCutoff χ₀ V R z.2) (0, x) =
      (deriv χ₀ (ham V x / R) / R) • x.p := hp
  unfold GKEK.Internal.Cauchy.hamiltonianTransport
  rw [hq, hp']
  simp only [inner_smul_right]
  ring

private theorem kineticCauchyProfileGradient {d : ℕ} (a R : ℝ) (hR : 0 < R)
    (χ₀ : ℝ → ℝ) (hχsmooth : ContDiff ℝ ∞ χ₀) (x : Pos d) :
    gradient (fun p : Pos d => χ₀ ((a + ‖p‖ ^ 2 / 2) / R)) x =
      (deriv χ₀ ((a + ‖x‖ ^ 2 / 2) / R) / R) • x := by
  let g : Pos d → ℝ := fun p => (a + ‖p‖ ^ 2 / 2) / R
  have hg : HasGradientAt g ((R⁻¹) • x) x := by
    have h := TauCeti.hasGradientAt_mul_norm_sq_add (R⁻¹) (a / R) x
    convert h using 1
    · ext p
      dsimp [g]
      field_simp [ne_of_gt hR]
      ring
  have hχdiff : Differentiable ℝ χ₀ := hχsmooth.differentiable (by simp)
  have hχ' : HasDerivAt χ₀ (deriv χ₀ (g x)) (g x) :=
    (hχdiff (g x)).hasDerivAt
  have hgrad := hχ'.comp_hasGradientAt hg |>.gradient
  have harg : g x = (a + ‖x‖ ^ 2 / 2) / R := rfl
  rw [harg] at hgrad
  simpa [g, Function.comp_def, div_eq_mul_inv, smul_smul, smul_eq_mul, mul_comm,
    mul_left_comm, mul_assoc] using hgrad

private theorem kineticCauchyLaplacianAsGradientTrace {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (x : E) :
    Δ f x = ∑ i, inner ℝ
      (fderiv ℝ (gradient f) x ((stdOrthonormalBasis ℝ E) i))
      ((stdOrthonormalBasis ℝ E) i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (stdOrthonormalBasis ℝ E)]
  apply Finset.sum_congr rfl
  intro i hi
  let v := (stdOrthonormalBasis ℝ E) i
  have hgradDiff : DifferentiableAt ℝ (gradient f) x := by
    have hgradCont : ContDiff ℝ ∞ (gradient f) := hf.gradient_right (by simp)
    exact (hgradCont.differentiable (by simp)) x
  have hfderivDiff : DifferentiableAt ℝ (fun y => fderiv ℝ f y) x := by
    have hfd : ContDiff ℝ ∞ (fderiv ℝ f) :=
      (contDiff_infty_iff_fderiv.mp hf).2
    exact (hfd.differentiable (by simp)) x
  have hEval : fderiv ℝ (fun y => fderiv ℝ f y v) x v =
      fderiv ℝ (fderiv ℝ f) x v v := by
    rw [fderiv_clm_apply hfderivDiff (differentiableAt_const (x := x) v)]
    simp
  have hFun : (fun y => fderiv ℝ f y v) =
      fun y => inner ℝ (gradient f y) v := by
    funext y
    rw [inner_gradient_left]
  have hDer := congrArg (fun a : E → ℝ => fderiv ℝ a x v) hFun
  have hIter : iteratedFDeriv ℝ 2 f x ![v, v] =
      fderiv ℝ (fderiv ℝ f) x v v := by
    rw [iteratedFDeriv_two_apply]
    rfl
  rw [hIter, ← hEval, hDer]
  rw [fderiv_inner_apply ℝ (f := gradient f) (g := fun _ => v)
    hgradDiff (differentiableAt_const (x := x) v) v]
  simp [v]

private theorem kineticCauchyCutoffProfileMomentumLaplacian {d : ℕ}
    (a R : ℝ) (hR : 0 < R) (χ₀ : ℝ → ℝ)
    (hχsmooth : ContDiff ℝ ∞ χ₀) (x : Pos d) :
    Δ (fun p : Pos d => χ₀ ((a + ‖p‖ ^ 2 / 2) / R)) x =
      deriv (deriv χ₀) ((a + ‖x‖ ^ 2 / 2) / R) * ‖x‖ ^ 2 / R ^ 2 +
        (Module.finrank ℝ (Pos d) : ℝ) *
          deriv χ₀ ((a + ‖x‖ ^ 2 / 2) / R) / R := by
  let g : Pos d → ℝ := fun p => (a + ‖p‖ ^ 2 / 2) / R
  let f : Pos d → ℝ := fun p => χ₀ (g p)
  let A : Pos d → ℝ := fun p => deriv χ₀ (g p) / R
  have hg : ContDiff ℝ ∞ g := by
    have hnormsq : ContDiff ℝ ∞ (fun p : Pos d => ‖p‖ ^ 2) := contDiff_norm_sq ℝ
    simpa [g] using (contDiff_const.add (hnormsq.div_const 2)).div_const R
  have hχder : ContDiff ℝ ∞ (deriv χ₀) :=
    (contDiff_infty_iff_deriv.mp hχsmooth).2
  have hf : ContDiff ℝ ∞ f := hχsmooth.comp hg
  have hAcont : ContDiff ℝ ∞ A := by
    simpa [A, div_eq_mul_inv] using (hχder.comp hg).div_const R
  have hAgrad : gradient A x =
      (deriv (deriv χ₀) (g x) / R ^ 2) • x := by
    have hcomp := kineticCauchyProfileGradient a R hR (deriv χ₀) hχder x
    have hscale : A = fun p => R⁻¹ • deriv χ₀ (g p) := by
      funext p
      dsimp [A]
      ring
    rw [hscale]
    change gradient (R⁻¹ • (fun p => deriv χ₀ (g p))) x = _
    have hcomp' : gradient (fun p => deriv χ₀ (g p)) x =
        (deriv (deriv χ₀) (g x) / R) • x := by
      simpa [g] using hcomp
    rw [TauCeti.gradient_const_smul, hcomp']
    rw [smul_smul]
    simp
    field_simp [ne_of_gt hR]
  have hGradFun : gradient f = fun p => A p • p := by
    funext p
    have h := kineticCauchyProfileGradient a R hR χ₀ hχsmooth p
    simpa [f, A, g] using h
  let b := stdOrthonormalBasis ℝ (Pos d)
  rw [kineticCauchyLaplacianAsGradientTrace f hf x]
  change (∑ i, inner ℝ (fderiv ℝ (gradient f) x (b i)) (b i)) = _
  have hfdGrad : fderiv ℝ (gradient f) x =
      fderiv ℝ (fun p : Pos d => A p • p) x := by rw [hGradFun]
  have hAdiff : DifferentiableAt ℝ A x := (hAcont.differentiable (by simp)) x
  have hsmul := fderiv_fun_smul hAdiff differentiableAt_id
  have hsmul' : fderiv ℝ (fun p : Pos d => A p • p) x =
      A x • fderiv ℝ id x + (fderiv ℝ A x).smulRight x := by
    simpa only [id_eq] using hsmul
  have hterm (i : Fin (Module.finrank ℝ (Pos d))) :
      inner ℝ (fderiv ℝ (gradient f) x (b i)) (b i) =
        A x + (deriv (deriv χ₀) (g x) / R ^ 2) * inner ℝ x (b i) ^ 2 := by
    rw [hfdGrad, hsmul']
    simp only [add_apply, ContinuousLinearMap.smulRight_apply]
    have hAdir : fderiv ℝ A x (b i) = inner ℝ (gradient A x) (b i) := by
      rw [inner_gradient_left]
    rw [hAdir, hAgrad, inner_add_left]
    simp [inner_smul_left, fderiv_id]
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hnorm : (∑ i, inner ℝ x (b i) ^ 2) = ‖x‖ ^ 2 := by
    simpa [inner_self_eq_norm_sq, real_inner_comm, pow_two] using
      (b.sum_inner_mul_inner x x)
  rw [hnorm]
  simp [A, g]
  ring_nf

private theorem kineticCauchyCutoffOperatorSplit {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (ψ : ℝ × Phase d → ℝ) (x : Phase d) :
    GKEK.generator U γ ε ψ (0, x) =
      GKEK.Internal.Cauchy.hamiltonianTransport U ψ (0, x) -
        γ * inner ℝ x.p (GKEK.gradP ψ (0, x)) +
        γ * ε * GKEK.lapP ψ (0, x) := by
  simp [GKEK.generator, GKEK.Internal.Cauchy.hamiltonianTransport,
    inner_add_left, inner_smul_left]
  ring

private theorem kineticCauchyCutoffAdjointSplit {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (ψ : ℝ × Phase d → ℝ) (x : Phase d) :
    GKEK.adjOp U γ ε ψ (0, x) =
      -GKEK.Internal.Cauchy.hamiltonianTransport U ψ (0, x) -
        γ * inner ℝ x.p (GKEK.gradP ψ (0, x)) +
        γ * ε * GKEK.lapP ψ (0, x) := by
  simp [GKEK.adjOp, GKEK.Internal.Cauchy.hamiltonianTransport,
    inner_sub_left, inner_smul_left]
  ring

private theorem kineticCauchyCutoffSmoothOperatorFormula {d : ℕ}
    (U V : Pos d → ℝ) (γ ε R : ℝ) (hR : 0 < R)
    (χ₀ : ℝ → ℝ) (hχsmooth : ContDiff ℝ ∞ χ₀) (x : Phase d) :
    GKEK.generator U γ ε
        (fun z => GKEK.hamiltonianCutoff χ₀ V R z.2) (0, x) =
      GKEK.Internal.Cauchy.hamiltonianTransport U
        (fun z => GKEK.hamiltonianCutoff χ₀ V R z.2) (0, x) +
        GKEK.hamiltonianCutoffLimitOperatorValue χ₀ V γ ε R x := by
  have hgrad := kineticCauchyCutoffProfileMomentumGradient χ₀ hχsmooth V R hR x
  have hlap := kineticCauchyCutoffProfileMomentumLaplacian
    (V x.q) R hR χ₀ hχsmooth x.p
  have hlapP : GKEK.lapP
      (fun z => GKEK.hamiltonianCutoff χ₀ V R z.2) (0, x) =
      deriv (deriv χ₀) (ham V x / R) * ‖x.p‖ ^ 2 / R ^ 2 +
        (Module.finrank ℝ (Pos d) : ℝ) * deriv χ₀ (ham V x / R) / R := by
    change Δ (fun p : Pos d => χ₀ ((V x.q + ‖p‖ ^ 2 / 2) / R)) x.p = _
    simpa [ham, Phase.q, Phase.p] using hlap
  have hsplit := kineticCauchyCutoffOperatorSplit U γ ε
    (fun z => GKEK.hamiltonianCutoff χ₀ V R z.2) x
  have hOU :
      -γ * inner ℝ x.p
          (GKEK.gradP (fun z => GKEK.hamiltonianCutoff χ₀ V R z.2) (0, x)) +
        γ * ε * GKEK.lapP
          (fun z => GKEK.hamiltonianCutoff χ₀ V R z.2) (0, x) =
        GKEK.hamiltonianCutoffLimitOperatorValue χ₀ V γ ε R x := by
    rw [hgrad, hlapP]
    change -γ * inner ℝ x.p
          ((deriv χ₀ ((V x.q + ‖x.p‖ ^ 2 / 2) / R) / R) • x.p) +
        γ * ε * (deriv (deriv χ₀) ((V x.q + ‖x.p‖ ^ 2 / 2) / R) *
          ‖x.p‖ ^ 2 / R ^ 2 +
          (Module.finrank ℝ (Pos d) : ℝ) *
            deriv χ₀ ((V x.q + ‖x.p‖ ^ 2 / 2) / R) / R) =
      γ * deriv χ₀ (ham V x / R) *
          ((d : ℝ) * ε - ‖x.p‖ ^ 2) / R +
        γ * ε * deriv (deriv χ₀) (ham V x / R) * ‖x.p‖ ^ 2 / R ^ 2
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [ham, Phase.q, Phase.p]
    have hdim : (Module.finrank ℝ (Pos d) : ℝ) = (d : ℝ) := by simp
    rw [hdim]
    ring_nf
  rw [hsplit]
  calc
    _ = GKEK.Internal.Cauchy.hamiltonianTransport U
        (fun z => GKEK.hamiltonianCutoff χ₀ V R z.2) (0, x) +
          (-γ * inner ℝ x.p
              (GKEK.gradP (fun z => GKEK.hamiltonianCutoff χ₀ V R z.2) (0, x)) +
            γ * ε * GKEK.lapP
              (fun z => GKEK.hamiltonianCutoff χ₀ V R z.2) (0, x)) := by ring
    _ = _ := by rw [hOU]

private theorem kineticCauchyCutoffSmoothAdjointFormula {d : ℕ}
    (U V : Pos d → ℝ) (γ ε R : ℝ) (hR : 0 < R)
    (χ₀ : ℝ → ℝ) (hχsmooth : ContDiff ℝ ∞ χ₀) (x : Phase d) :
    GKEK.adjOp U γ ε
        (fun z => GKEK.hamiltonianCutoff χ₀ V R z.2) (0, x) =
      -GKEK.Internal.Cauchy.hamiltonianTransport U
        (fun z => GKEK.hamiltonianCutoff χ₀ V R z.2) (0, x) +
        GKEK.hamiltonianCutoffLimitOperatorValue χ₀ V γ ε R x := by
  have hgrad := kineticCauchyCutoffProfileMomentumGradient χ₀ hχsmooth V R hR x
  have hlap := kineticCauchyCutoffProfileMomentumLaplacian
    (V x.q) R hR χ₀ hχsmooth x.p
  have hlapP : GKEK.lapP
      (fun z => GKEK.hamiltonianCutoff χ₀ V R z.2) (0, x) =
      deriv (deriv χ₀) (ham V x / R) * ‖x.p‖ ^ 2 / R ^ 2 +
        (Module.finrank ℝ (Pos d) : ℝ) * deriv χ₀ (ham V x / R) / R := by
    change Δ (fun p : Pos d => χ₀ ((V x.q + ‖p‖ ^ 2 / 2) / R)) x.p = _
    simpa [ham, Phase.q, Phase.p] using hlap
  have hsplit := kineticCauchyCutoffAdjointSplit U γ ε
    (fun z => GKEK.hamiltonianCutoff χ₀ V R z.2) x
  have hOU :
      -γ * inner ℝ x.p
          (GKEK.gradP (fun z => GKEK.hamiltonianCutoff χ₀ V R z.2) (0, x)) +
        γ * ε * GKEK.lapP
          (fun z => GKEK.hamiltonianCutoff χ₀ V R z.2) (0, x) =
        GKEK.hamiltonianCutoffLimitOperatorValue χ₀ V γ ε R x := by
    rw [hgrad, hlapP]
    change -γ * inner ℝ x.p
          ((deriv χ₀ ((V x.q + ‖x.p‖ ^ 2 / 2) / R) / R) • x.p) +
        γ * ε * (deriv (deriv χ₀) ((V x.q + ‖x.p‖ ^ 2 / 2) / R) *
          ‖x.p‖ ^ 2 / R ^ 2 +
          (Module.finrank ℝ (Pos d) : ℝ) *
            deriv χ₀ ((V x.q + ‖x.p‖ ^ 2 / 2) / R) / R) =
      γ * deriv χ₀ (ham V x / R) *
          ((d : ℝ) * ε - ‖x.p‖ ^ 2) / R +
        γ * ε * deriv (deriv χ₀) (ham V x / R) * ‖x.p‖ ^ 2 / R ^ 2
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [ham, Phase.q, Phase.p]
    have hdim : (Module.finrank ℝ (Pos d) : ℝ) = (d : ℝ) := by simp
    rw [hdim]
    ring_nf
  rw [hsplit]
  calc
    _ = -GKEK.Internal.Cauchy.hamiltonianTransport U
        (fun z => GKEK.hamiltonianCutoff χ₀ V R z.2) (0, x) +
          (-γ * inner ℝ x.p
              (GKEK.gradP (fun z => GKEK.hamiltonianCutoff χ₀ V R z.2) (0, x)) +
            γ * ε * GKEK.lapP
              (fun z => GKEK.hamiltonianCutoff χ₀ V R z.2) (0, x)) := by ring
    _ = _ := by rw [hOU]

private theorem kineticCauchyLipschitzExtensionOnThickening {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U)
    (K : Set (Pos d)) (hK : IsCompact K) (ρ : ℝ) :
    ∃ W : Pos d → ℝ, ∃ L : NNReal,
      LipschitzWith L W ∧ EqOn U W (Metric.cthickening (ρ + 1) K) := by
  have hthick : IsCompact (Metric.cthickening (ρ + 1) K) := hK.cthickening
  obtain ⟨L, hL⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hthick hLip.locallyLipschitzOn
  obtain ⟨W, hWlip, hW⟩ := hL.extend_real
  exact ⟨W, L, hWlip, hW⟩

private theorem kineticCauchySmoothedPotentialChangeVariable {d : ℕ}
    (ϑ U : Pos d → ℝ) (n : ℕ) (hn : 0 < n) (q : Pos d) :
    smoothedPotential ϑ U ⟨n, hn⟩ q =
      ∫ z, U (q - (n : ℝ)⁻¹ • z) * ϑ z ∂volume := by
  let a : ℝ := n
  let F : Pos d → ℝ := fun z => U (q - a⁻¹ • z) * ϑ z
  have ha : 0 < a := by dsimp [a]; exact_mod_cast hn
  have hchange := MeasureTheory.Measure.integral_comp_smul volume F a
  have hfinrank : Module.finrank ℝ (Pos d) = d := by simp
  have hchange' :
      ∫ y, F (a • y) ∂volume = (a ^ d)⁻¹ * ∫ z, F z ∂volume := by
    simpa [F, hfinrank, abs_of_pos (inv_pos.mpr (pow_pos ha _))] using hchange
  have harg (y : Pos d) : F (a • y) =
      U (q - y) * ϑ (a • y) := by
    simp [F, smul_smul, inv_mul_cancel₀ ha.ne']
  have hfactor : a ^ d * (a ^ d)⁻¹ = 1 := by
    exact mul_inv_cancel₀ (pow_ne_zero _ ha.ne')
  calc
    smoothedPotential ϑ U ⟨n, hn⟩ q =
        a ^ d * ∫ y, U (q - y) * ϑ (a • y) ∂volume := by
          rw [smoothedPotential]
          simp only [a]
          rw [← MeasureTheory.integral_const_mul]
          congr 1
          ext y
          ring
    _ = a ^ d * ∫ y, F (a • y) ∂volume := by congr 2; funext y; exact (harg y).symm
    _ = ∫ z, F z ∂volume := by rw [hchange']; field_simp
    _ = ∫ z, U (q - (n : ℝ)⁻¹ • z) * ϑ z ∂volume := by rfl

private theorem kineticCauchySmoothedPotentialSmooth {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U) (ϑ : Pos d → ℝ)
    (hϑsmooth : ContDiff ℝ ∞ ϑ) (hϑcompact : HasCompactSupport ϑ)
    (j : ℕ) :
    ContDiff ℝ ∞ (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) := by
  let n : ℝ := (↑(j + 1) : ℝ)
  let η : Pos d → ℝ := fun y => n ^ d * ϑ (n • y)
  have hn : 0 < n := by dsimp [n]; positivity
  have hηsmooth : ContDiff ℝ ∞ η := by
    dsimp [η]
    exact contDiff_const.mul (hϑsmooth.comp (contDiff_const_smul n))
  have hηcompact : HasCompactSupport η := by
    dsimp [η]
    exact (hϑcompact.comp_smul hn.ne').mul_left
  let A : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hconv : ContDiff ℝ ∞ (η ⋆[A, volume] U) :=
    hηcompact.contDiff_convolution_left A hηsmooth hLip.continuous.locallyIntegrable
  have hEq : (η ⋆[A, volume] U) =
      smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩ := by
    funext q
    simp [smoothedPotential, η, n, A, convolution_def, smul_eq_mul,
      mul_assoc, mul_comm, mul_left_comm]
  simpa only [hEq] using hconv

private theorem kineticCauchySmoothedPotentialUniformOn {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U) (ϑ : Pos d → ℝ)
    (hϑsmooth : ContDiff ℝ ∞ ϑ) (hϑcompact : HasCompactSupport ϑ)
    (hϑnonneg : ∀ q, 0 ≤ ϑ q) (hϑmass : ∫ q, ϑ q ∂volume = 1)
    (K : Set (Pos d)) (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun j q => smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩ q)
      (fun q => U q) atTop K := by
  obtain ⟨ρ, hρ, hϑsupport⟩ :=
    hϑcompact.isCompact.isBounded.subset_closedBall_lt 0 (0 : Pos d)
  obtain ⟨W, L, hWlip, hUW⟩ :=
    kineticCauchyLipschitzExtensionOnThickening U hLip K hK ρ
  have hϑcont : Continuous ϑ := hϑsmooth.continuous
  have hϑint : Integrable ϑ volume := hϑcont.integrable_of_hasCompactSupport hϑcompact
  have hnonneg : 0 ≤ (L : ℝ) * ρ := by positivity
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  obtain ⟨N, hN⟩ := exists_nat_gt (((L : ℝ) * ρ) / η)
  refine Filter.eventually_atTop.2 ⟨N, ?_⟩
  intro j hj q hq
  let n : ℝ := (↑(j + 1) : ℝ)
  have hn : 0 < n := by dsimp [n]; positivity
  have hn1 : 1 ≤ n := by dsimp [n]; norm_num
  have hinv : n⁻¹ ≤ 1 := (inv_le_one₀ hn).2 hn1
  have hchangeU := kineticCauchySmoothedPotentialChangeVariable ϑ U (j + 1)
    (Nat.succ_pos j) q
  have hchangeW := kineticCauchySmoothedPotentialChangeVariable ϑ W (j + 1)
    (Nat.succ_pos j) q
  have hqmem : q ∈ Metric.cthickening (ρ + 1) K :=
    Metric.mem_cthickening_of_dist_le q q (ρ + 1) K hq (by simp; linarith)
  have hUWq : U q = W q := hUW hqmem
  have hintEq :
      ∫ z, U (q - n⁻¹ • z) * ϑ z ∂volume =
        ∫ z, W (q - n⁻¹ • z) * ϑ z ∂volume := by
    apply integral_congr_ae
    filter_upwards [] with z
    by_cases hϑz : ϑ z = 0
    · simp [hϑz]
    · have hzts : z ∈ tsupport ϑ := subset_tsupport ϑ (Function.mem_support.mpr hϑz)
      have hzball : z ∈ Metric.closedBall 0 ρ := hϑsupport hzts
      have hznorm : ‖z‖ ≤ ρ := by simpa using hzball
      have hdist : dist (q - n⁻¹ • z) q ≤ ρ := by
        rw [dist_eq_norm]
        have hsub : q - n⁻¹ • z - q = -(n⁻¹ • z) := by abel
        rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hn)]
        calc
          n⁻¹ * ‖z‖ ≤ 1 * ρ := by
            calc
              n⁻¹ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
              _ ≤ 1 * ρ := mul_le_mul_of_nonneg_left hznorm (by norm_num)
          _ = ρ := by ring
      have hqz : q - n⁻¹ • z ∈ Metric.cthickening (ρ + 1) K :=
        Metric.mem_cthickening_of_dist_le _ q (ρ + 1) K hq (by linarith)
      simp [hUW hqz]
  have hdiffInt : Integrable
      (fun z => (W (q - n⁻¹ • z) - W q) * ϑ z) volume := by
    have hnconst : Continuous (fun _ : Pos d => (n⁻¹ : ℝ)) := continuous_const
    have hlin : Continuous (fun z : Pos d => n⁻¹ • z) := hnconst.smul continuous_id
    have harg : Continuous (fun z : Pos d => q - n⁻¹ • z) :=
      continuous_const.sub hlin
    have hcont : Continuous (fun z => (W (q - n⁻¹ • z) - W q) * ϑ z) := by
      change Continuous (fun z => (W ((fun z : Pos d => q - n⁻¹ • z) z) - W q) * ϑ z)
      exact ((hWlip.continuous.comp harg).sub continuous_const).mul hϑcont
    have hsupp : HasCompactSupport
      (fun z => (W (q - n⁻¹ • z) - W q) * ϑ z) := hϑcompact.mul_left
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hAint : Integrable (fun z => W (q - n⁻¹ • z) * ϑ z) volume := by
    have hnconst : Continuous (fun _ : Pos d => (n⁻¹ : ℝ)) := continuous_const
    have hlin : Continuous (fun z : Pos d => n⁻¹ • z) := hnconst.smul continuous_id
    have harg : Continuous (fun z : Pos d => q - n⁻¹ • z) := continuous_const.sub hlin
    exact ((hWlip.continuous.comp harg).mul hϑcont).integrable_of_hasCompactSupport
      (hϑcompact.mul_left)
  have hidentity :
      smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩ q - U q =
        ∫ z, (W (q - n⁻¹ • z) - W q) * ϑ z ∂volume := by
    rw [hchangeU, hintEq, hUWq]
    calc
      _ = (∫ z, W (q - n⁻¹ • z) * ϑ z ∂volume) -
          W q * ∫ z, ϑ z ∂volume := by
            rw [hϑmass]
            ring
      _ = ∫ z, (W (q - n⁻¹ • z) - W q) * ϑ z ∂volume := by
        calc
          _ = (∫ z, W (q - n⁻¹ • z) * ϑ z ∂volume) -
              ∫ z, W q * ϑ z ∂volume := by rw [integral_const_mul, hϑmass]
          _ = ∫ z, (W (q - n⁻¹ • z) - W q) * ϑ z ∂volume := by
            calc
              _ = ∫ z, (W (q - n⁻¹ • z) * ϑ z - W q * ϑ z) ∂volume :=
                (integral_sub hAint (hϑint.const_mul (W q))).symm
              _ = _ := by congr 1; funext z; ring
  have hpoint : ∀ z, |(W (q - n⁻¹ • z) - W q) * ϑ z| ≤
      ((L : ℝ) * ρ / n) * ϑ z := by
    intro z
    by_cases hϑz : ϑ z = 0
    · simp [hϑz]
    · have hzts : z ∈ tsupport ϑ := subset_tsupport ϑ (Function.mem_support.mpr hϑz)
      have hzball : z ∈ Metric.closedBall 0 ρ := hϑsupport hzts
      have hznorm : ‖z‖ ≤ ρ := by simpa using hzball
      have hdist : dist (q - n⁻¹ • z) q ≤ ρ / n := by
        rw [dist_eq_norm]
        have hsub : q - n⁻¹ • z - q = -(n⁻¹ • z) := by abel
        rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hn)]
        calc
          n⁻¹ * ‖z‖ ≤ n⁻¹ * ρ := mul_le_mul_of_nonneg_left hznorm (by positivity)
          _ = ρ / n := by rw [div_eq_mul_inv]; ring
      have hLipdiff := hWlip.norm_sub_le (q - n⁻¹ • z) q
      have hbound : |W (q - n⁻¹ • z) - W q| ≤ (L : ℝ) * (ρ / n) := by
        have hnorm' : ‖W (q - n⁻¹ • z) - W q‖ ≤ (L : ℝ) * (ρ / n) := by
          calc
            _ ≤ (L : ℝ) * dist (q - n⁻¹ • z) q := by simpa [dist_eq_norm] using hLipdiff
            _ ≤ (L : ℝ) * (ρ / n) := mul_le_mul_of_nonneg_left hdist (by positivity)
        simpa only [Real.norm_eq_abs] using hnorm'
      rw [abs_mul, abs_of_nonneg (hϑnonneg z)]
      have hbound' : |W (q - n⁻¹ • z) - W q| ≤ (L : ℝ) * ρ / n := by
        calc
          _ ≤ (L : ℝ) * (ρ / n) := hbound
          _ = (L : ℝ) * ρ / n := by ring
      exact mul_le_mul_of_nonneg_right hbound' (hϑnonneg z)
  have hconstint : Integrable (fun z => ((L : ℝ) * ρ / n) * ϑ z) volume :=
    hϑint.const_mul _
  have hnorm : |∫ z, (W (q - n⁻¹ • z) - W q) * ϑ z ∂volume| ≤
      (L : ℝ) * ρ / n := by
    calc
      _ ≤ ∫ z, |(W (q - n⁻¹ • z) - W q) * ϑ z| ∂volume :=
        abs_integral_le_integral_abs
      _ ≤ ∫ z, ((L : ℝ) * ρ / n) * ϑ z ∂volume :=
        integral_mono_ae hdiffInt.abs hconstint (ae_of_all _ hpoint)
      _ = (L : ℝ) * ρ / n := by rw [integral_const_mul, hϑmass]; ring
  have hcastN : (N : ℝ) ≤ n := by
    calc
      (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      _ ≤ (↑(j + 1) : ℝ) := by exact_mod_cast (Nat.le_succ j)
      _ = n := by rfl
  have hnum : (L : ℝ) * ρ < η * n := by
    have hNη : ((L : ℝ) * ρ) / η < (N : ℝ) := hN
    rw [div_lt_iff₀ hη] at hNη
    dsimp [n] at hcastN ⊢
    nlinarith
  have hfinal : (L : ℝ) * ρ / n < η := (div_lt_iff₀ hn).2 hnum
  have hdistU : dist (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩ q) (U q) < η := by
    rw [Real.dist_eq, hidentity]
    exact lt_of_le_of_lt hnorm hfinal
  simpa only [dist_comm] using hdistU

private theorem kineticCauchyGradientBoundOnCompact {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U)
    (K : Set (Pos d)) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ‖gradient U q‖ ≤ C := by
  have hlocal : ∀ q, ∃ t ∈ 𝓝 q, Bornology.IsBounded (gradient U '' t) := by
    intro q
    obtain ⟨L, s, hs, hL⟩ := hLip q
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hs
    refine ⟨Metric.ball q δ, IsOpen.mem_nhds Metric.isOpen_ball (Metric.mem_ball_self hδ), ?_⟩
    apply Metric.isBounded_closedBall.subset
    intro v hv
    rcases hv with ⟨y, hy, rfl⟩
    have hsY : s ∈ 𝓝 y := Filter.mem_of_superset
      (IsOpen.mem_nhds Metric.isOpen_ball hy) hball
    have hderiv := norm_fderiv_le_of_lipschitzOn ℝ hsY hL
    change dist (gradient U y) 0 ≤ (L : ℝ)
    rw [dist_eq_norm, sub_zero, TauCeti.norm_gradient_eq_norm_fderiv]
    exact hderiv
  have hbounded : Bornology.IsBounded (gradient U '' K) :=
    Bornology.isBounded_image_of_isLocallyBounded_of_isCompact hK hlocal
  obtain ⟨C, hCpos, hC⟩ := hbounded.subset_closedBall_lt 0 (0 : Pos d)
  refine ⟨C, hCpos.le, ?_⟩
  intro q hq
  have hq' : gradient U q ∈ Metric.closedBall 0 C := hC ⟨q, hq, rfl⟩
  simpa [Metric.mem_closedBall, dist_eq_norm] using hq'

private theorem kineticCauchySmoothedGradientBoundOnCompact {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U) (ϑ : Pos d → ℝ)
    (hϑsmooth : ContDiff ℝ ∞ ϑ) (hϑcompact : HasCompactSupport ϑ)
    (hϑnonneg : ∀ q, 0 ≤ ϑ q) (hϑmass : ∫ q, ϑ q ∂volume = 1)
    (K : Set (Pos d)) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j q, q ∈ K →
      ‖gradient (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) q‖ ≤ C := by
  obtain ⟨ρ, hρ, _hϑsupport⟩ :=
    hϑcompact.isCompact.isBounded.subset_closedBall_lt 0 (0 : Pos d)
  obtain ⟨W, L, hWlip, hUW⟩ :=
    kineticCauchyLipschitzExtensionOnThickening U hLip K hK ρ
  have hϑcont : Continuous ϑ := hϑsmooth.continuous
  have hϑint : Integrable ϑ volume := hϑcont.integrable_of_hasCompactSupport hϑcompact
  have hWjLip (j : ℕ) :
      LipschitzWith L (smoothedPotential ϑ W ⟨j + 1, Nat.succ_pos j⟩) := by
    let n : ℝ := (↑(j + 1) : ℝ)
    have hn : 0 < n := by dsimp [n]; positivity
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hInt (a : Pos d) : Integrable (fun z => W (a - n⁻¹ • z) * ϑ z) volume := by
      have hnconst : Continuous (fun _ : Pos d => (n⁻¹ : ℝ)) := continuous_const
      have hlin : Continuous (fun z : Pos d => n⁻¹ • z) := hnconst.smul continuous_id
      have harg : Continuous (fun z : Pos d => a - n⁻¹ • z) :=
        (continuous_const : Continuous (fun _ : Pos d => a)).sub hlin
      have hcont := (hWlip.continuous.comp harg).mul hϑcont
      exact hcont.integrable_of_hasCompactSupport (hϑcompact.mul_left)
    have hDiffInt : Integrable
        (fun z => (W (x - n⁻¹ • z) - W (y - n⁻¹ • z)) * ϑ z) volume := by
      have hnconst : Continuous (fun _ : Pos d => (n⁻¹ : ℝ)) := continuous_const
      have hlin : Continuous (fun z : Pos d => n⁻¹ • z) := hnconst.smul continuous_id
      have hx : Continuous (fun z : Pos d => W (x - n⁻¹ • z)) :=
        hWlip.continuous.comp (continuous_const.sub hlin)
      have hy : Continuous (fun z : Pos d => W (y - n⁻¹ • z)) :=
        hWlip.continuous.comp (continuous_const.sub hlin)
      exact ((hx.sub hy).mul hϑcont).integrable_of_hasCompactSupport (hϑcompact.mul_left)
    have hdiff :
        smoothedPotential ϑ W ⟨j + 1, Nat.succ_pos j⟩ x -
          smoothedPotential ϑ W ⟨j + 1, Nat.succ_pos j⟩ y =
        ∫ z, (W (x - n⁻¹ • z) - W (y - n⁻¹ • z)) * ϑ z ∂volume := by
      rw [kineticCauchySmoothedPotentialChangeVariable ϑ W (j + 1)
        (Nat.succ_pos j) x, kineticCauchySmoothedPotentialChangeVariable ϑ W
        (j + 1) (Nat.succ_pos j) y]
      rw [← integral_sub (hInt x) (hInt y)]
      congr 1
      funext z
      ring
    have hpoint : ∀ z,
        |(W (x - n⁻¹ • z) - W (y - n⁻¹ • z)) * ϑ z| ≤
          ((L : ℝ) * dist x y) * ϑ z := by
      intro z
      rw [abs_mul, abs_of_nonneg (hϑnonneg z)]
      have hLipxy : |W (x - n⁻¹ • z) - W (y - n⁻¹ • z)| ≤ (L : ℝ) * dist x y := by
        have harg : (x - n⁻¹ • z) - (y - n⁻¹ • z) = x - y := by abel
        calc
          _ ≤ (L : ℝ) * ‖(x - n⁻¹ • z) - (y - n⁻¹ • z)‖ := by
            simpa only [Real.norm_eq_abs] using hWlip.norm_sub_le _ _
          _ = (L : ℝ) * dist x y := by rw [harg, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_right hLipxy (hϑnonneg z)
    have hconst : Integrable (fun z => ((L : ℝ) * dist x y) * ϑ z) volume :=
      hϑint.const_mul _
    have hnorm : |∫ z, (W (x - n⁻¹ • z) - W (y - n⁻¹ • z)) * ϑ z ∂volume| ≤
        (L : ℝ) * dist x y := by
      calc
        _ ≤ ∫ z, |(W (x - n⁻¹ • z) - W (y - n⁻¹ • z)) * ϑ z| ∂volume :=
          abs_integral_le_integral_abs
        _ ≤ ∫ z, ((L : ℝ) * dist x y) * ϑ z ∂volume :=
          integral_mono_ae hDiffInt.abs hconst (ae_of_all _ hpoint)
        _ = (L : ℝ) * dist x y := by rw [integral_const_mul, hϑmass]; ring
    rw [Real.dist_eq, hdiff]
    exact hnorm
  refine ⟨(L : ℝ), L.coe_nonneg, ?_⟩
  intro j q hq
  let Uj : Pos d → ℝ := smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
  let Wj : Pos d → ℝ := smoothedPotential ϑ W ⟨j + 1, Nat.succ_pos j⟩
  have hEqBall : EqOn Uj Wj (Metric.closedBall q 1) := by
    intro q' hq'
    change smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩ q' =
      smoothedPotential ϑ W ⟨j + 1, Nat.succ_pos j⟩ q'
    rw [kineticCauchySmoothedPotentialChangeVariable ϑ U (j + 1)
      (Nat.succ_pos j) q', kineticCauchySmoothedPotentialChangeVariable ϑ W
      (j + 1) (Nat.succ_pos j) q']
    apply integral_congr_ae
    filter_upwards [] with z
    by_cases hϑz : ϑ z = 0
    · simp [hϑz]
    · have hzts : z ∈ tsupport ϑ := subset_tsupport ϑ (Function.mem_support.mpr hϑz)
      have hzball : z ∈ Metric.closedBall 0 ρ := _hϑsupport hzts
      have hzle : ‖z‖ ≤ ρ := by simpa using hzball
      have hqdist : dist q' q ≤ 1 := Metric.mem_closedBall.mp hq'
      have hn : 0 < (↑(j + 1) : ℝ) := by positivity
      have hsub : q' - (↑(j + 1 : ℕ) : ℝ)⁻¹ • z - q' =
          -((↑(j + 1 : ℕ) : ℝ)⁻¹ • z) := by abel
      have hshift1 : dist (q' - (↑(j + 1) : ℝ)⁻¹ • z) q' ≤ ρ := by
        rw [dist_eq_norm, hsub, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hn)]
        have hden : 1 ≤ (↑(j + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_add_left 1 j)
        have hinv : (↑(j + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hn).2 hden
        calc
          _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
          _ ≤ 1 * ρ := mul_le_mul_of_nonneg_left hzle (by norm_num)
          _ = ρ := by ring
      have hshift : dist (q' - (↑(j + 1) : ℝ)⁻¹ • z) q ≤ 1 + ρ := by
        calc
          dist (q' - (↑(j + 1) : ℝ)⁻¹ • z) q ≤
              dist (q' - (↑(j + 1) : ℝ)⁻¹ • z) q' + dist q' q := dist_triangle _ _ _
          _ ≤ ρ + 1 := add_le_add hshift1 hqdist
          _ = 1 + ρ := by ring
      have hthick : q' - (↑(j + 1) : ℝ)⁻¹ • z ∈ Metric.cthickening (ρ + 1) K :=
        Metric.mem_cthickening_of_dist_le _ q (ρ + 1) K hq (by simpa [add_comm] using hshift)
      have heq : U (q' - (↑(j + 1) : ℝ)⁻¹ • z) =
          W (q' - (↑(j + 1) : ℝ)⁻¹ • z) := by
        convert hUW hthick using 1
      rw [heq]
  have hEqNhds : Uj =ᶠ[𝓝 q] Wj := by
    filter_upwards [Metric.ball_mem_nhds q (by norm_num : (0 : ℝ) < 1)] with q' hq'
    exact hEqBall (Metric.mem_closedBall.mpr (Metric.mem_ball.mp hq').le)
  have hgradEq : gradient Uj q = gradient Wj q := by
    change (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ Uj q) =
      (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ Wj q)
    rw [hEqNhds.fderiv_eq]
  rw [hgradEq]
  calc
    ‖gradient Wj q‖ = ‖fderiv ℝ Wj q‖ := by
      rw [gradient]
      exact (InnerProductSpace.toDual ℝ (Pos d)).symm.norm_map _
    _ ≤ (L : ℝ) := norm_fderiv_le_of_lipschitz ℝ (hWjLip j)

private theorem kineticCauchyProfileValueUniformOnCompact {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (γ ε R : ℝ)
    (hR : 0 < R) (χ₀ : ℝ → ℝ) (hχsmooth : ContDiff ℝ ∞ χ₀)
    (ϑ : Pos d → ℝ) (hϑsmooth : ContDiff ℝ ∞ ϑ)
    (hϑcompact : HasCompactSupport ϑ) (hϑnonneg : ∀ q, 0 ≤ ϑ q)
    (hϑmass : ∫ q, ϑ q ∂volume = 1)
    (K : Set (Phase d)) (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun j x => GKEK.hamiltonianCutoffLimitOperatorValue χ₀
        (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) γ ε R x)
      (fun x => GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R x)
      atTop K := by
  have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
    exact continuous_fst.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  let Kq : Set (Pos d) := Phase.q '' K
  have hKq : IsCompact Kq := hK.image hqcont
  have hpot := kineticCauchySmoothedPotentialUniformOn U hLip ϑ hϑsmooth
    hϑcompact hϑnonneg hϑmass Kq hKq
  have hUcont : Continuous U := hLip.continuous
  obtain ⟨BU₀, hBU₀⟩ := hKq.exists_bound_of_continuousOn hUcont.continuousOn
  let BU : ℝ := max 1 BU₀
  have hBU : 0 < BU := by dsimp [BU]; positivity
  have hUbound : ∀ q ∈ Kq, |U q| ≤ BU := by
    intro q hq
    have h := hBU₀ q hq
    have habs : |U q| ≤ BU₀ := by simpa [Real.norm_eq_abs] using h
    exact habs.trans (le_max_right 1 BU₀)
  have hpcont : Continuous (Phase.p : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).2)
    exact continuous_snd.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  have hpnormcont : ContinuousOn (fun x : Phase d => ‖x.p‖) K :=
    (continuous_norm.comp hpcont).continuousOn
  obtain ⟨P₀, hP₀⟩ := hK.exists_bound_of_continuousOn hpnormcont
  let P : ℝ := max 1 P₀
  have hP : 0 < P := by dsimp [P]; positivity
  have hPbound : ∀ x ∈ K, ‖x.p‖ ≤ P := by
    intro x hx
    have h := hP₀ x hx
    have habs : |‖x.p‖| ≤ P₀ := by
      change ‖‖x.p‖‖ ≤ P₀ at h
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x.p)] using h
    rw [abs_of_nonneg (norm_nonneg _)] at habs
    exact habs.trans (le_max_right 1 P₀)
  let S : ℝ := (BU + 1 + P ^ 2 / 2) / R
  have hS : 0 < S := by dsimp [S]; positivity
  have hχder : ContDiff ℝ ∞ (deriv χ₀) :=
    (contDiff_infty_iff_deriv.mp hχsmooth).2
  have hχderder : ContDiff ℝ ∞ (deriv (deriv χ₀)) :=
    (contDiff_infty_iff_deriv.mp hχder).2
  have hIcc : IsCompact (Icc (0 : ℝ) S) := isCompact_Icc
  have hχderUC : UniformContinuousOn (deriv χ₀) (Icc (0 : ℝ) S) :=
    IsCompact.uniformContinuousOn_of_continuous hIcc hχder.continuous.continuousOn
  have hχderderUC : UniformContinuousOn (deriv (deriv χ₀)) (Icc (0 : ℝ) S) :=
    IsCompact.uniformContinuousOn_of_continuous hIcc hχderder.continuous.continuousOn
  have hpcont' : ContinuousOn (fun x : Phase d => ‖x.p‖) K := hpnormcont
  have hcoef1cont : ContinuousOn
      (fun x : Phase d => |γ * ((d : ℝ) * ε - ‖x.p‖ ^ 2) / R|) K := by
    fun_prop
  have hcoef2cont : ContinuousOn
      (fun x : Phase d => |γ * ε * ‖x.p‖ ^ 2 / R ^ 2|) K := by
    fun_prop
  obtain ⟨A₁₀, hA₁₀⟩ := hK.exists_bound_of_continuousOn hcoef1cont
  obtain ⟨A₂₀, hA₂₀⟩ := hK.exists_bound_of_continuousOn hcoef2cont
  let A₁ : ℝ := max 1 A₁₀
  let A₂ : ℝ := max 1 A₂₀
  have hA₁ : 0 ≤ A₁ := by dsimp [A₁]; positivity
  have hA₂ : 0 ≤ A₂ := by dsimp [A₂]; positivity
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  let ξ : ℝ := η / (2 * (A₁ + A₂ + 1))
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  obtain ⟨δ₁, hδ₁, hmod₁⟩ := Metric.uniformContinuousOn_iff.mp hχderUC ξ hξ
  obtain ⟨δ₂, hδ₂, hmod₂⟩ := Metric.uniformContinuousOn_iff.mp hχderderUC ξ hξ
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let δU : ℝ := min 1 (R * δ)
  have hδU : 0 < δU := by dsimp [δU]; positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 <|
    (Metric.tendstoUniformlyOn_iff.mp hpot) δU hδU
  refine Filter.eventually_atTop.2 ⟨N, ?_⟩
  intro j hj x hx
  let Uj : Pos d → ℝ := smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
  have hq : x.q ∈ Kq := ⟨x, hx, rfl⟩
  have hUdiff : dist (Uj x.q) (U x.q) < δU := by
    simpa only [dist_comm] using hN j hj x.q hq
  have hUj0 : 0 ≤ Uj x.q := by
    dsimp [Uj, smoothedPotential]
    apply integral_nonneg
    intro y
    exact mul_nonneg (mul_nonneg (hU0 _) (by positivity)) (hϑnonneg _)
  have hUbound' : U x.q ≤ BU := by
    have h := hUbound x.q hq
    exact le_trans (le_abs_self _) h
  have hUjbound : Uj x.q ≤ BU + 1 := by
    have hdist : |Uj x.q - U x.q| < 1 := by
      have h := hUdiff
      rw [Real.dist_eq] at h
      exact lt_of_lt_of_le h (min_le_left _ _)
    have hle : Uj x.q - U x.q ≤ |Uj x.q - U x.q| := le_abs_self _
    linarith
  have hsJ : 0 ≤ ham Uj x / R := by
    rw [ham]
    exact div_nonneg (add_nonneg hUj0 (by positivity)) hR.le
  have hs : 0 ≤ ham U x / R := by
    rw [ham]
    exact div_nonneg (add_nonneg (hU0 x.q) (by positivity)) hR.le
  have hsJle : ham Uj x / R ≤ S := by
    rw [ham]
    have hp := hPbound x hx
    dsimp [S]
    apply (div_le_div_iff_of_pos_right hR).2
    have hp2 : ‖x.p‖ ^ 2 ≤ P ^ 2 := by
      have hnorm : 0 ≤ ‖x.p‖ := norm_nonneg _
      have hPnonneg : 0 ≤ P := hP.le
      nlinarith [sq_nonneg (P - ‖x.p‖)]
    nlinarith
  have hsle : ham U x / R ≤ S := by
    rw [ham]
    have hp := hPbound x hx
    dsimp [S]
    apply (div_le_div_iff_of_pos_right hR).2
    have hp2 : ‖x.p‖ ^ 2 ≤ P ^ 2 := by
      have hnorm : 0 ≤ ‖x.p‖ := norm_nonneg _
      have hPnonneg : 0 ≤ P := hP.le
      nlinarith [sq_nonneg (P - ‖x.p‖)]
    nlinarith
  have hargDist : dist (ham Uj x / R) (ham U x / R) < δ := by
    rw [Real.dist_eq]
    have harg : ham Uj x / R - ham U x / R =
        (Uj x.q - U x.q) / R := by simp [ham]; ring
    rw [harg, abs_div, abs_of_pos hR]
    have hpotlt : dist (Uj x.q) (U x.q) < R * δ :=
      lt_of_lt_of_le hUdiff (min_le_right _ _)
    have hpotabs : |Uj x.q - U x.q| < R * δ := by simpa [Real.dist_eq] using hpotlt
    exact (div_lt_iff₀ hR).2 (by simpa [mul_comm] using hpotabs)
  have hsJmem : ham Uj x / R ∈ Icc (0 : ℝ) S := ⟨hsJ, hsJle⟩
  have hsmem : ham U x / R ∈ Icc (0 : ℝ) S := ⟨hs, hsle⟩
  have hderivDiff : |deriv χ₀ (ham Uj x / R) -
      deriv χ₀ (ham U x / R)| < ξ := by
    have h := hmod₁ _ hsJmem _ hsmem (hargDist.trans_le (min_le_left _ _))
    simpa [Real.dist_eq, abs_sub_comm] using h
  have hsecondDiff : |deriv (deriv χ₀) (ham Uj x / R) -
      deriv (deriv χ₀) (ham U x / R)| < ξ := by
    have h := hmod₂ _ hsJmem _ hsmem (hargDist.trans_le (min_le_right _ _))
    simpa [Real.dist_eq, abs_sub_comm] using h
  have hcoeff₁ : |γ * ((d : ℝ) * ε - ‖x.p‖ ^ 2) / R| ≤ A₁ := by
    have h := hA₁₀ x hx
    have habs : |γ * ((d : ℝ) * ε - ‖x.p‖ ^ 2) / R| ≤ A₁₀ := by
      simpa [Real.norm_eq_abs, abs_abs] using h
    exact habs.trans (le_max_right 1 A₁₀)
  have hcoeff₂ : |γ * ε * ‖x.p‖ ^ 2 / R ^ 2| ≤ A₂ := by
    have h := hA₂₀ x hx
    have habs : |γ * ε * ‖x.p‖ ^ 2 / R ^ 2| ≤ A₂₀ := by
      simpa [Real.norm_eq_abs, abs_abs] using h
    exact habs.trans (le_max_right 1 A₂₀)
  have hdiff :
      GKEK.hamiltonianCutoffLimitOperatorValue χ₀ (Uj) γ ε R x -
        GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R x =
      (γ * ((d : ℝ) * ε - ‖x.p‖ ^ 2) / R) *
          (deriv χ₀ (ham Uj x / R) - deriv χ₀ (ham U x / R)) +
        (γ * ε * ‖x.p‖ ^ 2 / R ^ 2) *
          (deriv (deriv χ₀) (ham Uj x / R) -
            deriv (deriv χ₀) (ham U x / R)) := by
    simp [GKEK.hamiltonianCutoffLimitOperatorValue, Uj, ham]
    ring
  have hbound :
      |GKEK.hamiltonianCutoffLimitOperatorValue χ₀ (Uj) γ ε R x -
        GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R x| < η := by
    rw [hdiff]
    calc
      _ ≤ |γ * ((d : ℝ) * ε - ‖x.p‖ ^ 2) / R *
            (deriv χ₀ (ham Uj x / R) - deriv χ₀ (ham U x / R))| +
          |γ * ε * ‖x.p‖ ^ 2 / R ^ 2 *
            (deriv (deriv χ₀) (ham Uj x / R) -
              deriv (deriv χ₀) (ham U x / R))| := abs_add_le _ _
      _ = |γ * ((d : ℝ) * ε - ‖x.p‖ ^ 2) / R| *
            |deriv χ₀ (ham Uj x / R) - deriv χ₀ (ham U x / R)| +
          |γ * ε * ‖x.p‖ ^ 2 / R ^ 2| *
            |deriv (deriv χ₀) (ham Uj x / R) -
              deriv (deriv χ₀) (ham U x / R)| := by rw [abs_mul, abs_mul]
      _ ≤ A₁ * ξ + A₂ * ξ := add_le_add
        (mul_le_mul hcoeff₁ hderivDiff.le (abs_nonneg _) hA₁)
        (mul_le_mul hcoeff₂ hsecondDiff.le (abs_nonneg _) hA₂)
      _ < η := by
        dsimp [ξ]
        have hden : 0 < 2 * (A₁ + A₂ + 1) := by positivity
        field_simp [ne_of_gt hden]
        nlinarith [hA₁, hA₂, hη]
  rw [Real.dist_eq, abs_sub_comm]
  exact hbound

private theorem kineticCauchyProfileDerivativeBounds
    (χ₀ : ℝ → ℝ) (hχsmooth : ContDiff ℝ ∞ χ₀)
    (hχzero : ∀ s, 2 ≤ s → χ₀ s = 0) :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      ∀ s, 0 ≤ s → |deriv χ₀ s| ≤ M₁ ∧
        |deriv (deriv χ₀) s| ≤ M₂ := by
  have hχder : ContDiff ℝ ∞ (deriv χ₀) :=
    (contDiff_infty_iff_deriv.mp hχsmooth).2
  have hχderder : ContDiff ℝ ∞ (deriv (deriv χ₀)) :=
    (contDiff_infty_iff_deriv.mp hχder).2
  let I : Set ℝ := Icc 0 3
  have hI : IsCompact I := isCompact_Icc
  obtain ⟨B₁, hB₁⟩ := hI.exists_bound_of_continuousOn hχder.continuous.continuousOn
  obtain ⟨B₂, hB₂⟩ := hI.exists_bound_of_continuousOn hχderder.continuous.continuousOn
  let M₁ : ℝ := max 1 B₁
  let M₂ : ℝ := max 1 B₂
  have hM₁ : 0 ≤ M₁ := by dsimp [M₁]; positivity
  have hM₂ : 0 ≤ M₂ := by dsimp [M₂]; positivity
  have hderiv_zero (s : ℝ) (hs : 3 < s) : deriv χ₀ s = 0 := by
    have hlocal : χ₀ =ᶠ[𝓝 s] (fun _ : ℝ => 0) := by
      filter_upwards [Metric.ball_mem_nhds s (by linarith : 0 < s - 2)] with t ht
      have hdist : |t - s| < s - 2 := by simpa [Real.dist_eq] using ht
      have hst : 2 ≤ t := by
        have := abs_lt.mp hdist
        linarith
      exact hχzero t hst
    have h := hlocal.deriv_eq
    simpa using h
  have hsecond_zero (s : ℝ) (hs : 3 < s) : deriv (deriv χ₀) s = 0 := by
    have hlocal : deriv χ₀ =ᶠ[𝓝 s] (fun _ : ℝ => 0) := by
      filter_upwards [Metric.ball_mem_nhds s (by linarith : 0 < s - 3)] with t ht
      have hdist : |t - s| < s - 3 := by simpa [Real.dist_eq] using ht
      have hst : 3 < t := by
        have := abs_lt.mp hdist
        linarith
      simp [hderiv_zero t hst]
    have h := hlocal.deriv_eq
    simpa using h
  refine ⟨M₁, M₂, hM₁, hM₂, ?_⟩
  intro s hs
  constructor
  · by_cases h : s ≤ 3
    · have hsI : s ∈ I := ⟨hs, h⟩
      have hb := hB₁ s hsI
      have habs : |deriv χ₀ s| ≤ B₁ := by simpa [Real.norm_eq_abs] using hb
      exact habs.trans (le_max_right 1 B₁)
    · rw [hderiv_zero s (lt_of_not_ge h), abs_zero]
      exact hM₁
  · by_cases h : s ≤ 3
    · have hsI : s ∈ I := ⟨hs, h⟩
      have hb := hB₂ s hsI
      have habs : |deriv (deriv χ₀) s| ≤ B₂ := by simpa [Real.norm_eq_abs] using hb
      exact habs.trans (le_max_right 1 B₂)
    · rw [hsecond_zero s (lt_of_not_ge h), abs_zero]
      exact hM₂

private theorem kineticCauchySmoothedPotentialNonneg {d : ℕ}
    (U : Pos d → ℝ) (hU0 : ∀ q, 0 ≤ U q) (ϑ : Pos d → ℝ)
    (hϑnonneg : ∀ q, 0 ≤ ϑ q) (j : ℕ) (q : Pos d) :
    0 ≤ smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩ q := by
  rw [smoothedPotential]
  exact integral_nonneg fun y =>
    mul_nonneg (mul_nonneg (hU0 (q - y)) (by positivity))
      (hϑnonneg (((j + 1 : ℕ) : ℝ) • y))

private theorem kineticCauchyOperatorImagesUniformBoundOnCompact {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (γ ε R : ℝ) (hR : 0 < R)
    (χ₀ : ℝ → ℝ) (hχsmooth : ContDiff ℝ ∞ χ₀)
    (hχzero : ∀ s, 2 ≤ s → χ₀ s = 0)
    (ϑ : Pos d → ℝ) (hϑsmooth : ContDiff ℝ ∞ ϑ)
    (hϑcompact : HasCompactSupport ϑ) (hϑnonneg : ∀ q, 0 ≤ ϑ q)
    (hϑmass : ∫ q, ϑ q ∂volume = 1)
    (K : Set (Phase d)) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j x, x ∈ K →
      |GKEK.generator U γ ε
        (fun z => GKEK.hamiltonianCutoff χ₀
          (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R z.2) (0, x)| +
      |GKEK.adjOp U γ ε
        (fun z => GKEK.hamiltonianCutoff χ₀
          (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R z.2) (0, x)| ≤ C := by
  have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
    exact continuous_fst.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  let Kq : Set (Pos d) := Phase.q '' K
  have hKq : IsCompact Kq := hK.image hqcont
  have hpcont : Continuous (Phase.p : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).2)
    exact continuous_snd.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  obtain ⟨P₀, hP₀⟩ := hK.exists_bound_of_continuousOn
    ((continuous_norm.comp hpcont).continuousOn)
  let P : ℝ := max 1 P₀
  have hP : 0 < P := by dsimp [P]; positivity
  have hPbound : ∀ x ∈ K, ‖x.p‖ ≤ P := by
    intro x hx
    have h := hP₀ x hx
    change ‖‖x.p‖‖ ≤ P₀ at h
    have habs : |‖x.p‖| ≤ P₀ := by
      simpa only [Real.norm_eq_abs] using h
    rw [abs_of_nonneg (norm_nonneg _)] at habs
    exact habs.trans (le_max_right 1 P₀)
  obtain ⟨CU, hCU, hUgrad⟩ := kineticCauchyGradientBoundOnCompact U hLip Kq hKq
  obtain ⟨Cj, hCj, hUjgrad⟩ := kineticCauchySmoothedGradientBoundOnCompact
    U hLip ϑ hϑsmooth hϑcompact hϑnonneg hϑmass Kq hKq
  obtain ⟨M₁, M₂, hM₁, hM₂, hM⟩ :=
    kineticCauchyProfileDerivativeBounds χ₀ hχsmooth hχzero
  have hc₁cont : ContinuousOn
      (fun x : Phase d => |γ * ((d : ℝ) * ε - ‖x.p‖ ^ 2) / R|) K := by fun_prop
  have hc₂cont : ContinuousOn
      (fun x : Phase d => |γ * ε * ‖x.p‖ ^ 2 / R ^ 2|) K := by fun_prop
  obtain ⟨A₁₀, hA₁₀⟩ := hK.exists_bound_of_continuousOn hc₁cont
  obtain ⟨A₂₀, hA₂₀⟩ := hK.exists_bound_of_continuousOn hc₂cont
  let A₁ : ℝ := max 1 A₁₀
  let A₂ : ℝ := max 1 A₂₀
  have hA₁ : 0 ≤ A₁ := by dsimp [A₁]; positivity
  have hA₂ : 0 ≤ A₂ := by dsimp [A₂]; positivity
  let T₀ : ℝ := M₁ / R * (P * Cj + CU * P)
  let B₀ : ℝ := A₁ * M₁ + A₂ * M₂
  let C : ℝ := 2 * (T₀ + B₀)
  have hT₀ : 0 ≤ T₀ := by dsimp [T₀]; positivity
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro j x hx
  let Uj : Pos d → ℝ := smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
  have hUjsmooth : ContDiff ℝ ∞ Uj := by
    simpa [Uj] using kineticCauchySmoothedPotentialSmooth U hLip ϑ
      hϑsmooth hϑcompact j
  have hUj0 : ∀ q, 0 ≤ Uj q := by
    intro q
    simpa [Uj] using kineticCauchySmoothedPotentialNonneg U hU0 ϑ hϑnonneg j q
  have harg0 : 0 ≤ ham Uj x / R := by
    apply div_nonneg _ hR.le
    rw [ham]
    exact add_nonneg (hUj0 x.q) (by positivity)
  have hderivs := hM (ham Uj x / R) harg0
  have hcoeff₁ : |γ * ((d : ℝ) * ε - ‖x.p‖ ^ 2) / R| ≤ A₁ := by
    have h := hA₁₀ x hx
    have habs : |γ * ((d : ℝ) * ε - ‖x.p‖ ^ 2) / R| ≤ A₁₀ := by
      simpa [Real.norm_eq_abs, abs_abs] using h
    exact habs.trans (le_max_right 1 A₁₀)
  have hcoeff₂ : |γ * ε * ‖x.p‖ ^ 2 / R ^ 2| ≤ A₂ := by
    have h := hA₂₀ x hx
    have habs : |γ * ε * ‖x.p‖ ^ 2 / R ^ 2| ≤ A₂₀ := by
      simpa [Real.norm_eq_abs, abs_abs] using h
    exact habs.trans (le_max_right 1 A₂₀)
  have hB :
      |GKEK.hamiltonianCutoffLimitOperatorValue χ₀ Uj γ ε R x| ≤ B₀ := by
    have hrepr : GKEK.hamiltonianCutoffLimitOperatorValue χ₀ Uj γ ε R x =
        (γ * ((d : ℝ) * ε - ‖x.p‖ ^ 2) / R) * deriv χ₀ (ham Uj x / R) +
        (γ * ε * ‖x.p‖ ^ 2 / R ^ 2) * deriv (deriv χ₀) (ham Uj x / R) := by
      simp [GKEK.hamiltonianCutoffLimitOperatorValue]
      ring
    rw [hrepr]
    calc
      _ ≤ |(γ * ((d : ℝ) * ε - ‖x.p‖ ^ 2) / R) *
            deriv χ₀ (ham Uj x / R)| +
          |(γ * ε * ‖x.p‖ ^ 2 / R ^ 2) *
            deriv (deriv χ₀) (ham Uj x / R)| := abs_add_le _ _
      _ = |γ * ((d : ℝ) * ε - ‖x.p‖ ^ 2) / R| *
            |deriv χ₀ (ham Uj x / R)| +
          |γ * ε * ‖x.p‖ ^ 2 / R ^ 2| *
            |deriv (deriv χ₀) (ham Uj x / R)| := by rw [abs_mul, abs_mul]
      _ ≤ A₁ * M₁ + A₂ * M₂ := add_le_add
        (mul_le_mul hcoeff₁ hderivs.1 (abs_nonneg _) hA₁)
        (mul_le_mul hcoeff₂ hderivs.2 (abs_nonneg _) hA₂)
      _ = B₀ := by rfl
  have htransport := kineticCauchyCutoffTransportFormula U Uj hUjsmooth
    χ₀ hχsmooth R hR x
  have htransportBound :
      |GKEK.Internal.Cauchy.hamiltonianTransport U
        (fun z => GKEK.hamiltonianCutoff χ₀ Uj R z.2) (0, x)| ≤ T₀ := by
    have hq : x.q ∈ Kq := ⟨x, hx, rfl⟩
    have hp : ‖x.p‖ ≤ P := hPbound x hx
    have hgradj : ‖gradient Uj x.q‖ ≤ Cj := by
      simpa [Uj] using hUjgrad j x.q hq
    have hgrad : ‖gradient U x.q‖ ≤ CU := hUgrad x.q hq
    have hinner₁ : |inner ℝ x.p (gradient Uj x.q)| ≤ P * Cj := by
      calc
        _ = ‖inner ℝ x.p (gradient Uj x.q)‖ := by rw [Real.norm_eq_abs]
        _ ≤ ‖x.p‖ * ‖gradient Uj x.q‖ := norm_inner_le_norm _ _
        _ ≤ P * Cj := mul_le_mul hp hgradj (norm_nonneg _) hP.le
    have hinner₂ : |inner ℝ (gradient U x.q) x.p| ≤ CU * P := by
      calc
        _ = ‖inner ℝ (gradient U x.q) x.p‖ := by rw [Real.norm_eq_abs]
        _ ≤ ‖gradient U x.q‖ * ‖x.p‖ := norm_inner_le_norm _ _
        _ ≤ CU * P := mul_le_mul hgrad hp (norm_nonneg _) hCU
    have hinner :
        |inner ℝ x.p (gradient Uj x.q) - inner ℝ (gradient U x.q) x.p| ≤
          P * Cj + CU * P := by
      calc
        _ ≤ |inner ℝ x.p (gradient Uj x.q)| +
            |inner ℝ (gradient U x.q) x.p| := by
          have h := abs_add_le (inner ℝ x.p (gradient Uj x.q))
            (-inner ℝ (gradient U x.q) x.p)
          simpa only [sub_eq_add_neg, abs_neg] using h
        _ ≤ P * Cj + CU * P := add_le_add hinner₁ hinner₂
    have hfac : |deriv χ₀ (ham Uj x / R) / R| ≤ M₁ / R := by
      rw [abs_div, abs_of_pos hR]
      exact div_le_div_of_nonneg_right hderivs.1 hR.le
    have hfac0 : 0 ≤ M₁ / R := by positivity
    have hdiff0 :
        0 ≤ P * Cj + CU * P := by positivity
    rw [htransport]
    calc
      _ = |deriv χ₀ (ham Uj x / R) / R| *
          |inner ℝ x.p (gradient Uj x.q) - inner ℝ (gradient U x.q) x.p| := abs_mul _ _
      _ ≤ T₀ := by
        dsimp [T₀]
        exact mul_le_mul hfac hinner (abs_nonneg _) hfac0
  have hgen := kineticCauchyCutoffSmoothOperatorFormula U Uj γ ε R hR
    χ₀ hχsmooth x
  have hadj := kineticCauchyCutoffSmoothAdjointFormula U Uj γ ε R hR
    χ₀ hχsmooth x
  have hgenBound :
      |GKEK.generator U γ ε
          (fun z => GKEK.hamiltonianCutoff χ₀ Uj R z.2) (0, x)| ≤ T₀ + B₀ := by
    rw [hgen]
    calc
      _ ≤ |GKEK.Internal.Cauchy.hamiltonianTransport U
            (fun z => GKEK.hamiltonianCutoff χ₀ Uj R z.2) (0, x)| +
          |GKEK.hamiltonianCutoffLimitOperatorValue χ₀ Uj γ ε R x| := abs_add_le _ _
      _ ≤ T₀ + B₀ := add_le_add htransportBound hB
  have hadjBound :
      |GKEK.adjOp U γ ε
          (fun z => GKEK.hamiltonianCutoff χ₀ Uj R z.2) (0, x)| ≤ T₀ + B₀ := by
    rw [hadj]
    calc
      _ ≤ |-GKEK.Internal.Cauchy.hamiltonianTransport U
            (fun z => GKEK.hamiltonianCutoff χ₀ Uj R z.2) (0, x)| +
          |GKEK.hamiltonianCutoffLimitOperatorValue χ₀ Uj γ ε R x| := abs_add_le _ _
      _ = |GKEK.Internal.Cauchy.hamiltonianTransport U
            (fun z => GKEK.hamiltonianCutoff χ₀ Uj R z.2) (0, x)| +
          |GKEK.hamiltonianCutoffLimitOperatorValue χ₀ Uj γ ε R x| := by rw [abs_neg]
      _ ≤ T₀ + B₀ := add_le_add htransportBound hB
  dsimp [Uj, C]
  linarith [hgenBound, hadjBound]

private theorem kineticCauchyMomentumDerivativesZeroOffSupport {d : ℕ}
    (f : Phase d → ℝ) (x : Phase d)
    (hsmooth : ContDiff ℝ ∞ (fun p : Pos d => f (Phase.mk x.q p)))
    (hx : x ∉ tsupport f) :
    gradient (fun p : Pos d => f (Phase.mk x.q p)) x.p = 0 ∧
      Δ (fun p : Pos d => f (Phase.mk x.q p)) x.p = 0 := by
  let g : Pos d → ℝ := fun p => f (Phase.mk x.q p)
  have hphasecont : Continuous (fun p : Pos d => Phase.mk x.q p) := by
    change Continuous (fun p : Pos d => WithLp.toLp 2 (x.q, p))
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm.continuous.comp
      (continuous_const.prodMk continuous_id)
  have hts : tsupport g ⊆ (fun p : Pos d => Phase.mk x.q p) ⁻¹' tsupport f := by
    exact tsupport_comp_subset_preimage (f := fun p : Pos d => Phase.mk x.q p)
      f hphasecont
  have hpnot : x.p ∉ tsupport g := by
    intro hp
    exact hx (hts hp)
  have hfd : fderiv ℝ g x.p = 0 := fderiv_of_notMem_tsupport ℝ hpnot
  have hgradnot : x.p ∉ tsupport (gradient g) := by
    intro hp
    have hgradts : tsupport (gradient g) ⊆ tsupport g := by
      change tsupport ((InnerProductSpace.toDual ℝ (Pos d)).symm ∘ fderiv ℝ g) ⊆ _
      exact (tsupport_comp_subset
        (g := fun L : Pos d →L[ℝ] ℝ => (InnerProductSpace.toDual ℝ (Pos d)).symm L)
        (map_zero _ ) _).trans (tsupport_fderiv_subset ℝ)
    exact hpnot (hgradts hp)
  have hfdgrad : fderiv ℝ (gradient g) x.p = 0 :=
    fderiv_of_notMem_tsupport ℝ hgradnot
  constructor
  · dsimp [g, gradient]
    change (InnerProductSpace.toDual ℝ (Pos d)).symm
      (fderiv ℝ g x.p) = 0
    rw [hfd]
    simp
  · rw [kineticCauchyLaplacianAsGradientTrace g hsmooth x.p]
    simp [hfdgrad]

private theorem kineticCauchyCutoffLimitValueMomentumFormula {d : ℕ}
    (V : Pos d → ℝ) (γ ε R : ℝ) (hR : 0 < R)
    (χ₀ : ℝ → ℝ) (hχsmooth : ContDiff ℝ ∞ χ₀) (x : Phase d) :
    GKEK.hamiltonianCutoffLimitOperatorValue χ₀ V γ ε R x =
      -γ * inner ℝ x.p
          (GKEK.gradP (fun z => GKEK.hamiltonianCutoff χ₀ V R z.2) (0, x)) +
        γ * ε * GKEK.lapP
          (fun z => GKEK.hamiltonianCutoff χ₀ V R z.2) (0, x) := by
  have hgrad := kineticCauchyCutoffProfileMomentumGradient χ₀ hχsmooth V R hR x
  have hlap := kineticCauchyCutoffProfileMomentumLaplacian
    (V x.q) R hR χ₀ hχsmooth x.p
  have hlapP : GKEK.lapP
      (fun z => GKEK.hamiltonianCutoff χ₀ V R z.2) (0, x) =
      deriv (deriv χ₀) (ham V x / R) * ‖x.p‖ ^ 2 / R ^ 2 +
        (Module.finrank ℝ (Pos d) : ℝ) * deriv χ₀ (ham V x / R) / R := by
    change Δ (fun p : Pos d => χ₀ ((V x.q + ‖p‖ ^ 2 / 2) / R)) x.p = _
    simpa [ham, Phase.q, Phase.p] using hlap
  rw [hgrad, hlapP]
  simp only [GKEK.hamiltonianCutoffLimitOperatorValue, ham, Phase.q, Phase.p]
  rw [inner_smul_right, real_inner_self_eq_norm_sq]
  have hdim : (Module.finrank ℝ (Pos d) : ℝ) = (d : ℝ) := by simp
  rw [hdim]
  ring_nf

private theorem kineticCauchyCutoffProfileValueSupport {d : ℕ}
    (V : Pos d → ℝ) (γ ε R : ℝ) (hR : 0 < R)
    (χ₀ : ℝ → ℝ) (hχsmooth : ContDiff ℝ ∞ χ₀)
    (K : Set (Phase d))
    (hcut : tsupport (GKEK.hamiltonianCutoff χ₀ V R) ⊆ K) :
    Function.support (GKEK.hamiltonianCutoffLimitOperatorValue χ₀ V γ ε R) ⊆ K := by
  intro x hx
  by_contra hxK
  have hxnot : x ∉ tsupport (GKEK.hamiltonianCutoff χ₀ V R) := by
    intro hts
    exact hxK (hcut hts)
  have hslice : ContDiff ℝ ∞
      (fun p : Pos d => GKEK.hamiltonianCutoff χ₀ V R (Phase.mk x.q p)) := by
    change ContDiff ℝ ∞ (fun p : Pos d => χ₀ ((V x.q + ‖p‖ ^ 2 / 2) / R))
    have harg : ContDiff ℝ ∞
        (fun p : Pos d => (V x.q + ‖p‖ ^ 2 / 2) / R) := by
      exact contDiff_const.add ((contDiff_norm_sq ℝ).div_const 2) |>.div_const R
    exact hχsmooth.comp harg
  have hderiv := kineticCauchyMomentumDerivativesZeroOffSupport
    (GKEK.hamiltonianCutoff χ₀ V R) x hslice hxnot
  have hgrad : GKEK.gradP
      (fun z => GKEK.hamiltonianCutoff χ₀ V R z.2) (0, x) = 0 := by
    simpa [GKEK.gradP] using hderiv.1
  have hlap : GKEK.lapP
      (fun z => GKEK.hamiltonianCutoff χ₀ V R z.2) (0, x) = 0 := by
    simpa [GKEK.lapP] using hderiv.2
  have hzero := kineticCauchyCutoffLimitValueMomentumFormula
    V γ ε R hR χ₀ hχsmooth x
  have hxne : GKEK.hamiltonianCutoffLimitOperatorValue χ₀ V γ ε R x ≠ 0 :=
    Function.mem_support.mp hx
  rw [hzero, hgrad, hlap] at hxne
  exact hxne (by simp)

private theorem kineticCauchyProfileValueStrongL2 {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (γ ε R : ℝ) (hR : 0 < R)
    (χ₀ : ℝ → ℝ) (hχsmooth : ContDiff ℝ ∞ χ₀)
    (ϑ : Pos d → ℝ) (hϑsmooth : ContDiff ℝ ∞ ϑ)
    (hϑcompact : HasCompactSupport ϑ) (hϑnonneg : ∀ q, 0 ≤ ϑ q)
    (hϑmass : ∫ q, ϑ q ∂volume = 1)
    (K : Set (Phase d)) (hK : IsCompact K)
    (hKcut : tsupport (GKEK.hamiltonianCutoff χ₀ U R) ⊆ K)
    (hKcutj : ∀ j, tsupport (fun x => GKEK.hamiltonianCutoff χ₀
      (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R x) ⊆ K) :
    Tendsto (fun j => eLpNorm
      (fun x => GKEK.hamiltonianCutoffLimitOperatorValue χ₀
        (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) γ ε R x -
        GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R x)
      2 volume) atTop (𝓝 0) := by
  let Uj : ℕ → Pos d → ℝ := fun j =>
    smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
  let Bj : ℕ → Phase d → ℝ := fun j x =>
    GKEK.hamiltonianCutoffLimitOperatorValue χ₀ (Uj j) γ ε R x
  let B : Phase d → ℝ :=
    GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R
  have hprof := kineticCauchyProfileValueUniformOnCompact
    U hLip hU0 γ ε R hR χ₀ hχsmooth ϑ hϑsmooth
    hϑcompact hϑnonneg hϑmass K hK
  have hprof' : TendstoUniformlyOn Bj B atTop K := by
    simpa [Bj, B, Uj] using hprof
  have hBjSupport (j : ℕ) : Function.support (Bj j) ⊆ K := by
    exact kineticCauchyCutoffProfileValueSupport (Uj j) γ ε R hR χ₀
      hχsmooth K (by simpa [Uj] using hKcutj j)
  have hBSupport : Function.support B ⊆ K := by
    exact kineticCauchyCutoffProfileValueSupport U γ ε R hR χ₀ hχsmooth K hKcut
  have hUcont : Continuous U := hLip.continuous
  have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
    exact continuous_fst.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  have hpcont : Continuous (Phase.p : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).2)
    exact continuous_snd.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  have hham : Continuous (ham U) := by
    change Continuous (fun x : Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    exact (hUcont.comp hqcont).add (((continuous_norm.comp hpcont).pow 2).div_const 2)
  have hχder : Continuous (deriv χ₀) :=
    ((contDiff_infty_iff_deriv.mp hχsmooth).2).continuous
  have hχderder : Continuous (deriv (deriv χ₀)) :=
    ((contDiff_infty_iff_deriv.mp ((contDiff_infty_iff_deriv.mp hχsmooth).2)).2).continuous
  have hBcont : Continuous B := by
    change Continuous (fun x =>
      γ * deriv χ₀ (ham U x / R) * ((d : ℝ) * ε - ‖x.p‖ ^ 2) / R +
        γ * ε * deriv (deriv χ₀) (ham U x / R) * ‖x.p‖ ^ 2 / R ^ 2)
    fun_prop
  have hBjcont (j : ℕ) : Continuous (Bj j) := by
    have hUjsmooth : ContDiff ℝ ∞ (Uj j) := by
      simpa [Uj] using kineticCauchySmoothedPotentialSmooth U hLip ϑ
        hϑsmooth hϑcompact j
    have hUjcont : Continuous (Uj j) := hUjsmooth.continuous
    have hhamj : Continuous (ham (Uj j)) := by
      change Continuous (fun x : Phase d => Uj j x.q + ‖x.p‖ ^ 2 / 2)
      exact (hUjcont.comp hqcont).add (((continuous_norm.comp hpcont).pow 2).div_const 2)
    change Continuous (fun x =>
      γ * deriv χ₀ (ham (Uj j) x / R) * ((d : ℝ) * ε - ‖x.p‖ ^ 2) / R +
        γ * ε * deriv (deriv χ₀) (ham (Uj j) x / R) * ‖x.p‖ ^ 2 / R ^ 2)
    fun_prop
  have hKmeas : NullMeasurableSet K volume := hK.measurableSet.nullMeasurableSet
  have hKfinite : volume K < ⊤ := hK.measure_lt_top
  let m : ℝ≥0∞ := volume K ^ (1 / (2 : ℝ≥0∞).toReal)
  have hmfin : m < ⊤ := by
    apply ENNReal.rpow_lt_top_of_nonneg
    · positivity
    · exact hKfinite.ne
  have hLpAux : ∀ η : ℝ≥0∞, 0 < η → ∀ᶠ j : ℕ in atTop,
      eLpNorm (fun x => Bj j x - B x) 2 volume < η := by
    intro η hη
    let η₀ : ℝ≥0∞ := min η 1
    have hη₀ : 0 < η₀ := by dsimp [η₀]; exact lt_min hη (by norm_num)
    have hη₀top : η₀ ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top)
    have hηreal : 0 < η₀.toReal := ENNReal.toReal_pos hη₀.ne' hη₀top
    let M : ℝ := max 1 m.toReal
    have hM : 0 < M := by dsimp [M]; positivity
    let δ : ℝ := η₀.toReal / (2 * M)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδprod : ENNReal.ofReal δ * m < η₀ := by
      have hmlt : m.toReal ≤ M := le_max_right 1 m.toReal
      have hmle : m ≤ ENNReal.ofReal M := by
        rw [← ENNReal.ofReal_toReal hmfin.ne]
        exact ENNReal.ofReal_le_ofReal hmlt
      have hreal : δ * M < η₀.toReal := by
        dsimp [δ]
        have hM1 : 1 ≤ M := le_max_left 1 m.toReal
        have hMne : M ≠ 0 := ne_of_gt hM
        field_simp [hMne]
        nlinarith [hηreal]
      calc
        _ ≤ ENNReal.ofReal δ * ENNReal.ofReal M := by gcongr
        _ = ENNReal.ofReal (δ * M) := by rw [ENNReal.ofReal_mul hδ.le]
        _ < ENNReal.ofReal η₀.toReal := (ENNReal.ofReal_lt_ofReal_iff hηreal).2 hreal
        _ = η₀ := ENNReal.ofReal_toReal hη₀top
    have hprofN := (Metric.tendstoUniformlyOn_iff.mp hprof') δ hδ
    filter_upwards [hprofN] with j hj
    have hdist : ∀ x ∈ K, dist (Bj j x) (B x) ≤ δ := by
      intro x hx
      simpa only [dist_comm] using (hj x hx).le
    have hdistAll : ∀ x, dist (Bj j x) (B x) ≤ δ := by
      intro x
      by_cases hx : x ∈ K
      · exact hdist x hx
      · have hBj0 : Bj j x = 0 := by
          by_contra hne
          exact hx (hBjSupport j (Function.mem_support.mpr hne))
        have hB0 : B x = 0 := by
          by_contra hne
          exact hx (hBSupport (Function.mem_support.mpr hne))
        simpa [hBj0, hB0] using hδ.le
    have hnorm := eLpNorm_sub_le_of_dist_bdd (μ := volume) (p := 2)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hKmeas hδ.le
      ((hBjcont j).sub hBcont).aestronglyMeasurable hdistAll
      (hBjSupport j) hBSupport
    exact lt_of_le_of_lt hnorm (lt_of_lt_of_le hδprod (min_le_left _ _))
  apply tendsto_order.2
  constructor
  · intro η hη
    exact False.elim (not_lt_of_ge bot_le hη)
  · exact hLpAux

private theorem kineticCauchyOperatorImagesStrongL2 {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (γ ε R : ℝ) (hR : 0 < R)
    (χ₀ : ℝ → ℝ) (hχsmooth : ContDiff ℝ ∞ χ₀)
    (ϑ : Pos d → ℝ) (hϑsmooth : ContDiff ℝ ∞ ϑ)
    (hϑcompact : HasCompactSupport ϑ) (hϑnonneg : ∀ q, 0 ≤ ϑ q)
    (hϑmass : ∫ q, ϑ q ∂volume = 1)
    (K : Set (Phase d)) (hK : IsCompact K)
    (hKcut : tsupport (GKEK.hamiltonianCutoff χ₀ U R) ⊆ K)
    (hKcutj : ∀ j, tsupport (fun x => GKEK.hamiltonianCutoff χ₀
      (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R x) ⊆ K)
    (htransport : Tendsto (fun j => eLpNorm
      (fun x => GKEK.Internal.Cauchy.hamiltonianTransport U
        (fun z => GKEK.hamiltonianCutoff χ₀
          (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R z.2) (0, x))
      2 volume) atTop (𝓝 0)) :
    ∀ η : ℝ≥0∞, 0 < η → ∃ N : ℕ, ∀ j ≥ N,
      eLpNorm
        (fun x => GKEK.generator U γ ε
          (fun z => GKEK.hamiltonianCutoff χ₀
            (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R z.2) (0, x) -
          GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R x) 2 volume < η ∧
      eLpNorm
        (fun x => GKEK.adjOp U γ ε
          (fun z => GKEK.hamiltonianCutoff χ₀
            (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R z.2) (0, x) -
          GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R x) 2 volume < η := by
  let Uj : ℕ → Pos d → ℝ := fun j =>
    smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
  let T : ℕ → Phase d → ℝ := fun j x =>
    GKEK.Internal.Cauchy.hamiltonianTransport U
      (fun z => GKEK.hamiltonianCutoff χ₀ (Uj j) R z.2) (0, x)
  let Bj : ℕ → Phase d → ℝ := fun j x =>
    GKEK.hamiltonianCutoffLimitOperatorValue χ₀ (Uj j) γ ε R x
  let B : Phase d → ℝ :=
    GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R
  have hprofile := kineticCauchyProfileValueStrongL2 U hLip hU0 γ ε R hR
    χ₀ hχsmooth ϑ hϑsmooth hϑcompact hϑnonneg hϑmass K hK hKcut hKcutj
  have hgenEq (j : ℕ) :
      (fun x => GKEK.generator U γ ε
        (fun z => GKEK.hamiltonianCutoff χ₀ (Uj j) R z.2) (0, x) - B x) =
      fun x => T j x + (Bj j x - B x) := by
    funext x
    have hVsmooth : ContDiff ℝ ∞ (Uj j) := by
      simpa [Uj] using kineticCauchySmoothedPotentialSmooth U hLip ϑ
        hϑsmooth hϑcompact j
    rw [kineticCauchyCutoffSmoothOperatorFormula U (Uj j) γ ε R hR
      χ₀ hχsmooth x]
    ring
  have hadjEq (j : ℕ) :
      (fun x => GKEK.adjOp U γ ε
        (fun z => GKEK.hamiltonianCutoff χ₀ (Uj j) R z.2) (0, x) - B x) =
      fun x => -T j x + (Bj j x - B x) := by
    funext x
    have hVsmooth : ContDiff ℝ ∞ (Uj j) := by
      simpa [Uj] using kineticCauchySmoothedPotentialSmooth U hLip ϑ
        hϑsmooth hϑcompact j
    rw [kineticCauchyCutoffSmoothAdjointFormula U (Uj j) γ ε R hR
      χ₀ hχsmooth x]
    ring
  have hgenBound (j : ℕ) :
      eLpNorm (fun x => GKEK.generator U γ ε
        (fun z => GKEK.hamiltonianCutoff χ₀ (Uj j) R z.2) (0, x) - B x)
        2 volume ≤ eLpNorm (T j) 2 volume + eLpNorm (fun x => Bj j x - B x) 2 volume := by
    rw [hgenEq j]
    exact eLpNorm_add_le (by norm_num : 1 ≤ (2 : ℝ≥0∞))
  have hadjBound (j : ℕ) :
      eLpNorm (fun x => GKEK.adjOp U γ ε
        (fun z => GKEK.hamiltonianCutoff χ₀ (Uj j) R z.2) (0, x) - B x)
        2 volume ≤ eLpNorm (T j) 2 volume + eLpNorm (fun x => Bj j x - B x) 2 volume := by
    rw [hadjEq j]
    calc
      _ ≤ eLpNorm (fun x => -T j x) 2 volume +
          eLpNorm (fun x => Bj j x - B x) 2 volume :=
        eLpNorm_add_le (by norm_num : 1 ≤ (2 : ℝ≥0∞))
      _ = eLpNorm (T j) 2 volume + eLpNorm (fun x => Bj j x - B x) 2 volume := by
        congr 1
        exact eLpNorm_neg (T j) 2 volume
  intro η hη
  let δ : ℝ≥0∞ := η / 2
  have hδ : 0 < δ := by
    dsimp [δ]
    exact ENNReal.div_pos hη.ne' (by finiteness)
  have hTevent : ∀ᶠ j : ℕ in atTop, eLpNorm (T j) 2 volume < δ :=
    (tendsto_order.1 (by simpa [T, Uj] using htransport)).2 δ hδ
  have hBevent : ∀ᶠ j : ℕ in atTop, eLpNorm (fun x => Bj j x - B x) 2 volume < δ :=
    (tendsto_order.1 hprofile).2 δ hδ
  have hev : ∀ᶠ j : ℕ in atTop,
      eLpNorm (fun x => GKEK.generator U γ ε
        (fun z => GKEK.hamiltonianCutoff χ₀ (Uj j) R z.2) (0, x) - B x)
          2 volume < η ∧
      eLpNorm (fun x => GKEK.adjOp U γ ε
        (fun z => GKEK.hamiltonianCutoff χ₀ (Uj j) R z.2) (0, x) - B x)
          2 volume < η := by
    filter_upwards [hTevent, hBevent] with j hT hB
    have hsum : eLpNorm (T j) 2 volume +
        eLpNorm (fun x => Bj j x - B x) 2 volume < η := by
      calc
        _ < δ + δ := ENNReal.add_lt_add hT hB
        _ = η := by dsimp [δ]; exact ENNReal.add_halves η
    exact ⟨(hgenBound j).trans_lt hsum, (hadjBound j).trans_lt hsum⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  refine ⟨N, ?_⟩
  intro j hj
  simpa [Uj, B] using hN j hj

/-- Equation (ca:eq:kinetic-cauchy-cutoff): the common compact support also supports a uniform bound
for both smooth operator images. -/
theorem kineticCauchyCutoffOperatorBound {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε R : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hR : 0 < R)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (χ₀ : ℝ → ℝ)
    (hχsmooth : ContDiff ℝ ∞ χ₀) (hχmono : Antitone χ₀)
    (hχrange : ∀ s, 0 ≤ s → 0 ≤ χ₀ s ∧ χ₀ s ≤ 1)
    (hχone : ∀ s, s ∈ Icc (0 : ℝ) 1 → χ₀ s = 1)
    (hχzero : ∀ s, 2 ≤ s → χ₀ s = 0)
    (ϑ : Pos d → ℝ) (hϑsmooth : ContDiff ℝ ∞ ϑ)
    (hϑcompact : HasCompactSupport ϑ) (hϑnonneg : ∀ q, 0 ≤ ϑ q)
    (hϑsymm : ∀ q, ϑ (-q) = ϑ q)
    (hϑmass : ∫ q, ϑ q ∂volume = 1) :
    ∃ K : Set (Phase d), IsCompact K ∧
      tsupport (GKEK.hamiltonianCutoff χ₀ U R) ⊆ K ∧
      (∀ j : ℕ, tsupport (fun x => GKEK.hamiltonianCutoff χ₀
        (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R x) ⊆ K) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ j x, x ∈ K →
        |GKEK.generator U γ ε (fun z => GKEK.hamiltonianCutoff χ₀
          (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R z.2) (0, x)| +
        |GKEK.adjOp U γ ε (fun z => GKEK.hamiltonianCutoff χ₀
          (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R z.2) (0, x)| ≤ C := by
  have happ := kineticCutoffApproximation hd U γ ε hγ hε hLip hU0 hConf χ₀
    hχsmooth hχmono hχrange hχone hχzero ϑ hϑsmooth hϑcompact
    hϑnonneg hϑsymm hϑmass R hR
  dsimp only at happ
  rcases happ with ⟨K, hK, hKU, hKj, _hvalue, _huniform, _hmomentum,
    _hzero, _hformula, _htransport, _hpair, _hprofile⟩
  obtain ⟨C, hC, hbound⟩ := kineticCauchyOperatorImagesUniformBoundOnCompact
    U hLip hU0 γ ε R hR χ₀ hχsmooth hχzero ϑ hϑsmooth hϑcompact
    hϑnonneg hϑmass K hK
  refine ⟨K, hK, ?_, ?_, C, hC, ?_⟩
  · change tsupport (fun x => χ₀ (ham U x / R)) ⊆ K
    exact hKU
  · intro j
    exact (hKj j).1
  · intro j x hx
    simpa only [GKEK.hamiltonianCutoff] using hbound j x hx

/-- Equation (ca:eq:kinetic-cauchy-cutoff): the smooth operator images converge strongly in `L²` to
the common profile value. -/
theorem kineticCauchyCutoffStrongL2 {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε R : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hR : 0 < R)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (χ₀ : ℝ → ℝ)
    (hχsmooth : ContDiff ℝ ∞ χ₀) (hχmono : Antitone χ₀)
    (hχrange : ∀ s, 0 ≤ s → 0 ≤ χ₀ s ∧ χ₀ s ≤ 1)
    (hχone : ∀ s, s ∈ Icc (0 : ℝ) 1 → χ₀ s = 1)
    (hχzero : ∀ s, 2 ≤ s → χ₀ s = 0)
    (ϑ : Pos d → ℝ) (hϑsmooth : ContDiff ℝ ∞ ϑ)
    (hϑcompact : HasCompactSupport ϑ) (hϑnonneg : ∀ q, 0 ≤ ϑ q)
    (hϑsymm : ∀ q, ϑ (-q) = ϑ q)
    (hϑmass : ∫ q, ϑ q ∂volume = 1) :
    ∀ η : ℝ≥0∞, 0 < η → ∃ N : ℕ, ∀ j ≥ N,
      eLpNorm (fun x => GKEK.generator U γ ε
        (fun z => GKEK.hamiltonianCutoff χ₀
          (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R z.2) (0, x) -
        GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R x) 2 volume < η ∧
      eLpNorm (fun x => GKEK.adjOp U γ ε
        (fun z => GKEK.hamiltonianCutoff χ₀
          (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R z.2) (0, x) -
        GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R x) 2 volume < η := by
  have happ := kineticCutoffApproximation hd U γ ε hγ hε hLip hU0 hConf χ₀
    hχsmooth hχmono hχrange hχone hχzero ϑ hϑsmooth hϑcompact
    hϑnonneg hϑsymm hϑmass R hR
  dsimp only at happ
  rcases happ with ⟨K, hK, hKU, hKj, _hvalue, _huniform, _hmomentum,
    _hzero, _hformula, htransport, _hpair, _hprofile⟩
  have htransport' : Tendsto (fun j => eLpNorm
      (fun x => GKEK.Internal.Cauchy.hamiltonianTransport U
        (fun z => GKEK.hamiltonianCutoff χ₀
          (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R z.2) (0, x))
      2 volume) atTop (𝓝 0) := by
    simpa only [GKEK.hamiltonianCutoff] using htransport
  simpa only [GKEK.hamiltonianCutoff] using
    kineticCauchyOperatorImagesStrongL2 U hLip hU0 γ ε R hR χ₀ hχsmooth
      ϑ hϑsmooth hϑcompact hϑnonneg hϑmass K hK
      (by change tsupport (fun x => χ₀ (ham U x / R)) ⊆ K; exact hKU)
      (by intro j; exact (hKj j).1)
      htransport'

/-- Equation (ca:eq:kinetic-cauchy-cutoff): the smooth energy cutoffs share one compact support. -/
theorem kineticCauchyCutoffCompactSupport {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε R : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hR : 0 < R)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (χ₀ : ℝ → ℝ)
    (hχsmooth : ContDiff ℝ ∞ χ₀) (hχmono : Antitone χ₀)
    (hχrange : ∀ s, 0 ≤ s → 0 ≤ χ₀ s ∧ χ₀ s ≤ 1)
    (hχone : ∀ s, s ∈ Icc (0 : ℝ) 1 → χ₀ s = 1)
    (hχzero : ∀ s, 2 ≤ s → χ₀ s = 0)
    (ϑ : Pos d → ℝ) (hϑsmooth : ContDiff ℝ ∞ ϑ)
    (hϑcompact : HasCompactSupport ϑ) (hϑnonneg : ∀ q, 0 ≤ ϑ q)
    (hϑsymm : ∀ q, ϑ (-q) = ϑ q)
    (hϑmass : ∫ q, ϑ q ∂volume = 1) :
    ∃ K : Set (Phase d), IsCompact K ∧
      ∀ j : ℕ, tsupport (fun x => GKEK.hamiltonianCutoff χ₀
        (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R x) ⊆ K := by
  have happ := kineticCutoffApproximation hd U γ ε hγ hε hLip hU0 hConf χ₀
    hχsmooth hχmono hχrange hχone hχzero ϑ hϑsmooth hϑcompact
    hϑnonneg hϑsymm hϑmass R hR
  dsimp only at happ
  rcases happ with ⟨K, hKcompact, _, hKcutj, _⟩
  exact ⟨K, hKcompact, fun j => (hKcutj j).1⟩

/-! The pointwise conclusion of equation (ca:eq:kinetic-cauchy-cutoff) is isolated here for use in
the full operator convergence argument. -/

/-- Equation (ca:eq:kinetic-cauchy-cutoff): both frozen operators on the limiting cutoff agree
almost everywhere with the common displayed value. -/
theorem kineticCauchyCutoffPointwiseIdentity {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε R : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hR : 0 < R)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (χ₀ : ℝ → ℝ)
    (hχsmooth : ContDiff ℝ ∞ χ₀) (hχmono : Antitone χ₀)
    (hχrange : ∀ s, 0 ≤ s → 0 ≤ χ₀ s ∧ χ₀ s ≤ 1)
    (hχone : ∀ s, s ∈ Icc (0 : ℝ) 1 → χ₀ s = 1)
    (hχzero : ∀ s, 2 ≤ s → χ₀ s = 0)
    (ϑ : Pos d → ℝ) (hϑsmooth : ContDiff ℝ ∞ ϑ)
    (hϑcompact : HasCompactSupport ϑ) (hϑnonneg : ∀ q, 0 ≤ ϑ q)
    (hϑsymm : ∀ q, ϑ (-q) = ϑ q)
    (hϑmass : ∫ q, ϑ q ∂volume = 1) :
    ∀ᵐ x ∂volume,
      GKEK.generator U γ ε
        (fun z => GKEK.hamiltonianCutoff χ₀ U R z.2) (0, x) =
          GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R x ∧
      GKEK.adjOp U γ ε
        (fun z => GKEK.hamiltonianCutoff χ₀ U R z.2) (0, x) =
          GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R x := by
  have happ := kineticCutoffApproximation hd U γ ε hγ hε hLip hU0 hConf χ₀
    hχsmooth hχmono hχrange hχone hχzero ϑ hϑsmooth hϑcompact
    hϑnonneg hϑsymm hϑmass R hR
  dsimp only at happ
  rcases happ with ⟨K, hKcompact, hKcut, hKcutj, hvalue, huniform,
    hgradUniform, hzero, hformula, htransportL2, hpair, hmono, hlimit⟩
  filter_upwards [hzero] with x hx
  have hgrad := kineticCauchyCutoffProfileMomentumGradient χ₀ hχsmooth U R hR x
  have hlap := kineticCauchyCutoffProfileMomentumLaplacian
    (U x.q) R hR χ₀ hχsmooth x.p
  have hlapP : GKEK.lapP
      (fun z => GKEK.hamiltonianCutoff χ₀ U R z.2) (0, x) =
      deriv (deriv χ₀) (ham U x / R) * ‖x.p‖ ^ 2 / R ^ 2 +
        (Module.finrank ℝ (Pos d) : ℝ) * deriv χ₀ (ham U x / R) / R := by
    change Δ (fun p : Pos d => χ₀ ((U x.q + ‖p‖ ^ 2 / 2) / R)) x.p = _
    simpa [ham, Phase.q, Phase.p] using hlap
  have hgen := kineticCauchyCutoffOperatorSplit U γ ε
    (fun z => GKEK.hamiltonianCutoff χ₀ U R z.2) x
  have hadj := kineticCauchyCutoffAdjointSplit U γ ε
    (fun z => GKEK.hamiltonianCutoff χ₀ U R z.2) x
  have hOU :
      -γ * inner ℝ x.p
          (GKEK.gradP (fun z => GKEK.hamiltonianCutoff χ₀ U R z.2) (0, x)) +
        γ * ε * GKEK.lapP
          (fun z => GKEK.hamiltonianCutoff χ₀ U R z.2) (0, x) =
        GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R x := by
    rw [hgrad, hlapP]
    change -γ * inner ℝ x.p
          ((deriv χ₀ ((U x.q + ‖x.p‖ ^ 2 / 2) / R) / R) • x.p) +
        γ * ε * (deriv (deriv χ₀) ((U x.q + ‖x.p‖ ^ 2 / 2) / R) *
          ‖x.p‖ ^ 2 / R ^ 2 +
          (Module.finrank ℝ (Pos d) : ℝ) *
            deriv χ₀ ((U x.q + ‖x.p‖ ^ 2 / 2) / R) / R) =
      γ * deriv χ₀ (ham U x / R) *
          ((d : ℝ) * ε - ‖x.p‖ ^ 2) / R +
        γ * ε * deriv (deriv χ₀) (ham U x / R) * ‖x.p‖ ^ 2 / R ^ 2
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [ham, Phase.q, Phase.p]
    have hdim : (Module.finrank ℝ (Pos d) : ℝ) = (d : ℝ) := by simp
    rw [hdim]
    ring_nf
  constructor
  · rw [hgen, hx]
    simpa using hOU
  · rw [hadj, hx]
    simpa using hOU

/-- Equation (ca:eq:kinetic-cauchy-cutoff): the limiting cutoff operators have their common profile
value, the approximants share a compact support and a uniform operator bound, both operator images
converge strongly in `L²`, and both Lebesgue pairings hold. -/
theorem kineticCauchyCutoff {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε R : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hR : 0 < R)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (χ₀ : ℝ → ℝ)
    (hχsmooth : ContDiff ℝ ∞ χ₀) (hχmono : Antitone χ₀)
    (hχrange : ∀ s, 0 ≤ s → 0 ≤ χ₀ s ∧ χ₀ s ≤ 1)
    (hχone : ∀ s, s ∈ Icc (0 : ℝ) 1 → χ₀ s = 1)
    (hχzero : ∀ s, 2 ≤ s → χ₀ s = 0)
    (ϑ : Pos d → ℝ) (hϑsmooth : ContDiff ℝ ∞ ϑ)
    (hϑcompact : HasCompactSupport ϑ) (hϑnonneg : ∀ q, 0 ≤ ϑ q)
    (hϑsymm : ∀ q, ϑ (-q) = ϑ q)
    (hϑmass : ∫ q, ϑ q ∂volume = 1) :
    (∀ᵐ x ∂volume,
      GKEK.generator U γ ε
        (fun z => GKEK.hamiltonianCutoff χ₀ U R z.2) (0, x) =
          GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R x ∧
      GKEK.adjOp U γ ε
        (fun z => GKEK.hamiltonianCutoff χ₀ U R z.2) (0, x) =
          GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R x) ∧
    ∃ K : Set (Phase d), IsCompact K ∧
      (∀ j : ℕ, tsupport (fun x => GKEK.hamiltonianCutoff χ₀
        (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R x) ⊆ K) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        (∀ j x, x ∈ K →
          |GKEK.generator U γ ε
            (fun z => GKEK.hamiltonianCutoff χ₀
              (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R z.2) (0, x)| +
          |GKEK.adjOp U γ ε
            (fun z => GKEK.hamiltonianCutoff χ₀
              (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R z.2) (0, x)| ≤ C) ∧
        (∀ η : ℝ≥0∞, 0 < η → ∃ N : ℕ, ∀ j ≥ N,
          eLpNorm (fun x => GKEK.generator U γ ε
            (fun z => GKEK.hamiltonianCutoff χ₀
              (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R z.2) (0, x) -
            GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R x) 2 volume < η ∧
          eLpNorm (fun x => GKEK.adjOp U γ ε
            (fun z => GKEK.hamiltonianCutoff χ₀
              (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R z.2) (0, x) -
            GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R x) 2 volume < η) ∧
        (∀ χ : Phase d → ℝ, GKEK.IsPhaseTest χ →
          ∫ x, GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R x * χ x ∂volume =
            ∫ x, GKEK.hamiltonianCutoff χ₀ U R x *
              GKEK.phaseLebesgueAdjointFor .forward U γ ε χ x ∂volume) ∧
        (∀ χ : Phase d → ℝ, GKEK.IsPhaseTest χ →
          ∫ x, GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R x * χ x ∂volume =
            ∫ x, GKEK.hamiltonianCutoff χ₀ U R x *
              GKEK.phaseLebesgueAdjointFor .adjoint U γ ε χ x ∂volume) := by
  let Uj : ℕ → Pos d → ℝ := fun j =>
    smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
  let g : ℕ → Phase d → ℝ := fun j x => GKEK.hamiltonianCutoff χ₀ (Uj j) R x
  let gLimit : Phase d → ℝ := GKEK.hamiltonianCutoff χ₀ U R
  let F : Phase d → ℝ :=
    GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R
  have hpoint := kineticCauchyCutoffPointwiseIdentity hd U γ ε R hγ hε hR
    hLip hU0 hConf χ₀ hχsmooth hχmono hχrange hχone hχzero ϑ
    hϑsmooth hϑcompact hϑnonneg hϑsymm hϑmass
  obtain ⟨K, hK, _hKcut, hKj, C, hC, hbound⟩ :=
    kineticCauchyCutoffOperatorBound hd U γ ε R hγ hε hR hLip hU0 hConf χ₀
      hχsmooth hχmono hχrange hχone hχzero ϑ hϑsmooth hϑcompact
      hϑnonneg hϑsymm hϑmass
  have hL2 := kineticCauchyCutoffStrongL2 hd U γ ε R hγ hε hR hLip hU0 hConf χ₀
    hχsmooth hχmono hχrange hχone hχzero ϑ hϑsmooth hϑcompact
    hϑnonneg hϑsymm hϑmass
  have happ := kineticCutoffApproximation hd U γ ε hγ hε hLip hU0 hConf χ₀
    hχsmooth hχmono hχrange hχone hχzero ϑ hϑsmooth hϑcompact
    hϑnonneg hϑsymm hϑmass R hR
  dsimp only at happ
  rcases happ with ⟨_K, _hKcompact, _hKcut, hcutj, _hvalue, huniform,
    _hgradUniform, _hzero, _hformula, _htransportL2, _hpair, _hmono, _hlimit⟩
  have hg : ∀ j, GKEK.IsPhaseTest (g j) := by
    intro j
    simpa [g, Uj, GKEK.hamiltonianCutoff] using (hcutj j).2
  have hgu : UniformlyConverges g gLimit := by
    change UniformlyConverges
      (fun j x => χ₀ (ham (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) x / R))
      (fun x => χ₀ (ham U x / R))
    exact huniform
  have hUcont : Continuous U := hLip.continuous
  have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
    exact continuous_fst.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  have hpcont : Continuous (Phase.p : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).2)
    exact continuous_snd.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  have hham : Continuous (ham U) := by
    change Continuous (fun x : Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    exact (hUcont.comp hqcont).add (((continuous_norm.comp hpcont).pow 2).div_const 2)
  have hχder : Continuous (deriv χ₀) :=
    ((contDiff_infty_iff_deriv.mp hχsmooth).2).continuous
  have hχderder : Continuous (deriv (deriv χ₀)) :=
    ((contDiff_infty_iff_deriv.mp ((contDiff_infty_iff_deriv.mp hχsmooth).2)).2).continuous
  have hFcont : Continuous F := by
    change Continuous (fun x =>
      γ * deriv χ₀ (ham U x / R) * ((d : ℝ) * ε - ‖x.p‖ ^ 2) / R +
        γ * ε * deriv (deriv χ₀) (ham U x / R) * ‖x.p‖ ^ 2 / R ^ 2)
    fun_prop
  have hFmeas : AEStronglyMeasurable F volume := hFcont.aestronglyMeasurable
  have hL2direction (direction : GKEK.KineticOperatorDirection) :
      ∀ η : ℝ≥0∞, 0 < η → ∃ N : ℕ, ∀ j ≥ N,
        eLpNorm (fun x =>
          (if direction = .forward then
            GKEK.generator U γ ε (fun z => g j z.2) (0, x)
          else GKEK.adjOp U γ ε (fun z => g j z.2) (0, x)) - F x) 2 volume < η := by
    intro η hη
    obtain ⟨N, hN⟩ := hL2 η hη
    refine ⟨N, ?_⟩
    intro j hj
    rcases hN j hj with ⟨hgen, hadj⟩
    cases direction with
    | forward => simpa [g, Uj, F] using hgen
    | adjoint => simpa [g, Uj, F] using hadj
  have hforwardLimit := kineticCauchyLebesguePairingLimit U γ ε hγ hε hLip
    g gLimit F hg hgu hFmeas .forward (hL2direction .forward)
  have hadjointLimit := kineticCauchyLebesguePairingLimit U γ ε hγ hε hLip
    g gLimit F hg hgu hFmeas .adjoint (hL2direction .adjoint)
  have hforward : ∀ χ : Phase d → ℝ, GKEK.IsPhaseTest χ →
      ∫ x, GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R x * χ x ∂volume =
        ∫ x, GKEK.hamiltonianCutoff χ₀ U R x *
          GKEK.phaseLebesgueAdjointFor .forward U γ ε χ x ∂volume := by
    intro χ hχ
    simpa [F, gLimit, GKEK.hamiltonianCutoff] using hforwardLimit χ hχ
  have hadjoint : ∀ χ : Phase d → ℝ, GKEK.IsPhaseTest χ →
      ∫ x, GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R x * χ x ∂volume =
        ∫ x, GKEK.hamiltonianCutoff χ₀ U R x *
          GKEK.phaseLebesgueAdjointFor .adjoint U γ ε χ x ∂volume := by
    intro χ hχ
    simpa [F, gLimit, GKEK.hamiltonianCutoff] using hadjointLimit χ hχ
  refine ⟨hpoint, K, hK, hKj, C, hC, hbound, hL2, hforward, hadjoint⟩

end GKEK.Internal.Cauchy

end
