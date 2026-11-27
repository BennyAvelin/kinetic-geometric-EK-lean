/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Pos
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Momentum-fiber integration by parts for the mollified chain rule -/

@[expose] public section

open MeasureTheory Set Topology
open scoped ContDiff

namespace GKEK.Internal.Cauchy

private theorem localChainMomentumFiberProductIntegrable {d : ℕ}
    {K : Set (GKEK.Pos d)} (hK : IsCompact K)
    {f g : GKEK.Pos d → ℝ} (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hfg : Function.support (fun p => f p * g p) ⊆ K) :
    Integrable (fun p => f p * g p) volume := by
  apply (integrableOn_iff_integrable_of_support_subset hfg).mp
  exact (hf.mul hg).integrableOn_compact hK

private theorem localChainMomentumFiberCoordinate {d : ℕ}
    (V : Set (GKEK.Pos d)) (hV : IsOpen V)
    (F : GKEK.Pos d → GKEK.Pos d) (hF : ContDiffOn ℝ 1 F V)
    (a : GKEK.Pos d → ℝ) (ha : ContDiff ℝ 1 a)
    (haC : HasCompactSupport a) (haV : tsupport a ⊆ V) (i : Fin d) :
    (∫ p, a p * fderiv ℝ (fun p' => F p' i) p (EuclideanSpace.single i 1) ∂volume) =
      -(∫ p, F p i * fderiv ℝ a p (EuclideanSpace.single i 1) ∂volume) := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  have hFi : ContDiffOn ℝ 1 (fun p => F p i) V := by
    have hproj : ContDiff ℝ 1 (fun x : GKEK.Pos d => x i) := by fun_prop
    simpa only [Function.comp_def] using hproj.comp_contDiffOn hF
  obtain ⟨L, haLip⟩ := ha.lipschitzWith_of_hasCompactSupport haC (by norm_num)
  have hip := TauCeti.integral_lineDeriv_mul_eq_neg_of_contDiffOn
    (μ := volume) hV hFi haLip haC haV e
  have hline (p : GKEK.Pos d) :
      lineDeriv ℝ a p e = fderiv ℝ a p e :=
    (ha.differentiable (by norm_num) p).lineDeriv_eq_fderiv
  have hleftIntegrable :
      Integrable (fun p => a p * fderiv ℝ (fun p' => F p' i) p e) volume := by
    have hK : IsCompact (tsupport a) := haC.isCompact
    have hfd : ContinuousOn (fun p => fderiv ℝ (fun p' => F p' i) p e) V := by
      exact (hFi.continuousOn_fderiv_of_isOpen hV (by norm_num)).clm_apply
        continuousOn_const
    have hsupp : Function.support
        (fun p => a p * fderiv ℝ (fun p' => F p' i) p e) ⊆ tsupport a :=
      (Function.support_mul_subset_left _ _).trans subset_closure
    exact localChainMomentumFiberProductIntegrable hK ha.continuous.continuousOn
      (hfd.mono haV) hsupp
  have hrightIntegrable :
      Integrable (fun p => F p i * fderiv ℝ a p e) volume := by
    have hK : IsCompact (tsupport a) := haC.isCompact
    have hda : Continuous (fun p => fderiv ℝ a p e) :=
      (ha.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hsupp : Function.support (fun p => F p i * fderiv ℝ a p e) ⊆ tsupport a := by
      exact (Function.support_mul_subset_right _ _).trans <|
        subset_closure.trans (tsupport_fderiv_apply_subset ℝ (f := a) e)
    exact localChainMomentumFiberProductIntegrable hK
      (hFi.continuousOn.mono haV) hda.continuousOn hsupp
  have hlineIntegral :
      (∫ p, lineDeriv ℝ a p e * F p i ∂volume) =
        (∫ p, F p i * fderiv ℝ a p e ∂volume) := by
    apply integral_congr_ae
    filter_upwards [] with p
    rw [hline p]
    ring
  rw [hlineIntegral] at hip
  calc
    ∫ p, a p * fderiv ℝ (fun p' => F p' i) p e ∂volume =
        -(∫ p, F p i * fderiv ℝ a p e ∂volume) := by linarith

/-- **The mollified chain step in the proof of Lemma (ca:lem:local-chain-rule)**. The momentum
divergence can be moved onto a compactly supported (C^1) test on each open momentum fiber. -/
theorem localChainMomentumFiberIBP {d : ℕ}
    (V : Set (GKEK.Pos d)) (hV : IsOpen V)
    (F : GKEK.Pos d → GKEK.Pos d) (hF : ContDiffOn ℝ 1 F V)
    (a : GKEK.Pos d → ℝ) (ha : ContDiff ℝ 1 a)
    (haC : HasCompactSupport a) (haV : tsupport a ⊆ V) :
    (∫ p, a p * (∑ i : Fin d,
      fderiv ℝ (fun p' => F p' i) p (EuclideanSpace.single i 1)) ∂volume) =
      -(∫ p, inner ℝ (F p) (gradient a p) ∂volume) := by
  classical
  let K := tsupport a
  have hK : IsCompact K := haC.isCompact
  have hKV : K ⊆ V := haV
  have hcoord (i : Fin d) : ContDiffOn ℝ 1 (fun p => F p i) V := by
    have hproj : ContDiff ℝ 1 (fun x : GKEK.Pos d => x i) := by fun_prop
    simpa only [Function.comp_def] using hproj.comp_contDiffOn hF
  have hFcoord (i : Fin d) : ContinuousOn (fun p => F p i) V := (hcoord i).continuousOn
  have hderivFcoord (i : Fin d) : ContinuousOn
      (fun p => fderiv ℝ (fun p' => F p' i) p (EuclideanSpace.single i 1)) V := by
    exact ((hcoord i).continuousOn_fderiv_of_isOpen hV (by norm_num)).clm_apply
      continuousOn_const
  have hgradCoord (p : GKEK.Pos d) (i : Fin d) :
      (gradient a p) i = fderiv ℝ a p (EuclideanSpace.single i 1) := by
    have h := inner_gradient_left (f := a) (x := p)
      (y := EuclideanSpace.single i (1 : ℝ))
    rw [EuclideanSpace.inner_single_right] at h
    simpa using h
  have hleftIntegrable (i : Fin d) : Integrable
      (fun p => a p * fderiv ℝ (fun p' => F p' i) p (EuclideanSpace.single i 1)) volume := by
    have hsupp : Function.support (fun p => a p *
        fderiv ℝ (fun p' => F p' i) p (EuclideanSpace.single i 1)) ⊆ K :=
      (Function.support_mul_subset_left _ _).trans subset_closure
    exact localChainMomentumFiberProductIntegrable hK
      (ha.continuous.continuousOn)
      ((hderivFcoord i).mono hKV) hsupp
  have hrightIntegrable (i : Fin d) : Integrable
      (fun p => F p i * fderiv ℝ a p (EuclideanSpace.single i 1)) volume := by
    have hda : Continuous (fun p => fderiv ℝ a p (EuclideanSpace.single i 1)) :=
      (ha.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hsupp : Function.support (fun p => F p i *
        fderiv ℝ a p (EuclideanSpace.single i 1)) ⊆ K := by
      exact (Function.support_mul_subset_right _ _).trans <|
        subset_closure.trans (tsupport_fderiv_apply_subset ℝ (f := a)
          (EuclideanSpace.single i 1))
    exact localChainMomentumFiberProductIntegrable hK
      ((hFcoord i).mono hKV) hda.continuousOn hsupp
  have hsumIBP :
      (∫ p, a p * (∑ i : Fin d,
        fderiv ℝ (fun p' => F p' i) p (EuclideanSpace.single i 1)) ∂volume) =
        -(∫ p, inner ℝ (F p) (gradient a p) ∂volume) := by
    calc
      _ = ∑ i : Fin d, ∫ p, a p *
          fderiv ℝ (fun p' => F p' i) p (EuclideanSpace.single i 1) ∂volume := by
        have hfun : (fun p => a p * (∑ i : Fin d,
            fderiv ℝ (fun p' => F p' i) p (EuclideanSpace.single i 1))) =
            fun p => ∑ i : Fin d, a p *
              fderiv ℝ (fun p' => F p' i) p (EuclideanSpace.single i 1) := by
          funext p
          rw [Finset.mul_sum]
        rw [hfun]
        exact integral_finsetSum Finset.univ (fun i hi => hleftIntegrable i)
      _ = ∑ i : Fin d, -(∫ p, F p i *
          fderiv ℝ a p (EuclideanSpace.single i 1) ∂volume) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact localChainMomentumFiberCoordinate V hV F hF a ha haC haV i
      _ = -(∑ i : Fin d, ∫ p, F p i *
          fderiv ℝ a p (EuclideanSpace.single i 1) ∂volume) := by
        rw [Finset.sum_neg_distrib]
      _ = -(∫ p, inner ℝ (F p) (gradient a p) ∂volume) := by
        congr 1
        calc
          _ = ∫ p, ∑ i : Fin d, F p i *
              fderiv ℝ a p (EuclideanSpace.single i 1) ∂volume := by
            symm
            exact integral_finsetSum Finset.univ (fun i hi => hrightIntegrable i)
          _ = ∫ p, inner ℝ (F p) (gradient a p) ∂volume := by
            apply integral_congr_ae
            filter_upwards [] with p
            rw [PiLp.inner_apply]
            simp only [Real.inner_apply]
            apply Finset.sum_congr rfl
            intro i hi
            rw [← hgradCoord p i]
  exact hsumIBP

end GKEK.Internal.Cauchy

end
