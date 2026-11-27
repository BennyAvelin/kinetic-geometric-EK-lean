/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrLemRenormSmoothConvexLimit.KineticTestDerivativeSupports
public import GeometricKineticEK.Foundations.MomentumSobolev
public import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Momentum divergence integration by parts on open sets -/

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped ContDiff

namespace GKEK.Internal.Regularity

private noncomputable def momentumDivergenceDirection {d : ℕ} (i : Fin d) :
    ℝ × GKEK.Phase d :=
  (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))

private theorem momentumPartial_eq_lineDeriv {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hφ : ContDiffAt ℝ 1 φ z) (i : Fin d) :
    lineDeriv ℝ φ z (momentumDivergenceDirection i) =
      GKEK.spacetimeMomentumPartial φ i z := by
  let ψ : GKEK.Pos d → ℝ := fun p => φ (z.1, GKEK.Phase.mk z.2.q p)
  have hPhase : ContDiff ℝ 1
      (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
    change ContDiff ℝ 1 (e.symm ∘ fun p : GKEK.Pos d => (z.2.q, p))
    exact e.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hmap : ContDiff ℝ 1
      (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) :=
    contDiff_const.prodMk hPhase
  have hphaseAt : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
    change WithLp.toLp 2 (WithLp.ofLp z.2) = z.2
    exact WithLp.toLp_ofLp 2 z.2
  have hmapAt : (z.1, GKEK.Phase.mk z.2.q z.2.p) = z :=
    Prod.ext rfl hphaseAt
  have hφAt : ContDiffAt ℝ 1 φ (z.1, GKEK.Phase.mk z.2.q z.2.p) := by
    simpa [hmapAt] using hφ
  have hψ : DifferentiableAt ℝ ψ z.2.p :=
    (ContDiffAt.comp z.2.p hφAt hmap.contDiffAt).differentiableAt (by norm_num)
  have hpath : (fun t : ℝ => z + t • momentumDivergenceDirection i) =
      (fun t => (z.1, GKEK.Phase.mk z.2.q
        (z.2.p + t • EuclideanSpace.single i 1))) := by
    funext t
    apply Prod.ext
    · simp [momentumDivergenceDirection]
    · let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
      apply e.injective
      simp only [momentumDivergenceDirection, GKEK.Phase.mk, e,
        WithLp.prodContinuousLinearEquiv_apply, GKEK.Phase.q, GKEK.Phase.p]
      change (z.2 + t • GKEK.Phase.mk 0 (EuclideanSpace.single i 1)).ofLp = _
      rw [WithLp.ofLp_add, WithLp.ofLp_smul]
      simp only [GKEK.Phase.mk, WithLp.ofLp_toLp]
      apply Prod.ext <;> simp [Prod.smul_mk]
  have hcomp : (fun t : ℝ => φ (z + t • momentumDivergenceDirection i)) =
      (fun t => ψ (z.2.p + t • EuclideanSpace.single i 1)) := by
    funext t
    simp only [ψ]
    rw [congrFun hpath t]
  change deriv (fun t : ℝ => φ (z + t • momentumDivergenceDirection i)) 0 = _
  rw [hcomp]
  change lineDeriv ℝ ψ z.2.p (EuclideanSpace.single i 1) = _
  exact hψ.lineDeriv_eq_fderiv

private theorem momentumPartialContinuousOn {d : ℕ}
    {V : Set (ℝ × GKEK.Phase d)} (hV : IsOpen V)
    (f : ℝ × GKEK.Phase d → ℝ) (hf : ContDiffOn ℝ 1 f V) (i : Fin d) :
    ContinuousOn (fun z => GKEK.spacetimeMomentumPartial f i z) V := by
  have hfd : ContinuousOn (fderiv ℝ f) V :=
    hf.continuousOn_fderiv_of_isOpen hV (by norm_num)
  have hev : ContinuousOn (fun z => fderiv ℝ f z (momentumDivergenceDirection i)) V :=
    hfd.clm_apply continuousOn_const
  apply hev.congr
  intro z hz
  have hdiff : DifferentiableAt ℝ f z :=
    ((hf z hz).differentiableWithinAt (by norm_num : (1 : ℕ∞ω) ≠ 0)).differentiableAt
      (hV.mem_nhds hz)
  change GKEK.spacetimeMomentumPartial f i z = _
  rw [← momentumPartial_eq_lineDeriv f z (hf.contDiffAt (hV.mem_nhds hz)) i,
    hdiff.lineDeriv_eq_fderiv]

private theorem momentumPartialSmooth {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    ContDiff ℝ ∞ (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
  have hfd : ContDiff ℝ ∞
      (fun z => fderiv ℝ φ z (momentumDivergenceDirection i)) := by
    have heval : ContDiff ℝ ∞
        (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
          fderiv ℝ φ x.1 x.2) := hφ.contDiff_fderiv_apply (by simp)
    exact heval.comp (contDiff_id.prodMk contDiff_const)
  have hEq : (fun z => GKEK.spacetimeMomentumPartial φ i z) =
      fun z => fderiv ℝ φ z (momentumDivergenceDirection i) := by
    funext z
    rw [← momentumPartial_eq_lineDeriv φ z (hφ.contDiffAt.of_le (by norm_num)) i,
      (hφ.contDiffAt.differentiableAt (by norm_num)).lineDeriv_eq_fderiv]
  simpa only [hEq] using hfd

set_option linter.style.haveILetI false in
private theorem momentumScalarIntegrationByParts {d : ℕ}
    {V : Set (ℝ × GKEK.Phase d)} (hV : IsOpen V)
    {a φ : ℝ × GKEK.Phase d → ℝ}
    (ha : ContDiffOn ℝ 1 a V) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφV : tsupport φ ⊆ V) (i : Fin d) :
    ∫ z, a z * GKEK.spacetimeMomentumPartial φ i z ∂volume =
      -∫ z, φ z * GKEK.spacetimeMomentumPartial a i z ∂volume := by
  letI momentumDivergenceVolumeHaar :
      (volume : Measure (ℝ × GKEK.Phase d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨L, hφLip⟩ := hφ.lipschitzWith_of_hasCompactSupport hφc (by norm_num)
  have hip := TauCeti.integral_lineDeriv_mul_eq_neg_of_contDiffOn
    (μ := volume) hV ha hφLip hφc hφV (momentumDivergenceDirection i)
  calc
    ∫ z, a z * GKEK.spacetimeMomentumPartial φ i z ∂volume =
        ∫ z, lineDeriv ℝ φ z (momentumDivergenceDirection i) * a z ∂volume := by
          apply integral_congr_ae
          filter_upwards with z
          rw [momentumPartial_eq_lineDeriv φ z
            (hφ.contDiffAt.of_le (by norm_num)) i]
          ring
    _ = -∫ z, φ z * fderiv ℝ a z (momentumDivergenceDirection i) ∂volume := hip
    _ = -∫ z, φ z * GKEK.spacetimeMomentumPartial a i z ∂volume := by
          congr 1
          apply integral_congr_ae
          filter_upwards with z
          by_cases hz : z ∈ tsupport φ
          · have hzV : z ∈ V := hφV hz
            have hadiff : DifferentiableAt ℝ a z :=
              (ha.differentiableOn (by norm_num) z hzV).differentiableAt (hV.mem_nhds hzV)
            rw [← hadiff.lineDeriv_eq_fderiv,
              momentumPartial_eq_lineDeriv a z (ha.contDiffAt (hV.mem_nhds hzV)) i]
          · have hφz : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
            simp [hφz]

private theorem integrableTestProduct {d : ℕ}
    {K V : Set (ℝ × GKEK.Phase d)} (hK : IsCompact K) (hKV : K ⊆ V)
    {φ g : ℝ × GKEK.Phase d → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφK : tsupport φ ⊆ K)
    (hg : ContinuousOn g V) : Integrable (fun z => φ z * g z) volume := by
  have hsupp : Function.support (fun z => φ z * g z) ⊆ K := by
    exact (Function.support_mul_subset_left φ g).trans (subset_closure.trans hφK)
  have hcont : ContinuousOn (fun z => φ z * g z) K :=
    hφ.continuous.continuousOn.mul (hg.mono hKV)
  apply (integrableOn_iff_integrable_of_support_subset hsupp).mp
  exact hcont.integrableOn_compact hK

private theorem gradPComponent_eq_momentumPartial {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d) :
    GKEK.gradP f z i = GKEK.spacetimeMomentumPartial f i z := by
  unfold GKEK.gradP GKEK.spacetimeMomentumPartial
  calc
    (gradient (fun p : GKEK.Pos d => f (z.1, GKEK.Phase.mk z.2.q p)) z.2.p) i =
        inner ℝ (gradient (fun p : GKEK.Pos d => f (z.1, GKEK.Phase.mk z.2.q p)) z.2.p)
          (EuclideanSpace.single i 1) := by
            rw [EuclideanSpace.inner_single_right]
            simp
    _ = fderiv ℝ (fun p : GKEK.Pos d => f (z.1, GKEK.Phase.mk z.2.q p))
          z.2.p (EuclideanSpace.single i 1) := inner_gradient_left

/-- **The smooth convex limit step in the proof of the renormalization lemma**. Momentum integration
by parts for a smooth compactly supported test whose topological support is contained in an open
set. -/
theorem momentum_divergence_integral_by_parts_on {d : ℕ}
    {V : Set (ℝ × GKEK.Phase d)} (hV : IsOpen V)
    {F : ℝ × GKEK.Phase d → GKEK.Pos d} (hF : ContDiffOn ℝ 1 F V)
    {φ : ℝ × GKEK.Phase d → ℝ} (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (hφV : tsupport φ ⊆ V) :
    (∫ z in V, φ z * (∑ i : Fin d,
      GKEK.spacetimeMomentumPartial (fun w => F w i) i z) ∂volume) =
      -(∫ z in V, inner ℝ (F z) (GKEK.gradP φ z) ∂volume) := by
  classical
  have hφSmooth := hφ.1
  have hφCompact := hφ.2
  have htestDerivs := kinetic_test_derivative_supports hφSmooth
  have hgradSupport : tsupport (GKEK.gradP φ) ⊆ tsupport φ := htestDerivs.2.2
  have hK : IsCompact (tsupport φ) := hφCompact
  have hcoordF (i : Fin d) : ContDiffOn ℝ 1 (fun z => F z i) V := by
    have hproj : ContDiff ℝ 1 (fun x : GKEK.Pos d => x i) := by fun_prop
    simpa only [Function.comp_def] using hproj.comp_contDiffOn hF
  have hpartialFCont (i : Fin d) :
      ContinuousOn (fun z => GKEK.spacetimeMomentumPartial
        (fun w => F w i) i z) V :=
    momentumPartialContinuousOn hV (fun z => F z i) (hcoordF i) i
  have hpartialφSmooth (i : Fin d) :
      ContDiff ℝ ∞ (fun z => GKEK.spacetimeMomentumPartial φ i z) :=
    momentumPartialSmooth φ hφSmooth i
  have hpartialφSupport (i : Fin d) :
      tsupport (fun z => GKEK.spacetimeMomentumPartial φ i z) ⊆ tsupport φ := by
    have hzero (z : ℝ × GKEK.Phase d) (hz : z ∉ tsupport φ) :
        GKEK.spacetimeMomentumPartial φ i z = 0 := by
      rw [← gradPComponent_eq_momentumPartial]
      have hzgrad : GKEK.gradP φ z = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hz' => hz (hgradSupport hz'))
      simp [hzgrad]
    change closure (Function.support
      (fun z => GKEK.spacetimeMomentumPartial φ i z)) ⊆ tsupport φ
    apply closure_minimal
    · intro z hz
      by_contra hnot
      have hzero' := hzero z hnot
      have hne : GKEK.spacetimeMomentumPartial φ i z ≠ 0 := by
        simpa [Function.mem_support] using hz
      exact hne hzero'
    · exact isClosed_tsupport (f := φ)
  have hleftCoordInt (i : Fin d) :
      Integrable (fun z => φ z * GKEK.spacetimeMomentumPartial
        (fun w => F w i) i z) volume := by
    exact integrableTestProduct hK hφV hφSmooth (Subset.rfl) (hpartialFCont i)
  have hrightCoordInt' (i : Fin d) :
      Integrable (fun z => GKEK.spacetimeMomentumPartial φ i z * F z i) volume := by
    exact integrableTestProduct hK hφV (hpartialφSmooth i) (hpartialφSupport i)
      (hcoordF i).continuousOn
  have hrightCoordInt (i : Fin d) :
      Integrable (fun z => F z i * GKEK.spacetimeMomentumPartial φ i z) volume := by
    apply (hrightCoordInt' i).congr
    exact Filter.Eventually.of_forall fun z => by ring
  have hcoordIBP (i : Fin d) :
      (∫ z, φ z * GKEK.spacetimeMomentumPartial
        (fun w => F w i) i z ∂volume) =
      -(∫ z, F z i * GKEK.spacetimeMomentumPartial φ i z ∂volume) := by
    have h := momentumScalarIntegrationByParts hV (hcoordF i) hφSmooth
      hφCompact hφV i
    linarith
  have hsumIBP :
      (∫ z, φ z * (∑ i : Fin d,
        GKEK.spacetimeMomentumPartial (fun w => F w i) i z) ∂volume) =
        -(∫ z, inner ℝ (F z) (GKEK.gradP φ z) ∂volume) := by
    calc
      _ = ∑ i : Fin d, ∫ z, φ z * GKEK.spacetimeMomentumPartial
            (fun w => F w i) i z ∂volume := by
          rw [show (fun z => φ z * (∑ i : Fin d,
              GKEK.spacetimeMomentumPartial (fun w => F w i) i z)) =
              fun z => ∑ i : Fin d,
                φ z * GKEK.spacetimeMomentumPartial (fun w => F w i) i z by
                funext z
                rw [Finset.mul_sum]
              ]
          exact integral_finsetSum Finset.univ (fun i hi => hleftCoordInt i)
      _ = ∑ i : Fin d, -(∫ z, F z i *
            GKEK.spacetimeMomentumPartial φ i z ∂volume) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hcoordIBP i
      _ = -(∑ i : Fin d, ∫ z, F z i *
            GKEK.spacetimeMomentumPartial φ i z ∂volume) := by
          rw [Finset.sum_neg_distrib]
      _ = -(∫ z, inner ℝ (F z) (GKEK.gradP φ z) ∂volume) := by
          congr 1
          calc
            (∑ i : Fin d, ∫ z, F z i *
                GKEK.spacetimeMomentumPartial φ i z ∂volume) =
                ∫ z, ∑ i : Fin d, F z i *
                  GKEK.spacetimeMomentumPartial φ i z ∂volume := by
              symm
              exact integral_finsetSum Finset.univ (fun i hi => hrightCoordInt i)
            _ = ∫ z, inner ℝ (F z) (GKEK.gradP φ z) ∂volume := by
              apply integral_congr_ae
              filter_upwards with z
              rw [PiLp.inner_apply]
              simp only [Real.inner_apply]
              apply Finset.sum_congr rfl
              intro i hi
              rw [gradPComponent_eq_momentumPartial]
  have hleftSet :
      (∫ z in V, φ z * (∑ i : Fin d,
        GKEK.spacetimeMomentumPartial (fun w => F w i) i z) ∂volume) =
        ∫ z, φ z * (∑ i : Fin d,
          GKEK.spacetimeMomentumPartial (fun w => F w i) i z) ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := V)
    intro z hz
    have hφz : φ z = 0 := image_eq_zero_of_notMem_tsupport (fun hz' => hz (hφV hz'))
    simp [hφz]
  have hrightSet :
      (∫ z in V, inner ℝ (F z) (GKEK.gradP φ z) ∂volume) =
        ∫ z, inner ℝ (F z) (GKEK.gradP φ z) ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := V)
    intro z hz
    have hgradZero : GKEK.gradP φ z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hz' => hz (hφV (hgradSupport hz')))
    simp [hgradZero]
  calc
    _ = ∫ z, φ z * (∑ i : Fin d,
          GKEK.spacetimeMomentumPartial (fun w => F w i) i z) ∂volume := hleftSet
    _ = -(∫ z, inner ℝ (F z) (GKEK.gradP φ z) ∂volume) := hsumIBP
    _ = -(∫ z in V, inner ℝ (F z) (GKEK.gradP φ z) ∂volume) := by rw [← hrightSet]

end GKEK.Internal.Regularity

end
