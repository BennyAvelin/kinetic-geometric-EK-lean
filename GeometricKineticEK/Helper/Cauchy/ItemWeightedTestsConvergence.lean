/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsConvergence.LocalizePotential
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsConvergence.ConvolutionGradient
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsConvergence.ConfigurationLp
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsConvergence.WeightedPositionFormula
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsConvergence.WeightedPositionLp
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsConvergence.SmoothPositionIbp
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsConvergence.WeakPositionLimit
public import GeometricKineticEK.Helper.Std.StdApproximateIdentity
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Analysis.Calculus.ContDiff.Convolution
public import TauCeti.Analysis.Calculus.Gradient

/-!
# Smooth weighted tests
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal ContDiff Convolution

namespace GKEK.Internal.Cauchy

/-- Rescaling a kernel supported in a ball of radius `Rϑ` gives a normalized smooth kernel supported
in radius `Rϑ / (j + 1)` for item (item:weighted-tests-convergence). -/
theorem weightedTestsConvergenceKernelOfRadius {d : ℕ} (ϑ : Pos d → ℝ) (Rϑ : ℝ)
    (hRϑ : 0 ≤ Rϑ)
    (hϑ : ContDiff ℝ ∞ ϑ ∧ HasCompactSupport ϑ ∧ (∀ q, 0 ≤ ϑ q) ∧
      (∀ q, ϑ (-q) = ϑ q) ∧ tsupport ϑ ⊆ Metric.closedBall 0 Rϑ ∧
      (∫ q, ϑ q ∂volume) = 1) :
    ∀ j : ℕ, let ηj : Pos d → ℝ := fun y => ((j : ℝ) + 1) ^ d * ϑ (((j : ℝ) + 1) • y)
      ContDiff ℝ ∞ ηj ∧ HasCompactSupport ηj ∧ (∀ y, 0 ≤ ηj y) ∧
      (∫ y, ηj y ∂volume) = 1 ∧
      tsupport ηj ⊆ Metric.closedBall 0 (Rϑ * ((j : ℝ) + 1)⁻¹) := by
  rcases hϑ with ⟨hϑsmooth, hϑcompact, hϑnonneg, hϑsymm, hϑsupport, hϑmass⟩
  intro j
  let n : ℝ := (j : ℝ) + 1
  have hn : 0 < n := by dsimp [n]; positivity
  have hn0 : 0 ≤ n := hn.le
  have radius_nonneg : 0 ≤ Rϑ * n⁻¹ := mul_nonneg hRϑ (inv_nonneg.mpr hn.le)
  have hsmul : ContDiff ℝ ∞ (fun y : Pos d => n • y) := by fun_prop
  have hkernel : ContDiff ℝ ∞ (fun y : Pos d => n ^ d * ϑ (n • y)) := by fun_prop
  refine ⟨hkernel, ?_, ?_, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Pos d) (Rϑ * n⁻¹))
    intro y hy
    have hts : y ∈ tsupport (fun y : Pos d => n ^ d * ϑ (n • y)) := subset_tsupport _ hy
    have hmem : y ∈ Metric.closedBall (0 : Pos d) (Rϑ * n⁻¹) := by
      have hy0 : n ^ d * ϑ (n • y) ≠ 0 := by
        simpa [n, hn.ne'] using hy
      have hϑy : ϑ (n • y) ≠ 0 := by
        intro hz
        apply hy0
        rw [hz]
        simp
      have htsϑ : n • y ∈ tsupport ϑ :=
        subset_tsupport ϑ (by change ϑ (n • y) ≠ 0; exact hϑy)
      have hmemϑ : n • y ∈ Metric.closedBall (0 : Pos d) Rϑ := hϑsupport htsϑ
      have hnrm : ‖n • y‖ ≤ Rϑ := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hmemϑ
      have hnorm : n * ‖y‖ ≤ Rϑ := by
        simpa [norm_smul, Real.norm_of_nonneg hn.le] using hnrm
      have hdiv : ‖y‖ ≤ Rϑ / n := by
        rw [le_div_iff₀ hn]
        nlinarith [hnorm]
      have hrad : ‖y‖ ≤ Rϑ * n⁻¹ := by
        simpa [div_eq_mul_inv] using hdiv
      simpa [Metric.mem_closedBall, dist_eq_norm] using hrad
    exact hmem
  · intro y
    exact mul_nonneg (pow_nonneg hn0 _) (hϑnonneg _)
  · have hcomp := Measure.integral_comp_smul_of_nonneg (μ := volume)
      (fun z : Pos d => ϑ z) n (hR := hn.le)
    calc
      (∫ y : Pos d, n ^ d * ϑ (n • y) ∂volume) =
          n ^ d * ∫ y : Pos d, ϑ (n • y) ∂volume := by rw [integral_const_mul]
      _ = n ^ d * ((n ^ Module.finrank ℝ (Pos d))⁻¹ * ∫ y : Pos d, ϑ y ∂volume) := by
        rw [hcomp, smul_eq_mul]
      _ = 1 := by
        rw [show Module.finrank ℝ (Pos d) = d by simp [Pos], hϑmass]
        have hn' : n ^ d ≠ 0 := pow_ne_zero _ hn.ne'
        field_simp
  · rw [tsupport]
    change closure (Function.support (fun y : Pos d => n ^ d * ϑ (n • y))) ⊆
      Metric.closedBall (0 : Pos d) (Rϑ * n⁻¹)
    apply closure_minimal ?_ (isCompact_closedBall (0 : Pos d) (Rϑ * n⁻¹)).isClosed
    intro y hy
    have hy0 : n ^ d * ϑ (n • y) ≠ 0 := by
      simpa [n, hn.ne'] using hy
    have hϑy : ϑ (n • y) ≠ 0 := by
      intro hz
      apply hy0
      rw [hz]
      simp
    have htsϑ : n • y ∈ tsupport ϑ :=
      subset_tsupport ϑ (by change ϑ (n • y) ≠ 0; exact hϑy)
    have hmemϑ : n • y ∈ Metric.closedBall (0 : Pos d) Rϑ := hϑsupport htsϑ
    have hnrm : ‖n • y‖ ≤ Rϑ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hmemϑ
    have hnorm : n * ‖y‖ ≤ Rϑ := by
      simpa [norm_smul, Real.norm_of_nonneg hn.le] using hnrm
    have hdiv : ‖y‖ ≤ Rϑ / n := by
      rw [le_div_iff₀ hn]
      nlinarith [hnorm]
    have hrad : ‖y‖ ≤ Rϑ * n⁻¹ := by
      simpa [div_eq_mul_inv] using hdiv
    simpa [Metric.mem_closedBall, dist_eq_norm] using hrad

/-- The unit-radius specialization of `weightedTestsConvergenceKernelOfRadius` for item
(item:weighted-tests-convergence). -/
theorem weightedTestsConvergenceKernel {d : ℕ} (ϑ : Pos d → ℝ)
    (hϑ : ContDiff ℝ ∞ ϑ ∧ HasCompactSupport ϑ ∧ (∀ q, 0 ≤ ϑ q) ∧
      (∀ q, ϑ (-q) = ϑ q) ∧ tsupport ϑ ⊆ Metric.closedBall 0 1 ∧
      (∫ q, ϑ q ∂volume) = 1) :
    ∀ j : ℕ, let ηj : Pos d → ℝ := fun y => ((j : ℝ) + 1) ^ d * ϑ (((j : ℝ) + 1) • y)
      ContDiff ℝ ∞ ηj ∧ HasCompactSupport ηj ∧ (∀ y, 0 ≤ ηj y) ∧
      (∫ y, ηj y ∂volume) = 1 ∧
      tsupport ηj ⊆ Metric.closedBall 0 (((j : ℝ) + 1)⁻¹) := by
  intro j
  simpa using weightedTestsConvergenceKernelOfRadius ϑ 1 (by norm_num) hϑ j

/-- The configuration projection of the open phase domain in item (item:weighted-tests-convergence)
is open. -/
theorem weightedTestsConfigurationProjectionOpen {d : ℕ} (D : Set (Phase d))
    (hD : IsOpen D) : IsOpen (Phase.q '' D) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  rcases hq with ⟨x, hx, rfl⟩
  have hcont : Continuous (fun q' : Pos d => Phase.mk q' x.p) := by
    change Continuous (fun q' : Pos d => WithLp.toLp 2 (q', x.p))
    exact Continuous.comp
      (WithLp.prod_continuous_toLp (p := 2) (α := Pos d) (β := Pos d))
      (continuous_id.prodMk continuous_const)
  have hxq : Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp (p := 2) x
  have hnhds : D ∈ 𝓝 (Phase.mk x.q x.p) := by simpa [hxq] using hD.mem_nhds hx
  have hpre : (fun q' : Pos d => Phase.mk q' x.p) ⁻¹' D ∈ 𝓝 x.q :=
    hcont.continuousAt.preimage_mem_nhds hnhds
  filter_upwards [hpre] with q' hq'
  exact ⟨Phase.mk q' x.p, hq', rfl⟩

/-- Multiplication by the Gibbs exponential preserves the compact support constraint in item
(item:weighted-tests-convergence). -/
theorem weightedTestsCompactSupport {d : ℕ} (Uj : Pos d → ℝ) (ε : ℝ)
    (_hε : 0 < ε) (sign : GKEK.GibbsTestSign) (φ : Phase d → ℝ)
    (hφ : GKEK.IsPhaseC2Test φ) :
    HasCompactSupport (GKEK.GibbsWeightedPhaseTest Uj ε sign φ) ∧
      tsupport (GKEK.GibbsWeightedPhaseTest Uj ε sign φ) ⊆ tsupport φ := by
  have hsupport : Function.support (GKEK.GibbsWeightedPhaseTest Uj ε sign φ) ⊆
      Function.support φ := by
    intro x hx
    by_contra hφx
    apply hx
    have hφzero : φ x = 0 := by
      change ¬ φ x ≠ 0 at hφx
      exact not_ne_iff.mp hφx
    simp [GKEK.GibbsWeightedPhaseTest, hφzero]
  have htsupport : tsupport (GKEK.GibbsWeightedPhaseTest Uj ε sign φ) ⊆ tsupport φ := by
    change closure (Function.support (GKEK.GibbsWeightedPhaseTest Uj ε sign φ)) ⊆
      closure (Function.support φ)
    exact closure_mono hsupport
  have hcompact : IsCompact (tsupport φ) := hφ.2
  exact ⟨HasCompactSupport.of_support_subset_isCompact hcompact
    (hsupport.trans (subset_tsupport φ)), htsupport⟩

private theorem weightedTestsSmoothedPotential_integral {d : ℕ} (ϑ : Pos d → ℝ)
    (U : Pos d → ℝ) (j : ℕ) (q : Pos d) :
    (∫ y : Pos d, (((j : ℝ) + 1) ^ d * ϑ (((j : ℝ) + 1) • y)) * U (q - y) ∂volume) =
      smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩ q := by
  simp [smoothedPotential, mul_assoc, mul_comm, mul_left_comm]

/-- Localize the potential and realize its smoothings by globally smooth Lipschitz convolutions for
item (item:weighted-tests-convergence). This exported form also lets later results prove their
approximants belong to stronger smooth-test classes. -/
theorem weightedTestsLocalSmoothPotential {d : ℕ} (U : Pos d → ℝ)
    (D : Set (Phase d)) (hD : IsOpen D) (hLip : LocallyLipschitzOn (Phase.q '' D) U)
    (Kq : Set (Pos d)) (hKq : IsCompact Kq) (hKqD : Kq ⊆ Phase.q '' D)
    (ϑ : Pos d → ℝ)
    (hϑ : ContDiff ℝ ∞ ϑ ∧ HasCompactSupport ϑ ∧ (∀ q, 0 ≤ ϑ q) ∧
      (∀ q, ϑ (-q) = ϑ q) ∧ tsupport ϑ ⊆ Metric.closedBall 0 1 ∧
      (∫ q, ϑ q ∂volume) = 1) :
    ∃ δ > 0, ∃ N : ℕ, ∃ W : ℕ → Pos d → ℝ,
      ∃ L : NNReal,
      (∀ j, ContDiff ℝ ∞ (W j)) ∧
      (∀ j ≥ N, ∀ q ∈ Metric.thickening (δ / 2) Kq,
        smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩ q = W j q) ∧
      ∀ j q, ‖gradient (W j) q‖ ≤ L := by
  obtain ⟨δ, hδ, hδC⟩ := hKq.exists_cthickening_subset_open
    (weightedTestsConfigurationProjectionOpen D hD) hKqD
  let C : Set (Pos d) := Metric.cthickening δ Kq
  have hCcompact : IsCompact C := by
    dsimp [C]
    exact hKq.cthickening
  have hLipC : LocallyLipschitzOn C U := hLip.mono hδC
  obtain ⟨L, hUL⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hCcompact hLipC
  obtain ⟨g, hgLip, hgEq⟩ := hUL.extend_real
  let η : ℕ → Pos d → ℝ := fun j y => ((j : ℝ) + 1) ^ d * ϑ (((j : ℝ) + 1) • y)
  let r : ℕ → ℝ := fun j => ((j : ℝ) + 1)⁻¹
  let A : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let W : ℕ → Pos d → ℝ := fun j => (η j ⋆[A, volume] g)
  have hdata := weightedTestsConvergenceKernel ϑ hϑ
  have hrpos : ∀ j, 0 < r j := by
    intro j
    dsimp [r]
    positivity
  have hr : Tendsto r atTop (𝓝 0) := by
    have hbase : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop := by
      exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    simpa [r, Function.comp_def] using tendsto_inv_atTop_zero.comp hbase
  have hsmall : ∀ᶠ j : ℕ in atTop, r j < δ / 2 :=
    hr.eventually (gt_mem_nhds (half_pos hδ))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hsmall
  refine ⟨δ, hδ, N, W, L, ?_, ?_, ?_⟩
  · intro j
    exact ((hdata j).2.1).contDiff_convolution_left A (hdata j).1
      hgLip.continuous.locallyIntegrable
  · intro j hj q hq
    have hqmem : ∃ z ∈ Kq, edist q z < ENNReal.ofReal (δ / 2) :=
      (Metric.mem_thickening_iff_exists_edist_lt Kq q).1 hq
    have hInt : (∫ y : Pos d, η j y * U (q - y) ∂volume) =
        ∫ y : Pos d, η j y * g (q - y) ∂volume := by
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy0 : η j y = 0
      · simp [hy0]
      · have hysupp : y ∈ tsupport (η j) := subset_tsupport (η j)
          (by simpa [Function.mem_support] using hy0)
        have hyNorm : ‖y‖ ≤ r j := by
          have := (hdata j).2.2.2.2 hysupp
          simpa [Metric.mem_closedBall, dist_eq_norm, r] using this
        rcases hqmem with ⟨z, hzK, hqz⟩
        have hqy : edist (q - y) q ≤ ENNReal.ofReal (δ / 2) := by
          rw [edist_dist, dist_eq_norm]
          have hnorm : ‖(q - y) - q‖ = ‖y‖ := by simp
          rw [hnorm]
          apply ENNReal.ofReal_le_ofReal
          exact (hyNorm.trans (le_of_lt (hN j hj)))
        have hdist : edist (q - y) z < ENNReal.ofReal δ := by
          calc
            edist (q - y) z ≤ edist (q - y) q + edist q z := edist_triangle _ _ _
            _ = edist q z + edist (q - y) q := by ac_rfl
            _ < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) :=
              ENNReal.add_lt_add_of_lt_of_le
                (hqy.trans_lt ENNReal.ofReal_lt_top).ne hqz hqy
            _ = ENNReal.ofReal δ := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
        have hCmem : q - y ∈ C := by
          apply Metric.mem_cthickening_of_edist_le (q - y) z δ Kq hzK
          exact hdist.le
        simp [hgEq hCmem]
    have hconv : (∫ y : Pos d, η j y * g (q - y) ∂volume) = W j q := by
      simp [W, A, convolution_def, smul_eq_mul]
    calc
      smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩ q =
          ∫ y : Pos d, η j y * U (q - y) ∂volume :=
            (weightedTestsSmoothedPotential_integral ϑ U j q).symm
      _ = ∫ y : Pos d, η j y * g (q - y) ∂volume := hInt
      _ = W j q := hconv
  · intro j q
    have hderiv (v : Pos d) : fderiv ℝ (W j) q v ≤ (L : ℝ) * ‖v‖ := by
      apply (hdata j).2.1.fderiv_convolution_left_apply_le
        ((hdata j).1.of_le (by norm_num)) (hdata j).2.2.1 (hdata j).2.2.2.1
        hgLip.continuous.locallyIntegrable
      filter_upwards [self_mem_nhdsWithin] with s hs z hz
      have hdist := hgLip.dist_le_mul (q - z + s • v) (q - z)
      have hdist' : |g (q - z + s • v) - g (q - z)| ≤ (L : ℝ) * s * ‖v‖ := by
        simpa [Real.dist_eq, dist_eq_norm, norm_smul, Real.norm_of_nonneg hs.le,
          mul_assoc] using hdist
      have hdiffle : g (q - z + s • v) - g (q - z) ≤ s * ((L : ℝ) * ‖v‖) := by
        calc
          _ ≤ |g (q - z + s • v) - g (q - z)| := le_abs_self _
          _ ≤ _ := by nlinarith [hdist']
      calc
        g (q - z + s • v) = g (q - z) + (g (q - z + s • v) - g (q - z)) := by ring
        _ ≤ g (q - z) + s * ((L : ℝ) * ‖v‖) := by linarith
    have hbound : ∀ v, ‖fderiv ℝ (W j) q v‖ ≤ (L : ℝ) * ‖v‖ := by
      intro v
      have hup := hderiv v
      have hneg := hderiv (-v)
      have hlow : -((L : ℝ) * ‖v‖) ≤ fderiv ℝ (W j) q v := by
        have hneg' : -(fderiv ℝ (W j) q v) ≤ (L : ℝ) * ‖v‖ := by
          simpa using hneg
        linarith
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨hlow, hup⟩
    have hopen : ‖fderiv ℝ (W j) q‖ ≤ (L : ℝ) :=
      (fderiv ℝ (W j) q).opNorm_le_bound (by positivity) hbound
    rw [TauCeti.norm_gradient_eq_norm_fderiv]
    exact hopen

private theorem weightedTests_eventually_C2 {d : ℕ} (U : Pos d → ℝ) (ε : ℝ)
    (hε : 0 < ε)
    (D : Set (Phase d)) (hD : IsOpen D) (hLip : LocallyLipschitzOn (Phase.q '' D) U)
    (ϑ : Pos d → ℝ)
    (hϑ : ContDiff ℝ ∞ ϑ ∧ HasCompactSupport ϑ ∧ (∀ q, 0 ≤ ϑ q) ∧
      (∀ q, ϑ (-q) = ϑ q) ∧ tsupport ϑ ⊆ Metric.closedBall 0 1 ∧
      (∫ q, ϑ q ∂volume) = 1)
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseC2Test φ) (hφsupport : tsupport φ ⊆ D)
    (sign : GKEK.GibbsTestSign) :
    ∃ N : ℕ, ∀ j ≥ N,
      ContDiff ℝ 2 (GKEK.GibbsWeightedPhaseTest
        (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) ε sign φ) ∧
      HasCompactSupport (GKEK.GibbsWeightedPhaseTest
        (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) ε sign φ) ∧
      tsupport (GKEK.GibbsWeightedPhaseTest
        (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) ε sign φ) ⊆ tsupport φ := by
  let S : Set (Phase d) := tsupport φ
  let Kq : Set (Pos d) := Phase.q '' S
  have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
    exact continuous_fst.comp (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  have hKqcompact : IsCompact Kq := hφ.2.image hqcont
  have hKqD : Kq ⊆ Phase.q '' D := by
    rintro q ⟨x, hx, rfl⟩
    exact ⟨x, hφsupport hx, rfl⟩
  obtain ⟨δ, hδ, N, W, L, hW, hpot, hgradW⟩ :=
    weightedTestsLocalSmoothPotential U D hD hLip Kq hKqcompact hKqD ϑ hϑ
  refine ⟨N, ?_⟩
  intro j hj
  let Uj : Pos d → ℝ := smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
  let ψj : Phase d → ℝ := fun x =>
    φ x * Real.exp (sign.exponent * ham (W j) x / ε)
  have hqCD : ContDiff ℝ ∞ (Phase.q : Phase d → Pos d) := by
    change ContDiff ℝ ∞ (fun x : Phase d => (WithLp.ofLp x).1)
    exact ((ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).toContinuousLinearMap).contDiff
  have hpCD : ContDiff ℝ ∞ (Phase.p : Phase d → Pos d) := by
    change ContDiff ℝ ∞ (fun x : Phase d => (WithLp.ofLp x).2)
    exact ((ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).toContinuousLinearMap).contDiff
  have hWq : ContDiff ℝ ∞ (fun x : Phase d => W j x.q) := (hW j).comp hqCD
  have hPinner : ContDiff ℝ ∞ (fun x : Phase d => inner ℝ x.p x.p) :=
    contDiff_inner.comp (hpCD.prodMk hpCD)
  have hP : ContDiff ℝ ∞ (fun x : Phase d => ‖x.p‖ ^ 2 / 2) := by
    simpa [real_inner_self_eq_norm_sq] using hPinner.div_const (2 : ℝ)
  have hham : ContDiff ℝ ∞ (fun x : Phase d => ham (W j) x) := by
    change ContDiff ℝ ∞ (fun x : Phase d => W j x.q + ‖x.p‖ ^ 2 / 2)
    exact hWq.add hP
  have harg : ContDiff ℝ ∞ (fun x : Phase d => sign.exponent * ham (W j) x / ε) :=
    (hham.const_smul sign.exponent).div_const ε
  have hweight : ContDiff ℝ ∞ (fun x : Phase d =>
      Real.exp (sign.exponent * ham (W j) x / ε)) := Real.contDiff_exp.comp harg
  have hψj : ContDiff ℝ 2 ψj := by
    dsimp [ψj]
    exact hφ.1.mul (hweight.of_le (by norm_num))
  have hEq : GKEK.GibbsWeightedPhaseTest Uj ε sign φ = ψj := by
    funext x
    by_cases hφx : φ x = 0
    · simp [GKEK.GibbsWeightedPhaseTest, ψj, Uj, hφx]
    · have hxS : x ∈ S := subset_tsupport φ hφx
      have hxq : x.q ∈ Kq := ⟨x, hxS, rfl⟩
      have hpos : 0 < ENNReal.ofReal (δ / 2) :=
        ENNReal.ofReal_pos.mpr (half_pos hδ)
      have hthick : x.q ∈ Metric.thickening (δ / 2) Kq := by
        apply (Metric.mem_thickening_iff_exists_edist_lt Kq x.q).2
        exact ⟨x.q, hxq, by simpa using hpos⟩
      have hpot' := hpot j hj x.q hthick
      simp [GKEK.GibbsWeightedPhaseTest, ψj, Uj, ham, hpot']
  have hC2 : ContDiff ℝ 2
      (GKEK.GibbsWeightedPhaseTest Uj ε sign φ) := by
    rw [hEq]
    exact hψj
  exact ⟨hC2, (weightedTestsCompactSupport Uj ε hε sign φ hφ).1,
    (weightedTestsCompactSupport Uj ε hε sign φ hφ).2⟩

set_option maxHeartbeats 350000 in
-- This explicit slice derivative crosses the `WithLp` product equivalence and needs a modest
-- heartbeat increase while Lean normalizes the product coordinates.
private theorem weightedTests_momentum_formula {d : ℕ} (U : Pos d → ℝ) (ε : ℝ)
    (sign : GKEK.GibbsTestSign) (φ : Phase d → ℝ)
    (hφ : ContDiff ℝ 1 φ) (i : Fin d) (x : Phase d) :
    GKEK.phaseMomentumPartial (GKEK.GibbsWeightedPhaseTest U ε sign φ) i x =
      (GKEK.phaseMomentumPartial φ i x +
        φ x * ((sign.exponent / ε) * x.p i)) *
        Real.exp (sign.exponent * ham U x / ε) := by
  let f : Pos d → ℝ := fun p => φ (Phase.mk x.q p)
  let g : Pos d → ℝ := fun p => Real.exp (sign.exponent * ham U (Phase.mk x.q p) / ε)
  have hmk : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk x.q p) := by
    change ContDiff ℝ ∞
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm ∘
        fun p : Pos d => (x.q, p))
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm.contDiff).comp
      (contDiff_const.prodMk contDiff_id)
  have hf : DifferentiableAt ℝ f x.p := by
    dsimp [f]
    exact (hφ.differentiable (by norm_num)).differentiableAt.comp x.p
      (hmk.differentiable (by norm_num)).differentiableAt
  have hkin : HasFDerivAt (fun p : Pos d => ‖p‖ ^ 2 / 2)
      (innerSL ℝ x.p) x.p := by
    convert (hasStrictFDerivAt_norm_sq x.p).hasFDerivAt.mul_const (2⁻¹) using 1
    · ext p
      simp [div_eq_mul_inv, mul_comm]
    · ext v
      simp only [smul_apply, smul_eq_mul]
      ring
  have hham : HasFDerivAt (fun p : Pos d => ham U (Phase.mk x.q p))
      (innerSL ℝ x.p) x.p := by
    rw [show (fun p : Pos d => ham U (Phase.mk x.q p)) =
        (fun p => U x.q + ‖p‖ ^ 2 / 2) by
      funext p
      simp [ham, Phase.mk, Phase.q, Phase.p]]
    exact hkin.const_add (U x.q)
  have harg : HasFDerivAt (fun p : Pos d =>
      sign.exponent * ham U (Phase.mk x.q p) / ε)
      ((sign.exponent / ε) • innerSL ℝ x.p) x.p := by
    convert (hham.const_mul (sign.exponent / ε)) using 1
    · ext p
      simp [ham, Phase.mk, Phase.q, Phase.p]
      ring
  have hg' := harg.exp
  have hg : DifferentiableAt ℝ g x.p := hg'.differentiableAt
  change fderiv ℝ (fun p : Pos d => f p * g p) x.p
      (EuclideanSpace.single i 1) = _
  rw [fderiv_fun_mul hf hg]
  rw [hg'.fderiv]
  have hxmk : Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp (p := 2) x
  have hval : f x.p = φ x := by simpa [f] using congrArg φ hxmk
  have hhamVal : ham U (Phase.mk x.q x.p) = ham U x := congrArg (ham U) hxmk
  have hgval : g x.p = Real.exp (sign.exponent * ham U x / ε) := by
    dsimp [g]
    rw [hhamVal]
  have hderiv : fderiv ℝ f x.p (EuclideanSpace.single i 1) =
      GKEK.phaseMomentumPartial φ i x := rfl
  rw [hval, hgval, hhamVal]
  change _ + Real.exp (sign.exponent * ham U x / ε) *
      fderiv ℝ f x.p (EuclideanSpace.single i 1) = _
  rw [hderiv]
  simp only [ContinuousLinearMap.coe_coe, smul_apply,
    innerSL_apply_apply, EuclideanSpace.inner_single_right, one_mul]
  have hargVal : sign.exponent * ham U x / ε =
      sign.exponent * ε⁻¹ * ham U x := by ring
  rw [hargVal]
  simp only [starRingEnd_apply, star_trivial]
  ring

private def weightedTestsMomentumDirection {d : ℕ} (i : Fin d) : Phase d :=
  Phase.mk 0 (EuclideanSpace.single i 1)

private theorem weightedTests_phaseMomentumPartial_eq_lineDeriv {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ 1 φ) (i : Fin d) (x : Phase d) :
    GKEK.phaseMomentumPartial φ i x = lineDeriv ℝ φ x (weightedTestsMomentumDirection i) := by
  let e : Pos d := EuclideanSpace.single i 1
  let pslice : Pos d → ℝ := fun p => φ (Phase.mk x.q p)
  have hslice : ContDiff ℝ 1 pslice := by
    let L : Pos d →ₗ[ℝ] Phase d :=
      (WithLp.linearEquiv 2 ℝ (Pos d × Pos d)).symm.toLinearMap.comp
        (LinearMap.inr ℝ (Pos d) (Pos d))
    let f : Pos d → Phase d := fun p => Phase.mk x.q p
    have hmap (p : Pos d) : f p = L p + f 0 := by
      change WithLp.toLp 2 (x.q, p) =
        WithLp.toLp 2 (0, p) + WithLp.toLp 2 (x.q, 0)
      rw [← WithLp.toLp_add]
      congr 1
      ext <;> simp
    let A : Pos d →ᵃ[ℝ] Phase d := AffineMap.mk' f L 0 (by
      intro p
      simpa using hmap p)
    have hAcont : Continuous (A : Pos d → Phase d) := A.continuous_of_finiteDimensional
    let Ac : Pos d →ᴬ[ℝ] Phase d := ⟨A, hAcont⟩
    have hAc : ContDiff ℝ 1 (A : Pos d → Phase d) := Ac.contDiff
    simpa [Function.comp_def, A, f, pslice] using hφ.comp hAc
  have hpd : DifferentiableAt ℝ pslice x.p :=
    (hslice.differentiable (by norm_num)).differentiableAt
  have hphase : DifferentiableAt ℝ φ x :=
    (hφ.differentiable (by norm_num)).differentiableAt
  have hcoord : HasDerivAt (fun t : ℝ => pslice (x.p + t • e))
      (fderiv ℝ pslice x.p e) 0 := by
    have hline : HasDerivAt (fun t : ℝ => x.p + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.p
    have hpd0 : HasFDerivAt pslice (fderiv ℝ pslice x.p)
        (x.p + (0 : ℝ) • e) := by simpa using hpd.hasFDerivAt
    simpa [Function.comp_def] using hpd0.comp_hasDerivAt 0 hline
  have hphaseLine : HasDerivAt (fun t : ℝ => φ (x + t • weightedTestsMomentumDirection i))
      (fderiv ℝ φ x (weightedTestsMomentumDirection i)) 0 :=
    hphase.hasFDerivAt.hasLineDerivAt (weightedTestsMomentumDirection i)
  have hphaseCoord (t : ℝ) :
      Phase.mk x.q (x.p + t • e) = x + t • weightedTestsMomentumDirection i := by
    apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
    apply Prod.ext <;>
      simp [weightedTestsMomentumDirection, Phase.mk, Phase.q, Phase.p,
        WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hfun : (fun t : ℝ => pslice (x.p + t • e)) =
      (fun t => φ (x + t • weightedTestsMomentumDirection i)) := by
    funext t
    exact congrArg φ (hphaseCoord t)
  rw [GKEK.phaseMomentumPartial]
  change fderiv ℝ pslice x.p e = lineDeriv ℝ φ x (weightedTestsMomentumDirection i)
  rw [lineDeriv, ← hfun]
  exact hcoord.deriv.symm

private theorem weightedTests_phaseMomentumPartial_eq_fderiv {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ 1 φ) (i : Fin d) (x : Phase d) :
    GKEK.phaseMomentumPartial φ i x =
      fderiv ℝ φ x (weightedTestsMomentumDirection i) := by
  rw [weightedTests_phaseMomentumPartial_eq_lineDeriv φ hφ i x]
  exact ((hφ.differentiable (by norm_num)).differentiableAt).lineDeriv_eq_fderiv

private theorem weightedTests_phaseMomentumPartial_contDiff {d : ℕ}
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseC2Test φ) (i : Fin d) :
    ContDiff ℝ 1 (GKEK.phaseMomentumPartial φ i) := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by norm_num)
  have hF : ContDiff ℝ 1 (fun y : Phase d × Phase d =>
      fderiv ℝ φ y.1 y.2) := hφ.1.contDiff_fderiv_apply (m := 1) (by norm_num)
  have hmap : ContDiff ℝ 1 (fun x : Phase d => (x, weightedTestsMomentumDirection i)) :=
    contDiff_id.prodMk contDiff_const
  have hright : ContDiff ℝ 1 (fun x : Phase d =>
      fderiv ℝ φ x (weightedTestsMomentumDirection i)) := by
    simpa [Function.comp_def] using hF.comp hmap
  have heq : GKEK.phaseMomentumPartial φ i = fun x =>
      fderiv ℝ φ x (weightedTestsMomentumDirection i) := by
    funext x
    exact weightedTests_phaseMomentumPartial_eq_fderiv φ hφ1 i x
  rw [heq]
  exact hright

private theorem weightedTests_phaseMomentumPartial_continuous {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ 1 φ) (i : Fin d) :
    Continuous (GKEK.phaseMomentumPartial φ i) := by
  have hF : ContDiff ℝ 0 (fun y : Phase d × Phase d => fderiv ℝ φ y.1 y.2) :=
    hφ.contDiff_fderiv_apply (m := 0) (by norm_num)
  have hmapInf : ContDiff ℝ ∞ (fun x : Phase d => (x, weightedTestsMomentumDirection i)) := by
    fun_prop
  have hmap : ContDiff ℝ 0 (fun x : Phase d => (x, weightedTestsMomentumDirection i)) :=
    hmapInf.of_le (by norm_num)
  have hright : ContDiff ℝ 0 (fun x : Phase d =>
      fderiv ℝ φ x (weightedTestsMomentumDirection i)) := by
    simpa [Function.comp_def] using hF.comp hmap
  have heq : GKEK.phaseMomentumPartial φ i = fun x =>
      fderiv ℝ φ x (weightedTestsMomentumDirection i) := by
    funext x
    exact weightedTests_phaseMomentumPartial_eq_fderiv φ hφ i x
  rw [heq]
  exact hright.continuous

/-- The momentum derivative of a Gibbs weighted test in item (item:weighted-tests-convergence) has
an explicit product formula. -/
theorem weightedTestsMomentumFormula {d : ℕ} (U : Pos d → ℝ) (ε : ℝ) (_hε : 0 < ε)
    (sign : GKEK.GibbsTestSign) (φ : Phase d → ℝ)
    (hφ : GKEK.IsPhaseC2Test φ) (i : Fin d) (x : Phase d) :
    GKEK.phaseMomentumPartial (GKEK.GibbsWeightedPhaseTest U ε sign φ) i x =
      (GKEK.phaseMomentumPartial φ i x +
        φ x * ((sign.exponent / ε) * x.p i)) *
        Real.exp (sign.exponent * ham U x / ε) :=
  weightedTests_momentum_formula U ε sign φ (hφ.1.of_le (by norm_num)) i x

/-- Eventual `C²` regularity and support of the weighted tests in item
(item:weighted-tests-convergence). -/
theorem weightedTestsEventualC2 {d : ℕ} (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (D : Set (Phase d)) (hD : IsOpen D) (hLip : LocallyLipschitzOn (Phase.q '' D) U)
    (ϑ : Pos d → ℝ)
    (hϑ : ContDiff ℝ ∞ ϑ ∧ HasCompactSupport ϑ ∧ (∀ q, 0 ≤ ϑ q) ∧
      (∀ q, ϑ (-q) = ϑ q) ∧ tsupport ϑ ⊆ Metric.closedBall 0 1 ∧
      (∫ q, ϑ q ∂volume) = 1)
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseC2Test φ) (hφsupport : tsupport φ ⊆ D)
    (sign : GKEK.GibbsTestSign) :
    ∃ N : ℕ, ∀ j ≥ N,
      ContDiff ℝ 2 (GKEK.GibbsWeightedPhaseTest
        (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) ε sign φ) ∧
      HasCompactSupport (GKEK.GibbsWeightedPhaseTest
        (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) ε sign φ) ∧
      tsupport (GKEK.GibbsWeightedPhaseTest
        (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) ε sign φ) ⊆ tsupport φ :=
  weightedTests_eventually_C2 U ε hε D hD hLip ϑ hϑ φ hφ hφsupport sign

/-- Local uniform convergence of the mollified potential on compact configuration sets in the open
projection, used for item (item:weighted-tests-convergence). -/
theorem weightedTestsSmoothedPotential_uniformOn {d : ℕ} (U : Pos d → ℝ)
    (D : Set (Phase d)) (hD : IsOpen D) (hLip : LocallyLipschitzOn (Phase.q '' D) U)
    (Kq : Set (Pos d)) (hKq : IsCompact Kq) (hKqD : Kq ⊆ Phase.q '' D)
    (ϑ : Pos d → ℝ)
    (hϑ : ContDiff ℝ ∞ ϑ ∧ HasCompactSupport ϑ ∧ (∀ q, 0 ≤ ϑ q) ∧
      (∀ q, ϑ (-q) = ϑ q) ∧ (∫ q, ϑ q ∂volume) = 1) :
    TendstoUniformlyOn
      (fun j q => smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩ q) U atTop Kq := by
  let η : ℕ → Pos d → ℝ := fun j y => ((j : ℝ) + 1) ^ d * ϑ (((j : ℝ) + 1) • y)
  let Ω : Opens (Unit × Pos d) :=
    ⟨Set.univ ×ˢ (Phase.q '' D), isOpen_univ.prod (weightedTestsConfigurationProjectionOpen D hD)⟩
  let K : Set (Unit × Pos d) := Set.univ ×ˢ Kq
  let f : Unit × Pos d → ℝ := fun _q => U _q.2
  have hKcompact : IsCompact K := isCompact_univ.prod hKq
  have hKΩ : K ⊆ (Ω : Set (Unit × Pos d)) := by
    rintro ⟨u, q⟩ ⟨-, hq⟩
    exact ⟨Set.mem_univ u, hKqD hq⟩
  have hfCont : ContinuousOn f (Ω : Set (Unit × Pos d)) := by
    apply hLip.continuousOn.comp continuousOn_snd
    intro z hz
    exact hz.2
  rcases hϑ with ⟨hϑsmooth, hϑcompact, hϑnonneg, hϑsymm, hϑmass⟩
  obtain ⟨Rϑ, hRϑ, hϑsupport⟩ :=
    hϑcompact.isCompact.isBounded.subset_closedBall_lt 0 (0 : Pos d)
  let r : ℕ → ℝ := fun j => Rϑ * ((j : ℝ) + 1)⁻¹
  have hdata := weightedTestsConvergenceKernelOfRadius ϑ Rϑ (le_of_lt hRϑ)
    ⟨hϑsmooth, hϑcompact, hϑnonneg, hϑsymm, hϑsupport, hϑmass⟩
  have hηsmooth : ∀ j, ContDiff ℝ ∞ (η j) := by
    intro j
    exact (hdata j).1
  have hηnonneg : ∀ j y, 0 ≤ η j y := by
    intro j y
    exact (hdata j).2.2.1 y
  have hηint : ∀ j, (∫ y, η j y ∂volume) = 1 := by
    intro j
    exact (hdata j).2.2.2.1
  have hηsupport : ∀ j, tsupport (η j) ⊆ {y : Pos d | ‖y‖ ≤ r j} := by
    intro j y hy
    have hy' := (hdata j).2.2.2.2 hy
    simpa [r, Metric.mem_closedBall, dist_eq_norm] using hy'
  have hrpos : ∀ j, 0 < r j := by
    intro j
    dsimp [r]
    positivity
  have hr : Tendsto r atTop (𝓝 0) := by
    have hbase : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop := by
      exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun j : ℕ => ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp hbase
    simpa [r] using (tendsto_const_nhds (x := Rϑ)).mul hinv
  have hconv := GKEK.Internal.Std.approximateIdentity_uniform Ω K hKcompact hKΩ
    f hfCont η r hηnonneg hηint hηsupport hrpos hr
  apply Metric.tendstoUniformlyOn_iff.2
  intro δ hδ
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hconv δ hδ] with j hj
  intro q hq
  have hq' : (((), q) : Unit × Pos d) ∈ K := ⟨Set.mem_univ (), hq⟩
  have happrox := hj ((), q) hq'
  simpa [dist_eq_norm, K, f, η, weightedTestsSmoothedPotential_integral, dist_comm] using happrox

private theorem weightedTests_uniformAmplitudeConvergence {d : ℕ} (U : Pos d → ℝ)
    (ε : ℝ) (D : Set (Phase d)) (hD : IsOpen D)
    (hLip : LocallyLipschitzOn (Phase.q '' D) U)
    (ϑ : Pos d → ℝ)
    (hϑ : ContDiff ℝ ∞ ϑ ∧ HasCompactSupport ϑ ∧ (∀ q, 0 ≤ ϑ q) ∧
      (∀ q, ϑ (-q) = ϑ q) ∧ tsupport ϑ ⊆ Metric.closedBall 0 1 ∧
      (∫ q, ϑ q ∂volume) = 1)
    (φ : Phase d → ℝ) (S : Set (Phase d)) (hScompact : IsCompact S)
    (hSD : S ⊆ D) (hφzero : ∀ x, x ∉ S → φ x = 0)
    (hφcont : ContinuousOn φ S) (sign : GKEK.GibbsTestSign) :
    UniformlyConverges
      (fun j x => φ x * Real.exp
        (sign.exponent * ham (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) x / ε))
      (fun x => φ x * Real.exp (sign.exponent * ham U x / ε)) := by
  classical
  let Kq : Set (Pos d) := Phase.q '' S
  let Uj : ℕ → Pos d → ℝ := fun j => smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
  let a : Phase d → ℝ := fun x => sign.exponent * ham U x / ε
  let aj : ℕ → Phase d → ℝ := fun j x => sign.exponent * ham (Uj j) x / ε
  let c : ℝ := sign.exponent / ε
  have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
    exact continuous_fst.comp (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  have hKqcompact : IsCompact Kq := hScompact.image hqcont
  have hKqD : Kq ⊆ Phase.q '' D := by
    rintro q ⟨x, hx, rfl⟩
    exact ⟨x, hSD hx, rfl⟩
  have hU := weightedTestsSmoothedPotential_uniformOn U D hD hLip Kq hKqcompact hKqD ϑ
    ⟨hϑ.1, hϑ.2.1, hϑ.2.2.1, hϑ.2.2.2.1, hϑ.2.2.2.2.2⟩
  have hUevent : ∀ δ : ℝ, 0 < δ →
      ∀ᶠ j : ℕ in atTop, ∀ q ∈ Kq, |Uj j q - U q| < δ := by
    intro δ hδ
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hU δ hδ] with j hj
    intro q hq
    have hdist := hj q hq
    simpa [dist_eq_norm, Real.norm_eq_abs, abs_sub_comm, Uj] using hdist
  have harg_eq (j : ℕ) (x : Phase d) :
      aj j x - a x = c * (Uj j x.q - U x.q) := by
    dsimp [aj, a, c]
    rw [ham, ham]
    ring
  have hhamCont : ContinuousOn (fun x : Phase d => ham U x) S := by
    have huCont : ContinuousOn (fun x : Phase d => U x.q) S := by
      apply hLip.continuousOn.comp hqcont.continuousOn
      intro x hx
      exact ⟨x, hSD hx, rfl⟩
    have hpcont : Continuous (Phase.p : Phase d → Pos d) := by
      change Continuous (fun x : Phase d => (WithLp.ofLp x).2)
      exact continuous_snd.comp (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
    have hpCont : ContinuousOn (fun x : Phase d => ‖x.p‖ ^ 2 / 2) S := by fun_prop
    change ContinuousOn (fun x : Phase d => U x.q + ‖x.p‖ ^ 2 / 2) S
    exact huCont.add hpCont
  have haCont : ContinuousOn a S := by
    dsimp [a]
    exact (hhamCont.const_mul sign.exponent).div_const ε
  have hexpCont : ContinuousOn (fun x : Phase d => Real.exp (a x)) S :=
    Real.continuous_exp.comp_continuousOn haCont
  obtain ⟨Bφ₀, hBφ₀⟩ := hScompact.exists_bound_of_continuousOn hφcont
  obtain ⟨Be₀, hBe₀⟩ := hScompact.exists_bound_of_continuousOn hexpCont
  let Bφ : ℝ := max 1 Bφ₀
  let Be : ℝ := max 1 Be₀
  have hBφ : 0 ≤ Bφ := by dsimp [Bφ]; positivity
  have hBe : 0 ≤ Be := by dsimp [Be]; positivity
  have hφBound : ∀ x ∈ S, |φ x| ≤ Bφ := by
    intro x hx
    have h := hBφ₀ x hx
    dsimp [Bφ]
    simpa [Real.norm_eq_abs] using le_trans h (le_max_right 1 Bφ₀)
  have hexpBound : ∀ x ∈ S, |Real.exp (a x)| ≤ Be := by
    intro x hx
    have h := hBe₀ x hx
    dsimp [Be]
    have hp := Real.exp_pos (a x)
    simpa [Real.norm_eq_abs, abs_of_pos hp] using le_trans h (le_max_right 1 Be₀)
  dsimp [UniformlyConverges]
  intro η hη
  let ν : ℝ := η / (Bφ * Be + 1)
  have hν : 0 < ν := by dsimp [ν]; positivity
  obtain ⟨δexp, hδexp, hExpNear⟩ :=
    (Metric.continuousAt_iff.mp (Real.continuous_exp.continuousAt (x := 0))) ν hν
  have hargEvent : ∀ᶠ j : ℕ in atTop, ∀ x ∈ S, |aj j x - a x| < δexp := by
    let δU : ℝ := δexp / (|c| + 1)
    have hδU : 0 < δU := by dsimp [δU]; positivity
    filter_upwards [hUevent δU hδU] with j hj
    intro x hx
    have hqx : x.q ∈ Kq := ⟨x, hx, rfl⟩
    have hUerr := hj x.q hqx
    rw [harg_eq]
    calc
      |c * (Uj j x.q - U x.q)| = |c| * |Uj j x.q - U x.q| := abs_mul _ _
      _ ≤ |c| * δU := mul_le_mul_of_nonneg_left hUerr.le (abs_nonneg c)
      _ < δexp := by
        dsimp [δU]
        have hfrac : |c| / (|c| + 1) < 1 := by
          apply (div_lt_one (by positivity)).2
          linarith
        calc
          |c| * (δexp / (|c| + 1)) = δexp * (|c| / (|c| + 1)) := by ring
          _ < δexp := by simpa using (mul_lt_mul_of_pos_left hfrac hδexp)
  filter_upwards [hargEvent] with j hj x
  by_cases hx : x ∈ S
  · have hnear : dist (aj j x - a x) 0 < δexp := by
      simpa [dist_eq_norm, Real.norm_eq_abs, abs_sub_comm] using hj x hx
    have hexpNear := hExpNear hnear
    have hexpDiff : |Real.exp (aj j x - a x) - 1| < ν := by
      simpa [dist_eq_norm, Real.norm_eq_abs, Real.exp_zero, abs_sub_comm] using hexpNear
    have hfactor : Real.exp (aj j x) - Real.exp (a x) =
        Real.exp (a x) * (Real.exp (aj j x - a x) - 1) := by
      nth_rewrite 1 [show aj j x = a x + (aj j x - a x) by ring]
      rw [Real.exp_add, mul_sub, mul_one]
    have hfinal : |φ x * Real.exp (aj j x) - φ x * Real.exp (a x)| < η := by
      rw [← mul_sub, hfactor]
      calc
        |φ x * (Real.exp (a x) * (Real.exp (aj j x - a x) - 1))| =
            |φ x| * |Real.exp (a x)| * |Real.exp (aj j x - a x) - 1| := by
              calc
                |φ x * (Real.exp (a x) * (Real.exp (aj j x - a x) - 1))| =
                    |φ x| * |Real.exp (a x) * (Real.exp (aj j x - a x) - 1)| := abs_mul _ _
                _ = |φ x| * (|Real.exp (a x)| * |Real.exp (aj j x - a x) - 1|) := by
                      rw [abs_mul]
                _ = |φ x| * |Real.exp (a x)| * |Real.exp (aj j x - a x) - 1| := by
                      rw [mul_assoc]
        _ ≤ Bφ * (Be * ν) := by
              calc
                |φ x| * |Real.exp (a x)| * |Real.exp (aj j x - a x) - 1|
                    ≤ (Bφ * Be) * |Real.exp (aj j x - a x) - 1| := by
                      exact mul_le_mul_of_nonneg_right
                        (mul_le_mul (hφBound x hx) (hexpBound x hx)
                          (abs_nonneg _) hBφ) (abs_nonneg _)
                _ ≤ (Bφ * Be) * ν :=
                      mul_le_mul_of_nonneg_left hexpDiff.le (mul_nonneg hBφ hBe)
                _ = Bφ * (Be * ν) := by ring
        _ < η := by
              dsimp [ν]
              have hden : 0 < Bφ * Be + 1 := by positivity
              calc
                Bφ * (Be * (η / (Bφ * Be + 1))) =
                    η * ((Bφ * Be) / (Bφ * Be + 1)) := by ring
                _ < η * 1 := mul_lt_mul_of_pos_left
                  ((div_lt_one hden).2 (by linarith)) hη
                _ = η := by ring
    simpa [GKEK.GibbsWeightedPhaseTest, a, aj] using hfinal
  · simpa [hφzero x hx] using hη

/-- Uniform convergence of the weighted tests themselves in item (item:weighted-tests-convergence).
-/
theorem weightedTestsUniformConvergence {d : ℕ} (U : Pos d → ℝ) (ε : ℝ) (_hε : 0 < ε)
    (D : Set (Phase d)) (hD : IsOpen D) (hLip : LocallyLipschitzOn (Phase.q '' D) U)
    (ϑ : Pos d → ℝ)
    (hϑ : ContDiff ℝ ∞ ϑ ∧ HasCompactSupport ϑ ∧ (∀ q, 0 ≤ ϑ q) ∧
      (∀ q, ϑ (-q) = ϑ q) ∧ tsupport ϑ ⊆ Metric.closedBall 0 1 ∧
      (∫ q, ϑ q ∂volume) = 1)
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseC2Test φ) (hφsupport : tsupport φ ⊆ D)
    (sign : GKEK.GibbsTestSign) :
    let Uj : ℕ → Pos d → ℝ := fun j => smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
    let vj : ℕ → Phase d → ℝ := fun j x => GKEK.GibbsWeightedPhaseTest (Uj j) ε sign φ x
    let v : Phase d → ℝ := fun x => φ x * Real.exp (sign.exponent * ham U x / ε)
    UniformlyConverges vj v := by
  exact weightedTests_uniformAmplitudeConvergence U ε D hD hLip ϑ hϑ φ
    (tsupport φ) hφ.2 hφsupport
    (fun x hx => image_eq_zero_of_notMem_tsupport hx)
    hφ.1.continuous.continuousOn sign

private theorem weightedTests_firstMomentumUniformConvergence {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (D : Set (Phase d)) (hD : IsOpen D)
    (hLip : LocallyLipschitzOn (Phase.q '' D) U) (ϑ : Pos d → ℝ)
    (hϑ : ContDiff ℝ ∞ ϑ ∧ HasCompactSupport ϑ ∧ (∀ q, 0 ≤ ϑ q) ∧
      (∀ q, ϑ (-q) = ϑ q) ∧ tsupport ϑ ⊆ Metric.closedBall 0 1 ∧
      (∫ q, ϑ q ∂volume) = 1)
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseC2Test φ)
    (hφsupport : tsupport φ ⊆ D) (sign : GKEK.GibbsTestSign) :
    ∀ i : Fin d,
      UniformlyConverges
        (fun j x => GKEK.phaseMomentumPartial
          (GKEK.GibbsWeightedPhaseTest
            (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) ε sign φ) i x)
        (fun x => GKEK.phaseMomentumPartial
          (fun y => φ y * Real.exp (sign.exponent * ham U y / ε)) i x) := by
  classical
  let S : Set (Phase d) := tsupport φ
  intro i
  let α : Phase d → ℝ := fun x =>
    GKEK.phaseMomentumPartial φ i x + φ x * ((sign.exponent / ε) * x.p i)
  have hScompact : IsCompact S := hφ.2
  have hαCont : ContDiff ℝ 1 α := by
    have hpartial := weightedTests_phaseMomentumPartial_contDiff φ hφ i
    have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by norm_num)
    have hp : ContDiff ℝ ∞ (Phase.p : Phase d → Pos d) := by
      change ContDiff ℝ ∞ (fun x : Phase d => (WithLp.ofLp x).2)
      exact ((ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).toContinuousLinearMap).contDiff
    have hcoordinate : ContDiff ℝ ∞ (fun x : Phase d => x.p i) := by
      change ContDiff ℝ ∞ (fun x : Phase d => (EuclideanSpace.proj i) x.p)
      exact (EuclideanSpace.proj i).contDiff.comp hp
    dsimp [α]
    exact hpartial.add (hφ1.mul ((hcoordinate.const_smul (sign.exponent / ε)).of_le
      (by norm_num)))
  have hαzero : ∀ x, x ∉ S → α x = 0 := by
    intro x hx
    have hφzero : φ x = 0 := by
      by_contra hne
      exact hx (subset_tsupport φ hne)
    have hfd : fderiv ℝ φ x = 0 :=
      fderiv_of_notMem_tsupport ℝ (by simpa [S] using hx)
    have hpartial : GKEK.phaseMomentumPartial φ i x = 0 := by
      rw [weightedTests_phaseMomentumPartial_eq_fderiv φ (hφ.1.of_le (by norm_num)) i x]
      simp [hfd]
    simp [α, hφzero, hpartial]
  have hαcontOn : ContinuousOn α S := hαCont.continuous.continuousOn
  have hUniform := weightedTests_uniformAmplitudeConvergence U ε D hD hLip ϑ hϑ
    α S hScompact (by simpa [S] using hφsupport) hαzero hαcontOn sign
  have hformula (j : ℕ) (x : Phase d) :
      GKEK.phaseMomentumPartial
          (GKEK.GibbsWeightedPhaseTest
            (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) ε sign φ) i x =
        α x * Real.exp (sign.exponent *
          ham (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) x / ε) := by
    exact weightedTests_momentum_formula _ _ _ _ (hφ.1.of_le (by norm_num)) i x
  have hformulaLimit (x : Phase d) :
      GKEK.phaseMomentumPartial
          (fun y => φ y * Real.exp (sign.exponent * ham U y / ε)) i x =
        α x * Real.exp (sign.exponent * ham U x / ε) := by
    exact weightedTests_momentum_formula U ε sign φ (hφ.1.of_le (by norm_num)) i x
  dsimp [UniformlyConverges] at hUniform ⊢
  intro η hη
  filter_upwards [hUniform η hη] with j hj
  intro x
  simpa [α, hformula j x, hformulaLimit x] using hj x

private theorem weightedTests_secondMomentumUniformConvergence {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (D : Set (Phase d)) (hD : IsOpen D)
    (hLip : LocallyLipschitzOn (Phase.q '' D) U) (ϑ : Pos d → ℝ)
    (hϑ : ContDiff ℝ ∞ ϑ ∧ HasCompactSupport ϑ ∧ (∀ q, 0 ≤ ϑ q) ∧
      (∀ q, ϑ (-q) = ϑ q) ∧ tsupport ϑ ⊆ Metric.closedBall 0 1 ∧
      (∫ q, ϑ q ∂volume) = 1)
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseC2Test φ)
    (hφsupport : tsupport φ ⊆ D) (sign : GKEK.GibbsTestSign) :
    ∀ i j : Fin d,
      UniformlyConverges
        (fun n x => GKEK.phaseMomentumPartial
          (GKEK.phaseMomentumPartial
            (GKEK.GibbsWeightedPhaseTest
              (smoothedPotential ϑ U ⟨n + 1, Nat.succ_pos n⟩) ε sign φ) i) j x)
        (fun x => GKEK.phaseMomentumPartial
          (GKEK.phaseMomentumPartial
            (fun y => φ y * Real.exp (sign.exponent * ham U y / ε)) i) j x) := by
  classical
  let S : Set (Phase d) := tsupport φ
  let c : ℝ := sign.exponent / ε
  intro i j
  let α : Phase d → ℝ := fun x =>
    GKEK.phaseMomentumPartial φ i x + φ x * (c * x.p i)
  let β : Phase d → ℝ := fun x =>
    GKEK.phaseMomentumPartial α j x + α x * (c * x.p j)
  have hScompact : IsCompact S := hφ.2
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by norm_num)
  have hpartial1 := weightedTests_phaseMomentumPartial_contDiff φ hφ i
  have hp : ContDiff ℝ ∞ (Phase.p : Phase d → Pos d) := by
    change ContDiff ℝ ∞ (fun x : Phase d => (WithLp.ofLp x).2)
    exact ((ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).toContinuousLinearMap).contDiff
  have hpi : ContDiff ℝ ∞ (fun x : Phase d => x.p i) := by
    change ContDiff ℝ ∞ (fun x : Phase d => (EuclideanSpace.proj i) x.p)
    exact (EuclideanSpace.proj i).contDiff.comp hp
  have hα1 : ContDiff ℝ 1 α := by
    dsimp [α, c]
    exact hpartial1.add (hφ1.mul ((hpi.const_smul (sign.exponent / ε)).of_le
      (by norm_num)))
  have hαzero : ∀ x, x ∉ S → α x = 0 := by
    intro x hx
    have hφzero : φ x = 0 := by
      by_contra hne
      exact hx (subset_tsupport φ hne)
    have hfd : fderiv ℝ φ x = 0 :=
      fderiv_of_notMem_tsupport ℝ (by simpa [S] using hx)
    have hpartial : GKEK.phaseMomentumPartial φ i x = 0 := by
      rw [weightedTests_phaseMomentumPartial_eq_fderiv φ hφ1 i x]
      simp [hfd]
    simp [α, hφzero, hpartial, c]
  have hαsupport : tsupport α ⊆ S := by
    apply closure_minimal
    · intro x hx
      by_contra hxs
      exact (Function.mem_support.mp hx) (hαzero x hxs)
    · exact hScompact.isClosed
  have hβcont : Continuous β := by
    have hpartial : Continuous (GKEK.phaseMomentumPartial α j) :=
      weightedTests_phaseMomentumPartial_continuous α hα1 j
    have hαcont : Continuous α := hα1.continuous
    have hpicont : Continuous (fun x : Phase d => x.p j) := by
      change Continuous (fun x : Phase d => (EuclideanSpace.proj j) x.p)
      exact (EuclideanSpace.proj j).continuous.comp hp.continuous
    dsimp [β, c]
    exact hpartial.add (hαcont.mul (continuous_const.mul hpicont))
  have hβzero : ∀ x, x ∉ S → β x = 0 := by
    intro x hx
    have hαx : α x = 0 := hαzero x hx
    have hxα : x ∉ tsupport α := fun hxα => hx (hαsupport hxα)
    have hfd : fderiv ℝ α x = 0 := fderiv_of_notMem_tsupport ℝ hxα
    have hpartial : GKEK.phaseMomentumPartial α j x = 0 := by
      rw [weightedTests_phaseMomentumPartial_eq_fderiv α hα1 j x]
      simp [hfd]
    simp [β, hαx, hpartial, c]
  have hUniform := weightedTests_uniformAmplitudeConvergence U ε D hD hLip ϑ hϑ
    β S hScompact (by simpa [S] using hφsupport) hβzero hβcont.continuousOn sign
  have hfirst (W : Pos d → ℝ) (x : Phase d) :
      GKEK.phaseMomentumPartial (GKEK.GibbsWeightedPhaseTest W ε sign φ) i x =
        α x * Real.exp (sign.exponent * ham W x / ε) := by
    exact weightedTests_momentum_formula W ε sign φ hφ1 i x
  have hsecond (W : Pos d → ℝ) (x : Phase d) :
      GKEK.phaseMomentumPartial
        (GKEK.phaseMomentumPartial (GKEK.GibbsWeightedPhaseTest W ε sign φ) i) j x =
        β x * Real.exp (sign.exponent * ham W x / ε) := by
    have hEq : GKEK.phaseMomentumPartial
        (GKEK.GibbsWeightedPhaseTest W ε sign φ) i =
        (fun y => α y * Real.exp (sign.exponent * ham W y / ε)) := by
      funext y
      exact hfirst W y
    rw [hEq]
    exact weightedTests_momentum_formula W ε sign α hα1 j x
  dsimp [UniformlyConverges] at hUniform ⊢
  intro η hη
  filter_upwards [hUniform η hη] with n hn
  intro x
  rw [hsecond (smoothedPotential ϑ U ⟨n + 1, Nat.succ_pos n⟩) x]
  have hlim : GKEK.phaseMomentumPartial
      (GKEK.phaseMomentumPartial
        (fun y => φ y * Real.exp (sign.exponent * ham U y / ε)) i) j x =
      β x * Real.exp (sign.exponent * ham U x / ε) := by
    have h := hsecond U x
    change GKEK.phaseMomentumPartial
      (GKEK.phaseMomentumPartial
        (fun y => φ y * Real.exp (sign.exponent * ham U y / ε)) i) j x = _
      at h
    exact h
  rw [hlim]
  simpa [α, β, c] using hn x

private theorem weightedTests_uniformOn_compact_eLpNorm {α : Type*}
    [TopologicalSpace α] [T2Space α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {K : Set α} (hK : IsCompact K) (μ : Measure α)
    [IsFiniteMeasureOnCompacts μ]
    (f : ℕ → α → ℝ) (g : α → ℝ)
    (hf : ∀ᶠ n in atTop, ContinuousOn (f n) K) (hg : ContinuousOn g K)
    (hfg : UniformlyConverges f g) :
    ∀ η : ℝ≥0∞, 0 < η → ∃ N, ∀ n ≥ N,
      eLpNorm (fun x => f n x - g x) 2 (μ.restrict K) < η := by
  classical
  intro η hη
  have hKmeas : MeasurableSet K := hK.measurableSet
  have hμK : μ K < (⊤ : ℝ≥0∞) := hK.measure_lt_top
  obtain ⟨Ncont, hcont⟩ := eventually_atTop.1 hf
  by_cases hηtop : η = (⊤ : ℝ≥0∞)
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (hfg 1 (by norm_num))
    refine ⟨max N Ncont, fun n hn => ?_⟩
    have hncont : Ncont ≤ n := le_trans (le_max_right _ _) hn
    have hnconv : N ≤ n := le_trans (le_max_left _ _) hn
    have hfn : ContinuousOn (f n) K := hcont n hncont
    have hcont' := (hfn.sub hg).aestronglyMeasurable_of_isCompact
      (μ := μ) hK hKmeas
    have hbound : ∀ᵐ x ∂(μ.restrict K), ‖f n x - g x‖ ≤ 1 := by
      filter_upwards [ae_restrict_mem hKmeas] with x hx
      exact (hN n hnconv x).le
    have hnorm := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) hcont' hbound
    change eLpNorm (fun x => f n x - g x) 2 (μ.restrict K) ≤ _ at hnorm
    have hpowtop : (μ K) ^ (1 / 2 : ℝ) < (⊤ : ℝ≥0∞) :=
      ENNReal.rpow_lt_top_of_nonneg (by norm_num) hμK.ne
    have hboundtop : (μ K) ^ (1 / 2 : ℝ) * ENNReal.ofReal 1 < (⊤ : ℝ≥0∞) :=
      ENNReal.mul_lt_top hpowtop ENNReal.ofReal_lt_top
    have hnorm' : eLpNorm (fun x => f n x - g x) 2 (μ.restrict K) ≤
        (μ K) ^ (1 / 2 : ℝ) * ENNReal.ofReal 1 := by
      simpa [Measure.restrict_apply_univ, ENNReal.toReal_ofNat] using hnorm
    rw [hηtop]
    exact lt_of_le_of_lt hnorm' hboundtop
  · have hηfinite : η < (⊤ : ℝ≥0∞) := lt_top_iff_ne_top.mpr hηtop
    let δ : ℝ := η.toReal / (2 * ((μ K).toReal.sqrt + 1))
    have hδ : 0 < δ := by
      dsimp [δ]
      have : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηfinite.ne
      positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hfg δ hδ)
    refine ⟨max N Ncont, fun n hn => ?_⟩
    have hncont : Ncont ≤ n := le_trans (le_max_right _ _) hn
    have hnconv : N ≤ n := le_trans (le_max_left _ _) hn
    have hfn : ContinuousOn (f n) K := hcont n hncont
    have hcont' := (hfn.sub hg).aestronglyMeasurable_of_isCompact
      (μ := μ) hK hKmeas
    have hbound : ∀ᵐ x ∂(μ.restrict K), ‖f n x - g x‖ ≤ δ := by
      filter_upwards [ae_restrict_mem hKmeas] with x hx
      exact (hN n hnconv x).le
    have hnorm := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) hcont' hbound
    have hμrpow : (μ.restrict K) Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ =
        (μ K) ^ (1 / 2 : ℝ) := by
      rw [Measure.restrict_apply_univ K]
      norm_num [ENNReal.toReal_ofNat]
    rw [hμrpow] at hnorm
    have hpowtop : (μ K) ^ (1 / 2 : ℝ) < (⊤ : ℝ≥0∞) :=
      ENNReal.rpow_lt_top_of_nonneg (by norm_num) hμK.ne
    have hpowreal : ((μ K) ^ (1 / 2 : ℝ)).toReal = (μ K).toReal.sqrt := by
      rw [← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
    have hpow_eq : (μ K) ^ (1 / 2 : ℝ) = ENNReal.ofReal ((μ K).toReal.sqrt) := by
      rw [← ENNReal.ofReal_toReal hpowtop.ne]
      rw [hpowreal]
    have hnorm' : eLpNorm (fun x => f n x - g x) 2 (μ.restrict K) ≤
        ENNReal.ofReal (δ * (μ K).toReal.sqrt) := by
      calc
        _ ≤ (μ K) ^ (1 / 2 : ℝ) * ENNReal.ofReal δ := hnorm
        _ = ENNReal.ofReal ((μ K).toReal.sqrt) * ENNReal.ofReal δ := by rw [hpow_eq]
        _ = _ := by
          rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
          congr 1
          ring
    have hreal : δ * (μ K).toReal.sqrt < η.toReal := by
      dsimp [δ]
      have hm : 0 ≤ (μ K).toReal.sqrt := Real.sqrt_nonneg _
      have hηr : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηfinite.ne
      have hden : 0 < 2 * ((μ K).toReal.sqrt + 1) := by positivity
      rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ hden).2
      nlinarith
    have hlt : ENNReal.ofReal (δ * (μ K).toReal.sqrt) < η :=
      (ENNReal.ofReal_lt_iff_lt_toReal (mul_nonneg hδ.le (Real.sqrt_nonneg _))
        hηfinite.ne).2 hreal
    exact lt_of_le_of_lt hnorm' hlt

private theorem weightedTests_limitMomentumContinuousOn {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (D : Set (Phase d))
    (hLip : LocallyLipschitzOn (Phase.q '' D) U)
    (K : Set (Phase d)) (hKD : K ⊆ D)
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseC2Test φ)
    (sign : GKEK.GibbsTestSign) :
    ∀ i j : Fin d,
      ContinuousOn (fun x => GKEK.phaseMomentumPartial
        (fun y => φ y * Real.exp (sign.exponent * ham U y / ε)) i x) K ∧
      ContinuousOn (fun x => GKEK.phaseMomentumPartial
        (GKEK.phaseMomentumPartial
          (fun y => φ y * Real.exp (sign.exponent * ham U y / ε)) i) j x) K := by
  classical
  let c : ℝ := sign.exponent / ε
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by norm_num)
  have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
    exact continuous_fst.comp (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  have hp : ContDiff ℝ ∞ (Phase.p : Phase d → Pos d) := by
    change ContDiff ℝ ∞ (fun x : Phase d => (WithLp.ofLp x).2)
    exact ((ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).toContinuousLinearMap).contDiff
  have hpcont : Continuous (Phase.p : Phase d → Pos d) := hp.continuous
  have hucont : ContinuousOn (fun x : Phase d => U x.q) K := by
    apply hLip.continuousOn.comp hqcont.continuousOn
    intro x hx
    exact ⟨x, hKD hx, rfl⟩
  have hkincont : ContinuousOn (fun x : Phase d => ‖x.p‖ ^ 2 / 2) K := by
    exact (continuous_norm.comp hpcont).pow 2 |>.div_const 2 |>.continuousOn
  have hhamcont : ContinuousOn (fun x : Phase d => ham U x) K := by
    change ContinuousOn (fun x => U x.q + ‖x.p‖ ^ 2 / 2) K
    exact hucont.add hkincont
  have hexpcont : ContinuousOn (fun x : Phase d =>
      Real.exp (sign.exponent * ham U x / ε)) K := by
    exact Real.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul hhamcont).div_const ε)
  intro i j
  let α : Phase d → ℝ := fun x =>
    GKEK.phaseMomentumPartial φ i x + φ x * (c * x.p i)
  let β : Phase d → ℝ := fun x =>
    GKEK.phaseMomentumPartial α j x + α x * (c * x.p j)
  have hpartial1 := weightedTests_phaseMomentumPartial_contDiff φ hφ i
  have hpi : ContDiff ℝ ∞ (fun x : Phase d => x.p i) := by
    change ContDiff ℝ ∞ (fun x : Phase d => (EuclideanSpace.proj i) x.p)
    exact (EuclideanSpace.proj i).contDiff.comp hp
  have hpj : ContDiff ℝ ∞ (fun x : Phase d => x.p j) := by
    change ContDiff ℝ ∞ (fun x : Phase d => (EuclideanSpace.proj j) x.p)
    exact (EuclideanSpace.proj j).contDiff.comp hp
  have hα1 : ContDiff ℝ 1 α := by
    dsimp [α, c]
    exact hpartial1.add (hφ1.mul ((hpi.const_smul (sign.exponent / ε)).of_le
      (by norm_num)))
  have hβcont : Continuous β := by
    have hpartial : Continuous (GKEK.phaseMomentumPartial α j) :=
      weightedTests_phaseMomentumPartial_continuous α hα1 j
    dsimp [β, c]
    exact hpartial.add (hα1.continuous.mul (continuous_const.mul hpj.continuous))
  have hfirst (x : Phase d) :
      GKEK.phaseMomentumPartial
        (fun y => φ y * Real.exp (sign.exponent * ham U y / ε)) i x =
        α x * Real.exp (sign.exponent * ham U x / ε) := by
    exact weightedTests_momentum_formula U ε sign φ hφ1 i x
  have hsecond (x : Phase d) :
      GKEK.phaseMomentumPartial
        (GKEK.phaseMomentumPartial
          (fun y => φ y * Real.exp (sign.exponent * ham U y / ε)) i) j x =
        β x * Real.exp (sign.exponent * ham U x / ε) := by
    have hEq : GKEK.phaseMomentumPartial
        (fun y => φ y * Real.exp (sign.exponent * ham U y / ε)) i =
        (fun y => α y * Real.exp (sign.exponent * ham U y / ε)) := by
      funext y
      exact hfirst y
    rw [hEq]
    exact weightedTests_momentum_formula U ε sign α hα1 j x
  constructor
  · have hαcont : Continuous α := hα1.continuous
    apply ContinuousOn.congr (hαcont.continuousOn.mul hexpcont)
    intro x hx
    exact hfirst x
  · apply ContinuousOn.congr (hβcont.continuousOn.mul hexpcont)
    intro x hx
    exact hsecond x

private theorem weightedTests_momentumLpConvergence {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (D : Set (Phase d)) (hD : IsOpen D)
    (hLip : LocallyLipschitzOn (Phase.q '' D) U) (K : Set (Phase d))
    (hK : IsCompact K) (hKD : K ⊆ D) (ϑ : Pos d → ℝ)
    (hϑ : ContDiff ℝ ∞ ϑ ∧ HasCompactSupport ϑ ∧ (∀ q, 0 ≤ ϑ q) ∧
      (∀ q, ϑ (-q) = ϑ q) ∧ tsupport ϑ ⊆ Metric.closedBall 0 1 ∧
      (∫ q, ϑ q ∂volume) = 1)
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseC2Test φ)
    (hφsupport : tsupport φ ⊆ D) (sign : GKEK.GibbsTestSign) :
    (∀ i : Fin d, ∀ η : ℝ≥0∞, 0 < η → ∃ N, ∀ n ≥ N,
      eLpNorm (fun x => GKEK.phaseMomentumPartial
        (GKEK.GibbsWeightedPhaseTest
          (smoothedPotential ϑ U ⟨n + 1, Nat.succ_pos n⟩) ε sign φ) i x -
        GKEK.phaseMomentumPartial
          (fun y => φ y * Real.exp (sign.exponent * ham U y / ε)) i x)
        2 (volume.restrict K) < η) ∧
    (∀ i j : Fin d, ∀ η : ℝ≥0∞, 0 < η → ∃ N, ∀ n ≥ N,
      eLpNorm (fun x => GKEK.phaseMomentumPartial
        (GKEK.phaseMomentumPartial
          (GKEK.GibbsWeightedPhaseTest
            (smoothedPotential ϑ U ⟨n + 1, Nat.succ_pos n⟩) ε sign φ) i) j x -
        GKEK.phaseMomentumPartial (GKEK.phaseMomentumPartial
          (fun y => φ y * Real.exp (sign.exponent * ham U y / ε)) i) j x)
        2 (volume.restrict K) < η) := by
  classical
  obtain ⟨Nreg, hreg⟩ := weightedTestsEventualC2 U ε hε D hD hLip ϑ hϑ φ hφ hφsupport sign
  have hreg_eventually : ∀ᶠ n : ℕ in atTop,
      Nreg ≤ n ∧ ContDiff ℝ 2 (GKEK.GibbsWeightedPhaseTest
        (smoothedPotential ϑ U ⟨n + 1, Nat.succ_pos n⟩) ε sign φ) := by
    filter_upwards [eventually_atTop.2 ⟨Nreg, fun n hn => hn⟩] with n hn
    exact ⟨hn, (hreg n hn).1⟩
  have hfirstContAll : ∀ i : Fin d, ∀ᶠ n : ℕ in atTop, ContinuousOn
      (fun x => GKEK.phaseMomentumPartial
        (GKEK.GibbsWeightedPhaseTest
          (smoothedPotential ϑ U ⟨n + 1, Nat.succ_pos n⟩) ε sign φ) i x) K := by
    intro i
    filter_upwards [hreg_eventually] with n hn
    rcases hn with ⟨hnle, hn⟩
    have hnTest : GKEK.IsPhaseC2Test
        (GKEK.GibbsWeightedPhaseTest
          (smoothedPotential ϑ U ⟨n + 1, Nat.succ_pos n⟩) ε sign φ) :=
      ⟨hn, (hreg n hnle).2.1⟩
    exact (weightedTests_phaseMomentumPartial_contDiff _ hnTest i).continuous.continuousOn
  have hsecondCont : ∀ i j : Fin d, ∀ᶠ n : ℕ in atTop, ContinuousOn
      (fun x => GKEK.phaseMomentumPartial
        (GKEK.phaseMomentumPartial
          (GKEK.GibbsWeightedPhaseTest
            (smoothedPotential ϑ U ⟨n + 1, Nat.succ_pos n⟩) ε sign φ) i) j x) K := by
    intro i j
    filter_upwards [hreg_eventually] with n hn
    rcases hn with ⟨hnle, hn⟩
    have hnTest : GKEK.IsPhaseC2Test
        (GKEK.GibbsWeightedPhaseTest
          (smoothedPotential ϑ U ⟨n + 1, Nat.succ_pos n⟩) ε sign φ) :=
      ⟨hn, (hreg n hnle).2.1⟩
    have hfirst := weightedTests_phaseMomentumPartial_contDiff
      (GKEK.GibbsWeightedPhaseTest
        (smoothedPotential ϑ U ⟨n + 1, Nat.succ_pos n⟩) ε sign φ) hnTest i
    exact (weightedTests_phaseMomentumPartial_continuous _ hfirst j).continuousOn
  have hlimitCont := weightedTests_limitMomentumContinuousOn U ε D hLip K hKD φ hφ sign
  constructor
  · intro i η hη
    exact weightedTests_uniformOn_compact_eLpNorm hK volume
      (fun n x => GKEK.phaseMomentumPartial
        (GKEK.GibbsWeightedPhaseTest
          (smoothedPotential ϑ U ⟨n + 1, Nat.succ_pos n⟩) ε sign φ) i x)
      (fun x => GKEK.phaseMomentumPartial
        (fun y => φ y * Real.exp (sign.exponent * ham U y / ε)) i x)
      (hfirstContAll i) (hlimitCont i i).1
      (weightedTests_firstMomentumUniformConvergence U ε D hD hLip ϑ hϑ φ hφ hφsupport sign i)
      η hη
  · intro i j η hη
    exact weightedTests_uniformOn_compact_eLpNorm hK volume
      (fun n x => GKEK.phaseMomentumPartial
        (GKEK.phaseMomentumPartial
          (GKEK.GibbsWeightedPhaseTest
            (smoothedPotential ϑ U ⟨n + 1, Nat.succ_pos n⟩) ε sign φ) i) j x)
      (fun x => GKEK.phaseMomentumPartial
        (GKEK.phaseMomentumPartial
          (fun y => φ y * Real.exp (sign.exponent * ham U y / ε)) i) j x)
      (hsecondCont i j) (hlimitCont i j).2
      (weightedTests_secondMomentumUniformConvergence U ε D hD hLip ϑ hϑ φ hφ hφsupport sign i j)
      η hη

private theorem weightedTests_positionGrad_bound {d : ℕ} (W : Pos d → ℝ)
    (ε : ℝ) (sign : GKEK.GibbsTestSign) (φ : Phase d → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hW : ContDiff ℝ 1 W) (x : Phase d) (L : ℝ)
    (hL : ‖gradient W x.q‖ ≤ L) :
    ‖GKEK.gradQ (fun z => GKEK.GibbsWeightedTest W ε sign
      (fun z => φ z.2) z) (0, x)‖ ≤
      |Real.exp (sign.exponent * ham W x / ε)| *
        (‖GKEK.gradQ (fun z => φ z.2) (0, x)‖ +
          |(sign.exponent / ε) * φ x| * L) := by
  let f : Pos d → ℝ := fun q => φ (Phase.mk q x.p)
  let g : Pos d → ℝ := fun q =>
    Real.exp (sign.exponent * (W q + ‖x.p‖ ^ 2 / 2) / ε)
  have hmk : ContDiff ℝ 1 (fun q : Pos d => Phase.mk q x.p) := by
    change ContDiff ℝ 1
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm ∘
        fun q : Pos d => (q, x.p))
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm.contDiff).comp
      (contDiff_id.prodMk contDiff_const)
  have hf : DifferentiableAt ℝ f x.q := by
    dsimp [f]
    exact (hφ.differentiable (by norm_num)).differentiableAt.comp x.q
      (hmk.differentiable (by norm_num)).differentiableAt
  have hWq : HasFDerivAt W (fderiv ℝ W x.q) x.q :=
    (hW.differentiable (by norm_num) x.q).hasFDerivAt
  have harg : HasFDerivAt
      (fun q : Pos d => sign.exponent * (W q + ‖x.p‖ ^ 2 / 2) / ε)
      ((sign.exponent / ε) • fderiv ℝ W x.q) x.q := by
    convert (hWq.add_const (‖x.p‖ ^ 2 / 2)).const_mul (sign.exponent / ε) using 1
    · ext q
      simp [div_eq_mul_inv]
      ring
  have hg' := harg.exp
  have hg : DifferentiableAt ℝ g x.q := hg'.differentiableAt
  have hprod := fderiv_fun_mul hf hg
  have hval : f x.q = φ x := by
    dsimp [f]
    have hx : Phase.mk x.q x.p = x := by
      change WithLp.toLp 2 (WithLp.ofLp x) = x
      exact WithLp.toLp_ofLp (p := 2) x
    exact congrArg φ hx
  have hgval : g x.q = Real.exp (sign.exponent * ham W x / ε) := by
    dsimp [g]
    rw [ham]
  have hgradf : gradient f x.q = GKEK.gradQ (fun z => φ z.2) (0, x) := rfl
  have hF : (fun q : Pos d => GKEK.GibbsWeightedTest W ε sign
      (fun z => φ z.2) (0, Phase.mk q x.p)) = (fun q => f q * g q) := by
    funext q
    simp [f, g, GKEK.GibbsWeightedTest, ham, Phase.mk, Phase.q, Phase.p]
  change ‖gradient (fun q : Pos d => GKEK.GibbsWeightedTest W ε sign
      (fun z => φ z.2) (0, Phase.mk q x.p)) x.q‖ ≤ _
  rw [hF, TauCeti.norm_gradient_eq_norm_fderiv, hprod, hg'.fderiv]
  have hfdF : ‖fderiv ℝ f x.q‖ =
      ‖GKEK.gradQ (fun z => φ z.2) (0, x)‖ := by
    rw [← TauCeti.norm_gradient_eq_norm_fderiv f x.q, hgradf]
  have hfdW : ‖fderiv ℝ W x.q‖ ≤ L := by
    rw [← TauCeti.norm_gradient_eq_norm_fderiv]
    exact hL
  calc
    ‖f x.q • (Real.exp (sign.exponent * ham W x / ε) •
          (sign.exponent / ε) • fderiv ℝ W x.q) +
        g x.q • fderiv ℝ f x.q‖ ≤
        |Real.exp (sign.exponent * ham W x / ε)| *
          (‖GKEK.gradQ (fun z => φ z.2) (0, x)‖ +
            |(sign.exponent / ε) * φ x| * L) := by
      have htermW : ‖f x.q • (Real.exp (sign.exponent * ham W x / ε) •
          (sign.exponent / ε) • fderiv ℝ W x.q)‖ ≤
          |Real.exp (sign.exponent * ham W x / ε)| *
            (|(sign.exponent / ε) * φ x| * L) := by
        rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, hval]
        calc
          |φ x| * (|Real.exp (sign.exponent * ham W x / ε)| *
              (|sign.exponent / ε| * ‖fderiv ℝ W x.q‖)) ≤
              |φ x| * (|Real.exp (sign.exponent * ham W x / ε)| *
                (|sign.exponent / ε| * L)) := by
                  gcongr
          _ =
              |Real.exp (sign.exponent * ham W x / ε)| *
                (|(sign.exponent / ε) * φ x| * L) := by
                  rw [abs_mul]
                  ring
      have htermF : ‖g x.q • fderiv ℝ f x.q‖ =
          |Real.exp (sign.exponent * ham W x / ε)| *
            ‖GKEK.gradQ (fun z => φ z.2) (0, x)‖ := by
        rw [norm_smul, Real.norm_eq_abs, hgval, abs_of_pos (Real.exp_pos _), hfdF]
      calc
        _ ≤ ‖f x.q • (Real.exp (sign.exponent * ham W x / ε) •
              (sign.exponent / ε) • fderiv ℝ W x.q)‖ +
            ‖g x.q • fderiv ℝ f x.q‖ := norm_add_le _ _
        _ ≤ |Real.exp (sign.exponent * ham W x / ε)| *
              (|(sign.exponent / ε) * φ x| * L) +
            |Real.exp (sign.exponent * ham W x / ε)| *
              ‖GKEK.gradQ (fun z => φ z.2) (0, x)‖ := add_le_add htermW htermF.le
        _ = _ := by ring

private def weightedTestsPositionDirection {d : ℕ} (i : Fin d) : Phase d :=
  Phase.mk (EuclideanSpace.single i 1) 0

private theorem weightedTests_positionGrad_coord_eq_fderiv {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ 1 φ) (i : Fin d) (x : Phase d) :
    GKEK.gradQ (fun z => φ z.2) (0, x) i =
      fderiv ℝ φ x (weightedTestsPositionDirection i) := by
  let e : Pos d := EuclideanSpace.single i 1
  let qslice : Pos d → ℝ := fun q => φ (Phase.mk q x.p)
  have hslice : ContDiff ℝ 1 qslice := by
    let L : Pos d →ₗ[ℝ] Phase d :=
      (WithLp.linearEquiv 2 ℝ (Pos d × Pos d)).symm.toLinearMap.comp
        (LinearMap.inl ℝ (Pos d) (Pos d))
    let f : Pos d → Phase d := fun q => Phase.mk q x.p
    have hmap (q : Pos d) : f q = L q + f 0 := by
      change WithLp.toLp 2 (q, x.p) =
        WithLp.toLp 2 (q, 0) + WithLp.toLp 2 (0, x.p)
      rw [← WithLp.toLp_add]
      congr 1
      ext <;> simp
    let A : Pos d →ᵃ[ℝ] Phase d := AffineMap.mk' f L 0 (by
      intro q
      simpa using hmap q)
    have hAc : ContDiff ℝ 1 (A : Pos d → Phase d) :=
      (⟨A, A.continuous_of_finiteDimensional⟩ : Pos d →ᴬ[ℝ] Phase d).contDiff
    simpa [Function.comp_def, A, f, qslice] using hφ.comp hAc
  have hsliceDiff : DifferentiableAt ℝ qslice x.q :=
    (hslice.differentiable (by norm_num)).differentiableAt
  have hφDiff : DifferentiableAt ℝ φ x :=
    (hφ.differentiable (by norm_num)).differentiableAt
  have hcoord : HasDerivAt (fun t : ℝ => qslice (x.q + t • e))
      (fderiv ℝ qslice x.q e) 0 := by
    have hline : HasDerivAt (fun t : ℝ => x.q + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.q
    have hq0 : HasFDerivAt qslice (fderiv ℝ qslice x.q)
        (x.q + (0 : ℝ) • e) := by simpa using hsliceDiff.hasFDerivAt
    simpa [Function.comp_def] using hq0.comp_hasDerivAt 0 hline
  have hphaseLine : HasDerivAt
      (fun t : ℝ => φ (x + t • weightedTestsPositionDirection i))
      (fderiv ℝ φ x (weightedTestsPositionDirection i)) 0 :=
    hφDiff.hasFDerivAt.hasLineDerivAt (weightedTestsPositionDirection i)
  have hphaseCoord (t : ℝ) :
      Phase.mk (x.q + t • e) x.p = x + t • weightedTestsPositionDirection i := by
    apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
    apply Prod.ext <;>
      simp [weightedTestsPositionDirection, Phase.mk, Phase.q, Phase.p,
        WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hfun : (fun t : ℝ => qslice (x.q + t • e)) =
      (fun t => φ (x + t • weightedTestsPositionDirection i)) := by
    funext t
    exact congrArg φ (hphaseCoord t)
  change gradient qslice x.q i = fderiv ℝ φ x (weightedTestsPositionDirection i)
  rw [show gradient qslice x.q i = fderiv ℝ qslice x.q e by
    calc
      gradient qslice x.q i = inner ℝ (gradient qslice x.q) e := by
        rw [EuclideanSpace.inner_single_right]
        simp
      _ = fderiv ℝ qslice x.q e := inner_gradient_left]
  calc
    fderiv ℝ qslice x.q e = deriv (fun t : ℝ => qslice (x.q + t • e)) 0 :=
      hcoord.deriv.symm
    _ = deriv (fun t : ℝ => φ (x + t • weightedTestsPositionDirection i)) 0 := by
      rw [hfun]
    _ = fderiv ℝ φ x (weightedTestsPositionDirection i) := hphaseLine.deriv

private theorem weightedTests_positionGrad_continuous {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ 2 φ) :
    Continuous (fun x => GKEK.gradQ (fun z => φ z.2) (0, x)) := by
  have hF : ContDiff ℝ 0 (fun y : Phase d × Phase d => fderiv ℝ φ y.1 y.2) :=
    hφ.contDiff_fderiv_apply (m := 0) (by norm_num)
  have hc (i : Fin d) : Continuous (fun x : Phase d =>
      GKEK.gradQ (fun z => φ z.2) (0, x) i) := by
    have hEq : (fun x : Phase d => GKEK.gradQ
        (fun z => φ z.2) (0, x) i) =
        fun x => fderiv ℝ φ x (weightedTestsPositionDirection i) := by
      funext x
      exact weightedTests_positionGrad_coord_eq_fderiv φ (hφ.of_le (by norm_num)) i x
    rw [hEq]
    have hmap : ContDiff ℝ 0 (fun x : Phase d =>
        (x, weightedTestsPositionDirection i)) := by fun_prop
    have hright : ContDiff ℝ 0 (fun x : Phase d =>
        fderiv ℝ φ x (weightedTestsPositionDirection i)) := by
      simpa [Function.comp_def] using hF.comp hmap
    exact hright.continuous
  have hpi : Continuous (fun x : Phase d =>
      fun i : Fin d => GKEK.gradQ (fun z => φ z.2) (0, x) i) :=
    continuous_pi hc
  have hEq : (fun x : Phase d => GKEK.gradQ
      (fun z => φ z.2) (0, x)) =
      fun x => WithLp.toLp 2 (fun i : Fin d => GKEK.gradQ
        (fun z => φ z.2) (0, x) i) := by
    funext x
    apply WithLp.ofLp_injective
    rfl
  rw [hEq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp hpi

private theorem weightedTests_positionGrad_zero_of_not_mem_tsupport {d : ℕ}
    (Uj : Pos d → ℝ) (ε : ℝ) (sign : GKEK.GibbsTestSign)
    (φ : Phase d → ℝ) (x : Phase d) (hx : x ∉ tsupport φ) :
    GKEK.gradQ (fun z => GKEK.GibbsWeightedPhaseTest Uj ε sign φ z.2)
      (0, x) = 0 := by
  let F : Pos d → ℝ := fun q =>
    GKEK.GibbsWeightedPhaseTest Uj ε sign φ (Phase.mk q x.p)
  have hcont : Continuous (fun q : Pos d => Phase.mk q x.p) := by
    change Continuous (fun q : Pos d => WithLp.toLp 2 (q, x.p))
    exact Continuous.comp
      (WithLp.prod_continuous_toLp (p := 2) (α := Pos d) (β := Pos d))
      (continuous_id.prodMk continuous_const)
  have hSclosed : IsClosed (tsupport φ) := by
    exact isClosed_closure
  have hpre : (fun q : Pos d => Phase.mk q x.p) ⁻¹' (tsupport φ)ᶜ ∈ 𝓝 x.q :=
    hcont.continuousAt.preimage_mem_nhds
      (hSclosed.isOpen_compl.mem_nhds hx)
  have hFzero : F =ᶠ[𝓝 x.q] fun _ => 0 := by
    filter_upwards [hpre] with q hq
    simp [F, GKEK.GibbsWeightedPhaseTest,
      image_eq_zero_of_notMem_tsupport hq]
  have hderiv : fderiv ℝ F x.q = 0 := by
    rw [hFzero.fderiv_eq]
    simp
  change gradient F x.q = 0
  change (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ F x.q) = 0
  rw [hderiv]
  simp

/-- The position gradients of the approximating weighted tests are uniformly bounded on a compact
set in item (item:weighted-tests-convergence). -/
theorem weightedTestsPositionGradientBound {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (_hε : 0 < ε)
    (D : Set (Phase d)) (hD : IsOpen D) (K : Set (Phase d))
    (hLip : LocallyLipschitzOn (Phase.q '' D) U)
    (ϑ : Pos d → ℝ)
    (hϑ : ContDiff ℝ ∞ ϑ ∧ HasCompactSupport ϑ ∧ (∀ q, 0 ≤ ϑ q) ∧
      (∀ q, ϑ (-q) = ϑ q) ∧ tsupport ϑ ⊆ Metric.closedBall 0 1 ∧
      (∫ q, ϑ q ∂volume) = 1)
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseC2Test φ)
    (hφsupport : tsupport φ ⊆ D) (sign : GKEK.GibbsTestSign) :
    let Uj : ℕ → Pos d → ℝ := fun j => smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
    let vj : ℕ → Phase d → ℝ := fun j x => GKEK.GibbsWeightedPhaseTest (Uj j) ε sign φ x
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≥ N, ∀ x, x ∈ K →
      ‖GKEK.gradQ (fun z => (vj j) z.2) (0, x)‖ ≤ C := by
  classical
  dsimp
  let S : Set (Phase d) := tsupport φ
  let Kq : Set (Pos d) := Phase.q '' S
  let Uj : ℕ → Pos d → ℝ := fun j => smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
  let vj : ℕ → Phase d → ℝ := fun j x =>
    GKEK.GibbsWeightedPhaseTest (Uj j) ε sign φ x
  let c : ℝ := sign.exponent / ε
  have hScompact : IsCompact S := hφ.2
  have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
    exact continuous_fst.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  have hKqcompact : IsCompact Kq := hScompact.image hqcont
  have hKqD : Kq ⊆ Phase.q '' D := by
    rintro q ⟨x, hx, rfl⟩
    exact ⟨x, hφsupport hx, rfl⟩
  obtain ⟨δ, hδ, N₀, W, L, hW, hpot, hgradW⟩ :=
    weightedTestsLocalSmoothPotential U D hD hLip Kq hKqcompact hKqD ϑ hϑ
  have hUcont : ContinuousOn U Kq := hLip.continuousOn.mono hKqD
  obtain ⟨BU₀, hBU₀⟩ := hKqcompact.exists_bound_of_continuousOn hUcont
  have hUuniform := weightedTestsSmoothedPotential_uniformOn
    U D hD hLip Kq hKqcompact hKqD ϑ
    ⟨hϑ.1, hϑ.2.1, hϑ.2.2.1, hϑ.2.2.2.1, hϑ.2.2.2.2.2⟩
  have hUevent : ∀ᶠ j : ℕ in atTop, ∀ q ∈ Kq, |Uj j q - U q| ≤ 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hUuniform 1 (by norm_num)] with j hj
    intro q hq
    have hh := hj q hq
    simpa [dist_eq_norm, Real.norm_eq_abs, abs_sub_comm, Uj] using hh.le
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 hUevent
  have hpcont : Continuous (Phase.p : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).2)
    exact continuous_snd.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  have hkinCont : ContinuousOn (fun x : Phase d => ‖x.p‖ ^ 2 / 2) S :=
    ((continuous_norm.comp hpcont).pow 2).div_const 2 |>.continuousOn
  obtain ⟨Bkin₀, hBkin₀⟩ := hScompact.exists_bound_of_continuousOn hkinCont
  obtain ⟨Bφ₀, hBφ₀⟩ := hScompact.exists_bound_of_continuousOn
    hφ.1.continuous.continuousOn
  obtain ⟨Bg₀, hBg₀⟩ := hScompact.exists_bound_of_continuousOn
    (weightedTests_positionGrad_continuous φ hφ.1).continuousOn
  let BU : ℝ := max 1 BU₀
  let Bkin : ℝ := max 1 Bkin₀
  let Bφ : ℝ := max 1 Bφ₀
  let Bg : ℝ := max 1 Bg₀
  have hBU : 0 ≤ BU := by dsimp [BU]; positivity
  have hBkin : 0 ≤ Bkin := by dsimp [Bkin]; positivity
  have hBφ : 0 ≤ Bφ := by dsimp [Bφ]; positivity
  have hBg : 0 ≤ Bg := by dsimp [Bg]; positivity
  have hφbound : ∀ x ∈ S, |φ x| ≤ Bφ := by
    intro x hx
    have hh := hBφ₀ x hx
    dsimp [Bφ]
    simpa [Real.norm_eq_abs] using le_trans hh (le_max_right 1 Bφ₀)
  have hgbound : ∀ x ∈ S,
      ‖GKEK.gradQ (fun z => φ z.2) (0, x)‖ ≤ Bg := by
    intro x hx
    have hh := hBg₀ x hx
    dsimp [Bg]
    exact le_trans hh (le_max_right 1 Bg₀)
  have hkinbound : ∀ x ∈ S, ‖x.p‖ ^ 2 / 2 ≤ Bkin := by
    intro x hx
    have hh := hBkin₀ x hx
    have hh' : |‖x.p‖ ^ 2 / 2| ≤ Bkin₀ := by
      rw [Real.norm_eq_abs] at hh
      exact hh
    dsimp [Bkin]
    rw [abs_of_nonneg (by positivity)] at hh'
    exact le_trans hh' (le_max_right 1 Bkin₀)
  have hN : ∀ j ≥ max N₀ N₁, ∀ x, x ∈ K →
      ‖GKEK.gradQ (fun z => (vj j) z.2) (0, x)‖ ≤
        Real.exp (|c| * (BU + 1 + Bkin)) * (Bg + |c| * Bφ * L) := by
    intro j hj x hxK
    by_cases hxS : x ∈ S
    · have hxq : x.q ∈ Kq := ⟨x, hxS, rfl⟩
      have hpotj : ∀ q ∈ Metric.thickening (δ / 2) Kq, Uj j q = W j q :=
        hpot j (le_trans (le_max_left _ _) hj)
      let F : Pos d → ℝ := fun q => vj j (Phase.mk q x.p)
      let FW : Pos d → ℝ := fun q =>
        GKEK.GibbsWeightedPhaseTest (W j) ε sign φ (Phase.mk q x.p)
      have hball : Metric.ball x.q (δ / 4) ∈ 𝓝 x.q :=
        Metric.ball_mem_nhds _ (by positivity)
      have hlocal : F =ᶠ[𝓝 x.q] FW := by
        filter_upwards [hball] with q hq
        have hdist : edist q x.q < ENNReal.ofReal (δ / 2) := by
          rw [edist_dist]
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
            (lt_of_lt_of_le hq (by linarith))
        have hqthick : q ∈ Metric.thickening (δ / 2) Kq :=
          (Metric.mem_thickening_iff_exists_edist_lt Kq q).2 ⟨x.q, hxq, hdist⟩
        have hpotq := hpotj q hqthick
        change GKEK.GibbsWeightedPhaseTest (Uj j) ε sign φ (Phase.mk q x.p) =
          GKEK.GibbsWeightedPhaseTest (W j) ε sign φ (Phase.mk q x.p)
        have hhamq : ham (Uj j) (Phase.mk q x.p) = ham (W j) (Phase.mk q x.p) := by
          change Uj j q + ‖x.p‖ ^ 2 / 2 = W j q + ‖x.p‖ ^ 2 / 2
          rw [hpotq]
        rw [GKEK.GibbsWeightedPhaseTest, GKEK.GibbsWeightedPhaseTest, hhamq]
      have hgradEq : gradient F x.q = gradient FW x.q := by
        change (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ F x.q) =
          (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ FW x.q)
        rw [hlocal.fderiv_eq]
      have hWbound := weightedTests_positionGrad_bound (W j) ε sign φ
        (hφ.1.of_le (by norm_num)) ((hW j).of_le (by norm_num)) x (L : ℝ)
        (hgradW j x.q)
      have hUj_bound : |Uj j x.q| ≤ BU + 1 := by
        have hu := hN₁ j (le_trans (le_max_right _ _) hj) x.q hxq
        have hU := hBU₀ x.q hxq
        have hnorm : ‖Uj j x.q‖ ≤ ‖U x.q‖ + ‖Uj j x.q - U x.q‖ := by
          have heq : Uj j x.q = U x.q + (Uj j x.q - U x.q) := by ring
          calc
            ‖Uj j x.q‖ = ‖U x.q + (Uj j x.q - U x.q)‖ := congrArg norm heq
            _ ≤ ‖U x.q‖ + ‖Uj j x.q - U x.q‖ := norm_add_le _ _
        have hnorm' : ‖Uj j x.q‖ ≤ BU + 1 := by
          calc
            ‖Uj j x.q‖ ≤ ‖U x.q‖ + ‖Uj j x.q - U x.q‖ := hnorm
            _ ≤ BU + 1 := by
              have hU' : ‖U x.q‖ ≤ BU := le_trans hU (le_max_right 1 BU₀)
              have hd' : ‖Uj j x.q - U x.q‖ ≤ 1 := by
                simpa [Real.norm_eq_abs] using hu
              linarith
        simpa [Real.norm_eq_abs] using hnorm'
      have hxqThick : x.q ∈ Metric.thickening (δ / 2) Kq := by
        apply (Metric.mem_thickening_iff_exists_edist_lt Kq x.q).2
        exact ⟨x.q, hxq, by simp [hδ]⟩
      have hpotx := hpotj x.q hxqThick
      have hhamW : ham (W j) x = ham (Uj j) x := by
        simp [ham, hpotx]
      have hham : |ham (Uj j) x| ≤ BU + 1 + Bkin := by
        rw [ham]
        calc
          |Uj j x.q + ‖x.p‖ ^ 2 / 2| ≤
              |Uj j x.q| + |‖x.p‖ ^ 2 / 2| := abs_add_le _ _
          _ ≤ BU + 1 + Bkin := by
            have hk := hkinbound x hxS
            have hkabs : |‖x.p‖ ^ 2 / 2| = ‖x.p‖ ^ 2 / 2 := abs_of_nonneg (by positivity)
            rw [hkabs]
            linarith
      have hexp : |Real.exp (sign.exponent * ham (Uj j) x / ε)| ≤
          Real.exp (|c| * (BU + 1 + Bkin)) := by
        rw [abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        have harg : sign.exponent * ham (Uj j) x / ε = c * ham (Uj j) x := by
          dsimp [c]
          ring
        rw [harg]
        have : c * ham (Uj j) x ≤ |c| * |ham (Uj j) x| := by
          exact le_abs_self (c * ham (Uj j) x) |>.trans_eq (by rw [abs_mul])
        exact this.trans (mul_le_mul_of_nonneg_left hham (abs_nonneg c))
      have hfactor :
          ‖GKEK.gradQ (fun z => (vj j) z.2) (0, x)‖ =
            ‖gradient F x.q‖ := rfl
      have hlocalW : ‖gradient FW x.q‖ =
          ‖GKEK.gradQ (fun z => GKEK.GibbsWeightedTest (W j) ε sign
            (fun y => φ y.2) z)
            (0, x)‖ := rfl
      have hfactorTerm :
          ‖GKEK.gradQ (fun z => φ z.2) (0, x)‖ + |c * φ x| * (L : ℝ) ≤
            Bg + |c| * Bφ * (L : ℝ) := by
        have hcφ : |c * φ x| ≤ |c| * Bφ := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hφbound x hxS) (abs_nonneg c)
        calc
          _ ≤ Bg + (|c| * Bφ) * (L : ℝ) := by
            apply add_le_add
            · exact hgbound x hxS
            · exact mul_le_mul_of_nonneg_right hcφ (NNReal.coe_nonneg L)
          _ = _ := by ring
      have hexpW : |Real.exp (sign.exponent * ham (W j) x / ε)| ≤
          Real.exp (|c| * (BU + 1 + Bkin)) := by
        rw [hhamW]
        exact hexp
      have hfactorNonneg : 0 ≤
          ‖GKEK.gradQ (fun z => φ z.2) (0, x)‖ + |c * φ x| * (L : ℝ) := by
        positivity
      calc
        ‖GKEK.gradQ (fun z => (vj j) z.2) (0, x)‖ = ‖gradient F x.q‖ := hfactor
        _ = ‖gradient FW x.q‖ := congrArg norm hgradEq
        _ = ‖GKEK.gradQ (fun z =>
            GKEK.GibbsWeightedTest (W j) ε sign (fun y => φ y.2) z)
            (0, x)‖ := hlocalW
        _ ≤ |Real.exp (sign.exponent * ham (W j) x / ε)| *
            (‖GKEK.gradQ (fun z => φ z.2) (0, x)‖ +
              |c * φ x| * (L : ℝ)) := hWbound
        _ ≤ Real.exp (|c| * (BU + 1 + Bkin)) *
            (Bg + |c| * Bφ * (L : ℝ)) := by
          calc
            _ ≤ Real.exp (|c| * (BU + 1 + Bkin)) *
                (‖GKEK.gradQ (fun z => φ z.2) (0, x)‖ +
                  |c * φ x| * (L : ℝ)) :=
                    mul_le_mul_of_nonneg_right hexpW hfactorNonneg
            _ ≤ _ := mul_le_mul_of_nonneg_left hfactorTerm (le_of_lt (Real.exp_pos _))
    · have hzero := weightedTests_positionGrad_zero_of_not_mem_tsupport
        (Uj j) ε sign φ x hxS
      rw [hzero]
      simp only [norm_zero]
      positivity
  refine ⟨max N₀ N₁, Real.exp (|c| * (BU + 1 + Bkin)) *
    (Bg + |c| * Bφ * (L : ℝ)), ?_, ?_⟩
  · apply mul_nonneg (le_of_lt (Real.exp_pos _))
    positivity
  · intro j hj x hx
    exact hN j hj x hx

/-- The first and second momentum derivatives converge uniformly and in local `L²` for item
(item:weighted-tests-convergence). -/
theorem weightedTestsMomentumConvergence {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (D : Set (Phase d)) (hD : IsOpen D) (K : Set (Phase d)) (hK : IsCompact K)
    (hKD : K ⊆ D) (hLip : LocallyLipschitzOn (Phase.q '' D) U)
    (ϑ : Pos d → ℝ)
    (hϑ : ContDiff ℝ ∞ ϑ ∧ HasCompactSupport ϑ ∧ (∀ q, 0 ≤ ϑ q) ∧
      (∀ q, ϑ (-q) = ϑ q) ∧ tsupport ϑ ⊆ Metric.closedBall 0 1 ∧
      (∫ q, ϑ q ∂volume = 1))
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseC2Test φ)
    (hφsupport : tsupport φ ⊆ D) (sign : GKEK.GibbsTestSign) :
    let Uj : ℕ → Pos d → ℝ := fun j => smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
    let vj : ℕ → Phase d → ℝ := fun j x => GKEK.GibbsWeightedPhaseTest (Uj j) ε sign φ x
    let v : Phase d → ℝ := fun x => φ x * Real.exp (sign.exponent * ham U x / ε)
    (∀ i : Fin d, UniformlyConverges
      (fun j x => GKEK.phaseMomentumPartial (vj j) i x)
      (fun x => GKEK.phaseMomentumPartial v i x)) ∧
    (∀ i j : Fin d, UniformlyConverges
      (fun n x => GKEK.phaseMomentumPartial (GKEK.phaseMomentumPartial (vj n) i) j x)
      (fun x => GKEK.phaseMomentumPartial (GKEK.phaseMomentumPartial v i) j x)) ∧
    (∀ i : Fin d, ∀ η : ℝ≥0∞, 0 < η → ∃ N, ∀ j ≥ N,
      eLpNorm (fun x => GKEK.phaseMomentumPartial (vj j) i x -
        GKEK.phaseMomentumPartial v i x) 2 (volume.restrict K) < η) ∧
    (∀ i j : Fin d, ∀ η : ℝ≥0∞, 0 < η → ∃ N, ∀ n ≥ N,
      eLpNorm (fun x => GKEK.phaseMomentumPartial
        (GKEK.phaseMomentumPartial (vj n) i) j x -
        GKEK.phaseMomentumPartial (GKEK.phaseMomentumPartial v i) j x)
        2 (volume.restrict K) < η) := by
  dsimp
  have hfirst := weightedTests_firstMomentumUniformConvergence
    U ε D hD hLip ϑ hϑ φ hφ hφsupport sign
  have hsecond := weightedTests_secondMomentumUniformConvergence
    U ε D hD hLip ϑ hϑ φ hφ hφsupport sign
  have hlp := weightedTests_momentumLpConvergence
    U ε hε D hD hLip K hK hKD ϑ hϑ φ hφ hφsupport sign
  exact ⟨hfirst, hsecond, hlp.1, hlp.2⟩

/-- The regularity and function-level convergence clauses of item (item:weighted-tests-convergence).
-/
theorem weightedTestsConvergenceRegularity {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (D : Set (Phase d)) (hD : IsOpen D) (K : Set (Phase d)) (_hK : IsCompact K)
    (_hKD : K ⊆ D) (hLip : LocallyLipschitzOn (Phase.q '' D) U)
    (ϑ : Pos d → ℝ)
    (hϑ : ContDiff ℝ ∞ ϑ ∧ HasCompactSupport ϑ ∧ (∀ q, 0 ≤ ϑ q) ∧
      (∀ q, ϑ (-q) = ϑ q) ∧ tsupport ϑ ⊆ Metric.closedBall 0 1 ∧
      (∫ q, ϑ q ∂volume = 1))
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseC2Test φ)
    (hφsupport : tsupport φ ⊆ D) (sign : GKEK.GibbsTestSign) :
    let Uj : ℕ → Pos d → ℝ := fun j => smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
    let vj : ℕ → Phase d → ℝ := fun j x => GKEK.GibbsWeightedPhaseTest (Uj j) ε sign φ x
    let v : Phase d → ℝ := fun x => φ x * Real.exp (sign.exponent * ham U x / ε)
    ∃ N : ℕ,
      (∀ j ≥ N,
        ContDiff ℝ 2 (vj j) ∧ HasCompactSupport (vj j) ∧
          tsupport (vj j) ⊆ tsupport φ) ∧
      UniformlyConverges vj v := by
  dsimp
  obtain ⟨N, hN⟩ := weightedTestsEventualC2 U ε hε D hD hLip ϑ hϑ φ hφ hφsupport sign
  exact ⟨N, hN,
    weightedTestsUniformConvergence U ε hε D hD hLip ϑ hϑ φ hφ hφsupport sign⟩

/-- All clauses of item (item:weighted-tests-convergence) through the uniform position-gradient
bound hold together on one tail. -/
theorem weightedTestsConvergenceCore {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (D : Set (Phase d)) (hD : IsOpen D) (K : Set (Phase d)) (hK : IsCompact K)
    (hKD : K ⊆ D) (hLip : LocallyLipschitzOn (Phase.q '' D) U)
    (ϑ : Pos d → ℝ)
    (hϑ : ContDiff ℝ ∞ ϑ ∧ HasCompactSupport ϑ ∧ (∀ q, 0 ≤ ϑ q) ∧
      (∀ q, ϑ (-q) = ϑ q) ∧ tsupport ϑ ⊆ Metric.closedBall 0 1 ∧
      (∫ q, ϑ q ∂volume) = 1)
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseC2Test φ)
    (hφsupport : tsupport φ ⊆ D) (sign : GKEK.GibbsTestSign) :
    let Uj : ℕ → Pos d → ℝ := fun j => smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
    let vj : ℕ → Phase d → ℝ := fun j x => GKEK.GibbsWeightedPhaseTest (Uj j) ε sign φ x
    let v : Phase d → ℝ := fun x => φ x * Real.exp (sign.exponent * ham U x / ε)
    ∃ N : ℕ,
      (∀ j ≥ N, ContDiff ℝ 2 (vj j) ∧ HasCompactSupport (vj j) ∧
        tsupport (vj j) ⊆ tsupport φ) ∧
      UniformlyConverges vj v ∧
      (∀ i : Fin d, UniformlyConverges
        (fun j x => GKEK.phaseMomentumPartial (vj j) i x)
        (fun x => GKEK.phaseMomentumPartial v i x)) ∧
      (∀ i j : Fin d, UniformlyConverges
        (fun n x => GKEK.phaseMomentumPartial (GKEK.phaseMomentumPartial (vj n) i) j x)
        (fun x => GKEK.phaseMomentumPartial (GKEK.phaseMomentumPartial v i) j x)) ∧
      (∀ i : Fin d, ∀ η : ℝ≥0∞, 0 < η → ∃ N, ∀ j ≥ N,
        eLpNorm (fun x => GKEK.phaseMomentumPartial (vj j) i x -
          GKEK.phaseMomentumPartial v i x) 2 (volume.restrict K) < η) ∧
      (∀ i j : Fin d, ∀ η : ℝ≥0∞, 0 < η → ∃ N, ∀ n ≥ N,
        eLpNorm (fun x => GKEK.phaseMomentumPartial
          (GKEK.phaseMomentumPartial (vj n) i) j x -
          GKEK.phaseMomentumPartial (GKEK.phaseMomentumPartial v i) j x)
          2 (volume.restrict K) < η) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ j ≥ N, ∀ x, x ∈ K →
        ‖GKEK.gradQ (fun z => (vj j) z.2) (0, x)‖ ≤ C) := by
  dsimp
  obtain ⟨Nreg, hreg, hconv⟩ := weightedTestsConvergenceRegularity
    U ε hε D hD K hK hKD hLip ϑ hϑ φ hφ hφsupport sign
  obtain ⟨Ngrad, C, hC, hgrad⟩ := weightedTestsPositionGradientBound
    U ε hε D hD K hLip ϑ hϑ φ hφ hφsupport sign
  obtain ⟨hfirst, hsecond, hlpFirst, hlpSecond⟩ := weightedTestsMomentumConvergence
    U ε hε D hD K hK hKD hLip ϑ hϑ φ hφ hφsupport sign
  let N := max Nreg Ngrad
  refine ⟨N, ?_, hconv, hfirst, hsecond, hlpFirst, hlpSecond, ⟨C, hC, ?_⟩⟩
  · intro j hj
    exact hreg j (le_trans (le_max_left _ _) hj)
  · intro j hj x hx
    exact hgrad j (le_trans (le_max_right _ _) hj) x hx

private theorem weightedTestsConvergencePositionLimit {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (D : Set (Phase d)) (hD : IsOpen D) (K : Set (Phase d))
    (hLip : LocallyLipschitzOn (Phase.q '' D) U)
    (ϑ : Pos d → ℝ)
    (hϑ : ContDiff ℝ ∞ ϑ ∧ HasCompactSupport ϑ ∧ (∀ q, 0 ≤ ϑ q) ∧
      (∀ q, ϑ (-q) = ϑ q) ∧ tsupport ϑ ⊆ Metric.closedBall 0 1 ∧
      (∫ q, ϑ q ∂volume = 1))
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseC2Test φ)
    (hφsupport : tsupport φ ⊆ D) (sign : GKEK.GibbsTestSign) :
    ∃ G : Phase d → Pos d,
      HasWeakPositionGradientOn D
        (fun x => φ x * Real.exp (sign.exponent * ham U x / ε)) G ∧
      ∀ r : ℝ≥0∞, 1 ≤ r → r < ⊤ →
        Tendsto
          (fun j : ℕ => eLpNorm
            (fun x => GKEK.gradQ
              (fun z => GKEK.GibbsWeightedPhaseTest
                (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) ε sign φ z.2)
              (0, x) - G x)
            r (volume.restrict K))
          atTop (𝓝 0) := by
  classical
  rcases hϑ with ⟨hϑsmooth, hϑcompact, hϑnonneg, hϑsymm, hϑsupport, hϑmass⟩
  let S : Set (Phase d) := tsupport φ
  let Q : Set (Pos d) := Phase.q '' S
  let Uj : ℕ → Pos d → ℝ := fun j =>
    smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
  let vj : ℕ → Phase d → ℝ := fun j x =>
    GKEK.GibbsWeightedPhaseTest (Uj j) ε sign φ x
  let v : Phase d → ℝ := fun x => φ x * Real.exp (sign.exponent * ham U x / ε)
  have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
    exact continuous_fst.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  have hScompact : IsCompact S := by
    change IsCompact (tsupport φ)
    exact hφ.2
  have hQcompact : IsCompact Q := by
    exact hScompact.image hqcont
  have hQsubset : Q ⊆ Phase.q '' D := by
    rintro q ⟨x, hx, rfl⟩
    exact ⟨x, hφsupport hx, rfl⟩
  obtain ⟨W, L, hWlip, _hWU, hsmoothedEq⟩ :=
    weightedTests_localizePotential U (Phase.q '' D) Q
      (weightedTestsConfigurationProjectionOpen D hD) hQcompact hQsubset hLip
      ϑ hϑsmooth.continuous hϑsupport
  let Wj : ℕ → Pos d → ℝ := fun j =>
    smoothedPotential ϑ W ⟨j + 1, Nat.succ_pos j⟩
  let wj : ℕ → Phase d → ℝ := fun j x =>
    GKEK.GibbsWeightedPhaseTest (Wj j) ε sign φ x
  have htestEq : ∀ᶠ j : ℕ in atTop, vj j = wj j := by
    filter_upwards [hsmoothedEq] with j hj
    funext x
    by_cases hx : x ∈ S
    · have hq : x.q ∈ Q := ⟨x, hx, rfl⟩
      have hpot : Uj j x.q = Wj j x.q := by
        simpa [Uj, Wj] using hj hq
      have hham : ham (Uj j) x = ham (Wj j) x := by
        simp [ham, hpot]
      change GKEK.GibbsWeightedPhaseTest (Uj j) ε sign φ x =
        GKEK.GibbsWeightedPhaseTest (Wj j) ε sign φ x
      rw [GKEK.GibbsWeightedPhaseTest, GKEK.GibbsWeightedPhaseTest, hham]
    · have hx' : x ∉ tsupport φ := by simpa [S] using hx
      have hφzero : φ x = 0 := image_eq_zero_of_notMem_tsupport hx'
      simp [vj, wj, GKEK.GibbsWeightedPhaseTest, hφzero]
  have hvalOriginal : UniformlyConverges vj v := by
    simpa [Uj, vj, v] using
      weightedTestsUniformConvergence U ε hε D hD hLip ϑ
        ⟨hϑsmooth, hϑcompact, hϑnonneg, hϑsymm, hϑsupport, hϑmass⟩
        φ hφ hφsupport sign
  have hval : UniformlyConverges wj v := by
    intro η hη
    filter_upwards [hvalOriginal η hη, htestEq] with j hj hEq x
    calc
      |wj j x - v x| = |vj j x - v x| := by rw [← congrFun hEq x]
      _ < η := hj x
  obtain ⟨Nreg, hreg⟩ := weightedTestsEventualC2 U ε hε D hD hLip ϑ
      ⟨hϑsmooth, hϑcompact, hϑnonneg, hϑsymm, hϑsupport, hϑmass⟩
      φ hφ hφsupport sign
  have hsmoothOriginal : ∀ᶠ j : ℕ in atTop, ContDiff ℝ 2 (vj j) :=
    Filter.eventually_atTop.2 ⟨Nreg, fun j hj => (hreg j hj).1⟩
  have hsmooth : ∀ᶠ j : ℕ in atTop, ContDiff ℝ 1 (wj j) := by
    filter_upwards [hsmoothOriginal, htestEq] with j hj hEq
    rw [← hEq]
    exact hj.of_le (by norm_num)
  have hWloc0 : LocallyLipschitzOn (Set.univ : Set (Pos d)) W :=
    hWlip.locallyLipschitz.locallyLipschitzOn
  have hqSurj : Phase.q '' (Set.univ : Set (Phase d)) = Set.univ := by
    ext q
    constructor
    · intro _
      simp
    · intro _
      exact ⟨Phase.mk q 0, Set.mem_univ _, by simp [Phase.q, Phase.mk]⟩
  have hWloc : LocallyLipschitzOn (Phase.q '' (Set.univ : Set (Phase d))) W := by
    simpa [hqSurj] using hWloc0
  have hQall : Q ⊆ Phase.q '' (Set.univ : Set (Phase d)) := by
    intro q _
    exact ⟨Phase.mk q 0, Set.mem_univ _, by simp [Phase.q, Phase.mk]⟩
  have hvalPotential : TendstoUniformlyOn Wj W atTop Q := by
    simpa [Wj] using weightedTestsSmoothedPotential_uniformOn W Set.univ isOpen_univ
      hWloc Q hQcompact hQall ϑ
      ⟨hϑsmooth, hϑcompact, hϑnonneg, hϑsymm, hϑmass⟩
  let η : ℕ → Pos d → ℝ := fun j y =>
    ((j : ℝ) + 1) ^ d * ϑ (((j : ℝ) + 1) • y)
  let a : ℕ → ℝ := fun j => ((j : ℝ) + 1)⁻¹
  have hkernel (j : ℕ) : ContDiff ℝ ∞ (η j) ∧ HasCompactSupport (η j) ∧
      (∀ y, 0 ≤ η j y) ∧ (∫ y, η j y ∂volume) = 1 ∧
        tsupport (η j) ⊆ Metric.closedBall 0 (a j) := by
    simpa [η, a] using weightedTestsConvergenceKernel ϑ
      ⟨hϑsmooth, hϑcompact, hϑnonneg, hϑsymm, hϑsupport, hϑmass⟩ j
  have hηsmooth : ∀ j, ContDiff ℝ ∞ (η j) := fun j => (hkernel j).1
  have hηnonneg : ∀ j y, 0 ≤ η j y := fun j => (hkernel j).2.2.1
  have hηmass : ∀ j, (∫ y, η j y ∂volume) = 1 := fun j => (hkernel j).2.2.2.1
  have hηsupport : ∀ j, tsupport (η j) ⊆ Metric.closedBall 0 (a j) :=
    fun j => (hkernel j).2.2.2.2
  have hapos : ∀ j, 0 < a j := by
    intro j
    dsimp [a]
    positivity
  have ha : Tendsto a atTop (𝓝 0) := by
    have hbase : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop := by
      exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    simpa [a, Function.comp_def] using tendsto_inv_atTop_zero.comp hbase
  have hgradBound (q : Pos d) : ‖gradient W q‖ ≤ (L : ℝ) := by
    calc
      ‖gradient W q‖ = ‖fderiv ℝ W q‖ := by
        rw [gradient]
        exact (InnerProductSpace.toDual ℝ (Pos d)).symm.norm_map _
      _ ≤ L := norm_fderiv_le_of_lipschitz ℝ hWlip
  have hgradPotential (j : ℕ) (q : Pos d) :
      gradient (Wj j) q = ∫ y, η j y • gradient W (q - y) ∂volume := by
    have hconv := hasGradientAt_lipschitzPotential_convolution W hWlip
      (η j) (hηsmooth j) (hkernel j).2.1 q
    have hfun : (fun x : Pos d => ∫ y, η j y * W (x - y) ∂volume) = Wj j := by
      funext x
      simpa [η, Wj] using weightedTestsSmoothedPotential_integral ϑ W j x
    have hgrad : HasGradientAt (Wj j)
        (∫ y, η j y • gradient W (q - y) ∂volume) q := by
      simpa only [hfun] using hconv
    have hderiv : fderiv ℝ (Wj j) q =
        (InnerProductSpace.toDual ℝ (Pos d))
          (∫ y, η j y • gradient W (q - y) ∂volume) :=
      hgrad.hasFDerivAt.fderiv
    calc
      gradient (Wj j) q = (InnerProductSpace.toDual ℝ (Pos d)).symm
          (fderiv ℝ (Wj j) q) := rfl
      _ = (InnerProductSpace.toDual ℝ (Pos d)).symm
          ((InnerProductSpace.toDual ℝ (Pos d))
            (∫ y, η j y • gradient W (q - y) ∂volume)) := by rw [hderiv]
      _ = ∫ y, η j y • gradient W (q - y) ∂volume := by simp
  have hgradLp : ∀ r : ℝ≥0∞, 1 ≤ r → r < ⊤ →
      Tendsto (fun j : ℕ => eLpNorm
        (fun x : Phase d => gradient (Wj j) x.q - gradient W x.q) r
        (volume.restrict S)) atTop (𝓝 0) := by
    intro r hr hrTop
    have hconv := configurationConvolution_tendsto_phase_eLpNorm
      S hScompact (gradient W) (TauCeti.measurable_gradient W) (L : ℝ) hgradBound
      η a hηsmooth hηnonneg hηmass hηsupport hapos ha r hr hrTop
    have heq : (fun j : ℕ => eLpNorm
        (fun x : Phase d => gradient (Wj j) x.q - gradient W x.q) r
        (volume.restrict S)) =ᶠ[atTop]
      (fun j : ℕ => eLpNorm
        (fun x : Phase d =>
          (∫ y, η j y • gradient W (x.q - y) ∂volume) - gradient W x.q)
        r (volume.restrict S)) := by
      filter_upwards [] with j
      congr 1
      funext x
      rw [hgradPotential]
    exact hconv.congr' heq.symm
  have hWjDiff : ∀ j q, DifferentiableAt ℝ (Wj j) q := by
    intro j q
    let A : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
    let ηj : Pos d → ℝ := fun y =>
      ((j : ℝ) + 1) ^ d * ϑ (((j : ℝ) + 1) • y)
    have hdata : ContDiff ℝ ∞ ηj ∧ HasCompactSupport ηj ∧
        (∀ y, 0 ≤ ηj y) ∧ (∫ y, ηj y ∂volume) = 1 ∧
          tsupport ηj ⊆ Metric.closedBall 0 (((j : ℝ) + 1)⁻¹) := by
      simpa [ηj] using weightedTestsConvergenceKernel ϑ
        ⟨hϑsmooth, hϑcompact, hϑnonneg, hϑsymm, hϑsupport, hϑmass⟩ j
    have hconvSmooth : ContDiff ℝ ∞ (ηj ⋆[A, volume] W) :=
      hdata.2.1.contDiff_convolution_left A hdata.1
        hWlip.continuous.locallyIntegrable
    have hEq : (fun q : Pos d => (ηj ⋆[A, volume] W) q) = Wj j := by
      funext q
      have hconv : (ηj ⋆[A, volume] W) q =
          ∫ y, ηj y * W (q - y) ∂volume := by
        simp [convolution_def, A, smul_eq_mul]
      calc
        (ηj ⋆[A, volume] W) q =
            ∫ y, ηj y * W (q - y) ∂volume := hconv
        _ = Wj j q := by
          simpa [ηj, Wj] using weightedTestsSmoothedPotential_integral ϑ W j q
    have hWjSmooth : ContDiff ℝ ∞ (Wj j) := by
      rw [← hEq]
      exact hconvSmooth
    exact (hWjSmooth.differentiable (by norm_num)).differentiableAt
  have hweighted : Integrable
      (fun x : Phase d => Real.exp (sign.exponent * ham W x / ε) •
        (GKEK.gradQ (fun z => φ z.2) (0, x) +
          ((sign.exponent / ε) * φ x) • gradient W x.q)) volume ∧
      ∀ r : ℝ≥0∞, 1 ≤ r → r < ⊤ →
        Tendsto (fun j : ℕ => eLpNorm
          (fun x => GKEK.gradQ (fun z => wj j z.2) (0, x) -
            (Real.exp (sign.exponent * ham W x / ε) •
              (GKEK.gradQ (fun z => φ z.2) (0, x) +
                ((sign.exponent / ε) * φ x) • gradient W x.q)))
          r volume) atTop (𝓝 0) := by
    simpa [Wj, wj] using gibbsWeightedPhaseTest_gradQ_tendsto_eLpNorm
      W hWlip Wj hWjDiff ε hε sign φ hφ hvalPotential hgradLp
  let G : Phase d → Pos d := fun x =>
    Real.exp (sign.exponent * ham W x / ε) •
      (GKEK.gradQ (fun z => φ z.2) (0, x) +
        ((sign.exponent / ε) * φ x) • gradient W x.q)
  have htestGradEq : ∀ᶠ j : ℕ in atTop,
      (fun x => GKEK.gradQ (fun z => wj j z.2) (0, x)) =
        (fun x => GKEK.gradQ (fun z => vj j z.2) (0, x)) := by
    filter_upwards [htestEq] with j hEq
    funext x
    have hslice : (fun z : ℝ × Phase d => wj j z.2) =
        (fun z : ℝ × Phase d => vj j z.2) := by
      funext z
      exact congrFun hEq.symm z.2
    rw [hslice]
  have hnormEq (r : ℝ≥0∞) :
      (fun j : ℕ => eLpNorm
        (fun x => GKEK.gradQ (fun z => wj j z.2) (0, x) - G x) r volume) =ᶠ[atTop]
      (fun j : ℕ => eLpNorm
        (fun x => GKEK.gradQ (fun z => vj j z.2) (0, x) - G x) r volume) := by
    filter_upwards [htestGradEq] with j hEq
    congr 1
    funext x
    rw [congrFun hEq x]
  have hglobalL1W : Tendsto
      (fun j : ℕ => eLpNorm
        (fun x => GKEK.gradQ (fun z => wj j z.2) (0, x) - G x)
        1 volume) atTop (𝓝 0) := by
    exact hweighted.2 1 (by norm_num) (by norm_num)
  have hsmoothFinal : ∀ᶠ j : ℕ in atTop, ContDiff ℝ 1 (wj j) := by
    filter_upwards [hsmoothOriginal, htestEq] with j hj hEq
    rw [← hEq]
    exact hj.of_le (by norm_num)
  have hvalWeak : UniformlyConverges wj v := hval
  have hweak : HasWeakPositionGradientOn D v G := by
    exact hasWeakPositionGradientOn_of_uniform_limit D wj v G
      (hweighted.1.locallyIntegrable) hsmoothFinal hvalWeak hglobalL1W
  refine ⟨G, hweak, ?_⟩
  intro r hr hrTop
  have hglobal : Tendsto
      (fun j : ℕ => eLpNorm
        (fun x => GKEK.gradQ (fun z => vj j z.2) (0, x) - G x) r volume)
      atTop (𝓝 0) := by
    exact (hweighted.2 r hr hrTop).congr' (hnormEq r)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hglobal
  · intro j
    positivity
  · intro j
    exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-- The complete approximation statement for item (item:weighted-tests-convergence), including one
weak position-gradient representative and convergence of the approximating position gradients in
every finite local `L^r` norm. -/
theorem weightedTestsConvergence {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (D : Set (Phase d)) (hD : IsOpen D) (K : Set (Phase d)) (hK : IsCompact K)
    (hKD : K ⊆ D) (hLip : LocallyLipschitzOn (Phase.q '' D) U)
    (ϑ : Pos d → ℝ)
    (hϑ : ContDiff ℝ ∞ ϑ ∧ HasCompactSupport ϑ ∧ (∀ q, 0 ≤ ϑ q) ∧
      (∀ q, ϑ (-q) = ϑ q) ∧ tsupport ϑ ⊆ Metric.closedBall 0 1 ∧
      (∫ q, ϑ q ∂volume = 1))
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseC2Test φ)
    (hφsupport : tsupport φ ⊆ D) (sign : GKEK.GibbsTestSign) :
    let Uj : ℕ → Pos d → ℝ := fun j =>
      smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
    let vj : ℕ → Phase d → ℝ := fun j x =>
      GKEK.GibbsWeightedPhaseTest (Uj j) ε sign φ x
    let v : Phase d → ℝ := fun x => φ x * Real.exp (sign.exponent * ham U x / ε)
    ∃ N : ℕ,
      (∀ j ≥ N,
        ContDiff ℝ 2 (vj j) ∧ HasCompactSupport (vj j) ∧
          tsupport (vj j) ⊆ tsupport φ) ∧
      UniformlyConverges vj v ∧
      (∀ i : Fin d,
        UniformlyConverges
          (fun j x => GKEK.phaseMomentumPartial (vj j) i x)
          (fun x => GKEK.phaseMomentumPartial v i x)) ∧
      (∀ i j : Fin d,
        UniformlyConverges
          (fun n x => GKEK.phaseMomentumPartial (GKEK.phaseMomentumPartial (vj n) i) j x)
          (fun x => GKEK.phaseMomentumPartial (GKEK.phaseMomentumPartial v i) j x)) ∧
      (∀ i : Fin d, ∀ η : ℝ≥0∞, 0 < η →
        ∃ N, ∀ j ≥ N,
          eLpNorm
            (fun x => GKEK.phaseMomentumPartial (vj j) i x -
              GKEK.phaseMomentumPartial v i x)
            2 (volume.restrict K) < η) ∧
      (∀ i j : Fin d, ∀ η : ℝ≥0∞, 0 < η →
        ∃ N, ∀ n ≥ N,
          eLpNorm
            (fun x => GKEK.phaseMomentumPartial
              (GKEK.phaseMomentumPartial (vj n) i) j x -
              GKEK.phaseMomentumPartial (GKEK.phaseMomentumPartial v i) j x)
            2 (volume.restrict K) < η) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ j ≥ N, ∀ x, x ∈ K →
        ‖GKEK.gradQ (fun z => (vj j) z.2) (0, x)‖ ≤ C) ∧
      (∃ G : Phase d → Pos d,
        HasWeakPositionGradientOn D v G ∧
        ∀ r : ℝ≥0∞, 1 ≤ r → r < ⊤ →
          Tendsto
            (fun j : ℕ => eLpNorm
              (fun x => GKEK.gradQ (fun z => (vj j) z.2) (0, x) - G x)
              r (volume.restrict K))
            atTop (𝓝 0)) := by
  dsimp
  obtain ⟨N, hreg, hconv, hfirst, hsecond, hLpFirst, hLpSecond, hbound⟩ :=
    weightedTestsConvergenceCore U ε hε D hD K hK hKD hLip ϑ hϑ φ hφ hφsupport sign
  obtain ⟨G, hweak, hposition⟩ :=
    weightedTestsConvergencePositionLimit U ε hε D hD K hLip ϑ hϑ φ hφ hφsupport sign
  exact ⟨N, hreg, hconv, hfirst, hsecond, hLpFirst, hLpSecond, hbound,
    ⟨G, hweak, hposition⟩⟩

end GKEK.Internal.Cauchy
