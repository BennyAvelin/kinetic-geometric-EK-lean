/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.KineticOperator
public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsConvergence
import TauCeti.Analysis.Calculus.Rademacher

/-!
# Smooth approximation of Hamiltonian cutoffs
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Convolution

namespace GKEK.Internal.Cauchy

private def kineticCutoffRescaledKernel {d : ℕ} (ϑ : Pos d → ℝ)
    (j : ℕ) (y : Pos d) : ℝ :=
  ((j : ℝ) + 1) ^ d * ϑ (((j : ℝ) + 1) • y)

private theorem kineticCutoffSmoothedPotential_smooth {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U) (ϑ : Pos d → ℝ)
    (hϑsmooth : ContDiff ℝ ∞ ϑ) (hϑcompact : HasCompactSupport ϑ)
    (hϑnonneg : ∀ q, 0 ≤ ϑ q) (hϑsymm : ∀ q, ϑ (-q) = ϑ q)
    (hϑmass : ∫ q, ϑ q ∂volume = 1) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hϑsupport : tsupport ϑ ⊆ Metric.closedBall 0 ρ) (j : ℕ) :
    ContDiff ℝ ∞ (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) := by
  let η : Pos d → ℝ := kineticCutoffRescaledKernel ϑ j
  let A : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hkernel := weightedTestsConvergenceKernelOfRadius ϑ ρ hρ
    ⟨hϑsmooth, hϑcompact, hϑnonneg, hϑsymm, hϑsupport, hϑmass⟩ j
  have hconv : ContDiff ℝ ∞ (η ⋆[A, volume] U) :=
    hkernel.2.1.contDiff_convolution_left A hkernel.1
      hLip.continuous.locallyIntegrable
  have hEq : (η ⋆[A, volume] U) =
      smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩ := by
    funext q
    simp [smoothedPotential, η, kineticCutoffRescaledKernel, A,
      convolution_def, smul_eq_mul, mul_assoc, mul_comm, mul_left_comm]
  simpa only [hEq] using hconv

private theorem kineticCutoffSmoothedPotential_nonneg {d : ℕ}
    (U : Pos d → ℝ) (hU0 : ∀ q, 0 ≤ U q) (ϑ : Pos d → ℝ)
    (hϑnonneg : ∀ q, 0 ≤ ϑ q) (j : ℕ) (q : Pos d) :
    0 ≤ smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩ q := by
  rw [smoothedPotential]
  exact integral_nonneg fun y =>
    mul_nonneg (mul_nonneg (hU0 (q - y)) (by positivity)) (hϑnonneg _)

private theorem kineticCutoffSmoothedPotentialLowerBound {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U)
    (c C : ℝ) (hc : 0 < c) (_hC : 0 ≤ C)
    (hconf : ∀ q, c * ‖q‖ ^ 2 - C ≤ U q) (ϑ : Pos d → ℝ)
    (hϑsmooth : ContDiff ℝ ∞ ϑ) (hϑcompact : HasCompactSupport ϑ)
    (hϑnonneg : ∀ q, 0 ≤ ϑ q) (hϑsymm : ∀ q, ϑ (-q) = ϑ q)
    (hϑmass : ∫ q, ϑ q ∂volume = 1)
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hϑsupport : tsupport ϑ ⊆ Metric.closedBall 0 ρ)
    (j : ℕ) (q : Pos d) :
    c / 2 * ‖q‖ ^ 2 - (C + c * ρ ^ 2) ≤
      smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩ q := by
  let η : Pos d → ℝ := kineticCutoffRescaledKernel ϑ j
  have hkernel := weightedTestsConvergenceKernelOfRadius ϑ ρ hρ
    ⟨hϑsmooth, hϑcompact, hϑnonneg, hϑsymm, hϑsupport, hϑmass⟩ j
  have hηcont : Continuous η := by
    change Continuous (fun y : Pos d =>
      ((j : ℝ) + 1) ^ d * ϑ (((j : ℝ) + 1) • y))
    fun_prop
  have hηcompact : HasCompactSupport η := hkernel.2.1
  have hηnonneg : ∀ y, 0 ≤ η y := hkernel.2.2.1
  have hηmass : (∫ y, η y ∂volume) = 1 := hkernel.2.2.2.1
  have hUcont : Continuous U := hLip.continuous
  have hint : Integrable (fun y : Pos d => η y * U (q - y)) volume :=
    (hηcont.mul (hUcont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      hηcompact.mul_right
  let b : ℝ := c / 2 * ‖q‖ ^ 2 - (C + c * ρ ^ 2)
  have hconstInt : Integrable (fun y : Pos d => η y * b) volume := by
    exact (hηcont.mul continuous_const).integrable_of_hasCompactSupport hηcompact.mul_right
  have hpoint : ∀ᵐ y ∂volume, η y * b ≤ η y * U (q - y) := by
    filter_upwards with y
    by_cases hy : η y = 0
    · simp [hy]
    · have hyts : y ∈ tsupport η := subset_tsupport η (Function.mem_support.mpr hy)
      have hybound : ‖y‖ ≤ ρ := by
        have := hkernel.2.2.2.2 hyts
        have hbase : 1 ≤ (j : ℝ) + 1 := by norm_num
        have hinv : ((j : ℝ) + 1)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).2 hbase
        have hrad : ρ * ((j : ℝ) + 1)⁻¹ ≤ ρ := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hinv hρ
        have hyRadius : ‖y‖ ≤ ρ * ((j : ℝ) + 1)⁻¹ := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using this
        exact hyRadius.trans hrad
      have htriangle : ‖q‖ ≤ ‖q - y‖ + ‖y‖ := by
        calc
          ‖q‖ = ‖(q - y) + y‖ := by congr 1; abel
          _ ≤ ‖q - y‖ + ‖y‖ := norm_add_le _ _
      have hsquare : ‖q - y‖ ^ 2 + ρ ^ 2 ≥ ‖q‖ ^ 2 / 2 := by
        have hsumq : ‖q‖ ^ 2 ≤ (‖q - y‖ + ‖y‖) ^ 2 := by
          have hprod := mul_nonneg (sub_nonneg.mpr htriangle)
            (add_nonneg (add_nonneg (norm_nonneg (q - y)) (norm_nonneg y))
              (norm_nonneg q))
          nlinarith [hprod]
        have hy2 : ‖y‖ ^ 2 ≤ ρ ^ 2 := by
          have hprod := mul_nonneg (sub_nonneg.mpr hybound)
            (add_nonneg (norm_nonneg y) hρ)
          nlinarith [hprod]
        have hsumSquares : (‖q - y‖ + ‖y‖) ^ 2 ≤
            2 * ‖q - y‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
          nlinarith [sq_nonneg (‖q - y‖ - ‖y‖)]
        nlinarith [hsumq, hsumSquares, hy2]
      have hUy : b ≤ U (q - y) := by
        dsimp [b]
        have hconfy := hconf (q - y)
        have hscale := mul_nonneg hc.le (sub_nonneg.mpr hsquare)
        nlinarith [hscale, hconfy]
      exact mul_le_mul_of_nonneg_left hUy (hηnonneg y)
  have hIntEq : smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩ q =
      ∫ y, η y * U (q - y) ∂volume := by
    simp [smoothedPotential, η, kineticCutoffRescaledKernel,
      mul_assoc, mul_comm, mul_left_comm]
  have hmono := integral_mono_ae hconstInt hint hpoint
  rw [hIntEq]
  calc
    b = ∫ y, η y * b ∂volume := by
      calc
        b = b * 1 := (mul_one b).symm
        _ = b * (∫ y, η y ∂volume) := by rw [hηmass]
        _ = ∫ y, b * η y ∂volume := (integral_const_mul b η).symm
        _ = ∫ y, η y * b ∂volume := by congr 1; funext y; ring
    _ ≤ ∫ y, η y * U (q - y) ∂volume := hmono
  

private theorem kineticCutoffSublevel_subset_closedBall {d : ℕ}
    (V : Pos d → ℝ) (hV0 : ∀ q, 0 ≤ V q)
    (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (hVlower : ∀ q, a * ‖q‖ ^ 2 - b ≤ V q)
    (R : ℝ) (hR : 0 < R) :
    {x : Phase d | ham V x ≤ 2 * R} ⊆
      Metric.closedBall (0 : Phase d) (Real.sqrt ((2 * R + b) / a + 4 * R)) := by
  intro x hx
  have hq : ‖x.q‖ ^ 2 ≤ (2 * R + b) / a := by
    have hlow := hVlower x.q
    change V x.q + ‖x.p‖ ^ 2 / 2 ≤ 2 * R at hx
    have hVle : V x.q ≤ 2 * R := by nlinarith [sq_nonneg ‖x.p‖]
    rw [le_div_iff₀ ha]
    linarith
  have hp : ‖x.p‖ ^ 2 ≤ 4 * R := by
    have hVpos := hV0 x.q
    change V x.q + ‖x.p‖ ^ 2 / 2 ≤ 2 * R at hx
    nlinarith [sq_nonneg ‖x.p‖]
  have hnormsq : ‖x‖ ^ 2 ≤ (2 * R + b) / a + 4 * R := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simpa [GKEK.Phase.q, GKEK.Phase.p] using (by nlinarith [hq, hp] :
      ‖x.q‖ ^ 2 + ‖x.p‖ ^ 2 ≤ (2 * R + b) / a + 4 * R)
  have hrad0 : 0 ≤ (2 * R + b) / a + 4 * R := by positivity
  have hrad : ‖x‖ ≤ Real.sqrt ((2 * R + b) / a + 4 * R) := by
    apply (sq_le_sq₀ (norm_nonneg x) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt hrad0]
    exact hnormsq
  simpa [Metric.mem_closedBall, dist_eq_norm] using hrad

private theorem kineticCutoffTsupport_subset_closedBall {d : ℕ}
    (V : Pos d → ℝ) (hVcont : Continuous V) (χ₀ : ℝ → ℝ)
    (hχzero : ∀ s, 2 ≤ s → χ₀ s = 0) (R : ℝ) (hR : 0 < R) :
    tsupport (GKEK.hamiltonianCutoff χ₀ V R) ⊆
      {x : Phase d | ham V x ≤ 2 * R} := by
  have hhamcont : Continuous (ham V) := by
    fun_prop [ham, GKEK.Phase.q, GKEK.Phase.p]
  change closure (Function.support (GKEK.hamiltonianCutoff χ₀ V R)) ⊆ _
  apply closure_minimal ?_ (isClosed_le hhamcont continuous_const)
  intro x hx
  by_contra hxlevel
  have hxenergy : 2 * R < ham V x := lt_of_not_ge hxlevel
  have hxprofile : 2 ≤ ham V x / R := (le_div_iff₀ hR).2 (by nlinarith)
  have hzero : GKEK.hamiltonianCutoff χ₀ V R x = 0 := by
    exact hχzero _ hxprofile
  exact hx (by simpa [Function.mem_support] using hzero)

private theorem kineticCutoffSupportCompact {d : ℕ}
    (V : Pos d → ℝ) (hVcont : Continuous V) (hV0 : ∀ q, 0 ≤ V q)
    (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (hVlower : ∀ q, a * ‖q‖ ^ 2 - b ≤ V q)
    (χ₀ : ℝ → ℝ) (hχzero : ∀ s, 2 ≤ s → χ₀ s = 0)
    (R : ℝ) (hR : 0 < R) :
    ∃ K : Set (Phase d), IsCompact K ∧
      tsupport (GKEK.hamiltonianCutoff χ₀ V R) ⊆ K := by
  let M : ℝ := Real.sqrt ((2 * R + b) / a + 4 * R)
  let K : Set (Phase d) := Metric.closedBall 0 M
  have hsub := kineticCutoffSublevel_subset_closedBall V hV0 a b ha hb hVlower R hR
  have hsupport := kineticCutoffTsupport_subset_closedBall V hVcont χ₀ hχzero R hR
  refine ⟨K, isCompact_closedBall _ _, ?_⟩
  change tsupport (GKEK.hamiltonianCutoff χ₀ V R) ⊆
    Metric.closedBall 0 (Real.sqrt ((2 * R + b) / a + 4 * R))
  exact hsupport.trans hsub

private theorem kineticCutoffGradPFormula {d : ℕ}
    (V : Pos d → ℝ) (χ₀ : ℝ → ℝ) (hχsmooth : ContDiff ℝ ∞ χ₀)
    (R : ℝ) (x : Phase d) :
    GKEK.gradP (fun z => GKEK.hamiltonianCutoff χ₀ V R z.2) (0, x) =
      (deriv χ₀ (ham V x / R) / R) • x.p := by
  let g : Pos d → ℝ := fun p => (V x.q + ‖p‖ ^ 2 / 2) / R
  have hbase : HasGradientAt (fun p : Pos d => V x.q + ‖p‖ ^ 2 / 2) x.p x.p := by
    convert (TauCeti.hasGradientAt_mul_norm_sq_add (E := Pos d) 1 (V x.q) x.p) using 1
    · funext p
      ring
    · simp
  have hg : HasGradientAt g ((R⁻¹) • x.p) x.p := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hscaled := hbase.hasFDerivAt.const_smul (R⁻¹)
    convert hscaled using 1
    · funext p
      dsimp [g]
      rw [div_eq_mul_inv]
      ring
    · ext v
      simp [map_smul]
  have hχ : HasDerivAt χ₀ (deriv χ₀ (g x.p)) (g x.p) :=
    (hχsmooth.contDiffAt.differentiableAt (by norm_num)).hasDerivAt
  have hcomp := hχ.comp_hasGradientAt hg
  have hgrad : gradient (fun p : Pos d => χ₀ (g p)) x.p =
      (deriv χ₀ (g x.p) / R) • x.p := by
    calc
      gradient (fun p : Pos d => χ₀ (g p)) x.p =
          deriv χ₀ (g x.p) • ((R⁻¹) • x.p) := hcomp.gradient
      _ = (deriv χ₀ (g x.p) / R) • x.p := by
        rw [smul_smul, div_eq_mul_inv]
  change gradient (fun p : Pos d =>
    GKEK.hamiltonianCutoff χ₀ V R (GKEK.Phase.mk x.q p)) x.p = _
  simpa [g, GKEK.hamiltonianCutoff, ham, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk] using hgrad

private theorem kineticCutoffGradQFormula {d : ℕ}
    (V : Pos d → ℝ) (q : Pos d) (hVdiff : DifferentiableAt ℝ V q)
    (χ₀ : ℝ → ℝ) (hχsmooth : ContDiff ℝ ∞ χ₀)
    (R : ℝ) (p : Pos d) :
    gradient (fun q' : Pos d => GKEK.hamiltonianCutoff χ₀ V R
      (GKEK.Phase.mk q' p)) q =
      (deriv χ₀ (ham V (GKEK.Phase.mk q p) / R) / R) • gradient V q := by
  let c : ℝ := ‖p‖ ^ 2 / 2
  let g : Pos d → ℝ := fun q' => (V q' + c) / R
  have hbase : HasGradientAt (fun q' : Pos d => V q' + c) (gradient V q) q := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h := hVdiff.hasFDerivAt.add_const c
    exact h.congr_fderiv (by simp [gradient])
  have hg : HasGradientAt g ((R⁻¹) • gradient V q) q := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hscaled : HasFDerivAt g ((R⁻¹) •
        (InnerProductSpace.toDual ℝ (Pos d)) (gradient V q)) q := by
      convert hbase.hasFDerivAt.const_smul (R⁻¹) using 1
      · funext q'
        dsimp [g]
        rw [div_eq_mul_inv]
        ring
    exact hscaled.congr_fderiv (by simp [map_smul])
  have hχ : HasDerivAt χ₀ (deriv χ₀ (g q)) (g q) :=
    (hχsmooth.contDiffAt.differentiableAt (by norm_num)).hasDerivAt
  have hcomp := hχ.comp_hasGradientAt hg
  have hgrad : gradient (fun q' : Pos d => χ₀ (g q')) q =
      (deriv χ₀ (g q) / R) • gradient V q := by
    calc
      gradient (fun q' : Pos d => χ₀ (g q')) q =
          deriv χ₀ (g q) • ((R⁻¹) • gradient V q) := hcomp.gradient
      _ = (deriv χ₀ (g q) / R) • gradient V q := by
        rw [smul_smul, div_eq_mul_inv]
  change gradient (fun q' : Pos d =>
    GKEK.hamiltonianCutoff χ₀ V R (GKEK.Phase.mk q' p)) q = _
  simpa [g, c, GKEK.hamiltonianCutoff, ham, GKEK.Phase.q,
    GKEK.Phase.p, GKEK.Phase.mk] using hgrad

private theorem kineticCutoffPotential_differentiable_ae {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U) :
    ∀ᵐ x : Phase d ∂volume, DifferentiableAt ℝ U x.q := by
  have hq : ∀ᵐ q : Pos d ∂volume, DifferentiableAt ℝ U q :=
    (hLip.locallyLipschitzOn.ae_differentiableAt_of_mem (μ := volume) isOpen_univ).mono
      (fun q hq => hq (Set.mem_univ q))
  let P : Pos d × Pos d → Prop := fun z => DifferentiableAt ℝ U z.1
  have hPmeas : MeasurableSet {z : Pos d × Pos d | P z} := by
    exact (measurableSet_of_differentiableAt ℝ U).preimage measurable_fst
  have hprod : ∀ᵐ z : Pos d × Pos d ∂(volume.prod volume), P z := by
    rw [Measure.ae_prod_iff_ae_ae hPmeas]
    filter_upwards [hq] with q hq
    exact Filter.Eventually.of_forall fun p => hq
  have hmp : MeasurePreserving (WithLp.ofLp : Phase d → Pos d × Pos d)
      volume (volume.prod volume) := by
    have h := WithLp.volume_preserving_ofLp (Pos d) (Pos d)
    refine ⟨h.measurable, ?_⟩
    calc
      volume.map (WithLp.ofLp : Phase d → Pos d × Pos d) = volume := h.map_eq
      _ = volume.prod volume := MeasureTheory.Measure.volume_eq_prod (Pos d) (Pos d)
  have hprodMap : ∀ᵐ z : Pos d × Pos d ∂(volume.map (WithLp.ofLp :
      Phase d → Pos d × Pos d)), P z := by
    rw [hmp.map_eq]
    exact hprod
  have hphase := (ae_map_iff hmp.measurable.aemeasurable hPmeas).mp hprodMap
  simpa [P, GKEK.Phase.q] using hphase

private theorem kineticCutoffTransportApproxFormula {d : ℕ}
    (U V : Pos d → ℝ) (x : Phase d)
    (hUdiff : DifferentiableAt ℝ U x.q)
    (hVdiff : DifferentiableAt ℝ V x.q) (χ₀ : ℝ → ℝ)
    (hχsmooth : ContDiff ℝ ∞ χ₀) (R : ℝ) :
    GKEK.Internal.Cauchy.hamiltonianTransport U
      (fun z => GKEK.hamiltonianCutoff χ₀ V R z.2) (0, x) =
        deriv χ₀ (ham V x / R) *
          inner ℝ x.p (gradient (fun q => V q - U q) x.q) / R := by
  have hgradQ := kineticCutoffGradQFormula V x.q hVdiff χ₀ hχsmooth R x.p
  have hgradP := kineticCutoffGradPFormula V χ₀ hχsmooth R x
  have hsub := TauCeti.gradient_sub hVdiff hUdiff
  let a : ℝ := deriv χ₀ (ham V x / R) / R
  have hmk : GKEK.Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp (p := (2 : ℝ≥0∞)) x
  have hq : GKEK.gradQ
      (fun z => GKEK.hamiltonianCutoff χ₀ V R z.2) (0, x) = a • gradient V x.q := by
    change gradient (fun q' : Pos d => GKEK.hamiltonianCutoff χ₀ V R
      (GKEK.Phase.mk q' x.p)) x.q = _
    rw [hgradQ, hmk]
  have hp : GKEK.gradP
      (fun z => GKEK.hamiltonianCutoff χ₀ V R z.2) (0, x) = a • x.p := by
    simpa [a] using hgradP
  unfold GKEK.Internal.Cauchy.hamiltonianTransport
  change inner ℝ x.p (GKEK.gradQ
      (fun z => GKEK.hamiltonianCutoff χ₀ V R z.2) (0, x)) -
    inner ℝ (gradient U x.q) (GKEK.gradP
      (fun z => GKEK.hamiltonianCutoff χ₀ V R z.2) (0, x)) = _
  rw [hq, hp, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm x.p (gradient U x.q)]
  calc
    a * inner ℝ x.p (gradient V x.q) - a * inner ℝ x.p (gradient U x.q) =
        a * (inner ℝ x.p (gradient V x.q) - inner ℝ x.p (gradient U x.q)) := by ring
    _ = a * inner ℝ x.p (gradient V x.q - gradient U x.q) := by rw [← inner_sub_right]
    _ = a * inner ℝ x.p (gradient (fun q => V q - U q) x.q) := by
      rw [← hsub]
      have hfun : (fun q : Pos d => V q - U q) = V - U := by
        funext q
        rfl
      rw [hfun]
    _ = deriv χ₀ (ham V x / R) *
        inner ℝ x.p (gradient (fun q => V q - U q) x.q) / R := by
      dsimp [a]
      ring

private theorem kineticCutoffTransportZeroAtDifferentiability {d : ℕ}
    (U : Pos d → ℝ) (x : Phase d) (hUdiff : DifferentiableAt ℝ U x.q)
    (χ₀ : ℝ → ℝ) (hχsmooth : ContDiff ℝ ∞ χ₀) (R : ℝ) :
    GKEK.Internal.Cauchy.hamiltonianTransport U
      (fun z => GKEK.hamiltonianCutoff χ₀ U R z.2) (0, x) = 0 := by
  have hgradQ := kineticCutoffGradQFormula U x.q hUdiff χ₀ hχsmooth R x.p
  have hgradP := kineticCutoffGradPFormula U χ₀ hχsmooth R x
  let a : ℝ := deriv χ₀ (ham U x / R) / R
  have hmk : GKEK.Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp (p := (2 : ℝ≥0∞)) x
  have hq : GKEK.gradQ
      (fun z => GKEK.hamiltonianCutoff χ₀ U R z.2) (0, x) = a • gradient U x.q := by
    change gradient (fun q' : Pos d => GKEK.hamiltonianCutoff χ₀ U R
      (GKEK.Phase.mk q' x.p)) x.q = _
    rw [hgradQ, hmk]
  have hp : GKEK.gradP
      (fun z => GKEK.hamiltonianCutoff χ₀ U R z.2) (0, x) = a • x.p := by
    simpa [a] using hgradP
  unfold GKEK.Internal.Cauchy.hamiltonianTransport
  change inner ℝ x.p (GKEK.gradQ
      (fun z => GKEK.hamiltonianCutoff χ₀ U R z.2) (0, x)) -
    inner ℝ (gradient U x.q) (GKEK.gradP
      (fun z => GKEK.hamiltonianCutoff χ₀ U R z.2) (0, x)) = 0
  rw [hq, hp, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm x.p (gradient U x.q)]
  ring

private theorem kineticCutoffGradP_zero_outside {d : ℕ}
    (f : Phase d → ℝ) (K : Set (Phase d)) (hKclosed : IsClosed K)
    (hsupp : tsupport f ⊆ K) (x : Phase d) (hx : x ∉ K) :
    GKEK.gradP (fun z => f z.2) (0, x) = 0 := by
  let φ : Pos d → ℝ := fun p => f (Phase.mk x.q p)
  have hmkcont : Continuous (fun p : Pos d => Phase.mk x.q p) := by
    change Continuous (fun p : Pos d => WithLp.toLp 2 (x.q, p))
    exact (WithLp.contDiff_toLp (𝕜 := ℝ) (n := ∞)).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hopen : IsOpen {p : Pos d | Phase.mk x.q p ∉ K} :=
    hKclosed.isOpen_compl.preimage hmkcont
  have hxphase : Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp (p := (2 : ℝ≥0∞)) x
  have hmem : x.p ∈ {p : Pos d | Phase.mk x.q p ∉ K} := by
    change Phase.mk x.q x.p ∉ K
    rw [hxphase]
    exact hx
  have hnear : φ =ᶠ[𝓝 x.p] fun _ => 0 := by
    filter_upwards [hopen.mem_nhds hmem] with p hp
    have hzero : f (Phase.mk x.q p) = 0 := by
      by_contra hne
      have hts : Phase.mk x.q p ∈ tsupport f :=
        subset_tsupport f (Function.mem_support.mpr hne)
      exact hp (hsupp hts)
    exact hzero
  have hgrad : gradient φ x.p = 0 := by
    change (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ φ x.p) = 0
    rw [hnear.fderiv_eq]
    simp
  change gradient (fun p : Pos d => f (Phase.mk x.q p)) x.p = 0
  simpa only [φ] using hgrad

private theorem kineticCutoffGradQ_zero_outside {d : ℕ}
    (f : Phase d → ℝ) (K : Set (Phase d)) (hKclosed : IsClosed K)
    (hsupp : tsupport f ⊆ K) (x : Phase d) (hx : x ∉ K) :
    GKEK.gradQ (fun z => f z.2) (0, x) = 0 := by
  let φ : Pos d → ℝ := fun q => f (Phase.mk q x.p)
  have hmkcont : Continuous (fun q : Pos d => Phase.mk q x.p) := by
    change Continuous (fun q : Pos d => WithLp.toLp 2 (q, x.p))
    exact (WithLp.contDiff_toLp (𝕜 := ℝ) (n := ∞)).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hopen : IsOpen {q : Pos d | Phase.mk q x.p ∉ K} :=
    hKclosed.isOpen_compl.preimage hmkcont
  have hmk : Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp (p := (2 : ℝ≥0∞)) x
  have hmem : x.q ∈ {q : Pos d | Phase.mk q x.p ∉ K} := by
    change Phase.mk x.q x.p ∉ K
    rw [hmk]
    exact hx
  have hnear : φ =ᶠ[𝓝 x.q] fun _ => 0 := by
    filter_upwards [hopen.mem_nhds hmem] with q hq
    have hzero : f (Phase.mk q x.p) = 0 := by
      by_contra hne
      have hts : Phase.mk q x.p ∈ tsupport f :=
        subset_tsupport f (Function.mem_support.mpr hne)
      exact hq (hsupp hts)
    exact hzero
  have hgrad : gradient φ x.q = 0 := by
    change (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ φ x.q) = 0
    rw [hnear.fderiv_eq]
    simp
  change gradient (fun q : Pos d => f (Phase.mk q x.p)) x.q = 0
  simpa only [φ] using hgrad

private theorem kineticCutoffProfileDeriv_zero
    (χ₀ : ℝ → ℝ) (hχzero : ∀ s, 2 ≤ s → χ₀ s = 0)
    {s : ℝ} (hs : 2 < s) :
    deriv χ₀ s = 0 := by
  have hnear : (fun t : ℝ => χ₀ t) =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact hχzero t ht.le
  rw [hnear.deriv_eq]
  simp

private theorem kineticCutoffProfileDeriv_uniformOn_nonneg {χ₀ : ℝ → ℝ}
    (hχsmooth : ContDiff ℝ ∞ χ₀) (hχzero : ∀ s, 2 ≤ s → χ₀ s = 0) :
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ,
      0 ≤ s → 0 ≤ t → dist s t < δ →
        dist (deriv χ₀ s) (deriv χ₀ t) < η := by
  intro η hη
  have hderivcont : Continuous (deriv χ₀) :=
    hχsmooth.continuous_deriv (by norm_num)
  have hcompactUC : UniformContinuousOn (deriv χ₀) (Icc (0 : ℝ) 3) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hderivcont.continuousOn
  obtain ⟨δ₀, hδ₀, hmod⟩ := Metric.uniformContinuousOn_iff.mp hcompactUC η hη
  let δ : ℝ := min δ₀ 1
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, ?_⟩
  intro s t hs ht hst
  have hstOne : |s - t| < 1 := by
    simpa [dist_eq_norm, Real.norm_eq_abs] using lt_of_lt_of_le hst (min_le_right _ _)
  by_cases hs3 : s ≤ 3
  · by_cases ht3 : t ≤ 3
    · exact hmod s ⟨hs, hs3⟩ t ⟨ht, ht3⟩
        (lt_of_lt_of_le hst (min_le_left _ _))
    · have ht2 : 2 < t := by linarith
      have hs2 : 2 < s := by
        have := abs_lt.mp hstOne
        linarith
      rw [kineticCutoffProfileDeriv_zero χ₀ hχzero hs2,
        kineticCutoffProfileDeriv_zero χ₀ hχzero ht2]
      simpa using hη
  · have hs2 : 2 < s := by linarith
    have ht2 : 2 < t := by
      have := abs_lt.mp hstOne
      linarith
    rw [kineticCutoffProfileDeriv_zero χ₀ hχzero hs2,
      kineticCutoffProfileDeriv_zero χ₀ hχzero ht2]
    simpa using hη

private theorem kineticCutoffSmoothedPotential_eqOn_smallSupport {d : ℕ}
    (U W ϑ : Pos d → ℝ) (Kq : Set (Pos d)) (δ ρ : ℝ) (hδ : 0 ≤ δ)
    (hϑsupport : tsupport ϑ ⊆ Metric.closedBall 0 ρ)
    (hUW : Set.EqOn U W (Metric.cthickening δ Kq)) (j : ℕ)
    (hscale : ρ * ((j : ℝ) + 1)⁻¹ ≤ δ / 4)
    (q₀ q : Pos d) (hq₀ : q₀ ∈ Kq)
    (hqq₀ : dist q q₀ ≤ δ / 4) :
    smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩ q =
      smoothedPotential ϑ W ⟨j + 1, Nat.succ_pos j⟩ q := by
  unfold smoothedPotential
  apply integral_congr_ae
  filter_upwards [] with y
  by_cases hy : ϑ (((j : ℝ) + 1) • y) = 0
  · simp [hy]
  · have hts : ((j : ℝ) + 1) • y ∈ tsupport ϑ :=
      subset_tsupport ϑ (Function.mem_support.mpr hy)
    have hrad : ‖y‖ ≤ ρ * ((j : ℝ) + 1)⁻¹ := by
      have hball := hϑsupport hts
      have hn : 0 < (j : ℝ) + 1 := by positivity
      have hnorm : ‖((j : ℝ) + 1) • y‖ ≤ ρ := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hball
      have hscaled : ((j : ℝ) + 1) * ‖y‖ ≤ ρ := by
        simpa [norm_smul, Real.norm_of_nonneg hn.le] using hnorm
      apply (le_div_iff₀ hn).2
      nlinarith [hscaled]
    have hdist : dist (q - y) q₀ ≤ δ := by
      calc
        dist (q - y) q₀ ≤ dist (q - y) q + dist q q₀ := dist_triangle _ _ _
        _ = ‖y‖ + dist q q₀ := by rw [dist_eq_norm]; simp [dist_eq_norm, norm_neg]
        _ ≤ ρ * ((j : ℝ) + 1)⁻¹ + δ / 4 := add_le_add hrad hqq₀
        _ ≤ δ / 4 + δ / 4 := by
          simpa [add_comm] using add_le_add_right hscale (δ / 4)
        _ ≤ δ := by nlinarith [hδ]
    have hmem : q - y ∈ Metric.cthickening δ Kq :=
      Metric.mem_cthickening_of_dist_le (q - y) q₀ δ Kq hq₀ hdist
    have hval := hUW hmem
    rw [hval]


/-- The common compact support and smooth test clauses of equation
(ca:eq:kinetic-cutoff-approximation). -/
theorem kineticCutoffApproximationCompactSupport {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (χ₀ : ℝ → ℝ)
    (hχsmooth : ContDiff ℝ ∞ χ₀) (hχzero : ∀ s, 2 ≤ s → χ₀ s = 0)
    (ϑ : Pos d → ℝ) (hϑsmooth : ContDiff ℝ ∞ ϑ)
    (hϑcompact : HasCompactSupport ϑ) (hϑnonneg : ∀ q, 0 ≤ ϑ q)
    (hϑsymm : ∀ q, ϑ (-q) = ϑ q)
    (hϑmass : ∫ q, ϑ q ∂volume = 1) (R : ℝ) (hR : 0 < R) :
    let Uj : ℕ → Pos d → ℝ := fun j =>
      smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
    let χRj : ℕ → Phase d → ℝ := fun j x =>
      GKEK.hamiltonianCutoff χ₀ (Uj j) R x
    ∃ K : Set (Phase d), IsCompact K ∧
      tsupport (GKEK.hamiltonianCutoff χ₀ U R) ⊆ K ∧
      ∀ j, tsupport (χRj j) ⊆ K ∧ GKEK.IsPhaseTest (χRj j) := by
  dsimp
  obtain ⟨c, C, hc, hC, hconf⟩ := hConf
  obtain ⟨ρ, hρ, hϑsupport⟩ :=
    hϑcompact.isCompact.isBounded.subset_closedBall_lt 0 (0 : Pos d)
  let b : ℝ := C + c * ρ ^ 2
  have hb : 0 ≤ b := by dsimp [b]; positivity
  let a : ℝ := c / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hkernelData : ContDiff ℝ ∞ ϑ ∧ HasCompactSupport ϑ ∧
      (∀ q, 0 ≤ ϑ q) ∧ (∀ q, ϑ (-q) = ϑ q) ∧
      tsupport ϑ ⊆ Metric.closedBall 0 ρ ∧ (∫ q, ϑ q ∂volume) = 1 :=
    ⟨hϑsmooth, hϑcompact, hϑnonneg, hϑsymm, hϑsupport, hϑmass⟩
  have hUlower : ∀ q, a * ‖q‖ ^ 2 - b ≤ U q := by
    intro q
    have h := hconf q
    dsimp [a, b]
    nlinarith [sq_nonneg ‖q‖]
  have hUcont : Continuous U := hLip.continuous
  let K : Set (Phase d) := Metric.closedBall 0 (Real.sqrt ((2 * R + b) / a + 4 * R))
  have hKcompact : IsCompact K := by
    exact isCompact_closedBall _ _
  have hUts : tsupport (GKEK.hamiltonianCutoff χ₀ U R) ⊆ K := by
    have hsub := kineticCutoffSublevel_subset_closedBall U hU0 a b ha hb hUlower R hR
    have hts := kineticCutoffTsupport_subset_closedBall U hUcont χ₀ hχzero R hR
    exact hts.trans hsub
  refine ⟨K, hKcompact, hUts, ?_⟩
  intro j
  let V : Pos d → ℝ := smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
  have hVsmooth : ContDiff ℝ ∞ V := by
    simpa [V] using kineticCutoffSmoothedPotential_smooth U hLip ϑ hϑsmooth
      hϑcompact hϑnonneg hϑsymm hϑmass ρ hρ.le hϑsupport j
  have hVcont : Continuous V := hVsmooth.continuous
  have hV0 : ∀ q, 0 ≤ V q := by
    intro q
    exact kineticCutoffSmoothedPotential_nonneg U hU0 ϑ hϑnonneg j q
  have hVlower : ∀ q, a * ‖q‖ ^ 2 - b ≤ V q := by
    intro q
    simpa [a, b] using kineticCutoffSmoothedPotentialLowerBound U hLip c C hc hC
      hconf ϑ hϑsmooth hϑcompact hϑnonneg hϑsymm hϑmass ρ hρ.le hϑsupport j q
  have hVcompact : tsupport (GKEK.hamiltonianCutoff χ₀ V R) ⊆ K := by
    have hsub := kineticCutoffSublevel_subset_closedBall V hV0 a b ha hb hVlower R hR
    have hts := kineticCutoffTsupport_subset_closedBall V hVcont χ₀ hχzero R hR
    exact hts.trans hsub
  have hVcutSmooth : ContDiff ℝ ∞ (GKEK.hamiltonianCutoff χ₀ V R) := by
    change ContDiff ℝ ∞ (χ₀ ∘ fun x : Phase d => ham V x / R)
    have hVq : ContDiff ℝ ∞ (fun x : Phase d => V x.q) :=
      hVsmooth.comp WithLp.contDiff_ofLp.fst
    have hpSq : ContDiff ℝ ∞ (fun x : Phase d => ‖x.p‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp WithLp.contDiff_ofLp.snd
    have hham : ContDiff ℝ ∞ (ham V) := by
      change ContDiff ℝ ∞ (fun x : Phase d => V x.q + ‖x.p‖ ^ 2 / 2)
      exact hVq.add (hpSq.div_const 2)
    exact hχsmooth.comp (hham.div_const R)
  have hVcutCompact : HasCompactSupport (GKEK.hamiltonianCutoff χ₀ V R) := by
    apply HasCompactSupport.of_support_subset_isCompact hKcompact
    intro x hx
    exact hVcompact (subset_tsupport _ hx)
  exact ⟨hVcompact, hVcutSmooth, hVcutCompact⟩


/-- Uniform convergence of the energy cutoffs in equation (ca:eq:kinetic-cutoff-approximation). -/
theorem kineticCutoffApproximationUniform {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (χ₀ : ℝ → ℝ)
    (hχsmooth : ContDiff ℝ ∞ χ₀) (hχzero : ∀ s, 2 ≤ s → χ₀ s = 0)
    (ϑ : Pos d → ℝ) (hϑsmooth : ContDiff ℝ ∞ ϑ)
    (hϑcompact : HasCompactSupport ϑ) (hϑnonneg : ∀ q, 0 ≤ ϑ q)
    (hϑsymm : ∀ q, ϑ (-q) = ϑ q)
    (hϑmass : ∫ q, ϑ q ∂volume = 1) (R : ℝ) (hR : 0 < R) :
    let Uj : ℕ → Pos d → ℝ := fun j =>
      smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
    let χRj : ℕ → Phase d → ℝ := fun j x =>
      GKEK.hamiltonianCutoff χ₀ (Uj j) R x
    UniformlyConverges χRj (GKEK.hamiltonianCutoff χ₀ U R) := by
  dsimp
  let Uj : ℕ → Pos d → ℝ := fun j =>
    smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
  let χRj : ℕ → Phase d → ℝ := fun j x =>
    GKEK.hamiltonianCutoff χ₀ (Uj j) R x
  obtain ⟨K, hK, hKU, hKj⟩ := kineticCutoffApproximationCompactSupport
    U hLip hU0 hConf χ₀ hχsmooth hχzero ϑ hϑsmooth hϑcompact hϑnonneg
    hϑsymm hϑmass R hR
  have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
    exact continuous_fst.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  let Kq : Set (Pos d) := Phase.q '' K
  have hKq : IsCompact Kq := hK.image hqcont
  have hqrange : Phase.q '' (Set.univ : Set (Phase d)) = Set.univ := by
    ext q
    constructor
    · intro _
      exact Set.mem_univ q
    · intro _
      exact ⟨Phase.mk q 0, Set.mem_univ _, by simp [Phase.q, Phase.mk]⟩
  have hLipOn : LocallyLipschitzOn (Phase.q '' (Set.univ : Set (Phase d))) U := by
    rw [hqrange]
    exact hLip.locallyLipschitzOn (s := Set.univ)
  have hKqrange : Kq ⊆ Phase.q '' (Set.univ : Set (Phase d)) := by
    intro q _
    exact ⟨Phase.mk q 0, Set.mem_univ _, by simp [Phase.q, Phase.mk]⟩
  obtain ⟨ρ, hρ, hϑsupport⟩ :=
    hϑcompact.isCompact.isBounded.subset_closedBall_lt 0 (0 : Pos d)
  have hpot := weightedTestsSmoothedPotential_uniformOn U Set.univ isOpen_univ
    hLipOn Kq hKq hKqrange ϑ
    ⟨hϑsmooth, hϑcompact, hϑnonneg, hϑsymm, hϑmass⟩
  have hpotcont : ContinuousOn U Kq :=
    hLipOn.continuousOn.mono hKqrange
  obtain ⟨BU₀, hBU₀⟩ := hKq.exists_bound_of_continuousOn hpotcont
  let BU : ℝ := max 1 BU₀
  have hBU : 0 ≤ BU := by dsimp [BU]; positivity
  have hUbnd : ∀ q ∈ Kq, |U q| ≤ BU := by
    intro q hq
    have h := hBU₀ q hq
    dsimp [BU]
    exact le_trans (by simpa [Real.norm_eq_abs] using h) (le_max_right 1 BU₀)
  have hpcont : Continuous (Phase.p : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).2)
    exact continuous_snd.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  have hkincont : ContinuousOn (fun x : Phase d => ‖x.p‖ ^ 2 / 2) K :=
    ((continuous_norm.comp hpcont).pow 2).div_const 2 |>.continuousOn
  obtain ⟨Bkin₀, hBkin₀⟩ := hK.exists_bound_of_continuousOn hkincont
  let Bkin : ℝ := max 1 Bkin₀
  have hBkin : 0 ≤ Bkin := by dsimp [Bkin]; positivity
  have hkinbnd : ∀ x ∈ K, ‖x.p‖ ^ 2 / 2 ≤ Bkin := by
    intro x hx
    have h := hBkin₀ x hx
    have hval : ‖x.p‖ ^ 2 / 2 ≤ Bkin₀ := by
      have hnonneg : 0 ≤ ‖x.p‖ ^ 2 / 2 := by positivity
      have habs : |‖x.p‖ ^ 2 / 2| ≤ Bkin₀ := by
        simpa only [Real.norm_eq_abs] using h
      rw [abs_of_nonneg hnonneg] at habs
      exact habs
    dsimp [Bkin]
    exact le_trans hval (le_max_right 1 Bkin₀)
  let M : ℝ := (BU + 1 + Bkin) / R
  let B : ℝ := M + 1
  have hB : 0 < B := by dsimp [B, M]; positivity
  have hBR : B * R = BU + 1 + Bkin + R := by
    dsimp [B, M]
    field_simp
  have hχcont : Continuous χ₀ := hχsmooth.continuous
  have hχuc : UniformContinuousOn χ₀ (Icc (0 : ℝ) B) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hχcont.continuousOn
  intro η hη
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp hχuc η hη
  let δpot : ℝ := min (δ * R) 1
  have hδpot : 0 < δpot := by dsimp [δpot]; positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hpot δpot hδpot] with j hj
  intro x
  by_cases hxK : x ∈ K
  · have hxq : x.q ∈ Kq := ⟨x, hxK, rfl⟩
    have hpotx : |Uj j x.q - U x.q| < δpot := by
      have hh := hj x.q hxq
      simpa [Uj, dist_eq_norm, Real.norm_eq_abs, abs_sub_comm] using hh
    have hV0 : 0 ≤ Uj j x.q :=
      kineticCutoffSmoothedPotential_nonneg U hU0 ϑ hϑnonneg j x.q
    have hUbound : U x.q ≤ BU := by
      have := hUbnd x.q hxq
      exact (abs_le.mp this).2
    have hVbound : Uj j x.q ≤ BU + 1 := by
      have hdiff := abs_lt.mp hpotx
      have hsmall : δpot ≤ 1 := min_le_right _ _
      linarith
    let e₁ : ℝ := ham (Uj j) x / R
    let e₀ : ℝ := ham U x / R
    have he₁lo : 0 ≤ e₁ := by
      dsimp [e₁]
      rw [ham]
      positivity
    have he₀lo : 0 ≤ e₀ := by
      dsimp [e₀]
      rw [ham]
      exact div_nonneg (add_nonneg (hU0 x.q) (by positivity)) hR.le
    have he₁hi : e₁ ≤ B := by
      dsimp [e₁, B, M]
      rw [ham]
      rw [div_le_iff₀ hR]
      have hxkin := hkinbnd x hxK
      rw [hBR]
      linarith
    have he₀hi : e₀ ≤ B := by
      dsimp [e₀, B, M]
      rw [ham]
      rw [div_le_iff₀ hR]
      have hxkin := hkinbnd x hxK
      rw [hBR]
      linarith
    have heDist : dist e₁ e₀ < δ := by
      have heq : e₁ - e₀ = (Uj j x.q - U x.q) / R := by
        dsimp [e₁, e₀]
        simp only [ham]
        simp only [GKEK.Phase.q, GKEK.Phase.p]
        ring
      rw [dist_eq_norm, Real.norm_eq_abs, heq, abs_div, abs_of_pos hR]
      apply (div_lt_iff₀ hR).2
      exact (lt_of_lt_of_le hpotx (min_le_left _ _))
    have hχdist := hmod e₁ ⟨he₁lo, he₁hi⟩ e₀ ⟨he₀lo, he₀hi⟩ heDist
    simpa [χRj, GKEK.hamiltonianCutoff, e₁, e₀, dist_eq_norm,
      Real.norm_eq_abs] using hχdist
  · have hzeroj : χRj j x = 0 := by
      by_contra hne
      have hxs : x ∈ Function.support (χRj j) := Function.mem_support.mpr hne
      exact hxK ((hKj j).1 (subset_tsupport _ hxs))
    have hzero : GKEK.hamiltonianCutoff χ₀ U R x = 0 := by
      by_contra hne
      have hxs : x ∈ Function.support (GKEK.hamiltonianCutoff χ₀ U R) :=
        Function.mem_support.mpr hne
      exact hxK (hKU (subset_tsupport _ hxs))
    have hzeroj' : GKEK.hamiltonianCutoff χ₀ (Uj j) R x = 0 := by
      simpa [χRj] using hzeroj
    have hzeroj'' : GKEK.hamiltonianCutoff χ₀
        (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R x = 0 := by
      simpa [Uj] using hzeroj'
    rw [hzeroj'', hzero]
    simpa using hη


/-- Uniform convergence of the momentum gradients in equation (ca:eq:kinetic-cutoff-approximation).
-/
theorem kineticCutoffApproximationMomentumGradientUniform {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (χ₀ : ℝ → ℝ)
    (hχsmooth : ContDiff ℝ ∞ χ₀) (hχzero : ∀ s, 2 ≤ s → χ₀ s = 0)
    (ϑ : Pos d → ℝ) (hϑsmooth : ContDiff ℝ ∞ ϑ)
    (hϑcompact : HasCompactSupport ϑ) (hϑnonneg : ∀ q, 0 ≤ ϑ q)
    (hϑsymm : ∀ q, ϑ (-q) = ϑ q)
    (hϑmass : ∫ q, ϑ q ∂volume = 1) (R : ℝ) (hR : 0 < R) :
    let Uj : ℕ → Pos d → ℝ := fun j =>
      smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
    let χRj : ℕ → Phase d → ℝ := fun j x =>
      GKEK.hamiltonianCutoff χ₀ (Uj j) R x
    UniformlyConverges
      (fun j x => ‖GKEK.gradP (fun z => χRj j z.2) (0, x) -
        GKEK.gradP (fun z => GKEK.hamiltonianCutoff χ₀ U R z.2) (0, x)‖)
      (fun _ => 0) := by
  dsimp
  let Uj : ℕ → Pos d → ℝ := fun j =>
    smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
  let χRj : ℕ → Phase d → ℝ := fun j x =>
    GKEK.hamiltonianCutoff χ₀ (Uj j) R x
  obtain ⟨K, hK, hKU, hKj⟩ := kineticCutoffApproximationCompactSupport
    U hLip hU0 hConf χ₀ hχsmooth hχzero ϑ hϑsmooth hϑcompact hϑnonneg
    hϑsymm hϑmass R hR
  have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
    exact continuous_fst.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  let Kq : Set (Pos d) := Phase.q '' K
  have hKq : IsCompact Kq := hK.image hqcont
  have hqrange : Phase.q '' (Set.univ : Set (Phase d)) = Set.univ := by
    ext q
    constructor
    · intro _
      exact Set.mem_univ q
    · intro _
      exact ⟨Phase.mk q 0, Set.mem_univ _, by simp [Phase.q, Phase.mk]⟩
  have hLipOn : LocallyLipschitzOn (Phase.q '' (Set.univ : Set (Phase d))) U := by
    rw [hqrange]
    exact hLip.locallyLipschitzOn (s := Set.univ)
  have hKqrange : Kq ⊆ Phase.q '' (Set.univ : Set (Phase d)) := by
    intro q _
    exact ⟨Phase.mk q 0, Set.mem_univ _, by simp [Phase.q, Phase.mk]⟩
  have hpot := weightedTestsSmoothedPotential_uniformOn U Set.univ isOpen_univ
    hLipOn Kq hKq hKqrange ϑ
    ⟨hϑsmooth, hϑcompact, hϑnonneg, hϑsymm, hϑmass⟩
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
    have habs : |‖x.p‖| ≤ P₀ := by simpa only [Real.norm_eq_abs] using h
    rw [abs_of_nonneg (norm_nonneg _)] at habs
    dsimp [P]
    exact le_trans habs (le_max_right 1 P₀)
  intro η hη
  let ηd : ℝ := η * R / P
  have hηd : 0 < ηd := by dsimp [ηd]; positivity
  obtain ⟨δ, hδ, hmod⟩ :=
    kineticCutoffProfileDeriv_uniformOn_nonneg hχsmooth hχzero ηd hηd
  let δpot : ℝ := δ * R
  have hδpot : 0 < δpot := by dsimp [δpot]; positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hpot δpot hδpot] with j hj
  intro x
  by_cases hxK : x ∈ K
  · have hxq : x.q ∈ Kq := ⟨x, hxK, rfl⟩
    have hpotx : |Uj j x.q - U x.q| < δpot := by
      have hh := hj x.q hxq
      simpa [Uj, dist_eq_norm, Real.norm_eq_abs, abs_sub_comm] using hh
    have hV0 : 0 ≤ Uj j x.q :=
      kineticCutoffSmoothedPotential_nonneg U hU0 ϑ hϑnonneg j x.q
    let e₁ : ℝ := ham (Uj j) x / R
    let e₀ : ℝ := ham U x / R
    have he₁lo : 0 ≤ e₁ := by
      dsimp [e₁]
      rw [ham]
      positivity
    have he₀lo : 0 ≤ e₀ := by
      dsimp [e₀]
      rw [ham]
      exact div_nonneg (add_nonneg (hU0 x.q) (by positivity)) hR.le
    have heq : e₁ - e₀ = (Uj j x.q - U x.q) / R := by
      dsimp [e₁, e₀]
      simp only [ham, GKEK.Phase.q, GKEK.Phase.p]
      ring
    have heDist : dist e₁ e₀ < δ := by
      rw [dist_eq_norm, Real.norm_eq_abs, heq, abs_div, abs_of_pos hR]
      exact (div_lt_iff₀ hR).2 (by simpa [δpot] using hpotx)
    have hderivDist := hmod e₁ e₀ he₁lo he₀lo heDist
    have hgradJ := kineticCutoffGradPFormula (Uj j) χ₀ hχsmooth R x
    have hgradU := kineticCutoffGradPFormula U χ₀ hχsmooth R x
    let d₁ : ℝ := deriv χ₀ e₁
    let d₀ : ℝ := deriv χ₀ e₀
    have hvector :
        GKEK.gradP (fun z => χRj j z.2) (0, x) -
          GKEK.gradP (fun z => GKEK.hamiltonianCutoff χ₀ U R z.2) (0, x) =
        ((d₁ - d₀) / R) • x.p := by
      calc
        _ = (d₁ / R) • x.p - (d₀ / R) • x.p := by
          rw [hgradJ, hgradU]
        _ = (d₁ / R - d₀ / R) • x.p := (sub_smul _ _ _).symm
        _ = ((d₁ - d₀) / R) • x.p := by congr 1; ring
    have hnorm :
        ‖GKEK.gradP (fun z => χRj j z.2) (0, x) -
          GKEK.gradP (fun z => GKEK.hamiltonianCutoff χ₀ U R z.2) (0, x)‖ =
        (|d₁ - d₀| / R) * ‖x.p‖ := by
      rw [hvector, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hR]
    have hderivabs : |d₁ - d₀| < ηd := by
      simpa [d₁, d₀, dist_eq_norm, Real.norm_eq_abs, abs_sub_comm] using hderivDist
    have hratio : |d₁ - d₀| / R < η / P := by
      apply (div_lt_iff₀ hR).2
      calc
        |d₁ - d₀| < ηd := hderivabs
        _ = (η / P) * R := by dsimp [ηd]; field_simp
    have hnormlt : (|d₁ - d₀| / R) * ‖x.p‖ < η := by
      calc
        (|d₁ - d₀| / R) * ‖x.p‖ ≤ (|d₁ - d₀| / R) * P :=
          mul_le_mul_of_nonneg_left (hPbound x hxK) (by positivity)
        _ < (η / P) * P := mul_lt_mul_of_pos_right hratio hP
        _ = η := by field_simp
    rw [hnorm]
    simpa [abs_of_nonneg (by positivity :
      0 ≤ (|d₁ - d₀| / R) * ‖x.p‖)] using hnormlt
  · have hgradJ := kineticCutoffGradP_zero_outside (χRj j) K hK.isClosed
      (hKj j).1 x hxK
    have hgradU := kineticCutoffGradP_zero_outside
      (GKEK.hamiltonianCutoff χ₀ U R) K hK.isClosed hKU x hxK
    rw [hgradJ, hgradU]
    simpa using hη

private theorem kineticCutoffPotentialGradientL2 {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U)
    (K : Set (Phase d)) (hK : IsCompact K)
    (ϑ : Pos d → ℝ) (hϑsmooth : ContDiff ℝ ∞ ϑ)
    (hϑcompact : HasCompactSupport ϑ) (hϑnonneg : ∀ q, 0 ≤ ϑ q)
    (hϑsymm : ∀ q, ϑ (-q) = ϑ q)
    (hϑmass : ∫ q, ϑ q ∂volume = 1)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hϑsupport : tsupport ϑ ⊆ Metric.closedBall 0 ρ) :
    Tendsto
      (fun j : ℕ => eLpNorm
        (fun x : Phase d =>
          gradient (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) x.q -
            gradient U x.q)
        2 (volume.restrict K)) atTop (𝓝 0) := by
  let Kq : Set (Pos d) := Phase.q '' K
  have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
    exact continuous_fst.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  have hKq : IsCompact Kq := hK.image hqcont
  have hqrange : Phase.q '' (Set.univ : Set (Phase d)) = Set.univ := by
    ext q
    constructor
    · intro _
      exact Set.mem_univ q
    · intro _
      exact ⟨Phase.mk q 0, Set.mem_univ _, by simp [Phase.q, Phase.mk]⟩
  have hLipOn : LocallyLipschitzOn (Phase.q '' (Set.univ : Set (Phase d))) U := by
    rw [hqrange]
    exact hLip.locallyLipschitzOn (s := Set.univ)
  have hKqrange : Kq ⊆ Phase.q '' (Set.univ : Set (Phase d)) := by
    intro q _
    exact ⟨Phase.mk q 0, Set.mem_univ _, by simp [Phase.q, Phase.mk]⟩
  let Ω : Set (Pos d) := Set.univ
  obtain ⟨δ, hδ, hQcompact⟩ := hKq.exists_isCompact_cthickening
  let Q : Set (Pos d) := Metric.cthickening δ Kq
  have hQcomp : IsCompact Q := by simpa [Q] using hQcompact
  have hQlip : LocallyLipschitzOn Q U := by
    apply hLipOn.mono
    intro q hq
    rw [hqrange]
    exact Set.mem_univ q
  obtain ⟨L, hL⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hQcomp hQlip
  obtain ⟨W, hWlip, hWQ⟩ := hL.extend_real
  have hWQ' : Set.EqOn U W Q := hWQ
  let η : ℕ → Pos d → ℝ := fun j y =>
    ((j : ℝ) + 1) ^ d * ϑ (((j : ℝ) + 1) • y)
  let a : ℕ → ℝ := fun j => ρ * ((j : ℝ) + 1)⁻¹
  have hkernel (j : ℕ) : ContDiff ℝ ∞ (η j) ∧ HasCompactSupport (η j) ∧
      (∀ y, 0 ≤ η j y) ∧ (∫ y, η j y ∂volume) = 1 ∧
        tsupport (η j) ⊆ Metric.closedBall 0 (a j) := by
    simpa [η, a] using weightedTestsConvergenceKernelOfRadius ϑ ρ hρ.le
      ⟨hϑsmooth, hϑcompact, hϑnonneg, hϑsymm, hϑsupport, hϑmass⟩ j
  have hηsmooth : ∀ j, ContDiff ℝ ∞ (η j) := fun j => (hkernel j).1
  have hηcompact : ∀ j, HasCompactSupport (η j) := fun j => (hkernel j).2.1
  have hηnonneg : ∀ j y, 0 ≤ η j y := fun j y => (hkernel j).2.2.1 y
  have hηmass : ∀ j, (∫ y, η j y ∂volume) = 1 := fun j => (hkernel j).2.2.2.1
  have hηsupport : ∀ j, tsupport (η j) ⊆ Metric.closedBall 0 (a j) :=
    fun j => (hkernel j).2.2.2.2
  have hbase : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop := by
    exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa [a, mul_comm] using (tendsto_inv_atTop_zero.comp hbase).const_mul ρ
  have hsmall : ∀ᶠ j : ℕ in atTop, a j ≤ δ / 4 := by
    filter_upwards [ha.eventually (Iio_mem_nhds (by positivity : 0 < δ / 4))]
      with j hj
    exact hj.le
  have hLipBound : ∀ q, ‖gradient W q‖ ≤ (L : ℝ) := by
    intro q
    calc
      ‖gradient W q‖ = ‖fderiv ℝ W q‖ := by
        rw [gradient]
        exact (InnerProductSpace.toDual ℝ (Pos d)).symm.norm_map _
      _ ≤ L := norm_fderiv_le_of_lipschitz ℝ hWlip
  have hgradPotential (j : ℕ) (q : Pos d) :
      gradient (smoothedPotential ϑ W ⟨j + 1, Nat.succ_pos j⟩) q =
        ∫ y, η j y • gradient W (q - y) ∂volume := by
    have hconv := hasGradientAt_lipschitzPotential_convolution W hWlip
      (η j) (hηsmooth j) (hηcompact j) q
    have hfun : (fun x : Pos d => ∫ y, η j y * W (x - y) ∂volume) =
        smoothedPotential ϑ W ⟨j + 1, Nat.succ_pos j⟩ := by
      funext x
      simp [smoothedPotential, η, mul_assoc, mul_comm, mul_left_comm]
    have hgrad : HasGradientAt (smoothedPotential ϑ W ⟨j + 1, Nat.succ_pos j⟩)
        (∫ y, η j y • gradient W (q - y) ∂volume) q := by
      simpa only [hfun] using hconv
    exact hgrad.gradient
  have hUjEqGrad (j : ℕ) (hj : a j ≤ δ / 4)
      (q : Pos d) (hq : q ∈ Kq) :
      gradient (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) q =
        gradient (smoothedPotential ϑ W ⟨j + 1, Nat.succ_pos j⟩) q := by
    let Uj : Pos d → ℝ := smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
    let Wj : Pos d → ℝ := smoothedPotential ϑ W ⟨j + 1, Nat.succ_pos j⟩
    have hEqBall : Set.EqOn Uj Wj (Metric.ball q (δ / 4)) := by
      intro q' hq'
      have hdist : dist q' q ≤ δ / 4 := le_of_lt hq'
      exact kineticCutoffSmoothedPotential_eqOn_smallSupport U W ϑ Kq δ ρ hδ.le
        hϑsupport hWQ' j (by simpa [a] using hj) q q' hq hdist
    have hEq : Uj =ᶠ[𝓝 q] Wj := by
      filter_upwards [Metric.ball_mem_nhds q (by positivity : 0 < δ / 4)] with q' hq'
      exact hEqBall hq'
    change gradient Uj q = gradient Wj q
    change (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ Uj q) =
      (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ Wj q)
    rw [hEq.fderiv_eq]
  have hUeqGrad (q : Pos d) (hq : q ∈ Kq) :
      gradient U q = gradient W q := by
    have hEq : U =ᶠ[𝓝 q] W := by
      filter_upwards [Metric.ball_mem_nhds q (by positivity : 0 < δ)] with q' hq'
      have hdist : dist q' q ≤ δ := le_of_lt hq'
      exact hWQ' (Metric.mem_cthickening_of_dist_le q' q δ Kq hq hdist)
    change (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ U q) =
      (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ W q)
    rw [hEq.fderiv_eq]
  have hphaseGradientConvolution := configurationConvolution_tendsto_phase_eLpNorm
    K hK (gradient W) (TauCeti.measurable_gradient W) (L : ℝ) hLipBound
    η a hηsmooth hηnonneg hηmass hηsupport (fun j => by
      dsimp [a]
      positivity) ha 2 (by norm_num) (by norm_num)
  have hnormEq :
      (fun j : ℕ => eLpNorm
        (fun x : Phase d =>
          gradient (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) x.q -
            gradient U x.q)
        2 (volume.restrict K)) =ᶠ[atTop]
      (fun j : ℕ => eLpNorm
        (fun x : Phase d =>
          (∫ y, η j y • gradient W (x.q - y) ∂volume) - gradient W x.q)
        2 (volume.restrict K)) := by
    filter_upwards [hsmall] with j hj
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    have hxq : x.q ∈ Kq := ⟨x, hx, rfl⟩
    rw [hUjEqGrad j hj x.q hxq, hUeqGrad x.q hxq, hgradPotential]
  exact hphaseGradientConvolution.congr' hnormEq.symm

private theorem kineticCutoffTransportL2 {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (K : Set (Phase d)) (hK : IsCompact K)
    (χ₀ : ℝ → ℝ) (hχsmooth : ContDiff ℝ ∞ χ₀)
    (hχzero : ∀ s, 2 ≤ s → χ₀ s = 0)
    (R : ℝ) (hR : 0 < R)
    (ϑ : Pos d → ℝ) (hϑsmooth : ContDiff ℝ ∞ ϑ)
    (hϑcompact : HasCompactSupport ϑ) (hϑnonneg : ∀ q, 0 ≤ ϑ q)
    (hϑsymm : ∀ q, ϑ (-q) = ϑ q)
    (hϑmass : ∫ q, ϑ q ∂volume = 1)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hϑsupport : tsupport ϑ ⊆ Metric.closedBall 0 ρ)
    (hKj : ∀ j, tsupport
      (GKEK.hamiltonianCutoff χ₀
        (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R) ⊆ K) :
    Tendsto
      (fun j : ℕ => eLpNorm
        (fun x => GKEK.Internal.Cauchy.hamiltonianTransport U
          (fun z => GKEK.hamiltonianCutoff χ₀
            (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R z.2) (0, x))
        2 volume) atTop (𝓝 0) := by
  let Uj : ℕ → Pos d → ℝ := fun j =>
    smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
  let χRj : ℕ → Phase d → ℝ := fun j =>
    GKEK.hamiltonianCutoff χ₀ (Uj j) R
  let T : ℕ → Phase d → ℝ := fun j x =>
    GKEK.Internal.Cauchy.hamiltonianTransport U (fun z => χRj j z.2) (0, x)
  let E : ℕ → Phase d → Pos d := fun j x =>
    gradient (Uj j) x.q - gradient U x.q
  have hUjsmooth (j : ℕ) : ContDiff ℝ ∞ (Uj j) := by
    simpa [Uj] using kineticCutoffSmoothedPotential_smooth U hLip ϑ
      hϑsmooth hϑcompact hϑnonneg hϑsymm hϑmass ρ hρ.le hϑsupport j
  have hUdiff := kineticCutoffPotential_differentiable_ae U hLip
  have hform (j : ℕ) : T j =ᵐ[volume]
      (fun x => deriv χ₀ (ham (Uj j) x / R) *
        inner ℝ x.p (gradient (fun q => Uj j q - U q) x.q) / R) := by
    filter_upwards [hUdiff] with x hx
    exact kineticCutoffTransportApproxFormula U (Uj j) x hx
      ((hUjsmooth j).differentiable (by norm_num) x.q) χ₀ hχsmooth R
  have hgradL2 := kineticCutoffPotentialGradientL2 U hLip K hK ϑ
    hϑsmooth hϑcompact hϑnonneg hϑsymm hϑmass ρ hρ hϑsupport
  have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
    exact continuous_fst.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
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
    have habs : |‖x.p‖| ≤ P₀ := by simpa only [Real.norm_eq_abs] using h
    rw [abs_of_nonneg (norm_nonneg _)] at habs
    dsimp [P]
    exact le_trans habs (le_max_right 1 P₀)
  have hderivCont : Continuous (deriv χ₀) :=
    hχsmooth.continuous_deriv (by norm_num)
  have hderivAbsCont : ContinuousOn (fun s : ℝ => |deriv χ₀ s|) (Icc 0 3) :=
    (continuous_abs.comp hderivCont).continuousOn
  obtain ⟨D₀, hD₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hderivAbsCont
  let D : ℝ := max 1 D₀
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hDbound : ∀ s, 0 ≤ s → |deriv χ₀ s| ≤ D := by
    intro s hs
    by_cases hs3 : s ≤ 3
    · have h := hD₀ s ⟨hs, hs3⟩
      have h' : |deriv χ₀ s| ≤ D₀ := by
        simpa [Real.norm_eq_abs] using h
      exact h'.trans (le_max_right 1 D₀)
    · have hs2 : 2 < s := by linarith
      rw [kineticCutoffProfileDeriv_zero χ₀ hχzero hs2]
      simp [D]
  let C : ℝ := D * P / R
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hTmeas (j : ℕ) : AEStronglyMeasurable (T j) volume := by
    have hFmeas : Measurable (fun x : Phase d =>
        deriv χ₀ (ham (Uj j) x / R) *
          inner ℝ x.p (gradient (fun q => Uj j q - U q) x.q) / R) := by
      have hgradmeas : Measurable
          (fun x : Phase d => gradient (fun q => Uj j q - U q) x.q) :=
        (TauCeti.measurable_gradient (fun q => Uj j q - U q)).comp hqcont.measurable
      have hhamcont : Continuous (ham (Uj j)) := by
        have hUjcont : Continuous (Uj j) := (hUjsmooth j).continuous
        fun_prop [ham]
      have henergy : Measurable (fun x : Phase d => ham (Uj j) x / R) :=
        (hhamcont.div_const R).measurable
      have hcoeff : Measurable (fun x : Phase d => deriv χ₀ (ham (Uj j) x / R)) :=
        (hderivCont.measurable.comp henergy)
      have hmoment : Measurable (fun x : Phase d =>
          inner ℝ x.p (gradient (fun q => Uj j q - U q) x.q)) := by
        exact hpcont.measurable.inner hgradmeas
      exact (hcoeff.mul hmoment).div_const R
    exact hFmeas.aestronglyMeasurable.congr (hform j).symm
  have hTzeroOutside (j : ℕ) (x : Phase d) (hx : x ∉ K) : T j x = 0 := by
    have hq := kineticCutoffGradQ_zero_outside (χRj j) K hK.isClosed
      (by simpa [χRj, Uj] using hKj j) x hx
    have hp := kineticCutoffGradP_zero_outside (χRj j) K hK.isClosed
      (by simpa [χRj, Uj] using hKj j) x hx
    unfold T GKEK.Internal.Cauchy.hamiltonianTransport at *
    rw [hq, hp]
    simp
  have hTsupp (j : ℕ) : (T j).support ⊆ K := by
    intro x hx
    by_contra hxK
    exact (Function.mem_support.mp hx) (hTzeroOutside j x hxK)
  have hgradErrMeas (j : ℕ) : Measurable (E j) := by
    exact ((TauCeti.measurable_gradient (Uj j)).sub
      (TauCeti.measurable_gradient U)).comp hqcont.measurable
  have hgradErrEq (j : ℕ) :
      (fun x : Phase d => gradient (fun q => Uj j q - U q) x.q) =ᵐ[volume]
        E j := by
    filter_upwards [hUdiff] with x hx
    change gradient (Uj j - U) x.q = E j x
    have hVdiff : DifferentiableAt ℝ (Uj j) x.q :=
      (hUjsmooth j).differentiable (by norm_num) x.q
    have hsub := TauCeti.gradient_sub hVdiff hx
    simpa [E, Pi.sub_apply] using hsub
  have hDens (j : ℕ) : ∀ᵐ x ∂(volume.restrict K),
      ‖T j x‖ ≤ ‖C * ‖E j x‖‖ := by
    filter_upwards [(hform j).filter_mono (ae_mono Measure.restrict_le_self),
      (hgradErrEq j).filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem hK.measurableSet] with x hformx hgradx hxK
    have henergy0 : 0 ≤ ham (Uj j) x / R := by
      rw [ham]
      exact div_nonneg (add_nonneg
        (kineticCutoffSmoothedPotential_nonneg U hU0 ϑ hϑnonneg j x.q)
        (by positivity)) hR.le
    have hderiv := hDbound (ham (Uj j) x / R) henergy0
    have hinner := abs_real_inner_le_norm x.p (E j x)
    have hcoeff : |deriv χ₀ (ham (Uj j) x / R) *
        inner ℝ x.p (E j x) / R| =
        |deriv χ₀ (ham (Uj j) x / R)| * |inner ℝ x.p (E j x)| / R := by
      rw [abs_div, abs_mul, abs_of_pos hR]
    have hbound : |deriv χ₀ (ham (Uj j) x / R) *
        inner ℝ x.p (E j x) / R| ≤ C * ‖E j x‖ := by
      rw [hcoeff]
      dsimp [C]
      rw [show (D * P / R) * ‖E j x‖ = (D * P * ‖E j x‖) / R by ring]
      apply (div_le_div_iff_of_pos_right hR).2
      calc
        |deriv χ₀ (ham (Uj j) x / R)| * |inner ℝ x.p (E j x)| ≤
            D * (P * ‖E j x‖) := by
          exact mul_le_mul hderiv (le_trans hinner
            (mul_le_mul_of_nonneg_right (hPbound x hxK) (norm_nonneg _)))
            (abs_nonneg _) hD
        _ = D * P * ‖E j x‖ := by ring
    have hbound' : |deriv χ₀ (ham (Uj j) x / R)| *
        |inner ℝ x.p (E j x)| / R ≤ C * ‖E j x‖ := by
      simpa [abs_div, abs_mul, abs_of_pos hR] using hbound
    rw [hformx, hgradx]
    simpa [Real.norm_eq_abs, abs_mul, abs_of_pos hR, abs_of_nonneg hC] using hbound'
  have hrestrictBound (j : ℕ) :
      eLpNorm (T j) 2 (volume.restrict K) ≤
        ENNReal.ofReal C * eLpNorm (E j) 2 (volume.restrict K) := by
    calc
      eLpNorm (T j) 2 (volume.restrict K) ≤
          eLpNorm (fun x => C * ‖E j x‖) 2 (volume.restrict K) :=
        eLpNorm_mono_ae (hTmeas j).restrict (hDens j)
      _ = ENNReal.ofReal C * eLpNorm (E j) 2 (volume.restrict K) := by
        have hsmul : (fun x : Phase d => C * ‖E j x‖) =
            C • (fun x => ‖E j x‖) := by
          funext x
          simp [smul_eq_mul]
        rw [hsmul, eLpNorm_const_smul, eLpNorm_norm _ (hgradErrMeas j).aestronglyMeasurable.restrict]
        simp [Real.eNorm_eq_ofReal, hC]
  have hglobalBound (j : ℕ) : eLpNorm (T j) 2 volume ≤
      ENNReal.ofReal C * eLpNorm (E j) 2 (volume.restrict K) := by
    rw [← eLpNorm_restrict_eq_of_support_subset (hTmeas j) (hTsupp j)]
    exact hrestrictBound j
  have hscaled : Tendsto
      (fun j : ℕ => ENNReal.ofReal C * eLpNorm (E j) 2 (volume.restrict K))
      atTop (𝓝 0) := by
    simpa [E, Uj, Real.eNorm_eq_ofReal, hC] using
      ENNReal.Tendsto.const_mul (a := ‖C‖ₑ) hgradL2 (Or.inr eNorm_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscaled
    (Eventually.of_forall fun j : ℕ =>
      (bot_le : (0 : ℝ≥0∞) ≤ eLpNorm (T j) 2 volume))
    (Eventually.of_forall hglobalBound)

private theorem kineticCutoffL2Holder {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f (2 : ℝ≥0∞) μ) (hg : MemLp g (2 : ℝ≥0∞) μ) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤
      (eLpNorm f (2 : ℝ≥0∞) μ).toReal * (eLpNorm g (2 : ℝ≥0∞) μ).toReal := by
  have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hf
  have hg' : MemLp g (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hg
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf' hg'
  have hfLp : lpNorm f (2 : ℝ≥0∞) μ =
      (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (p := (2 : ℝ≥0∞))
      (μ := μ) (by norm_num) (by norm_num) hf.aestronglyMeasurable]
    norm_num
  have hgLp : lpNorm g (2 : ℝ≥0∞) μ =
      (∫ x, ‖g x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (p := (2 : ℝ≥0∞))
      (μ := μ) (by norm_num) (by norm_num) hg.aestronglyMeasurable]
    norm_num
  calc
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ lpNorm f (2 : ℝ≥0∞) μ * lpNorm g (2 : ℝ≥0∞) μ := by
      rw [hfLp, hgLp]
      exact h
    _ = (eLpNorm f (2 : ℝ≥0∞) μ).toReal *
        (eLpNorm g (2 : ℝ≥0∞) μ).toReal := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]

private theorem kineticCutoffPairingL2 {d : ℕ}
    (ψ : Phase d → ℝ) (hψ : MemLp ψ 2 volume)
    (T : ℕ → Phase d → ℝ)
    (hconv : Tendsto (fun j : ℕ => eLpNorm (T j) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun j : ℕ => ∫ x, ψ x * T j x ∂volume) atTop (𝓝 0) := by
  have htoReal : Tendsto
      (fun j => (eLpNorm (T j) (2 : ℝ≥0∞) volume).toReal) atTop (𝓝 0) := by
    change Tendsto (ENNReal.toReal ∘ fun j => eLpNorm (T j) 2 volume)
      atTop (𝓝 (ENNReal.toReal 0))
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv
  have hproduct : Tendsto
      (fun j => (eLpNorm ψ (2 : ℝ≥0∞) volume).toReal *
        (eLpNorm (T j) (2 : ℝ≥0∞) volume).toReal) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul htoReal)
  have hTmem : ∀ᶠ j : ℕ in atTop, MemLp (T j) (2 : ℝ≥0∞) volume := by
    have hlt := (tendsto_order.1 hconv).2 1 (by norm_num)
    filter_upwards [hlt] with j hj
    rw [memLp_iff]
    exact lt_trans hj (by norm_num)
  have hdist (j : ℕ) (hj : MemLp (T j) (2 : ℝ≥0∞) volume) :
      dist (∫ x, ψ x * T j x ∂volume) 0 ≤
        (eLpNorm ψ (2 : ℝ≥0∞) volume).toReal *
          (eLpNorm (T j) (2 : ℝ≥0∞) volume).toReal := by
    have hint : Integrable (fun x => ψ x * T j x) volume :=
      memLp_one_iff_integrable.mp
        (MemLp.mul (hpqr := ENNReal.HolderConjugate.instTwoTwo) hψ hj)
    calc
      dist (∫ x, ψ x * T j x ∂volume) 0 =
          |∫ x, ψ x * T j x ∂volume| := by rw [Real.dist_eq]; simp
      _ = ‖∫ x, ψ x * T j x ∂volume‖ := by
        rw [Real.norm_eq_abs]
      _ ≤ ∫ x, ‖ψ x * T j x‖ ∂volume := norm_integral_le_integral_norm _
      _ = ∫ x, ‖ψ x‖ * ‖T j x‖ ∂volume := by
        congr 1
        funext x
        rw [norm_mul]
      _ ≤ _ := kineticCutoffL2Holder hψ hj
  apply Metric.tendsto_nhds.2
  intro δ hδ
  filter_upwards [hTmem, hproduct.eventually (Iio_mem_nhds hδ)] with j hj hprod
  exact (hdist j hj).trans_lt hprod


/-- The monotonicity and large-radius limit clauses of equation
(ca:eq:kinetic-cutoff-approximation). -/
theorem kineticCutoffApproximationProfileLimits {d : ℕ}
    (U : Pos d → ℝ) (hU0 : ∀ q, 0 ≤ U q)
    (χ₀ : ℝ → ℝ) (hχmono : Antitone χ₀)
    (hχone : ∀ s, s ∈ Icc (0 : ℝ) 1 → χ₀ s = 1) :
    (∀ x, MonotoneOn (fun R : ℝ => GKEK.hamiltonianCutoff χ₀ U R x) (Ioi 0)) ∧
      ∀ x, Tendsto (fun R : ℝ => GKEK.hamiltonianCutoff χ₀ U R x)
        atTop (𝓝 1) := by
  constructor
  · intro x R₁ hR₁ R₂ hR₂ hR
    have hH : 0 ≤ ham U x := by
      rw [ham]
      exact add_nonneg (hU0 x.q) (by positivity)
    have harg : ham U x / R₂ ≤ ham U x / R₁ := by
      rw [div_le_div_iff₀ hR₂ hR₁]
      exact mul_le_mul_of_nonneg_left hR hH
    exact hχmono harg
  · intro x
    have hH : 0 ≤ ham U x := by
      rw [ham]
      exact add_nonneg (hU0 x.q) (by positivity)
    have hEq : ∀ᶠ R : ℝ in atTop,
        GKEK.hamiltonianCutoff χ₀ U R x = 1 := by
      filter_upwards [eventually_ge_atTop (max (ham U x) 1)] with R hR
      have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hR)
      have harg0 : 0 ≤ ham U x / R := div_nonneg hH hRpos.le
      have harg1 : ham U x / R ≤ 1 := (div_le_one hRpos).2 (le_trans (le_max_left _ _) hR)
      rw [GKEK.hamiltonianCutoff, hχone _ ⟨harg0, harg1⟩]
    have hEq' : (fun _ : ℝ => (1 : ℝ)) =ᶠ[atTop]
        (fun R : ℝ => GKEK.hamiltonianCutoff χ₀ U R x) := by
      filter_upwards [hEq] with R hR
      exact hR.symm
    exact Tendsto.congr' hEq' tendsto_const_nhds

/-- Smooth energy-cutoff approximation with a common compact support, equation
(ca:eq:kinetic-cutoff-approximation). -/
theorem kineticCutoffApproximation {d : ℕ} (hd : 1 ≤ d)
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (χ₀ : ℝ → ℝ)
    (hχsmooth : ContDiff ℝ ∞ χ₀) (hχmono : Antitone χ₀)
    (hχrange : ∀ s, 0 ≤ s → 0 ≤ χ₀ s ∧ χ₀ s ≤ 1)
    (hχone : ∀ s, s ∈ Icc (0 : ℝ) 1 → χ₀ s = 1)
    (hχzero : ∀ s, 2 ≤ s → χ₀ s = 0)
    (ϑ : Pos d → ℝ) (hϑsmooth : ContDiff ℝ ∞ ϑ)
    (hϑcompact : HasCompactSupport ϑ) (hϑnonneg : ∀ q, 0 ≤ ϑ q)
    (hϑsymm : ∀ q, ϑ (-q) = ϑ q)
    (hϑmass : ∫ q, ϑ q ∂volume = 1) (R : ℝ) (hR : 0 < R) :
    let χR := fun x => GKEK.hamiltonianCutoff χ₀ U R x
    let Uj : ℕ → Pos d → ℝ := fun j =>
      smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
    let χRj : ℕ → Phase d → ℝ := fun j x =>
      GKEK.hamiltonianCutoff χ₀ (Uj j) R x
    ∃ K : Set (Phase d), IsCompact K ∧ tsupport χR ⊆ K ∧
      (∀ j, tsupport (χRj j) ⊆ K ∧ GKEK.IsPhaseTest (χRj j)) ∧
      (∀ j x, χRj j x = χ₀ (ham (Uj j) x / R)) ∧
      UniformlyConverges χRj χR ∧
      UniformlyConverges
        (fun j x => ‖GKEK.gradP (fun z => χRj j z.2) (0, x) -
          GKEK.gradP (fun z => χR z.2) (0, x)‖) (fun _ => 0) ∧
      (∀ᵐ x ∂volume,
        GKEK.Internal.Cauchy.hamiltonianTransport U (fun z => χR z.2) (0, x) = 0) ∧
      (∀ j, ∀ᵐ x ∂volume,
        GKEK.Internal.Cauchy.hamiltonianTransport U (fun z => χRj j z.2) (0, x) =
          deriv χ₀ (ham (Uj j) x / R) *
            inner ℝ x.p (gradient (fun q => Uj j q - U q) x.q) / R) ∧
      Tendsto (fun j : ℕ => eLpNorm
        (fun x => GKEK.Internal.Cauchy.hamiltonianTransport U
          (fun z => χRj j z.2) (0, x)) 2 volume) atTop (𝓝 0) ∧
      (∀ ψ : Phase d → ℝ, GKEK.IsPhaseTest ψ → tsupport ψ ⊆ K →
        Tendsto (fun j : ℕ => ∫ x, ψ x *
          GKEK.Internal.Cauchy.hamiltonianTransport U
            (fun z => χRj j z.2) (0, x) ∂volume) atTop (𝓝 0)) ∧
      (∀ x, MonotoneOn (fun R : ℝ => GKEK.hamiltonianCutoff χ₀ U R x) (Ioi 0)) ∧
      ∀ x, Tendsto (fun R : ℝ => GKEK.hamiltonianCutoff χ₀ U R x) atTop (𝓝 1) := by
  dsimp
  have _sourceGuards : 1 ≤ d ∧ 0 < γ ∧ 0 < ε ∧
      (∀ s, 0 ≤ s → 0 ≤ χ₀ s ∧ χ₀ s ≤ 1) :=
    ⟨hd, hγ, hε, hχrange⟩
  let χR : Phase d → ℝ := fun x => GKEK.hamiltonianCutoff χ₀ U R x
  let Uj : ℕ → Pos d → ℝ := fun j =>
    smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
  let χRj : ℕ → Phase d → ℝ := fun j x =>
    GKEK.hamiltonianCutoff χ₀ (Uj j) R x
  let T : ℕ → Phase d → ℝ := fun j x =>
    GKEK.Internal.Cauchy.hamiltonianTransport U (fun z => χRj j z.2) (0, x)
  obtain ⟨K, hK, hKU, hKj⟩ := kineticCutoffApproximationCompactSupport
    U hLip hU0 hConf χ₀ hχsmooth hχzero ϑ hϑsmooth hϑcompact
    hϑnonneg hϑsymm hϑmass R hR
  obtain ⟨ρ, hρ, hϑsupport⟩ :=
    hϑcompact.isCompact.isBounded.subset_closedBall_lt 0 (0 : Pos d)
  have hvalue : ∀ j x, χRj j x = χ₀ (ham (Uj j) x / R) := by
    intro j x
    rfl
  have huniform : UniformlyConverges χRj χR := by
    simpa [χR, χRj, Uj] using kineticCutoffApproximationUniform
      U hLip hU0 hConf χ₀ hχsmooth hχzero ϑ hϑsmooth hϑcompact
      hϑnonneg hϑsymm hϑmass R hR
  have hmomentum : UniformlyConverges
      (fun j x => ‖GKEK.gradP (fun z => χRj j z.2) (0, x) -
        GKEK.gradP (fun z => χR z.2) (0, x)‖) (fun _ => 0) := by
    simpa [χR, χRj, Uj] using kineticCutoffApproximationMomentumGradientUniform
      U hLip hU0 hConf χ₀ hχsmooth hχzero ϑ hϑsmooth hϑcompact
      hϑnonneg hϑsymm hϑmass R hR
  have hzero : ∀ᵐ x ∂volume,
      GKEK.Internal.Cauchy.hamiltonianTransport U (fun z => χR z.2) (0, x) = 0 := by
    filter_upwards [kineticCutoffPotential_differentiable_ae U hLip] with x hx
    exact kineticCutoffTransportZeroAtDifferentiability U x hx χ₀ hχsmooth R
  have hUjsmooth (j : ℕ) : ContDiff ℝ ∞ (Uj j) := by
    simpa [Uj] using kineticCutoffSmoothedPotential_smooth U hLip ϑ
      hϑsmooth hϑcompact hϑnonneg hϑsymm hϑmass ρ hρ.le hϑsupport j
  have hformula : ∀ j, ∀ᵐ x ∂volume,
      GKEK.Internal.Cauchy.hamiltonianTransport U (fun z => χRj j z.2) (0, x) =
        deriv χ₀ (ham (Uj j) x / R) *
          inner ℝ x.p (gradient (fun q => Uj j q - U q) x.q) / R := by
    intro j
    filter_upwards [kineticCutoffPotential_differentiable_ae U hLip] with x hx
    exact kineticCutoffTransportApproxFormula U (Uj j) x hx
      ((hUjsmooth j).differentiable (by norm_num) x.q) χ₀ hχsmooth R
  have hL2 : Tendsto (fun j : ℕ => eLpNorm (T j) 2 volume) atTop (𝓝 0) := by
    simpa [T, χRj, Uj] using kineticCutoffTransportL2 U hLip hU0 K hK
      χ₀ hχsmooth hχzero R hR ϑ hϑsmooth hϑcompact hϑnonneg hϑsymm hϑmass
      ρ hρ hϑsupport (fun j : ℕ => (hKj j).1)
  have hpair : ∀ ψ : Phase d → ℝ, GKEK.IsPhaseTest ψ → tsupport ψ ⊆ K →
      Tendsto (fun j : ℕ => ∫ x, ψ x * T j x ∂volume) atTop (𝓝 0) := by
    intro ψ hψ _hψK
    have hψmem : MemLp ψ 2 volume :=
      hψ.1.continuous.memLp_of_hasCompactSupport hψ.2
    exact kineticCutoffPairingL2 ψ hψmem T hL2
  have hprofile := kineticCutoffApproximationProfileLimits U hU0 χ₀ hχmono hχone
  refine ⟨K, hK, ?_⟩
  refine ⟨?_, ?_⟩
  · simpa [χR] using hKU
  refine ⟨?_, ?_⟩
  · intro j
    simpa [χRj, Uj] using hKj j
  refine ⟨?_, ?_⟩
  · simpa [χRj, Uj] using hvalue
  refine ⟨?_, ?_⟩
  · simpa [χR, χRj, Uj] using huniform
  refine ⟨?_, ?_⟩
  · simpa [χR, χRj, Uj] using hmomentum
  refine ⟨?_, ?_⟩
  · simpa [T, χR] using hzero
  refine ⟨?_, ?_⟩
  · simpa [T, χRj, Uj] using hformula
  refine ⟨?_, ?_⟩
  · exact hL2
  refine ⟨?_, ?_⟩
  · intro ψ hψ hψK
    simpa [T] using hpair ψ hψ hψK
  exact hprofile

end GKEK.Internal.Cauchy

end
