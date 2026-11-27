/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcEqIbp.CompactC2WeightedIbp

/-!
# Localized weighted integration by parts for the Lions argument
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology Function
open scoped ENNReal Laplacian ContDiff

namespace GKEK.Internal.Cauchy

private theorem phaseTestCutoff {d : ℕ} (χ : GKEK.Phase d → ℝ)
    (hχ : GKEK.IsPhaseTest χ) :
    ∃ η : GKEK.Phase d → ℝ,
      GKEK.IsPhaseTest η ∧
      (∀ x ∈ tsupport χ, η x = 1) ∧
      (∀ x ∈ tsupport χ, fderiv ℝ η x = 0) ∧
      ∃ V : Set (GKEK.Phase d), IsOpen V ∧ tsupport χ ⊆ V ∧ ∀ x ∈ V, η x = 1 := by
  let K : Set (GKEK.Phase d) := tsupport χ
  have hK : IsCompact K := hχ.2
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : GKEK.Phase d)
  let R : ℝ := max r 1
  have hR : 0 < R := by dsimp [R]; exact lt_of_lt_of_le zero_lt_one (le_max_right r 1)
  have hKball : K ⊆ Metric.closedBall (0 : GKEK.Phase d) R := by
    intro x hx
    apply Metric.mem_closedBall.mpr
    exact (Metric.mem_ball.mp (hr hx)).le.trans (le_max_left r 1)
  have hKopen : K ⊆ Metric.ball (0 : GKEK.Phase d) R := by
    intro x hx
    apply Metric.mem_ball.mpr
    exact (Metric.mem_ball.mp (hr hx)).trans_le (le_max_left r 1)
  have hopen : IsOpen (Metric.ball (0 : GKEK.Phase d) (R + 1)) := Metric.isOpen_ball
  have hopenR : IsOpen (Metric.ball (0 : GKEK.Phase d) R) := Metric.isOpen_ball
  have hclosed : IsClosed (Metric.closedBall (0 : GKEK.Phase d) R) := Metric.isClosed_closedBall
  have hsub : Metric.closedBall (0 : GKEK.Phase d) R ⊆
      Metric.ball (0 : GKEK.Phase d) (R + 1) :=
    Metric.closedBall_subset_ball (by linarith)
  obtain ⟨η, hηcd, -, hηsupp, hηone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hopen hclosed hsub
  have hηcompact : HasCompactSupport η := by
    change IsCompact (closure (support η))
    rw [hηsupp]
    exact (isCompact_closedBall (0 : GKEK.Phase d) (R + 1)).of_isClosed_subset
      isClosed_closure (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
  refine ⟨η, ⟨hηcd, hηcompact⟩, ?_, ?_, ?_⟩
  · intro x hx
    exact (hηone x).1 (hKball hx)
  · intro x hx
    have hxball : x ∈ Metric.ball (0 : GKEK.Phase d) R := by
      apply Metric.mem_ball.mpr
      exact (Metric.mem_ball.mp (hr hx)).trans_le (le_max_left r 1)
    have heq : η =ᶠ[𝓝 x] (fun _ : GKEK.Phase d => (1 : ℝ)) := by
      filter_upwards [hopenR.mem_nhds hxball] with y hy
      exact (hηone y).1 (Metric.mem_closedBall.mpr hy.le)
    rw [heq.fderiv_eq]
    simp
  · refine ⟨Metric.ball 0 R, hopenR, hKopen, ?_⟩
    intro x hx
    exact (hηone x).1 (Metric.mem_closedBall.mpr hx.le)

private theorem stationaryGenerator_congr_of_eventuallyEq {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (f g : GKEK.Phase d → ℝ)
    (x : GKEK.Phase d) (hf : ContDiffAt ℝ 2 f x)
    (heq : f =ᶠ[𝓝 x] g) :
    GKEK.generator U γ ε (fun z => f z.2) (0, x) =
      GKEK.generator U γ ε (fun z => g z.2) (0, x) := by
  have hder := lionsStationaryDerivatives_congr f g x hf heq
  unfold GKEK.generator
  rw [hder.1, hder.2.1, hder.2.2]

private theorem stationaryAdjoint_zero_off_tsupport {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (χ : GKEK.Phase d → ℝ)
    (hχ : ContDiff ℝ 2 χ) (x : GKEK.Phase d) (hx : x ∉ tsupport χ) :
    GKEK.adjOp U γ ε (fun z => χ z.2) (0, x) = 0 := by
  have hzero : χ =ᶠ[𝓝 x] (fun _ : GKEK.Phase d => (0 : ℝ)) := by
    rw [notMem_tsupport_iff_eventuallyEq] at hx
    exact hx
  have hder := lionsStationaryDerivatives_congr χ (fun _ => (0 : ℝ)) x
    hχ.contDiffAt hzero
  unfold GKEK.adjOp
  rw [hder.1, hder.2.1, hder.2.2]
  simp [GKEK.gradQ, GKEK.gradP, GKEK.lapP]

/-- The localized weighted integration by parts identity and conservation of the Gibbs adjoint, the
localized weighted integration by parts. -/
theorem lionsWeightedIntegrationByParts {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (a χ : GKEK.Phase d → ℝ)
    (ha : ContDiff ℝ 2 a) (hχ : GKEK.IsPhaseTest χ) :
    (∫ x, χ x * GKEK.generator U γ ε (fun z => a z.2) (0, x)
        ∂GKEK.gibbs U ε =
      ∫ x, a x * GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
        ∂GKEK.gibbs U ε) ∧
    ∫ x, GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
      ∂GKEK.gibbs U ε = 0 := by
  obtain ⟨η, hηtest, hηone, _hηderiv, V, hVopen, hKV, hηV⟩ :=
    phaseTestCutoff χ hχ
  let f : GKEK.Phase d → ℝ := fun x => a x * η x
  have hfC2 : GKEK.IsPhaseC2Test f := by
    refine ⟨?_, ?_⟩
    · change ContDiff ℝ 2 (fun x => a x * η x)
      exact ha.mul (hηtest.1.of_le (by norm_num))
    · change HasCompactSupport (fun x => a x * η x)
      exact hηtest.2.mul_left
  have hcompact := lionsCompactC2WeightedIbp U γ ε hγ hε hLip f χ hfC2 hχ
  have haC2 : ContDiff ℝ 2 χ := hχ.1.of_le (by norm_num)
  have hAdjSupport : ∀ x ∉ tsupport χ,
      GKEK.adjOp U γ ε (fun z => χ z.2) (0, x) = 0 :=
    fun x hx => stationaryAdjoint_zero_off_tsupport U γ ε χ haC2 x hx
  have hleft :
      ∫ x, χ x * GKEK.generator U γ ε (fun z => a z.2) (0, x)
        ∂GKEK.gibbs U ε =
      ∫ x, χ x * GKEK.generator U γ ε (fun z => f z.2) (0, x)
        ∂GKEK.gibbs U ε := by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hχx : χ x = 0
    · simp [hχx]
    · have hxK : x ∈ tsupport χ := subset_tsupport χ (Function.mem_support.mpr hχx)
      have hlocal : f =ᶠ[𝓝 x] a := by
        filter_upwards [hVopen.mem_nhds (hKV hxK)] with y hy
        simp [f, hηV y hy]
      have hgen := stationaryGenerator_congr_of_eventuallyEq U γ ε a f x
        ha.contDiffAt hlocal.symm
      exact congrArg (fun y : ℝ => χ x * y) hgen
  have hright :
      ∫ x, f x * GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
        ∂GKEK.gibbs U ε =
      ∫ x, a x * GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
        ∂GKEK.gibbs U ε := by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hxK : x ∈ tsupport χ
    · simp [f, hηone x hxK]
    · simp [f, hAdjSupport x hxK]
  have hfirst := hleft.trans (hcompact.trans hright)
  have hcutGenerator :
      ∫ x, χ x * GKEK.generator U γ ε (fun z => η z.2) (0, x)
        ∂GKEK.gibbs U ε = 0 := by
    calc
      _ = ∫ _x, (0 : ℝ) ∂GKEK.gibbs U ε := by
        apply integral_congr_ae
        filter_upwards with x
        by_cases hχx : χ x = 0
        · simp [hχx]
        · have hxK : x ∈ tsupport χ := subset_tsupport χ (Function.mem_support.mpr hχx)
          have hlocal : η =ᶠ[𝓝 x] (fun _ : GKEK.Phase d => (1 : ℝ)) := by
            filter_upwards [hVopen.mem_nhds (hKV hxK)] with y hy
            exact hηV y hy
          have hgen := stationaryGenerator_congr_of_eventuallyEq U γ ε η
            (fun _ => (1 : ℝ)) x (hηtest.1.of_le (by norm_num)).contDiffAt hlocal
          rw [hgen]
          simp [GKEK.generator, GKEK.gradQ, GKEK.gradP, GKEK.lapP]
      _ = 0 := by simp
  have hadjSmooth := lionsSmoothWeightedAdjoint U γ ε hγ hε hLip η χ hηtest hχ
  have hcutAdjoint :
      ∫ x, η x * GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
        ∂GKEK.gibbs U ε = 0 := by
    calc
      _ = ∫ x, χ x * GKEK.generator U γ ε (fun z => η z.2) (0, x)
          ∂GKEK.gibbs U ε := hadjSmooth.symm
      _ = 0 := hcutGenerator
  have hremoveCutoff :
      ∫ x, GKEK.adjOp U γ ε (fun z => χ z.2) (0, x) ∂GKEK.gibbs U ε =
        ∫ x, η x * GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
          ∂GKEK.gibbs U ε := by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hxK : x ∈ tsupport χ
    · simp [hηone x hxK]
    · simp [hAdjSupport x hxK]
  exact ⟨hfirst, hremoveCutoff.trans hcutAdjoint⟩

end GKEK.Internal.Cauchy

end
