/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqPdeK1CoreEnergyWeightedIbp
public import GeometricKineticEK.Helper.Cauchy.LcEqIbp.StationaryGibbsOperatorCompactBounds

/-!
# Smooth weighted adjoint identity for the Lions argument
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff Laplacian

namespace GKEK.Internal.Cauchy

/-- The smooth weighted adjoint identity, a step in the proof of the localized weighted integration
by parts. -/
theorem lionsSmoothWeightedAdjoint {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (f χ : GKEK.Phase d → ℝ)
    (hf : GKEK.IsPhaseTest f) (hχ : GKEK.IsPhaseTest χ) :
    ∫ x, χ x * GKEK.generator U γ ε (fun z => f z.2) (0, x)
        ∂GKEK.gibbs U ε =
      ∫ x, f x * GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
        ∂GKEK.gibbs U ε := by
  let T : (GKEK.Phase d → ℝ) → GKEK.Phase d → ℝ := fun g x =>
    hamiltonianTransport U (fun z => g z.2) (0, x)
  let M : (GKEK.Phase d → ℝ) → GKEK.Phase d → ℝ := fun g x =>
    γ * ε * GKEK.lapP (fun z => g z.2) (0, x) -
      γ * inner ℝ x.p (GKEK.gradP (fun z => g z.2) (0, x))
  have hGen (g : GKEK.Phase d → ℝ) (x : GKEK.Phase d) :
      GKEK.generator U γ ε (fun z => g z.2) (0, x) = T g x + M g x := by
    simp only [GKEK.generator, T, M, hamiltonianTransport]
    rw [inner_add_left, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]
    ring
  have hAdj (g : GKEK.Phase d → ℝ) (x : GKEK.Phase d) :
      GKEK.adjOp U γ ε (fun z => g z.2) (0, x) = -T g x + M g x := by
    simp only [GKEK.adjOp, T, M, hamiltonianTransport]
    rw [inner_sub_left, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]
    ring
  let K : Set (GKEK.Phase d) := tsupport f ∪ tsupport χ
  have hK : IsCompact K := hf.2.union hχ.2
  have hfsupport : Function.support f ⊆ K :=
    subset_tsupport f |>.trans Set.subset_union_left
  have hχsupport : Function.support χ ⊆ K :=
    subset_tsupport χ |>.trans Set.subset_union_right
  obtain ⟨_hfinite, ⟨_C, _hC, hBounds⟩⟩ :=
    lionsStationaryGibbsOperator_compactBounds U γ ε hγ hε hLip K hK
  have hfcont : Continuous f := hf.1.continuous
  have hχcont : Continuous χ := hχ.1.continuous
  have hχGenf : Integrable
      (fun x => χ x * GKEK.generator U γ ε (fun z => f z.2) (0, x))
      (GKEK.gibbs U ε) := by
    simpa [GKEK.gibbsAdjointTestOperator] using
      (hBounds .adjoint f (hf.1.of_le (by norm_num))).2.2 χ hχcont
        (Or.inl hχsupport)
  have hχAdjf : Integrable
      (fun x => χ x * GKEK.adjOp U γ ε (fun z => f z.2) (0, x))
      (GKEK.gibbs U ε) := by
    simpa [GKEK.gibbsAdjointTestOperator] using
      (hBounds .forward f (hf.1.of_le (by norm_num))).2.2 χ hχcont
        (Or.inl hχsupport)
  have hfGenχ : Integrable
      (fun x => f x * GKEK.generator U γ ε (fun z => χ z.2) (0, x))
      (GKEK.gibbs U ε) := by
    simpa [GKEK.gibbsAdjointTestOperator] using
      (hBounds .adjoint χ (hχ.1.of_le (by norm_num))).2.2 f hfcont
        (Or.inl hfsupport)
  have hfAdjχ : Integrable
      (fun x => f x * GKEK.adjOp U γ ε (fun z => χ z.2) (0, x))
      (GKEK.gibbs U ε) := by
    simpa [GKEK.gibbsAdjointTestOperator] using
      (hBounds .forward χ (hχ.1.of_le (by norm_num))).2.2 f hfcont
        (Or.inl hfsupport)
  have hχTf : Integrable (fun x => χ x * T f x) (GKEK.gibbs U ε) := by
    have hEq : (fun x => χ x * T f x) =
        fun x => (1 / 2 : ℝ) *
          (χ x * GKEK.generator U γ ε (fun z => f z.2) (0, x) -
            χ x * GKEK.adjOp U γ ε (fun z => f z.2) (0, x)) := by
      funext x
      rw [hGen, hAdj]
      ring
    rw [hEq]
    simpa only [smul_eq_mul, Pi.sub_apply] using
      (hχGenf.sub hχAdjf).const_mul (1 / 2 : ℝ)
  have hχMf : Integrable (fun x => χ x * M f x) (GKEK.gibbs U ε) := by
    have hEq : (fun x => χ x * M f x) =
        fun x => (1 / 2 : ℝ) *
          (χ x * GKEK.generator U γ ε (fun z => f z.2) (0, x) +
            χ x * GKEK.adjOp U γ ε (fun z => f z.2) (0, x)) := by
      funext x
      rw [hGen, hAdj]
      ring
    rw [hEq]
    simpa only [smul_eq_mul, Pi.add_apply] using
      (hχGenf.add hχAdjf).const_mul (1 / 2 : ℝ)
  have hfTχ : Integrable (fun x => f x * T χ x) (GKEK.gibbs U ε) := by
    have hEq : (fun x => f x * T χ x) =
        fun x => (1 / 2 : ℝ) *
          (f x * GKEK.generator U γ ε (fun z => χ z.2) (0, x) -
            f x * GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)) := by
      funext x
      rw [hGen, hAdj]
      ring
    rw [hEq]
    simpa only [smul_eq_mul, Pi.sub_apply] using
      (hfGenχ.sub hfAdjχ).const_mul (1 / 2 : ℝ)
  have hfMχ : Integrable (fun x => f x * M χ x) (GKEK.gibbs U ε) := by
    have hEq : (fun x => f x * M χ x) =
        fun x => (1 / 2 : ℝ) *
          (f x * GKEK.generator U γ ε (fun z => χ z.2) (0, x) +
            f x * GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)) := by
      funext x
      rw [hGen, hAdj]
      ring
    rw [hEq]
    simpa only [smul_eq_mul, Pi.add_apply] using
      (hfGenχ.add hfAdjχ).const_mul (1 / 2 : ℝ)
  have hTransport :=
    pdeK1CoreEnergyWeightedIbp U γ ε hγ hε hLip χ f hχ hf
  have hTransportReverse :=
    pdeK1CoreEnergyWeightedIbp U γ ε hγ hε hLip f χ hf hχ
  have hMomentum :
      ∫ x, χ x * M f x ∂GKEK.gibbs U ε =
        ∫ x, f x * M χ x ∂GKEK.gibbs U ε := by
    change ∫ x, χ x * (γ * ε * GKEK.lapP (fun z => f z.2) (0, x) -
        γ * inner ℝ x.p (GKEK.gradP (fun z => f z.2) (0, x))) ∂GKEK.gibbs U ε =
      ∫ x, f x * (γ * ε * GKEK.lapP (fun z => χ z.2) (0, x) -
        γ * inner ℝ x.p (GKEK.gradP (fun z => χ z.2) (0, x))) ∂GKEK.gibbs U ε
    have hInner :
        ∫ x, inner ℝ (GKEK.gradP (fun z => χ z.2) (0, x))
          (GKEK.gradP (fun z => f z.2) (0, x)) ∂GKEK.gibbs U ε =
        ∫ x, inner ℝ (GKEK.gradP (fun z => f z.2) (0, x))
          (GKEK.gradP (fun z => χ z.2) (0, x)) ∂GKEK.gibbs U ε := by
      apply integral_congr_ae
      filter_upwards with x
      exact real_inner_comm _ _
    rw [hTransport.2, hTransportReverse.2, hInner]
  have hLeft :
      ∫ x, χ x * GKEK.generator U γ ε (fun z => f z.2) (0, x)
          ∂GKEK.gibbs U ε =
        ∫ x, χ x * T f x ∂GKEK.gibbs U ε +
          ∫ x, χ x * M f x ∂GKEK.gibbs U ε := by
    calc
      _ = ∫ x, (χ x * T f x + χ x * M f x) ∂GKEK.gibbs U ε := by
        apply integral_congr_ae
        filter_upwards with x
        rw [hGen]
        ring
      _ = _ := integral_add hχTf hχMf
  have hfNegTχ : Integrable (fun x => f x * (-T χ x)) (GKEK.gibbs U ε) := by
    have hEq : (fun x => f x * (-T χ x)) = fun x => -(f x * T χ x) := by
      funext x
      ring
    rw [hEq]
    exact hfTχ.neg
  have hRight :
      ∫ x, f x * GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
          ∂GKEK.gibbs U ε =
        -∫ x, f x * T χ x ∂GKEK.gibbs U ε +
          ∫ x, f x * M χ x ∂GKEK.gibbs U ε := by
    calc
      _ = ∫ x, (f x * (-T χ x) + f x * M χ x) ∂GKEK.gibbs U ε := by
        apply integral_congr_ae
        filter_upwards with x
        rw [hAdj]
        ring
      _ = _ := by
        rw [integral_add hfNegTχ hfMχ]
        have hNeg : (fun x => f x * (-T χ x)) = fun x => -(f x * T χ x) := by
          funext x
          ring
        rw [hNeg, integral_neg]
  calc
    _ = ∫ x, χ x * T f x ∂GKEK.gibbs U ε +
        ∫ x, χ x * M f x ∂GKEK.gibbs U ε := hLeft
    _ = -∫ x, f x * T χ x ∂GKEK.gibbs U ε +
        ∫ x, f x * M χ x ∂GKEK.gibbs U ε := by
      rw [hTransport.1, hMomentum]
    _ = _ := hRight.symm

end GKEK.Internal.Cauchy

end
