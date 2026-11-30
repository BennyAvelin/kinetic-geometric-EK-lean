/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CgEqTiltedTail
public import GeometricKineticEK.Helper.Examples.Std.StdEuclideanFinZeroVolume
public import GeometricKineticEK.Helper.Examples.Std.StdGaussianIntegralPosdef

/-!
# Transverse Gaussian integral on a fixed ellipsoid
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Asymptotics Matrix

namespace GKEK.Internal.Examples.Cusp

private theorem transverseQuadForm_nonneg {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    (hQ : Q.PosDef) (x : EuclideanSpace ℝ (Fin N)) :
    0 ≤ GKEK.quadForm Q x := by
  unfold GKEK.quadForm
  have hx : 0 ≤ x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) := by
    simpa using hQ.posSemidef.dotProduct_mulVec_nonneg x.ofLp
  positivity

private theorem transverseQuadForm_continuous {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) :
    Continuous (GKEK.quadForm Q) := by
  change Continuous (fun x : EuclideanSpace ℝ (Fin N) =>
    (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)))
  fun_prop

private theorem transverseQuadForm_convex {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    (hQ : Q.PosDef) : ConvexOn ℝ univ (GKEK.quadForm Q) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hsymm : Q.IsSymm := by
    change Q.transpose = Q
    exact hQ.isHermitian.eq
  have hmix : GKEK.quadForm Q (a • x + b • y) =
      a * GKEK.quadForm Q x + b * GKEK.quadForm Q y -
        a * b * GKEK.quadForm Q (x - y) := by
    rw [GKEK.quadForm, GKEK.quadForm, GKEK.quadForm, GKEK.quadForm]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      add_dotProduct, sub_dotProduct, smul_dotProduct,
      dotProduct_add, dotProduct_sub, dotProduct_smul]
    rw [hsymm.dotProduct_mulVec_comm (x := x.ofLp) (y := y.ofLp)]
    rw [show b = 1 - a by linarith]
    ring
  rw [hmix]
  have hqxy := transverseQuadForm_nonneg Q hQ (x - y)
  have habq : 0 ≤ a * b * GKEK.quadForm Q (x - y) :=
    mul_nonneg (mul_nonneg ha hb) hqxy
  simpa only [smul_eq_mul] using
    (sub_le_self (a * GKEK.quadForm Q x + b * GKEK.quadForm Q y) habq)

private theorem transverseGaussianDecay (c : ℝ) (hc : 0 < c) :
    Tendsto (fun ε : ℝ => Real.exp (-c / ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hinv : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero
  have harg : Tendsto (fun ε : ℝ => c / ε) (𝓝[>] (0 : ℝ)) atTop := by
    simpa only [div_eq_mul_inv] using hinv.const_mul_atTop' hc
  have hdecay := Real.tendsto_exp_neg_atTop_nhds_zero.comp harg
  change Tendsto (fun ε : ℝ => Real.exp (-(c / ε))) (𝓝[>] (0 : ℝ)) (𝓝 0) at hdecay
  convert hdecay using 1
  ext ε
  rw [neg_div]

/-- The transverse gaussian step in the proof of Corollary (sh:cor:cusp-time). The fixed ellipsoid
has the same Gaussian equivalent as the full transverse space. The zero-dimensional case also has
unit mass and empty determinant one. -/
theorem cuspTimeTransverseGaussian (N : ℕ) (Qp : Matrix (Fin N) (Fin N) ℝ)
    (hQp : Qp.PosDef) (rstar : ℝ) (hrstar : 0 < rstar) :
    ((fun ε => ∫ y in {y : EuclideanSpace ℝ (Fin N) |
        GKEK.quadForm Qp y < rstar}, Real.exp (-GKEK.quadForm Qp y / ε) ∂volume) ~[
          𝓝[>] (0 : ℝ)] (fun ε => (2 * Real.pi * ε) ^ ((N : ℝ) / 2) / Real.sqrt Qp.det)) ∧
      (N = 0 → ∀ ε > 0,
        (∫ y in {y : EuclideanSpace ℝ (Fin N) |
          GKEK.quadForm Qp y < rstar}, Real.exp (-GKEK.quadForm Qp y / ε) ∂volume) = 1 ∧
          Qp.det = 1) := by
  let f : EuclideanSpace ℝ (Fin N) → ℝ := GKEK.quadForm Qp
  let S : Set (EuclideanSpace ℝ (Fin N)) := {y | f y < rstar}
  let high : Set (EuclideanSpace ℝ (Fin N)) := {y | rstar / 2 < f y}
  let I : ℝ → ℝ := fun ε => ∫ y in S, Real.exp (-f y / ε)
  let Z : ℝ → ℝ := fun ε => ∫ y, Real.exp (-f y / ε)
  let T : ℝ → ℝ := fun ε => ∫ y in Sᶜ, Real.exp (-f y / ε)
  let F : ℝ → ℝ := fun ε => Real.rpow (2 * Real.pi * ε) ((N : ℝ) / 2) /
    Real.sqrt Qp.det
  have hfcont : Continuous f := by
    exact transverseQuadForm_continuous Qp
  have hSmeas : MeasurableSet S := by
    exact (isOpen_lt hfcont continuous_const).measurableSet
  have hquad_nonneg : ∀ y, 0 ≤ f y := fun y => transverseQuadForm_nonneg Qp hQp y
  have hquad_zero : f 0 = 0 := by
    simp [f, GKEK.quadForm]
  have hquad_convex : ConvexOn ℝ univ f := by
    exact transverseQuadForm_convex Qp hQp
  have hZpos (ε : ℝ) (hε : 0 < ε) : 0 < Z ε := by
    have hgauss := GKEK.Internal.Examples.Std.gaussianIntegralPosDef Qp hQp hε
    rw [show Z ε = ∫ y : EuclideanSpace ℝ (Fin N),
      Real.exp (-GKEK.quadForm Qp y / ε) ∂volume by simp [Z, f]]
    rw [hgauss.2.2.1]
    apply div_pos
    · exact Real.rpow_pos_of_pos (by positivity) _
    · exact Real.sqrt_pos.2 hQp.det_pos
  have hsplit (ε : ℝ) (hε : 0 < ε) : I ε + T ε = Z ε := by
    have hgauss := GKEK.Internal.Examples.Std.gaussianIntegralPosDef Qp hQp hε
    have hfi : Integrable (fun y : EuclideanSpace ℝ (Fin N) =>
        Real.exp (-f y / ε)) volume := by
      simpa [f] using hgauss.2.1
    simpa [I, T, Z] using integral_add_compl hSmeas hfi
  have htiltedRatio (ε : ℝ) (hε : 0 < ε) :
      (∫ y in high, Real.exp (-f y / ε) ∂volume) / Z ε ≤
        (4 : ℝ) ^ N * Real.exp (-rstar / (8 * ε)) := by
    have hZposε : 0 < Z ε := hZpos ε hε
    have htilted := GKEK.Internal.Diffusive.tiltedTail (K := univ) (N := N)
      isOpen_univ convex_univ (Set.mem_univ 0) f hquad_convex
      (fun y _ => hquad_nonneg y) hquad_zero
      ε hε (by simpa [Z, f] using hZposε) 0 (by norm_num) (rstar / 2) (by linarith)
    have hbound := htilted.1.trans htilted.2
    have harg : -(rstar / 2) / (4 * ε) = -rstar / (8 * ε) := by
      field_simp [ne_of_gt hε]
      ring
    simpa [high, Z, f, harg] using hbound
  have htailRatioTendsto : Tendsto (fun ε => T ε / Z ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hexp := transverseGaussianDecay (rstar / 8) (by positivity)
    have hmajorant : Tendsto (fun ε : ℝ => (4 : ℝ) ^ N *
        Real.exp (-rstar / (8 * ε))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have heq : (fun ε : ℝ => Real.exp (-(rstar / 8) / ε)) =
          fun ε => Real.exp (-rstar / (8 * ε)) := by
        funext ε
        by_cases hε : ε = 0
        · simp [hε]
        · congr 1
          field_simp [hε]
      have hactual : Tendsto (fun ε : ℝ => (4 : ℝ) ^ N *
          Real.exp (-(rstar / 8) / ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [mul_comm, zero_mul] using hexp.const_mul ((4 : ℝ) ^ N)
      have hEq : (fun ε : ℝ => (4 : ℝ) ^ N * Real.exp (-rstar / (8 * ε))) =ᶠ[
          𝓝[>] (0 : ℝ)] fun ε => (4 : ℝ) ^ N * Real.exp (-(rstar / 8) / ε) := by
        filter_upwards [] with ε
        exact congrArg (fun z : ℝ => (4 : ℝ) ^ N * z) (congrFun heq ε).symm
      rw [Filter.tendsto_congr' hEq]
      exact hactual
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmajorant
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hTnonneg : 0 ≤ T ε := by
        apply setIntegral_nonneg hSmeas.compl
        intro y _
        exact Real.exp_nonneg _
      have hεpos : 0 < ε := hε
      exact div_nonneg hTnonneg (hZpos ε hεpos).le
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hεpos : 0 < ε := hε
      have hZposε := hZpos ε hεpos
      have hsubset : Sᶜ ⊆ high := by
        intro y hy
        have hyS : ¬ f y < rstar := by simpa [S] using hy
        exact lt_of_lt_of_le (by linarith [hrstar]) (le_of_not_gt hyS)
      have hIntHigh : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) =>
          Real.exp (-f y / ε)) high volume := by
        have hgauss := GKEK.Internal.Examples.Std.gaussianIntegralPosDef Qp hQp hεpos
        have hInt : Integrable (fun y : EuclideanSpace ℝ (Fin N) =>
            Real.exp (-f y / ε)) volume := by
          simpa [f] using hgauss.2.1
        exact hInt.mono_measure Measure.restrict_le_self
      have hle : T ε ≤ ∫ y in high, Real.exp (-f y / ε) ∂volume := by
        apply setIntegral_mono_set hIntHigh
        · exact ae_of_all _ fun y => Real.exp_nonneg _
        · exact Eventually.of_forall hsubset
      have hmul : (∫ y in high, Real.exp (-f y / ε) ∂volume) ≤
          ((4 : ℝ) ^ N * Real.exp (-rstar / (8 * ε))) * Z ε :=
        (div_le_iff₀ hZposε).mp (htiltedRatio ε hεpos)
      apply (div_le_iff₀ hZposε).2
      exact le_trans hle hmul
  have hratio : Tendsto (fun ε => I ε / Z ε)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have heq : (fun ε => I ε / Z ε) =ᶠ[𝓝[>] (0 : ℝ)]
        fun ε => 1 - T ε / Z ε := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hεpos : 0 < ε := hε
      have hZposε := hZpos ε hεpos
      have hs := hsplit ε hεpos
      have hI : I ε = Z ε - T ε := by linarith [hs]
      rw [hI]
      field_simp [ne_of_gt hZposε]
    rw [Filter.tendsto_congr' heq]
    simpa using tendsto_const_nhds.sub htailRatioTendsto
  have hFpos (ε : ℝ) (hε : 0 < ε) : 0 < F ε := by
    dsimp [F]
    exact div_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.2 hQp.det_pos)
  have hFne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεpos : 0 < ε := hε
    exact ne_of_gt (hFpos ε hεpos)
  have hfull (ε : ℝ) (hε : 0 < ε) : Z ε = F ε := by
    have hgauss := GKEK.Internal.Examples.Std.gaussianIntegralPosDef Qp hQp hε
    simpa [Z, F, f] using hgauss.2.2.1
  have hIF : (fun ε => I ε / F ε) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε => I ε / Z ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεpos : 0 < ε := hε
    rw [hfull ε hεpos]
  have hEquiv : (fun ε => I ε) ~[𝓝[>] (0 : ℝ)] fun ε => F ε := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one hFne]
    exact (Filter.tendsto_congr' hIF).2 hratio
  refine ⟨?_, ?_⟩
  · simpa [I, S, F, f] using hEquiv
  · intro hN ε hε
    subst N
    have hgauss := GKEK.Internal.Examples.Std.gaussianIntegralPosDef Qp hQp hε
    have hzero := hgauss.2.2.2 rfl
    have hSall : S = univ := by
      ext y
      constructor
      · intro _
        simp
      · intro _
        have hy : y = (0 : EuclideanSpace ℝ (Fin 0)) := Subsingleton.elim _ _
        rw [hy]
        simp [S, f, GKEK.quadForm, hrstar]
    change I ε = 1 ∧ Qp.det = 1
    constructor
    · have hvolIntegral := (GKEK.Internal.Examples.Std.euclideanFinZeroVolume).2.1
        (fun y : EuclideanSpace ℝ (Fin 0) => Real.exp (-f y / ε))
      have hIeqFull : I ε = ∫ y, Real.exp (-f y / ε) ∂volume := by
        simp [I, S, hSall]
      rw [hIeqFull, hvolIntegral.2]
      simp [f, GKEK.quadForm]
    · exact hzero.1

end GKEK.Internal.Examples.Cusp

end
