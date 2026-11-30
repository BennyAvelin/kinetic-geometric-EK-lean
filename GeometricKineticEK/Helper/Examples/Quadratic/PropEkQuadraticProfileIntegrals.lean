/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CgEqTiltedTail
public import GeometricKineticEK.Helper.Examples.Std.StdGaussianIntegralPosdef
public import GeometricKineticEK.Helper.Examples.Quadratic.PropEkQuadraticBlockForm
public import GeometricKineticEK.Frozen.Thm.Provider.quadratic_saddle_det
public import GeometricKineticEK.Frozen.Defs.DiffChart
public import GeometricKineticEK.Frozen.Defs.qsRate
public import GeometricKineticEK.Frozen.Defs.qsDiff
public import GeometricKineticEK.Frozen.Defs.hamHessForm
public import GeometricKineticEK.Frozen.Defs.qsTransverseMatrix

/-!
# Gaussian asymptotics for the quadratic saddle profiles
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Asymptotics Matrix

namespace GKEK.Internal.Examples.Quadratic

private theorem profileQuadForm_nonneg {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    (hQ : Q.PosDef) (x : EuclideanSpace ℝ (Fin N)) :
    0 ≤ GKEK.quadForm Q x := by
  unfold GKEK.quadForm
  have hx : 0 ≤ x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) := by
    simpa using hQ.posSemidef.dotProduct_mulVec_nonneg x.ofLp
  positivity

private theorem profileQuadForm_continuous {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) :
    Continuous (GKEK.quadForm Q) := by
  change Continuous (fun x : EuclideanSpace ℝ (Fin N) =>
    (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)))
  fun_prop

private theorem profileQuadForm_convex {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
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
    rw [show b = 1 - a by linarith only [hab]]
    ring
  rw [hmix]
  have hqxy := profileQuadForm_nonneg Q hQ (x - y)
  have habq : 0 ≤ a * b * GKEK.quadForm Q (x - y) :=
    mul_nonneg (mul_nonneg ha hb) hqxy
  simpa only [smul_eq_mul] using
    (sub_le_self (a * GKEK.quadForm Q x + b * GKEK.quadForm Q y) habq)

/-- The Gaussian mass outside a fixed positive quadratic sublevel is negligible. -/
private theorem fixedQuadraticSublevelGaussian {N : ℕ}
    (Q : Matrix (Fin N) (Fin N) ℝ) (hQ : Q.PosDef) (t : ℝ) (ht : 0 < t) :
    (fun ε : ℝ => ∫ x in {x : EuclideanSpace ℝ (Fin N) |
        GKEK.quadForm Q x < t}, Real.exp (-GKEK.quadForm Q x / ε)) ~[
          𝓝[>] (0 : ℝ)]
      (fun ε => Real.rpow (2 * Real.pi * ε) ((N : ℝ) / 2) / Real.sqrt Q.det) := by
  let f : EuclideanSpace ℝ (Fin N) → ℝ := GKEK.quadForm Q
  let S : Set (EuclideanSpace ℝ (Fin N)) := {x | f x < t}
  let high : Set (EuclideanSpace ℝ (Fin N)) := {x | t / 2 < f x}
  let I : ℝ → ℝ := fun ε => ∫ x in S, Real.exp (-f x / ε)
  let Z : ℝ → ℝ := fun ε => ∫ x, Real.exp (-f x / ε)
  let T : ℝ → ℝ := fun ε => ∫ x in Sᶜ, Real.exp (-f x / ε)
  let F : ℝ → ℝ := fun ε => Real.rpow (2 * Real.pi * ε) ((N : ℝ) / 2) /
    Real.sqrt Q.det
  have hfcont : Continuous f := profileQuadForm_continuous Q
  have hSmeas : MeasurableSet S := by
    exact (isOpen_lt hfcont continuous_const).measurableSet
  have hfnonneg : ∀ x, 0 ≤ f x := fun x => profileQuadForm_nonneg Q hQ x
  have hfzero : f 0 = 0 := by
    simp [f, GKEK.quadForm]
  have hfconvex : ConvexOn ℝ univ f := profileQuadForm_convex Q hQ
  have hZpos (ε : ℝ) (hε : 0 < ε) : 0 < Z ε := by
    have hgauss := GKEK.Internal.Examples.Std.gaussianIntegralPosDef Q hQ hε
    rw [show Z ε = ∫ x : EuclideanSpace ℝ (Fin N),
      Real.exp (-GKEK.quadForm Q x / ε) by simp [Z, f]]
    rw [hgauss.2.2.1]
    exact div_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.2 hQ.det_pos)
  have hsplit (ε : ℝ) (hε : 0 < ε) : I ε + T ε = Z ε := by
    have hgauss := GKEK.Internal.Examples.Std.gaussianIntegralPosDef Q hQ hε
    have hfi : Integrable (fun x : EuclideanSpace ℝ (Fin N) =>
        Real.exp (-f x / ε)) volume := by
      simpa [f] using hgauss.2.1
    simpa [I, T, Z] using integral_add_compl hSmeas hfi
  have htiltedRatio (ε : ℝ) (hε : 0 < ε) :
      (∫ x in high, Real.exp (-f x / ε)) / Z ε ≤
        (4 : ℝ) ^ N * Real.exp (-t / (8 * ε)) := by
    have hZposε : 0 < Z ε := hZpos ε hε
    have htilted := GKEK.Internal.Diffusive.tiltedTail (K := univ) (N := N)
      isOpen_univ convex_univ (Set.mem_univ (0 : EuclideanSpace ℝ (Fin N)))
      f hfconvex (fun x _ => hfnonneg x) hfzero ε hε
      (by simpa [Z, f] using hZposε) 0 (by norm_num) (t / 2) (by linarith)
    have hbound := htilted.1.trans htilted.2
    have harg : -(t / 2) / (4 * ε) = -t / (8 * ε) := by
      field_simp [ne_of_gt hε]
      ring
    simpa [high, Z, f, harg] using hbound
  have htailRatioTendsto : Tendsto (fun ε => T ε / Z ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hdecay : Tendsto (fun ε : ℝ => Real.exp (-t / (8 * ε)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hinv : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
        tendsto_inv_nhdsGT_zero
      have harg : Tendsto (fun ε : ℝ => (t / 8) / ε)
          (𝓝[>] (0 : ℝ)) atTop := by
        simpa only [div_eq_mul_inv] using hinv.const_mul_atTop' (by positivity : 0 < t / 8)
      have h : Tendsto (fun ε : ℝ => Real.exp (-((t / 8) / ε)))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hcomp := Real.tendsto_exp_neg_atTop_nhds_zero.comp harg
        have heq : (fun ε : ℝ => Real.exp (-((t / 8) / ε))) =ᶠ[𝓝[>] (0 : ℝ)]
            (fun x : ℝ => Real.exp (-x)) ∘ (fun ε => (t / 8) / ε) := by
          filter_upwards [] with ε
          rfl
        exact (Filter.tendsto_congr' heq).mpr hcomp
      have heq : (fun ε : ℝ => Real.exp (-((t / 8) / ε))) =ᶠ[𝓝[>] (0 : ℝ)]
          fun ε => Real.exp (-t / (8 * ε)) := by
        filter_upwards [] with ε
        simp only [div_div, neg_div]
      exact (Filter.tendsto_congr' heq).mp h
    have hmajorant : Tendsto (fun ε : ℝ => (4 : ℝ) ^ N *
        Real.exp (-t / (8 * ε))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [mul_comm, zero_mul] using hdecay.const_mul ((4 : ℝ) ^ N)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmajorant
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hTnonneg : 0 ≤ T ε := by
        apply setIntegral_nonneg hSmeas.compl
        intro x _
        exact Real.exp_nonneg _
      exact div_nonneg hTnonneg (hZpos ε hε).le
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hεpos : 0 < ε := hε
      have hZposε := hZpos ε hεpos
      have hsubset : Sᶜ ⊆ high := by
        intro x hx
        have hxS : ¬ f x < t := by simpa [S] using hx
        exact lt_of_lt_of_le (by linarith [ht]) (le_of_not_gt hxS)
      have hIntHigh : IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) =>
          Real.exp (-f x / ε)) high volume := by
        have hgauss := GKEK.Internal.Examples.Std.gaussianIntegralPosDef Q hQ hεpos
        have hInt : Integrable (fun x : EuclideanSpace ℝ (Fin N) =>
            Real.exp (-f x / ε)) volume := by
          simpa [f] using hgauss.2.1
        exact hInt.mono_measure Measure.restrict_le_self
      have hle : T ε ≤ ∫ x in high, Real.exp (-f x / ε) := by
        apply setIntegral_mono_set hIntHigh
        · exact ae_of_all _ fun x => Real.exp_nonneg _
        · exact Eventually.of_forall hsubset
      have hmul : (∫ x in high, Real.exp (-f x / ε)) ≤
          ((4 : ℝ) ^ N * Real.exp (-t / (8 * ε))) * Z ε :=
        (div_le_iff₀ hZposε).mp (htiltedRatio ε hεpos)
      exact (div_le_iff₀ hZposε).2 (le_trans hle hmul)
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
    exact div_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.2 hQ.det_pos)
  have hFne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ne_of_gt (hFpos ε hε)
  have hfull (ε : ℝ) (hε : 0 < ε) : Z ε = F ε := by
    have hgauss := GKEK.Internal.Examples.Std.gaussianIntegralPosDef Q hQ hε
    simpa [Z, F, f] using hgauss.2.2.1
  have hIF : (fun ε => I ε / F ε) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε => I ε / Z ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [hfull ε hε]
  have hEquiv : (fun ε => I ε) ~[𝓝[>] (0 : ℝ)] fun ε => F ε := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one hFne]
    exact (Filter.tendsto_congr' hIF).2 hratio
  simpa [I, S, F, f] using hEquiv

private def realToEuclideanOne : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

private theorem realToEuclideanOne_volumePreserving :
    MeasurePreserving realToEuclideanOne volume volume := by
  exact (volume_preserving_funUnique (Fin 1) ℝ).symm.trans
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm

/-- The profile integrals step in the proof of Proposition (prop:ek-quadratic). The fixed
longitudinal and transverse quadratic sublevels have their whole-space Gaussian asymptotics. -/
theorem propEkQuadraticProfileIntegrals {d : ℕ} (hd : 0 < d) (γ : ℝ) (hγ : 0 < γ)
    (A : Matrix (Fin d) (Fin d) ℝ) (lam1 : ℝ) (e : GKEK.Pos d)
    (hA : GKEK.MorseIndexOne A lam1 e)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (hChart : GKEK.DiffChart γ (GKEK.qsNormal γ lam1 e) E P
      (GKEK.qsDiff γ lam1)) (r₀ rs : ℝ) (hr₀ : 0 < r₀) (hrs : 0 < rs)
    (h4rs : 4 * rs < r₀) :
    let μ := GKEK.qsRate γ lam1
    let a := GKEK.qsDiff γ lam1
    let g : ℝ → ℝ := fun s => μ / (2 * a) * s ^ 2
    let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
      fun y => (1 / 2) * GKEK.hamHessForm A (E y)
    ((fun ε : ℝ => ∫ s in {s | g s < 4 * rs}, Real.exp (-g s / ε)) ~[
      𝓝[>] (0 : ℝ)] (fun ε => Real.sqrt (2 * Real.pi * a * ε / μ))) ∧
    ((fun ε : ℝ => ∫ y in {y | G y < rs}, Real.exp (-G y / ε)) ~[
      𝓝[>] (0 : ℝ)] (fun ε => (2 * Real.pi * ε) ^ ((2 * d - 1 : ℝ) / 2) /
        Real.sqrt (Matrix.det (GKEK.qsTransverseMatrix A E)))) := by
  have _hBridgeRadius : 0 < r₀ := hr₀
  have _hBridgeCutoff : 4 * rs < r₀ := h4rs
  let μ : ℝ := GKEK.qsRate γ lam1
  let a : ℝ := GKEK.qsDiff γ lam1
  let Q : Matrix (Fin (2 * d - 1)) (Fin (2 * d - 1)) ℝ :=
    GKEK.qsTransverseMatrix A E
  let Q1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ => μ / a)
  have hID := GKEK.Internal.Examples.Quadratic.propEkQuadraticChartIdentities
    hd γ hγ A lam1 e hA
  have hμ : 0 < μ := hID.1
  have ha : 0 < a := hID.2.1
  have hE : ∀ y, inner ℝ (GKEK.qsNormal γ lam1 e) (E y) = 0 := hChart.2.2.1
  have hdet := GKEK.Internal.quadratic_saddle_det hd γ hγ A lam1 e hA E hE
  have hQ : Q.PosDef := by simpa [Q] using hdet.1
  have hQ1 : Q1.PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    exact div_pos hμ ha
  have hdetQ1 : Q1.det = μ / a := by
    simp [Q1]
  have hProfile1 (s : ℝ) :
      GKEK.quadForm Q1 (realToEuclideanOne s) = μ / (2 * a) * s ^ 2 := by
    simp [Q1, realToEuclideanOne, GKEK.quadForm]
    simp only [dotProduct]
    simp
    ring
  have hIntegral1 (ε : ℝ) :
      (∫ s in {s | μ / (2 * a) * s ^ 2 < 4 * rs},
        Real.exp (-(μ / (2 * a) * s ^ 2) / ε)) =
      ∫ y in {y : EuclideanSpace ℝ (Fin 1) | GKEK.quadForm Q1 y < 4 * rs},
        Real.exp (-GKEK.quadForm Q1 y / ε) := by
    let S : Set (EuclideanSpace ℝ (Fin 1)) := {y | GKEK.quadForm Q1 y < 4 * rs}
    have hset : {s : ℝ | μ / (2 * a) * s ^ 2 < 4 * rs} =
        realToEuclideanOne ⁻¹' S := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, S]
      rw [hProfile1]
    have hfun : (fun s : ℝ => Real.exp (-(μ / (2 * a) * s ^ 2) / ε)) =
        fun s => (fun y : EuclideanSpace ℝ (Fin 1) =>
          Real.exp (-GKEK.quadForm Q1 y / ε)) (realToEuclideanOne s) := by
      funext s
      change Real.exp (-(μ / (2 * a) * s ^ 2) / ε) =
        Real.exp (-GKEK.quadForm Q1 (realToEuclideanOne s) / ε)
      rw [hProfile1]
    rw [hset, hfun]
    exact realToEuclideanOne_volumePreserving.setIntegral_preimage_emb
      realToEuclideanOne.measurableEmbedding
      (fun y : EuclideanSpace ℝ (Fin 1) =>
        Real.exp (-GKEK.quadForm Q1 y / ε)) S
  have hLongVector := fixedQuadraticSublevelGaussian Q1 hQ1 (4 * rs) (by positivity)
  have hLong :
      (fun ε : ℝ => ∫ s in {s | μ / (2 * a) * s ^ 2 < 4 * rs},
        Real.exp (-(μ / (2 * a) * s ^ 2) / ε)) ~[𝓝[>] (0 : ℝ)]
      (fun ε => Real.sqrt (2 * Real.pi * a * ε / μ)) := by
    have hDet : Q1.det = μ / a := hdetQ1
    have hTarget (ε : ℝ) (hε : 0 < ε) :
        Real.rpow (2 * Real.pi * ε) ((1 : ℝ) / 2) / Real.sqrt Q1.det =
          Real.sqrt (2 * Real.pi * a * ε / μ) := by
      rw [hDet]
      have hpow : Real.rpow (2 * Real.pi * ε) ((1 : ℝ) / 2) =
          Real.sqrt (2 * Real.pi * ε) := (Real.sqrt_eq_rpow _).symm
      calc
        Real.rpow (2 * Real.pi * ε) ((1 : ℝ) / 2) / Real.sqrt (μ / a) =
            Real.sqrt (2 * Real.pi * ε) / Real.sqrt (μ / a) := by
              rw [hpow]
        _ = Real.sqrt ((2 * Real.pi * ε) / (μ / a)) :=
          (Real.sqrt_div (by positivity : 0 ≤ 2 * Real.pi * ε) (μ / a)).symm
        _ = Real.sqrt (2 * Real.pi * a * ε / μ) := by
          congr 1
          field_simp [ne_of_gt hμ, ne_of_gt ha]
    have hVecFne : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Real.rpow (2 * Real.pi * ε) ((1 : ℝ) / 2) / Real.sqrt Q1.det ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hεpos : 0 < ε := hε
      exact ne_of_gt (div_pos (Real.rpow_pos_of_pos
        (by positivity : 0 < 2 * Real.pi * ε) _)
        (Real.sqrt_pos.mpr hQ1.det_pos))
    have hLongVector' :
        (fun ε : ℝ => ∫ y in {y : EuclideanSpace ℝ (Fin 1) |
          GKEK.quadForm Q1 y < 4 * rs}, Real.exp (-GKEK.quadForm Q1 y / ε)) ~[
            𝓝[>] (0 : ℝ)]
          (fun ε => Real.rpow (2 * Real.pi * ε) ((1 : ℝ) / 2) / Real.sqrt Q1.det) := by
      simpa only [Nat.cast_one] using hLongVector
    have hratioVec :=
      (Asymptotics.isEquivalent_iff_tendsto_one hVecFne).mp hLongVector'
    have hratio : Tendsto
        (fun ε : ℝ => (∫ s in {s | μ / (2 * a) * s ^ 2 < 4 * rs},
          Real.exp (-(μ / (2 * a) * s ^ 2) / ε)) /
            Real.sqrt (2 * Real.pi * a * ε / μ))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      apply (Filter.tendsto_congr' ?_).mp hratioVec
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [hIntegral1 ε, ← hTarget ε hε]
      simp only [Pi.div_apply]
    have hFne : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Real.sqrt (2 * Real.pi * a * ε / μ) ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hεpos : 0 < ε := hε
      exact ne_of_gt (Real.sqrt_pos.mpr
        (div_pos (by positivity : 0 < 2 * Real.pi * a * ε) hμ))
    exact (Asymptotics.isEquivalent_iff_tendsto_one hFne).2 hratio
  have hBlock := GKEK.Internal.Examples.Quadratic.propEkQuadraticBlockForm
    hd γ hγ A lam1 e hA E hE
  have hGQ (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
      (1 / 2) * GKEK.hamHessForm A (E y) = GKEK.quadForm Q y := by
    rw [GKEK.quadForm, ← hBlock.2.2.1 y]
  have hTransverse := fixedQuadraticSublevelGaussian Q hQ rs hrs
  have hCastDim : ((2 * d - 1 : ℕ) : ℝ) = (2 * (d : ℝ) - 1) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * d)]
    norm_num
  have hTransverse' :
      (fun ε : ℝ => ∫ y in {y : EuclideanSpace ℝ (Fin (2 * d - 1)) |
        GKEK.quadForm Q y < rs}, Real.exp (-GKEK.quadForm Q y / ε)) ~[
          𝓝[>] (0 : ℝ)]
      (fun ε => (2 * Real.pi * ε) ^ ((2 * d - 1 : ℝ) / 2) / Real.sqrt Q.det) := by
    have hExponent : ((2 * d - 1 : ℝ) / 2) = ((2 * d - 1 : ℕ) : ℝ) / 2 := by
      rw [← hCastDim]
    have hDenominator :
        (fun ε : ℝ => (2 * Real.pi * ε) ^ ((2 * d - 1 : ℝ) / 2) / Real.sqrt Q.det) =ᶠ[
          𝓝[>] (0 : ℝ)]
        (fun ε => Real.rpow (2 * Real.pi * ε) (((2 * d - 1 : ℕ) : ℝ) / 2) /
          Real.sqrt Q.det) := by
      filter_upwards [] with ε
      change Real.rpow (2 * Real.pi * ε) ((2 * d - 1 : ℝ) / 2) / Real.sqrt Q.det =
        Real.rpow (2 * Real.pi * ε) (((2 * d - 1 : ℕ) : ℝ) / 2) / Real.sqrt Q.det
      rw [hExponent]
    exact hTransverse.congr_right hDenominator.symm
  have hTransverseTarget :
      (fun ε : ℝ => ∫ y in {y : EuclideanSpace ℝ (Fin (2 * d - 1)) |
          (1 / 2) * GKEK.hamHessForm A (E y) < rs},
        Real.exp (-((1 / 2) * GKEK.hamHessForm A (E y)) / ε)) ~[
          𝓝[>] (0 : ℝ)]
      (fun ε => (2 * Real.pi * ε) ^ ((2 * d - 1 : ℝ) / 2) / Real.sqrt Q.det) := by
    have hset : {y : EuclideanSpace ℝ (Fin (2 * d - 1)) |
        (1 / 2) * GKEK.hamHessForm A (E y) < rs} =
        {y | GKEK.quadForm Q y < rs} := by
      ext y
      simp only [Set.mem_ofPred_eq]
      rw [hGQ]
    have hfun (ε : ℝ) : (fun y : EuclideanSpace ℝ (Fin (2 * d - 1)) =>
        Real.exp (-((1 / 2) * GKEK.hamHessForm A (E y)) / ε)) =
        fun y => Real.exp (-GKEK.quadForm Q y / ε) := by
      funext y
      rw [hGQ]
    have hIntEq : (fun ε : ℝ => ∫ y in {y : EuclideanSpace ℝ (Fin (2 * d - 1)) |
          (1 / 2) * GKEK.hamHessForm A (E y) < rs},
        Real.exp (-((1 / 2) * GKEK.hamHessForm A (E y)) / ε)) =
        fun ε => ∫ y in {y | GKEK.quadForm Q y < rs},
          Real.exp (-GKEK.quadForm Q y / ε) := by
      funext ε
      rw [hset, hfun]
    rw [hIntEq]
    exact hTransverse'
  constructor
  · simpa [μ, a] using hLong
  · simpa [Q, μ, a] using hTransverseTarget

end GKEK.Internal.Examples.Quadratic
