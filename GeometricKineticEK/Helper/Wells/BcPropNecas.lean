/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.BcThmBog
public import GeometricKineticEK.Helper.Wells.BcPropNecasZeroTracePoincare
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Nečas inequalities on a cube
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace
set_option linter.style.haveILetI false

namespace GKEK.Internal.Wells

private theorem bcNecas_pair_tendsto_integral_mul
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : ℕ → α → ℝ) (fLim g : α → ℝ)
    (hf : ∀ n, MemLp (f n) 2 μ) (hfLim : MemLp fLim 2 μ)
    (hg : MemLp g 2 μ)
    (hconv : Tendsto (fun n => eLpNorm (f n - fLim) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x * g x ∂μ) atTop
      (𝓝 (∫ x, fLim x * g x ∂μ)) := by
  letI bcNecasPairContinuityFactTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI bcNecasPairContinuityLpInner : InnerProductSpace ℝ (Lp ℝ 2 μ) :=
    MeasureTheory.L2.innerProductSpace (α := α) (E := ℝ) (μ := μ)
  let u : ℕ → Lp ℝ 2 μ := fun n => (hf n).toLp (f n)
  let uLim : Lp ℝ 2 μ := hfLim.toLp fLim
  have hu : Tendsto u atTop (𝓝 uLim) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf fLim hfLim).2 hconv
  have hpair : Tendsto (fun n => (u n, hg.toLp g)) atTop
      (𝓝 (uLim, hg.toLp g)) := by
    simpa only [nhds_prod_eq] using hu.prodMk (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => hg.toLp g) atTop (𝓝 (hg.toLp g)))
  have hinner : Tendsto (fun n => ⟪u n, hg.toLp g⟫_ℝ) atTop
      (𝓝 ⟪uLim, hg.toLp g⟫_ℝ) :=
    (continuous_inner.tendsto (uLim, hg.toLp g)).comp hpair
  have hterm (n : ℕ) : ⟪u n, hg.toLp g⟫_ℝ = ∫ x, f n x * g x ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hf n).coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    simp [u, hfx, hgx, mul_comm]
  have htermLim : ⟪uLim, hg.toLp g⟫_ℝ = ∫ x, fLim x * g x ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hfLim.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    simp [uLim, hfx, hgx, mul_comm]
  simpa only [hterm, htermLim] using hinner

private theorem bcNecas_eLpNorm_two_toReal_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  have hpow := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num)
    hf.aestronglyMeasurable
  have hpow' : eLpNorm f 2 μ ^ (2 : ℝ) =
      ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
    convert hpow using 1 <;> norm_num
  have hlin : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ := by
    apply lintegral_congr
    intro x
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    simp [Real.norm_eq_abs, sq_abs]
  have hENN : eLpNorm f 2 μ ^ (2 : ℝ) =
      ENNReal.ofReal (∫ x, f x ^ 2 ∂μ) := by
    rw [hpow', hlin]
    exact (ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _)).symm
  have h := congrArg ENNReal.toReal hENN
  rw [← ENNReal.toReal_rpow] at h
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae
    (Eventually.of_forall fun x => sq_nonneg (f x)))] at h
  convert h using 1; norm_num

private theorem bcNecas_integrable_finset_sum {ι α : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have htail : ∀ i ∈ s, Integrable (f i) μ := fun i hi => hf i (by simp [hi])
    have hadd := (hf a (by simp [ha])).add (ih htail)
    convert hadd using 1
    ext x
    simp [Finset.sum_insert, ha]

private theorem bcNecas_integral_finset_sum {ι α : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have htail : ∀ i ∈ s, Integrable (f i) μ := fun i hi => hf i (by simp [hi])
    calc
      ∫ x, (∑ i ∈ insert a s, f i x) ∂μ =
          ∫ x, (f a x + ∑ i ∈ s, f i x) ∂μ := by
        congr 1
        ext x
        simp [Finset.sum_insert, ha]
      _ = (∫ x, f a x ∂μ) + ∫ x, (∑ i ∈ s, f i x) ∂μ :=
        integral_add (hf a (by simp [ha])) (bcNecas_integrable_finset_sum s f htail)
      _ = (∫ x, f a x ∂μ) + ∑ i ∈ s, ∫ x, f i x ∂μ := by rw [ih htail]
      _ = ∑ i ∈ insert a s, ∫ x, f i x ∂μ := by simp [Finset.sum_insert, ha]

private theorem bcNecas_h01_weak_derivative {n : ℕ}
    (Q : Set (GKEK.Pos n)) (W : GKEK.Pos n → GKEK.Pos n)
    (DW : Fin n → Fin n → GKEK.Pos n → ℝ)
    (hclosure : GKEK.Internal.Wells.HasH01Closure Q W DW)
    (hWmem : MemLp W 2 (volume.restrict Q))
    (hDWmem : ∀ i j, MemLp (DW i j) 2 (volume.restrict Q))
    (i j : Fin n) (φ : GKEK.Pos n → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφcompact : HasCompactSupport φ)
    (hφsupport : tsupport φ ⊆ Q) :
    ∫ x in Q, W x i * fderiv ℝ φ x (EuclideanSpace.single j 1) ∂volume =
      -∫ x in Q, DW i j x * φ x ∂volume := by
  rcases hclosure with ⟨ψ, hψ, hψW, hψDW⟩
  let μ : Measure (GKEK.Pos n) := volume.restrict Q
  let e : GKEK.Pos n := EuclideanSpace.single j 1
  have hWcoord : MemLp (fun x => W x i) 2 μ := by
    change MemLp (fun x => EuclideanSpace.proj (𝕜 := ℝ) i (W x)) 2 μ
    exact hWmem.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hφMem : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφcompact
  have hφMemQ : MemLp φ 2 μ := hφMem.mono_measure Measure.restrict_le_self
  have hderivSmooth : ContDiff ℝ ∞ (fun x => fderiv ℝ φ x e) := by
    exact ((contDiff_succ_iff_fderiv_apply (f := φ) (n := ∞)).mp hφ).2.2 e
  have hderivCompact : HasCompactSupport (fun x => fderiv ℝ φ x e) :=
    hφcompact.fderiv_apply ℝ e
  have hderivMem : MemLp (fun x => fderiv ℝ φ x e) 2 volume :=
    hderivSmooth.continuous.memLp_of_hasCompactSupport hderivCompact
  have hderivMemQ : MemLp (fun x => fderiv ℝ φ x e) 2 μ :=
    hderivMem.mono_measure Measure.restrict_le_self
  have hleft : Tendsto
      (fun m => ∫ x in Q, ψ m i x * fderiv ℝ φ x e ∂volume) atTop
      (𝓝 (∫ x in Q, W x i * fderiv ℝ φ x e ∂volume)) := by
    simpa only [μ] using bcNecas_pair_tendsto_integral_mul
      (fun (m : ℕ) (x : GKEK.Pos n) => ψ m i x) (fun x => W x i)
      (fun x => fderiv ℝ φ x e) (fun m : ℕ => by
        have hs := hψ m i
        exact (hs.1.continuous.memLp_of_hasCompactSupport hs.2.1).mono_measure
          Measure.restrict_le_self) hWcoord hderivMemQ (hψW i)
  have hright : Tendsto
      (fun m => ∫ x in Q, fderiv ℝ (ψ m i) x e * φ x ∂volume) atTop
      (𝓝 (∫ x in Q, DW i j x * φ x ∂volume)) := by
    have hseqMem (m : ℕ) : MemLp (fun x => fderiv ℝ (ψ m i) x e) 2 μ := by
      have hs := hψ m i
      have hsm : ContDiff ℝ ∞ (fun x => fderiv ℝ (ψ m i) x e) := by
        exact ((contDiff_succ_iff_fderiv_apply (f := ψ m i) (n := ∞)).mp hs.1).2.2 e
      have hsc : HasCompactSupport (fun x => fderiv ℝ (ψ m i) x e) :=
        hs.2.1.fderiv_apply ℝ e
      exact (hsm.continuous.memLp_of_hasCompactSupport hsc).mono_measure
        Measure.restrict_le_self
    simpa only [μ] using bcNecas_pair_tendsto_integral_mul
      (fun (m : ℕ) (x : GKEK.Pos n) => fderiv ℝ (ψ m i) x e) (DW i j)
      φ hseqMem (hDWmem i j) hφMemQ
      (hψDW i j)
  have hIBP (m : ℕ) :
      ∫ x in Q, ψ m i x * fderiv ℝ φ x e ∂volume =
        -∫ x in Q, fderiv ℝ (ψ m i) x e * φ x ∂volume := by
    have hs := hψ m i
    have hdψ : ContDiff ℝ ∞ (fun x => fderiv ℝ (ψ m i) x e) := by
      exact ((contDiff_succ_iff_fderiv_apply (f := ψ m i) (n := ∞)).mp hs.1).2.2 e
    have hdψc : HasCompactSupport (fun x => fderiv ℝ (ψ m i) x e) :=
      hs.2.1.fderiv_apply ℝ e
    have hψmem : MemLp (ψ m i) 2 volume :=
      hs.1.continuous.memLp_of_hasCompactSupport hs.2.1
    have hdψmem : MemLp (fun x => fderiv ℝ (ψ m i) x e) 2 volume :=
      hdψ.continuous.memLp_of_hasCompactSupport hdψc
    have hIBPglobal :
        ∫ x, ψ m i x * fderiv ℝ φ x e ∂volume =
          -∫ x, fderiv ℝ (ψ m i) x e * φ x ∂volume :=
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        (hdψmem.integrable_mul hφMem) (hψmem.integrable_mul hderivMem)
        (hψmem.integrable_mul hφMem)
        (fun x _ => (hs.1.differentiable (by norm_num)).differentiableAt)
        (fun x _ => (hφ.differentiable (by norm_num)).differentiableAt)
    have hleftSet : ∫ x in Q, ψ m i x * fderiv ℝ φ x e ∂volume =
        ∫ x, ψ m i x * fderiv ℝ φ x e ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hnot : x ∉ tsupport (ψ m i) := fun h => hx ((hs.2.2) h)
      have hzero : ψ m i x = 0 := by
        by_contra h
        exact hnot (subset_tsupport _ (Function.mem_support.mpr h))
      simp [hzero]
    have hrightSet : ∫ x in Q, fderiv ℝ (ψ m i) x e * φ x ∂volume =
        ∫ x, fderiv ℝ (ψ m i) x e * φ x ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hnot : x ∉ tsupport φ := fun h => hx (hφsupport h)
      have hzero : φ x = 0 := by
        by_contra h
        exact hnot (subset_tsupport _ (Function.mem_support.mpr h))
      simp [hzero]
    rw [hleftSet, hIBPglobal, hrightSet]
  have hleft' : Tendsto
      (fun m => -∫ x in Q, fderiv ℝ (ψ m i) x e * φ x ∂volume) atTop
      (𝓝 (∫ x in Q, W x i * fderiv ℝ φ x e ∂volume)) := by
    apply Filter.Tendsto.congr' ?_ hleft
    filter_upwards [] with m
    exact hIBP m
  have hright' : Tendsto
      (fun m => -∫ x in Q, fderiv ℝ (ψ m i) x e * φ x ∂volume) atTop
      (𝓝 (-∫ x in Q, DW i j x * φ x ∂volume)) := hright.neg
  exact tendsto_nhds_unique hleft' hright'

private theorem bcNecas_trace_eq_of_weak_divergence {n : ℕ}
    (Q : Set (GKEK.Pos n)) (hQopen : IsOpen Q)
    (W : GKEK.Pos n → GKEK.Pos n) (DW : Fin n → Fin n → GKEK.Pos n → ℝ)
    (f : GKEK.Pos n → ℝ) (hf : MemLp f 2 (volume.restrict Q))
    (hWmem : MemLp W 2 (volume.restrict Q))
    (hDWmem : ∀ i j, MemLp (DW i j) 2 (volume.restrict Q))
    (hclosure : GKEK.Internal.Wells.HasH01Closure Q W DW)
    (hweak : ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q →
      -∫ x, inner ℝ (W x) (gradient φ x) ∂volume =
        ∫ x in Q, f x * φ x ∂volume) :
    ∀ᵐ x ∂volume, x ∈ Q → (∑ i, DW i i x) = f x := by
  let tr : GKEK.Pos n → ℝ := fun x => ∑ i, DW i i x
  let μ : Measure (GKEK.Pos n) := volume.restrict Q
  have htrMem : MemLp tr 2 (volume.restrict Q) := by
    have hsumMem (s : Finset (Fin n)) :
        MemLp (fun x => ∑ i ∈ s, DW i i x) 2 (volume.restrict Q) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        have hadd : MemLp (fun x => DW i i x + ∑ j ∈ s, DW j j x)
            2 (volume.restrict Q) := (hDWmem i i).add ih
        convert hadd using 1
        ext x
        simp [Finset.sum_insert, hi]
    simpa [tr, μ] using hsumMem Finset.univ
  have hloc : LocallyIntegrableOn (fun x => tr x - f x) Q volume := by
    rw [locallyIntegrableOn_iff hQopen.isLocallyClosed]
    intro K hKQ hKcompact
    letI bcNecasFiniteMeasureOnCompact : IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa using hKcompact.measure_lt_top⟩
    have hKle : volume.restrict K ≤ μ := by
      dsimp [μ]
      exact Measure.restrict_mono hKQ le_rfl
    have htrK : MemLp tr 2 (volume.restrict K) := htrMem.mono_measure hKle
    have hfK : MemLp f 2 (volume.restrict K) := hf.mono_measure hKle
    exact (htrK.sub hfK).integrable (by norm_num)
  have hae := hQopen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (by
    intro φ hφ hφcompact hφsupport
    let e (i : Fin n) : GKEK.Pos n := EuclideanSpace.single i 1
    have hφMem : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφcompact
    have hφMemQ : MemLp φ 2 μ := hφMem.mono_measure Measure.restrict_le_self
    have hφgradSmooth (i : Fin n) : ContDiff ℝ ∞ (fun x => fderiv ℝ φ x (e i)) := by
      exact ((contDiff_succ_iff_fderiv_apply (f := φ) (n := ∞)).mp hφ).2.2 (e i)
    have hφgradCompact (i : Fin n) : HasCompactSupport (fun x => fderiv ℝ φ x (e i)) :=
      hφcompact.fderiv_apply ℝ (e i)
    have hφgradMemQ (i : Fin n) :
        MemLp (fun x => fderiv ℝ φ x (e i)) 2 μ := by
      have hmem : MemLp (fun x => fderiv ℝ φ x (e i)) 2 volume :=
        (hφgradSmooth i).continuous.memLp_of_hasCompactSupport (hφgradCompact i)
      exact hmem.mono_measure Measure.restrict_le_self
    have hweakCoord (i : Fin n) :
        ∫ x in Q, W x i * fderiv ℝ φ x (e i) ∂volume =
          -∫ x in Q, DW i i x * φ x ∂volume :=
      bcNecas_h01_weak_derivative Q W DW hclosure hWmem hDWmem i i φ hφ hφcompact
        hφsupport
    have hgradCoord (x : GKEK.Pos n) (i : Fin n) :
        (gradient φ x) i = fderiv ℝ φ x (e i) := by
      have h := inner_gradient_left (f := φ) (x := x) (y := e i)
      rw [EuclideanSpace.inner_single_right] at h
      simpa [e] using h
    have hinnerCoord (x : GKEK.Pos n) :
        inner ℝ (W x) (gradient φ x) =
          ∑ i : Fin n, W x i * fderiv ℝ φ x (e i) := by
      rw [PiLp.inner_apply]
      simp_rw [hgradCoord]
      simp [mul_comm]
    have hglobalQ : ∫ x, inner ℝ (W x) (gradient φ x) ∂volume =
        ∫ x in Q, inner ℝ (W x) (gradient φ x) ∂volume := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hnot : x ∉ tsupport φ := fun h => hx (hφsupport h)
      have hderivZero := fderiv_of_notMem_tsupport (𝕜 := ℝ) (f := φ) hnot
      have hgradZero : gradient φ x = 0 := by
        apply (InnerProductSpace.toDual ℝ (GKEK.Pos n)).injective
        simpa only [toDual_gradient, map_zero] using hderivZero
      simp [hgradZero]
    have hWcoord (i : Fin n) : MemLp (fun x => W x i) 2 μ := by
      change MemLp (fun x => EuclideanSpace.proj (𝕜 := ℝ) i (W x)) 2 μ
      exact hWmem.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
    have hsumIntegrable (i : Fin n) :
        Integrable (fun x => W x i * fderiv ℝ φ x (e i)) μ :=
      (hWcoord i).integrable_mul (hφgradMemQ i)
    have hsumOfIntegrable :
        Integrable (fun x => ∑ i : Fin n, W x i * fderiv ℝ φ x (e i)) μ := by
      simpa using bcNecas_integrable_finset_sum Finset.univ
        (fun i x => W x i * fderiv ℝ φ x (e i))
        (fun i hi => hsumIntegrable i)
    have htrMemQ : MemLp tr 2 μ := by simpa [μ] using htrMem
    have htrIntegrable : Integrable (fun x => tr x * φ x) μ :=
      htrMemQ.integrable_mul hφMemQ
    have hinnerSet :
        ∫ x in Q, inner ℝ (W x) (gradient φ x) ∂volume =
          ∑ i : Fin n, ∫ x in Q, W x i * fderiv ℝ φ x (e i) ∂volume := by
      calc
        _ = ∫ x, inner ℝ (W x) (gradient φ x) ∂μ := rfl
        _ = ∫ x, ∑ i : Fin n, W x i * fderiv ℝ φ x (e i) ∂μ := by
          apply integral_congr_ae
          filter_upwards [] with x
          exact hinnerCoord x
        _ = ∑ i : Fin n, ∫ x, W x i * fderiv ℝ φ x (e i) ∂μ := by
          simpa using bcNecas_integral_finset_sum Finset.univ
            (fun i x => W x i * fderiv ℝ φ x (e i))
            (fun i hi => hsumIntegrable i)
        _ = _ := by simp [μ]
    have htracePair :
        ∫ x in Q, inner ℝ (W x) (gradient φ x) ∂volume =
          -∫ x in Q, tr x * φ x ∂volume := by
      rw [hinnerSet]
      calc
        ∑ i : Fin n, ∫ x in Q, W x i * fderiv ℝ φ x (e i) ∂volume =
            ∑ i : Fin n, -∫ x in Q, DW i i x * φ x ∂volume := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hweakCoord i
        _ = -∫ x in Q, tr x * φ x ∂volume := by
          have hsumint :
              ∫ x, ∑ i : Fin n, DW i i x * φ x ∂μ =
                ∑ i : Fin n, ∫ x, DW i i x * φ x ∂μ := by
            simpa using bcNecas_integral_finset_sum Finset.univ
              (fun i x => DW i i x * φ x)
              (fun i hi => (hDWmem i i).integrable_mul hφMemQ)
          have htrEq :
              ∫ x, tr x * φ x ∂μ =
                ∫ x, ∑ i : Fin n, DW i i x * φ x ∂μ := by
            apply integral_congr_ae
            filter_upwards [] with x
            simp [tr, Finset.sum_mul]
          rw [htrEq, hsumint]
          simp only [Finset.sum_neg_distrib]
          congr 1
    have hweak' := hweak φ hφ hφcompact hφsupport
    rw [hglobalQ, htracePair] at hweak'
    have hpair : ∫ x in Q, tr x * φ x ∂volume =
        ∫ x in Q, f x * φ x ∂volume := by
      linarith
    have hsetZero : ∫ x in Q, φ x * (tr x - f x) ∂volume = 0 := by
      have hprodTr : Integrable (fun x => φ x * tr x) μ :=
        hφMemQ.integrable_mul htrMemQ
      have hprodF : Integrable (fun x => φ x * f x) μ := hφMemQ.integrable_mul hf
      have hpairμ : ∫ x, φ x * tr x ∂μ = ∫ x, φ x * f x ∂μ := by
        have hpair' : ∫ x in Q, φ x * tr x ∂volume =
            ∫ x in Q, φ x * f x ∂volume := by
          calc
            _ = ∫ x in Q, tr x * φ x ∂volume := by
              apply integral_congr_ae
              filter_upwards [] with x
              ring
            _ = ∫ x in Q, f x * φ x ∂volume := hpair
            _ = _ := by
              apply integral_congr_ae
              filter_upwards [] with x
              ring
        simpa [μ] using hpair'
      calc
        _ = ∫ x in Q, (φ x * tr x - φ x * f x) ∂volume := by
          apply integral_congr_ae
          filter_upwards [] with x
          ring
        _ = _ := by
          rw [integral_sub hprodTr hprodF]
          rw [hpairμ]
          ring
    have hglobalZero : ∫ x, φ x * (tr x - f x) ∂volume = 0 := by
      have hzeroOutside : ∀ x, x ∉ Q → φ x * (tr x - f x) = 0 := by
        intro x hx
        have hnot : x ∉ tsupport φ := fun h => hx (hφsupport h)
        have hzero : φ x = 0 := by
          by_contra h
          exact hnot (subset_tsupport _ (Function.mem_support.mpr h))
        simp [hzero]
      calc
        _ = ∫ x in Q, φ x * (tr x - f x) ∂volume :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero hzeroOutside).symm
        _ = 0 := hsetZero
    simpa [smul_eq_mul] using hglobalZero)
  filter_upwards [hae] with x hx
  intro hxQ
  exact sub_eq_zero.mp (hx hxQ)

/-- (the Nečas inequality on a cube.) Nečas's cube estimate for the dual of the full H¹ test norm
and for the dual of the gradient norm. -/
theorem bc_necas_inequality {n : ℕ} (hn : 1 ≤ n) (θ : GKEK.Pos n → ℝ)
    (hθsmooth : ContDiff ℝ ∞ θ) (hθcompact : HasCompactSupport θ)
    (hθsupport : tsupport θ ⊆ Metric.ball 0 1)
    (hθunit : ∫ x, θ x ∂volume = 1) :
    let ψ := GKEK.Internal.Wells.bogovskiiUnitProfile θ
    let A := GKEK.Internal.Wells.bogovskiiA ψ
    let C₂ := GKEK.Internal.Wells.bogovskiiC2 ψ
    ∀ c : GKEK.Pos n, ∀ ℓ : ℝ, 0 < ℓ →
      let Q : Set (GKEK.Pos n) := {x | ∀ i : Fin n, |x i - c i| < ℓ / 2}
      ∀ (a : GKEK.Pos n → ℝ), MemLp a 2 (volume.restrict Q) →
      ∀ (Nfull Ngrad : ℝ), 0 ≤ Nfull → 0 ≤ Ngrad →
      (∀ W DW, GKEK.Internal.Wells.HasH01Closure Q W DW →
        Nfull * Real.sqrt ((eLpNorm (fun x => ‖W x‖) 2 (volume.restrict Q)).toReal ^ 2 +
          (eLpNorm (fun x => Real.sqrt
            (∑ i : Fin n, ∑ j : Fin n, (DW i j x)^2))
            2 (volume.restrict Q)).toReal ^ 2) ≥
          |∫ x in Q, a x * (∑ i, DW i i x) ∂volume|) →
      (∀ W DW, GKEK.Internal.Wells.HasH01Closure Q W DW →
        Ngrad * (eLpNorm (fun x => Real.sqrt
          (∑ i : Fin n, ∑ j : Fin n, (DW i j x)^2))
          2 (volume.restrict Q)).toReal ≥
          |∫ x in Q, a x * (∑ i, DW i i x) ∂volume|) →
      (eLpNorm (fun x => a x - (volume Q).toReal⁻¹ *
          ∫ y in Q, a y ∂volume) 2 (volume.restrict Q)).toReal ≤
          Real.sqrt (C₂ ^ 2 + (A * ℓ) ^ 2) * Nfull ∧
        (eLpNorm (fun x => a x - (volume Q).toReal⁻¹ *
          ∫ y in Q, a y ∂volume) 2 (volume.restrict Q)).toReal ≤ C₂ * Ngrad := by
  classical
  intro ψ A C₂ c ℓ hℓ Q a ha Nfull Ngrad hNfull hNgrad hFull hGrad
  have hQopen : IsOpen Q := by
    have hEq : Q = ⋂ i : Fin n,
        {x : GKEK.Pos n | |x i - c i| < ℓ / 2} := by
      ext x
      simp [Q]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_abs.comp
        (((continuous_apply i).comp (PiLp.continuous_ofLp 2
          (fun _ : Fin n => ℝ))).sub continuous_const)) continuous_const
  have hQbounded : Q ⊆ Metric.closedBall c (Real.sqrt (n : ℝ) * ℓ) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
    refine (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
    calc
      (∑ i : Fin n, ‖(x - c) i‖ ^ 2) ≤
          ∑ i : Fin n, (ℓ / 2 : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hcoord : ‖(x - c) i‖ < ℓ / 2 := by
          simpa [Real.norm_eq_abs] using hx i
        exact (sq_le_sq₀ (norm_nonneg _) (by linarith [hℓ])).2 hcoord.le
      _ = (n : ℝ) * (ℓ / 2) ^ 2 := by simp
      _ = ((n : ℝ) * ℓ ^ 2) / 4 := by ring
      _ ≤ (n : ℝ) * ℓ ^ 2 := by
        have hn' : 0 ≤ (n : ℝ) := by positivity
        nlinarith [sq_nonneg ℓ]
      _ = (Real.sqrt (n : ℝ) * ℓ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ))]
  have hQfinite : volume Q < ⊤ :=
    (measure_mono hQbounded).trans_lt
      (isCompact_closedBall c (Real.sqrt (n : ℝ) * ℓ)).measure_lt_top
  letI instBcPropNecasFiniteCube : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hQfinite⟩
  have hQpos : 0 < volume Q := by
    apply hQopen.measure_pos volume
    refine ⟨c, ?_⟩
    intro i
    simpa only [sub_self, abs_zero, Nat.ofNat_pos, div_pos_iff_of_pos_right] using hℓ
  have hQtoRealPos : 0 < (volume Q).toReal :=
    ENNReal.toReal_pos hQpos.ne' hQfinite.ne
  let avg : ℝ := (volume Q).toReal⁻¹ * ∫ y in Q, a y ∂volume
  let f : GKEK.Pos n → ℝ := fun x => a x - avg
  have haInt : Integrable a (volume.restrict Q) := ha.integrable (by norm_num)
  have hAvgMem : MemLp (fun _ : GKEK.Pos n => avg) 2 (volume.restrict Q) :=
    memLp_const avg
  have hAvgInt : Integrable (fun _ : GKEK.Pos n => avg) (volume.restrict Q) :=
    hAvgMem.integrable (by norm_num)
  have hfMem : MemLp f 2 (volume.restrict Q) := ha.sub hAvgMem
  have hconst : ∫ x in Q, avg ∂volume = avg * (volume Q).toReal := by
    rw [MeasureTheory.integral_const]
    simp [Measure.real_def, smul_eq_mul, mul_comm]
  have hmean : ∫ x in Q, f x ∂volume = 0 := by
    change ∫ x in Q, (a x - avg) ∂volume = 0
    calc
      _ = (∫ x in Q, a x ∂volume) - ∫ x in Q, avg ∂volume :=
        integral_sub haInt hAvgInt
      _ = 0 := by
        rw [hconst]
        dsimp [avg]
        field_simp [ne_of_gt hQtoRealPos]
        ring
  have hBog := bc_bogovskii_theorem hn θ hθsmooth hθcompact hθsupport hθunit c ℓ hℓ
  rcases hBog with ⟨hωsmooth, hωcompact, hωsupport, hωunit, hBogL2, _hBogLinf⟩
  let omegaFun : GKEK.Pos n → ℝ := fun x =>
    (ℓ / 2) ^ (-(n : ℝ)) * θ ((ℓ / 2)⁻¹ • (x - c))
  let W : GKEK.Pos n → GKEK.Pos n :=
    bogovskiiField Q omegaFun hωsmooth hωcompact f
  have hField := hBogL2 f hfMem hmean
  rcases hField with ⟨_hKernelIntegrable, DW, hClosure, hWmem, hDWmem,
    hweakRaw, _hOutside, hWbound, hGradbound, _hcompact⟩
  have hweak : ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q →
      -∫ x, inner ℝ (W x) (gradient φ x) ∂volume =
        ∫ x in Q, f x * φ x ∂volume := by
    intro φ hφ hφcompact hφsupport
    simpa [W, omegaFun] using hweakRaw φ hφ hφcompact
  have htraceEq := bcNecas_trace_eq_of_weak_divergence Q hQopen W DW f hfMem
    hWmem hDWmem hClosure hweak
  have htraceRestrict : ∀ᵐ x ∂volume.restrict Q, (∑ i : Fin n, DW i i x) = f x :=
    (ae_restrict_iff' hQopen.measurableSet).2 htraceEq
  have htracePair : ∫ x in Q, a x * (∑ i : Fin n, DW i i x) ∂volume =
      (eLpNorm f 2 (volume.restrict Q)).toReal ^ 2 := by
    have hprodInt : Integrable (fun x => a x * f x) (volume.restrict Q) :=
      ha.integrable_mul hfMem
    have hprodAvg : Integrable
        (fun x => (fun _ : GKEK.Pos n => avg) x * f x) (volume.restrict Q) :=
      hAvgMem.integrable_mul hfMem
    have hcenter : ∫ x in Q, a x * f x ∂volume =
        ∫ x in Q, f x ^ 2 ∂volume := by
      have hrel (x : GKEK.Pos n) : a x = f x + avg := by
        dsimp [f]
        ring
      have havgzero : ∫ x in Q, avg * f x ∂volume = 0 := by
        rw [integral_const_mul, hmean]
        ring
      calc
        _ = ∫ x in Q, (f x * f x + avg * f x) ∂volume := by
          apply integral_congr_ae
          filter_upwards [] with x
          rw [hrel x]
          ring
        _ = (∫ x in Q, f x * f x ∂volume) +
              ∫ x in Q, avg * f x ∂volume :=
          integral_add (hfMem.integrable_mul hfMem) hprodAvg
        _ = ∫ x in Q, f x ^ 2 ∂volume := by
          rw [havgzero, add_zero]
          apply integral_congr_ae
          filter_upwards [] with x
          rw [pow_two]
    have hEq : ∫ x in Q, a x * (∑ i : Fin n, DW i i x) ∂volume =
        ∫ x in Q, a x * f x ∂volume := by
      apply integral_congr_ae
      filter_upwards [htraceRestrict] with x hx
      rw [hx]
    rw [hEq, hcenter]
    exact (bcNecas_eLpNorm_two_toReal_sq hfMem).symm
  let xNorm : ℝ := (eLpNorm f 2 (volume.restrict Q)).toReal
  let wNorm : ℝ := (eLpNorm (fun x => ‖W x‖) 2 (volume.restrict Q)).toReal
  let dNorm : ℝ := (eLpNorm (fun x => Real.sqrt
    (∑ i : Fin n, ∑ j : Fin n, (DW i j x)^2)) 2 (volume.restrict Q)).toReal
  have hxNonneg : 0 ≤ xNorm := by positivity
  have hwNonneg : 0 ≤ wNorm := by positivity
  have hdNonneg : 0 ≤ dNorm := by positivity
  have hxsq : xNorm ^ 2 = ∫ x in Q, f x ^ 2 ∂volume := by
    exact bcNecas_eLpNorm_two_toReal_sq hfMem
  have hDualFull := hFull W DW hClosure
  have hDualGrad := hGrad W DW hClosure
  have hFullAbs : xNorm ^ 2 ≤ Nfull * Real.sqrt (wNorm ^ 2 + dNorm ^ 2) := by
    have habs : |∫ x in Q, a x * (∑ i : Fin n, DW i i x) ∂volume| = xNorm ^ 2 := by
      rw [htracePair, hxsq]
      exact abs_of_nonneg
        (integral_nonneg_of_ae (Eventually.of_forall fun x => sq_nonneg (f x)))
    change Nfull * Real.sqrt (wNorm ^ 2 + dNorm ^ 2) ≥
      |∫ x in Q, a x * (∑ i : Fin n, DW i i x) ∂volume| at hDualFull
    rw [habs] at hDualFull
    exact hDualFull
  have hGradAbs : xNorm ^ 2 ≤ Ngrad * dNorm := by
    have habs : |∫ x in Q, a x * (∑ i : Fin n, DW i i x) ∂volume| = xNorm ^ 2 := by
      rw [htracePair, hxsq]
      exact abs_of_nonneg
        (integral_nonneg_of_ae (Eventually.of_forall fun x => sq_nonneg (f x)))
    change Ngrad * dNorm ≥
      |∫ x in Q, a x * (∑ i : Fin n, DW i i x) ∂volume| at hDualGrad
    rw [habs] at hDualGrad
    exact hDualGrad
  change wNorm ≤ A * ℓ * xNorm at hWbound
  change dNorm ≤ C₂ * xNorm at hGradbound
  have hC₂nonneg : 0 ≤ C₂ := Real.sqrt_nonneg _
  have hFullFactor :
      Real.sqrt (wNorm ^ 2 + dNorm ^ 2) ≤
        Real.sqrt (C₂ ^ 2 + (A * ℓ) ^ 2) * xNorm := by
    have hAX : 0 ≤ A * ℓ * xNorm := le_trans hwNonneg hWbound
    have hCX : 0 ≤ C₂ * xNorm := mul_nonneg hC₂nonneg hxNonneg
    have hsum : wNorm ^ 2 + dNorm ^ 2 ≤
        (A * ℓ * xNorm) ^ 2 + (C₂ * xNorm) ^ 2 :=
      add_le_add
        ((sq_le_sq₀ hwNonneg hAX).2 hWbound)
        ((sq_le_sq₀ hdNonneg hCX).2 hGradbound)
    calc
      _ ≤ Real.sqrt ((A * ℓ * xNorm) ^ 2 + (C₂ * xNorm) ^ 2) :=
        Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (C₂ ^ 2 + (A * ℓ) ^ 2) * xNorm := by
        calc
          _ = Real.sqrt ((C₂ ^ 2 + (A * ℓ) ^ 2) * xNorm ^ 2) := by
            congr 1
            ring
          _ = Real.sqrt (C₂ ^ 2 + (A * ℓ) ^ 2) * Real.sqrt (xNorm ^ 2) :=
            Real.sqrt_mul (by positivity) (xNorm ^ 2)
          _ = _ := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hxNonneg]
  have hFullFinal : xNorm ≤ Real.sqrt (C₂ ^ 2 + (A * ℓ) ^ 2) * Nfull := by
    by_cases hzero : xNorm = 0
    · rw [hzero]
      exact mul_nonneg (Real.sqrt_nonneg _) hNfull
    · have hpos : 0 < xNorm := lt_of_le_of_ne hxNonneg (Ne.symm hzero)
      apply (mul_le_mul_iff_of_pos_right hpos).mp
      calc
        xNorm * xNorm = xNorm ^ 2 := by ring
        _ ≤ Nfull * Real.sqrt (wNorm ^ 2 + dNorm ^ 2) := hFullAbs
        _ ≤ Nfull * (Real.sqrt (C₂ ^ 2 + (A * ℓ) ^ 2) * xNorm) :=
          mul_le_mul_of_nonneg_left hFullFactor hNfull
        _ = (Real.sqrt (C₂ ^ 2 + (A * ℓ) ^ 2) * Nfull) * xNorm := by ring
  have hGradFinal : xNorm ≤ C₂ * Ngrad := by
    by_cases hzero : xNorm = 0
    · rw [hzero]
      exact mul_nonneg hC₂nonneg hNgrad
    · have hpos : 0 < xNorm := lt_of_le_of_ne hxNonneg (Ne.symm hzero)
      apply (mul_le_mul_iff_of_pos_right hpos).mp
      calc
        xNorm * xNorm = xNorm ^ 2 := by ring
        _ ≤ Ngrad * dNorm := hGradAbs
        _ ≤ Ngrad * (C₂ * xNorm) := mul_le_mul_of_nonneg_left hGradbound hNgrad
        _ = (C₂ * Ngrad) * xNorm := by ring
  constructor
  · simpa [f, avg, xNorm, add_comm, mul_comm] using hFullFinal
  · simpa [f, avg, xNorm, add_comm, mul_comm] using hGradFinal

end GKEK.Internal.Wells
