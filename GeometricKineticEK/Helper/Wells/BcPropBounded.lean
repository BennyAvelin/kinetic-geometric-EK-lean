/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.BcThmBog
public import GeometricKineticEK.Helper.Wells.BcLemPair
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Basic.ENNReal.Holder
public import TauCeti.Data.ENNReal.Holder

/-!
# Bounded divergence tests on cubes

The bounded divergence test and centered-sign oscillation bound. -/

@[expose] public noncomputable section

open ENNReal MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal InnerProductSpace

-- The finite-measure estimates below require explicitly named local instances.
set_option linter.style.haveILetI false
local instance instBcPropBoundedHolderTwoTwoOne :
    HolderTriple (2 : ℝ≥0∞) 2 1 := ⟨by simpa using ENNReal.inv_two_add_inv_two⟩

local instance instBcPropBoundedHolderOneTopOne :
    HolderTriple (1 : ℝ≥0∞) ⊤ 1 := by
  let h : HolderTriple (⊤ : ℝ≥0∞) 1 1 := by
    simpa using (ENNReal.HolderTriple.of_le (p := (⊤ : ℝ≥0∞))
      (q := (1 : ℝ≥0∞)) (by simp))
  exact h.symm

namespace GKEK.Internal.Wells

/-- The volume of a translated open coordinate cube of side `ℓ`. The bounded divergence test and
centered-sign oscillation bound, sourced. -/
private theorem bcPropBoundedCubeVolume {n : ℕ} (c : GKEK.Pos n) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (Q : Set (GKEK.Pos n)) (hQ : Q = {x | ∀ i : Fin n, |x i - c i| < ℓ / 2}) :
    volume Q = ENNReal.ofReal (ℓ ^ n) := by
  rw [hQ]
  let B : Set (Fin n → ℝ) := Set.pi Set.univ
    (fun i => Set.Ioo (c i - ℓ / 2) (c i + ℓ / 2))
  have hMP : MeasurePreserving (fun x : GKEK.Pos n => x.ofLp) volume volume :=
    PiLp.volume_preserving_ofLp (Fin n)
  have hpre : (fun x : GKEK.Pos n => x.ofLp) ⁻¹' B =
      {x | ∀ i : Fin n, |x i - c i| < ℓ / 2} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, B, Set.mem_pi,
      Set.mem_univ, true_implies]
    exact forall_congr' fun i => by
      simp only [Set.mem_Ioo]
      rw [abs_sub_lt_iff]
      constructor <;> intro h <;> constructor <;> linarith
  have hBmeas : MeasurableSet B :=
    MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ioo
  calc
    volume {x : GKEK.Pos n | ∀ i : Fin n, |x i - c i| < ℓ / 2} = volume B := by
      simpa [hpre] using hMP.measure_preimage hBmeas.nullMeasurableSet
    _ = ∏ i : Fin n, ENNReal.ofReal ((c i + ℓ / 2) - (c i - ℓ / 2)) := by
      simpa [B] using (Real.volume_pi_Ioo (a := fun i : Fin n => c i - ℓ / 2)
        (b := fun i : Fin n => c i + ℓ / 2))
    _ = ENNReal.ofReal (ℓ ^ n) := by
      simp_rw [show ∀ i : Fin n, (c i + ℓ / 2) - (c i - ℓ / 2) = ℓ by
        intro i
        ring]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact (ENNReal.ofReal_pow hℓ.le n).symm

private theorem bcPropBounded_eLpNorm_two_le_top {n : ℕ} (c : GKEK.Pos n) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (Q : Set (GKEK.Pos n))
    (hQ : Q = {x | ∀ i : Fin n, |x i - c i| < ℓ / 2})
    (f : GKEK.Pos n → ℝ) (hf : MemLp f (⊤ : ℝ≥0∞) (volume.restrict Q)) :
    (eLpNorm f 2 (volume.restrict Q)).toReal ≤
      ℓ ^ ((n : ℝ) / 2) * (eLpNorm f (⊤ : ℝ≥0∞) (volume.restrict Q)).toReal := by
  let μ : Measure (GKEK.Pos n) := volume.restrict Q
  have hvol : μ Set.univ = ENNReal.ofReal (ℓ ^ n) := by
    rw [Measure.restrict_apply_univ, bcPropBoundedCubeVolume c ℓ hℓ Q hQ]
  have hbound :
      eLpNorm f 2 μ ≤ eLpNorm f (⊤ : ℝ≥0∞) μ * μ Set.univ ^ (1 / 2 : ℝ) := by
    simpa [μ] using
      (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := (2 : ℝ≥0∞))
        (q := ⊤) (by norm_num) hf.aestronglyMeasurable)
  have hfinitePow : μ Set.univ ^ (1 / 2 : ℝ) < ⊤ := by
    apply ENNReal.rpow_lt_top_of_nonneg
    · norm_num
    · rw [hvol]
      exact ENNReal.ofReal_ne_top
  have hfinite : eLpNorm f (⊤ : ℝ≥0∞) μ * μ Set.univ ^ (1 / 2 : ℝ) < ⊤ :=
    ENNReal.mul_lt_top hf.eLpNorm_lt_top hfinitePow
  have hreal := ENNReal.toReal_mono hfinite.ne hbound
  have hpower : (μ Set.univ ^ (1 / 2 : ℝ)).toReal = ℓ ^ ((n : ℝ) / 2) := by
    rw [hvol, ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ ℓ ^ n) (by norm_num)]
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _)]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hℓ)]
    congr 1
    ring
  rw [ENNReal.toReal_mul, hpower] at hreal
  simpa [μ, mul_comm] using hreal

private theorem bcPropBounded_eLpNormTop_toReal_le {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {f : α → E}
    (hf : MemLp f (⊤ : ℝ≥0∞) μ) (hμ : μ ≠ 0) {B : ℝ}
    (hB : ∀ᵐ x ∂μ, ‖f x‖ ≤ B) : (eLpNorm f (⊤ : ℝ≥0∞) μ).toReal ≤ B := by
  letI instBcPropBoundedAENeBot : NeBot (ae μ) := ae_neBot.mpr hμ
  rw [MeasureTheory.toReal_eLpNorm,
    MeasureTheory.lpNorm_exponent_top_eq_essSup hf]
  exact essSup_le_of_ae_le B hB
    (isCoboundedUnder_le_of_le (ae μ) fun _ => norm_nonneg _)

private theorem bcPropBoundedL2Holder {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤
      (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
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
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤
      lpNorm f (2 : ℝ≥0∞) μ * lpNorm g (2 : ℝ≥0∞) μ := by
      rw [hfLp, hgLp]
      exact h
    _ = (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]

private theorem bcPropBounded_eLpNorm_one_toReal_eq_integral_norm
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {f : α → E} (hf : MemLp f 1 μ) :
    (eLpNorm f 1 μ).toReal = ∫ x, ‖f x‖ ∂μ := by
  rw [MemLp.eLpNorm_eq_integral_rpow_norm one_ne_zero ENNReal.one_ne_top hf]
  have hnonneg : 0 ≤ ∫ x, ‖f x‖ ∂μ :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall fun x => norm_nonneg _)
  simp [ENNReal.toReal_ofReal, hnonneg]

private theorem bcPropBoundedIntegrableFinsetSum {ι α : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have htail : ∀ i ∈ s, Integrable (f i) μ := fun i hi => hf i (by simp [hi])
      have hadd : Integrable (f a + fun x => ∑ i ∈ s, f i x) μ :=
        (hf a (by simp [ha])).add (ih htail)
      have heq : (fun x => f a x + ∑ i ∈ s, f i x) =
          (fun x => ∑ i ∈ insert a s, f i x) := by
        funext x
        simp [Finset.sum_insert, ha]
      rw [← heq]
      exact hadd

private theorem bcPropBoundedIntegralFinsetSum {ι α : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have htail : ∀ i ∈ s, Integrable (f i) μ := fun i hi => hf i (by simp [hi])
      have htailInt := bcPropBoundedIntegrableFinsetSum s f htail
      have hadd : Integrable (f a + fun x => ∑ i ∈ s, f i x) μ :=
        (hf a (by simp [ha])).add htailInt
      have heq : (fun x => f a x + ∑ i ∈ s, f i x) =
          (fun x => ∑ i ∈ insert a s, f i x) := by
        funext x
        simp [Finset.sum_insert, ha]
      rw [← heq, integral_add (hf a (by simp [ha])) htailInt]
      · rw [ih htail]
        simp [Finset.sum_insert, ha]

private theorem bcPropBoundedTraceEqOfWeakDivergence {n : ℕ}
    (Q : Set (GKEK.Pos n)) (hQopen : IsOpen Q)
    (W : GKEK.Pos n → GKEK.Pos n) (DW : Fin n → Fin n → GKEK.Pos n → ℝ)
    (f : GKEK.Pos n → ℝ) (hf : MemLp f 2 (volume.restrict Q))
    (hWmem : MemLp W 2 (volume.restrict Q))
    (hDWmem : ∀ i j, MemLp (DW i j) 2 (volume.restrict Q))
    (hweakBog : ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      -∫ x, inner ℝ (W x) (gradient φ x) ∂volume =
        ∫ x in Q, f x * φ x ∂volume)
    (hweakPair : ∀ i j φ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, Q.indicator (fun y => W y i) x *
          fderiv ℝ φ x (EuclideanSpace.single j 1) ∂volume =
        -∫ x, Q.indicator (DW i j) x * φ x ∂volume) :
    ∀ᵐ x ∂volume, x ∈ Q → (∑ i, DW i i x) = f x := by
  let tr : GKEK.Pos n → ℝ := fun x => ∑ i, DW i i x
  let μ : Measure (GKEK.Pos n) := volume.restrict Q
  have htrMem : MemLp tr 2 μ := by
    have hsumMem (s : Finset (Fin n)) :
        MemLp (fun x => ∑ i ∈ s, DW i i x) 2 μ := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
          have hadd : MemLp (fun x => DW i i x + ∑ j ∈ s, DW j j x) 2 μ :=
            (hDWmem i i).add ih
          convert hadd using 1
          ext x
          simp [Finset.sum_insert, hi]
    simpa [tr, μ] using hsumMem Finset.univ
  have hloc : LocallyIntegrableOn (fun x => tr x - f x) Q volume := by
    rw [locallyIntegrableOn_iff hQopen.isLocallyClosed]
    intro K hKQ hKcompact
    letI instBcPropBoundedCompactFinite : IsFiniteMeasure (volume.restrict K) :=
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
    have hφgradMemQ (i : Fin n) : MemLp (fun x => fderiv ℝ φ x (e i)) 2 μ := by
      have hmem : MemLp (fun x => fderiv ℝ φ x (e i)) 2 volume :=
        (hφgradSmooth i).continuous.memLp_of_hasCompactSupport (hφgradCompact i)
      exact hmem.mono_measure Measure.restrict_le_self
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
    have hgradZero (x : GKEK.Pos n) (hx : x ∉ Q) : gradient φ x = 0 := by
      have hnot : x ∉ tsupport φ := fun ht => hx (hφsupport ht)
      have hderiv := fderiv_of_notMem_tsupport (𝕜 := ℝ) (f := φ) hnot
      apply (InnerProductSpace.toDual ℝ (GKEK.Pos n)).injective
      simpa only [toDual_gradient, map_zero] using hderiv
    have hglobalQ : ∫ x, inner ℝ (W x) (gradient φ x) ∂volume =
        ∫ x in Q, inner ℝ (W x) (gradient φ x) ∂volume := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      simp [hgradZero x hx]
    have hWcoord (i : Fin n) : MemLp (fun x => W x i) 2 μ := by
      exact hWmem.continuousLinearMap_comp
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i)
    have hsumIntegrable' (i : Fin n) :
        Integrable (fun x => W x i * fderiv ℝ φ x (e i)) μ :=
      hWcoord i |>.integrable_mul (hφgradMemQ i)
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
          simpa using bcPropBoundedIntegralFinsetSum Finset.univ
            (fun i x => W x i * fderiv ℝ φ x (e i))
            (fun i hi => hsumIntegrable' i)
        _ = _ := by simp [μ]
    have hweakCoord (i : Fin n) :
        ∫ x in Q, W x i * fderiv ℝ φ x (e i) ∂volume =
          -∫ x in Q, DW i i x * φ x ∂volume := by
      have hderivZero (x : GKEK.Pos n) (hx : x ∉ Q) :
          fderiv ℝ φ x (e i) = 0 := by
        have hnot : x ∉ tsupport φ := fun ht => hx (hφsupport ht)
        have hderiv := fderiv_of_notMem_tsupport (𝕜 := ℝ) (f := φ) hnot
        exact congrArg (fun L : GKEK.Pos n →L[ℝ] ℝ => L (e i)) hderiv
      have hφZero (x : GKEK.Pos n) (hx : x ∉ Q) : φ x = 0 := by
        have hnot : x ∉ tsupport φ := fun ht => hx (hφsupport ht)
        exact (image_eq_zero_of_notMem_tsupport hnot)
      have hleft : ∫ x in Q, W x i * fderiv ℝ φ x (e i) ∂volume =
          ∫ x, Q.indicator (fun y => W y i) x * fderiv ℝ φ x (e i) ∂volume := by
        calc
          _ = ∫ x, W x i * fderiv ℝ φ x (e i) ∂volume := by
            apply setIntegral_eq_integral_of_forall_compl_eq_zero
            intro x hx
            simp [hderivZero x hx]
          _ = _ := by
            apply integral_congr_ae
            filter_upwards [] with x
            by_cases hx : x ∈ Q
            · simp [hx]
            · simp [hx, hderivZero x hx]
      have hright : ∫ x, Q.indicator (DW i i) x * φ x ∂volume =
          ∫ x in Q, DW i i x * φ x ∂volume := by
        calc
          _ = ∫ x, DW i i x * φ x ∂volume := by
            apply integral_congr_ae
            filter_upwards [] with x
            by_cases hx : x ∈ Q
            · simp [hx]
            · simp [hx, hφZero x hx]
          _ = _ := by
            symm
            apply setIntegral_eq_integral_of_forall_compl_eq_zero
            intro x hx
            simp [hφZero x hx]
      rw [hleft, hweakPair i i φ hφ hφcompact, hright]
    have htrMemQ : MemLp tr 2 μ := by simpa [μ] using htrMem
    have htrIntegrable : Integrable (fun x => tr x * φ x) μ :=
      htrMemQ.integrable_mul hφMemQ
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
            simpa using bcPropBoundedIntegralFinsetSum Finset.univ
              (fun i x => DW i i x * φ x)
              (fun i hi => (hDWmem i i).integrable_mul hφMemQ)
          have htrEq : ∫ x, tr x * φ x ∂μ =
              ∫ x, ∑ i : Fin n, DW i i x * φ x ∂μ := by
            apply integral_congr_ae
            filter_upwards [] with x
            simp [tr, Finset.sum_mul]
          rw [htrEq, hsumint]
          simp only [Finset.sum_neg_distrib]
          congr 1
    have hweak' := hweakBog φ hφ hφcompact
    rw [hglobalQ, htracePair] at hweak'
    have hpair : ∫ x in Q, tr x * φ x ∂volume =
        ∫ x in Q, f x * φ x ∂volume := by linarith
    have hsetZero : ∫ x in Q, φ x * (tr x - f x) ∂volume = 0 := by
      have hprodTr : Integrable (fun x => φ x * tr x) μ := hφMemQ.integrable_mul htrMemQ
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
          rw [integral_sub hprodTr hprodF, hpairμ]
          ring
    have hglobalZero : ∫ x, φ x * (tr x - f x) ∂volume = 0 := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) ?_]
      · exact hsetZero
      · intro x hx
        have hnot : x ∉ tsupport φ := fun h => hx (hφsupport h)
        have hzero : φ x = 0 := image_eq_zero_of_notMem_tsupport hnot
        simp [hzero]
    simpa [smul_eq_mul] using hglobalZero)
  filter_upwards [hae] with x hx
  intro hxQ
  exact sub_eq_zero.mp (hx hxQ)

/-- Bounded divergence solver and centered-sign estimate. The bounded divergence test and
centered-sign oscillation bound, sourced. -/
theorem bc_bounded_divergence_test {n : ℕ} (hn : 1 ≤ n)
    (θ : GKEK.Pos n → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (hθcompact : HasCompactSupport θ) (hsupp : tsupport θ ⊆ Metric.ball 0 1)
    (hint : ∫ x, θ x ∂volume = 1) :
    let ψ := GKEK.Internal.Wells.bogovskiiUnitProfile θ;
    let A := GKEK.Internal.Wells.bogovskiiA ψ;
    let C₂ := GKEK.Internal.Wells.bogovskiiC2 ψ;
    ∀ c : GKEK.Pos n, ∀ ℓ : ℝ, 0 < ℓ →
      let Q : Set (GKEK.Pos n) := {x | ∀ i : Fin n, |x i - c i| < ℓ / 2};
      (∀ h : GKEK.Pos n → ℝ,
        MemLp h (⊤ : ℝ≥0∞) (volume.restrict Q) →
        (∫ x in Q, h x ∂volume = 0) →
        ∃ W : GKEK.Pos n → GKEK.Pos n,
          ∃ DW : Fin n → Fin n → GKEK.Pos n → ℝ,
            GKEK.Internal.Wells.HasH01Closure Q W DW ∧
            (∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
              -∫ x, inner ℝ (W x) (gradient φ x) ∂volume =
                ∫ x in Q, h x * φ x ∂volume) ∧
            (∀ x ∉ closure Q, W x = 0) ∧
            MemLp W (⊤ : ℝ≥0∞) (volume.restrict Q) ∧
            (eLpNorm (fun x => ‖W x‖) (⊤ : ℝ≥0∞) (volume.restrict Q)).toReal +
              (eLpNorm (fun x => Real.sqrt (∑ i : Fin n, ∑ j : Fin n,
                (DW i j x)^2)) 2 (volume.restrict Q)).toReal ≤
              (A * ℓ + C₂ * ℓ ^ ((n : ℝ) / 2)) *
                (eLpNorm h (⊤ : ℝ≥0∞) (volume.restrict Q)).toReal) ∧
      ∀ (a : GKEK.Pos n → ℝ) (M : Fin n → Fin n → GKEK.Pos n → ℝ)
        (N S : GKEK.Pos n → GKEK.Pos n),
        MemLp a 2 (volume.restrict Q) →
        (∀ i j, MemLp (M i j) 2 (volume.restrict Q)) →
        MemLp N 2 (volume.restrict Q) → MemLp S 1 (volume.restrict Q) →
        (∀ φ : GKEK.Pos n → GKEK.Pos n, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ Q →
          (∫ x in Q, a x *
            (∑ i : Fin n, (fderiv ℝ φ x (EuclideanSpace.single i 1)) i) ∂volume) =
            -(∑ i : Fin n, ∑ j : Fin n,
              ∫ x in Q, M i j x *
                (fderiv ℝ φ x (EuclideanSpace.single i 1)) j ∂volume) -
              ∑ i : Fin n, ∫ x in Q, N x i * φ x i ∂volume +
              ∑ i : Fin n, ∫ x in Q, S x i * φ x i ∂volume) →
        (eLpNorm (fun x =>
          |a x - (volume Q).toReal⁻¹ * ∫ y in Q, a y ∂volume|)
          1 (volume.restrict Q)).toReal ≤
          2 * C₂ * ℓ ^ ((n : ℝ) / 2) *
            (eLpNorm (fun x => Real.sqrt (∑ i : Fin n, ∑ j : Fin n,
              (M i j x)^2)) 2 (volume.restrict Q)).toReal +
          2 * A * ℓ * (ℓ ^ ((n : ℝ) / 2) *
            (eLpNorm N 2 (volume.restrict Q)).toReal +
            (eLpNorm S 1 (volume.restrict Q)).toReal) := by
  classical
  dsimp only
  intro c ℓ hℓ
  constructor
  · intro h hh hmean
    let Q : Set (GKEK.Pos n) := {x | ∀ i : Fin n, |x i - c i| < ℓ / 2}
    have hQ : Q = {x | ∀ i : Fin n, |x i - c i| < ℓ / 2} := rfl
    letI instWellsBcPropBoundedFiniteCubeFirst : IsFiniteMeasure (volume.restrict Q) := by
      refine ⟨?_⟩
      have hfinite : volume Q < ⊤ := by
        rw [bcPropBoundedCubeVolume c ℓ hℓ Q hQ]
        exact ENNReal.ofReal_lt_top
      simpa [Measure.restrict_apply_univ] using hfinite
    have h2 : MemLp h 2 (volume.restrict Q) := hh.mono_exponent (by norm_num)
    have h2bound := bcPropBounded_eLpNorm_two_le_top c ℓ hℓ Q hQ h hh
    have hBog := bc_bogovskii_theorem hn θ hθ hθcompact hsupp hint
    dsimp only at hBog
    rcases hBog c ℓ hℓ with
      ⟨hωsmooth, hωcompact, hωsupport, hωunit, hmain, htop⟩
    let omega : GKEK.Pos n → ℝ := fun x =>
      (ℓ / 2) ^ (-(n : ℝ)) * θ ((ℓ / 2)⁻¹ • (x - c))
    let W := bogovskiiField Q omega hωsmooth hωcompact h
    rcases hmain h h2 hmean with
      ⟨_, DW, hclosure, hWmem2, hDWmem2, hweak, houtside, hWbound2, hDWbound2, _⟩
    rcases htop h hh hmean with ⟨hWmemTop, hWboundTop⟩
    have hWmemTop' : MemLp W (⊤ : ℝ≥0∞) (volume.restrict Q) := by
      simpa [W] using hWmemTop
    have hWboundTop' :
        (eLpNorm (fun x => ‖W x‖) (⊤ : ℝ≥0∞) (volume.restrict Q)).toReal ≤
          GKEK.Internal.Wells.bogovskiiA (GKEK.Internal.Wells.bogovskiiUnitProfile θ) * ℓ *
            (eLpNorm h (⊤ : ℝ≥0∞) (volume.restrict Q)).toReal := by
      simpa [W, omega] using hWboundTop
    have hC₂ : 0 ≤ GKEK.Internal.Wells.bogovskiiC2
        (GKEK.Internal.Wells.bogovskiiUnitProfile θ) := Real.sqrt_nonneg _
    have hDWbound :
        (eLpNorm (fun x => Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (DW i j x) ^ 2))
          2 (volume.restrict Q)).toReal ≤
          GKEK.Internal.Wells.bogovskiiC2
              (GKEK.Internal.Wells.bogovskiiUnitProfile θ) * ℓ ^ ((n : ℝ) / 2) *
            (eLpNorm h (⊤ : ℝ≥0∞) (volume.restrict Q)).toReal := by
      calc
        _ ≤ GKEK.Internal.Wells.bogovskiiC2
              (GKEK.Internal.Wells.bogovskiiUnitProfile θ) *
            (eLpNorm h 2 (volume.restrict Q)).toReal := hDWbound2
        _ ≤ GKEK.Internal.Wells.bogovskiiC2
              (GKEK.Internal.Wells.bogovskiiUnitProfile θ) *
            (ℓ ^ ((n : ℝ) / 2) *
              (eLpNorm h (⊤ : ℝ≥0∞) (volume.restrict Q)).toReal) :=
          mul_le_mul_of_nonneg_left h2bound hC₂
        _ = _ := by ring
    refine ⟨W, DW, hclosure, ?_, houtside, hWmemTop', ?_⟩
    · simpa [W, omega] using hweak
    · calc
        (eLpNorm (fun x => ‖W x‖) (⊤ : ℝ≥0∞) (volume.restrict Q)).toReal +
            (eLpNorm (fun x => Real.sqrt (∑ i : Fin n, ∑ j : Fin n,
              (DW i j x) ^ 2)) 2 (volume.restrict Q)).toReal ≤
            (GKEK.Internal.Wells.bogovskiiA
                (GKEK.Internal.Wells.bogovskiiUnitProfile θ) * ℓ) *
                (eLpNorm h (⊤ : ℝ≥0∞) (volume.restrict Q)).toReal +
              GKEK.Internal.Wells.bogovskiiC2
                (GKEK.Internal.Wells.bogovskiiUnitProfile θ) * ℓ ^ ((n : ℝ) / 2) *
                (eLpNorm h (⊤ : ℝ≥0∞) (volume.restrict Q)).toReal :=
          add_le_add hWboundTop' hDWbound
        _ = _ := by ring
  · intro a M N S ha hM hN hS hpair
    let Q : Set (GKEK.Pos n) := {x | ∀ i : Fin n, |x i - c i| < ℓ / 2}
    have hQ : Q = {x | ∀ i : Fin n, |x i - c i| < ℓ / 2} := rfl
    have hQmeas : MeasurableSet Q := by rw [hQ]; measurability
    have hvolume : volume Q = ENNReal.ofReal (ℓ ^ n) :=
      bcPropBoundedCubeVolume c ℓ hℓ Q hQ
    have hvolumeReal : (volume Q).toReal = ℓ ^ n := by
      rw [hvolume, ENNReal.toReal_ofReal (pow_nonneg hℓ.le n)]
    have hvolumePos : 0 < (volume Q).toReal := by
      rw [hvolumeReal]
      positivity
    let μ : Measure (GKEK.Pos n) := volume.restrict Q
    letI instWellsBcPropBoundedFiniteCubeSecond : IsFiniteMeasure μ := by
      refine ⟨?_⟩
      have hfinite : volume Q < ⊤ := by rw [hvolume]; exact ENNReal.ofReal_lt_top
      simpa [μ, Measure.restrict_apply_univ] using hfinite
    have haQ : MemLp a 2 μ := by simpa [μ, Q] using ha
    have hM_Q : ∀ i j, MemLp (M i j) 2 μ := by simpa [μ, Q] using hM
    have hN_Q : MemLp N 2 μ := by simpa [μ, Q] using hN
    have hS_Q : MemLp S 1 μ := by simpa [μ, Q] using hS
    let meanA : ℝ := (volume Q).toReal⁻¹ * ∫ x in Q, a x ∂volume
    let centeredA : GKEK.Pos n → ℝ := fun x => a x - meanA
    let signA : GKEK.Pos n → ℝ := fun x => Real.sign (centeredA x)
    have hcenteredASM : AEStronglyMeasurable centeredA μ := by
      exact haQ.aestronglyMeasurable.sub aestronglyMeasurable_const
    have hsignAEM : AEMeasurable signA μ := by
      change AEMeasurable (fun x => Real.sign (centeredA x)) μ
      have hmeasSign : Measurable Real.sign := by
        unfold Real.sign
        apply Measurable.ite
        · exact measurableSet_lt measurable_id measurable_const
        · exact measurable_const
        · apply Measurable.ite
          · exact measurableSet_lt measurable_const measurable_id
          · exact measurable_const
          · exact measurable_const
      exact hmeasSign.comp_aemeasurable hcenteredASM.aemeasurable
    have hsignASM : AEStronglyMeasurable signA μ := hsignAEM.aestronglyMeasurable
    have hsignBound : ∀ x, ‖signA x‖ ≤ 1 := by
      intro x
      rw [Real.norm_eq_abs]
      rcases Real.sign_apply_eq (centeredA x) with h | h | h <;> simp [signA, h]
    have hsignTop : MemLp signA (⊤ : ℝ≥0∞) μ :=
      memLp_top_of_bound hsignASM 1 (ae_of_all μ hsignBound)
    have hsignInt : Integrable signA μ :=
      memLp_one_iff_integrable.mp (hsignTop.mono_exponent (by norm_num))
    have hμreal : μ.real Set.univ = (volume Q).toReal := by
      rw [Measure.real_def, Measure.restrict_apply_univ]
    have hsignIntegralBound :
        |∫ x in Q, signA x ∂volume| ≤ (volume Q).toReal := by
      change |∫ x, signA x ∂μ| ≤ (volume Q).toReal
      have habs : |∫ x, signA x ∂μ| ≤ ∫ x, |signA x| ∂μ :=
        abs_integral_le_integral_abs (f := signA) (μ := μ)
      have hmono := integral_mono_ae hsignInt.abs (integrable_const (1 : ℝ))
        (ae_of_all μ fun x => by simpa [Real.norm_eq_abs] using hsignBound x)
      calc
        |∫ x, signA x ∂μ| ≤ ∫ x, |signA x| ∂μ := habs
        _ ≤ ∫ x, (1 : ℝ) ∂μ := hmono
        _ = μ.real Set.univ := by simp
        _ = (volume Q).toReal := hμreal
    let meanSign : ℝ := (volume Q).toReal⁻¹ * ∫ x in Q, signA x ∂volume
    have hmeanSignBound : |meanSign| ≤ 1 := by
      dsimp [meanSign]
      calc
        |(volume Q).toReal⁻¹ * ∫ x in Q, signA x ∂volume| =
            (volume Q).toReal⁻¹ * |∫ x in Q, signA x ∂volume| := by
              rw [abs_mul, abs_of_pos (inv_pos.mpr hvolumePos)]
        _ ≤ (volume Q).toReal⁻¹ * (volume Q).toReal :=
          mul_le_mul_of_nonneg_left hsignIntegralBound (by positivity)
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hvolumePos)
    let h : GKEK.Pos n → ℝ := fun x => signA x - meanSign
    have hbound : ∀ x, ‖h x‖ ≤ 2 := by
      intro x
      calc
        ‖h x‖ ≤ ‖signA x‖ + ‖meanSign‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (hsignBound x) (by simpa [Real.norm_eq_abs] using hmeanSignBound)
        _ = 2 := by norm_num
    have hASM : AEStronglyMeasurable h μ := by
      exact hsignASM.sub aestronglyMeasurable_const
    have hSignTop : MemLp h (⊤ : ℝ≥0∞) μ :=
      memLp_top_of_bound hASM 2 (ae_of_all μ hbound)
    have hμnz : μ ≠ 0 := by
      intro hz
      have hrealzero : μ.real Set.univ = 0 := by
        rw [Measure.real_def]
        have hsetzero : μ Set.univ = 0 := by rw [hz]; simp
        rw [hsetzero]
        simp
      rw [hμreal] at hrealzero
      exact (ne_of_gt hvolumePos) hrealzero
    have htopBound : (eLpNorm h (⊤ : ℝ≥0∞) μ).toReal ≤ 2 :=
      bcPropBounded_eLpNormTop_toReal_le hSignTop hμnz (ae_of_all μ hbound)
    have hmean : ∫ x in Q, h x ∂volume = 0 := by
      change ∫ x, h x ∂μ = 0
      rw [show h = fun x => signA x - meanSign from rfl]
      rw [integral_sub hsignInt (integrable_const meanSign), integral_const,
        smul_eq_mul, hμreal]
      have hrestrict : ∫ x, signA x ∂μ = ∫ x in Q, signA x ∂volume := rfl
      rw [hrestrict]
      dsimp [meanSign]
      have hv : (volume Q).toReal ≠ 0 := ne_of_gt hvolumePos
      calc
        (∫ x in Q, signA x ∂volume) -
            (volume Q).toReal * ((volume Q).toReal⁻¹ * ∫ x in Q, signA x ∂volume) =
            (∫ x in Q, signA x ∂volume) - ∫ x in Q, signA x ∂volume := by
              rw [← mul_assoc, mul_inv_cancel₀ hv, one_mul]
        _ = 0 := sub_self _
    have hQopen : IsOpen Q := by
      have hcoord (i : Fin n) : Continuous (fun x : GKEK.Pos n => x i) := by
        change Continuous (fun x : PiLp 2 (fun _ : Fin n => ℝ) => x.ofLp i)
        exact PiLp.continuous_apply 2 _ i
      have hi (i : Fin n) : IsOpen {x : GKEK.Pos n | |x i - c i| < ℓ / 2} :=
        isOpen_lt (continuous_abs.comp ((hcoord i).sub continuous_const)) continuous_const
      have hset : Q = ⋂ i : Fin n, {x : GKEK.Pos n | |x i - c i| < ℓ / 2} := by
        ext x
        simp [Q]
      rw [hset]
      exact isOpen_iInter_of_finite hi
    let ψ := GKEK.Internal.Wells.bogovskiiUnitProfile θ
    let A := GKEK.Internal.Wells.bogovskiiA ψ
    let C₂ := GKEK.Internal.Wells.bogovskiiC2 ψ
    have hBog := bc_bogovskii_theorem hn θ hθ hθcompact hsupp hint
    dsimp only at hBog
    rcases hBog c ℓ hℓ with
      ⟨hωsmooth, hωcompact, hωsupport, hωunit, hmain, hBogTop⟩
    let omega : GKEK.Pos n → ℝ := fun x =>
      (ℓ / 2) ^ (-(n : ℝ)) * θ ((ℓ / 2)⁻¹ • (x - c))
    let W := bogovskiiField Q omega hωsmooth hωcompact h
    have h2 : MemLp h 2 μ := hSignTop.mono_exponent (by norm_num)
    have h2bound : (eLpNorm h 2 μ).toReal ≤ ℓ ^ ((n : ℝ) / 2) *
        (eLpNorm h (⊤ : ℝ≥0∞) μ).toReal :=
      bcPropBounded_eLpNorm_two_le_top c ℓ hℓ Q hQ h hSignTop
    rcases hmain h h2 hmean with
      ⟨_, DW, hclosure, hWmem2, hDWmem2, hweakBog, houtside, hWbound2,
        hDWbound2, _⟩
    rcases hBogTop h hSignTop hmean with ⟨hWmemTop, hWboundTop⟩
    have hAnonneg : 0 ≤ A := by
      dsimp [A, GKEK.Internal.Wells.bogovskiiA]
      apply mul_nonneg
      · apply mul_nonneg
        · exact ENNReal.toReal_nonneg
        · positivity
      · exact Real.sSup_nonneg (by
          intro z hz
          rcases hz with ⟨x, rfl⟩
          exact abs_nonneg _)
    have hC₂ : 0 ≤ C₂ := by
      dsimp [C₂]
      exact Real.sqrt_nonneg _
    have hWboundTop' :
        (eLpNorm (fun x => ‖W x‖) (⊤ : ℝ≥0∞) μ).toReal ≤ A * ℓ *
          (eLpNorm h (⊤ : ℝ≥0∞) μ).toReal := by
      simpa [A, W, omega, ψ] using hWboundTop
    have hWnormTopBound :
        (eLpNorm (fun x => ‖W x‖) (⊤ : ℝ≥0∞) μ).toReal ≤ 2 * A * ℓ := by
      calc
        _ ≤ A * ℓ * (eLpNorm h (⊤ : ℝ≥0∞) μ).toReal := hWboundTop'
        _ ≤ A * ℓ * 2 := by
          apply mul_le_mul_of_nonneg_left htopBound
          exact mul_nonneg hAnonneg hℓ.le
        _ = 2 * A * ℓ := by ring
    have hWaeBound : ∀ᵐ x ∂μ, ‖W x‖ ≤ 2 * A * ℓ := by
      have htopNorm := ae_le_lpNorm_exponent_top hWmemTop.norm
      have hLpBound : lpNorm (fun y => ‖W y‖) (⊤ : ℝ≥0∞) μ ≤ 2 * A * ℓ := by
        rw [MeasureTheory.toReal_eLpNorm] at hWnormTopBound
        exact hWnormTopBound
      filter_upwards [htopNorm] with x hx
      have hx' : ‖W x‖ ≤ lpNorm (fun y => ‖W y‖) (⊤ : ℝ≥0∞) μ := by
        simpa only [norm_norm] using hx
      exact hx'.trans hLpBound
    have hpairForBc : ∀ φ : GKEK.Pos n → GKEK.Pos n, ContDiff ℝ ∞ φ →
        HasCompactSupport φ → tsupport φ ⊆ Q →
        ∫ x in Q, a x * (∑ j : Fin n,
          fderiv ℝ (fun y => φ y j) x (EuclideanSpace.single j 1)) ∂volume =
        -∑ i : Fin n, ∑ j : Fin n,
          ∫ x in Q, M i j x * fderiv ℝ (fun y => φ y j) x
            (EuclideanSpace.single i 1) ∂volume -
          ∫ x in Q, inner ℝ (N x) (φ x) ∂volume +
          ∫ x in Q, inner ℝ (S x) (φ x) ∂volume := by
      intro φ hφ hφcompact hφsupport
      let e (i : Fin n) : GKEK.Pos n := EuclideanSpace.single i 1
      let L (i : Fin n) : GKEK.Pos n →L[ℝ] ℝ :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
      have hcomponent (i : Fin n) (x : GKEK.Pos n) (v : GKEK.Pos n) :
          fderiv ℝ (fun y => φ y i) x v = (fderiv ℝ φ x v) i := by
        change fderiv ℝ ((L i) ∘ φ) x v = (fderiv ℝ φ x v) i
        rw [ContinuousLinearMap.fderiv_comp_left (g := L i)
          ((hφ.differentiable (by norm_num)) x)]
        simp [L, EuclideanSpace.proj, PiLp.proj_apply]
      have hdiv (x : GKEK.Pos n) :
          (∑ i : Fin n, (fderiv ℝ φ x (EuclideanSpace.single i 1)).ofLp i) =
            ∑ j : Fin n, fderiv ℝ (fun y => φ y j) x (EuclideanSpace.single j 1) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hcomponent i x (EuclideanSpace.single i 1)]
      have hφmem : MemLp φ 2 μ := by
        have hmem : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφcompact
        exact hmem.mono_measure Measure.restrict_le_self
      have hNcoord (i : Fin n) : MemLp (fun x => N x i) 2 μ := by
        exact hN_Q.continuousLinearMap_comp (PiLp.proj (𝕜 := ℝ) 2 _ i)
      have hScoord (i : Fin n) : MemLp (fun x => S x i) 1 μ := by
        exact hS_Q.continuousLinearMap_comp (PiLp.proj (𝕜 := ℝ) 2 _ i)
      have hφcoord (i : Fin n) : MemLp (fun x => φ x i) 2 μ := by
        exact hφmem.continuousLinearMap_comp (PiLp.proj (𝕜 := ℝ) 2 _ i)
      obtain ⟨Bφ, hBφ⟩ := hφ.continuous.bounded_above_of_compact_support hφcompact
      have hφcoordTop (i : Fin n) : MemLp (fun x => φ x i) (⊤ : ℝ≥0∞) μ :=
        memLp_top_of_bound (hφcoord i).aestronglyMeasurable Bφ
          (ae_of_all μ fun x =>
            (PiLp.norm_apply_le (p := (2 : ℝ≥0∞)) (φ x) i).trans (hBφ x))
      have hNprod (i : Fin n) : Integrable (fun x => N x i * φ x i) μ :=
        (hNcoord i).integrable_mul (hφcoord i)
      have hSprod (i : Fin n) : Integrable (fun x => S x i * φ x i) μ :=
        by
          have hprod := (memLp_one_iff_integrable.mp (hScoord i)).mul_of_top_right
            (hφcoordTop i)
          exact hprod.congr (ae_of_all μ fun x => by dsimp; ring)
      have hNsum :
          ∫ x, (∑ i : Fin n, N x i * φ x i) ∂μ =
            ∑ i : Fin n, ∫ x, N x i * φ x i ∂μ := by
        simpa using bcPropBoundedIntegralFinsetSum Finset.univ
          (fun i x => N x i * φ x i) (fun i hi => hNprod i)
      have hSsum :
          ∫ x, (∑ i : Fin n, S x i * φ x i) ∂μ =
            ∑ i : Fin n, ∫ x, S x i * φ x i ∂μ := by
        simpa using bcPropBoundedIntegralFinsetSum Finset.univ
          (fun i x => S x i * φ x i) (fun i hi => hSprod i)
      have hNinner (x : GKEK.Pos n) :
          inner ℝ (N x) (φ x) = ∑ i : Fin n, N x i * φ x i := by
        simp [PiLp.inner_apply, mul_comm]
      have hSinner (x : GKEK.Pos n) :
          inner ℝ (S x) (φ x) = ∑ i : Fin n, S x i * φ x i := by
        simp [PiLp.inner_apply, mul_comm]
      have hNint : ∫ x in Q, inner ℝ (N x) (φ x) ∂volume =
          ∑ i : Fin n, ∫ x in Q, N x i * φ x i ∂volume := by
        calc
          _ = ∫ x, inner ℝ (N x) (φ x) ∂μ := rfl
          _ = ∫ x, ∑ i : Fin n, N x i * φ x i ∂μ := by
            apply integral_congr_ae
            filter_upwards [] with x
            exact hNinner x
          _ = ∑ i : Fin n, ∫ x, N x i * φ x i ∂μ := by
            simpa using hNsum
          _ = _ := by simp [μ]
      have hSint : ∫ x in Q, inner ℝ (S x) (φ x) ∂volume =
          ∑ i : Fin n, ∫ x in Q, S x i * φ x i ∂volume := by
        calc
          _ = ∫ x, inner ℝ (S x) (φ x) ∂μ := rfl
          _ = ∫ x, ∑ i : Fin n, S x i * φ x i ∂μ := by
            apply integral_congr_ae
            filter_upwards [] with x
            exact hSinner x
          _ = ∑ i : Fin n, ∫ x, S x i * φ x i ∂μ := by
            simpa using hSsum
          _ = _ := by simp [μ]
      have hsource := hpair φ hφ hφcompact hφsupport
      have hdivInt :
          ∫ x in Q, a x *
              (∑ i : Fin n, (fderiv ℝ φ x (EuclideanSpace.single i 1)).ofLp i) ∂volume =
            ∫ x in Q, a x *
              (∑ j : Fin n, fderiv ℝ (fun y => φ y j) x
                (EuclideanSpace.single j 1)) ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [hdiv x]
      rw [hdivInt] at hsource
      simp_rw [← hcomponent] at hsource
      rw [← hNint, ← hSint] at hsource
      exact hsource
    have hpairExtension := bc_pair c ℓ hℓ Q hQ a M N S haQ hM_Q hN_Q hS_Q hpairForBc
      W DW hclosure (2 * A * ℓ) (by positivity) hWaeBound
    rcases hpairExtension with
      ⟨hPairInt, Wm, hWmProps, hconvValue, hconvDerivative, hWmAE, hWmSupport,
        hWmMem, hDWMem, hweakPair⟩
    have htrace := bcPropBoundedTraceEqOfWeakDivergence Q hQopen W DW h h2
      hWmem2 hDWmem2 hweakBog hweakPair
    have htraceμ : ∀ᵐ x ∂μ, (∑ i : Fin n, DW i i x) = h x :=
      (ae_restrict_iff' hQmeas).2 htrace
    have haInt : Integrable a μ :=
      memLp_one_iff_integrable.mp (haQ.mono_exponent (by norm_num))
    have hcenteredInt : Integrable centeredA μ :=
      haInt.sub (integrable_const meanA)
    have hmeanAInt : ∫ x, a x ∂μ = meanA * (volume Q).toReal := by
      change ∫ x in Q, a x ∂volume = _
      dsimp [meanA]
      field_simp [ne_of_gt hvolumePos]
    have hmeanSignInt : ∫ x, signA x ∂μ = meanSign * (volume Q).toReal := by
      change ∫ x in Q, signA x ∂volume = _
      dsimp [meanSign]
      field_simp [ne_of_gt hvolumePos]
    have hsignAbs (x : GKEK.Pos n) :
        centeredA x * signA x = |centeredA x| := by
      change centeredA x * Real.sign (centeredA x) = |centeredA x|
      by_cases hp : 0 < centeredA x
      · rw [Real.sign_of_pos hp]
        simp [abs_of_pos hp]
      · by_cases hn : centeredA x < 0
        · rw [Real.sign_of_neg hn]
          simp [abs_of_neg hn]
        · have hz : centeredA x = 0 := by linarith
          simp [hz]
    have hcenterSignIntegrable : Integrable (fun x => centeredA x * signA x) μ :=
      hcenteredInt.mul_bdd hsignASM
        (ae_of_all μ fun x => by
          simpa [Real.norm_eq_abs] using hsignBound x)
    have hmeanASignIntegrable : Integrable (fun x => meanA * signA x) μ :=
      hsignInt.const_mul meanA
    have hmeanAaIntegrable : Integrable (fun x => meanSign * a x) μ :=
      haInt.const_mul meanSign
    have hcenterSignPair :
        ∫ x, centeredA x * signA x ∂μ = ∫ x, |centeredA x| ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact hsignAbs x
    have hpairCenter :
        ∫ x, a x * h x ∂μ = ∫ x, |centeredA x| ∂μ := by
      calc
        ∫ x, a x * h x ∂μ =
            ∫ x, (centeredA x * signA x + meanA * signA x - meanSign * a x) ∂μ := by
          apply integral_congr_ae
          filter_upwards [] with x
          dsimp [h, centeredA]
          ring
        _ = (∫ x, centeredA x * signA x ∂μ) +
              (∫ x, meanA * signA x ∂μ) -
              ∫ x, meanSign * a x ∂μ := by
          calc
            ∫ x, centeredA x * signA x + meanA * signA x - meanSign * a x ∂μ =
                (∫ x, centeredA x * signA x + meanA * signA x ∂μ) -
                  ∫ x, meanSign * a x ∂μ := by
              simpa only [Pi.add_apply, Pi.sub_apply] using
                (integral_sub (hcenterSignIntegrable.add hmeanASignIntegrable)
                  hmeanAaIntegrable)
            _ = _ := by
              have hadd : ∫ x, centeredA x * signA x + meanA * signA x ∂μ =
                  (∫ x, centeredA x * signA x ∂μ) +
                    ∫ x, meanA * signA x ∂μ := by
                simpa only [Pi.add_apply] using
                  (integral_add hcenterSignIntegrable hmeanASignIntegrable)
              exact congrArg (fun z : ℝ => z - ∫ x, meanSign * a x ∂μ) hadd
        _ = (∫ x, |centeredA x| ∂μ) := by
          rw [hcenterSignPair]
          have hconstSign : ∫ x, meanA * signA x ∂μ =
              meanA * ∫ x, signA x ∂μ := by
            simpa [smul_eq_mul] using (integral_const_mul meanA signA)
          have hconstA : ∫ x, meanSign * a x ∂μ =
              meanSign * ∫ x, a x ∂μ := by
            simpa [smul_eq_mul] using (integral_const_mul meanSign a)
          rw [hconstSign, hconstA, hmeanSignInt, hmeanAInt]
          ring
    have hcenteredMem1 : MemLp centeredA 1 μ :=
      memLp_one_iff_integrable.mpr hcenteredInt
    have hcenteredL1 :
        (eLpNorm (fun x => |a x -
          (volume Q).toReal⁻¹ * ∫ y in Q, a y ∂volume|) 1 μ).toReal =
          ∫ x, |centeredA x| ∂μ := by
      have habs : eLpNorm (fun x => |centeredA x|) 1 μ = eLpNorm centeredA 1 μ := by
        simpa only [Real.norm_eq_abs] using eLpNorm_norm centeredA hcenteredASM
      calc
        _ = (eLpNorm (fun x => |centeredA x|) 1 μ).toReal := by
          congr 1
        _ = (eLpNorm centeredA 1 μ).toReal := congrArg ENNReal.toReal habs
        _ = ∫ x, |centeredA x| ∂μ := by
          simpa only [Real.norm_eq_abs] using
            bcPropBounded_eLpNorm_one_toReal_eq_integral_norm hcenteredMem1
    let mVec : GKEK.Pos n → EuclideanSpace ℝ (Fin n × Fin n) := fun x =>
      WithLp.toLp 2 (fun ij : Fin n × Fin n => M ij.1 ij.2 x)
    let dVec : GKEK.Pos n → EuclideanSpace ℝ (Fin n × Fin n) := fun x =>
      WithLp.toLp 2 (fun ij : Fin n × Fin n => DW ij.2 ij.1 x)
    let mFrob : GKEK.Pos n → ℝ := fun x =>
      Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (M i j x) ^ 2)
    let dFrob : GKEK.Pos n → ℝ := fun x =>
      Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (DW i j x) ^ 2)
    have hmVecMem : MemLp mVec 2 μ := by
      rw [memLp_piLp_iff]
      intro ij
      simpa [mVec] using hM_Q ij.1 ij.2
    have hdVecMem : MemLp dVec 2 μ := by
      rw [memLp_piLp_iff]
      intro ij
      simpa [dVec] using hDWmem2 ij.2 ij.1
    have hmVecNorm (x : GKEK.Pos n) : ‖mVec x‖ = mFrob x := by
      rw [EuclideanSpace.norm_eq]
      simp [mVec, mFrob, Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs]
    have hdVecNorm (x : GKEK.Pos n) : ‖dVec x‖ = dFrob x := by
      simp only [EuclideanSpace.norm_eq, dVec, Real.norm_eq_abs, sq_abs]
      congr 1
      calc
        (∑ ij : Fin n × Fin n, (DW ij.2 ij.1 x) ^ 2) =
            ∑ i : Fin n, ∑ j : Fin n, (DW j i x) ^ 2 := by
          rw [Fintype.sum_prod_type]
        _ = ∑ i : Fin n, ∑ j : Fin n, (DW i j x) ^ 2 := by
          rw [Finset.sum_comm]
    have hmVecNormE : eLpNorm (fun x => ‖mVec x‖) 2 μ = eLpNorm mFrob 2 μ := by
      apply eLpNorm_congr_ae
      exact ae_of_all μ hmVecNorm
    have hdVecNormE : eLpNorm (fun x => ‖dVec x‖) 2 μ = eLpNorm dFrob 2 μ := by
      apply eLpNorm_congr_ae
      exact ae_of_all μ hdVecNorm
    have hmInner (x : GKEK.Pos n) :
        inner ℝ (mVec x) (dVec x) = ∑ i : Fin n, ∑ j : Fin n,
          M i j x * DW j i x := by
      simp [mVec, dVec, PiLp.inner_apply, Fintype.sum_prod_type, mul_comm]
    let mprod : Fin n × Fin n → GKEK.Pos n → ℝ := fun ij x =>
      M ij.1 ij.2 x * DW ij.2 ij.1 x
    have hmprodInt (ij : Fin n × Fin n) : Integrable (mprod ij) μ :=
      (hM_Q ij.1 ij.2).integrable_mul (hDWmem2 ij.2 ij.1)
    have hmprodSumInt :
        ∫ x, (∑ ij : Fin n × Fin n, mprod ij x) ∂μ =
          ∑ ij : Fin n × Fin n, ∫ x, mprod ij x ∂μ := by
      simpa using bcPropBoundedIntegralFinsetSum Finset.univ mprod
        (fun ij hij => hmprodInt ij)
    have hmIntegral :
        (∑ i : Fin n, ∑ j : Fin n, ∫ x in Q, M i j x * DW j i x ∂volume) =
          ∫ x, inner ℝ (mVec x) (dVec x) ∂μ := by
      calc
        _ = ∑ ij : Fin n × Fin n, ∫ x, mprod ij x ∂μ := by
          simp [mprod, μ, Fintype.sum_prod_type]
        _ = ∫ x, ∑ ij : Fin n × Fin n, mprod ij x ∂μ := hmprodSumInt.symm
        _ = ∫ x, inner ℝ (mVec x) (dVec x) ∂μ := by
          apply integral_congr_ae
          filter_upwards [] with x
          rw [hmInner x]
          simp [mprod, Fintype.sum_prod_type]
    have hmNormMem : MemLp (fun x => ‖mVec x‖) 2 μ := hmVecMem.norm
    have hdNormMem : MemLp (fun x => ‖dVec x‖) 2 μ := hdVecMem.norm
    have hmNormProdInt : Integrable (fun x => ‖mVec x‖ * ‖dVec x‖) μ :=
      hmNormMem.integrable_mul hdNormMem
    have hmInnerInt : Integrable (fun x => inner ℝ (mVec x) (dVec x)) μ :=
      hmNormProdInt.mono' (hmVecMem.aestronglyMeasurable.inner hdVecMem.aestronglyMeasurable)
        (ae_of_all μ fun x => norm_inner_le_norm (mVec x) (dVec x))
    have hmTermBound :
        |∫ x, inner ℝ (mVec x) (dVec x) ∂μ| ≤
          (eLpNorm mFrob 2 μ).toReal * (eLpNorm dFrob 2 μ).toReal := by
      calc
        |∫ x, inner ℝ (mVec x) (dVec x) ∂μ| ≤
            ∫ x, |inner ℝ (mVec x) (dVec x)| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ x, ‖mVec x‖ * ‖dVec x‖ ∂μ := by
          apply integral_mono_ae hmInnerInt.abs hmNormProdInt
          filter_upwards [] with x
          calc
            |inner ℝ (mVec x) (dVec x)| = ‖inner ℝ (mVec x) (dVec x)‖ := by
              rw [Real.norm_eq_abs]
            _ ≤ ‖mVec x‖ * ‖dVec x‖ := norm_inner_le_norm _ _
        _ ≤ (eLpNorm mFrob 2 μ).toReal * (eLpNorm dFrob 2 μ).toReal := by
          rw [← hmVecNormE, ← hdVecNormE]
          simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
            bcPropBoundedL2Holder hmNormMem hdNormMem
    have hDnormBound :
        (eLpNorm (fun x => ‖dVec x‖) 2 μ).toReal ≤ 2 * C₂ * ℓ ^ ((n : ℝ) / 2) := by
      rw [hdVecNormE]
      calc
        (eLpNorm dFrob 2 μ).toReal ≤ C₂ * (eLpNorm h 2 μ).toReal := by
          simpa [dFrob, μ, C₂] using hDWbound2
        _ ≤ C₂ * (ℓ ^ ((n : ℝ) / 2) * (eLpNorm h (⊤ : ℝ≥0∞) μ).toReal) :=
          mul_le_mul_of_nonneg_left h2bound hC₂
        _ ≤ C₂ * (ℓ ^ ((n : ℝ) / 2) * 2) := by
          apply mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left htopBound (by positivity))
          exact hC₂
        _ = 2 * C₂ * ℓ ^ ((n : ℝ) / 2) := by ring
    have hDnormBound' :
        (eLpNorm dFrob 2 μ).toReal ≤ 2 * C₂ * ℓ ^ ((n : ℝ) / 2) := by
      rw [← hdVecNormE]
      exact hDnormBound
    have hmTermBound' :
        |∫ x, inner ℝ (mVec x) (dVec x) ∂μ| ≤
          2 * C₂ * ℓ ^ ((n : ℝ) / 2) * (eLpNorm mFrob 2 μ).toReal := by
      calc
        _ ≤ (eLpNorm mFrob 2 μ).toReal * (eLpNorm dFrob 2 μ).toReal := hmTermBound
        _ ≤ (eLpNorm mFrob 2 μ).toReal * (2 * C₂ * ℓ ^ ((n : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hDnormBound' (by positivity)
        _ = _ := by ring
    have hWnormMem : MemLp (fun x => ‖W x‖) 2 μ := hWmem2.norm
    have hWnorm2Bound :
        (eLpNorm (fun x => ‖W x‖) 2 μ).toReal ≤
          2 * A * ℓ * ℓ ^ ((n : ℝ) / 2) := by
      calc
        (eLpNorm (fun x => ‖W x‖) 2 μ).toReal ≤
            A * ℓ * (eLpNorm h 2 μ).toReal := by
          simpa [W, omega, A, ψ] using hWbound2
        _ ≤ A * ℓ * (ℓ ^ ((n : ℝ) / 2) *
            (eLpNorm h (⊤ : ℝ≥0∞) μ).toReal) :=
          mul_le_mul_of_nonneg_left h2bound (mul_nonneg hAnonneg hℓ.le)
        _ ≤ A * ℓ * (ℓ ^ ((n : ℝ) / 2) * 2) := by
          apply mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left htopBound (by positivity))
          exact mul_nonneg hAnonneg hℓ.le
        _ = 2 * A * ℓ * ℓ ^ ((n : ℝ) / 2) := by ring
    have hNnormMem : MemLp (fun x => ‖N x‖) 2 μ := hN_Q.norm
    have hNnormProdInt : Integrable (fun x => ‖N x‖ * ‖W x‖) μ :=
      hNnormMem.integrable_mul hWnormMem
    have hNinnerInt : Integrable (fun x => inner ℝ (N x) (W x)) μ :=
      hNnormProdInt.mono' (hN_Q.aestronglyMeasurable.inner hWmem2.aestronglyMeasurable)
        (ae_of_all μ fun x => norm_inner_le_norm (N x) (W x))
    have hNtermBound :
        |∫ x, inner ℝ (N x) (W x) ∂μ| ≤
          2 * A * ℓ * (ℓ ^ ((n : ℝ) / 2) * (eLpNorm N 2 μ).toReal) := by
      calc
        |∫ x, inner ℝ (N x) (W x) ∂μ| ≤
            ∫ x, ‖N x‖ * ‖W x‖ ∂μ := by
          calc
            _ ≤ ∫ x, |inner ℝ (N x) (W x)| ∂μ := abs_integral_le_integral_abs
            _ ≤ _ := by
              apply integral_mono_ae hNinnerInt.abs hNnormProdInt
              filter_upwards [] with x
              calc
                |inner ℝ (N x) (W x)| = ‖inner ℝ (N x) (W x)‖ := by
                  rw [Real.norm_eq_abs]
                _ ≤ ‖N x‖ * ‖W x‖ := norm_inner_le_norm _ _
        _ ≤ (eLpNorm (fun x => ‖N x‖) 2 μ).toReal *
              (eLpNorm (fun x => ‖W x‖) 2 μ).toReal :=
          by simpa [Real.norm_eq_abs] using bcPropBoundedL2Holder hNnormMem hWnormMem
        _ = (eLpNorm N 2 μ).toReal *
              (eLpNorm (fun x => ‖W x‖) 2 μ).toReal := by
          rw [eLpNorm_norm N hN_Q.aestronglyMeasurable]
        _ ≤ (eLpNorm N 2 μ).toReal *
              (2 * A * ℓ * ℓ ^ ((n : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hWnorm2Bound ENNReal.toReal_nonneg
        _ = _ := by ring
    have hSnormMem : MemLp (fun x => ‖S x‖) 1 μ := hS_Q.norm
    have hSnormInt : Integrable (fun x => ‖S x‖) μ :=
      memLp_one_iff_integrable.mp hSnormMem
    have hSinnerInt : Integrable (fun x => inner ℝ (S x) (W x)) μ := by
      apply (hSnormInt.mul_const (2 * A * ℓ)).mono'
        (hS_Q.aestronglyMeasurable.inner hWmem2.aestronglyMeasurable)
      filter_upwards [hWaeBound] with x hx
      calc
        ‖inner ℝ (S x) (W x)‖ ≤ ‖S x‖ * ‖W x‖ := norm_inner_le_norm _ _
        _ ≤ ‖S x‖ * (2 * A * ℓ) :=
          mul_le_mul_of_nonneg_left hx (norm_nonneg _)
        _ = ‖S x‖ * (2 * A * ℓ) := rfl
    have hSone : (eLpNorm S 1 μ).toReal = ∫ x, ‖S x‖ ∂μ :=
      bcPropBounded_eLpNorm_one_toReal_eq_integral_norm hS_Q
    have hStermBound :
        |∫ x, inner ℝ (S x) (W x) ∂μ| ≤
          2 * A * ℓ * (eLpNorm S 1 μ).toReal := by
      calc
        |∫ x, inner ℝ (S x) (W x) ∂μ| ≤
            ∫ x, ‖S x‖ * (2 * A * ℓ) ∂μ := by
          calc
            _ ≤ ∫ x, |inner ℝ (S x) (W x)| ∂μ := abs_integral_le_integral_abs
            _ ≤ _ := by
              apply integral_mono_ae hSinnerInt.abs (hSnormInt.mul_const (2 * A * ℓ))
              filter_upwards [hWaeBound] with x hx
              calc
                |inner ℝ (S x) (W x)| = ‖inner ℝ (S x) (W x)‖ := by
                  rw [Real.norm_eq_abs]
                _ ≤ ‖S x‖ * ‖W x‖ := norm_inner_le_norm _ _
                _ ≤ ‖S x‖ * (2 * A * ℓ) :=
                  mul_le_mul_of_nonneg_left hx (norm_nonneg _)
        _ = 2 * A * ℓ * ∫ x, ‖S x‖ ∂μ := by
          rw [integral_mul_const]
          ring
        _ = _ := by rw [← hSone]
    have hLHSabs : ∫ x, a x * (∑ i : Fin n, DW i i x) ∂μ =
        ∫ x, |centeredA x| ∂μ := by
      calc
        _ = ∫ x, a x * h x ∂μ := by
          apply integral_congr_ae
          filter_upwards [htraceμ] with x hx
          rw [hx]
        _ = _ := hpairCenter
    have hPairμ :
        ∫ x, a x * (∑ i : Fin n, DW i i x) ∂μ =
          -(∑ i : Fin n, ∑ j : Fin n,
            ∫ x in Q, M i j x * DW j i x ∂volume) -
            ∫ x, inner ℝ (N x) (W x) ∂μ +
            ∫ x, inner ℝ (S x) (W x) ∂μ := by
      simpa [μ] using hPairInt
    rw [hmIntegral] at hPairμ
    have hmNegBound :
        -(∫ x, inner ℝ (mVec x) (dVec x) ∂μ) ≤
          2 * C₂ * ℓ ^ ((n : ℝ) / 2) * (eLpNorm mFrob 2 μ).toReal :=
      (neg_le_abs _).trans hmTermBound'
    have hNNegBound :
        -(∫ x, inner ℝ (N x) (W x) ∂μ) ≤
          2 * A * ℓ * (ℓ ^ ((n : ℝ) / 2) * (eLpNorm N 2 μ).toReal) :=
      (neg_le_abs _).trans hNtermBound
    have hSPosBound :
        ∫ x, inner ℝ (S x) (W x) ∂μ ≤ 2 * A * ℓ * (eLpNorm S 1 μ).toReal :=
      (le_abs_self _).trans hStermBound
    have hAbsBound :
        ∫ x, |centeredA x| ∂μ ≤
          2 * C₂ * ℓ ^ ((n : ℝ) / 2) * (eLpNorm mFrob 2 μ).toReal +
          2 * A * ℓ * (ℓ ^ ((n : ℝ) / 2) * (eLpNorm N 2 μ).toReal +
            (eLpNorm S 1 μ).toReal) := by
      rw [hLHSabs] at hPairμ
      linarith [hPairμ, hmNegBound, hNNegBound, hSPosBound]
    calc
      _ = ∫ x, |centeredA x| ∂μ := hcenteredL1
      _ ≤ 2 * C₂ * ℓ ^ ((n : ℝ) / 2) * (eLpNorm mFrob 2 μ).toReal +
          2 * A * ℓ * (ℓ ^ ((n : ℝ) / 2) * (eLpNorm N 2 μ).toReal +
            (eLpNorm S 1 μ).toReal) := hAbsBound
      _ = _ := by ring

end GKEK.Internal.Wells
