/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Zero-trace Poincaré estimate on a cube
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal

namespace GKEK.Internal.Wells

/-- The interval estimate for a compactly supported smooth function, obtained by integrating its
one-dimensional derivative and applying Hölder. This proof follows the slab argument in Tau Ceti's
`Analysis/Sobolev/Poincare/Slab.lean` (Apache-2.0, Copyright The Tau Ceti contributors, 2026). -/
private theorem eq_zero_of_support_subset_Icc {F : Type*} [TopologicalSpace F] [T2Space F] [Zero F]
    {g : ℝ → F} {a b : ℝ} (hg : Continuous g)
    (hsupp : Function.support g ⊆ Icc a b) : g a = 0 := by
  refine tendsto_nhds_unique (f := g) (l := 𝓝[<] a)
    hg.continuousAt.continuousWithinAt.tendsto ?_
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with t ht
  by_contra h
  exact absurd (hsupp (Function.mem_support.2 fun h' => h h'.symm)).1 (not_le.2 ht)

private theorem support_enorm_rpow_subset_Ioc {F : Type*} [NormedAddCommGroup F]
    {g : ℝ → F} {a b : ℝ} {r : ℝ} (hsupp : Function.support g ⊆ Icc a b)
    (hga : g a = 0) (hr : 0 < r) :
    Function.support (fun t => ‖g t‖ₑ ^ r) ⊆ Ioc a b := by
  intro t ht
  have hgt : g t ≠ 0 := fun h => ht (by simp [h, ENNReal.zero_rpow_of_pos hr])
  have htm := hsupp (Function.mem_support.2 hgt)
  exact ⟨htm.1.lt_of_ne fun h => hgt (h ▸ hga), htm.2⟩

private theorem enorm_le_lintegral_enorm_deriv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g g' : ℝ → F} {a b : ℝ}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g') (hga : g a = 0)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖g t‖ₑ ≤ ∫⁻ s in Ioc a b, ‖g' s‖ₑ := by
  have hderiv : deriv g = g' := funext fun x => (hg x).deriv
  have hC1 : ContDiff ℝ 1 g :=
    contDiff_one_iff_deriv.2 ⟨fun x => (hg x).differentiableAt, hderiv ▸ hg'⟩
  calc ‖g t‖ₑ = ‖g t - g a‖ₑ := by rw [hga, sub_zero]
    _ ≤ ∫⁻ s in Icc a t, ‖deriv g s‖ₑ :=
      eNorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hC1.contDiffOn ht.1
    _ = ∫⁻ s in Ioc a t, ‖g' s‖ₑ := by rw [hderiv, setLIntegral_congr Ioc_ae_eq_Icc]
    _ ≤ ∫⁻ s in Ioc a b, ‖g' s‖ₑ :=
      lintegral_mono_set (Ioc_subset_Ioc_right ht.2)

/-- Hölder's bound for an extended nonnegative integral. Adapted from Tau Ceti's
`MeasureTheory/Function/Lp/LIntegralRpow.lean` (Apache-2.0, Copyright The Tau Ceti contributors,
2026); the argument uses Mathlib's Lp Hölder inequality. -/
private theorem rpow_lintegral_le_measure_univ_rpow_mul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u : α → ℝ≥0∞} {r : ℝ} (hr : 1 ≤ r) :
    (∫⁻ x, u x ∂μ) ^ r ≤ μ Set.univ ^ (r - 1) * ∫⁻ x, u x ^ r ∂μ := by
  have main (g : α → ℝ≥0∞) (hu : AEMeasurable g μ) :
      (∫⁻ x, g x ∂μ) ^ r ≤ μ Set.univ ^ (r - 1) * ∫⁻ x, g x ^ r ∂μ := by
    have hf : AEStronglyMeasurable g μ := hu.aestronglyMeasurable
    have hr0 : 0 < r := one_pos.trans_le hr
    have hCr : eLpNorm g (ENNReal.ofReal r) μ =
        (∫⁻ x, g x ^ r ∂μ) ^ (1 / r) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hr0) ENNReal.ofReal_ne_top hf,
        ENNReal.toReal_ofReal hr0.le]
      simp only [eNorm_eq_self]
    have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hr
    have hHolder : ∫⁻ x, g x ∂μ ≤
        (∫⁻ x, g x ^ r ∂μ) ^ (1 / r) * μ Set.univ ^ (1 - 1 / r) := by
      have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (f := g) (μ := μ) hle hf
      rw [eLpNorm_one_eq_lintegral_eNorm hf, hCr, ENNReal.toReal_one,
        ENNReal.toReal_ofReal hr0.le, div_one] at h
      simpa only [eNorm_eq_self, mul_comm] using h
    have hinv : (1 / r) * r = 1 := by field_simp
    have hexp : (1 - 1 / r) * r = r - 1 := by field_simp
    calc (∫⁻ x, g x ∂μ) ^ r
        ≤ ((∫⁻ x, g x ^ r ∂μ) ^ (1 / r) * μ Set.univ ^ (1 - 1 / r)) ^ r :=
          ENNReal.rpow_le_rpow hHolder hr0.le
      _ = ((∫⁻ x, g x ^ r ∂μ) ^ (1 / r)) ^ r *
          (μ Set.univ ^ (1 - 1 / r)) ^ r :=
        ENNReal.mul_rpow_of_nonneg _ _ hr0.le
      _ = (∫⁻ x, g x ^ r ∂μ) * μ Set.univ ^ (r - 1) := by
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hinv, hexp, ENNReal.rpow_one]
      _ = μ Set.univ ^ (r - 1) * ∫⁻ x, g x ^ r ∂μ := mul_comm _ _
  obtain ⟨g, hgm, hgu, hg⟩ := exists_measurable_le_lintegral_eq μ u
  calc (∫⁻ x, u x ∂μ) ^ r = (∫⁻ x, g x ∂μ) ^ r := by rw [hg]
    _ ≤ μ Set.univ ^ (r - 1) * ∫⁻ x, g x ^ r ∂μ := main g hgm.aemeasurable
    _ ≤ μ Set.univ ^ (r - 1) * ∫⁻ x, u x ^ r ∂μ := by
      gcongr with x
      exact hgu x

private theorem lintegral_enorm_rpow_le_of_support_subset_Icc
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g g' : ℝ → F} {a b : ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : Continuous g') (hsupp : Function.support g ⊆ Icc a b)
    {r : ℝ} (hr : 1 ≤ r) :
    ∫⁻ t, ‖g t‖ₑ ^ r ≤ ENNReal.ofReal ((b - a) ^ r) * ∫⁻ t, ‖g' t‖ₑ ^ r := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  have hga : g a = 0 := eq_zero_of_support_subset_Icc hgc hsupp
  rcases le_or_gt b a with hba | hab
  · rw [← setLIntegral_eq_of_support_subset (support_enorm_rpow_subset_Ioc hsupp hga hr0),
      Ioc_eq_empty_of_le hba, setLIntegral_empty]
    exact bot_le
  have hba : 0 < b - a := sub_pos.2 hab
  have hpow : ENNReal.ofReal (b - a) ^ (r - 1) * ENNReal.ofReal (b - a) =
      ENNReal.ofReal ((b - a) ^ r) := by
    nth_rewrite 2 [← ENNReal.rpow_one (ENNReal.ofReal (b - a))]
    have hsum : r - 1 + 1 = r := by ring
    rw [← ENNReal.rpow_add _ _ (by simpa using hba) ENNReal.ofReal_ne_top, hsum,
      ENNReal.ofReal_rpow_of_pos hba]
  calc ∫⁻ t, ‖g t‖ₑ ^ r
      = ∫⁻ t in Ioc a b, ‖g t‖ₑ ^ r :=
        (setLIntegral_eq_of_support_subset (support_enorm_rpow_subset_Ioc hsupp hga hr0)).symm
    _ ≤ ∫⁻ _ in Ioc a b, (∫⁻ s in Ioc a b, ‖g' s‖ₑ) ^ r := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact ENNReal.rpow_le_rpow
        (enorm_le_lintegral_enorm_deriv hg hg' hga (Ioc_subset_Icc_self ht)) hr0.le
    _ = (∫⁻ s in Ioc a b, ‖g' s‖ₑ) ^ r * ENNReal.ofReal (b - a) := by
      rw [setLIntegral_const, Real.volume_Ioc]
    _ ≤ (ENNReal.ofReal (b - a) ^ (r - 1) * ∫⁻ s in Ioc a b, ‖g' s‖ₑ ^ r) *
        ENNReal.ofReal (b - a) := by
      gcongr
      have hmu : (volume.restrict (Ioc a b)) Set.univ = ENNReal.ofReal (b - a) := by
        rw [Measure.restrict_apply_univ, Real.volume_Ioc]
      simpa only [hmu] using
        (rpow_lintegral_le_measure_univ_rpow_mul (μ := volume.restrict (Ioc a b)) hr)
    _ = ENNReal.ofReal ((b - a) ^ r) * ∫⁻ s in Ioc a b, ‖g' s‖ₑ ^ r := by
      rw [mul_right_comm, hpow]
    _ ≤ ENNReal.ofReal ((b - a) ^ r) * ∫⁻ t, ‖g' t‖ₑ ^ r :=
      mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)

private theorem eLpNorm_le_eLpNorm_of_lintegral_rpow_le
    {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    {G H : Type*} [ENorm G] [TopologicalSpace G] [ENorm H] [TopologicalSpace H]
    {v : α → G} {w : α → H} {c : ℝ}
    (hc : 0 ≤ c) {p : ℝ≥0∞} (hp : p ≠ (⊤ : ℝ≥0∞))
    (hv : AEStronglyMeasurable v μ)
    (h : ∫⁻ x, ‖v x‖ₑ ^ p.toReal ∂μ ≤
      ENNReal.ofReal (c ^ p.toReal) * ∫⁻ x, ‖w x‖ₑ ^ p.toReal ∂ν) :
    eLpNorm v p μ ≤ ENNReal.ofReal c * eLpNorm w p ν := by
  rcases eq_or_ne p 0 with rfl | hp₀
  · rw [eLpNorm_exponent_zero hv]
    exact zero_le
  have hr0 : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  have hwle : (∫⁻ x, ‖w x‖ₑ ^ p.toReal ∂ν) ^ (1 / p.toReal) ≤ eLpNorm w p ν := by
    by_cases hw : AEStronglyMeasurable w ν
    · exact (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp hw).ge
    · simp [eLpNorm_of_not_aestronglyMeasurable hw]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp hv]
  calc (∫⁻ x, ‖v x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)
      ≤ (ENNReal.ofReal (c ^ p.toReal) * ∫⁻ x, ‖w x‖ₑ ^ p.toReal ∂ν) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow h (by positivity)
    _ = ENNReal.ofReal c * (∫⁻ x, ‖w x‖ₑ ^ p.toReal ∂ν) ^ (1 / p.toReal) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.ofReal_rpow_of_nonneg hc hr0.le, ← ENNReal.rpow_mul,
        mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal c * eLpNorm w p ν := by gcongr

private def cubeLineChart {n : ℕ} (i : Fin (n + 1))
    (z : ℝ × (Fin n → ℝ)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (i.insertNth z.1 z.2)

@[simp]
private theorem cubeLineChart_apply_same {n : ℕ} (i : Fin (n + 1))
    (z : ℝ × (Fin n → ℝ)) : cubeLineChart i z i = z.1 := by
  simp [cubeLineChart]

private theorem cubeLineChart_eq_add_smul_single {n : ℕ} (i : Fin (n + 1))
    (y : Fin n → ℝ) (t : ℝ) :
    cubeLineChart i (t, y) =
      WithLp.toLp 2 (i.insertNth (0 : ℝ) y) + t • EuclideanSpace.single i (1 : ℝ) := by
  have hpi : i.insertNth t y = i.insertNth (0 : ℝ) y + t • Pi.single i (1 : ℝ) := by
    funext j
    refine Fin.succAboveCases i ?_ ?_ j <;> simp
  simp [cubeLineChart, hpi]

private theorem measurePreserving_cubeLineChart {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (cubeLineChart i) (volume.prod volume) volume := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
      (volume : Measure (Fin (n + 1) → ℝ)) := by
    simpa [volume_pi] using
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ)) i).symm
  exact (PiLp.volume_preserving_toLp (Fin (n + 1))).comp h1

private theorem lintegral_eq_lintegral_cubeLineChart {n : ℕ} {i : Fin (n + 1)}
    {w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ x, w x = ∫⁻ y, ∫⁻ t, w (cubeLineChart i (t, y)) := by
  rw [← (measurePreserving_cubeLineChart i).lintegral_comp hw]
  exact lintegral_prod_symm (fun z => w (cubeLineChart i z))
    (hw.comp (measurePreserving_cubeLineChart i).measurable).aemeasurable

private theorem hasDerivAt_comp_cubeLineChart {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : EuclideanSpace ℝ (Fin (n + 1)) → F} {i : Fin (n + 1)}
    (y : Fin n → ℝ) {t : ℝ}
    (hu : DifferentiableAt ℝ u (cubeLineChart i (t, y))) :
    HasDerivAt (fun s => u (cubeLineChart i (s, y)))
      (fderiv ℝ u (cubeLineChart i (t, y)) (EuclideanSpace.single i 1)) t := by
  have hl : HasDerivAt (fun s : ℝ => cubeLineChart i (s, y))
      (EuclideanSpace.single i 1) t := by
    simp only [cubeLineChart_eq_add_smul_single]
    have hid : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    simpa using _root_.HasDerivAt.const_add
      (WithLp.toLp 2 (i.insertNth (0 : ℝ) y))
      (_root_.HasDerivAt.smul_const hid (EuclideanSpace.single i (1 : ℝ)))
  exact hu.hasFDerivAt.comp_hasDerivAt t hl

private theorem lintegral_enorm_rpow_comp_cubeLineChart_le {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : EuclideanSpace ℝ (Fin (n + 1)) → F} {i : Fin (n + 1)} {a b : ℝ}
    {y : Fin n → ℝ}
    (hu : ∀ t : ℝ, DifferentiableAt ℝ u (cubeLineChart i (t, y)))
    (hfc : Continuous fun t : ℝ =>
      fderiv ℝ u (cubeLineChart i (t, y)) (EuclideanSpace.single i 1))
    (hsupp : Function.support (fun t : ℝ => u (cubeLineChart i (t, y))) ⊆ Icc a b)
    {r : ℝ} (hr : 1 ≤ r) :
    ∫⁻ t, ‖u (cubeLineChart i (t, y))‖ₑ ^ r ≤
      ENNReal.ofReal ((b - a) ^ r) *
        ∫⁻ t, ‖fderiv ℝ u (cubeLineChart i (t, y)) (EuclideanSpace.single i 1)‖ₑ ^ r := by
  exact lintegral_enorm_rpow_le_of_support_subset_Icc
    (fun t => hasDerivAt_comp_cubeLineChart y (hu t)) hfc hsupp hr

/-- The sharp slab estimate for a smooth field. Its proof is the coordinate-line FTC and Fubini
argument from Tau Ceti's slab Poincaré proof, specialized to a finite exponent. -/
private theorem eLpNorm_le_directional_of_support_subset_slab {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : EuclideanSpace ℝ (Fin (n + 1)) → F} {i : Fin (n + 1)} {a b : ℝ}
    (hu : ContDiff ℝ 1 u) (hab : a < b)
    (hsupp : ∀ x ∈ Function.support u, x i ∈ Icc a b) :
    eLpNorm u 2 volume ≤ ENNReal.ofReal (b - a) *
      eLpNorm (fun x => fderiv ℝ u x (EuclideanSpace.single i 1)) 2 volume := by
  have hlintegral :
      ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal ((b - a) ^ (2 : ℝ)) *
        ∫⁻ x, ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ₑ ^ (2 : ℝ) := by
    have hu_cont : Continuous u := hu.continuous
    have hu_deriv_cont : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
    have hmu : Measurable fun x : EuclideanSpace ℝ (Fin (n + 1)) => ‖u x‖ₑ ^ (2 : ℝ) :=
      (ENNReal.continuous_rpow_const.comp hu_cont.eNorm).measurable
    have hmf : Measurable fun x : EuclideanSpace ℝ (Fin (n + 1)) =>
        ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ₑ ^ (2 : ℝ) :=
      (ENNReal.continuous_rpow_const.comp
        ((hu_deriv_cont.clm_apply continuous_const).eNorm)).measurable
    have hline : ∀ y : Fin n → ℝ,
        ∫⁻ t, ‖u (cubeLineChart i (t, y))‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal ((b - a) ^ (2 : ℝ)) *
            ∫⁻ t, ‖fderiv ℝ u (cubeLineChart i (t, y))
              (EuclideanSpace.single i 1)‖ₑ ^ (2 : ℝ) := by
      intro y
      apply lintegral_enorm_rpow_comp_cubeLineChart_le
      · intro t
        exact (hu.differentiable one_ne_zero).differentiableAt
      · exact (hu_deriv_cont.comp
          (by simp only [cubeLineChart_eq_add_smul_single]; fun_prop)).clm_apply continuous_const
      · intro t ht
        simpa using hsupp _ (Function.mem_support.2 ht)
      · norm_num
    calc ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ)
        = ∫⁻ y, ∫⁻ t, ‖u (cubeLineChart i (t, y))‖ₑ ^ (2 : ℝ) :=
          lintegral_eq_lintegral_cubeLineChart hmu
      _ ≤ ∫⁻ y, ENNReal.ofReal ((b - a) ^ (2 : ℝ)) *
            ∫⁻ t, ‖fderiv ℝ u (cubeLineChart i (t, y))
              (EuclideanSpace.single i 1)‖ₑ ^ (2 : ℝ) := lintegral_mono hline
      _ = ENNReal.ofReal ((b - a) ^ (2 : ℝ)) *
            ∫⁻ y, ∫⁻ t, ‖fderiv ℝ u (cubeLineChart i (t, y))
              (EuclideanSpace.single i 1)‖ₑ ^ (2 : ℝ) := by
          rw [lintegral_const_mul']
          finiteness
      _ = ENNReal.ofReal ((b - a) ^ (2 : ℝ)) *
            ∫⁻ x, ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ₑ ^ (2 : ℝ) := by
          rw [lintegral_eq_lintegral_cubeLineChart hmf]
  exact eLpNorm_le_eLpNorm_of_lintegral_rpow_le (sub_nonneg.mpr hab.le)
    (p := (2 : ℝ≥0∞)) ENNReal.coe_ne_top hu.continuous.aestronglyMeasurable (by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hlintegral)

private theorem sqrt_sum_sq_le_sum_abs {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    Real.sqrt (∑ i, f i ^ 2) ≤ ∑ i, |f i| := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · exact Finset.sum_nonneg fun i hi => abs_nonneg _
  · calc
      (∑ i, f i ^ 2) = ∑ i, |f i| ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [sq_abs]
      _ ≤ (∑ i, |f i|) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
          fun i hi => abs_nonneg _

private theorem sqrt_double_sum_sq_le_sum_abs {d : ℕ} (f : Fin d → Fin d → ℝ) :
    Real.sqrt (∑ i, ∑ j, f i j ^ 2) ≤ ∑ i, ∑ j, |f i j| := by
  have h := sqrt_sum_sq_le_sum_abs (fun ij : Fin d × Fin d => f ij.1 ij.2)
  simpa [Fintype.sum_prod_type] using h

private def fieldOfComponents {d : ℕ}
    (ψ : Fin d → GKEK.Pos d → ℝ) : GKEK.Pos d → GKEK.Pos d :=
  fun x => WithLp.toLp 2 (fun i => ψ i x)

private def frobeniusComponents {d : ℕ}
    (A : Fin d → Fin d → GKEK.Pos d → ℝ) : GKEK.Pos d → ℝ :=
  fun x => Real.sqrt (∑ i, ∑ j, (A i j x) ^ 2)

private theorem aestronglyMeasurable_frobeniusComponents {d : ℕ}
    {μ : Measure (GKEK.Pos d)} {A : Fin d → Fin d → GKEK.Pos d → ℝ}
    (hA : ∀ i j, AEStronglyMeasurable (fun x => A i j x) μ) :
    AEStronglyMeasurable (frobeniusComponents A) μ := by
  have hinner (i : Fin d) : AEStronglyMeasurable
      (fun x => ∑ j : Fin d, (A i j x) ^ 2) μ := by
    have hfun : (fun x => ∑ j : Fin d, (A i j x) ^ 2) =
        ∑ j : Fin d, fun x => (A i j x) ^ 2 := by
      funext x
      rw [Finset.sum_apply]
    rw [hfun]
    apply Finset.aestronglyMeasurable_sum Finset.univ
    intro j hj
    exact ((hA i j).aemeasurable.pow_const 2).aestronglyMeasurable
  have hfun : (fun x => ∑ i : Fin d, ∑ j : Fin d, (A i j x) ^ 2) =
      ∑ i : Fin d, fun x => ∑ j : Fin d, (A i j x) ^ 2 := by
    funext x
    rw [Finset.sum_apply]
  have hsum : AEStronglyMeasurable
      (fun x => ∑ i : Fin d, ∑ j : Fin d, (A i j x) ^ 2) μ := by
    rw [hfun]
    apply Finset.aestronglyMeasurable_sum Finset.univ
    intro i hi
    exact hinner i
  change AEStronglyMeasurable
    (fun x => Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (A i j x) ^ 2)) μ
  exact Real.continuous_sqrt.comp_aestronglyMeasurable hsum

private theorem eLpNorm_abs_eq {d : ℕ} {μ : Measure (GKEK.Pos d)}
    {f : GKEK.Pos d → ℝ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun x => |f x|) 2 μ = eLpNorm f 2 μ := by
  simpa only [Real.norm_eq_abs] using eLpNorm_norm f hf

/-- The zero-trace Poincaré inequality on an open cube, with the source's sharp side-length
coefficient (the zero trace poincare step in the proof of the Nečas inequality on a cube). -/
theorem bc_zero_trace_poincare {d : ℕ} (hd : 0 < d) (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (Q : Set (GKEK.Pos d))
    (hQ : Q = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2})
    (W : GKEK.Pos d → GKEK.Pos d)
    (DW : Fin d → Fin d → GKEK.Pos d → ℝ)
    (hW_H01 : GKEK.Internal.Wells.HasH01Closure Q W DW) :
    eLpNorm W 2 (volume.restrict Q) ≤ ENNReal.ofReal ℓ *
      eLpNorm (fun x => Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (DW i j x) ^ 2))
        2 (volume.restrict Q) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  rcases hW_H01 with ⟨ψ, hψ, hψW, hψDW⟩
  let V : ℕ → GKEK.Pos (n + 1) → GKEK.Pos (n + 1) :=
    fun m => fieldOfComponents (ψ m)
  let G : ℕ → GKEK.Pos (n + 1) → ℝ := fun m =>
    frobeniusComponents (fun i j x => fderiv ℝ (ψ m i) x (EuclideanSpace.single j 1))
  let H : GKEK.Pos (n + 1) → ℝ := frobeniusComponents DW
  let μ : Measure (GKEK.Pos (n + 1)) := volume.restrict Q
  have hVcoord (m : ℕ) (x : GKEK.Pos (n + 1)) (i : Fin (n + 1)) :
      V m x i = ψ m i x := by
    simp [V, fieldOfComponents]
  have hVsmooth (m : ℕ) : ContDiff ℝ 1 (V m) := by
    apply contDiff_piLp 2 |>.2
    intro i
    have hi := (hψ m i).1.of_le (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    simpa [V, fieldOfComponents] using hi
  have hVmeas (m : ℕ) : AEStronglyMeasurable (V m) μ :=
    (hVsmooth m).continuous.aestronglyMeasurable
  have hcompWmeas (i : Fin (n + 1)) :
      AEStronglyMeasurable (fun x => W x i) μ := by
    obtain ⟨m, hm⟩ := (hψW i).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1)) |>.exists
    have herr : AEStronglyMeasurable
        (fun x => ψ m i x - (W x) i) μ :=
      aestronglyMeasurable_of_eLpNorm_ne_top
        (ne_of_lt (hm.trans (by norm_num : (1 : ℝ≥0∞) < (⊤ : ℝ≥0∞))))
    have hψmeas : AEStronglyMeasurable (ψ m i) μ :=
      (hψ m i).1.continuous.aestronglyMeasurable
    have heq : (fun x => W x i) = fun x => ψ m i x - (ψ m i x - (W x) i) := by
      funext x
      ring
    rw [heq]
    exact hψmeas.sub herr
  have hWmeasCoords :
      AEStronglyMeasurable (fun x => fun i : Fin (n + 1) => W x i) μ := by
    have heq : (fun x => fun i : Fin (n + 1) => W x i) =
        fun x => ∑ i : Fin (n + 1), Pi.single i (W x i) := by
      funext x i
      simp
    rw [heq]
    have hsum : AEStronglyMeasurable
        (∑ i : Fin (n + 1), fun x => Pi.single i (W x i)) μ := by
      apply Finset.aestronglyMeasurable_sum Finset.univ
      intro i hi
      exact (ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1) => ℝ) i).continuous
        |>.comp_aestronglyMeasurable (hcompWmeas i)
    have hsumfun : (fun x => ∑ i : Fin (n + 1), Pi.single i (W x i)) =
        ∑ i : Fin (n + 1), fun x => Pi.single i (W x i) := by
      funext x
      rw [Finset.sum_apply]
    rw [hsumfun]
    exact hsum
  have hWmeas : AEStronglyMeasurable W μ := by
    change AEStronglyMeasurable
      (fun x => WithLp.toLp 2 (fun i : Fin (n + 1) => W x i)) μ
    exact (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ))
      |>.comp_aestronglyMeasurable hWmeasCoords
  have hVsupport (m : ℕ) : Function.support (V m) ⊆ Q := by
    intro x hx
    by_contra hxQ
    have hzero : ∀ i : Fin (n + 1), ψ m i x = 0 := by
      intro i
      by_contra hne
      have hxSupport : x ∈ Function.support (ψ m i) := Function.mem_support.2 hne
      exact hxQ ((hψ m i).2.2 (subset_tsupport _ hxSupport))
    have hVzero : V m x = 0 := by
      ext i
      simp [hVcoord, hzero]
    exact (Function.mem_support.mp hx) hVzero
  have hWerrbound (m : ℕ) :
      eLpNorm (fun x => V m x - W x) 2 μ ≤
        ∑ i : Fin (n + 1), eLpNorm (fun x => ψ m i x - (W x) i) 2 μ := by
    have hpoint (x : GKEK.Pos (n + 1)) :
        ‖V m x - W x‖ ≤ ∑ i : Fin (n + 1), |ψ m i x - (W x) i| := by
      rw [EuclideanSpace.norm_eq]
      apply Real.sqrt_le_iff.mpr
      constructor
      · exact Finset.sum_nonneg fun i hi => abs_nonneg _
      · calc
          (∑ i, ‖(V m x - W x) i‖ ^ 2) =
              ∑ i, (ψ m i x - (W x) i) ^ 2 := by
            apply Finset.sum_congr rfl
            intro i hi
            simp [hVcoord, Real.norm_eq_abs, sq_abs]
          _ ≤ (∑ i, |ψ m i x - (W x) i|) ^ 2 :=
            by
              simpa only [sq_abs] using
                (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
                  (f := fun i => |ψ m i x - (W x) i|)
                  (fun i hi => abs_nonneg _))
    calc eLpNorm (fun x => V m x - W x) 2 μ ≤
          eLpNorm (fun x => ∑ i : Fin (n + 1), |ψ m i x - (W x) i|) 2 μ :=
        eLpNorm_mono_ae_real (hVmeas m |>.sub hWmeas) (Eventually.of_forall hpoint)
      _ ≤ ∑ i : Fin (n + 1),
          eLpNorm (fun x => |ψ m i x - (W x) i|) 2 μ := by
        have hsumfun : (fun x => ∑ i : Fin (n + 1),
            |ψ m i x - (W x) i|) =
            ∑ i : Fin (n + 1), fun x => |ψ m i x - (W x) i| := by
          funext x
          rw [Finset.sum_apply]
        rw [hsumfun]
        exact eLpNorm_sum_le (μ := μ) (p := (2 : ℝ≥0∞))
          (f := fun i x => |ψ m i x - (W x) i|) (s := Finset.univ) (by norm_num)
      _ = ∑ i : Fin (n + 1), eLpNorm (fun x => ψ m i x - (W x) i) 2 μ := by
        apply Finset.sum_congr rfl
        intro i hi
        exact eLpNorm_abs_eq ((hψ m i).1.continuous.aestronglyMeasurable.sub
          (hcompWmeas i))
  have hWerrsum : Tendsto
      (fun m => ∑ i : Fin (n + 1), eLpNorm (fun x => ψ m i x - (W x) i) 2 μ)
      atTop (𝓝 0) := by
    simpa [Finset.sum_apply, Finset.sum_const_zero, μ] using
      (tendsto_finsetSum Finset.univ (fun i hi => hψW i))
  have hWerr : Tendsto (fun m => eLpNorm (fun x => V m x - W x) 2 μ)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hWerrsum
      (fun _ => zero_le) hWerrbound
  have hcompDWmeas (i j : Fin (n + 1)) :
      AEStronglyMeasurable (fun x => DW i j x) μ := by
    obtain ⟨m, hm⟩ := (hψDW i j).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1)) |>.exists
    have herr : AEStronglyMeasurable
        (fun x => fderiv ℝ (ψ m i) x (EuclideanSpace.single j 1) - DW i j x) μ :=
      aestronglyMeasurable_of_eLpNorm_ne_top
        (ne_of_lt (hm.trans (by norm_num : (1 : ℝ≥0∞) < (⊤ : ℝ≥0∞))))
    have hderiv : AEStronglyMeasurable
        (fun x => fderiv ℝ (ψ m i) x (EuclideanSpace.single j 1)) μ := by
      exact ((hψ m i).1.continuous_fderiv (by norm_num : (∞ : ℕ∞ω) ≠ 0) |>.clm_apply
        continuous_const).aestronglyMeasurable
    have heq : (fun x => DW i j x) = fun x =>
        fderiv ℝ (ψ m i) x (EuclideanSpace.single j 1) -
          (fderiv ℝ (ψ m i) x (EuclideanSpace.single j 1) - DW i j x) := by
      funext x
      ring
    rw [heq]
    exact hderiv.sub herr
  have hderivCont (m : ℕ) (i j : Fin (n + 1)) :
      Continuous (fun x => fderiv ℝ (ψ m i) x (EuclideanSpace.single j 1)) :=
    ((hψ m i).1.continuous_fderiv (by norm_num : (∞ : ℕ∞ω) ≠ 0)).clm_apply
      continuous_const
  have hgraderrbound (m : ℕ) :
      eLpNorm (fun x => G m x - H x) 2 μ ≤
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          eLpNorm (fun x => fderiv ℝ (ψ m i) x (EuclideanSpace.single j 1) - DW i j x)
            2 μ := by
    have hpoint (x : GKEK.Pos (n + 1)) :
        |G m x - H x| ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          |fderiv ℝ (ψ m i) x (EuclideanSpace.single j 1) - DW i j x| := by
      dsimp [G, H, frobeniusComponents]
      let A : EuclideanSpace ℝ (Fin (n + 1) × Fin (n + 1)) :=
        WithLp.toLp 2 (fun ij => fderiv ℝ (ψ m ij.1) x (EuclideanSpace.single ij.2 1))
      let B : EuclideanSpace ℝ (Fin (n + 1) × Fin (n + 1)) :=
        WithLp.toLp 2 (fun ij => DW ij.1 ij.2 x)
      have hA : ‖A‖ = Real.sqrt (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (fderiv ℝ (ψ m i) x (EuclideanSpace.single j 1)) ^ 2) := by
        rw [EuclideanSpace.norm_eq]
        simp [A, Fintype.sum_prod_type]
      have hB : ‖B‖ = Real.sqrt (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (DW i j x) ^ 2) := by
        rw [EuclideanSpace.norm_eq]
        simp [B, Fintype.sum_prod_type]
      have hAB : ‖A - B‖ ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          |fderiv ℝ (ψ m i) x (EuclideanSpace.single j 1) - DW i j x| := by
        rw [EuclideanSpace.norm_eq]
        simpa [A, B, Fintype.sum_prod_type] using
          sqrt_double_sum_sq_le_sum_abs (fun i j =>
            fderiv ℝ (ψ m i) x (EuclideanSpace.single j 1) - DW i j x)
      rw [← hA, ← hB]
      calc |‖A‖ - ‖B‖| ≤ ‖A - B‖ := abs_norm_sub_norm_le A B
        _ ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            |fderiv ℝ (ψ m i) x (EuclideanSpace.single j 1) - DW i j x| := hAB
    have hGmeas : AEStronglyMeasurable (G m) μ := by
      apply aestronglyMeasurable_frobeniusComponents
      intro i j
      exact (hderivCont m i j).aestronglyMeasurable
    have hHmeas : AEStronglyMeasurable H μ := by
      apply aestronglyMeasurable_frobeniusComponents
      exact hcompDWmeas
    calc eLpNorm (fun x => G m x - H x) 2 μ ≤
          eLpNorm (fun x => ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            |fderiv ℝ (ψ m i) x (EuclideanSpace.single j 1) - DW i j x|) 2 μ :=
        eLpNorm_mono_ae_real (hGmeas.sub hHmeas) (Eventually.of_forall hpoint)
      _ ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          eLpNorm (fun x => |fderiv ℝ (ψ m i) x (EuclideanSpace.single j 1) - DW i j x|)
            2 μ := by
        calc _ ≤ ∑ i : Fin (n + 1), eLpNorm (fun x => ∑ j : Fin (n + 1),
                |fderiv ℝ (ψ m i) x (EuclideanSpace.single j 1) - DW i j x|) 2 μ := by
              have hsumfun : (fun x => ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
                  |fderiv ℝ (ψ m i) x (EuclideanSpace.single j 1) - DW i j x|) =
                  ∑ i : Fin (n + 1), fun x => ∑ j : Fin (n + 1),
                    |fderiv ℝ (ψ m i) x (EuclideanSpace.single j 1) - DW i j x| := by
                funext x
                rw [Finset.sum_apply]
              rw [hsumfun]
              exact eLpNorm_sum_le (μ := μ) (p := (2 : ℝ≥0∞))
                (f := fun i x => ∑ j : Fin (n + 1),
                  |fderiv ℝ (ψ m i) x (EuclideanSpace.single j 1) - DW i j x|)
                (s := Finset.univ) (by norm_num)
          _ ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          eLpNorm (fun x => |fderiv ℝ (ψ m i) x (EuclideanSpace.single j 1) - DW i j x|)
                  2 μ := by
              apply Finset.sum_le_sum
              intro i hi
              have hsumfun : (fun x => ∑ j : Fin (n + 1),
                  |fderiv ℝ (ψ m i) x (EuclideanSpace.single j 1) - DW i j x|) =
                  ∑ j : Fin (n + 1), fun x =>
                    |fderiv ℝ (ψ m i) x (EuclideanSpace.single j 1) - DW i j x| := by
                funext x
                rw [Finset.sum_apply]
              rw [hsumfun]
              exact eLpNorm_sum_le (μ := μ) (p := (2 : ℝ≥0∞))
                (f := fun j x =>
                  |fderiv ℝ (ψ m i) x (EuclideanSpace.single j 1) - DW i j x|)
                (s := Finset.univ) (by norm_num)
      _ = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          eLpNorm (fun x => fderiv ℝ (ψ m i) x (EuclideanSpace.single j 1) - DW i j x)
            2 μ := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        exact eLpNorm_abs_eq
          (((hψ m i).1.continuous_fderiv (by norm_num : (∞ : ℕ∞ω) ≠ 0) |>.clm_apply
            continuous_const).aestronglyMeasurable.sub (hcompDWmeas i j))
  have hgraderrsum : Tendsto
      (fun m => ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        eLpNorm (fun x => fderiv ℝ (ψ m i) x (EuclideanSpace.single j 1) - DW i j x)
          2 μ) atTop (𝓝 0) := by
    have hsum_j (i : Fin (n + 1)) : Tendsto
        (fun m => ∑ j : Fin (n + 1),
          eLpNorm (fun x => fderiv ℝ (ψ m i) x (EuclideanSpace.single j 1) - DW i j x)
            2 μ) atTop (𝓝 0) := by
      simpa [Finset.sum_apply, Finset.sum_const_zero, μ] using
        (tendsto_finsetSum Finset.univ (fun j hj => hψDW i j))
    simpa [Finset.sum_apply, Finset.sum_const_zero, μ] using
      (tendsto_finsetSum Finset.univ (fun i hi => hsum_j i))
  have hgraderr : Tendsto (fun m => eLpNorm (fun x => G m x - H x) 2 μ)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgraderrsum
      (fun _ => zero_le) hgraderrbound
  have hGradSupport (m : ℕ) : Function.support (G m) ⊆ Q := by
    intro x hx
    by_contra hxQ
    have hzero : ∀ i j : Fin (n + 1),
        fderiv ℝ (ψ m i) x (EuclideanSpace.single j 1) = 0 := by
      intro i j
      have hnot : x ∉ tsupport (ψ m i) := fun h => hxQ ((hψ m i).2.2 h)
      have hfd := fderiv_of_notMem_tsupport (𝕜 := ℝ) (f := ψ m i) (x := x) hnot
      exact congrArg (fun L => L (EuclideanSpace.single j 1)) hfd
    apply hx
    simp [G, frobeniusComponents, hzero]
  have hVderivCoord (m : ℕ) (x : GKEK.Pos (n + 1)) (i j : Fin (n + 1)) :
      fderiv ℝ (V m) x (EuclideanSpace.single j 1) i =
        fderiv ℝ (ψ m i) x (EuclideanSpace.single j 1) := by
    have hDiff : DifferentiableAt ℝ (V m) x :=
      ((hVsmooth m).differentiable (by norm_num : (1 : ℕ∞ω) ≠ 0)).differentiableAt
    have hcomp := congrArg (fun L : GKEK.Pos (n + 1) →L[ℝ] ℝ =>
      L (EuclideanSpace.single j 1))
      (ContinuousLinearMap.fderiv_comp_left (g :=
        (ContinuousLinearMap.proj i).comp
          (PiLp.continuousLinearEquiv 2 ℝ
            (fun _ : Fin (n + 1) => ℝ)).toContinuousLinearMap) hDiff)
    have hfun :
        (ContinuousLinearMap.proj i).comp
            (PiLp.continuousLinearEquiv 2 ℝ
              (fun _ : Fin (n + 1) => ℝ)).toContinuousLinearMap ∘ V m = ψ m i := by
      funext y
      simp [hVcoord]
    rw [hfun] at hcomp
    have hcoord := hcomp.symm
    simpa using hcoord
  have hVSupportDirectional (m : ℕ) :
      Function.support
        (fun x => fderiv ℝ (V m) x (EuclideanSpace.single (0 : Fin (n + 1)) 1)) ⊆ Q := by
    intro x hx
    by_contra hxQ
    have hzero : ∀ i : Fin (n + 1),
        fderiv ℝ (ψ m i) x (EuclideanSpace.single (0 : Fin (n + 1)) 1) = 0 := by
      intro i
      have hnot : x ∉ tsupport (ψ m i) := fun h => hxQ ((hψ m i).2.2 h)
      have hfd := fderiv_of_notMem_tsupport (𝕜 := ℝ) (f := ψ m i) (x := x) hnot
      exact congrArg (fun L => L (EuclideanSpace.single (0 : Fin (n + 1)) 1)) hfd
    have hdirzero :
        fderiv ℝ (V m) x (EuclideanSpace.single (0 : Fin (n + 1)) 1) = 0 := by
      ext i
      rw [hVderivCoord m x i 0]
      exact hzero i
    exact (Function.mem_support.mp hx) hdirzero
  have hPoincare (m : ℕ) : eLpNorm (V m) 2 μ ≤ ENNReal.ofReal ℓ * eLpNorm (G m) 2 μ := by
    have hslab : ∀ x ∈ Function.support (V m),
        x (0 : Fin (n + 1)) ∈ Icc (c 0 - ℓ / 2) (c 0 + ℓ / 2) := by
      intro x hx
      have hxQ := hVsupport m hx
      rw [hQ] at hxQ
      have hcoord := abs_lt.mp (hxQ 0)
      constructor <;> linarith
    have hsmooth := eLpNorm_le_directional_of_support_subset_slab
      (u := V m) (i := (0 : Fin (n + 1))) (a := c 0 - ℓ / 2) (b := c 0 + ℓ / 2)
      (hVsmooth m) (by linarith [hℓ]) hslab
    have hdirSupport :
        eLpNorm (fun x => fderiv ℝ (V m) x (EuclideanSpace.single (0 : Fin (n + 1)) 1))
          2 μ = eLpNorm (fun x => fderiv ℝ (V m) x
            (EuclideanSpace.single (0 : Fin (n + 1)) 1)) 2 volume :=
      eLpNorm_restrict_eq_of_support_subset (by fun_prop) (hVSupportDirectional m)
    have hGSupport : eLpNorm (G m) 2 μ = eLpNorm (G m) 2 volume :=
      eLpNorm_restrict_eq_of_support_subset
        (aestronglyMeasurable_frobeniusComponents (μ := volume)
          (fun i j => (hderivCont m i j).aestronglyMeasurable))
        (hGradSupport m)
    have hdir_le :
        eLpNorm (fun x => fderiv ℝ (V m) x (EuclideanSpace.single (0 : Fin (n + 1)) 1))
          2 μ ≤ eLpNorm (G m) 2 μ := by
      apply eLpNorm_mono_ae_real (by fun_prop)
      apply Eventually.of_forall
      intro x
      dsimp [G, frobeniusComponents]
      rw [EuclideanSpace.norm_eq]
      apply Real.sqrt_le_sqrt
      calc
        (∑ i : Fin (n + 1),
            ‖(fderiv ℝ (V m) x (EuclideanSpace.single (0 : Fin (n + 1)) 1)) i‖ ^ 2) =
            ∑ i : Fin (n + 1),
              (fderiv ℝ (ψ m i) x (EuclideanSpace.single (0 : Fin (n + 1)) 1)) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hVderivCoord m x i 0]
          simp [Real.norm_eq_abs, sq_abs]
        _ ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            (fderiv ℝ (ψ m i) x (EuclideanSpace.single j 1)) ^ 2 := by
          apply Finset.sum_le_sum
          intro i hi
          exact Finset.single_le_sum (s := Finset.univ)
            (f := fun j => (fderiv ℝ (ψ m i) x (EuclideanSpace.single j 1)) ^ 2)
            (fun j hj => sq_nonneg _)
            (Finset.mem_univ (0 : Fin (n + 1)))
    calc
      eLpNorm (V m) 2 μ = eLpNorm (V m) 2 volume :=
        eLpNorm_restrict_eq_of_support_subset
          ((hVsmooth m).continuous.aestronglyMeasurable (μ := volume)) (hVsupport m)
      _ ≤ ENNReal.ofReal ℓ * eLpNorm
          (fun x => fderiv ℝ (V m) x (EuclideanSpace.single (0 : Fin (n + 1)) 1)) 2 volume := by
        simpa only [show (c 0 + ℓ / 2) - (c 0 - ℓ / 2) = ℓ by ring] using hsmooth
      _ = ENNReal.ofReal ℓ * eLpNorm
          (fun x => fderiv ℝ (V m) x (EuclideanSpace.single (0 : Fin (n + 1)) 1)) 2 μ := by
        rw [hdirSupport]
      _ ≤ ENNReal.ofReal ℓ * eLpNorm (G m) 2 μ := by
        exact mul_le_mul' le_rfl hdir_le
  have hLimit := hWerr
  have hGradLimit := hgraderr
  have hfinal : eLpNorm W 2 μ ≤ ENNReal.ofReal ℓ * eLpNorm H 2 μ := by
    have hbound (m : ℕ) : eLpNorm W 2 μ ≤
        eLpNorm (fun x => V m x - W x) 2 μ +
          ENNReal.ofReal ℓ *
            (eLpNorm (fun x => G m x - H x) 2 μ + eLpNorm H 2 μ) := by
      have hWtri : eLpNorm W 2 μ ≤ eLpNorm (fun x => V m x - W x) 2 μ +
          eLpNorm (V m) 2 μ := by
        calc eLpNorm W 2 μ = eLpNorm (fun x => W x - V m x + V m x) 2 μ := by
              apply eLpNorm_congr_ae
              filter_upwards [] with x
              simp [sub_eq_add_neg, add_comm]
          _ ≤ eLpNorm (fun x => W x - V m x) 2 μ + eLpNorm (V m) 2 μ :=
            eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
          _ = eLpNorm (fun x => V m x - W x) 2 μ + eLpNorm (V m) 2 μ := by
            rw [show (fun x => W x - V m x) = -(fun x => V m x - W x) by
              funext x
              simp [sub_eq_add_neg]]
            rw [eLpNorm_neg]
      have hGtri : eLpNorm (G m) 2 μ ≤
          eLpNorm (fun x => G m x - H x) 2 μ + eLpNorm H 2 μ := by
        calc eLpNorm (G m) 2 μ = eLpNorm (fun x => G m x - H x + H x) 2 μ := by
              apply eLpNorm_congr_ae
              filter_upwards [] with x
              ring
          _ ≤ eLpNorm (fun x => G m x - H x) 2 μ + eLpNorm H 2 μ :=
            eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      exact hWtri.trans (by
        gcongr
        exact (hPoincare m).trans (mul_le_mul' le_rfl hGtri))
    have hRHS : Tendsto
        (fun m => eLpNorm (fun x => V m x - W x) 2 μ +
          ENNReal.ofReal ℓ *
            (eLpNorm (fun x => G m x - H x) 2 μ + eLpNorm H 2 μ))
        atTop (𝓝 (ENNReal.ofReal ℓ * eLpNorm H 2 μ)) := by
      have hmul : Tendsto
          (fun m => ENNReal.ofReal ℓ * (eLpNorm (fun x => G m x - H x) 2 μ + eLpNorm H 2 μ))
          atTop (𝓝 (ENNReal.ofReal ℓ * eLpNorm H 2 μ)) := by
        have hsum : Tendsto
            (fun m => eLpNorm (fun x => G m x - H x) 2 μ + eLpNorm H 2 μ)
            atTop (𝓝 (eLpNorm H 2 μ)) := by
          simpa using hgraderr.add tendsto_const_nhds
        exact ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).tendsto
          (eLpNorm H 2 μ)).comp hsum
      simpa using hWerr.add hmul
    exact ge_of_tendsto hRHS (Eventually.of_forall hbound)
  change eLpNorm W 2 (volume.restrict Q) ≤
    ENNReal.ofReal ℓ * eLpNorm (frobeniusComponents DW) 2 (volume.restrict Q)
  exact hfinal

end GKEK.Internal.Wells
