/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrEqScaling
public import GeometricKineticEK.Helper.Regularity.KrKPos

/-! # Derivative norm scaling for the retarded kernel -/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace GKEK.Internal.Regularity

private noncomputable def phaseScale {d : ℕ} (a b : ℝ) :
    GKEK.Phase d →L[ℝ] GKEK.Phase d :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  e.symm.toContinuousLinearMap.comp
    (((a • (1 : GKEK.Pos d →L[ℝ] GKEK.Pos d)).prodMap
      (b • (1 : GKEK.Pos d →L[ℝ] GKEK.Pos d))).comp e.toContinuousLinearMap)

private theorem phaseScale_apply {d : ℕ} (a b : ℝ) (y : GKEK.Phase d) :
    phaseScale a b y = GKEK.Phase.mk (a • y.q) (b • y.p) := by
  simp [phaseScale, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, Prod.map]

private theorem phaseScale_xDirection {d : ℕ} (a b : ℝ) (i : Fin d) :
    phaseScale a b (GKEK.Phase.mk (EuclideanSpace.single i (1 : ℝ)) 0) =
      a • GKEK.Phase.mk (EuclideanSpace.single i (1 : ℝ)) 0 := by
  let e : GKEK.Pos d := EuclideanSpace.single i (1 : ℝ)
  rw [phaseScale_apply]
  change WithLp.toLp 2 (a • e, b • (0 : GKEK.Pos d)) =
    a • WithLp.toLp 2 (e, 0)
  rw [show (a • e, b • (0 : GKEK.Pos d)) = a • (e, (0 : GKEK.Pos d)) by simp,
    WithLp.toLp_smul]

private theorem phaseScale_vDirection {d : ℕ} (a b : ℝ) (i : Fin d) :
    phaseScale a b (GKEK.Phase.mk 0 (EuclideanSpace.single i (1 : ℝ))) =
      b • GKEK.Phase.mk 0 (EuclideanSpace.single i (1 : ℝ)) := by
  let e : GKEK.Pos d := EuclideanSpace.single i (1 : ℝ)
  rw [phaseScale_apply]
  change WithLp.toLp 2 (a • (0 : GKEK.Pos d), b • e) =
    b • WithLp.toLp 2 (0, e)
  rw [show (a • (0 : GKEK.Pos d), b • e) = b • ((0 : GKEK.Pos d), e) by simp,
    WithLp.toLp_smul]

private theorem phaseScale_map {d : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Measure.map (phaseScale a b) (volume : Measure (GKEK.Phase d)) =
      ENNReal.ofReal ((a ^ d * b ^ d)⁻¹) • (volume : Measure (GKEK.Phase d)) := by
  let e : GKEK.Phase d ≃ᵐ GKEK.Pos d × GKEK.Pos d :=
    (MeasurableEquiv.toLp 2 (GKEK.Pos d × GKEK.Pos d)).symm
  let s : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d × GKEK.Pos d :=
    Prod.map (fun x : GKEK.Pos d => a • x) (fun x : GKEK.Pos d => b • x)
  have he : MeasurePreserving e := by
    change MeasurePreserving (WithLp.ofLp : GKEK.Phase d → GKEK.Pos d × GKEK.Pos d)
    exact WithLp.volume_preserving_ofLp (GKEK.Pos d) (GKEK.Pos d)
  have hs : (phaseScale a b : GKEK.Phase d → GKEK.Phase d) = e.symm ∘ s ∘ e := by
    funext y
    simp [phaseScale, e, s, Prod.map]
  have hsm : Measure.map s ((volume : Measure (GKEK.Pos d)).prod volume) =
      ENNReal.ofReal ((a ^ d * b ^ d)⁻¹) •
        ((volume : Measure (GKEK.Pos d)).prod volume) := by
    change Measure.map
        (Prod.map (fun x : GKEK.Pos d => a • x) (fun x : GKEK.Pos d => b • x))
        ((volume : Measure (GKEK.Pos d)).prod volume) = _
    rw [← Measure.map_prod_map (volume : Measure (GKEK.Pos d)) volume (by fun_prop) (by fun_prop)]
    rw [Measure.map_addHaar_smul (μ := (volume : Measure (GKEK.Pos d))) ha.ne',
      Measure.map_addHaar_smul (μ := (volume : Measure (GKEK.Pos d))) hb.ne',
      Measure.prod_smul_right, Measure.prod_smul_left, smul_smul]
    have hfin : Module.finrank ℝ (GKEK.Pos d) = d := by simp [GKEK.Pos]
    rw [hfin]
    have hda : 0 < a ^ d := pow_pos ha _
    have hdb : 0 < b ^ d := pow_pos hb _
    rw [abs_of_pos (inv_pos.mpr hdb), abs_of_pos (inv_pos.mpr hda),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hdb))]
    congr 1
    field_simp
  calc
    Measure.map (phaseScale a b) volume = Measure.map (e.symm ∘ s ∘ e) volume := by rw [hs]
    _ = Measure.map e.symm (Measure.map s (Measure.map e volume)) := by
      rw [← Measure.map_map (by fun_prop) (by fun_prop),
        ← Measure.map_map (by fun_prop) (by fun_prop)]
    _ = Measure.map e.symm
        (ENNReal.ofReal ((a ^ d * b ^ d)⁻¹) • (volume.prod volume)) := by
      rw [he.map_eq]
      rw [Measure.volume_eq_prod (GKEK.Pos d) (GKEK.Pos d)]
      exact congrArg (Measure.map e.symm) hsm
    _ = ENNReal.ofReal ((a ^ d * b ^ d)⁻¹) • volume := by
      rw [Measure.map_smul _ (by fun_prop)]
      rw [← Measure.volume_eq_prod (GKEK.Pos d) (GKEK.Pos d), he.symm.map_eq]

private theorem phaseScale_rpow_jacobian {d : ℕ} {t : ℝ} (ht : 0 < t) :
    ((Real.rpow t (-(3 / 2 : ℝ))) ^ d *
      (Real.rpow t (-(1 / 2 : ℝ))) ^ d)⁻¹ = Real.rpow t (2 * (d : ℝ)) := by
  let a : ℝ := Real.rpow t (-(3 / 2 : ℝ))
  let b : ℝ := Real.rpow t (-(1 / 2 : ℝ))
  have haPow : a ^ d = Real.rpow t (-(3 / 2 : ℝ) * (d : ℝ)) := by
    dsimp [a]
    calc
      Real.rpow t (-(3 / 2 : ℝ)) ^ d =
          Real.rpow (Real.rpow t (-(3 / 2 : ℝ))) (d : ℝ) :=
            (Real.rpow_natCast _ _).symm
      _ = Real.rpow t (-(3 / 2 : ℝ) * (d : ℝ)) := (Real.rpow_mul ht.le _ _).symm
  have hbPow : b ^ d = Real.rpow t (-(1 / 2 : ℝ) * (d : ℝ)) := by
    dsimp [b]
    calc
      Real.rpow t (-(1 / 2 : ℝ)) ^ d =
          Real.rpow (Real.rpow t (-(1 / 2 : ℝ))) (d : ℝ) :=
            (Real.rpow_natCast _ _).symm
      _ = Real.rpow t (-(1 / 2 : ℝ) * (d : ℝ)) := (Real.rpow_mul ht.le _ _).symm
  have hprod : (a ^ d * b ^ d)⁻¹ = Real.rpow t (2 * (d : ℝ)) := by
    rw [haPow, hbPow]
    have hadd := Real.rpow_add ht
      (-(3 / 2 : ℝ) * (d : ℝ)) (-(1 / 2 : ℝ) * (d : ℝ))
    calc
      (Real.rpow t (-(3 / 2 : ℝ) * (d : ℝ)) *
          Real.rpow t (-(1 / 2 : ℝ) * (d : ℝ)))⁻¹ =
        (Real.rpow t (-(3 / 2 : ℝ) * (d : ℝ) +
          -(1 / 2 : ℝ) * (d : ℝ)))⁻¹ := by
            exact (congrArg (fun z : ℝ => z⁻¹) hadd).symm
      _ = (Real.rpow t (-(2 * (d : ℝ))))⁻¹ := by congr 1; ring_nf
      _ = Real.rpow t (2 * (d : ℝ)) := by
        simpa using congrArg (fun z : ℝ => z⁻¹)
          (Real.rpow_neg ht.le (2 * (d : ℝ)))
  exact hprod

private theorem eLpNorm_phaseScale {d : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {p : ENNReal} (hpzero : p ≠ 0) (hptop : p ≠ ⊤)
    (f : GKEK.Phase d → ℝ) (hf : AEStronglyMeasurable f volume) :
    eLpNorm (f ∘ phaseScale a b) p volume =
      (ENNReal.ofReal ((a ^ d * b ^ d)⁻¹)) ^ (1 / p.toReal) •
        eLpNorm f p volume := by
  have hmap := phaseScale_map (d := d) ha hb
  have hfmap : AEStronglyMeasurable f (Measure.map (phaseScale a b) volume) := by
    rw [hmap]
    exact hf.smul_measure _
  have hrecip : (1 / p).toReal = 1 / p.toReal := by
    simp only [one_div, ENNReal.toReal_inv]
  calc
    eLpNorm (f ∘ phaseScale a b) p volume =
        eLpNorm f p (Measure.map (phaseScale a b) volume) :=
      (eLpNorm_map_measure hfmap
        ((phaseScale (d := d) a b).continuous.aemeasurable)).symm
    _ = eLpNorm f p (ENNReal.ofReal ((a ^ d * b ^ d)⁻¹) • volume) := by rw [hmap]
    _ = (ENNReal.ofReal ((a ^ d * b ^ d)⁻¹)) ^ (1 / p).toReal •
        eLpNorm f p volume :=
      eLpNorm_smul_measure_of_ne_zero_of_ne_top (μ := volume)
        (f := f) hpzero hptop (ENNReal.ofReal ((a ^ d * b ^ d)⁻¹))
    _ = _ := by rw [hrecip]

private noncomputable def kernelDirection {d n : ℕ} (ix : Fin n → Fin d) (isX : Fin n → Bool)
    (i : Fin n) : GKEK.Phase d :=
  if isX i then GKEK.Phase.mk (EuclideanSpace.single (ix i) (1 : ℝ)) 0
  else GKEK.Phase.mk 0 (EuclideanSpace.single (ix i) (1 : ℝ))

private noncomputable def kernelDirectionalDerivative {d n : ℕ} (ix : Fin n → Fin d)
    (isX : Fin n → Bool) (t : ℝ) (y : GKEK.Phase d) : ℝ :=
  iteratedFDeriv ℝ n (fun w : GKEK.Phase d => retardedKernel t w) y
    (kernelDirection ix isX)

private theorem kernelDirectionScalars_prod {n : ℕ}
    (isX : Fin n → Bool) (a b : ℝ) :
    ∏ i : Fin n, (if isX i = true then a else b) =
      a ^ (Finset.univ.filter (fun i : Fin n => isX i = true)).card *
        b ^ (n - (Finset.univ.filter (fun i : Fin n => isX i = true)).card) := by
  classical
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  have hcard : (Finset.univ.filter (fun i : Fin n => ¬ isX i = true)).card =
      n - (Finset.univ.filter (fun i : Fin n => isX i = true)).card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (p := fun i : Fin n => isX i = true)
    have hs : (Finset.univ.filter (fun i : Fin n => isX i = true)).card +
        (Finset.univ.filter (fun i : Fin n => isX i = false)).card = n := by
      simpa using h
    have hneg : (Finset.univ.filter (fun i : Fin n => ¬ isX i = true)).card =
        (Finset.univ.filter (fun i : Fin n => isX i = false)).card := by
      congr 1
    rw [hneg]
    omega
  rw [hcard]

private theorem kernelDirectionalDerivative_scale {d n : ℕ} (ix : Fin n → Fin d)
    (isX : Fin n → Bool) {t : ℝ} (ht : 0 < t) (y : GKEK.Phase d) :
    kernelDirectionalDerivative ix isX t y =
      Real.rpow t (-(3 / 2 *
          ((Finset.univ.filter (fun i : Fin n => isX i = true)).card : ℝ) +
        1 / 2 * ((n - (Finset.univ.filter (fun i : Fin n => isX i = true)).card : ℕ) : ℝ) +
        2 * (d : ℝ))) *
      kernelDirectionalDerivative ix isX 1
        (phaseScale (Real.rpow t (-(3 / 2 : ℝ))) (Real.rpow t (-(1 / 2 : ℝ))) y) := by
  let a : ℝ := Real.rpow t (-(3 / 2 : ℝ))
  let b : ℝ := Real.rpow t (-(1 / 2 : ℝ))
  let m : ℕ := (Finset.univ.filter (fun i : Fin n => isX i = true)).card
  let k : ℕ := n - m
  have ha : 0 < a := Real.rpow_pos_of_pos ht _
  have hb : 0 < b := Real.rpow_pos_of_pos ht _
  have hscale : ∀ w : GKEK.Phase d,
      retardedKernel t w = Real.rpow t (-(2 * (d : ℝ))) *
        retardedKernel 1 (phaseScale a b w) := by
    intro w
    have h := kernelScaling (d := d) ht w.q w.p
    have hw : GKEK.Phase.mk w.q w.p = w := by
      change WithLp.toLp 2 (WithLp.ofLp w) = w
      exact WithLp.toLp_ofLp 2 w
    rw [hw] at h
    simpa [a, b, phaseScale_apply] using h
  have hprofile : ContDiff ℝ ∞ (fun w : GKEK.Phase d => retardedKernel 1 w) :=
    kernelSmooth (d := d) (t := 1) (by norm_num)
  have hcomp : ContDiff ℝ ∞
      (fun w : GKEK.Phase d => retardedKernel 1 (phaseScale a b w)) :=
    hprofile.comp_continuousLinearMap (g := phaseScale a b)
  have hcompN : ContDiff ℝ n
      (fun w : GKEK.Phase d => retardedKernel 1 (phaseScale a b w)) :=
    hcomp.of_le (by simp : (n : ℕ∞ω) ≤ ∞)
  have hiter :=
    (phaseScale a b).iteratedFDeriv_comp_right hprofile y (by simp : (n : ℕ∞ω) ≤ ∞)
  have hdirs : (fun i => phaseScale a b (kernelDirection ix isX i)) =
      fun i => (if isX i = true then a else b) • kernelDirection ix isX i := by
    funext i
    by_cases hi : isX i = true
    · simp only [kernelDirection, hi]
      exact phaseScale_xDirection a b (ix i)
    · have hn : isX i = false := Bool.eq_false_iff.mpr hi
      simp only [kernelDirection, hn]
      exact phaseScale_vDirection a b (ix i)
  have hfactor : (∏ i : Fin n, (if isX i = true then a else b)) =
      Real.rpow t (-(3 / 2 * (m : ℝ) + 1 / 2 * (k : ℝ))) := by
    rw [kernelDirectionScalars_prod]
    have hpa : a ^ m = Real.rpow t (-(3 / 2 : ℝ) * (m : ℝ)) := by
      dsimp [a]
      calc
        Real.rpow t (-(3 / 2 : ℝ)) ^ m =
            Real.rpow (Real.rpow t (-(3 / 2 : ℝ))) (m : ℝ) :=
              (Real.rpow_natCast _ _).symm
        _ = Real.rpow t (-(3 / 2 : ℝ) * (m : ℝ)) :=
              (Real.rpow_mul ht.le _ _).symm
    have hpb : b ^ k = Real.rpow t (-(1 / 2 : ℝ) * (k : ℝ)) := by
      dsimp [b]
      calc
        Real.rpow t (-(1 / 2 : ℝ)) ^ k =
            Real.rpow (Real.rpow t (-(1 / 2 : ℝ))) (k : ℝ) :=
              (Real.rpow_natCast _ _).symm
        _ = Real.rpow t (-(1 / 2 : ℝ) * (k : ℝ)) :=
              (Real.rpow_mul ht.le _ _).symm
    rw [hpa, hpb]
    calc
      Real.rpow t (-(3 / 2 : ℝ) * (m : ℝ)) *
          Real.rpow t (-(1 / 2 : ℝ) * (k : ℝ)) =
        Real.rpow t (-(3 / 2 : ℝ) * (m : ℝ) + -(1 / 2 : ℝ) * (k : ℝ)) :=
          (Real.rpow_add ht _ _).symm
      _ = Real.rpow t (-(3 / 2 * (m : ℝ) + 1 / 2 * (k : ℝ))) := by
        congr 1
        ring
  have hcoef : Real.rpow t (-(2 * (d : ℝ))) *
      Real.rpow t (-(3 / 2 * (m : ℝ) + 1 / 2 * (k : ℝ))) =
      Real.rpow t (-(3 / 2 * (m : ℝ) + 1 / 2 * (k : ℝ) + 2 * (d : ℝ))) := by
    calc
      Real.rpow t (-(2 * (d : ℝ))) *
          Real.rpow t (-(3 / 2 * (m : ℝ) + 1 / 2 * (k : ℝ))) =
        Real.rpow t (-(2 * (d : ℝ)) +
          -(3 / 2 * (m : ℝ) + 1 / 2 * (k : ℝ))) :=
            (Real.rpow_add ht _ _).symm
      _ = Real.rpow t (-(3 / 2 * (m : ℝ) + 1 / 2 * (k : ℝ) + 2 * (d : ℝ))) := by
        congr 1
        ring
  unfold kernelDirectionalDerivative
  have hfun : (fun w : GKEK.Phase d => retardedKernel t w) =
      fun w => Real.rpow t (-(2 * (d : ℝ))) *
        retardedKernel 1 (phaseScale a b w) := funext hscale
  have hbaseEval :
      (iteratedFDeriv ℝ n (fun w : GKEK.Phase d => retardedKernel 1 (phaseScale a b w)) y)
          (kernelDirection ix isX) =
        (∏ i : Fin n, if isX i = true then a else b) •
          (iteratedFDeriv ℝ n (fun w : GKEK.Phase d => retardedKernel 1 w)
            (phaseScale a b y) (kernelDirection ix isX)) := by
    change (iteratedFDeriv ℝ n
        ((fun w : GKEK.Phase d => retardedKernel 1 w) ∘ ⇑(phaseScale a b)) y)
        (kernelDirection ix isX) = _
    rw [hiter]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    rw [hdirs, ContinuousMultilinearMap.map_smul_univ]
  have hconst := iteratedFDeriv_const_smul_apply (i := n)
      (a := Real.rpow t (-(2 * (d : ℝ)))) (x := y) hcompN.contDiffAt
  rw [hfun]
  change (iteratedFDeriv ℝ n
      (Real.rpow t (-(2 * (d : ℝ))) •
        (fun w : GKEK.Phase d => retardedKernel 1 (phaseScale a b w))) y)
      (kernelDirection ix isX) = _
  rw [hconst]
  simp only [smul_apply]
  rw [hbaseEval]
  simp only [smul_eq_mul]
  rw [hfactor, ← mul_assoc, hcoef]

private theorem phaseGaussianIntegrable {d : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun y : GKEK.Phase d => Real.exp (-b * ‖y‖ ^ 2)) := by
  apply Integrable.of_integral_ne_zero
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _).ne'

private theorem kernelDirection_norm {d n : ℕ} (ix : Fin n → Fin d)
    (isX : Fin n → Bool) (i : Fin n) : ‖kernelDirection ix isX i‖ = 1 := by
  by_cases hi : isX i = true
  · simp [kernelDirection, hi, GKEK.Phase.mk]
  · have hi' : isX i = false := Bool.eq_false_iff.mpr hi
    simp [kernelDirection, hi', GKEK.Phase.mk]

private theorem kernelDirectionalDerivative_gaussian_bound {d n : ℕ}
    (ix : Fin n → Fin d) (isX : Fin n → Bool) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ y : GKEK.Phase d,
      |kernelDirectionalDerivative ix isX 1 y| ≤ C * Real.exp (-c * ‖y‖ ^ 2) := by
  obtain ⟨C, c, hC, hc, hbound⟩ :=
    kernelDerivativeGaussianBound (d := d) (t := 1) (by norm_num) n
  refine ⟨C, c, hC, hc, fun y => ?_⟩
  have hdirs : ∏ i : Fin n, ‖kernelDirection ix isX i‖ = 1 := by
    simp [kernelDirection_norm]
  unfold kernelDirectionalDerivative
  calc
    |(iteratedFDeriv ℝ n (fun y : GKEK.Phase d => retardedKernel 1 y) y)
        (kernelDirection ix isX)| ≤
      ‖iteratedFDeriv ℝ n (fun y : GKEK.Phase d => retardedKernel 1 y) y‖ *
        ∏ i : Fin n, ‖kernelDirection ix isX i‖ := by
          simpa only [Real.norm_eq_abs] using
            (ContinuousMultilinearMap.le_opNorm
              (iteratedFDeriv ℝ n (fun y : GKEK.Phase d => retardedKernel 1 y) y)
              (kernelDirection ix isX))
    _ ≤ C * Real.exp (-c * ‖y‖ ^ 2) := by simpa [hdirs] using hbound y

private theorem kernelDirectionalDerivative_eLpNorm_lt_top {d n : ℕ}
    (ix : Fin n → Fin d) (isX : Fin n → Bool) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun y : GKEK.Phase d =>
      |kernelDirectionalDerivative ix isX 1 y|) (ENNReal.ofReal q) volume < ⊤ := by
  obtain ⟨C, c, hC, hc, hbound⟩ := kernelDirectionalDerivative_gaussian_bound ix isX
  have hqpos : 0 < q := by linarith
  have hqnonneg : 0 ≤ q := hqpos.le
  have hpzero : ENNReal.ofReal q ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    linarith
  have hptop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hqpos.le
  let f : GKEK.Phase d → ℝ := fun y =>
    |kernelDirectionalDerivative ix isX 1 y|
  have hcontIter : Continuous
      (fun y : GKEK.Phase d =>
        iteratedFDeriv ℝ n (fun y : GKEK.Phase d => retardedKernel 1 y) y) :=
    (kernelSmooth (d := d) (t := 1) (by norm_num)).continuous_iteratedFDeriv
      (by simp : n ≤ (∞ : ℕ∞ω))
  have hcontD : Continuous (fun y : GKEK.Phase d =>
      (iteratedFDeriv ℝ n (fun y : GKEK.Phase d => retardedKernel 1 y) y)
        (kernelDirection ix isX)) :=
    ContinuousEval.continuous_eval.comp
      (hcontIter.prodMk (continuous_const : Continuous fun _ : GKEK.Phase d =>
        kernelDirection ix isX))
  have hcont : Continuous f := by
    simpa [f, kernelDirectionalDerivative] using hcontD.abs
  have hf : AEStronglyMeasurable f volume := hcont.aestronglyMeasurable
  have hgauss : Integrable (fun y : GKEK.Phase d =>
      Real.exp (-(c * q) * ‖y‖ ^ 2)) :=
    phaseGaussianIntegrable (by positivity)
  have hmajor : Integrable (fun y : GKEK.Phase d =>
      C ^ q * Real.exp (-(c * q) * ‖y‖ ^ 2)) := by
    simpa only [mul_comm (Real.exp _)] using hgauss.const_mul (C ^ q)
  have hmajorNonneg (y : GKEK.Phase d) :
      0 ≤ C ^ q * Real.exp (-(c * q) * ‖y‖ ^ 2) := by positivity
  have hmajorTop : (∫⁻ y : GKEK.Phase d,
      ENNReal.ofReal (C ^ q * Real.exp (-(c * q) * ‖y‖ ^ 2)) ∂volume) < ⊤ := by
    convert hmajor.lintegral_lt_top using 1
  have hlinTop : (∫⁻ y : GKEK.Phase d, ‖f y‖ₑ ^ q ∂volume) < ⊤ := by
    apply lt_of_le_of_lt _ hmajorTop
    apply lintegral_mono
    intro y
    have hpow := Real.rpow_le_rpow (abs_nonneg _) (hbound y) hqnonneg
    dsimp only [f]
    rw [Real.eNorm_eq_ofReal_abs, abs_abs]
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hqnonneg]
    apply ENNReal.ofReal_le_ofReal
    calc
      |kernelDirectionalDerivative ix isX 1 y| ^ q ≤
          (C * Real.exp (-c * ‖y‖ ^ 2)) ^ q := hpow
      _ = C ^ q * Real.exp (-(c * q) * ‖y‖ ^ 2) := by
        rw [Real.mul_rpow hC.le (Real.exp_pos _).le]
        rw [← Real.exp_mul]
        congr 1
        ring_nf
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hpzero hptop hf]
  simpa [f, hpReal] using hlinTop

/-- The derivative norms of the Kolmogorov kernel: exact (L^q) scaling of every coordinate
derivative of the retarded kernel. -/
theorem kernelDerivativeNormScaling {d : ℕ} :
    ∀ n : ℕ, ∀ ix : Fin n → Fin d, ∀ isX : Fin n → Bool, ∀ q : ℝ, 1 ≤ q →
      ∃ c : ℝ, 0 ≤ c ∧ ∀ t : ℝ, 0 < t →
        let G : ℝ × GKEK.Phase d → ℝ := fun z => retardedKernel z.1 z.2
        let dxCount : ℝ :=
          (Finset.univ.filter (fun i : Fin n => isX i = true)).card
        let dvCount : ℝ := (n : ℝ) - dxCount
        let D : GKEK.Phase d → ℝ := fun y =>
          iteratedFDeriv ℝ n (fun w : GKEK.Phase d => G (t, w)) y
            (fun i => if isX i then
              GKEK.Phase.mk (EuclideanSpace.single (ix i) 1) 0
              else GKEK.Phase.mk 0 (EuclideanSpace.single (ix i) 1))
        (eLpNorm (fun y : GKEK.Phase d => |D y|) (ENNReal.ofReal q) volume < ⊤) ∧
        (eLpNorm (fun y : GKEK.Phase d => |D y|) (ENNReal.ofReal q) volume).toReal =
          c * Real.rpow t (-(3 / 2 * dxCount + 1 / 2 * dvCount +
            2 * (d : ℝ) * (1 - 1 / q))) := by
  intro n ix isX q hq
  let p : ENNReal := ENNReal.ofReal q
  let m : ℕ := (Finset.univ.filter (fun i : Fin n => isX i = true)).card
  let k : ℕ := n - m
  let base : GKEK.Phase d → ℝ :=
    fun y => |kernelDirectionalDerivative ix isX 1 y|
  let c : ℝ := (eLpNorm base p volume).toReal
  have hqpos : 0 < q := by linarith
  have hpzero : p ≠ 0 := by
    dsimp [p]
    intro hzero
    exact (not_le_of_gt hqpos) (ENNReal.ofReal_eq_zero.mp hzero)
  have hptop : p ≠ ⊤ := by simp [p]
  have hpReal : p.toReal = q := by simp [p, ENNReal.toReal_ofReal, hqpos.le]
  have hbaseFinite : eLpNorm base p volume < ⊤ := by
    simpa [base, p] using kernelDirectionalDerivative_eLpNorm_lt_top ix isX hq
  have hbaseMeas : AEStronglyMeasurable base volume :=
    aestronglyMeasurable_of_eLpNorm_ne_top hbaseFinite.ne
  have hbase : eLpNorm base p volume = ENNReal.ofReal c :=
    (ENNReal.ofReal_toReal hbaseFinite.ne).symm
  refine ⟨c, ENNReal.toReal_nonneg, ?_⟩
  intro t ht
  dsimp only
  let a : ℝ := Real.rpow t (-(3 / 2 : ℝ))
  let b : ℝ := Real.rpow t (-(1 / 2 : ℝ))
  let A : ℝ := Real.rpow t
    (-(3 / 2 * (m : ℝ) + 1 / 2 * (k : ℝ) + 2 * (d : ℝ)))
  let scaledBase : GKEK.Phase d → ℝ := base ∘ phaseScale a b
  have ha : 0 < a := Real.rpow_pos_of_pos ht _
  have hb : 0 < b := Real.rpow_pos_of_pos ht _
  have hA : 0 < A := Real.rpow_pos_of_pos ht _
  have hscale : ∀ y : GKEK.Phase d,
      |kernelDirectionalDerivative ix isX t y| = A * scaledBase y := by
    intro y
    calc
      |kernelDirectionalDerivative ix isX t y| =
          |Real.rpow t (-(3 / 2 * (m : ℝ) + 1 / 2 * (k : ℝ) +
            2 * (d : ℝ))) *
              kernelDirectionalDerivative ix isX 1
                (phaseScale (Real.rpow t (-(3 / 2 : ℝ)))
                  (Real.rpow t (-(1 / 2 : ℝ))) y)| := by
            rw [kernelDirectionalDerivative_scale ix isX ht y]
      _ = A * scaledBase y := by
        rw [abs_mul]
        have hcoef : Real.rpow t
            (-(3 / 2 * (m : ℝ) + 1 / 2 * (k : ℝ) + 2 * (d : ℝ))) = A := rfl
        have hcoefPos : 0 < Real.rpow t
            (-(3 / 2 * (m : ℝ) + 1 / 2 * (k : ℝ) + 2 * (d : ℝ))) :=
          Real.rpow_pos_of_pos ht _
        rw [abs_of_pos hcoefPos, hcoef]
        rfl
  have hfun : (fun y : GKEK.Phase d =>
      |kernelDirectionalDerivative ix isX t y|) = A • scaledBase := by
    funext y
    rw [hscale y]
    rfl
  have hnorm : eLpNorm (fun y : GKEK.Phase d =>
      |kernelDirectionalDerivative ix isX t y|) p volume =
      ‖A‖ₑ * eLpNorm scaledBase p volume := by
    calc
      _ = eLpNorm (A • scaledBase) p volume := by rw [hfun]
      _ = _ := eLpNorm_const_smul A scaledBase p volume
  have hphase : eLpNorm scaledBase p volume =
      (ENNReal.ofReal (Real.rpow t (2 * (d : ℝ)))) ^ (1 / p.toReal) •
        eLpNorm base p volume := by
    have h := eLpNorm_phaseScale ha hb hpzero hptop base hbaseMeas
    change eLpNorm (base ∘ phaseScale a b) p volume = _
    rw [phaseScale_rpow_jacobian ht] at h
    exact h
  have hroot :
      (ENNReal.ofReal (Real.rpow t (2 * (d : ℝ)))) ^ (1 / p.toReal) =
        ENNReal.ofReal (Real.rpow t (2 * (d : ℝ) / q)) := by
    rw [hpReal]
    rw [ENNReal.ofReal_rpow_of_pos
      (x := Real.rpow t (2 * (d : ℝ))) (p := 1 / q)
      (Real.rpow_pos_of_pos ht _)]
    congr 1
    calc
      (Real.rpow t (2 * (d : ℝ))) ^ (1 / q) =
          Real.rpow t (2 * (d : ℝ) * (1 / q)) :=
            (Real.rpow_mul ht.le _ _).symm
      _ = Real.rpow t (2 * (d : ℝ) / q) :=
        congrArg (Real.rpow t) (by ring)
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hAenorm : ‖A‖ₑ = ENNReal.ofReal A := by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos hA]
  have hLpExact : eLpNorm (fun y : GKEK.Phase d =>
      |kernelDirectionalDerivative ix isX t y|) p volume =
      ENNReal.ofReal (A * Real.rpow t (2 * (d : ℝ) / q) * c) := by
    calc
      _ = ‖A‖ₑ * eLpNorm scaledBase p volume := hnorm
      _ = ENNReal.ofReal (A * Real.rpow t (2 * (d : ℝ) / q) * c) := by
        rw [hphase, hroot, hbase]
        rw [hAenorm]
        simp only [smul_eq_mul]
        have hmulRoot : ENNReal.ofReal
            (Real.rpow t (2 * (d : ℝ) / q) * c) =
            ENNReal.ofReal (Real.rpow t (2 * (d : ℝ) / q)) * ENNReal.ofReal c :=
          ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt ht) _)
        calc
          ENNReal.ofReal A *
              (ENNReal.ofReal (Real.rpow t (2 * (d : ℝ) / q)) * ENNReal.ofReal c) =
            ENNReal.ofReal A *
              ENNReal.ofReal (Real.rpow t (2 * (d : ℝ) / q) * c) := by
                rw [← hmulRoot]
          _ = ENNReal.ofReal
              (A * (Real.rpow t (2 * (d : ℝ) / q) * c)) := by
                rw [← ENNReal.ofReal_mul hA.le]
          _ = ENNReal.ofReal (A * Real.rpow t (2 * (d : ℝ) / q) * c) := by
                congr 1
                ring
  have htime : A * Real.rpow t (2 * (d : ℝ) / q) =
      Real.rpow t (-(3 / 2 * (m : ℝ) + 1 / 2 * (k : ℝ) + 2 * (d : ℝ)) +
        2 * (d : ℝ) / q) := by
    dsimp [A]
    exact (Real.rpow_add ht _ _).symm
  have hnonneg : 0 ≤ A * Real.rpow t (2 * (d : ℝ) / q) * c :=
    mul_nonneg (mul_nonneg hA.le (Real.rpow_nonneg (le_of_lt ht) _)) hc
  have hfinite : eLpNorm (fun y : GKEK.Phase d =>
      |kernelDirectionalDerivative ix isX t y|) p volume < ⊤ := by
    rw [hLpExact]
    exact ENNReal.ofReal_lt_top
  have hmle : m ≤ n := by
    dsimp [m]
    simpa using Finset.card_filter_le Finset.univ (fun i : Fin n => isX i = true)
  have hbaseNormReal :
      (eLpNorm (fun y : GKEK.Phase d =>
        |kernelDirectionalDerivative ix isX t y|) p volume).toReal =
        c * Real.rpow t (-(3 / 2 * (m : ℝ) + 1 / 2 * (k : ℝ) +
          2 * (d : ℝ) * (1 - 1 / q))) := by
    rw [hLpExact, ENNReal.toReal_ofReal hnonneg]
    calc
      A * Real.rpow t (2 * (d : ℝ) / q) * c =
          c * (A * Real.rpow t (2 * (d : ℝ) / q)) := by ring
      _ = c * Real.rpow t
          (-(3 / 2 * (m : ℝ) + 1 / 2 * (k : ℝ) + 2 * (d : ℝ)) +
            2 * (d : ℝ) / q) := by rw [htime]
      _ = c * Real.rpow t
          (-(3 / 2 * (m : ℝ) + 1 / 2 * (k : ℝ) +
            2 * (d : ℝ) * (1 - 1 / q))) :=
        congrArg (fun e => c * Real.rpow t e) (by ring)
  have hdir : kernelDirection ix isX = (fun i =>
      if isX i = true then GKEK.Phase.mk (EuclideanSpace.single (ix i) 1) 0
      else GKEK.Phase.mk 0 (EuclideanSpace.single (ix i) 1)) := by
    funext i
    cases hi : isX i <;> simp [kernelDirection, hi]
  refine ⟨?_, ?_⟩
  · simpa [p, kernelDirectionalDerivative, hdir] using hfinite
  · simpa [p, kernelDirectionalDerivative, hdir, m, k,
      Nat.cast_sub hmle] using hbaseNormReal

end GKEK.Internal.Regularity

end
