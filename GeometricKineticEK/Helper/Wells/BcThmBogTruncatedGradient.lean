/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.BcThmBogShortTimeFourierBound
public import GeometricKineticEK.Helper.Wells.BcThmBogSmoothTruncations
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Uniform gradient estimate for the truncated Bogovskii field
-/

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped ContDiff ENNReal

namespace GKEK.Internal.Wells

private def bcBogTruncatedCube {d : ℕ} : Set (GKEK.Pos d) :=
  {x | ∀ i : Fin d, |x i| < 1 / 2}

private def bcBogTruncatedAverage {d : ℕ} (J : Set ℝ)
    (profile g : GKEK.Pos d → ℝ) : GKEK.Pos d → ℝ := fun x =>
  ∫ t in J, (∫ y in bcBogTruncatedCube, profile (y + t⁻¹ • (x-y)) * g y ∂volume) /
    t ^ d ∂volume

private theorem bcBogTruncatedCube_eq_source {d : ℕ} :
    bcBogTruncatedCube (d := d) =
      {x : GKEK.Pos d | ∀ i : Fin d, |x.ofLp i| < 1 / 2} := by
  ext x
  simp [bcBogTruncatedCube]

private theorem bcBogTruncatedCube_volume {d : ℕ} :
    volume (bcBogTruncatedCube (d := d)) = 1 := by
  let B : Set (Fin d → ℝ) := Set.pi Set.univ
    (fun _ : Fin d => Set.Ioo (-(1 / 2 : ℝ)) (1 / 2))
  have hMP : MeasurePreserving (fun x : GKEK.Pos d => x.ofLp) volume volume :=
    PiLp.volume_preserving_ofLp (Fin d)
  have hpre : (fun x : GKEK.Pos d => x.ofLp) ⁻¹' B =
      bcBogTruncatedCube (d := d) := by
    ext x
    simp [B, bcBogTruncatedCube, abs_lt]
  have hBmeas : MeasurableSet B :=
    MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ioo
  calc
    volume (bcBogTruncatedCube (d := d)) = volume B := by
      calc
        volume (bcBogTruncatedCube (d := d)) = volume ((fun x : GKEK.Pos d => x.ofLp) ⁻¹' B) := by
          rw [hpre]
        _ = volume B := hMP.measure_preimage hBmeas.nullMeasurableSet
    _ = ∏ i : Fin d, ENNReal.ofReal ((1 / 2 : ℝ) - (-(1 / 2 : ℝ))) := by
      simpa [B] using (Real.volume_pi_Ioo
        (a := fun _ : Fin d => -(1 / 2 : ℝ))
        (b := fun _ : Fin d => (1 / 2 : ℝ)))
    _ = 1 := by norm_num [ENNReal.ofReal_pow]

private theorem bcBogTruncatedDirection_smooth {d : ℕ}
    (φ : GKEK.Pos d → ℝ) (hφ : ContDiff ℝ ∞ φ) (j : Fin d) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ φ x (EuclideanSpace.single j 1)) := by
  exact ((contDiff_succ_iff_fderiv_apply (𝕜 := ℝ) (n := ∞) (f := φ)).mp hφ).2.2
    (EuclideanSpace.single j 1)

private theorem bcBogTruncatedDirection_sup_bound {d : ℕ}
    (φ : GKEK.Pos d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (j : Fin d) :
    ∀ x, |fderiv ℝ φ x (EuclideanSpace.single j 1)| ≤
      sSup (Set.range (fun y => |fderiv ℝ φ y (EuclideanSpace.single j 1)|)) := by
  let e : GKEK.Pos d := EuclideanSpace.single j 1
  let D : GKEK.Pos d → ℝ := fun x => fderiv ℝ φ x e
  have hbound := hφc.exists_bound_iteratedFDeriv hφ 1
  obtain ⟨C, hC, hCbound⟩ := hbound
  have hD : ∀ x, |D x| ≤ C := by
    intro x
    have hderiv : ‖fderiv ℝ φ x‖ ≤ C := by
      rw [← norm_iteratedFDeriv_one]
      exact hCbound 1 (by omega) x
    calc
      |D x| = ‖fderiv ℝ φ x e‖ := by simp [D, Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ φ x‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C := by simpa [e] using hderiv
  have hbdd : BddAbove (Set.range fun x => |D x|) := by
    refine ⟨C, ?_⟩
    rintro y ⟨x, rfl⟩
    exact hD x
  intro x
  exact le_csSup hbdd ⟨x, rfl⟩

set_option maxHeartbeats 400000 in
-- The product-measure estimate below contains nested Bochner integrals and a change of
-- variables on the product measure; it needs a 400000-heartbeat budget.
private theorem bcBogTruncatedLargeParameter_bound {d : ℕ} (hd : 0 < d)
    (ε : ℝ) (hε : 0 < ε) (hεhalf : ε < 1 / 2)
    (φ g : GKEK.Pos d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Metric.ball (0 : GKEK.Pos d) (1 / 2))
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ bcBogTruncatedCube) (j : Fin d) :
    eLpNorm (fun x => fderiv ℝ (bcBogTruncatedAverage (Set.Icc (1 / 2) 1) φ g) x
      (EuclideanSpace.single j 1)) 2 volume ≤
      ENNReal.ofReal (2 ^ d * sSup (Set.range
        (fun x => |fderiv ℝ φ x (EuclideanSpace.single j 1)|))) * eLpNorm g 2 volume := by
  classical
  let Q : Set (GKEK.Pos d) := bcBogTruncatedCube
  let I : Set ℝ := Set.Icc (1 / 2) 1
  let V := fun J profile h => bcBogTruncatedAverage (d := d) J profile h
  let μt : Measure ℝ := volume.restrict I
  let μx : Measure (GKEK.Pos d) := volume.restrict Q
  let μ : Measure (ℝ × GKEK.Pos d) := μt.prod μx
  let e : GKEK.Pos d := EuclideanSpace.single j 1
  let Dφ : GKEK.Pos d → ℝ := fun x => fderiv ℝ φ x e
  let Kφ : ℝ := sSup (Set.range fun x => |Dφ x|)
  let F : GKEK.Pos d → ℝ × GKEK.Pos d → ℝ := fun x p =>
    (fderiv ℝ φ (p.2 + p.1⁻¹ • (x - p.2)) (p.1⁻¹ • e) * g p.2) / p.1 ^ d
  let W : ℝ × GKEK.Pos d → ℝ := fun p => 2 ^ (d + 1) * Kφ * |g p.2|
  have hQvol : volume Q = 1 := by simpa [Q] using bcBogTruncatedCube_volume (d := d)
  have hQmeas : MeasurableSet Q := by
    let B : Set (Fin d → ℝ) := Set.pi Set.univ
      (fun _ : Fin d => Set.Ioo (-(1 / 2 : ℝ)) (1 / 2))
    have hMP : Measurable (fun x : GKEK.Pos d => x.ofLp) :=
      (PiLp.volume_preserving_ofLp (Fin d)).measurable
    have hB : MeasurableSet B :=
      MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ioo
    have hQeq : Q = (fun x : GKEK.Pos d => x.ofLp) ⁻¹' B := by
      ext x
      simp [Q, B, bcBogTruncatedCube, abs_lt]
    rw [hQeq]
    exact hB.preimage hMP
  have hImeas : MeasurableSet I := measurableSet_Icc
  have hIvol : volume I = ENNReal.ofReal (1 / 2 : ℝ) := by
    change volume (Set.Icc (1 / 2 : ℝ) 1) = _
    rw [Real.volume_Icc]
    norm_num
  set_option linter.style.haveILetI false in
  haveI instBcBogTruncatedTimeMeasureFinite : IsFiniteMeasure μt := by
    dsimp [μt]
    apply isFiniteMeasure_restrict.mpr
    rw [hIvol]
    exact ENNReal.ofReal_ne_top
  set_option linter.style.haveILetI false in
  haveI instBcBogTruncatedSpaceMeasureFinite : IsFiniteMeasure μx := by
    dsimp [μx]
    apply isFiniteMeasure_restrict.mpr
    rw [hQvol]
    exact ENNReal.one_ne_top
  have hμeq : μ = (volume.prod volume).restrict (I ×ˢ Q) := by
    dsimp [μ, μt, μx]
    exact Measure.prod_restrict I Q
  have hDsup := bcBogTruncatedDirection_sup_bound φ hφ hφc j
  have hKnonneg : 0 ≤ Kφ := by
    dsimp [Kφ, Dφ]
    exact le_trans (abs_nonneg _) (hDsup 0)
  have hgBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |g y| ≤ C := by
    obtain ⟨C, hC, hCb⟩ := hgc.exists_bound_iteratedFDeriv hg 0
    refine ⟨C, hC, ?_⟩
    intro y
    have hy := hCb 0 (by omega) y
    simpa [Real.norm_eq_abs, norm_iteratedFDeriv_zero] using hy
  obtain ⟨Cg, hCg, hCgBound⟩ := hgBound
  have hDφcont : Continuous Dφ := (bcBogTruncatedDirection_smooth φ hφ j).continuous
  have hFmeas (x : GKEK.Pos d) : Measurable (F x) := by
    have hEq : F x = fun p =>
        (p.1⁻¹ * Dφ (p.2 + p.1⁻¹ • (x-p.2)) * g p.2) / p.1 ^ d := by
      funext p
      simp [F, Dφ, map_smul, smul_eq_mul, mul_assoc]
    rw [hEq]
    have hInv : Measurable (fun p : ℝ × GKEK.Pos d => p.1⁻¹) :=
      measurable_inv.comp measurable_fst
    have harg : Measurable (fun p : ℝ × GKEK.Pos d =>
        p.2 + p.1⁻¹ • (x - p.2)) := by
      fun_prop
    exact ((hInv.mul (hDφcont.measurable.comp harg)).mul
      (hg.continuous.measurable.comp measurable_snd)).div
        (measurable_fst.pow_const d)
  have hWmeas : Measurable W := by
    dsimp [W]
    exact measurable_const.mul
      (measurable_abs.comp (hg.continuous.measurable.comp measurable_snd))
  have hWmeasμ : AEStronglyMeasurable W μ := hWmeas.aestronglyMeasurable
  have hboundOn : ∀ x p, p ∈ I ×ˢ Q → |F x p| ≤ W p := by
    intro x p hp
    rcases hp with ⟨ht, hy⟩
    have htlo : (1 / 2 : ℝ) ≤ p.1 := ht.1
    have hthi : p.1 ≤ 1 := ht.2
    have htpos : 0 < p.1 := by linarith
    have hinv : |p.1⁻¹| ≤ 2 := by
      rw [abs_of_nonneg (inv_nonneg.mpr htpos.le)]
      by_contra hn
      have hlt : 2 < p.1⁻¹ := lt_of_not_ge hn
      have hmul := mul_lt_mul_of_pos_right hlt htpos
      rw [inv_mul_cancel₀ (ne_of_gt htpos)] at hmul
      linarith
    have hpowpos : 0 < p.1 ^ d := pow_pos htpos d
    have hpowlower : (1 / 2 : ℝ) ^ d ≤ p.1 ^ d := by
      gcongr
    have hinvpow : (p.1 ^ d)⁻¹ ≤ (2 : ℝ) ^ d := by
      calc
        (p.1 ^ d)⁻¹ ≤ ((1 / 2 : ℝ) ^ d)⁻¹ := inv_anti₀ (by positivity) hpowlower
        _ = (2 : ℝ) ^ d := by
          rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow, inv_inv]
    have hder : |fderiv ℝ φ (p.2 + p.1⁻¹ • (x - p.2)) (p.1⁻¹ • e)| ≤
        2 * Kφ := by
      calc
        _ = |p.1⁻¹| * |Dφ (p.2 + p.1⁻¹ • (x - p.2))| := by
          simp [Dφ, map_smul, abs_mul]
        _ ≤ 2 * Kφ := by
          exact mul_le_mul hinv (hDsup _) (abs_nonneg _) (by linarith [hKnonneg])
    have hgabs : 0 ≤ |g p.2| := abs_nonneg _
    dsimp [F, W, Kφ, Dφ]
    rw [abs_div, abs_of_pos hpowpos]
    calc
      |fderiv ℝ φ (p.2 + p.1⁻¹ • (x - p.2)) (p.1⁻¹ • e) * g p.2| / p.1 ^ d
          = (|fderiv ℝ φ (p.2 + p.1⁻¹ • (x - p.2)) (p.1⁻¹ • e)| * |g p.2|) *
              (p.1 ^ d)⁻¹ := by rw [abs_mul, div_eq_mul_inv]
      _ ≤ (2 * Kφ * |g p.2|) * (2 : ℝ) ^ d := by
        exact mul_le_mul (mul_le_mul hder (le_rfl) hgabs (by linarith [hKnonneg]))
          hinvpow (by positivity) (by positivity)
      _ = 2 ^ (d + 1) * Kφ * |g p.2| := by
        rw [pow_succ]
        ring
  have hboundμ (x : GKEK.Pos d) :
      ∀ᵐ p ∂μ, ‖F x p‖ ≤ 2 ^ (d + 1) * Kφ * Cg := by
    rw [hμeq]
    filter_upwards [ae_restrict_mem (hImeas.prod hQmeas)] with p hp
    have h := hboundOn x p hp
    have h' : |F x p| ≤ 2 ^ (d + 1) * Kφ * Cg :=
      le_trans h (by
        dsimp [W]
        exact mul_le_mul_of_nonneg_left (hCgBound p.2) (by positivity))
    simpa [Real.norm_eq_abs] using h'
  have hWboundμ : ∀ᵐ p ∂μ, ‖W p‖ ≤ 2 ^ (d + 1) * Kφ * Cg := by
    filter_upwards with p
    have hy := hCgBound p.2
    have hcoef : 0 ≤ (2 : ℝ) ^ (d + 1) * Kφ := by positivity
    have hWnorm : ‖W p‖ = (2 : ℝ) ^ (d + 1) * Kφ * |g p.2| := by
      simp only [W, Real.norm_eq_abs]
      rw [abs_of_nonneg (mul_nonneg hcoef (abs_nonneg _))]
    calc
      ‖W p‖ = (2 : ℝ) ^ (d + 1) * Kφ * |g p.2| := hWnorm
      _ ≤ (2 : ℝ) ^ (d + 1) * Kφ * Cg := mul_le_mul_of_nonneg_left hy hcoef
  have hWint : Integrable W μ := by
    have hWboundRestr : ∀ᵐ p ∂(μ.restrict Set.univ),
        ‖W p‖ ≤ 2 ^ (d + 1) * Kφ * Cg := by
      rw [ae_restrict_iff' MeasurableSet.univ]
      filter_upwards [hWboundμ] with p hp
      intro _
      exact hp
    have h' : IntegrableOn W Set.univ μ :=
      Measure.integrableOn_of_bounded (s := Set.univ) (μ := μ)
        (IsFiniteMeasure.measure_univ_lt_top (μ := μ)).ne
        (by simpa only [Measure.restrict_univ] using hWmeasμ)
        hWboundRestr
    simpa only [IntegrableOn, Measure.restrict_univ] using h'
  have hFint (x : GKEK.Pos d) : Integrable (F x) μ := by
    have hboundRestr : ∀ᵐ p ∂(μ.restrict Set.univ),
        ‖F x p‖ ≤ 2 ^ (d + 1) * Kφ * Cg := by
      rw [ae_restrict_iff' MeasurableSet.univ]
      filter_upwards [hboundμ x] with p hp
      intro _
      exact hp
    have h' : IntegrableOn (F x) Set.univ μ :=
      Measure.integrableOn_of_bounded (s := Set.univ) (μ := μ)
        (IsFiniteMeasure.measure_univ_lt_top (μ := μ)).ne
        (by simpa only [Measure.restrict_univ] using (hFmeas x).aestronglyMeasurable)
        hboundRestr
    simpa only [IntegrableOn, Measure.restrict_univ] using h'
  have hsource := bc_bog_smooth_truncations hd ε hε hεhalf I
    ordConnected_Icc hImeas (by
      intro t ht
      exact ⟨by linarith [ht.1], ht.2⟩) φ φ g
    hφ hφc hφs hg hgc hφ hφc hφs hgs
  rcases hsource with ⟨_, hVsmooth, hVcompact, hVsupp, hrest⟩
  let j0 : Fin d := ⟨0, by omega⟩
  have hderiv (x : GKEK.Pos d) (j : Fin d) := (hrest x j).1
  rcases (hrest 0 j0).2 with ⟨hUsmooth, hUcompact, hUsupp, hcomponent⟩
  have hVsource : bcBogTruncatedAverage I φ g = fun x =>
      ∫ t in I, (∫ y in
        {z : GKEK.Pos d | ∀ i : Fin d, |z.ofLp i| < 1 / 2},
          φ (y + t⁻¹ • (x-y)) * g y ∂volume) / t ^ d ∂volume := by
    funext x
    simp [bcBogTruncatedAverage, bcBogTruncatedCube_eq_source]
  have hformula : ∀ x, fderiv ℝ (V I φ g) x e =
      ∫ t in I, (∫ y in Q,
        fderiv ℝ φ (y + t⁻¹ • (x-y)) (t⁻¹ • e) * g y ∂volume) / t ^ d ∂volume := by
    intro x
    rw [show V I φ g = bcBogTruncatedAverage I φ g by rfl, hVsource]
    simpa [Q, bcBogTruncatedCube_eq_source, e, map_smul, smul_eq_mul, mul_assoc] using hderiv x j
  have hformula_prod (x : GKEK.Pos d) :
      ∫ t in I, (∫ y in Q,
        fderiv ℝ φ (y + t⁻¹ • (x-y)) (t⁻¹ • e) * g y ∂volume) / t ^ d ∂volume =
      ∫ p, F x p ∂μ := by
    rw [integral_prod _ (hFint x)]
    simp only [μt, μx, F, Q, I, div_eq_mul_inv]
    apply integral_congr_ae
    filter_upwards with t
    rw [integral_mul_const]
  have hpoint : ∀ x, |fderiv ℝ (V I φ g) x e| ≤
      2 ^ d * Kφ * ∫ y in Q, |g y| ∂volume := by
    intro x
    rw [hformula x, hformula_prod x]
    have habs := abs_integral_le_integral_abs (f := F x) (μ := μ)
    have hmono : ∫ p, |F x p| ∂μ ≤ ∫ p, W p ∂μ :=
      integral_mono_ae (hFint x).abs hWint (by
        rw [hμeq]
        filter_upwards [ae_restrict_mem (hImeas.prod hQmeas)] with p hp
        exact hboundOn x p hp)
    calc
      _ = |∫ p, F x p ∂μ| := rfl
      _ ≤ ∫ p, |F x p| ∂μ := habs
      _ ≤ ∫ p, W p ∂μ := hmono
      _ = 2 ^ d * Kφ * ∫ y in Q, |g y| ∂volume := by
        rw [integral_prod W hWint]
        simp only [one_div, integral_const, MeasurableSet.univ, measureReal_restrict_apply,
          subset_univ, inf_of_le_right, Real.volume_real_Icc, smul_eq_mul,
          μt, I, μx, Q, W]
        rw [show max (1 - (2 : ℝ)⁻¹) 0 = (2 : ℝ)⁻¹ by norm_num]
        rw [integral_const_mul]
        rw [pow_succ]
        ring
  have hgint : Integrable g volume := hg.continuous.integrable_of_hasCompactSupport hgc
  have hspace : MemLp g 2 μx := by
    have hglobal : MemLp g 2 volume :=
      hgc.memLp_of_bound hg.continuous.aestronglyMeasurable Cg
        (ae_of_all volume fun x => by
          rw [Real.norm_eq_abs]
          exact hCgBound x)
    exact hglobal.mono_measure (Measure.restrict_le_self)
  have hspaceL1 : ENNReal.ofReal (∫ y in Q, |g y| ∂volume) = eLpNorm g 1 μx := by
    rw [eLpNorm_one_eq_lintegral_eNorm hspace.aestronglyMeasurable]
    have hgintμ : Integrable g μx := hgint.mono_measure (Measure.restrict_le_self)
    simpa [μx, Q] using (ofReal_integral_norm_eq_lintegral_eNorm (μ := μx) (f := g)
      hgintμ)
  have h12 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (p := (1 : ENNReal)) (q := (2 : ENNReal)) (by norm_num) hspace.aestronglyMeasurable
  have h12' : eLpNorm g 1 μx ≤ eLpNorm g 2 μx := by
    simpa [μx, hQvol] using h12
  have hL1 : ∫ y in Q, |g y| ∂volume ≤ (eLpNorm g 2 μx).toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal (hspace.eLpNorm_ne_top)).mp
    rw [hspaceL1]
    exact h12'
  have hKcoef : 0 ≤ 2 ^ d * Kφ := by positivity
  have hres : eLpNorm (fun x => fderiv ℝ (V I φ g) x e) 2 μx ≤
      ENNReal.ofReal (2 ^ d * Kφ * (eLpNorm g 2 μx).toReal) := by
    have hDmeas : AEStronglyMeasurable (fun x => fderiv ℝ (V I φ g) x e) μx :=
      (bcBogTruncatedDirection_smooth (V I φ g) hVsmooth j).continuous.aestronglyMeasurable
    have hraw := eLpNorm_le_of_ae_bound (p := (2 : ENNReal)) hDmeas (by
      filter_upwards with x
      rw [Real.norm_eq_abs]
      exact (hpoint x).trans (mul_le_mul_of_nonneg_left hL1 hKcoef))
    have hμone : μx Set.univ = 1 := by simp [μx, hQvol]
    simpa [hμone] using hraw
  have hres' : eLpNorm (fun x => fderiv ℝ (V I φ g) x e) 2 μx ≤
      ENNReal.ofReal (2 ^ d * Kφ) * eLpNorm g 2 μx := by
    have hμone : μx Set.univ = 1 := by simp [μx, hQvol]
    have htemp := hres
    have hmul : ENNReal.ofReal (2 ^ d * Kφ * (eLpNorm g 2 μx).toReal) =
        ENNReal.ofReal (2 ^ d * Kφ) * eLpNorm g 2 μx := by
      rw [ENNReal.ofReal_mul hKcoef, ENNReal.ofReal_toReal (hspace.eLpNorm_ne_top)]
    simpa [hmul] using htemp
  have hsupport : tsupport (fun x => fderiv ℝ (V I φ g) x e) ⊆ Q :=
    (tsupport_fderiv_apply_subset (𝕜 := ℝ) e).trans hVsupp
  have hglobalEq : eLpNorm (fun x => fderiv ℝ (V I φ g) x e) 2 volume =
      eLpNorm (fun x => fderiv ℝ (V I φ g) x e) 2 μx := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hQmeas.nullMeasurableSet]
    congr 1
    funext x
    by_cases hx : x ∈ Q
    · simp [hx]
    · have hx' : x ∉ tsupport (V I φ g) := fun h => hx (hVsupp h)
      simp [hx, fderiv_of_notMem_tsupport (𝕜 := ℝ) hx']
  calc
    eLpNorm (fun x => fderiv ℝ (V I φ g) x e) 2 volume =
        eLpNorm (fun x => fderiv ℝ (V I φ g) x e) 2 μx := hglobalEq
    _ ≤ ENNReal.ofReal (2 ^ d * Kφ) * eLpNorm g 2 μx := hres'
    _ ≤ ENNReal.ofReal (2 ^ d * Kφ) * eLpNorm g 2 volume := by
      exact mul_le_mul_of_nonneg_left
        (eLpNorm_mono_measure g (Measure.restrict_le_self)) (by positivity)

private theorem bcBogTruncatedAverage_split {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (hεhalf : ε < 1 / 2) (φ g : GKEK.Pos d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ bcBogTruncatedCube) (x : GKEK.Pos d) :
    bcBogTruncatedAverage (Set.Icc ε 1) φ g x =
      bcBogTruncatedAverage (Set.Icc ε (1 / 2)) φ g x +
        bcBogTruncatedAverage (Set.Icc (1 / 2) 1) φ g x := by
  classical
  let Q : Set (GKEK.Pos d) := bcBogTruncatedCube
  let J : Set ℝ := Set.Icc ε 1
  let K : Set (GKEK.Pos d) := tsupport g
  have hQmeas : MeasurableSet Q := by
    simpa [Q] using (show MeasurableSet (bcBogTruncatedCube (d := d)) from by
      let B : Set (Fin d → ℝ) := Set.pi Set.univ
        (fun _ : Fin d => Set.Ioo (-(1 / 2 : ℝ)) (1 / 2))
      have hMP : Measurable (fun x : GKEK.Pos d => x.ofLp) :=
        (PiLp.volume_preserving_ofLp (Fin d)).measurable
      have hB : MeasurableSet B :=
        MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ioo
      have heq : bcBogTruncatedCube (d := d) = (fun x : GKEK.Pos d => x.ofLp) ⁻¹' B := by
        ext x
        simp [B, bcBogTruncatedCube, abs_lt]
      rw [heq]
      exact hB.preimage hMP)
  have hKcompact : IsCompact K := hgc
  have hset (x : GKEK.Pos d) (t : ℝ) :
      ∫ y in Q, φ (y + t⁻¹ • (x-y)) * g y ∂volume =
      ∫ y in K, φ (y + t⁻¹ • (x-y)) * g y ∂volume := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hQmeas hgs
    intro y hy
    simp [image_eq_zero_of_notMem_tsupport hy.2]
  have hden : ∀ t : {t : ℝ // t ∈ J}, (t : ℝ) ≠ 0 := by
    intro t
    exact ne_of_gt (lt_of_lt_of_le hε t.2.1)
  have hinv : Continuous (fun t : {t : ℝ // t ∈ J} => (t : ℝ)⁻¹) :=
    Continuous.inv₀ continuous_subtype_val hden
  have hparam : Continuous (Function.uncurry fun t : {t : ℝ // t ∈ J} =>
      fun y : GKEK.Pos d => φ (y + (t : ℝ)⁻¹ • (x - y)) * g y) := by
    have hinv' : Continuous (fun p : {t : ℝ // t ∈ J} × GKEK.Pos d => (p.1 : ℝ)⁻¹) :=
      hinv.comp continuous_fst
    fun_prop
  have hinner : Continuous (fun t : {t : ℝ // t ∈ J} =>
      ∫ y in K, φ (y + (t : ℝ)⁻¹ • (x - y)) * g y ∂volume) :=
    continuous_parametric_integral_of_continuous hparam hKcompact
  let A : ℝ → ℝ := fun t =>
    (∫ y in Q, φ (y + t⁻¹ • (x-y)) * g y ∂volume) / t ^ d
  have hAcont : ContinuousOn A J := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun t : {t : ℝ // t ∈ J} =>
      (∫ y in Q, φ (y + (t : ℝ)⁻¹ • (x-y)) * g y ∂volume) / (t : ℝ) ^ d)
    have hinnerQ : Continuous (fun t : {t : ℝ // t ∈ J} =>
        ∫ y in Q, φ (y + (t : ℝ)⁻¹ • (x-y)) * g y ∂volume) :=
      hinner.congr fun t => (hset x t).symm
    exact hinnerQ.div (continuous_subtype_val.pow d) (fun t => pow_ne_zero _ (hden t))
  have hlowCont : ContinuousOn A (Set.Icc ε (1 / 2)) := by
    apply hAcont.mono
    intro t ht
    exact ⟨ht.1, le_trans ht.2 (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩
  have hhighCont : ContinuousOn A (Set.Icc (1 / 2) 1) := by
    apply hAcont.mono
    intro t ht
    exact ⟨le_trans (le_of_lt hεhalf) ht.1, ht.2⟩
  have hlowInt : IntervalIntegrable A volume ε (1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).2
      (hlowCont.integrableOn_compact isCompact_Icc)
  have hhighInt : IntervalIntegrable A volume (1 / 2) 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).2
      (hhighCont.integrableOn_compact isCompact_Icc)
  have hclosed (a b : ℝ) (hab : a ≤ b) :
      (∫ t in Set.Icc a b, A t ∂volume) = ∫ t in a..b, A t ∂volume := by
    rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hlowInt hhighInt
  change (∫ t in Set.Icc ε 1, A t ∂volume) =
    (∫ t in Set.Icc ε (1 / 2), A t ∂volume) +
      (∫ t in Set.Icc (1 / 2) 1, A t ∂volume)
  rw [hclosed ε 1 (by linarith), hclosed ε (1 / 2) (le_of_lt hεhalf),
    hclosed (1 / 2) 1 (by norm_num)]
  exact hsplit.symm

private theorem bcBogTruncatedAverage_smooth {d : ℕ} (hd : 0 < d)
    (ε : ℝ) (hε : 0 < ε) (hεhalf : ε < 1 / 2)
    (J : Set ℝ) (hJ : J ⊆ Set.Icc ε 1)
    (hJinterval : Set.OrdConnected J) (hJmeas : MeasurableSet J)
    (φ g : GKEK.Pos d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Metric.ball (0 : GKEK.Pos d) (1 / 2))
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ bcBogTruncatedCube) :
    ContDiff ℝ ∞ (bcBogTruncatedAverage J φ g) := by
  have hsource := bc_bog_smooth_truncations hd ε hε hεhalf J hJinterval hJmeas hJ
    φ φ g hφ hφc hφs hg hgc hφ hφc hφs hgs
  rcases hsource with ⟨_, hVsmooth, _, _, _⟩
  have hVsource : bcBogTruncatedAverage J φ g = fun x =>
      ∫ t in J, (∫ y in
        {z : GKEK.Pos d | ∀ i : Fin d, |z.ofLp i| < 1 / 2},
          φ (y + t⁻¹ • (x-y)) * g y ∂volume) / t ^ d ∂volume := by
    funext x
    simp [bcBogTruncatedAverage, bcBogTruncatedCube_eq_source]
  rw [hVsource]
  exact hVsmooth

private theorem bcBogTruncatedAverage_directional_bound {d : ℕ} (hd : 0 < d)
    (ε : ℝ) (hε : 0 < ε) (hεhalf : ε < 1 / 2)
    (φ g : GKEK.Pos d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Metric.ball (0 : GKEK.Pos d) (1 / 2))
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ bcBogTruncatedCube) (j : Fin d) :
    eLpNorm (fun x => fderiv ℝ (bcBogTruncatedAverage (Set.Icc ε 1) φ g) x
      (EuclideanSpace.single j 1)) 2 volume ≤
      ENNReal.ofReal (GKEK.Internal.Wells.bogovskiiDirectionalConstant j φ) *
        eLpNorm g 2 volume := by
  classical
  let L : ℝ := (∫ x, |φ x| ∂volume) +
    ∫ x, |fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single j 1)| ∂volume
  let S : ℝ := sSup (Set.range (fun x =>
    |fderiv ℝ φ x (EuclideanSpace.single j 1)|))
  have hshort := bc_bog_short_time_fourier_bound hd ε hε hεhalf j g φ
    hg hgc (by simpa [bcBogTruncatedCube] using hgs) hφ hφc hφs
  rcases hshort with ⟨_, hlow⟩
  have hVlow : bcBogTruncatedAverage (Set.Icc ε (1 / 2)) φ g = fun x =>
      ∫ t in Set.Icc ε (1 / 2), (∫ y in
        {z : GKEK.Pos d | ∀ i : Fin d, |z.ofLp i| < 1 / 2},
          φ (y + t⁻¹ • (x-y)) * g y ∂volume) / t ^ d ∂volume := by
    funext x
    simp [bcBogTruncatedAverage, bcBogTruncatedCube_eq_source]
  have hlow' : eLpNorm (fun x => fderiv ℝ
      (bcBogTruncatedAverage (Set.Icc ε (1 / 2)) φ g) x
      (EuclideanSpace.single j 1)) 2 volume ≤
        ENNReal.ofReal (2 ^ (((d : ℝ) - 1) / 2) * L) * eLpNorm g 2 volume := by
    rw [hVlow]
    simpa [L] using hlow
  have hhigh := bcBogTruncatedLargeParameter_bound hd ε hε hεhalf φ g
    hφ hφc hφs hg hgc hgs j
  have hlowSmooth := bcBogTruncatedAverage_smooth hd ε hε hεhalf
    (Set.Icc ε (1 / 2)) (by
      intro t ht
      exact ⟨ht.1, le_trans ht.2 (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩)
    ordConnected_Icc measurableSet_Icc φ g hφ hφc hφs hg hgc hgs
  have hhighSmooth := bcBogTruncatedAverage_smooth hd ε hε hεhalf
    (Set.Icc (1 / 2) 1) (by
      intro t ht
      exact ⟨le_trans (le_of_lt hεhalf) ht.1, ht.2⟩)
    ordConnected_Icc measurableSet_Icc φ g hφ hφc hφs hg hgc hgs
  have hsplit : bcBogTruncatedAverage (Set.Icc ε 1) φ g =
      bcBogTruncatedAverage (Set.Icc ε (1 / 2)) φ g +
        bcBogTruncatedAverage (Set.Icc (1 / 2) 1) φ g := by
    funext x
    exact bcBogTruncatedAverage_split ε hε hεhalf φ g hφ hg hgc hgs x
  have hderivSplit (x : GKEK.Pos d) :
      fderiv ℝ (bcBogTruncatedAverage (Set.Icc ε 1) φ g) x
          (EuclideanSpace.single j 1) =
        fderiv ℝ (bcBogTruncatedAverage (Set.Icc ε (1 / 2)) φ g) x
            (EuclideanSpace.single j 1) +
          fderiv ℝ (bcBogTruncatedAverage (Set.Icc (1 / 2) 1) φ g) x
            (EuclideanSpace.single j 1) := by
    rw [hsplit, fderiv_add
      (hlowSmooth.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)).differentiableAt
      (hhighSmooth.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)).differentiableAt]
    simp
  have htri : eLpNorm (fun x => fderiv ℝ
      (bcBogTruncatedAverage (Set.Icc ε 1) φ g) x (EuclideanSpace.single j 1)) 2 volume ≤
        eLpNorm (fun x => fderiv ℝ
          (bcBogTruncatedAverage (Set.Icc ε (1 / 2)) φ g) x
          (EuclideanSpace.single j 1)) 2 volume +
        eLpNorm (fun x => fderiv ℝ
          (bcBogTruncatedAverage (Set.Icc (1 / 2) 1) φ g) x
          (EuclideanSpace.single j 1)) 2 volume := by
    calc
      _ = eLpNorm (fun x =>
          fderiv ℝ (bcBogTruncatedAverage (Set.Icc ε (1 / 2)) φ g) x
              (EuclideanSpace.single j 1) +
            fderiv ℝ (bcBogTruncatedAverage (Set.Icc (1 / 2) 1) φ g) x
              (EuclideanSpace.single j 1)) 2 volume := by
        apply eLpNorm_congr_ae
        exact Filter.Eventually.of_forall hderivSplit
      _ ≤ _ := eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hLnonneg : 0 ≤ L := by
    dsimp [L]
    exact add_nonneg (integral_nonneg fun x => abs_nonneg _) 
      (integral_nonneg fun x => abs_nonneg _)
  have hSnonneg : 0 ≤ S := by
    dsimp [S]
    exact le_trans (abs_nonneg _) (bcBogTruncatedDirection_sup_bound φ hφ hφc j 0)
  have hcoeffLow : 0 ≤ 2 ^ (((d : ℝ) - 1) / 2) * L := by positivity
  have hcoeffHigh : 0 ≤ 2 ^ d * S := by positivity
  have hK : GKEK.Internal.Wells.bogovskiiDirectionalConstant j φ =
      2 ^ (((d : ℝ) - 1) / 2) * L + 2 ^ d * S := by
    simp [GKEK.Internal.Wells.bogovskiiDirectionalConstant, L, S]
  calc
    _ ≤ eLpNorm (fun x => fderiv ℝ
          (bcBogTruncatedAverage (Set.Icc ε (1 / 2)) φ g) x
          (EuclideanSpace.single j 1)) 2 volume +
        eLpNorm (fun x => fderiv ℝ
          (bcBogTruncatedAverage (Set.Icc (1 / 2) 1) φ g) x
          (EuclideanSpace.single j 1)) 2 volume := htri
    _ ≤ (ENNReal.ofReal (2 ^ (((d : ℝ) - 1) / 2) * L) +
          ENNReal.ofReal (2 ^ d * S)) * eLpNorm g 2 volume := by
      rw [add_mul]
      exact add_le_add hlow' hhigh
    _ = ENNReal.ofReal (GKEK.Internal.Wells.bogovskiiDirectionalConstant j φ) *
          eLpNorm g 2 volume := by
      rw [← ENNReal.ofReal_add hcoeffLow hcoeffHigh, hK]

private theorem bcBogTruncatedProfile_properties {d : ℕ}
    (theta : GKEK.Pos d → ℝ) (hθsmooth : ContDiff ℝ ∞ theta)
    (hθcompact : HasCompactSupport theta)
    (hθsupport : tsupport theta ⊆ Metric.ball (0 : GKEK.Pos d) 1)
    (hθunit : ∫ x, theta x ∂volume = 1) :
    ContDiff ℝ ∞ (GKEK.Internal.Wells.bogovskiiUnitProfile theta) ∧
    HasCompactSupport (GKEK.Internal.Wells.bogovskiiUnitProfile theta) ∧
    tsupport (GKEK.Internal.Wells.bogovskiiUnitProfile theta) ⊆
      Metric.ball (0 : GKEK.Pos d) (1 / 2) ∧
    ∫ x, GKEK.Internal.Wells.bogovskiiUnitProfile theta x ∂volume = 1 := by
  let e : GKEK.Pos d ≃ₜ GKEK.Pos d :=
    Homeomorph.smulOfNeZero (2 : ℝ) (by norm_num)
  have he_apply (x : GKEK.Pos d) : e x = (2 : ℝ) • x := rfl
  have he_smooth : ContDiff ℝ ∞ (fun x : GKEK.Pos d => (2 : ℝ) • x) := by
    fun_prop
  have hcomp_smooth : ContDiff ℝ ∞ (fun x : GKEK.Pos d => theta ((2 : ℝ) • x)) :=
    hθsmooth.comp he_smooth
  have hpsi_smooth : ContDiff ℝ ∞
      (GKEK.Internal.Wells.bogovskiiUnitProfile theta) := by
    change ContDiff ℝ ∞ (fun x => (2 : ℝ) ^ d * theta ((2 : ℝ) • x))
    exact contDiff_const.mul hcomp_smooth
  have hpsi_compact : HasCompactSupport
      (GKEK.Internal.Wells.bogovskiiUnitProfile theta) := by
    change HasCompactSupport (fun x => (2 : ℝ) ^ d * theta (e x))
    exact HasCompactSupport.mul_left (hθcompact.comp_homeomorph e)
  have hts_comp : tsupport (GKEK.Internal.Wells.bogovskiiUnitProfile theta) ⊆
      tsupport (fun x : GKEK.Pos d => theta ((2 : ℝ) • x)) := by
    apply tsupport_comp_subset (g := fun r : ℝ => (2 : ℝ) ^ d * r)
      (f := fun x => theta ((2 : ℝ) • x))
    simp
  have hts_eq : tsupport (fun x : GKEK.Pos d => theta ((2 : ℝ) • x)) =
      (fun x => (2 : ℝ) • x) ⁻¹' tsupport theta := by
    have hefun : (fun x : GKEK.Pos d => (2 : ℝ) • x) = e :=
      funext fun x => (he_apply x).symm
    rw [hefun]
    exact tsupport_comp_eq_preimage theta e
  have hpsi_support : tsupport (GKEK.Internal.Wells.bogovskiiUnitProfile theta) ⊆
      Metric.ball (0 : GKEK.Pos d) (1 / 2) := by
    intro x hx
    have hx' : (2 : ℝ) • x ∈ tsupport theta := by
      have hx'' := hts_eq ▸ hts_comp hx
      simpa using hx''
    have hball := hθsupport hx'
    rw [Metric.mem_ball, dist_eq_norm] at hball ⊢
    have hnorm : (2 : ℝ) * ‖x‖ < 2 * (1 / 2 : ℝ) := by
      simpa [norm_smul, Real.norm_eq_abs] using hball
    have hxnorm : ‖x‖ < 1 / 2 :=
      (mul_lt_mul_iff_of_pos_left (by norm_num : (0 : ℝ) < 2)).mp hnorm
    simpa [dist_eq_norm] using hxnorm
  have hscale : (∫ x, theta ((2 : ℝ) • x) ∂volume) =
      ((2 : ℝ) ^ d)⁻¹ * ∫ x, theta x ∂volume := by
    simpa [finrank_euclideanSpace, abs_of_pos (by norm_num : (0 : ℝ) < 2), smul_eq_mul] using
      (Measure.integral_comp_smul volume theta (2 : ℝ))
  have hpsi_unit :
      ∫ x, GKEK.Internal.Wells.bogovskiiUnitProfile theta x ∂volume = 1 := by
    change (∫ x, (2 : ℝ) ^ d * theta ((2 : ℝ) • x) ∂volume) = 1
    rw [integral_const_mul, hscale, hθunit]
    field_simp
  exact ⟨hpsi_smooth, hpsi_compact, hpsi_support, hpsi_unit⟩

private theorem bcBogTruncatedFrobenius_eLpNorm_sq {d : ℕ}
    (A : Fin d → Fin d → GKEK.Pos d → ℝ)
    (hA : ∀ k j, ContDiff ℝ ∞ (A k j)) :
    eLpNorm (fun x => Real.sqrt (∑ k : Fin d, ∑ j : Fin d, (A k j x) ^ 2))
        2 volume ^ 2 =
      ∑ k : Fin d, ∑ j : Fin d, eLpNorm (A k j) 2 volume ^ 2 := by
  classical
  let F : GKEK.Pos d → ℝ := fun x =>
    Real.sqrt (∑ k : Fin d, ∑ j : Fin d, (A k j x) ^ 2)
  have hrow (k : Fin d) : Continuous (fun x => ∑ j : Fin d, (A k j x) ^ 2) := by
    apply continuous_finsetSum Finset.univ
    intro j hj
    exact (hA k j).continuous.pow 2
  have hsum : Continuous (fun x => ∑ k : Fin d, ∑ j : Fin d, (A k j x) ^ 2) := by
    apply continuous_finsetSum Finset.univ
    intro k hk
    exact hrow k
  have hFcont : Continuous F := by
    exact Real.continuous_sqrt.comp hsum
  have hFpow : eLpNorm F 2 volume ^ 2 = ∫⁻ x, ‖F x‖ₑ ^ 2 ∂volume := by
    simpa using (eLpNorm_nnreal_pow_eq_lintegral (f := F) (p := (2 : NNReal))
      (by norm_num : (2 : NNReal) ≠ 0) hFcont.aestronglyMeasurable)
  have hApow (k j : Fin d) :
      eLpNorm (A k j) 2 volume ^ 2 = ∫⁻ x, ‖A k j x‖ₑ ^ 2 ∂volume := by
    simpa using (eLpNorm_nnreal_pow_eq_lintegral (f := A k j) (p := (2 : NNReal))
      (by norm_num : (2 : NNReal) ≠ 0) (hA k j).continuous.aestronglyMeasurable)
  have hpoint (x : GKEK.Pos d) : ‖F x‖ₑ ^ 2 =
      ∑ k : Fin d, ∑ j : Fin d, ‖A k j x‖ₑ ^ 2 := by
    have hsumNonneg : 0 ≤ ∑ k : Fin d, ∑ j : Fin d, (A k j x) ^ 2 :=
      Finset.sum_nonneg fun k hk => Finset.sum_nonneg fun j hj => sq_nonneg _
    calc
      ‖F x‖ₑ ^ 2 = ENNReal.ofReal ((Real.sqrt (∑ k : Fin d, ∑ j : Fin d,
          (A k j x) ^ 2)) ^ 2) := by
        rw [Real.eNorm_eq_ofReal (Real.sqrt_nonneg _), ENNReal.ofReal_pow
          (Real.sqrt_nonneg _) 2]
      _ = ENNReal.ofReal (∑ k : Fin d, ∑ j : Fin d, (A k j x) ^ 2) := by
        rw [Real.sq_sqrt hsumNonneg]
      _ = ∑ k : Fin d, ∑ j : Fin d, ENNReal.ofReal ((A k j x) ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun k hk =>
          Finset.sum_nonneg fun j hj => sq_nonneg _)]
        apply Finset.sum_congr rfl
        intro k hk
        rw [ENNReal.ofReal_sum_of_nonneg (fun j hj => sq_nonneg _)]
      _ = ∑ k : Fin d, ∑ j : Fin d, ‖A k j x‖ₑ ^ 2 := by
        apply Finset.sum_congr rfl
        intro k hk
        apply Finset.sum_congr rfl
        intro j hj
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
  have hEmeas (k j : Fin d) : Measurable (fun x => ‖A k j x‖ₑ ^ 2) := by
    exact (measurable_eNorm.comp (hA k j).continuous.measurable).pow_const 2
  have hrowMeas (k : Fin d) : Measurable (fun x => ∑ j : Fin d, ‖A k j x‖ₑ ^ 2) :=
    Finset.measurable_sum Finset.univ fun j hj => hEmeas k j
  have hsumInt :
      ∫⁻ x, ∑ k : Fin d, ∑ j : Fin d, ‖A k j x‖ₑ ^ 2 ∂volume =
        ∑ k : Fin d, ∑ j : Fin d, ∫⁻ x, ‖A k j x‖ₑ ^ 2 ∂volume := by
    calc
      _ = ∑ k : Fin d, ∫⁻ x, ∑ j : Fin d, ‖A k j x‖ₑ ^ 2 ∂volume := by
        simpa using (lintegral_finsetSum Finset.univ
          (f := fun k x => ∑ j : Fin d, ‖A k j x‖ₑ ^ 2)
          (fun k hk => hrowMeas k))
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k hk
        simpa using (lintegral_finsetSum Finset.univ
          (f := fun j x => ‖A k j x‖ₑ ^ 2)
          (fun j hj => hEmeas k j))
  calc
    eLpNorm F 2 volume ^ 2 = ∫⁻ x, ‖F x‖ₑ ^ 2 ∂volume := hFpow
    _ = ∫⁻ x, ∑ k : Fin d, ∑ j : Fin d, ‖A k j x‖ₑ ^ 2 ∂volume := by
      apply lintegral_congr_ae
      exact Filter.Eventually.of_forall hpoint
    _ = ∑ k : Fin d, ∑ j : Fin d, ∫⁻ x, ‖A k j x‖ₑ ^ 2 ∂volume := hsumInt
    _ = ∑ k : Fin d, ∑ j : Fin d, eLpNorm (A k j) 2 volume ^ 2 := by
      simp_rw [← hApow]

private theorem bcBogTruncated_mul_coord_eLpNorm_bound {d : ℕ}
    (f : GKEK.Pos d → ℝ) (hf : ContDiff ℝ ∞ f)
    (hfs : tsupport f ⊆ bcBogTruncatedCube) (k : Fin d) :
    eLpNorm (fun y => y k * f y) 2 volume ≤
      ENNReal.ofReal (1 / 2 : ℝ) * eLpNorm f 2 volume := by
  have hmul : ContDiff ℝ ∞ (fun y : GKEK.Pos d => y k * f y) := by
    fun_prop
  have hpoint (y : GKEK.Pos d) : |y k * f y| ≤ |(1 / 2 : ℝ) * f y| := by
    by_cases hy : y ∈ tsupport f
    · have hcoord : |y k| < 1 / 2 := hfs hy k
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact mul_le_mul_of_nonneg_right (le_of_lt hcoord) (abs_nonneg _)
    · have hfzero : f y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [hfzero]
  have hmon : eLpNorm (fun y => y k * f y) 2 volume ≤
      eLpNorm (fun y => (1 / 2 : ℝ) * |f y|) 2 volume := by
    apply eLpNorm_mono_ae_real hmul.continuous.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun y => by
      simpa [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] using hpoint y
  have hscaled : (fun y => (1 / 2 : ℝ) * |f y|) =
      (1 / 2 : ℝ) • (fun y => |f y|) := by
    funext y
    simp [smul_eq_mul]
  have habs : eLpNorm (fun y => |f y|) 2 volume = eLpNorm f 2 volume := by
    simpa only [Real.norm_eq_abs] using eLpNorm_norm f hf.continuous.aestronglyMeasurable
  calc
    _ ≤ eLpNorm (fun y => (1 / 2 : ℝ) * |f y|) 2 volume := hmon
    _ = ‖(1 / 2 : ℝ)‖ₑ * eLpNorm f 2 volume := by
      rw [hscaled, eLpNorm_const_smul, habs]
    _ = ENNReal.ofReal (1 / 2 : ℝ) * eLpNorm f 2 volume := by
      rw [Real.eNorm_eq_ofReal (by norm_num)]

private theorem bcBogTruncatedDirectionConstant_nonneg {d : ℕ}
    (φ : GKEK.Pos d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (j : Fin d) :
    0 ≤ GKEK.Internal.Wells.bogovskiiDirectionalConstant j φ := by
  have hS : 0 ≤ sSup (Set.range (fun x =>
      |fderiv ℝ φ x (EuclideanSpace.single j 1)|)) :=
    le_trans (abs_nonneg _) (bcBogTruncatedDirection_sup_bound φ hφ hφc j 0)
  unfold GKEK.Internal.Wells.bogovskiiDirectionalConstant
  apply add_nonneg
  · apply mul_nonneg
    · positivity
    · apply add_nonneg
      · exact integral_nonneg fun x => abs_nonneg _
      · exact integral_nonneg fun x => abs_nonneg _
  · exact mul_nonneg (by positivity) hS

private theorem bcBogTruncatedField_gradient_bound {d : ℕ} (hd : 0 < d)
    (ε : ℝ) (hε : 0 < ε) (hεhalf : ε < 1 / 2)
    (psi : GKEK.Pos d → ℝ) (hψ : ContDiff ℝ ∞ psi)
    (hψc : HasCompactSupport psi)
    (hψs : tsupport psi ⊆ Metric.ball (0 : GKEK.Pos d) (1 / 2))
    (f : GKEK.Pos d → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ bcBogTruncatedCube) :
    let Q₁ : Set (GKEK.Pos d) := bcBogTruncatedCube
    let Gε : GKEK.Pos d → GKEK.Pos d → GKEK.Pos d := fun x y =>
      if x = y then 0 else ∫ t in Set.Icc ε 1,
        (psi (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) • (t⁻¹ • (x-y)) ∂volume
    let uε : GKEK.Pos d → GKEK.Pos d := fun x =>
      ∫ y in Q₁, f y • Gε x y ∂volume
    eLpNorm (fun x => Real.sqrt (∑ k : Fin d, ∑ j : Fin d,
      (fderiv ℝ (fun z => uε z k) x (EuclideanSpace.single j 1)) ^ 2)) 2 volume ≤
        ENNReal.ofReal (GKEK.Internal.Wells.bogovskiiC2 psi) * eLpNorm f 2 volume := by
  classical
  dsimp only
  let Q₁ : Set (GKEK.Pos d) := bcBogTruncatedCube
  let V : Set ℝ → (GKEK.Pos d → ℝ) → (GKEK.Pos d → ℝ) → GKEK.Pos d → ℝ :=
    fun J phi g x => ∫ t in J,
      (∫ y in Q₁, phi (y + t⁻¹ • (x-y)) * g y ∂volume) / t ^ d ∂volume
  let Gε : GKEK.Pos d → GKEK.Pos d → GKEK.Pos d := fun x y =>
    if x = y then 0 else ∫ t in Set.Icc ε 1,
      (psi (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) • (t⁻¹ • (x-y)) ∂volume
  let uε : GKEK.Pos d → GKEK.Pos d := fun x =>
    ∫ y in Q₁, f y • Gε x y ∂volume
  have hsource := bc_bog_smooth_truncations hd ε hε hεhalf (Set.Icc ε 1)
    ordConnected_Icc measurableSet_Icc (by intro t ht; exact ht) psi psi f
    hψ hψc hψs hf hfc hψ hψc hψs hfs
  rcases hsource with ⟨_, _, _, _, hrest⟩
  let j0 : Fin d := ⟨0, by omega⟩
  rcases (hrest 0 j0).2 with ⟨hUsmooth, _, _, hcomponent⟩
  let phiK : Fin d → GKEK.Pos d → ℝ := fun k x => x k * psi x
  let gK : Fin d → GKEK.Pos d → ℝ := fun k y => y k * f y
  have hphiK_smooth (k : Fin d) : ContDiff ℝ ∞ (phiK k) := by
    dsimp [phiK]
    fun_prop
  have hphiK_compact (k : Fin d) : HasCompactSupport (phiK k) := by
    dsimp [phiK]
    exact hψc.mul_left
  have hphiK_support (k : Fin d) :
      tsupport (phiK k) ⊆ Metric.ball (0 : GKEK.Pos d) (1 / 2) := by
    dsimp [phiK]
    exact (tsupport_mul_subset_right).trans hψs
  have hgK_smooth (k : Fin d) : ContDiff ℝ ∞ (gK k) := by
    dsimp [gK]
    fun_prop
  have hgK_compact (k : Fin d) : HasCompactSupport (gK k) := by
    dsimp [gK]
    exact hfc.mul_left
  have hgK_support (k : Fin d) : tsupport (gK k) ⊆ Q₁ := by
    dsimp [gK, Q₁]
    exact (tsupport_mul_subset_right).trans hfs
  have hV1smooth (k : Fin d) :
      ContDiff ℝ ∞ (V (Set.Icc ε 1) (phiK k) f) :=
    bcBogTruncatedAverage_smooth hd ε hε hεhalf (Set.Icc ε 1) (by intro t ht; exact ht)
      ordConnected_Icc measurableSet_Icc (phiK k) f (hphiK_smooth k)
      (hphiK_compact k) (hphiK_support k) hf hfc hfs
  have hV2smooth (k : Fin d) :
      ContDiff ℝ ∞ (V (Set.Icc ε 1) psi (gK k)) :=
    bcBogTruncatedAverage_smooth hd ε hε hεhalf (Set.Icc ε 1) (by intro t ht; exact ht)
      ordConnected_Icc measurableSet_Icc psi (gK k) hψ hψc hψs
      (hgK_smooth k) (hgK_compact k) (hgK_support k)
  have hUcomponent (k : Fin d) :
      (fun x => uε x k) =
        fun x => V (Set.Icc ε 1) (phiK k) f x - V (Set.Icc ε 1) psi (gK k) x := by
    funext x
    simpa [uε, Gε, V, Q₁, phiK, gK, bcBogTruncatedCube_eq_source] using hcomponent x k
  have hUcoordSmooth (k : Fin d) : ContDiff ℝ ∞ (fun x => uε x k) := by
    apply (contDiff_piLp (2 : ℝ≥0∞)).1 hUsmooth
  let A : Fin d → Fin d → GKEK.Pos d → ℝ := fun k j x =>
    fderiv ℝ (fun z => uε z k) x (EuclideanSpace.single j 1)
  let B : Fin d → Fin d → ℝ := fun k j =>
    GKEK.Internal.Wells.bogovskiiDirectionalConstant j (phiK k) +
      (1 / 2 : ℝ) * GKEK.Internal.Wells.bogovskiiDirectionalConstant j psi
  have hA_smooth (k j : Fin d) : ContDiff ℝ ∞ (A k j) := by
    dsimp [A]
    exact bcBogTruncatedDirection_smooth (fun x => uε x k) (hUcoordSmooth k) j
  have hcomponent_deriv (x : GKEK.Pos d) (k j : Fin d) :
      A k j x = fderiv ℝ (V (Set.Icc ε 1) (phiK k) f) x
          (EuclideanSpace.single j 1) -
        fderiv ℝ (V (Set.Icc ε 1) psi (gK k)) x
          (EuclideanSpace.single j 1) := by
    dsimp [A]
    have hV1diff : DifferentiableAt ℝ (V (Set.Icc ε 1) (phiK k) f) x :=
      ((hV1smooth k).differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)).differentiableAt
    have hV2diff : DifferentiableAt ℝ (V (Set.Icc ε 1) psi (gK k)) x :=
      ((hV2smooth k).differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)).differentiableAt
    rw [hUcomponent k]
    exact congrArg (fun L : GKEK.Pos d →L[ℝ] ℝ => L (EuclideanSpace.single j 1))
      (fderiv_sub hV1diff hV2diff)
  have hBnonneg (k j : Fin d) : 0 ≤ B k j := by
    dsimp [B]
    exact add_nonneg
      (bcBogTruncatedDirectionConstant_nonneg (phiK k) (hphiK_smooth k)
        (hphiK_compact k) j)
      (mul_nonneg (by norm_num)
        (bcBogTruncatedDirectionConstant_nonneg psi hψ hψc j))
  have hbound (k j : Fin d) :
      eLpNorm (A k j) 2 volume ≤ ENNReal.ofReal (B k j) * eLpNorm f 2 volume := by
    have hfirst := bcBogTruncatedAverage_directional_bound hd ε hε hεhalf
      (phiK k) f (hphiK_smooth k) (hphiK_compact k) (hphiK_support k)
      hf hfc hfs j
    have hsecond := bcBogTruncatedAverage_directional_bound hd ε hε hεhalf
      psi (gK k) hψ hψc hψs (hgK_smooth k) (hgK_compact k) (hgK_support k) j
    have hmulnorm := bcBogTruncated_mul_coord_eLpNorm_bound f hf hfs k
    calc
      eLpNorm (A k j) 2 volume = eLpNorm (fun x =>
          fderiv ℝ (V (Set.Icc ε 1) (phiK k) f) x (EuclideanSpace.single j 1) -
            fderiv ℝ (V (Set.Icc ε 1) psi (gK k)) x (EuclideanSpace.single j 1)) 2 volume := by
        apply eLpNorm_congr_ae
        exact Filter.Eventually.of_forall fun x => hcomponent_deriv x k j
      _ ≤ eLpNorm (fun x => fderiv ℝ (V (Set.Icc ε 1) (phiK k) f) x
            (EuclideanSpace.single j 1)) 2 volume +
          eLpNorm (fun x => fderiv ℝ (V (Set.Icc ε 1) psi (gK k)) x
            (EuclideanSpace.single j 1)) 2 volume :=
          eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      _ ≤ ENNReal.ofReal (GKEK.Internal.Wells.bogovskiiDirectionalConstant j (phiK k)) *
            eLpNorm f 2 volume +
          ENNReal.ofReal (GKEK.Internal.Wells.bogovskiiDirectionalConstant j psi) *
            eLpNorm (gK k) 2 volume := add_le_add hfirst hsecond
      _ ≤ ENNReal.ofReal (GKEK.Internal.Wells.bogovskiiDirectionalConstant j (phiK k)) *
            eLpNorm f 2 volume +
          ENNReal.ofReal (GKEK.Internal.Wells.bogovskiiDirectionalConstant j psi) *
            (ENNReal.ofReal (1 / 2 : ℝ) * eLpNorm f 2 volume) := by
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hmulnorm (by positivity))
      _ = ENNReal.ofReal (B k j) * eLpNorm f 2 volume := by
          dsimp [B]
          rw [ENNReal.ofReal_add
            (bcBogTruncatedDirectionConstant_nonneg (phiK k) (hphiK_smooth k)
              (hphiK_compact k) j)
            (mul_nonneg (by norm_num)
              (bcBogTruncatedDirectionConstant_nonneg psi hψ hψc j))]
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          rw [add_mul]
          congr 1
          ac_rfl
  have hC2 : GKEK.Internal.Wells.bogovskiiC2 psi =
      Real.sqrt (∑ k : Fin d, ∑ j : Fin d, (B k j) ^ 2) := by
    unfold GKEK.Internal.Wells.bogovskiiC2
    congr 1
    simp only [B, phiK]
    rw [Finset.sum_comm]
  have hsumNonneg : 0 ≤ ∑ k : Fin d, ∑ j : Fin d, (B k j) ^ 2 :=
    Finset.sum_nonneg fun k hk => Finset.sum_nonneg fun j hj => sq_nonneg _
  have hcoeffSq : ∑ k : Fin d, ∑ j : Fin d,
      (ENNReal.ofReal (B k j) * eLpNorm f 2 volume) ^ 2 =
        (ENNReal.ofReal (GKEK.Internal.Wells.bogovskiiC2 psi) *
          eLpNorm f 2 volume) ^ 2 := by
    rw [hC2]
    let N : ℝ≥0∞ := eLpNorm f 2 volume
    calc
      _ = (ENNReal.ofReal (∑ k : Fin d, ∑ j : Fin d, (B k j) ^ 2)) *
            N ^ 2 := by
        calc
          _ = ∑ k : Fin d, ∑ j : Fin d,
                ENNReal.ofReal ((B k j) ^ 2) * N ^ 2 := by
            apply Finset.sum_congr rfl
            intro k hk
            apply Finset.sum_congr rfl
            intro j hj
            rw [mul_pow, ENNReal.ofReal_pow (hBnonneg k j) 2]
          _ = (∑ k : Fin d, ∑ j : Fin d, ENNReal.ofReal ((B k j) ^ 2)) *
                N ^ 2 := by
            calc
              _ = ∑ k : Fin d,
                    (∑ j : Fin d, ENNReal.ofReal ((B k j) ^ 2)) * N ^ 2 := by
                apply Finset.sum_congr rfl
                intro k hk
                exact (Finset.sum_mul Finset.univ
                  (fun j => ENNReal.ofReal ((B k j) ^ 2)) (N ^ 2)).symm
              _ = _ := (Finset.sum_mul Finset.univ
                (fun k => ∑ j : Fin d, ENNReal.ofReal ((B k j) ^ 2)) (N ^ 2)).symm
          _ = _ := by
            congr 1
            rw [ENNReal.ofReal_sum_of_nonneg (fun k hk =>
              Finset.sum_nonneg fun j hj => sq_nonneg _)]
            apply Finset.sum_congr rfl
            intro k hk
            rw [ENNReal.ofReal_sum_of_nonneg (fun j hj => sq_nonneg _)]
      _ = _ := by
        rw [mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2,
          Real.sq_sqrt hsumNonneg]
  have hsqbound :
      eLpNorm (fun x => Real.sqrt (∑ k : Fin d, ∑ j : Fin d, (A k j x) ^ 2))
          2 volume ^ 2 ≤
        (ENNReal.ofReal (GKEK.Internal.Wells.bogovskiiC2 psi) *
          eLpNorm f 2 volume) ^ 2 := by
    rw [bcBogTruncatedFrobenius_eLpNorm_sq A hA_smooth]
    calc
      _ ≤ ∑ k : Fin d, ∑ j : Fin d,
          (ENNReal.ofReal (B k j) * eLpNorm f 2 volume) ^ 2 := by
        apply Finset.sum_le_sum
        intro k hk
        apply Finset.sum_le_sum
        intro j hj
        exact ENNReal.pow_le_pow_left (hbound k j)
      _ = _ := hcoeffSq
  have hresult := (ENNReal.pow_le_pow_left_iff
    (by norm_num : 2 ≠ 0)).mp hsqbound
  simpa [A, uε, Gε] using hresult

/-- Proves the truncated gradient step in the proof of the Bogovskii right inverse on a cube. The
auxiliary directional estimate is combined with the component decomposition of the truncated field
and the fixed profile constants. -/
theorem bc_bog_truncated_gradient {d : ℕ} (hd : 0 < d)
    (theta : GKEK.Pos d → ℝ) (hθ_smooth : ContDiff ℝ ∞ theta)
    (hθ_compact : HasCompactSupport theta)
    (hθ_support : tsupport theta ⊆ Metric.ball (0 : GKEK.Pos d) 1)
    (hθ_unit : ∫ x, theta x ∂volume = 1)
    (f : GKEK.Pos d → ℝ) (hf_smooth : ContDiff ℝ ∞ f)
    (hf_compact : HasCompactSupport f)
    (hf_support : tsupport f ⊆
      {x : GKEK.Pos d | ∀ i : Fin d, |x i| < 1 / 2})
    (hmean : ∫ x in
      {x : GKEK.Pos d | ∀ i : Fin d, |x i| < 1 / 2}, f x ∂volume = 0)
    (ε : ℝ) (hε : 0 < ε) (hε_half : ε < 1 / 2) :
    let Q₁ : Set (GKEK.Pos d) :=
      {x | ∀ i : Fin d, |x i| < 1 / 2}
    let psi := GKEK.Internal.Wells.bogovskiiUnitProfile theta
    let V : Set ℝ → (GKEK.Pos d → ℝ) → (GKEK.Pos d → ℝ) →
        GKEK.Pos d → ℝ := fun J phi g x =>
      ∫ t in J, (∫ y in Q₁, phi (y + t⁻¹ • (x-y)) * g y ∂volume) /
        t ^ d ∂volume
    let K := GKEK.Internal.Wells.bogovskiiDirectionalConstant (d := d)
    let C2 := GKEK.Internal.Wells.bogovskiiC2 psi
    let Gε : GKEK.Pos d → GKEK.Pos d → GKEK.Pos d := fun x y =>
      if x = y then 0 else ∫ t in Set.Icc ε 1,
        (psi (y + t⁻¹ • (x-y)) * t ^ (-(d : ℝ))) •
          (t⁻¹ • (x-y)) ∂volume
    let uε : GKEK.Pos d → GKEK.Pos d := fun x =>
      ∫ y in Q₁, f y • Gε x y ∂volume
    (∀ (phi g : GKEK.Pos d → ℝ), ContDiff ℝ ∞ phi →
      HasCompactSupport phi →
      tsupport phi ⊆ Metric.ball (0 : GKEK.Pos d) (1 / 2) →
      ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Q₁ →
      ∀ j : Fin d,
        eLpNorm (fun x => fderiv ℝ (fun z => V (Set.Icc ε 1) phi g z) x
          (EuclideanSpace.single j 1)) 2 volume ≤
          ENNReal.ofReal (K j phi) * eLpNorm g 2 volume) ∧
    eLpNorm (fun x => Real.sqrt (∑ k : Fin d, ∑ j : Fin d,
      (fderiv ℝ (fun z => uε z k) x (EuclideanSpace.single j 1)) ^ 2))
        2 volume ≤ ENNReal.ofReal C2 * eLpNorm f 2 volume := by
  classical
  have _hmean_source := hmean
  dsimp only
  have hprofile := bcBogTruncatedProfile_properties theta hθ_smooth
    hθ_compact hθ_support hθ_unit
  rcases hprofile with ⟨hψ_smooth, hψ_compact, hψ_support, _⟩
  have hfs : tsupport f ⊆ bcBogTruncatedCube := by
    simpa [bcBogTruncatedCube] using hf_support
  constructor
  · intro phi g hφ_smooth hφ_compact hφ_support hg_smooth hg_compact hg_support j
    change eLpNorm (fun x => fderiv ℝ
      (bcBogTruncatedAverage (Set.Icc ε 1) phi g) x
        (EuclideanSpace.single j 1)) 2 volume ≤
      ENNReal.ofReal (GKEK.Internal.Wells.bogovskiiDirectionalConstant j phi) *
        eLpNorm g 2 volume
    exact bcBogTruncatedAverage_directional_bound hd ε hε hε_half phi g
      hφ_smooth hφ_compact hφ_support hg_smooth hg_compact hg_support j
  · simpa [bcBogTruncatedCube] using
      bcBogTruncatedField_gradient_bound hd ε hε hε_half
        (GKEK.Internal.Wells.bogovskiiUnitProfile theta) hψ_smooth hψ_compact
        hψ_support f hf_smooth hf_compact hfs

end GKEK.Internal.Wells
