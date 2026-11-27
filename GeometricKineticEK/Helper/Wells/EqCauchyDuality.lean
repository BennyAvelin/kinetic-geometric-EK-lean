/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemDuality
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! # Whole-space forward--adjoint Cauchy duality -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

set_option linter.style.haveILetI false

namespace GKEK.Internal.Wells

private theorem cauchyDualityWellsGibbsLeVolume {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hU0 : ∀ q, 0 ≤ U q) : GKEK.gibbs U ε ≤ volume := by
  rw [GKEK.gibbs]
  calc
    volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤
        volume.withDensity 1 := by
      apply withDensity_mono
      filter_upwards with x
      have hham : 0 ≤ GKEK.ham U x := by
        rw [GKEK.ham]
        exact add_nonneg (hU0 x.q) (by positivity)
      have hexp : Real.exp (-GKEK.ham U x / ε) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hham) hε.le
      calc
        ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)) ≤ ENNReal.ofReal 1 :=
          ENNReal.ofReal_le_ofReal hexp
        _ = 1 := by norm_num
    _ = volume := withDensity_one

private theorem cauchyDualityWellsPhaseGaussianIntegrable {d : ℕ} {b : ℝ}
    (hb : 0 < b) :
    Integrable (fun x : GKEK.Phase d => Real.exp (-b * ‖x‖ ^ 2)) := by
  apply Integrable.of_integral_ne_zero
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _).ne'

private theorem cauchyDualityWellsHamContinuous {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U) :
    Continuous (GKEK.ham U) := by
  have hU : Continuous U := hLip.continuous
  have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).1)
    fun_prop
  have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).2)
    fun_prop
  unfold GKEK.ham
  fun_prop

private theorem cauchyDualityWellsGibbsDensityIntegrable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U)
    (hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U) :
    Integrable (fun x : GKEK.Phase d => GKEK.gibbsDensity U ε x) := by
  rcases hConf with ⟨c, C, hc, hC, hboundU⟩
  let a : ℝ := min c (1 / 2)
  have ha : 0 < a := by
    dsimp [a]
    exact lt_min hc (by norm_num)
  have hhamLower (x : GKEK.Phase d) :
      a * ‖x‖ ^ 2 - C ≤ GKEK.ham U x := by
    have hnorm : ‖x‖ ^ 2 = ‖x.q‖ ^ 2 + ‖x.p‖ ^ 2 := by
      simpa [GKEK.Phase.q, GKEK.Phase.p] using
        (WithLp.prod_norm_sq_eq_of_L2 x)
    rw [hnorm]
    dsimp [GKEK.ham, a]
    nlinarith [hboundU x.q,
      mul_nonneg (sub_nonneg.mpr (min_le_left c (1 / 2))) (sq_nonneg ‖x.q‖),
      mul_nonneg (sub_nonneg.mpr (min_le_right c (1 / 2))) (sq_nonneg ‖x.p‖)]
  have hgaussian :
      Integrable (fun x : GKEK.Phase d => Real.exp (-(a / ε) * ‖x‖ ^ 2)) :=
    cauchyDualityWellsPhaseGaussianIntegrable (div_pos ha hε)
  have hmajor : Integrable (fun x : GKEK.Phase d =>
      Real.exp (C / ε) * Real.exp (-(a / ε) * ‖x‖ ^ 2)) :=
    hgaussian.const_mul (Real.exp (C / ε))
  have hdensity : AEStronglyMeasurable
      (fun x : GKEK.Phase d => GKEK.gibbsDensity U ε x) := by
    have hcont : Continuous
        (fun x : GKEK.Phase d => GKEK.gibbsDensity U ε x) := by
      unfold GKEK.gibbsDensity
      exact Real.continuous_exp.comp
        ((cauchyDualityWellsHamContinuous U hLip).neg.div_const ε)
    exact hcont.aestronglyMeasurable
  refine hmajor.mono' hdensity (ae_of_all _ fun x => ?_)
  change |Real.exp (-GKEK.ham U x / ε)| ≤ _
  rw [abs_of_nonneg (Real.exp_nonneg _)]
  have hquot := div_le_div_of_nonneg_right (hhamLower x) (le_of_lt hε)
  have hexp : -GKEK.ham U x / ε ≤ C / ε + (-(a / ε)) * ‖x‖ ^ 2 := by
    calc
      -GKEK.ham U x / ε = -(GKEK.ham U x / ε) := by ring
      _ ≤ -((a * ‖x‖ ^ 2 - C) / ε) := neg_le_neg hquot
      _ = C / ε + (-(a / ε)) * ‖x‖ ^ 2 := by ring
  calc
    Real.exp (-GKEK.ham U x / ε) ≤
        Real.exp (C / ε + (-(a / ε)) * ‖x‖ ^ 2) := Real.exp_le_exp.mpr hexp
    _ = Real.exp (C / ε) * Real.exp (-(a / ε) * ‖x‖ ^ 2) := by rw [Real.exp_add]

private theorem cauchyDualityWellsGibbsMassFinite {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U)
    (hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U) :
    GKEK.gibbsTotalMass U ε < ⊤ := by
  have hmassEq : GKEK.gibbsTotalMass U ε =
      ∫⁻ x : GKEK.Phase d, ENNReal.ofReal (GKEK.gibbsDensity U ε x) := by
    simp [GKEK.gibbsTotalMass, GKEK.gibbs, GKEK.gibbsDensity]
  rw [hmassEq]
  exact (cauchyDualityWellsGibbsDensityIntegrable U ε hε hLip hConf).lintegral_lt_top

private theorem cauchyDualityWellsSourcePartsIntegrable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (_hγ : 0 < γ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U)
    (f fStar : GKEK.Phase d → ℝ) (g gStar : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (u v : ℝ → GKEK.Phase d → ℝ)
    (t : ℝ) (_ht : 0 < t)
    (hu : GKEK.IsKineticCauchySolution .forward U γ ε t
      f g κ u)
    (hv : GKEK.IsKineticCauchySolution .adjoint U γ ε t
      fStar gStar κ v) :
    Integrable (fun z : ℝ × GKEK.Phase d => g z * v (t-z.1) z.2)
        ((volume.restrict (Ioo (0 : ℝ) t)).prod (GKEK.gibbs U ε)) ∧
      Integrable (fun z : ℝ × GKEK.Phase d => u z.1 z.2 * gStar (t-z.1,z.2))
        ((volume.restrict (Ioo (0 : ℝ) t)).prod (GKEK.gibbs U ε)) := by
  classical
  let μ₀ : Measure (ℝ × GKEK.Phase d) :=
    (volume.restrict (Ioo (0 : ℝ) t)).prod (GKEK.gibbs U ε)
  letI wellsCauchyDualityTimeFinite : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) t)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top
  have hmass := cauchyDualityWellsGibbsMassFinite U ε hε hLip hConf
  letI wellsCauchyDualityGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) := by
    refine ⟨?_⟩
    simpa [GKEK.gibbsTotalMass] using hmass
  letI wellsCauchyDualityGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  letI wellsCauchyDualityProductFinite : IsFiniteMeasure μ₀ := by
    infer_instance
  have hprodIcc : (volume.restrict (Icc (0 : ℝ) t)).prod volume =
      volume.restrict (Icc (0 : ℝ) t ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    have h := Measure.prod_restrict (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (GKEK.Phase d))) (Icc (0 : ℝ) t) Set.univ
    simpa only [Measure.restrict_univ,
      ← Measure.volume_eq_prod ℝ (GKEK.Phase d)] using h
  have hprodIoo : (volume.restrict (Ioo (0 : ℝ) t)).prod volume =
      volume.restrict (Ioo (0 : ℝ) t ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    have h := Measure.prod_restrict (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (GKEK.Phase d))) (Ioo (0 : ℝ) t) Set.univ
    simpa only [Measure.restrict_univ,
      ← Measure.volume_eq_prod ℝ (GKEK.Phase d)] using h
  have htimeIcc : volume.restrict (Ioo (0 : ℝ) t) ≤ volume.restrict (Icc 0 t) :=
    Measure.restrict_mono_set (μ := volume) (by
      rintro τ ⟨hτ, hτt⟩
      exact ⟨le_of_lt hτ, hτt.le⟩)
  have hGibbsLe := cauchyDualityWellsGibbsLeVolume U ε hε hU0
  have huMem : MemLp (Function.uncurry u) ⊤ μ₀ := by
    have hbase : MemLp (Function.uncurry u) ⊤
        ((volume.restrict (Icc (0 : ℝ) t)).prod volume) := by
      have h := hu.bounded
      change MemLp (Function.uncurry u) ⊤
        (volume.restrict (Icc (0 : ℝ) t ×ˢ (Set.univ : Set (GKEK.Phase d)))) at h
      simpa only [← hprodIcc] using h
    exact hbase.mono_measure (Measure.prod_mono htimeIcc hGibbsLe)
  have hvMem : MemLp (Function.uncurry v) ⊤ μ₀ := by
    have hbase : MemLp (Function.uncurry v) ⊤
        ((volume.restrict (Icc (0 : ℝ) t)).prod volume) := by
      have h := hv.bounded
      change MemLp (Function.uncurry v) ⊤
        (volume.restrict (Icc (0 : ℝ) t ×ˢ (Set.univ : Set (GKEK.Phase d)))) at h
      simpa only [← hprodIcc] using h
    exact hbase.mono_measure (Measure.prod_mono htimeIcc hGibbsLe)
  have hgMem : MemLp g ⊤ μ₀ := by
    have hbase : MemLp g ⊤ ((volume.restrict (Ioo (0 : ℝ) t)).prod volume) := by
      have h := hu.data.2.2.1
      change MemLp g ⊤
        (volume.restrict (Ioo (0 : ℝ) t ×ˢ (Set.univ : Set (GKEK.Phase d)))) at h
      simpa only [← hprodIoo] using h
    simpa only [μ₀] using hbase.mono_measure (Measure.prod_mono le_rfl hGibbsLe)
  have hgStarMem : MemLp gStar ⊤ μ₀ := by
    have hbase : MemLp gStar ⊤ ((volume.restrict (Ioo (0 : ℝ) t)).prod volume) := by
      have h := hv.data.2.2.1
      change MemLp gStar ⊤
        (volume.restrict (Ioo (0 : ℝ) t ×ˢ (Set.univ : Set (GKEK.Phase d)))) at h
      simpa only [← hprodIoo] using h
    simpa only [μ₀] using hbase.mono_measure (Measure.prod_mono le_rfl hGibbsLe)
  have hreflect : MeasurePreserving (fun z : ℝ × GKEK.Phase d => (t-z.1,z.2)) μ₀ μ₀ := by
    change MeasurePreserving (Prod.map (fun τ : ℝ => t-τ) id) μ₀ μ₀
    simpa [μ₀, sub_zero] using
      MeasurePreserving.prod (GKEK.Internal.Cauchy.dualityCutoffTimeReflection 0 t)
        (MeasurePreserving.id (GKEK.gibbs U ε))
  have hvReflect : MemLp (fun z : ℝ × GKEK.Phase d => v (t-z.1) z.2) ⊤ μ₀ := by
    have h := hvMem.comp_measurePreserving hreflect
    simpa only [Function.comp_def, Function.uncurry] using h
  have hgStarReflect : MemLp (fun z : ℝ × GKEK.Phase d => gStar (t-z.1,z.2)) ⊤ μ₀ := by
    have h := hgStarMem.comp_measurePreserving hreflect
    simpa only [Function.comp_def] using h
  have hfirst : MemLp (fun z : ℝ × GKEK.Phase d => g z * v (t-z.1) z.2) ⊤ μ₀ :=
    MemLp.mul hgMem hvReflect
  have hsecond : MemLp (fun z : ℝ × GKEK.Phase d => u z.1 z.2 * gStar (t-z.1,z.2)) ⊤ μ₀ :=
    MemLp.mul huMem hgStarReflect
  constructor
  · exact memLp_one_iff_integrable.mp (hfirst.mono_exponent (by norm_num))
  · exact memLp_one_iff_integrable.mp (hsecond.mono_exponent (by norm_num))

/-- The whole-space forward--adjoint convolution identity, equation (eq:cauchy-duality). -/
theorem cauchy_duality {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (κ : GKEK.Phase d → ℝ) (f : GKEK.Phase d → ℝ)
    (g : ℝ × GKEK.Phase d → ℝ) (fstar : GKEK.Phase d → ℝ)
    (gstar : ℝ × GKEK.Phase d → ℝ)
    (u v : ℝ → GKEK.Phase d → ℝ)
    (hu : kineticCauchySolution .forward U hU_lip hU_nonneg hU_confined
      γ hγ ε hε f g κ u)
    (hv : kineticCauchySolution .adjoint U hU_lip hU_nonneg hU_confined
      γ hγ ε hε fstar gstar κ v)
    (t : ℝ) (ht : 0 < t) :
    (∫ x, u t x * fstar x ∂GKEK.gibbs U ε) +
        ∫ τ in Ioo (0 : ℝ) t, ∫ x, u τ x * gstar (t - τ, x)
          ∂GKEK.gibbs U ε ∂volume =
      (∫ x, f x * v t x ∂GKEK.gibbs U ε) +
        ∫ τ in Ioo (0 : ℝ) t, ∫ x, g (τ, x) * v (t - τ) x
          ∂GKEK.gibbs U ε ∂volume := by
  have hconf : GKEK.Internal.Cauchy.QuadraticallyConfined U := hU_confined
  letI wellsCauchyDualityMainGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  have huT : GKEK.IsKineticCauchySolution .forward U γ ε t f g κ u := by
    exact hu.2.2.2.2.2.2.2 t ht
  have hvT : GKEK.IsKineticCauchySolution .adjoint U γ ε t fstar gstar κ v := by
    exact hv.2.2.2.2.2.2.2 t ht
  have hdual := GKEK.Internal.Cauchy.cauchyDuality hd U γ ε t hγ hε ht
    hU_lip hU_nonneg hconf f fstar g gstar κ u v huT hvT t ht le_rfl
  have hparts := cauchyDualityWellsSourcePartsIntegrable U γ ε hγ hε
    hU_lip hU_nonneg hconf f fstar g gstar κ u v t ht huT hvT
  let μ₀ : Measure (ℝ × GKEK.Phase d) :=
    (volume.restrict (Ioo (0 : ℝ) t)).prod (GKEK.gibbs U ε)
  have hsource :
      (∫ τ in Ioo (0 : ℝ) t, ∫ x,
        (g (τ,x) * v (t-τ) x - u τ x * gstar (t-τ,x))
          ∂GKEK.gibbs U ε ∂volume) =
      (∫ τ in Ioo (0 : ℝ) t, ∫ x, g (τ,x) * v (t-τ) x
          ∂GKEK.gibbs U ε ∂volume) -
        ∫ τ in Ioo (0 : ℝ) t, ∫ x, u τ x * gstar (t-τ,x)
          ∂GKEK.gibbs U ε ∂volume := by
    let first : ℝ × GKEK.Phase d → ℝ := fun z => g z * v (t-z.1) z.2
    let second : ℝ × GKEK.Phase d → ℝ := fun z => u z.1 z.2 * gstar (t-z.1,z.2)
    let source : ℝ × GKEK.Phase d → ℝ := first - second
    have hsourceInt : Integrable source μ₀ := by
      have hfirst : Integrable first μ₀ := by
        change Integrable (fun z : ℝ × GKEK.Phase d => g z * v (t-z.1) z.2) μ₀
        simpa [μ₀] using hparts.1
      have hsecond : Integrable second μ₀ := by
        change Integrable (fun z : ℝ × GKEK.Phase d =>
          u z.1 z.2 * gstar (t-z.1,z.2)) μ₀
        simpa [μ₀] using hparts.2
      exact hfirst.sub hsecond
    have hfirst : Integrable first μ₀ := by
      change Integrable (fun z : ℝ × GKEK.Phase d => g z * v (t-z.1) z.2) μ₀
      simpa [μ₀] using hparts.1
    have hsecond : Integrable second μ₀ := by
      change Integrable (fun z : ℝ × GKEK.Phase d =>
        u z.1 z.2 * gstar (t-z.1,z.2)) μ₀
      simpa [μ₀] using hparts.2
    have hfubini : (∫ z, source z ∂μ₀) =
        ∫ τ in Ioo (0 : ℝ) t, ∫ x,
          (g (τ,x) * v (t-τ) x - u τ x * gstar (t-τ,x))
            ∂GKEK.gibbs U ε ∂volume := by
      have h := integral_integral
        (f := fun τ : ℝ => fun x : GKEK.Phase d => source (τ,x)) hsourceInt
      simpa [μ₀, source, first, second, Function.uncurry, Pi.sub_apply] using h.symm
    have hfirstFubini : (∫ z, first z ∂μ₀) =
        ∫ τ in Ioo (0 : ℝ) t, ∫ x, g (τ,x) * v (t-τ) x
          ∂GKEK.gibbs U ε ∂volume := by
      have h := integral_integral
        (f := fun τ : ℝ => fun x : GKEK.Phase d => first (τ,x)) hfirst
      simpa [μ₀, first, Function.uncurry] using h.symm
    have hsecondFubini : (∫ z, second z ∂μ₀) =
        ∫ τ in Ioo (0 : ℝ) t, ∫ x, u τ x * gstar (t-τ,x)
          ∂GKEK.gibbs U ε ∂volume := by
      have h := integral_integral
        (f := fun τ : ℝ => fun x : GKEK.Phase d => second (τ,x)) hsecond
      simpa [μ₀, second, Function.uncurry] using h.symm
    calc
      _ = ∫ z, source z ∂μ₀ := hfubini.symm
      _ = (∫ z, first z ∂μ₀) - ∫ z, second z ∂μ₀ := by
        simpa only [source, Pi.sub_apply] using integral_sub hfirst hsecond
      _ = _ := by rw [hfirstFubini, hsecondFubini]
  rw [hsource] at hdual
  linarith

end GKEK.Internal.Wells
