/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs
public import GeometricKineticEK.Helper.Diffusive.CgLemConvexScaling
public import GeometricKineticEK.Helper.Cusp.ShEqGibbsEquivalence
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! # Normalized transverse Gibbs tail -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace GKEK.Internal.Cusp

private theorem cuspPhysicalTail_gaussian_integrable {N : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : EuclideanSpace ℝ (Fin N) => Real.exp (-b * ‖v‖ ^ 2)) := by
  apply Integrable.of_integral_ne_zero
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  simp only [finrank_euclideanSpace_fin]
  exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _).ne'

private theorem cuspPhysicalTail_gaussian_mass {N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    (∫ v : EuclideanSpace ℝ (Fin N),
      Real.exp (-‖v‖ ^ 2 / (4 * ε)) ∂volume) =
      (4 * Real.pi * ε) ^ ((N : ℝ) / 2) := by
  have hb : 0 < (1 / (4 * ε) : ℝ) := by positivity
  rw [show (fun v : EuclideanSpace ℝ (Fin N) => Real.exp (-‖v‖ ^ 2 / (4 * ε))) =
    (fun v => Real.exp (-(1 / (4 * ε)) * ‖v‖ ^ 2)) by
      funext v
      congr 1
      ring,
    GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  simp only [finrank_euclideanSpace_fin]
  rw [show Real.pi / (1 / (4 * ε)) = 4 * Real.pi * ε by
    field_simp [ne_of_gt hε]]

private theorem cuspPhysicalTail_closureBounds {N : ℕ} (S : CuspGibbsSetup N)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ closure (cuspGibbsWell S)) :
    y ∈ S.Y₀ ∧ S.G y ∈ Icc 0 S.rstar := by
  have hy₀ : y ∈ S.Y₀ := S.compactSublevel_subset hy
  have hopen : IsOpen (S.Y₀ ∩ {y | S.rstar < S.G y}) := by
    exact (S.G_convex.continuousOn S.Y₀_open).isOpen_inter_preimage
      S.Y₀_open isOpen_Ioi
  have hclosed : IsClosed {y | y ∉ S.Y₀ ∨ S.G y ≤ S.rstar} := by
    have hset : {y | y ∉ S.Y₀ ∨ S.G y ≤ S.rstar} =
        (S.Y₀ ∩ {y | S.rstar < S.G y})ᶜ := by
      ext x
      simp
    rw [hset]
    exact isClosed_compl_iff.mpr hopen
  have hbound := closure_minimal
    (show cuspGibbsWell S ⊆ {y | y ∉ S.Y₀ ∨ S.G y ≤ S.rstar} from by
      intro x hx
      change x ∈ S.Y₀ ∧ S.G x < S.rstar at hx
      simp [hx.1, le_of_lt hx.2]) hclosed hy
  rcases hbound with hnot | hle
  · exact (hnot hy₀).elim
  · exact ⟨hy₀, S.G_nonneg y hy₀, hle⟩

/-- Equation (sh:eq:physical-tail). The normalized transverse Gibbs mass above energy `T ε` has a
uniform exponential tail. -/
theorem cuspPhysicalTailBound {N : ℕ} (S : CuspGibbsSetup N) :
    ∃ C ε₀, 0 < C ∧ 0 < ε₀ ∧
      ∀ ε ∈ Ioo 0 ε₀, ∀ T, 0 ≤ T →
        cuspTransverseTail S ε T ≤ C * Real.exp (-T / 2) := by
  classical
  let K : Set (EuclideanSpace ℝ (Fin N)) := cuspGibbsWell S
  obtain ⟨c, εb, hc, hεb, hmass, hratio⟩ := cuspGibbsEquivalence S
  have hnear := Metric.tendsto_nhds.mp hratio (1 / 2 : ℝ) (by norm_num)
  obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnear
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
  let ε₀ : ℝ := min εb (r / 2)
  let C : ℝ := 2 * Real.rpow 2 ((N : ℝ) / 2) * (16 / 7 : ℝ) ^ N
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min hεb (by positivity)
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, ε₀, hC, hε₀, ?_⟩
  intro ε hε T hT
  have hεb' : ε < εb := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hεr : ε < r := by
    have : ε < r / 2 := lt_of_lt_of_le hε.2 (min_le_right _ _)
    linarith
  have hratioDist : dist (cuspGibbsIntegral S S.W ε / cuspGibbsIntegral S S.G ε) 1 < 1 / 2 :=
    hVsub ⟨hball (by
    change dist ε 0 < r
    simpa [Real.dist_eq, abs_of_pos hε.1] using hεr), hε.1⟩
  have hratioε : |cuspGibbsIntegral S S.W ε / cuspGibbsIntegral S S.G ε - 1| < 1 / 2 := by
    simpa only [Real.dist_eq] using hratioDist
  have hratioε' : 1 / 2 < cuspGibbsIntegral S S.W ε / cuspGibbsIntegral S S.G ε := by
    have := (abs_lt.mp hratioε).1
    linarith
  have hGpos : 0 < cuspGibbsIntegral S S.G ε := by
    have hmassε := hmass ε ⟨hε.1, hεb'⟩
    have hpow : 0 < ε ^ N := pow_pos hε.1 N
    exact lt_of_lt_of_le (mul_pos hc hpow) hmassε
  have hWpos : 0 < cuspGibbsIntegral S S.W ε := by
    have hmul := (lt_div_iff₀ hGpos).mp hratioε'
    nlinarith
  have hGleW : cuspGibbsIntegral S S.G ε ≤ 2 * cuspGibbsIntegral S S.W ε := by
    have hmul := (lt_div_iff₀ hGpos).mp hratioε'
    nlinarith
  have hKopen : IsOpen K := by
    change IsOpen (S.Y₀ ∩ S.G ⁻¹' Iio S.rstar)
    exact (S.G_convex.continuousOn S.Y₀_open).isOpen_inter_preimage
      S.Y₀_open isOpen_Iio
  have hKconvex : Convex ℝ K := by
    change Convex ℝ {y ∈ S.Y₀ | S.G y < S.rstar}
    exact S.G_convex.convex_lt S.rstar
  have hKzero : (0 : EuclideanSpace ℝ (Fin N)) ∈ K := by
    change (0 : EuclideanSpace ℝ (Fin N)) ∈ S.Y₀ ∧ S.G 0 < S.rstar
    exact ⟨S.zero_mem_Y₀, by rw [S.G_zero]; exact S.rstar_pos⟩
  have hGconvex : ConvexOn ℝ K S.G := by
    refine ⟨hKconvex, ?_⟩
    intro x hx y hy a b ha hb hab
    exact S.G_convex.2 hx.1 hy.1 ha hb hab
  have hGnonneg : ∀ y ∈ K, 0 ≤ S.G y := fun y hy => S.G_nonneg y hy.1
  have hscale := GKEK.Internal.Diffusive.convexScaling K hKopen hKconvex hKzero
    S.G hGconvex hGnonneg S.G_zero ε hε.1 hGpos
  have hscale716 := hscale.1 (7 / 16 : ℝ) (by norm_num) (by norm_num)
  have hscaleExp (y : EuclideanSpace ℝ (Fin N)) :
      -(7 / 16 : ℝ) * S.G y / ε = -7 * S.G y / (16 * ε) := by
    field_simp [ne_of_gt hε.1]
  have hscaled :
      (∫ y in K, Real.exp (-7 * S.G y / (16 * ε)) ∂volume) ≤
        (16 / 7 : ℝ) ^ N * cuspGibbsIntegral S S.G ε := by
    have hinv : (7 / 16 : ℝ)⁻¹ = 16 / 7 := by norm_num
    simpa only [hinv, cuspGibbsIntegral, K, neg_one_mul, hscaleExp] using hscale716.2
  let F : EuclideanSpace ℝ (Fin N) → ℝ := fun y => Real.exp (-7 * S.G y / (16 * ε))
  let Gv : EuclideanSpace ℝ (Fin N) → ℝ := fun v => Real.exp (-‖v‖ ^ 2 / (4 * ε))
  let Fext : EuclideanSpace ℝ (Fin N) → ℝ := K.indicator F
  let A : ℝ := Real.exp (-T / 2)
  have hFintOn : IntegrableOn F K volume := by
    apply Integrable.of_integral_ne_zero
    have hpos : 0 < ∫ y in K, F y ∂volume := by
      have hscaleLower : cuspGibbsIntegral S S.G ε ≤ ∫ y in K, F y ∂volume := by
        simpa only [cuspGibbsIntegral, K, one_mul, neg_one_mul, hscaleExp] using hscale716.1
      exact lt_of_lt_of_le hGpos hscaleLower
    exact ne_of_gt hpos
  have hFextInt : Integrable Fext volume := hFintOn.integrable_indicator hKopen.measurableSet
  have hGvInt : Integrable Gv volume := by
    have h := cuspPhysicalTail_gaussian_integrable (N := N) (b := 1 / (4 * ε))
      (div_pos one_pos (mul_pos (by norm_num) hε.1))
    convert h using 1
    ext v
    simp only [Gv]
    congr 1
    field_simp [ne_of_gt hε.1]
  have hproductInt : Integrable (fun z : EuclideanSpace ℝ (Fin N) ×
      EuclideanSpace ℝ (Fin N) => Fext z.1 * Gv z.2) (volume.prod volume) :=
    hFextInt.mul_prod hGvInt
  have hApos : 0 < A := Real.exp_pos _
  have hmajorInt : Integrable (fun z : EuclideanSpace ℝ (Fin N) ×
      EuclideanSpace ℝ (Fin N) => A * (Fext z.1 * Gv z.2)) (volume.prod volume) :=
    hproductInt.const_mul A
  let tail : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :=
    {z | z.1 ∈ K ∧ T * ε ≤ cuspTransverseEnergy S.W z.1 z.2}
  have hpoint : ∀ z ∈ tail,
      Real.exp (-cuspTransverseEnergy S.W z.1 z.2 / ε) ≤
        A * (Fext z.1 * Gv z.2) := by
    intro z hz
    have hGbound : 7 * S.G z.1 / 8 ≤ S.W z.1 := by
      have hyclose : z.1 ∈ closure K := subset_closure hz.1
      obtain ⟨hy₀, hG⟩ := cuspPhysicalTail_closureBounds S hyclose
      have hGnonneg' := S.G_nonneg z.1 hy₀
      have hmod := S.W_modulus z.1 hyclose
      have hω := S.omega_eighth (S.G z.1) hG
      have hlow := (abs_le.mp hmod).1
      linarith
    have hQ : T * ε ≤ cuspTransverseEnergy S.W z.1 z.2 := hz.2
    have henergyArg :
        -cuspTransverseEnergy S.W z.1 z.2 / ε ≤
          -T / 2 - cuspTransverseEnergy S.W z.1 z.2 / (2 * ε) := by
      have hdiv : T / 2 ≤ cuspTransverseEnergy S.W z.1 z.2 / (2 * ε) := by
        rw [show T / 2 = T * ε / (2 * ε) by field_simp [ne_of_gt hε.1]]
        exact (div_le_div_iff_of_pos_right (mul_pos (by norm_num) hε.1)).2 hQ
      have hQdiv : cuspTransverseEnergy S.W z.1 z.2 / ε =
          2 * (cuspTransverseEnergy S.W z.1 z.2 / (2 * ε)) := by
        field_simp [ne_of_gt hε.1]
      have hnegQdiv : -cuspTransverseEnergy S.W z.1 z.2 / ε =
          -2 * (cuspTransverseEnergy S.W z.1 z.2 / (2 * ε)) := by
        rw [neg_div, hQdiv]
        ring
      calc
        _ = -2 * (cuspTransverseEnergy S.W z.1 z.2 / (2 * ε)) := hnegQdiv
        _ ≤ -T / 2 - cuspTransverseEnergy S.W z.1 z.2 / (2 * ε) := by nlinarith
    have hWdiv : 7 * S.G z.1 / (16 * ε) ≤ S.W z.1 / (2 * ε) := by
      have hnum : 7 * S.G z.1 ≤ 8 * S.W z.1 := by nlinarith
      calc
        7 * S.G z.1 / (16 * ε) ≤ (8 * S.W z.1) / (16 * ε) :=
          (div_le_div_iff_of_pos_right (mul_pos (by norm_num) hε.1)).2 hnum
        _ = S.W z.1 / (2 * ε) := by
          field_simp [ne_of_gt hε.1]
          ring
    have harg :
        -cuspTransverseEnergy S.W z.1 z.2 / ε ≤
          -T / 2 - 7 * S.G z.1 / (16 * ε) - ‖z.2‖ ^ 2 / (4 * ε) := by
      have henergyHalf :
          cuspTransverseEnergy S.W z.1 z.2 / (2 * ε) =
            S.W z.1 / (2 * ε) + ‖z.2‖ ^ 2 / (4 * ε) := by
        dsimp [cuspTransverseEnergy]
        field_simp [ne_of_gt hε.1]
        ring
      rw [henergyHalf] at henergyArg
      calc
        _ ≤ -T / 2 - (S.W z.1 / (2 * ε) + ‖z.2‖ ^ 2 / (4 * ε)) := henergyArg
        _ ≤ _ := by linarith [hWdiv]
    calc
      Real.exp (-cuspTransverseEnergy S.W z.1 z.2 / ε) ≤
          Real.exp (-T / 2 - 7 * S.G z.1 / (16 * ε) - ‖z.2‖ ^ 2 / (4 * ε)) :=
        Real.exp_le_exp.mpr harg
      _ = A * (Fext z.1 * Gv z.2) := by
        simp only [Fext, Set.indicator_of_mem hz.1, F, Gv, A]
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
  have htailMajorOn : IntegrableOn
      (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) =>
        A * (Fext z.1 * Gv z.2)) tail (volume.prod volume) :=
    hmajorInt.integrableOn.mono_set (subset_univ tail)
  have htailProduct :
      (∫ z in tail, Real.exp (-cuspTransverseEnergy S.W z.1 z.2 / ε)
          ∂(volume.prod volume)) ≤
        A * ((∫ y in K, F y ∂volume) * (4 * Real.pi * ε) ^ ((N : ℝ) / 2)) := by
    calc
      _ ≤ ∫ z in tail, A * (Fext z.1 * Gv z.2) ∂(volume.prod volume) :=
        setIntegral_mono_of_nonneg (fun z hz => Real.exp_nonneg _) hpoint htailMajorOn
      _ ≤ ∫ z, A * (Fext z.1 * Gv z.2) ∂(volume.prod volume) :=
        setIntegral_le_integral hmajorInt (ae_of_all _ fun z => by
          simp only [Fext, Set.indicator]
          split_ifs <;> positivity)
      _ = A * ((∫ y, Fext y ∂volume) * ∫ v, Gv v ∂volume) := by
        rw [integral_const_mul, integral_prod_mul]
      _ = A * ((∫ y in K, F y ∂volume) * (4 * Real.pi * ε) ^ ((N : ℝ) / 2)) := by
        rw [integral_indicator hKopen.measurableSet, cuspPhysicalTail_gaussian_mass hε.1]
  have hscaled' : ∫ y in K, F y ∂volume ≤
      (16 / 7 : ℝ) ^ N * cuspGibbsIntegral S S.G ε := by
    simpa [F] using hscaled
  have hpartpos : 0 < cuspTransversePartition S ε := by
    dsimp [cuspTransversePartition]
    exact mul_pos (Real.rpow_pos_of_pos (by positivity [hε.1]) _) hWpos
  have hnum :
      (∫ z in tail, Real.exp (-cuspTransverseEnergy S.W z.1 z.2 / ε) ∂volume) ≤
        C * Real.exp (-T / 2) * cuspTransversePartition S ε := by
    rw [Measure.volume_eq_prod]
    have hpow :
        (4 * Real.pi * ε) ^ ((N : ℝ) / 2) =
          Real.rpow 2 ((N : ℝ) / 2) * (2 * Real.pi * ε) ^ ((N : ℝ) / 2) := by
      calc
        _ = (2 * (2 * Real.pi * ε)) ^ ((N : ℝ) / 2) :=
          congrArg (fun x : ℝ => x ^ ((N : ℝ) / 2)) (by ring)
        _ = _ := Real.mul_rpow (by norm_num) (by positivity [hε.1])
    have hprodBound :
        A * ((∫ y in K, F y ∂volume) * (4 * Real.pi * ε) ^ ((N : ℝ) / 2)) ≤
          C * Real.exp (-T / 2) * cuspTransversePartition S ε := by
      rw [hpow]
      have hcoef : 0 ≤ Real.rpow 2 ((N : ℝ) / 2) * (2 * Real.pi * ε) ^ ((N : ℝ) / 2) := by
        exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (le_of_lt
          (Real.rpow_pos_of_pos (by positivity [hε.1]) _))
      have hmasscoef : 0 ≤ Real.exp (-T / 2) *
          (Real.rpow 2 ((N : ℝ) / 2) * (2 * Real.pi * ε) ^ ((N : ℝ) / 2)) := by
        exact mul_nonneg (Real.exp_nonneg _) hcoef
      calc
        _ = (Real.exp (-T / 2) *
              (Real.rpow 2 ((N : ℝ) / 2) * (2 * Real.pi * ε) ^ ((N : ℝ) / 2))) *
              (∫ y in K, F y ∂volume) := by ring
        _ ≤ (Real.exp (-T / 2) *
              (Real.rpow 2 ((N : ℝ) / 2) * (2 * Real.pi * ε) ^ ((N : ℝ) / 2))) *
              ((16 / 7 : ℝ) ^ N * cuspGibbsIntegral S S.G ε) :=
          mul_le_mul_of_nonneg_left hscaled' hmasscoef
        _ ≤ (Real.exp (-T / 2) *
              (Real.rpow 2 ((N : ℝ) / 2) * (2 * Real.pi * ε) ^ ((N : ℝ) / 2))) *
              ((16 / 7 : ℝ) ^ N * (2 * cuspGibbsIntegral S S.W ε)) := by
          apply mul_le_mul_of_nonneg_left _ hmasscoef
          exact mul_le_mul_of_nonneg_left hGleW (by positivity)
        _ = C * Real.exp (-T / 2) * cuspTransversePartition S ε := by
          dsimp [C, cuspTransversePartition]
          ring
    exact (le_trans htailProduct hprodBound)
  have htailFinal : cuspTransverseTail S ε T ≤ C * Real.exp (-T / 2) := by
    rw [cuspTransverseTail]
    exact (div_le_iff₀ hpartpos).2 hnum
  exact htailFinal

end GKEK.Internal.Cusp
