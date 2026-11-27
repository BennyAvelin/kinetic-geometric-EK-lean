/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.ShThmCapacityGibbsMean
public import GeometricKineticEK.Helper.Cusp.ShLemCurrentHalfGaussian

/-! # Flux through the saddle plane

The plane flux step in the proof of Theorem (sh:thm:capacity). The oriented flux of the selected
current `j_ε` through the saddle patch `{q₁ = 0, G(q') < r_*}` equals `ε e^{-H_*/ε} Ẑ_{⊥,ε}` times
`∫₀^∞ P e^{-P²/2} (M₋ - M₊) dP`, where `M_±` are the normalized transverse Gibbs means of the Wells
selector at `p₁ = ±√ε P`; by the gibbs mean step in the proof of Theorem (sh:thm:capacity)
(`M₊ → 0`, `M₋ → 1`), the range `[0, 1]` of the selector and dominated convergence with majorant
`P e^{-P²/2}`, the normalized flux tends to `1`.

The proof has three parts.

* A generic Fubini and Gaussian computation (`cuspPlaneFluxGeneric`): split the longitudinal
  momentum by sign, rescale `p₁ = ±√ε P` and use the exact Gaussian weight.
* The bridge from the Hausdorff-measure flux through the patch to a Lebesgue integral over the
  transverse well, via the isometric plane embedding and the rigid change of momentum variables.
* The dominated convergence step `cuspPlaneFluxDominated`.

Parts of the Gaussian bookkeeping are copied from the private helpers of
`GeometricKineticEK.Helper.Cusp.ShThmCapacityGibbsMean` (same project), since those are private.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology

namespace GKEK.Internal.Cusp

section Generic

variable {N : ℕ}

/-- The Gaussian factor `exp (-|v|²/(2ε))` on `ℝ^N` is integrable with integral `(2πε)^(N/2)`
(copied from the private `cuspGibbsMeanGauss` of the gibbs mean step in the proof of Theorem
(sh:thm:capacity)). -/
private theorem cuspPlaneFluxGaussFull {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun v : EuclideanSpace ℝ (Fin N) => Real.exp (-(‖v‖ ^ 2 / 2) / ε)) ∧
    ∫ v : EuclideanSpace ℝ (Fin N), Real.exp (-(‖v‖ ^ 2 / 2) / ε) =
      (2 * Real.pi * ε) ^ ((N : ℝ) / 2) := by
  have hb : 0 < 1 / (2 * ε) := by positivity
  have key : ∀ v : EuclideanSpace ℝ (Fin N),
      Real.exp (-(‖v‖ ^ 2 / 2) / ε) = Real.exp (-(1 / (2 * ε)) * ‖v‖ ^ 2) := by
    intro v
    congr 1
    field_simp
  have hint := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin N)) hb
  have hval : ∫ v : EuclideanSpace ℝ (Fin N), Real.exp (-(‖v‖ ^ 2 / 2) / ε) =
      (2 * Real.pi * ε) ^ ((N : ℝ) / 2) := by
    simp_rw [key]
    rw [hint, finrank_euclideanSpace_fin]
    congr 1
    field_simp
  refine ⟨?_, hval⟩
  refine Integrable.of_integral_ne_zero ?_
  rw [hval]
  positivity

private theorem cuspPlaneFluxGauss {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun v : EuclideanSpace ℝ (Fin N) => Real.exp (-(‖v‖ ^ 2 / 2) / ε)) :=
  (cuspPlaneFluxGaussFull hε).1

/-- The weight `a exp (-a²/(2ε))` is integrable on the line. -/
private theorem cuspPlaneFluxWeight {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun a : ℝ => a * Real.exp (-(a ^ 2 / 2) / ε)) := by
  have hb : 0 < 1 / (2 * ε) := by positivity
  have key : ∀ a : ℝ, a * Real.exp (-(a ^ 2 / 2) / ε) = a * Real.exp (-(1 / (2 * ε)) * a ^ 2) := by
    intro a
    congr 2
    field_simp
  simpa only [key] using integrable_mul_exp_neg_mul_sq hb

/-- The plane-flux integrand `Φ(y,a,b) e^{-(W y+|b|²/2)/ε} · a e^{-a²/(2ε)}` on
`ℝ^N × ℝ × ℝ^N`. -/
private def cuspPlaneFluxIntegrand (ε : ℝ) (W : EuclideanSpace ℝ (Fin N) → ℝ)
    (Φ : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (a : ℝ) (b : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Φ y a b * Real.exp (-(W y + ‖b‖ ^ 2 / 2) / ε) * (a * Real.exp (-(a ^ 2 / 2) / ε))

private theorem cuspPlaneFluxExpSplit (ε : ℝ) (x y : ℝ) :
    Real.exp (-(x + y) / ε) = Real.exp (-x / ε) * Real.exp (-y / ε) := by
  rw [← Real.exp_add]
  congr 1
  ring

private theorem cuspPlaneFluxIntegrand_norm_le {ε : ℝ}
    (W : EuclideanSpace ℝ (Fin N) → ℝ)
    (Φ : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (hΦ : ∀ y a b, 0 ≤ Φ y a b ∧ Φ y a b ≤ 1) (y : EuclideanSpace ℝ (Fin N)) (a : ℝ)
    (b : EuclideanSpace ℝ (Fin N)) :
    ‖cuspPlaneFluxIntegrand ε W Φ y a b‖ ≤
      Real.exp (-W y / ε) *
        (‖a * Real.exp (-(a ^ 2 / 2) / ε)‖ * Real.exp (-(‖b‖ ^ 2 / 2) / ε)) := by
  unfold cuspPlaneFluxIntegrand
  rw [cuspPlaneFluxExpSplit, norm_mul, norm_mul, Real.norm_eq_abs (Φ y a b),
    abs_of_nonneg (hΦ y a b).1, Real.norm_eq_abs (Real.exp _ * Real.exp _),
    abs_of_nonneg (by positivity)]
  have h1 := (hΦ y a b).2
  have h0 := (hΦ y a b).1
  have hpos : 0 ≤ Real.exp (-W y / ε) * Real.exp (-(‖b‖ ^ 2 / 2) / ε) *
      ‖a * Real.exp (-(a ^ 2 / 2) / ε)‖ := by positivity
  nlinarith

private theorem cuspPlaneFluxIntegrable {ε : ℝ} (hε : 0 < ε)
    (Y : Set (EuclideanSpace ℝ (Fin N))) (W : EuclideanSpace ℝ (Fin N) → ℝ)
    (hW : Continuous W) (hint : IntegrableOn (fun y => Real.exp (-W y / ε)) Y)
    (Φ : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (hΦc : Continuous (fun x : EuclideanSpace ℝ (Fin N) × ℝ × EuclideanSpace ℝ (Fin N) =>
      Φ x.1 x.2.1 x.2.2))
    (hΦ : ∀ y a b, 0 ≤ Φ y a b ∧ Φ y a b ≤ 1) :
    Integrable (fun x : EuclideanSpace ℝ (Fin N) × ℝ × EuclideanSpace ℝ (Fin N) =>
      cuspPlaneFluxIntegrand ε W Φ x.1 x.2.1 x.2.2)
      ((volume.restrict Y).prod ((volume : Measure ℝ).prod
        (volume : Measure (EuclideanSpace ℝ (Fin N))))) := by
  have hbound : Integrable (fun x : EuclideanSpace ℝ (Fin N) × ℝ × EuclideanSpace ℝ (Fin N) =>
      Real.exp (-W x.1 / ε) *
        (‖x.2.1 * Real.exp (-(x.2.1 ^ 2 / 2) / ε)‖ * Real.exp (-(‖x.2.2‖ ^ 2 / 2) / ε)))
      ((volume.restrict Y).prod ((volume : Measure ℝ).prod
        (volume : Measure (EuclideanSpace ℝ (Fin N))))) :=
    Integrable.mul_prod hint
      (Integrable.mul_prod (cuspPlaneFluxWeight hε).norm (cuspPlaneFluxGauss hε))
  refine Integrable.mono' hbound ?_ (Filter.Eventually.of_forall fun x =>
    cuspPlaneFluxIntegrand_norm_le W Φ hΦ x.1 x.2.1 x.2.2)
  unfold cuspPlaneFluxIntegrand
  refine Continuous.aestronglyMeasurable ?_
  have h2 : Continuous (fun x : EuclideanSpace ℝ (Fin N) × ℝ × EuclideanSpace ℝ (Fin N) =>
      Real.exp (-(W x.1 + ‖x.2.2‖ ^ 2 / 2) / ε)) := by fun_prop
  have h3 : Continuous (fun x : EuclideanSpace ℝ (Fin N) × ℝ × EuclideanSpace ℝ (Fin N) =>
      x.2.1 * Real.exp (-(x.2.1 ^ 2 / 2) / ε)) := by fun_prop
  exact (hΦc.mul h2).mul h3

/-- For fixed `a`, the Gibbs-weighted slice `Φ(·,a,·) e^{-(W+|b|²/2)/ε}` is integrable on `Y × ℝ^N`
and its iterated integral over `Y` and then `ℝ^N` is the integral over `Y ×ˢ univ`. -/
private theorem cuspPlaneFluxSlice {ε : ℝ} (hε : 0 < ε)
    (Y : Set (EuclideanSpace ℝ (Fin N))) (W : EuclideanSpace ℝ (Fin N) → ℝ)
    (hW : Continuous W) (hint : IntegrableOn (fun y => Real.exp (-W y / ε)) Y)
    (Φ : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (hΦc : Continuous (fun x : EuclideanSpace ℝ (Fin N) × ℝ × EuclideanSpace ℝ (Fin N) =>
      Φ x.1 x.2.1 x.2.2))
    (hΦ : ∀ y a b, 0 ≤ Φ y a b ∧ Φ y a b ≤ 1) (a : ℝ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) =>
      Φ z.1 a z.2 * Real.exp (-(W z.1 + ‖z.2‖ ^ 2 / 2) / ε))
      ((volume.restrict Y).prod (volume : Measure (EuclideanSpace ℝ (Fin N)))) := by
  have hbound : Integrable (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) =>
      Real.exp (-W z.1 / ε) * Real.exp (-(‖z.2‖ ^ 2 / 2) / ε))
      ((volume.restrict Y).prod (volume : Measure (EuclideanSpace ℝ (Fin N)))) :=
    Integrable.mul_prod hint (cuspPlaneFluxGauss hε)
  refine Integrable.mono' hbound ?_ (Filter.Eventually.of_forall fun z => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) =>
        Φ z.1 a z.2) :=
      hΦc.comp (by fun_prop : Continuous (fun z : EuclideanSpace ℝ (Fin N) ×
        EuclideanSpace ℝ (Fin N) => (z.1, a, z.2)))
    have h2 : Continuous (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) =>
        Real.exp (-(W z.1 + ‖z.2‖ ^ 2 / 2) / ε)) := by fun_prop
    exact h1.mul h2
  · rw [cuspPlaneFluxExpSplit, norm_mul, Real.norm_eq_abs (Φ z.1 a z.2),
      abs_of_nonneg (hΦ _ _ _).1, Real.norm_eq_abs (Real.exp _ * Real.exp _),
      abs_of_nonneg (by positivity)]
    have h1 := (hΦ z.1 a z.2).2
    have hpos : 0 ≤ Real.exp (-W z.1 / ε) * Real.exp (-(‖z.2‖ ^ 2 / 2) / ε) := by positivity
    nlinarith

/-- Fubini on `Y × ℝ × ℝ^N`: exchange the integrations over `Y` and over the longitudinal
variable `a`. -/
private theorem cuspPlaneFluxSwap {ε : ℝ} (hε : 0 < ε)
    (Y : Set (EuclideanSpace ℝ (Fin N))) (W : EuclideanSpace ℝ (Fin N) → ℝ)
    (hW : Continuous W) (hint : IntegrableOn (fun y => Real.exp (-W y / ε)) Y)
    (Φ : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (hΦc : Continuous (fun x : EuclideanSpace ℝ (Fin N) × ℝ × EuclideanSpace ℝ (Fin N) =>
      Φ x.1 x.2.1 x.2.2))
    (hΦ : ∀ y a b, 0 ≤ Φ y a b ∧ Φ y a b ≤ 1) :
    ∫ y in Y, ∫ w : ℝ × EuclideanSpace ℝ (Fin N), cuspPlaneFluxIntegrand ε W Φ y w.1 w.2 =
      ∫ a : ℝ, a * Real.exp (-(a ^ 2 / 2) / ε) *
        ∫ z in Y ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))),
          Φ z.1 a z.2 * Real.exp (-(W z.1 + ‖z.2‖ ^ 2 / 2) / ε) := by
  have hI := cuspPlaneFluxIntegrable hε Y W hW hint Φ hΦc hΦ
  -- Step 1: split the inner integral over `ℝ × ℝ^N`.
  have h1 : ∫ y in Y, ∫ w : ℝ × EuclideanSpace ℝ (Fin N),
      cuspPlaneFluxIntegrand ε W Φ y w.1 w.2 =
      ∫ y in Y, ∫ a : ℝ, ∫ b : EuclideanSpace ℝ (Fin N), cuspPlaneFluxIntegrand ε W Φ y a b := by
    refine integral_congr_ae (hI.prod_right_ae.mono fun y hy => ?_)
    have hy' : Integrable (fun w : ℝ × EuclideanSpace ℝ (Fin N) =>
        cuspPlaneFluxIntegrand ε W Φ y w.1 w.2) (volume.prod volume) := hy
    simp only
    rw [Measure.volume_eq_prod, integral_prod _ hy']
  -- Step 2: exchange the integrals over `y` and `a`.
  have hI' : Integrable (fun x : (EuclideanSpace ℝ (Fin N) × ℝ) × EuclideanSpace ℝ (Fin N) =>
      cuspPlaneFluxIntegrand ε W Φ x.1.1 x.1.2 x.2)
      (((volume.restrict Y).prod (volume : Measure ℝ)).prod
        (volume : Measure (EuclideanSpace ℝ (Fin N)))) := by
    have hmp := measurePreserving_prodAssoc (volume.restrict Y) (volume : Measure ℝ)
      (volume : Measure (EuclideanSpace ℝ (Fin N)))
    exact hmp.integrable_comp_of_integrable hI
  have hg : Integrable (fun p : EuclideanSpace ℝ (Fin N) × ℝ =>
      ∫ b : EuclideanSpace ℝ (Fin N), cuspPlaneFluxIntegrand ε W Φ p.1 p.2 b)
      ((volume.restrict Y).prod (volume : Measure ℝ)) := hI'.integral_prod_left
  have h2 := integral_integral_swap (μ := volume.restrict Y) (ν := (volume : Measure ℝ))
    (f := fun y a => ∫ b : EuclideanSpace ℝ (Fin N), cuspPlaneFluxIntegrand ε W Φ y a b) hg
  rw [h1, h2]
  -- Step 3: identify the slices.
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  have hslice := cuspPlaneFluxSlice hε Y W hW hint Φ hΦc hΦ a
  have h3 : ∫ y in Y, ∫ b : EuclideanSpace ℝ (Fin N), cuspPlaneFluxIntegrand ε W Φ y a b =
      ∫ z in Y ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))),
        Φ z.1 a z.2 * Real.exp (-(W z.1 + ‖z.2‖ ^ 2 / 2) / ε) *
          (a * Real.exp (-(a ^ 2 / 2) / ε)) := by
    have hprod : (volume.restrict Y).prod (volume : Measure (EuclideanSpace ℝ (Fin N))) =
        (volume : Measure (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))).restrict
          (Y ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N)))) := by
      rw [Measure.volume_eq_prod, ← Measure.restrict_univ (μ := (volume : Measure
        (EuclideanSpace ℝ (Fin N)))), Measure.prod_restrict]
      simp [Measure.restrict_univ]
    rw [← hprod]
    exact (integral_prod (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) =>
      cuspPlaneFluxIntegrand ε W Φ z.1 a z.2) (hslice.mul_const _)).symm
  simp only at h3 ⊢
  rw [h3, integral_mul_const, mul_comm]

/-- The weight `P e^{-P²/2}` is integrable on the half line. -/
private theorem cuspPlaneFluxHalfWeight : IntegrableOn (fun P : ℝ => P * Real.exp (-P ^ 2 / 2))
    (Ioi (0 : ℝ)) := by
  have h := (integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).integrableOn
    (s := Ioi (0 : ℝ))
  refine h.congr_fun (fun P _ => ?_) measurableSet_Ioi
  simp only
  congr 2
  ring

/-- A bounded continuous factor keeps the half-line weight integrable. -/
private theorem cuspPlaneFluxHalfIntegrable (F : ℝ → ℝ) (hFc : Continuous F) (M c : ℝ)
    (hFM : ∀ a, |F a| ≤ M) :
    IntegrableOn (fun P : ℝ => P * Real.exp (-P ^ 2 / 2) * F (c * P)) (Ioi (0 : ℝ)) := by
  refine Integrable.mono' (cuspPlaneFluxHalfWeight.norm.mul_const M) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    have : Continuous (fun P : ℝ => P * Real.exp (-P ^ 2 / 2) * F (c * P)) := by
      have := hFc
      fun_prop
    exact this.continuousOn
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun P _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (by simpa using hFM (c * P)) (norm_nonneg _)

/-- Half-line splitting of the longitudinal integral and the thermal scaling `a = ±√ε P`. -/
private theorem cuspPlaneFluxHalfLines {ε : ℝ} (hε : 0 < ε) (F : ℝ → ℝ) (hFc : Continuous F)
    (M : ℝ) (hFM : ∀ a, |F a| ≤ M) :
    ∫ a : ℝ, a * Real.exp (-(a ^ 2 / 2) / ε) * F a =
      ε * ∫ P in Ioi (0 : ℝ), P * Real.exp (-P ^ 2 / 2) *
        (F (Real.sqrt ε * P) - F (-Real.sqrt ε * P)) := by
  set φ : ℝ → ℝ := fun a => a * Real.exp (-(a ^ 2 / 2) / ε) * F a with hφ
  have hsq : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hsqsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
  have hsqsq' : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
  have hφint : Integrable φ := by
    refine Integrable.mono' ((cuspPlaneFluxWeight hε).norm.mul_const M) ?_ ?_
    · have : Continuous φ := by
        have := hFc
        simp only [hφ]
        fun_prop
      exact this.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun a => ?_
      simp only [hφ]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (by simpa using hFM a) (norm_nonneg _)
  have hexp : ∀ x : ℝ, Real.exp (-((Real.sqrt ε * x) ^ 2 / 2) / ε) = Real.exp (-x ^ 2 / 2) := by
    intro x
    congr 1
    rw [mul_pow, hsqsq]
    field_simp
  -- positive half line
  have hpos : ∫ a in Ioi (0 : ℝ), φ a =
      ε * ∫ P in Ioi (0 : ℝ), P * Real.exp (-P ^ 2 / 2) * F (Real.sqrt ε * P) := by
    have h1 := integral_comp_mul_left_Ioi' φ 0 hsq
    rw [mul_zero, smul_eq_mul] at h1
    rw [← h1, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun P => ?_)
    simp only [hφ, hexp]
    linear_combination (P * Real.exp (-P ^ 2 / 2) * F (Real.sqrt ε * P)) * hsqsq'
  -- negative half line
  have hneg : ∫ a in Iic (0 : ℝ), φ a =
      -(ε * ∫ P in Ioi (0 : ℝ), P * Real.exp (-P ^ 2 / 2) * F (-Real.sqrt ε * P)) := by
    have h0 := integral_comp_neg_Ioi (0 : ℝ) φ
    rw [neg_zero] at h0
    rw [← h0]
    have h1 := integral_comp_mul_left_Ioi' (fun x => φ (-x)) 0 hsq
    rw [mul_zero, smul_eq_mul] at h1
    rw [← h1, ← integral_const_mul, ← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun P => ?_)
    simp only [hφ]
    have : (-(Real.sqrt ε * P)) ^ 2 = (Real.sqrt ε * P) ^ 2 := by ring
    rw [this, hexp]
    simp only [neg_mul]
    linear_combination (-(P * Real.exp (-P ^ 2 / 2) * F (-(Real.sqrt ε * P)))) * hsqsq'
  have hint1 := cuspPlaneFluxHalfIntegrable F hFc M (Real.sqrt ε) hFM
  have hint2 := cuspPlaneFluxHalfIntegrable F hFc M (-Real.sqrt ε) hFM
  rw [← intervalIntegral.integral_Iic_add_Ioi hφint.integrableOn hφint.integrableOn, hneg, hpos]
  have hsub : ∫ P in Ioi (0 : ℝ), P * Real.exp (-P ^ 2 / 2) *
      (F (Real.sqrt ε * P) - F (-Real.sqrt ε * P)) =
      (∫ P in Ioi (0 : ℝ), P * Real.exp (-P ^ 2 / 2) * F (Real.sqrt ε * P)) -
        ∫ P in Ioi (0 : ℝ), P * Real.exp (-P ^ 2 / 2) * F (-Real.sqrt ε * P) := by
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun P => ?_)
    simp only
    ring
  rw [hsub]
  ring

/-- The product of `volume.restrict Y` with `volume` is `volume.restrict (Y ×ˢ univ)`. -/
private theorem cuspPlaneFluxProdRestrict (Y : Set (EuclideanSpace ℝ (Fin N))) :
    (volume.restrict Y).prod (volume : Measure (EuclideanSpace ℝ (Fin N))) =
      (volume : Measure (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))).restrict
        (Y ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N)))) := by
  rw [Measure.volume_eq_prod, ← Measure.restrict_univ (μ := (volume : Measure
    (EuclideanSpace ℝ (Fin N)))), Measure.prod_restrict]
  simp [Measure.restrict_univ]

/-- The Gibbs mass of `Y × ℝ^N` (copied in substance from the private `cuspGibbsMeanProduct` of the
gibbs mean step in the proof of Theorem (sh:thm:capacity)). -/
private theorem cuspPlaneFluxMass {ε : ℝ} (hε : 0 < ε)
    (Y : Set (EuclideanSpace ℝ (Fin N))) (W : EuclideanSpace ℝ (Fin N) → ℝ) :
    ∫ z in Y ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))),
        Real.exp (-(W z.1 + ‖z.2‖ ^ 2 / 2) / ε) =
      (2 * Real.pi * ε) ^ ((N : ℝ) / 2) * ∫ y in Y, Real.exp (-W y / ε) := by
  obtain ⟨-, hgv⟩ := cuspPlaneFluxGaussFull (N := N) hε
  have hfun : (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) =>
      Real.exp (-(W z.1 + ‖z.2‖ ^ 2 / 2) / ε)) =
      fun z => Real.exp (-W z.1 / ε) * Real.exp (-(‖z.2‖ ^ 2 / 2) / ε) := by
    ext z
    exact cuspPlaneFluxExpSplit ε _ _
  rw [hfun, Measure.volume_eq_prod]
  refine (setIntegral_prod_mul (μ := volume) (ν := volume)
    (fun y : EuclideanSpace ℝ (Fin N) => Real.exp (-W y / ε))
    (fun v : EuclideanSpace ℝ (Fin N) => Real.exp (-(‖v‖ ^ 2 / 2) / ε)) Y univ).trans ?_
  rw [setIntegral_univ, hgv]
  ring

/-- The slab integral `F(a) = ∫_{Y × ℝ^N} Φ(y,a,b) e^{-(W y+|b|²/2)/ε}`. -/
private def cuspPlaneFluxSlab (ε : ℝ) (W : EuclideanSpace ℝ (Fin N) → ℝ)
    (Φ : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin N))) (a : ℝ) : ℝ :=
  ∫ z in Y ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))),
    Φ z.1 a z.2 * Real.exp (-(W z.1 + ‖z.2‖ ^ 2 / 2) / ε)

private theorem cuspPlaneFluxSlab_bound {ε : ℝ} (hε : 0 < ε)
    (Y : Set (EuclideanSpace ℝ (Fin N))) (W : EuclideanSpace ℝ (Fin N) → ℝ)
    (hW : Continuous W) (hint : IntegrableOn (fun y => Real.exp (-W y / ε)) Y)
    (Φ : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (hΦc : Continuous (fun x : EuclideanSpace ℝ (Fin N) × ℝ × EuclideanSpace ℝ (Fin N) =>
      Φ x.1 x.2.1 x.2.2))
    (hΦ : ∀ y a b, 0 ≤ Φ y a b ∧ Φ y a b ≤ 1) (a : ℝ) :
    0 ≤ cuspPlaneFluxSlab ε W Φ Y a ∧
      cuspPlaneFluxSlab ε W Φ Y a ≤ (2 * Real.pi * ε) ^ ((N : ℝ) / 2) *
        ∫ y in Y, Real.exp (-W y / ε) := by
  have hslice := cuspPlaneFluxSlice hε Y W hW hint Φ hΦc hΦ a
  rw [cuspPlaneFluxProdRestrict] at hslice
  have hbd : Integrable (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) =>
      Real.exp (-(W z.1 + ‖z.2‖ ^ 2 / 2) / ε))
      ((volume : Measure (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))).restrict
        (Y ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))))) := by
    have := Integrable.mul_prod hint (cuspPlaneFluxGauss (N := N) hε)
    rw [cuspPlaneFluxProdRestrict] at this
    refine this.congr (Filter.Eventually.of_forall fun z => ?_)
    exact (cuspPlaneFluxExpSplit ε _ _).symm
  rw [← cuspPlaneFluxMass hε Y W]
  unfold cuspPlaneFluxSlab
  refine ⟨integral_nonneg fun z => mul_nonneg (hΦ _ _ _).1 (Real.exp_pos _).le, ?_⟩
  refine integral_mono hslice hbd fun z => ?_
  simp only
  have := (hΦ z.1 a z.2).2
  have hpos := Real.exp_pos (-(W z.1 + ‖z.2‖ ^ 2 / 2) / ε)
  nlinarith

private theorem cuspPlaneFluxSlab_continuous {ε : ℝ} (hε : 0 < ε)
    (Y : Set (EuclideanSpace ℝ (Fin N))) (W : EuclideanSpace ℝ (Fin N) → ℝ)
    (hW : Continuous W) (hint : IntegrableOn (fun y => Real.exp (-W y / ε)) Y)
    (Φ : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (hΦc : Continuous (fun x : EuclideanSpace ℝ (Fin N) × ℝ × EuclideanSpace ℝ (Fin N) =>
      Φ x.1 x.2.1 x.2.2))
    (hΦ : ∀ y a b, 0 ≤ Φ y a b ∧ Φ y a b ≤ 1) :
    Continuous (cuspPlaneFluxSlab ε W Φ Y) := by
  have hbd : Integrable (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) =>
      Real.exp (-(W z.1 + ‖z.2‖ ^ 2 / 2) / ε))
      ((volume : Measure (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))).restrict
        (Y ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))))) := by
    have := Integrable.mul_prod hint (cuspPlaneFluxGauss (N := N) hε)
    rw [cuspPlaneFluxProdRestrict] at this
    refine this.congr (Filter.Eventually.of_forall fun z => ?_)
    exact (cuspPlaneFluxExpSplit ε _ _).symm
  unfold cuspPlaneFluxSlab
  refine continuous_of_dominated (bound := fun z => Real.exp (-(W z.1 + ‖z.2‖ ^ 2 / 2) / ε))
    (fun a => ?_) (fun a => ?_) hbd (Filter.Eventually.of_forall fun z => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) =>
        Φ z.1 a z.2) :=
      hΦc.comp (by fun_prop : Continuous (fun z : EuclideanSpace ℝ (Fin N) ×
        EuclideanSpace ℝ (Fin N) => (z.1, a, z.2)))
    have h2 : Continuous (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) =>
        Real.exp (-(W z.1 + ‖z.2‖ ^ 2 / 2) / ε)) := by fun_prop
    exact h1.mul h2
  · refine Filter.Eventually.of_forall fun z => ?_
    rw [norm_mul, Real.norm_eq_abs (Φ z.1 a z.2), abs_of_nonneg (hΦ _ _ _).1,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have := (hΦ z.1 a z.2).2
    have hpos := Real.exp_pos (-(W z.1 + ‖z.2‖ ^ 2 / 2) / ε)
    nlinarith
  · have h1 : Continuous (fun a : ℝ => Φ z.1 a z.2) :=
      hΦc.comp (by fun_prop : Continuous (fun a : ℝ => (z.1, a, z.2)))
    exact h1.mul continuous_const

/-- The exact Gaussian reduction of the plane flux integral: the longitudinal variable is split by
sign and rescaled by `√ε`. -/
private theorem cuspPlaneFluxGeneric {ε : ℝ} (hε : 0 < ε) (Hc : ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin N))) (W : EuclideanSpace ℝ (Fin N) → ℝ)
    (hW : Continuous W) (hint : IntegrableOn (fun y => Real.exp (-W y / ε)) Y)
    (Φ : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (hΦc : Continuous (fun x : EuclideanSpace ℝ (Fin N) × ℝ × EuclideanSpace ℝ (Fin N) =>
      Φ x.1 x.2.1 x.2.2))
    (hΦ : ∀ y a b, 0 ≤ Φ y a b ∧ Φ y a b ≤ 1) :
    ∫ y in Y, ∫ w : ℝ × EuclideanSpace ℝ (Fin N),
        Φ y w.1 w.2 * Real.exp (-(Hc + W y + (w.1 ^ 2 + ‖w.2‖ ^ 2) / 2) / ε) * w.1 =
      ε * Real.exp (-Hc / ε) * ∫ P in Ioi (0 : ℝ), P * Real.exp (-P ^ 2 / 2) *
        (cuspPlaneFluxSlab ε W Φ Y (Real.sqrt ε * P) -
          cuspPlaneFluxSlab ε W Φ Y (-Real.sqrt ε * P)) := by
  have hpt : ∀ (y : EuclideanSpace ℝ (Fin N)) (w : ℝ × EuclideanSpace ℝ (Fin N)),
      Φ y w.1 w.2 * Real.exp (-(Hc + W y + (w.1 ^ 2 + ‖w.2‖ ^ 2) / 2) / ε) * w.1 =
        Real.exp (-Hc / ε) * cuspPlaneFluxIntegrand ε W Φ y w.1 w.2 := by
    intro y w
    unfold cuspPlaneFluxIntegrand
    have : Real.exp (-(Hc + W y + (w.1 ^ 2 + ‖w.2‖ ^ 2) / 2) / ε) =
        Real.exp (-Hc / ε) * Real.exp (-(W y + ‖w.2‖ ^ 2 / 2) / ε) *
          Real.exp (-(w.1 ^ 2 / 2) / ε) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [this]
    ring
  simp_rw [hpt, integral_const_mul]
  rw [cuspPlaneFluxSwap hε Y W hW hint Φ hΦc hΦ]
  have hbd := cuspPlaneFluxSlab_bound hε Y W hW hint Φ hΦc hΦ
  have hHalf := cuspPlaneFluxHalfLines hε (cuspPlaneFluxSlab ε W Φ Y)
    (cuspPlaneFluxSlab_continuous hε Y W hW hint Φ hΦc hΦ)
    ((2 * Real.pi * ε) ^ ((N : ℝ) / 2) * ∫ y in Y, Real.exp (-W y / ε))
    (fun a => by rw [abs_of_nonneg (hbd a).1]; exact (hbd a).2)
  unfold cuspPlaneFluxSlab at hHalf ⊢
  rw [hHalf]
  ring

/-- The first moment of the standard Gaussian on the half line: `∫₀^∞ P e^{-P²/2} dP = 1`. -/
private theorem cuspPlaneFluxGaussMoment :
    ∫ P in Ioi (0 : ℝ), P * Real.exp (-P ^ 2 / 2) = 1 := by
  have hderiv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ => -Real.exp (-x ^ 2 / 2)) (x * Real.exp (-x ^ 2 / 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x := by
      have := ((hasDerivAt_pow 2 x).neg).div_const 2
      convert this using 1
      norm_num
      ring
    have := (h1.exp).neg
    convert this using 1
    ring
  have hlim : Tendsto (fun x : ℝ => -Real.exp (-x ^ 2 / 2)) atTop (nhds 0) := by
    have h2 : Tendsto (fun x : ℝ => -x ^ 2 / 2) atTop atBot := by
      have : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop :=
        (tendsto_pow_atTop (two_ne_zero)).atTop_div_const (by norm_num)
      exact (tendsto_neg_atTop_atBot.comp this).congr fun x => by simp [neg_div]
    simpa using (Real.tendsto_exp_atBot.comp h2).neg
  have := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (m := 0)
    (f := fun x : ℝ => -Real.exp (-x ^ 2 / 2)) (f' := fun x => x * Real.exp (-x ^ 2 / 2))
    (by fun_prop) hderiv cuspPlaneFluxHalfWeight hlim
  simpa using this

/-- Dominated convergence for the normalized half-line Gaussian first moment: if the normalized
positive means tend to `0` and the normalized negative means tend to `1` for every `P > 0`, and
both lie in `[0,1]`, then the weighted difference integral tends to `1`. -/
private theorem cuspPlaneFluxDominated (Zs : ℝ → ℝ) (Fp Fm : ℝ → ℝ → ℝ)
    (hZ : ∀ ε, 0 < ε → 0 < Zs ε)
    (hcont : ∀ ε, 0 < ε → Continuous (Fp ε) ∧ Continuous (Fm ε))
    (hbd : ∀ ε, 0 < ε → ∀ P, 0 ≤ Fp ε P ∧ Fp ε P ≤ Zs ε ∧ 0 ≤ Fm ε P ∧ Fm ε P ≤ Zs ε)
    (hlimp : ∀ P, 0 < P → Tendsto (fun ε => Fp ε P / Zs ε) (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hlimm : ∀ P, 0 < P → Tendsto (fun ε => Fm ε P / Zs ε) (nhdsWithin 0 (Ioi 0)) (nhds 1)) :
    Tendsto (fun ε => ∫ P in Ioi (0 : ℝ), P * Real.exp (-P ^ 2 / 2) *
        (Fm ε P / Zs ε - Fp ε P / Zs ε)) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  have hmain := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi (0 : ℝ))) (l := nhdsWithin (0 : ℝ) (Ioi 0))
    (F := fun ε P => P * Real.exp (-P ^ 2 / 2) * (Fm ε P / Zs ε - Fp ε P / Zs ε))
    (f := fun P => P * Real.exp (-P ^ 2 / 2) * (1 - 0))
    (fun P => P * Real.exp (-P ^ 2 / 2)) ?_ ?_ cuspPlaneFluxHalfWeight ?_
  · have h1 : ∫ P in Ioi (0 : ℝ), P * Real.exp (-P ^ 2 / 2) * (1 - 0) = 1 := by
      simpa using cuspPlaneFluxGaussMoment
    rwa [h1] at hmain
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨h1, h2⟩ := hcont ε hε
    refine Continuous.aestronglyMeasurable ?_
    have := (h2.div_const (Zs ε)).sub (h1.div_const (Zs ε))
    fun_prop
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun P hP => ?_)
    have hP' : 0 < P := hP
    have hZ0 := hZ ε hε
    obtain ⟨a1, a2, a3, a4⟩ := hbd ε hε P
    have hq1 : 0 ≤ Fm ε P / Zs ε := div_nonneg a3 hZ0.le
    have hq2 : Fm ε P / Zs ε ≤ 1 := (div_le_one hZ0).mpr a4
    have hq3 : 0 ≤ Fp ε P / Zs ε := div_nonneg a1 hZ0.le
    have hq4 : Fp ε P / Zs ε ≤ 1 := (div_le_one hZ0).mpr a2
    have hw : 0 ≤ P * Real.exp (-P ^ 2 / 2) := by positivity
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hw, Real.norm_eq_abs]
    have : |Fm ε P / Zs ε - Fp ε P / Zs ε| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc P * Real.exp (-P ^ 2 / 2) * |Fm ε P / Zs ε - Fp ε P / Zs ε|
        ≤ P * Real.exp (-P ^ 2 / 2) * 1 := mul_le_mul_of_nonneg_left this hw
      _ = P * Real.exp (-P ^ 2 / 2) := mul_one _
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun P hP => ?_)
    exact ((hlimm P hP).sub (hlimp P hP)).const_mul _

end Generic

section Cusp

variable {d : ℕ}

/-- The isometric embedding of the transverse plane `ℝ^{d-1}` as the saddle plane `q₁ = 0`. -/
private def cuspPlaneEmbed (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (y : EuclideanSpace ℝ (Fin (d - 1))) : Pos d :=
  Ψ.symm (WithLp.toLp 2 ((0 : ℝ), y))

private theorem cuspPlaneEmbed_isometry (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) :
    Isometry (cuspPlaneEmbed Ψ) := by
  have h1 : Isometry (fun y : EuclideanSpace ℝ (Fin (d - 1)) =>
      (WithLp.toLp 2 ((0 : ℝ), y) : Chart (d - 1))) := by
    refine Isometry.of_dist_eq fun x y => ?_
    rw [WithLp.prod_dist_eq_of_L2]
    simp
  exact Ψ.symm.isometry.comp h1

private theorem cuspPlanePatch_eq {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} {qa qb : Pos d} (geo : CuspGeometrySeparation hd U qa qb) :
    cuspSaddlePlanePatch geo =
      cuspPlaneEmbed geo.chart '' {y | geo.transverse y < geo.saddleRadius} := by
  rw [cuspSaddlePlanePatch, Set.singleton_prod, Set.image_image, Set.image_image]
  rfl

/-- The `μHE[d-1]` integral over the saddle patch is the Lebesgue integral over the transverse
well `Y`, because the plane embedding is an isometry from `ℝ^{d-1}`. -/
private theorem cuspPlanePatch_integral {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} {qa qb : Pos d} (geo : CuspGeometrySeparation hd U qa qb)
    (φ : Pos d → ℝ) :
    ∫ q in cuspSaddlePlanePatch geo, φ q ∂μHE[d - 1] =
      ∫ y in {y | geo.transverse y < geo.saddleRadius},
        φ (cuspPlaneEmbed geo.chart y) ∂volume := by
  have hiso := cuspPlaneEmbed_isometry geo.chart
  have hme : MeasurableEmbedding (cuspPlaneEmbed geo.chart) :=
    hiso.isClosedEmbedding.measurableEmbedding
  have hmap := hiso.map_euclideanHausdorffMeasure (d := d - 1)
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hmap
  have hY : MeasurableSet
      {y : EuclideanSpace ℝ (Fin (d - 1)) | geo.transverse y < geo.saddleRadius} := by
    have hTcont : Continuous geo.transverse :=
      continuousOn_univ.mp (geo.transverse_convex.continuousOn isOpen_univ)
    exact (isOpen_lt hTcont continuous_const).measurableSet
  rw [cuspPlanePatch_eq]
  have h1 := hme.setIntegral_map (μ := volume) φ
    (cuspPlaneEmbed geo.chart '' {y | geo.transverse y < geo.saddleRadius})
  rw [hmap, hme.injective.preimage_image] at h1
  rw [← h1, Measure.restrict_restrict (hme.measurableSet_image.mpr hY),
    inter_eq_left.mpr (image_subset_range _ _)]

/-- Change of variables from momentum space `Pos d` to the rigid chart coordinates `ℝ × ℝ^{d-1}`. -/
private theorem cuspPlaneMomentumChange (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (G : Pos d → ℝ) :
    ∫ p : Pos d, G p = ∫ w : ℝ × EuclideanSpace ℝ (Fin (d - 1)),
      G (Ψ.linearIsometryEquiv.symm (WithLp.toLp 2 w)) := by
  have h1 := (Ψ.linearIsometryEquiv.symm.measurePreserving).integral_comp
    Ψ.linearIsometryEquiv.symm.toHomeomorph.measurableEmbedding G
  have h2 := (WithLp.volume_preserving_toLp ℝ (EuclideanSpace ℝ (Fin (d - 1)))).integral_comp
    (MeasurableEquiv.toLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))).measurableEmbedding
    (fun v : Chart (d - 1) => G (Ψ.linearIsometryEquiv.symm v))
  rw [← h1, ← h2]

/-- The potential on the saddle plane: `U(q₁=0, y) = H_* + W(y)`. -/
private theorem cuspPlane_potential {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} {qa qb : Pos d} (geo : CuspGeometrySeparation hd U qa qb)
    (y : EuclideanSpace ℝ (Fin (d - 1))) :
    U (cuspPlaneEmbed geo.chart y) = geo.height +
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential y := by
  simp only [cuspPlaneData, cuspRemainder, cuspPlaneEmbed, geo.unstable_zero]
  ring

/-- The normal component of the configuration current at a point of the saddle plane, as a
momentum integral in the rigid chart coordinates. -/
private theorem cuspPlaneCurrentInner {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} {qa qb : Pos d} (geo : CuspGeometrySeparation hd U qa qb) {ε : ℝ}
    (h : Phase d → ℝ)
    (hslice : ∀ q : Pos d, Integrable (fun p : Pos d =>
      (h (Phase.mk q p) * Real.exp (-GKEK.ham U (Phase.mk q p) / ε)) • p) volume)
    (y : EuclideanSpace ℝ (Fin (d - 1))) :
    inner ℝ ((cuspCurrentData U ε h).current (cuspPlaneEmbed geo.chart y))
        (cuspSaddlePlaneNormal geo) =
      -∫ w : ℝ × EuclideanSpace ℝ (Fin (d - 1)),
        h (cuspChartPhase geo.chart 0 y w.1 w.2) *
          Real.exp (-(geo.height + (cuspPlaneData geo.chart U geo.height geo.unstable
            geo.transverse).potential y + (w.1 ^ 2 + ‖w.2‖ ^ 2) / 2) / ε) * w.1 := by
  set q := cuspPlaneEmbed geo.chart y with hq
  set n := cuspSaddlePlaneNormal geo with hn
  have hcomm := ContinuousLinearMap.integral_comp_comm (innerSL ℝ n) (hslice q)
  have hinner : ∫ p : Pos d,
      (h (Phase.mk q p) * Real.exp (-GKEK.ham U (Phase.mk q p) / ε)) * inner ℝ p n ∂volume =
      inner ℝ (∫ p : Pos d,
        (h (Phase.mk q p) * Real.exp (-GKEK.ham U (Phase.mk q p) / ε)) • p ∂volume) n := by
    simpa [innerSL_apply_apply, inner_smul_right, real_inner_comm] using hcomm
  change inner ℝ (-∫ p : Pos d,
    (h (Phase.mk q p) * Real.exp (-GKEK.ham U (Phase.mk q p) / ε)) • p ∂volume) n = _
  rw [inner_neg_left, ← hinner, cuspPlaneMomentumChange geo.chart]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only
  have hnorm : ‖geo.chart.linearIsometryEquiv.symm (WithLp.toLp 2 w)‖ ^ 2 =
      w.1 ^ 2 + ‖w.2‖ ^ 2 := by
    rw [LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2]
    simp
  have hinn : inner ℝ (geo.chart.linearIsometryEquiv.symm (WithLp.toLp 2 w)) n = w.1 := by
    rw [hn, cuspSaddlePlaneNormal, LinearIsometryEquiv.inner_map_map, WithLp.prod_inner_apply]
    simp
  have hham : GKEK.ham U (Phase.mk q (geo.chart.linearIsometryEquiv.symm (WithLp.toLp 2 w))) =
      geo.height + (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential y +
        (w.1 ^ 2 + ‖w.2‖ ^ 2) / 2 := by
    simp only [GKEK.ham, Phase.mk, Phase.q, Phase.p, WithLp.ofLp_toLp]
    rw [hnorm, hq, cuspPlane_potential geo y]
  rw [hham, hinn]
  rfl

/-- The chart-phase map is jointly continuous in the transverse position, longitudinal momentum
and transverse momentum. -/
private theorem cuspPlaneChartPhaseContinuous
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) :
    Continuous (fun x : EuclideanSpace ℝ (Fin (d - 1)) × ℝ × EuclideanSpace ℝ (Fin (d - 1)) =>
      cuspChartPhase Ψ 0 x.1 x.2.1 x.2.2) := by
  have h1 : Continuous (fun y : EuclideanSpace ℝ (Fin (d - 1)) =>
      (WithLp.toLp 2 ((0 : ℝ), y) : Chart (d - 1))) :=
    (WithLp.prod_continuous_toLp 2 ℝ (EuclideanSpace ℝ (Fin (d - 1)))).comp
      (continuous_const.prodMk continuous_id)
  have h2 : Continuous (fun w : ℝ × EuclideanSpace ℝ (Fin (d - 1)) =>
      (WithLp.toLp 2 w : Chart (d - 1))) :=
    WithLp.prod_continuous_toLp 2 ℝ (EuclideanSpace ℝ (Fin (d - 1)))
  have hq : Continuous (fun x : EuclideanSpace ℝ (Fin (d - 1)) × ℝ ×
      EuclideanSpace ℝ (Fin (d - 1)) => Ψ.symm (WithLp.toLp 2 ((0 : ℝ), x.1))) :=
    Ψ.symm.continuous.comp (h1.comp continuous_fst)
  have hp : Continuous (fun x : EuclideanSpace ℝ (Fin (d - 1)) × ℝ ×
      EuclideanSpace ℝ (Fin (d - 1)) =>
        Ψ.linearIsometryEquiv.symm (WithLp.toLp 2 (x.2.1, x.2.2))) :=
    Ψ.linearIsometryEquiv.symm.continuous.comp (h2.comp continuous_snd)
  unfold cuspChartPhase Phase.mk
  exact (WithLp.prod_continuous_toLp 2 (Pos d) (Pos d)).comp (hq.prodMk hp)

/-- The saddle-plane flux is the exact Gaussian mean difference. -/
private theorem cuspPlaneFlux_eq {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} {qa qb : Pos d} (geo : CuspGeometrySeparation hd U qa qb) {ε : ℝ}
    (hε : 0 < ε) (h : Phase d → ℝ) (hcont : Continuous h) (h01 : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (hslice : ∀ q : Pos d, Integrable (fun p : Pos d =>
      (h (Phase.mk q p) * Real.exp (-GKEK.ham U (Phase.mk q p) / ε)) • p) volume)
    (hWcont : Continuous
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential)
    (hint : IntegrableOn (fun y => Real.exp
      (-(cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential y / ε))
      {y | geo.transverse y < geo.saddleRadius}) :
    cuspSaddlePatchFlux geo (cuspCurrentData U ε h).current =
      ε * Real.exp (-geo.height / ε) * ∫ P in Ioi (0 : ℝ), P * Real.exp (-P ^ 2 / 2) *
        (cuspPlaneFluxSlab ε
            (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential
            (fun y a b => h (cuspChartPhase geo.chart 0 y a b))
            {y | geo.transverse y < geo.saddleRadius} (-Real.sqrt ε * P) -
          cuspPlaneFluxSlab ε
            (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential
            (fun y a b => h (cuspChartPhase geo.chart 0 y a b))
            {y | geo.transverse y < geo.saddleRadius} (Real.sqrt ε * P)) := by
  set W := (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential with hW
  set Y := {y : EuclideanSpace ℝ (Fin (d - 1)) | geo.transverse y < geo.saddleRadius} with hY
  have hΦc : Continuous (fun x : EuclideanSpace ℝ (Fin (d - 1)) × ℝ ×
      EuclideanSpace ℝ (Fin (d - 1)) => h (cuspChartPhase geo.chart 0 x.1 x.2.1 x.2.2)) :=
    hcont.comp (cuspPlaneChartPhaseContinuous geo.chart)
  have hgen := cuspPlaneFluxGeneric hε geo.height Y W hWcont hint
    (fun y a b => h (cuspChartPhase geo.chart 0 y a b)) hΦc (fun y a b => h01 _)
  unfold cuspSaddlePatchFlux
  rw [cuspPlanePatch_integral geo]
  have hin : ∀ y, inner ℝ ((cuspCurrentData U ε h).current (cuspPlaneEmbed geo.chart y))
      (cuspSaddlePlaneNormal geo) = -∫ w : ℝ × EuclideanSpace ℝ (Fin (d - 1)),
        h (cuspChartPhase geo.chart 0 y w.1 w.2) *
          Real.exp (-(geo.height + W y + (w.1 ^ 2 + ‖w.2‖ ^ 2) / 2) / ε) * w.1 :=
    fun y => cuspPlaneCurrentInner geo h hslice y
  simp_rw [hin]
  rw [integral_neg, hgen]
  have hneg : ∫ P in Ioi (0 : ℝ), P * Real.exp (-P ^ 2 / 2) *
      (cuspPlaneFluxSlab ε W (fun y a b => h (cuspChartPhase geo.chart 0 y a b)) Y
        (-Real.sqrt ε * P) -
        cuspPlaneFluxSlab ε W (fun y a b => h (cuspChartPhase geo.chart 0 y a b)) Y
          (Real.sqrt ε * P)) =
      -∫ P in Ioi (0 : ℝ), P * Real.exp (-P ^ 2 / 2) *
        (cuspPlaneFluxSlab ε W (fun y a b => h (cuspChartPhase geo.chart 0 y a b)) Y
          (Real.sqrt ε * P) -
          cuspPlaneFluxSlab ε W (fun y a b => h (cuspChartPhase geo.chart 0 y a b)) Y
            (-Real.sqrt ε * P)) := by
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun P => ?_)
    simp only
    ring
  rw [hneg]
  ring

private theorem cuspPlaneTransverseContinuous {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} {qa qb : Pos d} (geo : CuspGeometrySeparation hd U qa qb) :
    Continuous geo.transverse :=
  continuousOn_univ.mp (geo.transverse_convex.continuousOn isOpen_univ)

/-- The plane potential `W = G + R₀` is continuous (`U` is Lipschitz, `G` is convex). -/
private theorem cuspPlanePotentialContinuous {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} {qa qb : Pos d} (geo : CuspGeometrySeparation hd U qa qb)
    (hstand : GKEK.Standing U qa qb) :
    Continuous (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential := by
  have hTcont := cuspPlaneTransverseContinuous geo
  have hU : Continuous U := hstand.lip.continuous
  have hplane : Continuous (fun y : EuclideanSpace ℝ (Fin (d - 1)) =>
      geo.chart.symm (WithLp.toLp 2 (0, y))) :=
    geo.chart.symm.continuous.comp (by fun_prop)
  change Continuous (fun y : EuclideanSpace ℝ (Fin (d - 1)) =>
    geo.transverse y + (U (geo.chart.symm (WithLp.toLp 2 (0, y))) -
      (geo.height - geo.unstable 0 + geo.transverse y)))
  exact hTcont.add ((hU.comp hplane).sub (continuous_const.add hTcont))

/-- `exp (-W/ε)` is integrable on the saddle well `Y`, which lies in a compact sublevel. -/
private theorem cuspPlaneWellIntegrable {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} {qa qb : Pos d} (geo : CuspGeometrySeparation hd U qa qb)
    (hstand : GKEK.Standing U qa qb) {ε : ℝ} :
    IntegrableOn (fun y => Real.exp
      (-(cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential y / ε))
      {y | geo.transverse y < geo.saddleRadius} := by
  have hWcont := cuspPlanePotentialContinuous geo hstand
  have hYsubK : {y | geo.transverse y < geo.saddleRadius} ⊆
      closure {y | geo.transverse y < geo.compactRadius} :=
    fun y hy => subset_closure (lt_of_lt_of_le hy geo.saddleRadius_le)
  have hc : Continuous (fun y => Real.exp
      (-(cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential y / ε)) := by
    fun_prop
  exact (hc.continuousOn.integrableOn_compact geo.compactSublevel).mono_set hYsubK

/-- The plane flux step in the proof of Theorem (sh:thm:capacity) (statement of Theorem
(sh:thm:capacity) ): the saddle-plane flux of the selected current is exactly `ε e^{-H_*/ε} Ẑ_{⊥,ε}`
times the half-line Gaussian first moment `∫₀^∞ P e^{-P²/2}` of the difference of the normalized
transverse Gibbs means of `h_ε` at `p₁ = -√ε P` and `p₁ = √ε P`, and it is asymptotic to
`ε e^{-H_*/ε} Ẑ_{⊥,ε}` as `ε ↓ 0`. Continuity and range of the exact Wells selector, integrability
of `e^{-W/ε}` on the saddle well and positivity of `Ẑ_{⊥,ε}` are included. The limit is by dominated
convergence with majorant `P e^{-P²/2}`, using the branch means of the gibbs mean step in the proof
of Theorem (sh:thm:capacity) and the range `[0, 1]` of `h_ε`. -/
theorem cuspSaddlePlaneFluxAsymptotic {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    (U : Pos d → ℝ)
    (qa qb : Pos d)
    (geo : CuspGeometrySeparation hd U qa qb)
    (hsharp : CuspSharpProfile geo.unstable)
    (hstand : GKEK.Standing U qa qb)
    (lam γ : ℝ)
    (hlam : lam < geo.height)
    (A B : Set (Phase d))
    (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B)
    (hlevel : GKEK.IsLevel U qa qb lam)
    (hAB : Disjoint A B)
    (hγ : 0 < γ)
    (force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y)) :
    let Y := {y | geo.transverse y < geo.saddleRadius};
    let W := (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential;
    let Z := fun ε => (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2) *
      ∫ y in Y, Real.exp (-W y / ε) ∂volume;
    (∀ ε, 0 < ε →
      Continuous (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) ∧
        (∀ x, 0 ≤ GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x ∧
          GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x ≤ 1) ∧
        Integrable (fun y => Real.exp (-W y / ε)) (volume.restrict Y) ∧ 0 < Z ε) ∧
    Filter.Tendsto (fun ε =>
      cuspSaddlePatchFlux geo
        (cuspCurrentData U ε (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B)).current /
          (ε * Real.exp (-geo.height / ε) * Z ε)) (nhdsWithin 0 (Ioi 0)) (nhds 1) ∧
    ∀ ε, 0 < ε →
      cuspSaddlePatchFlux geo
        (cuspCurrentData U ε (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B)).current =
        ε * Real.exp (-geo.height / ε) * Z ε * ∫ P in Ioi 0, P * Real.exp (-P ^ 2 / 2) *
          ((∫ z in Y ×ˢ Set.univ,
              GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
                (cuspChartPhase geo.chart 0 z.1 (-Real.sqrt ε * P) z.2) *
              Real.exp (-(cuspPlaneData geo.chart U geo.height geo.unstable
                geo.transverse).energy z.1 z.2 / ε) ∂volume) / Z ε -
            (∫ z in Y ×ˢ Set.univ,
              GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
                (cuspChartPhase geo.chart 0 z.1 (Real.sqrt ε * P) z.2) *
              Real.exp (-(cuspPlaneData geo.chart U geo.height geo.unstable
                geo.transverse).energy z.1 z.2 / ε) ∂volume) / Z ε) ∂volume := by
  intro Y W Z
  have hd1 : 1 ≤ d := by
    have := hd
    rw [finrank_euclideanSpace_fin] at this
    omega
  obtain ⟨hglob, -⟩ := cuspTwoBranchLimits hd U qa qb geo hsharp hstand lam hlam A B hA hB
    hlevel hAB γ hγ force
  have hmean := cuspGibbsMeanLimits hd U qa qb geo hsharp hstand lam hlam A B hA hB hlevel hAB
    γ hγ force
  have hZpos : ∀ ε, 0 < ε → 0 < Z ε := by
    have h1 := hmean 1 one_pos
    dsimp only at h1
    exact h1.1
  have hWcont := cuspPlanePotentialContinuous geo hstand
  have hint : ∀ ε, 0 < ε → IntegrableOn (fun y => Real.exp (-W y / ε)) Y :=
    fun ε _ => cuspPlaneWellIntegrable geo hstand
  have hcast : (((d - 1 : ℕ) : ℝ)) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd1, Nat.cast_one]
  have hZ : ∀ ε, 0 < ε → Z ε = (2 * Real.pi * ε) ^ (((d - 1 : ℕ) : ℝ) / 2) *
      ∫ y in Y, Real.exp (-W y / ε) := by
    intro ε _
    change (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2) * _ = _
    rw [hcast]
  have hΦc : ∀ ε, 0 < ε → Continuous (fun x : EuclideanSpace ℝ (Fin (d - 1)) × ℝ ×
      EuclideanSpace ℝ (Fin (d - 1)) => GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
        (cuspChartPhase geo.chart 0 x.1 x.2.1 x.2.2)) := fun ε hε =>
    (hglob ε hε).1.comp (cuspPlaneChartPhaseContinuous geo.chart)
  have hflux : ∀ ε, 0 < ε → cuspSaddlePatchFlux geo (cuspCurrentData U ε
      (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B)).current =
      ε * Real.exp (-geo.height / ε) * ∫ P in Ioi (0 : ℝ), P * Real.exp (-P ^ 2 / 2) *
        (cuspPlaneFluxSlab ε W (fun y a b => GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
            (cuspChartPhase geo.chart 0 y a b)) Y (-Real.sqrt ε * P) -
          cuspPlaneFluxSlab ε W (fun y a b => GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
            (cuspChartPhase geo.chart 0 y a b)) Y (Real.sqrt ε * P)) := fun ε hε =>
    cuspPlaneFlux_eq geo hε _ (hglob ε hε).1 (hglob ε hε).2
      (cuspCurrentHalfGaussian U qa qb hstand lam γ ε hlevel A B hA hB hAB hγ hε).2.2.1
      hWcont (hint ε hε)
  have hexact : ∀ ε, 0 < ε → cuspSaddlePatchFlux geo (cuspCurrentData U ε
      (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B)).current =
      ε * Real.exp (-geo.height / ε) * Z ε * ∫ P in Ioi (0 : ℝ), P * Real.exp (-P ^ 2 / 2) *
        (cuspPlaneFluxSlab ε W (fun y a b => GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
            (cuspChartPhase geo.chart 0 y a b)) Y (-Real.sqrt ε * P) / Z ε -
          cuspPlaneFluxSlab ε W (fun y a b => GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
            (cuspChartPhase geo.chart 0 y a b)) Y (Real.sqrt ε * P) / Z ε) := by
    intro ε hε
    rw [hflux ε hε]
    have hZ0 := hZpos ε hε
    have hdiv : ∀ P : ℝ, P * Real.exp (-P ^ 2 / 2) *
        (cuspPlaneFluxSlab ε W (fun y a b => GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
            (cuspChartPhase geo.chart 0 y a b)) Y (-Real.sqrt ε * P) / Z ε -
          cuspPlaneFluxSlab ε W (fun y a b => GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
            (cuspChartPhase geo.chart 0 y a b)) Y (Real.sqrt ε * P) / Z ε) =
        (P * Real.exp (-P ^ 2 / 2) *
          (cuspPlaneFluxSlab ε W (fun y a b =>
              GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
                (cuspChartPhase geo.chart 0 y a b)) Y (-Real.sqrt ε * P) -
          cuspPlaneFluxSlab ε W (fun y a b =>
              GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
                (cuspChartPhase geo.chart 0 y a b)) Y (Real.sqrt ε * P))) / Z ε := fun P => by ring
    simp_rw [hdiv]
    rw [integral_div]
    have key : ∀ a I Zv : ℝ, Zv ≠ 0 → a * I = a * Zv * (I / Zv) := fun a I Zv hZv => by
      field_simp
    exact key _ _ _ hZ0.ne'
  refine ⟨fun ε hε => ⟨(hglob ε hε).1, (hglob ε hε).2, hint ε hε, hZpos ε hε⟩, ?_, hexact⟩
  have hslabc : ∀ ε, 0 < ε → Continuous (cuspPlaneFluxSlab ε W
      (fun y a b => GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
        (cuspChartPhase geo.chart 0 y a b)) Y) := fun ε hε =>
    cuspPlaneFluxSlab_continuous hε Y W hWcont (hint ε hε) _ (hΦc ε hε)
      (fun y a b => (hglob ε hε).2 _)
  have hlimp : ∀ P : ℝ, 0 < P → Tendsto (fun ε => cuspPlaneFluxSlab ε W
      (fun y a b => GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
        (cuspChartPhase geo.chart 0 y a b)) Y (Real.sqrt ε * P) / Z ε)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := fun P hP => by
    have h1 := hmean P hP
    dsimp only at h1
    exact h1.2.1
  have hlimm : ∀ P : ℝ, 0 < P → Tendsto (fun ε => cuspPlaneFluxSlab ε W
      (fun y a b => GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
        (cuspChartPhase geo.chart 0 y a b)) Y (-Real.sqrt ε * P) / Z ε)
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := fun P hP => by
    have h1 := hmean P hP
    dsimp only at h1
    exact h1.2.2.1
  have hbd : ∀ ε, 0 < ε → ∀ a, 0 ≤ cuspPlaneFluxSlab ε W
      (fun y a b => GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
        (cuspChartPhase geo.chart 0 y a b)) Y a ∧ cuspPlaneFluxSlab ε W
      (fun y a b => GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
        (cuspChartPhase geo.chart 0 y a b)) Y a ≤ Z ε := by
    intro ε hε a
    have := cuspPlaneFluxSlab_bound hε Y W hWcont (hint ε hε) _ (hΦc ε hε)
      (fun y a b => (hglob ε hε).2 _) a
    rw [hZ ε hε]
    exact this
  have hdom := cuspPlaneFluxDominated Z
    (fun ε P => cuspPlaneFluxSlab ε W (fun y a b => GKEK.Internal.Wells.selectedForwardPotential
      U γ ε A B (cuspChartPhase geo.chart 0 y a b)) Y (Real.sqrt ε * P))
    (fun ε P => cuspPlaneFluxSlab ε W (fun y a b => GKEK.Internal.Wells.selectedForwardPotential
      U γ ε A B (cuspChartPhase geo.chart 0 y a b)) Y (-Real.sqrt ε * P)) hZpos
    (fun ε hε => ⟨(hslabc ε hε).comp (continuous_const.mul continuous_id),
      (hslabc ε hε).comp (continuous_const.mul continuous_id)⟩)
    (fun ε hε P => ⟨(hbd ε hε _).1, (hbd ε hε _).2, (hbd ε hε _).1, (hbd ε hε _).2⟩)
    hlimp hlimm
  refine hdom.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : 0 < ε := hε
  rw [hexact ε hε0]
  have hpos : ε * Real.exp (-geo.height / ε) * Z ε ≠ 0 :=
    (mul_pos (mul_pos hε0 (Real.exp_pos _)) (hZpos ε hε0)).ne'
  rw [mul_div_cancel_left₀ _ hpos]

end Cusp

end GKEK.Internal.Cusp

end
