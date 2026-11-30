/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.PowerMin
public import GeometricKineticEK.Helper.Examples.WellMass.CorEkPowerHalfLowerBound

/-!
# Rescaled integrand for a power well
-/

@[expose] public section

open Filter Topology MeasureTheory

noncomputable section

namespace GKEK.Internal.Examples.WellMass

variable {d : ℕ}

private def corEkPowerDiagonal (a : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun x j := a j * x j
  map_add' x y := by ext j; simp [mul_add]
  map_smul' r x := by
    ext j
    change a j * (r * x j) = r * (a j * x j)
    ring

private lemma corEkPowerDiagonal_det (a : Fin d → ℝ) :
    LinearMap.det (corEkPowerDiagonal a) = ∏ j, a j := by
  have hmat : LinearMap.toMatrix' (corEkPowerDiagonal a) = Matrix.diagonal a := by
    ext i j
    simp [LinearMap.toMatrix'_apply, corEkPowerDiagonal, Pi.single_apply, Matrix.diagonal]
  rw [← LinearMap.det_toMatrix', hmat, Matrix.det_diagonal]

private def corEkPowerLpEquiv : GKEK.Pos d ≃ₗ[ℝ] (Fin d → ℝ) :=
  WithLp.linearEquiv 2 ℝ (Fin d → ℝ)

private def corEkPowerScaleLinear (a : Fin d → ℝ) : GKEK.Pos d →ₗ[ℝ] GKEK.Pos d :=
  (corEkPowerLpEquiv).symm.toLinearMap.comp
    ((corEkPowerDiagonal a).comp corEkPowerLpEquiv.toLinearMap)

private def corEkPowerScaleCLM (a : Fin d → ℝ) : GKEK.Pos d →L[ℝ] GKEK.Pos d :=
  (corEkPowerScaleLinear a).toContinuousLinearMap

private lemma corEkPowerScaleCLM_apply (a : Fin d → ℝ) (z : GKEK.Pos d) :
    corEkPowerScaleCLM a z = WithLp.toLp 2 (fun j => a j * WithLp.ofLp z j) := by
  ext j
  rfl

private lemma corEkPowerScaleCLM_det (a : Fin d → ℝ) :
    (corEkPowerScaleCLM a).det = ∏ j, a j := by
  change LinearMap.det (corEkPowerScaleLinear a) = _
  calc
    _ = LinearMap.det (corEkPowerDiagonal a) := by
      dsimp [corEkPowerScaleLinear]
      simpa only [LinearEquiv.symm_symm, LinearMap.comp_assoc] using
        (LinearMap.det_conj (corEkPowerDiagonal a) corEkPowerLpEquiv.symm)
    _ = ∏ j, a j := corEkPowerDiagonal_det a

private lemma corEkPowerCoordScale (ε βx : ℝ) (hε : 0 < ε) (hβ : 1 ≤ βx)
    (x : ℝ) :
    |ε ^ βx⁻¹ * x| ^ βx = ε * |x| ^ βx := by
  have hβpos : 0 < βx := lt_of_lt_of_le zero_lt_one hβ
  have hp : (ε ^ βx⁻¹) ^ βx = ε := by
    calc
      (ε ^ βx⁻¹) ^ βx = ε ^ (βx⁻¹ * βx) := (Real.rpow_mul hε.le _ _).symm
      _ = ε ^ (1 : ℝ) := by rw [inv_mul_cancel₀ hβpos.ne']
      _ = ε := Real.rpow_one _
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hε _), Real.mul_rpow
    (le_of_lt (Real.rpow_pos_of_pos hε _)) (abs_nonneg x), hp]

private lemma corEkPowerPhiScale (c β : Fin d → ℝ) (hβ : ∀ j, 1 ≤ β j)
    (ε : ℝ) (hε : 0 < ε) (z : GKEK.Pos d) :
    (∑ j, c j * |WithLp.ofLp (WithLp.toLp 2
        (fun j => ε ^ ((β j)⁻¹) * WithLp.ofLp z j)) j| ^ β j) / ε =
      ∑ j, c j * |WithLp.ofLp z j| ^ β j := by
  have hsum :
      (∑ j, c j * |ε ^ ((β j)⁻¹) * WithLp.ofLp z j| ^ β j) =
        ε * ∑ j, c j * |WithLp.ofLp z j| ^ β j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [corEkPowerCoordScale ε (β j) hε (hβ j)]
    ring
  simpa only [WithLp.ofLp_toLp] using (div_eq_iff hε.ne').2 (by rw [hsum]; ring)

private def corEkPowerRescale (ε : ℝ) (β : Fin d → ℝ) (z : GKEK.Pos d) : GKEK.Pos d :=
  corEkPowerScaleCLM (fun j => ε ^ ((β j)⁻¹)) z

private lemma corEkPowerRescale_eq (ε : ℝ) (β : Fin d → ℝ) (z : GKEK.Pos d) :
    corEkPowerRescale ε β z = WithLp.toLp 2
      (fun j => ε ^ ((β j)⁻¹) * WithLp.ofLp z j) := by
  exact corEkPowerScaleCLM_apply _ _

private lemma corEkPowerEquiv_symm_apply (x : Fin d → ℝ) :
    (EuclideanSpace.equiv (Fin d) ℝ).symm x = WithLp.toLp 2 x := by
  ext j
  rfl

private lemma corEkPowerRescale_tendsto (β : Fin d → ℝ) (hβ : ∀ j, 1 ≤ β j)
    (z : GKEK.Pos d) :
    Tendsto (fun ε : ℝ => corEkPowerRescale ε β z) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hcoord : ∀ j : Fin d,
      Tendsto (fun ε : ℝ => ε ^ ((β j)⁻¹) * WithLp.ofLp z j)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    intro j
    have hpow : Tendsto (fun ε : ℝ => ε ^ ((β j)⁻¹)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hexppos : 0 < (β j)⁻¹ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (hβ j))
      have hexp : 0 ≤ (β j)⁻¹ := le_of_lt hexppos
      have h' := (Real.continuousAt_rpow_const 0 _ (Or.inr hexp)).tendsto.comp hid
      convert h' using 1
      · ext ε
        rfl
      · simp only [Real.zero_rpow (ne_of_gt hexppos)]
    simpa only [mul_zero, zero_mul] using
      (hpow.mul (tendsto_const_nhds : Tendsto (fun _ : ℝ => WithLp.ofLp z j)
        (𝓝[>] (0 : ℝ)) (𝓝 (WithLp.ofLp z j))))
  have hpi : Tendsto
      (fun ε : ℝ => fun j : Fin d => ε ^ ((β j)⁻¹) * WithLp.ofLp z j)
      (𝓝[>] (0 : ℝ)) (𝓝 (fun _ : Fin d => (0 : ℝ))) := tendsto_pi_nhds.mpr hcoord
  have hcont := ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.tendsto
    (0 : Fin d → ℝ)).comp hpi
  have heq : (fun ε : ℝ => corEkPowerRescale ε β z) =
      fun ε => WithLp.toLp 2 (fun j => ε ^ ((β j)⁻¹) * WithLp.ofLp z j) := by
    funext ε
    exact corEkPowerRescale_eq ε β z
  rw [heq]
  convert hcont using 1
  · funext ε
    exact corEkPowerEquiv_symm_apply _
  · simp

private lemma corEkPowerScaleCLM_injective (a : Fin d → ℝ) (ha : ∀ j, a j ≠ 0) :
    Function.Injective (corEkPowerScaleCLM a) := by
  intro x y hxy
  apply (EuclideanSpace.equiv (Fin d) ℝ).injective
  ext j
  have hcoord : a j * WithLp.ofLp x j = a j * WithLp.ofLp y j := by
    have hcoord := congrArg (fun w : GKEK.Pos d => WithLp.ofLp w j) hxy
    simpa only [corEkPowerScaleCLM_apply, WithLp.ofLp_toLp] using hcoord
  exact (mul_left_cancel₀ (ha j)) hcoord

private lemma corEkPowerAffineImage (qa : GKEK.Pos d) (a : Fin d → ℝ)
    (ha : ∀ j, a j ≠ 0) (r : ℝ) :
    (fun z : GKEK.Pos d => corEkPowerScaleCLM a z + qa) ''
      {z | ‖corEkPowerScaleCLM a z‖ < r} = Metric.ball qa r := by
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    change ‖corEkPowerScaleCLM a z‖ < r at hz
    change dist (corEkPowerScaleCLM a z + qa) qa < r
    simpa only [dist_eq_norm, add_sub_cancel_right] using hz
  · intro hq
    change dist q qa < r at hq
    have hdist : ‖q - qa‖ < r := by simpa only [dist_eq_norm] using hq
    let z : GKEK.Pos d := WithLp.toLp 2
      (fun j => (a j)⁻¹ * WithLp.ofLp (q - qa) j)
    have hzscale : corEkPowerScaleCLM a z = q - qa := by
      ext j
      simp only [corEkPowerScaleCLM_apply, WithLp.ofLp_toLp, z]
      field_simp [ha j]
    refine ⟨z, ?_, ?_⟩
    · change ‖corEkPowerScaleCLM a z‖ < r
      rw [hzscale]
      exact hdist
    · change corEkPowerScaleCLM a z + qa = q
      rw [hzscale]
      exact sub_add_cancel q qa

private lemma corEkPowerRescaledIntegral (U : GKEK.Pos d → ℝ) (hU : Continuous U)
    (qa : GKEK.Pos d)
    (β : Fin d → ℝ) (r ε : ℝ) (hε : 0 < ε) :
    (∫ q in Metric.ball qa r, Real.exp (-U q / ε)) =
      ε ^ (∑ j, (β j)⁻¹) * Real.exp (-U qa / ε) *
        ∫ z : GKEK.Pos d,
          (if ‖corEkPowerRescale ε β z‖ < r then
            Real.exp (-(U (qa + corEkPowerRescale ε β z) - U qa) / ε) else 0) := by
  let a : Fin d → ℝ := fun j => ε ^ ((β j)⁻¹)
  let A : GKEK.Pos d →L[ℝ] GKEK.Pos d := corEkPowerScaleCLM a
  let S : Set (GKEK.Pos d) := {z | ‖A z‖ < r}
  let F : GKEK.Pos d → GKEK.Pos d := fun z => A z + qa
  have ha : ∀ j, a j ≠ 0 := by
    intro j
    dsimp [a]
    exact (Real.rpow_pos_of_pos hε _).ne'
  have hS : MeasurableSet S := by
    dsimp [S]
    exact isOpen_lt (continuous_norm.comp A.continuous) continuous_const |>.measurableSet
  have hF' : ∀ z ∈ S, HasFDerivWithinAt F A S z := by
    intro z hz
    have hderiv : HasFDerivAt (fun z => A z + qa) A z :=
      (A.hasFDerivAt (x := z)).add_const qa
    simpa only [F] using hderiv.hasFDerivWithinAt
  have hFinj : Set.InjOn F S := by
    intro x hx y hy hxy
    have hA : A x = A y := add_right_cancel hxy
    exact corEkPowerScaleCLM_injective a ha hA
  have hImage : F '' S = Metric.ball qa r := by
    simpa only [F, S, A] using corEkPowerAffineImage qa a ha r
  have hdetA : |A.det| = ε ^ (∑ j, (β j)⁻¹) := by
    dsimp [A, a]
    rw [corEkPowerScaleCLM_det, abs_of_pos]
    · simpa using (Real.rpow_sum_of_pos hε (fun j : Fin d => (β j)⁻¹) Finset.univ).symm
    · exact Finset.prod_pos fun j hj => Real.rpow_pos_of_pos hε _
  have hA : ∀ z, A z = corEkPowerRescale ε β z := by intro z; rfl
  have hexp (z : GKEK.Pos d) :
      Real.exp (-U (F z) / ε) = Real.exp (-U qa / ε) *
        Real.exp (-(U (qa + A z) - U qa) / ε) := by
    change Real.exp (-U (A z + qa) / ε) = _
    rw [add_comm]
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have hGcont : Continuous (fun q => Real.exp (-U q / ε)) :=
    Real.continuous_exp.comp (hU.neg.div_const ε)
  have hG : IntegrableOn (fun q => Real.exp (-U q / ε)) (F '' S) volume := by
    rw [hImage]
    exact (hGcont.continuousOn.integrableOn_compact (isCompact_closedBall qa r)).mono_set
      Metric.ball_subset_closedBall
  have hweighted :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      (μ := volume) hS hF' hFinj (fun q => Real.exp (-U q / ε))).1 hG
  have hfactor : IsUnit (|A.det| * Real.exp (-U qa / ε)) := by
    rw [hdetA]
    exact (mul_ne_zero (Real.rpow_pos_of_pos hε _).ne' (Real.exp_ne_zero _)).isUnit
  have hcentered : IntegrableOn
      (fun z => Real.exp (-(U (qa + A z) - U qa) / ε)) S volume := by
    apply (integrable_const_mul_iff hfactor _).1
    simpa only [IntegrableOn, smul_eq_mul, hexp, mul_assoc] using hweighted
  have _hzeroExt := hcentered.integrable_indicator hS
  have hchange := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := volume) hS hF' hFinj (fun q => Real.exp (-U q / ε))
  rw [hImage] at hchange
  calc
    _ = ∫ z in S, |A.det| * Real.exp (-U (F z) / ε) := by
      simpa only [smul_eq_mul] using hchange
    _ = ∫ z in S, ε ^ (∑ j, (β j)⁻¹) *
          (Real.exp (-U qa / ε) * Real.exp (-(U (qa + A z) - U qa) / ε)) := by
      rw [hdetA]
      congr 1
      funext z
      rw [hexp]
    _ = ε ^ (∑ j, (β j)⁻¹) * Real.exp (-U qa / ε) *
          ∫ z : GKEK.Pos d,
            (if ‖corEkPowerRescale ε β z‖ < r then
              Real.exp (-(U (qa + corEkPowerRescale ε β z) - U qa) / ε) else 0) := by
      rw [← integral_indicator hS]
      have hind : S.indicator (fun z => ε ^ (∑ j, (β j)⁻¹) *
          (Real.exp (-U qa / ε) * Real.exp (-(U (qa + A z) - U qa) / ε))) =
          fun z => (ε ^ (∑ j, (β j)⁻¹) * Real.exp (-U qa / ε)) *
            (if z ∈ S then Real.exp (-(U (qa + A z) - U qa) / ε) else 0) := by
        funext z
        by_cases hz : z ∈ S
        · simp only [Set.indicator, hz, ite_true]
          ring
        · simp only [Set.indicator, hz, ite_false]
          ring
      rw [hind, integral_const_mul]
      congr 1

private lemma corEkPowerPotentialQuotientTendsto (U : GKEK.Pos d → ℝ)
    (qa : GKEK.Pos d) (c β : Fin d → ℝ)
    (hP : GKEK.PowerMin U qa c β) (z : GKEK.Pos d) :
    Tendsto (fun ε : ℝ =>
      (U (qa + corEkPowerRescale ε β z) - U qa) / ε)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑ j, c j * |WithLp.ofLp z j| ^ β j)) := by
  rcases hP with ⟨hc, hβ, hlittle⟩
  let ψ : GKEK.Pos d → ℝ := fun y => ∑ j, |WithLp.ofLp y j| ^ β j
  let φ : GKEK.Pos d → ℝ := fun y => ∑ j, c j * |WithLp.ofLp y j| ^ β j
  let R : GKEK.Pos d → ℝ := fun y => U (qa + y) - U qa - φ y
  change R =o[𝓝 0] ψ at hlittle
  have hD := corEkPowerRescale_tendsto β hβ z
  have hcomp := hlittle.comp_tendsto hD
  by_cases hz : z = 0
  · subst z
    have hφ0 : φ 0 = 0 := by
      dsimp [φ]
      apply Finset.sum_eq_zero
      intro j hj
      simp [Real.zero_rpow (ne_of_gt (lt_of_lt_of_le zero_lt_one (hβ j)))]
    have heq : (fun ε : ℝ =>
        (U (qa + corEkPowerRescale ε β 0) - U qa) / ε) =ᶠ[𝓝[>] (0 : ℝ)]
        fun _ : ℝ => φ 0 := by
      filter_upwards [@self_mem_nhdsWithin ℝ _ 0 (Set.Ioi 0)] with ε hε
      have hzero : corEkPowerRescale ε β (0 : GKEK.Pos d) = 0 := by
        ext j
        rw [corEkPowerRescale_eq]
        simp
      rw [hzero, hφ0]
      simp
    have hconst : Tendsto (fun _ : ℝ => φ 0) (𝓝[>] (0 : ℝ)) (𝓝 (φ 0)) :=
      tendsto_const_nhds
    exact Filter.Tendsto.congr' heq.symm hconst
  · have hzcoord : ∃ j, WithLp.ofLp z j ≠ 0 := by
      by_contra hnot
      push Not at hnot
      apply hz
      ext j
      simpa using hnot j
    obtain ⟨j, hj⟩ := hzcoord
    have hψpos : 0 < ψ z := by
      have hterm : 0 < |WithLp.ofLp z j| ^ β j :=
        Real.rpow_pos_of_pos (abs_pos.mpr hj) _
      have hle : |WithLp.ofLp z j| ^ β j ≤ ψ z := by
        dsimp [ψ]
        exact Finset.single_le_sum (f := fun i => |WithLp.ofLp z i| ^ β i)
          (fun i hi => by positivity) (Finset.mem_univ j)
      exact lt_of_lt_of_le hterm hle
    have hψscale (ε : ℝ) (hε : 0 < ε) :
        ψ (corEkPowerRescale ε β z) / ε = ψ z := by
      simpa only [ψ, corEkPowerRescale_eq, WithLp.ofLp_toLp, one_mul] using
        (corEkPowerPhiScale (fun _ => 1) β hβ ε hε z)
    have hψD (ε : ℝ) (hε : 0 < ε) :
        ψ (corEkPowerRescale ε β z) = ε * ψ z := by
      have h := (div_eq_iff hε.ne').mp (hψscale ε hε)
      calc
        ψ (corEkPowerRescale ε β z) = ψ z * ε := h
        _ = ε * ψ z := by ring
    have hratio : Tendsto (fun ε : ℝ =>
        R (corEkPowerRescale ε β z) / ψ (corEkPowerRescale ε β z))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := hcomp.tendsto_div_nhds_zero
    have heqR : (fun ε : ℝ => R (corEkPowerRescale ε β z) / ε) =ᶠ[𝓝[>] (0 : ℝ)]
        fun ε => (R (corEkPowerRescale ε β z) /
          ψ (corEkPowerRescale ε β z)) * ψ z := by
      filter_upwards [@self_mem_nhdsWithin ℝ _ 0 (Set.Ioi 0)] with ε hε
      rw [hψD ε hε]
      field_simp [hε.ne', hψpos.ne']
    have hRdiv : Tendsto (fun ε : ℝ => R (corEkPowerRescale ε β z) / ε)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hmul := hratio.mul (tendsto_const_nhds : Tendsto (fun _ : ℝ => ψ z)
        (𝓝[>] (0 : ℝ)) (𝓝 (ψ z)))
      simpa only [zero_mul] using Filter.Tendsto.congr' heqR.symm hmul
    have hφscale (ε : ℝ) (hε : 0 < ε) :
        φ (corEkPowerRescale ε β z) / ε = φ z := by
      simpa only [φ, corEkPowerRescale_eq, WithLp.ofLp_toLp] using
        (corEkPowerPhiScale c β hβ ε hε z)
    have heqPot : (fun ε : ℝ =>
        (U (qa + corEkPowerRescale ε β z) - U qa) / ε) =ᶠ[𝓝[>] (0 : ℝ)]
        fun ε => φ z + R (corEkPowerRescale ε β z) / ε := by
      filter_upwards [@self_mem_nhdsWithin ℝ _ 0 (Set.Ioi 0)] with ε hε
      calc
        (U (qa + corEkPowerRescale ε β z) - U qa) / ε =
            (φ (corEkPowerRescale ε β z) + R (corEkPowerRescale ε β z)) / ε := by
              simp only [R, φ]
              ring
        _ = φ (corEkPowerRescale ε β z) / ε +
            R (corEkPowerRescale ε β z) / ε := by rw [add_div]
        _ = φ z + R (corEkPowerRescale ε β z) / ε := by rw [hφscale ε hε]
    have hsum : Tendsto (fun ε : ℝ => φ z + R (corEkPowerRescale ε β z) / ε)
        (𝓝[>] (0 : ℝ)) (𝓝 (φ z)) := by
      simpa using (tendsto_const_nhds.add hRdiv)
    have hpot := Filter.Tendsto.congr' heqPot.symm hsum
    simpa only [φ] using hpot

private lemma corEkPowerPointwiseLimit (U : GKEK.Pos d → ℝ) (qa : GKEK.Pos d)
    (c β : Fin d → ℝ) (hP : GKEK.PowerMin U qa c β)
    (r : ℝ) (hr : 0 < r) (z : GKEK.Pos d) :
    Tendsto (fun ε : ℝ =>
      if ‖corEkPowerRescale ε β z‖ < r then
        Real.exp (-(U (qa + corEkPowerRescale ε β z) - U qa) / ε) else 0)
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.exp (-(∑ j, c j * |WithLp.ofLp z j| ^ β j)))) := by
  have hβ : ∀ j, 1 ≤ β j := hP.2.1
  have hD := corEkPowerRescale_tendsto β hβ z
  have hinside : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      corEkPowerRescale ε β z ∈ Metric.ball (0 : GKEK.Pos d) r :=
    hD.eventually (Metric.ball_mem_nhds 0 hr)
  have hpot := corEkPowerPotentialQuotientTendsto U qa c β hP z
  have hneg : Tendsto (fun ε : ℝ =>
      -(U (qa + corEkPowerRescale ε β z) - U qa) / ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (-(∑ j, c j * |WithLp.ofLp z j| ^ β j))) := by
    have heq : (fun ε : ℝ =>
        -(U (qa + corEkPowerRescale ε β z) - U qa) / ε) =ᶠ[𝓝[>] (0 : ℝ)]
        fun ε => -((U (qa + corEkPowerRescale ε β z) - U qa) / ε) := by
      filter_upwards [@self_mem_nhdsWithin ℝ _ 0 (Set.Ioi 0)] with ε hε
      ring
    exact Filter.Tendsto.congr' heq.symm hpot.neg
  have hexp : Tendsto (fun ε : ℝ =>
      Real.exp (-(U (qa + corEkPowerRescale ε β z) - U qa) / ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (-(∑ j, c j * |WithLp.ofLp z j| ^ β j)))) := by
    exact Filter.Tendsto.congr' (Filter.Eventually.of_forall fun _ => rfl)
      (Real.continuous_exp.continuousAt.tendsto.comp hneg)
  have heq : (fun ε : ℝ =>
      if ‖corEkPowerRescale ε β z‖ < r then
        Real.exp (-(U (qa + corEkPowerRescale ε β z) - U qa) / ε) else 0) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε => Real.exp (-(U (qa + corEkPowerRescale ε β z) - U qa) / ε) := by
    filter_upwards [hinside] with ε hε
    have hn : ‖corEkPowerRescale ε β z‖ < r := by
      simpa only [Metric.mem_ball, dist_zero_right] using hε
    simp only [hn, ite_true]
  exact Filter.Tendsto.congr' heq.symm hexp

/-- The rescaled integrand step in the proof of Corollary (cor:ek-power): after the anisotropic
change of variables, the local Gibbs integral has an explicit zero-extended integrand, a
power-profile majorant, and the stated pointwise limit. -/
theorem corEkPowerRescaledIntegrand {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU : LocallyLipschitz U) (qa : GKEK.Pos d) (c β : Fin d → ℝ)
    (hP : GKEK.PowerMin U qa c β) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ y : GKEK.Pos d, ‖y‖ < δ →
        (1 / 2) * (∑ j, c j * |WithLp.ofLp y j| ^ β j) ≤ U (qa + y) - U qa) ∧
      ∀ r : ℝ, 0 < r → r < δ →
        let σ := ∑ j, (β j)⁻¹
        let D := fun (ε : ℝ) (z : GKEK.Pos d) =>
          WithLp.toLp 2 (fun j => ε ^ ((β j)⁻¹) * WithLp.ofLp z j)
        let f := fun (ε : ℝ) (z : GKEK.Pos d) =>
          if ‖D ε z‖ < r then
            Real.exp (-(U (qa + D ε z) - U qa) / ε) else 0
        (∀ ε : ℝ, 0 < ε →
          ((∫ q in Metric.ball qa r, Real.exp (-U q / ε)) =
            ε ^ σ * Real.exp (-U qa / ε) * ∫ z : GKEK.Pos d, f ε z ∧
            ∀ z, 0 ≤ f ε z ∧
              f ε z ≤ Real.exp (-(1 / 2) * ∑ j, c j * |WithLp.ofLp z j| ^ β j))) ∧
        ∀ z, Tendsto (fun ε : ℝ => f ε z) (𝓝[>] (0 : ℝ))
          (𝓝 (Real.exp (-(∑ j, c j * |WithLp.ofLp z j| ^ β j)))) := by
  obtain ⟨δ, hδ, hhalf⟩ := corEkPowerHalfLowerBound U qa c β hP
  refine ⟨δ, hδ, hhalf, ?_⟩
  intro r hr hrδ
  dsimp only
  constructor
  · intro ε hε
    constructor
    · simpa only [corEkPowerRescale_eq] using
        (corEkPowerRescaledIntegral U hU.continuous qa β r ε hε)
    · intro z
      constructor
      · by_cases hz : ‖WithLp.toLp 2
            (fun j => ε ^ ((β j)⁻¹) * WithLp.ofLp z j)‖ < r
        · simp only [hz, ite_true]
          positivity
        · simp only [hz, ite_false]
          positivity
      · by_cases hz : ‖WithLp.toLp 2
            (fun j => ε ^ ((β j)⁻¹) * WithLp.ofLp z j)‖ < r
        · simp only [hz, ite_true]
          have hyδ : ‖WithLp.toLp 2
              (fun j => ε ^ ((β j)⁻¹) * WithLp.ofLp z j)‖ < δ := lt_trans hz hrδ
          have hlow := hhalf (WithLp.toLp 2
            (fun j => ε ^ ((β j)⁻¹) * WithLp.ofLp z j)) hyδ
          have hscale := corEkPowerPhiScale c β hP.2.1 ε hε z
          have hineq : (1 / 2) * (∑ j, c j * |WithLp.ofLp z j| ^ β j) ≤
              (U (qa + WithLp.toLp 2
                (fun j => ε ^ ((β j)⁻¹) * WithLp.ofLp z j)) - U qa) / ε := by
            calc
              (1 / 2) * (∑ j, c j * |WithLp.ofLp z j| ^ β j) =
                  (1 / 2) * ((∑ j, c j * |WithLp.ofLp
                    (WithLp.toLp 2 (fun j => ε ^ ((β j)⁻¹) * WithLp.ofLp z j)) j| ^ β j) / ε) := by
                      rw [hscale]
              _ = ((1 / 2) * (∑ j, c j * |WithLp.ofLp
                    (WithLp.toLp 2 (fun j => ε ^ ((β j)⁻¹) * WithLp.ofLp z j)) j| ^ β j)) / ε := by
                ring
              _ ≤ (U (qa + WithLp.toLp 2
                    (fun j => ε ^ ((β j)⁻¹) * WithLp.ofLp z j)) - U qa) / ε :=
                  div_le_div_of_nonneg_right hlow hε.le
          exact Real.exp_le_exp.mpr (by
            simpa only [neg_div, neg_mul] using neg_le_neg hineq)
        · simp only [hz, ite_false]
          positivity
  · intro z
    simpa only [corEkPowerRescale_eq] using
      (corEkPowerPointwiseLimit U qa c β hP r hr z)

end GKEK.Internal.Examples.WellMass

end
