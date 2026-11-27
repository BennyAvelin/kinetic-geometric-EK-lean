/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.Defs
public import GeometricKineticEK.Helper.Std.StdLipschitzLineSections

/-!
# Variation of the kinetic Cauchy--Schwarz Gibbs weight
-/

@[expose] public section

open MeasureTheory Set
open scoped Topology

namespace GKEK.Internal.Diffusive

private theorem kineticCsHamLocallyLipschitz {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) : LocallyLipschitz (GKEK.ham U) := by
  have hqLip : LocallyLipschitz (fun x : GKEK.Phase d => x.q) := by
    let L : GKEK.Phase d →L[ℝ] GKEK.Pos d := WithLp.fstL 2 ℝ _ _
    have hL : LocallyLipschitz (fun x : GKEK.Phase d => L x) :=
      L.lipschitzWith.locallyLipschitz
    simpa [L, GKEK.Phase.q] using hL
  have hpLip : LocallyLipschitz (fun x : GKEK.Phase d => x.p) := by
    let L : GKEK.Phase d →L[ℝ] GKEK.Pos d := WithLp.sndL 2 ℝ _ _
    have hL : LocallyLipschitz (fun x : GKEK.Phase d => L x) :=
      L.lipschitzWith.locallyLipschitz
    simpa [L, GKEK.Phase.p] using hL
  have hnorm : LipschitzWith 1 (fun p : GKEK.Pos d => ‖p‖) :=
    LipschitzWith.of_dist_le_mul fun p q => by
      rw [Real.dist_eq]
      simpa [dist_eq_norm] using abs_norm_sub_norm_le p q
  have hkineticLip : LocallyLipschitz (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) := by
    have hnormLip := hnorm.locallyLipschitz.comp hpLip
    have hsquare : ContDiff ℝ 1 (fun t : ℝ => t ^ 2) := by fun_prop
    have hdivide : ContDiff ℝ 1 (fun t : ℝ => t / 2) := by fun_prop
    simpa [Function.comp_def] using
      hdivide.locallyLipschitz.comp (hsquare.locallyLipschitz.comp hnormLip)
  change LocallyLipschitz (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
  exact (hUlip.comp hqLip).add hkineticLip

private theorem kineticCsRemainderLocallyLipschitz {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar : ℝ) (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (hgconv : ConvexOn ℝ Set.univ g) (hGconv : ConvexOn ℝ Set.univ G) :
    LocallyLipschitz (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
      GKEK.ham U (z + P (WithLp.toLp 2 c)) - (Hstar - g c.1 + G c.2)) := by
  let E := EuclideanSpace ℝ (Fin (2 * d - 1))
  have hhamLip := kineticCsHamLocallyLipschitz U hUlip
  have hchartLip : LocallyLipschitz (fun c : ℝ × E => z + P (WithLp.toLp 2 c)) := by
    let L : (ℝ × E) →L[ℝ] GKEK.Phase d :=
      P.toContinuousLinearMap.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap
    have hL : LocallyLipschitz (fun c : ℝ × E => z + L c) :=
      (LocallyLipschitz.const z).add L.lipschitzWith.locallyLipschitz
    simpa [L, WithLp.prodContinuousLinearEquiv_symm_apply] using hL
  have hfst : LocallyLipschitz (fun c : ℝ × E => c.1) := by
    exact (show ContDiff ℝ 1 (fun c : ℝ × E => c.1) by fun_prop).locallyLipschitz
  have hsnd : LocallyLipschitz (fun c : ℝ × E => c.2) := by
    exact (show ContDiff ℝ 1 (fun c : ℝ × E => c.2) by fun_prop).locallyLipschitz
  have hgLip : LocallyLipschitz (fun c : ℝ × E => g c.1) :=
    hgconv.locallyLipschitz.comp hfst
  have hGLip : LocallyLipschitz (fun c : ℝ × E => G c.2) :=
    hGconv.locallyLipschitz.comp hsnd
  change LocallyLipschitz (fun c : ℝ × E =>
    GKEK.ham U (z + P (WithLp.toLp 2 c)) - (Hstar - g c.1 + G c.2))
  exact (hhamLip.comp hchartLip).sub
    ((LocallyLipschitz.const Hstar).sub hgLip |>.add hGLip)

private theorem kineticCsExponentialVariation (ε c : ℝ) (hε : 0 < ε)
    (w : ℝ → ℝ) (hw : LocallyLipschitz w) (s : ℝ) :
    |Real.exp (-(c + w s) / ε) - Real.exp (-(c + w 0) / ε)| ≤
      ε⁻¹ * ∫ t in Set.Icc (min 0 s) (max 0 s),
        Real.exp (-(c + w t) / ε) * |deriv w t| := by
  let F : ℝ → ℝ := fun t => Real.exp (-(c + w t) / ε)
  let a := min 0 s
  let b := max 0 s
  have hab : a ≤ b := by
    dsimp [a, b]
    exact min_le_max
  have houter : ContDiff ℝ 1 (fun r : ℝ => Real.exp (-(c + r) / ε)) := by
    fun_prop
  have hFloc : LocallyLipschitz F := by
    simpa [F, Function.comp_def] using houter.locallyLipschitz.comp hw
  have hWlipOn : LocallyLipschitzOn (uIcc a b) w :=
    (locallyLipschitzOn_univ.mpr hw).mono (by simp)
  have hFlipOn : LocallyLipschitzOn (uIcc a b) F :=
    (locallyLipschitzOn_univ.mpr hFloc).mono (by simp)
  obtain ⟨KW, hKW⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    isCompact_uIcc hWlipOn
  obtain ⟨KF, hKF⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    isCompact_uIcc hFlipOn
  have hWAC : AbsolutelyContinuousOnInterval w a b := by
    simpa [Set.uIcc_of_le hab] using hKW.absolutelyContinuousOnInterval
  have hFAC : AbsolutelyContinuousOnInterval F a b := by
    simpa [Set.uIcc_of_le hab] using hKF.absolutelyContinuousOnInterval
  have hFderivInt : IntegrableOn (deriv F) (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hFAC.intervalIntegrable_deriv
  have hFcont : ContinuousOn F (uIcc a b) := by
    exact hFloc.continuous.continuousOn
  have hprodInterval : IntervalIntegrable
      (fun t => F t * |deriv w t|) volume a b := by
    simpa only [mul_comm] using hWAC.intervalIntegrable_deriv.abs.continuousOn_mul hFcont
  have hscaledInterval : IntervalIntegrable
      (fun t => ε⁻¹ * (F t * |deriv w t|)) volume a b :=
    hprodInterval.const_mul ε⁻¹
  have hscaledInt : IntegrableOn
      (fun t => ε⁻¹ * (F t * |deriv w t|)) (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hscaledInterval
  have hdiffw : ∀ᵐ t ∂volume, DifferentiableAt ℝ w t := by
    filter_upwards [hw.locallyLipschitzOn.ae_differentiableAt_of_mem
      (μ := volume) isOpen_univ] with t ht
    exact ht (Set.mem_univ t)
  have hdiffw' : ∀ᵐ t ∂(volume.restrict (Ioc a b)), DifferentiableAt ℝ w t := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hdiffw] with t ht _
    exact ht
  have hderivFormula : ∀ᵐ t ∂(volume.restrict (Ioc a b)),
      |deriv F t| = ε⁻¹ * (F t * |deriv w t|) := by
    filter_upwards [hdiffw'] with t ht
    have hwat : HasDerivAt w (deriv w t) t := ht.hasDerivAt
    have hinner : HasDerivAt (fun x : ℝ => -(c + w x) / ε)
        (-(deriv w t) / ε) t := by
      convert ((hasDerivAt_const t c).add hwat).neg.div_const ε using 1
      simp [div_eq_mul_inv, mul_comm]
    have hFat := (Real.hasDerivAt_exp (-(c + w t) / ε)).comp t hinner
    have hFderiv : deriv F t = F t * (-(deriv w t) / ε) := by
      change deriv (fun x : ℝ => Real.exp (-(c + w x) / ε)) t = _
      exact hFat.deriv
    rw [hFderiv]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_neg, abs_of_pos hε]
    simp [F, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  have hmono : ∫ t in Ioc a b, |deriv F t| ∂volume ≤
      ∫ t in Ioc a b, ε⁻¹ * (F t * |deriv w t|) ∂volume := by
    apply MeasureTheory.integral_mono_ae hFderivInt.norm hscaledInt
    filter_upwards [hderivFormula] with t ht
    exact ht.le
  have hFTC : ∫ t in Ioc a b, deriv F t ∂volume = F b - F a := by
    rw [← intervalIntegral.integral_of_le hab]
    exact hFAC.integral_deriv_eq_sub
  have hAbs : |∫ t in Ioc a b, deriv F t ∂volume| ≤
      ∫ t in Ioc a b, |deriv F t| ∂volume := by
    rw [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab]
    exact intervalIntegral.abs_integral_le_integral_abs hab
  have hbound : |F b - F a| ≤
      ε⁻¹ * ∫ t in Icc a b, F t * |deriv w t| := by
    calc
      |F b - F a| = |∫ t in Ioc a b, deriv F t ∂volume| := by rw [hFTC]
      _ ≤ ∫ t in Ioc a b, |deriv F t| ∂volume := hAbs
      _ ≤ ∫ t in Ioc a b, ε⁻¹ * (F t * |deriv w t|) ∂volume := hmono
      _ = ε⁻¹ * ∫ t in Icc a b, F t * |deriv w t| ∂volume := by
        rw [integral_const_mul, integral_Icc_eq_integral_Ioc]
  have habs : |F s - F 0| = |F b - F a| := by
    by_cases hs : 0 ≤ s
    · simp [a, b, hs]
    · have hs' : s ≤ 0 := le_of_not_ge hs
      rw [abs_sub_comm]
      simp [a, b, hs']
  calc
    |Real.exp (-(c + w s) / ε) - Real.exp (-(c + w 0) / ε)| = |F s - F 0| := by simp [F]
    _ = |F b - F a| := habs
    _ ≤ ε⁻¹ * ∫ t in Icc a b, F t * |deriv w t| := hbound
    _ = ε⁻¹ * ∫ t in Icc (min 0 s) (max 0 s),
          Real.exp (-(c + w t) / ε) * |deriv w t| := by simp [a, b, F]

private theorem kineticCsConvexProfileBound {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g)
    (hg0 : g 0 = 0) (hgNonneg : ∀ s, 0 ≤ g s) {s δ : ℝ} (hgs : g s < 2 * δ) :
    ∀ t ∈ Set.Icc (min 0 s) (max 0 s), g t < 2 * δ := by
  intro t ht
  by_cases hs : s = 0
  · subst s
    have ht0 : t = 0 := by simpa using ht
    simpa [ht0] using hgs
  · have hcoeff (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
        g ( (1 - r) • (0 : ℝ) + r • s) ≤ max (g 0) (g s) :=
      hg.le_on_segment' (by simp) (by simp) (by linarith) hr0 (by ring)
    by_cases hspos : 0 < s
    · have ht' : t ∈ Set.Icc (0 : ℝ) s := by
        simpa [min_eq_left hspos.le, max_eq_right hspos.le] using ht
      let r := t / s
      have hr0 : 0 ≤ r := div_nonneg ht'.1 (le_of_lt hspos)
      have hr1 : r ≤ 1 := (div_le_one hspos).2 ht'.2
      have hrepr : (1 - r) • (0 : ℝ) + r • s = t := by
        dsimp [r]
        field_simp [ne_of_gt hspos]
        ring
      have hle := hcoeff r hr0 hr1
      rw [hrepr, hg0, max_eq_right (hgNonneg s)] at hle
      exact lt_of_le_of_lt hle hgs
    · have hsneg : s < 0 := lt_of_le_of_ne (le_of_not_gt hspos) hs
      have ht' : t ∈ Set.Icc s 0 := by
        simpa [min_eq_right (le_of_lt hsneg), max_eq_left (le_of_lt hsneg)] using ht
      let r := t / s
      have hr0 : 0 ≤ r := div_nonneg_of_nonpos ht'.2 hsneg.le
      have hr1 : r ≤ 1 := by
        apply (div_le_iff_of_neg hsneg).2
        simpa using ht'.1
      have hrepr : (1 - r) • (0 : ℝ) + r • s = t := by
        dsimp [r]
        field_simp [ne_of_lt hsneg]
        ring
      have hle := hcoeff r hr0 hr1
      rw [hrepr, hg0, max_eq_right (hgNonneg s)] at hle
      exact lt_of_le_of_lt hle hgs

private theorem kineticCsActiveProfileBound {g : ℝ → ℝ} (θ : KineticProfileCutoff)
    (hgNonneg : ∀ s, 0 ≤ g s) (δε : ℝ) (hδε : 0 < δε) (s : ℝ)
    (hactive : deriv (fun t => θ.toFun (g t / δε)) s ≠ 0) : g s < 2 * δε := by
  by_contra h
  have hgs : 2 * δε ≤ g s := le_of_not_gt h
  have hquot : 2 ≤ g s / δε := (le_div_iff₀ hδε).2 hgs
  have hzero : θ.toFun (g s / δε) = 0 := θ.zero _ hquot
  have hnonneg : ∀ t, 0 ≤ θ.toFun (g t / δε) := by
    intro t
    have ht : 0 ≤ g t / δε := div_nonneg (hgNonneg t) hδε.le
    exact (θ.range _ (Set.mem_Ici.mpr ht)).1
  have hmin : IsLocalMin (fun t => θ.toFun (g t / δε)) s := by
    change (fun _ : ℝ => θ.toFun (g s / δε)) ≤ᶠ[nhds s]
      (fun t => θ.toFun (g t / δε))
    filter_upwards [] with t
    rw [hzero]
    exact hnonneg t
  exact hactive hmin.deriv_eq_zero

/-- Equation (cp:eq:kinetic-cs-weight-variation). -/
theorem kineticCsWeightVariation {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (γ : ℝ) (hγ : 0 < γ)
    (qa qb : GKEK.Pos d) (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (Hstar a rstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY)
    (rtilde ε : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < rstar) (hε : 0 < ε)
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hIY : I =
      {s | (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle) s < 4 * rtilde} ∧
      Y = {y | (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) y < rtilde})
    (sMinus sPlus : ℝ)
    (hEnds : I = Set.Ioo sMinus sPlus ∧
      (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle) sMinus = 4 * rtilde ∧
      (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle) sPlus = 4 * rtilde)
    (theta : GKEK.Internal.Diffusive.KineticProfileCutoff) :
    let g := GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle
    let G := GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle
    let R := GKEK.Internal.Diffusive.selectedSaddleRemainder hSaddle
    let delta := GKEK.Internal.Diffusive.selectedSaddleDefectScale hSaddle
    let psi := fun s => theta.toFun (g s / delta ε)
    (∀ y ∈ Y, ∀ s ∈ I, deriv psi s ≠ 0 →
      Set.Icc (min 0 s) (max 0 s) ⊆ {t | g t < 2 * delta ε}) ∧
    (∀ y ∈ Y, ∀ s ∈ I,
      |Real.exp (-(G y + R s y) / ε) - Real.exp (-(G y + R 0 y) / ε)| ≤
        ε⁻¹ * ∫ t in Set.Icc (min 0 s) (max 0 s),
          Real.exp (-(G y + R t y) / ε) * |deriv (fun u => R u y) t|) := by
  have _ := hγ
  have _ := hScale
  have _ := hIY
  have _ := hEnds
  classical
  let g := GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle
  let G := GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle
  let R := GKEK.Internal.Diffusive.selectedSaddleRemainder hSaddle
  let delta := GKEK.Internal.Diffusive.selectedSaddleDefectScale hSaddle
  let psi := fun s => theta.toFun (g s / delta ε)
  obtain ⟨_hr₀, hgconv, hGconv, hgNonneg⟩ :=
    GKEK.Internal.Diffusive.selectedSaddleProfileAssumptions hSaddle
  have hg0 : g 0 = 0 :=
    (GKEK.Internal.Diffusive.selectedSaddleProfileTail4 hSaddle).2.1
  have hdelta : 0 < delta ε := by
    simpa [GKEK.Internal.Diffusive.saddleDefectSpec] using
      (GKEK.Internal.Diffusive.selectedSaddleDefectScale_spec hSaddle).1 ε hε
  have hRlipCore : LocallyLipschitz
      (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
        GKEK.ham U (z + P (WithLp.toLp 2 c)) - (Hstar - g c.1 + G c.2)) :=
    kineticCsRemainderLocallyLipschitz U hUlip z P Hstar g G hgconv hGconv
  constructor
  · intro y hy s hs hactive
    have hactive' : deriv (fun t => theta.toFun (g t / delta ε)) s ≠ 0 := by
      simpa only [psi] using hactive
    have hgs : g s < 2 * delta ε :=
      kineticCsActiveProfileBound theta hgNonneg (delta ε) hdelta s hactive'
    have hseg := kineticCsConvexProfileBound hgconv hg0 hgNonneg hgs
    intro t ht
    change g t < 2 * delta ε
    exact hseg t ht
  · intro y hy s hs
    let w : ℝ → ℝ := fun t => R t y
    have hw : LocallyLipschitz w := by
      have hline : LocallyLipschitz (fun t : ℝ => (t, y)) := by
        exact (show ContDiff ℝ 1 (fun t : ℝ => (t, y)) by fun_prop).locallyLipschitz
      have hwCore : LocallyLipschitz (fun t : ℝ =>
          GKEK.ham U (z + P (WithLp.toLp 2 (t, y))) - (Hstar - g t + G y)) :=
        hRlipCore.comp hline
      simpa only [w, R, GKEK.Internal.Diffusive.selectedSaddleRemainder, g, G] using hwCore
    have hvar := kineticCsExponentialVariation ε (G y) hε w hw s
    simpa only [w] using hvar

end GKEK.Internal.Diffusive
