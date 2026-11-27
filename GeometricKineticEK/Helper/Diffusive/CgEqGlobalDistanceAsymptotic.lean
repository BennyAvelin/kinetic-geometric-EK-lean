/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CgEqNeckShrinkIntegrals
public import GeometricKineticEK.Helper.Diffusive.CgPropGlobalGeometryCenterlineUpper
public import GeometricKineticEK.Helper.Diffusive.CgPropGlobalGeometryHighPathLower
public import GeometricKineticEK.Helper.Diffusive.CgPropGlobalGeometryProjectionLower
public import GeometricKineticEK.Helper.Diffusive.CgRemNeckReduction

/-! # The global weighted distance asymptotic -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open MeasureTheory Filter Set Topology
open scoped Topology
open scoped ContDiff

private theorem globalDistance_pathCost_eq {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU : Continuous U) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (ε : ℝ) (σ : ℝ → GKEK.Phase d)
    (hσ : AbsolutelyContinuousOnInterval σ 0 1) :
    (∫⁻ t in Set.Icc (0 : ℝ) 1,
      ENNReal.ofReal (Real.exp (GKEK.ham U (σ t) / ε)) *
        ‖P.symm (deriv σ t)‖ₑ) =
      ENNReal.ofReal (∫ t in Set.Icc (0 : ℝ) 1,
        Real.exp (GKEK.ham U (σ t) / ε) * ‖P.symm (deriv σ t)‖) := by
  let integrand : ℝ → ℝ := fun t =>
    Real.exp (GKEK.ham U (σ t) / ε) * ‖P.symm (deriv σ t)‖
  have hσcont : ContinuousOn σ (Set.Icc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hσ.continuousOn
  have hhamcont : Continuous (GKEK.ham U) := by
    change Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
      let Q : GKEK.Phase d →L[ℝ] GKEK.Pos d := WithLp.fstL 2 ℝ _ _
      exact Q.continuous
    have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
      let Q : GKEK.Phase d →L[ℝ] GKEK.Pos d := WithLp.sndL 2 ℝ _ _
      exact Q.continuous
    exact (hU.comp hq).add ((continuous_norm.comp hp).pow 2 |>.div_const 2)
  have hweight : ContinuousOn
      (fun t : ℝ => Real.exp (GKEK.ham U (σ t) / ε)) (Set.Icc 0 1) := by
    exact Real.continuous_exp.continuousOn.comp
      ((hhamcont.continuousOn.comp hσcont (by intro t ht; exact Set.mem_univ _)).div_const ε)
      (by intro t ht; exact Set.mem_univ _)
  have hderiv : IntegrableOn (deriv σ) (Set.Icc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le
      (by norm_num : (0 : ℝ) ≤ 1)).mp
      hσ.intervalIntegrable_deriv_of_finiteDimensional
  have hchartDeriv : IntegrableOn (fun t => P.symm (deriv σ t))
      (Set.Icc (0 : ℝ) 1) volume :=
    P.symm.toContinuousLinearMap.integrable_comp hderiv
  have hspeed : IntegrableOn (fun t => ‖P.symm (deriv σ t)‖)
      (Set.Icc (0 : ℝ) 1) volume := hchartDeriv.norm
  have hintegrand : IntegrableOn integrand (Set.Icc (0 : ℝ) 1) volume := by
    have hmul := hspeed.mul_continuousOn hweight isCompact_Icc
    simpa [integrand, mul_comm] using hmul
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] integrand := by
    filter_upwards with t
    exact mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  calc
    (∫⁻ t in Set.Icc (0 : ℝ) 1,
        ENNReal.ofReal (Real.exp (GKEK.ham U (σ t) / ε)) *
          ‖P.symm (deriv σ t)‖ₑ) =
        ∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (integrand t) := by
      apply lintegral_congr_ae
      filter_upwards with t
      simp only [integrand, ← ofReal_norm, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    _ = ENNReal.ofReal (∫ t in Set.Icc (0 : ℝ) 1, integrand t) :=
      (ofReal_integral_eq_lintegral_ofReal hintegrand hnonneg).symm

private theorem globalDistance_profileIntegral_pos (g : ℝ → ℝ) (r₀ ε : ℝ)
    (hε : 0 < ε) (hr₀ : 0 < r₀) (hgconv : ConvexOn ℝ Set.univ g)
    (hgnonneg : ∀ x, 0 ≤ g x) (hgzero : g 0 = 0)
    (hbounded : Bornology.IsBounded {x : ℝ | g x < r₀})
    (I : Set ℝ) (hI : I = {x | g x < r₀}) :
    0 < GKEK.Internal.Diffusive.profileIntegral g I ε := by
  let f : ℝ → ℝ := fun x => Real.exp (-g x / ε)
  have hgcont : Continuous g := continuousOn_univ.mp
    (hgconv.continuousOn isOpen_univ)
  have hIopen : IsOpen I := by
    rw [hI]
    exact hgcont.isOpen_preimage _ isOpen_Iio
  have hIzero : (0 : ℝ) ∈ I := by
    rw [hI]
    simp only [Set.mem_ofPred_eq]
    rw [hgzero]
    exact hr₀
  have hInonempty : I.Nonempty := ⟨0, hIzero⟩
  have hIpos : 0 < volume I := hIopen.measure_pos volume hInonempty
  have hInt : IntegrableOn f I volume := by
    have hprof := GKEK.Internal.Diffusive.profileIntegrals g r₀ ε hε hr₀
      hgconv hgnonneg hgzero hbounded I hI
    simpa [f, GKEK.Internal.Diffusive.profileIntegral] using hprof.2
  have hfnn : 0 ≤ᵐ[volume.restrict I] f := by
    filter_upwards with x
    exact Real.exp_nonneg _
  have hfsupport : Function.support f = Set.univ := by
    ext x
    simp [f, Function.mem_support]
  have hIntegralPos : 0 < ∫ x in I, f x := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae hfnn hInt).2
    simpa [hfsupport] using hIpos
  simpa [f, GKEK.Internal.Diffusive.profileIntegral] using hIntegralPos

set_option maxHeartbeats 400000 in
-- Derivative composition and interval integral substitution exceed the default heartbeat budget.
private theorem globalDistance_affineCost {F E : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (weight : F → ℝ) (P : F →L[ℝ] E)
    (a b : ℝ) (hba : a < b) (γ τ : ℝ → F)
    (hτ : AbsolutelyContinuousOnInterval τ 0 1)
    (hτeq : ∀ s, τ s = γ (a + (b - a) * s)) :
    (∫ s in Set.Icc (0 : ℝ) 1,
      weight (τ s) * ‖P (deriv τ s)‖) =
    (∫ t in Set.Icc a b,
      weight (γ t) * ‖P (deriv γ t)‖) := by
  let Δ : ℝ := b - a
  let affine : ℝ → ℝ := fun s => a + Δ * s
  let invAffine : ℝ → ℝ := fun t => (t - a) / Δ
  let f : ℝ → ℝ := fun t =>
    weight (γ t) * ‖P (deriv γ t)‖
  have hΔ : 0 < Δ := sub_pos.mpr hba
  have hΔne : Δ ≠ 0 := hΔ.ne'
  have hinv : ∀ t, affine (invAffine t) = t := by
    intro t
    dsimp [affine, invAffine, Δ]
    field_simp [sub_ne_zero.mpr hba.ne']
    ring
  have hinvAffine : ∀ t, invAffine (affine t) = t := by
    intro t
    dsimp [affine, invAffine, Δ]
    field_simp [sub_ne_zero.mpr hba.ne']
    ring
  have hγeq : γ = τ ∘ invAffine := by
    funext t
    calc
      γ t = γ (affine (invAffine t)) := by rw [hinv t]
      _ = τ (invAffine t) := (hτeq (invAffine t)).symm
  have hinvDeriv (t : ℝ) : HasDerivAt invAffine Δ⁻¹ t := by
    dsimp [invAffine]
    convert ((hasDerivAt_id t).sub_const a).div_const Δ using 1 <;> simp [Δ]
  have hDiff : ∀ᵐ s ∂volume, s ∈ Set.Icc (0 : ℝ) 1 →
      DifferentiableAt ℝ τ s := by
    simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
      hτ.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  have hDiffIoo : ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      DifferentiableAt ℝ τ s := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hDiff] with s hs
    intro hsIoo
    exact hs ⟨hsIoo.1.le, hsIoo.2.le⟩
  have hderiv (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1)
      (hDiffs : DifferentiableAt ℝ τ s) :
      deriv τ s = Δ • deriv γ (affine s) := by
    have hsInv : invAffine (affine s) = s := hinvAffine s
    have hτderiv : HasDerivAt τ (deriv τ s) s := hDiffs.hasDerivAt
    have hτderiv' : HasDerivAt τ (deriv τ s) (invAffine (affine s)) := by
      rwa [hsInv]
    have hcomp : HasDerivAt γ (Δ⁻¹ • deriv τ s) (affine s) := by
      rw [hγeq]
      simpa [Function.comp_def, hsInv, smul_eq_mul, mul_comm] using
        hτderiv'.scomp (affine s) (hinvDeriv (affine s))
    have hmul := congrArg (fun v : F => Δ • v) hcomp.deriv
    rw [smul_smul, mul_inv_cancel₀ hΔne] at hmul
    simpa only [one_smul] using hmul.symm
  have hpoint :
      (fun s => weight (τ s) *
        ‖P (deriv τ s)‖) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      (fun s => Δ * f (affine s)) := by
    filter_upwards [hDiffIoo, ae_restrict_mem measurableSet_Ioo] with s hDs hs
    have hd := hderiv s hs hDs
    dsimp [f, affine, Δ]
    rw [hτeq s, hd, map_smul]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hΔ]
    ring
  calc
    (∫ s in Set.Icc (0 : ℝ) 1,
        weight (τ s) * ‖P (deriv τ s)‖) =
      ∫ s in Set.Ioo (0 : ℝ) 1,
        weight (τ s) * ‖P (deriv τ s)‖ :=
      integral_Icc_eq_integral_Ioo
    _ = ∫ s in Set.Ioo (0 : ℝ) 1, Δ * f (affine s) := integral_congr_ae hpoint
    _ = ∫ s in Set.Icc (0 : ℝ) 1, Δ * f (affine s) :=
      integral_Icc_eq_integral_Ioo.symm
    _ = ∫ s in (0 : ℝ)..1, Δ * f (affine s) := by
      rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    _ = ∫ t in a..b, f t := by
      calc
        (∫ s in (0 : ℝ)..1, Δ * f (affine s)) =
            Δ * ∫ s in (0 : ℝ)..1, f (affine s) := by
          rw [intervalIntegral.integral_const_mul]
        _ = ∫ t in a..b, f t := by
          have hsub := intervalIntegral.smul_integral_comp_add_mul
            (a := (0 : ℝ)) (b := (1 : ℝ)) f Δ a
          change Δ • (∫ s in (0 : ℝ)..1, f (a + Δ * s)) = _
          rw [hsub]
          simp [Δ]
    _ = ∫ t in Set.Icc a b,
        weight (γ t) * ‖P (deriv γ t)‖ := by
      calc
        (∫ t in a..b, f t) = ∫ t in Set.Ioc a b, f t :=
          intervalIntegral.integral_of_le hba.le
        _ = ∫ t in Set.Icc a b, f t := integral_Icc_eq_integral_Ioc.symm

/-- Equation (cg:eq:global-distance-asymptotic): the frozen weighted distance has the selected
longitudinal profile as its full small-temperature asymptotic. -/
theorem globalDistanceAsymptotic {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hStanding : GKEK.Standing U qa qb)
    (lamA lamB : ℝ) (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lamA qa A)
    (hB : GKEK.IsTerminal U lamB qb B)
    (hTerminalPlacement :
      Disjoint (A ∪ B)
        (closure ((fun c : GKEK.Chart (2 * d - 1) => z + P c) ''
          ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2)))) ∧
      ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hstar - rstar)
    (r₀ : ℝ) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (omegaMod : ℝ → ℝ)
    (hγ : 0 < γ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource
      hd U γ qa qb z n E P Hstar a rstar r₀ IY g G omegaMod) :
    (∃ ε₀, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ →
      0 < GKEK.Raw.distP U (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε ∧
      GKEK.Raw.distP U (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε < ⊤ ∧
      0 < GKEK.Internal.Diffusive.profileIntegral g IY.1 ε) ∧
    Tendsto
      (fun ε : ℝ => ENNReal.toReal
        (GKEK.Raw.distP U
          (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε) /
          (Real.exp (Hstar / ε) * GKEK.Internal.Diffusive.profileIntegral g IY.1 ε))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  classical
  rcases hGeometry.profiles1 with ⟨hr₀, hgconv, hGconv, hgnonneg⟩
  rcases hGeometry.profiles2 with ⟨hGnonneg, hgzero, hGzero, hgbounded⟩
  rcases hGeometry.profiles3 with ⟨hGBounded, hHstar, hOmegaMono, hOmegaNonneg⟩
  rcases hGeometry.profiles4 with ⟨hOmegaZero, hOmegaLimit, hSplitAbs, hrstar⟩
  rcases hGeometry.profiles5 with ⟨h4r, hOmegaUpper, hIY, _⟩
  have hIYLong : IY.1 = {s | g s < 4 * rstar} := congrArg Prod.fst hIY
  have hProfiles : ∃ R, 0 < R ∧ ConvexOn ℝ Set.univ g ∧
      ConvexOn ℝ Set.univ G ∧ (∀ s, 0 ≤ g s) ∧ (∀ y, 0 ≤ G y) ∧
      g 0 = 0 ∧ G 0 = 0 ∧ Bornology.IsBounded {s | g s < R} ∧
      Bornology.IsBounded {y | G y < R} ∧ 4 * rstar < R ∧
      MonotoneOn omegaMod (Set.Icc (0 : ℝ) R) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (4 * rstar),
        0 ≤ omegaMod t ∧ omegaMod t ≤ t / 8) ∧
      Tendsto (fun t => omegaMod t / t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine ⟨r₀, hr₀, hgconv, hGconv, hgnonneg, hGnonneg, hgzero, hGzero,
      hgbounded, hGBounded, h4r, hOmegaMono, ?_, hOmegaLimit⟩
    intro t ht
    exact ⟨hOmegaNonneg t ⟨ht.1, le_trans ht.2 h4r.le⟩, hOmegaUpper t ht⟩
  obtain ⟨rtilde, hrtilde, hScale, phi₀, scMinus, scPlus, N,
      hAccess, hNeckLong, _, _⟩ :=
    GKEK.Internal.Diffusive.neckReduction hd U γ qa qb z n E P Hstar a rstar IY
      hStanding lamA lamB A B hA hB hTerminalPlacement r₀ g G omegaMod hγ hGeometry
  let redLong : Set ℝ := {s | g s < 4 * rtilde}
  let redTrans : Set (EuclideanSpace ℝ (Fin (2 * d - 1))) :=
    {y | G y < rtilde}
  let Ired : ℝ → ℝ := fun ε =>
    GKEK.Internal.Diffusive.profileIntegral g redLong ε
  let Ifull : ℝ → ℝ := fun ε =>
    GKEK.Internal.Diffusive.profileIntegral g IY.1 ε
  let Icore : ℝ → ℝ := fun ε =>
    ∫ s in {s | g s < rtilde / 8},
      Real.exp (-(g s + omegaMod (g s)) / ε)
  have hrtildeR0 : 4 * rtilde < r₀ := by
    nlinarith [hScale, h4r]
  have hrtltRstar : rtilde < rstar := by
    nlinarith [hScale]
  have hredLongBounded : Bornology.IsBounded redLong := by
    apply hgbounded.subset
    intro s hs
    dsimp [redLong] at hs ⊢
    exact lt_trans hs hrtildeR0
  have hredTransBounded : Bornology.IsBounded redTrans := by
    apply hGBounded.subset
    intro y hy
    dsimp [redTrans] at hy ⊢
    exact lt_trans hy (by nlinarith [hr₀, h4r, hScale])
  have hIredPos (ε : ℝ) (hε : 0 < ε) : 0 < Ired ε := by
    apply globalDistance_profileIntegral_pos g (4 * rtilde) ε hε (by positivity)
      hgconv hgnonneg hgzero hredLongBounded redLong rfl
  have hIfullPos (ε : ℝ) (hε : 0 < ε) : 0 < Ifull ε := by
    have hLongBounded : Bornology.IsBounded {s | g s < 4 * rstar} :=
      hgbounded.subset (fun s hs => lt_trans hs h4r)
    exact globalDistance_profileIntegral_pos g (4 * rstar) ε hε
      (mul_pos (by norm_num) hrstar) hgconv hgnonneg hgzero hLongBounded
      IY.1 hIYLong
  have hRedMassBound (ε : ℝ) (hε : 0 < ε) :
      Ired ε ≤ volume.real redLong := by
    have hfin : volume redLong < ⊤ := hredLongBounded.measure_lt_top
    have hnorm := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := redLong)
      (C := 1) hfin (fun s hs => by
        have harg : -g s / ε ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith [hgnonneg s]) hε.le
        change ‖Real.exp (-g s / ε)‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr harg)
    have hnonneg : 0 ≤ Ired ε := by
      dsimp [Ired, redLong, GKEK.Internal.Diffusive.profileIntegral]
      exact integral_nonneg_of_ae (Eventually.of_forall fun _ => Real.exp_nonneg _)
    have hnorm' : ‖Ired ε‖ ≤ volume.real redLong := by
      simpa [Ired, redLong, GKEK.Internal.Diffusive.profileIntegral] using hnorm
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg] at hnorm'
    exact hnorm'
  have hOmegaBound (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (4 * rtilde)) :
      0 ≤ omegaMod t ∧ omegaMod t ≤ t / 8 := by
    have htRstar : t ≤ 4 * rstar := by nlinarith [ht.2, hScale]
    exact ⟨hOmegaNonneg t ⟨ht.1, le_trans htRstar h4r.le⟩,
      hOmegaUpper t ⟨ht.1, htRstar⟩⟩
  have hrstarR0 : rstar < r₀ := by nlinarith [h4r]
  have hOmegaMonotone : MonotoneOn omegaMod (Set.Icc (0 : ℝ) rstar) := by
    intro s hs t ht hst
    exact hOmegaMono ⟨hs.1, hs.2.trans hrstarR0.le⟩
      ⟨ht.1, ht.2.trans hrstarR0.le⟩ hst
  have hOmegaZero' : omegaMod 0 = 0 := by
    have h := hOmegaBound 0 ⟨le_rfl, by positivity⟩
    exact le_antisymm (by simpa using h.2) (by simpa using h.1)
  have hSplitLower (s : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1)))
      (hs : s ∈ redLong) (hy : y ∈ redTrans) :
      GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) ≥
        Hstar - g s - omegaMod (g s) := by
    have hgs : g s < r₀ := lt_trans hs hrtildeR0
    have hGy : G y < r₀ := lt_trans hy (by nlinarith [hScale, h4r])
    have happrox := hSplitAbs s y hgs hGy
    have hGmod : omegaMod (G y) ≤ G y / 8 := by
      change G y < rtilde at hy
      exact (hOmegaBound (G y) ⟨hGnonneg y, by nlinarith [hy, hrtilde]⟩).2
    have hGterm : 0 ≤ G y - omegaMod (G y) := by
      nlinarith [hGnonneg y, hGmod]
    have hbase := (abs_le.mp happrox).1
    dsimp [GKEK.ham] at hbase ⊢
    nlinarith [hGterm]
  have hLateral (s : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1)))
      (hs : g s ≤ rtilde / 8) (hy : G y = rtilde) :
      GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) ≥ Hstar + 47 * rtilde / 64 := by
    have hgs0 : 0 ≤ g s := hgnonneg s
    have hrtildeLtR0 : rtilde < r₀ := by nlinarith [hrtildeR0]
    have hgslt : g s < r₀ := lt_of_le_of_lt hs (by nlinarith [hrtildeLtR0])
    have hGylt : G y < r₀ := by rw [hy]; exact hrtildeLtR0
    have happrox := hSplitAbs s y hgslt hGylt
    have hωg := (hOmegaBound (g s) ⟨hgs0, by nlinarith [hs, hrtilde]⟩).2
    have hωr := (hOmegaBound rtilde ⟨hrtilde.le, by nlinarith [hrtilde]⟩).2
    have hbase := (abs_le.mp happrox).1
    dsimp [GKEK.ham] at hbase ⊢
    rw [hy] at hbase
    nlinarith [hωg, hωr, hs, hgs0]
  have hAccessForPaths := hAccess
  rcases hAccess with ⟨tMinus, sMinus, sPlus, tPlus, _, _, htMinus, hsMinus,
    hsPlus, hIends, hIdef, hYdef, _, _, _, _, _, _, _, _, _, _, _, hTubeData⟩
  rcases hTubeData with ⟨Ψ, Ψinv, O, V, ζ, _, hO, _, hTube, _, _, _, _,
    hPsiC1, _, hAxis, hFaceMinus, hFacePlus, hLowMinus, hLowPlus, _⟩
  have hzeroY : (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) ∈ redTrans := by
    dsimp [redTrans]
    rw [hGzero]
    exact hrtilde
  have hzeroYclosure : (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) ∈ closure redTrans :=
    subset_closure hzeroY
  let q : ℝ → GKEK.Chart (2 * d - 1) := fun t =>
    WithLp.toLp 2 (t, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))
  let gammaLow : ℝ → GKEK.Phase d := fun t => Ψ (q t)
  let affineLow : ℝ → ℝ := fun t => tMinus + (tPlus - tMinus) * t
  let sigmaLow : ℝ → GKEK.Phase d := fun t => gammaLow (affineLow t)
  have hqEq : q = fun t => t • WithLp.toLp 2 (1,
      (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))) := by
    funext t
    dsimp [q]
    rw [← WithLp.toLp_smul]
    congr 1
    ext <;> simp
  have hqC1 : ContDiff ℝ 1 q := by
    rw [hqEq]
    exact contDiff_smul_const _
  have hqMaps : MapsTo q (Set.Icc tMinus tPlus) O := by
    intro t ht
    apply hTube
    exact Set.mem_image_of_mem _ ⟨ht, hzeroYclosure⟩
  have hGammaC1 : ContDiffOn ℝ 1 gammaLow (Set.Icc tMinus tPlus) := by
    simpa [gammaLow, Function.comp_def] using
      hPsiC1.comp hqC1.contDiffOn hqMaps
  have htMinusPlus : tMinus < tPlus := lt_trans htMinus (lt_trans hsMinus hsPlus)
  have hAffineC1 : ContDiff ℝ 1 affineLow := by fun_prop
  have hAffineMaps : MapsTo affineLow (uIcc (0 : ℝ) 1) (Set.Icc tMinus tPlus) := by
    intro t ht
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    constructor <;> dsimp [affineLow] <;> nlinarith [ht.1, ht.2, htMinusPlus]
  have hLowAC : AbsolutelyContinuousOnInterval sigmaLow 0 1 := by
    have hCD : ContDiffOn ℝ 1 sigmaLow (uIcc (0 : ℝ) 1) := by
      simpa [sigmaLow, Function.comp_def] using
        hGammaC1.comp hAffineC1.contDiffOn hAffineMaps
    exact hCD.absolutelyContinuousOnInterval
  have hAxisLow (s : ℝ) (hs : s ∈ {x | g x < 4 * rtilde}) :
      gammaLow s = z + P (q s) := by
    have hchart : q s ∈ WithLp.toLp 2 '' (closure {x | g x < 4 * rtilde} ×ˢ
        closure redTrans) := by
      exact ⟨(s, 0), ⟨⟨subset_closure (by simpa [redLong] using hs), hzeroYclosure⟩, rfl⟩⟩
    exact hAxis (q s) (by simpa [hIdef, hYdef, redTrans] using hchart)
  have hLowEndpoints : sigmaLow 0 ∈ A ∧ sigmaLow 1 ∈ B := by
    have hAffineZero : affineLow 0 = tMinus := by simp [affineLow]
    have hAffineOne : affineLow 1 = tPlus := by
      dsimp [affineLow]
      ring
    have hcMinus : q tMinus ∈ WithLp.toLp 2 '' ({tMinus} ×ˢ closure redTrans) := by
      exact ⟨(tMinus, 0), ⟨by simp, hzeroYclosure⟩, rfl⟩
    have hcPlus : q tPlus ∈ WithLp.toLp 2 '' ({tPlus} ×ˢ closure redTrans) := by
      exact ⟨(tPlus, 0), ⟨by simp, hzeroYclosure⟩, rfl⟩
    constructor
    · have hmem := hFaceMinus ⟨q tMinus, hcMinus, rfl⟩
      simpa [sigmaLow, gammaLow, hAffineZero] using interior_subset hmem
    · have hmem := hFacePlus ⟨q tPlus, hcPlus, rfl⟩
      simpa [sigmaLow, gammaLow, hAffineOne] using interior_subset hmem
  have hLowPath (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      GKEK.ham U (sigmaLow t) < Hstar + rtilde / 4 := by
    have hs : affineLow t ∈ Set.Icc tMinus tPlus := hAffineMaps
      (by rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; exact ht)
    by_cases hleft : affineLow t ≤ sMinus
    · have hlow := hLowMinus (affineLow t) ⟨hs.1, hleft⟩ 0 hzeroYclosure
      have hbound : GKEK.ham U (sigmaLow t) ≤ Hstar - rtilde := by
        simpa [sigmaLow, gammaLow] using hlow
      exact lt_of_le_of_lt hbound (by linarith [hrtilde])
    · have hsm : sMinus < affineLow t := lt_of_not_ge hleft
      by_cases hright : affineLow t < sPlus
      · have hsI : affineLow t ∈ {x | g x < 4 * rtilde} := by
          rw [← hIdef, hIends]
          exact ⟨hsm, hright⟩
        change g (affineLow t) < 4 * rtilde at hsI
        have hgs : g (affineLow t) ∈ Set.Icc (0 : ℝ) (4 * rtilde) := by
          constructor
          · exact hgnonneg _
          · exact hsI.le
        have hzeroR : G (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) < r₀ := by
          rw [hGzero]
          exact hr₀
        have hApprox := hSplitAbs (affineLow t) 0
          (lt_trans hsI hrtildeR0)
          hzeroR
        have hUpper := (abs_le.mp hApprox).2
        rw [hGzero, hOmegaZero'] at hUpper
        have hω := (hOmegaBound (g (affineLow t)) hgs).2
        have hEnergyModel : GKEK.ham U
            (z + P (WithLp.toLp 2 (affineLow t, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))))) ≤
              Hstar := by
          linarith [hUpper, hω, hgnonneg (affineLow t)]
        have haxis := hAxisLow (affineLow t) hsI
        have hEnergy : GKEK.ham U (sigmaLow t) ≤ Hstar := by
          change GKEK.ham U (gammaLow (affineLow t)) ≤ Hstar
          rw [haxis]
          simpa [q] using hEnergyModel
        exact lt_of_le_of_lt hEnergy (by linarith [hrtilde])
      · have hlow := hLowPlus (affineLow t) ⟨le_of_not_gt hright, hs.2⟩ 0 hzeroYclosure
        have hbound : GKEK.ham U (sigmaLow t) ≤ Hstar - rtilde := by
          simpa [sigmaLow, gammaLow] using hlow
        exact lt_of_le_of_lt hbound (by linarith [hrtilde])
  have hCoreRed : Tendsto (fun ε : ℝ => Icore ε / Ired ε)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    obtain ⟨_, hmass⟩ := GKEK.Internal.Diffusive.globalProjectionLower
      U qa qb hStanding P z N A B g G omegaMod redLong redTrans phi₀ scMinus scPlus
      Hstar rstar 1 (by norm_num) sigmaLow rtilde ⟨hrtilde, hScale⟩
      ⟨hgconv, hGconv, hgnonneg, hGnonneg, hgzero, hGzero,
        hredLongBounded, hredTransBounded⟩ hAccessForPaths hSplitLower hLateral
      hOmegaLimit hOmegaMonotone hOmegaBound
      ⟨hLowAC, hLowEndpoints.1, hLowEndpoints.2⟩ hLowPath
    simpa [Icore, Ired, redLong] using hmass
  have hNeckLong' : Tendsto (fun ε : ℝ => Ired ε / Ifull ε)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa [Ired, Ifull, redLong, GKEK.Internal.Diffusive.profileIntegral] using hNeckLong
  have hRatioProduct : (fun ε : ℝ => Icore ε / Ifull ε) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε => (Icore ε / Ired ε) * (Ired ε / Ifull ε)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hred := hIredPos ε hε
    have hfull := hIfullPos ε hε
    field_simp [ne_of_gt hred, ne_of_gt hfull]
  have hCoreFull : Tendsto (fun ε : ℝ => Icore ε / Ifull ε)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using (hCoreRed.mul hNeckLong').congr' hRatioProduct.symm
  have hSplitReduced (s : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1)))
      (hs : s ∈ redLong) (hy : y ∈ redTrans) :
      |GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hstar - g s + G y)| ≤
        omegaMod (g s) + omegaMod (G y) := by
    apply hSplitAbs s y
    · exact lt_trans hs hrtildeR0
    · exact lt_trans hy (by nlinarith [hrtildeR0])
  obtain ⟨Ψup, tMinusUp, tPlusUp, htUp, hEndsUp, hAxisUp, hUpAC,
      rho, hRho, hUpBound⟩ :=
    GKEK.Internal.Diffusive.globalCenterlineUpper U hStanding.lip z P g G omegaMod
      redLong redTrans N A B phi₀ scMinus scPlus rstar Hstar rtilde
      ⟨hrtilde, hScale⟩ hAccessForPaths hProfiles hSplitReduced
  let gammaUp : ℝ → GKEK.Phase d := fun t =>
    Ψup (WithLp.toLp 2 (t, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))))
  let affineUp : ℝ → ℝ := fun t => tMinusUp + (tPlusUp - tMinusUp) * t
  let sigmaUp : ℝ → GKEK.Phase d := fun t => gammaUp (affineUp t)
  have hUpAC' : AbsolutelyContinuousOnInterval sigmaUp 0 1 := by
    simpa [sigmaUp, gammaUp] using hUpAC
  have hUpEndpoints : sigmaUp 0 ∈ A ∧ sigmaUp 1 ∈ B := by
    have h0 := (hEndsUp 0 hzeroY).1
    have h1 := (hEndsUp 0 hzeroY).2
    have hAffineZero : affineUp 0 = tMinusUp := by simp [affineUp]
    have hAffineOne : affineUp 1 = tPlusUp := by dsimp [affineUp]; ring
    constructor
    · simpa [sigmaUp, gammaUp, hAffineZero] using h0
    · simpa [sigmaUp, gammaUp, hAffineOne] using h1
  have hUpCostReparam (ε : ℝ) :
      (∫ t in Set.Icc (0 : ℝ) 1,
        Real.exp (GKEK.ham U (sigmaUp t) / ε) * ‖P.symm (deriv sigmaUp t)‖) =
      (∫ t in Set.Icc tMinusUp tPlusUp,
        Real.exp (GKEK.ham U (gammaUp t) / ε) * ‖P.symm (deriv gammaUp t)‖) := by
    simpa [sigmaUp, gammaUp, affineUp, Function.comp_def] using
      globalDistance_affineCost
        (fun x : GKEK.Phase d => Real.exp (GKEK.ham U x / ε))
        P.symm.toContinuousLinearMap tMinusUp tPlusUp htUp gammaUp sigmaUp
        hUpAC' (by intro t; rfl)
  have hUpperReal : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ t in Set.Icc (0 : ℝ) 1,
        Real.exp (GKEK.ham U (sigmaUp t) / ε) * ‖P.symm (deriv sigmaUp t)‖) ≤
        (1 + rho ε) * Real.exp (Hstar / ε) * Ired ε := by
    filter_upwards [hUpBound] with ε hUpper
    rw [hUpCostReparam ε]
    simpa [Ired, redLong, gammaUp] using hUpper.2
  let pathUp : {σ : ℝ → GKEK.Phase d //
      AbsolutelyContinuousOnInterval σ 0 1 ∧ σ 0 ∈ A ∧ σ 1 ∈ B} :=
    ⟨sigmaUp, ⟨hUpAC', hUpEndpoints.1, hUpEndpoints.2⟩⟩
  have hDistanceUpper : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      GKEK.Raw.distP U (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε ≤
        ENNReal.ofReal ((1 + rho ε) * Real.exp (Hstar / ε) * Ired ε) := by
    filter_upwards [hUpBound, self_mem_nhdsWithin] with ε hUpper hε
    have hcost :
        (∫ t in Set.Icc (0 : ℝ) 1,
          Real.exp (GKEK.ham U (sigmaUp t) / ε) * ‖P.symm (deriv sigmaUp t)‖) ≤
          (1 + rho ε) * Real.exp (Hstar / ε) * Ired ε := by
      rw [hUpCostReparam ε]
      simpa [Ired, redLong, gammaUp] using hUpper.2
    have hcostENN :
        (∫⁻ t in Set.Icc (0 : ℝ) 1,
          ENNReal.ofReal (Real.exp (GKEK.ham U (sigmaUp t) / ε)) *
            ‖P.symm (deriv sigmaUp t)‖ₑ) ≤
          ENNReal.ofReal ((1 + rho ε) * Real.exp (Hstar / ε) * Ired ε) := by
      rw [globalDistance_pathCost_eq U hStanding.lip.continuous P ε sigmaUp hUpAC']
      exact ENNReal.ofReal_le_ofReal hcost
    change (⨅ σ : {σ : ℝ → GKEK.Phase d //
      AbsolutelyContinuousOnInterval σ 0 1 ∧ σ 0 ∈ A ∧ σ 1 ∈ B},
      ∫⁻ t in Set.Icc (0 : ℝ) 1,
        ENNReal.ofReal (Real.exp (GKEK.ham U (σ.1 t) / ε)) *
          ‖P.symm (deriv σ.1 t)‖ₑ) ≤ _
    exact (iInf_le _ pathUp).trans hcostENN
  have hStartReduced : ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hstar - rtilde := by
    intro x hx
    have hstart := hTerminalPlacement.2 x hx
    linarith [hScale]
  obtain ⟨c, hc, hHighPathLower⟩ := GKEK.Internal.Diffusive.globalHighPathLower
    U qa qb hStanding A B P Hstar rtilde hrtilde hStartReduced
  have hCoreSmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Icore ε / Ired ε < 2 :=
    hCoreRed.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have hGainArg : Tendsto (fun ε : ℝ => (rtilde / 8) * ε⁻¹)
      (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop' (by positivity)
  have hGain : Tendsto (fun ε : ℝ => c * Real.exp ((rtilde / 8) / ε))
      (𝓝[>] (0 : ℝ)) atTop := by
    have hExp := Real.tendsto_exp_atTop.comp hGainArg
    simpa [div_eq_mul_inv] using hExp.const_mul_atTop' hc
  have hGainEvent : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      2 * volume.real redLong < c * Real.exp ((rtilde / 8) / ε) :=
    hGain.eventually (Ioi_mem_atTop (2 * volume.real redLong))
  have hCoreMassLe : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Icore ε ≤ 2 * volume.real redLong := by
    filter_upwards [hCoreSmall, self_mem_nhdsWithin] with ε hratio hε
    have hredpos := hIredPos ε hε
    have hmul : Icore ε < 2 * Ired ε := (div_lt_iff₀ hredpos).mp hratio
    exact le_trans hmul.le
      (mul_le_mul_of_nonneg_left (hRedMassBound ε hε) (by norm_num))
  have hCoreGain : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Icore ε ≤ c * Real.exp ((rtilde / 8) / ε) := by
    filter_upwards [hCoreMassLe, hGainEvent] with ε hcore hgain
    exact hcore.trans hgain.le
  have hDistanceLower (ε : ℝ) (hε : 0 < ε)
      (hgain : Icore ε ≤ c * Real.exp ((rtilde / 8) / ε)) :
      ENNReal.ofReal (Real.exp (Hstar / ε) * Icore ε) ≤
        GKEK.Raw.distP U (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε := by
    rw [GKEK.Raw.distP]
    refine le_iInf fun path => ?_
    rcases path with ⟨σ, hpath⟩
    rcases hpath with ⟨hσAC, hσ0, hσ1⟩
    by_cases hlow : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        GKEK.ham U (σ t) < Hstar + rtilde / 4
    · obtain ⟨hlower, _⟩ := GKEK.Internal.Diffusive.globalProjectionLower
        U qa qb hStanding P z N A B g G omegaMod redLong redTrans phi₀ scMinus scPlus
        Hstar rstar ε hε σ rtilde ⟨hrtilde, hScale⟩
        ⟨hgconv, hGconv, hgnonneg, hGnonneg, hgzero, hGzero,
          hredLongBounded, hredTransBounded⟩ hAccessForPaths hSplitLower hLateral
        hOmegaLimit hOmegaMonotone hOmegaBound ⟨hσAC, hσ0, hσ1⟩ hlow
      have hcostEq := globalDistance_pathCost_eq U hStanding.lip.continuous P ε σ hσAC
      calc
        ENNReal.ofReal (Real.exp (Hstar / ε) * Icore ε) ≤
            ENNReal.ofReal (∫ t in Set.Icc (0 : ℝ) 1,
              Real.exp (GKEK.ham U (σ t) / ε) * ‖P.symm (deriv σ t)‖) := by
          apply ENNReal.ofReal_le_ofReal
          simpa [Icore] using hlower
        _ = ∫⁻ t in Set.Icc (0 : ℝ) 1,
            ENNReal.ofReal (Real.exp (GKEK.ham U (σ t) / ε)) *
              ‖P.symm (deriv σ t)‖ₑ := hcostEq.symm
    · have hHit : ∃ t ∈ Set.Icc (0 : ℝ) 1,
          Hstar + rtilde / 4 ≤ GKEK.ham U (σ t) := by
        push Not at hlow
        rcases hlow with ⟨t, ht, hnot⟩
        exact ⟨t, ht, hnot⟩
      have hhigh := hHighPathLower ε hε σ hσAC hσ0 hσ1 hHit
      have hArg : (Hstar + rtilde / 8) / ε =
          Hstar / ε + (rtilde / 8) / ε := by ring
      have hCompare : Real.exp (Hstar / ε) * Icore ε ≤
          c * Real.exp ((Hstar + rtilde / 8) / ε) := by
        rw [hArg, Real.exp_add]
        calc
          Real.exp (Hstar / ε) * Icore ε ≤
              Real.exp (Hstar / ε) *
                (c * Real.exp ((rtilde / 8) / ε)) :=
            mul_le_mul_of_nonneg_left hgain (Real.exp_nonneg _)
          _ = c * (Real.exp (Hstar / ε) * Real.exp ((rtilde / 8) / ε)) := by ring
      have hcostEq := globalDistance_pathCost_eq U hStanding.lip.continuous P ε σ hσAC
      calc
        ENNReal.ofReal (Real.exp (Hstar / ε) * Icore ε) ≤
            ENNReal.ofReal (c * Real.exp ((Hstar + rtilde / 8) / ε)) :=
          ENNReal.ofReal_le_ofReal hCompare
        _ ≤ ENNReal.ofReal (∫ t in Set.Icc (0 : ℝ) 1,
              Real.exp (GKEK.ham U (σ t) / ε) * ‖P.symm (deriv σ t)‖) := by
          apply ENNReal.ofReal_le_ofReal
          exact hhigh
        _ = ∫⁻ t in Set.Icc (0 : ℝ) 1,
            ENNReal.ofReal (Real.exp (GKEK.ham U (σ t) / ε)) *
              ‖P.symm (deriv σ t)‖ₑ := hcostEq.symm
  have hDistanceLowerEvent : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (Real.exp (Hstar / ε) * Icore ε) ≤
        GKEK.Raw.distP U (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε := by
    filter_upwards [hCoreGain, self_mem_nhdsWithin] with ε hgain hε
    exact hDistanceLower ε hε hgain
  have hCoreHalf : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 / 2 < Icore ε / Ired ε :=
    hCoreRed.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hDistancePositive : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < GKEK.Raw.distP U
        (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε := by
    filter_upwards [hDistanceLowerEvent, hCoreHalf, self_mem_nhdsWithin]
      with ε hlower hcore εpos
    have hcoreRatioPos : 0 < Icore ε / Ired ε := by linarith
    have hcorePos : 0 < Icore ε :=
      (div_pos_iff_of_pos_right (hIredPos ε εpos)).mp hcoreRatioPos
    exact lt_of_lt_of_le
      (ENNReal.ofReal_pos.mpr (mul_pos (Real.exp_pos _) hcorePos)) hlower
  have hDistanceFinite : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      GKEK.Raw.distP U
        (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε < ⊤ := by
    filter_upwards [hDistanceUpper] with ε hupper
    exact lt_of_le_of_lt hupper ENNReal.ofReal_lt_top
  let ratio : ℝ → ℝ := fun ε =>
    ENNReal.toReal (GKEK.Raw.distP U
      (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε) /
      (Real.exp (Hstar / ε) * Ifull ε)
  have hLowerRatio : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Icore ε / Ifull ε ≤ ratio ε := by
    filter_upwards [hDistanceLowerEvent, hDistanceFinite, hCoreHalf,
      self_mem_nhdsWithin] with ε hlower hfinite hcore εpos
    have hden : 0 < Real.exp (Hstar / ε) * Ifull ε :=
      mul_pos (Real.exp_pos _) (hIfullPos ε εpos)
    have hcoreRatioPos : 0 < Icore ε / Ired ε := by linarith
    have hcorePos : 0 < Icore ε :=
      (div_pos_iff_of_pos_right (hIredPos ε εpos)).mp hcoreRatioPos
    have hreal := ENNReal.toReal_mono (ne_of_lt hfinite) hlower
    rw [ENNReal.toReal_ofReal (le_of_lt (mul_pos (Real.exp_pos _) hcorePos))] at hreal
    calc
      Icore ε / Ifull ε =
          (Real.exp (Hstar / ε) * Icore ε) /
            (Real.exp (Hstar / ε) * Ifull ε) := by
        field_simp [ne_of_gt (Real.exp_pos (Hstar / ε)),
          ne_of_gt (hIfullPos ε εpos)]
      _ ≤ ENNReal.toReal (GKEK.Raw.distP U
            (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε) /
          (Real.exp (Hstar / ε) * Ifull ε) :=
        (div_le_div_iff_of_pos_right hden).2 hreal
  have hUpperRatio : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ratio ε ≤ (1 + rho ε) * (Ired ε / Ifull ε) := by
    filter_upwards [hDistanceUpper, hUpBound, self_mem_nhdsWithin]
      with ε hupper hup εpos
    have hden : 0 < Real.exp (Hstar / ε) * Ifull ε :=
      mul_pos (Real.exp_pos _) (hIfullPos ε εpos)
    have hrho : 0 ≤ rho ε := hup.1
    have hbound : 0 ≤ (1 + rho ε) * Real.exp (Hstar / ε) * Ired ε :=
      mul_nonneg (mul_nonneg (by linarith) (Real.exp_nonneg _))
        (le_of_lt (hIredPos ε εpos))
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hupper
    rw [ENNReal.toReal_ofReal hbound] at hreal
    calc
      ratio ε ≤
          ((1 + rho ε) * Real.exp (Hstar / ε) * Ired ε) /
            (Real.exp (Hstar / ε) * Ifull ε) :=
        (div_le_div_iff_of_pos_right hden).2 hreal
      _ = (1 + rho ε) * (Ired ε / Ifull ε) := by
        field_simp [ne_of_gt (Real.exp_pos (Hstar / ε)),
          ne_of_gt (hIfullPos ε εpos)]
  have hUpperRatioLimit : Tendsto (fun ε : ℝ => (1 + rho ε) * (Ired ε / Ifull ε))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hOnePlus : Tendsto (fun ε : ℝ => 1 + rho ε)
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using tendsto_const_nhds.add hRho
    simpa using hOnePlus.mul hNeckLong'
  have hRatioLimit : Tendsto ratio (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hCoreFull hUpperRatioLimit
      hLowerRatio hUpperRatio
  have hGood : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < GKEK.Raw.distP U
          (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε ∧
        GKEK.Raw.distP U
          (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε < ⊤ ∧
        0 < GKEK.Internal.Diffusive.profileIntegral g IY.1 ε := by
    filter_upwards [hDistancePositive, hDistanceFinite, self_mem_nhdsWithin]
      with ε hpos hfinite hε
    exact ⟨hpos, hfinite, hIfullPos ε hε⟩
  obtain ⟨ε₀, hε₀, hSmall⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.mp hGood
  refine ⟨⟨ε₀, hε₀, ?_⟩, ?_⟩
  · intro ε hε hεlt
    exact hSmall ⟨hε, hεlt⟩
  · simpa [ratio, Ifull] using hRatioLimit

end GKEK.Internal.Diffusive

end
