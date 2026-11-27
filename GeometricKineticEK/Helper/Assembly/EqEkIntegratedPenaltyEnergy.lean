/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Helper.Assembly.EqEkPenaltyKilledEnergy
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticDivergenceFiniteWeight

/-! # Energy bound for the integrated killed evolution -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Assembly

private theorem integratedPenaltyEnergy_dimension_pos {d : ℕ}
    (qa qb : GKEK.Pos d) (hqa : qa ≠ qb) : 0 < d := by
  by_contra h
  have hd : d = 0 := Nat.eq_zero_of_not_pos h
  subst d
  exact hqa (Subsingleton.elim qa qb)

private theorem integratedPenaltyEnergy_confinement {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) :
    GKEK.Internal.Cauchy.QuadraticallyConfined U := by
  rcases hU.coercive with ⟨c, hc, C, hC⟩
  refine ⟨c, max C 0, hc, le_max_right _ _, ?_⟩
  intro q
  have hC' : C ≤ max C 0 := le_max_left _ _
  linarith [hC q]

/-- Cauchy--Schwarz for a real function on a finite measure of positive mass. -/
private theorem integratedPenaltyEnergy_sq_integral_le {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : 0 < ν.real Set.univ) (g : ℝ → ℝ)
    (hg : Integrable g ν) (hg2 : Integrable (fun t => g t ^ 2) ν) :
    (∫ t, g t ∂ν) ^ 2 ≤ ν.real Set.univ * ∫ t, g t ^ 2 ∂ν := by
  set m : ℝ := ν.real Set.univ with hm
  set I : ℝ := ∫ t, g t ∂ν with hI
  set c : ℝ := I / m with hc
  have hexp : ∫ t, (g t - c) ^ 2 ∂ν = ∫ t, g t ^ 2 ∂ν - 2 * c * I + c ^ 2 * m := by
    have h1 : (fun t => (g t - c) ^ 2) = fun t => g t ^ 2 - 2 * c * g t + c ^ 2 := by
      funext t; ring
    have hi1 : Integrable (fun t => g t ^ 2 - 2 * c * g t) ν :=
      hg2.sub (hg.const_mul (2 * c))
    rw [h1, integral_add hi1 (integrable_const _),
      integral_sub hg2 (hg.const_mul (2 * c)), integral_const_mul, integral_const]
    simp only [hm, hI, smul_eq_mul]
    ring
  have hnn : 0 ≤ ∫ t, (g t - c) ^ 2 ∂ν := integral_nonneg fun t => sq_nonneg _
  rw [hexp] at hnn
  have hcI : c * m = I := by rw [hc]; field_simp
  have h2 : c ^ 2 * m = c * I := by rw [← hcI]; ring
  have h4 : c * I * m = I ^ 2 := by rw [← hcI]; ring
  nlinarith

/-- Pointwise Cauchy--Schwarz in time for a vector valued function on `[0,T]`. -/
private theorem integratedPenaltyEnergy_norm_sq_integral_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) (T : ℝ) (hT : 0 < T)
    (hfm : AEStronglyMeasurable f (volume.restrict (Set.Icc 0 T)))
    (hf2 : Integrable (fun t => ‖f t‖ ^ 2) (volume.restrict (Set.Icc 0 T))) :
    ‖∫ t in Set.Icc (0 : ℝ) T, f t‖ ^ 2 ≤
      T * ∫ t in Set.Icc (0 : ℝ) T, ‖f t‖ ^ 2 := by
  have hnorm : Integrable (fun t => ‖f t‖) (volume.restrict (Set.Icc 0 T)) := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hf2) hfm.norm ?_
    filter_upwards with t
    rw [norm_norm, Pi.add_apply]
    nlinarith [sq_nonneg (‖f t‖ - 1)]
  have hmass : (volume.restrict (Set.Icc (0 : ℝ) T)).real Set.univ = T := by
    simp [Measure.real, Real.volume_Icc, hT.le]
  have h1 := integratedPenaltyEnergy_sq_integral_le (ν := volume.restrict (Set.Icc 0 T))
    (by rw [hmass]; exact hT) (fun t => ‖f t‖) hnorm hf2
  rw [hmass] at h1
  calc ‖∫ t in Set.Icc (0 : ℝ) T, f t‖ ^ 2
      ≤ (∫ t in Set.Icc (0 : ℝ) T, ‖f t‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2
    _ ≤ _ := h1

/-- The time integral of a space-time `L²` gradient is in `L²` of the phase measure, with the
Cauchy--Schwarz energy bound. -/
private theorem integratedPenaltyEnergy_gradient_l2 {d : ℕ}
    (μ : Measure (GKEK.Phase d)) [IsFiniteMeasure μ] (T : ℝ) (hT : 0 < T)
    (G₀ : ℝ → GKEK.Phase d → GKEK.Pos d) (hmeas : Measurable (Function.uncurry G₀))
    (hfin : ∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ x, ‖G₀ t x‖ₑ ^ 2 ∂μ < ⊤) :
    Integrable (fun z : ℝ × GKEK.Phase d => ‖G₀ z.1 z.2‖ ^ 2)
        ((volume.restrict (Set.Icc 0 T)).prod μ) ∧
      StronglyMeasurable (fun x => ∫ t in Set.Icc (0 : ℝ) T, G₀ t x) ∧
      MemLp (fun x => ∫ t in Set.Icc (0 : ℝ) T, G₀ t x) 2 μ ∧
      ∫ x, ‖∫ t in Set.Icc (0 : ℝ) T, G₀ t x‖ ^ 2 ∂μ ≤
        T * ∫ t in Set.Icc (0 : ℝ) T, ∫ x, ‖G₀ t x‖ ^ 2 ∂μ := by
  classical
  set ν : Measure ℝ := volume.restrict (Set.Icc 0 T) with hν
  have integratedPenaltyEnergyTimeFinite : IsFiniteMeasure ν :=
    ⟨by simp [ν, Real.volume_Icc]⟩
  set Gz : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => G₀ z.1 z.2 with hGz
  have hGmeas : Measurable Gz := hmeas
  have hGae : AEStronglyMeasurable Gz (ν.prod μ) := hGmeas.aestronglyMeasurable
  have hGlin : ∫⁻ z, ‖Gz z‖ₑ ^ (2 : ℕ) ∂(ν.prod μ) < ⊤ := by
    rw [lintegral_prod _ (hGae.eNorm.pow_const (2 : ℕ))]
    simpa [ν] using hfin
  have hGmem : MemLp Gz 2 (ν.prod μ) := by
    rw [memLp_iff,
      eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hGae]
    simpa [ENNReal.toReal_ofNat] using hGlin
  have hsq : Integrable (fun z => ‖Gz z‖ ^ 2) (ν.prod μ) :=
    (memLp_two_iff_integrable_sq_norm hGae).mp hGmem
  have hGstrong : StronglyMeasurable (fun x => ∫ t in Set.Icc (0 : ℝ) T, G₀ t x) :=
    (hGmeas.stronglyMeasurable).integral_prod_left (μ := ν)
  have hslice : ∀ᵐ x ∂μ, Integrable (fun t => ‖G₀ t x‖ ^ 2) ν := hsq.prod_left_ae
  have hΦ : Integrable (fun x => T * ∫ t, ‖G₀ t x‖ ^ 2 ∂ν) μ :=
    (hsq.integral_prod_right).const_mul T
  have hpt : ∀ᵐ x ∂μ, ‖∫ t in Set.Icc (0 : ℝ) T, G₀ t x‖ ^ 2 ≤
      T * ∫ t, ‖G₀ t x‖ ^ 2 ∂ν := by
    filter_upwards [hslice] with x hx
    exact integratedPenaltyEnergy_norm_sq_integral_le (fun t => G₀ t x) T hT
      (hmeas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable hx
  have hsqG : Integrable (fun x => ‖∫ t in Set.Icc (0 : ℝ) T, G₀ t x‖ ^ 2) μ := by
    refine hΦ.mono' (hGstrong.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [hpt] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hx
  refine ⟨hsq, hGstrong, ?_, ?_⟩
  · exact (memLp_two_iff_integrable_sq_norm hGstrong.aestronglyMeasurable).mpr hsqG
  · calc ∫ x, ‖∫ t in Set.Icc (0 : ℝ) T, G₀ t x‖ ^ 2 ∂μ
        ≤ ∫ x, T * ∫ t, ‖G₀ t x‖ ^ 2 ∂ν ∂μ :=
          integral_mono_ae hsqG hΦ hpt
      _ = T * ∫ x, ∫ t, ‖G₀ t x‖ ^ 2 ∂ν ∂μ := integral_const_mul _ _
      _ = T * ∫ t, ∫ x, ‖G₀ t x‖ ^ 2 ∂μ ∂ν := by
          congr 1
          exact integral_integral_swap (f := fun x t => ‖G₀ t x‖ ^ 2) hsq.swap

/-! ### Calculus facts for the frozen momentum gradient

The next lemmas are adapted from the private helpers of the equation (eq:ek-penalty-killed-energy)
(`GeometricKineticEK/Helper/Assembly/EqEkPenaltyKilledEnergy.lean`), which cannot be imported. -/

private theorem integratedPenaltyEnergy_gradPCoord {d : ℕ}
    (f : GKEK.Pos d → ℝ) (x : GKEK.Pos d) (i : Fin d) :
    fderiv ℝ f x (EuclideanSpace.single i 1) = gradient f x i := by
  calc
    fderiv ℝ f x (EuclideanSpace.single i 1) =
        inner ℝ (gradient f x) (EuclideanSpace.single i (1 : ℝ)) :=
      (inner_gradient_left (f := f) (x := x)
        (y := EuclideanSpace.single i (1 : ℝ))).symm
    _ = gradient f x i := by
      rw [EuclideanSpace.inner_single_right]
      simp

private theorem integratedPenaltyEnergy_gradPComponent {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d) :
    GKEK.gradP ψ z i = GKEK.spacetimeMomentumPartial ψ i z := by
  unfold GKEK.gradP GKEK.spacetimeMomentumPartial
  change gradient (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p))
      z.2.p i = _
  exact (integratedPenaltyEnergy_gradPCoord
    (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p i).symm

private theorem integratedPenaltyEnergy_gradPCongr {d : ℕ}
    (ψ φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hEq : ψ =ᶠ[𝓝 z] φ) : GKEK.gradP ψ z = GKEK.gradP φ z := by
  have hp : (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) =ᶠ[𝓝 z.2.p]
      (fun p => φ (z.1, GKEK.Phase.mk z.2.q p)) := by
    have hc : ContinuousAt (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) z.2.p := by
      change ContinuousAt (fun p => (z.1, WithLp.toLp 2 (z.2.q, p))) z.2.p
      fun_prop
    have hm : Tendsto (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p))
        (𝓝 z.2.p) (𝓝 z) := by
      have hmk : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
        apply WithLp.ofLp_injective
        rfl
      simpa [hmk] using hc.tendsto
    exact hEq.comp_tendsto hm
  change gradient (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p = _
  exact hp.gradient_eq

private theorem integratedPenaltyEnergy_gradPZeroOff {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport ψ) : GKEK.gradP ψ z = 0 := by
  have hlocal : ψ =ᶠ[𝓝 z] (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) :=
    notMem_tsupport_iff_eventuallyEq.mp hz
  have hzero : GKEK.gradP (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) z = 0 := by
    simp [GKEK.gradP]
  exact (integratedPenaltyEnergy_gradPCongr ψ _ z hlocal).trans hzero

private theorem integratedPenaltyEnergy_gradPSmooth {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (GKEK.gradP φ) := by
  let f : (ℝ × GKEK.Phase d) → GKEK.Pos d → ℝ :=
    fun z p => φ (z.1, GKEK.Phase.mk z.2.q p)
  have hq : ContDiff ℝ ∞ (fun z : GKEK.Phase d => z.q) := by
    change ContDiff ℝ ∞ (fun z : GKEK.Phase d => (WithLp.ofLp z).1)
    exact WithLp.contDiff_ofLp.fst
  have hpair : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => (zp.1.2.q, zp.2)) := by
    exact (hq.comp (by fun_prop)).prodMk (by fun_prop)
  have hphase : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => GKEK.Phase.mk zp.1.2.q zp.2) := by
    change ContDiff ℝ ∞ (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
      WithLp.toLp 2 (zp.1.2.q, zp.2))
    exact WithLp.contDiff_toLp.comp hpair
  have hslice : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
        (zp.1.1, GKEK.Phase.mk zp.1.2.q zp.2)) := by
    have ht : ContDiff ℝ ∞
        (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => zp.1.1) := by fun_prop
    exact ht.prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := hφ.comp hslice
  have hp : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    have hpair : ContDiff ℝ ∞
        (fun z : ℝ × GKEK.Phase d => WithLp.ofLp z.2) :=
      WithLp.contDiff_ofLp.comp contDiff_snd
    exact hpair.snd
  have hpartial (i : Fin d) : ContDiff ℝ ∞
      (fun z : ℝ × GKEK.Phase d =>
        fderiv ℝ (f z) z.2.p (EuclideanSpace.single i 1)) := by
    exact hjoint.fderiv_apply hp contDiff_const (by simp)
  apply (contDiff_piLp (2 : ℝ≥0∞)).2
  intro i
  have hcoord : (fun z : ℝ × GKEK.Phase d =>
      fderiv ℝ (f z) z.2.p (EuclideanSpace.single i 1)) =
      (fun z => GKEK.gradP φ z i) := by
    funext z
    exact integratedPenaltyEnergy_gradPCoord (f z) z.2.p i
  rw [← hcoord]
  exact hpartial i

private theorem integratedPenaltyEnergy_phasePartial_eq {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (i : Fin d) (x : GKEK.Phase d) :
    GKEK.phaseMomentumPartial φ i x =
      GKEK.gradP (fun z : ℝ × GKEK.Phase d => φ z.2) (0, x) i := by
  rw [integratedPenaltyEnergy_gradPComponent]
  rfl

/-- The momentum gradient of a phase test, as a vector valued function on phase space, is
continuous with compact support. -/
private theorem integratedPenaltyEnergy_phaseGrad_test {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    Continuous (fun x : GKEK.Phase d =>
        GKEK.gradP (fun z : ℝ × GKEK.Phase d => φ z.2) (0, x)) ∧
      HasCompactSupport (fun x : GKEK.Phase d =>
        GKEK.gradP (fun z : ℝ × GKEK.Phase d => φ z.2) (0, x)) := by
  let ψ0 : ℝ × GKEK.Phase d → ℝ := fun z => φ z.2
  have hψ0 : ContDiff ℝ ∞ ψ0 := hφ.1.comp contDiff_snd
  have hcont : Continuous (GKEK.gradP ψ0) :=
    (integratedPenaltyEnergy_gradPSmooth ψ0 hψ0).continuous
  refine ⟨hcont.comp (by fun_prop), ?_⟩
  apply HasCompactSupport.intro hφ.2
  intro x hx
  have hnot : ((0 : ℝ), x) ∉ tsupport ψ0 := by
    intro h
    have hsub : tsupport ψ0 ⊆ (Set.univ : Set ℝ) ×ˢ tsupport φ := by
      apply closure_minimal _ (isClosed_univ.prod (isClosed_tsupport φ))
      intro z hz
      exact ⟨Set.mem_univ _, subset_tsupport φ hz⟩
    exact hx (hsub h).2
  exact integratedPenaltyEnergy_gradPZeroOff ψ0 _ hnot

/-- Smooth compactly supported time cutoffs increasing to the indicator of `(0, T)`. -/
private theorem integratedPenaltyEnergy_cutoffs (T : ℝ) (hT : 0 < T) :
    ∃ χ : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ∞ (χ n)) ∧ (∀ n, HasCompactSupport (χ n)) ∧
      (∀ n, tsupport (χ n) ⊆ Set.Ioo 0 T) ∧ (∀ n t, 0 ≤ χ n t ∧ χ n t ≤ 1) ∧
      ∀ t ∈ Set.Ioo 0 T, ∀ᶠ n in atTop, χ n t = 1 := by
  have hn2 (n : ℕ) : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  let b : ℕ → ContDiffBump (T / 2 : ℝ) := fun n =>
    { rIn := T / 2 * (1 - 1 / ((n : ℝ) + 2))
      rOut := T / 2 * (1 - 1 / (2 * ((n : ℝ) + 2)))
      rIn_pos := by
        have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
          apply one_div_le_one_div_of_le (by norm_num)
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith
        have : 0 < 1 - 1 / ((n : ℝ) + 2) := by linarith
        positivity
      rIn_lt_rOut := by
        have h1 : 1 / (2 * ((n : ℝ) + 2)) < 1 / ((n : ℝ) + 2) := by
          apply one_div_lt_one_div_of_lt (hn2 n)
          linarith [hn2 n]
        have : 1 - 1 / ((n : ℝ) + 2) < 1 - 1 / (2 * ((n : ℝ) + 2)) := by linarith
        have hT2 : 0 < T / 2 := by positivity
        exact mul_lt_mul_of_pos_left this hT2 }
  refine ⟨fun n => (b n : ℝ → ℝ), fun n => (b n).contDiff, fun n => (b n).hasCompactSupport,
    ?_, fun n t => ⟨(b n).nonneg, (b n).le_one⟩, ?_⟩
  · intro n t ht
    rw [(b n).tsupport_eq] at ht
    have hr : (b n).rOut < T / 2 := by
      change T / 2 * (1 - 1 / (2 * ((n : ℝ) + 2))) < T / 2
      have : 0 < 1 / (2 * ((n : ℝ) + 2)) := by positivity
      have hT2 : 0 < T / 2 := by positivity
      nlinarith
    have hd : |t - T / 2| ≤ (b n).rOut := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using ht
    rw [abs_le] at hd
    constructor <;> linarith [hd.1, hd.2]
  · intro t ht
    have hδ : 0 < T / 2 - |t - T / 2| := by
      rw [sub_pos, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    obtain ⟨N, hN⟩ := exists_nat_gt (T / (2 * (T / 2 - |t - T / 2|)))
    refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    apply (b n).one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    change |t - T / 2| ≤ T / 2 * (1 - 1 / ((n : ℝ) + 2))
    have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : T / (2 * (T / 2 - |t - T / 2|)) < (n : ℝ) + 2 := by linarith
    rw [div_lt_iff₀ (by positivity)] at h1
    have h2 : T / 2 * (1 / ((n : ℝ) + 2)) ≤ T / 2 - |t - T / 2| := by
      rw [mul_one_div, div_le_iff₀ (hn2 n)]
      nlinarith
    nlinarith

/-- Products of a smooth compactly supported time cutoff and a phase test are space-time
tests whose momentum gradient factors. -/
private theorem integratedPenaltyEnergy_productTest {d : ℕ}
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    GKEK.IsTest (fun z : ℝ × GKEK.Phase d => χ z.1 * φ z.2) ∧
      tsupport (fun z : ℝ × GKEK.Phase d => χ z.1 * φ z.2) ⊆
        tsupport χ ×ˢ tsupport φ ∧
      ∀ z i, GKEK.gradP (fun z : ℝ × GKEK.Phase d => χ z.1 * φ z.2) z i =
        χ z.1 * GKEK.phaseMomentumPartial φ i z.2 := by
  have hsub : tsupport (fun z : ℝ × GKEK.Phase d => χ z.1 * φ z.2) ⊆
      tsupport χ ×ˢ tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport χ |>.prod (isClosed_tsupport φ))
    intro z hz
    have hz' : χ z.1 * φ z.2 ≠ 0 := hz
    exact ⟨subset_tsupport χ (left_ne_zero_of_mul hz'),
      subset_tsupport φ (right_ne_zero_of_mul hz')⟩
  refine ⟨⟨(hχ.comp contDiff_fst).mul (hφ.1.comp contDiff_snd), ?_⟩, hsub, ?_⟩
  · exact (hχc.isCompact.prod hφ.2.isCompact).of_isClosed_subset
      (isClosed_tsupport _) hsub
  · intro z i
    rw [integratedPenaltyEnergy_gradPComponent]
    unfold GKEK.spacetimeMomentumPartial GKEK.phaseMomentumPartial
    have hphase : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
      change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
    have hdiff : DifferentiableAt ℝ (fun p : GKEK.Pos d => φ (GKEK.Phase.mk z.2.q p)) z.2.p :=
      ((hφ.1.comp hphase).differentiable (by simp)).differentiableAt
    rw [fderiv_const_mul hdiff (χ z.1)]
    rfl

/-- A time profile supported in `(0, T)` and bounded by one. -/
private def IsTimeProfile (T : ℝ) (a : ℝ → ℝ) : Prop :=
  (∀ t, |a t| ≤ 1) ∧ ∀ t, t ∉ Set.Ioo 0 T → a t = 0

/-- Weak momentum gradient identity for the time integral, obtained from the frozen identity
by testing against `χₙ(t) φ(x)` and letting `χₙ ↑ 1_{(0,T)}`. -/
private theorem integratedPenaltyEnergy_weak_identity {d : ℕ}
    (w : ℝ → GKEK.Phase d → ℝ) (G₀ : ℝ → GKEK.Phase d → GKEK.Pos d) (T C : ℝ) (hT : 0 < T)
    (hC : ∀ t ≥ 0, ∀ x, |w t x| ≤ C)
    (hwmeas : Measurable (Function.uncurry w))
    (hGmeas : Measurable (Function.uncurry G₀))
    (hGloc : ∀ K : Set (GKEK.Phase d), IsCompact K →
      IntegrableOn (fun z : ℝ × GKEK.Phase d => G₀ z.1 z.2) (Set.Icc 0 T ×ˢ K) volume)
    (hfrozen : ∀ ψ : ℝ × GKEK.Phase d → ℝ, GKEK.IsTest ψ →
      tsupport ψ ⊆ Set.Ioi 0 ×ˢ Set.univ →
      ∫ z, w z.1 z.2 • GKEK.gradP ψ z = -∫ z, ψ z • G₀ z.1 z.2)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    ∫ x, GKEK.Internal.Assembly.killedTimeIntegral w T x *
        GKEK.phaseMomentumPartial φ i x =
      -∫ x, (∫ t in Set.Icc (0 : ℝ) T, G₀ t x) i * φ x := by
  classical
  obtain ⟨χ, hχs, hχc, hχt, hχb, hχl⟩ := integratedPenaltyEnergy_cutoffs T hT
  set g : GKEK.Phase d → GKEK.Pos d := fun x =>
    GKEK.gradP (fun z : ℝ × GKEK.Phase d => φ z.2) (0, x) with hg
  obtain ⟨hgcont, hgcs⟩ := integratedPenaltyEnergy_phaseGrad_test φ hφ
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 0 le_rfl 0)
  let ind : ℝ → ℝ := (Set.Ioo (0 : ℝ) T).indicator (fun _ => (1 : ℝ))
  have hindProfile : IsTimeProfile T ind := by
    refine ⟨fun t => ?_, fun t ht => by simp [ind, ht]⟩
    by_cases h : t ∈ Set.Ioo (0 : ℝ) T <;> simp [ind, h]
  have hχProfile : ∀ n, IsTimeProfile T (χ n) := by
    intro n
    refine ⟨fun t => ?_, fun t ht => ?_⟩
    · rw [abs_of_nonneg (hχb n t).1]; exact (hχb n t).2
    · exact image_eq_zero_of_notMem_tsupport (fun h => ht (hχt n h))
  have hindMeas : Measurable ind := measurable_const.indicator measurableSet_Ioo
  have hgmeas : Measurable g := hgcont.measurable
  have hwm : Measurable (fun z : ℝ × GKEK.Phase d => w z.1 z.2) := hwmeas
  have hGm : Measurable (fun z : ℝ × GKEK.Phase d => G₀ z.1 z.2) := hGmeas
  have hφm : Measurable φ := hφ.1.continuous.measurable
  -- domination on the left
  let bL : ℝ × GKEK.Phase d → ℝ := fun z =>
    (Set.Ioo (0 : ℝ) T).indicator (fun _ => C) z.1 * ‖g z.2‖
  have hbLint : Integrable bL volume := by
    have h1 : Integrable ((Set.Ioo (0 : ℝ) T).indicator (fun _ => C)) volume :=
      (integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (by simp))
    have h2 : Integrable (fun x : GKEK.Phase d => ‖g x‖) volume :=
      hgcont.norm.integrable_of_hasCompactSupport hgcs.norm
    rw [Measure.volume_eq_prod]
    exact h1.mul_prod h2
  have hLbound : ∀ a : ℝ → ℝ, IsTimeProfile T a → ∀ z : ℝ × GKEK.Phase d,
      ‖w z.1 z.2 • (a z.1 • g z.2)‖ ≤ bL z := by
    intro a ha z
    by_cases hz : z.1 ∈ Set.Ioo (0 : ℝ) T
    · simp only [bL, Set.indicator_of_mem hz]
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 := hC z.1 hz.1.le z.2
      have h2 := ha.1 z.1
      have hN := norm_nonneg (g z.2)
      have h3 : |a z.1| * ‖g z.2‖ ≤ ‖g z.2‖ := by nlinarith
      calc |w z.1 z.2| * (|a z.1| * ‖g z.2‖) ≤ |w z.1 z.2| * ‖g z.2‖ :=
            mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
        _ ≤ C * ‖g z.2‖ := mul_le_mul_of_nonneg_right h1 hN
    · simp [ha.2 _ hz, bL, Set.indicator_of_notMem hz]
  -- domination on the right
  obtain ⟨Mφ, hMφ⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2
  have hMφ0 : 0 ≤ Mφ := le_trans (norm_nonneg _) (hMφ 0)
  have hK : IsCompact (tsupport φ) := hφ.2
  let bR : ℝ × GKEK.Phase d → ℝ :=
    (Set.Icc (0 : ℝ) T ×ˢ tsupport φ).indicator (fun z => Mφ * ‖G₀ z.1 z.2‖)
  have hbRint : Integrable bR volume :=
    (integrable_indicator_iff (measurableSet_Icc.prod hK.measurableSet)).2
      ((hGloc _ hK).norm.const_mul Mφ)
  have hRbound : ∀ a : ℝ → ℝ, IsTimeProfile T a → ∀ z : ℝ × GKEK.Phase d,
      ‖(a z.1 * φ z.2) • G₀ z.1 z.2‖ ≤ bR z := by
    intro a ha z
    by_cases hz : z ∈ Set.Icc (0 : ℝ) T ×ˢ tsupport φ
    · simp only [bR, Set.indicator_of_mem hz]
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      have h1 := ha.1 z.1
      have h2 : |φ z.2| ≤ Mφ := by simpa using hMφ z.2
      have hN := norm_nonneg (G₀ z.1 z.2)
      have h3 : |a z.1| * |φ z.2| ≤ Mφ := by
        calc |a z.1| * |φ z.2| ≤ 1 * Mφ :=
              mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = Mφ := one_mul _
      exact mul_le_mul_of_nonneg_right h3 hN
    · have hzero : a z.1 * φ z.2 = 0 := by
        by_cases h1 : z.1 ∈ Set.Ioo (0 : ℝ) T
        · have h2 : z.2 ∉ tsupport φ := fun h => hz ⟨⟨h1.1.le, h1.2.le⟩, h⟩
          rw [image_eq_zero_of_notMem_tsupport h2, mul_zero]
        · rw [ha.2 _ h1, zero_mul]
      simp [hzero, bR, Set.indicator_of_notMem hz]
  -- the frozen identity for each cutoff
  have hvec : ∀ n, ∫ z : ℝ × GKEK.Phase d, w z.1 z.2 • (χ n z.1 • g z.2) =
      -∫ z : ℝ × GKEK.Phase d, (χ n z.1 * φ z.2) • G₀ z.1 z.2 := by
    intro n
    obtain ⟨htest, hsub, hgrad⟩ :=
      integratedPenaltyEnergy_productTest (χ n) (hχs n) (hχc n) φ hφ
    have hpos : tsupport (fun z : ℝ × GKEK.Phase d => χ n z.1 * φ z.2) ⊆
        Set.Ioi 0 ×ˢ Set.univ :=
      hsub.trans (fun z hz => ⟨(hχt n hz.1).1, Set.mem_univ _⟩)
    have h := hfrozen _ htest hpos
    have hgradvec : ∀ z : ℝ × GKEK.Phase d,
        GKEK.gradP (fun z : ℝ × GKEK.Phase d => χ n z.1 * φ z.2) z = χ n z.1 • g z.2 := by
      intro z
      ext j
      rw [hgrad z j, PiLp.smul_apply, smul_eq_mul]
      congr 1
      exact integratedPenaltyEnergy_phasePartial_eq φ j z.2
    simpa only [hgradvec] using h
  -- the limit `n → ∞`
  have hχlim : ∀ t, Tendsto (fun n => χ n t) atTop (𝓝 (ind t)) := by
    intro t
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) T
    · have h1 : ind t = 1 := by simp [ind, ht]
      rw [h1]
      exact tendsto_const_nhds.congr' (by filter_upwards [hχl t ht] with n hn; exact hn.symm)
    · have h0 : ind t = 0 := by simp [ind, ht]
      have h1 : ∀ n, χ n t = 0 := fun n => (hχProfile n).2 t ht
      simp [h0, h1]
  have hLlim : Tendsto (fun n => ∫ z : ℝ × GKEK.Phase d, w z.1 z.2 • (χ n z.1 • g z.2))
      atTop (𝓝 (∫ z : ℝ × GKEK.Phase d, w z.1 z.2 • (ind z.1 • g z.2))) := by
    refine tendsto_integral_of_dominated_convergence bL (fun n => ?_) hbLint
      (fun n => Filter.Eventually.of_forall (hLbound (χ n) (hχProfile n)))
      (Filter.Eventually.of_forall fun z => ?_)
    · exact (hwm.smul (((hχs n).continuous.measurable.comp measurable_fst).smul
        (hgmeas.comp measurable_snd))).aestronglyMeasurable
    · exact ((hχlim z.1).smul_const (g z.2)).const_smul (w z.1 z.2)
  have hRlim : Tendsto (fun n => ∫ z : ℝ × GKEK.Phase d, (χ n z.1 * φ z.2) • G₀ z.1 z.2)
      atTop (𝓝 (∫ z : ℝ × GKEK.Phase d, (ind z.1 * φ z.2) • G₀ z.1 z.2)) := by
    refine tendsto_integral_of_dominated_convergence bR (fun n => ?_) hbRint
      (fun n => Filter.Eventually.of_forall (hRbound (χ n) (hχProfile n)))
      (Filter.Eventually.of_forall fun z => ?_)
    · exact ((((hχs n).continuous.measurable.comp measurable_fst).mul
        (hφm.comp measurable_snd)).smul hGm).aestronglyMeasurable
    · exact ((hχlim z.1).mul_const (φ z.2)).smul_const (G₀ z.1 z.2)
  have key : ∫ z : ℝ × GKEK.Phase d, w z.1 z.2 • (ind z.1 • g z.2) =
      -∫ z : ℝ × GKEK.Phase d, (ind z.1 * φ z.2) • G₀ z.1 z.2 :=
    tendsto_nhds_unique (hLlim.congr hvec) hRlim.neg
  -- Fubini
  have hvol : (volume : Measure (ℝ × GKEK.Phase d)) = volume.prod volume :=
    Measure.volume_eq_prod _ _
  have hLint : Integrable (fun z : ℝ × GKEK.Phase d => w z.1 z.2 • (ind z.1 • g z.2))
      (volume.prod volume) := by
    rw [← hvol]
    exact hbLint.mono' (hwm.smul ((hindMeas.comp measurable_fst).smul
      (hgmeas.comp measurable_snd))).aestronglyMeasurable
      (Filter.Eventually.of_forall (hLbound ind hindProfile))
  have hRint : Integrable (fun z : ℝ × GKEK.Phase d => (ind z.1 * φ z.2) • G₀ z.1 z.2)
      (volume.prod volume) := by
    rw [← hvol]
    exact hbRint.mono' (((hindMeas.comp measurable_fst).mul
      (hφm.comp measurable_snd)).smul hGm).aestronglyMeasurable
      (Filter.Eventually.of_forall (hRbound ind hindProfile))
  have fiberL : ∀ x, ∫ t, w t x • (ind t • g x) =
      (∫ t in Set.Ioo (0 : ℝ) T, w t x) • g x := by
    intro x
    have h : (fun t => w t x • (ind t • g x)) =
        fun t => ((Set.Ioo (0 : ℝ) T).indicator (fun t => w t x) t) • g x := by
      funext t
      by_cases ht : t ∈ Set.Ioo (0 : ℝ) T
      · simp [ind, ht]
      · simp [ind, ht]
    rw [h, integral_smul_const, integral_indicator measurableSet_Ioo]
  have fiberR : ∀ x, ∫ t, (ind t * φ x) • G₀ t x =
      φ x • ∫ t in Set.Ioo (0 : ℝ) T, G₀ t x := by
    intro x
    have h : (fun t => (ind t * φ x) • G₀ t x) =
        fun t => φ x • (Set.Ioo (0 : ℝ) T).indicator (fun t => G₀ t x) t := by
      funext t
      by_cases ht : t ∈ Set.Ioo (0 : ℝ) T
      · simp [ind, ht]
      · simp [ind, ht]
    rw [h, integral_smul, integral_indicator measurableSet_Ioo]
  have hPint : Integrable (fun x => (∫ t in Set.Ioo (0 : ℝ) T, w t x) • g x) volume :=
    hLint.integral_prod_right.congr (Filter.Eventually.of_forall fun x => fiberL x)
  have hQint : Integrable (fun x => φ x • ∫ t in Set.Ioo (0 : ℝ) T, G₀ t x) volume :=
    hRint.integral_prod_right.congr (Filter.Eventually.of_forall fun x => fiberR x)
  have hLeq : ∫ z : ℝ × GKEK.Phase d, w z.1 z.2 • (ind z.1 • g z.2) =
      ∫ x, (∫ t in Set.Ioo (0 : ℝ) T, w t x) • g x := by
    rw [hvol, integral_prod_symm _ hLint]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => fiberL x)
  have hReq : ∫ z : ℝ × GKEK.Phase d, (ind z.1 * φ z.2) • G₀ z.1 z.2 =
      ∫ x, φ x • ∫ t in Set.Ioo (0 : ℝ) T, G₀ t x := by
    rw [hvol, integral_prod_symm _ hRint]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => fiberR x)
  rw [hLeq, hReq] at key
  -- coordinates
  have hu : ∀ x, GKEK.Internal.Assembly.killedTimeIntegral w T x =
      ∫ t in Set.Ioo (0 : ℝ) T, w t x := by
    intro x
    unfold GKEK.Internal.Assembly.killedTimeIntegral
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
  have e1 : ∀ x, GKEK.Internal.Assembly.killedTimeIntegral w T x *
      GKEK.phaseMomentumPartial φ i x =
      ((∫ t in Set.Ioo (0 : ℝ) T, w t x) • g x) i := by
    intro x
    rw [hu, PiLp.smul_apply, smul_eq_mul, integratedPenaltyEnergy_phasePartial_eq]
  have e2 : ∀ x, (∫ t in Set.Icc (0 : ℝ) T, G₀ t x) i * φ x =
      (φ x • ∫ t in Set.Ioo (0 : ℝ) T, G₀ t x) i := by
    intro x
    rw [integral_Icc_eq_integral_Ioo, PiLp.smul_apply, smul_eq_mul, mul_comm]
  have hproj := ContinuousLinearMap.integral_comp_comm
    (EuclideanSpace.proj (𝕜 := ℝ) i) hPint
  have hprojQ := ContinuousLinearMap.integral_comp_comm
    (EuclideanSpace.proj (𝕜 := ℝ) i) hQint
  simp only [EuclideanSpace.proj, PiLp.proj_apply] at hproj hprojQ
  simp_rw [e1, e2]
  rw [hproj, hprojQ, key]
  rfl

/-- Local integrability of the space-time gradient against Lebesgue measure on `[0,T] × K`. -/
private theorem integratedPenaltyEnergy_localL1 {d : ℕ}
    (μ : Measure (GKEK.Phase d)) [IsFiniteMeasure μ] (T : ℝ)
    (hlower : ∀ K : Set (GKEK.Phase d), IsCompact K → ∃ c : ℝ≥0∞, c ≠ ⊤ ∧
      (volume : Measure (GKEK.Phase d)).restrict K ≤ c • μ.restrict K)
    (G₀ : ℝ → GKEK.Phase d → GKEK.Pos d) (hmeas : Measurable (Function.uncurry G₀))
    (hsq : Integrable (fun z : ℝ × GKEK.Phase d => ‖G₀ z.1 z.2‖ ^ 2)
      ((volume.restrict (Set.Icc 0 T)).prod μ))
    (K : Set (GKEK.Phase d)) (hK : IsCompact K) :
    IntegrableOn (fun z : ℝ × GKEK.Phase d => G₀ z.1 z.2) (Set.Icc 0 T ×ˢ K) volume := by
  classical
  obtain ⟨c, hc, hle⟩ := hlower K hK
  set ν : Measure ℝ := volume.restrict (Set.Icc 0 T) with hν
  have hGae : AEStronglyMeasurable (fun z : ℝ × GKEK.Phase d => G₀ z.1 z.2) (ν.prod μ) :=
    hmeas.aestronglyMeasurable
  have hmem : MemLp (fun z : ℝ × GKEK.Phase d => G₀ z.1 z.2) 2 (ν.prod μ) :=
    (memLp_two_iff_integrable_sq_norm hGae).mpr hsq
  have hrestrict : (volume : Measure (ℝ × GKEK.Phase d)).restrict (Set.Icc 0 T ×ˢ K) =
      ν.prod (volume.restrict K) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hprodle : ν.prod (volume.restrict K) ≤ c • ν.prod μ := by
    calc ν.prod (volume.restrict K) ≤ ν.prod (c • μ.restrict K) := Measure.prod_mono le_rfl hle
      _ = c • ν.prod (μ.restrict K) := Measure.prod_smul_right c
      _ ≤ c • ν.prod μ := by
        gcongr
        exact Measure.restrict_le_self
  have hmem' : MemLp (fun z : ℝ × GKEK.Phase d => G₀ z.1 z.2) 2
      ((volume : Measure (ℝ × GKEK.Phase d)).restrict (Set.Icc 0 T ×ˢ K)) := by
    rw [hrestrict]
    exact MemLp.of_measure_le_smul hc hprodle hmem
  have integratedPenaltyEnergyLocalFinite : IsFiniteMeasure
      ((volume : Measure (ℝ × GKEK.Phase d)).restrict (Set.Icc 0 T ×ˢ K)) :=
    ⟨by simpa using (isCompact_Icc.prod hK).measure_lt_top⟩
  exact hmem'.integrable one_le_two

/-- Equation (eq:ek-integrated-penalty-energy): for the frozen penalized solution `w` with its
selected gradient witness `Classical.choose hw.grad`, the time integral `u = ∫₀ᵀ w dt` has the weak
momentum gradient `G = ∫₀ᵀ ∇ₚw dt`, which lies in `L²(μ_ε)` (with `Z_ε = μ_ε(ℝ^{2d}) < ∞`), and
`‖∇ₚu‖² ≤ T ∫₀ᵀ ‖∇ₚw‖² dt ≤ T Z_ε / (2 γ ε)`. -/
theorem integratedPenaltyEnergy {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (k T : ℝ) (hk : 0 < k) (hT : 0 < T)
    (w : ℝ → GKEK.Phase d → ℝ)
    (hw : GKEK.IsPenalizedSolution U γ ε B k w) :
    let G : GKEK.Phase d → GKEK.Pos d := fun x =>
      ∫ t in Set.Icc (0 : ℝ) T, Classical.choose hw.grad t x
    let u := GKEK.Internal.Assembly.killedTimeIntegral w T
    GKEK.HasWeakMomentumGradientOn Set.univ u G ∧
      MemLp G 2 (GKEK.gibbs U ε) ∧
      GKEK.gibbsTotalMass U ε < ⊤ ∧
      ∫ x, ‖G x‖ ^ 2 ∂GKEK.gibbs U ε ≤
        T * (∫ t in Set.Icc (0 : ℝ) T,
          ∫ x, ‖Classical.choose hw.grad t x‖ ^ 2 ∂GKEK.gibbs U ε) ∧
      T * (∫ t in Set.Icc (0 : ℝ) T,
          ∫ x, ‖Classical.choose hw.grad t x‖ ^ 2 ∂GKEK.gibbs U ε) ≤
        T * (GKEK.gibbsTotalMass U ε).toReal / (2 * γ * ε) := by
  classical
  intro G u
  have hgrad := Classical.choose_spec hw.grad
  have hd0 : 0 < d := integratedPenaltyEnergy_dimension_pos qa qb hU.ne
  have hd : 1 ≤ d := Nat.succ_le_iff.mpr hd0
  have hconf := integratedPenaltyEnergy_confinement U qa qb hU
  obtain ⟨hmass, hdens⟩ := GKEK.Internal.Cauchy.kineticDivergenceFiniteWeight hd U ε hε
    hU.lip hU.nonneg hconf
  have integratedPenaltyEnergyGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) :=
    ⟨by simpa [GKEK.gibbsTotalMass] using hmass⟩
  have hlower : ∀ K : Set (GKEK.Phase d), IsCompact K → ∃ c : ℝ≥0∞, c ≠ ⊤ ∧
      (volume : Measure (GKEK.Phase d)).restrict K ≤ c • (GKEK.gibbs U ε).restrict K := by
    intro K hK
    obtain ⟨a, b, ha, _, hρ⟩ := hdens K hK
    have haENN : ENNReal.ofReal a ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr ha)
    have h1 : ENNReal.ofReal a • (volume : Measure (GKEK.Phase d)).restrict K ≤
        (GKEK.gibbs U ε).restrict K := by
      rw [← MeasureTheory.withDensity_const (ENNReal.ofReal a), GKEK.gibbs,
        MeasureTheory.restrict_withDensity hK.measurableSet]
      apply MeasureTheory.withDensity_mono
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact ENNReal.ofReal_le_ofReal (hρ x hx).1
    refine ⟨(ENNReal.ofReal a)⁻¹, ENNReal.inv_ne_top.mpr haENN, ?_⟩
    calc (volume : Measure (GKEK.Phase d)).restrict K
        = (ENNReal.ofReal a)⁻¹ • (ENNReal.ofReal a • volume.restrict K) := by
          rw [smul_smul, ENNReal.inv_mul_cancel haENN ENNReal.ofReal_ne_top, one_smul]
      _ ≤ (ENNReal.ofReal a)⁻¹ • (GKEK.gibbs U ε).restrict K := by gcongr
  obtain ⟨hsq, hGstrong, hGmem, hGenergy⟩ := integratedPenaltyEnergy_gradient_l2
    (GKEK.gibbs U ε) T hT (Classical.choose hw.grad) hgrad.1 (hgrad.2.1 T hT.le)
  -- the Cauchy energy identity bounds the dissipation
  have hEnergy := (penaltyKilledEnergy U qa qb hU γ ε hγ hε lam hlevel B hB k T hk hT w hw).2
  have hPnn : 0 ≤ ∫ t in Set.Icc (0 : ℝ) T, ∫ x in B, (w t x) ^ 2 ∂GKEK.gibbs U ε :=
    integral_nonneg fun t => integral_nonneg fun x => sq_nonneg _
  have hQnn : 0 ≤ ∫ x, (w T x) ^ 2 ∂GKEK.gibbs U ε := integral_nonneg fun x => sq_nonneg _
  have hZ : ((GKEK.gibbs U ε) Bᶜ).toReal ≤ (GKEK.gibbsTotalMass U ε).toReal :=
    ENNReal.toReal_mono hmass.ne (measure_mono (Set.subset_univ _))
  have hdiss : (γ * ε) * (∫ t in Set.Icc (0 : ℝ) T,
      ∫ x, ‖Classical.choose hw.grad t x‖ ^ 2 ∂GKEK.gibbs U ε) ≤
      (1 / 2 : ℝ) * (GKEK.gibbsTotalMass U ε).toReal := by
    nlinarith [mul_nonneg hk.le hPnn]
  have hfinal : T * (∫ t in Set.Icc (0 : ℝ) T,
      ∫ x, ‖Classical.choose hw.grad t x‖ ^ 2 ∂GKEK.gibbs U ε) ≤
      T * (GKEK.gibbsTotalMass U ε).toReal / (2 * γ * ε) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hdiss hT.le]
  refine ⟨?_, hGmem, hmass, hGenergy, hfinal⟩
  -- the weak momentum gradient of the time integral
  obtain ⟨C, hC⟩ := hw.bdd
  have hGloc : ∀ K : Set (GKEK.Phase d), IsCompact K →
      IntegrableOn (fun z : ℝ × GKEK.Phase d => Classical.choose hw.grad z.1 z.2)
        (Set.Icc 0 T ×ˢ K) volume := fun K hK =>
    integratedPenaltyEnergy_localL1 (GKEK.gibbs U ε) T hlower (Classical.choose hw.grad)
      hgrad.1 hsq K hK
  have hust : StronglyMeasurable u := by
    have h : StronglyMeasurable
        (fun x => ∫ t, w t x ∂(volume.restrict (Set.Ioc (0 : ℝ) T))) :=
      hw.meas.stronglyMeasurable.integral_prod_left
    have hu : u = fun x => ∫ t, w t x ∂(volume.restrict (Set.Ioc (0 : ℝ) T)) := by
      funext x
      change ∫ t in (0 : ℝ)..T, w t x = _
      rw [intervalIntegral.integral_of_le hT.le]
    rw [hu]
    exact h
  have hubound : ∀ x, ‖u x‖ ≤ C * T := by
    intro x
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T) (C := C)
      (f := fun t => w t x) (fun t ht => by
        rw [Set.uIoc_of_le hT.le] at ht
        simpa only [Real.norm_eq_abs] using hC t ht.1.le x)
    change ‖∫ t in (0 : ℝ)..T, w t x‖ ≤ C * T
    simpa [abs_of_pos hT, sub_zero] using h
  refine ⟨isOpen_univ, hGstrong.aestronglyMeasurable, ?_, ?_, ?_⟩
  · intro K hK _
    have integratedPenaltyEnergyKFinite : IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa using hK.measure_lt_top⟩
    exact MemLp.of_bound hust.aestronglyMeasurable (C * T) (ae_of_all _ hubound)
  · intro K hK _
    obtain ⟨c, hc, hle⟩ := hlower K hK
    exact MemLp.of_measure_le_smul hc hle (hGmem.mono_measure Measure.restrict_le_self)
  · intro φ hφ _ i
    rw [Measure.restrict_univ]
    exact integratedPenaltyEnergy_weak_identity w (Classical.choose hw.grad) T C hT hC
      hw.meas hgrad.1 hGloc hgrad.2.2 φ hφ i

end GKEK.Internal.Assembly

end
