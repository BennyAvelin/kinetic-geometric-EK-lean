/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqWeightedControlChain
public import GeometricKineticEK.Helper.Wells.EqWeightedControlRatio
public import GeometricKineticEK.Helper.Wells.PropWeightedControlCubeOscillation

/-!
# Global weighted control from finite low-energy cube chains
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GKEK.Internal.Wells

private theorem weightedControlContinuousPhaseQ {d : ℕ} (i : Fin d) :
    Continuous (fun z : GKEK.Phase d => z.q i) := by
  change Continuous (fun z : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
    (WithLp.fst z) i)
  exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp
    (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d))

private theorem weightedControlContinuousPhaseP {d : ℕ} (i : Fin d) :
    Continuous (fun z : GKEK.Phase d => z.p i) := by
  change Continuous (fun z : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
    (WithLp.snd z) i)
  exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp
    (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d))

private theorem weightedControlPhaseCubeOpen {d : ℕ} (x : GKEK.Phase d)
    (rq rp : ℝ) : IsOpen (phaseProductCube x rq rp) := by
  unfold phaseProductCube
  rw [Set.ofPred_and, Set.ofPred_forall, Set.ofPred_forall]
  refine (isOpen_iInter_of_finite fun i => ?_).inter
    (isOpen_iInter_of_finite fun i => ?_)
  · exact isOpen_lt
      (continuous_abs.comp ((weightedControlContinuousPhaseQ i).sub continuous_const))
      continuous_const
  · exact isOpen_lt
      (continuous_abs.comp ((weightedControlContinuousPhaseP i).sub continuous_const))
      continuous_const

private theorem weightedControlNormLeCard {d : ℕ} (x : GKEK.Pos d)
    {r : ℝ} (hr : 0 ≤ r) (hcoord : ∀ i : Fin d, |x i| ≤ r) :
    ‖x‖ ≤ (d : ℝ) * r := by
  have hsquare : ‖x‖ ^ 2 ≤ ((d : ℝ) * r) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ i : Fin d, x i ^ 2 ≤ ∑ _i : Fin d, r ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have habs : |x i| ^ 2 ≤ r ^ 2 :=
          (sq_le_sq₀ (a := |x i|) (b := r) (abs_nonneg _) hr).mpr (hcoord i)
        nlinarith [sq_abs (x i), habs]
      _ = (d : ℝ) * r ^ 2 := by simp
      _ ≤ ((d : ℝ) * r) ^ 2 := by
        by_cases hdz : d = 0
        · simp [hdz]
        · have hd : (1 : ℝ) ≤ d := by
            exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hdz)
          nlinarith [sq_nonneg ((d : ℝ) * r), sq_nonneg r]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hr)).mp hsquare

private theorem weightedControlPhaseDistLe {d : ℕ} (x y : GKEK.Phase d)
    (rq rp : ℝ) (hrq : 0 ≤ rq) (hrp : 0 ≤ rp)
    (hq : ∀ i : Fin d, |y.q i - x.q i| ≤ rq)
    (hp : ∀ i : Fin d, |y.p i - x.p i| ≤ rp) :
    dist y x ≤ (d : ℝ) * (rq + rp) := by
  have hqnorm : ‖y.q - x.q‖ ≤ (d : ℝ) * rq :=
    weightedControlNormLeCard (y.q - x.q) hrq (by
      intro i
      simpa using hq i)
  have hpnorm : ‖y.p - x.p‖ ≤ (d : ℝ) * rp :=
    weightedControlNormLeCard (y.p - x.p) hrp (by
      intro i
      simpa using hp i)
  have hnormsq : ‖y - x‖ ^ 2 = ‖y.q - x.q‖ ^ 2 + ‖y.p - x.p‖ ^ 2 := by
    simpa [GKEK.Phase.q, GKEK.Phase.p] using
      (WithLp.prod_norm_sq_eq_of_L2 (y - x))
  rw [dist_eq_norm]
  have hqSq : ‖y.q - x.q‖ ^ 2 ≤ ((d : ℝ) * rq) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hrq)).2 hqnorm
  have hpSq : ‖y.p - x.p‖ ^ 2 ≤ ((d : ℝ) * rp) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hrp)).2 hpnorm
  have hcross : 0 ≤ 2 * ((d : ℝ) * rq) * ((d : ℝ) * rp) := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hrq hrp))).mp
  rw [hnormsq]
  nlinarith [hqSq, hpSq, hcross]

private theorem weightedControlPhaseCubeFacts {d : ℕ} (hd : 0 < d)
    (x : GKEK.Phase d) (rq rp : ℝ) (hrq : 0 < rq) (hrp : 0 < rp) :
    MeasurableSet (phaseProductCube x rq rp) ∧
      0 < volume (phaseProductCube x rq rp) ∧ volume (phaseProductCube x rq rp) < ⊤ := by
  have hopen := weightedControlPhaseCubeOpen x rq rp
  have hnonempty : (phaseProductCube x rq rp).Nonempty := by
    refine ⟨x, ?_⟩
    simp [phaseProductCube, hrq, hrp]
  have hpos : 0 < volume (phaseProductCube x rq rp) :=
    hopen.measure_pos volume hnonempty
  have hball : phaseProductCube x rq rp ⊆ Metric.ball x ((d : ℝ) * (rq + rp) + 1) := by
    intro y hy
    have hy' : (∀ i : Fin d, |y.q i - x.q i| < rq) ∧
        ∀ i : Fin d, |y.p i - x.p i| < rp := by
      simpa [phaseProductCube] using hy
    have hdist := weightedControlPhaseDistLe x y rq rp hrq.le hrp.le
      (fun i => (hy'.1 i).le) (fun i => (hy'.2 i).le)
    apply Metric.mem_ball.mpr
    have hr : 0 < (d : ℝ) * (rq + rp) + 1 := by positivity
    exact lt_of_le_of_lt (by simpa [dist_comm] using hdist) (by linarith)
  have hfinite : volume (phaseProductCube x rq rp) < ⊤ :=
    (measure_mono hball).trans_lt measure_ball_lt_top
  exact ⟨hopen.measurableSet, hpos, hfinite⟩

private theorem weightedControlGibbsDensityContinuous {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (ε : ℝ) :
    Continuous (GKEK.gibbsDensity U ε) := by
  have hq : Continuous (fun x : GKEK.Phase d => x.q) :=
    WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
  have hp : Continuous (fun x : GKEK.Phase d => x.p) :=
    WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
  have hham : Continuous (GKEK.ham U) := by
    change Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    have hkin : Continuous (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) := by
      exact ((continuous_norm.comp hp).pow 2).div_const (2 : ℝ)
    exact (hUlip.continuous.comp hq).add hkin
  change Continuous (fun x => Real.exp (-GKEK.ham U x / ε))
  exact Real.continuous_exp.comp (hham.neg.div_const ε)

private theorem weightedControlGibbsIntegralEq {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (ε : ℝ) (s : Set (GKEK.Phase d))
    (hs : MeasurableSet s) (f : GKEK.Phase d → ℝ) :
    (∫ x in s, f x ∂GKEK.gibbs U ε) =
      ∫ x in s, GKEK.gibbsDensity U ε x * f x ∂volume := by
  have hρ := weightedControlGibbsDensityContinuous U hUlip ε
  have hmeas : Measurable (fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)) :=
    ENNReal.measurable_ofReal.comp hρ.measurable
  change (∫ x in s, f x ∂volume.withDensity
      (fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x))) = _
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hmeas
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top) f hs]
  apply setIntegral_congr_fun hs
  intro x hx
  have hreal : (ENNReal.ofReal (GKEK.gibbsDensity U ε x)).toReal =
      GKEK.gibbsDensity U ε x := by
    exact ENNReal.toReal_ofReal (Real.exp_nonneg _)
  change (ENNReal.ofReal (GKEK.gibbsDensity U ε x)).toReal • f x =
    GKEK.gibbsDensity U ε x * f x
  simp [hreal]

private theorem weightedControlGibbsDensityBounds {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hUnonneg : ∀ q, 0 ≤ U q) (ε : ℝ) (hε : 0 < ε) (x : GKEK.Phase d) :
    0 ≤ GKEK.gibbsDensity U ε x ∧ GKEK.gibbsDensity U ε x ≤ 1 := by
  have hham : 0 ≤ GKEK.ham U x := by
    exact add_nonneg (hUnonneg x.q) (by positivity)
  constructor
  · exact Real.exp_nonneg _
  · change Real.exp (-GKEK.ham U x / ε) ≤ 1
    calc
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hham) hε.le)
      _ = 1 := Real.exp_zero

private theorem weightedControlGibbsIntegralUpper {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hUnonneg : ∀ q, 0 ≤ U q) (ε : ℝ) (hε : 0 < ε)
    (s : Set (GKEK.Phase d)) (hs : MeasurableSet s)
    (f : GKEK.Phase d → ℝ) (hf : Integrable f (volume.restrict s))
    (hfn : ∀ x ∈ s, 0 ≤ f x) (C : ℝ)
    (hρ : ∀ x ∈ s, GKEK.gibbsDensity U ε x ≤ C) :
    (∫ x in s, f x ∂GKEK.gibbs U ε) ≤ C * ∫ x in s, f x ∂volume := by
  rw [weightedControlGibbsIntegralEq U hUlip ε s hs f]
  have hρcont := weightedControlGibbsDensityContinuous U hUlip ε
  have hρmeas : AEStronglyMeasurable (GKEK.gibbsDensity U ε) (volume.restrict s) :=
    hρcont.measurable.aestronglyMeasurable.restrict
  have hρbound : ∀ᵐ x ∂(volume.restrict s),
      ‖GKEK.gibbsDensity U ε x‖ ≤ 1 := by
    filter_upwards [] with x
    have h := weightedControlGibbsDensityBounds U hUnonneg ε hε x
    simpa [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
  have hleft : Integrable
      (fun x => GKEK.gibbsDensity U ε x * f x) (volume.restrict s) :=
    Integrable.bdd_mul hf hρmeas hρbound
  have hright : Integrable (fun x => C * f x) (volume.restrict s) := hf.const_mul C
  have hmono : (fun x => GKEK.gibbsDensity U ε x * f x) ≤ᵐ[volume.restrict s]
      (fun x => C * f x) := by
    filter_upwards [ae_restrict_mem hs] with x hx
    have hnon := hfn x hx
    have hρx := hρ x hx
    have hρpos := (weightedControlGibbsDensityBounds U hUnonneg ε hε x).1
    nlinarith
  calc
    _ ≤ ∫ x in s, C * f x ∂volume := setIntegral_mono_ae_restrict hleft hright hmono
    _ = C * ∫ x in s, f x ∂volume := by rw [integral_const_mul]

private theorem weightedControlGibbsIntegralLower {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hUnonneg : ∀ q, 0 ≤ U q) (ε : ℝ) (hε : 0 < ε)
    (s : Set (GKEK.Phase d)) (hs : MeasurableSet s)
    (f : GKEK.Phase d → ℝ) (hf : Integrable f (volume.restrict s))
    (hfn : ∀ x ∈ s, 0 ≤ f x) (K E : ℝ) (_hE : 0 ≤ E)
    (hρ : ∀ x ∈ s, K ≤ E * GKEK.gibbsDensity U ε x) :
    K * ∫ x in s, f x ∂volume ≤ E * ∫ x in s, f x ∂GKEK.gibbs U ε := by
  have hρcont := weightedControlGibbsDensityContinuous U hUlip ε
  have hρmeas : AEStronglyMeasurable (GKEK.gibbsDensity U ε) (volume.restrict s) :=
    hρcont.measurable.aestronglyMeasurable.restrict
  have hρbound : ∀ᵐ x ∂(volume.restrict s),
      ‖GKEK.gibbsDensity U ε x‖ ≤ 1 := by
    filter_upwards [] with x
    have h := weightedControlGibbsDensityBounds U hUnonneg ε hε x
    simpa [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
  have hmul : Integrable
      (fun x => GKEK.gibbsDensity U ε x * f x) (volume.restrict s) :=
    Integrable.bdd_mul hf hρmeas hρbound
  have hleft : Integrable (fun x => K * f x) (volume.restrict s) := hf.const_mul K
  have hright : Integrable
      (fun x => E * (GKEK.gibbsDensity U ε x * f x)) (volume.restrict s) := hmul.const_mul E
  have hmono : (fun x => K * f x) ≤ᵐ[volume.restrict s]
      (fun x => E * (GKEK.gibbsDensity U ε x * f x)) := by
    filter_upwards [ae_restrict_mem hs] with x hx
    have hnon := hfn x hx
    have hρx := hρ x hx
    nlinarith [_hE]
  calc
    _ = ∫ x in s, K * f x ∂volume := by rw [integral_const_mul]
    _ ≤ ∫ x in s, E * (GKEK.gibbsDensity U ε x * f x) ∂volume :=
      setIntegral_mono_ae_restrict hleft hright hmono
    _ = E * ∫ x in s, GKEK.gibbsDensity U ε x * f x ∂volume := by
      rw [integral_const_mul]
    _ = E * ∫ x in s, f x ∂GKEK.gibbs U ε := by
      rw [← weightedControlGibbsIntegralEq U hUlip ε s hs f]

private theorem weightedControlSquareIntegrable {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) : Integrable (fun x => f x ^ 2) μ := by
  have h := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  simpa [Real.norm_eq_abs, sq_abs] using h

private theorem weightedControlEnergyIntegrable {d : ℕ}
    {μ : Measure (GKEK.Phase d)} {G : GKEK.Phase d → GKEK.Pos d}
    {r : GKEK.Phase d → ℝ} (hG : MemLp G 2 μ) (hr : MemLp r 2 μ) :
    Integrable (fun x => ‖G x‖ ^ 2 + r x ^ 2) μ := by
  have hGsq := (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).1 hG
  have hrsq := weightedControlSquareIntegrable hr
  exact hGsq.add hrsq

private theorem weightedControlIntegralCover {d : ℕ} {J : ℕ}
    (V : Fin J → Set (GKEK.Phase d)) (μ : Measure (GKEK.Phase d))
    (f : GKEK.Phase d → ℝ) (hμf : Integrable f μ)
    (hf : ∀ x, 0 ≤ f x) (s : Set (GKEK.Phase d))
    (hcover : ∀ x, x ∈ s → ∃ j, x ∈ V j)
    (hs : MeasurableSet s)
    (hVmeas : ∀ j, MeasurableSet (V j)) :
    ∫ x in s, f x ∂μ ≤ ∑ j : Fin J, ∫ x in V j, f x ∂μ := by
  classical
  have hsumInt : Integrable (fun x => ∑ j : Fin J, (V j).indicator f x) μ := by
    apply integrable_finsetSum Finset.univ
    intro j hj
    exact hμf.indicator (hVmeas j)
  have hpoint : s.indicator f ≤ fun x => ∑ j : Fin J, (V j).indicator f x := by
    intro x
    have hterm_nonneg (k : Fin J) : 0 ≤ (V k).indicator f x := by
      by_cases hxk : x ∈ V k
      · simp [Set.indicator_of_mem hxk, hf x]
      · simp [Set.indicator, hxk]
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      obtain ⟨j, hj⟩ := hcover x hx
      have hle : f x ≤ ∑ j : Fin J, (V j).indicator f x := by
        calc
          f x = (V j).indicator f x := by simp [hj]
          _ ≤ ∑ k : Fin J, (V k).indicator f x :=
            Finset.single_le_sum
              (s := Finset.univ)
              (f := fun k : Fin J => (V k).indicator f x)
              (fun k hk => hterm_nonneg k) (Finset.mem_univ j)
      exact hle
    · simp only [Set.indicator, hx, ↓reduceIte]
      apply Finset.sum_nonneg
      intro j hj
      exact hterm_nonneg j
  have hleft : Integrable (s.indicator f) μ := hμf.indicator hs
  have hmono := integral_mono_ae hleft hsumInt (ae_of_all μ hpoint)
  have hsumEq : (∫ x, ∑ j : Fin J, (V j).indicator f x ∂μ) =
      ∑ j : Fin J, ∫ x, (V j).indicator f x ∂μ := by
    exact integral_finsetSum Finset.univ (fun j hj => hμf.indicator (hVmeas j))
  have hleftEq : (∫ x in s, f x ∂μ) = ∫ x, s.indicator f x ∂μ :=
    (integral_indicator hs).symm
  have hterm (j : Fin J) : (∫ x, (V j).indicator f x ∂μ) = ∫ x in V j, f x ∂μ :=
    integral_indicator (hVmeas j)
  calc
    ∫ x in s, f x ∂μ = ∫ x, s.indicator f x ∂μ := hleftEq
    _ ≤ ∫ x, ∑ j : Fin J, (V j).indicator f x ∂μ := hmono
    _ = ∑ j : Fin J, ∫ x in V j, f x ∂μ := by rw [hsumEq]; simp only [hterm]

/-! The final global inequality is the sum of the weighted chain estimates on the finite cover of
`{ham U ≤ R}`, plus the integral on the complementary high-energy region (equation
(eq:weighted-control)). -/
/-- The global weighted kinetic control estimate (equation (eq:weighted-control)). -/
theorem weighted_control_global {d : ℕ} (hd : 0 < d) (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (q_a q_b : GKEK.Pos d) (hStanding : GKEK.Standing U q_a q_b)
    (γ lam R η : ℝ) (hγ : 0 < γ) (hη : 0 < η)
    (hlam : max (U q_a) (U q_b) < lam ∧
      lam < GKEK.Raw.commHeight U (GKEK.Phase.mk q_a 0) (GKEK.Phase.mk q_b 0))
    (hR : max (U q_a) (U q_b) < R)
    (A B : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (r_a r_b : ℝ) (hra : 0 < r_a) (hrb : 0 < r_b)
    (hAball : Metric.ball (GKEK.Phase.mk q_a 0) r_a ⊆ A.1)
    (hBball : Metric.ball (GKEK.Phase.mk q_b 0) r_b ⊆ B.1)
    (hAwell : A.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_a 0))
    (hBwell : B.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_b 0)) :
    ∃ Cη : ℝ, 0 ≤ Cη ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (u r : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d),
        MemLp u 2 (GKEK.gibbs U ε) → MemLp G 2 (GKEK.gibbs U ε) →
        MemLp r 2 (GKEK.gibbs U ε) → GKEK.HasWeakMomentumGradientOn Set.univ u G →
        GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε u r →
        ∫ x, u x ^ 2 ∂GKEK.gibbs U ε ≤
          Cη * Real.exp (η / ε) *
            (∫ x, ‖G x‖ ^ 2 ∂GKEK.gibbs U ε +
              ∫ x, r x ^ 2 ∂GKEK.gibbs U ε +
              ∫ x in interior A.1 ∪ interior B.1, u x ^ 2 ∂GKEK.gibbs U ε) +
            ∫ x in {x | R ≤ GKEK.ham U x}, u x ^ 2 ∂GKEK.gibbs U ε := by
  classical
  have hAballInt : Metric.ball (GKEK.Phase.mk q_a 0) r_a ⊆ interior A.1 :=
    Metric.isOpen_ball.subset_interior_iff.mpr hAball
  have hBballInt : Metric.ball (GKEK.Phase.mk q_b 0) r_b ⊆ interior B.1 :=
    Metric.isOpen_ball.subset_interior_iff.mpr hBball
  obtain ⟨J, hJ, centers, radiiQ, radiiP, pathRadii, hradii, lengths, chainCenters,
    endpoints, hendpoints, hcoverLow, henergyImage, hoverlapStart, hoverlapPath,
    hterminalBall, hheightCover, hheightPath, _heightForceBound, _hheightForceBound,
    hforce⟩ :=
    weighted_control_height hd U q_a q_b hStanding A.1 B.1
      ⟨r_a, hra, hAballInt⟩ ⟨r_b, hrb, hBballInt⟩ R η hR hη
  let L : Fin J → ℕ := fun j => lengths j + 1
  let V : Fin J → Set (GKEK.Phase d) := fun j =>
    phaseProductCube (centers j) (radiiQ j) (radiiP j)
  let Q : ∀ j : Fin J, Fin (L j + 1) → Set (GKEK.Phase d) := fun j =>
    Fin.cases (V j) (fun k => phaseProductCube (chainCenters j k)
      (pathRadii j) (pathRadii j))
  let D : Fin J → Set (GKEK.Phase d) := fun j =>
    Metric.ball (endpoints j) (Classical.choose (hterminalBall j))
  have hDball : ∀ j, ∃ ρ : ℝ, 0 < ρ ∧
      D j = Metric.ball (endpoints j) ρ ∧
      Metric.ball (endpoints j) ρ ⊆
        phaseProductCube (chainCenters j (Fin.last (lengths j))) (pathRadii j) (pathRadii j) ∩
          (interior A.1 ∪ interior B.1) := by
    intro j
    let ρ := Classical.choose (hterminalBall j)
    have hρ := Classical.choose_spec (hterminalBall j)
    refine ⟨ρ, hρ.1, rfl, ?_⟩
    exact hρ.2
  have hVfacts (j : Fin J) := weightedControlPhaseCubeFacts hd (centers j)
    (radiiQ j) (radiiP j) (hradii j).1 (hradii j).2.1
  have hQfacts : ∀ j k, MeasurableSet (Q j k) ∧
      0 < volume (Q j k) ∧ volume (Q j k) < ⊤ := by
    intro j k
    cases k using Fin.cases with
    | zero => simpa [Q, V] using hVfacts j
    | succ k =>
        simpa [Q, L] using weightedControlPhaseCubeFacts hd (chainCenters j k)
          (pathRadii j) (pathRadii j) (hradii j).2.2 (hradii j).2.2
  have hDfacts : ∀ j, MeasurableSet (D j) ∧ 0 < volume (D j) ∧ volume (D j) < ⊤ := by
    intro j
    rcases hDball j with ⟨ρ, hρ, heq, hsub⟩
    rw [heq]
    exact ⟨measurableSet_ball, Metric.measure_ball_pos volume _ hρ,
      measure_ball_lt_top⟩
  have hVcover : ∀ j, V j ⊆ ⋃ k : Fin (L j + 1), Q j k := by
    intro j x hx
    refine Set.mem_iUnion.mpr ⟨0, ?_⟩
    simpa [Q, V] using hx
  have hVvol : ∀ j, 0 < volume (V j) ∧ volume (V j) < ⊤ := by
    intro j
    exact ⟨(hVfacts j).2.1, (hVfacts j).2.2⟩
  have hDvol : ∀ j, 0 < volume (D j) ∧ volume (D j) < ⊤ := by
    intro j
    exact ⟨(hDfacts j).2.1, (hDfacts j).2.2⟩
  have hQvol : ∀ j k, 0 < volume (Q j k) ∧ volume (Q j k) < ⊤ := by
    intro j k
    exact ⟨(hQfacts j k).2.1, (hQfacts j k).2.2⟩
  have hVmeas : ∀ j, MeasurableSet (V j) := fun j => (hVfacts j).1
  have hDmeas : ∀ j, MeasurableSet (D j) := fun j => (hDfacts j).1
  have hQmeas : ∀ j k, MeasurableSet (Q j k) := fun j k => (hQfacts j k).1
  have hoverlap0 : ∀ j, 0 < volume (V j ∩ Q j 0) := by
    intro j
    simpa [Q, V] using (hVvol j).1
  have hoverlap : ∀ j (k : Fin (L j)),
      0 < volume (Q j k.castSucc ∩ Q j k.succ) := by
    intro j k
    cases k using Fin.cases with
    | zero =>
        change 0 < volume (V j ∩
          phaseProductCube (chainCenters j 0) (pathRadii j) (pathRadii j))
        simpa [V] using hoverlapStart j
    | succ k =>
        change 0 < volume
          (phaseProductCube (chainCenters j k.castSucc) (pathRadii j) (pathRadii j) ∩
            phaseProductCube (chainCenters j k.succ) (pathRadii j) (pathRadii j))
        exact hoverlapPath j k
  have hfinal : ∀ j, D j ⊆ Q j (Fin.last (L j)) := by
    intro j
    rcases hDball j with ⟨ρ, hρ, heq, hsub⟩
    rw [heq]
    change Metric.ball (endpoints j) ρ ⊆
      phaseProductCube (chainCenters j (Fin.last (lengths j))) (pathRadii j) (pathRadii j)
    exact hsub.trans Set.inter_subset_left
  let forceDomain : Set (GKEK.Pos d) :=
    {q | (∃ j, ∃ p, GKEK.Phase.mk q p ∈
          phaseProductCube (centers j) (radiiQ j) (radiiP j)) ∨
      ∃ j, ∃ k : Fin (lengths j + 1), ∃ p,
        GKEK.Phase.mk q p ∈
          phaseProductCube (chainCenters j k) (pathRadii j) (pathRadii j)}
  have hforceMem : MemLp (gradient U) ⊤ (volume.restrict forceDomain) := by
    simpa [GKEK.EssentiallyBoundedVectorOn, forceDomain] using hforce
  let forceBound : ℝ := lpNorm (gradient U) ⊤ (volume.restrict forceDomain)
  have hforceBound : 0 ≤ forceBound := MeasureTheory.lpNorm_nonneg
  have hforceAE : ∀ᵐ q ∂(volume.restrict forceDomain),
      ‖gradient U q‖ ≤ forceBound := by
    simpa [forceBound] using MeasureTheory.ae_le_lpNorm_exponent_top hforceMem
  have hforceBoundLocal : ∀ j (k : Option (Fin (lengths j + 1))),
      ∀ᵐ q ∂(volume.restrict
        {q | ∀ i : Fin d, |q i - (k.elim (centers j) (chainCenters j)).q i| <
          k.elim (radiiQ j) (fun _ => pathRadii j)}),
        ‖gradient U q‖ ≤ forceBound := by
    intro j k
    have hsubset : {q | ∀ i : Fin d,
        |q i - (k.elim (centers j) (chainCenters j)).q i| <
          k.elim (radiiQ j) (fun _ => pathRadii j)} ⊆ forceDomain := by
      intro q hq
      rcases k with _ | k
      · left
        refine ⟨j, (centers j).p, ?_⟩
        simp only [phaseProductCube]
        constructor
        · change ∀ i : Fin d, |q i - (centers j).q i| < radiiQ j at hq
          simpa [GKEK.Phase.q, GKEK.Phase.mk] using hq
        · intro i
          simp [GKEK.Phase.p, GKEK.Phase.mk, (hradii j).2.1]
      · right
        refine ⟨j, k, (chainCenters j k).p, ?_⟩
        simp only [phaseProductCube]
        constructor
        · change ∀ i : Fin d, |q i - (chainCenters j k).q i| < pathRadii j at hq
          simpa [GKEK.Phase.q, GKEK.Phase.mk] using hq
        · intro i
          simp [GKEK.Phase.p, GKEK.Phase.mk, (hradii j).2.2]
    have hbound := hforceAE.filter_mono
      (MeasureTheory.ae_mono (Measure.restrict_mono hsubset le_rfl))
    exact hbound
  obtain ⟨Cosc, hCosc, hosc⟩ :=
    weighted_control_cube_oscillation hd U hU_lip hU_nonneg hU_confined q_a q_b
      hStanding γ lam R η hγ hη hlam hR A B hAB r_a r_b hra hrb hAball hBball
      hAwell hBwell centers radiiQ radiiP pathRadii hradii lengths chainCenters
      forceBound hforceBound hforceBoundLocal
  obtain ⟨Cchain, hCchain, hchain⟩ := weighted_control_chain
    (V := V) (L := L) (Q := Q) (D := D)
    (hVmeas) (hDmeas) (hQmeas) hVvol hDvol hQvol hVcover hoverlap0 hoverlap hfinal
    η Cosc hη hCosc
  let chainSet : Fin J → Set (GKEK.Phase d) := fun j => ⋃ k : Fin (L j + 1), Q j k
  have hVnonempty : ∀ j, (V j).Nonempty := by
    intro j
    refine ⟨centers j, ?_⟩
    simp [V, phaseProductCube, (hradii j).1, (hradii j).2.1]
  have hVlower : ∀ j, ∃ m : ℝ, ∀ x ∈ V j, m ≤ GKEK.ham U x := by
    intro j
    refine ⟨0, ?_⟩
    intro x hx
    exact add_nonneg (hU_nonneg x.q) (by positivity)
  have hchainEnergy : ∀ j x, x ∈ chainSet j →
      GKEK.ham U x ≤ sInf (GKEK.ham U '' V j) + η / 2 := by
    intro j x hx
    rcases Set.mem_iUnion.mp hx with ⟨k, hxk⟩
    cases k using Fin.cases with
    | zero => simpa [Q, V] using hheightCover j x hxk
    | succ k => simpa [Q, L] using hheightPath j k x hxk
  let h_j : Fin J → ℝ := fun j => sInf (GKEK.ham U '' V j)
  let terminal : Set (GKEK.Phase d) := interior A.1 ∪ interior B.1
  have hterminalSub : ∀ j, D j ⊆ terminal := by
    intro j x hx
    rcases hDball j with ⟨ρ, hρ, heq, hsub⟩
    have hx' : x ∈ Metric.ball (endpoints j) ρ := by simpa [heq] using hx
    exact (hsub hx').2
  let countTotal : ℝ :=
    (∑ j : Fin J, ((L j + 1 : ℕ) : ℝ)) + (J : ℝ)
  let Cη : ℝ := Cchain * countTotal
  have hCη : 0 ≤ Cη := by positivity
  refine ⟨Cη, hCη, ?_⟩
  intro ε hε hε1 u r G hu hG hr hweak hEq
  have hlocal : ∀ j k, MemLp u 2 (volume.restrict (Q j k)) ∧
      MemLp G 2 (volume.restrict (Q j k)) ∧
      MemLp r 2 (volume.restrict (Q j k)) ∧
      (∫ x in Q j k,
        (u x - (volume (Q j k)).toReal⁻¹ * ∫ y in Q j k, u y ∂volume) ^ 2 ∂volume ≤
          Cosc * ∫ x in Q j k, (‖G x‖ ^ 2 + r x ^ 2) ∂volume) := by
    intro j k
    cases k using Fin.cases with
    | zero => simpa [Q, V, L] using hosc ε hε hε1 u r G hu hG hr hweak hEq j none
    | succ k => simpa [Q, L] using hosc ε hε hε1 u r G hu hG hr hweak hEq j (some k)
  have hoscBound : ∀ j k,
      ∫ x in Q j k,
        (u x - (volume (Q j k)).toReal⁻¹ * ∫ y in Q j k, u y ∂volume) ^ 2 ∂volume ≤
          Cosc * ∫ x in Q j k, (‖G x‖ ^ 2 + r x ^ 2) ∂volume :=
    fun j k => (hlocal j k).2.2.2
  have hratio : ∀ j, (∀ x ∈ V j,
      GKEK.gibbsDensity U ε x ≤ Real.exp (-h_j j / ε)) ∧
      ∀ x ∈ chainSet j,
        Real.exp (-h_j j / ε) ≤
          Real.exp (η / (2 * ε)) * GKEK.gibbsDensity U ε x := by
    intro j
    have hratioj := weighted_control_ratio U ε η hε hη (V j) (chainSet j)
      (hVnonempty j) (hVlower j) (hchainEnergy j)
    simpa [h_j] using ⟨hratioj.1, hratioj.2.2⟩
  have hchainEstimate : ∀ j,
      ∫ x in V j, u x ^ 2 ∂volume ≤ Cchain *
        (∑ k : Fin (L j + 1), ∫ x in Q j k, (‖G x‖ ^ 2 + r x ^ 2) ∂volume +
          ∫ x in D j, u x ^ 2 ∂volume) := by
    intro j
    exact hchain u r G
      (by
        intro j' k
        exact ⟨(hlocal j' k).1, (hlocal j' k).2.1, (hlocal j' k).2.2.1⟩)
      hoscBound j
  have henergyNonneg (x : GKEK.Phase d) : 0 ≤ ‖G x‖ ^ 2 + r x ^ 2 := by positivity
  have huNonneg (x : GKEK.Phase d) : 0 ≤ u x ^ 2 := by positivity
  have hglobalEnergyInt : Integrable (fun x => ‖G x‖ ^ 2 + r x ^ 2)
      (GKEK.gibbs U ε) := weightedControlEnergyIntegrable hG hr
  have huGlobalInt : Integrable (fun x => u x ^ 2) (GKEK.gibbs U ε) :=
    weightedControlSquareIntegrable hu
  let Eall : ℝ := ∫ x, (‖G x‖ ^ 2 + r x ^ 2) ∂GKEK.gibbs U ε
  let Iterm : ℝ := ∫ x in terminal, u x ^ 2 ∂GKEK.gibbs U ε
  let Ehalf : ℝ := Real.exp (η / (2 * ε))
  let Efull : ℝ := Real.exp (η / ε)
  have hEhalf : 0 ≤ Ehalf := by positivity
  have hEfull : 0 ≤ Efull := by positivity
  have hEhalfLe : Ehalf ≤ Efull := by
    apply Real.exp_le_exp.mpr
    have hε' : 0 < 2 * ε := by positivity
    have harg : η / (2 * ε) ≤ η / ε := by
      rw [div_le_div_iff₀ hε' hε]
      nlinarith [mul_pos hη hε]
    exact harg
  have hhamCont : Continuous (GKEK.ham U) := by
    have hq : Continuous (fun x : GKEK.Phase d => x.q) :=
      WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
    have hp : Continuous (fun x : GKEK.Phase d => x.p) :=
      WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
    change Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    have hkin : Continuous (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) := by
      exact ((continuous_norm.comp hp).pow 2).div_const (2 : ℝ)
    exact (hU_lip.continuous.comp hq).add hkin
  have hlowMeas : MeasurableSet {x : GKEK.Phase d | GKEK.ham U x < R} :=
    measurableSet_lt hhamCont.measurable measurable_const
  have hlowBound :
      ∫ x in {x | GKEK.ham U x < R}, u x ^ 2 ∂GKEK.gibbs U ε ≤
        Cη * Efull * (Eall + Iterm) := by
    have hcoverInt := weightedControlIntegralCover V (GKEK.gibbs U ε)
      (fun x => u x ^ 2) huGlobalInt huNonneg {x | GKEK.ham U x < R}
      (by
        intro x hx
        obtain ⟨j, hxj⟩ := hcoverLow x (le_of_lt hx)
        exact ⟨j, hxj⟩) hlowMeas hVmeas
    calc
      _ ≤ ∑ j : Fin J, ∫ x in V j, u x ^ 2 ∂GKEK.gibbs U ε := hcoverInt
      _ ≤ ∑ j : Fin J,
          Real.exp (-h_j j / ε) * ∫ x in V j, u x ^ 2 ∂volume := by
        apply Finset.sum_le_sum
        intro j hj
        apply weightedControlGibbsIntegralUpper U hU_lip hU_nonneg ε hε
          (V j) (hVmeas j) (fun x => u x ^ 2)
          (weightedControlSquareIntegrable (hlocal j 0).1)
          (fun x _ => sq_nonneg _) (Real.exp (-h_j j / ε)) (hratio j).1
      _ ≤ ∑ j : Fin J, Real.exp (-h_j j / ε) * (Cchain *
          (∑ k : Fin (L j + 1), ∫ x in Q j k,
            (‖G x‖ ^ 2 + r x ^ 2) ∂volume + ∫ x in D j, u x ^ 2 ∂volume)) := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left (hchainEstimate j) (by positivity)
      _ ≤ ∑ j : Fin J, Ehalf * Cchain *
          (∑ k : Fin (L j + 1), ∫ x in Q j k,
            ‖G x‖ ^ 2 + r x ^ 2 ∂GKEK.gibbs U ε +
            ∫ x in D j, u x ^ 2 ∂GKEK.gibbs U ε) := by
        apply Finset.sum_le_sum
        intro j hj
        have hsumQ : ∀ k : Fin (L j + 1),
            Real.exp (-h_j j / ε) *
              ∫ x in Q j k, (‖G x‖ ^ 2 + r x ^ 2) ∂volume ≤
            Ehalf * ∫ x in Q j k, (‖G x‖ ^ 2 + r x ^ 2) ∂GKEK.gibbs U ε := by
          intro k
          apply weightedControlGibbsIntegralLower U hU_lip hU_nonneg ε hε
            (Q j k) (hQmeas j k) (fun x => ‖G x‖ ^ 2 + r x ^ 2)
            (weightedControlEnergyIntegrable (hlocal j k).2.1 (hlocal j k).2.2.1)
            (fun x _ => henergyNonneg x) (Real.exp (-h_j j / ε)) Ehalf
            (by positivity)
            (fun x hx => by
              have hratiox := (hratio j).2 x (Set.mem_iUnion.mpr ⟨k, hx⟩)
              simpa [Ehalf] using hratiox)
        have hDterm : Real.exp (-h_j j / ε) *
            ∫ x in D j, u x ^ 2 ∂volume ≤
          Ehalf * ∫ x in D j, u x ^ 2 ∂GKEK.gibbs U ε := by
          apply weightedControlGibbsIntegralLower U hU_lip hU_nonneg ε hε
            (D j) (hDmeas j) (fun x => u x ^ 2)
            ((weightedControlSquareIntegrable (hlocal j (Fin.last (L j))).1).mono_measure
              (Measure.restrict_mono (hfinal j) le_rfl))
            (fun x _ => sq_nonneg _) (Real.exp (-h_j j / ε)) Ehalf
            (by positivity)
            (fun x hx => by
              have hratiox := (hratio j).2 x (hfinal j hx |> fun h =>
                Set.mem_iUnion.mpr ⟨Fin.last (L j), h⟩)
              simpa [Ehalf] using hratiox)
        have hCchain0 : 0 ≤ Cchain := hCchain
        have hterms0 : 0 ≤
            (∑ k : Fin (L j + 1), ∫ x in Q j k,
              (‖G x‖ ^ 2 + r x ^ 2) ∂volume) + ∫ x in D j, u x ^ 2 ∂volume := by
          positivity
        dsimp [Ehalf]
        have hsumQ' :
            (∑ k : Fin (L j + 1), Real.exp (-h_j j / ε) *
              ∫ x in Q j k, (‖G x‖ ^ 2 + r x ^ 2) ∂volume) ≤
            ∑ k : Fin (L j + 1), Ehalf *
              ∫ x in Q j k, (‖G x‖ ^ 2 + r x ^ 2) ∂GKEK.gibbs U ε := by
          apply Finset.sum_le_sum
          intro k hk
          exact hsumQ k
        have hcombined := add_le_add hsumQ' hDterm
        have hcombined' : Real.exp (-h_j j / ε) *
            ((∑ k : Fin (L j + 1), ∫ x in Q j k,
              (‖G x‖ ^ 2 + r x ^ 2) ∂volume) + ∫ x in D j, u x ^ 2 ∂volume) ≤
            Ehalf * ((∑ k : Fin (L j + 1), ∫ x in Q j k,
              (‖G x‖ ^ 2 + r x ^ 2) ∂GKEK.gibbs U ε) +
              ∫ x in D j, u x ^ 2 ∂GKEK.gibbs U ε) := by
          calc
            _ = (∑ k : Fin (L j + 1), Real.exp (-h_j j / ε) *
                ∫ x in Q j k, (‖G x‖ ^ 2 + r x ^ 2) ∂volume) +
                Real.exp (-h_j j / ε) * ∫ x in D j, u x ^ 2 ∂volume := by
                  rw [mul_add, Finset.mul_sum]
            _ ≤ _ := hcombined
            _ = _ := by rw [mul_add, Finset.mul_sum]
        have hscaled := mul_le_mul_of_nonneg_left hcombined' hCchain0
        nlinarith [hscaled]
      _ ≤ Cη * Efull * (Eall + Iterm) := by
        have hsumQglobal : ∀ j : Fin J,
            ∑ k : Fin (L j + 1),
                ∫ x in Q j k, (‖G x‖ ^ 2 + r x ^ 2) ∂GKEK.gibbs U ε ≤
              ((L j + 1 : ℕ) : ℝ) * Eall := by
          intro j
          calc
            _ ≤ ∑ _k : Fin (L j + 1), Eall := by
              apply Finset.sum_le_sum
              intro k hk
              exact setIntegral_le_integral hglobalEnergyInt
                (ae_of_all _ fun x => henergyNonneg x)
            _ = _ := by simp [Eall]
        have hsumDglobal : ∀ j : Fin J,
            ∫ x in D j, u x ^ 2 ∂GKEK.gibbs U ε ≤ Iterm := by
          intro j
          exact setIntegral_mono_set
            (huGlobalInt.mono_measure Measure.restrict_le_self)
            (ae_of_all _ fun x => huNonneg x)
            (ae_of_all _ (hterminalSub j))
        have hsumBound :
            ∑ j : Fin J, (∑ k : Fin (L j + 1),
              ∫ x in Q j k, (‖G x‖ ^ 2 + r x ^ 2) ∂GKEK.gibbs U ε +
              ∫ x in D j, u x ^ 2 ∂GKEK.gibbs U ε) ≤
              countTotal * (Eall + Iterm) := by
          calc
            _ ≤ ∑ j : Fin J, (((L j + 1 : ℕ) : ℝ) + 1) * (Eall + Iterm) := by
              apply Finset.sum_le_sum
              intro j hj
              have hEall : 0 ≤ Eall := integral_nonneg_of_ae
                (ae_of_all _ fun x => henergyNonneg x)
              have hIterm : 0 ≤ Iterm := integral_nonneg_of_ae
                (ae_of_all _ fun x => huNonneg x)
              calc
                _ ≤ ((L j + 1 : ℕ) : ℝ) * Eall + Iterm :=
                  add_le_add (hsumQglobal j) (hsumDglobal j)
                _ ≤ (((L j + 1 : ℕ) : ℝ) + 1) * (Eall + Iterm) := by
                  have hcount : 0 ≤ ((L j + 1 : ℕ) : ℝ) := by positivity
                  nlinarith [mul_nonneg hcount hIterm]
            _ = countTotal * (Eall + Iterm) := by
              rw [← Finset.sum_mul, Finset.sum_add_distrib]
              simp [countTotal]
        calc
          _ = Ehalf * Cchain *
              ∑ j : Fin J, (∑ k : Fin (L j + 1),
                ∫ x in Q j k, (‖G x‖ ^ 2 + r x ^ 2) ∂GKEK.gibbs U ε +
                ∫ x in D j, u x ^ 2 ∂GKEK.gibbs U ε) := by
            rw [← Finset.mul_sum]
          _ ≤ Ehalf * Cchain * (countTotal * (Eall + Iterm)) :=
            mul_le_mul_of_nonneg_left hsumBound (mul_nonneg hEhalf hCchain)
          _ = Cη * Ehalf * (Eall + Iterm) := by
            simp only [Cη, countTotal]
            ring_nf
          _ ≤ Cη * Efull * (Eall + Iterm) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hEhalfLe hCη) (by positivity)
  have hsplit :
      ∫ x, u x ^ 2 ∂GKEK.gibbs U ε =
        ∫ x in {x | GKEK.ham U x < R}, u x ^ 2 ∂GKEK.gibbs U ε +
          ∫ x in {x | R ≤ GKEK.ham U x}, u x ^ 2 ∂GKEK.gibbs U ε := by
    have hhighEq : {x : GKEK.Phase d | R ≤ GKEK.ham U x} =
        ({x | GKEK.ham U x < R})ᶜ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      exact not_lt.symm
    rw [hhighEq]
    exact (integral_add_compl hlowMeas huGlobalInt).symm
  calc
    _ = ∫ x in {x | GKEK.ham U x < R}, u x ^ 2 ∂GKEK.gibbs U ε +
        ∫ x in {x | R ≤ GKEK.ham U x}, u x ^ 2 ∂GKEK.gibbs U ε := hsplit
    _ ≤ Cη * Efull * (Eall + Iterm) +
        ∫ x in {x | R ≤ GKEK.ham U x}, u x ^ 2 ∂GKEK.gibbs U ε := by
      exact add_le_add hlowBound le_rfl
    _ = Cη * Real.exp (η / ε) *
        (∫ x, ‖G x‖ ^ 2 ∂GKEK.gibbs U ε +
          ∫ x, r x ^ 2 ∂GKEK.gibbs U ε +
          ∫ x in interior A.1 ∪ interior B.1, u x ^ 2 ∂GKEK.gibbs U ε) +
        ∫ x in {x | R ≤ GKEK.ham U x}, u x ^ 2 ∂GKEK.gibbs U ε := by
      simp only [Efull, Eall, Iterm, terminal]
      rw [integral_add (weightedControlSquareIntegrable hG.norm)
        (weightedControlSquareIntegrable hr)]

end GKEK.Internal.Wells

end
