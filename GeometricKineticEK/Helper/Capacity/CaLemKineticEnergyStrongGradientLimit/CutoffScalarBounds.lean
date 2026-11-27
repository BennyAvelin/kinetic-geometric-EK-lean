/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.PhaseDensity
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.PhaseOperatorBounds

/-!
# Scalar bounds for the kinetic energy cutoff
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Capacity

private theorem kineticGradientLimit_gibbsDensity_continuous {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U) :
    Continuous (GKEK.gibbsDensity U ε) := by
  have hU : Continuous U := LocallyLipschitz.continuous hUlip
  have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
    WithLp.continuous_fst 2 _ _
  have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
    WithLp.continuous_snd 2 _ _
  have hham : Continuous (fun x : GKEK.Phase d => GKEK.ham U x) := by
    convert (hU.comp hq).add (((continuous_norm.comp hp).pow 2).div_const 2) using 1
    ext x
    rfl
  change Continuous (fun x : GKEK.Phase d => Real.exp (-GKEK.ham U x / ε))
  exact Real.continuous_exp.comp (hham.neg.div_const ε)

private theorem kineticGradientLimit_integral_gibbs_eq_density {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U)
    (f : GKEK.Phase d → ℝ) :
    (∫ x, f x ∂GKEK.gibbs U ε) =
      ∫ x, GKEK.gibbsDensity U ε x * f x ∂volume := by
  rw [GKEK.gibbs, integral_withDensity_eq_integral_toReal_smul]
  · apply integral_congr_ae
    filter_upwards with x
    have hρ : 0 ≤ GKEK.gibbsDensity U ε x := le_of_lt (Real.exp_pos _)
    change (ENNReal.ofReal (GKEK.gibbsDensity U ε x)).toReal * f x = _
    rw [ENNReal.toReal_ofReal hρ]
  · exact (kineticGradientLimit_gibbsDensity_continuous U ε hUlip).measurable.ennreal_ofReal
  · filter_upwards with x
    exact ENNReal.ofReal_lt_top

/-- The strong gradient limit step in the proof of Lemma (ca:lem:kinetic-energy): fixed constants
bound both scalar Gibbs pairings uniformly over the bounded smooth factor and the locally
integrable. -/
theorem kineticGradientLimit_cutoffScalarBounds {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (χ : GKEK.Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ)
    (B : ℝ) (hB : 0 ≤ B) (N : ℝ≥0∞) (hN : N ≠ ⊤) :
    ∃ A D : ℝ, ∀ (w : GKEK.Phase d → ℝ) (_hw : Continuous w)
      (_hwB : ∀ x ∈ tsupport χ, |w x| ≤ B)
      (r : GKEK.Phase d → ℝ)
      (_hr : MemLp r 1 (volume.restrict (tsupport χ)))
      (_hrnorm : eLpNorm r 1 (volume.restrict (tsupport χ)) ≤ N),
      |∫ x, χ x * w x * r x ∂GKEK.gibbs U ε| ≤ A ∧
        |∫ x, w x ^ 2 * GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
          ∂GKEK.gibbs U ε| ≤ D := by
  classical
  let S : Set (GKEK.Phase d) := tsupport χ
  have hS : IsCompact S := by
    simpa [S] using hχ.2.isCompact
  let ρ : GKEK.Phase d → ℝ := GKEK.gibbsDensity U ε
  have hρcont : Continuous ρ :=
    kineticGradientLimit_gibbsDensity_continuous U ε hUlip
  obtain ⟨R₀, hR₀⟩ := hS.exists_bound_of_continuousOn hρcont.continuousOn
  let R : ℝ := |R₀| + 1
  have hR : 0 ≤ R := by positivity
  have hρbound (x : GKEK.Phase d) (hx : x ∈ S) : ‖ρ x‖ ≤ R := by
    calc
      ‖ρ x‖ ≤ R₀ := hR₀ x hx
      _ ≤ |R₀| := le_abs_self _
      _ ≤ R := by dsimp [R]; linarith
  obtain ⟨X₀, hX₀⟩ := hS.exists_bound_of_continuousOn
    (continuous_norm.comp hχ.1.continuous).continuousOn
  let X : ℝ := |X₀| + 1
  have hX : 0 ≤ X := by positivity
  have hχbound (x : GKEK.Phase d) (hx : x ∈ S) : ‖χ x‖ ≤ X := by
    calc
      ‖χ x‖ ≤ X₀ := by simpa using hX₀ x hx
      _ ≤ |X₀| := le_abs_self _
      _ ≤ X := by dsimp [X]; linarith
  have hχzero (x : GKEK.Phase d) (hx : x ∉ S) : χ x = 0 := by
    by_contra hne
    exact hx (subset_tsupport χ (Function.mem_support.mpr hne))
  have hULoc : LocallyLipschitzOn
      (GKEK.Phase.q '' (Set.univ : Set (GKEK.Phase d))) U := by
    change LocallyLipschitzOn (GKEK.projQ (Set.univ : Set (GKEK.Phase d))) U
    exact hUlip.locallyLipschitzOn
  have hOperator := GKEK.Internal.Cauchy.weightedTestsEquivalencePhaseOperatorData
    U γ ε hγ hε Set.univ isOpen_univ hULoc .forward χ hχ (subset_univ _)
  dsimp only at hOperator
  rcases hOperator with ⟨hGmeas, _hOmeas, hGsupport, _hOsupport,
    ⟨COp, hCOp, hGbound⟩⟩
  let G : GKEK.Phase d → ℝ := fun x =>
    -GKEK.gibbsAdjointTestOperator .forward U γ ε (fun z => χ z.2) (0, x)
  let op : GKEK.Phase d → ℝ := fun x =>
    GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
  have hGmeas' : Measurable G := by
    simpa [G] using hGmeas
  have hopEq (x : GKEK.Phase d) : op x = -G x := by
    simp [op, G, GKEK.gibbsAdjointTestOperator]
  have hopMeas : Measurable op := by
    have h := hGmeas'.neg
    convert h using 1
    funext x
    exact hopEq x
  have hGsupport' : tsupport G ⊆ S := by
    simpa [G] using hGsupport
  have hOpZero (x : GKEK.Phase d) (hx : x ∉ S) : op x = 0 := by
    have hGzero : G x = 0 := by
      by_contra hne
      exact hx (hGsupport' (subset_tsupport G (Function.mem_support.mpr hne)))
    rw [hopEq, hGzero]
    simp
  have hOpBound : ∀ᵐ x ∂(volume.restrict S), ‖op x‖ ≤ COp := by
    filter_upwards [hGbound] with x hx
    rw [hopEq, norm_neg]
    exact hx.1
  let A : ℝ := R * X * B * N.toReal
  let D : ℝ := R * B ^ 2 * COp * (volume S).toReal
  refine ⟨A, D, ?_⟩
  intro w hw hwB r hr hrnorm
  have hRint : Integrable r (volume.restrict S) := memLp_one_iff_integrable.mp hr
  have hRlin : (∫⁻ x, ‖r x‖ₑ ∂(volume.restrict S)) ≤ N := by
    rw [← eLpNorm_one_eq_lintegral_eNorm hr.aestronglyMeasurable]
    exact hrnorm
  have hRnorm : ∫ x, ‖r x‖ ∂(volume.restrict S) ≤ N.toReal := by
    calc
      ∫ x, ‖r x‖ ∂(volume.restrict S) =
          (∫⁻ x, ‖r x‖ₑ ∂(volume.restrict S)).toReal :=
        integral_norm_eq_lintegral_eNorm hr.aestronglyMeasurable
      _ ≤ N.toReal := by
        exact ENNReal.toReal_mono hN hRlin
  let m : GKEK.Phase d → ℝ := fun x => ρ x * χ x * w x
  have hmcont : Continuous m := hρcont.mul hχ.1.continuous |>.mul hw
  have hM : 0 ≤ R * X * B := by positivity
  have hmBound (x : GKEK.Phase d) (hx : x ∈ S) : ‖m x‖ ≤ R * X * B := by
    change |ρ x * χ x * w x| ≤ R * X * B
    calc
      |ρ x * χ x * w x| = (|ρ x| * |χ x|) * |w x| := by rw [abs_mul, abs_mul]
      _ ≤ (R * X) * B := by
        exact mul_le_mul (mul_le_mul
          (by simpa [Real.norm_eq_abs] using hρbound x hx)
          (by simpa [Real.norm_eq_abs] using hχbound x hx)
          (abs_nonneg _) hR)
          (hwB x hx) (abs_nonneg _) (mul_nonneg hR hX)
      _ = R * X * B := by ring
  have hmBoundAE : ∀ᵐ x ∂(volume.restrict S), ‖m x‖ ≤ R * X * B := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    exact hmBound x hx
  have hmAE : AEStronglyMeasurable m (volume.restrict S) :=
    hmcont.aestronglyMeasurable.restrict
  have hfirstOn : Integrable (fun x => m x * r x) (volume.restrict S) :=
    hRint.bdd_mul hmAE hmBoundAE
  have hfirstScaled : Integrable
      (fun x => (R * X * B) * ‖r x‖) (volume.restrict S) :=
    hRint.norm.const_mul (R * X * B)
  have hfirstBound : ∫ x, ‖m x * r x‖ ∂volume ≤ R * X * B * N.toReal := by
    calc
      ∫ x, ‖m x * r x‖ ∂volume = ∫ x in S, ‖m x * r x‖ ∂volume := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        simp [m, hχzero x hx]
      _ ≤ ∫ x in S, (R * X * B) * ‖r x‖ ∂volume := by
        apply setIntegral_mono_ae_restrict hfirstOn.norm hfirstScaled
        filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hmBound x hx) (norm_nonneg _)
      _ = (R * X * B) * ∫ x, ‖r x‖ ∂(volume.restrict S) := by
        rw [integral_const_mul]
      _ ≤ R * X * B * N.toReal := by
        exact mul_le_mul_of_nonneg_left hRnorm hM
  have hfirst : |∫ x, χ x * w x * r x ∂GKEK.gibbs U ε| ≤ A := by
    calc
      |∫ x, χ x * w x * r x ∂GKEK.gibbs U ε| =
          ‖∫ x, χ x * w x * r x ∂GKEK.gibbs U ε‖ := by rw [Real.norm_eq_abs]
      _ = ‖∫ x, m x * r x ∂volume‖ := by
        rw [kineticGradientLimit_integral_gibbs_eq_density U ε hUlip]
        congr 1
        apply integral_congr_ae
        filter_upwards with x
        simp [m]
        ring
      _ ≤ ∫ x, ‖m x * r x‖ ∂volume := norm_integral_le_integral_norm _
      _ ≤ A := hfirstBound
  let g₂ : GKEK.Phase d → ℝ := fun x => ρ x * (w x ^ 2 * op x)
  have hg₂meas : Measurable g₂ := by
    dsimp [g₂]
    exact hρcont.measurable.mul ((hw.measurable.pow_const 2).mul hopMeas)
  have hBpow : 0 ≤ B ^ 2 := sq_nonneg B
  have hDcoef : 0 ≤ R * B ^ 2 * COp := by positivity
  have hg₂boundAE : ∀ᵐ x ∂(volume.restrict S), ‖g₂ x‖ ≤ R * B ^ 2 * COp := by
    filter_upwards [hOpBound, ae_restrict_mem hS.measurableSet] with x hx hxS
    have hwx : ‖w x‖ ≤ B := by simpa [Real.norm_eq_abs] using hwB x hxS
    have hw₂ : ‖w x ^ 2‖ ≤ B ^ 2 := by
      rw [norm_pow]
      have hmul := mul_nonneg (sub_nonneg.mpr hwx)
        (add_nonneg hB (norm_nonneg (w x)))
      nlinarith
    calc
      ‖g₂ x‖ = ‖ρ x‖ * (‖w x ^ 2‖ * ‖op x‖) := by simp [g₂, norm_mul]
      _ ≤ R * (B ^ 2 * COp) := by
        exact mul_le_mul (hρbound x hxS) (mul_le_mul hw₂ hx
          (norm_nonneg _) hBpow)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hR
      _ = R * B ^ 2 * COp := by ring
  have hg₂On : IntegrableOn g₂ S volume :=
    IntegrableOn.of_bound hS.measure_lt_top hg₂meas.aestronglyMeasurable
      (R * B ^ 2 * COp) hg₂boundAE
  have hg₂zero (x : GKEK.Phase d) (hx : x ∉ S) : g₂ x = 0 := by
    simp [g₂, hOpZero x hx]
  have hg₂Full : Integrable g₂ volume :=
    hg₂On.integrable_of_forall_notMem_eq_zero hg₂zero
  have hg₂NormBound : ∫ x, ‖g₂ x‖ ∂volume ≤ D := by
    calc
      ∫ x, ‖g₂ x‖ ∂volume = ∫ x in S, ‖g₂ x‖ ∂volume := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        simp [hg₂zero x hx]
      _ ≤ ∫ x in S, (R * B ^ 2 * COp) ∂volume := by
        apply setIntegral_mono_ae_restrict hg₂On.norm
          (integrableOn_const hS.measure_ne_top)
        exact hg₂boundAE
      _ = D := by
        rw [setIntegral_const, measureReal_def, smul_eq_mul]
        dsimp [D]
        ring
  have hsecond :
      |∫ x, w x ^ 2 * op x ∂GKEK.gibbs U ε| ≤ D := by
    calc
      |∫ x, w x ^ 2 * op x ∂GKEK.gibbs U ε| =
          ‖∫ x, w x ^ 2 * op x ∂GKEK.gibbs U ε‖ := by rw [Real.norm_eq_abs]
      _ = ‖∫ x, g₂ x ∂volume‖ := by
        rw [kineticGradientLimit_integral_gibbs_eq_density U ε hUlip]
      _ ≤ ∫ x, ‖g₂ x‖ ∂volume := norm_integral_le_integral_norm _
      _ ≤ D := hg₂NormBound
  refine ⟨?_, ?_⟩
  · simpa [A] using hfirst
  · simpa [op] using hsecond

end GKEK.Internal.Capacity

end
