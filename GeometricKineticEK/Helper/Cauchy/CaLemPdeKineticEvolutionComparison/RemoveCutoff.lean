/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCutoffBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Removing the Hamiltonian cutoff in the comparison inequality
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
set_option linter.style.haveILetI false

namespace GKEK.Internal.Cauchy

/-- Remove the Hamiltonian cutoff from the scalar comparison test inequality (the comparison step in
the proof of Lemma (ca:lem:pde-kinetic-evolution)). -/
theorem comparisonRemoveCutoff {d : ℕ} (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (_hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (hμ : IsFiniteMeasure (gibbs U ε))
    (v : ℝ × Phase d → ℝ)
    (hv : EssentiallyBoundedOn volume (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) v)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hηT : tsupport η ⊆ Ioo 0 T)
    (hRtest : ∀ R : ℝ, 1 ≤ R →
      let χ₀ := fun s : ℝ => 1 - Real.smoothTransition (s - 1)
      (∫ z, v z * (-deriv η z.1 * hamiltonianCutoff χ₀ U R z.2 -
        η z.1 * hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R z.2)
        ∂((volume.restrict (Ioo 0 T)).prod (gibbs U ε))) ≤ 0) :
    0 ≤ ∫ t, deriv η t * (∫ x, v (t, x) ∂gibbs U ε) := by
  let χ₀ : ℝ → ℝ := fun s => 1 - Real.smoothTransition (s - 1)
  let D : Set (ℝ × Phase d) := Ioo 0 T ×ˢ Set.univ
  let μS : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (gibbs U ε)
  let μL : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (volume : Measure (Phase d))
  have hχsmooth : ContDiff ℝ ∞ χ₀ := by
    dsimp [χ₀]
    exact contDiff_const.sub
      (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  have hχmono : Antitone χ₀ := by
    intro s t hst
    dsimp [χ₀]
    have hmono := Real.smoothTransition.monotone (by linarith : s - 1 ≤ t - 1)
    linarith
  have hχrange : ∀ s, 0 ≤ s → 0 ≤ χ₀ s ∧ χ₀ s ≤ 1 := by
    intro s hs
    constructor <;> dsimp [χ₀] <;>
      linarith [Real.smoothTransition.nonneg (s - 1),
        Real.smoothTransition.le_one (s - 1)]
  have hχone : ∀ s, s ∈ Icc (0 : ℝ) 1 → χ₀ s = 1 := by
    intro s hs
    dsimp [χ₀]
    have harg : s - 1 ≤ 0 := sub_nonpos.mpr hs.2
    rw [Real.smoothTransition.zero_of_nonpos harg]
    norm_num
  have hχzero : ∀ s, 2 ≤ s → χ₀ s = 0 := by
    intro s hs
    dsimp [χ₀]
    have harg : 1 ≤ s - 1 := by linarith
    rw [Real.smoothTransition.one_of_one_le harg]
    norm_num
  obtain ⟨C, hC, hcutoffAll⟩ := kineticCutoffBounds hd γ ε hγ hε χ₀
    hχsmooth hχmono hχrange hχone hχzero
  have hcutoff := hcutoffAll U hLip hU0 hConf
  have htimeFinite : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top
  haveI instCauchyComparisonRemoveCutoffTimeFinite :
      IsFiniteMeasure (volume.restrict (Ioo 0 T)) := htimeFinite
  haveI instCauchyComparisonRemoveCutoffGibbsFinite :
      IsFiniteMeasure (gibbs U ε) := hμ
  haveI instCauchyComparisonRemoveCutoffStripFinite : IsFiniteMeasure μS := by
    dsimp [μS]
    infer_instance
  have hbase : μL = (volume : Measure (ℝ × Phase d)).restrict D := by
    dsimp [μL, D]
    rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
  have hGibbsAC : gibbs U ε ≪ (volume : Measure (Phase d)) := by
    exact withDensity_absolutelyContinuous _ _
  have hstripAC : μS ≪ μL := by
    dsimp [μS, μL]
    exact Measure.AbsolutelyContinuous.rfl.prod hGibbsAC
  have hvLeb : MemLp v ∞ μL := by
    change MemLp v ∞ (volume.restrict D) at hv
    rw [hbase]
    exact hv
  have hMfinite : eLpNormEssSup v μL < ⊤ := by
    rw [← eLpNorm_exponent_top hvLeb.aestronglyMeasurable]
    exact hvLeb
  let Mv : ℝ := (eLpNormEssSup v μL).toReal
  have hMv_nonneg : 0 ≤ Mv := ENNReal.toReal_nonneg
  have hvBoundLeb : ∀ᵐ z ∂μL, ‖v z‖ ≤ Mv := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup v μL] with z hz
    have h := ENNReal.toReal_mono hMfinite.ne hz
    simpa [Mv] using h
  have hvBound : ∀ᵐ z ∂μS, ‖v z‖ ≤ Mv :=
    hvBoundLeb.filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr hstripAC)
  have hvMeas : AEStronglyMeasurable v μS :=
    hvLeb.aestronglyMeasurable.mono_ac hstripAC
  have hUcont : Continuous U := hLip.continuous
  have hqcont : Continuous (fun x : Phase d => x.q) := by
    change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
    fun_prop
  have hpcont : Continuous (fun x : Phase d => x.p) := by
    change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).2)
    fun_prop
  have hhamcont : Continuous (ham U) := by
    unfold ham
    fun_prop
  have hηcont : Continuous η := hη.continuous
  have hηderivCont : Continuous (deriv η) :=
    hη.continuous_deriv (n := ∞) (by norm_num)
  have hcutcont (R : ℝ) : Continuous (hamiltonianCutoff χ₀ U R) := by
    unfold hamiltonianCutoff
    exact hχsmooth.continuous.comp (hhamcont.div_const R)
  have hderivχCont : Continuous (deriv χ₀) :=
    hχsmooth.continuous_deriv (n := ∞) (by norm_num)
  have hsecondχCont : Continuous (deriv (deriv χ₀)) := by
    have hχsmooth' : ContDiff ℝ ∞ (deriv χ₀) :=
      (contDiff_infty_iff_deriv.mp hχsmooth).2
    exact hχsmooth'.continuous_deriv (n := ∞) (by norm_num)
  have hlimitOpCont (R : ℝ) :
      Continuous (hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R) := by
    unfold hamiltonianCutoffLimitOperatorValue
    fun_prop
  obtain ⟨Mη₀, hMη₀⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn hηcont.continuousOn
  obtain ⟨Mη'₀, hMη'₀⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn hηderivCont.continuousOn
  let Mη : ℝ := max Mη₀ 0
  let Mη' : ℝ := max Mη'₀ 0
  have hMη : ∀ t ∈ Icc (0 : ℝ) T, |η t| ≤ Mη := by
    intro t ht
    have h := (hMη₀ t ht).trans (le_max_left Mη₀ 0)
    simpa only [Real.norm_eq_abs, Mη] using h
  have hMη' : ∀ t ∈ Icc (0 : ℝ) T, |deriv η t| ≤ Mη' := by
    intro t ht
    have h := (hMη'₀ t ht).trans (le_max_left Mη'₀ 0)
    simpa only [Real.norm_eq_abs, Mη'] using h
  have hMη_nonneg : 0 ≤ Mη := le_max_right _ _
  have hMη'_nonneg : 0 ≤ Mη' := le_max_right _ _
  have hIooIcc : Ioo 0 T ⊆ Icc 0 T := by
    intro t ht
    exact ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  have hηzeroOff (t : ℝ) (ht : t ∉ Ioo 0 T) : η t = 0 := by
    have hts : t ∉ tsupport η := fun h => ht (hηT h)
    have hsupp : t ∉ Function.support η := fun h => hts (subset_tsupport η h)
    by_contra hne
    exact hsupp (Function.mem_support.mpr hne)
  have hηderivZeroOff (t : ℝ) (ht : t ∉ Ioo 0 T) : deriv η t = 0 := by
    have hts : t ∉ tsupport η := fun h => ht (hηT h)
    exact deriv_of_notMem_tsupport hts
  have hMηall : ∀ t, |η t| ≤ Mη := by
    intro t
    by_cases ht : t ∈ Icc 0 T
    · exact hMη t ht
    · have ht' : t ∉ Ioo 0 T := fun hi => ht (hIooIcc hi)
      rw [hηzeroOff t ht']
      simp [hMη_nonneg]
  have hMη'all : ∀ t, |deriv η t| ≤ Mη' := by
    intro t
    by_cases ht : t ∈ Icc 0 T
    · exact hMη' t ht
    · have ht' : t ∉ Ioo 0 T := fun hi => ht (hIooIcc hi)
      rw [hηderivZeroOff t ht']
      simp [hMη'_nonneg]
  let F : ℕ → ℝ × Phase d → ℝ := fun n z =>
    v z * (-deriv η z.1 * hamiltonianCutoff χ₀ U (n + 1) z.2 -
      η z.1 * hamiltonianCutoffLimitOperatorValue χ₀ U γ ε (n + 1) z.2)
  let Flimit : ℝ × Phase d → ℝ := fun z => -v z * deriv η z.1
  let K : ℝ := Mv * (Mη' + C * Mη)
  have hK_nonneg : 0 ≤ K := by
    dsimp [K]
    positivity
  have hcutBound (n : ℕ) (z : ℝ × Phase d) :
      |hamiltonianCutoff χ₀ U (n + 1) z.2| ≤ 1 := by
    have hR : 0 < (n : ℝ) + 1 := by positivity
    have hham : 0 ≤ ham U z.2 := by
      simp only [ham]
      have hU := hU0 z.2.q
      positivity
    have hs : 0 ≤ ham U z.2 / ((n : ℝ) + 1) := div_nonneg hham hR.le
    have hrange := hχrange _ hs
    unfold hamiltonianCutoff
    rw [abs_le]
    exact ⟨by linarith [hrange.1], by linarith [hrange.2]⟩
  have hOpBound (n : ℕ) (z : ℝ × Phase d) :
      |hamiltonianCutoffLimitOperatorValue χ₀ U γ ε (n + 1) z.2| ≤ C := by
    have hR : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hpoint := (hcutoff ((n : ℝ) + 1) hR).2.1 z.2
    have hindicator :
        (Set.indicator {x : Phase d | (n : ℝ) + 1 ≤ ham U x ∧
          ham U x ≤ 2 * ((n : ℝ) + 1)} (fun _ => (1 : ℝ)) z.2) ≤ 1 := by
      by_cases hz : (n : ℝ) + 1 ≤ ham U z.2 ∧ ham U z.2 ≤ 2 * ((n : ℝ) + 1)
      · simp [Set.indicator, hz]
      · simp [Set.indicator, hz]
    calc
      |hamiltonianCutoffLimitOperatorValue χ₀ U γ ε ((n : ℝ) + 1) z.2| ≤
          C * Set.indicator {x : Phase d | (n : ℝ) + 1 ≤ ham U x ∧
            ham U x ≤ 2 * ((n : ℝ) + 1)} (fun _ => (1 : ℝ)) z.2 := hpoint
      _ ≤ C := mul_le_of_le_one_right hC hindicator
  have hFmeas (n : ℕ) : AEStronglyMeasurable (F n) μS := by
    apply hvMeas.mul
    have hcutn : Continuous (hamiltonianCutoff χ₀ U (n + 1)) := hcutcont _
    have hopn : Continuous
        (hamiltonianCutoffLimitOperatorValue χ₀ U γ ε (n + 1)) := hlimitOpCont _
    have hcoef : Continuous (fun z : ℝ × Phase d =>
        -deriv η z.1 * hamiltonianCutoff χ₀ U (n + 1) z.2 -
          η z.1 * hamiltonianCutoffLimitOperatorValue χ₀ U γ ε (n + 1) z.2) := by
      fun_prop
    exact hcoef.aestronglyMeasurable
  have hFlimitMeas : AEStronglyMeasurable Flimit μS := by
    apply hvMeas.neg.mul
    exact (hηderivCont.comp continuous_fst).aestronglyMeasurable
  have hFbound : ∀ n, ∀ᵐ z ∂μS, ‖F n z‖ ≤ K := by
    intro n
    filter_upwards [hvBound] with z hz
    have hcoef :
        abs (-deriv η z.1 * hamiltonianCutoff χ₀ U (n + 1) z.2 -
            η z.1 * hamiltonianCutoffLimitOperatorValue χ₀ U γ ε (n + 1) z.2) ≤
          Mη' + C * Mη := by
      calc
        _ ≤ |deriv η z.1| * |hamiltonianCutoff χ₀ U (n + 1) z.2| +
            |η z.1| * |hamiltonianCutoffLimitOperatorValue χ₀ U γ ε (n + 1) z.2| := by
          simpa [abs_mul] using abs_sub
            (-deriv η z.1 * hamiltonianCutoff χ₀ U (n + 1) z.2)
            (η z.1 * hamiltonianCutoffLimitOperatorValue χ₀ U γ ε (n + 1) z.2)
        _ ≤ Mη' * 1 + Mη * C := by
          apply add_le_add
          · exact mul_le_mul (hMη'all z.1) (hcutBound n z) (abs_nonneg _) hMη'_nonneg
          · exact mul_le_mul (hMηall z.1) (hOpBound n z) (abs_nonneg _) hMη_nonneg
        _ = Mη' + C * Mη := by ring
    calc
      ‖F n z‖ =
          |v z| * abs (-deriv η z.1 * hamiltonianCutoff χ₀ U (n + 1) z.2 -
            η z.1 * hamiltonianCutoffLimitOperatorValue χ₀ U γ ε (n + 1) z.2) := by
              simp [F, Real.norm_eq_abs]
      _ ≤ Mv * (Mη' + C * Mη) :=
        mul_le_mul hz hcoef (abs_nonneg _) hMv_nonneg
      _ = K := rfl
  have hpointwise (z : ℝ × Phase d) :
      Tendsto (fun n => F n z) atTop (𝓝 (Flimit z)) := by
    have hH : 0 ≤ ham U z.2 := by
      change 0 ≤ U z.2.q + ‖z.2.p‖ ^ 2 / 2
      exact add_nonneg (hU0 z.2.q) (div_nonneg (sq_nonneg _) (by norm_num))
    have hceil : ham U z.2 ≤ (Nat.ceil (ham U z.2) : ℝ) := Nat.le_ceil _
    have hevent : ∀ᶠ n : ℕ in atTop,
        ham U z.2 < (n : ℝ) + 1 := by
      filter_upwards [eventually_ge_atTop (Nat.ceil (ham U z.2) + 1)] with n hn
      have hnreal : (Nat.ceil (ham U z.2) : ℝ) + 1 ≤ n := by exact_mod_cast hn
      linarith
    have heq : ∀ᶠ n : ℕ in atTop, F n z = Flimit z := by
      filter_upwards [hevent] with n hRgt
      have hRpos : 0 < (n : ℝ) + 1 := by positivity
      have hsnonneg : 0 ≤ ham U z.2 / ((n : ℝ) + 1) :=
        div_nonneg hH hRpos.le
      have hslt : ham U z.2 / ((n : ℝ) + 1) < 1 :=
        (div_lt_one hRpos).2 hRgt
      have hcut : hamiltonianCutoff χ₀ U (n + 1) z.2 = 1 := by
        unfold hamiltonianCutoff
        exact hχone _ ⟨hsnonneg, hslt.le⟩
      have hnotShell : ¬ ((n : ℝ) + 1 ≤ ham U z.2 ∧
          ham U z.2 ≤ 2 * ((n : ℝ) + 1)) := by
        intro hs
        linarith [hs.1]
      have hOp : hamiltonianCutoffLimitOperatorValue χ₀ U γ ε (n + 1) z.2 = 0 := by
        have hpoint := (hcutoff ((n : ℝ) + 1) (by linarith)).2.1 z.2
        have hzero :
          Set.indicator {x : Phase d | (n : ℝ) + 1 ≤ ham U x ∧
              ham U x ≤ 2 * ((n : ℝ) + 1)} (fun _ => (1 : ℝ)) z.2 = 0 := by
          simp [Set.indicator, hnotShell]
        have hbound :
            |hamiltonianCutoffLimitOperatorValue χ₀ U γ ε ((n : ℝ) + 1) z.2| ≤ 0 := by
          simpa [hzero] using hpoint
        exact abs_eq_zero.mp (le_antisymm hbound (abs_nonneg _))
      simp [F, Flimit, hcut, hOp]
    exact tendsto_const_nhds.congr' (heq.mono fun _ h => h.symm)
  have hDCT : Tendsto (fun n => ∫ z, F n z ∂μS) atTop (𝓝 (∫ z, Flimit z ∂μS)) :=
    tendsto_integral_of_dominated_convergence (fun _ : ℝ × Phase d => K) hFmeas
      (integrable_const K)
      hFbound (ae_of_all μS hpointwise)
  have hineq : ∀ n, (∫ z, F n z ∂μS) ≤ 0 := by
    intro n
    have hR : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have htest := hRtest ((n : ℝ) + 1) hR
    simpa [F, μS, χ₀] using htest
  have hlimit_le : (∫ z, Flimit z ∂μS) ≤ 0 :=
    isClosed_Iic.mem_of_tendsto hDCT (Eventually.of_forall hineq)
  have hGint : Integrable (fun z : ℝ × Phase d => v z * deriv η z.1) μS := by
    apply (integrable_const K).mono'
      (hvMeas.mul (hηderivCont.comp continuous_fst).aestronglyMeasurable)
    filter_upwards [hvBound] with z hz
    calc
      ‖v z * deriv η z.1‖ = ‖v z‖ * |deriv η z.1| := by simp [Real.norm_eq_abs]
      _ ≤ Mv * Mη' := mul_le_mul hz (hMη'all z.1) (abs_nonneg _) hMv_nonneg
      _ ≤ K := by
        dsimp [K]
        nlinarith [mul_nonneg hMv_nonneg (mul_nonneg hC hMη_nonneg)]
  have hFlimitEq : (∫ z, Flimit z ∂μS) = -∫ z, v z * deriv η z.1 ∂μS := by
    simp only [Flimit, neg_mul, integral_neg]
  have hprod := integral_prod (fun z : ℝ × Phase d => v z * deriv η z.1) hGint
  have hinner (t : ℝ) :
      (∫ x, v (t, x) * deriv η t ∂gibbs U ε) =
        deriv η t * (∫ x, v (t, x) ∂gibbs U ε) := by
    simpa [mul_comm] using integral_const_mul (deriv η t) (fun x => v (t, x))
  let q : ℝ → ℝ := fun t => deriv η t * (∫ x, v (t, x) ∂gibbs U ε)
  have hqOn : Integrable q (volume.restrict (Ioo 0 T)) := by
    have hleft := hGint.integral_prod_left
    exact hleft.congr (Eventually.of_forall hinner)
  change IntegrableOn q (Ioo 0 T) volume at hqOn
  have hqzero (t : ℝ) (ht : t ∉ Ioo 0 T) : q t = 0 := by
    simp [q, hηderivZeroOff t ht]
  have hqint : Integrable q volume :=
    hqOn.integrable_of_forall_notMem_eq_zero hqzero
  have hqcompl : (∫ t in (Ioo 0 T)ᶜ, q t ∂volume) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo.compl] with t ht
    exact hqzero t (by simpa using ht)
  have hqAll : (∫ t, q t ∂volume) = ∫ t in Ioo 0 T, q t ∂volume := by
    have hsplit := integral_add_compl
      (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) T)) hqint
    rw [hqcompl, add_zero] at hsplit
    exact hsplit.symm
  have hproductToQ :
      (∫ z, v z * deriv η z.1 ∂μS) = ∫ t in Ioo 0 T, q t ∂volume := by
    rw [hprod]
    change (∫ t in Ioo 0 T, (∫ x, v (t, x) * deriv η t ∂gibbs U ε) ∂volume) =
      ∫ t in Ioo 0 T, q t ∂volume
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    exact hinner t
  have htarget :
      (∫ t, deriv η t * (∫ x, v (t, x) ∂gibbs U ε)) =
        ∫ z, v z * deriv η z.1 ∂μS := by
    calc
      _ = ∫ t, q t ∂volume := rfl
      _ = ∫ t in Ioo 0 T, q t ∂volume := hqAll
      _ = ∫ z, v z * deriv η z.1 ∂μS := hproductToQ.symm
  rw [hFlimitEq] at hlimit_le
  have hnonneg : 0 ≤ ∫ z, v z * deriv η z.1 ∂μS := neg_nonpos.mp hlimit_le
  rw [← htarget] at hnonneg
  exact hnonneg

end GKEK.Internal.Cauchy

end
