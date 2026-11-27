/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyCutoff.PhaseDifferentialData

import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Calculus.Gradient

/-!
# Force bound for the stationary cutoff estimate
-/

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cauchy

private theorem stationaryCutoffInnerGradientMul {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f g : E → ℝ) (hf : ∀ x, DifferentiableAt ℝ f x)
    (hg : ∀ x, DifferentiableAt ℝ g x) (x v : E) :
    inner ℝ v (gradient (fun y => f y * g y) x) =
      f x * inner ℝ v (gradient g x) + g x * inner ℝ v (gradient f x) := by
  rw [real_inner_comm, inner_gradient_left, fderiv_fun_mul (hf x) (hg x)]
  simp only [add_apply]
  change f x * fderiv ℝ g x v + g x * fderiv ℝ f x v = _
  simp [inner_gradient_right]

private theorem stationaryPhaseGradP_eq_phaseP_gradient {d : ℕ}
    (g : Phase d → ℝ) (hg : ContDiff ℝ ∞ g) (x : Phase d) :
    GKEK.gradP (fun z => g z.2) (0, x) = Phase.p (gradient g x) := by
  have hinner (p : Pos d) :
      inner ℝ p (GKEK.gradP (fun z => g z.2) (0, x)) =
        inner ℝ (Phase.p (gradient g x)) p := by
    have hsplit := phase_fderiv_eq_inner_gradQ_add_inner_gradP g
      (hg.of_le (by norm_num)) x 0 p
    have hgrad : inner ℝ (gradient g x) (Phase.mk 0 p) =
        fderiv ℝ g x (Phase.mk 0 p) := inner_gradient_left
    calc
      inner ℝ p (GKEK.gradP (fun z => g z.2) (0, x)) =
          fderiv ℝ g x (Phase.mk 0 p) := by simpa using hsplit.symm
      _ = inner ℝ (gradient g x) (Phase.mk 0 p) := hgrad.symm
      _ = inner ℝ (Phase.p (gradient g x)) p := by
        rw [WithLp.prod_inner_apply]
        simp [Phase.mk, Phase.p]
  let v := GKEK.gradP (fun z => g z.2) (0, x)
  let w := Phase.p (gradient g x)
  have hinner' (p : Pos d) : inner ℝ p v = inner ℝ w p := by
    simpa [v, w] using hinner p
  have hself : inner ℝ (v - w) (v - w) = 0 := by
    simp only [inner_sub_left, inner_sub_right]
    have hv := hinner' v
    have hw := hinner' w
    have hsym := real_inner_comm v w
    nlinarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

private theorem stationaryPhaseGradP_continuous {d : ℕ}
    (g : Phase d → ℝ) (hg : ContDiff ℝ ∞ g) :
    Continuous (fun x => GKEK.gradP (fun z => g z.2) (0, x)) := by
  have hp : Continuous (Phase.p : Phase d → Pos d) := by
    change Continuous ((Prod.snd : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
    exact continuous_snd.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
  have hEq : (fun x : Phase d => GKEK.gradP (fun z => g z.2) (0, x)) =
      fun x => Phase.p (gradient g x) := by
    funext x
    exact stationaryPhaseGradP_eq_phaseP_gradient g hg x
  rw [hEq]
  exact hp.comp (hg.continuous_gradient (by norm_num))

private theorem stationaryCutoffGradProductInner {d : ℕ}
    (η f : Phase d → ℝ) (hη : ContDiff ℝ ∞ η) (hf : ContDiff ℝ ∞ f)
    (x : Phase d) (v : Pos d) :
    inner ℝ v (GKEK.gradP (fun z => (η z.2 * η z.2) * f z.2) (0, x)) =
      η x ^ 2 * inner ℝ v (GKEK.gradP (fun z => f z.2) (0, x)) +
        (2 * η x * f x) * inner ℝ v (GKEK.gradP (fun z => η z.2) (0, x)) := by
  let A : Pos d → ℝ := fun p => η (Phase.mk x.q p)
  let B : Pos d → ℝ := fun p => f (Phase.mk x.q p)
  have hslice : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk x.q p) := by
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hA : ContDiff ℝ ∞ A := hη.comp hslice
  have hB : ContDiff ℝ ∞ B := hf.comp hslice
  have hAd (p : Pos d) : DifferentiableAt ℝ A p :=
    (hA.differentiable (by simp)).differentiableAt
  have hBd (p : Pos d) : DifferentiableAt ℝ B p :=
    (hB.differentiable (by simp)).differentiableAt
  have hsq (p : Pos d) : DifferentiableAt ℝ (fun y => A y * A y) p :=
    (hA.differentiable (by simp)).differentiableAt.mul
      (hA.differentiable (by simp)).differentiableAt
  have hgrad := stationaryCutoffInnerGradientMul (fun p => A p * A p) B hsq
    hBd x.p v
  have hgradA := stationaryCutoffInnerGradientMul A A hAd hAd x.p v
  have hmk : Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp 2 x
  have hformula :
      inner ℝ v (gradient (fun p => (A p * A p) * B p) x.p) =
        (A x.p * A x.p) * inner ℝ v (gradient B x.p) +
          (2 * A x.p * B x.p) * inner ℝ v (gradient A x.p) := by
    calc
      inner ℝ v (gradient (fun p => (A p * A p) * B p) x.p) =
          (A x.p * A x.p) * inner ℝ v (gradient B x.p) +
            B x.p * inner ℝ v (gradient (fun p => A p * A p) x.p) := hgrad
      _ = (A x.p * A x.p) * inner ℝ v (gradient B x.p) +
            (2 * A x.p * B x.p) * inner ℝ v (gradient A x.p) := by
        rw [hgradA]
        ring
  simpa [GKEK.gradP, A, B, hmk, pow_two, mul_assoc, mul_left_comm, mul_comm] using hformula

private theorem stationaryL2NormSq {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (F : α → E)
    (hF : MemLp F (2 : ℝ≥0∞) μ) :
    (eLpNorm F 2 μ).toReal = Real.sqrt (∫ x, ‖F x‖ ^ 2 ∂μ) := by
  have hnonneg : 0 ≤ ∫ x, ‖F x‖ ^ 2 ∂μ :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall fun x => sq_nonneg ‖F x‖)
  have hform : eLpNorm F 2 μ =
      ENNReal.ofReal (Real.sqrt (∫ x, ‖F x‖ ^ 2 ∂μ)) := by
    rw [hF.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top]
    congr 1
    norm_num [Real.sqrt_eq_rpow]
  rw [hform, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

private theorem stationaryL2InnerIntegrable {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure α} (F G : α → E) (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    Integrable (fun x => inner ℝ (F x) (G x)) μ := by
  let F₂ : α →₂[μ] E := hF.toLp F
  let G₂ : α →₂[μ] E := hG.toLp G
  have hbase : Integrable (fun x => inner ℝ (F₂ x) (G₂ x)) μ :=
    L2.integrable_inner F₂ G₂
  apply hbase.congr
  filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with x hFx hGx
  simp only [F₂, G₂, hFx, hGx]

set_option linter.style.haveILetI false in
/-- The stationary local gradient step in the proof of Lemma (ca:lem:pde-kinetic-evolution); the
cutoff product rule and Young's inequality give the force estimate used in the local energy
argument. -/
theorem stationary_cutoff_force_bound {d : ℕ}
    (κ : ℝ) (hκ : 0 < κ) (η : Phase d → ℝ) (hη : IsPhaseTest η)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Phase d → ℝ) (_hf : ContDiff ℝ ∞ f)
      (_hfB : ∀ x ∈ tsupport η, |f x| ≤ B)
      (F : Phase d → Pos d)
      (_hF : eLpNorm F 2 (volume.restrict (tsupport η)) ≤ 1),
      |∫ x, inner ℝ (F x)
          (GKEK.gradP (fun z => η z.2 ^ 2 * f z.2) (0, x)) ∂volume| ≤
        κ / 2 * (∫ x, η x ^ 2 *
          ‖GKEK.gradP (fun z => f z.2) (0, x)‖ ^ 2 ∂volume) + C := by
  let S : Set (Phase d) := tsupport η
  have hScompact : IsCompact S := hη.2
  have hSmeas : MeasurableSet S := hScompact.measurableSet
  obtain ⟨Cη, hCη⟩ := hScompact.exists_bound_of_continuousOn hη.1.continuous.continuousOn
  have hηdata := kineticCauchyPhaseDifferentialData η hη
  dsimp only at hηdata
  obtain ⟨_, ⟨hPηcont, hPηsupport⟩, _⟩ := hηdata
  obtain ⟨CPη, hCPη⟩ := hScompact.exists_bound_of_continuousOn hPηcont.continuousOn
  let Mη : ℝ := max Cη 0
  let MPη : ℝ := max CPη 0
  have hMη : 0 ≤ Mη := le_max_right _ _
  have hMPη : 0 ≤ MPη := le_max_right _ _
  have hηbound (x : Phase d) (hx : x ∈ S) : |η x| ≤ Mη := by
    rw [← Real.norm_eq_abs]
    exact (hCη x hx).trans (le_max_left _ _)
  have hPηbound (x : Phase d) (hx : x ∈ S) :
      ‖GKEK.gradP (fun z => η z.2) (0, x)‖ ≤ MPη := by
    exact (hCPη x hx).trans (le_max_left _ _)
  have hSmeasure : volume S < (⊤ : ℝ≥0∞) := hScompact.measure_lt_top
  let V : ℝ := (volume S).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  let μ := volume.restrict S
  have hμfinite : μ Set.univ < (⊤ : ℝ≥0∞) := by
    change (volume.restrict S) Set.univ < (⊤ : ℝ≥0∞)
    rw [Measure.restrict_apply MeasurableSet.univ]
    simpa using hSmeasure
  haveI instCauchyStationaryCutoffForceBoundSupportFinite : IsFiniteMeasure μ := ⟨hμfinite⟩
  have hμmass : μ.real Set.univ = V := by
    change ((volume.restrict S) Set.univ).toReal = (volume S).toReal
    rw [Measure.restrict_apply MeasurableSet.univ]
    simp
  let A₀ : ℝ := 2 * Mη * B * MPη
  let A₁ : ℝ := Mη ^ 2 / (2 * κ) + 1 / 2
  let D : ℝ := A₀ ^ 2 / 2
  have hA₀ : 0 ≤ A₀ := by positivity
  have hA₁ : 0 ≤ A₁ := by positivity
  let C : ℝ := A₁ + D * V
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    positivity
  · intro f hf hfB F hF
    let Pf : Phase d → Pos d := fun x => GKEK.gradP (fun z => f z.2) (0, x)
    let Pη : Phase d → Pos d := fun x => GKEK.gradP (fun z => η z.2) (0, x)
    let J : Phase d → Pos d := fun x => GKEK.gradP
      (fun z => (η z.2 * η z.2) * f z.2) (0, x)
    let E : Phase d → ℝ := fun x => (η x * η x) * ‖Pf x‖ ^ 2
    let FS : Phase d → Pos d := S.indicator F
    have hA : IsPhaseTest (fun x => (η x * η x) * f x) := by
      constructor
      · exact (hη.1.mul hη.1).mul hf
      · exact HasCompactSupport.mul_right (f := fun x => η x * η x)
          (f' := f) (HasCompactSupport.mul_right (f := η) (f' := η) hη.2)
    have hAsupport : tsupport (fun x => (η x * η x) * f x) ⊆ S := by
      dsimp [S]
      calc
        tsupport (fun x => (η x * η x) * f x) ⊆ tsupport (fun x => η x * η x) :=
          tsupport_mul_subset_left
        _ ⊆ tsupport η := tsupport_mul_subset_left
    have hAdata := kineticCauchyPhaseDifferentialData (fun x => (η x * η x) * f x) hA
    dsimp only at hAdata
    obtain ⟨_, ⟨hJcont, hJsupportA⟩, _⟩ := hAdata
    have hJsupport : Function.support J ⊆ S := by
      intro x hx
      exact hAsupport (hJsupportA (by simpa [J] using hx))
    have hJcont : Continuous J := by
      simpa [J] using hJcont
    have hJcompact : HasCompactSupport J := by
      apply HasCompactSupport.of_support_subset_isCompact hScompact
      exact hJsupport
    have hJmem : MemLp J 2 volume := hJcont.memLp_of_hasCompactSupport hJcompact
    have hPfcont : Continuous Pf := by
      simpa [Pf] using stationaryPhaseGradP_continuous f hf
    have hEcont : Continuous E := by
      change Continuous (fun x => (η x * η x) * ‖Pf x‖ ^ 2)
      exact (hη.1.continuous.mul hη.1.continuous).mul
        ((continuous_norm.comp hPfcont).pow 2)
    have hEcompact : HasCompactSupport E := by
      exact HasCompactSupport.mul_right (f := fun x => η x * η x)
        (f' := fun x => ‖Pf x‖ ^ 2)
        (HasCompactSupport.mul_right (f := η) (f' := η) hη.2)
    have hEint : Integrable E volume := hEcont.integrable_of_hasCompactSupport hEcompact
    have hEzero (x : Phase d) (hx : x ∉ S) : E x = 0 := by
      have hηx : η x = 0 := by
        by_contra hne
        exact hx (subset_tsupport η (Function.mem_support.mpr hne))
      simp [E, hηx]
    have hJzero (x : Phase d) (hx : x ∉ S) : J x = 0 := by
      by_contra hne
      exact hx (hJsupport (Function.mem_support.mpr hne))
    have hFfinite : eLpNorm F 2 μ < (⊤ : ℝ≥0∞) := hF.trans_lt ENNReal.one_lt_top
    have hFmem : MemLp F 2 μ := by
      rw [memLp_iff]
      exact hFfinite
    have hFSmem : MemLp FS 2 volume := by
      rw [memLp_indicator_iff_restrict hSmeas.nullMeasurableSet]
      exact hFmem
    have hFSnorm : eLpNorm FS 2 volume ≤ 1 := by
      dsimp [FS]
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hSmeas.nullMeasurableSet]
      exact hF
    have hFSsqint : Integrable (fun x => ‖FS x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hFSmem.aestronglyMeasurable).1 hFSmem
    have hFSnormReal : (eLpNorm FS 2 volume).toReal ≤ 1 := by
      have hlt : eLpNorm FS 2 volume < (⊤ : ℝ≥0∞) :=
        hFSnorm.trans_lt ENNReal.one_lt_top
      have h := ENNReal.toReal_mono ENNReal.one_ne_top hFSnorm
      simpa using h
    have hFSnormSq : ∫ x, ‖FS x‖ ^ 2 ∂volume ≤ 1 := by
      have hform := stationaryL2NormSq FS hFSmem
      have hroot : Real.sqrt (∫ x, ‖FS x‖ ^ 2 ∂volume) ≤ 1 := by
        rw [← hform]
        exact hFSnormReal
      have hnonneg : 0 ≤ ∫ x, ‖FS x‖ ^ 2 ∂volume :=
        integral_nonneg_of_ae (Filter.Eventually.of_forall fun x => sq_nonneg ‖FS x‖)
      calc
        (∫ x, ‖FS x‖ ^ 2 ∂volume) =
            Real.sqrt (∫ x, ‖FS x‖ ^ 2 ∂volume) ^ 2 :=
              (Real.sq_sqrt hnonneg).symm
        _ = Real.sqrt (∫ x, ‖FS x‖ ^ 2 ∂volume) *
              Real.sqrt (∫ x, ‖FS x‖ ^ 2 ∂volume) := by ring
        _ ≤ 1 * Real.sqrt (∫ x, ‖FS x‖ ^ 2 ∂volume) :=
              mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg _)
        _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hroot (by norm_num)
        _ = 1 := by norm_num
    have hPairFS : Integrable (fun x => inner ℝ (FS x) (J x)) volume :=
      stationaryL2InnerIntegrable FS J hFSmem hJmem
    have hPair : Integrable (fun x => inner ℝ (F x) (J x)) volume := by
      apply hPairFS.congr
      filter_upwards with x
      by_cases hx : x ∈ S
      · simp [FS, hx]
      · simp [FS, hx, hJzero x hx]
    have hIntegralEq :
        (∫ x, inner ℝ (F x) (J x) ∂volume) =
          ∫ x, inner ℝ (F x) (J x) ∂μ := by
      symm
      exact setIntegral_eq_integral_of_forall_compl_eq_zero
        (μ := volume) (s := S) (f := fun x => inner ℝ (F x) (J x))
          (fun x hx => by simp [hJzero x hx])
    have hEnergyEq :
        (∫ x, E x ∂μ) = ∫ x, η x ^ 2 * ‖Pf x‖ ^ 2 ∂volume := by
      calc
        ∫ x, E x ∂μ = ∫ x, E x ∂volume := by
          exact setIntegral_eq_integral_of_forall_compl_eq_zero
            (μ := volume) (s := S) (f := E) (fun x hx => hEzero x hx)
        _ = ∫ x, η x ^ 2 * ‖Pf x‖ ^ 2 ∂volume := by
          apply integral_congr_ae
          filter_upwards with x
          simp [E, pow_two]
    have hFsqμ : Integrable (fun x => ‖FS x‖ ^ 2) μ := hFSsqint.restrict
    have hEμ : Integrable E μ := hEint.restrict
    have hterm1 : Integrable (fun x => (κ / 2) * E x) μ := hEμ.const_mul _
    have hterm2 : Integrable (fun x => A₁ * ‖FS x‖ ^ 2) μ := hFsqμ.const_mul _
    have htermD : Integrable (fun _ : Phase d => D) μ := integrable_const D
    have hRHSint : Integrable
        (fun x => (κ / 2) * E x + A₁ * ‖FS x‖ ^ 2 + D) μ := by
      have hfun : (fun x => (κ / 2) * E x + A₁ * ‖FS x‖ ^ 2 + D) =
          fun x => (κ / 2) * E x + (A₁ * ‖FS x‖ ^ 2 + D) := by
        funext x
        ring
      rw [hfun]
      exact hterm1.add (hterm2.add htermD)
    have hPoint (x : Phase d) (hx : x ∈ S) :
        |inner ℝ (F x) (J x)| ≤
          (κ / 2) * E x + A₁ * ‖F x‖ ^ 2 + D := by
      have hformula := stationaryCutoffGradProductInner η f hη.1 hf x (F x)
      have hformula' : inner ℝ (F x) (J x) =
          η x ^ 2 * inner ℝ (F x) (Pf x) +
            (2 * η x * f x) * inner ℝ (F x) (Pη x) := by
        simpa [J, Pf, Pη, pow_two, mul_assoc, mul_left_comm, mul_comm] using hformula
      have hinnerF : |inner ℝ (F x) (Pf x)| ≤ ‖F x‖ * ‖Pf x‖ := by
        have h : ‖inner ℝ (F x) (Pf x)‖ ≤ ‖F x‖ * ‖Pf x‖ :=
          norm_inner_le_norm (F x) (Pf x)
        simpa only [Real.norm_eq_abs] using h
      have hinnerη : |inner ℝ (F x) (Pη x)| ≤ ‖F x‖ * ‖Pη x‖ := by
        have h : ‖inner ℝ (F x) (Pη x)‖ ≤ ‖F x‖ * ‖Pη x‖ :=
          norm_inner_le_norm (F x) (Pη x)
        simpa only [Real.norm_eq_abs] using h
      have hηx := hηbound x hx
      have hPηx := hPηbound x hx
      have hfx := hfB x hx
      let a₁ : ℝ := |η x| * ‖Pf x‖
      let b₁ : ℝ := |η x| * ‖F x‖
      have ha₁ : 0 ≤ a₁ := by positivity
      have hb₁ : 0 ≤ b₁ := by positivity
      have hfirst : |η x ^ 2 * inner ℝ (F x) (Pf x)| ≤ a₁ * b₁ := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (η x))]
        calc
          η x ^ 2 * |inner ℝ (F x) (Pf x)| ≤
              η x ^ 2 * (‖F x‖ * ‖Pf x‖) :=
                mul_le_mul_of_nonneg_left hinnerF (sq_nonneg _)
          _ = a₁ * b₁ := by
            dsimp [a₁, b₁]
            rw [← sq_abs (η x)]
            ring
      have hYoung : a₁ * b₁ ≤
          (κ / 2) * a₁ ^ 2 + (1 / (2 * κ)) * b₁ ^ 2 := by
        have hsq := sq_nonneg (κ * a₁ - b₁)
        have hmul :
            (2 * κ) * ((κ / 2) * a₁ ^ 2 + (1 / (2 * κ)) * b₁ ^ 2 - a₁ * b₁) =
              (κ * a₁ - b₁) ^ 2 := by
          field_simp [ne_of_gt hκ]
          ring
        have hgap : 0 ≤
            (κ / 2) * a₁ ^ 2 + (1 / (2 * κ)) * b₁ ^ 2 - a₁ * b₁ := by
          have hden : 2 * κ ≠ 0 := by positivity
          have hgapEq :
              (κ / 2) * a₁ ^ 2 + (1 / (2 * κ)) * b₁ ^ 2 - a₁ * b₁ =
                (κ * a₁ - b₁) ^ 2 / (2 * κ) := by
            calc
              _ = ((2 * κ) * ((κ / 2) * a₁ ^ 2 +
                    (1 / (2 * κ)) * b₁ ^ 2 - a₁ * b₁)) / (2 * κ) := by
                field_simp [hden]
              _ = (κ * a₁ - b₁) ^ 2 / (2 * κ) := by rw [hmul]
          rw [hgapEq]
          positivity
        linarith
      have ha₁sq : a₁ ^ 2 = E x := by
        dsimp [a₁, E, Pf]
        rw [mul_pow, sq_abs]
        ring
      have hb₁sq : b₁ ^ 2 ≤ Mη ^ 2 * ‖F x‖ ^ 2 := by
        dsimp [b₁]
        have hηsq : |η x| ^ 2 ≤ Mη ^ 2 := by
          calc
            |η x| ^ 2 = |η x| * |η x| := by ring
            _ ≤ Mη * |η x| := mul_le_mul_of_nonneg_right hηx (abs_nonneg _)
            _ ≤ Mη * Mη := mul_le_mul_of_nonneg_left hηx hMη
            _ = Mη ^ 2 := by rw [pow_two]
        calc
          (|η x| * ‖F x‖) ^ 2 = |η x| ^ 2 * ‖F x‖ ^ 2 := by ring
          _ ≤ Mη ^ 2 * ‖F x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hηsq (sq_nonneg _)
      have hfirst' : |η x ^ 2 * inner ℝ (F x) (Pf x)| ≤
          (κ / 2) * E x + (Mη ^ 2 / (2 * κ)) * ‖F x‖ ^ 2 := by
        calc
          |η x ^ 2 * inner ℝ (F x) (Pf x)| ≤ a₁ * b₁ := hfirst
          _ ≤ (κ / 2) * a₁ ^ 2 + (1 / (2 * κ)) * b₁ ^ 2 := hYoung
          _ ≤ (κ / 2) * E x + (Mη ^ 2 / (2 * κ)) * ‖F x‖ ^ 2 := by
            calc
              (κ / 2) * a₁ ^ 2 + (1 / (2 * κ)) * b₁ ^ 2 =
                  (κ / 2) * E x + (1 / (2 * κ)) * b₁ ^ 2 := by rw [ha₁sq]
              _ ≤ (κ / 2) * E x + (1 / (2 * κ)) * (Mη ^ 2 * ‖F x‖ ^ 2) := by
                have hcoef : 0 ≤ (1 / (2 * κ : ℝ)) := by positivity
                exact add_le_add (le_of_eq rfl)
                  (mul_le_mul_of_nonneg_left hb₁sq hcoef)
              _ = (κ / 2) * E x + (Mη ^ 2 / (2 * κ)) * ‖F x‖ ^ 2 := by ring
      have hcoef : 2 * |η x| * |f x| * ‖Pη x‖ ≤ A₀ := by
        dsimp [A₀]
        have hηn : 0 ≤ |η x| := abs_nonneg _
        have hfn : 0 ≤ |f x| := abs_nonneg _
        have hpn : 0 ≤ ‖Pη x‖ := norm_nonneg _
        have hBabs : |f x| ≤ B := by simpa [abs_of_nonneg hB] using hfx
        calc
          2 * |η x| * |f x| * ‖Pη x‖ ≤ 2 * Mη * |f x| * ‖Pη x‖ := by
            gcongr
          _ ≤ 2 * Mη * B * ‖Pη x‖ := by gcongr
          _ ≤ 2 * Mη * B * MPη := by gcongr
      have hsecond : |(2 * η x * f x) * inner ℝ (F x) (Pη x)| ≤
          A₀ * ‖F x‖ := by
        rw [abs_mul]
        simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        calc
          2 * |η x| * |f x| * |inner ℝ (F x) (Pη x)| ≤
              2 * |η x| * |f x| * (‖F x‖ * ‖Pη x‖) := by
                gcongr
          _ = (2 * |η x| * |f x| * ‖Pη x‖) * ‖F x‖ := by ring
          _ ≤ A₀ * ‖F x‖ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
      have hYoung₂ : A₀ * ‖F x‖ ≤
          (1 / 2 : ℝ) * ‖F x‖ ^ 2 + (1 / 2 : ℝ) * A₀ ^ 2 := by
        nlinarith [sq_nonneg (‖F x‖ - A₀)]
      calc
        |inner ℝ (F x) (J x)| =
            |η x ^ 2 * inner ℝ (F x) (Pf x) +
              (2 * η x * f x) * inner ℝ (F x) (Pη x)| := by rw [hformula']
        _ ≤ |η x ^ 2 * inner ℝ (F x) (Pf x)| +
              |(2 * η x * f x) * inner ℝ (F x) (Pη x)| := abs_add_le _ _
        _ ≤ ((κ / 2) * E x + (Mη ^ 2 / (2 * κ)) * ‖F x‖ ^ 2) +
              ((1 / 2 : ℝ) * ‖F x‖ ^ 2 + (1 / 2 : ℝ) * A₀ ^ 2) :=
            add_le_add hfirst' (hsecond.trans hYoung₂)
        _ = (κ / 2) * E x + (Mη ^ 2 / (2 * κ)) * ‖F x‖ ^ 2 +
              (1 / 2 : ℝ) * ‖F x‖ ^ 2 + (1 / 2 : ℝ) * A₀ ^ 2 := by ring
        _ = (κ / 2) * E x + A₁ * ‖F x‖ ^ 2 + D := by
          change (κ / 2) * E x + (Mη ^ 2 / (2 * κ)) * ‖F x‖ ^ 2 +
              (1 / 2 : ℝ) * ‖F x‖ ^ 2 + (1 / 2 : ℝ) * A₀ ^ 2 =
            (κ / 2) * E x + (Mη ^ 2 / (2 * κ) + 1 / 2) * ‖F x‖ ^ 2 +
              A₀ ^ 2 / 2
          ring
    have hPointAE : ∀ᵐ x ∂μ,
        |inner ℝ (F x) (J x)| ≤
          (κ / 2) * E x + A₁ * ‖FS x‖ ^ 2 + D := by
      filter_upwards [ae_restrict_mem hSmeas] with x hx
      simpa [FS, hx] using hPoint x hx
    have hIntegralBound : |∫ x, inner ℝ (F x) (J x) ∂μ| ≤
        ∫ x, (κ / 2) * E x + A₁ * ‖FS x‖ ^ 2 + D ∂μ := by
      calc
        |∫ x, inner ℝ (F x) (J x) ∂μ| ≤
            ∫ x, |inner ℝ (F x) (J x)| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ x, (κ / 2) * E x + A₁ * ‖FS x‖ ^ 2 + D ∂μ :=
          integral_mono_ae hPair.restrict.norm hRHSint hPointAE
    have hRHSformula :
        (∫ x, (κ / 2) * E x + A₁ * ‖FS x‖ ^ 2 + D ∂μ) =
          (κ / 2) * (∫ x, E x ∂μ) + A₁ * (∫ x, ‖FS x‖ ^ 2 ∂μ) + D * V := by
      calc
        ∫ x, (κ / 2) * E x + A₁ * ‖FS x‖ ^ 2 + D ∂μ =
            ∫ x, (κ / 2) * E x + (A₁ * ‖FS x‖ ^ 2 + D) ∂μ := by
              congr 1
              funext x
              ring
        _ = (∫ x, (κ / 2) * E x ∂μ) +
              (∫ x, A₁ * ‖FS x‖ ^ 2 + D ∂μ) :=
                integral_add hterm1 (hterm2.add htermD)
        _ = (∫ x, (κ / 2) * E x ∂μ) +
              ((∫ x, A₁ * ‖FS x‖ ^ 2 ∂μ) + ∫ x, D ∂μ) := by
                rw [integral_add hterm2 htermD]
        _ = (κ / 2) * (∫ x, E x ∂μ) +
              A₁ * (∫ x, ‖FS x‖ ^ 2 ∂μ) + D * V := by
                rw [integral_const_mul, integral_const_mul, integral_const, hμmass]
                simp only [smul_eq_mul]
                ring
    have hFSsqμ : (∫ x, ‖FS x‖ ^ 2 ∂μ) ≤ 1 := by
      have hEq : (∫ x, ‖FS x‖ ^ 2 ∂μ) = ∫ x, ‖FS x‖ ^ 2 ∂volume := by
        exact setIntegral_eq_integral_of_forall_compl_eq_zero
          (μ := volume) (s := S) (f := fun x => ‖FS x‖ ^ 2) (by
            intro x hx
            simp [FS, hx])
      rw [hEq]
      exact hFSnormSq
    have hBoundμ :
        |∫ x, inner ℝ (F x) (J x) ∂μ| ≤
          (κ / 2) * (∫ x, E x ∂μ) + A₁ * (∫ x, ‖FS x‖ ^ 2 ∂μ) + D * V := by
      rw [← hRHSformula]
      exact hIntegralBound
    have hBoundFull :
        |∫ x, inner ℝ (F x) (J x) ∂volume| ≤
          (κ / 2) * (∫ x, η x ^ 2 * ‖Pf x‖ ^ 2 ∂volume) + C := by
      calc
        |∫ x, inner ℝ (F x) (J x) ∂volume| =
            |∫ x, inner ℝ (F x) (J x) ∂μ| := congrArg abs hIntegralEq
        _ ≤ (κ / 2) * (∫ x, E x ∂μ) + A₁ * (∫ x, ‖FS x‖ ^ 2 ∂μ) + D * V := hBoundμ
        _ ≤ (κ / 2) * (∫ x, η x ^ 2 * ‖Pf x‖ ^ 2 ∂volume) + A₁ + D * V := by
          rw [hEnergyEq]
          have hcoef : 0 ≤ A₁ := hA₁
          have hsmall := mul_le_mul_of_nonneg_left hFSsqμ hcoef
          nlinarith
        _ = (κ / 2) * (∫ x, η x ^ 2 * ‖Pf x‖ ^ 2 ∂volume) + C := by
          dsimp [C]
          ring
    simpa [J, Pf, pow_two] using hBoundFull
      
end GKEK.Internal.Cauchy

end
