/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Algebra.Support
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-! # Scalar balance from a weak time identity -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

namespace GKEK.Internal.Cauchy

private theorem kineticLocalChainRuleScalarBalanceIntegralEqOfTSupportSubset
    {f : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hfs : tsupport f ⊆ s) :
    ∫ t, f t ∂volume = ∫ t in s, f t ∂volume := by
  have hEq : f =ᵐ[volume] s.indicator f := by
    filter_upwards [] with t
    by_cases ht : t ∈ s
    · simp [ht]
    · have hnot : t ∉ tsupport f := fun h => ht (hfs h)
      have hnotSupport : t ∉ Function.support f := by
        intro h
        exact hnot (subset_tsupport (f := f) h)
      simp [Set.indicator, ht, Function.notMem_support.mp hnotSupport]
  rw [← MeasureTheory.integral_indicator hs]
  exact MeasureTheory.integral_congr_ae hEq

private theorem kineticLocalChainRuleScalarBalanceWeakLineDerivativeOfTestIdentity
    {a b : ℝ} (f g : ℝ → ℝ)
    (hf : LocallyIntegrableOn f (Ioo a b) volume)
    (hg : LocallyIntegrableOn g (Ioo a b) volume)
    (hidentity : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo a b →
      ∫ t in Ioo a b, -(deriv θ t * f t) ∂volume =
        ∫ t in Ioo a b, θ t * g t ∂volume) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f g 1 := by
  classical
  apply TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr
  refine ⟨inferInstance, hf, hg, fun ψ => ?_⟩
  let θ : ℝ → ℝ := ψ
  have hθcd : ContDiff ℝ ∞ θ := by simpa [θ] using ψ.contDiff
  have hθcompact : HasCompactSupport θ := by simpa [θ] using ψ.hasCompactSupport
  have hθsupport : tsupport θ ⊆ Ioo a b := by simpa [θ] using ψ.tsupport_subset
  have hDsupport : tsupport (deriv θ) ⊆ Ioo a b :=
    tsupport_deriv_subset.trans hθsupport
  have hprodD : tsupport (fun t => deriv θ t * f t) ⊆ Ioo a b :=
    tsupport_mul_subset_left.trans hDsupport
  have hprodG : tsupport (fun t => θ t * g t) ⊆ Ioo a b :=
    tsupport_mul_subset_left.trans hθsupport
  have hD := kineticLocalChainRuleScalarBalanceIntegralEqOfTSupportSubset
    measurableSet_Ioo hprodD
  have hG := kineticLocalChainRuleScalarBalanceIntegralEqOfTSupportSubset
    measurableSet_Ioo hprodG
  have htest := hidentity θ hθcd hθcompact hθsupport
  have htest' :
      ∫ t in Ioo a b, deriv θ t * f t ∂volume =
        -(∫ t in Ioo a b, θ t * g t ∂volume) := by
    calc
      _ = -∫ t in Ioo a b, -(deriv θ t * f t) ∂volume := by
        simp [MeasureTheory.integral_neg]
      _ = _ := congrArg Neg.neg htest
  have hline (t : ℝ) : lineDeriv ℝ (ψ : ℝ → ℝ) t 1 = deriv θ t := by
    dsimp [θ, lineDeriv]
    simpa using (deriv_comp_const_add (ψ : ℝ → ℝ) t 0)
  calc
    ∫ t, lineDeriv ℝ (ψ : ℝ → ℝ) t 1 • f t ∂volume =
        ∫ t, deriv θ t * f t ∂volume := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards [] with t
          rw [hline t]
          simp [smul_eq_mul]
    _ = ∫ t in Ioo a b, deriv θ t * f t ∂volume := hD
    _ = -(∫ t in Ioo a b, θ t * g t ∂volume) := htest'
    _ = -(∫ t, (ψ t) • g t ∂volume) := by
      rw [← hG]
      simp [θ, smul_eq_mul]

private theorem kineticLocalChainRuleScalarBalanceClosedTimeRestrict {T : ℝ} :
    volume.restrict (Icc 0 T) = volume.restrict (Ioo 0 T) := by
  have h0 : ∀ᵐ t : ℝ ∂(volume : Measure ℝ), t ≠ 0 := by
    exact ae_iff.mpr (by simp)
  have hT : ∀ᵐ t : ℝ ∂(volume : Measure ℝ), t ≠ T := by
    exact ae_iff.mpr (by simp)
  have hAE : Icc (0 : ℝ) T =ᵐ[volume] Ioo 0 T := by
    filter_upwards [h0, hT] with t ht0 htT
    simp only [Set.mem_Icc, Set.mem_Ioo]
    constructor
    · rintro ⟨h0t, htT'⟩
      exact ⟨lt_of_le_of_ne h0t (Ne.symm ht0), lt_of_le_of_ne htT' htT⟩
    · rintro ⟨h0t, htT'⟩
      exact ⟨h0t.le, htT'.le⟩
  exact Measure.restrict_congr_set hAE

/-- A step in the proof of equation (ca:eq:kinetic-local-chain-rule); manuscript. A compactly
supported weak time identity with an integrable scalar rate yields the balance at every pair of
endpoints, and Fubini then resolves that rate into the stated source and dissipation terms. -/
theorem kineticLocalChainRuleScalarBalance {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SFinite ν] (T : ℝ) (E : ℝ → ℝ)
    (hE : ContinuousOn E (Icc 0 T)) (R A S B D : ℝ × X → ℝ) (c : ℝ)
    (hR : ∀ z, R z = S z - B z - c * D z)
    (hA : Integrable A ((volume.restrict (Ioo 0 T)).prod ν))
    (hS : Integrable S ((volume.restrict (Ioo 0 T)).prod ν))
    (hB : Integrable B ((volume.restrict (Ioo 0 T)).prod ν))
    (hD : Integrable D ((volume.restrict (Ioo 0 T)).prod ν))
    (hTest : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo 0 T →
      (∫ a in Ioo 0 T, -(deriv θ a * E a) ∂volume) =
        ∫ a in Ioo 0 T,
          θ a * ((∫ x, R (a, x) ∂ν) + (∫ x, A (a, x) ∂ν)) ∂volume) :
    ∀ s t, 0 ≤ s → s < t → t ≤ T →
      E t - E s + c * (∫ a in Ioo s t, ∫ x, D (a, x) ∂ν ∂volume) +
        (∫ a in Ioo s t, ∫ x, B (a, x) ∂ν ∂volume) =
      (∫ a in Ioo s t, ∫ x, S (a, x) ∂ν ∂volume) +
        (∫ a in Ioo s t, ∫ x, A (a, x) ∂ν ∂volume) := by
  intro s t hs hst ht
  have hT : 0 < T := by linarith
  let μT : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ : Measure (ℝ × X) := μT.prod ν
  have hRfun : R = fun z => S z - B z - c * D z := funext hR
  have hRint : Integrable R μ := by
    rw [hRfun]
    exact ((hS.sub hB).sub (hD.const_mul c))
  have hFint : Integrable (fun z => R z + A z) μ := hRint.add hA
  let rate : ℝ → ℝ := fun a => ∫ x, (R (a, x) + A (a, x)) ∂ν
  have hRate : Integrable rate μT := by
    simpa [rate, μ, μT] using hFint.integral_prod_left
  have hRateEq :
      ∀ᵐ a ∂μT,
        (∫ x, R (a, x) ∂ν) + (∫ x, A (a, x) ∂ν) = rate a := by
    filter_upwards [hRint.prod_right_ae, hA.prod_right_ae] with a hRa hAa
    simp only [rate]
    rw [← integral_add hRa hAa]
  have hEloc : LocallyIntegrableOn E (Ioo 0 T) volume :=
    (hE.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo
  have hTestRate : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo 0 T →
      (∫ a in Ioo 0 T, -(deriv θ a * E a) ∂volume) =
        ∫ a in Ioo 0 T, θ a * rate a ∂volume := by
    intro θ hθc hθk hθs
    rw [hTest θ hθc hθk hθs]
    apply integral_congr_ae
    filter_upwards [hRateEq] with a ha
    rw [ha]
  have hRateOn : IntegrableOn rate (Ioo 0 T) volume := hRate
  have hWeak := kineticLocalChainRuleScalarBalanceWeakLineDerivativeOfTestIdentity
    E rate hEloc hRateOn.locallyIntegrableOn hTestRate
  obtain ⟨v, hvcont, hveq⟩ := hWeak.exists_continuousOn_ae_eq hRate
  have hveqIcc : E =ᵐ[volume.restrict (Icc 0 T)] v := by
    rw [kineticLocalChainRuleScalarBalanceClosedTimeRestrict]
    exact hveq
  have hEqOn : EqOn E v (Icc 0 T) :=
    Measure.eqOn_of_ae_eq hveqIcc hE hvcont (by
      rw [closure_interior_Icc hT.ne]
    )
  have hSTime : Integrable (fun a => ∫ x, S (a, x) ∂ν) μT := by
    simpa [μ, μT] using hS.integral_prod_left
  have hBTime : Integrable (fun a => ∫ x, B (a, x) ∂ν) μT := by
    simpa [μ, μT] using hB.integral_prod_left
  have hDTime : Integrable (fun a => ∫ x, D (a, x) ∂ν) μT := by
    simpa [μ, μT] using hD.integral_prod_left
  have hATime : Integrable (fun a => ∫ x, A (a, x) ∂ν) μT := by
    simpa [μ, μT] using hA.integral_prod_left
  have hRateComponents :
      ∀ᵐ a ∂μT,
        rate a = (∫ x, S (a, x) ∂ν) - (∫ x, B (a, x) ∂ν) -
          c * (∫ x, D (a, x) ∂ν) + (∫ x, A (a, x) ∂ν) := by
    filter_upwards [hRateEq, hS.prod_right_ae, hB.prod_right_ae,
      hD.prod_right_ae, hA.prod_right_ae] with a hRatea hSa hBa hDa hAa
    have hRslice :
        (∫ x, R (a, x) ∂ν) = (∫ x, S (a, x) ∂ν) -
          (∫ x, B (a, x) ∂ν) - c * (∫ x, D (a, x) ∂ν) := by
      calc
        _ = ∫ x, S (a, x) - B (a, x) - c * D (a, x) ∂ν := by
          apply integral_congr_ae
          exact ae_of_all ν fun x => hR (a, x)
        _ = (∫ x, S (a, x) - B (a, x) ∂ν) -
            (∫ x, c * D (a, x) ∂ν) :=
          integral_sub (hSa.sub hBa) (hDa.const_mul c)
        _ = _ := by rw [integral_sub hSa hBa, integral_const_mul]
    rw [← hRatea, hRslice]
  have hsI : s ∈ Icc (0 : ℝ) T := ⟨hs, hst.le.trans ht⟩
  have htI : t ∈ Icc (0 : ℝ) T := ⟨hs.trans hst.le, ht⟩
  have hFTC := hWeak.integral_eq_sub hRate hvcont hveq hsI htI
  have hBalance : E t - E s = ∫ a in Ioo s t, rate a ∂volume := by
    have hFTC' : ∫ a in s..t, rate a ∂volume = E t - E s := by
      rw [← hEqOn htI, ← hEqOn hsI] at hFTC
      exact hFTC
    calc
      _ = ∫ a in s..t, rate a ∂volume := hFTC'.symm
      _ = ∫ a in Ioo s t, rate a ∂volume := by
        rw [← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hst.le]
  have hsub : Ioo s t ⊆ Ioo 0 T := by
    rintro a ⟨hsa, hat⟩
    exact ⟨lt_of_le_of_lt hs hsa, lt_of_lt_of_le hat ht⟩
  have hRateComponentsST :
      ∀ᵐ a ∂(volume.restrict (Ioo s t)),
        rate a = (∫ x, S (a, x) ∂ν) - (∫ x, B (a, x) ∂ν) -
          c * (∫ x, D (a, x) ∂ν) + (∫ x, A (a, x) ∂ν) := by
    exact ae_mono (Measure.restrict_mono_set (μ := volume) hsub) hRateComponents
  let μST : Measure ℝ := volume.restrict (Ioo s t)
  have hμSTle : μST ≤ μT := by
    dsimp [μST, μT]
    exact Measure.restrict_mono_set (μ := volume) hsub
  have hSTimeST : Integrable (fun a => ∫ x, S (a, x) ∂ν) μST :=
    hSTime.mono_measure hμSTle
  have hBTimeST : Integrable (fun a => ∫ x, B (a, x) ∂ν) μST :=
    hBTime.mono_measure hμSTle
  have hDTimeST : Integrable (fun a => ∫ x, D (a, x) ∂ν) μST :=
    hDTime.mono_measure hμSTle
  have hATimeST : Integrable (fun a => ∫ x, A (a, x) ∂ν) μST :=
    hATime.mono_measure hμSTle
  have hComponentsST :
      Integrable (fun a =>
        (∫ x, S (a, x) ∂ν) - (∫ x, B (a, x) ∂ν) -
          c * (∫ x, D (a, x) ∂ν)) μST :=
    (hSTimeST.sub hBTimeST).sub (hDTimeST.const_mul c)
  have hComponentIntegral :
      (∫ a, (∫ x, S (a, x) ∂ν) - (∫ x, B (a, x) ∂ν) -
        c * (∫ x, D (a, x) ∂ν) ∂μST) =
      (∫ a, ∫ x, S (a, x) ∂ν ∂μST) -
        (∫ a, ∫ x, B (a, x) ∂ν ∂μST) -
        c * (∫ a, ∫ x, D (a, x) ∂ν ∂μST) := by
    calc
      _ = (∫ a, (∫ x, S (a, x) ∂ν) - (∫ x, B (a, x) ∂ν) ∂μST) -
          (∫ a, c * (∫ x, D (a, x) ∂ν) ∂μST) :=
        integral_sub (hSTimeST.sub hBTimeST) (hDTimeST.const_mul c)
      _ = _ := by rw [integral_sub hSTimeST hBTimeST, integral_const_mul]
  have hBalanceComponents :
      (∫ a in Ioo s t, rate a ∂volume) =
        (∫ a in Ioo s t, ∫ x, S (a, x) ∂ν ∂volume) -
          (∫ a in Ioo s t, ∫ x, B (a, x) ∂ν ∂volume) -
          c * (∫ a in Ioo s t, ∫ x, D (a, x) ∂ν ∂volume) +
          (∫ a in Ioo s t, ∫ x, A (a, x) ∂ν ∂volume) := by
    calc
      _ = ∫ a in Ioo s t,
          ((∫ x, S (a, x) ∂ν) - (∫ x, B (a, x) ∂ν) -
            c * (∫ x, D (a, x) ∂ν) + (∫ x, A (a, x) ∂ν)) ∂volume := by
        apply integral_congr_ae
        exact hRateComponentsST
      _ = (∫ a, (∫ x, S (a, x) ∂ν) - (∫ x, B (a, x) ∂ν) -
          c * (∫ x, D (a, x) ∂ν) ∂μST) +
          ∫ a, (∫ x, A (a, x) ∂ν) ∂μST :=
        integral_add hComponentsST hATimeST
      _ = _ := by rw [hComponentIntegral]
  calc
    _ = ((∫ a in Ioo s t, ∫ x, S (a, x) ∂ν ∂volume) -
        (∫ a in Ioo s t, ∫ x, B (a, x) ∂ν ∂volume) -
        c * (∫ a in Ioo s t, ∫ x, D (a, x) ∂ν ∂volume) +
        (∫ a in Ioo s t, ∫ x, A (a, x) ∂ν ∂volume)) +
        c * (∫ a in Ioo s t, ∫ x, D (a, x) ∂ν ∂volume) +
        (∫ a in Ioo s t, ∫ x, B (a, x) ∂ν ∂volume) := by
      rw [hBalance, hBalanceComponents]
    _ = _ := by ring

end GKEK.Internal.Cauchy

end
