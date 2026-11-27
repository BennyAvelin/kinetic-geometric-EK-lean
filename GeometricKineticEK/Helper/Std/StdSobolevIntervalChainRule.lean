/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import TauCeti.Analysis.Calculus.LineDeriv.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# One-dimensional Sobolev calculus

One-dimensional Sobolev calculus turns the interior weak derivative identity into its unique
absolutely continuous representative, and records the chain rule, trace, and Lipschitz consequences.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Topology

namespace GKEK.Internal.Std

private theorem sobolevIntervalChainRule_ae_on_uIoc {l r : ℝ} (hlr : l < r)
    {f g : ℝ → ℝ} (hfg : f =ᵐ[volume.restrict (Ioo l r)] g) :
    ∀ᵐ t ∂volume, t ∈ uIoc l r → f t = g t := by
  have hfg' : ∀ᵐ t ∂volume, t ∈ Ioo l r → f t = g t :=
    (ae_restrict_iff' measurableSet_Ioo).mp hfg
  filter_upwards [hfg', volume.ae_ne r] with t hfg_t htr ht
  have ht' : t ∈ Ioc l r := by
    simpa [uIoc_of_le hlr.le] using ht
  exact hfg_t ⟨ht'.1, lt_of_le_of_ne ht'.2 htr⟩

private theorem sobolevIntervalChainRule_integral_support
    {l r : ℝ} {φ : ℝ → ℝ} (hφs : tsupport φ ⊆ Ioo l r) (f : ℝ → ℝ) :
    Function.support (fun t ↦ f t * φ t) ⊆ Ioc l r := by
  calc
    Function.support (fun t ↦ f t * φ t) ⊆ tsupport (fun t ↦ f t * φ t) := subset_tsupport _
    _ ⊆ tsupport φ := tsupport_mul_subset_right
    _ ⊆ Ioc l r := hφs.trans Ioo_subset_Ioc_self

private theorem sobolevIntervalChainRule_integral_deriv_support
    {l r : ℝ} {φ : ℝ → ℝ} (hφs : tsupport φ ⊆ Ioo l r) (f : ℝ → ℝ) :
    Function.support (fun t ↦ f t * deriv φ t) ⊆ Ioc l r := by
  calc
    Function.support (fun t ↦ f t * deriv φ t) ⊆ tsupport (fun t ↦ f t * deriv φ t) :=
      subset_tsupport _
    _ ⊆ tsupport (deriv φ) := tsupport_mul_subset_right
    _ ⊆ tsupport φ := tsupport_deriv_subset
    _ ⊆ Ioc l r := hφs.trans Ioo_subset_Ioc_self

/-- One-dimensional Sobolev calculus: the interior weak derivative determines a unique absolutely
continuous representative on the closed interval, with its chain rule, trace, and bounded-
derivative Lipschitz estimate. -/
theorem sobolevIntervalChainRule {l r : ℝ} (hlr : l < r) (u g : ℝ → ℝ)
    (hu : IntervalIntegrable u volume l r) (hg : IntervalIntegrable g volume l r)
    (hInterior : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo l r →
      (∫ t in l..r, -u t * deriv φ t) = (∫ t in l..r, g t * φ t)) :
    ∃ v : ℝ → ℝ,
      AbsolutelyContinuousOnInterval v l r ∧
      (∀ᵐ t ∂(volume.restrict (Ioo l r)), v t = u t) ∧
      (∀ t ∈ Icc l r, v t = v l + (∫ s in l..t, g s)) ∧
      (∀ β : ℝ → ℝ, ContDiff ℝ 1 β → LocallyLipschitzOn Set.univ (deriv β) →
        AbsolutelyContinuousOnInterval (fun t ↦ β (v t)) l r ∧
        (∀ᵐ t ∂(volume.restrict (Ioo l r)),
          deriv (fun t ↦ β (v t)) t = deriv β (v t) * g t) ∧
        ∀ t ∈ Icc l r,
          β (v t) - β (v l) = (∫ s in l..t, deriv β (v s) * g s)) ∧
      (∀ M : ℝ, 0 ≤ M →
        (∀ᵐ t ∂(volume.restrict (Ioo l r)), |g t| ≤ M) →
        ∀ s ∈ Icc l r, ∀ t ∈ Icc l r, |v s - v t| ≤ M * |s - t|) ∧
      (∀ a₀ : ℝ,
        (∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Iio r →
          (∫ t in l..r, -u t * deriv φ t) =
            (∫ t in l..r, g t * φ t) + a₀ * φ l) →
        v l = a₀) ∧
      ∀ w : ℝ → ℝ, AbsolutelyContinuousOnInterval w l r →
        (∀ᵐ t ∂(volume.restrict (Ioo l r)), w t = u t) → EqOn w v (Icc l r) := by
  have huIoo : IntegrableOn u (Ioo l r) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hlr.le).mp hu
  have hgIoo : IntegrableOn g (Ioo l r) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hlr.le).mp hg
  have huLoc : LocallyIntegrableOn u (Ioo l r) volume := huIoo.locallyIntegrableOn
  have hgLoc : LocallyIntegrableOn g (Ioo l r) volume := hgIoo.locallyIntegrableOn
  have hWeak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo l r, isOpen_Ioo⟩ u g 1 := by
    refine (TauCeti.hasWeakLineDerivOn_iff huLoc hgLoc).2 ?_
    intro φ hφ hφc hφs
    have hSupportL : Function.support (fun t ↦ -u t * deriv φ t) ⊆ Ioc l r := by
      calc
        Function.support (fun t ↦ -u t * deriv φ t) ⊆ tsupport (fun t ↦ -u t * deriv φ t) :=
          subset_tsupport _
        _ ⊆ tsupport (deriv φ) := tsupport_mul_subset_right
        _ ⊆ tsupport φ := tsupport_deriv_subset
        _ ⊆ Ioc l r := hφs.trans Ioo_subset_Ioc_self
    have hSupportR : Function.support (fun t ↦ g t * φ t) ⊆ Ioc l r :=
      sobolevIntervalChainRule_integral_support hφs g
    have hInt := hInterior φ hφ hφc hφs
    rw [intervalIntegral.integral_eq_integral_of_support_subset hSupportL,
      intervalIntegral.integral_eq_integral_of_support_subset hSupportR] at hInt
    have hNeg : (∫ t, deriv φ t * u t) = -(∫ t, -u t * deriv φ t) := by
      calc
        (∫ t, deriv φ t * u t) = ∫ t, -(-u t * deriv φ t) := by
          apply integral_congr_ae
          exact ae_of_all _ fun t ↦ by ring
        _ = -(∫ t, -u t * deriv φ t) := by rw [← integral_neg]
    have hSwap : (∫ t, g t * φ t) = ∫ t, φ t * g t := by
      apply integral_congr_ae
      exact ae_of_all _ fun t ↦ by ring
    have hTarget : (∫ t, deriv φ t * u t) = -(∫ t, φ t * g t) := by
      rw [hNeg, hInt, hSwap]
    simpa only [TauCeti.lineDeriv_one, smul_eq_mul] using hTarget
  obtain ⟨c, hc⟩ := hWeak.exists_ae_eq_add_intervalIntegral_left hgIoo
  let v : ℝ → ℝ := fun t ↦ c + ∫ s in l..t, g s
  have hAE : u =ᵐ[volume.restrict (Ioo l r)] v := by
    simpa only [v] using hc
  have hPrimitiveAC : AbsolutelyContinuousOnInterval (fun t ↦ ∫ s in l..t, g s) l r :=
    hg.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hAC : AbsolutelyContinuousOnInterval v l r := by
    have hsum :=
      (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval.add hPrimitiveAC
    apply hsum.congr
    intro t ht
    change c + (∫ s in l..t, g s) = c + (∫ s in l..t, g s)
    rfl
  have hvClosed : ContinuousOn v (Icc l r) := by
    simpa [uIcc_of_le hlr.le] using hAC.continuousOn
  have hvOpen : ContinuousOn v (Ioo l r) := hvClosed.mono Ioo_subset_Icc_self
  have hFormula : ∀ t ∈ Icc l r, v t = v l + (∫ s in l..t, g s) := by
    intro t ht
    simp [v]
  have hDerivV := hWeak.ae_hasDerivAt hvOpen hAE hlr.le
  have hDerivVol : ∀ᵐ t ∂volume, t ∈ Ioo l r → HasDerivAt v (g t) t := by
    filter_upwards [hDerivV] with t ht htI
    exact ht (by simpa [uIoc_of_le hlr.le] using Ioo_subset_Ioc_self htI)
  have hChain : ∀ β : ℝ → ℝ, ContDiff ℝ 1 β →
      LocallyLipschitzOn Set.univ (deriv β) →
      AbsolutelyContinuousOnInterval (fun t ↦ β (v t)) l r ∧
        (∀ᵐ t ∂(volume.restrict (Ioo l r)),
          deriv (fun t ↦ β (v t)) t = deriv β (v t) * g t) ∧
        ∀ t ∈ Icc l r,
          β (v t) - β (v l) = (∫ s in l..t, deriv β (v s) * g s) := by
    intro β hβ _hβ'
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hvClosed
    have hBnonneg : 0 ≤ B := by
      have h := hB l (left_mem_Icc.mpr hlr.le)
      exact (norm_nonneg _).trans h
    have hvRange : ∀ t ∈ Icc l r, v t ∈ Icc (-B) B := by
      intro t ht
      have hnorm := hB t ht
      have habs : |v t| ≤ B := by simpa [Real.norm_eq_abs] using hnorm
      exact abs_le.mp habs
    obtain ⟨C, hC⟩ :=
      (isCompact_Icc : IsCompact (Icc (-B) B)).exists_bound_of_continuousOn
        (hβ.continuous_deriv (by norm_num)).continuousOn
    have hCnonneg : 0 ≤ C := by
      have hzero : (0 : ℝ) ∈ Icc (-B) B := by constructor <;> linarith
      have h := hC (0 : ℝ) hzero
      exact (norm_nonneg _).trans h
    let Cnn : NNReal := ⟨C, hCnonneg⟩
    have hDerivBound : ∀ x ∈ Icc (-B) B, ‖deriv β x‖₊ ≤ Cnn := by
      intro x hx
      apply NNReal.coe_le_coe.mp
      change ‖deriv β x‖ ≤ C
      exact hC x hx
    have hβLip : LipschitzOnWith Cnn β (Icc (-B) B) :=
      Convex.lipschitzOnWith_of_nnNorm_deriv_le
        (fun x _ ↦ (hβ.differentiable (by norm_num)).differentiableAt)
        hDerivBound (convex_Icc _ _)
    have hMap : MapsTo v (uIcc l r) (Icc (-B) B) := by
      intro t ht
      exact hvRange t (by simpa [uIcc_of_le hlr.le] using ht)
    have hChainAC : AbsolutelyContinuousOnInterval (fun t ↦ β (v t)) l r := by
      change AbsolutelyContinuousOnInterval (β ∘ v) l r
      exact hβLip.comp_absolutelyContinuousOnInterval hMap hAC
    have hChainDerivVol : ∀ᵐ t ∂volume,
        t ∈ Ioo l r → deriv (fun s ↦ β (v s)) t = deriv β (v t) * g t := by
      filter_upwards [hDerivVol] with t ht htI
      have hvt := ht htI
      have hβt : HasDerivAt β (deriv β (v t)) (v t) :=
        (hβ.differentiable (by norm_num) (v t)).hasDerivAt
      have hcomp := hβt.comp t hvt
      simpa [Function.comp_def] using hcomp.deriv
    have hChainDeriv : ∀ᵐ t ∂(volume.restrict (Ioo l r)),
        deriv (fun s ↦ β (v s)) t = deriv β (v t) * g t :=
      (ae_restrict_iff' measurableSet_Ioo).2 hChainDerivVol
    have hChainFormula : ∀ t ∈ Icc l r,
        β (v t) - β (v l) = (∫ s in l..t, deriv β (v s) * g s) := by
      intro t ht
      have hACSub : AbsolutelyContinuousOnInterval (fun s ↦ β (v s)) l t :=
        hChainAC.mono (by
          rw [uIcc_of_le ht.1, uIcc_of_le hlr.le]
          exact Icc_subset_Icc_right ht.2)
      have hDerivSub : ∀ᵐ s ∂volume,
          s ∈ uIoc l t → deriv (fun s ↦ β (v s)) s = deriv β (v s) * g s := by
        have hVol : ∀ᵐ s ∂volume,
            s ∈ Ioo l r → deriv (fun s ↦ β (v s)) s = deriv β (v s) * g s :=
          (ae_restrict_iff' measurableSet_Ioo).mp hChainDeriv
        filter_upwards [hVol, volume.ae_ne r] with s hs hsr hst
        have hs' : s ∈ Ioc l t := by
          simpa [uIoc_of_le ht.1] using hst
        exact hs ⟨hs'.1, lt_of_le_of_ne (le_trans hs'.2 ht.2) hsr⟩
      have hInt := hACSub.integral_deriv_eq_sub
      rw [intervalIntegral.integral_congr_ae hDerivSub] at hInt
      simpa using hInt.symm
    exact ⟨hChainAC, hChainDeriv, hChainFormula⟩
  have hBound : ∀ M : ℝ, 0 ≤ M →
      (∀ᵐ t ∂(volume.restrict (Ioo l r)), |g t| ≤ M) →
      ∀ s ∈ Icc l r, ∀ t ∈ Icc l r, |v s - v t| ≤ M * |s - t| := by
    intro M hMnonneg hM s hs t ht
    have hMvol : ∀ᵐ x ∂volume, x ∈ Ioo l r → |g x| ≤ M :=
      (ae_restrict_iff' measurableSet_Ioo).mp hM
    have hOrdered : ∀ s t : ℝ, s ≤ t → s ∈ Icc l r → t ∈ Icc l r →
        |v s - v t| ≤ M * |s - t| := by
      intro s t hst hs ht
      have hBoundIntegrand : ∀ᵐ x ∂volume, x ∈ Ioc s t → ‖g x‖ ≤ M := by
        filter_upwards [hMvol, volume.ae_ne r] with x hMx hxr hxt
        have hx : x ∈ Ioc s t := hxt
        have hxOpen : x ∈ Ioo l r :=
          ⟨lt_of_le_of_lt hs.1 hx.1, lt_of_le_of_ne (le_trans hx.2 ht.2) hxr⟩
        simpa [Real.norm_eq_abs] using hMx hxOpen
      have hIntEq := hWeak.integral_eq_sub hgIoo hvClosed hAE hs ht
      have hIntBound :=
        intervalIntegral.norm_integral_le_of_norm_le hst hBoundIntegrand
          (intervalIntegrable_const (μ := volume) (a := s) (b := t) (c := M))
      calc
        |v s - v t| = ‖∫ x in s..t, g x‖ := by
          rw [hIntEq]
          simp [Real.norm_eq_abs, abs_sub_comm]
        _ ≤ ∫ x in s..t, M := hIntBound
        _ = M * |s - t| := by
          rw [intervalIntegral.integral_const]
          simp [abs_of_nonpos (sub_nonpos.mpr hst), mul_comm]
    rcases le_total s t with hst | hts
    · exact hOrdered s t hst hs ht
    · calc
        |v s - v t| = |v t - v s| := abs_sub_comm _ _
        _ ≤ M * |t - s| := hOrdered t s hts ht hs
        _ = M * |s - t| := by rw [abs_sub_comm t s]
  have hTrace : ∀ a₀ : ℝ,
      (∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Iio r →
        (∫ t in l..r, -u t * deriv φ t) =
          (∫ t in l..r, g t * φ t) + a₀ * φ l) →
      v l = a₀ := by
    intro a₀ hOneSided
    let bump : ContDiffBump l :=
      ⟨(r - l) / 4, (r - l) / 2, by linarith, by linarith⟩
    have hbumpSmooth : ContDiff ℝ (⊤ : ℕ∞) bump := bump.contDiff
    have hbumpCompact : HasCompactSupport bump := bump.hasCompactSupport
    have hbumpSupport : tsupport bump ⊆ Iio r := by
      rw [bump.tsupport_eq]
      intro x hx
      have hxabs : |x - l| ≤ (r - l) / 2 := by
        simpa [Real.dist_eq] using (Metric.mem_closedBall.mp hx)
      have hxupper := (abs_le.mp hxabs).2
      have hhalf : (r - l) / 2 < r - l := by linarith
      have hxlt : x - l < r - l := hxupper.trans_lt hhalf
      have hxlt' := add_lt_add_right hxlt l
      simpa using hxlt'
    have hbumpLeft : bump l = 1 := by
      apply bump.one_of_mem_closedBall
      exact Metric.mem_closedBall_self (by dsimp [bump]; linarith)
    have hbumpRight : bump r = 0 := by
      apply bump.zero_of_le_dist
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hlr)]
      dsimp [bump]
      linarith
    have hIBP :=
      hWeak.integral_deriv_smul_eq_sub hgIoo hvClosed hAE hlr.le
        (bump.contDiff (n := (1 : ℕ∞)))
    simp only [smul_eq_mul] at hIBP
    have hReplace : (∫ t in l..r, -u t * deriv bump t) =
        (∫ t in l..r, -v t * deriv bump t) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [sobolevIntervalChainRule_ae_on_uIoc hlr hAE] with t ht hmem
      rw [ht hmem]
    have hSwap : (∫ t in l..r, bump t * g t) = (∫ t in l..r, g t * bump t) := by
      apply intervalIntegral.integral_congr_ae
      exact ae_of_all _ fun t _ ↦ by ring
    have hIBP' : (∫ t in l..r, -v t * deriv bump t) =
        (∫ t in l..r, g t * bump t) + v l * bump l - bump r * v r := by
      calc
        (∫ t in l..r, -v t * deriv bump t) =
            ∫ t in l..r, -(deriv bump t * v t) := by
              apply intervalIntegral.integral_congr_ae
              exact ae_of_all _ fun t _ ↦ by ring
        _ = -(∫ t in l..r, deriv bump t * v t) := intervalIntegral.integral_neg
        _ = _ := by rw [hIBP, hSwap]; ring
    have hTestOneSided := hOneSided bump hbumpSmooth hbumpCompact hbumpSupport
    have hBoth : (∫ t in l..r, g t * bump t) + a₀ * bump l =
        (∫ t in l..r, g t * bump t) + v l * bump l - bump r * v r := by
      calc
        _ = (∫ t in l..r, -u t * deriv bump t) := hTestOneSided.symm
        _ = _ := hReplace.trans hIBP'
    rw [hbumpLeft, hbumpRight] at hBoth
    linarith
  refine ⟨v, hAC, hAE.symm, hFormula, ?_, hBound, hTrace, ?_⟩
  · intro β hβ hβ'
    exact hChain β hβ hβ'
  · intro w hw hwu
    have hEq : w =ᵐ[volume.restrict (Ioo l r)] v := by
      filter_upwards [hwu, hAE] with t hwt htv
      exact hwt.trans htv
    have hwClosed : ContinuousOn w (Icc l r) := by
      simpa [uIcc_of_le hlr.le] using hw.continuousOn
    exact (Measure.eqOn_open_of_ae_eq hEq isOpen_Ioo
      (hwClosed.mono Ioo_subset_Icc_self) (hvClosed.mono Ioo_subset_Icc_self)).of_subset_closure
        hwClosed hvClosed Ioo_subset_Icc_self
        (closure_Ioo hlr.ne).ge

end GKEK.Internal.Std
