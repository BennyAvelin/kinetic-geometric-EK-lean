/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcEqMoll
public import GeometricKineticEK.Helper.Cauchy.LcEqSliceBound
public import GeometricKineticEK.Helper.Cauchy.LcEqIbp
public import GeometricKineticEK.Helper.Cauchy.LcEqLocalDelta.AdjointCutoff
public import GeometricKineticEK.Helper.Cauchy.LcEqLocalDelta.BetaPrimePairing
public import GeometricKineticEK.Helper.Cauchy.LcEqLocalDelta.ForcePairing
public import GeometricKineticEK.Helper.Cauchy.LcEqLocalDelta.GradientL2
public import GeometricKineticEK.Helper.Cauchy.LcEqLocalDelta.QuadraticPairings
public import GeometricKineticEK.Helper.Std.StdSobolevIntervalChainRule

/-!
# Localized chain identity for mollified Cauchy solutions
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Laplacian NNReal

namespace GKEK.Internal.Cauchy

/-- The common mollified representative and its initial trace for the localized identity for smooth
phase slices. -/
theorem lionsLocalDeltaRepresentativeExists {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (u : ℝ → Phase d → ℝ)
    (r : ℝ × Phase d → ℝ) (f : Phase d → ℝ)
    (hf : MemLp f 2 (GKEK.gibbs U ε))
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hweak : GKEK.LionsWeakFormR U γ ε T f r u)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) :
    ∃ uδ : ℝ × Phase d → ℝ,
      (∀ᵐ z ∂(volume.restrict (Ioo 0 T ×ˢ Set.univ)),
        uδ z = spacetimePhaseMollify φ δ (Function.uncurry u) z.1 z.2) ∧
      (∀ t, ContDiff ℝ ∞ (fun x : Phase d => uδ (t, x))) ∧
      ∀ x, uδ (0, x) = phaseMollify φ δ f x := by
  obtain ⟨uδ, _, huAE, huSmooth, _, _, _, _, _, _, _, _, _, _, _, _,
    hInitial, _⟩ :=
      lionsMollifiedEquation hd U γ ε T hγ hε hT hLip hU0 hConf u r f hf hr
        hgraph hweak φ hφ δ
  exact ⟨uδ, huAE, huSmooth, hInitial⟩


private theorem traceWeak {T : ℝ} (hT : 0 < T) (u g : ℝ → ℝ) (a : ℝ)
    (hg : IntervalIntegrable g volume 0 T)
    (hu : ∀ t ∈ Icc 0 T, u t = a + ∫ s in Icc (0 : ℝ) t, g s) :
    AbsolutelyContinuousOnInterval u 0 T ∧
      ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
        tsupport θ ⊆ Ioo 0 T →
        (∫ s in (0 : ℝ)..T, -u s * deriv θ s) =
          (∫ s in (0 : ℝ)..T, g s * θ s) := by
  have hPrimAC : AbsolutelyContinuousOnInterval (fun t => ∫ s in (0 : ℝ)..t, g s) 0 T :=
    hg.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have hConstAC : AbsolutelyContinuousOnInterval (fun _ : ℝ => a) 0 T :=
    (LipschitzWith.const a).lipschitzOnWith.absolutelyContinuousOnInterval
  have hSumAC : AbsolutelyContinuousOnInterval
      (fun t => a + ∫ s in (0 : ℝ)..t, g s) 0 T := hConstAC.add hPrimAC
  have huEq : EqOn u (fun t => a + ∫ s in (0 : ℝ)..t, g s) (Icc 0 T) := by
    intro t ht
    rw [hu t ht]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1]
  have huAC : AbsolutelyContinuousOnInterval u 0 T := by
    apply hSumAC.congr
    intro t ht
    exact (huEq (by simpa [uIcc_of_le hT.le] using ht)).symm
  have hPrimDeriv : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)), deriv u s = g s := by
    have hderiv := hg.ae_hasDerivAt_integral
    have hderiv' : ∀ᵐ s ∂volume, s ∈ Ioo 0 T →
        HasDerivAt (fun t => ∫ v in (0 : ℝ)..t, g v) (g s) s := by
      filter_upwards [hderiv] with s hs hsI
      have hsIcc : s ∈ uIcc (0 : ℝ) T := by
        simpa [uIcc_of_le hT.le] using (⟨hsI.1.le, hsI.2.le⟩ : s ∈ Icc 0 T)
      exact hs hsIcc 0 left_mem_uIcc
    have hderivRest : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)),
        HasDerivAt (fun t => ∫ v in (0 : ℝ)..t, g v) (g s) s :=
      (ae_restrict_iff' measurableSet_Ioo).2 hderiv'
    filter_upwards [hderivRest, ae_restrict_mem measurableSet_Ioo] with s hAt hsI
    have hEq : (fun t => u t) =ᶠ[𝓝 s] (fun t => a + ∫ v in (0 : ℝ)..t, g v) := by
      filter_upwards [Ioo_mem_nhds hsI.1 hsI.2] with t ht
      have htI : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
      rw [hu t htI, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le htI.1]
    exact (hAt.const_add a).congr_of_eventuallyEq hEq |>.deriv
  refine ⟨huAC, ?_⟩
  intro θ hθ _hθc hθs
  have hθ1 : ContDiff ℝ 1 θ := hθ.of_le (by norm_num)
  have hθAC : AbsolutelyContinuousOnInterval θ 0 T :=
    hθ1.contDiffOn.absolutelyContinuousOnInterval
  have hθ0 : θ 0 = 0 := by
    by_contra hne
    have hs : 0 ∈ tsupport θ := subset_tsupport θ (Function.mem_support.mpr hne)
    linarith [(hθs hs).1]
  have hθT : θ T = 0 := by
    by_contra hne
    have hs : T ∈ tsupport θ := subset_tsupport θ (Function.mem_support.mpr hne)
    linarith [(hθs hs).2]
  have hIBP := huAC.integral_mul_deriv_eq_deriv_mul hθAC
  have hIBP' : (∫ s in (0 : ℝ)..T, u s * deriv θ s) =
      -(∫ s in (0 : ℝ)..T, deriv u s * θ s) := by
    simpa [hθ0, hθT] using hIBP
  calc
    (∫ s in (0 : ℝ)..T, -u s * deriv θ s) =
        -(∫ s in (0 : ℝ)..T, u s * deriv θ s) := by
      calc
        _ = ∫ s in (0 : ℝ)..T, -(u s * deriv θ s) := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards with s hs
          ring_nf
        _ = _ := intervalIntegral.integral_neg
    _ = ∫ s in (0 : ℝ)..T, deriv u s * θ s := by rw [hIBP']; simp
    _ = ∫ s in (0 : ℝ)..T, g s * θ s := by
      apply intervalIntegral.integral_congr_ae
      have hIoo : ∀ᵐ s ∂volume, s ∈ Ioo 0 T → deriv u s = g s :=
        (ae_restrict_iff' measurableSet_Ioo).1 hPrimDeriv
      have hIoc : ∀ᵐ s ∂volume, s ∈ Ioc 0 T →
          deriv u s * θ s = g s * θ s := by
        filter_upwards [hIoo, volume.ae_ne T] with s hs hne hsIoc
        rw [hs ⟨hsIoc.1, lt_of_le_of_ne hsIoc.2 hne⟩]
      simpa [uIoc_of_le hT.le] using hIoc

private theorem traceChain {T : ℝ} (hT : 0 < T) (u g : ℝ → ℝ) (a : ℝ)
    (huI : IntervalIntegrable u volume 0 T) (hg : IntervalIntegrable g volume 0 T)
    (hu : ∀ t ∈ Icc 0 T, u t = a + ∫ s in Icc (0 : ℝ) t, g s)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1) :
    ∀ t ∈ Icc 0 T,
      β (u t) - β (u 0) = ∫ s in (0 : ℝ)..t, deriv β (u s) * g s := by
  have hβ1 : ContDiff ℝ 1 β := hβ.of_le (by norm_num)
  have hβ'Lip : LipschitzOnWith 1 (deriv β) Set.univ := by
    have hbound : ∀ x ∈ (Set.univ : Set ℝ),
        ‖deriv (deriv β) x‖₊ ≤ (1 : ℝ≥0) := by
      intro x _
      apply NNReal.coe_le_coe.mp
      change ‖deriv (deriv β) x‖ ≤ 1
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [(hβ'' x).1], by linarith [(hβ'' x).2]⟩
    exact Convex.lipschitzOnWith_of_nnNorm_deriv_le
      (fun x _ => (hβ.differentiable_deriv_two).differentiableAt)
      hbound convex_univ
  have hβ'LL : LocallyLipschitzOn (Set.univ : Set ℝ) (deriv β) := by
    simpa only [locallyLipschitzOn_univ] using
      (lipschitzOnWith_univ.mp hβ'Lip).locallyLipschitz
  obtain ⟨huAC, hInterior⟩ := traceWeak hT u g a hg hu
  obtain ⟨v, hvAC, hvAE, hvFormula, hvChain, _, _, hUnique⟩ :=
    GKEK.Internal.Std.sobolevIntervalChainRule hT u g huI hg hInterior
  have huEqV : EqOn u v (Icc 0 T) := by
    apply hUnique u huAC
    filter_upwards with s
    rfl
  intro t ht
  have hchain := (hvChain β hβ1 hβ'LL).2.2 t ht
  rw [← huEqV ht, ← huEqV (left_mem_Icc.mpr hT.le)] at hchain
  have hInt :
      (∫ s in (0 : ℝ)..t, deriv β (v s) * g s) =
        ∫ s in (0 : ℝ)..t, deriv β (u s) * g s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with s hs
    have hsIoc : s ∈ Ioc 0 t := by simpa [uIoc_of_le ht.1] using hs
    have hsIcc : s ∈ Icc 0 T := ⟨hsIoc.1.le, le_trans hsIoc.2 ht.2⟩
    rw [huEqV hsIcc]
  rw [hInt] at hchain
  exact hchain

private theorem localDeltaIntegratedTimeChain {d : ℕ} {T : ℝ}
    (β : ℝ → ℝ) (χ : Phase d → ℝ) (μ : Measure (Phase d))
    [SFinite μ] (g D : ℝ → Phase d → ℝ)
    (hChain : ∀ x t, t ∈ Icc 0 T →
      β (g t x) - β (g 0 x) =
        ∫ s in Icc (0 : ℝ) t, deriv β (g s x) * D s x ∂volume)
    (hProd : Integrable
      (fun z : ℝ × Phase d => χ z.2 * deriv β (g z.1 z.2) * D z.1 z.2)
      ((volume.restrict (Icc 0 T)).prod μ))
    (hEnd : ∀ t ∈ Icc 0 T, Integrable (fun x => χ x * β (g t x)) μ) :
    ∀ t ∈ Icc 0 T,
      (∫ x, χ x * β (g t x) ∂μ) =
        (∫ x, χ x * β (g 0 x) ∂μ) +
          ∫ s in Icc (0 : ℝ) t,
            ∫ x, χ x * deriv β (g s x) * D s x ∂μ ∂volume := by
  intro t ht
  have htimeSub : (∫ x, χ x * β (g t x) ∂μ) -
      ∫ x, χ x * β (g 0 x) ∂μ =
      ∫ x, χ x * (β (g t x) - β (g 0 x)) ∂μ := by
    have h0 : 0 ∈ Icc (0 : ℝ) T := ⟨le_rfl, ht.1.trans ht.2⟩
    calc
      _ = ∫ x, (χ x * β (g t x) - χ x * β (g 0 x)) ∂μ :=
        (integral_sub (hEnd t ht) (hEnd 0 h0)).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with x
        ring
  have hsubset : Icc (0 : ℝ) t ⊆ Icc 0 T := by
    intro s hs
    exact ⟨hs.1, hs.2.trans ht.2⟩
  have hmeasure : (volume.restrict (Icc (0 : ℝ) t)).prod μ ≤
      (volume.restrict (Icc (0 : ℝ) T)).prod μ := by
    exact Measure.prod_mono (Measure.restrict_mono_set volume hsubset) le_rfl
  have hProdT : Integrable
      (fun z : ℝ × Phase d => χ z.2 * deriv β (g z.1 z.2) * D z.1 z.2)
      ((volume.restrict (Icc (0 : ℝ) t)).prod μ) := hProd.mono_measure hmeasure
  have hswap :
      (∫ x, ∫ s in Icc (0 : ℝ) t,
        χ x * deriv β (g s x) * D s x ∂volume ∂μ) =
      ∫ s in Icc (0 : ℝ) t,
        ∫ x, χ x * deriv β (g s x) * D s x ∂μ ∂volume :=
    (integral_integral_swap hProdT).symm
  calc
    (∫ x, χ x * β (g t x) ∂μ) =
        (∫ x, χ x * β (g 0 x) ∂μ) +
          ((∫ x, χ x * β (g t x) ∂μ) -
            ∫ x, χ x * β (g 0 x) ∂μ) := by ring
    _ = (∫ x, χ x * β (g 0 x) ∂μ) +
          ∫ x, χ x * (β (g t x) - β (g 0 x)) ∂μ := by rw [htimeSub]
    _ = (∫ x, χ x * β (g 0 x) ∂μ) +
          ∫ x, ∫ s in Icc (0 : ℝ) t,
            χ x * deriv β (g s x) * D s x ∂volume ∂μ := by
            congr 1
            apply integral_congr_ae
            filter_upwards with x
            rw [hChain x t ht]
            rw [← integral_const_mul]
            congr 1
            funext s
            ring
    _ = _ := by rw [hswap]

set_option linter.style.haveILetI false in
private theorem localDeltaIntegrableFromCompactTimeMajorant {d : ℕ} {T C : ℝ}
    (U : Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U)
    (K : Set (Phase d)) (hK : IsCompact K)
    (M : ℝ → ℝ) (hM : MemLp M 2 (volume.restrict (Icc (0 : ℝ) T)))
    (f : ℝ × Phase d → ℝ)
    (hf : AEStronglyMeasurable f
      ((volume.restrict (Icc (0 : ℝ) T)).prod ((GKEK.gibbs U ε).restrict K)))
    (hbound : ∀ᵐ z ∂((volume.restrict (Icc (0 : ℝ) T)).prod
      ((GKEK.gibbs U ε).restrict K)), ‖f z‖ ≤ C * M z.1 ^ 2)
    (hsupport : Function.support f ⊆ Set.univ ×ˢ K) :
    Integrable f ((volume.restrict (Icc (0 : ℝ) T)).prod (GKEK.gibbs U ε)) := by
  let μt : Measure ℝ := volume.restrict (Icc (0 : ℝ) T)
  let μ : Measure (Phase d) := GKEK.gibbs U ε
  let μK : Measure (Phase d) := μ.restrict K
  let ρ : Phase d → ℝ := GKEK.gibbsDensity U ε
  have hU : Continuous U := hLip.continuous
  have hUq : Continuous (fun x : Phase d => U x.q) :=
    hU.comp (WithLp.continuous_fst 2 (Pos d) (Pos d))
  have hp : Continuous (fun x : Phase d => ‖x.p‖) :=
    continuous_norm.comp (WithLp.continuous_snd 2 (Pos d) (Pos d))
  have hham : Continuous (GKEK.ham U) := hUq.add ((continuous_pow 2).comp hp |>.div_const 2)
  have hρ : Continuous ρ := by
    have houter : Continuous (fun y : ℝ => Real.exp (-y / ε)) := by fun_prop
    change Continuous (fun x : Phase d => Real.exp (-(GKEK.ham U x) / ε))
    exact houter.comp hham
  have hρbounded : BddAbove (ρ '' K) := (hK.image hρ).bddAbove
  obtain ⟨b, hb⟩ := hρbounded
  let Cρ : ℝ := max b 0
  have hCρ : 0 ≤ Cρ := le_max_right _ _
  have hρbound : ∀ x ∈ K, ENNReal.ofReal (ρ x) ≤ ENNReal.ofReal Cρ := by
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    dsimp [Cρ]
    exact (hb ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  have hμKtop : μK Set.univ < ⊤ := by
    have hμK : μK Set.univ = ∫⁻ x in K, ENNReal.ofReal (ρ x) ∂volume := by
      change (GKEK.gibbs U ε).restrict K Set.univ = _
      rw [Measure.restrict_apply MeasurableSet.univ, GKEK.gibbs]
      simpa [ρ, GKEK.gibbsDensity, Set.univ_inter] using
        (withDensity_apply
          (fun x : Phase d => ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)))
          hK.measurableSet)
    rw [hμK]
    calc
      (∫⁻ x in K, ENNReal.ofReal (ρ x) ∂volume) ≤
          ∫⁻ x in K, ENNReal.ofReal Cρ ∂volume := by
            apply lintegral_mono_ae
            filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
            exact hρbound x hx
      _ = ENNReal.ofReal Cρ * volume K := by
            rw [lintegral_const]
            simp
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top) hK.measure_lt_top
  have hfiniteK : IsFiniteMeasure μK := ⟨hμKtop⟩
  have hM2 : Integrable (fun t => M t ^ 2) μt := by
    simpa [μt] using hM.integrable_sq
  have hone : Integrable (fun _ : Phase d => (1 : ℝ)) μK := by
    letI instLocalDeltaGibbsFiniteOnCompact : IsFiniteMeasure μK := hfiniteK
    exact integrable_const 1
  have hbase : Integrable (fun z : ℝ × Phase d => M z.1 ^ 2 * (1 : ℝ))
      (μt.prod μK) := hM2.mul_prod hone
  have hmajor : Integrable (fun z : ℝ × Phase d => C * M z.1 ^ 2) (μt.prod μK) := by
    have hmul := hbase.const_mul C
    convert hmul using 1
    funext z
    ring
  have hKint : Integrable f (μt.prod μK) := hmajor.mono' hf hbound
  have hOn : IntegrableOn f (Set.univ ×ˢ K) (μt.prod μ) := by
    letI instLocalDeltaGibbsSFinite : SFinite μ := by
      dsimp [μ]
      rw [GKEK.gibbs]
      infer_instance
    rw [IntegrableOn, ← Measure.prod_restrict]
    simpa [μt, μ, μK] using hKint
  have hsupport' : Function.support f ⊆ Set.univ ×ˢ K := hsupport
  exact (integrableOn_iff_integrable_of_support_subset hsupport').mp hOn

private theorem localDeltaGibbsLeVolume {d : ℕ} (U : Pos d → ℝ) (ε : ℝ)
    (hε : 0 < ε) (hU0 : ∀ q, 0 ≤ U q) : GKEK.gibbs U ε ≤ volume := by
  have hDensity : ∀ x : Phase d,
      ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)) ≤ 1 := by
    intro x
    have hham : 0 ≤ GKEK.ham U x := by
      dsimp [GKEK.ham]
      exact add_nonneg (hU0 x.q) (div_nonneg (sq_nonneg ‖x.p‖) (by norm_num))
    have hExp : Real.exp (-GKEK.ham U x / ε) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hham) hε.le
    simpa using ENNReal.ofReal_le_ofReal hExp
  rw [GKEK.gibbs]
  calc
    volume.withDensity (fun x : Phase d => ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤
        volume.withDensity (fun _ : Phase d => (1 : ENNReal)) :=
      withDensity_mono (ae_of_all _ hDensity)
    _ = volume := by simp

private theorem localDeltaGibbsCompactAEM {d : ℕ} {T : ℝ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hU0 : ∀ q, 0 ≤ U q)
    (K : Set (Phase d)) (f : ℝ × Phase d → ℝ)
    (hf : AEStronglyMeasurable f
      ((volume.restrict (Ioo (0 : ℝ) T)).prod volume)) :
    AEStronglyMeasurable f
      ((volume.restrict (Icc (0 : ℝ) T)).prod ((GKEK.gibbs U ε).restrict K)) := by
  have htime : volume.restrict (Icc (0 : ℝ) T) =
      volume.restrict (Ioo (0 : ℝ) T) := restrict_Ioo_eq_restrict_Icc.symm
  have hphase := Measure.restrict_mono_measure
    (localDeltaGibbsLeVolume U ε hε hU0) K
  have hprod :
      (volume.restrict (Icc (0 : ℝ) T)).prod ((GKEK.gibbs U ε).restrict K) ≤
        (volume.restrict (Ioo (0 : ℝ) T)).prod volume := by
    rw [htime]
    exact Measure.prod_mono le_rfl (hphase.trans Measure.restrict_le_self)
  exact hf.mono_measure hprod

set_option linter.style.haveILetI false in
private theorem localDeltaAECompactProduct {d : ℕ} {T : ℝ}
    (U : Pos d → ℝ) (ε : ℝ)
    (K : Set (Phase d)) (hK : IsCompact K)
    (P : ℝ × Phase d → Prop)
    (hP : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)), ∀ x ∈ K, P (t, x)) :
    ∀ᵐ z ∂((volume.restrict (Icc (0 : ℝ) T)).prod
      ((GKEK.gibbs U ε).restrict K)), P z := by
  classical
  let μ : Measure (Phase d) := GKEK.gibbs U ε
  let μK : Measure (Phase d) := μ.restrict K
  let μt : Measure ℝ := volume.restrict (Icc (0 : ℝ) T)
  letI instLocalDeltaAEGibbsSFinite : SFinite μ := by
    dsimp [μ]
    rw [GKEK.gibbs]
    infer_instance
  letI instLocalDeltaAEGibbsRestrSFinite : SFinite μK := by
    dsimp [μK]
    infer_instance
  letI instLocalDeltaAETimeSFinite : SFinite μt := by infer_instance
  have hP' : ∀ᵐ t ∂μt, ∀ x ∈ K, P (t, x) := by simpa [μt] using hP
  have hfst : ∀ᵐ z ∂(μt.prod μK), ∀ x ∈ K, P (z.1, x) :=
    Measure.quasiMeasurePreserving_fst.ae hP'
  have hsnd : ∀ᵐ x ∂μK, x ∈ K := by
    simpa [μK] using ae_restrict_mem hK.measurableSet
  have hsnd' : ∀ᵐ z ∂(μt.prod μK), z.2 ∈ K :=
    Measure.quasiMeasurePreserving_snd.ae hsnd
  filter_upwards [hfst, hsnd'] with z hz hzK
  exact hz z.2 hzK

private theorem localDeltaIntegratedSpatialBalance {T c : ℝ}
    (A Q B S F : ℝ → ℝ)
    (hSpatial : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T)),
      A s + c * Q s = B s + S s - F s)
    (hA : Integrable A (volume.restrict (Icc 0 T)))
    (hQ : Integrable Q (volume.restrict (Icc 0 T)))
    (hB : Integrable B (volume.restrict (Icc 0 T)))
    (hS : Integrable S (volume.restrict (Icc 0 T)))
    (hF : Integrable F (volume.restrict (Icc 0 T))) :
    ∀ t ∈ Icc (0 : ℝ) T,
      (∫ s in Icc (0 : ℝ) t, A s ∂volume) +
          c * (∫ s in Icc (0 : ℝ) t, Q s ∂volume) =
        (∫ s in Icc (0 : ℝ) t, B s ∂volume) +
          (∫ s in Icc (0 : ℝ) t, S s ∂volume) -
          (∫ s in Icc (0 : ℝ) t, F s ∂volume) := by
  intro t ht
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := by
    intro s hs
    exact ⟨hs.1, hs.2.trans ht.2⟩
  have hmeasure := Measure.restrict_mono_set volume hsub
  have hA' := hA.mono_measure hmeasure
  have hQ' := hQ.mono_measure hmeasure
  have hB' := hB.mono_measure hmeasure
  have hS' := hS.mono_measure hmeasure
  have hF' := hF.mono_measure hmeasure
  have hSpatial' := ae_mono hmeasure hSpatial
  have hIntegral :
      ∫ s in Icc (0 : ℝ) t, A s + c * Q s ∂volume =
        ∫ s in Icc (0 : ℝ) t, B s + S s - F s ∂volume := by
    apply integral_congr_ae
    exact hSpatial'
  have hleft := integral_add hA' (hQ'.const_mul c)
  have hright :
      ∫ s in Icc (0 : ℝ) t, B s + S s - F s ∂volume =
        (∫ s in Icc (0 : ℝ) t, B s ∂volume) +
          (∫ s in Icc (0 : ℝ) t, S s ∂volume) -
          (∫ s in Icc (0 : ℝ) t, F s ∂volume) := by
    calc
      _ = (∫ s in Icc (0 : ℝ) t, (B + S) s ∂volume) -
          ∫ s in Icc (0 : ℝ) t, F s ∂volume := by
            change ∫ s in Icc (0 : ℝ) t, (B + S) s - F s ∂volume = _
            exact integral_sub (hB'.add hS') hF'
      _ = _ := by
        change (∫ s in Icc (0 : ℝ) t, B s + S s ∂volume) -
          ∫ s in Icc (0 : ℝ) t, F s ∂volume = _
        rw [integral_add hB' hS']
  rw [hleft, hright] at hIntegral
  rw [integral_const_mul] at hIntegral
  linarith

private theorem localDeltaTimeAssembly {d : ℕ} {T c : ℝ}
    (β : ℝ → ℝ) (χ : Phase d → ℝ) (μ : Measure (Phase d)) [SFinite μ]
    (g D : ℝ → Phase d → ℝ) (A Q B S F : ℝ → ℝ)
    (hChain : ∀ x t, t ∈ Icc 0 T →
      β (g t x) - β (g 0 x) =
        ∫ s in Icc (0 : ℝ) t, deriv β (g s x) * D s x ∂volume)
    (hProd : Integrable
      (fun z : ℝ × Phase d => χ z.2 * deriv β (g z.1 z.2) * D z.1 z.2)
      ((volume.restrict (Icc 0 T)).prod μ))
    (hEnd : ∀ t ∈ Icc 0 T, Integrable (fun x => χ x * β (g t x)) μ)
    (hSpatial : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T)),
      A s + c * Q s = B s + S s - F s)
    (hAdef : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T)),
      A s = ∫ x, χ x * deriv β (g s x) * D s x ∂μ)
    (hA : Integrable A (volume.restrict (Icc 0 T)))
    (hQ : Integrable Q (volume.restrict (Icc 0 T)))
    (hB : Integrable B (volume.restrict (Icc 0 T)))
    (hS : Integrable S (volume.restrict (Icc 0 T)))
    (hF : Integrable F (volume.restrict (Icc 0 T))) :
    ∀ t ∈ Icc (0 : ℝ) T,
      (∫ x, χ x * β (g t x) ∂μ) + c *
          (∫ s in Icc (0 : ℝ) t, Q s ∂volume) =
        (∫ x, χ x * β (g 0 x) ∂μ) +
          (∫ s in Icc (0 : ℝ) t, B s ∂volume) +
          (∫ s in Icc (0 : ℝ) t, S s ∂volume) -
          (∫ s in Icc (0 : ℝ) t, F s ∂volume) := by
  intro t ht
  have hTrace := localDeltaIntegratedTimeChain β χ μ g D hChain hProd hEnd t ht
  have hBalance := localDeltaIntegratedSpatialBalance A Q B S F hSpatial
    hA hQ hB hS hF t ht
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := by
    intro s hs
    exact ⟨hs.1, hs.2.trans ht.2⟩
  have hAdef' := ae_mono (Measure.restrict_mono_set volume hsub) hAdef
  have hAtime :
      (∫ s in Icc (0 : ℝ) t, A s ∂volume) =
        ∫ s in Icc (0 : ℝ) t,
          ∫ x, χ x * deriv β (g s x) * D s x ∂μ ∂volume := by
    apply integral_congr_ae
    exact hAdef'
  rw [hTrace, ← hAtime]
  linear_combination hBalance

private theorem localDeltaGradQComp {d : ℕ} (g : Phase d → ℝ) (hg : ContDiff ℝ 2 g)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (x : Phase d) :
    GKEK.gradQ (fun y => β (g y.2)) (0, x) =
      deriv β (g x) • GKEK.gradQ (fun y => g y.2) (0, x) := by
  let qf : Pos d → ℝ := fun q => g (Phase.mk q x.p)
  have hqf : ContDiff ℝ 2 qf := by
    dsimp [qf]
    exact hg.comp (by
      change ContDiff ℝ 2 (fun q : Pos d => WithLp.toLp 2 (q, x.p))
      exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const))
  have hqDiff : DifferentiableAt ℝ qf x.q :=
    (hqf.contDiffAt).differentiableAt (by norm_num)
  have hβDiff : DifferentiableAt ℝ β (qf x.q) := hβ.differentiable (by norm_num) (qf x.q)
  have hcomp := hβDiff.hasDerivAt.comp_hasGradientAt hqDiff.hasGradientAt
  have hphase : Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp 2 x
  have hvalue : qf x.q = g x := by simpa [qf] using congrArg g hphase
  change gradient (β ∘ qf) x.q = deriv β (g x) • gradient qf x.q
  rw [hvalue] at hcomp
  exact hcomp.gradient

private theorem localDeltaGradPComp {d : ℕ} (g : Phase d → ℝ) (hg : ContDiff ℝ 2 g)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (x : Phase d) :
    GKEK.gradP (fun y => β (g y.2)) (0, x) =
      deriv β (g x) • GKEK.gradP (fun y => g y.2) (0, x) := by
  let pf : Pos d → ℝ := fun p => g (Phase.mk x.q p)
  have hpf : ContDiff ℝ 2 pf := by
    dsimp [pf]
    exact hg.comp (by
      change ContDiff ℝ 2 (fun p : Pos d => WithLp.toLp 2 (x.q, p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id))
  have hpDiff : DifferentiableAt ℝ pf x.p :=
    (hpf.contDiffAt).differentiableAt (by norm_num)
  have hβDiff : DifferentiableAt ℝ β (pf x.p) := hβ.differentiable (by norm_num) (pf x.p)
  have hcomp := hβDiff.hasDerivAt.comp_hasGradientAt hpDiff.hasGradientAt
  have hphase : Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp 2 x
  have hvalue : pf x.p = g x := by simpa [pf] using congrArg g hphase
  change gradient (β ∘ pf) x.p = deriv β (g x) • gradient pf x.p
  rw [hvalue] at hcomp
  exact hcomp.gradient

private def localDeltaAffineLine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x e : E) : ℝ → E := fun t => t • e + x

private theorem localDeltaAffineLineHasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x e : E) (t : ℝ) :
    HasDerivAt (localDeltaAffineLine x e) e t := by
  change HasDerivAt (fun s : ℝ => s • e + x) e t
  simpa only [localDeltaAffineLine, id_def, one_smul] using
    ((hasDerivAt_id t).smul_const e).add_const x

private theorem localDeltaAffineLineIteratedDerivTwo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (x e : E) (t : ℝ) :
    iteratedDeriv 2 (localDeltaAffineLine x e) t = 0 := by
  have hderiv : deriv (localDeltaAffineLine x e) = fun _ => e := by
    funext s
    exact (localDeltaAffineLineHasDerivAt x e s).deriv
  simp [iteratedDeriv_succ, hderiv]

private theorem localDeltaAffineLineIteratedDerivEqHessian
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (x e : E) :
    iteratedDeriv 2 (fun t => f (localDeltaAffineLine x e t)) 0 =
      iteratedFDeriv ℝ 2 f x ![e, e] := by
  let c := localDeltaAffineLine x e
  have hc0 : c 0 = x := by simp [c, localDeltaAffineLine]
  have hcDer : HasDerivAt c e 0 := by
    simpa [c] using localDeltaAffineLineHasDerivAt x e 0
  have hc2 : ContDiff ℝ 2 c := by
    change ContDiff ℝ 2 (fun t : ℝ => t • e + x)
    fun_prop
  have hfAt : ContDiffAt ℝ 2 f (c 0) := by simpa [hc0] using hf.contDiffAt
  have h := iteratedDeriv_vcomp_two (hg := hfAt) (hf := hc2.contDiffAt)
  rw [hc0, hcDer.deriv, localDeltaAffineLineIteratedDerivTwo x e 0] at h
  have hvec : (fun _ : Fin 2 => e) = ![e, e] := by
    funext i
    fin_cases i <;> rfl
  rw [hvec] at h
  simpa [c, Function.comp_def] using h

private theorem localDeltaAffineLineCompSecond
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (x e : E) :
    iteratedFDeriv ℝ 2 (β ∘ f) x ![e, e] =
      deriv (deriv β) (f x) * (fderiv ℝ f x e) ^ 2 +
        deriv β (f x) * iteratedFDeriv ℝ 2 f x ![e, e] := by
  let c := localDeltaAffineLine x e
  let u : ℝ → ℝ := f ∘ c
  have hc : ContDiff ℝ 2 c := by
    change ContDiff ℝ 2 (fun t : ℝ => t • e + x)
    fun_prop
  have hu : ContDiff ℝ 2 u := hf.comp hc
  have hc0 : c 0 = x := by simp [c, localDeltaAffineLine]
  have hcDer := localDeltaAffineLineHasDerivAt x e 0
  have huDer : HasDerivAt u (fderiv ℝ f x e) 0 := by
    have hfAt : DifferentiableAt ℝ f x := (hf.contDiffAt).differentiableAt (by norm_num)
    have hcDer' : HasDerivAt c e 0 := by simpa [c] using hcDer
    have h := HasFDerivAt.comp_hasDerivAt_of_eq
      (f := c) (x := 0) (y := x) hfAt.hasFDerivAt hcDer' hc0.symm
    simpa [u, Function.comp_def, hc0] using h
  have huSecond : iteratedDeriv 2 u 0 = iteratedFDeriv ℝ 2 f x ![e, e] := by
    simpa [u, c, Function.comp_def] using localDeltaAffineLineIteratedDerivEqHessian f hf x e
  have hβu := iteratedDeriv_scomp_two
    (hg := hβ.contDiffAt (x := u 0)) (hf := hu.contDiffAt (x := 0))
  rw [huDer.deriv, huSecond] at hβu
  have hscalar : iteratedDeriv 2 (fun t => β (f (localDeltaAffineLine x e t))) 0 =
      deriv (deriv β) (f x) * (fderiv ℝ f x e) ^ 2 +
        deriv β (f x) * iteratedFDeriv ℝ 2 f x ![e, e] := by
    simpa [u, c, Function.comp_def, iteratedDeriv_succ, hc0, pow_two,
      mul_comm, mul_left_comm, mul_assoc] using hβu
  have hcomp : ContDiff ℝ 2 (β ∘ f) := hβ.comp hf
  have hcompLine := localDeltaAffineLineIteratedDerivEqHessian (β ∘ f) hcomp x e
  have hcompLine' :
      iteratedDeriv 2 (fun t => β (f (localDeltaAffineLine x e t))) 0 =
        iteratedFDeriv ℝ 2 (β ∘ f) x ![e, e] := by
    simpa [Function.comp_def] using hcompLine
  rw [hcompLine'] at hscalar
  exact hscalar

private theorem localDeltaLapPComp {d : ℕ} (g : Phase d → ℝ) (hg : ContDiff ℝ 2 g)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (x : Phase d) :
    GKEK.lapP (fun y => β (g y.2)) (0, x) =
      deriv β (g x) * GKEK.lapP (fun y => g y.2) (0, x) +
        deriv (deriv β) (g x) * ‖GKEK.gradP (fun y => g y.2) (0, x)‖ ^ 2 := by
  have htraceG := lapP_eq_sum_iteratedFDeriv g hg x
  have htraceB := lapP_eq_sum_iteratedFDeriv (β ∘ g) (hβ.comp hg) x
  have htraceG' : GKEK.lapP (fun y => g y.2) (0, x) =
      ∑ i : Fin d, iteratedFDeriv ℝ 2 g x
        ![Phase.mk 0 (EuclideanSpace.single i 1), Phase.mk 0 (EuclideanSpace.single i 1)] := by
    simpa [GKEK.lapP] using htraceG
  have htraceB' : GKEK.lapP (fun y => β (g y.2)) (0, x) =
      ∑ i : Fin d, iteratedFDeriv ℝ 2 (β ∘ g) x
        ![Phase.mk 0 (EuclideanSpace.single i 1), Phase.mk 0 (EuclideanSpace.single i 1)] := by
    simpa [GKEK.lapP, Function.comp_def] using htraceB
  have hdiag (i : Fin d) :
      iteratedFDeriv ℝ 2 (β ∘ g) x
          ![Phase.mk 0 (EuclideanSpace.single i 1), Phase.mk 0 (EuclideanSpace.single i 1)] =
        deriv (deriv β) (g x) *
            (fderiv ℝ g x (Phase.mk 0 (EuclideanSpace.single i 1))) ^ 2 +
          deriv β (g x) * iteratedFDeriv ℝ 2 g x
            ![Phase.mk 0 (EuclideanSpace.single i 1), Phase.mk 0 (EuclideanSpace.single i 1)] := by
    exact localDeltaAffineLineCompSecond g hg β hβ x
      (Phase.mk 0 (EuclideanSpace.single i 1))
  have hcoordSum :
      ∑ i : Fin d, (fderiv ℝ g x (Phase.mk 0 (EuclideanSpace.single i 1))) ^ 2 =
        ‖GKEK.gradP (fun y => g y.2) (0, x)‖ ^ 2 := by
    calc
      _ = ∑ i : Fin d,
          (inner ℝ (EuclideanSpace.single i 1)
            (GKEK.gradP (fun y => g y.2) (0, x))) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        have h := phase_fderiv_eq_inner_gradQ_add_inner_gradP
          g (hg.of_le (by norm_num)) x 0 (EuclideanSpace.single i 1)
        have h' : fderiv ℝ g x (Phase.mk 0 (EuclideanSpace.single i 1)) =
            inner ℝ (EuclideanSpace.single i 1) (GKEK.gradP (fun y => g y.2) (0, x)) := by
          simpa using h
        rw [h']
      _ = ‖GKEK.gradP (fun y => g y.2) (0, x)‖ ^ 2 := by
        let w := GKEK.gradP (fun y => g y.2) (0, x)
        have hsum : ∑ i : Fin d, (inner ℝ (EuclideanSpace.single i 1) w) ^ 2 =
            ∑ i : Fin d, (WithLp.ofLp w) i ^ 2 := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [real_inner_comm, EuclideanSpace.inner_single_right]
          simp
        rw [hsum]
        exact (EuclideanSpace.real_norm_sq_eq w).symm
  calc
    GKEK.lapP (fun y => β (g y.2)) (0, x) =
        ∑ i : Fin d, iteratedFDeriv ℝ 2 (β ∘ g) x
          ![Phase.mk 0 (EuclideanSpace.single i 1),
            Phase.mk 0 (EuclideanSpace.single i 1)] := htraceB'
    _ = ∑ i : Fin d,
        (deriv (deriv β) (g x) * (fderiv ℝ g x
            (Phase.mk 0 (EuclideanSpace.single i 1))) ^ 2 +
          deriv β (g x) * iteratedFDeriv ℝ 2 g x
            ![Phase.mk 0 (EuclideanSpace.single i 1), Phase.mk 0 (EuclideanSpace.single i 1)]) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hdiag i
    _ = deriv (deriv β) (g x) *
          (∑ i : Fin d, (fderiv ℝ g x
            (Phase.mk 0 (EuclideanSpace.single i 1))) ^ 2) +
        deriv β (g x) *
          (∑ i : Fin d, iteratedFDeriv ℝ 2 g x
            ![Phase.mk 0 (EuclideanSpace.single i 1), Phase.mk 0 (EuclideanSpace.single i 1)]) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = deriv β (g x) * GKEK.lapP (fun y => g y.2) (0, x) +
        deriv (deriv β) (g x) * ‖GKEK.gradP (fun y => g y.2) (0, x)‖ ^ 2 := by
          rw [hcoordSum, ← htraceG']
          ring

private theorem localDeltaGeneratorComp {d : ℕ} (U : Pos d → ℝ) (γ ε : ℝ)
    (g : Phase d → ℝ) (hg : ContDiff ℝ 2 g)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (x : Phase d) :
    GKEK.generator U γ ε (fun y => β (g y.2)) (0, x) =
      deriv β (g x) * GKEK.generator U γ ε (fun y => g y.2) (0, x) +
        γ * ε * deriv (deriv β) (g x) *
          ‖GKEK.gradP (fun y => g y.2) (0, x)‖ ^ 2 := by
  simp only [GKEK.generator, localDeltaGradQComp g hg β hβ x,
    localDeltaGradPComp g hg β hβ x, localDeltaLapPComp g hg β hβ x]
  simp only [inner_smul_right]
  ring

private theorem localDeltaGradP_le_iteratedFDeriv {d : ℕ}
    (g : Phase d → ℝ) (hg : ContDiff ℝ ∞ g) (x : Phase d) :
    ‖GKEK.gradP (fun z => g z.2) (0, x)‖ ≤
      Real.sqrt d * ‖iteratedFDeriv ℝ 1 g x‖ := by
  let v : Pos d := GKEK.gradP (fun z => g z.2) (0, x)
  let J : ℝ := ‖iteratedFDeriv ℝ 1 g x‖
  have hcoord (i : Fin d) : |v i| ≤ J := by
    let e : Pos d := EuclideanSpace.single i 1
    let w : Phase d := Phase.mk 0 e
    have hphase := phase_fderiv_eq_inner_gradQ_add_inner_gradP
      g (hg.of_le (by norm_num)) x 0 e
    have hfd : fderiv ℝ g x w = inner ℝ e v := by
      simpa [w, v, GKEK.gradP, GKEK.gradQ] using hphase
    have hw : ‖w‖ = 1 := by
      simp [w, Phase.mk, e]
    have hfdnorm : ‖fderiv ℝ g x‖ = J := by
      simp [J, norm_iteratedFDeriv_one]
    calc
      |v i| = |inner ℝ e v| := by
        congr 1
        rw [real_inner_comm, EuclideanSpace.inner_single_right]
        simp
      _ = |fderiv ℝ g x w| := by rw [hfd]
      _ ≤ ‖fderiv ℝ g x w‖ := by rw [Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ g x‖ * ‖w‖ := fderiv ℝ g x |>.le_opNorm w
      _ = J := by rw [hw, mul_one, hfdnorm]
  have hJnonneg : 0 ≤ J := by simp [J]
  have hsum : (∑ i : Fin d, (v i) ^ 2) ≤ (d : ℝ) * J ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin d, J ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hi := (sq_le_sq₀ (abs_nonneg (v i)) hJnonneg).2 (hcoord i)
        simpa only [sq_abs] using hi
      _ = (d : ℝ) * J ^ 2 := by simp
  calc
    ‖v‖ = √(∑ i : Fin d, (v i) ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      simp [Real.norm_eq_abs, sq_abs]
    _ ≤ √((d : ℝ) * J ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * J := by
      rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq_eq_abs,
        abs_of_nonneg hJnonneg]

private theorem localDeltaMomentumPartialLineDeriv {d : ℕ} (f : Phase d → ℝ)
    (hf : ∀ q : Pos d, ContDiff ℝ 1 (fun p : Pos d => f (Phase.mk q p)))
    (i : Fin d) (x : Phase d) :
    HasLineDerivAt ℝ f (GKEK.phaseMomentumPartial f i x) x
      (Phase.mk 0 (EuclideanSpace.single i 1)) := by
  let e : Pos d := EuclideanSpace.single i 1
  let s : Pos d → ℝ := fun p => f (Phase.mk x.q p)
  let c : ℝ → Pos d := localDeltaAffineLine x.p e
  have hc0 : c 0 = x.p := by simp [c, localDeltaAffineLine]
  have hc : HasDerivAt c e 0 := by
    simpa [c] using localDeltaAffineLineHasDerivAt x.p e 0
  have hs : DifferentiableAt ℝ s x.p :=
    (hf x.q).differentiable (by norm_num) x.p
  have hcomp := hs.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hc0.symm
  have hcomp' : HasDerivAt (fun t => s (c t))
      (GKEK.phaseMomentumPartial f i x) 0 := by
    simpa [s, c, GKEK.phaseMomentumPartial, hc0, e, localDeltaAffineLine,
      Function.comp_def] using hcomp
  have harg (t : ℝ) :
      x + t • Phase.mk 0 e = Phase.mk x.q (c t) := by
    apply WithLp.ofLp_injective
    change WithLp.ofLp x + t • (0, e) = (x.q, c t)
    rw [show WithLp.ofLp x = (x.q, x.p) from rfl]
    simp [c, localDeltaAffineLine, e, add_comm]
  have hEq : (fun t => f (x + t • Phase.mk 0 e)) = fun t => s (c t) := by
    funext t
    rw [harg]
  change HasDerivAt (fun t => f (x + t • Phase.mk 0 e))
    (GKEK.phaseMomentumPartial f i x) 0
  exact hcomp'.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hEq)

private theorem localDeltaGibbsDensityContinuous {d : ℕ} (U : Pos d → ℝ)
    (ε : ℝ) (hLip : LocallyLipschitz U) :
    Continuous (GKEK.gibbsDensity U ε) := by
  have hU : Continuous U := hLip.continuous
  have hUq : Continuous (fun x : Phase d => U x.q) :=
    hU.comp (WithLp.continuous_fst 2 (Pos d) (Pos d))
  have hp : Continuous (fun x : Phase d => ‖x.p‖) :=
    continuous_norm.comp (WithLp.continuous_snd 2 (Pos d) (Pos d))
  have hkin : Continuous (fun x : Phase d => ‖x.p‖ ^ 2 / 2) :=
    ((continuous_pow 2).comp hp).div_const 2
  have hham : Continuous (GKEK.ham U) := hUq.add hkin
  have houter : Continuous (fun y : ℝ => Real.exp (-y / ε)) := by fun_prop
  change Continuous (fun x : Phase d => Real.exp (-(GKEK.ham U x) / ε))
  exact houter.comp hham

private theorem localDeltaGibbsLocallyFinite {d : ℕ} (U : Pos d → ℝ)
    (ε : ℝ) (hLip : LocallyLipschitz U) :
    IsLocallyFiniteMeasure (GKEK.gibbs U ε) := by
  have hU : Continuous U := hLip.continuous
  have hq : Continuous (GKEK.Phase.q : Phase d → Pos d) := by
    change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
    fun_prop
  have hp : Continuous (fun x : Phase d => ‖x.p‖) := by
    change Continuous (fun x : WithLp 2 (Pos d × Pos d) => ‖(WithLp.ofLp x).2‖)
    fun_prop
  have hham : Continuous (GKEK.ham U) := by
    unfold GKEK.ham
    exact (hU.comp hq).add ((continuous_pow 2).comp hp |>.div_const 2)
  change IsLocallyFiniteMeasure (volume.withDensity fun x : Phase d =>
    ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)))
  exact IsLocallyFiniteMeasure.withDensity_ofReal
    (Real.continuous_exp.comp (hham.neg.div_const ε))

private theorem localDeltaIntegralGibbs_eq_density {d : ℕ} (U : Pos d → ℝ)
    (ε : ℝ) (hLip : LocallyLipschitz U) (f : Phase d → ℝ) :
    (∫ x, f x ∂GKEK.gibbs U ε) =
      ∫ x, GKEK.gibbsDensity U ε x * f x ∂volume := by
  rw [GKEK.gibbs, integral_withDensity_eq_integral_toReal_smul]
  · apply integral_congr_ae
    filter_upwards with x
    change (ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))).toReal * f x =
      Real.exp (-GKEK.ham U x / ε) * f x
    rw [ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))]
  · exact (localDeltaGibbsDensityContinuous U ε hLip).measurable.ennreal_ofReal
  · filter_upwards with x
    exact ENNReal.ofReal_lt_top

private theorem localDeltaIntegrableGibbsOfCompact {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U)
    (f a : Phase d → ℝ) (hf : LocallyIntegrable f volume)
    (ha : Continuous a) (hcompact : HasCompactSupport a) :
    Integrable (fun x => a x * f x) (GKEK.gibbs U ε) := by
  let ρ : Phase d → ℝ := GKEK.gibbsDensity U ε
  let ρe : Phase d → ENNReal := fun x => ENNReal.ofReal (ρ x)
  have hρ : Continuous ρ := localDeltaGibbsDensityContinuous U ε hLip
  have hρmeas : AEMeasurable ρe volume := hρ.measurable.ennreal_ofReal.aemeasurable
  have hρtop : ∀ᵐ x ∂volume, ρe x < ⊤ := by
    filter_upwards with x
    exact ENNReal.ofReal_lt_top
  have haρ : Continuous (fun x => a x * ρ x) := ha.mul hρ
  have hcompactρ : HasCompactSupport (fun x => a x * ρ x) := hcompact.mul_right
  have hbase : Integrable (fun x => (a x * ρ x) * f x) volume := by
    simpa [smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using
      hf.integrable_smul_left_of_hasCompactSupport haρ hcompactρ
  rw [GKEK.gibbs]
  apply (integrable_withDensity_iff_integrable_smul₀' hρmeas hρtop).2
  have heq : (fun x => (ρe x).toReal • (a x * f x)) =
      fun x => (a x * ρ x) * f x := by
    funext x
    change (ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))).toReal *
      (a x * f x) = _
    rw [ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))]
    change Real.exp (-GKEK.ham U x / ε) * (a x * f x) =
      (a x * Real.exp (-GKEK.ham U x / ε)) * f x
    ring
  simpa only [← heq, smul_eq_mul] using hbase

private theorem localDeltaGibbsDensityMomentumContDiff {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (q : Pos d) :
    ContDiff ℝ ∞ (fun p : Pos d => GKEK.gibbsDensity U ε (Phase.mk q p)) := by
  have hnorm : ContDiff ℝ ∞ (fun p : Pos d => ‖p‖ ^ 2) := by
    have heq : (fun p : Pos d => ‖p‖ ^ 2) = fun p => inner ℝ p p := by
      funext p
      exact (real_inner_self_eq_norm_sq p).symm
    rw [heq]
    exact contDiff_inner.comp (contDiff_id.prodMk contDiff_id)
  have hkin : ContDiff ℝ ∞ (fun p : Pos d => ‖p‖ ^ 2 / 2) := hnorm.div_const 2
  have hham : ContDiff ℝ ∞ (fun p : Pos d => U q + ‖p‖ ^ 2 / 2) :=
    contDiff_const.add hkin
  change ContDiff ℝ ∞ (fun p : Pos d => Real.exp (-(U q + ‖p‖ ^ 2 / 2) / ε))
  exact Real.contDiff_exp.comp (hham.neg.div_const ε)

private theorem localDeltaWeightedTestMomentumContDiff {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (g : Phase d → ℝ) (hg : ContDiff ℝ ∞ g)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (χ : Phase d → ℝ)
    (hχ : GKEK.IsPhaseTest χ) :
    ∀ q, ContDiff ℝ 1 (fun p : Pos d =>
      χ (Phase.mk q p) * deriv β (g (Phase.mk q p)) *
        GKEK.gibbsDensity U ε (Phase.mk q p)) := by
  intro q
  have hmap : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk q p) := by
    change ContDiff ℝ ∞ (fun p : Pos d => WithLp.toLp 2 (q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hχp : ContDiff ℝ ∞ (fun p : Pos d => χ (Phase.mk q p)) := hχ.1.comp hmap
  have hgp : ContDiff ℝ ∞ (fun p : Pos d => g (Phase.mk q p)) := hg.comp hmap
  have hβ' : ContDiff ℝ 1 (deriv β) := hβ.deriv'
  have hβgp : ContDiff ℝ 1 (fun p : Pos d => deriv β (g (Phase.mk q p))) :=
    hβ'.comp (hgp.of_le (by norm_num))
  have hρp : ContDiff ℝ ∞ (fun p : Pos d => GKEK.gibbsDensity U ε (Phase.mk q p)) :=
    localDeltaGibbsDensityMomentumContDiff U ε q
  exact (hχp.of_le (by norm_num)).mul hβgp |>.mul (hρp.of_le (by norm_num))

private theorem localDeltaSpatialBalance {d : ℕ} (U : Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (g : Phase d → ℝ) (hg : ContDiff ℝ 2 g)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (χ : Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ)
    (r C D : Phase d → ℝ) (F : Phase d → Pos d)
    (hEq : ∀ x, D x = GKEK.generator U γ ε (fun z => g z.2) (0, x) +
      r x - C x + momentumDivergence (fun z => F z.2) (0, x))
    (hForceIbP : (∫ x, χ x * deriv β (g x) * momentumDivergence
        (fun z => F z.2) (0, x) ∂GKEK.gibbs U ε) =
      -∫ x, inner ℝ (F x)
        (GKEK.gradP (fun z => χ z.2 * deriv β (g z.2) *
          GKEK.gibbsDensity U ε z.2) (0, x)) ∂volume)
    (hIG : Integrable (fun x => χ x * deriv β (g x) *
      GKEK.generator U γ ε (fun z => g z.2) (0, x)) (GKEK.gibbs U ε))
    (hIS : Integrable (fun x => χ x * deriv β (g x) * (r x - C x))
      (GKEK.gibbs U ε))
    (hIF : Integrable (fun x => χ x * deriv β (g x) * momentumDivergence
      (fun z => F z.2) (0, x)) (GKEK.gibbs U ε))
    (hIComp : Integrable (fun x => χ x *
      GKEK.generator U γ ε (fun z => β (g z.2)) (0, x)) (GKEK.gibbs U ε))
    (hIQ : Integrable (fun x => χ x * deriv (deriv β) (g x) *
      ‖GKEK.gradP (fun z => g z.2) (0, x)‖ ^ 2) (GKEK.gibbs U ε))
    :
    (∫ x, χ x * deriv β (g x) * D x ∂GKEK.gibbs U ε) +
      γ * ε * (∫ x, χ x * deriv (deriv β) (g x) *
        ‖GKEK.gradP (fun z => g z.2) (0, x)‖ ^ 2 ∂GKEK.gibbs U ε) =
    (∫ x, β (g x) * GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
      ∂GKEK.gibbs U ε) +
      (∫ x, χ x * deriv β (g x) * (r x - C x) ∂GKEK.gibbs U ε) -
      (∫ x, inner ℝ (F x)
        (GKEK.gradP (fun z => χ z.2 * deriv β (g z.2) *
          GKEK.gibbsDensity U ε z.2) (0, x)) ∂volume) := by
  have hComp := localDeltaGeneratorComp U γ ε g hg β hβ
  have hIBP := lionsWeightedIntegrationByParts U γ ε hγ hε hLip
    (fun x => β (g x)) χ (hβ.comp hg) hχ
  have hEqInt :
      (∫ x, χ x * deriv β (g x) * D x ∂GKEK.gibbs U ε) =
        (∫ x, χ x * deriv β (g x) *
          GKEK.generator U γ ε (fun z => g z.2) (0, x) ∂GKEK.gibbs U ε) +
        (∫ x, χ x * deriv β (g x) * (r x - C x) ∂GKEK.gibbs U ε) +
        (∫ x, χ x * deriv β (g x) * momentumDivergence
          (fun z => F z.2) (0, x) ∂GKEK.gibbs U ε) := by
    calc
      _ = ∫ x, χ x * deriv β (g x) *
          (GKEK.generator U γ ε (fun z => g z.2) (0, x) +
            (r x - C x) + momentumDivergence (fun z => F z.2) (0, x))
          ∂GKEK.gibbs U ε := by
            apply integral_congr_ae
            filter_upwards with x
            rw [hEq x]
            ring_nf
      _ = ∫ x, (χ x * deriv β (g x) *
          GKEK.generator U γ ε (fun z => g z.2) (0, x)) +
          (χ x * deriv β (g x) * (r x - C x) +
            χ x * deriv β (g x) * momentumDivergence (fun z => F z.2) (0, x))
          ∂GKEK.gibbs U ε := by
        congr 1
        funext x
        ring
      _ = _ := by
        have hsum :
            (fun x => χ x * deriv β (g x) *
              GKEK.generator U γ ε (fun z => g z.2) (0, x) +
                (χ x * deriv β (g x) * (r x - C x) +
                  χ x * deriv β (g x) * momentumDivergence
                    (fun z => F z.2) (0, x))) =
              (fun x => χ x * deriv β (g x) *
                GKEK.generator U γ ε (fun z => g z.2) (0, x)) +
                ((fun x => χ x * deriv β (g x) * (r x - C x)) +
                  fun x => χ x * deriv β (g x) * momentumDivergence
                    (fun z => F z.2) (0, x)) := by
          funext x
          rfl
        rw [hsum]
        calc
          _ = (∫ x, χ x * deriv β (g x) *
                GKEK.generator U γ ε (fun z => g z.2) (0, x) ∂GKEK.gibbs U ε) +
              ∫ x, χ x * deriv β (g x) * (r x - C x) +
                χ x * deriv β (g x) * momentumDivergence (fun z => F z.2) (0, x)
                  ∂GKEK.gibbs U ε :=
            integral_add' hIG (hIS.add hIF)
          _ = _ := by
            have hsplit : (fun x => χ x * deriv β (g x) * (r x - C x) +
                χ x * deriv β (g x) * momentumDivergence (fun z => F z.2) (0, x)) =
                (fun x => χ x * deriv β (g x) * (r x - C x)) +
                  (fun x => χ x * deriv β (g x) * momentumDivergence
                    (fun z => F z.2) (0, x)) := by
              funext x
              rfl
            rw [hsplit, integral_add' hIS hIF]
            ring
  have hChainInt :
      (∫ x, χ x * deriv β (g x) *
        GKEK.generator U γ ε (fun z => g z.2) (0, x) ∂GKEK.gibbs U ε) =
        (∫ x, χ x * GKEK.generator U γ ε (fun z => β (g z.2)) (0, x)
          ∂GKEK.gibbs U ε) -
        γ * ε * (∫ x, χ x * deriv (deriv β) (g x) *
          ‖GKEK.gradP (fun z => g z.2) (0, x)‖ ^ 2 ∂GKEK.gibbs U ε) := by
    have hPoint (x : Phase d) :
        χ x * deriv β (g x) * GKEK.generator U γ ε (fun z => g z.2) (0, x) =
          χ x * GKEK.generator U γ ε (fun z => β (g z.2)) (0, x) -
            γ * ε * (χ x * deriv (deriv β) (g x) *
              ‖GKEK.gradP (fun z => g z.2) (0, x)‖ ^ 2) := by
      rw [hComp]
      ring
    have hICompOnly : Integrable (fun x => χ x *
        GKEK.generator U γ ε (fun z => β (g z.2)) (0, x)) (GKEK.gibbs U ε) := hIComp
    calc
      _ = ∫ x, χ x * GKEK.generator U γ ε (fun z => β (g z.2)) (0, x) -
          γ * ε * (χ x * deriv (deriv β) (g x) *
            ‖GKEK.gradP (fun z => g z.2) (0, x)‖ ^ 2)
          ∂GKEK.gibbs U ε := by
            apply integral_congr_ae
            filter_upwards with x
            exact hPoint x
      _ = _ := by
        rw [integral_sub hIComp (hIQ.const_mul (γ * ε))]
        rw [integral_const_mul]
  rw [hEqInt, hChainInt, hIBP.1, hForceIbP]
  ring

private theorem localDeltaForceIbpFromLineDeriv {d : ℕ}
    (a : Phase d → ℝ) (F : Phase d → Pos d)
    (haLine : ∀ i x, HasLineDerivAt ℝ a (GKEK.phaseMomentumPartial a i x) x
      (Phase.mk 0 (EuclideanSpace.single i 1)))
    (hFLine : ∀ i x, HasLineDerivAt ℝ (fun y => F y i)
      (GKEK.phaseMomentumPartial (fun y => F y i) i x) x
      (Phase.mk 0 (EuclideanSpace.single i 1)))
    (hFDerivA : ∀ i, Integrable (fun x => a x *
      GKEK.phaseMomentumPartial (fun y => F y i) i x) volume)
    (hADerivF : ∀ i, Integrable (fun x =>
      GKEK.phaseMomentumPartial a i x * F x i) volume)
    (hAF : ∀ i, Integrable (fun x => a x * F x i) volume) :
    (∫ x, a x * momentumDivergence (fun z => F z.2) (0, x) ∂volume) =
      -∫ x, inner ℝ (F x)
        (GKEK.gradP (fun z => a z.2) (0, x)) ∂volume := by
  classical
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hCoord (i : Fin d) :
      (∫ x, a x * GKEK.phaseMomentumPartial (fun y => F y i) i x ∂volume) =
        -(∫ x, GKEK.phaseMomentumPartial a i x * F x i ∂volume) := by
    have hIBP := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := B) (hADerivF i) (hFDerivA i) (hAF i)
      (fun x _ => haLine i x) (fun x _ => hFLine i x)
    simpa [B] using hIBP
  have hLeft :
      (∫ x, a x * momentumDivergence (fun z => F z.2) (0, x) ∂volume) =
        ∑ i : Fin d, ∫ x, a x * GKEK.phaseMomentumPartial (fun y => F y i) i x ∂volume := by
    simp only [momentumDivergence, Finset.mul_sum]
    exact integral_finsetSum _ (fun i hi => hFDerivA i)
  have hRight :
      (∫ x, ∑ i : Fin d, GKEK.phaseMomentumPartial a i x * F x i ∂volume) =
        ∑ i : Fin d, ∫ x, GKEK.phaseMomentumPartial a i x * F x i ∂volume :=
    integral_finsetSum _ (fun i hi => hADerivF i)
  calc
    _ = ∑ i : Fin d, ∫ x, a x * GKEK.phaseMomentumPartial (fun y => F y i) i x
        ∂volume := hLeft
    _ = -(∑ i : Fin d, ∫ x, GKEK.phaseMomentumPartial a i x * F x i ∂volume) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      exact hCoord i
    _ = -(∫ x, ∑ i : Fin d,
        GKEK.phaseMomentumPartial a i x * F x i ∂volume) := by rw [hRight]
    _ = -∫ x, inner ℝ (F x) (GKEK.gradP (fun z => a z.2) (0, x)) ∂volume := by
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      rw [real_inner_comm]
      rw [GKEK.gradP, inner_gradient_left]
      let L : Pos d →L[ℝ] ℝ :=
        fderiv ℝ (fun p : Pos d => a (Phase.mk x.q p)) x.p
      have hdecomp : F x = ∑ i : Fin d,
          (F x i) • EuclideanSpace.single i (1 : ℝ) := by
        symm
        simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] using
          (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (F x)
      calc
        _ = ∑ i : Fin d, L ((F x i) • EuclideanSpace.single i (1 : ℝ)) := by
          apply Finset.sum_congr rfl
          intro i hi
          simp [L, GKEK.phaseMomentumPartial, smul_eq_mul, mul_comm]
        _ = L (∑ i : Fin d, (F x i) • EuclideanSpace.single i (1 : ℝ)) := by
          rw [map_sum]
        _ = L (F x) := by rw [← hdecomp]

private theorem localDeltaWeightedForceIbp {d : ℕ} (U : Pos d → ℝ)
    (ε : ℝ) (hLip : LocallyLipschitz U) (a : Phase d → ℝ)
    (haSlice : ∀ q, ContDiff ℝ 1 (fun p : Pos d => a (Phase.mk q p)))
    (F : Phase d → Pos d)
    (hFSlice : ∀ q i, ContDiff ℝ 1 (fun p : Pos d => F (Phase.mk q p) i))
    (hFDerivA : ∀ i, Integrable (fun x => a x *
      GKEK.phaseMomentumPartial (fun y => F y i) i x) volume)
    (hADerivF : ∀ i, Integrable (fun x =>
      GKEK.phaseMomentumPartial a i x * F x i) volume)
    (hAF : ∀ i, Integrable (fun x => a x * F x i) volume)
    (ψ : Phase d → ℝ)
    (hψ : ∀ x, a x = ψ x * GKEK.gibbsDensity U ε x) :
    (∫ x, ψ x * momentumDivergence (fun z => F z.2) (0, x)
      ∂GKEK.gibbs U ε) =
      -∫ x, inner ℝ (F x) (GKEK.gradP (fun z => a z.2) (0, x)) ∂volume := by
  have haLine : ∀ i x, HasLineDerivAt ℝ a (GKEK.phaseMomentumPartial a i x) x
      (Phase.mk 0 (EuclideanSpace.single i 1)) := by
    intro i x
    exact localDeltaMomentumPartialLineDeriv a haSlice i x
  have hFLine : ∀ i x, HasLineDerivAt ℝ (fun y => F y i)
      (GKEK.phaseMomentumPartial (fun y => F y i) i x) x
      (Phase.mk 0 (EuclideanSpace.single i 1)) := by
    intro i x
    exact localDeltaMomentumPartialLineDeriv (fun y => F y i)
      (fun q => hFSlice q i) i x
  have hIBP := localDeltaForceIbpFromLineDeriv a F haLine hFLine
    hFDerivA hADerivF hAF
  have hDensity := localDeltaIntegralGibbs_eq_density U ε hLip
    (fun x => ψ x * momentumDivergence (fun z => F z.2) (0, x))
  calc
    (∫ x, ψ x * momentumDivergence (fun z => F z.2) (0, x)
        ∂GKEK.gibbs U ε) =
      ∫ x, ψ x * momentumDivergence (fun z => F z.2) (0, x) *
        GKEK.gibbsDensity U ε x ∂volume := by
          calc
            _ = ∫ x, GKEK.gibbsDensity U ε x *
                (ψ x * momentumDivergence (fun z => F z.2) (0, x)) ∂volume := hDensity
            _ = _ := by
              apply integral_congr_ae
              filter_upwards with x
              ring
    _ = ∫ x, a x * momentumDivergence (fun z => F z.2) (0, x) ∂volume := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hψ x]
      ring
    _ = _ := hIBP

private theorem localDeltaBetaPrimeLipschitz {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 2 β)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1) :
    LipschitzOnWith 1 (deriv β) Set.univ := by
  have hbound : ∀ x ∈ (Set.univ : Set ℝ),
      ‖deriv (deriv β) x‖₊ ≤ (1 : ℝ≥0) := by
    intro x _
    apply NNReal.coe_le_coe.mp
    change ‖deriv (deriv β) x‖ ≤ 1
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(hβ'' x).1], (hβ'' x).2⟩
  exact Convex.lipschitzOnWith_of_nnNorm_deriv_le
    (fun x _ => (hβ.differentiable_deriv_two).differentiableAt)
    hbound convex_univ

private theorem localDeltaBetaPrimeAbs {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 2 β) (hβ'0 : deriv β 0 = 0)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1)
    (x : ℝ) : |deriv β x| ≤ |x| := by
  have h := (localDeltaBetaPrimeLipschitz hβ hβ'').dist_le_mul x (by simp)
    0 (by simp)
  simpa [Real.dist_eq, hβ'0] using h

private theorem localDeltaBetaAbs {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 2 β) (hβ0 : β 0 = 0) (hβ'0 : deriv β 0 = 0)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1)
    (x : ℝ) : |β x| ≤ x ^ 2 := by
  have hβ'bound := localDeltaBetaPrimeAbs hβ hβ'0 hβ''
  by_cases hx0 : x = 0
  · simp [hx0, hβ0]
  by_cases hxpos : 0 < x
  · obtain ⟨c, hc, hSlope⟩ := exists_deriv_eq_slope β hxpos
      hβ.continuous.continuousOn
      ((hβ.differentiable (by norm_num)).differentiableOn)
    have hcAbs : |c| ≤ |x| := by
      rw [abs_of_pos hc.1, abs_of_pos hxpos]
      exact hc.2.le
    have hβeq : β x = deriv β c * x := by
      have hs : deriv β c = β x / x := by simpa [hβ0] using hSlope
      have hmul := (div_eq_iff (ne_of_gt hxpos)).mp hs.symm
      nlinarith
    calc
      |β x| = |deriv β c * x| := by rw [hβeq]
      _ = |deriv β c| * |x| := abs_mul _ _
      _ ≤ |c| * |x| := mul_le_mul_of_nonneg_right (hβ'bound c) (abs_nonneg x)
      _ ≤ |x| * |x| := mul_le_mul_of_nonneg_right hcAbs (abs_nonneg x)
      _ = x ^ 2 := by rw [← sq_abs]; ring
  · have hxneg : x < 0 := lt_of_le_of_ne (le_of_not_gt hxpos) hx0
    obtain ⟨c, hc, hSlope⟩ := exists_deriv_eq_slope β hxneg
      hβ.continuous.continuousOn
      ((hβ.differentiable (by norm_num)).differentiableOn)
    have hcAbs : |c| ≤ |x| := by
      rw [abs_of_neg hc.2, abs_of_neg hxneg]
      exact neg_le_neg hc.1.le
    have hβeq : β x = deriv β c * x := by
      have hs : deriv β c = β x / x := by simpa [hβ0] using hSlope
      have hmul := (div_eq_iff (ne_of_lt hxneg)).mp hs.symm
      nlinarith
    calc
      |β x| = |deriv β c * x| := by rw [hβeq]
      _ = |deriv β c| * |x| := abs_mul _ _
      _ ≤ |c| * |x| := mul_le_mul_of_nonneg_right (hβ'bound c) (abs_nonneg x)
      _ ≤ |x| * |x| := mul_le_mul_of_nonneg_right hcAbs (abs_nonneg x)
      _ = x ^ 2 := by rw [← sq_abs]; ring

private theorem localDeltaAELocallyIntegrableTimeSlice {d : ℕ} {T : ℝ}
    (w : ℝ × Phase d → ℝ)
    (hw : LocallyIntegrableOn w (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (Phase d)))
      (volume.prod volume)) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), LocallyIntegrable (fun x => w (t, x)) volume := by
  classical
  obtain ⟨V, hVopen, hcover, hVint⟩ := hw.exists_nat_integrableOn
  have hSopen (n : ℕ) : IsOpen (V n ∩
      (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (Phase d)))) :=
    (hVopen n).inter (isOpen_Ioo.prod isOpen_univ)
  have hSint (n : ℕ) : Integrable
      (Set.indicator (V n ∩ (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (Phase d)))) w)
      (volume.prod volume) :=
    (hVint n).integrable_indicator (hSopen n).measurableSet
  have hsections (n : ℕ) : ∀ᵐ t ∂volume, Integrable
      (fun x => Set.indicator
        ((fun x : Phase d => (t, x)) ⁻¹'
          (V n ∩ (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (Phase d)))))
        (fun x => w (t, x)) x) volume := by
    simpa only [Set.indicator_apply, Set.mem_preimage, Prod.mk.injEq] using
      hSint n |>.prod_right_ae
  have hae : ∀ᵐ t ∂volume, ∀ n : ℕ, Integrable
      (fun x => Set.indicator
        ((fun x : Phase d => (t, x)) ⁻¹'
          (V n ∩ (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (Phase d)))))
        (fun x => w (t, x)) x) volume := ae_all_iff.2 hsections
  filter_upwards [ae_restrict_of_ae hae,
    ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) T))]
      with t ht htI
  have hlocal (n : ℕ) : IntegrableOn (fun x => w (t, x))
      ((fun x : Phase d => (t, x)) ⁻¹'
        (V n ∩ (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (Phase d))))) volume := by
    have hm : MeasurableSet ((fun x : Phase d => (t, x)) ⁻¹'
        (V n ∩ (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (Phase d))))) := by
      exact (hSopen n).measurableSet.preimage
        (continuous_const.prodMk continuous_id).measurable
    exact (integrable_indicator_iff hm).1 (ht n)
  intro x
  have htx : (t, x) ∈ Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (Phase d)) :=
    ⟨htI, Set.mem_univ _⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (t, x) ∈ V n := by
    have h := hcover htx
    simpa only [Set.mem_iUnion] using h
  let S : Set (Phase d) :=
    (fun y : Phase d => (t, y)) ⁻¹'
      (V n ∩ (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (Phase d))))
  have hxS : x ∈ S := by
    change (t, x) ∈ V n ∩ (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (Phase d)))
    exact ⟨hn, htx⟩
  have hSopen' : IsOpen S := by
    exact (hSopen n).preimage (continuous_const.prodMk continuous_id)
  have hSnhds : S ∈ 𝓝 x := hSopen'.mem_nhds hxS
  exact ⟨S, hSnhds, hlocal n⟩

private theorem localDeltaRawSlicesLocallyMemLp {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (u : ℝ → Phase d → ℝ)
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      GKEK.LocallyMemLpOn volume Set.univ (u t) := by
  classical
  obtain ⟨_, huMem, _, _⟩ := hgraph
  let K₀ : Set (Phase d) := {0}
  have hK₀ : IsCompact K₀ := by simp [K₀]
  let R (n : ℕ) : ℝ := δ.1 + (n : ℝ) + 1
  let K₁ (n : ℕ) : Set (Phase d) := Metric.closedBall 0 (R n)
  have hK₁ (n : ℕ) : IsCompact (K₁ n) := isCompact_closedBall 0 (R n)
  have hK₁def (n : ℕ) : K₁ n =
      {x | ∃ y ∈ K₀, dist x y ≤ R n} := by
    ext x
    simp [K₁, K₀, Metric.mem_closedBall, dist_zero_right]
  have hδR (n : ℕ) : δ.1 ≤ R n := by
    dsimp [R]
    linarith
  have hSliceMem (n : ℕ) : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      MemLp (fun x => u t x) 2 (volume.restrict (K₁ n)) := by
    obtain ⟨Ck, _, hAll⟩ := lionsSliceBoundOfRadius hd U γ ε T hγ hε hT
      hLip hU0 hConf φ hφ δ (R n) K₀ (K₁ n) hK₀ (hK₁ n)
      (hK₁def n) (hδR n)
    obtain ⟨S, hSnull, hSregular, _, _⟩ := hAll (Function.uncurry u)
      (fun _ => 0) huMem (by simp)
    have hSae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), t ∈ S := by
      rw [ae_iff]
      exact hSnull
    filter_upwards [hSae] with t ht
    exact (hSregular t ht).2.2.1
  have hAll : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), ∀ n : ℕ,
      MemLp (fun x => u t x) 2 (volume.restrict (K₁ n)) := ae_all_iff.2 hSliceMem
  filter_upwards [hAll] with t ht
  intro K hK _
  obtain ⟨B, hB⟩ := (hK.image continuous_norm).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt (max B 0)
  have hKsub : K ⊆ K₁ n := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖x‖ ≤ B := hB ⟨x, hx, rfl⟩
      _ ≤ max B 0 := le_max_left _ _
      _ ≤ (n : ℝ) := le_of_lt hn
      _ ≤ R n := by dsimp [R]; nlinarith [δ.2]
  exact (ht n).mono_measure (Measure.restrict_mono_set volume hKsub)

private theorem localDeltaForceDensityLocallyIntegrable {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U) (w : Phase d → ℝ)
    (hw : GKEK.LocallyMemLpOn volume Set.univ w) :
    LocallyIntegrable (fun y : Phase d => w y • gradient U y.q) volume := by
  classical
  let F : Phase d → Pos d := fun y => w y • gradient U y.q
  have hFloc : GKEK.LocallyMemLpOn volume Set.univ F := by
    intro K hK hKU
    have hwK := hw K hK hKU
    let Q : Set (Pos d) := Phase.q '' K
    have hQcompact : IsCompact Q := hK.image
      (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d)))
    obtain ⟨δQ, hδQ, _⟩ := hQcompact.exists_cthickening_subset_open isOpen_univ
      (by intro q hq; trivial)
    let Qext : Set (Pos d) := Metric.cthickening δQ Q
    have hQextCompact : IsCompact Qext := hQcompact.cthickening
    obtain ⟨C, hUlip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      hQextCompact (hLip.locallyLipschitzOn (s := Qext))
    have hbound : ∀ y ∈ K, ‖gradient U y.q‖ ≤ (C : ℝ) := by
      intro y hy
      have hqy : y.q ∈ Q := ⟨y, hy, rfl⟩
      have hqInterior : y.q ∈ interior Qext := by
        apply Metric.thickening_subset_interior_cthickening
        apply Metric.mem_thickening_iff.mpr
        refine ⟨y.q, hqy, ?_⟩
        simp [hδQ]
      have hUlipInterior : LipschitzOnWith C U (interior Qext) :=
        hUlip.mono interior_subset
      have hderiv := norm_fderiv_le_of_lipschitzOn ℝ
        (isOpen_interior.mem_nhds hqInterior) hUlipInterior
      calc
        ‖gradient U y.q‖ = ‖fderiv ℝ U y.q‖ := by
          rw [gradient]
          exact (InnerProductSpace.toDual ℝ (Pos d)).symm.norm_map _
        _ ≤ C := hderiv
    have hqCont : Continuous (Phase.q : Phase d → Pos d) :=
      continuous_fst.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d))
    have hgradMeas : Measurable (fun y : Phase d => gradient U y.q) := by
      change Measurable (fun y => (InnerProductSpace.toDual ℝ (Pos d)).symm
        (fderiv ℝ U (Phase.q y)))
      exact (InnerProductSpace.toDual ℝ (Pos d)).symm.continuous.measurable.comp
        ((measurable_fderiv ℝ U).comp hqCont.measurable)
    have hgradAEM : AEStronglyMeasurable (fun y : Phase d => gradient U y.q)
        (volume.restrict K) :=
      hgradMeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
    have hprodAEM : AEStronglyMeasurable F (volume.restrict K) :=
      hwK.aestronglyMeasurable.smul hgradAEM
    refine hwK.of_le_mul (c := (C : ℝ)) hprodAEM ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    dsimp [F]
    calc
      ‖w y • gradient U y.q‖ = ‖w y‖ * ‖gradient U y.q‖ := norm_smul _ _
      _ ≤ ‖w y‖ * (C : ℝ) :=
        mul_le_mul_of_nonneg_left (hbound y hy) (norm_nonneg _)
      _ = (C : ℝ) * ‖w y‖ := by ring
  exact locallyIntegrableOn_univ.mp
    (locallyIntegrableOn_of_locallyMemLpOn volume Set.univ isOpen_univ F hFloc)

private theorem localDeltaGradientTimeMajorant {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hT : 0 < T) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (u : ℝ → Phase d → ℝ)
    (r : ℝ × Phase d → ℝ) (uδ : ℝ × Phase d → ℝ)
    (huMem : MemLp (Function.uncurry u) 2
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (huSmooth : ∀ t, ContDiff ℝ ∞ (fun x : Phase d => uδ (t, x)))
    (hRaw : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ x,
      uδ (t, x) = spacetimePhaseMollify φ δ (Function.uncurry u) t x)
    (K : Set (Phase d)) (hK : IsCompact K) :
    ∃ N : ℝ → ℝ, MemLp N 2 (volume.restrict (Icc (0 : ℝ) T)) ∧
      ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)), ∀ x ∈ K,
        ‖GKEK.gradP (fun z => uδ (t, z.2)) (0, x)‖ ≤ N t := by
  let R : ℝ := δ.1 + 1
  let K₁ : Set (Phase d) := {x | ∃ y ∈ K, dist x y ≤ R}
  have hR : 0 < R := by dsimp [R]; linarith [δ.2]
  have hδR : δ.1 ≤ R := by dsimp [R]; linarith [δ.2]
  have hK₁compact : IsCompact K₁ := by
    have hcthickening : K₁ = Metric.cthickening R K := by
      rw [hK.cthickening_eq_biUnion_closedBall hR.le]
      ext x
      simp [K₁, Metric.mem_closedBall]
    rw [hcthickening]
    exact hK.cthickening
  have hK₁def : K₁ = {x | ∃ y ∈ K, dist x y ≤ R} := rfl
  obtain ⟨Ck, hCk, hAll⟩ := lionsSliceBoundOfRadius hd U γ ε T hγ hε hT
    hLip hU0 hConf φ hφ δ R K K₁ hK hK₁compact hK₁def hδR
  obtain ⟨S, hSnull, hSregular, hSbound, hStime⟩ :=
    hAll (Function.uncurry u) r huMem hr
  let E : ℝ → ENNReal := fun t =>
    eLpNorm (fun x => u t x) 2 (volume.restrict K₁) +
      eLpNorm (fun x => r (t, x)) 2 (volume.restrict K₁)
  have hE : MemLp E 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    simpa [E] using hStime
  have hSae : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), t ∈ S := by
    rw [ae_iff]
    exact hSnull
  have hEfinite : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), E t ≠ ⊤ := by
    filter_upwards [hSae] with t ht
    obtain ⟨_, _, huSlice, hrSlice⟩ := hSregular t ht
    have huNe : eLpNorm (fun x => u t x) 2 (volume.restrict K₁) ≠ ⊤ :=
      huSlice.eLpNorm_ne_top
    have hrNe : eLpNorm (fun x => r (t, x)) 2 (volume.restrict K₁) ≠ ⊤ :=
      hrSlice.eLpNorm_ne_top
    exact ENNReal.add_ne_top.mpr ⟨huNe, hrNe⟩
  let Ereal : ℝ → ℝ := fun t => (E t).toReal
  have hErealAEM : AEStronglyMeasurable Ereal (volume.restrict (Ioo (0 : ℝ) T)) := by
    apply AEMeasurable.aestronglyMeasurable
    exact ENNReal.measurable_toReal.comp_aemeasurable
      hE.aestronglyMeasurable.aemeasurable
  have hErealBound : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      ‖Ereal t‖ₑ ≤ ‖E t‖ₑ := by
    filter_upwards [hEfinite] with t ht
    have hreal := ENNReal.ofReal_toReal ht
    simpa [Ereal, Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg] using
      (le_of_eq hreal)
  have hEreal : MemLp Ereal 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    hE.of_le_eNorm hErealAEM hErealBound
  let N : ℝ → ℝ := fun t => (Real.sqrt d * Ck 1) * Ereal t
  have hNopen : MemLp N 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    simpa [N] using hEreal.const_mul (Real.sqrt d * Ck 1)
  have hN : MemLp N 2 (volume.restrict (Icc (0 : ℝ) T)) := by
    simpa only [restrict_Ioo_eq_restrict_Icc] using hNopen
  have hboundOpen : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), ∀ x ∈ K,
      ‖GKEK.gradP (fun z => uδ (t, z.2)) (0, x)‖ ≤ N t := by
    filter_upwards [hSae, hRaw] with t htS hRawt
    obtain ⟨huSlice, hDSmooth, hUmemK, hRmemK⟩ := hSregular t htS
    intro x hx
    have hjetBound : ‖iteratedFDeriv ℝ 1 (fun y => uδ (t, y)) x‖ ≤
        Ck 1 * Ereal t := by
      have hrawFun : (fun y => uδ (t, y)) = fun y =>
          phaseMollify φ δ (fun z => u t z) y := by
        funext y
        simpa [spacetimePhaseMollify] using hRawt y
      have hjetEq : iteratedFDeriv ℝ 1 (fun y => uδ (t, y)) x =
          iteratedFDeriv ℝ 1 (fun y => phaseMollify φ δ (fun z => u t z) y) x := by
        rw [hrawFun]
      rw [hjetEq]
      have hpair := hSbound 1 t htS x hx
      have hleft : ‖iteratedFDeriv ℝ 1
          (fun y => phaseMollify φ δ (fun z => u t z) y) x‖ ≤
          ‖iteratedFDeriv ℝ 1 (fun y => phaseMollify φ δ (fun z => u t z) y) x‖ +
            ‖iteratedFDeriv ℝ 1 (fun y => (∫ z, u t z *
              GKEK.phaseLebesgueAdjointFor .forward U γ ε
                (fun y₀ => phaseMollifier φ δ (y - y₀)) z ∂volume) +
              phaseMollify φ δ (fun z => r (t, z)) y) x‖ :=
          le_add_of_nonneg_right (norm_nonneg _)
      have hEeq : Ereal t =
          (eLpNorm (fun x => u t x) 2 (volume.restrict K₁)).toReal +
            (eLpNorm (fun x => r (t, x)) 2 (volume.restrict K₁)).toReal := by
        exact ENNReal.toReal_add (by
          exact (hUmemK.eLpNorm_ne_top)) (by exact hRmemK.eLpNorm_ne_top)
      calc
        _ ≤ _ := hleft.trans hpair
        _ = Ck 1 * Ereal t := by
          rw [hEeq]
          simp only [Function.uncurry_apply_pair]
          ring
    have hgrad := localDeltaGradP_le_iteratedFDeriv (fun y => uδ (t, y))
      (huSmooth t) x
    dsimp [N, Ereal]
    calc
      _ ≤ Real.sqrt d * ‖iteratedFDeriv ℝ 1 (fun y => uδ (t, y)) x‖ := hgrad
      _ ≤ Real.sqrt d * (Ck 1 * Ereal t) :=
        mul_le_mul_of_nonneg_left hjetBound (Real.sqrt_nonneg _)
      _ = N t := by dsimp [N]; ring
  have hbound : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)), ∀ x ∈ K,
      ‖GKEK.gradP (fun z => uδ (t, z.2)) (0, x)‖ ≤ N t := by
    simpa only [restrict_Ioo_eq_restrict_Icc] using hboundOpen
  exact ⟨N, hN, hbound⟩

private theorem localDeltaForceComponentFormula {d : ℕ}
    (U : Pos d → ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (u : Phase d → ℝ) (q : Pos d)
    (i : Fin d) (huLoc : LocallyIntegrable u volume)
    (hforceLoc : LocallyIntegrable
      (fun y : Phase d => u y • gradient U y.q) volume) :
    ContDiff ℝ ∞ (fun p : Pos d =>
      forceCommutator U φ δ (fun z => u z.2) 0 (Phase.mk q p) i) ∧
      ∀ p : Pos d,
        forceCommutator U φ δ (fun z => u z.2) 0 (Phase.mk q p) i =
          phaseMollify φ δ u (Phase.mk q p) * gradient U q i -
            phaseMollify φ δ (fun y => u y * gradient U y.q i) (Phase.mk q p) := by
  let H : Phase d → ℝ := fun y => u y * gradient U y.q i
  let evi : Pos d →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hHloc : LocallyIntegrable H volume := by
    have hcomp := evi.locallyIntegrableOn_comp
      (hforceLoc.locallyIntegrableOn Set.univ)
    change LocallyIntegrableOn (fun y : Phase d => evi (u y • gradient U y.q))
      Set.univ volume at hcomp
    have heq : (fun y : Phase d => evi (u y • gradient U y.q)) = H := by
      funext y
      simp [evi, H, smul_eq_mul]
    rw [heq] at hcomp
    exact locallyIntegrableOn_univ.mp hcomp
  have hsource : ContDiff ℝ ∞ (phaseMollify φ δ u) :=
    lionsSliceMollifySmooth φ hφ δ u huLoc
  have hforceConv : ContDiff ℝ ∞ (phaseMollify φ δ H) :=
    lionsSliceMollifySmooth φ hφ δ H hHloc
  have hkernelSupport : tsupport (phaseMollifier φ δ) ⊆ Metric.closedBall 0 δ.1 := by
    let a : ℝ := δ.1⁻¹
    let c : ℝ := (δ.1⁻¹) ^ (2 * d)
    change tsupport (fun y : Phase d => c • φ (a • y)) ⊆ _
    have hcomp : Continuous (fun y : Phase d => a • y) := by fun_prop
    have hsupport : tsupport (fun y : Phase d => φ (a • y)) ⊆
        (fun y : Phase d => a • y) ⁻¹' tsupport φ :=
      tsupport_comp_subset_preimage φ hcomp
    intro x hx
    have hx' : a • x ∈ tsupport φ := hsupport
      (tsupport_smul_subset_right (fun _ : Phase d => c) (fun y => φ (a • y)) hx)
    have hnorm : ‖a • x‖ ≤ 1 := by
      have h := Metric.mem_closedBall.mp (hφ.2.2.2.1 hx')
      simpa only [dist_zero_right] using h
    have ha : 0 < a := by simp [a, δ.2]
    have hnorm' : a * ‖x‖ ≤ 1 := by
      simpa [norm_smul, abs_of_pos ha] using hnorm
    have hdelta : δ.1 * a = 1 := by
      dsimp [a]
      exact mul_inv_cancel₀ (ne_of_gt δ.2)
    rw [Metric.mem_closedBall, dist_zero_right]
    have hmul := mul_le_mul_of_nonneg_left hnorm' (le_of_lt δ.2)
    rw [← mul_assoc, hdelta, one_mul, mul_one] at hmul
    exact hmul
  have hfirst : ContDiff ℝ ∞ (fun p : Pos d =>
      phaseMollify φ δ u (Phase.mk q p) * gradient U q i) :=
    (hsource.comp (by
      change ContDiff ℝ ∞ (fun p : Pos d => Phase.mk q p)
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id))).mul contDiff_const
  have hintCoord (x : Phase d) :
      evi (∫ y, (u y * phaseMollifier φ δ (x-y)) • gradient U y.q ∂volume) =
        ∫ y, H y * phaseMollifier φ δ (x-y) ∂volume := by
    let kx : Phase d → ℝ := fun y => phaseMollifier φ δ (x-y)
    have hkCD : ContDiff ℝ ∞ (phaseMollifier φ δ) := by
      have hcomp : ContDiff ℝ ∞ (fun y : Phase d => φ ((δ.1⁻¹) • y)) :=
        hφ.1.1.comp (by fun_prop)
      change ContDiff ℝ ∞
        (((δ.1⁻¹) ^ (2 * d)) • (fun y : Phase d => φ ((δ.1⁻¹) • y)))
      exact ContDiff.const_smul ((δ.1⁻¹) ^ (2 * d)) hcomp
    have hkcont : Continuous kx :=
      hkCD.continuous.comp (by fun_prop : Continuous (fun y : Phase d => x-y))
    have hkcompact : HasCompactSupport kx := by
      apply (isCompact_closedBall x δ.1).of_isClosed_subset (isClosed_tsupport kx)
      intro y hy
      have hpre : tsupport (fun y : Phase d => phaseMollifier φ δ (x-y)) ⊆
          (fun y : Phase d => x-y) ⁻¹' tsupport (phaseMollifier φ δ) :=
        tsupport_comp_subset_preimage (phaseMollifier φ δ)
          (by fun_prop : Continuous (fun y : Phase d => x-y))
      have hy' := hpre hy
      have hnorm : ‖x-y‖ ≤ δ.1 := by
        have hball := hkernelSupport hy'
        simpa [Metric.mem_closedBall, dist_eq_norm] using hball
      rw [Metric.mem_closedBall, dist_comm]
      simpa [dist_eq_norm] using hnorm
    have hvecInt : Integrable (fun y : Phase d =>
        kx y • (u y • gradient U y.q)) volume :=
      hforceLoc.integrable_smul_left_of_hasCompactSupport hkcont hkcompact
    have hintegrand : (fun y : Phase d =>
        (u y * phaseMollifier φ δ (x-y)) • gradient U y.q) =
        fun y => kx y • (u y • gradient U y.q) := by
      funext y
      simp [kx, smul_smul, mul_comm]
    rw [hintegrand]
    calc
      evi (∫ y, kx y • (u y • gradient U y.q) ∂volume) =
          ∫ y, evi (kx y • (u y • gradient U y.q)) ∂volume :=
        (ContinuousLinearMap.integral_comp_comm evi hvecInt).symm
      _ = ∫ y, H y * phaseMollifier φ δ (x-y) ∂volume := by
        apply integral_congr_ae
        filter_upwards with y
        simp [evi, H, kx, smul_eq_mul, smul_smul, mul_comm]
        ring
  have hsecondEq : (fun p : Pos d =>
      evi (∫ y, (u y * phaseMollifier φ δ (Phase.mk q p-y)) •
        gradient U y.q ∂volume)) = fun p => phaseMollify φ δ H (Phase.mk q p) := by
    funext p
    rw [hintCoord]
    rfl
  have hsecond : ContDiff ℝ ∞ (fun p : Pos d =>
      evi (∫ y, (u y * phaseMollifier φ δ (Phase.mk q p-y)) •
        gradient U y.q ∂volume)) := by
    rw [hsecondEq]
    exact hforceConv.comp (by
      change ContDiff ℝ ∞ (fun p : Pos d => Phase.mk q p)
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id))
  have hcoordInt (p : Pos d) :
      (∫ y, (u y * phaseMollifier φ δ (Phase.mk q p-y)) •
          gradient U y.q ∂volume).ofLp i =
        evi (∫ y, (u y * phaseMollifier φ δ (Phase.mk q p-y)) •
          gradient U y.q ∂volume) := by
    simp [evi]
  have hforceEq : (fun p : Pos d =>
      forceCommutator U φ δ (fun z => u z.2) 0 (Phase.mk q p) i) =
      fun p => phaseMollify φ δ u (Phase.mk q p) * gradient U q i -
        evi (∫ y, (u y * phaseMollifier φ δ (Phase.mk q p-y)) •
          gradient U y.q ∂volume) := by
    funext p
    simp only [forceCommutator, WithLp.ofLp_sub, Pi.sub_apply]
    rw [show (∫ y, (u y *
        phaseMollifier φ δ (Phase.mk q p-y)) • gradient U y.q ∂volume).ofLp i =
      evi (∫ y, (u y * phaseMollifier φ δ (Phase.mk q p-y)) •
        gradient U y.q ∂volume) by simpa using hcoordInt p]
    simp [spacetimePhaseMollify, smul_eq_mul, Phase.q, Phase.mk]
  refine ⟨?_, ?_⟩
  · rw [hforceEq]
    exact hfirst.sub hsecond
  · intro p
    have h := congrFun hforceEq p
    calc
      _ = phaseMollify φ δ u (Phase.mk q p) * gradient U q i -
          evi (∫ y, (u y * phaseMollifier φ δ (Phase.mk q p-y)) •
            gradient U y.q ∂volume) := h
      _ = phaseMollify φ δ u (Phase.mk q p) * gradient U q i -
          phaseMollify φ δ (fun y => u y * gradient U y.q i) (Phase.mk q p) := by
        rw [congrFun hsecondEq p]

private theorem localDeltaForceComponentPartial {d : ℕ}
    (U : Pos d → ℝ) (a : Phase d → ℝ) (ha : ContDiff ℝ ∞ a)
    (H : Fin d → Phase d → ℝ) (hH : ∀ i, ContDiff ℝ ∞ (H i))
    (F : Phase d → Pos d)
    (hF : ∀ x i, F x i = a x * gradient U x.q i - H i x) :
    ∀ i x, GKEK.phaseMomentumPartial (fun y => F y i) i x =
      gradient U x.q i * GKEK.phaseMomentumPartial a i x -
        GKEK.phaseMomentumPartial (H i) i x := by
  intro i x
  have ha' : DifferentiableAt ℝ (fun p : Pos d => a (Phase.mk x.q p)) x.p :=
    (ha.comp (by
      change ContDiff ℝ ∞ (fun p : Pos d => Phase.mk x.q p)
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id))).differentiable
        (by norm_num) x.p
  have hH' : DifferentiableAt ℝ (fun p : Pos d => H i (Phase.mk x.q p)) x.p :=
    ((hH i).comp (by
      change ContDiff ℝ ∞ (fun p : Pos d => Phase.mk x.q p)
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id))).differentiable
        (by norm_num) x.p
  change fderiv ℝ (fun p : Pos d => F (Phase.mk x.q p) i) x.p
    (EuclideanSpace.single i 1) = _
  have hfun : (fun p : Pos d => F (Phase.mk x.q p) i) =
      fun p => a (Phase.mk x.q p) * gradient U x.q i - H i (Phase.mk x.q p) := by
    funext p
    exact hF (Phase.mk x.q p) i
  rw [hfun]
  change fderiv ℝ ((fun p : Pos d => a (Phase.mk x.q p) *
      gradient U x.q i) - fun p : Pos d => H i (Phase.mk x.q p)) x.p
      (EuclideanSpace.single i 1) = _
  rw [fderiv_sub (ha'.mul_const _) hH']
  rw [fderiv_mul_const ha' _]
  simp only [sub_apply, smul_apply, phaseMomentumPartial, smul_eq_mul]

private theorem localDeltaGibbsDensityMomentumPartial {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (q p : Pos d) (i : Fin d) :
    fderiv ℝ (fun p' : Pos d => GKEK.gibbsDensity U ε (Phase.mk q p')) p
      (EuclideanSpace.single i 1) =
      GKEK.gibbsDensity U ε (Phase.mk q p) * (-(ε⁻¹) * p i) := by
  let g : Pos d → ℝ := fun p => (-(ε⁻¹)) * (U q + ‖p‖ ^ 2 / 2)
  have hnormCD : ContDiff ℝ ∞ (fun p : Pos d => ‖p‖ ^ 2) := by
    have heq : (fun p : Pos d => ‖p‖ ^ 2) = fun p => inner ℝ p p := by
      funext p
      exact (real_inner_self_eq_norm_sq p).symm
    rw [heq]
    exact contDiff_inner.comp (contDiff_id.prodMk contDiff_id)
  have hnormDiff (p : Pos d) : DifferentiableAt ℝ (fun p : Pos d => ‖p‖ ^ 2) p :=
    (hnormCD.differentiable (by norm_num)) p
  have hhalf (p e : Pos d) :
      fderiv ℝ (fun p : Pos d => ‖p‖ ^ 2 / 2) p e = inner ℝ p e := by
    have hnormDer : fderiv ℝ (fun p : Pos d => ‖p‖ ^ 2) p e = 2 * inner ℝ p e := by
      rw [fderiv_norm_sq (F := Pos d)]
      simp [innerSL]
    have heq : (fun x : Pos d => ‖x‖ ^ 2 / 2) = fun x => ‖x‖ ^ 2 * (2⁻¹ : ℝ) := by
      funext x
      ring
    rw [heq, fderiv_mul_const (hnormDiff p), smul_apply, hnormDer]
    ring
  have hinsideDiff (p : Pos d) :
      DifferentiableAt ℝ (fun p : Pos d => U q + ‖p‖ ^ 2 / 2) p := by
    have hn : DifferentiableAt ℝ (fun p : Pos d => ‖p‖ ^ 2) p := hnormDiff p
    fun_prop
  have hinsideDer (p e : Pos d) :
      fderiv ℝ (fun x : Pos d => U q + ‖x‖ ^ 2 / 2) p e = inner ℝ p e := by
    rw [fderiv_const_add]
    exact hhalf p e
  have hgdiff (p : Pos d) : DifferentiableAt ℝ g p := by
    dsimp [g]
    exact (hinsideDiff p).const_mul _
  have hgd (p : Pos d) (e : Pos d) : fderiv ℝ g p e = -(ε⁻¹) * inner ℝ p e := by
    dsimp [g]
    rw [fderiv_const_mul (hinsideDiff p), smul_apply, hinsideDer]
    ring
  have hcomp := fderiv_comp p (Real.differentiable_exp.differentiableAt) (hgdiff p)
  have hexp (e : Pos d) :
      fderiv ℝ (Real.exp ∘ g) p e = Real.exp (g p) * (-(ε⁻¹) * inner ℝ p e) := by
    rw [hcomp]
    simp only [ContinuousLinearMap.comp_apply, hgd p e, fderiv_eq_smul_deriv]
    simp [Real.deriv_exp, smul_eq_mul]
    ring
  have hfun : (fun p' : Pos d => GKEK.gibbsDensity U ε (Phase.mk q p')) = Real.exp ∘ g := by
    funext p'
    change Real.exp (-GKEK.ham U (Phase.mk q p') / ε) = Real.exp (g p')
    congr 1
    dsimp [g]
    simp only [GKEK.ham, Phase.mk, Phase.q, Phase.p, WithLp.ofLp_toLp]
    ring
  rw [hfun, hexp]
  have he : inner ℝ p (EuclideanSpace.single i 1) = p i := by
    rw [EuclideanSpace.inner_single_right]
    simp
  have hrho : GKEK.gibbsDensity U ε (Phase.mk q p) = Real.exp (g p) := congrFun hfun p
  rw [he, hrho]

private theorem localDeltaWeightedTestMomentumPartial {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (g : Phase d → ℝ) (hg : ContDiff ℝ ∞ g)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (χ : Phase d → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (i : Fin d) (x : Phase d) :
    GKEK.phaseMomentumPartial
        (fun y => χ y * deriv β (g y) * GKEK.gibbsDensity U ε y) i x =
      (deriv β (g x) * GKEK.gibbsDensity U ε x) *
          GKEK.phaseMomentumPartial χ i x +
        (χ x * GKEK.gibbsDensity U ε x * deriv (deriv β) (g x)) *
          GKEK.phaseMomentumPartial g i x +
        (χ x * deriv β (g x)) *
          (GKEK.gibbsDensity U ε x * (-(ε⁻¹) * x.p i)) := by
  let a : Pos d → ℝ := fun p => χ (Phase.mk x.q p)
  let b : Pos d → ℝ := fun p => deriv β (g (Phase.mk x.q p))
  let c : Pos d → ℝ := fun p => GKEK.gibbsDensity U ε (Phase.mk x.q p)
  let e : Pos d := EuclideanSpace.single i 1
  have hphase : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk x.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (x.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have ha : ContDiff ℝ 1 a := by
    dsimp [a]
    exact (hχ.of_le (by norm_num)).comp (hphase.of_le (by norm_num))
  have hb : ContDiff ℝ 1 b := by
    dsimp [b]
    exact hβ.deriv'.comp ((hg.comp hphase).of_le (by norm_num))
  have hc : ContDiff ℝ 1 c := by
    have hnorm : ContDiff ℝ ∞ (fun p : Pos d => ‖p‖ ^ 2) := by
      have heq : (fun p : Pos d => ‖p‖ ^ 2) = fun p => inner ℝ p p := by
        funext p
        exact (real_inner_self_eq_norm_sq p).symm
      rw [heq]
      exact contDiff_inner.comp (contDiff_id.prodMk contDiff_id)
    have hkin := hnorm.div_const 2
    have hham : ContDiff ℝ ∞ (fun p : Pos d => U x.q + ‖p‖ ^ 2 / 2) :=
      contDiff_const.add hkin
    change ContDiff ℝ 1 (fun p => Real.exp (-(U x.q + ‖p‖ ^ 2 / 2) / ε))
    exact (Real.contDiff_exp.comp (hham.neg.div_const ε)).of_le (by norm_num)
  have haDiff : DifferentiableAt ℝ a x.p :=
    (ha.contDiffAt (x := x.p)).differentiableAt (by norm_num)
  have hbDiff : DifferentiableAt ℝ b x.p :=
    (hb.contDiffAt (x := x.p)).differentiableAt (by norm_num)
  have hcDiff : DifferentiableAt ℝ c x.p :=
    (hc.contDiffAt (x := x.p)).differentiableAt (by norm_num)
  have hβ' : ContDiff ℝ 1 (deriv β) := hβ.deriv'
  have hβcomp : fderiv ℝ b x.p e = deriv (deriv β) (g x) *
      fderiv ℝ (fun p => g (Phase.mk x.q p)) x.p e := by
    have hgDiff : DifferentiableAt ℝ (fun p => g (Phase.mk x.q p)) x.p :=
      (((hg.comp hphase).differentiable (by norm_num)) x.p)
    have houter : DifferentiableAt ℝ (deriv β) (g x) :=
      (hβ'.differentiable (by norm_num)) _
    have hcomp := fderiv_comp x.p houter hgDiff
    change fderiv ℝ (deriv β ∘ fun p => g (Phase.mk x.q p)) x.p e = _
    rw [hcomp]
    simp only [ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv]
    have hx : Phase.mk x.q x.p = x := by
      change WithLp.toLp 2 (WithLp.ofLp x) = x
      exact WithLp.toLp_ofLp 2 x
    rw [hx]
    simp only [smul_eq_mul]
    ring
  have hρpartial : fderiv ℝ c x.p e =
      GKEK.gibbsDensity U ε x * (-(ε⁻¹) * x.p i) := by
    change fderiv ℝ (fun p => GKEK.gibbsDensity U ε (Phase.mk x.q p)) x.p e = _
    rw [localDeltaGibbsDensityMomentumPartial]
    rfl
  change fderiv ℝ ((a * b) * c) x.p e = _
  rw [fderiv_mul (haDiff.mul hbDiff) hcDiff, fderiv_mul haDiff hbDiff]
  change ((a * b) x.p * fderiv ℝ c x.p e +
      c x.p * (a x.p * fderiv ℝ b x.p e + b x.p * fderiv ℝ a x.p e)) = _
  have hχpartial : fderiv ℝ a x.p e = GKEK.phaseMomentumPartial χ i x := rfl
  have hgpartial : fderiv ℝ (fun p => g (Phase.mk x.q p)) x.p e =
      GKEK.phaseMomentumPartial g i x := rfl
  rw [hβcomp, hρpartial, hχpartial, hgpartial]
  have hx : Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp 2 x
  simp [a, b, c, hx]
  ring

private theorem localDeltaPhaseMomentumPartialFDeriv {d : ℕ}
    (g : Phase d → ℝ) (hg : ContDiff ℝ ∞ g) (i : Fin d) (x : Phase d) :
    GKEK.phaseMomentumPartial g i x =
      fderiv ℝ g x (Phase.mk 0 (EuclideanSpace.single i 1)) := by
  have hslice : ∀ q : Pos d, ContDiff ℝ 1 (fun p : Pos d => g (Phase.mk q p)) := by
    intro q
    have hmap : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk q p) := by
      change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (q, p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
    exact (hg.comp hmap).of_le (by norm_num)
  have hline := localDeltaMomentumPartialLineDeriv g hslice i x
  rw [← hline.lineDeriv]
  exact (hg.differentiable (by norm_num) x).lineDeriv_eq_fderiv

private theorem localDeltaPhaseMomentumPartialContDiff {d : ℕ}
    (g : Phase d → ℝ) (hg : ContDiff ℝ ∞ g) (i : Fin d) :
    ContDiff ℝ ∞ (GKEK.phaseMomentumPartial g i) := by
  let v : Phase d := Phase.mk 0 (EuclideanSpace.single i 1)
  have hF : ContDiff ℝ ∞
      (fun y : Phase d × Phase d => fderiv ℝ g y.1 y.2) :=
    hg.contDiff_fderiv_apply (m := ∞) (by norm_num)
  have hmap : ContDiff ℝ ∞ (fun x : Phase d => (x, v)) := contDiff_id.prodMk contDiff_const
  have hright : ContDiff ℝ ∞ (fun x : Phase d => fderiv ℝ g x v) := by
    simpa [Function.comp_def] using hF.comp hmap
  have heq : GKEK.phaseMomentumPartial g i = fun x => fderiv ℝ g x v := by
    funext x
    exact localDeltaPhaseMomentumPartialFDeriv g hg i x
  rw [heq]
  exact hright

set_option linter.style.haveILetI false in
private theorem localDeltaContinuousLocallyMemLp {d : ℕ}
    (w : Phase d → ℝ) (hw : Continuous w) :
    GKEK.LocallyMemLpOn volume Set.univ w := by
  intro K hK _
  letI localDeltaContinuousFiniteMeasure : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hw.continuousOn
  apply MemLp.of_bound (hw.aestronglyMeasurable.restrict) C
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  exact hC x hx

private theorem localDeltaWeightedTestPartialContinuous {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U)
    (g : Phase d → ℝ) (hg : ContDiff ℝ ∞ g)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (χ : Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ) (i : Fin d) :
    Continuous (fun x : Phase d => GKEK.phaseMomentumPartial
      (fun y => χ y * deriv β (g y) * GKEK.gibbsDensity U ε y) i x) := by
  have hχpartial := localDeltaPhaseMomentumPartialContDiff χ hχ.1 i
  have hgpartial := localDeltaPhaseMomentumPartialContDiff g hg i
  have hρ : Continuous (GKEK.gibbsDensity U ε) :=
    localDeltaGibbsDensityContinuous U ε hLip
  have hβ' : ContDiff ℝ 1 (deriv β) := hβ.deriv'
  have hβ'' : Continuous (deriv (deriv β)) := hβ'.continuous_deriv (by norm_num)
  have hβg : Continuous (fun x : Phase d => deriv β (g x)) :=
    hβ'.continuous.comp hg.continuous
  have hβ''g : Continuous (fun x : Phase d => deriv (deriv β) (g x)) :=
    hβ''.comp hg.continuous
  have hχcont : Continuous χ := hχ.1.continuous
  have hp : Continuous (fun x : Phase d => x.p i) := by
    exact (continuous_apply i).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)) |>.comp
        (WithLp.continuous_snd 2 (Pos d) (Pos d))
  have hterm₁ : Continuous (fun x : Phase d =>
      (deriv β (g x) * GKEK.gibbsDensity U ε x) *
          GKEK.phaseMomentumPartial χ i x) :=
    (hβg.mul hρ).mul hχpartial.continuous
  have hterm₂ : Continuous (fun x : Phase d =>
        (χ x * GKEK.gibbsDensity U ε x * deriv (deriv β) (g x)) *
          GKEK.phaseMomentumPartial g i x) :=
    ((hχcont.mul hρ).mul hβ''g).mul hgpartial.continuous
  have hterm₃ : Continuous (fun x : Phase d =>
        (χ x * deriv β (g x)) *
          (GKEK.gibbsDensity U ε x * (-(ε⁻¹) * x.p i))) :=
    (hχcont.mul hβg).mul (hρ.mul (continuous_const.mul hp))
  have hrhs : Continuous (fun x : Phase d =>
      (deriv β (g x) * GKEK.gibbsDensity U ε x) *
          GKEK.phaseMomentumPartial χ i x +
        (χ x * GKEK.gibbsDensity U ε x * deriv (deriv β) (g x)) *
          GKEK.phaseMomentumPartial g i x +
        (χ x * deriv β (g x)) *
          (GKEK.gibbsDensity U ε x * (-(ε⁻¹) * x.p i))) := hterm₁.add hterm₂ |>.add hterm₃
  have heq : (fun x : Phase d => GKEK.phaseMomentumPartial
      (fun y => χ y * deriv β (g y) * GKEK.gibbsDensity U ε y) i x) = fun x =>
      (deriv β (g x) * GKEK.gibbsDensity U ε x) *
          GKEK.phaseMomentumPartial χ i x +
        (χ x * GKEK.gibbsDensity U ε x * deriv (deriv β) (g x)) *
          GKEK.phaseMomentumPartial g i x +
        (χ x * deriv β (g x)) *
          (GKEK.gibbsDensity U ε x * (-(ε⁻¹) * x.p i)) := by
    funext x
    exact localDeltaWeightedTestMomentumPartial U ε g hg β hβ χ hχ.1 i x
  rw [heq]
  exact hrhs

private theorem localDeltaWeightedTestPartialCompactSupport {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (g : Phase d → ℝ) (hg : ContDiff ℝ ∞ g)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (χ : Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ) (i : Fin d) :
    HasCompactSupport (fun x : Phase d => χ x * deriv β (g x) *
      GKEK.gibbsDensity U ε x) ∧
    HasCompactSupport (fun x : Phase d => GKEK.phaseMomentumPartial
      (fun y => χ y * deriv β (g y) * GKEK.gibbsDensity U ε y) i x) := by
  have hpartialχ : HasCompactSupport (GKEK.phaseMomentumPartial χ i) := by
    let v : Phase d := Phase.mk 0 (EuclideanSpace.single i 1)
    have heq : GKEK.phaseMomentumPartial χ i = fun x => fderiv ℝ χ x v := by
      funext x
      exact localDeltaPhaseMomentumPartialFDeriv χ hχ.1 i x
    rw [heq]
    exact hχ.2.fderiv_apply ℝ v
  let b₁ : Phase d → ℝ := fun x => deriv β (g x) * GKEK.gibbsDensity U ε x
  let b₂ : Phase d → ℝ := fun x => χ x *
    (GKEK.gibbsDensity U ε x * deriv (deriv β) (g x))
  let b₃ : Phase d → ℝ := fun x => χ x * (deriv β (g x) *
    (GKEK.gibbsDensity U ε x * (-(ε⁻¹) * x.p i)))
  have hχsupp : HasCompactSupport χ := hχ.2
  have hterm₁ : HasCompactSupport (fun x => b₁ x * GKEK.phaseMomentumPartial χ i x) :=
    hpartialχ.mul_left
  have hterm₂ : HasCompactSupport b₂ := hχsupp.mul_right
  have hterm₃ : HasCompactSupport b₃ := hχsupp.mul_right
  have hsum : HasCompactSupport (fun x =>
      b₁ x * GKEK.phaseMomentumPartial χ i x + b₂ x * GKEK.phaseMomentumPartial g i x + b₃ x) := by
    exact (hterm₁.add (hterm₂.mul_right)).add hterm₃
  have hAcompact : HasCompactSupport (fun x => χ x *
      (deriv β (g x) * GKEK.gibbsDensity U ε x)) := hχsupp.mul_right
  have hAcompact' : HasCompactSupport (fun x => χ x * deriv β (g x) *
      GKEK.gibbsDensity U ε x) := by
    simpa [mul_assoc] using hAcompact
  refine ⟨hAcompact', ?_⟩
  have heq : (fun x : Phase d => GKEK.phaseMomentumPartial
      (fun y => χ y * deriv β (g y) * GKEK.gibbsDensity U ε y) i x) = fun x =>
      b₁ x * GKEK.phaseMomentumPartial χ i x +
        b₂ x * GKEK.phaseMomentumPartial g i x + b₃ x := by
    funext x
    rw [localDeltaWeightedTestMomentumPartial U ε g hg β hβ χ hχ.1 i x]
    simp [b₁, b₂, b₃, mul_assoc]
  rw [heq]
  exact hsum

private theorem localDeltaForceDivergenceLocallyIntegrable {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (u : Phase d → ℝ) (huLoc : LocallyIntegrable u volume)
    (hforceLoc : LocallyIntegrable
      (fun y : Phase d => u y • gradient U y.q) volume) :
    LocallyIntegrable
      (fun x : Phase d => momentumDivergence
        (fun z => forceCommutator U φ δ (fun z₀ => u z₀.2) z.1 z.2) (0, x)) volume := by
  let v : Phase d → ℝ := phaseMollify φ δ u
  let H : Fin d → Phase d → ℝ := fun i y =>
    phaseMollify φ δ (fun z => u z * gradient U z.q i) y
  let F : Phase d → Pos d := fun x =>
    forceCommutator U φ δ (fun z => u z.2) 0 x
  have hv : ContDiff ℝ ∞ v := lionsSliceMollifySmooth φ hφ δ u huLoc
  have hH : ∀ i, ContDiff ℝ ∞ (H i) := by
    intro i
    let proj : Pos d →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have hcomp := proj.locallyIntegrableOn_comp
      (hforceLoc.locallyIntegrableOn Set.univ)
    change LocallyIntegrableOn
      (fun y : Phase d => proj (u y • gradient U y.q)) Set.univ volume at hcomp
    have heq : (fun y : Phase d => proj (u y • gradient U y.q)) =
        fun y => u y * gradient U y.q i := by
      funext y
      simp [proj, smul_eq_mul]
    rw [heq] at hcomp
    have hloc : LocallyIntegrable (fun y => u y * gradient U y.q i) volume :=
      locallyIntegrableOn_univ.mp hcomp
    exact lionsSliceMollifySmooth φ hφ δ _ hloc
  have hformula : ∀ x i, F x i = v x * gradient U x.q i - H i x := by
    intro x i
    have h := localDeltaForceComponentFormula U φ hφ δ u x.q i huLoc hforceLoc
    have hx : Phase.mk x.q x.p = x := by
      change WithLp.toLp 2 (WithLp.ofLp x) = x
      exact WithLp.toLp_ofLp 2 x
    have h' := h.2 x.p
    rw [hx] at h'
    simpa [F, v, H] using h'
  have hpartial : ∀ i, LocallyIntegrable
      (fun x => GKEK.phaseMomentumPartial (fun y => F y i) i x) volume := by
    intro i
    let w : Phase d → ℝ := GKEK.phaseMomentumPartial v i
    have hw : GKEK.LocallyMemLpOn volume Set.univ w :=
      localDeltaContinuousLocallyMemLp w
        (localDeltaPhaseMomentumPartialContDiff v hv i).continuous
    have hprod := localDeltaForceDensityLocallyIntegrable U hLip w hw
    let proj : Pos d →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have hcomp := proj.locallyIntegrableOn_comp (hprod.locallyIntegrableOn Set.univ)
    change LocallyIntegrableOn
      (fun y : Phase d => proj (w y • gradient U y.q)) Set.univ volume at hcomp
    have heq : (fun y : Phase d => proj (w y • gradient U y.q)) =
        fun y => w y * gradient U y.q i := by
      funext y
      simp [proj, smul_eq_mul]
    rw [heq] at hcomp
    have hfirst : LocallyIntegrable (fun y => w y * gradient U y.q i) volume :=
      locallyIntegrableOn_univ.mp hcomp
    have hsecond : LocallyIntegrable
        (GKEK.phaseMomentumPartial (H i) i) volume :=
      (localDeltaPhaseMomentumPartialContDiff (H i) (hH i) i).continuous.locallyIntegrable
    have hpartialEq : (fun y => GKEK.phaseMomentumPartial (fun z => F z i) i y) =
        fun y => gradient U y.q i * w y - GKEK.phaseMomentumPartial (H i) i y := by
      funext y
      exact localDeltaForceComponentPartial U v hv H hH F hformula i y
    rw [hpartialEq]
    have hfirst' : LocallyIntegrable (fun y => gradient U y.q i * w y) volume := by
      simpa [mul_comm] using hfirst
    exact hfirst'.sub hsecond
  have hsum : ∀ s : Finset (Fin d), LocallyIntegrable
      (fun x => ∑ i ∈ s, GKEK.phaseMomentumPartial (fun y => F y i) i x) volume := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simpa using (continuous_const.locallyIntegrable :
          LocallyIntegrable (fun _ : Phase d => (0 : ℝ)) volume)
    | @insert i s hi ih =>
        convert (hpartial i).add ih using 1
        · ext x
          simp [Finset.sum_insert, hi]
  have hdiv : (fun x : Phase d => momentumDivergence
      (fun z => forceCommutator U φ δ (fun z₀ => u z₀.2) z.1 z.2) (0, x)) =
      fun x => ∑ i ∈ (Finset.univ : Finset (Fin d)),
        GKEK.phaseMomentumPartial (fun y => F y i) i x := by
    funext x
    simp [momentumDivergence, F]
  rw [hdiv]
  exact hsum Finset.univ

private theorem localDeltaForceWeightedIbpFromLocallyIntegrable {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (u : Phase d → ℝ) (huLoc : LocallyIntegrable u volume)
    (hforceLoc : LocallyIntegrable (fun y : Phase d => u y • gradient U y.q) volume)
    (hFSlice : ∀ q i, ContDiff ℝ 1
      (fun p : Pos d => forceCommutator U φ δ (fun z => u z.2) 0 (Phase.mk q p) i))
    (g : Phase d → ℝ) (hg : ContDiff ℝ ∞ g)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (χ : Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ) :
    (∫ x, χ x * deriv β (g x) * momentumDivergence
        (fun z => forceCommutator U φ δ (fun z0 => u z0.2) z.1 z.2) (0, x)
        ∂GKEK.gibbs U ε) =
      -∫ x, inner ℝ (forceCommutator U φ δ (fun z => u z.2) 0 x)
        (GKEK.gradP (fun z => χ z.2 * deriv β (g z.2) *
          GKEK.gibbsDensity U ε z.2) (0, x)) ∂volume := by
  let a : Phase d → ℝ := fun x => χ x *
    (deriv β (g x) * GKEK.gibbsDensity U ε x)
  let F : Phase d → Pos d := fun x => forceCommutator U φ δ (fun z => u z.2) 0 x
  let v : Phase d → ℝ := phaseMollify φ δ u
  let H : Fin d → Phase d → ℝ := fun i y => phaseMollify φ δ
    (fun z => u z * gradient U z.q i) y
  have hv : ContDiff ℝ ∞ v := lionsSliceMollifySmooth φ hφ δ u huLoc
  have hH : ∀ i, ContDiff ℝ ∞ (H i) := by
    intro i
    let hevi : Pos d →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have hcomp := hevi.locallyIntegrableOn_comp
      (hforceLoc.locallyIntegrableOn Set.univ)
    change LocallyIntegrableOn (fun y : Phase d =>
      hevi (u y • gradient U y.q)) Set.univ volume at hcomp
    have heq : (fun y : Phase d => hevi (u y • gradient U y.q)) =
        fun y => u y * gradient U y.q i := by
      funext y
      simp [hevi, smul_eq_mul]
    rw [heq] at hcomp
    have hloc : LocallyIntegrable (fun y => u y * gradient U y.q i) volume :=
      locallyIntegrableOn_univ.mp hcomp
    exact lionsSliceMollifySmooth φ hφ δ _ hloc
  have hFformula : ∀ x i, F x i = v x * gradient U x.q i - H i x := by
    intro x i
    have h := localDeltaForceComponentFormula U φ hφ δ u x.q i huLoc hforceLoc
    have hx : Phase.mk x.q x.p = x := by
      change WithLp.toLp 2 (WithLp.ofLp x) = x
      exact WithLp.toLp_ofLp 2 x
    have h' := h.2 x.p
    rw [hx] at h'
    simpa [F, v, H] using h'
  have haCont : Continuous a := by
    have hρ := localDeltaGibbsDensityContinuous U ε hLip
    have hβ' : ContDiff ℝ 1 (deriv β) := hβ.deriv'
    have hβg : Continuous (fun x : Phase d => deriv β (g x)) :=
      hβ'.continuous.comp hg.continuous
    change Continuous (fun x => χ x * (deriv β (g x) * GKEK.gibbsDensity U ε x))
    exact hχ.1.continuous.mul (hβg.mul hρ)
  have haEq : a = fun x => χ x * deriv β (g x) * GKEK.gibbsDensity U ε x := by
    funext x
    dsimp [a]
    ring
  have haPartialCont (i : Fin d) : Continuous (GKEK.phaseMomentumPartial a i) := by
    rw [haEq]
    exact localDeltaWeightedTestPartialContinuous U ε hLip g hg β hβ χ hχ i
  have hAcompact : HasCompactSupport a := by
    exact hχ.2.mul_right
  have hApartialCompact (i : Fin d) :
      HasCompactSupport (GKEK.phaseMomentumPartial a i) := by
    rw [haEq]
    exact (localDeltaWeightedTestPartialCompactSupport U ε g hg β hβ χ hχ i).2
  have hFiLoc : ∀ i, LocallyIntegrable (fun y => F y i) volume := by
    intro i
    have hprod := localDeltaForceDensityLocallyIntegrable U hLip v
      (localDeltaContinuousLocallyMemLp v hv.continuous)
    let hevi : Pos d →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have hfirst := hevi.locallyIntegrableOn_comp (hprod.locallyIntegrableOn Set.univ)
    change LocallyIntegrableOn (fun y : Phase d => hevi (v y • gradient U y.q))
      Set.univ volume at hfirst
    have hfirstEq : (fun y : Phase d => hevi (v y • gradient U y.q)) =
        fun y => v y * gradient U y.q i := by
      funext y
      simp [hevi, smul_eq_mul]
    rw [hfirstEq] at hfirst
    have hfirstLoc : LocallyIntegrable (fun y => v y * gradient U y.q i) volume :=
      locallyIntegrableOn_univ.mp hfirst
    have hsecondLoc : LocallyIntegrable (H i) volume := hH i |>.continuous.locallyIntegrable
    have heq : (fun y => F y i) = fun y => v y * gradient U y.q i - H i y := by
      funext y
      exact hFformula y i
    rw [heq]
    exact hfirstLoc.sub hsecondLoc
  have hPartialFLoc : ∀ i, LocallyIntegrable
      (fun y => GKEK.phaseMomentumPartial (fun z => F z i) i y) volume := by
    intro i
    let w : Phase d → ℝ := GKEK.phaseMomentumPartial v i
    have hwMem := localDeltaContinuousLocallyMemLp w
      (localDeltaPhaseMomentumPartialContDiff v hv i).continuous
    have hprod := localDeltaForceDensityLocallyIntegrable U hLip w hwMem
    let hevi : Pos d →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have hfirst := hevi.locallyIntegrableOn_comp (hprod.locallyIntegrableOn Set.univ)
    change LocallyIntegrableOn (fun y : Phase d => hevi (w y • gradient U y.q))
      Set.univ volume at hfirst
    have hfirstEq : (fun y : Phase d => hevi (w y • gradient U y.q)) =
        fun y => w y * gradient U y.q i := by
      funext y
      simp [hevi, smul_eq_mul]
    rw [hfirstEq] at hfirst
    have hfirstLoc : LocallyIntegrable (fun y => w y * gradient U y.q i) volume :=
      locallyIntegrableOn_univ.mp hfirst
    have hpartialH : LocallyIntegrable (GKEK.phaseMomentumPartial (H i) i) volume :=
      (localDeltaPhaseMomentumPartialContDiff (H i) (hH i) i).continuous.locallyIntegrable
    have hpartialEq : (fun y => GKEK.phaseMomentumPartial (fun z => F z i) i y) =
        fun y => gradient U y.q i * w y - GKEK.phaseMomentumPartial (H i) i y := by
      funext y
      exact localDeltaForceComponentPartial U v hv H hH F hFformula i y
    rw [hpartialEq]
    have hfirstLoc' : LocallyIntegrable (fun y => gradient U y.q i * w y) volume := by
      simpa [mul_comm] using hfirstLoc
    exact hfirstLoc'.sub hpartialH
  have hFDerivA (i : Fin d) : Integrable (fun x => a x *
      GKEK.phaseMomentumPartial (fun y => F y i) i x) volume := by
    simpa [smul_eq_mul] using
      (hPartialFLoc i).integrable_smul_left_of_hasCompactSupport haCont (hAcompact)
  have hADerivF (i : Fin d) : Integrable (fun x =>
      GKEK.phaseMomentumPartial a i x * F x i) volume := by
    simpa [F, smul_eq_mul] using
      (hFiLoc i).integrable_smul_left_of_hasCompactSupport (haPartialCont i)
        (hApartialCompact i)
  have hAF (i : Fin d) : Integrable (fun x => a x * F x i) volume := by
    simpa [F, smul_eq_mul] using
      (hFiLoc i).integrable_smul_left_of_hasCompactSupport haCont hAcompact
  have hψ : ∀ x, a x = χ x * deriv β (g x) * GKEK.gibbsDensity U ε x := by
    intro x
    dsimp [a]
    ring
  have hforce := localDeltaWeightedForceIbp U ε hLip a
    (fun q => by
      have h := localDeltaWeightedTestMomentumContDiff U ε g hg β hβ χ hχ q
      simpa [a, mul_assoc] using h)
    F hFSlice
    hFDerivA hADerivF hAF (fun x => χ x * deriv β (g x)) hψ
  have hForceTime : (fun z : ℝ × Phase d =>
      forceCommutator U φ δ (fun z => u z.2) z.1 z.2) = fun z => F z.2 := by
    funext z
    simp [F, forceCommutator, spacetimePhaseMollify]
  have hTestTime : (fun z : ℝ × Phase d => a z.2) = fun z =>
      χ z.2 * deriv β (g z.2) * GKEK.gibbsDensity U ε z.2 := by
    funext z
    rw [hψ]
  rw [hForceTime]
  calc
    _ = -∫ x, inner ℝ (F x) (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume := by
      exact hforce
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      rw [hTestTime]

set_option linter.style.haveILetI false in
/-- The localized chain identity for the localized identity for smooth phase slices. -/
theorem lionsLocalDelta {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (u : ℝ → Phase d → ℝ)
    (r : ℝ × Phase d → ℝ) (f : Phase d → ℝ)
    (hf : MemLp f 2 (GKEK.gibbs U ε))
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hweak : GKEK.LionsWeakFormR U γ ε T f r u)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (hβ0 : β 0 = 0) (hβ'0 : deriv β 0 = 0)
    (hβ'' : ∀ r, 0 ≤ deriv (deriv β) r ∧ deriv (deriv β) r ≤ 1)
    (χ : Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ) :
    ∃ uδ : ℝ × Phase d → ℝ,
      (∀ᵐ z ∂(volume.restrict (Ioo 0 T ×ˢ Set.univ)),
        uδ z = spacetimePhaseMollify φ δ (Function.uncurry u) z.1 z.2) ∧
      (∀ t, ContDiff ℝ ∞ (fun x : Phase d => uδ (t, x))) ∧
      (∀ x, uδ (0, x) = phaseMollify φ δ f x) ∧
      ∀ t ∈ Icc 0 T,
        let fδ := phaseMollify φ δ f
        let rδ := fun s x => spacetimePhaseMollify φ δ r s x
        let Cδ := fun s x => commutator (Function.uncurry u) .forward γ φ δ s x
        let Fδ := fun s x => forceCommutator U φ δ (Function.uncurry u) s x
        (∫ x, χ x * β (uδ (t, x)) ∂GKEK.gibbs U ε) +
            γ * ε * (∫ s in Icc 0 t,
              ∫ x, χ x * deriv (deriv β) (uδ (s, x)) *
                ‖GKEK.gradP uδ (s, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume) =
          (∫ x, χ x * β (fδ x) ∂GKEK.gibbs U ε) +
            (∫ s in Icc 0 t,
              ∫ x, β (uδ (s, x)) *
                GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
                  ∂GKEK.gibbs U ε ∂volume) +
            (∫ s in Icc 0 t,
              ∫ x, χ x * deriv β (uδ (s, x)) * (rδ s x - Cδ s x)
                ∂GKEK.gibbs U ε ∂volume) -
            (∫ s in Icc 0 t,
              ∫ x, inner ℝ (Fδ s x)
                (GKEK.gradP
                  (fun z => χ z.2 * deriv β (uδ z) *
                    GKEK.gibbsDensity U ε z.2) (s, x))
                ∂volume ∂volume) := by
  obtain ⟨uδ, Dδ, huMeas, hDMeas, huAE, huSmooth, hGoodTime,
      hFormula, hInitial, hTrace⟩ :=
    lionsMollifiedEquationGoodTimeDataPart hd U γ ε T hγ hε hT hLip hU0 hConf
      u r f hf hr hgraph hweak φ hφ δ
  have hgraphOriginal := hgraph
  obtain ⟨G, huMem, hGmem, hGweak⟩ := hgraph
  have hwLocal := lionsLocallyIntegrableOn_of_gibbsMemLp U ε T hε hLip
    (Function.uncurry u) huMem
  have hrLocal := lionsLocallyIntegrableOn_of_gibbsMemLp U ε T hε hLip r hr
  have hRawSlices := lionsAe_eq_phaseMollify_slices (Ioo 0 T) isOpen_Ioo φ hφ δ
    (Function.uncurry u) uδ hwLocal (fun t => (huSmooth t).continuous) huAE
  have hSpatialCore := lionsAe_phaseMollify_spatialEquation U γ ε hγ hε hLip φ hφ δ
    (Ioo 0 T) isOpen_Ioo (Function.uncurry u) hwLocal
  have hEquation : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ x,
      Dδ (t, x) = GKEK.generator U γ ε uδ (t, x) +
        spacetimePhaseMollify φ δ r t x -
        commutator (Function.uncurry u) .forward γ φ δ t x +
        momentumDivergence (fun y => forceCommutator U φ δ
          (Function.uncurry u) y.1 y.2) (t, x) := by
    filter_upwards [hFormula, hSpatialCore, hRawSlices] with t hD hSpatial hRaw
    intro x
    have hGen :
        GKEK.generator U γ ε
          (fun z => phaseMollify φ δ (fun y => u t y) z.2) (0, x) =
        GKEK.generator U γ ε uδ (t, x) := by
      calc
        _ = GKEK.generator U γ ε (fun z => uδ (t, z.2)) (0, x) := by
          congr 1
          funext z
          exact (hRaw z.2).symm
        _ = _ := by simp [GKEK.generator, GKEK.gradQ, GKEK.gradP, GKEK.lapP]
    calc
      Dδ (t, x) =
          (∫ y, u t y * GKEK.phaseLebesgueAdjointFor .forward U γ ε
            (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume) +
            spacetimePhaseMollify φ δ r t x := hD x
      _ = (GKEK.generator U γ ε uδ (t, x) -
          commutator (Function.uncurry u) .forward γ φ δ t x +
          momentumDivergence (fun y => forceCommutator U φ δ
            (Function.uncurry u) y.1 y.2) (t, x)) +
            spacetimePhaseMollify φ δ r t x := by
        have hSpatial' :
            (∫ y, u t y * GKEK.phaseLebesgueAdjointFor .forward U γ ε
              (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume) =
              GKEK.generator U γ ε
                (fun z => phaseMollify φ δ (fun y => u t y) z.2) (0, x) -
                commutator (Function.uncurry u) .forward γ φ δ t x +
                momentumDivergence (fun y => forceCommutator U φ δ
                  (Function.uncurry u) y.1 y.2) (t, x) := by
          simpa only [Function.uncurry_apply_pair] using hSpatial x
        rw [hSpatial', hGen]
      _ = _ := by ring
  have hK : IsCompact (tsupport χ) := hχ.2.isCompact
  have hχC2 : GKEK.IsPhaseC2Test χ := ⟨hχ.1.of_le (by norm_num), hχ.2⟩
  have hForceSmooth := lionsMollifiedEquationForceMomentumSmoothPart hd U γ ε T
    hγ hε hT hLip hU0 hConf u r hgraphOriginal hr φ hφ δ
  obtain ⟨M, hMopen, hDomOpen⟩ :=
    lionsMollifiedEquation_compactMajorant hd U γ ε T hγ hε hT hLip hU0 hConf
      φ hφ δ (Function.uncurry u) r uδ Dδ huMem hr hRawSlices hFormula hEquation
      (tsupport χ) hK
  have hM : MemLp M 2 (volume.restrict (Icc (0 : ℝ) T)) := by
    simpa only [restrict_Ioo_eq_restrict_Icc] using hMopen
  have hDom : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)), ∀ x ∈ tsupport χ,
      0 ≤ M t ∧ |uδ (t, x)| ≤ M t ∧ |Dδ (t, x)| ≤ M t ∧
        |GKEK.generator U γ ε uδ (t, x)| ≤ M t ∧
        |spacetimePhaseMollify φ δ r t x| ≤ M t ∧
        |commutator (Function.uncurry u) .forward γ φ δ t x| ≤ M t ∧
        |momentumDivergence (fun y => forceCommutator U φ δ
          (Function.uncurry u) y.1 y.2) (t, x)| ≤ M t ∧
        ‖forceCommutator U φ δ (Function.uncurry u) t x‖ ≤ M t := by
    simpa only [restrict_Ioo_eq_restrict_Icc] using hDomOpen
  obtain ⟨N, hN, hGradBound⟩ := localDeltaGradientTimeMajorant hd U γ ε T
    hγ hε hT hLip hU0 hConf u r uδ huMem hr φ hφ δ huSmooth hRawSlices
    (tsupport χ) hK
  have hTimeCont (x : Phase d) : ContinuousOn (fun t => uδ (t, x)) (Icc 0 T) :=
    (hTrace x).2.2.2.1
  have hSmooth1 : ∀ t ∈ Icc 0 T, ContDiff ℝ 1 (fun x => uδ (t, x)) := by
    intro t ht
    exact (huSmooth t).of_le (by norm_num)
  have hGradMem : MemLp (GKEK.gradP uδ) 2
      ((volume.restrict (Icc (0 : ℝ) T)).prod (volume.restrict (tsupport χ))) :=
    lionsLocalDeltaGradientL2 T hT (tsupport χ) hK uδ hSmooth1 hTimeCont N hN hGradBound
  have hMeasure : volume.restrict (Icc (0 : ℝ) T ×ˢ tsupport χ) =
      (volume.restrict (Icc (0 : ℝ) T)).prod (volume.restrict (tsupport χ)) := by
    rw [Measure.volume_eq_prod]
    exact (Measure.prod_restrict (Icc (0 : ℝ) T) (tsupport χ)).symm
  have hGibbsDom := Measure.restrict_mono_measure
    (localDeltaGibbsLeVolume U ε hε hU0) (tsupport χ)
  have hProductDom :
      (volume.restrict (Icc (0 : ℝ) T)).prod ((GKEK.gibbs U ε).restrict (tsupport χ)) ≤
        (volume.restrict (Icc (0 : ℝ) T)).prod (volume.restrict (tsupport χ)) :=
    Measure.prod_mono le_rfl hGibbsDom
  have hMeasAEM (a : ℝ × Phase d → ℝ) (ha : Measurable a) :
      AEStronglyMeasurable a ((volume.restrict (Icc (0 : ℝ) T)).prod volume) :=
    ha.aestronglyMeasurable.mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hUMemLeb : MemLp uδ 2
      ((volume.restrict (Icc (0 : ℝ) T)).prod (volume.restrict (tsupport χ))) := by
    rw [← hMeasure]
    exact lionsMemLp_of_compact_timeMajorant (Icc 0 T) (tsupport χ) hK M hM uδ
      (hMeasAEM uδ huMeas) (by
        filter_upwards [hDom] with t ht
        intro x hx
        simpa [Real.norm_eq_abs] using ht x hx |>.2.1)
  have hDmemLeb : MemLp Dδ 2
      ((volume.restrict (Icc (0 : ℝ) T)).prod (volume.restrict (tsupport χ))) := by
    rw [← hMeasure]
    exact lionsMemLp_of_compact_timeMajorant (Icc 0 T) (tsupport χ) hK M hM Dδ
      (hMeasAEM Dδ hDMeas) (by
        filter_upwards [hDom] with t ht
        intro x hx
        simpa [Real.norm_eq_abs] using ht x hx |>.2.2.1)
  have hGenMeas := lionsGenerator_measurable_of_phaseSliceContDiff U γ ε hγ hε hLip
    uδ huMeas (fun t => (huSmooth t).of_le (by norm_num))
  have hGenMemLeb : MemLp (fun z => GKEK.generator U γ ε uδ z) 2
      ((volume.restrict (Icc (0 : ℝ) T)).prod (volume.restrict (tsupport χ))) := by
    rw [← hMeasure]
    exact lionsMemLp_of_compact_timeMajorant (Icc 0 T) (tsupport χ) hK M hM
      (fun z => GKEK.generator U γ ε uδ z) (hMeasAEM _ hGenMeas) (by
        filter_upwards [hDom] with t ht
        intro x hx
        simpa [Real.norm_eq_abs] using ht x hx |>.2.2.2.1)
  have hLower := lionsMollifiedLowerOrder_aestronglyMeasurable U γ hγ hLip
    (Ioo 0 T) φ hφ δ (Function.uncurry u) r hwLocal hrLocal
  have hSourceAEM : AEStronglyMeasurable
      (fun z => spacetimePhaseMollify φ δ r z.1 z.2)
      ((volume.restrict (Icc 0 T)).prod volume) := by
    simpa only [restrict_Ioo_eq_restrict_Icc] using hLower.1
  have hCommAEM : AEStronglyMeasurable
      (fun z => commutator (Function.uncurry u) .forward γ φ δ z.1 z.2)
      ((volume.restrict (Icc 0 T)).prod volume) := by
    simpa only [restrict_Ioo_eq_restrict_Icc] using hLower.2.1
  have hForceAEM : AEStronglyMeasurable
      (fun z => forceCommutator U φ δ (Function.uncurry u) z.1 z.2)
      ((volume.restrict (Icc 0 T)).prod volume) := by
    simpa only [restrict_Ioo_eq_restrict_Icc] using hLower.2.2
  have hDivEq : (fun z => momentumDivergence (fun y => forceCommutator U φ δ
      (Function.uncurry u) y.1 y.2) z) =ᵐ[
        (volume.restrict (Ioo 0 T)).prod volume]
      fun z => Dδ z - GKEK.generator U γ ε uδ z -
        spacetimePhaseMollify φ δ r z.1 z.2 +
        commutator (Function.uncurry u) .forward γ φ δ z.1 z.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hEquation] with z hz
    rcases z with ⟨t, x⟩
    have heq : Dδ (t, x) = GKEK.generator U γ ε uδ (t, x) +
        spacetimePhaseMollify φ δ r t x -
        commutator (Function.uncurry u) .forward γ φ δ t x +
        momentumDivergence (fun y => forceCommutator U φ δ
          (Function.uncurry u) y.1 y.2) (t, x) := by
      simpa only [Prod.fst, Prod.snd] using hz x
    linear_combination -heq
  have hDivAEM : AEStronglyMeasurable
      (fun z => momentumDivergence (fun y => forceCommutator U φ δ
        (Function.uncurry u) y.1 y.2) z)
      ((volume.restrict (Icc 0 T)).prod volume) := by
    have hRhs : AEStronglyMeasurable
        (fun z => Dδ z - GKEK.generator U γ ε uδ z -
          spacetimePhaseMollify φ δ r z.1 z.2 +
          commutator (Function.uncurry u) .forward γ φ δ z.1 z.2)
        ((volume.restrict (Icc 0 T)).prod volume) := by
      exact ((hDMeas.aestronglyMeasurable.sub hGenMeas.aestronglyMeasurable).sub
        hSourceAEM).add hCommAEM
    have hDivEqCC := by
      simpa only [restrict_Ioo_eq_restrict_Icc] using hDivEq
    exact hRhs.congr hDivEqCC.symm
  have hSourceMemLeb : MemLp
      (fun z => spacetimePhaseMollify φ δ r z.1 z.2) 2
      ((volume.restrict (Icc (0 : ℝ) T)).prod (volume.restrict (tsupport χ))) := by
    rw [← hMeasure]
    exact lionsMemLp_of_compact_timeMajorant (Icc 0 T) (tsupport χ) hK M hM
      (fun z => spacetimePhaseMollify φ δ r z.1 z.2) hSourceAEM (by
        filter_upwards [hDom] with t ht
        intro x hx
        simpa [Real.norm_eq_abs] using ht x hx |>.2.2.2.2.1)
  have hCommMemLeb : MemLp
      (fun z => commutator (Function.uncurry u) .forward γ φ δ z.1 z.2) 2
      ((volume.restrict (Icc (0 : ℝ) T)).prod (volume.restrict (tsupport χ))) := by
    rw [← hMeasure]
    exact lionsMemLp_of_compact_timeMajorant (Icc 0 T) (tsupport χ) hK M hM
      (fun z => commutator (Function.uncurry u) .forward γ φ δ z.1 z.2) hCommAEM (by
        filter_upwards [hDom] with t ht
        intro x hx
        simpa [Real.norm_eq_abs] using ht x hx |>.2.2.2.2.2.1)
  have hDivMemLeb : MemLp
      (fun z => momentumDivergence (fun y => forceCommutator U φ δ
        (Function.uncurry u) y.1 y.2) z) 2
      ((volume.restrict (Icc (0 : ℝ) T)).prod (volume.restrict (tsupport χ))) := by
    rw [← hMeasure]
    exact lionsMemLp_of_compact_timeMajorant (Icc 0 T) (tsupport χ) hK M hM
      (fun z => momentumDivergence (fun y => forceCommutator U φ δ
        (Function.uncurry u) y.1 y.2) z) hDivAEM (by
        filter_upwards [hDom] with t ht
        intro x hx
        simpa [Real.norm_eq_abs] using ht x hx |>.2.2.2.2.2.2.1)
  have hForceMemLeb : MemLp
      (fun z => forceCommutator U φ δ (Function.uncurry u) z.1 z.2) 2
      ((volume.restrict (Icc (0 : ℝ) T)).prod (volume.restrict (tsupport χ))) := by
    rw [← hMeasure]
    exact lionsMemLp_of_compact_timeMajorant (Icc 0 T) (tsupport χ) hK M hM
      (fun z => forceCommutator U φ δ (Function.uncurry u) z.1 z.2) hForceAEM (by
        filter_upwards [hDom] with t ht
        intro x hx
        exact (ht x hx).2.2.2.2.2.2.2)
  let τ : Measure ℝ := volume.restrict (Icc (0 : ℝ) T)
  let μ : Measure (Phase d) := GKEK.gibbs U ε
  let K : Set (Phase d) := tsupport χ
  letI instLocalDeltaGibbsSFinite : SFinite μ := by
    dsimp [μ]
    rw [GKEK.gibbs]
    infer_instance
  have hGradMemGibbs : MemLp (GKEK.gradP uδ) 2 (τ.prod (μ.restrict K)) := by
    exact hGradMem.mono_measure hProductDom
  have hUMemGibbs : MemLp uδ 2 (τ.prod (μ.restrict K)) :=
    hUMemLeb.mono_measure hProductDom
  have hDmemGibbs : MemLp Dδ 2 (τ.prod (μ.restrict K)) :=
    hDmemLeb.mono_measure hProductDom
  have hGenMemGibbs : MemLp (fun z => GKEK.generator U γ ε uδ z) 2
      (τ.prod (μ.restrict K)) := hGenMemLeb.mono_measure hProductDom
  have hSourceMemGibbs : MemLp (fun z => spacetimePhaseMollify φ δ r z.1 z.2) 2
      (τ.prod (μ.restrict K)) := hSourceMemLeb.mono_measure hProductDom
  have hCommMemGibbs : MemLp
      (fun z => commutator (Function.uncurry u) .forward γ φ δ z.1 z.2) 2
      (τ.prod (μ.restrict K)) := hCommMemLeb.mono_measure hProductDom
  have hDivMemGibbs : MemLp (fun z => momentumDivergence (fun y =>
      forceCommutator U φ δ (Function.uncurry u) y.1 y.2) z) 2
      (τ.prod (μ.restrict K)) := hDivMemLeb.mono_measure hProductDom
  have hForceMemGibbs : MemLp
      (fun z => forceCommutator U φ δ (Function.uncurry u) z.1 z.2) 2
      (τ.prod (μ.restrict K)) := hForceMemLeb.mono_measure hProductDom
  have hSourceSubCommMem : MemLp
      (fun z => spacetimePhaseMollify φ δ r z.1 z.2 -
        commutator (Function.uncurry u) .forward γ φ δ z.1 z.2) 2
      (τ.prod (μ.restrict K)) := hSourceMemGibbs.sub hCommMemGibbs
  have hχContinuous : Continuous χ := hχ.1.continuous
  have hχCompact : HasCompactSupport χ := hχ.2
  have hBetaPrimeD := lionsLocalDeltaBetaPrimePairing τ μ χ hχContinuous hχCompact
    β hβ hβ'0 hβ'' uδ Dδ hUMemGibbs hDmemGibbs
  have hBetaPrimeGen := lionsLocalDeltaBetaPrimePairing τ μ χ hχContinuous hχCompact
    β hβ hβ'0 hβ'' uδ (fun z => GKEK.generator U γ ε uδ z)
    hUMemGibbs hGenMemGibbs
  have hBetaPrimeSource := lionsLocalDeltaBetaPrimePairing τ μ χ hχContinuous hχCompact
    β hβ hβ'0 hβ'' uδ
    (fun z => spacetimePhaseMollify φ δ r z.1 z.2 -
      commutator (Function.uncurry u) .forward γ φ δ z.1 z.2)
    hUMemGibbs hSourceSubCommMem
  have hBetaPrimeDiv := lionsLocalDeltaBetaPrimePairing τ μ χ hχContinuous hχCompact
    β hβ hβ'0 hβ'' uδ (fun z => momentumDivergence (fun y =>
      forceCommutator U φ δ (Function.uncurry u) y.1 y.2) z)
    hUMemGibbs hDivMemGibbs
  let A : Phase d → ℝ := fun x => GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
  have hAdjCut := lionsLocalDeltaAdjointCutoff U γ ε hγ hε hLip χ hχC2
  have hAdjMeas : Measurable A := by
    simpa only [A] using hAdjCut.1
  have hAdjSupport : Function.support A ⊆ K := by
    simpa only [A, K] using hAdjCut.2.1
  have hAdjBound : ∃ C : ℝ, ∀ x, ‖A x‖ ≤ C := hAdjCut.2.2
  have hQuadratic := lionsLocalDeltaQuadraticPairings τ μ χ hχContinuous hχCompact
    A hAdjMeas hAdjSupport hAdjBound β hβ hβ0 hβ'0 hβ'' uδ (GKEK.gradP uδ)
    hUMemGibbs hGradMemGibbs
  have hComposedGen : Integrable
      (fun z => χ z.2 * GKEK.generator U γ ε
        (fun y => β (uδ (z.1, y.2))) z) (τ.prod μ) := by
    have hsum := hBetaPrimeGen.add (hQuadratic.1.const_mul (γ * ε))
    apply hsum.congr
    filter_upwards [] with z
    have hpoint := localDeltaGeneratorComp U γ ε
      (fun x => uδ (z.1, x)) ((huSmooth z.1).of_le (by norm_num)) β hβ z.2
    have hpoint' : GKEK.generator U γ ε
        (fun y => β (uδ (z.1, y.2))) z =
        deriv β (uδ z) * GKEK.generator U γ ε uδ z +
          γ * ε * deriv (deriv β) (uδ z) * ‖GKEK.gradP uδ z‖ ^ 2 := by
      simpa only [GKEK.generator, GKEK.gradQ, GKEK.gradP, GKEK.lapP] using hpoint
    rw [hpoint']
    change χ z.2 * deriv β (uδ z) * GKEK.generator U γ ε uδ z +
      γ * ε * (χ z.2 * deriv (deriv β) (uδ z) * ‖GKEK.gradP uδ z‖ ^ 2) =
      χ z.2 * (deriv β (uδ z) * GKEK.generator U γ ε uδ z +
        γ * ε * deriv (deriv β) (uδ z) * ‖GKEK.gradP uδ z‖ ^ 2)
    ring
  have hForceSmoothCC : ∀ᵐ t ∂τ, ∀ q i,
      ContDiff ℝ 1 (fun p : Pos d =>
        forceCommutator U φ δ (Function.uncurry u) t (Phase.mk q p) i) := by
    have h : ∀ᵐ t ∂τ,
        (∀ q i, ContDiff ℝ ∞ (fun p : Pos d =>
          forceCommutator U φ δ (Function.uncurry u) t (Phase.mk q p) i)) ∧
        (∀ q, ContDiff ℝ ∞ (fun p : Pos d => momentumDivergence (fun y =>
          forceCommutator U φ δ (Function.uncurry u) y.1 y.2) (t, Phase.mk q p))) := by
      simpa only [τ, restrict_Ioo_eq_restrict_Icc] using hForceSmooth
    filter_upwards [h] with t ht
    intro q i
    exact (ht.1 q i).of_le (by norm_num)
  have hRawLoc := localDeltaRawSlicesLocallyMemLp hd U γ ε T hγ hε hT hLip hU0
    hConf u hgraphOriginal φ hφ δ
  have hRawLocCC : ∀ᵐ t ∂τ,
      GKEK.LocallyMemLpOn volume Set.univ (u t) := by
    simpa only [τ, restrict_Ioo_eq_restrict_Icc] using hRawLoc
  have hEquationCC : ∀ᵐ t ∂τ, ∀ x,
      Dδ (t, x) = GKEK.generator U γ ε uδ (t, x) +
        spacetimePhaseMollify φ δ r t x -
        commutator (Function.uncurry u) .forward γ φ δ t x +
        momentumDivergence (fun y => forceCommutator U φ δ
          (Function.uncurry u) y.1 y.2) (t, x) := by
    simpa only [τ, restrict_Ioo_eq_restrict_Icc] using hEquation
  let timeA : ℝ → ℝ := fun t => ∫ x, χ x * deriv β (uδ (t, x)) * Dδ (t, x) ∂μ
  let timeQ : ℝ → ℝ := fun t => ∫ x, χ x * deriv (deriv β) (uδ (t, x)) *
    ‖GKEK.gradP uδ (t, x)‖ ^ 2 ∂μ
  let timeB : ℝ → ℝ := fun t => ∫ x, β (uδ (t, x)) * A x ∂μ
  let timeS : ℝ → ℝ := fun t => ∫ x, χ x * deriv β (uδ (t, x)) *
    (spacetimePhaseMollify φ δ r t x -
      commutator (Function.uncurry u) .forward γ φ δ t x) ∂μ
  let timeF : ℝ → ℝ := fun t => ∫ x, inner ℝ
    (forceCommutator U φ δ (Function.uncurry u) t x)
    (GKEK.gradP (fun z => χ z.2 * deriv β (uδ z) *
      GKEK.gibbsDensity U ε z.2) (t, x)) ∂volume
  have hTimeA : Integrable timeA τ := by
    simpa only [timeA] using hBetaPrimeD.integral_prod_left
  have hTimeQ : Integrable timeQ τ := by
    simpa only [timeQ] using hQuadratic.1.integral_prod_left
  have hTimeB : Integrable timeB τ := by
    simpa only [timeB] using hQuadratic.2.integral_prod_left
  have hTimeS : Integrable timeS τ := by
    simpa only [timeS] using hBetaPrimeSource.integral_prod_left
  have hForcePairingOpen := lionsLocalDeltaForcePairingIntegrable U ε T hε hLip hU0
    χ (hχ.1.of_le (by norm_num)) hχCompact β hβ hβ'0 hβ'' uδ
    (Filter.Eventually.of_forall fun t => (huSmooth t).of_le (by norm_num))
    (fun z => forceCommutator U φ δ (Function.uncurry u) z.1 z.2)
    (by simpa only [restrict_Ioo_eq_restrict_Icc] using hUMemLeb)
    (by simpa only [restrict_Ioo_eq_restrict_Icc] using hGradMem)
    (by simpa only [restrict_Ioo_eq_restrict_Icc] using hForceMemLeb)
  have hForcePairing : Integrable
      (fun z => inner ℝ (forceCommutator U φ δ (Function.uncurry u) z.1 z.2)
        (GKEK.gradP (fun y => χ y.2 * deriv β (uδ y) *
          GKEK.gibbsDensity U ε y.2) z)) (τ.prod volume) := by
    simpa only [τ, restrict_Ioo_eq_restrict_Icc] using hForcePairingOpen
  have hTimeF : Integrable timeF τ := by
    simpa only [timeF] using hForcePairing.integral_prod_left
  have hChain : ∀ x t, t ∈ Icc (0 : ℝ) T →
      β (uδ (t, x)) - β (uδ (0, x)) =
        ∫ s in Icc (0 : ℝ) t, deriv β (uδ (s, x)) * Dδ (s, x) ∂volume := by
    intro x t ht
    have huI : IntervalIntegrable (fun s => uδ (s, x)) volume 0 T :=
      (hTrace x).2.2.2.1.intervalIntegrable_of_Icc hT.le
    have hDI : IntervalIntegrable (fun s => Dδ (s, x)) volume 0 T :=
      (hTrace x).2.2.1
    have hformula := traceChain hT (fun s => uδ (s, x)) (fun s => Dδ (s, x))
      (phaseMollify φ δ f x) huI hDI (by
        intro s hs
        exact (hTrace x).2.2.2.2 s hs)
      β hβ hβ'' t ht
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1]
    exact hformula
  have hEnd : ∀ t ∈ Icc (0 : ℝ) T, Integrable
      (fun x => χ x * β (uδ (t, x))) μ := by
    intro t ht
    apply localDeltaIntegrableGibbsOfCompact U ε hLip
      (fun x => β (uδ (t, x))) χ
    · exact ((hβ.continuous.comp (huSmooth t).continuous).locallyIntegrable)
    · exact hχContinuous
    · exact hχCompact
  have hSpatial : ∀ᵐ s ∂τ,
      timeA s + γ * ε * timeQ s = timeB s + timeS s - timeF s := by
    filter_upwards [hEquationCC, hBetaPrimeD.prod_right_ae,
      hBetaPrimeGen.prod_right_ae, hBetaPrimeSource.prod_right_ae,
      hBetaPrimeDiv.prod_right_ae, hComposedGen.prod_right_ae,
      hQuadratic.1.prod_right_ae, hForceSmoothCC, hRawLocCC] with s hEq
      hID hIG hIS hIF hIComp hIQ hFS hRaw
    have hForceIbP := localDeltaForceWeightedIbpFromLocallyIntegrable U ε hLip
      φ hφ δ (u s)
      (locallyIntegrableOn_univ.mp
        (locallyIntegrableOn_of_locallyMemLpOn volume Set.univ isOpen_univ
          (u s) hRaw))
      (localDeltaForceDensityLocallyIntegrable U hLip (u s) hRaw)
      (fun q i => (hFS q i).of_le (by norm_num))
      (fun x => uδ (s, x)) (huSmooth s) β hβ χ hχ
    have hEqSlice : ∀ x, Dδ (s, x) =
        GKEK.generator U γ ε (fun z => uδ (s, z.2)) (0, x) +
          spacetimePhaseMollify φ δ r s x -
          commutator (Function.uncurry u) .forward γ φ δ s x +
          momentumDivergence (fun y => forceCommutator U φ δ
            (Function.uncurry u) y.1 y.2) (s, x) := by
      intro x
      simpa [GKEK.generator, GKEK.gradQ, GKEK.gradP, GKEK.lapP] using hEq x
    have hBalance := localDeltaSpatialBalance U γ ε hγ hε hLip
      (fun x => uδ (s, x)) ((huSmooth s).of_le (by norm_num)) β hβ χ hχ
      (fun x => spacetimePhaseMollify φ δ r s x)
      (fun x => commutator (Function.uncurry u) .forward γ φ δ s x)
      (fun x => Dδ (s, x))
      (fun x => forceCommutator U φ δ (Function.uncurry u) s x)
      hEqSlice hForceIbP hIG hIS hIF hIComp hIQ
    simpa [timeA, timeQ, timeB, timeS, timeF, A, μ, GKEK.gradP,
      Function.uncurry_def] using hBalance
  have hAdef : ∀ᵐ s ∂τ,
      timeA s = ∫ x, χ x * deriv β (uδ (s, x)) * Dδ (s, x) ∂μ := by
    filter_upwards [] with s
    rfl
  have hAssembled := localDeltaTimeAssembly β χ μ
    (fun t x => uδ (t, x)) (fun t x => Dδ (t, x)) timeA timeQ timeB timeS timeF
    hChain hBetaPrimeD hEnd hSpatial hAdef hTimeA hTimeQ hTimeB hTimeS hTimeF
  refine ⟨uδ, huAE, huSmooth, hInitial, ?_⟩
  intro t ht
  have hResult := hAssembled t ht
  have hInitialIntegral :
      (∫ x, χ x * β (uδ (0, x)) ∂μ) =
        ∫ x, χ x * β (phaseMollify φ δ f x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with x
    rw [hInitial]
  simpa [timeA, timeQ, timeB, timeS, timeF, A, μ, hInitialIntegral,
    spacetimePhaseMollify, Function.uncurry_def] using hResult

end GKEK.Internal.Cauchy

end
