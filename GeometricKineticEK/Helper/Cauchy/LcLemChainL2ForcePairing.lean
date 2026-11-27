/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.LcLemChainFullSlabConvergence
public import GeometricKineticEK.Helper.Cauchy.CaEqPdeK1CoreEnergyWeightIdentities
public import GeometricKineticEK.Helper.Cauchy.LcLemChainFullSlabConvergence.SpacetimeMollifiedGradient
public import GeometricKineticEK.Helper.Cauchy.LcLemChainL2ForcePairing.AbsInnerTendsto
public import GeometricKineticEK.Helper.Cauchy.LcLemChainL2ForcePairing.CommutatorAEM
public import GeometricKineticEK.Helper.Cauchy.LcLemChainL2ForcePairing.GibbsSlabLp
public import GeometricKineticEK.Helper.Cauchy.LcLemChainL2ForcePairing.LocalIntegrability
public import GeometricKineticEK.Helper.Cauchy.LcLemChainL2ForcePairing.LocalProductBound
public import GeometricKineticEK.Helper.Cauchy.LcLemChainL2ForcePairing.MollifiedInputsL2
public import GeometricKineticEK.Helper.Cauchy.LcLemChainL2ForcePairing.SupportedSlabLp
public import GeometricKineticEK.Helper.Cauchy.LcLemChainL2ForcePairing.WeakProduct
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
public import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
public import TauCeti.MeasureTheory.Measure.Haar.Prod

/-!
# L² control of the nonlinear force error
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology TestFunction
open scoped ENNReal ContDiff Convolution Distributions

namespace GKEK.Internal.Cauchy

private theorem lionsL2ForcePairingDensityLowerBound {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (K : Set (Phase d)) (hK : IsCompact K) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ K, m ≤ GKEK.gibbsDensity U ε x := by
  have hham : Continuous (GKEK.ham U) := by
    have hU : Continuous U := hLip.continuous
    have hq : Continuous (fun x : Phase d => x.q) := by
      change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
      exact continuous_fst.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d))
    have hp : Continuous (fun x : Phase d => x.p) := by
      change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).2)
      exact continuous_snd.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d))
    change Continuous (fun x : Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    exact (hU.comp hq).add ((continuous_norm.comp hp).pow 2 |>.div_const 2)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hham.continuousOn
  let M : ℝ := max B 0
  let m : ℝ := Real.exp (-M / ε)
  have hm : 0 < m := Real.exp_pos _
  refine ⟨m, hm, ?_⟩
  intro x hx
  have henergy : GKEK.ham U x ≤ M := by
    dsimp [M]
    exact (le_trans (le_abs_self _) (le_trans (hB x hx) (le_max_left _ _)))
  have hexp : -M / ε ≤ -GKEK.ham U x / ε := by
    apply (div_le_div_iff_of_pos_right hε).2
    linarith
  dsimp [m, GKEK.gibbsDensity]
  exact Real.exp_le_exp.mpr hexp

private theorem lionsL2ForcePairingVolumeLeGibbsOnCompact {d : ℕ}
    (U : Pos d → ℝ) (ε m : ℝ) (hm : 0 < m) (K : Set (Phase d))
    (hK : IsCompact K) (hρ : ∀ x ∈ K, m ≤ GKEK.gibbsDensity U ε x) :
    volume.restrict K ≤ (ENNReal.ofReal m)⁻¹ • (GKEK.gibbs U ε).restrict K := by
  let ρ : Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)
  let c : ℝ≥0∞ := (ENNReal.ofReal m)⁻¹
  have hpoint : (fun _ : Phase d => (1 : ℝ≥0∞)) ≤ᵐ[volume.restrict K]
      (fun x => c * ρ x) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    have hmr : ENNReal.ofReal m ≤ ENNReal.ofReal (GKEK.gibbsDensity U ε x) :=
      ENNReal.ofReal_le_ofReal (hρ x hx)
    dsimp [c, ρ]
    calc
      1 = ENNReal.ofReal m * (ENNReal.ofReal m)⁻¹ := by
        rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hm).ne'
          ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (GKEK.gibbsDensity U ε x) * (ENNReal.ofReal m)⁻¹ := by
        gcongr
      _ = (ENNReal.ofReal m)⁻¹ * ENNReal.ofReal (GKEK.gibbsDensity U ε x) := by
        rw [mul_comm]
  have hwith := withDensity_mono (μ := volume.restrict K) hpoint
  have hwith' : volume.restrict K ≤
      (volume.restrict K).withDensity (fun x => c * ρ x) := by
    simpa using hwith
  have hc : c ≠ (∞ : ℝ≥0∞) := by
    dsimp [c]
    exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hm).ne'
  have hscale := withDensity_smul' (μ := volume.restrict K) c ρ hc
  rw [show (fun x => c * ρ x) = c • ρ by rfl, hscale] at hwith'
  have hrestrict : (volume.restrict K).withDensity ρ = (GKEK.gibbs U ε).restrict K := by
    dsimp [ρ, GKEK.gibbs, GKEK.gibbsDensity]
    rw [restrict_withDensity hK.measurableSet]
  rw [hrestrict] at hwith'
  simpa [c] using hwith'

set_option linter.style.haveILetI false in
private theorem lionsL2ForcePairingWeightedMemLpToLocal {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (U : Pos d → ℝ) (ε T m : ℝ) (hm : 0 < m)
    (K : Set (Phase d)) (hK : IsCompact K)
    (hρ : ∀ x ∈ K, m ≤ GKEK.gibbsDensity U ε x)
    (f : ℝ × Phase d → E)
    (hf : MemLp f 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))) :
    MemLp f 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) := by
  let c : ℝ≥0∞ := (ENNReal.ofReal m)⁻¹
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  have hc : c ≠ (∞ : ℝ≥0∞) := by
    dsimp [c]
    exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hm).ne'
  letI instLionsL2ForcePairingGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  have hspace := lionsL2ForcePairingVolumeLeGibbsOnCompact U ε m hm K hK hρ
  have hprod : μt.prod (volume.restrict K) ≤ c • (μt.prod (GKEK.gibbs U ε)) := by
    calc
      μt.prod (volume.restrict K) ≤ μt.prod (c • (GKEK.gibbs U ε).restrict K) :=
        Measure.prod_mono le_rfl hspace
      _ = c • (μt.prod ((GKEK.gibbs U ε).restrict K)) := Measure.prod_smul_right c
      _ = c • ((μt.prod (GKEK.gibbs U ε)).restrict (Set.univ ×ˢ K)) := by
        rw [← Measure.prod_restrict (μ := μt) (ν := GKEK.gibbs U ε)
          Set.univ K]
        simp
      _ ≤ c • (μt.prod (GKEK.gibbs U ε)) := by
        gcongr
        exact Measure.restrict_le_self
  exact (hf.smul_measure hc).mono_measure hprod

set_option linter.style.haveILetI false in
private theorem lionsL2ForcePairingWeightedNormToLocal {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (U : Pos d → ℝ) (ε T m : ℝ) (hm : 0 < m)
    (K : Set (Phase d)) (hK : IsCompact K)
    (hρ : ∀ x ∈ K, m ≤ GKEK.gibbsDensity U ε x)
    (f : ℝ × Phase d → E)
    (hf : MemLp f 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))) :
    (eLpNorm f 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K))).toReal ≤
      (((ENNReal.ofReal m)⁻¹) ^ (1 / (2 : ENNReal)).toReal).toReal *
        (eLpNorm f 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))).toReal := by
  let c : ℝ≥0∞ := (ENNReal.ofReal m)⁻¹
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  have hc : c ≠ (∞ : ℝ≥0∞) := by
    dsimp [c]
    exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hm).ne'
  letI instLionsL2ForcePairingNormGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  have hspace := lionsL2ForcePairingVolumeLeGibbsOnCompact U ε m hm K hK hρ
  have hprod : μt.prod (volume.restrict K) ≤
      c • (μt.prod (GKEK.gibbs U ε)) := by
    calc
      μt.prod (volume.restrict K) ≤ μt.prod (c • (GKEK.gibbs U ε).restrict K) :=
        Measure.prod_mono le_rfl hspace
      _ = c • (μt.prod ((GKEK.gibbs U ε).restrict K)) := Measure.prod_smul_right c
      _ = c • ((μt.prod (GKEK.gibbs U ε)).restrict (Set.univ ×ˢ K)) := by
        rw [← Measure.prod_restrict (μ := μt) (ν := GKEK.gibbs U ε)
          Set.univ K]
        simp
      _ ≤ c • (μt.prod (GKEK.gibbs U ε)) := by
        gcongr
        exact Measure.restrict_le_self
  have hbound := MeasureTheory.eLpNorm_le_of_measure_le_smul hprod (f := f) (p := 2)
  have hcoeff : c ^ (1 / (2 : ENNReal)).toReal ≠ (∞ : ℝ≥0∞) :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hc
  have htop : c ^ (1 / (2 : ENNReal)).toReal *
      eLpNorm f 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) ≠
        (∞ : ℝ≥0∞) := ENNReal.mul_ne_top hcoeff hf.eLpNorm_ne_top
  have hbound' : eLpNorm f 2 (μt.prod (volume.restrict K)) ≤
      c ^ (1 / (2 : ENNReal)).toReal * eLpNorm f 2
        ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
    simpa only [smul_eq_mul] using hbound
  have hreal := ENNReal.toReal_mono htop hbound'
  rw [ENNReal.toReal_mul] at hreal
  simpa [c, μt, ENNReal.toReal_ofReal hm.le] using hreal

private theorem lionsL2ForcePairingGibbsDensityLeOne {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hU0 : ∀ q, 0 ≤ U q)
    (x : Phase d) : GKEK.gibbsDensity U ε x ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  have hham : 0 ≤ GKEK.ham U x := by
    rw [GKEK.ham]
    have hUq : 0 ≤ U x.q := hU0 x.q
    positivity
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hham) hε.le

private theorem lionsL2ForcePairingBetaPrimeBound
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (hβ0 : deriv β 0 = 0)
    (hβ₂ : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1)
    (x : ℝ) : |deriv β x| ≤ |x| := by
  have hdiff : Differentiable ℝ (deriv β) := hβ.differentiable_deriv_two
  have hdist : ‖deriv β x - deriv β 0‖ ≤ 1 * ‖x - 0‖ :=
    convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun y _ => hdiff y)
      (fun y _ => by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [(hβ₂ y).1], (hβ₂ y).2⟩)
      (mem_univ x) (mem_univ 0)
  simpa [hβ0, Real.norm_eq_abs] using hdist

private theorem lionsL2ForcePairingFormulaPointwiseBound {d : ℕ}
    (ε : ℝ) (hε : 0 < ε) (ρ b₂ b χ a : ℝ) (g c p : Pos d)
    (Mχ Mc Mp : ℝ) (hMχ : 0 ≤ Mχ) (hMc : 0 ≤ Mc) (hMp : 0 ≤ Mp)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hb₂₀ : 0 ≤ b₂) (hb₂₁ : b₂ ≤ 1) (hb : |b| ≤ |a|)
    (hχ : |χ| ≤ Mχ) (hc : ‖c‖ ≤ Mc) (hp : ‖p‖ ≤ Mp) :
    ‖(χ * ρ * b₂) • g + (b * ρ) • c -
        (ε⁻¹ * χ * b * ρ) • p‖ ≤
      (Mχ + Mc + ε⁻¹ * Mχ * Mp) * (‖g‖ + |a|) := by
  have hρabs : |ρ| ≤ 1 := by rw [abs_of_nonneg hρ₀]; exact hρ₁
  have hb₂abs : |b₂| ≤ 1 := by rw [abs_of_nonneg hb₂₀]; exact hb₂₁
  have hχρb₂ : |χ * ρ * b₂| ≤ Mχ := by
    rw [abs_mul, abs_mul]
    calc
      |χ| * |ρ| * |b₂| ≤ Mχ * 1 * 1 := by
        calc
          |χ| * |ρ| * |b₂| ≤ Mχ * |ρ| * |b₂| := by gcongr
          _ ≤ Mχ * 1 * 1 := by gcongr
      _ = Mχ := by ring
  have hbrho : |b * ρ| ≤ |a| := by
    rw [abs_mul, abs_of_nonneg hρ₀]
    calc
      |b| * ρ ≤ |a| * 1 := by
        calc
          |b| * ρ ≤ |a| * ρ := by gcongr
          _ ≤ |a| * 1 := by gcongr
      _ = |a| := by ring
  have hforce : |ε⁻¹ * χ * b * ρ| * ‖p‖ ≤
      (ε⁻¹ * Mχ * Mp) * |a| := by
    have hεi : 0 ≤ ε⁻¹ := (inv_nonneg.mpr hε.le)
    have hχforce : |ε⁻¹ * χ * b * ρ| ≤ ε⁻¹ * Mχ * |a| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hεi, abs_of_nonneg hρ₀]
      calc
        ε⁻¹ * |χ| * |b| * ρ ≤ ε⁻¹ * Mχ * |a| * 1 := by
          calc
            ε⁻¹ * |χ| * |b| * ρ ≤ ε⁻¹ * Mχ * |b| * ρ := by gcongr
            _ ≤ ε⁻¹ * Mχ * |a| * ρ := by gcongr
            _ ≤ ε⁻¹ * Mχ * |a| * 1 := by gcongr
        _ = ε⁻¹ * Mχ * |a| := by ring
    calc
      |ε⁻¹ * χ * b * ρ| * ‖p‖ ≤ (ε⁻¹ * Mχ * |a|) * Mp := by
        gcongr
      _ = (ε⁻¹ * Mχ * Mp) * |a| := by ring
  calc
    ‖(χ * ρ * b₂) • g + (b * ρ) • c -
        (ε⁻¹ * χ * b * ρ) • p‖ ≤
        ‖(χ * ρ * b₂) • g‖ + ‖(b * ρ) • c‖ +
          ‖(ε⁻¹ * χ * b * ρ) • p‖ := by
            calc
              _ = ‖((χ * ρ * b₂) • g + (b * ρ) • c) -
                  (ε⁻¹ * χ * b * ρ) • p‖ := by congr 1
              _ ≤ ‖(χ * ρ * b₂) • g + (b * ρ) • c‖ +
                  ‖(ε⁻¹ * χ * b * ρ) • p‖ := norm_sub_le _ _
              _ ≤ _ := by
                calc
                  _ = ‖(ε⁻¹ * χ * b * ρ) • p‖ +
                      ‖(χ * ρ * b₂) • g + (b * ρ) • c‖ := add_comm _ _
                  _ ≤ ‖(ε⁻¹ * χ * b * ρ) • p‖ +
                      (‖(χ * ρ * b₂) • g‖ + ‖(b * ρ) • c‖) :=
                    add_le_add_right (norm_add_le _ _) _
                  _ = _ := by ring
    _ = |χ * ρ * b₂| * ‖g‖ + |b * ρ| * ‖c‖ +
          |ε⁻¹ * χ * b * ρ| * ‖p‖ := by simp [norm_smul, Real.norm_eq_abs]
    _ ≤ Mχ * ‖g‖ + Mc * |a| +
          (ε⁻¹ * Mχ * Mp) * |a| := by
            have h1 := mul_le_mul_of_nonneg_right hχρb₂ (norm_nonneg g)
            have h2 := mul_le_mul hbrho hc (norm_nonneg c) (abs_nonneg a)
            nlinarith [hforce]
    _ ≤ (Mχ + Mc + ε⁻¹ * Mχ * Mp) * (‖g‖ + |a|) := by
          have hg : 0 ≤ ‖g‖ := norm_nonneg _
          have ha : 0 ≤ |a| := abs_nonneg _
          have hcoef : 0 ≤ ε⁻¹ * Mχ * Mp := by positivity
          nlinarith [mul_nonneg hMχ ha, mul_nonneg hMc hg,
            mul_nonneg hcoef hg, mul_nonneg hcoef ha]

private theorem lionsL2ForcePairingMemLpNormBound
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} (C : ℝ) (hC : 0 ≤ C)
    (u : α → ℝ) (G Q : α → E)
    (hu : MemLp u 2 μ) (hG : MemLp G 2 μ) (hQ : MemLp Q 2 μ)
    (hdom : ∀ᵐ x ∂μ, ‖Q x‖ ≤ C * (‖G x‖ + |u x|)) :
    (eLpNorm Q 2 μ).toReal ≤ C * ((eLpNorm G 2 μ).toReal + (eLpNorm u 2 μ).toReal) := by
  have hQnormMeas : AEStronglyMeasurable (fun x => ‖Q x‖) μ :=
    hQ.aestronglyMeasurable.norm
  have hdom' : ∀ᵐ x ∂μ, ‖‖Q x‖‖ ≤ C * (‖G x‖ + |u x|) := by
    filter_upwards [hdom] with x hx
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (Q x))] using hx
  have hscalar : eLpNorm (fun x => C * (‖G x‖ + |u x|)) 2 μ =
      ENNReal.ofReal C * eLpNorm (fun x => ‖G x‖ + |u x|) 2 μ := by
    have hfun : (fun x => C * (‖G x‖ + |u x|)) =
        C • (fun x => ‖G x‖ + |u x|) := by
      funext x
      simp [smul_eq_mul]
    rw [hfun, eLpNorm_const_smul]
    rw [Real.eNorm_eq_ofReal hC]
  have hnormG : eLpNorm (fun x => ‖G x‖) 2 μ = eLpNorm G 2 μ :=
    eLpNorm_norm G hG.aestronglyMeasurable
  have hnormU : eLpNorm (fun x => |u x|) 2 μ = eLpNorm u 2 μ := by
    simpa [Real.norm_eq_abs] using eLpNorm_norm u hu.aestronglyMeasurable
  have hmajor : eLpNorm Q 2 μ ≤ ENNReal.ofReal C *
      (eLpNorm G 2 μ + eLpNorm u 2 μ) := by
    calc
      eLpNorm Q 2 μ = eLpNorm (fun x => ‖Q x‖) 2 μ :=
        (eLpNorm_norm Q hQ.aestronglyMeasurable).symm
      _ ≤ eLpNorm (fun x => C * (‖G x‖ + |u x|)) 2 μ :=
        eLpNorm_mono_ae_real hQnormMeas hdom'
      _ = ENNReal.ofReal C * eLpNorm (fun x => ‖G x‖ + |u x|) 2 μ := hscalar
      _ ≤ ENNReal.ofReal C *
          (eLpNorm (fun x => ‖G x‖) 2 μ + eLpNorm (fun x => |u x|) 2 μ) := by
        gcongr
        exact eLpNorm_add_le (by norm_num : 1 ≤ (2 : ℝ≥0∞))
      _ = ENNReal.ofReal C * (eLpNorm G 2 μ + eLpNorm u 2 μ) := by
        rw [hnormG, hnormU]
  have htop : ENNReal.ofReal C * (eLpNorm G 2 μ + eLpNorm u 2 μ) ≠
      (∞ : ℝ≥0∞) := by
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨hG.eLpNorm_ne_top, hu.eLpNorm_ne_top⟩)
  have hreal := ENNReal.toReal_mono htop hmajor
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
    ENNReal.toReal_add hG.eLpNorm_ne_top hu.eLpNorm_ne_top] at hreal
  exact hreal

private theorem lionsL2ForcePairingAbsInnerBound
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {μ : Measure α}
    (F Q : α → E) (hF : MemLp F 2 μ) (hQ : MemLp Q 2 μ) :
    Integrable (fun x => |inner ℝ (F x) (Q x)|) μ ∧
      ∫ x, |inner ℝ (F x) (Q x)| ∂μ ≤
        (eLpNorm F 2 μ).toReal * (eLpNorm Q 2 μ).toReal := by
  let F₂ : α →₂[μ] E := hF.toLp F
  let Q₂ : α →₂[μ] E := hQ.toLp Q
  have hinner : Integrable (fun x => inner ℝ (F₂ x) (Q₂ x)) μ :=
    MeasureTheory.L2.integrable_inner F₂ Q₂
  have habs : Integrable (fun x => |inner ℝ (F x) (Q x)|) μ := by
    apply hinner.norm.congr
    filter_upwards [hF.coeFn_toLp, hQ.coeFn_toLp] with x hFx hQx
    simp only [F₂, Q₂, hFx, hQx, Real.norm_eq_abs]
  have hprod : Integrable (fun x => ‖F x‖ * ‖Q x‖) μ := by
    have hprodLp : MemLp (fun x => ‖F x‖ * ‖Q x‖) 1 μ :=
      hF.norm.mul hQ.norm (hpqr := by
        refine ⟨?_⟩
        rw [ENNReal.inv_two_add_inv_two]
        simp)
    exact (memLp_one_iff_integrable.mp hprodLp)
  have hpoint : ∀ᵐ x ∂μ, |inner ℝ (F x) (Q x)| ≤ ‖F x‖ * ‖Q x‖ := by
    filter_upwards with x
    exact abs_real_inner_le_norm (F x) (Q x)
  have hmono := integral_mono_ae habs hprod hpoint
  have hholder := integral_mul_norm_le_Lp_mul_Lq
    (p := 2) (q := 2) Real.HolderConjugate.two_two
      (by simpa using hF) (by simpa using hQ)
  have hnorm (f : α → E) (hf : MemLp f 2 μ) :
      (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ ((1 / 2 : ℝ)) =
        (eLpNorm f 2 μ).toReal := by
    rw [toReal_eLpNorm]
    symm
    simpa using lpNorm_eq_integral_norm_rpow_toReal (f := f) (p := (2 : ℝ≥0∞))
      (by norm_num) (by norm_num) hf.aestronglyMeasurable
  rw [hnorm F hF, hnorm Q hQ] at hholder
  exact ⟨habs, hmono.trans hholder⟩

private theorem lionsL2ForcePairingAbsInnerTendsto
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {μ : Measure α}
    (F Q : ℕ → α → E) (B : ℝ)
    (hFmem : ∀ᶠ n in atTop, MemLp (F n) 2 μ)
    (hQmem : ∀ᶠ n in atTop, MemLp (Q n) 2 μ)
    (hFnorm : Tendsto (fun n => (eLpNorm (F n) 2 μ).toReal) atTop (𝓝 0))
    (hQbound : ∀ᶠ n in atTop, (eLpNorm (Q n) 2 μ).toReal ≤ B) :
    (∀ᶠ n in atTop, Integrable
      (fun x => |inner ℝ (F n x) (Q n x)|) μ) ∧
      Tendsto (fun n => ∫ x, |inner ℝ (F n x) (Q n x)| ∂μ)
        atTop (𝓝 0) := by
  have hInt : ∀ᶠ n in atTop, Integrable
      (fun x => |inner ℝ (F n x) (Q n x)|) μ := by
    filter_upwards [hFmem, hQmem] with n hF hQ
    exact (lionsL2ForcePairingAbsInnerBound (F n) (Q n) hF hQ).1
  have hupper : Tendsto
      (fun n => (eLpNorm (F n) 2 μ).toReal * B) atTop (𝓝 0) := by
    simpa using hFnorm.mul_const B
  have hIne : ∀ᶠ n in atTop,
      0 ≤ ∫ x, |inner ℝ (F n x) (Q n x)| ∂μ ∧
      (∫ x, |inner ℝ (F n x) (Q n x)| ∂μ) ≤
        (eLpNorm (F n) 2 μ).toReal * B := by
    filter_upwards [hFmem, hQmem, hQbound] with n hF hQ hQb
    have hpair := lionsL2ForcePairingAbsInnerBound (F n) (Q n) hF hQ
    refine ⟨integral_nonneg (fun x => abs_nonneg _), ?_⟩
    exact (hpair.2.trans (mul_le_mul_of_nonneg_left hQb
      (ENNReal.toReal_nonneg)))
  have hconv := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hupper
    (hIne.mono fun n hn => hn.1)
    (hIne.mono fun n hn => hn.2)
  exact ⟨hInt, hconv⟩

private theorem lionsL2ForcePairingMollifiedValueMemLp {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (f : ℝ × Phase d → ℝ)
    (hf : MemLp f 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : ℕ → {δ : ℝ // 0 < δ})
    (hδ : Tendsto (fun n => (δ n).1) atTop (𝓝 0))
    {K : Set (Phase d)} (hK : IsCompact K) :
    ∀ᶠ n in atTop, MemLp
      (fun z => spacetimePhaseMollify φ (δ n) f z.1 z.2) 2
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) := by
  obtain ⟨m, hm, hρ⟩ := lionsL2ForcePairingDensityLowerBound U ε hε hLip K hK
  have hfLocal := lionsL2ForcePairingWeightedMemLpToLocal
    U ε T m hm K hK hρ f hf
  have hconv := GKEK.Internal.Cauchy.lionsFullSlabMollifyConvergesLocalSequence
    U ε T hLip hK f hf φ hφ δ hδ
  have hfinite : ∀ᶠ n in atTop,
      eLpNorm (fun z => spacetimePhaseMollify φ (δ n) f z.1 z.2 - f z) 2
        ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) < (∞ : ℝ≥0∞) :=
    hconv.eventually (Iio_mem_nhds ENNReal.zero_lt_top)
  filter_upwards [hfinite] with n hfinite
  let μ : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (volume.restrict K)
  let v : ℝ × Phase d → ℝ :=
    fun z => spacetimePhaseMollify φ (δ n) f z.1 z.2 - f z
  have hv : MemLp v 2 μ := by
    change eLpNorm v 2 μ < (∞ : ℝ≥0∞)
    simpa [v, μ] using hfinite
  have hsum := hv.add hfLocal
  have heq : (fun z => spacetimePhaseMollify φ (δ n) f z.1 z.2) = v + f := by
    funext z
    dsimp [v]
    ring
  simpa [μ, heq] using hsum

private theorem lionsL2ForcePairingMollifiedGradientMemLpOfMeasurable {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U)
    (u : ℝ → Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hU : MemLp (Function.uncurry u) 2
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) (Function.uncurry u) G)
    (hG : MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : ℕ → {δ : ℝ // 0 < δ})
    (hδ : Tendsto (fun n => (δ n).1) atTop (𝓝 0))
    {K K' : Set (Phase d)} (hK : IsCompact K) (hK' : IsCompact K')
    (hKK' : K ⊆ interior K')
    (hgradMeas : ∀ᶠ n in atTop, AEStronglyMeasurable
      (GKEK.gradP (fun z => spacetimePhaseMollify φ (δ n)
        (Function.uncurry u) z.1 z.2))
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict K))) :
    ∀ᶠ n in atTop, MemLp
      (GKEK.gradP (fun z => spacetimePhaseMollify φ (δ n)
        (Function.uncurry u) z.1 z.2)) 2
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) := by
  let μ : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (volume.restrict K)
  obtain ⟨m, hm, hρ⟩ := lionsL2ForcePairingDensityLowerBound U ε hε hLip K hK
  have hGlocal := lionsL2ForcePairingWeightedMemLpToLocal
    U ε T m hm K hK hρ G hG
  have hgraph : GKEK.KineticCauchyGraphSpace U ε T u := ⟨G, hU, hG, hweak⟩
  have hzero : MemLp (fun _ : ℝ × Phase d => (0 : ℝ)) 2
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by simp
  have hrate := GKEK.Internal.Cauchy.lionsFullSlabConvergence
    U 1 ε T (by norm_num) hε hT hLip u (fun _ => 0) G hgraph hweak hzero
    φ hφ K K' hK hK' hKK'
  obtain ⟨δ₀, hδ₀, hsmall⟩ := hrate 1 one_pos
  have hδevent : ∀ᶠ n in atTop, (δ n).1 < δ₀ :=
    hδ.eventually (Iio_mem_nhds hδ₀)
  filter_upwards [hδevent, hgradMeas] with n hn hmeas
  have hdiff := (hsmall (δ n) hn).2.1
  let gradδ : ℝ × Phase d → Pos d := fun z =>
    GKEK.gradP (fun y => spacetimePhaseMollify φ (δ n)
      (Function.uncurry u) y.1 y.2) z
  let v : ℝ × Phase d → Pos d := gradδ - G
  have hμle : μ ≤
      (volume.restrict (Ioo 0 T)).prod (volume.restrict K') := by
    apply Measure.prod_mono le_rfl
    exact Measure.restrict_mono (hKK'.trans interior_subset) le_rfl
  have hdiffK : eLpNorm
      (fun z => ‖GKEK.gradP
        (fun y => spacetimePhaseMollify φ (δ n) (Function.uncurry u) y.1 y.2) z - G z‖)
      2 μ < ENNReal.ofReal 1 :=
    (eLpNorm_mono_measure _ hμle).trans_lt hdiff
  have hdiffTop : eLpNorm
      (fun z => ‖GKEK.gradP
        (fun y => spacetimePhaseMollify φ (δ n) (Function.uncurry u) y.1 y.2) z - G z‖)
      2 μ < (∞ : ℝ≥0∞) := lt_trans hdiffK ENNReal.ofReal_lt_top
  have hdiffMem : MemLp
      v 2 μ := by
    change eLpNorm v 2 μ < (∞ : ℝ≥0∞)
    have hnorm : eLpNorm (fun z => ‖v z‖) 2 μ = eLpNorm v 2 μ :=
      eLpNorm_norm v (by simpa [v, gradδ] using hmeas.sub hGlocal.aestronglyMeasurable)
    rw [← hnorm]
    simpa [v, gradδ] using hdiffTop
  have hsum := hdiffMem.add hGlocal
  have heq : gradδ = v + G := by
    funext z
    exact (sub_add_cancel _ _).symm
  change MemLp gradδ 2 μ
  rw [heq]
  exact hsum

private theorem lionsL2ForcePairingMollifiedGradientAEMeasurable {d : ℕ}
    (T : ℝ) (u : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) u G)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : ℕ → {δ : ℝ // 0 < δ})
    {K : Set (Phase d)} (_hK : IsCompact K) :
    ∀ n, AEStronglyMeasurable
      (GKEK.gradP (fun z => spacetimePhaseMollify φ (δ n) u z.1 z.2))
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) := by
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  let μK : Measure (Phase d) := volume.restrict K
  have hmeasure : μt.prod (volume : Measure (Phase d)) =
      (volume : Measure (ℝ × Phase d)).restrict
        (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) := by
    have h' : (volume.restrict (Ioo 0 T)).prod (volume.restrict (Set.univ : Set (Phase d))) =
        (volume : Measure (ℝ × Phase d)).restrict
          (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ (Phase d)]
    simpa [μt] using h'
  have hG : AEStronglyMeasurable G (μt.prod (volume : Measure (Phase d))) := by
    rw [hmeasure]
    exact hweak.2.1
  have hsub : QuasiMeasurePreserving
      (fun xy : Phase d × Phase d => xy.1 - xy.2)
      (μK.prod (volume : Measure (Phase d))) (volume : Measure (Phase d)) := by
    apply (quasiMeasurePreserving_sub_of_right_invariant
      (μ := (volume : Measure (Phase d))) (ν := (volume : Measure (Phase d)))).mono_left
    have hle : μK.prod (volume : Measure (Phase d)) ≤
        (volume : Measure (Phase d)).prod volume :=
      Measure.prod_mono Measure.restrict_le_self le_rfl
    exact Measure.absolutelyContinuous_of_le hle
  have hmap : QuasiMeasurePreserving
      (Prod.map (id : ℝ → ℝ) (fun xy : Phase d × Phase d => xy.1 - xy.2))
      (μt.prod (μK.prod (volume : Measure (Phase d))))
      (μt.prod (volume : Measure (Phase d))) :=
    (QuasiMeasurePreserving.id μt).prodMap hsub
  have hassoc : QuasiMeasurePreserving
      (MeasurableEquiv.prodAssoc : ((ℝ × Phase d) × Phase d) ≃ᵐ
        ℝ × (Phase d × Phase d))
      ((μt.prod μK).prod (volume : Measure (Phase d)))
      (μt.prod (μK.prod (volume : Measure (Phase d)))) :=
    (measurePreserving_prodAssoc μt μK (volume : Measure (Phase d))).quasiMeasurePreserving
  have hpull : QuasiMeasurePreserving
      (fun z : (ℝ × Phase d) × Phase d => (z.1.1, z.1.2 - z.2))
      ((μt.prod μK).prod (volume : Measure (Phase d)))
      (μt.prod (volume : Measure (Phase d))) := by
    have hcomp := hmap.comp hassoc
    change QuasiMeasurePreserving
      ((Prod.map (id : ℝ → ℝ) (fun xy : Phase d × Phase d => xy.1 - xy.2)) ∘
        MeasurableEquiv.prodAssoc)
      ((μt.prod μK).prod (volume : Measure (Phase d)))
      (μt.prod (volume : Measure (Phase d)))
    exact hcomp
  intro n
  let k : Phase d → ℝ := phaseMollifier φ (δ n)
  have hkcont : Continuous k := by
    have hφcont : Continuous φ := hφ.1.1.continuous
    change Continuous (fun x : Phase d => (δ n).1⁻¹ ^ (2 * d) * φ ((δ n).1⁻¹ • x))
    fun_prop
  have hk : AEStronglyMeasurable
      (fun z : (ℝ × Phase d) × Phase d => k z.2)
      ((μt.prod μK).prod (volume : Measure (Phase d))) := by
    exact (hkcont.measurable.comp measurable_snd).aestronglyMeasurable
  have hGpull : AEStronglyMeasurable
      (fun z : (ℝ × Phase d) × Phase d => G (z.1.1, z.1.2 - z.2))
      ((μt.prod μK).prod (volume : Measure (Phase d))) := by
    have h := hG.comp_quasiMeasurePreserving hpull
    exact h
  have hintegrand : AEStronglyMeasurable
      (fun z : (ℝ × Phase d) × Phase d => k z.2 • G (z.1.1, z.1.2 - z.2))
      ((μt.prod μK).prod (volume : Measure (Phase d))) := hk.smul hGpull
  have hconv : AEStronglyMeasurable
      (fun z : ℝ × Phase d => ∫ y, k y • G (z.1, z.2 - y) ∂(volume : Measure (Phase d)))
      (μt.prod μK) := hintegrand.integral_prod_right'
  have hgradTime := GKEK.Internal.Cauchy.lionsSpacetimePhaseMollifyGradP
    T u G hweak φ hφ (δ n)
  have htime : QuasiMeasurePreserving Prod.fst (μt.prod μK) μt :=
    Measure.quasiMeasurePreserving_fst
  have hgradAE :
      (fun z => GKEK.gradP (fun y => spacetimePhaseMollify φ (δ n) u y.1 y.2) z) =ᵐ[
        μt.prod μK]
      (fun z => ∫ y, k y • G (z.1, z.2 - y) ∂(volume : Measure (Phase d))) := by
    have hgood := htime.ae hgradTime
    filter_upwards [hgood] with z hz
    simpa [k] using hz z.2
  have hresult := hconv.congr hgradAE.symm
  simpa [μt, μK] using hresult

private theorem lionsL2ForcePairingMollifiedGradientMemLp {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U)
    (u : ℝ → Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hU : MemLp (Function.uncurry u) 2
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) (Function.uncurry u) G)
    (hG : MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : ℕ → {δ : ℝ // 0 < δ})
    (hδ : Tendsto (fun n => (δ n).1) atTop (𝓝 0))
    {K K' : Set (Phase d)} (hK : IsCompact K) (hK' : IsCompact K')
    (hKK' : K ⊆ interior K') :
    ∀ᶠ n in atTop, MemLp
      (GKEK.gradP (fun z => spacetimePhaseMollify φ (δ n)
        (Function.uncurry u) z.1 z.2)) 2
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) := by
  have hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable
      (GKEK.gradP (fun z => spacetimePhaseMollify φ (δ n)
        (Function.uncurry u) z.1 z.2))
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) := by
    filter_upwards [] with n
    exact lionsL2ForcePairingMollifiedGradientAEMeasurable
      T (Function.uncurry u) G hweak φ hφ δ hK n
  exact lionsL2ForcePairingMollifiedGradientMemLpOfMeasurable
    U ε T hε hT hLip u G hU hweak hG φ hφ δ hδ hK hK' hKK' hmeas

private theorem lionsL2ForcePairingGradChiContinuous {d : ℕ}
    (χ : Phase d → ℝ) (hχ : ContDiff ℝ ∞ χ) :
    Continuous (fun x : Phase d =>
      GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0,x)) := by
  have hF : ContDiff ℝ 0 (fun y : Phase d × Phase d => fderiv ℝ χ y.1 y.2) :=
    hχ.contDiff_fderiv_apply (m := 0) (by norm_num)
  have hdir (i : Fin d) : Continuous (fun x : Phase d =>
      fderiv ℝ χ x (Phase.mk 0 (EuclideanSpace.single i 1))) := by
    have hmap : ContDiff ℝ 0 (fun x : Phase d =>
        (x, Phase.mk 0 (EuclideanSpace.single i 1))) := by fun_prop
    exact (hF.comp hmap).continuous
  apply (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
  apply continuous_pi
  intro i
  have hcoord (x : Phase d) :
      GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0,x) i =
        fderiv ℝ χ x (Phase.mk 0 (EuclideanSpace.single i 1)) := by
    have hsplit := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
      χ (hχ.of_le (by norm_num)) x 0 (EuclideanSpace.single i 1)
    have hsplit' : fderiv ℝ χ x (Phase.mk 0 (EuclideanSpace.single i 1)) =
        inner ℝ (EuclideanSpace.single i 1)
          (GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0,x)) := by
      simpa using hsplit
    calc
      GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0,x) i =
          inner ℝ (EuclideanSpace.single i 1)
            (GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0,x)) := by
              rw [EuclideanSpace.inner_single_left]
              simp
      _ = fderiv ℝ χ x (Phase.mk 0 (EuclideanSpace.single i 1)) := hsplit'.symm
  exact (hdir i).congr fun x => (hcoord x).symm

private theorem lionsL2ForcePairingGradChiSupport {d : ℕ}
    (χ : Phase d → ℝ) (hχ : ContDiff ℝ ∞ χ) :
    tsupport (fun x : Phase d =>
      GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0,x)) ⊆ tsupport χ := by
  change closure (Function.support (fun x : Phase d =>
    GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0,x))) ⊆ tsupport χ
  apply closure_minimal
  · intro x hx
    by_contra hxχ
    have hfd : fderiv ℝ χ x = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hxχ
    have hgrad : GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0,x) = 0 := by
      ext i
      have hcoord : GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0,x) i =
          fderiv ℝ χ x (Phase.mk 0 (EuclideanSpace.single i 1)) := by
        have hsplit := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
          χ (hχ.of_le (by norm_num)) x 0 (EuclideanSpace.single i 1)
        have hsplit' : fderiv ℝ χ x (Phase.mk 0 (EuclideanSpace.single i 1)) =
            inner ℝ (EuclideanSpace.single i 1)
              (GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0,x)) := by
          simpa using hsplit
        calc
          GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0,x) i =
              inner ℝ (EuclideanSpace.single i 1)
                (GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0,x)) := by
                  rw [EuclideanSpace.inner_single_left]
                  simp
          _ = fderiv ℝ χ x (Phase.mk 0 (EuclideanSpace.single i 1)) := hsplit'.symm
      rw [hcoord, hfd]
      simp
    exact (Function.mem_support.mp hx) hgrad
  · exact isClosed_tsupport (f := χ)

private theorem lionsL2ForcePairingCompactCoefficients {d : ℕ}
    (χ : Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ)
    (K : Set (Phase d)) (hK : IsCompact K) :
    ∃ Mχ Mc Mp : ℝ, 0 ≤ Mχ ∧ 0 ≤ Mc ∧ 0 ≤ Mp ∧
      (∀ x ∈ K, |χ x| ≤ Mχ) ∧
      (∀ x ∈ K, ‖GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0,x)‖ ≤ Mc) ∧
      (∀ x ∈ K, ‖x.p‖ ≤ Mp) := by
  have hgradCont := lionsL2ForcePairingGradChiContinuous χ hχ.1
  have hχc : Continuous (fun x : Phase d => |χ x|) :=
    (continuous_abs.comp hχ.1.continuous)
  have hpc : Continuous (fun x : Phase d => ‖x.p‖) := by
    have hp : Continuous (fun x : Phase d => x.p) := by
      change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).2)
      exact continuous_snd.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d))
    exact continuous_norm.comp hp
  obtain ⟨Bχ, hBχ⟩ := hK.exists_bound_of_continuousOn hχc.continuousOn
  obtain ⟨Bc, hBc⟩ := hK.exists_bound_of_continuousOn
    (continuous_norm.comp hgradCont).continuousOn
  obtain ⟨Bp, hBp⟩ := hK.exists_bound_of_continuousOn hpc.continuousOn
  let Mχ := max Bχ 0
  let Mc := max Bc 0
  let Mp := max Bp 0
  refine ⟨Mχ, Mc, Mp, le_max_right _ _, le_max_right _ _, le_max_right _ _, ?_, ?_, ?_⟩
  · intro x hx
    have h : |χ x| ≤ Bχ := by
      simpa [Real.norm_eq_abs, abs_abs] using hBχ x hx
    exact h.trans (le_max_left _ _)
  · intro x hx
    have h : ‖GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0,x)‖ ≤ Bc := by
      simpa using hBc x hx
    exact h.trans (le_max_left _ _)
  · intro x hx
    have h : ‖x.p‖ ≤ Bp := by simpa using hBp x hx
    exact h.trans (le_max_left _ _)

private theorem lionsL2ForcePairingCandidateLocalBound {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (χ : Phase d → ℝ) (hχ : IsPhaseTest χ) (β : ℝ → ℝ)
    (hβ : ContDiff ℝ 2 β) (hβ0 : deriv β 0 = 0)
    (hβ₂ : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1)
    {K : Set (Phase d)} (Mχ Mc Mp : ℝ) (hMχ : 0 ≤ Mχ) (hMc : 0 ≤ Mc) (hMp : 0 ≤ Mp)
    (hχK : ∀ x ∈ K, |χ x| ≤ Mχ)
    (hcK : ∀ x ∈ K,
      ‖GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0,x)‖ ≤ Mc)
    (hpK : ∀ x ∈ K, ‖x.p‖ ≤ Mp)
    (hK : IsCompact K)
    (v : ℝ × Phase d → ℝ) (gradδ : ℝ × Phase d → Pos d)
    (hv : MemLp v 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)))
    (hg : MemLp gradδ 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)))
    (hvaem : AEStronglyMeasurable v
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)))
    (hgaem : AEStronglyMeasurable gradδ
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict K))) :
    let Q : ℝ × Phase d → Pos d := fun z =>
      (χ z.2 * GKEK.gibbsDensity U ε z.2 * deriv (deriv β) (v z)) • gradδ z +
        (deriv β (v z) * GKEK.gibbsDensity U ε z.2) •
          GKEK.gradP (fun y => χ y.2) z -
        (ε⁻¹ * χ z.2 * deriv β (v z) * GKEK.gibbsDensity U ε z.2) • z.2.p
    MemLp Q 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) ∧
      (eLpNorm Q 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K))).toReal ≤
        (Mχ + Mc + ε⁻¹ * Mχ * Mp) *
          ((eLpNorm gradδ 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K))).toReal +
            (eLpNorm v 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K))).toReal) := by
  classical
  dsimp
  let μ : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (volume.restrict K)
  let Q : ℝ × Phase d → Pos d := fun z =>
    (χ z.2 * GKEK.gibbsDensity U ε z.2 * deriv (deriv β) (v z)) • gradδ z +
      (deriv β (v z) * GKEK.gibbsDensity U ε z.2) •
        GKEK.gradP (fun y => χ y.2) z -
      (ε⁻¹ * χ z.2 * deriv β (v z) * GKEK.gibbsDensity U ε z.2) • z.2.p
  have hρcont : Continuous (GKEK.gibbsDensity U ε) := by
    have hham : Continuous (GKEK.ham U) := by
      have hU : Continuous U := hLip.continuous
      have hq : Continuous (fun x : Phase d => x.q) := by
        change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
        exact continuous_fst.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d))
      have hp : Continuous (fun x : Phase d => x.p) := by
        change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).2)
        exact continuous_snd.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d))
      change Continuous (fun x : Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
      exact (hU.comp hq).add ((continuous_norm.comp hp).pow 2 |>.div_const 2)
    change Continuous (fun x : Phase d => Real.exp (-GKEK.ham U x / ε))
    exact Real.continuous_exp.comp ((continuous_neg.comp hham).div_const ε)
  have hβcont : Continuous (deriv β) := hβ.continuous_deriv (by norm_num)
  have hβ₂cont : Continuous (deriv (deriv β)) := by
    have hβ' : ContDiff ℝ 1 (deriv β) :=
      (contDiff_succ_iff_deriv (n := 1)).mp hβ |>.2.2
    exact hβ'.continuous_deriv (by norm_num)
  have hχaem : AEStronglyMeasurable (fun z : ℝ × Phase d => χ z.2) μ := by
    exact (hχ.1.continuous.measurable.comp measurable_snd).aestronglyMeasurable
  have hρaem : AEStronglyMeasurable (fun z : ℝ × Phase d =>
      GKEK.gibbsDensity U ε z.2) μ :=
    (hρcont.measurable.comp measurable_snd).aestronglyMeasurable
  have hβaem : AEStronglyMeasurable (fun z => deriv β (v z)) μ :=
    hβcont.comp_aestronglyMeasurable hvaem
  have hβ₂aem : AEStronglyMeasurable (fun z => deriv (deriv β) (v z)) μ :=
    hβ₂cont.comp_aestronglyMeasurable hvaem
  have hgradχcont : Continuous (fun z : ℝ × Phase d =>
      GKEK.gradP (fun y => χ y.2) z) := by
    have hc := lionsL2ForcePairingGradChiContinuous χ (by exact hχ.1)
    convert hc.comp continuous_snd using 1
    funext z
    simp [GKEK.gradP]
  have hgradχaem : AEStronglyMeasurable
      (fun z : ℝ × Phase d => GKEK.gradP (fun y => χ y.2) z) μ :=
    hgradχcont.measurable.aestronglyMeasurable
  have hpcont : Continuous (fun z : ℝ × Phase d => z.2.p) := by
    have hp : Continuous (fun x : Phase d => x.p) := by
      change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).2)
      exact continuous_snd.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d))
    exact hp.comp continuous_snd
  have hpaem : AEStronglyMeasurable (fun z : ℝ × Phase d => z.2.p) μ :=
    hpcont.aestronglyMeasurable
  have hQmeas : AEStronglyMeasurable Q μ := by
    have h₁ : AEStronglyMeasurable
        (fun z => (χ z.2 * GKEK.gibbsDensity U ε z.2 * deriv (deriv β) (v z)) •
          gradδ z) μ := by
      exact ((hχaem.mul hρaem).mul hβ₂aem).smul hgaem
    have h₂ : AEStronglyMeasurable
        (fun z => (deriv β (v z) * GKEK.gibbsDensity U ε z.2) •
          GKEK.gradP (fun y => χ y.2) z) μ := by
      exact (hβaem.mul hρaem).smul hgradχaem
    have h₃ : AEStronglyMeasurable
        (fun z => (ε⁻¹ * χ z.2 * deriv β (v z) * GKEK.gibbsDensity U ε z.2) • z.2.p) μ := by
      have hcoef : AEStronglyMeasurable
          (fun z => ε⁻¹ * χ z.2 * deriv β (v z) * GKEK.gibbsDensity U ε z.2) μ := by
        simpa [mul_assoc] using (((hχaem.mul hβaem).mul hρaem).const_mul ε⁻¹)
      convert hcoef.smul hpaem using 1
    change AEStronglyMeasurable (fun z =>
      (χ z.2 * GKEK.gibbsDensity U ε z.2 * deriv (deriv β) (v z)) • gradδ z +
        (deriv β (v z) * GKEK.gibbsDensity U ε z.2) •
          GKEK.gradP (fun y => χ y.2) z -
        (ε⁻¹ * χ z.2 * deriv β (v z) * GKEK.gibbsDensity U ε z.2) • z.2.p) μ
    exact (h₁.add h₂).sub h₃
  have hmajor : MemLp (fun z : ℝ × Phase d =>
      (Mχ + Mc + ε⁻¹ * Mχ * Mp) * (‖gradδ z‖ + |v z|)) 2 μ := by
    have hscalar : MemLp (fun z : ℝ × Phase d => ‖gradδ z‖ + |v z|) 2 μ :=
      hg.norm.add hv.abs
    have hcoef : 0 ≤ Mχ + Mc + ε⁻¹ * Mχ * Mp := by positivity
    have hfun : (fun z : ℝ × Phase d =>
        (Mχ + Mc + ε⁻¹ * Mχ * Mp) * (‖gradδ z‖ + |v z|)) =
          (Mχ + Mc + ε⁻¹ * Mχ * Mp) •
            (fun z => ‖gradδ z‖ + |v z|) := by
      funext z
      simp [smul_eq_mul]
    rw [hfun]
    exact hscalar.const_smul _
  have hKae : ∀ᵐ z ∂μ, z.2 ∈ K := by
    have hμeq : μ = (volume : Measure (ℝ × Phase d)).restrict (Ioo 0 T ×ˢ K) := by
      dsimp [μ]
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ (Phase d)]
    rw [hμeq]
    filter_upwards [ae_restrict_mem (isOpen_Ioo.measurableSet.prod hK.measurableSet)]
      with z hz
    exact hz.2
  have hbound : ∀ᵐ z ∂μ, ‖Q z‖ ≤
      (Mχ + Mc + ε⁻¹ * Mχ * Mp) * (‖gradδ z‖ + |v z|) := by
    filter_upwards [hKae] with z hx
    have hρ0 : 0 ≤ GKEK.gibbsDensity U ε z.2 := le_of_lt (Real.exp_pos _)
    have hρ1 := lionsL2ForcePairingGibbsDensityLeOne U ε hε hU0 z.2
    have hb := lionsL2ForcePairingBetaPrimeBound β hβ hβ0 hβ₂ (v z)
    have hβ₂₀ := (hβ₂ (v z)).1
    have hβ₂₁ := (hβ₂ (v z)).2
    have hχz := hχK z.2 hx
    have hcz : ‖GKEK.gradP (fun y => χ y.2) z‖ ≤ Mc := by
      simpa [GKEK.gradP] using hcK z.2 hx
    have hpz := hpK z.2 hx
    have hpoint := lionsL2ForcePairingFormulaPointwiseBound ε hε
      (GKEK.gibbsDensity U ε z.2) (deriv (deriv β) (v z)) (deriv β (v z))
      (χ z.2) (v z) (gradδ z) (GKEK.gradP (fun y => χ y.2) z) z.2.p
      Mχ Mc Mp hMχ hMc hMp hρ0 hρ1 hβ₂₀ hβ₂₁ hb hχz hcz hpz
    simpa [Q, GKEK.gradP, smul_eq_mul] using hpoint
  have hQ : MemLp Q 2 μ := hmajor.mono' hQmeas hbound
  have hnorm := lionsL2ForcePairingMemLpNormBound
    (Mχ + Mc + ε⁻¹ * Mχ * Mp) (by positivity) v gradδ Q hv hg hQ hbound
  exact ⟨by simpa [μ, Q] using hQ, by simpa [μ, Q] using hnorm⟩

private theorem lionsL2ForcePairingPhasePLineCoord {d : ℕ}
    (i : Fin d) (x : Phase d) (s : ℝ) :
    Phase.mk x.q (x.p + s • EuclideanSpace.single i 1) =
      x + s • Phase.mk 0 (EuclideanSpace.single i 1) := by
  apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
  apply Prod.ext <;>
    simp [Phase.mk, Phase.q, Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul]

private theorem lionsL2ForcePairingSmoothGradPComponent {d : ℕ}
    (f : ℝ × Phase d → ℝ) (t : ℝ) (g : Phase d → ℝ)
    (hfg : ∀ x, f (t,x) = g x) (hg : ContDiff ℝ 1 g)
    (x : Phase d) (i : Fin d) :
    GKEK.gradP f (t,x) i =
      fderiv ℝ g x (Phase.mk 0 (EuclideanSpace.single i 1)) := by
  have hsplit := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
    g hg x 0 (EuclideanSpace.single i 1)
  have hsplit' : fderiv ℝ g x (Phase.mk 0 (EuclideanSpace.single i 1)) =
      inner ℝ (EuclideanSpace.single i 1) (GKEK.gradP f (t,x)) := by
    have hgradEq : GKEK.gradP (fun z : ℝ × Phase d => g z.2) (0,x) =
        GKEK.gradP f (t,x) := by
      unfold GKEK.gradP
      congr 1
      funext p
      simpa using (hfg (Phase.mk x.q p)).symm
    rw [← hgradEq]
    simpa using hsplit
  calc
    GKEK.gradP f (t,x) i =
        inner ℝ (EuclideanSpace.single i 1) (GKEK.gradP f (t,x)) := by
          rw [EuclideanSpace.inner_single_left]
          simp
    _ = fderiv ℝ g x (Phase.mk 0 (EuclideanSpace.single i 1)) := hsplit'.symm

private theorem lionsL2ForcePairingGibbsDensityPLine {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (i : Fin d) (x : Phase d) :
    HasDerivAt (fun s : ℝ => GKEK.gibbsDensity U ε
      (x + s • Phase.mk 0 (EuclideanSpace.single i 1)))
      (GKEK.gibbsDensity U ε x * (-1 / ε) * x.p i) 0 := by
  let e : Pos d := EuclideanSpace.single i 1
  have hpPath : HasDerivAt (fun s : ℝ => x.p + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.p
  have hkin : HasDerivAt (fun s : ℝ => ‖x.p + s • e‖ ^ 2 / 2)
      (inner ℝ x.p e) 0 := by
    have h := hpPath.norm_sq.div_const (2 : ℝ)
    simpa [e, EuclideanSpace.inner_single_right] using h
  have hcoord := lionsL2ForcePairingPhasePLineCoord i x
  have hhamPath : (fun s : ℝ => GKEK.ham U (x + s • Phase.mk 0 e)) =
      fun s => U x.q + ‖x.p + s • e‖ ^ 2 / 2 := by
    funext s
    rw [← hcoord s]
    simp [GKEK.ham, Phase.mk, Phase.q, Phase.p, e]
  have hham : HasDerivAt (fun s : ℝ => GKEK.ham U
      (x + s • Phase.mk 0 e)) (inner ℝ x.p e) 0 := by
    exact (hkin.const_add (U x.q)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => congrFun hhamPath s)
  have hneg : HasDerivAt (fun r : ℝ => -r / ε) (-1 / ε)
      (GKEK.ham U x) := by
    simpa using (hasDerivAt_id (GKEK.ham U x)).neg.div_const ε
  have hexp : HasDerivAt (fun r : ℝ => Real.exp (-r / ε))
      (GKEK.gibbsDensity U ε x * (-1 / ε)) (GKEK.ham U x) := by
    have h := (Real.hasDerivAt_exp (-GKEK.ham U x / ε)).comp
      (GKEK.ham U x) hneg
    simpa [GKEK.gibbsDensity, Function.comp_def, mul_comm] using h
  have hexp0 : HasDerivAt (fun r : ℝ => Real.exp (-r / ε))
      (GKEK.gibbsDensity U ε x * (-1 / ε))
      (GKEK.ham U (x + (0 : ℝ) • Phase.mk 0 e)) := by
    simpa using hexp
  have h := hexp0.comp 0 hham
  have h' : HasDerivAt (fun s : ℝ => GKEK.gibbsDensity U ε
      (x + s • Phase.mk 0 e))
      (GKEK.gibbsDensity U ε x * (-1 / ε) * inner ℝ x.p e) 0 := by
    simpa [GKEK.gibbsDensity, Function.comp_def] using h
  have hinner : inner ℝ x.p e = x.p i := by
    simp [e, EuclideanSpace.inner_single_right]
  rw [hinner] at h'
  exact h'

set_option linter.style.haveILetI false in
private theorem lionsL2ForcePairingSmoothProductDerivative {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ)
    (χ : Phase d → ℝ) (hχ : ContDiff ℝ 1 χ)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (f : Phase d → ℝ) (hf : ContDiff ℝ ∞ f)
    (x : Phase d) (i : Fin d) :
    HasDerivAt
      (fun s : ℝ => χ (x + s • Phase.mk 0 (EuclideanSpace.single i 1)) *
        deriv β (f (x + s • Phase.mk 0 (EuclideanSpace.single i 1))) *
        GKEK.gibbsDensity U ε (x + s • Phase.mk 0 (EuclideanSpace.single i 1)))
      ((χ x * GKEK.gibbsDensity U ε x * deriv (deriv β) (f x)) *
          GKEK.gradP (fun z : ℝ × Phase d => f z.2) (0,x) i +
        (deriv β (f x) * GKEK.gibbsDensity U ε x) *
          GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0,x) i -
        (ε⁻¹ * χ x * deriv β (f x) * GKEK.gibbsDensity U ε x) * x.p i) 0 := by
  let v : Phase d := Phase.mk 0 (EuclideanSpace.single i 1)
  letI instCauchyL2ForcePairingBoundedPhaseSmul : IsBoundedSMul ℝ (Phase d) :=
    IsBoundedSMul.of_norm_smul_le NormedSpace.norm_smul_le
  letI instCauchyL2ForcePairingContinuousPhaseSmul : ContinuousSMul ℝ (Phase d) :=
    IsBoundedSMul.continuousSMul
  have hpath : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hχpath : HasDerivAt (fun s : ℝ => χ (x + s • v))
      (GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0,x) i) 0 := by
    have h := (hχ.differentiable (by norm_num)).differentiableAt.hasFDerivAt
      |>.comp_hasDerivAt 0 hpath
    have hc := lionsL2ForcePairingSmoothGradPComponent
      (fun z : ℝ × Phase d => χ z.2) 0 χ (by intro y; rfl)
      (hχ.of_le (by norm_num)) x i
    have h' : HasDerivAt (fun s : ℝ => χ (x + s • v))
        (fderiv ℝ χ x v) 0 := by simpa [Function.comp_def] using h
    simpa [v] using h'.congr_deriv hc.symm
  have hfpath : HasDerivAt (fun s : ℝ => f (x + s • v))
      (GKEK.gradP (fun z : ℝ × Phase d => f z.2) (0,x) i) 0 := by
    have h := (hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt
      |>.comp_hasDerivAt 0 hpath
    have hc := lionsL2ForcePairingSmoothGradPComponent
      (fun z : ℝ × Phase d => f z.2) 0 f (by intro y; rfl)
      (hf.of_le (by norm_num)) x i
    have h' : HasDerivAt (fun s : ℝ => f (x + s • v))
        (fderiv ℝ f x v) 0 := by simpa [Function.comp_def] using h
    simpa [v] using h'.congr_deriv hc.symm
  have hβpath : HasDerivAt (fun s : ℝ => deriv β (f (x + s • v)))
      (deriv (deriv β) (f x) *
        GKEK.gradP (fun z : ℝ × Phase d => f z.2) (0,x) i) 0 := by
    have houter : HasDerivAt (deriv β)
        (deriv (deriv β) (f x)) (f x) :=
      (hβ.differentiable_deriv_two (f x)).hasDerivAt
    have houter0 : HasDerivAt (deriv β) (deriv (deriv β) (f x))
        (f (x + (0 : ℝ) • v)) := by simpa using houter
    exact houter0.comp 0 hfpath
  have hρpath := lionsL2ForcePairingGibbsDensityPLine U ε i x
  let D : ℝ := (GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0,x) i *
      deriv β (f x) + χ x * (deriv (deriv β) (f x) *
        GKEK.gradP (fun z : ℝ × Phase d => f z.2) (0,x) i)) *
      GKEK.gibbsDensity U ε x +
      (χ x * deriv β (f x)) *
        (GKEK.gibbsDensity U ε x * (-1 / ε) * x.p i)
  have hprod := (hχpath.mul hβpath).mul hρpath
  have hprodD : HasDerivAt
      (((fun s : ℝ => χ (x + s • v)) *
        (fun s => deriv β (f (x + s • v)))) *
        (fun s => GKEK.gibbsDensity U ε (x + s • v))) D 0 := by
    simpa [D, v] using hprod
  have hderiv : D =
      (χ x * GKEK.gibbsDensity U ε x * deriv (deriv β) (f x)) *
          GKEK.gradP (fun z : ℝ × Phase d => f z.2) (0,x) i +
        (deriv β (f x) * GKEK.gibbsDensity U ε x) *
          GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0,x) i -
        (ε⁻¹ * χ x * deriv β (f x) * GKEK.gibbsDensity U ε x) * x.p i := by
    dsimp [D]
    ring
  have hfinal := hprodD.congr_deriv hderiv
  convert hfinal using 1

private theorem lionsL2ForcePairingSupportedLocallyMemLp {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (T : ℝ) (K : Set (Phase d)) (hK : IsCompact K)
    (f : ℝ × Phase d → E)
    (hf : MemLp f 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)))
    (hzero : ∀ z, z.2 ∉ K → f z = 0) :
    GKEK.LocallyMemLpOn volume (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) f := by
  classical
  intro L hL hLD
  let S : Set (ℝ × Phase d) := L ∩ (Set.univ ×ˢ K)
  have hSclosed : IsClosed S := by
    exact hL.isClosed.inter (isClosed_univ.prod hK.isClosed)
  have hScompact : IsCompact S := hL.inter_right (isClosed_univ.prod hK.isClosed)
  have hSmeas : MeasurableSet S := hScompact.measurableSet
  have hSsubset : S ⊆ Ioo 0 T ×ˢ K := by
    rintro z ⟨hzL, -, hzK⟩
    exact ⟨(hLD hzL).1, hzK⟩
  have hμeq : (volume.restrict (Ioo 0 T)).prod (volume.restrict K) =
      (volume : Measure (ℝ × Phase d)).restrict (Ioo 0 T ×ˢ K) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ (Phase d)]
  have hSle : (volume : Measure (ℝ × Phase d)).restrict S ≤
      (volume : Measure (ℝ × Phase d)).restrict (Ioo 0 T ×ˢ K) :=
    Measure.restrict_mono hSsubset le_rfl
  have hfS : MemLp f 2 ((volume : Measure (ℝ × Phase d)).restrict S) := by
    have hf' : MemLp f 2 ((volume : Measure (ℝ × Phase d)).restrict
        (Ioo 0 T ×ˢ K)) := by
      rw [← hμeq]
      exact hf
    exact hf'.mono_measure hSle
  have hind : MemLp (S.indicator f) 2 (volume : Measure (ℝ × Phase d)) :=
    (memLp_indicator_iff_restrict hSmeas.nullMeasurableSet).2 hfS
  have hindL : MemLp (S.indicator f) 2 ((volume : Measure (ℝ × Phase d)).restrict L) :=
    hind.mono_measure Measure.restrict_le_self
  have heq : f =ᵐ[(volume : Measure (ℝ × Phase d)).restrict L] S.indicator f := by
    filter_upwards [ae_restrict_mem hL.measurableSet] with z hzL
    by_cases hzK : z.2 ∈ K
    · have hzS : z ∈ S := ⟨hzL, Set.mem_univ _, hzK⟩
      simp [S, hzS]
    · simp [S, hzK, hzero z hzK]
  exact (memLp_congr_ae heq).2 hindL

private theorem lionsL2ForcePairingLocallyMemLpToLocallyIntegrable {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set (ℝ × Phase d)) (hD : IsOpen D) (f : ℝ × Phase d → E)
    (hf : GKEK.LocallyMemLpOn volume D f) :
    LocallyIntegrableOn f D (volume.prod volume) := by
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  have hfinite : IsFiniteMeasure ((volume : Measure (ℝ × Phase d)).restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_ne_top
  exact @MeasureTheory.MemLp.integrable (ℝ × Phase d) E _ _ inferInstance inferInstance
    2 (by norm_num) f hfinite (hf K hK hKD)

private theorem lionsL2ForcePairingPartialEqLineDeriv {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d)
    (z : ℝ × Phase d) :
    GKEK.spacetimeMomentumPartial ψ i z =
      lineDeriv ℝ ψ z (0, Phase.mk 0 (EuclideanSpace.single i 1)) := by
  let e : Pos d := EuclideanSpace.single i 1
  let slice : Pos d → ℝ := fun p => ψ (z.1, Phase.mk z.2.q p)
  let direction : ℝ × Phase d := (0, Phase.mk 0 e)
  have hphase : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk z.2.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hmap : ContDiff ℝ ∞ (fun p : Pos d => (z.1, Phase.mk z.2.q p)) :=
    contDiff_const.prodMk hphase
  have hsliceCD : ContDiff ℝ ∞ slice := hψ.comp hmap
  have hslice : DifferentiableAt ℝ slice z.2.p :=
    (hsliceCD.differentiable (by simp)).differentiableAt
  have hcurve : HasDerivAt (fun t : ℝ => z.2.p + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z.2.p
  have hslice0 : z.2.p + (0 : ℝ) • e = z.2.p := by simp
  have hslice' : DifferentiableAt ℝ slice (z.2.p + (0 : ℝ) • e) := by
    simpa only [hslice0] using hslice
  have hcomp := hslice'.hasFDerivAt.comp_hasDerivAt 0 hcurve
  have hpath (t : ℝ) :
      z + t • direction = (z.1, Phase.mk z.2.q (z.2.p + t • e)) := by
    apply Prod.ext
    · simp [direction]
    · apply (WithLp.equiv 2 (Pos d × Pos d)).injective
      apply Prod.ext <;> simp [direction, Phase.mk, Phase.q, Phase.p, e,
        WithLp.ofLp_add, WithLp.ofLp_smul]
  have hline : HasDerivAt (fun t : ℝ => ψ (z + t • direction))
      (fderiv ℝ slice z.2.p e) 0 := by
    convert hcomp using 1
    · funext t
      exact congrArg ψ (hpath t)
    · simp
  change fderiv ℝ slice z.2.p e = _
  rw [← hline.deriv]
  rfl

private theorem lionsL2ForcePairingPhaseVolumeIsAddHaar {d : ℕ} :
    MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure (Phase d)) := by
  have hmp : MeasurePreserving (WithLp.toLp 2) (volume.prod volume)
      (volume : Measure (WithLp 2 (Pos d × Pos d))) := by
    change MeasurePreserving (WithLp.toLp 2)
      (volume : Measure (Pos d × Pos d)) volume
    simpa only [← Measure.volume_eq_prod] using
      (WithLp.volume_preserving_toLp (Pos d) (Pos d))
  rw [← hmp.map_eq]
  exact ContinuousLinearEquiv.isAddHaarMeasure_map
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm)
    (volume.prod volume)

set_option linter.style.haveILetI false in
private theorem lionsL2ForcePairingWeakProduct {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ)
    {K : Set (Phase d)} (hK : IsCompact K)
    (χ : Phase d → ℝ) (hχ : IsPhaseTest χ) (hχK : tsupport χ ⊆ K)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (u : ℝ → Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) (Function.uncurry u) G)
    (uδ : ℝ × Phase d → ℝ) (gradδ : ℝ × Phase d → Pos d)
    (huδ : uδ = fun z => spacetimePhaseMollify φ δ (Function.uncurry u) z.1 z.2)
    (Q : ℝ × Phase d → Pos d)
    (hvK : MemLp (fun z => χ z.2 * deriv β (uδ z) *
      GKEK.gibbsDensity U ε z.2) 2
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)))
    (hQK : MemLp Q 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)))
    (hQformula : ∀ z, Q z =
      (χ z.2 * GKEK.gibbsDensity U ε z.2 * deriv (deriv β) (uδ z)) • gradδ z +
        (deriv β (uδ z) * GKEK.gibbsDensity U ε z.2) •
          GKEK.gradP (fun y => χ y.2) z -
        (ε⁻¹ * χ z.2 * deriv β (uδ z) * GKEK.gibbsDensity U ε z.2) • z.2.p)
    (hgradδ : ∀ z, gradδ z = GKEK.gradP uδ z) :
    GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ (Set.univ : Set (Phase d)))
      (fun z => χ z.2 * deriv β (uδ z) * GKEK.gibbsDensity U ε z.2) Q := by
  classical
  let D : Set (ℝ × Phase d) := Ioo 0 T ×ˢ (Set.univ : Set (Phase d))
  let μK := (volume.restrict (Ioo 0 T)).prod (volume.restrict K)
  let v : ℝ × Phase d → ℝ := fun z =>
    χ z.2 * deriv β (uδ z) * GKEK.gibbsDensity U ε z.2
  have hgradχsupport : tsupport (fun x : Phase d =>
      GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0,x)) ⊆ K :=
    (lionsL2ForcePairingGradChiSupport χ hχ.1).trans hχK
  have hvzero : ∀ z, z.2 ∉ K → v z = 0 := by
    intro z hz
    have hχzero : χ z.2 = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => hz (hχK ht))
    simp [v, hχzero]
  have hQzero : ∀ z, z.2 ∉ K → Q z = 0 := by
    intro z hz
    have hχzero : χ z.2 = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => hz (hχK ht))
    have hgradχzero : GKEK.gradP (fun y => χ y.2) z = 0 := by
      have hx : z.2 ∉ tsupport (fun x : Phase d =>
          GKEK.gradP (fun y => χ y.2) (0,x)) := fun ht => hz (hgradχsupport ht)
      have hzero : (fun x : Phase d =>
          GKEK.gradP (fun y => χ y.2) (0,x)) z.2 = 0 := by
        exact @image_eq_zero_of_notMem_tsupport (Phase d) (Pos d) _ _
          (fun x : Phase d => GKEK.gradP (fun y => χ y.2) (0,x)) z.2 hx
      have hzero' : GKEK.gradP (fun y => χ y.2) (0,z.2) = 0 := hzero
      have htime : GKEK.gradP (fun y => χ y.2) z =
          GKEK.gradP (fun y => χ y.2) (0,z.2) := by
        ext i
        rfl
      rw [htime, hzero']
    rw [hQformula z, hχzero, hgradχzero]
    simp
  have hvLoc : GKEK.LocallyMemLpOn volume D v :=
    lionsL2ForcePairingSupportedLocallyMemLp T K hK v (by simpa [v] using hvK) hvzero
  have hQLoc : GKEK.LocallyMemLpOn volume D Q :=
    lionsL2ForcePairingSupportedLocallyMemLp T K hK Q hQK hQzero
  have hvInt := lionsL2ForcePairingLocallyMemLpToLocallyIntegrable D
    (isOpen_Ioo.prod isOpen_univ) v hvLoc
  have hQInt := lionsL2ForcePairingLocallyMemLpToLocallyIntegrable D
    (isOpen_Ioo.prod isOpen_univ) Q hQLoc
  have hvAEM : AEStronglyMeasurable v (volume.restrict D) := hvInt.aestronglyMeasurable
  have hQAEM : AEStronglyMeasurable Q (volume.restrict D) := hQInt.aestronglyMeasurable
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  have huSpacetimeLoc := lionsL2ForcePairingLocallyMemLpToLocallyIntegrable D
    (isOpen_Ioo.prod isOpen_univ) (Function.uncurry u) hweak.2.2.1
  have huSlice := GKEK.Internal.Cauchy.aeLocallyIntegrableOnTimeSlice
    (Ioo 0 T) (Set.univ : Set (Phase d)) isOpen_Ioo isOpen_univ
    (Function.uncurry u) huSpacetimeLoc
  letI instCauchyL2ForcePairingTimeSliceFst : QuasiMeasurePreserving
      Prod.fst (μt.prod (volume : Measure (Phase d))) μt :=
    Measure.quasiMeasurePreserving_fst
  have huSliceSpacetime := instCauchyL2ForcePairingTimeSliceFst.ae huSlice
  have hmeasure : μt.prod (volume : Measure (Phase d)) =
      (volume : Measure (ℝ × Phase d)).restrict D := by
    dsimp [μt, D]
    rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod ℝ (Phase d)]
  have huSliceD : ∀ᵐ z ∂(volume.restrict D),
      LocallyIntegrableOn (fun x => (Function.uncurry u) (z.1,x))
        (Set.univ : Set (Phase d)) volume := by
    rw [← hmeasure]
    exact huSliceSpacetime
  let vGood : ℝ × Phase d → ℝ := fun z =>
    if h : LocallyIntegrableOn (fun x => (Function.uncurry u) (z.1,x))
      (Set.univ : Set (Phase d)) volume then v z else 0
  let QGood : ℝ × Phase d → Pos d := fun z =>
    if h : LocallyIntegrableOn (fun x => (Function.uncurry u) (z.1,x))
      (Set.univ : Set (Phase d)) volume then Q z else 0
  have hvGoodAE : vGood =ᵐ[volume.restrict D] v := by
    filter_upwards [huSliceD] with z hz
    change LocallyIntegrableOn (fun x => u z.1 x) (Set.univ : Set (Phase d)) volume at hz
    simp [vGood, hz]
  have hQGoodAE : QGood =ᵐ[volume.restrict D] Q := by
    filter_upwards [huSliceD] with z hz
    change LocallyIntegrableOn (fun x => u z.1 x) (Set.univ : Set (Phase d)) volume at hz
    simp [QGood, hz]
  have hvGoodInt : LocallyIntegrableOn vGood D (volume.prod volume) :=
    hvInt.congr hvGoodAE.symm
  have hQGoodInt : LocallyIntegrableOn QGood D (volume.prod volume) :=
    hQInt.congr hQGoodAE.symm
  have hcoordInt (i : Fin d) :
      LocallyIntegrableOn (fun z => QGood z i) D (volume.prod volume) := by
    let coord : Pos d →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have h := coord.locallyIntegrableOn_comp hQGoodInt
    change LocallyIntegrableOn (fun z : ℝ × Phase d => (QGood z).ofLp i)
      D (volume.prod volume) at h
    exact h
  letI instLionsL2ForcePairingPhaseHaar :
      MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure (Phase d)) :=
    lionsL2ForcePairingPhaseVolumeIsAddHaar
  letI instLionsL2ForcePairingSpacetimeHaar :
      MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure (ℝ × Phase d)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hline (i : Fin d) :
      TauCeti.HasWeakLineDerivOn (volume : Measure (ℝ × Phase d))
        ⟨D, isOpen_Ioo.prod isOpen_univ⟩ vGood (fun z => QGood z i)
        (0, Phase.mk 0 (EuclideanSpace.single i 1)) := by
    apply TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt hvGoodInt (hcoordInt i)
    intro z hz
    by_cases hslice : LocallyIntegrableOn
        (fun x => (Function.uncurry u) (z.1,x)) (Set.univ : Set (Phase d)) volume
    · have hsliceInt : LocallyIntegrable (fun x => (Function.uncurry u) (z.1,x)) volume :=
        locallyIntegrableOn_univ.mp hslice
      let f : Phase d → ℝ := fun x => spacetimePhaseMollify φ δ
        (Function.uncurry u) z.1 x
      have hsmooth := GKEK.Internal.Cauchy.lionsPhaseMollifyGradPFormula
        (fun x => (Function.uncurry u) (z.1,x)) hsliceInt φ hφ δ
      have hχ1 : ContDiff ℝ 1 χ := hχ.1.of_le (by norm_num)
      have hprod := lionsL2ForcePairingSmoothProductDerivative U ε χ hχ1 β hβ
        f hsmooth.1 z.2 i
      have hslice' : LocallyIntegrableOn (fun x => u z.1 x)
          (Set.univ : Set (Phase d)) volume := by
        simpa only [Function.uncurry_apply_pair] using hslice
      have heq : (fun s : ℝ => vGood
          (z + s • (0, Phase.mk 0 (EuclideanSpace.single i 1)))) =
          (fun s => χ (z.2 + s • Phase.mk 0 (EuclideanSpace.single i 1)) *
            deriv β (f (z.2 + s • Phase.mk 0 (EuclideanSpace.single i 1))) *
            GKEK.gibbsDensity U ε (z.2 + s • Phase.mk 0 (EuclideanSpace.single i 1))) := by
        funext s
        simp [vGood, v, huδ, hslice', f, Function.uncurry]
      have hprod' := hprod.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq heq)
      change HasDerivAt (fun s : ℝ => vGood
        (z + s • (0, Phase.mk 0 (EuclideanSpace.single i 1)))) (QGood z i) 0
      convert hprod' using 1
      · have hqGood : QGood z = Q z := by
          simp [QGood, Function.uncurry, hslice']
        rw [hqGood, hQformula z, hgradδ z]
        simp [f, huδ, GKEK.gradP, Phase.mk, Phase.q, Phase.p]
    · have hfun : (fun s : ℝ => vGood
          (z + s • (0, Phase.mk 0 (EuclideanSpace.single i 1)))) = fun _ => (0 : ℝ) := by
        have hsliceFalse : ¬LocallyIntegrableOn (fun x => u z.1 x)
            (Set.univ : Set (Phase d)) volume := by
          simpa only [Function.uncurry_apply_pair] using hslice
        funext s
        simp [vGood, Function.uncurry, hsliceFalse]
      change HasDerivAt (fun s : ℝ => vGood
        (z + s • (0, Phase.mk 0 (EuclideanSpace.single i 1)))) (QGood z i) 0
      rw [hfun]
      have hqGood : QGood z = 0 := by
        have hsliceFalse : ¬LocallyIntegrableOn (fun x => u z.1 x)
            (Set.univ : Set (Phase d)) volume := by
          simpa only [Function.uncurry_apply_pair] using hslice
        simp [QGood, Function.uncurry, hsliceFalse]
      rw [hqGood]
      exact hasDerivAt_const 0 0
  have htest (ψ : ℝ × Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
      (hψD : tsupport ψ ⊆ D) (i : Fin d) :
      ∫ z in D, v z * GKEK.spacetimeMomentumPartial ψ i z ∂(volume : Measure (ℝ × Phase d)) =
        -∫ z in D, Q z i * ψ z ∂(volume : Measure (ℝ × Phase d)) := by
    let ψD : 𝓓(⟨D, isOpen_Ioo.prod isOpen_univ⟩, ℝ) :=
      ⟨ψ, hψ.1, hψ.2, hψD⟩
    have hiff := TauCeti.hasWeakLineDerivOn_iff_testFunction
      (μ := volume) (Ω := ⟨D, isOpen_Ioo.prod isOpen_univ⟩)
      (u := vGood) (u' := fun z => QGood z i)
      (v := (0, Phase.mk 0 (EuclideanSpace.single i 1)))
    have hraw := hiff.1 (hline i)
    have hid := hraw.2.2.2 ψD
    have hvset : ∀ᵐ z ∂(volume : Measure (ℝ × Phase d)),
        z ∈ D → vGood z = v z := (ae_restrict_iff'
          (isOpen_Ioo.prod isOpen_univ).measurableSet).mp hvGoodAE
    have hQset : ∀ᵐ z ∂(volume : Measure (ℝ × Phase d)),
        z ∈ D → QGood z i = Q z i := by
      have hcoord : (fun z => QGood z i) =ᵐ[volume.restrict D]
          (fun z => Q z i) := hQGoodAE.mono fun z hz => congrArg (fun g : Pos d => g i) hz
      exact (ae_restrict_iff' (isOpen_Ioo.prod isOpen_univ).measurableSet).mp hcoord
    have hid' :
        ∫ z in D, lineDeriv ℝ ψ z
          (0, Phase.mk 0 (EuclideanSpace.single i 1)) * vGood z ∂volume =
          -∫ z in D, ψ z * QGood z i ∂volume := by
      calc
        ∫ z in D, lineDeriv ℝ ψ z
            (0, Phase.mk 0 (EuclideanSpace.single i 1)) * vGood z ∂volume =
            ∫ z in D, lineDeriv ℝ (ψD : ℝ × Phase d → ℝ) z
              (0, Phase.mk 0 (EuclideanSpace.single i 1)) * vGood z ∂volume := by
                apply setIntegral_congr_fun (isOpen_Ioo.prod isOpen_univ).measurableSet
                intro z hz
                rfl
        _ = ∫ z in D, lineDeriv ℝ (ψD : ℝ × Phase d → ℝ) z
            (0, Phase.mk 0 (EuclideanSpace.single i 1)) • vGood z ∂volume := by
              simp only [smul_eq_mul]
        _ = ∫ z, lineDeriv ℝ (ψD : ℝ × Phase d → ℝ) z
            (0, Phase.mk 0 (EuclideanSpace.single i 1)) • vGood z ∂volume :=
              TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
                ψD (0, Phase.mk 0 (EuclideanSpace.single i 1))
        _ = -∫ z, (ψD : ℝ × Phase d → ℝ) z • (QGood z i) ∂volume := hid
        _ = -∫ z in D, (ψD : ℝ × Phase d → ℝ) z * QGood z i ∂volume := by
              rw [← TauCeti.setIntegral_smul_eq_integral_smul
                (μ := volume) (Ω := ⟨D, isOpen_Ioo.prod isOpen_univ⟩)
                (w := fun z => QGood z i) ψD]
              change -∫ z in D, (ψD : ℝ × Phase d → ℝ) z * QGood z i ∂volume =
                -∫ z in D, (ψD : ℝ × Phase d → ℝ) z * QGood z i ∂volume
              rfl
        _ = -∫ z in D, ψ z * QGood z i ∂volume := by
              rfl
    have hlineEq : ∀ z, GKEK.spacetimeMomentumPartial ψ i z =
        lineDeriv ℝ ψ z (0, Phase.mk 0 (EuclideanSpace.single i 1)) := by
      intro z
      exact lionsL2ForcePairingPartialEqLineDeriv ψ hψ.1 i z
    calc
      ∫ z in D, v z * GKEK.spacetimeMomentumPartial ψ i z ∂volume =
          ∫ z in D, lineDeriv ℝ ψ z
            (0, Phase.mk 0 (EuclideanSpace.single i 1)) * vGood z ∂volume := by
              apply setIntegral_congr_ae (isOpen_Ioo.prod isOpen_univ).measurableSet
              filter_upwards [hvset] with z hv
              intro hzD
              rw [hlineEq z, hv hzD]
              ring
      _ = -∫ z in D, ψ z * QGood z i ∂volume := hid'
      _ = -∫ z in D, ψ z * Q z i ∂volume := by
          apply congrArg Neg.neg
          apply setIntegral_congr_ae (isOpen_Ioo.prod isOpen_univ).measurableSet
          filter_upwards [hQset] with z hQ
          intro hzD
          rw [hQ hzD]
      _ = -∫ z in D, Q z i * ψ z ∂volume := by
          congr 1
          apply setIntegral_congr_fun (isOpen_Ioo.prod isOpen_univ).measurableSet
          intro z hz
          ring
  refine ⟨(isOpen_Ioo.prod isOpen_univ), ?_, ?_, ?_, ?_⟩
  · exact hQAEM
  · exact hvLoc
  · exact hQLoc
  · intro ψ hψ hψD i
    exact htest ψ hψ hψD i


/-- The L² force pairing step in the proof of the initial-value chain rule for the L² weak class:
the force commutator tends to zero in local space-time `L²` on the full time slab. -/
theorem lionsL2ForceCommutatorTendsto {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U)
    (u : ℝ → Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hU : MemLp (Function.uncurry u) 2
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) (Function.uncurry u) G)
    (hG : MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (K K' : Set (Phase d)) (hK : IsCompact K) (hK' : IsCompact K')
    (hKK' : K ⊆ interior K')
    (δ : ℕ → {δ : ℝ // 0 < δ})
    (hδ : Tendsto (fun n => (δ n).1) atTop (𝓝 0)) :
    Tendsto
      (fun n => eLpNorm
        (fun z => ‖forceCommutator U φ (δ n) (Function.uncurry u) z.1 z.2‖)
        2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K')))
      atTop (𝓝 0) := by
  classical
  let μ := (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  have hgraph : GKEK.KineticCauchyGraphSpace U ε T u :=
    ⟨G, hU, hG, hweak⟩
  have hzero : MemLp (fun _ : ℝ × Phase d => (0 : ℝ)) 2 μ := by
    simp
  have hrate := GKEK.Internal.Cauchy.lionsFullSlabConvergence
    U 1 ε T (by norm_num) hε hT hLip u (fun _ => 0) G hgraph hweak hzero
    φ hφ K K' hK hK' hKK'
  rw [ENNReal.tendsto_nhds_zero]
  intro a ha
  by_cases haTop : a = (∞ : ℝ≥0∞)
  · simp [haTop]
  · let η : ℝ := min 1 a.toReal
    have hη : 0 < η := lt_min one_pos (ENNReal.toReal_pos (ne_of_gt ha) haTop)
    obtain ⟨δ₀, hδ₀, hδsmall⟩ := hrate η hη
    have hevent : ∀ᶠ n : ℕ in atTop, (δ n).1 < δ₀ :=
      hδ.eventually (Iio_mem_nhds hδ₀)
    filter_upwards [hevent] with n hn
    have hbound := (hδsmall (δ n) hn).2.2.2.2
    have hηa : ENNReal.ofReal η ≤ a := by
      dsimp [η]
      calc
        ENNReal.ofReal (min 1 a.toReal) ≤ ENNReal.ofReal a.toReal :=
          ENNReal.ofReal_le_ofReal (min_le_right _ _)
        _ = a := ENNReal.ofReal_toReal haTop
    exact le_trans (le_of_lt hbound) hηa

private theorem lionsL2ForcePairingNormToRealAdd
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} (f g : α → E)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (eLpNorm (f + g) 2 μ).toReal ≤ (eLpNorm f 2 μ).toReal + (eLpNorm g 2 μ).toReal := by
  have hsum : eLpNorm (f + g) 2 μ ≤ eLpNorm f 2 μ + eLpNorm g 2 μ := by
    exact eLpNorm_add_le (by norm_num : 1 ≤ (2 : ℝ≥0∞))
  have htop := ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩
  have hreal := ENNReal.toReal_mono htop hsum
  rw [ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top] at hreal
  exact hreal

private theorem lionsL2ForcePairingSupportedNormTransfer {d : ℕ}
    (T : ℝ) {K K' : Set (Phase d)} (hK : IsCompact K) (hK' : IsCompact K')
    (hKK' : K ⊆ K') (f : ℝ × Phase d → Pos d)
    (hzero : ∀ z, z.2 ∉ K → f z = 0) :
    eLpNorm f 2 ((volume.prod volume).restrict (Ioo 0 T ×ˢ K')) =
      eLpNorm f 2 ((volume.prod volume).restrict (Ioo 0 T ×ˢ K)) := by
  let S : Set (ℝ × Phase d) := Ioo 0 T ×ˢ K
  let S' : Set (ℝ × Phase d) := Ioo 0 T ×ˢ K'
  have hS : MeasurableSet S := measurableSet_Ioo.prod hK.measurableSet
  have hS' : MeasurableSet S' := measurableSet_Ioo.prod hK'.measurableSet
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict (f := f) (p := 2)
      (μ := volume.prod volume) (s := S') hS'.nullMeasurableSet,
    ← eLpNorm_indicator_eq_eLpNorm_restrict (f := f) (p := 2)
      (μ := volume.prod volume) (s := S) hS.nullMeasurableSet]
  congr 1
  funext z
  by_cases hz : z ∈ S
  · have hz' : z ∈ S' := ⟨hz.1, hKK' hz.2⟩
    simp [S, S', hz, hz']
  · by_cases hz' : z ∈ S'
    · have hnotK : z.2 ∉ K := fun hx => hz ⟨hz'.1, hx⟩
      simp [S, S', hz, hz', hzero z hnotK]
    · simp [S, S', hz, hz']

private theorem lionsL2ForcePairingGibbsDensityContinuous {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U) :
    Continuous (GKEK.gibbsDensity U ε) := by
  have hham : Continuous (GKEK.ham U) := by
    have hU : Continuous U := hLip.continuous
    have hq : Continuous (fun x : Phase d => x.q) := by
      change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
      exact continuous_fst.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d))
    have hp : Continuous (fun x : Phase d => x.p) := by
      change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).2)
      exact continuous_snd.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d))
    change Continuous (fun x : Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    exact (hU.comp hq).add ((continuous_norm.comp hp).pow 2 |>.div_const 2)
  change Continuous (fun x : Phase d => Real.exp (-GKEK.ham U x / ε))
  exact Real.continuous_exp.comp ((continuous_neg.comp hham).div_const ε)

private theorem lionsL2ForcePairingTestMemLp {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (χ : Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ) (β : ℝ → ℝ)
    (hβ : ContDiff ℝ 2 β) (hβ0 : deriv β 0 = 0)
    (hβ₂ : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1)
    {K : Set (Phase d)} (hK : IsCompact K) (Mχ : ℝ) (hMχ : 0 ≤ Mχ)
    (hχK : ∀ x ∈ K, |χ x| ≤ Mχ) (v : ℝ × Phase d → ℝ)
    (hv : MemLp v 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K))) :
    MemLp (fun z => χ z.2 * deriv β (v z) * GKEK.gibbsDensity U ε z.2) 2
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) := by
  let μ : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (volume.restrict K)
  have hρcont := lionsL2ForcePairingGibbsDensityContinuous U ε hLip
  have hβcont : Continuous (deriv β) := hβ.continuous_deriv (by norm_num)
  have hχaem : AEStronglyMeasurable (fun z : ℝ × Phase d => χ z.2) μ :=
    (hχ.1.continuous.measurable.comp measurable_snd).aestronglyMeasurable
  have hρaem : AEStronglyMeasurable
      (fun z : ℝ × Phase d => GKEK.gibbsDensity U ε z.2) μ :=
    (hρcont.measurable.comp measurable_snd).aestronglyMeasurable
  have hvβaem : AEStronglyMeasurable (fun z => deriv β (v z)) μ :=
    hβcont.comp_aestronglyMeasurable hv.aestronglyMeasurable
  have hmeas : AEStronglyMeasurable
      (fun z => χ z.2 * deriv β (v z) * GKEK.gibbsDensity U ε z.2) μ := by
    exact (hχaem.mul hvβaem).mul hρaem
  have hmajor : MemLp (fun z : ℝ × Phase d => Mχ * |v z|) 2 μ := by
    simpa [μ, mul_comm] using hv.norm.const_mul Mχ
  have hKae : ∀ᵐ z ∂μ, z.2 ∈ K := by
    have hμeq : μ = (volume : Measure (ℝ × Phase d)).restrict (Ioo 0 T ×ˢ K) := by
      dsimp [μ]
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ (Phase d)]
    rw [hμeq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hK.measurableSet)] with z hz
    exact hz.2
  have hbound : ∀ᵐ z ∂μ,
      ‖χ z.2 * deriv β (v z) * GKEK.gibbsDensity U ε z.2‖ ≤ Mχ * |v z| := by
    filter_upwards [hKae] with z hz
    have hβ' := lionsL2ForcePairingBetaPrimeBound β hβ hβ0 hβ₂ (v z)
    have hρ0 : 0 ≤ GKEK.gibbsDensity U ε z.2 := le_of_lt (Real.exp_pos _)
    have hρ1 := lionsL2ForcePairingGibbsDensityLeOne U ε hε hU0 z.2
    have hρabs : |GKEK.gibbsDensity U ε z.2| ≤ 1 := by
      rw [abs_of_nonneg hρ0]
      exact hρ1
    calc
      ‖χ z.2 * deriv β (v z) * GKEK.gibbsDensity U ε z.2‖ =
          |χ z.2| * |deriv β (v z)| * |GKEK.gibbsDensity U ε z.2| := by
            simp only [Real.norm_eq_abs, abs_mul]
      _ ≤ Mχ * |v z| * 1 := by
            gcongr
            exact hχK z.2 hz
      _ = Mχ * |v z| := by ring
  exact hmajor.mono' hmeas hbound

private theorem lionsL2ForcePairingMollifyZeroOnCompact {d : ℕ}
    (T : ℝ) (K K' : Set (Phase d)) (hK' : IsCompact K')
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (hballs : ∀ x ∈ K, Metric.closedBall x δ.1 ⊆ K')
    (u : ℝ → Phase d → ℝ)
    (hu : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ∀ᵐ y ∂(volume.restrict K'), u t y = 0) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ x ∈ K,
      spacetimePhaseMollify φ δ (Function.uncurry u) t x = 0 := by
  have hkernel := GKEK.Internal.Cauchy.phaseMollifier_isPhaseTest_and_support φ hφ δ
  filter_upwards [hu] with t ht
  have htVol : ∀ᵐ y ∂volume, y ∈ K' → u t y = 0 := by
    exact (ae_restrict_iff' hK'.measurableSet).mp ht
  intro x hx
  have hzero : (fun y : Phase d => u t y * phaseMollifier φ δ (x-y)) =ᵐ[volume] 0 := by
    filter_upwards [htVol] with y hy
    by_cases hyK' : y ∈ K'
    · simp [hy hyK']
    · have hyKernel : phaseMollifier φ δ (x-y) = 0 := by
        by_contra hn
        have hsupport : x-y ∈ tsupport (phaseMollifier φ δ) := subset_tsupport _ hn
        have hball0 : x-y ∈ Metric.closedBall 0 δ.1 := hkernel.2.1 hsupport
        have hballx : y ∈ Metric.closedBall x δ.1 := by
          apply Metric.mem_closedBall.mpr
          have hnorm : ‖x-y‖ ≤ δ.1 := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using hball0
          simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hnorm
        exact hyK' (hballs x hx hballx)
      simp [hyKernel]
  have hint : (∫ y, u t y * phaseMollifier φ δ (x-y) ∂volume) = 0 := by
    rw [integral_congr_ae hzero]
    simp
  simpa [spacetimePhaseMollify, phaseMollify, Function.uncurry] using hint

set_option linter.style.haveILetI false in
private theorem lionsL2ForcePairingMollifiedGradientZeroOnCompact {d : ℕ}
    (T : ℝ) (K K' : Set (Phase d)) (hK' : IsCompact K')
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (hballs : ∀ x ∈ K, Metric.closedBall x δ.1 ⊆ K')
    (u : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) u G)
    (hG : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ∀ᵐ y ∂(volume.restrict K'), G (t,y) = 0) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ x ∈ K,
      GKEK.gradP (fun z => spacetimePhaseMollify φ δ u z.1 z.2) (t,x) = 0 := by
  letI instCauchyL2ForcePairingGradientZeroPhaseHaar :
      MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure (Phase d)) :=
    lionsL2ForcePairingPhaseVolumeIsAddHaar
  letI instCauchyL2ForcePairingGradientZeroPhaseNegInvariant :
      Measure.IsNegInvariant (volume : Measure (Phase d)) := by
    refine ⟨?_⟩
    change Measure.map Neg.neg (volume : Measure (Phase d)) = volume
    have hmap := Measure.map_addHaar_smul (volume : Measure (Phase d))
      (r := -1) (by norm_num)
    have hfun : (fun x : Phase d => (-1 : ℝ) • x) = Neg.neg := by
      funext x
      simp
    rw [← hfun, hmap]
    simp
  have hkernel := GKEK.Internal.Cauchy.phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hgrad := GKEK.Internal.Cauchy.lionsSpacetimePhaseMollifyGradP
    T u G hweak φ hφ δ
  filter_upwards [hgrad, hG] with t hgradEq hGt
  have hGtVol : ∀ᵐ y ∂volume, y ∈ K' → G (t,y) = 0 :=
    (ae_restrict_iff' hK'.measurableSet).mp hGt
  intro x hx
  have hflip : (∫ y, phaseMollifier φ δ y • G (t,x-y) ∂volume) =
      ∫ y, phaseMollifier φ δ (x-y) • G (t,y) ∂volume := by
    simpa [sub_sub_cancel] using
      (integral_sub_left_eq_self
        (fun y : Phase d => phaseMollifier φ δ y • G (t,x-y))
        (volume : Measure (Phase d)) x).symm
  have hconvzero : (∫ y, phaseMollifier φ δ (x-y) • G (t,y) ∂volume) = 0 := by
    have hzero : (fun y : Phase d => phaseMollifier φ δ (x-y) • G (t,y)) =ᵐ[volume] 0 := by
      filter_upwards [hGtVol] with y hy
      by_cases hyK' : y ∈ K'
      · simp [hy hyK']
      · have hkernel0 : phaseMollifier φ δ (x-y) = 0 := by
          by_contra hn
          have hsupport : x-y ∈ tsupport (phaseMollifier φ δ) := subset_tsupport _ hn
          have hball0 : x-y ∈ Metric.closedBall 0 δ.1 := hkernel.2.1 hsupport
          have hballx : y ∈ Metric.closedBall x δ.1 := by
            apply Metric.mem_closedBall.mpr
            have hnorm : ‖x-y‖ ≤ δ.1 := by
              simpa [Metric.mem_closedBall, dist_eq_norm] using hball0
            simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hnorm
          exact hyK' (hballs x hx hballx)
        simp [hkernel0]
    rw [integral_congr_ae hzero]
    simp
  calc
    GKEK.gradP (fun z => spacetimePhaseMollify φ δ u z.1 z.2) (t,x) =
        ∫ y, phaseMollifier φ δ y • G (t,x-y) ∂volume := hgradEq x
    _ = 0 := hflip.trans hconvzero

set_option linter.style.haveILetI false in
private theorem lionsL2ForcePairingForceAEMeasurable {d : ℕ}
    (T : ℝ) (U : Pos d → ℝ)
    (u : ℝ → Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) (Function.uncurry u) G)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    {K : Set (Phase d)}
    (huδ : AEStronglyMeasurable
      (fun z : ℝ × Phase d => spacetimePhaseMollify φ δ (Function.uncurry u) z.1 z.2)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict K))) :
    AEStronglyMeasurable
      (fun z => forceCommutator U φ δ (Function.uncurry u) z.1 z.2)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) := by
  letI instCauchyL2ForcePairingForceAEMPhaseHaar :
      MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure (Phase d)) :=
    lionsL2ForcePairingPhaseVolumeIsAddHaar
  letI instCauchyL2ForcePairingForceAEMPhaseNegInvariant :
      Measure.IsNegInvariant (volume : Measure (Phase d)) := by
    refine ⟨?_⟩
    change Measure.map Neg.neg (volume : Measure (Phase d)) = volume
    have hmap := Measure.map_addHaar_smul (volume : Measure (Phase d))
      (r := -1) (by norm_num)
    have hfun : (fun x : Phase d => (-1 : ℝ) • x) = Neg.neg := by
      funext x
      simp
    rw [← hfun, hmap]
    simp
  let D : Set (ℝ × Phase d) := Ioo 0 T ×ˢ (Set.univ : Set (Phase d))
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  let μK : Measure (Phase d) := volume.restrict K
  let μ : Measure (ℝ × Phase d) := μt.prod μK
  have hmeasure : μt.prod (volume : Measure (Phase d)) =
      (volume : Measure (ℝ × Phase d)).restrict D := by
    dsimp [μt, D]
    rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod ℝ (Phase d)]
  have huInt := lionsL2ForcePairingLocallyMemLpToLocallyIntegrable D
    (isOpen_Ioo.prod isOpen_univ) (Function.uncurry u) hweak.2.2.1
  have huAEM : AEStronglyMeasurable (Function.uncurry u)
      (μt.prod (volume : Measure (Phase d))) := by
    rw [hmeasure]
    exact huInt.aestronglyMeasurable
  have hgradMeas : Measurable (fun z : ℝ × Phase d => gradient U z.2.q) := by
    have hq : Measurable (fun z : ℝ × Phase d => z.2.q) := by
      change Measurable (fun z : ℝ × WithLp 2 (Pos d × Pos d) => (WithLp.ofLp z.2).1)
      fun_prop
    have hgrad : Measurable (fun q : Pos d => gradient U q) := by
      change Measurable (fun q => (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ U q))
      exact ((InnerProductSpace.toDual ℝ (Pos d)).symm.continuous.measurable).comp
        (measurable_fderiv ℝ U)
    exact hgrad.comp hq
  let g : ℝ × Phase d → Pos d := fun z => Function.uncurry u z • gradient U z.2.q
  have hgAEM : AEStronglyMeasurable g (μt.prod (volume : Measure (Phase d))) := by
    change AEStronglyMeasurable
      (fun z => Function.uncurry u z • gradient U z.2.q) _
    exact huAEM.smul hgradMeas.aestronglyMeasurable
  have hsub : QuasiMeasurePreserving
      (fun xy : Phase d × Phase d => xy.1 - xy.2)
      (μK.prod (volume : Measure (Phase d))) (volume : Measure (Phase d)) := by
    apply (quasiMeasurePreserving_sub_of_right_invariant
      (μ := (volume : Measure (Phase d))) (ν := (volume : Measure (Phase d)))).mono_left
    have hle : μK.prod (volume : Measure (Phase d)) ≤
        (volume : Measure (Phase d)).prod volume :=
      Measure.prod_mono Measure.restrict_le_self le_rfl
    exact Measure.absolutelyContinuous_of_le hle
  have hmap : QuasiMeasurePreserving
      (Prod.map (id : ℝ → ℝ) (fun xy : Phase d × Phase d => xy.1 - xy.2))
      (μt.prod (μK.prod (volume : Measure (Phase d))))
      (μt.prod (volume : Measure (Phase d))) :=
    (QuasiMeasurePreserving.id μt).prodMap hsub
  have hassoc : QuasiMeasurePreserving
      (MeasurableEquiv.prodAssoc : ((ℝ × Phase d) × Phase d) ≃ᵐ
        ℝ × (Phase d × Phase d))
      ((μt.prod μK).prod (volume : Measure (Phase d)))
      (μt.prod (μK.prod (volume : Measure (Phase d)))) :=
    (measurePreserving_prodAssoc μt μK (volume : Measure (Phase d))).quasiMeasurePreserving
  have hpull : QuasiMeasurePreserving
      (fun z : (ℝ × Phase d) × Phase d => (z.1.1, z.1.2 - z.2))
      ((μt.prod μK).prod (volume : Measure (Phase d)))
      (μt.prod (volume : Measure (Phase d))) := by
    have hcomp := hmap.comp hassoc
    change QuasiMeasurePreserving
      ((Prod.map (id : ℝ → ℝ) (fun xy : Phase d × Phase d => xy.1 - xy.2)) ∘
        MeasurableEquiv.prodAssoc)
      ((μt.prod μK).prod (volume : Measure (Phase d)))
      (μt.prod (volume : Measure (Phase d)))
    exact hcomp
  let k : Phase d → ℝ := phaseMollifier φ δ
  have hkcont : Continuous k := by
    have hkernel := GKEK.Internal.Cauchy.phaseMollifier_isPhaseTest_and_support φ hφ δ
    exact hkernel.1.1.continuous
  have hkAEM : AEStronglyMeasurable
      (fun z : (ℝ × Phase d) × Phase d => k z.2)
      ((μt.prod μK).prod (volume : Measure (Phase d))) := by
    exact (hkcont.measurable.comp measurable_snd).aestronglyMeasurable
  have hgPull : AEStronglyMeasurable
      (fun z : (ℝ × Phase d) × Phase d => g (z.1.1, z.1.2-z.2))
      ((μt.prod μK).prod (volume : Measure (Phase d))) :=
    hgAEM.comp_quasiMeasurePreserving hpull
  have hintegrand : AEStronglyMeasurable
      (fun z : (ℝ × Phase d) × Phase d => k z.2 • g (z.1.1, z.1.2-z.2))
      ((μt.prod μK).prod (volume : Measure (Phase d))) := hkAEM.smul hgPull
  have hmollG : AEStronglyMeasurable
      (fun z : ℝ × Phase d => ∫ y, k y • g (z.1,z.2-y) ∂(volume : Measure (Phase d))) μ :=
    hintegrand.integral_prod_right'
  have huAEMK : AEStronglyMeasurable (Function.uncurry u) μ :=
    huAEM.mono_measure (by
      dsimp [μ]
      exact Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hμle : μ ≤ (volume : Measure (ℝ × Phase d)) := by
    dsimp [μ, μt, μK]
    exact Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have hgradMeasK : AEStronglyMeasurable
      (fun z : ℝ × Phase d => gradient U z.2.q) μ :=
    hgradMeas.aestronglyMeasurable.mono_measure hμle
  have huδAEM : AEStronglyMeasurable
      (fun z : ℝ × Phase d => spacetimePhaseMollify φ δ (Function.uncurry u) z.1 z.2) μ := by
    simpa [μ, μK] using huδ
  have hdecomp (z : ℝ × Phase d) :
      forceCommutator U φ δ (Function.uncurry u) z.1 z.2 =
        (spacetimePhaseMollify φ δ (Function.uncurry u) z.1 z.2 - Function.uncurry u z) •
            gradient U z.2.q + g z -
          (∫ y, k y • g (z.1,z.2-y) ∂(volume : Measure (Phase d))) := by
    let x := z.2
    let t := z.1
    have hconv :
        (∫ y, (Function.uncurry u (t,y) * phaseMollifier φ δ (x-y)) • gradient U y.q
          ∂(volume : Measure (Phase d))) = ∫ y, k y • g (t,x-y)
          ∂(volume : Measure (Phase d)) := by
      have hchange := integral_sub_left_eq_self
        (fun y : Phase d => k y • g (t,x-y)) (volume : Measure (Phase d)) x
      calc
        _ = ∫ y, phaseMollifier φ δ (x-y) • g (t,y) ∂(volume : Measure (Phase d)) := by
          apply integral_congr_ae
          apply ae_of_all
          intro y
          simp [g, Function.uncurry, smul_smul, mul_comm]
        _ = ∫ y, k y • g (t,x-y) ∂(volume : Measure (Phase d)) := by
          simpa [k, sub_sub_cancel] using hchange
    have huconv : spacetimePhaseMollify φ δ (Function.uncurry u) t x =
        ∫ y, k y * Function.uncurry u (t,x-y) ∂(volume : Measure (Phase d)) := by
      have hchange := integral_sub_left_eq_self
        (fun y : Phase d => k y * Function.uncurry u (t,x-y))
        (volume : Measure (Phase d)) x
      calc
        _ = ∫ y, k (x-y) * Function.uncurry u (t,y) ∂(volume : Measure (Phase d)) := by
          rw [spacetimePhaseMollify, phaseMollify]
          apply integral_congr_ae
          exact ae_of_all _ fun y => by simp [Function.uncurry, mul_comm, k]
        _ = ∫ y, k y * Function.uncurry u (t,x-y) ∂(volume : Measure (Phase d)) := by
          simpa [k, Function.uncurry, sub_sub_cancel] using hchange
    rw [forceCommutator, huconv, hconv]
    simp [g, Function.uncurry, x, t, sub_smul, smul_smul]
  have hdecompAEM : AEStronglyMeasurable
      (fun z : ℝ × Phase d =>
        (spacetimePhaseMollify φ δ (Function.uncurry u) z.1 z.2 - Function.uncurry u z) •
            gradient U z.2.q + g z -
          (∫ y, k y • g (z.1,z.2-y) ∂(volume : Measure (Phase d)))) μ := by
    have hgAEMK : AEStronglyMeasurable g μ :=
      hgAEM.mono_measure (by
        dsimp [μ]
        exact Measure.prod_mono le_rfl Measure.restrict_le_self)
    exact (((huδAEM.sub huAEMK).smul hgradMeasK).add hgAEMK).sub hmollG
  have hresult := hdecompAEM.congr (Filter.Eventually.of_forall fun z => (hdecomp z).symm)
  simpa [μ, μK] using hresult

/-- The L² force pairing step in the proof of the initial-value chain rule for the L² weak class:
the local Gibbs-weighted chain-rule gradient is bounded and its force-commutator pairing vanishes.
-/
theorem lionsL2ForcePairing {d : ℕ} (_hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) (χ : Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ) (K : Set (Phase d)) (hK : IsCompact K) (hχK : tsupport χ ⊆ K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Pos d → ℝ), LocallyLipschitz U → (∀ q, 0 ≤ U q) → ∀ T : ℝ, 0 < T → ∀ (φ : Phase d → ℝ), IsPhaseMollifier φ → ∀ (β : ℝ → ℝ), ContDiff ℝ 2 β → deriv β 0 = 0 → (∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1) → ∀ K' : Set (Phase d), IsCompact K' → K ⊆ interior K' → ∀ (u : ℝ → Phase d → ℝ) (G : ℝ × Phase d → Pos d) (δ : ℕ → {δ : ℝ // 0 < δ}), MemLp (Function.uncurry u) 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) → GKEK.HasWeakMomentumGradientSpacetimeOn (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) (Function.uncurry u) G → MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) → Tendsto (fun n => (δ n).1) atTop (𝓝 0) → (∀ᶠ n in atTop, ∀ x ∈ K, Metric.closedBall x (δ n).1 ⊆ K') → let uδ : ℕ → ℝ × Phase d → ℝ := fun n z => spacetimePhaseMollify φ (δ n) (Function.uncurry u) z.1 z.2; let Fδ : ℕ → ℝ × Phase d → Pos d := fun n z => forceCommutator U φ (δ n) (Function.uncurry u) z.1 z.2; ∃ Q : ℕ → ℝ × Phase d → Pos d, (∀ᶠ n in atTop, GKEK.HasWeakMomentumGradientSpacetimeOn (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) (fun z => χ z.2 * deriv β (uδ n z) * GKEK.gibbsDensity U ε z.2) (Q n) ∧ MemLp (Q n) 2 ((volume.prod volume).restrict (Ioo 0 T ×ˢ K))) ∧ (∀ᶠ n in atTop, ∀ᵐ z ∂((volume.prod volume).restrict (Ioo 0 T ×ˢ K')), Q n z = (χ z.2 * GKEK.gibbsDensity U ε z.2 * deriv (deriv β) (uδ n z)) • GKEK.gradP (uδ n) z + (deriv β (uδ n z) * GKEK.gibbsDensity U ε z.2) • GKEK.gradP (fun y => χ y.2) z - (ε⁻¹ * χ z.2 * deriv β (uδ n z) * GKEK.gibbsDensity U ε z.2) • z.2.p) ∧ (∀ᶠ n in atTop, MemLp (uδ n) 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) ∧ MemLp (GKEK.gradP (uδ n)) 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) ∧ MemLp (Q n) 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) ∧ (eLpNorm (Q n) 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K))).toReal ≤ C * ((eLpNorm (uδ n) 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K))).toReal + (eLpNorm (GKEK.gradP (uδ n)) 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K))).toReal)) ∧ (∃ m : ℝ, 0 < m ∧ (∀ x ∈ K', m ≤ GKEK.gibbsDensity U ε x) ∧ ∃ Cglobal : ℝ, 0 ≤ Cglobal ∧ ∀ᶠ n in atTop, (eLpNorm (Q n) 2 ((volume.prod volume).restrict (Ioo 0 T ×ˢ K'))).toReal ≤ Cglobal * (eLpNorm G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))).toReal + Cglobal * (eLpNorm (Function.uncurry u) 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))).toReal) ∧ (∀ᶠ n in atTop, Integrable (fun z => |inner ℝ (Fδ n z) (Q n z)|) ((volume.prod volume).restrict (Ioo 0 T ×ˢ K'))) ∧ Tendsto (fun n => ∫ z in Ioo 0 T ×ˢ K', |inner ℝ (Fδ n z) (Q n z)| ∂(volume.prod volume)) atTop (𝓝 0) := by
  classical
  have hχC1 : ContDiff ℝ 1 χ := hχ.1.of_le (by norm_num)
  obtain ⟨C, hC0, hClocal⟩ :=
    lionsForcePairingLocalProductBound ε hε χ hχC1 K hK
  refine ⟨C, hC0, ?_⟩
  intro U hLip hU0 T hT φ hφ β hβ hβ0 hβ₂ K' hK' hKK' u G δ hU hweak hG hδ hballs
  let uδ : ℕ → ℝ × Phase d → ℝ := fun n z =>
    spacetimePhaseMollify φ (δ n) (Function.uncurry u) z.1 z.2
  let Fδ : ℕ → ℝ × Phase d → Pos d := fun n z =>
    forceCommutator U φ (δ n) (Function.uncurry u) z.1 z.2
  let Q : ℕ → ℝ × Phase d → Pos d := fun n z =>
    (χ z.2 * GKEK.gibbsDensity U ε z.2 * deriv (deriv β) (uδ n z)) •
        GKEK.gradP (uδ n) z +
      (deriv β (uδ n z) * GKEK.gibbsDensity U ε z.2) •
        GKEK.gradP (fun y => χ y.2) z -
      (ε⁻¹ * χ z.2 * deriv β (uδ n z) * GKEK.gibbsDensity U ε z.2) • z.2.p
  let μK : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (volume.restrict K)
  let μK' : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (volume.restrict K')
  let μFullK : Measure (ℝ × Phase d) :=
    (volume.prod volume).restrict (Ioo 0 T ×ˢ K)
  let μFullK' : Measure (ℝ × Phase d) :=
    (volume.prod volume).restrict (Ioo 0 T ×ˢ K')
  have hKmeas : MeasurableSet K := hK.measurableSet
  have hK'meas : MeasurableSet K' := hK'.measurableSet
  obtain ⟨m, hm, hρ⟩ := lionsL2ForcePairingDensityLowerBound U ε hε hLip K' hK'
  have hUslab := lionsForcePairingGibbsSlabLp U ε T m hε hLip hm K' hK'meas hρ
    (Function.uncurry u) hU
  have hGslab := lionsForcePairingGibbsSlabLp U ε T m hε hLip hm K' hK'meas hρ G hG
  have hUlocal : MemLp (Function.uncurry u) 2 μK' := by
    simpa only [μK'] using hUslab.1
  have hGlocal : MemLp G 2 μK' := by
    simpa only [μK'] using hGslab.1
  let A : ℝ := (((ENNReal.ofReal m)⁻¹) ^ (1 / (2 : ENNReal)).toReal).toReal
  have hUlocalNorm : (eLpNorm (Function.uncurry u) 2 μK').toReal ≤
      A * (eLpNorm (Function.uncurry u) 2
        ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))).toReal := by
    simpa only [A, μK'] using hUslab.2
  have hGlocalNorm : (eLpNorm G 2 μK').toReal ≤
      A * (eLpNorm G 2
        ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))).toReal := by
    simpa only [A, μK'] using hGslab.2
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  let Cglobal : ℝ := C * A
  have hCglobal : 0 ≤ Cglobal := by
    dsimp [Cglobal]
    positivity
  let B : ℝ :=
    Cglobal * (eLpNorm G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))).toReal +
      Cglobal * (eLpNorm (Function.uncurry u) 2
        ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))).toReal
  let D : Set (ℝ × Phase d) := Ioo 0 T ×ˢ (Set.univ : Set (Phase d))
  have huLocallyIntegrable : LocallyIntegrableOn (Function.uncurry u) D
      (volume.prod volume) :=
    lionsForcePairingLocalMemLpToLocallyIntegrable D
      (isOpen_Ioo.prod isOpen_univ) (Function.uncurry u) hweak.2.2.1
  have hgradχSupport : tsupport (fun x : Phase d =>
      GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0, x)) ⊆ K :=
    (lionsForcePairingCutoffGradient χ hχC1).2.trans hχK
  have hQzero (n : ℕ) (z : ℝ × Phase d) (hz : z.2 ∉ K) : Q n z = 0 := by
    have hχzero : χ z.2 = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hx => hz (hχK hx))
    have hxgrad : z.2 ∉ tsupport (fun x : Phase d =>
        GKEK.gradP (fun y : ℝ × Phase d => χ y.2) (0, x)) :=
      fun hx => hz (hgradχSupport hx)
    have hgradzeroAt : (fun x : Phase d =>
        GKEK.gradP (fun y : ℝ × Phase d => χ y.2) (0, x)) z.2 = 0 :=
      @image_eq_zero_of_notMem_tsupport (Phase d) (Pos d) _ _
        (fun x : Phase d => GKEK.gradP (fun y : ℝ × Phase d => χ y.2) (0, x)) z.2 hxgrad
    have hgradzero : GKEK.gradP (fun y : ℝ × Phase d => χ y.2) z = 0 := by
      have htime : GKEK.gradP (fun y : ℝ × Phase d => χ y.2) z =
          GKEK.gradP (fun y : ℝ × Phase d => χ y.2) (0, z.2) := by
        ext i
        rfl
      rw [htime]
      exact hgradzeroAt
    simp [Q, hχzero, hgradzero]
  have hconstruct (n : ℕ)
      (hnballs : ∀ x ∈ K, Metric.closedBall x (δ n).1 ⊆ K') :
      (GKEK.HasWeakMomentumGradientSpacetimeOn D
          (fun z => χ z.2 * deriv β (uδ n z) * GKEK.gibbsDensity U ε z.2) (Q n) ∧
        MemLp (Q n) 2 μFullK) ∧
      (MemLp (uδ n) 2 μK ∧ MemLp (GKEK.gradP (uδ n)) 2 μK ∧
        MemLp (Q n) 2 μK ∧
        (eLpNorm (Q n) 2 μK).toReal ≤ C *
          ((eLpNorm (uδ n) 2 μK).toReal +
            (eLpNorm (GKEK.gradP (uδ n)) 2 μK).toReal)) ∧
      (MemLp (Q n) 2 μFullK' ∧
        (eLpNorm (Q n) 2 μFullK').toReal ≤ B) := by
    have hmoll := lionsForcePairingMollifiedInputsL2 T K K' hKmeas hK'meas φ hφ
      (δ n) hnballs (Function.uncurry u) G hweak hUlocal hGlocal
    have huδMem : MemLp (uδ n) 2 μK := by
      simpa only [uδ, μK] using hmoll.1
    have hgradMem : MemLp (GKEK.gradP (uδ n)) 2 μK := by
      simpa only [uδ, μK] using hmoll.2.1
    have huδNorm : (eLpNorm (uδ n) 2 μK).toReal ≤
        (eLpNorm (Function.uncurry u) 2 μK').toReal := by
      simpa only [uδ, μK, μK'] using hmoll.2.2.1
    have hgradNorm : (eLpNorm (GKEK.gradP (uδ n)) 2 μK).toReal ≤
        (eLpNorm G 2 μK').toReal := by
      simpa only [uδ, μK, μK'] using hmoll.2.2.2
    have hprod := hClocal U hLip hU0 T β hβ hβ0 hβ₂ (uδ n)
      (GKEK.gradP (uδ n)) huδMem hgradMem
    have hwMem : MemLp (fun z => χ z.2 * deriv β (uδ n z) *
        GKEK.gibbsDensity U ε z.2) 2 μK := by
      simpa only [μK] using hprod.1
    have hQMem : MemLp (Q n) 2 μK := by
      simpa only [Q, uδ, μK] using hprod.2.1
    have hQNorm : (eLpNorm (Q n) 2 μK).toReal ≤ C *
        ((eLpNorm (uδ n) 2 μK).toReal +
          (eLpNorm (GKEK.gradP (uδ n)) 2 μK).toReal) := by
      simpa only [Q, uδ, μK] using hprod.2.2
    have hweakQ : GKEK.HasWeakMomentumGradientSpacetimeOn D
        (fun z => χ z.2 * deriv β (uδ n z) * GKEK.gibbsDensity U ε z.2) (Q n) := by
      exact lionsForcePairingWeakProduct U ε T hε χ hχC1 K hKmeas hχK β hβ φ hφ
        (δ n) (Function.uncurry u) huLocallyIntegrable
        (by simpa only [uδ, μK] using hwMem)
        (by simpa only [Q, uδ, μK] using hQMem)
    have hQslabK := lionsForcePairingSupportedSlabLp T K K hKmeas hKmeas
      (show K ⊆ K from fun _ hx => hx) (Q n) hQMem (hQzero n)
    have hQslabK' := lionsForcePairingSupportedSlabLp T K K' hKmeas hK'meas
      (hKK'.trans interior_subset) (Q n) hQMem (hQzero n)
    have huδNorm' : (eLpNorm (uδ n) 2 μK).toReal ≤
        A * (eLpNorm (Function.uncurry u) 2
          ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))).toReal :=
      huδNorm.trans hUlocalNorm
    have hgradNorm' : (eLpNorm (GKEK.gradP (uδ n)) 2 μK).toReal ≤
        A * (eLpNorm G 2
          ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))).toReal :=
      hgradNorm.trans hGlocalNorm
    have hQFullNorm : (eLpNorm (Q n) 2 μFullK').toReal ≤ B := by
      calc
        _ = (eLpNorm (Q n) 2 μK).toReal := by rw [hQslabK'.2]
        _ ≤ C * ((eLpNorm (uδ n) 2 μK).toReal +
            (eLpNorm (GKEK.gradP (uδ n)) 2 μK).toReal) := hQNorm
        _ ≤ C * (A * (eLpNorm (Function.uncurry u) 2
              ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))).toReal +
            A * (eLpNorm G 2
              ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))).toReal) :=
          mul_le_mul_of_nonneg_left (add_le_add huδNorm' hgradNorm') hC0
        _ = B := by
          dsimp [B, Cglobal]
          ring
    exact ⟨⟨hweakQ, hQslabK.1⟩,
      ⟨huδMem, hgradMem, hQMem, hQNorm⟩,
      ⟨hQslabK'.1, hQFullNorm⟩⟩
  refine ⟨Q, ?_⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [hballs] with n hnballs
    exact (hconstruct n hnballs).1
  · refine ⟨?_, ?_⟩
    · filter_upwards [] with n
      filter_upwards [] with z
      rfl
    · refine ⟨?_, ?_⟩
      · filter_upwards [hballs] with n hnballs
        exact (hconstruct n hnballs).2.1
      · refine ⟨?_, ?_⟩
        · refine ⟨m, hm, hρ, Cglobal, hCglobal, ?_⟩
          filter_upwards [hballs] with n hnballs
          exact (hconstruct n hnballs).2.2.2
        · refine ⟨?_, ?_⟩
          · let μProd : Measure (ℝ × Phase d) :=
              (volume.restrict (Ioo 0 T)).prod (volume.restrict K')
            have hMeasure : μProd = μFullK' := by
              dsimp [μProd, μFullK']
              rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ (Phase d)]
            have hFmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (Fδ n) μProd := by
              filter_upwards [] with n
              simpa only [Fδ, μProd] using
                (lionsForcePairingCommutatorAEM U hLip T (Function.uncurry u)
                  huLocallyIntegrable φ hφ (δ n) K')
            have hFnorm : Tendsto
                (fun n => eLpNorm (fun z => ‖Fδ n z‖) 2 μProd) atTop (𝓝 0) := by
              simpa only [Fδ, μProd] using
                (lionsL2ForceCommutatorTendsto U ε T hε hT hLip u G hU hweak hG
                  φ hφ K K' hK hK' hKK' δ hδ)
            have hQmem : ∀ᶠ n in atTop, MemLp (Q n) 2 μProd := by
              filter_upwards [hballs] with n hnballs
              have hq := (hconstruct n hnballs).2.2.1
              rw [hMeasure]
              exact hq
            have hQbound : ∀ᶠ n in atTop,
                (eLpNorm (Q n) 2 μProd).toReal ≤ B := by
              filter_upwards [hballs] with n hnballs
              have hq := (hconstruct n hnballs).2.2.2
              rw [hMeasure]
              exact hq
            have hpair := lionsForcePairingAbsInnerTendsto Fδ Q B
              hFmeas hFnorm hQmem hQbound
            have hIntFull : ∀ᶠ n in atTop, Integrable
                (fun z => |inner ℝ (Fδ n z) (Q n z)|) μFullK' := by
              filter_upwards [hpair.1] with n hn
              rw [← hMeasure]
              exact hn
            simpa only [μFullK'] using hIntFull
          · let μProd : Measure (ℝ × Phase d) :=
              (volume.restrict (Ioo 0 T)).prod (volume.restrict K')
            have hMeasure : μProd = μFullK' := by
              dsimp [μProd, μFullK']
              rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ (Phase d)]
            have hFmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (Fδ n) μProd := by
              filter_upwards [] with n
              simpa only [Fδ, μProd] using
                (lionsForcePairingCommutatorAEM U hLip T (Function.uncurry u)
                  huLocallyIntegrable φ hφ (δ n) K')
            have hFnorm : Tendsto
                (fun n => eLpNorm (fun z => ‖Fδ n z‖) 2 μProd) atTop (𝓝 0) := by
              simpa only [Fδ, μProd] using
                (lionsL2ForceCommutatorTendsto U ε T hε hT hLip u G hU hweak hG
                  φ hφ K K' hK hK' hKK' δ hδ)
            have hQmem : ∀ᶠ n in atTop, MemLp (Q n) 2 μProd := by
              filter_upwards [hballs] with n hnballs
              have hq := (hconstruct n hnballs).2.2.1
              rw [hMeasure]
              exact hq
            have hQbound : ∀ᶠ n in atTop,
                (eLpNorm (Q n) 2 μProd).toReal ≤ B := by
              filter_upwards [hballs] with n hnballs
              have hq := (hconstruct n hnballs).2.2.2
              rw [hMeasure]
              exact hq
            have hpair := lionsForcePairingAbsInnerTendsto Fδ Q B
              hFmeas hFnorm hQmem hQbound
            have hpairFull : Tendsto
                (fun n => ∫ z, |inner ℝ (Fδ n z) (Q n z)| ∂μFullK') atTop (𝓝 0) := by
              simpa only [← hMeasure] using hpair.2
            simpa only [μFullK'] using hpairFull

end GKEK.Internal.Cauchy

end
