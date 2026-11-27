/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Calculus.BumpFunction.Convolution
public import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-! # Local approximation of the initial datum by phase mollification -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff NNReal ENNReal Convolution

namespace GKEK.Internal.Cauchy
/-- The Gibbs density is bounded above by one under the Cauchy normalization. -/
private theorem lionsLocalChainGibbsLeVolume {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hU0 : ∀ q, 0 ≤ U q) :
    GKEK.gibbs U ε ≤ volume := by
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
    volume.withDensity
        (fun x : Phase d => ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤
      volume.withDensity (fun _ : Phase d => (1 : ℝ≥0∞)) :=
        withDensity_mono (ae_of_all _ hDensity)
    _ = volume := by simp
private theorem lionsLocalChainGibbsDensityLowerBound {d : ℕ}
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

private theorem lionsLocalChainVolumeLeGibbsOnCompact {d : ℕ}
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
private theorem lionsLocalChainMemLpVolumeOnCompact {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (K : Set (Phase d)) (hK : IsCompact K) (f : Phase d → ℝ)
    (hf : MemLp f 2 (GKEK.gibbs U ε)) : MemLp f 2 (volume.restrict K) := by
  obtain ⟨m, hm, hρ⟩ := lionsLocalChainGibbsDensityLowerBound U ε hε hLip K hK
  let c : ℝ≥0∞ := (ENNReal.ofReal m)⁻¹
  have hc : c ≠ (∞ : ℝ≥0∞) := by
    dsimp [c]
    exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hm).ne'
  letI instLionsLocalChainGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  have hμ := lionsLocalChainVolumeLeGibbsOnCompact U ε m hm K hK hρ
  have hfRestrict : MemLp f 2 ((GKEK.gibbs U ε).restrict K) :=
    hf.mono_measure Measure.restrict_le_self
  exact (hfRestrict.smul_measure hc).mono_measure hμ

private noncomputable def lionsLocalChainBump {d : ℕ} (n : ℕ) :
    ContDiffBump (0 : Phase d) :=
  ContDiffBump.shrinking (c := (0 : Phase d)) (R := (1 : ℝ)) (by norm_num) n

private noncomputable def lionsLocalChainDelta (n : ℕ) : {δ : ℝ // 0 < δ} :=
  ⟨1 / ((n : ℝ) + 1), by positivity⟩

private noncomputable def lionsLocalChainProfile {d : ℕ} : Phase d → ℝ :=
  (lionsLocalChainBump (d := d) 0).normed volume

private theorem lionsLocalChainProfileIsMollifier {d : ℕ} :
    IsPhaseMollifier (lionsLocalChainProfile (d := d)) := by
  let ψ : ContDiffBump (0 : Phase d) := lionsLocalChainBump 0
  let φ : Phase d → ℝ := ψ.normed volume
  change IsPhaseMollifier φ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by simpa [φ, ψ] using ψ.contDiff_normed,
      by simpa [φ, ψ] using ψ.hasCompactSupport_normed⟩
  · intro x
    simpa [φ, ψ] using ψ.nonneg_normed (μ := volume) x
  · intro x
    simpa [φ, ψ] using ψ.normed_neg (μ := volume) x
  · simpa [φ, ψ, lionsLocalChainBump, ContDiffBump.rOut_shrinking] using
      (ψ.tsupport_normed_eq (μ := volume)).subset
  · simpa [φ, ψ] using ψ.integral_normed (μ := volume)

private theorem lionsLocalChainProfileKernelEq {d : ℕ} (n : ℕ) (x : Phase d) :
    phaseMollifier (lionsLocalChainProfile (d := d)) (lionsLocalChainDelta n) x =
      (lionsLocalChainBump (d := d) n).normed volume x := by
  let ψ : ContDiffBump (0 : Phase d) := lionsLocalChainBump 0
  let ψn : ContDiffBump (0 : Phase d) := lionsLocalChainBump n
  let a : ℝ := (n : ℝ) + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hfinrank : Module.finrank ℝ (Phase d) = 2 * d := by
    calc
      Module.finrank ℝ (Phase d) = Module.finrank ℝ (Pos d × Pos d) :=
        (WithLp.linearEquiv 2 ℝ (Pos d × Pos d)).finrank_eq
      _ = Module.finrank ℝ (Pos d) + Module.finrank ℝ (Pos d) := Module.finrank_prod
      _ = 2 * d := by simp [Pos, two_mul]
  have hscale := Measure.integral_comp_smul (μ := (volume : Measure (Phase d))) ψ a
  have hshape (y : Phase d) : ψn y = ψ (a • y) := by
    simpa [ψ, ψn, a, lionsLocalChainBump] using
      ContDiffBump.shrinking_apply_eq (by norm_num : (0 : ℝ) < 1) n y
  have hdenom : ∫ y, ψn y ∂volume = (a ^ (2 * d))⁻¹ * ∫ y, ψ y ∂volume := by
    rw [show (∫ y, ψn y ∂volume) = ∫ y, ψ (a • y) ∂volume by
      apply integral_congr_ae
      exact ae_of_all _ hshape]
    rw [hscale, hfinrank]
    rw [abs_of_pos (inv_pos.mpr (pow_pos ha _)), smul_eq_mul]
  rw [phaseMollifier, lionsLocalChainProfile, lionsLocalChainDelta,
    ContDiffBump.normed_def, ContDiffBump.normed_def]
  rw [hshape, hdenom]
  simp only [one_div, inv_inv]
  rw [show ((n : ℝ) + 1) = a by rfl]
  field_simp [ne_of_gt ha]
  ring
private theorem lionsLocalChainPhaseVolumeIsAddHaar {d : ℕ} :
    Measure.IsAddHaarMeasure (volume : Measure (Phase d)) := by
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
private theorem lionsLocalChainPhaseVolumeIsNegInvariant {d : ℕ} :
    Measure.IsNegInvariant (volume : Measure (Phase d)) := by
  letI instLionsLocalChainHaarForNegInvariant :
      Measure.IsAddHaarMeasure (volume : Measure (Phase d)) :=
    lionsLocalChainPhaseVolumeIsAddHaar
  refine ⟨?_⟩
  change Measure.map Neg.neg (volume : Measure (Phase d)) = volume
  have hmap := Measure.map_addHaar_smul (volume : Measure (Phase d))
    (r := -1) (by norm_num)
  have hfun : (fun x : Phase d => (-1 : ℝ) • x) = Neg.neg := by
    funext x
    simp
  rw [← hfun, hmap]
  simp

private instance instLionsLocalChainInitialMollificationPhaseAddHaar {d : ℕ} :
    Measure.IsAddHaarMeasure (volume : Measure (Phase d)) :=
  lionsLocalChainPhaseVolumeIsAddHaar

private instance instLionsLocalChainInitialMollificationPhaseNegInvariant {d : ℕ} :
    Measure.IsNegInvariant (volume : Measure (Phase d)) :=
  lionsLocalChainPhaseVolumeIsNegInvariant

private theorem lionsLocalChainDeltaTendsto :
    Tendsto (fun n => (lionsLocalChainDelta n).1) atTop (𝓝 0) := by
  simpa [lionsLocalChainDelta] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
private theorem lionsLocalChainInitialMollificationL2 {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (f : Phase d → ℝ) (hf : MemLp f 2 (GKEK.gibbs U ε))
    (K : Set (Phase d)) (hK : IsCompact K) :
    Tendsto (fun n => eLpNorm
      (fun x => phaseMollify (lionsLocalChainProfile (d := d))
        (lionsLocalChainDelta n) f x - f x) 2 (volume.restrict K)) atTop (𝓝 0) := by
  let bump : ℕ → ContDiffBump (0 : Phase d) := lionsLocalChainBump
  have hKbig : IsCompact (Metric.cthickening 2 K) := hK.cthickening
  have hfLocal : MemLp f 2 (volume.restrict (Metric.cthickening 2 K)) :=
    lionsLocalChainMemLpVolumeOnCompact U ε hε hLip (Metric.cthickening 2 K)
      hKbig f hf
  have hthick : Metric.thickening 2 K ⊆ Metric.cthickening 2 K :=
    Metric.thickening_subset_cthickening 2 K
  have hfThick : MemLp f 2 (volume.restrict (Metric.thickening 2 K)) :=
    hfLocal.mono_measure (Measure.restrict_mono_set volume hthick)
  have hconv := TauCeti.tendsto_eLpNorm_normed_convolution_sub_restrict
    (p := (2 : ℝ≥0∞)) (mu := (volume : Measure (Phase d)))
    (hp := (by norm_num : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞)))
    (hphi := ContDiffBump.tendsto_rOut_shrinking (R := (1 : ℝ)) (by norm_num))
    (f := f) (s := K) (δ := 2) (by norm_num) hfThick
  have hconvEq (n : ℕ) :
      (bump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f =
        phaseMollify (lionsLocalChainProfile (d := d)) (lionsLocalChainDelta n) f := by
    funext x
    rw [convolution_def]
    let g : Phase d → ℝ := fun y => f y *
      phaseMollifier (lionsLocalChainProfile (d := d)) (lionsLocalChainDelta n) (x - y)
    calc
      (∫ y, (bump n).normed volume y * f (x - y) ∂volume) =
          ∫ y, g (x - y) ∂volume := by
            apply integral_congr_ae
            exact ae_of_all _ (fun y => by
              simp only [g]
              rw [show x - (x - y) = y by abel,
                lionsLocalChainProfileKernelEq]
              simp [bump, mul_comm])
      _ = ∫ y, g y ∂volume := integral_sub_left_eq_self g volume x
      _ = phaseMollify (lionsLocalChainProfile (d := d))
          (lionsLocalChainDelta n) f x := by
            rfl
  have hnorm (n : ℕ) : eLpNorm
      (fun x => phaseMollify (lionsLocalChainProfile (d := d))
        (lionsLocalChainDelta n) f x - f x) 2 (volume.restrict K) =
      eLpNorm ((bump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f - f)
        2 (volume.restrict K) := by
    apply eLpNorm_congr_ae
    exact ae_of_all _ (fun x =>
      congrArg (fun a : ℝ => a - f x) (congrFun (hconvEq n) x).symm)
  have hconv' : Tendsto (fun n => eLpNorm
      ((bump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f - f)
      2 (volume.restrict K)) atTop (𝓝 0) := by
    simpa only [bump, lionsLocalChainBump] using hconv
  simpa only [hnorm] using hconv'


/-- The step in the proof of the localized initial-value chain rule export follows the local
initial-value approximation argument: a normalized shrinking phase bump approximates the initial
datum in local Lebesgue `L²`, hence also in local Gibbs `L²`. -/
theorem lionsLocalChainInitialMollification {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (f : Phase d → ℝ)
    (hf : MemLp f 2 (GKEK.gibbs U ε)) (K : Set (Phase d)) (hK : IsCompact K) :
    ∃ φ : Phase d → ℝ, IsPhaseMollifier φ ∧
      ∃ δ : ℕ → {s : ℝ // 0 < s},
        Tendsto (fun n => (δ n).1) atTop (𝓝 0) ∧
        Tendsto (fun n => eLpNorm
          (fun x => phaseMollify φ (δ n) f x - f x) 2
          ((GKEK.gibbs U ε).restrict K)) atTop (𝓝 0) := by
  let φ : Phase d → ℝ := lionsLocalChainProfile
  let δ : ℕ → {s : ℝ // 0 < s} := lionsLocalChainDelta
  have hφ : IsPhaseMollifier φ := lionsLocalChainProfileIsMollifier
  have hδ : Tendsto (fun n => (δ n).1) atTop (𝓝 0) :=
    lionsLocalChainDeltaTendsto
  have hLebesgue := lionsLocalChainInitialMollificationL2 U ε hε hLip f hf K hK
  have hGibbs : (GKEK.gibbs U ε).restrict K ≤ volume.restrict K :=
    Measure.restrict_mono le_rfl (lionsLocalChainGibbsLeVolume U ε hε hU0)
  have hL2 : Tendsto (fun n => eLpNorm
      (fun x => phaseMollify φ (δ n) f x - f x) 2
      ((GKEK.gibbs U ε).restrict K)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hLebesgue (.of_forall fun _ => zero_le) ?_
    exact Filter.Eventually.of_forall fun n => eLpNorm_mono_measure _ hGibbs
  exact ⟨φ, hφ, δ, hδ, hL2⟩

end GKEK.Internal.Cauchy
