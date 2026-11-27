/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRule
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionMollifiedEndpoints
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionStripConstruction
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison
import GeometricKineticEK.Helper.Cauchy.CaEqKineticLocalChainRule.StripTop
import GeometricKineticEK.Helper.Cauchy.CaEqKineticLocalChainRule.AbsorbSource
import GeometricKineticEK.Helper.Cauchy.CaEqKineticLocalChainRule.MollifiedPairingContinuous
import GeometricKineticEK.Helper.Cauchy.CaEqKineticLocalChainRule.MollifiedPrefixData
import GeometricKineticEK.Helper.Cauchy.CaEqKineticLocalChainRule.MollifiedPrefixLimits
import GeometricKineticEK.Helper.Cauchy.CaEqKineticLocalChainRule.ContinuityFromPrefixes
import GeometricKineticEK.Helper.Cauchy.CaEqKineticLocalChainRule.NonlinearPairingContinuous
import GeometricKineticEK.Helper.Cauchy.CaEqKineticLocalChainRule.RenormalizedDensities
import GeometricKineticEK.Helper.Cauchy.CaEqKineticLocalChainRule.WeightedTimeTest
import GeometricKineticEK.Helper.Cauchy.CaEqKineticLocalChainRule.ScalarBalance

/-! # Positive-time kinetic chain identity -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Convolution Laplacian

namespace GKEK.Internal.Cauchy

private theorem kineticLocalChainRuleGibbsLeVolume {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hU0 : ∀ q, 0 ≤ U q) :
    GKEK.gibbs U ε ≤ volume := by
  change volume.withDensity
    (fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)) ≤ volume
  calc
    _ ≤ volume.withDensity (fun _ : Phase d => (1 : ℝ≥0∞)) := by
      apply withDensity_mono
      filter_upwards [] with x
      apply ENNReal.ofReal_le_one.mpr
      change Real.exp (-GKEK.ham U x / ε) ≤ 1
      rw [Real.exp_le_one_iff]
      have hham : 0 ≤ GKEK.ham U x := by
        rw [GKEK.ham]
        exact add_nonneg (hU0 x.q)
          (div_nonneg (sq_nonneg ‖x.p‖) (by norm_num))
      have hdiv : 0 ≤ GKEK.ham U x / ε := div_nonneg hham hε.le
      rw [neg_div]
      linarith
    _ = volume := withDensity_one

set_option maxHeartbeats 400000 in
-- This compact-set duality proof expands the product-measure `L∞` bound into weak time tests.
set_option linter.style.haveILetI false in
private theorem kineticLocalChainRuleWeaklyContinuousSliceBoundOneSign {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε) (hU0 : ∀ q, 0 ≤ U q)
    (hT : 0 < T) (u : ℝ → Phase d → ℝ)
    (hrep : GKEK.Internal.Cauchy.WeaklyContinuousL2OnStrip U ε T u)
    (hbounded : EssentiallyBoundedOn volume
      (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) (Function.uncurry u))
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (t : ℝ) (ht : t ∈ Icc 0 T) (K : Set (Phase d)) (hK : IsCompact K) :
    ∀ᵐ x ∂((GKEK.gibbs U ε).restrict K),
      σ * u t x ≤ lpNorm (Function.uncurry u) (⊤ : ℝ≥0∞)
        ((volume.restrict (Icc 0 T)).prod volume) := by
  classical
  let μG : Measure (Phase d) := GKEK.gibbs U ε
  let μT : Measure ℝ := volume.restrict (Icc 0 T)
  let μTG : Measure (ℝ × Phase d) := μT.prod μG
  let μTV : Measure (ℝ × Phase d) := μT.prod volume
  let μK : Measure (Phase d) := μG.restrict K
  let M : ℝ := lpNorm (Function.uncurry u) (⊤ : ℝ≥0∞) μTV
  letI instKineticLocalChainRuleSliceGibbsSFinite : SFinite μG := by
    dsimp [μG, GKEK.gibbs]
    infer_instance
  have hGleV : μG ≤ volume := kineticLocalChainRuleGibbsLeVolume U ε hε hU0
  have hμGleV : μTG ≤ μTV := by
    dsimp [μTG, μTV, μT]
    exact Measure.prod_mono le_rfl hGleV
  have hμVeq : μTV = volume.restrict
      (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) := by
    dsimp [μTV, μT]
    simpa only [Measure.volume_eq_prod] using
      (Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume)
        (s := Icc 0 T))
  have huTopV : MemLp (Function.uncurry u) (⊤ : ℝ≥0∞) μTV := by
    rw [hμVeq]
    simpa [EssentiallyBoundedOn] using hbounded
  have hboundProd : ∀ᵐ z ∂μTG,
      ‖Function.uncurry u z‖ ≤ M := by
    have hV := ae_le_lpNorm_exponent_top huTopV
    exact ae_mono hμGleV hV
  have hboundSlices : ∀ᵐ τ ∂μT, ∀ᵐ x ∂μG, ‖u τ x‖ ≤ M := by
    simpa [μTG, μT, μG, Function.uncurry] using
      (Measure.ae_ae_of_ae_prod hboundProd)
  have hboundSlicesTime : ∀ᵐ τ ∂μT, ∀ᵐ x ∂μG, σ * u τ x ≤ M := by
    filter_upwards [hboundSlices] with τ hτ
    filter_upwards [hτ] with x hx
    have habs : |u τ x| ≤ M := by simpa [Real.norm_eq_abs] using hx
    rcases hσ with hσ | hσ
    · simpa [hσ] using (abs_le.mp habs).2
    · rw [hσ]
      linarith [(abs_le.mp habs).1]
  have hKfinite : μG K < ⊤ := by
    calc
      μG K ≤ volume K := Measure.le_iff'.1 hGleV K
      _ < ⊤ := hK.measure_lt_top
  letI instKineticLocalChainRuleSliceFinite : IsFiniteMeasure μK := ⟨by
    simpa [μK] using hKfinite⟩
  have huK : MemLp (u t) 2 μK :=
    (hrep.1 t ht).mono_measure Measure.restrict_le_self
  have hconstK : MemLp (fun _ : Phase d => M) 2 μK := memLp_const M
  let w : Phase d → ℝ := fun x => σ * u t x - M
  have hwK : MemLp w 2 μK := by
    dsimp [w]
    have hσu : MemLp (fun x => σ * u t x) 2 μK := by
      simpa using huK.const_mul σ
    exact hσu.sub hconstK
  let pos : Phase d → ℝ := fun x => max (w x) 0
  have hposK : MemLp pos 2 μK := by
    simpa [pos] using hwK.pos_part
  have hKnull : NullMeasurableSet K μG := hK.measurableSet.nullMeasurableSet
  have hpos : MemLp (K.indicator pos) 2 μG :=
    (memLp_indicator_iff_restrict hKnull).2 hposK
  let v : Phase d → ℝ := K.indicator pos
  let vLp : Lp ℝ 2 μG := MemLp.toLp v hpos
  have hvSupport : Function.support v ⊆ K := by
    intro x hx
    by_contra hxK
    have : v x = 0 := by simp [v, hxK]
    exact (Function.mem_support.mp hx) this
  have hvIntK : Integrable pos μK := hposK.integrable (by norm_num)
  have hvIntOn : IntegrableOn v K μG := by
    change Integrable v μK
    have hvEq : v =ᵐ[μK] pos := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      simp [v, hx]
    exact hvIntK.congr hvEq.symm
  have hvInt : Integrable v μG :=
    (integrableOn_iff_integrable_of_support_subset hvSupport).mp hvIntOn
  have htestMemLp : MemLp (fun x => (σ • vLp) x) 2 μG := Lp.memLp (σ • vLp)
  have hcoeffAE : (fun x => (σ • vLp) x) =ᵐ[μG] fun x => σ * v x := by
    filter_upwards [Lp.coeFn_smul σ vLp, MemLp.coeFn_toLp hpos] with x hσv hv
    have hσv' : (σ • vLp) x = σ * vLp x := by simpa [smul_eq_mul] using hσv
    have hv' : vLp x = v x := hv
    calc
      (σ • vLp) x = σ * vLp x := hσv'
      _ = σ * v x := congrArg (fun y => σ * y) hv'
  have hpairInt (τ : ℝ) (hτ : τ ∈ Icc 0 T) :
      Integrable (fun x => (σ • vLp) x * u τ x) μG := by
    exact memLp_one_iff_integrable.mp
      (htestMemLp.mul (hrep.1 τ hτ))
  have hMvInt : Integrable (fun x => M * v x) μG := hvInt.const_mul M
  let q : ℝ → ℝ := fun τ =>
    (∫ x, (σ • vLp) x * u τ x ∂μG) - M * (∫ x, v x ∂μG)
  have hqcont : ContinuousOn q (Icc 0 T) := by
    have hcont := hrep.2 (σ • vLp)
    dsimp [q]
    exact hcont.sub continuousOn_const
  have hqAE : ∀ᵐ τ ∂μT, q τ ≤ 0 := by
    filter_upwards [hboundSlicesTime, ae_restrict_mem measurableSet_Icc] with τ hτ hτI
    have hprodBound : ∀ᵐ x ∂μG, (σ • vLp) x * u τ x ≤ M * v x := by
      filter_upwards [hcoeffAE, hτ] with x hvx hux
      have hvnonneg : 0 ≤ v x := by
        by_cases hx : x ∈ K
        · simp [v, hx, pos]
        · simp [v, hx]
      rw [hvx]
      calc
        σ * v x * u τ x = v x * (σ * u τ x) := by ring
        _ ≤ v x * M := mul_le_mul_of_nonneg_left hux hvnonneg
        _ = M * v x := by ring
    have hmono := integral_mono_ae (hpairInt τ hτI) hMvInt hprodBound
    have hconst : ∫ x, M * v x ∂μG = M * ∫ x, v x ∂μG := integral_const_mul M v
    dsimp [q]
    rw [hconst] at hmono
    exact sub_nonpos.mpr hmono
  have hqposCont : ContinuousOn (fun τ => max (q τ) 0) (Icc 0 T) := by
    have hsum : ContinuousOn (fun τ => q τ + |q τ|) (Icc 0 T) :=
      hqcont.add hqcont.abs
    have hhalf := hsum.const_mul (1 / 2 : ℝ)
    apply hhalf.congr
    intro τ hτ
    by_cases hsign : 0 ≤ q τ
    · simp [max_eq_left hsign, abs_of_nonneg hsign]
      ring
    · have hsign' : q τ < 0 := lt_of_not_ge hsign
      simp [max_eq_right hsign'.le, abs_of_neg hsign']
  have hqposAE : (fun τ => max (q τ) 0) =ᵐ[μT] fun _ => 0 := by
    filter_upwards [hqAE] with τ hτ
    simp [max_eq_right hτ]
  have hclosedInterior : closure (interior (Icc (0 : ℝ) T)) = Icc 0 T :=
    closure_interior_Icc (ne_of_lt hT)
  have hqposEq : ∀ τ ∈ Icc (0 : ℝ) T, max (q τ) 0 = 0 :=
    Measure.eqOn_of_ae_eq hqposAE hqposCont continuousOn_const (by
      rw [hclosedInterior]
      )
  have hqT : q t ≤ 0 := by
    have h := hqposEq t ht
    by_contra hbad
    have hpos : 0 < max (q t) 0 :=
      lt_of_lt_of_le (lt_of_not_ge hbad) (le_max_left _ _)
    rw [h] at hpos
    exact (lt_irrefl 0) hpos
  have hpairAt :
      (∫ x, (σ • vLp) x * u t x ∂μG) - M * (∫ x, v x ∂μG) =
        ∫ x, v x ^ 2 ∂μG := by
    have hcalc : ∀ᵐ x ∂μG, v x * (σ * u t x - M) = v x ^ 2 := by
      filter_upwards [] with x
      by_cases hx : x ∈ K
      · by_cases ha : 0 ≤ σ * u t x - M
        · simp only [v, Set.indicator_of_mem hx, pos, w, max_eq_left ha]
          ring
        · have ha' : σ * u t x - M < 0 := lt_of_not_ge ha
          simp [v, hx, pos, w, max_eq_right ha'.le]
      · simp [v, hx]
    calc
      _ = (∫ x, v x * (σ * u t x) ∂μG) - M * (∫ x, v x ∂μG) := by
        congr 1
        apply integral_congr_ae
        filter_upwards [hcoeffAE] with x hx
        rw [hx]
        ring
      _ = (∫ x, v x * (σ * u t x) ∂μG) - ∫ x, M * v x ∂μG := by
        rw [integral_const_mul]
      _ = ∫ x, (v x * (σ * u t x) - M * v x) ∂μG := by
        have hσu : MemLp (fun x => σ * u t x) 2 μG := (hrep.1 t ht).const_mul σ
        have hvu : Integrable (fun x => v x * (σ * u t x)) μG :=
          memLp_one_iff_integrable.mp (hpos.mul hσu)
        rw [integral_sub hvu hMvInt]
      _ = ∫ x, v x ^ 2 ∂μG := by
        apply integral_congr_ae
        filter_upwards [hcalc] with x hx
        calc
          v x * (σ * u t x) - M * v x = v x * (σ * u t x - M) := by ring
          _ = v x ^ 2 := hx
  have hposSq : 0 ≤ ∫ x, v x ^ 2 ∂μG := by
    apply integral_nonneg_of_ae
    exact Filter.Eventually.of_forall (fun x => sq_nonneg _)
  have hle : ∫ x, v x ^ 2 ∂μG ≤ 0 := by
    change (∫ x, (σ • vLp) x * u t x ∂μG) -
      M * (∫ x, v x ∂μG) ≤ 0 at hqT
    rw [hpairAt] at hqT
    exact hqT
  have hzero : ∫ x, v x ^ 2 ∂μG = 0 := le_antisymm hle hposSq
  have hvSqInt : Integrable (fun x => v x ^ 2) μG := by
    have hsq : MemLp (fun x => v x * v x) 1 μG := hpos.mul hpos
    simpa [pow_two] using (memLp_one_iff_integrable.mp hsq)
  have hvZeroSq : (fun x => v x ^ 2) =ᵐ[μG] fun _ => 0 := by
    have hnonneg : 0 ≤ᵐ[μG] fun x => v x ^ 2 :=
      Filter.Eventually.of_forall (fun x => sq_nonneg _)
    exact (integral_eq_zero_iff_of_nonneg_ae hnonneg hvSqInt).mp hzero
  have hvZero : v =ᵐ[μG] 0 := by
    filter_upwards [hvZeroSq] with x hx
    exact (sq_eq_zero_iff.mp hx)
  filter_upwards [ae_restrict_of_ae hvZero, ae_restrict_mem hK.measurableSet] with x hx hxK
  have hposZero : pos x = 0 := by simpa [v, hxK] using hx
  have hle : σ * u t x - M ≤ 0 := by
    by_contra hnot
    have hlt : 0 < σ * u t x - M := lt_of_not_ge hnot
    have hpositive : 0 < pos x := by
      dsimp [pos]
      exact lt_of_lt_of_le (by simpa [w] using hlt) (le_max_left (w x) 0)
    rw [hposZero] at hpositive
    exact (lt_irrefl 0) hpositive
  linarith

private theorem kineticLocalChainRuleWeaklyContinuousSliceBound {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε) (hU0 : ∀ q, 0 ≤ U q)
    (hT : 0 < T) (u : ℝ → Phase d → ℝ)
    (hrep : GKEK.Internal.Cauchy.WeaklyContinuousL2OnStrip U ε T u)
    (hbounded : EssentiallyBoundedOn volume
      (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) (Function.uncurry u))
    (t : ℝ) (ht : t ∈ Icc 0 T) (K : Set (Phase d)) (hK : IsCompact K) :
    ∀ᵐ x ∂((GKEK.gibbs U ε).restrict K),
      ‖u t x‖ ≤ lpNorm (Function.uncurry u) (⊤ : ℝ≥0∞)
        ((volume.restrict (Icc 0 T)).prod volume) := by
  have hupper := kineticLocalChainRuleWeaklyContinuousSliceBoundOneSign
    U ε T hε hU0 hT u hrep hbounded 1 (Or.inl rfl) t ht K hK
  have hlower := kineticLocalChainRuleWeaklyContinuousSliceBoundOneSign
    U ε T hε hU0 hT u hrep hbounded (-1) (Or.inr rfl) t ht K hK
  have hM : 0 ≤ lpNorm (Function.uncurry u) (⊤ : ℝ≥0∞)
      ((volume.restrict (Icc 0 T)).prod volume) := lpNorm_nonneg
  filter_upwards [hupper, hlower] with x hxupper hxlower
  have huper : u t x ≤ lpNorm (Function.uncurry u) (⊤ : ℝ≥0∞)
      ((volume.restrict (Icc 0 T)).prod volume) := by simpa using hxupper
  have hulower : -lpNorm (Function.uncurry u) (⊤ : ℝ≥0∞)
      ((volume.restrict (Icc 0 T)).prod volume) ≤ u t x := by linarith
  have habs := abs_le.mpr ⟨hulower, huper⟩
  simpa [Real.norm_eq_abs] using habs

private theorem kineticLocalChainRuleWeaklyContinuousSliceBoundVolume {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (hT : 0 < T) (u : ℝ → Phase d → ℝ)
    (hrep : GKEK.Internal.Cauchy.WeaklyContinuousL2OnStrip U ε T u)
    (hbounded : EssentiallyBoundedOn volume
      (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) (Function.uncurry u))
    (t : ℝ) (ht : t ∈ Icc 0 T) (K : Set (Phase d)) (hK : IsCompact K) :
    ∀ᵐ x ∂(volume.restrict K),
      ‖u t x‖ ≤ lpNorm (Function.uncurry u) (⊤ : ℝ≥0∞)
        ((volume.restrict (Icc 0 T)).prod volume) := by
  have hGibbs := kineticLocalChainRuleWeaklyContinuousSliceBound
    U ε T hε hU0 hT u hrep hbounded t ht K hK
  have hρdata := weightedTestsEquivalenceDensityContinuousOn U ε hε Set.univ
    (hLip.continuous.continuousOn.mono (Set.subset_univ _))
  let ρ : Phase d → ℝ := GKEK.gibbsDensity U ε
  let w : Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (ρ x)
  have hwmeas : Measurable w := by
    exact ENNReal.measurable_ofReal.comp (continuousOn_univ.mp hρdata.1).measurable
  have hGibbsAE : ∀ᵐ x ∂(volume.withDensity w).restrict K,
      ‖u t x‖ ≤ lpNorm (Function.uncurry u) (⊤ : ℝ≥0∞)
        ((volume.restrict (Icc 0 T)).prod volume) := by
    simpa [GKEK.gibbs, GKEK.gibbsDensity, GKEK.ham, ρ, w] using hGibbs
  have hGibbsAE' : ∀ᵐ x ∂(volume.withDensity w),
      x ∈ K → ‖u t x‖ ≤ lpNorm (Function.uncurry u) (⊤ : ℝ≥0∞)
        ((volume.restrict (Icc 0 T)).prod volume) :=
    (ae_restrict_iff' hK.measurableSet).mp hGibbsAE
  have hVolumeAE := (ae_withDensity_iff hwmeas).mp hGibbsAE'
  rw [ae_restrict_iff' hK.measurableSet]
  filter_upwards [hVolumeAE] with x hx
  intro hxK
  have hwpos : 0 < w x := by
    dsimp [w, ρ, GKEK.gibbsDensity]
    positivity
  exact hx (ne_of_gt hwpos) hxK

set_option linter.style.haveILetI false in
private theorem kineticLocalChainRulePhaseVolumeIsNegInvariant {d : ℕ} :
    Measure.IsNegInvariant (volume : Measure (Phase d)) := by
  letI instKineticLocalChainRulePhasePseudoMetrizable :
      TopologicalSpace.PseudoMetrizableSpace (Phase d) := inferInstance
  letI instKineticLocalChainRulePhaseInnerRegular :
      (volume : Measure (Phase d)).InnerRegular :=
    Measure.instInnerRegularOfPseudoMetrizableSpaceOfSigmaCompactSpaceOfBorelSpaceOfSigmaFinite
      volume
  exact Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular volume

set_option linter.style.haveILetI false in
private theorem kineticLocalChainRulePhaseMollifierIntegral {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    ∫ x, phaseMollifier φ δ x ∂(volume : Measure (Phase d)) = 1 := by
  let a : ℝ := δ.1⁻¹
  letI instKineticLocalChainRulePhaseVolumeNegInvariant :
      Measure.IsNegInvariant (volume : Measure (Phase d)) :=
    kineticLocalChainRulePhaseVolumeIsNegInvariant
  have ha : 0 < a := by simp [a, δ.2]
  have hscale := Measure.integral_comp_smul (μ := (volume : Measure (Phase d))) φ a
  have hfinrank : Module.finrank ℝ (Phase d) = 2 * d := by
    calc
      Module.finrank ℝ (Phase d) = Module.finrank ℝ (Pos d × Pos d) :=
        (WithLp.linearEquiv 2 ℝ (Pos d × Pos d)).finrank_eq
      _ = Module.finrank ℝ (Pos d) + Module.finrank ℝ (Pos d) := Module.finrank_prod
      _ = 2 * d := by simp [Pos, two_mul]
  have hp : 0 < a ^ (2 * d) := pow_pos ha _
  have hnorm : (∫ x, phaseMollifier φ δ x ∂volume) =
      a ^ (2 * d) * ∫ x, φ (a • x) ∂volume := by
    simp only [phaseMollifier, a, ← integral_const_mul]
  rw [hnorm, hscale, hfinrank, hφ.2.2.2.2]
  rw [abs_of_pos (inv_pos.mpr hp)]
  simp only [smul_eq_mul]
  calc
    a ^ (2 * d) * ((a ^ (2 * d))⁻¹ * 1) = a ^ (2 * d) * (a ^ (2 * d))⁻¹ := by rw [mul_one]
    _ = 1 := mul_inv_cancel₀ (pow_ne_zero _ (ne_of_gt ha))

set_option linter.style.haveILetI false in
private theorem kineticLocalChainRulePhaseMollifyLinfBound {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f : Phase d → ℝ) (M : ℝ)
    (hbound : ∀ᵐ y ∂volume, ‖f y‖ ≤ M) :
    ∀ x, ‖phaseMollify φ δ f x‖ ≤ M := by
  letI instKineticLocalChainRuleMollifyPhaseNegInvariant :
      (volume : Measure (Phase d)).IsNegInvariant :=
    kineticLocalChainRulePhaseVolumeIsNegInvariant
  let k : Phase d → ℝ := phaseMollifier φ δ
  have hkprops := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hkcd : ContDiff ℝ ∞ k := by simpa [k] using hkprops.1.1
  have hkcpt : HasCompactSupport k := by simpa [k] using hkprops.1.2
  have hki : Integrable k volume := hkcd.continuous.integrable_of_hasCompactSupport hkcpt
  have hknorm : ∫ y, ‖k y‖ ∂volume = 1 := by
    calc
      ∫ y, ‖k y‖ ∂volume = ∫ y, phaseMollifier φ δ y ∂volume := by
        apply integral_congr_ae
        filter_upwards with y
        have hky : 0 ≤ k y := by
          simp only [k, phaseMollifier]
          exact mul_nonneg (pow_nonneg (inv_nonneg.mpr δ.2.le) _) (hφ.2.1 _)
        rw [Real.norm_eq_abs, abs_of_nonneg hky]
      _ = 1 := kineticLocalChainRulePhaseMollifierIntegral φ hφ δ
  intro x
  have hshift : Integrable (fun y => ‖k (x-y)‖) volume := hki.norm.comp_sub_left x
  have hdom : ∀ᵐ y ∂volume, ‖f y * k (x-y)‖ ≤ M * ‖k (x-y)‖ := by
    filter_upwards [hbound] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  calc
    ‖phaseMollify φ δ f x‖ = ‖∫ y, f y * k (x-y) ∂volume‖ := by
      simp [phaseMollify, k]
    _ ≤ ∫ y, M * ‖k (x-y)‖ ∂volume := norm_integral_le_of_norm_le
      (hshift.const_mul M) hdom
    _ = M * ∫ y, ‖k (x-y)‖ ∂volume := by rw [integral_const_mul]
    _ = M * ∫ y, ‖k y‖ ∂volume := by
      congr 1
      exact integral_sub_left_eq_self (fun y : Phase d => ‖k y‖) volume x
    _ = M := by rw [hknorm, mul_one]

set_option maxHeartbeats 400000 in
-- This endpoint composition step uses fixed-time approximation and compact-set duality.
set_option linter.style.haveILetI false in
private theorem kineticLocalChainRuleMollifiedEndpointPairing {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (hT : 0 < T) (u : ℝ → Phase d → ℝ)
    (hrep : GKEK.Internal.Cauchy.WeaklyContinuousL2OnStrip U ε T u)
    (hbounded : EssentiallyBoundedOn volume
      (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) (Function.uncurry u))
    (t : ℝ) (ht : t ∈ Icc 0 T) (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (χ : Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : ℕ → {δ : ℝ // 0 < δ})
    (hδlim : Tendsto (fun n => (δ n).1) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, χ x * β (phaseMollify φ (δ n) (u t) x)
      ∂GKEK.gibbs U ε) atTop
      (𝓝 (∫ x, χ x * β (u t x) ∂GKEK.gibbs U ε)) := by
  classical
  let K : Set (Phase d) := tsupport χ
  let μ : Measure (Phase d) := (GKEK.gibbs U ε).restrict K
  let M : ℝ := lpNorm (Function.uncurry u) (⊤ : ℝ≥0∞)
    ((volume.restrict (Icc 0 T)).prod volume)
  have hM : 0 ≤ M := lpNorm_nonneg
  have hK : IsCompact K := by
    simpa [K] using hχ.2.isCompact
  have hKmeas : MeasurableSet K := hK.measurableSet
  obtain ⟨R₀, hR₀⟩ := hK.exists_bound_of_continuousOn
    (continuous_norm.continuousOn : ContinuousOn (fun x : Phase d => ‖x‖) K)
  let R : ℝ := max R₀ 0
  have hKball : K ⊆ Metric.closedBall (0 : Phase d) R := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
    calc
      ‖x‖ = ‖‖x‖‖ := by simp
      _ ≤ R := (hR₀ x hx).trans (le_max_left _ _)
  have hGleV : GKEK.gibbs U ε ≤ volume :=
    kineticLocalChainRuleGibbsLeVolume U ε hε hU0
  have hμle : μ ≤ volume.restrict K := by
    dsimp [μ]
    exact Measure.restrict_mono le_rfl hGleV
  have hμfinite : μ Set.univ < ⊤ := by
    calc
      μ Set.univ ≤ (volume.restrict K) Set.univ := Measure.le_iff'.1 hμle Set.univ
      _ = volume K := by simp
      _ < ⊤ := hK.measure_lt_top
  letI instKineticLocalChainRuleEndpointFiniteMeasure : IsFiniteMeasure μ := ⟨hμfinite⟩
  let K' : Set (Phase d) := Metric.closedBall 0 (R + 1)
  have hK' : IsCompact K' := isCompact_closedBall _ _
  have huBound' := kineticLocalChainRuleWeaklyContinuousSliceBoundVolume
    U ε T hε hLip hU0 hT u hrep hbounded t ht K' hK'
  have huCutBound : ∀ᵐ y ∂volume,
      ‖K'.indicator (u t) y‖ ≤ M := by
    have hlocal := (ae_restrict_iff' hK'.measurableSet).mp huBound'
    filter_upwards [hlocal] with y hy
    by_cases hyK : y ∈ K'
    · simpa [Set.indicator, hyK] using hy
    · simp [Set.indicator, hyK, hM]
  let fcut : Phase d → ℝ := K'.indicator (u t)
  have hboundActual : ∀ᵐ x ∂μ, ‖u t x‖ ≤ M := by
    simpa [μ, M] using
      kineticLocalChainRuleWeaklyContinuousSliceBound U ε T hε hU0 hT u hrep
        hbounded t ht K hK
  have hconvVol : Tendsto
      (fun n => eLpNorm (fun x => phaseMollify φ (δ n) (u t) x - u t x)
        2 (volume.restrict K)) atTop (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · intro a ha
      exact False.elim (not_lt_of_ge bot_le ha)
    · intro a ha
      obtain ⟨δ₀, hδ₀, hsmall⟩ :=
        pdeKineticEvolutionMollifiedEndpoints_fixedTimeLocalL2Convergence
          U ε T hε hLip hU0 u hrep φ hφ K hK t ht a ha
      have hδevent : ∀ᶠ n in atTop, (δ n).1 < δ₀ :=
        hδlim.eventually (Iio_mem_nhds hδ₀)
      filter_upwards [hδevent] with n hn
      exact hsmall (δ n) hn
  have hconv : Tendsto
      (fun n => eLpNorm (fun x => phaseMollify φ (δ n) (u t) x - u t x) 2 μ)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hconvVol
      (Filter.Eventually.of_forall fun _ => bot_le)
    filter_upwards [] with n
    exact eLpNorm_mono_measure _ hμle
  have hδsmall : ∀ᶠ n in atTop, (δ n).1 < 1 :=
    hδlim.eventually (Iio_mem_nhds (by norm_num))
  have hvBound : ∀ᶠ n in atTop, ∀ᵐ x ∂μ,
      ‖phaseMollify φ (δ n) (u t) x‖ ≤ M := by
    filter_upwards [hδsmall] with n hn
    have hbound : ∀ x ∈ K, ‖phaseMollify φ (δ n) (u t) x‖ ≤ M := by
      intro x hx
      have hkernelEq : phaseMollify φ (δ n) (u t) x =
          phaseMollify φ (δ n) fcut x := by
        unfold phaseMollify fcut
        apply integral_congr_ae
        filter_upwards with y
        by_cases hker : phaseMollifier φ (δ n) (x-y) = 0
        · simp [hker]
        · have hts := subset_tsupport (phaseMollifier φ (δ n))
            (Function.mem_support.mpr hker)
          have hrad := (phaseMollifier_isPhaseTest_and_support φ hφ (δ n)).2.1 hts
          have hdist : ‖x-y‖ ≤ (δ n).1 := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using hrad
          have hybound : y ∈ K' := by
            have hyNorm : ‖y‖ ≤ R + 1 := by
              have htriangle : ‖y‖ ≤ ‖x‖ + ‖x-y‖ := by
                calc
                  ‖y‖ = ‖x - (x-y)‖ := by congr 1; abel
                  _ ≤ ‖x‖ + ‖x-y‖ := norm_sub_le _ _
              exact htriangle.trans (by
                have hxbound : ‖x‖ ≤ R := by
                  simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hKball hx
                linarith [hdist, hn])
            simpa [K', Metric.mem_closedBall, dist_eq_norm] using hyNorm
          simp [Set.indicator, hybound]
      rw [hkernelEq]
      exact kineticLocalChainRulePhaseMollifyLinfBound φ hφ (δ n) fcut M
        huCutBound x
    exact ae_restrict_of_forall_mem hKmeas hbound
  have hχbound : ∃ B : ℝ, ∀ x ∈ K, ‖χ x‖ ≤ B :=
    hK.exists_bound_of_continuousOn
      hχ.1.continuous.continuousOn
  obtain ⟨B₀, hB₀⟩ := hχbound
  let Bχ : ℝ := max B₀ 0
  have hBχ : 0 ≤ Bχ := le_max_right _ _
  have hχae : ∀ᵐ x ∂μ, ‖χ x‖ ≤ Bχ := by
    filter_upwards [ae_restrict_mem hKmeas] with x hx
    exact (hB₀ x hx).trans (le_max_left _ _)
  have hχmeas : AEStronglyMeasurable χ μ :=
    hχ.1.continuous.aestronglyMeasurable
  have hχtop : MemLp χ (⊤ : ℝ≥0∞) μ := memLp_top_of_bound hχmeas Bχ hχae
  have hχmem : MemLp χ 2 μ := hχtop.mono_exponent (by norm_num)
  have hν : μ ≤ (1 : NNReal) • μ := by simp
  have hrepμ : MemLp (u t) 2 μ := by
    dsimp [μ]
    exact (hrep.1 t ht).mono_measure Measure.restrict_le_self
  have hpair := localChainNonlinearLimit_weightedPairing μ μ 1 hν (u t)
    (fun n x => phaseMollify φ (δ n) (u t) x) χ hχmem β
    (hβ.of_le (by norm_num)) M hrepμ.aestronglyMeasurable
    hboundActual hvBound hconv
  have hsupport (n : ℕ) :
      ∫ x, χ x * β (phaseMollify φ (δ n) (u t) x) ∂GKEK.gibbs U ε =
        ∫ x in K, χ x * β (phaseMollify φ (δ n) (u t) x) ∂GKEK.gibbs U ε := by
    rw [← setIntegral_univ]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
      (subset_univ K)
    intro x hx
    have hχzero : χ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx.2 (by simpa [K] using h))
    simp [hχzero]
  have hsupportLimit :
      ∫ x, χ x * β (u t x) ∂GKEK.gibbs U ε =
        ∫ x in K, χ x * β (u t x) ∂GKEK.gibbs U ε := by
    rw [← setIntegral_univ]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
      (subset_univ K)
    intro x hx
    have hχzero : χ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx.2 (by simpa [K] using h))
    simp [hχzero]
  have hpairμ : Tendsto
      (fun n => ∫ x, χ x * β (phaseMollify φ (δ n) (u t) x) ∂μ) atTop
      (𝓝 (∫ x, χ x * β (u t x) ∂μ)) := by
    have hfun : (fun n => ∫ x, χ x * β (phaseMollify φ (δ n) (u t) x) ∂μ) =
        (fun n => ∫ x, β (phaseMollify φ (δ n) (u t) x) * χ x ∂μ) := by
      funext n
      apply integral_congr_ae
      filter_upwards [] with x
      ring
    have hlim : ∫ x, χ x * β (u t x) ∂μ = ∫ x, β (u t x) * χ x ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      ring
    rw [hfun, hlim]
    exact hpair
  have hpair' : Tendsto
      (fun n => ∫ x in K, χ x * β (phaseMollify φ (δ n) (u t) x)
        ∂GKEK.gibbs U ε) atTop
      (𝓝 (∫ x in K, χ x * β (u t x) ∂GKEK.gibbs U ε)) := by
    have hfun : (fun n => ∫ x in K, χ x * β (phaseMollify φ (δ n) (u t) x)
        ∂GKEK.gibbs U ε) =
        (fun n => ∫ x, χ x * β (phaseMollify φ (δ n) (u t) x) ∂μ) := by
      funext n
      rfl
    have hlim : ∫ x in K, χ x * β (u t x) ∂GKEK.gibbs U ε =
        ∫ x, χ x * β (u t x) ∂μ := rfl
    rw [hfun, hlim]
    exact hpairμ
  have hpairGlobal : Tendsto
      (fun n => ∫ x, χ x * β (phaseMollify φ (δ n) (u t) x)
        ∂GKEK.gibbs U ε) atTop
      (𝓝 (∫ x, χ x * β (u t x) ∂GKEK.gibbs U ε)) := by
    have hfun : (fun n => ∫ x, χ x * β (phaseMollify φ (δ n) (u t) x)
        ∂GKEK.gibbs U ε) =
        (fun n => ∫ x in K, χ x * β (phaseMollify φ (δ n) (u t) x)
          ∂GKEK.gibbs U ε) := by
      funext n
      exact hsupport n
    have hlim : ∫ x, χ x * β (u t x) ∂GKEK.gibbs U ε =
        ∫ x in K, χ x * β (u t x) ∂GKEK.gibbs U ε := hsupportLimit
    rw [hfun, hlim]
    exact hpair'
  exact hpairGlobal

private theorem kineticLocalChainRuleClosedTimeRestrict {T : ℝ} :
    volume.restrict (Icc 0 T) = volume.restrict (Ioo 0 T) := by
  have hAE : Icc (0 : ℝ) T =ᵐ[volume] Ioo 0 T := by
    have h0 : ∀ᵐ t : ℝ ∂(volume : Measure ℝ), t ≠ 0 :=
      ae_iff.mpr (by simp)
    have hT : ∀ᵐ t : ℝ ∂(volume : Measure ℝ), t ≠ T :=
      ae_iff.mpr (by simp)
    filter_upwards [h0, hT] with t ht0 htT
    simp only [Set.mem_Icc, Set.mem_Ioo]
    constructor
    · rintro ⟨h0t, htT'⟩
      exact ⟨lt_of_le_of_ne h0t (Ne.symm ht0), lt_of_le_of_ne htT' htT⟩
    · rintro ⟨h0t, htT'⟩
      exact ⟨h0t.le, htT'.le⟩
  exact Measure.restrict_congr_set hAE

private theorem kineticLocalChainRuleIntervalRestrict {a b : ℝ} :
    volume.restrict (Icc a b) = volume.restrict (Ioo a b) := by
  have hA : ∀ᵐ t : ℝ ∂(volume : Measure ℝ), t ≠ a := by
    exact ae_iff.mpr (by simp)
  have hB : ∀ᵐ t : ℝ ∂(volume : Measure ℝ), t ≠ b := by
    exact ae_iff.mpr (by simp)
  have hAE : Icc a b =ᵐ[volume] Ioo a b := by
    filter_upwards [hA, hB] with t hta htb
    simp only [Set.mem_Icc, Set.mem_Ioo]
    constructor
    · rintro ⟨hat, htb'⟩
      exact ⟨lt_of_le_of_ne hat (Ne.symm hta), lt_of_le_of_ne htb' htb⟩
    · rintro ⟨hat, htb'⟩
      exact ⟨hat.le, htb'.le⟩
  exact Measure.restrict_congr_set hAE

private theorem kineticLocalChainRuleIntegralEqOfTSupportSubset {f : ℝ → ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) (hfs : tsupport f ⊆ s) :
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

private theorem kineticLocalChainRuleGradientScale {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (c : ℝ) (f : E → ℝ) (x : E) (hf : DifferentiableAt ℝ f x) :
    gradient (fun y => c * f y) x = c • gradient f x := by
  unfold gradient
  rw [fderiv_const_mul hf c]
  simp

private theorem kineticLocalChainRuleProductAdjoint {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (θ : ℝ → ℝ) (χ : Phase d → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (t : ℝ) (x : Phase d) :
    GKEK.gibbsAdjointTestOperator .forward U γ ε
        (fun z : ℝ × Phase d => θ z.1 * χ z.2) (t, x) =
      θ t * GKEK.adjOp U γ ε (fun z : ℝ × Phase d => χ z.2) (0, x) := by
  have hphaseq : ContDiff ℝ ∞ (fun q : Pos d => Phase.mk q x.p) := by
    change ContDiff ℝ ∞ (fun q => WithLp.toLp 2 (q, x.p))
    exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
  have hphasep : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk x.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (x.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hχq : ContDiff ℝ ∞ (fun q : Pos d => χ (Phase.mk q x.p)) :=
    hχ.comp hphaseq
  have hχp : ContDiff ℝ ∞ (fun p : Pos d => χ (Phase.mk x.q p)) :=
    hχ.comp hphasep
  have hq : GKEK.gradQ (fun z : ℝ × Phase d => θ z.1 * χ z.2) (t, x) =
      θ t • GKEK.gradQ (fun z : ℝ × Phase d => χ z.2) (0, x) := by
    change gradient (fun q : Pos d => θ t * χ (Phase.mk q x.p)) x.q = _
    exact kineticLocalChainRuleGradientScale (θ t) _ x.q
      (hχq.differentiable (by norm_num) x.q)
  have hp : GKEK.gradP (fun z : ℝ × Phase d => θ z.1 * χ z.2) (t, x) =
      θ t • GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0, x) := by
    change gradient (fun p : Pos d => θ t * χ (Phase.mk x.q p)) x.p = _
    exact kineticLocalChainRuleGradientScale (θ t) _ x.p
      (hχp.differentiable (by norm_num) x.p)
  have hlap : GKEK.lapP (fun z : ℝ × Phase d => θ z.1 * χ z.2) (t, x) =
      θ t * GKEK.lapP (fun z : ℝ × Phase d => χ z.2) (0, x) := by
    change Δ (fun p : Pos d => θ t * χ (Phase.mk x.q p)) x.p = _
    have h := InnerProductSpace.laplacian_smul (𝕜 := ℝ)
      (f := fun p : Pos d => χ (Phase.mk x.q p)) (x := x.p) (θ t)
      (hχp.contDiffAt.of_le (by simp))
    have hfun : (fun p : Pos d => θ t * χ (Phase.mk x.q p)) =
        θ t • (fun p : Pos d => χ (Phase.mk x.q p)) := by
      funext p
      simp
    rw [hfun]
    simpa [GKEK.lapP] using h
  change GKEK.adjOp U γ ε (fun z : ℝ × Phase d => θ z.1 * χ z.2) (t, x) = _
  simp only [GKEK.adjOp]
  rw [hq, hp, hlap]
  simp only [real_inner_smul_right]
  ring

private theorem kineticLocalChainRuleProductTimeDerivative {d : ℕ}
    (θ : ℝ → ℝ) (χ : Phase d → ℝ) (t : ℝ) (x : Phase d) :
    GKEK.dT (fun z : ℝ × Phase d => θ z.1 * χ z.2) (t, x) =
      deriv θ t * χ x := by
  simp [GKEK.dT]

private theorem kineticLocalChainRuleProductTestOperator {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (θ : ℝ → ℝ) (χ : Phase d → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (t : ℝ) (x : Phase d) :
    -GKEK.dT (fun z : ℝ × Phase d => θ z.1 * χ z.2) (t, x) -
        GKEK.gibbsAdjointTestOperator .forward U γ ε
          (fun z : ℝ × Phase d => θ z.1 * χ z.2) (t, x) =
      -(deriv θ t * χ x) - θ t *
        GKEK.adjOp U γ ε (fun z : ℝ × Phase d => χ z.2) (0, x) := by
  have hA := kineticLocalChainRuleProductAdjoint U γ ε θ χ hχ t x
  rw [kineticLocalChainRuleProductTimeDerivative, hA]

private theorem kineticLocalChainRuleWeakLineDerivativeOfTestIdentity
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
  have hD := kineticLocalChainRuleIntegralEqOfTSupportSubset measurableSet_Ioo hprodD
  have hG := kineticLocalChainRuleIntegralEqOfTSupportSubset measurableSet_Ioo hprodG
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

private theorem kineticLocalChainRuleWeakIntervalEndpoint
    {a b : ℝ} (hab : a < b) (f g : ℝ → ℝ)
    (hfcont : ContinuousOn f (Icc a b))
    (hf : LocallyIntegrableOn f (Ioo a b) volume)
    (hg : IntegrableOn g (Ioo a b) volume)
    (hidentity : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo a b →
      ∫ t in Ioo a b, -(deriv θ t * f t) ∂volume =
        ∫ t in Ioo a b, θ t * g t ∂volume) :
    f b - f a = ∫ t in Icc a b, g t ∂volume := by
  have hgloc : LocallyIntegrableOn g (Ioo a b) volume := hg.locallyIntegrableOn
  have hweak := kineticLocalChainRuleWeakLineDerivativeOfTestIdentity f g hf
    hgloc hidentity
  obtain ⟨v, hvcont, hveq⟩ := hweak.exists_continuousOn_ae_eq hg
  have hveq' : f =ᵐ[volume.restrict (Icc a b)] v := by
    rw [kineticLocalChainRuleIntervalRestrict]
    exact hveq
  have hEqOn := Measure.eqOn_of_ae_eq hveq' hfcont hvcont (by
    rw [closure_interior_Icc hab.ne]
    )
  have hFTC := hweak.integral_eq_sub hg hvcont hveq
    (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le)
  have hIcc : ∫ t in Icc a b, g t ∂volume = ∫ t in a..b, g t ∂volume := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab.le]
  have hA : v a = f a := (hEqOn ⟨le_rfl, hab.le⟩).symm
  have hB : v b = f b := (hEqOn ⟨hab.le, le_rfl⟩).symm
  rw [← hIcc, hA, hB] at hFTC
  linarith

set_option linter.style.haveILetI false in
private theorem kineticLocalChainRuleClosedStripMeasureEq {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) :
    (volume.prod (GKEK.gibbs U ε)).restrict
        (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) =
      (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε) := by
  letI instKineticLocalChainRuleGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  calc
    (volume.prod (GKEK.gibbs U ε)).restrict
        (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) =
        (volume.restrict (Icc 0 T)).prod ((GKEK.gibbs U ε).restrict univ) := by
          exact (Measure.prod_restrict (μ := volume) (ν := GKEK.gibbs U ε)
            (Icc 0 T) (Set.univ : Set (Phase d))).symm
    _ = (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε) := by
      simp [kineticLocalChainRuleClosedTimeRestrict]

set_option linter.style.haveILetI false in
/-- Intermediate result for equation (ca:eq:kinetic-local-chain-rule): the finite-strip weak
equation gives the ordinary interior parabolic equation with source `g - κu`. -/
theorem kineticLocalChainRuleOrdinaryInteriorEquation {d : ℕ}
    (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hT : 0 < T) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (f : Phase d → ℝ)
    (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hweak : GKEK.KineticCauchyWeakForm .forward U γ ε T f g κ u)
    (hbounded : EssentiallyBoundedOn volume
      (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) (Function.uncurry u)) :
    ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ →
      tsupport ψ ⊆ Ioo 0 T ×ˢ (Set.univ : Set (Phase d)) →
      GKEK.OrdinaryParabolicTestPairing .forward
        (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) U γ ε
        (Function.uncurry u) ψ =
        ∫ z in Ioo 0 T ×ˢ (Set.univ : Set (Phase d)),
          (g z - κ z.2 * u z.1 z.2) * ψ z ∂(volume.prod volume) := by
  classical
  let μstrip : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  let μclosed : Measure (ℝ × Phase d) :=
    (volume.prod (GKEK.gibbs U ε)).restrict
      (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))
  letI instKineticLocalChainRuleGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  have hρdata := weightedTestsEquivalenceDensityContinuousOn U ε hε Set.univ
    (hLip.continuous.continuousOn.mono (Set.subset_univ _))
  letI instKineticLocalChainRuleGibbsLocallyFinite :
      IsLocallyFiniteMeasure (GKEK.gibbs U ε) := by
    change IsLocallyFiniteMeasure
      (volume.withDensity fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x))
    exact IsLocallyFiniteMeasure.withDensity_ofReal
      (continuousOn_univ.mp hρdata.1)
  have hGibbsLeVol := kineticLocalChainRuleGibbsLeVolume U ε hε hU0
  have hstripLeVol : μstrip ≤
      (volume.prod volume).restrict (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) := by
    have hprod := Measure.prod_mono (μ := volume.restrict (Ioo 0 T))
      (ν := GKEK.gibbs U ε) (μ' := volume.restrict (Ioo 0 T))
      (ν' := volume) le_rfl hGibbsLeVol
    have hrestrict :
        (volume.prod volume).restrict
            (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) =
          (volume.restrict (Ioo 0 T)).prod volume := by
      simpa [Measure.restrict_univ] using
        (Measure.prod_restrict (μ := volume) (ν := volume) (Ioo 0 T)
          (Set.univ : Set (Phase d))).symm
    rw [show μstrip = (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε) by rfl,
      hrestrict]
    exact hprod
  have hopenSubclosed : Ioo 0 T ×ˢ (Set.univ : Set (Phase d)) ⊆
      Icc 0 T ×ˢ (Set.univ : Set (Phase d)) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨Ioo_subset_Icc_self ht, hx⟩
  have hstripClosedLeVol : μstrip ≤
      volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) := by
    exact hstripLeVol.trans (Measure.restrict_mono_set volume hopenSubclosed)
  have hclosedEq : μclosed = μstrip := by
    dsimp [μclosed, μstrip]
    exact kineticLocalChainRuleClosedStripMeasureEq U ε T
  have hGTop : MemLp g (⊤ : ℝ≥0∞) μstrip := by
    have hg : MemLp g (⊤ : ℝ≥0∞)
        ((volume.prod volume).restrict
          (Ioo 0 T ×ˢ (Set.univ : Set (Phase d)))) := hdata.2.1
    exact hg.mono_measure (by simpa [μstrip] using hstripLeVol)
  have huTop : MemLp (Function.uncurry u) (⊤ : ℝ≥0∞) μstrip := by
    have hu : MemLp (Function.uncurry u) (⊤ : ℝ≥0∞)
        (volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))) := by
      simpa [EssentiallyBoundedOn] using hbounded
    exact hu.mono_measure (by simpa [μstrip] using hstripClosedLeVol)
  have hκTop : MemLp κ (⊤ : ℝ≥0∞) (GKEK.gibbs U ε) := by
    have hκVol : MemLp κ (⊤ : ℝ≥0∞) volume := by
      simpa [EssentiallyBoundedOn] using hdata.2.2.1
    exact hκVol.mono_measure hGibbsLeVol
  have hsnd : QuasiMeasurePreserving (Prod.snd : ℝ × Phase d → Phase d)
      μstrip (GKEK.gibbs U ε) := by
    change QuasiMeasurePreserving (Prod.snd : ℝ × Phase d → Phase d)
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) (GKEK.gibbs U ε)
    exact Measure.quasiMeasurePreserving_snd
  have hκLiftAEStrong : AEStronglyMeasurable
      (fun z : ℝ × Phase d => κ z.2) μstrip :=
    hκTop.aestronglyMeasurable.comp_quasiMeasurePreserving hsnd
  have hκLiftBound : ∀ᵐ z ∂μstrip,
      ‖κ z.2‖ ≤ lpNorm κ (⊤ : ℝ≥0∞) (GKEK.gibbs U ε) :=
    hsnd.ae (ae_le_lpNorm_exponent_top hκTop)
  have hκLift : MemLp (fun z : ℝ × Phase d => κ z.2)
      (⊤ : ℝ≥0∞) μstrip :=
    memLp_top_of_bound hκLiftAEStrong _ hκLiftBound
  have hκuTop : MemLp (fun z : ℝ × Phase d => κ z.2 * u z.1 z.2)
      (⊤ : ℝ≥0∞) μstrip := by
    change MemLp ((fun z : ℝ × Phase d => κ z.2) * Function.uncurry u)
      (⊤ : ℝ≥0∞) μstrip
    exact hκLift.mul huTop
  letI instKineticLocalChainRuleStripLocallyFinite : IsLocallyFiniteMeasure μstrip := by
    dsimp [μstrip]
    infer_instance
  have hfTop : MemLp f (⊤ : ℝ≥0∞) (GKEK.gibbs U ε) := by
    have hfVol : MemLp f (⊤ : ℝ≥0∞) volume := by
      simpa [EssentiallyBoundedOn] using hdata.1
    exact hfVol.mono_measure hGibbsLeVol
  have hfLocal : LocallyIntegrableOn f Set.univ (GKEK.gibbs U ε) :=
    (hfTop.locallyIntegrable le_top).locallyIntegrableOn Set.univ
  have hgLocalRestrict : LocallyIntegrable g μclosed := by
    rw [hclosedEq]
    exact hGTop.locallyIntegrable le_top
  have hgLocal : LocallyIntegrableOn g
      (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))
      (volume.prod (GKEK.gibbs U ε)) :=
    locallyIntegrableOn_of_locallyIntegrable_restrict hgLocalRestrict
  have hκuLocalRestrict : LocallyIntegrable
      (fun z : ℝ × Phase d => κ z.2 * u z.1 z.2) μclosed := by
    rw [hclosedEq]
    exact hκuTop.locallyIntegrable le_top
  have hκuLocal : LocallyIntegrableOn
      (fun z : ℝ × Phase d => κ z.2 * u z.1 z.2)
      (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))
      (volume.prod (GKEK.gibbs U ε)) :=
    locallyIntegrableOn_of_locallyIntegrable_restrict hκuLocalRestrict
  have huLocalRestrict : LocallyIntegrable (Function.uncurry u) μclosed := by
    rw [hclosedEq]
    exact huTop.locallyIntegrable le_top
  have huLocal : LocallyIntegrableOn (Function.uncurry u)
      (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))
      (volume.prod (GKEK.gibbs U ε)) :=
    locallyIntegrableOn_of_locallyIntegrable_restrict huLocalRestrict
  have hOrdinary := pdeKineticEvolutionMollifiedEndpoints_ordinaryCauchyWeakForm
    U γ ε T hγ hε hT hLip hU0 hConf .forward u f g κ hdata hweak hbounded
  intro ψ hψ hψsupport
  let A : Set (ℝ × Phase d) := Ioo 0 T ×ˢ (Set.univ : Set (Phase d))
  have hTerminal : GKEK.IsFiniteStripCauchyTest T ψ := by
    refine ⟨hψ, ?_⟩
    apply Set.disjoint_left.mpr
    intro z hzψ hzT
    have hzD := hψsupport hzψ
    have hzT' : z.1 = T := by simpa using hzT.1
    have hzI : z.1 ∈ Ioo 0 T := hzD.1
    rw [hzT'] at hzI
    exact (lt_irrefl T) (mem_Ioo.mp hzI).2
  have htraceZero : ∀ x, ψ (0, x) = 0 := by
    intro x
    by_contra hne
    have hsupport : (0, x) ∈ Function.support ψ :=
      Function.mem_support.mpr hne
    have htsupport : (0, x) ∈ tsupport ψ := (subset_tsupport ψ) hsupport
    have htime : (0 : ℝ) ∈ Ioo 0 T := (hψsupport htsupport).1
    exact (lt_irrefl (0 : ℝ)) (mem_Ioo.mp htime).1
  have htraceIntegral : ∫ x, f x * ψ (0, x) ∂volume = 0 := by
    simp [htraceZero]
  have hCauchy := hOrdinary ψ hTerminal
  let W := fun η : ℝ × Phase d → ℝ =>
    (∫ t in Ioo 0 T, ∫ x, u t x *
      (-GKEK.dT η (t,x) - GKEK.spacetimeLebesgueAdjointFor
        .forward U γ ε η (t,x) + κ x * η (t,x)) ∂volume ∂volume) -
      ((∫ t in Ioo 0 T, ∫ x, g (t,x) * η (t,x) ∂volume ∂volume) +
        ∫ x, f x * η (0,x) ∂volume)
  let Op := fun η : ℝ × Phase d → ℝ =>
    GKEK.OrdinaryParabolicTestPairing .forward A U γ ε (Function.uncurry u) η +
      (∫ z in A, (κ z.2 * u z.1 z.2) * η z ∂(volume.prod volume)) -
      ((∫ z in A, g z * η z ∂(volume.prod volume)) +
        ∫ x, f x * η (0,x) ∂volume)
  have hSplit := weightedTestsEquivalenceStripResidualDecomposition
    U γ ε T hγ hε hT hLip .forward f g κ u hfLocal hgLocal hκuLocal huLocal
      ψ hψ
  have hWzero : W ψ = 0 := by
    dsimp [W]
    rw [hCauchy, htraceIntegral]
    ring
  have hOeq : W ψ = Op ψ := by
    simpa [W, Op, A] using hSplit.2
  have hOpzero : Op ψ = 0 := hOeq.symm.trans hWzero
  have hpair : GKEK.OrdinaryParabolicTestPairing .forward A U γ ε
      (Function.uncurry u) ψ =
        (∫ z in A, g z * ψ z ∂(volume.prod volume)) -
          ∫ z in A, (κ z.2 * u z.1 z.2) * ψ z ∂(volume.prod volume) := by
    dsimp [Op, A] at hOpzero
    linarith
  have hsource :
      (∫ z in A, (g z - κ z.2 * u z.1 z.2) * ψ z
        ∂(volume.prod volume)) =
        (∫ z in A, g z * ψ z ∂(volume.prod volume)) -
          ∫ z in A, (κ z.2 * u z.1 z.2) * ψ z ∂(volume.prod volume) := by
    rw [show (fun z : ℝ × Phase d =>
        (g z - κ z.2 * u z.1 z.2) * ψ z) = fun z =>
          g z * ψ z - (κ z.2 * u z.1 z.2) * ψ z by
      funext z
      ring]
    let K : Set (ℝ × Phase d) := tsupport ψ
    have hK : IsCompact K := hψ.2
    have hGlocalVol := weightedTestsEquivalenceStripLocalIntegrability
      U ε T hε hLip g hgLocal K hK |>.2
    have hκulocalVol := weightedTestsEquivalenceStripLocalIntegrability
      U ε T hε hLip (fun z : ℝ × Phase d => κ z.2 * u z.1 z.2)
        hκuLocal K hK |>.2
    have hGψOn : IntegrableOn (fun z : ℝ × Phase d => g z * ψ z) K
        ((volume.prod volume).restrict A) := by
      simpa [A, K] using
        hGlocalVol.mul_continuousOn hψ.1.continuous.continuousOn hK
    have hκuψOn : IntegrableOn
        (fun z : ℝ × Phase d => (κ z.2 * u z.1 z.2) * ψ z) K
        ((volume.prod volume).restrict A) := by
      simpa [A, K] using
        hκulocalVol.mul_continuousOn hψ.1.continuous.continuousOn hK
    have hGψSupport : Function.support (fun z : ℝ × Phase d => g z * ψ z) ⊆ K := by
      exact (subset_tsupport _).trans tsupport_mul_subset_right
    have hκuψSupport : Function.support
        (fun z : ℝ × Phase d => (κ z.2 * u z.1 z.2) * ψ z) ⊆ K := by
      exact (subset_tsupport _).trans tsupport_mul_subset_right
    have hGψ : Integrable (fun z : ℝ × Phase d => g z * ψ z)
        ((volume.prod volume).restrict A) :=
      (integrableOn_iff_integrable_of_support_subset hGψSupport).mp hGψOn
    have hκuψ : Integrable
        (fun z : ℝ × Phase d => (κ z.2 * u z.1 z.2) * ψ z)
        ((volume.prod volume).restrict A) :=
      (integrableOn_iff_integrable_of_support_subset hκuψSupport).mp hκuψOn
    rw [integral_sub hGψ hκuψ]
  exact hpair.trans hsource.symm

set_option linter.style.haveILetI false in
private theorem kineticLocalChainRuleSourceLocallyMemLp {d : ℕ}
    (T : ℝ) (f : Phase d → ℝ)
    (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hbounded : EssentiallyBoundedOn volume
      (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) (Function.uncurry u)) :
    LocallyMemLpOn (volume.prod volume)
      (Ioo 0 T ×ˢ (Set.univ : Set (Phase d)))
      (fun z : ℝ × Phase d => g z - κ z.2 * u z.1 z.2) := by
  classical
  let A : Set (ℝ × Phase d) := Ioo 0 T ×ˢ (Set.univ : Set (Phase d))
  let μA : Measure (ℝ × Phase d) := (volume.restrict (Ioo 0 T)).prod volume
  have hμEq : μA = (volume.prod volume).restrict A := by
    simpa [μA, A] using
      (Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume) (s := Ioo 0 T))
  have hgTop : MemLp g (⊤ : ℝ≥0∞) μA := by
    have hg : MemLp g (⊤ : ℝ≥0∞) (volume.restrict A) := by
      simpa [EssentiallyBoundedOn, A] using hdata.2.1
    rw [hμEq]
    simpa only [Measure.volume_eq_prod] using hg
  have hclosed : A ⊆ Icc 0 T ×ˢ (Set.univ : Set (Phase d)) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨Ioo_subset_Icc_self ht, hx⟩
  have huClosed : MemLp (Function.uncurry u) (⊤ : ℝ≥0∞)
      (volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))) := by
    simpa [EssentiallyBoundedOn] using hbounded
  have huTop : MemLp (Function.uncurry u) (⊤ : ℝ≥0∞) μA := by
    have hμLe : μA ≤
        volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) := by
      rw [hμEq, Measure.volume_eq_prod]
      exact Measure.restrict_mono_set volume hclosed
    exact huClosed.mono_measure hμLe
  have hκTop : MemLp κ (⊤ : ℝ≥0∞) volume := by
    simpa [EssentiallyBoundedOn] using hdata.2.2.1
  have hsnd : QuasiMeasurePreserving (Prod.snd : ℝ × Phase d → Phase d)
      μA volume := by
    change QuasiMeasurePreserving (Prod.snd : ℝ × Phase d → Phase d)
      ((volume.restrict (Ioo 0 T)).prod volume) volume
    exact Measure.quasiMeasurePreserving_snd
  have hκLiftStrong : AEStronglyMeasurable
      (fun z : ℝ × Phase d => κ z.2) μA :=
    hκTop.aestronglyMeasurable.comp_quasiMeasurePreserving hsnd
  have hκLiftBound : ∀ᵐ z ∂μA,
      ‖κ z.2‖ ≤ lpNorm κ (⊤ : ℝ≥0∞) volume :=
    hsnd.ae (ae_le_lpNorm_exponent_top hκTop)
  have hκLiftTop : MemLp (fun z : ℝ × Phase d => κ z.2)
      (⊤ : ℝ≥0∞) μA := memLp_top_of_bound hκLiftStrong _ hκLiftBound
  have hκuTop : MemLp (fun z : ℝ × Phase d => κ z.2 * u z.1 z.2)
      (⊤ : ℝ≥0∞) μA := by
    change MemLp ((fun z : ℝ × Phase d => κ z.2) * Function.uncurry u)
      (⊤ : ℝ≥0∞) μA
    exact hκLiftTop.mul huTop
  have hsourceTop : MemLp
      (fun z : ℝ × Phase d => g z - κ z.2 * u z.1 z.2)
      (⊤ : ℝ≥0∞) μA := hgTop.sub hκuTop
  have hsourceTop' : MemLp
      (fun z : ℝ × Phase d => g z - κ z.2 * u z.1 z.2)
      (⊤ : ℝ≥0∞) ((volume.prod volume).restrict A) := by
    rw [← hμEq]
    exact hsourceTop
  intro K hK hKA
  have hKfinite : (volume.prod volume) K < ⊤ :=
    IsFiniteMeasureOnCompacts.lt_top_of_isCompact hK
  letI instKineticLocalChainRuleSourceFiniteMeasure :
      IsFiniteMeasure ((volume.prod volume).restrict K) := by
    refine ⟨?_⟩
    simpa using hKfinite
  have hsourceK := hsourceTop'.mono_measure
    (Measure.restrict_mono_set (μ := volume.prod volume) hKA)
  exact hsourceK.mono_exponent (by norm_num)

/-- Intermediate result for equation (ca:eq:kinetic-local-chain-rule): the renormalized equation
holds in weighted distribution form on the positive-time strip. -/
theorem kineticLocalChainRuleWeightedDistribution {d : ℕ}
    (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hT : 0 < T) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (f : Phase d → ℝ)
    (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hweak : GKEK.KineticCauchyWeakForm .forward U γ ε T f g κ u)
    (hbounded : EssentiallyBoundedOn volume
      (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) (Function.uncurry u))
    (G : ℝ × Phase d → Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ Set.univ) (Function.uncurry u) G)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) :
    ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ →
      tsupport ψ ⊆ Ioo 0 T ×ˢ (Set.univ : Set (Phase d)) →
      GKEK.GibbsWeightedParabolicTestPairing .forward
        (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) U γ ε
        (fun z => β (Function.uncurry u z)) ψ =
        ∫ z in Ioo 0 T ×ˢ (Set.univ : Set (Phase d)),
          (deriv β (u z.1 z.2) * (g z - κ z.2 * u z.1 z.2) -
            γ * ε * deriv (deriv β) (u z.1 z.2) * ‖G z‖ ^ 2) * ψ z
              ∂(volume.prod (GKEK.gibbs U ε)) := by
  classical
  let A : Set (ℝ × Phase d) := Ioo 0 T ×ˢ (Set.univ : Set (Phase d))
  let r : ℝ × Phase d → ℝ := fun z => g z - κ z.2 * u z.1 z.2
  have hEq := kineticLocalChainRuleOrdinaryInteriorEquation
    U γ ε T hγ hε hT hLip hU0 hConf f g κ u hdata hweak hbounded
  have hboundedLocal : LocallyEssentiallyBoundedOn
      (volume.prod volume) A (Function.uncurry u) := by
    intro K hK hKA
    have hclosed : K ⊆ Icc 0 T ×ˢ (Set.univ : Set (Phase d)) := by
      intro z hz
      exact ⟨Ioo_subset_Icc_self (hKA hz).1, Set.mem_univ _⟩
    have huClosed : MemLp (Function.uncurry u) (⊤ : ℝ≥0∞)
        (volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))) := by
      simpa [EssentiallyBoundedOn] using hbounded
    have huK := huClosed.mono_measure
      (Measure.restrict_mono_set (μ := volume) hclosed)
    simpa [EssentiallyBoundedOn, Measure.volume_eq_prod] using huK
  have hsLocal := kineticLocalChainRuleSourceLocallyMemLp
    T f g κ u hdata hbounded
  have hUloc : LocallyLipschitzOn
      (Phase.q '' Prod.snd '' A) U := by
    have hLipAll : LocallyLipschitzOn (Set.univ : Set (Pos d)) U := by
      simpa [LocallyLipschitzOn, LocallyLipschitz] using hLip
    exact hLipAll.mono (Set.subset_univ _)
  have hEqA : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ A →
      GKEK.OrdinaryParabolicTestPairing .forward A U γ ε
        (Function.uncurry u) ψ = ∫ z in A, r z * ψ z ∂(volume.prod volume) := by
    intro ψ hψ hψA
    simpa [A, r, Function.uncurry] using
      hEq ψ hψ (by simpa [A] using hψA)
  have hchain := (localChainRule U γ ε hγ hε .forward β hβ).1
    A (isOpen_Ioo.prod isOpen_univ) hUloc (Function.uncurry u) r G
    hEqA hboundedLocal hsLocal hG hG.2.2.2.1
  intro ψ hψ hψA
  exact hchain.2 ψ hψ (by simpa [A] using hψA)

set_option maxHeartbeats 400000 in
-- The assembled endpoint proof elaborates the nested mollified prefix identities at their full types.
set_option linter.style.haveILetI false in
/-- Equation (ca:eq:kinetic-local-chain-rule): the weighted renormalized identity holds between
every pair of actual positive-time slices. -/
theorem kineticLocalChainRule {d : ℕ} (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hweak : GKEK.KineticCauchyWeakForm .forward U γ ε T f g κ u)
    (hbounded : EssentiallyBoundedOn volume
      (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) (Function.uncurry u))
    (hweakCont : GKEK.Internal.Cauchy.WeaklyContinuousL2OnStrip U ε T u)
    (G : ℝ × Phase d → Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ Set.univ) (Function.uncurry u) G)
    (hGmem : MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (χ : Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ)
    (hχnonneg : ∀ x, 0 ≤ χ x)
    (_hUloc : LocallyLipschitzOn (GKEK.projQ (tsupport χ)) U) :
    ∀ s t, 0 < s → s < t → t ≤ T →
      (∫ x, χ x * (β (u t x) - β (u s x)) ∂GKEK.gibbs U ε) +
        γ * ε * ∫ τ in Ioo s t, ∫ x,
          χ x * deriv (deriv β) (u τ x) * ‖G (τ, x)‖ ^ 2
            ∂GKEK.gibbs U ε ∂volume +
        ∫ τ in Ioo s t, ∫ x,
          χ x * κ x * u τ x * deriv β (u τ x)
            ∂GKEK.gibbs U ε ∂volume =
      ∫ τ in Ioo s t, ∫ x,
        χ x * g (τ, x) * deriv β (u τ x)
          ∂GKEK.gibbs U ε ∂volume +
        ∫ τ in Ioo s t, ∫ x,
          β (u τ x) * GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
            ∂GKEK.gibbs U ε ∂volume := by
  classical
  let μ : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  let β₂ : ℝ → ℝ := fun x => x ^ 2 / 2
  have hβ₂ : ContDiff ℝ 2 β₂ := by fun_prop
  have hβ₂deriv : deriv β₂ = fun x => x := by
    funext x
    simp [β₂]
  have hβ₂0 : β₂ 0 = 0 := by simp [β₂]
  have hβ₂'0 : deriv β₂ 0 = 0 := by
    simp [hβ₂deriv]
  have hβ₂'' (x : ℝ) :
      0 ≤ deriv (deriv β₂) x ∧ deriv (deriv β₂) x ≤ 1 := by
    rw [hβ₂deriv]
    simp
  let φ : Phase d → ℝ := localChainRuleMollifier
  have hφ : IsPhaseMollifier φ := by
    simpa [φ] using localChainRuleMollifierIsMollifier
  let δ : ℕ → {a : ℝ // 0 < a} := fun n =>
    ⟨1 / ((n : ℝ) + 1), by positivity⟩
  have hδ : Tendsto (fun n => (δ n).1) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  letI instCauchyKineticLocalChainRuleGibbsFinite :
      IsFiniteMeasure (GKEK.gibbs U ε) :=
    pdeKineticEvolutionComparisonGibbsFinite U ε hε hLip hConf
  letI instCauchyKineticLocalChainRuleStripFinite : IsFiniteMeasure μ := by
    dsimp [μ]
    exact pdeKineticEvolutionComparisonStripFinite U ε T hε hLip hConf
  have hGibbsLe : GKEK.gibbs U ε ≤ volume :=
    kineticLocalChainRuleGibbsLeVolume U ε hε hU0
  obtain ⟨hfTop, huTop, hgTop, hκTop⟩ :=
    kineticLocalChainRuleStripTop (GKEK.gibbs U ε) hGibbsLe T f g κ u
      hdata.1 hdata.2.1 hdata.2.2.1 hbounded
  have hf₂ : MemLp f 2 (GKEK.gibbs U ε) := by
    exact hfTop.mono_exponent (by norm_num)
  have hu₂ : MemLp (Function.uncurry u) 2 μ := by
    exact huTop.mono_exponent (by norm_num)
  have hg₂ : MemLp g 2 μ := by
    exact hgTop.mono_exponent (by norm_num)
  have hκu₂ : MemLp (fun z : ℝ × Phase d => κ z.2 * u z.1 z.2) 2 μ := by
    exact hκTop.mul hu₂
  let r : ℝ × Phase d → ℝ := fun z => g z - κ z.2 * u z.1 z.2
  have hr₂ : MemLp r 2 μ := by
    have hsub : MemLp (g - (fun z : ℝ × Phase d => κ z.2 * u z.1 z.2)) 2 μ :=
      hg₂.sub hκu₂
    change MemLp (fun z : ℝ × Phase d => g z - κ z.2 * u z.1 z.2) 2 μ
    convert hsub using 1
  have hweakR := kineticLocalChainRuleAbsorbSource U γ ε T hγ hε hLip
    f g κ u hweak hu₂ hg₂ hκTop
  have hgraph : GKEK.KineticCauchyGraphSpace U ε T u :=
    ⟨G, hu₂, hGmem, hG⟩
  -- First obtain continuity of the localized quadratic pairing from mollified prefixes.
  obtain ⟨v, hvSlice, hprefix⟩ :=
    kineticLocalChainRuleMollifiedPrefixData hd U γ ε T hγ hε hT hLip hU0 hConf
      u r f hf₂ hr₂ hgraph hweakR φ hφ δ β₂ hβ₂ hβ₂0 hβ₂'0 hβ₂'' χ hχ
  let ν : Measure (Phase d) := (GKEK.gibbs U ε).restrict (tsupport χ)
  let A : Phase d → ℝ := fun x =>
    GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
  let b : ℕ → ℝ × Phase d → ℝ := fun n z =>
    spacetimePhaseMollify φ (δ n) r z.1 z.2 -
      commutator (Function.uncurry u) .forward γ φ (δ n) z.1 z.2
  let Fₙ : ℕ → ℝ × Phase d → ℝ := fun n z =>
    inner ℝ (forceCommutator U φ (δ n) (Function.uncurry u) z.1 z.2)
      (GKEK.gradP
        (fun y => χ y.2 * deriv β₂ (v n y) * GKEK.gibbsDensity U ε y.2) z)
  let Eₙ : ℕ → ℝ → ℝ := fun n t =>
    ∫ x, χ x * β₂ (phaseMollify φ (δ n) (u t) x) ∂GKEK.gibbs U ε
  let c : ℕ → ℝ := fun n =>
    ∫ x, χ x * β₂ (phaseMollify φ (δ n) f x) ∂GKEK.gibbs U ε
  let Pₙ : ℕ → ℝ → ℝ := fun n t =>
    ((∫ a in Ioo 0 t, ∫ x, β₂ (v n (a, x)) * A x ∂ν ∂volume) +
      (∫ a in Ioo 0 t, ∫ x, χ x * deriv β₂ (v n (a, x)) * b n (a, x)
        ∂ν ∂volume) -
      γ * ε * (∫ a in Ioo 0 t, ∫ x,
        χ x * deriv (deriv β₂) (v n (a, x)) *
          ‖GKEK.gradP (v n) (a, x)‖ ^ 2 ∂ν ∂volume)) -
      (∫ a in Ioo 0 t, ∫ x, Fₙ n (a, x) ∂volume ∂volume)
  have hId : ∀ᶠ n in atTop,
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), Eₙ n t = c n + Pₙ n t := by
    filter_upwards [] with n
    filter_upwards [hprefix n] with t ht
    simpa [Eₙ, c, Pₙ, ν, A, b, Fₙ] using ht
  have hMollifiedBound (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ∀ᵐ x ∂(volume.restrict
        (Metric.cthickening ((δ n).1) (tsupport χ))),
        ‖u t x‖ ≤ lpNorm (Function.uncurry u) (⊤ : ℝ≥0∞)
          ((volume.restrict (Icc 0 T)).prod volume) := by
    apply kineticLocalChainRuleWeaklyContinuousSliceBoundVolume
      U ε T hε hLip hU0 hT u hweakCont hbounded t ht
    exact hχ.2.isCompact.cthickening
  have hEₙ : ∀ n, ContinuousOn (Eₙ n) (Icc 0 T) := by
    intro n
    exact kineticLocalChainRuleMollifiedPairingContinuous U ε T hε hLip hU0
      u hweakCont χ hχ β₂ hβ₂.continuous φ hφ (δ n)
      (lpNorm (Function.uncurry u) (⊤ : ℝ≥0∞)
        ((volume.restrict (Icc 0 T)).prod volume)) (hMollifiedBound n)
  obtain ⟨P, hP, hPₙ, hPconv⟩ :=
    kineticLocalChainRuleMollifiedPrefixLimits hd U γ ε T hγ hε hT hLip hU0
      u r G hu₂ hG hGmem hr₂ φ hφ δ hδ β₂ hβ₂ hβ₂0 hβ₂'0 hβ₂'' χ hχ v hvSlice
  have hEconv : ∀ t ∈ Icc 0 T, Tendsto (fun n => Eₙ n t) atTop
      (𝓝 (∫ x, χ x * β₂ (u t x) ∂GKEK.gibbs U ε)) := by
    intro t ht
    exact kineticLocalChainRuleMollifiedEndpointPairing U ε T hε hLip hU0
      hT u hweakCont hbounded t ht β₂ hβ₂ χ hχ φ hφ δ hδ
  have hSq : ContinuousOn
      (fun t => ∫ x, χ x * ((u t x) ^ 2 / 2) ∂GKEK.gibbs U ε) (Icc 0 T) := by
    have h := kineticLocalChainRuleContinuityFromPrefixes T hT Eₙ Pₙ
      (fun t => ∫ x, χ x * β₂ (u t x) ∂GKEK.gibbs U ε) P c
      (Filter.Eventually.of_forall hEₙ) hPₙ hP hId hEconv hPconv
    simpa [β₂] using h
  have hβ₁ : ContDiff ℝ 1 β := by
    exact ContDiff.of_le hβ (by norm_num)
  let M : ℝ := lpNorm (Function.uncurry u) (⊤ : ℝ≥0∞)
    ((volume.restrict (Icc 0 T)).prod volume)
  have hSliceBound : ∀ t ∈ Icc 0 T,
      ∀ᵐ x ∂(GKEK.gibbs U ε).restrict (tsupport χ), ‖u t x‖ ≤ M := by
    intro t ht
    simpa [M] using kineticLocalChainRuleWeaklyContinuousSliceBound
      U ε T hε hU0 hT u hweakCont hbounded t ht (tsupport χ) hχ.2.isCompact
  obtain ⟨hSliceIntegrable, hEcontinuous⟩ :=
    kineticLocalChainRuleNonlinearPairingContinuous (GKEK.gibbs U ε) T u
      hweakCont.1 hweakCont.2 χ hχ.1.continuous hχ.2 hχnonneg M hSliceBound hSq
      β hβ₁
  let E : ℝ → ℝ := fun t => ∫ x, χ x * β (u t x) ∂GKEK.gibbs U ε
  have hE : ContinuousOn E (Icc 0 T) := by simpa [E] using hEcontinuous
  obtain ⟨hρE, hρA, hρS, hρB, hρD⟩ :=
    kineticLocalChainRuleRenormalizedDensities U γ ε T hγ hε hLip
      u g κ G huTop hgTop hκTop hGmem β hβ χ hχ
  let w : ℝ × Phase d → ℝ := fun z => β (Function.uncurry u z)
  let R : ℝ × Phase d → ℝ := fun z =>
    deriv β (Function.uncurry u z) * r z -
      γ * ε * deriv (deriv β) (Function.uncurry u z) * ‖G z‖ ^ 2
  let S : ℝ × Phase d → ℝ := fun z => χ z.2 * g z * deriv β (u z.1 z.2)
  let B : ℝ × Phase d → ℝ := fun z =>
    χ z.2 * κ z.2 * u z.1 z.2 * deriv β (u z.1 z.2)
  let D : ℝ × Phase d → ℝ := fun z =>
    χ z.2 * deriv (deriv β) (u z.1 z.2) * ‖G z‖ ^ 2
  let A₀ : ℝ × Phase d → ℝ := fun z =>
    β (u z.1 z.2) * GKEK.adjOp U γ ε (fun y => χ y.2) (0, z.2)
  let Rχ : ℝ × Phase d → ℝ := fun z => R z * χ z.2
  have hS : Integrable S μ := by simpa [S, Function.uncurry] using hρS
  have hB : Integrable B μ := by simpa [B, Function.uncurry] using hρB
  have hD : Integrable D μ := by simpa [D, Function.uncurry] using hρD
  have hA : Integrable A₀ μ := by simpa [A₀, Function.uncurry] using hρA
  have hRχ : Integrable (fun z => R z * χ z.2) μ := by
    have hdecomp :
        (fun z : ℝ × Phase d => R z * χ z.2) =
          (fun z => S z - B z - (γ * ε) * D z) := by
      funext z
      simp only [R, S, B, D, r, Function.uncurry]
      ring
    rw [hdecomp]
    exact (hS.sub hB).sub (hD.const_mul (γ * ε))
  have hDist : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ →
      tsupport ψ ⊆ Ioo 0 T ×ˢ (Set.univ : Set (Phase d)) →
      GKEK.GibbsWeightedParabolicTestPairing .forward
        (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) U γ ε w ψ =
        ∫ z in Ioo 0 T ×ˢ (Set.univ : Set (Phase d)), R z * ψ z
          ∂(volume.prod (GKEK.gibbs U ε)) := by
    intro ψ hψ hψs
    simpa [w, R, r, Function.uncurry] using
      kineticLocalChainRuleWeightedDistribution U γ ε T hγ hε hT hLip hU0 hConf
        f g κ u hdata hweak hbounded G hG β hβ ψ hψ hψs
  have hTensor : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → ∀ t x,
      -GKEK.dT (fun z : ℝ × Phase d => θ z.1 * χ z.2) (t, x) -
        GKEK.gibbsAdjointTestOperator .forward U γ ε
          (fun z : ℝ × Phase d => θ z.1 * χ z.2) (t, x) =
      -(deriv θ t * χ x) - θ t *
        GKEK.adjOp U γ ε (fun z => χ z.2) (0, x) := by
    intro θ hθ t x
    exact kineticLocalChainRuleProductTestOperator U γ ε θ χ hχ.1 t x
  have hTest := kineticLocalChainRuleWeightedTimeTest U γ ε T hγ hε hLip
    w R χ hχ hρE hA hRχ hTensor hDist
  have hRateDecomp : ∀ z, Rχ z = S z - B z - (γ * ε) * D z := by
    intro z
    simp only [Rχ, R, S, B, D, r, Function.uncurry]
    ring
  have hTestScalar : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo 0 T →
      (∫ a in Ioo 0 T, -(deriv θ a * E a) ∂volume) =
        ∫ a in Ioo 0 T,
          θ a * ((∫ x, Rχ (a, x) ∂GKEK.gibbs U ε) +
            (∫ x, A₀ (a, x) ∂GKEK.gibbs U ε)) ∂volume := by
    intro θ hθ hθc hθs
    have hh := hTest θ hθ hθc hθs
    simpa [E, w, Rχ, A₀, Function.uncurry] using hh
  have hBalance := kineticLocalChainRuleScalarBalance (GKEK.gibbs U ε) T E hE
    Rχ A₀ S B D (γ * ε) hRateDecomp hA hS hB hD hTestScalar
  have hEndpoint (s t : ℝ) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
      E t - E s = ∫ x, χ x * (β (u t x) - β (u s x)) ∂GKEK.gibbs U ε := by
    change (∫ x, χ x * β (u t x) ∂GKEK.gibbs U ε) -
      (∫ x, χ x * β (u s x) ∂GKEK.gibbs U ε) = _
    calc
      _ = ∫ x, χ x * β (u t x) - χ x * β (u s x) ∂GKEK.gibbs U ε :=
        (integral_sub (hSliceIntegrable t ht) (hSliceIntegrable s hs)).symm
      _ = ∫ x, χ x * (β (u t x) - β (u s x)) ∂GKEK.gibbs U ε := by
        apply integral_congr_ae
        filter_upwards [] with x
        ring
  intro s t hs hst ht
  have hscc : s ∈ Icc 0 T := ⟨le_of_lt hs, hst.le.trans ht⟩
  have htcc : t ∈ Icc 0 T := ⟨hs.le.trans hst.le, ht⟩
  have hresult := hBalance s t (le_of_lt hs) hst ht
  rw [hEndpoint s t hscc htcc] at hresult
  exact hresult

end GKEK.Internal.Cauchy

end
