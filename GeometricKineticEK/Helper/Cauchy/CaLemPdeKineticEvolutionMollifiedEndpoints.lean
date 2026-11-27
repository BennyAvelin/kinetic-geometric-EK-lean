/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation
public import GeometricKineticEK.Helper.Std.StdApproximateIdentity
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionMollifiedEndpoints.DerivativeField
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionMollifiedEndpoints.ScalarPrimitive
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionMollifiedEndpoints.SliceJetBounds
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionMollifiedEndpoints.TimePairing
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionMollifiedEndpoints.SpatialPairing
public import GeometricKineticEK.Helper.Cauchy.LcEqMollTimeRepresentative.CommonTimeDerivative

/-!
# Mollified endpoint representatives for the finite-strip kinetic equation
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ContDiff ENNReal Convolution Pointwise Laplacian

namespace GKEK.Internal.Cauchy

private theorem pdeKineticEvolutionMollifiedEndpoints_densityLowerBound {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (K : Set (Phase d)) (hK : IsCompact K) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ K, m ≤ gibbsDensity U ε x := by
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
    exact le_trans (le_abs_self _) (le_trans (hB x hx) (le_max_left _ _))
  have hexp : -M / ε ≤ -GKEK.ham U x / ε := by
    apply (div_le_div_iff_of_pos_right hε).2
    linarith
  dsimp [m, GKEK.gibbsDensity]
  exact Real.exp_le_exp.mpr hexp

private theorem pdeKineticEvolutionMollifiedEndpoints_volumeLeGibbsOnCompact {d : ℕ}
    (U : Pos d → ℝ) (ε m : ℝ) (hm : 0 < m) (K : Set (Phase d))
    (hK : IsCompact K) (hρ : ∀ x ∈ K, m ≤ gibbsDensity U ε x) :
    volume.restrict K ≤ (ENNReal.ofReal m)⁻¹ • (gibbs U ε).restrict K := by
  let ρ : Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (gibbsDensity U ε x)
  let c : ℝ≥0∞ := (ENNReal.ofReal m)⁻¹
  have hpoint : (fun _ : Phase d => (1 : ℝ≥0∞)) ≤ᵐ[volume.restrict K]
      (fun x => c * ρ x) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    have hmr : ENNReal.ofReal m ≤ ENNReal.ofReal (gibbsDensity U ε x) :=
      ENNReal.ofReal_le_ofReal (hρ x hx)
    dsimp [c, ρ]
    calc
      1 = ENNReal.ofReal m * (ENNReal.ofReal m)⁻¹ := by
        rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hm).ne'
          ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (gibbsDensity U ε x) * (ENNReal.ofReal m)⁻¹ := by
        gcongr
      _ = (ENNReal.ofReal m)⁻¹ * ENNReal.ofReal (gibbsDensity U ε x) := by
        rw [mul_comm]
  have hwith := withDensity_mono (μ := (volume.restrict K)) hpoint
  have hwith' : volume.restrict K ≤
      (volume.restrict K).withDensity (fun x => c * ρ x) := by
    simpa using hwith
  have hc : c ≠ (∞ : ℝ≥0∞) := by
    dsimp [c]
    exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hm).ne'
  have hscale := withDensity_smul' (μ := (volume.restrict K)) c ρ hc
  rw [show (fun x => c * ρ x) = c • ρ by rfl, hscale] at hwith'
  have hrestrict : (volume.restrict K).withDensity ρ = (gibbs U ε).restrict K := by
    dsimp [ρ, gibbs, gibbsDensity]
    rw [restrict_withDensity hK.measurableSet]
  rw [hrestrict] at hwith'
  simpa [c] using hwith'

private theorem pdeKineticEvolutionMollifiedEndpoints_gibbsLeVolume {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hU0 : ∀ q, 0 ≤ U q) :
    gibbs U ε ≤ volume := by
  change volume.withDensity (fun x => ENNReal.ofReal (gibbsDensity U ε x)) ≤ volume
  calc
    _ ≤ volume.withDensity (fun _ : Phase d => (1 : ℝ≥0∞)) := by
      apply withDensity_mono
      filter_upwards [] with x
      apply ENNReal.ofReal_le_one.mpr
      change Real.exp (-GKEK.ham U x / ε) ≤ 1
      rw [Real.exp_le_one_iff]
      have hham : 0 ≤ GKEK.ham U x := by
        rw [GKEK.ham]
        exact add_nonneg (hU0 x.q) (div_nonneg (sq_nonneg ‖x.p‖) (by norm_num))
      have hdiv : 0 ≤ GKEK.ham U x / ε := div_nonneg hham hε.le
      rw [neg_div]
      linarith
    _ = volume := withDensity_one

private theorem pdeKineticEvolutionMollifiedEndpoints_gibbsDensityIntegrable {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (hConf : QuadraticallyConfined U) :
    Integrable (fun x : Phase d => gibbsDensity U ε x) := by
  rcases hConf with ⟨c, C, hc, _hC, hboundU⟩
  let a : ℝ := min c (1 / 2)
  have ha : 0 < a := by
    dsimp [a]
    exact lt_min hc (by norm_num)
  have hhamLower (x : Phase d) :
      a * ‖x‖ ^ 2 - C ≤ GKEK.ham U x := by
    have hnorm : ‖x‖ ^ 2 = ‖x.q‖ ^ 2 + ‖x.p‖ ^ 2 := by
      simpa [GKEK.Phase.q, GKEK.Phase.p] using
        (WithLp.prod_norm_sq_eq_of_L2 x)
    rw [hnorm]
    dsimp [GKEK.ham, a]
    nlinarith [hboundU x.q,
      mul_nonneg (sub_nonneg.mpr (min_le_left c (1 / 2))) (sq_nonneg ‖x.q‖),
      mul_nonneg (sub_nonneg.mpr (min_le_right c (1 / 2))) (sq_nonneg ‖x.p‖)]
  have hgaussian : Integrable
      (fun x : Phase d => Real.exp (-(a / ε) * ‖x‖ ^ 2)) := by
    apply Integrable.of_integral_ne_zero
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (div_pos ha hε)]
    exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos (div_pos ha hε)) _).ne'
  have hmajor : Integrable (fun x : Phase d =>
      Real.exp (C / ε) * Real.exp (-(a / ε) * ‖x‖ ^ 2)) :=
    hgaussian.const_mul (Real.exp (C / ε))
  have hdensity : AEStronglyMeasurable (fun x : Phase d => gibbsDensity U ε x) := by
    have hhamCont : Continuous (GKEK.ham U) := by
      have hU : Continuous U := hLip.continuous
      have hq : Continuous (fun x : Phase d => x.q) := by
        change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
        fun_prop
      have hp : Continuous (fun x : Phase d => x.p) := by
        change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).2)
        fun_prop
      unfold GKEK.ham
      fun_prop
    exact (Real.continuous_exp.comp (hhamCont.neg.div_const ε)).aestronglyMeasurable
  refine hmajor.mono' hdensity (ae_of_all _ fun x => ?_)
  change |Real.exp (-GKEK.ham U x / ε)| ≤ _
  rw [abs_of_nonneg (Real.exp_nonneg _)]
  have hquot := div_le_div_of_nonneg_right (hhamLower x) hε.le
  have hexp : -GKEK.ham U x / ε ≤ C / ε + (-(a / ε)) * ‖x‖ ^ 2 := by
    calc
      -GKEK.ham U x / ε = -(GKEK.ham U x / ε) := by ring
      _ ≤ -((a * ‖x‖ ^ 2 - C) / ε) := neg_le_neg hquot
      _ = C / ε + (-(a / ε)) * ‖x‖ ^ 2 := by ring
  calc
    Real.exp (-GKEK.ham U x / ε) ≤
        Real.exp (C / ε + (-(a / ε)) * ‖x‖ ^ 2) := Real.exp_le_exp.mpr hexp
    _ = Real.exp (C / ε) * Real.exp (-(a / ε) * ‖x‖ ^ 2) := by rw [Real.exp_add]

private theorem pdeKineticEvolutionMollifiedEndpoints_gibbsFinite {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (hConf : QuadraticallyConfined U) : IsFiniteMeasure (gibbs U ε) := by
  have hmass : GKEK.gibbsTotalMass U ε < ⊤ := by
    rw [show GKEK.gibbsTotalMass U ε =
      ∫⁻ x : Phase d, ENNReal.ofReal (gibbsDensity U ε x) by
        simp [GKEK.gibbsTotalMass, gibbs, gibbsDensity]]
    exact (pdeKineticEvolutionMollifiedEndpoints_gibbsDensityIntegrable
      U ε hε hLip hConf).lintegral_lt_top
  refine ⟨?_⟩
  simpa [GKEK.gibbsTotalMass] using hmass

private theorem pdeKineticEvolutionMollifiedEndpoints_gibbsStripLeVolume {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε) (hU0 : ∀ q, 0 ≤ U q) :
    (volume.restrict (Ioo 0 T)).prod (gibbs U ε) ≤
      (volume.prod volume).restrict (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) := by
  have hphase := pdeKineticEvolutionMollifiedEndpoints_gibbsLeVolume U ε hε hU0
  have hprod := Measure.prod_mono (μ := volume.restrict (Ioo 0 T))
    (ν := gibbs U ε) (μ' := volume.restrict (Ioo 0 T)) (ν' := volume) le_rfl hphase
  have hrestrict :
      (volume.prod volume).restrict (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) =
        (volume.restrict (Ioo 0 T)).prod volume := by
    simpa [Measure.restrict_univ] using
      (Measure.prod_restrict (μ := volume) (ν := volume) (Ioo 0 T)
        (Set.univ : Set (Phase d))).symm
  rw [hrestrict]
  exact hprod

private theorem pdeKineticEvolutionMollifiedEndpoints_closedTimeRestrict {T : ℝ} :
    volume.restrict (Icc 0 T) = volume.restrict (Ioo 0 T) := by
  have hAE : Icc (0 : ℝ) T =ᵐ[volume] Ioo 0 T := by
    have h0 : ∀ᵐ t : ℝ ∂(volume : Measure ℝ), t ≠ 0 :=
      ae_iff.mpr (by simp)
    have hT : ∀ᵐ t : ℝ ∂(volume : Measure ℝ), t ≠ T :=
      ae_iff.mpr (by simp)
    filter_upwards [h0, hT] with t ht0 htTne
    simp only [Set.mem_Icc, Set.mem_Ioo]
    constructor
    · rintro ⟨h0t, htT⟩
      exact ⟨lt_of_le_of_ne h0t (Ne.symm ht0), lt_of_le_of_ne htT htTne⟩
    · rintro ⟨h0t, htT⟩
      exact ⟨h0t.le, htT.le⟩
  exact Measure.restrict_congr_set hAE

set_option linter.style.haveILetI false in
private theorem pdeKineticEvolutionMollifiedEndpoints_closedStripWeightedMeasureEq
    {d : ℕ} (U : Pos d → ℝ) (ε T : ℝ) :
    (volume.prod (gibbs U ε)).restrict
        (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) =
      (volume.restrict (Ioo 0 T)).prod (gibbs U ε) := by
  letI instPdeMollifiedEndpointsClosedStripGibbsSFinite : SFinite (gibbs U ε) := by
    rw [gibbs]
    infer_instance
  calc
    (volume.prod (gibbs U ε)).restrict
        (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) =
        (volume.restrict (Icc 0 T)).prod ((gibbs U ε).restrict univ) := by
          exact (Measure.prod_restrict (μ := volume) (ν := gibbs U ε)
            (Icc 0 T) (Set.univ : Set (Phase d))).symm
    _ = (volume.restrict (Ioo 0 T)).prod (gibbs U ε) := by
      simp [pdeKineticEvolutionMollifiedEndpoints_closedTimeRestrict]

set_option linter.style.haveILetI false in
private theorem pdeKineticEvolutionMollifiedEndpoints_ordinaryCauchyWeakFormData
    {d : ℕ} (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hT : 0 < T) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (direction : GKEK.KineticOperatorDirection)
    (u : ℝ → Phase d → ℝ) (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ) (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hweak : GKEK.KineticCauchyWeakForm direction U γ ε T f g κ u)
    (hbounded : EssentiallyBoundedOn volume (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))
      (Function.uncurry u)) :
    GKEK.OrdinaryKineticCauchyWeakForm direction U γ ε T f g κ u ∧
      LocallyIntegrableOn f Set.univ (gibbs U ε) ∧
      LocallyIntegrableOn g (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))
        (volume.prod (gibbs U ε)) ∧
      LocallyIntegrableOn (fun z : ℝ × Phase d => κ z.2 * u z.1 z.2)
        (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) (volume.prod (gibbs U ε)) ∧
      LocallyIntegrableOn (Function.uncurry u)
        (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))
        (volume.prod (gibbs U ε)) := by
  classical
  let μstrip : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (gibbs U ε)
  let μclosed : Measure (ℝ × Phase d) :=
    (volume.prod (gibbs U ε)).restrict (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))
  have hGibbsLeVol := pdeKineticEvolutionMollifiedEndpoints_gibbsLeVolume U ε hε hU0
  have hstripLeVol := pdeKineticEvolutionMollifiedEndpoints_gibbsStripLeVolume
    U ε T hε hU0
  have hopenSubclosed :
      Ioo 0 T ×ˢ (Set.univ : Set (Phase d)) ⊆
        Icc 0 T ×ˢ (Set.univ : Set (Phase d)) := by
    intro z hz
    exact ⟨⟨(mem_Ioo.mp hz.1).1.le, (mem_Ioo.mp hz.1).2.le⟩, hz.2⟩
  have hstripClosedLeVol : μstrip ≤
      (volume.prod volume).restrict (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) := by
    exact hstripLeVol.trans (Measure.restrict_mono_set _ hopenSubclosed)
  have hclosedEq : μclosed = μstrip := by
    change (volume.prod (gibbs U ε)).restrict
        (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) = μstrip
    exact pdeKineticEvolutionMollifiedEndpoints_closedStripWeightedMeasureEq U ε T
  letI instPdeMollifiedEndpointsTimeFinite :
      IsFiniteMeasure (volume.restrict (Ioo 0 T)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top
  letI instPdeMollifiedEndpointsGibbsFinite : IsFiniteMeasure (gibbs U ε) :=
    pdeKineticEvolutionMollifiedEndpoints_gibbsFinite U ε hε hLip hConf
  letI instPdeMollifiedEndpointsStripFinite : IsFiniteMeasure μstrip := by
    dsimp [μstrip]
    infer_instance
  have hfTop : MemLp f (⊤ : ℝ≥0∞) (gibbs U ε) := by
    have hfVol : MemLp f (⊤ : ℝ≥0∞) volume := by
      simpa [EssentiallyBoundedOn] using hdata.1
    exact hfVol.mono_measure hGibbsLeVol
  have hfOne : MemLp f (1 : ℝ≥0∞) (gibbs U ε) :=
    hfTop.mono_exponent (by norm_num)
  have hfIntegrable : Integrable f (gibbs U ε) :=
    memLp_one_iff_integrable.mp hfOne
  have hfLocal : LocallyIntegrableOn f Set.univ (gibbs U ε) :=
    hfIntegrable.locallyIntegrable.locallyIntegrableOn Set.univ
  have hGTop : MemLp g (⊤ : ℝ≥0∞) μstrip := by
    have hg : MemLp g (⊤ : ℝ≥0∞)
        ((volume.prod volume).restrict (Ioo 0 T ×ˢ (Set.univ : Set (Phase d)))) := hdata.2.1
    exact hg.mono_measure (by simpa [μstrip] using hstripLeVol)
  have huTop : MemLp (Function.uncurry u) (⊤ : ℝ≥0∞) μstrip := by
    have hu : MemLp (Function.uncurry u) (⊤ : ℝ≥0∞)
        (volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))) := by
      simpa only [EssentiallyBoundedOn] using hbounded
    have hstripClosedLeVolume : μstrip ≤
        volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) := by
      rw [Measure.volume_eq_prod ℝ (Phase d)]
      exact hstripClosedLeVol
    exact hu.mono_measure (by simpa [μstrip] using hstripClosedLeVolume)
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  have hsnd : QuasiMeasurePreserving (Prod.snd : ℝ × Phase d → Phase d)
      μstrip (gibbs U ε) := by
    simpa [μstrip, μt] using
      (Measure.quasiMeasurePreserving_snd (μ := μt) (ν := gibbs U ε))
  have hκTop : MemLp κ (⊤ : ℝ≥0∞) (gibbs U ε) := by
    have hκVol : MemLp κ (⊤ : ℝ≥0∞) volume := by
      simpa [EssentiallyBoundedOn] using hdata.2.2.1
    exact hκVol.mono_measure hGibbsLeVol
  have hκLiftAEStrong : AEStronglyMeasurable (fun z : ℝ × Phase d => κ z.2) μstrip :=
    hκTop.aestronglyMeasurable.comp_quasiMeasurePreserving hsnd
  have hκLiftBound : ∀ᵐ z ∂μstrip,
      ‖κ z.2‖ ≤ lpNorm κ (⊤ : ℝ≥0∞) (gibbs U ε) := by
    exact hsnd.ae (ae_le_lpNorm_exponent_top hκTop)
  have hκLiftTop : MemLp (fun z : ℝ × Phase d => κ z.2) (⊤ : ℝ≥0∞) μstrip :=
    memLp_top_of_bound hκLiftAEStrong _ hκLiftBound
  have hκuTop : MemLp (fun z : ℝ × Phase d => κ z.2 * u z.1 z.2)
      (⊤ : ℝ≥0∞) μstrip := by
    have huBound : ∀ᵐ z ∂μstrip,
        ‖u z.1 z.2‖ ≤ lpNorm (Function.uncurry u) (⊤ : ℝ≥0∞) μstrip :=
      ae_le_lpNorm_exponent_top huTop
    have hprodStrong : AEStronglyMeasurable
        (fun z : ℝ × Phase d => κ z.2 * u z.1 z.2) μstrip := by
      change AEStronglyMeasurable
        ((fun z : ℝ × Phase d => κ z.2) * Function.uncurry u) μstrip
      exact hκLiftAEStrong.mul huTop.aestronglyMeasurable
    have hprodBound : ∀ᵐ z ∂μstrip,
        ‖κ z.2 * u z.1 z.2‖ ≤
          lpNorm κ (⊤ : ℝ≥0∞) (gibbs U ε) *
            lpNorm (Function.uncurry u) (⊤ : ℝ≥0∞) μstrip := by
      filter_upwards [hκLiftBound, huBound] with z hκ hu
      calc
        ‖κ z.2 * u z.1 z.2‖ = ‖κ z.2‖ * ‖u z.1 z.2‖ := norm_mul _ _
        _ ≤ lpNorm κ (⊤ : ℝ≥0∞) (gibbs U ε) *
            lpNorm (Function.uncurry u) (⊤ : ℝ≥0∞) μstrip :=
          mul_le_mul hκ hu (norm_nonneg _) (le_trans (norm_nonneg _) hκ)
    exact MemLp.of_bound hprodStrong _ hprodBound
  have hGOne : MemLp g (1 : ℝ≥0∞) μstrip := hGTop.mono_exponent (by norm_num)
  have hGIntegrable : Integrable g μstrip := memLp_one_iff_integrable.mp hGOne
  have hκuOne : MemLp (fun z : ℝ × Phase d => κ z.2 * u z.1 z.2)
      (1 : ℝ≥0∞) μstrip := hκuTop.mono_exponent (by norm_num)
  have hκuIntegrable : Integrable
      (fun z : ℝ × Phase d => κ z.2 * u z.1 z.2) μstrip :=
    memLp_one_iff_integrable.mp hκuOne
  have huOne : MemLp (Function.uncurry u) (1 : ℝ≥0∞) μstrip :=
    huTop.mono_exponent (by norm_num)
  have huIntegrable : Integrable (Function.uncurry u) μstrip :=
    memLp_one_iff_integrable.mp huOne
  have hGLocalRestrict : LocallyIntegrable g μclosed := by
    rw [hclosedEq]
    exact hGIntegrable.locallyIntegrable
  have hκuLocalRestrict : LocallyIntegrable
      (fun z : ℝ × Phase d => κ z.2 * u z.1 z.2) μclosed := by
    rw [hclosedEq]
    exact hκuIntegrable.locallyIntegrable
  have huLocalRestrict : LocallyIntegrable (Function.uncurry u) μclosed := by
    rw [hclosedEq]
    exact huIntegrable.locallyIntegrable
  have hGLocal : LocallyIntegrableOn g
      (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) (volume.prod (gibbs U ε)) :=
    locallyIntegrableOn_of_locallyIntegrable_restrict hGLocalRestrict
  have hκuLocal : LocallyIntegrableOn
      (fun z : ℝ × Phase d => κ z.2 * u z.1 z.2)
      (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) (volume.prod (gibbs U ε)) :=
    locallyIntegrableOn_of_locallyIntegrable_restrict hκuLocalRestrict
  have huLocal : LocallyIntegrableOn (Function.uncurry u)
      (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) (volume.prod (gibbs U ε)) :=
    locallyIntegrableOn_of_locallyIntegrable_restrict huLocalRestrict
  have hordinary := (weightedTestsEquivalence U γ ε hγ hε).2.2.1
    T hT hLip direction f g κ u hfLocal hGLocal hκuLocal huLocal |>.mp hweak
  exact ⟨hordinary, hfLocal, hGLocal, hκuLocal, huLocal⟩

/-- The mollified endpoints step in the proof of Lemma (ca:lem:pde-kinetic-evolution): transfer the
finite-strip Cauchy identity to its ordinary Lebesgue form using the weighted-test equivalence. This
is an intermediate export for the local mollified time equation. -/
theorem pdeKineticEvolutionMollifiedEndpoints_ordinaryCauchyWeakForm
    {d : ℕ} (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hT : 0 < T) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (direction : GKEK.KineticOperatorDirection)
    (u : ℝ → Phase d → ℝ) (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ) (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hweak : GKEK.KineticCauchyWeakForm direction U γ ε T f g κ u)
    (hbounded : EssentiallyBoundedOn volume (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))
      (Function.uncurry u)) :
    GKEK.OrdinaryKineticCauchyWeakForm direction U γ ε T f g κ u :=
  (pdeKineticEvolutionMollifiedEndpoints_ordinaryCauchyWeakFormData
    U γ ε T hγ hε hT hLip hU0 hConf direction u f g κ hdata hweak hbounded).1

private theorem pdeKineticEvolutionMollifiedEndpoints_ordinaryInteriorParabolicEquation
    {d : ℕ} (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hT : 0 < T) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (direction : GKEK.KineticOperatorDirection)
    (u : ℝ → Phase d → ℝ) (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ) (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hweak : GKEK.KineticCauchyWeakForm direction U γ ε T f g κ u)
    (hbounded : EssentiallyBoundedOn volume (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))
      (Function.uncurry u))
    (ψ : ℝ × Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψsupport : tsupport ψ ⊆ Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) :
    GKEK.OrdinaryParabolicTestPairing direction
        (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) U γ ε (Function.uncurry u) ψ =
      ∫ z in Ioo 0 T ×ˢ (Set.univ : Set (Phase d)),
        (g z - κ z.2 * u z.1 z.2) * ψ z ∂(volume.prod volume) := by
  classical
  obtain ⟨hOrdinary, hfLocal, hgLocal, hκuLocal, huLocal⟩ :=
    pdeKineticEvolutionMollifiedEndpoints_ordinaryCauchyWeakFormData
      U γ ε T hγ hε hT hLip hU0 hConf direction u f g κ hdata hweak hbounded
  let A : Set (ℝ × Phase d) := Ioo 0 T ×ˢ (Set.univ : Set (Phase d))
  let O : (ℝ × Phase d → ℝ) → ℝ := fun η =>
    (∫ t in Ioo 0 T, ∫ x,
      u t x * (-dT η (t, x) - spacetimeLebesgueAdjointFor direction U γ ε η (t, x) +
        κ x * η (t, x)) ∂volume ∂volume) -
      ((∫ t in Ioo 0 T, ∫ x, g (t, x) * η (t, x) ∂volume ∂volume) +
        ∫ x, f x * η (0, x) ∂volume)
  let Op : (ℝ × Phase d → ℝ) → ℝ := fun η =>
    GKEK.OrdinaryParabolicTestPairing direction A U γ ε (Function.uncurry u) η +
      (∫ z in A, (κ z.2 * u z.1 z.2) * η z ∂(volume.prod volume)) -
      ((∫ z in A, g z * η z ∂(volume.prod volume)) +
        ∫ x, f x * η (0, x) ∂volume)
  have hTerminal : IsFiniteStripCauchyTest T ψ := by
    refine ⟨hψ, ?_⟩
    apply Set.disjoint_left.mpr
    intro z hzψ hzT
    have hzI := hψsupport hzψ
    have hzT' : z.1 = T := by simpa using hzT.1
    have ht : 0 < z.1 ∧ z.1 < T := mem_Ioo.mp hzI.1
    rw [hzT'] at ht
    exact (lt_irrefl T) ht.2
  have htraceZero : ∀ x, ψ (0, x) = 0 := by
    intro x
    by_contra hne
    have hsupport : (0, x) ∈ Function.support ψ :=
      Function.mem_support.mpr hne
    have htsupport : (0, x) ∈ tsupport ψ := (subset_tsupport ψ) hsupport
    exact (lt_irrefl (0 : ℝ)) ((mem_Ioo.mp (hψsupport htsupport).1).1)
  have htraceIntegral : ∫ x, f x * ψ (0, x) ∂volume = 0 := by
    simp [htraceZero]
  have hCauchy := hOrdinary ψ hTerminal
  have hOzero : O ψ = 0 := by
    dsimp [O]
    rw [hCauchy, htraceIntegral]
    ring
  have hSplit := weightedTestsEquivalenceStripResidualDecomposition
    U γ ε T hγ hε hT hLip direction f g κ u hfLocal hgLocal hκuLocal huLocal ψ hψ
  have hOeq : O ψ = Op ψ := by
    simpa [O, Op, A] using hSplit.2
  have hOpzero : Op ψ = 0 := hOeq.symm.trans hOzero
  let K : Set (ℝ × Phase d) := tsupport ψ
  let μA : Measure (ℝ × Phase d) := (volume.prod volume).restrict A
  have hK : IsCompact K := hψ.2
  have hGlocalVol := weightedTestsEquivalenceStripLocalIntegrability
    U ε T hε hLip g hgLocal K hK |>.2
  have hκulocalVol := weightedTestsEquivalenceStripLocalIntegrability
    U ε T hε hLip (fun z : ℝ × Phase d => κ z.2 * u z.1 z.2)
      hκuLocal K hK |>.2
  have hGψOn : IntegrableOn (fun z : ℝ × Phase d => g z * ψ z) K μA := by
    change IntegrableOn (fun z : ℝ × Phase d => g z * ψ z) K
      ((volume.prod volume).restrict A)
    simpa [A] using hGlocalVol.mul_continuousOn hψ.1.continuous.continuousOn hK
  have hκuψOn : IntegrableOn
      (fun z : ℝ × Phase d => (κ z.2 * u z.1 z.2) * ψ z) K μA := by
    change IntegrableOn (fun z : ℝ × Phase d =>
      (κ z.2 * u z.1 z.2) * ψ z) K ((volume.prod volume).restrict A)
    simpa [A] using hκulocalVol.mul_continuousOn hψ.1.continuous.continuousOn hK
  have hGψSupport : Function.support (fun z : ℝ × Phase d => g z * ψ z) ⊆ K := by
    exact (subset_tsupport _).trans tsupport_mul_subset_right
  have hκuψSupport : Function.support
      (fun z : ℝ × Phase d => (κ z.2 * u z.1 z.2) * ψ z) ⊆ K := by
    exact (subset_tsupport _).trans tsupport_mul_subset_right
  have hGψ : Integrable (fun z : ℝ × Phase d => g z * ψ z) μA :=
    (integrableOn_iff_integrable_of_support_subset hGψSupport).mp hGψOn
  have hκuψ : Integrable
      (fun z : ℝ × Phase d => (κ z.2 * u z.1 z.2) * ψ z) μA :=
    (integrableOn_iff_integrable_of_support_subset hκuψSupport).mp hκuψOn
  have hsource :
      (∫ z in A, (g z - κ z.2 * u z.1 z.2) * ψ z ∂(volume.prod volume)) =
        (∫ z in A, g z * ψ z ∂(volume.prod volume)) -
          ∫ z in A, (κ z.2 * u z.1 z.2) * ψ z ∂(volume.prod volume) := by
    rw [show (fun z : ℝ × Phase d =>
        (g z - κ z.2 * u z.1 z.2) * ψ z) = fun z =>
          g z * ψ z - (κ z.2 * u z.1 z.2) * ψ z by
      funext z
      ring]
    rw [integral_sub hGψ hκuψ]
  have hpair :
      GKEK.OrdinaryParabolicTestPairing direction A U γ ε
          (Function.uncurry u) ψ =
        (∫ z in A, g z * ψ z ∂(volume.prod volume)) -
          ∫ z in A, (κ z.2 * u z.1 z.2) * ψ z ∂(volume.prod volume) := by
    dsimp [Op, A] at hOpzero
    linarith
  calc
    GKEK.OrdinaryParabolicTestPairing direction A U γ ε
        (Function.uncurry u) ψ =
        (∫ z in A, g z * ψ z ∂(volume.prod volume)) -
          ∫ z in A, (κ z.2 * u z.1 z.2) * ψ z ∂(volume.prod volume) := hpair
    _ = ∫ z in A, (g z - κ z.2 * u z.1 z.2) * ψ z
          ∂(volume.prod volume) := hsource.symm

private theorem pdeKineticEvolutionMollifiedEndpoints_gradientScale {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (c : ℝ)
    (f : E → ℝ) (x : E) (hf : DifferentiableAt ℝ f x) :
    gradient (fun y => c * f y) x = c • gradient f x := by
  unfold gradient
  rw [fderiv_const_mul hf c]
  simp

set_option linter.style.haveILetI false in
private theorem pdeKineticEvolutionMollifiedEndpoints_integrableMulCompact
    {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [T2Space X]
    {μ : Measure X} (K : Set X)
    (hK : IsCompact K) (hKμ : μ K < ⊤) (f b : X → ℝ)
    (hf : MemLp f (⊤ : ℝ≥0∞) μ) (hb : StronglyMeasurable b)
    (hsupport : Function.support b ⊆ K) (B : ℝ)
    (hbound : ∀ x, ‖b x‖ ≤ B) :
    Integrable (fun x => f x * b x) μ := by
  letI instPdeMollifiedEndpointsFiniteSupportMeasure : IsFiniteMeasure (μ.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hKμ⟩
  have hfKTop : MemLp f (⊤ : ℝ≥0∞) (μ.restrict K) :=
    hf.mono_measure Measure.restrict_le_self
  have hfKOne : MemLp f (1 : ℝ≥0∞) (μ.restrict K) :=
    hfKTop.mono_exponent (by norm_num)
  have hfKInt : Integrable f (μ.restrict K) := memLp_one_iff_integrable.mp hfKOne
  have hbBound : ∀ x, ‖b x‖ ≤ max B 0 := fun x => (hbound x).trans (le_max_left _ _)
  have hbBound' : ∀ᵐ x ∂(μ.restrict K), ‖b x‖ ≤ max B 0 := ae_of_all _ hbBound
  have hOn : Integrable (fun x => f x * b x) (μ.restrict K) :=
    hfKInt.mul_bdd hb.aestronglyMeasurable.restrict hbBound'
  have htsupport : tsupport b ⊆ K := closure_minimal hsupport hK.isClosed
  have hprodSupport : Function.support (fun x => f x * b x) ⊆ K :=
    (subset_tsupport _).trans (tsupport_mul_subset_right.trans htsupport)
  exact (integrableOn_iff_integrable_of_support_subset hprodSupport).mp hOn

private theorem pdeKineticEvolutionMollifiedEndpoints_productAdjoint {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (direction : GKEK.KineticOperatorDirection)
    (θ : ℝ → ℝ) (k : Phase d → ℝ) (hk : ContDiff ℝ ∞ k)
    (x : Phase d) (t : ℝ) (y : Phase d) :
    GKEK.spacetimeLebesgueAdjointFor direction U γ ε
        (fun z : ℝ × Phase d => θ z.1 * k (x - z.2)) (t, y) =
      θ t * GKEK.phaseLebesgueAdjointFor direction U γ ε
        (fun y₀ => k (x - y₀)) y := by
  have hphaseq : ContDiff ℝ ∞ (fun q : Pos d => Phase.mk q y.p) := by
    change ContDiff ℝ ∞ (fun q => WithLp.toLp 2 (q, y.p))
    exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
  have hphasep : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk y.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (y.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hargq : ContDiff ℝ ∞ (fun q : Pos d => x - Phase.mk q y.p) :=
    contDiff_const.sub hphaseq
  have hargp : ContDiff ℝ ∞ (fun p : Pos d => x - Phase.mk y.q p) :=
    contDiff_const.sub hphasep
  have hkq : ContDiff ℝ ∞ (fun q : Pos d => k (x - Phase.mk q y.p)) := hk.comp hargq
  have hkp : ContDiff ℝ ∞ (fun p : Pos d => k (x - Phase.mk y.q p)) := hk.comp hargp
  have hq : GKEK.gradQ (fun z : ℝ × Phase d => θ z.1 * k (x - z.2)) (t, y) =
      θ t • GKEK.gradQ (fun z : ℝ × Phase d => k (x - z.2)) (0, y) := by
    change gradient (fun q : Pos d => θ t * k (x - Phase.mk q y.p)) y.q = _
    exact pdeKineticEvolutionMollifiedEndpoints_gradientScale (θ t)
      (fun q : Pos d => k (x - Phase.mk q y.p)) y.q
      (hkq.differentiable (by norm_num) y.q)
  have hp : GKEK.gradP (fun z : ℝ × Phase d => θ z.1 * k (x - z.2)) (t, y) =
      θ t • GKEK.gradP (fun z : ℝ × Phase d => k (x - z.2)) (0, y) := by
    change gradient (fun p : Pos d => θ t * k (x - Phase.mk y.q p)) y.p = _
    exact pdeKineticEvolutionMollifiedEndpoints_gradientScale (θ t)
      (fun p : Pos d => k (x - Phase.mk y.q p)) y.p
      (hkp.differentiable (by norm_num) y.p)
  have hlap : GKEK.lapP (fun z : ℝ × Phase d => θ z.1 * k (x - z.2)) (t, y) =
      θ t * GKEK.lapP (fun z : ℝ × Phase d => k (x - z.2)) (0, y) := by
    change Δ (fun p : Pos d => θ t * k (x - Phase.mk y.q p)) y.p = _
    have h := InnerProductSpace.laplacian_smul (𝕜 := ℝ)
      (f := fun p : Pos d => k (x - Phase.mk y.q p)) (x := y.p) (θ t)
      (hkp.contDiffAt.of_le (by simp))
    have hfun : (fun p : Pos d => θ t * k (x - Phase.mk y.q p)) =
        θ t • (fun p : Pos d => k (x - Phase.mk y.q p)) := by
      funext p
      simp
    rw [hfun]
    simpa [GKEK.lapP] using h
  cases direction <;>
    simp only [GKEK.spacetimeLebesgueAdjointFor, GKEK.phaseLebesgueAdjointFor,
      GKEK.spatialLebesgueAdjointFor, GKEK.spatialLebesgueAdjoint,
      GKEK.spatialLebesgueAdjointOfAdjOp] <;>
    simp only [GKEK.gradQ, GKEK.gradP, GKEK.lapP] at hq hp hlap ⊢ <;>
    rw [hq, hp, hlap] <;>
    simp only [inner_smul_right] <;>
    ring

private theorem pdeKineticEvolutionMollifiedEndpoints_productTimeDerivative
    {d : ℕ} (θ : ℝ → ℝ) (k : Phase d → ℝ) (x : Phase d)
    (t : ℝ) (y : Phase d) :
    GKEK.dT (fun z : ℝ × Phase d => θ z.1 * k (x - z.2)) (t, y) =
      deriv θ t * k (x - y) := by
  simp [GKEK.dT]

private theorem pdeKineticEvolutionMollifiedEndpoints_productTestValid
    {d : ℕ} (T : ℝ) (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (hθcompact : HasCompactSupport θ) (hθT : T ∉ tsupport θ)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (x : Phase d) :
    GKEK.IsFiniteStripCauchyTest T
      (fun z : ℝ × Phase d => θ z.1 * phaseMollifier φ δ (x - z.2)) := by
  let ψ : ℝ × Phase d → ℝ := fun z => θ z.1 * phaseMollifier φ δ (x-z.2)
  have hkernel := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hψsmooth : ContDiff ℝ ∞ ψ := by
    dsimp [ψ]
    exact (hθ.comp contDiff_fst).mul
      (hkernel.1.1.comp (contDiff_const.sub contDiff_snd))
  have htime : tsupport (fun z : ℝ × Phase d => θ z.1) ⊆
      Prod.fst ⁻¹' tsupport θ :=
    tsupport_comp_subset_preimage θ (by fun_prop)
  have hphase : tsupport (fun z : ℝ × Phase d =>
      phaseMollifier φ δ (x-z.2)) ⊆
      (fun z : ℝ × Phase d => x-z.2) ⁻¹' tsupport (phaseMollifier φ δ) :=
    tsupport_comp_subset_preimage (phaseMollifier φ δ) (by fun_prop)
  have hψsupport : tsupport ψ ⊆ tsupport θ ×ˢ Metric.closedBall x δ.1 := by
    intro z hz
    change z ∈ tsupport (fun z : ℝ × Phase d =>
      θ z.1 * phaseMollifier φ δ (x-z.2)) at hz
    have hleft : tsupport (fun z : ℝ × Phase d =>
        θ z.1 * phaseMollifier φ δ (x-z.2)) ⊆
        tsupport (fun z : ℝ × Phase d => θ z.1) := tsupport_mul_subset_left
    have hright : tsupport (fun z : ℝ × Phase d =>
        θ z.1 * phaseMollifier φ δ (x-z.2)) ⊆
        tsupport (fun z : ℝ × Phase d => phaseMollifier φ δ (x-z.2)) :=
      tsupport_mul_subset_right
    have hztime : z.1 ∈ tsupport θ := htime (hleft hz)
    have hzphase := hphase (hright hz)
    have hzball0 : x-z.2 ∈ Metric.closedBall (0 : Phase d) δ.1 :=
      hkernel.2.1 hzphase
    have hnorm : ‖x-z.2‖ ≤ δ.1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hzball0
    have hball : z.2 ∈ Metric.closedBall x δ.1 := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      simpa [norm_sub_rev] using hnorm
    exact ⟨hztime, hball⟩
  have hψcompact : HasCompactSupport ψ := by
    change IsCompact (tsupport ψ)
    exact (hθcompact.isCompact.prod (isCompact_closedBall x δ.1)).of_isClosed_subset
      (isClosed_tsupport ψ) hψsupport
  have hterminal : Disjoint (tsupport ψ) ({T} ×ˢ (Set.univ : Set (Phase d))) := by
    apply Set.disjoint_left.mpr
    intro z hzψ hzT
    have hztime := htime (tsupport_mul_subset_left hzψ)
    have : z.1 = T := by simpa using hzT.1
    exact hθT (this ▸ hztime)
  exact ⟨⟨hψsmooth, hψcompact⟩, hterminal⟩

set_option linter.style.haveILetI false in
/-- The mollified endpoints step in the proof of Lemma (ca:lem:pde-kinetic-evolution): testing the
ordinary finite-strip equation by a time factor and a fixed phase mollifier gives the scalar weak
time equation, including its initial trace. -/
theorem pdeKineticEvolutionMollifiedEndpoints_scalarMollifierTimeIdentity
    {d : ℕ} (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hT : 0 < T) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (direction : GKEK.KineticOperatorDirection)
    (u : ℝ → Phase d → ℝ) (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ) (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hweak : GKEK.KineticCauchyWeakForm direction U γ ε T f g κ u)
    (hbounded : EssentiallyBoundedOn volume (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))
      (Function.uncurry u))
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (hθcompact : HasCompactSupport θ)
    (hθT : T ∉ tsupport θ) (x : Phase d) :
    ∫ t in Ioo (0 : ℝ) T,
        (-(deriv θ t * phaseMollify φ δ (u t) x) -
          θ t * ∫ y, u t y * phaseLebesgueAdjointFor direction U γ ε
            (fun y₀ => phaseMollifier φ δ (x-y₀)) y ∂volume) ∂volume =
      ∫ t in Ioo (0 : ℝ) T,
        θ t * phaseMollify φ δ
          (fun y => g (t,y) - κ y * u t y) x ∂volume +
        θ 0 * phaseMollify φ δ f x := by
  classical
  let A : Set (ℝ × Phase d) := Ioo 0 T ×ˢ (Set.univ : Set (Phase d))
  let μ : Measure (ℝ × Phase d) := (volume.restrict (Ioo 0 T)).prod volume
  let k : Phase d → ℝ := phaseMollifier φ δ
  let a : Phase d → ℝ := fun y => phaseLebesgueAdjointFor direction U γ ε
    (fun y₀ => k (x-y₀)) y
  let ψ : ℝ × Phase d → ℝ := fun z => θ z.1 * k (x-z.2)
  let r : ℝ × Phase d → ℝ := fun z => g z - κ z.2 * u z.1 z.2
  have htest := pdeKineticEvolutionMollifiedEndpoints_productTestValid
    T θ hθ hθcompact hθT φ hφ δ x
  have hkernel := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hkcontinuous : Continuous k := hkernel.1.1.continuous
  have hbox : IsCompact (tsupport θ ×ˢ Metric.closedBall x δ.1) :=
    hθcompact.isCompact.prod (isCompact_closedBall x δ.1)
  have hboxμ : μ (tsupport θ ×ˢ Metric.closedBall x δ.1) < ⊤ := by
    letI instPdeMollifiedEndpointsScalarProductLocallyFinite : IsLocallyFiniteMeasure μ := by
      dsimp [μ]
      infer_instance
    exact hbox.measure_lt_top
  have hμmeasure : μ = (volume.prod volume).restrict A := by
    simpa [μ, A] using
      (Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume) (s := Ioo 0 T))
  have hgA : MemLp g (⊤ : ℝ≥0∞) (volume.restrict A) := by
    simpa [EssentiallyBoundedOn, A] using hdata.2.1
  have hg : MemLp g (⊤ : ℝ≥0∞) μ := by
    rw [hμmeasure]
    simpa only [Measure.volume_eq_prod] using hgA
  have huClosed : MemLp (Function.uncurry u) (⊤ : ℝ≥0∞)
      (volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))) := by
    simpa [EssentiallyBoundedOn] using hbounded
  have hAclosed : A ⊆ Icc 0 T ×ˢ (Set.univ : Set (Phase d)) := by
    rintro ⟨t,y⟩ hz
    exact ⟨⟨(mem_Ioo.mp hz.1).1.le, (mem_Ioo.mp hz.1).2.le⟩, hz.2⟩
  have hμle : μ ≤ volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) := by
    rw [hμmeasure, Measure.volume_eq_prod]
    exact Measure.restrict_mono_set _ hAclosed
  have hu : MemLp (Function.uncurry u) (⊤ : ℝ≥0∞) μ := huClosed.mono_measure hμle
  have hκVol : MemLp κ (⊤ : ℝ≥0∞) volume := by
    simpa [EssentiallyBoundedOn] using hdata.2.2.1
  have hsnd : QuasiMeasurePreserving (Prod.snd : ℝ × Phase d → Phase d) μ volume := by
    change QuasiMeasurePreserving (Prod.snd : ℝ × Phase d → Phase d)
      ((volume.restrict (Ioo 0 T)).prod volume) volume
    exact Measure.quasiMeasurePreserving_snd
  have hκStrong : AEStronglyMeasurable (fun z : ℝ × Phase d => κ z.2) μ :=
    hκVol.aestronglyMeasurable.comp_quasiMeasurePreserving hsnd
  have hκBound : ∀ᵐ z ∂μ, ‖κ z.2‖ ≤ lpNorm κ (⊤ : ℝ≥0∞) volume :=
    hsnd.ae (ae_le_lpNorm_exponent_top hκVol)
  have hκuStrong : AEStronglyMeasurable
      (fun z : ℝ × Phase d => κ z.2 * u z.1 z.2) μ := by
    change AEStronglyMeasurable
      ((fun z : ℝ × Phase d => κ z.2) * Function.uncurry u) μ
    exact hκStrong.mul hu.aestronglyMeasurable
  have hκuBound : ∀ᵐ z ∂μ,
      ‖κ z.2 * u z.1 z.2‖ ≤
        lpNorm κ (⊤ : ℝ≥0∞) volume * lpNorm (Function.uncurry u) (⊤ : ℝ≥0∞) μ := by
    filter_upwards [hκBound, ae_le_lpNorm_exponent_top hu] with z hκ huBound
    calc
      ‖κ z.2 * u z.1 z.2‖ = ‖κ z.2‖ * ‖u z.1 z.2‖ := norm_mul _ _
      _ ≤ lpNorm κ (⊤ : ℝ≥0∞) volume *
          lpNorm (Function.uncurry u) (⊤ : ℝ≥0∞) μ :=
        mul_le_mul hκ huBound (norm_nonneg _) (le_trans (norm_nonneg _) hκ)
  have hκu : MemLp (fun z : ℝ × Phase d => κ z.2 * u z.1 z.2)
      (⊤ : ℝ≥0∞) μ := memLp_top_of_bound hκuStrong _ hκuBound
  have hoperatorLip : LocallyLipschitzOn
      (GKEK.projQ (Set.univ : Set (Phase d))) U := by
    have hLipAll : LocallyLipschitzOn (Set.univ : Set (Pos d)) U := by
      simpa [LocallyLipschitzOn, LocallyLipschitz] using hLip
    exact hLipAll.mono (Set.subset_univ _)
  have hoperator := GKEK.Internal.Cauchy.parabolicLebesgueTestOperators_compactData
    U γ ε hγ hε direction (Set.univ : Set (Phase d)) isOpen_univ hoperatorLip
    ψ htest.1 (by simp)
  rcases hoperator with ⟨hSstrong, _, hSsupport, _, ⟨BS, hSbounds⟩⟩
  let S : ℝ × Phase d → ℝ :=
    GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ
  have hSstrong' : StronglyMeasurable S := by simpa [S] using hSstrong
  have hSsupport' : tsupport S ⊆ tsupport ψ := by simpa [S] using hSsupport
  have hψsupport : tsupport ψ ⊆ tsupport θ ×ˢ Metric.closedBall x δ.1 := by
    intro z hz
    change z ∈ tsupport (fun z : ℝ × Phase d => θ z.1 * k (x-z.2)) at hz
    have hleft : tsupport (fun z : ℝ × Phase d => θ z.1 * k (x-z.2)) ⊆
        tsupport (fun z : ℝ × Phase d => θ z.1) := tsupport_mul_subset_left
    have hright : tsupport (fun z : ℝ × Phase d => θ z.1 * k (x-z.2)) ⊆
        tsupport (fun z : ℝ × Phase d => k (x-z.2)) := tsupport_mul_subset_right
    have htpre := tsupport_comp_subset_preimage θ (by fun_prop) (hleft hz)
    have ht : z.1 ∈ tsupport θ := htpre
    have hypre := tsupport_comp_subset_preimage k (by fun_prop) (hright hz)
    have hy0 : x-z.2 ∈ tsupport k := hypre
    have hyball := hkernel.2.1 hy0
    have hnorm : ‖x-z.2‖ ≤ δ.1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hyball
    have hy : z.2 ∈ Metric.closedBall x δ.1 := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      simpa [norm_sub_rev] using hnorm
    exact ⟨ht, hy⟩
  have hSsupportBox : Function.support S ⊆ tsupport θ ×ˢ Metric.closedBall x δ.1 :=
    (subset_tsupport _).trans (hSsupport'.trans hψsupport)
  have hSbound' : ∀ z, ‖S z‖ ≤ BS := by
    intro z
    exact (hSbounds z).1
  have hθcont : Continuous θ := hθ.continuous
  let hDtest : ℝ × Phase d → ℝ := fun z => deriv θ z.1 * k (x-z.2)
  have hDtestCont : Continuous hDtest := by
    change Continuous (fun z : ℝ × Phase d => deriv θ z.1 * k (x-z.2))
    exact (hθ.continuous_deriv (by norm_num)).comp continuous_fst |>.mul
      (hkcontinuous.comp (continuous_const.sub continuous_snd))
  have hDtestSupport : tsupport hDtest ⊆ tsupport θ ×ˢ Metric.closedBall x δ.1 := by
    intro z hz
    change z ∈ tsupport (fun z : ℝ × Phase d => deriv θ z.1 * k (x-z.2)) at hz
    have hleft : tsupport (fun z : ℝ × Phase d => deriv θ z.1 * k (x-z.2)) ⊆
        tsupport (fun z : ℝ × Phase d => deriv θ z.1) := tsupport_mul_subset_left
    have hright : tsupport (fun z : ℝ × Phase d => deriv θ z.1 * k (x-z.2)) ⊆
        tsupport (fun z : ℝ × Phase d => k (x-z.2)) := tsupport_mul_subset_right
    have hderivPre := tsupport_comp_subset_preimage (deriv θ) (by fun_prop) (hleft hz)
    have hderiv : z.1 ∈ tsupport (deriv θ) := hderivPre
    have ht : z.1 ∈ tsupport θ := tsupport_deriv_subset hderiv
    have hypre := tsupport_comp_subset_preimage k (by fun_prop) (hright hz)
    have hy0 : x-z.2 ∈ tsupport k := hypre
    have hyball := hkernel.2.1 hy0
    have hnorm : ‖x-z.2‖ ≤ δ.1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hyball
    have hy : z.2 ∈ Metric.closedBall x δ.1 := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      simpa [norm_sub_rev] using hnorm
    exact ⟨ht, hy⟩
  have hDtestCompact : HasCompactSupport hDtest := by
    change IsCompact (tsupport hDtest)
    exact hbox.of_isClosed_subset (isClosed_tsupport _) hDtestSupport
  obtain ⟨BD, hDtestBound⟩ := hDtestCont.bounded_above_of_compact_support hDtestCompact
  have hψcont : Continuous ψ := by
    dsimp [ψ]
    exact hθcont.comp continuous_fst |>.mul
      (hkcontinuous.comp (continuous_const.sub continuous_snd))
  have hψcompact : HasCompactSupport ψ := by
    change IsCompact (tsupport ψ)
    exact hbox.of_isClosed_subset (isClosed_tsupport _) hψsupport
  obtain ⟨Bψ, hψbound⟩ := hψcont.bounded_above_of_compact_support hψcompact
  letI instPdeMollifiedEndpointsScalarFiniteBox : IsFiniteMeasure (μ.restrict
      (tsupport θ ×ˢ Metric.closedBall x δ.1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact hboxμ
  have hDstrong : StronglyMeasurable hDtest := hDtestCont.stronglyMeasurable
  have hDint : Integrable
      (fun z : ℝ × Phase d => Function.uncurry u z * (-hDtest z)) μ := by
    have hnegSupport : Function.support (fun z : ℝ × Phase d => -hDtest z) ⊆
        tsupport θ ×ˢ Metric.closedBall x δ.1 := by
      intro z hz
      have hzpos : z ∈ Function.support hDtest := by
        change hDtest z ≠ 0
        intro hz0
        exact hz (by simp [hz0])
      exact hDtestSupport ((subset_tsupport _) hzpos)
    have hnegBound : ∀ z, ‖-hDtest z‖ ≤ BD := by
      intro z
      simpa [norm_neg] using hDtestBound z
    exact pdeKineticEvolutionMollifiedEndpoints_integrableMulCompact
      (tsupport θ ×ˢ Metric.closedBall x δ.1) hbox hboxμ (Function.uncurry u)
      (fun z => -hDtest z) hu hDstrong.neg hnegSupport BD hnegBound
  have hSint : Integrable
      (fun z : ℝ × Phase d => Function.uncurry u z * (-S z)) μ := by
    have hnegSupport : Function.support (fun z : ℝ × Phase d => -S z) ⊆
        tsupport θ ×ˢ Metric.closedBall x δ.1 := by
      intro z hz
      have hzpos : z ∈ Function.support S := by
        change S z ≠ 0
        intro hz0
        exact hz (by simp [hz0])
      exact hSsupportBox hzpos
    have hnegBound : ∀ z, ‖-S z‖ ≤ BS := by
      intro z
      simpa [norm_neg] using hSbound' z
    exact pdeKineticEvolutionMollifiedEndpoints_integrableMulCompact
      (tsupport θ ×ˢ Metric.closedBall x δ.1) hbox hboxμ (Function.uncurry u)
      (fun z => -S z) hu hSstrong'.neg hnegSupport BS hnegBound
  have hKuint : Integrable
      (fun z : ℝ × Phase d => κ z.2 * u z.1 z.2 * ψ z) μ := by
    exact pdeKineticEvolutionMollifiedEndpoints_integrableMulCompact
      (tsupport θ ×ˢ Metric.closedBall x δ.1) hbox hboxμ
      (fun z : ℝ × Phase d => κ z.2 * u z.1 z.2) ψ hκu
      hψcont.stronglyMeasurable ((subset_tsupport _) |>.trans hψsupport) Bψ hψbound
  have hGint : Integrable (fun z : ℝ × Phase d => g z * ψ z) μ := by
    exact pdeKineticEvolutionMollifiedEndpoints_integrableMulCompact
      (tsupport θ ×ˢ Metric.closedBall x δ.1) hbox hboxμ g ψ hg
      hψcont.stronglyMeasurable ((subset_tsupport _) |>.trans hψsupport) Bψ hψbound
  have hDformula (z : ℝ × Phase d) : GKEK.dT ψ z = hDtest z := by
    dsimp [ψ, hDtest, k]
    exact pdeKineticEvolutionMollifiedEndpoints_productTimeDerivative
      θ (phaseMollifier φ δ) x z.1 z.2
  have hSformula (z : ℝ × Phase d) : S z = θ z.1 * a z.2 := by
    exact pdeKineticEvolutionMollifiedEndpoints_productAdjoint
      U γ ε direction θ (phaseMollifier φ δ) hkernel.1.1 x z.1 z.2
  have htestInt : Integrable
      (fun z : ℝ × Phase d => Function.uncurry u z *
        (-GKEK.dT ψ z - S z + κ z.2 * ψ z)) μ := by
    have hEq : (fun z : ℝ × Phase d => Function.uncurry u z *
        (-GKEK.dT ψ z - S z + κ z.2 * ψ z)) =
        (fun z => Function.uncurry u z * (-hDtest z) +
          Function.uncurry u z * (-S z) + κ z.2 * u z.1 z.2 * ψ z) := by
      funext z
      rw [hDformula z]
      simp only [Function.uncurry]
      ring
    rw [hEq]
    exact hDint.add hSint |>.add hKuint
  have hOrdinary := pdeKineticEvolutionMollifiedEndpoints_ordinaryCauchyWeakForm
    U γ ε T hγ hε hT hLip hU0 hConf direction u f g κ hdata hweak hbounded
  have hweakProd :
      (∫ z, Function.uncurry u z *
        (-GKEK.dT ψ z - S z + κ z.2 * ψ z) ∂μ) =
      (∫ z, g z * ψ z ∂μ) + θ 0 * phaseMollify φ δ f x := by
    have hleft :
        (∫ t in Ioo 0 T, ∫ y, u t y *
          (-GKEK.dT ψ (t,y) - S (t,y) + κ y * ψ (t,y)) ∂volume ∂volume) =
          ∫ z, Function.uncurry u z *
            (-GKEK.dT ψ z - S z + κ z.2 * ψ z) ∂μ := by
      exact MeasureTheory.integral_integral htestInt
    have hGleft :
        (∫ t in Ioo 0 T, ∫ y, g (t,y) * ψ (t,y) ∂volume ∂volume) =
          ∫ z, g z * ψ z ∂μ := by
      exact MeasureTheory.integral_integral hGint
    have hInit : ∫ y, f y * ψ (0,y) ∂volume =
        θ 0 * phaseMollify φ δ f x := by
      calc
        _ = ∫ y, θ 0 * (f y * k (x-y)) ∂volume := by
          apply integral_congr_ae
          filter_upwards [] with y
          simp only [ψ, k]
          ring
        _ = θ 0 * phaseMollify φ δ f x := by
          change (∫ y, θ 0 * (f y * k (x-y)) ∂volume) =
            θ 0 * ∫ y, f y * k (x-y) ∂volume
          exact integral_const_mul _ _
    have hweak := hOrdinary ψ htest
    rw [hleft, hGleft] at hweak
    rw [hInit] at hweak
    exact hweak
  have hsum :
      (∫ z, Function.uncurry u z * (-hDtest z) ∂μ) +
        ∫ z, Function.uncurry u z * (-S z) ∂μ =
      (∫ z, g z * ψ z ∂μ) - ∫ z, κ z.2 * u z.1 z.2 * ψ z ∂μ +
        θ 0 * phaseMollify φ δ f x := by
    have hweak' :
        (∫ z, Function.uncurry u z * (-hDtest z) ∂μ) +
          ∫ z, Function.uncurry u z * (-S z) ∂μ +
          ∫ z, κ z.2 * u z.1 z.2 * ψ z ∂μ =
        (∫ z, g z * ψ z ∂μ) + θ 0 * phaseMollify φ δ f x := by
      have hsplit :
          (∫ z, Function.uncurry u z *
            (-GKEK.dT ψ z - S z + κ z.2 * ψ z) ∂μ) =
          (∫ z, Function.uncurry u z * (-hDtest z) ∂μ) +
            (∫ z, Function.uncurry u z * (-S z) ∂μ) +
            ∫ z, κ z.2 * u z.1 z.2 * ψ z ∂μ := by
        calc
          _ = ∫ z, (Function.uncurry u z * (-hDtest z) +
                Function.uncurry u z * (-S z)) +
                κ z.2 * u z.1 z.2 * ψ z ∂μ := by
            apply integral_congr_ae
            filter_upwards [] with z
            rw [hDformula z]
            simp only [Function.uncurry]
            ring
          _ = _ := by
            calc
              _ = (∫ z, Function.uncurry u z * (-hDtest z) +
                    Function.uncurry u z * (-S z) ∂μ) +
                    ∫ z, κ z.2 * u z.1 z.2 * ψ z ∂μ := by
                change (∫ z, (fun z => Function.uncurry u z * (-hDtest z) +
                    Function.uncurry u z * (-S z)) z +
                    (fun z => κ z.2 * u z.1 z.2 * ψ z) z ∂μ) = _
                exact integral_add (hDint.add hSint) hKuint
              _ = _ := by rw [integral_add hDint hSint]
      exact hsplit.symm.trans hweakProd
    linarith [hweak']
  have hsourceInt :
      ∫ z, r z * ψ z ∂μ =
        (∫ z, g z * ψ z ∂μ) - ∫ z, κ z.2 * u z.1 z.2 * ψ z ∂μ := by
    have hEq : (fun z : ℝ × Phase d => r z * ψ z) =
        (fun z => g z * ψ z - κ z.2 * u z.1 z.2 * ψ z) := by
      funext z
      change (g z - κ z.2 * u z.1 z.2) * ψ z = _
      exact sub_mul _ _ _
    rw [hEq, integral_sub hGint hKuint]
  have hUD :
      (∫ z, Function.uncurry u z * (-hDtest z) ∂μ =
        ∫ t in Ioo 0 T, -(deriv θ t * phaseMollify φ δ (u t) x) ∂volume) ∧
      Integrable (fun t => -(deriv θ t * phaseMollify φ δ (u t) x))
        (volume.restrict (Ioo 0 T)) := by
    have hDsliceEq (t : ℝ) :
        ∫ y, u t y * (-hDtest (t,y)) ∂volume =
          -(deriv θ t * phaseMollify φ δ (u t) x) := by
      calc
        _ = ∫ y, -(deriv θ t * (u t y * k (x-y))) ∂volume := by
          apply integral_congr_ae
          filter_upwards [] with y
          simp only [hDtest, k]
          ring
        _ = -(deriv θ t * ∫ y, u t y * k (x-y) ∂volume) := by
          calc
            _ = ∫ y, (-deriv θ t) * (u t y * k (x-y)) ∂volume := by
              apply integral_congr_ae
              filter_upwards [] with y
              ring
            _ = (-deriv θ t) * ∫ y, u t y * k (x-y) ∂volume :=
              integral_const_mul _ _
            _ = _ := by ring
        _ = _ := rfl
    have hDsliceInt : Integrable
        (fun t => ∫ y, u t y * (-hDtest (t,y)) ∂volume)
        (volume.restrict (Ioo 0 T)) := by
      change Integrable (fun t => ∫ y,
        (fun z => Function.uncurry u z * (-hDtest z)) (t,y) ∂volume)
        (volume.restrict (Ioo 0 T))
      exact hDint.integral_prod_left
    have hDtargetInt : Integrable
        (fun t => -(deriv θ t * phaseMollify φ δ (u t) x))
        (volume.restrict (Ioo 0 T)) :=
      hDsliceInt.congr (Filter.Eventually.of_forall hDsliceEq)
    have hprod :
        (∫ t in Ioo 0 T, ∫ y, u t y * (-hDtest (t,y)) ∂volume ∂volume) =
          ∫ z, Function.uncurry u z * (-hDtest z) ∂μ := by
      exact MeasureTheory.integral_integral hDint
    constructor
    · rw [← hprod]
      apply integral_congr_ae
      filter_upwards [] with t
      exact hDsliceEq t
    · exact hDtargetInt
  have hUS :
      (∫ z, Function.uncurry u z * (-S z) ∂μ =
        ∫ t in Ioo 0 T,
          -θ t * (∫ y, u t y * a y ∂volume) ∂volume) ∧
      Integrable (fun t => -θ t * (∫ y, u t y * a y ∂volume))
        (volume.restrict (Ioo 0 T)) := by
    have hSsliceEq (t : ℝ) :
        ∫ y, u t y * (-S (t,y)) ∂volume =
          -θ t * (∫ y, u t y * a y ∂volume) := by
      calc
        _ = ∫ y, (-θ t) * (u t y * a y) ∂volume := by
          apply integral_congr_ae
          filter_upwards [] with y
          rw [hSformula]
          ring
        _ = _ := integral_const_mul _ _
    have hSsliceInt : Integrable
        (fun t => ∫ y, u t y * (-S (t,y)) ∂volume)
        (volume.restrict (Ioo 0 T)) := by
      change Integrable (fun t => ∫ y,
        (fun z => Function.uncurry u z * (-S z)) (t,y) ∂volume)
        (volume.restrict (Ioo 0 T))
      exact hSint.integral_prod_left
    have hStargetInt : Integrable
        (fun t => -θ t * (∫ y, u t y * a y ∂volume))
        (volume.restrict (Ioo 0 T)) :=
      hSsliceInt.congr (Filter.Eventually.of_forall hSsliceEq)
    have hprod :
        (∫ t in Ioo 0 T, ∫ y, u t y * (-S (t,y)) ∂volume ∂volume) =
          ∫ z, Function.uncurry u z * (-S z) ∂μ := by
      exact MeasureTheory.integral_integral hSint
    constructor
    · rw [← hprod]
      apply integral_congr_ae
      filter_upwards [] with t
      exact hSsliceEq t
    · exact hStargetInt
  have hR : ∫ z, r z * ψ z ∂μ =
      ∫ t in Ioo 0 T, θ t * phaseMollify φ δ (fun y => r (t,y)) x ∂volume := by
    have hRint : Integrable (fun z : ℝ × Phase d => r z * ψ z) μ := by
      rw [show (fun z : ℝ × Phase d => r z * ψ z) =
          (fun z => g z * ψ z - κ z.2 * u z.1 z.2 * ψ z) by
        funext z
        change (g z - κ z.2 * u z.1 z.2) * ψ z = _
        exact sub_mul _ _ _]
      exact hGint.sub hKuint
    have hprod :
        (∫ t in Ioo 0 T, ∫ y, r (t,y) * ψ (t,y) ∂volume ∂volume) =
          ∫ z, r z * ψ z ∂μ := by
      exact MeasureTheory.integral_integral hRint
    rw [← hprod]
    apply integral_congr_ae
    filter_upwards [] with t
    calc
      _ = ∫ y, θ t * (r (t,y) * k (x-y)) ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with y
        simp only [ψ, k]
        ring
      _ = θ t * phaseMollify φ δ (fun y => r (t,y)) x := by
        change (∫ y, θ t * (r (t,y) * k (x-y)) ∂volume) =
          θ t * ∫ y, r (t,y) * k (x-y) ∂volume
        rw [integral_const_mul]
  calc
    _ = (∫ z, Function.uncurry u z * (-hDtest z) ∂μ) +
          ∫ z, Function.uncurry u z * (-S z) ∂μ := by
      rw [hUD.1, hUS.1]
      rw [← integral_add hUD.2 hUS.2]
      apply integral_congr_ae
      filter_upwards [] with t
      ring
    _ = (∫ z, r z * ψ z ∂μ) + θ 0 * phaseMollify φ δ f x := by
      rw [hsourceInt]
      exact hsum
    _ = _ := by rw [hR]

set_option linter.style.haveILetI false in
/-- The mollified endpoints step in the proof of Lemma (ca:lem:pde-kinetic-evolution): the spacetime
phase convolution satisfies the full ordinary parabolic pairing equation on the open strip, with its
source and both commutator corrections. This is the convolution-level equation used to establish the
eventual common-witness clause. -/
theorem pdeKineticEvolutionMollifiedEndpoints_spacetimeConvolutionEquation
    {d : ℕ} (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hT : 0 < T) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (direction : GKEK.KineticOperatorDirection)
    (u : ℝ → Phase d → ℝ) (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ) (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hweak : GKEK.KineticCauchyWeakForm direction U γ ε T f g κ u)
    (hbounded : EssentiallyBoundedOn volume (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))
      (Function.uncurry u))
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    ∀ ψ : ℝ × Phase d → ℝ, GKEK.IsSmoothCompactTimePhaseTest ψ →
      tsupport ψ ⊆ Ioo 0 T ×ˢ (Set.univ : Set (Phase d)) →
      GKEK.OrdinaryParabolicTestPairing direction
          (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) U γ ε
          (fun z => spacetimePhaseMollify φ δ (Function.uncurry u) z.1 z.2) ψ =
        (∫ z in Ioo 0 T ×ˢ (Set.univ : Set (Phase d)),
          (spacetimePhaseMollify φ δ
            (fun y : ℝ × Phase d => g (y.1, y.2) - κ y.2 * u y.1 y.2) z.1 z.2 -
            commutator (Function.uncurry u) direction γ φ δ z.1 z.2) * ψ z
            ∂(volume.prod volume)) -
          (if direction = .forward then 1 else -1) *
            ∫ z in Ioo 0 T ×ˢ (Set.univ : Set (Phase d)),
              inner ℝ (forceCommutator U φ δ (Function.uncurry u) z.1 z.2)
                (GKEK.gradP ψ z) ∂(volume.prod volume) := by
  classical
  let A : Set (ℝ × Phase d) := Ioo 0 T ×ˢ (Set.univ : Set (Phase d))
  let μL : Measure (ℝ × Phase d) := (volume.restrict (Ioo 0 T)).prod volume
  let s : ℝ × Phase d → ℝ := fun z => g z - κ z.2 * u z.1 z.2
  have hmeasure : μL = (volume.prod volume).restrict A := by
    simpa [μL, A] using
      (Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume) (s := Ioo 0 T))
  have hgA' : MemLp g (⊤ : ℝ≥0∞) (volume.restrict A) := by
    simpa [EssentiallyBoundedOn, A] using hdata.2.1
  have hgA : MemLp g (⊤ : ℝ≥0∞) ((volume.prod volume).restrict A) := by
    simpa only [Measure.volume_eq_prod] using hgA'
  have hgTop : MemLp g (⊤ : ℝ≥0∞) μL := by
    rw [hmeasure]
    exact hgA
  have hκTop : MemLp κ (⊤ : ℝ≥0∞) volume := by
    simpa [EssentiallyBoundedOn] using hdata.2.2.1
  have hclosed : Ioo 0 T ×ˢ (Set.univ : Set (Phase d)) ⊆
      Icc 0 T ×ˢ (Set.univ : Set (Phase d)) := by
    rintro ⟨t, x⟩ hz
    exact ⟨⟨(mem_Ioo.mp hz.1).1.le, (mem_Ioo.mp hz.1).2.le⟩, hz.2⟩
  have huTop : MemLp (Function.uncurry u) (⊤ : ℝ≥0∞) μL := by
    have huVol : MemLp (Function.uncurry u) (⊤ : ℝ≥0∞)
        (volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))) := by
      simpa [EssentiallyBoundedOn] using hbounded
    have hμLle : μL ≤ volume.restrict
        (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) := by
      rw [hmeasure, Measure.volume_eq_prod]
      exact Measure.restrict_mono_set _ hclosed
    exact huVol.mono_measure hμLle
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  have hsnd : QuasiMeasurePreserving (Prod.snd : ℝ × Phase d → Phase d)
      μL volume := by
    simpa [μL, μt] using
      (Measure.quasiMeasurePreserving_snd (μ := μt) (ν := volume))
  have hκLiftStrong : AEStronglyMeasurable (fun z : ℝ × Phase d => κ z.2) μL :=
    hκTop.aestronglyMeasurable.comp_quasiMeasurePreserving hsnd
  have hκLiftBound : ∀ᵐ z ∂μL, ‖κ z.2‖ ≤ lpNorm κ (⊤ : ℝ≥0∞) volume :=
    hsnd.ae (ae_le_lpNorm_exponent_top hκTop)
  have hκuStrong : AEStronglyMeasurable
      (fun z : ℝ × Phase d => κ z.2 * u z.1 z.2) μL := by
    change AEStronglyMeasurable
      ((fun z : ℝ × Phase d => κ z.2) * Function.uncurry u) μL
    exact hκLiftStrong.mul huTop.aestronglyMeasurable
  have hκuBound : ∀ᵐ z ∂μL,
      ‖κ z.2 * u z.1 z.2‖ ≤
        lpNorm κ (⊤ : ℝ≥0∞) volume * lpNorm (Function.uncurry u) (⊤ : ℝ≥0∞) μL := by
    filter_upwards [hκLiftBound, ae_le_lpNorm_exponent_top huTop] with z hκ hu
    calc
      ‖κ z.2 * u z.1 z.2‖ = ‖κ z.2‖ * ‖u z.1 z.2‖ := norm_mul _ _
      _ ≤ lpNorm κ (⊤ : ℝ≥0∞) volume *
          lpNorm (Function.uncurry u) (⊤ : ℝ≥0∞) μL :=
        mul_le_mul hκ hu (norm_nonneg _) (le_trans (norm_nonneg _) hκ)
  have hκuTop : MemLp (fun z : ℝ × Phase d => κ z.2 * u z.1 z.2)
      (⊤ : ℝ≥0∞) μL := memLp_top_of_bound hκuStrong _ hκuBound
  letI instPdeMollifiedEndpointsSpacetimeLocallyFinite : IsLocallyFiniteMeasure μL := by
    dsimp [μL]
    infer_instance
  have hgLocalRestrict : LocallyIntegrable g μL :=
    hgTop.locallyIntegrable (by norm_num)
  have hκuLocalRestrict : LocallyIntegrable
      (fun z : ℝ × Phase d => κ z.2 * u z.1 z.2) μL :=
    hκuTop.locallyIntegrable (by norm_num)
  have hgLocal : LocallyIntegrableOn g A (volume.prod volume) := by
    have hgLocalVol : LocallyIntegrable g ((volume.prod volume).restrict A) := by
      rw [← hmeasure]
      exact hgLocalRestrict
    exact locallyIntegrableOn_of_locallyIntegrable_restrict hgLocalVol
  have hκuLocal : LocallyIntegrableOn
      (fun z : ℝ × Phase d => κ z.2 * u z.1 z.2) A (volume.prod volume) := by
    have hκuLocalVol : LocallyIntegrable
        (fun z : ℝ × Phase d => κ z.2 * u z.1 z.2)
        ((volume.prod volume).restrict A) := by
      rw [← hmeasure]
      exact hκuLocalRestrict
    exact locallyIntegrableOn_of_locallyIntegrable_restrict hκuLocalVol
  have hsLocal : LocallyIntegrableOn s A (volume.prod volume) := by
    exact hgLocal.sub hκuLocal
  have hwMem : LocallyMemLpOn (volume.prod volume) A (Function.uncurry u) := by
    intro K hK hKA
    have hKclosed : K ⊆ Icc 0 T ×ˢ (Set.univ : Set (Phase d)) :=
      hKA.trans hclosed
    have huVol : MemLp (Function.uncurry u) (⊤ : ℝ≥0∞)
        (volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))) := by
      simpa [EssentiallyBoundedOn] using hbounded
    have huKTop : MemLp (Function.uncurry u) (⊤ : ℝ≥0∞)
        ((volume.prod volume).restrict K) := by
      simpa [Measure.volume_eq_prod] using
        huVol.mono_measure (Measure.restrict_mono_set _ hKclosed)
    letI instPdeMollifiedEndpointsCompactTimePhaseFinite :
        IsFiniteMeasure ((volume.prod volume).restrict K) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact hK.measure_lt_top⟩
    exact huKTop.mono_exponent (by norm_num)
  have hinterior : phaseδInterior (Set.univ : Set (Phase d)) δ.1 = Set.univ := by
    ext x
    simp [phaseδInterior]
  have hLipAll : LocallyLipschitzOn (Set.univ : Set (Pos d)) U := by
    simpa [LocallyLipschitzOn, LocallyLipschitz] using hLip
  have hLipProj : LocallyLipschitzOn (GKEK.projQ (Set.univ : Set (Phase d))) U :=
    hLipAll.mono (Set.subset_univ _)
  have hEq : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ A →
      GKEK.OrdinaryParabolicTestPairing direction A U γ ε
          (Function.uncurry u) ψ =
        ∫ z in A, s z * ψ z ∂(volume.prod volume) := by
    intro ψ hψ hψsupport
    simpa [A, s] using
      pdeKineticEvolutionMollifiedEndpoints_ordinaryInteriorParabolicEquation
        U γ ε T hγ hε hT hLip hU0 hConf direction u f g κ hdata hweak hbounded
        ψ hψ hψsupport
  have hMollified := (kineticMollifiedEquation U γ ε hγ hε direction φ hφ δ).1
    (Ioo 0 T) isOpen_Ioo Set.univ isOpen_univ hLipProj
    (Function.uncurry u) s hwMem hsLocal hEq
  intro ψ hψ hψsupport
  apply hMollified ψ hψ
  simpa [A, hinterior] using hψsupport

set_option linter.style.haveILetI false in
/-- The mollified endpoints step in the proof of Lemma (ca:lem:pde-kinetic-evolution): Every
closed-strip representative slice is locally square integrable with respect to Lebesgue measure. -/
theorem pdeKineticEvolutionMollifiedEndpoints_sliceLocallyMemLp {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (u : ℝ → Phase d → ℝ) (hrep : WeaklyContinuousL2OnStrip U ε T u)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    LocallyMemLpOn volume (Set.univ : Set (Phase d)) (u t) := by
  intro K hK hKsub
  obtain ⟨m, hm, hρ⟩ := pdeKineticEvolutionMollifiedEndpoints_densityLowerBound
    U ε hε hLip K hK
  let c : ℝ≥0∞ := (ENNReal.ofReal m)⁻¹
  have hc : c ≠ (∞ : ℝ≥0∞) := by
    dsimp [c]
    exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hm).ne'
  have hμ := pdeKineticEvolutionMollifiedEndpoints_volumeLeGibbsOnCompact
    U ε m hm K hK hρ
  have hmem : MemLp (u t) 2 ((gibbs U ε).restrict K) :=
    (hrep.1 t ht).mono_measure Measure.restrict_le_self
  letI instPdeMollifiedEndpointsGibbsSFinite : SFinite (gibbs U ε) := by
    rw [gibbs]
    infer_instance
  exact (hmem.smul_measure hc).mono_measure hμ

set_option maxHeartbeats 400000 in -- Compact Gibbs-density transfer uses substantial measure elaboration.
set_option linter.style.haveILetI false in
private theorem pdeKineticEvolutionMollifiedEndpoints_sliceLocallyIntegrable {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (u : ℝ → Phase d → ℝ) (hrep : WeaklyContinuousL2OnStrip U ε T u)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    LocallyIntegrableOn (u t) (Set.univ : Set (Phase d)) volume := by
  rw [locallyIntegrableOn_iff isOpen_univ.isLocallyClosed]
  intro K hKsub hK
  have hρ := weightedTestsEquivalenceDensityContinuousOn U ε hε Set.univ
    (hLip.continuous.continuousOn.mono (Set.subset_univ _))
  have hρdata := weightedTestsEquivalencePhaseDensityOnCompact U ε hε Set.univ
    (hLip.continuous.continuousOn.mono (Set.subset_univ _)) K hK (Set.subset_univ _)
  let ρ : Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (gibbsDensity U ε x)
  have hρmeas : AEMeasurable ρ (volume.restrict K) := by
    simpa [ρ] using hρdata.1
  have hρfinite : ∀ᵐ x ∂(volume.restrict K), ρ x < ⊤ := by
    filter_upwards with x
    exact ENNReal.ofReal_lt_top
  have hμle : gibbs U ε ≤ volume := by
    change volume.withDensity (fun x =>
      ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤ volume
    calc
      volume.withDensity (fun x =>
          ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤
          volume.withDensity (fun _ : Phase d => (1 : ℝ≥0∞)) := by
        exact withDensity_mono (μ := (volume : Measure (Phase d)))
          (f := fun x => ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)))
          (g := fun _ => 1) (ae_of_all _ fun x => by
            apply ENNReal.ofReal_le_one.mpr
            rw [Real.exp_le_one_iff]
            have hham : 0 ≤ GKEK.ham U x := by
              rw [GKEK.ham]
              exact add_nonneg (hU0 x.q) (div_nonneg (sq_nonneg ‖x.p‖) (by norm_num))
            exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hham) hε.le)
      _ = volume := withDensity_one
  have hμKle : (gibbs U ε).restrict K ≤ volume.restrict K :=
    Measure.restrict_mono (Set.Subset.rfl) hμle
  letI instPdeMollifiedEndpointsFiniteGibbsOnCompact :
      IsFiniteMeasure ((gibbs U ε).restrict K) :=
    ⟨lt_of_le_of_lt (Measure.le_iff'.1 hμKle Set.univ) (by simpa using hK.measure_lt_top)⟩
  have huK : MemLp (u t) 2 ((gibbs U ε).restrict K) :=
    (hrep.1 t ht).mono_measure (Measure.restrict_le_self)
  have huGibbs : Integrable (u t) ((gibbs U ε).restrict K) :=
    huK.integrable (by norm_num)
  rw [hρdata.2] at huGibbs
  have huρ : Integrable (fun x => (ρ x).toReal • u t x) (volume.restrict K) :=
    (integrable_withDensity_iff_integrable_smul₀' hρmeas hρfinite).1 huGibbs
  have huρReal : Integrable (fun x => gibbsDensity U ε x * u t x)
      (volume.restrict K) := by
    apply huρ.congr
    filter_upwards with x
    simp [ρ, smul_eq_mul, ENNReal.toReal_ofReal (le_of_lt (hρ.2 x))]
  have hρcontK : ContinuousOn (gibbsDensity U ε) K :=
    hρ.1.mono (Set.subset_univ _)
  have hρinvK : ContinuousOn (fun x => (gibbsDensity U ε x)⁻¹) K :=
    hρcontK.inv₀ (fun x _ => (hρ.2 x).ne')
  have huρOn : IntegrableOn (fun x => gibbsDensity U ε x * u t x) K volume :=
    huρReal
  have huK' : IntegrableOn (fun x => u t x) K volume := by
    have hmul := huρOn.mul_continuousOn_of_subset hρinvK hK.measurableSet hK
      (Set.Subset.rfl)
    apply hmul.congr_fun
    · intro x hx
      change gibbsDensity U ε x * u t x * (gibbsDensity U ε x)⁻¹ = u t x
      calc
        gibbsDensity U ε x * u t x * (gibbsDensity U ε x)⁻¹ =
            (gibbsDensity U ε x * (gibbsDensity U ε x)⁻¹) * u t x := by ring
        _ = u t x := by
          rw [mul_inv_cancel₀ (ne_of_gt (hρ.2 x)), one_mul]
    · exact hK.measurableSet
  exact huK'

/-- The mollified endpoints step in the proof of Lemma (ca:lem:pde-kinetic-evolution): Spatial
convolution of every closed-strip representative slice is smooth. -/
theorem pdeKineticEvolutionMollifiedEndpoints_sliceSmooth {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (u : ℝ → Phase d → ℝ) (hrep : WeaklyContinuousL2OnStrip U ε T u)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ContDiff ℝ ∞ (phaseMollify φ δ (u t)) := by
  have hlocal := pdeKineticEvolutionMollifiedEndpoints_sliceLocallyIntegrable
    U ε T hε hLip hU0 u hrep t ht
  have hsmooth := phaseMollify_contDiffOn_phaseδInterior
    (Set.univ : Set (Phase d)) isOpen_univ φ hφ δ (u t) hlocal
  have hinterior : phaseδInterior (Set.univ : Set (Phase d)) δ.1 = Set.univ := by
    ext x
    simp [phaseδInterior]
  rw [← contDiffOn_univ]
  rw [← hinterior]
  exact hsmooth



/-- Partial endpoint witness for the mollified endpoints step in the proof of Lemma
(ca:lem:pde-kinetic-evolution). It has the required spacetime convolution on the open strip, is
smooth in space at every time, and agrees with the mollification of the weakly continuous
representative at every closed-strip endpoint. -/
theorem pdeKineticEvolutionMollifiedEndpoints_spatialWitness {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (u : ℝ → Phase d → ℝ) (hrep : WeaklyContinuousL2OnStrip U ε T u)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (K : Set (Phase d)) (hK : IsCompact K) :
    ∃ uδ : ℝ × Phase d → ℝ,
      (∀ᵐ z ∂(volume.restrict (Ioo 0 T ×ˢ K)),
        uδ z = spacetimePhaseMollify φ δ (Function.uncurry u) z.1 z.2) ∧
      (∀ t, ContDiff ℝ ∞ (fun x : Phase d => uδ (t, x))) ∧
      (∀ t, t ∈ Icc 0 T → ∀ x,
        uδ (t, x) = phaseMollify φ δ (u t) x) := by
  let uδ : ℝ × Phase d → ℝ := fun z =>
    if z.1 ∈ Icc 0 T then phaseMollify φ δ (u z.1) z.2 else 0
  refine ⟨uδ, ?_, ?_, ?_⟩
  · have hset : MeasurableSet (Ioo 0 T ×ˢ K) := measurableSet_Ioo.prod hK.measurableSet
    filter_upwards [ae_restrict_mem hset] with z hz
    rcases Set.mem_prod.mp hz with ⟨htOpen, _⟩
    rcases mem_Ioo.mp htOpen with ⟨h0t, htT⟩
    have ht : z.1 ∈ Icc 0 T := ⟨h0t.le, htT.le⟩
    change (if z.1 ∈ Icc 0 T then phaseMollify φ δ (u z.1) z.2 else 0) = _
    simp only [ite_eq_left ht, spacetimePhaseMollify, Function.uncurry]
  · intro t
    by_cases ht : t ∈ Icc 0 T
    · change ContDiff ℝ ∞ (fun x : Phase d =>
        if t ∈ Icc 0 T then phaseMollify φ δ (u t) x else 0)
      simpa only [ite_eq_left ht] using pdeKineticEvolutionMollifiedEndpoints_sliceSmooth
          U ε T hε hLip hU0 u hrep φ hφ δ t ht
    · change ContDiff ℝ ∞ (fun x : Phase d =>
        if t ∈ Icc 0 T then phaseMollify φ δ (u t) x else 0)
      simpa only [ite_eq_right ht] using contDiff_const
  · intro t ht x
    change (if t ∈ Icc 0 T then phaseMollify φ δ (u t) x else 0) = _
    simp only [ite_eq_left ht]

private theorem pdeKineticEvolutionMollifiedEndpoints_eLpNormSndDirac
    {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [SFinite μ] {f : E → ℝ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun z : EuclideanSpace ℝ (Fin 0) × E => f z.2) (2 : ℝ≥0∞)
      ((Measure.dirac (0 : EuclideanSpace ℝ (Fin 0))).prod μ) =
      eLpNorm f 2 μ := by
  have hg : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin 0) × E => f z.2)
      ((Measure.dirac (0 : EuclideanSpace ℝ (Fin 0))).prod μ) := by
    exact hf.comp_snd
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  congr 1
  have hprod : AEMeasurable
      (fun z : EuclideanSpace ℝ (Fin 0) × E => ‖f z.2‖ₑ ^ (2 : ℝ≥0∞).toReal)
      ((Measure.dirac (0 : EuclideanSpace ℝ (Fin 0))).prod μ) := by
    exact (hg.eNorm).pow_const _
  rw [MeasureTheory.lintegral_prod _ hprod]
  simp

private theorem pdeKineticEvolutionMollifiedEndpoints_mollifierIntegral
    {d : ℕ} (φ : GKEK.Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    ∫ x, phaseMollifier φ δ x ∂(volume : Measure (GKEK.Phase d)) = 1 := by
  let a : ℝ := δ.1⁻¹
  have ha : a ≠ 0 := by simp [a, δ.2.ne']
  have hscale := Measure.integral_comp_smul (μ := (volume : Measure (GKEK.Phase d))) φ a
  have haPos : 0 < a := by simp [a, δ.2]
  have hdim : Module.finrank ℝ (GKEK.Phase d) = 2 * d := by
    calc
      Module.finrank ℝ (GKEK.Phase d) = Module.finrank ℝ (GKEK.Pos d × GKEK.Pos d) :=
        (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).finrank_eq
      _ = Module.finrank ℝ (GKEK.Pos d) + Module.finrank ℝ (GKEK.Pos d) :=
        Module.finrank_prod
      _ = 2 * d := by simp [GKEK.Pos, two_mul]
  have hp : 0 < a ^ (2 * d) := pow_pos haPos _
  rw [show (∫ x, phaseMollifier φ δ x ∂volume) =
      a ^ (2 * d) * ∫ x, φ (a • x) ∂volume by
        simp [phaseMollifier, a, ← integral_const_mul]]
  rw [hscale, hdim, hφ.2.2.2.2]
  rw [abs_of_pos (inv_pos.mpr hp)]
  simp only [smul_eq_mul]
  simp [mul_inv_cancel₀ (pow_ne_zero _ ha)]

set_option linter.style.haveILetI false in
private theorem pdeKineticEvolutionMollifiedEndpoints_localApproxSequence {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (u : ℝ → GKEK.Phase d → ℝ)
    (hrep : WeaklyContinuousL2OnStrip U ε T u)
    (φ : GKEK.Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (t : ℝ) (ht : t ∈ Icc 0 T) (K : Set (GKEK.Phase d)) (hK : IsCompact K)
    (δseq : ℕ → {δ : ℝ // 0 < δ})
    (hδlim : Tendsto (fun n => (δseq n).1) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (fun x => phaseMollify φ (δseq n) (u t) x - u t x) 2 (volume.restrict K))
      atTop (𝓝 0) := by
  let A := EuclideanSpace ℝ (Fin 0)
  let E := GKEK.Phase d
  let η : ℕ → E → ℝ := fun n => phaseMollifier φ (δseq n)
  let r : ℕ → ℝ := fun n => (δseq n).1
  let f : A × E → ℝ := fun z => u t z.2
  let Ω : Opens (A × E) := ⟨Set.univ, isOpen_univ⟩
  let Kprod : Set (A × E) := Set.univ ×ˢ K
  have hKprod : IsCompact Kprod := by
    dsimp [Kprod]
    exact isCompact_univ.prod hK
  have hKΩ : Kprod ⊆ (Ω : Set (A × E)) := Set.subset_univ _
  have hLoc : ∀ C : Set (A × E), IsCompact C → C ⊆ (Ω : Set (A × E)) →
      MemLp f 2 (volume.restrict C) := by
    intro C hC _
    let J : Set A := Prod.fst '' C
    let S : Set E := Prod.snd '' C
    have hJ : IsCompact J := hC.image continuous_fst
    have hS : IsCompact S := hC.image continuous_snd
    have huS : MemLp (u t) 2 (volume.restrict S) := by
      exact (pdeKineticEvolutionMollifiedEndpoints_sliceLocallyMemLp
        U ε T hε hLip u hrep t ht S hS (Set.subset_univ _))
    letI instPdeKineticEvolutionMollifiedEndpointsLocalFiniteJ :
        IsFiniteMeasure (volume.restrict J) :=
      ⟨by simp [hJ.measure_lt_top]⟩
    have huProd : MemLp (fun z : A × E => u t z.2) 2
        ((volume.restrict J).prod (volume.restrict S)) := by
      exact huS.comp_snd (volume.restrict J)
    have hCsub : C ⊆ J ×ˢ S := by
      rintro z hz
      exact ⟨⟨z, hz, rfl⟩, ⟨z, hz, rfl⟩⟩
    have hμ : (volume : Measure (A × E)).restrict C ≤
        (volume.restrict J).prod (volume.restrict S) := by
      calc
        volume.restrict C ≤ volume.restrict (J ×ˢ S) :=
          Measure.restrict_mono hCsub le_rfl
        _ = (volume.restrict J).prod (volume.restrict S) := by
          calc
            volume.restrict (J ×ˢ S) = (volume.prod volume).restrict (J ×ˢ S) := by
              rw [Measure.volume_eq_prod A E]
            _ = (volume.restrict J).prod (volume.restrict S) :=
              (Measure.prod_restrict J S).symm
    exact huProd.mono_measure hμ
  have hηCont : ∀ n, ContDiff ℝ ∞ (η n) := by
    intro n
    let a : ℝ := (δseq n).1⁻¹
    have hscale : ContDiff ℝ ∞ (fun y : E => φ (a • y)) :=
      hφ.1.1.comp (by fun_prop)
    change ContDiff ℝ ∞ (a ^ (2 * d) • fun y : E => φ (a • y))
    exact ContDiff.const_smul (R := ℝ) (a ^ (2 * d)) hscale
  have hηnonneg : ∀ n z, 0 ≤ η n z := by
    intro n z
    have ha : 0 ≤ (δseq n).1⁻¹ := (inv_pos.mpr (δseq n).2).le
    dsimp [η, phaseMollifier]
    exact mul_nonneg (pow_nonneg ha _) (hφ.2.1 _)
  have hηint : ∀ n, (∫ z, η n z ∂volume) = 1 := by
    intro n
    exact pdeKineticEvolutionMollifiedEndpoints_mollifierIntegral φ hφ (δseq n)
  have hηsupport : ∀ n, tsupport (η n) ⊆ {z : E | ‖z‖ ≤ r n} := by
    intro n z hz
    have h := (phaseMollifier_isPhaseTest_and_support φ hφ (δseq n)).2.1 hz
    simpa [r, Metric.mem_closedBall, dist_eq_norm] using h
  have hrpos : ∀ n, 0 < r n := by intro n; exact (δseq n).2
  have hApprox := GKEK.Internal.Std.approximateIdentity_localConvolutionLp
    (A := A) (E := E) (F := ℝ) (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)
    Ω Kprod hKprod hKΩ f hLoc η r hηCont hηnonneg hηint hηsupport hrpos hδlim
  have hmeasure : (volume : Measure (A × E)).restrict Kprod =
      (Measure.dirac (0 : A)).prod (volume.restrict K) := by
    rw [show (volume : Measure (A × E)) = (volume : Measure A).prod volume by
        exact Measure.volume_eq_prod A E]
    change ((volume : Measure A).prod (volume : Measure E)).restrict
      (Set.univ ×ˢ K) = (Measure.dirac (0 : A)).prod (volume.restrict K)
    rw [← Measure.prod_restrict, Measure.restrict_univ,
      volume_euclideanSpace_eq_dirac (Fin 0)]
  have hconv (n : ℕ) (z : A × E) :
      (∫ y, η n y • f (z.1, z.2-y) ∂volume) =
        phaseMollify φ (δseq n) (u t) z.2 := by
    letI instPdeKineticMollifiedEndpointsPhasePseudoMetrizable :
        TopologicalSpace.PseudoMetrizableSpace E := inferInstance
    letI instPdeKineticMollifiedEndpointsPhaseInnerRegular :
        (volume : Measure E).InnerRegular :=
      Measure.instInnerRegularOfPseudoMetrizableSpaceOfSigmaCompactSpaceOfBorelSpaceOfSigmaFinite
        volume
    letI instPdeKineticMollifiedEndpointsPhaseNegInvariant :
        (volume : Measure E).IsNegInvariant :=
      Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular volume
    have hshift := integral_sub_left_eq_self
      (fun y : E => u t y * phaseMollifier φ (δseq n) (z.2-y)) volume z.2
    simpa [η, f, phaseMollify, smul_eq_mul, sub_sub_self, mul_comm] using hshift
  have hnormEq (n : ℕ) :
      eLpNorm (fun z : A × E =>
        (∫ y, η n y • f (z.1, z.2-y) ∂volume) - f z) 2
        (volume.restrict Kprod) =
      eLpNorm (fun x : E => phaseMollify φ (δseq n) (u t) x - u t x)
        2 (volume.restrict K) := by
    rw [hmeasure]
    have hfun : (fun z : A × E =>
        (∫ y, η n y • f (z.1, z.2-y) ∂volume) - f z) =ᵐ[
          (Measure.dirac (0 : A)).prod (volume.restrict K)]
        (fun z : A × E => phaseMollify φ (δseq n) (u t) z.2 - u t z.2) := by
      filter_upwards [] with z
      rw [hconv]
    rw [eLpNorm_congr_ae hfun]
    have huK : MemLp (u t) 2 (volume.restrict K) :=
      pdeKineticEvolutionMollifiedEndpoints_sliceLocallyMemLp
        U ε T hε hLip u hrep t ht K hK (Set.subset_univ _)
    have hmol : ContDiff ℝ ∞ (phaseMollify φ (δseq n) (u t)) :=
      pdeKineticEvolutionMollifiedEndpoints_sliceSmooth
        U ε T hε hLip hU0 u hrep φ hφ (δseq n) t ht
    have hF : AEStronglyMeasurable
        (fun x : E => phaseMollify φ (δseq n) (u t) x - u t x)
        (volume.restrict K) := by
      exact (hmol.continuous.stronglyMeasurable.aestronglyMeasurable.restrict).sub
        huK.aestronglyMeasurable
    exact pdeKineticEvolutionMollifiedEndpoints_eLpNormSndDirac hF
  apply hApprox.congr'
  exact Filter.Eventually.of_forall (fun n => hnormEq n)

/-- The mollified endpoints step in the proof of Lemma (ca:lem:pde-kinetic-evolution): spatial
mollification converges in local Lebesgue `L²` at every fixed closed-strip time. -/
theorem pdeKineticEvolutionMollifiedEndpoints_fixedTimeLocalL2Convergence {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (u : ℝ → GKEK.Phase d → ℝ)
    (hrep : WeaklyContinuousL2OnStrip U ε T u)
    (φ : GKEK.Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K) :
    ∀ t, t ∈ Icc 0 T → ∀ η : ℝ≥0∞, 0 < η →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δsmall : {δ : ℝ // 0 < δ}, δsmall.1 < δ₀ →
        eLpNorm (fun x => phaseMollify φ δsmall (u t) x - u t x) 2
          (volume.restrict K) < η := by
  intro t ht η hη
  let deltaOf (r : ℝ) : {δ : ℝ // 0 < δ} :=
    ⟨if 0 < r then r else 1, by split_ifs <;> positivity⟩
  let F : ℝ → ℝ≥0∞ := fun r =>
    eLpNorm (fun x => phaseMollify φ (deltaOf r) (u t) x - u t x) 2
      (volume.restrict K)
  have hF : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [Filter.tendsto_iff_seq_tendsto]
    intro r hr
    let δseq : ℕ → {δ : ℝ // 0 < δ} := fun n => deltaOf (r n)
    have hrpos : ∀ᶠ n in atTop, 0 < r n := hr.eventually self_mem_nhdsWithin
    have hr0 : Tendsto r atTop (𝓝 (0 : ℝ)) := hr.mono_right nhdsWithin_le_nhds
    have hδlim : Tendsto (fun n => (δseq n).1) atTop (𝓝 0) := by
      have heq : (fun n => (δseq n).1) =ᶠ[atTop] r := by
        filter_upwards [hrpos] with n hn
        simp [δseq, deltaOf, hn]
      exact hr0.congr' heq.symm
    have hseq := pdeKineticEvolutionMollifiedEndpoints_localApproxSequence
      U ε T hε hLip hU0 u hrep φ hφ
      t ht K hK δseq hδlim
    have heq : (fun n => F (r n)) =ᶠ[atTop]
        (fun n => eLpNorm
          (fun x => phaseMollify φ (δseq n) (u t) x - u t x) 2
          (volume.restrict K)) := by
      filter_upwards [hrpos] with n hn
      simp [F, δseq, deltaOf, hn]
    exact hseq.congr' heq.symm
  have hEventually : ∀ᶠ r in 𝓝[>] (0 : ℝ), F r < η :=
    hF.eventually (Iio_mem_nhds hη)
  obtain ⟨r, hrpos, hball⟩ := Metric.mem_nhdsWithin_iff.mp hEventually
  refine ⟨r / 2, half_pos hrpos, ?_⟩
  intro δsmall hsmall
  have hlt : δsmall.1 < r := by linarith
  have hdist : dist δsmall.1 0 < r := by
    simpa [dist_eq_norm, abs_of_pos δsmall.2] using hlt
  have hbound := hball ⟨Metric.mem_ball.mpr hdist, δsmall.2⟩
  simpa [F, deltaOf, δsmall.2] using hbound

set_option linter.style.haveILetI false in
/-- The mollified endpoints step in the proof of Lemma (ca:lem:pde-kinetic-evolution): weak
continuity against Gibbs `L²` tests implies pointwise time continuity after spatial mollification.
The kernel divided by the Gibbs density is a compactly supported `L²` test. -/
theorem pdeKineticEvolutionMollifiedEndpoints_sliceTimeContinuous {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (u : ℝ → Phase d → ℝ)
    (hrep : WeaklyContinuousL2OnStrip U ε T u)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) :
    ∀ x, ContinuousOn (fun t => phaseMollify φ δ (u t) x) (Icc 0 T) := by
  intro x
  have hρdata := weightedTestsEquivalenceDensityContinuousOn U ε hε Set.univ
    (hLip.continuous.continuousOn.mono (Set.subset_univ _))
  have hρcont : Continuous (gibbsDensity U ε) := by
    exact continuousOn_univ.mp hρdata.1
  let ρ : Phase d → ℝ := gibbsDensity U ε
  let w : Phase d → NNReal := fun y => Real.toNNReal (ρ y)
  let v : Phase d → ℝ := fun y => phaseMollifier φ δ (x-y) / ρ y
  have hKernel := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hvcont : Continuous v := by
    dsimp [v]
    have hnum : Continuous (fun y : Phase d => phaseMollifier φ δ (x-y)) :=
      hKernel.1.1.continuous.comp (continuous_const.sub continuous_id)
    exact hnum.div hρcont (fun y => ne_of_gt (hρdata.2 y))
  have hvsupport : tsupport v ⊆ Metric.closedBall x δ.1 := by
    change closure (Function.support v) ⊆ Metric.closedBall x δ.1
    apply closure_minimal ?_ (isCompact_closedBall x δ.1).isClosed
    intro y hy
    have hvne : v y ≠ 0 := by simpa [Function.mem_support] using hy
    have hkne : phaseMollifier φ δ (x-y) ≠ 0 := by
      intro hz
      apply hvne
      simp [v, hz]
    have hball := hKernel.2.1 (subset_tsupport _ hkne)
    have hnorm : ‖x-y‖ ≤ δ.1 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hball
    rw [Metric.mem_closedBall, dist_eq_norm]
    simpa [norm_sub_rev] using hnorm
  have hvcompact : HasCompactSupport v :=
    (isCompact_closedBall x δ.1).of_isClosed_subset (isClosed_tsupport v) hvsupport
  letI instPdeMollifiedEndpointsGibbsLocallyFinite :
      IsLocallyFiniteMeasure (gibbs U ε) := by
    change IsLocallyFiniteMeasure (volume.withDensity fun y => ENNReal.ofReal (ρ y))
    exact IsLocallyFiniteMeasure.withDensity_ofReal hρcont
  have hvMem : MemLp v 2 (gibbs U ε) := hvcont.memLp_of_hasCompactSupport hvcompact
  let vLp : Lp ℝ 2 (gibbs U ε) := MemLp.toLp v hvMem
  have hDensity : gibbs U ε = volume.withDensity (fun y => (w y : ℝ≥0∞)) := by
    rw [gibbs]
    congr 1
  have hwMeas : Measurable w := by
    exact measurable_real_toNNReal.comp hρcont.measurable
  have hpairEq (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫ y, vLp y * u t y ∂gibbs U ε) = phaseMollify φ δ (u t) x := by
    calc
      (∫ y, vLp y * u t y ∂gibbs U ε) = ∫ y, v y * u t y ∂gibbs U ε := by
        apply integral_congr_ae
        filter_upwards [hvMem.coeFn_toLp] with y hy
        rw [hy]
      _ = ∫ y, (w y : ℝ) * (v y * u t y) ∂volume := by
        rw [hDensity, integral_withDensity_eq_integral_smul hwMeas]
        rfl
      _ = phaseMollify φ δ (u t) x := by
        unfold phaseMollify
        apply integral_congr_ae
        filter_upwards [] with y
        have hρy : ρ y ≠ 0 := (ne_of_gt (hρdata.2 y))
        have hwval : (w y : ℝ) = ρ y :=
          Real.coe_toNNReal _ (le_of_lt (hρdata.2 y))
        rw [hwval]
        dsimp [v]
        field_simp
  have hcont := hrep.2 vLp
  exact hcont.congr (fun t ht => (hpairEq t ht).symm)

/-- The mollified endpoints step in the proof of Lemma (ca:lem:pde-kinetic-evolution): the spatial
representative is continuous in time at each fixed phase point on the closed strip, with the same
witness that agrees with spacetime convolution in the interior. -/
theorem pdeKineticEvolutionMollifiedEndpoints_spacetimeWitnessAndTimeContinuity {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (u : ℝ → Phase d → ℝ) (hrep : WeaklyContinuousL2OnStrip U ε T u)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (K : Set (Phase d)) (hK : IsCompact K) :
    ∃ uδ : ℝ × Phase d → ℝ,
      (∀ᵐ z ∂(volume.restrict (Ioo 0 T ×ˢ K)),
        uδ z = spacetimePhaseMollify φ δ (Function.uncurry u) z.1 z.2) ∧
      (∀ t, ContDiff ℝ ∞ (fun x : Phase d => uδ (t, x))) ∧
      (∀ t, t ∈ Icc 0 T → ∀ x,
        uδ (t, x) = phaseMollify φ δ (u t) x) ∧
      (∀ x, ContinuousOn (fun t => uδ (t, x)) (Icc 0 T)) := by
  obtain ⟨uδ, hae, hsmooth, hslice⟩ :=
    pdeKineticEvolutionMollifiedEndpoints_spatialWitness
      U ε T hε hLip hU0 u hrep φ hφ δ K hK
  refine ⟨uδ, hae, hsmooth, hslice, ?_⟩
  intro x
  have hcont := pdeKineticEvolutionMollifiedEndpoints_sliceTimeContinuous
    U ε T hε hLip u hrep φ hφ δ x
  exact hcont.congr (fun t ht => hslice t ht x)

/-- **The mollified endpoints step in the proof of Lemma (ca:lem:pde-kinetic-evolution)**. The
spatial mollification has one measurable representative and one spacetime derivative field that
satisfy the local parabolic equation, its pointwise time primitive, and the endpoint claims. -/
theorem pdeKineticEvolutionMollifiedEndpoints
    {d : ℕ} (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (direction : GKEK.KineticOperatorDirection)
    (u : ℝ → Phase d → ℝ) (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ) (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hweak : GKEK.KineticCauchyWeakForm direction U γ ε T f g κ u)
    (hrep : GKEK.Internal.Cauchy.WeaklyContinuousL2OnStrip U ε T u)
    (hbounded : EssentiallyBoundedOn volume (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))
      (Function.uncurry u))
    (G : ℝ × Phase d → Pos d)
    (_hGweak : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) (Function.uncurry u) G)
    (_hGmem : MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (K : Set (Phase d)) (hK : IsCompact K) :
    ∃ uδ Dδ : ℝ × Phase d → ℝ,
      (∀ᵐ z ∂(volume.restrict (Ioo 0 T ×ˢ K)),
        uδ z = spacetimePhaseMollify φ δ (Function.uncurry u) z.1 z.2) ∧
      (∀ t, ContDiff ℝ ∞ (fun x : Phase d => uδ (t,x))) ∧
      Measurable Dδ ∧
      MemLp Dδ 2 (volume.restrict (Ioo 0 T ×ˢ K)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ x,
        HasDerivAt (fun s => uδ (s,x)) (Dδ (t,x)) t) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ x,
        Dδ (t,x) =
          ∫ y, u t y * phaseLebesgueAdjointFor direction U γ ε
            (fun y0 => phaseMollifier φ δ (x-y0)) y ∂volume +
          phaseMollify φ δ (fun y : Phase d => g (t,y) - κ y * u t y) x) ∧
      (∀ ψ : ℝ × Phase d → ℝ, GKEK.IsSmoothCompactTimePhaseTest ψ →
        tsupport ψ ⊆ Ioo 0 T ×ˢ K →
        ∫ z in Ioo 0 T ×ˢ K, Dδ z * ψ z ∂(volume.prod volume) =
          ∫ z in Ioo 0 T ×ˢ K,
            (if direction = .forward then GKEK.generator U γ ε uδ z
             else GKEK.adjOp U γ ε uδ z) * ψ z ∂(volume.prod volume) +
          ∫ z in Ioo 0 T ×ˢ K,
            (phaseMollify φ δ
                (fun y : Phase d => g (z.1,y) - κ y * u z.1 y) z.2 -
              commutator (Function.uncurry u) direction γ φ δ z.1 z.2) * ψ z
              ∂(volume.prod volume) -
          (if direction = .forward then 1 else -1) *
            ∫ z in Ioo 0 T ×ˢ K,
              inner ℝ (forceCommutator U φ δ (Function.uncurry u) z.1 z.2)
                (gradP ψ z) ∂(volume.prod volume)) ∧
      (∀ t, t ∈ Icc 0 T → ∀ x,
        uδ (t,x) = phaseMollify φ δ (u t) x) ∧
      (∀ x, uδ (0,x) = phaseMollify φ δ f x) ∧
      (∀ x, ContinuousOn (fun t => uδ (t,x)) (Icc 0 T) ∧
        IntervalIntegrable (fun s => Dδ (s,x)) volume 0 T ∧
        ∀ t ∈ Icc 0 T,
          uδ (t,x) = phaseMollify φ δ f x +
            ∫ s in Icc 0 t, Dδ (s,x) ∂volume) ∧
      (∀ t, t ∈ Icc 0 T → ∀ η : ℝ≥0∞, 0 < η →
        ∃ δ₀ : ℝ, 0 < δ₀ ∧
          ∀ δsmall : {δ : ℝ // 0 < δ}, δsmall.1 < δ₀ →
            eLpNorm (fun x => phaseMollify φ δsmall (u t) x - u t x)
              2 (volume.restrict K) < η) := by
  classical
  have _hd : 1 ≤ d := hd
  have _hConf : QuadraticallyConfined U := hConf
  obtain ⟨w, hwae, hwsmooth, hwslice, hwtime⟩ :=
    pdeKineticEvolutionMollifiedEndpoints_spacetimeWitnessAndTimeContinuity
      U ε T hε hLip hU0 u hrep φ hφ δ K hK
  let uδ : ℝ × Phase d → ℝ := fun z =>
    if z.1 ∈ Icc 0 T then w z else 0
  have hstrip : MeasurableSet (Ioo 0 T ×ˢ K) :=
    measurableSet_Ioo.prod hK.isClosed.measurableSet
  have hstripSub : Ioo 0 T ×ˢ K ⊆ Ioo 0 T ×ˢ (Set.univ : Set (Phase d)) := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    exact ⟨ht, Set.mem_univ x⟩
  have huδae : ∀ᵐ z ∂(volume.restrict (Ioo 0 T ×ˢ K)),
      uδ z = spacetimePhaseMollify φ δ (Function.uncurry u) z.1 z.2 := by
    filter_upwards [hwae, ae_restrict_mem hstrip] with z hz hzset
    rcases Set.mem_prod.mp hzset with ⟨ht,_⟩
    have htcc : z.1 ∈ Icc 0 T := by
      rcases mem_Ioo.mp ht with ⟨h0t,htT⟩
      exact ⟨h0t.le,htT.le⟩
    change (if z.1 ∈ Icc 0 T then w z else 0) = _
    simpa only [ite_eq_left htcc] using hz
  have huδslice : ∀ t, ∀ x,
      uδ (t,x) = if t ∈ Icc 0 T then w (t,x) else 0 := by
    intro t x
    rfl
  have huδsmooth : ∀ t, ContDiff ℝ ∞ (fun x : Phase d => uδ (t,x)) := by
    intro t
    by_cases ht : t ∈ Icc 0 T
    · simpa only [uδ, ite_eq_left ht] using hwsmooth t
    · simpa only [uδ, ite_eq_right ht] using
        (contDiff_const : ContDiff ℝ ∞ (fun _ : Phase d => (0 : ℝ)))
  have huδclosed : ∀ t, t ∈ Icc 0 T → ∀ x,
      uδ (t,x) = phaseMollify φ δ (u t) x := by
    intro t ht x
    simpa only [uδ, ite_eq_left ht] using hwslice t ht x
  have huδtime : ∀ x, ContinuousOn (fun t => uδ (t,x)) (Icc 0 T) := by
    intro x
    exact (hwtime x).congr fun t ht => by
      simp only [uδ, ite_eq_left ht]
  have huδmeas : Measurable uδ := by
    have hcont : ∀ t, Continuous (fun x : Phase d => uδ (t,x)) := by
      intro t
      exact (huδsmooth t).continuous
    have htimeMeas : ∀ x, Measurable (fun t : ℝ => uδ (t,x)) := by
      intro x
      exact ContinuousOn.measurable_piecewise (hwtime x) continuousOn_const measurableSet_Icc
    have hswap : Measurable (Function.uncurry (fun x : Phase d => fun t : ℝ => uδ (t,x))) :=
      measurable_uncurry_of_continuous_of_measurable hcont htimeMeas
    exact hswap.comp measurable_swap
  obtain ⟨Dδ, hDmeas, hDcont, hDformula, hDinterval, hDmajor, hDmemAll⟩ :=
    mollifiedEndpointsDerivativeField U γ ε T hγ hε hT hLip direction u g κ
      hbounded hdata.2.1 hdata.2.2.1 φ hφ δ
  have hDmem := hDmemAll K hK
  have haebFormula : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ x,
      Dδ (t,x) =
        ∫ y, u t y * phaseLebesgueAdjointFor direction U γ ε
          (fun y0 => phaseMollifier φ δ (x-y0)) y ∂volume +
        phaseMollify φ δ (fun y : Phase d => g (t,y) - κ y * u t y) x := by
    filter_upwards [hDformula] with t ht
    intro x
    simpa using ht x
  obtain ⟨huδmem, hjets⟩ := mollifiedEndpointsSliceJetBounds T u hbounded φ hφ δ
    K hK uδ huδmeas (by
      intro t ht x
      exact huδclosed t ⟨(mem_Ioo.mp ht).1.le,(mem_Ioo.mp ht).2.le⟩ x)
  have hcommon := lionsAe_hasDerivAt_phaseTimePrimitive Dδ hDmeas hDcont hDmajor
  have hprimitive : ∀ x t, t ∈ Icc 0 T →
      uδ (t,x) = phaseMollify φ δ f x +
        ∫ s in Icc (0 : ℝ) t, Dδ (s,x) ∂volume := by
    intro x
    let a : ℝ → ℝ := fun t =>
      ∫ y, u t y * phaseLebesgueAdjointFor direction U γ ε
        (fun y0 => phaseMollifier φ δ (x-y0)) y ∂volume
    let b : ℝ → ℝ := fun t =>
      phaseMollify φ δ (fun y => g (t,y) - κ y * u t y) x
    have hDa : IntervalIntegrable a volume 0 T := by
      simpa [a] using (hDinterval x).2.1
    have hDb : IntervalIntegrable b volume 0 T := by
      simpa [b] using (hDinterval x).2.2
    have hDd : IntervalIntegrable (fun t => Dδ (t,x)) volume 0 T :=
      (hDinterval x).1
    have hDae : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        Dδ (t,x) = a t + b t := by
      filter_upwards [hDformula] with t ht
      simpa [a,b] using ht x
    have htest : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
        T ∉ tsupport θ →
        (∫ t in Ioo (0 : ℝ) T,
          (-(deriv θ t * phaseMollify φ δ (u t) x) - θ t * a t) ∂volume) =
          (∫ t in Ioo (0 : ℝ) T, θ t * b t ∂volume) +
            θ 0 * phaseMollify φ δ f x := by
      intro θ hθ hθcompact hθT
      simpa [a,b] using pdeKineticEvolutionMollifiedEndpoints_scalarMollifierTimeIdentity
        U γ ε T hγ hε hT hLip hU0 hConf direction u f g κ hdata hweak hbounded
        φ hφ δ θ hθ hθcompact hθT x
    have hvcont : ContinuousOn (fun t => phaseMollify φ δ (u t) x) (Icc 0 T) :=
      pdeKineticEvolutionMollifiedEndpoints_sliceTimeContinuous
        U ε T hε hLip u hrep φ hφ δ x
    have hprimConv := mollifiedEndpointsScalarPrimitive T hT
      (fun t => phaseMollify φ δ (u t) x) a b (fun t => Dδ (t,x))
      (phaseMollify φ δ f x) hvcont hDa hDb hDae htest
    intro t ht
    rw [huδclosed t ht x]
    exact hprimConv t ht
  have hinitial : ∀ x, uδ (0,x) = phaseMollify φ δ f x := by
    intro x
    rw [hprimitive x 0 (left_mem_Icc.mpr hT.le)]
    simp
  have hderiv : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ x,
      HasDerivAt (fun s => uδ (s,x)) (Dδ (t,x)) t := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hcommon] with t hderiv ht
    intro x
    have hDt := hderiv (mem_Ioo.mp ht).1 x
    have hnear : ∀ᶠ s in 𝓝 t, s ∈ Icc 0 T := by
      filter_upwards [Ioo_mem_nhds (mem_Ioo.mp ht).1 (mem_Ioo.mp ht).2] with s hs
      rcases mem_Ioo.mp hs with ⟨hs0,hsT⟩
      exact ⟨hs0.le,hsT.le⟩
    have heq : (fun s => uδ (s,x)) =ᶠ[𝓝 t]
        (fun s => phaseMollify φ δ f x +
          ∫ τ in Icc (0 : ℝ) s, Dδ (τ,x) ∂volume) := by
      filter_upwards [hnear] with s hs
      exact hprimitive x s hs
    have hconst : HasDerivAt
        (fun s => phaseMollify φ δ f x +
          ∫ τ in Icc (0 : ℝ) s, Dδ (τ,x) ∂volume) (Dδ (t,x)) t := by
      simpa using hDt.const_add (phaseMollify φ δ f x)
    exact hconst.congr_of_eventuallyEq heq
  have hprimitiveForPairing : ∀ x ∈ K,
      IntervalIntegrable (fun t => Dδ (t,x)) volume 0 T ∧
        ∀ t ∈ Icc 0 T,
          uδ (t,x) = uδ (0,x) + ∫ s in Icc (0 : ℝ) t, Dδ (s,x) ∂volume := by
    intro x hx
    refine ⟨(hDinterval x).1, ?_⟩
    intro t ht
    rw [hprimitive x t ht, hinitial x]
  have htimeContinuityBundle : ∀ x,
      ContinuousOn (fun t => uδ (t,x)) (Icc 0 T) ∧
      IntervalIntegrable (fun s => Dδ (s,x)) volume 0 T ∧
      ∀ t ∈ Icc 0 T,
        uδ (t,x) = phaseMollify φ δ f x + ∫ s in Icc (0 : ℝ) t, Dδ (s,x) ∂volume := by
    intro x
    exact ⟨huδtime x, (hDinterval x).1, hprimitive x⟩
  have hconvergence :=
    pdeKineticEvolutionMollifiedEndpoints_fixedTimeLocalL2Convergence
      U ε T hε hLip hU0 u hrep φ hφ K hK
  have hoperatorLip : LocallyLipschitzOn
      (GKEK.projQ (Set.univ : Set (Phase d))) U := by
    have hLipAll : LocallyLipschitzOn (Set.univ : Set (Pos d)) U := by
      simpa [LocallyLipschitzOn, LocallyLipschitz] using hLip
    have hproj : GKEK.projQ (Set.univ : Set (Phase d)) = Set.univ := by
      ext q
      constructor
      · intro _
        trivial
      · intro _
        exact ⟨Phase.mk q 0, by simp [GKEK.Phase.q, GKEK.Phase.mk]⟩
    rw [hproj]
    exact hLipAll
  have hPDE : ∀ ψ : ℝ × Phase d → ℝ,
      GKEK.IsSmoothCompactTimePhaseTest ψ →
      tsupport ψ ⊆ Ioo 0 T ×ˢ K →
      ∫ z in Ioo 0 T ×ˢ K, Dδ z * ψ z ∂(volume.prod volume) =
        ∫ z in Ioo 0 T ×ˢ K,
          (if direction = .forward then GKEK.generator U γ ε uδ z
           else GKEK.adjOp U γ ε uδ z) * ψ z ∂(volume.prod volume) +
        ∫ z in Ioo 0 T ×ˢ K,
          (phaseMollify φ δ
              (fun y : Phase d => g (z.1,y) - κ y * u z.1 y) z.2 -
            commutator (Function.uncurry u) direction γ φ δ z.1 z.2) * ψ z
            ∂(volume.prod volume) -
        (if direction = .forward then 1 else -1) *
          ∫ z in Ioo 0 T ×ˢ K,
            inner ℝ (forceCommutator U φ δ (Function.uncurry u) z.1 z.2)
              (gradP ψ z) ∂(volume.prod volume) := by
    intro ψ hψ hs
    let A : Set (ℝ × Phase d) := Ioo 0 T ×ˢ (Set.univ : Set (Phase d))
    let R : Set (ℝ × Phase d) := Ioo 0 T ×ˢ K
    let S : ℝ × Phase d → ℝ := GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ
    let P : ℝ × Phase d → ℝ := fun z => -GKEK.dT ψ z - S z
    let conv : ℝ × Phase d → ℝ := fun z =>
      spacetimePhaseMollify φ δ (Function.uncurry u) z.1 z.2
    let source : ℝ × Phase d → ℝ := fun z =>
      (phaseMollify φ δ (fun y : Phase d => g (z.1,y) - κ y * u z.1 y) z.2 -
        commutator (Function.uncurry u) direction γ φ δ z.1 z.2) * ψ z
    let force : ℝ × Phase d → ℝ := fun z =>
      inner ℝ (forceCommutator U φ δ (Function.uncurry u) z.1 z.2) (gradP ψ z)
    have hAmeas : MeasurableSet A := measurableSet_Ioo.prod MeasurableSet.univ
    have hRmeas : MeasurableSet R := measurableSet_Ioo.prod hK.isClosed.measurableSet
    have hRA : R ⊆ A := by
      rintro ⟨t,x⟩ ⟨ht,hx⟩
      exact ⟨ht, Set.mem_univ x⟩
    have hsA : tsupport ψ ⊆ A := by
      intro z hz
      exact ⟨(hs hz).1, Set.mem_univ _⟩
    have htestData := GKEK.Internal.Cauchy.parabolicLebesgueTestOperators_compactData
      U γ ε hγ hε direction (Set.univ : Set (Phase d)) isOpen_univ hoperatorLip
      ψ hψ (by intro z hz; exact ⟨Set.mem_univ _, Set.mem_univ _⟩)
    have hPsupport : tsupport P ⊆ tsupport ψ := by
      simpa [P,S] using htestData.2.2.2.1
    have hSsupport : tsupport S ⊆ tsupport ψ := by
      simpa [S] using htestData.2.2.1
    have hgradSupport : tsupport (gradP ψ) ⊆ tsupport ψ :=
      (GKEK.Internal.Wells.thermal_test_derivatives ψ hψ.1).2.2.1.2
    have hPzero : ∀ z, z ∉ R → P z = 0 := by
      intro z hz
      apply image_eq_zero_of_notMem_tsupport
      intro hp
      exact hz (hs (hPsupport hp))
    have hSzero : ∀ z, z ∉ R → S z = 0 := by
      intro z hz
      apply image_eq_zero_of_notMem_tsupport
      intro hS
      exact hz (hs (hSsupport hS))
    have hψzero : ∀ z, z ∉ R → ψ z = 0 := by
      intro z hz
      apply image_eq_zero_of_notMem_tsupport
      intro hψz
      exact hz (hs hψz)
    have hgradZero : ∀ z, z ∉ R → gradP ψ z = 0 := by
      intro z hz
      apply image_eq_zero_of_notMem_tsupport
      intro hg
      exact hz (hs (hgradSupport hg))
    have hconvLHS : (∫ z in A, conv z * P z ∂(volume.prod volume)) =
        ∫ z in R, uδ z * P z ∂(volume.prod volume) := by
      calc
        _ = ∫ z in R, conv z * P z ∂(volume.prod volume) := by
          apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hAmeas hRA
          intro z hz
          simp [P, hPzero z hz.2]
        _ = ∫ z in R, uδ z * P z ∂(volume.prod volume) := by
          apply integral_congr_ae
          filter_upwards [huδae] with z hz
          simpa [conv] using congrArg (fun v => v * P z) hz.symm
    have htime := mollifiedEndpointsTimePairing T hT K hK uδ Dδ huδmem hDmem
      hprimitiveForPairing ψ hψ hs
    have hspace := mollifiedEndpointsSpatialPairing U γ ε T hγ hε hLip direction
      K hK uδ huδmeas huδmem (fun t ht => (huδsmooth t).of_le (by norm_num)) hjets
      ψ hψ hs
    have hpairExpand : (∫ z in R, uδ z * P z ∂(volume.prod volume)) =
        (∫ z in R, uδ z * (-dT ψ z) ∂(volume.prod volume)) +
          ∫ z in R, uδ z * (-S z) ∂(volume.prod volume) := by
      rw [← integral_add htime.1 hspace.1]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hRmeas] with z hz
      simp [P]
      ring
    have hsourceTrim : (∫ z in A, source z ∂(volume.prod volume)) =
        ∫ z in R, source z ∂(volume.prod volume) := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hAmeas hRA
      intro z hz
      simp [source, hψzero z hz.2]
    have hforceTrim : (∫ z in A, force z ∂(volume.prod volume)) =
        ∫ z in R, force z ∂(volume.prod volume) := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hAmeas hRA
      intro z hz
      simp [force, hgradZero z hz.2]
    have hEquation := pdeKineticEvolutionMollifiedEndpoints_spacetimeConvolutionEquation
      U γ ε T hγ hε hT hLip hU0 hConf direction u f g κ hdata hweak hbounded φ hφ δ
      ψ hψ hsA
    have hEquation' :
        (∫ z in A, conv z * P z ∂(volume.prod volume)) =
          (∫ z in A, source z ∂(volume.prod volume)) -
            (if direction = .forward then 1 else -1) *
              ∫ z in A, force z ∂(volume.prod volume) := by
      simpa [A, P, S, conv, source, force, OrdinaryParabolicTestPairing,
        spacetimePhaseMollify, Function.uncurry] using hEquation
    have hLeft : (∫ z in A, conv z * P z ∂(volume.prod volume)) =
        (∫ z in R, Dδ z * ψ z ∂(volume.prod volume)) -
          ∫ z in R,
            (if direction = .forward then GKEK.generator U γ ε uδ z
             else GKEK.adjOp U γ ε uδ z) * ψ z ∂(volume.prod volume) := by
      calc
        _ = ∫ z in R, uδ z * P z ∂(volume.prod volume) := hconvLHS
        _ = (∫ z in R, uδ z * (-dT ψ z) ∂(volume.prod volume)) +
            ∫ z in R, uδ z * (-S z) ∂(volume.prod volume) := hpairExpand
        _ = _ := by
          rw [htime.2, hspace.2]
          ring
    have hEquationK := hEquation'
    rw [hsourceTrim, hforceTrim] at hEquationK
    have hEq := hLeft.symm.trans hEquationK; exact (sub_eq_iff_eq_add.mp hEq).trans (by ring)
  refine ⟨uδ, Dδ, huδae, huδsmooth, hDmeas, hDmem, hderiv,
    haebFormula, hPDE, huδclosed, hinitial, htimeContinuityBundle, hconvergence⟩

end GKEK.Internal.Cauchy

end
