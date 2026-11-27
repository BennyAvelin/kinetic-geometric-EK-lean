/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionStationaryEnergy
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionUniqueness

/-! # Stationary solutions as finite-strip Cauchy solutions -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Cauchy

private theorem stationaryAsCauchy_gaussianIntegrable {d : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : GKEK.Phase d => Real.exp (-b * ‖x‖ ^ 2)) := by
  apply Integrable.of_integral_ne_zero
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _).ne'

private theorem stationaryAsCauchy_gibbsDensityIntegrable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (_hU0 : ∀ q, 0 ≤ U q) (hConf : QuadraticallyConfined U) :
    Integrable (GKEK.gibbsDensity U ε) := by
  rcases hConf with ⟨c, C, hc, hC, hboundU⟩
  let a : ℝ := min c (1 / 2)
  have ha : 0 < a := by
    dsimp [a]
    exact lt_min hc (by norm_num)
  have hhamLower (x : GKEK.Phase d) : a * ‖x‖ ^ 2 - C ≤ GKEK.ham U x := by
    have hnorm : ‖x‖ ^ 2 = ‖x.q‖ ^ 2 + ‖x.p‖ ^ 2 := by
      simpa [GKEK.Phase.q, GKEK.Phase.p] using WithLp.prod_norm_sq_eq_of_L2 x
    rw [hnorm]
    dsimp [GKEK.ham, a]
    nlinarith [hboundU x.q,
      mul_nonneg (sub_nonneg.mpr (min_le_left c (1 / 2))) (sq_nonneg ‖x.q‖),
      mul_nonneg (sub_nonneg.mpr (min_le_right c (1 / 2))) (sq_nonneg ‖x.p‖)]
  have hgaussian :
      Integrable (fun x : GKEK.Phase d => Real.exp (-(a / ε) * ‖x‖ ^ 2)) :=
    stationaryAsCauchy_gaussianIntegrable (div_pos ha hε)
  have hmajor : Integrable (fun x : GKEK.Phase d =>
      Real.exp (C / ε) * Real.exp (-(a / ε) * ‖x‖ ^ 2)) :=
    hgaussian.const_mul (Real.exp (C / ε))
  have hdensity : AEStronglyMeasurable (GKEK.gibbsDensity U ε) := by
    have hcont : Continuous (GKEK.gibbsDensity U ε) := by
      unfold GKEK.gibbsDensity
      exact Real.continuous_exp.comp
        (show Continuous (fun x : GKEK.Phase d => -GKEK.ham U x / ε) from by
          have hU : Continuous U := hLip.continuous
          have hq : Continuous (fun x : GKEK.Phase d => x.q) :=
            WithLp.continuous_fst 2 _ _
          have hp : Continuous (fun x : GKEK.Phase d => x.p) :=
            WithLp.continuous_snd 2 _ _
          change Continuous (fun x : GKEK.Phase d => -(U x.q + ‖x.p‖ ^ 2 / 2) / ε)
          fun_prop)
    exact hcont.aestronglyMeasurable
  refine hmajor.mono' hdensity (ae_of_all _ fun x => ?_)
  change |Real.exp (-GKEK.ham U x / ε)| ≤ _
  rw [abs_of_nonneg (Real.exp_nonneg _)]
  have hquot := div_le_div_of_nonneg_right (hhamLower x) (le_of_lt hε)
  have hexp : -GKEK.ham U x / ε ≤ C / ε + (-(a / ε)) * ‖x‖ ^ 2 := by
    calc
      -GKEK.ham U x / ε = -(GKEK.ham U x / ε) := by ring
      _ ≤ -((a * ‖x‖ ^ 2 - C) / ε) := neg_le_neg hquot
      _ = C / ε + (-(a / ε)) * ‖x‖ ^ 2 := by ring
  calc
    Real.exp (-GKEK.ham U x / ε) ≤
        Real.exp (C / ε + (-(a / ε)) * ‖x‖ ^ 2) := Real.exp_le_exp.mpr hexp
    _ = Real.exp (C / ε) * Real.exp (-(a / ε) * ‖x‖ ^ 2) := by rw [Real.exp_add]

private theorem stationaryAsCauchy_gibbsLeVolume {d : ℕ} (U : GKEK.Pos d → ℝ)
    (ε : ℝ) (hε : 0 < ε) (hU0 : ∀ q, 0 ≤ U q) : GKEK.gibbs U ε ≤ volume := by
  rw [GKEK.gibbs]
  calc
    volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤
        volume.withDensity 1 := by
      apply withDensity_mono
      filter_upwards with x
      have hham : 0 ≤ GKEK.ham U x := by
        rw [GKEK.ham]
        exact add_nonneg (hU0 x.q) (by positivity)
      have hexp : Real.exp (-GKEK.ham U x / ε) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hham) hε.le
      simpa using ENNReal.ofReal_le_ofReal hexp
    _ = volume := withDensity_one

private theorem stationaryAsCauchy_locallyIntegrableOfLocalMemLp {d : ℕ} {β : Type*}
    [NormedAddCommGroup β] [NormedSpace ℝ β]
    {D : Set (GKEK.Phase d)} (hD : IsOpen D) (f : GKEK.Phase d → β)
    (hf : GKEK.LocallyMemLpOn volume D f) : LocallyIntegrableOn f D volume := by
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  let cStationaryAsCauchyLocalFiniteRestrict : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKD).integrable (by norm_num)

private theorem stationaryAsCauchy_integrableMulCompactSupport {d : ℕ}
    (f : GKEK.Phase d → ℝ) (hf : LocallyIntegrableOn f Set.univ volume)
    (a : GKEK.Phase d → ℝ) (ha : Measurable a) (K : Set (GKEK.Phase d))
    (hK : IsCompact K) (hzero : ∀ x ∉ K, a x = 0)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂(volume.restrict K), ‖a x‖ ≤ C) :
    Integrable (fun x => f x * a x) := by
  classical
  have hfK : IntegrableOn f K volume :=
    hf.integrableOn_compact_subset (by intro x hx; exact Set.mem_univ x) hK
  let fK : GKEK.Phase d → ℝ := K.indicator f
  have hfKint : Integrable fK volume := hfK.integrable_indicator hK.measurableSet
  obtain ⟨C, hC, hboundK⟩ := hbound
  have hboundAll : ∀ᵐ x ∂volume, ‖K.indicator a x‖ ≤ max C 0 := by
    filter_upwards [(ae_restrict_iff' hK.measurableSet).1 hboundK] with x hx
    by_cases hxK : x ∈ K
    · simp only [Set.indicator_of_mem hxK]
      exact (hx hxK).trans (le_max_left C 0)
    · simp [Set.indicator_of_notMem hxK]
  have hmul : Integrable (fun x => fK x * K.indicator a x) volume :=
    hfKint.mul_bdd (ha.indicator hK.measurableSet).aestronglyMeasurable hboundAll
  have heq : (fun x => fK x * K.indicator a x) = fun x => f x * a x := by
    funext x
    by_cases hx : x ∈ K
    · simp [fK, hx]
    · simp [fK, hx, hzero x hx]
  exact hmul.congr (ae_of_all volume fun x => congrFun heq x)

private theorem stationaryAsCauchy_timePartialContDiff {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (GKEK.dT ψ) := by
  let f : (ℝ × GKEK.Phase d) → ℝ → ℝ := fun z t => ψ (t, z.2)
  have hmap : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × ℝ => (zp.2, zp.1.2)) := by fun_prop
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := hψ.comp hmap
  have ht : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.1) := by fun_prop
  have hk : ContDiff ℝ ∞ (fun _ : ℝ × GKEK.Phase d => (1 : ℝ)) := contDiff_const
  have hderiv := hjoint.fderiv_apply ht hk (by simp)
  have heq : GKEK.dT ψ = fun z => fderiv ℝ (f z) z.1 (1 : ℝ) := by
    funext z
    rfl
  rw [heq]
  exact hderiv

private theorem stationaryAsCauchy_timePartialZeroOutside {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport ψ) : GKEK.dT ψ z = 0 := by
  have hnhds : (tsupport ψ)ᶜ ∈ 𝓝 z := (isClosed_tsupport ψ).isOpen_compl.mem_nhds hz
  have hline : Continuous (fun t : ℝ => (t, z.2)) := by fun_prop
  have heq : (fun t : ℝ => ψ (t, z.2)) =ᶠ[𝓝 z.1] fun _ => 0 := by
    filter_upwards [hline.continuousAt.preimage_mem_nhds hnhds] with t ht
    have hnot : (t, z.2) ∉ Function.support ψ := fun hm => ht (subset_tsupport ψ hm)
    simpa [Function.mem_support] using hnot
  have hderiv : HasDerivAt (fun t : ℝ => ψ (t, z.2)) 0 z.1 :=
    (hasDerivAt_const z.1 (0 : ℝ)).congr_of_eventuallyEq heq
  simpa [GKEK.dT] using hderiv.deriv

private theorem stationaryAsCauchy_momentumPartialContinuous {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d) :
    Continuous (fun z => GKEK.spacetimeMomentumPartial ψ i z) := by
  let F : (ℝ × GKEK.Phase d) → GKEK.Pos d → ℝ :=
    fun z p => ψ (z.1, GKEK.Phase.mk z.2.q p)
  have hp : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp z.2).2)
    exact (WithLp.contDiff_ofLp.snd.comp contDiff_snd)
  have hq : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp z.2).1)
    exact (WithLp.contDiff_ofLp.fst.comp contDiff_snd)
  have hphase : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
        (zp.1.1, GKEK.Phase.mk zp.1.2.q zp.2)) := by
    change ContDiff ℝ ∞ (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
      (zp.1.1, WithLp.toLp 2 (zp.1.2.q, zp.2)))
    have htime : ContDiff ℝ ∞
        (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => zp.1.1) := by fun_prop
    have hq' : ContDiff ℝ ∞
        (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => zp.1.2.q) := hq.comp contDiff_fst
    exact htime.prodMk (WithLp.contDiff_toLp.comp (hq'.prodMk contDiff_snd))
  have hjoint : ContDiff ℝ ∞ (Function.uncurry F) := hψ.comp hphase
  have hdir : ContDiff ℝ ∞ (fun _ : ℝ × GKEK.Phase d =>
      EuclideanSpace.single i (1 : ℝ)) := contDiff_const
  have hpart : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      fderiv ℝ (F z) z.2.p (EuclideanSpace.single i 1)) :=
    hjoint.fderiv_apply hp hdir (by simp)
  have heq : GKEK.spacetimeMomentumPartial ψ i = fun z =>
      fderiv ℝ (F z) z.2.p (EuclideanSpace.single i 1) := by
    funext z
    rfl
  rw [heq]
  exact hpart.continuous

private theorem stationaryAsCauchy_momentumPartialZeroOutside {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d)
    (hz : z ∉ tsupport ψ) : GKEK.spacetimeMomentumPartial ψ i z = 0 := by
  have hnhds : (tsupport ψ)ᶜ ∈ 𝓝 z := (isClosed_tsupport ψ).isOpen_compl.mem_nhds hz
  have hline : Continuous (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) := by
    change Continuous (fun p => (z.1, WithLp.toLp 2 (z.2.q, p)))
    exact continuous_const.prodMk
      ((WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).symm.continuous_toFun.comp
        (continuous_const.prodMk continuous_id))
  have heq : (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) =ᶠ[𝓝 z.2.p]
      fun _ => 0 := by
    filter_upwards [hline.continuousAt.preimage_mem_nhds hnhds] with p hp
    have hnot : (z.1, GKEK.Phase.mk z.2.q p) ∉ Function.support ψ :=
      fun hm => hp (subset_tsupport ψ hm)
    simpa [Function.mem_support] using hnot
  have hderiv : HasFDerivAt
      (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p))
      (0 : GKEK.Pos d →L[ℝ] ℝ) z.2.p :=
    (hasFDerivAt_const (0 : ℝ) z.2.p).congr_of_eventuallyEq heq
  simp [GKEK.spacetimeMomentumPartial, hderiv.fderiv]

private theorem stationaryAsCauchy_mul_setIntegral_eq_slices {d : ℕ} {I : Set ℝ}
    {D : Set (GKEK.Phase d)} (f : GKEK.Phase d → ℝ)
    (hf : LocallyIntegrableOn f D volume) (a : ℝ × GKEK.Phase d → ℝ)
    (ha : Measurable a) (K : Set (ℝ × GKEK.Phase d)) (hK : IsCompact K)
    (hKP : Prod.snd '' K ⊆ D) (hzeroTime : ∀ z, z.1 ∉ I → a z = 0)
    (hzero : ∀ z ∉ K, a z = 0)
    (hbound : ∃ C : ℝ, ∀ z ∈ K, ‖a z‖ ≤ C) :
    IntegrableOn (fun z => f z.2 * a z) (I ×ˢ D) (volume.prod volume) ∧
      IntegrableOn (fun t => ∫ x in D, f x * a (t, x) ∂volume) I volume ∧
      (∫ z in I ×ˢ D, f z.2 * a z ∂(volume.prod volume)) =
        ∫ t in I, (∫ x in D, f x * a (t, x) ∂volume) ∂volume ∧
      Integrable (fun z => f z.2 * a z) (volume.prod volume) := by
  classical
  let T : Set ℝ := Prod.fst '' K
  let P : Set (GKEK.Phase d) := Prod.snd '' K
  let timeCut : ℝ → ℝ := T.indicator (fun _ => (1 : ℝ))
  let phaseCut : GKEK.Phase d → ℝ := P.indicator f
  have hTcompact : IsCompact T := hK.image continuous_fst
  have hPcompact : IsCompact P := hK.image continuous_snd
  have hPD : P ⊆ D := hKP
  have hfP : IntegrableOn f P volume := hf.integrableOn_compact_subset hPD hPcompact
  have htimeCut : Integrable timeCut volume := by
    have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) T volume :=
      integrableOn_const (ne_of_lt hTcompact.measure_lt_top)
    exact hconst.integrable_indicator hTcompact.measurableSet
  have hphaseCut : Integrable phaseCut volume :=
    hfP.integrable_indicator hPcompact.measurableSet
  have hbase : Integrable (fun z : ℝ × GKEK.Phase d => timeCut z.1 * phaseCut z.2)
      (volume.prod volume) := htimeCut.mul_prod hphaseCut
  obtain ⟨C, hC⟩ := hbound
  have haBound : ∀ z, ‖a z‖ ≤ max C 0 := by
    intro z
    by_cases hz : z ∈ K
    · exact (hC z hz).trans (le_max_left C 0)
    · rw [hzero z hz]
      simp
  have hmul : Integrable
      (fun z : ℝ × GKEK.Phase d => (timeCut z.1 * phaseCut z.2) * a z)
      (volume.prod volume) :=
    hbase.mul_bdd ha.aestronglyMeasurable (ae_of_all _ haBound)
  have hKTP : K ⊆ T ×ˢ P := by
    rintro z hz
    exact ⟨⟨z, hz, rfl⟩, ⟨z, hz, rfl⟩⟩
  have hprod : Integrable (fun z : ℝ × GKEK.Phase d => f z.2 * a z)
      (volume.prod volume) := by
    apply hmul.congr
    filter_upwards with z
    by_cases hz : z ∈ T ×ˢ P
    · rcases hz with ⟨ht, hp⟩
      simp [timeCut, phaseCut, ht, hp]
    · rcases not_and_or.mp hz with ht | hp
      · have hzK : z ∉ K := fun hzK => ht ((hKTP hzK).1)
        simp [timeCut, phaseCut, ht, hzero z hzK]
      · have hzK : z ∉ K := fun hzK => hp ((hKTP hzK).2)
        simp [timeCut, phaseCut, hp, hzero z hzK]
  have hsection (t : ℝ) :
      (∫ x in D, f x * a (t, x) ∂volume) = ∫ x, f x * a (t, x) ∂volume := by
    by_cases ht : t ∈ I
    · apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hxK : (t, x) ∉ K := by
        intro hxK
        exact hx (hKP ⟨(t, x), hxK, rfl⟩)
      rw [hzero (t, x) hxK]
      simp
    · have hzSlice : ∀ x, a (t, x) = 0 := by
        intro x
        exact hzeroTime (t, x) ht
      simp [hzSlice]
  have hinner : Integrable (fun t : ℝ => ∫ x, f x * a (t, x) ∂volume) volume :=
    hprod.integral_prod_left
  have hinnerD : Integrable
      (fun t : ℝ => ∫ x in D, f x * a (t, x) ∂volume) volume := by
    apply hinner.congr
    filter_upwards with t
    exact (hsection t).symm
  have hrect :
      (∫ z in I ×ˢ D, f z.2 * a z ∂(volume.prod volume)) =
        ∫ z, f z.2 * a z ∂(volume.prod volume) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    by_cases ht : z.1 ∈ I
    · have hx : z.2 ∉ D := by
        intro hxD
        exact hz ⟨ht, hxD⟩
      have hzK : z ∉ K := by
        intro hzK
        exact hx (hKP ⟨z, hzK, rfl⟩)
      simp [hzero z hzK]
    · rw [hzeroTime z ht]
      simp
  have houter :
      (∫ t in I, (∫ x, f x * a (t, x) ∂volume) ∂volume) =
        ∫ t, (∫ x, f x * a (t, x) ∂volume) ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have hzSlice : ∀ x, a (t, x) = 0 := by
      intro x
      exact hzeroTime (t, x) ht
    simp [hzSlice]
  have houterSections :
      (∫ t in I, (∫ x, f x * a (t, x) ∂volume) ∂volume) =
        ∫ t in I, (∫ x in D, f x * a (t, x) ∂volume) ∂volume := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t => (hsection t).symm
  refine ⟨hprod.integrableOn, hinnerD.integrableOn, ?_, hprod⟩
  calc
    (∫ z in I ×ˢ D, f z.2 * a z ∂(volume.prod volume)) =
        ∫ z, f z.2 * a z ∂(volume.prod volume) := hrect
    _ = ∫ t, (∫ x, f x * a (t, x) ∂volume) ∂volume := integral_prod _ hprod
    _ = ∫ t in I, (∫ x, f x * a (t, x) ∂volume) ∂volume := houter.symm
    _ = ∫ t in I, (∫ x in D, f x * a (t, x) ∂volume) ∂volume := houterSections

private theorem stationaryAsCauchy_spaceTimeGradient {d : ℕ}
    (I : Set ℝ) (hI : IsOpen I) (w : GKEK.Phase d → ℝ)
    (G : GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn Set.univ w G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn (I ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (fun z => w z.2) (fun z => G z.2) := by
  classical
  let D : Set (ℝ × GKEK.Phase d) := I ×ˢ Set.univ
  refine ⟨hI.prod isOpen_univ, ?_, ?_, ?_, ?_⟩
  · have hprod : AEStronglyMeasurable (fun z : ℝ × GKEK.Phase d => G z.2)
        ((volume.restrict I).prod (volume.restrict (Set.univ : Set (GKEK.Phase d)))) :=
      hG.2.1.comp_snd
    have hmeasure : volume.restrict D =
        (volume.restrict I).prod (volume.restrict (Set.univ : Set (GKEK.Phase d))) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    rw [hmeasure]
    exact hprod
  · intro K hK hKD
    let Kt : Set ℝ := Prod.fst '' K
    let Kx : Set (GKEK.Phase d) := Prod.snd '' K
    have hKt : IsCompact Kt := hK.image continuous_fst
    have hKx : IsCompact Kx := hK.image continuous_snd
    have hKxD : Kx ⊆ Set.univ := by intro x hx; exact Set.mem_univ x
    let cStationaryAsCauchyGradientFiniteTime : IsFiniteMeasure (volume.restrict Kt) :=
      ⟨by simpa using hKt.measure_lt_top⟩
    have hlocal := hG.2.2.1 Kx hKx hKxD
    have hprod : MemLp (fun z : ℝ × GKEK.Phase d => w z.2) 2
        ((volume.restrict Kt).prod (volume.restrict Kx)) :=
      hlocal.comp_snd (volume.restrict Kt)
    have hKrect : K ⊆ Kt ×ˢ Kx := by
      rintro z hz
      exact ⟨⟨z, hz, rfl⟩, ⟨z, hz, rfl⟩⟩
    have hrect : (volume.restrict Kt).prod (volume.restrict Kx) =
        (volume.prod volume).restrict (Kt ×ˢ Kx) := by rw [← Measure.prod_restrict]
    have hmeasure : (volume.prod volume).restrict K ≤
        (volume.restrict Kt).prod (volume.restrict Kx) := by
      calc
        (volume.prod volume).restrict K ≤ (volume.prod volume).restrict (Kt ×ˢ Kx) :=
          MeasureTheory.Measure.restrict_mono_set (volume.prod volume) hKrect
        _ = (volume.restrict Kt).prod (volume.restrict Kx) := hrect.symm
    exact hprod.mono_measure hmeasure
  · intro K hK hKD
    let Kt : Set ℝ := Prod.fst '' K
    let Kx : Set (GKEK.Phase d) := Prod.snd '' K
    have hKt : IsCompact Kt := hK.image continuous_fst
    have hKx : IsCompact Kx := hK.image continuous_snd
    let cStationaryAsCauchyGradientFiniteTimeVector : IsFiniteMeasure (volume.restrict Kt) :=
      ⟨by simpa using hKt.measure_lt_top⟩
    have hlocal := hG.2.2.2.1 Kx hKx (by intro x hx; exact Set.mem_univ x)
    have hprod : MemLp (fun z : ℝ × GKEK.Phase d => G z.2) 2
        ((volume.restrict Kt).prod (volume.restrict Kx)) :=
      hlocal.comp_snd (volume.restrict Kt)
    have hKrect : K ⊆ Kt ×ˢ Kx := by
      rintro z hz
      exact ⟨⟨z, hz, rfl⟩, ⟨z, hz, rfl⟩⟩
    have hrect : (volume.restrict Kt).prod (volume.restrict Kx) =
        (volume.prod volume).restrict (Kt ×ˢ Kx) := by rw [← Measure.prod_restrict]
    have hmeasure : (volume.prod volume).restrict K ≤
        (volume.restrict Kt).prod (volume.restrict Kx) := by
      calc
        (volume.prod volume).restrict K ≤ (volume.prod volume).restrict (Kt ×ˢ Kx) :=
          MeasureTheory.Measure.restrict_mono_set (volume.prod volume) hKrect
        _ = (volume.restrict Kt).prod (volume.restrict Kx) := hrect.symm
    exact hprod.mono_measure hmeasure
  · intro ψ hψ hψD i
    have hpartialCont := stationaryAsCauchy_momentumPartialContinuous ψ hψ.1 i
    have hpartialSupport :
        tsupport (fun z => GKEK.spacetimeMomentumPartial ψ i z) ⊆ tsupport ψ := by
      change closure (Function.support fun z => GKEK.spacetimeMomentumPartial ψ i z) ⊆ _
      apply closure_minimal
      · intro z hz
        by_contra hnot
        have hzero := stationaryAsCauchy_momentumPartialZeroOutside ψ z i hnot
        have hne : GKEK.spacetimeMomentumPartial ψ i z ≠ 0 := by
          simpa [Function.mem_support] using hz
        exact hne hzero
      · exact isClosed_tsupport (f := ψ)
    have hpartialZero : ∀ z ∉ tsupport ψ,
        GKEK.spacetimeMomentumPartial ψ i z = 0 := by
      intro z hz
      exact stationaryAsCauchy_momentumPartialZeroOutside ψ z i hz
    have hpartialMeas := hpartialCont.measurable
    have hpartialBound : ∃ C : ℝ, ∀ z ∈ tsupport ψ,
        ‖GKEK.spacetimeMomentumPartial ψ i z‖ ≤ C :=
      hψ.2.exists_bound_of_continuousOn hpartialCont.continuousOn
    have hψMeas := hψ.1.continuous.measurable
    have hψZero : ∀ z ∉ tsupport ψ, ψ z = 0 := by
      intro z hz
      have hnot : z ∉ Function.support ψ := fun hm => hz (subset_tsupport ψ hm)
      simpa [Function.mem_support] using hnot
    have hψBound : ∃ C : ℝ, ∀ z ∈ tsupport ψ, ‖ψ z‖ ≤ C :=
      hψ.2.exists_bound_of_continuousOn hψ.1.continuous.continuousOn
    have hwLoc : LocallyIntegrableOn w Set.univ volume :=
      stationaryAsCauchy_locallyIntegrableOfLocalMemLp isOpen_univ w hG.2.2.1
    have hGLoc : LocallyIntegrableOn G Set.univ volume :=
      stationaryAsCauchy_locallyIntegrableOfLocalMemLp isOpen_univ G hG.2.2.2.1
    let coord : GKEK.Pos d →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have hGILoc : LocallyIntegrableOn (fun x : GKEK.Phase d => G x i) Set.univ volume := by
      have h := coord.locallyIntegrableOn_comp hGLoc
      change LocallyIntegrableOn (fun x : GKEK.Phase d => coord (G x)) Set.univ volume at h
      exact h
    have hleftFubini := stationaryAsCauchy_mul_setIntegral_eq_slices w hwLoc
      (fun z => GKEK.spacetimeMomentumPartial ψ i z) hpartialMeas (tsupport ψ) hψ.2
      (by intro x hx; exact Set.mem_univ x)
      (by
        intro z hzt
        apply hpartialZero
        intro hz
        exact hzt (hψD hz).1)
      hpartialZero hpartialBound
    have hrightFubini := stationaryAsCauchy_mul_setIntegral_eq_slices
      (fun x : GKEK.Phase d => G x i) hGILoc ψ hψMeas (tsupport ψ) hψ.2
      (by intro x hx; exact Set.mem_univ x)
      (by
        intro z hzt
        apply hψZero
        intro hz
        exact hzt (hψD hz).1)
      hψZero hψBound
    have hslice (t : ℝ) :
        ∫ x, w x * GKEK.spacetimeMomentumPartial ψ i (t, x) ∂volume =
          -∫ x, G x i * ψ (t, x) ∂volume := by
      let ψt : GKEK.Phase d → ℝ := fun x => ψ (t, x)
      have hψtSmooth : ContDiff ℝ ∞ ψt := hψ.1.comp (by fun_prop)
      have hψtSupport : tsupport ψt ⊆ Prod.snd '' tsupport ψ := by
        intro x hx
        have hpull : x ∈ (fun x : GKEK.Phase d => (t, x)) ⁻¹' tsupport ψ :=
          tsupport_comp_subset_preimage ψ (by fun_prop) hx
        exact ⟨(t, x), hpull, rfl⟩
      have hψtCompact : HasCompactSupport ψt := by
        change IsCompact (tsupport ψt)
        exact (hψ.2.image continuous_snd).of_isClosed_subset
          (isClosed_tsupport (f := ψt)) hψtSupport
      have hweak := hG.2.2.2.2 ψt ⟨hψtSmooth, hψtCompact⟩ (subset_univ _) i
      calc
        _ = ∫ x, w x * GKEK.phaseMomentumPartial ψt i x ∂volume := by
          apply integral_congr_ae
          exact ae_of_all _ fun x => by rfl
        _ = -∫ x, G x i * ψ (t, x) ∂volume := by simpa [ψt] using hweak
    have hspacetimeIdentity :
        (∫ z in I ×ˢ Set.univ, w z.2 * GKEK.spacetimeMomentumPartial ψ i z
            ∂(volume.prod volume)) =
          -∫ z in I ×ˢ Set.univ, G z.2 i * ψ z ∂(volume.prod volume) := by
      calc
        _ = ∫ t in I, (∫ x, w x * GKEK.spacetimeMomentumPartial ψ i (t, x)
              ∂volume) ∂volume := by simpa using hleftFubini.2.2.1
        _ = -∫ t in I, (∫ x, G x i * ψ (t, x) ∂volume) ∂volume := by
          rw [← integral_neg]
          apply integral_congr_ae
          exact ae_of_all _ hslice
        _ = -∫ z in I ×ˢ Set.univ, G z.2 i * ψ z ∂(volume.prod volume) := by
          rw [hrightFubini.2.2.1]
          simp
    simpa only [D, Measure.volume_eq_prod] using hspacetimeIdentity

private theorem stationaryAsCauchy_locallyIntegrableOfMemLpTop {d : ℕ}
    (f : GKEK.Phase d → ℝ) (hf : MemLp f ⊤ volume) :
    LocallyIntegrableOn f Set.univ volume := by
  rw [locallyIntegrableOn_iff isOpen_univ.isLocallyClosed]
  intro K hKD hK
  let cStationaryAsCauchyMemLpFiniteRestrict : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  have hmeasure : (volume.restrict K) ≤ volume := MeasureTheory.Measure.restrict_le_self
  have hKlp : MemLp f 1 (volume.restrict K) :=
    (hf.mono_measure hmeasure).mono_exponent (by norm_num)
  exact memLp_one_iff_integrable.mp hKlp

private theorem stationaryAsCauchy_phaseOrdinaryWeakSlice {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (κ w g₀ : GKEK.Phase d → ℝ)
    (hκ : EssentiallyBoundedOn volume Set.univ κ)
    (hw : EssentiallyBoundedOn volume Set.univ w)
    (hg₀ : EssentiallyBoundedOn volume Set.univ g₀)
    (hstat : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε w
      (fun x => g₀ x - κ x * w x))
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    Integrable (fun x => w x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) volume ∧
    Integrable (fun x => κ x * w x * φ x) volume ∧
    Integrable (fun x => g₀ x * φ x) volume ∧
    (∫ x, w x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x + κ x * φ x)
      ∂volume = ∫ x, g₀ x * φ x ∂volume) := by
  classical
  have hκLp : MemLp κ ⊤ volume := by simpa [EssentiallyBoundedOn] using hκ
  have hwLp : MemLp w ⊤ volume := by simpa [EssentiallyBoundedOn] using hw
  have hgLp : MemLp g₀ ⊤ volume := by simpa [EssentiallyBoundedOn] using hg₀
  have hκwLp : MemLp (fun x => κ x * w x) ⊤ volume :=
    MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) hκLp hwLp
  have hκwLoc : LocallyIntegrableOn (fun x => κ x * w x) Set.univ volume :=
    stationaryAsCauchy_locallyIntegrableOfMemLpTop _ hκwLp
  have hgLoc : LocallyIntegrableOn g₀ Set.univ volume :=
    stationaryAsCauchy_locallyIntegrableOfMemLpTop _ hgLp
  have hLipQ : LocallyLipschitzOn (GKEK.Phase.q '' (Set.univ : Set (GKEK.Phase d))) U := by
    simpa [GKEK.projQ] using hLip.locallyLipschitzOn
  let O : GKEK.Phase d → ℝ := fun x =>
    -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x
  obtain ⟨_hGmeas, hOmeas, _hGsupport, hOsupport, hObound⟩ :=
    GKEK.Internal.Cauchy.weightedTestsEquivalencePhaseOperatorData U γ ε hγ hε
      Set.univ isOpen_univ hLipQ .forward φ hφ (subset_univ _)
  have hOzero : ∀ x ∉ tsupport φ, O x = 0 := by
    intro x hx
    have hxO : x ∉ tsupport O := fun hm => hx (hOsupport hm)
    have hxnot : x ∉ Function.support O := fun hm => hxO (subset_tsupport O hm)
    simpa [O, Function.mem_support] using hxnot
  obtain ⟨COp, hCOp, hOaebound⟩ := hObound
  have hOaebound' : ∀ᵐ x ∂(volume.restrict (tsupport φ)), ‖O x‖ ≤ COp := by
    filter_upwards [hOaebound] with x hx
    exact hx.2
  have hOint : Integrable (fun x => w x * O x) volume := by
    apply stationaryAsCauchy_integrableMulCompactSupport w hstat.2.1 O hOmeas
      (tsupport φ) hφ.2 hOzero
    exact ⟨COp, hCOp, hOaebound'⟩
  have hφbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂(volume.restrict (tsupport φ)),
      ‖φ x‖ ≤ C := by
    obtain ⟨C, hC⟩ := hφ.2.exists_bound_of_continuousOn hφ.1.continuous.continuousOn
    refine ⟨|C|, abs_nonneg C, ?_⟩
    filter_upwards [ae_restrict_mem hφ.2.measurableSet] with x hx
    exact (hC x hx).trans (le_abs_self C)
  have hφzero : ∀ x ∉ tsupport φ, φ x = 0 := by
    intro x hx
    have hxnot : x ∉ Function.support φ := fun hm => hx (subset_tsupport φ hm)
    simpa [Function.mem_support] using hxnot
  have hκφint : Integrable (fun x => κ x * w x * φ x) volume := by
    apply stationaryAsCauchy_integrableMulCompactSupport (fun x => κ x * w x) hκwLoc φ
      hφ.1.continuous.measurable (tsupport φ) hφ.2 hφzero
    exact hφbound
  have hgφint : Integrable (fun x => g₀ x * φ x) volume := by
    apply stationaryAsCauchy_integrableMulCompactSupport g₀ hgLoc φ
      hφ.1.continuous.measurable (tsupport φ) hφ.2 hφzero
    exact hφbound
  have hstat' := hstat.2.2.2 φ hφ (subset_univ _)
  have hstat'' : ∫ x, w x * O x ∂volume =
      ∫ x, (g₀ x - κ x * w x) * φ x ∂volume := by
    simpa [O] using hstat'
  have hadd := integral_add hOint hκφint
  have hRφint : Integrable (fun x => (g₀ x - κ x * w x) * φ x) volume := by
    apply (hgφint.sub hκφint).congr
    filter_upwards with x
    change g₀ x * φ x - κ x * w x * φ x = (g₀ x - κ x * w x) * φ x
    ring
  have hRφeq : (∫ x, (g₀ x - κ x * w x) * φ x ∂volume) =
      ∫ x, g₀ x * φ x - κ x * w x * φ x ∂volume := by
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change (g₀ x - κ x * w x) * φ x = g₀ x * φ x - κ x * w x * φ x
      ring
  have hresult :
      ∫ x, w x * (O x + κ x * φ x) ∂volume = ∫ x, g₀ x * φ x ∂volume := by
    calc
      ∫ x, w x * (O x + κ x * φ x) ∂volume =
          ∫ x, w x * O x + κ x * w x * φ x ∂volume := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by ring
      _ = (∫ x, w x * O x ∂volume) + ∫ x, κ x * w x * φ x ∂volume := hadd
      _ = ∫ x, g₀ x * φ x ∂volume := by
        rw [hstat'', hRφeq, integral_sub hgφint hκφint]
        ring
  exact ⟨hOint, hκφint, hgφint, by simpa [O] using hresult⟩

private theorem stationaryAsCauchy_ordinaryWeakForm {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (κ w g₀ : GKEK.Phase d → ℝ)
    (hκ : EssentiallyBoundedOn volume Set.univ κ)
    (hw : EssentiallyBoundedOn volume Set.univ w)
    (hg₀ : EssentiallyBoundedOn volume Set.univ g₀)
    (hstat : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε w
      (fun x => g₀ x - κ x * w x)) :
    GKEK.OrdinaryKineticCauchyWeakForm .forward U γ ε T w (fun z => g₀ z.2) κ
      (fun _ x => w x) := by
  classical
  intro ψ hψ
  let I : Set ℝ := Ioo 0 T
  let P : Set (GKEK.Phase d) := Prod.snd '' tsupport ψ
  let K : Set (ℝ × GKEK.Phase d) := Icc 0 T ×ˢ P
  have hP : IsCompact P := hψ.1.2.image continuous_snd
  have hK : IsCompact K := isCompact_Icc.prod hP
  have hKP : Prod.snd '' K ⊆ (Set.univ : Set (GKEK.Phase d)) := by
    intro x hx
    exact Set.mem_univ x
  have hdtCont : ContDiff ℝ ∞ (GKEK.dT ψ) :=
    stationaryAsCauchy_timePartialContDiff ψ hψ.1.1
  have hψMeas : Measurable ψ := hψ.1.1.continuous.measurable
  have hdtMeas : Measurable (GKEK.dT ψ) := hdtCont.continuous.measurable
  let aTime : ℝ × GKEK.Phase d → ℝ :=
    (I ×ˢ Set.univ).indicator (fun z => -GKEK.dT ψ z)
  let aSource : ℝ × GKEK.Phase d → ℝ :=
    (I ×ˢ Set.univ).indicator ψ
  have haTime : Measurable aTime :=
    hdtMeas.neg.indicator (measurableSet_Ioo.prod MeasurableSet.univ)
  have haSource : Measurable aSource :=
    hψMeas.indicator (measurableSet_Ioo.prod MeasurableSet.univ)
  have hdtZero : ∀ z ∉ tsupport ψ, GKEK.dT ψ z = 0 :=
    fun z hz => stationaryAsCauchy_timePartialZeroOutside ψ z hz
  have hψZero : ∀ z ∉ tsupport ψ, ψ z = 0 := by
    intro z hz
    have hnot : z ∉ Function.support ψ := fun hm => hz (subset_tsupport ψ hm)
    simpa [Function.mem_support] using hnot
  have htimeZero (z : ℝ × GKEK.Phase d) (ht : z.1 ∉ I) : aTime z = 0 := by
    simp [aTime, ht]
  have hsourceZero (z : ℝ × GKEK.Phase d) (ht : z.1 ∉ I) : aSource z = 0 := by
    simp [aSource, ht]
  have htimeKzero (z : ℝ × GKEK.Phase d) (hz : z ∉ K) : aTime z = 0 := by
    by_cases ht : z.1 ∈ I
    · have htcc : z.1 ∈ Icc 0 T := by
        rcases ht with ⟨ht0, htT⟩
        exact ⟨le_of_lt ht0, le_of_lt htT⟩
      have hxP : z.2 ∉ P := by
        intro hx
        exact hz ⟨htcc, hx⟩
      have hzsupport : z ∉ tsupport ψ := by
        intro hzψ
        exact hxP ⟨z, hzψ, rfl⟩
      simp [aTime, ht, hdtZero z hzsupport]
    · simp [aTime, ht]
  have hsourceKzero (z : ℝ × GKEK.Phase d) (hz : z ∉ K) : aSource z = 0 := by
    by_cases ht : z.1 ∈ I
    · have htcc : z.1 ∈ Icc 0 T := by
        rcases ht with ⟨ht0, htT⟩
        exact ⟨le_of_lt ht0, le_of_lt htT⟩
      have hxP : z.2 ∉ P := by
        intro hx
        exact hz ⟨htcc, hx⟩
      have hzsupport : z ∉ tsupport ψ := by
        intro hzψ
        exact hxP ⟨z, hzψ, rfl⟩
      simp [aSource, ht, hψZero z hzsupport]
    · simp [aSource, ht]
  have htimeBound : ∃ C : ℝ, ∀ z ∈ K, ‖aTime z‖ ≤ C := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hdtCont.continuous.continuousOn
    refine ⟨max C 0, ?_⟩
    intro z hz
    by_cases ht : z.1 ∈ I
    · simpa [aTime, ht, norm_neg] using (hC z hz).trans (le_max_left C 0)
    · simp [aTime, ht]
  have hsourceBound : ∃ C : ℝ, ∀ z ∈ K, ‖aSource z‖ ≤ C := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hψ.1.1.continuous.continuousOn
    refine ⟨max C 0, ?_⟩
    intro z hz
    by_cases ht : z.1 ∈ I
    · simpa [aSource, ht] using (hC z hz).trans (le_max_left C 0)
    · simp [aSource, ht]
  have htimeFub := stationaryAsCauchy_mul_setIntegral_eq_slices w hstat.2.1
    aTime haTime K hK hKP htimeZero htimeKzero htimeBound
  have hsourceLoc : LocallyIntegrableOn g₀ Set.univ volume :=
    stationaryAsCauchy_locallyIntegrableOfMemLpTop g₀ (by
      simpa [EssentiallyBoundedOn] using hg₀)
  have hsourceFub := stationaryAsCauchy_mul_setIntegral_eq_slices g₀ hsourceLoc
    aSource haSource K hK hKP hsourceZero hsourceKzero hsourceBound
  have htimeSlice (t : ℝ) (ht : t ∈ I) :
      (∫ x, w x * aTime (t, x) ∂volume) =
        ∫ x, w x * -GKEK.dT ψ (t, x) ∂volume := by
    apply integral_congr_ae
    filter_upwards with x
    simp [aTime, ht]
  have hsourceSlice (t : ℝ) (ht : t ∈ I) :
      (∫ x, g₀ x * aSource (t, x) ∂volume) =
        ∫ x, g₀ x * ψ (t, x) ∂volume := by
    apply integral_congr_ae
    filter_upwards with x
    simp [aSource, ht]
  have htimeOuter : IntegrableOn
      (fun t => ∫ x, w x * -GKEK.dT ψ (t, x) ∂volume) I volume := by
    apply htimeFub.2.1.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa using htimeSlice t ht
  have hsourceOuter : IntegrableOn
      (fun t => ∫ x, g₀ x * ψ (t, x) ∂volume) I volume := by
    apply hsourceFub.2.1.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa using hsourceSlice t ht
  have hphaseAt (t : ℝ) :
      ∫ x, w x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε
          (fun x => ψ (t, x)) x + κ x * ψ (t, x)) ∂volume =
        ∫ x, g₀ x * ψ (t, x) ∂volume := by
    let ψt : GKEK.Phase d → ℝ := fun x => ψ (t, x)
    have hψtSmooth : ContDiff ℝ ∞ ψt := hψ.1.1.comp (by fun_prop)
    have hψtSupport : tsupport ψt ⊆ Prod.snd '' tsupport ψ := by
      intro x hx
      have hpull : x ∈ (fun x : GKEK.Phase d => (t, x)) ⁻¹' tsupport ψ :=
        tsupport_comp_subset_preimage ψ (by fun_prop) hx
      exact ⟨(t, x), hpull, rfl⟩
    have hψtCompact : HasCompactSupport ψt := by
      change IsCompact (tsupport ψt)
      exact hψ.1.2.image continuous_snd |>.of_isClosed_subset
        (isClosed_tsupport (f := ψt)) hψtSupport
    have hslice := stationaryAsCauchy_phaseOrdinaryWeakSlice U γ ε hγ hε hLip κ w g₀
      hκ hw hg₀ hstat ψt ⟨hψtSmooth, hψtCompact⟩
    simpa [ψt] using hslice.2.2.2
  have htraceSlice (x : GKEK.Phase d) :
      (∫ t in I, w x * aTime (t, x) ∂volume) = w x * ψ (0, x) := by
    let V : ℝ → ℝ := fun t => ψ (t, x)
    have hV : ContDiff ℝ ∞ V := hψ.1.1.comp (by fun_prop)
    have hfund : ∫ t in (0 : ℝ)..T, deriv V t ∂volume = V T - V 0 :=
      intervalIntegral.integral_deriv_eq_sub
        (fun t _ => hV.differentiable (by norm_num) t)
        ((hV.continuous_deriv (by norm_num)).intervalIntegrable 0 T)
    have hTnot : (T, x) ∉ tsupport ψ := by
      intro hmem
      exact (Set.disjoint_left.mp hψ.2 hmem) (by simp)
    have hTval : ψ (T, x) = 0 := by
      have hnot : (T, x) ∉ Function.support ψ := fun hm => hTnot (subset_tsupport ψ hm)
      exact not_ne_iff.mp (by simpa [Function.mem_support] using hnot)
    have hfund' : ∫ t in I, GKEK.dT ψ (t, x) ∂volume = -ψ (0, x) := by
      rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at hfund
      calc
        _ = V T - V 0 := by simpa [V, GKEK.dT] using hfund
        _ = -ψ (0, x) := by simp [V, hTval]
    have htimeA : (fun t => aTime (t, x)) =ᵐ[volume.restrict I]
        fun t => -GKEK.dT ψ (t, x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      simp [aTime, ht]
    calc
      (∫ t in I, w x * aTime (t, x) ∂volume) =
          ∫ t in I, (-w x) * GKEK.dT ψ (t, x) ∂volume := by
        apply integral_congr_ae
        filter_upwards [htimeA] with t ht
        simp [ht]
      _ = (-w x) * ∫ t in I, GKEK.dT ψ (t, x) ∂volume := integral_const_mul _ _
      _ = w x * ψ (0, x) := by rw [hfund']; ring
  have htimeToTrace :
      (∫ t in I, ∫ x, w x * -GKEK.dT ψ (t, x) ∂volume ∂volume) =
        ∫ x, w x * ψ (0, x) ∂volume := by
    calc
      _ = ∫ t in I, ∫ x, w x * aTime (t, x) ∂volume ∂volume := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        simpa using (htimeSlice t ht).symm
      _ = ∫ z in I ×ˢ Set.univ, w z.2 * aTime z ∂(volume.prod volume) :=
        (by simpa using htimeFub.2.2.1.symm)
      _ = ∫ x, ∫ t in I, w x * aTime (t, x) ∂volume ∂volume := by
        have hprodEq : ((volume : Measure ℝ).restrict I).prod
            (volume : Measure (GKEK.Phase d)) =
            ((volume : Measure ℝ).prod (volume : Measure (GKEK.Phase d))).restrict
              (I ×ˢ Set.univ) := by
          rw [← Measure.prod_restrict]
          simp
        have htimeProduct : Integrable (fun z : ℝ × GKEK.Phase d => w z.2 * aTime z)
            ((volume.restrict I).prod volume) := by
          rw [hprodEq]
          exact htimeFub.1
        change (∫ z, w z.2 * aTime z ∂
          ((volume.prod volume).restrict (I ×ˢ Set.univ))) = _
        rw [← hprodEq]
        exact integral_prod_symm _ htimeProduct
      _ = ∫ x, w x * ψ (0, x) ∂volume := by
        apply integral_congr_ae
        exact ae_of_all _ htraceSlice
  have hpoint (t : ℝ) :
      (∫ x, w x * (-GKEK.dT ψ (t, x)
          - GKEK.spacetimeLebesgueAdjointFor .forward U γ ε ψ (t, x)
          + κ x * ψ (t, x)) ∂volume) =
        (∫ x, w x * -GKEK.dT ψ (t, x) ∂volume) +
          ∫ x, g₀ x * ψ (t, x) ∂volume := by
    let ψt : GKEK.Phase d → ℝ := fun x => ψ (t, x)
    have hψtSmooth : ContDiff ℝ ∞ ψt := hψ.1.1.comp (by fun_prop)
    have hψtSupport : tsupport ψt ⊆ Prod.snd '' tsupport ψ := by
      intro x hx
      have hpull : x ∈ (fun x : GKEK.Phase d => (t, x)) ⁻¹' tsupport ψ :=
        tsupport_comp_subset_preimage ψ (by fun_prop) hx
      exact ⟨(t, x), hpull, rfl⟩
    have hψtCompact : HasCompactSupport ψt := by
      change IsCompact (tsupport ψt)
      exact hψ.1.2.image continuous_snd |>.of_isClosed_subset
        (isClosed_tsupport (f := ψt)) hψtSupport
    have hslice := stationaryAsCauchy_phaseOrdinaryWeakSlice U γ ε hγ hε hLip κ w g₀
      hκ hw hg₀ hstat ψt ⟨hψtSmooth, hψtCompact⟩
    have hdtInt : Integrable (fun x => w x * -GKEK.dT ψ (t, x)) volume := by
      let Kx : Set (GKEK.Phase d) := Prod.snd '' tsupport ψ
      have hKx : IsCompact Kx := hP
      have hdtZeroX : ∀ x ∉ Kx, GKEK.dT ψ (t, x) = 0 := by
        intro x hx
        apply hdtZero
        intro hz
        exact hx ⟨(t, x), hz, rfl⟩
      have hdtBound : ∃ C : ℝ, 0 ≤ C ∧
          ∀ᵐ x ∂(volume.restrict Kx), ‖GKEK.dT ψ (t, x)‖ ≤ C := by
        have htimeMap : Continuous (fun x : GKEK.Phase d => (t, x)) :=
          continuous_const.prodMk continuous_id
        obtain ⟨C, hC⟩ := hKx.exists_bound_of_continuousOn
          (hdtCont.continuous.comp htimeMap).continuousOn
        refine ⟨|C|, abs_nonneg C, ?_⟩
        filter_upwards [ae_restrict_mem hKx.measurableSet] with x hx
        exact (hC x hx).trans (le_abs_self C)
      have hzero : ∀ x ∉ Kx, -GKEK.dT ψ (t, x) = 0 := by
        intro x hx
        rw [hdtZeroX x hx]
        simp
      apply stationaryAsCauchy_integrableMulCompactSupport w hstat.2.1
        (fun x => -GKEK.dT ψ (t, x)) (by
          have htimeMap : Continuous (fun x : GKEK.Phase d => (t, x)) :=
            continuous_const.prodMk continuous_id
          exact (hdtCont.continuous.comp htimeMap).measurable.neg)
        Kx hKx hzero
      obtain ⟨C, hC, hCa⟩ := hdtBound
      exact ⟨C, hC, by
        filter_upwards [hCa] with x hx
        simpa using hx⟩
    have hoperatorSlice (x : GKEK.Phase d) :
        GKEK.spacetimeLebesgueAdjointFor .forward U γ ε ψ (t, x) =
          GKEK.phaseLebesgueAdjointFor .forward U γ ε ψt x := by
      rfl
    have hspatialInt : Integrable
        (fun x => w x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε ψt x + κ x * ψt x))
        volume := by
      apply (hslice.1.add hslice.2.1).congr
      filter_upwards with x
      simp [ψt]
      ring
    have hsumInt : Integrable
        (fun x => w x * -GKEK.dT ψ (t, x) +
          w x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε ψt x + κ x * ψt x)) volume :=
      hdtInt.add hspatialInt
    calc
      _ = ∫ x, w x * -GKEK.dT ψ (t, x) +
            w x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε ψt x + κ x * ψt x)
            ∂volume := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by simp [hoperatorSlice, ψt]; ring
      _ = (∫ x, w x * -GKEK.dT ψ (t, x) ∂volume) +
            ∫ x, w x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε ψt x +
              κ x * ψt x) ∂volume := integral_add hdtInt hspatialInt
      _ = (∫ x, w x * -GKEK.dT ψ (t, x) ∂volume) +
            ∫ x, g₀ x * ψ (t, x) ∂volume := by rw [hphaseAt]
  calc
    _ = ∫ t in I,
          ((∫ x, w x * -GKEK.dT ψ (t, x) ∂volume) +
            ∫ x, g₀ x * ψ (t, x) ∂volume) ∂volume := by
      apply integral_congr_ae
      exact ae_of_all _ hpoint
    _ = (∫ t in I, ∫ x, w x * -GKEK.dT ψ (t, x) ∂volume ∂volume) +
          ∫ t in I, ∫ x, g₀ x * ψ (t, x) ∂volume ∂volume :=
        integral_add htimeOuter hsourceOuter
    _ = (∫ x, w x * ψ (0, x) ∂volume) +
          ∫ t in I, ∫ x, g₀ x * ψ (t, x) ∂volume ∂volume := by rw [htimeToTrace]
    _ = _ := by ring

private theorem stationaryAsCauchy_locallyIntegrableOfMemLpTopMeasure {d : ℕ}
    {μ : Measure (GKEK.Phase d)} [IsFiniteMeasure μ]
    (f : GKEK.Phase d → ℝ) (hf : MemLp f ⊤ μ) :
    LocallyIntegrableOn f Set.univ μ := by
  rw [locallyIntegrableOn_iff isOpen_univ.isLocallyClosed]
  intro K hKD hK
  have hint : Integrable f μ := memLp_one_iff_integrable.mp (hf.mono_exponent (by norm_num))
  exact (hint.mono_measure MeasureTheory.Measure.restrict_le_self)

private theorem stationaryAsCauchy_locallyIntegrableLiftOnStrip {d : ℕ}
    {μ : Measure (GKEK.Phase d)} [IsFiniteMeasure μ]
    (T : ℝ) (f : GKEK.Phase d → ℝ) (hf : MemLp f ⊤ μ) :
    LocallyIntegrableOn (fun z : ℝ × GKEK.Phase d => f z.2)
      (Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) (volume.prod μ) := by
  rw [locallyIntegrableOn_iff (isClosed_Icc.prod isClosed_univ).isLocallyClosed]
  intro K hKD hK
  let Kt : Set ℝ := Prod.fst '' K
  have hKt : IsCompact Kt := hK.image continuous_fst
  let cStationaryAsCauchyLiftFiniteTime : IsFiniteMeasure (volume.restrict Kt) :=
    ⟨by simpa using hKt.measure_lt_top⟩
  have hprod : MemLp (fun z : ℝ × GKEK.Phase d => f z.2) ⊤
      ((volume.restrict Kt).prod μ) := hf.comp_snd (volume.restrict Kt)
  let cStationaryAsCauchyLiftFiniteProduct :
      IsFiniteMeasure ((volume.restrict Kt).prod μ) := inferInstance
  have hprod1 : MemLp (fun z : ℝ × GKEK.Phase d => f z.2) 1
      ((volume.restrict Kt).prod μ) := hprod.mono_exponent (by norm_num)
  have hprodInt : Integrable (fun z : ℝ × GKEK.Phase d => f z.2)
      ((volume.restrict Kt).prod μ) := memLp_one_iff_integrable.mp hprod1
  have hKrect : K ⊆ Kt ×ˢ Set.univ := by
    rintro z hz
    exact ⟨⟨z, hz, rfl⟩, Set.mem_univ _⟩
  have hrect : (volume.restrict Kt).prod μ =
      (volume.prod μ).restrict (Kt ×ˢ Set.univ) := by
    rw [← Measure.prod_restrict]
    simp
  have hmeasure : (volume.prod μ).restrict K ≤ (volume.restrict Kt).prod μ := by
    calc
      (volume.prod μ).restrict K ≤ (volume.prod μ).restrict (Kt ×ˢ Set.univ) :=
        MeasureTheory.Measure.restrict_mono_set (volume.prod μ) hKrect
      _ = (volume.restrict Kt).prod μ := hrect.symm
  exact hprodInt.mono_measure hmeasure

/-- The stationary as cauchy step in the proof of Lemma (ca:lem:pde-kinetic-evolution): every
bounded stationary solution with bounded absorption and source is the constant-in-time finite-strip
Cauchy solution. -/
theorem pdeKineticEvolutionStationaryAsCauchy {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (κ w g₀ : GKEK.Phase d → ℝ)
    (hκ : EssentiallyBoundedOn volume Set.univ κ)
    (hκnonneg : ∀ᵐ x ∂volume, 0 ≤ κ x)
    (hw : EssentiallyBoundedOn volume Set.univ w)
    (hg : EssentiallyBoundedOn volume Set.univ g₀)
    (hstat : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε w
      (fun x => g₀ x - κ x * w x)) :
    GKEK.IsKineticCauchySolution .forward U γ ε T w (fun z => g₀ z.2) κ
      (fun _ x => w x) := by
  classical
  let μ : Measure (GKEK.Phase d) := GKEK.gibbs U ε
  have hmass : GKEK.gibbsTotalMass U ε < ⊤ := by
    rw [show GKEK.gibbsTotalMass U ε =
        ∫⁻ x : GKEK.Phase d, ENNReal.ofReal (GKEK.gibbsDensity U ε x) by
          simp [GKEK.gibbsTotalMass, GKEK.gibbs, GKEK.gibbsDensity]]
    exact (stationaryAsCauchy_gibbsDensityIntegrable U ε hε hLip hU0 hConf).lintegral_lt_top
  have hμfinite : μ Set.univ < ⊤ := by simpa [μ, GKEK.gibbsTotalMass] using hmass
  let cStationaryAsCauchyGibbsFinite : IsFiniteMeasure μ := ⟨hμfinite⟩
  have hGibbsLe : μ ≤ volume := by
    simpa [μ] using stationaryAsCauchy_gibbsLeVolume U ε hε hU0
  have hκVol : MemLp κ ⊤ volume := by simpa [EssentiallyBoundedOn] using hκ
  have hwVol : MemLp w ⊤ volume := by simpa [EssentiallyBoundedOn] using hw
  have hg₀Vol : MemLp g₀ ⊤ volume := by simpa [EssentiallyBoundedOn] using hg
  have hκwVol : MemLp (fun x => κ x * w x) ⊤ volume :=
    MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) hκVol hwVol
  have hrVol : MemLp (fun x => g₀ x - κ x * w x) ⊤ volume := hg₀Vol.sub hκwVol
  have hrBound : EssentiallyBoundedOn volume Set.univ (fun x => g₀ x - κ x * w x) := by
    simpa [EssentiallyBoundedOn] using hrVol
  obtain ⟨G, hG, hGμ₂, _hEnergy⟩ :=
    GKEK.Internal.Cauchy.pdeKineticEvolutionStationaryEnergy hd U γ ε hγ hε hLip hU0
      hConf w (fun x => g₀ x - κ x * w x) hstat ⟨hw, hrBound⟩
  have hκμ : MemLp κ ⊤ μ := hκVol.mono_measure hGibbsLe
  have hwμ : MemLp w ⊤ μ := hwVol.mono_measure hGibbsLe
  have hg₀μ : MemLp g₀ ⊤ μ := hg₀Vol.mono_measure hGibbsLe
  have hκwμ : MemLp (fun x => κ x * w x) ⊤ μ :=
    MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) hκμ hwμ
  have hwμ₂ : MemLp w 2 μ := hwμ.mono_exponent (by norm_num)
  let cStationaryAsCauchyOpenStripFinite :
      IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by
        calc
          (volume.restrict (Ioo 0 T)) Set.univ = volume (Ioo 0 T) := by simp
          _ ≤ volume (Icc 0 T) := measure_mono Ioo_subset_Icc_self
          _ < ⊤ := isCompact_Icc.measure_lt_top⟩
  let cStationaryAsCauchyClosedStripFinite :
      IsFiniteMeasure (volume.restrict (Icc 0 T)) :=
    ⟨by
      simp only [Measure.restrict_apply_univ]
      exact isCompact_Icc.measure_lt_top⟩
  have hwOpenStrip : MemLp (fun z : ℝ × GKEK.Phase d => g₀ z.2) ⊤
      ((volume.restrict (Ioo 0 T)).prod volume) := hg₀Vol.comp_snd (volume.restrict (Ioo 0 T))
  have hOpenStripMeasure : volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) =
      (volume.restrict (Ioo 0 T)).prod (volume.restrict (Set.univ : Set (GKEK.Phase d))) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hg₀BoundStrip : EssentiallyBoundedOn volume
      (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) (fun z => g₀ z.2) := by
    change MemLp (fun z : ℝ × GKEK.Phase d => g₀ z.2) ⊤
      (volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))))
    rw [hOpenStripMeasure]
    simpa using hwOpenStrip
  have hdata : GKEK.IsBoundedKineticCauchyData T w (fun z => g₀ z.2) κ :=
    ⟨hw, hg₀BoundStrip, hκ, hκnonneg⟩
  have hwClosedStrip : MemLp (fun z : ℝ × GKEK.Phase d => w z.2) ⊤
      ((volume.restrict (Icc 0 T)).prod volume) := hwVol.comp_snd (volume.restrict (Icc 0 T))
  have hClosedStripMeasure : volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) =
      (volume.restrict (Icc 0 T)).prod (volume.restrict (Set.univ : Set (GKEK.Phase d))) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hbounded : EssentiallyBoundedOn volume
      (Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) (Function.uncurry (fun _ x => w x)) := by
    change MemLp (fun z : ℝ × GKEK.Phase d => w z.2) ⊤
      (volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))))
    rw [hClosedStripMeasure]
    simpa using hwClosedStrip
  have hUμ₂ : MemLp (Function.uncurry (fun _ x => w x)) 2
      ((volume.restrict (Ioo 0 T)).prod μ) := by
    change MemLp (fun z : ℝ × GKEK.Phase d => w z.2) 2
      ((volume.restrict (Ioo 0 T)).prod μ)
    exact hwμ₂.comp_snd (volume.restrict (Ioo 0 T))
  have hGμStrip₂ : MemLp (fun z : ℝ × GKEK.Phase d => G z.2) 2
      ((volume.restrict (Ioo 0 T)).prod μ) := hGμ₂.comp_snd (volume.restrict (Ioo 0 T))
  have hspacetimeGrad := stationaryAsCauchy_spaceTimeGradient (Ioo 0 T) isOpen_Ioo w G hG
  have hgraph : GKEK.KineticCauchyGraphSpace U ε T (fun _ x => w x) := by
    refine ⟨fun z => G z.2, ?_, ?_, ?_⟩
    · change MemLp (fun z : ℝ × GKEK.Phase d => w z.2) 2
        ((volume.restrict (Ioo 0 T)).prod μ)
      exact hUμ₂
    · exact hGμStrip₂
    · change GKEK.HasWeakMomentumGradientSpacetimeOn
        (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))
        (fun z : ℝ × GKEK.Phase d => w z.2) (fun z => G z.2)
      exact hspacetimeGrad
  have hwμLoc : LocallyIntegrableOn w Set.univ μ :=
    stationaryAsCauchy_locallyIntegrableOfMemLpTopMeasure w hwμ
  have hg₀μStripLoc : LocallyIntegrableOn (fun z : ℝ × GKEK.Phase d => g₀ z.2)
      (Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) (volume.prod μ) :=
    stationaryAsCauchy_locallyIntegrableLiftOnStrip T g₀ hg₀μ
  have hκwμStripLoc : LocallyIntegrableOn (fun z : ℝ × GKEK.Phase d => κ z.2 * w z.2)
      (Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) (volume.prod μ) :=
    stationaryAsCauchy_locallyIntegrableLiftOnStrip T (fun x => κ x * w x) hκwμ
  have hwμStripLoc : LocallyIntegrableOn (fun z : ℝ × GKEK.Phase d => w z.2)
      (Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) (volume.prod μ) :=
    stationaryAsCauchy_locallyIntegrableLiftOnStrip T w hwμ
  have hweakEquiv :=
    (GKEK.Internal.Cauchy.weightedTestsEquivalence U γ ε hγ hε).2.2.1 T hT hLip
      .forward w (fun z => g₀ z.2) κ (fun _ x => w x)
      hwμLoc hg₀μStripLoc hκwμStripLoc hwμStripLoc
  have hordinary := stationaryAsCauchy_ordinaryWeakForm U γ ε T hγ hε hT hLip
    κ w g₀ hκ hw hg hstat
  have hweak := hweakEquiv.2 hordinary
  refine ⟨?_, hbounded, ?_, hgraph, ?_, ?_, hweak⟩
  · exact ⟨hT, hdata⟩
  · exact Filter.Eventually.of_forall fun _ => rfl
  · intro t ht
    simpa using hwμ₂
  · intro t₀ ht₀
    simpa using (tendsto_const_nhds :
      Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[Icc 0 T] t₀) (𝓝 0))

end GKEK.Internal.Cauchy

end
