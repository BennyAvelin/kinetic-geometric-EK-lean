/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Helper.Assembly.EqEkSelectedTruncatedPoisson
public import GeometricKineticEK.Helper.Assembly.PropEkPenaltyLimitTimeIntegralConvergence
public import GeometricKineticEK.Helper.Assembly.PropEkPenaltyLimitFixedTimeStrongConvergence
public import GeometricKineticEK.Helper.Assembly.EncExistenceSpecialization
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticDivergenceFiniteWeight
public import GeometricKineticEK.Helper.Wells.ItemCauchyComparison

/-! # Stationary Harnack class for the finite-time occupation -/

@[expose] public section

open MeasureTheory Set Filter Topology GKEK.Internal.Cauchy
open scoped ENNReal NNReal ContDiff Laplacian Distributions

namespace GKEK.Internal.Assembly

private instance instAssemblyKilledTimeOrderGibbsSFinite {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) : SFinite (GKEK.gibbs U ε) := by
  rw [GKEK.gibbs]
  infer_instance

private theorem stationaryHarnackClass_volumeRestrict_le_smulGibbs {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε a : ℝ) (K : Set (GKEK.Phase d))
    (ha : 0 < a) (hK : IsCompact K)
    (hρ : ∀ x ∈ K, a ≤ GKEK.gibbsDensity U ε x) :
    volume.restrict K ≤ (ENNReal.ofReal a)⁻¹ • GKEK.gibbs U ε := by
  have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
  have ha0 : ENNReal.ofReal a ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr ha
  have hratio : K.indicator (fun _ : GKEK.Phase d => (1 : ℝ≥0∞)) ≤ᵐ[volume]
      fun x => (ENNReal.ofReal a)⁻¹ * ENNReal.ofReal (GKEK.gibbsDensity U ε x) := by
    filter_upwards with x
    by_cases hx : x ∈ K
    · have hle : ENNReal.ofReal a ≤ ENNReal.ofReal (GKEK.gibbsDensity U ε x) :=
        ENNReal.ofReal_le_ofReal (hρ x hx)
      have hdiv : 1 ≤ ENNReal.ofReal (GKEK.gibbsDensity U ε x) / ENNReal.ofReal a :=
        (ENNReal.le_div_iff_mul_le (Or.inl ha0)
          (Or.inl ENNReal.ofReal_ne_top)).2 (by simpa using hle)
      simpa [ENNReal.div_eq_inv_mul, Set.indicator_of_mem hx] using hdiv
    · simp [Set.indicator_of_notMem hx]
  calc
    volume.restrict K = volume.withDensity (K.indicator (fun _ => (1 : ℝ≥0∞))) := by
      symm
      exact withDensity_indicator_one hKmeas
    _ ≤ volume.withDensity (fun x =>
        (ENNReal.ofReal a)⁻¹ * ENNReal.ofReal (GKEK.gibbsDensity U ε x)) :=
      withDensity_mono hratio
    _ = (ENNReal.ofReal a)⁻¹ • GKEK.gibbs U ε := by
      rw [show (fun x => (ENNReal.ofReal a)⁻¹ *
          ENNReal.ofReal (GKEK.gibbsDensity U ε x)) =
          (ENNReal.ofReal a)⁻¹ • (fun x =>
            ENNReal.ofReal (GKEK.gibbsDensity U ε x)) by
        funext x
        simp [smul_eq_mul]]
      rw [withDensity_smul' (ENNReal.ofReal a)⁻¹
        (fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x))
        (ENNReal.inv_ne_top.mpr ha0)]
      rfl

private theorem stationaryHarnackClass_densityContinuous {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U) :
    Continuous (GKEK.gibbsDensity U ε) := by
  have hU : Continuous U := hUlip.continuous
  have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).1)
    exact continuous_fst.comp
      (WithLp.prod_continuous_ofLp (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d))
  have hp : Continuous (fun x : GKEK.Phase d => ‖x.p‖) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      ‖(WithLp.ofLp x).2‖)
    exact continuous_norm.comp (continuous_snd.comp
      (WithLp.prod_continuous_ofLp (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d)))
  have hham : Continuous (GKEK.ham U) := by
    unfold GKEK.ham
    exact (hU.comp hq).add (((continuous_pow 2).comp hp).div_const 2)
  unfold GKEK.gibbsDensity
  exact Real.continuous_exp.comp (hham.neg.div_const ε)



private theorem stationaryHarnackClass_spacetimeVolumeRestrict_le_smulGibbs
    {d : ℕ} (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hUlip : LocallyLipschitz U)
    (K : Set (ℝ × GKEK.Phase d)) (hK : IsCompact K)
    (hKT : K ⊆ Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) :
    ∃ a : ℝ, 0 < a ∧ volume.restrict K ≤ (ENNReal.ofReal a)⁻¹ •
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
  classical
  by_cases hKne : K.Nonempty
  · let P : Set (GKEK.Phase d) := Prod.snd '' K
    have hP : IsCompact P := hK.image continuous_snd
    have hPne : P.Nonempty := hKne.image _
    obtain ⟨x₀, hx₀, hmin⟩ := hP.exists_isMinOn hPne
      (stationaryHarnackClass_densityContinuous U ε hUlip).continuousOn
    have hρ₀ : 0 < GKEK.gibbsDensity U ε x₀ := by
      simp [GKEK.gibbsDensity, Real.exp_pos]
    let a : ℝ := GKEK.gibbsDensity U ε x₀ / 2
    have ha : 0 < a := by dsimp [a]; linarith
    have hρ : ∀ x ∈ P, a ≤ GKEK.gibbsDensity U ε x := by
      intro x hx
      have hminx := hmin hx
      change GKEK.gibbsDensity U ε x₀ ≤ GKEK.gibbsDensity U ε x at hminx
      dsimp [a]
      linarith
    have hPdom := stationaryHarnackClass_volumeRestrict_le_smulGibbs U ε a P ha hP hρ
    have hrect : K ⊆ Ioo 0 T ×ˢ P := by
      rintro z hz
      exact ⟨(hKT hz).1, ⟨z, hz, rfl⟩⟩
    have hprod : volume.restrict (Ioo 0 T ×ˢ P) =
        (volume.restrict (Ioo 0 T)).prod (volume.restrict P) := by
      have h := Measure.prod_restrict (μ := (volume : Measure ℝ))
        (ν := (volume : Measure (GKEK.Phase d))) (Ioo 0 T) P
      simpa only [← Measure.volume_eq_prod ℝ (GKEK.Phase d)] using h.symm
    refine ⟨a, ha, ?_⟩
    calc
      volume.restrict K ≤ volume.restrict (Ioo 0 T ×ˢ P) :=
        Measure.restrict_mono_set volume hrect
      _ = (volume.restrict (Ioo 0 T)).prod (volume.restrict P) := hprod
      _ ≤ (volume.restrict (Ioo 0 T)).prod ((ENNReal.ofReal a)⁻¹ •
            GKEK.gibbs U ε) := Measure.prod_mono le_rfl hPdom
      _ = (ENNReal.ofReal a)⁻¹ •
            ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) :=
        Measure.prod_smul_right _
  · refine ⟨1, by norm_num, ?_⟩
    rw [Set.not_nonempty_iff_eq_empty.mp hKne, Measure.restrict_empty]
    exact bot_le

private theorem stationaryHarnackClass_gradientMemLp {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (_hT : 0 < T) (hGmeas : Measurable G)
    (hGenergy : ∫⁻ t in Icc 0 T, ∫⁻ x, ‖G (t, x)‖ₑ ^ 2
      ∂GKEK.gibbs U ε < (∞ : ℝ≥0∞)) :
    MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
  let μ := (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  have hGae : AEStronglyMeasurable G μ := by
    exact hGmeas.aestronglyMeasurable
  have hIcc : ∫⁻ z, ‖G z‖ₑ ^ (2 : ℝ) ∂
      ((volume.restrict (Icc 0 T)).prod (GKEK.gibbs U ε)) < ⊤ := by
    have hTonelli : ∫⁻ z, ‖G z‖ₑ ^ (2 : ℕ) ∂
        ((volume.restrict (Icc 0 T)).prod (GKEK.gibbs U ε)) =
        ∫⁻ t in Icc 0 T, ∫⁻ x, ‖G (t, x)‖ₑ ^ (2 : ℕ)
          ∂GKEK.gibbs U ε ∂volume :=
      MeasureTheory.lintegral_prod (μ := volume.restrict (Icc 0 T))
        (ν := GKEK.gibbs U ε) (fun z : ℝ × GKEK.Phase d => ‖G z‖ₑ ^ (2 : ℕ))
        ((hGmeas.aemeasurable (μ :=
          (volume.restrict (Icc 0 T)).prod (GKEK.gibbs U ε))).eNorm.pow_const 2)
    calc
      _ = ∫⁻ z, ‖G z‖ₑ ^ (2 : ℕ) ∂
          ((volume.restrict (Icc 0 T)).prod (GKEK.gibbs U ε)) := by
            apply lintegral_congr
            intro z
            simp
      _ = _ := hTonelli
      _ < ⊤ := by simpa using hGenergy
  have hμle : μ ≤ (volume.restrict (Icc 0 T)).prod (GKEK.gibbs U ε) := by
    dsimp [μ]
    exact Measure.prod_mono (Measure.restrict_mono_set volume Ioo_subset_Icc_self) le_rfl
  have hIoo : ∫⁻ z, ‖G z‖ₑ ^ (2 : ℝ) ∂ μ < ⊤ := by
    calc
      _ = ∫⁻ z, ‖G z‖ₑ ^ (2 : ℕ) ∂ μ := by
        apply lintegral_congr
        intro z
        simp
      _ ≤ ∫⁻ z, ‖G z‖ₑ ^ (2 : ℕ) ∂
          ((volume.restrict (Icc 0 T)).prod (GKEK.gibbs U ε)) :=
        lintegral_mono' hμle le_rfl
      _ < ⊤ := by
        calc
          _ = ∫⁻ z, ‖G z‖ₑ ^ (2 : ℝ) ∂
              ((volume.restrict (Icc 0 T)).prod (GKEK.gibbs U ε)) := by
                apply lintegral_congr
                intro z
                simp
          _ < ⊤ := hIcc
  rw [memLp_iff]
  exact (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hGae).2 hIoo

private theorem stationaryHarnackClass_gradPCoord {d : ℕ}
    (f : GKEK.Pos d → ℝ) (x : GKEK.Pos d) (i : Fin d) :
    fderiv ℝ f x (EuclideanSpace.single i 1) = gradient f x i := by
  calc
    fderiv ℝ f x (EuclideanSpace.single i 1) =
        inner ℝ (gradient f x) (EuclideanSpace.single i (1 : ℝ)) :=
      (inner_gradient_left (f := f) (x := x)
        (y := EuclideanSpace.single i (1 : ℝ))).symm
    _ = gradient f x i := by
      rw [EuclideanSpace.inner_single_right]
      simp

private theorem stationaryHarnackClass_gradPComponent {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d) :
    GKEK.gradP ψ z i = GKEK.spacetimeMomentumPartial ψ i z := by
  unfold GKEK.gradP GKEK.spacetimeMomentumPartial
  change gradient (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p))
      z.2.p i = _
  exact (stationaryHarnackClass_gradPCoord
    (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p i).symm

private theorem stationaryHarnackClass_gradPZeroOff {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport ψ) : GKEK.gradP ψ z = 0 := by
  have hlocal : ψ =ᶠ[𝓝 z] (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) :=
    notMem_tsupport_iff_eventuallyEq.mp hz
  have hp : (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) =ᶠ[𝓝 z.2.p]
      (fun _ => 0) := by
    have hc : ContinuousAt (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) z.2.p := by
      change ContinuousAt (fun p => (z.1, WithLp.toLp 2 (z.2.q, p))) z.2.p
      fun_prop
    have hmk : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
      apply WithLp.ofLp_injective
      rfl
    have hm : Tendsto (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p))
        (𝓝 z.2.p) (𝓝 z) := by
      simpa [hmk] using hc.tendsto
    exact hlocal.comp_tendsto hm
  have hderiv := hp.gradient_eq
  unfold GKEK.gradP
  change gradient (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p))
      z.2.p = gradient (fun _ : GKEK.Pos d => (0 : ℝ)) z.2.p at hderiv
  rw [hderiv]
  simp

private theorem stationaryHarnackClass_tsupportOfZeroOff {α β : Type*}
    [TopologicalSpace α] [T2Space α] [Zero β] {f : α → ℝ} {g : α → β}
    (hzero : ∀ x, x ∉ tsupport f → g x = 0) : tsupport g ⊆ tsupport f := by
  change closure (Function.support g) ⊆ tsupport f
  apply closure_minimal
  · intro x hx
    by_contra hxf
    have hg0 := hzero x hxf
    have hne : g x ≠ 0 := by simpa [Function.mem_support] using hx
    exact hne hg0
  · exact isClosed_tsupport (f := f)

private theorem stationaryHarnackClass_phaseMkSelf {d : ℕ}
    (x : GKEK.Phase d) : GKEK.Phase.mk x.q x.p = x := by
  apply WithLp.ofLp_injective
  rfl

private theorem stationaryHarnackClass_differentialCongr {d : ℕ}
    (f g : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hfg : f =ᶠ[𝓝 z] g) :
    GKEK.dT f z = GKEK.dT g z ∧ GKEK.gradQ f z = GKEK.gradQ g z ∧
      GKEK.gradP f z = GKEK.gradP g z ∧ GKEK.lapP f z = GKEK.lapP g z := by
  have ht : (fun t : ℝ => f (t, z.2)) =ᶠ[𝓝 z.1]
      (fun t => g (t, z.2)) := by
    have hc : ContinuousAt (fun t : ℝ => (t, z.2)) z.1 := by fun_prop
    exact hfg.comp_tendsto (by simpa using hc.tendsto)
  have hq : (fun q : GKEK.Pos d => f (z.1, GKEK.Phase.mk q z.2.p)) =ᶠ[𝓝 z.2.q]
      (fun q => g (z.1, GKEK.Phase.mk q z.2.p)) := by
    have hc : ContinuousAt (fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p)) z.2.q := by
      change ContinuousAt (fun q => (z.1, WithLp.toLp 2 (q, z.2.p))) z.2.q
      fun_prop
    have hm : Tendsto (fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p))
        (𝓝 z.2.q) (𝓝 z) := by
      simpa [stationaryHarnackClass_phaseMkSelf] using hc.tendsto
    exact hfg.comp_tendsto hm
  have hp : (fun p : GKEK.Pos d => f (z.1, GKEK.Phase.mk z.2.q p)) =ᶠ[𝓝 z.2.p]
      (fun p => g (z.1, GKEK.Phase.mk z.2.q p)) := by
    have hc : ContinuousAt (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) z.2.p := by
      change ContinuousAt (fun p => (z.1, WithLp.toLp 2 (z.2.q, p))) z.2.p
      fun_prop
    have hm : Tendsto (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p))
        (𝓝 z.2.p) (𝓝 z) := by
      simpa [stationaryHarnackClass_phaseMkSelf] using hc.tendsto
    exact hfg.comp_tendsto hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · change deriv (fun t : ℝ => f (t, z.2)) z.1 = _
    exact ht.deriv_eq
  · change gradient (fun q : GKEK.Pos d => f (z.1, GKEK.Phase.mk q z.2.p)) z.2.q = _
    exact hq.gradient_eq
  · change gradient (fun p : GKEK.Pos d => f (z.1, GKEK.Phase.mk z.2.q p)) z.2.p = _
    exact hp.gradient_eq
  · change Δ (fun p : GKEK.Pos d => f (z.1, GKEK.Phase.mk z.2.q p)) z.2.p = _
    exact (InnerProductSpace.laplacian_congr_nhds hp).eq_of_nhds

private theorem stationaryHarnackClass_gradPSmooth {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (GKEK.gradP φ) := by
  let f : (ℝ × GKEK.Phase d) → GKEK.Pos d → ℝ :=
    fun z p => φ (z.1, GKEK.Phase.mk z.2.q p)
  have hq : ContDiff ℝ ∞ (fun z : GKEK.Phase d => z.q) := by
    change ContDiff ℝ ∞ (fun z : GKEK.Phase d => (WithLp.ofLp z).1)
    exact WithLp.contDiff_ofLp.fst
  have hpair : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => (zp.1.2.q, zp.2)) := by
    exact (hq.comp (by fun_prop)).prodMk (by fun_prop)
  have hphase : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
        GKEK.Phase.mk zp.1.2.q zp.2) := by
    change ContDiff ℝ ∞ (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
      WithLp.toLp 2 (zp.1.2.q, zp.2))
    exact WithLp.contDiff_toLp.comp hpair
  have hslice : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
        (zp.1.1, GKEK.Phase.mk zp.1.2.q zp.2)) := by
    have ht : ContDiff ℝ ∞
        (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => zp.1.1) := by fun_prop
    exact ht.prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := hφ.comp hslice
  have hp : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    have hpair : ContDiff ℝ ∞
        (fun z : ℝ × GKEK.Phase d => WithLp.ofLp z.2) :=
      WithLp.contDiff_ofLp.comp contDiff_snd
    exact hpair.snd
  have hpartial (i : Fin d) : ContDiff ℝ ∞
      (fun z : ℝ × GKEK.Phase d =>
        fderiv ℝ (f z) z.2.p (EuclideanSpace.single i 1)) := by
    exact hjoint.fderiv_apply hp contDiff_const (by simp)
  apply (contDiff_piLp (2 : ℝ≥0∞)).2
  intro i
  have hcoord : (fun z : ℝ × GKEK.Phase d =>
      fderiv ℝ (f z) z.2.p (EuclideanSpace.single i 1)) =
      (fun z => GKEK.gradP φ z i) := by
    funext z
    exact stationaryHarnackClass_gradPCoord (f z) z.2.p i
  rw [← hcoord]
  exact hpartial i



set_option linter.style.haveILetI false in
private theorem stationaryHarnackClass_locallyIntegrableOfLocallyMemLp {d : ℕ}
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    (f : ℝ × GKEK.Phase d → β)
    (hf : GKEK.LocallyMemLpOn volume D f) : LocallyIntegrableOn f D volume := by
  apply (locallyIntegrableOn_iff
    (hs := ⟨D, Set.univ, hD, isClosed_univ, by simp⟩)).2
  intro K hKD hK
  haveI instAssemblyKilledTimeOrderFiniteVolumeForLocalIntegrability :
      IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKD).integrable (by norm_num)

set_option linter.style.haveILetI false in
private theorem stationaryHarnackClass_penalizedSolutionToCauchy {d : ℕ}
    (U : GKEK.Pos d → ℝ) (B : Set (GKEK.Phase d)) (γ ε k : ℝ)
    (w : ℝ → GKEK.Phase d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (hγ : 0 < γ) (hε : 0 < ε) (hk : 0 < k)
    (hBmeas : MeasurableSet B)
    (hSol : GKEK.IsPenalizedSolution U γ ε B k w) :
    GKEK.Internal.Wells.kineticCauchySolution .forward U hU_lip hU_nonneg
      hU_confined γ hγ ε hε
      (Bᶜ.indicator (fun _ => 1)) (fun _ => 0)
      (fun x => k * B.indicator (fun _ => 1) x) w := by
  classical
  have hGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) :=
    GKEK.Internal.Cauchy.pdeKineticEvolutionComparisonGibbsFinite
      U ε hε hU_lip hU_confined
  have hStripFinite (T : ℝ) (hT : 0 < T) :
      IsFiniteMeasure ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) :=
    GKEK.Internal.Cauchy.pdeKineticEvolutionComparisonStripFinite
      U ε T hε hU_lip hU_confined
  have hBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ∀ x, ‖w t x‖ ≤ C := by
    obtain ⟨C, hC⟩ := hSol.bdd
    refine ⟨max C 0, le_max_right _ _, ?_⟩
    intro t ht x
    rw [Real.norm_eq_abs]
    exact (hC t ht x).trans (le_max_left _ _)
  rcases hBound with ⟨C, hC_nonneg, hC⟩
  let f : GKEK.Phase d → ℝ := Bᶜ.indicator (fun _ => 1)
  let g : ℝ × GKEK.Phase d → ℝ := fun _ => 0
  let κ : GKEK.Phase d → ℝ := fun x => k * B.indicator (fun _ => 1) x
  have hfMeas : Measurable f := by
    dsimp [f]
    exact Measurable.indicator measurable_const hBmeas.compl
  have hκMeas : Measurable κ := by
    dsimp [κ]
    exact measurable_const.mul (Measurable.indicator measurable_const hBmeas)
  have hdata' (T : ℝ) (hT : 0 < T) :
      GKEK.IsBoundedKineticCauchyData T f g κ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change MemLp f ⊤ (volume.restrict Set.univ)
      rw [Measure.restrict_univ]
      apply memLp_top_of_bound hfMeas.aestronglyMeasurable 1
      filter_upwards with x
      by_cases hx : x ∈ Bᶜ <;> simp [f, hx]
    · change MemLp g ⊤ (volume.restrict (Ioo 0 T ×ˢ Set.univ))
      apply memLp_top_of_bound measurable_const.aestronglyMeasurable 0
      exact ae_of_all _ (fun _ => by simp)
    · change MemLp κ ⊤ (volume.restrict Set.univ)
      rw [Measure.restrict_univ]
      apply memLp_top_of_bound hκMeas.aestronglyMeasurable k
      filter_upwards with x
      by_cases hx : x ∈ B
      · simp [κ, hx, abs_of_pos hk]
      · simp [κ, hx, hk.le]
    · filter_upwards with x
      by_cases hx : x ∈ B
      · simp [κ, hx, hk.le]
      · simp [κ, hx]
  letI instAssemblyKilledTimeOrderGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) :=
    hGibbsFinite
  have hmeasSlice (t : ℝ) : Measurable (fun x => w t x) := by
    exact hSol.meas.comp (measurable_const.prodMk measurable_id)
  have hSliceLp (t T : ℝ) (ht : t ∈ Icc 0 T) :
      MemLp (w t) 2 (GKEK.gibbs U ε) := by
    apply MemLp.of_bound (hmeasSlice t).aestronglyMeasurable C
    filter_upwards with x
    exact hC t ht.1 x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Measurable (fun x : {x // x ∈ Set.univ} => f x.1)
    exact hfMeas.comp measurable_subtype_coe
  · change Measurable (fun x : {x // x ∈ Set.univ} => κ x.1)
    exact hκMeas.comp measurable_subtype_coe
  · change Measurable (fun z : {z // z ∈ Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))} => g z.1)
    exact measurable_const
  · change GKEK.EssentiallyBoundedOn volume Set.univ f
    exact (hdata' 1 (by norm_num)).1
  · change GKEK.EssentiallyBoundedOn volume Set.univ κ
    exact (hdata' 1 (by norm_num)).2.2.1
  · change GKEK.EssentiallyBoundedOn volume
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) g
    change MemLp g ⊤ (volume.restrict (Ioi 0 ×ˢ Set.univ))
    apply memLp_top_of_bound measurable_const.aestronglyMeasurable 0
    exact ae_of_all _ (fun _ => by simp)
  · exact (hdata' 1 (by norm_num)).2.2.2
  · intro T hT
    haveI instAssemblyKilledTimeOrderStripFinite :
        IsFiniteMeasure ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) :=
      hStripFinite T hT
    refine ⟨⟨hT, hdata' T hT⟩, ?_, hSol.init, ?_, ?_, ?_, ?_⟩
    · apply memLp_top_of_bound hSol.meas.aestronglyMeasurable C
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with z hz
      exact hC z.1 hz.1.1 z.2
    · rcases hSol.grad with ⟨G, hGmeas, hGenergy, hGweak⟩
      let Gsp : ℝ × GKEK.Phase d → GKEK.Pos d := Function.uncurry G
      have hGmem := stationaryHarnackClass_gradientMemLp U ε T Gsp hT hGmeas
        (hGenergy T hT.le)
      have huStripMem : MemLp (Function.uncurry w) 2
          ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
        apply MemLp.of_bound hSol.meas.aestronglyMeasurable C
        have hboundMeas : MeasurableSet {z : ℝ × GKEK.Phase d |
            ‖Function.uncurry w z‖ ≤ C} := by
          change MeasurableSet ((fun z : ℝ × GKEK.Phase d =>
            ‖Function.uncurry w z‖) ⁻¹' Iic C)
          exact (hSol.meas.norm) measurableSet_Iic
        rw [Measure.ae_prod_iff_ae_ae hboundMeas]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        filter_upwards [] with x
        exact hC t (le_of_lt ht.1) x
      let D : Set (ℝ × GKEK.Phase d) := Ioo 0 T ×ˢ Set.univ
      have hDopen : IsOpen D := by dsimp [D]; exact isOpen_Ioo.prod isOpen_univ
      have hWlocal : GKEK.LocallyMemLpOn volume D (Function.uncurry w) := by
        intro K hK hKD
        haveI instAssemblyKilledTimeOrderFiniteVolumeForGraph :
            IsFiniteMeasure (volume.restrict K) :=
          ⟨by simpa using hK.measure_lt_top⟩
        apply MemLp.of_bound hSol.meas.aestronglyMeasurable C
        filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
        exact hC z.1 (le_of_lt (hKD hz).1.1) z.2
      have hGlocal : GKEK.LocallyMemLpOn volume D Gsp := by
        intro K hK hKD
        obtain ⟨a, ha, hdom⟩ := stationaryHarnackClass_spacetimeVolumeRestrict_le_smulGibbs
          U ε T hU_lip K hK hKD
        exact hGmem.of_measure_le_smul
          (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr ha)) hdom
      refine ⟨Gsp, huStripMem, hGmem, ?_⟩
      refine ⟨hDopen, hGmeas.aestronglyMeasurable, hWlocal, hGlocal, ?_⟩
      · intro φ hφ hφD i
        let K : Set (ℝ × GKEK.Phase d) := tsupport φ
        let fL : ℝ × GKEK.Phase d → GKEK.Pos d :=
          fun z => Function.uncurry w z • GKEK.gradP φ z
        let fR : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => φ z • Gsp z
        have hK : IsCompact K := hφ.2
        have hGradCont : Continuous (GKEK.gradP φ) :=
          (stationaryHarnackClass_gradPSmooth φ hφ.1).continuous
        have hGradSupport : tsupport (GKEK.gradP φ) ⊆ K :=
          stationaryHarnackClass_tsupportOfZeroOff
            (fun z hz => stationaryHarnackClass_gradPZeroOff φ z hz)
        have hGradZero : ∀ z ∉ D, GKEK.gradP φ z = 0 := by
          intro z hz
          exact image_eq_zero_of_notMem_tsupport
            (fun hz' => hz (hφD (hGradSupport hz')))
        have hφZero : ∀ z ∉ D, φ z = 0 := by
          intro z hz
          exact image_eq_zero_of_notMem_tsupport (fun hz' => hz (hφD hz'))
        have huLoc := stationaryHarnackClass_locallyIntegrableOfLocallyMemLp
          D hDopen (Function.uncurry w) hWlocal
        have hGLoc := stationaryHarnackClass_locallyIntegrableOfLocallyMemLp
          D hDopen Gsp hGlocal
        have hfLLoc : LocallyIntegrableOn fL D volume := by
          exact LocallyIntegrableOn.smul_continuousOn hDopen.isLocallyClosed huLoc
            hGradCont.continuousOn
        have hfRLoc : LocallyIntegrableOn fR D volume := by
          exact LocallyIntegrableOn.continuousOn_smul hDopen.isLocallyClosed hGLoc
            hφ.1.continuous.continuousOn
        have hfLOn : IntegrableOn fL K volume :=
          hfLLoc.integrableOn_compact_subset hφD hK
        have hfROn : IntegrableOn fR K volume :=
          hfRLoc.integrableOn_compact_subset hφD hK
        have hfLSupp : Function.support fL ⊆ K := by
          exact (subset_tsupport fL).trans
            ((tsupport_smul_subset_right (Function.uncurry w) (GKEK.gradP φ)).trans
              hGradSupport)
        have hfRSupp : Function.support fR ⊆ K := by
          exact (subset_tsupport fR).trans (tsupport_smul_subset_left φ Gsp)
        have hfLInt : Integrable fL volume :=
          (integrableOn_iff_integrable_of_support_subset hfLSupp).mp hfLOn
        have hfRInt : Integrable fR volume :=
          (integrableOn_iff_integrable_of_support_subset hfRSupp).mp hfROn
        have hφpositive : tsupport φ ⊆ Ioi 0 ×ˢ Set.univ := by
          intro z hz
          have hzD := hφD hz
          exact ⟨(Set.mem_Ioo.mp hzD.1).1, Set.mem_univ _⟩
        have hWeakEq := hGweak φ hφ hφpositive
        have hcoord : ∫ z, Function.uncurry w z * GKEK.gradP φ z i ∂volume =
            -∫ z, φ z * (Gsp z).ofLp i ∂volume := by
          have hproj := congrArg (fun v : GKEK.Pos d => v i) hWeakEq
          change (EuclideanSpace.proj i) (∫ z, fL z ∂volume) =
              (EuclideanSpace.proj i) (-(∫ z, fR z ∂volume)) at hproj
          simp only [map_neg] at hproj
          rw [← ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i) hfLInt,
            ← ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i) hfRInt] at hproj
          simpa [fL, fR, EuclideanSpace.proj, PiLp.proj_apply] using hproj
        have hfullLeft :
            ∫ z, Function.uncurry w z * GKEK.gradP φ z i ∂volume =
              ∫ z in D, Function.uncurry w z *
                GKEK.spacetimeMomentumPartial φ i z ∂volume := by
          calc
            _ = ∫ z in D, Function.uncurry w z * GKEK.gradP φ z i ∂volume := by
              symm
              apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
              intro z hz
              simp [hGradZero z hz]
            _ = _ := by
              apply setIntegral_congr_fun hDopen.measurableSet
              intro z hz
              exact congrArg (fun a : ℝ => Function.uncurry w z * a)
                (stationaryHarnackClass_gradPComponent φ z i)
        have hfullRight :
            ∫ z, φ z * (Gsp z).ofLp i ∂volume =
              ∫ z in D, (Gsp z).ofLp i * φ z ∂volume := by
          calc
            _ = ∫ z, (Gsp z).ofLp i * φ z ∂volume := by
              apply integral_congr_ae
              filter_upwards with z
              ring
            _ = _ := by
              symm
              apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
              intro z hz
              simp [hφZero z hz]
        calc
          ∫ z in Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)),
              Function.uncurry w z * GKEK.spacetimeMomentumPartial φ i z ∂volume
              = ∫ z in D, Function.uncurry w z *
                  GKEK.spacetimeMomentumPartial φ i z ∂volume := by rfl
          _ = ∫ z, Function.uncurry w z * GKEK.gradP φ z i ∂volume := hfullLeft.symm
          _ = -∫ z, φ z * (Gsp z).ofLp i ∂volume := hcoord
          _ = -∫ z in D, (Gsp z).ofLp i * φ z ∂volume := by
            rw [hfullRight]
    · intro t ht
      exact hSliceLp t T ht
    · intro t₀ ht₀
      exact (hSol.cont_L2 t₀ ht₀.1).mono_left
        (nhdsWithin_mono t₀ Icc_subset_Ici_self)
    · intro ψ hstripTest
      rcases hstripTest with ⟨hψ, havoidsT⟩
      let times : Set ℝ := Prod.fst '' tsupport ψ
      have htimes : IsCompact times := hψ.2.image continuous_fst
      have hTnot : T ∉ times := by
        rintro ⟨z, hz, hzt⟩
        have hzT : z.1 = T := by simpa [times] using hzt
        have hterm : z ∈ ({T} ×ˢ (Set.univ : Set (GKEK.Phase d))) :=
          ⟨hzT, Set.mem_univ _⟩
        exact (Set.disjoint_left.mp havoidsT) hz hterm
      obtain ⟨δ₀, hδ₀, hball⟩ :=
        (Metric.isOpen_iff.mp htimes.isClosed.isOpen_compl) T hTnot
      let r : ℝ := min (δ₀ / 2) (T / 2)
      have hr : 0 < r := by dsimp [r]; positivity
      have hrδ : r < δ₀ := by dsimp [r]; linarith [min_le_left (δ₀ / 2) (T / 2), hδ₀]
      have hrT : r < T := by dsimp [r]; linarith [min_le_right (δ₀ / 2) (T / 2), hT]
      have hgap : ∀ t : ℝ, |t - T| < δ₀ → t ∉ times := by
        intro t ht hmem
        have hdist : dist t T < δ₀ := by simpa [Real.dist_eq] using ht
        have hballt : t ∈ Metric.ball T δ₀ := by
          simpa [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hdist
        exact (hball hballt) hmem
      let η : ℝ → ℝ := fun t => Real.smoothTransition ((t - (T - r)) / (2 * r))
      have hηsmooth : ContDiff ℝ ∞ η := by
        dsimp [η]
        fun_prop
      have hηzero (t : ℝ) (ht : t ≤ T - r) : η t = 0 := by
        have harg : (t - (T - r)) / (2 * r) ≤ 0 := by
          rw [div_le_iff₀ (by positivity : 0 < 2 * r)]
          linarith
        simpa [η] using Real.smoothTransition.zero_of_nonpos harg
      have hηone (t : ℝ) (ht : T + r ≤ t) : η t = 1 := by
        have harg : 1 ≤ (t - (T - r)) / (2 * r) := by
          rw [le_div_iff₀ (by positivity : 0 < 2 * r)]
          linarith
        simpa [η] using Real.smoothTransition.one_of_one_le harg
      let ηsp : ℝ × GKEK.Phase d → ℝ := fun z => η z.1
      have hηspSmooth : ContDiff ℝ ∞ ηsp := hηsmooth.comp contDiff_fst
      let ψm : ℝ × GKEK.Phase d → ℝ := fun z => ψ z * (1 - ηsp z)
      have hψmTest : GKEK.IsTest ψm := by
        refine ⟨?_, hψ.2.mul_right⟩
        exact hψ.1.mul (contDiff_const.sub hηspSmooth)
      have hψmSupport : tsupport ψm ⊆ tsupport ψ := tsupport_mul_subset_left
      have hηzeroNear (z : ℝ × GKEK.Phase d) (hz : z.1 < T - r) :
          ηsp =ᶠ[𝓝 z] (fun _ => 0) := by
        have hs : {y : ℝ × GKEK.Phase d | y.1 < T - r} ∈ 𝓝 z :=
          (isOpen_lt continuous_fst continuous_const).mem_nhds hz
        filter_upwards [hs] with y hy
        exact hηzero y.1 (le_of_lt hy)
      have hηoneNear (z : ℝ × GKEK.Phase d) (hz : T + r < z.1) :
          ηsp =ᶠ[𝓝 z] (fun _ => 1) := by
        have hs : {y : ℝ × GKEK.Phase d | T + r < y.1} ∈ 𝓝 z :=
          (isOpen_lt continuous_const continuous_fst).mem_nhds hz
        filter_upwards [hs] with y hy
        exact hηone y.1 (le_of_lt hy)
      have hgapLocal (z : ℝ × GKEK.Phase d)
          (hz₁ : T - r ≤ z.1) (hz₂ : z.1 ≤ T + r) :
          ψ =ᶠ[𝓝 z] (fun _ => 0) := by
        have hdist : |z.1 - T| < δ₀ := by
          rw [abs_lt]
          constructor <;> linarith [hrδ]
        have hznot : z ∉ tsupport ψ := by
          intro hzsup
          have : z.1 ∈ times := ⟨z, hzsup, rfl⟩
          exact hgap z.1 hdist this
        exact notMem_tsupport_iff_eventuallyEq.mp hznot
      have hlocalBelow (z : ℝ × GKEK.Phase d) (hz : z.1 < T) :
          ψm =ᶠ[𝓝 z] ψ := by
        by_cases hfar : z.1 < T - r
        · filter_upwards [hηzeroNear z hfar] with y hy
          simp [ψm, hy]
        · have hz₁ : T - r ≤ z.1 := le_of_not_gt hfar
          have hz₂ : z.1 ≤ T + r := le_of_lt (by linarith [hz, hr])
          filter_upwards [hgapLocal z hz₁ hz₂] with y hy
          simp [ψm, hy]
      have hlocalAbove (z : ℝ × GKEK.Phase d) (hz : T ≤ z.1) :
          ψm =ᶠ[𝓝 z] (fun _ => 0) := by
        by_cases hfar : T + r < z.1
        · filter_upwards [hηoneNear z hfar] with y hy
          simp [ψm, hy]
        · have hz₁ : T - r ≤ z.1 := by linarith [hr, hz]
          have hz₂ : z.1 ≤ T + r := le_of_not_gt hfar
          filter_upwards [hgapLocal z hz₁ hz₂] with y hy
          simp [ψm, hy]
      let A : ℝ × GKEK.Phase d → ℝ := fun z =>
        -GKEK.dT ψ z - GKEK.adjOp U γ ε ψ z + κ z.2 * ψ z
      let Am : ℝ × GKEK.Phase d → ℝ := fun z =>
        -GKEK.dT ψm z - GKEK.adjOp U γ ε ψm z + κ z.2 * ψm z
      have hAeq (z : ℝ × GKEK.Phase d) (hz : z.1 < T) : Am z = A z := by
        have hlocal := hlocalBelow z hz
        rcases stationaryHarnackClass_differentialCongr ψm ψ z hlocal with
          ⟨hdt, hq, hp, hlap⟩
        have hadj : GKEK.adjOp U γ ε ψm z = GKEK.adjOp U γ ε ψ z := by
          unfold GKEK.adjOp
          rw [hq, hp, hlap]
        have hval : ψm z = ψ z := hlocal.self_of_nhds
        simp [Am, A, hdt, hadj, hval]
      have hAzero (z : ℝ × GKEK.Phase d) (hz : T ≤ z.1) : Am z = 0 := by
        have hlocal := hlocalAbove z hz
        rcases stationaryHarnackClass_differentialCongr ψm (fun _ => 0) z hlocal with
          ⟨hdt, hq, hp, hlap⟩
        have hadj : GKEK.adjOp U γ ε ψm z = 0 := by
          unfold GKEK.adjOp
          rw [hq, hp, hlap]
          simp [GKEK.gradQ, GKEK.gradP, GKEK.lapP]
        have hval : ψm z = 0 := hlocal.self_of_nhds
        have hdt0 : GKEK.dT (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) z = 0 := by
          simp [GKEK.dT]
        have hdt' : GKEK.dT ψm z = 0 := hdt.trans hdt0
        simpa [Am] using show
          -GKEK.dT ψm z - GKEK.adjOp U γ ε ψm z + κ z.2 * ψm z = 0 by
            rw [hdt', hadj, hval]
            ring
      let F : ℝ → ℝ := fun t => ∫ x, w t x * A (t, x) ∂GKEK.gibbs U ε
      let Fm : ℝ → ℝ := fun t => ∫ x, w t x * Am (t, x) ∂GKEK.gibbs U ε
      have hFmZero (t : ℝ) (ht : T ≤ t) : Fm t = 0 := by
        change (∫ x, w t x * Am (t, x) ∂GKEK.gibbs U ε) = 0
        calc
          _ = ∫ x, (0 : ℝ) ∂GKEK.gibbs U ε := by
            apply integral_congr_ae
            filter_upwards [] with x
            simp [hAzero (t, x) ht]
          _ = 0 := by
            exact integral_zero (α := GKEK.Phase d) (G := ℝ)
              (μ := GKEK.gibbs U ε)
      have hFmEq (t : ℝ) (ht : 0 < t) (htT : t < T) : Fm t = F t := by
        apply integral_congr_ae
        filter_upwards [] with x
        exact congrArg (fun y : ℝ => w t x * y) (hAeq (t, x) htT)
      have hstripIntegral :
          (∫ t in Ioi 0, Fm t ∂volume) = ∫ t in Ioo 0 T, F t ∂volume := by
        calc
          (∫ t in Ioi 0, Fm t ∂volume) =
              ∫ t in Ioi 0, (Ioo 0 T).indicator Fm t ∂volume := by
            apply setIntegral_congr_fun measurableSet_Ioi
            intro t ht
            have ht0 : 0 < t := Set.mem_Ioi.mp ht
            by_cases htT : t < T
            · simp [Set.indicator, Set.mem_Ioo, ht0, htT]
            · have hz : T ≤ t := le_of_not_gt htT
              simp [Set.indicator, Set.mem_Ioo, ht0, htT, hFmZero t hz]
          _ = ∫ t in Ioo 0 T, Fm t ∂volume := by
            rw [integral_indicator measurableSet_Ioo]
            rw [Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self]
          _ = ∫ t in Ioo 0 T, F t ∂volume := by
            apply setIntegral_congr_fun measurableSet_Ioo
            intro t ht
            exact hFmEq t (Set.mem_Ioo.mp ht).1 (Set.mem_Ioo.mp ht).2
      have hEtaAtZero : η 0 = 0 := hηzero 0 (by linarith [hrT])
      have hψmAtZero (x : GKEK.Phase d) : ψm (0, x) = ψ (0, x) := by
        simp [ψm, ηsp, hEtaAtZero]
      have hweak := hSol.weak ψm hψmTest
      have hinit :
          (∫ x, (Bᶜ).indicator (fun _ => 1) x * ψm (0, x)
            ∂GKEK.gibbs U ε) = ∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε := by
        apply integral_congr_ae
        filter_upwards [] with x
        simp [f, hψmAtZero x]
      have hweak' : (∫ t in Ioi 0, Fm t ∂volume) =
          ∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε := by
        have hweakFm : (∫ t in Ioi 0, Fm t ∂volume) =
            ∫ x, (Bᶜ).indicator (fun _ => 1) x * ψm (0, x)
              ∂GKEK.gibbs U ε := by
          change (∫ t in Ioi 0, ∫ x, w t x *
            (-GKEK.dT ψm (t, x) - GKEK.adjOp U γ ε ψm (t, x) +
              k * B.indicator 1 x * ψm (t, x)) ∂GKEK.gibbs U ε ∂volume) =
            ∫ x, Bᶜ.indicator 1 x * ψm (0, x) ∂GKEK.gibbs U ε
          simpa only [one_apply] using hweak
        exact hweakFm.trans hinit
      calc
        (∫ t in Ioo 0 T, ∫ x, w t x *
          (-GKEK.dT ψ (t, x) - GKEK.gibbsAdjointTestOperator .forward U γ ε ψ (t, x) +
            k * B.indicator (fun _ => 1) x * ψ (t, x))
          ∂GKEK.gibbs U ε ∂volume) = ∫ t in Ioo 0 T, F t ∂volume := by
            apply setIntegral_congr_fun measurableSet_Ioo
            intro t ht
            rfl
        _ = ∫ t in Ioi 0, Fm t ∂volume := hstripIntegral.symm
        _ = _ := hweak'
        _ = _ := by simp [f]

private theorem stationaryHarnackClass_positiveDimension {d : ℕ}
    {U : GKEK.Pos d → ℝ} {qa qb : GKEK.Pos d}
    (hU : GKEK.Standing U qa qb) : 1 ≤ d := by
  by_contra h
  have hd : d = 0 := by omega
  subst d
  exact hU.ne (Subsingleton.elim _ _)

private theorem stationaryHarnackClass_confinement {d : ℕ}
    {U : GKEK.Pos d → ℝ} {qa qb : GKEK.Pos d}
    (hU : GKEK.Standing U qa qb) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
  rcases hU.coercive with ⟨c, hc, C, hC⟩
  refine ⟨c, max C 0, hc, le_max_right _ _, ?_⟩
  intro q
  have hC' : C ≤ max C 0 := le_max_left _ _
  linarith [hC q]

private theorem stationaryHarnackClass_terminalClosed {d : ℕ}
    (U : GKEK.Pos d → ℝ) (lam : ℝ) (qb : GKEK.Pos d)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B) : IsClosed B := by
  rcases hB.1 with ⟨θ, r, hθ, hr, hEq⟩
  rw [hEq, GKEK.tiltedEllipsoid]
  have hq : Continuous (fun x : GKEK.Phase d => x.q) :=
    WithLp.continuous_fst 2 _ _
  have hp : Continuous (fun x : GKEK.Phase d => x.p) :=
    WithLp.continuous_snd 2 _ _
  have hq' : Continuous (fun x : GKEK.Phase d => x.q - qb) :=
    hq.sub continuous_const
  have hp' : Continuous (fun x : GKEK.Phase d => x.p + θ • (x.q - qb)) :=
    hp.add ((continuous_const : Continuous fun _ : GKEK.Phase d => θ).smul hq')
  have hsum : Continuous (fun x : GKEK.Phase d =>
      ‖x.q - qb‖ ^ 2 + ‖x.p + θ • (x.q - qb)‖ ^ 2) :=
    (continuous_norm.comp hq').pow 2 |>.add ((continuous_norm.comp hp').pow 2)
  exact isClosed_le hsum continuous_const

private theorem stationaryHarnackClass_terminalMeasurable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (lam : ℝ) (qb : GKEK.Pos d)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B) : MeasurableSet B :=
  (stationaryHarnackClass_terminalClosed U lam qb B hB).measurableSet

private theorem stationaryHarnackClass_gibbsAE_to_volumeAE {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U)
    {P : GKEK.Phase d → Prop}
    (hP : ∀ᵐ x ∂GKEK.gibbs U ε, P x) : ∀ᵐ x ∂volume, P x := by
  have hU : Continuous U := hUlip.continuous
  have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
    WithLp.continuous_fst 2 _ _
  have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
    WithLp.continuous_snd 2 _ _
  have hham : Continuous (GKEK.ham U) := by
    unfold GKEK.ham
    exact (hU.comp hq).add (((continuous_norm.comp hp).pow 2).div_const 2)
  have hρ : Measurable (fun x : GKEK.Phase d =>
      ENNReal.ofReal (GKEK.gibbsDensity U ε x)) := by
    exact ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.comp (hham.neg.div_const ε)).measurable
  have hP' : ∀ᵐ x ∂volume.withDensity
      (fun x : GKEK.Phase d => ENNReal.ofReal (GKEK.gibbsDensity U ε x)), P x := by
    simpa [GKEK.gibbs, GKEK.gibbsDensity] using hP
  have hPvol := (MeasureTheory.ae_withDensity_iff hρ).mp hP'
  filter_upwards [hPvol] with x hx
  apply hx
  apply ENNReal.ofReal_ne_zero_iff.mpr
  simpa [GKEK.gibbsDensity] using Real.exp_pos (-GKEK.ham U x / ε)

private theorem stationaryHarnackClass_continuousOn_nonneg_of_gibbsAE {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U)
    (S : Set (GKEK.Phase d)) (hS : IsOpen S) (f : GKEK.Phase d → ℝ)
    (hf : ContinuousOn f S) (hAE : ∀ᵐ x ∂GKEK.gibbs U ε, 0 ≤ f x) :
    ∀ x ∈ S, 0 ≤ f x := by
  have hAEvol := stationaryHarnackClass_gibbsAE_to_volumeAE U ε hUlip hAE
  intro x hx
  have hxNhds : S ∈ 𝓝 x := hS.mem_nhds hx
  have hcontAt : ContinuousAt f x := hf.continuousAt hxNhds
  by_contra hfx
  have hneg : f x < 0 := lt_of_not_ge hfx
  have hevent : ∀ᶠ y in 𝓝 x, f y < 0 :=
    hcontAt.eventually (Iio_mem_nhds hneg)
  obtain ⟨V, hVsub, hVopen, hxV⟩ := mem_nhds_iff.mp hevent
  have hVpos : 0 < volume V := hVopen.measure_pos volume ⟨x, hxV⟩
  have hVzero : volume V = 0 := by
    apply (measure_eq_zero_iff_ae_notMem).2
    filter_upwards [hAEvol] with y hy hyV
    exact (not_lt.mpr hy) (hVsub hyV)
  exact (ne_of_gt hVpos) hVzero


private theorem stationaryHarnackClass_continuous_eq_of_gibbsAE
    {d : ℕ} (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U)
    (f g : GKEK.Phase d → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfg : f =ᵐ[GKEK.gibbs U ε] g) : f = g := by
  funext x
  have hfgVol := stationaryHarnackClass_gibbsAE_to_volumeAE U ε hUlip hfg
  by_contra hne
  have hnonzero : f x - g x ≠ 0 := sub_ne_zero.mpr hne
  have hcont : Continuous fun y => f y - g y := hf.sub hg
  have hVopen : IsOpen {y | f y - g y ≠ 0} := by
    exact isOpen_ne_fun hcont continuous_const
  have hxV : x ∈ {y | f y - g y ≠ 0} := hnonzero
  have hVpos : 0 < volume {y | f y - g y ≠ 0} :=
    hVopen.measure_pos volume ⟨x, hxV⟩
  have hVzero : volume {y | f y - g y ≠ 0} = 0 := by
    apply (measure_eq_zero_iff_ae_notMem).2
    filter_upwards [hfgVol] with y hy hyV
    exact hyV (sub_eq_zero.mpr hy)
  exact (ne_of_gt hVpos) hVzero



private theorem stationaryHarnackClass_rateRange {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (_hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) :
    ∀ k > 0, ∀ t > 0, ∀ x, 0 ≤ w ε k t x ∧ w ε k t x ≤ 1 := by
  classical
  have hd := stationaryHarnackClass_positiveDimension hU
  have hConf := stationaryHarnackClass_confinement hU
  have hBmeas := stationaryHarnackClass_terminalMeasurable U lam qb B hB
  obtain ⟨v, hv⟩ := GKEK.Internal.Assembly.existenceSpecialization
    hd U γ hγ hU.lip hU.nonneg hU.coercive B hBmeas
  let f : GKEK.Phase d → ℝ := Bᶜ.indicator (fun _ => (1 : ℝ))
  let g : ℝ × GKEK.Phase d → ℝ := fun _ => 0
  intro k hk t ht x
  have hvk := hv ε hε k hk
  have hwC := stationaryHarnackClass_penalizedSolutionToCauchy
    U B γ ε k (w ε k) hU.lip hU.nonneg hConf hγ hε hk hBmeas (hw k hk)
  have hvC := stationaryHarnackClass_penalizedSolutionToCauchy
    U B γ ε k (v ε k) hU.lip hU.nonneg hConf hγ hε hk hBmeas hvk.1
  let κ : GKEK.Phase d → ℝ := fun y => k * B.indicator (fun _ => (1 : ℝ)) y
  have hcompare := (GKEK.Internal.Wells.cauchy_comparison hd .forward U
    hU.lip hU.nonneg hConf γ ε hγ hε).1
  have hle₁ : w ε k t ≤ᵐ[GKEK.gibbs U ε] v ε k t := by
    exact hcompare f f g g κ (w ε k) (v ε k)
      (ae_of_all _ fun _ => le_rfl) (ae_of_all _ fun _ => le_rfl)
      hwC hvC t (le_of_lt ht)
  have hle₂ : v ε k t ≤ᵐ[GKEK.gibbs U ε] w ε k t := by
    exact hcompare f f g g κ (v ε k) (w ε k)
      (ae_of_all _ fun _ => le_rfl) (ae_of_all _ fun _ => le_rfl)
      hvC hwC t (le_of_lt ht)
  have hEq : w ε k t =ᵐ[GKEK.gibbs U ε] v ε k t := by
    filter_upwards [hle₁, hle₂] with y h₁ h₂
    exact h₁.antisymm h₂
  have hcontW : Continuous (w ε k t) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have ht' : t ∈ Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by
      change 0 < t at ht
      exact ht)
    have hct := (hw k hk).cont.continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds
        (show (t, y) ∈ Ioi (0 : ℝ) ×ˢ Set.univ from ⟨ht', Set.mem_univ y⟩))
    exact hct.comp (by fun_prop)
  have hcontV : Continuous (v ε k t) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have ht' : t ∈ Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by
      change 0 < t at ht
      exact ht)
    have hct := hvk.1.cont.continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds
        (show (t, y) ∈ Ioi (0 : ℝ) ×ˢ Set.univ from ⟨ht', Set.mem_univ y⟩))
    exact hct.comp (by fun_prop)
  have hpoint : w ε k t = v ε k t :=
    stationaryHarnackClass_continuous_eq_of_gibbsAE U ε hU.lip
      (w ε k t) (v ε k t) hcontW hcontV hEq
  have hrange := hvk.2.1 t ht.le x
  rw [hpoint]
  exact hrange

private theorem stationaryHarnackClass_boundOfMemLpTop
    {α β : Type*} [MeasurableSpace α] [NormedAddCommGroup β]
    [NormedSpace ℝ β] [MeasurableSpace β] [BorelSpace β]
    (μ : Measure α) (f : α → β)
    (hf : MemLp f (⊤ : ℝ≥0∞) μ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂μ, ‖f x‖ ≤ M := by
  have hnorm : eLpNorm f (⊤ : ℝ≥0∞) μ < ⊤ := hf.eLpNorm_lt_top
  have hess : eLpNormEssSup f μ < ⊤ := by
    simpa only [eLpNorm_exponent_top hf.aestronglyMeasurable] using hnorm
  obtain ⟨C, hC⟩ := (eLpNormEssSup_lt_top_iff_isBoundedUnder (f := f) (μ := μ)).mp hess
  refine ⟨(C : ℝ), NNReal.coe_nonneg C, ?_⟩
  filter_upwards [hC] with x hx
  exact_mod_cast hx

-- Restriction helpers follow the compact-support localization used in the
-- `CaEqPdeBoundaryParabolic` module; the stationary derivative is localized in the same way.
private theorem stationaryHarnackClass_phasePartialZeroOutside
    {d : ℕ} (φ : GKEK.Phase d → ℝ) (i : Fin d) (x : GKEK.Phase d)
    (hx : x ∉ tsupport φ) : GKEK.phaseMomentumPartial φ i x = 0 := by
  let f : GKEK.Pos d → ℝ := fun p => φ (GKEK.Phase.mk x.q p)
  have hmap : Continuous (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) := by
    change Continuous (fun p => WithLp.toLp 2 (x.q, p))
    exact (WithLp.prod_continuous_toLp (2 : ℝ≥0∞)
      (GKEK.Pos d) (GKEK.Pos d)).comp (continuous_const.prodMk continuous_id)
  have hslice : x.p ∉ tsupport f := by
    intro hp
    have hpull := tsupport_comp_subset_preimage φ hmap hp
    have hmk : GKEK.Phase.mk x.q x.p = x := by
      apply WithLp.ofLp_injective
      rfl
    exact hx (by simpa [f, hmk] using hpull)
  change fderiv ℝ f x.p (EuclideanSpace.single i 1) = 0
  rw [fderiv_of_notMem_tsupport ℝ hslice]
  simp

private theorem stationaryHarnackClass_restrictWeakMomentumGradient
    {d : ℕ} (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (u : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn Set.univ u G) :
    GKEK.HasWeakMomentumGradientOn D u G := by
  rcases hG with ⟨_, hGsm, huLoc, hGLoc, hIBP⟩
  have hle : volume.restrict D ≤ volume.restrict (Set.univ : Set (GKEK.Phase d)) :=
    Measure.restrict_mono_set volume (Set.subset_univ D)
  refine ⟨hD, hGsm.mono_measure hle, ?_, ?_, ?_⟩
  · intro K hK hKD
    exact huLoc K hK (fun x hx => Set.mem_univ _)
  · intro K hK hKD
    exact hGLoc K hK (fun x hx => Set.mem_univ _)
  · intro φ hφ hφD i
    have hleft :
        ∫ x in Set.univ, u x * GKEK.phaseMomentumPartial φ i x ∂volume =
          ∫ x in D, u x * GKEK.phaseMomentumPartial φ i x ∂volume := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
        (Set.subset_univ D)
      intro x hx
      have hxφ : x ∉ tsupport φ := fun hts => hx.2 (hφD hts)
      simp [stationaryHarnackClass_phasePartialZeroOutside φ i x hxφ]
    have hright :
        ∫ x in Set.univ, G x i * φ x ∂volume = ∫ x in D, G x i * φ x ∂volume := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
        (Set.subset_univ D)
      intro x hx
      have hxφ : x ∉ tsupport φ := fun hts => hx.2 (hφD hts)
      simp [image_eq_zero_of_notMem_tsupport hxφ]
    rw [← hleft, ← hright]
    exact hIBP φ hφ (hφD.trans (Set.subset_univ _)) i

private theorem stationaryHarnackClass_reflectionInvolutive {d : ℕ}
    (x : GKEK.Phase d) :
    GKEK.Phase.mk (-(GKEK.Phase.mk (-x.q) x.p).q)
      (GKEK.Phase.mk (-x.q) x.p).p = x := by
  simp only [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, neg_neg]

private noncomputable def stationaryHarnackClass_reflectionLinIso (d : ℕ) :
    GKEK.Phase d ≃ₗᵢ[ℝ] GKEK.Phase d :=
  LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.neg ℝ)
    (LinearIsometryEquiv.refl ℝ (GKEK.Pos d))

private theorem stationaryHarnackClass_reflectionVolumePreserving (d : ℕ) :
    MeasurePreserving (GKEK.Internal.Cauchy.configurationReflection :
      GKEK.Phase d → GKEK.Phase d) volume volume := by
  have h := LinearIsometryEquiv.measurePreserving
    (stationaryHarnackClass_reflectionLinIso d)
  convert h using 1
  exact funext fun x => by
    unfold stationaryHarnackClass_reflectionLinIso
      GKEK.Internal.Cauchy.configurationReflection
    rw [LinearIsometryEquiv.withLpProdCongr_apply]
    rfl

private theorem stationaryHarnackClass_memLpOnCompact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K)
    (G : GKEK.Phase d → GKEK.Pos d)
    (hG : MemLp G 2 (GKEK.gibbs U ε)) :
    MemLp G 2 (volume.restrict K) := by
  classical
  by_cases hKne : K.Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKne
      (stationaryHarnackClass_densityContinuous U ε hUlip).continuousOn
    have hρ₀ : 0 < GKEK.gibbsDensity U ε x₀ := by
      simp [GKEK.gibbsDensity, Real.exp_pos]
    let a : ℝ := GKEK.gibbsDensity U ε x₀ / 2
    have ha : 0 < a := by dsimp [a]; linarith
    have hρ : ∀ x ∈ K, a ≤ GKEK.gibbsDensity U ε x := by
      intro x hx
      have hminx := hmin hx
      change GKEK.gibbsDensity U ε x₀ ≤ GKEK.gibbsDensity U ε x at hminx
      dsimp [a]
      linarith
    have hdom := stationaryHarnackClass_volumeRestrict_le_smulGibbs
      U ε a K ha hK hρ
    exact hG.of_measure_le_smul
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr ha)) hdom
  · rw [Set.not_nonempty_iff_eq_empty.mp hKne, Measure.restrict_empty]
    exact hG.of_measure_le_smul
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (by norm_num : 0 < (1 : ℝ))))
      bot_le

private theorem stationaryHarnackClass_cylinderPhaseBound {d : ℕ}
    (r : ℝ) (hr : 0 < r) (z₀ z : ℝ × GKEK.Phase d)
    (hz : z ∈ GKEK.kineticCylinder r hr z₀) :
    ‖z.2 - z₀.2‖ ≤ r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r := by
  have htlo : z₀.1 - r ^ 2 < z.1 := hz.1
  have hthi : z.1 ≤ z₀.1 := hz.2.1
  have htime : |z.1 - z₀.1| ≤ r ^ 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hq : ‖z.2.q - z₀.2.q‖ ≤ r ^ 3 + r ^ 2 * ‖z₀.2.p‖ := by
    calc
      ‖z.2.q - z₀.2.q‖ = ‖(z.2.q - z₀.2.q -
          (z.1 - z₀.1) • z₀.2.p) + (z.1 - z₀.1) • z₀.2.p‖ := by congr 1; module
      _ ≤ ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ +
          ‖(z.1 - z₀.1) • z₀.2.p‖ := norm_add_le _ _
      _ ≤ r ^ 3 + r ^ 2 * ‖z₀.2.p‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add hz.2.2.1.le
          (mul_le_mul_of_nonneg_right htime (norm_nonneg z₀.2.p))
  have hp : ‖z.2.p - z₀.2.p‖ ≤ r := hz.2.2.2.le
  have hnormsq : ‖z.2 - z₀.2‖ ^ 2 =
      ‖z.2.q - z₀.2.q‖ ^ 2 + ‖z.2.p - z₀.2.p‖ ^ 2 := by
    simpa [GKEK.Phase.q, GKEK.Phase.p] using
      (WithLp.prod_norm_sq_eq_of_L2 (z.2 - z₀.2))
  have hqnonneg : 0 ≤ r ^ 3 + r ^ 2 * ‖z₀.2.p‖ := by positivity
  have hRpos : 0 < r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r := by positivity
  have hqSq := mul_le_mul hq hq (norm_nonneg _) hqnonneg
  have hpSq := mul_le_mul hp hp (norm_nonneg _) hr.le
  have hsum : ‖z.2.q - z₀.2.q‖ ^ 2 + ‖z.2.p - z₀.2.p‖ ^ 2 ≤
      (r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r) ^ 2 := by
    nlinarith [mul_nonneg hqnonneg hr.le]
  have hn : 0 ≤ ‖z.2 - z₀.2‖ := norm_nonneg _
  by_contra h
  have hlt : r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r < ‖z.2 - z₀.2‖ := lt_of_not_ge h
  have hsum' : (r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r) ^ 2 < ‖z.2 - z₀.2‖ ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hlt)
      (add_pos (by linarith : 0 < ‖z.2 - z₀.2‖) hRpos)]
  rw [hnormsq] at hsum'
  exact (not_lt_of_ge hsum) hsum'

private theorem stationaryHarnackClass_restrictKineticEquation {d : ℕ}
    (D E : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D) (hE : IsOpen E)
    (hsub : D ⊆ E) (γ ε : ℝ)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (s u : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hEq : GKEK.KineticLocalWeakEquation E γ ε B s u G) :
    GKEK.KineticLocalWeakEquation D γ ε B s u G := by
  rcases hEq with ⟨hgrad, hBG, hs, hweak⟩
  refine ⟨?_, hBG.mono_set hsub, hs.mono_set hsub, ?_⟩
  · rcases hgrad with ⟨hopen, hmeas, huLoc, hGLoc, hIBP⟩
    refine ⟨hD, hmeas.mono_measure (Measure.restrict_mono_set volume hsub),
      ?_, ?_, ?_⟩
    · intro K hK hKD
      exact huLoc K hK (hKD.trans hsub)
    · intro K hK hKD
      exact hGLoc K hK (hKD.trans hsub)
    · intro ψ hψ hψD i
      have htransport :
          ∫ z in E, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume =
            ∫ z in D, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume := by
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hE.measurableSet hsub
        intro z hz
        have hzψ : z ∉ tsupport ψ := fun hts => hz.2 (hψD hts)
        have hgrad0 := stationaryHarnackClass_gradPZeroOff ψ z hzψ
        have hpartial : GKEK.spacetimeMomentumPartial ψ i z = 0 := by
          rw [← stationaryHarnackClass_gradPComponent ψ z i]
          exact congrArg (fun g : GKEK.Pos d => g i) hgrad0
        simp [hpartial]
      have hright :
          ∫ z in E, G z i * ψ z ∂volume = ∫ z in D, G z i * ψ z ∂volume := by
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hE.measurableSet hsub
        intro z hz
        have hzψ : z ∉ tsupport ψ := fun hts => hz.2 (hψD hts)
        have hzero : ψ z = 0 := by
          by_contra hne
          exact hzψ (subset_tsupport ψ (Function.mem_support.mpr hne))
        simp [hzero]
      rw [← htransport, ← hright]
      exact hIBP ψ hψ (hψD.trans hsub) i
  · intro ψ hψ hψD
    have hψE : tsupport ψ ⊆ E := hψD.trans hsub
    have htransport :
        ∫ z in E, u z * GKEK.kineticTransport ψ z ∂volume =
          ∫ z in D, u z * GKEK.kineticTransport ψ z ∂volume := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hE.measurableSet hsub
      intro z hz
      have hzψ : z ∉ tsupport ψ := fun hts => hz.2 (hψD hts)
      have hdiff := stationaryHarnackClass_differentialCongr ψ 0 z
        (notMem_tsupport_iff_eventuallyEq.mp hzψ)
      have htrans0 : GKEK.kineticTransport ψ z = 0 := by
        rw [GKEK.kineticTransport, hdiff.1, hdiff.2.1]
        simp [GKEK.dT, GKEK.gradQ]
      simp [htrans0]
    have hdiffusion :
        ∫ z in E, inner ℝ (G z) (GKEK.gradP ψ z) ∂volume =
          ∫ z in D, inner ℝ (G z) (GKEK.gradP ψ z) ∂volume := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hE.measurableSet hsub
      intro z hz
      have hzψ : z ∉ tsupport ψ := fun hts => hz.2 (hψD hts)
      simp [stationaryHarnackClass_gradPZeroOff ψ z hzψ]
    have hsource :
        ∫ z in E, (inner ℝ (B z) (G z) + s z) * ψ z ∂volume =
          ∫ z in D, (inner ℝ (B z) (G z) + s z) * ψ z ∂volume := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hE.measurableSet hsub
      intro z hz
      have hzψ : z ∉ tsupport ψ := fun hts => hz.2 (hψD hts)
      have hzero : ψ z = 0 := by
        by_contra hne
        exact hzψ (subset_tsupport ψ (Function.mem_support.mpr hne))
      simp [hzero]
    rw [← htransport, ← hdiffusion, ← hsource]
    exact hweak ψ hψ hψE

set_option maxHeartbeats 400000 in
-- This theorem needs the budget for its package projections and cylinder bounds.
set_option linter.style.haveILetI false in
/-- The stationary harnack class step in the proof of Proposition (lem:ek-averaging). -/
theorem stationaryHarnackClass {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (lam : ℝ)
    (hlevel : GKEK.IsLevel U qa qb lam) (B : Set (GKEK.Phase d))
    (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) :
    let wε := GKEK.Internal.Assembly.selectedKilledEvolution w ε
    let Eset : Set (GKEK.Phase d) := {x | GKEK.Phase.mk (-x.q) x.p ∉ B}
    (∀ K, IsCompact K → K ⊆ Set.univ ×ˢ Eset →
      ∃ Mdrift : ℝ, 0 ≤ Mdrift ∧
        ∀ᵐ z ∂(volume.restrict K),
          ‖(fun y : ℝ × GKEK.Phase d =>
            -gradient U (-y.2.q) - γ • y.2.p) z‖ ≤ Mdrift) ∧
    ∀ T : ℝ, 0 < T →
      let uT := GKEK.Internal.Assembly.killedTimeIntegral wε T
      let fT : ℝ × GKEK.Phase d → ℝ :=
        fun z => uT (GKEK.Phase.mk (-z.2.q) z.2.p)
      ContinuousOn fT (Set.univ ×ˢ Eset) ∧
      GKEK.MomentumSobolevOn Eset
        (fun x => uT (GKEK.Phase.mk (-x.q) x.p)) ∧
      (∀ z : ℝ × GKEK.Phase d, 0 ≤ fT z) ∧
      (∀ z : ℝ × GKEK.Phase d,
        0 ≤ 1 - wε T (GKEK.Phase.mk (-z.2.q) z.2.p) ∧
        1 - wε T (GKEK.Phase.mk (-z.2.q) z.2.p) ≤ 1) ∧
      ∀ r (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d),
        GKEK.kineticCylinder r hr z₀ ⊆ Set.univ ×ˢ Eset →
          GKEK.IsKineticCylinderLocalWeakSolution r hr z₀ γ ε
            (fun z => -gradient U (-z.2.q) - γ • z.2.p)
            (fun z => 1 - wε T (GKEK.Phase.mk (-z.2.q) z.2.p)) fT := by
  classical
  dsimp only
  refine ⟨?_, ?_⟩
  · intro K hK hKE
    have hLip : LocallyLipschitzOn
        (GKEK.Phase.q '' (Prod.snd '' (Set.univ : Set (ℝ × GKEK.Phase d)))) U := by
      have hAll : LocallyLipschitzOn (Set.univ : Set (GKEK.Pos d)) U :=
        hU.lip.locallyLipschitzOn
      exact hAll.mono (Set.subset_univ _)
    have hDrift := GKEK.Internal.Cauchy.kineticLocalEstimatesOperatorSubstitution_compactDriftBounds
      (Set.univ : Set (ℝ × GKEK.Phase d)) isOpen_univ U γ hLip
    have hMem : GKEK.EssentiallyBoundedVectorOn volume K
        (fun z : ℝ × GKEK.Phase d => -gradient U (-z.2.q) - γ • z.2.p) :=
      hDrift.1 K hK (by
        intro z hz
        exact ⟨(z.1, GKEK.Phase.mk (-z.2.q) z.2.p), Set.mem_univ _, by
          apply Prod.ext
          · rfl
          · exact stationaryHarnackClass_reflectionInvolutive z.2⟩)
    obtain ⟨M, hM, hbound⟩ := stationaryHarnackClass_boundOfMemLpTop
      (volume.restrict K)
      (fun z : ℝ × GKEK.Phase d => -gradient U (-z.2.q) - γ • z.2.p) hMem
    exact ⟨M, hM, hbound⟩
  · intro T hT
    let wε : ℝ → GKEK.Phase d → ℝ :=
      GKEK.Internal.Assembly.selectedKilledEvolution w ε
    let uT : GKEK.Phase d → ℝ := GKEK.Internal.Assembly.killedTimeIntegral wε T
    let Eset : Set (GKEK.Phase d) :=
      {x | GKEK.Phase.mk (-x.q) x.p ∉ B}
    let fT : ℝ × GKEK.Phase d → ℝ := fun z => uT (GKEK.Phase.mk (-z.2.q) z.2.p)
    have hPoisson := GKEK.Internal.Assembly.selectedTruncatedPoisson
      U qa qb hU γ ε hγ hε lam hlevel B hB w hw T hT
    have hPoisson' :
        ∃ G : GKEK.Phase d → GKEK.Pos d,
          GKEK.HasWeakMomentumGradientOn Set.univ uT G ∧
          MemLp G 2 (GKEK.gibbs U ε) ∧
          (∀ x, 0 ≤ uT x ∧ uT x ≤ T) ∧
          ContinuousOn uT Bᶜ ∧
          GKEK.WeakNegativeGeneratorEquationOn .forward Bᶜ U γ ε uT
            (fun x => 1 - wε T x) := by
      simpa only [wε, uT] using hPoisson
    obtain ⟨G, hG, hGmem, hb, hcont, hEq⟩ := hPoisson'
    have hBclosed := stationaryHarnackClass_terminalClosed U lam qb B hB
    have hReflect : Continuous (fun x : GKEK.Phase d => GKEK.Phase.mk (-x.q) x.p) := by
      change Continuous (fun x : GKEK.Phase d => WithLp.toLp 2 (-x.q, x.p))
      have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
        WithLp.continuous_fst 2 _ _
      have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
        WithLp.continuous_snd 2 _ _
      exact (WithLp.prod_continuous_toLp (2 : ℝ≥0∞)
        (GKEK.Pos d) (GKEK.Pos d)).comp ((continuous_neg.comp hq).prodMk hp)
    have hEopen : IsOpen Eset := by
      change IsOpen ((fun x : GKEK.Phase d => GKEK.Phase.mk (-x.q) x.p) ⁻¹' Bᶜ)
      exact hBclosed.isOpen_compl.preimage hReflect
    have hRimg :
        GKEK.Internal.Cauchy.configurationReflection '' Bᶜ = Eset := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        change GKEK.Internal.Cauchy.configurationReflection
          (GKEK.Internal.Cauchy.configurationReflection y) ∉ B
        have hInvolutive :
            GKEK.Internal.Cauchy.configurationReflection
              (GKEK.Internal.Cauchy.configurationReflection y) = y := by
          simpa [GKEK.Internal.Cauchy.configurationReflection] using
            stationaryHarnackClass_reflectionInvolutive y
        rw [hInvolutive]
        exact hy
      · intro hx
        refine ⟨GKEK.Internal.Cauchy.configurationReflection x, ?_, ?_⟩
        · exact hx
        · exact stationaryHarnackClass_reflectionInvolutive x
    have hRfCont : Continuous (fun z : ℝ × GKEK.Phase d =>
        GKEK.Phase.mk (-z.2.q) z.2.p) := by
      change Continuous (fun z : ℝ × GKEK.Phase d =>
        WithLp.toLp 2 (-z.2.q, z.2.p))
      have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) :=
        (WithLp.continuous_fst 2 _ _).comp continuous_snd
      have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) :=
        (WithLp.continuous_snd 2 _ _).comp continuous_snd
      exact (WithLp.prod_continuous_toLp (2 : ℝ≥0∞)
        (GKEK.Pos d) (GKEK.Pos d)).comp ((continuous_neg.comp hq).prodMk hp)
    have hMap : MapsTo (fun z : ℝ × GKEK.Phase d =>
        GKEK.Phase.mk (-z.2.q) z.2.p) (Set.univ ×ˢ Eset) Bᶜ := by
      intro z hz
      exact hz.2
    have hFcont : ContinuousOn fT (Set.univ ×ˢ Eset) := by
      exact hcont.comp hRfCont.continuousOn hMap
    have hWeakE := stationaryHarnackClass_restrictWeakMomentumGradient
      Bᶜ hBclosed.isOpen_compl uT G hG
    have hWeakReflect :=
      kineticLocalEstimatesOperatorSubstitution_phaseWeakGradientReflectionLocal
        Bᶜ uT G hWeakE
    have hMom : GKEK.MomentumSobolevOn Eset
        (fun x => uT (GKEK.Phase.mk (-x.q) x.p)) := by
      refine ⟨(fun x => G (GKEK.Internal.Cauchy.configurationReflection x)), ?_⟩
      simpa only [hRimg, GKEK.Internal.Cauchy.configurationReflection] using hWeakReflect
    refine ⟨hFcont, hMom, ?_, ?_, ?_⟩
    · intro z
      exact (hb (GKEK.Phase.mk (-z.2.q) z.2.p)).1
    · intro z
      have hrange := stationaryHarnackClass_rateRange
        U qa qb hU γ ε hγ hε lam hlevel B hB w hw
      have hkRange (k : {k : ℝ // 0 < k}) :=
        hrange k.1 k.2 T hT (GKEK.Phase.mk (-z.2.q) z.2.p)
      have hlow : 0 ≤ wε T (GKEK.Phase.mk (-z.2.q) z.2.p) := by
        change 0 ≤ ⨅ k : {k : ℝ // 0 < k},
          w ε k.1 T (GKEK.Phase.mk (-z.2.q) z.2.p)
        have hBdd : BddBelow (Set.range (fun k : {k : ℝ // 0 < k} =>
            w ε k.1 T (GKEK.Phase.mk (-z.2.q) z.2.p))) := by
          refine ⟨0, ?_⟩
          rintro y ⟨k, rfl⟩
          exact (hkRange k).1
        exact le_ciInf (fun k => (hkRange k).1)
      have hupp : wε T (GKEK.Phase.mk (-z.2.q) z.2.p) ≤ 1 := by
        change (⨅ k : {k : ℝ // 0 < k},
          w ε k.1 T (GKEK.Phase.mk (-z.2.q) z.2.p)) ≤ 1
        have hBdd : BddBelow (Set.range (fun k : {k : ℝ // 0 < k} =>
            w ε k.1 T (GKEK.Phase.mk (-z.2.q) z.2.p))) := by
          refine ⟨0, ?_⟩
          rintro y ⟨k, rfl⟩
          exact (hkRange k).1
        let k : {k : ℝ // 0 < k} := ⟨1, by norm_num⟩
        exact (ciInf_le hBdd k).trans (hkRange k).2
      constructor <;> linarith
    · intro r hr z₀ hCylinder
      let Q : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder r hr z₀
      let O : Set (ℝ × GKEK.Phase d) := GKEK.kineticOpenCylinder r hr z₀
      let Rphase : GKEK.Phase d → GKEK.Phase d :=
        GKEK.Internal.Cauchy.configurationReflection
      let Bdrift : ℝ × GKEK.Phase d → GKEK.Pos d :=
        fun z => -gradient U (-z.2.q) - γ • z.2.p
      let source : ℝ × GKEK.Phase d → ℝ :=
        fun z => 1 - wε T (Rphase z.2)
      let I : Set ℝ := Icc (z₀.1 - r ^ 2) z₀.1
      let R : ℝ := ‖z₀.2‖ + r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r
      let S : Set (GKEK.Phase d) := Metric.closedBall 0 R
      let Krect : Set (ℝ × GKEK.Phase d) := I ×ˢ S
      have hOopen : IsOpen O := by
        let Fq : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
          z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p
        let Fp : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => z.2.p - z₀.2.p
        have htimeLo : IsOpen {z : ℝ × GKEK.Phase d | z₀.1 - r ^ 2 < z.1} :=
          isOpen_lt continuous_const continuous_fst
        have htimeHi : IsOpen {z : ℝ × GKEK.Phase d | z.1 < z₀.1} :=
          isOpen_lt continuous_fst continuous_const
        have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
          change Continuous (fun z : ℝ × GKEK.Phase d => (WithLp.ofLp z.2).1)
          exact continuous_fst.comp
            ((WithLp.prod_continuous_ofLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd)
        have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
          change Continuous (fun z : ℝ × GKEK.Phase d => (WithLp.ofLp z.2).2)
          exact continuous_snd.comp
            ((WithLp.prod_continuous_ofLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd)
        have hFq : Continuous Fq := by
          dsimp [Fq]
          exact (hq.sub continuous_const).sub
            ((continuous_fst.sub continuous_const).smul continuous_const)
        have hFp : Continuous Fp := by dsimp [Fp]; exact hp.sub continuous_const
        have hqOpen : IsOpen {z : ℝ × GKEK.Phase d | ‖Fq z‖ < r ^ 3} :=
          isOpen_lt (continuous_norm.comp hFq) continuous_const
        have hpOpen : IsOpen {z : ℝ × GKEK.Phase d | ‖Fp z‖ < r} :=
          isOpen_lt (continuous_norm.comp hFp) continuous_const
        simpa [O, GKEK.kineticOpenCylinder, Fq, Fp, Set.ofPred_and] using
          htimeLo.inter (htimeHi.inter (hqOpen.inter hpOpen))
      have hOpenSub : O ⊆ Q := by
        intro z hz
        exact ⟨hz.1, hz.2.1.le, hz.2.2.1, hz.2.2.2⟩
      have hOext : O ⊆ Set.univ ×ˢ Eset := hOpenSub.trans hCylinder
      have hEext : IsOpen ((Set.univ : Set ℝ) ×ˢ Eset) := isOpen_univ.prod hEopen
      have hUlipBc : LocallyLipschitzOn (GKEK.projQ Bᶜ) U := by
        have hAll : LocallyLipschitzOn (Set.univ : Set (GKEK.Pos d)) U :=
          hU.lip.locallyLipschitzOn
        exact hAll.mono (Set.subset_univ _)
      let hOps := GKEK.Internal.Cauchy.kineticLocalEstimatesOperatorSubstitution
        U γ ε hγ hε
      have hOperatorTail := hOps.2.2.2.2.2.2.1 Bᶜ hBclosed.isOpen_compl hUlipBc
        uT (fun x => 1 - wε T x) hEq.2.1 hEq.2.2.1
      have hForwardLift := hOperatorTail.2.2.2.2.1
      have hKineticExt := hForwardLift Bᶜ hBclosed.isOpen_compl hUlipBc uT
        (fun x => 1 - wε T x) G hWeakE hEq Set.univ isOpen_univ
      have hKineticExt1 : GKEK.KineticLocalWeakEquation
          (Set.univ ×ˢ (Rphase '' Bᶜ)) γ ε Bdrift source fT
          (fun z => G (Rphase z.2)) := by
        exact hKineticExt
      have hKineticExt' : GKEK.KineticLocalWeakEquation
          (Set.univ ×ˢ Eset) γ ε Bdrift source fT
          (fun z => G (Rphase z.2)) := by
        rw [← hRimg]
        exact hKineticExt1
      have hKineticCylinder : GKEK.KineticLocalWeakEquation O γ ε Bdrift source fT
          (fun z => G (Rphase z.2)) :=
        stationaryHarnackClass_restrictKineticEquation O (Set.univ ×ˢ Eset)
          hOopen hEext hOext γ ε Bdrift source fT (fun z => G (Rphase z.2)) hKineticExt'
      have hRcontinuous : Continuous Rphase := by
        have hIso (x : GKEK.Phase d) :
            stationaryHarnackClass_reflectionLinIso d x = Rphase x := by
          unfold stationaryHarnackClass_reflectionLinIso
          rw [LinearIsometryEquiv.withLpProdCongr_apply]
          rfl
        exact (stationaryHarnackClass_reflectionLinIso d).continuous.congr hIso
      have hRmeas : Measurable Rphase := hRcontinuous.measurable
      have hRinv (x : GKEK.Phase d) : Rphase (Rphase x) = x := by
        change GKEK.Phase.mk (-(GKEK.Phase.mk (-x.q) x.p).q)
          (GKEK.Phase.mk (-x.q) x.p).p = x
        exact stationaryHarnackClass_reflectionInvolutive x
      let eR : GKEK.Phase d ≃ᵐ GKEK.Phase d :=
        MeasurableEquiv.ofInvolutive Rphase hRinv hRmeas
      have hRsetPreimage : Rphase ⁻¹' (Rphase '' S) = S := by
        exact Set.preimage_image_eq S (by
          intro x y hxy
          have hxy' := congrArg Rphase hxy
          simpa [hRinv] using hxy')
      have hRimagePreimage : Rphase '' S = Rphase ⁻¹' S := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          change Rphase (Rphase y) ∈ S
          rw [hRinv]
          exact hy
        · intro hx
          exact ⟨Rphase x, hx, hRinv x⟩
      have hRpres : MeasurePreserving Rphase
          (volume.restrict S) (volume.restrict (Rphase '' S)) := by
        have hp := (stationaryHarnackClass_reflectionVolumePreserving d).restrict_preimage_emb
          eR.measurableEmbedding (Rphase '' S)
        convert hp using 1
        exact congrArg (fun A : Set (GKEK.Phase d) => volume.restrict A) hRsetPreimage.symm
      have hRpresFull := stationaryHarnackClass_reflectionVolumePreserving d
      have hScompact : IsCompact S := isCompact_closedBall _ _
      have hRimageCompact : IsCompact (Rphase '' S) := hScompact.image hRcontinuous
      have hGimageLp : MemLp G 2 (volume.restrict (Rphase '' S)) :=
        stationaryHarnackClass_memLpOnCompact U ε hU.lip
          (Rphase '' S) hRimageCompact G hGmem
      have hGphaseLp : MemLp (fun x => G (Rphase x)) 2 (volume.restrict S) := by
        simpa only [Function.comp_def] using hGimageLp.comp_measurePreserving hRpres
      have hIcompact : IsCompact I := by
        exact isCompact_Icc
      haveI instStationaryHarnackClassIccFinite : IsFiniteMeasure (volume.restrict I) := by
        refine ⟨?_⟩
        simp [I]
      have hprod : (volume.restrict I).prod (volume.restrict S) =
          volume.restrict (I ×ˢ S) := by
        rw [Measure.prod_restrict, Measure.volume_eq_prod]
      have hGrectLp : MemLp (fun z : ℝ × GKEK.Phase d => G (Rphase z.2)) 2
          (volume.restrict Krect) := by
        rw [show Krect = I ×ˢ S by rfl, ← hprod]
        exact hGphaseLp.comp_snd _
      have hrectIncl : Q ⊆ Krect := by
        intro z hz
        refine ⟨⟨by linarith [hz.1], hz.2.1⟩, ?_⟩
        change dist z.2 0 ≤ R
        rw [dist_zero_right]
        calc
          ‖z.2‖ = ‖(z.2 - z₀.2) + z₀.2‖ := by congr 1; abel
          _ ≤ ‖z.2 - z₀.2‖ + ‖z₀.2‖ := norm_add_le _ _
          _ ≤ (r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r) + ‖z₀.2‖ := by
            linarith [stationaryHarnackClass_cylinderPhaseBound r hr z₀ z hz]
          _ = R := by dsimp [R]; ring
      have hGonQ : MemLp (fun z : ℝ × GKEK.Phase d => G (Rphase z.2)) 2
          (volume.restrict Q) :=
        hGrectLp.mono_measure (Measure.restrict_mono_set volume hrectIncl)
      have hDrift :=
        kineticLocalEstimatesOperatorSubstitution_compactDriftBounds
        (Set.univ : Set (ℝ × GKEK.Phase d)) isOpen_univ U γ
        (by
          have hAll : LocallyLipschitzOn (Set.univ : Set (GKEK.Pos d)) U :=
            hU.lip.locallyLipschitzOn
          exact hAll.mono (Set.subset_univ _))
      have hrectRef : Krect ⊆
          (fun z : ℝ × GKEK.Phase d => (z.1, GKEK.Phase.mk (-z.2.q) z.2.p)) ''
            (Set.univ : Set (ℝ × GKEK.Phase d)) := by
        intro z hz
        refine ⟨(z.1, Rphase z.2), Set.mem_univ _, ?_⟩
        apply Prod.ext
        · rfl
        · change Rphase (Rphase z.2) = z.2
          exact hRinv z.2
      have hDriftRect := hDrift.1 Krect (hIcompact.prod hScompact) hrectRef
      have hDriftQ : GKEK.EssentiallyBoundedVectorOn volume Q Bdrift := by
        change MemLp Bdrift ⊤ (volume.restrict Q)
        exact hDriftRect.mono_measure (Measure.restrict_mono_set volume hrectIncl)
      obtain ⟨v, hvMem, hvEq, hvStrong, hvRange⟩ :=
        GKEK.Internal.Assembly.penaltyLimitFixedTimeStrongConvergence
          U qa qb hU γ ε hγ hε lam hlevel B hB w hw T hT
      let vM : GKEK.Phase d → ℝ := hvMem.aestronglyMeasurable.mk v
      have hvMmeas : Measurable vM := hvMem.aestronglyMeasurable.measurable_mk
      have hvRepAE : v =ᵐ[GKEK.gibbs U ε] vM :=
        hvMem.aestronglyMeasurable.ae_eq_mk
      have hvSelM : wε T =ᵐ[GKEK.gibbs U ε] vM := by
        filter_upwards [hvEq, hvRepAE] with x hx₁ hx₂
        exact hx₁.symm.trans hx₂
      have hvSelVol := stationaryHarnackClass_gibbsAE_to_volumeAE U ε hU.lip hvSelM
      have hvRangeVol := stationaryHarnackClass_gibbsAE_to_volumeAE U ε hU.lip hvRange
      have hvRepVol := stationaryHarnackClass_gibbsAE_to_volumeAE U ε hU.lip hvRepAE
      have hvMRangeVol : ∀ᵐ x ∂volume, 0 ≤ vM x ∧ vM x ≤ 1 := by
        filter_upwards [hvRangeVol, hvRepVol] with x hx hr
        simpa [hr] using hx
      have hvSelRef : (fun x => wε T (Rphase x)) =ᵐ[volume] fun x => vM (Rphase x) :=
        hRpresFull.quasiMeasurePreserving.ae_eq_comp hvSelVol
      have hSourceRepMeas : Measurable (fun x => 1 - vM (Rphase x)) :=
        measurable_const.sub (hvMmeas.comp hRmeas)
      have hSourceAE : (fun x => 1 - wε T (Rphase x)) =ᵐ[volume]
          fun x => 1 - vM (Rphase x) := by
        filter_upwards [hvSelRef] with x hx
        simp [hx]
      have hSourceMeas : AEStronglyMeasurable (fun x => 1 - wε T (Rphase x)) volume :=
        hSourceRepMeas.aestronglyMeasurable.congr hSourceAE.symm
      have hvMRangeRef : ∀ᵐ x ∂volume,
          0 ≤ vM (Rphase x) ∧ vM (Rphase x) ≤ 1 :=
        hRpresFull.quasiMeasurePreserving.ae hvMRangeVol
      have hSourceBound : ∀ᵐ x ∂volume, ‖1 - vM (Rphase x)‖ ≤ 1 := by
        filter_upwards [hvMRangeRef] with x hx
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hSourcePhaseLp : MemLp (fun x => 1 - wε T (Rphase x)) ⊤
          (volume.restrict S) := by
        apply memLp_top_of_bound
          (hSourceMeas.mono_measure Measure.restrict_le_self) 1
        have hrepS : ∀ᵐ x ∂volume.restrict S,
            ‖1 - vM (Rphase x)‖ ≤ 1 :=
          hSourceBound.filter_mono (ae_mono Measure.restrict_le_self)
        have hEqS : (fun x => 1 - wε T (Rphase x)) =ᵐ[volume.restrict S]
            fun x => 1 - vM (Rphase x) :=
          hSourceAE.filter_mono (ae_mono Measure.restrict_le_self)
        filter_upwards [hrepS, hEqS] with x hx heq
        simpa [heq] using hx
      have hSourceRectLp : MemLp source ⊤ (volume.restrict Krect) := by
        rw [show Krect = I ×ˢ S by rfl, ← hprod]
        exact hSourcePhaseLp.comp_snd _
      have hSourceQ : GKEK.EssentiallyBoundedOn volume Q source := by
        change MemLp source ⊤ (volume.restrict Q)
        exact hSourceRectLp.mono_measure (Measure.restrict_mono_set volume hrectIncl)
      have hFQcont : ContinuousOn fT Q := hFcont.mono hCylinder
      have hQmeas : MeasurableSet Q := by
        have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
          change Continuous (fun z : ℝ × GKEK.Phase d => (WithLp.ofLp z.2).1)
          exact continuous_fst.comp
            ((WithLp.prod_continuous_ofLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd)
        have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
          change Continuous (fun z : ℝ × GKEK.Phase d => (WithLp.ofLp z.2).2)
          exact continuous_snd.comp
            ((WithLp.prod_continuous_ofLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd)
        let Fq : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
          z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p
        let Fp : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => z.2.p - z₀.2.p
        have hFq : Continuous Fq := by
          dsimp [Fq]
          exact (hq.sub continuous_const).sub
            ((continuous_fst.sub continuous_const).smul continuous_const)
        have hFp : Continuous Fp := by dsimp [Fp]; exact hp.sub continuous_const
        simpa [Q, GKEK.kineticCylinder, Fq, Fp, Set.ofPred_and] using
          (isOpen_lt continuous_const continuous_fst).measurableSet.inter
          ((isClosed_le continuous_fst continuous_const).measurableSet.inter
            ((isOpen_lt (continuous_norm.comp hFq) continuous_const).measurableSet.inter
              (isOpen_lt (continuous_norm.comp hFp) continuous_const).measurableSet))
      have hFQ : GKEK.EssentiallyBoundedOn volume Q fT := by
        change MemLp fT ⊤ (volume.restrict Q)
        apply memLp_top_of_bound (hFQcont.aestronglyMeasurable hQmeas) T
        filter_upwards with z
        change ‖uT (GKEK.Phase.mk (-z.2.q) z.2.p)‖ ≤ T
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [(hb (GKEK.Phase.mk (-z.2.q) z.2.p)).1],
          by linarith [(hb (GKEK.Phase.mk (-z.2.q) z.2.p)).2]⟩
      exact ⟨fun z => G (Rphase z.2), hKineticCylinder, hFQ, hGonQ, hDriftQ, hSourceQ⟩

end GKEK.Internal.Assembly

end
